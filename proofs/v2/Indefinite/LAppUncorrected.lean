import Indefinite.LAppUncorrectedA

/-!
# Uncorrected Bell-test bound (`LAppUncorrected`, `[H14]`, `eq:uncorrected`)

Tier C module `LAppUncorrected` (claim `[H14]`, `eq:uncorrected`).  The weight algebra
(`inv_one_add_mul_mul_inv_le`, `norm_SiVPart_le`, `Rv_mul_SiVPart_mul_Rv_le_on_good`), the
unweighted ordinary-selection and directional-test devices (`unsampDevice`, `unsampDirDevice`,
`unsampOut`), and the directional martingale Freedman tails (`uncorrDiff`, `unsampDir_prob_eq`,
`uncorr_martingale_tail`, `uncorr_martingale_tail_high`) live in `Indefinite.LAppUncorrectedA`,
imported and re-exported here; consumers (`LAppSignedF`, and transitively `LAppDerivG`) import
only `Indefinite.LAppUncorrected`.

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
§5.4 entry `LAppUncorrected` (`uncorrected`).

## Names (plan → Lean)

| plan | here / `LAppUncorrectedA` |
|---|---|
| `uncorrected` (`[H14]`, `eq:uncorrected`) | `uncorrected`, `uncorrected_countLE` |
| abstract / coherent-sum forms (for `LAppDerivG` `[H29]`) | `uncorrected_of_tails`, `uncorrected_coherent` |
| unweighted ordinary-selection device (for `LAppSignedF` `[H21]`) | `unsampDevice`, `unsampOut`, `maskedSurvSlots`, `maskedSurvAddrs` |
| directional martingale Freedman tail (`[H14]` (2)) | `uncorr_martingale_tail`, `uncorr_martingale_tail_high` (`LAppUncorrectedA`) |
| `R_s S_B R_s ⪯ O_λ(T₀) I` on `Good` (`[H14]` (3)–(5)) | `Rv_mul_SiVPart_mul_Rv_le_on_good` (`LAppUncorrectedA`) |

## Conventions

* **Sample-dependent contractions `B`:** as in `LAppCounts`, `uncorrected` accepts an arbitrary
  family of contractions `B : SampleSeq P.L des → CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k))`
  (`‖B r‖ ≤ 1`) commuting with `envRegOp j M` on the box-`B` slots `j < s` (`uncorrMask P.pattern s`).
  In particular, `B r` need **not** commute with slot `s` itself (so `B r` may carry `J_s(R)` or
  ordinary/sign restrictions at slot `s`, as needed in `LAppDerivG` `[H29]`).
* **Masked surviving addresses `maskedSurvAddrs ℓ mask rs`:** restricts `survSlots rs` to slots
  with `mask j = true`, so that `.slotOut s ∉ maskedSurvAddrs .v (uncorrMask P.pattern s) rs`
  holds unconditionally for every `rs : Fin P.L → SurvRec des` (whenever `rs j = .survive` on a
  slot with `mask j = false`, `unsampOut rs = 0`).
* **Small-`λ` hypothesis `cs.lam ≤ 1 / 160`:** matches `LAppCounts` (`K_good = 40`,
  `40 * cs.lam ≤ 1 / 4`, `cs.lam ≤ 1 / 8`), valid for all `k : ℕ` (including `k = 0`) and `P.L = 0`.
* **Consumers:**
  * `LAppSignedF` (`[H21]`): `unsampDevice`, `unsampOut`, `maskedSurvSlots`, `maskedSurvAddrs`,
    `sum_normSq_unsampOut_fiber`, `commute_unsampOut_of_envRegOp`, `regPresProj_mulVec_unsampOut`,
    `undo_unsamp_sum`, `undo_unsamp_bellSum`, `uncorrected`, `uncorrected_countLE`.
  * `LAppDerivG` (`[H29]`, via `LAppSignedF` → `LAppOutputNorms` → `LAppDerivUV`):
    `uncorrected`, `uncorrected_countLE`, `uncorrected_of_tails`, `uncorrected_coherent`,
    `uncorr_martingale_tail`, `uncorr_martingale_tail_high`.

## Proof routes

* `sum_normSq_unsampOut_fiber`, `regPresProj_mulVec_unsampOut`,
  `regCountProj_unsampOut_eq_sum_dirTestOut`, `undo_unsamp_sum`, `undo_unsamp_bellSum`: exact
  mirrors of the corresponding `survOut` lemmas in `LAppCounts` (`sum_normSq_survOut_fiber`,
  `regPresProj_mulVec_survOut`, `regCountProj_survOut_eq_sum_dirTestOut`,
  `undo_survFilter_bellSum`), using `unsampStepKraus_fiber_complete` in place of
  `survStepKraus_fiber_complete` and noting that when `∃ j, mask j = false ∧ rs j = .survive` we
  have `unsampOut rs = 0` while otherwise `maskedSurvAddrs ℓ mask rs = survAddrs ℓ rs`.
  `undo_unsamp_bellSum` follows directly from `undo_unsamp_sum` with
  `G i := ℛ.bellAt Y (listAddr ℓ i)` and `Finset.sum_image` (`listAddr_injective`).
* `commute_unsampOut_of_envRegOp`, `unsampOut_commute_op1`: write `unsampOut` as a product of
  `envRegOp j (unsampStepKraus j (rs j))`; if `mask j = false` the matrix is `0` or `1`
  (`envRegOp j` is `0` or `1`, commuting with everything), while if `mask j = true` we use `hB`
  (or, for `unsampOut_commute_op1`, `Y ≠ .slotIn j ∧ Y ≠ .slotOut j` so `envRegOp j _` commutes
  with `ℛ.op1 Y M`, entrywise via `envRegOp_apply`, `TC.Regs.op1_apply`).
* `sum_unsampOut_op1_eq`: commute `unsampOut rs` past `ℛ.op1 Y M` (`unsampOut_commute_op1`) and
  sum `(unsampOut rs)ᴴ * unsampOut rs` over the sample fiber to `1` (`unsampStepKraus_fiber_complete`,
  same induction over slots as `sum_normSq_unsampOut_fiber`).
* `uncorrected_of_tails`: apply `LAppCounts.bellSum_sub_of_count_tails` on `ι = Fin P.L → SurvRec des`
  to `η rs := ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s (rs.sample)) *ᵥ
  (unsampOut P R des (uncorrMask P.pattern s) rs *ᵥ ξ (rs.sample))`, with `Y = .slotOut s`,
  `S rs = maskedSurvAddrs .v (uncorrMask P.pattern s) rs` (`slotOut_not_mem_maskedSurvAddrs_uncorrMask`),
  `M rs = SiVPart des P.pattern true s (rs.sample)`, `mMax = 2 * HP.m`, `M_norm = 2 * HP.m * n`
  (`norm_SiVPart_le`), and `G_rs = filter (·.sample ∈ G)`.  Identify the LHS Bell sum via
  `unsampOut_commute_op1` and `undo_unsamp_bellSum`, and the subtracted `M` sum via
  `sum_unsampOut_op1_eq` + `ℛ.op1_mul`.  Bound `‖ℛ.op1 (.slotOut s) (Rv …)‖ ≤ 5 / 2` via
  `LAppBellWordsAux.norm_op1_le` and `LAppCalibrationA.norm_Rv_le` (`cs.lam ≤ 1/8`), which scales
  `∑ ‖η‖²`, `hdir` (commuting `Rv` with `regCountProj` via `regCountProj_commute_op1`), and `hbad`
  by `25 / 4`.  Move the `M` sum to the RHS and bound `n⁻¹ ⟨Rv * S_B * Rv⟩` on `r ∈ G` by
  `(1 / (2 lam) + (25 / 4) K_good) * HP.b * ‖ξ r‖²` (`Rv_mul_SiVPart_mul_Rv_le_on_good`,
  `LAppCountsAAux.lens_op_mono`, `HP.T₀ / n = HP.b`) and on `r ∈ Gᶜ` by `(25 / 2) * HP.m * ‖ξ r‖²`.
* `uncorrected_coherent`: instantiate `uncorrected_of_tails` with `K_good = 40`, `d = 36 * HP.T₀`,
  `u = 20 * HP.T₀`, `α = Real.exp (-(2 * HP.b))`, `G = univ.filter (· ∈ Good des P.pattern HP.T₀ 40)`.
  Verify `hdir` with `ε_dir = (I.card : ℝ) ^ 2 * (2 * Real.exp (-(9 * HP.b)))` via
  `LAppCounts.regCountProj_sum_le`, `hB_comm`, `hB_norm`, `regCountProj_unsampOut_eq_sum_dirTestOut`,
  `devFinal_unsampDir_eq`, `devFinal_unsamp_eq`, and `uncorr_martingale_tail_high` (`u = 36`), and
  `hbad` with `ε_bad = (I.card : ℝ) ^ 2 * (10 * Real.exp (-(5 / 2 : ℝ) * HP.b))` via coordinatewise
  Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`) and `LAppGoodSamples.bad_mass_le_exp` (`K = 40`).
  Bound the constants with `Real.sum_le_exp_of_nonneg` at degrees `3` and `7`,
  `card_sphereNet_le_exp`, `HP.n_le_b`, `HP.one_le_b`, and `HP.m_le_b_cube`:
  * good coefficient: `1/(2λ) + 250 + 700 + 5250 + 7 = 1/(2λ) + 6207 ≤ 1/λ + 6300`;
  * error coefficient: `(25/4 + 750) * |I|² * exp(-b) ≤ 800 * |I|² * exp(-b)`.
* `uncorrected`: `uncorrected_coherent` on `I = ({()} : Finset Unit)`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

namespace LAppUncorrectedAux

private theorem sum_norm_sq_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : CMatrix ι) (v : ι → ℂ) :
    ∑ x, ‖(A *ᵥ v) x‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ x, ‖v x‖ ^ 2 := by
  have h1 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (WithLp.toLp 2 v)‖ ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ * ‖WithLp.toLp 2 v‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h2 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ = ‖A‖ :=
    Matrix.l2_opNorm_toEuclideanCLM (n := ι) (𝕜 := ℂ) A
  rw [h2] at h1
  have hsq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (WithLp.toLp 2 v)‖ ^ 2 ≤
      ‖A‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (WithLp.toLp 2 v)),
      norm_nonneg A, norm_nonneg (WithLp.toLp 2 v)]
  simpa only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs]
    using hsq

private theorem re_star_dotProduct_eq_sum_norm_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (star v ⬝ᵥ v).re = ∑ x, ‖v x‖ ^ 2 :=
  LAppGoodSamplesAux.re_star_dotProduct_self v

private theorem re_star_dotProduct_mulVec_eq_norm_sq_of_proj {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Q : CMatrix ι} (hQh : Q.IsHermitian) (hQp : Q * Q = Q) (v : ι → ℂ) :
    (star v ⬝ᵥ (Q *ᵥ v)).re = ∑ x, ‖(Q *ᵥ v) x‖ ^ 2 := by
  rw [← re_star_dotProduct_eq_sum_norm_sq, Matrix.star_mulVec, hQh.eq,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQp]

private theorem re_star_dotProduct_mulVec_le_norm_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : CMatrix ι) (v : ι → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).re ≤ ‖A‖ * ∑ x, ‖v x‖ ^ 2 := by
  have h := abs_reQuad_le A (WithLp.toLp 2 v)
  rw [reQuad_toLp, EuclideanSpace.norm_sq_eq] at h
  have hn : ∑ i, ‖(WithLp.toLp 2 v) i‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := rfl
  exact (le_abs_self _).trans (hn ▸ h)

private theorem envRegOp_zero {X R Lab : Type} [DecidableEq X] [DecidableEq R] [DecidableEq Lab]
    {L : ℕ} (j : Fin L) :
    envRegOp (X := X) (R := R) (Lab := Lab) j 0 = 0 := by
  ext ω' ω
  simp [envRegOp_apply]

private def envTensorOn {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    (S : Finset (Fin P.L)) (K : Fin P.L → CMatrix (Option (LA ⊕ LB))) :
    CMatrix (LC.OmegaOut P R LA LB) :=
  Matrix.of fun ω' ω =>
    if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ ∀ j, j ∉ S → ω'.2.2 j = ω.2.2 j then
      ∏ j ∈ S, K j (ω'.2.2 j) (ω.2.2 j)
    else 0

private theorem envTensorOn_empty {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    (K : Fin P.L → CMatrix (Option (LA ⊕ LB))) :
    envTensorOn P R ∅ K = 1 := by
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  simp only [envTensorOn, Matrix.of_apply, Finset.notMem_empty, not_false_eq_true,
    forall_const, Finset.prod_empty, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : x' = x ∧ r' = r ∧ e' = e
  · have h2 : x' = x ∧ r' = r ∧ ∀ j, e' j = e j := ⟨h1.1, h1.2.1, fun j => congrFun h1.2.2 j⟩
    rw [if_pos h2, if_pos h1]
  · have h2 : ¬ (x' = x ∧ r' = r ∧ ∀ j, e' j = e j) := fun hc => h1 ⟨hc.1, hc.2.1, funext hc.2.2⟩
    rw [if_neg h2, if_neg h1]

private theorem envTensorOn_univ {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    (K : Fin P.L → CMatrix (Option (LA ⊕ LB))) :
    envTensorOn P R Finset.univ K = envTensorOut P R K := by
  ext ω' ω
  simp [envTensorOn, envTensorOut]

private theorem envTensorOn_insert {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    {j : Fin P.L} {S : Finset (Fin P.L)} (hj : j ∉ S)
    (K : Fin P.L → CMatrix (Option (LA ⊕ LB))) :
    envTensorOn P R (insert j S) K =
      envRegOp (X := Out × P.Junk) (R := R) j (K j) * envTensorOn P R S K := by
  ext ω' ω
  simp only [envTensorOn, Matrix.of_apply, Matrix.mul_apply, envRegOp_apply,
    Finset.prod_insert hj]
  let ω₀ : LC.OmegaOut P R LA LB := (ω'.1, ω'.2.1, Function.update ω'.2.2 j (ω.2.2 j))
  rw [Finset.sum_eq_single ω₀]
  · have hcond :
        (ω'.1 = ω₀.1 ∧ ω'.2.1 = ω₀.2.1 ∧
          Function.update ω'.2.2 j none = Function.update ω₀.2.2 j none) ∧
        (ω₀.1 = ω.1 ∧ ω₀.2.1 = ω.2.1 ∧ ∀ i, i ∉ S → ω₀.2.2 i = ω.2.2 i) ↔
        (ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ ∀ i, i ∉ insert j S → ω'.2.2 i = ω.2.2 i) := by
      simp only [ω₀, Function.update_idem, true_and, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, fun i ⟨hij, hiS⟩ => ?_⟩
        simpa [Function.update_of_ne hij] using h3 i hiS
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, fun i hiS => ?_⟩
        by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne hij]; exact h3 i ⟨hij, hiS⟩
    by_cases h : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ ∀ i, i ∉ insert j S → ω'.2.2 i = ω.2.2 i
    · have ⟨ha, hb⟩ := hcond.2 h
      rw [if_pos h, if_pos ha, if_pos hb]
      congr 1
      · simp [ω₀]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hij : i ≠ j := fun e => hj (e ▸ hi)
        simp [ω₀, Function.update_of_ne hij]
    · rw [if_neg h]
      by_cases ha : ω'.1 = ω₀.1 ∧ ω'.2.1 = ω₀.2.1 ∧
          Function.update ω'.2.2 j none = Function.update ω₀.2.2 j none
      · have hb : ¬ (ω₀.1 = ω.1 ∧ ω₀.2.1 = ω.2.1 ∧ ∀ i, i ∉ S → ω₀.2.2 i = ω.2.2 i) :=
          fun hb => h (hcond.1 ⟨ha, hb⟩)
        rw [if_pos ha, if_neg hb, mul_zero]
      · rw [if_neg ha, zero_mul]
  · intro ω₁ _ hne
    by_cases ha : ω'.1 = ω₁.1 ∧ ω'.2.1 = ω₁.2.1 ∧
        Function.update ω'.2.2 j none = Function.update ω₁.2.2 j none
    · by_cases hb : ω₁.1 = ω.1 ∧ ω₁.2.1 = ω.2.1 ∧ ∀ i, i ∉ S → ω₁.2.2 i = ω.2.2 i
      · exfalso
        apply hne
        refine Prod.ext ha.1.symm (Prod.ext ha.2.1.symm (funext fun i => ?_))
        by_cases hij : i = j
        · subst hij; simpa [ω₀] using hb.2.2 i hj
        · have := congrFun ha.2.2 i
          simpa [ω₀, Function.update_of_ne hij] using this.symm
      · rw [if_neg hb, mul_zero]
    · rw [if_neg ha, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem envTensorOn_congr {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    (S : Finset (Fin P.L)) {K K' : Fin P.L → CMatrix (Option (LA ⊕ LB))}
    (hK : ∀ j ∈ S, K j = K' j) :
    envTensorOn P R S K = envTensorOn P R S K' := by
  ext ω' ω
  simp only [envTensorOn, Matrix.of_apply]
  split_ifs
  · exact Finset.prod_congr rfl fun j hj => by rw [hK j hj]
  · rfl

private theorem envTensorOut_eq_zero_of_eq_zero {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    {K : Fin P.L → CMatrix (Option (LA ⊕ LB))} {j : Fin P.L} (hj : K j = 0) :
    envTensorOut P R K = 0 := by
  ext ω' ω
  simp only [envTensorOut, Matrix.of_apply, Matrix.zero_apply]
  split_ifs
  · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  · rfl

private theorem commute_envTensorOn {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    (S : Finset (Fin P.L)) (K : Fin P.L → CMatrix (Option (LA ⊕ LB)))
    {B : CMatrix (LC.OmegaOut P R LA LB)}
    (hB : ∀ j ∈ S, Commute B (envRegOp (X := Out × P.Junk) (R := R) j (K j))) :
    Commute B (envTensorOn P R S K) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [envTensorOn_empty]
    exact Commute.one_right B
  | insert j S hj ih =>
    rw [envTensorOn_insert P R hj]
    exact (hB j (Finset.mem_insert_self j S)).mul_right
      (ih fun i hi => hB i (Finset.mem_insert_of_mem hi))

private theorem op1_slotOut_eq_envRegOp {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R]
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (j : Fin P.L) (A : CMatrix (TC.Dat k)) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    ℛ.op1 (.slotOut j) A =
      envRegOp (X := Out × P.Junk) (R := R) j
        (((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op A) := by
  intro ℛ
  ext ω' ω
  simp only [TC.Regs.op1_apply, envRegOp_apply, TC.Lens.op_apply]
  unfold TC.Lens.link
  simp only [ℛ, TC.Regs.cfg_get_slotOut, TC.Regs.cfg_set_slotOut]
  by_cases h : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
      Function.update ω'.2.2 j none = Function.update ω.2.2 j none
  · rw [if_pos h]
    have hset : ∀ (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)),
        ((ω'.1, ω'.2.1, Function.update ω'.2.2 j c) = ω) ↔ c = ω.2.2 j := by
      intro c
      simp only [h.1, h.2.1]
      constructor
      · intro he
        have he' : Function.update ω'.2.2 j c = ω.2.2 := congrArg (fun x => x.2.2) he
        simpa using congrFun he' j
      · intro hc
        refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
        by_cases hij : i = j
        · subst hij; simpa using hc
        · simpa [Function.update_of_ne hij] using congrFun h.2.2 i
    have hget : ∀ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
        ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get c =
          c.bind (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get :=
      fun _ => rfl
    have hset' : ∀ (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (v : TC.Dat k),
        ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).set c v =
          c.map (fun l => (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).set l v) :=
      fun _ _ => rfl
    simp_rw [hset, hget, hset']
  · rw [if_neg h]
    cases (ω'.2.2 j).bind (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get <;>
      cases (ω.2.2 j).bind (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get <;> try rfl
    dsimp only
    split_ifs with hs
    · exfalso
      rcases Prod.ext_iff.1 hs with ⟨h1, h23⟩
      rcases Prod.ext_iff.1 h23 with ⟨h2, h3⟩
      apply h
      exact ⟨h1, h2, by rw [← h3, Function.update_idem]⟩
    · rfl

private theorem op1_slotIn_eq_envRegOp {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R]
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (j : Fin P.L) (A : CMatrix (TC.Dat k)) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    ℛ.op1 (.slotIn j) A =
      envRegOp (X := Out × P.Junk) (R := R) j
        (((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op A) := by
  intro ℛ
  ext ω' ω
  simp only [TC.Regs.op1_apply, envRegOp_apply, TC.Lens.op_apply]
  unfold TC.Lens.link
  simp only [ℛ, TC.Regs.cfg_get_slotIn, TC.Regs.cfg_set_slotIn]
  by_cases h : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
      Function.update ω'.2.2 j none = Function.update ω.2.2 j none
  · rw [if_pos h]
    have hset : ∀ (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)),
        ((ω'.1, ω'.2.1, Function.update ω'.2.2 j c) = ω) ↔ c = ω.2.2 j := by
      intro c
      simp only [h.1, h.2.1]
      constructor
      · intro he
        have he' : Function.update ω'.2.2 j c = ω.2.2 := congrArg (fun x => x.2.2) he
        simpa using congrFun he' j
      · intro hc
        refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
        by_cases hij : i = j
        · subst hij; simpa using hc
        · simpa [Function.update_of_ne hij] using congrFun h.2.2 i
    have hget : ∀ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
        ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get c =
          c.bind (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get :=
      fun _ => rfl
    have hset' : ∀ (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (v : TC.Dat k),
        ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).set c v =
          c.map (fun l => (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).set l v) :=
      fun _ _ => rfl
    simp_rw [hset, hget, hset']
  · rw [if_neg h]
    cases (ω'.2.2 j).bind (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get <;>
      cases (ω.2.2 j).bind (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get <;> try rfl
    dsimp only
    split_ifs with hs
    · exfalso
      rcases Prod.ext_iff.1 hs with ⟨h1, h23⟩
      rcases Prod.ext_iff.1 h23 with ⟨h2, h3⟩
      apply h
      exact ⟨h1, h2, by rw [← h3, Function.update_idem]⟩
    · rfl

private theorem envRegOp_commute_op1 {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R]
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (j : Fin P.L) {Y : TC.Addr P.L} (hY : Y ≠ .slotIn j ∧ Y ≠ .slotOut j)
    (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) (A : CMatrix (TC.Dat k)) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    Commute (envRegOp (X := Out × P.Junk) (R := R) j M) (ℛ.op1 Y A) := by
  intro ℛ
  cases Y with
  | out =>
    show envRegOp j M * ℛ.op1 .out A = ℛ.op1 .out A * envRegOp j M
    rw [show ℛ.op1 .out A = oL.op A ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) from
      TC.Regs.cfg_op1_out oL rL hoL hrL A]
    exact (kron_one_mul_envRegOp (oL.op A) j M).symm
  | ref =>
    show envRegOp j M * ℛ.op1 .ref A = ℛ.op1 .ref A * envRegOp j M
    ext ω' ω
    have hlink_ref : ∀ a b : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k),
        (ℛ.lens .ref).link a b =
          if a.1 = b.1 ∧ a.2.2 = b.2.2 then rL.link a.2.1 b.2.1 else none := by
      intro a b
      unfold TC.Lens.link
      simp only [ℛ, TC.Regs.cfg_get_ref, TC.Regs.cfg_set_ref]
      by_cases h : a.1 = b.1 ∧ a.2.2 = b.2.2
      · rw [if_pos h]
        cases rL.get a.2.1 <;> cases rL.get b.2.1 <;> simp [Prod.ext_iff, h.1, h.2]
      · rw [if_neg h]
        cases rL.get a.2.1 <;> cases rL.get b.2.1 <;> try rfl
        dsimp only
        split_ifs with hs
        · exfalso
          rcases Prod.ext_iff.1 hs with ⟨h1, h23⟩
          exact h ⟨h1, (Prod.ext_iff.1 h23).2⟩
        · rfl
    simp only [Matrix.mul_apply, envRegOp_apply, TC.Regs.op1_apply, hlink_ref]
    by_cases h : ω'.1 = ω.1 ∧ Function.update ω'.2.2 j none = Function.update ω.2.2 j none
    · have hL : ∑ ω₁ : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k),
          (if ω'.1 = ω₁.1 ∧ ω'.2.1 = ω₁.2.1 ∧
              Function.update ω'.2.2 j none = Function.update ω₁.2.2 j none then
            M (ω'.2.2 j) (ω₁.2.2 j) else 0) *
          (if ω₁.1 = ω.1 ∧ ω₁.2.2 = ω.2.2 then rL.link ω₁.2.1 ω.2.1 else none).elim 0
            (fun p => A p.1 p.2) =
          M (ω'.2.2 j) (ω.2.2 j) * (rL.link ω'.2.1 ω.2.1).elim 0 (fun p => A p.1 p.2) := by
        rw [Finset.sum_eq_single (ω'.1, ω'.2.1, ω.2.2)]
        · simp [h.1, h.2]
        · intro ω₁ _ hne
          by_cases ha : ω'.1 = ω₁.1 ∧ ω'.2.1 = ω₁.2.1 ∧
              Function.update ω'.2.2 j none = Function.update ω₁.2.2 j none
          · have : ¬ (ω₁.1 = ω.1 ∧ ω₁.2.2 = ω.2.2) := fun hb =>
              hne (Prod.ext ha.1.symm (Prod.ext ha.2.1.symm hb.2))
            simp [this]
          · rw [if_neg ha, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hR : ∑ ω₁ : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k),
          (if ω'.1 = ω₁.1 ∧ ω'.2.2 = ω₁.2.2 then rL.link ω'.2.1 ω₁.2.1 else none).elim 0
            (fun p => A p.1 p.2) *
          (if ω₁.1 = ω.1 ∧ ω₁.2.1 = ω.2.1 ∧
              Function.update ω₁.2.2 j none = Function.update ω.2.2 j none then
            M (ω₁.2.2 j) (ω.2.2 j) else 0) =
          (rL.link ω'.2.1 ω.2.1).elim 0 (fun p => A p.1 p.2) * M (ω'.2.2 j) (ω.2.2 j) := by
        rw [Finset.sum_eq_single (ω'.1, ω.2.1, ω'.2.2)]
        · simp [h.1, h.2]
        · intro ω₁ _ hne
          by_cases hb : ω₁.1 = ω.1 ∧ ω₁.2.1 = ω.2.1 ∧
              Function.update ω₁.2.2 j none = Function.update ω.2.2 j none
          · have : ¬ (ω'.1 = ω₁.1 ∧ ω'.2.2 = ω₁.2.2) := fun ha =>
              hne (Prod.ext ha.1.symm (Prod.ext hb.2.1 ha.2.symm))
            simp [this]
          · rw [if_neg hb, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hL, hR, mul_comm]
    · have hL : ∑ ω₁ : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k),
          (if ω'.1 = ω₁.1 ∧ ω'.2.1 = ω₁.2.1 ∧
              Function.update ω'.2.2 j none = Function.update ω₁.2.2 j none then
            M (ω'.2.2 j) (ω₁.2.2 j) else 0) *
          (if ω₁.1 = ω.1 ∧ ω₁.2.2 = ω.2.2 then rL.link ω₁.2.1 ω.2.1 else none).elim 0
            (fun p => A p.1 p.2) = 0 :=
        Finset.sum_eq_zero fun ω₁ _ => by
          by_cases ha : ω'.1 = ω₁.1 ∧ ω'.2.1 = ω₁.2.1 ∧
              Function.update ω'.2.2 j none = Function.update ω₁.2.2 j none
          · have hb : ¬ (ω₁.1 = ω.1 ∧ ω₁.2.2 = ω.2.2) := fun hb =>
              h ⟨ha.1.trans hb.1, hb.2 ▸ ha.2.2⟩
            simp [hb]
          · rw [if_neg ha, zero_mul]
      have hR : ∑ ω₁ : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k),
          (if ω'.1 = ω₁.1 ∧ ω'.2.2 = ω₁.2.2 then rL.link ω'.2.1 ω₁.2.1 else none).elim 0
            (fun p => A p.1 p.2) *
          (if ω₁.1 = ω.1 ∧ ω₁.2.1 = ω.2.1 ∧
              Function.update ω₁.2.2 j none = Function.update ω.2.2 j none then
            M (ω₁.2.2 j) (ω.2.2 j) else 0) = 0 :=
        Finset.sum_eq_zero fun ω₁ _ => by
          by_cases hb : ω₁.1 = ω.1 ∧ ω₁.2.1 = ω.2.1 ∧
              Function.update ω₁.2.2 j none = Function.update ω.2.2 j none
          · have ha : ¬ (ω'.1 = ω₁.1 ∧ ω'.2.2 = ω₁.2.2) := fun ha =>
              h ⟨ha.1.trans hb.1, ha.2 ▸ hb.2.2⟩
            simp [ha]
          · rw [if_neg hb, mul_zero]
      rw [hL, hR]
  | slotIn j' =>
    have hne : j ≠ j' := fun e => hY.1 (by rw [e])
    rw [op1_slotIn_eq_envRegOp P R oL rL hoL hrL j' A]
    exact envRegOp_commute hne M _
  | slotOut j' =>
    have hne : j ≠ j' := fun e => hY.2 (by rw [e])
    rw [op1_slotOut_eq_envRegOp P R oL rL hoL hrL j' A]
    exact envRegOp_commute hne M _

private def defaultSurvRec {k : ℕ} {des : Design (TC.Dat k)} : SampleRec des → SurvRec des
  | none => .discard
  | some (ku, kv) => .sampled ku kv

private theorem defaultSurvRec_sample {k : ℕ} {des : Design (TC.Dat k)} (x : SampleRec des) :
    (defaultSurvRec x).sample = x := by
  cases x <;> rfl

/-- Universal fiber-collapse lemma: summing `(envTensorOn S (unsampStepKraus rs))ᴴ * G *
envTensorOn S (unsampStepKraus rs)` over all `rs` refining `r` on `S` (and fixed to `rs₀` off `S`)
recovers `G` whenever `G` commutes with every masked register in `S`. -/
private theorem sum_unsamp_envTensorOn_conj {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (des : Design (TC.Dat k)) (mask : Fin P.L → Bool)
    (r : SampleSeq P.L des) (rs₀ : Fin P.L → SurvRec des)
    (S : Finset (Fin P.L)) (hrs₀ : ∀ j, j ∉ S → (rs₀ j).sample = r j)
    (G : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)))
    (hG : ∀ j ∈ S, mask j = true → ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute G (envRegOp (X := Out × P.Junk) (R := R) j M)) :
    ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
        (fun j => (rs j).sample) = r ∧ ∀ j, j ∉ S → rs j = rs₀ j),
      (envTensorOn P R S (fun j => unsampStepKraus des P.pattern mask j (rs j)))ᴴ * G *
        envTensorOn P R S (fun j => unsampStepKraus des P.pattern mask j (rs j)) = G := by
  induction S using Finset.induction_on generalizing rs₀ with
  | empty =>
    have hf : Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
        (fun j => (rs j).sample) = r ∧ ∀ j, j ∉ (∅ : Finset (Fin P.L)) → rs j = rs₀ j) = {rs₀} := by
      ext rs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        not_false_eq_true, forall_const, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ => funext h, fun h => by subst h; exact ⟨funext fun j => hrs₀ j (Finset.notMem_empty j), fun _ => rfl⟩⟩
    rw [hf, Finset.sum_singleton, envTensorOn_empty, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]
  | insert j S hj ih =>
    let F_ins := Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
      (fun i => (rs i).sample) = r ∧ ∀ i, i ∉ insert j S → rs i = rs₀ i)
    let F_x := Finset.univ.filter (fun x : SurvRec des => x.sample = r j)
    let F_S := Finset.univ.filter (fun rs' : Fin P.L → SurvRec des =>
      (fun i => (rs' i).sample) = r ∧ ∀ i, i ∉ S → rs' i = Function.update rs₀ j (defaultSurvRec (r j)) i)
    have hbij : ∑ rs ∈ F_ins,
        (envTensorOn P R (insert j S) (fun i => unsampStepKraus des P.pattern mask i (rs i)))ᴴ * G *
          envTensorOn P R (insert j S) (fun i => unsampStepKraus des P.pattern mask i (rs i)) =
        ∑ rs' ∈ F_S, ∑ x ∈ F_x,
          (envTensorOn P R (insert j S)
            (fun i => unsampStepKraus des P.pattern mask i (Function.update rs' j x i)))ᴴ * G *
          envTensorOn P R (insert j S)
            (fun i => unsampStepKraus des P.pattern mask i (Function.update rs' j x i)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun rs _ => (Function.update rs j (defaultSurvRec (r j)), rs j))
        ?_ ?_ ?_ ?_
      · intro rs hrs
        rcases (Finset.mem_filter.mp hrs).2 with ⟨hsamp, hrest⟩
        refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, congrFun hsamp j⟩⟩
        · funext i
          by_cases hij : i = j
          · subst hij; simp [defaultSurvRec_sample]
          · simpa [Function.update_of_ne hij] using congrFun hsamp i
        · intro i hi
          by_cases hij : i = j
          · subst hij; simp
          · dsimp only; rw [Function.update_of_ne hij, Function.update_of_ne hij]
            exact hrest i (by simp [Finset.mem_insert, hij, hi])
      · intro rs₁ _ rs₂ _ h
        have h1 : Function.update rs₁ j (defaultSurvRec (r j)) =
            Function.update rs₂ j (defaultSurvRec (r j)) := congrArg Prod.fst h
        have h2 : rs₁ j = rs₂ j := congrArg Prod.snd h
        funext i
        by_cases hij : i = j
        · subst hij; exact h2
        · have := congrFun h1 i
          simpa [Function.update_of_ne hij] using this
      · rintro ⟨rs', x⟩ hmem
        rcases Finset.mem_product.1 hmem with ⟨hrs', hx⟩
        rcases (Finset.mem_filter.mp hrs').2 with ⟨hsamp, hrest⟩
        have hxs : x.sample = r j := (Finset.mem_filter.mp hx).2
        refine ⟨Function.update rs' j x, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · funext i
          by_cases hij : i = j
          · subst hij; simpa using hxs
          · simpa [Function.update_of_ne hij] using congrFun hsamp i
        · intro i hi
          have hij : i ≠ j := fun e => hi (e ▸ Finset.mem_insert_self j S)
          have hiS : i ∉ S := fun hS => hi (Finset.mem_insert_of_mem hS)
          have h1 := hrest i hiS
          dsimp only at h1
          rw [Function.update_of_ne hij, h1, Function.update_of_ne hij]
        · refine Prod.ext ?_ (by simp)
          funext i
          by_cases hij : i = j
          · subst hij
            dsimp only
            rw [Function.update_self]
            have h1 := hrest i hj
            dsimp only at h1
            rw [Function.update_self] at h1
            exact h1.symm
          · simp [Function.update_of_ne hij]
      · intro rs _
        have heq : Function.update (Function.update rs j (defaultSurvRec (r j))) j (rs j) = rs := by
          funext i; by_cases hij : i = j <;> simp [hij]
        simp [heq]
    have hinner : ∀ rs' ∈ F_S,
        ∑ x ∈ F_x,
          (envTensorOn P R (insert j S)
            (fun i => unsampStepKraus des P.pattern mask i (Function.update rs' j x i)))ᴴ * G *
          envTensorOn P R (insert j S)
            (fun i => unsampStepKraus des P.pattern mask i (Function.update rs' j x i)) =
        (envTensorOn P R S (fun i => unsampStepKraus des P.pattern mask i (rs' i)))ᴴ * G *
          envTensorOn P R S (fun i => unsampStepKraus des P.pattern mask i (rs' i)) := by
      intro rs' _
      let T := envTensorOn P R S (fun i => unsampStepKraus des P.pattern mask i (rs' i))
      have hterm : ∀ x ∈ F_x,
          (envTensorOn P R (insert j S)
            (fun i => unsampStepKraus des P.pattern mask i (Function.update rs' j x i)))ᴴ * G *
          envTensorOn P R (insert j S)
            (fun i => unsampStepKraus des P.pattern mask i (Function.update rs' j x i)) =
          Tᴴ * (envRegOp (X := Out × P.Junk) (R := R) j
            ((unsampStepKraus des P.pattern mask j x)ᴴ * unsampStepKraus des P.pattern mask j x) * G) *
          T := by
        intro x _
        rw [envTensorOn_insert P R hj]
        have hT : envTensorOn P R S
            (fun i => unsampStepKraus des P.pattern mask i (Function.update rs' j x i)) = T :=
          envTensorOn_congr P R S fun i hi => by
            have hij : i ≠ j := fun e => hj (e ▸ hi)
            simp [Function.update_of_ne hij]
        rw [hT, Function.update_self]
        let E := envRegOp (X := Out × P.Junk) (R := R) j (unsampStepKraus des P.pattern mask j x)
        have hcomm : Commute G E := by
          cases hm : mask j
          · cases x <;> simp [E, unsampStepKraus, hm, envRegOp_one, envRegOp_zero,
              Commute.one_right, Commute.zero_right]
          · exact hG j (Finset.mem_insert_self j S) hm _
        calc (E * T)ᴴ * G * (E * T)
            = Tᴴ * (Eᴴ * (G * E)) * T := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Tᴴ * (Eᴴ * E * G) * T := by
              rw [hcomm.eq]; simp only [Matrix.mul_assoc]
          _ = Tᴴ * (envRegOp (X := Out × P.Junk) (R := R) j
                ((unsampStepKraus des P.pattern mask j x)ᴴ * unsampStepKraus des P.pattern mask j x) * G) *
              T := by
              rw [envRegOp_conjTranspose, ← envRegOp_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
        ← envRegOp_sum, unsampStepKraus_fiber_complete des P.pattern mask j r, envRegOp_one,
        Matrix.one_mul]
    rw [hbij, Finset.sum_congr rfl hinner]
    refine ih (Function.update rs₀ j (defaultSurvRec (r j))) ?_ ?_
    · intro i hi
      by_cases hij : i = j
      · subst hij; simp [defaultSurvRec_sample]
      · rw [Function.update_of_ne hij]
        exact hrs₀ i (by simp [Finset.mem_insert, hij, hi])
    · intro i hi hmi M
      exact hG i (Finset.mem_insert_of_mem hi) hmi M

private theorem re_star_dotProduct_conj_sum {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (des : Design (TC.Dat k)) (mask : Fin P.L → Bool)
    (r : SampleSeq P.L des)
    (G : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)))
    (hG : ∀ j, mask j = true → ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute G (envRegOp (X := Out × P.Junk) (R := R) j M))
    (w : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
        (star (unsampOut P R des mask rs *ᵥ w) ⬝ᵥ
          (G *ᵥ (unsampOut P R des mask rs *ᵥ w))).re =
      (star w ⬝ᵥ (G *ᵥ w)).re := by
  have hsum := sum_unsamp_envTensorOn_conj P R des mask r (fun j => defaultSurvRec (r j))
    Finset.univ (fun j hj => absurd (Finset.mem_univ j) hj) G (fun j _ hmj M => hG j hmj M)
  have hf : Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
      (fun j => (rs j).sample) = r ∧ ∀ j, j ∉ (Finset.univ : Finset (Fin P.L)) →
        rs j = defaultSurvRec (r j)) =
      Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r) := by
    ext rs; simp
  rw [hf] at hsum
  simp_rw [envTensorOn_univ] at hsum
  have hl : ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
      (star (unsampOut P R des mask rs *ᵥ w) ⬝ᵥ
        (G *ᵥ (unsampOut P R des mask rs *ᵥ w))).re =
      (star w ⬝ᵥ ((∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
        (fun j => (rs j).sample) = r),
        (unsampOut P R des mask rs)ᴴ * G * unsampOut P R des mask rs) *ᵥ w)).re := by
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun rs _ => ?_
    congr 1
    calc star (unsampOut P R des mask rs *ᵥ w) ⬝ᵥ (G *ᵥ (unsampOut P R des mask rs *ᵥ w))
        = star w ⬝ᵥ ((unsampOut P R des mask rs)ᴴ *ᵥ (G *ᵥ (unsampOut P R des mask rs *ᵥ w))) := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
      _ = star w ⬝ᵥ (((unsampOut P R des mask rs)ᴴ * G * unsampOut P R des mask rs) *ᵥ w) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hl]
  exact congrArg (fun M => (star w ⬝ᵥ (M *ᵥ w)).re) hsum

private theorem envTensorOn_split_slot {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    (i : Fin P.L) (K : Fin P.L → CMatrix (Option (LA ⊕ LB))) :
    envTensorOut P R K =
      envTensorOn P R (Finset.univ.erase i) K * envRegOp (X := Out × P.Junk) (R := R) i (K i) := by
  have hins : insert i (Finset.univ.erase i) = Finset.univ := Finset.insert_erase (Finset.mem_univ i)
  have hsplit := envTensorOn_insert P R (Finset.notMem_erase i (Finset.univ : Finset (Fin P.L))) K
  rw [hins, envTensorOn_univ] at hsplit
  rw [hsplit]
  exact (commute_envTensorOn P R (Finset.univ.erase i) K fun j hj =>
    envRegOp_commute (Finset.ne_of_mem_erase hj).symm _ _).eq

private theorem regDirWord_isProj {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) (S A : Finset (TC.Addr L)) {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1) :
    (regDirWord ℛ S A z).IsHermitian ∧
      regDirWord ℛ S A z * regDirWord ℛ S A z = regDirWord ℛ S A z := by
  let f : TC.Addr L → Matrix Ω Ω ℂ :=
    fun a => ℛ.op1 a (if a ∈ A then Matrix.vecMulVec z (star z) else 1 - Matrix.vecMulVec z (star z))
  have hPz_h : (Matrix.vecMulVec z (star z)).IsHermitian :=
    (Matrix.posSemidef_vecMulVec_self_star z).isHermitian
  have hPz_p : Matrix.vecMulVec z (star z) * Matrix.vecMulVec z (star z) =
      Matrix.vecMulVec z (star z) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hz, one_smul]
  have hf_h : ∀ a, (f a).IsHermitian := fun a =>
    ℛ.op1_isHermitian a (by split_ifs; exact hPz_h; exact Matrix.isHermitian_one.sub hPz_h)
  have hf_p : ∀ a, f a * f a = f a := fun a => by
    dsimp only [f]; rw [← ℛ.op1_mul]; congr 1; split_ifs
    · exact hPz_p
    · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPz_p]; abel
  have haux : ∀ T : Finset (TC.Addr L),
      let W := T.noncommProd f (fun _ _ _ _ h => ℛ.op1_commute h _ _)
      W.IsHermitian ∧ W * W = W := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simp [Matrix.isHermitian_one]
    | insert a T ha ih =>
      dsimp only at ih ⊢
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
      let W := T.noncommProd f (fun _ _ _ _ h => ℛ.op1_commute h _ _)
      have hcomm : Commute (f a) W := by
        refine Finset.noncommProd_induction _ _ _ (p := fun M => Commute (f a) M)
          (fun _ _ hx hy => hx.mul_right hy) (Commute.one_right _) fun b hb => ?_
        exact ℛ.op1_commute (fun e => ha (by rwa [e])) _ _
      constructor
      · show (f a * W)ᴴ = f a * W
        rw [Matrix.conjTranspose_mul, ih.1.eq, (hf_h a).eq, hcomm.symm.eq]
      · calc (f a * W) * (f a * W)
            = f a * (W * f a) * W := by simp only [Matrix.mul_assoc]
          _ = f a * (f a * W) * W := by rw [hcomm.symm.eq]
          _ = (f a * f a) * (W * W) := by simp only [Matrix.mul_assoc]
          _ = f a * W := by rw [hf_p a, ih.2]
  exact haux S

end LAppUncorrectedAux

/-! ### Masked surviving addresses and `unsampOut` register bridge -/

section UnsampBridge

variable {k L : ℕ}

/-- The masked surviving slots of `rs`: those slots `j` with `mask j = true` and
`rs j = .survive`. -/
def maskedSurvSlots {des : Design (TC.Dat k)} (mask : Fin L → Bool)
    (rs : Fin L → SurvRec des) : Finset (Fin L) :=
  Finset.univ.filter fun j : Fin L => mask j = true ∧ rs j = .survive

/-- The register addresses of the masked surviving slots of list `ℓ`. -/
def maskedSurvAddrs {des : Design (TC.Dat k)} (ℓ : SampleList) (mask : Fin L → Bool)
    (rs : Fin L → SurvRec des) : Finset (TC.Addr L) :=
  (maskedSurvSlots mask rs).image (listAddr ℓ)

theorem card_maskedSurvAddrs {des : Design (TC.Dat k)} (ℓ : SampleList) (mask : Fin L → Bool)
    (rs : Fin L → SurvRec des) :
    (maskedSurvAddrs ℓ mask rs).card = (maskedSurvSlots mask rs).card :=
  Finset.card_image_of_injective _ (listAddr_injective ℓ)

/-- For `uncorrMask pat s`, `.slotOut s` never belongs to `maskedSurvAddrs .v (uncorrMask pat s) rs`
(for any `rs`), since every masked slot `t` satisfies `t < s`. -/
theorem slotOut_not_mem_maskedSurvAddrs_uncorrMask {des : Design (TC.Dat k)}
    (pat : Fin L → Bool) (s : Fin L) (rs : Fin L → SurvRec des) :
    TC.Addr.slotOut s ∉ maskedSurvAddrs .v (uncorrMask pat s) rs := by
  simp only [maskedSurvAddrs, maskedSurvSlots, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, listAddr, uncorrMask_eq_true, TC.Addr.slotOut.injEq]
  rintro ⟨t, ⟨⟨hlt, -⟩, -⟩, rfl⟩
  exact Nat.lt_irrefl _ hlt

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]

/-- **Per-sample norm preservation of `unsampOut`**: summing `‖unsampOut rs *ᵥ w‖²` over all
records `rs` refining a fixed sample sequence `r` recovers `‖w‖²`. -/
theorem sum_normSq_unsampOut_fiber
    (des : Design (TC.Dat k)) (mask : Fin P.L → Bool) (r : SampleSeq P.L des)
    (w : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
        ∑ ω, ‖(unsampOut P R des mask rs *ᵥ w) ω‖ ^ 2 =
      ∑ ω, ‖w ω‖ ^ 2 := by
  have h := LAppUncorrectedAux.re_star_dotProduct_conj_sum P R des mask r 1
    (fun _ _ _ => Commute.one_left _) w
  simpa only [Matrix.one_mulVec, LAppUncorrectedAux.re_star_dotProduct_eq_sum_norm_sq] using h

/-- Any operator commuting with every masked environment register commutes with `unsampOut`
(used for `B j r` in `uncorrected_coherent` and for `F(Y)` on box-`A` slots in `LAppSignedF`). -/
theorem commute_unsampOut_of_envRegOp
    (des : Design (TC.Dat k)) (mask : Fin P.L → Bool) (rs : Fin P.L → SurvRec des)
    {B : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k))}
    (hB : ∀ j, mask j = true → ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute B (envRegOp (X := Out × P.Junk) (R := R) j M)) :
    Commute B (unsampOut P R des mask rs) := by
  unfold unsampOut
  rw [← LAppUncorrectedAux.envTensorOn_univ]
  refine LAppUncorrectedAux.commute_envTensorOn P R Finset.univ _ fun j _ => ?_
  cases hm : mask j
  · cases rs j <;> simp [unsampStepKraus, hm, envRegOp_one,
      LAppUncorrectedAux.envRegOp_zero, Commute.one_right, Commute.zero_right]
  · exact hB j hm _

/-- **`unsampOut` commutes with `ℛ.op1 Y M`** whenever `Y` is disjoint from every masked slot. -/
theorem unsampOut_commute_op1
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (mask : Fin P.L → Bool)
    {Y : TC.Addr P.L} (hY : ∀ j, mask j = true → Y ≠ .slotIn j ∧ Y ≠ .slotOut j)
    (M : CMatrix (TC.Dat k)) (rs : Fin P.L → SurvRec des) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    Commute (unsampOut P R des mask rs) (ℛ.op1 Y M) := by
  intro ℛ
  refine (commute_unsampOut_of_envRegOp P R des mask rs fun j hmj N => ?_).symm
  exact (LAppUncorrectedAux.envRegOp_commute_op1 P R oL rL hoL hrL j (hY j hmj) N M).symm

/-- **Fiber marginalization of `ℛ.op1 Y M` through `unsampOut`**: when `Y` is disjoint from all
masked slots, summing `⟨unsampOut rs *ᵥ w, ℛ.op1 Y M (unsampOut rs *ᵥ w)⟩` over `{rs | rs.sample = r}`
recovers `⟨w, ℛ.op1 Y M w⟩`. -/
theorem sum_unsampOut_op1_eq
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (mask : Fin P.L → Bool)
    {Y : TC.Addr P.L} (hY : ∀ j, mask j = true → Y ≠ .slotIn j ∧ Y ≠ .slotOut j)
    (M : CMatrix (TC.Dat k)) (r : SampleSeq P.L des)
    (w : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
        (star (unsampOut P R des mask rs *ᵥ w) ⬝ᵥ
          (ℛ.op1 Y M *ᵥ (unsampOut P R des mask rs *ᵥ w))).re =
      (star w ⬝ᵥ (ℛ.op1 Y M *ᵥ w)).re := by
  intro ℛ
  refine LAppUncorrectedAux.re_star_dotProduct_conj_sum P R des mask r (ℛ.op1 Y M)
    (fun j hmj N => ?_) w
  exact (LAppUncorrectedAux.envRegOp_commute_op1 P R oL rL hoL hrL j (hY j hmj) N M).symm

/-- Every vector after `unsampOut rs` is supported on configurations carrying all masked surviving
registers `maskedSurvAddrs ℓ mask rs`. -/
theorem regPresProj_mulVec_unsampOut
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (ℓ : SampleList) (mask : Fin P.L → Bool)
    (rs : Fin P.L → SurvRec des) (w : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    regPresProj (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL)
        (maskedSurvAddrs ℓ mask rs) *ᵥ (unsampOut P R des mask rs *ᵥ w) =
      unsampOut P R des mask rs *ᵥ w := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  suffices h : regPresProj ℛ (maskedSurvAddrs ℓ mask rs) * unsampOut P R des mask rs =
      unsampOut P R des mask rs by
    rw [Matrix.mulVec_mulVec, h]
  have hsingle : ∀ a ∈ maskedSurvAddrs ℓ mask rs,
      ℛ.op1 a 1 * unsampOut P R des mask rs = unsampOut P R des mask rs := by
    intro a ha
    rcases Finset.mem_image.1 ha with ⟨j, hj, rfl⟩
    rcases (Finset.mem_filter.mp hj).2 with ⟨hmj, hrj⟩
    unfold unsampOut
    rw [LAppUncorrectedAux.envTensorOn_split_slot P R j]
    have hcomm : Commute (ℛ.op1 (listAddr ℓ j) 1)
        (LAppUncorrectedAux.envTensorOn P R (Finset.univ.erase j)
          (fun i => unsampStepKraus des P.pattern mask i (rs i))) := by
      refine (LAppUncorrectedAux.commute_envTensorOn P R (Finset.univ.erase j) _ fun i hi => ?_)
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hne : listAddr ℓ j ≠ .slotIn i ∧ listAddr ℓ j ≠ .slotOut i := by
        cases ℓ <;> simp [listAddr, hij.symm]
      exact (LAppUncorrectedAux.envRegOp_commute_op1 P R oL rL hoL hrL i hne _ 1).symm
    rw [← Matrix.mul_assoc, hcomm.eq, Matrix.mul_assoc]
    congr 1
    simp only [unsampStepKraus, hrj, hmj, if_true]
    have h1 := envRegOp_ordPairOp_liftList_eq P R oL rL hoL hrL (P.pattern j) ℓ j 1
    rw [liftList_one] at h1
    exact h1.symm
  unfold regPresProj
  refine Finset.noncommProd_induction (p := fun M => M * unsampOut P R des mask rs =
      unsampOut P R des mask rs) _ _ _ ?_ (Matrix.one_mul _) hsingle
  intro a b ha hb
  rw [Matrix.mul_assoc, hb, ha]

/-- **Exact match between `regCountProj` and `dirTestOut`** for `unsampOut` on a uniform-parity
mask `mask` (mirror of `LAppCounts.regCountProj_survOut_eq_sum_dirTestOut`). -/
theorem regCountProj_unsampOut_eq_sum_dirTestOut
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (ℓ : SampleList) (mask : Fin P.L → Bool)
    (transp : Bool) (htransp : ∀ i, mask i = true → decide (ℓ = .v ∧ P.pattern i = true) = transp)
    {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1) (rs : Fin P.L → SurvRec des)
    (w : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) (K : ℕ) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let z_in : TC.Dat k → ℂ := if transp then star z else z
    (star (unsampOut P R des mask rs *ᵥ w) ⬝ᵥ
        (regCountProj ℛ (maskedSurvAddrs ℓ mask rs) z K *ᵥ
          (unsampOut P R des mask rs *ᵥ w))).re =
      ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → DirTestRec des =>
          (fun j => (rd j).toSurv) = rs ∧ hitCount rd = K),
        ∑ ω, ‖(dirTestOut P R des ℓ (Matrix.vecMulVec z_in (star z_in)) rd *ᵥ
          (unsampOut P R des mask rs *ᵥ w)) ω‖ ^ 2 := by
  intro ℛ z_in
  by_cases hkill : ∃ j, mask j = false ∧ rs j = .survive
  · rcases hkill with ⟨j, hmj, hrj⟩
    have h0 : unsampOut P R des mask rs = 0 :=
      LAppUncorrectedAux.envTensorOut_eq_zero_of_eq_zero P R (j := j)
        (by simp [unsampStepKraus, hmj, hrj])
    simp [h0]
  · push Not at hkill
    have hzin : star z_in ⬝ᵥ z_in = 1 := by
      dsimp only [z_in]; split_ifs
      · rwa [star_star, dotProduct_comm]
      · exact hz
    have hmatch : ∀ rd : Fin P.L → DirTestRec des, (fun j => (rd j).toSurv) = rs →
        let A := (Finset.univ.filter fun j : Fin P.L => rd j = .survHit).image (listAddr ℓ)
        dirTestOut P R des ℓ (Matrix.vecMulVec z_in (star z_in)) rd * unsampOut P R des mask rs =
          regDirWord ℛ (maskedSurvAddrs ℓ mask rs) A z * unsampOut P R des mask rs := by
      intro rd hrd A
      have hfactor : ∀ (T : Finset (Fin P.L)),
          LAppUncorrectedAux.envTensorOn P R T
              (fun j => dirTestStepKraus des P.pattern ℓ (Matrix.vecMulVec z_in (star z_in)) j (rd j)) *
            unsampOut P R des mask rs =
          (T.filter fun j => j ∈ maskedSurvSlots mask rs).noncommProd
              (fun j => ℛ.op1 (listAddr ℓ j)
                (if listAddr ℓ j ∈ A then Matrix.vecMulVec z (star z)
                 else 1 - Matrix.vecMulVec z (star z)))
              (fun _ _ _ _ h => ℛ.op1_commute (fun e => h (listAddr_injective ℓ e)) _ _) *
            unsampOut P R des mask rs := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          simp [LAppUncorrectedAux.envTensorOn_empty]
        | insert j T hj ih =>
          rw [LAppUncorrectedAux.envTensorOn_insert P R hj, Matrix.mul_assoc, ih]
          by_cases hjs : j ∈ maskedSurvSlots mask rs
          · rcases (Finset.mem_filter.mp hjs).2 with ⟨hmj, hrj⟩
            rw [Finset.filter_insert, if_pos hjs,
              Finset.noncommProd_insert_of_notMem _ _ _ _ (by simp [hj])]
            have hstep_single :
                envRegOp (X := Out × P.Junk) (R := R) j
                    (dirTestStepKraus des P.pattern ℓ (Matrix.vecMulVec z_in (star z_in)) j (rd j)) *
                  unsampOut P R des mask rs =
                ℛ.op1 (listAddr ℓ j)
                    (if listAddr ℓ j ∈ A then Matrix.vecMulVec z (star z)
                     else 1 - Matrix.vecMulVec z (star z)) *
                  unsampOut P R des mask rs := by
              have hzeff_eq : (if ℓ = .v ∧ P.pattern j = true then star z_in else z_in) = z := by
                have ht := htransp j hmj
                by_cases hp : ℓ = .v ∧ P.pattern j = true
                · rw [if_pos hp]; simp [hp] at ht; simp [z_in, ← ht]
                · rw [if_neg hp]; simp [hp] at ht; simp [z_in, ← ht]
              have htoS : (rd j).toSurv = .survive := by rw [congrFun hrd j]; exact hrj
              have hmat : dirTestStepKraus des P.pattern ℓ (Matrix.vecMulVec z_in (star z_in)) j (rd j) =
                  ordPairOp (P.pattern j) (liftList ℓ
                    (if listAddr ℓ j ∈ A then Matrix.vecMulVec z (star z)
                     else 1 - Matrix.vecMulVec z (star z))) := by
                cases hdj : rd j with
                | sampled ku kv => simp [hdj, DirTestRec.toSurv] at htoS
                | discard => simp [hdj, DirTestRec.toSurv] at htoS
                | survMiss =>
                  have hnotA : listAddr ℓ j ∉ A := by
                    simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                    rintro ⟨j', hj', he⟩
                    have := listAddr_injective ℓ he
                    subst this; simp [hdj] at hj'
                  rw [if_neg hnotA, dirTestStepKraus_vecMulVec_miss des P.pattern ℓ hzin j, hzeff_eq]
                | survHit =>
                  have hinA : listAddr ℓ j ∈ A :=
                    Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hdj⟩, rfl⟩
                  rw [if_pos hinA, dirTestStepKraus_vecMulVec_hit des P.pattern ℓ hzin j, hzeff_eq]
              unfold unsampOut
              rw [hmat, LAppUncorrectedAux.envTensorOn_split_slot P R j]
              let Pj : CMatrix (TC.Dat k) :=
                if listAddr ℓ j ∈ A then Matrix.vecMulVec z (star z) else 1 - Matrix.vecMulVec z (star z)
              let Krs : Fin P.L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
                fun i => unsampStepKraus des P.pattern mask i (rs i)
              have hcomm1 : Commute (envRegOp (X := Out × P.Junk) (R := R) j
                    (ordPairOp (P.pattern j) (liftList ℓ Pj)))
                  (LAppUncorrectedAux.envTensorOn P R (Finset.univ.erase j) Krs) :=
                LAppUncorrectedAux.commute_envTensorOn P R (Finset.univ.erase j) Krs fun i hi =>
                  envRegOp_commute (Finset.ne_of_mem_erase hi).symm _ _
              have hcomm2 : Commute (ℛ.op1 (listAddr ℓ j) Pj)
                  (LAppUncorrectedAux.envTensorOn P R (Finset.univ.erase j) Krs) :=
                LAppUncorrectedAux.commute_envTensorOn P R (Finset.univ.erase j) Krs fun i hi =>
                  (LAppUncorrectedAux.envRegOp_commute_op1 P R oL rL hoL hrL i
                    (by cases ℓ <;> simp [listAddr, (Finset.ne_of_mem_erase hi).symm]) _ _).symm
              rw [← Matrix.mul_assoc, hcomm1.eq, Matrix.mul_assoc, ← Matrix.mul_assoc (ℛ.op1 _ _),
                hcomm2.eq, Matrix.mul_assoc]
              congr 1
              simp only [unsampStepKraus, hrj, hmj, if_true]
              rw [← envRegOp_mul, ordPairOp_mul_one,
                envRegOp_ordPairOp_liftList_eq P R oL rL hoL hrL (P.pattern j) ℓ j]
            have hcommP : Commute
                (envRegOp (X := Out × P.Junk) (R := R) j
                  (dirTestStepKraus des P.pattern ℓ (Matrix.vecMulVec z_in (star z_in)) j (rd j)))
                ((T.filter fun i => i ∈ maskedSurvSlots mask rs).noncommProd
                  (fun i => ℛ.op1 (listAddr ℓ i)
                    (if listAddr ℓ i ∈ A then Matrix.vecMulVec z (star z)
                     else 1 - Matrix.vecMulVec z (star z)))
                  (fun _ _ _ _ h => ℛ.op1_commute (fun e => h (listAddr_injective ℓ e)) _ _)) := by
              refine Finset.noncommProd_induction _ _ _
                (p := fun M => Commute (envRegOp (X := Out × P.Junk) (R := R) j
                  (dirTestStepKraus des P.pattern ℓ (Matrix.vecMulVec z_in (star z_in)) j (rd j))) M)
                (fun _ _ hx hy => hx.mul_right hy) (Commute.one_right _) fun i hi => ?_
              have hij : i ≠ j := fun e => hj (e ▸ (Finset.mem_filter.mp hi).1)
              exact LAppUncorrectedAux.envRegOp_commute_op1 P R oL rL hoL hrL j
                (by cases ℓ <;> simp [listAddr, hij]) _ _
            have hcommQ : Commute
                ((T.filter fun i => i ∈ maskedSurvSlots mask rs).noncommProd
                  (fun i => ℛ.op1 (listAddr ℓ i)
                    (if listAddr ℓ i ∈ A then Matrix.vecMulVec z (star z)
                     else 1 - Matrix.vecMulVec z (star z)))
                  (fun _ _ _ _ h => ℛ.op1_commute (fun e => h (listAddr_injective ℓ e)) _ _))
                (ℛ.op1 (listAddr ℓ j)
                  (if listAddr ℓ j ∈ A then Matrix.vecMulVec z (star z)
                   else 1 - Matrix.vecMulVec z (star z))) := by
              refine Finset.noncommProd_induction _ _ _
                (p := fun M => Commute M (ℛ.op1 (listAddr ℓ j)
                  (if listAddr ℓ j ∈ A then Matrix.vecMulVec z (star z)
                   else 1 - Matrix.vecMulVec z (star z))))
                (fun _ _ hx hy => hx.mul_left hy) (Commute.one_left _) fun i hi => ?_
              have hij : i ≠ j := fun e => hj (e ▸ (Finset.mem_filter.mp hi).1)
              exact ℛ.op1_commute (fun e => hij (listAddr_injective ℓ e)) _ _
            rw [← Matrix.mul_assoc, hcommP.eq, Matrix.mul_assoc, hstep_single,
              ← Matrix.mul_assoc, hcommQ.eq, Matrix.mul_assoc]
          · rw [Finset.filter_insert, if_neg hjs]
            have hnotS : rs j ≠ .survive := by
              intro hs
              cases hm : mask j
              · exact hkill j hm hs
              · exact hjs (Finset.mem_filter.2 ⟨Finset.mem_univ j, hm, hs⟩)
            have htoS : (rd j).toSurv ≠ .survive := by rw [congrFun hrd j]; exact hnotS
            have h1 : dirTestStepKraus des P.pattern ℓ (Matrix.vecMulVec z_in (star z_in)) j (rd j) = 1 := by
              cases hdj : rd j with
              | sampled _ _ => rfl
              | discard => rfl
              | survMiss => simp [hdj, DirTestRec.toSurv] at htoS
              | survHit => simp [hdj, DirTestRec.toSurv] at htoS
            rw [h1, envRegOp_one, Matrix.one_mul]
      have htot := hfactor Finset.univ
      rw [LAppUncorrectedAux.envTensorOn_univ] at htot
      have hprod_img : ∀ S : Finset (Fin P.L),
          (S.image (listAddr ℓ)).noncommProd
              (fun a => ℛ.op1 a (if a ∈ A then Matrix.vecMulVec z (star z) else 1 - Matrix.vecMulVec z (star z)))
              (fun _ _ _ _ h => ℛ.op1_commute h _ _) =
            S.noncommProd
              (fun j => ℛ.op1 (listAddr ℓ j)
                (if listAddr ℓ j ∈ A then Matrix.vecMulVec z (star z) else 1 - Matrix.vecMulVec z (star z)))
              (fun _ _ _ _ h => ℛ.op1_commute (fun e => h (listAddr_injective ℓ e)) _ _) := by
        intro S; induction S using Finset.induction_on with
        | empty => simp
        | insert j S hj ih =>
          rw [Finset.image_insert, Finset.noncommProd_insert_of_notMem _ _ _ _
              (fun hm => by rcases Finset.mem_image.1 hm with ⟨j', hj', he⟩; exact hj ((listAddr_injective ℓ he) ▸ hj')),
            Finset.noncommProd_insert_of_notMem _ _ _ _ hj, ih]
      change dirTestOut P R des ℓ (Matrix.vecMulVec z_in (star z_in)) rd * unsampOut P R des mask rs = _
      unfold dirTestOut
      rw [htot]
      congr 1
      unfold regDirWord maskedSurvAddrs
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hprod_img]
    unfold regCountProj
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_bij
      (fun A _ j => if rs j = .survive then
          if listAddr ℓ j ∈ A then .survHit else .survMiss
        else match rs j with
          | .sampled ku kv => .sampled ku kv
          | .discard => .discard
          | .survive => .survMiss) ?_ ?_ ?_ ?_
    · intro A hA
      rcases Finset.mem_powersetCard.1 hA with ⟨hsub, hcard⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
      · funext j; cases hrj : rs j <;> simp [DirTestRec.toSurv, hrj]
        split_ifs <;> rfl
      · unfold hitCount
        have hflt : (Finset.univ.filter fun j : Fin P.L =>
            (if rs j = .survive then if listAddr ℓ j ∈ A then .survHit else .survMiss
             else match rs j with
               | .sampled ku kv => .sampled ku kv | .discard => .discard | .survive => .survMiss) =
              DirTestRec.survHit).image (listAddr ℓ) = A := by
          ext a; constructor
          · intro ha
            rcases Finset.mem_image.1 ha with ⟨j, hj, rfl⟩
            have hjj := (Finset.mem_filter.mp hj).2
            cases hrj : rs j <;> simp [hrj] at hjj
            exact hjj
          · intro ha
            rcases Finset.mem_image.1 (hsub ha) with ⟨j, hj, rfl⟩
            rcases (Finset.mem_filter.mp hj).2 with ⟨_, hrj⟩
            exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, by simp [hrj, ha]⟩, rfl⟩
        exact calc (Finset.univ.filter fun i : Fin P.L =>
            (if rs i = .survive then if listAddr ℓ i ∈ A then .survHit else .survMiss
             else match rs i with
               | .sampled ku kv => .sampled ku kv | .discard => .discard | .survive => .survMiss) =
              DirTestRec.survHit).card
            = ((Finset.univ.filter fun i : Fin P.L =>
                (if rs i = .survive then if listAddr ℓ i ∈ A then .survHit else .survMiss
                 else match rs i with
                   | .sampled ku kv => .sampled ku kv | .discard => .discard | .survive => .survMiss) =
                  DirTestRec.survHit).image (listAddr ℓ)).card :=
              (Finset.card_image_of_injective _ (listAddr_injective ℓ)).symm
          _ = A.card := congrArg Finset.card hflt
          _ = K := hcard
    · intro A₁ hA₁ A₂ hA₂ heq
      ext a
      rcases Finset.mem_powersetCard.1 hA₁ with ⟨hs₁, _⟩
      rcases Finset.mem_powersetCard.1 hA₂ with ⟨hs₂, _⟩
      constructor
      · intro ha
        rcases Finset.mem_image.1 (hs₁ ha) with ⟨j, hj, rfl⟩
        rcases (Finset.mem_filter.mp hj).2 with ⟨_, hrj⟩
        simpa [hrj, ha] using congrFun heq j
      · intro ha
        rcases Finset.mem_image.1 (hs₂ ha) with ⟨j, hj, rfl⟩
        rcases (Finset.mem_filter.mp hj).2 with ⟨_, hrj⟩
        simpa [hrj, ha] using (congrFun heq j).symm
    · intro rd hrd
      rcases (Finset.mem_filter.mp hrd).2 with ⟨hS, hhc⟩
      let A := (Finset.univ.filter fun j : Fin P.L => rd j = .survHit).image (listAddr ℓ)
      refine ⟨A, Finset.mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
      · intro a ha
        rcases Finset.mem_image.1 ha with ⟨j, hj, rfl⟩
        have hdj := (Finset.mem_filter.mp hj).2
        have hrj : rs j = .survive := by rw [← congrFun hS j, hdj]; rfl
        have hmj : mask j = true := by
          cases hm : mask j
          · exact absurd hrj (hkill j hm)
          · rfl
        exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hmj, hrj⟩, rfl⟩
      · rw [Finset.card_image_of_injective _ (listAddr_injective ℓ)]
        exact hhc
      · funext j
        have hto : (rd j).toSurv = rs j := congrFun hS j
        cases hdj : rd j <;> simp [hdj, DirTestRec.toSurv] at hto ⊢
        · rw [← hto]; simp
        · rw [← hto]; simp
        · rw [← hto]
          have hnotA : listAddr ℓ j ∉ A := by
            simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            rintro ⟨j', hj', he⟩
            have := listAddr_injective ℓ he
            subst this; simp [hdj] at hj'
          simp [hnotA]
        · rw [← hto]
          have hinA : listAddr ℓ j ∈ A :=
            Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hdj⟩, rfl⟩
          simp [hinA]
    · intro A hA
      let rd : Fin P.L → DirTestRec des := fun j =>
        if rs j = .survive then if listAddr ℓ j ∈ A then .survHit else .survMiss
        else match rs j with
          | .sampled ku kv => .sampled ku kv
          | .discard => .discard
          | .survive => .survMiss
      have hrd : (fun j => (rd j).toSurv) = rs := by
        funext j; dsimp only [rd]; cases hrj : rs j <;> simp [DirTestRec.toSurv]; split_ifs <;> rfl
      have hAeq : (Finset.univ.filter fun j : Fin P.L => rd j = .survHit).image (listAddr ℓ) = A := by
        rcases Finset.mem_powersetCard.1 hA with ⟨hsub, _⟩
        ext a; constructor
        · intro ha
          rcases Finset.mem_image.1 ha with ⟨j, hj, rfl⟩
          have hjj := (Finset.mem_filter.mp hj).2
          dsimp only [rd] at hjj
          cases hrj : rs j <;> simp [hrj] at hjj
          exact hjj
        · intro ha
          rcases Finset.mem_image.1 (hsub ha) with ⟨j, hj, rfl⟩
          rcases (Finset.mem_filter.mp hj).2 with ⟨_, hrj⟩
          exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, by simp [rd, hrj, ha]⟩, rfl⟩
      have hm := hmatch rd hrd
      rw [hAeq] at hm
      obtain ⟨hQh, hQp⟩ := LAppUncorrectedAux.regDirWord_isProj ℛ (maskedSurvAddrs ℓ mask rs) A hz
      rw [LAppUncorrectedAux.re_star_dotProduct_mulVec_eq_norm_sq_of_proj hQh hQp,
        Matrix.mulVec_mulVec, ← hm, ← Matrix.mulVec_mulVec]

/-- **Undoing the unweighted projective split on a general slot-indexed sum** (for `LAppSignedF`
`[H21]` and `undo_unsamp_bellSum`): if `G i` commutes with every other masked environment register
`j ≠ i`, then summing `⟨unsampOut rs *ᵥ w, G i (unsampOut rs *ᵥ w)⟩` over `i ∈ maskedSurvSlots`
and `{rs | rs.sample = r}` equals the sum over unsampled masked slots `i` of
`⟨o_i w, G i (o_i w)⟩`. -/
theorem undo_unsamp_sum
    (des : Design (TC.Dat k)) (mask : Fin P.L → Bool)
    (G : Fin P.L → CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)))
    (hG : ∀ i j, mask i = true → mask j = true → j ≠ i →
      ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
        Commute (G i) (envRegOp (X := Out × P.Junk) (R := R) j M))
    (r : SampleSeq P.L des) (w : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
        ∑ i ∈ maskedSurvSlots mask rs,
          (star (unsampOut P R des mask rs *ᵥ w) ⬝ᵥ
            (G i *ᵥ (unsampOut P R des mask rs *ᵥ w))).re =
      ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
        (star (ordSideOp P R k i *ᵥ w) ⬝ᵥ
          (G i *ᵥ (ordSideOp P R k i *ᵥ w))).re := by
  have hswap :
      ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
          ∑ i ∈ maskedSurvSlots mask rs,
            (star (unsampOut P R des mask rs *ᵥ w) ⬝ᵥ
              (G i *ᵥ (unsampOut P R des mask rs *ᵥ w))).re =
        ∑ i : Fin P.L,
          ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
              (fun j => (rs j).sample) = r ∧ mask i = true ∧ rs i = .survive),
            (star (unsampOut P R des mask rs *ᵥ w) ⬝ᵥ
              (G i *ᵥ (unsampOut P R des mask rs *ᵥ w))).re := by
    simp_rw [maskedSurvSlots, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : (fun j => (i j).sample) = r <;> simp [h1]
  rw [hswap, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : mask i = true ∧ r i = none
  · rw [if_pos hi]
    let rs₀ : Fin P.L → SurvRec des :=
      Function.update (fun j => LAppUncorrectedAux.defaultSurvRec (r j)) i .survive
    have hf : Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
        (fun j => (rs j).sample) = r ∧ mask i = true ∧ rs i = .survive) =
        Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
          (fun j => (rs j).sample) = r ∧ ∀ j, j ∉ Finset.univ.erase i → rs j = rs₀ j) := by
      ext rs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        and_true, not_not, hi.1]
      constructor
      · rintro ⟨hs, hri⟩
        refine ⟨hs, fun j hj => ?_⟩
        rw [hj]; simp [rs₀, hri]
      · rintro ⟨hs, hrest⟩
        exact ⟨hs, by simpa [rs₀] using hrest i rfl⟩
    rw [hf]
    have hsum := LAppUncorrectedAux.sum_unsamp_envTensorOn_conj P R des mask r rs₀
      (Finset.univ.erase i)
      (fun j hj => by
        have hji : j = i := by by_contra h; exact hj (Finset.mem_erase.2 ⟨h, Finset.mem_univ j⟩)
        subst hji; simp [rs₀, SurvRec.sample, hi.2])
      (G i)
      (fun j hj hmj M => hG i j hi.1 hmj (Finset.ne_of_mem_erase hj) M)
    have hl : ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
        (fun j => (rs j).sample) = r ∧ ∀ j, j ∉ Finset.univ.erase i → rs j = rs₀ j),
        (star (unsampOut P R des mask rs *ᵥ w) ⬝ᵥ
          (G i *ᵥ (unsampOut P R des mask rs *ᵥ w))).re =
        (star (ordSideOp P R k i *ᵥ w) ⬝ᵥ
          ((∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
              (fun j => (rs j).sample) = r ∧ ∀ j, j ∉ Finset.univ.erase i → rs j = rs₀ j),
            (LAppUncorrectedAux.envTensorOn P R (Finset.univ.erase i)
              (fun j => unsampStepKraus des P.pattern mask j (rs j)))ᴴ * G i *
              LAppUncorrectedAux.envTensorOn P R (Finset.univ.erase i)
                (fun j => unsampStepKraus des P.pattern mask j (rs j))) *ᵥ
            (ordSideOp P R k i *ᵥ w))).re := by
      rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun rs hrs => ?_
      have hri : rs i = .survive := by
        simpa [rs₀] using (Finset.mem_filter.mp hrs).2.2 i (Finset.notMem_erase i _)
      let T := LAppUncorrectedAux.envTensorOn P R (Finset.univ.erase i)
        (fun j => unsampStepKraus des P.pattern mask j (rs j))
      have hsplit : unsampOut P R des mask rs = T * ordSideOp P R k i := by
        unfold unsampOut
        rw [LAppUncorrectedAux.envTensorOn_split_slot P R i]
        simp [T, unsampStepKraus, hri, hi.1, ordSideOp]
      congr 1
      calc star (unsampOut P R des mask rs *ᵥ w) ⬝ᵥ
              (G i *ᵥ (unsampOut P R des mask rs *ᵥ w))
          = star (T *ᵥ (ordSideOp P R k i *ᵥ w)) ⬝ᵥ
              (G i *ᵥ (T *ᵥ (ordSideOp P R k i *ᵥ w))) := by
            rw [hsplit, ← Matrix.mulVec_mulVec]
        _ = star (ordSideOp P R k i *ᵥ w) ⬝ᵥ
              (Tᴴ *ᵥ (G i *ᵥ (T *ᵥ (ordSideOp P R k i *ᵥ w)))) := by
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
        _ = star (ordSideOp P R k i *ᵥ w) ⬝ᵥ
              ((Tᴴ * G i * T) *ᵥ (ordSideOp P R k i *ᵥ w)) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hl, hsum]
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun rs hrs => ?_
    exfalso
    rcases (Finset.mem_filter.mp hrs).2 with ⟨hs, hmi, hri⟩
    exact hi ⟨hmi, by rw [← congrFun hs i, hri]; rfl⟩

/-- **Undoing the unweighted projective split on a Bell sum**: for any fixed sample `r`, center `Y`
disjoint from all masked slots, and any vector `w`, summing the Bell tests over
`maskedSurvAddrs ℓ mask rs` and `{rs | rs.sample = r}` equals the sum over unsampled masked slots
`i` of `⟨o_i w, Φ_{Y, listAddr ℓ i} (o_i w)⟩`. -/
theorem undo_unsamp_bellSum
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (ℓ : SampleList) (mask : Fin P.L → Bool)
    {Y : TC.Addr P.L} (hY : ∀ j, mask j = true → Y ≠ .slotIn j ∧ Y ≠ .slotOut j)
    (r : SampleSeq P.L des) (w : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
        ∑ a' ∈ maskedSurvAddrs ℓ mask rs,
          (star (unsampOut P R des mask rs *ᵥ w) ⬝ᵥ
            (ℛ.bellAt Y a' *ᵥ (unsampOut P R des mask rs *ᵥ w))).re =
      ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
        (star (ordSideOp P R k i *ᵥ w) ⬝ᵥ
          (ℛ.bellAt Y (listAddr ℓ i) *ᵥ (ordSideOp P R k i *ᵥ w))).re := by
  intro ℛ
  simp_rw [maskedSurvAddrs, Finset.sum_image (listAddr_injective ℓ).injOn]
  refine undo_unsamp_sum P R des mask (fun i => ℛ.bellAt Y (listAddr ℓ i)) ?_ r w
  intro i j hmi hmj hji M
  have hY' : Y ≠ listAddr ℓ i := by
    cases ℓ with
    | uA => exact (hY i hmi).1
    | uB => exact (hY i hmi).1
    | v  => exact (hY i hmi).2
  dsimp only
  rw [ℛ.bellAt_eq_sum_pauli hY']
  apply Commute.smul_left
  apply Commute.sum_left
  intro Pidx _
  apply Commute.mul_left
  · exact (LAppUncorrectedAux.envRegOp_commute_op1 P R oL rL hoL hrL j (hY j hmj) M _).symm
  · have hne : listAddr ℓ i ≠ .slotIn j ∧ listAddr ℓ i ≠ .slotOut j := by
      cases ℓ <;> simp [listAddr, hji.symm]
    exact (LAppUncorrectedAux.envRegOp_commute_op1 P R oL rL hoL hrL j hne M _).symm

end UnsampBridge

/-! ### Uncorrected Bell-test bounds (`eq:uncorrected`, `[H14]`) -/

section UncorrectedBounds

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
  (hoL : oL.Lawful) (hrL : rL.Lawful)
  (des : Design (TC.Dat k))

open Classical in
/-- **Abstract / coherent-sum-ready uncorrected Bell-test bound** (`[H14]` (1)–(5),
`eq:uncorrected`): for any sample-indexed vector family `ξ r` on `LC.OmegaOut` (a single history
or a coherent sum of modified histories), any good sample event `G ⊆ Good des P.pattern HP.T₀ K_good`,
two-sided directional count-deviation tail `ε_dir` on `G`, and bad-sample squared mass `ε_bad` on
`Gᶜ`, bounds `∑_r ∑_{t < s, B, r t = none} ⟨o_t ξ r, E_{st}(r) (o_t ξ r)⟩` with no loss on the
good part. -/
theorem uncorrected_of_tails {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8)
    {K_good : ℝ} (hK0 : 0 ≤ K_good) (hKlam : K_good * cs.lam ≤ 1 / 4)
    (s : Fin P.L)
    (ξ : SampleSeq P.L des → LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (G : Finset (SampleSeq P.L des))
    (hG : ∀ r ∈ G, r ∈ Good des P.pattern HP.T₀ K_good)
    {d u α ε_dir ε_bad : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) (hα : 0 < α)
    (hdir : ∀ z ∈ sphereNet (TC.Dat k),
      let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
      ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) ∈ G),
        ∑ K ∈ (Finset.range ((maskedSurvAddrs .v (uncorrMask P.pattern s) rs).card + 1)).filter
            (fun K : ℕ =>
              d < |(K : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z|),
          (star (unsampOut P R des (uncorrMask P.pattern s) rs *ᵥ ξ (fun j => (rs j).sample)) ⬝ᵥ
            (regCountProj ℛ (maskedSurvAddrs .v (uncorrMask P.pattern s) rs)
                (star (WithLp.ofLp z)) K *ᵥ
              (unsampOut P R des (uncorrMask P.pattern s) rs *ᵥ
                ξ (fun j => (rs j).sample)))).re ≤ ε_dir)
    (hbad : ∑ r ∈ Gᶜ, ∑ ω, ‖ξ r ω‖ ^ 2 ≤ ε_bad) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let n : ℝ := (2 : ℝ) ^ k
    let mMax : ℕ := 2 * HP.m
    let M_norm : ℝ := 2 * (HP.m : ℝ) * n
    ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L =>
        uncorrMask P.pattern s t = true ∧ r t = none),
        (star (ordSideOp P R k t *ᵥ ξ r) ⬝ᵥ
          (EstSample ℛ des P.pattern HP.a s t r *ᵥ (ordSideOp P R k t *ᵥ ξ r))).re ≤
      ((1 / (2 * cs.lam) + (25 / 4 : ℝ) * K_good) * HP.b +
        (25 / 4 : ℝ) * (2 * (d + u) / n +
          α / n * ((n ^ 2 + mMax) * (n ^ 2 + mMax + 1) + (n + M_norm) ^ 2) +
          ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
            Real.exp (-(u ^ 2 / (2 * (n + mMax + u)))))) * (∑ r, ∑ ω, ‖ξ r ω‖ ^ 2) +
      (25 / 8 : ℝ) * ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) * ε_dir +
      (75 / 2 : ℝ) * (HP.m : ℝ) * ε_bad := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  let n : ℝ := (2 : ℝ) ^ k
  let mMax : ℕ := 2 * HP.m
  let M_norm : ℝ := 2 * (HP.m : ℝ) * n
  have hn_pos : 0 < n := by positivity
  have hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
    have hL' : (P.L : ℝ) ≤ 2 * (HP.b * 4 ^ k) := by
      calc (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
        _ = 2 * (HP.b * 4 ^ k) := by rw [HP.hm]
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    refine (mul_le_mul_of_nonneg_left hL' HP.a_pos.le).trans_eq ?_
    rw [TC.HighParams.a, TC.HighParams.T₀, h4]
    field_simp [HP.b_pos.ne', hn_pos.ne']
  have hlam_eq : HP.a * HP.T₀ = cs.lam := div_mul_cancel₀ cs.lam HP.T₀_pos.ne'
  have hRv_norm : ∀ r : SampleSeq P.L des,
      ‖ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r)‖ ≤ 5 / 2 := fun r =>
    (LAppBellWordsAux.norm_op1_le ℛ (.slotOut s) _).trans
      ((norm_Rv_le des P.pattern HP.a HP.a_pos.le cs.lam_pos.le hbd s r).trans (by linarith))
  have hRv_h : ∀ r : SampleSeq P.L des,
      (ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r)).IsHermitian := fun r =>
    ℛ.op1_isHermitian (.slotOut s) (normWeight_isHermitian (Ci_isHermitian des P.pattern HP.a .v s r))
  let mask := uncorrMask P.pattern s
  let S : (Fin P.L → SurvRec des) → Finset (TC.Addr P.L) := maskedSurvAddrs .v mask
  let M : (Fin P.L → SurvRec des) → CMatrix (TC.Dat k) :=
    fun rs => SiVPart des P.pattern true s (fun j => (rs j).sample)
  let ξ_rs : (Fin P.L → SurvRec des) → LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
    fun rs => unsampOut P R des mask rs *ᵥ ξ (fun j => (rs j).sample)
  let η : (Fin P.L → SurvRec des) → LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
    fun rs => ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s (fun j => (rs j).sample)) *ᵥ ξ_rs rs
  let G_rs : Finset (Fin P.L → SurvRec des) :=
    Finset.univ.filter (fun rs => (fun j => (rs j).sample) ∈ G)
  have hη_norm : ∀ rs, ∑ ω, ‖η rs ω‖ ^ 2 ≤ (25 / 4 : ℝ) * ∑ ω, ‖ξ_rs rs ω‖ ^ 2 := fun rs => by
    calc ∑ ω, ‖η rs ω‖ ^ 2
        ≤ ‖ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s (fun j => (rs j).sample))‖ ^ 2 *
            ∑ ω, ‖ξ_rs rs ω‖ ^ 2 := LAppUncorrectedAux.sum_norm_sq_mulVec_le _ _
      _ ≤ (5 / 2 : ℝ) ^ 2 * ∑ ω, ‖ξ_rs rs ω‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have := hRv_norm (fun j => (rs j).sample)
          nlinarith [norm_nonneg (ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s (fun j => (rs j).sample)))]
      _ = (25 / 4 : ℝ) * ∑ ω, ‖ξ_rs rs ω‖ ^ 2 := by norm_num
  have hfiber_norm : ∑ rs, ∑ ω, ‖ξ_rs rs ω‖ ^ 2 = ∑ r, ∑ ω, ‖ξ r ω‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun rs : Fin P.L → SurvRec des => fun j => (rs j).sample) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have heq : ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
          (fun j => (rs j).sample) = r), ∑ ω, ‖ξ_rs rs ω‖ ^ 2 =
        ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
          (fun j => (rs j).sample) = r), ∑ ω, ‖(unsampOut P R des mask rs *ᵥ ξ r) ω‖ ^ 2 :=
      Finset.sum_congr rfl fun rs hrs => by
        simp only [ξ_rs, (Finset.mem_filter.mp hrs).2]
    rw [heq, sum_normSq_unsampOut_fiber P R des mask r (ξ r)]
  have hfiber_bad : ∑ rs ∈ G_rsᶜ, ∑ ω, ‖ξ_rs rs ω‖ ^ 2 = ∑ r ∈ Gᶜ, ∑ ω, ‖ξ r ω‖ ^ 2 := by
    have hsub : G_rsᶜ = Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
        (fun j => (rs j).sample) ∈ Gᶜ) := by ext rs; simp [G_rs]
    rw [hsub, ← Finset.sum_fiberwise_of_maps_to (s := _) (t := Gᶜ)
      (g := fun rs : Fin P.L → SurvRec des => fun j => (rs j).sample)
      (fun rs hrs => (Finset.mem_filter.mp hrs).2)]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hflt : (Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
          (fun j => (rs j).sample) ∈ Gᶜ)).filter
          (fun rs => (fun j => (rs j).sample) = r) =
        Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
          (fun j => (rs j).sample) = r) := by
      ext rs; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hr, h⟩⟩
    rw [hflt]
    have heq : ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
          (fun j => (rs j).sample) = r), ∑ ω, ‖ξ_rs rs ω‖ ^ 2 =
        ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
          (fun j => (rs j).sample) = r), ∑ ω, ‖(unsampOut P R des mask rs *ᵥ ξ r) ω‖ ^ 2 :=
      Finset.sum_congr rfl fun rs hrs => by simp only [ξ_rs, (Finset.mem_filter.mp hrs).2]
    rw [heq, sum_normSq_unsampOut_fiber P R des mask r (ξ r)]
  have hY : ∀ rs, TC.Addr.slotOut s ∉ S rs := slotOut_not_mem_maskedSurvAddrs_uncorrMask P.pattern s
  have hmMax : ∀ rs, (S rs).card ≤ mMax := fun rs => by
    rw [show (S rs).card = (maskedSurvSlots mask rs).card from card_maskedSurvAddrs .v mask rs]
    exact (Finset.card_filter_le _ _).trans (by simpa using hL)
  have hM_norm : ∀ rs, ‖M rs‖ ≤ M_norm := fun rs =>
    (norm_SiVPart_le des P.pattern true s _).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hL) hn_pos.le)
  have hsupp : ∀ rs ∈ G_rs, regPresProj ℛ (S rs) *ᵥ η rs = η rs := fun rs _ => by
    dsimp only [η]
    rw [Matrix.mulVec_mulVec, (regPresProj_commute_op1 ℛ (S rs) (hY rs) _).eq,
      ← Matrix.mulVec_mulVec, regPresProj_mulVec_unsampOut]
  have hdir_η : ∀ z ∈ sphereNet (TC.Dat k),
      ∑ rs ∈ G_rs,
        ∑ K ∈ (Finset.range ((S rs).card + 1)).filter
            (fun K : ℕ => d < |(K : ℝ) - reQuad (M rs) z|),
          (star (η rs) ⬝ᵥ (regCountProj ℛ (S rs) (star (WithLp.ofLp z)) K *ᵥ η rs)).re ≤
      (25 / 4 : ℝ) * ε_dir := fun z hz => by
    have hz1 : star (star (WithLp.ofLp z)) ⬝ᵥ star (WithLp.ofLp z) = 1 :=
      LAppCountsAAux.star_star_dotProduct_star_eq_one
        (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz))
    have hpt : ∀ rs K,
        (star (η rs) ⬝ᵥ (regCountProj ℛ (S rs) (star (WithLp.ofLp z)) K *ᵥ η rs)).re ≤
          (25 / 4 : ℝ) *
            (star (ξ_rs rs) ⬝ᵥ (regCountProj ℛ (S rs) (star (WithLp.ofLp z)) K *ᵥ ξ_rs rs)).re := by
      intro rs K
      let Q := regCountProj ℛ (S rs) (star (WithLp.ofLp z)) K
      have hQh := regCountProj_isHermitian ℛ (S rs) (star (WithLp.ofLp z)) K
      have hQp : Q * Q = Q := by simpa using regCountProj_mul_regCountProj ℛ (S rs) hz1 K K
      have hcomm : Commute Q (ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s (fun j => (rs j).sample))) :=
        regCountProj_commute_op1 ℛ (S rs) (hY rs) _ K _
      rw [LAppUncorrectedAux.re_star_dotProduct_mulVec_eq_norm_sq_of_proj hQh hQp,
        LAppUncorrectedAux.re_star_dotProduct_mulVec_eq_norm_sq_of_proj hQh hQp]
      dsimp only [η]
      rw [Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec]
      calc ∑ ω, ‖(ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s (fun j => (rs j).sample)) *ᵥ
              (Q *ᵥ ξ_rs rs)) ω‖ ^ 2
          ≤ ‖ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s (fun j => (rs j).sample))‖ ^ 2 *
              ∑ ω, ‖(Q *ᵥ ξ_rs rs) ω‖ ^ 2 := LAppUncorrectedAux.sum_norm_sq_mulVec_le _ _
        _ ≤ (5 / 2 : ℝ) ^ 2 * ∑ ω, ‖(Q *ᵥ ξ_rs rs) ω‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            have := hRv_norm (fun j => (rs j).sample)
            nlinarith [norm_nonneg (ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s (fun j => (rs j).sample)))]
        _ = (25 / 4 : ℝ) * ∑ ω, ‖(Q *ᵥ ξ_rs rs) ω‖ ^ 2 := by norm_num
    calc ∑ rs ∈ G_rs, ∑ K ∈ _, (star (η rs) ⬝ᵥ (regCountProj ℛ (S rs) _ K *ᵥ η rs)).re
        ≤ ∑ rs ∈ G_rs, ∑ K ∈ _, (25 / 4 : ℝ) *
            (star (ξ_rs rs) ⬝ᵥ (regCountProj ℛ (S rs) _ K *ᵥ ξ_rs rs)).re :=
          Finset.sum_le_sum fun rs _ => Finset.sum_le_sum fun K _ => hpt rs K
      _ = (25 / 4 : ℝ) * ∑ rs ∈ G_rs, ∑ K ∈ _,
            (star (ξ_rs rs) ⬝ᵥ (regCountProj ℛ (S rs) _ K *ᵥ ξ_rs rs)).re := by
          simp_rw [← Finset.mul_sum]; rfl
      _ ≤ (25 / 4 : ℝ) * ε_dir := mul_le_mul_of_nonneg_left (hdir z hz) (by norm_num)
  have hbad_η : ∑ rs ∈ G_rsᶜ, ∑ ω, ‖η rs ω‖ ^ 2 ≤ (25 / 4 : ℝ) * ε_bad := by
    calc ∑ rs ∈ G_rsᶜ, ∑ ω, ‖η rs ω‖ ^ 2
        ≤ ∑ rs ∈ G_rsᶜ, (25 / 4 : ℝ) * ∑ ω, ‖ξ_rs rs ω‖ ^ 2 :=
          Finset.sum_le_sum fun rs _ => hη_norm rs
      _ = (25 / 4 : ℝ) * ∑ rs ∈ G_rsᶜ, ∑ ω, ‖ξ_rs rs ω‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (25 / 4 : ℝ) * ∑ r ∈ Gᶜ, ∑ ω, ‖ξ r ω‖ ^ 2 := by rw [hfiber_bad]
      _ ≤ (25 / 4 : ℝ) * ε_bad := mul_le_mul_of_nonneg_left hbad (by norm_num)
  have hbell := bellSum_sub_of_count_tails ℛ (.slotOut s) S hY hmMax M
    (fun rs => SiVPart_isHermitian des P.pattern true s _)
    (by positivity) hM_norm η G_rs hsupp hd hu hα hdir_η hbad_η
  have hLHS : ∑ rs, ∑ a ∈ S rs, (star (η rs) ⬝ᵥ (ℛ.bellAt (.slotOut s) a *ᵥ η rs)).re =
      ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => mask t = true ∧ r t = none),
        (star (ordSideOp P R k t *ᵥ ξ r) ⬝ᵥ
          (EstSample ℛ des P.pattern HP.a s t r *ᵥ (ordSideOp P R k t *ᵥ ξ r))).re := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun rs : Fin P.L → SurvRec des => fun j => (rs j).sample) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have heq : ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
          (fun j => (rs j).sample) = r),
          ∑ a ∈ S rs, (star (η rs) ⬝ᵥ (ℛ.bellAt (.slotOut s) a *ᵥ η rs)).re =
        ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
          (fun j => (rs j).sample) = r),
          ∑ t ∈ maskedSurvSlots mask rs,
            (star (unsampOut P R des mask rs *ᵥ ξ r) ⬝ᵥ
              (EstSample ℛ des P.pattern HP.a s t r *ᵥ
                (unsampOut P R des mask rs *ᵥ ξ r))).re := by
      refine Finset.sum_congr rfl fun rs hrs => ?_
      have hsr : (fun j => (rs j).sample) = r := (Finset.mem_filter.mp hrs).2
      rw [show S rs = (maskedSurvSlots mask rs).image (listAddr .v) from rfl,
        Finset.sum_image (listAddr_injective .v).injOn]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [η, ξ_rs, hsr, listAddr, EstSample, sampleE]
      have hh := (hRv_h r).eq
      congr 1
      calc star (ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r) *ᵥ
              (unsampOut P R des mask rs *ᵥ ξ r)) ⬝ᵥ
            (ℛ.bellAt (.slotOut s) (.slotOut t) *ᵥ
              (ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r) *ᵥ
                (unsampOut P R des mask rs *ᵥ ξ r)))
          = star (unsampOut P R des mask rs *ᵥ ξ r) ⬝ᵥ
              ((ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r))ᴴ *ᵥ
                (ℛ.bellAt (.slotOut s) (.slotOut t) *ᵥ
                  (ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r) *ᵥ
                    (unsampOut P R des mask rs *ᵥ ξ r)))) := by
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
        _ = star (unsampOut P R des mask rs *ᵥ ξ r) ⬝ᵥ
              ((ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r) *
                ℛ.bellAt (.slotOut s) (.slotOut t) *
                ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r)) *ᵥ
                (unsampOut P R des mask rs *ᵥ ξ r)) := by
            rw [hh, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [heq]
    refine undo_unsamp_sum P R des mask (fun t => EstSample ℛ des P.pattern HP.a s t r) ?_ r (ξ r)
    intro t j hmt hmj hjt N
    have hjs : j ≠ s := fun e => by
      have h1 := ((uncorrMask_eq_true P.pattern s j).1 hmj).1
      rw [e] at h1; exact Nat.lt_irrefl _ h1
    have hst : s ≠ t := fun e => by
      have h1 := ((uncorrMask_eq_true P.pattern s t).1 hmt).1
      rw [e] at h1; exact Nat.lt_irrefl _ h1
    dsimp only
    rw [EstSample_eq_pauli_sum ℛ des P.pattern HP.a hst r]
    apply Commute.smul_left
    apply Commute.sum_left
    intro Midx _
    apply Commute.mul_left
    · exact (LAppUncorrectedAux.envRegOp_commute_op1 P R oL rL hoL hrL j
        (by simp [hjs.symm]) N _).symm
    · exact (LAppUncorrectedAux.envRegOp_commute_op1 P R oL rL hoL hrL j
        (by simp [hjt.symm]) N _).symm
  have hMsum : ∑ rs, n⁻¹ * (star (η rs) ⬝ᵥ (ℛ.op1 (.slotOut s) (M rs) *ᵥ η rs)).re =
      ∑ r, n⁻¹ * (star (ξ r) ⬝ᵥ
        (ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r * SiVPart des P.pattern true s r *
          Rv des P.pattern HP.a s r) *ᵥ ξ r)).re := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun rs : Fin P.L → SurvRec des => fun j => (rs j).sample) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have heq : ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
          (fun j => (rs j).sample) = r),
          (star (η rs) ⬝ᵥ (ℛ.op1 (.slotOut s) (M rs) *ᵥ η rs)).re =
        ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
          (fun j => (rs j).sample) = r),
          (star (unsampOut P R des mask rs *ᵥ ξ r) ⬝ᵥ
            (ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r * SiVPart des P.pattern true s r *
              Rv des P.pattern HP.a s r) *ᵥ (unsampOut P R des mask rs *ᵥ ξ r))).re := by
      refine Finset.sum_congr rfl fun rs hrs => ?_
      have hsr : (fun j => (rs j).sample) = r := (Finset.mem_filter.mp hrs).2
      simp only [η, ξ_rs, M, hsr]
      have hR := (hRv_h r).eq
      congr 1
      calc star (ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r) *ᵥ
              (unsampOut P R des mask rs *ᵥ ξ r)) ⬝ᵥ
            (ℛ.op1 (.slotOut s) (SiVPart des P.pattern true s r) *ᵥ
              (ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r) *ᵥ
                (unsampOut P R des mask rs *ᵥ ξ r)))
          = star (unsampOut P R des mask rs *ᵥ ξ r) ⬝ᵥ
              ((ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r))ᴴ *ᵥ
                (ℛ.op1 (.slotOut s) (SiVPart des P.pattern true s r) *ᵥ
                  (ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r) *ᵥ
                    (unsampOut P R des mask rs *ᵥ ξ r)))) := by
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
        _ = star (unsampOut P R des mask rs *ᵥ ξ r) ⬝ᵥ
              (ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r * SiVPart des P.pattern true s r *
                Rv des P.pattern HP.a s r) *ᵥ (unsampOut P R des mask rs *ᵥ ξ r)) := by
            rw [hR, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← ℛ.op1_mul, ← ℛ.op1_mul,
              Matrix.mul_assoc]
    rw [heq]
    exact sum_unsampOut_op1_eq P R oL rL hoL hrL des mask
      (fun j hmj => ⟨by simp, by
        intro he
        exact Nat.lt_irrefl _ ((uncorrMask_eq_true P.pattern s j).1 hmj |> fun h =>
          (TC.Addr.slotOut.inj he ▸ h.1))⟩)
      _ r (ξ r)
  have hMle : ∑ r, n⁻¹ * (star (ξ r) ⬝ᵥ
        (ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r * SiVPart des P.pattern true s r *
          Rv des P.pattern HP.a s r) *ᵥ ξ r)).re ≤
      (1 / (2 * cs.lam) + (25 / 4 : ℝ) * K_good) * HP.b * (∑ r, ∑ ω, ‖ξ r ω‖ ^ 2) +
        (25 / 2 : ℝ) * (HP.m : ℝ) * ε_bad := by
    rw [← Finset.sum_add_sum_compl G]
    have hgood_part : ∑ r ∈ G, n⁻¹ * (star (ξ r) ⬝ᵥ
          (ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r * SiVPart des P.pattern true s r *
            Rv des P.pattern HP.a s r) *ᵥ ξ r)).re ≤
        (1 / (2 * cs.lam) + (25 / 4 : ℝ) * K_good) * HP.b * (∑ r ∈ G, ∑ ω, ‖ξ r ω‖ ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      have hmat := Rv_mul_SiVPart_mul_Rv_le_on_good des P.pattern HP.a_pos HP.T₀_pos hK0 hlam
        hlam_eq hKlam hbd (hG r hr) s
      have hlift := LAppCountsAAux.lens_op_mono (ℛ.lawful (.slotOut s)) hmat
      have h1 : (star (ξ r) ⬝ᵥ
          (ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r * SiVPart des P.pattern true s r *
            Rv des P.pattern HP.a s r) *ᵥ ξ r)).re ≤
          (1 / (2 * cs.lam) + (25 / 4 : ℝ) * K_good) * HP.T₀ * ∑ ω, ‖ξ r ω‖ ^ 2 := by
        have hre : (star (ξ r) ⬝ᵥ
            (ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r * SiVPart des P.pattern true s r *
              Rv des P.pattern HP.a s r) *ᵥ ξ r)).re ≤
            (star (ξ r) ⬝ᵥ
              (ℛ.op1 (.slotOut s)
                ((((1 / (2 * cs.lam) + (25 / 4 : ℝ) * K_good) * HP.T₀ : ℝ) : ℂ) • 1) *ᵥ ξ r)).re := by
          have := reQuad_nonneg (Matrix.le_iff.1 hlift) (WithLp.toLp 2 (ξ r))
          rw [reQuad_toLp, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] at this
          exact this
        refine hre.trans ?_
        rw [ℛ.op1_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
        have hc0 : 0 ≤ (1 / (2 * cs.lam) + (25 / 4 : ℝ) * K_good) * HP.T₀ :=
          mul_nonneg (add_nonneg (div_nonneg zero_le_one (mul_nonneg (by norm_num) cs.lam_pos.le))
            (mul_nonneg (by norm_num) hK0)) HP.T₀_pos.le
        refine mul_le_mul_of_nonneg_left ?_ hc0
        have hp := LAppUncorrectedAux.re_star_dotProduct_mulVec_le_norm_mul (ℛ.op1 (.slotOut s) 1) (ξ r)
        refine hp.trans ?_
        have hone : ‖(1 : CMatrix (TC.Dat k))‖ ≤ 1 := by
          rw [Matrix.l2_opNorm_def]
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
        have hno : ‖ℛ.op1 (.slotOut s) (1 : CMatrix (TC.Dat k))‖ ≤ 1 :=
          (LAppBellWordsAux.norm_op1_le ℛ (.slotOut s) 1).trans hone
        calc ‖ℛ.op1 (.slotOut s) (1 : CMatrix (TC.Dat k))‖ * ∑ ω, ‖ξ r ω‖ ^ 2
            ≤ 1 * ∑ ω, ‖ξ r ω‖ ^ 2 := mul_le_mul_of_nonneg_right hno (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = ∑ ω, ‖ξ r ω‖ ^ 2 := one_mul _
      calc n⁻¹ * (star (ξ r) ⬝ᵥ _).re
          ≤ n⁻¹ * ((1 / (2 * cs.lam) + (25 / 4 : ℝ) * K_good) * HP.T₀ * ∑ ω, ‖ξ r ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hn_pos.le)
        _ = (1 / (2 * cs.lam) + (25 / 4 : ℝ) * K_good) * HP.b * ∑ ω, ‖ξ r ω‖ ^ 2 := by
            rw [TC.HighParams.T₀]
            field_simp [hn_pos.ne']
            dsimp only [n]
            ring
    have hbad_part : ∑ r ∈ Gᶜ, n⁻¹ * (star (ξ r) ⬝ᵥ
          (ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r * SiVPart des P.pattern true s r *
            Rv des P.pattern HP.a s r) *ᵥ ξ r)).re ≤
        (25 / 2 : ℝ) * (HP.m : ℝ) * ε_bad := by
      calc ∑ r ∈ Gᶜ, n⁻¹ * (star (ξ r) ⬝ᵥ _).re
          ≤ ∑ r ∈ Gᶜ, (25 / 2 : ℝ) * (HP.m : ℝ) * ∑ ω, ‖ξ r ω‖ ^ 2 := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hRn : ‖Rv des P.pattern HP.a s r‖ ≤ 5 / 2 :=
              (norm_Rv_le des P.pattern HP.a HP.a_pos.le cs.lam_pos.le hbd s r).trans (by linarith)
            have hMn : ‖SiVPart des P.pattern true s r‖ ≤ 2 * (HP.m : ℝ) * n :=
              (norm_SiVPart_le des P.pattern true s r).trans
                (mul_le_mul_of_nonneg_right (by exact_mod_cast hL) hn_pos.le)
            have hprod : ‖ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r *
                SiVPart des P.pattern true s r * Rv des P.pattern HP.a s r)‖ ≤
                (25 / 2 : ℝ) * (HP.m : ℝ) * n := by
              refine (LAppBellWordsAux.norm_op1_le ℛ (.slotOut s) _).trans ?_
              calc ‖Rv des P.pattern HP.a s r * SiVPart des P.pattern true s r *
                      Rv des P.pattern HP.a s r‖
                  ≤ ‖Rv des P.pattern HP.a s r * SiVPart des P.pattern true s r‖ *
                      ‖Rv des P.pattern HP.a s r‖ := norm_mul_le _ _
                _ ≤ ‖Rv des P.pattern HP.a s r‖ * ‖SiVPart des P.pattern true s r‖ *
                      ‖Rv des P.pattern HP.a s r‖ :=
                    mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
                _ ≤ (5 / 2 : ℝ) * (2 * (HP.m : ℝ) * n) * (5 / 2 : ℝ) := by
                    have h1 := mul_le_mul hRn hMn (norm_nonneg _) (by norm_num)
                    exact mul_le_mul h1 hRn (norm_nonneg _) (by positivity)
                _ = (25 / 2 : ℝ) * (HP.m : ℝ) * n := by ring
            have hq := LAppUncorrectedAux.re_star_dotProduct_mulVec_le_norm_mul
              (ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r * SiVPart des P.pattern true s r *
                Rv des P.pattern HP.a s r)) (ξ r)
            calc n⁻¹ * (star (ξ r) ⬝ᵥ _).re
                ≤ n⁻¹ * (((25 / 2 : ℝ) * (HP.m : ℝ) * n) * ∑ ω, ‖ξ r ω‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left
                    (hq.trans (mul_le_mul_of_nonneg_right hprod (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
                    (inv_nonneg.2 hn_pos.le)
              _ = (25 / 2 : ℝ) * (HP.m : ℝ) * ∑ ω, ‖ξ r ω‖ ^ 2 := by
                  field_simp [hn_pos.ne']
        _ = (25 / 2 : ℝ) * (HP.m : ℝ) * ∑ r ∈ Gᶜ, ∑ ω, ‖ξ r ω‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (25 / 2 : ℝ) * (HP.m : ℝ) * ε_bad := mul_le_mul_of_nonneg_left hbad (by positivity)
    have hG_le : ∑ r ∈ G, ∑ ω, ‖ξ r ω‖ ^ 2 ≤ ∑ r, ∑ ω, ‖ξ r ω‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hc_nn : 0 ≤ (1 / (2 * cs.lam) + (25 / 4 : ℝ) * K_good) * HP.b :=
      mul_nonneg (add_nonneg (div_nonneg zero_le_one (mul_nonneg (by norm_num) cs.lam_pos.le))
        (mul_nonneg (by norm_num) hK0)) HP.b_pos.le
    linarith [mul_le_mul_of_nonneg_left hG_le hc_nn]
  dsimp only at hbell
  rw [Finset.sum_sub_distrib, hLHS, hMsum] at hbell
  have hCtail_nn : 0 ≤ 2 * (d + u) / n +
      α / n * ((n ^ 2 + (mMax : ℝ)) * (n ^ 2 + (mMax : ℝ) + 1) + (n + M_norm) ^ 2) +
      ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
        Real.exp (-(u ^ 2 / (2 * (n + (mMax : ℝ) + u)))) := by positivity
  have hη_sum : ∑ rs, ∑ ω, ‖η rs ω‖ ^ 2 ≤ (25 / 4 : ℝ) * ∑ r, ∑ ω, ‖ξ r ω‖ ^ 2 := by
    calc ∑ rs, ∑ ω, ‖η rs ω‖ ^ 2
        ≤ ∑ rs, (25 / 4 : ℝ) * ∑ ω, ‖ξ_rs rs ω‖ ^ 2 := Finset.sum_le_sum fun rs _ => hη_norm rs
      _ = (25 / 4 : ℝ) * ∑ rs, ∑ ω, ‖ξ_rs rs ω‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (25 / 4 : ℝ) * ∑ r, ∑ ω, ‖ξ r ω‖ ^ 2 := by rw [hfiber_norm]
  have hterm1 := mul_le_mul_of_nonneg_left hη_sum hCtail_nn
  have hterm2 : ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) * ((25 / 4 : ℝ) * ε_dir) =
      (25 / 8 : ℝ) * ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) * ε_dir := by ring
  have hterm3 : ((mMax : ℝ) + M_norm / n) * ((25 / 4 : ℝ) * ε_bad) =
      25 * (HP.m : ℝ) * ε_bad := by
    dsimp only [mMax, M_norm]
    push_cast
    field_simp [hn_pos.ne']
    ring
  rw [hterm2, hterm3] at hbell
  linarith

set_option maxHeartbeats 800000 in
/-- **Coherent-sum uncorrected Bell-test bound** (`[H14]` + `[H15]`, for `LAppDerivG` `[H29]`):
for any finite coherent sum `ξ r = ∑ j ∈ I, B j r *ᵥ recFinal P des (VA j) (VB j) (ψ j) r` of
histories with arbitrary isometric boxes `VA j, VB j`, unit inputs `ψ j`, and sample-dependent
contractions `B j r` commuting with box-`B` registers `< s`, pays no factor `|I|` on the good
part `(1/λ + 6300) b ‖ξ‖²` and `800 |I|² exp(-b)` on the exceptional part. -/
theorem uncorrected_coherent {ι : Type*} (I : Finset ι)
    (VA VB : ι → Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (hA : ∀ j ∈ I, (VA j)ᴴ * VA j = 1) (hB : ∀ j ∈ I, (VB j)ᴴ * VB j = 1)
    (ψ : ι → In × R → ℂ) (hψ : ∀ j ∈ I, ∑ x, ‖ψ j x‖ ^ 2 = 1)
    {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    (s : Fin P.L)
    (B : ι → SampleSeq P.L des → CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)))
    (hB_norm : ∀ j ∈ I, ∀ r, ‖B j r‖ ≤ 1)
    (hB_comm : ∀ j ∈ I, ∀ r i, uncorrMask P.pattern s i = true →
      ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
        Commute (B j r) (envRegOp (X := Out × P.Junk) (R := R) i M)) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let ξ (r : SampleSeq P.L des) := ∑ j ∈ I, B j r *ᵥ recFinal P des (VA j) (VB j) (ψ j) r
    ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L =>
        uncorrMask P.pattern s t = true ∧ r t = none),
        (star (ordSideOp P R k t *ᵥ ξ r) ⬝ᵥ
          (EstSample ℛ des P.pattern HP.a s t r *ᵥ (ordSideOp P R k t *ᵥ ξ r))).re ≤
      (1 / cs.lam + 6300) * HP.b * (∑ r, ∑ ω, ‖ξ r ω‖ ^ 2) +
        800 * (I.card : ℝ) ^ 2 * Real.exp (-HP.b) := by
  intro ℛ ξ
  classical
  have hlam8 : cs.lam ≤ 1 / 8 := by linarith
  have hKlam : (40 : ℝ) * cs.lam ≤ 1 / 4 := by linarith
  let b : ℝ := HP.b
  let n : ℝ := (2 : ℝ) ^ k
  have hb1 : 1 ≤ b := HP.one_le_b
  have hb_pos : 0 < b := HP.b_pos
  have hn1 : 1 ≤ n := one_le_pow₀ (by norm_num)
  have hn_pos : 0 < n := by positivity
  have hnb : n ≤ b := HP.n_le_b
  have hmb3 : (HP.m : ℝ) ≤ b ^ 3 := HP.m_le_b_cube
  let d : ℝ := 36 * HP.T₀
  let u : ℝ := 20 * HP.T₀
  let α : ℝ := Real.exp (-(2 * b))
  let G : Finset (SampleSeq P.L des) :=
    Finset.univ.filter (fun r => r ∈ Good des P.pattern HP.T₀ 40)
  let mask := uncorrMask P.pattern s
  have hdir : ∀ z ∈ sphereNet (TC.Dat k),
      ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) ∈ G),
        ∑ K ∈ (Finset.range ((maskedSurvAddrs .v mask rs).card + 1)).filter
            (fun K : ℕ => d < |(K : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z|),
          (star (unsampOut P R des mask rs *ᵥ ξ (fun j => (rs j).sample)) ⬝ᵥ
            (regCountProj ℛ (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K *ᵥ
              (unsampOut P R des mask rs *ᵥ ξ (fun j => (rs j).sample)))).re ≤
      (I.card : ℝ) ^ 2 * (2 * Real.exp (-(9 * b))) := by
    intro z hz
    have hz1 : ‖z‖ = 1 := norm_of_mem_sphereNet hz
    have hz_star : star (star (WithLp.ofLp z)) ⬝ᵥ star (WithLp.ofLp z) = 1 :=
      LAppCountsAAux.star_star_dotProduct_star_eq_one
        (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one hz1)
    have hsplit : ∀ rs, unsampOut P R des mask rs *ᵥ ξ (fun j => (rs j).sample) =
        ∑ j ∈ I, B j (fun i => (rs i).sample) *ᵥ
          (unsampOut P R des mask rs *ᵥ recFinal P des (VA j) (VB j) (ψ j) (fun i => (rs i).sample)) := by
      intro rs
      dsimp only [ξ]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Matrix.mulVec_mulVec, ← (commute_unsampOut_of_envRegOp P R des mask rs
        (hB_comm j hj (fun i => (rs i).sample))).eq, ← Matrix.mulVec_mulVec]
    have hQ_comm : ∀ rs K j, j ∈ I →
        Commute (B j (fun i => (rs i).sample))
          (regCountProj ℛ (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K) := by
      intro rs K j hj
      unfold regCountProj
      refine Commute.sum_right _ _ _ fun A _ => ?_
      unfold regDirWord
      refine Finset.noncommProd_induction _ _ _ _ (fun _ _ hx hy => hx.mul_right hy)
        (Commute.one_right _) fun a ha => ?_
      rcases Finset.mem_image.1 ha with ⟨i, hi, rfl⟩
      have hmi : mask i = true := (Finset.mem_filter.mp hi).2.1
      rw [listAddr, LAppUncorrectedAux.op1_slotOut_eq_envRegOp P R oL rL hoL hrL i]
      exact hB_comm j hj _ i hmi _
    have hsingle : ∀ j ∈ I,
        ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) ∈ G),
          ∑ K ∈ (Finset.range ((maskedSurvAddrs .v mask rs).card + 1)).filter
              (fun K : ℕ => d < |(K : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z|),
            (star (unsampOut P R des mask rs *ᵥ recFinal P des (VA j) (VB j) (ψ j) (fun i => (rs i).sample)) ⬝ᵥ
              (regCountProj ℛ (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K *ᵥ
                (unsampOut P R des mask rs *ᵥ recFinal P des (VA j) (VB j) (ψ j) (fun i => (rs i).sample)))).re ≤
        2 * Real.exp (-(9 * b)) := by
      intro j hj
      let hZ : (Matrix.vecMulVec (WithLp.ofLp z) (star (WithLp.ofLp z))).PosSemidef :=
        Matrix.posSemidef_vecMulVec_self_star _
      let hZtr : (Matrix.vecMulVec (WithLp.ofLp z) (star (WithLp.ofLp z))).trace.re ≤ 1 := by
        rw [Matrix.trace_vecMulVec, dotProduct_comm,
          LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one hz1, Complex.one_re]
      let dev := unsampDirDevice des P.pattern .v mask hZ hZtr
      let Q := devLaw P dev (VA j) (VB j) (hA j hj) (hB j hj) (ψ j) (hψ j hj)
      have hzero_rd : ∀ rd : Fin P.L → DirTestRec des,
          (∃ i, mask i = false ∧ rd i = .survHit) → Q.mass rd = 0 := by
        rintro rd ⟨i, hmi, hri⟩
        have hKi : dev.kraus i rd (rd i) = 0 := by
          show dirTestStepKraus des P.pattern .v _ i (rd i) *
              (unsampStepKraus des P.pattern mask i (rd i).toSurv * regKraus des (rd i).sample) = 0
          simp [hri, DirTestRec.toSurv, unsampStepKraus, hmi]
        have hdev : devOut P R dev rd = 0 := by
          ext ω' ω
          simp only [devOut, Matrix.of_apply, Matrix.zero_apply]
          split_ifs
          · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hKi])
          · rfl
        rw [devLaw_mass, devMass, devFinal_eq, hdev]
        simp
      have htail := uncorr_martingale_tail_high P des (VA j) (VB j) (hA j hj) (hB j hj) (ψ j) (hψ j hj)
        HP hL s hz1 (by norm_num : (30 : ℝ) ≤ 36)
      have hconv : ∀ rs,
          ∑ K ∈ (Finset.range ((maskedSurvAddrs .v mask rs).card + 1)).filter
              (fun K : ℕ => d < |(K : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z|),
            (star (unsampOut P R des mask rs *ᵥ recFinal P des (VA j) (VB j) (ψ j) (fun i => (rs i).sample)) ⬝ᵥ
              (regCountProj ℛ (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K *ᵥ
                (unsampOut P R des mask rs *ᵥ recFinal P des (VA j) (VB j) (ψ j) (fun i => (rs i).sample)))).re =
          ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → DirTestRec des =>
              (fun i => (rd i).toSurv) = rs ∧
                d < |(hitCount rd : ℝ) - reQuad (SiVPart des P.pattern true s (fun i => (rd i).sample)) z|),
            Q.mass rd := by
        intro rs
        have hstep : ∀ K,
            (star (unsampOut P R des mask rs *ᵥ recFinal P des (VA j) (VB j) (ψ j) (fun i => (rs i).sample)) ⬝ᵥ
              (regCountProj ℛ (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K *ᵥ
                (unsampOut P R des mask rs *ᵥ recFinal P des (VA j) (VB j) (ψ j) (fun i => (rs i).sample)))).re =
            ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → DirTestRec des =>
                (fun i => (rd i).toSurv) = rs ∧ hitCount rd = K), Q.mass rd := by
          intro K
          have hm := regCountProj_unsampOut_eq_sum_dirTestOut P R oL rL hoL hrL des .v mask true
            (fun i hmi => by simp [(uncorrMask_eq_true P.pattern s i).1 hmi |>.2])
            hz_star rs (recFinal P des (VA j) (VB j) (ψ j) (fun i => (rs i).sample)) K
          simp only [if_true, star_star] at hm
          rw [hm]
          refine Finset.sum_congr rfl fun rd hrd => ?_
          have hto : (fun i => (rd i).toSurv) = rs := (Finset.mem_filter.mp hrd).2.1
          rw [devLaw_mass, devMass, devFinal_unsampDir_eq, devFinal_unsamp_eq]
          simp only [← hto]
        simp_rw [hstep]
        let Rgood := Finset.univ.filter (fun rd : Fin P.L → DirTestRec des =>
          (fun i => (rd i).toSurv) = rs ∧
            d < |(hitCount rd : ℝ) - reQuad (SiVPart des P.pattern true s (fun i => (rd i).sample)) z| ∧
            ∀ i, mask i = false → rd i ≠ .survHit)
        have hdrop : ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → DirTestRec des =>
              (fun i => (rd i).toSurv) = rs ∧
                d < |(hitCount rd : ℝ) - reQuad (SiVPart des P.pattern true s (fun i => (rd i).sample)) z|),
              Q.mass rd = ∑ rd ∈ Rgood, Q.mass rd := by
          symm
          refine Finset.sum_subset (fun rd hrd => by
            rcases (Finset.mem_filter.mp hrd).2 with ⟨h1, h2, _⟩
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩) ?_
          intro rd hrd hnot
          rcases (Finset.mem_filter.mp hrd).2 with ⟨h1, h2⟩
          have hbad : ∃ i, mask i = false ∧ rd i = .survHit := by
            by_contra hall; push Not at hall
            exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, hall⟩)
          exact hzero_rd rd hbad
        rw [hdrop, ← Finset.sum_fiberwise_of_maps_to (s := Rgood)
          (t := (Finset.range ((maskedSurvAddrs .v mask rs).card + 1)).filter fun K : ℕ =>
            d < |(K : ℝ) - reQuad (SiVPart des P.pattern true s (fun i => (rs i).sample)) z|)
          (g := hitCount)]
        · refine Finset.sum_congr rfl fun K hK => ?_
          symm
          refine Finset.sum_subset ?_ ?_
          · intro rd hrd
            rcases (Finset.mem_filter.mp hrd) with ⟨hrd', hhc⟩
            rcases (Finset.mem_filter.mp hrd').2 with ⟨hto, _, _⟩
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hto, hhc⟩
          · intro rd hrd hnot
            rcases (Finset.mem_filter.mp hrd).2 with ⟨hto, hhc⟩
            have hsamp : (fun i => (rd i).sample) = fun i => (rs i).sample := by rw [← hto]; rfl
            have hlt : d < |(hitCount rd : ℝ) -
                reQuad (SiVPart des P.pattern true s (fun i => (rd i).sample)) z| := by
              rw [hhc, hsamp]; exact (Finset.mem_filter.mp hK).2
            have hbad : ∃ i, mask i = false ∧ rd i = .survHit := by
              by_contra hall; push Not at hall
              exact hnot (Finset.mem_filter.2
                ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hto, hlt, hall⟩, hhc⟩)
            exact hzero_rd rd hbad
        · intro rd hrd
          rcases (Finset.mem_filter.mp hrd).2 with ⟨hto, hlt, hall⟩
          have hsamp : (fun i => (rd i).sample) = fun i => (rs i).sample := by rw [← hto]; rfl
          refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ?_), by rwa [← hsamp]⟩
          rw [card_maskedSurvAddrs]
          unfold hitCount
          refine Finset.card_le_card fun i hi => ?_
          have hdi := (Finset.mem_filter.mp hi).2
          have hmi : mask i = true := by
            cases hm : mask i
            · exact absurd hdi (hall i hm)
            · rfl
          exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hmi, by rw [← congrFun hto i, hdi]; rfl⟩
      simp_rw [hconv]
      have htot : ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun i => (rs i).sample) ∈ G),
            ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → DirTestRec des =>
              (fun i => (rd i).toSurv) = rs ∧
                d < |(hitCount rd : ℝ) - reQuad (SiVPart des P.pattern true s (fun i => (rd i).sample)) z|),
              Q.mass rd ≤
          Q.expect (({rd | 36 * HP.T₀ ≤ |(hitCount rd : ℝ) -
            reQuad (SiVPart des P.pattern true s (fun i => (rd i).sample)) z|} : Set _).indicator fun _ => 1) := by
        let E : Finset (Fin P.L → DirTestRec des) := Finset.univ.filter fun rd =>
          36 * HP.T₀ ≤ |(hitCount rd : ℝ) -
            reQuad (SiVPart des P.pattern true s (fun i => (rd i).sample)) z|
        calc ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun i => (rs i).sample) ∈ G),
              ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → DirTestRec des =>
                (fun i => (rd i).toSurv) = rs ∧
                  d < |(hitCount rd : ℝ) - reQuad (SiVPart des P.pattern true s (fun i => (rd i).sample)) z|),
                Q.mass rd
            ≤ ∑ rs : Fin P.L → SurvRec des,
                ∑ rd ∈ E.filter (fun rd => (fun i => (rd i).toSurv) = rs), Q.mass rd := by
              refine (Finset.sum_le_sum fun rs _ => Finset.sum_le_sum_of_subset_of_nonneg
                (s := _) (t := E.filter fun rd => (fun i => (rd i).toSurv) = rs)
                (fun rd hrd => by
                  rcases (Finset.mem_filter.mp hrd).2 with ⟨hto, hlt⟩
                  exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt.le⟩, hto⟩)
                (fun _ _ _ => Q.mass_nonneg _)).trans
                (Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => Q.mass_nonneg _)
          _ = ∑ rd ∈ E, Q.mass rd :=
              Finset.sum_fiberwise_of_maps_to (s := E) (t := Finset.univ)
                (g := fun rd : Fin P.L → DirTestRec des => fun i => (rd i).toSurv)
                (fun _ _ => Finset.mem_univ _) _
          _ = Q.expect (({rd | 36 * HP.T₀ ≤ |(hitCount rd : ℝ) -
                reQuad (SiVPart des P.pattern true s (fun i => (rd i).sample)) z|} : Set _).indicator fun _ => 1) := by
              unfold Records.expect
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun rd _ => ?_
              by_cases hmem : 36 * HP.T₀ ≤ |(hitCount rd : ℝ) -
                  reQuad (SiVPart des P.pattern true s (fun i => (rd i).sample)) z|
              · simp [hmem]
              · simp [hmem]
      refine htot.trans ?_
      dsimp only at htail
      rw [Records.toOuterMeasure_eq_ofReal_expect] at htail
      have hres := (ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-(36 * b / 4)))).1 htail
      simpa only [show (36 * b / 4 : ℝ) = 9 * b by ring] using hres
    calc ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun i => (rs i).sample) ∈ G),
          ∑ K ∈ _, (star (unsampOut P R des mask rs *ᵥ ξ (fun i => (rs i).sample)) ⬝ᵥ
            (regCountProj ℛ (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K *ᵥ
              (unsampOut P R des mask rs *ᵥ ξ (fun i => (rs i).sample)))).re
        ≤ ∑ rs ∈ _, ∑ K ∈ _, (I.card : ℝ) * ∑ j ∈ I,
            (star (B j (fun i => (rs i).sample) *ᵥ
              (unsampOut P R des mask rs *ᵥ recFinal P des (VA j) (VB j) (ψ j) (fun i => (rs i).sample))) ⬝ᵥ
              (regCountProj ℛ (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K *ᵥ
                (B j (fun i => (rs i).sample) *ᵥ
                  (unsampOut P R des mask rs *ᵥ recFinal P des (VA j) (VB j) (ψ j) (fun i => (rs i).sample))))).re := by
          refine Finset.sum_le_sum fun rs _ => Finset.sum_le_sum fun K _ => ?_
          rw [hsplit rs]
          exact regCountProj_sum_le ℛ (maskedSurvAddrs .v mask rs) hz_star K I _
      _ ≤ (I.card : ℝ) * ∑ j ∈ I, ∑ rs ∈ _, ∑ K ∈ _,
            (star (unsampOut P R des mask rs *ᵥ recFinal P des (VA j) (VB j) (ψ j) (fun i => (rs i).sample)) ⬝ᵥ
              (regCountProj ℛ (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K *ᵥ
                (unsampOut P R des mask rs *ᵥ recFinal P des (VA j) (VB j) (ψ j) (fun i => (rs i).sample)))).re := by
          have hstep : ∀ rs K j, j ∈ I →
              (star (B j (fun i => (rs i).sample) *ᵥ
                (unsampOut P R des mask rs *ᵥ recFinal P des (VA j) (VB j) (ψ j) (fun i => (rs i).sample))) ⬝ᵥ
                (regCountProj ℛ (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K *ᵥ
                  (B j (fun i => (rs i).sample) *ᵥ
                    (unsampOut P R des mask rs *ᵥ recFinal P des (VA j) (VB j) (ψ j) (fun i => (rs i).sample))))).re ≤
              (star (unsampOut P R des mask rs *ᵥ recFinal P des (VA j) (VB j) (ψ j) (fun i => (rs i).sample)) ⬝ᵥ
                (regCountProj ℛ (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K *ᵥ
                  (unsampOut P R des mask rs *ᵥ recFinal P des (VA j) (VB j) (ψ j) (fun i => (rs i).sample)))).re := by
            intro rs K j hj
            let Q := regCountProj ℛ (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K
            have hQh := regCountProj_isHermitian ℛ (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K
            have hQp : Q * Q = Q := by simpa using regCountProj_mul_regCountProj ℛ _ hz_star K K
            rw [LAppUncorrectedAux.re_star_dotProduct_mulVec_eq_norm_sq_of_proj hQh hQp,
              LAppUncorrectedAux.re_star_dotProduct_mulVec_eq_norm_sq_of_proj hQh hQp,
              Matrix.mulVec_mulVec, ← (hQ_comm rs K j hj).eq, ← Matrix.mulVec_mulVec]
            calc ∑ ω, ‖(B j _ *ᵥ (Q *ᵥ _)) ω‖ ^ 2
                ≤ ‖B j (fun i => (rs i).sample)‖ ^ 2 * ∑ ω, ‖(Q *ᵥ _) ω‖ ^ 2 :=
                  LAppUncorrectedAux.sum_norm_sq_mulVec_le _ _
              _ ≤ 1 ^ 2 * ∑ ω, ‖(Q *ᵥ _) ω‖ ^ 2 := by
                  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                  have := hB_norm j hj (fun i => (rs i).sample)
                  nlinarith [norm_nonneg (B j (fun i => (rs i).sample))]
              _ = ∑ ω, ‖(Q *ᵥ _) ω‖ ^ 2 := by ring
          calc ∑ rs ∈ _, ∑ K ∈ _, (I.card : ℝ) * ∑ j ∈ I, _
              ≤ ∑ rs ∈ _, ∑ K ∈ _, (I.card : ℝ) * ∑ j ∈ I, _ :=
                Finset.sum_le_sum fun rs _ => Finset.sum_le_sum fun K _ =>
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => hstep rs K j hj) (Nat.cast_nonneg _)
            _ = (I.card : ℝ) * ∑ j ∈ I, ∑ rs ∈ _, ∑ K ∈ _, _ := by
                simp_rw [← Finset.mul_sum]
                congr 1
                calc ∑ rs ∈ _, ∑ K ∈ _, ∑ j ∈ I, _
                    = ∑ rs ∈ _, ∑ j ∈ I, ∑ K ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ j ∈ I, ∑ rs ∈ _, ∑ K ∈ _, _ := Finset.sum_comm
      _ ≤ (I.card : ℝ) * ∑ _j ∈ I, (2 * Real.exp (-(9 * b))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => hsingle j hj) (Nat.cast_nonneg _)
      _ = (I.card : ℝ) ^ 2 * (2 * Real.exp (-(9 * b))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hbad : ∑ r ∈ Gᶜ, ∑ ω, ‖ξ r ω‖ ^ 2 ≤ (I.card : ℝ) ^ 2 * (10 * Real.exp (-(5 / 2 : ℝ) * b)) := by
    have hcs : ∀ r ω, ‖ξ r ω‖ ^ 2 ≤
        (I.card : ℝ) * ∑ j ∈ I, ‖(B j r *ᵥ recFinal P des (VA j) (VB j) (ψ j) r) ω‖ ^ 2 := by
      intro r ω
      calc ‖ξ r ω‖ ^ 2
          = ‖∑ j ∈ I, (B j r *ᵥ recFinal P des (VA j) (VB j) (ψ j) r) ω‖ ^ 2 := by
            simp [ξ, Finset.sum_apply]
        _ ≤ (∑ j ∈ I, ‖(B j r *ᵥ recFinal P des (VA j) (VB j) (ψ j) r) ω‖) ^ 2 := by
            have := norm_sum_le I (fun j => (B j r *ᵥ recFinal P des (VA j) (VB j) (ψ j) r) ω)
            nlinarith [norm_nonneg (∑ j ∈ I, (B j r *ᵥ recFinal P des (VA j) (VB j) (ψ j) r) ω)]
        _ ≤ (∑ _j ∈ I, (1 : ℝ) ^ 2) *
              ∑ j ∈ I, ‖(B j r *ᵥ recFinal P des (VA j) (VB j) (ψ j) r) ω‖ ^ 2 := by
            simpa only [one_mul] using Finset.sum_mul_sq_le_sq_mul_sq I
              (fun _ => (1 : ℝ)) (fun j => ‖(B j r *ᵥ recFinal P des (VA j) (VB j) (ψ j) r) ω‖)
        _ = (I.card : ℝ) * ∑ j ∈ I, ‖(B j r *ᵥ recFinal P des (VA j) (VB j) (ψ j) r) ω‖ ^ 2 := by
            simp [Finset.sum_const]
    have hsingle_bad : ∀ j ∈ I,
        ∑ r ∈ Gᶜ, ∑ ω, ‖recFinal P des (VA j) (VB j) (ψ j) r ω‖ ^ 2 ≤
          10 * Real.exp (-(5 / 2 : ℝ) * b) := by
      intro j hj
      let Q := recordLaw P des (VA j) (VB j) (hA j hj) (hB j hj) (ψ j) (hψ j hj)
      have hbm := bad_mass_le_exp P des (VA j) (VB j) (hA j hj) (hB j hj) (ψ j) (hψ j hj)
        HP hL (by norm_num : (40 : ℝ) ≤ 40)
      have hsum_eq : ∑ r ∈ Gᶜ, ∑ ω, ‖recFinal P des (VA j) (VB j) (ψ j) r ω‖ ^ 2 =
          Q.expect ((Good des P.pattern HP.T₀ 40)ᶜ.indicator fun _ => 1) := by
        unfold Records.expect
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r => r ∈ Gᶜ)]
        have hz : ∑ r ∈ Finset.univ.filter (fun r => ¬ r ∈ Gᶜ),
            Q.mass r * (Good des P.pattern HP.T₀ 40)ᶜ.indicator (fun _ => 1) r = 0 :=
          Finset.sum_eq_zero fun r hr => by
            have hmem : r ∈ Good des P.pattern HP.T₀ 40 := by
              have := (Finset.mem_filter.mp hr).2
              simpa [G] using this
            simp [Set.indicator_of_notMem (show r ∉ (Good des P.pattern HP.T₀ 40)ᶜ from not_not.2 hmem)]
        rw [hz, add_zero]
        have hf : Finset.univ.filter (fun r => r ∈ Gᶜ) = Gᶜ := by ext r; simp
        rw [hf]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hnot : r ∉ Good des P.pattern HP.T₀ 40 := by simpa [G] using hr
        rw [Set.indicator_of_mem (show r ∈ (Good des P.pattern HP.T₀ 40)ᶜ from hnot), mul_one,
          devLaw_mass, devMass]
      rw [hsum_eq]
      rw [Q.toOuterMeasure_eq_ofReal_expect] at hbm
      have hres := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbm
      have heq : -(1 / 16 : ℝ) * 40 * HP.b = -(5 / 2 : ℝ) * b := by dsimp only [b]; ring
      simpa only [heq] using hres
    calc ∑ r ∈ Gᶜ, ∑ ω, ‖ξ r ω‖ ^ 2
        ≤ ∑ r ∈ Gᶜ, ∑ ω, (I.card : ℝ) *
            ∑ j ∈ I, ‖(B j r *ᵥ recFinal P des (VA j) (VB j) (ψ j) r) ω‖ ^ 2 :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun ω _ => hcs r ω
      _ = (I.card : ℝ) * ∑ j ∈ I, ∑ r ∈ Gᶜ, ∑ ω,
            ‖(B j r *ᵥ recFinal P des (VA j) (VB j) (ψ j) r) ω‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]
          congr 1
          calc ∑ r ∈ Gᶜ, ∑ ω, ∑ j ∈ I, _
              = ∑ r ∈ Gᶜ, ∑ j ∈ I, ∑ ω, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ j ∈ I, ∑ r ∈ Gᶜ, ∑ ω, _ := Finset.sum_comm
      _ ≤ (I.card : ℝ) * ∑ j ∈ I, ∑ r ∈ Gᶜ, ∑ ω, ‖recFinal P des (VA j) (VB j) (ψ j) r ω‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
            Finset.sum_le_sum fun r _ => ?_) (Nat.cast_nonneg _)
          calc ∑ ω, ‖(B j r *ᵥ recFinal P des (VA j) (VB j) (ψ j) r) ω‖ ^ 2
              ≤ ‖B j r‖ ^ 2 * ∑ ω, ‖recFinal P des (VA j) (VB j) (ψ j) r ω‖ ^ 2 :=
                LAppUncorrectedAux.sum_norm_sq_mulVec_le _ _
            _ ≤ 1 ^ 2 * ∑ ω, ‖recFinal P des (VA j) (VB j) (ψ j) r ω‖ ^ 2 := by
                refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                have := hB_norm j hj r
                nlinarith [norm_nonneg (B j r)]
            _ = ∑ ω, ‖recFinal P des (VA j) (VB j) (ψ j) r ω‖ ^ 2 := by norm_num
      _ ≤ (I.card : ℝ) * ∑ _j ∈ I, (10 * Real.exp (-(5 / 2 : ℝ) * b)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => hsingle_bad j hj) (Nat.cast_nonneg _)
      _ = (I.card : ℝ) ^ 2 * (10 * Real.exp (-(5 / 2 : ℝ) * b)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hmain := uncorrected_of_tails P oL rL hoL hrL des HP hL hlam8 (by norm_num : (0 : ℝ) ≤ 40)
    hKlam s ξ G (fun r hr => (Finset.mem_filter.mp hr).2) (α := α)
    (mul_nonneg (by norm_num) HP.T₀_pos.le : 0 ≤ d)
    (mul_nonneg (by norm_num) HP.T₀_pos.le : 0 ≤ u)
    (Real.exp_pos _) hdir hbad
  have hnet : ((sphereNet (TC.Dat k)).card : ℝ) ≤ Real.exp (5 * b) := by
    have h1 : ((sphereNet (TC.Dat k)).card : ℝ) ≤ Real.exp (5 * n) := by
      simpa [LC.card_bits] using card_sphereNet_le_exp (TC.Dat k)
    exact h1.trans (Real.exp_le_exp.2 (by linarith))
  have hm_eq : (HP.m : ℝ) = b * n ^ 2 := by
    rw [HP.hm]
    have h4 : (4 : ℝ) ^ k = n ^ 2 := by
      dsimp only [n]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
  have hc1 : (25 / 4 : ℝ) * (2 * (d + u) / n) = 700 * b := by
    dsimp only [d, u, TC.HighParams.T₀, n]
    field_simp [hn_pos.ne']
    ring
  have hc2 : (25 / 4 : ℝ) *
      (α / n * ((n ^ 2 + ((2 * HP.m : ℕ) : ℝ)) * (n ^ 2 + ((2 * HP.m : ℕ) : ℝ) + 1) +
        (n + 2 * (HP.m : ℝ) * n) ^ 2)) ≤ 5250 * b := by
    have hexp2 : b ^ 6 ≤ 40 * Real.exp (2 * b) := by
      have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * b by linarith) 7
      have hterm : (2 * b) ^ 6 / ((6 : ℕ).factorial : ℝ) ≤
          ∑ i ∈ Finset.range 7, (2 * b) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i => (2 * b) ^ i / (i.factorial : ℝ))
          (fun i _ => by positivity) (Finset.mem_range.2 (by decide))
      have h6 : (2 * b) ^ 6 / ((6 : ℕ).factorial : ℝ) = (4 / 45 : ℝ) * b ^ 6 := by
        norm_num [Nat.factorial]; ring
      linarith [Real.exp_pos (2 * b)]
    have hpoly : (n ^ 2 + ((2 * HP.m : ℕ) : ℝ)) * (n ^ 2 + ((2 * HP.m : ℕ) : ℝ) + 1) +
        (n + 2 * (HP.m : ℝ) * n) ^ 2 ≤ 21 * b ^ 7 * n := by
      push_cast
      have hb2 : n ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hn_pos.le hnb 2
      have hb23 : b ^ 2 ≤ b ^ 3 := pow_le_pow_right₀ hb1 (by decide : 2 ≤ 3)
      have h1b3 : (1 : ℝ) ≤ b ^ 3 := one_le_pow₀ hb1
      have ht1 : n ^ 2 + 2 * (HP.m : ℝ) ≤ 3 * b ^ 3 := by linarith
      have ht2 : n ^ 2 + 2 * (HP.m : ℝ) + 1 ≤ 4 * b ^ 3 := by linarith
      have hp1 : (n ^ 2 + 2 * (HP.m : ℝ)) * (n ^ 2 + 2 * (HP.m : ℝ) + 1) ≤ 12 * b ^ 6 := by
        calc _ ≤ (3 * b ^ 3) * (4 * b ^ 3) :=
              mul_le_mul ht1 ht2 (by positivity) (by positivity)
          _ = 12 * b ^ 6 := by ring
      have hp2 : (n + 2 * (HP.m : ℝ) * n) ^ 2 = n ^ 2 * (1 + 2 * (HP.m : ℝ)) ^ 2 := by ring
      have ht3 : 1 + 2 * (HP.m : ℝ) ≤ 3 * b ^ 3 := by linarith
      have hp2' : (n + 2 * (HP.m : ℝ) * n) ^ 2 ≤ 9 * b ^ 7 * n := by
        rw [hp2]
        have hsq : (1 + 2 * (HP.m : ℝ)) ^ 2 ≤ 9 * b ^ 6 := by
          calc _ = (1 + 2 * (HP.m : ℝ)) * (1 + 2 * (HP.m : ℝ)) := sq _
            _ ≤ (3 * b ^ 3) * (3 * b ^ 3) :=
              mul_le_mul ht3 ht3 (by positivity) (by positivity)
            _ = 9 * b ^ 6 := by ring
        have hnb2 : n ^ 2 ≤ n * b := by
          calc n ^ 2 = n * n := sq n
            _ ≤ n * b := mul_le_mul_of_nonneg_left hnb hn_pos.le
        calc n ^ 2 * (1 + 2 * (HP.m : ℝ)) ^ 2
            ≤ (n * b) * (9 * b ^ 6) :=
              mul_le_mul hnb2 hsq (sq_nonneg _) (mul_nonneg hn_pos.le hb_pos.le)
          _ = 9 * b ^ 7 * n := by ring
      have hp1' : 12 * b ^ 6 ≤ 12 * b ^ 7 * n := by
        have hb67 : b ^ 6 ≤ b ^ 7 := pow_le_pow_right₀ hb1 (by decide : 6 ≤ 7)
        calc 12 * b ^ 6 ≤ 12 * b ^ 7 := by linarith
          _ = 12 * b ^ 7 * 1 := (mul_one _).symm
          _ ≤ 12 * b ^ 7 * n := mul_le_mul_of_nonneg_left hn1 (by positivity)
      linarith
    have hdiv : α / n * ((n ^ 2 + ((2 * HP.m : ℕ) : ℝ)) * (n ^ 2 + ((2 * HP.m : ℕ) : ℝ) + 1) +
        (n + 2 * (HP.m : ℝ) * n) ^ 2) ≤ 840 * b := by
      calc α / n * _
          ≤ α / n * (21 * b ^ 7 * n) :=
            mul_le_mul_of_nonneg_left hpoly (div_nonneg (Real.exp_pos _).le hn_pos.le)
        _ = 21 * b * (Real.exp (-(2 * b)) * b ^ 6) := by
            dsimp only [α]; field_simp [hn_pos.ne']
        _ ≤ 21 * b * (Real.exp (-(2 * b)) * (40 * Real.exp (2 * b))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos _).le) (by positivity)
        _ = 840 * b := by
            have : Real.exp (-(2 * b)) * Real.exp (2 * b) = 1 := by
              rw [← Real.exp_add]; simp
            calc 21 * b * (Real.exp (-(2 * b)) * (40 * Real.exp (2 * b)))
                = 840 * b * (Real.exp (-(2 * b)) * Real.exp (2 * b)) := by ring
              _ = 840 * b := by rw [this, mul_one]
    linarith
  have hc3 : (25 / 4 : ℝ) * (((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
      Real.exp (-(u ^ 2 / (2 * (n + ((2 * HP.m : ℕ) : ℝ) + u))))) ≤ 7 * b := by
    have hexp_u : Real.exp (-(u ^ 2 / (2 * (n + ((2 * HP.m : ℕ) : ℝ) + u)))) ≤
        Real.exp (-(8 * b)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have hden_le : 2 * (n + ((2 * HP.m : ℕ) : ℝ) + u) ≤ 46 * b * n ^ 2 := by
        push_cast
        rw [hm_eq]
        have hu_eq : u = 20 * b * n := by dsimp only [u, TC.HighParams.T₀, n]; ring
        rw [hu_eq]
        have h1 : n ≤ b * n ^ 2 := by nlinarith [pow_pos hn_pos 2]
        have h2 : 20 * b * n ≤ 20 * b * n ^ 2 := by nlinarith
        linarith
      have hnum : u ^ 2 = 400 * b ^ 2 * n ^ 2 := by
        dsimp only [u, TC.HighParams.T₀, n]; ring
      have hden_pos : 0 < 2 * (n + ((2 * HP.m : ℕ) : ℝ) + u) := by
        have hm0 : (0 : ℝ) ≤ ((2 * HP.m : ℕ) : ℝ) := Nat.cast_nonneg _
        have hu0 : 0 < u := mul_pos (by norm_num) HP.T₀_pos
        linarith
      rw [hnum, le_div_iff₀ hden_pos]
      calc 8 * b * (2 * (n + ((2 * HP.m : ℕ) : ℝ) + u))
          ≤ 8 * b * (46 * b * n ^ 2) := mul_le_mul_of_nonneg_left hden_le (by linarith)
        _ = 368 * b ^ 2 * n ^ 2 := by ring
        _ ≤ 400 * b ^ 2 * n ^ 2 := by
            have : 0 ≤ b ^ 2 * n ^ 2 := mul_nonneg (sq_nonneg b) (sq_nonneg n)
            linarith
    have hprod : ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
        Real.exp (-(u ^ 2 / (2 * (n + ((2 * HP.m : ℕ) : ℝ) + u)))) ≤ Real.exp (-b) := by
      have h1 : ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) ≤
          Real.exp (5 * b) / α := by
        calc ((sphereNet (TC.Dat k)).card : ℝ) / (α * n)
            = ((sphereNet (TC.Dat k)).card : ℝ) / α / n := by rw [div_div]
          _ ≤ ((sphereNet (TC.Dat k)).card : ℝ) / α :=
              div_le_self (div_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hn1
          _ ≤ Real.exp (5 * b) / α :=
              div_le_div_of_nonneg_right hnet (Real.exp_pos _).le
      calc _ ≤ (Real.exp (5 * b) / α) * Real.exp (-(8 * b)) :=
            mul_le_mul h1 hexp_u (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = Real.exp (5 * b + 2 * b + -(8 * b)) := by
            dsimp only [α]
            rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, ← Real.exp_add, ← Real.exp_add]
        _ = Real.exp (-b) := by congr 1; ring
    have he1 : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have he_dir : (25 / 8 : ℝ) * ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
      ((I.card : ℝ) ^ 2 * (2 * Real.exp (-(9 * b)))) ≤
      (25 / 4 : ℝ) * (I.card : ℝ) ^ 2 * Real.exp (-b) := by
    have h1 : ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) ≤ Real.exp (5 * b) / α := by
      calc ((sphereNet (TC.Dat k)).card : ℝ) / (α * n)
          = ((sphereNet (TC.Dat k)).card : ℝ) / α / n := by rw [div_div]
        _ ≤ ((sphereNet (TC.Dat k)).card : ℝ) / α :=
            div_le_self (div_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hn1
        _ ≤ Real.exp (5 * b) / α :=
            div_le_div_of_nonneg_right hnet (Real.exp_pos _).le
    have h2 : Real.exp (5 * b) / α * Real.exp (-(9 * b)) ≤ Real.exp (-b) := by
      rw [show α = Real.exp (-(2 * b)) from rfl, div_eq_mul_inv, ← Real.exp_neg, neg_neg,
        ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h3 : ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) * Real.exp (-(9 * b)) ≤ Real.exp (-b) :=
      (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h2
    have hI : 0 ≤ (25 / 4 : ℝ) * (I.card : ℝ) ^ 2 := by positivity
    calc (25 / 8 : ℝ) * ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
          ((I.card : ℝ) ^ 2 * (2 * Real.exp (-(9 * b))))
        = (25 / 4 : ℝ) * (I.card : ℝ) ^ 2 *
            (((sphereNet (TC.Dat k)).card : ℝ) / (α * n) * Real.exp (-(9 * b))) := by ring
      _ ≤ (25 / 4 : ℝ) * (I.card : ℝ) ^ 2 * Real.exp (-b) :=
          mul_le_mul_of_nonneg_left h3 hI
  have he_bad : (75 / 2 : ℝ) * (HP.m : ℝ) *
      ((I.card : ℝ) ^ 2 * (10 * Real.exp (-(5 / 2 : ℝ) * b))) ≤
      750 * (I.card : ℝ) ^ 2 * Real.exp (-b) := by
    have hexp3 : (HP.m : ℝ) * Real.exp (-(3 / 2 : ℝ) * b) ≤ 2 := by
      have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ (3 / 2 : ℝ) * b by linarith) 4
      have hterm : ((3 / 2 : ℝ) * b) ^ 3 / ((3 : ℕ).factorial : ℝ) ≤
          ∑ i ∈ Finset.range 4, ((3 / 2 : ℝ) * b) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i => ((3 / 2 : ℝ) * b) ^ i / (i.factorial : ℝ))
          (fun i _ => by positivity) (Finset.mem_range.2 (by decide))
      have h3 : ((3 / 2 : ℝ) * b) ^ 3 / ((3 : ℕ).factorial : ℝ) = (9 / 16 : ℝ) * b ^ 3 := by
        norm_num [Nat.factorial]; ring
      have hb3 : b ^ 3 ≤ 2 * Real.exp ((3 / 2 : ℝ) * b) := by
        linarith [Real.exp_pos ((3 / 2 : ℝ) * b)]
      calc (HP.m : ℝ) * Real.exp (-(3 / 2 : ℝ) * b)
          ≤ b ^ 3 * Real.exp (-(3 / 2 : ℝ) * b) :=
            mul_le_mul_of_nonneg_right hmb3 (Real.exp_pos _).le
        _ ≤ (2 * Real.exp ((3 / 2 : ℝ) * b)) * Real.exp (-(3 / 2 : ℝ) * b) :=
            mul_le_mul_of_nonneg_right hb3 (Real.exp_pos _).le
        _ = 2 := by
            rw [mul_assoc, ← Real.exp_add]
            simp
    have hI : 0 ≤ 375 * (I.card : ℝ) ^ 2 * Real.exp (-b) := by positivity
    calc (75 / 2 : ℝ) * (HP.m : ℝ) * ((I.card : ℝ) ^ 2 * (10 * Real.exp (-(5 / 2 : ℝ) * b)))
        = (375 * (I.card : ℝ) ^ 2 * Real.exp (-b)) *
            ((HP.m : ℝ) * Real.exp (-(3 / 2 : ℝ) * b)) := by
          have : Real.exp (-b) * Real.exp (-(3 / 2 : ℝ) * b) = Real.exp (-(5 / 2 : ℝ) * b) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [show Real.exp (-(5 / 2 : ℝ) * b) = Real.exp (-b) * Real.exp (-(3 / 2 : ℝ) * b) from
            this.symm]
          ring
      _ ≤ (375 * (I.card : ℝ) ^ 2 * Real.exp (-b)) * 2 :=
          mul_le_mul_of_nonneg_left hexp3 hI
      _ = 750 * (I.card : ℝ) ^ 2 * Real.exp (-b) := by ring
  have hgood_coeff :
      (1 / (2 * cs.lam) + (25 / 4 : ℝ) * 40) * b +
        (25 / 4 : ℝ) * (2 * (d + u) / n +
          α / n * ((n ^ 2 + ((2 * HP.m : ℕ) : ℝ)) * (n ^ 2 + ((2 * HP.m : ℕ) : ℝ) + 1) +
            (n + 2 * (HP.m : ℝ) * n) ^ 2) +
          ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
            Real.exp (-(u ^ 2 / (2 * (n + ((2 * HP.m : ℕ) : ℝ) + u))))) ≤
      (1 / cs.lam + 6300) * b := by
    have hlam_inv : 1 / (2 * cs.lam) ≤ 1 / cs.lam := by
      have := cs.lam_pos
      rw [div_le_div_iff₀ (by linarith) this]
      linarith
    have := mul_le_mul_of_nonneg_right hlam_inv hb_pos.le
    linarith
  have hξ_nn : 0 ≤ ∑ r, ∑ ω, ‖ξ r ω‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcomb_good := mul_le_mul_of_nonneg_right hgood_coeff hξ_nn
  have herr_nn : 0 ≤ (I.card : ℝ) ^ 2 * Real.exp (-b) := by positivity
  linarith

/-- **`uncorrected`** (plan §5.4, `[H14]`, `eq:uncorrected`): for any fixed slot `s : Fin P.L`,
arbitrary isometric boxes `VA, VB`, unit input `ψ`, and sample-dependent contractions `B r`
commuting with the box-`B` environment registers strictly before `s` (need not commute with slot
`s`), the sum of middle Bell tests `E_{st}` over unsampled ordinary `B` positions `t < s` satisfies
`∑_r ∑_{t < s, B, r t = none} ⟨o_t ξ r, E_{st}(r) (o_t ξ r)⟩ ≤ (1/λ + 6300) b ‖ξ‖² + 800 exp(-b)`. -/
theorem uncorrected
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    (s : Fin P.L)
    (B : SampleSeq P.L des → CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)))
    (hB_norm : ∀ r, ‖B r‖ ≤ 1)
    (hB_comm : ∀ r i, uncorrMask P.pattern s i = true →
      ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
        Commute (B r) (envRegOp (X := Out × P.Junk) (R := R) i M)) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let ξ (r : SampleSeq P.L des) := B r *ᵥ recFinal P des VA VB ψ r
    ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L =>
        uncorrMask P.pattern s t = true ∧ r t = none),
        (star (ordSideOp P R k t *ᵥ ξ r) ⬝ᵥ
          (EstSample ℛ des P.pattern HP.a s t r *ᵥ (ordSideOp P R k t *ᵥ ξ r))).re ≤
      (1 / cs.lam + 6300) * HP.b * (∑ r, ∑ ω, ‖ξ r ω‖ ^ 2) +
        800 * Real.exp (-HP.b) := by
  have h := uncorrected_coherent P oL rL hoL hrL des ({()} : Finset Unit)
    (fun _ => VA) (fun _ => VB) (fun _ _ => hA) (fun _ _ => hB)
    (fun _ => ψ) (fun _ _ => hψ) HP hL hlam s (fun _ => B)
    (fun _ _ => hB_norm) (fun _ _ => hB_comm)
  simpa using h

/-- `uncorrected` specialized to a protocol satisfying `P.CountLE HP.m HP.ℓ`. -/
theorem uncorrected_countLE
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (s : Fin P.L)
    (B : SampleSeq P.L des → CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)))
    (hB_norm : ∀ r, ‖B r‖ ≤ 1)
    (hB_comm : ∀ r i, uncorrMask P.pattern s i = true →
      ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
        Commute (B r) (envRegOp (X := Out × P.Junk) (R := R) i M)) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let ξ (r : SampleSeq P.L des) := B r *ᵥ recFinal P des VA VB ψ r
    ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L =>
        uncorrMask P.pattern s t = true ∧ r t = none),
        (star (ordSideOp P R k t *ᵥ ξ r) ⬝ᵥ
          (EstSample ℛ des P.pattern HP.a s t r *ᵥ (ordSideOp P R k t *ᵥ ξ r))).re ≤
      (1 / cs.lam + 6300) * HP.b * (∑ r, ∑ ω, ‖ξ r ω‖ ^ 2) +
        800 * Real.exp (-HP.b) := by
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le
    omega
  exact uncorrected P oL rL hoL hrL des VA VB hA hB ψ hψ HP hL hlam s B hB_norm hB_comm

end UncorrectedBounds

end

end Indefinite.LApp
