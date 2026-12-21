import Indefinite.LAppFixedMiddleA

/-!
# Fixed-error long-sequence bound and bare shortest-sequence overlap (`LAppFixedMiddle`)

Second module of the fixed-error track (Tier C outline Part 5.9, row `LAppFixedMiddle`;
lower-bound appendix outline §1.C, §2.C, §5.6, claim `[X2]`).  The first, self-contained part
`LAppFixedMiddleA` (constants `fixedDepth`, `fixedSeqConst`, `fixedBeta`, `fixedTailC`,
`fixedMiddleC`, `fixedSectorBound`, `fixedAtypBase`, `fixedAtypTail`; sequence-expansion and
bare-overlap bridges `fixedPsi`, `fixedSeqTerm`, `fixedOpenTerm`, `fixedSeqRemainder`,
`fixedOverlapPt`, `fixedOverlap`; middle-factor norm bounds `fixed_gram_sub_one_le`,
`fixed_middle_factor_le`; two-sided exceptional tail `fixed_exceptional_twoSided_le`; scalar
prefactor bounds `seqScalarClosed_fixed_le`, `seqScalarOpen_fixed_le`) is imported and
re-exported; consumers (`LAppFixedWeights`) import this file only.

**Paper.**
* Appendix C (`sections/locations.tex`), subsection `app:sequences` (lines 257–274): a sequence of
  `2l` changes contains `l - 1` disjoint reverse–forward transitions on the same box, so all longer
  closed sequences (`≥ 4` changes) and the open remainder at depth `L` cost at most
  `∑_{l ≥ 2} C_{η,ρ}^l β'^{l - 1} + o(1)` for small `β'`.
* Constants (fixed-error estimates, "Fixed-error constants"): with
  `C = fixedSeqConst fp ≥ 1`, `β' = fixedBeta fp` satisfies `C β' ≤ 1/2` and
  `C² β' / (1 - C β') ≤ Δ / 8`, the typical open remainder is at most `β'⁻¹ n⁻¹⁰`, and for
  `q ≤ fixedMiddleC fp · 4^k` and large `n = 2^k` the total contribution beyond the shortest
  sequence is at most `Δ / 4`; combining with `[X1]` (`score ≥ 3Δ / 4`) forces bare overlap
  `≥ Δ ρ³ / (2 h₀²)`.

**Plan.**  Tier C outline Part 3.2, Part 3.5 (`PortBound`, `PortBoundTwoSided`), Part 5.9
(row `LAppFixedMiddle`: imports `LAppFixedScore`, `LAppChangeOps`, `LAppExceptional`,
`LAppPortBound`; consumer `LAppFixedWeights`, transitively `LAppFixedBound`), R20, R21, P45, P46,
TD-35; lower-bound appendix outline §1.C `[X2]`, `[X2b]`, §2.C `[X2]`, §5.6, FL25.

## Consumer interface (`LAppFixedWeights`)

* `fixedMiddleC fp` (`> 0`): query-budget coefficient (`LAppFixedBound` takes `c ≤ fixedMiddleC fp`).
* `fixedPsi`, `fixedOverlapPt`, `fixedOverlap`, `fixedOverlap_eq_integral_re`,
  `normSq_fixedPsi_le_one` (from `LAppFixedMiddleA`).
* `fixed_bare_overlap_ge` (plus `fixed_bare_overlap_ge_of_error`, `fixed_bare_overlap_ge_of_score`,
  `fixed_long_and_remainder_le`): from `PortBound` and `PortBoundTwoSided`, produces
  `n₀ ≥ fp.nScore` such that whenever `n₀ ≤ 2^k`, `P.CountLE q q`,
  `(q : ℝ) ≤ fixedMiddleC fp * 4^k`, and `P.ErrLE ε` with `ε ≤ 1/2 - fp.μ`,
  `fp.Δ * fp.ρ ^ 3 / (2 * fp.h0 ^ 2) ≤ fixedOverlap fp P S`.

## Proof routes

* `norm_fixedSeqTerm_le`, `norm_fixedOpenTerm_le`: bound the probability-measure integrals
  (`fixedMeasure`, `rowWeightPi`) pointwise via `MeasureTheory.norm_integral_le_of_norm_le_const`;
  apply `LAppChangeOps.norm_closedTermIntegrand_le` / `norm_openTermIntegrand_le` with
  `G = twoSidedSectorProj P k (fp.Rows k) (slotsA P) (slotsB P) (uniform a) (uniform a)`; bound the
  typical term by `norm_wordOpDistinct_mul_auxTwoSidedSectorProj_le` (using
  `norm_transpose_rowFiltersOf_le` and `sectorBound_add_div_le`, `1 + 2 β' ≤ 2`), the atypical term
  by `norm_wordOpDistinct_le` (`q ≤ (2^k)^2` from `fixedTailC_le_one`) and
  `sqrt_fixed_exceptional_twoSided_le`, and the `ψ` norms by `normSq_fixedPsi_le_one`; multiply by
  `seqScalarClosed_fixed_le` / `seqScalarOpen_fixed_le`.
* `norm_sum_fixedLongClosed_le`: split `(closedWords L).filter (4 ≤ ·.length)` by `m = w.length`
  via `closedWords`, `closedWordsOfLen` (`card_closedWordsOfLen` gives `2^(l - 1)` for `m = 2l ≥ 4`,
  `0` otherwise); for each `l ≥ 2` apply `two_div_rho_mul_pow_le_fixedSeqConst_pow`, then bound the
  finite geometric sum `∑_{j < r} (C β')^j ≤ (1 - C β')⁻¹`; for the atypical part use
  `((closedWords L).filter _).card ≤ (closedWords L).card ≤ 2^L` and
  `four_h0_div_rho_le_half_fixedAtypBase`.
* `norm_fixedSeqRemainder_le`: triangle inequality over `validWords L` (`mem_validWords`,
  `card_validWords`), `norm_fixedOpenTerm_le`, `base_le_fixedSeqConst`, `2^(L/2) ≤ 2^L`, and
  `four_h0_div_rho_le_half_fixedAtypBase`.
* `exists_fixedMiddle_threshold`: each of the five conditions in `FixedMiddleReady fp β' k` holds
  for all `k ≥ K_i`: (1) `nScore ≤ 2^k`; (2)–(3) `32 k + 5 ≤ min fp.ρ β' * 2^k` (`k / 2^k → 0`);
  (4) `16 / (β' * fp.Δ) ≤ (2^k)^10`; (5) `fixedAtypTail` is bounded by `2^(A (k + 1)^2 - β' 2^k)`
  for a constant `A` depending only on `fp`, which tends to `0` since `(k + 1)^2 = o(2^k)`.  Take
  `n₀ = max fp.nScore (2 ^ max K_i)`.

Private helpers go in the namespace `Indefinite.LApp.LAppFixedMiddleAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LApp
noncomputable section

/-! ### `[X2]` Per-word bounds and summed long-sequence estimates -/

section LongTerms

namespace LAppFixedMiddleAux

section WordNormHelpers
open scoped Matrix.Norms.L2Operator

private theorem norm_wordOp_typ_le (hPB : PortBound) (hPB2 : PortBoundTwoSided) (fp : FixedParams)
    {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {β' : ℝ} (hβ0 : 0 < β') (hβ1 : β' ≤ 1 / 2)
    {w : List Change} (hw : ValidWord w) (heven : Even w.length) (h2 : 2 ≤ w.length)
    (hwβ : (w.length : ℝ) ≤ β' * (2 : ℝ) ^ k)
    (t : FixedHidden fp k) (θ_row : HiddenMat × fp.Rows k → ℝ) :
    ‖wordOpDistinct P k (fp.Rows k) (fun _ => .full) w (rowFiltersOf t θ_row) *
        ((1 : CMatrix (Aux k)) ⊗ₖ twoSidedSectorProj P k (fp.Rows k) (slotsA P) (slotsB P)
          (FreshBounds.uniform (fixedSectorBound β' k))
          (FreshBounds.uniform (fixedSectorBound β' k)))‖ ≤
      (64 : ℝ) ^ (w.length / 2) * β' ^ (w.length / 2 - 1) := by
  set a := fixedSectorBound β' k
  set l := w.length / 2
  have hlen : w.length = 2 * l := by
    rcases heven with ⟨r, hr⟩; omega
  have hl1 : 1 ≤ l := by omega
  have h := norm_wordOpDistinct_mul_auxTwoSidedSectorProj_le (κ := fp.Rows k) P hPB hPB2
    (fun _ => .full) hw heven h2 (rowFiltersOf t θ_row) a a
  rw [openSlots_full, openSlots_full, max_self] at h
  refine h.trans ?_
  have hprod : ∏ q : Fin w.length, ‖(rowFiltersOf t θ_row w[q].inMat)ᵀ‖ ≤ (2 : ℝ) ^ w.length := by
    calc ∏ q : Fin w.length, ‖(rowFiltersOf t θ_row w[q].inMat)ᵀ‖
        ≤ ∏ _q : Fin w.length, (2 : ℝ) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            (fun q _ => norm_transpose_rowFiltersOf_le t θ_row w[q].inMat)
      _ = (2 : ℝ) ^ w.length := by simp
  have hdiv : ((a + w.length : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ 2 * β' :=
    sectorBound_add_div_le hβ0.le hwβ
  have h1 : 1 + ((a + w.length : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ 2 := by linarith
  calc (2 : ℝ) ^ w.length * (∏ q : Fin w.length, ‖(rowFiltersOf t θ_row w[q].inMat)ᵀ‖) *
          (1 + ((a + w.length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ (l + 1) *
          (((a + w.length : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ (l - 1)
      ≤ (2 : ℝ) ^ w.length * (2 : ℝ) ^ w.length * (2 : ℝ) ^ (l + 1) * (2 * β') ^ (l - 1) := by
        gcongr
    _ = (64 : ℝ) ^ l * β' ^ (l - 1) := by
        rw [hlen, mul_pow]
        have h2pow : (2 : ℝ) ^ (2 * l) * (2 : ℝ) ^ (2 * l) * (2 : ℝ) ^ (l + 1) *
            (2 : ℝ) ^ (l - 1) = (64 : ℝ) ^ l := by
          rw [← pow_add, ← pow_add, ← pow_add]
          have hexp : 2 * l + 2 * l + (l + 1) + (l - 1) = 6 * l := by omega
          rw [hexp, pow_mul]; norm_num
        calc (2 : ℝ) ^ (2 * l) * (2 : ℝ) ^ (2 * l) * (2 : ℝ) ^ (l + 1) *
                ((2 : ℝ) ^ (l - 1) * β' ^ (l - 1))
            = ((2 : ℝ) ^ (2 * l) * (2 : ℝ) ^ (2 * l) * (2 : ℝ) ^ (l + 1) *
                (2 : ℝ) ^ (l - 1)) * β' ^ (l - 1) := by ring
          _ = (64 : ℝ) ^ l * β' ^ (l - 1) := by rw [h2pow]

private theorem norm_wordOp_crude_le (fp : FixedParams) {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {q : ℕ} (hP : P.CountLE q q)
    {β' : ℝ} (hβ0 : 0 < β') (hβ1 : β' ≤ 1 / 2)
    (hq : (q : ℝ) ≤ fixedTailC β' * ((2 : ℝ) ^ k) ^ 2)
    (w : List Change) (t : FixedHidden fp k) (θ_row : HiddenMat × fp.Rows k → ℝ) :
    ‖wordOpDistinct P k (fp.Rows k) (fun _ => .full) w (rowFiltersOf t θ_row)‖ ≤
      (2 * ((2 : ℝ) ^ k) ^ 2) ^ w.length := by
  have h := norm_wordOpDistinct_le (κ := fp.Rows k) P (fun _ => .full) w (rowFiltersOf t θ_row)
  rw [openSlots_full, openSlots_full, card_slotSet, card_slotSet] at h
  refine h.trans ?_
  have hq_le : (q : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := by
    have hc := fixedTailC_le_one hβ0.le hβ1
    nlinarith [sq_nonneg ((2 : ℝ) ^ k)]
  have hA : (P.slots false : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := (Nat.cast_le.mpr hP.1).trans hq_le
  have hB : (P.slots true : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := (Nat.cast_le.mpr hP.2).trans hq_le
  have hprod : ∏ q' : Fin w.length, ‖(rowFiltersOf t θ_row w[q'].inMat)ᵀ‖ ≤ (2 : ℝ) ^ w.length := by
    calc ∏ q' : Fin w.length, ‖(rowFiltersOf t θ_row w[q'].inMat)ᵀ‖
        ≤ ∏ _q' : Fin w.length, (2 : ℝ) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            (fun q' _ => norm_transpose_rowFiltersOf_le t θ_row w[q'].inMat)
      _ = (2 : ℝ) ^ w.length := by simp
  calc (P.slots false : ℝ) ^ boxCount w false * (P.slots true : ℝ) ^ boxCount w true *
          ∏ q' : Fin w.length, ‖(rowFiltersOf t θ_row w[q'].inMat)ᵀ‖
      ≤ (((2 : ℝ) ^ k) ^ 2) ^ boxCount w false * (((2 : ℝ) ^ k) ^ 2) ^ boxCount w true *
          (2 : ℝ) ^ w.length := by gcongr
    _ = (2 * ((2 : ℝ) ^ k) ^ 2) ^ w.length := by
        rw [← pow_add, boxCount_sum, mul_pow, mul_comm]

private theorem norm_closedTermIntegrand_fixed_le (hPB : PortBound) (hPB2 : PortBoundTwoSided)
    (fp : FixedParams) {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) {q : ℕ} (hP : P.CountLE q q) {β' : ℝ} (hβ0 : 0 < β') (hβ1 : β' ≤ 1 / 2)
    (hq : (q : ℝ) ≤ fixedTailC β' * ((2 : ℝ) ^ k) ^ 2)
    {w : List Change} (hw : Closed w) (hwβ : (w.length : ℝ) ≤ β' * (2 : ℝ) ^ k)
    (t : FixedHidden fp k) (θ_row : HiddenMat × fp.Rows k → ℝ) :
    ‖closedTermIntegrand P S 1 fp.η 1 fp.η 1 (fun _ => .full) w (t, (1, 1)) θ_row‖ ≤
      (2 : ℝ) ^ k * 2 *
        ((64 : ℝ) ^ (w.length / 2) * β' ^ (w.length / 2 - 1) +
          (2 * ((2 : ℝ) ^ k) ^ 2) ^ w.length *
            (3 * (1 / 2 : ℝ) ^ (fixedSectorBound β' k + 1))) := by
  set a := fixedSectorBound β' k
  set G := twoSidedSectorProj P k (fp.Rows k) (slotsA P) (slotsB P)
    (FreshBounds.uniform a) (FreshBounds.uniform a)
  have h := norm_closedTermIntegrand_le (κ := fp.Rows k) P S 1 fp.η 1 fp.η 1
    (fun _ => .full) w (t, (1, 1)) θ_row G
  rw [basePsiMask_full_mulVec_ψ, basePsiMask_full_mulVec_ψ] at h
  refine h.trans ?_
  have hv1 : Real.sqrt (∑ ω, ‖fixedPsi fp P S false t ω‖ ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr (normSq_fixedPsi_le_one fp P S false t)
  have hv2 : Real.sqrt (∑ ω, ‖fixedPsi fp P S true t ω‖ ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr (normSq_fixedPsi_le_one fp P S true t)
  have hexc : Real.sqrt (∑ ω, ‖((1 - liftEnv P k (fp.Rows k) G) *ᵥ
      fixedPsi fp P S true t) ω‖ ^ 2) ≤ 3 * (1 / 2 : ℝ) ^ (a + 1) :=
    sqrt_fixed_exceptional_twoSided_le fp P S hP hβ0 hβ1 hq true t
  have htyp := norm_wordOp_typ_le hPB hPB2 fp P hβ0 hβ1
    hw.1 (closed_even_length hw) (closed_two_le_length hw) hwβ t θ_row
  have hcr := norm_wordOp_crude_le fp P hP hβ0 hβ1 hq w t θ_row
  have htyp' : ‖wordOpDistinct P k (fp.Rows k) (fun _ => .full) w (rowFiltersOf t θ_row) *
        ((1 : CMatrix (Aux k)) ⊗ₖ G)‖ *
      Real.sqrt (∑ ω, ‖fixedPsi fp P S false t ω‖ ^ 2) *
      Real.sqrt (∑ ω, ‖fixedPsi fp P S true t ω‖ ^ 2) ≤
      (64 : ℝ) ^ (w.length / 2) * β' ^ (w.length / 2 - 1) := by
    calc _ ≤ ((64 : ℝ) ^ (w.length / 2) * β' ^ (w.length / 2 - 1)) * 1 * 1 := by gcongr
      _ = _ := by ring
  have hatyp' : ‖wordOpDistinct P k (fp.Rows k) (fun _ => .full) w (rowFiltersOf t θ_row)‖ *
      Real.sqrt (∑ ω, ‖fixedPsi fp P S false t ω‖ ^ 2) *
      Real.sqrt (∑ ω, ‖((1 - liftEnv P k (fp.Rows k) G) *ᵥ
        fixedPsi fp P S true t) ω‖ ^ 2) ≤
      (2 * ((2 : ℝ) ^ k) ^ 2) ^ w.length * (3 * (1 / 2 : ℝ) ^ (a + 1)) := by
    calc _ ≤ (2 * ((2 : ℝ) ^ k) ^ 2) ^ w.length * 1 * (3 * (1 / 2 : ℝ) ^ (a + 1)) := by gcongr
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_left (add_le_add htyp' hatyp') (by positivity)

private theorem norm_openTermIntegrand_fixed_le (hPB : PortBound) (hPB2 : PortBoundTwoSided)
    (fp : FixedParams) {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) {q : ℕ} (hP : P.CountLE q q) {β' : ℝ} (hβ0 : 0 < β') (hβ1 : β' ≤ 1 / 2)
    (hq : (q : ℝ) ≤ fixedTailC β' * ((2 : ℝ) ^ k) ^ 2)
    {w : List Change} (hw : ValidWord w) (heven : Even w.length) (h2 : 2 ≤ w.length)
    (hwβ : (w.length : ℝ) ≤ β' * (2 : ℝ) ^ k)
    (t : FixedHidden fp k) (θ_row : HiddenMat × fp.Rows k → ℝ) :
    ‖openTermIntegrand P S 1 fp.η 1 fp.η 1 (fun _ => .full) w (t, (1, 1)) θ_row‖ ≤
      ((2 : ℝ) ^ k) ^ 6 *
        ((64 : ℝ) ^ (w.length / 2) * β' ^ (w.length / 2 - 1) +
          (2 * ((2 : ℝ) ^ k) ^ 2) ^ w.length *
            (3 * (1 / 2 : ℝ) ^ (fixedSectorBound β' k + 1))) := by
  set a := fixedSectorBound β' k
  set G := twoSidedSectorProj P k (fp.Rows k) (slotsA P) (slotsB P)
    (FreshBounds.uniform a) (FreshBounds.uniform a)
  have h := norm_openTermIntegrand_le (κ := fp.Rows k) P S 1 fp.η 1 fp.η 1
    (fun _ => .full) w (t, (1, 1)) θ_row G
  rw [basePsiMask_full_mulVec_ψ, basePsiMask_full_mulVec_ψ] at h
  refine h.trans ?_
  have hv1 : Real.sqrt (∑ ω, ‖fixedPsi fp P S false t ω‖ ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr (normSq_fixedPsi_le_one fp P S false t)
  have hv2 : Real.sqrt (∑ ω, ‖fixedPsi fp P S true t ω‖ ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr (normSq_fixedPsi_le_one fp P S true t)
  have hexc : Real.sqrt (∑ ω, ‖((1 - liftEnv P k (fp.Rows k) G) *ᵥ
      fixedPsi fp P S true t) ω‖ ^ 2) ≤ 3 * (1 / 2 : ℝ) ^ (a + 1) :=
    sqrt_fixed_exceptional_twoSided_le fp P S hP hβ0 hβ1 hq true t
  have htyp := norm_wordOp_typ_le hPB hPB2 fp P hβ0 hβ1 hw heven h2 hwβ t θ_row
  have hcr := norm_wordOp_crude_le fp P hP hβ0 hβ1 hq w t θ_row
  have htyp' : ‖wordOpDistinct P k (fp.Rows k) (fun _ => .full) w (rowFiltersOf t θ_row) *
        ((1 : CMatrix (Aux k)) ⊗ₖ G)‖ *
      Real.sqrt (∑ ω, ‖fixedPsi fp P S false t ω‖ ^ 2) *
      Real.sqrt (∑ ω, ‖fixedPsi fp P S true t ω‖ ^ 2) ≤
      (64 : ℝ) ^ (w.length / 2) * β' ^ (w.length / 2 - 1) := by
    calc _ ≤ ((64 : ℝ) ^ (w.length / 2) * β' ^ (w.length / 2 - 1)) * 1 * 1 := by gcongr
      _ = _ := by ring
  have hatyp' : ‖wordOpDistinct P k (fp.Rows k) (fun _ => .full) w (rowFiltersOf t θ_row)‖ *
      Real.sqrt (∑ ω, ‖fixedPsi fp P S false t ω‖ ^ 2) *
      Real.sqrt (∑ ω, ‖((1 - liftEnv P k (fp.Rows k) G) *ᵥ
        fixedPsi fp P S true t) ω‖ ^ 2) ≤
      (2 * ((2 : ℝ) ^ k) ^ 2) ^ w.length * (3 * (1 / 2 : ℝ) ^ (a + 1)) := by
    calc _ ≤ (2 * ((2 : ℝ) ^ k) ^ 2) ^ w.length * 1 * (3 * (1 / 2 : ℝ) ^ (a + 1)) := by gcongr
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_left (add_le_add htyp' hatyp') (by positivity)

end WordNormHelpers

private theorem card_closedWords_le (L : ℕ) : (closedWords L).card ≤ 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [closedWords_succ]
    have hcard_of : (closedWordsOfLen L).card ≤ 2 ^ L := by
      rw [card_closedWordsOfLen]
      split_ifs with h
      · exact Nat.pow_le_pow_right (by norm_num) (by omega)
      · exact Nat.zero_le _
    calc (closedWords L ∪ closedWordsOfLen L).card
        ≤ (closedWords L).card + (closedWordsOfLen L).card := Finset.card_union_le _ _
      _ ≤ 2 ^ L + 2 ^ L := Nat.add_le_add ih hcard_of
      _ = 2 ^ (L + 1) := by ring

private theorem cube_le_thirtytwo_mul_two_pow (k : ℕ) : (k + 1) ^ 3 ≤ 32 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 3
    · interval_cases k <;> norm_num
    · have hstep : (k + 1 + 1) ^ 3 ≤ 2 * (k + 1) ^ 3 := by
        nlinarith [sq_nonneg k]
      calc (k + 1 + 1) ^ 3 ≤ 2 * (k + 1) ^ 3 := hstep
        _ ≤ 2 * (32 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
        _ = 32 * 2 ^ (k + 1) := by ring

private theorem mul_sq_le_two_pow (M k : ℕ) (hk : 32 * M ≤ k) : M * (k + 1) ^ 2 ≤ 2 ^ k := by
  have h1 : 32 * (M * (k + 1) ^ 2) ≤ (k + 1) ^ 3 := by
    have : 32 * M ≤ k + 1 := by omega
    nlinarith [sq_nonneg (k + 1)]
  have h2 := cube_le_thirtytwo_mul_two_pow k
  omega

end LAppFixedMiddleAux

/-- **Per-word closed-sequence bound (`[X2]`)**: any closed sequence `w` of length `2l`
(`|w| ≤ r_h`, `|w| ≤ β' n`) contributes `O_{η,ρ}(1)^l β'^{l-1}` from the typical two-sided sector
plus an exponentially decaying atypical tail. -/
theorem norm_fixedSeqTerm_le (hPB : PortBound) (hPB2 : PortBoundTwoSided) (fp : FixedParams)
    {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    {q : ℕ} (hP : P.CountLE q q) {β' : ℝ} (hβ0 : 0 < β') (hβ1 : β' ≤ 1 / 2)
    (hq : (q : ℝ) ≤ fixedTailC β' * ((2 : ℝ) ^ k) ^ 2)
    {w : List Change} (hw : Closed w) (hwr : w.length ≤ fp.hiddenRows k)
    (hwβ : (w.length : ℝ) ≤ β' * (2 : ℝ) ^ k) :
    ‖fixedSeqTerm fp P S w‖ ≤
      (4 / fp.ρ) * (256 * (fp.h0 / fp.ρ) ^ 2) ^ (w.length / 2) * β' ^ (w.length / 2 - 1) +
      (12 / fp.ρ) * (4 * fp.h0 / fp.ρ * ((2 : ℝ) ^ k) ^ 2) ^ w.length *
        (1 / 2 : ℝ) ^ (fixedSectorBound β' k + 1) := by
  set a := fixedSectorBound β' k
  set G := twoSidedSectorProj P k (fp.Rows k) (slotsA P) (slotsB P)
    (FreshBounds.uniform a) (FreshBounds.uniform a)
  set sc := (2 / (fp.ρ * (2 : ℝ) ^ k)) * (2 * fp.h0 / fp.ρ) ^ w.length
  set BI := (2 : ℝ) ^ k * 2 *
    ((64 : ℝ) ^ (w.length / 2) * β' ^ (w.length / 2 - 1) +
      (2 * ((2 : ℝ) ^ k) ^ 2) ^ w.length * (3 * (1 / 2 : ℝ) ^ (a + 1)))
  have hsc := seqScalarClosed_fixed_le fp k hw hwr
  have hpt : ∀ (t : FixedHidden fp k) (θ_row : HiddenMat × fp.Rows k → ℝ),
      ‖closedTermIntegrand P S 1 fp.η 1 fp.η 1 (fun _ => .full) w (t, (1, 1)) θ_row‖ ≤ BI :=
    fun t θ_row =>
      LAppFixedMiddleAux.norm_closedTermIntegrand_fixed_le hPB hPB2 fp P S hP hβ0 hβ1 hq hw hwβ
        t θ_row
  have hinner : ∀ t : FixedHidden fp k,
      ‖closedTermInner P S 1 fp.η 1 fp.η 1 (fun _ => .full) w (t, (1, 1))‖ ≤ BI := fun t => by
    unfold closedTermInner
    simpa using norm_integral_le_of_norm_le_const (μ := rowWeightPi (HiddenMat × fp.Rows k))
      (Filter.Eventually.of_forall (hpt t))
  have houter : ‖∫ t, closedTermInner P S 1 fp.η 1 fp.η 1 (fun _ => .full) w (t, (1, 1))
      ∂fixedMeasure fp k‖ ≤ BI := by
    simpa using norm_integral_le_of_norm_le_const (μ := fixedMeasure fp k)
      (Filter.Eventually.of_forall hinner)
  have hsc_nn : 0 ≤ sc := by
    have := fp.h0_pos; have := fp.ρ_pos; positivity
  have heval : sc * BI =
      (4 / fp.ρ) * (256 * (fp.h0 / fp.ρ) ^ 2) ^ (w.length / 2) * β' ^ (w.length / 2 - 1) +
      (12 / fp.ρ) * (4 * fp.h0 / fp.ρ * ((2 : ℝ) ^ k) ^ 2) ^ w.length *
        (1 / 2 : ℝ) ^ (a + 1) := by
    have hlen : w.length = 2 * (w.length / 2) := by
      rcases closed_even_length hw with ⟨r, hr⟩; omega
    have hpow : (2 * fp.h0 / fp.ρ) ^ w.length = (4 * (fp.h0 / fp.ρ) ^ 2) ^ (w.length / 2) := by
      conv_lhs => rw [hlen, pow_mul]
      congr 1; ring
    have hn : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hterm1 : (2 / (fp.ρ * (2 : ℝ) ^ k)) * (2 * fp.h0 / fp.ρ) ^ w.length *
        ((2 : ℝ) ^ k * 2 * ((64 : ℝ) ^ (w.length / 2) * β' ^ (w.length / 2 - 1))) =
        (4 / fp.ρ) * (256 * (fp.h0 / fp.ρ) ^ 2) ^ (w.length / 2) * β' ^ (w.length / 2 - 1) := by
      rw [hpow]
      have hmul : (4 * (fp.h0 / fp.ρ) ^ 2) ^ (w.length / 2) * (64 : ℝ) ^ (w.length / 2) =
          (256 * (fp.h0 / fp.ρ) ^ 2) ^ (w.length / 2) := by
        rw [← mul_pow]; congr 1; ring
      calc (2 / (fp.ρ * (2 : ℝ) ^ k)) * (4 * (fp.h0 / fp.ρ) ^ 2) ^ (w.length / 2) *
              ((2 : ℝ) ^ k * 2 * ((64 : ℝ) ^ (w.length / 2) * β' ^ (w.length / 2 - 1)))
          = ((2 : ℝ) ^ k / (2 : ℝ) ^ k) * (4 / fp.ρ) *
              ((4 * (fp.h0 / fp.ρ) ^ 2) ^ (w.length / 2) * (64 : ℝ) ^ (w.length / 2)) *
              β' ^ (w.length / 2 - 1) := by ring
        _ = (4 / fp.ρ) * (256 * (fp.h0 / fp.ρ) ^ 2) ^ (w.length / 2) *
              β' ^ (w.length / 2 - 1) := by rw [div_self hn, one_mul, hmul]
    have hterm2 : (2 / (fp.ρ * (2 : ℝ) ^ k)) * (2 * fp.h0 / fp.ρ) ^ w.length *
        ((2 : ℝ) ^ k * 2 * ((2 * ((2 : ℝ) ^ k) ^ 2) ^ w.length * (3 * (1 / 2 : ℝ) ^ (a + 1)))) =
        (12 / fp.ρ) * (4 * fp.h0 / fp.ρ * ((2 : ℝ) ^ k) ^ 2) ^ w.length *
          (1 / 2 : ℝ) ^ (a + 1) := by
      have hmul : (2 * fp.h0 / fp.ρ) ^ w.length * (2 * ((2 : ℝ) ^ k) ^ 2) ^ w.length =
          (4 * fp.h0 / fp.ρ * ((2 : ℝ) ^ k) ^ 2) ^ w.length := by
        rw [← mul_pow]; congr 1; ring
      calc (2 / (fp.ρ * (2 : ℝ) ^ k)) * (2 * fp.h0 / fp.ρ) ^ w.length *
              ((2 : ℝ) ^ k * 2 *
                ((2 * ((2 : ℝ) ^ k) ^ 2) ^ w.length * (3 * (1 / 2 : ℝ) ^ (a + 1))))
          = ((2 : ℝ) ^ k / (2 : ℝ) ^ k) * (12 / fp.ρ) *
              ((2 * fp.h0 / fp.ρ) ^ w.length * (2 * ((2 : ℝ) ^ k) ^ 2) ^ w.length) *
              (1 / 2 : ℝ) ^ (a + 1) := by ring
        _ = (12 / fp.ρ) * (4 * fp.h0 / fp.ρ * ((2 : ℝ) ^ k) ^ 2) ^ w.length *
              (1 / 2 : ℝ) ^ (a + 1) := by rw [div_self hn, one_mul, hmul]
    dsimp only [sc, BI]
    rw [mul_add, mul_add, hterm1, hterm2]
  rw [fixedSeqTerm, seqTermFixedUV, fp.card_rows, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hsc.1]
  exact (mul_le_mul hsc.2 houter (norm_nonneg _) hsc_nn).trans_eq heval

/-- **Per-word open-sequence bound (`[X2]`)**: any valid open word `w` of even length `2l ≥ 2`
(`|w| + 1 ≤ r_h`, `|w| ≤ β' n`) contributes `n⁶ · O_{η,ρ}(1)^l β'^{l-1}` from the typical two-sided
sector plus an exponentially decaying atypical tail. -/
theorem norm_fixedOpenTerm_le (hPB : PortBound) (hPB2 : PortBoundTwoSided) (fp : FixedParams)
    {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    {q : ℕ} (hP : P.CountLE q q) {β' : ℝ} (hβ0 : 0 < β') (hβ1 : β' ≤ 1 / 2)
    (hq : (q : ℝ) ≤ fixedTailC β' * ((2 : ℝ) ^ k) ^ 2)
    {w : List Change} (hw : ValidWord w) (heven : Even w.length) (h2 : 2 ≤ w.length)
    (hwr : w.length + 1 ≤ fp.hiddenRows k) (hwβ : (w.length : ℝ) ≤ β' * (2 : ℝ) ^ k) :
    ‖fixedOpenTerm fp P S w‖ ≤
      ((2 : ℝ) ^ k) ^ 6 * (256 * (fp.h0 / fp.ρ) ^ 2) ^ (w.length / 2) * β' ^ (w.length / 2 - 1) +
      3 * ((2 : ℝ) ^ k) ^ 6 * (4 * fp.h0 / fp.ρ * ((2 : ℝ) ^ k) ^ 2) ^ w.length *
        (1 / 2 : ℝ) ^ (fixedSectorBound β' k + 1) := by
  set a := fixedSectorBound β' k
  set G := twoSidedSectorProj P k (fp.Rows k) (slotsA P) (slotsB P)
    (FreshBounds.uniform a) (FreshBounds.uniform a)
  set sc := (2 * fp.h0 / fp.ρ) ^ w.length
  set BI := ((2 : ℝ) ^ k) ^ 6 *
    ((64 : ℝ) ^ (w.length / 2) * β' ^ (w.length / 2 - 1) +
      (2 * ((2 : ℝ) ^ k) ^ 2) ^ w.length * (3 * (1 / 2 : ℝ) ^ (a + 1)))
  have hsc := seqScalarOpen_fixed_le fp k hw hwr
  have hpt : ∀ (t : FixedHidden fp k) (θ_row : HiddenMat × fp.Rows k → ℝ),
      ‖openTermIntegrand P S 1 fp.η 1 fp.η 1 (fun _ => .full) w (t, (1, 1)) θ_row‖ ≤ BI :=
    fun t θ_row =>
      LAppFixedMiddleAux.norm_openTermIntegrand_fixed_le hPB hPB2 fp P S hP hβ0 hβ1 hq
        hw heven h2 hwβ t θ_row
  have hinner : ∀ t : FixedHidden fp k,
      ‖openTermInner P S 1 fp.η 1 fp.η 1 (fun _ => .full) w (t, (1, 1))‖ ≤ BI := fun t => by
    unfold openTermInner
    simpa using norm_integral_le_of_norm_le_const (μ := rowWeightPi (HiddenMat × fp.Rows k))
      (Filter.Eventually.of_forall (hpt t))
  have houter : ‖∫ t, openTermInner P S 1 fp.η 1 fp.η 1 (fun _ => .full) w (t, (1, 1))
      ∂fixedMeasure fp k‖ ≤ BI := by
    simpa using norm_integral_le_of_norm_le_const (μ := fixedMeasure fp k)
      (Filter.Eventually.of_forall hinner)
  have hsc_nn : 0 ≤ sc := by
    have := fp.h0_pos; have := fp.ρ_pos; positivity
  have heval : sc * BI =
      ((2 : ℝ) ^ k) ^ 6 * (256 * (fp.h0 / fp.ρ) ^ 2) ^ (w.length / 2) * β' ^ (w.length / 2 - 1) +
      3 * ((2 : ℝ) ^ k) ^ 6 * (4 * fp.h0 / fp.ρ * ((2 : ℝ) ^ k) ^ 2) ^ w.length *
        (1 / 2 : ℝ) ^ (a + 1) := by
    have hlen : w.length = 2 * (w.length / 2) := by
      rcases heven with ⟨r, hr⟩; omega
    have hpow : (2 * fp.h0 / fp.ρ) ^ w.length = (4 * (fp.h0 / fp.ρ) ^ 2) ^ (w.length / 2) := by
      conv_lhs => rw [hlen, pow_mul]
      congr 1; ring
    have hterm1 : (2 * fp.h0 / fp.ρ) ^ w.length *
        (((2 : ℝ) ^ k) ^ 6 * ((64 : ℝ) ^ (w.length / 2) * β' ^ (w.length / 2 - 1))) =
        ((2 : ℝ) ^ k) ^ 6 * (256 * (fp.h0 / fp.ρ) ^ 2) ^ (w.length / 2) *
          β' ^ (w.length / 2 - 1) := by
      rw [hpow]
      have hmul : (4 * (fp.h0 / fp.ρ) ^ 2) ^ (w.length / 2) * (64 : ℝ) ^ (w.length / 2) =
          (256 * (fp.h0 / fp.ρ) ^ 2) ^ (w.length / 2) := by
        rw [← mul_pow]; congr 1; ring
      linear_combination ((2 : ℝ) ^ k) ^ 6 * β' ^ (w.length / 2 - 1) * hmul
    have hterm2 : (2 * fp.h0 / fp.ρ) ^ w.length *
        (((2 : ℝ) ^ k) ^ 6 * ((2 * ((2 : ℝ) ^ k) ^ 2) ^ w.length * (3 * (1 / 2 : ℝ) ^ (a + 1)))) =
        3 * ((2 : ℝ) ^ k) ^ 6 * (4 * fp.h0 / fp.ρ * ((2 : ℝ) ^ k) ^ 2) ^ w.length *
          (1 / 2 : ℝ) ^ (a + 1) := by
      have hmul : (2 * fp.h0 / fp.ρ) ^ w.length * (2 * ((2 : ℝ) ^ k) ^ 2) ^ w.length =
          (4 * fp.h0 / fp.ρ * ((2 : ℝ) ^ k) ^ 2) ^ w.length := by
        rw [← mul_pow]; congr 1; ring
      linear_combination 3 * ((2 : ℝ) ^ k) ^ 6 * (1 / 2 : ℝ) ^ (a + 1) * hmul
    dsimp only [sc, BI]
    rw [mul_add, mul_add, hterm1, hterm2]
  rw [fixedOpenTerm, openTermFixedUV, fp.card_rows, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hsc.1]
  exact (mul_le_mul hsc.2 houter (norm_nonneg _) hsc_nn).trans_eq heval

/-- **Sum of all longer closed sequences (`4 ≤ |w| < L`, `[X2]`)**: bounded by the geometric sum
`C² β' / (1 - C β')` plus the closed atypical tail. -/
theorem norm_sum_fixedLongClosed_le (hPB : PortBound) (hPB2 : PortBoundTwoSided)
    (fp : FixedParams) {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) {q : ℕ} (hP : P.CountLE q q)
    {β' : ℝ} (hβ0 : 0 < β') (hβ1 : β' ≤ 1 / 2) (hCβ : fixedSeqConst fp * β' < 1)
    (hq : (q : ℝ) ≤ fixedTailC β' * ((2 : ℝ) ^ k) ^ 2)
    {L : ℕ} (hLr : L ≤ fp.hiddenRows k) (hLβ : (L : ℝ) ≤ β' * (2 : ℝ) ^ k) :
    ‖∑ w ∈ (closedWords L).filter (fun w => 4 ≤ w.length), fixedSeqTerm fp P S w‖ ≤
      fixedSeqConst fp ^ 2 * β' / (1 - fixedSeqConst fp * β') +
      (12 / fp.ρ) * (fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2) ^ L *
        (1 / 2 : ℝ) ^ (fixedSectorBound β' k + 1) := by
  set Slong := (closedWords L).filter (fun w => 4 ≤ w.length)
  set typTerm : List Change → ℝ := fun w =>
    (4 / fp.ρ) * (256 * (fp.h0 / fp.ρ) ^ 2) ^ (w.length / 2) * β' ^ (w.length / 2 - 1)
  set atypWord : ℝ :=
    (12 / fp.ρ) * (fixedAtypBase fp / 2 * ((2 : ℝ) ^ k) ^ 2) ^ L *
      (1 / 2 : ℝ) ^ (fixedSectorBound β' k + 1)
  have hword : ∀ w ∈ Slong, ‖fixedSeqTerm fp P S w‖ ≤ typTerm w + atypWord := by
    intro w hw
    obtain ⟨hwc, h4⟩ := Finset.mem_filter.mp hw
    obtain ⟨hcl, hlt⟩ := mem_closedWords.mp hwc
    have h := norm_fixedSeqTerm_le hPB hPB2 fp P S hP hβ0 hβ1 hq hcl
      (hlt.le.trans hLr) ((Nat.cast_le.mpr hlt.le).trans hLβ)
    refine h.trans (add_le_add le_rfl ?_)
    have hbase1 : 4 * fp.h0 / fp.ρ * ((2 : ℝ) ^ k) ^ 2 ≤
        fixedAtypBase fp / 2 * ((2 : ℝ) ^ k) ^ 2 :=
      mul_le_mul_of_nonneg_right (four_h0_div_rho_le_half_fixedAtypBase fp) (by positivity)
    have hge1 : (1 : ℝ) ≤ fixedAtypBase fp / 2 * ((2 : ℝ) ^ k) ^ 2 := by
      have h2 := two_le_fixedAtypBase fp
      have hn1 : (1 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      nlinarith
    have hpow : (4 * fp.h0 / fp.ρ * ((2 : ℝ) ^ k) ^ 2) ^ w.length ≤
        (fixedAtypBase fp / 2 * ((2 : ℝ) ^ k) ^ 2) ^ L :=
      (pow_le_pow_left₀ (by have := fp.h0_pos; have := fp.ρ_pos; positivity) hbase1 _).trans
        (pow_le_pow_right₀ hge1 hlt.le)
    have hρ : 0 < fp.ρ := fp.ρ_pos
    dsimp only [atypWord]
    gcongr
  have hsum_atyp : ∑ _w ∈ Slong, atypWord ≤
      (12 / fp.ρ) * (fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2) ^ L *
        (1 / 2 : ℝ) ^ (fixedSectorBound β' k + 1) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Slong.card : ℝ) ≤ (2 : ℝ) ^ L := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (LAppFixedMiddleAux.card_closedWords_le L)
    have hatyp_nn : 0 ≤ atypWord := by
      have := fp.ρ_pos; have := two_le_fixedAtypBase fp; positivity
    calc (Slong.card : ℝ) * atypWord
        ≤ (2 : ℝ) ^ L * atypWord := mul_le_mul_of_nonneg_right hcard hatyp_nn
      _ = (12 / fp.ρ) * (fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2) ^ L *
            (1 / 2 : ℝ) ^ (fixedSectorBound β' k + 1) := by
          dsimp only [atypWord]
          have hmul : (2 : ℝ) ^ L * (fixedAtypBase fp / 2 * ((2 : ℝ) ^ k) ^ 2) ^ L =
              (fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2) ^ L := by
            rw [← mul_pow]; congr 1; ring
          linear_combination (12 / fp.ρ) * (1 / 2 : ℝ) ^ (fixedSectorBound β' k + 1) * hmul
  have hsum_typ : ∑ w ∈ Slong, typTerm w ≤
      fixedSeqConst fp ^ 2 * β' / (1 - fixedSeqConst fp * β') := by
    set J := (Finset.range L).filter (fun m => 4 ≤ m)
    have hpart : Slong = J.biUnion closedWordsOfLen := by
      ext w
      simp only [Slong, J, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
        mem_closedWords, mem_closedWordsOfLen]
      exact ⟨fun ⟨⟨hw, hlt⟩, h4⟩ => ⟨w.length, ⟨hlt, h4⟩, hw, rfl⟩,
        fun ⟨m, ⟨hlt, h4⟩, hw, hlen⟩ => ⟨⟨hw, hlen ▸ hlt⟩, hlen ▸ h4⟩⟩
    have hdisj : Set.PairwiseDisjoint (J : Set ℕ) closedWordsOfLen := by
      intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact hne ((mem_closedWordsOfLen.mp h1).2.symm.trans (mem_closedWordsOfLen.mp h2).2)
    rw [hpart, Finset.sum_biUnion hdisj]
    set C := fixedSeqConst fp
    have hC0 : 0 < C := fixedSeqConst_pos fp
    have hlen_bd : ∀ m ∈ J, ∑ w ∈ closedWordsOfLen m, typTerm w ≤
        if Even m then C ^ (m / 2) * β' ^ (m / 2 - 1) else 0 := by
      intro m hm
      have h4 : 4 ≤ m := (Finset.mem_filter.mp hm).2
      have hcongr : ∑ w ∈ closedWordsOfLen m, typTerm w =
          ((closedWordsOfLen m).card : ℝ) *
            ((4 / fp.ρ) * (256 * (fp.h0 / fp.ρ) ^ 2) ^ (m / 2) * β' ^ (m / 2 - 1)) := by
        calc ∑ w ∈ closedWordsOfLen m, typTerm w
            = ∑ _w ∈ closedWordsOfLen m,
                ((4 / fp.ρ) * (256 * (fp.h0 / fp.ρ) ^ 2) ^ (m / 2) * β' ^ (m / 2 - 1)) :=
              Finset.sum_congr rfl fun w hw => by
                dsimp only [typTerm]; rw [(mem_closedWordsOfLen.mp hw).2]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hcongr, card_closedWordsOfLen]
      by_cases hev : Even m
      · rw [if_pos hev, if_pos ⟨hev, by omega⟩]
        push_cast
        set l := m / 2
        have hl1 : 1 ≤ l := by omega
        have h2pow : (2 : ℝ) ^ (l - 1) * (4 / fp.ρ) * (256 * (fp.h0 / fp.ρ) ^ 2) ^ l =
            (2 / fp.ρ) * (512 * (fp.h0 / fp.ρ) ^ 2) ^ l := by
          have h4eq : (2 : ℝ) ^ (l - 1) * 4 = 2 * (2 : ℝ) ^ l := by
            have : (2 : ℝ) ^ l = 2 * (2 : ℝ) ^ (l - 1) := by
              conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ]
              ring
            linarith
          have h512 : (2 : ℝ) ^ l * (256 * (fp.h0 / fp.ρ) ^ 2) ^ l =
              (512 * (fp.h0 / fp.ρ) ^ 2) ^ l := by
            rw [← mul_pow]; congr 1; ring
          calc (2 : ℝ) ^ (l - 1) * (4 / fp.ρ) * (256 * (fp.h0 / fp.ρ) ^ 2) ^ l
              = ((2 : ℝ) ^ (l - 1) * 4) / fp.ρ * (256 * (fp.h0 / fp.ρ) ^ 2) ^ l := by ring
            _ = (2 / fp.ρ) * ((2 : ℝ) ^ l * (256 * (fp.h0 / fp.ρ) ^ 2) ^ l) := by
                rw [h4eq]; ring
            _ = (2 / fp.ρ) * (512 * (fp.h0 / fp.ρ) ^ 2) ^ l := by rw [h512]
        calc (2 : ℝ) ^ (l - 1) *
                ((4 / fp.ρ) * (256 * (fp.h0 / fp.ρ) ^ 2) ^ l * β' ^ (l - 1))
            = ((2 : ℝ) ^ (l - 1) * (4 / fp.ρ) * (256 * (fp.h0 / fp.ρ) ^ 2) ^ l) *
                β' ^ (l - 1) := by ring
          _ = (2 / fp.ρ) * (512 * (fp.h0 / fp.ρ) ^ 2) ^ l * β' ^ (l - 1) := by rw [h2pow]
          _ ≤ C ^ l * β' ^ (l - 1) :=
              mul_le_mul_of_nonneg_right (two_div_rho_mul_pow_le_fixedSeqConst_pow fp hl1)
                (by positivity)
      · rw [if_neg hev, if_neg (fun h => hev h.1)]; simp
    calc ∑ m ∈ J, ∑ w ∈ closedWordsOfLen m, typTerm w
        ≤ ∑ m ∈ J, if Even m then C ^ (m / 2) * β' ^ (m / 2 - 1) else 0 :=
          Finset.sum_le_sum hlen_bd
      _ = ∑ m ∈ J.filter Even, C ^ (m / 2) * β' ^ (m / 2 - 1) :=
          (Finset.sum_filter (s := J) (p := Even)
            (f := fun m => C ^ (m / 2) * β' ^ (m / 2 - 1))).symm
      _ ≤ ∑ j ∈ Finset.range L, C ^ 2 * β' * (C * β') ^ j := by
          have hsub : (J.filter Even).image (fun m => m / 2 - 2) ⊆ Finset.range L := by
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
            have hmlt := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1)
            exact Finset.mem_range.mpr (by omega)
          have hinj : Set.InjOn (fun m => m / 2 - 2) (J.filter Even) := by
            intro m₁ h1 m₂ h2 heq
            dsimp only at heq
            have h1' := Finset.mem_filter.mp h1
            have h2' := Finset.mem_filter.mp h2
            have h4₁ : 4 ≤ m₁ := (Finset.mem_filter.mp h1'.1).2
            have h4₂ : 4 ≤ m₂ := (Finset.mem_filter.mp h2'.1).2
            rcases h1'.2 with ⟨r₁, hr₁⟩
            rcases h2'.2 with ⟨r₂, hr₂⟩
            omega
          have hrew : ∑ m ∈ J.filter Even, C ^ (m / 2) * β' ^ (m / 2 - 1) =
              ∑ j ∈ (J.filter Even).image (fun m => m / 2 - 2), C ^ 2 * β' * (C * β') ^ j := by
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun m hm => ?_
            have h4 : 4 ≤ m := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
            set l := m / 2
            have hCpow : C ^ l = C ^ 2 * C ^ (l - 2) := by
              rw [← pow_add]; congr 1; omega
            have hβpow : β' ^ (l - 1) = β' * β' ^ (l - 2) := by
              rw [← pow_succ']; congr 1; omega
            rw [hCpow, hβpow, mul_pow]
            ring
          rw [hrew]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by positivity
      _ = C ^ 2 * β' * ∑ j ∈ Finset.range L, (C * β') ^ j := by rw [← Finset.mul_sum]
      _ ≤ C ^ 2 * β' / (1 - C * β') := by
          have hgeom : ∑ j ∈ Finset.range L, (C * β') ^ j ≤ (1 - C * β')⁻¹ := by
            rw [geom_sum_eq (by linarith : C * β' ≠ 1)]
            have h1 : 1 - (C * β') ^ L ≤ 1 := by linarith [pow_nonneg (mul_pos hC0 hβ0).le L]
            have h2 : 0 < 1 - C * β' := by linarith
            calc ((C * β') ^ L - 1) / (C * β' - 1)
                = (1 - (C * β') ^ L) / (1 - C * β') := by
                  rw [← neg_div_neg_eq]; ring_nf
              _ ≤ 1 / (1 - C * β') := div_le_div_of_nonneg_right h1 h2.le
              _ = (1 - C * β')⁻¹ := one_div _
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hgeom (by positivity)
  calc ‖∑ w ∈ Slong, fixedSeqTerm fp P S w‖
      ≤ ∑ w ∈ Slong, ‖fixedSeqTerm fp P S w‖ := norm_sum_le _ _
    _ ≤ ∑ w ∈ Slong, (typTerm w + atypWord) := Finset.sum_le_sum hword
    _ = ∑ w ∈ Slong, typTerm w + ∑ _w ∈ Slong, atypWord := Finset.sum_add_distrib
    _ ≤ _ := add_le_add hsum_typ hsum_atyp

/-- **Open remainder bound at even depth `L ≥ 2` (`[X2]`)**: bounded by
`n⁶ C^(L/2) β'^(L/2 - 1)` plus the open atypical tail. -/
theorem norm_fixedSeqRemainder_le (hPB : PortBound) (hPB2 : PortBoundTwoSided) (fp : FixedParams)
    {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    {q : ℕ} (hP : P.CountLE q q) {β' : ℝ} (hβ0 : 0 < β') (hβ1 : β' ≤ 1 / 2)
    (hq : (q : ℝ) ≤ fixedTailC β' * ((2 : ℝ) ^ k) ^ 2)
    {L : ℕ} (hLeven : Even L) (hL2 : 2 ≤ L)
    (hLr : L + 1 ≤ fp.hiddenRows k) (hLβ : (L : ℝ) ≤ β' * (2 : ℝ) ^ k) :
    ‖fixedSeqRemainder fp P S L‖ ≤
      ((2 : ℝ) ^ k) ^ 6 * fixedSeqConst fp ^ (L / 2) * β' ^ (L / 2 - 1) +
      3 * ((2 : ℝ) ^ k) ^ 6 * (fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2) ^ L *
        (1 / 2 : ℝ) ^ (fixedSectorBound β' k + 1) := by
  set B := ((2 : ℝ) ^ k) ^ 6 * (256 * (fp.h0 / fp.ρ) ^ 2) ^ (L / 2) * β' ^ (L / 2 - 1) +
    3 * ((2 : ℝ) ^ k) ^ 6 * (4 * fp.h0 / fp.ρ * ((2 : ℝ) ^ k) ^ 2) ^ L *
      (1 / 2 : ℝ) ^ (fixedSectorBound β' k + 1)
  have h1 : ‖fixedSeqRemainder fp P S L‖ ≤ ((validWords L).card : ℝ) * B := by
    rw [fixedSeqRemainder, seqRemainderFixedUV]
    calc ‖∑ w ∈ validWords L, fixedOpenTerm fp P S w‖
        ≤ ∑ w ∈ validWords L, ‖fixedOpenTerm fp P S w‖ := norm_sum_le _ _
      _ ≤ ∑ _w ∈ validWords L, B := Finset.sum_le_sum fun w hw => by
          obtain ⟨hv, hlen⟩ := mem_validWords.mp hw
          simpa only [B, hlen] using norm_fixedOpenTerm_le hPB hPB2 fp P S hP hβ0 hβ1 hq
            hv (hlen ▸ hLeven) (hlen ▸ hL2) (hlen ▸ hLr) (hlen ▸ hLβ)
      _ = ((validWords L).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [card_validWords] at h1
  push_cast at h1
  refine h1.trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · have h512 : (2 : ℝ) ^ (L / 2) * (256 * (fp.h0 / fp.ρ) ^ 2) ^ (L / 2) =
        (512 * (fp.h0 / fp.ρ) ^ 2) ^ (L / 2) := by
      rw [← mul_pow]; congr 1; ring
    have hb : (512 * (fp.h0 / fp.ρ) ^ 2) ^ (L / 2) ≤ fixedSeqConst fp ^ (L / 2) :=
      pow_le_pow_left₀ (by positivity) (base_le_fixedSeqConst fp) _
    calc (2 : ℝ) ^ (L / 2) *
            (((2 : ℝ) ^ k) ^ 6 * (256 * (fp.h0 / fp.ρ) ^ 2) ^ (L / 2) * β' ^ (L / 2 - 1))
        = ((2 : ℝ) ^ k) ^ 6 * ((2 : ℝ) ^ (L / 2) * (256 * (fp.h0 / fp.ρ) ^ 2) ^ (L / 2)) *
            β' ^ (L / 2 - 1) := by ring
      _ = ((2 : ℝ) ^ k) ^ 6 * (512 * (fp.h0 / fp.ρ) ^ 2) ^ (L / 2) * β' ^ (L / 2 - 1) := by
          rw [h512]
      _ ≤ ((2 : ℝ) ^ k) ^ 6 * fixedSeqConst fp ^ (L / 2) * β' ^ (L / 2 - 1) := by gcongr
  · have h2le : (2 : ℝ) ^ (L / 2) ≤ (2 : ℝ) ^ L :=
      pow_le_pow_right₀ (by norm_num) (Nat.div_le_self L 2)
    have hbase : 4 * fp.h0 / fp.ρ * ((2 : ℝ) ^ k) ^ 2 ≤
        fixedAtypBase fp / 2 * ((2 : ℝ) ^ k) ^ 2 :=
      mul_le_mul_of_nonneg_right (four_h0_div_rho_le_half_fixedAtypBase fp) (by positivity)
    have hmul : (2 : ℝ) ^ L * (fixedAtypBase fp / 2 * ((2 : ℝ) ^ k) ^ 2) ^ L =
        (fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2) ^ L := by
      rw [← mul_pow]; congr 1; ring
    have hρ : 0 < fp.ρ := fp.ρ_pos
    have hh0 : 0 < fp.h0 := fp.h0_pos
    calc (2 : ℝ) ^ (L / 2) *
            (3 * ((2 : ℝ) ^ k) ^ 6 * (4 * fp.h0 / fp.ρ * ((2 : ℝ) ^ k) ^ 2) ^ L *
              (1 / 2 : ℝ) ^ (fixedSectorBound β' k + 1))
        ≤ (2 : ℝ) ^ L *
            (3 * ((2 : ℝ) ^ k) ^ 6 * (fixedAtypBase fp / 2 * ((2 : ℝ) ^ k) ^ 2) ^ L *
              (1 / 2 : ℝ) ^ (fixedSectorBound β' k + 1)) := by gcongr
      _ = 3 * ((2 : ℝ) ^ k) ^ 6 *
            ((2 : ℝ) ^ L * (fixedAtypBase fp / 2 * ((2 : ℝ) ^ k) ^ 2) ^ L) *
            (1 / 2 : ℝ) ^ (fixedSectorBound β' k + 1) := by ring
      _ = 3 * ((2 : ℝ) ^ k) ^ 6 * (fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2) ^ L *
            (1 / 2 : ℝ) ^ (fixedSectorBound β' k + 1) := by rw [hmul]

/-- At depth `L = fixedDepth k` with `C β' ≤ 1/2`, the typical open remainder is at most
`β'⁻¹ n⁻¹⁰` (fixed-error estimates). -/
theorem typical_remainder_le (fp : FixedParams) {β' : ℝ} (hβ0 : 0 < β')
    (hCβ : fixedSeqConst fp * β' ≤ 1 / 2) (k : ℕ) :
    ((2 : ℝ) ^ k) ^ 6 * fixedSeqConst fp ^ (fixedDepth k / 2) * β' ^ (fixedDepth k / 2 - 1) ≤
      β'⁻¹ / ((2 : ℝ) ^ k) ^ 10 := by
  have hl : fixedDepth k / 2 = (16 * k + 1) + 1 := by rw [fixedDepth_div_two]
  have hfac : fixedSeqConst fp ^ (fixedDepth k / 2) * β' ^ (fixedDepth k / 2 - 1) =
      β'⁻¹ * (fixedSeqConst fp * β') ^ (fixedDepth k / 2) := by
    rw [hl, Nat.add_sub_cancel, mul_pow, pow_succ β' (16 * k + 1)]
    linear_combination -(fixedSeqConst fp ^ (16 * k + 1 + 1) * β' ^ (16 * k + 1)) *
      (inv_mul_cancel₀ hβ0.ne')
  have hpow1 : (fixedSeqConst fp * β') ^ (fixedDepth k / 2) ≤ (1 / 2 : ℝ) ^ (fixedDepth k / 2) :=
    pow_le_pow_left₀ (by have := fixedSeqConst_pos fp; positivity) hCβ _
  have hpow2 : (1 / 2 : ℝ) ^ (fixedDepth k / 2) ≤ (1 / 2 : ℝ) ^ (16 * k) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (sixteen_mul_le_fixedDepth_div_two k)
  have hpow3 : (1 / 2 : ℝ) ^ (16 * k) = (((2 : ℝ) ^ k) ^ 16)⁻¹ := by
    rw [one_div, inv_pow, ← pow_mul, mul_comm 16 k, pow_mul]
  rw [mul_assoc, hfac]
  calc ((2 : ℝ) ^ k) ^ 6 * (β'⁻¹ * (fixedSeqConst fp * β') ^ (fixedDepth k / 2))
      ≤ ((2 : ℝ) ^ k) ^ 6 * (β'⁻¹ * (((2 : ℝ) ^ k) ^ 16)⁻¹) := by
        gcongr
        exact hpow1.trans (hpow2.trans hpow3.le)
    _ = β'⁻¹ / ((2 : ℝ) ^ k) ^ 10 := by
        have hn : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [hn]

/-- **Combined `[X2]` bound at depth `fixedDepth k`** for any `β' ∈ (0, 1/2]` with `C β' ≤ 1/2`. -/
theorem fixed_long_and_remainder_le_of_beta (hPB : PortBound) (hPB2 : PortBoundTwoSided)
    (fp : FixedParams) {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) {q : ℕ} (hP : P.CountLE q q)
    {β' : ℝ} (hβ0 : 0 < β') (hβ1 : β' ≤ 1 / 2) (hCβ : fixedSeqConst fp * β' ≤ 1 / 2)
    (hq : (q : ℝ) ≤ fixedTailC β' * ((2 : ℝ) ^ k) ^ 2)
    (hLr : fixedDepth k + 1 ≤ fp.hiddenRows k)
    (hLβ : (fixedDepth k : ℝ) ≤ β' * (2 : ℝ) ^ k) :
    |(∑ w ∈ (closedWords (fixedDepth k)).filter (fun w => 4 ≤ w.length),
          (fixedSeqTerm fp P S w).re) +
        (fixedSeqRemainder fp P S (fixedDepth k)).re| ≤
      fixedSeqConst fp ^ 2 * β' / (1 - fixedSeqConst fp * β') +
        β'⁻¹ / ((2 : ℝ) ^ k) ^ 10 +
        fixedAtypTail fp β' k (fixedDepth k) := by
  have h1 := norm_sum_fixedLongClosed_le hPB hPB2 fp P S hP hβ0 hβ1
    (by linarith) hq (Nat.le_of_succ_le hLr) hLβ
  have h2 := norm_fixedSeqRemainder_le hPB hPB2 fp P S hP hβ0 hβ1 hq
    (fixedDepth_even k) (two_le_fixedDepth k) hLr hLβ
  have h3 := typical_remainder_le fp hβ0 hCβ k
  have hre : |(∑ w ∈ (closedWords (fixedDepth k)).filter (fun w => 4 ≤ w.length),
          (fixedSeqTerm fp P S w).re) +
        (fixedSeqRemainder fp P S (fixedDepth k)).re| ≤
      ‖∑ w ∈ (closedWords (fixedDepth k)).filter (fun w => 4 ≤ w.length),
          fixedSeqTerm fp P S w‖ +
        ‖fixedSeqRemainder fp P S (fixedDepth k)‖ := by
    rw [← Complex.re_sum, ← Complex.add_re]
    exact (Complex.abs_re_le_norm _).trans (norm_add_le _ _)
  refine hre.trans ?_
  unfold fixedAtypTail
  linarith

end LongTerms

/-! ### Asymptotic threshold and bare-overlap interface for `LAppFixedWeights` -/

section Threshold

/-- Size conditions on `k` (`n = 2^k`) ensuring `[X1]` holds, the depth-`fixedDepth k` expansion
fits inside `fp.hiddenRows k`, `(a + L) / n ≤ 2 β'`, and both the typical open remainder and the
atypical tail are at most `fp.Δ / 16`. -/
def FixedMiddleReady (fp : FixedParams) (β' : ℝ) (k : ℕ) : Prop :=
  fp.nScore ≤ 2 ^ k ∧
  fixedDepth k + 1 ≤ fp.hiddenRows k ∧
  (fixedDepth k : ℝ) ≤ β' * (2 : ℝ) ^ k ∧
  β'⁻¹ / ((2 : ℝ) ^ k) ^ 10 ≤ fp.Δ / 16 ∧
  fixedAtypTail fp β' k (fixedDepth k) ≤ fp.Δ / 16

/-- For any fixed-error parameters `fp` and `β' > 0`, `FixedMiddleReady fp β' k` holds for all
sufficiently large `n = 2^k`. -/
theorem exists_fixedMiddle_threshold (fp : FixedParams) {β' : ℝ} (hβ : 0 < β') :
    ∃ n₀ : ℕ, fp.nScore ≤ n₀ ∧ ∀ k : ℕ, n₀ ≤ 2 ^ k → FixedMiddleReady fp β' k := by
  set C0 : ℕ := ⌈12 / fp.ρ + 3⌉₊
  set C1 : ℕ := ⌈fixedAtypBase fp⌉₊
  set C2 : ℕ := ⌈16 / fp.Δ⌉₊
  set A : ℕ := C2 + C0 + 6 + (C1 + 2) * 36
  set M : ℕ := ⌈max (32 / min fp.ρ β') (max (16 / (β' * fp.Δ)) ((A : ℝ) / β'))⌉₊
  set K : ℕ := 32 * M
  refine ⟨max fp.nScore (2 ^ K), le_max_left _ _, ?_⟩
  intro k hk
  have hnScore : fp.nScore ≤ 2 ^ k := (le_max_left _ _).trans hk
  have hK : K ≤ k := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
    ((le_max_right _ _).trans hk)
  have hM_le : (M : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := by
    exact_mod_cast LAppFixedMiddleAux.mul_sq_le_two_pow M k hK
  have hM1 : 32 / min fp.ρ β' ≤ (M : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hM2 : 16 / (β' * fp.Δ) ≤ (M : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (Nat.le_ceil _)
  have hM3 : (A : ℝ) / β' ≤ (M : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_ceil _)
  have hmin_pos : 0 < min fp.ρ β' := lt_min fp.ρ_pos hβ
  have hlin : (fixedDepth k + 1 : ℝ) ≤ min fp.ρ β' * (2 : ℝ) ^ k := by
    have hd : (fixedDepth k + 1 : ℝ) ≤ 32 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      unfold fixedDepth; push_cast; nlinarith
    have h32 : (32 : ℝ) ≤ min fp.ρ β' * (M : ℝ) := by
      have := (div_le_iff₀ hmin_pos).mp hM1; linarith
    calc (fixedDepth k + 1 : ℝ)
        ≤ 32 * ((k + 1 : ℕ) : ℝ) ^ 2 := hd
      _ ≤ (min fp.ρ β' * (M : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ 2 := by gcongr
      _ = min fp.ρ β' * ((M : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ min fp.ρ β' * (2 : ℝ) ^ k := by gcongr
  have hcond2 : fixedDepth k + 1 ≤ fp.hiddenRows k := by
    have h1 : ((fixedDepth k + 1 : ℕ) : ℝ) ≤ fp.ρ * (2 : ℝ) ^ k := by
      have hmin : min fp.ρ β' ≤ fp.ρ := min_le_left _ _
      push_cast; nlinarith
    exact Nat.cast_le.mp (h1.trans (fp.rho_mul_le_hiddenRows k))
  have hcond3 : (fixedDepth k : ℝ) ≤ β' * (2 : ℝ) ^ k := by
    have hmin : min fp.ρ β' ≤ β' := min_le_right _ _
    nlinarith
  have hcond4 : β'⁻¹ / ((2 : ℝ) ^ k) ^ 10 ≤ fp.Δ / 16 := by
    have hΔ := fp.Δ_pos
    have h16 : 16 / (β' * fp.Δ) ≤ (2 : ℝ) ^ k := by
      calc 16 / (β' * fp.Δ) ≤ (M : ℝ) := hM2
        _ ≤ (M : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
              exact_mod_cast Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
            nlinarith [Nat.cast_nonneg (α := ℝ) M]
        _ ≤ (2 : ℝ) ^ k := hM_le
    have hpow : (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ 10 :=
      le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num)
    have hmul : 16 ≤ β' * fp.Δ * ((2 : ℝ) ^ k) ^ 10 := by
      have := (div_le_iff₀ (mul_pos hβ hΔ)).mp (h16.trans hpow); linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)]
    calc β'⁻¹ * 16 ≤ β'⁻¹ * (β' * fp.Δ * ((2 : ℝ) ^ k) ^ 10) := by gcongr
      _ = fp.Δ * ((2 : ℝ) ^ k) ^ 10 := by field_simp [hβ.ne']
  have hcond5 : fixedAtypTail fp β' k (fixedDepth k) ≤ fp.Δ / 16 := by
    set E : ℕ := C2 + C0 + 6 * k + (C1 + 2 * k) * fixedDepth k
    have hE_le_A : E ≤ A * (k + 1) ^ 2 := by
      have ha1 : C1 + 2 * k ≤ (C1 + 2) * (k + 1) := by nlinarith
      have ha2 : fixedDepth k ≤ 36 * (k + 1) := by unfold fixedDepth; omega
      have ha3 : (C1 + 2 * k) * fixedDepth k ≤ (C1 + 2) * 36 * (k + 1) ^ 2 := by
        calc (C1 + 2 * k) * fixedDepth k
            ≤ ((C1 + 2) * (k + 1)) * (36 * (k + 1)) := Nat.mul_le_mul ha1 ha2
          _ = (C1 + 2) * 36 * (k + 1) ^ 2 := by ring
      have ha4 : C2 + C0 + 6 * k ≤ (C2 + C0 + 6) * (k + 1) ^ 2 := by
        have h1 : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
        have h2 : k ≤ (k + 1) ^ 2 := by nlinarith
        calc C2 + C0 + 6 * k
            ≤ (C2 + C0) * (k + 1) ^ 2 + 6 * (k + 1) ^ 2 :=
              Nat.add_le_add (Nat.le_mul_of_pos_right _ h1) (Nat.mul_le_mul_left 6 h2)
          _ = (C2 + C0 + 6) * (k + 1) ^ 2 := by ring
      dsimp only [E, A]
      linarith
    have hE_le_sec : E ≤ fixedSectorBound β' k + 1 := by
      have h1 : (E : ℝ) ≤ (A : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hE_le_A
      have h2 : (A : ℝ) ≤ β' * (M : ℝ) := by
        have := (div_le_iff₀ hβ).mp hM3; linarith
      have h3 : (E : ℝ) < ((fixedSectorBound β' k + 1 : ℕ) : ℝ) := by
        calc (E : ℝ) ≤ (A : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 := h1
          _ ≤ (β' * (M : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ 2 := by gcongr
          _ = β' * ((M : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
          _ ≤ β' * (2 : ℝ) ^ k := by gcongr
          _ < ((fixedSectorBound β' k + 1 : ℕ) : ℝ) := lt_fixedSectorBound_add_one β' k
      exact_mod_cast h3.le
    have hC0 : 12 / fp.ρ + 3 ≤ (2 : ℝ) ^ C0 :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_two_pow_self (n := C0)).le)
    have hC1 : fixedAtypBase fp ≤ (2 : ℝ) ^ C1 :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_two_pow_self (n := C1)).le)
    have hC2 : 16 / fp.Δ ≤ (2 : ℝ) ^ C2 :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_two_pow_self (n := C2)).le)
    have hfac1 : 12 / fp.ρ + 3 * ((2 : ℝ) ^ k) ^ 6 ≤ (2 : ℝ) ^ (C0 + 6 * k) := by
      have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 6 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      have hρ : 0 ≤ 12 / fp.ρ := div_nonneg (by norm_num) fp.ρ_pos.le
      calc 12 / fp.ρ + 3 * ((2 : ℝ) ^ k) ^ 6
          ≤ (12 / fp.ρ + 3) * ((2 : ℝ) ^ k) ^ 6 := by nlinarith
        _ ≤ (2 : ℝ) ^ C0 * ((2 : ℝ) ^ k) ^ 6 := by gcongr
        _ = (2 : ℝ) ^ (C0 + 6 * k) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hfac2 : (fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2) ^ fixedDepth k ≤
        (2 : ℝ) ^ ((C1 + 2 * k) * fixedDepth k) := by
      have hb : fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2 ≤ (2 : ℝ) ^ (C1 + 2 * k) := by
        calc fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2
            ≤ (2 : ℝ) ^ C1 * ((2 : ℝ) ^ k) ^ 2 := by gcongr
          _ = (2 : ℝ) ^ (C1 + 2 * k) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      calc (fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2) ^ fixedDepth k
          ≤ ((2 : ℝ) ^ (C1 + 2 * k)) ^ fixedDepth k :=
            pow_le_pow_left₀ (by have := two_le_fixedAtypBase fp; positivity) hb _
        _ = (2 : ℝ) ^ ((C1 + 2 * k) * fixedDepth k) := by rw [← pow_mul]
    have hprod : (2 : ℝ) ^ C2 *
        ((12 / fp.ρ + 3 * ((2 : ℝ) ^ k) ^ 6) *
          (fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2) ^ fixedDepth k) ≤
        (2 : ℝ) ^ (fixedSectorBound β' k + 1) := by
      calc (2 : ℝ) ^ C2 *
              ((12 / fp.ρ + 3 * ((2 : ℝ) ^ k) ^ 6) *
                (fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2) ^ fixedDepth k)
          ≤ (2 : ℝ) ^ C2 * ((2 : ℝ) ^ (C0 + 6 * k) * (2 : ℝ) ^ ((C1 + 2 * k) * fixedDepth k)) := by
            have := two_le_fixedAtypBase fp; have := fp.ρ_pos; gcongr
        _ = (2 : ℝ) ^ E := by rw [← pow_add, ← pow_add]; congr 1; dsimp only [E]; ring
        _ ≤ (2 : ℝ) ^ (fixedSectorBound β' k + 1) :=
            pow_le_pow_right₀ (by norm_num) hE_le_sec
    have htail : fixedAtypTail fp β' k (fixedDepth k) ≤ ((2 : ℝ) ^ C2)⁻¹ := by
      unfold fixedAtypTail
      rw [one_div, inv_pow]
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ C2 := by positivity
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (fixedSectorBound β' k + 1) := by positivity
      rw [← div_eq_mul_inv, div_le_iff₀ hpos2]
      calc (12 / fp.ρ + 3 * ((2 : ℝ) ^ k) ^ 6) *
              (fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2) ^ fixedDepth k
          = ((2 : ℝ) ^ C2)⁻¹ * ((2 : ℝ) ^ C2 *
              ((12 / fp.ρ + 3 * ((2 : ℝ) ^ k) ^ 6) *
                (fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2) ^ fixedDepth k)) := by
            field_simp [hpos1.ne']
        _ ≤ ((2 : ℝ) ^ C2)⁻¹ * (2 : ℝ) ^ (fixedSectorBound β' k + 1) := by gcongr
    have hinv : ((2 : ℝ) ^ C2)⁻¹ ≤ fp.Δ / 16 := by
      have hΔ := fp.Δ_pos
      calc ((2 : ℝ) ^ C2)⁻¹ ≤ (16 / fp.Δ)⁻¹ := inv_anti₀ (by positivity) hC2
        _ = fp.Δ / 16 := inv_div _ _
    exact htail.trans hinv
  exact ⟨hnScore, hcond2, hcond3, hcond4, hcond5⟩

/-- Ready-size form of the `[X2]` long-sequence + remainder bound (`≤ fp.Δ / 4`). -/
theorem fixed_long_and_remainder_le_of_ready (hPB : PortBound) (hPB2 : PortBoundTwoSided)
    (fp : FixedParams) {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (hready : FixedMiddleReady fp (fixedBeta fp) k)
    {q : ℕ} (hP : P.CountLE q q) (hq : (q : ℝ) ≤ fixedMiddleC fp * (4 : ℝ) ^ k) :
    |(∑ w ∈ (closedWords (fixedDepth k)).filter (fun w => 4 ≤ w.length),
          (fixedSeqTerm fp P S w).re) +
        (fixedSeqRemainder fp P S (fixedDepth k)).re| ≤ fp.Δ / 4 := by
  have hq' : (q : ℝ) ≤ fixedTailC (fixedBeta fp) * ((2 : ℝ) ^ k) ^ 2 := by
    simpa only [fixedMiddleC, two_pow_sq_eq_four_pow] using hq
  have h := fixed_long_and_remainder_le_of_beta hPB hPB2 fp P S hP
    (fixedBeta_pos fp) (fixedBeta_le_half fp) (fixedSeqConst_mul_fixedBeta_le_half fp) hq'
    hready.2.1 hready.2.2.1
  have hg := fixedBeta_geom_le fp
  linarith [hready.2.2.2.1, hready.2.2.2.2]

/-- Ready-size form of the shortest-sequence lower bound (`≥ fp.Δ / 2` from `score ≥ 3Δ / 4`). -/
theorem fixed_shortest_ge_of_ready (hPB : PortBound) (hPB2 : PortBoundTwoSided) (fp : FixedParams)
    {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (hready : FixedMiddleReady fp (fixedBeta fp) k)
    {q : ℕ} (hP : P.CountLE q q) (hq : (q : ℝ) ≤ fixedMiddleC fp * (4 : ℝ) ^ k)
    (hscore : 3 / 4 * fp.Δ ≤ fixedScore fp P S) :
    fp.Δ / 2 ≤ (fixedSeqTerm fp P S [.fwdA, .revB]).re := by
  have hL : (fixedDepth k + 1) / 2 ≤ fp.hiddenRows k :=
    le_trans (Nat.div_le_self _ 2) hready.2.1
  have hexp := fixedScore_expansion_split fp P S (three_le_fixedDepth k) hL
  have htail := fixed_long_and_remainder_le_of_ready hPB hPB2 fp P S hready hP hq
  have hle := (abs_le.mp htail).2
  linarith

/-- Ready-size form of the bare-overlap lower bound (`≥ Δ ρ³ / (2 h₀²)`,
fixed-error estimates). -/
theorem fixed_bare_overlap_ge_of_ready (hPB : PortBound) (hPB2 : PortBoundTwoSided)
    (fp : FixedParams) {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (hready : FixedMiddleReady fp (fixedBeta fp) k)
    {q : ℕ} (hP : P.CountLE q q) (hq : (q : ℝ) ≤ fixedMiddleC fp * (4 : ℝ) ^ k)
    (hscore : 3 / 4 * fp.Δ ≤ fixedScore fp P S) :
    fp.Δ * fp.ρ ^ 3 / (2 * fp.h0 ^ 2) ≤ fixedOverlap fp P S := by
  have hshort := fixed_shortest_ge_of_ready hPB hPB2 fp P S hready hP hq hscore
  rw [re_fixedSeqTerm_shortest] at hshort
  exact bare_overlap_ge_of_shortest fp k hshort

/-- **`[X2]` main fixed-error long-sequence bound**: for every `fp`, there is `n₀ ≥ fp.nScore`
such that for `n₀ ≤ 2^k`, `P.CountLE q q` and `q ≤ fixedMiddleC fp · 4^k`, all longer closed
sequences and the open remainder at depth `fixedDepth k` contribute at most `fp.Δ / 4`. -/
theorem fixed_long_and_remainder_le (hPB : PortBound) (hPB2 : PortBoundTwoSided)
    (fp : FixedParams) :
    ∃ n₀ : ℕ, fp.nScore ≤ n₀ ∧
      ∀ {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D),
        n₀ ≤ 2 ^ k →
        ∀ {q : ℕ}, P.CountLE q q → (q : ℝ) ≤ fixedMiddleC fp * (4 : ℝ) ^ k →
          |(∑ w ∈ (closedWords (fixedDepth k)).filter (fun w => 4 ≤ w.length),
                (fixedSeqTerm fp P S w).re) +
              (fixedSeqRemainder fp P S (fixedDepth k)).re| ≤ fp.Δ / 4 := by
  obtain ⟨n₀, hn₀, hready⟩ := exists_fixedMiddle_threshold fp (fixedBeta_pos fp)
  refine ⟨n₀, hn₀, ?_⟩
  intro k D P S hk q hP hq
  exact fixed_long_and_remainder_le_of_ready hPB hPB2 fp P S (hready k hk) hP hq

/-- **Bare overlap lower bound from the score** (`≥ Δ ρ³ / (2 h₀²)`). -/
theorem fixed_bare_overlap_ge_of_score (hPB : PortBound) (hPB2 : PortBoundTwoSided)
    (fp : FixedParams) :
    ∃ n₀ : ℕ, fp.nScore ≤ n₀ ∧
      ∀ {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D),
        n₀ ≤ 2 ^ k →
        ∀ {q : ℕ}, P.CountLE q q → (q : ℝ) ≤ fixedMiddleC fp * (4 : ℝ) ^ k →
          3 / 4 * fp.Δ ≤ fixedScore fp P S →
          fp.Δ * fp.ρ ^ 3 / (2 * fp.h0 ^ 2) ≤ fixedOverlap fp P S := by
  obtain ⟨n₀, hn₀, hready⟩ := exists_fixedMiddle_threshold fp (fixedBeta_pos fp)
  refine ⟨n₀, hn₀, ?_⟩
  intro k D P S hk q hP hq hscore
  exact fixed_bare_overlap_ge_of_ready hPB hPB2 fp P S (hready k hk) hP hq hscore

/-- **Bare overlap lower bound (family-member error hypothesis, R21)** — directly feeds `[X2b]`
in `LAppFixedWeights`. -/
theorem fixed_bare_overlap_ge_of_error (hPB : PortBound) (hPB2 : PortBoundTwoSided)
    (fp : FixedParams) :
    ∃ n₀ : ℕ, fp.nScore ≤ n₀ ∧
      ∀ {k D : ℕ} [NeZero D] (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
        (S : TC.Sectors k D),
        n₀ ≤ 2 ^ k →
        ∀ {q : ℕ} {ε : ℝ}, P.CountLE q q → (q : ℝ) ≤ fixedMiddleC fp * (4 : ℝ) ^ k →
          ε ≤ 1 / 2 - fp.μ →
          (∀ t : FixedHidden fp k,
            P.error (TC.krausOf (fixedBoxA fp S t).iso) (TC.krausOf (fixedBoxB fp S t).iso)
              (TC.krausOf_complete (fixedBoxA_iso fp S t))
              (TC.krausOf_complete (fixedBoxB_iso fp S t)) ≤ ε) →
          fp.Δ * fp.ρ ^ 3 / (2 * fp.h0 ^ 2) ≤ fixedOverlap fp P S := by
  obtain ⟨n₀, hn₀, hready⟩ := exists_fixedMiddle_threshold fp (fixedBeta_pos fp)
  refine ⟨n₀, hn₀, ?_⟩
  intro k D _ P S hk q ε hP hq hεm hε
  have hr := hready k hk
  exact fixed_bare_overlap_ge_of_ready hPB hPB2 fp P S hr hP hq
    (fixed_score_ge_of_error fp S hr.1 hεm hε)

/-- **Bare overlap lower bound from `P.ErrLE ε`** (consumer interface for `LAppFixedWeights`
`[X2b]`): for `n₀ ≤ 2^k`, `P.CountLE q q`, `q ≤ fixedMiddleC fp · 4^k` and `P.ErrLE ε` with
`ε ≤ 1/2 - fp.μ`, the bare shortest-sequence overlap is at least `Δ ρ³ / (2 h₀²)`. -/
theorem fixed_bare_overlap_ge (hPB : PortBound) (hPB2 : PortBoundTwoSided)
    (fp : FixedParams) :
    ∃ n₀ : ℕ, fp.nScore ≤ n₀ ∧
      ∀ {k D : ℕ} [NeZero D] (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
        (S : TC.Sectors k D),
        n₀ ≤ 2 ^ k →
        ∀ {q : ℕ} {ε : ℝ}, P.CountLE q q → (q : ℝ) ≤ fixedMiddleC fp * (4 : ℝ) ^ k →
          P.ErrLE ε → ε ≤ 1 / 2 - fp.μ →
          fp.Δ * fp.ρ ^ 3 / (2 * fp.h0 ^ 2) ≤ fixedOverlap fp P S := by
  obtain ⟨n₀, hn₀, h⟩ := fixed_bare_overlap_ge_of_error hPB hPB2 fp
  refine ⟨n₀, hn₀, ?_⟩
  intro k D _ P S hk q ε hP hq hErr hεm
  exact h P S hk hP hq hεm fun _ => hErr _ _ _ _

end Threshold

end
end Indefinite.LApp
