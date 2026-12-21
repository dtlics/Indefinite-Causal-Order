import Indefinite.LAppLongTermsA

/-!
# Low-range longer sequences and open remainder (`LAppLongTerms`)

Tier C module `LAppLongTerms` (row `LAppLongTerms` of Tier C outline Part 5.7, Lemma 9
chain).  The first, self-contained part `LAppLongTermsA` (constants `Cs`, `csExp`, `kLong`,
`nLong`, `longDepth`, `effMB`, `seqStepScale`, `closedAtypicalTail`, `openAtypicalTail`, scalar
prefactor bounds, `boxStepBound_lowParams_le`, mask/exceptional-mass bridges and exponential-tail
numerics) is imported and re-exported; consumers (`LAppOrderedMass`) import this file only.

**Paper.**  Appendix C (`sections/locations.tex`), subsection "Bounding the longer sequences"
(`app:sequences`, lines 245–255), and Appendix F (`sections/unequal.tex`, "When the longer list
can be shortened", lines 66–79):
* Stop the iterated Haar-IBP expansion (`LAppSequences.score_expansion`) at depth
  `L = 2 ⌈16 log₂ n⌉ = 32 k` (`n = 2^k`), with `r_h = n = 2^k` hidden rows (`κ = TC.Dat k`).
* Each closed sequence `w` has norm at most
  `4 ((C_s / 2) κ_step)^|w| √((π_β + ε)(π_c + ε)) + closedAtypicalTail k |w|`
  (hence `≤ (C_s κ_step)^|w| √((π_β + ε)(π_c + ε)) + closedAtypicalTail k |w|`, `seqTerm_le`),
  and the open remainder at depth `L = longDepth k` has norm at most
  `n^6 (C_s κ_step)^L √((π_β + ε)(π_c + ε)) + exp(-c_s n)` (`seqRemainder_le`).
* For `C_s γ ≤ 1/2`, `n ≥ nLong` and `ε ≤ min(π_β, π_c)`, the sum of all closed sequences of
  length `≥ 4` plus the open remainder is at most
  `4 C_s^4 γ^2 √(π_β π_c) η_β η_c + n^{-20}` (`long_sum_le`, `[L10]`), leaving the shortest
  sequence `[.fwdA, .revB]` to carry the score (`re_seqTerm_shortest_ge_full`).

**Plan.**  Tier C outline Part 5.7 (row `LAppLongTerms`: imports `LAppChangeOps`;
consumer `LAppOrderedMass`), Part 3.2 (split rule), R5 (two-list from the start);
lower-bound appendix outline §1.B `[L10]`, §2.B `[L10]`, and §5.3 entry `LAppLongTerms`
(`seqTerm_le`, `seqRemainder_le`, `long_sum_le`).

## Contents

* `seqTerm_le_tight` and **`seqTerm_le`** (closed sequence norm bound, `[L10]`(7));
* `openTerm_le`, `seqRemainder_le_raw` and **`seqRemainder_le`** (open remainder, `[L10]`(8));
* `closed_long_sum_le`, **`long_sum_le`**, `long_sum_le_ite`, `long_sum_le_full`, and
  `re_seqTerm_shortest_ge_full` (combined `[L10]` bound and shortest-sequence bridge for
  `LAppOrderedMass`).

## Conventions

* Because `LAppLongTerms` imports only `LAppChangeOps` (through `LAppLongTermsA`) and not
  `LCScore`, the path-0 mass bounds `∑ ω, ‖(basePsiMask *ᵥ ψ ... false/true θ) ω‖^2 ≤ LP.pi + ε`
  are supplied as pointwise hypotheses `hψ_first`, `hψ_second`.  `LAppOrderedMass` discharges
  them from `LCScore.circuit1_path0_mass_le_of_error` and
  `LAppTestsLow.normSq_ψ_eq_ctrlPath0Proj` (via `long_sum_le_full` /
  `re_seqTerm_shortest_ge_full`).
* `Matrix.Norms.L2Operator` is not opened at top level (keeping the default product topology on
  matrices); proofs that invoke `LAppChangeOps` operator-norm bounds open it locally.

## Proof routes

* `seqTerm_le_tight`, `openTerm_le`: open `scoped Matrix.Norms.L2Operator`; combine
  `norm_closedTermIntegrand_le` / `norm_openTermIntegrand_le` at
  `G = rowSectorProj ... (regime1Bounds k LP.mA (effMB LP))`,
  `norm_wordOpDistinct_mul_auxRowSectorProj_le hPB`, `norm_transpose_rowFiltersOf_le`,
  `boxStepBound_lowParams_le`, `norm_wordOpDistinct_le` (with `LP.mA, LP.mB ≤ (2^k)^4` from
  `LP.β_le_b`, `LP.b_le_N`), `normSq_basePsiMask_ψ_le_one`, `normSq_exceptional_lowParams_le`
  (noting `√(4 * (1/2)^(32 * 2^k + 1)) ≤ 2 * (1/2)^(16 * 2^k)`), `hψ_first` and `hψ_second`.
  Integrate out `θ_row` (`isProbabilityMeasure_rowWeightPi`) and `θ` (`LC.mu1`) via
  `MeasureTheory.norm_integral_le_of_norm_le_const`, then multiply by `seqScalarClosed_le` /
  `seqScalarOpen_le`.
* `seqRemainder_le_raw`: `norm_sum_le`, `openTerm_le`, `mem_validWords`, `card_validWords`
  (`2^(L/2) ≤ 2^L`), and `2^L * ((Cs / 2) * κ)^L = (Cs * κ)^L`.
* `closed_long_sum_le`: partition `(closedWords L).filter (4 ≤ ·.length)` by `w.length` into
  `closedWordsOfLen j` (`j ∈ (Finset.range L).filter (4 ≤ ·)`), apply `seqTerm_le_tight`, use
  `card_closedWordsOfLen` (`2^(j/2 - 1) * 4 ≤ 2^j` for even `j ≥ 2`, and `≤ 2^j` for the atypical
  part with `closedAtypicalTail_mono`), sum the geometric series `∑_{j=4}^{L-1} q^j ≤ 2 q^4` for
  `0 ≤ q ≤ 1/2`, and bound `∑_{j<L} 2^j ≤ 2^L`.
* `long_sum_le`: add `closed_long_sum_le` and `seqRemainder_le_raw` at `L = longDepth k`; bound
  `√((π_β + ε)(π_c + ε)) ≤ 2 √(π_β π_c) ≤ 2` using `hε`, `LP.pi_le_p`, `LP.p_le_one`, and apply
  `sqrt_pi_mul_seqStepScale_pow_four`, `typical_open_le_half_inv_pow20` and
  `atypical_total_le_half_inv_pow20`.

Private helpers go in the namespace `Indefinite.LApp.LAppLongTermsAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open MeasureTheory Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Main `[L10]` bounds: closed words, open remainder and combined sum -/

section MainBounds

variable {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

namespace LAppLongTermsAux

private theorem geom_sum_le_two {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) (n : ℕ) :
    ∑ i ∈ Finset.range n, q ^ i ≤ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hmul : ∑ i ∈ Finset.range m, q ^ (i + 1) = q * ∑ i ∈ Finset.range m, q ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_succ']
    rw [hmul, pow_zero]
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range m, q ^ i :=
      Finset.sum_nonneg fun i _ => pow_nonneg hq0 i
    nlinarith

private theorem sum_range_pow_ge_four_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) (L : ℕ) :
    ∑ j ∈ (Finset.range L).filter (fun j => 4 ≤ j), q ^ j ≤ 2 * q ^ 4 := by
  have hsub : (Finset.range L).filter (fun j => 4 ≤ j) ⊆
      (Finset.range L).image (fun i => 4 + i) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact Finset.mem_image.mpr ⟨j - 4, Finset.mem_range.mpr (by omega), by omega⟩
  calc ∑ j ∈ (Finset.range L).filter (fun j => 4 ≤ j), q ^ j
      ≤ ∑ j ∈ (Finset.range L).image (fun i => 4 + i), q ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hq0 _
    _ = ∑ i ∈ Finset.range L, q ^ (4 + i) :=
        Finset.sum_image fun _ _ _ _ h => by omega
    _ = q ^ 4 * ∑ i ∈ Finset.range L, q ^ i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => pow_add q 4 i
    _ ≤ q ^ 4 * 2 := mul_le_mul_of_nonneg_left (geom_sum_le_two hq0 hq1 L) (pow_nonneg hq0 4)
    _ = 2 * q ^ 4 := by ring

private theorem sum_range_two_pow_le (L : ℕ) :
    ∑ j ∈ Finset.range L, (2 : ℝ) ^ j ≤ (2 : ℝ) ^ L := by
  induction L with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

private theorem sqrt_exceptional_le (k : ℕ) :
    Real.sqrt (4 * (1 / 2 : ℝ) ^ (Cr * 2 ^ k + 1)) ≤ 2 * (1 / 2 : ℝ) ^ (16 * 2 ^ k) := by
  rw [Cr_eq, pow_succ]
  calc Real.sqrt (4 * ((1 / 2 : ℝ) ^ (32 * 2 ^ k) * (1 / 2)))
      ≤ Real.sqrt (4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k)) := by
        apply Real.sqrt_le_sqrt
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (32 * 2 ^ k) := by positivity
        linarith
    _ = Real.sqrt ((2 * (1 / 2 : ℝ) ^ (16 * 2 ^ k)) ^ 2) := by
        congr 1
        rw [mul_pow, ← pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
          show 16 * 2 ^ k * 2 = 32 * 2 ^ k by ring]
    _ = 2 * (1 / 2 : ℝ) ^ (16 * 2 ^ k) := Real.sqrt_sq (by positivity)

private theorem theta1_nonempty (k : ℕ) : Nonempty (LC.Theta1 k (TC.Dat k)) :=
  ⟨⟨(1, 1, 1), ((1, 1), (1, 1))⟩⟩

section OpNormHelpers

open scoped Matrix.Norms.L2Operator

private theorem wordOp_typ_mul_scalar_le {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (hPB : PortBound) {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (baseCfg : Fin P.L → SlotInsert k) (w : List Change) (hwlen : w.length ≤ 2 ^ k)
    (θ : LC.Theta1 k (TC.Dat k)) (θ_row : HiddenMat × TC.Dat k → ℝ) :
    ((4 * LP.η LP.β) ^ boxCount w false * (4 * LP.η LP.c) ^ boxCount w true) *
      ‖wordOpDistinct P k (TC.Dat k) baseCfg w (rowFiltersOf θ.1 θ_row) *
        auxRowSectorProj P k (TC.Dat k) (openSlots P baseCfg false) (openSlots P baseCfg true)
          (regime1Bounds k LP.mA (effMB LP))‖ ≤
      ((Cs / 2) * seqStepScale LP) ^ w.length := by
  have hprod : ∏ q : Fin w.length, ‖(rowFiltersOf θ.1 θ_row w[q].inMat)ᵀ‖ ≤ (2 : ℝ) ^ w.length :=
    calc ∏ q : Fin w.length, ‖(rowFiltersOf θ.1 θ_row w[q].inMat)ᵀ‖
        ≤ ∏ _q : Fin w.length, (2 : ℝ) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            (fun q _ => norm_transpose_rowFiltersOf_le θ.1 θ_row w[q].inMat)
      _ = (2 : ℝ) ^ w.length := by simp
  have hstepA := boxStepBound_lowParams_le LP hwlen false
  have hstepB := boxStepBound_lowParams_le LP hwlen true
  simp only [Bool.false_eq_true, ↓reduceIte] at hstepA hstepB
  have hW : ‖wordOpDistinct P k (TC.Dat k) baseCfg w (rowFiltersOf θ.1 θ_row) *
      auxRowSectorProj P k (TC.Dat k) (openSlots P baseCfg false) (openSlots P baseCfg true)
        (regime1Bounds k LP.mA (effMB LP))‖ ≤
      (192 * Real.sqrt LP.β) ^ boxCount w false * (192 * Real.sqrt LP.c) ^ boxCount w true := by
    calc ‖wordOpDistinct P k (TC.Dat k) baseCfg w (rowFiltersOf θ.1 θ_row) *
            auxRowSectorProj P k (TC.Dat k) (openSlots P baseCfg false) (openSlots P baseCfg true)
              (regime1Bounds k LP.mA (effMB LP))‖
        ≤ (2 : ℝ) ^ w.length * (∏ q : Fin w.length, ‖(rowFiltersOf θ.1 θ_row w[q].inMat)ᵀ‖) *
            (boxStepBound k ((regime1Bounds k LP.mA (effMB LP)).addConst w.length) false) ^
              boxCount w false *
            (boxStepBound k ((regime1Bounds k LP.mA (effMB LP)).addConst w.length) true) ^
              boxCount w true :=
          norm_wordOpDistinct_mul_auxRowSectorProj_le P hPB baseCfg w (rowFiltersOf θ.1 θ_row) _
      _ ≤ (2 : ℝ) ^ w.length * (2 : ℝ) ^ w.length *
            (48 * Real.sqrt LP.β) ^ boxCount w false *
            (48 * Real.sqrt LP.c) ^ boxCount w true := by
          have hnnA := boxStepBound_nonneg k
            ((regime1Bounds k LP.mA (effMB LP)).addConst w.length) false
          have hnnB := boxStepBound_nonneg k
            ((regime1Bounds k LP.mA (effMB LP)).addConst w.length) true
          gcongr
      _ = (4 : ℝ) ^ (boxCount w false + boxCount w true) *
            (48 * Real.sqrt LP.β) ^ boxCount w false *
            (48 * Real.sqrt LP.c) ^ boxCount w true := by
          rw [boxCount_sum, ← mul_pow]; norm_num
      _ = ((4 : ℝ) ^ boxCount w false * (48 * Real.sqrt LP.β) ^ boxCount w false) *
            ((4 : ℝ) ^ boxCount w true * (48 * Real.sqrt LP.c) ^ boxCount w true) := by
          rw [pow_add]; ring
      _ = (192 * Real.sqrt LP.β) ^ boxCount w false *
            (192 * Real.sqrt LP.c) ^ boxCount w true := by
          rw [← mul_pow, ← mul_pow,
            show (4 : ℝ) * (48 * Real.sqrt LP.β) = 192 * Real.sqrt LP.β by ring,
            show (4 : ℝ) * (48 * Real.sqrt LP.c) = 192 * Real.sqrt LP.c by ring]
  have hηA0 : 0 ≤ LP.η LP.β := (LP.η_pos LP.β_pos).le
  have hηB0 : 0 ≤ LP.η LP.c := (LP.η_pos LP.c_pos).le
  calc ((4 * LP.η LP.β) ^ boxCount w false * (4 * LP.η LP.c) ^ boxCount w true) *
          ‖wordOpDistinct P k (TC.Dat k) baseCfg w (rowFiltersOf θ.1 θ_row) *
            auxRowSectorProj P k (TC.Dat k) (openSlots P baseCfg false) (openSlots P baseCfg true)
              (regime1Bounds k LP.mA (effMB LP))‖
      ≤ ((4 * LP.η LP.β) ^ boxCount w false * (4 * LP.η LP.c) ^ boxCount w true) *
          ((192 * Real.sqrt LP.β) ^ boxCount w false *
            (192 * Real.sqrt LP.c) ^ boxCount w true) := by
        gcongr
    _ = ((4 * LP.η LP.β) ^ boxCount w false * (192 * Real.sqrt LP.β) ^ boxCount w false) *
          ((4 * LP.η LP.c) ^ boxCount w true * (192 * Real.sqrt LP.c) ^ boxCount w true) := by
        ring
    _ = ((4 * LP.η LP.β) * (192 * Real.sqrt LP.β)) ^ boxCount w false *
          ((4 * LP.η LP.c) * (192 * Real.sqrt LP.c)) ^ boxCount w true := by
        rw [← mul_pow, ← mul_pow]
    _ = ((Cs / 2) * seqStepScale LP) ^ boxCount w false *
          ((Cs / 2) * seqStepScale LP) ^ boxCount w true := by
        congr 2
        · rw [Cs_eq, seqStepScale_eq_ηA_mul_sqrt]; ring
        · rw [Cs_eq, seqStepScale_eq_ηB_mul_sqrt]; ring
    _ = ((Cs / 2) * seqStepScale LP) ^ w.length := by
        rw [← pow_add, boxCount_sum]

private theorem wordOp_crude_mul_scalar_le {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {cs : TC.LowConsts} (LP : TC.LowParams cs k) (hCount : P.CountLE LP.mA LP.mB)
    (hγ : cs.γ ≤ 1 / 2) (baseCfg : Fin P.L → SlotInsert k) (w : List Change)
    (θ : LC.Theta1 k (TC.Dat k)) (θ_row : HiddenMat × TC.Dat k → ℝ) :
    ((4 * LP.η LP.β) ^ boxCount w false * (4 * LP.η LP.c) ^ boxCount w true) *
      ‖wordOpDistinct P k (TC.Dat k) baseCfg w (rowFiltersOf θ.1 θ_row)‖ ≤
      (4 * ((2 : ℝ) ^ k) ^ 4) ^ w.length := by
  have hηA0 : 0 ≤ LP.η LP.β := (LP.η_pos LP.β_pos).le
  have hηB0 : 0 ≤ LP.η LP.c := (LP.η_pos LP.c_pos).le
  have hηA1 : LP.η LP.β ≤ 1 / 2 := (η_le_γ LP LP.one_le_β).trans hγ
  have hηB1 : LP.η LP.c ≤ 1 / 2 := (η_le_γ LP LP.one_le_c).trans hγ
  have hsc : (4 * LP.η LP.β) ^ boxCount w false * (4 * LP.η LP.c) ^ boxCount w true ≤
      (2 : ℝ) ^ w.length := by
    calc (4 * LP.η LP.β) ^ boxCount w false * (4 * LP.η LP.c) ^ boxCount w true
        ≤ (2 : ℝ) ^ boxCount w false * (2 : ℝ) ^ boxCount w true := by
          gcongr <;> linarith
      _ = (2 : ℝ) ^ w.length := by rw [← pow_add, boxCount_sum]
  have hmB_le : (LP.mB : ℝ) ≤ ((2 : ℝ) ^ k) ^ 4 := by
    calc (LP.mB : ℝ) = LP.b * (4 : ℝ) ^ k := LP.hmB
      _ ≤ (4 : ℝ) ^ k * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_right LP.b_le_N (by positivity)
      _ = ((2 : ℝ) ^ k) ^ 4 := by rw [TC.TCParamsAux.four_pow_eq_sq]; ring
  have hmA_le : (LP.mA : ℝ) ≤ ((2 : ℝ) ^ k) ^ 4 := by
    calc (LP.mA : ℝ) = LP.β * (4 : ℝ) ^ k := LP.hmA
      _ ≤ LP.b * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_right LP.β_le_b (by positivity)
      _ ≤ (4 : ℝ) ^ k * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_right LP.b_le_N (by positivity)
      _ = ((2 : ℝ) ^ k) ^ 4 := by rw [TC.TCParamsAux.four_pow_eq_sq]; ring
  have hopenA : ((openSlots P baseCfg false).card : ℝ) ≤ ((2 : ℝ) ^ k) ^ 4 :=
    ((Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans
      (by simpa [card_slotSet] using hCount.countA_le))).trans hmA_le)
  have hopenB : ((openSlots P baseCfg true).card : ℝ) ≤ ((2 : ℝ) ^ k) ^ 4 :=
    ((Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans
      (by simpa [card_slotSet] using hCount.countB_le))).trans hmB_le)
  have hprod : ∏ q : Fin w.length, ‖(rowFiltersOf θ.1 θ_row w[q].inMat)ᵀ‖ ≤ (2 : ℝ) ^ w.length :=
    calc ∏ q : Fin w.length, ‖(rowFiltersOf θ.1 θ_row w[q].inMat)ᵀ‖
        ≤ ∏ _q : Fin w.length, (2 : ℝ) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            (fun q _ => norm_transpose_rowFiltersOf_le θ.1 θ_row w[q].inMat)
      _ = (2 : ℝ) ^ w.length := by simp
  have hW : ‖wordOpDistinct P k (TC.Dat k) baseCfg w (rowFiltersOf θ.1 θ_row)‖ ≤
      (2 * ((2 : ℝ) ^ k) ^ 4) ^ w.length := by
    calc ‖wordOpDistinct P k (TC.Dat k) baseCfg w (rowFiltersOf θ.1 θ_row)‖
        ≤ ((openSlots P baseCfg false).card : ℝ) ^ boxCount w false *
            ((openSlots P baseCfg true).card : ℝ) ^ boxCount w true *
            ∏ q : Fin w.length, ‖(rowFiltersOf θ.1 θ_row w[q].inMat)ᵀ‖ :=
          norm_wordOpDistinct_le P baseCfg w (rowFiltersOf θ.1 θ_row)
      _ ≤ (((2 : ℝ) ^ k) ^ 4) ^ boxCount w false *
            (((2 : ℝ) ^ k) ^ 4) ^ boxCount w true *
            (2 : ℝ) ^ w.length := by
          gcongr
      _ = (2 * ((2 : ℝ) ^ k) ^ 4) ^ w.length := by
          rw [← pow_add, boxCount_sum, mul_comm (2 : ℝ), mul_pow]
  calc ((4 * LP.η LP.β) ^ boxCount w false * (4 * LP.η LP.c) ^ boxCount w true) *
          ‖wordOpDistinct P k (TC.Dat k) baseCfg w (rowFiltersOf θ.1 θ_row)‖
      ≤ (2 : ℝ) ^ w.length * (2 * ((2 : ℝ) ^ k) ^ 4) ^ w.length := by
        gcongr
    _ = (4 * ((2 : ℝ) ^ k) ^ 4) ^ w.length := by
        rw [← mul_pow]; congr 1; ring

private theorem closedTermIntegrand_scaled_le {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (hPB : PortBound) {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB) (hγ : cs.γ ≤ 1 / 2)
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg) {ε : ℝ}
    {w : List Change} (hwlen : w.length ≤ 2 ^ k)
    (θ : LC.Theta1 k (TC.Dat k)) (θ_row : HiddenMat × TC.Dat k → ℝ)
    (hM1 : ∑ ω : PsiCfg P k (TC.Dat k),
      ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
        ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r false θ) ω‖ ^ 2 ≤
        LP.pi LP.c + ε)
    (hM2 : ∑ ω : PsiCfg P k (TC.Dat k),
      ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
        ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r true θ) ω‖ ^ 2 ≤
        LP.pi LP.β + ε) :
    ((2 / (2 : ℝ) ^ k) *
      ((4 * LP.η LP.β) ^ boxCount w false * (4 * LP.η LP.c) ^ boxCount w true)) *
      ‖closedTermIntegrand P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
        baseCfg w θ θ_row‖ ≤
      4 * ((Cs / 2) * seqStepScale LP) ^ w.length *
        Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) +
      closedAtypicalTail k w.length := by
  set sf := (4 * LP.η LP.β) ^ boxCount w false * (4 * LP.η LP.c) ^ boxCount w true
  have hsf_nn : 0 ≤ sf := by
    have := (LP.η_pos LP.β_pos).le; have := (LP.η_pos LP.c_pos).le; positivity
  set G := rowSectorProj P k (TC.Dat k) (openSlots P baseCfg false) (openSlots P baseCfg true)
    (regime1Bounds k LP.mA (effMB LP))
  have hc := norm_closedTermIntegrand_le P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c)
    LP.r baseCfg w θ θ_row G
  have hM2_nn : 0 ≤ LP.pi LP.β + ε :=
    (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hM2
  have hM1_one : ∑ ω : PsiCfg P k (TC.Dat k),
      ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
        ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r false θ) ω‖ ^ 2 ≤ 1 :=
    normSq_basePsiMask_ψ_le_one P S
      ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
      ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
      ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
      ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
      ⟨LP.r_pos.le, LP.r_le⟩ false θ hBase
  have hE2 := (Real.sqrt_le_sqrt
    (normSq_exceptional_lowParams_le P LP S hCount true θ hBase)).trans
    (sqrt_exceptional_le k)
  have htyp := wordOp_typ_mul_scalar_le P hPB LP baseCfg w hwlen θ θ_row
  have hcrude := wordOp_crude_mul_scalar_le P LP hCount hγ baseCfg w θ θ_row
  have hcancel : (2 / (2 : ℝ) ^ k) * ((2 : ℝ) ^ k * 2) = 4 := by
    have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp; ring
  have hsqrt_prod : Real.sqrt (LP.pi LP.c + ε) * Real.sqrt (LP.pi LP.β + ε) =
      Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) := by
    rw [mul_comm, Real.sqrt_mul hM2_nn]
  calc ((2 / (2 : ℝ) ^ k) * sf) *
          ‖closedTermIntegrand P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
            baseCfg w θ θ_row‖
      ≤ ((2 / (2 : ℝ) ^ k) * sf) *
          ((2 : ℝ) ^ k * 2 *
            (‖wordOpDistinct P k (TC.Dat k) baseCfg w (rowFiltersOf θ.1 θ_row) *
                ((1 : CMatrix (Aux k)) ⊗ₖ G)‖ *
              Real.sqrt (LP.pi LP.c + ε) * Real.sqrt (LP.pi LP.β + ε) +
            ‖wordOpDistinct P k (TC.Dat k) baseCfg w (rowFiltersOf θ.1 θ_row)‖ *
              Real.sqrt 1 * (2 * (1 / 2 : ℝ) ^ (16 * 2 ^ k)))) := by
        refine mul_le_mul_of_nonneg_left (hc.trans ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM1) (norm_nonneg _))
            (Real.sqrt_le_sqrt hM2) (Real.sqrt_nonneg _) (by positivity)
        · exact mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM1_one) (norm_nonneg _))
            hE2 (Real.sqrt_nonneg _) (by positivity)
    _ = 4 * ((sf * ‖wordOpDistinct P k (TC.Dat k) baseCfg w (rowFiltersOf θ.1 θ_row) *
                ((1 : CMatrix (Aux k)) ⊗ₖ G)‖) *
              Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε))) +
          8 * (sf * ‖wordOpDistinct P k (TC.Dat k) baseCfg w (rowFiltersOf θ.1 θ_row)‖) *
            (1 / 2 : ℝ) ^ (16 * 2 ^ k) := by
        rw [Real.sqrt_one, mul_one, mul_assoc _ (Real.sqrt _), hsqrt_prod]
        have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp
        ring
    _ ≤ 4 * (((Cs / 2) * seqStepScale LP) ^ w.length *
            Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε))) +
          8 * (4 * ((2 : ℝ) ^ k) ^ 4) ^ w.length * (1 / 2 : ℝ) ^ (16 * 2 ^ k) := by
        gcongr
    _ = 4 * ((Cs / 2) * seqStepScale LP) ^ w.length *
          Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) +
        closedAtypicalTail k w.length := by
        unfold closedAtypicalTail; ring

private theorem openTermIntegrand_scaled_le {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (hPB : PortBound) {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB) (hγ : cs.γ ≤ 1 / 2)
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg) {ε : ℝ}
    {w : List Change} (hwlen : w.length ≤ 2 ^ k)
    (θ : LC.Theta1 k (TC.Dat k)) (θ_row : HiddenMat × TC.Dat k → ℝ)
    (hM1 : ∑ ω : PsiCfg P k (TC.Dat k),
      ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
        ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r false θ) ω‖ ^ 2 ≤
        LP.pi LP.c + ε)
    (hM2 : ∑ ω : PsiCfg P k (TC.Dat k),
      ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
        ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r true θ) ω‖ ^ 2 ≤
        LP.pi LP.β + ε) :
    ((4 * LP.η LP.β) ^ boxCount w false * (4 * LP.η LP.c) ^ boxCount w true) *
      ‖openTermIntegrand P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
        baseCfg w θ θ_row‖ ≤
      ((2 : ℝ) ^ k) ^ 6 * ((Cs / 2) * seqStepScale LP) ^ w.length *
        Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) +
      openAtypicalTail k w.length := by
  set sf := (4 * LP.η LP.β) ^ boxCount w false * (4 * LP.η LP.c) ^ boxCount w true
  have hsf_nn : 0 ≤ sf := by
    have := (LP.η_pos LP.β_pos).le; have := (LP.η_pos LP.c_pos).le; positivity
  set G := rowSectorProj P k (TC.Dat k) (openSlots P baseCfg false) (openSlots P baseCfg true)
    (regime1Bounds k LP.mA (effMB LP))
  have hc := norm_openTermIntegrand_le P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c)
    LP.r baseCfg w θ θ_row G
  have hM2_nn : 0 ≤ LP.pi LP.β + ε :=
    (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hM2
  have hM1_one : ∑ ω : PsiCfg P k (TC.Dat k),
      ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
        ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r false θ) ω‖ ^ 2 ≤ 1 :=
    normSq_basePsiMask_ψ_le_one P S
      ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
      ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
      ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
      ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
      ⟨LP.r_pos.le, LP.r_le⟩ false θ hBase
  have hE2 := (Real.sqrt_le_sqrt
    (normSq_exceptional_lowParams_le P LP S hCount true θ hBase)).trans
    (sqrt_exceptional_le k)
  have htyp := wordOp_typ_mul_scalar_le P hPB LP baseCfg w hwlen θ θ_row
  have hcrude := wordOp_crude_mul_scalar_le P LP hCount hγ baseCfg w θ θ_row
  have hsqrt_prod : Real.sqrt (LP.pi LP.c + ε) * Real.sqrt (LP.pi LP.β + ε) =
      Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) := by
    rw [mul_comm, Real.sqrt_mul hM2_nn]
  calc sf * ‖openTermIntegrand P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
          baseCfg w θ θ_row‖
      ≤ sf * (((2 : ℝ) ^ k) ^ 6 *
          (‖wordOpDistinct P k (TC.Dat k) baseCfg w (rowFiltersOf θ.1 θ_row) *
              ((1 : CMatrix (Aux k)) ⊗ₖ G)‖ *
            Real.sqrt (LP.pi LP.c + ε) * Real.sqrt (LP.pi LP.β + ε) +
          ‖wordOpDistinct P k (TC.Dat k) baseCfg w (rowFiltersOf θ.1 θ_row)‖ *
            Real.sqrt 1 * (2 * (1 / 2 : ℝ) ^ (16 * 2 ^ k)))) := by
        refine mul_le_mul_of_nonneg_left (hc.trans ?_) hsf_nn
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM1) (norm_nonneg _))
            (Real.sqrt_le_sqrt hM2) (Real.sqrt_nonneg _) (by positivity)
        · exact mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM1_one) (norm_nonneg _))
            hE2 (Real.sqrt_nonneg _) (by positivity)
    _ = ((2 : ℝ) ^ k) ^ 6 *
          ((sf * ‖wordOpDistinct P k (TC.Dat k) baseCfg w (rowFiltersOf θ.1 θ_row) *
              ((1 : CMatrix (Aux k)) ⊗ₖ G)‖) *
            Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε))) +
        2 * ((2 : ℝ) ^ k) ^ 6 *
          (sf * ‖wordOpDistinct P k (TC.Dat k) baseCfg w (rowFiltersOf θ.1 θ_row)‖) *
          (1 / 2 : ℝ) ^ (16 * 2 ^ k) := by
        rw [Real.sqrt_one, mul_one, mul_assoc _ (Real.sqrt _), hsqrt_prod]; ring
    _ ≤ ((2 : ℝ) ^ k) ^ 6 *
          (((Cs / 2) * seqStepScale LP) ^ w.length *
            Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε))) +
        2 * ((2 : ℝ) ^ k) ^ 6 * (4 * ((2 : ℝ) ^ k) ^ 4) ^ w.length *
          (1 / 2 : ℝ) ^ (16 * 2 ^ k) := by
        gcongr
    _ = ((2 : ℝ) ^ k) ^ 6 * ((Cs / 2) * seqStepScale LP) ^ w.length *
          Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) +
        openAtypicalTail k w.length := by
        unfold openAtypicalTail; ring

end OpNormHelpers

end LAppLongTermsAux

/-- Tight single closed-word bound with per-step factor `(C_s / 2) κ_step` (summed over
`closedWordsOfLen j` in `closed_long_sum_le` to absorb `2^(j/2 - 1) * 4 ≤ 2^j`). -/
theorem seqTerm_le_tight (hPB : PortBound) {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB) (hγ : cs.γ ≤ 1 / 2)
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg) {ε : ℝ}
    (hψ_first : ∀ θ : LC.Theta1 k (TC.Dat k),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r false θ) ω‖ ^ 2 ≤
          LP.pi LP.c + ε)
    (hψ_second : ∀ θ : LC.Theta1 k (TC.Dat k),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r true θ) ω‖ ^ 2 ≤
          LP.pi LP.β + ε)
    {w : List Change} (hw : Closed w) (hwlen : w.length ≤ 2 ^ k) :
    ‖seqTerm P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r baseCfg w‖ ≤
      4 * ((Cs / 2) * seqStepScale LP) ^ w.length *
        Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) +
      closedAtypicalTail k w.length := by
  set sf := (4 * LP.η LP.β) ^ boxCount w false * (4 * LP.η LP.c) ^ boxCount w true
  set B := 4 * ((Cs / 2) * seqStepScale LP) ^ w.length *
      Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) +
    closedAtypicalTail k w.length
  have hsc := seqScalarClosed_le LP hγ hw hwlen
  have hpos_sf : (0 : ℝ) < (2 / (2 : ℝ) ^ k) * sf := by
    have := LP.η_pos LP.β_pos; have := LP.η_pos LP.c_pos; positivity
  have hint_pt' : ∀ (θ : LC.Theta1 k (TC.Dat k)) (θ_row : HiddenMat × TC.Dat k → ℝ),
      ‖closedTermIntegrand P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
        baseCfg w θ θ_row‖ ≤ B / ((2 / (2 : ℝ) ^ k) * sf) := fun θ θ_row =>
    (le_div_iff₀' hpos_sf).mpr
      (LAppLongTermsAux.closedTermIntegrand_scaled_le P hPB LP S hCount hγ hBase hwlen θ θ_row
        (hψ_first θ) (hψ_second θ))
  have hinner : ∀ θ : LC.Theta1 k (TC.Dat k),
      ‖closedTermInner P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
        baseCfg w θ‖ ≤ B / ((2 / (2 : ℝ) ^ k) * sf) := fun θ => by
    unfold closedTermInner
    simpa using norm_integral_le_of_norm_le_const (μ := rowWeightPi (HiddenMat × TC.Dat k))
      (Filter.Eventually.of_forall (hint_pt' θ))
  have houter : ‖∫ θ, closedTermInner P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
        baseCfg w θ ∂LC.mu1 k (TC.Dat k)‖ ≤ B / ((2 / (2 : ℝ) ^ k) * sf) := by
    simpa using norm_integral_le_of_norm_le_const (μ := LC.mu1 k (TC.Dat k))
      (Filter.Eventually.of_forall hinner)
  unfold seqTerm
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc.1]
  calc seqScalarClosed (LP.η LP.β) (LP.η LP.c) k (Fintype.card (TC.Dat k)) w *
          ‖∫ θ, closedTermInner P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
            baseCfg w θ ∂LC.mu1 k (TC.Dat k)‖
      ≤ ((2 / (2 : ℝ) ^ k) * sf) * (B / ((2 / (2 : ℝ) ^ k) * sf)) :=
        mul_le_mul (by simpa only [sf, mul_assoc] using hsc.2) houter (norm_nonneg _) hpos_sf.le
    _ = B := mul_div_cancel₀ B hpos_sf.ne'

/-- **Plan `seqTerm_le`** (`[L10]`(7)): norm bound on a single closed sequence `w` of length
`≤ n = 2^k`. -/
theorem seqTerm_le (hPB : PortBound) {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB) (hγ : cs.γ ≤ 1 / 2)
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg) {ε : ℝ}
    (hψ_first : ∀ θ : LC.Theta1 k (TC.Dat k),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r false θ) ω‖ ^ 2 ≤
          LP.pi LP.c + ε)
    (hψ_second : ∀ θ : LC.Theta1 k (TC.Dat k),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r true θ) ω‖ ^ 2 ≤
          LP.pi LP.β + ε)
    {w : List Change} (hw : Closed w) (hwlen : w.length ≤ 2 ^ k) :
    ‖seqTerm P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r baseCfg w‖ ≤
      (Cs * seqStepScale LP) ^ w.length *
        Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) +
      closedAtypicalTail k w.length := by
  refine (seqTerm_le_tight P hPB LP S hCount hγ hBase hψ_first hψ_second hw hwlen).trans ?_
  have h2 : 2 ≤ w.length := closed_two_le_length hw
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ w.length := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ w.length := pow_le_pow_right₀ (by norm_num) h2
  have hpow : 4 * ((Cs / 2) * seqStepScale LP) ^ w.length ≤
      (Cs * seqStepScale LP) ^ w.length := by
    calc 4 * ((Cs / 2) * seqStepScale LP) ^ w.length
        ≤ (2 : ℝ) ^ w.length * ((Cs / 2) * seqStepScale LP) ^ w.length := by
          gcongr
          exact pow_nonneg (mul_nonneg (by linarith [Cs_pos]) (seqStepScale_pos LP).le) _
      _ = (2 * ((Cs / 2) * seqStepScale LP)) ^ w.length := (mul_pow _ _ _).symm
      _ = (Cs * seqStepScale LP) ^ w.length := by ring_nf
  have hsqrt : 0 ≤ Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) := Real.sqrt_nonneg _
  gcongr

/-- Single open-word bound with per-step factor `(C_s / 2) κ_step` (`[L10]`(8)). -/
theorem openTerm_le (hPB : PortBound) {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB) (hγ : cs.γ ≤ 1 / 2)
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg) {ε : ℝ}
    (hψ_first : ∀ θ : LC.Theta1 k (TC.Dat k),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r false θ) ω‖ ^ 2 ≤
          LP.pi LP.c + ε)
    (hψ_second : ∀ θ : LC.Theta1 k (TC.Dat k),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r true θ) ω‖ ^ 2 ≤
          LP.pi LP.β + ε)
    {w : List Change} (hw : ValidWord w) (hwlen : w.length + 1 ≤ 2 ^ k) :
    ‖openTerm P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r baseCfg w‖ ≤
      ((2 : ℝ) ^ k) ^ 6 * ((Cs / 2) * seqStepScale LP) ^ w.length *
        Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) +
      openAtypicalTail k w.length := by
  set sf := (4 * LP.η LP.β) ^ boxCount w false * (4 * LP.η LP.c) ^ boxCount w true
  set B := ((2 : ℝ) ^ k) ^ 6 * ((Cs / 2) * seqStepScale LP) ^ w.length *
      Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) +
    openAtypicalTail k w.length
  have hwlen' : w.length ≤ 2 ^ k := by omega
  have hsc := seqScalarOpen_le LP hγ hw hwlen
  have hpos_sf : (0 : ℝ) < sf := by
    have := LP.η_pos LP.β_pos; have := LP.η_pos LP.c_pos; positivity
  have hint_pt' : ∀ (θ : LC.Theta1 k (TC.Dat k)) (θ_row : HiddenMat × TC.Dat k → ℝ),
      ‖openTermIntegrand P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
        baseCfg w θ θ_row‖ ≤ B / sf := fun θ θ_row =>
    (le_div_iff₀' hpos_sf).mpr
      (LAppLongTermsAux.openTermIntegrand_scaled_le P hPB LP S hCount hγ hBase hwlen' θ θ_row
        (hψ_first θ) (hψ_second θ))
  have hinner : ∀ θ : LC.Theta1 k (TC.Dat k),
      ‖openTermInner P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
        baseCfg w θ‖ ≤ B / sf := fun θ => by
    unfold openTermInner
    simpa using norm_integral_le_of_norm_le_const (μ := rowWeightPi (HiddenMat × TC.Dat k))
      (Filter.Eventually.of_forall (hint_pt' θ))
  have houter : ‖∫ θ, openTermInner P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
        baseCfg w θ ∂LC.mu1 k (TC.Dat k)‖ ≤ B / sf := by
    simpa using norm_integral_le_of_norm_le_const (μ := LC.mu1 k (TC.Dat k))
      (Filter.Eventually.of_forall hinner)
  unfold openTerm
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc.1]
  calc seqScalarOpen (LP.η LP.β) (LP.η LP.c) k (Fintype.card (TC.Dat k)) w *
          ‖∫ θ, openTermInner P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
            baseCfg w θ ∂LC.mu1 k (TC.Dat k)‖
      ≤ sf * (B / sf) :=
        mul_le_mul hsc.2 houter (norm_nonneg _) hpos_sf.le
    _ = B := mul_div_cancel₀ B hpos_sf.ne'

/-- Open remainder bound at arbitrary depth `L` (`L + 1 ≤ 2^k`) with explicit atypical tail. -/
theorem seqRemainder_le_raw (hPB : PortBound) {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB) (hγ : cs.γ ≤ 1 / 2)
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg) {ε : ℝ}
    (hψ_first : ∀ θ : LC.Theta1 k (TC.Dat k),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r false θ) ω‖ ^ 2 ≤
          LP.pi LP.c + ε)
    (hψ_second : ∀ θ : LC.Theta1 k (TC.Dat k),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r true θ) ω‖ ^ 2 ≤
          LP.pi LP.β + ε)
    {L : ℕ} (hL : L + 1 ≤ 2 ^ k) :
    ‖seqRemainder P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r baseCfg L‖ ≤
      ((2 : ℝ) ^ k) ^ 6 * (Cs * seqStepScale LP) ^ L *
        Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) +
      (2 : ℝ) ^ L * openAtypicalTail k L := by
  unfold seqRemainder
  have hcard : ((validWords L).card : ℝ) ≤ (2 : ℝ) ^ L := by
    rw [card_validWords]
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self L 2)
  calc ‖∑ w ∈ validWords L, openTerm P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c)
            (LP.η LP.c) LP.r baseCfg w‖
      ≤ ∑ w ∈ validWords L, ‖openTerm P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c)
            (LP.η LP.c) LP.r baseCfg w‖ := norm_sum_le _ _
    _ ≤ ∑ _w ∈ validWords L,
          (((2 : ℝ) ^ k) ^ 6 * ((Cs / 2) * seqStepScale LP) ^ L *
            Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) +
          openAtypicalTail k L) := by
        refine Finset.sum_le_sum fun w hw => ?_
        obtain ⟨hv, hlen⟩ := mem_validWords.mp hw
        simpa only [hlen] using
          openTerm_le P hPB LP S hCount hγ hBase hψ_first hψ_second hv (hlen ▸ hL)
    _ = ((validWords L).card : ℝ) *
          (((2 : ℝ) ^ k) ^ 6 * ((Cs / 2) * seqStepScale LP) ^ L *
            Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) +
          openAtypicalTail k L) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ L *
          (((2 : ℝ) ^ k) ^ 6 * ((Cs / 2) * seqStepScale LP) ^ L *
            Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) +
          openAtypicalTail k L) := by
        have h1 : 0 ≤ ((2 : ℝ) ^ k) ^ 6 * ((Cs / 2) * seqStepScale LP) ^ L *
            Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) :=
          mul_nonneg (mul_nonneg (by positivity)
            (pow_nonneg (mul_nonneg (by linarith [Cs_pos]) (seqStepScale_pos LP).le) _))
            (Real.sqrt_nonneg _)
        have h2 := openAtypicalTail_nonneg k L
        exact mul_le_mul_of_nonneg_right hcard (add_nonneg h1 h2)
    _ = ((2 : ℝ) ^ k) ^ 6 * (Cs * seqStepScale LP) ^ L *
          Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) +
        (2 : ℝ) ^ L * openAtypicalTail k L := by
        have hmul : (2 : ℝ) ^ L * ((Cs / 2) * seqStepScale LP) ^ L =
            (Cs * seqStepScale LP) ^ L := by
          rw [← mul_pow]; congr 1; ring
        calc (2 : ℝ) ^ L * (((2 : ℝ) ^ k) ^ 6 * ((Cs / 2) * seqStepScale LP) ^ L *
                Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) + openAtypicalTail k L)
            = ((2 : ℝ) ^ k) ^ 6 * ((2 : ℝ) ^ L * ((Cs / 2) * seqStepScale LP) ^ L) *
                Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) +
              (2 : ℝ) ^ L * openAtypicalTail k L := by ring
          _ = _ := by rw [hmul]

/-- **Plan `seqRemainder_le`** (`[L10]`(8)): open remainder at depth `L = longDepth k` for
`nLong ≤ 2^k` and `γ ≤ 1/2`. -/
theorem seqRemainder_le (hPB : PortBound) {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB) (hγ : cs.γ ≤ 1 / 2)
    (hn : nLong ≤ 2 ^ k) {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg)
    {ε : ℝ}
    (hψ_first : ∀ θ : LC.Theta1 k (TC.Dat k),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r false θ) ω‖ ^ 2 ≤
          LP.pi LP.c + ε)
    (hψ_second : ∀ θ : LC.Theta1 k (TC.Dat k),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r true θ) ω‖ ^ 2 ≤
          LP.pi LP.β + ε) :
    ‖seqRemainder P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r baseCfg
        (longDepth k)‖ ≤
      ((2 : ℝ) ^ k) ^ 6 * (Cs * seqStepScale LP) ^ longDepth k *
        Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) +
      Real.exp (-(csExp * (2 : ℝ) ^ k)) := by
  have hk : kLong ≤ k := kLong_le_of_nLong_le hn
  refine (seqRemainder_le_raw P hPB LP S hCount hγ hBase hψ_first hψ_second
    (longDepth_add_one_le_two_pow hk)).trans ?_
  gcongr
  exact atypical_open_le_exp hk

/-- Sum of all closed sequences of length `4 ≤ |w| < L` (`L ≤ 2^k`, `C_s γ ≤ 1/2`). -/
theorem closed_long_sum_le (hPB : PortBound) {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB) (hγ : Cs * cs.γ ≤ 1 / 2)
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg) {ε : ℝ}
    (hψ_first : ∀ θ : LC.Theta1 k (TC.Dat k),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r false θ) ω‖ ^ 2 ≤
          LP.pi LP.c + ε)
    (hψ_second : ∀ θ : LC.Theta1 k (TC.Dat k),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r true θ) ω‖ ^ 2 ≤
          LP.pi LP.β + ε)
    {L : ℕ} (hL : L ≤ 2 ^ k) :
    ‖∑ w ∈ (closedWords L).filter (fun w => 4 ≤ w.length),
        seqTerm P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
          baseCfg w‖ ≤
      2 * (Cs * seqStepScale LP) ^ 4 *
        Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) +
      (2 : ℝ) ^ L * closedAtypicalTail k L := by
  have hγ_half : cs.γ ≤ 1 / 2 := by nlinarith [one_le_Cs, cs.γ_pos]
  set q := Cs * seqStepScale LP
  have hq0 : 0 ≤ q := mul_nonneg Cs_pos.le (seqStepScale_pos LP).le
  have hq1 : q ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (seqStepScale_le_γ LP) Cs_pos.le).trans hγ
  set J := (Finset.range L).filter (fun j => 4 ≤ j)
  have hpart : (closedWords L).filter (fun w => 4 ≤ w.length) = J.biUnion closedWordsOfLen := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_closedWords,
      mem_closedWordsOfLen, J]
    exact ⟨fun ⟨⟨hw, hlt⟩, h4⟩ => ⟨w.length, ⟨hlt, h4⟩, hw, rfl⟩,
      fun ⟨j, ⟨hlt, h4⟩, hw, hlen⟩ => ⟨⟨hw, hlen ▸ hlt⟩, hlen ▸ h4⟩⟩
  have hdisj : Set.PairwiseDisjoint (J : Set ℕ) closedWordsOfLen := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact hne ((mem_closedWordsOfLen.mp h1).2.symm.trans (mem_closedWordsOfLen.mp h2).2)
  rw [hpart, Finset.sum_biUnion hdisj]
  set R := Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε))
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hterm_j : ∀ j ∈ J,
      ‖∑ w ∈ closedWordsOfLen j,
          seqTerm P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
            baseCfg w‖ ≤
        q ^ j * R + (2 : ℝ) ^ j * closedAtypicalTail k L := by
    intro j hj
    have hj_lt : j < L := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hj4 : 4 ≤ j := (Finset.mem_filter.mp hj).2
    have hcard4 : ((closedWordsOfLen j).card : ℝ) * 4 ≤ (2 : ℝ) ^ j := by
      rw [card_closedWordsOfLen]
      split_ifs with h
      · push_cast
        calc (2 : ℝ) ^ (j / 2 - 1) * 4
            = (2 : ℝ) ^ (j / 2 - 1 + 2) := by rw [pow_add]; norm_num
          _ ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
      · simp
    have hcard1 : ((closedWordsOfLen j).card : ℝ) ≤ (2 : ℝ) ^ j := by
      linarith [Nat.cast_nonneg (α := ℝ) (closedWordsOfLen j).card]
    have htail_le : closedAtypicalTail k j ≤ closedAtypicalTail k L :=
      closedAtypicalTail_mono hj_lt.le
    calc ‖∑ w ∈ closedWordsOfLen j,
            seqTerm P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
              baseCfg w‖
        ≤ ∑ w ∈ closedWordsOfLen j,
            ‖seqTerm P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
              baseCfg w‖ := norm_sum_le _ _
      _ ≤ ∑ _w ∈ closedWordsOfLen j,
            (4 * ((Cs / 2) * seqStepScale LP) ^ j * R + closedAtypicalTail k j) := by
          refine Finset.sum_le_sum fun w hw => ?_
          obtain ⟨hc, hlen⟩ := mem_closedWordsOfLen.mp hw
          simpa only [hlen] using
            seqTerm_le_tight P hPB LP S hCount hγ_half hBase hψ_first hψ_second hc
              (by omega)
      _ = ((closedWordsOfLen j).card : ℝ) * 4 * ((Cs / 2) * seqStepScale LP) ^ j * R +
            ((closedWordsOfLen j).card : ℝ) * closedAtypicalTail k j := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 : ℝ) ^ j * ((Cs / 2) * seqStepScale LP) ^ j * R +
            (2 : ℝ) ^ j * closedAtypicalTail k L := by
          have hpow0 : 0 ≤ ((Cs / 2) * seqStepScale LP) ^ j :=
            pow_nonneg (mul_nonneg (by linarith [Cs_pos]) (seqStepScale_pos LP).le) _
          have ht0 := closedAtypicalTail_nonneg k j
          gcongr
      _ = q ^ j * R + (2 : ℝ) ^ j * closedAtypicalTail k L := by
          rw [← mul_pow]; congr 2; unfold q; ring
  calc ‖∑ j ∈ J, ∑ w ∈ closedWordsOfLen j,
          seqTerm P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
            baseCfg w‖
      ≤ ∑ j ∈ J, ‖∑ w ∈ closedWordsOfLen j,
          seqTerm P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
            baseCfg w‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ J, (q ^ j * R + (2 : ℝ) ^ j * closedAtypicalTail k L) :=
        Finset.sum_le_sum hterm_j
    _ = (∑ j ∈ J, q ^ j) * R + (∑ j ∈ J, (2 : ℝ) ^ j) * closedAtypicalTail k L := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    _ ≤ (2 * q ^ 4) * R + (2 : ℝ) ^ L * closedAtypicalTail k L := by
        have h1 : ∑ j ∈ J, q ^ j ≤ 2 * q ^ 4 :=
          LAppLongTermsAux.sum_range_pow_ge_four_le hq0 hq1 L
        have h2 : ∑ j ∈ J, (2 : ℝ) ^ j ≤ (2 : ℝ) ^ L :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity).trans (LAppLongTermsAux.sum_range_two_pow_le L)
        have ht0 := closedAtypicalTail_nonneg k L
        gcongr
    _ = 2 * (Cs * seqStepScale LP) ^ 4 *
          Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) +
        (2 : ℝ) ^ L * closedAtypicalTail k L := rfl

/-- **Plan `long_sum_le`** (`[L10]`): for `C_s γ ≤ 1/2`, `nLong ≤ 2^k` and `ε ≤ min(π_β, π_c)`,
all closed sequences of length `≥ 4` plus the open remainder at depth `longDepth k` sum to at most
`4 C_s^4 γ^2 LP.score + n^{-20}`. -/
theorem long_sum_le (hPB : PortBound) {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB)
    (hγ : Cs * cs.γ ≤ 1 / 2) (hn : nLong ≤ 2 ^ k)
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg)
    {ε : ℝ} (hε : ε ≤ min (LP.pi LP.β) (LP.pi LP.c))
    (hψ_first : ∀ θ : LC.Theta1 k (TC.Dat k),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r false θ) ω‖ ^ 2 ≤
          LP.pi LP.c + ε)
    (hψ_second : ∀ θ : LC.Theta1 k (TC.Dat k),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r true θ) ω‖ ^ 2 ≤
          LP.pi LP.β + ε) :
    ‖∑ w ∈ (closedWords (longDepth k)).filter (fun w => 4 ≤ w.length),
        seqTerm P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
          baseCfg w‖ +
      ‖seqRemainder P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
        baseCfg (longDepth k)‖ ≤
      4 * Cs ^ 4 * cs.γ ^ 2 * LP.score + ((2 : ℝ) ^ k) ^ (-20 : ℤ) := by
  have hk : kLong ≤ k := kLong_le_of_nLong_le hn
  have hk1 : 1 ≤ k := le_trans (by norm_num [kLong]) hk
  have hL : longDepth k + 1 ≤ 2 ^ k := longDepth_add_one_le_two_pow hk
  have hγ_half : cs.γ ≤ 1 / 2 := by nlinarith [one_le_Cs, cs.γ_pos]
  have hclosed := closed_long_sum_le P hPB LP S hCount hγ hBase hψ_first hψ_second
    (L := longDepth k) (by omega)
  have hopen := seqRemainder_le_raw P hPB LP S hCount hγ_half hBase hψ_first hψ_second hL
  obtain ⟨θ₀⟩ := LAppLongTermsAux.theta1_nonempty k
  have hπc_nn : 0 ≤ LP.pi LP.c + ε :=
    (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hψ_first θ₀)
  have hεβ : ε ≤ LP.pi LP.β := hε.trans (min_le_left _ _)
  have hεc : ε ≤ LP.pi LP.c := hε.trans (min_le_right _ _)
  have hsqrt_le : Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) ≤
      2 * Real.sqrt (LP.pi LP.β * LP.pi LP.c) := by
    calc Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε))
        ≤ Real.sqrt ((2 * LP.pi LP.β) * (2 * LP.pi LP.c)) :=
          Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) hπc_nn
            (by linarith [LP.pi_pos LP.β_pos]))
      _ = Real.sqrt (4 * (LP.pi LP.β * LP.pi LP.c)) := by ring_nf
      _ = 2 * Real.sqrt (LP.pi LP.β * LP.pi LP.c) := by
          rw [Real.sqrt_mul (by norm_num)]; norm_num
  have hsqrt_two : Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) ≤ 2 := by
    have hβ1 : LP.pi LP.β ≤ 1 :=
      (LP.pi_le_p LP.β_pos.le).trans (LP.p_le_one LP.one_le_β)
    have hc1 : LP.pi LP.c ≤ 1 :=
      (LP.pi_le_p LP.c_pos.le).trans (LP.p_le_one LP.one_le_c)
    calc Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε))
        ≤ Real.sqrt (2 * 2) :=
          Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) hπc_nn (by norm_num))
      _ = 2 := by norm_num
  have hq0 : 0 ≤ Cs * seqStepScale LP := mul_nonneg Cs_pos.le (seqStepScale_pos LP).le
  have hq1 : Cs * seqStepScale LP ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (seqStepScale_le_γ LP) Cs_pos.le).trans hγ
  have hpiece1 : 2 * (Cs * seqStepScale LP) ^ 4 *
        Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) ≤
      4 * Cs ^ 4 * cs.γ ^ 2 * LP.score := by
    calc 2 * (Cs * seqStepScale LP) ^ 4 *
            Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε))
        ≤ 2 * (Cs * seqStepScale LP) ^ 4 * (2 * Real.sqrt (LP.pi LP.β * LP.pi LP.c)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = 4 * Cs ^ 4 * (Real.sqrt (LP.pi LP.β * LP.pi LP.c) * (seqStepScale LP) ^ 4) := by
          rw [mul_pow]; ring
      _ = 4 * Cs ^ 4 * cs.γ ^ 2 * LP.score := by
          rw [sqrt_pi_mul_seqStepScale_pow_four]; ring
  have hpiece2 : ((2 : ℝ) ^ k) ^ 6 * (Cs * seqStepScale LP) ^ longDepth k *
        Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε)) ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ k) ^ (-20 : ℤ) := by
    calc ((2 : ℝ) ^ k) ^ 6 * (Cs * seqStepScale LP) ^ longDepth k *
            Real.sqrt ((LP.pi LP.β + ε) * (LP.pi LP.c + ε))
        ≤ ((2 : ℝ) ^ k) ^ 6 * (Cs * seqStepScale LP) ^ longDepth k * 2 :=
          mul_le_mul_of_nonneg_left hsqrt_two (by positivity)
      _ = 2 * ((2 : ℝ) ^ k) ^ 6 * (Cs * seqStepScale LP) ^ longDepth k := by ring
      _ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ k) ^ (-20 : ℤ) :=
          typical_open_le_half_inv_pow20 hk1 hq0 hq1
  have hpiece3 := atypical_total_le_half_inv_pow20 hk
  linarith

/-- Plan `long_sum_le` written with `if 4 ≤ w.length then ... else 0` over `closedWords`. -/
theorem long_sum_le_ite (hPB : PortBound) {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB)
    (hγ : Cs * cs.γ ≤ 1 / 2) (hn : nLong ≤ 2 ^ k)
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg)
    {ε : ℝ} (hε : ε ≤ min (LP.pi LP.β) (LP.pi LP.c))
    (hψ_first : ∀ θ : LC.Theta1 k (TC.Dat k),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r false θ) ω‖ ^ 2 ≤
          LP.pi LP.c + ε)
    (hψ_second : ∀ θ : LC.Theta1 k (TC.Dat k),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖(basePsiMask P (TC.Dat k) baseCfg *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r true θ) ω‖ ^ 2 ≤
          LP.pi LP.β + ε) :
    ‖∑ w ∈ closedWords (longDepth k),
        if 4 ≤ w.length then
          seqTerm P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
            baseCfg w
        else 0‖ +
      ‖seqRemainder P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
        baseCfg (longDepth k)‖ ≤
      4 * Cs ^ 4 * cs.γ ^ 2 * LP.score + ((2 : ℝ) ^ k) ^ (-20 : ℤ) := by
  rw [← Finset.sum_filter]
  exact long_sum_le P hPB LP S hCount hγ hn hBase hε hψ_first hψ_second

/-- Full-mask (`baseCfg = fun _ => .full`) specialisation of `long_sum_le` taking unmasked `ψ`
bounds (ready for `LAppOrderedMass`). -/
theorem long_sum_le_full (hPB : PortBound) {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB)
    (hγ : Cs * cs.γ ≤ 1 / 2) (hn : nLong ≤ 2 ^ k)
    {ε : ℝ} (hε : ε ≤ min (LP.pi LP.β) (LP.pi LP.c))
    (hψ_first : ∀ θ : LC.Theta1 k (TC.Dat k),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r false θ ω‖ ^ 2 ≤
          LP.pi LP.c + ε)
    (hψ_second : ∀ θ : LC.Theta1 k (TC.Dat k),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r true θ ω‖ ^ 2 ≤
          LP.pi LP.β + ε) :
    ‖∑ w ∈ (closedWords (longDepth k)).filter (fun w => 4 ≤ w.length),
        seqTerm P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
          (fun _ => .full) w‖ +
      ‖seqRemainder P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
        (fun _ => .full) (longDepth k)‖ ≤
      4 * Cs ^ 4 * cs.γ ^ 2 * LP.score + ((2 : ℝ) ^ k) ^ (-20 : ℤ) :=
  long_sum_le P hPB LP S hCount hγ hn (validBaseCfg_full P) hε
    (fun θ => by simpa only [basePsiMask_full_mulVec_ψ] using hψ_first θ)
    (fun θ => by simpa only [basePsiMask_full_mulVec_ψ] using hψ_second θ)

/-- Direct bridge for `LAppOrderedMass` (`[L12]`(2)–(3)): subtracting the longer-sequence bound
`long_sum_le_full` from `LAppSequences.score_expansion_split` bounds the shortest closed sequence
`[.fwdA, .revB]` below by `Re(𝔼 psiScore) - (4 C_s^4 γ^2 LP.score + n^{-20})`. -/
theorem re_seqTerm_shortest_ge_full (hPB : PortBound) {cs : TC.LowConsts}
    (LP : TC.LowParams cs k) (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB)
    (hγ : Cs * cs.γ ≤ 1 / 2) (hn : nLong ≤ 2 ^ k)
    {ε : ℝ} (hε : ε ≤ min (LP.pi LP.β) (LP.pi LP.c))
    (hψ_first : ∀ θ : LC.Theta1 k (TC.Dat k),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r false θ ω‖ ^ 2 ≤
          LP.pi LP.c + ε)
    (hψ_second : ∀ θ : LC.Theta1 k (TC.Dat k),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r true θ ω‖ ^ 2 ≤
          LP.pi LP.β + ε) :
    (∫ θ, psiScore P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r θ
        ∂LC.mu1 k (TC.Dat k)).re -
      (4 * Cs ^ 4 * cs.γ ^ 2 * LP.score + ((2 : ℝ) ^ k) ^ (-20 : ℤ)) ≤
      (seqTerm P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
        (fun _ => .full) [.fwdA, .revB]).re := by
  have hγ_half : cs.γ ≤ 1 / 2 := by nlinarith [one_le_Cs, cs.γ_pos]
  have hηA : LP.η LP.β ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(LP.η_pos LP.β_pos).le, lt_of_le_of_lt ((η_le_γ LP LP.one_le_β).trans hγ_half) (by norm_num)⟩
  have hηB : LP.η LP.c ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(LP.η_pos LP.c_pos).le, lt_of_le_of_lt ((η_le_γ LP LP.one_le_c).trans hγ_half) (by norm_num)⟩
  have hk : kLong ≤ k := kLong_le_of_nLong_le hn
  have hexp := score_expansion_split (κ := TC.Dat k) P S
    (pA := LP.p LP.β) (pB := LP.p LP.c) (r := LP.r) hηA hηB (validBaseCfg_full P)
    (three_le_longDepth LP.one_le_k) (longDepth_half_le_card_dat hk)
  simp_rw [maskScore_full] at hexp
  have hre := congrArg Complex.re hexp
  simp only [Complex.add_re] at hre
  have hlong := long_sum_le_full P hPB LP S hCount hγ hn hε hψ_first hψ_second
  have h1 : (∑ w ∈ (closedWords (longDepth k)).filter (fun w => 4 ≤ w.length),
      seqTerm P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
        (fun _ => .full) w).re ≤
      ‖∑ w ∈ (closedWords (longDepth k)).filter (fun w => 4 ≤ w.length),
        seqTerm P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
          (fun _ => .full) w‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have h2 : (seqRemainder P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
      (fun _ => .full) (longDepth k)).re ≤
      ‖seqRemainder P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
        (fun _ => .full) (longDepth k)‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm _)
  linarith

end MainBounds

end

end Indefinite.LApp
