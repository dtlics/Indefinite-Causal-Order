import Indefinite.LAppSeparateLarge
import Indefinite.V2Interface
import Indefinite.V2RecordPathZeroRecord
import Indefinite.V2HaarLowFullSigned
import Indefinite.V2HaarLowFullMass
import Indefinite.V2HaarLowFullNorm
import Indefinite.V2HaarLowFullScore

/-!
# The separate-budget low range from the path-only test

For two different budgets use the tagged coefficients at their two actual
weights. The corrected response includes both returned controls. Restoring
the second control contributes at most √ε times the full test norm.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000

open Matrix QIT MeasureTheory

namespace Indefinite.V2
open LApp

noncomputable section

private theorem sep_low_path_input {k D : ℕ} [NeZero D] (S : TC.Sectors k D)
    (LP : TC.LowParams lowConsts9 k) {P : Protocol D} {ε : ℝ}
    (hP : TC.ErrLEOnFamLow P S LP ε) : TC.PathZeroErrOnFamLow P S LP ε := by
  intro hpA hηA hpB hηB hr θ R _ _ ω _
  have ht := hP hpA hηA hpB hηB hr θ
  rw [TC.Protocol.error_eq] at ht
  exact (diamond_iff_all_references _ _ _).mp ht R ω

/-- A two-list version of the full-control tagged-pair response. -/
private theorem sep_low_path_order {k D : ℕ} [NeZero D] (S : TC.Sectors k D)
    (LP : TC.LowParams lowConsts9 k) (P : Protocol D)
    (hn : n9Lemma9 ≤ 2 ^ k) (hcount : P.CountLE LP.mA LP.mB) {ε : ℝ}
    (hP : TC.ErrLEOnFamLow P S LP ε) (hsmall : ε ≤ c0Lemma9 * LP.score) :
    ∃ π : Bool, LP.pi (LP.retBudget π) ≤
      (7 * CLemma9 / κLemma9) * Real.sqrt (LP.outBudget π * ε) := by
  have hpath := sep_low_path_input S LP hP
  obtain ⟨π, D_op, E_op, T, hDE, hcoeff, -, -, -, hmean, hnorm⟩ :=
    low_test_explicit_path_zero P LP S hcount hn hpath hsmall
  have hpA : LP.p LP.β ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
  have hηA : LP.η LP.β ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
  have hpB : LP.p LP.c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
  have hηB : LP.η LP.c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
  have hr : LP.r ∈ Set.Icc (0 : ℝ) 1 := ⟨LP.r_pos.le, LP.r_le⟩
  have hy : 0 ≤ LP.outBudget π := by
    cases π
    · exact LP.β_pos.le
    · exact LP.c_pos.le
  obtain ⟨hD, hE, -⟩ := witness_props hDE
  have hM := LowFull.normM_le_CLemma9 P LP S π T D_op E_op hcoeff hD hE
  have hDv : T.normD ≤ CLemma9 * Real.sqrt (LP.outBudget π) :=
    (le_add_of_nonneg_left T.normM_nonneg).trans hnorm
  have hctrl := LowFull.mean_ge_sub_wrong_control T
  have hwrong := LowFull.wrong_L2_le T hpA hηA hpB hηB hr hpath
  have hcost := mul_le_mul_of_nonneg_right hwrong
    (show 0 ≤ LowFull.normM T from LC.L2_nonneg _ _)
  have hparity := (abs_sub_le_iff.mp
    (LowFull.sigma_insert_of_pathZero hpA hηA hpB hηB hr T hpath)).2
  have hresponse := (LowFull.toCenteredTestInstance T hpA hηA hpB hηB hr).abs_mean_le_of_error
    (hP.fam1_errOn hpA hηA hpB hηB hr)
  rw [LowFull.toCenteredTestInstance_mean, LowFull.toCenteredTestInstance_normD,
    LowFull.toCenteredTestInstance_normM] at hresponse
  have hstep : κLemma9 * LP.pi (LP.retBudget π) ≤
      7 * CLemma9 * Real.sqrt (LP.outBudget π * ε) := by
    rw [Real.sqrt_mul hy]
    linarith only [hmean, hctrl, hcost, hparity, (abs_le.mp hresponse).2,
      mul_le_mul_of_nonneg_left hM (Real.sqrt_nonneg ε),
      mul_le_mul_of_nonneg_left hDv (Real.sqrt_nonneg ε)]
  refine ⟨π, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ κLemma9_pos, mul_comm _ κLemma9]
  exact hstep

/-- Family-local separate-budget low range with the explicit two-list
witness. There is no external test-existence hypothesis. -/
theorem regime_low_sep_from_paths_of_error :
    ∃ (cs : TC.LowConsts) (c_low : ℝ) (n_low : ℕ), 0 < c_low ∧
      ∀ (k d MA MB : ℕ) [NeZero d] (hd : 6 * 2 ^ k ≤ d), n_low ≤ 2 ^ k → ∀ (hMAB : MA ≤ MB),
        ∀ (h1 : Sep.β k MA ≤ cs.α * 2 ^ k / 2 ∧ Sep.β k MA * Sep.b k MB ≤ 4 ^ k),
        ∀ (P : Protocol d), P.CountLE (Sep.slotsA k MA) (Sep.slotsB k MB) →
          ∀ ε : ℝ, TC.ErrLEOnFamLow P (TC.Sectors.std hd) (Sep.lowParams cs k hMAB h1) ε →
          c_low / (Sep.β k MA * Sep.b k MB ^ 2) ≤ ε := by
  let A : ℝ := 7 * CLemma9 / κLemma9
  have hA : 0 < A := div_pos (mul_pos (by norm_num) CLemma9_pos) κLemma9_pos
  have hc₀ := c0Lemma9_pos
  have hδ := lowConsts9.δ_pos
  have hγ := lowConsts9.γ_pos
  refine ⟨lowConsts9, min (c0Lemma9 * lowConsts9.δ * lowConsts9.γ ^ 2)
    (lowConsts9.δ ^ 2 / A ^ 2), n9Lemma9, lt_min (by positivity) (by positivity), ?_⟩
  intro k d MA MB _ hd hn hMAB h1 P hcount ε hP
  let LP := Sep.lowParams lowConsts9 k hMAB h1
  have hε0 : 0 ≤ ε := (hP.famLow_errOn LP).nonneg
  refine LP.regime_low_arith hA hc₀.le hε0 fun hsmall => ?_
  obtain ⟨π, hπ⟩ := sep_low_path_order (TC.Sectors.std hd) LP P hn hcount hP hsmall
  exact ⟨LP.retBudget π, LP.outBudget π, LP.retBudget_outBudget_eq π, hπ⟩

/-- Separate budgets in the low regime, for every accurate protocol. -/
theorem regime_low_sep_from_paths :
    ∃ (cs : TC.LowConsts) (c_low : ℝ) (n_low : ℕ), 0 < c_low ∧
      ∀ (k d MA MB : ℕ) [NeZero d], 6 * 2 ^ k ≤ d → n_low ≤ 2 ^ k → MA ≤ MB →
        Sep.β k MA ≤ cs.α * 2 ^ k / 2 ∧ Sep.β k MA * Sep.b k MB ≤ 4 ^ k →
        ∀ (P : Protocol d), P.CountLE (Sep.slotsA k MA) (Sep.slotsB k MB) →
          ∀ ε : ℝ, P.ErrLE ε → c_low / (Sep.β k MA * Sep.b k MB ^ 2) ≤ ε := by
  obtain ⟨cs, c_low, n_low, hc, h⟩ := regime_low_sep_from_paths_of_error
  refine ⟨cs, c_low, n_low, hc, ?_⟩
  intro k d MA MB _ hd hn hMAB h1 P hcount ε hP
  exact h k d MA MB hd hn hMAB h1 P hcount ε (TC.ErrLEOnFam1.of_errLE hP)

end
end Indefinite.V2
