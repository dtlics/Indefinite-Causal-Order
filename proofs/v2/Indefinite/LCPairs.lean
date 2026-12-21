import Indefinite.LCLemma4
import Indefinite.TCCompile
import Indefinite.TCLowerProps

/-!
# The pairs bound: combining small error (`eq:goallb`) and fixed error (`LCPairs`)

Tier C lower-bound core module, wave 4 (master plan Tier C outline, Part 3.5 and
Part 5.3, row `LCPairs`).  Imports the Tier C modules `LCLemma4`, `TCCompile` and `TCLowerProps`
only.  Consumer: `TCFinal` (which passes the resulting `TC.PairsBoundStatement` to `LCMain`).

**Paper.**
* Section 3 (`sections/lower.tex`, Lemma `lem:backward` = Lemma 4 and eq. `(goallb)`):
  padding `q` calls to `m = max(q, N)` per box (`N = n² = 4^k`) and putting `b = m / N` gives
  `b³ ε ≳ 1`, hence `q = Ω(n² / ε^{1/3})` whenever `ε` is below a small absolute constant `c_*`.
* Appendix B (`sections/force.tex`, end of `sec:follow` and `sec:completion`, first paragraph):
  * for `α n < b < n`, pad to `n³` calls per box (increasing `b` by at most `1 / α`, degrading
    the constant by `α³`), completing `b³ ε ≥ c_*` across all budgets;
  * for the remaining errors `c_* ≤ ε ≤ 1/2 - μ`, the fixed-error bound (Appendix C, `app:fixed`)
    gives `q > c_μ N` without padding, which matches `Ω_μ(N / ε^{1/3})` since `ε ≥ c_*`.

**Plan.**  Tier C outline:
* Part 3.5 (`FixedErrorStatement`, `PairsBoundStatement`, `Lemma9Statement`, `Lemma10Statement`);
* Part 5.3, row `LCPairs` (`Lemma9Statement → Lemma10Statement → FixedErrorStatement →
  PairsBoundStatement`, `μ = min(δ, 1/4)`, LC C47 and C57);
* Part 5.12 (`TCFinal`: `pairsBound := LC.pairs_bound_of ...`);
* Part 7 issues P32 (FL-27, middle-range padding cost `α³`) and P45 (FL-8, FL-28, FL-29,
  covering all `ε ≤ 1/2 - δ` via `FixedErrorStatement` with `c_P = c_*^{1/3} · min(1, c_μ)`).

Source plan lower-bound outline: §1.G C47 (middle range), §1.H C57 (pairs bound), §1.I item 5
(constants `c_* = min(c₁, α³ c₂)`, `n_P = 2^{j₀} ≥ max(n₉, n₁₀, n_μ, 2)`,
`c_P = c_*^{1/3} min(1, c_μ)`), §2.A C57 (proof steps 1–3), §2.E C16, and §5.5 (`LCPairs`:
`small_error`, `pairs_bound`).

## Conventions and edge cases

* Circuits are October query trees
  `ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)` with arbitrary finite
  memory `M : Type` and budget `q`.  "Error at most `ε` for all pairs" is the tree hypothesis
  `∀ {I J} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] A B hA hB,
  TC.simulationError T A B hA hB ≤ ε`.
* `small_error` (and `tree_regime1`, `tree_regime2`) does not require `0 < ε` separately, because
  `TC.schedule_errLE` produces a protocol with `P.ErrLE ε` (forcing `0 ≤ ε`).  The existential
  witness `α` mentioned in the pseudocode of lower-bound outline §5.5 does not appear in the conclusion
  of `small_error` and is kept internal.
* The threshold level `j₀ := LCPairsAux.levelThreshold n_small n_μ = Nat.log 2 (max n_small n_μ) + 1`
  always satisfies `1 ≤ j₀` and `max n_small n_μ < 2 ^ j₀` for every `n_small, n_μ : ℕ` (including
  `0` and `1`), so `n_P = 2 ^ j₀` is a power of two `≥ 2` and `j₀ ≤ k` gives `n_small ≤ 2 ^ k`
  and `n_μ ≤ 2 ^ k`.
* The constant `cP := LCPairsAux.pairsConst c_star c_μ = c_star ^ (1/3) * min 1 c_μ` works for
  both `c_μ < 1` and `c_μ ≥ 1`, and for all `c_star > 0` (even if `1/2 - μ ≤ c_star`, in which
  case the large-error branch is vacuous).  The budget `q = 0` is ruled out automatically in both
  branches (`4^k < q` when `ε < c_star`, and `0 < c_μ * 4^k < q` when `c_star ≤ ε`).

## Contents

* **Arithmetic helpers (`LCPairsAux`, all proved):** `levelThreshold`, `one_le_levelThreshold`,
  `le_two_pow_levelThreshold`, `le_two_pow_of_levelThreshold_le`, `pairsConst`, `pairsConst_pos`,
  `pairsConst_le_rpow`, `pairsConst_le_mul`, `small_case_le`, `large_case_le`.
* **Small-error bound across all budgets (C47, C57.1):** `tree_regime1` (proved), `tree_regime2`
  (proved), **`small_error`**, and the two-list wrapper `small_error_of_twoList` (proved).
* **Pairs bound (C57, `TC.PairsBoundStatement`):** **`pairs_bound_of_small_and_fixed`**,
  **`pairs_bound`** (LC §5.5, proved from the two main theorems), **`pairs_bound_of`** (master
  plan §5.12, `TCFinal` entry point), `pairs_bound_of_twoList`, and `pairs_bound_margin` (for an
  arbitrary margin `δ > 0` via `μ = min δ (1 / 4)`).

## How `TCFinal` uses this (master plan 3.1, 3.5, 5.12)

```lean
theorem pairsBound : TC.PairsBoundStatement :=
  LC.pairs_bound_of
    (TC.lemma9Statement_of_twoList (LApp.lemma9TwoList_of_portBound PBT.portBound))
    (TC.lemma10Statement_of_twoList LApp.lemma10TwoList)
    (LApp.fixedError_of_portBound PBT.portBound PBT.portBoundTwoSided)
```
(or equivalently `LC.pairs_bound_of_twoList`).  `TCFinal` then feeds `pairsBound` to
`LC.lower_bound_plus_of`, `LC.lower_bound_of` and `LC.qubits_lower_of` (`LCMain`).

## Proof routes

The following 2 results give the main steps.

1. `small_error` (C57.1, C47):
   * *Direct three-regime route* (LC §2.A C57.1, using `TCCompile` and `middle_range_bound`):
     unpack `tree_regime1 h9` to `(c₁, α, n₁, hc₁, hα0, hα1, hreg1)`, `tree_regime2 h10` to
     `(c₂, n₂, hc₂, hreg2)`, and `middle_range_bound h10 hα0` to `(c₂', n₂', hc₂', hmid)`.
     Set `c_star := min c₁ (min c₂ (α ^ 3 * c₂'))` and `n₀ := max n₁ (max n₂ n₂')`.  For
     `b = (max q (4^k) : ℝ) / 4^k`, split by `by_cases h1 : b ≤ α * 2^k` and
     `by_cases h2 : (2 : ℝ) ^ k ≤ b`: apply `hreg1` when `h1`, `hreg2` when `h2`, and `hmid`
     with `not_le.mp h1`, `not_le.mp h2` in the middle range.
     (Alternatively, unpack `TC.regime2 h10` once and pad to `m' = 2^k * 4^k` with
     `TC.schedule_errLE` and `LCLemma4Aux.middle_pad_*` to get `c_star = min c₁ (α ^ 3 * c₂)`.)
   * *Via `LCLemma4.goallb`* (2 lines): `obtain ⟨n₁₆, c₁₆, hc, h⟩ := goallb h9 h10; exact ⟨c₁₆, n₁₆, hc, h⟩`.
2. `pairs_bound_of_small_and_fixed` (C57.2 + C57.3):
   Given `μ` (`0 < μ < 1/2`), unpack `hfix μ hμ hμ'` to `(c_μ, n_μ, hc_μ, hfix_main)`.
   Take `cP := LCPairsAux.pairsConst c_star c_μ` (`LCPairsAux.pairsConst_pos hc_star hc_μ`) and
   `j₀ := LCPairsAux.levelThreshold n_small n_μ` (`LCPairsAux.one_le_levelThreshold n_small n_μ`).
   For `j₀ ≤ k` and `6 * 2^k ≤ D`, `LCPairsAux.le_two_pow_of_levelThreshold_le hjk` gives
   `hn_small : n_small ≤ 2^k` and `hn_μ : n_μ ≤ 2^k`.  Split by `lt_or_ge ε c_star`:
   * `ε < c_star` (C57.2): apply `hsmall k D hD hn_small T ε hT`, then
     `query_lower_of_goallb hc_star hε hlt` (`LCLemma4`), then `LCPairsAux.small_case_le hc_star hε`;
   * `c_star ≤ ε` (C57.3): weaken `hT` by `hεμ` to bound every pair by `1/2 - μ`, apply
     `hfix_main k D hn_μ hD T` to get `c_μ * 4^k < q`, and conclude with
     `LCPairsAux.large_case_le hc_star hc_μ hge`.

Private helpers go in the namespace `Indefinite.LC.LCPairsAux`.
-/

set_option autoImplicit false

open Matrix QIT

namespace Indefinite.LC

noncomputable section

/-! ### Arithmetic and threshold helpers (`LCPairsAux`) -/

namespace LCPairsAux

/-- Exponent `j₀ = ⌊log₂(max n₁ n₂)⌋ + 1` so that `1 ≤ j₀` and `max n₁ n₂ < 2 ^ j₀`. -/
def levelThreshold (n₁ n₂ : ℕ) : ℕ :=
  Nat.log 2 (max n₁ n₂) + 1

/-- `1 ≤ levelThreshold n₁ n₂` for all `n₁, n₂ : ℕ` (including `0`). -/
theorem one_le_levelThreshold (n₁ n₂ : ℕ) : 1 ≤ levelThreshold n₁ n₂ :=
  Nat.succ_pos _

/-- `max n₁ n₂ ≤ 2 ^ levelThreshold n₁ n₂` (in fact strict). -/
theorem le_two_pow_levelThreshold (n₁ n₂ : ℕ) :
    max n₁ n₂ ≤ 2 ^ levelThreshold n₁ n₂ :=
  (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (max n₁ n₂)).le

/-- Any `k ≥ levelThreshold n₁ n₂` satisfies both `n₁ ≤ 2 ^ k` and `n₂ ≤ 2 ^ k`. -/
theorem le_two_pow_of_levelThreshold_le {n₁ n₂ k : ℕ} (hk : levelThreshold n₁ n₂ ≤ k) :
    n₁ ≤ 2 ^ k ∧ n₂ ≤ 2 ^ k := by
  have hpow : max n₁ n₂ ≤ 2 ^ k :=
    (le_two_pow_levelThreshold n₁ n₂).trans (Nat.pow_le_pow_right (by norm_num) hk)
  exact ⟨(le_max_left n₁ n₂).trans hpow, (le_max_right n₁ n₂).trans hpow⟩

/-- Combined constant `c_P = c_*^{1/3} · min(1, c_μ)` of C57 (lower-core §1.I item 5). -/
def pairsConst (c_star c_μ : ℝ) : ℝ :=
  c_star ^ ((1 : ℝ) / 3) * min 1 c_μ

/-- `pairsConst c_star c_μ > 0` whenever `c_star > 0` and `c_μ > 0`. -/
theorem pairsConst_pos {c_star c_μ : ℝ} (hc_star : 0 < c_star) (hc_μ : 0 < c_μ) :
    0 < pairsConst c_star c_μ :=
  mul_pos (Real.rpow_pos_of_pos hc_star _) (lt_min one_pos hc_μ)

/-- `c_P ≤ c_*^{1/3}` (used in C57.2 when `ε < c_*`). -/
theorem pairsConst_le_rpow {c_star c_μ : ℝ} (hc_star : 0 < c_star) :
    pairsConst c_star c_μ ≤ c_star ^ ((1 : ℝ) / 3) :=
  calc pairsConst c_star c_μ
      = c_star ^ ((1 : ℝ) / 3) * min 1 c_μ := rfl
    _ ≤ c_star ^ ((1 : ℝ) / 3) * 1 :=
        mul_le_mul_of_nonneg_left (min_le_left 1 c_μ) (Real.rpow_pos_of_pos hc_star _).le
    _ = c_star ^ ((1 : ℝ) / 3) := mul_one _

/-- `c_P ≤ c_*^{1/3} · c_μ` (used in C57.3 when `c_* ≤ ε`). -/
theorem pairsConst_le_mul {c_star c_μ : ℝ} (hc_star : 0 < c_star) :
    pairsConst c_star c_μ ≤ c_star ^ ((1 : ℝ) / 3) * c_μ :=
  mul_le_mul_of_nonneg_left (min_le_right 1 c_μ) (Real.rpow_pos_of_pos hc_star _).le

/-- **C57.2 scaling**: from `c_*^{1/3} · 4^k / ε^{1/3} ≤ q`, obtain `c_P · 4^k / ε^{1/3} ≤ q`. -/
theorem small_case_le {c_star c_μ ε : ℝ} {k q : ℕ} (hc_star : 0 < c_star) (hε : 0 < ε)
    (h : c_star ^ ((1 : ℝ) / 3) * (4 : ℝ) ^ k / ε ^ ((1 : ℝ) / 3) ≤ q) :
    pairsConst c_star c_μ * (4 : ℝ) ^ k / ε ^ ((1 : ℝ) / 3) ≤ q := by
  have hε3 : 0 < ε ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hε _
  refine le_trans (div_le_div_of_nonneg_right ?_ hε3.le) h
  exact mul_le_mul_of_nonneg_right (pairsConst_le_rpow hc_star) (by positivity)

/-- **C57.3 scaling**: from `0 < c_* ≤ ε` and `c_μ · 4^k < q` (fixed-error bound), obtain
`c_P · 4^k / ε^{1/3} ≤ q`. -/
theorem large_case_le {c_star c_μ ε : ℝ} {k q : ℕ} (hc_star : 0 < c_star) (hc_μ : 0 < c_μ)
    (hε : c_star ≤ ε) (hq : c_μ * (4 : ℝ) ^ k < q) :
    pairsConst c_star c_μ * (4 : ℝ) ^ k / ε ^ ((1 : ℝ) / 3) ≤ q := by
  have hε0 : 0 < ε := lt_of_lt_of_le hc_star hε
  have hε3 : 0 < ε ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hε0 _
  have hrpow : c_star ^ ((1 : ℝ) / 3) ≤ ε ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow hc_star.le hε (by norm_num)
  have hdiv : c_star ^ ((1 : ℝ) / 3) / ε ^ ((1 : ℝ) / 3) ≤ 1 :=
    (div_le_one hε3).mpr hrpow
  calc pairsConst c_star c_μ * (4 : ℝ) ^ k / ε ^ ((1 : ℝ) / 3)
      ≤ (c_star ^ ((1 : ℝ) / 3) * c_μ) * (4 : ℝ) ^ k / ε ^ ((1 : ℝ) / 3) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pairsConst_le_mul hc_star) (by positivity)) hε3.le
    _ = (c_star ^ ((1 : ℝ) / 3) / ε ^ ((1 : ℝ) / 3)) * (c_μ * (4 : ℝ) ^ k) := by ring
    _ ≤ 1 * (c_μ * (4 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right hdiv (mul_nonneg hc_μ.le (by positivity))
    _ = c_μ * (4 : ℝ) ^ k := one_mul _
    _ ≤ q := hq.le

end LCPairsAux

/-! ### Small-error bound across all budget ranges (LC C47, C57.1) -/

section SmallError

/-- **C57.1(a), tree-level low budget range (`b₀ ≤ α n`)**: compiling a query tree `T` to an
alternating protocol `(AB)^{max(q, 4^k)}` via `TC.schedule_errLE` and applying `TC.regime1`
yields `c₁ ≤ (max(q, 4^k) / 4^k)³ ε`. -/
theorem tree_regime1 (h9 : TC.Lemma9Statement) :
    ∃ (c₁ α : ℝ) (n₁ : ℕ), 0 < c₁ ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ (k D : ℕ) [NeZero D], 6 * 2 ^ k ≤ D → n₁ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ),
          ((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k ≤ α * (2 : ℝ) ^ k →
          (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
            (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
            TC.simulationError T A B hA hB ≤ ε) →
          c₁ ≤ (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε := by
  obtain ⟨c₁, α, n₁, hc₁, hα0, hα1, hreg⟩ := TC.regime1 h9
  refine ⟨c₁, α, n₁, hc₁, hα0, hα1, fun k D _ hD hn q M _ _ T ε hbα hT => ?_⟩
  obtain ⟨P, hAlt, hP⟩ := TC.schedule_errLE T (max q (4 ^ k)) (le_max_left q (4 ^ k)) hT
  exact hreg k D hD hn (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) (max q (4 ^ k))
    (LCLemma4Aux.paddedRatio_ge_one q k) hbα (LCLemma4Aux.paddedCalls_eq_mul q k) P hAlt ε hP

/-- **C57.1(b), tree-level high budget range (`n ≤ b₀`)**: compiling a query tree `T` to an
alternating protocol `(AB)^{max(q, 4^k)}` via `TC.schedule_errLE` and applying `TC.regime2`
yields `c₂ ≤ (max(q, 4^k) / 4^k)³ ε`. -/
theorem tree_regime2 (h10 : TC.Lemma10Statement) :
    ∃ (c₂ : ℝ) (n₂ : ℕ), 0 < c₂ ∧
      ∀ (k D : ℕ) [NeZero D], 6 * 2 ^ k ≤ D → n₂ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ),
          (2 : ℝ) ^ k ≤ ((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k →
          (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
            (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
            TC.simulationError T A B hA hB ≤ ε) →
          c₂ ≤ (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε := by
  obtain ⟨c₂, n₂, hc₂, hreg⟩ := TC.regime2 h10
  refine ⟨c₂, n₂, hc₂, fun k D _ hD hn q M _ _ T ε hbn hT => ?_⟩
  obtain ⟨P, hAlt, hP⟩ := TC.schedule_errLE T (max q (4 ^ k)) (le_max_left q (4 ^ k)) hT
  exact hreg k D hD hn (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) (max q (4 ^ k))
    hbn (LCLemma4Aux.paddedCalls_eq_mul q k) P hAlt ε hP

/-- **Small-error cubic lower bound across all budgets** (LC §5.5 `small_error`, C47, C57.1):
from `TC.Lemma9Statement` and `TC.Lemma10Statement`, there are `c_* > 0` and `n₀ : ℕ` such that
for every `k, D` with `6 · 2^k ≤ D` and `n₀ ≤ 2^k` and every query tree `T` of budget `q` on
`Fin D` whose simulation error is at most `ε` for all pairs of complete Kraus families,
`c_* ≤ (max(q, 4^k) / 4^k)³ ε`. -/
theorem small_error (h9 : TC.Lemma9Statement) (h10 : TC.Lemma10Statement) :
    ∃ (c_star : ℝ) (n₀ : ℕ), 0 < c_star ∧
      ∀ (k D : ℕ) [NeZero D], 6 * 2 ^ k ≤ D → n₀ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ),
          (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
            (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
            TC.simulationError T A B hA hB ≤ ε) →
          c_star ≤ (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε := by
  obtain ⟨n₁₆, c₁₆, hc, h⟩ := goallb h9 h10
  exact ⟨c₁₆, n₁₆, hc, h⟩

/-- Two-list wrapper for `small_error`. -/
theorem small_error_of_twoList (h9 : TC.Lemma9TwoList) (h10 : TC.Lemma10TwoList) :
    ∃ (c_star : ℝ) (n₀ : ℕ), 0 < c_star ∧
      ∀ (k D : ℕ) [NeZero D], 6 * 2 ^ k ≤ D → n₀ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ),
          (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
            (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
            TC.simulationError T A B hA hB ≤ ε) →
          c_star ≤ (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε :=
  small_error (TC.lemma9Statement_of_twoList h9) (TC.lemma10Statement_of_twoList h10)

end SmallError

/-! ### The pairs bound (`TC.PairsBoundStatement`, LC C57) -/

section PairsBound

/-- **Combining a small-error bound with `TC.FixedErrorStatement`** (LC C57 steps 2–3): any
`(c_*, n_small)` with `0 < c_*` satisfying `c_* ≤ (max(q, 4^k) / 4^k)³ ε` for `n_small ≤ 2^k`
combines with `TC.FixedErrorStatement` to yield `TC.PairsBoundStatement` (with constant
`c_P = c_*^{1/3} · min(1, c_μ)` and threshold exponent `j₀ = ⌊log₂(max n_small n_μ)⌋ + 1 ≥ 1`). -/
theorem pairs_bound_of_small_and_fixed {c_star : ℝ} {n_small : ℕ} (hc_star : 0 < c_star)
    (hsmall : ∀ (k D : ℕ) [NeZero D], 6 * 2 ^ k ≤ D → n_small ≤ 2 ^ k →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
        (ε : ℝ),
        (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          TC.simulationError T A B hA hB ≤ ε) →
        c_star ≤ (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε)
    (hfix : TC.FixedErrorStatement) :
    TC.PairsBoundStatement := by
  intro μ hμ hμ'
  obtain ⟨c_μ, n_μ, hc_μ, hfix_main⟩ := hfix μ hμ hμ'
  refine ⟨LCPairsAux.pairsConst c_star c_μ, LCPairsAux.levelThreshold n_small n_μ,
    LCPairsAux.pairsConst_pos hc_star hc_μ,
    LCPairsAux.one_le_levelThreshold n_small n_μ, ?_⟩
  intro k D _ hjk hD q M _ _ T ε hε hεμ hT
  obtain ⟨hn_small, hn_μ⟩ := LCPairsAux.le_two_pow_of_levelThreshold_le hjk
  rcases lt_or_ge ε c_star with hlt | hge
  · have hcube := hsmall k D hD hn_small T ε hT
    exact LCPairsAux.small_case_le hc_star hε (query_lower_of_goallb hc_star hε hlt hcube)
  · have hq : c_μ * (4 : ℝ) ^ k < q :=
      hfix_main k D hn_μ hD T (fun A B hA hB => (hT A B hA hB).trans hεμ)
    exact LCPairsAux.large_case_le hc_star hc_μ hge hq

/-- **The pairs bound** (LC §5.5 `pairs_bound`, C57; `lower.tex` eq. `(goallb)` + `force.tex`
`sec:completion`): from `TC.Lemma9Statement`, `TC.Lemma10Statement` and `TC.FixedErrorStatement`,
for every margin `μ ∈ (0, 1/2)` there are `c_P > 0` and `j₀ ≥ 1` (`n_P = 2^{j₀}` is a power of
two) such that for every `k ≥ j₀`, `D ≥ 6 · 2^k`, and every query tree `T` of budget `q` on
`Fin D` whose error is at most `ε ∈ (0, 1/2 - μ]` for all pairs of complete Kraus families,
`c_P · 4^k / ε^{1/3} ≤ q`. -/
theorem pairs_bound (h9 : TC.Lemma9Statement) (h10 : TC.Lemma10Statement)
    (hfix : TC.FixedErrorStatement) (μ : ℝ) (hμ : 0 < μ) (hμ' : μ < 1 / 2) :
    ∃ (cP : ℝ) (j₀ : ℕ), 0 < cP ∧ 1 ≤ j₀ ∧
      ∀ (k D : ℕ) [NeZero D], j₀ ≤ k → 6 * 2 ^ k ≤ D →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ), 0 < ε → ε ≤ 1 / 2 - μ →
          (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
            (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
            TC.simulationError T A B hA hB ≤ ε) →
          cP * (4 : ℝ) ^ k / ε ^ ((1 : ℝ) / 3) ≤ q := by
  obtain ⟨c_star, n₀, hc_star, hsmall⟩ := small_error h9 h10
  exact pairs_bound_of_small_and_fixed hc_star hsmall hfix μ hμ hμ'

/-- **Interface form of the pairs bound** (master plan Part 3.5, Part 5.3, Part 5.12 `TCFinal`):
discharges `TC.PairsBoundStatement` from `TC.Lemma9Statement`, `TC.Lemma10Statement` and
`TC.FixedErrorStatement`. -/
theorem pairs_bound_of (h9 : TC.Lemma9Statement) (h10 : TC.Lemma10Statement)
    (hfix : TC.FixedErrorStatement) : TC.PairsBoundStatement :=
  pairs_bound h9 h10 hfix

/-- **Two-list wrapper for `pairs_bound_of`** (for `TCFinal`): discharges `TC.PairsBoundStatement`
directly from `TC.Lemma9TwoList`, `TC.Lemma10TwoList` and `TC.FixedErrorStatement`. -/
theorem pairs_bound_of_twoList (h9 : TC.Lemma9TwoList) (h10 : TC.Lemma10TwoList)
    (hfix : TC.FixedErrorStatement) : TC.PairsBoundStatement :=
  pairs_bound_of (TC.lemma9Statement_of_twoList h9) (TC.lemma10Statement_of_twoList h10) hfix

/-- **Unrestricted-margin pairs bound** (master plan Part 5.3 note `μ = min(δ, 1/4)`, P45 / FL-29):
for any `δ > 0` (without assuming `δ < 1/2`), setting `μ = min(δ, 1/4)` yields the pairs bound
for all `0 < ε ≤ 1/2 - δ`. -/
theorem pairs_bound_margin (h9 : TC.Lemma9Statement) (h10 : TC.Lemma10Statement)
    (hfix : TC.FixedErrorStatement) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (cP : ℝ) (j₀ : ℕ), 0 < cP ∧ 1 ≤ j₀ ∧
      ∀ (k D : ℕ) [NeZero D], j₀ ≤ k → 6 * 2 ^ k ≤ D →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ), 0 < ε → ε ≤ 1 / 2 - δ →
          (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
            (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
            TC.simulationError T A B hA hB ≤ ε) →
          cP * (4 : ℝ) ^ k / ε ^ ((1 : ℝ) / 3) ≤ q := by
  obtain ⟨cP, j₀, hcP, hj₀, hmain⟩ :=
    pairs_bound h9 h10 hfix (min δ (1 / 4)) (lt_min hδ (by norm_num))
      (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  refine ⟨cP, j₀, hcP, hj₀, fun k D _ hjk hD q M _ _ T ε hε hεδ hT =>
    hmain k D hjk hD T ε hε (hεδ.trans (by linarith [min_le_left δ (1 / 4)])) hT⟩

end PairsBound

/-! ### Family-local small-error and pairs bounds (`*_of_error`, `*_of_twoListOn`) -/

section FamilyLocal

/-- **Small-error cubic lower bound across all budgets (family-local)**: from
`TC.Lemma9StatementOn`, `TC.Lemma10StatementOn`, `TreeErrOnFam1Eq`, and `TreeErrOnFam2`. -/
theorem small_error_of_error (h9 : TC.Lemma9StatementOn) (h10 : TC.Lemma10StatementOn) :
    ∃ (c_star : ℝ) (n₀ : ℕ), 0 < c_star ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₀ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ),
          TreeErrOnFam1Eq T (TC.Sectors.std hD) ε →
          TreeErrOnFam2 T (TC.Sectors.std hD) ε →
          c_star ≤ (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε := by
  obtain ⟨n₁₆, c₁₆, hc, h⟩ := goallb_of_error h9 h10
  exact ⟨c₁₆, n₁₆, hc, h⟩

/-- Two-list family-local wrapper for `small_error_of_error`. -/
theorem small_error_of_twoListOn (h9 : TC.Lemma9TwoListOn) (h10 : TC.Lemma10TwoListOn) :
    ∃ (c_star : ℝ) (n₀ : ℕ), 0 < c_star ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₀ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ),
          TreeErrOnFam1Eq T (TC.Sectors.std hD) ε →
          TreeErrOnFam2 T (TC.Sectors.std hD) ε →
          c_star ≤ (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε :=
  small_error_of_error (TC.lemma9StatementOn_of_twoListOn h9) (TC.lemma10StatementOn_of_twoListOn h10)

/-- **The pairs bound (family-local)**: combines `TC.Lemma9StatementOn`, `TC.Lemma10StatementOn`,
and a localized fixed-error lower bound on any channel-pair predicate `PredFixed` (e.g.
`fixedBoxA`/`fixedBoxB` or `MixedPair`) to yield `cP · 4^k / ε^{1/3} ≤ q` assuming only
`TreeErrOnFam1Eq`, `TreeErrOnFam2`, and error `≤ ε` on `PredFixed`. -/
theorem pairs_bound_of_error (h9 : TC.Lemma9StatementOn) (h10 : TC.Lemma10StatementOn)
    (PredFixed : ∀ (k D : ℕ) [NeZero D], 6 * 2 ^ k ≤ D →
      Channel (Fin D) (Fin D) → Channel (Fin D) (Fin D) → Prop)
    (hfix : ∀ μ : ℝ, 0 < μ → μ < 1 / 2 → ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₀ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)),
          (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
            (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
            PredFixed k D hD
              (ICO.EmbeddingChannels.krausChannel A hA)
              (ICO.EmbeddingChannels.krausChannel B hB) →
              TC.simulationError T A B hA hB ≤ 1 / 2 - μ) →
          c * (4 : ℝ) ^ k < q)
    (μ : ℝ) (hμ : 0 < μ) (hμ' : μ < 1 / 2) :
    ∃ (cP : ℝ) (j₀ : ℕ), 0 < cP ∧ 1 ≤ j₀ ∧
      ∀ (k D : ℕ) [NeZero D], j₀ ≤ k → ∀ (hD : 6 * 2 ^ k ≤ D),
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ), 0 < ε → ε ≤ 1 / 2 - μ →
          TreeErrOnFam1Eq T (TC.Sectors.std hD) ε →
          TreeErrOnFam2 T (TC.Sectors.std hD) ε →
          (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
            (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
            PredFixed k D hD
              (ICO.EmbeddingChannels.krausChannel A hA)
              (ICO.EmbeddingChannels.krausChannel B hB) →
              TC.simulationError T A B hA hB ≤ ε) →
          cP * (4 : ℝ) ^ k / ε ^ ((1 : ℝ) / 3) ≤ q := by
  obtain ⟨c_star, n_small, hc_star, hsmall⟩ := small_error_of_error h9 h10
  obtain ⟨c_μ, n_μ, hc_μ, hfix_main⟩ := hfix μ hμ hμ'
  refine ⟨LCPairsAux.pairsConst c_star c_μ, LCPairsAux.levelThreshold n_small n_μ,
    LCPairsAux.pairsConst_pos hc_star hc_μ,
    LCPairsAux.one_le_levelThreshold n_small n_μ, ?_⟩
  intro k D _ hjk hD q M _ _ T ε hε hεμ hT1 hT2 hTfix
  obtain ⟨hn_small, hn_μ⟩ := LCPairsAux.le_two_pow_of_levelThreshold_le hjk
  rcases lt_or_ge ε c_star with hlt | hge
  · have hcube := hsmall k D hD hn_small T ε hT1 hT2
    exact LCPairsAux.small_case_le hc_star hε (query_lower_of_goallb hc_star hε hlt hcube)
  · have hq : c_μ * (4 : ℝ) ^ k < q :=
      hfix_main k D hD hn_μ T (fun A B hA hB hPred => (hTfix A B hA hB hPred).trans hεμ)
    exact LCPairsAux.large_case_le hc_star hc_μ hge hq

/-- Two-list family-local wrapper for `pairs_bound_of_error`. -/
theorem pairs_bound_of_twoListOn (h9 : TC.Lemma9TwoListOn) (h10 : TC.Lemma10TwoListOn)
    (PredFixed : ∀ (k D : ℕ) [NeZero D], 6 * 2 ^ k ≤ D →
      Channel (Fin D) (Fin D) → Channel (Fin D) (Fin D) → Prop)
    (hfix : ∀ μ : ℝ, 0 < μ → μ < 1 / 2 → ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₀ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)),
          (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
            (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
            PredFixed k D hD
              (ICO.EmbeddingChannels.krausChannel A hA)
              (ICO.EmbeddingChannels.krausChannel B hB) →
              TC.simulationError T A B hA hB ≤ 1 / 2 - μ) →
          c * (4 : ℝ) ^ k < q)
    (μ : ℝ) (hμ : 0 < μ) (hμ' : μ < 1 / 2) :
    ∃ (cP : ℝ) (j₀ : ℕ), 0 < cP ∧ 1 ≤ j₀ ∧
      ∀ (k D : ℕ) [NeZero D], j₀ ≤ k → ∀ (hD : 6 * 2 ^ k ≤ D),
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ), 0 < ε → ε ≤ 1 / 2 - μ →
          TreeErrOnFam1Eq T (TC.Sectors.std hD) ε →
          TreeErrOnFam2 T (TC.Sectors.std hD) ε →
          (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
            (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
            PredFixed k D hD
              (ICO.EmbeddingChannels.krausChannel A hA)
              (ICO.EmbeddingChannels.krausChannel B hB) →
              TC.simulationError T A B hA hB ≤ ε) →
          cP * (4 : ℝ) ^ k / ε ^ ((1 : ℝ) / 3) ≤ q :=
  pairs_bound_of_error (TC.lemma9StatementOn_of_twoListOn h9)
    (TC.lemma10StatementOn_of_twoListOn h10) PredFixed hfix μ hμ hμ'

end FamilyLocal

end

end Indefinite.LC
