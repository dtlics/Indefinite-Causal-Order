import Indefinite.UBThreeBatchTheorem
import Indefinite.UBOneA
import Indefinite.UBTree

/-!
# Upper-bound main theorems: Theorems 2 and 6 (upper halves), `ℓ` qubits, and one-`A` cost (`UBTheorems`)

Upper-bound track, wave 3 (final module of the `UB*` track).  Combines Theorem 5
(`UBThreeBatchTheorem.three_batch_exists` with `C₅ = 10⁴`), the one-`A` circuit
(`UBOneA.oneA_error`, error `≤ (25/3)(d²/N)²`), the query-tree realizations (`UBTree.exists_tree_error`,
`UBTree.exists_tree_oneA_error`), and the two-call control-measurement tree
(`UBTree.boxCalls_measureControlTree`, `UBTree.simulationError_measureControlTree`) to prove the
upper halves of Theorems 2 and 6, the `ℓ`-qubit upper bound, and the one-`A` query-cost corollary.

**Paper.**
* Section 1 (`sections/intro.tex`, `sec:results`), **Theorem 2** (`thm:simulation-summary`, upper
  half): for `d ≥ 2` and `0 < ε < 1/2`, `Q_ε(d) = O(d²/ε^{1/3})`, achieved by three batches of
  parallel calls in a fixed order; remark after Theorem 2: on `ℓ ≥ 1` qubits at fixed
  `0 < ε < 1/2`, the cost is `O(4^ℓ)`.
* Section 1.2 (`sections/intro.tex`, `sec:overview`, O1): storing `B` in ports gives
  `O(d²/√ε)` calls to `B` and one call to `A` (here via the correlated middle program of
  `UBOneA`, avoiding optimal PBT and `[li2026v1]`; UB plan D-a, FLAG-10, FLAG-18).
* Section 4 (`sections/ports.tex`, `sec:simulation`), **Theorem 5** (`thm:ub-three-batch`):
  "Taking `m = N` gives query complexity `O(d²/ε^{1/3})`."
* Section 4.4 (`sections/ports.tex`, `sec:budgets`), **Theorem 6** (`thm:separate`, upper half):
  for `d ≥ 2` and `1 ≤ M_A ≤ M_B`, an ordinary circuit with at most `M_A` calls to `A` and `M_B`
  calls to `B` achieves error `O(min{1, d²/M_A} min{1, d²/M_B}²)`.

**Plan.**  Tier C outline, Part 5.5, row `UBTheorems` (`simulation_upper_bound'` with
`C₂ = 70`, `separate_budgets_upper'` with three cases and FLAG-16, `qubits_upper'`,
`oneA_query_cost` (O1); imports `UBThreeBatchTheorem`, `UBOneA`, `UBTree`), Part 3.1 (mirrors
`TC.simulationError`, `TC.boxCalls`, `TC.ThreeBatchData`, `TC.threeBatchChannel` in `TCBase`;
re-exported in `TCFinal`), Part 3.4 (`C₅ = 10⁴`, `C₆ = 4·10⁴`, `C₂ = 70`), and resolutions R1, R2
and R27 (`OneAData` in `UBBatchSlots`).  Source plan upper-bound outline: §1.2 (T2u, Q, O1, T6,
P6), §1.4 (constants `C₅ = 10⁴`, `C₆ = 4·10⁴`, `C₂ = 70`), §2.12 ("The theorems"), §2.13 (O1),
FLAG-16, FLAG-18, and §5.2 module 31 (`UBTheorems`).

## Consumers (`TCFinal` and bridges in `QueryCost.lean`)

`TCFinal` imports `Indefinite.UBTheorems` (which transitively imports `UBThreeBatchTheorem` and
`UBTree`) and re-exports:
* `TC.three_batch_simulation' := UB.three_batch_simulation'` (`UBThreeBatchTheorem`);
* `TC.exists_tree := UB.exists_tree` (`UBTree`);
* `TC.simulation_upper_bound' := UB.simulation_upper_bound'`;
* `TC.separate_budgets_upper' := UB.separate_budgets_upper'`;
* `TC.qubits_upper' := UB.qubits_upper'`.

Each primed statement is byte-for-byte the frozen statement of `Indefinite/QueryCost.lean` with
`TC.simulationError` and `TC.boxCalls` (definitionally equal to the frozen definitions).

## Deviations from the UB plan (module 31) and edge cases

1. By master plan resolution R2, `simulationError` lives in `TCBase` (`TC.simulationError`) rather
   than being redefined here.
2. By master plan resolution R27 (see `UBOneA` docstring), `oneACircuit : OneAData d (N' + 1)` is
   packaged here from `UBOneA`'s `oneAEnc`, `oneAMid`, `oneADec`, with
   `oneAChannel (oneACircuit d N') = oneACircuitChannel d N'` by `rfl`.
3. `exists_oneA_tree`, `exists_three_batch_tree`, `simulation_upper_bound_explicit` and
   `oneA_query_cost` drop the unused hypothesis `2 ≤ d` (and `oneA_query_cost` drops `ε < 1/2`),
   requiring only `[NeZero d]` and `0 < ε` (matching `UBThreeBatchTheorem` and `UBOneA`).  The
   primed mirrors `simulation_upper_bound'`, `separate_budgets_upper'` and `qubits_upper'` retain
   the exact hypotheses of the frozen statements in `Indefinite/QueryCost.lean`.

## Contents

* Tree realizations: `oneACircuit`, `oneAChannel_oneACircuit`, `exists_oneA_tree`,
  `exists_three_batch_tree`.
* Theorem 2 upper half and `ℓ`-qubit corollary: `UBTheoremsAux.equalBatchN`,
  `UBTheoremsAux.equal_batch_param`, `simulation_upper_bound_explicit`,
  **`simulation_upper_bound'`** (`C₂ = 70`), **`qubits_upper'`**.
* Theorem 6 upper half: `UBTheoremsAux.separate_budgets_case1`,
  `UBTheoremsAux.separate_budgets_case2`, `UBTheoremsAux.separate_budgets_case3`,
  **`separate_budgets_upper'`** (`C₆ = 4·10⁴`).
* One-`A` query-cost corollary (O1): `UBTheoremsAux.oneA_ceil_pos`,
  `UBTheoremsAux.oneA_ceil_error_le`, **`oneA_query_cost`**.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite.UB
noncomputable section

/-! ### Tree realizations of the three-batch and one-`A` circuits -/

/-- The one-`A` circuit of `UBOneA` packaged as a `OneAData d (N' + 1)` (master plan R27; UB plan
§2.10, module 28 `oneACircuit`). -/
def oneACircuit (d N' : ℕ) [NeZero d] : OneAData d (N' + 1) where
  W₁ := OneW1 d N'
  W₂ := OneAWork2 d N'
  enc := oneAEnc d N'
  mid := oneAMid d N'
  dec := oneADec d N'

/-- `oneAChannel` of `oneACircuit d N'` is definitionally `oneACircuitChannel d N'`. -/
theorem oneAChannel_oneACircuit (d N' : ℕ) [NeZero d] {I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    oneAChannel (oneACircuit d N') A B hA hB = oneACircuitChannel d N' A B hA hB :=
  rfl

/-- **Tree realization of the one-`A` circuit** (UB plan L9 + TR1): for every `d ≥ 1` and `N ≥ 1`,
there is an ordinary circuit of budget `N + 1` calling `A` at most once and `B` at most `N` times
on every path, with simulation error at most `(25/3)(d²/N)²` for all channel pairs `(A, B)`. -/
theorem exists_oneA_tree (d N : ℕ) [NeZero d] (hN : 1 ≤ N) :
    ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M)
      (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) (N + 1) (Fin 2 × Fin d)),
      TC.boxCalls false tree ≤ 1 ∧ TC.boxCalls true tree ≤ N ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        TC.simulationError tree A B hA hB ≤ 25 / 3 * ((d : ℝ) ^ 2 / N) ^ 2 := by
  cases N with
  | zero => omega
  | succ N' =>
    obtain ⟨M, hM, hM', tree, hA, hB, herr⟩ := exists_tree_oneA_error (oneACircuit d N')
    refine ⟨M, hM, hM', tree, hA, hB, fun A B hA' hB' => ?_⟩
    rw [herr A B hA' hB', oneAChannel_oneACircuit]
    simpa only [Nat.cast_succ] using oneA_error d N' A B hA' hB'

/-- **Tree realization of Theorem 5** (UB plan T5 + TR): for every `d ≥ 1` and `d² ≤ m ≤ N`, there
is an ordinary circuit of budget `2m + N` calling `A` at most `2m` times and `B` at most `N` times
on every path, with simulation error at most `10⁴ (d²/m)(d²/N)²` for all channel pairs `(A, B)`. -/
theorem exists_three_batch_tree (d m N : ℕ) [NeZero d] (hm : d ^ 2 ≤ m) (hmN : m ≤ N) :
    ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M)
      (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) (2 * m + N) (Fin 2 × Fin d)),
      TC.boxCalls false tree ≤ 2 * m ∧ TC.boxCalls true tree ≤ N ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        TC.simulationError tree A B hA hB ≤
          10 ^ 4 * ((d : ℝ) ^ 2 / m) * ((d : ℝ) ^ 2 / N) ^ 2 := by
  obtain ⟨circ, hcirc⟩ := three_batch_exists d m N hm hmN
  obtain ⟨M, hM, hM', tree, hA, hB, herr⟩ := exists_tree_error circ
  exact ⟨M, hM, hM', tree, hA, hB, fun A B hA' hB' => by
    rw [herr A B hA' hB']; exact hcirc A B hA' hB'⟩

/-! ### Theorem 2 (upper half) and `ℓ`-qubit corollary -/

namespace UBTheoremsAux

/-- Equal batch size `m = N = ⌈d² (10⁴/ε)^{1/3}⌉₊` for Theorem 2, upper half
(UB plan §2.12 T2u). -/
def equalBatchN (d : ℕ) (ε : ℝ) : ℕ :=
  ⌈(d : ℝ) ^ 2 * ((10 ^ 4 : ℝ) / ε) ^ ((1 : ℝ) / 3)⌉₊

/-- **Parameter inequalities for Theorem 2, upper half** (UB plan §2.12 T2u): for `m = equalBatchN d ε`
with `d ≥ 1` and `0 < ε < 1/2`, we have `d² ≤ m`, error bound `10⁴ (d²/m)³ ≤ ε`, and total calls
`3m ≤ 70 d² / ε^{1/3}`.

Proof sketch.
1. `1 ≤ (10⁴ / ε)^{1/3}` since `0 < ε < 1/2` gives `1 ≤ 10⁴ / ε` (`Real.one_le_rpow`).  Hence
   `((d^2 : ℕ) : ℝ) = (d : ℝ)^2 ≤ (d : ℝ)^2 * (10⁴/ε)^{1/3} ≤ (m : ℝ)` (`Nat.le_ceil`), giving
   `d^2 ≤ m` (`Nat.cast_le`).
2. From `(d : ℝ)^2 * (10⁴/ε)^{1/3} ≤ m` and `0 < m`, divide to get
   `(d : ℝ)^2 / m ≤ ((10⁴/ε)^{1/3})⁻¹`, raise to the 3rd power (`pow_le_pow_left₀`), use
   `((x : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = x` for `0 ≤ x` (`← Real.rpow_natCast`, `← Real.rpow_mul`),
   and multiply by `10^4` to obtain `10^4 * ((d : ℝ)^2 / m) * ((d : ℝ)^2 / m)^2 ≤ ε`.
3. By `Nat.ceil_lt_add_one` (for `0 ≤ x`), `(m : ℝ) ≤ (d : ℝ)^2 * (10⁴/ε)^{1/3} + 1`.  Split
   `(10⁴/ε)^{1/3} = (10⁴)^{1/3} / ε^{1/3}` (`Real.div_rpow`) and bound `(10⁴)^{1/3} ≤ 21.55`
   from `10^4 ≤ 21.55^3` (`Real.rpow_le_rpow` with `1/3`, `Real.rpow_natCast` / `Real.rpow_mul`).
   Since `1 ≤ (d : ℝ)^2` and `ε^{1/3} ≤ 1` (`Real.rpow_le_one`), `1 ≤ (d : ℝ)^2 / ε^{1/3}`.
   Thus `((2 * m + m : ℕ) : ℝ) = 3 * m ≤ (3 * 21.55 + 3) * (d : ℝ)^2 / ε^{1/3} ≤ 70 * (d : ℝ)^2 / ε^{1/3}`. -/
theorem equal_batch_param (d : ℕ) [NeZero d] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    d ^ 2 ≤ equalBatchN d ε ∧
    10 ^ 4 * ((d : ℝ) ^ 2 / (equalBatchN d ε : ℝ)) *
        ((d : ℝ) ^ 2 / (equalBatchN d ε : ℝ)) ^ 2 ≤ ε ∧
    ((2 * equalBatchN d ε + equalBatchN d ε : ℕ) : ℝ) ≤
        70 * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) := by
  set m := equalBatchN d ε
  set r := ((10 ^ 4 : ℝ) / ε) ^ ((1 : ℝ) / 3)
  set x := (d : ℝ) ^ 2 * r
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hr_pos : 0 < r := by positivity
  have hx_nonneg : 0 ≤ x := by positivity
  have hm_ge_x : x ≤ (m : ℝ) := Nat.le_ceil x
  have h1_le_div : (1 : ℝ) ≤ (10 ^ 4 : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    linarith
  have h1_le_r : (1 : ℝ) ≤ r := Real.one_le_rpow h1_le_div (by norm_num)
  have hd2_le_m : d ^ 2 ≤ m := by
    have : ((d ^ 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
      push_cast
      nlinarith [sq_nonneg (d : ℝ)]
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < m := by
    have : 0 < x := by positivity
    linarith
  have hr_cube : r ^ 3 = (10 ^ 4 : ℝ) / ε := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hfrac : (d : ℝ) ^ 2 / (m : ℝ) ≤ r⁻¹ := by
    rw [div_le_iff₀ hm_pos, inv_mul_eq_div, le_div_iff₀ hr_pos]
    exact hm_ge_x
  have herr : 10 ^ 4 * ((d : ℝ) ^ 2 / (m : ℝ)) * ((d : ℝ) ^ 2 / (m : ℝ)) ^ 2 ≤ ε := by
    have hpow : ((d : ℝ) ^ 2 / (m : ℝ)) ^ 3 ≤ (r⁻¹) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hfrac 3
    have hr_inv_cube : (r⁻¹) ^ 3 = ε / 10 ^ 4 := by
      rw [inv_pow, hr_cube, inv_div]
    rw [hr_inv_cube] at hpow
    calc 10 ^ 4 * ((d : ℝ) ^ 2 / (m : ℝ)) * ((d : ℝ) ^ 2 / (m : ℝ)) ^ 2
        = 10 ^ 4 * ((d : ℝ) ^ 2 / (m : ℝ)) ^ 3 := by ring
      _ ≤ 10 ^ 4 * (ε / 10 ^ 4) := by nlinarith
      _ = ε := by ring
  have hq : ((2 * m + m : ℕ) : ℝ) ≤ 70 * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) := by
    have hεr_pos : 0 < ε ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hε0 _
    have hεr_le1 : ε ^ ((1 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one hε0.le (by linarith) (by norm_num)
    have h10_le : (10 ^ 4 : ℝ) ^ ((1 : ℝ) / 3) ≤ 21.55 := by
      calc (10 ^ 4 : ℝ) ^ ((1 : ℝ) / 3)
          ≤ ((21.55 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = 21.55 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
    have hr_eq : r = (10 ^ 4 : ℝ) ^ ((1 : ℝ) / 3) / ε ^ ((1 : ℝ) / 3) :=
      Real.div_rpow (by norm_num) hε0.le _
    have hr_le : r ≤ 21.55 / ε ^ ((1 : ℝ) / 3) := by
      rw [hr_eq]
      exact div_le_div_of_nonneg_right h10_le hεr_pos.le
    have hx_le : x ≤ 21.55 * ((d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3)) := by
      calc x = (d : ℝ) ^ 2 * r := rfl
        _ ≤ (d : ℝ) ^ 2 * (21.55 / ε ^ ((1 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left hr_le (sq_nonneg _)
        _ = 21.55 * ((d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3)) := by ring
    have hd2_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have ht_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) := by
      rw [le_div_iff₀ hεr_pos]
      linarith
    have hm_lt : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nonneg
    have hgoal : 70 * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) =
        70 * ((d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3)) := by ring
    push_cast
    rw [hgoal]
    linarith
  exact ⟨hd2_le_m, herr, hq⟩

end UBTheoremsAux

/-- **Theorem 2, upper half, with explicit constant `C₂ = 70`** (UB plan §1.4, §2.12 T2u): for
every `d ≥ 1` and `0 < ε < 1/2`, a three-batch circuit realized as a query tree with budget
`q ≤ 70 d² / ε^{1/3}` simulates `SW[A,B]` within error `ε` for all pairs `(A, B)`. -/
theorem simulation_upper_bound_explicit (d : ℕ) [NeZero d] (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (q : ℕ) (M : Type) (_ : Fintype M) (_ : DecidableEq M)
      (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
      (q : ℝ) ≤ 70 * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        TC.simulationError tree A B hA hB ≤ ε := by
  obtain ⟨hm, herr, hq⟩ := UBTheoremsAux.equal_batch_param d hε0 hε1
  obtain ⟨M, hM, hM', tree, _, _, htree⟩ :=
    exists_three_batch_tree d (UBTheoremsAux.equalBatchN d ε) (UBTheoremsAux.equalBatchN d ε) hm le_rfl
  exact ⟨2 * UBTheoremsAux.equalBatchN d ε + UBTheoremsAux.equalBatchN d ε,
    M, hM, hM', tree, hq, fun A B hA hB => (htree A B hA hB).trans herr⟩

/-- **Theorem 2, upper bound** (Section 1 `thm:simulation-summary`, UB plan §1.2 T2u and module 31
`simulation_upper_bound'`): mirror of the frozen `Indefinite.simulation_upper_bound` with
`TC.simulationError`, witnessed by `C = 70`. -/
theorem simulation_upper_bound' :
    ∃ C : ℝ, ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ (q : ℕ) (M : Type) (_ : Fintype M) (_ : DecidableEq M)
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
        (q : ℝ) ≤ C * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ∧
        ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          TC.simulationError tree A B hA hB ≤ ε :=
  ⟨70, fun d _ _ ε hε0 hε1 => simulation_upper_bound_explicit d ε hε0 hε1⟩

/-- **`ℓ` qubits, upper half** (Section 1 remark after Theorem 2, UB plan §1.2 Q and module 31
`qubits_upper'`): mirror of the first conjunct of the frozen `Indefinite.qubits_query_cost` with
`TC.simulationError`, witnessed by `C = 70 / ε^{1/3}`. -/
theorem qubits_upper' (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ C : ℝ, ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∃ (q : ℕ) (M : Type) (_ : Fintype M) (_ : DecidableEq M)
        (tree : ICO.BudgetQueryTree.Tree (Fin (2 ^ ℓ) × M) (Fin 2 × Fin (2 ^ ℓ)) q
          (Fin 2 × Fin (2 ^ ℓ))),
        (q : ℝ) ≤ C * 4 ^ ℓ ∧
        ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (A : I → CMatrix (Fin (2 ^ ℓ))) (B : J → CMatrix (Fin (2 ^ ℓ)))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          TC.simulationError tree A B hA hB ≤ ε := by
  obtain ⟨C, hC⟩ := simulation_upper_bound'
  refine ⟨C / ε ^ ((1 : ℝ) / 3), fun ℓ hℓ => ?_⟩
  have hd : 2 ≤ 2 ^ ℓ := Nat.le_self_pow (by omega) 2
  obtain ⟨q, M, hM, hM', tree, hq, herr⟩ := hC (2 ^ ℓ) hd ε hε0 hε1
  have h4 : ((2 ^ ℓ : ℕ) : ℝ) ^ 2 = 4 ^ ℓ := by
    push_cast
    rw [← pow_mul, mul_comm ℓ 2, pow_mul]
    norm_num
  refine ⟨q, M, hM, hM', tree, ?_, herr⟩
  rw [h4] at hq
  rw [div_mul_eq_mul_div]
  exact hq

/-! ### Theorem 6: separate budgets (upper half) -/

namespace UBTheoremsAux

/-- **Theorem 6, upper half, case 1** (`M_B < d²`; UB plan §2.12 T6 case 1): both minima equal `1`,
and `measureControlTree d` (`q = 2`, memory `Fin 2`) uses at most `1` call to each box with error
at most `1/2 ≤ 4·10⁴`.

Proof sketch.  Take `q = 2`, `M = Fin 2`, `tree = measureControlTree d`.  The call bounds follow
from `boxCalls_measureControlTree`, `hMA` and `hAB`.  Since `1 ≤ MA ≤ MB < d^2`, we have
`1 ≤ (d : ℝ)^2 / MA` and `1 ≤ (d : ℝ)^2 / MB`, so both `min 1 _` equal `1`; conclude with
`simulationError_measureControlTree` and `1 / 2 ≤ 4 * 10^4`. -/
theorem separate_budgets_case1 (d MA MB : ℕ) [NeZero d] (hMA : 1 ≤ MA) (hAB : MA ≤ MB)
    (hMB : MB < d ^ 2) :
    ∃ (q : ℕ) (M : Type) (_ : Fintype M) (_ : DecidableEq M)
      (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
      TC.boxCalls false tree ≤ MA ∧ TC.boxCalls true tree ≤ MB ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        TC.simulationError tree A B hA hB ≤
          4 * 10 ^ 4 * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 := by
  refine ⟨2, Fin 2, inferInstance, inferInstance, measureControlTree d,
    (boxCalls_measureControlTree false d).trans hMA,
    (boxCalls_measureControlTree true d).trans (hMA.trans hAB),
    fun A B hA hB => ?_⟩
  have hMA_pos : (0 : ℝ) < MA := Nat.cast_pos.mpr (by omega)
  have hMB_pos : (0 : ℝ) < MB := Nat.cast_pos.mpr (by omega)
  have hMA_le : (MA : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast (by omega : MA ≤ d ^ 2)
  have hMB_le : (MB : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast (by omega : MB ≤ d ^ 2)
  have hminA : min (1 : ℝ) ((d : ℝ) ^ 2 / MA) = 1 :=
    min_eq_left ((one_le_div hMA_pos).mpr hMA_le)
  have hminB : min (1 : ℝ) ((d : ℝ) ^ 2 / MB) = 1 :=
    min_eq_left ((one_le_div hMB_pos).mpr hMB_le)
  rw [hminA, hminB]
  linarith [simulationError_measureControlTree A B hA hB]

/-- **Theorem 6, upper half, case 2** (`M_A ≥ 2d²`, `M_A ≤ M_B`; UB plan §2.12 T6 case 2, FLAG-16):
the three-batch circuit with `m = M_A / 2` and `N = M_B` satisfies `d² ≤ m ≤ N`, `2m ≤ M_A`, and
`d²/m ≤ 4 d²/M_A`, giving error at most `4·10⁴ (d²/M_A)(d²/M_B)²`.

Proof sketch.  Set `m := MA / 2`.  Since `1 ≤ d^2` (`NeZero.pos d`) and `2 * d^2 ≤ MA ≤ MB`,
`omega` gives `d^2 ≤ m`, `m ≤ MB`, `2 * m ≤ MA`, `MA ≤ 4 * m`, `d^2 ≤ MA`, and `d^2 ≤ MB`.
Apply `exists_three_batch_tree d m MB` to get a tree of budget `2 * m + MB` with `boxCalls false ≤
2 * m ≤ MA`, `boxCalls true ≤ MB`, and error `≤ 10^4 * ((d : ℝ)^2 / m) * ((d : ℝ)^2 / MB)^2`.
From `MA ≤ 4 * m` and `0 < m, MA`, `(d : ℝ)^2 / m ≤ 4 * ((d : ℝ)^2 / MA)`.  Since `(d : ℝ)^2 / MA
≤ 1` and `(d : ℝ)^2 / MB ≤ 1`, both `min 1 _` simplify to the fractions; multiply through. -/
theorem separate_budgets_case2 (d MA MB : ℕ) [NeZero d] (hMA : 2 * d ^ 2 ≤ MA) (hAB : MA ≤ MB) :
    ∃ (q : ℕ) (M : Type) (_ : Fintype M) (_ : DecidableEq M)
      (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
      TC.boxCalls false tree ≤ MA ∧ TC.boxCalls true tree ≤ MB ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        TC.simulationError tree A B hA hB ≤
          4 * 10 ^ 4 * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 := by
  set m := MA / 2
  have hd2_pos : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d (Nat.pos_of_ne_zero (NeZero.ne d))
  have hm : d ^ 2 ≤ m := by omega
  have hmMB : m ≤ MB := by omega
  have h2m : 2 * m ≤ MA := by omega
  have hMA4m : MA ≤ 4 * m := by omega
  have hd2MA : d ^ 2 ≤ MA := by omega
  have hd2MB : d ^ 2 ≤ MB := by omega
  obtain ⟨M, hM, hM', tree, hA, hB, herr⟩ := exists_three_batch_tree d m MB hm hmMB
  refine ⟨2 * m + MB, M, hM, hM', tree, hA.trans h2m, hB, fun A B hA' hB' => ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hMA_pos : (0 : ℝ) < MA := Nat.cast_pos.mpr (by omega)
  have hMB_pos : (0 : ℝ) < MB := Nat.cast_pos.mpr (by omega)
  have hminA : min (1 : ℝ) ((d : ℝ) ^ 2 / MA) = (d : ℝ) ^ 2 / MA :=
    min_eq_right ((div_le_one hMA_pos).mpr (by exact_mod_cast hd2MA))
  have hminB : min (1 : ℝ) ((d : ℝ) ^ 2 / MB) = (d : ℝ) ^ 2 / MB :=
    min_eq_right ((div_le_one hMB_pos).mpr (by exact_mod_cast hd2MB))
  have hMA4m' : (MA : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hMA4m
  have hfrac : (d : ℝ) ^ 2 / (m : ℝ) ≤ 4 * ((d : ℝ) ^ 2 / (MA : ℝ)) := by
    rw [show 4 * ((d : ℝ) ^ 2 / (MA : ℝ)) = 4 * (d : ℝ) ^ 2 / (MA : ℝ) by ring,
      div_le_div_iff₀ hm_pos hMA_pos]
    nlinarith [sq_nonneg (d : ℝ)]
  rw [hminA, hminB]
  calc TC.simulationError tree A B hA' hB'
      ≤ 10 ^ 4 * ((d : ℝ) ^ 2 / m) * ((d : ℝ) ^ 2 / MB) ^ 2 := herr A B hA' hB'
    _ ≤ 10 ^ 4 * (4 * ((d : ℝ) ^ 2 / MA)) * ((d : ℝ) ^ 2 / MB) ^ 2 := by
        have hsq : 0 ≤ ((d : ℝ) ^ 2 / (MB : ℝ)) ^ 2 := sq_nonneg _
        nlinarith
    _ = 4 * 10 ^ 4 * ((d : ℝ) ^ 2 / MA) * ((d : ℝ) ^ 2 / MB) ^ 2 := by ring

/-- **Theorem 6, upper half, case 3** (`M_B ≥ d²` and `1 ≤ M_A < 2d²`; UB plan §2.12 T6 case 3):
the one-`A` circuit with `N = M_B` uses at most `1 ≤ M_A` call to `A` and `M_B` calls to `B`, with
error `(25/3)(d²/M_B)² ≤ (50/3) min{1, d²/M_A} min{1, d²/M_B}² ≤ 4·10⁴ min{1, d²/M_A} min{1, d²/M_B}²`.

Proof sketch.  Since `1 ≤ d^2 ≤ MB`, `exists_oneA_tree d MB` gives a tree of budget `MB + 1` with
`boxCalls false ≤ 1 ≤ MA`, `boxCalls true ≤ MB`, and error `≤ (25/3) * ((d : ℝ)^2 / MB)^2`.  From
`1 ≤ MA < 2 * d^2`, `1 / 2 ≤ (d : ℝ)^2 / MA`, hence `1 / 2 ≤ min 1 ((d : ℝ)^2 / MA)`.  From
`d^2 ≤ MB`, `min 1 ((d : ℝ)^2 / MB) = (d : ℝ)^2 / MB`.  Then
`(25/3) * x^2 = (50/3) * (1/2) * x^2 ≤ (4 * 10^4) * min 1 ((d : ℝ)^2 / MA) * x^2`. -/
theorem separate_budgets_case3 (d MA MB : ℕ) [NeZero d] (hMA1 : 1 ≤ MA) (hMA : MA < 2 * d ^ 2)
    (hMB : d ^ 2 ≤ MB) :
    ∃ (q : ℕ) (M : Type) (_ : Fintype M) (_ : DecidableEq M)
      (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
      TC.boxCalls false tree ≤ MA ∧ TC.boxCalls true tree ≤ MB ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        TC.simulationError tree A B hA hB ≤
          4 * 10 ^ 4 * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 := by
  have hd2_pos : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d (Nat.pos_of_ne_zero (NeZero.ne d))
  have hMB1 : 1 ≤ MB := by omega
  obtain ⟨M, hM, hM', tree, hA, hB, herr⟩ := exists_oneA_tree d MB hMB1
  refine ⟨MB + 1, M, hM, hM', tree, hA.trans hMA1, hB, fun A B hA' hB' => ?_⟩
  have hMA_pos : (0 : ℝ) < MA := Nat.cast_pos.mpr (by omega)
  have hMB_pos : (0 : ℝ) < MB := Nat.cast_pos.mpr (by omega)
  have hhalf_le : (1 : ℝ) / 2 ≤ (d : ℝ) ^ 2 / MA := by
    rw [div_le_div_iff₀ (by norm_num) hMA_pos]
    have : (MA : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by exact_mod_cast hMA.le
    linarith
  have hhalf_min : (1 : ℝ) / 2 ≤ min (1 : ℝ) ((d : ℝ) ^ 2 / MA) :=
    le_min (by norm_num) hhalf_le
  have hminB : min (1 : ℝ) ((d : ℝ) ^ 2 / MB) = (d : ℝ) ^ 2 / MB :=
    min_eq_right ((div_le_one hMB_pos).mpr (by exact_mod_cast hMB))
  rw [hminB]
  calc TC.simulationError tree A B hA' hB'
      ≤ 25 / 3 * ((d : ℝ) ^ 2 / MB) ^ 2 := herr A B hA' hB'
    _ ≤ 4 * 10 ^ 4 * min 1 ((d : ℝ) ^ 2 / MA) * ((d : ℝ) ^ 2 / MB) ^ 2 := by
        have hsq : 0 ≤ ((d : ℝ) ^ 2 / (MB : ℝ)) ^ 2 := sq_nonneg _
        nlinarith

end UBTheoremsAux

/-- **Theorem 6, upper bound** (Section 4.4 `thm:separate`, UB plan §1.2 T6, §2.12 T6 and module 31
`separate_budgets_upper'`): mirror of the frozen `Indefinite.separate_budgets_upper` with
`TC.boxCalls` and `TC.simulationError`, witnessed by `C₆ = 4·10⁴`. -/
theorem separate_budgets_upper' :
    ∃ C : ℝ, ∀ (d MA MB : ℕ) [NeZero d], 2 ≤ d → 1 ≤ MA → MA ≤ MB →
      ∃ (q : ℕ) (M : Type) (_ : Fintype M) (_ : DecidableEq M)
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
        TC.boxCalls false tree ≤ MA ∧ TC.boxCalls true tree ≤ MB ∧
        ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          TC.simulationError tree A B hA hB ≤
            C * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 := by
  refine ⟨4 * 10 ^ 4, fun d MA MB _ _ hMA hAB => ?_⟩
  by_cases hMB : MB < d ^ 2
  · exact UBTheoremsAux.separate_budgets_case1 d MA MB hMA hAB hMB
  · by_cases hMA2 : 2 * d ^ 2 ≤ MA
    · exact UBTheoremsAux.separate_budgets_case2 d MA MB hMA2 hAB
    · exact UBTheoremsAux.separate_budgets_case3 d MA MB hMA (by omega) (by omega)

/-! ### One-`A` query-cost corollary (Section 1.2, O1) -/

namespace UBTheoremsAux

/-- `⌈d² √(25/(3ε))⌉₊ ≥ 1` for every `d ≥ 1` and `ε > 0`. -/
theorem oneA_ceil_pos (d : ℕ) [NeZero d] {ε : ℝ} (hε0 : 0 < ε) :
    1 ≤ ⌈(d : ℝ) ^ 2 * Real.sqrt (25 / (3 * ε))⌉₊ := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  exact Nat.ceil_pos.mpr (by positivity)

/-- Choosing `N = ⌈d² √(25/(3ε))⌉₊` makes `(25/3)(d²/N)² ≤ ε` for every `d ≥ 1` and `ε > 0`.

Proof sketch.  Set `N := ⌈(d : ℝ)^2 * Real.sqrt (25 / (3 * ε))⌉₊`.  By `Nat.le_ceil`,
`(d : ℝ)^2 * Real.sqrt (25 / (3 * ε)) ≤ (N : ℝ)` with `0 < (N : ℝ)` (`oneA_ceil_pos`).  Hence
`(d : ℝ)^2 / N ≤ 1 / Real.sqrt (25 / (3 * ε))`.  Square both sides (`pow_le_pow_left₀`), simplify
`(Real.sqrt (25 / (3 * ε)))^2 = 25 / (3 * ε)` (`Real.sq_sqrt`), and multiply by `25 / 3`. -/
theorem oneA_ceil_error_le (d : ℕ) [NeZero d] {ε : ℝ} (hε0 : 0 < ε) :
    25 / 3 * ((d : ℝ) ^ 2 / (⌈(d : ℝ) ^ 2 * Real.sqrt (25 / (3 * ε))⌉₊ : ℝ)) ^ 2 ≤ ε := by
  set s := Real.sqrt (25 / (3 * ε))
  set N := ⌈(d : ℝ) ^ 2 * s⌉₊
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (oneA_ceil_pos d hε0)
  have hle : (d : ℝ) ^ 2 * s ≤ (N : ℝ) := Nat.le_ceil _
  have hfrac : (d : ℝ) ^ 2 / (N : ℝ) ≤ s⁻¹ := by
    rw [div_le_iff₀ hN_pos, inv_mul_eq_div, le_div_iff₀ hs_pos]
    exact hle
  have hsq : ((d : ℝ) ^ 2 / (N : ℝ)) ^ 2 ≤ (s⁻¹) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hfrac 2
  have hs_sq : s ^ 2 = 25 / (3 * ε) := Real.sq_sqrt (by positivity)
  rw [inv_pow, hs_sq, inv_div] at hsq
  calc 25 / 3 * ((d : ℝ) ^ 2 / (N : ℝ)) ^ 2
      ≤ 25 / 3 * (3 * ε / 25) := by nlinarith
    _ = ε := by ring

end UBTheoremsAux

/-- **One-`A` query cost** (Introduction §1.2, UB plan §1.2 O1, §2.13, FLAG-18 and module 31
`oneA_query_cost`): for every `d ≥ 1` and `ε > 0`, an ordinary circuit of budget
`⌈d² √(25/(3ε))⌉₊ + 1` using at most `1` call to `A` and at most `⌈d² √(25/(3ε))⌉₊` calls to `B`
simulates `SW[A,B]` within error `ε` for every pair of channels `(A, B)`. -/
theorem oneA_query_cost (d : ℕ) [NeZero d] (ε : ℝ) (hε0 : 0 < ε) :
    ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M)
      (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d)
        (⌈(d : ℝ) ^ 2 * Real.sqrt (25 / (3 * ε))⌉₊ + 1) (Fin 2 × Fin d)),
      TC.boxCalls false tree ≤ 1 ∧
      TC.boxCalls true tree ≤ ⌈(d : ℝ) ^ 2 * Real.sqrt (25 / (3 * ε))⌉₊ ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        TC.simulationError tree A B hA hB ≤ ε := by
  obtain ⟨M, hM, hM', tree, hA, hB, herr⟩ :=
    exists_oneA_tree d ⌈(d : ℝ) ^ 2 * Real.sqrt (25 / (3 * ε))⌉₊
      (UBTheoremsAux.oneA_ceil_pos d hε0)
  exact ⟨M, hM, hM', tree, hA, hB, fun A B hA' hB' =>
    (herr A B hA' hB').trans (UBTheoremsAux.oneA_ceil_error_le d hε0)⟩

end
end Indefinite.UB
