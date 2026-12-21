import Indefinite.UBTheorems
import Indefinite.UBCrossing
import Indefinite.LCMain
import Indefinite.LCPairs
import Indefinite.LCLemma4
import Indefinite.LAppSeparate
import Indefinite.LAppSeparateLarge
import Indefinite.LAppLemma9
import Indefinite.LAppLemma10
import Indefinite.LAppFixedBound
import Indefinite.PBTPortBound
import Indefinite.PBTTwoSided
import Indefinite.TCLowerProps

/-!
# Final Tier C collector: discharged interfaces, primed theorems, and Lemmas 4, 9, 10, 11 (`TCFinal`)

Final assembly module of Tier C (Tier C outline Part 3.1 item 3, Part 3.5, Part 3.6,
Part 5.1 row `TCFinal`, and Part 5.12).  It imports the 13 end-of-chain Tier C modules (and never
imports `Indefinite.QueryCost`) and provides:

1. **Discharged interface `Prop`s** (master plan Parts 3.5 and 5.12):
   * `portBound : LApp.PortBound` (`PBTPortBound`);
   * `portBoundTwoSided : LApp.PortBoundTwoSided` (`PBTTwoSided`);
   * `lemma9TwoList : Lemma9TwoList` (`LAppLemma9`, from `portBound`);
   * `lemma10TwoList : Lemma10TwoList` (`LAppLemma10`);
   * `fixedError : FixedErrorStatement` (`LAppFixedBound`, from `portBound`, `portBoundTwoSided`);
   * `pairsBound : PairsBoundStatement` (`LCPairs`, from `lemma9`, `lemma10`, `fixedError`);
   * `separateLarge : SeparateLargeStatement` (`LAppSeparateLarge`, from `lemma9TwoList`,
     `lemma10TwoList`).
2. **The four non-frozen lemmas** (master plan Part 3.6):
   * `lemma4` — Lemma 4 (`lem:backward`, Section 3 `sections/lower.tex`, C15 form; `LCLemma4`);
   * `lemma9` — Lemma 9 (`lem:locations`, Appendix B `sections/force.tex`, equal-budget form);
   * `lemma10` — Lemma 10 (`lem:adaptive`, Appendix B `sections/force.tex`, equal-budget form);
   * `lemma11` — Lemma 11 (`lem:upper-crossing`, Appendix G.3 `sections/decoder.tex`; `UBCrossing`).
3. **The primed mirrors of the frozen theorems** of `Indefinite/QueryCost.lean` (master plan
   Part 3.1 item 3), using the `TC` mirrors from `TCBase` (`boxCalls`, `simulationError`,
   `ThreeBatchData`, `threeBatchChannel`):
   * Theorem 2 (`thm:simulation-summary`, Section 1 `sections/intro.tex`):
     `simulation_upper_bound'`, `simulation_lower_bound'`, `simulation_lower_bound_plus'`;
   * `ℓ` qubits (Section 1 `sections/intro.tex`, remark after Theorem 2):
     `qubits_upper'`, `qubits_lower'`;
   * Theorem 5 (`thm:ub-three-batch`, Section 4 `sections/ports.tex`):
     `three_batch_simulation'`, `exists_tree`;
   * Theorem 6 (`thm:separate`, Section 4.4 `sections/ports.tex` and Appendix F
     `sections/unequal.tex`):
     `separate_budgets_upper'`, `separate_budgets_lower'`.

(`piKraus_complete` and `batchKraus_complete` are already proved in `Indefinite.TCBase`, which is
transitively imported here.)

## Deviations recorded in master plan Part 3.6

* `lemma4` takes errors over all complete Kraus families on `Fin D` (rather than mixtures of
  unitaries on `6n` levels), uses explicit Gram-form families inside `CenteredTestInstance`, and
  records `P.Implements T` so `goallb` connects `P` back to `T`.
* `lemma11` proves the slightly stronger inequality `(d² - 1) / m ≤ a_A` in part (ii) (FLAG-11).
* `lemma9` and `lemma10` are the paper's equal-budget statements (`Lemma9Statement`,
  `Lemma10Statement`), specialized from the two-list forms `lemma9TwoList` and `lemma10TwoList`
  (`LApp.lemma9'` and `LApp.lemma10'` remain in `LAppLemma9` and `LAppLemma10`).

## Consumer

`Indefinite/QueryCost.lean` imports `Indefinite.TCFinal`. Its bridge proofs use the
definitional equality of each mirror with the corresponding definition in `QueryCost`.
The theorems in this module combine the estimates proved in the modules listed above.

-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite.TC

/-! ### Discharged interface `Prop`s (master plan Parts 3.5 and 5.12) -/

/-- One-sided port-based-teleportation spectral bound (`eq:portbound`, first inequality; X1). -/
theorem portBound : LApp.PortBound :=
  PBT.portBound

/-- Two-sided port-based-teleportation spectral bound (`eq:portbound`, second inequality; X2). -/
theorem portBoundTwoSided : LApp.PortBoundTwoSided :=
  PBT.portBoundTwoSided

/-- Two-list Lemma 9′ (`[L26]`, Appendix F `app:separate`), discharged from `portBound`. -/
theorem lemma9TwoList : Lemma9TwoList :=
  LApp.lemma9TwoList_of_portBound portBound

/-- Two-list Lemma 10′ (`[H30]`, Appendix F `app:separate`). -/
theorem lemma10TwoList : Lemma10TwoList :=
  LApp.lemma10TwoList

/-- Fixed-error bound (`app:fixed`, `[X4]`), discharged from `portBound` and `portBoundTwoSided`. -/
theorem fixedError : FixedErrorStatement :=
  LApp.fixedError_of_portBound portBound portBoundTwoSided

/-- Theorem 2 lower bound on `D ≥ 6·2^k` levels (LC C57), discharged from `lemma9TwoList`,
`lemma10TwoList`, and `fixedError`. -/
theorem pairsBound : PairsBoundStatement :=
  LC.pairs_bound_of
    (lemma9Statement_of_twoList lemma9TwoList)
    (lemma10Statement_of_twoList lemma10TwoList)
    fixedError

/-- Theorem 6 lower bound in large dimension (`app:separate`, `[S3]`–`[S6]`), discharged from
`lemma9TwoList` and `lemma10TwoList`. -/
theorem separateLarge : SeparateLargeStatement :=
  LApp.separateLarge_of_twoList lemma9TwoList lemma10TwoList

/-! ### The four non-frozen lemmas (master plan Part 3.6) -/

/-- **Lemma 9** (`lem:locations`, Appendix B `sections/force.tex`, equal-budget form; master plan
Part 3.6): for `1 ≤ b ≤ α·2^k`, alternating `(AB)^m` with `m = b·4^k`, and `ε ≤ c₀ δ γ² / b³`,
some order `π` admits a `LowTest` with mean at least `κ (δ / b)` and `normM + normD ≤ C √b`. -/
theorem lemma9 : Lemma9Statement :=
  lemma9Statement_of_twoList lemma9TwoList

/-- **Lemma 10** (`lem:adaptive`, Appendix B `sections/force.tex`, equal-budget form; master plan
Part 3.6): for `2^k ≤ b`, alternating `(AB)^m` with `m = b·4^k`, and `ε ≤ c₀ / b³`, there is a
`LC.WeightData` at `p = δ / b²` with `p / 2 ≤ aStar`, `normW ≤ C √(δ / b)`, and
`normSecond, normFirst ≤ C b^{3/2}`. -/
theorem lemma10 : Lemma10Statement :=
  lemma10Statement_of_twoList lemma10TwoList

/-- **Lemma 4** (`lem:backward`, Section 3 `sections/lower.tex`, LC C15 form; master plan Part 3.6):
for sufficiently large `n = 2^k`, `D ≥ 6n`, a query tree `T` of budget `q` on `Fin D` with error at
most `ε` for all pairs of complete Kraus families, and `b³ ε ≤ c₄` (with `b = max(q, 4^k) / 4^k`),
there exist `m' ∈ [max(q, 4^k), A₄ · max(q, 4^k)]`, an alternating protocol `P` of `m'` slots per
box implementing `T`, and a `CenteredTestInstance` `I` for `P` with `κ₄ ≤ I.mean` and
`I.normD + I.normM ≤ C₄ (m' / 4^k)^{3/2}`. -/
theorem lemma4 :
    ∃ (n₄ : ℕ) (c₄ κ₄ C₄ A₄ : ℝ),
      0 < c₄ ∧ 0 < κ₄ ∧ 0 < C₄ ∧ 1 ≤ A₄ ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₄ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
          (ε : ℝ),
          (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
            (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
            simulationError T A B hA hB ≤ ε) →
          (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε ≤ c₄ →
          ∃ (m' : ℕ) (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
            (I : CenteredTestInstance (Sectors.std hD) P),
            max q (4 ^ k) ≤ m' ∧ (m' : ℝ) ≤ A₄ * ((max q (4 ^ k) : ℕ) : ℝ) ∧
            P.Alternating m' ∧ P.Implements T ∧
            κ₄ ≤ I.mean ∧
            I.normD + I.normM ≤ C₄ * ((m' : ℝ) / (4 : ℝ) ^ k) ^ ((3 : ℝ) / 2) :=
  LC.lemma4 lemma9 lemma10

section Lemma11

open scoped Matrix.Norms.L2Operator

universe u

/-- **Lemma 11** (`lem:upper-crossing`, Appendix G.3 `sections/decoder.tex`; master plan Part 3.6):
for a complete Kraus family `A` and the Bell port programs with `m = m' + 1` ports, writing
`P = J J†`, `Q = 1 - P`, and `γ = bellGamma d m'`:
* (i) `J† T = γ · 1`, with `0 ≤ γ ≤ 1`;
* (ii) `‖Q T‖² = 1 - γ² ≤ (d² - 1) / m ≤ a_A` (FLAG-11: slightly stronger than the paper);
* (iii) `‖W Q‖ ≤ √a_A`;
* (iv) for every `F` on the decoded target and registers `𝒳` disjoint from the `A` program, both
  off-diagonal blocks of `X(F) = U^ℰ† (F ⊗ 1) U^ℰ` have norm at most `√a_A ‖F‖`. -/
theorem lemma11 {d : ℕ} [NeZero d] (m' : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    {A : I → Matrix (Fin d) (Fin d) ℂ} (hA : ∑ i, (A i)ᴴ * A i = 1) :
    (UB.crossJ m' A)ᴴ * UB.crossT m' A = ((UB.bellGamma d m' : ℝ) : ℂ) • 1 ∧
      (0 ≤ UB.bellGamma d m' ∧ UB.bellGamma d m' ≤ 1) ∧
      ‖(1 - UB.crossP m' A) * UB.crossT m' A‖ ^ 2 = 1 - UB.bellGamma d m' ^ 2 ∧
      1 - UB.bellGamma d m' ^ 2 ≤ ((d : ℝ) ^ 2 - 1) / ((m' : ℝ) + 1) ∧
      ((d : ℝ) ^ 2 - 1) / ((m' : ℝ) + 1) ≤ (d : ℝ) ^ 2 / ((m' : ℝ) + 1) ∧
      ‖UB.crossW m' A * (1 - UB.crossP m' A)‖ ≤ Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) ∧
      ∀ (𝒳 : Type u) [Fintype 𝒳] [DecidableEq 𝒳] (F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ),
        ‖(1 - UB.crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) * UB.crossX m' I F *
            (UB.crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))‖ ≤
          Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) * ‖F‖ ∧
        ‖(UB.crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) * UB.crossX m' I F *
            (1 - UB.crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))‖ ≤
          Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) * ‖F‖ :=
  UB.lemma11 m' hA

end Lemma11

/-! ### Primed mirrors of the frozen theorems of `Indefinite/QueryCost.lean` (Part 3.1 item 3) -/

/-- **Theorem 2, upper bound** (mirror of `Indefinite.simulation_upper_bound`). -/
theorem simulation_upper_bound' :
    ∃ C : ℝ, ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ (q : ℕ) (M : Type) (_ : Fintype M) (_ : DecidableEq M)
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
        (q : ℝ) ≤ C * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ∧
        ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          simulationError tree A B hA hB ≤ ε :=
  UB.simulation_upper_bound'

/-- **Theorem 2, lower bound** (mirror of `Indefinite.simulation_lower_bound`). -/
theorem simulation_lower_bound' :
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ε : ℝ, 0 < ε →
      ε ≤ 1 / 2 - δ → ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
        (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          simulationError tree A B hA hB ≤ ε) →
        c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ q :=
  LC.lower_bound_of pairsBound

/-- **Theorem 2, lower bound for `A = B` and control `|+⟩`** (mirror of
`Indefinite.simulation_lower_bound_plus`). -/
theorem simulation_lower_bound_plus' :
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ε : ℝ, 0 < ε →
      ε ≤ 1 / 2 - δ → ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)),
        (∀ {I : Type} [Fintype I] [DecidableEq I] (A : I → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1),
          (tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
              (ICO.AllChannelDilation.oracleChannel (M := M) A hA)).diamondTraceDistance
            (plusSwitchChannel A A hA hA) ≤ ε) →
        c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ q :=
  LC.lower_bound_plus_of pairsBound

/-- **`ℓ` qubits, upper half** (mirror of the first conjunct of `Indefinite.qubits_query_cost`). -/
theorem qubits_upper' (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ C : ℝ, ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∃ (q : ℕ) (M : Type) (_ : Fintype M) (_ : DecidableEq M)
        (tree : ICO.BudgetQueryTree.Tree (Fin (2 ^ ℓ) × M) (Fin 2 × Fin (2 ^ ℓ)) q
          (Fin 2 × Fin (2 ^ ℓ))),
        (q : ℝ) ≤ C * 4 ^ ℓ ∧
        ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (A : I → CMatrix (Fin (2 ^ ℓ))) (B : J → CMatrix (Fin (2 ^ ℓ)))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          simulationError tree A B hA hB ≤ ε :=
  UB.qubits_upper' ε hε0 hε1

/-- **`ℓ` qubits, lower half** (mirror of the second conjunct of `Indefinite.qubits_query_cost`). -/
theorem qubits_lower' (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin (2 ^ ℓ) × M) (Fin 2 × Fin (2 ^ ℓ)) q
          (Fin 2 × Fin (2 ^ ℓ))),
        (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (A : I → CMatrix (Fin (2 ^ ℓ))) (B : J → CMatrix (Fin (2 ^ ℓ)))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          simulationError tree A B hA hB ≤ ε) →
        c * 4 ^ ℓ ≤ q :=
  LC.qubits_lower_of pairsBound ε hε0 hε1

/-- **Theorem 5** (mirror of `Indefinite.three_batch_simulation`). -/
theorem three_batch_simulation' :
    ∃ C : ℝ, ∀ (d m N : ℕ) [NeZero d], 2 ≤ d → d ^ 2 ≤ m → m ≤ N →
      ∃ circ : ThreeBatchData d m N,
        ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          (threeBatchChannel circ A B hA hB).diamondTraceDistance (fullSwitchChannel A B hA hB) ≤
            C * ((d : ℝ) ^ 2 / m) * ((d : ℝ) ^ 2 / N) ^ 2 :=
  UB.three_batch_simulation'

/-- **A three-batch circuit is an ordinary circuit with `2m + N` calls** (mirror of
`Indefinite.ThreeBatch.exists_tree`). -/
theorem exists_tree {d m N : ℕ} [NeZero d] (circ : ThreeBatchData d m N) :
    ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M)
      (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) (2 * m + N) (Fin 2 × Fin d)),
      boxCalls false tree ≤ 2 * m ∧ boxCalls true tree ≤ N ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        (tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
          (ICO.AllChannelDilation.oracleChannel (M := M) B hB)) =
          threeBatchChannel circ A B hA hB :=
  UB.exists_tree circ

/-- **Theorem 6, upper bound** (mirror of `Indefinite.separate_budgets_upper`). -/
theorem separate_budgets_upper' :
    ∃ C : ℝ, ∀ (d MA MB : ℕ) [NeZero d], 2 ≤ d → 1 ≤ MA → MA ≤ MB →
      ∃ (q : ℕ) (M : Type) (_ : Fintype M) (_ : DecidableEq M)
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
        boxCalls false tree ≤ MA ∧ boxCalls true tree ≤ MB ∧
        ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          simulationError tree A B hA hB ≤
            C * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 :=
  UB.separate_budgets_upper'

/-- **Theorem 6, lower bound** (mirror of `Indefinite.separate_budgets_lower`). -/
theorem separate_budgets_lower' :
    ∃ c : ℝ, 0 < c ∧ ∀ (d MA MB : ℕ) [NeZero d], 2 ≤ d → 1 ≤ MA → MA ≤ MB →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
        boxCalls false tree ≤ MA → boxCalls true tree ≤ MB →
        ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : DecidableEq J)
          (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 ≤
            simulationError tree A B hA hB :=
  LApp.separate_budgets_lower_of separateLarge

end Indefinite.TC
