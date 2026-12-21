import Indefinite.TCBase

/-!
# Interface `Prop`s of the lower bounds (`TCLowerProps`)

Tier C shared module, wave 0. It imports only `Indefinite.TCBase` and is complete: it defines
three `Prop`s and proves nothing about them except the private consistency checks at the end.

**Paper.**
* Theorem 2 (`thm:simulation-summary`, Section 1), lower half, in large dimension. For small
  errors this is `eq:goallb` (Section 3, `sec:lower`, from Lemma 4). For errors up to
  `1/2 - μ` it is the fixed-error bound `Ω_μ(n²)` of Appendix B (`sec:completion`, first
  paragraph), proved in Appendix C (`app:fixed`).
* Theorem 6 (`thm:separate`, Section 4), lower half, in large dimension: Appendix F
  (`app:separate`, from "For larger `d` choose a power of two `n = Θ(d)`").

**Plan.** Tier C outline Part 3.5 (the table of interface `Prop`s), Part 3.4
(constants are existential), Part 5.1 row `TCLowerProps`, resolution R20 and issue P45. The
source plans are:
* lower-bound outline §5.4 (`FixedErrorStatement`, taken verbatim), §5.5 (`pairs_bound`,
  whose conclusion is `PairsBoundStatement`), C49, C57 and §1.I;
* lower-bound appendix outline §1.E and §2.E ([S3]–[S6]), §5.5 (`separate_budgets_lower'`) and
  §5.6 ([X4]).

## Contents

* `FixedErrorStatement` (LC C49; LApp [X1]–[X4]). For every margin `μ ∈ (0, 1/2)` there are
  `c > 0` and `n₀` with this property: on `D ≥ 6·2^k` levels with `2^k ≥ n₀`, every circuit
  whose error is at most `1/2 - μ` for all pairs of channels has budget `q > c·4^k`.
* `PairsBoundStatement` (LC C57). For every `μ ∈ (0, 1/2)` there are `cP > 0` and `j₀ ≥ 1`
  with this property: for `k ≥ j₀` and `D ≥ 6·2^k`, every circuit on `Fin D` whose error is at
  most `ε` for all pairs, where `0 < ε ≤ 1/2 - μ`, has `cP·4^k/ε^{1/3} ≤ q`.
* `SeparateLargeStatement` (LApp [S6] for `d ≥ d₀`). There are `c > 0` and `d₀` such that the
  frozen `separate_budgets_lower` holds for every `d ≥ d₀`.

| `Prop` | proved in | from | used by |
|---|---|---|---|
| `FixedErrorStatement` | `LAppFixedBound` | `PortBound`, `PortBoundTwoSided` | `LCPairs` |
| `PairsBoundStatement` | `LCPairs` | `Lemma9Statement`, `Lemma10Statement`, `FixedErrorStatement` | `LCMain` |
| `SeparateLargeStatement` | `LAppSeparateLarge` | `Lemma9TwoList`, `Lemma10TwoList` | `LAppSeparate` |

`TCFinal` discharges all three (master plan 5.12), so no final theorem keeps them as
hypotheses.

## Conventions

* The statements use the `TC` mirrors of `TCBase`. `simulationError tree A B hA hB` is
  `½‖QC[A,B] - SW[A,B]‖_◇`, and `boxCalls b tree` is the largest number of calls to box `b`
  (`false` = `A`, `true` = `B`) on a path. The binders copy the frozen statements of
  `QueryCost.lean`: the memory `M` and the Kraus index types `I`, `J` are arbitrary finite
  types in `Type`.
* An ordinary circuit is a tree
  `ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)`, which receives the
  control and the target. Its budget `q` bounds the calls on every path (`Tree.stop` exists at
  every budget), so a lower bound on `q` is a lower bound on the worst-case number of calls.
* "Error at most `ε` for all pairs" is the hypothesis
  `∀ A B hA hB, simulationError tree A B hA hB ≤ ε` over all complete Kraus families on
  `Fin D`. This is the tree form of `ErrLE` (master plan 3.5: errors over all channel pairs).
* `n = 2^k` and `N = n² = 4^k`. The `6n` levels carry the sectors
  `{0, 1, ⊥} × Fin 2 × Fin n` of the lower-bound families (`TCSectors`); further levels are
  unused, so any `D ≥ 6n` is allowed.
* The constants are existential (master plan 3.4), so no module depends on another module's
  numerical constants.

## Consistency checks

The private theorems at the end show that each `Prop` follows from the frozen theorem it serves
(`simulation_lower_bound`, `separate_budgets_lower`), copied with the `TC` mirrors. The
`Prop`s are therefore no stronger than the paper's theorems.
-/

open Matrix QIT

namespace Indefinite.TC

/-- **The fixed-error bound** (Appendix B, `sec:completion`, first paragraph: "This proves
`Ω_μ(n²)`, as needed for the remaining errors"; proved in Appendix C, `app:fixed`). This is LC
C49, stated verbatim as in LC §5.4, and LApp [X1]–[X4].

For every margin `μ ∈ (0, 1/2)` there are `c > 0` and a size `n₀` with the following property.
Let `n₀ ≤ 2^k` and `6·2^k ≤ D`. Take an ordinary circuit on `Fin D` (any memory `M`, any
budget `q`) whose error is at most `1/2 - μ` for every pair of channels. Then `c·4^k < q`: the
circuit makes more than `c·n²` calls, where `n = 2^k`.

* Proved in `LAppFixedBound` (`PortBound → PortBoundTwoSided → FixedErrorStatement`). Used by
  `LCPairs` for the errors `ε ≥ c_*` that `eq:goallb` does not cover.
* The paper's proof keeps `m = q`, takes `p = 1`, omits the output rotations and draws the
  hidden blocks from `U(n + r)` with `r = ⌈ρn⌉`. These blocks live in the environment, so
  `6n` levels suffice.
* For `q = 0` the hypothesis never holds: with zero calls the error is at least `1/2` (compare
  the boxes `I, I` with `U, U` where `U²|0⟩ = |1⟩`). -/
def FixedErrorStatement : Prop :=
  ∀ μ : ℝ, 0 < μ → μ < 1 / 2 → ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
    ∀ (k D : ℕ) [NeZero D], n₀ ≤ 2 ^ k → 6 * 2 ^ k ≤ D →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)),
        (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          simulationError tree A B hA hB ≤ 1 / 2 - μ) →
        c * (4 : ℝ) ^ k < q

/-- **Theorem 2's lower bound on `D ≥ 6·2^k` levels** (Section 3, `eq:goallb` from Lemma 4,
together with Appendix B, `sec:completion`). This is LC C57, the conclusion of `pairs_bound`
in LC §5.5.

For every margin `μ ∈ (0, 1/2)` there are `cP > 0` and `j₀ ≥ 1` with the following property.
Let `j₀ ≤ k` and `6·2^k ≤ D`. Take an ordinary circuit on `Fin D` (any memory `M`, any budget
`q`) whose error is at most `ε` for every pair of channels, where `0 < ε ≤ 1/2 - μ`. Then
`cP·4^k/ε^{1/3} ≤ q`.

* Proved in `LCPairs` from `Lemma9Statement`, `Lemma10Statement` and `FixedErrorStatement`.
  For small `ε`, `eq:goallb` gives `c_* ≤ (max(q, N)/N)³·ε`. The fixed-error bound covers
  `ε ≥ c_*`. The constant is `cP = c_*^{1/3}·min(1, c_μ)` (LC §1.I).
* Used by `LCMain` with `μ = min(δ, 1/4)`, after the selector halves the dimension: `D = d/2`
  and `k = Nat.log 2 (d/2/6)`, so that `6·2^k ≤ D` and `d < 24·2^k` once `d ≥ 24·2^{j₀}`
  (LC §5.5, proof of `lower_bound_plus_of`). The threshold `n_P = 2^{j₀}` is a power of two. -/
def PairsBoundStatement : Prop :=
  ∀ μ : ℝ, 0 < μ → μ < 1 / 2 → ∃ (cP : ℝ) (j₀ : ℕ), 0 < cP ∧ 1 ≤ j₀ ∧
    ∀ (k D : ℕ) [NeZero D], j₀ ≤ k → 6 * 2 ^ k ≤ D →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
        (ε : ℝ), 0 < ε → ε ≤ 1 / 2 - μ →
        (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          simulationError tree A B hA hB ≤ ε) →
        cP * (4 : ℝ) ^ k / ε ^ ((1 : ℝ) / 3) ≤ q

/-- **Theorem 6's lower bound in large dimension** (Appendix F, `app:separate`, from "For
larger `d` choose a power of two `n = Θ(d)`"). This is LApp [S3]–[S6] for `d ≥ d₀`.

There are `c > 0` and `d₀` with the following property. Let `d₀ ≤ d` and `1 ≤ M_A ≤ M_B`. Take
an ordinary circuit on `Fin d` with at most `M_A` calls to `A` and at most `M_B` calls to `B`
on each path. Then some pair of channels `A, B` has
`c·min(1, d²/M_A)·min(1, d²/M_B)² ≤ simulationError tree A B`.
This is the frozen `separate_budgets_lower` with `2 ≤ d` replaced by `d₀ ≤ d`. Enlarging `d₀`
weakens the statement.

* Proved in `LAppSeparateLarge` from `Lemma9TwoList` and `Lemma10TwoList`. There `n = 2^k` is
  maximal with `6n ≤ d`, `β = max(1, 2M_A/N)` and `b = max(1, 4M_B/N)`; the proof uses the
  schedule embedding (`exists_protocol`), the two regimes and box relabelling, with
  `d₀ = 12·n₀`.
* Used by `LAppSeparate`, which covers `2 ≤ d < d₀` by the two-box qubit bound [S2] with
  `c = min(c_large, c_q/d₀⁶)`. -/
def SeparateLargeStatement : Prop :=
  ∃ (c : ℝ) (d₀ : ℕ), 0 < c ∧
    ∀ (d MA MB : ℕ) [NeZero d], d₀ ≤ d → 1 ≤ MA → MA ≤ MB →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
        boxCalls false tree ≤ MA → boxCalls true tree ≤ MB →
        ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : DecidableEq J)
          (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 ≤
            simulationError tree A B hA hB

/-! ### Consistency checks

Each `Prop` follows from the frozen theorem it serves. The bodies of
`Indefinite.simulation_lower_bound` and `Indefinite.separate_budgets_lower` are copied below
with the `TC` mirrors. -/

section Checks

/-- The body of the frozen `simulation_lower_bound`, with `TC.simulationError`. -/
private def LowerBoundMirror : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ε : ℝ, 0 < ε →
    ε ≤ 1 / 2 - δ → ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
      (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
      (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        simulationError tree A B hA hB ≤ ε) →
      c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ q

/-- The body of the frozen `separate_budgets_lower`, with the `TC` mirrors. -/
private def SeparateLowerMirror : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (d MA MB : ℕ) [NeZero d], 2 ≤ d → 1 ≤ MA → MA ≤ MB →
    ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
      (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
      boxCalls false tree ≤ MA → boxCalls true tree ≤ MB →
      ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : DecidableEq J)
        (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 ≤
          simulationError tree A B hA hB

/-- `4^k < D²` when `6·2^k ≤ D`. -/
private theorem four_pow_lt_sq {k D : ℕ} (hD : 6 * 2 ^ k ≤ D) : (4 : ℝ) ^ k < (D : ℝ) ^ 2 := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : (2 : ℝ) ^ k < D := by exact_mod_cast (show 2 ^ k < D by omega)
  calc (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    _ < (D : ℝ) ^ 2 := pow_lt_pow_left₀ h2 (by positivity) two_ne_zero

/-- The frozen lower bound at `ε = 1/2 - μ` gives the fixed-error bound (`d² > 4^k`). -/
private theorem fixedError_of_lowerBound (h : LowerBoundMirror) : FixedErrorStatement := by
  intro μ hμ hμ'
  obtain ⟨c, hc, hlb⟩ := h μ hμ
  refine ⟨c, 0, hc, ?_⟩
  intro k D _ _ hD q _ _ _ tree htree
  have hD2 : 2 ≤ D := by have := @Nat.one_le_two_pow k; omega
  have hε : (0 : ℝ) < 1 / 2 - μ := by linarith
  calc c * (4 : ℝ) ^ k < c * (D : ℝ) ^ 2 := mul_lt_mul_of_pos_left (four_pow_lt_sq hD) hc
    _ ≤ c * (D : ℝ) ^ 2 / (1 / 2 - μ) ^ ((1 : ℝ) / 3) :=
        le_div_self (mul_nonneg hc.le (sq_nonneg _)) (Real.rpow_pos_of_pos hε _)
          (Real.rpow_le_one hε.le (by linarith) (by norm_num))
    _ ≤ q := hlb D hD2 (1 / 2 - μ) hε le_rfl tree htree

/-- The frozen lower bound gives the pairs bound with `cP = c` and `j₀ = 1` (`d² > 4^k`). -/
private theorem pairsBound_of_lowerBound (h : LowerBoundMirror) : PairsBoundStatement := by
  intro μ hμ _
  obtain ⟨c, hc, hlb⟩ := h μ hμ
  refine ⟨c, 1, hc, le_rfl, ?_⟩
  intro k D _ _ hD q _ _ _ tree ε hε hεμ htree
  have hD2 : 2 ≤ D := by have := @Nat.one_le_two_pow k; omega
  calc c * (4 : ℝ) ^ k / ε ^ ((1 : ℝ) / 3) ≤ c * (D : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (four_pow_lt_sq hD).le hc.le)
          (Real.rpow_pos_of_pos hε _).le
    _ ≤ q := hlb D hD2 ε hε hεμ tree htree

/-- The frozen lower bound of Theorem 6 gives `SeparateLargeStatement` with `d₀ = 2`. -/
private theorem separateLarge_of_lower (h : SeparateLowerMirror) : SeparateLargeStatement := by
  obtain ⟨c, hc, hlb⟩ := h
  refine ⟨c, 2, hc, ?_⟩
  intro d MA MB _ hd hMA hMAB _ _ _ _ tree hA hB
  exact hlb d MA MB hd hMA hMAB tree hA hB

end Checks

end Indefinite.TC
