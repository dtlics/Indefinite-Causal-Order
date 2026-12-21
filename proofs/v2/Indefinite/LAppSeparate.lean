import Indefinite.LAppQubitPairTilt
import Indefinite.LAppParamsSep
import Indefinite.TCLowerProps

/-!
# Theorem 6, lower half: bounded and large dimension combined (`LAppSeparate`)

LApp module, wave 1 (Theorem 6, lower half).  It imports `LAppQubitPairTilt` (the two-box qubit
bound `[S2]`, `qubit_pair_lower`), `LAppParamsSep` (the arithmetic of `[S6]`:
`Sep.mul_rate_le_of_small`, `Sep.mul_rate_mono`) and `TCLowerProps` (the interface
`TC.SeparateLargeStatement`), and no other Tier C module.  Consumer: `TCFinal`.

**Paper.**  Theorem 6 (`thm:separate`, Section 4, `ports.tex`): for `d ≥ 2` and
`1 ≤ M_A ≤ M_B`, the optimal worst-case half diamond error over all pairs `A, B` with at most
`M_A` calls to `A` and `M_B` to `B` is `Θ(min{1, d²/M_A}·min{1, d²/M_B}²)` with absolute
constants.  The lower half is Appendix F (`app:separate`, `unequal.tex`), in two ranges:
* bounded `d`: the qubit channels of Appendix A (`sec:bitprecision`) with independent overlaps
  `r_A`, `r_B` and a common phase, "Thus `1 ≤ 4mℓε + O(√(mℓ(m+ℓ)ε))`.  This gives
  `ε ≳ 1/(M_A M_B²)`, enough for bounded `d`";
* larger `d`: "choose a power of two `n = Θ(d)` … Pad the lists to `βN` and `bN` calls … We
  must show `εβb² ≳ 1`", through the two regimes, ending with "This completes the proof of
  Theorem 6".

This module combines the two ranges.  The second one is consumed through the interface
`TC.SeparateLargeStatement` (proved in `LAppSeparateLarge`).

**Plan.**  Tier C outline:
* Part 5.10, row `LAppSeparate`: `separate_budgets_lower_of (h : SeparateLargeStatement)`; the
  case `d < d₀` by `[S2]`; `c = min(c_large, c_q/d₀⁶)`;
* Part 3.5, row `SeparateLargeStatement` (proved in `LAppSeparateLarge`, used here);
* Part 3.1 items 3–4 and Part 5.12: the primed theorem `TC.separate_budgets_lower'` of
  `TCFinal` and the bridge of `QueryCost.lean`;
* Part 4, R24 (Proposition 8 with `A = B` gives only `c/M_B³`, so bounded `d` needs `[S2]`);
  Part 7, P53 and P54 (combining the constants of the two ranges); Part 8.2, milestone M3
  (Theorem 6's lower bound modulo `SeparateLargeStatement`, unconditional for `d < d₀`).

Source plan lower-bound appendix outline: §5.5 `LAppSeparate` (`separate_budgets_lower'`, the
verbatim frozen statement), §1.E `[S2]` and `[S6]`, §2.E `[S6]` (the combination of the
constants) and §1.F (their order).  The master plan moved the large-`d` half of `[S6]`
(`exists_protocol`, the two regimes, box relabelling) to `LAppSeparateLarge`, so the plan's
`separate_budgets_lower'` is split into `SeparateLargeStatement` (there) and
`separate_budgets_lower_of` (here).

## Conventions

* Circuits are October trees
  `ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)` that receive the
  control and the target (any finite memory `M : Type`, any budget `q`).  `TC.boxCalls b tree`
  is the largest number of calls to box `b` (`false` = `A`, `true` = `B`) on a path, and
  `TC.simulationError tree A B hA hB = ½‖QC[A,B] - SW[A,B]‖_◇`; both are the `TCBase` mirrors of
  the frozen definitions.  The per-path counts, not the budget `q`, enter the bounds.
* The witnesses are complete Kraus families on `Fin d` with index types in `Type`, packed as in
  the frozen statement (`∃ (I J : Type) (_ : Fintype I) … (A : I → CMatrix (Fin d)) …`).  The
  qubit families of `[S2]` are indexed by `Fin 2` (`LAppSeparateAux.exists_pair_of_fin2`).
* The rate `f = min{1, d²/M_A}·min{1, d²/M_B}²` is written as in the frozen statement,
  `c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2`, which is
  `c * Sep.rate d MA MB` (`Sep.mul_rate_eq`).
* `[NeZero d]` supplies `Nonempty (Fin d)` for the diamond distance.  `2 ≤ d` is a separate
  hypothesis; it is used only in bounded dimension (the qubit channels act on the levels
  `{0, 1}` of `Fin d`).

## Main statements

* `LAppSeparateAux.exists_pair_of_fin2` and `LAppSeparateAux.exists_pair_mono`: pack a pair of
  `Fin 2`-indexed Kraus families into the frozen existential, and lower the bound inside it.
* `separate_small_dim` (`[S2]` in the frozen form; the case `d < d₀` of `[S6]`): there is an
  absolute `c_q > 0` such that for every `d₀`, every circuit on `Fin d` with `2 ≤ d < d₀` and
  `1 ≤ M_A ≤ M_B` (per-path counts) has a pair with `(c_q/d₀⁶)·f ≤ error`.  It is
  unconditional (milestone M3).
* `separate_budgets_lower_of` (Theorem 6, lower half): from `TC.SeparateLargeStatement`, the
  verbatim body of the frozen `separate_budgets_lower` with the `TC` mirrors.  The constant is
  `c = min(c_large, c_q/D⁶)` with `D = max(d₀, 1)`.

## Edge cases

* `d₀ ≤ 2` (in particular `d₀ = 0`): the bounded case is empty.  In Lean `c_q/0⁶ = 0`, so the
  constant uses `D = max(d₀, 1)` in place of `d₀`; then `c > 0` and `d < d₀` gives `d < D`.
* `M_A = M_B` is allowed; `M_A = 0` is excluded by `1 ≤ M_A`, as in the frozen statement.
* `d = 2`: allowed; it falls in the bounded case once `d₀ > 2`, and `qubit_pair_lower` needs
  only `2 ≤ d`.

## How `TCFinal` uses this (master plan 3.1, 5.12)

With `separateLarge : TC.SeparateLargeStatement` (from `LAppSeparateLarge`, given
`Lemma9TwoList` and `Lemma10TwoList`):
`TC.separate_budgets_lower' := LApp.separate_budgets_lower_of separateLarge`.  The conclusion
uses only the mirrors `TC.boxCalls` and `TC.simulationError`, so the bridge proof of the frozen
`separate_budgets_lower` in `QueryCost.lean` is `exact TC.separate_budgets_lower'`.

## Dependencies

The bounded-dimension argument uses `qubit_pair_lower` from `LAppQubitPairTilt` together
with `Sep.mul_rate_le_of_small` and `Sep.mul_rate_mono` from `LAppParamsSep`.
The large-dimension estimate is a hypothesis of `separate_budgets_lower_of`.

In `TCFinal`, the proof of `SeparateLargeStatement` supplies this hypothesis, yielding
`TC.separate_budgets_lower'` for all dimensions `d ≥ 2`.

-/

set_option autoImplicit false

open Matrix QIT

namespace Indefinite.LApp
noncomputable section

/-! ### Packing the witnesses -/

namespace LAppSeparateAux

variable {d q : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]

/-- A pair of `Fin 2`-indexed complete Kraus families (the qubit channels of `[S2]`, as given by
`qubit_pair_lower`) is a witness of the frozen existential over index types in `Type`. -/
theorem exists_pair_of_fin2
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)) {x : ℝ}
    (KA KB : Fin 2 → CMatrix (Fin d)) (hKA : ∑ j, (KA j)ᴴ * KA j = 1)
    (hKB : ∑ j, (KB j)ᴴ * KB j = 1) (h : x ≤ TC.simulationError tree KA KB hKA hKB) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : DecidableEq J)
      (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
      (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
      x ≤ TC.simulationError tree A B hA hB :=
  ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance, KA, KB, hKA, hKB,
    h⟩

/-- A smaller lower bound has the same witness: `y ≤ x` and a pair with `x ≤ error` give a pair
with `y ≤ error`. -/
theorem exists_pair_mono
    {tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)} {x y : ℝ}
    (hyx : y ≤ x)
    (h : ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : DecidableEq J)
      (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
      (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
      x ≤ TC.simulationError tree A B hA hB) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : DecidableEq J)
      (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
      (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
      y ≤ TC.simulationError tree A B hA hB := by
  obtain ⟨I, J, hI, hJ, hI', hJ', A, B, hA, hB, hle⟩ := h
  exact ⟨I, J, hI, hJ, hI', hJ', A, B, hA, hB, hyx.trans hle⟩

end LAppSeparateAux

/-! ### Bounded dimension: the two-box qubit bound (`[S2]`) -/

/-- **Theorem 6 in bounded dimension** (`[S2]` in the frozen form, the case `d < d₀` of `[S6]`;
"This gives `ε ≳ 1/(M_A M_B²)`, enough for bounded `d`", `app:separate`).  There is an absolute
`c_q > 0` with the following property.  Let `d₀` be any bound, `2 ≤ d < d₀` and
`1 ≤ M_A ≤ M_B`.  Every circuit on `Fin d` (any memory, any budget) with at most `M_A` calls to
`A` and at most `M_B` calls to `B` on each path has a pair of channels (qubit channels of Kraus
rank two, indexed by `Fin 2`) with
`(c_q/d₀⁶)·min(1, d²/M_A)·min(1, d²/M_B)² ≤ simulationError`.

Proof: `qubit_pair_lower` gives `c_q/(M_A M_B²) ≤ error` for some pair `KA, KB`;
`Sep.mul_rate_le_of_small` (`f ≤ d₀⁶/(M_A M_B²)` for `d < d₀`) at `c = c_q/d₀⁶`; pack the
witnesses with `LAppSeparateAux.exists_pair_of_fin2`. -/
theorem separate_small_dim : ∃ c_q : ℝ, 0 < c_q ∧
    ∀ (d₀ d MA MB : ℕ) [NeZero d], 2 ≤ d → d < d₀ → 1 ≤ MA → MA ≤ MB →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
        TC.boxCalls false tree ≤ MA → TC.boxCalls true tree ≤ MB →
        ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : DecidableEq J)
          (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          c_q / (d₀ : ℝ) ^ 6 * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 ≤
            TC.simulationError tree A B hA hB := by
  obtain ⟨c_q, hc_q, hS2⟩ := qubit_pair_lower
  refine ⟨c_q, hc_q, ?_⟩
  intro d₀ d MA MB _ hd hd₀ hMA hMAB q M _ _ tree hA hB
  obtain ⟨KA, KB, hKA, hKB, hle⟩ := hS2 d MA MB hd hMA hMAB tree hA hB
  exact LAppSeparateAux.exists_pair_of_fin2 tree KA KB hKA hKB
    (Sep.mul_rate_le_of_small hd₀ (div_nonneg hc_q.le (pow_nonneg (Nat.cast_nonneg d₀) 6))
      le_rfl hle)

/-! ### Theorem 6, lower half (`[S6]`) -/

/-- **Theorem 6, lower half** (`thm:separate`; `[S6]`), from the large-dimension interface.
This is the verbatim body of the frozen `separate_budgets_lower`, with the `TC` mirrors: there
is `c > 0` such that for `d ≥ 2` and `1 ≤ M_A ≤ M_B`, every circuit on `Fin d` (any memory, any
budget) with at most `M_A` calls to `A` and at most `M_B` calls to `B` on each path has a pair
of channels `A, B` with `c·min(1, d²/M_A)·min(1, d²/M_B)² ≤ simulationError tree A B`.

Proof (`[S6]`, P54): `⟨c_large, d₀, …⟩ := h`; `⟨c_q, …⟩ := separate_small_dim`;
`D = max d₀ 1` (so that `c_q/D⁶ > 0` also when `d₀ = 0`) and `c = min c_large (c_q/D⁶)`.  If
`d < d₀ ≤ D`, use `separate_small_dim` at `D`; otherwise `d₀ ≤ d` and `h` applies.  In both
cases lower the constant to `c` with `Sep.mul_rate_mono` and `LAppSeparateAux.exists_pair_mono`. -/
theorem separate_budgets_lower_of (h : TC.SeparateLargeStatement) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d MA MB : ℕ) [NeZero d], 2 ≤ d → 1 ≤ MA → MA ≤ MB →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
        TC.boxCalls false tree ≤ MA → TC.boxCalls true tree ≤ MB →
        ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : DecidableEq J)
          (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 ≤
            TC.simulationError tree A B hA hB := by
  obtain ⟨cL, d₀, hcL, hL⟩ := h
  obtain ⟨c_q, hc_q, hS⟩ := separate_small_dim
  have hD1 : 0 < max d₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right d₀ 1)
  have hD : (0 : ℝ) < ((max d₀ 1 : ℕ) : ℝ) ^ 6 := pow_pos (Nat.cast_pos.2 hD1) 6
  refine ⟨min cL (c_q / ((max d₀ 1 : ℕ) : ℝ) ^ 6), lt_min hcL (div_pos hc_q hD), ?_⟩
  intro d MA MB _ hd hMA hMAB q M _ _ tree hA hB
  rcases lt_or_ge d d₀ with hlt | hle
  · exact LAppSeparateAux.exists_pair_mono (Sep.mul_rate_mono (min_le_right _ _) d MA MB)
      (hS (max d₀ 1) d MA MB hd (lt_of_lt_of_le hlt (le_max_left d₀ 1)) hMA hMAB tree hA hB)
  · exact LAppSeparateAux.exists_pair_mono (Sep.mul_rate_mono (min_le_left _ _) d MA MB)
      (hL d MA MB hle hMA hMAB tree hA hB)

end

end Indefinite.LApp
