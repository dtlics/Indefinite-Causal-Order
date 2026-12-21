import Indefinite.TCRegimeLow
import Indefinite.TCRegimeHigh
import Indefinite.LAppParamsSep
import Indefinite.TCCompile
import Indefinite.TCLowerProps

/-!
# Theorem 6, lower half in large dimension (`LAppSeparateLarge`)

LApp module, wave 4 (Theorem 6, lower half).  It imports the Tier C modules `TCRegimeLow`,
`TCRegimeHigh`, `LAppParamsSep`, `TCCompile` and `TCLowerProps`, and no other Tier C module.
Consumer: `TCFinal` (which feeds the resulting `TC.SeparateLargeStatement` to
`LAppSeparate.separate_budgets_lower_of`).

**Paper.**  Theorem 6 (`thm:separate`, Section 4, `sections/ports.tex`), lower half in large
dimension; proved in Appendix F (`app:separate`, `sections/unequal.tex`), from "For larger `d`
choose a power of two `n = Θ(d)` as in Appendix B and put `N = n²`" through "This completes the
proof of Theorem 6":
* take `n = 2^k` maximal with `6n ≤ d` (`k = TC.chooseK d`, so `d < 12n` and `d² < 144 N`),
  `β = max(1, 2M_A/N)` and `b = max(1, 4M_B/N)`, and pad the schedule `(A B^{⌈M_B/M_A⌉})^{2M_A}`
  to `βN` slots of `A` and `bN` slots of `B` (`[S1]`, `[S3]`);
* when `β ≤ αn/2` and `βb ≤ N` ("When the longer list can be shortened", `[S4]`), apply the
  two-list low-range lower bound (`TCRegimeLow.regime_low`) to obtain `ε ≳ 1/(βb²)`;
* otherwise (`βb > N` or `β > αn/2`, "When the longer list supports sampling", `[S5]`), pad both
  lists to at least `nN` when `β > αn/2` (cost `(2/α)³` in `βb²`), rename the larger box `A`
  (`TCCompile.errLE_relabel`), and apply the two-list high-range lower bound
  (`TCRegimeHigh.regime_high`) to obtain `ε ≳ (α/2)³/(βb²)`;
* combine the two regimes (`c_r = min(c_low, c_high (α/2)³)`), convert `1/(βb²)` to the target
  rate `f = min{1, d²/M_A}·min{1, d²/M_B}² ≤ C_f/(βb²)` (`C_f = 288·576²`), and pass to the
  existential witness form (`[S6]`, `TC.SeparateLargeStatement`) with `c = c_r / (2 C_f)`.

**Plan.**  Tier C outline:
* Part 3.5, row `SeparateLargeStatement` (defined in `TCLowerProps`, proved here from
  `Lemma9TwoList` and `Lemma10TwoList`, used by `LAppSeparate`);
* Part 5.10, row `LAppSeparateLarge` (`[S3]`–`[S6]` for `d ≥ d₀`: `exists_protocol`, the regimes,
  box relabelling `errLE_relabel`; proves `SeparateLargeStatement` from `Lemma9TwoList` and
  `Lemma10TwoList`);
* Part 5.12 (`TCFinal`) and Part 7 issues P44 (`[S5]` padding) and P54 (`[S6]` constants).

Source plan lower-bound appendix outline: §1.E (`[S3]`–`[S6]`), §1.F (order of constants:
`n₀ = max(n₀^low, n₀^high)`, `d₀ = 12 n₀`, `c_r = min(c_S4, c_S5 (α/2)³)`, `c = ½ c_r / C_f`),
§2.E (proofs of `[S3]`–`[S6]`) and §5.5 (`LAppSeparate`, whose large-dimension half was moved to
this module by the master plan).

## Conventions

* Circuits are October trees
  `ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)` with arbitrary finite
  memory `M : Type` and budget `q`.  `TC.boxCalls false tree` and `TC.boxCalls true tree` are the
  per-path maxima of calls to `A` and `B`, and `TC.simulationError tree A B hA hB` is
  `½‖QC[A,B] - SW[A,B]‖_◇`.
* `Sep.β k MA = max(1, 2M_A/4^k)`, `Sep.b k MB = max(1, 4M_B/4^k)`,
  `Sep.slotsA k MA = max(4^k, 2M_A)`, `Sep.slotsB k MB = max(4^k, 4M_B)`, and `Sep.C_f = 288·576²`
  come from `LAppParamsSep`.
* Protocols are `TC.Protocol d (Fin 2 × Fin d) (Fin 2 × Fin d)` with `P.CountLE mA mB`,
  `P.ErrLE ε`, and box relabelling `P.relabel` (`TCProtocol`, `TCCompile`).

## Edge cases

* `n_low = 0` or `n_high = 0` (the existential thresholds from `TCRegimeLow` and `TCRegimeHigh`
  have no positivity field): `protocol_separate_large` takes `n₀ = max (max n_low n_high) 1 ≥ 1`,
  so `d₀ = 12 * n₀ ≥ 12`; then `d₀ ≤ d` automatically implies `6 ≤ d` (needed by `Sep.dims` /
  `TC.chooseK_spec`) and `2 ≤ d`.
* `MA = MB` and `q = 0` are allowed throughout; `1 ≤ MA` is required only for the tree-compilation
  and `SeparateLargeStatement` theorems (the protocol-level theorems `regime_low_sep`,
  `regime_high_sep`, `protocol_separate_large` hold for all `MA ≤ MB`).
* The contradiction step `LAppSeparateLargeAux.exists_pair_of_forall_errLE` uses `c * Sep.C_f < c_r`
  (with `c = c_r / (2 * Sep.C_f)`) because negating `∃ A B, c * f ≤ err` gives `err < c * f`,
  which weakens to `err ≤ c * f` when passing to `ErrLE`; `Sep.le_mul_C_f` then yields
  `c_r ≤ c * Sep.C_f`, a direct contradiction without needing `rate > 0`.

## Main statements

* `LAppSeparateLargeAux` (proved inline): `exists_protocol_padded` (`[S1]`/`[S3]` schedule
  `pattern MA MB ++ Sep.padWord k MA MB` with exact counts `Sep.slotsA`, `Sep.slotsB`),
  `exists_protocol_padded_errLE`, `exists_protocol_padded_relabel_errLE`, and
  `exists_pair_of_forall_errLE` (`[S6]` contradiction step via `Sep.le_mul_C_f`).
* `regime_low_sep` (`[S4]`): protocol-level low-range bound `c_low / (Sep.β * Sep.b²) ≤ ε`.
* `regime_high_sep` (`[S5]`): protocol-level high-range bound
  `c_high * (α / 2)³ / (Sep.β * Sep.b²) ≤ ε` via box relabelling (`TC.errLE_relabel`) and padding
  (`Sep.highParams`, `Sep.le_of_highParams`).
* `protocol_separate_large` (`[S4]` + `[S5]`): combined protocol-level bound
  `c_r / (Sep.β * Sep.b²) ≤ ε` for `n₀ ≤ 2^k` (`1 ≤ n₀`).
* `tree_separate_large_errLE` (`[S1]`, `[S3]`–`[S5]`): adaptive-tree `ErrLE` bound
  `c_r / (Sep.β (chooseK d) MA * Sep.b (chooseK d) MB ^ 2) ≤ ε` for `d₀ ≤ d` (`12 ≤ d₀`).
* `tree_separate_large_rate_errLE` (`[S3]`–`[S6]`): adaptive-tree `ErrLE` bound
  `c * min 1 (d²/M_A) * (min 1 (d²/M_B))² ≤ ε` with `c = c_r / Sep.C_f`.
* **`separateLarge_of_twoList`** (`[S6]` for `d ≥ d₀`): proves `TC.SeparateLargeStatement` from
  `TC.Lemma9TwoList` and `TC.Lemma10TwoList`.

## How `TCFinal` uses this (master plan 3.1, 5.12)

```lean
theorem separateLarge : TC.SeparateLargeStatement :=
  LApp.separateLarge_of_twoList (LApp.lemma9TwoList_of_portBound PBT.portBound) LApp.lemma10TwoList
```
followed by `TC.separate_budgets_lower' := LApp.separate_budgets_lower_of separateLarge`.

## Proof routes

The six main theorems use four auxiliary lemmas from `LAppSeparateLargeAux`.
The proof proceeds in the following order.

1. `regime_low_sep`: unpack `TC.regime_low h9` to `(cs, c_low, n_low, hc, hlow)` and apply `hlow`
   to `LP := Sep.lowParams cs k hMAB h1` (`LP.mA = Sep.slotsA k MA`, `LP.mB = Sep.slotsB k MB`,
   `LP.β = Sep.β k MA`, `LP.b = Sep.b k MB` definitionally).
2. `regime_high_sep`: unpack `TC.regime_high h10` to `(csH, c_high, n_high, hc, hhigh)`.  Given
   `α ∈ (0, 1]`, `hMAB : MA ≤ MB`, `h2`, `P`, `hcount`, `hε`: let
   `HP := Sep.highParams csH hα1 k hMAB h2`, relabel `P` with `TC.errLE_relabel hcount hε`, weaken
   the slot bounds with `CountLE.mono (Sep.slotsB_le_highParams_m …) (Sep.slotsA_le_highParams_ℓ …)`,
   apply `hhigh` to `HP` and `P.relabel`, and finish with `Sep.le_of_highParams … hα hc.le`.
   (Alternatively, apply `TC.regime_high_s5 h10` directly.)
3. `protocol_separate_large`: unpack `regime_low_sep h9` to `(csL, c_low, n_low, hcL, hL)` and
   `regime_high_sep h10` to `(c_high, n_high, hcH, hH)`.  Set
   `c_r := min c_low (c_high * (csL.α / 2) ^ 3)` (positive by `csL.α_pos`) and
   `n₀ := max (max n_low n_high) 1`.  Split with `Sep.regime_split csL.α k MA MB`, apply `hL` or
   `hH csL.α_pos csL.α_le_one`, and lower the numerator with `div_le_div_of_nonneg_right` and
   `min_le_left` / `min_le_right` (`(Sep.β_mul_b_sq_pos k MA MB).le`).
4. `tree_separate_large_errLE`: unpack `protocol_separate_large h9 h10` to
   `(c_r, n₀, hc_r, hn₀, hprot)` and set `d₀ := 12 * n₀` (`12 ≤ d₀` by `omega`).  Given `d ≥ d₀`,
   `Sep.dims (d := d) (n₀ := n₀) hd (by omega)` gives `6 * 2 ^ chooseK d ≤ d` and
   `n₀ ≤ 2 ^ chooseK d`; compile the tree with `LAppSeparateLargeAux.exists_protocol_padded_errLE`
   and apply `hprot`.
5. `tree_separate_large_rate_errLE`: unpack `tree_separate_large_errLE h9 h10` to
   `(c_r, d₀, hc_r, hd₀, hbound)`, set `c := c_r / Sep.C_f` (`div_pos hc_r Sep.C_f_pos`), and chain
   `Sep.mul_rate_eq`, `Sep.f_le_chooseK` (`mul_le_mul_of_nonneg_left`), `field_simp [Sep.C_f_pos.ne']`
   and `hbound`.
6. `separateLarge_of_twoList`: unpack `tree_separate_large_errLE h9 h10` to
   `(c_r, d₀, hc_r, _, hbound)`, set `c := c_r / (2 * Sep.C_f)` (`0 < c` and `c * Sep.C_f < c_r`
   by `field_simp [Sep.C_f_pos.ne']; linarith`), and apply
   `LAppSeparateLargeAux.exists_pair_of_forall_errLE` with `k := TC.chooseK d` and
   `(TC.lt_twelve_mul_two_pow_chooseK d).le`.
-/

set_option autoImplicit false

open Matrix QIT

namespace Indefinite.LApp
noncomputable section

/-! ### Padded compilation and the `[S6]` contradiction step -/

namespace LAppSeparateLargeAux

/-- **`[S1]`/`[S3]` padded schedule compilation**: every tree with at most `MA` calls to `A` and
`MB` calls to `B` on each path (`1 ≤ MA ≤ MB`) is implemented by a fixed-schedule protocol whose
word is `TC.pattern MA MB ++ Sep.padWord k MA MB`, having exactly `Sep.slotsA k MA` (`= βN`) slots
of `A` and `Sep.slotsB k MB` (`= bN`) slots of `B`. -/
theorem exists_protocol_padded {d k q MA MB : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d))
    (hA : TC.boxCalls false tree ≤ MA) (hB : TC.boxCalls true tree ≤ MB)
    (h1 : 1 ≤ MA) (hle : MA ≤ MB) :
    ∃ P : TC.Protocol d (Fin 2 × Fin d) (Fin 2 × Fin d),
      P.word = TC.pattern MA MB ++ Sep.padWord k MA MB ∧
      P.countA = Sep.slotsA k MA ∧
      P.countB = Sep.slotsB k MB ∧
      P.Implements tree := by
  obtain ⟨P, hw, hI⟩ := TC.exists_protocol tree hA hB h1 hle (Sep.padWord k MA MB)
  refine ⟨P, hw, ?_, ?_, hI⟩
  · show P.slots false = Sep.slotsA k MA
    rw [P.slots_of_word hw false, TC.pattern_append_count_false, Sep.add_padWord_count_false]
  · show P.slots true = Sep.slotsB k MB
    rw [P.slots_of_word hw true, List.count_append, TC.pattern_count_true_eq,
      Sep.add_padWord_count_true k hle]

/-- **`[S3]`/`[S4]` padded compilation with `ErrLE`**: a tree with per-path counts `≤ (MA, MB)`
(`1 ≤ MA ≤ MB`) and error at most `ε` for every pair of channels yields a protocol with
`CountLE (Sep.slotsA k MA) (Sep.slotsB k MB)` and `ErrLE ε`. -/
theorem exists_protocol_padded_errLE {d k q MA MB : ℕ} [NeZero d] {M : Type} [Fintype M]
    [DecidableEq M]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d))
    (hA : TC.boxCalls false tree ≤ MA) (hB : TC.boxCalls true tree ≤ MB)
    (h1 : 1 ≤ MA) (hle : MA ≤ MB) {ε : ℝ}
    (hT : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
      (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
      TC.simulationError tree A B hA hB ≤ ε) :
    ∃ P : TC.Protocol d (Fin 2 × Fin d) (Fin 2 × Fin d),
      P.CountLE (Sep.slotsA k MA) (Sep.slotsB k MB) ∧ P.ErrLE ε := by
  obtain ⟨P, _, hcA, hcB, hI⟩ := exists_protocol_padded (k := k) tree hA hB h1 hle
  exact ⟨P, ⟨hcA.le, hcB.le⟩, TC.errLE_of_tree hT hI⟩

/-- **`[S5]` box-relabelled padded compilation with `ErrLE`**: exchanging the roles of the boxes
(`TC.errLE_relabel`) yields a protocol with `CountLE (Sep.slotsB k MB) (Sep.slotsA k MA)` (the
larger list first) and `ErrLE ε`. -/
theorem exists_protocol_padded_relabel_errLE {d k q MA MB : ℕ} [NeZero d] {M : Type} [Fintype M]
    [DecidableEq M]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d))
    (hA : TC.boxCalls false tree ≤ MA) (hB : TC.boxCalls true tree ≤ MB)
    (h1 : 1 ≤ MA) (hle : MA ≤ MB) {ε : ℝ}
    (hT : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
      (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
      TC.simulationError tree A B hA hB ≤ ε) :
    ∃ P : TC.Protocol d (Fin 2 × Fin d) (Fin 2 × Fin d),
      P.CountLE (Sep.slotsB k MB) (Sep.slotsA k MA) ∧ P.ErrLE ε := by
  obtain ⟨P, hc, hε⟩ := exists_protocol_padded_errLE (k := k) tree hA hB h1 hle hT
  exact ⟨P.relabel, TC.errLE_relabel hc hε⟩

/-- **`[S6]` contradiction step**: if every uniform error bound `ε` on `tree` satisfies
`c_r / (β b²) ≤ ε` and `0 ≤ c` with `c * C_f < c_r` (for `d ≤ 12 · 2^k`), then some pair of
complete Kraus families on `Fin d` has `c * min 1 (d²/M_A) * (min 1 (d²/M_B))² ≤ simulationError`. -/
theorem exists_pair_of_forall_errLE {d k q MA MB : ℕ} [NeZero d] {M : Type} [Fintype M]
    [DecidableEq M]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d))
    {c c_r : ℝ} (hc : 0 ≤ c) (hlt : c * Sep.C_f < c_r) (hd : d ≤ 12 * 2 ^ k)
    (hbound : ∀ ε : ℝ,
      (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        TC.simulationError tree A B hA hB ≤ ε) →
      c_r / (Sep.β k MA * Sep.b k MB ^ 2) ≤ ε) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : DecidableEq J)
      (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
      (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
      c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 ≤
        TC.simulationError tree A B hA hB := by
  by_contra hnot
  have hle : c_r / (Sep.β k MA * Sep.b k MB ^ 2) ≤
      c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 :=
    hbound _ fun {I J} _ _ _ _ A B hA hB =>
      le_of_not_ge fun hge => hnot ⟨I, J, inferInstance, inferInstance, inferInstance,
        inferInstance, A, B, hA, hB, hge⟩
  have hcf : c_r ≤ c * Sep.C_f := Sep.le_mul_C_f hd hc hle
  linarith

end LAppSeparateLargeAux

/-! ### Regime 1 and Regime 2 on `Sep` parameters (`[S4]`, `[S5]`) -/

/-- **`[S4]`, regime 1 for the padded separate-budget lists**: from `TC.Lemma9TwoList`, there are
low-range constants `cs`, `c_low > 0` and `n_low` such that whenever `6 · 2^k ≤ d`, `n_low ≤ 2^k`,
`MA ≤ MB`, and `(Sep.β k MA, Sep.b k MB)` lies in regime 1 (`β ≤ cs.α · 2^k / 2` and
`β b ≤ 4^k`), every protocol with `CountLE (Sep.slotsA k MA) (Sep.slotsB k MB)` and `ErrLE ε`
satisfies `c_low / (Sep.β k MA * Sep.b k MB ^ 2) ≤ ε`. -/
theorem regime_low_sep (h9 : TC.Lemma9TwoList) :
    ∃ (cs : TC.LowConsts) (c_low : ℝ) (n_low : ℕ), 0 < c_low ∧
      ∀ (k d MA MB : ℕ) [NeZero d], 6 * 2 ^ k ≤ d → n_low ≤ 2 ^ k → MA ≤ MB →
        Sep.β k MA ≤ cs.α * 2 ^ k / 2 ∧ Sep.β k MA * Sep.b k MB ≤ 4 ^ k →
        ∀ (P : TC.Protocol d (Fin 2 × Fin d) (Fin 2 × Fin d)),
          P.CountLE (Sep.slotsA k MA) (Sep.slotsB k MB) →
          ∀ ε : ℝ, P.ErrLE ε →
          c_low / (Sep.β k MA * Sep.b k MB ^ 2) ≤ ε := by
  obtain ⟨cs, c_low, n_low, hc, hlow⟩ := TC.regime_low h9
  refine ⟨cs, c_low, n_low, hc, fun k d MA MB _ hd hn hMAB h1 P hcount ε hε => ?_⟩
  exact hlow k d hd hn (Sep.lowParams cs k hMAB h1) P hcount ε hε

/-- **`[S5]`, regime 2 for the padded separate-budget lists (with box relabelling and padding)**:
from `TC.Lemma10TwoList`, there are `c_high > 0` and `n_high` such that for any `α ∈ (0, 1]`,
whenever `6 · 2^k ≤ d`, `n_high ≤ 2^k`, `MA ≤ MB`, and `(Sep.β k MA, Sep.b k MB)` lies in regime 2
(`4^k < β b` or `α · 2^k / 2 < β`), every protocol with
`CountLE (Sep.slotsA k MA) (Sep.slotsB k MB)` and `ErrLE ε` satisfies
`c_high * (α / 2) ^ 3 / (Sep.β k MA * Sep.b k MB ^ 2) ≤ ε`. -/
theorem regime_high_sep (h10 : TC.Lemma10TwoList) :
    ∃ (c_high : ℝ) (n_high : ℕ), 0 < c_high ∧
      ∀ {α : ℝ}, 0 < α → α ≤ 1 →
        ∀ (k d MA MB : ℕ) [NeZero d], 6 * 2 ^ k ≤ d → n_high ≤ 2 ^ k → MA ≤ MB →
          ((4 : ℝ) ^ k < Sep.β k MA * Sep.b k MB ∨ α * 2 ^ k / 2 < Sep.β k MA) →
          ∀ (P : TC.Protocol d (Fin 2 × Fin d) (Fin 2 × Fin d)),
            P.CountLE (Sep.slotsA k MA) (Sep.slotsB k MB) →
            ∀ ε : ℝ, P.ErrLE ε →
            c_high * (α / 2) ^ 3 / (Sep.β k MA * Sep.b k MB ^ 2) ≤ ε := by
  obtain ⟨csH, c_high, n_high, hc, hhigh⟩ := TC.regime_high h10
  refine ⟨c_high, n_high, hc, fun {α} hα hα1 k d MA MB _ hd hn hMAB h2 P hcount ε hε => ?_⟩
  let HP := Sep.highParams csH hα1 k hMAB h2
  have hcount' : P.relabel.CountLE HP.m HP.ℓ :=
    hcount.relabel.mono (Sep.slotsB_le_highParams_m csH hα1 k hMAB h2)
      (Sep.slotsA_le_highParams_ℓ csH hα1 k hMAB h2)
  have hε' : P.relabel.ErrLE ε := hε.relabel
  exact Sep.le_of_highParams csH hα1 k hMAB h2 hα hc.le
    (hhigh k d hd hn HP P.relabel hcount' ε hε')

/-- **`[S4]` + `[S5]` combined (protocol level)**: from `TC.Lemma9TwoList` and `TC.Lemma10TwoList`,
there are `c_r > 0` and `n₀ ≥ 1` such that for all `k, d, MA, MB` with `6 · 2^k ≤ d`, `n₀ ≤ 2^k`,
and `MA ≤ MB`, every protocol with `CountLE (Sep.slotsA k MA) (Sep.slotsB k MB)` and `ErrLE ε`
satisfies `c_r / (Sep.β k MA * Sep.b k MB ^ 2) ≤ ε`. -/
theorem protocol_separate_large (h9 : TC.Lemma9TwoList) (h10 : TC.Lemma10TwoList) :
    ∃ (c_r : ℝ) (n₀ : ℕ), 0 < c_r ∧ 1 ≤ n₀ ∧
      ∀ (k d MA MB : ℕ) [NeZero d], 6 * 2 ^ k ≤ d → n₀ ≤ 2 ^ k → MA ≤ MB →
        ∀ (P : TC.Protocol d (Fin 2 × Fin d) (Fin 2 × Fin d)),
          P.CountLE (Sep.slotsA k MA) (Sep.slotsB k MB) →
          ∀ ε : ℝ, P.ErrLE ε →
          c_r / (Sep.β k MA * Sep.b k MB ^ 2) ≤ ε := by
  obtain ⟨csL, c_low, n_low, hcL, hL⟩ := regime_low_sep h9
  obtain ⟨c_high, n_high, hcH, hH⟩ := regime_high_sep h10
  let c_r : ℝ := min c_low (c_high * (csL.α / 2) ^ 3)
  let n₀ : ℕ := max (max n_low n_high) 1
  have hα : 0 < csL.α := csL.α_pos
  have hc_r : 0 < c_r := lt_min hcL (mul_pos hcH (pow_pos (half_pos hα) 3))
  refine ⟨c_r, n₀, hc_r, le_max_right _ _, fun k d MA MB _ hd hn hMAB P hcount ε hε => ?_⟩
  have hnL : n_low ≤ 2 ^ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hnH : n_high ≤ 2 ^ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hden : 0 ≤ Sep.β k MA * Sep.b k MB ^ 2 := (Sep.β_mul_b_sq_pos k MA MB).le
  rcases Sep.regime_split csL.α k MA MB with h1 | h2
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) hden).trans
      (hL k d MA MB hd hnL hMAB h1 P hcount ε hε)
  · exact (div_le_div_of_nonneg_right (min_le_right _ _) hden).trans
      (hH hα csL.α_le_one k d MA MB hd hnH hMAB h2 P hcount ε hε)

/-! ### Adaptive trees in large dimension and `TC.SeparateLargeStatement` (`[S3]`–`[S6]`) -/

/-- **`[S1]`, `[S3]`–`[S5]` on adaptive trees (`β b²` form)**: from `TC.Lemma9TwoList` and
`TC.Lemma10TwoList`, there are `c_r > 0` and `d₀ ≥ 12` such that for `d ≥ d₀` and `1 ≤ MA ≤ MB`,
every circuit with `boxCalls false tree ≤ MA`, `boxCalls true tree ≤ MB`, and error at most `ε`
for every pair of channels satisfies `c_r / (β b²) ≤ ε` at `k = TC.chooseK d`. -/
theorem tree_separate_large_errLE (h9 : TC.Lemma9TwoList) (h10 : TC.Lemma10TwoList) :
    ∃ (c_r : ℝ) (d₀ : ℕ), 0 < c_r ∧ 12 ≤ d₀ ∧
      ∀ (d MA MB : ℕ) [NeZero d], d₀ ≤ d → 1 ≤ MA → MA ≤ MB →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
          TC.boxCalls false tree ≤ MA → TC.boxCalls true tree ≤ MB →
          ∀ ε : ℝ,
            (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
              (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
              (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
              TC.simulationError tree A B hA hB ≤ ε) →
            c_r / (Sep.β (TC.chooseK d) MA * Sep.b (TC.chooseK d) MB ^ 2) ≤ ε := by
  obtain ⟨c_r, n₀, hc_r, hn₀, hprot⟩ := protocol_separate_large h9 h10
  refine ⟨c_r, 12 * n₀, hc_r, by omega,
    fun d MA MB _ hd h1 hMAB {q} {M} _ _ tree hA hB ε hT => ?_⟩
  have hdims := Sep.dims (d := d) (n₀ := n₀) hd (by omega)
  obtain ⟨P, hcount, hε⟩ :=
    LAppSeparateLargeAux.exists_protocol_padded_errLE (k := TC.chooseK d) tree hA hB h1 hMAB hT
  exact hprot (TC.chooseK d) d MA MB hdims.1 hdims.2.2 hMAB P hcount ε hε

/-- **`[S3]`–`[S6]` on adaptive trees (rate form)**: from `TC.Lemma9TwoList` and
`TC.Lemma10TwoList`, there are `c > 0` and `d₀ ≥ 12` such that for `d ≥ d₀` and `1 ≤ MA ≤ MB`,
every circuit with `boxCalls false tree ≤ MA`, `boxCalls true tree ≤ MB`, and error at most `ε`
for every pair of channels satisfies
`c * min 1 (d²/M_A) * (min 1 (d²/M_B))² ≤ ε`. -/
theorem tree_separate_large_rate_errLE (h9 : TC.Lemma9TwoList) (h10 : TC.Lemma10TwoList) :
    ∃ (c : ℝ) (d₀ : ℕ), 0 < c ∧ 12 ≤ d₀ ∧
      ∀ (d MA MB : ℕ) [NeZero d], d₀ ≤ d → 1 ≤ MA → MA ≤ MB →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
          TC.boxCalls false tree ≤ MA → TC.boxCalls true tree ≤ MB →
          ∀ ε : ℝ,
            (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
              (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
              (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
              TC.simulationError tree A B hA hB ≤ ε) →
            c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 ≤ ε := by
  obtain ⟨c_r, d₀, hc_r, hd₀, hbound⟩ := tree_separate_large_errLE h9 h10
  refine ⟨c_r / Sep.C_f, d₀, div_pos hc_r Sep.C_f_pos, hd₀,
    fun d MA MB _ hd h1 hMAB {q} {M} _ _ tree hA hB ε hT => ?_⟩
  have hstep : c_r / Sep.C_f * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 ≤
      c_r / (Sep.β (TC.chooseK d) MA * Sep.b (TC.chooseK d) MB ^ 2) := by
    rw [Sep.mul_rate_eq]
    calc c_r / Sep.C_f * Sep.rate d MA MB
        ≤ c_r / Sep.C_f * (Sep.C_f / (Sep.β (TC.chooseK d) MA * Sep.b (TC.chooseK d) MB ^ 2)) :=
          mul_le_mul_of_nonneg_left (Sep.f_le_chooseK d MA MB) (div_pos hc_r Sep.C_f_pos).le
      _ = c_r / (Sep.β (TC.chooseK d) MA * Sep.b (TC.chooseK d) MB ^ 2) := by
          field_simp [Sep.C_f_pos.ne']
  exact hstep.trans (hbound d MA MB hd h1 hMAB tree hA hB ε hT)

/-- **Theorem 6, lower half in large dimension** (`TC.SeparateLargeStatement`, master plan 3.5 &
5.10; Appendix F `app:separate`, `[S3]`–`[S6]` for `d ≥ d₀`): from `TC.Lemma9TwoList` and
`TC.Lemma10TwoList`, there are `c > 0` and `d₀` such that for every `d ≥ d₀`, `1 ≤ MA ≤ MB`, and
every circuit on `Fin d` with at most `MA` calls to `A` and `MB` calls to `B` on each path, some
pair of complete Kraus families on `Fin d` has
`c * min 1 (d²/M_A) * (min 1 (d²/M_B))² ≤ TC.simulationError tree A B`.

Consumed by `TCFinal`, which passes it to `LAppSeparate.separate_budgets_lower_of`. -/
theorem separateLarge_of_twoList (h9 : TC.Lemma9TwoList) (h10 : TC.Lemma10TwoList) :
    TC.SeparateLargeStatement := by
  obtain ⟨c_r, d₀, hc_r, _, hbound⟩ := tree_separate_large_errLE h9 h10
  let c : ℝ := c_r / (2 * Sep.C_f)
  have hC : 0 < Sep.C_f := Sep.C_f_pos
  have hc : 0 < c := div_pos hc_r (mul_pos two_pos hC)
  have hlt : c * Sep.C_f < c_r := by
    have : c * Sep.C_f = c_r / 2 := by
      dsimp only [c]
      field_simp [hC.ne']
    linarith
  refine ⟨c, d₀, hc, fun d MA MB _ hd h1 hMAB {q} {M} _ _ tree hA hB => ?_⟩
  exact LAppSeparateLargeAux.exists_pair_of_forall_errLE (k := TC.chooseK d) tree hc.le hlt
    (TC.lt_twelve_mul_two_pow_chooseK d).le (hbound d MA MB hd h1 hMAB tree hA hB)

/-! ### Family-local separate-budget large-dimension bounds (`*_of_error`, `separateLarge_of_twoListOn`) -/

section FamilyLocal

/-- Tree-level family-local error bound on all two-list regime-1 pairs `(boxA1, boxB1)`. -/
def TreeErrOnFam1 {k d q : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d))
    (S : TC.Sectors k d) (ε : ℝ) : Prop :=
  ∀ (pA ηA pB ηB r : ℝ)
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta1 k (TC.Dat k)),
    TC.simulationError tree
      (TC.krausOf (LC.boxA1 S pA ηA θ).iso) (TC.krausOf (LC.boxB1 S pB ηB r θ).iso)
      (TC.krausOf_complete (LC.boxA1_iso S hpA hηA θ))
      (TC.krausOf_complete (LC.boxB1_iso S hpB hηB hr θ)) ≤ ε

/-- Tree-level family-local error bound on all swapped regime-2 pairs `(boxB2, boxA2)` and
`(boxB2, mixA2)`. -/
def TreeErrOnFam2Swap {k d q : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d))
    (S : TC.Sectors k d) (ε : ℝ) : Prop :=
  (∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k),
    TC.simulationError tree
      (TC.krausOf (LC.boxB2 S θ)) (TC.krausOf (LC.boxA2 S p τ H Y θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ))
      (TC.krausOf_complete (LC.boxA2_iso S hp hτ H Y θ)) ≤ ε) ∧
  (∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k),
    TC.simulationError tree
      (TC.krausOf (LC.boxB2 S θ)) (TC.krausOf (LC.mixA2 S p 0 0 0 θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ))
      (TC.krausOf_complete (LC.mixA2_iso S hp ⟨by norm_num, by norm_num⟩ 0 0 θ)) ≤ ε)

/-- A channel pair `(ΦA, ΦB)` on `Fin d` belongs to the separate-budget witness family for
`S : TC.Sectors k d` (either a two-list regime-1 pair `(boxA1, boxB1)` or a swapped regime-2
pair `(boxB2, boxA2)` or `(boxB2, mixA2)`). -/
def IsSeparateChannelPair {k d : ℕ} [NeZero d] (S : TC.Sectors k d)
    (ΦA ΦB : Channel (Fin d) (Fin d)) : Prop :=
  (∃ (pA ηA pB ηB r : ℝ)
      (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
      (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
      (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta1 k (TC.Dat k)),
      ΦA = ICO.EmbeddingChannels.krausChannel (TC.krausOf (LC.boxA1 S pA ηA θ).iso)
        (TC.krausOf_complete (LC.boxA1_iso S hpA hηA θ)) ∧
      ΦB = ICO.EmbeddingChannels.krausChannel (TC.krausOf (LC.boxB1 S pB ηB r θ).iso)
        (TC.krausOf_complete (LC.boxB1_iso S hpB hηB hr θ))) ∨
  (∃ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
      (H Y : LC.PIdx k) (θ : LC.Theta2 k),
      ΦA = ICO.EmbeddingChannels.krausChannel (TC.krausOf (LC.boxB2 S θ))
        (TC.krausOf_complete (LC.boxB2_iso S θ)) ∧
      ΦB = ICO.EmbeddingChannels.krausChannel (TC.krausOf (LC.boxA2 S p τ H Y θ))
        (TC.krausOf_complete (LC.boxA2_iso S hp hτ H Y θ))) ∨
  (∃ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k),
      ΦA = ICO.EmbeddingChannels.krausChannel (TC.krausOf (LC.boxB2 S θ))
        (TC.krausOf_complete (LC.boxB2_iso S θ)) ∧
      ΦB = ICO.EmbeddingChannels.krausChannel (TC.krausOf (LC.mixA2 S p 0 0 0 θ))
        (TC.krausOf_complete (LC.mixA2_iso S hp ⟨by norm_num, by norm_num⟩ 0 0 θ)))

theorem TreeErrOnFam1.errLEOnFam1_of_implements {k d q : ℕ} [NeZero d]
    {M : Type} [Fintype M] [DecidableEq M]
    {tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)}
    {S : TC.Sectors k d} {ε : ℝ} (hT : TreeErrOnFam1 tree S ε)
    {P : TC.Protocol d (Fin 2 × Fin d) (Fin 2 × Fin d)} (hImpl : P.Implements tree)
    (pA ηA pB ηB r : ℝ) :
    TC.ErrLEOnFam1 (TC.Dat k) P S pA ηA pB ηB r ε := by
  intro hpA hηA hpB hηB hr θ
  rw [hImpl.error_eq]
  exact hT pA ηA pB ηB r hpA hηA hpB hηB hr θ

theorem TreeErrOnFam2Swap.errLEOnFam2Swap_of_implements {k d q : ℕ} [NeZero d]
    {M : Type} [Fintype M] [DecidableEq M]
    {tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)}
    {S : TC.Sectors k d} {ε : ℝ} (hT : TreeErrOnFam2Swap tree S ε)
    {P : TC.Protocol d (Fin 2 × Fin d) (Fin 2 × Fin d)} (hImpl : P.Implements tree) (p : ℝ) :
    TC.ErrLEOnFam2Swap P S p ε := by
  refine ⟨fun hp τ hτ H Y θ => ?_, fun hp θ => ?_⟩
  · rw [hImpl.error_eq]; exact hT.1 p hp τ hτ H Y θ
  · rw [hImpl.error_eq]; exact hT.2 p hp θ

/-- **`[S4]`, regime 1 for the padded separate-budget lists (family-local)**: from
`TC.Lemma9TwoListOn` and `TC.ErrLEOnFamLow`. -/
theorem regime_low_sep_of_error (h9 : TC.Lemma9TwoListOn) :
    ∃ (cs : TC.LowConsts) (c_low : ℝ) (n_low : ℕ), 0 < c_low ∧
      ∀ (k d MA MB : ℕ) [NeZero d] (hd : 6 * 2 ^ k ≤ d), n_low ≤ 2 ^ k → ∀ (hMAB : MA ≤ MB),
        ∀ (h1 : Sep.β k MA ≤ cs.α * 2 ^ k / 2 ∧ Sep.β k MA * Sep.b k MB ≤ 4 ^ k),
        ∀ (P : TC.Protocol d (Fin 2 × Fin d) (Fin 2 × Fin d)),
          P.CountLE (Sep.slotsA k MA) (Sep.slotsB k MB) →
          ∀ ε : ℝ, TC.ErrLEOnFamLow P (TC.Sectors.std hd) (Sep.lowParams cs k hMAB h1) ε →
          c_low / (Sep.β k MA * Sep.b k MB ^ 2) ≤ ε := by
  obtain ⟨cs, c_low, n_low, hc, hlow⟩ := TC.regime_low_of_error h9
  refine ⟨cs, c_low, n_low, hc, fun k d MA MB _ hd hn hMAB h1 P hcount ε hε => ?_⟩
  exact hlow k d hd hn (Sep.lowParams cs k hMAB h1) P hcount ε hε

/-- **`[S5]`, regime 2 for the padded separate-budget lists (family-local)**: from
`TC.Lemma10TwoListOn` and `∀ p, TC.ErrLEOnFam2Swap P (TC.Sectors.std hd) p ε`. -/
theorem regime_high_sep_of_error (h10 : TC.Lemma10TwoListOn) :
    ∃ (c_high : ℝ) (n_high : ℕ), 0 < c_high ∧
      ∀ {α : ℝ}, 0 < α → α ≤ 1 →
        ∀ (k d MA MB : ℕ) [NeZero d] (hd : 6 * 2 ^ k ≤ d), n_high ≤ 2 ^ k → MA ≤ MB →
          ((4 : ℝ) ^ k < Sep.β k MA * Sep.b k MB ∨ α * 2 ^ k / 2 < Sep.β k MA) →
          ∀ (P : TC.Protocol d (Fin 2 × Fin d) (Fin 2 × Fin d)),
            P.CountLE (Sep.slotsA k MA) (Sep.slotsB k MB) →
            ∀ ε : ℝ, (∀ p : ℝ, TC.ErrLEOnFam2Swap P (TC.Sectors.std hd) p ε) →
            c_high * (α / 2) ^ 3 / (Sep.β k MA * Sep.b k MB ^ 2) ≤ ε := by
  obtain ⟨csH, c_high, n_high, hc, hhigh⟩ := TC.regime_high_of_error h10
  refine ⟨c_high, n_high, hc, fun {α} hα hα1 k d MA MB _ hd hn hMAB h2 P hcount ε hε => ?_⟩
  let HP := Sep.highParams csH hα1 k hMAB h2
  have hcount' : P.relabel.CountLE HP.m HP.ℓ :=
    hcount.relabel.mono (Sep.slotsB_le_highParams_m csH hα1 k hMAB h2)
      (Sep.slotsA_le_highParams_ℓ csH hα1 k hMAB h2)
  exact Sep.le_of_highParams csH hα1 k hMAB h2 hα hc.le
    (hhigh k d hd hn HP P.relabel hcount' ε (hε HP.p).relabel)

/-- **`[S4]` + `[S5]` combined (protocol level, family-local)**: from `TC.Lemma9TwoListOn` and
`TC.Lemma10TwoListOn`, requiring error `≤ ε` only on `fam1` and `fam2Swap`. -/
theorem protocol_separate_large_of_error (h9 : TC.Lemma9TwoListOn) (h10 : TC.Lemma10TwoListOn) :
    ∃ (c_r : ℝ) (n₀ : ℕ), 0 < c_r ∧ 1 ≤ n₀ ∧
      ∀ (k d MA MB : ℕ) [NeZero d] (hd : 6 * 2 ^ k ≤ d), n₀ ≤ 2 ^ k → MA ≤ MB →
        ∀ (P : TC.Protocol d (Fin 2 × Fin d) (Fin 2 × Fin d)),
          P.CountLE (Sep.slotsA k MA) (Sep.slotsB k MB) →
          ∀ ε : ℝ,
            (∀ pA ηA pB ηB r : ℝ, TC.ErrLEOnFam1 (TC.Dat k) P (TC.Sectors.std hd) pA ηA pB ηB r ε) →
            (∀ p : ℝ, TC.ErrLEOnFam2Swap P (TC.Sectors.std hd) p ε) →
            c_r / (Sep.β k MA * Sep.b k MB ^ 2) ≤ ε := by
  obtain ⟨csL, c_low, n_low, hcL, hL⟩ := regime_low_sep_of_error h9
  obtain ⟨c_high, n_high, hcH, hH⟩ := regime_high_sep_of_error h10
  let c_r : ℝ := min c_low (c_high * (csL.α / 2) ^ 3)
  let n₀ : ℕ := max (max n_low n_high) 1
  have hα : 0 < csL.α := csL.α_pos
  have hc_r : 0 < c_r := lt_min hcL (mul_pos hcH (pow_pos (half_pos hα) 3))
  refine ⟨c_r, n₀, hc_r, le_max_right _ _, fun k d MA MB _ hd hn hMAB P hcount ε hLow hHigh => ?_⟩
  have hnL : n_low ≤ 2 ^ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hnH : n_high ≤ 2 ^ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hden : 0 ≤ Sep.β k MA * Sep.b k MB ^ 2 := (Sep.β_mul_b_sq_pos k MA MB).le
  rcases Sep.regime_split csL.α k MA MB with h1 | h2
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) hden).trans
      (hL k d MA MB hd hnL hMAB h1 P hcount ε (hLow _ _ _ _ _))
  · exact (div_le_div_of_nonneg_right (min_le_right _ _) hden).trans
      (hH hα csL.α_le_one k d MA MB hd hnH hMAB h2 P hcount ε hHigh)

/-- **`[S1]`, `[S3]`–`[S5]` on adaptive trees (family-local)**: from `TC.Lemma9TwoListOn`,
`TC.Lemma10TwoListOn`, `TreeErrOnFam1`, and `TreeErrOnFam2Swap`. -/
theorem tree_separate_large_errLE_of_error (h9 : TC.Lemma9TwoListOn) (h10 : TC.Lemma10TwoListOn) :
    ∃ (c_r : ℝ) (d₀ : ℕ) (_ : 12 ≤ d₀), 0 < c_r ∧
      ∀ (d MA MB : ℕ) [NeZero d] (hd : d₀ ≤ d), 1 ≤ MA → MA ≤ MB →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
          TC.boxCalls false tree ≤ MA → TC.boxCalls true tree ≤ MB →
          ∀ ε : ℝ,
            TreeErrOnFam1 tree (TC.Sectors.std (TC.six_mul_two_pow_chooseK_le (by omega))) ε →
            TreeErrOnFam2Swap tree (TC.Sectors.std (TC.six_mul_two_pow_chooseK_le (by omega))) ε →
            c_r / (Sep.β (TC.chooseK d) MA * Sep.b (TC.chooseK d) MB ^ 2) ≤ ε := by
  obtain ⟨c_r, n₀, hc_r, hn₀, hprot⟩ := protocol_separate_large_of_error h9 h10
  refine ⟨c_r, 12 * n₀, by omega, hc_r,
    fun d MA MB _ hd h1 hMAB {q} {M} _ _ tree hA hB ε hT1 hT2 => ?_⟩
  have hdims := Sep.dims (d := d) (n₀ := n₀) hd (by omega)
  obtain ⟨P, _, hcA, hcB, hImpl⟩ :=
    LAppSeparateLargeAux.exists_protocol_padded (k := TC.chooseK d) tree hA hB h1 hMAB
  exact hprot (TC.chooseK d) d MA MB hdims.1 hdims.2.2 hMAB P ⟨hcA.le, hcB.le⟩ ε
    (fun pA ηA pB ηB r => hT1.errLEOnFam1_of_implements hImpl pA ηA pB ηB r)
    (fun p => hT2.errLEOnFam2Swap_of_implements hImpl p)

/-- **Theorem 6, lower half in large dimension (family-local witness form)**: from
`TC.Lemma9TwoListOn` and `TC.Lemma10TwoListOn`, for every `d ≥ d₀`, `1 ≤ MA ≤ MB`, and every
circuit with per-path call counts `≤ (MA, MB)`, there is a witness pair of complete Kraus families
**in `IsSeparateChannelPair`** (`fam1 ∪ fam2Swap` on `TC.Sectors.std`) achieving
`c * min 1 (d²/MA) * (min 1 (d²/MB))² ≤ TC.simulationError tree A B`. -/
theorem separateLarge_of_twoListOn (h9 : TC.Lemma9TwoListOn) (h10 : TC.Lemma10TwoListOn) :
    ∃ (c : ℝ) (d₀ : ℕ) (_ : 12 ≤ d₀), 0 < c ∧
      ∀ (d MA MB : ℕ) [NeZero d] (hd : d₀ ≤ d), 1 ≤ MA → MA ≤ MB →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
          TC.boxCalls false tree ≤ MA → TC.boxCalls true tree ≤ MB →
          ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : DecidableEq J)
            (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
            (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
            IsSeparateChannelPair (TC.Sectors.std (TC.six_mul_two_pow_chooseK_le (by omega)))
              (ICO.EmbeddingChannels.krausChannel A hA)
              (ICO.EmbeddingChannels.krausChannel B hB) ∧
            c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 ≤
              TC.simulationError tree A B hA hB := by
  obtain ⟨c_r, d₀, hd₀, hc_r, hbound⟩ := tree_separate_large_errLE_of_error h9 h10
  let c : ℝ := c_r / (2 * Sep.C_f)
  have hC : 0 < Sep.C_f := Sep.C_f_pos
  have hc : 0 < c := div_pos hc_r (mul_pos two_pos hC)
  have hlt : c * Sep.C_f < c_r := by
    have : c * Sep.C_f = c_r / 2 := by
      dsimp only [c]; field_simp [hC.ne']
    linarith
  refine ⟨c, d₀, hd₀, hc, fun d MA MB _ hd h1 hMAB {q} {M} _ _ tree hA hB => ?_⟩
  by_contra hnot
  set S := TC.Sectors.std (TC.six_mul_two_pow_chooseK_le (d := d) (by omega))
  set ε : ℝ := c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2
  have hT1 : TreeErrOnFam1 tree S ε := fun pA ηA pB ηB r hpA hηA hpB hηB hr θ =>
    le_of_not_ge fun hge => hnot ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance,
      _, _, _, _, Or.inl ⟨pA, ηA, pB, ηB, r, hpA, hηA, hpB, hηB, hr, θ, rfl, rfl⟩, hge⟩
  have hT2 : TreeErrOnFam2Swap tree S ε :=
    ⟨fun p hp τ hτ H Y θ =>
      le_of_not_ge fun hge => hnot ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance,
        _, _, _, _, Or.inr (Or.inl ⟨p, hp, τ, hτ, H, Y, θ, rfl, rfl⟩), hge⟩,
     fun p hp θ =>
      le_of_not_ge fun hge => hnot ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance,
        _, _, _, _, Or.inr (Or.inr ⟨p, hp, θ, rfl, rfl⟩), hge⟩⟩
  have hle : c_r / (Sep.β (TC.chooseK d) MA * Sep.b (TC.chooseK d) MB ^ 2) ≤ ε :=
    hbound d MA MB hd h1 hMAB tree hA hB ε hT1 hT2
  have hcf : c_r ≤ c * Sep.C_f :=
    Sep.le_mul_C_f (TC.lt_twelve_mul_two_pow_chooseK d).le hc.le hle
  linarith

end FamilyLocal

end
end Indefinite.LApp
