import Indefinite.LCGadget
import Indefinite.LCSmallDim
import Indefinite.TCLowerProps

/-!
# LC glue: the lower bound of Theorem 2 from the pairs bound (`LCMain`)

**Paper.**  Theorem 2 (`thm:simulation-summary`, Section 1, `intro.tex`), lower half: for `d ≥ 2`
and `0 < ε < 1/2`, `Q_ε(d) = Ω(d²/ε^{1/3})`; "the constants are uniform when `ε` stays a fixed
distance below `1/2`", and "the lower bound holds even when `A = B` and the control starts in
`|+⟩`".  After the theorem: "for general channels on `ℓ` qubits the cost is `Θ(4^ℓ)` at fixed
`0 < ε < 1/2`".  The proof ends in Appendix B (`force.tex`, `sec:completion`, "Completing the
lower bound"): `eq:goallb` (Section 3, from Lemma 4) for small errors and the fixed-error bound
`Ω_μ(n²)` (Appendix C, `app:fixed`) for the remaining errors give the bound on `6n` levels; the
selector ("Finally we can store the choice of box in the input to a single channel …") turns a
circuit for identical boxes with control `|+⟩` on `d` levels into a circuit for two boxes on
`⌊d/2⌋` levels with the same calls; "Take a power of two `n` with `12n ≤ d < 24n`"; "For
bounded `d` use Proposition 8"; "Zero calls incur error at least `1/2`".

**Plan.**  Tier C outline Part 5.4, row `LCMain` (`lower_bound_plus_of (h :
PairsBoundStatement)`, `lower_bound_of`, `qubits_lower_of`; LC C56, C58–C60), Part 3.1 items 3–4
(the primed theorems of `TCFinal` and the bridges of `QueryCost.lean`), Part 3.5 (the interface
`TC.PairsBoundStatement`, proved in `LCPairs` and used here), Part 5.12, Part 8.2 (milestone
M2), issues P45, P48–P50 and P57.  Source plan lower-bound outline: §5.5 (`LCMain`; the master
plan replaces its three hypotheses `h9 h10 hfix` by the single `TC.PairsBoundStatement`, which
`LCPairs` derives from them), claims C56 and C58–C60 of §1.H with their proofs in §2.A, §1.I
item 6 (the constants) and flags FL-8, FL-11, FL-12, FL-29.  Imports `LCGadget` (the selector
reduction, C52: `reduceTree`, `reduceTree_errLE`), `LCSmallDim` (bounded `d`, C54–C55:
`small_dim_lower_bound`) and `TCLowerProps` (`PairsBoundStatement`).  Consumer: `TCFinal`.

## Conventions

* Circuits are October trees `ICO.BudgetQueryTree.Tree (Fin d × M) O q B` (query register
  `Fin d × M` with an arbitrary finite memory `M : Type`, output `O`, input `B`, budget `q`).
  The budget bounds the calls on every path (`Tree.stop` exists at every budget), so a lower
  bound on `q` is a lower bound on the worst-case number of calls.
  * A *full* tree has `O = B = Fin 2 × Fin d` (control ⊗ target); its error is
    `TC.simulationError tree A B hA hB = ½‖QC[A,B] - SW[A,B]‖_◇` (`TCBase`).
  * A *plus* tree has `O = Fin 2 × Fin d` and `B = Fin d` (it receives only the target); both
    boxes are the same channel, and its error `TC.plusError tree A hA` is the half diamond
    distance to `plusSwitchChannel A A`.  The frozen `simulation_lower_bound_plus` states this
    quantity inline; the inline hypothesis is definitionally `TC.plusError tree A hA ≤ ε`, so it
    can be passed as it is to the lemmas below and to `LCSmallDim`, `LCGadget`.
* "Error at most `ε` for all pairs" quantifies over all complete Kraus families on `Fin d`
  (index types `I J : Type`), as in the frozen statements and in `TC.PairsBoundStatement`.
* `[NeZero d]` supplies `Nonempty (Fin d)` for the diamond distance; `2 ≤ d` is a separate
  hypothesis, as in the frozen statements.  After the selector the dimension is `d / 2`, with
  `NeZero (d / 2)` from `neZero_half_of_two_le` (`LCSelectorA`).
* `n = 2^k` and `N = n² = 4^k`; the constants are existential (master plan 3.4).

## Main statements

* Arithmetic of the dimension choice (C58 step 3; namespace `LCMainAux`, all proved):
  `exists_level` (for `d ≥ 24·2^{j₀}` the level `k = Nat.log 2 (d / 2 / 6)` has `j₀ ≤ k`,
  `6·2^k ≤ d / 2` and `d < 24·2^k`), `sq_le_of_lt` (`d < 24·2^k` gives `d² ≤ 576·4^k`) and
  `scale_le` (`cP·4^k/ε^{1/3} ≤ q` and `d² ≤ 576·4^k` give `(cP/576)·d²/ε^{1/3} ≤ q`).
* **C56** (full from plus; all proved): `plusEmb d : Fin d ↪ Fin 2 × Fin d` (`x ↦ (0, x)`),
  `plusTree T = prepend Enc₊ T` (prepare the control in `|+⟩` in front of a full tree, same
  budget and memory), `plusTree_channel`, `plusError_plusTree_le`
  (`plusError (plusTree T) A ≤ simulationError T A A`) and `plusTree_plusError_le_of` (error at
  most `ε` for all pairs gives plus error at most `ε` for every channel).
* `large_dim_plus` (**C58 step 3**): from `TC.PairsBoundStatement`, for every margin
  `μ ∈ (0, 1/2)` there are `c > 0` and `d₀` such that every plus tree on `Fin d`, `d ≥ d₀`, with
  plus error at most `ε ∈ (0, 1/2 - μ]` for every channel has `c·d²/ε^{1/3} ≤ q`
  (`c = cP/576`, `d₀ = 24·2^{j₀}`).
* `lower_bound_plus_of` (**C58**, Theorem 2's lower bound for `A = B` and control `|+⟩`): the
  verbatim body of the frozen `simulation_lower_bound_plus`, from `TC.PairsBoundStatement`.
* `lower_bound_of` (**C59**): the verbatim body of the frozen `simulation_lower_bound` (with
  `TC.simulationError`), from `lower_bound_plus_of` and C56, with the same constant.
* `qubits_lower_of` (**C60**): the lower conjunct of the frozen `qubits_query_cost`: for fixed
  `0 < ε < 1/2` there is `c > 0` with `c·4^ℓ ≤ q` for every circuit on `ℓ ≥ 1` qubits
  (`Fin (2^ℓ)`) whose error is at most `ε` for all pairs.

## How `TCFinal` uses this (master plan 3.1, 5.12)

With `pairsBound : TC.PairsBoundStatement` (from `LCPairs`):
* `TC.simulation_lower_bound_plus' := LC.lower_bound_plus_of pairsBound` (the statement of
  `lower_bound_plus_of` uses no `QueryCost` definition, so the bridge is `exact`);
* `TC.simulation_lower_bound' := LC.lower_bound_of pairsBound` (`TC.simulationError` is the
  mirror of `simulationError`, so the bridge is `exact`);
* `TC.qubits_lower' ε hε0 hε1 := LC.qubits_lower_of pairsBound ε hε0 hε1`; the bridge of
  `qubits_query_cost` is `⟨c, C, hc, fun ℓ hℓ => ⟨upper ℓ hℓ, lower ℓ hℓ⟩⟩`.

## Proof routes

Two steps connect the pair bound to the final lower bound.
* `large_dim_plus`: `obtain ⟨cP, j₀, hcP, hj₀, hpairs⟩ := h μ hμ hμ'`; take `c = cP / 576` and
  `d₀ = 24 * 2 ^ j₀`.  Given `d ≥ d₀`: `LCMainAux.exists_level` gives `k`; `2 ≤ d`
  (`Nat.one_le_two_pow`, `omega`); `haveI : NeZero (d / 2) := neZero_half_of_two_le _`; apply
  `hpairs k (d / 2) hjk hkD (reduceTree tree) ε hε hεμ (reduceTree_errLE tree htree)` and close
  with `LCMainAux.scale_le hcP hε (LCMainAux.sq_le_of_lt hdk)`.
* `lower_bound_plus_of` (lower-core §5.5 and §1.I item 6): `μ := min δ (1/4)` (so `0 < μ < 1/2`
  and `μ ≤ δ`; FL-29, P45); `⟨cL, d₀, …⟩ := large_dim_plus h …`;
  `⟨cS, …⟩ := small_dim_lower_bound d₀`; `c := min cS cL`.  Split by `le_or_gt d d₀`.
  Case `d ≤ d₀`: `small_dim_lower_bound` (with `ε < 1/2` from `ε ≤ 1/2 - δ`; the case `q = 0`
  is inside it, by `plus_q_pos`); case `d₀ < d`: `large_dim_plus` (with
  `ε ≤ 1/2 - δ ≤ 1/2 - μ`).  Close both with
  `div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_… _ _) (sq_nonneg _))`.

-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite.LC
noncomputable section

/-! ### Arithmetic of the dimension choice (C58 step 3) -/

namespace LCMainAux

/-- **The level after the selector** (C58 step 3; lower-core §2.A, `[Lean]`: `n` is the largest
power of two with `6n ≤ d / 2`, `k = Nat.log 2 (d / 2 / 6)`).  If `d ≥ 24·2^{j₀}`, then
`k ≥ j₀` (in fact `k ≥ j₀ + 1`), `6·2^k ≤ d / 2` and, by maximality, `d / 2 < 12·2^k`, so
`d < 24·2^k`. -/
theorem exists_level {j₀ d : ℕ} (hd : 24 * 2 ^ j₀ ≤ d) :
    ∃ k : ℕ, j₀ ≤ k ∧ 6 * 2 ^ k ≤ d / 2 ∧ d < 24 * 2 ^ k := by
  have hpow : 1 ≤ 2 ^ j₀ := Nat.one_le_two_pow
  have hx : 2 ^ (j₀ + 1) ≤ d / 2 / 6 := by
    rw [Nat.pow_succ]
    omega
  refine ⟨Nat.log 2 (d / 2 / 6), ?_, ?_, ?_⟩
  · have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hx
    omega
  · have := Nat.pow_log_le_self 2 (show d / 2 / 6 ≠ 0 by omega)
    omega
  · have h3 : d / 2 / 6 < 2 ^ (Nat.log 2 (d / 2 / 6) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    rw [Nat.pow_succ] at h3
    omega

/-- `d < 24·2^k` gives `d² ≤ 576·4^k` (C58 step 3: `d² ≤ 576·N`). -/
theorem sq_le_of_lt {d k : ℕ} (h : d < 24 * 2 ^ k) : (d : ℝ) ^ 2 ≤ 576 * 4 ^ k := by
  have h1 : (d : ℝ) ≤ 24 * 2 ^ k := by exact_mod_cast h.le
  calc (d : ℝ) ^ 2 ≤ (24 * 2 ^ k) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    _ = 576 * 4 ^ k := by rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num

/-- The final real arithmetic of C58 step 3: `cP·4^k/ε^{1/3} ≤ q` and `d² ≤ 576·4^k` give
`(cP/576)·d²/ε^{1/3} ≤ q`. -/
theorem scale_le {cP ε : ℝ} {d k q : ℕ} (hcP : 0 < cP) (hε : 0 < ε)
    (hd : (d : ℝ) ^ 2 ≤ 576 * 4 ^ k) (hq : cP * 4 ^ k / ε ^ ((1 : ℝ) / 3) ≤ q) :
    cP / 576 * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ q := by
  refine le_trans (div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hε _).le) hq
  calc cP / 576 * (d : ℝ) ^ 2 ≤ cP / 576 * (576 * 4 ^ k) :=
        mul_le_mul_of_nonneg_left hd (div_pos hcP (by norm_num)).le
    _ = cP * 4 ^ k := by ring

end LCMainAux

/-! ### From full trees to plus trees (C56) -/

section Plus

variable {d : ℕ} {M : Type} [Fintype M] [DecidableEq M] {q : ℕ}

/-- The embedding `x ↦ (0, x)` of the target into control ⊗ target: the input of `Enc₊`
embeds into its output (C56 step 3). -/
def plusEmb (d : ℕ) : Fin d ↪ Fin 2 × Fin d :=
  ⟨fun x => ((0 : Fin 2), x), fun _ _ h => congrArg Prod.snd h⟩

/-- **The plus tree of a full tree** (C56 step 1): prepare the control in `|+⟩` (the channel
`Enc₊ = encPlus d`, `|t⟩ ↦ |+⟩|t⟩`) in front of `T`.  It receives only the target and has the
same memory and the same budget `q`. -/
def plusTree (T : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)) :
    ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d) :=
  ICO.C6ChoiceCompiler.prepend (encPlus d) T

/-- The channel of the plus tree, for arbitrary boxes: `T(F, G) ∘ Enc₊`. -/
theorem plusTree_channel
    (T : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d))
    (F G : Channel (Fin d × M) (Fin d × M)) :
    (plusTree T).channel F G = (T.channel F G).comp (encPlus d) :=
  TC.tree_prepend_channel (encPlus d) T F G

/-- **C56 (full from plus).**  The plus error of `plusTree T` at `A` is at most the error of `T`
at the pair `(A, A)`: both channels of the plus error are those of the full error after `Enc₊`
(`plusTree_channel`, `plusSwitch_eq_comp`), and pre-processing by `Enc₊`, whose input embeds into
its output (`plusEmb`), cannot increase the diamond distance. -/
theorem plusError_plusTree_le [NeZero d]
    (T : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d))
    {I : Type} [Fintype I] [DecidableEq I] (A : I → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) :
    TC.plusError (plusTree T) A hA ≤ TC.simulationError T A A hA hA := by
  unfold TC.plusError TC.simulationError
  rw [plusTree_channel, plusSwitch_eq_comp A A hA hA]
  exact TC.diamond_precompose_le_of_embedding (plusEmb d) _ _ (encPlus d)

/-- **C56, step 4** (the form used by `lower_bound_of`): if the full tree `T` has error at most
`ε` for every pair of channels, then `plusTree T` has plus error at most `ε` for every channel
(instantiate the pair hypothesis at `B := A`). -/
theorem plusTree_plusError_le_of [NeZero d]
    (T : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)) {ε : ℝ}
    (h : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
      (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
      TC.simulationError T A B hA hB ≤ ε) :
    ∀ {I : Type} [Fintype I] [DecidableEq I] (A : I → CMatrix (Fin d))
      (hA : ∑ i, (A i)ᴴ * A i = 1), TC.plusError (plusTree T) A hA ≤ ε := by
  intro I _ _ A hA
  exact (plusError_plusTree_le T A hA).trans (h A A hA hA)

end Plus

/-! ### Large dimension: the selector and the pairs bound (C58 step 3) -/

/-- **C58 step 3** (large `d`).  Assume `TC.PairsBoundStatement`.  For every margin
`μ ∈ (0, 1/2)` there are `c > 0` and `d₀` such that every plus tree on `Fin d` with `d ≥ d₀`
(any memory `M`, any budget `q`) whose plus error is at most `ε` for every channel, where
`0 < ε ≤ 1/2 - μ`, has `c·d²/ε^{1/3} ≤ q`.

Proof (lower-core §2.A, C58 step 3; FL-12): `(cP, j₀)` from the pairs bound at `μ`,
`c = cP/576`, `d₀ = 24·2^{j₀}`.  The selector reduction `reduceTree` (`LCGadget`, C52) turns the
plus tree into a full tree on `Fin (d / 2)` of the same budget with error at most `ε` for all
pairs (`reduceTree_errLE`); the level `k` of `LCMainAux.exists_level` has `j₀ ≤ k` and
`6·2^k ≤ d / 2`, so the pairs bound gives `cP·4^k/ε^{1/3} ≤ q`; and `d² ≤ 576·4^k`
(`LCMainAux.sq_le_of_lt`, `LCMainAux.scale_le`). -/
theorem large_dim_plus (h : TC.PairsBoundStatement) {μ : ℝ} (hμ : 0 < μ) (hμ' : μ < 1 / 2) :
    ∃ (c : ℝ) (d₀ : ℕ), 0 < c ∧
      ∀ (d : ℕ) [NeZero d], d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 - μ →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)),
          (∀ {I : Type} [Fintype I] [DecidableEq I] (A : I → CMatrix (Fin d))
            (hA : ∑ i, (A i)ᴴ * A i = 1), TC.plusError tree A hA ≤ ε) →
          c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ q := by
  obtain ⟨cP, j₀, hcP, _hj₀, hpairs⟩ := h μ hμ hμ'
  refine ⟨cP / 576, 24 * 2 ^ j₀, div_pos hcP (by norm_num), ?_⟩
  intro d _ hd ε hε hεμ q M _ _ tree htree
  obtain ⟨k, hjk, hkD, hdk⟩ := LCMainAux.exists_level hd
  have hpow : 1 ≤ 2 ^ j₀ := Nat.one_le_two_pow
  have hd2 : 2 ≤ d := by omega
  haveI : NeZero (d / 2) := neZero_half_of_two_le hd2
  have hq := hpairs k (d / 2) hjk hkD (reduceTree tree) ε hε hεμ (reduceTree_errLE tree htree)
  exact LCMainAux.scale_le hcP hε (LCMainAux.sq_le_of_lt hdk) hq

/-! ### Theorem 2's lower bound (C58–C60) -/

/-- **Theorem 2, lower bound for `A = B` and control `|+⟩`** (C58), from the pairs bound.  This
is the verbatim body of the frozen `simulation_lower_bound_plus`: for every `δ > 0` there is
`c > 0` such that every circuit on `Fin d` (`d ≥ 2`) that receives only the target and whose
error against `plusSwitchChannel A A` is at most `ε ∈ (0, 1/2 - δ]` for every channel `A` makes
at least `c·d²/ε^{1/3}` calls.

Proof (lower-core §5.5 and §1.I item 6): `μ := min δ (1/4)`; `large_dim_plus` at `μ` gives
`(cL, d₀)`; `small_dim_lower_bound d₀` (`LCSmallDim`: Proposition 8 and zero calls) gives `cS`;
`c := min cS cL`.  Split on `d ≤ d₀`. -/
theorem lower_bound_plus_of (h : TC.PairsBoundStatement) :
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ε : ℝ, 0 < ε →
      ε ≤ 1 / 2 - δ → ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)),
        (∀ {I : Type} [Fintype I] [DecidableEq I] (A : I → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1),
          (tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
              (ICO.AllChannelDilation.oracleChannel (M := M) A hA)).diamondTraceDistance
            (plusSwitchChannel A A hA hA) ≤ ε) →
        c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ q := by
  intro δ hδ
  let μ : ℝ := min δ (1 / 4)
  have hμ : 0 < μ := lt_min hδ (by norm_num)
  have hμ' : μ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨cL, d₀, hcL, hlarge⟩ := large_dim_plus h hμ hμ'
  obtain ⟨cS, hcS, hsmall⟩ := small_dim_lower_bound d₀
  refine ⟨min cS cL, lt_min hcS hcL, ?_⟩
  intro d _ hd ε hε hεδ q M _ _ tree htree
  rcases le_or_gt d d₀ with hdd₀ | hdd₀
  · refine le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (Real.rpow_pos_of_pos hε _).le) ?_
    exact hsmall d hd hdd₀ ε hε (by linarith) tree htree
  · have hεμ : ε ≤ 1 / 2 - μ := by
      have : μ ≤ δ := min_le_left _ _
      linarith
    refine le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
        (Real.rpow_pos_of_pos hε _).le) ?_
    exact hlarge d hdd₀.le ε hε hεμ tree htree

/-- **Theorem 2, lower bound** (C59), from the pairs bound.  This is the verbatim body of the
frozen `simulation_lower_bound`, with the mirror `TC.simulationError`: for every `δ > 0` there is
`c > 0` such that every circuit on `Fin d` (`d ≥ 2`) whose error is at most `ε ∈ (0, 1/2 - δ]`
for every pair of channels makes at least `c·d²/ε^{1/3}` calls.  Same constant as
`lower_bound_plus_of`, applied to `plusTree tree` (C56), which has the same budget. -/
theorem lower_bound_of (h : TC.PairsBoundStatement) :
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ε : ℝ, 0 < ε →
      ε ≤ 1 / 2 - δ → ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
        (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          TC.simulationError tree A B hA hB ≤ ε) →
        c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ q := by
  intro δ hδ
  obtain ⟨c, hc, hplus⟩ := lower_bound_plus_of h δ hδ
  refine ⟨c, hc, ?_⟩
  intro d _ hd ε hε hεδ q M _ _ tree htree
  exact hplus d hd ε hε hεδ (plusTree tree) (plusTree_plusError_le_of tree htree)

/-- **`ℓ` qubits, lower half** (C60), from the pairs bound.  This is the lower conjunct of the
frozen `qubits_query_cost`, with the mirror `TC.simulationError`: for fixed `0 < ε < 1/2` there
is `c > 0` such that every circuit on `ℓ ≥ 1` qubits (`d = 2^ℓ`) whose error is at most `ε` for
every pair of channels makes at least `c·4^ℓ` calls.  Apply `lower_bound_of` with
`δ = 1/2 - ε`; then `d² = 4^ℓ` and `ε^{1/3} ≤ 1`. -/
theorem qubits_lower_of (h : TC.PairsBoundStatement) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin (2 ^ ℓ) × M) (Fin 2 × Fin (2 ^ ℓ)) q
          (Fin 2 × Fin (2 ^ ℓ))),
        (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (A : I → CMatrix (Fin (2 ^ ℓ))) (B : J → CMatrix (Fin (2 ^ ℓ)))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          TC.simulationError tree A B hA hB ≤ ε) →
        c * 4 ^ ℓ ≤ q := by
  obtain ⟨c, hc, hlb⟩ := lower_bound_of h (1 / 2 - ε) (by linarith)
  refine ⟨c, hc, ?_⟩
  intro ℓ hℓ q M _ _ tree htree
  have hd : 2 ≤ 2 ^ ℓ := Nat.le_self_pow (by omega) 2
  have hq := hlb (2 ^ ℓ) hd ε hε0 (by linarith) tree htree
  have h4 : ((2 ^ ℓ : ℕ) : ℝ) ^ 2 = 4 ^ ℓ := by
    push_cast
    rw [← pow_mul, mul_comm ℓ 2, pow_mul]
    norm_num
  calc c * 4 ^ ℓ = c * ((2 ^ ℓ : ℕ) : ℝ) ^ 2 := by rw [h4]
    _ ≤ c * ((2 ^ ℓ : ℕ) : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) :=
        le_div_self (mul_nonneg hc.le (sq_nonneg _)) (Real.rpow_pos_of_pos hε0 _)
          (Real.rpow_le_one hε0.le (by linarith) (by norm_num))
    _ ≤ q := hq

end
end Indefinite.LC
