import Indefinite.TCDiamondOps
import Indefinite.QubitCubic

/-!
# LC glue: Theorem 2 for bounded `d`, and circuits without calls (`LCSmallDim`)

**Paper.** Theorem 2 (`thm:simulation-summary`, Section 1, `intro.tex`), lower half: for `d ≥ 2`
and `0 < ε < 1/2`, `Q_ε(d) = Ω(d²/ε^{1/3})`, with constants uniform while `ε` stays a fixed
distance below `1/2`, and "the lower bound holds even when `A = B` and the control starts in
`|+⟩`".  Its proof ends in Appendix B (`force.tex`, `sec:completion`): "For bounded `d` use
Proposition 8.  Zero calls incur error at least `1/2` by comparing identical boxes `I` with
identical boxes `U` satisfying `U²|0⟩ = |1⟩`" (also Section 3, `lower.tex`: "use Appendix A for
bounded `d`").  Proposition 8 (`prop:qubit`, Appendix A, `bit.tex`): for `d ≥ 2` and `q ≥ 1` the
worst-case error of a `q`-call circuit is `Ω(q^{-3})`, even for identical channels of Kraus rank
at most two, control `|+⟩` and a fixed Bell pair on two target levels with an untouched
reference.

**Plan.** Tier C outline Part 5.4, row `LCSmallDim` ("`plus_q_pos` (`zero_call_error`);
`small_dim` from `qubit_cubic_lower_bound` with the reference-embedding conversion (FL-11)"),
resolution R19 (Proposition 8 is proved: `Indefinite.qubit_cubic_lower_bound`), requirement X21
and gap P50.  Source plan lower-bound outline: §5.5 (`LCSmallDim`), claims C54 (bounded `d`)
and C55 (zero calls) of §1.H with their proofs in §2.A (C55, the reference-embedding lemma, C54),
§1.I item 6 (`c := min(c₈^{1/3}/d₀², c_P/576)`) and flags FL-11, FL-14.  Consumer: `LCMain`
(claim C58, `lower_bound_plus_of`: the case `d < d₀`, where `d₀ = 24·2^{j₀}`).

## Conventions

* Circuits for the plus form are October trees
  `ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)`: they receive only the target,
  both boxes are the same channel `A ⊗ id_M`, and the budget `q` bounds the calls on every path.
* `TC.plusError tree A hA` (`TCBase`) is the half diamond distance between
  `tree.channel (oracle A) (oracle A)` and `plusSwitchChannel A A hA hA`.  It is definitionally the
  inline hypothesis of the frozen `simulation_lower_bound_plus`, so that hypothesis can be passed
  to the theorems below as it is.
* "Plus error at most `ε` for every channel" is the hypothesis
  `∀ {I : Type} [Fintype I] [DecidableEq I] A hA, TC.plusError tree A hA ≤ ε`, over all complete
  Kraus families on `Fin d` (as in the frozen statement).
* `[NeZero d]` supplies the `Nonempty (Fin d)` that the diamond distance needs; `2 ≤ d` is assumed
  separately, as in the frozen statements.  The memory `M` is any finite type in `Type`.
* Proposition 8 bounds a trace distance on `bellPairInput d hd : State (Fin d × Fin 2)`, whose
  reference is a qubit, while QIT's diamond distance uses the reference `Fin d`.  The reference
  qubit embeds into the target levels `0, 1` (`Fin.castLEEmb hd : Fin 2 ↪ Fin d`), and
  `TC.td_le_diamond_of_embedding` (`TCDiamondOps`) converts (FL-11, P50).

## Main statements

* `bellPair_td_le_diamond` (FL-11): the trace distance of two channels on the Bell-pair input of
  Proposition 8 is at most their diamond distance.
* `qubit_cubic_plusError` (C54): there is `c₈ > 0` such that for `d ≥ 2`, `q ≥ 1` and every plus
  tree of budget `q`, some complete `K : Fin 2 → CMatrix (Fin d)` has
  `c₈/q³ ≤ TC.plusError tree K hK`.
* `plus_q_pos` (C55, FL-14): plus error at most `ε < 1/2` for every channel forces `q ≥ 1`
  (`zero_call_error`).
* `small_dim` (C54 with the arithmetic of §2.A): for `q ≥ 1` and `ε > 0`, plus error at most `ε`
  for every channel gives `c₈^{1/3}/ε^{1/3} ≤ q`.  `small_dim_of_lt_half` replaces `q ≥ 1` by
  `ε < 1/2` (through `plus_q_pos`).
* `small_dim_lower_bound` (C58 for `d ≤ d₀`): for every `d₀` there is `c > 0` such that
  `c·d²/ε^{1/3} ≤ q` for `2 ≤ d ≤ d₀`, `0 < ε < 1/2` and every plus tree with plus error at most
  `ε` for every channel.  The constant is `c₈^{1/3}/(d₀² + 1)`.
* `LCSmallDimAux.cbrt_div_le_of_div_cube_le`: `c/q³ ≤ ε` with `q ≥ 1` gives
  `c^{1/3}/ε^{1/3} ≤ q`.

How `LCMain` uses them (lower-core §5.5, proof of `lower_bound_plus_of`): given `δ > 0`, put
`μ := min δ (1/4)`, take `(c_P, j₀)` from `PairsBoundStatement` and `d₀ := 24·2^{j₀}`, take `c_s`
from `small_dim_lower_bound d₀` and set `c := min c_s (c_P/576)`.  For `d < d₀` the bound follows
from `small_dim_lower_bound` (with `ε < 1/2` from `ε ≤ 1/2 - δ`) and `c ≤ c_s`; for `d ≥ d₀` it
follows from the selector reduction (`LCGadget`) and the pairs bound.
-/

set_option autoImplicit false

open Matrix QIT

namespace Indefinite.LC
noncomputable section

/-! ### Arithmetic (C54 step 3) -/

namespace LCSmallDimAux

/-- `c/q³ ≤ ε` with `q ≥ 1` and `ε > 0` gives `c^{1/3}/ε^{1/3} ≤ q` (C54 step 3: `q³ ≥ c/ε`). -/
theorem cbrt_div_le_of_div_cube_le {c ε : ℝ} {q : ℕ} (hc : 0 ≤ c) (hε : 0 < ε) (hq : 1 ≤ q)
    (h : c / (q : ℝ) ^ 3 ≤ ε) : c ^ ((1 : ℝ) / 3) / ε ^ ((1 : ℝ) / 3) ≤ q := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have h1 : c ≤ ε * (q : ℝ) ^ 3 := (div_le_iff₀ (pow_pos hq0 3)).mp h
  have h2 : (ε * (q : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = ε ^ ((1 : ℝ) / 3) * q := by
    rw [Real.mul_rpow hε.le (pow_pos hq0 3).le, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hε _), mul_comm (q : ℝ), ← h2]
  exact Real.rpow_le_rpow hc h1 (by norm_num)

end LCSmallDimAux

/-! ### The reference of Proposition 8 (FL-11, P50) -/

/-- **Reference embedding for Proposition 8** (FL-11, P50; lower-core §2.A, C54 step 2).  The
reference qubit of `bellPairInput` embeds into the target levels `0, 1`
(`Fin.castLEEmb hd : Fin 2 ↪ Fin d`), so the trace distance of the outputs of `Φ ⊗ id` and
`Ψ ⊗ id` on the Bell-pair input is at most the diamond distance `◇(Φ, Ψ)`, whose reference is
`Fin d`. -/
theorem bellPair_td_le_diamond {d : ℕ} [NeZero d] (hd : 2 ≤ d) {b : Type} [Fintype b]
    [DecidableEq b] (Φ Ψ : Channel (Fin d) b) :
    ((Φ.prod (Channel.idChannel (Fin 2))).applyState (bellPairInput d hd)).normalizedTraceDistance
        ((Ψ.prod (Channel.idChannel (Fin 2))).applyState (bellPairInput d hd)) ≤
      Φ.diamondTraceDistance Ψ :=
  TC.td_le_diamond_of_embedding (Fin.castLEEmb hd) Φ Ψ (bellPairInput d hd)

/-! ### Proposition 8 as a bound on the plus error (C54) -/

/-- **C54** (Proposition 8, `prop:qubit`, in diamond form).  There is `c₈ > 0` such that for every
`d ≥ 2`, memory `M`, `q ≥ 1` and plus tree of budget `q`, some channel with Kraus operators
`K : Fin 2 → CMatrix (Fin d)` (Kraus rank at most two), used in both slots, has plus error at
least `c₈/q³`.  This is `qubit_cubic_lower_bound` followed by `bellPair_td_le_diamond`. -/
theorem qubit_cubic_plusError :
    ∃ c₈ : ℝ, 0 < c₈ ∧
      ∀ {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ} [NeZero d], 2 ≤ d → 1 ≤ q →
        ∀ tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d),
          ∃ (K : Fin 2 → CMatrix (Fin d)) (hK : ∑ j, (K j)ᴴ * K j = 1),
            c₈ / (q : ℝ) ^ 3 ≤ TC.plusError tree K hK := by
  obtain ⟨c, hc, h⟩ := qubit_cubic_lower_bound
  refine ⟨c, hc, ?_⟩
  intro M _ _ d q _ hd hq tree
  obtain ⟨K, hK, hle⟩ := h hd hq tree
  exact ⟨K, hK, hle.trans (bellPair_td_le_diamond hd _ _)⟩

/-! ### Circuits without calls (C55) -/

/-- **C55** (zero calls; FL-14).  If a plus tree has plus error at most `ε < 1/2` for every
channel, then its budget is at least one: with budget `0`, `zero_call_error` gives a unitary `U`
(Kraus index `Unit`) whose plus error is at least `1/2`. -/
theorem plus_q_pos {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ} [NeZero d] (hd : 2 ≤ d)
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) {ε : ℝ}
    (hε : ε < 1 / 2)
    (h : ∀ {I : Type} [Fintype I] [DecidableEq I] (A : I → CMatrix (Fin d))
      (hA : ∑ i, (A i)ᴴ * A i = 1), TC.plusError tree A hA ≤ ε) :
    1 ≤ q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · obtain ⟨U, hU⟩ := zero_call_error (M := M) hd tree
    exact absurd (hU.trans (h (fun _ : Unit => (U : CMatrix (Fin d)))
      (unitary_kraus_complete U))) (not_le.mpr hε)
  · omega

/-! ### Bounded `d` (C54, and C58 for `d ≤ d₀`) -/

/-- **C54 with the arithmetic** (lower-core §2.A, C54 steps 1–3; FL-11).  There is `c₈ > 0` such
that for every `d ≥ 2`, memory `M`, `q ≥ 1`, `ε > 0` and plus tree of budget `q` whose plus error is
at most `ε` for every channel, `c₈^{1/3}/ε^{1/3} ≤ q`.  Here `c₈` is the constant of
`qubit_cubic_plusError` (Proposition 8): `c₈/q³ ≤ ε` gives `q³ ≥ c₈/ε`. -/
theorem small_dim :
    ∃ c₈ : ℝ, 0 < c₈ ∧
      ∀ {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ} [NeZero d], 2 ≤ d → 1 ≤ q →
        ∀ (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) {ε : ℝ},
          0 < ε →
          (∀ {I : Type} [Fintype I] [DecidableEq I] (A : I → CMatrix (Fin d))
            (hA : ∑ i, (A i)ᴴ * A i = 1), TC.plusError tree A hA ≤ ε) →
          c₈ ^ ((1 : ℝ) / 3) / ε ^ ((1 : ℝ) / 3) ≤ q := by
  obtain ⟨c₈, hc₈, h⟩ := qubit_cubic_plusError
  refine ⟨c₈, hc₈, ?_⟩
  intro M _ _ d q _ hd hq tree ε hε htree
  obtain ⟨K, hK, hle⟩ := h hd hq tree
  exact LCSmallDimAux.cbrt_div_le_of_div_cube_le hc₈.le hε hq (hle.trans (htree K hK))

/-- `small_dim` for `0 < ε < 1/2`, with `q ≥ 1` supplied by `plus_q_pos` (C55). -/
theorem small_dim_of_lt_half :
    ∃ c₈ : ℝ, 0 < c₈ ∧
      ∀ {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ} [NeZero d], 2 ≤ d →
        ∀ (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) {ε : ℝ},
          0 < ε → ε < 1 / 2 →
          (∀ {I : Type} [Fintype I] [DecidableEq I] (A : I → CMatrix (Fin d))
            (hA : ∑ i, (A i)ᴴ * A i = 1), TC.plusError tree A hA ≤ ε) →
          c₈ ^ ((1 : ℝ) / 3) / ε ^ ((1 : ℝ) / 3) ≤ q := by
  obtain ⟨c₈, hc₈, h⟩ := small_dim
  refine ⟨c₈, hc₈, ?_⟩
  intro M _ _ d q _ hd tree ε hε hε' htree
  exact h hd (plus_q_pos hd tree hε' htree) tree hε htree

/-- **Theorem 2's lower bound for bounded `d`**, plus form (C54, C55 and the conversion of FL-11;
claim C58 for `d ≤ d₀`).  For every `d₀` there is `c > 0` such that every plus tree on `Fin d`
with `2 ≤ d ≤ d₀` whose plus error is at most `ε ∈ (0, 1/2)` for every channel has
`c·d²/ε^{1/3} ≤ q`.  The statement has the shape of the frozen `simulation_lower_bound_plus`,
with `d ≤ d₀` added and `ε ≤ 1/2 - δ` replaced by `ε < 1/2`.  The constant is
`c₈^{1/3}/(d₀² + 1)`, since `d² ≤ d₀² + 1`; `LCMain` takes its minimum with `c_P/576`. -/
theorem small_dim_lower_bound (d₀ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → d ≤ d₀ → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)),
        (∀ {I : Type} [Fintype I] [DecidableEq I] (A : I → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1), TC.plusError tree A hA ≤ ε) →
        c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ q := by
  obtain ⟨c₈, hc₈, h⟩ := small_dim_of_lt_half
  have hc₃ : 0 < c₈ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc₈ _
  refine ⟨c₈ ^ ((1 : ℝ) / 3) / ((d₀ : ℝ) ^ 2 + 1), div_pos hc₃ (by positivity), ?_⟩
  intro d _ hd hdd₀ ε hε hε' q M _ _ tree htree
  have hq := h hd tree hε hε' htree
  have hdd : (d : ℝ) ^ 2 ≤ (d₀ : ℝ) ^ 2 + 1 := by
    have h1 : (d : ℝ) ≤ d₀ := by exact_mod_cast hdd₀
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  refine le_trans ?_ hq
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hε _).le
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left hdd hc₃.le

end

end Indefinite.LC
