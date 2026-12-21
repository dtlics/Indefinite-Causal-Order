import Indefinite.LBState
import Indefinite.LBContinuity

/-!
# Ordinary lower bounds (blueprint), part 8: the devices, Lemma 7, and the all-identity event

* `twirledKraus` : a Kraus family of `Λ` (the family of `twirledDephasingChannel`);
* `ofKraus_promiseDephasingKraus_eq`, `ofKraus_promiseDepolarizingKraus_eq` : both devices are
  `(1-p) id + p (·)`, with `Δ_U = ofKraus (basisProjection U)`, resp. `Λ = ofKraus twirledKraus`
  (`ofKraus_promiseDephasingKraus`, `promiseDephasing`, `dephasing`;
  `ofKraus_promiseDepolarizingKraus`, `promiseDepolarizing`, `ofKraus_twirledKraus`);
* `hidden_bound` : Lemma 7 (`hidden_measurement_fixed`, used as a black box) in trace norm, with a
  nonnegative constant: take `⟨C₀, h₀⟩ := hidden_measurement_fixed` and `C = 2 * max C₀ 0`;
  `avg` unfolds to the averaged state of `h₀` by `rfl`, and
  `normalizedTraceDistance M N = 1/2 * traceNorm (M - N)` (`QIT.normalizedTraceDistance`,
  `QIT.traceNormDistance_eq_traceNorm_sub`);
* `first_box_bound` : two first boxes `(1-p) id + p (·)` change the state by at most `2 p q` in
  trace norm (the "all-identity event").

Difficulty: `first_box_bound` medium; the rest easy.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory ICO.SwitchObservable

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree`. -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite
namespace OLB
noncomputable section

/-! ### Kraus families -/

/-- Kraus family of `Λ = (id + dΩ)/(d+1)`: the family of `twirledDephasingChannel`. -/
def twirledKraus (n : Type) [Fintype n] [DecidableEq n] : Option (n × n) → CMatrix n :=
  ICO.OracleLift.mixtureKraus (Fintype.card n / (Fintype.card n + 1))
    (ICO.SwitchObservable.depolarizingKraus (n := n))

/-- The mixing weight `d/(d+1)` of `twirledKraus` is a probability. -/
private theorem twirled_ratio_mem (n : Type) [Fintype n] :
    (Fintype.card n : ℝ) / (Fintype.card n + 1) ∈ Set.Icc (0 : ℝ) 1 := by
  have hd : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have hd1 : (0 : ℝ) < Fintype.card n + 1 := by positivity
  exact ⟨div_nonneg hd hd1.le, (div_le_one hd1).mpr (by linarith)⟩

theorem twirledKraus_complete (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] :
    ∑ i, (twirledKraus n i)ᴴ * twirledKraus n i = 1 := by
  exact ICO.OracleLift.mixtureKraus_complete _ (twirled_ratio_mem n) _
    ICO.SwitchObservable.depolarizing_kraus_complete

/-- (`twirledDephasingChannel_map`; the map of `krausChannel K _` is `ofKraus K` by `rfl`.) -/
theorem ofKraus_twirledKraus (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] :
    MatrixMap.ofKraus (twirledKraus n) = twirledDephasing := by
  exact twirledDephasingChannel_map (n := n)

theorem ofKraus_promiseDephasingKraus_eq {n : Type} [Fintype n] [DecidableEq n] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (U : Matrix n n ℂ) :
    MatrixMap.ofKraus (promiseDephasingKraus p U) =
      (1 - p) • LinearMap.id + p • MatrixMap.ofKraus (basisProjection U) := by
  exact ICO.OracleLift.mixtureKraus_map p hp (basisProjection U)

theorem ofKraus_promiseDepolarizingKraus_eq {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    MatrixMap.ofKraus (promiseDepolarizingKraus (n := n) p) =
      (1 - p) • LinearMap.id + p • MatrixMap.ofKraus (twirledKraus n) := by
  rw [ofKraus_promiseDepolarizingKraus hp, ofKraus_twirledKraus, promiseDepolarizing]

/-! ### Lemma 7 -/

/-- From a bound `½ T ≤ C₀ a / b` with `a / b ≥ 0` to `T ≤ 2 max(C₀,0) a / b`. -/
private theorem half_le_two_max {T C₀ a b : ℝ} (hab : 0 ≤ a / b) (h : 1 / 2 * T ≤ C₀ * a / b) :
    T ≤ 2 * max C₀ 0 * a / b := by
  have h1 : C₀ * a / b ≤ max C₀ 0 * a / b := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hab
  have h2 : 2 * max C₀ 0 * a / b = 2 * (max C₀ 0 * a / b) := by ring
  rw [h2]
  linarith

/-- **Lemma 7 (A hidden measurement), in trace norm.**  "For Haar-random `U`,
`TD(E_U ρ(Δ_U), ρ(E_U Δ_U)) = O(q/√d)`", here with a fixed second box `N` and counting the
calls to the first box (`hidden_measurement_fixed`). -/
theorem hidden_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℕ} [NeZero d] {q : ℕ} {M O : Type} [Fintype M] [DecidableEq M]
      [Fintype O] [DecidableEq O] (tree : QTree (Fin d × M) O q PUnit) {J : Type} [Fintype J]
      [DecidableEq J] (N : J → CMatrix (Fin d)) (hN : ∑ j, (N j)ᴴ * N j = 1),
      traceNorm
          (avg (unitaryHaarMeasure (a := Fin d))
              (fun U => circuitState tree (basisProjection (U : CMatrix (Fin d))) N
                (hidden_basis_kraus_complete _ U.2.1 U.2.2) hN) -
            circuitState tree (twirledKraus (Fin d)) N (twirledKraus_complete (Fin d)) hN) ≤
        C * firstCalls tree / Real.sqrt d := by
  obtain ⟨C₀, h₀⟩ := hidden_measurement_fixed
  refine ⟨2 * max C₀ 0, mul_nonneg (by norm_num) (le_max_right _ _), ?_⟩
  intro d _ q M O _ _ _ _ tree J _ _ N hN
  -- `normalizedTraceDistance X Y = 1/2 * traceNorm (X - Y)` and `avg` unfold by `rfl`
  exact half_le_two_max (by positivity)
    (h₀ tree (twirledKraus (Fin d)) (twirledKraus_complete (Fin d)) N hN
      (ofKraus_twirledKraus (Fin d)))

/-! ### The all-identity event -/

/-- **The all-identity event.**  Two first boxes of the form `(1-p) id + p (·)` change the final
state by at most `2 p q` in trace norm (expand both with `circuitState_expand_first`; the pattern
`∅` gives equal terms by `circuitState_eq_of_firstCalls_eq_zero` and
`firstCalls_pruneTree_keepFirst_le_card`; every other term is at most `2` by
`traceNorm_sub_le_two`, `circuitState_posSemidef`, `circuitState_trace`; and
`∑_{s ≠ ∅} w(s) ≤ ∑_s w(s) |s| = p q`, `sum_patternWeight_mul_card`). -/
theorem first_box_bound {d q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O]
    [DecidableEq O] (tree : QTree (Fin d × M) O q PUnit) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {I I' L L' J : Type} [Fintype I] [Fintype I'] [Fintype L] [Fintype L'] [Fintype J]
    [DecidableEq I] [DecidableEq I'] [DecidableEq L] [DecidableEq L'] [DecidableEq J]
    {KA : I → CMatrix (Fin d)} {KA' : I' → CMatrix (Fin d)} {LA : L → CMatrix (Fin d)}
    {LA' : L' → CMatrix (Fin d)} {KB : J → CMatrix (Fin d)}
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKA' : ∑ i, (KA' i)ᴴ * KA' i = 1)
    (hLA : ∑ i, (LA i)ᴴ * LA i = 1) (hLA' : ∑ i, (LA' i)ᴴ * LA' i = 1)
    (hKB : ∑ j, (KB j)ᴴ * KB j = 1)
    (hA : MatrixMap.ofKraus KA = (1 - p) • LinearMap.id + p • MatrixMap.ofKraus LA)
    (hA' : MatrixMap.ofKraus KA' = (1 - p) • LinearMap.id + p • MatrixMap.ofKraus LA') :
    traceNorm (circuitState tree KA KB hKA hKB - circuitState tree KA' KB hKA' hKB) ≤
      2 * p * q := by
  -- expand both first boxes over the measurement patterns
  have hdiff : circuitState tree KA KB hKA hKB - circuitState tree KA' KB hKA' hKB =
      ∑ s ∈ (Finset.range q).powerset, patternWeight p q s •
        (circuitState (pruneTree (keepFirst s) tree) LA KB hLA hKB -
          circuitState (pruneTree (keepFirst s) tree) LA' KB hLA' hKB) := by
    rw [circuitState_expand_first tree hKA hLA hKB hA,
      circuitState_expand_first tree hKA' hLA' hKB hA', ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => (smul_sub _ _ _).symm
  -- each pattern contributes at most `2 |s|`: the empty pattern never calls the first box
  have hterm : ∀ s ∈ (Finset.range q).powerset,
      traceNorm (circuitState (pruneTree (keepFirst s) tree) LA KB hLA hKB -
          circuitState (pruneTree (keepFirst s) tree) LA' KB hLA' hKB) ≤ 2 * (s.card : ℝ) := by
    intro s _
    rcases Finset.eq_empty_or_nonempty s with h0 | hne
    · subst h0
      have hle := firstCalls_pruneTree_keepFirst_le_card (Finset.empty_subset (Finset.range q)) tree
      rw [Finset.card_empty] at hle
      have hfc : firstCalls (pruneTree (keepFirst ∅) tree) = 0 := by omega
      rw [circuitState_eq_of_firstCalls_eq_zero _ hfc hLA hLA' hKB, sub_self, traceNorm_zero]
      simp
    · have h2 := traceNorm_sub_le_two
        (circuitState_posSemidef (pruneTree (keepFirst s) tree) LA KB hLA hKB)
        (circuitState_posSemidef (pruneTree (keepFirst s) tree) LA' KB hLA' hKB)
        (circuitState_trace (pruneTree (keepFirst s) tree) LA KB hLA hKB)
        (circuitState_trace (pruneTree (keepFirst s) tree) LA' KB hLA' hKB)
      have h1 : 1 ≤ s.card := hne.card_pos
      have h1' : (1 : ℝ) ≤ s.card := by exact_mod_cast h1
      linarith
  rw [hdiff]
  calc _ ≤ ∑ s ∈ (Finset.range q).powerset, patternWeight p q s *
          traceNorm (circuitState (pruneTree (keepFirst s) tree) LA KB hLA hKB -
            circuitState (pruneTree (keepFirst s) tree) LA' KB hLA' hKB) :=
        traceNorm_sum_smul_le _ _ (fun s _ => patternWeight_nonneg hp q s) _
    _ ≤ ∑ s ∈ (Finset.range q).powerset, patternWeight p q s * (2 * (s.card : ℝ)) :=
        Finset.sum_le_sum fun s hs =>
          mul_le_mul_of_nonneg_left (hterm s hs) (patternWeight_nonneg hp q s)
    _ = 2 * ∑ s ∈ (Finset.range q).powerset, patternWeight p q s * (s.card : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = 2 * p * q := by
        rw [sum_patternWeight_mul_card]
        ring

end
end OLB
end Indefinite
