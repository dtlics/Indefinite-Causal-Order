import Indefinite.LBTwoDevice
import Indefinite.LBCoinKraus

/-!
# Ordinary lower bounds (blueprint), part 13: a single device choosing between two bases

"An ordinary test of this quantity uses only one query to the chosen device per call, so the same
lower bound applies to distinguishing zero from at least `1/8`" (Appendix I).

The device is any Kraus family `K U V` whose channel is `(1-p) id + p (Δ_U + Δ_V)/2` (in
`OrdinaryLowerBound` it is `coinMixtureKraus p U V`); it is used in both slots.

* `coinState_same` : for `U = V` the device is `E_{p,U}` (`coin_map_same`, `circuitState_congr`);
* `coinState_expand` : conditioning on the coins, the circuit is the uniform mixture over
  `c ⊆ [0,q)` of the two-device circuits `coinTree c tree` with boxes `E_{p,U}`, `E_{p,V}`
  (`circuitState_expand_coin` with `r = 1/2`, `coin_map_split`);
* `coinState_continuous` : (`coinState_expand` and `continuous_circuitState_promise_pair`);
* `coin_close` : average of `coinState_expand` and `two_device_close` for every `coinTree c tree`
  (`avg_sum_smul` with integrability from `continuous_circuitState_promise_pair`;
  `circuitState_relabel_same` and `sum_patternWeight` to write the reference state `ρ(M_p, M_p)`
  as the same mixture; `traceNorm_sum_smul_le`, `patternWeight_nonneg`);
* `coin_small` : the all-identity event (`firstOnly`, `circuitState_firstOnly`, `coin_map_first`,
  `first_box_bound`, `exists_med2_ge`, `med2_self`);
* `coin_core` : the estimates behind `coin_mixture_lower_bound` (`visibility_half_sum` turns the
  promise into `MED² = 0` versus `MED² ≥ 1/4`; then `pair_gap`, `noisy_same_bound`, `coin_close`,
  `coin_small` as in `two_device_core`).

Difficulty: `coin_close` medium-hard; `coin_core`, `coin_small` medium; the rest easy.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory ICO.SwitchObservable

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree`. -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite
namespace OLB
noncomputable section

section Generic

variable {d q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
  {p : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem coinState_same (tree : QTree (Fin d × M) O q PUnit) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (K : Matrix.unitaryGroup (Fin d) ℂ → Matrix.unitaryGroup (Fin d) ℂ → ι → CMatrix (Fin d))
    (hK : ∀ U V, ∑ i, (K U V i)ᴴ * K U V i = 1)
    (hKmap : ∀ U V, MatrixMap.ofKraus (K U V) = (1 - p) • LinearMap.id +
      p • ((1 / 2 : ℝ) • (dephasing (U : CMatrix (Fin d)) + dephasing (V : CMatrix (Fin d)))))
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    circuitState tree (K U U) (K U U) (hK U U) (hK U U) =
      circuitState tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
        (promiseDephasingKraus p (U : CMatrix (Fin d)))
        (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp U) := by
  have h : MatrixMap.ofKraus (K U U) =
      MatrixMap.ofKraus (promiseDephasingKraus p (U : CMatrix (Fin d))) :=
    (hKmap U U).trans (coin_map_same hp (U : CMatrix (Fin d)))
  exact circuitState_congr tree (hK U U) (hK U U) (promiseDephasingKraus_complete hp U)
    (promiseDephasingKraus_complete hp U) h h

theorem coinState_expand (tree : QTree (Fin d × M) O q PUnit) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (K : Matrix.unitaryGroup (Fin d) ℂ → Matrix.unitaryGroup (Fin d) ℂ → ι → CMatrix (Fin d))
    (hK : ∀ U V, ∑ i, (K U V i)ᴴ * K U V i = 1)
    (hKmap : ∀ U V, MatrixMap.ofKraus (K U V) = (1 - p) • LinearMap.id +
      p • ((1 / 2 : ℝ) • (dephasing (U : CMatrix (Fin d)) + dephasing (V : CMatrix (Fin d)))))
    (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    circuitState tree (K U V) (K U V) (hK U V) (hK U V) =
      ∑ c ∈ (Finset.range q).powerset, patternWeight (1 / 2) q c •
        circuitState (coinTree c tree) (promiseDephasingKraus p (U : CMatrix (Fin d)))
          (promiseDephasingKraus p (V : CMatrix (Fin d)))
          (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp V) := by
  exact circuitState_expand_coin tree (hK U V) (promiseDephasingKraus_complete hp U)
    (promiseDephasingKraus_complete hp V)
    ((hKmap U V).trans (coin_map_split hp (U : CMatrix (Fin d)) (V : CMatrix (Fin d))))

theorem coinState_continuous (tree : QTree (Fin d × M) O q PUnit) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (K : Matrix.unitaryGroup (Fin d) ℂ → Matrix.unitaryGroup (Fin d) ℂ → ι → CMatrix (Fin d))
    (hK : ∀ U V, ∑ i, (K U V i)ᴴ * K U V i = 1)
    (hKmap : ∀ U V, MatrixMap.ofKraus (K U V) = (1 - p) • LinearMap.id +
      p • ((1 / 2 : ℝ) • (dephasing (U : CMatrix (Fin d)) + dephasing (V : CMatrix (Fin d))))) :
    Continuous (fun UV : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
      circuitState tree (K UV.1 UV.2) (K UV.1 UV.2) (hK UV.1 UV.2) (hK UV.1 UV.2)) := by
  -- the circuit state is a finite mixture of continuous two-device states (`coinState_expand`)
  have hexp : (fun UV : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
      circuitState tree (K UV.1 UV.2) (K UV.1 UV.2) (hK UV.1 UV.2) (hK UV.1 UV.2)) =
      fun UV : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
        ∑ c ∈ (Finset.range q).powerset, patternWeight (1 / 2) q c •
          circuitState (coinTree c tree) (promiseDephasingKraus p (UV.1 : CMatrix (Fin d)))
            (promiseDephasingKraus p (UV.2 : CMatrix (Fin d)))
            (promiseDephasingKraus_complete hp UV.1) (promiseDephasingKraus_complete hp UV.2) :=
    funext fun UV => coinState_expand tree hp K hK hKmap UV.1 UV.2
  rw [hexp]
  exact continuous_finsetSum _ fun c _ =>
    (continuous_circuitState_promise_pair (coinTree c tree) hp).const_smul _

end Generic

/-- **The coin device with independent bases** is within `O(pq/√d)` of the experiment with two
copies of `M_p`. -/
theorem coin_close :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℕ} [NeZero d] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {q : ℕ}
      {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
      (tree : QTree (Fin d × M) O q PUnit) {ι : Type} [Fintype ι] [DecidableEq ι]
      (K : Matrix.unitaryGroup (Fin d) ℂ → Matrix.unitaryGroup (Fin d) ℂ → ι → CMatrix (Fin d))
      (hK : ∀ U V, ∑ i, (K U V i)ᴴ * K U V i = 1),
      (∀ U V, MatrixMap.ofKraus (K U V) = (1 - p) • LinearMap.id +
        p • ((1 / 2 : ℝ) • (dephasing (U : CMatrix (Fin d)) + dephasing (V : CMatrix (Fin d))))) →
      traceNorm
          (avg ((unitaryHaarMeasure (a := Fin d)).prod (unitaryHaarMeasure (a := Fin d)))
              (fun UV => circuitState tree (K UV.1 UV.2) (K UV.1 UV.2) (hK UV.1 UV.2)
                (hK UV.1 UV.2)) -
            circuitState tree (promiseDepolarizingKraus (n := Fin d) p)
              (promiseDepolarizingKraus (n := Fin d) p)
              (promiseDepolarizingKraus_complete hp) (promiseDepolarizingKraus_complete hp)) ≤
        C * p * q / Real.sqrt d := by
  obtain ⟨C, hC, hclose⟩ := two_device_close
  refine ⟨C, hC, ?_⟩
  intro d _ p hp q M O _ _ _ _ tree ι _ _ K hK hKmap
  -- the coin weights
  have hw : ∀ c ∈ (Finset.range q).powerset, 0 ≤ patternWeight (1 / 2 : ℝ) q c :=
    fun c _ => patternWeight_nonneg ⟨by norm_num, by norm_num⟩ q c
  -- integrability of the entries of every two-device circuit
  have hint : ∀ c ∈ (Finset.range q).powerset, ∀ a b, Integrable
      (fun UV : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
        circuitState (coinTree c tree) (promiseDephasingKraus p (UV.1 : CMatrix (Fin d)))
          (promiseDephasingKraus p (UV.2 : CMatrix (Fin d)))
          (promiseDephasingKraus_complete hp UV.1) (promiseDephasingKraus_complete hp UV.2) a b)
      ((unitaryHaarMeasure (a := Fin d)).prod (unitaryHaarMeasure (a := Fin d))) :=
    fun c _ a b => integrable_haar_prod_of_continuous
      ((continuous_circuitState_promise_pair (coinTree c tree) hp).matrix_elem a b)
  -- conditioning on the coins: the average is the mixture of the two-device averages
  have hexp : (fun UV : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
      circuitState tree (K UV.1 UV.2) (K UV.1 UV.2) (hK UV.1 UV.2) (hK UV.1 UV.2)) =
      fun UV : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
        ∑ c ∈ (Finset.range q).powerset, patternWeight (1 / 2) q c •
          circuitState (coinTree c tree) (promiseDephasingKraus p (UV.1 : CMatrix (Fin d)))
            (promiseDephasingKraus p (UV.2 : CMatrix (Fin d)))
            (promiseDephasingKraus_complete hp UV.1) (promiseDephasingKraus_complete hp UV.2) :=
    funext fun UV => coinState_expand tree hp K hK hKmap UV.1 UV.2
  have hA : avg ((unitaryHaarMeasure (a := Fin d)).prod (unitaryHaarMeasure (a := Fin d)))
      (fun UV : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
        circuitState tree (K UV.1 UV.2) (K UV.1 UV.2) (hK UV.1 UV.2) (hK UV.1 UV.2)) =
      ∑ c ∈ (Finset.range q).powerset, patternWeight (1 / 2) q c •
        avg ((unitaryHaarMeasure (a := Fin d)).prod (unitaryHaarMeasure (a := Fin d)))
          (fun UV : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
            circuitState (coinTree c tree) (promiseDephasingKraus p (UV.1 : CMatrix (Fin d)))
              (promiseDephasingKraus p (UV.2 : CMatrix (Fin d)))
              (promiseDephasingKraus_complete hp UV.1) (promiseDephasingKraus_complete hp UV.2)) := by
    rw [congrArg (avg ((unitaryHaarMeasure (a := Fin d)).prod (unitaryHaarMeasure (a := Fin d))))
      hexp]
    exact avg_sum_smul _ _ _
      (fun c (UV : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ) =>
        circuitState (coinTree c tree) (promiseDephasingKraus p (UV.1 : CMatrix (Fin d)))
          (promiseDephasingKraus p (UV.2 : CMatrix (Fin d)))
          (promiseDephasingKraus_complete hp UV.1) (promiseDephasingKraus_complete hp UV.2)) hint
  -- the reference state `ρ(M_p, M_p)` is the same mixture (relabelling with equal boxes)
  have hrel : ∀ c : Finset ℕ,
      circuitState (coinTree c tree) (promiseDepolarizingKraus (n := Fin d) p)
          (promiseDepolarizingKraus (n := Fin d) p)
          (promiseDepolarizingKraus_complete hp) (promiseDepolarizingKraus_complete hp) =
        circuitState tree (promiseDepolarizingKraus (n := Fin d) p)
          (promiseDepolarizingKraus (n := Fin d) p)
          (promiseDepolarizingKraus_complete hp) (promiseDepolarizingKraus_complete hp) :=
    fun c => circuitState_relabel_same (fun k _ => decide (k ∈ c)) tree
      (promiseDepolarizingKraus_complete hp)
  have hB : circuitState tree (promiseDepolarizingKraus (n := Fin d) p)
      (promiseDepolarizingKraus (n := Fin d) p)
      (promiseDepolarizingKraus_complete hp) (promiseDepolarizingKraus_complete hp) =
      ∑ c ∈ (Finset.range q).powerset, patternWeight (1 / 2) q c •
        circuitState (coinTree c tree) (promiseDepolarizingKraus (n := Fin d) p)
          (promiseDepolarizingKraus (n := Fin d) p)
          (promiseDepolarizingKraus_complete hp) (promiseDepolarizingKraus_complete hp) := by
    simp only [hrel]
    rw [← Finset.sum_smul, sum_patternWeight, one_smul]
  rw [hA, hB, ← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  refine (traceNorm_sum_smul_le _ _ hw _).trans ?_
  refine (Finset.sum_le_sum fun c hc =>
    mul_le_mul_of_nonneg_left (hclose hp (coinTree c tree)) (hw c hc)).trans ?_
  rw [← Finset.sum_mul, sum_patternWeight, one_mul]

/-- **Bounded `d` for the coin device: the all-identity event.** -/
theorem coin_small {d : ℕ} [NeZero d] (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (tree : QTree (Fin d × M) Bool q PUnit)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Matrix.unitaryGroup (Fin d) ℂ → Matrix.unitaryGroup (Fin d) ℂ → ι → CMatrix (Fin d))
    (hK : ∀ U V, ∑ i, (K U V i)ᴴ * K U V i = 1)
    (hKmap : ∀ U V, MatrixMap.ofKraus (K U V) = (1 - p) • LinearMap.id +
      p • ((1 / 2 : ℝ) • (dephasing (U : CMatrix (Fin d)) + dephasing (V : CMatrix (Fin d)))))
    (hsame : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      2 / 3 ≤ acceptProbability tree (K U U) (K U U) (hK U U) (hK U U))
    (hfar : ∀ U V : Matrix.unitaryGroup (Fin d) ℂ, 1 / 4 ≤ med2 (U : CMatrix (Fin d)) V →
      acceptProbability tree (K U V) (K U V) (hK U V) (hK U V) ≤ 1 / 3) :
    1 / 3 ≤ 2 * p * q := by
  obtain ⟨U, V, hUV⟩ := exists_med2_ge hd
  -- `ρ(K_{U,U}, K_{U,U})` accepts with probability `≥ 2/3`, `ρ(K_{U,V}, K_{U,V})` with `≤ 1/3`
  have h1 := hsame U
  have h2 := hfar U V hUV
  unfold acceptProbability at h1 h2
  -- merge the two boxes, so that the two circuits differ only in the first box
  rw [← circuitState_firstOnly tree (hK U U) (hK U U)] at h1
  rw [← circuitState_firstOnly tree (hK U V) (hK U U)] at h2
  have hb := first_box_bound (firstOnly tree) hp (hK U U) (hK U V)
    (coinInner_complete U U) (coinInner_complete U V) (hK U U)
    ((hKmap U U).trans (coin_map_first p (U : CMatrix (Fin d)) (U : CMatrix (Fin d))))
    ((hKmap U V).trans (coin_map_first p (U : CMatrix (Fin d)) (V : CMatrix (Fin d))))
  have hre := re_sub_le_traceNorm
    (circuitState (firstOnly tree) (K U U) (K U U) (hK U U) (hK U U))
    (circuitState (firstOnly tree) (K U V) (K U U) (hK U V) (hK U U)) true
  linarith

/-- **A single device choosing between two fixed bases: the estimates.**  The promise
`S(A,A) = 0` versus `S(A,A) ≥ 1/8` is `MED² = 0` versus `MED² ≥ 1/4` (`visibility_half_sum`). -/
theorem coin_core :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1),
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) Bool q PUnit) {ι : Type} [Fintype ι]
        [DecidableEq ι]
        (K : Matrix.unitaryGroup (Fin d) ℂ → Matrix.unitaryGroup (Fin d) ℂ → ι → CMatrix (Fin d))
        (hK : ∀ U V, ∑ i, (K U V i)ᴴ * K U V i = 1),
        (∀ U V, MatrixMap.ofKraus (K U V) = (1 - p) • LinearMap.id +
          p • ((1 / 2 : ℝ) • (dephasing (U : CMatrix (Fin d)) + dephasing (V : CMatrix (Fin d))))) →
        (∀ U V : Matrix.unitaryGroup (Fin d) ℂ,
          visibility ((1 / 2 : ℝ) • (dephasing (U : CMatrix (Fin d)) + dephasing (V : CMatrix (Fin d))))
              ((1 / 2 : ℝ) • (dephasing (U : CMatrix (Fin d)) + dephasing (V : CMatrix (Fin d)))) = 0 →
          2 / 3 ≤ acceptProbability tree (K U V) (K U V) (hK U V) (hK U V)) →
        (∀ U V : Matrix.unitaryGroup (Fin d) ℂ,
          1 / 8 ≤ visibility
              ((1 / 2 : ℝ) • (dephasing (U : CMatrix (Fin d)) + dephasing (V : CMatrix (Fin d))))
              ((1 / 2 : ℝ) • (dephasing (U : CMatrix (Fin d)) + dephasing (V : CMatrix (Fin d)))) →
          acceptProbability tree (K U V) (K U V) (hK U V) (hK U V) ≤ 1 / 3) →
        (1 / 3 - 2 * Real.sqrt d / (d + 1) ≤ C * p * q / Real.sqrt d) ∧ 1 / 3 ≤ 2 * p * q := by
  obtain ⟨C₁, hC₁, hsame⟩ := noisy_same_bound
  obtain ⟨C₂, hC₂, hclose⟩ := coin_close
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  intro d _ hd p hp q M _ _ tree ι _ _ K hK hKmap hyes hno
  -- the promise `S(A,A) = 0` versus `S(A,A) ≥ 1/8` is `MED² = 0` versus `MED² ≥ 1/4`
  have hyes' : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      2 / 3 ≤ acceptProbability tree (K U U) (K U U) (hK U U) (hK U U) := by
    intro U
    apply hyes U U
    rw [visibility_half_sum U U, med2_self U, zero_div]
  have hno' : ∀ U V : Matrix.unitaryGroup (Fin d) ℂ, 1 / 4 ≤ med2 (U : CMatrix (Fin d)) V →
      acceptProbability tree (K U V) (K U V) (hK U V) (hK U V) ≤ 1 / 3 := by
    intro U V h
    apply hno U V
    rw [visibility_half_sum U V]
    linarith
  refine ⟨?_, coin_small hd hp tree K hK hKmap hyes' hno'⟩
  have hcont := coinState_continuous tree hp K hK hKmap
  have hgap : 1 / 3 - 2 * Real.sqrt d / (d + 1) ≤
      traceNorm (avg (unitaryHaarMeasure (a := Fin d))
          (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
            circuitState tree (K U U) (K U U) (hK U U) (hK U U)) -
        circuitState tree (promiseDepolarizingKraus (n := Fin d) p)
          (promiseDepolarizingKraus (n := Fin d) p)
          (promiseDepolarizingKraus_complete hp) (promiseDepolarizingKraus_complete hp)) +
      traceNorm (avg ((unitaryHaarMeasure (a := Fin d)).prod (unitaryHaarMeasure (a := Fin d)))
          (fun UV : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
            circuitState tree (K UV.1 UV.2) (K UV.1 UV.2) (hK UV.1 UV.2) (hK UV.1 UV.2)) -
        circuitState tree (promiseDepolarizingKraus (n := Fin d) p)
          (promiseDepolarizingKraus (n := Fin d) p)
          (promiseDepolarizingKraus_complete hp) (promiseDepolarizingKraus_complete hp)) :=
    pair_gap hd _ hcont
      (fun x => circuitState_apply_re_mem_Icc tree (K x.1 x.2) (K x.1 x.2) (hK x.1 x.2)
        (hK x.1 x.2) true)
      hyes' hno' _
  -- with equal bases the coin device is `E_{p,U}` (`coinState_same`)
  have hsameU : (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      circuitState tree (K U U) (K U U) (hK U U) (hK U U)) =
      fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        circuitState tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
          (promiseDephasingKraus p (U : CMatrix (Fin d)))
          (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp U) :=
    funext fun U => coinState_same tree hp K hK hKmap U
  rw [congrArg (avg (unitaryHaarMeasure (a := Fin d))) hsameU] at hgap
  exact hgap.trans ((add_le_add (hsame hp tree) (hclose hp tree K hK hKmap)).trans_eq (by ring))

end
end OLB
end Indefinite
