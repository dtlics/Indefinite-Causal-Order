import Indefinite.LBCore

/-!
# Ordinary lower bounds (blueprint), part 9: noise of strength `p` (Section 5.2)

"For noise of strength `p`, pad to `q` calls and condition on the positions at which a
measurement takes place.  The remaining calls are identities.  Applying the lemma to the
`L ~ Bin(q,p)` measurements and averaging gives trace distance `O(E L/√d) = O(pq/√d)` by
convexity."

* `avg_expand_first` : the Haar average of the expansion over measurement patterns
  (`circuitState_expand_first` with `ofKraus_promiseDephasingKraus_eq` under the average, then
  `avg_sum_smul`; integrability from `continuous_circuitState_basis_left`,
  `Continuous.matrix_elem` and `integrable_haar_of_continuous`);
* `noisy_fixed_bound` (**the core estimate**) : with a fixed second box `N`,
  `‖E_U ρ(E_{p,U}, N) - ρ(M_p, N)‖₁ ≤ C p q / √d`;
* `noisy_same_bound` : the same when both boxes are the device: take `N = M_p` in
  `noisy_fixed_bound` for the tree `firstOnly tree` (`circuitState_firstOnly`).

Proof plan for `noisy_fixed_bound`.  `C` is the constant of `hidden_bound`.  Rewrite the average
with `avg_expand_first` and the reference state with `circuitState_expand_first`
(`ofKraus_promiseDepolarizingKraus_eq`); the difference is
`∑_s w(s) • (avg_U ρ_s(basisProjection U, N) - ρ_s(twirledKraus, N))`
(`Finset.sum_sub_distrib`, `smul_sub`).  Convexity (`traceNorm_sum_smul_le`,
`patternWeight_nonneg`), `hidden_bound` for `pruneTree (keepFirst s) tree`,
`firstCalls_pruneTree_keepFirst_le_card` (`s ⊆ [0,q)` from `Finset.mem_powerset`), and
`sum_patternWeight_mul_card`.

Difficulty: `noisy_fixed_bound` hard; `avg_expand_first` medium; `noisy_same_bound` easy.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory ICO.SwitchObservable

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree`. -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite
namespace OLB
noncomputable section

/-- **Conditioning on the measurement positions, averaged over the hidden basis.** -/
theorem avg_expand_first {d : ℕ} [NeZero d] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {q : ℕ}
    {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
    (tree : QTree (Fin d × M) O q PUnit) {J : Type} [Fintype J] [DecidableEq J]
    (N : J → CMatrix (Fin d)) (hN : ∑ j, (N j)ᴴ * N j = 1) :
    avg (unitaryHaarMeasure (a := Fin d))
        (fun U => circuitState tree (promiseDephasingKraus p (U : CMatrix (Fin d))) N
          (promiseDephasingKraus_complete hp U) hN) =
      ∑ s ∈ (Finset.range q).powerset, patternWeight p q s •
        avg (unitaryHaarMeasure (a := Fin d))
          (fun U => circuitState (pruneTree (keepFirst s) tree)
            (basisProjection (U : CMatrix (Fin d))) N
            (hidden_basis_kraus_complete _ U.2.1 U.2.2) hN) := by
  have hpt : (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      circuitState tree (promiseDephasingKraus p (U : CMatrix (Fin d))) N
        (promiseDephasingKraus_complete hp U) hN) =
      fun U : Matrix.unitaryGroup (Fin d) ℂ => ∑ s ∈ (Finset.range q).powerset,
        patternWeight p q s •
        circuitState (pruneTree (keepFirst s) tree) (basisProjection (U : CMatrix (Fin d))) N
          (hidden_basis_kraus_complete _ U.2.1 U.2.2) hN := by
    funext U
    exact circuitState_expand_first tree (promiseDephasingKraus_complete hp U)
      (hidden_basis_kraus_complete _ U.2.1 U.2.2) hN
      (ofKraus_promiseDephasingKraus_eq hp (U : CMatrix (Fin d)))
  rw [hpt]
  exact avg_sum_smul (unitaryHaarMeasure (a := Fin d)) ((Finset.range q).powerset)
    (patternWeight p q)
    (fun s (U : Matrix.unitaryGroup (Fin d) ℂ) =>
      circuitState (pruneTree (keepFirst s) tree) (basisProjection (U : CMatrix (Fin d))) N
        (hidden_basis_kraus_complete _ U.2.1 U.2.2) hN)
    (fun s _ a b => integrable_haar_of_continuous
      ((continuous_circuitState_basis_left (pruneTree (keepFirst s) tree) N hN).matrix_elem a b))

/-- **Noise of strength `p` (Section 5.2).**  "Applying the lemma to the `L ~ Bin(q,p)`
measurements and averaging gives trace distance `O(E L/√d) = O(pq/√d)` by convexity."  Here the
second box is an arbitrary fixed channel `N` ("a fixed channel between queries is an allowed
circuit operation"). -/
theorem noisy_fixed_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℕ} [NeZero d] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {q : ℕ}
      {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
      (tree : QTree (Fin d × M) O q PUnit) {J : Type} [Fintype J] [DecidableEq J]
      (N : J → CMatrix (Fin d)) (hN : ∑ j, (N j)ᴴ * N j = 1),
      traceNorm
          (avg (unitaryHaarMeasure (a := Fin d))
              (fun U => circuitState tree (promiseDephasingKraus p (U : CMatrix (Fin d))) N
                (promiseDephasingKraus_complete hp U) hN) -
            circuitState tree (promiseDepolarizingKraus (n := Fin d) p) N
              (promiseDepolarizingKraus_complete hp) hN) ≤
        C * p * q / Real.sqrt d := by
  obtain ⟨C, hC0, hC⟩ := hidden_bound
  refine ⟨C, hC0, ?_⟩
  intro d _ p hp q M O _ _ _ _ tree J _ _ N hN
  -- the two expansions over the measurement patterns
  have hA := avg_expand_first hp tree N hN
  have hB := circuitState_expand_first tree (promiseDepolarizingKraus_complete (n := Fin d) hp)
    (twirledKraus_complete (Fin d)) hN (ofKraus_promiseDepolarizingKraus_eq (n := Fin d) hp)
  rw [hA, hB, ← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  have hw : ∀ s ∈ (Finset.range q).powerset, 0 ≤ patternWeight p q s :=
    fun s _ => patternWeight_nonneg hp q s
  calc traceNorm (∑ s ∈ (Finset.range q).powerset, patternWeight p q s •
          (avg (unitaryHaarMeasure (a := Fin d))
              (fun U => circuitState (pruneTree (keepFirst s) tree)
                (basisProjection (U : CMatrix (Fin d))) N
                (hidden_basis_kraus_complete _ U.2.1 U.2.2) hN) -
            circuitState (pruneTree (keepFirst s) tree) (twirledKraus (Fin d)) N
              (twirledKraus_complete (Fin d)) hN))
        ≤ ∑ s ∈ (Finset.range q).powerset, patternWeight p q s *
            traceNorm (avg (unitaryHaarMeasure (a := Fin d))
                (fun U => circuitState (pruneTree (keepFirst s) tree)
                  (basisProjection (U : CMatrix (Fin d))) N
                  (hidden_basis_kraus_complete _ U.2.1 U.2.2) hN) -
              circuitState (pruneTree (keepFirst s) tree) (twirledKraus (Fin d)) N
                (twirledKraus_complete (Fin d)) hN) :=
          traceNorm_sum_smul_le _ _ hw _
      _ ≤ ∑ s ∈ (Finset.range q).powerset,
            patternWeight p q s * (C * (s.card : ℝ) / Real.sqrt d) := by
          refine Finset.sum_le_sum fun s hs => ?_
          refine mul_le_mul_of_nonneg_left ?_ (hw s hs)
          refine (hC (pruneTree (keepFirst s) tree) N hN).trans ?_
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          refine mul_le_mul_of_nonneg_left ?_ hC0
          exact_mod_cast firstCalls_pruneTree_keepFirst_le_card
            (Finset.mem_powerset.mp hs) tree
      _ = C / Real.sqrt d *
            ∑ s ∈ (Finset.range q).powerset, patternWeight p q s * (s.card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          ring
      _ = C * p * q / Real.sqrt d := by
          rw [sum_patternWeight_mul_card]
          ring

/-- **Identical bases.**  "For identical bases apply Lemma 7 as in Section 5.2": both boxes are
`E_{p,U}` (resp. `M_p`). -/
theorem noisy_same_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℕ} [NeZero d] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {q : ℕ}
      {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
      (tree : QTree (Fin d × M) O q PUnit),
      traceNorm
          (avg (unitaryHaarMeasure (a := Fin d))
              (fun U => circuitState tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
                (promiseDephasingKraus p (U : CMatrix (Fin d)))
                (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp U)) -
            circuitState tree (promiseDepolarizingKraus (n := Fin d) p)
              (promiseDepolarizingKraus (n := Fin d) p)
              (promiseDepolarizingKraus_complete hp) (promiseDepolarizingKraus_complete hp)) ≤
        C * p * q / Real.sqrt d := by
  obtain ⟨C, hC0, hC⟩ := noisy_fixed_bound
  refine ⟨C, hC0, ?_⟩
  intro d _ p hp q M O _ _ _ _ tree
  -- merge the two boxes: `firstOnly tree` only calls the first box
  have h1 : (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      circuitState tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
        (promiseDephasingKraus p (U : CMatrix (Fin d)))
        (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp U)) =
      fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        circuitState (firstOnly tree) (promiseDephasingKraus p (U : CMatrix (Fin d)))
        (promiseDepolarizingKraus (n := Fin d) p)
        (promiseDephasingKraus_complete hp U) (promiseDepolarizingKraus_complete hp) := by
    funext U
    exact (circuitState_firstOnly tree (promiseDephasingKraus_complete hp U)
      (promiseDepolarizingKraus_complete (n := Fin d) hp)).symm
  have h2 : circuitState tree (promiseDepolarizingKraus (n := Fin d) p)
      (promiseDepolarizingKraus (n := Fin d) p)
      (promiseDepolarizingKraus_complete hp) (promiseDepolarizingKraus_complete hp) =
      circuitState (firstOnly tree) (promiseDepolarizingKraus (n := Fin d) p)
        (promiseDepolarizingKraus (n := Fin d) p)
        (promiseDepolarizingKraus_complete hp) (promiseDepolarizingKraus_complete hp) :=
    (circuitState_firstOnly tree (promiseDepolarizingKraus_complete (n := Fin d) hp)
      (promiseDepolarizingKraus_complete (n := Fin d) hp)).symm
  rw [h1, h2]
  exact hC hp (firstOnly tree) (promiseDepolarizingKraus (n := Fin d) p)
    (promiseDepolarizingKraus_complete hp)

end
end OLB
end Indefinite
