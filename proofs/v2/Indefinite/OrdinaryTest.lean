import Indefinite.OrdinaryCircuit
import Indefinite.OTAssembly
import Indefinite.BlockTest

/-!
# Proposition 13: an ordinary test for repeated states (Appendix "An ordinary test for repeated
states")

*An ordinary circuit distinguishes `D_AB = 0` from `D_AB ≥ 1/4` with success probability at least
`2/3` using `O(√d log d / p)` calls.  For Theorem 3, take `A = B` to be the unknown measurement
channel.  Then `D_AB` is zero or `(d-1)/(d+1) ≥ 1/3`.*

`A`, `B` are arbitrary mixtures of unread basis measurements, `A = E_{U∼μ} Δ_U` for a probability
measure `μ` on the unitary group (`IsMeasurementMixture`; finite mixtures and the Haar mixture `Λ`
are special cases), and the circuit calls the devices `(1-p) id + pA` and `(1-p) id + pB`, given
by any Kraus families of these channels.  `D_AB = S(A,B)` is `visibility A B`.  Circuits are the
October trees with trivial input `PUnit` and a classical output bit (`true` = "common basis").
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory

namespace Indefinite
noncomputable section

/-- `A = E_{U∼μ} Δ_U` (entrywise) for some probability measure `μ` on the unitary group. -/
def IsMeasurementMixture {n : Type} [Fintype n] [DecidableEq n] (A : MatrixMap n n) : Prop :=
  ∃ μ : Measure (Matrix.unitaryGroup n ℂ), IsProbabilityMeasure μ ∧
    ∀ (X : Matrix n n ℂ) (a b : n), A X a b = ∫ U, dephasing (U : Matrix n n ℂ) X a b ∂μ

/-- **Proposition 13.** -/
theorem ordinary_test :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (p : ℝ), 0 < p → p ≤ 1 →
      ∃ (q : ℕ) (M : Type) (_ : Fintype M) (_ : DecidableEq M)
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) Bool q PUnit),
        (q : ℝ) ≤ C * Real.sqrt d * Real.log d / p ∧
        ∀ (A B : MatrixMap (Fin d) (Fin d)), IsMeasurementMixture A → IsMeasurementMixture B →
          ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
            (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1),
            MatrixMap.ofKraus KA = (1 - p) • LinearMap.id + p • A →
            MatrixMap.ofKraus KB = (1 - p) • LinearMap.id + p • B →
              (visibility A B = 0 → 2 / 3 ≤ acceptProbability tree KA KB hKA hKB) ∧
              (1 / 4 ≤ visibility A B → acceptProbability tree KA KB hKA hKB ≤ 1 / 3) := by
  refine ⟨OrdTest.otConst, OrdTest.otConst_pos, ?_⟩
  intro d hd p hp0 hp1
  haveI : NeZero d := ⟨by omega⟩
  refine ⟨OrdTest.otRepBudget (OrdTest.otT d p) OrdTest.otReps,
    OrdTest.OTMem d (OrdTest.otR d) (OrdTest.otT d p), inferInstance, inferInstance,
    OrdTest.otTree d p, OrdTest.otTree_budget hd hp0 hp1, ?_⟩
  intro A B hA hB I J _ _ _ _ KA KB hKA hKB hNA hNB
  obtain ⟨μA, hμA, hA⟩ := hA
  obtain ⟨μB, hμB, hB⟩ := hB
  exact ⟨OrdTest.otTree_complete hd hp0 hp1 hA hB KA KB hKA hKB hNA hNB,
    OrdTest.otTree_sound hd hp0 hp1 hA hB KA KB hKA hKB hNA hNB⟩

/-- `Δ_U` is a measurement mixture (a point mass). -/
theorem isMeasurementMixture_dephasing {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : IsMeasurementMixture (dephasing (U : Matrix n n ℂ)) := by
  exact ⟨Measure.dirac U, inferInstance, OrdTest.otMix_dirac U⟩

/-- `Λ = E_U Δ_U` is a measurement mixture (the Haar mixture). -/
theorem isMeasurementMixture_twirledDephasing {n : Type} [Fintype n] [DecidableEq n]
    [Nontrivial n] : IsMeasurementMixture (twirledDephasing (n := n)) := by
  exact ⟨unitaryHaarMeasure, inferInstance, OrdTest.otMix_haar⟩

/-- **Proposition 13 for Theorem 3.**  An ordinary circuit with `O(√d log d / p)` calls to the
device tells the fixed-basis device `E_{p,U}` (every `U`) from the depolarizing device `M_p` with
success probability at least `2/3`. -/
theorem ordinary_test_noise :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (p : ℝ), 0 < p → p ≤ 1 →
      ∃ (q : ℕ) (M : Type) (_ : Fintype M) (_ : DecidableEq M)
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) Bool q PUnit),
        (q : ℝ) ≤ C * Real.sqrt d * Real.log d / p ∧
        (∀ (U : Matrix.unitaryGroup (Fin d) ℂ) {I : Type} [Fintype I] [DecidableEq I]
            (K : I → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1),
            MatrixMap.ofKraus K = promiseDephasing p (U : CMatrix (Fin d)) →
              2 / 3 ≤ acceptProbability tree K K hK hK) ∧
        (∀ {I : Type} [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d))
            (hK : ∑ i, (K i)ᴴ * K i = 1),
            MatrixMap.ofKraus K = promiseDepolarizing p →
              acceptProbability tree K K hK hK ≤ 1 / 3) := by
  obtain ⟨C, hC, h⟩ := ordinary_test
  refine ⟨C, hC, ?_⟩
  intro d hd p hp0 hp1
  obtain ⟨q, M, hM, hMd, tree, hq, htest⟩ := h d hd p hp0 hp1
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  refine ⟨q, M, hM, hMd, tree, hq, ?_, ?_⟩
  · intro U I _ _ K hK hKU
    have hmix := isMeasurementMixture_dephasing U
    refine (htest _ _ hmix hmix K K hK hK hKU hKU).1 ?_
    rw [visibility_dephasing_dephasing, OrdTest.otMed2_self]
  · intro I _ _ K hK hKΛ
    haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
    have hmix := isMeasurementMixture_twirledDephasing (n := Fin d)
    refine (htest _ _ hmix hmix K K hK hK hKΛ hKΛ).2 ?_
    rw [visibility_twirledDephasing, Fintype.card_fin]
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [le_div_iff₀ (by linarith)]
    linarith

end
end Indefinite
