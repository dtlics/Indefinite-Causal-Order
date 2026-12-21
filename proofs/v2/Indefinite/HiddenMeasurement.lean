import Indefinite.OrdinaryCircuit
import Indefinite.HMReduction

/-!
# Lemma 7 (A hidden measurement)

*Let `ρ(A)` be the final state of an ordinary adaptive circuit using `q` calls to `A` on `ℂ^d`.
For Haar-random `U`, `TD(E_U ρ(Δ_U), ρ(E_U Δ_U)) = O(q/√d)`.*

`ρ(A)` is `circuitState tree K K` for a Kraus family `K` of `A` (both boxes of the tree are `A`).
`E_U ρ(Δ_U)` is the entrywise Haar average of the final states with the basis-measurement Kraus
family `basisProjection U`, and `E_U Δ_U = Λ = twirledDephasing` (`haar_average_dephasing`), given
by any Kraus family `L`.  `TD` is the normalized trace distance `½‖·‖₁`.  A tree with budget `q`
makes at most `q` calls on every path.

`hidden_measurement_fixed` is the form used for noise and for two devices: the second box is a
fixed channel `N` (an allowed circuit operation between queries), and the bound counts only the
calls to the measured box (`firstCalls`, the largest number on a path).
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory ICO.SwitchObservable

namespace Indefinite
noncomputable section

/-- The largest number of calls to the first box on a path of the tree. -/
def firstCalls {H O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O] {q : ℕ}
    {B : Type} [Fintype B] [DecidableEq B] (tree : ICO.BudgetQueryTree.Tree H O q B) : ℕ := by
  induction tree with
  | stop _ => exact 0
  | query b _ ih => exact (if b then 0 else 1) + ih
  | node _ _ ih => exact Finset.univ.sup ih

/-- **Lemma 7 (A hidden measurement).** -/
theorem hidden_measurement :
    ∃ C : ℝ, ∀ {d : ℕ} [NeZero d] {q : ℕ} {M O : Type} [Fintype M] [DecidableEq M]
      [Fintype O] [DecidableEq O] (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit)
      {I : Type} [Fintype I] [DecidableEq I] (L : I → CMatrix (Fin d))
      (hL : ∑ i, (L i)ᴴ * L i = 1),
      MatrixMap.ofKraus L = twirledDephasing →
        normalizedTraceDistance
            (Matrix.of fun a b => ∫ U, circuitState tree (basisProjection (U : CMatrix (Fin d)))
                (basisProjection (U : CMatrix (Fin d)))
                (hidden_basis_kraus_complete _ U.2.1 U.2.2)
                (hidden_basis_kraus_complete _ U.2.1 U.2.2) a b ∂unitaryHaarMeasure (a := Fin d))
            (circuitState tree L L hL hL) ≤
          C * q / Real.sqrt d := by
  refine ⟨30000, ?_⟩
  intro d _ q M O _ _ _ _ tree I _ _ L hL hΛ
  exact HM.circuit_bound tree L hL hΛ

/-- **Lemma 7 with a fixed channel between the calls.**  The first box measures in the hidden
basis `U` (resp. applies `Λ`); the second box is a fixed channel `N`.  The bound counts the calls
to the first box. -/
theorem hidden_measurement_fixed :
    ∃ C : ℝ, ∀ {d : ℕ} [NeZero d] {q : ℕ} {M O : Type} [Fintype M] [DecidableEq M]
      [Fintype O] [DecidableEq O] (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit)
      {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      (L : I → CMatrix (Fin d)) (hL : ∑ i, (L i)ᴴ * L i = 1)
      (N : J → CMatrix (Fin d)) (hN : ∑ j, (N j)ᴴ * N j = 1),
      MatrixMap.ofKraus L = twirledDephasing →
        normalizedTraceDistance
            (Matrix.of fun a b => ∫ U, circuitState tree (basisProjection (U : CMatrix (Fin d))) N
                (hidden_basis_kraus_complete _ U.2.1 U.2.2) hN a b ∂unitaryHaarMeasure (a := Fin d))
            (circuitState tree L N hL hN) ≤
          C * firstCalls tree / Real.sqrt d := by
  obtain ⟨C, hC⟩ := hidden_measurement
  refine ⟨C, ?_⟩
  intro d _ q M O _ _ _ _ tree I J _ _ _ _ L hL N hN hΛ
  obtain ⟨t', ht'⟩ := HM.absorb_exists tree N hN
  have key := hC t' L hL hΛ
  have e1 : (Matrix.of fun a b => ∫ U, circuitState tree (basisProjection (U : CMatrix (Fin d))) N
      (hidden_basis_kraus_complete _ U.2.1 U.2.2) hN a b ∂unitaryHaarMeasure (a := Fin d)) =
      Matrix.of fun a b => ∫ U, circuitState t' (basisProjection (U : CMatrix (Fin d)))
        (basisProjection (U : CMatrix (Fin d))) (hidden_basis_kraus_complete _ U.2.1 U.2.2)
        (hidden_basis_kraus_complete _ U.2.1 U.2.2) a b ∂unitaryHaarMeasure (a := Fin d) := by
    ext a b
    simp only [Matrix.of_apply]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    exact (congrFun (congrFun (ht' (basisProjection (U : CMatrix (Fin d)))
      (hidden_basis_kraus_complete _ U.2.1 U.2.2)) a) b).symm
  rw [e1, ← ht' L hL]
  exact key

end
end Indefinite
