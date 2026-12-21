import Indefinite.LBCore
import Indefinite.HiddenMeasurement

/-!
# Lemma 10, a fixed Haar basis versus averaging at each call

The Haar identity includes a one-dimensional target. The comparison uses
an explicit complete Kraus family of the averaged channel.
-/

set_option autoImplicit false

open Matrix QIT MeasureTheory ICO.SwitchObservable
open scoped ComplexOrder MatrixOrder

namespace Indefinite
noncomputable section

/-- In one dimension the unique basis projector and the channel it induces
are both identities. This also covers nontrivial registers by the Haar formula. -/
theorem haar_average_dephasing_nonempty {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (X : CMatrix n) (a b : n) :
    ∫ U, dephasing (U : CMatrix n) X a b ∂unitaryHaarMeasure (a := n) =
      twirledDephasing X a b := by
  rcases subsingleton_or_nontrivial n with hs | hn
  · letI : Unique n := ⟨⟨a⟩, fun _ => Subsingleton.elim _ _⟩
    have hU (U : Matrix.unitaryGroup n ℂ) : dephasing (U : CMatrix n) X = X := by
      have hP := basisProjection_complete (U : CMatrix n) U.2.2
      rw [Fintype.sum_unique] at hP
      change ∑ i, basisProjection (U : CMatrix n) i * X *
        (basisProjection (U : CMatrix n) i)ᴴ = X
      rw [Fintype.sum_unique, hP,
        Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    have hΩ : depolarizing X = X := by
      ext i j
      rw [Subsingleton.elim i (default : n), Subsingleton.elim j (default : n)]
      simp [depolarizing, Matrix.trace, Matrix.traceLinearMap]
    simp only [hU, integral_const, probReal_univ, one_smul]
    rw [twirledDephasing, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smul_apply, hΩ, Fintype.card_unique, Nat.cast_one, one_smul, ← two_smul ℝ X,
      one_add_one_eq_two, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  · exact haar_average_dephasing X a b

/-- The explicit comparison channel is the average over bases, and each tree
obeys the same bound without a hypothesis providing a Kraus representation. -/
theorem hidden_measurement_haar {d : ℕ} [NeZero d] :
    let L := OLB.twirledKraus (Fin d)
    let hL := OLB.twirledKraus_complete (Fin d)
    (∀ (X : CMatrix (Fin d)) (a b : Fin d), MatrixMap.ofKraus L X a b =
      ∫ U, dephasing (U : CMatrix (Fin d)) X a b ∂unitaryHaarMeasure (a := Fin d)) ∧
    ∀ {q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
      (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit),
      normalizedTraceDistance
        (Matrix.of fun a b => ∫ U, circuitState tree (basisProjection (U : CMatrix (Fin d)))
          (basisProjection (U : CMatrix (Fin d)))
          (hidden_basis_kraus_complete _ U.2.1 U.2.2)
          (hidden_basis_kraus_complete _ U.2.1 U.2.2) a b ∂unitaryHaarMeasure (a := Fin d))
        (circuitState tree L L hL hL) ≤ 30000 * q / Real.sqrt d := by
  intro L hL
  constructor
  · intro X a b
    rw [haar_average_dephasing_nonempty, show MatrixMap.ofKraus L = twirledDephasing from
      OLB.ofKraus_twirledKraus (Fin d)]
  · intro q M O _ _ _ _ tree
    exact HM.circuit_bound tree L hL (OLB.ofKraus_twirledKraus (Fin d))

end
end Indefinite
