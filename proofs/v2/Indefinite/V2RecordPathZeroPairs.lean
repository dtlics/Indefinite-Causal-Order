import Indefinite.V2RecordPathZeroRecord

/-! # Equal budgets and the actual weights of the tagged test -/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp

noncomputable section


/-- Along an alternating schedule the coefficient uses precisely `λ/b` on
the outward call and `λ` on the earlier return. Only path-zero accuracy is
required on the record protocol. -/
theorem tagged_pairs_of_path_zero {D k : ℕ} [NeZero D]
    (S : TC.Sectors k D) (hn : n9Lemma9 ≤ 2 ^ k)
    (b : ℝ) (m : ℕ) (hb : 1 ≤ b) (hbα : b ≤ lowConsts9.α * 2 ^ k / 2)
    (hm : (m : ℝ) = b * 4 ^ k)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (hAlt : P.Alternating m) {ε : ℝ}
    (hP : PathZeroErrOnFam1 (TC.Dat k) P S (lowConsts9.δ / b) (lowConsts9.γ / b)
      (lowConsts9.δ / b) (lowConsts9.γ / b) 1 ε)
    (hsmall : ε ≤ c0Lemma9 * (lowConsts9.δ / b) * (lowConsts9.γ / b) ^ 2) :
    ∃ (π : Bool)
      (D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
      (T : TC.LowTest S (lowConsts9.δ / b) (lowConsts9.γ / b) P π),
      ((π = true ∧ D_op = (fun ϕ => TC.defect ϕ.Yh) ∧ E_op = fun _ => 1) ∨
        (π = false ∧ D_op = (fun ϕ => TC.defect ϕ.Xh) ∧ E_op = fun ϕ => TC.defect ϕ.Zh)) ∧
      (∀ H t ϕ,
        T.coeff H t ϕ =
          BHtSet P k (TC.Dat k) π (lowConsts9.lam / b) lowConsts9.lam
            (D_op ϕ) (E_op ϕ) H.1 (slotSet P (!π)) t) ∧
      κLemma9 * (lowConsts9.δ / b) ≤ T.mean ∧
      T.normM + T.normD ≤ CLemma9 * Real.sqrt b := by
  let LP := TC.LowParams.equal lowConsts9 k b m hb hbα hm
  have hε' : ε ≤ c0Lemma9 * LP.score := by
    change ε ≤ c0Lemma9 * (TC.LowParams.equal lowConsts9 k b m hb hbα hm).score
    rw [TC.LowParams.equal_score]
    refine hsmall.trans (le_of_eq ?_)
    ring
  have hP' : PathZeroErrOnFamLow P S LP ε := by
    change PathZeroErrOnFam1 (TC.Dat k) P S
      (lowConsts9.δ / b) (LP.η b) (lowConsts9.δ / b) (LP.η b) 1 ε
    rw [TC.LowParams.equal_η]
    exact hP
  obtain ⟨π, D_op, E_op, T, hDE, hcoeff, -, -, -, hmean, hnorm⟩ :=
    low_test_explicit_path_zero P LP S hAlt.countLE hn hP' hε'
  have hret : LP.pi (LP.retBudget π) = lowConsts9.δ / b := by
    change (TC.LowParams.equal lowConsts9 k b m hb hbα hm).pi
        ((TC.LowParams.equal lowConsts9 k b m hb hbα hm).retBudget π) = lowConsts9.δ / b
    rw [TC.LowParams.equal_retBudget π, TC.LowParams.equal_pi b]
  have hout : LP.outBudget π = b := TC.LowParams.equal_outBudget π
  have hθ : outTheta LP π = lowConsts9.lam / b := by cases π <;> rfl
  rw [hret] at hmean
  rw [hout] at hnorm
  rw [hθ] at hcoeff
  refine ⟨π, D_op, E_op, ?_⟩
  have hη : LP.η b = lowConsts9.γ / b := TC.LowParams.equal_η
  rw [← hη]
  exact ⟨T, hDE, hcoeff, hmean, hnorm⟩

end

end Indefinite.LApp
