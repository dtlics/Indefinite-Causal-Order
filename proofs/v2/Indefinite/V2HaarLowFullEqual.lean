import Indefinite.V2RecordPathZeroPairs
import Indefinite.V2HaarLowFullNorm

/-! # The unconditional norm bound at equal budgets -/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.LowFull

noncomputable section


/-- Use the identity on the entire returned control for the output test. -/
theorem normM_equal_budget {D k : ℕ}
    (S : TC.Sectors k D)
    (b : ℝ) (m : ℕ) (hb : 1 ≤ b) (hbα : b ≤ lowConsts9.α * 2 ^ k / 2)
    (hm : (m : ℝ) = b * 4 ^ k)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (π : Bool)
    (D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
    (T : TC.LowTest S (lowConsts9.δ / b) (lowConsts9.γ / b) P π)
    (hDE : (π = true ∧ D_op = (fun ϕ => TC.defect ϕ.Yh) ∧ E_op = fun _ => 1) ∨
      (π = false ∧ D_op = (fun ϕ => TC.defect ϕ.Xh) ∧ E_op = fun ϕ => TC.defect ϕ.Zh))
    (hcoeff : ∀ H t ϕ,
      T.coeff H t ϕ =
        BHtSet P k (TC.Dat k) π (lowConsts9.lam / b) lowConsts9.lam
          (D_op ϕ) (E_op ϕ) H.1 (slotSet P (!π)) t) :
    normM T ≤ CLemma9 * Real.sqrt b := by
  let LP := TC.LowParams.equal lowConsts9 k b m hb hbα hm
  have hη : LP.η b = lowConsts9.γ / b := TC.LowParams.equal_η
  have hout : LP.outBudget π = b := TC.LowParams.equal_outBudget π
  have hθ : outTheta LP π = lowConsts9.lam / b := by cases π <;> rfl
  obtain ⟨hD, hE, -⟩ := witness_props hDE
  have hall : ∀ T' : TC.LowTest S (lowConsts9.δ / b) (LP.η b) P π,
      (∀ H t ϕ, T'.coeff H t ϕ =
        BHtSet P k (TC.Dat k) π (lowConsts9.lam / b) lowConsts9.lam
          (D_op ϕ) (E_op ϕ) H.1 (slotSet P (!π)) t) →
      normM T' ≤ CLemma9 * Real.sqrt b := by
    intro T' hT
    rw [← hθ] at hT
    have hM := normM_le_CLemma9 P LP S π T' D_op E_op hT hD hE
    rw [hout] at hM
    exact hM
  rw [hη] at hall
  exact hall T hcoeff

end

end Indefinite.LApp.LowFull
