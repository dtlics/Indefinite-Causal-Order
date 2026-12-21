import Indefinite.V2HaarLowFullEqual
import Indefinite.V2HaarLowFullMass
import Indefinite.V2HaarLowFullScore

/-!
# Tagged pairs on both returned control sectors

The earlier extraction uses the correct-control sector. Restoring the
other sector costs at most `√ε` times the unconditional test norm.
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.LowFull

noncomputable section


/-- The two estimates with exactly the path-zero projector of Lemma 16.
The circuit's returned control is unrestricted. -/
theorem tagged_pairs_of_path_zero {D k : ℕ} [NeZero D]
    (S : TC.Sectors k D) (hn : n9Lemma9 ≤ 2 ^ k)
    (b : ℝ) (m : ℕ) (hb : 1 ≤ b) (hbα : b ≤ lowConsts9.α * 2 ^ k / 2)
    (hm : (m : ℝ) = b * 4 ^ k)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (hAlt : P.Alternating m) {ε : ℝ}
    (hP : PathZeroErrOnFam1 (TC.Dat k) P S (lowConsts9.δ / b) (lowConsts9.γ / b)
      (lowConsts9.δ / b) (lowConsts9.γ / b) 1 ε)
    (hsmall : ε ≤ c0Full * (lowConsts9.δ / b) * (lowConsts9.γ / b) ^ 2) :
    ∃ (π : Bool)
      (D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
      (T : TC.LowTest S (lowConsts9.δ / b) (lowConsts9.γ / b) P π),
      ((π = true ∧ D_op = (fun ϕ => TC.defect ϕ.Yh) ∧ E_op = fun _ => 1) ∨
        (π = false ∧ D_op = (fun ϕ => TC.defect ϕ.Xh) ∧ E_op = fun ϕ => TC.defect ϕ.Zh)) ∧
      (∀ H t ϕ,
        T.coeff H t ϕ =
          BHtSet P k (TC.Dat k) π (lowConsts9.lam / b) lowConsts9.lam
            (D_op ϕ) (E_op ϕ) H.1 (slotSet P (!π)) t) ∧
      κLemma9 * (lowConsts9.δ / b) / 2 ≤ mean T ∧
      normM T + T.normD ≤ 2 * CLemma9 * Real.sqrt b := by
  have hp : 0 ≤ lowConsts9.δ / b :=
    div_nonneg lowConsts9.δ_pos.le (zero_le_one.trans hb)
  have hsmall' : ε ≤ c0Lemma9 * (lowConsts9.δ / b) * (lowConsts9.γ / b) ^ 2 :=
    hsmall.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right c0Full_le hp) (sq_nonneg _))
  obtain ⟨π, D_op, E_op, T, hDE, hcoeff, hmean, hnorm⟩ :=
    LApp.tagged_pairs_of_path_zero S hn b m hb hbα hm P hAlt hP hsmall'
  have hM := normM_equal_budget S b m hb hbα hm P π D_op E_op T hDE hcoeff
  have hD : T.normD ≤ CLemma9 * Real.sqrt b :=
    (le_add_of_nonneg_left T.normM_nonneg).trans hnorm
  refine ⟨π, D_op, E_op, T, hDE, hcoeff,
    mean_ge_full T hb hsmall hmean hM (wrong_L2_le_equal T hb hP), ?_⟩
  exact (add_le_add hM hD).trans_eq (by ring)

end

end Indefinite.LApp.LowFull
