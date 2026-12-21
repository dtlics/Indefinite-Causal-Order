import Indefinite.LAppLemma9
import Indefinite.PBTPortBound

/-! # The tagged-pair witness under path-zero accuracy

The low-regime reduction to mixed-unitary boxes supplies the path-zero
hypothesis. The same witness has the explicit coefficients of v2 Lemma 16,
the two quantitative bounds and the derivative over all return slots. -/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp

noncomputable section

/-- The explicit centered coefficients on the record protocol require only
path-zero accuracy. The port bound is discharged internally. -/
theorem lemma9_concrete_BHtSet_of_pathZero {D k : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (LP : TC.LowParams lowConsts9 k) (S : TC.Sectors k D)
    (hCount : P.CountLE LP.mA LP.mB) (hn : n9Lemma9 ≤ 2 ^ k) {ε : ℝ}
    (hP : PathZeroErrOnFamLow P S LP ε) (hsmall : ε ≤ c0Lemma9 * LP.score) :
    ∃ (π : Bool)
      (D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
      (T : TC.LowTest2 S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r P π),
      ((π = true ∧ D_op = (fun ϕ => TC.defect ϕ.Yh) ∧ E_op = fun _ => 1) ∨
        (π = false ∧ D_op = (fun ϕ => TC.defect ϕ.Xh) ∧ E_op = fun ϕ => TC.defect ϕ.Zh)) ∧
      (∀ H t ϕ,
        T.coeff H t ϕ =
          BHtSet P k (TC.Dat k) π (outTheta LP π) lowConsts9.lam
            (D_op ϕ) (E_op ϕ) H.1 (slotSet P (!π)) t) ∧
      (∀ H t ϕ,
        T.coeff H t ϕ =
          if t ∈ slotSet P π then
            (4 ^ k : ℂ)⁻¹ • ∑ s ∈ (slotSet P (!π)).filter (· < t),
              (refEnvRegs P.L k (TC.Dat k)).op1 (Oreg s) (LC.pauli H.1)ᵀ *
                BtEnv P k (TC.Dat k) π (outTheta LP π) (D_op ϕ) t *
                (EstEnv P k (TC.Dat k) π lowConsts9.lam (E_op ϕ) s t -
                  (refEnvRegs P.L k (TC.Dat k)).avAt (Oreg t)
                    (EstEnv P k (TC.Dat k) π lowConsts9.lam (E_op ϕ) s t))
          else 0) ∧
      (∀ ϕ,
        T.Mtest ϕ = MlowOut P S π (outTheta LP π) lowConsts9.lam (D_op ϕ) (E_op ϕ)) ∧
      (∀ ϕ,
        T.Dv ϕ = DvLow P k (TC.Dat k) π (outTheta LP π) lowConsts9.lam (D_op ϕ) (E_op ϕ)
          S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r ϕ (LC.basisInput S π)) ∧
      κLemma9 * LP.pi (LP.retBudget π) ≤ T.mean ∧
      T.normM + T.normD ≤ CLemma9 * Real.sqrt (LP.outBudget π) := by
  obtain ⟨π, D_op, E_op, hDE, hmean⟩ :=
    mean_ge_out_of_pathZero P PBT.portBound LP S hCount lowConsts9_γ_sq_le lowConsts9_lam_le
      lowConsts9_α_le hn
      (fun θ => hP
        ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
        ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
        ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
        ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
        ⟨LP.r_pos.le, LP.r_le⟩ θ) hsmall
  obtain ⟨hD, hE, hD_cont, hE_cont, hD_inv, hE_inv⟩ := witness_props hDE
  refine ⟨π, D_op, E_op,
    lowTestOf P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π
      (outTheta_pos LP π).le lowConsts9.lam_pos.le D_op E_op hD_cont hE_cont hD_inv hE_inv,
    hDE, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · rw [lowTestOf_mean]
    simpa only [TC.LowParams.retBudget] using hmean
  · exact lowTestOf_norm_sum_le_low P LP S hCount π D_op E_op hD_cont hE_cont hD_inv hE_inv hD hE

end

end Indefinite.LApp

#print axioms Indefinite.LApp.lemma9_concrete_BHtSet_of_pathZero
