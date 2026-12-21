import Indefinite.V2HaarLowFullBellOperator
import Indefinite.V2HaarLowFullXor

/-!
# Lemma 16 with the Bell expression written out

The operator acts on the original simulator including every returned
control. The equality holds for every hidden-gate sample, with the same
witness before and after the XOR of the requested order.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open Matrix QIT MeasureTheory

namespace Indefinite.V2

open LApp LApp.LowFull

noncomputable section

/-- The same tagged witness with its complete Bell matrix identity. -/
def LowBellPairsOn {D k : ℕ} (S : TC.Sectors k D) (b : ℝ) (Ckt : Protocol D) : Prop :=
    let p := lowConsts9.δ / b
    let η := lowConsts9.γ / b
    ∃ (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1),
    let GA := lowCoherentGadget S p hp
    let fam := CoherentGadget.wrapFamily GA GA (LC.fam1Eq S p η hp hη)
    FamilyIn fam MixedPair ∧ PathZero.ExactLowPair S hp hη ∧
    ∃ (π : Bool)
      (D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
      (B : LC.BackwardData S Ckt π fam {H : LC.PIdx k // H ≠ 0}),
      ((π = true ∧ D_op = (fun ϕ => TC.defect ϕ.Yh) ∧ E_op = fun _ => 1) ∨
        (π = false ∧ D_op = (fun ϕ => TC.defect ϕ.Xh) ∧ E_op = fun ϕ => TC.defect ϕ.Zh)) ∧
      (∀ H (t : Fin Ckt.L) ϕ,
        B.coeff H t ϕ =
          pullbackTest (AncA := GA.Anc) (AncB := GA.Anc)
            (BHtSet Ckt k (TC.Dat k) π (lowConsts9.lam / b) lowConsts9.lam
              (D_op ϕ) (E_op ϕ) H.1 (slotSet Ckt (!π)) t)) ∧
      (∀ H, B.flow H = TC.uFlowOf π H.1) ∧
      (∀ H, B.gen H = LowFull.lowGen S H.1) ∧ B.corr = LowFull.lowCorr S π ∧
      (∀ ϕ, B.Mtest ϕ = liftLowBell S Ckt (A := GA.Anc)
        (∑ s ∈ slotSet Ckt (!π), ∑ t ∈ slotSet Ckt π,
          if s < t then
            ((psiRegs Ckt k (TC.Dat k)).bellAt .out (Oreg s) -
              (4 ^ k : ℂ)⁻¹ • (1 : CMatrix (PsiCfg Ckt k (TC.Dat k)))) *
            Bt Ckt k (TC.Dat k) π (lowConsts9.lam / b) (D_op ϕ) t *
            (Est Ckt k (TC.Dat k) π lowConsts9.lam (E_op ϕ) s t -
              (psiRegs Ckt k (TC.Dat k)).avAt (Oreg t)
                (Est Ckt k (TC.Dat k) π lowConsts9.lam (E_op ϕ) s t))
          else 0)) ∧
      κLemma9 * p / 2 ≤ pathUnsigned B ∧
      LC.L2 (LC.mu1 k (TC.Dat k)) (fun ϕ => B.Mtest ϕ *ᵥ B.w ϕ) +
        LC.L2 (LC.mu1 k (TC.Dat k)) B.Dv ≤ 2 * CLemma9 * Real.sqrt b ∧
      κLemma9 * p / 2 ≤
        (∫ θ, (star (correctedWithControl B (xorGate π) θ) ⬝ᵥ
          (B.Mtest θ *ᵥ correctedWithControl B (xorGate π) θ)).re ∂fam.μ) ∧
      LC.L2 fam.μ (fun θ => B.Mtest θ *ᵥ correctedWithControl B (xorGate π) θ) +
        LC.L2 fam.μ (derivWithControl B (xorGate π)) ≤ 2 * CLemma9 * Real.sqrt b

/-- Reconstruct the literal centered-Bell formula from the Pauli coefficients.
Both forms give the same operator on every vector. -/
theorem LowFullTaggedPairsOn.bell {D k : ℕ} {S : TC.Sectors k D} {b : ℝ} {Ckt : Protocol D}
    (h : LowFullTaggedPairsOn S b Ckt) : LowBellPairsOn S b Ckt := by
  unfold LowBellPairsOn
  intro p η
  obtain ⟨hp, hη, hmix, htable, π, D_op, E_op, B, hDE, hcoeff, hflow, hgen, hcorr, hmean, hnorm⟩ := h
  refine ⟨hp, hη, ?_⟩
  intro GA fam
  have hg : ∀ α, ∃ T, B.gen α = targetOp k T :=
    fun α => ⟨S.coreOp (Matrix.single .zero .zero 1) 1 (LC.pauli α.1), hgen α⟩
  have hc : ∀ θ, ∃ T, B.corr θ = targetOp k T :=
    fun θ => ⟨TC.lowPath0Rot S (TC.lowRetPair π θ), congrFun hcorr θ⟩
  have hm := mean_withControl_eq B _ (xorGate_unitary π) hg hc
  have hn := congrArg₂ (· + ·) (normM_withControl_eq B _ (xorGate_unitary π) hg hc)
    (normD_withControl_eq B _ (xorGate_unitary π))
  refine ⟨hmix, htable, π, D_op, E_op, B, hDE, hcoeff, hflow, hgen, hcorr,
    ?_, hmean, hnorm, hmean.trans_eq hm.symm, hn.trans_le hnorm⟩
  intro ϕ
  change B.Mtest ϕ = liftLowBell S Ckt (A := GA.Anc)
    (Mlow Ckt k (TC.Dat k) π (lowConsts9.lam / b) lowConsts9.lam (D_op ϕ) (E_op ϕ))
  rw [liftLowBell_Mlow]
  change (∑ H : {H : LC.PIdx k // H ≠ 0},
    LC.outRefOp Ckt fam.LA fam.LB (B.gen H) * LC.lift Ckt (B.Bcoeff H ϕ)) = _
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [hgen H]
  have hB : B.Bcoeff H ϕ =
      pullbackTest (AncA := GA.Anc) (AncB := GA.Anc)
        (MlowBH Ckt k (TC.Dat k) π (lowConsts9.lam / b) lowConsts9.lam
          (D_op ϕ) (E_op ϕ) H.1) := by
    unfold LC.BackwardData.Bcoeff MlowBH
    rw [pullbackTest_sum]
    exact Finset.sum_congr rfl fun t _ => hcoeff H t ϕ
  rw [hB]
  rfl

/-- **Lemma 16, Bell form.** The coefficient and the Bell display are
identities for the same witness on the original alternating circuit. -/
theorem lemma16_bell {D k q : ℕ} [NeZero D]
    {M : Type} [Fintype M] [DecidableEq M] (hD : 6 * 2 ^ k ≤ D)
    (b : ℝ) (m : ℕ) (hb : 1 ≤ b) (hbα : b ≤ lowPairAlpha * 2 ^ k)
    (hm : (m : ℝ) = b * 4 ^ k) (T : Simulator D q M) (hqm : q ≤ m)
    {ε : ℝ} (hAcc : AccurateOn T MixedPair ε)
    (hsmall : ε ≤ LowFull.c0Full * (lowConsts9.δ / b) * (lowConsts9.γ / b) ^ 2) :
    ∃ Ckt : Protocol D, Ckt.Alternating m ∧ Ckt.Implements T ∧
      LowBellPairsOn (TC.Sectors.std hD) b Ckt := by
  obtain ⟨Ckt, hAlt, hImpl, htest⟩ := lemma16 hD b m hb hbα hm T hqm hAcc hsmall
  exact ⟨Ckt, hAlt, hImpl, htest.bell⟩

end

end Indefinite.V2
