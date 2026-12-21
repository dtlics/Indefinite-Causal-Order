import Indefinite.V2HaarLowFullXorCore
import Indefinite.V2HaarLowFull

/-!
# Lemma 16 with the XOR applied before the terminal correction

The test and its derivative are evaluated on the simulator itself.
The same witness works with either convention for the returned control.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.V2
open LApp LApp.LowFull

noncomputable section

/-- The branch output includes the XOR by the requested order. The
variation differentiates this output before lifting the coefficients. -/
def LowFullTaggedPairsOnXor {D k : ℕ} (S : TC.Sectors k D) (b : ℝ) (Ckt : Protocol D) : Prop :=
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
      κLemma9 * p / 2 ≤
        (∫ θ, (star (correctedWithControl B (xorGate π) θ) ⬝ᵥ
          (B.Mtest θ *ᵥ correctedWithControl B (xorGate π) θ)).re ∂fam.μ) ∧
      LC.L2 fam.μ (fun θ => B.Mtest θ *ᵥ correctedWithControl B (xorGate π) θ) +
        LC.L2 fam.μ (derivWithControl B (xorGate π)) ≤ 2 * CLemma9 * Real.sqrt b

/-- The control convention changes neither estimate. -/
theorem lowFullTaggedPairsOnXor_iff {D k : ℕ} (S : TC.Sectors k D) (b : ℝ) (Ckt : Protocol D) :
    LowFullTaggedPairsOnXor S b Ckt ↔ LowFullTaggedPairsOn S b Ckt := by
  constructor <;>
    rintro ⟨hp, hη, hFam, hExact, π, D_op, E_op, B, hDE, hcoef, hflow, hgen, hcorr, hmean, hnorm⟩
  all_goals
    have hg : ∀ α, ∃ T, B.gen α = targetOp k T :=
      fun α => ⟨S.coreOp (Matrix.single .zero .zero 1) 1 (LC.pauli α.1), hgen α⟩
    have hc : ∀ θ, ∃ T, B.corr θ = targetOp k T :=
      fun θ => ⟨TC.lowPath0Rot S (TC.lowRetPair π θ), congrFun hcorr θ⟩
    have hm := mean_withControl_eq B _ (xorGate_unitary π) hg hc
    have hn := congrArg₂ (· + ·) (normM_withControl_eq B _ (xorGate_unitary π) hg hc)
      (normD_withControl_eq B _ (xorGate_unitary π))
    refine ⟨hp, hη, hFam, hExact, π, D_op, E_op, B, hDE, hcoef, hflow, hgen, hcorr, ?_⟩
  · exact ⟨hmean.trans_eq hm, hn.symm.trans_le hnorm⟩
  · exact ⟨hmean.trans_eq hm.symm, hn.trans_le hnorm⟩

/-- Lemma 16 in the returned-control convention of the manuscript. -/
theorem lemma16_xor {D k q : ℕ} [NeZero D]
    {M : Type} [Fintype M] [DecidableEq M] (hD : 6 * 2 ^ k ≤ D)
    (b : ℝ) (m : ℕ) (hb : 1 ≤ b) (hbα : b ≤ lowPairAlpha * 2 ^ k)
    (hm : (m : ℝ) = b * 4 ^ k) (T : Simulator D q M) (hqm : q ≤ m)
    {ε : ℝ} (hAcc : AccurateOn T MixedPair ε)
    (hsmall : ε ≤ LowFull.c0Full * (lowConsts9.δ / b) * (lowConsts9.γ / b) ^ 2) :
    ∃ Ckt : Protocol D, Ckt.Alternating m ∧ Ckt.Implements T ∧
      LowFullTaggedPairsOnXor (TC.Sectors.std hD) b Ckt := by
  obtain ⟨Ckt, ha, hi, ht⟩ := lemma16 hD b m hb hbα hm T hqm hAcc hsmall
  exact ⟨Ckt, ha, hi, (lowFullTaggedPairsOnXor_iff _ _ _).mpr ht⟩

end
end Indefinite.V2
