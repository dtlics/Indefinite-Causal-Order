import Indefinite.V2RecordPathZeroLow
import Indefinite.V2RecordPathZeroPairs

/-!
# A tagged-pair test on the original simulator

The input hypothesis is accuracy on mixed-unitary channels. The proof
passes through the path-zero estimate on a record protocol. The test,
the derivative and both bounds in the conclusion are on the original
protocol, over a family of mixed-unitary channels.
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder
open Matrix MeasureTheory QIT

namespace Indefinite.V2

open LApp

noncomputable section


/-- The low-regime witness of the tagged-pair lemma. The two choices of
defects correspond to exchanging the requested orders. The coefficients
contain the centered Bell expansion on the earlier returns and the centered
weighted test on the later outward slot. -/
def TaggedPairsOn {D k : ℕ} (S : TC.Sectors k D) (b : ℝ) (Ckt : Protocol D) : Prop :=
    let p := lowConsts9.δ / b
    let η := lowConsts9.γ / b
    ∃ (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1),
    let GA := lowCoherentGadget S p hp
    let fam := CoherentGadget.wrapFamily GA GA (LC.fam1Eq S p η hp hη)
    FamilyIn fam MixedPair ∧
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
      (∀ H, B.gen H = TC.lowGen S π H.1) ∧ B.corr = TC.lowCorr S π ∧
      κLemma9 * p ≤ pathUnsigned B ∧
      LC.L2 (LC.mu1 k (TC.Dat k)) (fun ϕ => B.Mtest ϕ *ᵥ B.w ϕ) +
        LC.L2 (LC.mu1 k (TC.Dat k)) B.Dv ≤ CLemma9 * Real.sqrt b

/-- The mixed-unitary accuracy assumption supplies all path-zero accuracy
internally. The result is on any given alternating implementation. -/
theorem tagged_pairs_on_original_protocol {D k q : ℕ} [NeZero D]
    {M : Type} [Fintype M] [DecidableEq M] (S : TC.Sectors k D)
    (hn : n9Lemma9 ≤ 2 ^ k)
    (b : ℝ) (m : ℕ) (hb : 1 ≤ b) (hbα : b ≤ lowConsts9.α * 2 ^ k / 2)
    (hm : (m : ℝ) = b * 4 ^ k) {T : Simulator D q M}
    (Ckt : Protocol D) (hAlt : Ckt.Alternating m) (hImpl : Ckt.Implements T)
    {ε : ℝ} (hAcc : AccurateOn T MixedPair ε)
    (hsmall : ε ≤ c0Lemma9 * (lowConsts9.δ / b) * (lowConsts9.γ / b) ^ 2) :
    TaggedPairsOn S b Ckt := by
  unfold TaggedPairsOn
  intro p η
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hp : p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg lowConsts9.δ_pos.le hbpos.le,
      div_le_one_of_le₀ (lowConsts9.δ_le_one.trans hb) hbpos.le⟩
  have hη : η ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg lowConsts9.γ_pos.le hbpos.le,
      div_le_one_of_le₀ (lowConsts9.γ_le_one.trans hb) hbpos.le⟩
  refine ⟨hp, hη, ?_⟩
  intro GA fam
  refine ⟨wrapFamily_fam1Eq_in_mixedPair S hp hη, ?_⟩
  let P := pathRecord S hp Ckt
  have hAlt' : P.Alternating m := hAlt
  have hP : TC.PathZeroErrOnFam1 (TC.Dat k) P S p η p η 1 ε :=
    pathZeroErrOnFam1_lowWrap S hp hη hImpl hAcc
  obtain ⟨π, D_op, E_op, T_low, hDE, hcoeff, hmean, hnorm⟩ :=
    tagged_pairs_of_path_zero S hn b m hb hbα hm P hAlt' hP hsmall
  obtain ⟨B, hbcoef, hflow, hgen, hcorr, hmean', hnD, hnM, -⟩ :=
    pullback_low_unsigned S hp hη Ckt π T_low
  refine ⟨π, D_op, E_op, B, hDE, ?_, hflow, hgen, hcorr,
    hmean.trans_eq hmean'.symm, (add_le_add hnM hnD).trans hnorm⟩
  intro H t ϕ
  exact (hbcoef H t ϕ).trans
    (congrArg (pullbackTest (AncA := GA.Anc) (AncB := GA.Anc)) (hcoeff H t ϕ))

/-- A q-query simulator needs no preselected schedule. The given budget
suffices, with no extra query for either the wrapper or the final reset. -/
theorem tagged_pairs_for_simulator {D k q : ℕ} [NeZero D]
    {M : Type} [Fintype M] [DecidableEq M] (S : TC.Sectors k D)
    (hn : n9Lemma9 ≤ 2 ^ k)
    (b : ℝ) (m : ℕ) (hb : 1 ≤ b) (hbα : b ≤ lowConsts9.α * 2 ^ k / 2)
    (hm : (m : ℝ) = b * 4 ^ k) (T : Simulator D q M) (hqm : q ≤ m)
    {ε : ℝ} (hAcc : AccurateOn T MixedPair ε)
    (hsmall : ε ≤ c0Lemma9 * (lowConsts9.δ / b) * (lowConsts9.γ / b) ^ 2) :
    ∃ Ckt : Protocol D, Ckt.Alternating m ∧ Ckt.Implements T ∧ TaggedPairsOn S b Ckt := by
  obtain ⟨Ckt, hAlt, hImpl⟩ := TC.schedule_exists T m hqm
  exact ⟨Ckt, hAlt, hImpl, tagged_pairs_on_original_protocol S hn b m hb hbα hm
    Ckt hAlt hImpl hAcc hsmall⟩

end

end Indefinite.V2
