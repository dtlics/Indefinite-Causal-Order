import Indefinite.V2RecordPathZeroBoth
import Indefinite.V2HaarLowFullRecord
import Indefinite.V2HaarLowFullPairs

/-!
# Lemma 16 on the original simulator with both controls

The input hypothesis is accuracy on mixed-unitary channels. The proof
passes through the path-zero estimate on a record protocol. The test,
the derivative and both bounds in the conclusion are on the original
protocol, over the exact mixed-unitary family. The test and the correction act on
both returned control sectors. Only the target path is projected.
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
def LowFullTaggedPairsOn {D k : ℕ} (S : TC.Sectors k D) (b : ℝ) (Ckt : Protocol D) : Prop :=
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
      κLemma9 * p / 2 ≤ pathUnsigned B ∧
      LC.L2 (LC.mu1 k (TC.Dat k)) (fun ϕ => B.Mtest ϕ *ᵥ B.w ϕ) +
        LC.L2 (LC.mu1 k (TC.Dat k)) B.Dv ≤ 2 * CLemma9 * Real.sqrt b

/-- The mixed-unitary accuracy assumption supplies all path-zero accuracy
internally. The result is on any given alternating implementation. -/
theorem full_tagged_pairs_on_original_protocol {D k q : ℕ} [NeZero D]
    {M : Type} [Fintype M] [DecidableEq M] (S : TC.Sectors k D)
    (hn : n9Lemma9 ≤ 2 ^ k)
    (b : ℝ) (m : ℕ) (hb : 1 ≤ b) (hbα : b ≤ lowConsts9.α * 2 ^ k / 2)
    (hm : (m : ℝ) = b * 4 ^ k) {T : Simulator D q M}
    (Ckt : Protocol D) (hAlt : Ckt.Alternating m) (hImpl : Ckt.Implements T)
    {ε : ℝ} (hAcc : AccurateOn T MixedPair ε)
    (hsmall : ε ≤ LowFull.c0Full * (lowConsts9.δ / b) * (lowConsts9.γ / b) ^ 2) :
    LowFullTaggedPairsOn S b Ckt := by
  unfold LowFullTaggedPairsOn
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
  refine ⟨wrapFamily_fam1Eq_in_mixedPair S hp hη, PathZero.exact_low_pair S hp hη, ?_⟩
  let P := pathRecord S hp Ckt
  have hAlt' : P.Alternating m := hAlt
  have hP : TC.PathZeroErrOnFam1 (TC.Dat k) P S p η p η 1 ε :=
    pathZeroErrOnFam1_lowWrap S hp hη hImpl hAcc
  obtain ⟨π, D_op, E_op, T_low, hDE, hcoeff, hmean, hnorm⟩ :=
    LowFull.tagged_pairs_of_path_zero S hn b m hb hbα hm P hAlt' hP hsmall
  obtain ⟨B, hbcoef, hflow, hgen, hcorr, hmean', hnD, hnM, -⟩ :=
    LowFull.pullback_low_unsigned S hp hη Ckt π T_low
  refine ⟨π, D_op, E_op, B, hDE, ?_, hflow, hgen, hcorr,
    hmean.trans_eq hmean'.symm, (add_le_add hnM hnD).trans hnorm⟩
  intro H t ϕ
  exact (hbcoef H t ϕ).trans
    (congrArg (pullbackTest (AncA := GA.Anc) (AncB := GA.Anc)) (hcoeff H t ϕ))

/-- A q-query simulator needs no preselected schedule. The given budget
suffices, with no extra query for either the wrapper or the final reset. -/
theorem full_tagged_pairs_for_simulator {D k q : ℕ} [NeZero D]
    {M : Type} [Fintype M] [DecidableEq M] (S : TC.Sectors k D)
    (hn : n9Lemma9 ≤ 2 ^ k)
    (b : ℝ) (m : ℕ) (hb : 1 ≤ b) (hbα : b ≤ lowConsts9.α * 2 ^ k / 2)
    (hm : (m : ℝ) = b * 4 ^ k) (T : Simulator D q M) (hqm : q ≤ m)
    {ε : ℝ} (hAcc : AccurateOn T MixedPair ε)
    (hsmall : ε ≤ LowFull.c0Full * (lowConsts9.δ / b) * (lowConsts9.γ / b) ^ 2) :
    ∃ Ckt : Protocol D, Ckt.Alternating m ∧ Ckt.Implements T ∧ LowFullTaggedPairsOn S b Ckt := by
  obtain ⟨Ckt, hAlt, hImpl⟩ := TC.schedule_exists T m hqm
  exact ⟨Ckt, hAlt, hImpl, full_tagged_pairs_on_original_protocol S hn b m hb hbα hm
    Ckt hAlt hImpl hAcc hsmall⟩

/-- A single absolute range constant absorbs the dimension threshold. -/
def lowPairAlpha : ℝ := min (lowConsts9.α / 2) (1 / ((n9Lemma9 : ℝ) + 1))

theorem lowPairAlpha_pos : 0 < lowPairAlpha :=
  lt_min (half_pos lowConsts9.α_pos) (by positivity)

theorem lowPairAlpha_range {k : ℕ} {b : ℝ} (hb : 1 ≤ b) (h : b ≤ lowPairAlpha * 2 ^ k) :
    n9Lemma9 ≤ 2 ^ k ∧ b ≤ lowConsts9.α * 2 ^ k / 2 := by
  have h2 : (0 : ℝ) ≤ 2 ^ k := by positivity
  constructor
  · have hn : 1 ≤ 1 / ((n9Lemma9 : ℝ) + 1) * 2 ^ k :=
      hb.trans (h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h2))
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity : 0 < (n9Lemma9 : ℝ) + 1),
      one_mul] at hn
    have hl : (n9Lemma9 : ℝ) ≤ 2 ^ k := (le_add_of_nonneg_right zero_le_one).trans hn
    exact_mod_cast hl
  · rw [← div_mul_eq_mul_div]
    exact h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h2)

/-- **Lemma 16.** The path-only, equal-budget test on an implementation
of a given simulator, throughout `1 ≤ b ≤ α n`. The constants are absolute.
Only accuracy on mixed-unitary pairs is assumed. -/
theorem lemma16 {D k q : ℕ} [NeZero D]
    {M : Type} [Fintype M] [DecidableEq M] (hD : 6 * 2 ^ k ≤ D)
    (b : ℝ) (m : ℕ) (hb : 1 ≤ b) (hbα : b ≤ lowPairAlpha * 2 ^ k)
    (hm : (m : ℝ) = b * 4 ^ k) (T : Simulator D q M) (hqm : q ≤ m)
    {ε : ℝ} (hAcc : AccurateOn T MixedPair ε)
    (hsmall : ε ≤ LowFull.c0Full * (lowConsts9.δ / b) * (lowConsts9.γ / b) ^ 2) :
    ∃ Ckt : Protocol D, Ckt.Alternating m ∧ Ckt.Implements T ∧
      LowFullTaggedPairsOn (TC.Sectors.std hD) b Ckt := by
  obtain ⟨hn, hα⟩ := lowPairAlpha_range hb hbα
  exact full_tagged_pairs_for_simulator (TC.Sectors.std hD) hn b m hb hα hm T hqm hAcc hsmall

end

end Indefinite.V2
