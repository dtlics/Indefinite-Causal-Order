import Indefinite.V2HaarAlignOperator
import Indefinite.V2HaarBoundedBase
import Indefinite.V2HaarSampled

/-!
# Uniform operator bounds for the measurement record

These estimates hold simultaneously on the entire product of unit spheres.
They therefore apply before the average over the common record. The norm
here is the Hilbert space operator norm, including for the lifted tests.
-/

set_option autoImplicit false

open Matrix QIT
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Indefinite.LApp.Haar

open LC Weights

noncomputable section

variable {k L D : ℕ} {cs : TC.HighConsts}

/-- Both unlifted maps are uniformly bounded in operator norm. Every inverse
also satisfies the normalized trace estimate, for all three lists. -/
theorem record_filter_bounds (HP : TC.HighParams cs k) (hk : 2 ≤ k)
    (hL : L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8) (pat b : Fin L → Bool)
    (x : Draws k L) (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) :
    (∀ ℓ t, ‖filterInv pat HP.a b x ℓ t‖ ≤ 2 ∧
      (1 + 2 * cs.lam)⁻¹ ≤ (avg (filterInv pat HP.a b x ℓ t)).re) ∧
    (∀ i, normU pat HP.a b x i ≤ 2) ∧
    (∀ i, ‖rFilt pat HP.a b x i‖ ≤ 5 / 2) ∧
    (∀ i (M : CMatrix (TC.Dat k)), ‖calibU (uFilt pat HP.a b x i) M‖ ≤ 8 * ‖M‖) ∧
    (∀ (i : Fin L) (M : CMatrix (TC.Dat k)), ‖calibD (filterInv pat HP.a b x .v i) M‖ ≤ 25 / 4 * ‖M‖) := by
  obtain ⟨des, j, hj⟩ := Design.exists_contains x hx
  have he : (fun i => des.g (j i)) = x := funext hj
  let r := pickRec des b j
  have hbd := a_mul_length_le HP hL
  rw [← he]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ t
    rw [filterInv_of_design]
    exact ⟨norm_Ci_le des pat HP.a ℓ t r,
      avg_Ci_ge des pat HP.a HP.a_pos.le cs.lam_pos.le hbd ℓ t r⟩
  · intro i
    rw [normU, uFilt, filterInv_of_design]
    exact c_le_two des pat HP.a hk HP.a_pos.le cs.lam_pos.le hlam hbd i r
  · intro i
    rw [rFilt, filterInv_of_design]
    exact (norm_Rv_le des pat HP.a HP.a_pos.le cs.lam_pos.le hbd i r).trans (by linarith)
  · intro i M
    rw [uFilt, filterInv_of_design]
    exact Sampled.norm_Ui_le_eight des pat HP hk hL hlam i r M
  · intro i M
    rw [filterInv_of_design]
    exact norm_Ds_le des pat HP.a HP.a_pos.le cs.lam_pos.le hlam hbd i r M

/-- The positive Bell test dominates the signed one and controls its square.
This holds for arbitrary centers distinct from the tested input. -/
theorem record_positive_test {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (ℛ : TC.Regs Ω L k) (pat : Fin L → Bool) (a : ℝ) (b : Fin L → Bool)
    (x : Draws k L) (hx : ∀ i, star (x i) ⬝ᵥ x i = 1)
    (i : Fin L) {d : TC.Addr L} (hd : d ≠ .slotIn i) :
    let C := uFilt pat a b x i
    let J := sampleJ ℛ d (.slotIn i) C
    let Jp := sampleJPlus ℛ d (.slotIn i) C
    Jp.PosSemidef ∧ (-Jp ≤ J ∧ J ≤ Jp) ∧
      J ^ 2 ≤ ((4 * normU pat a b x i : ℝ) : ℂ) • Jp ∧ ‖Jp‖ ≤ 5 * normU pat a b x i := by
  obtain ⟨des, j, hj⟩ := Design.exists_contains x hx
  have he : (fun i => des.g (j i)) = x := funext hj
  let r := pickRec des b j
  rw [← he]
  simp only [normU, uFilt, filterInv_of_design]
  exact ⟨sampleJPlus_posSemidef ℛ hd (Cu_posDef des pat a i r).posSemidef,
    Ji_pm_le ℛ des pat a i r hd, Ji_sq_le ℛ des pat a i r hd,
    norm_JiPlus_le ℛ des pat a i r hd⟩

/-- Input and pooled output maps, the reference Bell test, and the
two-slot middle test on any fixed record, including reset records. -/
theorem record_operator_bounds (HP : TC.HighParams cs k) (hk : 2 ≤ k)
    (hL : L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8) (pat b : Fin L → Bool)
    (x : Draws k L) (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) :
    let z := weights b (inputs pat HP.a b x)
    (∀ i (M : CMatrix (TC.Dat k)), ‖opU z i M‖ ≤ 8 * ‖M‖) ∧
    (∀ i (M : CMatrix (TC.Dat k)), ‖opD z i M‖ ≤ 25 / 4 * ‖M‖) ∧
    (∀ i, ‖jRef z i‖ ≤ 8) ∧
    (∀ s t, s ≠ t → ‖ePair z s t‖ ≤ 25 / 4) := by
  obtain ⟨des, j, hj⟩ := Design.exists_contains x hx
  have he : (fun i => des.g (j i)) = x := funext hj
  let r := pickRec des b j
  have hbd := a_mul_length_le HP hL
  dsimp only
  rw [← he]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i M
    rw [opU_record, uFilt, filterInv_of_design]
    exact (LAppBellWordsAux.norm_op1_le _ _ _).trans
      (Sampled.norm_Ui_le_eight des pat HP hk hL hlam i r M)
  · intro i M
    rw [opD_record, filterInv_of_design]
    exact (LAppBellWordsAux.norm_op1_le _ _ _).trans
      (norm_Ds_le des pat HP.a HP.a_pos.le cs.lam_pos.le hlam hbd i r M)
  · intro i
    rw [jRef_record, uFilt, filterInv_of_design]
    exact Sampled.norm_Ji_le_eight (wtRefEnvRegs L k) des pat HP hk hL hlam
      i r (d := .ref) (by simp)
  · intro s t hst
    rw [ePair_record, filterInv_of_design]
    exact norm_EstSample_le_quarter (wtEnvRegs L k) des pat HP.a HP.a_pos.le
      cs.lam_pos.le hlam hbd hst r

/-- The same bound holds for the Bell test centered on the final data wire. -/
theorem record_jOut_bound (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (HP : TC.HighParams cs k) (hk : 2 ≤ k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8) (b : Fin P.L → Bool)
    (x : Draws k P.L) (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) (i : Fin P.L) :
    ‖jOut P S (weights b (inputs P.pattern HP.a b x)) i‖ ≤ 8 := by
  obtain ⟨des, j, hj⟩ := Design.exists_contains x hx
  have he : (fun i => des.g (j i)) = x := funext hj
  rw [← he, jOut_record, uFilt, filterInv_of_design]
  exact Sampled.norm_Ji_le_eight (wtOutRegs P S) des P.pattern HP hk hL hlam
    i (pickRec des b j) (d := .out) (by simp)

end

end Indefinite.LApp.Haar
