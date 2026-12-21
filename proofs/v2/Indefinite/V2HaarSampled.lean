import Indefinite.LAppOutputNormsA
import Indefinite.LAppDerivGA

/-!
# Sampled input filters at the second box

This namespace keeps the names of the order-test interface so the order expansions can
be reused. Both boxes use the sampled resolvent from § "Estimating the input frequencies".
The parameter θ in this module is the coefficient of a single shadow estimate, i.e.
HP.a = λ / (b n).  Each occurrence of Ui and Ji reads the same sample r.  The choice
of u-list is made by P.pattern at the tested slot; Cv still pools both output lists.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite.LApp.Sampled
noncomputable section

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]

/-- Sampled input map on the reference and environment. -/
def transURef (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) (t : Fin P.L) (r : SampleSeq P.L des)
    (M : CMatrix (TC.Dat k)) : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  (TC.Regs.refEnv rL hrL).op1 (.slotIn t) (Ui des P.pattern θ t r M)

/-- Sampled centered Bell test with the reference as its center. -/
def transJRef (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) (t : Fin P.L) (r : SampleSeq P.L des) :
    CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  let ℛ := TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL
  Ji ℛ des P.pattern θ t r .ref

/-- Sampled input map lifted to the full protocol output. -/
def transUOut (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) (t : Fin P.L) (r : SampleSeq P.L des)
    (M : CMatrix (TC.Dat k)) : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
  (TC.Regs.cfg oL rL hoL hrL).op1 (.slotIn t) (Ui des P.pattern θ t r M)

/-- Sampled centered Bell test on the full protocol output. -/
def transJOut (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) (D : TC.Addr P.L) (t : Fin P.L) (r : SampleSeq P.L des) :
    CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  Ji ℛ des P.pattern θ t r D

omit [Fintype R] [DecidableEq R] in
private theorem liftRE_smul (P : TC.Protocol D In Out) {LA LB : Type}
    (c : ℂ) (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRE P (c • X) = c • liftRE P X := by
  simp [liftRE, Matrix.kronecker_smul]

omit [Fintype R] in
private theorem liftRE_op1_of_ne_out (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    {a : TC.Addr P.L} (ha : a ≠ .out) (A : CMatrix (TC.Dat k)) :
    liftRE P ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op1 a A) =
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 a A := by
  simpa [liftRE] using (TC.Regs.cfg_op1_of_ne_out oL rL hoL hrL ha A).symm

omit [Fintype R] in
private theorem liftRE_op2_of_ne_out (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    {a b : TC.Addr P.L} (ha : a ≠ .out) (hb : b ≠ .out)
    (B : CMatrix (TC.Dat k × TC.Dat k)) :
    liftRE P ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op2 a b B) =
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op2 a b B := by
  simpa [liftRE] using (TC.Regs.cfg_op2_of_ne_out oL rL hoL hrL ha hb B).symm

omit [Fintype R] in
theorem lift_transURef (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) (t : Fin P.L) (r : SampleSeq P.L des)
    (M : CMatrix (TC.Dat k)) :
    liftRE P (transURef P rL hrL des θ t r M) =
      transUOut P oL rL hoL hrL des θ t r M := by
  exact liftRE_op1_of_ne_out P oL rL hoL hrL (a := .slotIn t) (by simp) _

omit [Fintype R] in
theorem lift_transJRef (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) (t : Fin P.L) (r : SampleSeq P.L des) :
    liftRE P (transJRef P rL hrL des θ t r) =
      transJOut P oL rL hoL hrL des θ .ref t r := by
  simp only [transJRef, transJOut, Ji, sampleJ, liftRE_smul,
    liftRE_op2_of_ne_out P oL rL hoL hrL (a := .ref) (b := .slotIn t) (by simp) (by simp)]

theorem suppLE_transURef (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) (t : Fin P.L) (r : SampleSeq P.L des)
    (M : CMatrix (TC.Dat k)) :
    SuppLERE (t : ℕ) (transURef P rL hrL des θ t r M) := by
  exact LAppDerivGAAux.suppLERE_op1_slotIn_le P rL hrL (j := t) le_rfl _

theorem suppLE_transJRef (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) (t : Fin P.L) (r : SampleSeq P.L des) :
    SuppLERE (t : ℕ) (transJRef P rL hrL des θ t r) := by
  exact LAppDerivGAAux.suppLERE_Ji P rL hrL des P.pattern θ (s := t) (m := t) le_rfl r

theorem commute_transUOut_envRegOp_A (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) {t s : Fin P.L} (ht : P.pattern t = true)
    (hs : P.pattern s = false) (r : SampleSeq P.L des) (M : CMatrix (TC.Dat k))
    (A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute (transUOut P oL rL hoL hrL des θ t r M)
      (envRegOp (X := Out × P.Junk) (R := R) s A) := by
  have hts : t ≠ s := fun he => by subst he; rw [hs] at ht; cases ht
  exact commute_op1_envRegOp_of_ne P oL rL hoL hrL (a := .slotIn t) (j := s)
    ⟨fun e => hts (TC.Addr.slotIn.inj e), by simp⟩ _ A

theorem commute_transJOut_ref_envRegOp_A (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) {t s : Fin P.L} (ht : P.pattern t = true)
    (hs : P.pattern s = false) (r : SampleSeq P.L des)
    (A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute (transJOut P oL rL hoL hrL des θ .ref t r)
      (envRegOp (X := Out × P.Junk) (R := R) s A) := by
  have hts : t ≠ s := fun he => by subst he; rw [hs] at ht; cases ht
  exact commute_Ji_envRegOp_of_ne P oL rL hoL hrL des P.pattern θ hts
    (D_addr := .ref) (by simp) ⟨by simp, by simp⟩ r A

theorem commute_transUOut_FtSample (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a θ : ℝ) {t : Fin P.L} (_ht : P.pattern t = true)
    (r : SampleSeq P.L des) (M : CMatrix (TC.Dat k)) :
    Commute (transUOut P oL rL hoL hrL des θ t r M)
      (FtSample P R oL rL hoL hrL des a t r) := by
  exact commute_op1_slotIn_FtSample P R oL rL hoL hrL des a t r _

theorem commute_transJOut_ref_LtSample (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a θ : ℝ) {t : Fin P.L} (_ht : P.pattern t = true)
    (r : SampleSeq P.L des) (M : CMatrix (TC.Dat k)) :
    Commute (transJOut P oL rL hoL hrL des θ .ref t r)
      (LtSample P R oL rL hoL hrL des a M t r) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  change Commute (Ji ℛ des P.pattern θ t r .ref) _
  rw [Ji_eq_pauli_sum ℛ des P.pattern θ t r (by simp : (TC.Addr.ref : TC.Addr P.L) ≠ .slotIn t)]
  refine Commute.smul_left (Commute.sum_left _ _ _ fun H _ => ?_) _
  have hcomm_addr : ∀ d : TC.Addr P.L, (d = .ref ∨ d = .slotIn t) →
      ∀ A : CMatrix (TC.Dat k), Commute (ℛ.op1 d A) (LtSample P R oL rL hoL hrL des a M t r) := by
    intro d hd A
    unfold LtSample LtCfg
    refine Commute.sum_right _ _ _ fun s hs => ?_
    have hst : s ≠ t := ne_of_lt (Finset.mem_filter.mp hs).2.2.1
    have hne_in : d ≠ .slotIn s := by rcases hd with rfl | rfl <;> simp [hst.symm]
    have hne_out_s : d ≠ .slotOut s := by rcases hd with rfl | rfl <;> simp
    have hne_out_t : d ≠ .slotOut t := by rcases hd with rfl | rfl <;> simp
    refine Commute.smul_right ?_ _
    have hc1 := commute_op1_envRegOp_of_ne P oL rL hoL hrL ⟨hne_in, hne_out_s⟩ A (ordSignOp k)
    have hc2 := commute_op1_envRegOp_of_ne P oL rL hoL hrL ⟨hne_in, hne_out_s⟩ A (ordPairOp (P.pattern s) 1)
    have hc3 := ℛ.op1_commute hne_in A (Ui des P.pattern a s r M)
    have hc4 : Commute (ℛ.op1 d A) (EstSample ℛ des P.pattern a s t r) := by
      rw [EstSample_eq_pauli_sum ℛ des P.pattern a hst r]
      refine Commute.smul_right (Commute.sum_right _ _ _ fun N _ => ?_) _
      exact (ℛ.op1_commute hne_out_s A _).mul_right (ℛ.op1_commute hne_out_t A _)
    exact ((hc1.mul_right hc2).mul_right hc3).mul_right hc4
  exact (hcomm_addr .ref (Or.inl rfl) _).mul_left (hcomm_addr (.slotIn t) (Or.inr rfl) _)

theorem high_a_mul_L_le {k L : ℕ} {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : L ≤ 2 * HP.m) : HP.a * (L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hL' : (L : ℝ) ≤ 2 * (HP.b * 4 ^ k) := by
    calc (L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
      _ = 2 * (HP.b * 4 ^ k) := by rw [HP.hm]
  have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hL' HP.a_pos.le
  refine hmul.trans_eq ?_
  rw [TC.HighParams.a, TC.HighParams.T₀, h4]
  field_simp [HP.b_pos.ne', h2.ne']

/-- The calibrated input map has norm at most eight when k ≥ 2. -/
theorem norm_Ui_le_eight {L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hk : 2 ≤ k) (hL : L ≤ 2 * HP.m)
    (hlam : cs.lam ≤ 1 / 8) (t : Fin L) (r : SampleSeq L des) (M : CMatrix (TC.Dat k)) :
    ‖Ui des pat HP.a t r M‖ ≤ 8 * ‖M‖ := by
  have hC : ‖Cu des pat HP.a t r‖ ^ 2 ≤ 4 := by
    nlinarith [norm_Cu_le des pat HP.a t r, norm_nonneg (Cu des pat HP.a t r)]
  have hc := c_le_two des pat HP.a hk HP.a_pos.le cs.lam_pos.le hlam
    (high_a_mul_L_le HP hL) t r
  have h8 : ci des pat HP.a t r * ‖Cu des pat HP.a t r‖ ^ 2 ≤ 8 := by
    exact (mul_le_mul hc hC (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)
  exact (norm_calibU_le (Cu_posDef des pat HP.a t r).posSemidef M).trans
    (mul_le_mul_of_nonneg_right h8 (norm_nonneg M))

theorem norm_transURef_le (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8)
    (t : Fin P.L) (r : SampleSeq P.L des) (M : CMatrix (TC.Dat k)) :
    ‖transURef P rL hrL des HP.a t r M‖ ≤ 8 * ‖M‖ := by
  unfold transURef
  exact (LAppBellWordsAux.norm_op1_le _ _ _).trans
    (norm_Ui_le_eight des P.pattern HP hk hL hlam t r M)

theorem norm_transUOut_le (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (des : Design (TC.Dat k)) {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) (hk : 2 ≤ k) (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8)
    (t : Fin P.L) (r : SampleSeq P.L des) (M : CMatrix (TC.Dat k)) :
    ‖transUOut P oL rL hoL hrL des HP.a t r M‖ ≤ 8 * ‖M‖ := by
  unfold transUOut
  exact (LAppBellWordsAux.norm_op1_le _ _ _).trans
    (norm_Ui_le_eight des P.pattern HP hk hL hlam t r M)

private theorem proj_unit_interval {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (X : Matrix Ω Ω ℂ) (hX : X.IsHermitian) (hXX : X * X = X) : 0 ≤ X ∧ X ≤ 1 := by
  constructor
  · have h := Matrix.posSemidef_conjTranspose_mul_self X
    rw [hX.eq, hXX] at h
    exact h.nonneg
  · rw [Matrix.le_iff]
    have h := Matrix.posSemidef_conjTranspose_mul_self (1 - X)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hX.eq, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hXX, sub_self, sub_zero] at h
    exact h

/-- Subtracting the scaled presence projector leaves a contraction. -/
theorem norm_centeredBell_le_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L : ℕ}
    (ℛ : TC.Regs Ω L k) {d y : TC.Addr L} (hdy : d ≠ y) :
    ‖ℛ.bellAt d y - (4 ^ k : ℂ)⁻¹ • ℛ.op2 d y 1‖ ≤ 1 := by
  have hb := proj_unit_interval _ (ℛ.bellAt_isHermitian hdy) (ℛ.bellAt_mul_self hdy)
  have hp := proj_unit_interval (ℛ.op2 d y 1) (ℛ.op2_isHermitian hdy Matrix.isHermitian_one)
    (by rw [← ℛ.op2_mul hdy, Matrix.one_mul])
  let α : ℝ := ((4 : ℝ) ^ k)⁻¹
  have h0 : 0 ≤ α := by unfold α; positivity
  have h1 : α ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hco : (4 ^ k : ℂ)⁻¹ = (α : ℂ) := by simp [α]
  rw [hco]
  have hp0 : 0 ≤ (α : ℂ) • ℛ.op2 d y 1 :=
    ((Matrix.nonneg_iff_posSemidef.mp hp.1).smul (Complex.zero_le_real.2 h0)).nonneg
  have hp1 : (α : ℂ) • ℛ.op2 d y 1 ≤ 1 := by
    refine le_trans ?_ hp.2
    rw [Matrix.le_iff, ← one_smul ℂ (ℛ.op2 d y 1)]
    rw [smul_smul, mul_one, ← sub_smul]
    exact (Matrix.nonneg_iff_posSemidef.mp hp.1).smul
      (by simpa using (Complex.zero_le_real.2 (sub_nonneg.2 h1)))
  refine norm_le_of_pm (A := (1 : Matrix Ω Ω ℂ)) ⟨?_, ?_⟩ zero_le_one (by simp)
  · exact (neg_le_neg hp1).trans (by simpa using sub_le_sub_right hb.1 ((α : ℂ) • ℛ.op2 d y 1))
  · exact (sub_le_self _ hp0).trans hb.2

/-- Norm bound for the sampled centered Bell test, valid for any distinct center. -/
theorem norm_Ji_le_eight {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L : ℕ}
    (ℛ : TC.Regs Ω L k) (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hk : 2 ≤ k) (hL : L ≤ 2 * HP.m)
    (hlam : cs.lam ≤ 1 / 8) (t : Fin L) (r : SampleSeq L des) {d : TC.Addr L}
    (hd : d ≠ .slotIn t) : ‖Ji ℛ des pat HP.a t r d‖ ≤ 8 := by
  let C := ℛ.op1 (.slotIn t) (Cu des pat HP.a t r)
  let B := ℛ.bellAt d (.slotIn t) - (4 ^ k : ℂ)⁻¹ • ℛ.op2 d (.slotIn t) 1
  have hC : ‖C‖ ≤ 2 := (LAppBellWordsAux.norm_op1_le _ _ _).trans (norm_Cu_le _ _ _ _ _)
  have hB : ‖B‖ ≤ 1 := norm_centeredBell_le_one ℛ hd
  have hc := c_le_two des pat HP.a hk HP.a_pos.le cs.lam_pos.le hlam
    (high_a_mul_L_le HP hL) t r
  rw [Ji, sampleJ_eq ℛ hd, norm_smul, Complex.norm_of_nonneg (calibScalar_nonneg (Cu_posDef des pat HP.a t r).posSemidef)]
  have hCB : ‖C * B‖ ≤ 2 * 1 := (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul hC hB (norm_nonneg _) (by norm_num))
  have hCBC : ‖C * B * C‖ ≤ 2 * 1 * 2 := (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul hCB hC (norm_nonneg _) (by norm_num))
  exact (mul_le_mul hc hCBC (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem norm_transJRef_le (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8)
    (t : Fin P.L) (r : SampleSeq P.L des) :
    ‖transJRef P rL hrL des HP.a t r‖ ≤ 8 := by
  unfold transJRef
  exact norm_Ji_le_eight _ des P.pattern HP hk hL hlam t r (d := .ref) (by simp)

theorem norm_transJOut_le (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (des : Design (TC.Dat k)) {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) (hk : 2 ≤ k) (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8)
    (t : Fin P.L) (r : SampleSeq P.L des) {d : TC.Addr P.L} (hd : d ≠ .slotIn t) :
    ‖transJOut P oL rL hoL hrL des HP.a d t r‖ ≤ 8 := by
  exact norm_Ji_le_eight _ des P.pattern HP hk hL hlam t r hd

/-- The signed L estimate with the manuscript's sampled test at B. -/
theorem costtwo_L_trans (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (des : Design (TC.Dat k))
    {cs : TC.HighConsts} (HP : TC.HighParams cs k) (_hk : 2 ≤ k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : LC.PIdx k)
    (θ_h : LC.Theta2 k) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1) :
    let rf (r : SampleSeq P.L des) := recFinal P des (LC.boxA2 S p 0 H Y θ_h) VB ψ r
    ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ ω, ‖(transJOut P oL rL hoL hrL des HP.a .ref t r *ᵥ
          (LtSample P R oL rL hoL hrL des HP.a M t r *ᵥ
            (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2 ≤
      (10 : ℝ) ^ 16 / cs.lam ^ 2 * HP.b ^ 2 := by
  exact costtwo_L_countLE P oL rL hoL hrL des HP hc hlam S hp H Y θ_h VB hB ψ hψ hM hM_norm

/-- Prefix-history form of the sampled signed L estimate. -/
theorem costtwo_L_trans_prefix (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k))
    {cs : TC.HighConsts} (HP : TC.HighParams cs k) (_hk : 2 ≤ k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : LC.PIdx k)
    (θ_h : LC.Theta2 k) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1) :
    let ℛ_pre := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL TC.Lens.Lawful.empty hrL
    let ξ (t : Fin P.L) (r : SampleSeq P.L des) :=
      envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
        (LC.slotOp P R (LC.boxA2 S p 0 H Y θ_h) VB t *ᵥ
          recHistory P des (LC.boxA2 S p 0 H Y θ_h) VB ψ r t)
    ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, t ≤ j → r j = none),
        ∑ ω, ‖(Ji ℛ_pre des P.pattern HP.a t r .ref *ᵥ
          (LtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern HP.a M t r *ᵥ
            ξ t r)) ω‖ ^ 2 ≤
      2 * ((10 : ℝ) ^ 16 / cs.lam ^ 2 * HP.b ^ 2) := by
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le
    omega
  exact costtwo_L_prefix P rL hrL des HP hL hlam S hp H Y θ_h VB hB ψ hψ hM hM_norm

end
end Indefinite.LApp.Sampled
