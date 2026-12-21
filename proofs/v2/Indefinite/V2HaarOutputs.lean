import Batteries.Tactic.OpenPrivate
import Indefinite.LAppOutputNorms
import Indefinite.V2HaarSampled

/-!
# Output estimates for the two sampled filters

This is the case of the two output tests in the subsection on signed sums, equations for
`M_first` and `M_second` in `sampling.tex`.  Every B input uses the slot-local
map `Ui` or its calibrated operator `Ji` from the same measurement record.
The auxiliary parameter `θ` denotes the B weight scale and equals `HP.a`
in the estimates.  In particular the Pauli coefficients only require the
sampled bound `c_le_two` and the signed L bound for the sampled filter.

The A-prefix operators `FtRef` and `LtRef` and the orthogonality of distinct
B signs are the existing lemmas for arbitrary finite projective 3-designs.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled

noncomputable section

open private sum_normSq_mulVec_le_local
  liftRE_mul_local
  liftRE_smul_local
  liftRE_conjTranspose_local
  commute_op1_out_liftRE
  norm_pauli_transpose_le_one
  suppLERE_smul_local
  suppLERE_sum_local
  suppLERE_mul_local
  suppLERE_envRegOpRE_local
  suppLERE_op1_le_local
  commute_FtRef_run
  commute_LtRef_run
  norm_outRefOp_le_one
  outRefOp_unitary_comm_liftRE
  norm_outRefOp_unitary_le_one
  norm_op1_out_pauli_le_one
  sqrt_sum_normSq_sum_le
  from Indefinite.LAppOutputNorms

/-! ### `F_t`, `L_t(M)`, `M_first`, `M_second`, and their Pauli coefficients -/

section OutputOps

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]

/-- The `H`-Pauli coefficient of `M_first` on `R × Env` (`sampling.tex` line 401):
`N⁻¹ 𝒲ᴴ (∑_{t : B, r t = none} 2 y_t o_t 𝒰_t(Hᵀ) F_t) 𝒲` (with sampled `𝒰_t` at `B`). -/
def coeffFirst (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a θ : ℝ) (H : LC.PIdx k) :
    CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  (4 ^ k : ℂ)⁻¹ • ∑ r : SampleSeq P.L des,
    (devOutRef R P.L des r)ᴴ *
      (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        (2 : ℂ) • (envRegOpRE (R := R) t (ordSignOp k) *
          envRegOpRE (R := R) t (ordPairOp true 1) *
          transURef P rL hrL des θ t r (LC.pauli H)ᵀ *
          FtRef P rL hrL des a t r)) *
      devOutRef R P.L des r

/-- The `H`-Pauli coefficient of `M_second` on `R × Env` (`sampling.tex` line 402):
`N⁻¹ 𝒲ᴴ (∑_{t : B, r t = none} 2 y_t o_t J_t(R) L_t(Hᵀ)) 𝒲` (with sampled `J_t(R)` at `B`). -/
def coeffSecond (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a θ : ℝ) (H : LC.PIdx k) :
    CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  (4 ^ k : ℂ)⁻¹ • ∑ r : SampleSeq P.L des,
    (devOutRef R P.L des r)ᴴ *
      (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        (2 : ℂ) • (envRegOpRE (R := R) t (ordSignOp k) *
          envRegOpRE (R := R) t (ordPairOp true 1) *
          transJRef P rL hrL des θ t r *
          LtRef P rL hrL des a (LC.pauli H)ᵀ t r)) *
      devOutRef R P.L des r

/-- **The order-`first` output test `M_first`** with sampled weights at `A` and `B`.
For its action on the corrected state see `highWeightData_Mfirst_mulVec_eq`. -/
def MfirstOp (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a θ : ℝ)
    (Pout : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k))) :
    CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  Pout * ∑ r : SampleSeq P.L des,
    (devOut P R (sampleDevice P.L des) r)ᴴ *
      (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none ∧ s < t),
          (4 : ℂ) • (ordSideOp P R k s * ordSideOp P R k t *
            slotSignOp P R s * slotSignOp P R t *
            Ji ℛ des P.pattern a s r .ref *
            transJOut P oL rL hoL hrL des θ .out t r *
            EstSample ℛ des P.pattern a s t r)) *
      devOut P R (sampleDevice P.L des) r

/-- **The order-`second` output test `M_second`** with sampled weights at `A` and `B`.
For its action on the corrected state see `highWeightData_Msecond_mulVec_eq`. -/
def MsecondOp (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a θ : ℝ)
    (Pout : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k))) :
    CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  Pout * ∑ r : SampleSeq P.L des,
    (devOut P R (sampleDevice P.L des) r)ᴴ *
      (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none ∧ s < t),
          (4 : ℂ) • (ordSideOp P R k s * ordSideOp P R k t *
            slotSignOp P R s * slotSignOp P R t *
            Ji ℛ des P.pattern a s r .out *
            transJOut P oL rL hoL hrL des θ .ref t r *
            EstSample ℛ des P.pattern a s t r)) *
      devOut P R (sampleDevice P.L des) r

set_option maxHeartbeats 800000 in
/-- **Exact Pauli decomposition of `M_first`** (`sampling.tex` line 401). -/
theorem MfirstOp_eq_pauli_sum (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a θ : ℝ)
    (Pout : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k))) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    MfirstOp P oL rL hoL hrL des a θ Pout =
      Pout * ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        ℛ.op1 .out (LC.pauli H) * liftRE P (coeffFirst P rL hrL des a θ H) := by
  dsimp only
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  unfold MfirstOp
  dsimp only
  congr 1
  have hdev_comm : ∀ (r : SampleSeq P.L des) (A : CMatrix (TC.Dat k)),
      Commute (ℛ.op1 .out A) (devOut P R (sampleDevice P.L des) r)ᴴ := fun r A => by
    rw [← lift_devOutRef P des r, liftRE_conjTranspose_local]
    exact commute_op1_out_liftRE P oL rL hoL hrL A _
  have hinner : ∀ r : SampleSeq P.L des,
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none ∧ s < t),
          (4 : ℂ) • (ordSideOp P R k s * ordSideOp P R k t *
            slotSignOp P R s * slotSignOp P R t *
            Ji ℛ des P.pattern a s r .ref *
            transJOut P oL rL hoL hrL des θ .out t r *
            EstSample ℛ des P.pattern a s t r) =
      (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        ℛ.op1 .out (LC.pauli H) *
          (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            (2 : ℂ) • (slotSignOp P R t * ordSideOp P R k t *
              transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ *
              FtSample P R oL rL hoL hrL des a t r)) := by
    intro r
    have hswap :
        ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
          ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none ∧ s < t),
            (4 : ℂ) • (ordSideOp P R k s * ordSideOp P R k t *
              slotSignOp P R s * slotSignOp P R t *
              Ji ℛ des P.pattern a s r .ref *
              transJOut P oL rL hoL hrL des θ .out t r *
              EstSample ℛ des P.pattern a s t r) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r s = none),
            (4 : ℂ) • (ordSideOp P R k s * ordSideOp P R k t *
              slotSignOp P R s * slotSignOp P R t *
              Ji ℛ des P.pattern a s r .ref *
              transJOut P oL rL hoL hrL des θ .out t r *
              EstSample ℛ des P.pattern a s t r) := by
      simp_rw [Finset.sum_filter]
      trans ∑ s : Fin P.L, ∑ t : Fin P.L,
          if P.pattern s = false ∧ r s = none ∧ P.pattern t = true ∧ r t = none ∧ s < t then
            (4 : ℂ) • (ordSideOp P R k s * ordSideOp P R k t *
              slotSignOp P R s * slotSignOp P R t *
              Ji ℛ des P.pattern a s r .ref *
              transJOut P oL rL hoL hrL des θ .out t r *
              EstSample ℛ des P.pattern a s t r)
          else 0
      · refine Finset.sum_congr rfl fun s _ => ?_
        by_cases h1 : P.pattern s = false <;> by_cases h2 : r s = none <;> simp [h1, h2]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht1 : P.pattern t = true <;> by_cases ht2 : r t = none <;> simp [ht1, ht2]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases h1 : P.pattern s = false <;> by_cases h2 : r s = none <;>
          by_cases h3 : s < t <;> simp [h1, h2, h3]
    rw [hswap]
    have hterm : ∀ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∀ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r s = none),
          (4 : ℂ) • (ordSideOp P R k s * ordSideOp P R k t *
            slotSignOp P R s * slotSignOp P R t *
            Ji ℛ des P.pattern a s r .ref *
            transJOut P oL rL hoL hrL des θ .out t r *
            EstSample ℛ des P.pattern a s t r) =
          (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
            ℛ.op1 .out (LC.pauli H) *
              ((2 : ℂ) • (slotSignOp P R t * ordSideOp P R k t *
                transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ *
                ((2 : ℂ) • (slotSignOp P R s * ordSideOp P R k s *
                  Ji ℛ des P.pattern a s r .ref *
                  EstSample ℛ des P.pattern a s t r)))) := by
      intro t ht s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht hs
      have hst : s ≠ t := ne_of_lt hs.2.1
      have htrans : transJOut P oL rL hoL hrL des θ .out t r =
          (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
            ℛ.op1 .out (LC.pauli H) * transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ :=
        Ji_eq_pauli_sum ℛ des P.pattern θ t r (D := .out) (by simp)
      rw [htrans]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
      rw [smul_comm, Finset.smul_sum]
      congr 1; refine Finset.sum_congr rfl fun H _ => ?_
      have hc_sign_ord_s : Commute (ordSideOp P R k s) (slotSignOp P R s) := by
        show Commute (envRegOp s (ordPairOp (P.pattern s) 1)) (envRegOp s (ordSignOp k))
        show envRegOp s _ * envRegOp s _ = envRegOp s _ * envRegOp s _
        rw [← envRegOp_mul, ← envRegOp_mul, (commute_ordSignOp_ordPairOp _ _).symm.eq]
      have hc_sign_ord_t : Commute (ordSideOp P R k t) (slotSignOp P R t) := by
        show Commute (envRegOp t (ordPairOp (P.pattern t) 1)) (envRegOp t (ordSignOp k))
        show envRegOp t _ * envRegOp t _ = envRegOp t _ * envRegOp t _
        rw [← envRegOp_mul, ← envRegOp_mul, (commute_ordSignOp_ordPairOp _ _).symm.eq]
      have hc_out_os : Commute (ordSideOp P R k s) (ℛ.op1 .out (LC.pauli H)) :=
        (commute_op1_envRegOp_of_ne P oL rL hoL hrL ⟨by simp, by simp⟩ _ _).symm
      have hc_out_ot : Commute (ordSideOp P R k t) (ℛ.op1 .out (LC.pauli H)) :=
        (commute_op1_envRegOp_of_ne P oL rL hoL hrL ⟨by simp, by simp⟩ _ _).symm
      have hc_out_ss : Commute (slotSignOp P R s) (ℛ.op1 .out (LC.pauli H)) :=
        commute_slotSignOp_op1 P R oL rL hoL hrL s .out _
      have hc_out_st : Commute (slotSignOp P R t) (ℛ.op1 .out (LC.pauli H)) :=
        commute_slotSignOp_op1 P R oL rL hoL hrL t .out _
      have hc_out_Ji : Commute (Ji ℛ des P.pattern a s r .ref) (ℛ.op1 .out (LC.pauli H)) := by
        rw [Ji_eq_pauli_sum ℛ des P.pattern a s r (by simp)]
        exact ((Commute.sum_left _ _ _ fun Q _ =>
          (ℛ.op1_commute (by simp) _ _).mul_left (ℛ.op1_commute (by simp) _ _)).smul_left _)
      have hc_U_os : Commute (ordSideOp P R k s) (transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ) :=
        (commute_transUOut_envRegOp_A P oL rL hoL hrL des θ ht.1 hs.1 r _ _).symm
      have hc_U_ss : Commute (slotSignOp P R s) (transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ) :=
        (commute_transUOut_envRegOp_A P oL rL hoL hrL des θ ht.1 hs.1 r _ _).symm
      have hc_U_Ji : Commute (Ji ℛ des P.pattern a s r .ref)
          (transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ) := by
        rw [Ji_eq_pauli_sum ℛ des P.pattern a s r (by simp)]
        refine (Commute.sum_left _ _ _ fun Q _ => ?_).smul_left _
        exact (ℛ.op1_commute (by simp : (TC.Addr.ref : TC.Addr P.L) ≠ .slotIn t)
          (LC.pauli Q) (Ui des P.pattern θ t r (LC.pauli H)ᵀ)).mul_left
          (ℛ.op1_commute (fun he => hst (TC.Addr.slotIn.inj he)) _ _)
      have hc_os_ot : Commute (ordSideOp P R k s) (ordSideOp P R k t) := envRegOp_commute hst _ _
      have hc_os_st : Commute (ordSideOp P R k s) (slotSignOp P R t) := envRegOp_commute hst _ _
      have hc_ss_ot : Commute (slotSignOp P R s) (ordSideOp P R k t) := envRegOp_commute hst _ _
      have hc_ss_st : Commute (slotSignOp (k := k) P R s) (slotSignOp (k := k) P R t) :=
        envRegOp_commute hst (ordSignOp k) (ordSignOp k)
      simp only [smul_smul, show (2 : ℂ) * 2 = 4 by norm_num]
      congr 1
      have hc_eq : ordSideOp P R k s * ordSideOp P R k t * slotSignOp P R s * slotSignOp P R t =
          slotSignOp P R t * ordSideOp P R k t * slotSignOp P R s * ordSideOp P R k s := by
        calc ordSideOp P R k s * ordSideOp P R k t * slotSignOp P R s * slotSignOp P R t
            = ordSideOp P R k t * ordSideOp P R k s * slotSignOp P R s * slotSignOp P R t := by
              rw [hc_os_ot.eq]
          _ = ordSideOp P R k t * (slotSignOp P R s * ordSideOp P R k s) * slotSignOp P R t := by
              rw [Matrix.mul_assoc (ordSideOp P R k t), hc_sign_ord_s.eq]
          _ = ordSideOp P R k t * (slotSignOp P R s * (slotSignOp P R t * ordSideOp P R k s)) := by
              simp only [Matrix.mul_assoc, hc_os_st.eq]
          _ = ordSideOp P R k t * (slotSignOp P R t * (slotSignOp P R s * ordSideOp P R k s)) := by
              rw [← Matrix.mul_assoc (slotSignOp P R s), hc_ss_st.eq, Matrix.mul_assoc]
          _ = (slotSignOp P R t * ordSideOp P R k t) * (slotSignOp P R s * ordSideOp P R k s) := by
              rw [← Matrix.mul_assoc (ordSideOp P R k t), hc_sign_ord_t.eq]
          _ = slotSignOp P R t * ordSideOp P R k t * slotSignOp P R s * ordSideOp P R k s := by
              simp only [← Matrix.mul_assoc]
      calc ordSideOp P R k s * ordSideOp P R k t * slotSignOp P R s * slotSignOp P R t *
              Ji ℛ des P.pattern a s r .ref *
              (ℛ.op1 .out (LC.pauli H) * transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ) *
              EstSample ℛ des P.pattern a s t r
          = (ordSideOp P R k s * ordSideOp P R k t * slotSignOp P R s * slotSignOp P R t *
              Ji ℛ des P.pattern a s r .ref * ℛ.op1 .out (LC.pauli H)) *
              transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ *
              EstSample ℛ des P.pattern a s t r := by simp only [Matrix.mul_assoc]
        _ = ℛ.op1 .out (LC.pauli H) *
              (ordSideOp P R k s * ordSideOp P R k t * slotSignOp P R s * slotSignOp P R t *
              Ji ℛ des P.pattern a s r .ref *
              transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ) *
              EstSample ℛ des P.pattern a s t r := by
            have hc := ((((hc_out_os.mul_left hc_out_ot).mul_left hc_out_ss).mul_left hc_out_st).mul_left hc_out_Ji).eq
            rw [hc]; simp only [Matrix.mul_assoc]
        _ = ℛ.op1 .out (LC.pauli H) *
              ((slotSignOp P R t * ordSideOp P R k t) *
              (slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref) *
              transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ *
              EstSample ℛ des P.pattern a s t r) := by
            have hgoal : ℛ.op1 .out (LC.pauli H) *
                ((ordSideOp P R k s * ordSideOp P R k t * slotSignOp P R s * slotSignOp P R t) *
                  (Ji ℛ des P.pattern a s r .ref *
                    transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ *
                    EstSample ℛ des P.pattern a s t r)) =
                ℛ.op1 .out (LC.pauli H) *
                ((slotSignOp P R t * ordSideOp P R k t * slotSignOp P R s * ordSideOp P R k s) *
                  (Ji ℛ des P.pattern a s r .ref *
                    transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ *
                    EstSample ℛ des P.pattern a s t r)) := by rw [hc_eq]
            simpa only [Matrix.mul_assoc] using hgoal
        _ = ℛ.op1 .out (LC.pauli H) *
              (slotSignOp P R t * ordSideOp P R k t *
              transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ *
              (slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref *
              EstSample ℛ des P.pattern a s t r)) := by
            have hc3 : (slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref) *
                transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ =
                transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ *
                  (slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref) :=
              ((hc_U_ss.mul_left hc_U_os).mul_left hc_U_Ji).eq
            have hgoal : ℛ.op1 .out (LC.pauli H) *
                ((slotSignOp P R t * ordSideOp P R k t) *
                  ((slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref) *
                    transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ) *
                  EstSample ℛ des P.pattern a s t r) =
                ℛ.op1 .out (LC.pauli H) *
                ((slotSignOp P R t * ordSideOp P R k t) *
                  (transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ *
                    (slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref)) *
                  EstSample ℛ des P.pattern a s t r) := by rw [hc3]
            simpa only [Matrix.mul_assoc] using hgoal
    calc ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r s = none),
            (4 : ℂ) • (ordSideOp P R k s * ordSideOp P R k t *
              slotSignOp P R s * slotSignOp P R t *
              Ji ℛ des P.pattern a s r .ref *
              transJOut P oL rL hoL hrL des θ .out t r *
              EstSample ℛ des P.pattern a s t r)
        = ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r s = none),
              (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
                ℛ.op1 .out (LC.pauli H) *
                  ((2 : ℂ) • (slotSignOp P R t * ordSideOp P R k t *
                    transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ *
                    ((2 : ℂ) • (slotSignOp P R s * ordSideOp P R k s *
                      Ji ℛ des P.pattern a s r .ref *
                      EstSample ℛ des P.pattern a s t r)))) :=
          Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun s hs => hterm t ht s hs
      _ = (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
            ℛ.op1 .out (LC.pauli H) *
              (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
                (2 : ℂ) • (slotSignOp P R t * ordSideOp P R k t *
                  transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ *
                  FtSample P R oL rL hoL hrL des a t r)) := by
          simp_rw [← Finset.smul_sum]
          congr 1
          calc ∑ t ∈ _, ∑ s ∈ _, ∑ H ∈ _, _
              = ∑ t ∈ _, ∑ H ∈ _, ∑ s ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ H ∈ _, ∑ t ∈ _, ∑ s ∈ _, _ := Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun H _ => ?_
                simp_rw [← Finset.mul_sum, ← Finset.smul_sum, ← Finset.mul_sum]
                rfl
  have hLHS1 :
      ∑ r : SampleSeq P.L des,
        (devOut P R (sampleDevice P.L des) r)ᴴ *
          (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
            ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none ∧ s < t),
              (4 : ℂ) • (ordSideOp P R k s * ordSideOp P R k t *
                slotSignOp P R s * slotSignOp P R t *
                Ji ℛ des P.pattern a s r .ref *
                transJOut P oL rL hoL hrL des θ .out t r *
                EstSample ℛ des P.pattern a s t r)) *
          devOut P R (sampleDevice P.L des) r =
      ∑ r : SampleSeq P.L des,
        (devOut P R (sampleDevice P.L des) r)ᴴ *
          ((4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
            ℛ.op1 .out (LC.pauli H) *
              (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
                (2 : ℂ) • (slotSignOp P R t * ordSideOp P R k t *
                  transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ *
                  FtSample P R oL rL hoL hrL des a t r))) *
          devOut P R (sampleDevice P.L des) r :=
    Finset.sum_congr rfl fun r _ => by rw [hinner r]
  have hpush1 : ∀ r : SampleSeq P.L des,
      (devOut P R (sampleDevice P.L des) r)ᴴ *
        ((4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          ℛ.op1 .out (LC.pauli H) *
            (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
              (2 : ℂ) • (slotSignOp P R t * ordSideOp P R k t *
                transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ *
                FtSample P R oL rL hoL hrL des a t r))) *
        devOut P R (sampleDevice P.L des) r =
      (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        (devOut P R (sampleDevice P.L des) r)ᴴ *
          (ℛ.op1 .out (LC.pauli H) *
            (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
              (2 : ℂ) • (slotSignOp P R t * ordSideOp P R k t *
                transUOut P oL rL hoL hrL des θ t r (LC.pauli H)ᵀ *
                FtSample P R oL rL hoL hrL des a t r))) *
          devOut P R (sampleDevice P.L des) r := fun r => by
    rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  rw [hLHS1]
  simp_rw [hpush1]
  rw [← Finset.smul_sum, Finset.sum_comm]
  unfold coeffFirst
  simp_rw [liftRE_smul_local, Matrix.mul_smul, ← Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [lift_sum_RE, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Matrix.mul_assoc, (hdev_comm r (LC.pauli H)).symm.eq,
    liftRE_mul_local, liftRE_mul_local, ← liftRE_conjTranspose_local, lift_devOutRef]
  simp only [liftRE_smul_local, lift_sum_RE,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  congr 4
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  simp only [liftRE_mul_local, lift_envRegOpRE, lift_transURef P oL rL hoL hrL, lift_FtRef P oL rL hoL hrL,
    slotSignOp, slotSignOpCfg, ordSideOp, ht.1]

set_option maxHeartbeats 800000 in
/-- **Exact Pauli decomposition of `M_second`** (`sampling.tex` line 402). -/
theorem MsecondOp_eq_pauli_sum (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a θ : ℝ)
    (Pout : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k))) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    MsecondOp P oL rL hoL hrL des a θ Pout =
      Pout * ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        ℛ.op1 .out (LC.pauli H) * liftRE P (coeffSecond P rL hrL des a θ H) := by
  dsimp only
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  unfold MsecondOp
  dsimp only
  congr 1
  have hdev_comm : ∀ (r : SampleSeq P.L des) (A : CMatrix (TC.Dat k)),
      Commute (ℛ.op1 .out A) (devOut P R (sampleDevice P.L des) r)ᴴ := fun r A => by
    rw [← lift_devOutRef P des r, liftRE_conjTranspose_local]
    exact commute_op1_out_liftRE P oL rL hoL hrL A _
  have hinner : ∀ r : SampleSeq P.L des,
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none ∧ s < t),
          (4 : ℂ) • (ordSideOp P R k s * ordSideOp P R k t *
            slotSignOp P R s * slotSignOp P R t *
            Ji ℛ des P.pattern a s r .out *
            transJOut P oL rL hoL hrL des θ .ref t r *
            EstSample ℛ des P.pattern a s t r) =
      (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        ℛ.op1 .out (LC.pauli H) *
          (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            (2 : ℂ) • (slotSignOp P R t * ordSideOp P R k t *
              transJOut P oL rL hoL hrL des θ .ref t r *
              LtSample P R oL rL hoL hrL des a (LC.pauli H)ᵀ t r)) := by
    intro r
    have hswap :
        ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
          ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none ∧ s < t),
            (4 : ℂ) • (ordSideOp P R k s * ordSideOp P R k t *
              slotSignOp P R s * slotSignOp P R t *
              Ji ℛ des P.pattern a s r .out *
              transJOut P oL rL hoL hrL des θ .ref t r *
              EstSample ℛ des P.pattern a s t r) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r s = none),
            (4 : ℂ) • (ordSideOp P R k s * ordSideOp P R k t *
              slotSignOp P R s * slotSignOp P R t *
              Ji ℛ des P.pattern a s r .out *
              transJOut P oL rL hoL hrL des θ .ref t r *
              EstSample ℛ des P.pattern a s t r) := by
      simp_rw [Finset.sum_filter]
      trans ∑ s : Fin P.L, ∑ t : Fin P.L,
          if P.pattern s = false ∧ r s = none ∧ P.pattern t = true ∧ r t = none ∧ s < t then
            (4 : ℂ) • (ordSideOp P R k s * ordSideOp P R k t *
              slotSignOp P R s * slotSignOp P R t *
              Ji ℛ des P.pattern a s r .out *
              transJOut P oL rL hoL hrL des θ .ref t r *
              EstSample ℛ des P.pattern a s t r)
          else 0
      · refine Finset.sum_congr rfl fun s _ => ?_
        by_cases h1 : P.pattern s = false <;> by_cases h2 : r s = none <;> simp [h1, h2]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht1 : P.pattern t = true <;> by_cases ht2 : r t = none <;> simp [ht1, ht2]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases h1 : P.pattern s = false <;> by_cases h2 : r s = none <;>
          by_cases h3 : s < t <;> simp [h1, h2, h3]
    rw [hswap]
    have hterm : ∀ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∀ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r s = none),
          (4 : ℂ) • (ordSideOp P R k s * ordSideOp P R k t *
            slotSignOp P R s * slotSignOp P R t *
            Ji ℛ des P.pattern a s r .out *
            transJOut P oL rL hoL hrL des θ .ref t r *
            EstSample ℛ des P.pattern a s t r) =
          (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
            ℛ.op1 .out (LC.pauli H) *
              ((2 : ℂ) • (slotSignOp P R t * ordSideOp P R k t *
                transJOut P oL rL hoL hrL des θ .ref t r *
                ((2 : ℂ) • (slotSignOp P R s * ordSideOp P R k s *
                  ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
                  EstSample ℛ des P.pattern a s t r)))) := by
      intro t ht s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht hs
      have hst : s ≠ t := ne_of_lt hs.2.1
      rw [Ji_eq_pauli_sum ℛ des P.pattern a s r (by simp)]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
      rw [smul_comm, Finset.smul_sum]
      congr 1; refine Finset.sum_congr rfl fun H _ => ?_
      have hc_sign_ord_s : Commute (ordSideOp P R k s) (slotSignOp P R s) := by
        show envRegOp s _ * envRegOp s _ = envRegOp s _ * envRegOp s _
        rw [← envRegOp_mul, ← envRegOp_mul, (commute_ordSignOp_ordPairOp _ _).symm.eq]
      have hc_sign_ord_t : Commute (ordSideOp P R k t) (slotSignOp P R t) := by
        show envRegOp t _ * envRegOp t _ = envRegOp t _ * envRegOp t _
        rw [← envRegOp_mul, ← envRegOp_mul, (commute_ordSignOp_ordPairOp _ _).symm.eq]
      have hc_out_os : Commute (ordSideOp P R k s) (ℛ.op1 .out (LC.pauli H)) :=
        (commute_op1_envRegOp_of_ne P oL rL hoL hrL ⟨by simp, by simp⟩ _ _).symm
      have hc_out_ot : Commute (ordSideOp P R k t) (ℛ.op1 .out (LC.pauli H)) :=
        (commute_op1_envRegOp_of_ne P oL rL hoL hrL ⟨by simp, by simp⟩ _ _).symm
      have hc_out_ss : Commute (slotSignOp P R s) (ℛ.op1 .out (LC.pauli H)) :=
        commute_slotSignOp_op1 P R oL rL hoL hrL s .out _
      have hc_out_st : Commute (slotSignOp P R t) (ℛ.op1 .out (LC.pauli H)) :=
        commute_slotSignOp_op1 P R oL rL hoL hrL t .out _
      have hc_J_os : Commute (ordSideOp P R k s) (transJOut P oL rL hoL hrL des θ .ref t r) :=
        (commute_transJOut_ref_envRegOp_A P oL rL hoL hrL des θ ht.1 hs.1 r _).symm
      have hc_J_ss : Commute (slotSignOp P R s) (transJOut P oL rL hoL hrL des θ .ref t r) :=
        (commute_transJOut_ref_envRegOp_A P oL rL hoL hrL des θ ht.1 hs.1 r _).symm
      have hc_J_Ui : Commute (ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ))
          (transJOut P oL rL hoL hrL des θ .ref t r) := by
        dsimp only [transJOut]
        rw [Ji_eq_pauli_sum ℛ des P.pattern θ t r (D := .ref) (by simp)]
        refine (Commute.sum_right _ _ _ fun Q _ => ?_).smul_right _
        exact (ℛ.op1_commute (by simp) _ _).mul_right
          (ℛ.op1_commute (fun he => hst (TC.Addr.slotIn.inj he)) _ _)
      have hc_os_ot : Commute (ordSideOp P R k s) (ordSideOp P R k t) := envRegOp_commute hst _ _
      have hc_os_st : Commute (ordSideOp P R k s) (slotSignOp P R t) := envRegOp_commute hst _ _
      have hc_ss_ot : Commute (slotSignOp P R s) (ordSideOp P R k t) := envRegOp_commute hst _ _
      have hc_ss_st : Commute (slotSignOp (k := k) P R s) (slotSignOp (k := k) P R t) :=
        envRegOp_commute hst (ordSignOp k) (ordSignOp k)
      simp only [smul_smul, show (2 : ℂ) * 2 = 4 by norm_num]
      congr 1
      have hc_eq : ordSideOp P R k s * ordSideOp P R k t * slotSignOp P R s * slotSignOp P R t =
          slotSignOp P R t * ordSideOp P R k t * slotSignOp P R s * ordSideOp P R k s := by
        calc ordSideOp P R k s * ordSideOp P R k t * slotSignOp P R s * slotSignOp P R t
            = ordSideOp P R k t * ordSideOp P R k s * slotSignOp P R s * slotSignOp P R t := by
              rw [hc_os_ot.eq]
          _ = ordSideOp P R k t * (slotSignOp P R s * ordSideOp P R k s) * slotSignOp P R t := by
              rw [Matrix.mul_assoc (ordSideOp P R k t), hc_sign_ord_s.eq]
          _ = ordSideOp P R k t * (slotSignOp P R s * (slotSignOp P R t * ordSideOp P R k s)) := by
              simp only [Matrix.mul_assoc, hc_os_st.eq]
          _ = ordSideOp P R k t * (slotSignOp P R t * (slotSignOp P R s * ordSideOp P R k s)) := by
              rw [← Matrix.mul_assoc (slotSignOp P R s), hc_ss_st.eq, Matrix.mul_assoc]
          _ = (slotSignOp P R t * ordSideOp P R k t) * (slotSignOp P R s * ordSideOp P R k s) := by
              rw [← Matrix.mul_assoc (ordSideOp P R k t), hc_sign_ord_t.eq]
          _ = slotSignOp P R t * ordSideOp P R k t * slotSignOp P R s * ordSideOp P R k s := by
              simp only [← Matrix.mul_assoc]
      calc ordSideOp P R k s * ordSideOp P R k t * slotSignOp P R s * slotSignOp P R t *
              (ℛ.op1 .out (LC.pauli H) * ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ)) *
              transJOut P oL rL hoL hrL des θ .ref t r *
              EstSample ℛ des P.pattern a s t r
          = (ordSideOp P R k s * ordSideOp P R k t * slotSignOp P R s * slotSignOp P R t *
              ℛ.op1 .out (LC.pauli H)) *
              (ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
              transJOut P oL rL hoL hrL des θ .ref t r) *
              EstSample ℛ des P.pattern a s t r := by simp only [Matrix.mul_assoc]
        _ = ℛ.op1 .out (LC.pauli H) *
              ((slotSignOp P R t * ordSideOp P R k t) *
              (slotSignOp P R s * ordSideOp P R k s *
                ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ)) *
              transJOut P oL rL hoL hrL des θ .ref t r *
              EstSample ℛ des P.pattern a s t r) := by
            have hc := (((hc_out_os.mul_left hc_out_ot).mul_left hc_out_ss).mul_left hc_out_st).eq
            rw [hc]
            have hgoal : ℛ.op1 .out (LC.pauli H) *
                ((ordSideOp P R k s * ordSideOp P R k t * slotSignOp P R s * slotSignOp P R t) *
                  (ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
                    transJOut P oL rL hoL hrL des θ .ref t r *
                    EstSample ℛ des P.pattern a s t r)) =
                ℛ.op1 .out (LC.pauli H) *
                ((slotSignOp P R t * ordSideOp P R k t * slotSignOp P R s * ordSideOp P R k s) *
                  (ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
                    transJOut P oL rL hoL hrL des θ .ref t r *
                    EstSample ℛ des P.pattern a s t r)) := by rw [hc_eq]
            simpa only [Matrix.mul_assoc] using hgoal
        _ = ℛ.op1 .out (LC.pauli H) *
              (slotSignOp P R t * ordSideOp P R k t *
              transJOut P oL rL hoL hrL des θ .ref t r *
              (slotSignOp P R s * ordSideOp P R k s *
                ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
                EstSample ℛ des P.pattern a s t r)) := by
            have hc3 : (slotSignOp P R s * ordSideOp P R k s *
                  ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ)) *
                transJOut P oL rL hoL hrL des θ .ref t r =
                transJOut P oL rL hoL hrL des θ .ref t r *
                  (slotSignOp P R s * ordSideOp P R k s *
                    ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ)) :=
              ((hc_J_ss.mul_left hc_J_os).mul_left hc_J_Ui).eq
            have hgoal : ℛ.op1 .out (LC.pauli H) *
                ((slotSignOp P R t * ordSideOp P R k t) *
                  ((slotSignOp P R s * ordSideOp P R k s *
                      ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ)) *
                    transJOut P oL rL hoL hrL des θ .ref t r) *
                  EstSample ℛ des P.pattern a s t r) =
                ℛ.op1 .out (LC.pauli H) *
                ((slotSignOp P R t * ordSideOp P R k t) *
                  (transJOut P oL rL hoL hrL des θ .ref t r *
                    (slotSignOp P R s * ordSideOp P R k s *
                      ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ))) *
                  EstSample ℛ des P.pattern a s t r) := by rw [hc3]
            simpa only [Matrix.mul_assoc] using hgoal
    calc ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r s = none),
            (4 : ℂ) • (ordSideOp P R k s * ordSideOp P R k t *
              slotSignOp P R s * slotSignOp P R t *
              Ji ℛ des P.pattern a s r .out *
              transJOut P oL rL hoL hrL des θ .ref t r *
              EstSample ℛ des P.pattern a s t r)
        = ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r s = none),
              (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
                ℛ.op1 .out (LC.pauli H) *
                  ((2 : ℂ) • (slotSignOp P R t * ordSideOp P R k t *
                    transJOut P oL rL hoL hrL des θ .ref t r *
                    ((2 : ℂ) • (slotSignOp P R s * ordSideOp P R k s *
                      ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
                      EstSample ℛ des P.pattern a s t r)))) :=
          Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun s hs => hterm t ht s hs
      _ = (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
            ℛ.op1 .out (LC.pauli H) *
              (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
                (2 : ℂ) • (slotSignOp P R t * ordSideOp P R k t *
                  transJOut P oL rL hoL hrL des θ .ref t r *
                  LtSample P R oL rL hoL hrL des a (LC.pauli H)ᵀ t r)) := by
          simp_rw [← Finset.smul_sum]
          congr 1
          calc ∑ t ∈ _, ∑ s ∈ _, ∑ H ∈ _, _
              = ∑ t ∈ _, ∑ H ∈ _, ∑ s ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ H ∈ _, ∑ t ∈ _, ∑ s ∈ _, _ := Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun H _ => ?_
                simp_rw [← Finset.mul_sum, ← Finset.smul_sum, ← Finset.mul_sum]
                rfl
  have hLHS2 :
      ∑ r : SampleSeq P.L des,
        (devOut P R (sampleDevice P.L des) r)ᴴ *
          (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
            ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none ∧ s < t),
              (4 : ℂ) • (ordSideOp P R k s * ordSideOp P R k t *
                slotSignOp P R s * slotSignOp P R t *
                Ji ℛ des P.pattern a s r .out *
                transJOut P oL rL hoL hrL des θ .ref t r *
                EstSample ℛ des P.pattern a s t r)) *
          devOut P R (sampleDevice P.L des) r =
      ∑ r : SampleSeq P.L des,
        (devOut P R (sampleDevice P.L des) r)ᴴ *
          ((4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
            ℛ.op1 .out (LC.pauli H) *
              (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
                (2 : ℂ) • (slotSignOp P R t * ordSideOp P R k t *
                  transJOut P oL rL hoL hrL des θ .ref t r *
                  LtSample P R oL rL hoL hrL des a (LC.pauli H)ᵀ t r))) *
          devOut P R (sampleDevice P.L des) r :=
    Finset.sum_congr rfl fun r _ => by rw [hinner r]
  have hpush2 : ∀ r : SampleSeq P.L des,
      (devOut P R (sampleDevice P.L des) r)ᴴ *
        ((4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          ℛ.op1 .out (LC.pauli H) *
            (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
              (2 : ℂ) • (slotSignOp P R t * ordSideOp P R k t *
                transJOut P oL rL hoL hrL des θ .ref t r *
                LtSample P R oL rL hoL hrL des a (LC.pauli H)ᵀ t r))) *
        devOut P R (sampleDevice P.L des) r =
      (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        (devOut P R (sampleDevice P.L des) r)ᴴ *
          (ℛ.op1 .out (LC.pauli H) *
            (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
              (2 : ℂ) • (slotSignOp P R t * ordSideOp P R k t *
                transJOut P oL rL hoL hrL des θ .ref t r *
                LtSample P R oL rL hoL hrL des a (LC.pauli H)ᵀ t r))) *
          devOut P R (sampleDevice P.L des) r := fun r => by
    rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  rw [hLHS2]
  simp_rw [hpush2]
  rw [← Finset.smul_sum, Finset.sum_comm]
  unfold coeffSecond
  simp_rw [liftRE_smul_local, Matrix.mul_smul, ← Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [lift_sum_RE, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Matrix.mul_assoc, (hdev_comm r (LC.pauli H)).symm.eq,
    liftRE_mul_local, liftRE_mul_local, ← liftRE_conjTranspose_local, lift_devOutRef]
  simp only [liftRE_smul_local, lift_sum_RE,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  congr 4
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  simp only [liftRE_mul_local, lift_envRegOpRE, lift_transJRef P oL rL hoL hrL, lift_LtRef P oL rL hoL hrL,
    slotSignOp, slotSignOpCfg, ordSideOp, ht.1]

end OutputOps

/-! ### RMS Pauli-coefficient bounds (`O(b / N)`) and output norms (`[H23]`) -/

section OutputNorms

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]

private theorem liftRunRE_trans_commute {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) (t : Fin P.L) (r : SampleSeq P.L des)
    (E : CMatrix (LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)))
    (hE_op1 : ∀ b : TC.Addr P.L, ∀ A,
      Commute E ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL TC.Lens.Lawful.empty hrL).op1 b A)) :
    (∀ M, Commute E (liftRunRE P (transURef P rL hrL des θ t r M))) ∧
      Commute E (liftRunRE P (transJRef P rL hrL des θ t r)) := by
  let ℛ₀ := TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL
  let ℛ_p := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
    (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL TC.Lens.Lawful.empty hrL
  have hrun_op1 : ∀ {b : TC.Addr P.L}, b ≠ .out → ∀ A : CMatrix (TC.Dat k),
      liftRunRE P (ℛ₀.op1 b A) = ℛ_p.op1 b A := fun hb A => by
    simpa [liftRunRE] using (TC.Regs.cfg_op1_of_ne_out TC.Lens.empty rL TC.Lens.Lawful.empty hrL hb A).symm
  have hrun_sum : ∀ {ι : Type} (s : Finset ι) (X : ι → CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      liftRunRE P (∑ i ∈ s, X i) = ∑ i ∈ s, liftRunRE P (X i) := fun s X => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [liftRunRE]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp [liftRunRE, Matrix.kronecker_add]
  have hrun_mul : ∀ X Y : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
      liftRunRE P (X * Y) = liftRunRE P X * liftRunRE P Y := fun X Y => by
    rw [liftRunRE, liftRunRE, liftRunRE, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hrun_smul : ∀ (c : ℂ) (X : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      liftRunRE P (c • X) = c • liftRunRE P X := fun c X => by simp [liftRunRE, Matrix.kronecker_smul]
  refine ⟨fun M => ?_, ?_⟩
  · unfold transURef
    rw [hrun_op1 (b := .slotIn t) (by simp)]
    exact hE_op1 (.slotIn t) _
  · dsimp only [transJRef]
    rw [Ji_eq_pauli_sum ℛ₀ des P.pattern θ t r (D := .ref) (by simp), hrun_smul, hrun_sum]
    refine (Commute.sum_right _ _ _ fun Q _ => ?_).smul_right _
    rw [hrun_mul, hrun_op1 (by simp), hrun_op1 (by simp)]
    exact (hE_op1 .ref _).mul_right (hE_op1 (.slotIn t) _)

set_option maxHeartbeats 800000 in
/-- **Squared-norm bound on each Pauli coefficient of `M_first`**:
`‖coeffFirst H *ᵥ v‖² ≤ (256 · 10¹⁶ / λ) b² / N²`. -/
theorem coeffFirst_sq_le (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hk : 2 ≤ k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H₀ Y₀ : LC.PIdx k)
    (θ_h : LC.Theta2 k) (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (H : LC.PIdx k) :
    ∑ ω, ‖(liftRE P (coeffFirst P rL hrL des HP.a HP.a H) *ᵥ
        LC.final P (LC.boxA2 S p 0 H₀ Y₀ θ_h) (LC.boxB2 S θ_h) ψ) ω‖ ^ 2 ≤
      (256 * (10 : ℝ) ^ 16 / cs.lam) * HP.b ^ 2 / ((4 : ℝ) ^ k) ^ 2 := by
  let oE := TC.Lens.empty (α := Out × P.Junk) (V := TC.Dat k)
  let hoE := TC.Lens.Lawful.empty (α := Out × P.Junk) (V := TC.Dat k)
  let ℛ₀ := TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL
  let VA := LC.boxA2 S p 0 H₀ Y₀ θ_h
  let θ := HP.a
  have hA := LC.boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) H₀ Y₀ θ_h
  have hB := LC.boxB2_iso S θ_h
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le
    omega
  let A₀ (t : Fin P.L) (r : SampleSeq P.L des) :
      CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    transURef P rL hrL des θ t r (LC.pauli H)ᵀ * FtRef P rL hrL des HP.a t r
  let rf (r : SampleSeq P.L des) := recFinal P des VA (LC.boxB2 S θ_h) ψ r
  have hpush : liftRE P (coeffFirst P rL hrL des HP.a θ H) *ᵥ
        LC.final P VA (LC.boxB2 S θ_h) ψ =
      (4 ^ k : ℂ)⁻¹ • ∑ r : SampleSeq P.L des,
        (devOut P R (sampleDevice P.L des) r)ᴴ *ᵥ
          (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            (2 : ℂ) • ((slotSignOp P R t * ordSideOp P R k t * liftRE P (A₀ t r)) *ᵥ rf r)) := by
    unfold coeffFirst
    rw [liftRE_smul_local, Matrix.smul_mulVec, lift_sum_RE, Matrix.sum_mulVec]
    congr 1; refine Finset.sum_congr rfl fun r _ => ?_
    rw [liftRE_mul_local, liftRE_mul_local, ← liftRE_conjTranspose_local, lift_devOutRef,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 1
    rw [← devFinal_eq P (sampleDevice P.L des) VA (LC.boxB2 S θ_h) ψ r,
      lift_sum_RE, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [liftRE_smul_local, liftRE_mul_local, lift_envRegOpRE, A₀,
      slotSignOp, slotSignOpCfg, ordSideOp, ht.1, Matrix.smul_mulVec, Matrix.mul_assoc]
    rfl
  rw [hpush]
  have hsmul_sq : ∑ ω, ‖((4 ^ k : ℂ)⁻¹ •
      ∑ r : SampleSeq P.L des,
        (devOut P R (sampleDevice P.L des) r)ᴴ *ᵥ
          (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            (2 : ℂ) • ((slotSignOp P R t * ordSideOp P R k t * liftRE P (A₀ t r)) *ᵥ rf r))) ω‖ ^ 2 =
      (((4 : ℝ) ^ k) ^ 2)⁻¹ * ∑ ω, ‖(∑ r : SampleSeq P.L des,
        (devOut P R (sampleDevice P.L des) r)ᴴ *ᵥ
          (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            (2 : ℂ) • ((slotSignOp P R t * ordSideOp P R k t * liftRE P (A₀ t r)) *ᵥ rf r))) ω‖ ^ 2 := by
    simp_rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat,
      mul_pow, inv_pow, ← Finset.mul_sum]
  have hmain : ∑ ω, ‖(∑ r : SampleSeq P.L des,
        (devOut P R (sampleDevice P.L des) r)ᴴ *ᵥ
          (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            (2 : ℂ) • ((slotSignOp P R t * ordSideOp P R k t * liftRE P (A₀ t r)) *ᵥ rf r))) ω‖ ^ 2 ≤
      (256 * (10 : ℝ) ^ 16 / cs.lam) * HP.b ^ 2 := by
    refine (devOut_conjTranspose_sum_mulVec_normSq_le P des _).trans ?_
    have hdep_A : ∀ t, P.pattern t = true → Records.DependsBefore t (A₀ t) := fun t _ r r' h => by
      have hU : transURef P rL hrL des θ t r (LC.pauli H)ᵀ =
          transURef P rL hrL des θ t r' (LC.pauli H)ᵀ := by
        simp only [transURef, Ui_dependsBefore des P.pattern θ t (LC.pauli H)ᵀ r r' h]
      have hF : FtRef P rL hrL des HP.a t r = FtRef P rL hrL des HP.a t r' := by
        unfold FtRef
        refine Finset.sum_congr (by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact and_congr_right fun _ => and_congr_right fun hlt => by rw [h s hlt]) fun s hs => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hJi : Ji ℛ₀ des P.pattern HP.a s r .ref = Ji ℛ₀ des P.pattern HP.a s r' .ref :=
          Ji_dependsBefore ℛ₀ des P.pattern HP.a s .ref r r' (fun j hj => h j (hj.trans hs.2.1))
        have hEst : EstSample ℛ₀ des P.pattern HP.a s t r = EstSample ℛ₀ des P.pattern HP.a s t r' :=
          EstSample_dependsBefore ℛ₀ des P.pattern HP.a s t r r' (fun j hj => h j (hj.trans hs.2.1))
        rw [hJi, hEst]
      simp only [A₀, hU, hF]
    have hsupp_A : ∀ t r, P.pattern t = true → SuppLERE (t : ℕ) (A₀ t r) := fun t r _ => by
      refine suppLERE_mul_local (suppLE_transURef P rL hrL des θ t r _) ?_
      refine suppLERE_sum_local _ fun s hs => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine suppLERE_smul_local _ (suppLERE_mul_local (suppLERE_mul_local (suppLERE_mul_local
        (suppLERE_envRegOpRE_local (Nat.lt_succ_of_lt hs.2.1) _)
        (suppLERE_envRegOpRE_local (Nat.lt_succ_of_lt hs.2.1) _)) ?_) ?_)
      · rw [Ji_eq_pauli_sum ℛ₀ des P.pattern HP.a s r (by simp)]
        exact suppLERE_smul_local _ (suppLERE_sum_local _ fun Q _ =>
          suppLERE_mul_local (suppLERE_op1_le_local P rL hrL (Or.inl rfl) _)
            (suppLERE_op1_le_local P rL hrL (Or.inr ⟨s, Nat.lt_succ_of_lt hs.2.1, Or.inl rfl⟩) _))
      · rw [EstSample_eq_pauli_sum ℛ₀ des P.pattern HP.a (ne_of_lt hs.2.1) r]
        exact suppLERE_smul_local _ (suppLERE_sum_local _ fun Q _ =>
          suppLERE_mul_local
            (suppLERE_op1_le_local P rL hrL (Or.inr ⟨s, Nat.lt_succ_of_lt hs.2.1, Or.inr rfl⟩) _)
            (suppLERE_op1_le_local P rL hrL (Or.inr ⟨t, Nat.lt_succ_self _, Or.inr rfl⟩) _))
    have hrun_mul : ∀ X Y : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
        liftRunRE P (X * Y) = liftRunRE P X * liftRunRE P Y := fun X Y => by
      rw [liftRunRE, liftRunRE, liftRunRE, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hflip_A : ∀ t r, P.pattern t = true →
        Commute (flipOrdBOpCfg (k := k) (X := Fin D × P.Mem) (R := R) t) (liftRunRE P (A₀ t r)) :=
      fun t r _ => by
        have hU := (liftRunRE_trans_commute P rL hrL des θ t r _
          (fun b A => commute_flipOrdBOpCfg_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t b A)).1 (LC.pauli H)ᵀ
        have hF := commute_FtRef_run P rL hrL des HP.a t r _
          (fun s hs M => envRegOp_commute (ne_of_gt hs) _ M)
          (fun b A => commute_flipOrdBOpCfg_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t b A)
        dsimp only [A₀]; rw [hrun_mul]
        exact hU.mul_right hF
    have hsign_A : ∀ t r, P.pattern t = true →
        Commute (slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := R) t) (liftRunRE P (A₀ t r)) :=
      fun t r _ => by
        have hU := (liftRunRE_trans_commute P rL hrL des θ t r _
          (fun b A => commute_slotSignOpCfg_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t b A)).1 (LC.pauli H)ᵀ
        have hF := commute_FtRef_run P rL hrL des HP.a t r _
          (fun s hs M => envRegOp_commute (ne_of_gt hs) _ M)
          (fun b A => commute_slotSignOpCfg_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t b A)
        dsimp only [A₀]; rw [hrun_mul]
        exact hU.mul_right hF
    have hord_A : ∀ t r, P.pattern t = true →
        Commute (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp true 1)) (liftRunRE P (A₀ t r)) :=
      fun t r _ => by
        have hU := (liftRunRE_trans_commute P rL hrL des θ t r _
          (fun b A => commute_ordPairOp_true_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t b A)).1 (LC.pauli H)ᵀ
        have hF := commute_FtRef_run P rL hrL des HP.a t r _
          (fun s hs M => envRegOp_commute (ne_of_gt hs) _ M)
          (fun b A => commute_ordPairOp_true_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t b A)
        dsimp only [A₀]; rw [hrun_mul]
        exact hU.mul_right hF
    rw [sum_normSq_B_orth_eq P S des VA hA θ_h ψ A₀ hdep_A hsupp_A hflip_A hsign_A hord_A]
    have hterm_le : ∀ r t, P.pattern t = true →
        ∑ ω, ‖(liftRE P (A₀ t r) *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 ≤
          64 * ∑ ω, ‖(FtSample P R oE rL hoE hrL des HP.a t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 := by
      intro r t _
      rw [show liftRE P (A₀ t r) =
          transUOut P oE rL hoE hrL des θ t r (LC.pauli H)ᵀ * FtSample P R oE rL hoE hrL des HP.a t r by
        dsimp only [A₀]; rw [liftRE_mul_local, lift_transURef P oE rL hoE hrL, lift_FtRef P oE rL hoE hrL],
        ← Matrix.mulVec_mulVec]
      have hUnorm : ‖transUOut P oE rL hoE hrL des θ t r (LC.pauli H)ᵀ‖ ≤ 8 := by
        refine (norm_transUOut_le P oE rL hoE hrL des HP hk hL
          (by linarith) t r (LC.pauli H)ᵀ).trans ?_
        exact (mul_le_mul_of_nonneg_left (norm_pauli_transpose_le_one H)
          (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (mul_one _)
      have hsq := sum_normSq_mulVec_le_local (transUOut P oE rL hoE hrL des θ t r (LC.pauli H)ᵀ)
        (FtSample P R oE rL hoE hrL des HP.a t r *ᵥ (ordSideOp P R k t *ᵥ rf r))
      calc ∑ ω, ‖(transUOut P oE rL hoE hrL des θ t r (LC.pauli H)ᵀ *ᵥ
              (FtSample P R oE rL hoE hrL des HP.a t r *ᵥ (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2
          ≤ ‖transUOut P oE rL hoE hrL des θ t r (LC.pauli H)ᵀ‖ ^ 2 *
              ∑ ω, ‖(FtSample P R oE rL hoE hrL des HP.a t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 := hsq
        _ ≤ 8 ^ 2 * ∑ ω, ‖(FtSample P R oE rL hoE hrL des HP.a t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hUnorm 2)
              (Finset.sum_nonneg fun _ _ => by positivity)
        _ = 64 * _ := by norm_num
    have hsum_le :
        ∑ r : SampleSeq P.L des, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(liftRE P (A₀ t r) *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 ≤
        ∑ r : SampleSeq P.L des, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          64 * ∑ ω, ‖(FtSample P R oE rL hoE hrL des HP.a t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 :=
      Finset.sum_le_sum fun r _ =>
        Finset.sum_le_sum fun t ht => hterm_le r t (Finset.mem_filter.1 ht).2.1
    simp_rw [← Finset.mul_sum] at hsum_le
    have hF := costtwo_F P oE rL hoE hrL des HP hL hlam S hp H₀ Y₀ θ_h (LC.boxB2 S θ_h) hB ψ hψ
    calc 4 * ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ ω, ‖(liftRE P (A₀ t r) *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2
        ≤ 4 * (64 * ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ ω, ‖(FtSample P R oE rL hoE hrL des HP.a t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ ≤ 4 * (64 * ((10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2)) := by gcongr
      _ = 256 * (10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2 := by ring
  rw [hsmul_sq]
  exact (mul_le_mul_of_nonneg_left hmain (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 800000 in
/-- **Squared-norm bound on each Pauli coefficient of `M_second`**:
`‖coeffSecond H *ᵥ v‖² ≤ (4 · 10¹⁶ / λ²) b² / N²`. -/
theorem coeffSecond_sq_le (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hk : 2 ≤ k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H₀ Y₀ : LC.PIdx k)
    (θ_h : LC.Theta2 k) (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (H : LC.PIdx k) :
    ∑ ω, ‖(liftRE P (coeffSecond P rL hrL des HP.a HP.a H) *ᵥ
        LC.final P (LC.boxA2 S p 0 H₀ Y₀ θ_h) (LC.boxB2 S θ_h) ψ) ω‖ ^ 2 ≤
      (4 * (10 : ℝ) ^ 16 / cs.lam ^ 2) * HP.b ^ 2 / ((4 : ℝ) ^ k) ^ 2 := by
  let oE := TC.Lens.empty (α := Out × P.Junk) (V := TC.Dat k)
  let hoE := TC.Lens.Lawful.empty (α := Out × P.Junk) (V := TC.Dat k)
  let ℛ₀ := TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL
  let VA := LC.boxA2 S p 0 H₀ Y₀ θ_h
  let θ := HP.a
  have hA := LC.boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) H₀ Y₀ θ_h
  have hB := LC.boxB2_iso S θ_h
  let A₀ (t : Fin P.L) (r : SampleSeq P.L des) :
      CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    transJRef P rL hrL des θ t r * LtRef P rL hrL des HP.a (LC.pauli H)ᵀ t r
  let rf (r : SampleSeq P.L des) := recFinal P des VA (LC.boxB2 S θ_h) ψ r
  have hpush : liftRE P (coeffSecond P rL hrL des HP.a θ H) *ᵥ
        LC.final P VA (LC.boxB2 S θ_h) ψ =
      (4 ^ k : ℂ)⁻¹ • ∑ r : SampleSeq P.L des,
        (devOut P R (sampleDevice P.L des) r)ᴴ *ᵥ
          (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            (2 : ℂ) • ((slotSignOp P R t * ordSideOp P R k t * liftRE P (A₀ t r)) *ᵥ rf r)) := by
    unfold coeffSecond
    rw [liftRE_smul_local, Matrix.smul_mulVec, lift_sum_RE, Matrix.sum_mulVec]
    congr 1; refine Finset.sum_congr rfl fun r _ => ?_
    rw [liftRE_mul_local, liftRE_mul_local, ← liftRE_conjTranspose_local, lift_devOutRef,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 1
    rw [← devFinal_eq P (sampleDevice P.L des) VA (LC.boxB2 S θ_h) ψ r,
      lift_sum_RE, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [liftRE_smul_local, liftRE_mul_local, lift_envRegOpRE, A₀,
      slotSignOp, slotSignOpCfg, ordSideOp, ht.1, Matrix.smul_mulVec, Matrix.mul_assoc]
    rfl
  rw [hpush]
  have hsmul_sq : ∑ ω, ‖((4 ^ k : ℂ)⁻¹ •
      ∑ r : SampleSeq P.L des,
        (devOut P R (sampleDevice P.L des) r)ᴴ *ᵥ
          (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            (2 : ℂ) • ((slotSignOp P R t * ordSideOp P R k t * liftRE P (A₀ t r)) *ᵥ rf r))) ω‖ ^ 2 =
      (((4 : ℝ) ^ k) ^ 2)⁻¹ * ∑ ω, ‖(∑ r : SampleSeq P.L des,
        (devOut P R (sampleDevice P.L des) r)ᴴ *ᵥ
          (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            (2 : ℂ) • ((slotSignOp P R t * ordSideOp P R k t * liftRE P (A₀ t r)) *ᵥ rf r))) ω‖ ^ 2 := by
    simp_rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat,
      mul_pow, inv_pow, ← Finset.mul_sum]
  have hmain : ∑ ω, ‖(∑ r : SampleSeq P.L des,
        (devOut P R (sampleDevice P.L des) r)ᴴ *ᵥ
          (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            (2 : ℂ) • ((slotSignOp P R t * ordSideOp P R k t * liftRE P (A₀ t r)) *ᵥ rf r))) ω‖ ^ 2 ≤
      (4 * (10 : ℝ) ^ 16 / cs.lam ^ 2) * HP.b ^ 2 := by
    refine (devOut_conjTranspose_sum_mulVec_normSq_le P des _).trans ?_
    have hdep_A : ∀ t, P.pattern t = true → Records.DependsBefore t (A₀ t) := fun t _ r r' h => by
      have hJ : transJRef P rL hrL des θ t r = transJRef P rL hrL des θ t r' := by
        exact Ji_dependsBefore ℛ₀ des P.pattern θ t .ref r r' h
      have hL : LtRef P rL hrL des HP.a (LC.pauli H)ᵀ t r =
          LtRef P rL hrL des HP.a (LC.pauli H)ᵀ t r' := by
        unfold LtRef
        refine Finset.sum_congr (by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact and_congr_right fun _ => and_congr_right fun hlt => by rw [h s hlt]) fun s hs => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hUi : Ui des P.pattern HP.a s r (LC.pauli H)ᵀ =
            Ui des P.pattern HP.a s r' (LC.pauli H)ᵀ :=
          Ui_dependsBefore des P.pattern HP.a s (LC.pauli H)ᵀ r r' (fun j hj => h j (hj.trans hs.2.1))
        have hEst : EstSample ℛ₀ des P.pattern HP.a s t r = EstSample ℛ₀ des P.pattern HP.a s t r' :=
          EstSample_dependsBefore ℛ₀ des P.pattern HP.a s t r r' (fun j hj => h j (hj.trans hs.2.1))
        rw [hUi, hEst]
      simp only [A₀, hJ, hL]
    have hsupp_A : ∀ t r, P.pattern t = true → SuppLERE (t : ℕ) (A₀ t r) := fun t r _ => by
      refine suppLERE_mul_local (suppLE_transJRef P rL hrL des θ t r) ?_
      refine suppLERE_sum_local _ fun s hs => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine suppLERE_smul_local _ (suppLERE_mul_local (suppLERE_mul_local (suppLERE_mul_local
        (suppLERE_envRegOpRE_local (Nat.lt_succ_of_lt hs.2.1) _)
        (suppLERE_envRegOpRE_local (Nat.lt_succ_of_lt hs.2.1) _))
        (suppLERE_op1_le_local P rL hrL (Or.inr ⟨s, Nat.lt_succ_of_lt hs.2.1, Or.inl rfl⟩) _)) ?_)
      rw [EstSample_eq_pauli_sum ℛ₀ des P.pattern HP.a (ne_of_lt hs.2.1) r]
      exact suppLERE_smul_local _ (suppLERE_sum_local _ fun Q _ =>
        suppLERE_mul_local
          (suppLERE_op1_le_local P rL hrL (Or.inr ⟨s, Nat.lt_succ_of_lt hs.2.1, Or.inr rfl⟩) _)
          (suppLERE_op1_le_local P rL hrL (Or.inr ⟨t, Nat.lt_succ_self _, Or.inr rfl⟩) _))
    have hrun_mul : ∀ X Y : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
        liftRunRE P (X * Y) = liftRunRE P X * liftRunRE P Y := fun X Y => by
      rw [liftRunRE, liftRunRE, liftRunRE, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hflip_A : ∀ t r, P.pattern t = true →
        Commute (flipOrdBOpCfg (k := k) (X := Fin D × P.Mem) (R := R) t) (liftRunRE P (A₀ t r)) :=
      fun t r _ => by
        have hJ := (liftRunRE_trans_commute P rL hrL des θ t r _
          (fun b A => commute_flipOrdBOpCfg_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t b A)).2
        have hL := commute_LtRef_run P rL hrL des HP.a (LC.pauli H)ᵀ t r _
          (fun s hs M => envRegOp_commute (ne_of_gt hs) _ M)
          (fun b A => commute_flipOrdBOpCfg_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t b A)
        dsimp only [A₀]; rw [hrun_mul]
        exact hJ.mul_right hL
    have hsign_A : ∀ t r, P.pattern t = true →
        Commute (slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := R) t) (liftRunRE P (A₀ t r)) :=
      fun t r _ => by
        have hJ := (liftRunRE_trans_commute P rL hrL des θ t r _
          (fun b A => commute_slotSignOpCfg_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t b A)).2
        have hL := commute_LtRef_run P rL hrL des HP.a (LC.pauli H)ᵀ t r _
          (fun s hs M => envRegOp_commute (ne_of_gt hs) _ M)
          (fun b A => commute_slotSignOpCfg_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t b A)
        dsimp only [A₀]; rw [hrun_mul]
        exact hJ.mul_right hL
    have hord_A : ∀ t r, P.pattern t = true →
        Commute (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp true 1)) (liftRunRE P (A₀ t r)) :=
      fun t r _ => by
        have hJ := (liftRunRE_trans_commute P rL hrL des θ t r _
          (fun b A => commute_ordPairOp_true_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t b A)).2
        have hL := commute_LtRef_run P rL hrL des HP.a (LC.pauli H)ᵀ t r _
          (fun s hs M => envRegOp_commute (ne_of_gt hs) _ M)
          (fun b A => commute_ordPairOp_true_op1 TC.Lens.empty rL TC.Lens.Lawful.empty hrL t b A)
        dsimp only [A₀]; rw [hrun_mul]
        exact hJ.mul_right hL
    rw [sum_normSq_B_orth_eq P S des VA hA θ_h ψ A₀ hdep_A hsupp_A hflip_A hsign_A hord_A]
    have hL_bd := costtwo_L_trans P oE rL hoE hrL des HP hk hc hlam S hp H₀ Y₀ θ_h (LC.boxB2 S θ_h)
      hB ψ hψ (LC.pauli_transpose_isHermitian H) (norm_pauli_transpose_le_one H)
    have heq_sum : ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(liftRE P (A₀ t r) *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 =
        ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(transJOut P oE rL hoE hrL des θ .ref t r *ᵥ
            (LtSample P R oE rL hoE hrL des HP.a (LC.pauli H)ᵀ t r *ᵥ
              (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2 := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
      dsimp only [A₀]
      rw [liftRE_mul_local, lift_transJRef P oE rL hoE hrL, lift_LtRef P oE rL hoE hrL,
        ← Matrix.mulVec_mulVec]
    rw [heq_sum]
    calc 4 * _ ≤ 4 * ((10 : ℝ) ^ 16 / cs.lam ^ 2 * HP.b ^ 2) :=
          mul_le_mul_of_nonneg_left hL_bd (by norm_num)
      _ = 4 * (10 : ℝ) ^ 16 / cs.lam ^ 2 * HP.b ^ 2 := by ring
  rw [hsmul_sq]
  exact (mul_le_mul_of_nonneg_left hmain (by positivity)).trans_eq (by ring)

/-- **Pointwise bound for order `first`** (for any output-reference contraction `Π₀` and
any output-side unitary correction `U`, covering `LC.wtCtrlPathProj S 0` and `LC.wtCorr S false`):
`‖M_first (Uᴴ ⊗ 1_R) v‖ ≤ (16 · 10⁸ / √λ) b`. -/
theorem output_first_pt_le_of_unitary (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hk : 2 ≤ k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H₀ Y₀ : LC.PIdx k)
    (θ_h : LC.Theta2 k) (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (P0 : CMatrix (Out × R)) (hP0 : ‖P0‖ ≤ 1)
    (U : CMatrix Out) (hU : Uᴴ * U = 1) :
    Real.sqrt (∑ ω,
        ‖(MfirstOp P oL rL hoL hrL des HP.a HP.a
            (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0) *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix R)))ᴴ *ᵥ
            LC.final P (LC.boxA2 S p 0 H₀ Y₀ θ_h) (LC.boxB2 S θ_h) ψ)) ω‖ ^ 2) ≤
      (16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  let Pout := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0
  let Uout := (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix R)))ᴴ
  let v := LC.final P (LC.boxA2 S p 0 H₀ Y₀ θ_h) (LC.boxB2 S θ_h) ψ
  rw [MfirstOp_eq_pauli_sum P oL rL hoL hrL des HP.a HP.a Pout,
    Matrix.mul_sum, Matrix.sum_mulVec]
  refine (sqrt_sum_normSq_sum_le (Finset.univ.erase (0 : LC.PIdx k)) _).trans ?_
  have hterm : ∀ H ∈ Finset.univ.erase (0 : LC.PIdx k),
      Real.sqrt (∑ ω, ‖((Pout * (ℛ.op1 .out (LC.pauli H) *
          liftRE P (coeffFirst P rL hrL des HP.a HP.a H))) *ᵥ (Uout *ᵥ v)) ω‖ ^ 2) ≤
      (16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b / (4 : ℝ) ^ k := fun H _ => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      (outRefOp_unitary_comm_liftRE P U (coeffFirst P rL hrL des HP.a HP.a H)).eq,
      ← Matrix.mul_assoc (ℛ.op1 .out (LC.pauli H)), ← Matrix.mul_assoc Pout, ← Matrix.mulVec_mulVec]
    have hnorm1 : ‖Pout * (ℛ.op1 .out (LC.pauli H) * Uout)‖ ≤ 1 := by
      calc ‖Pout * (ℛ.op1 .out (LC.pauli H) * Uout)‖
          ≤ ‖Pout‖ * ‖ℛ.op1 .out (LC.pauli H) * Uout‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖Pout‖ * (‖ℛ.op1 .out (LC.pauli H)‖ * ‖Uout‖) :=
            mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ 1 * (1 * 1) := by
            have h1 := norm_outRefOp_le_one (k := k) P hP0
            have h2 := norm_op1_out_pauli_le_one P oL rL hoL hrL H
            have h3 := norm_outRefOp_unitary_le_one (k := k) (R := R) P hU
            gcongr
        _ = 1 := by norm_num
    have hsq : ∑ ω, ‖((Pout * (ℛ.op1 .out (LC.pauli H) * Uout)) *ᵥ
          (liftRE P (coeffFirst P rL hrL des HP.a HP.a H) *ᵥ v)) ω‖ ^ 2 ≤
        ∑ ω, ‖(liftRE P (coeffFirst P rL hrL des HP.a HP.a H) *ᵥ v) ω‖ ^ 2 :=
      (sum_normSq_mulVec_le_local (Pout * (ℛ.op1 .out (LC.pauli H) * Uout))
        (liftRE P (coeffFirst P rL hrL des HP.a HP.a H) *ᵥ v)).trans
        (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => by positivity)
          (pow_le_one₀ (norm_nonneg _) hnorm1))
    have hc_sq := coeffFirst_sq_le P rL hrL des HP hk hc hlam S hp H₀ Y₀ θ_h ψ hψ H
    refine (Real.sqrt_le_sqrt (hsq.trans hc_sq)).trans_eq ?_
    have hlam0 : 0 < cs.lam := cs.lam_pos
    have hb0 : 0 ≤ HP.b := HP.b_pos.le
    rw [show (256 * (10 : ℝ) ^ 16 / cs.lam) * HP.b ^ 2 / ((4 : ℝ) ^ k) ^ 2 =
        ((16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b / (4 : ℝ) ^ k) ^ 2 by
      rw [div_pow, mul_pow, div_pow, Real.sq_sqrt hlam0.le]; ring]
    exact Real.sqrt_sq (by positivity)
  calc ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k), _
      ≤ ∑ _H ∈ Finset.univ.erase (0 : LC.PIdx k),
          (16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b / (4 : ℝ) ^ k :=
        Finset.sum_le_sum hterm
    _ = ((Finset.univ.erase (0 : LC.PIdx k)).card : ℝ) *
          ((16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b / (4 : ℝ) ^ k) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 : ℝ) ^ k * ((16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b / (4 : ℝ) ^ k) := by
        refine mul_le_mul_of_nonneg_right ?_ (by have := cs.lam_pos; have := HP.b_pos; positivity)
        have hcard : (Finset.univ.erase (0 : LC.PIdx k)).card ≤ Fintype.card (LC.PIdx k) :=
          Finset.card_le_univ _
        have hf : Fintype.card (LC.PIdx k) = 4 ^ k := by
          simp [LC.PIdx, Fintype.card_fin]; rw [← mul_pow]; norm_num
        exact_mod_cast (hf ▸ hcard)
    _ = (16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b := by
        have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [h4]

/-- **Pointwise bound for order `second`** (for any output-reference contraction `P0` and
any output-side unitary correction `U`, covering `LC.wtCtrlPathProj S 1` and `LC.wtCorr S true`):
`‖M_second (Uᴴ ⊗ 1_R) v‖ ≤ (2 · 10⁸ / λ) b`. -/
theorem output_second_pt_le_of_unitary (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hk : 2 ≤ k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H₀ Y₀ : LC.PIdx k)
    (θ_h : LC.Theta2 k) (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (P0 : CMatrix (Out × R)) (hP0 : ‖P0‖ ≤ 1)
    (U : CMatrix Out) (hU : Uᴴ * U = 1) :
    Real.sqrt (∑ ω,
        ‖(MsecondOp P oL rL hoL hrL des HP.a HP.a
            (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0) *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix R)))ᴴ *ᵥ
            LC.final P (LC.boxA2 S p 0 H₀ Y₀ θ_h) (LC.boxB2 S θ_h) ψ)) ω‖ ^ 2) ≤
      (2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  let Pout := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0
  let Uout := (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix R)))ᴴ
  let v := LC.final P (LC.boxA2 S p 0 H₀ Y₀ θ_h) (LC.boxB2 S θ_h) ψ
  rw [MsecondOp_eq_pauli_sum P oL rL hoL hrL des HP.a HP.a Pout,
    Matrix.mul_sum, Matrix.sum_mulVec]
  refine (sqrt_sum_normSq_sum_le (Finset.univ.erase (0 : LC.PIdx k)) _).trans ?_
  have hterm : ∀ H ∈ Finset.univ.erase (0 : LC.PIdx k),
      Real.sqrt (∑ ω, ‖((Pout * (ℛ.op1 .out (LC.pauli H) *
          liftRE P (coeffSecond P rL hrL des HP.a HP.a H))) *ᵥ (Uout *ᵥ v)) ω‖ ^ 2) ≤
      (2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b / (4 : ℝ) ^ k := fun H _ => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      (outRefOp_unitary_comm_liftRE P U (coeffSecond P rL hrL des HP.a HP.a H)).eq,
      ← Matrix.mul_assoc (ℛ.op1 .out (LC.pauli H)), ← Matrix.mul_assoc Pout, ← Matrix.mulVec_mulVec]
    have hnorm1 : ‖Pout * (ℛ.op1 .out (LC.pauli H) * Uout)‖ ≤ 1 := by
      calc ‖Pout * (ℛ.op1 .out (LC.pauli H) * Uout)‖
          ≤ ‖Pout‖ * ‖ℛ.op1 .out (LC.pauli H) * Uout‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖Pout‖ * (‖ℛ.op1 .out (LC.pauli H)‖ * ‖Uout‖) :=
            mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ 1 * (1 * 1) := by
            have h1 := norm_outRefOp_le_one (k := k) P hP0
            have h2 := norm_op1_out_pauli_le_one P oL rL hoL hrL H
            have h3 := norm_outRefOp_unitary_le_one (k := k) (R := R) P hU
            gcongr
        _ = 1 := by norm_num
    have hsq : ∑ ω, ‖((Pout * (ℛ.op1 .out (LC.pauli H) * Uout)) *ᵥ
          (liftRE P (coeffSecond P rL hrL des HP.a HP.a H) *ᵥ v)) ω‖ ^ 2 ≤
        ∑ ω, ‖(liftRE P (coeffSecond P rL hrL des HP.a HP.a H) *ᵥ v) ω‖ ^ 2 :=
      (sum_normSq_mulVec_le_local (Pout * (ℛ.op1 .out (LC.pauli H) * Uout))
        (liftRE P (coeffSecond P rL hrL des HP.a HP.a H) *ᵥ v)).trans
        (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => by positivity)
          (pow_le_one₀ (norm_nonneg _) hnorm1))
    have hc_sq := coeffSecond_sq_le P rL hrL des HP hk hc hlam S hp H₀ Y₀ θ_h ψ hψ H
    refine (Real.sqrt_le_sqrt (hsq.trans hc_sq)).trans_eq ?_
    have hlam0 : 0 < cs.lam := cs.lam_pos
    have hb0 : 0 ≤ HP.b := HP.b_pos.le
    rw [show (4 * (10 : ℝ) ^ 16 / cs.lam ^ 2) * HP.b ^ 2 / ((4 : ℝ) ^ k) ^ 2 =
        ((2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b / (4 : ℝ) ^ k) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  calc ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k), _
      ≤ ∑ _H ∈ Finset.univ.erase (0 : LC.PIdx k),
          (2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b / (4 : ℝ) ^ k :=
        Finset.sum_le_sum hterm
    _ = ((Finset.univ.erase (0 : LC.PIdx k)).card : ℝ) *
          ((2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b / (4 : ℝ) ^ k) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 : ℝ) ^ k * ((2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b / (4 : ℝ) ^ k) := by
        refine mul_le_mul_of_nonneg_right ?_ (by have := cs.lam_pos; have := HP.b_pos; positivity)
        have hcard : (Finset.univ.erase (0 : LC.PIdx k)).card ≤ Fintype.card (LC.PIdx k) :=
          Finset.card_le_univ _
        have hf : Fintype.card (LC.PIdx k) = 4 ^ k := by
          simp [LC.PIdx, Fintype.card_fin]; rw [← mul_pow]; norm_num
        exact_mod_cast (hf ▸ hcard)
    _ = (2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b := by
        have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [h4]

/-- **`L²` bound for order `first`** (consumer bridge for `LAppLemma10` with
`W.Mfirst *ᵥ W.wFirst θ_h`; RHS matches `LC.L2 (LC.haar2 k)` definitionally). -/
theorem output_first_le_L2_of_unitary (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hk : 2 ≤ k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H₀ Y₀ : LC.PIdx k)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (P0 : CMatrix (Out × R)) (hP0 : ‖P0‖ ≤ 1)
    (U : LC.Theta2 k → CMatrix Out) (hU : ∀ θ_h, (U θ_h)ᴴ * U θ_h = 1) :
    Real.sqrt (∫ θ_h, ∑ ω,
        ‖(MfirstOp P oL rL hoL hrL des HP.a HP.a
            (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0) *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U θ_h ⊗ₖ (1 : CMatrix R)))ᴴ *ᵥ
            LC.final P (LC.boxA2 S p 0 H₀ Y₀ θ_h) (LC.boxB2 S θ_h) ψ)) ω‖ ^ 2 ∂(LC.haar2 k)) ≤
      (16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b := by
  let B : ℝ := (16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b
  have hB0 : 0 ≤ B := by have := cs.lam_pos; have := HP.b_pos; positivity
  let f : LC.Theta2 k → ℝ := fun θ_h => ∑ ω,
    ‖(MfirstOp P oL rL hoL hrL des HP.a HP.a
        (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0) *ᵥ
      ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U θ_h ⊗ₖ (1 : CMatrix R)))ᴴ *ᵥ
        LC.final P (LC.boxA2 S p 0 H₀ Y₀ θ_h) (LC.boxB2 S θ_h) ψ)) ω‖ ^ 2
  by_cases hi : Integrable f (LC.haar2 k)
  · have hpt : ∀ θ_h, f θ_h ≤ B ^ 2 := fun θ_h => by
      have h := output_first_pt_le_of_unitary P oL rL hoL hrL des HP hk hc hlam S hp H₀ Y₀
        θ_h ψ hψ P0 hP0 (U θ_h) (hU θ_h)
      calc f θ_h = (Real.sqrt (f θ_h)) ^ 2 :=
            (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)).symm
        _ ≤ B ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    have hint : ∫ θ_h, f θ_h ∂(LC.haar2 k) ≤ B ^ 2 := by
      calc ∫ θ_h, f θ_h ∂(LC.haar2 k)
          ≤ ∫ _θ_h, B ^ 2 ∂(LC.haar2 k) := integral_mono hi (integrable_const _) hpt
        _ = B ^ 2 := by simp
    exact (Real.sqrt_le_sqrt hint).trans_eq (Real.sqrt_sq hB0)
  · rw [MeasureTheory.integral_undef hi, Real.sqrt_zero]; exact hB0

/-- **`L²` bound for order `second`** (consumer bridge for `LAppLemma10` with
`W.Msecond *ᵥ W.wSecond θ_h`; RHS matches `LC.L2 (LC.haar2 k)` definitionally). -/
theorem output_second_le_L2_of_unitary (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hk : 2 ≤ k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H₀ Y₀ : LC.PIdx k)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (P0 : CMatrix (Out × R)) (hP0 : ‖P0‖ ≤ 1)
    (U : LC.Theta2 k → CMatrix Out) (hU : ∀ θ_h, (U θ_h)ᴴ * U θ_h = 1) :
    Real.sqrt (∫ θ_h, ∑ ω,
        ‖(MsecondOp P oL rL hoL hrL des HP.a HP.a
            (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0) *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U θ_h ⊗ₖ (1 : CMatrix R)))ᴴ *ᵥ
            LC.final P (LC.boxA2 S p 0 H₀ Y₀ θ_h) (LC.boxB2 S θ_h) ψ)) ω‖ ^ 2 ∂(LC.haar2 k)) ≤
      (2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b := by
  let B : ℝ := (2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b
  have hB0 : 0 ≤ B := by have := cs.lam_pos; have := HP.b_pos; positivity
  let f : LC.Theta2 k → ℝ := fun θ_h => ∑ ω,
    ‖(MsecondOp P oL rL hoL hrL des HP.a HP.a
        (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0) *ᵥ
      ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U θ_h ⊗ₖ (1 : CMatrix R)))ᴴ *ᵥ
        LC.final P (LC.boxA2 S p 0 H₀ Y₀ θ_h) (LC.boxB2 S θ_h) ψ)) ω‖ ^ 2
  by_cases hi : Integrable f (LC.haar2 k)
  · have hpt : ∀ θ_h, f θ_h ≤ B ^ 2 := fun θ_h => by
      have h := output_second_pt_le_of_unitary P oL rL hoL hrL des HP hk hc hlam S hp H₀ Y₀
        θ_h ψ hψ P0 hP0 (U θ_h) (hU θ_h)
      calc f θ_h = (Real.sqrt (f θ_h)) ^ 2 :=
            (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)).symm
        _ ≤ B ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    have hint : ∫ θ_h, f θ_h ∂(LC.haar2 k) ≤ B ^ 2 := by
      calc ∫ θ_h, f θ_h ∂(LC.haar2 k)
          ≤ ∫ _θ_h, B ^ 2 ∂(LC.haar2 k) := integral_mono hi (integrable_const _) hpt
        _ = B ^ 2 := by simp
    exact (Real.sqrt_le_sqrt hint).trans_eq (Real.sqrt_sq hB0)
  · rw [MeasureTheory.integral_undef hi, Real.sqrt_zero]; exact hB0

/-- **`output_norm`** gives the unified `L²` output norm bound for both orders
`π ∈ {false, true}` (`first`, `second`): `‖M_π w_π‖₂ ≤ (2 · 10⁹ / λ) b`. -/
theorem output_norm (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hk : 2 ≤ k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H₀ Y₀ : LC.PIdx k)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (P0 : CMatrix (Out × R)) (hP0 : ‖P0‖ ≤ 1)
    (U : LC.Theta2 k → CMatrix Out) (hU : ∀ θ_h, (U θ_h)ᴴ * U θ_h = 1)
    (π : Bool) :
    let M := if π then
      MsecondOp P oL rL hoL hrL des HP.a HP.a
        (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0)
    else
      MfirstOp P oL rL hoL hrL des HP.a HP.a
        (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0)
    Real.sqrt (∫ θ_h, ∑ ω,
        ‖(M *ᵥ ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U θ_h ⊗ₖ (1 : CMatrix R)))ᴴ *ᵥ
          LC.final P (LC.boxA2 S p 0 H₀ Y₀ θ_h) (LC.boxB2 S θ_h) ψ)) ω‖ ^ 2 ∂(LC.haar2 k)) ≤
      (2 * (10 : ℝ) ^ 9 / cs.lam) * HP.b := by
  cases π
  · refine (output_first_le_L2_of_unitary P oL rL hoL hrL des HP hk hc hlam S hp H₀ Y₀
      ψ hψ P0 hP0 U hU).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ HP.b_pos.le
    have hlam0 : 0 < cs.lam := cs.lam_pos
    have hs0 : 0 < Real.sqrt cs.lam := Real.sqrt_pos.2 hlam0
    rw [div_le_div_iff₀ hs0 hlam0]
    have hsq : (Real.sqrt cs.lam) ^ 2 ≤ 1 ^ 2 := by
      rw [Real.sq_sqrt hlam0.le]
      linarith
    have h1 : Real.sqrt cs.lam ≤ 1 := by nlinarith
    calc 16 * (10 : ℝ) ^ 8 * cs.lam
        = 16 * (10 : ℝ) ^ 8 * (Real.sqrt cs.lam * Real.sqrt cs.lam) := by
          rw [Real.mul_self_sqrt hlam0.le]
      _ ≤ 16 * (10 : ℝ) ^ 8 * (1 * Real.sqrt cs.lam) := by
          gcongr
      _ ≤ 2 * (10 : ℝ) ^ 9 * Real.sqrt cs.lam := by linarith
  · refine (output_second_le_L2_of_unitary P oL rL hoL hrL des HP hk hc hlam S hp H₀ Y₀
      ψ hψ P0 hP0 U hU).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ HP.b_pos.le
    exact div_le_div_of_nonneg_right (by norm_num) cs.lam_pos.le

end OutputNorms

end

end Indefinite.LApp.Sampled
