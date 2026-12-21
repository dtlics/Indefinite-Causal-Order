import Indefinite.LAppOutputNormsA

/-!
# Output norms `‖M_π w_π‖₂ ≤ C b` (`LAppOutputNorms`, `[H23]`)

Second part of the Tier C module `LAppOutputNorms` (claim `[H23]`).  Imports and re-exports
`Indefinite.LAppOutputNormsA` (containing `envRegOpRE`, `devOutRef`, `devPrefixRef`,
`devOut_conjTranspose_sum_mulVec_normSq_le`, `flipOrdB`, `flipOrdBOpCfg`, `B_sign_cancel_slot`,
`sum_normSq_B_orth_eq`, `unsampB`, `priorRegsB`, `transURef`, `transJRef`, `transUOut`,
`transJOut`, `costtwo_L_trans`, and `costtwo_L_trans_prefix`).  Consumers (`LAppDerivUV`,
`LAppLemma10`) import only this file.

**Paper.**
* Appendix E (`sections/sampling.tex`), subsection `app:signed` ("Two signed sums of Bell
  tests", lines 416–425):
  "We can now read off the two output bounds.  The Pauli coefficients of `M_first, M_second`
  before the return projection have increments, respectively,
  `(2 y_t / N) 𝒰_t(Hᵀ) F_t`, `(2 y_t / N) J_t(R) L_t(Hᵀ)`.
  The last sign centers both.  The bounded `𝒰_t(Hᵀ)` commutes with `F_t` for each sample.
  Thus `eq:costtwo` bounds each coefficient on any prefix by `O(b/N)` in root mean square, and
  either output test by `O(b)` in vector norm."
* Appendix B (`sections/force.tex`, `sec:follow`, eq. `(transfer-orders)` and Lemma
  `lem:adaptive`), and Appendix F (`sections/unequal.tex`, lines 113–134, regime-2 transferred
  weights at box `B`).

**Plan.**  Tier C outline Part 4 resolution R28, Part 5.8 (row `LAppOutputNorms`:
imports `LAppSignedF`; consumers `LAppDerivUV`, `LAppLemma10`); lower-bound appendix outline claim
`[H23]` and §5.4 entry `LAppOutputNorms` (`output_norm`).

## Names (plan → Lean)

| plan / paper | here / `LAppOutputNormsA` |
|---|---|
| `F_t`, `L_t(M)` on `R × Env` | `FtRef`, `LtRef` |
| Pauli coefficients of `M_first`, `M_second` | `coeffFirst`, `coeffSecond` |
| `M_first`, `M_second` (regime-2 transferred weights at `B`) | `MfirstOp`, `MsecondOp` |
| Pauli expansions | `MfirstOp_eq_pauli_sum`, `MsecondOp_eq_pauli_sum` |
| `O(b / N)` RMS coefficient bounds | `coeffFirst_sq_le`, `coeffSecond_sq_le` |
| `B`-slot sign orthogonality (`[H23]`, `[H27]`) | `B_sign_cancel_slot`, `sum_normSq_B_orth_eq` (`LAppOutputNormsA`) |
| transferred `costtwo_L` | `costtwo_L_trans`, `costtwo_L_trans_prefix` (`LAppOutputNormsA`) |
| `output_norm` (`[H23]`) | `output_first_pt_le_of_unitary`, `output_second_pt_le_of_unitary`, `output_first_le_L2_of_unitary`, `output_second_le_L2_of_unitary`, `output_norm` |

## Conventions & Consumer Interface

* **Exact match with `LCWeights.WeightData`:** for the regime-2 sampled-at-`A`,
  transferred-at-`B` `WeightData` constructed in `LAppLemma10`, `MfirstOp` matches `W.Mfirst`
  when `Π_out = LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCtrlPathProj S 0)` and `MsecondOp`
  matches `W.Msecond` when `Π_out = LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCtrlPathProj S 1)`.
  (At unsampled ordinary slots, `ordSideOp` agrees with `wtOrdProjEnv` on `recFinal` by
  `LAppCounts.ordSideOp_mulVec_recFinal_eq`.)
* **No `LC.L2` import:** `LC.L2` lives in `LCResponse` (not imported by `LAppSignedF`), so the
  `L²` bounds write `Real.sqrt (∫ θ_h, ∑ ω, ‖...‖ ^ 2 ∂(LC.haar2 k))`, which is definitionally
  equal (`rfl`) to `LC.L2 (LC.haar2 k) ...`.
* **Sharp constants and unified constant:**
  * `first`: coefficient squared norm `≤ (256 * 10¹⁶ / λ) b² / N²`, output norm
    `≤ (16 * 10⁸ / √λ) b`;
  * `second`: coefficient squared norm `≤ (4 * 10¹⁶ / λ²) b² / N²`, output norm
    `≤ (2 * 10⁸ / λ) b`;
  * unified `output_norm`: `≤ (2 * 10⁹ / λ) b` for both `π = false` (`first`) and `π = true`
    (`second`).
* **Consumers:**
  * `LAppDerivUV` (`[H27]`): `B_sign_cancel_slot`, `sum_normSq_B_orth_eq`, `costtwo_L_trans`,
    `costtwo_L_trans_prefix`, `FtRef`, `LtRef`, `coeffFirst`, `coeffSecond`,
    `MfirstOp_eq_pauli_sum`, `MsecondOp_eq_pauli_sum`, plus `LAppSignedF` re-exports
    (`costtwo_F_gen`, `costtwo_F_gen_prefix`).
  * `LAppLemma10` (`[H30]`): `MfirstOp`, `MsecondOp`, `output_first_le_L2_of_unitary`,
    `output_second_le_L2_of_unitary`, `output_norm`.
* **Edge cases:** `k ≥ 2` and `cs.lam ≤ 1 / 160` match `LAppOutputNormsA.costtwo_L_trans` and
  `LAppSignedF.costtwo_F`.  All statements hold for `P.L = 0`, `P.countA = 0`, `P.countB = 0`,
  arbitrary `p ∈ [0, 1]`, and partial lenses `oL, rL`.

## Proof routes

* `lift_FtRef`, `lift_LtRef`: unfold and apply `lift_sum_RE`, `LC.lift_mul`, `lift_envRegOpRE`,
  and `TC.Regs.cfg_op1_of_ne_out` / `cfg_op2_of_ne_out`.
* `MfirstOp_eq_pauli_sum`, `MsecondOp_eq_pauli_sum`: swap the `(s, t)` sums, apply
  `LAppCalibration.transJ_eq_pauli_sum` (resp. `LAppCalibration.Ji_eq_pauli_sum`), commute
  `ℛ.op1 .out (LC.pauli H)` past `devOut r` and all `R × Env` operators, commute `transUOut`
  past `Ji`/`EstSample` (resp. `transJOut` past `Ui`/`EstSample`), and rewrite the `R × Env`
  factors via `lift_FtRef`, `lift_LtRef`, `lift_transURef`, `lift_transJRef`, `lift_devOutRef`,
  and `lift_sum_RE`.
* `coeffFirst_sq_le`: apply `devOut_conjTranspose_sum_mulVec_normSq_le`,
  `sum_normSq_B_orth_eq` (with `A₀ t r = transURef ... t r (LC.pauli H)ᵀ * FtRef ... t r`, using
  `commute_transUOut_FtSample`, `suppLE_transURef`, `FtCfg_dependsBefore`, and
  `commute_flipOrdBOpCfg_op1`), `LAppCalibration.norm_transU_le` (`≤ 2 * (1 + θ)² ≤ 8` with
  `‖(LC.pauli H)ᵀ‖ ≤ 1`), and `LAppSignedF.costtwo_F`.
* `coeffSecond_sq_le`: apply `devOut_conjTranspose_sum_mulVec_normSq_le`,
  `sum_normSq_B_orth_eq` (with `A₀ t r = transJRef ... t r * LtRef ... (LC.pauli H)ᵀ t r`), and
  `costtwo_L_trans` (`LC.pauli_transpose_isHermitian`, `‖(LC.pauli H)ᵀ‖ ≤ 1`).
* `output_first_pt_le_of_unitary`, `output_second_pt_le_of_unitary`: apply
  `MfirstOp_eq_pauli_sum` / `MsecondOp_eq_pauli_sum`, commute `outRefOp (U ⊗ₖ 1)ᴴ` past
  `LC.lift P (coeff* H)`, apply the triangle inequality over `H ∈ Finset.univ.erase 0`
  (`card ≤ 4^k`), use `‖Π_out‖ ≤ 1`, `‖ℛ.op1 .out (LC.pauli H)‖ ≤ 1`,
  `‖outRefOp (U ⊗ₖ 1)ᴴ‖ ≤ 1`, and substitute `coeffFirst_sq_le` / `coeffSecond_sq_le`.
* `output_first_le_L2_of_unitary`, `output_second_le_L2_of_unitary`: integrate the pointwise
  squared bound over the probability measure `LC.haar2 k` (using `integral_undef` if not
  integrable, since the RHS is nonnegative).
* `output_norm`: case split on `π : Bool`; use `1 / √λ ≤ 1 / λ` (`0 < λ ≤ 1`) and
  `16 * 10⁸ ≤ 2 * 10⁹`, `2 * 10⁸ ≤ 2 * 10⁹`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LApp

noncomputable section

/-! ### `F_t`, `L_t(M)`, `M_first`, `M_second`, and their Pauli coefficients -/

section OutputOps

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]

/-- `F_t` on `R × TC.Env P.L (Lab2 k ⊕ Lab2 k)` (lifts under `LC.lift P` to `FtSample`). -/
def FtRef (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (t : Fin P.L) (r : SampleSeq P.L des) :
    CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  let ℛ := TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL
  ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r s = none),
    (2 : ℂ) • (envRegOpRE (R := R) s (ordSignOp k) *
      envRegOpRE (R := R) s (ordPairOp (P.pattern s) 1) *
      Ji ℛ des P.pattern a s r .ref *
      EstSample ℛ des P.pattern a s t r)

/-- `L_t(M)` on `R × TC.Env P.L (Lab2 k ⊕ LC.Lab2 k)` (lifts under `LC.lift P` to `LtSample`). -/
def LtRef (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (M : CMatrix (TC.Dat k))
    (t : Fin P.L) (r : SampleSeq P.L des) :
    CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  let ℛ := TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL
  ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r s = none),
    (2 : ℂ) • (envRegOpRE (R := R) s (ordSignOp k) *
      envRegOpRE (R := R) s (ordPairOp (P.pattern s) 1) *
      ℛ.op1 (.slotIn s) (Ui des P.pattern a s r M) *
      EstSample ℛ des P.pattern a s t r)

private theorem sum_normSq_mulVec_le_local {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (K : Matrix m n ℂ) (v : n → ℂ) :
    ∑ i : m, ‖(K *ᵥ v) i‖ ^ 2 ≤ ‖K‖ ^ 2 * ∑ j : n, ‖v j‖ ^ 2 := by
  have h := TC.norm_mulVec_le K v
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  simpa only [mul_pow, EuclideanSpace.norm_sq_eq] using hsq

private theorem liftRE_one_local {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [DecidableEq LA] [DecidableEq LB] :
    liftRE P (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB))) = 1 := by
  simp [liftRE]

private theorem liftRE_mul_local {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [Fintype LB] (X Y : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRE P (X * Y) = liftRE P X * liftRE P Y := by
  rw [liftRE, liftRE, liftRE, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

private theorem liftRE_smul_local {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} (c : ℂ) (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRE P (c • X) = c • liftRE P X := by
  simp [liftRE, Matrix.kronecker_smul]

private theorem liftRE_conjTranspose_local {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    (liftRE P X)ᴴ = liftRE P Xᴴ := by
  simp [liftRE, Matrix.conjTranspose_kronecker]

private theorem liftRE_op1_ne_out_local {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) {a : TC.Addr P.L} (ha : a ≠ .out) (A : CMatrix (TC.Dat k)) :
    liftRE P ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op1 a A) =
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 a A := by
  simpa [liftRE] using (TC.Regs.cfg_op1_of_ne_out oL rL hoL hrL ha A).symm

private theorem liftRE_op2_ne_out_local {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) {a b : TC.Addr P.L} (ha : a ≠ .out) (hb : b ≠ .out)
    (B : CMatrix (TC.Dat k × TC.Dat k)) :
    liftRE P ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op2 a b B) =
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op2 a b B := by
  simpa [liftRE] using (TC.Regs.cfg_op2_of_ne_out oL rL hoL hrL ha hb B).symm

private theorem commute_op1_out_liftRE {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (A : CMatrix (TC.Dat k))
    (X : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 .out A)
      (liftRE P X) := by
  show (TC.Regs.cfg oL rL hoL hrL).op1 .out A * liftRE P X =
    liftRE P X * (TC.Regs.cfg oL rL hoL hrL).op1 .out A
  rw [TC.Regs.cfg_op1_out, liftRE, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

private theorem norm_pauli_le_one {k : ℕ} (H : LC.PIdx k) : ‖LC.pauli H‖ ≤ 1 := by
  have hsq : (LC.pauli H)ᴴ * LC.pauli H ≤ (((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
    rw [one_pow, Complex.ofReal_one, one_smul, (LC.pauli_isHermitian H).eq, LC.pauli_mul_self]
  exact TC.norm_le_of_gram (c := 1) zero_le_one hsq

private theorem norm_pauli_transpose_le_one {k : ℕ} (H : LC.PIdx k) : ‖(LC.pauli H)ᵀ‖ ≤ 1 := by
  have hsq : ((LC.pauli H)ᵀ)ᴴ * (LC.pauli H)ᵀ ≤ (((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
    rw [one_pow, Complex.ofReal_one, one_smul, (LC.pauli_transpose_isHermitian H).eq,
      ← Matrix.transpose_mul, LC.pauli_mul_self, Matrix.transpose_one]
  exact TC.norm_le_of_gram (c := 1) zero_le_one hsq

theorem lift_FtRef (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (t : Fin P.L) (r : SampleSeq P.L des) :
    liftRE P (FtRef P rL hrL des a t r) =
      FtSample P R oL rL hoL hrL des a t r := by
  unfold FtRef FtSample FtCfg slotSignOpCfg
  rw [lift_sum_RE]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [liftRE_smul_local, liftRE_mul_local, lift_envRegOpRE]
  congr 1; congr 1
  · congr 1
    dsimp only [Ji, sampleJ]
    simp only [liftRE_op2_ne_out_local P oL rL hoL hrL (a := .ref) (b := .slotIn s) (by simp) (by simp),
      liftRE_smul_local]
  · dsimp only [EstSample, sampleE]
    simp only [liftRE_mul_local,
      liftRE_op1_ne_out_local P oL rL hoL hrL (a := .slotOut s) (by simp),
      TC.Regs.bellAt,
      liftRE_op2_ne_out_local P oL rL hoL hrL (a := .slotOut s) (b := .slotOut t) (by simp) (by simp)]

theorem lift_LtRef (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (M : CMatrix (TC.Dat k))
    (t : Fin P.L) (r : SampleSeq P.L des) :
    liftRE P (LtRef P rL hrL des a M t r) =
      LtSample P R oL rL hoL hrL des a M t r := by
  unfold LtRef LtSample LtCfg slotSignOpCfg
  rw [lift_sum_RE]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [liftRE_smul_local, liftRE_mul_local, lift_envRegOpRE,
    liftRE_op1_ne_out_local P oL rL hoL hrL (a := .slotIn s) (by simp)]
  congr 1; congr 1
  dsimp only [EstSample, sampleE]
  simp only [liftRE_mul_local,
    liftRE_op1_ne_out_local P oL rL hoL hrL (a := .slotOut s) (by simp),
    TC.Regs.bellAt,
    liftRE_op2_ne_out_local P oL rL hoL hrL (a := .slotOut s) (b := .slotOut t) (by simp) (by simp)]

/-- The `H`-Pauli coefficient of `M_first` on `R × Env` (`sampling.tex` line 419):
`N⁻¹ 𝒲ᴴ (∑_{t : B, r t = none} 2 y_t o_t 𝒰_t(Hᵀ) F_t) 𝒲` (with transferred `𝒰_t` at `B`). -/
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

/-- The `H`-Pauli coefficient of `M_second` on `R × Env` (`sampling.tex` line 420):
`N⁻¹ 𝒲ᴴ (∑_{t : B, r t = none} 2 y_t o_t J_t(R) L_t(Hᵀ)) 𝒲` (with transferred `J_t(R)` at `B`). -/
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

/-- **The order-`first` output test `M_first`** with sampled weights at `A` and regime-2
transferred weights at `B` (matches `LC.WeightData.Mfirst` verbatim when
`Π_out = LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCtrlPathProj S 0)`). -/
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

/-- **The order-`second` output test `M_second`** with sampled weights at `A` and regime-2
transferred weights at `B` (matches `LC.WeightData.Msecond` verbatim when
`Pout = LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCtrlPathProj S 1)`). -/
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
/-- **Exact Pauli decomposition of `M_first`** (`sampling.tex` line 419). -/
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
        transJ_eq_pauli_sum ℛ (slotIn_notMem_priorRegsB P des r t)
          (out_notMem_priorRegsB P des r t) (by simp) θ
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
        have hc1 := (commute_trans_of_commute_op1 ℛ (D := .ref) (Y := .slotIn t)
          (P := priorRegsB P des r t) (E := ℛ.op1 .ref (LC.pauli Q))
          (fun B => ℛ.op1_commute (by simp) _ B)
          (fun j hj B => ℛ.op1_commute (fun he => by
            subst he; exact ref_notMem_priorRegsB P des r t hj) _ B)
          θ).2.2.1 (LC.pauli H)ᵀ
        have hc2 := (commute_trans_of_commute_op1 ℛ (D := .ref) (Y := .slotIn t)
          (P := priorRegsB P des r t) (E := ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli Q)ᵀ))
          (fun B => ℛ.op1_commute (fun he => hst (TC.Addr.slotIn.inj he)) _ B)
          (fun j hj B => ℛ.op1_commute (fun he => by
            subst he
            simp only [priorRegsB, priorRegs, unsampB, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and] at hj
            rcases hj with ⟨i, ⟨⟨hi, _⟩, _⟩, he'⟩
            have := TC.Addr.slotIn.inj he'; subst this; rw [hs.1] at hi; cases hi) _ B)
          θ).2.2.1 (LC.pauli H)ᵀ
        exact hc1.mul_left hc2
      have hc_os_ot : Commute (ordSideOp P R k s) (ordSideOp P R k t) := envRegOp_commute hst _ _
      have hc_os_st : Commute (ordSideOp P R k s) (slotSignOp P R t) := envRegOp_commute hst _ _
      have hc_ss_ot : Commute (slotSignOp P R s) (ordSideOp P R k t) := envRegOp_commute hst _ _
      have hc_ss_st : Commute (slotSignOp (k := k) P R s) (slotSignOp (k := k) P R t) :=
        envRegOp_commute hst (ordSignOp k) (ordSignOp k)
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        show (2 : ℂ) * 2 = 4 by norm_num]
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
/-- **Exact Pauli decomposition of `M_second`** (`sampling.tex` line 420). -/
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
        have hsnP : ∀ j ∈ priorRegsB P des r t, (TC.Addr.slotIn s) ≠ j := fun j hj he => by
          simp only [priorRegsB, priorRegs, unsampB, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at hj
          rcases hj with ⟨i, ⟨⟨hi, _⟩, _⟩, rfl⟩
          have := TC.Addr.slotIn.inj he; subst this; rw [hs.1] at hi; cases hi
        have hJ := (commute_trans_of_commute_op1 ℛ (D := .ref) (Y := .slotIn t)
          (P := priorRegsB P des r t)
          (E := ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ))
          (fun B => ℛ.op1_commute (fun he => hst (TC.Addr.slotIn.inj he)) _ B)
          (fun j hj B => ℛ.op1_commute (hsnP j hj) _ B) θ).2.2.2
          (fun B => ℛ.op1_commute (by simp) _ B)
        have hO : Commute (ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ))
            (ℛ.op2 .ref (.slotIn t) 1) := by
          rw [ℛ.op2_one (by simp)]
          exact (ℛ.op1_commute (by simp) _ 1).mul_right
            (ℛ.op1_commute (fun he => hst (TC.Addr.slotIn.inj he)) _ 1)
        exact hJ.mul_right hO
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

private theorem suppLERE_one_local {R : Type} [DecidableEq R] {L : ℕ} {Lab : Type} [DecidableEq Lab] (t : ℕ) :
    SuppLERE t (1 : CMatrix (R × TC.Env L Lab)) := fun r r' κ κ' => by
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases hgt : ∀ j : Fin L, t + 1 ≤ (j : ℕ) → κ j = κ' j
  · rw [if_pos hgt]
    refine if_congr (and_congr_right fun _ => ?_) rfl rfl
    simp only [funext_iff]
    refine forall_congr' fun j => ?_
    by_cases hj : (j : ℕ) < t + 1
    · simp [hj]
    · simp [hj, hgt j (Nat.le_of_not_lt hj)]
  · rw [if_neg hgt]
    exact if_neg fun ⟨_, he⟩ => hgt fun j _ => congrFun he j

private theorem suppLERE_add_local {R : Type} {L : ℕ} {Lab : Type} [DecidableEq Lab] {t : ℕ}
    {X Y : CMatrix (R × TC.Env L Lab)} (hX : SuppLERE t X) (hY : SuppLERE t Y) :
    SuppLERE t (X + Y) := fun r r' κ κ' => by
  simp only [Matrix.add_apply, hX r r' κ κ', hY r r' κ κ']; split_ifs <;> simp

private theorem suppLERE_sub_local {R : Type} {L : ℕ} {Lab : Type} [DecidableEq Lab] {t : ℕ}
    {X Y : CMatrix (R × TC.Env L Lab)} (hX : SuppLERE t X) (hY : SuppLERE t Y) :
    SuppLERE t (X - Y) := fun r r' κ κ' => by
  simp only [Matrix.sub_apply, hX r r' κ κ', hY r r' κ κ']; split_ifs <;> simp

private theorem suppLERE_smul_local {R : Type} {L : ℕ} {Lab : Type} [DecidableEq Lab] {t : ℕ}
    (c : ℂ) {X : CMatrix (R × TC.Env L Lab)} (hX : SuppLERE t X) :
    SuppLERE t (c • X) := fun r r' κ κ' => by
  simp only [Matrix.smul_apply, smul_eq_mul, hX r r' κ κ']; split_ifs <;> simp

private theorem suppLERE_sum_local {ι : Type*} {R : Type} {L : ℕ} {Lab : Type} [DecidableEq Lab] {t : ℕ}
    (s : Finset ι) {X : ι → CMatrix (R × TC.Env L Lab)} (hX : ∀ i ∈ s, SuppLERE t (X i)) :
    SuppLERE t (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro r r' κ κ'; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact suppLERE_add_local (hX a (Finset.mem_insert_self a s))
      (ih fun i hi => hX i (Finset.mem_insert_of_mem hi))

private theorem suppLERE_mul_local {R : Type} [Fintype R] {L : ℕ} {Lab : Type} [Fintype Lab]
    [DecidableEq Lab] {t : ℕ} {X Y : CMatrix (R × TC.Env L Lab)}
    (hX : SuppLERE t X) (hY : SuppLERE t Y) : SuppLERE t (X * Y) := fun r r' κ κ' => by
  let split : (R × TC.Env L Lab) ≃
      (R × ({j : Fin L // (j : ℕ) < t + 1} → Option Lab)) ×
        ({j : Fin L // t + 1 ≤ (j : ℕ)} → Option Lab) :=
    { toFun := fun p => ((p.1, fun j => p.2 j.1), fun j => p.2 j.1)
      invFun := fun q => (q.1.1, fun j =>
        if h : (j : ℕ) < t + 1 then q.1.2 ⟨j, h⟩ else q.2 ⟨j, Nat.le_of_not_lt h⟩)
      left_inv := fun ⟨a, f⟩ => Prod.ext rfl (funext fun j => by
        by_cases h : (j : ℕ) < t + 1 <;> simp [h])
      right_inv := fun ⟨⟨a, f₁⟩, f₂⟩ =>
        Prod.ext (Prod.ext rfl (funext fun ⟨j, hj⟩ => by simp [hj]))
          (funext fun ⟨j, hj⟩ => by simp [Nat.not_lt_of_ge hj]) }
  have hmat : ∀ M : CMatrix (R × TC.Env L Lab), SuppLERE t M →
      ∃ M₀ : CMatrix (R × ({j : Fin L // (j : ℕ) < t + 1} → Option Lab)),
        ∀ a b, M a b = if (split a).2 = (split b).2 then M₀ (split a).1 (split b).1 else 0 := by
    intro M hM
    refine ⟨Matrix.of fun p q =>
      M (p.1, fun j => if h : (j : ℕ) < t + 1 then p.2 ⟨j, h⟩ else none)
        (q.1, fun j => if h : (j : ℕ) < t + 1 then q.2 ⟨j, h⟩ else none), fun ⟨a, f⟩ ⟨b, g⟩ => ?_⟩
    rw [hM a b f g]
    have hiff : (∀ j : Fin L, t + 1 ≤ (j : ℕ) → f j = g j) ↔
        (split (a, f)).2 = (split (b, g)).2 := by
      simp [split, funext_iff, Subtype.forall]
    exact if_congr hiff (by congr 1 <;> refine Prod.ext rfl (funext fun j => by split_ifs <;> rfl)) rfl
  obtain ⟨X₀, hX₀⟩ := hmat X hX
  obtain ⟨Y₀, hY₀⟩ := hmat Y hY
  have hXY : ∀ a b, (X * Y) a b =
      if (split a).2 = (split b).2 then (X₀ * Y₀) (split a).1 (split b).1 else 0 := fun a b => by
    simp only [Matrix.mul_apply]
    rw [← Equiv.sum_comp split.symm]
    rw [Fintype.sum_prod_type]
    simp_rw [hX₀, hY₀, Equiv.apply_symm_apply]
    by_cases he : (split a).2 = (split b).2
    · rw [if_pos he]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single (split a).2]
      · simp [he]
      · intro v _ hne; simp [hne.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [if_neg he]
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      by_cases h1 : (split a).2 = v
      · have h2 : v ≠ (split b).2 := fun hv => he (h1.trans hv)
        simp [h1, h2]
      · simp [h1]
  rw [hXY (r, κ) (r', κ')]
  have hiff : (∀ j : Fin L, t + 1 ≤ (j : ℕ) → κ j = κ' j) ↔
      (split (r, κ)).2 = (split (r', κ')).2 := by
    simp [split, funext_iff, Subtype.forall]
  by_cases hgt : ∀ j : Fin L, t + 1 ≤ (j : ℕ) → κ j = κ' j
  · rw [if_pos hgt, if_pos (hiff.1 hgt), hXY]
    have htail : (split (r, fun j => if (j : ℕ) < t + 1 then κ j else none)).2 =
        (split (r', fun j => if (j : ℕ) < t + 1 then κ' j else none)).2 := by
      funext ⟨j, hj⟩; simp [split, show ¬ (j : ℕ) ≤ t by omega]
    rw [if_pos htail]
    exact congrArg₂ (X₀ * Y₀)
      (Prod.ext rfl (funext fun ⟨j, hj⟩ => by simp [split, Nat.lt_succ_iff.1 hj]))
      (Prod.ext rfl (funext fun ⟨j, hj⟩ => by simp [split, Nat.lt_succ_iff.1 hj]))
  · rw [if_neg hgt, if_neg (mt hiff.2 hgt)]

private theorem suppLERE_envRegOpRE_local {R : Type} [DecidableEq R] {L : ℕ} {Lab : Type}
    [DecidableEq Lab] {t : ℕ} {s : Fin L} (hs : (s : ℕ) < t + 1) (M : CMatrix (Option Lab)) :
    SuppLERE t (envRegOpRE (R := R) s M) := fun r r' κ κ' => by
  simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  by_cases hgt : ∀ j : Fin L, t + 1 ≤ (j : ℕ) → κ j = κ' j
  · rw [if_pos hgt]
    simp only [hs, ↓reduceIte]
    congr 1; refine if_congr ?_ rfl rfl
    simp only [funext_iff]
    constructor
    · intro hall j
      by_cases hjs : j = s
      · subst hjs; simp
      · by_cases hj : (j : ℕ) ≤ t
        · simpa [Function.update_of_ne hjs, hj] using hall j
        · simp [Function.update_of_ne hjs, hj]
    · intro hall j
      by_cases hjs : j = s
      · subst hjs; simp
      · by_cases hj : (j : ℕ) ≤ t
        · simpa [Function.update_of_ne hjs, hj] using hall j
        · simpa [Function.update_of_ne hjs] using hgt j (by omega)
  · rw [if_neg hgt]
    by_cases hrr : r = r'
    · subst hrr; simp only [if_true, one_mul]
      refine if_neg fun hall => hgt fun j hj => ?_
      have hjs : j ≠ s := fun he => by subst he; omega
      simpa [Function.update_of_ne hjs] using congrFun hall j
    · simp [hrr]

private theorem suppLERE_op1_le_local {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful) {t : ℕ} {a : TC.Addr P.L}
    (ha : a = .ref ∨ ∃ s : Fin P.L, (s : ℕ) < t + 1 ∧ (a = .slotIn s ∨ a = .slotOut s))
    (A : CMatrix (TC.Dat k)) :
    SuppLERE t ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op1 a A) := by
  intro r r' κ κ'
  simp only [TC.Regs.op1_apply, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.link]
  rcases ha with rfl | ⟨s, hs, rfl | rfl⟩
  · simp only [TC.Lens.fst]
    cases rL.get r <;> cases rL.get r' <;> simp only [Option.elim_none, Option.elim_some]
    all_goals try (split_ifs <;> rfl)
    by_cases hgt : ∀ j : Fin P.L, t + 1 ≤ (j : ℕ) → κ j = κ' j
    · rw [if_pos hgt]
      have heq : κ = κ' ↔ (fun j : Fin P.L => if (j : ℕ) < t + 1 then κ j else none) =
          (fun j : Fin P.L => if (j : ℕ) < t + 1 then κ' j else none) := by
        simp only [funext_iff]
        refine forall_congr' fun j => ?_
        by_cases hj : (j : ℕ) < t + 1
        · simp [hj]
        · simp [hj, hgt j (Nat.le_of_not_lt hj)]
      simp [Prod.ext_iff, heq]
    · rw [if_neg hgt]
      split_ifs with h
      · exact (hgt fun j _ => congrFun (congrArg Prod.snd h) j).elim
      · rfl
  · simp only [TC.Lens.snd]
    have hneq : ∀ j : Fin P.L, t + 1 ≤ (j : ℕ) → j ≠ s := fun j hj he => by subst he; omega
    by_cases hgt : ∀ j : Fin P.L, t + 1 ≤ (j : ℕ) → κ j = κ' j
    · rw [if_pos hgt]
      dsimp only [TC.slotInLens, TC.Lens.pi, TC.Lens.option]
      simp only [hs, ↓reduceIte]
      cases Option.bind (κ s) (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get with
      | none => cases Option.bind (κ' s) _ <;> rfl
      | some v =>
        cases Option.bind (κ' s) (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get with
        | none => rfl
        | some v' =>
          dsimp only [Option.elim_some]
          by_cases hcond : (r, Function.update κ s
              (Option.map (fun a => (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).set a v') (κ s))) = (r', κ')
          · rw [if_pos hcond, if_pos]
            simp only [Prod.ext_iff, funext_iff] at hcond ⊢
            refine ⟨hcond.1, fun j => ?_⟩
            by_cases hjs : j = s
            · subst hjs; simpa [hs] using hcond.2 j
            · by_cases hj : (j : ℕ) < t + 1
              · simpa [Function.update_of_ne hjs, hj, Nat.lt_succ_iff.1 hj] using hcond.2 j
              · have hj' : ¬ (j : ℕ) ≤ t := by omega
                simp [Function.update_of_ne hjs, hj, hj']
          · rw [if_neg hcond, if_neg]
            intro hcond'; apply hcond
            simp only [Prod.ext_iff, funext_iff] at hcond' ⊢
            refine ⟨hcond'.1, fun j => ?_⟩
            by_cases hjs : j = s
            · subst hjs; simpa [hs] using hcond'.2 j
            · by_cases hj : (j : ℕ) < t + 1
              · simpa [Function.update_of_ne hjs, hj, Nat.lt_succ_iff.1 hj] using hcond'.2 j
              · simpa [Function.update_of_ne hjs] using hgt j (Nat.le_of_not_lt hj)
    · rw [if_neg hgt]
      dsimp only [TC.slotInLens, TC.Lens.pi, TC.Lens.option]
      cases Option.bind (κ s) (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get with
      | none => cases Option.bind (κ' s) (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get <;> rfl
      | some v =>
        cases Option.bind (κ' s) (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get with
        | none => rfl
        | some v' =>
          dsimp only [Option.elim_some]
          split_ifs with h
          · exact (hgt fun j hj => by
              simpa [Function.update_of_ne (hneq j hj)] using congrFun (congrArg Prod.snd h) j).elim
          · rfl
  · simp only [TC.Lens.snd]
    have hneq : ∀ j : Fin P.L, t + 1 ≤ (j : ℕ) → j ≠ s := fun j hj he => by subst he; omega
    by_cases hgt : ∀ j : Fin P.L, t + 1 ≤ (j : ℕ) → κ j = κ' j
    · rw [if_pos hgt]
      dsimp only [TC.slotOutLens, TC.Lens.pi, TC.Lens.option]
      simp only [hs, ↓reduceIte]
      cases Option.bind (κ s) (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get with
      | none => cases Option.bind (κ' s) _ <;> rfl
      | some v =>
        cases Option.bind (κ' s) (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get with
        | none => rfl
        | some v' =>
          dsimp only [Option.elim_some]
          by_cases hcond : (r, Function.update κ s
              (Option.map (fun a => (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).set a v') (κ s))) = (r', κ')
          · rw [if_pos hcond, if_pos]
            simp only [Prod.ext_iff, funext_iff] at hcond ⊢
            refine ⟨hcond.1, fun j => ?_⟩
            by_cases hjs : j = s
            · subst hjs; simpa [hs] using hcond.2 j
            · by_cases hj : (j : ℕ) < t + 1
              · simpa [Function.update_of_ne hjs, hj, Nat.lt_succ_iff.1 hj] using hcond.2 j
              · have hj' : ¬ (j : ℕ) ≤ t := by omega
                simp [Function.update_of_ne hjs, hj, hj']
          · rw [if_neg hcond, if_neg]
            intro hcond'; apply hcond
            simp only [Prod.ext_iff, funext_iff] at hcond' ⊢
            refine ⟨hcond'.1, fun j => ?_⟩
            by_cases hjs : j = s
            · subst hjs; simpa [hs] using hcond'.2 j
            · by_cases hj : (j : ℕ) < t + 1
              · simpa [Function.update_of_ne hjs, hj, Nat.lt_succ_iff.1 hj] using hcond'.2 j
              · simpa [Function.update_of_ne hjs] using hgt j (Nat.le_of_not_lt hj)
    · rw [if_neg hgt]
      dsimp only [TC.slotOutLens, TC.Lens.pi, TC.Lens.option]
      cases Option.bind (κ s) (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get with
      | none => cases Option.bind (κ' s) (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get <;> rfl
      | some v =>
        cases Option.bind (κ' s) (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get with
        | none => rfl
        | some v' =>
          dsimp only [Option.elim_some]
          split_ifs with h
          · exact (hgt fun j hj => by
              simpa [Function.update_of_ne (hneq j hj)] using congrFun (congrArg Prod.snd h) j).elim
          · rfl

private theorem commute_FtRef_run {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (t : Fin P.L) (r : SampleSeq P.L des)
    (E : CMatrix (LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)))
    (hE_env : ∀ s : Fin P.L, s < t → ∀ M, Commute E (envRegOp (X := Fin D × P.Mem) (R := R) s M))
    (hE_op1 : ∀ b : TC.Addr P.L, ∀ A,
      Commute E ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL TC.Lens.Lawful.empty hrL).op1 b A)) :
    Commute E (liftRunRE P (FtRef P rL hrL des a t r)) := by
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
  unfold FtRef
  dsimp only
  rw [hrun_sum]
  refine Commute.sum_right _ _ _ fun s hs => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  rw [hrun_smul, hrun_mul, hrun_mul, hrun_mul, liftRun_envRegOpRE, liftRun_envRegOpRE]
  refine Commute.smul_right ?_ _
  have hc1 := hE_env s hs.2.1 (ordSignOp k)
  have hc2 := hE_env s hs.2.1 (ordPairOp (P.pattern s) 1)
  have hc3 : Commute E (liftRunRE P (Ji ℛ₀ des P.pattern a s r .ref)) := by
    rw [Ji_eq_pauli_sum ℛ₀ des P.pattern a s r (by simp), hrun_smul, hrun_sum]
    refine (Commute.sum_right _ _ _ fun Q _ => ?_).smul_right _
    rw [hrun_mul, hrun_op1 (by simp), hrun_op1 (by simp)]
    exact (hE_op1 .ref _).mul_right (hE_op1 (.slotIn s) _)
  have hc4 : Commute E (liftRunRE P (EstSample ℛ₀ des P.pattern a s t r)) := by
    rw [EstSample_eq_pauli_sum ℛ₀ des P.pattern a (ne_of_lt hs.2.1) r, hrun_smul, hrun_sum]
    refine (Commute.sum_right _ _ _ fun Q _ => ?_).smul_right _
    rw [hrun_mul, hrun_op1 (by simp), hrun_op1 (by simp)]
    exact (hE_op1 (.slotOut s) _).mul_right (hE_op1 (.slotOut t) _)
  exact ((hc1.mul_right hc2).mul_right hc3).mul_right hc4

private theorem commute_LtRef_run {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (M : CMatrix (TC.Dat k)) (t : Fin P.L) (r : SampleSeq P.L des)
    (E : CMatrix (LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)))
    (hE_env : ∀ s : Fin P.L, s < t → ∀ A, Commute E (envRegOp (X := Fin D × P.Mem) (R := R) s A))
    (hE_op1 : ∀ b : TC.Addr P.L, ∀ A,
      Commute E ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL TC.Lens.Lawful.empty hrL).op1 b A)) :
    Commute E (liftRunRE P (LtRef P rL hrL des a M t r)) := by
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
  unfold LtRef
  dsimp only
  rw [hrun_sum]
  refine Commute.sum_right _ _ _ fun s hs => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  rw [hrun_smul, hrun_mul, hrun_mul, hrun_mul, liftRun_envRegOpRE, liftRun_envRegOpRE,
    hrun_op1 (by simp)]
  refine Commute.smul_right ?_ _
  have hc1 := hE_env s hs.2.1 (ordSignOp k)
  have hc2 := hE_env s hs.2.1 (ordPairOp (P.pattern s) 1)
  have hc3 := hE_op1 (.slotIn s) (Ui des P.pattern a s r M)
  have hc4 : Commute E (liftRunRE P (EstSample ℛ₀ des P.pattern a s t r)) := by
    rw [EstSample_eq_pauli_sum ℛ₀ des P.pattern a (ne_of_lt hs.2.1) r, hrun_smul, hrun_sum]
    refine (Commute.sum_right _ _ _ fun Q _ => ?_).smul_right _
    rw [hrun_mul, hrun_op1 (by simp), hrun_op1 (by simp)]
    exact (hE_op1 (.slotOut s) _).mul_right (hE_op1 (.slotOut t) _)
  exact ((hc1.mul_right hc2).mul_right hc3).mul_right hc4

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
  have hrun_op2 : ∀ {a b : TC.Addr P.L}, a ≠ .out → b ≠ .out → ∀ B,
      liftRunRE P (ℛ₀.op2 a b B) = ℛ_p.op2 a b B := fun ha hb B => by
    simpa [liftRunRE] using (TC.Regs.cfg_op2_of_ne_out TC.Lens.empty rL TC.Lens.Lawful.empty hrL ha hb B).symm
  have hrun_mul : ∀ X Y : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
      liftRunRE P (X * Y) = liftRunRE P X * liftRunRE P Y := fun X Y => by
    rw [liftRunRE, liftRunRE, liftRunRE, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hrun_add : ∀ X Y : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
      liftRunRE P (X + Y) = liftRunRE P X + liftRunRE P Y := fun X Y => by
    ext ω ω'; simp only [liftRunRE_apply, Matrix.add_apply]; split_ifs <;> simp
  have hrun_sub : ∀ X Y : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
      liftRunRE P (X - Y) = liftRunRE P X - liftRunRE P Y := fun X Y => by
    ext ω ω'; simp only [liftRunRE_apply, Matrix.sub_apply]; split_ifs <;> simp
  have hrun_smul : ∀ (c : ℂ) (X : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      liftRunRE P (c • X) = c • liftRunRE P X := fun c X => by simp [liftRunRE, Matrix.kronecker_smul]
  have hrun_one : liftRunRE P (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) = 1 := by
    simp [liftRunRE]
  have hrun_sum : ∀ {ι : Type} (s : Finset ι) (X : ι → CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      liftRunRE P (∑ i ∈ s, X i) = ∑ i ∈ s, liftRunRE P (X i) := fun s X => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [liftRunRE]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hrun_add, ih]
  have hrun_inv : ∀ X : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
      liftRunRE P X⁻¹ = (liftRunRE P X)⁻¹ := fun X => by
    by_cases hne : Nonempty (Fin D × P.Mem)
    · by_cases hdet : IsUnit X.det
      · exact (Matrix.inv_eq_right_inv (by rw [← hrun_mul, Matrix.mul_nonsing_inv X hdet, hrun_one])).symm
      · have hdet' : ¬ IsUnit (liftRunRE P X).det := by
          rw [liftRunRE, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul]; intro hu
          have hpos : 0 < Fintype.card (Fin D × P.Mem) := Fintype.card_pos_iff.2 hne
          rw [show Fintype.card (Fin D × P.Mem) = (Fintype.card (Fin D × P.Mem) - 1) + 1 by omega, pow_succ] at hu
          exact hdet (isUnit_of_mul_isUnit_right hu)
        rw [Matrix.nonsing_inv_apply_not_isUnit X hdet, Matrix.nonsing_inv_apply_not_isUnit _ hdet']
        simp [liftRunRE]
    · ext ω ω'; exact (hne ⟨ω.1⟩).elim
  have hrun_av : ∀ {a : TC.Addr P.L}, a ≠ .out → ∀ X,
      liftRunRE P (ℛ₀.avAt a X) = ℛ_p.avAt a (liftRunRE P X) := fun ha X => by
    rw [TC.Regs.avAt_apply, TC.Regs.avAt_apply, hrun_add, hrun_smul, hrun_sum]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun v _ => ?_
      rw [hrun_sum]; refine Finset.sum_congr rfl fun w _ => ?_
      simp only [hrun_mul, hrun_op1 ha]
    · rw [hrun_mul, hrun_mul, hrun_sub, hrun_one, hrun_op1 ha]
  have hrun_pt : ∀ {a : TC.Addr P.L}, a ≠ .out → ∀ X,
      liftRunRE P (ℛ₀.ptAt a X) = ℛ_p.ptAt a (liftRunRE P X) := fun ha X => by
    rw [TC.Regs.ptAt_apply, TC.Regs.ptAt_apply, hrun_add, hrun_sum]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [hrun_sum]; refine Finset.sum_congr rfl fun w _ => ?_
      simp only [hrun_mul, hrun_op1 ha]
    · rw [hrun_mul, hrun_mul, hrun_sub, hrun_one, hrun_op1 ha]
  have hS : liftRunRE P (Ssum ℛ₀ (.slotIn t) (priorRegsB P des r t)) =
      Ssum ℛ_p (.slotIn t) (priorRegsB P des r t) := by
    unfold Ssum; rw [hrun_sum]
    exact Finset.sum_congr rfl fun j hj =>
      hrun_op2 (by simp) (fun he => out_notMem_priorRegsB P des r t (he ▸ hj)) _
  have hK : liftRunRE P (bellResolvent ℛ₀ (.slotIn t) (priorRegsB P des r t) θ) =
      bellResolvent ℛ_p (.slotIn t) (priorRegsB P des r t) θ := by
    unfold bellResolvent; rw [hrun_inv, hrun_add, hrun_one, hrun_smul, hS]
  have hC : liftRunRE P (transferWeight ℛ₀ (.slotIn t) (priorRegsB P des r t) θ) =
      transferWeight ℛ_p (.slotIn t) (priorRegsB P des r t) θ := by
    unfold transferWeight; rw [hrun_pt (by simp), hK]
  have hD : liftRunRE P (transDenom ℛ₀ (.slotIn t) (priorRegsB P des r t) θ) =
      transDenom ℛ_p (.slotIn t) (priorRegsB P des r t) θ := by
    unfold transDenom; simp only [sq]
    rw [hrun_sub, hrun_mul, hrun_av (by simp), hC, hrun_smul, hrun_av (by simp), hrun_mul, hC]
  have hc : liftRunRE P (transNormalizer ℛ₀ (.slotIn t) (priorRegsB P des r t) θ) =
      transNormalizer ℛ_p (.slotIn t) (priorRegsB P des r t) θ := by
    unfold transNormalizer; rw [hrun_smul, hrun_inv, hD]
  have hct := commute_trans_of_commute_op1 ℛ_p (D := .ref) (Y := .slotIn t)
    (P := priorRegsB P des r t) (hE_op1 (.slotIn t)) (fun j _ => hE_op1 j) θ
  refine ⟨fun M => ?_, ?_⟩
  · dsimp only [transURef, transU]
    rw [hrun_mul, hrun_mul, hrun_mul, hc, hC, hrun_op1 (b := .slotIn t) (by simp)]
    exact hct.2.2.1 M
  · dsimp only [transJRef, transJ]
    rw [hrun_mul, hrun_mul, hrun_mul, hrun_mul, hrun_sub, hrun_smul, hrun_one, hc, hC]
    unfold TC.Regs.bellAt
    rw [hrun_op2 (a := .ref) (b := .slotIn t) (by simp) (by simp),
      hrun_op2 (a := .ref) (b := .slotIn t) (by simp) (by simp)]
    have hO : Commute E (ℛ_p.op2 .ref (.slotIn t) 1) := by
      rw [ℛ_p.op2_one (by simp)]; exact (hE_op1 .ref 1).mul_right (hE_op1 (.slotIn t) 1)
    exact (hct.2.2.2 (hE_op1 .ref)).mul_right hO

set_option maxHeartbeats 800000 in
/-- **Squared-norm bound on each Pauli coefficient of `M_first`**:
`‖coeffFirst H *ᵥ v‖² ≤ (256 · 10¹⁶ / λ) b² / N²`. -/
theorem coeffFirst_sq_le (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hk : 2 ≤ k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H₀ Y₀ : LC.PIdx k)
    (θ_h : LC.Theta2 k) (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (H : LC.PIdx k) :
    ∑ ω, ‖(liftRE P (coeffFirst P rL hrL des HP.a (cs.lam / HP.β) H) *ᵥ
        LC.final P (LC.boxA2 S p 0 H₀ Y₀ θ_h) (LC.boxB2 S θ_h) ψ) ω‖ ^ 2 ≤
      (256 * (10 : ℝ) ^ 16 / cs.lam) * HP.b ^ 2 / ((4 : ℝ) ^ k) ^ 2 := by
  let oE := TC.Lens.empty (α := Out × P.Junk) (V := TC.Dat k)
  let hoE := TC.Lens.Lawful.empty (α := Out × P.Junk) (V := TC.Dat k)
  let ℛ_out := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oE rL hoE hrL
  let ℛ₀ := TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL
  let VA := LC.boxA2 S p 0 H₀ Y₀ θ_h
  let θ := cs.lam / HP.β
  have hA := LC.boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) H₀ Y₀ θ_h
  have hB := LC.boxB2_iso S θ_h
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le
    omega
  have hθ0 : 0 ≤ θ := div_nonneg cs.lam_pos.le HP.β_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one HP.β_pos).2 (by linarith [HP.one_le_β])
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
        simp only [transURef, priorRegsB_congr P des t h]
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
      have hP_bd : θ * (priorRegsB P des r t).card ≤ 4 ^ k / 8 := by
        have hcard : (priorRegsB P des r t).card ≤ HP.ℓ :=
          (priorRegsB_card_le P des r t).trans hc.countB_le
        calc θ * ((priorRegsB P des r t).card : ℝ)
            ≤ θ * (HP.ℓ : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hθ0
          _ = cs.lam * 4 ^ k := by dsimp only [θ]; rw [HP.hℓ]; field_simp [HP.β_pos.ne']
          _ ≤ (1 / 8) * 4 ^ k := by gcongr; linarith
          _ = 4 ^ k / 8 := by ring
      have hUnorm : ‖transUOut P oE rL hoE hrL des θ t r (LC.pauli H)ᵀ‖ ≤ 8 := by
        calc ‖transUOut P oE rL hoE hrL des θ t r (LC.pauli H)ᵀ‖
            ≤ 2 * (1 + θ) ^ 2 * ‖(LC.pauli H)ᵀ‖ :=
              norm_transU_le ℛ_out hθ0 hθ1 hk (slotIn_notMem_priorRegsB P des r t) hP_bd _
          _ ≤ 2 * (1 + 1) ^ 2 * 1 := by
              have := norm_pauli_transpose_le_one H; gcongr
          _ = 8 := by norm_num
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
    ∑ ω, ‖(liftRE P (coeffSecond P rL hrL des HP.a (cs.lam / HP.β) H) *ᵥ
        LC.final P (LC.boxA2 S p 0 H₀ Y₀ θ_h) (LC.boxB2 S θ_h) ψ) ω‖ ^ 2 ≤
      (4 * (10 : ℝ) ^ 16 / cs.lam ^ 2) * HP.b ^ 2 / ((4 : ℝ) ^ k) ^ 2 := by
  let oE := TC.Lens.empty (α := Out × P.Junk) (V := TC.Dat k)
  let hoE := TC.Lens.Lawful.empty (α := Out × P.Junk) (V := TC.Dat k)
  let ℛ₀ := TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL
  let VA := LC.boxA2 S p 0 H₀ Y₀ θ_h
  let θ := cs.lam / HP.β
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
        simp only [transJRef, priorRegsB_congr P des t h]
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

private theorem im_dotProduct_mulVec_self_of_isHermitian {ι : Type*} [Fintype ι]
    {A : CMatrix ι} (hA : A.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
  have h : star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := by
    calc star (star v ⬝ᵥ (A *ᵥ v))
        = star (A *ᵥ v) ⬝ᵥ v := (star_dotProduct (A *ᵥ v) v).symm
      _ = (star v ᵥ* Aᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (A *ᵥ v) := by rw [hA.eq, Matrix.dotProduct_mulVec]
  exact Complex.conj_eq_iff_im.1 (by simpa [Complex.star_def] using h)

private theorem norm_outRefOp_le_one {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {P0 : CMatrix (Out × R)} (hP0 : ‖P0‖ ≤ 1) :
    ‖LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0‖ ≤ 1 := by
  have hsq : P0ᴴ * P0 ≤ (1 : CMatrix (Out × R)) := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hh := Matrix.isHermitian_one.sub (Matrix.posSemidef_conjTranspose_mul_self P0).isHermitian
    refine ⟨hh, fun v => ?_⟩
    rw [Complex.nonneg_iff]
    refine ⟨?_, (im_dotProduct_mulVec_self_of_isHermitian hh v).symm⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
    have hv := sum_normSq_mulVec_le_local P0 v
    have hnorm : ∀ w : Out × R → ℂ, (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := fun w => by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h1 : (star v ⬝ᵥ ((P0ᴴ * P0) *ᵥ v)).re = ∑ i, ‖(P0 *ᵥ v) i‖ ^ 2 := by
      rw [← hnorm]; congr 1
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [h1, hnorm]
    have hP0sq : ‖P0‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg P0]
    have := mul_le_mul_of_nonneg_right hP0sq (Finset.sum_nonneg (s := Finset.univ) fun (i : Out × R) _ => sq_nonneg ‖v i‖)
    linarith
  have hG : (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0)ᴴ *
      LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0 ≤ (1 : CMatrix _) := by
    rw [LC.outRefOp_conjTranspose, LC.outRefOp_mul, Matrix.le_iff]
    let ℛ_tmp := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (1 - P0ᴴ * P0)
    have hsub : (1 : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k))) -
        LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (P0ᴴ * P0) = ℛ_tmp := by
      ext ⟨⟨o', j'⟩, r', e'⟩ ⟨⟨o, j⟩, r, e⟩
      simp only [ℛ_tmp, Matrix.sub_apply, Matrix.one_apply, LC.outRefOp_apply, Prod.mk.injEq]
      split_ifs <;> simp_all
    rw [hsub, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hH_tmp : ℛ_tmp.IsHermitian := by
      ext ω' ω
      simp only [Matrix.conjTranspose_apply, ℛ_tmp, LC.outRefOp_apply]
      have hH := (Matrix.le_iff.1 hsq).isHermitian.eq
      by_cases h1 : ω'.1.2 = ω.1.2 ∧ ω'.2.2 = ω.2.2
      · rw [if_pos h1, if_pos ⟨h1.1.symm, h1.2.symm⟩]
        exact congrFun (congrFun hH _) _
      · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.1.symm, h2.2.symm⟩), star_zero]
    refine ⟨hH_tmp, fun v => ?_⟩
    rw [Complex.nonneg_iff]
    refine ⟨?_, (im_dotProduct_mulVec_self_of_isHermitian hH_tmp v).symm⟩
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
    let f : P.Junk × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) → (Out × R → ℂ) :=
      fun p x => v ((x.1, p.1), x.2, p.2)
    have hpos : ∀ p, 0 ≤ (star (f p) ⬝ᵥ ((1 - P0ᴴ * P0) *ᵥ f p)).re := fun p =>
      (Complex.nonneg_iff.mp ((Matrix.le_iff.1 hsq).dotProduct_mulVec_nonneg (f p))).1
    have heq : ∑ ω' : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k),
          ∑ ω : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k),
            (star (v ω') * (ℛ_tmp ω' ω * v ω)).re =
        ∑ p : P.Junk × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          (star (f p) ⬝ᵥ ((1 - P0ᴴ * P0) *ᵥ f p)).re := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
        Complex.re_sum, f, ℛ_tmp, LC.outRefOp_apply]
      simp_rw [Fintype.sum_prod_type]
      have hcollapse : ∀ o' j' r' e' o r,
          ∑ j : P.Junk, ∑ e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            (star (v ((o', j'), r', e')) *
              ((if j' = j ∧ e' = e then (1 - P0ᴴ * P0) (o', r') (o, r) else 0) *
                v ((o, j), r, e))).re =
          (star (v ((o', j'), r', e')) *
            ((1 - P0ᴴ * P0) (o', r') (o, r) * v ((o, j'), r, e'))).re := by
        intro o' j' r' e' o r
        rw [Finset.sum_eq_single j']
        · rw [Finset.sum_eq_single e']
          · simp
          · intro e _ hne; simp [hne.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro j _ hne; exact Finset.sum_eq_zero fun e _ => by simp [hne.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hL : ∑ o', ∑ j', ∑ r', ∑ e', ∑ o, ∑ j, ∑ r, ∑ e,
            (star (v ((o', j'), r', e')) *
              ((if j' = j ∧ e' = e then (1 - P0ᴴ * P0) (o', r') (o, r) else 0) *
                v ((o, j), r, e))).re =
          ∑ o', ∑ j', ∑ r', ∑ e', ∑ o, ∑ r,
            (star (v ((o', j'), r', e')) *
              ((1 - P0ᴴ * P0) (o', r') (o, r) * v ((o, j'), r, e'))).re := by
        refine Finset.sum_congr rfl fun o' _ => Finset.sum_congr rfl fun j' _ =>
          Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun e' _ =>
          Finset.sum_congr rfl fun o _ => ?_
        calc ∑ j, ∑ r, ∑ e, _
            = ∑ r, ∑ j, ∑ e, _ := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun r _ => hcollapse o' j' r' e' o r
      rw [hL]
      calc ∑ o', ∑ j', ∑ r', ∑ e', ∑ o, ∑ r, _
          = ∑ o', ∑ j', ∑ e', ∑ r', ∑ o, ∑ r, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j', ∑ o', ∑ e', ∑ r', ∑ o, ∑ r, _ := Finset.sum_comm
        _ = ∑ j', ∑ e', ∑ o', ∑ r', ∑ o, ∑ r, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [heq]; exact Finset.sum_nonneg fun p _ => hpos p
  have hG' : (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0)ᴴ * LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0 ≤
      (((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : CMatrix _) := by
    rwa [one_pow, Complex.ofReal_one, one_smul]
  exact TC.norm_le_of_gram (c := 1) zero_le_one hG'

private theorem outRefOp_unitary_comm_liftRE {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (U : CMatrix Out) (X : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute (liftRE P X)
      ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix R)))ᴴ) := by
  rw [LC.outRefOp_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  show liftRE P X * LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (Uᴴ ⊗ₖ 1) =
    LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (Uᴴ ⊗ₖ 1) * liftRE P X
  have heq : LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (Uᴴ ⊗ₖ (1 : CMatrix R)) =
      (Uᴴ ⊗ₖ (1 : CMatrix P.Junk)) ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) := by
    ext ⟨⟨o', j'⟩, r', e'⟩ ⟨⟨o, j⟩, r, e⟩
    simp only [LC.outRefOp_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [heq, liftRE, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

private theorem norm_outRefOp_unitary_le_one {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {U : CMatrix Out} (hU : Uᴴ * U = 1) :
    ‖(LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix R)))ᴴ‖ ≤ 1 := by
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  have hsq : ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix R)))ᴴ)ᴴ *
      (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix R)))ᴴ ≤ (1 : CMatrix _) := by
    rw [Matrix.conjTranspose_conjTranspose, LC.outRefOp_conjTranspose, LC.outRefOp_mul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hUU, Matrix.one_mul, Matrix.one_kronecker_one]
    have h1 : LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (1 : CMatrix (Out × R)) = 1 := by
      ext ⟨⟨o', j'⟩, r', e'⟩ ⟨⟨o, j⟩, r, e⟩
      simp only [LC.outRefOp_apply, Matrix.one_apply, Prod.mk.injEq]; split_ifs <;> simp_all
    rw [h1]
  have hsq' : ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix R)))ᴴ)ᴴ *
      (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix R)))ᴴ ≤
      (((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : CMatrix _) := by
    rwa [one_pow, Complex.ofReal_one, one_smul]
  exact TC.norm_le_of_gram (c := 1) zero_le_one hsq'

private theorem norm_op1_out_pauli_le_one {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (H : LC.PIdx k) :
    ‖(TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 .out (LC.pauli H)‖ ≤ 1 := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  have hsq : (ℛ.op1 .out (LC.pauli H))ᴴ * ℛ.op1 .out (LC.pauli H) ≤ (1 : CMatrix _) := by
    rw [ℛ.op1_conjTranspose, (LC.pauli_isHermitian H).eq, ← ℛ.op1_mul, LC.pauli_mul_self,
      Matrix.le_iff]
    have hP := ℛ.op1_isHermitian .out (Matrix.isHermitian_one (n := TC.Dat k) (α := ℂ))
    have hI : ℛ.op1 .out 1 * ℛ.op1 .out 1 = ℛ.op1 .out 1 := by rw [← ℛ.op1_mul, Matrix.mul_one]
    have hh := Matrix.posSemidef_conjTranspose_mul_self (1 - ℛ.op1 .out 1)
    have heq : (1 - ℛ.op1 .out 1)ᴴ * (1 - ℛ.op1 .out 1) = 1 - ℛ.op1 .out 1 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.eq,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hI,
        Matrix.one_mul, sub_self, sub_zero]
    rwa [heq] at hh
  have hsq' : (ℛ.op1 .out (LC.pauli H))ᴴ * ℛ.op1 .out (LC.pauli H) ≤
      (((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : CMatrix _) := by
    rwa [one_pow, Complex.ofReal_one, one_smul]
  exact TC.norm_le_of_gram (c := 1) zero_le_one hsq'

private theorem sqrt_sum_normSq_sum_le {ι α : Type*} [Fintype α] (s : Finset ι)
    (v : ι → α → ℂ) :
    Real.sqrt (∑ a : α, ‖(∑ i ∈ s, v i) a‖ ^ 2) ≤
      ∑ i ∈ s, Real.sqrt (∑ a : α, ‖v i a‖ ^ 2) := by
  have he : ∀ w : α → ℂ, Real.sqrt (∑ a : α, ‖w a‖ ^ 2) = ‖WithLp.toLp 2 w‖ := fun w => by
    rw [EuclideanSpace.norm_eq]
  simp_rw [he]
  rw [show WithLp.toLp 2 (∑ i ∈ s, v i) = ∑ i ∈ s, WithLp.toLp 2 (v i) from by ext a; simp]
  exact norm_sum_le s (fun i => WithLp.toLp 2 (v i))

/-- **Pointwise `[H23]` bound for order `first`** (for any output-reference contraction `Π₀` and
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
        ‖(MfirstOp P oL rL hoL hrL des HP.a (cs.lam / HP.β)
            (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0) *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix R)))ᴴ *ᵥ
            LC.final P (LC.boxA2 S p 0 H₀ Y₀ θ_h) (LC.boxB2 S θ_h) ψ)) ω‖ ^ 2) ≤
      (16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  let Pout := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0
  let Uout := (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix R)))ᴴ
  let v := LC.final P (LC.boxA2 S p 0 H₀ Y₀ θ_h) (LC.boxB2 S θ_h) ψ
  rw [MfirstOp_eq_pauli_sum P oL rL hoL hrL des HP.a (cs.lam / HP.β) Pout,
    Matrix.mul_sum, Matrix.sum_mulVec]
  refine (sqrt_sum_normSq_sum_le (Finset.univ.erase (0 : LC.PIdx k)) _).trans ?_
  have hterm : ∀ H ∈ Finset.univ.erase (0 : LC.PIdx k),
      Real.sqrt (∑ ω, ‖((Pout * (ℛ.op1 .out (LC.pauli H) *
          liftRE P (coeffFirst P rL hrL des HP.a (cs.lam / HP.β) H))) *ᵥ (Uout *ᵥ v)) ω‖ ^ 2) ≤
      (16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b / (4 : ℝ) ^ k := fun H _ => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      (outRefOp_unitary_comm_liftRE P U (coeffFirst P rL hrL des HP.a (cs.lam / HP.β) H)).eq,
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
          (liftRE P (coeffFirst P rL hrL des HP.a (cs.lam / HP.β) H) *ᵥ v)) ω‖ ^ 2 ≤
        ∑ ω, ‖(liftRE P (coeffFirst P rL hrL des HP.a (cs.lam / HP.β) H) *ᵥ v) ω‖ ^ 2 :=
      (sum_normSq_mulVec_le_local (Pout * (ℛ.op1 .out (LC.pauli H) * Uout))
        (liftRE P (coeffFirst P rL hrL des HP.a (cs.lam / HP.β) H) *ᵥ v)).trans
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

/-- **Pointwise `[H23]` bound for order `second`** (for any output-reference contraction `P0` and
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
        ‖(MsecondOp P oL rL hoL hrL des HP.a (cs.lam / HP.β)
            (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0) *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix R)))ᴴ *ᵥ
            LC.final P (LC.boxA2 S p 0 H₀ Y₀ θ_h) (LC.boxB2 S θ_h) ψ)) ω‖ ^ 2) ≤
      (2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  let Pout := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0
  let Uout := (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix R)))ᴴ
  let v := LC.final P (LC.boxA2 S p 0 H₀ Y₀ θ_h) (LC.boxB2 S θ_h) ψ
  rw [MsecondOp_eq_pauli_sum P oL rL hoL hrL des HP.a (cs.lam / HP.β) Pout,
    Matrix.mul_sum, Matrix.sum_mulVec]
  refine (sqrt_sum_normSq_sum_le (Finset.univ.erase (0 : LC.PIdx k)) _).trans ?_
  have hterm : ∀ H ∈ Finset.univ.erase (0 : LC.PIdx k),
      Real.sqrt (∑ ω, ‖((Pout * (ℛ.op1 .out (LC.pauli H) *
          liftRE P (coeffSecond P rL hrL des HP.a (cs.lam / HP.β) H))) *ᵥ (Uout *ᵥ v)) ω‖ ^ 2) ≤
      (2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b / (4 : ℝ) ^ k := fun H _ => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      (outRefOp_unitary_comm_liftRE P U (coeffSecond P rL hrL des HP.a (cs.lam / HP.β) H)).eq,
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
          (liftRE P (coeffSecond P rL hrL des HP.a (cs.lam / HP.β) H) *ᵥ v)) ω‖ ^ 2 ≤
        ∑ ω, ‖(liftRE P (coeffSecond P rL hrL des HP.a (cs.lam / HP.β) H) *ᵥ v) ω‖ ^ 2 :=
      (sum_normSq_mulVec_le_local (Pout * (ℛ.op1 .out (LC.pauli H) * Uout))
        (liftRE P (coeffSecond P rL hrL des HP.a (cs.lam / HP.β) H) *ᵥ v)).trans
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

/-- **`L²` `[H23]` bound for order `first`** (consumer bridge for `LAppLemma10` with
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
        ‖(MfirstOp P oL rL hoL hrL des HP.a (cs.lam / HP.β)
            (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0) *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U θ_h ⊗ₖ (1 : CMatrix R)))ᴴ *ᵥ
            LC.final P (LC.boxA2 S p 0 H₀ Y₀ θ_h) (LC.boxB2 S θ_h) ψ)) ω‖ ^ 2 ∂(LC.haar2 k)) ≤
      (16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b := by
  let B : ℝ := (16 * (10 : ℝ) ^ 8 / Real.sqrt cs.lam) * HP.b
  have hB0 : 0 ≤ B := by have := cs.lam_pos; have := HP.b_pos; positivity
  let f : LC.Theta2 k → ℝ := fun θ_h => ∑ ω,
    ‖(MfirstOp P oL rL hoL hrL des HP.a (cs.lam / HP.β)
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

/-- **`L²` `[H23]` bound for order `second`** (consumer bridge for `LAppLemma10` with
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
        ‖(MsecondOp P oL rL hoL hrL des HP.a (cs.lam / HP.β)
            (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0) *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U θ_h ⊗ₖ (1 : CMatrix R)))ᴴ *ᵥ
            LC.final P (LC.boxA2 S p 0 H₀ Y₀ θ_h) (LC.boxB2 S θ_h) ψ)) ω‖ ^ 2 ∂(LC.haar2 k)) ≤
      (2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b := by
  let B : ℝ := (2 * (10 : ℝ) ^ 8 / cs.lam) * HP.b
  have hB0 : 0 ≤ B := by have := cs.lam_pos; have := HP.b_pos; positivity
  let f : LC.Theta2 k → ℝ := fun θ_h => ∑ ω,
    ‖(MsecondOp P oL rL hoL hrL des HP.a (cs.lam / HP.β)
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

/-- **`output_norm`** (plan §5.4, `[H23]`): unified `L²` output norm bound for both orders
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
      MsecondOp P oL rL hoL hrL des HP.a (cs.lam / HP.β)
        (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) P0)
    else
      MfirstOp P oL rL hoL hrL des HP.a (cs.lam / HP.β)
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

end Indefinite.LApp
