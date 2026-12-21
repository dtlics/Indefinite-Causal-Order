import Indefinite.LAppSignedFA

/-!
# The signed sum `F_t` and `eq:costtwo` for `F_t` (`LAppSignedF`, `[H21]` F part)

Second part of the Tier C module `LAppSignedF` (claim `[H21]` F part, `eq:costtwo`).  Imports and
re-exports `Indefinite.LAppSignedFA` (containing `ptrY`, `bellExt`, `rankOne_polarize`, `FtCfg`,
`FtSample`, `FYCfg`, `FYSample`, `FYExt`, `GExt`, `signedFTestMat`, `BSlotData`, `genDevLaw`,
`genRecHistory`, `genRecFinal`, `genRecordLaw`, `gen_bad_mass_le_exp`, `F_extend`, `F_resolution`,
`F_resolution_le_net`, and `signedBellSum_sq_le_pointwise`).  Consumers (`LAppOutputNorms`,
`LAppDerivUV`) import only this file.

**Paper.**  Appendix E (`sections/sampling.tex`), subsection `app:signed` ("Two signed sums of
Bell tests", lines 305–415):
* Polarize `|j⟩⟨z̄|` into four rank-one tests `T_q = ∑_s 2 x_s o_s J_s(R) R_s |q⟩⟨q|_{v_s} R_s`.
* Select the outcome `|q⟩⟨q|` on filtered `v_s` (together with `C_s^u / 2` on `u_s` and a coin
  `p_s = c_s (av C_s^v)⁻² / cF` absorbing the bounded scalars) and use `u_s` as the signed wire
  split by the ordinary sign `f : Fin 2`.
* For the Bell piece `T_q^{(1)}`, passing a direction `w'` on `u_s` requires a joint test
  `|w'⟩⟨w'| ⊗ |q⟩⟨q|` at `A`, so `r = b` suffices by `LAppCountsDir.joint_density_count_le` and
  `joint_density_budget_le`.  `eq:signed` (`signedBellSum_sq_le_pointwise`) gives `O(K √(b / n))`.
* For the identity subtraction `T_q^{(2)}`, the same device gives a signed count divided by `N`,
  centered by `LAppRecord.pairState_A`, with unconditional variance `≤ 2 m` and Freedman tail
  `2 exp(-12 u n)` at deviation `12 u √(m n)` (since `√(m n) / N = √(b / n)`).
* Maximize only the bounded part over the outer `1/4`-net `sphereNet (TC.Dat k)` and integrate the
  nonnegative excess terms over `g` (FL13), absorbing `|𝒩| ≤ e^{5n}` with `u₀ = 12` (`5 - 6 = -1`).
* Combine with `F_extend` (`[H21]` (6), FL17), `F_resolution_le_net` (`[H21]` (7)–(8), FL36), and
  `gen_bad_mass_le_exp` (`K = 40`) to obtain `∑_t ‖F_t ξ(t)‖₂² ≤ (10¹⁶ / λ) b²`, including for
  arbitrary box-`B` supply states (`BSlotData`).

**Plan.**  Tier C outline Part 5.8 (row `LAppSignedF`: imports `LAppSignedL`,
`LAppUncorrected`; consumer `LAppOutputNorms`); lower-bound appendix outline claim `[H21]` steps
(6)–(10), flags FL13, FL17, FL36, and §5.4 entry `LAppSignedF` (`F_extend`, `F_resolution`,
`costtwo_F`).

## Names (plan → Lean)

| plan | here / `LAppSignedFA` |
|---|---|
| `F_extend` (`[H21]` (6), FL17) | `F_extend` (`LAppSignedFA`) |
| `F_resolution` (`[H21]` (7)–(8), FL36) | `F_resolution`, `F_resolution_le_net` (`LAppSignedFA`) |
| rank-one test device (`[H21]` (9)) | `SignedFRec`, `SignedFDirRec`, `signedFDevice`, `signedFDirDevice`, `signedFOut`, `signedFDirOut` |
| `T_q = T_q^{(1)} - T_q^{(2)}` recovery | `signedFTest_eq_sum`, `signedFTest_bell_eq`, `signedFTest_id_eq` |
| `costtwo_F` (`[H21]` F part) | `costtwo_F_gen` (arbitrary `BSlotData`), `costtwo_F`, `costtwo_F_countLE`, `costtwo_F_prefix`, `costtwo_F_gen_prefix` |

## Conventions

* `cF = 75 / 16 = 3 * (25 / 16)` absorbs `c_s ≤ 3` (`LAppCalibrationA.c_le`) and
  `(avg Cv_s).re⁻¹ ^ 2 ≤ (5 / 4)² = 25 / 16` (for `lam ≤ 1 / 8`).  Together with the factor `16`
  from `(C_s^u / 2) ⊗ (C_s^v / 2)` and the factor `2` in `2 x_s`, the recovery factor is
  `32 * cF = 150`.
* In `signedFTest_eq_sum`, `P_ref := ℛ.op1 .ref 1` is kept explicitly so the recovery identity
  holds for every lawful lens `rL : TC.Lens R (TC.Dat k)` (even if `rL` is partial).
* `costtwo_F_gen` holds for any `bs : BSlotData P R rL hrL S p H Y θ` (`p ∈ [0, 1]`),
  `cs.lam ≤ 1 / 160`, and `P.L ≤ 2 * HP.m`; `costtwo_F` specializes it to `BSlotData.ofVB` for
  arbitrary isometric `VB`.
* Note `(10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2 ≤ (10 : ℝ) ^ 16 / cs.lam ^ 2 * HP.b ^ 2` since
  `0 < cs.lam ≤ 1`.
* All statements hold at edge cases `k = 0` (`calibScalar = 0`, `Ft = 0`), `P.L = 0`, and `t = 0`.

## Consumers

* `LAppOutputNorms` (`[H23]`): `FtSample`, `FtCfg`, `FtCfg_dependsBefore`,
  `commute_ordSideOp_FtSample`, `commute_op1_slotIn_FtSample`, `norm_FtCfg_le`,
  `costtwo_F`, `costtwo_F_countLE`, `costtwo_F_prefix` (plus `LAppSignedL` re-exports).
* `LAppDerivUV` (`[H27]`): `BSlotData`, `BSlotData.ofVB`, `genRecHistory`, `genRecFinal`,
  `genRecordLaw`, `costtwo_F_gen`, `costtwo_F_gen_prefix`.

## Proof routes

* `signedFProb_mem_Icc`: `0 ≤ ci` (`ci_nonneg`), `ci ≤ 3` (`c_le`), and `(avg Cv).re⁻¹ ^ 2 ≤ 25/16`
  (`avg_Ci_ge`, `lam ≤ 1/8`).
* `signedFStepKraus_fiber_complete`, `sum_normSq_signedFOut_fiber`: mirror
  `LAppSignedL.signedLStepKraus_fiber_complete` and `sum_normSq_signedLOut_fiber`, using
  `0 ≤ M ≤ 1` from `norm_Cu_le`, `norm_Ci_le`, `vecMulVec q (star q) ≤ 1`, and `signedFProb_mem_Icc`.
* `signedFTest_bell_eq`, `signedFTest_id_eq`, `signedFTest_eq_sum`: expand the difference of
  `Ssum ℛ .ref` (resp. `card`) over `signedFPosAddrs` and `signedFNegAddrs`, sum all `j ≠ s` to
  `1`, apply `envRegOp_ordPairOp_liftList_eq` on both `.uA` and `.v`, `ordSignProj_sub`, and
  `150 * (ps / 16) = 2 * ci * (avg Cv).re⁻¹ ^ 2`; for `signedFTest_eq_sum`, combine with
  `Ji_eq` (`sampleJ_eq ℛ`, `op2_one`) and note `P_ref` commutes with `signedFOut`.
* `regCountProj_signedFOut_eq_sum_signedFDirOut`: mirror
  `LAppSignedL.regCountProj_signedLOut_eq_sum_signedLDirOut` on `listAddr .uA` (all slots have
  `pat s = false`).
* `signedFDir_sign_balanced`, `signedFDir_diff_condExp_zero`, `signedF_sign_balanced`,
  `signedF_diff_condExp_zero`: `genDevLaw_prefixMass_succ`, `bs.hA_slot`, and `LAppRecord.pairState_A`.
* `signedFDir_hit_prob_le`: `signedFProb ≤ 1`, `regKraus_none`, and `LAppCountsDir.joint_state_bound`
  with `M = vecMulVec w (star w) ⊗ₖ vecMulVec q (star q)` (`partialTraceB M = P_w`,
  `partialTraceA M = P_q`).
* `signedFDir_count_le`, `signedFDir_diff_le`: `LAppCountsDirA.count_tail_of_le_two` and
  `pred_budget_tail_of_le_two` at `u' = 612 * u` (since `HP.n_le_b` implies `exp(-6 u b) ≤ exp(-6 u n)`),
  plus `LAppFreedman.freedman_final_of_le` (`R = 1`, `σ² = (1/λ + 306) u b`, `δ² / (2 (σ² + δ/3)) ≥ 32 u n ≥ 6 u n`).
* `signedF_diff_le`: `LAppFreedman.freedman_final_of_le` (`R = 1`, `σ² = 2 m`, `δ = 12 u √(m n)`):
  since `n ≤ m`, `δ² / (2 (σ² + δ/3)) ≥ 144 u² m n / (12 u m) = 12 u n`.
* `signedFTest_sq_le_pointwise`: split `signedFTestMat = T₁ - T₂` via `signedFTest_eq_sum`, apply
  Cauchy–Schwarz (`‖T₁ - T₂‖² ≤ 2 ‖T₁‖² + 2 ‖T₂‖²`), Cauchy–Schwarz over the complete Kraus family
  `signedFOut rs_A` (`150²`), `signedBellSum_sq_le_pointwise` (`r_scale = HP.b`, `c₁ = 1/λ + 306`,
  `u₀ = 12`) on `T₁`, and layer-cake splitting at `u = 1 + j` on `T₂`.
* `costtwo_F_gen` (`[H21]` (6)–(10)): sum `F_extend` over prefixes `r₀` and `t ∈ B`; apply
  `LAppUncorrected.undo_unsamp_sum` (`mask = P.pattern`) per `r`; split `∑ r` into `Good 40` and
  `(Good 40)ᶜ`.  On `(Good 40)ᶜ`, use `norm_FYExt_le` (`≤ 400 m`) and `gen_bad_mass_le_exp` (`K = 40`).
  On `Good 40`, apply `F_resolution_le_net` per `(r, rs)`, `FYExt_mulVec_kron`, `rankOne_polarize`,
  and `signedFTest_sq_le_pointwise`; maximize only the bounded term over `z ∈ sphereNet`, pull the
  nonnegative excess terms outside `sup'`, integrate over `g` (`lintegral_tsum`), collapse
  `unsampOut rs` back to `genRecFinal r` (disjoint `A` vs `B` slots), and apply `signedFDir_count_le`,
  `signedFDir_diff_le`, and `signedF_diff_le`.  Sum the numerical constants (total `< 10¹⁵ / λ < 10¹⁶ / λ`).
* `costtwo_F`, `costtwo_F_countLE`: instantiate `costtwo_F_gen` with `BSlotData.ofVB` and note
  `1 / λ ≤ 1 / λ²`.
* `costtwo_F_gen_prefix`, `costtwo_F_prefix`: combine `normSq_FtSample_prefix_eq` with `costtwo_F_gen`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix QIT MeasureTheory

namespace Indefinite.LApp

noncomputable section

/-! ### The rank-one test device for `T_q` (`[H21]` (9)) -/

section SignedFDevice

variable {k L : ℕ}

/-- Record of the `F_t` rank-one test device at one slot: sample outcome, discard, or survival
with ordinary sign bit `f : Fin 2`. -/
inductive SignedFRec (des : Design (TC.Dat k)) : Type
  | sampled (ku kv : Fin des.K)
  | discard
  | survive (f : Fin 2)
  deriving DecidableEq, Fintype

/-- Forget `SignedFRec` to the underlying sample record `SampleRec`. -/
def SignedFRec.sample {des : Design (TC.Dat k)} : SignedFRec des → SampleRec des
  | .sampled ku kv => some (ku, kv)
  | .discard => none
  | .survive _ => none

/-- Record augmenting `SignedFRec` with the single-register test `|w⟩⟨w|` on `u_s`. -/
inductive SignedFDirRec (des : Design (TC.Dat k)) : Type
  | sampled (ku kv : Fin des.K)
  | discard
  | survMiss (f : Fin 2)
  | survHit (f : Fin 2)
  deriving DecidableEq, Fintype

def SignedFDirRec.toSignedF {des : Design (TC.Dat k)} : SignedFDirRec des → SignedFRec des
  | .sampled ku kv => .sampled ku kv
  | .discard => .discard
  | .survMiss f => .survive f
  | .survHit f => .survive f

def SignedFDirRec.sample {des : Design (TC.Dat k)} (x : SignedFDirRec des) : SampleRec des :=
  x.toSignedF.sample

/-- Normalization constant `cF = 3 * (25 / 16) = 75 / 16` absorbing `c_s ≤ 3` and
`(avg Cv_s).re⁻¹ ^ 2 ≤ (5 / 4)² = 25 / 16` (for `lam ≤ 1 / 8`). -/
def cF : ℝ := 75 / 16

/-- Coin probability `p_s = c_s * (avg C_s^v)⁻² / cF ∈ [0, 1]`. -/
def signedFProb (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (s : Fin L) (r : SampleSeq L des) : ℝ :=
  ci des pat a s r * (avg (Cv des pat a s r)).re⁻¹ ^ 2 / cF

theorem signedFProb_mem_Icc (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k) (s : Fin L) (r : SampleSeq L des) :
    signedFProb des pat a s r ∈ Set.Icc (0 : ℝ) 1 := by
  have hci0 : 0 ≤ ci des pat a s r := ci_nonneg des pat a s r
  have hci3 : ci des pat a s r ≤ 3 := c_le des pat a ha hlam0 hlam8 hbd s r
  have havg : (1 + 2 * lam)⁻¹ ≤ (avg (Cv des pat a s r)).re :=
    avg_Ci_ge des pat a ha hlam0 hbd .v s r
  have havg_pos : 0 < (avg (Cv des pat a s r)).re := lt_of_lt_of_le (by positivity) havg
  have hinv_le : (avg (Cv des pat a s r)).re⁻¹ ≤ 5 / 4 := by
    have h1 : (avg (Cv des pat a s r)).re⁻¹ ≤ 1 + 2 * lam := by
      rw [inv_le_iff_one_le_mul₀ havg_pos]
      have := mul_le_mul_of_nonneg_right havg (by linarith : 0 ≤ 1 + 2 * lam)
      rw [inv_mul_cancel₀ (by linarith : 1 + 2 * lam ≠ 0)] at this
      linarith
    linarith
  have hinv_nn : 0 ≤ (avg (Cv des pat a s r)).re⁻¹ := inv_nonneg.2 havg_pos.le
  have hinv_sq : (avg (Cv des pat a s r)).re⁻¹ ^ 2 ≤ 25 / 16 := by nlinarith
  refine ⟨?_, ?_⟩
  · unfold signedFProb cF; positivity
  · unfold signedFProb cF
    rw [div_le_one (by norm_num : (0 : ℝ) < 75 / 16)]
    nlinarith

private theorem sq_le_four_one_of_norm_le_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : CMatrix ι} (hC : C.PosSemidef) (hn : ‖C‖ ≤ 2) :
    C * C ≤ ((4 : ℝ) : ℂ) • (1 : CMatrix ι) := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((show (((4 : ℝ) : ℂ) • (1 : CMatrix ι)).IsHermitian by
        simp [Matrix.IsHermitian]).sub
      (by simpa [hC.isHermitian.eq] using (Matrix.posSemidef_conjTranspose_mul_self C).isHermitian))
    fun v => ?_
  have hnorm : ∑ i, ‖(C *ᵥ v) i‖ ^ 2 ≤ 4 * ∑ i, ‖v i‖ ^ 2 := by
    have h := TC.sum_norm_sq_mulVec_le C v
    exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg C])
      (Finset.sum_nonneg fun i _ => sq_nonneg ‖v i‖))
  have hcc : star v ⬝ᵥ ((C * C) *ᵥ v) = ((∑ i, ‖(C *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
    have : star v ⬝ᵥ ((C * C) *ᵥ v) = star (C *ᵥ v) ⬝ᵥ (C *ᵥ v) := by
      rw [Matrix.star_mulVec, hC.isHermitian.eq, Matrix.dotProduct_mulVec,
        ← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
    rw [this]; simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
  have hv : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, hv, hcc, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.zero_le_real]
  linarith

private theorem vecMulVec_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℂ} (hq : star q ⬝ᵥ q = 1) :
    Matrix.vecMulVec q (star q) ≤ (1 : CMatrix ι) := by
  have hP := Matrix.posSemidef_vecMulVec_self_star q
  have hsq : Matrix.vecMulVec q (star q) * Matrix.vecMulVec q (star q) =
      Matrix.vecMulVec q (star q) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hq, one_smul]
  rw [Matrix.le_iff]
  have hsub : (1 - Matrix.vecMulVec q (star q))ᴴ * (1 - Matrix.vecMulVec q (star q)) =
      1 - Matrix.vecMulVec q (star q) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.isHermitian.eq,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.one_mul, hsq]
    abel
  rw [← hsub]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem kronecker_posSemidef {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {A : CMatrix ι₁} {B : CMatrix ι₂}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  let SA := cfc Real.sqrt A
  let SB := cfc Real.sqrt B
  have hSA : SAᴴ * SA = A := by rw [(TC.cfc_sqrt_posSemidef A).isHermitian.eq, TC.cfc_sqrt_mul_self hA]
  have hSB : SBᴴ * SB = B := by rw [(TC.cfc_sqrt_posSemidef B).isHermitian.eq, TC.cfc_sqrt_mul_self hB]
  rw [← hSA, ← hSB, Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem signedFM_posSemidef_and_le_one (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k) {q : TC.Dat k → ℂ} (hq : star q ⬝ᵥ q = 1)
    (s : Fin L) (r : SampleSeq L des) :
    let ps := signedFProb des pat a s r
    let M : CMatrix (TC.Dat k × TC.Dat k) :=
      ((ps / 16 : ℝ) : ℂ) •
        ((Cu des pat a s r * Cu des pat a s r) ⊗ₖ
          (Cv des pat a s r * Matrix.vecMulVec q (star q) * Cv des pat a s r))
    M.PosSemidef ∧ M ≤ 1 := by
  intro ps M
  have ⟨hps0, hps1⟩ := signedFProb_mem_Icc des pat a ha hlam0 hlam8 hbd s r
  have hCu := Cu_posDef des pat a s r
  have hCv := Cv_posDef des pat a s r
  have hZ := Matrix.posSemidef_vecMulVec_self_star q
  have hA_psd : (Cu des pat a s r * Cu des pat a s r).PosSemidef := by
    rw [show Cu des pat a s r * Cu des pat a s r = (Cu des pat a s r)ᴴ * Cu des pat a s r by
      rw [hCu.posSemidef.isHermitian.eq]]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hB_psd : (Cv des pat a s r * Matrix.vecMulVec q (star q) * Cv des pat a s r).PosSemidef := by
    have := hZ.conjTranspose_mul_mul_same (Cv des pat a s r)
    rwa [hCv.posSemidef.isHermitian.eq] at this
  have hA4 : Cu des pat a s r * Cu des pat a s r ≤ ((4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) :=
    sq_le_four_one_of_norm_le_two hCu.posSemidef (norm_Cu_le des pat a s r)
  have hB4 : Cv des pat a s r * Matrix.vecMulVec q (star q) * Cv des pat a s r ≤
      ((4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
    have h1 : Cv des pat a s r * Matrix.vecMulVec q (star q) * Cv des pat a s r ≤
        Cv des pat a s r * (1 : CMatrix (TC.Dat k)) * Cv des pat a s r := by
      have hsub := Matrix.le_iff.1 (vecMulVec_le_one hq)
      have := hsub.conjTranspose_mul_mul_same (Cv des pat a s r)
      rw [hCv.posSemidef.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul] at this
      exact Matrix.le_iff.2 this
    rw [Matrix.mul_one] at h1
    exact h1.trans (sq_le_four_one_of_norm_le_two hCv.posSemidef (norm_Ci_le des pat a .v s r))
  refine ⟨(kronecker_posSemidef hA_psd hB_psd).smul (Complex.zero_le_real.2 (by linarith)), ?_⟩
  have hK16 : (Cu des pat a s r * Cu des pat a s r) ⊗ₖ
        (Cv des pat a s r * Matrix.vecMulVec q (star q) * Cv des pat a s r) ≤
      ((16 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k × TC.Dat k)) := by
    rw [Matrix.le_iff]
    have hid : ((16 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k × TC.Dat k)) -
        (Cu des pat a s r * Cu des pat a s r) ⊗ₖ
          (Cv des pat a s r * Matrix.vecMulVec q (star q) * Cv des pat a s r) =
        (((4 : ℝ) : ℂ) • 1 - Cu des pat a s r * Cu des pat a s r) ⊗ₖ (((4 : ℝ) : ℂ) • 1) +
        (Cu des pat a s r * Cu des pat a s r) ⊗ₖ
          (((4 : ℝ) : ℂ) • 1 - Cv des pat a s r * Matrix.vecMulVec q (star q) * Cv des pat a s r) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj] <;> ring
    rw [hid]
    exact (kronecker_posSemidef (Matrix.le_iff.1 hA4)
        (Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by norm_num)))).add
      (kronecker_posSemidef hA_psd (Matrix.le_iff.1 hB4))
  have hsm := QIT.cMatrix_ofReal_smul_le_smul (show 0 ≤ ps / 16 by linarith) hK16
  refine hsm.trans ?_
  rw [smul_smul, ← Complex.ofReal_mul, Matrix.le_iff]
  have hid : (1 : CMatrix (TC.Dat k × TC.Dat k)) -
      ((ps / 16 * 16 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k × TC.Dat k)) =
      ((1 - ps : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k × TC.Dat k)) := by
    rw [show ps / 16 * 16 = ps by ring, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  rw [hid]
  exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by linarith))

/-- Step Kraus operator of the rank-one test device `T_q` on filtered slot `s`. -/
def signedFStepKraus (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (q : TC.Dat k → ℂ) (s : Fin L) (r : SampleSeq L des) :
    SignedFRec des → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))
  | .sampled _ _ => 1
  | .discard =>
    if pat s = false then
      (1 - ordPairOp false 1) +
        ordPairOp false (cfc Real.sqrt (1 - ((signedFProb des pat a s r / 16 : ℝ) : ℂ) •
          ((Cu des pat a s r * Cu des pat a s r) ⊗ₖ
            (Cv des pat a s r * Matrix.vecMulVec q (star q) * Cv des pat a s r))))
    else 1
  | .survive f =>
    if pat s = false then
      ordSignProj k false f *
        ordPairOp false (((Real.sqrt (signedFProb des pat a s r) / 4 : ℝ) : ℂ) •
          (Cu des pat a s r ⊗ₖ (Matrix.vecMulVec q (star q) * Cv des pat a s r)))
    else 0

private theorem signedFStepKraus_survive_conjTranspose_mul (des : Design (TC.Dat k))
    (pat : Fin L → Bool) (a : ℝ) {q : TC.Dat k → ℂ} (hq : star q ⬝ᵥ q = 1)
    (s : Fin L) (r : SampleSeq L des) (f : Fin 2) (hpat : pat s = false) :
    let ps := signedFProb des pat a s r
    (signedFStepKraus des pat a q s r (.survive f))ᴴ *
        signedFStepKraus des pat a q s r (.survive f) =
      ordSignProj k false f *
        ordPairOp false (((ps / 16 : ℝ) : ℂ) •
          ((Cu des pat a s r * Cu des pat a s r) ⊗ₖ
            (Cv des pat a s r * Matrix.vecMulVec q (star q) * Cv des pat a s r))) := by
  intro ps
  have hCu := (Cu_posDef des pat a s r).posSemidef.isHermitian.eq
  have hCv := (Cv_posDef des pat a s r).posSemidef.isHermitian.eq
  have hZ := (Matrix.posSemidef_vecMulVec_self_star q).isHermitian.eq
  have hZ2 : Matrix.vecMulVec q (star q) * Matrix.vecMulVec q (star q) =
      Matrix.vecMulVec q (star q) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hq, one_smul]
  have hps0 : 0 ≤ ps := div_nonneg (mul_nonneg (ci_nonneg des pat a s r) (sq_nonneg _))
    (by unfold cF; norm_num)
  simp only [signedFStepKraus, hpat, ite_true, Matrix.conjTranspose_mul,
    (ordSignProj_isHermitian k false f).eq, ordPairOp_conjTranspose, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_kronecker, hCu, hCv, hZ]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ordSignProj k false f),
    ordSignProj_mul_ordSignProj, if_pos rfl, ← Matrix.mul_assoc,
    (commute_ordSignProj_ordPairOp false false f _).symm.eq,
    Matrix.mul_assoc, ← ordPairOp_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Matrix.mul_kronecker_mul, ← Complex.ofReal_mul]
  have hsq : Real.sqrt ps / 4 * (Real.sqrt ps / 4) = ps / 16 := by
    have := Real.mul_self_sqrt hps0; nlinarith
  rw [hsq]
  congr 2; congr 1; congr 1
  calc Cv des pat a s r * Matrix.vecMulVec q (star q) *
          (Matrix.vecMulVec q (star q) * Cv des pat a s r)
      = Cv des pat a s r * (Matrix.vecMulVec q (star q) * Matrix.vecMulVec q (star q)) *
          Cv des pat a s r := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hZ2]

theorem signedFStepKraus_fiber_complete (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {q : TC.Dat k → ℂ} (hq : star q ⬝ᵥ q = 1) (s : Fin L) (r : SampleSeq L des) :
    ∑ x ∈ Finset.univ.filter (fun x : SignedFRec des => x.sample = r s),
        (signedFStepKraus des pat a q s r x)ᴴ * signedFStepKraus des pat a q s r x = 1 := by
  cases hrs : r s with
  | some p =>
    rcases p with ⟨ku, kv⟩
    have hf : Finset.univ.filter (fun x : SignedFRec des => x.sample = some (ku, kv)) =
        {.sampled ku kv} := by
      ext x; cases x <;> simp [SignedFRec.sample]
    rw [hf, Finset.sum_singleton]; simp [signedFStepKraus]
  | none =>
    have hf : Finset.univ.filter (fun x : SignedFRec des => x.sample = none) =
        {.discard, .survive 0, .survive 1} := by
      ext x; cases x with
      | sampled ku kv => simp [SignedFRec.sample]
      | discard => simp [SignedFRec.sample]
      | survive f => fin_cases f <;> simp [SignedFRec.sample]
    rw [hf]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    cases hpat : pat s
    · have ⟨_, hM1⟩ := signedFM_posSemidef_and_le_one des pat a ha hlam0 hlam8 hbd hq s r
      set ps := signedFProb des pat a s r
      set M : CMatrix (TC.Dat k × TC.Dat k) :=
        ((ps / 16 : ℝ) : ℂ) •
          ((Cu des pat a s r * Cu des pat a s r) ⊗ₖ
            (Cv des pat a s r * Matrix.vecMulVec q (star q) * Cv des pat a s r))
      have h1M : ((1 : CMatrix (TC.Dat k × TC.Dat k)) - M).PosSemidef := Matrix.le_iff.1 hM1
      rw [signedFStepKraus_survive_conjTranspose_mul des pat a hq s r 0 hpat,
        signedFStepKraus_survive_conjTranspose_mul des pat a hq s r 1 hpat,
        ← add_mul, ordSignProj_add, ← ordPairOp_mul, Matrix.one_mul]
      have hdisc : (signedFStepKraus des pat a q s r .discard)ᴴ *
          signedFStepKraus des pat a q s r .discard = 1 - ordPairOp false M := by
        simp only [signedFStepKraus, hpat, ite_true, Matrix.conjTranspose_add,
          Matrix.conjTranspose_sub, Matrix.conjTranspose_one, ordPairOp_conjTranspose,
          (TC.cfc_sqrt_posSemidef _).isHermitian.eq, (ordPairOp_one_isHermitian false).eq]
        set S := cfc Real.sqrt (1 - M)
        have hS2 : S * S = 1 - M := TC.cfc_sqrt_mul_self h1M
        have hO1 : ordPairOp (k := k) false (1 : CMatrix (TC.Dat k × TC.Dat k)) *
            ordPairOp false S = ordPairOp false S := by rw [← ordPairOp_mul, Matrix.one_mul]
        have hO2 : ordPairOp (k := k) false S *
            ordPairOp false (1 : CMatrix (TC.Dat k × TC.Dat k)) = ordPairOp false S := by
          rw [← ordPairOp_mul, Matrix.mul_one]
        have hO11 : ordPairOp (k := k) false (1 : CMatrix (TC.Dat k × TC.Dat k)) *
            ordPairOp false (1 : CMatrix (TC.Dat k × TC.Dat k)) =
            ordPairOp false (1 : CMatrix (TC.Dat k × TC.Dat k)) := by
          rw [← ordPairOp_mul, Matrix.one_mul]
        have hSS : ordPairOp (k := k) false S * ordPairOp false S = ordPairOp false (1 - M) := by
          rw [← ordPairOp_mul, hS2]
        have hcalc : ((1 - ordPairOp (k := k) false 1) + ordPairOp false S) *
            ((1 - ordPairOp false 1) + ordPairOp false S) = 1 - ordPairOp false M := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.one_mul, Matrix.mul_one, hO1, hO2, hO11, hSS, ordPairOp_sub]
          abel
        exact hcalc
      rw [hdisc]
      abel
    · simp [signedFStepKraus, hpat]

/-- Full Kraus operator of `sampleDevice` followed by `signedFStepKraus`. -/
def signedFKraus (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (q : TC.Dat k → ℂ) (s : Fin L) (r : Fin L → SignedFRec des) (x : SignedFRec des) :
    CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  signedFStepKraus des pat a q s (fun j => (r j).sample) x * regKraus des x.sample

/-- **The signed `F_t` rank-one test device** (`[H21]` (9)). -/
def signedFDevice (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {q : TC.Dat k → ℂ} (hq : star q ⬝ᵥ q = 1) :
    RecDevice L (LC.Lab2 k ⊕ LC.Lab2 k) (fun _ => SignedFRec des) where
  kraus := signedFKraus des pat a q
  adapted s r r' h := by
    funext x
    simp only [signedFKraus]
    have hsub : ∀ j : Fin L, j < s → (r j).sample = (r' j).sample := fun j hj => by rw [h j hj]
    have hCu := Cu_dependsBefore des pat a s (fun j => (r j).sample) (fun j => (r' j).sample) hsub
    have hCv := Cv_dependsBefore des pat a s (fun j => (r j).sample) (fun j => (r' j).sample) hsub
    have hci := ci_dependsBefore des pat a s (fun j => (r j).sample) (fun j => (r' j).sample) hsub
    have hps : signedFProb des pat a s (fun j => (r j).sample) =
        signedFProb des pat a s (fun j => (r' j).sample) := by
      simp only [signedFProb, hci, hCv]
    cases x <;> simp only [signedFStepKraus, hCu, hCv, hps]
  complete s r := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := SignedFRec.sample) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    calc ∑ y : SampleRec des, ∑ x ∈ Finset.univ.filter (fun x : SignedFRec des => x.sample = y),
            (signedFKraus des pat a q s r x)ᴴ * signedFKraus des pat a q s r x
        = ∑ y : SampleRec des, (regKraus des y)ᴴ *
            (∑ x ∈ Finset.univ.filter (fun x : SignedFRec des => x.sample = y),
              (signedFStepKraus des pat a q s (fun j => (r j).sample) x)ᴴ *
                signedFStepKraus des pat a q s (fun j => (r j).sample) x) *
            regKraus des y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxy : x.sample = y := (Finset.mem_filter.1 hx).2
          simp only [signedFKraus, hxy, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = ∑ y : SampleRec des, (regKraus des y)ᴴ * regKraus des y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          have h := signedFStepKraus_fiber_complete des pat a ha hlam0 hlam8 hbd hq s
            (Function.update (fun j => (r j).sample) s y)
          rw [Function.update_self] at h
          have hCu := Cu_dependsBefore des pat a s (Function.update (fun j => (r j).sample) s y)
            (fun j => (r j).sample) (fun j hj => by rw [Function.update_of_ne (ne_of_lt hj)])
          have hCv := Cv_dependsBefore des pat a s (Function.update (fun j => (r j).sample) s y)
            (fun j => (r j).sample) (fun j hj => by rw [Function.update_of_ne (ne_of_lt hj)])
          have hci := ci_dependsBefore des pat a s (Function.update (fun j => (r j).sample) s y)
            (fun j => (r j).sample) (fun j hj => by rw [Function.update_of_ne (ne_of_lt hj)])
          have hps : signedFProb des pat a s (Function.update (fun j => (r j).sample) s y) =
              signedFProb des pat a s (fun j => (r j).sample) := by
            simp only [signedFProb, hci, hCv]
          have h' : ∑ x ∈ Finset.univ.filter (fun x : SignedFRec des => x.sample = y),
              (signedFStepKraus des pat a q s (fun j => (r j).sample) x)ᴴ *
                signedFStepKraus des pat a q s (fun j => (r j).sample) x = 1 := by
            refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h
            cases x <;> simp only [signedFStepKraus, hCu, hCv, hps]
          rw [h', Matrix.mul_one]
      _ = 1 := regKraus_complete des
  nonempty := fun _ => ⟨.discard⟩

/-- Step Kraus operator of the binary test `|w⟩⟨w|` on `u_s` (acting after `signedFDevice`). -/
def signedFDirStepKraus (des : Design (TC.Dat k)) (w : TC.Dat k → ℂ) :
    SignedFDirRec des → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))
  | .sampled _ _ => 1
  | .discard => 1
  | .survMiss _ =>
      ordPairOp false (liftList .uA ((1 : CMatrix (TC.Dat k)) - Matrix.vecMulVec w (star w)))
  | .survHit _ =>
      ordPairOp false (liftList .uA (Matrix.vecMulVec w (star w)))

/-- Full Kraus operator of `signedFDevice` followed by `|w⟩⟨w|` on `u_s`. -/
def signedFDirKraus (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (q w : TC.Dat k → ℂ) (s : Fin L) (r : Fin L → SignedFDirRec des) (x : SignedFDirRec des) :
    CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  signedFDirStepKraus des w x *
    signedFKraus des pat a q s (fun j => (r j).toSignedF) x.toSignedF

/-- **The signed `F_t` directional-test device** (adds `|w⟩⟨w|` on `u_s` to `signedFDevice`). -/
def signedFDirDevice (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {q w : TC.Dat k → ℂ} (hq : star q ⬝ᵥ q = 1) (hw : star w ⬝ᵥ w = 1) :
    RecDevice L (LC.Lab2 k ⊕ LC.Lab2 k) (fun _ => SignedFDirRec des) where
  kraus := signedFDirKraus des pat a q w
  adapted s r r' h := by
    funext x
    simp only [signedFDirKraus]
    exact congrArg (signedFDirStepKraus des w x * ·) <|
      congrFun ((signedFDevice des pat a ha hlam0 hlam8 hbd hq).adapted s
        (fun j => (r j).toSignedF) (fun j => (r' j).toSignedF) fun j hj => by
          dsimp only; rw [h j hj]) x.toSignedF
  complete s r := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := SignedFDirRec.toSignedF) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    have hdir : ∀ y : SignedFRec des,
        ∑ x ∈ Finset.univ.filter (fun x : SignedFDirRec des => x.toSignedF = y),
          (signedFDirStepKraus des w x)ᴴ * signedFDirStepKraus des w x =
        match y with | .survive _ => ordPairOp false 1 | _ => 1 := by
      intro y
      cases y with
      | sampled ku kv =>
        have hf : Finset.univ.filter (fun x : SignedFDirRec des => x.toSignedF = .sampled ku kv) =
            {.sampled ku kv} := by ext x; cases x <;> simp [SignedFDirRec.toSignedF]
        rw [hf, Finset.sum_singleton]; simp [signedFDirStepKraus]
      | discard =>
        have hf : Finset.univ.filter (fun x : SignedFDirRec des => x.toSignedF = .discard) =
            {.discard} := by ext x; cases x <;> simp [SignedFDirRec.toSignedF]
        rw [hf, Finset.sum_singleton]; simp [signedFDirStepKraus]
      | survive f =>
        have hf : Finset.univ.filter (fun x : SignedFDirRec des => x.toSignedF = .survive f) =
            {.survMiss f, .survHit f} := by
          ext x; cases x <;> simp [SignedFDirRec.toSignedF]
        rw [hf, Finset.sum_insert (by simp), Finset.sum_singleton]
        have hP := (Matrix.posSemidef_vecMulVec_self_star w).isHermitian.eq
        have hP2 : Matrix.vecMulVec w (star w) * Matrix.vecMulVec w (star w) =
            Matrix.vecMulVec w (star w) := by rw [Matrix.vecMulVec_mul_vecMulVec, hw, one_smul]
        simp only [signedFDirStepKraus, ordPairOp_conjTranspose, liftList_conjTranspose,
          Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP, ← ordPairOp_mul, ← liftList_mul,
          ← ordPairOp_add, ← liftList_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
          Matrix.mul_one, hP2]
        rw [show (1 : CMatrix (TC.Dat k)) - Matrix.vecMulVec w (star w) -
            (Matrix.vecMulVec w (star w) - Matrix.vecMulVec w (star w)) +
            Matrix.vecMulVec w (star w) = 1 by abel, liftList_one]
    calc ∑ y : SignedFRec des,
            ∑ x ∈ Finset.univ.filter (fun x : SignedFDirRec des => x.toSignedF = y),
              (signedFDirKraus des pat a q w s r x)ᴴ * signedFDirKraus des pat a q w s r x
        = ∑ y : SignedFRec des,
            (signedFKraus des pat a q s (fun j => (r j).toSignedF) y)ᴴ *
              (∑ x ∈ Finset.univ.filter (fun x : SignedFDirRec des => x.toSignedF = y),
                (signedFDirStepKraus des w x)ᴴ * signedFDirStepKraus des w x) *
              signedFKraus des pat a q s (fun j => (r j).toSignedF) y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxy : x.toSignedF = y := (Finset.mem_filter.1 hx).2
          simp only [signedFDirKraus, hxy, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = ∑ y : SignedFRec des,
            (signedFKraus des pat a q s (fun j => (r j).toSignedF) y)ᴴ *
              signedFKraus des pat a q s (fun j => (r j).toSignedF) y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hdir y]
          cases y with
          | sampled _ _ => simp
          | discard => simp
          | survive f =>
            simp only [signedFKraus, signedFStepKraus]
            cases hpat : pat s
            · simp only [hpat, ite_true]
              have hOK : ordPairOp (k := k) false (1 : CMatrix (TC.Dat k × TC.Dat k)) *
                  (ordSignProj k false f *
                    ordPairOp false (((Real.sqrt (signedFProb des pat a s (fun j => (r j).toSignedF.sample)) / 4 : ℝ) : ℂ) •
                      (Cu des pat a s (fun j => (r j).toSignedF.sample) ⊗ₖ
                        (Matrix.vecMulVec q (star q) * Cv des pat a s (fun j => (r j).toSignedF.sample)))) *
                    regKraus des (SignedFRec.survive f).sample) =
                  ordSignProj k false f *
                    ordPairOp false (((Real.sqrt (signedFProb des pat a s (fun j => (r j).toSignedF.sample)) / 4 : ℝ) : ℂ) •
                      (Cu des pat a s (fun j => (r j).toSignedF.sample) ⊗ₖ
                        (Matrix.vecMulVec q (star q) * Cv des pat a s (fun j => (r j).toSignedF.sample)))) *
                    regKraus des (SignedFRec.survive f).sample := by
                rw [← Matrix.mul_assoc (ordPairOp false 1), ← Matrix.mul_assoc (ordPairOp false 1),
                  (commute_ordSignProj_ordPairOp false false f 1).symm.eq,
                  Matrix.mul_assoc (ordSignProj k false f), ← ordPairOp_mul, Matrix.one_mul]
              rw [Matrix.mul_assoc _ (ordPairOp false 1), hOK]
            · simp [hpat]
      _ = 1 := (signedFDevice des pat a ha hlam0 hlam8 hbd hq).complete s (fun j => (r j).toSignedF)
  nonempty := fun _ => ⟨.discard⟩

theorem signedFDirDevice_refinesSample (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {q w : TC.Dat k → ℂ} (hq : star q ⬝ᵥ q = 1) (hw : star w ⬝ᵥ w = 1) :
    RefinesSample des (signedFDirDevice des pat a ha hlam0 hlam8 hbd hq hw)
      (fun _ x => x.sample) := by
  intro j r ku kv
  have hf : Finset.univ.filter (fun x : SignedFDirRec des => x.sample = some (ku, kv)) =
      {.sampled ku kv} := by
    ext x; cases x <;> simp [SignedFDirRec.sample, SignedFDirRec.toSignedF, SignedFRec.sample]
  rw [hf, Finset.sum_singleton]
  simp [signedFDirDevice, signedFDirKraus, signedFDirStepKraus, signedFKraus,
    signedFStepKraus, SignedFDirRec.toSignedF, SignedFRec.sample]

/-- Surviving slots with sign `f = 0` (`+1`). -/
def signedFPosSlots {des : Design (TC.Dat k)} (rs : Fin L → SignedFRec des) : Finset (Fin L) :=
  Finset.univ.filter fun s : Fin L => rs s = .survive 0

/-- Surviving slots with sign `f = 1` (`-1`). -/
def signedFNegSlots {des : Design (TC.Dat k)} (rs : Fin L → SignedFRec des) : Finset (Fin L) :=
  Finset.univ.filter fun s : Fin L => rs s = .survive 1

/-- Input register addresses `u_s` of positive surviving slots. -/
def signedFPosAddrs {des : Design (TC.Dat k)} (rs : Fin L → SignedFRec des) :
    Finset (TC.Addr L) :=
  (signedFPosSlots rs).image TC.Addr.slotIn

/-- Input register addresses `u_s` of negative surviving slots. -/
def signedFNegAddrs {des : Design (TC.Dat k)} (rs : Fin L → SignedFRec des) :
    Finset (TC.Addr L) :=
  (signedFNegSlots rs).image TC.Addr.slotIn

theorem disjoint_signedFAddrs {des : Design (TC.Dat k)} (rs : Fin L → SignedFRec des) :
    Disjoint (signedFPosAddrs rs) (signedFNegAddrs rs) := by
  rw [Finset.disjoint_left]
  simp only [signedFPosAddrs, signedFNegAddrs, signedFPosSlots, signedFNegSlots,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', hss⟩
  have hse : s' = s := TC.Addr.slotIn.inj hss
  subst hse
  rw [hs] at hs'
  cases hs'

/-- Positive hit count of a `SignedFDirRec` sequence. -/
def signedFHitPos {des : Design (TC.Dat k)} (rd : Fin L → SignedFDirRec des) : ℕ :=
  (Finset.univ.filter fun s : Fin L => rd s = .survHit 0).card

/-- Negative hit count of a `SignedFDirRec` sequence. -/
def signedFHitNeg {des : Design (TC.Dat k)} (rd : Fin L → SignedFDirRec des) : ℕ :=
  (Finset.univ.filter fun s : Fin L => rd s = .survHit 1).card

/-- Signed hit indicator `(-1)^f 1_{survHit f}` at slot `s` (for `T_q^{(1)}`). -/
def signedFHitDiff {des : Design (TC.Dat k)} (s : Fin L) (rd : Fin L → SignedFDirRec des) : ℝ :=
  match rd s with
  | .survHit f => LC.flowSign f
  | _ => 0

/-- Signed survivor indicator `(-1)^f 1_{survive f}` at slot `s` (for `T_q^{(2)}`). -/
def signedFSurvDiff {des : Design (TC.Dat k)} (s : Fin L) (rs : Fin L → SignedFRec des) : ℝ :=
  match rs s with
  | .survive f => LC.flowSign f
  | _ => 0

section OutAndRecovery

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]

/-- Joint measurement operator of `signedFStepKraus` on `LC.OmegaOut`. -/
def signedFOut (des : Design (TC.Dat k)) (a : ℝ) (q : TC.Dat k → ℂ)
    (rs : Fin P.L → SignedFRec des) : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
  envTensorOut P R fun s =>
    signedFStepKraus des P.pattern a q s (fun j => (rs j).sample) (rs s)

/-- Joint directional-test operator of `signedFDirStepKraus` on `LC.OmegaOut`. -/
def signedFDirOut (des : Design (TC.Dat k)) (w : TC.Dat k → ℂ)
    (rd : Fin P.L → SignedFDirRec des) : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
  envTensorOut P R fun s => signedFDirStepKraus des w (rd s)

private theorem envTensorOut_eq_prod {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (K : Fin P.L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    envTensorOut P R K =
      Finset.univ.noncommProd (fun s => envRegOp (X := Out × P.Junk) (R := R) s (K s))
        (fun i _ j _ hij => envRegOp_commute hij _ _) := by
  have h : ∀ (T : Finset (Fin P.L)),
      T.noncommProd (fun s => envRegOp (X := Out × P.Junk) (R := R) s (K s))
        (fun i _ j _ hij => envRegOp_commute hij _ _) =
      envTensorOut P R (fun s => if s ∈ T then K s else 1) := by
    intro T; classical
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.noncommProd_empty]
      ext ω' ω
      simp only [Matrix.one_apply, envTensorOut, Matrix.of_apply, Finset.notMem_empty, ite_false]
      by_cases h12 : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
      · rw [if_pos h12]
        by_cases he : ω'.2.2 = ω.2.2
        · rw [if_pos (Prod.ext h12.1 (Prod.ext h12.2 he)), he]; simp
        · obtain ⟨j, hj⟩ := Function.ne_iff.1 he
          rw [if_neg (fun h => he (congrArg (fun x => x.2.2) h))]
          exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Matrix.one_apply, hj])).symm
      · rw [if_neg h12, if_neg (fun h => h12 ⟨congrArg Prod.fst h, congrArg (fun x => x.2.1) h⟩)]
    | @insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ih]
      have h1 : envRegOp (X := Out × P.Junk) (R := R) a (K a) =
          envTensorOut P R (fun j => if j = a then K a else 1) := by
        ext ω' ω
        simp only [envRegOp_apply, envTensorOut, Matrix.of_apply]
        by_cases h12 : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
        · rw [if_pos h12]
          by_cases hrest : Function.update ω'.2.2 a none = Function.update ω.2.2 a none
          · rw [if_pos ⟨h12.1, h12.2, hrest⟩,
              Finset.prod_eq_single a]
            · simp
            · intro j _ hja
              have hj := congrFun hrest j; simp [hja] at hj; simp [hja, hj, Matrix.one_apply]
            · intro h; exact absurd (Finset.mem_univ a) h
          · rw [if_neg (fun h => hrest h.2.2)]
            have hex : ∃ j ≠ a, ω'.2.2 j ≠ ω.2.2 j := by
              by_contra hall; push Not at hall
              apply hrest; funext j; by_cases hj : j = a
              · subst hj; simp
              · simp [hj, hall j hj]
            obtain ⟨j, hja, hne⟩ := hex
            exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hja, Matrix.one_apply_ne hne])).symm
        · rw [if_neg h12, if_neg (fun h => h12 ⟨h.1, h.2.1⟩)]
      rw [h1, ← envTensorOut_mul]
      congr 1; funext j
      by_cases hja : j = a
      · subst hja; simp [ha]
      · simp [hja]
  simpa using (h Finset.univ).symm

private theorem sum_signedFOut_conjTranspose_mul_fiber {D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k)) (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {q : TC.Dat k → ℂ} (hq : star q ⬝ᵥ q = 1) (r : SampleSeq P.L des) :
    ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SignedFRec des => (fun j => (rs j).sample) = r),
        (signedFOut P R des a q rs)ᴴ * signedFOut P R des a q rs = 1 := by
  let fiber (s : Fin P.L) := Finset.univ.filter (fun x : SignedFRec des => x.sample = r s)
  have hprod : ∀ rs ∈ Finset.univ.filter
        (fun rs : Fin P.L → SignedFRec des => (fun j => (rs j).sample) = r),
      (signedFOut P R des a q rs)ᴴ * signedFOut P R des a q rs =
      envTensorOut P R (fun s =>
        (signedFStepKraus des P.pattern a q s r (rs s))ᴴ *
          signedFStepKraus des P.pattern a q s r (rs s)) := by
    intro rs hrs
    have hsr : (fun j => (rs j).sample) = r := (Finset.mem_filter.1 hrs).2
    have hdag : (signedFOut P R des a q rs)ᴴ =
        envTensorOut P R (fun s => (signedFStepKraus des P.pattern a q s r (rs s))ᴴ) := by
      ext ω' ω
      simp only [Matrix.conjTranspose_apply, signedFOut, envTensorOut, Matrix.of_apply, hsr]
      by_cases h12 : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
      · rw [if_pos h12, if_pos ⟨h12.1.symm, h12.2.symm⟩, star_prod]
      · rw [if_neg h12, if_neg (fun h => h12 ⟨h.1.symm, h.2.symm⟩), star_zero]
    rw [hdag, signedFOut, hsr, ← envTensorOut_mul]
  rw [Finset.sum_congr rfl hprod]
  ext ω' ω
  simp only [Matrix.sum_apply, envTensorOut, Matrix.of_apply, Matrix.one_apply]
  by_cases h12 : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
  · simp_rw [if_pos h12]
    have hpi : ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SignedFRec des =>
          (fun j => (rs j).sample) = r),
          ∏ s : Fin P.L, ((signedFStepKraus des P.pattern a q s r (rs s))ᴴ *
            signedFStepKraus des P.pattern a q s r (rs s)) (ω'.2.2 s) (ω.2.2 s) =
        ∏ s : Fin P.L, ∑ x ∈ fiber s, ((signedFStepKraus des P.pattern a q s r x)ᴴ *
            signedFStepKraus des P.pattern a q s r x) (ω'.2.2 s) (ω.2.2 s) := by
      rw [Finset.prod_sum]
      refine Finset.sum_nbij'
        (fun rs => fun s _ => rs s)
        (fun f => fun s => f s (Finset.mem_univ s))
        (fun rs hrs => Finset.mem_pi.2 fun s _ =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, congrFun (Finset.mem_filter.1 hrs).2 s⟩)
        (fun f hf => Finset.mem_filter.2 ⟨Finset.mem_univ _, funext fun s =>
          (Finset.mem_filter.1 (Finset.mem_pi.1 hf s (Finset.mem_univ s))).2⟩)
        (fun _ _ => rfl) (fun _ _ => rfl)
        (fun rs _ => (Finset.prod_attach Finset.univ fun s =>
          ((signedFStepKraus des P.pattern a q s r (rs s))ᴴ *
            signedFStepKraus des P.pattern a q s r (rs s)) (ω'.2.2 s) (ω.2.2 s)).symm)
    rw [hpi]
    have hcomp : ∀ s : Fin P.L,
        ∑ x ∈ fiber s, ((signedFStepKraus des P.pattern a q s r x)ᴴ *
          signedFStepKraus des P.pattern a q s r x) (ω'.2.2 s) (ω.2.2 s) =
        (1 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) (ω'.2.2 s) (ω.2.2 s) := fun s => by
      rw [← Matrix.sum_apply, signedFStepKraus_fiber_complete des P.pattern a ha hlam0 hlam8 hbd hq s r]
    simp_rw [hcomp]
    by_cases he : ω'.2.2 = ω.2.2
    · rw [if_pos (Prod.ext h12.1 (Prod.ext h12.2 he)), he]; simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 he
      rw [if_neg (fun h => he (congrArg (fun x => x.2.2) h))]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Matrix.one_apply, hj])
  · simp_rw [if_neg h12, Finset.sum_const_zero]
    rw [if_neg (fun h => h12 ⟨congrArg Prod.fst h, congrArg (fun x => x.2.1) h⟩)]

theorem sum_normSq_signedFOut_fiber (des : Design (TC.Dat k)) (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {q : TC.Dat k → ℂ} (hq : star q ⬝ᵥ q = 1) (r : SampleSeq P.L des)
    (v : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SignedFRec des => (fun j => (rs j).sample) = r),
        ∑ ω, ‖(signedFOut P R des a q rs *ᵥ v) ω‖ ^ 2 =
      ∑ ω, ‖v ω‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hsq : ∀ u : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ,
      ((∑ ω, ‖u ω‖ ^ 2 : ℝ) : ℂ) = star u ⬝ᵥ u := fun u => by
    simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
  rw [Complex.ofReal_sum]
  simp_rw [hsq, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec]
  rw [← dotProduct_sum, ← Matrix.sum_mulVec,
    sum_signedFOut_conjTranspose_mul_fiber P R des a ha hlam0 hlam8 hbd hq r, Matrix.one_mulVec]

/-- `signedFOut` commutes with every environment register operator on `B` slots. -/
theorem commute_signedFOut_envRegOp_B (des : Design (TC.Dat k)) (a : ℝ) (q : TC.Dat k → ℂ)
    (rs : Fin P.L → SignedFRec des) {j : Fin P.L} (hj : P.pattern j = true)
    (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute (signedFOut P R des a q rs) (envRegOp (X := Out × P.Junk) (R := R) j M) := by
  rw [signedFOut, envTensorOut_eq_prod]
  refine (Finset.noncommProd_commute _ _ _ _ fun s _ => ?_).symm
  by_cases hsj : s = j
  · subst hsj
    have h0 : envRegOp (X := Out × P.Junk) (R := R) s
        (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 := by
      ext ω' ω; simp [envRegOp_apply]
    cases rs s <;> simp only [signedFStepKraus, hj, Bool.true_eq_false, ite_false, envRegOp_one, h0]
    · exact Commute.one_right _
    · exact Commute.one_right _
    · exact Commute.zero_right _
  · exact envRegOp_commute (Ne.symm hsj) _ _

set_option maxHeartbeats 800000 in
private theorem commute_ord_slotIn_aux (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful) (s : Fin P.L) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    (∀ (f : Fin 2) (A : CMatrix (TC.Dat k)),
      Commute (envRegOp (X := Out × P.Junk) (R := R) s (ordSignProj k false f))
        (ℛ.op1 (.slotIn s) A)) ∧
    (∀ (A B : CMatrix (TC.Dat k)),
      Commute (envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp false (1 ⊗ₖ A)))
        (ℛ.op1 (.slotIn s) B)) := by
  intro ℛ
  have hslotIn_env : ∀ A : CMatrix (TC.Dat k),
      ℛ.op1 (.slotIn s) A = envRegOp (X := Out × P.Junk) (R := R) s
        (Matrix.of fun c' c =>
          ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.link c' c).elim 0
            fun p => A p.1 p.2) := fun A => by
    let fIn := (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option
    ext ⟨x', r', e'⟩ ⟨x, r, e⟩
    rw [TC.Regs.op1_apply, envRegOp_apply]
    have hlink : (ℛ.lens (.slotIn s)).link (x', r', e') (x, r, e) =
        if x' = x ∧ r' = r ∧ Function.update e' s none = Function.update e s none then
          fIn.link (e' s) (e s) else none := by
      change (TC.Lens.pi s fIn).snd.snd.link (x', r', e') (x, r, e) = _
      simp only [TC.Lens.link, TC.Lens.snd, TC.Lens.pi]
      cases h1' : fIn.get (e' s) <;> cases h2' : fIn.get (e s) <;>
        simp only [Option.bind_none, Option.bind_some, reduceCtorEq, ite_self, ite_false]
      rename_i v₁ v₂
      have heq : (Function.update e' s (fIn.set (e' s) v₂) = e) ↔
          (Function.update e' s none = Function.update e s none ∧ fIn.set (e' s) v₂ = e s) := by
        constructor
        · intro h; refine ⟨?_, by have := congrFun h s; simpa using this⟩
          funext j; by_cases hj : j = s
          · subst hj; simp
          · have := congrFun h j; simpa [Function.update_of_ne hj] using this
        · rintro ⟨h1'', h2''⟩; funext j; by_cases hj : j = s
          · subst hj; simp [h2'']
          · have := congrFun h1'' j; simpa [Function.update_of_ne hj] using this
      simp only [Prod.mk.injEq, heq]
      by_cases hx : x' = x <;> by_cases hr : r' = r <;>
        by_cases hu' : Function.update e' s none = Function.update e s none <;>
        by_cases hss : fIn.set (e' s) v₂ = e s <;> simp [hx, hr, hu', hss, h1', h2']
    rw [hlink]
    by_cases h : x' = x ∧ r' = r ∧ Function.update e' s none = Function.update e s none
    · simp only [h, and_self, ite_true]; rfl
    · simp [h]
  let fIn := (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option
  have hlink_in_l : ∀ (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (f' : Fin 2) (u' v' : TC.Dat k),
      c' = some (Sum.inl (.ord f' u' v')) →
      fIn.link c' c = match ordPart c with
        | some (false, f, u, v) => if f' = f ∧ v' = v then some (u', u) else none
        | _ => none := by
    intro c' c f' u' v' hc'; subst hc'
    cases c with
    | none => rfl
    | some l =>
      cases l with
      | inl a =>
        cases a with
        | ord f u v =>
          simp only [fIn, TC.Lens.link, TC.Lens.option, TC.HasData.inField, LC.Lab2.uField,
            TC.Lens.sum, Option.bind_some, Option.some.injEq, Sum.inl.injEq,
            LC.Lab2.ord.injEq, ordPart]
          by_cases hf : f' = f <;> by_cases hv : v' = v <;> simp [hf, hv]
        | mark f u v =>
          simp [fIn, TC.Lens.link, TC.Lens.option, TC.HasData.inField, LC.Lab2.uField,
            TC.Lens.sum, ordPart]
        | bot =>
          simp [fIn, TC.Lens.link, TC.Lens.option, TC.HasData.inField, LC.Lab2.uField,
            TC.Lens.sum, ordPart]
        | unused =>
          simp [fIn, TC.Lens.link, TC.Lens.option, TC.HasData.inField, LC.Lab2.uField,
            TC.Lens.sum, ordPart]
      | inr a =>
        cases a <;>
          simp [fIn, TC.Lens.link, TC.Lens.option, TC.HasData.inField, LC.Lab2.uField,
            TC.Lens.sum, ordPart]
  have hlink_in_r : ∀ (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (f : Fin 2) (u v : TC.Dat k),
      c = some (Sum.inl (.ord f u v)) →
      fIn.link c' c = match ordPart c' with
        | some (false, f', u', v') => if f' = f ∧ v' = v then some (u', u) else none
        | _ => none := by
    intro c' c f u v hc; subst hc
    cases c' with
    | none => rfl
    | some l =>
      cases l with
      | inl a =>
        cases a with
        | ord f' u' v' =>
          simp only [fIn, TC.Lens.link, TC.Lens.option, TC.HasData.inField, LC.Lab2.uField,
            TC.Lens.sum, Option.bind_some, Option.some.injEq, Sum.inl.injEq,
            LC.Lab2.ord.injEq, ordPart]
          by_cases hf : f' = f <;> by_cases hv : v' = v <;> simp [hf, hv]
        | mark f' u' v' =>
          simp [fIn, TC.Lens.link, TC.Lens.option, TC.HasData.inField, LC.Lab2.uField,
            TC.Lens.sum, ordPart]
        | bot =>
          simp [fIn, TC.Lens.link, TC.Lens.option, TC.HasData.inField, LC.Lab2.uField,
            TC.Lens.sum, ordPart]
        | unused =>
          simp [fIn, TC.Lens.link, TC.Lens.option, TC.HasData.inField, LC.Lab2.uField,
            TC.Lens.sum, ordPart]
      | inr a =>
        cases a <;>
          simp [fIn, TC.Lens.link, TC.Lens.option, TC.HasData.inField, LC.Lab2.uField,
            TC.Lens.sum, ordPart]
  have hord_false_eq : ∀ {c : Option (LC.Lab2 k ⊕ LC.Lab2 k)} {f : Fin 2} {u v : TC.Dat k},
      ordPart c = some (false, f, u, v) → c = some (Sum.inl (.ord f u v)) := by
    intro c f u v hc
    cases c with
    | none => simp [ordPart] at hc
    | some l =>
      cases l with
      | inl a => cases a <;> simp [ordPart] at hc ⊢; exact ⟨hc.1, hc.2.1, hc.2.2⟩
      | inr a => cases a <;> simp [ordPart] at hc
  have hcomm_in_P : ∀ (f : Fin 2) (A : CMatrix (TC.Dat k)),
      Commute (envRegOp (X := Out × P.Junk) (R := R) s (ordSignProj k false f))
        (ℛ.op1 (.slotIn s) A) := fun f A => by
    rw [hslotIn_env, Commute, SemiconjBy, ← envRegOp_mul, ← envRegOp_mul]
    congr 1; ext c' c
    simp only [Matrix.mul_apply, ordSignProj, Matrix.diagonal_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single c', Finset.sum_eq_single c]
    · simp only [↓reduceIte]
      change (match ordPart c' with | some (b', f', _, _) => if b' = false ∧ f' = f then 1 else 0 | none => 0) *
          ((fIn.link c' c).elim 0 fun p => A p.1 p.2) =
        ((fIn.link c' c).elim 0 fun p => A p.1 p.2) *
          (match ordPart c with | some (b', f', _, _) => if b' = false ∧ f' = f then 1 else 0 | none => 0)
      cases hc' : ordPart c' with
      | none =>
        cases hc : ordPart c with
        | none => simp
        | some x =>
          rcases x with ⟨b, f₀, u, v⟩; cases b
          · rw [hlink_in_r c' c f₀ u v (hord_false_eq hc), hc']; simp
          · simp
      | some x' =>
        rcases x' with ⟨b', f', u', v'⟩; cases b'
        · rw [hlink_in_l c' c f' u' v' (hord_false_eq hc')]
          cases hc : ordPart c with
          | none => simp
          | some x =>
            rcases x with ⟨b, f₀, u, v⟩; cases b
            · by_cases hf : f' = f₀ <;> by_cases hv : v' = v <;> simp [hf, hv, mul_comm]
            · simp
        · cases hc : ordPart c with
          | none => simp
          | some x =>
            rcases x with ⟨b, f₀, u, v⟩; cases b
            · rw [hlink_in_r c' c f₀ u v (hord_false_eq hc), hc']; simp
            · simp
    · intro d _ hd; simp [hd]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro d _ hd; simp [hd.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcomm_in_V : ∀ (A B : CMatrix (TC.Dat k)),
      Commute (envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp false (1 ⊗ₖ A)))
        (ℛ.op1 (.slotIn s) B) := fun A B => by
    rw [hslotIn_env, Commute, SemiconjBy, ← envRegOp_mul, ← envRegOp_mul]
    congr 1; ext c' c
    simp only [Matrix.mul_apply, ordPairOp_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    change ∑ d, _ * ((fIn.link d c).elim 0 fun p => B p.1 p.2) =
      ∑ d, ((fIn.link c' d).elim 0 fun p => B p.1 p.2) * _
    cases hc' : ordPart c' with
    | none =>
      rw [Finset.sum_eq_zero fun d _ => by simp [hc'],
          Finset.sum_eq_zero fun d _ => ?_]
      cases hd : ordPart d with
      | none => simp
      | some x =>
        rcases x with ⟨b, f, u, v⟩; cases b
        · rw [hlink_in_r c' d f u v (hord_false_eq hd), hc']; simp
        · cases ordPart c <;> simp
    | some x' =>
      rcases x' with ⟨b', f', u', v'⟩; cases b'
      · cases hc : ordPart c with
        | none =>
          rw [Finset.sum_eq_zero fun d _ => ?_, Finset.sum_eq_zero fun d _ => by simp [hc]]
          cases hd : ordPart d with
          | none => simp
          | some x =>
            rcases x with ⟨b, f, u, v⟩; cases b
            · rw [hlink_in_l d c f u v (hord_false_eq hd), hc]; simp
            · simp
        | some x =>
          rcases x with ⟨b, f, u, v⟩; cases b
          · by_cases hf : f' = f
            · subst hf
              rw [Finset.sum_eq_single (some (Sum.inl (.ord f' u' v))),
                  Finset.sum_eq_single (some (Sum.inl (.ord f' u v')))]
              · rw [hlink_in_l _ c f' u' v rfl, hlink_in_r c' _ f' u v' rfl,
                  hc, hc']
                simp [ordPart, mul_comm]
              · intro d _ hd
                cases hdp : ordPart d with
                | none => simp
                | some y =>
                  rcases y with ⟨bd, fd, ud, vd⟩; cases bd
                  · rw [hlink_in_r c' d fd ud vd (hord_false_eq hdp), hc']
                    by_cases h1 : f' = fd ∧ v' = vd
                    · by_cases h2 : fd = f' ∧ ud = u
                      · exact absurd ((hord_false_eq hdp).trans (by rw [h2.1, h2.2, ← h1.2])) hd
                      · rcases h1 with ⟨rfl, rfl⟩
                        have hud : ud ≠ u := fun hu => h2 ⟨rfl, hu⟩
                        simp [hud]
                    · simp [h1]
                  · simp
              · intro h; exact absurd (Finset.mem_univ _) h
              · intro d _ hd
                cases hdp : ordPart d with
                | none => simp
                | some y =>
                  rcases y with ⟨bd, fd, ud, vd⟩; cases bd
                  · rw [hlink_in_l d c fd ud vd (hord_false_eq hdp), hc]
                    by_cases h1 : f' = fd ∧ u' = ud
                    · by_cases h2 : fd = f' ∧ vd = v
                      · exact absurd ((hord_false_eq hdp).trans (by rw [h2.1, ← h1.2, h2.2])) hd
                      · rcases h1 with ⟨rfl, rfl⟩
                        have hvd : vd ≠ v := fun hv => h2 ⟨rfl, hv⟩
                        simp [hvd]
                    · by_cases hf' : f' = fd
                      · subst hf'
                        have hud : u' ≠ ud := fun hu => h1 ⟨rfl, hu⟩
                        simp [hud]
                      · simp [hf']
                  · simp
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Finset.sum_eq_zero fun d _ => ?_, Finset.sum_eq_zero fun d _ => ?_]
              · cases hdp : ordPart d with
                | none => simp
                | some y =>
                  rcases y with ⟨bd, fd, ud, vd⟩; cases bd
                  · rw [hlink_in_r c' d fd ud vd (hord_false_eq hdp), hc']
                    by_cases h1 : f' = fd
                    · subst h1; simp [hf]
                    · simp [h1]
                  · simp
              · cases hdp : ordPart d with
                | none => simp
                | some y =>
                  rcases y with ⟨bd, fd, ud, vd⟩; cases bd
                  · rw [hlink_in_l d c fd ud vd (hord_false_eq hdp), hc]
                    by_cases h1 : f' = fd
                    · subst h1; simp [hf]
                    · simp [h1]
                  · simp
          · rw [Finset.sum_eq_zero fun d _ => ?_, Finset.sum_eq_zero fun d _ => by cases ordPart d <;> simp [hc]]
            cases hdp : ordPart d with
            | none => simp
            | some y =>
              rcases y with ⟨bd, fd, ud, vd⟩; cases bd
              · rw [hlink_in_l d c fd ud vd (hord_false_eq hdp), hc]; simp
              · simp
      · rw [Finset.sum_eq_zero fun d _ => by cases ordPart d <;> simp [hc'],
            Finset.sum_eq_zero fun d _ => ?_]
        cases hdp : ordPart d with
        | none => simp
        | some y =>
          rcases y with ⟨bd, fd, ud, vd⟩; cases bd
          · rw [hlink_in_r c' d fd ud vd (hord_false_eq hdp), hc']; simp
          · cases ordPart c <;> simp
  exact ⟨hcomm_in_P, hcomm_in_V⟩

set_option maxHeartbeats 800000 in
private theorem commute_ordPairOp_one_slotOut_aux (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful) (s : Fin P.L)
    (M : CMatrix (TC.Dat k)) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    Commute (envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp (k := k) false 1))
      (ℛ.op1 (.slotOut s) M) := by
  intro ℛ
  have hord_false_eq : ∀ {c : Option (LC.Lab2 k ⊕ LC.Lab2 k)} {f : Fin 2} {u v : TC.Dat k},
      ordPart c = some (false, f, u, v) → c = some (Sum.inl (.ord f u v)) := by
    intro c f u v hc
    cases c with
    | none => simp [ordPart] at hc
    | some l =>
      cases l with
      | inl a => cases a <;> simp [ordPart] at hc ⊢; exact ⟨hc.1, hc.2.1, hc.2.2⟩
      | inr a => cases a <;> simp [ordPart] at hc
  have hl' : envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp false (liftList .v M)) =
      ℛ.op1 (.slotOut s) M * envRegOp s (ordPairOp false 1) :=
    envRegOp_ordPairOp_liftList_eq P R oL rL hoL hrL false .v s M
  rw [Commute, SemiconjBy, ← hl']
  ext ⟨x', r₀', e'⟩ ⟨x, r₀, e⟩
  have hlo : ℛ.op1 (.slotOut s) (M) =
      envRegOp s (Matrix.of fun c' c =>
        ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.link c' c).elim 0
          fun p => (M) p.1 p.2) := by
    let fOut := (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option
    ext ⟨a', b', d'⟩ ⟨a, b, d⟩; rw [TC.Regs.op1_apply, envRegOp_apply]
    have hlk : (ℛ.lens (.slotOut s)).link (a', b', d') (a, b, d) =
        if a' = a ∧ b' = b ∧ Function.update d' s none = Function.update d s none then
          fOut.link (d' s) (d s) else none := by
      change (TC.Lens.pi s fOut).snd.snd.link (a', b', d') (a, b, d) = _
      simp only [TC.Lens.link, TC.Lens.snd, TC.Lens.pi]
      cases h1' : fOut.get (d' s) <;> cases h2' : fOut.get (d s) <;>
        simp only [Option.bind_none, Option.bind_some, reduceCtorEq, ite_self, ite_false]
      rename_i v₁ v₂
      have heq : (Function.update d' s (fOut.set (d' s) v₂) = d) ↔
          (Function.update d' s none = Function.update d s none ∧ fOut.set (d' s) v₂ = d s) := by
        constructor
        · intro h; refine ⟨?_, by have := congrFun h s; simpa using this⟩
          funext j; by_cases hj : j = s
          · subst hj; simp
          · have := congrFun h j; simpa [Function.update_of_ne hj] using this
        · rintro ⟨h1'', h2''⟩; funext j; by_cases hj : j = s
          · subst hj; simp [h2'']
          · have := congrFun h1'' j; simpa [Function.update_of_ne hj] using this
      simp only [Prod.mk.injEq, heq]
      by_cases hx : a' = a <;> by_cases hr : b' = b <;>
        by_cases hu' : Function.update d' s none = Function.update d s none <;>
        by_cases hss : fOut.set (d' s) v₂ = d s <;> simp [hx, hr, hu', hss, h1', h2']
    rw [hlk]; by_cases h : a' = a ∧ b' = b ∧ Function.update d' s none = Function.update d s none <;> simp [h, fOut]
  classical
  have hdiag : ∀ d e : Option (LC.Lab2 k ⊕ LC.Lab2 k),
      ordPairOp false (1 : CMatrix (TC.Dat k × TC.Dat k)) d e =
      if d = e ∧ (match ordPart d with | some (false, _, _, _) => True | _ => False) then 1 else 0 := by
    intro d e
    rw [ordPairOp_apply]
    cases hd : ordPart d with
    | none => simp
    | some yd =>
      rcases yd with ⟨bd, fd, ud, vd⟩; cases bd
      · cases he : ordPart e with
        | none =>
          have hne : d ≠ e := fun h => by rw [h, he] at hd; cases hd
          simp [hne]
        | some ye =>
          rcases ye with ⟨be, fe, ue, ve⟩; cases be
          · simp only [↓reduceIte, Matrix.one_apply, Prod.mk.injEq]
            by_cases hfe : fd = fe ∧ ud = ue ∧ vd = ve
            · rcases hfe with ⟨rfl, rfl, rfl⟩
              have hde : d = e := (hord_false_eq hd).trans (hord_false_eq he).symm
              simp [hde]
            · have hne : d ≠ e := by
                intro hde; subst hde; rw [hd] at he; cases he; exact hfe ⟨rfl, rfl, rfl⟩
              simp only [hne, false_and, ↓reduceIte]
              split_ifs with hf1 hf2
              · exact absurd ⟨hf1.2.2, hf2.1, hf2.2⟩ hfe
              · rfl
              · rfl
          · have hne : d ≠ e := fun h => by rw [h, he] at hd; cases hd
            simp [hne]
      · cases ordPart e with
        | none => simp
        | some ye => rcases ye with ⟨be, fe, ue, ve⟩; simp
  rw [hl', hlo, ← envRegOp_mul, ← envRegOp_mul]
  congr 1; ext c' c
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single c' (fun d _ hd => by rw [hdiag]; simp [Ne.symm hd])
      (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single c (fun d _ hd => by rw [hdiag]; simp [hd])
      (fun h => absurd (Finset.mem_univ _) h),
    hdiag c' c', hdiag c c]
  simp only [true_and, Matrix.of_apply]
  have hfO_iff : ∀ (a' a : Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.link a' a).isSome →
      ((match ordPart a' with | some (false, _, _, _) => True | _ => False) ↔
       (match ordPart a with | some (false, _, _, _) => True | _ => False)) := by
    intro a' a hsome
    cases a' with
    | none => simp [TC.Lens.link, TC.Lens.option] at hsome
    | some l' => cases a with
      | none => simp [TC.Lens.link, TC.Lens.option] at hsome
      | some l =>
        cases l' with
        | inl x' => cases l with
          | inr x =>
            cases x' <;> cases x <;>
              simp [TC.Lens.link, TC.Lens.option, TC.HasData.outField, TC.Lens.sum,
                LC.Lab2.vField] at hsome
          | inl x =>
            cases x' <;> cases x <;>
              simp [TC.Lens.link, TC.Lens.option, TC.HasData.outField, TC.Lens.sum,
                LC.Lab2.vField, ordPart] at hsome ⊢
        | inr x' => cases l with
          | inl x =>
            cases x' <;> cases x <;>
              simp [TC.Lens.link, TC.Lens.option, TC.HasData.outField, TC.Lens.sum,
                LC.Lab2.vField] at hsome
          | inr x =>
            cases x' <;> cases x <;> simp [ordPart]
  cases hlk : (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.link c' c with
  | none => simp
  | some p =>
    have hiff := hfO_iff c' c (by simp [hlk])
    by_cases hc' : (match ordPart c' with | some (false, _, _, _) => True | _ => False)
    · simp [hc', hiff.1 hc']
    · simp [hc', mt hiff.2 hc']

set_option maxHeartbeats 1600000 in
private theorem signedFTest_coll_aux (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {q : TC.Dat k → ℂ} (hq : star q ⬝ᵥ q = 1) (r : SampleSeq P.L des)
    (s : Fin P.L) (hrn : r s = none) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let Pref := ℛ.op1 .ref 1
    let T : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
      ℛ.bellAt .ref (.slotIn s) - (((4 : ℝ) ^ k)⁻¹ : ℝ) • Pref
    ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SignedFRec des => (fun j => (rs j).sample) = r),
        (signedFOut P R des a q rs)ᴴ *
          ((match rs s with | .survive f => (LC.flowSign f : ℂ) | _ => 0) • T) *
          signedFOut P R des a q rs =
      ∑ f : Fin 2, (LC.flowSign f : ℂ) •
        ((envRegOp s (signedFStepKraus des P.pattern a q s r (.survive f)))ᴴ *
          T * envRegOp s (signedFStepKraus des P.pattern a q s r (.survive f))) := by
  intro ℛ Pref Ts
  let fiber := Finset.univ.filter
    (fun rs : Fin P.L → SignedFRec des => (fun j => (rs j).sample) = r)
  let T (s' : Fin P.L) : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
    ℛ.bellAt .ref (.slotIn s') - (((4 : ℝ) ^ k)⁻¹ : ℝ) • Pref
  change ∑ rs ∈ fiber, (signedFOut P R des a q rs)ᴴ *
      ((match rs s with | .survive f => (LC.flowSign f : ℂ) | _ => 0) • T s) *
      signedFOut P R des a q rs = _
  have hT_comm_env : ∀ (s' j : Fin P.L), j ≠ s' →
      ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
        Commute (T s') (envRegOp (X := Out × P.Junk) (R := R) j M) := fun s' j hjs M => by
    dsimp only [T, Pref]
    exact (commute_bellAt_envRegOp P oL rL hoL hrL (by simp)
      ⟨by simp, by simp⟩ ⟨by simp [Ne.symm hjs], by simp⟩ M).sub_left
      ((commute_op1_envRegOp_of_ne P oL rL hoL hrL ⟨by simp, by simp⟩ 1 M).smul_left _)
  have hfac : ∀ rs ∈ fiber,
      (signedFOut P R des a q rs)ᴴ *
        ((match rs s with | .survive f => (LC.flowSign f : ℂ) | _ => 0) • T s) *
        signedFOut P R des a q rs =
      (envTensorOut P R (fun j => if j = s then 1 else
          signedFStepKraus des P.pattern a q j r (rs j)))ᴴ *
        (envRegOp s (signedFStepKraus des P.pattern a q s r (rs s)))ᴴ *
          ((match rs s with | .survive f => (LC.flowSign f : ℂ) | _ => 0) • T s) *
          envRegOp s (signedFStepKraus des P.pattern a q s r (rs s)) *
        envTensorOut P R (fun j => if j = s then 1 else
          signedFStepKraus des P.pattern a q j r (rs j)) := by
    intro rs hrs
    have hsr : (fun j => (rs j).sample) = r := (Finset.mem_filter.1 hrs).2
    have hsplit : signedFOut P R des a q rs =
        envRegOp (X := Out × P.Junk) (R := R) s
          (signedFStepKraus des P.pattern a q s r (rs s)) *
        envTensorOut P R (fun j => if j = s then 1 else
          signedFStepKraus des P.pattern a q j r (rs j)) := by
      have h1 : envRegOp (X := Out × P.Junk) (R := R) s
            (signedFStepKraus des P.pattern a q s r (rs s)) =
          envTensorOut P R (fun j => if j = s then
            signedFStepKraus des P.pattern a q s r (rs s) else 1) := by
        ext ω' ω
        simp only [envRegOp_apply, envTensorOut, Matrix.of_apply]
        by_cases h12 : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
        · rw [if_pos h12]
          by_cases hrest : Function.update ω'.2.2 s none = Function.update ω.2.2 s none
          · rw [if_pos ⟨h12.1, h12.2, hrest⟩, Finset.prod_eq_single s]
            · simp
            · intro j _ hjs; have hj := congrFun hrest j; simp [hjs] at hj; simp [hjs, hj, Matrix.one_apply]
            · intro h; exact absurd (Finset.mem_univ s) h
          · rw [if_neg (fun h => hrest h.2.2)]
            have hex : ∃ j ≠ s, ω'.2.2 j ≠ ω.2.2 j := by
              by_contra hall; push Not at hall; apply hrest; funext j
              by_cases hj : j = s
              · subst hj; simp
              · simp [hj, hall j hj]
            obtain ⟨j, hjs, hne⟩ := hex
            exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjs, Matrix.one_apply_ne hne])).symm
        · rw [if_neg h12, if_neg (fun h => h12 ⟨h.1, h.2.1⟩)]
      rw [h1, ← envTensorOut_mul, signedFOut, hsr]
      congr 1; funext j; by_cases hj : j = s <;> simp [hj]
    rw [hsplit, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hcoll : ∑ rs ∈ fiber, (signedFOut P R des a q rs)ᴴ *
        ((match rs s with | .survive f => (LC.flowSign f : ℂ) | _ => 0) • T s) *
        signedFOut P R des a q rs =
      ∑ f : Fin 2, (LC.flowSign f : ℂ) •
        ((envRegOp s (signedFStepKraus des P.pattern a q s r (.survive f)))ᴴ *
          T s * envRegOp s (signedFStepKraus des P.pattern a q s r (.survive f))) := by
    let fiberRest := Finset.univ.filter (fun rs : Fin P.L → SignedFRec des =>
      (fun j => (rs j).sample) = r ∧ rs s = .discard)
    let fiberS := Finset.univ.filter (fun x : SignedFRec des => x.sample = r s)
    have hstep1 : ∀ rs ∈ fiber,
        (signedFOut P R des a q rs)ᴴ *
          ((match rs s with | .survive f => (LC.flowSign f : ℂ) | _ => 0) • T s) *
          signedFOut P R des a q rs =
        ((envRegOp s (signedFStepKraus des P.pattern a q s r (rs s)))ᴴ *
          ((match rs s with | .survive f => (LC.flowSign f : ℂ) | _ => 0) • T s) *
          envRegOp s (signedFStepKraus des P.pattern a q s r (rs s))) *
        ((envTensorOut P R (fun j => if j = s then 1 else
          signedFStepKraus des P.pattern a q j r (rs j)))ᴴ *
         envTensorOut P R (fun j => if j = s then 1 else
          signedFStepKraus des P.pattern a q j r (rs j))) := by
      intro rs hrs
      rw [hfac rs hrs]
      set A : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
        (envRegOp (X := Out × P.Junk) (R := R) s
          (signedFStepKraus des P.pattern a q s r (rs s)))ᴴ *
        ((match rs s with | .survive f => (LC.flowSign f : ℂ) | _ => 0) • T s) *
        envRegOp s (signedFStepKraus des P.pattern a q s r (rs s))
      set B : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
        envTensorOut P R (fun j => if j = s then 1 else
          signedFStepKraus des P.pattern a q j r (rs j))
      have hAB : Commute Bᴴ A := by
        have hB_eq : B = Finset.univ.noncommProd
            (fun j => envRegOp (X := Out × P.Junk) (R := R) j
              (if j = s then 1 else signedFStepKraus des P.pattern a q j r (rs j)))
            (fun i _ j _ hij => envRegOp_commute hij _ _) := envTensorOut_eq_prod P R _
        have hBh : Commute Bᴴ (envRegOp s (signedFStepKraus des P.pattern a q s r (rs s))) ∧
            Commute Bᴴ (envRegOp s (signedFStepKraus des P.pattern a q s r (rs s)))ᴴ ∧
            Commute Bᴴ (T s) := by
          have hcomm_B : ∀ (M : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k))),
              (∀ j ≠ s, ∀ N, Commute (envRegOp (X := Out × P.Junk) (R := R) j N) M) →
              Commute Bᴴ M := fun M hM => by
            have hBM : Commute B M := by
              rw [hB_eq]
              refine (Finset.noncommProd_commute _ _ _ _ fun j _ => ?_).symm
              by_cases hjs : j = s
              · subst hjs; simp only [ite_true, envRegOp_one]; exact Commute.one_right M
              · exact (hM j hjs _).symm
            have hB_dag : Bᴴ = envTensorOut P R (fun j =>
                (if j = s then 1 else signedFStepKraus des P.pattern a q j r (rs j))ᴴ) := by
              ext ω' ω; simp only [Matrix.conjTranspose_apply, B, envTensorOut, Matrix.of_apply]
              by_cases h12 : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
              · rw [if_pos h12, if_pos ⟨h12.1.symm, h12.2.symm⟩, star_prod]
              · rw [if_neg h12, if_neg (fun h => h12 ⟨h.1.symm, h.2.symm⟩), star_zero]
            rw [hB_dag, envTensorOut_eq_prod]
            refine (Finset.noncommProd_commute _ _ _ _ fun j _ => ?_).symm
            by_cases hjs : j = s
            · subst hjs; simp only [ite_true, Matrix.conjTranspose_one, envRegOp_one]
              exact Commute.one_right M
            · exact (hM j hjs _).symm
          refine ⟨hcomm_B _ fun j hjs N => envRegOp_commute hjs N _,
            hcomm_B _ fun j hjs N => by rw [envRegOp_conjTranspose]; exact envRegOp_commute hjs N _,
            hcomm_B _ fun j hjs N => (hT_comm_env s j hjs N).symm⟩
        exact (hBh.2.1.mul_right (hBh.2.2.smul_right _)).mul_right hBh.1
      have hrew : Bᴴ * (envRegOp (X := Out × P.Junk) (R := R) s
              (signedFStepKraus des P.pattern a q s r (rs s)))ᴴ *
              ((match rs s with | .survive f => (LC.flowSign f : ℂ) | _ => 0) • T s) *
              envRegOp s (signedFStepKraus des P.pattern a q s r (rs s)) * B =
          Bᴴ * A * B := by simp only [A, Matrix.mul_assoc]
      rw [hrew, hAB.eq, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl hstep1]
    have hbij : ∑ rs ∈ fiber,
          ((envRegOp s (signedFStepKraus des P.pattern a q s r (rs s)))ᴴ *
            ((match rs s with | .survive f => (LC.flowSign f : ℂ) | _ => 0) • T s) *
            envRegOp s (signedFStepKraus des P.pattern a q s r (rs s))) *
          ((envTensorOut P R (fun j => if j = s then 1 else
            signedFStepKraus des P.pattern a q j r (rs j)))ᴴ *
           envTensorOut P R (fun j => if j = s then 1 else
            signedFStepKraus des P.pattern a q j r (rs j))) =
        ∑ x ∈ fiberS, ∑ rs ∈ fiberRest,
          ((envRegOp s (signedFStepKraus des P.pattern a q s r x))ᴴ *
            ((match x with | .survive f => (LC.flowSign f : ℂ) | _ => 0) • T s) *
            envRegOp s (signedFStepKraus des P.pattern a q s r x)) *
          ((envTensorOut P R (fun j => if j = s then 1 else
            signedFStepKraus des P.pattern a q j r (rs j)))ᴴ *
           envTensorOut P R (fun j => if j = s then 1 else
            signedFStepKraus des P.pattern a q j r (rs j))) := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij' (fun rs => (rs s, Function.update rs s .discard))
        (fun p => Function.update p.2 s p.1)
        (fun rs hrs => by
          have hsr := (Finset.mem_filter.1 hrs).2
          refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, congrFun hsr s⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, funext fun j => ?_, by simp⟩⟩
          by_cases hj : j = s
          · subst hj; simp [SignedFRec.sample, hrn]
          · simp [Function.update_of_ne hj, congrFun hsr j])
        (fun p hp => by
          obtain ⟨hx, hr'⟩ := Finset.mem_product.1 hp
          have hxs := (Finset.mem_filter.1 hx).2
          have hsr := (Finset.mem_filter.1 hr').2.1
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, funext fun j => ?_⟩
          by_cases hj : j = s
          · subst hj; simpa using hxs
          · simp [Function.update_of_ne hj, congrFun hsr j])
        (fun rs _ => by simp)
        (fun p hp => by
          have hd := (Finset.mem_filter.1 (Finset.mem_product.1 hp).2).2.2
          refine Prod.ext (by simp) (funext fun j => ?_)
          by_cases hj : j = s
          · subst hj; simp [hd]
          · simp [Function.update_of_ne hj])
        (fun rs _ => by
          refine congrArg (_ * ·) (congrArg (fun g => (envTensorOut P R g)ᴴ * envTensorOut P R g)
            (funext fun j => ?_))
          by_cases hj : j = s <;> simp [hj])
    rw [hbij]
    have hrest_one : ∑ rs ∈ fiberRest,
        (envTensorOut P R (fun j => if j = s then 1 else
          signedFStepKraus des P.pattern a q j r (rs j)))ᴴ *
        envTensorOut P R (fun j => if j = s then 1 else
          signedFStepKraus des P.pattern a q j r (rs j)) = 1 := by
      have hprod' : ∀ rs ∈ fiberRest,
          (envTensorOut P R (fun j => if j = s then 1 else
            signedFStepKraus des P.pattern a q j r (rs j)))ᴴ *
          envTensorOut P R (fun j => if j = s then 1 else
            signedFStepKraus des P.pattern a q j r (rs j)) =
          envTensorOut P R (fun j => if j = s then 1 else
            (signedFStepKraus des P.pattern a q j r (rs j))ᴴ *
              signedFStepKraus des P.pattern a q j r (rs j)) := fun rs _ => by
        have hdag : (envTensorOut P R (fun j => if j = s then (1 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) else
            signedFStepKraus des P.pattern a q j r (rs j)))ᴴ =
            envTensorOut P R (fun j => if j = s then (1 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) else
              (signedFStepKraus des P.pattern a q j r (rs j))ᴴ) := by
          ext ω' ω; simp only [Matrix.conjTranspose_apply, envTensorOut, Matrix.of_apply]
          by_cases h12 : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
          · rw [if_pos h12, if_pos ⟨h12.1.symm, h12.2.symm⟩, star_prod]
            refine Finset.prod_congr rfl fun j _ => ?_
            by_cases hj : j = s
            · subst hj; simp [Matrix.one_apply, eq_comm]
            · simp [hj, Matrix.conjTranspose_apply]
          · rw [if_neg h12, if_neg (fun h => h12 ⟨h.1.symm, h.2.symm⟩), star_zero]
        rw [hdag, ← envTensorOut_mul]; congr 1; funext j; by_cases hj : j = s <;> simp [hj]
      rw [Finset.sum_congr rfl hprod']
      let fj (j : Fin P.L) : Finset (SignedFRec des) :=
        if j = s then {.discard} else Finset.univ.filter (fun x : SignedFRec des => x.sample = r j)
      ext ω' ω
      simp only [Matrix.sum_apply, envTensorOut, Matrix.of_apply, Matrix.one_apply]
      by_cases h12 : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
      · simp_rw [if_pos h12]
        have hpi : ∑ rs ∈ fiberRest, ∏ j : Fin P.L,
              (if j = s then (1 : CMatrix _) else (signedFStepKraus des P.pattern a q j r (rs j))ᴴ *
                signedFStepKraus des P.pattern a q j r (rs j)) (ω'.2.2 j) (ω.2.2 j) =
            ∏ j : Fin P.L, ∑ x ∈ fj j,
              (if j = s then (1 : CMatrix _) else (signedFStepKraus des P.pattern a q j r x)ᴴ *
                signedFStepKraus des P.pattern a q j r x) (ω'.2.2 j) (ω.2.2 j) := by
          rw [Finset.prod_sum]
          refine Finset.sum_nbij' (fun rs j _ => rs j) (fun f j => f j (Finset.mem_univ j))
            (fun rs hrs => Finset.mem_pi.2 fun j _ => by
              obtain ⟨hsr, hd⟩ := (Finset.mem_filter.1 hrs).2
              dsimp [fj]; split_ifs with hj
              · subst hj; simp [hd]
              · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, congrFun hsr j⟩)
            (fun f hf => Finset.mem_filter.2 ⟨Finset.mem_univ _, funext fun j => by
              have := Finset.mem_pi.1 hf j (Finset.mem_univ j)
              dsimp [fj] at this; split_ifs at this with hj
              · subst hj; simp at this; simp [this, SignedFRec.sample, hrn]
              · exact (Finset.mem_filter.1 this).2, by
              have := Finset.mem_pi.1 hf s (Finset.mem_univ s)
              simpa [fj] using this⟩)
            (fun _ _ => rfl) (fun _ _ => rfl)
            (fun rs _ => (Finset.prod_attach Finset.univ fun j =>
              (if j = s then (1 : CMatrix _) else (signedFStepKraus des P.pattern a q j r (rs j))ᴴ *
                signedFStepKraus des P.pattern a q j r (rs j)) (ω'.2.2 j) (ω.2.2 j)).symm)
        rw [hpi]
        have hcomp : ∀ j : Fin P.L, ∑ x ∈ fj j,
            (if j = s then (1 : CMatrix _) else (signedFStepKraus des P.pattern a q j r x)ᴴ *
              signedFStepKraus des P.pattern a q j r x) (ω'.2.2 j) (ω.2.2 j) =
            (1 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) (ω'.2.2 j) (ω.2.2 j) := fun j => by
          dsimp [fj]; split_ifs with hj
          · simp
          · rw [← Matrix.sum_apply, signedFStepKraus_fiber_complete des P.pattern a ha hlam0 hlam8 hbd hq j r]
        simp_rw [hcomp]
        by_cases he : ω'.2.2 = ω.2.2
        · rw [if_pos (Prod.ext h12.1 (Prod.ext h12.2 he)), he]; simp
        · obtain ⟨j, hj⟩ := Function.ne_iff.1 he
          rw [if_neg (fun h => he (congrArg (fun x => x.2.2) h))]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Matrix.one_apply, hj])
      · simp_rw [if_neg h12, Finset.sum_const_zero]
        rw [if_neg (fun h => h12 ⟨congrArg Prod.fst h, congrArg (fun x => x.2.1) h⟩)]
    simp_rw [← Matrix.mul_sum, hrest_one, Matrix.mul_one]
    have hfS : fiberS = {.discard, .survive 0, .survive 1} := by
      ext x; simp only [fiberS, hrn, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      cases x with
      | sampled _ _ => simp [SignedFRec.sample]
      | discard => simp [SignedFRec.sample]
      | survive f => fin_cases f <;> simp [SignedFRec.sample]
    rw [hfS, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
      Fin.sum_univ_two]
    simp [Matrix.mul_smul, Matrix.smul_mul]
  exact hcoll

set_option maxHeartbeats 1600000 in
private theorem signedFTest_hf_term_aux (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {q : TC.Dat k → ℂ} (hq : star q ⬝ᵥ q = 1) (r : SampleSeq P.L des)
    (s : Fin P.L) (hpat : P.pattern s = false) (f : Fin 2) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let Pref := ℛ.op1 .ref 1
    let T : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
      ℛ.bellAt .ref (.slotIn s) - (((4 : ℝ) ^ k)⁻¹ : ℝ) • Pref
    let ps := signedFProb des P.pattern a s r
    let Z := Matrix.vecMulVec q (star q)
    let Cu_s := Cu des P.pattern a s r
    let Cv_s := Cv des P.pattern a s r
    (envRegOp (X := Out × P.Junk) (R := R) s
        (signedFStepKraus des P.pattern a q s r (.survive f)))ᴴ *
      T *
      envRegOp s (signedFStepKraus des P.pattern a q s r (.survive f)) =
    ((ps / 16 : ℝ) : ℂ) •
      (envRegOp s (ordSignProj k false f) *
        envRegOp s (ordPairOp false (1 ⊗ₖ (Cv_s * Z * Cv_s))) *
        (ℛ.op1 (.slotIn s) Cu_s * T * ℛ.op1 (.slotIn s) Cu_s)) := by
  intro ℛ Pref Ts ps Z Cu_s Cv_s
  let T (s' : Fin P.L) : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
    ℛ.bellAt .ref (.slotIn s') - (((4 : ℝ) ^ k)⁻¹ : ℝ) • Pref
  have hCu_h := (Cu_posDef des P.pattern a s r).posSemidef.isHermitian.eq
  have hCv_h := (Cv_posDef des P.pattern a s r).posSemidef.isHermitian.eq
  have hZ_h := (Matrix.posSemidef_vecMulVec_self_star q).isHermitian.eq
  have hZ2 : Z * Z = Z := by rw [Matrix.vecMulVec_mul_vecMulVec, hq, one_smul]
  have hps0 : 0 ≤ ps := (signedFProb_mem_Icc des P.pattern a ha hlam0 hlam8 hbd s r).1
  have ⟨hcomm_in_P, hcomm_in_V⟩ := commute_ord_slotIn_aux P R oL rL hoL hrL s
  have hf_term : ∀ f : Fin 2,
      (envRegOp (X := Out × P.Junk) (R := R) s
          (signedFStepKraus des P.pattern a q s r (.survive f)))ᴴ *
        T s *
        envRegOp s (signedFStepKraus des P.pattern a q s r (.survive f)) =
      ((ps / 16 : ℝ) : ℂ) •
        (envRegOp s (ordSignProj k false f) *
          envRegOp s (ordPairOp false (1 ⊗ₖ (Cv_s * Z * Cv_s))) *
          (ℛ.op1 (.slotIn s) Cu_s * T s * ℛ.op1 (.slotIn s) Cu_s)) := by
    intro f
    have hstep : envRegOp (X := Out × P.Junk) (R := R) s
          (signedFStepKraus des P.pattern a q s r (.survive f)) =
        ((Real.sqrt ps / 4 : ℝ) : ℂ) •
          (envRegOp s (ordSignProj k false f) *
            envRegOp s (ordPairOp false (1 ⊗ₖ (Z * Cv_s))) *
            ℛ.op1 (.slotIn s) Cu_s) := by
      simp only [signedFStepKraus, hpat, ite_true, ordPairOp_smul, envRegOp_mul, envRegOp_smul]
      have hkr : (1 : CMatrix (TC.Dat k)) ⊗ₖ (Z * Cv_s) * (Cu_s ⊗ₖ 1) = Cu_s ⊗ₖ (Z * Cv_s) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      have hl : envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp false (Cu_s ⊗ₖ 1)) =
          ℛ.op1 (.slotIn s) Cu_s * envRegOp s (ordPairOp false 1) :=
        envRegOp_ordPairOp_liftList_eq P R oL rL hoL hrL false .uA s Cu_s
      have h1c : Commute (envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp false 1))
          (ℛ.op1 (.slotIn s) Cu_s) := by
        have h := hcomm_in_V 1 Cu_s
        rwa [Matrix.one_kronecker_one] at h
      rw [← hkr, ordPairOp_mul, envRegOp_mul, hl, h1c.symm.eq, ← Matrix.mul_assoc,
        ← envRegOp_mul, ordPairOp_mul_one]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]; rfl
    rw [hstep, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      show Real.sqrt ps / 4 * (Real.sqrt ps / 4) = ps / 16 by
        have := Real.mul_self_sqrt hps0; nlinarith]
    congr 1
    simp only [Matrix.conjTranspose_mul, envRegOp_conjTranspose,
      (ordSignProj_isHermitian k false f).eq, ordPairOp_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ℛ.op1_conjTranspose]
    rw [show Cu_sᴴ = Cu_s from hCu_h, show Cv_sᴴ = Cv_s from hCv_h, show Zᴴ = Z from hZ_h]
    have hP_comm_T : Commute (envRegOp (X := Out × P.Junk) (R := R) s (ordSignProj k false f)) (T s) := by
      dsimp only [T, Pref]
      have h1 := commute_op1_envRegOp_of_ne P oL rL hoL hrL (a := .ref) (j := s) ⟨by simp, by simp⟩
      refine (Commute.sub_right ?_ ((h1 1 _).symm.smul_right _))
      rw [ℛ.bellAt_eq_sum_pauli (by simp)]
      exact Commute.smul_right (Commute.sum_right _ _ _ fun N _ =>
        (h1 _ _).symm.mul_right (hcomm_in_P f _)) _
    have hV_comm_T : ∀ A : CMatrix (TC.Dat k),
        Commute (envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp false (1 ⊗ₖ A))) (T s) := fun A => by
      dsimp only [T, Pref]
      have h1 := commute_op1_envRegOp_of_ne P oL rL hoL hrL (a := .ref) (j := s) ⟨by simp, by simp⟩
      refine (Commute.sub_right ?_ ((h1 1 _).symm.smul_right _))
      rw [ℛ.bellAt_eq_sum_pauli (by simp)]
      exact Commute.smul_right (Commute.sum_right _ _ _ fun N _ =>
        (h1 _ _).symm.mul_right (hcomm_in_V A _)) _
    have hV_comm_Cu : ∀ A : CMatrix (TC.Dat k),
        Commute (envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp false (1 ⊗ₖ A)))
          (ℛ.op1 (.slotIn s) Cu_s) := fun A => hcomm_in_V A Cu_s
    have hP_comm_Cu : Commute (envRegOp (X := Out × P.Junk) (R := R) s (ordSignProj k false f))
        (ℛ.op1 (.slotIn s) Cu_s) := hcomm_in_P f Cu_s
    set Pf := envRegOp (X := Out × P.Junk) (R := R) s (ordSignProj k false f)
    set V₁ := envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp false (1 ⊗ₖ (Cv_s * Z)))
    set V₂ := envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp false (1 ⊗ₖ (Z * Cv_s)))
    set C := ℛ.op1 (.slotIn s) Cu_s
    have hP2 : Pf * Pf = Pf := by
      dsimp only [Pf]; rw [← envRegOp_mul, ordSignProj_mul_ordSignProj, if_pos rfl]
    have hPV : Commute Pf V₂ := by
      dsimp only [Pf, V₂]; rw [Commute, SemiconjBy, ← envRegOp_mul, ← envRegOp_mul,
        (commute_ordSignProj_ordPairOp false false f _).eq]
    have hVV : V₁ * V₂ = envRegOp s (ordPairOp false (1 ⊗ₖ (Cv_s * Z * Cv_s))) := by
      dsimp only [V₁, V₂]; rw [← envRegOp_mul, ← ordPairOp_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul]; congr 3
      calc Cv_s * Z * (Z * Cv_s) = Cv_s * (Z * Z) * Cv_s := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hZ2]
    have hV1_CT : Commute (C * T s * C) V₁ :=
      ((hV_comm_Cu (Cv_s * Z)).symm.mul_left (hV_comm_T (Cv_s * Z)).symm).mul_left
        (hV_comm_Cu (Cv_s * Z)).symm
    have hP_CT : Commute Pf (C * T s * C) :=
      (hP_comm_Cu.mul_right hP_comm_T).mul_right hP_comm_Cu
    have hV2_CT : Commute V₂ (C * T s * C) :=
      ((hV_comm_Cu (Z * Cv_s)).mul_right (hV_comm_T (Z * Cv_s))).mul_right
        (hV_comm_Cu (Z * Cv_s))
    have hP_V1 : Commute Pf V₁ := by
      dsimp only [Pf, V₁]; rw [Commute, SemiconjBy, ← envRegOp_mul, ← envRegOp_mul,
        (commute_ordSignProj_ordPairOp false false f _).eq]
    calc C * (V₁ * Pf) * T s * (Pf * V₂ * C)
        = C * T s * (V₁ * Pf) * (Pf * V₂ * C) := by
          congr 1
          calc C * (V₁ * Pf) * T s
              = C * (V₁ * (Pf * T s)) := by simp only [Matrix.mul_assoc]
            _ = C * (V₁ * (T s * Pf)) := by rw [hP_comm_T.eq]
            _ = C * ((V₁ * T s) * Pf) := by simp only [Matrix.mul_assoc]
            _ = C * ((T s * V₁) * Pf) := by rw [(hV_comm_T (Cv_s * Z)).eq]
            _ = C * T s * (V₁ * Pf) := by simp only [Matrix.mul_assoc]
      _ = C * T s * (V₁ * Pf) * (C * (Pf * V₂)) := by
          congr 1
          calc Pf * V₂ * C = Pf * (V₂ * C) := by simp only [Matrix.mul_assoc]
            _ = Pf * (C * V₂) := by rw [(hV_comm_Cu (Z * Cv_s)).eq]
            _ = (Pf * C) * V₂ := by simp only [Matrix.mul_assoc]
            _ = (C * Pf) * V₂ := by rw [hP_comm_Cu.eq]
            _ = C * (Pf * V₂) := by simp only [Matrix.mul_assoc]
      _ = C * T s * C * ((V₁ * Pf) * (Pf * V₂)) := by
          have hc1 : (V₁ * Pf) * C = C * (V₁ * Pf) := by
            calc V₁ * Pf * C = V₁ * (Pf * C) := by simp only [Matrix.mul_assoc]
              _ = V₁ * (C * Pf) := by rw [hP_comm_Cu.eq]
              _ = (V₁ * C) * Pf := by simp only [Matrix.mul_assoc]
              _ = (C * V₁) * Pf := by rw [(hV_comm_Cu (Cv_s * Z)).eq]
              _ = C * (V₁ * Pf) := by simp only [Matrix.mul_assoc]
          calc C * T s * (V₁ * Pf) * (C * (Pf * V₂))
              = C * T s * ((V₁ * Pf) * C) * (Pf * V₂) := by simp only [Matrix.mul_assoc]
            _ = C * T s * (C * (V₁ * Pf)) * (Pf * V₂) := by rw [hc1]
            _ = C * T s * C * ((V₁ * Pf) * (Pf * V₂)) := by simp only [Matrix.mul_assoc]
      _ = C * T s * C * (Pf * (V₁ * V₂)) := by
          congr 1
          calc (V₁ * Pf) * (Pf * V₂)
              = V₁ * (Pf * Pf) * V₂ := by simp only [Matrix.mul_assoc]
            _ = (V₁ * Pf) * V₂ := by rw [hP2]
            _ = (Pf * V₁) * V₂ := by rw [← hP_V1.eq]
            _ = Pf * (V₁ * V₂) := by simp only [Matrix.mul_assoc]
      _ = Pf * (V₁ * V₂) * (C * T s * C) := by
          calc C * T s * C * (Pf * (V₁ * V₂))
              = ((C * T s * C) * Pf) * (V₁ * V₂) := by simp only [Matrix.mul_assoc]
            _ = (Pf * (C * T s * C)) * (V₁ * V₂) := by rw [← hP_CT.eq]
            _ = Pf * ((C * T s * C) * V₁) * V₂ := by simp only [Matrix.mul_assoc]
            _ = Pf * (V₁ * (C * T s * C)) * V₂ := by rw [hV1_CT.eq]
            _ = Pf * V₁ * ((C * T s * C) * V₂) := by simp only [Matrix.mul_assoc]
            _ = Pf * V₁ * (V₂ * (C * T s * C)) := by rw [← hV2_CT.eq]
            _ = Pf * (V₁ * V₂) * (C * T s * C) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVV]
  exact hf_term f

set_option maxHeartbeats 800000 in
private theorem signedFTest_hS_rewrite_aux (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (rs : Fin P.L → SignedFRec des) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let Pref := ℛ.op1 .ref 1
    let T (s : Fin P.L) : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
      ℛ.bellAt .ref (.slotIn s) - (((4 : ℝ) ^ k)⁻¹ : ℝ) • Pref
    (Ssum ℛ .ref (signedFPosAddrs rs) - Ssum ℛ .ref (signedFNegAddrs rs)) -
      ((((signedFPosSlots rs).card : ℝ) - ((signedFNegSlots rs).card : ℝ)) / (4 : ℝ) ^ k : ℝ) • Pref =
    ∑ s : Fin P.L, (match rs s with | .survive f => (LC.flowSign f : ℂ) | _ => 0) • T s := by
  intro ℛ Pref T
  have hpos : Ssum ℛ .ref (signedFPosAddrs rs) -
      (((signedFPosSlots rs).card : ℝ) / (4 : ℝ) ^ k : ℝ) • Pref =
      ∑ s ∈ signedFPosSlots rs, T s := by
    rw [Ssum, signedFPosAddrs, Finset.sum_image (fun _ _ _ _ h => TC.Addr.slotIn.inj h),
      show (((signedFPosSlots rs).card : ℝ) / (4 : ℝ) ^ k : ℝ) • Pref =
        ∑ _s ∈ signedFPosSlots rs, (((4 : ℝ) ^ k)⁻¹ : ℝ) • Pref by
          ext i j; simp [Finset.sum_apply, div_eq_mul_inv, mul_assoc],
      ← Finset.sum_sub_distrib]
  have hneg : Ssum ℛ .ref (signedFNegAddrs rs) -
      (((signedFNegSlots rs).card : ℝ) / (4 : ℝ) ^ k : ℝ) • Pref =
      ∑ s ∈ signedFNegSlots rs, T s := by
    rw [Ssum, signedFNegAddrs, Finset.sum_image (fun _ _ _ _ h => TC.Addr.slotIn.inj h),
      show (((signedFNegSlots rs).card : ℝ) / (4 : ℝ) ^ k : ℝ) • Pref =
        ∑ _s ∈ signedFNegSlots rs, (((4 : ℝ) ^ k)⁻¹ : ℝ) • Pref by
          ext i j; simp [Finset.sum_apply, div_eq_mul_inv, mul_assoc],
      ← Finset.sum_sub_distrib]
  have hlhs : (Ssum ℛ .ref (signedFPosAddrs rs) - Ssum ℛ .ref (signedFNegAddrs rs)) -
        ((((signedFPosSlots rs).card : ℝ) - ((signedFNegSlots rs).card : ℝ)) / (4 : ℝ) ^ k : ℝ) • Pref =
      (∑ s ∈ signedFPosSlots rs, T s) - ∑ s ∈ signedFNegSlots rs, T s := by
    rw [← hpos, ← hneg, sub_div, sub_smul]; abel
  rw [hlhs, signedFPosSlots, signedFNegSlots, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  cases rs s with
  | sampled _ _ => simp
  | discard => simp
  | survive f => fin_cases f <;> simp [LC.flowSign]

set_option maxHeartbeats 800000 in
private theorem signedFTest_hJi_aux (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (r : SampleSeq P.L des) (s : Fin P.L) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let Pref := ℛ.op1 .ref 1
    let Ts : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
      ℛ.bellAt .ref (.slotIn s) - (((4 : ℝ) ^ k)⁻¹ : ℝ) • Pref
    let Cu_s := Cu des P.pattern a s r
    ci des P.pattern a s r • (ℛ.op1 (.slotIn s) Cu_s * Ts * ℛ.op1 (.slotIn s) Cu_s) =
      Ji ℛ des P.pattern a s r .ref := by
  intro ℛ Pref Ts Cu_s
  rw [Ji, sampleJ_eq ℛ (by simp), ℛ.op2_one (by simp)]
  have hsc : ∀ (x : ℝ) (M : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k))),
      x • M = (x : ℂ) • M := fun x M => by ext i j; simp [Matrix.smul_apply]
  have hmid : ℛ.op1 (.slotIn s) Cu_s * (ℛ.op1 .ref 1 * ℛ.op1 (.slotIn s) 1) * ℛ.op1 (.slotIn s) Cu_s =
      ℛ.op1 (.slotIn s) Cu_s * ℛ.op1 .ref 1 * ℛ.op1 (.slotIn s) Cu_s := by
    rw [show ℛ.op1 .ref 1 * ℛ.op1 (.slotIn s) 1 = ℛ.op1 (.slotIn s) 1 * ℛ.op1 .ref 1 from
      (ℛ.op1_commute (by simp) 1 1).eq]
    rw [← Matrix.mul_assoc, ← ℛ.op1_mul, Matrix.mul_one]
  dsimp only [Cu_s] at hmid
  dsimp only [Ts, Pref, ci, Cu_s]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hmid, hsc,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]

set_option maxHeartbeats 800000 in
private theorem signedFTest_hRv_eq_aux (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (q : TC.Dat k → ℂ) (r : SampleSeq P.L des) (s : Fin P.L) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let Z := Matrix.vecMulVec q (star q)
    let Cv_s := Cv des P.pattern a s r
    ((avg Cv_s).re⁻¹ ^ 2 : ℝ) •
      envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp false (1 ⊗ₖ (Cv_s * Z * Cv_s))) =
    envRegOp s (ordPairOp false 1) *
      ℛ.op1 (.slotOut s) (Rv des P.pattern a s r * Z * Rv des P.pattern a s r) := by
  intro ℛ Z Cv_s
  have hl := envRegOp_ordPairOp_liftList_eq P R oL rL hoL hrL false .v s
    (Rv des P.pattern a s r * Z * Rv des P.pattern a s r)
  have hl' : envRegOp (X := Out × P.Junk) (R := R) s
        (ordPairOp false (liftList .v (Rv des P.pattern a s r * Z * Rv des P.pattern a s r))) =
      ℛ.op1 (.slotOut s) (Rv des P.pattern a s r * Z * Rv des P.pattern a s r) *
        envRegOp s (ordPairOp false 1) := hl
  have hcomm_out := commute_ordPairOp_one_slotOut_aux P R oL rL hoL hrL s
    (Rv des P.pattern a s r * Z * Rv des P.pattern a s r)
  rw [hcomm_out.eq, ← hl', liftList, show Rv des P.pattern a s r * Z * Rv des P.pattern a s r =
      ((avg Cv_s).re⁻¹ ^ 2 : ℝ) • (Cv_s * Z * Cv_s) by
    simp only [Rv, normWeight, Cv_s, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, sq]
    ext i j; simp [Matrix.smul_apply]]
  rw [show ((avg Cv_s).re⁻¹ ^ 2 : ℝ) •
        envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp false (1 ⊗ₖ (Cv_s * Z * Cv_s))) =
      (((avg Cv_s).re⁻¹ ^ 2 : ℝ) : ℂ) •
        envRegOp s (ordPairOp false (1 ⊗ₖ (Cv_s * Z * Cv_s))) from by
        ext i j; simp [Matrix.smul_apply],
    ← envRegOp_smul, ← ordPairOp_smul]
  congr 2; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Matrix.smul_apply, Matrix.kroneckerMap_apply]; ring

set_option maxHeartbeats 800000 in
private theorem signedFTest_slot_pos_aux (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {q : TC.Dat k → ℂ} (hq : star q ⬝ᵥ q = 1) (r : SampleSeq P.L des)
    (s : Fin P.L) (hpat : P.pattern s = false) (hrn : r s = none) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let Pref := ℛ.op1 .ref 1
    let Ts : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
      ℛ.bellAt .ref (.slotIn s) - (((4 : ℝ) ^ k)⁻¹ : ℝ) • Pref
    let fiber := Finset.univ.filter
      (fun rs : Fin P.L → SignedFRec des => (fun j => (rs j).sample) = r)
    ((32 * cF : ℝ) : ℂ) •
      ∑ rs ∈ fiber, (signedFOut P R des a q rs)ᴴ *
        ((match rs s with | .survive f => (LC.flowSign f : ℂ) | _ => 0) • Ts) *
        signedFOut P R des a q rs =
    (2 : ℂ) • (slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref *
      ℛ.op1 (.slotOut s) (Rv des P.pattern a s r * Matrix.vecMulVec q (star q) *
        Rv des P.pattern a s r)) := by
  intro ℛ Pref Ts fiber
  have hcoll := signedFTest_coll_aux P R oL rL hoL hrL des a ha hlam0 hlam8 hbd hq r s hrn
  rw [hcoll]
  set ps := signedFProb des P.pattern a s r
  set Z := Matrix.vecMulVec q (star q)
  set Cu_s := Cu des P.pattern a s r
  set Cv_s := Cv des P.pattern a s r
  have ⟨_, hcomm_in_V⟩ := commute_ord_slotIn_aux P R oL rL hoL hrL s
  have hf_term := fun f => signedFTest_hf_term_aux P R oL rL hoL hrL des a ha hlam0 hlam8 hbd hq r s hpat f
  rw [Fin.sum_univ_two, hf_term 0, hf_term 1]
  have henv_sub : envRegOp (X := Out × P.Junk) (R := R) s (ordSignProj k false 0) -
      envRegOp (X := Out × P.Junk) (R := R) s (ordSignProj k false 1) =
      envRegOp (X := Out × P.Junk) (R := R) s (ordSignProj k false 0 - ordSignProj k false 1) := by
    ext ω' ω; simp [envRegOp_apply]; split_ifs <;> simp
  simp only [LC.flowSign, Fin.val_zero, Fin.val_one, pow_zero, pow_one, ite_true,
    show ((1 : Fin 2) = 0) = False by decide, show ((1 : ℕ) = 0) = False by decide, ite_false,
    one_mul, neg_mul, Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul, smul_neg,
    ← sub_eq_add_neg, ← smul_sub, ← sub_mul, henv_sub, ordSignProj_sub,
    envRegOp_mul, smul_smul, ← Complex.ofReal_mul]
  have hc : 32 * cF * (ps / 16) = 2 * ci des P.pattern a s r * (avg Cv_s).re⁻¹ ^ 2 := by
    dsimp only [ps, signedFProb, Cv_s]; unfold cF; ring
  rw [hc]
  have hJi := signedFTest_hJi_aux P R oL rL hoL hrL des a r s
  have hRv_eq := signedFTest_hRv_eq_aux P R oL rL hoL hrL des a q r s
  set X : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
    envRegOp (X := Out × P.Junk) (R := R) s (ordSignOp k)
  set O : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
    envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp (k := k) false 1)
  set V : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
    envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp (k := k) false (1 ⊗ₖ (Cv_s * Z * Cv_s)))
  set J : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
    ℛ.op1 (.slotIn s) Cu_s * Ts * ℛ.op1 (.slotIn s) Cu_s
  have hO_X : O * X = X * O := by
    dsimp only [O, X]; rw [← envRegOp_mul, ← envRegOp_mul]
    congr 1; exact (commute_ordSignOp_ordPairOp false 1).symm.eq
  have hO_O : O * O = O := by
    dsimp only [O]; rw [← envRegOp_mul, ← ordPairOp_mul, Matrix.one_mul]
  have hO_V : O * V = V := by
    dsimp only [O, V]; rw [← envRegOp_mul, ← ordPairOp_mul, Matrix.one_mul]
  have hV_comm_T : ∀ A : CMatrix (TC.Dat k),
      Commute (envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp false (1 ⊗ₖ A))) (Ts) := fun A => by
    dsimp only [Ts, Pref]
    have h1 := commute_op1_envRegOp_of_ne P oL rL hoL hrL (a := .ref) (j := s) ⟨by simp, by simp⟩
    refine Commute.sub_right ?_ ((h1 1 _).symm.smul_right _)
    rw [ℛ.bellAt_eq_sum_pauli (by simp)]
    exact Commute.smul_right (Commute.sum_right _ _ _ fun N _ =>
      (h1 _ _).symm.mul_right (hcomm_in_V A _)) _
  have hV_comm_J : ∀ A : CMatrix (TC.Dat k),
      Commute (envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp false (1 ⊗ₖ A))) J := fun A =>
    ((hcomm_in_V A Cu_s).mul_right (hV_comm_T A)).mul_right (hcomm_in_V A Cu_s)
  have hO_J : O * J = J * O := by
    have h := (hV_comm_J 1).eq; rwa [Matrix.one_kronecker_one] at h
  have hV_J : V * J = J * V := (hV_comm_J (Cv_s * Z * Cv_s)).eq
  have hmat : (O * X) * V * J = X * O * J * V := by
    calc (O * X) * V * J
        = X * (O * V) * J := by rw [hO_X, Matrix.mul_assoc X]
      _ = X * (V * J) := by rw [hO_V, Matrix.mul_assoc]
      _ = X * (J * V) := by rw [hV_J]
      _ = X * (J * (O * V)) := by rw [hO_V]
      _ = X * ((J * O) * V) := by simp only [Matrix.mul_assoc]
      _ = X * ((O * J) * V) := by rw [← hO_J]
      _ = X * O * J * V := by simp only [Matrix.mul_assoc]
  have hsc_eq : ((2 * ci des P.pattern a s r * (avg Cv_s).re⁻¹ ^ 2 : ℝ) : ℂ) • (X * O * J * V) =
      (2 : ℂ) • (X * O * (ci des P.pattern a s r • J) * (((avg Cv_s).re⁻¹ ^ 2 : ℝ) • V)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    ext i j; simp [Matrix.smul_apply]; ring
  change ((2 * ci des P.pattern a s r * (avg Cv_s).re⁻¹ ^ 2 : ℝ) : ℂ) • ((O * X) * V * J) = _
  rw [hmat, hsc_eq, hRv_eq]
  congr 1
  calc X * O * (ci des P.pattern a s r • J) *
          (O * ℛ.op1 (.slotOut s) (Rv des P.pattern a s r * Z * Rv des P.pattern a s r))
      = ci des P.pattern a s r •
          (X * O * (J * O) * ℛ.op1 (.slotOut s) (Rv des P.pattern a s r * Z * Rv des P.pattern a s r)) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    _ = ci des P.pattern a s r •
          (X * O * (O * J) * ℛ.op1 (.slotOut s) (Rv des P.pattern a s r * Z * Rv des P.pattern a s r)) := by
          rw [← hO_J]
    _ = ci des P.pattern a s r •
          (X * (O * O) * J * ℛ.op1 (.slotOut s) (Rv des P.pattern a s r * Z * Rv des P.pattern a s r)) := by
          simp only [Matrix.mul_assoc]
    _ = ci des P.pattern a s r •
          (X * O * J * ℛ.op1 (.slotOut s) (Rv des P.pattern a s r * Z * Rv des P.pattern a s r)) := by
          rw [hO_O]
    _ = X * O * (ci des P.pattern a s r • J) *
          ℛ.op1 (.slotOut s) (Rv des P.pattern a s r * Z * Rv des P.pattern a s r) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul]
    _ = slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref *
          ℛ.op1 (.slotOut s) (Rv des P.pattern a s r * Z * Rv des P.pattern a s r) := by
          rw [hJi]; dsimp only [X, O, slotSignOp, slotSignOpCfg, ordSideOp]; rw [hpat]

set_option maxHeartbeats 800000 in
/-- **Exact recovery of `signedFTestMat` (`T_q = T_q^{(1)} - T_q^{(2)}`)** (`[H21]` (9)):
`T_q = 150 ∑_{rs ∈ fiber r} signedFOut(rs)† ((S_+ - |S_+|/N) - (S_- - |S_-|/N)) signedFOut(rs) * P_ref`,
where `P_ref = ℛ.op1 .ref 1` handles arbitrary (even partial) reference lenses `rL`. -/
theorem signedFTest_eq_sum (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {q : TC.Dat k → ℂ} (hq : star q ⬝ᵥ q = 1) (r : SampleSeq P.L des) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let Pref := ℛ.op1 .ref 1
    signedFTestMat P R oL rL hoL hrL des a (Matrix.vecMulVec q (star q)) r =
      ((32 * cF : ℝ) : ℂ) •
        ∑ rs ∈ Finset.univ.filter
            (fun rs : Fin P.L → SignedFRec des => (fun j => (rs j).sample) = r),
          (signedFOut P R des a q rs)ᴴ *
            ((Ssum ℛ .ref (signedFPosAddrs rs) - Ssum ℛ .ref (signedFNegAddrs rs)) -
              ((((signedFPosSlots rs).card : ℝ) - ((signedFNegSlots rs).card : ℝ)) /
                (4 : ℝ) ^ k : ℝ) • Pref) *
            signedFOut P R des a q rs := by
  intro ℛ Pref
  let fiber := Finset.univ.filter
    (fun rs : Fin P.L → SignedFRec des => (fun j => (rs j).sample) = r)
  let T (s : Fin P.L) : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
    ℛ.bellAt .ref (.slotIn s) - (((4 : ℝ) ^ k)⁻¹ : ℝ) • Pref
  have hS_rewrite : ∀ rs : Fin P.L → SignedFRec des,
      (Ssum ℛ .ref (signedFPosAddrs rs) - Ssum ℛ .ref (signedFNegAddrs rs)) -
        ((((signedFPosSlots rs).card : ℝ) - ((signedFNegSlots rs).card : ℝ)) / (4 : ℝ) ^ k : ℝ) • Pref =
      ∑ s : Fin P.L, (match rs s with | .survive f => (LC.flowSign f : ℂ) | _ => 0) • T s :=
    fun rs => signedFTest_hS_rewrite_aux P R oL rL hoL hrL des rs
  simp_rw [hS_rewrite, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm, Finset.smul_sum]
  have hslot_sum : ∀ s : Fin P.L,
      ((32 * cF : ℝ) : ℂ) •
        ∑ rs ∈ fiber, (signedFOut P R des a q rs)ᴴ *
          ((match rs s with | .survive f => (LC.flowSign f : ℂ) | _ => 0) • T s) *
          signedFOut P R des a q rs =
      if P.pattern s = false ∧ r s = none then
        (2 : ℂ) • (slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref *
          ℛ.op1 (.slotOut s) (Rv des P.pattern a s r * Matrix.vecMulVec q (star q) *
            Rv des P.pattern a s r))
      else 0 := by
    intro s
    by_cases hs : P.pattern s = false ∧ r s = none
    · rw [if_pos hs]
      exact signedFTest_slot_pos_aux P R oL rL hoL hrL des a ha hlam0 hlam8 hbd hq r s hs.1 hs.2
    · rw [if_neg hs]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun rs hrs => ?_)
      cases hss : rs s with
      | sampled _ _ => simp
      | discard => simp
      | survive f =>
        by_cases hp' : P.pattern s = false
        · have hrn : r s ≠ none := fun hn => hs ⟨hp', hn⟩
          have : (rs s).sample = r s := congrFun (Finset.mem_filter.1 hrs).2 s
          rw [hss, SignedFRec.sample] at this
          exact absurd this.symm hrn
        · have hK0 : signedFStepKraus des P.pattern a q s r (.survive f) = 0 := by
            simp [signedFStepKraus, hp']
          have hO0 : signedFOut P R des a q rs = 0 := by
            ext ω' ω
            simp only [signedFOut, envTensorOut, Matrix.of_apply, (Finset.mem_filter.1 hrs).2,
              Matrix.zero_apply]
            split_ifs
            · exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hss, hK0])
            · rfl
          simp [hO0]
  symm
  refine (Finset.sum_congr rfl fun s _ => hslot_sum s).trans ?_
  rw [← Finset.sum_filter, signedFTestMat]

set_option maxHeartbeats 800000 in
/-- Exact match between `regCountProj` on `signedFPosAddrs rs`, `signedFNegAddrs rs` and
`signedFDirOut`. -/
theorem regCountProj_signedFOut_eq_sum_signedFDirOut
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) {q w : TC.Dat k → ℂ} (hw : star w ⬝ᵥ w = 1)
    (rs : Fin P.L → SignedFRec des) (K₁ K₂ : ℕ)
    (v : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    (star (signedFOut P R des a q rs *ᵥ v) ⬝ᵥ
        ((regCountProj ℛ (signedFPosAddrs rs) w K₁ *
            regCountProj ℛ (signedFNegAddrs rs) w K₂) *ᵥ
          (signedFOut P R des a q rs *ᵥ v))).re =
      ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → SignedFDirRec des =>
          (fun j => (rd j).toSignedF) = rs ∧ signedFHitPos rd = K₁ ∧ signedFHitNeg rd = K₂),
        ∑ ω, ‖(signedFDirOut P R des w rd *ᵥ (signedFOut P R des a q rs *ᵥ v)) ω‖ ^ 2 := by
  intro ℛ
  set u := signedFOut P R des a q rs *ᵥ v
  by_cases hA_all : ∀ s : Fin P.L, (∃ f : Fin 2, rs s = .survive f) → P.pattern s = false
  · have hstep_eq : ∀ (s : Fin P.L) (M : CMatrix (TC.Dat k)),
        (∃ f : Fin 2, rs s = .survive f) →
        ℛ.op1 (.slotIn s) M *ᵥ u = envRegOp s (ordPairOp false (M ⊗ₖ 1)) *ᵥ u := fun s M hsf => by
      obtain ⟨f, hfs⟩ := hsf
      have hpat := hA_all s ⟨f, hfs⟩
      have ho : envRegOp (X := Out × P.Junk) (R := R) s
          (ordPairOp (k := k) false (1 : CMatrix (TC.Dat k × TC.Dat k))) *ᵥ u = u := by
        dsimp only [u]; rw [Matrix.mulVec_mulVec]; congr 1
        have h1 : envRegOp (X := Out × P.Junk) (R := R) s
              (ordPairOp (k := k) false (1 : CMatrix (TC.Dat k × TC.Dat k))) =
            envTensorOut (LA := LC.Lab2 k) (LB := LC.Lab2 k) P R
              (fun j => if j = s then ordPairOp (k := k) false (1 : CMatrix (TC.Dat k × TC.Dat k)) else 1) := by
          ext ω' ω; simp only [envRegOp_apply, envTensorOut, Matrix.of_apply]
          by_cases h12 : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
          · rw [if_pos h12]
            by_cases hrest : Function.update ω'.2.2 s none = Function.update ω.2.2 s none
            · rw [if_pos ⟨h12.1, h12.2, hrest⟩, Finset.prod_eq_single s]
              · simp
              · intro j _ hjs; have hj := congrFun hrest j; simp [hjs] at hj; simp [hjs, hj, Matrix.one_apply]
              · intro h; exact absurd (Finset.mem_univ s) h
            · rw [if_neg (fun h => hrest h.2.2)]
              have hex : ∃ j ≠ s, ω'.2.2 j ≠ ω.2.2 j := by
                by_contra hall; push Not at hall; apply hrest; funext j; by_cases hj : j = s
                · subst hj; simp
                · simp [hj, hall j hj]
              obtain ⟨j, hjs, hne⟩ := hex
              exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjs, Matrix.one_apply, hne])).symm
          · rw [if_neg h12, if_neg (fun h => h12 ⟨h.1, h.2.1⟩)]
        rw [h1, signedFOut, ← envTensorOut_mul]; congr 1; funext j
        by_cases hj : j = s
        · subst hj; simp [hfs, signedFStepKraus, hpat, ← Matrix.mul_assoc,
            (commute_ordSignProj_ordPairOp false false f 1).symm.eq,
            Matrix.mul_assoc (ordSignProj k false f), ← ordPairOp_mul, Matrix.one_mul]
        · simp [hj]
      conv_lhs => rw [← ho]
      rw [Matrix.mulVec_mulVec,
        show TC.Addr.slotIn s = listAddr SampleList.uA s from rfl,
        ← envRegOp_ordPairOp_liftList_eq P R oL rL hoL hrL false .uA s M,
        liftList]
    have hword_eq : ∀ (A₁ : Finset (TC.Addr P.L)) (A₂ : Finset (TC.Addr P.L)),
        A₁ ⊆ signedFPosAddrs rs → A₂ ⊆ signedFNegAddrs rs →
        (regDirWord ℛ (signedFPosAddrs rs) A₁ w * regDirWord ℛ (signedFNegAddrs rs) A₂ w) *ᵥ u =
          signedFDirOut P R des w (fun s =>
            match rs s with
            | .sampled ku kv => .sampled ku kv
            | .discard => .discard
            | .survive f => if TC.Addr.slotIn s ∈ A₁ ∪ A₂ then .survHit f else .survMiss f) *ᵥ u := by
      intro A₁ A₂ hA₁ hA₂
      let rd : Fin P.L → SignedFDirRec des := fun s =>
        match rs s with
        | .sampled ku kv => .sampled ku kv
        | .discard => .discard
        | .survive f => if TC.Addr.slotIn s ∈ A₁ ∪ A₂ then .survHit f else .survMiss f
      let Pw : CMatrix (TC.Dat k) := Matrix.vecMulVec w (star w)
      have hprod_S : ∀ (S : Finset (Fin P.L)) (A : Finset (TC.Addr P.L)),
          regDirWord ℛ (S.image TC.Addr.slotIn) A w =
            S.noncommProd (fun s => ℛ.op1 (.slotIn s) (if TC.Addr.slotIn s ∈ A then Pw else 1 - Pw))
              (fun i _ j _ hij => ℛ.op1_commute (by simpa [TC.Addr.slotIn.injEq] using hij) _ _) := by
        intro S A; unfold regDirWord
        induction S using Finset.induction_on with
        | empty => simp
        | @insert s S hs ih =>
          rw [Finset.image_insert, Finset.noncommProd_insert_of_notMem _ _ _ _ (by
                simp only [Finset.mem_image, not_exists, not_and]
                exact fun t ht heq => hs (TC.Addr.slotIn.inj heq ▸ ht)),
            Finset.noncommProd_insert_of_notMem _ _ _ _ hs, ih]
      have hdisj_S : Disjoint (signedFPosSlots rs) (signedFNegSlots rs) := by
        rw [Finset.disjoint_left]; intro s h1 h2
        have h1' := (Finset.mem_filter.1 h1).2; have h2' := (Finset.mem_filter.1 h2).2
        rw [h1'] at h2'; cases h2'
      have hword_prod : regDirWord ℛ (signedFPosAddrs rs) A₁ w * regDirWord ℛ (signedFNegAddrs rs) A₂ w =
          (signedFPosSlots rs ∪ signedFNegSlots rs).noncommProd
            (fun s => ℛ.op1 (.slotIn s) (if TC.Addr.slotIn s ∈ A₁ ∪ A₂ then Pw else 1 - Pw))
            (fun i _ j _ hij => ℛ.op1_commute (by simpa [TC.Addr.slotIn.injEq] using hij) _ _) := by
        rw [signedFPosAddrs, signedFNegAddrs, hprod_S, hprod_S, Finset.noncommProd_union_of_disjoint hdisj_S]
        congr 1
        · refine Finset.noncommProd_congr rfl (fun s hs => ?_) _
          have hnot : TC.Addr.slotIn s ∉ A₂ := fun h => by
            obtain ⟨s2, hs2, heq⟩ := Finset.mem_image.1 (hA₂ h)
            exact Finset.disjoint_left.1 hdisj_S hs (TC.Addr.slotIn.inj heq ▸ hs2)
          simp [hnot]
        · refine Finset.noncommProd_congr rfl (fun s hs => ?_) _
          have hnot : TC.Addr.slotIn s ∉ A₁ := fun h => by
            obtain ⟨s1, hs1, heq⟩ := Finset.mem_image.1 (hA₁ h)
            exact Finset.disjoint_left.1 hdisj_S hs1 (TC.Addr.slotIn.inj heq ▸ hs)
          simp [hnot]
      rw [hword_prod]
      have hdir_prod : signedFDirOut P R des w rd =
          (signedFPosSlots rs ∪ signedFNegSlots rs).noncommProd
            (fun s => envRegOp (X := Out × P.Junk) (R := R) s (signedFDirStepKraus des w (rd s)))
            (fun i _ j _ hij => envRegOp_commute hij _ _) := by
        rw [signedFDirOut, envTensorOut_eq_prod]; symm
        have h1 : ∀ s ∈ (Finset.univ : Finset (Fin P.L)), s ∉ signedFPosSlots rs ∪ signedFNegSlots rs →
            envRegOp (X := Out × P.Junk) (R := R) s (signedFDirStepKraus des w (rd s)) = 1 := fun s _ hs => by
          cases hss : rs s with
          | sampled ku kv => simp [rd, hss, signedFDirStepKraus, envRegOp_one]
          | discard => simp [rd, hss, signedFDirStepKraus, envRegOp_one]
          | survive f =>
            exfalso; fin_cases f
            · exact hs (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hss⟩))
            · exact hs (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hss⟩))
        have hsd : ∀ (U : Finset (Fin P.L)),
            (∀ s ∈ U, envRegOp (X := Out × P.Junk) (R := R) s (signedFDirStepKraus des w (rd s)) = 1) →
            U.noncommProd (fun s => envRegOp (X := Out × P.Junk) (R := R) s (signedFDirStepKraus des w (rd s)))
              (fun i _ j _ hij => envRegOp_commute hij _ _) = 1 := by
          intro U; induction U using Finset.induction_on with
          | empty => intro _; simp
          | @insert s U hs ih =>
            intro hU; rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hs,
              hU s (Finset.mem_insert_self _ _), ih (fun t ht => hU t (Finset.mem_insert_of_mem ht)), mul_one]
        symm
        rw [← Finset.sdiff_union_of_subset (Finset.subset_univ (signedFPosSlots rs ∪ signedFNegSlots rs)),
          Finset.noncommProd_union_of_disjoint Finset.sdiff_disjoint,
          hsd _ fun s hs => h1 s (Finset.mem_sdiff.1 hs).1 (Finset.mem_sdiff.1 hs).2, one_mul]
      rw [hdir_prod]
      have hind : ∀ (T : Finset (Fin P.L)), T ⊆ signedFPosSlots rs ∪ signedFNegSlots rs →
          T.noncommProd (fun s => ℛ.op1 (.slotIn s) (if TC.Addr.slotIn s ∈ A₁ ∪ A₂ then Pw else 1 - Pw))
            (fun i _ j _ hij => ℛ.op1_commute (by simpa [TC.Addr.slotIn.injEq] using hij) _ _) *ᵥ u =
          T.noncommProd (fun s => envRegOp (X := Out × P.Junk) (R := R) s (signedFDirStepKraus des w (rd s)))
            (fun i _ j _ hij => envRegOp_commute hij _ _) *ᵥ u := by
        intro T; induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert s T hs ih =>
          intro hsub
          rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hs,
            Finset.noncommProd_insert_of_notMem _ _ _ _ hs,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih ((Finset.subset_insert _ _).trans hsub)]
          have hs_mem := hsub (Finset.mem_insert_self _ _)
          have hsf : ∃ f : Fin 2, rs s = .survive f := by
            rcases Finset.mem_union.1 hs_mem with h1 | h2
            · exact ⟨0, (Finset.mem_filter.1 h1).2⟩
            · exact ⟨1, (Finset.mem_filter.1 h2).2⟩
          obtain ⟨f, hfs⟩ := hsf
          have hcomm_T : Commute (envRegOp (X := Out × P.Junk) (R := R) s
                (signedFDirStepKraus des w (rd s)))
              (T.noncommProd (fun j => envRegOp j (signedFDirStepKraus des w (rd j)))
                (fun i _ j _ hij => envRegOp_commute hij _ _)) :=
            Finset.noncommProd_commute _ _ _ _ fun j hj =>
              envRegOp_commute (fun heq => hs (by rw [heq]; exact hj)) _ _
          have hcomm_T' : Commute (ℛ.op1 (.slotIn s)
                (if TC.Addr.slotIn s ∈ A₁ ∪ A₂ then Pw else 1 - Pw))
              (T.noncommProd (fun j => envRegOp j (signedFDirStepKraus des w (rd j)))
                (fun i _ j _ hij => envRegOp_commute hij _ _)) :=
            Finset.noncommProd_commute _ _ _ _ fun j hj =>
              commute_op1_envRegOp_of_ne P oL rL hoL hrL
                ⟨fun h => hs (by rw [TC.Addr.slotIn.inj h]; exact hj), by simp⟩ _ _
          rw [Matrix.mulVec_mulVec u (ℛ.op1 _ _), hcomm_T'.eq, ← Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec u (envRegOp _ _), hcomm_T.eq, ← Matrix.mulVec_mulVec]
          congr 1; rw [hstep_eq s _ ⟨f, hfs⟩]
          congr 2; dsimp only [rd]; rw [hfs]
          by_cases hm : TC.Addr.slotIn s ∈ A₁ ∪ A₂ <;> simp [hm, signedFDirStepKraus, liftList, Pw]
      exact hind _ Finset.Subset.rfl
    have hP_proj : ∀ (A₁ A₂ : Finset (TC.Addr P.L)),
        (regDirWord ℛ (signedFPosAddrs rs) A₁ w * regDirWord ℛ (signedFNegAddrs rs) A₂ w)ᴴ *
          (regDirWord ℛ (signedFPosAddrs rs) A₁ w * regDirWord ℛ (signedFNegAddrs rs) A₂ w) =
        regDirWord ℛ (signedFPosAddrs rs) A₁ w * regDirWord ℛ (signedFNegAddrs rs) A₂ w := fun A₁ A₂ => by
      have hw_p : ∀ (S A : Finset (TC.Addr P.L)),
          (regDirWord ℛ S A w)ᴴ = regDirWord ℛ S A w ∧
          regDirWord ℛ S A w * regDirWord ℛ S A w = regDirWord ℛ S A w := fun S A => by
        have hPw_h : (Matrix.vecMulVec w (star w))ᴴ = Matrix.vecMulVec w (star w) :=
          (Matrix.posSemidef_vecMulVec_self_star w).isHermitian.eq
        have hPw_sq : Matrix.vecMulVec w (star w) * Matrix.vecMulVec w (star w) = Matrix.vecMulVec w (star w) := by
          rw [Matrix.vecMulVec_mul_vecMulVec, hw, one_smul]
        have h1_h : (1 - Matrix.vecMulVec w (star w))ᴴ = 1 - Matrix.vecMulVec w (star w) := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPw_h]
        have h1_sq : (1 - Matrix.vecMulVec w (star w)) * (1 - Matrix.vecMulVec w (star w)) =
            1 - Matrix.vecMulVec w (star w) := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.one_mul, hPw_sq]; abel
        unfold regDirWord
        let comm_op : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
            Commute (ℛ.op1 i (if i ∈ A then Matrix.vecMulVec w (star w) else 1 - Matrix.vecMulVec w (star w)))
              (ℛ.op1 j (if j ∈ A then Matrix.vecMulVec w (star w) else 1 - Matrix.vecMulVec w (star w))) :=
          fun i _ j _ hij => ℛ.op1_commute hij _ _
        let _ := comm_op
        constructor
        · induction S using Finset.induction_on with
          | empty => simp
          | @insert a S ha ih =>
            rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
            set P_a := ℛ.op1 a (if a ∈ A then Matrix.vecMulVec w (star w) else 1 - Matrix.vecMulVec w (star w))
            set Q_S := S.noncommProd (fun b => ℛ.op1 b (if b ∈ A then Matrix.vecMulVec w (star w) else 1 - Matrix.vecMulVec w (star w)))
              (fun i _ j _ hij => ℛ.op1_commute hij _ _)
            have hc : Commute Q_S P_a :=
              (Finset.noncommProd_commute S
                (fun b => ℛ.op1 b (if b ∈ A then Matrix.vecMulVec w (star w) else 1 - Matrix.vecMulVec w (star w)))
                (fun i _ j _ hij => ℛ.op1_commute hij _ _) P_a
                fun b hb => ℛ.op1_commute (fun (he : a = b) => ha (by rw [he]; exact hb)) _ _).symm
            have hPaH : P_aᴴ = P_a := by
              dsimp only [P_a]; rw [ℛ.op1_conjTranspose]
              by_cases hA : a ∈ A <;> simp only [hA, ite_true, ite_false]
              · rw [hPw_h]
              · rw [h1_h]
            rw [Matrix.conjTranspose_mul, ih, hPaH, hc.eq]
        · induction S using Finset.induction_on with
          | empty => simp
          | @insert a S ha ih =>
            rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
            set P_a := ℛ.op1 a (if a ∈ A then Matrix.vecMulVec w (star w) else 1 - Matrix.vecMulVec w (star w))
            set Q_S := S.noncommProd (fun b => ℛ.op1 b (if b ∈ A then Matrix.vecMulVec w (star w) else 1 - Matrix.vecMulVec w (star w)))
              (fun i _ j _ hij => ℛ.op1_commute hij _ _)
            have hc : Commute Q_S P_a :=
              (Finset.noncommProd_commute S
                (fun b => ℛ.op1 b (if b ∈ A then Matrix.vecMulVec w (star w) else 1 - Matrix.vecMulVec w (star w)))
                (fun i _ j _ hij => ℛ.op1_commute hij _ _) P_a
                fun b hb => ℛ.op1_commute (fun (he : a = b) => ha (by rw [he]; exact hb)) _ _).symm
            have hPa2 : P_a * P_a = P_a := by
              dsimp only [P_a]; rw [← ℛ.op1_mul]
              by_cases hA : a ∈ A <;> simp only [hA, ite_true, ite_false]
              · rw [hPw_sq]
              · rw [h1_sq]
            calc (P_a * Q_S) * (P_a * Q_S)
                = P_a * (Q_S * P_a) * Q_S := by simp only [Matrix.mul_assoc]
              _ = P_a * (P_a * Q_S) * Q_S := by rw [← hc.eq]
              _ = (P_a * P_a) * (Q_S * Q_S) := by simp only [Matrix.mul_assoc]
              _ = P_a * Q_S := by rw [hPa2, ih]
      have h1 := hw_p (signedFPosAddrs rs) A₁
      have h2 := hw_p (signedFNegAddrs rs) A₂
      have hcomm : Commute (regDirWord ℛ (signedFPosAddrs rs) A₁ w) (regDirWord ℛ (signedFNegAddrs rs) A₂ w) :=
        Finset.noncommProd_commute _ _ _ _ fun b hb =>
          (Finset.noncommProd_commute _ _ _ _ fun a ha =>
            ℛ.op1_commute (by
              obtain ⟨s1, hs1, rfl⟩ := Finset.mem_image.1 ha
              obtain ⟨s2, hs2, rfl⟩ := Finset.mem_image.1 hb
              intro heq; have := TC.Addr.slotIn.inj heq; subst this
              have h1' := (Finset.mem_filter.1 hs1).2
              have h2' := (Finset.mem_filter.1 hs2).2
              rw [h1'] at h2'; cases h2') _ _).symm
      rw [Matrix.conjTranspose_mul, h1.1, h2.1, hcomm.symm.eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc (regDirWord ℛ (signedFNegAddrs rs) A₂ w), hcomm.symm.eq,
        Matrix.mul_assoc, h2.2, ← Matrix.mul_assoc, h1.2]
    unfold regCountProj
    simp only [Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun p => fun s =>
        match rs s with
        | .sampled ku kv => .sampled ku kv
        | .discard => .discard
        | .survive f => if TC.Addr.slotIn s ∈ p.1 ∪ p.2 then .survHit f else .survMiss f)
      (fun rd => ((signedFPosAddrs rs).filter (fun a => ∃ s, a = .slotIn s ∧ ∃ f, rd s = .survHit f),
                  (signedFNegAddrs rs).filter (fun a => ∃ s, a = .slotIn s ∧ ∃ f, rd s = .survHit f)))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
      obtain ⟨hsub1, hcard1⟩ := Finset.mem_powersetCard.1 hp1
      obtain ⟨hsub2, hcard2⟩ := Finset.mem_powersetCard.1 hp2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · funext s; cases h : rs s with
        | sampled _ _ => simp [h, SignedFDirRec.toSignedF]
        | discard => simp [h, SignedFDirRec.toSignedF]
        | survive f => dsimp only; simp only [h]; split_ifs <;> rfl
      · rw [signedFHitPos]
        have : (Finset.univ.filter fun s => (match rs s with
            | .sampled ku kv => SignedFDirRec.sampled ku kv
            | .discard => .discard
            | .survive f => if TC.Addr.slotIn s ∈ p.1 ∪ p.2 then .survHit f else .survMiss f) = .survHit 0).image TC.Addr.slotIn = p.1 := by
          ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨s, hs, rfl⟩
            cases hss : rs s with
            | sampled _ _ => simp [hss] at hs
            | discard => simp [hss] at hs
            | survive f =>
              simp only [hss] at hs; split_ifs at hs with hm
              have hf : f = 0 := SignedFDirRec.survHit.inj hs; subst hf
              rcases Finset.mem_union.1 hm with h1 | h2
              · exact h1
              · obtain ⟨s', hs', heq⟩ := Finset.mem_image.1 (hsub2 h2)
                have := TC.Addr.slotIn.inj heq; subst this
                have hs'' : rs s' = .survive 1 := (Finset.mem_filter.1 hs').2
                rw [hss] at hs''; cases hs''
          · intro ha
            obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (hsub1 ha)
            have hs0 : rs s = .survive 0 := (Finset.mem_filter.1 hs).2
            exact ⟨s, by simp [hs0, ha], rfl⟩
        rw [← Finset.card_image_of_injective _ (fun _ _ h => TC.Addr.slotIn.inj h), this, hcard1]
      · rw [signedFHitNeg]
        have : (Finset.univ.filter fun s => (match rs s with
            | .sampled ku kv => SignedFDirRec.sampled ku kv
            | .discard => .discard
            | .survive f => if TC.Addr.slotIn s ∈ p.1 ∪ p.2 then .survHit f else .survMiss f) = .survHit 1).image TC.Addr.slotIn = p.2 := by
          ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨s, hs, rfl⟩
            cases hss : rs s with
            | sampled _ _ => simp [hss] at hs
            | discard => simp [hss] at hs
            | survive f =>
              simp only [hss] at hs; split_ifs at hs with hm
              have hf : f = 1 := SignedFDirRec.survHit.inj hs; subst hf
              rcases Finset.mem_union.1 hm with h1 | h2
              · obtain ⟨s', hs', heq⟩ := Finset.mem_image.1 (hsub1 h1)
                have := TC.Addr.slotIn.inj heq; subst this
                have hs'' : rs s' = .survive 0 := (Finset.mem_filter.1 hs').2
                rw [hss] at hs''; cases hs''
              · exact h2
          · intro ha
            obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (hsub2 ha)
            have hs1 : rs s = .survive 1 := (Finset.mem_filter.1 hs).2
            exact ⟨s, by simp [hs1, ha], rfl⟩
        rw [← Finset.card_image_of_injective _ (fun _ _ h => TC.Addr.slotIn.inj h), this, hcard2]
    · intro rd hrd
      obtain ⟨htf, hK1, hK2⟩ := (Finset.mem_filter.1 hrd).2
      refine Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, ?_⟩,
        Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, ?_⟩⟩
      · have heq : (signedFPosAddrs rs).filter (fun a => ∃ s, a = .slotIn s ∧ ∃ f, rd s = .survHit f) =
            (Finset.univ.filter fun s => rd s = .survHit 0).image TC.Addr.slotIn := by
          ext a; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, signedFPosAddrs, signedFPosSlots]
          constructor
          · rintro ⟨⟨s, hs, rfl⟩, s', heq, f, hrf⟩
            have := TC.Addr.slotIn.inj heq; subst this
            have htf' := congrFun htf s; rw [hrf] at htf'; dsimp only [SignedFDirRec.toSignedF] at htf'
            rw [← htf'] at hs; have hf0 : f = 0 := SignedFRec.survive.inj hs; subst hf0
            exact ⟨s, hrf, rfl⟩
          · rintro ⟨s, hrf, rfl⟩
            refine ⟨⟨s, ?_, rfl⟩, s, rfl, 0, hrf⟩
            have htf' := congrFun htf s; rw [hrf] at htf'; exact htf'.symm
        dsimp only
        rw [heq, Finset.card_image_of_injective _ (fun _ _ h => TC.Addr.slotIn.inj h), ← hK1]; rfl
      · have heq : (signedFNegAddrs rs).filter (fun a => ∃ s, a = .slotIn s ∧ ∃ f, rd s = .survHit f) =
            (Finset.univ.filter fun s => rd s = .survHit 1).image TC.Addr.slotIn := by
          ext a; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, signedFNegAddrs, signedFNegSlots]
          constructor
          · rintro ⟨⟨s, hs, rfl⟩, s', heq, f, hrf⟩
            have := TC.Addr.slotIn.inj heq; subst this
            have htf' := congrFun htf s; rw [hrf] at htf'; dsimp only [SignedFDirRec.toSignedF] at htf'
            rw [← htf'] at hs; have hf1 : f = 1 := SignedFRec.survive.inj hs; subst hf1
            exact ⟨s, hrf, rfl⟩
          · rintro ⟨s, hrf, rfl⟩
            refine ⟨⟨s, ?_, rfl⟩, s, rfl, 1, hrf⟩
            have htf' := congrFun htf s; rw [hrf] at htf'; exact htf'.symm
        dsimp only
        rw [heq, Finset.card_image_of_injective _ (fun _ _ h => TC.Addr.slotIn.inj h), ← hK2]; rfl
    · intro p hp
      obtain ⟨hsub1, _⟩ := Finset.mem_powersetCard.1 (Finset.mem_product.1 hp).1
      obtain ⟨hsub2, _⟩ := Finset.mem_powersetCard.1 (Finset.mem_product.1 hp).2
      apply Prod.ext <;> ext a <;> simp only [Finset.mem_filter]
      · constructor
        · rintro ⟨ha, s, rfl, f, hrf⟩
          obtain ⟨s', hs', heq⟩ := Finset.mem_image.1 ha
          have hs_eq : s' = s := TC.Addr.slotIn.inj heq; subst hs_eq
          have h0 : rs s' = .survive 0 := (Finset.mem_filter.1 hs').2
          simp only [h0] at hrf; split_ifs at hrf with hm
          rcases Finset.mem_union.1 hm with h1 | h2
          · exact h1
          · obtain ⟨s'', hs'', heq'⟩ := Finset.mem_image.1 (hsub2 h2)
            have hs_eq' : s'' = s' := TC.Addr.slotIn.inj heq'; subst hs_eq'
            have h1' : rs s'' = .survive 1 := (Finset.mem_filter.1 hs'').2
            rw [h0] at h1'; cases h1'
        · intro ha; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (hsub1 ha)
          have h0 : rs s = .survive 0 := (Finset.mem_filter.1 hs).2
          exact ⟨hsub1 ha, s, rfl, 0, by simp [h0, ha]⟩
      · constructor
        · rintro ⟨ha, s, rfl, f, hrf⟩
          obtain ⟨s', hs', heq⟩ := Finset.mem_image.1 ha
          have hs_eq : s' = s := TC.Addr.slotIn.inj heq; subst hs_eq
          have h1 : rs s' = .survive 1 := (Finset.mem_filter.1 hs').2
          simp only [h1] at hrf; split_ifs at hrf with hm
          rcases Finset.mem_union.1 hm with h1' | h2'
          · obtain ⟨s'', hs'', heq'⟩ := Finset.mem_image.1 (hsub1 h1')
            have hs_eq' : s'' = s' := TC.Addr.slotIn.inj heq'; subst hs_eq'
            have h0' : rs s'' = .survive 0 := (Finset.mem_filter.1 hs'').2
            rw [h1] at h0'; cases h0'
          · exact h2'
        · intro ha; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (hsub2 ha)
          have h1 : rs s = .survive 1 := (Finset.mem_filter.1 hs).2
          exact ⟨hsub2 ha, s, rfl, 1, by simp [h1, ha]⟩
    · intro rd hrd; funext s
      have htf := congrFun (Finset.mem_filter.1 hrd).2.1 s
      cases hss : rd s with
      | sampled ku kv => rw [hss, SignedFDirRec.toSignedF] at htf; simp [← htf]
      | discard => rw [hss, SignedFDirRec.toSignedF] at htf; simp [← htf]
      | survMiss f =>
        rw [hss, SignedFDirRec.toSignedF] at htf; simp only [← htf]
        rw [if_neg]; intro hm; rcases Finset.mem_union.1 hm with h1 | h2
        · obtain ⟨s', heq, f', hrf⟩ := (Finset.mem_filter.1 h1).2
          have hs_eq : s = s' := TC.Addr.slotIn.inj heq; subst hs_eq
          rw [hss] at hrf; cases hrf
        · obtain ⟨s', heq, f', hrf⟩ := (Finset.mem_filter.1 h2).2
          have hs_eq : s = s' := TC.Addr.slotIn.inj heq; subst hs_eq
          rw [hss] at hrf; cases hrf
      | survHit f =>
        rw [hss, SignedFDirRec.toSignedF] at htf; simp only [← htf]
        rw [if_pos]; fin_cases f
        · exact Finset.mem_union_left _ (Finset.mem_filter.2
            ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, htf.symm⟩),
              s, rfl, 0, hss⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2
            ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, htf.symm⟩),
              s, rfl, 1, hss⟩)
    · intro p hp
      obtain ⟨hsub1, _⟩ := Finset.mem_powersetCard.1 (Finset.mem_product.1 hp).1
      obtain ⟨hsub2, _⟩ := Finset.mem_powersetCard.1 (Finset.mem_product.1 hp).2
      rw [← hword_eq p.1 p.2 hsub1 hsub2]
      conv_lhs => rw [← hP_proj p.1 p.2]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · push_neg at hA_all
    obtain ⟨s, ⟨f, hsf⟩, hpat⟩ := hA_all
    have hK0 : signedFStepKraus des P.pattern a q s (fun j => (rs j).sample) (.survive f) = 0 := by
      simp [signedFStepKraus, hpat]
    have hu0 : u = 0 := by
      have hO0 : signedFOut P R des a q rs = 0 := by
        ext ω' ω; simp only [signedFOut, envTensorOut, Matrix.of_apply, Matrix.zero_apply]
        split_ifs
        · exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hsf, hK0])
        · rfl
      simp [u, hO0]
    simp [hu0]

end OutAndRecovery

section DirBounds

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  {rL : TC.Lens R (TC.Dat k)} {hrL : rL.Lawful}
  {S : TC.Sectors k D} {p : ℝ} {H Y : LC.PIdx k} {θ : LC.Theta2 k}
  (bs : BSlotData P R rL hrL S p H Y θ) (des : Design (TC.Dat k))

private theorem signedFDevice_refinesSample (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {q : TC.Dat k → ℂ} (hq : star q ⬝ᵥ q = 1) :
    RefinesSample des (signedFDevice des pat a ha hlam0 hlam8 hbd hq)
      (fun _ x => x.sample) := by
  intro j r ku kv
  have hf : Finset.univ.filter (fun x : SignedFRec des => x.sample = some (ku, kv)) =
      {.sampled ku kv} := by
    ext x; cases x <;> simp [SignedFRec.sample]
  rw [hf, Finset.sum_singleton]
  simp [signedFDevice, signedFKraus, signedFStepKraus, SignedFRec.sample]

private theorem genDevHistory_blank_aux {D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {rL : TC.Lens R (TC.Dat k)} {hrL : rL.Lawful}
    {S : TC.Sectors k D} {p : ℝ} {H Y : LC.PIdx k} {θ : LC.Theta2 k}
    {Rec : Fin P.L → Type} [∀ j, Fintype (Rec j)]
    (dev : RecDevice P.L (LC.Lab2 k ⊕ LC.Lab2 k) Rec)
    (bs : BSlotData P R rL hrL S p H Y θ) (ψ : In × R → ℂ) (r : (j : Fin P.L) → Rec j) :
    ∀ (t : ℕ) (j : Fin P.L), t ≤ (j : ℕ) → ∀ ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
      ω.2.2 j ≠ none → genDevHistory P dev bs ψ r t ω = 0 := by
  classical
  intro t
  induction t with
  | zero =>
    intro j _ ω hω
    change LC.initVec P (LC.Lab2 k) (LC.Lab2 k) ψ ω = 0
    simp only [LC.initVec]
    split_ifs with h
    · exact absurd (congrFun h j) hω
    · rfl
  | succ t ih =>
    intro j hj ω hω
    have ht : t < P.L := lt_of_le_of_lt (Nat.le_of_succ_le hj) j.isLt
    rw [genDevHistory, LC.historyWith_succ P _ ψ ht]
    have htj : (⟨t, ht⟩ : Fin P.L) ≠ j := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    let Pnone : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
      Matrix.diagonal fun c => if c = none then 1 else 0
    have hcomm1 := envRegOp_commute_midOp P R j ⟨t, ht⟩ Pnone
    have hcomm2 : Commute (envRegOp (X := Fin D × P.Mem) (R := R) j Pnone)
        (envRegOp (X := Fin D × P.Mem) (R := R) ⟨t, ht⟩ (dev.kraus ⟨t, ht⟩ r (r ⟨t, ht⟩))) :=
      envRegOp_commute htj.symm _ _
    have hcomm3 : Commute (envRegOp (X := Fin D × P.Mem) (R := R) j Pnone)
        (bs.slotOps ⟨t, ht⟩) := by
      cases hi : P.pattern ⟨t, ht⟩
      · rw [bs.hA_slot ⟨t, ht⟩ hi]
        exact envRegOp_commute_slotOp P R _ _ htj.symm Pnone
      · exact (bs.hB_comm_env ⟨t, ht⟩ j hi htj.symm Pnone).symm
    have hfix : envRegOp (X := Fin D × P.Mem) (R := R) j Pnone *ᵥ
        genDevHistory P dev bs ψ r t = genDevHistory P dev bs ψ r t := by
      funext ω'
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ω']
      · simp only [envRegOp_apply, true_and, Pnone, Matrix.diagonal_apply_eq]
        by_cases hn : ω'.2.2 j = none
        · simp [hn]
        · simp [hn, ih j (by omega) ω' hn]
      · intro ω'' _ hne
        rw [envRegOp_apply]
        split_ifs with heq
        · have hns : ω'.2.2 j ≠ ω''.2.2 j := fun hs => hne <| by
            rcases ω' with ⟨a, b, c⟩; rcases ω'' with ⟨a', b', c'⟩
            dsimp only at heq hs; obtain ⟨rfl, rfl, hf⟩ := heq
            congr 2; funext i'
            by_cases hi' : i' = j
            · subst hi'; exact hs.symm
            · have := congrFun hf i'; simp [hi'] at this; exact this.symm
          simp [Pnone, Matrix.diagonal_apply_ne _ hns]
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    have hstep : envRegOp (X := Fin D × P.Mem) (R := R) j Pnone *ᵥ
        (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩ *ᵥ
          (genDevSlot P dev bs r ⟨t, ht⟩ *ᵥ genDevHistory P dev bs ψ r t)) =
        LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩ *ᵥ
          (genDevSlot P dev bs r ⟨t, ht⟩ *ᵥ genDevHistory P dev bs ψ r t) := by
      simp only [Matrix.mulVec_mulVec]
      rw [← Matrix.mul_assoc, hcomm1.eq, genDevSlot, Matrix.mul_assoc,
        ← Matrix.mul_assoc (envRegOp j Pnone), hcomm2.eq,
        Matrix.mul_assoc (envRegOp ⟨t, ht⟩ _), hcomm3.eq,
        ← Matrix.mul_assoc (envRegOp ⟨t, ht⟩ _), ← Matrix.mul_assoc (LC.midOp _ _ _ _ _),
        ← Matrix.mulVec_mulVec, hfix]
    have hval := congrFun hstep ω
    have hlhs : (envRegOp (X := Fin D × P.Mem) (R := R) j Pnone *ᵥ
        (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩ *ᵥ
          (genDevSlot P dev bs r ⟨t, ht⟩ *ᵥ genDevHistory P dev bs ψ r t))) ω = 0 := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun ω'' _ => ?_
      rw [envRegOp_apply]
      split_ifs with heq
      · by_cases hs : ω.2.2 j = ω''.2.2 j
        · simp [Pnone, ← hs, hω]
        · simp [Pnone, hs]
      · simp
    rw [hlhs] at hval; exact hval.symm

private theorem gen_condProb_activeEvent_eq {D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {rL : TC.Lens R (TC.Dat k)} {hrL : rL.Lawful}
    {S : TC.Sectors k D} {p : ℝ} {H Y : LC.PIdx k} {θ : LC.Theta2 k}
    (bs : BSlotData P R rL hrL S p H Y θ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (des : Design (TC.Dat k)) {Rec : Fin P.L → Type} [∀ j, Fintype (Rec j)]
    (dev : RecDevice P.L (LC.Lab2 k ⊕ LC.Lab2 k) Rec)
    (samp : ∀ j, Rec j → SampleRec des) (href : RefinesSample des dev samp)
    (ℓ : SampleList) (i : Fin P.L) (r : (j : Fin P.L) → Rec j) (k₀ : Fin des.K) :
    let Q := genDevLaw P dev bs hp ψ hψ
    let pair := envPairState P i (bs.slotOps i *ᵥ genDevHistory P dev bs ψ r i)
    let ρ₀ := match ℓ with
      | .uA => QIT.partialTraceB pair
      | .uB => QIT.partialTraceB pair
      | .v  => QIT.partialTraceA pair
    Q.condProb i (LAppCountsDirAAux.activeEvent samp ℓ i k₀) r =
      2⁻¹ * (des.povm k₀ * (((Q.prefixMass i r)⁻¹ : ℝ) : ℂ) • ρ₀).trace.re := by
  intro Q pair ρ₀
  classical
  have hact_eq : Q.condProb i (LAppCountsDirAAux.activeEvent samp ℓ i k₀) r =
      (Q.prefixMass i r)⁻¹ *
        ∑ kv : Fin des.K, ∑ x ∈ Finset.univ.filter (fun x : Rec i =>
          samp i x = match ℓ with | .uA => some (k₀, kv) | .uB => some (k₀, kv) | .v => some (kv, k₀)),
          Q.prefixMass ((i : ℕ) + 1) (Function.update r i x) := by
    have had : Records.DependsUpTo i (fun r' : (j : Fin P.L) → Rec j =>
        (LAppCountsDirAAux.activeEvent samp ℓ i k₀).indicator (fun _ => (1 : ℝ)) r') := by
      intro r₁ r₂ h
      have hmem : r₁ ∈ LAppCountsDirAAux.activeEvent samp ℓ i k₀ ↔
          r₂ ∈ LAppCountsDirAAux.activeEvent samp ℓ i k₀ := by
        cases ℓ <;> simp [LAppCountsDirAAux.activeEvent, h i le_rfl]
      dsimp only
      by_cases h1 : r₁ ∈ LAppCountsDirAAux.activeEvent samp ℓ i k₀
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hmem.1 h1)]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hmem.2 h1)]
    rw [Records.condProb, Q.condExp_eq_sum_update had r, div_eq_inv_mul]; congr 1
    have hsum_upd : ∑ x : Rec i, Q.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
          (LAppCountsDirAAux.activeEvent samp ℓ i k₀).indicator (fun _ => (1 : ℝ))
            (Function.update r i x) =
        ∑ x ∈ Finset.univ.filter (fun x : Rec i => ∃ kv : Fin des.K,
          samp i x = match ℓ with | .uA => some (k₀, kv) | .uB => some (k₀, kv) | .v => some (kv, k₀)),
          Q.prefixMass ((i : ℕ) + 1) (Function.update r i x) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hmem : Function.update r i x ∈ LAppCountsDirAAux.activeEvent samp ℓ i k₀ ↔
          ∃ kv : Fin des.K, samp i x = match ℓ with
            | .uA => some (k₀, kv) | .uB => some (k₀, kv) | .v => some (kv, k₀) := by
        cases hx : samp i x with
        | none => cases ℓ <;> simp [LAppCountsDirAAux.activeEvent, Function.update_self, hx]
        | some p =>
          rcases p with ⟨ku, kv⟩
          cases ℓ <;> simp [LAppCountsDirAAux.activeEvent, Function.update_self, hx, eq_comm]
      by_cases hx : Function.update r i x ∈ LAppCountsDirAAux.activeEvent samp ℓ i k₀
      · rw [Set.indicator_of_mem hx, if_pos (hmem.1 hx), mul_one]
      · rw [Set.indicator_of_notMem hx, if_neg (mt hmem.2 hx), mul_zero]
    rw [hsum_upd, ← Finset.sum_biUnion]
    · congr 1; ext x; cases ℓ <;> simp
    · intro kv₁ _ kv₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
      have e1 := (Finset.mem_filter.1 h1).2; have e2 := (Finset.mem_filter.1 h2).2
      rw [e1] at e2; cases ℓ <;> simp at e2 <;> exact hne e2
  rw [hact_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    show 2⁻¹ * ((Q.prefixMass i r)⁻¹ * (des.povm k₀ * ρ₀).trace.re) =
      (Q.prefixMass i r)⁻¹ * (2⁻¹ * (des.povm k₀ * ρ₀).trace.re) by ring]
  congr 1
  set w := bs.slotOps i *ᵥ genDevHistory P dev bs ψ r i
  have hmat_pair : ∀ (ku kv : Fin des.K),
      (regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv)) =
        ordPairOp (P.pattern i) ((2 : ℂ)⁻¹ • (des.povm ku ⊗ₖ des.povm kv)) +
          ordPairOp (!P.pattern i) ((2 : ℂ)⁻¹ • (des.povm ku ⊗ₖ des.povm kv)) := fun ku kv => by
    ext c₁ c₂; rw [regKraus_some_conjTranspose_mul]
    simp only [Matrix.add_apply, ordPairOp_apply]
    cases ordPart c₁ with
    | none => simp
    | some p₁ => rcases p₁ with ⟨s₁, f₁, u₁, v₁⟩; cases ordPart c₂ with
      | none => simp
      | some p₂ =>
        rcases p₂ with ⟨s₂, f₂, u₂, v₂⟩
        cases P.pattern i <;> cases s₁ <;> cases s₂ <;> by_cases hf : f₁ = f₂ <;> simp [hf] <;> ring
  have htr_other : ∀ A : CMatrix (TC.Dat k × TC.Dat k),
      (ordPairOp (!P.pattern i) A * regState (X := Fin D × P.Mem) (R := R) i w).trace = 0 := fun A => by
    have hw_side : ∀ ω', (∃ l, ω'.2.2 i = some (sideLab (P.pattern i) l)) ∨ w ω' = 0 := fun ω' => by
      cases hi : P.pattern i
      · by_cases hw0 : w ω' = 0
        · exact Or.inr hw0
        · left; dsimp only [w] at hw0; rw [bs.hA_slot i hi, Matrix.mulVec, dotProduct] at hw0
          have ⟨ω, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw0
          have hnz := left_ne_zero_of_mul hne
          rw [LC.slotOp_apply] at hnz
          split_ifs at hnz with hcond
          · cases hc : ω'.2.2 i with
            | none => simp [hc] at hnz
            | some l =>
              rw [hc] at hnz; cases l with
              | inl a => exact ⟨a, rfl⟩
              | inr b => simp [TC.Protocol.slotKraus, hi] at hnz
          · exact absurd rfl hnz
      · by_cases hw0 : w ω' = 0
        · exact Or.inr hw0
        · left; dsimp only [w] at hw0; rw [Matrix.mulVec, dotProduct] at hw0
          have ⟨ω, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw0
          obtain ⟨l, hl⟩ := bs.hB_side i ω' ω hi (left_ne_zero_of_mul hne)
          exact ⟨l, by simpa [sideLab, hi] using hl⟩
    refine Finset.sum_eq_zero fun c₁ _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_eq_zero fun c₂ _ => ?_
    cases h1 : ordPart c₁ with
    | none => simp [ordPairOp_apply, h1]
    | some p₁ => rcases p₁ with ⟨s₁, f₁, u₁, v₁⟩; cases h2 : ordPart c₂ with
      | none => simp [ordPairOp_apply, h1, h2]
      | some p₂ =>
        rcases p₂ with ⟨s₂, f₂, u₂, v₂⟩
        by_cases hs : s₁ = !P.pattern i ∧ s₂ = !P.pattern i ∧ f₁ = f₂
        · have hreg0 : regState (X := Fin D × P.Mem) (R := R) i w c₂ c₁ = 0 := by
            refine Finset.sum_eq_zero fun ω _ => ?_
            split_ifs with hω
            · rcases hw_side (ω.1, ω.2.1, Function.update ω.2.2 i c₂) with ⟨l, hl⟩ | h0
              · simp only [Function.update_self] at hl; subst hl
                cases hp : P.pattern i <;> rw [hp] at h2 hs <;> cases l <;> simp [sideLab, ordPart] at h2
                all_goals (rcases h2 with ⟨rfl, _⟩; cases hs.2.1)
              · simp [h0]
            · rfl
          simp [hreg0]
        · simp [ordPairOp_apply, h1, h2, hs]
  have hkv_term : ∀ (ku kv : Fin des.K),
      ∑ x ∈ Finset.univ.filter (fun x : Rec i => samp i x = some (ku, kv)),
        Q.prefixMass ((i : ℕ) + 1) (Function.update r i x) =
      2⁻¹ * ((des.povm ku ⊗ₖ des.povm kv) * pair).trace.re := fun ku kv => by
    have hstep := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ.filter (fun x : Rec i => samp i x = some (ku, kv))) =>
      genDevLaw_prefixMass_succ P dev bs hp ψ hψ i r x
    rw [hstep, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, href i r ku kv,
      hmat_pair ku kv, Matrix.add_mul, Matrix.trace_add, htr_other, add_zero,
      trace_ordPairOp_mul_regState, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  have hks : ∀ {ι : Type} (s : Finset ι) (A : CMatrix (TC.Dat k)) (B : ι → CMatrix (TC.Dat k)),
      ∑ i ∈ s, A ⊗ₖ B i = A ⊗ₖ ∑ i ∈ s, B i := fun s A B => by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  have hsk : ∀ {ι : Type} (s : Finset ι) (A : ι → CMatrix (TC.Dat k)) (B : CMatrix (TC.Dat k)),
      ∑ i ∈ s, A i ⊗ₖ B = (∑ i ∈ s, A i) ⊗ₖ B := fun s A B => by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  have htrB : ((des.povm k₀ ⊗ₖ (1 : CMatrix (TC.Dat k))) * pair).trace =
      (des.povm k₀ * QIT.partialTraceB pair).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, QIT.partialTraceB, Matrix.of_apply, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    conv_lhs =>
      arg 2; ext a; rw [Finset.sum_comm]
      arg 2; ext c; arg 2; ext b
      rw [Finset.sum_eq_single b (fun d _ hd => by simp [hd.symm]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [ite_true, mul_one]
  have htrA : (((1 : CMatrix (TC.Dat k)) ⊗ₖ des.povm k₀) * pair).trace =
      (des.povm k₀ * QIT.partialTraceA pair).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, QIT.partialTraceA, Matrix.of_apply, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    conv_lhs =>
      rw [Finset.sum_comm]
      arg 2; ext b; arg 2; ext a
      rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc.symm]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [ite_true, one_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
  cases ℓ
  · simp_rw [hkv_term, ← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum,
      ← Finset.sum_mul, hks, des.povm_sum]
    congr 1; exact congrArg Complex.re htrB
  · simp_rw [hkv_term, ← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum,
      ← Finset.sum_mul, hks, des.povm_sum]
    congr 1; exact congrArg Complex.re htrB
  · simp_rw [hkv_term, ← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum,
      ← Finset.sum_mul, hsk, des.povm_sum]
    congr 1; exact congrArg Complex.re htrA

private theorem gen_hasSampleMarginal_of_refinesSample {D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {rL : TC.Lens R (TC.Dat k)} {hrL : rL.Lawful}
    {S : TC.Sectors k D} {p : ℝ} {H Y : LC.PIdx k} {θ : LC.Theta2 k}
    (bs : BSlotData P R rL hrL S p H Y θ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (des : Design (TC.Dat k)) {Rec : Fin P.L → Type} [∀ j, Fintype (Rec j)]
    (dev : RecDevice P.L (LC.Lab2 k ⊕ LC.Lab2 k) Rec)
    (samp : ∀ j, Rec j → SampleRec des) (href : RefinesSample des dev samp) (ℓ : SampleList) :
    HasSampleMarginal des (genDevLaw P dev bs hp ψ hψ) samp P.pattern ℓ := by
  intro i r _
  let Q := genDevLaw P dev bs hp ψ hψ
  let pair := envPairState P i (bs.slotOps i *ᵥ genDevHistory P dev bs ψ r i)
  let ρ₀ := match ℓ with
    | .uA => QIT.partialTraceB pair
    | .uB => QIT.partialTraceB pair
    | .v  => QIT.partialTraceA pair
  let ρ : CMatrix (TC.Dat k) := (((Q.prefixMass i r)⁻¹ : ℝ) : ℂ) • ρ₀
  refine ⟨ρ, ?_, ?_, ?_⟩
  · have hρ₀ : ρ₀.PosSemidef := by
      cases ℓ
      · exact QIT.partialTraceB_posSemidef (envPairState_posSemidef P i _)
      · exact QIT.partialTraceB_posSemidef (envPairState_posSemidef P i _)
      · exact QIT.partialTraceA_posSemidef (envPairState_posSemidef P i _)
    exact hρ₀.smul (Complex.zero_le_real.2 (inv_nonneg.2 (Q.prefixMass_nonneg i r)))
  · have htr_eq : ρ₀.trace.re = pair.trace.re := by
      cases ℓ <;> simp [ρ₀, QIT.partialTraceA_trace, QIT.partialTraceB_trace]
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, htr_eq]
    by_cases hpm : Q.prefixMass i r = 0
    · simp [hpm]
    · have hpm_pos : 0 < Q.prefixMass i r :=
        lt_of_le_of_ne (Q.prefixMass_nonneg i r) (Ne.symm hpm)
      have hpair_le : pair.trace.re ≤ Q.prefixMass i r := by
        refine (trace_envPairState_le P i _).trans ?_
        rw [genDevLaw_prefixMass]
        have hiso : (bs.slotOps i)ᴴ * bs.slotOps i = LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) i := by
          cases hi : P.pattern i
          · rw [bs.hA_slot i hi]
            let l₀ : LC.Lab2 k := LC.Lab2.ord 0 (fun _ => 0) (fun _ => 0)
            let dVB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ :=
              Matrix.of fun q d' => if q.1 = d' ∧ q.2 = l₀ then 1 else 0
            have hdVB : dVBᴴ * dVB = 1 := by
              ext d₁ d₂; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dVB,
                Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
              rw [Finset.sum_eq_single d₁]
              · rw [Finset.sum_eq_single l₀]
                · by_cases h : d₁ = d₂ <;> simp [h]
                · intro l _ hl; simp [hl]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro d _ hd; exact Finset.sum_eq_zero fun _ _ => by simp [hd]
              · intro h; exact absurd (Finset.mem_univ _) h
            have heq : LC.slotOp P R (LC.boxA2 S p 0 H Y θ) 0 i =
                LC.slotOp P R (LC.boxA2 S p 0 H Y θ) dVB i := by
              ext ω' ω; simp only [LC.slotOp_apply]
              split_ifs
              · cases ω'.2.2 i with
                | none => rfl
                | some l => cases l <;> simp [TC.Protocol.slotKraus, hi]
              · rfl
            rw [heq]
            exact LC.slotOp_adj_mul P _ _ (LC.boxA2_iso S hp (by norm_num) H Y θ) hdVB i
          · exact bs.hB_iso i hi
        have hbw : LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) i *ᵥ genDevHistory P dev bs ψ r i =
            genDevHistory P dev bs ψ r i := by
          funext ω; rw [LC.blankProj_mulVec_apply]; split_ifs with h
          · rfl
          · exact (genDevHistory_blank_aux P dev bs ψ r i i le_rfl ω h).symm
        have hsq : ∀ v : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ,
            ((∑ ω, ‖v ω‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := fun v => by
          simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
        apply le_of_eq; apply Complex.ofReal_injective
        rw [hsq, hsq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          show (bs.slotOps i)ᴴ * bs.slotOps i = LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) i from hiso, hbw]
      calc (Q.prefixMass i r)⁻¹ * pair.trace.re
          ≤ (Q.prefixMass i r)⁻¹ * Q.prefixMass i r := by gcongr
        _ = 1 := inv_mul_cancel₀ hpm_pos.ne'
  · exact fun k₀ => gen_condProb_activeEvent_eq P bs hp ψ hψ des dev samp href ℓ i r k₀

private theorem signedFDir_survHit_conjTranspose_mul (des : Design (TC.Dat k))
    (pat : Fin L → Bool) (a : ℝ) {q w : TC.Dat k → ℂ} (hq : star q ⬝ᵥ q = 1)
    (hw : star w ⬝ᵥ w = 1) (s : Fin L) (r : Fin L → SignedFDirRec des)
    (f : Fin 2) (hpat : pat s = false) :
    let ps := signedFProb des pat a s (fun j => (r j).sample)
    let M := Matrix.vecMulVec w (star w) ⊗ₖ Matrix.vecMulVec q (star q)
    (signedFDirKraus des pat a q w s r (.survHit f))ᴴ *
        signedFDirKraus des pat a q w s r (.survHit f) =
      ordSignProj k false f *
        ordPairOp false (((ps / 32 : ℝ) : ℂ) •
          ((Cu des pat a s (fun j => (r j).sample) ⊗ₖ Cv des pat a s (fun j => (r j).sample)) * M *
            (Cu des pat a s (fun j => (r j).sample) ⊗ₖ Cv des pat a s (fun j => (r j).sample)))) := by
  intro ps M
  set rs := fun j => (r j).sample
  have hCu := (Cu_posDef des pat a s rs).posSemidef.isHermitian.eq
  have hCv := (Cv_posDef des pat a s rs).posSemidef.isHermitian.eq
  have hPw := (Matrix.posSemidef_vecMulVec_self_star w).isHermitian.eq
  have hPq := (Matrix.posSemidef_vecMulVec_self_star q).isHermitian.eq
  have hPw2 : Matrix.vecMulVec w (star w) * Matrix.vecMulVec w (star w) =
      Matrix.vecMulVec w (star w) := by rw [Matrix.vecMulVec_mul_vecMulVec, hw, one_smul]
  have hPq2 : Matrix.vecMulVec q (star q) * Matrix.vecMulVec q (star q) =
      Matrix.vecMulVec q (star q) := by rw [Matrix.vecMulVec_mul_vecMulVec, hq, one_smul]
  have hps0 : 0 ≤ ps := div_nonneg (mul_nonneg (ci_nonneg des pat a s rs) (sq_nonneg _))
    (by unfold cF; norm_num)
  have hcore :
      (signedFDirStepKraus des w (.survHit f) *
        signedFStepKraus des pat a q s rs (.survive f))ᴴ *
      (signedFDirStepKraus des w (.survHit f) *
        signedFStepKraus des pat a q s rs (.survive f)) =
      ordSignProj k false f *
        ordPairOp false (((ps / 16 : ℝ) : ℂ) •
          ((Cu des pat a s rs ⊗ₖ Cv des pat a s rs) * M *
            (Cu des pat a s rs ⊗ₖ Cv des pat a s rs))) := by
    simp only [signedFDirStepKraus, liftList, signedFStepKraus, hpat, ite_true,
      Matrix.conjTranspose_mul, (ordSignProj_isHermitian k false f).eq,
      ordPairOp_conjTranspose, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hCu, hCv, hPw, hPq,
      ordPairOp_smul]
    -- Commute `ordSignProj` out and combine `ordPairOp` factors.
    have hc1 := (commute_ordSignProj_ordPairOp false false f
      (Matrix.vecMulVec w (star w) ⊗ₖ (1 : CMatrix (TC.Dat k)))).eq
    have hc2 := (commute_ordSignProj_ordPairOp false false f
      (Cu des pat a s rs ⊗ₖ (Matrix.vecMulVec q (star q) * Cv des pat a s rs))).eq
    have hc3 := (commute_ordSignProj_ordPairOp false false f
      (Cu des pat a s rs ⊗ₖ (Cv des pat a s rs * Matrix.vecMulVec q (star q)))).eq
    have hP2 : ordSignProj k false f * ordSignProj k false f = ordSignProj k false f := by
      rw [ordSignProj_mul_ordSignProj, if_pos rfl]
    set O₁ : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
      ordPairOp false (Cu des pat a s rs ⊗ₖ (Cv des pat a s rs * Matrix.vecMulVec q (star q)))
    set O₂ : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
      ordPairOp false (Cu des pat a s rs ⊗ₖ (Matrix.vecMulVec q (star q) * Cv des pat a s rs))
    set W : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
      ordPairOp false (Matrix.vecMulVec w (star w) ⊗ₖ (1 : CMatrix (TC.Dat k)))
    set Pf : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) := ordSignProj k false f
    set c : ℂ := ((Real.sqrt ps / 4 : ℝ) : ℂ)
    have hcW : Commute Pf W := commute_ordSignProj_ordPairOp false false f _
    have hcO1 : Commute Pf O₁ := commute_ordSignProj_ordPairOp false false f _
    have hO₁ : c • O₁ * Pf * W * (W * (Pf * (c • O₂))) =
        (c * c) • (O₁ * (Pf * (W * (W * (Pf * O₂))))) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    have hrear : O₁ * (Pf * (W * (W * (Pf * O₂)))) = Pf * (O₁ * (W * W * O₂)) := by
      calc O₁ * (Pf * (W * (W * (Pf * O₂))))
          = O₁ * (Pf * (W * (Pf * (W * O₂)))) := by rw [← Matrix.mul_assoc W Pf, ← hcW.eq, Matrix.mul_assoc]
        _ = O₁ * (Pf * (Pf * (W * (W * O₂)))) := by rw [← Matrix.mul_assoc W Pf, ← hcW.eq, Matrix.mul_assoc]
        _ = O₁ * (Pf * (W * (W * O₂))) := by rw [← Matrix.mul_assoc Pf Pf, hP2]
        _ = Pf * (O₁ * (W * W * O₂)) := by
            rw [← Matrix.mul_assoc O₁ Pf, ← hcO1.eq, Matrix.mul_assoc, Matrix.mul_assoc W W]
    change c • O₁ * Pf * W * (W * (Pf * (c • O₂))) = _
    rw [hO₁, hrear, ← Matrix.mul_smul]
    have hcc : c * c = ((ps / 16 : ℝ) : ℂ) := by
      dsimp only [c]; rw [← Complex.ofReal_mul]
      congr 1; have := Real.mul_self_sqrt hps0; nlinarith
    rw [hcc]
    have hsm : ((ps / 16 : ℝ) : ℂ) • (O₁ * (W * W * O₂)) =
        ordPairOp false (((ps / 16 : ℝ) : ℂ) • ((Cu des pat a s rs ⊗ₖ Cv des pat a s rs) * M *
          (Cu des pat a s rs ⊗ₖ Cv des pat a s rs))) := by
      rw [ordPairOp_smul]; congr 1
      dsimp only [O₁, O₂, W, M]
      rw [← ordPairOp_mul, ← ordPairOp_mul, ← ordPairOp_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul]
      congr 1
      refine congrArg₂ (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2)) ?_ ?_
      · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Matrix.vecMulVec w (star w)) (Matrix.vecMulVec w (star w)), hPw2]
      · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Matrix.vecMulVec q (star q)) (Matrix.vecMulVec q (star q)), hPq2]
    rw [hsm, ordPairOp_smul]
  calc (signedFDirKraus des pat a q w s r (.survHit f))ᴴ *
          signedFDirKraus des pat a q w s r (.survHit f)
      = (regKraus des none)ᴴ *
          ((signedFDirStepKraus des w (.survHit f) *
            signedFStepKraus des pat a q s rs (.survive f))ᴴ *
          (signedFDirStepKraus des w (.survHit f) *
            signedFStepKraus des pat a q s rs (.survive f))) *
          regKraus des none := by
        have hrs_eq : (fun j => (SignedFDirRec.toSignedF (r j)).sample) = rs := by
          funext j; cases h : r j <;> simp [h, rs, SignedFDirRec.toSignedF, SignedFRec.sample, SignedFDirRec.sample]
        rw [show signedFDirKraus des pat a q w s r (.survHit f) =
            signedFDirStepKraus des w (.survHit f) *
              signedFStepKraus des pat a q s rs (.survive f) * regKraus des none by
          dsimp only [signedFDirKraus, signedFKraus]
          rw [hrs_eq, ← Matrix.mul_assoc]; rfl]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
          (ordSignProj k false f *
            ordPairOp false (((ps / 16 : ℝ) : ℂ) •
              ((Cu des pat a s rs ⊗ₖ Cv des pat a s rs) * M *
                (Cu des pat a s rs ⊗ₖ Cv des pat a s rs)))) := by
        rw [hcore]
        have hl := ordPairOp_mul_regKraus_none des false
          (((ps / 16 : ℝ) : ℂ) • ((Cu des pat a s rs ⊗ₖ Cv des pat a s rs) * M *
            (Cu des pat a s rs ⊗ₖ Cv des pat a s rs)))
        have hr : (regKraus des none)ᴴ * ordPairOp false 1 =
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ordPairOp false 1 := by
          have := congrArg Matrix.conjTranspose (ordPairOp_mul_regKraus_none des false 1)
          simpa [Matrix.conjTranspose_mul, (ordPairOp_one_isHermitian false).eq] using this
        rw [Matrix.mul_assoc (regKraus des none)ᴴ, Matrix.mul_assoc (ordSignProj k false f), hl,
          Matrix.mul_smul, Matrix.mul_smul]
        rw [← Matrix.mul_assoc (regKraus des none)ᴴ,
          show (regKraus des none)ᴴ * ordSignProj k false f =
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ordSignProj k false f by
              have hP : ordSignProj k false f = ordPairOp false 1 * ordSignProj k false f := by
                ext c₁ c₂; simp only [ordPairOp_apply, ordSignProj, Matrix.mul_apply,
                  Matrix.diagonal_apply]
                rw [Finset.sum_eq_single c₂]
                · cases hc₁ : ordPart c₁ with
                  | none => simp [hc₁]
                  | some x₁ => rcases x₁ with ⟨b₁, f₁, u₁, v₁⟩; cases hc₂ : ordPart c₂ with
                    | none =>
                      have hne : c₁ ≠ c₂ := fun h => by rw [h, hc₂] at hc₁; cases hc₁
                      simp [hc₁, hc₂, hne]
                    | some x₂ =>
                      rcases x₂ with ⟨b₂, f₂, u₂, v₂⟩
                      by_cases h12 : c₁ = c₂
                      · subst h12; rw [hc₁] at hc₂; cases hc₂; simp; split_ifs <;> simp_all
                      · simp only [h12, ↓reduceIte, mul_zero]
                        by_cases hm : b₁ = false ∧ b₂ = false ∧ f₁ = f₂
                        · rcases hm with ⟨hb1, hb2, hf12⟩
                          subst hb1; subst hb2; subst hf12
                          have he1 : c₁ = some (Sum.inl (.ord f₁ u₁ v₁)) := by
                            cases c₁ with | none => simp [ordPart] at hc₁ | some l =>
                              cases l <;> rename_i a' <;> cases a' <;> simp [ordPart] at hc₁ ⊢
                              exact ⟨hc₁.1, hc₁.2.1, hc₁.2.2⟩
                          have he2 : c₂ = some (Sum.inl (.ord f₁ u₂ v₂)) := by
                            cases c₂ with | none => simp [ordPart] at hc₂ | some l =>
                              cases l <;> rename_i a' <;> cases a' <;> simp [ordPart] at hc₂ ⊢
                              exact ⟨hc₂.1, hc₂.2.1, hc₂.2.2⟩
                          have hne : (u₁, v₁) ≠ (u₂, v₂) := fun hp =>
                            h12 (by rw [he1, he2]; cases hp; rfl)
                          simp [Matrix.one_apply, hne]
                        · simp [hm]
                · intro d _ hd; simp [hd]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hP, ← Matrix.mul_assoc, hr, Matrix.smul_mul]]
        simp only [Matrix.smul_mul, smul_smul]
    _ = _ := by
        rw [show ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by
              have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
              rw [← mul_inv, ← Complex.ofReal_mul, this]; push_cast; rfl]
        rw [← Matrix.mul_smul, ← ordPairOp_smul, smul_smul, ← Complex.ofReal_mul]
        congr 3; ring

private theorem trace_ordSignProj_ordPairOp_mul_regState {k D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (i : Fin P.L) (hpat : P.pattern i = false) (f : Fin 2)
    (A : CMatrix (TC.Dat k × TC.Dat k))
    (w' : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    (ordSignProj k false f * ordPairOp false A *
      regState (X := Fin D × P.Mem) (R := R) i w').trace =
    (A * pairState P i f w').trace := by
  have hemb : ∀ (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      (ordSignProj k false f * ordPairOp false A) c' c =
      ∑ p' : TC.Dat k × TC.Dat k, ∑ p : TC.Dat k × TC.Dat k,
        if c' = some (Sum.inl (.ord f p'.1 p'.2)) ∧
            c = some (Sum.inl (.ord f p.1 p.2)) then A p' p else 0 := by
    intro c' c
    rw [Matrix.mul_apply, Finset.sum_eq_single c']
    · simp only [ordSignProj, Matrix.diagonal_apply_eq, ordPairOp_apply]
      cases hc' : ordPart c' with
      | none =>
        simp; symm; refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun p _ => ?_
        split_ifs with h1'
        · rw [h1'.1] at hc'; simp [ordPart] at hc'
        · rfl
      | some q' =>
        rcases q' with ⟨s', f', u', v'⟩
        cases hc : ordPart c with
        | none =>
          simp; symm; refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun p _ => ?_
          split_ifs with h1'
          · rw [h1'.2] at hc; simp [ordPart] at hc
          · rfl
        | some q =>
          rcases q with ⟨s, f₀, u, v⟩
          by_cases hmatch : s' = false ∧ s = false ∧ f' = f ∧ f₀ = f
          · rcases hmatch with ⟨hs', hs, hf', hf₀⟩
            subst hs'; subst hs; subst hf'
            have hc'_eq : c' = some (Sum.inl (.ord f₀ u' v')) := by
              cases c' with | none => simp [ordPart] at hc' | some l =>
                cases l <;> rename_i a' <;> cases a' <;> simp [ordPart] at hc' ⊢
                exact ⟨hc'.1.trans hf₀.symm, hc'.2.1, hc'.2.2⟩
            have hc_eq : c = some (Sum.inl (.ord f₀ u v)) := by
              cases c with | none => simp [ordPart] at hc | some l =>
                cases l <;> rename_i a' <;> cases a' <;> simp [ordPart] at hc ⊢
                exact ⟨hc.1, hc.2.1, hc.2.2⟩
            subst hc'_eq; subst hc_eq; subst hf₀
            simp only [and_self, ↓reduceIte, one_mul]
            rw [Finset.sum_eq_single (u', v')]
            · rw [Finset.sum_eq_single (u, v)]
              · simp
              · intro p _ hp; split_ifs with h'
                · exfalso; simp only [Option.some.injEq, Sum.inl.injEq, LC.Lab2.ord.injEq, true_and] at h'
                  exact hp (Prod.ext h'.1.symm h'.2.symm)
                · rfl
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro p' _ hp'; refine Finset.sum_eq_zero fun p _ => ?_
              split_ifs with h'
              · exfalso; simp only [Option.some.injEq, Sum.inl.injEq, LC.Lab2.ord.injEq, true_and] at h'
                exact hp' (Prod.ext h'.1.1.symm h'.1.2.symm)
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hlhs : (if s' = false ∧ f' = f then (1 : ℂ) else 0) *
                (if s' = false ∧ s = false ∧ f' = f₀ then A (u', v') (u, v) else 0) = 0 := by
              by_cases h1' : s' = false ∧ f' = f
              · have h2' : ¬(s' = false ∧ s = false ∧ f' = f₀) := fun h =>
                  hmatch ⟨h1'.1, h.2.1, h1'.2, h.2.2.symm.trans h1'.2⟩
                rw [if_neg h2', mul_zero]
              · rw [if_neg h1', zero_mul]
            rw [hlhs]; symm; refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun p _ => ?_
            split_ifs with h1'
            · have e1 := congrArg ordPart h1'.1; have e2 := congrArg ordPart h1'.2
              rw [hc'] at e1; rw [hc] at e2; simp [ordPart] at e1 e2
              exact absurd ⟨e1.1, e2.1, e1.2.1, e2.2.1⟩ hmatch
            · rfl
    · intro d _ hd; rw [ordSignProj, Matrix.diagonal_apply_ne _ hd.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hswap : ∀ F : Option (LC.Lab2 k ⊕ LC.Lab2 k) → Option (LC.Lab2 k ⊕ LC.Lab2 k) →
      (TC.Dat k × TC.Dat k) → (TC.Dat k × TC.Dat k) → ℂ,
      ∑ c₁, ∑ c₂, ∑ p₁, ∑ p₂, F c₁ c₂ p₁ p₂ = ∑ p₁, ∑ p₂, ∑ c₁, ∑ c₂, F c₁ c₂ p₁ p₂ := fun F => by
    calc ∑ c₁, ∑ c₂, ∑ p₁, ∑ p₂, F c₁ c₂ p₁ p₂
        = ∑ c₁, ∑ p₁, ∑ c₂, ∑ p₂, F c₁ c₂ p₁ p₂ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p₁, ∑ c₁, ∑ c₂, ∑ p₂, F c₁ c₂ p₁ p₂ := Finset.sum_comm
      _ = ∑ p₁, ∑ c₁, ∑ p₂, ∑ c₂, F c₁ c₂ p₁ p₂ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p₁, ∑ p₂, ∑ c₁, ∑ c₂, F c₁ c₂ p₁ p₂ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hemb, Finset.sum_mul,
    pairState, Matrix.of_apply, sideLab, hpat]
  rw [hswap]
  refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (some (Sum.inl (.ord f p'.1 p'.2)))]
  · rw [Finset.sum_eq_single (some (Sum.inl (.ord f p.1 p.2)))]
    · simp
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c' _ hc'; exact Finset.sum_eq_zero fun c _ => by simp [hc']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Sign symmetry for `signedFDirDevice`** from `LAppRecord.pairState_A` (works for arbitrary
`BSlotData`). -/
theorem signedFDir_sign_balanced (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {q w : TC.Dat k → ℂ} (hq : star q ⬝ᵥ q = 1) (hw : star w ⬝ᵥ w = 1)
    (i : Fin P.L) (r : Fin P.L → SignedFDirRec des) :
    let dev := signedFDirDevice des P.pattern a ha hlam0 hlam8 hbd hq hw
    let Q := genDevLaw P dev bs hp ψ hψ
    Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit 0)) =
      Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit 1)) := by
  intro dev Q
  rw [genDevLaw_prefixMass_succ P dev bs hp ψ hψ i r (.survHit 0),
    genDevLaw_prefixMass_succ P dev bs hp ψ hψ i r (.survHit 1)]
  cases hpat : P.pattern i
  · have hK0 := signedFDir_survHit_conjTranspose_mul des P.pattern a hq hw i r 0 hpat
    have hK1 := signedFDir_survHit_conjTranspose_mul des P.pattern a hq hw i r 1 hpat
    change ((signedFDirKraus des P.pattern a q w i r (.survHit 0))ᴴ *
        signedFDirKraus des P.pattern a q w i r (.survHit 0) * _).trace.re =
      ((signedFDirKraus des P.pattern a q w i r (.survHit 1))ᴴ *
        signedFDirKraus des P.pattern a q w i r (.survHit 1) * _).trace.re
    rw [hK0, hK1,
      trace_ordSignProj_ordPairOp_mul_regState P i hpat 0,
      trace_ordSignProj_ordPairOp_mul_regState P i hpat 1, bs.hA_slot i hpat,
      pairState_A P S hp.2 H Y θ 0 hpat
        (genDevHistory_blank_aux P dev bs ψ r i i le_rfl) 0,
      pairState_A P S hp.2 H Y θ 0 hpat
        (genDevHistory_blank_aux P dev bs ψ r i i le_rfl) 1]
  · simp [dev, signedFDirDevice, signedFDirKraus, signedFKraus, signedFStepKraus, hpat,
      SignedFDirRec.toSignedF]

/-- **Conditional centering of `signedFHitDiff`** (`T_q^{(1)}`, works for arbitrary `BSlotData`). -/
theorem signedFDir_diff_condExp_zero (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {q w : TC.Dat k → ℂ} (hq : star q ⬝ᵥ q = 1) (hw : star w ⬝ᵥ w = 1)
    (i : Fin P.L) (r : Fin P.L → SignedFDirRec des) :
    let dev := signedFDirDevice des P.pattern a ha hlam0 hlam8 hbd hq hw
    let Q := genDevLaw P dev bs hp ψ hψ
    Q.condExp i (signedFHitDiff i) r = 0 := by
  intro dev Q
  have had : Records.DependsUpTo i (signedFHitDiff (des := des) i) := fun _ _ h => by
    simp [signedFHitDiff, h i le_rfl]
  rw [Q.condExp_eq_sum_update had r]
  have hsum : ∑ x : SignedFDirRec des,
      Q.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
        signedFHitDiff i (Function.update r i x) = 0 := by
    have hpt : ∀ x : SignedFDirRec des,
        Q.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
          signedFHitDiff i (Function.update r i x) =
        match x with
        | .survHit 0 => Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit 0))
        | .survHit 1 => -Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit 1))
        | _ => 0 := fun x => by
      cases x with
      | sampled _ _ => simp [signedFHitDiff]
      | discard => simp [signedFHitDiff]
      | survMiss _ => simp [signedFHitDiff]
      | survHit f => fin_cases f <;> simp [signedFHitDiff, LC.flowSign]
    simp_rw [hpt]
    have hred : ∑ x : SignedFDirRec des,
        (match x with
          | .survHit 0 => Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit 0))
          | .survHit 1 => -Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit 1))
          | _ => 0) =
        Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit 0)) -
        Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit 1)) := by
      have hf : ∑ x ∈ ({.survHit 0, .survHit 1} : Finset (SignedFDirRec des)),
          (match x with
            | .survHit 0 => Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit 0))
            | .survHit 1 => -Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit 1))
            | _ => 0) =
          Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit 0)) -
          Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit 1)) := by
        rw [Finset.sum_insert (by simp), Finset.sum_singleton]; ring
      rw [← hf]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      cases x with
      | sampled _ _ => rfl
      | discard => rfl
      | survMiss _ => rfl
      | survHit f => fin_cases f <;> simp at hx
    rw [hred, signedFDir_sign_balanced P bs des hp ψ hψ a ha hlam0 hlam8 hbd hq hw i r, sub_self]
  rw [hsum, zero_div]

/-- **Conditional centering of `signedFSurvDiff`** (`T_q^{(2)}`, works for arbitrary `BSlotData`). -/
theorem signedF_diff_condExp_zero (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {q : TC.Dat k → ℂ} (hq : star q ⬝ᵥ q = 1)
    (i : Fin P.L) (r : Fin P.L → SignedFRec des) :
    let dev := signedFDevice des P.pattern a ha hlam0 hlam8 hbd hq
    let Q := genDevLaw P dev bs hp ψ hψ
    Q.condExp i (signedFSurvDiff i) r = 0 := by
  intro dev Q
  have hbal : Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survive 0)) =
      Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survive 1)) := by
    rw [genDevLaw_prefixMass_succ P dev bs hp ψ hψ i r (.survive 0),
      genDevLaw_prefixMass_succ P dev bs hp ψ hψ i r (.survive 1)]
    cases hpat : P.pattern i
    · have hK : ∀ f : Fin 2, (dev.kraus i r (.survive f))ᴴ * dev.kraus i r (.survive f) =
          ordSignProj k false f * ordPairOp false
            (((signedFProb des P.pattern a i (fun j => (r j).sample) / 32 : ℝ) : ℂ) •
              ((Cu des P.pattern a i (fun j => (r j).sample) *
                Cu des P.pattern a i (fun j => (r j).sample)) ⊗ₖ
               (Cv des P.pattern a i (fun j => (r j).sample) * Matrix.vecMulVec q (star q) *
                Cv des P.pattern a i (fun j => (r j).sample)))) := fun f => by
        have hstep := signedFStepKraus_survive_conjTranspose_mul des P.pattern a hq i
          (fun j => (r j).sample) f hpat
        have hK_herm : (regKraus des none)ᴴ = regKraus des none := by
          ext c' c; simp only [regKraus, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
          by_cases h : c = c'
          · subst h; split_ifs <;> simp
          · simp [h, Ne.symm h]
        rw [show dev.kraus i r (.survive f) =
            signedFStepKraus des P.pattern a q i (fun j => (r j).sample) (.survive f) *
              regKraus des none from rfl,
          Matrix.conjTranspose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc (signedFStepKraus _ _ _ _ _ _ _)ᴴ _ (regKraus des none),
          hstep, hK_herm]
        ext c' c
        simp only [regKraus, ordSignProj, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal,
          ordPairOp_apply, Matrix.smul_apply, smul_eq_mul]
        cases hc' : ordPart c' with
        | none => simp
        | some p' => cases hc : ordPart c with
          | none => simp
          | some p =>
            simp only [Option.isSome_some, ↓reduceIte]
            have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
              rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
            split_ifs <;> simp [hsq2] <;> ring_nf <;>
              rw [show ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ by rw [sq, hsq2]] <;>
              push_cast <;> ring
      rw [hK 0, hK 1]
      rw [trace_ordSignProj_ordPairOp_mul_regState P i hpat 0,
        trace_ordSignProj_ordPairOp_mul_regState P i hpat 1, bs.hA_slot i hpat,
        pairState_A P S hp.2 H Y θ 0 hpat (genDevHistory_blank_aux P dev bs ψ r i i le_rfl) 0,
        pairState_A P S hp.2 H Y θ 0 hpat (genDevHistory_blank_aux P dev bs ψ r i i le_rfl) 1]
    · simp [dev, signedFDevice, signedFKraus, signedFStepKraus, hpat]
  have had : Records.DependsUpTo i (signedFSurvDiff (des := des) i) := fun _ _ h => by
    simp [signedFSurvDiff, h i le_rfl]
  rw [Q.condExp_eq_sum_update had r]
  have hsum : ∑ x : SignedFRec des,
      Q.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
        signedFSurvDiff i (Function.update r i x) =
      Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survive 0)) -
      Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survive 1)) := by
    have hf : ∑ x ∈ ({.survive 0, .survive 1} : Finset (SignedFRec des)),
        Q.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
          signedFSurvDiff i (Function.update r i x) =
        Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survive 0)) -
        Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survive 1)) := by
      rw [Finset.sum_insert (by simp), Finset.sum_singleton]
      simp [signedFSurvDiff, LC.flowSign]; ring
    rw [← hf]; symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    cases x with
    | sampled _ _ => simp [signedFSurvDiff]
    | discard => simp [signedFSurvDiff]
    | survive f => fin_cases f <;> simp at hx
  rw [hsum, hbal, sub_self, zero_div]

/-- **Joint-test hit probability upper bound** (`[H21]` (9)): passing `|w⟩⟨w|` on `u_s` and
`|q⟩⟨q|` on filtered `v_s` at an `A` slot is bounded by `(4 n)⁻¹` times the sum of the `.uA` and
`.v` conditional shadow expectations (giving `r = b`). -/
theorem signedFDir_hit_prob_le (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {q w : TC.Dat k → ℂ} (hq : star q ⬝ᵥ q = 1) (hw : star w ⬝ᵥ w = 1)
    (i : Fin P.L) (r : Fin P.L → SignedFDirRec des) :
    let dev := signedFDirDevice des P.pattern a ha hlam0 hlam8 hbd hq hw
    let Q := genDevLaw P dev bs hp ψ hψ
    Q.condProb i {r' | ∃ f : Fin 2, r' i = .survHit f} r ≤
      (4 * (2 : ℝ) ^ k)⁻¹ *
        (Q.condExp i (fun r' =>
            weightedTraceEst des P.pattern a .uA (Matrix.vecMulVec w (star w)) i
              (fun j => (r' j).sample)) r +
         Q.condExp i (fun r' =>
            weightedTraceEst des P.pattern a .v (Matrix.vecMulVec q (star q)) i
              (fun j => (r' j).sample)) r) := by
  intro dev Q
  have hZ1 : (Matrix.vecMulVec w (star w)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star w
  have hZ2 : (Matrix.vecMulVec q (star q)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star q
  have href := signedFDirDevice_refinesSample des P.pattern a ha hlam0 hlam8 hbd hq hw
  have hmar1 := gen_hasSampleMarginal_of_refinesSample P bs hp ψ hψ des dev _ href .uA
  have hmar2 := gen_hasSampleMarginal_of_refinesSample P bs hp ψ hψ des dev _ href .v
  by_cases hpm : Q.prefixMass i r = 0
  · rw [Records.condProb, Q.condExp_of_prefixMass_eq_zero hpm]
    exact mul_nonneg (by positivity) (add_nonneg
      (condExp_weightedTraceEst_nonneg des Q _ P.pattern a .uA hmar1 hZ1 i r)
      (condExp_weightedTraceEst_nonneg des Q _ P.pattern a .v hmar2 hZ2 i r))
  · have hpm_pos : 0 < Q.prefixMass i r := lt_of_le_of_ne (Q.prefixMass_nonneg i r) (Ne.symm hpm)
    cases hpat : P.pattern i
    · have hprob : Q.condProb i {r' | ∃ f : Fin 2, r' i = .survHit f} r =
          (Q.prefixMass i r)⁻¹ * ∑ f : Fin 2, Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit f)) := by
        have had : Records.DependsUpTo i (fun r' : (j : Fin P.L) → SignedFDirRec des =>
            ({r' | ∃ f : Fin 2, r' i = .survHit f}).indicator (fun _ => (1 : ℝ)) r') := fun r₁ r₂ h => by
          by_cases hm : ∃ f : Fin 2, r₁ i = .survHit f <;> simp [hm, h i le_rfl, Set.indicator]
        rw [Records.condProb, Q.condExp_eq_sum_update had r, div_eq_inv_mul]; congr 1
        rw [show ∑ f : Fin 2, Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit f)) =
            ∑ x ∈ ({.survHit 0, .survHit 1} : Finset (SignedFDirRec des)),
              Q.prefixMass ((i : ℕ) + 1) (Function.update r i x) by
          rw [Finset.sum_insert (by simp), Finset.sum_singleton, Fin.sum_univ_two]]
        symm
        calc ∑ x ∈ ({.survHit 0, .survHit 1} : Finset (SignedFDirRec des)),
              Q.prefixMass ((i : ℕ) + 1) (Function.update r i x)
            = ∑ x ∈ ({.survHit 0, .survHit 1} : Finset (SignedFDirRec des)),
                Q.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
                  ({r' | ∃ f : Fin 2, r' i = .survHit f}).indicator (fun _ => (1 : ℝ)) (Function.update r i x) :=
              Finset.sum_congr rfl fun x hx => by
                rcases Finset.mem_insert.1 hx with rfl | hx'
                · simp [Set.indicator]
                · rw [Finset.mem_singleton.1 hx']; simp [Set.indicator]
          _ = _ := Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by
                cases x with
                | sampled _ _ => simp [Set.indicator]
                | discard => simp [Set.indicator]
                | survMiss _ => simp [Set.indicator]
                | survHit f => fin_cases f <;> simp at hx
      set rs := fun j => (r j).sample
      set ps := signedFProb des P.pattern a i rs
      have hps_mem := signedFProb_mem_Icc des P.pattern a ha hlam0 hlam8 hbd i rs
      set w' := bs.slotOps i *ᵥ genDevHistory P dev bs ψ r i
      set M := Matrix.vecMulVec w (star w) ⊗ₖ Matrix.vecMulVec q (star q)
      set Cu_i := Cu des P.pattern a i rs
      set Cv_i := Cv des P.pattern a i rs
      have hLHS_eq : ∑ f : Fin 2, Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit f)) =
          (ps / 32) * (((Cu_i ⊗ₖ Cv_i) * M * (Cu_i ⊗ₖ Cv_i)) * envPairState P i w').trace.re := by
        have hsum_f : ∑ f : Fin 2, Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit f)) =
            ∑ f : Fin 2, (ps / 32) * (((Cu_i ⊗ₖ Cv_i) * M * (Cu_i ⊗ₖ Cv_i)) * pairState P i f w').trace.re := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [genDevLaw_prefixMass_succ P dev bs hp ψ hψ i r (.survHit f),
            show dev.kraus i r (.survHit f) = signedFDirKraus des P.pattern a q w i r (.survHit f) from rfl,
            signedFDir_survHit_conjTranspose_mul des P.pattern a hq hw i r f hpat,
            trace_ordSignProj_ordPairOp_mul_regState P i hpat f,
            Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        rw [hsum_f, ← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, envPairState]
      have henv_eq : envPairState P i w' =
          ((2 ^ k : ℝ) : ℂ)⁻¹ •
            (((1 - p : ℝ) : ℂ) • (pathState P S .zero (fun _ => 1) (genDevHistory P dev bs ψ r i) ⊗ₖ 1) +
             (1 : CMatrix (TC.Dat k)) ⊗ₖ pathState P S .one (fun _ => 1) (genDevHistory P dev bs ψ r i)) := by
        have hρ_eq : ∀ f : Fin 2, pairState P i f w' =
            ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ •
              (((1 - p : ℝ) : ℂ) • (pathState P S .zero (fun _ => 1) (genDevHistory P dev bs ψ r i) ⊗ₖ 1) +
               (1 : CMatrix (TC.Dat k)) ⊗ₖ pathState P S .one (fun _ => 1) (genDevHistory P dev bs ψ r i)) := fun f => by
          rw [show w' = LC.slotOp P R (LC.boxA2 S p 0 H Y θ) 0 i *ᵥ genDevHistory P dev bs ψ r i by
            simp [w', bs.hA_slot i hpat]]
          exact pairState_A P S hp.2 H Y θ 0 hpat (genDevHistory_blank_aux P dev bs ψ r i i le_rfl) f
        rw [envPairState, Fin.sum_univ_two, hρ_eq 0, hρ_eq 1, ← add_smul,
          show ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ + ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ = ((2 ^ k : ℝ) : ℂ)⁻¹ by
            have : ((2 ^ k : ℝ) : ℂ) ≠ 0 := by positivity
            push_cast; field_simp [this]; ring]
      have hjb := joint_state_bound hp.2
        (pathState_posSemidef P S .zero (fun _ : Fin 2 => (1 : CMatrix (TC.Dat k)))
          (genDevHistory P dev bs ψ r i))
        (pathState_posSemidef P S .one (fun _ : Fin 2 => (1 : CMatrix (TC.Dat k)))
          (genDevHistory P dev bs ψ r i))
        (Cu_posDef des P.pattern a i rs).posSemidef
        (by
          have h := (neg_smul_one_le_of_norm_le (Cu_posDef des P.pattern a i rs).posSemidef.isHermitian
            (norm_Cu_le des P.pattern a i rs)).2
          simpa using h)
        (Cv_posDef des P.pattern a i rs).posSemidef
        (by
          have h := (neg_smul_one_le_of_norm_le (Cv_posDef des P.pattern a i rs).posSemidef.isHermitian
            (norm_Ci_le des P.pattern a .v i rs)).2
          simpa using h)
        (kronecker_posSemidef hZ1 hZ2)
      rw [← henv_eq] at hjb
      haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
      have htrB_M : QIT.partialTraceB M = Matrix.vecMulVec w (star w) := by
        change QIT.partialTraceB (Matrix.kronecker (Matrix.vecMulVec w (star w)) (Matrix.vecMulVec q (star q))) = _
        rw [QIT.partialTraceB_kronecker,
          show (Matrix.vecMulVec q (star q)).trace = 1 by rw [Matrix.trace_vecMulVec, dotProduct_comm, hq]]
        exact QIT.matrixScale_one _
      have htrA_M : QIT.partialTraceA M = Matrix.vecMulVec q (star q) := by
        change QIT.partialTraceA (Matrix.kronecker (Matrix.vecMulVec w (star w)) (Matrix.vecMulVec q (star q))) = _
        rw [QIT.partialTraceA_kronecker,
          show (Matrix.vecMulVec w (star w)).trace = 1 by rw [Matrix.trace_vecMulVec, dotProduct_comm, hw]]
        exact QIT.matrixScale_one _
      rw [htrB_M, htrA_M] at hjb
      have hce_u : Q.condExp i (fun r' => weightedTraceEst des P.pattern a .uA (Matrix.vecMulVec w (star w)) i (fun j => (r' j).sample)) r =
          (2 * Q.prefixMass i r)⁻¹ * (Matrix.vecMulVec w (star w) * (Cu_i * QIT.partialTraceB (envPairState P i w') * Cu_i)).trace.re := by
        have h := condExp_weightedTraceEst_eq_of_marginal des Q (fun _ x => x.sample) P.pattern a .uA
          (Matrix.vecMulVec w (star w)) i r
          ((QIT.partialTraceB_posSemidef (envPairState_posSemidef P i w')).smul
            (Complex.zero_le_real.2 (inv_nonneg.2 hpm_pos.le)))
          (fun k₀ => gen_condProb_activeEvent_eq P bs hp ψ hψ des dev _ href .uA i r k₀)
        rw [h, if_pos (by simp [inList, hpat]), if_neg (by simp [hpat])]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
          Complex.re_ofReal_mul, Cu_i, Cu, uList, hpat, Bool.false_eq_true, ite_false]; ring
      have hce_v : Q.condExp i (fun r' => weightedTraceEst des P.pattern a .v (Matrix.vecMulVec q (star q)) i (fun j => (r' j).sample)) r =
          (2 * Q.prefixMass i r)⁻¹ * (Matrix.vecMulVec q (star q) * (Cv_i * QIT.partialTraceA (envPairState P i w') * Cv_i)).trace.re := by
        have h := condExp_weightedTraceEst_eq_of_marginal des Q (fun _ x => x.sample) P.pattern a .v
          (Matrix.vecMulVec q (star q)) i r
          ((QIT.partialTraceA_posSemidef (envPairState_posSemidef P i w')).smul
            (Complex.zero_le_real.2 (inv_nonneg.2 hpm_pos.le)))
          (fun k₀ => gen_condProb_activeEvent_eq P bs hp ψ hψ des dev _ href .v i r k₀)
        rw [h, if_pos (by simp [inList, hpat]), if_neg (by simp [hpat])]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
          Complex.re_ofReal_mul, Cv_i, Cv]; ring
      rw [hprob, hLHS_eq, hce_u, hce_v]
      have htr_nn : ∀ (v : TC.Dat k → ℂ) {B : CMatrix (TC.Dat k)}, B.PosSemidef →
          0 ≤ (Matrix.vecMulVec v (star v) * B).trace.re := fun v B hB => by
        have htr : (Matrix.vecMulVec v (star v) * B).trace = star v ⬝ᵥ (B *ᵥ v) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
            Matrix.mulVec, dotProduct, Pi.star_apply]
          rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun i _ => by ring
        rw [htr]; exact (RCLike.nonneg_iff.1 (hB.dotProduct_mulVec_nonneg v)).1
      have hRHS_nn : 0 ≤ (Matrix.vecMulVec w (star w) * (Cu_i * QIT.partialTraceB (envPairState P i w') * Cu_i)).trace.re +
          (Matrix.vecMulVec q (star q) * (Cv_i * QIT.partialTraceA (envPairState P i w') * Cv_i)).trace.re := by
        have ht1 : 0 ≤ (Matrix.vecMulVec w (star w) * (Cu_i * QIT.partialTraceB (envPairState P i w') * Cu_i)).trace.re := by
          have h := (QIT.partialTraceB_posSemidef (envPairState_posSemidef P i w')).conjTranspose_mul_mul_same Cu_i
          have hh : Cu_iᴴ = Cu_i := (Cu_posDef des P.pattern a i rs).posSemidef.isHermitian.eq
          rw [hh] at h
          exact htr_nn w h
        have ht2 : 0 ≤ (Matrix.vecMulVec q (star q) * (Cv_i * QIT.partialTraceA (envPairState P i w') * Cv_i)).trace.re := by
          have h := (QIT.partialTraceA_posSemidef (envPairState_posSemidef P i w')).conjTranspose_mul_mul_same Cv_i
          have hh : Cv_iᴴ = Cv_i := (Cv_posDef des P.pattern a i rs).posSemidef.isHermitian.eq
          rw [hh] at h
          exact htr_nn q h
        linarith
      calc (Q.prefixMass i r)⁻¹ * ((ps / 32) * (((Cu_i ⊗ₖ Cv_i) * M * (Cu_i ⊗ₖ Cv_i)) * envPairState P i w').trace.re)
          ≤ (Q.prefixMass i r)⁻¹ * ((ps / 32) * ((4 / (2 : ℝ) ^ k) *
              ((Matrix.vecMulVec w (star w) * (Cu_i * QIT.partialTraceB (envPairState P i w') * Cu_i)).trace.re +
               (Matrix.vecMulVec q (star q) * (Cv_i * QIT.partialTraceA (envPairState P i w') * Cv_i)).trace.re))) := by
            have := hps_mem.1; gcongr
        _ = ps * ((4 * (2 : ℝ) ^ k)⁻¹ *
              ((2 * Q.prefixMass i r)⁻¹ * (Matrix.vecMulVec w (star w) * (Cu_i * QIT.partialTraceB (envPairState P i w') * Cu_i)).trace.re +
               (2 * Q.prefixMass i r)⁻¹ * (Matrix.vecMulVec q (star q) * (Cv_i * QIT.partialTraceA (envPairState P i w') * Cv_i)).trace.re)) := by
            have hn : (2 : ℝ) ^ k ≠ 0 := by positivity
            have hp_ne : Q.prefixMass i r ≠ 0 := hpm_pos.ne'
            field_simp [hn, hp_ne]; ring
        _ ≤ 1 * _ := by
            refine mul_le_mul_of_nonneg_right hps_mem.2 (mul_nonneg (by positivity) ?_)
            rw [← mul_add]
            exact mul_nonneg (inv_nonneg.2 (mul_nonneg (by norm_num) hpm_pos.le)) hRHS_nn
        _ = _ := one_mul _
    · have hprob : Q.condProb i {r' | ∃ f : Fin 2, r' i = .survHit f} r = 0 := by
        have had : Records.DependsUpTo i (fun r' : (j : Fin P.L) → SignedFDirRec des =>
            ({r' | ∃ f : Fin 2, r' i = .survHit f}).indicator (fun _ => (1 : ℝ)) r') := fun r₁ r₂ h => by
          by_cases hm : ∃ f : Fin 2, r₁ i = .survHit f <;> simp [hm, h i le_rfl, Set.indicator]
        rw [Records.condProb, Q.condExp_eq_sum_update had r]
        have hs : ∑ x : SignedFDirRec des, Q.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
              ({r' | ∃ f : Fin 2, r' i = .survHit f}).indicator (fun _ => (1 : ℝ)) (Function.update r i x) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          cases x with
          | sampled _ _ => simp [Set.indicator]
          | discard => simp [Set.indicator]
          | survMiss _ => simp [Set.indicator]
          | survHit f =>
            have hmem : Function.update r i (.survHit f) ∈
                {r' : (j : Fin P.L) → SignedFDirRec des | ∃ f : Fin 2, r' i = .survHit f} := ⟨f, by simp⟩
            rw [Set.indicator_of_mem hmem, mul_one, genDevLaw_prefixMass_succ]
            simp [dev, signedFDirDevice, signedFDirKraus, signedFKraus, signedFStepKraus, hpat, SignedFDirRec.toSignedF]
        rw [hs, zero_div]
      rw [hprob]
      exact mul_nonneg (by positivity) (add_nonneg
        (condExp_weightedTraceEst_nonneg des Q _ P.pattern a .uA hmar1 hZ1 i r)
        (condExp_weightedTraceEst_nonneg des Q _ P.pattern a .v hmar2 hZ2 i r))

/-- **Unsigned joint count tail for `signedFDirDevice`** (`r = b`, `u' = 612 * u`):
`P(Good 40 ∧ (1/λ + 306) u b < K_+ + K_-) ≤ 5 exp(-6 u n)`. -/
theorem signedFDir_count_le (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    {q w : TC.Dat k → ℂ} (hq : star q ⬝ᵥ q = 1) (hw : star w ⬝ᵥ w = 1)
    {u : ℝ} (hu : 1 ≤ u) :
    let ha : 0 ≤ HP.a := HP.a_pos.le
    let hlam0 : 0 ≤ cs.lam := cs.lam_pos.le
    let hlam8 : cs.lam ≤ 1 / 8 := by linarith
    let hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
      have h1 : (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
      have h2 := mul_le_mul_of_nonneg_left h1 ha
      have h3 : HP.a * (2 * (HP.m : ℝ)) = 2 * cs.lam * (2 : ℝ) ^ k := by
        rw [TC.HighParams.a, TC.HighParams.T₀, HP.hm]
        have hb : HP.b ≠ 0 := (lt_of_lt_of_le (by positivity) HP.n_le_b).ne'
        have h2p : (2 : ℝ) ^ k ≠ 0 := by positivity
        have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
        rw [h4]; field_simp [hb, h2p]
      linarith
    let dev := signedFDirDevice des P.pattern HP.a ha hlam0 hlam8 hbd hq hw
    let Q := genDevLaw P dev bs hp ψ hψ
    Q.law.toOuterMeasure
        {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40 ∧
          (1 / cs.lam + 306) * u * HP.b < (signedFHitPos rd + signedFHitNeg rd : ℝ)} ≤
      ENNReal.ofReal (5 * Real.exp (-(6 * u * (2 : ℝ) ^ k))) := by
  intro ha hlam0 hlam8 hbd dev Q
  classical
  let GoodBefore (i : Fin P.L) (s : SampleSeq P.L des) : Prop :=
    ((-(40 * HP.T₀) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ Si des P.pattern .uA i s ∧
    ((-(40 * HP.T₀) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ Si des P.pattern .v i s
  letI : DecidablePred (fun p : Fin P.L × SampleSeq P.L des => GoodBefore p.1 p.2) :=
    Classical.decPred _
  let X (i : Fin P.L) (rd : Fin P.L → SignedFDirRec des) : ℝ :=
    if GoodBefore i (fun j => (rd j).sample) ∧ (∃ f : Fin 2, rd i = .survHit f) then 1 else 0
  have hX_ad : ∀ i, Records.DependsUpTo i (X i) := fun i r₁ r₂ h => by
    have hsub : ∀ j : Fin P.L, j < i → (r₁ j).sample = (r₂ j).sample :=
      fun j hj => by rw [h j (le_of_lt hj)]
    have hSu := Si_dependsBefore des P.pattern .uA i _ _ hsub
    have hSv := Si_dependsBefore des P.pattern .v i _ _ hsub
    have hgb : GoodBefore i (fun j => (r₁ j).sample) ↔ GoodBefore i (fun j => (r₂ j).sample) := by
      simp only [GoodBefore, hSu, hSv]
    simp only [X, hgb, h i le_rfl]
  have hX0 : ∀ i rd, 0 ≤ X i rd := fun i rd => by dsimp [X]; split_ifs <;> norm_num
  have hX1 : ∀ i rd, X i rd ≤ 1 := fun i rd => by dsimp [X]; split_ifs <;> norm_num
  have hsum_X : ∀ rd, (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40 →
      ∑ i : Fin P.L, X i rd = (signedFHitPos rd + signedFHitNeg rd : ℝ) := by
    intro rd hgood
    have hgb : ∀ i, GoodBefore i (fun j => (rd j).sample) := fun i =>
      ⟨Good.Si_ge hgood .uA i, Good.Si_ge hgood .v i⟩
    have hpt : ∀ i : Fin P.L, X i rd =
        (if rd i = .survHit 0 then (1 : ℝ) else 0) +
        (if rd i = .survHit 1 then (1 : ℝ) else 0) := fun i => by
      simp only [X, hgb i, true_and]
      cases rd i with
      | sampled _ _ => simp
      | discard => simp
      | survMiss _ => simp
      | survHit f => fin_cases f <;> simp
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_boole]
    rfl
  -- Sharp `4/3` bound on `GoodBefore` gives factor `(8 * n)⁻¹` instead of `(4 * n)⁻¹`.
  have hmar1 := gen_hasSampleMarginal_of_refinesSample P bs hp ψ hψ des dev
    (fun _ x => x.sample) (signedFDirDevice_refinesSample des P.pattern HP.a ha hlam0 hlam8 hbd hq hw) .uA
  have hmar2 := gen_hasSampleMarginal_of_refinesSample P bs hp ψ hψ des dev
    (fun _ x => x.sample) (signedFDirDevice_refinesSample des P.pattern HP.a ha hlam0 hlam8 hbd hq hw) .v
  have hcard1 : (Finset.univ.filter fun j : Fin P.L => inList P.pattern .uA j = true).card ≤ 2 * HP.m :=
    (Finset.card_filter_le _ _).trans (by simpa using hL)
  have hcard2 : (Finset.univ.filter fun j : Fin P.L => inList P.pattern .v j = true).card ≤ 2 * HP.m :=
    (Finset.card_filter_le _ _).trans (by simpa using hL)
  have hZ1 : (Matrix.vecMulVec w (star w)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star w
  have hZ2 : (Matrix.vecMulVec q (star q)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star q
  have h2X_le : ∀ i rd, Q.condExp i (fun r' => 2 * X i r') rd ≤
      (4 * (2 : ℝ) ^ k)⁻¹ *
        (Q.condExp i (fun r' =>
            weightedTraceEst des P.pattern HP.a .uA (Matrix.vecMulVec w (star w)) i
              (fun j => (r' j).sample)) rd +
         Q.condExp i (fun r' =>
            weightedTraceEst des P.pattern HP.a .v (Matrix.vecMulVec q (star q)) i
              (fun j => (r' j).sample)) rd) := by
    intro i rd
    by_cases hgb : GoodBefore i (fun j => (rd j).sample)
    · by_cases hpm : Q.prefixMass i rd = 0
      · rw [Q.condExp_of_prefixMass_eq_zero hpm]
        exact mul_nonneg (by positivity) (add_nonneg
          (condExp_weightedTraceEst_nonneg des Q _ P.pattern HP.a .uA hmar1 hZ1 i rd)
          (condExp_weightedTraceEst_nonneg des Q _ P.pattern HP.a .v hmar2 hZ2 i rd))
      · have hpm_pos : 0 < Q.prefixMass i rd := lt_of_le_of_ne (Q.prefixMass_nonneg i rd) (Ne.symm hpm)
        cases hpat : P.pattern i
        · have hce_eq : Q.condExp i (fun r' => 2 * X i r') rd =
              2 * ((Q.prefixMass i rd)⁻¹ * ∑ f : Fin 2, Q.prefixMass ((i : ℕ) + 1) (Function.update rd i (.survHit f))) := by
            rw [Q.condExp_const_mul]; congr 1
            rw [Q.condExp_eq_sum_update (hX_ad i) rd, div_eq_inv_mul]; congr 1
            rw [show ∑ f : Fin 2, Q.prefixMass ((i : ℕ) + 1) (Function.update rd i (.survHit f)) =
                ∑ x ∈ ({.survHit 0, .survHit 1} : Finset (SignedFDirRec des)),
                  Q.prefixMass ((i : ℕ) + 1) (Function.update rd i x) by
              rw [Finset.sum_insert (by simp), Finset.sum_singleton, Fin.sum_univ_two]]
            symm
            calc ∑ x ∈ ({.survHit 0, .survHit 1} : Finset (SignedFDirRec des)),
                  Q.prefixMass ((i : ℕ) + 1) (Function.update rd i x)
                = ∑ x ∈ ({.survHit 0, .survHit 1} : Finset (SignedFDirRec des)),
                    Q.prefixMass ((i : ℕ) + 1) (Function.update rd i x) * X i (Function.update rd i x) :=
                  Finset.sum_congr rfl fun x hx => by
                    have hgb' : GoodBefore i (fun j => (Function.update rd i x j).sample) := by
                      have hsub : ∀ j : Fin P.L, j < i → (Function.update rd i x j).sample = (rd j).sample :=
                        fun j hj => by rw [Function.update_of_ne (ne_of_lt hj)]
                      simp only [GoodBefore, Si_dependsBefore des P.pattern .uA i _ _ hsub,
                        Si_dependsBefore des P.pattern .v i _ _ hsub]; exact hgb
                    rcases Finset.mem_insert.1 hx with rfl | hx'
                    · dsimp only [X]; rw [if_pos ⟨hgb', 0, Function.update_self ..⟩, mul_one]
                    · have hx1 := Finset.mem_singleton.1 hx'; subst hx1
                      dsimp only [X]; rw [if_pos ⟨hgb', 1, Function.update_self ..⟩, mul_one]
              _ = _ := Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by
                    cases x with
                    | sampled _ _ => simp [X]
                    | discard => simp [X]
                    | survMiss _ => simp [X]
                    | survHit f => fin_cases f <;> simp at hx
          set rs := fun j => (rd j).sample
          set ps := signedFProb des P.pattern HP.a i rs
          have hps_mem := signedFProb_mem_Icc des P.pattern HP.a ha hlam0 hlam8 hbd i rs
          have hα : HP.a * (40 * HP.T₀) ≤ 1 / 4 := by
            have hT : HP.T₀ ≠ 0 := HP.T₀_pos.ne'
            have : HP.a * (40 * HP.T₀) = 40 * cs.lam := by
              rw [TC.HighParams.a]; field_simp [hT]
            linarith
          have hCi_43 : ∀ (ℓ : SampleList),
              ((-(40 * HP.T₀) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ Si des P.pattern ℓ i rs →
              Ci des P.pattern HP.a ℓ i rs ≤ ((4 / 3 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
            intro ℓ hSi
            have h1 : ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
                1 + (HP.a : ℂ) • Si des P.pattern ℓ i rs := by
              have hsm := QIT.cMatrix_ofReal_smul_le_smul ha hSi
              simp only [smul_smul, ← Complex.ofReal_mul, mul_neg] at hsm
              have h34 : ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
                  1 + ((-(HP.a * (40 * HP.T₀)) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
                rw [Matrix.le_iff]
                have hid : (1 + ((-(HP.a * (40 * HP.T₀)) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k))) -
                    ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) =
                    (((1 / 4 - HP.a * (40 * HP.T₀)) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
                  ext i j; simp [Matrix.one_apply]; split_ifs <;> push_cast <;> ring
                rw [hid]; exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by linarith))
              exact h34.trans (Matrix.le_iff.2 (by
                have hsm' := Matrix.le_iff.1 hsm
                simpa only [add_sub_add_left_eq_sub] using hsm'))
            have h12 : (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
                1 + (HP.a : ℂ) • Si des P.pattern ℓ i rs := by
              refine (?_ : (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ ((3 / 4 : ℝ) : ℂ) • 1).trans h1
              rw [Matrix.le_iff, ← sub_smul]
              exact Matrix.PosSemidef.one.smul (by
                rw [show ((3 / 4 : ℝ) : ℂ) - (2⁻¹ : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; norm_num]
                exact Complex.zero_le_real.2 (by norm_num))
            rw [Ci_of_le des P.pattern HP.a ℓ i rs h12]
            simpa [show ((3 / 4 : ℝ)⁻¹ : ℝ) = 4 / 3 by norm_num] using
              LC.inv_le_of_scalar_le (by norm_num : (0 : ℝ) < 3 / 4) h1
          have hCu_43 := hCi_43 .uA hgb.1
          have hCv_43 := hCi_43 .v hgb.2
          set w' := bs.slotOps i *ᵥ genDevHistory P dev bs ψ rd i
          set M := Matrix.vecMulVec w (star w) ⊗ₖ Matrix.vecMulVec q (star q)
          set Cu_i := Cu des P.pattern HP.a i rs
          set Cv_i := Cv des P.pattern HP.a i rs
          have hLHS_eq : ∑ f : Fin 2, Q.prefixMass ((i : ℕ) + 1) (Function.update rd i (.survHit f)) =
              (ps / 32) * (((Cu_i ⊗ₖ Cv_i) * M * (Cu_i ⊗ₖ Cv_i)) * envPairState P i w').trace.re := by
            have hsum_f : ∑ f : Fin 2, Q.prefixMass ((i : ℕ) + 1) (Function.update rd i (.survHit f)) =
                ∑ f : Fin 2, (ps / 32) * (((Cu_i ⊗ₖ Cv_i) * M * (Cu_i ⊗ₖ Cv_i)) * pairState P i f w').trace.re := by
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [genDevLaw_prefixMass_succ P dev bs hp ψ hψ i rd (.survHit f),
                show dev.kraus i rd (.survHit f) = signedFDirKraus des P.pattern HP.a q w i rd (.survHit f) from rfl,
                signedFDir_survHit_conjTranspose_mul des P.pattern HP.a hq hw i rd f hpat,
                trace_ordSignProj_ordPairOp_mul_regState P i hpat f,
                Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
            rw [hsum_f, ← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, envPairState]
          have henv_eq : envPairState P i w' =
              ((2 ^ k : ℝ) : ℂ)⁻¹ •
                (((1 - p : ℝ) : ℂ) • (pathState P S .zero (fun _ => 1) (genDevHistory P dev bs ψ rd i) ⊗ₖ 1) +
                 (1 : CMatrix (TC.Dat k)) ⊗ₖ pathState P S .one (fun _ => 1) (genDevHistory P dev bs ψ rd i)) := by
            have hρ_eq : ∀ f : Fin 2, pairState P i f w' =
                ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ •
                  (((1 - p : ℝ) : ℂ) • (pathState P S .zero (fun _ => 1) (genDevHistory P dev bs ψ rd i) ⊗ₖ 1) +
                   (1 : CMatrix (TC.Dat k)) ⊗ₖ pathState P S .one (fun _ => 1) (genDevHistory P dev bs ψ rd i)) := fun f => by
              rw [show w' = LC.slotOp P R (LC.boxA2 S p 0 H Y θ) 0 i *ᵥ genDevHistory P dev bs ψ rd i by
                simp [w', bs.hA_slot i hpat]]
              exact pairState_A P S hp.2 H Y θ 0 hpat (genDevHistory_blank_aux P dev bs ψ rd i i le_rfl) f
            rw [envPairState, Fin.sum_univ_two, hρ_eq 0, hρ_eq 1, ← add_smul,
              show ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ + ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ = ((2 ^ k : ℝ) : ℂ)⁻¹ by
                have : ((2 ^ k : ℝ) : ℂ) ≠ 0 := by positivity
                push_cast; field_simp [this]; ring]
          have hjb_scaled := joint_state_bound hp.2
            (pathState_posSemidef P S .zero (fun _ : Fin 2 => (1 : CMatrix (TC.Dat k)))
              (genDevHistory P dev bs ψ rd i))
            (pathState_posSemidef P S .one (fun _ : Fin 2 => (1 : CMatrix (TC.Dat k)))
              (genDevHistory P dev bs ψ rd i))
            ((Cu_posDef des P.pattern HP.a i rs).posSemidef.smul (Complex.zero_le_real.2 (by norm_num : (0 : ℝ) ≤ 3 / 2)))
            (by
              have := QIT.cMatrix_ofReal_smul_le_smul (by norm_num : (0 : ℝ) ≤ 3 / 2) hCu_43
              have hval : (3 / 2 : ℝ) * (4 / 3) = 2 := by norm_num
              have h := this; simp only [smul_smul, ← Complex.ofReal_mul, hval] at h
              simpa [Cu_i, Cu, uList, hpat] using h)
            ((Cv_posDef des P.pattern HP.a i rs).posSemidef.smul (Complex.zero_le_real.2 (by norm_num : (0 : ℝ) ≤ 3 / 2)))
            (by
              have := QIT.cMatrix_ofReal_smul_le_smul (by norm_num : (0 : ℝ) ≤ 3 / 2) hCv_43
              have hval : (3 / 2 : ℝ) * (4 / 3) = 2 := by norm_num
              have h := this; simp only [smul_smul, ← Complex.ofReal_mul, hval] at h
              simpa [Cv_i, Cv, uList, hpat] using h)
            (kronecker_posSemidef hZ1 hZ2)
          rw [← henv_eq] at hjb_scaled
          haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
          have htrB_M : QIT.partialTraceB M = Matrix.vecMulVec w (star w) := by
            change QIT.partialTraceB (Matrix.kronecker (Matrix.vecMulVec w (star w)) (Matrix.vecMulVec q (star q))) = _
            rw [QIT.partialTraceB_kronecker,
              show (Matrix.vecMulVec q (star q)).trace = 1 by rw [Matrix.trace_vecMulVec, dotProduct_comm, hq]]
            exact QIT.matrixScale_one _
          have htrA_M : QIT.partialTraceA M = Matrix.vecMulVec q (star q) := by
            change QIT.partialTraceA (Matrix.kronecker (Matrix.vecMulVec w (star w)) (Matrix.vecMulVec q (star q))) = _
            rw [QIT.partialTraceA_kronecker,
              show (Matrix.vecMulVec w (star w)).trace = 1 by rw [Matrix.trace_vecMulVec, dotProduct_comm, hw]]
            exact QIT.matrixScale_one _
          rw [htrB_M, htrA_M] at hjb_scaled
          have htr_nn : ∀ (v : TC.Dat k → ℂ) {B : CMatrix (TC.Dat k)}, B.PosSemidef →
              0 ≤ (Matrix.vecMulVec v (star v) * B).trace.re := fun v B hB => by
            have htr : (Matrix.vecMulVec v (star v) * B).trace = star v ⬝ᵥ (B *ᵥ v) := by
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
                Matrix.mulVec, dotProduct, Pi.star_apply]
              rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun i _ => by ring
            rw [htr]; exact (RCLike.nonneg_iff.1 (hB.dotProduct_mulVec_nonneg v)).1
          have hjb2 : (((Cu_i ⊗ₖ Cv_i) * M * (Cu_i ⊗ₖ Cv_i)) * envPairState P i w').trace.re ≤
              (2 / (2 : ℝ) ^ k) *
                ((Matrix.vecMulVec w (star w) * (Cu_i * QIT.partialTraceB (envPairState P i w') * Cu_i)).trace.re +
                 (Matrix.vecMulVec q (star q) * (Cv_i * QIT.partialTraceA (envPairState P i w') * Cv_i)).trace.re) := by
            have hkr_sc : (((3 / 2 : ℝ) : ℂ) • Cu_i) ⊗ₖ (((3 / 2 : ℝ) : ℂ) • Cv_i) =
                ((9 / 4 : ℝ) : ℂ) • (Cu_i ⊗ₖ Cv_i) := by
              ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
              simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
              push_cast; ring
            have hL_sc : (((((3 / 2 : ℝ) : ℂ) • Cu_i) ⊗ₖ (((3 / 2 : ℝ) : ℂ) • Cv_i)) * M *
                  ((((3 / 2 : ℝ) : ℂ) • Cu_i) ⊗ₖ (((3 / 2 : ℝ) : ℂ) • Cv_i)) * envPairState P i w').trace.re =
                (81 / 16 : ℝ) * (((Cu_i ⊗ₖ Cv_i) * M * (Cu_i ⊗ₖ Cv_i)) * envPairState P i w').trace.re := by
              rw [hkr_sc]
              simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
                smul_smul, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
              ring_nf
            have hR_sc : (Matrix.vecMulVec w (star w) * ((((3 / 2 : ℝ) : ℂ) • Cu_i) *
                    QIT.partialTraceB (envPairState P i w') * (((3 / 2 : ℝ) : ℂ) • Cu_i))).trace.re +
                  (Matrix.vecMulVec q (star q) * ((((3 / 2 : ℝ) : ℂ) • Cv_i) *
                    QIT.partialTraceA (envPairState P i w') * (((3 / 2 : ℝ) : ℂ) • Cv_i))).trace.re =
                (9 / 4 : ℝ) * ((Matrix.vecMulVec w (star w) * (Cu_i * QIT.partialTraceB (envPairState P i w') * Cu_i)).trace.re +
                  (Matrix.vecMulVec q (star q) * (Cv_i * QIT.partialTraceA (envPairState P i w') * Cv_i)).trace.re) := by
              simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
                smul_smul, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
              ring
            dsimp only [M] at hL_sc
            dsimp only at hjb_scaled
            rw [hL_sc, hR_sc] at hjb_scaled
            have hRHS_nn : 0 ≤ (Matrix.vecMulVec w (star w) * (Cu_i * QIT.partialTraceB (envPairState P i w') * Cu_i)).trace.re +
                (Matrix.vecMulVec q (star q) * (Cv_i * QIT.partialTraceA (envPairState P i w') * Cv_i)).trace.re := by
              have ht1 : 0 ≤ (Matrix.vecMulVec w (star w) * (Cu_i * QIT.partialTraceB (envPairState P i w') * Cu_i)).trace.re := by
                have h := (QIT.partialTraceB_posSemidef (envPairState_posSemidef P i w')).conjTranspose_mul_mul_same Cu_i
                have hh : Cu_iᴴ = Cu_i := (Cu_posDef des P.pattern HP.a i rs).posSemidef.isHermitian.eq
                rw [hh] at h
                exact htr_nn w h
              have ht2 : 0 ≤ (Matrix.vecMulVec q (star q) * (Cv_i * QIT.partialTraceA (envPairState P i w') * Cv_i)).trace.re := by
                have h := (QIT.partialTraceA_posSemidef (envPairState_posSemidef P i w')).conjTranspose_mul_mul_same Cv_i
                have hh : Cv_iᴴ = Cv_i := (Cv_posDef des P.pattern HP.a i rs).posSemidef.isHermitian.eq
                rw [hh] at h
                exact htr_nn q h
              linarith
            have hn_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            have h16_9 : (4 / (2 : ℝ) ^ k) * (9 / 4 : ℝ) / (81 / 16 : ℝ) ≤ 2 / (2 : ℝ) ^ k := by
              have : (4 / (2 : ℝ) ^ k) * (9 / 4 : ℝ) / (81 / 16 : ℝ) = (16 / 9 : ℝ) / (2 : ℝ) ^ k := by
                field_simp [hn_pos.ne']; ring
              rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hn_pos.le
            nlinarith
          have href := signedFDirDevice_refinesSample des P.pattern HP.a ha hlam0 hlam8 hbd hq hw
          have hce_u : Q.condExp i (fun r' => weightedTraceEst des P.pattern HP.a .uA (Matrix.vecMulVec w (star w)) i (fun j => (r' j).sample)) rd =
              (2 * Q.prefixMass i rd)⁻¹ * (Matrix.vecMulVec w (star w) * (Cu_i * QIT.partialTraceB (envPairState P i w') * Cu_i)).trace.re := by
            have h := condExp_weightedTraceEst_eq_of_marginal des Q (fun _ x => x.sample) P.pattern HP.a .uA
              (Matrix.vecMulVec w (star w)) i rd
              ((QIT.partialTraceB_posSemidef (envPairState_posSemidef P i w')).smul
                (Complex.zero_le_real.2 (inv_nonneg.2 hpm_pos.le)))
              (fun k₀ => gen_condProb_activeEvent_eq P bs hp ψ hψ des dev _ href .uA i rd k₀)
            rw [h, if_pos (by simp [inList, hpat]), if_neg (by simp [hpat])]
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
              Complex.re_ofReal_mul, Cu_i, Cu, uList, hpat, Bool.false_eq_true, ite_false]; ring
          have hce_v : Q.condExp i (fun r' => weightedTraceEst des P.pattern HP.a .v (Matrix.vecMulVec q (star q)) i (fun j => (r' j).sample)) rd =
              (2 * Q.prefixMass i rd)⁻¹ * (Matrix.vecMulVec q (star q) * (Cv_i * QIT.partialTraceA (envPairState P i w') * Cv_i)).trace.re := by
            have h := condExp_weightedTraceEst_eq_of_marginal des Q (fun _ x => x.sample) P.pattern HP.a .v
              (Matrix.vecMulVec q (star q)) i rd
              ((QIT.partialTraceA_posSemidef (envPairState_posSemidef P i w')).smul
                (Complex.zero_le_real.2 (inv_nonneg.2 hpm_pos.le)))
              (fun k₀ => gen_condProb_activeEvent_eq P bs hp ψ hψ des dev _ href .v i rd k₀)
            rw [h, if_pos (by simp [inList, hpat]), if_neg (by simp [hpat])]
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
              Complex.re_ofReal_mul, Cv_i, Cv]; ring
          rw [hce_eq, hLHS_eq, hce_u, hce_v]
          have hRHS_nn : 0 ≤ (Matrix.vecMulVec w (star w) * (Cu_i * QIT.partialTraceB (envPairState P i w') * Cu_i)).trace.re +
              (Matrix.vecMulVec q (star q) * (Cv_i * QIT.partialTraceA (envPairState P i w') * Cv_i)).trace.re := by
            have ht1 : 0 ≤ (Matrix.vecMulVec w (star w) * (Cu_i * QIT.partialTraceB (envPairState P i w') * Cu_i)).trace.re := by
              have h := (QIT.partialTraceB_posSemidef (envPairState_posSemidef P i w')).conjTranspose_mul_mul_same Cu_i
              have hh : Cu_iᴴ = Cu_i := (Cu_posDef des P.pattern HP.a i rs).posSemidef.isHermitian.eq
              rw [hh] at h
              exact htr_nn w h
            have ht2 : 0 ≤ (Matrix.vecMulVec q (star q) * (Cv_i * QIT.partialTraceA (envPairState P i w') * Cv_i)).trace.re := by
              have h := (QIT.partialTraceA_posSemidef (envPairState_posSemidef P i w')).conjTranspose_mul_mul_same Cv_i
              have hh : Cv_iᴴ = Cv_i := (Cv_posDef des P.pattern HP.a i rs).posSemidef.isHermitian.eq
              rw [hh] at h
              exact htr_nn q h
            linarith
          calc 2 * ((Q.prefixMass i rd)⁻¹ * ((ps / 32) * (((Cu_i ⊗ₖ Cv_i) * M * (Cu_i ⊗ₖ Cv_i)) * envPairState P i w').trace.re))
              ≤ 2 * ((Q.prefixMass i rd)⁻¹ * ((ps / 32) * ((2 / (2 : ℝ) ^ k) *
                  ((Matrix.vecMulVec w (star w) * (Cu_i * QIT.partialTraceB (envPairState P i w') * Cu_i)).trace.re +
                   (Matrix.vecMulVec q (star q) * (Cv_i * QIT.partialTraceA (envPairState P i w') * Cv_i)).trace.re)))) := by
                have := hps_mem.1; gcongr
            _ = ps * ((4 * (2 : ℝ) ^ k)⁻¹ *
                  ((2 * Q.prefixMass i rd)⁻¹ * (Matrix.vecMulVec w (star w) * (Cu_i * QIT.partialTraceB (envPairState P i w') * Cu_i)).trace.re +
                   (2 * Q.prefixMass i rd)⁻¹ * (Matrix.vecMulVec q (star q) * (Cv_i * QIT.partialTraceA (envPairState P i w') * Cv_i)).trace.re)) := by
                have hn : (2 : ℝ) ^ k ≠ 0 := by positivity
                have hp_ne : Q.prefixMass i rd ≠ 0 := hpm_pos.ne'
                field_simp [hn, hp_ne]; ring
            _ ≤ 1 * _ := by
                refine mul_le_mul_of_nonneg_right hps_mem.2 (mul_nonneg (by positivity) ?_)
                rw [← mul_add]
                exact mul_nonneg (inv_nonneg.2 (mul_nonneg (by norm_num) hpm_pos.le)) hRHS_nn
            _ = _ := one_mul _
        · have hce0 : Q.condExp i (fun r' => 2 * X i r') rd = 0 := by
            rw [Q.condExp_const_mul, Q.condExp_eq_sum_update (hX_ad i) rd]
            have hs : ∑ x : SignedFDirRec des, Q.prefixMass ((i : ℕ) + 1) (Function.update rd i x) *
                  X i (Function.update rd i x) = 0 := by
              refine Finset.sum_eq_zero fun x _ => ?_
              cases x with
              | sampled _ _ => simp [X]
              | discard => simp [X]
              | survMiss _ => simp [X]
              | survHit f =>
                rw [genDevLaw_prefixMass_succ]
                simp [dev, signedFDirDevice, signedFDirKraus, signedFKraus, signedFStepKraus, hpat, SignedFDirRec.toSignedF]
            rw [hs, zero_div, mul_zero]
          rw [hce0]
          exact mul_nonneg (by positivity) (add_nonneg
            (condExp_weightedTraceEst_nonneg des Q _ P.pattern HP.a .uA hmar1 hZ1 i rd)
            (condExp_weightedTraceEst_nonneg des Q _ P.pattern HP.a .v hmar2 hZ2 i rd))
    · have hce0 : Q.condExp i (fun r' => 2 * X i r') rd = 0 := by
        rw [Q.condExp_const_mul, Q.condExp_eq_sum_update (hX_ad i) rd]
        have hs : ∑ x : SignedFDirRec des, Q.prefixMass ((i : ℕ) + 1) (Function.update rd i x) *
              X i (Function.update rd i x) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          have hngb : ¬ GoodBefore i (fun j => (Function.update rd i x j).sample) := by
            have hsub : ∀ j : Fin P.L, j < i → (Function.update rd i x j).sample = (rd j).sample :=
              fun j hj => by rw [Function.update_of_ne (ne_of_lt hj)]
            simp only [GoodBefore, Si_dependsBefore des P.pattern .uA i _ _ hsub,
              Si_dependsBefore des P.pattern .v i _ _ hsub]; exact hgb
          simp [X, hngb]
        rw [hs, zero_div, mul_zero]
      rw [hce0]
      exact mul_nonneg (by positivity) (add_nonneg
        (condExp_weightedTraceEst_nonneg des Q _ P.pattern HP.a .uA hmar1 hZ1 i rd)
        (condExp_weightedTraceEst_nonneg des Q _ P.pattern HP.a .v hmar2 hZ2 i rd))
  have hZ1tr : (Matrix.vecMulVec w (star w)).trace.re ≤ 1 := by
    rw [Matrix.trace_vecMulVec, dotProduct_comm, hw, Complex.one_re]
  have hZ2tr : (Matrix.vecMulVec q (star q)).trace.re ≤ 1 := by
    rw [Matrix.trace_vecMulVec, dotProduct_comm, hq, Complex.one_re]
  have hbud := pred_budget_tail_of_le_two des Q (fun _ x => x.sample) P.pattern .uA .v
    hmar1 hmar2 HP hcard1 hcard2 hZ1 hZ1tr hZ2 hZ2tr (K := 40) (u := 612 * u)
    (by linarith) (by linarith) (by linarith) h2X_le
  let B : ℝ := (1 / 4 : ℝ) * (2 / cs.lam + 612 * u) * HP.b
  have hB0 : 0 ≤ B := by
    have := cs.lam_pos; have := HP.b_pos
    dsimp [B]; positivity
  have hch := Q.count_mul_tail_budget hX_ad hX0 hX1 hB0 zero_le_one
  have hsub : {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40 ∧
        (1 / cs.lam + 306) * u * HP.b < (signedFHitPos rd + signedFHitNeg rd : ℝ)} ⊆
      {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40 ∧
        (1 / 2 : ℝ) * (2 / cs.lam + 612 * u) * HP.b < ∑ i : Fin P.L, Q.condExp i (fun r' => 2 * X i r') rd} ∪
      {rd | (1 + 1) * B ≤ ∑ i : Fin P.L, X i rd ∧ ∑ i : Fin P.L, Q.condExp i (X i) rd ≤ B} := by
    rintro rd ⟨hgood, hlt⟩
    by_cases hsum : B < ∑ i : Fin P.L, Q.condExp i (X i) rd
    · left; refine ⟨hgood, ?_⟩
      have h2eq : ∑ i : Fin P.L, Q.condExp i (fun r' => 2 * X i r') rd =
          2 * ∑ i : Fin P.L, Q.condExp i (X i) rd := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Q.condExp_const_mul]
      rw [h2eq]; dsimp [B] at hsum; linarith
    · right; refine ⟨?_, le_of_not_gt hsum⟩
      rw [hsum_X rd hgood]
      have : (1 + 1) * B = (1 / cs.lam + 306 * u) * HP.b := by dsimp [B]; ring
      have hle : (1 / cs.lam + 306 * u) * HP.b ≤ (1 / cs.lam + 306) * u * HP.b := by
        have hlam_nn : 0 ≤ 1 / cs.lam := div_nonneg zero_le_one cs.lam_pos.le
        have h1 : 1 / cs.lam ≤ 1 / cs.lam * u := le_mul_of_one_le_right hlam_nn (by linarith)
        have h2 : 1 / cs.lam + 306 * u ≤ (1 / cs.lam + 306) * u := by linarith
        exact mul_le_mul_of_nonneg_right h2 HP.b_pos.le
      linarith
  have he1 : Real.exp (-(612 * u * HP.b / 102)) ≤ Real.exp (-(6 * u * (2 : ℝ) ^ k)) :=
    Real.exp_le_exp.2 (by nlinarith [HP.n_le_b])
  have he2 : Real.exp (-(1 ^ 2 * B / (2 + 1))) ≤ Real.exp (-(6 * u * (2 : ℝ) ^ k)) :=
    Real.exp_le_exp.2 (neg_le_neg (by
      have h2lam_nn : 0 ≤ 2 / cs.lam := div_nonneg (by norm_num) cs.lam_pos.le
      have hB_ge : 18 * u * HP.b ≤ B := by
        dsimp [B]; exact mul_le_mul_of_nonneg_right (by linarith [h2lam_nn, hu]) HP.b_pos.le
      have h6B : 6 * u * HP.b ≤ 1 ^ 2 * B / (2 + 1) := by linarith [hB_ge]
      calc 6 * u * (2 : ℝ) ^ k ≤ 6 * u * HP.b :=
            mul_le_mul_of_nonneg_left HP.n_le_b (by linarith [hu])
        _ ≤ 1 ^ 2 * B / (2 + 1) := h6B))
  calc Q.law.toOuterMeasure _
      ≤ Q.law.toOuterMeasure _ + Q.law.toOuterMeasure _ :=
        (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
    _ ≤ ENNReal.ofReal (4 * Real.exp (-(612 * u * HP.b / 102))) +
          ENNReal.ofReal (Real.exp (-(1 ^ 2 * B / (2 + 1)))) := add_le_add hbud hch
    _ ≤ ENNReal.ofReal (4 * Real.exp (-(6 * u * (2 : ℝ) ^ k))) +
          ENNReal.ofReal (Real.exp (-(6 * u * (2 : ℝ) ^ k))) :=
        add_le_add (ENNReal.ofReal_le_ofReal (by linarith)) (ENNReal.ofReal_le_ofReal he2)
    _ = ENNReal.ofReal (5 * Real.exp (-(6 * u * (2 : ℝ) ^ k))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- **Signed-difference tail for `signedFDirDevice`** (`r = b`, `c₁ = 1 / λ + 306`):
`P(Good 40 ∧ δ < |K_+ - K_-|) ≤ 6 exp(-6 u n)`. -/
theorem signedFDir_diff_le (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    {q w : TC.Dat k → ℂ} (hq : star q ⬝ᵥ q = 1) (hw : star w ⬝ᵥ w = 1)
    {u : ℝ} (hu : 1 ≤ u) :
    let ha : 0 ≤ HP.a := HP.a_pos.le
    let hlam0 : 0 ≤ cs.lam := cs.lam_pos.le
    let hlam8 : cs.lam ≤ 1 / 8 := by linarith
    let hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
      have h1 : (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
      have h2 := mul_le_mul_of_nonneg_left h1 ha
      have h3 : HP.a * (2 * (HP.m : ℝ)) = 2 * cs.lam * (2 : ℝ) ^ k := by
        rw [TC.HighParams.a, TC.HighParams.T₀, HP.hm]
        have hb : HP.b ≠ 0 := (lt_of_lt_of_le (by positivity) HP.n_le_b).ne'
        have h2p : (2 : ℝ) ^ k ≠ 0 := by positivity
        have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
        rw [h4]; field_simp [hb, h2p]
      linarith
    let dev := signedFDirDevice des P.pattern HP.a ha hlam0 hlam8 hbd hq hw
    let Q := genDevLaw P dev bs hp ψ hψ
    let c₁ : ℝ := 1 / cs.lam + 306
    let δ : ℝ := 24 * Real.sqrt (1 + c₁) * u * Real.sqrt ((2 : ℝ) ^ k * HP.b)
    Q.law.toOuterMeasure
        {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40 ∧
          δ < |(signedFHitPos rd : ℝ) - (signedFHitNeg rd : ℝ)|} ≤
      ENNReal.ofReal (6 * Real.exp (-(6 * u * (2 : ℝ) ^ k))) := by
  intro ha hlam0 hlam8 hbd dev Q c₁ δ
  let X (i : Fin P.L) (rd : Fin P.L → SignedFDirRec des) : ℝ :=
    if ∃ f : Fin 2, rd i = .survHit f then 1 else 0
  let V (i : Fin P.L) (rd : Fin P.L → SignedFDirRec des) : ℝ := Q.condExp i (X i) rd
  have hmar1 := gen_hasSampleMarginal_of_refinesSample P bs hp ψ hψ des dev
    (fun _ x => x.sample) (signedFDirDevice_refinesSample des P.pattern HP.a ha hlam0 hlam8 hbd hq hw) .uA
  have hmar2 := gen_hasSampleMarginal_of_refinesSample P bs hp ψ hψ des dev
    (fun _ x => x.sample) (signedFDirDevice_refinesSample des P.pattern HP.a ha hlam0 hlam8 hbd hq hw) .v
  have hcard1 : (Finset.univ.filter fun j : Fin P.L => inList P.pattern .uA j = true).card ≤ 2 * HP.m :=
    (Finset.card_filter_le _ _).trans (by simpa using hL)
  have hcard2 : (Finset.univ.filter fun j : Fin P.L => inList P.pattern .v j = true).card ≤ 2 * HP.m :=
    (Finset.card_filter_le _ _).trans (by simpa using hL)
  have hZ1 : (Matrix.vecMulVec w (star w)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star w
  have hZ2 : (Matrix.vecMulVec q (star q)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star q
  have hZ1tr : (Matrix.vecMulVec w (star w)).trace.re ≤ 1 := by
    rw [Matrix.trace_vecMulVec, dotProduct_comm, hw, Complex.one_re]
  have hZ2tr : (Matrix.vecMulVec q (star q)).trace.re ≤ 1 := by
    rw [Matrix.trace_vecMulVec, dotProduct_comm, hq, Complex.one_re]
  have hX_le : ∀ i rd, Q.condExp i (X i) rd ≤
      (4 * (2 : ℝ) ^ k)⁻¹ *
        (Q.condExp i (fun r' =>
            weightedTraceEst des P.pattern HP.a .uA (Matrix.vecMulVec w (star w)) i
              (fun j => (r' j).sample)) rd +
         Q.condExp i (fun r' =>
            weightedTraceEst des P.pattern HP.a .v (Matrix.vecMulVec q (star q)) i
              (fun j => (r' j).sample)) rd) := fun i rd => by
    have hprob := signedFDir_hit_prob_le P bs des hp ψ hψ HP.a ha hlam0 hlam8 hbd hq hw i rd
    have heq : Q.condExp i (X i) rd = Q.condProb i {r' | ∃ f : Fin 2, r' i = .survHit f} rd := by
      congr 1; funext r'; by_cases hm : ∃ f : Fin 2, r' i = .survHit f
      · change X i r' = Set.indicator {r' | ∃ f : Fin 2, r' i = SignedFDirRec.survHit f} (fun _ => (1 : ℝ)) r'
        rw [Set.indicator_of_mem (show r' ∈ {r' | ∃ f : Fin 2, r' i = SignedFDirRec.survHit f} from hm)]
        dsimp only [X]; rw [if_pos hm]
      · change X i r' = Set.indicator {r' | ∃ f : Fin 2, r' i = SignedFDirRec.survHit f} (fun _ => (1 : ℝ)) r'
        rw [Set.indicator_of_notMem (show r' ∉ {r' | ∃ f : Fin 2, r' i = SignedFDirRec.survHit f} from hm)]
        dsimp only [X]; rw [if_neg hm]
    rw [heq]; exact hprob
  have hbud := pred_budget_tail_of_le_two des Q (fun _ x => x.sample) P.pattern .uA .v
    hmar1 hmar2 HP hcard1 hcard2 hZ1 hZ1tr hZ2 hZ2tr (K := 40) (u := 612 * u)
    (by linarith) (by linarith) (by linarith) hX_le
  have hsum_diff : ∀ rd : Fin P.L → SignedFDirRec des, ∑ i : Fin P.L, signedFHitDiff i rd =
      (signedFHitPos rd : ℝ) - (signedFHitNeg rd : ℝ) := fun rd => by
    have hpt : ∀ i : Fin P.L, signedFHitDiff i rd =
        (if rd i = .survHit 0 then (1 : ℝ) else 0) -
        (if rd i = .survHit 1 then (1 : ℝ) else 0) := fun i => by
      dsimp only [signedFHitDiff]
      cases rd i with
      | sampled _ _ => simp
      | discard => simp
      | survMiss _ => simp
      | survHit f => fin_cases f <;> simp [LC.flowSign]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_boole]; rfl
  have hsq_eq : ∀ i rd, signedFHitDiff i rd ^ 2 = X i rd := fun i rd => by
    dsimp only [signedFHitDiff, X]
    cases rd i with
    | sampled _ _ => simp
    | discard => simp
    | survMiss _ => simp
    | survHit f => fin_cases f <;> simp [LC.flowSign]
  have hfr := Q.freedman_final_of_le (Δ := signedFHitDiff) (V := V) (R := 1) δ (c₁ * u * HP.b)
    (fun i _ _ h => by simp [signedFHitDiff, h i le_rfl])
    (fun i rd => signedFDir_diff_condExp_zero P bs des hp ψ hψ HP.a ha hlam0 hlam8 hbd hq hw i rd)
    (fun i rd => by
      dsimp only [signedFHitDiff]
      cases rd i with
      | sampled _ _ => simp
      | discard => simp
      | survMiss _ => simp
      | survHit f => fin_cases f <;> simp [LC.flowSign])
    (fun i rd => by simp_rw [hsq_eq i]; exact le_rfl)
    (by dsimp [δ]; positivity)
  have hsub : {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40 ∧
        δ < |(signedFHitPos rd : ℝ) - (signedFHitNeg rd : ℝ)|} ⊆
      {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40 ∧
        (1 / 2 : ℝ) * (2 / cs.lam + 612 * u) * HP.b < ∑ i : Fin P.L, V i rd} ∪
      {rd | δ ≤ |∑ i : Fin P.L, signedFHitDiff i rd| ∧ ∑ i : Fin P.L, V i rd ≤ c₁ * u * HP.b} := by
    rintro rd ⟨hgood, hlt⟩
    by_cases hV : c₁ * u * HP.b < ∑ i : Fin P.L, V i rd
    · left; refine ⟨hgood, ?_⟩
      have hle : (1 / 2 : ℝ) * (2 / cs.lam + 612 * u) * HP.b ≤ c₁ * u * HP.b := by
        have h1 : 1 / cs.lam + 306 * u ≤ (1 / cs.lam + 306) * u := by
          nlinarith [show 0 ≤ 1 / cs.lam by positivity, hu]
        have h2 := mul_le_mul_of_nonneg_right h1 HP.b_pos.le
        have h3 : (1 / 2 : ℝ) * (2 / cs.lam + 612 * u) * HP.b = (1 / cs.lam + 306 * u) * HP.b := by ring
        dsimp [c₁]; linarith
      linarith
    · right; refine ⟨?_, le_of_not_gt hV⟩; rw [hsum_diff rd]; exact hlt.le
  have he1 : Real.exp (-(612 * u * HP.b / 102)) ≤ Real.exp (-(6 * u * (2 : ℝ) ^ k)) :=
    Real.exp_le_exp.2 (by nlinarith [HP.n_le_b])
  have he2 : Real.exp (-(δ ^ 2 / (2 * (c₁ * u * HP.b + 1 * δ / 3)))) ≤
      Real.exp (-(6 * u * (2 : ℝ) ^ k)) := by
    refine Real.exp_le_exp.2 ?_
    have hn : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hb : (0 : ℝ) < HP.b := HP.b_pos
    have hnb : (2 : ℝ) ^ k ≤ HP.b := HP.n_le_b
    have hc1 : 0 < c₁ := by dsimp [c₁]; positivity
    have hs1 : 0 < Real.sqrt (1 + c₁) := by positivity
    have hsq_nb : Real.sqrt ((2 : ℝ) ^ k * HP.b) ≤ HP.b := by
      rw [Real.sqrt_le_iff]; exact ⟨hb.le, by nlinarith⟩
    have hsq_c : Real.sqrt (1 + c₁) ≤ 1 + c₁ := by
      rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
    have hδ_sq : δ ^ 2 = 576 * (1 + c₁) * u ^ 2 * ((2 : ℝ) ^ k * HP.b) := by
      dsimp [δ]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]; ring
    have hden_pos : 0 < 2 * (c₁ * u * HP.b + 1 * δ / 3) := by dsimp [δ]; positivity
    rw [neg_le_neg_iff, le_div_iff₀ hden_pos, hδ_sq]
    have hδ_le : δ ≤ 24 * (1 + c₁) * u * HP.b := by
      dsimp [δ]; exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq_c (by norm_num)) (by linarith)) hsq_nb (by positivity) (by positivity)
    have hprod_nn : 0 ≤ (1 + c₁) * u ^ 2 * ((2 : ℝ) ^ k * HP.b) := by positivity
    have hden_le : 2 * (c₁ * u * HP.b + 1 * δ / 3) ≤ 18 * (1 + c₁) * u * HP.b := by nlinarith
    calc 6 * u * (2 : ℝ) ^ k * (2 * (c₁ * u * HP.b + 1 * δ / 3))
        ≤ 6 * u * (2 : ℝ) ^ k * (18 * (1 + c₁) * u * HP.b) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = 108 * (1 + c₁) * u ^ 2 * ((2 : ℝ) ^ k * HP.b) := by ring
      _ ≤ 576 * (1 + c₁) * u ^ 2 * ((2 : ℝ) ^ k * HP.b) := by linarith
  calc Q.law.toOuterMeasure _
      ≤ Q.law.toOuterMeasure _ + Q.law.toOuterMeasure _ :=
        (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
    _ ≤ ENNReal.ofReal (4 * Real.exp (-(612 * u * HP.b / 102))) +
          ENNReal.ofReal (2 * Real.exp (-(δ ^ 2 / (2 * (c₁ * u * HP.b + 1 * δ / 3))))) := by
        rw [neg_div] at hfr; exact add_le_add hbud hfr
    _ ≤ ENNReal.ofReal (4 * Real.exp (-(6 * u * (2 : ℝ) ^ k))) +
          ENNReal.ofReal (2 * Real.exp (-(6 * u * (2 : ℝ) ^ k))) :=
        add_le_add (ENNReal.ofReal_le_ofReal (by linarith)) (ENNReal.ofReal_le_ofReal (by linarith))
    _ = ENNReal.ofReal (6 * Real.exp (-(6 * u * (2 : ℝ) ^ k))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- **Unconditional signed-count tail for `T_q^{(2)}`** (`sampling.tex` lines 401–403):
since `|S_+| - |S_-|` is conditionally centered with total variance `≤ P.L ≤ 2 m`, Freedman gives
`P(12 u √(m n) < |S_+ - S_-|) ≤ 2 exp(-12 u n)` for all `u ≥ 1`. -/
theorem signedF_diff_le (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    {q : TC.Dat k → ℂ} (hq : star q ⬝ᵥ q = 1) {u : ℝ} (hu : 1 ≤ u) :
    let ha : 0 ≤ HP.a := HP.a_pos.le
    let hlam0 : 0 ≤ cs.lam := cs.lam_pos.le
    let hlam8 : cs.lam ≤ 1 / 8 := by linarith
    let hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
      have h1 : (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
      have h2 := mul_le_mul_of_nonneg_left h1 ha
      have h3 : HP.a * (2 * (HP.m : ℝ)) = 2 * cs.lam * (2 : ℝ) ^ k := by
        rw [TC.HighParams.a, TC.HighParams.T₀, HP.hm]
        have hb : HP.b ≠ 0 := (lt_of_lt_of_le (by positivity) HP.n_le_b).ne'
        have h2p : (2 : ℝ) ^ k ≠ 0 := by positivity
        have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
        rw [h4]; field_simp [hb, h2p]
      linarith
    let dev := signedFDevice des P.pattern HP.a ha hlam0 hlam8 hbd hq
    let Q := genDevLaw P dev bs hp ψ hψ
    Q.law.toOuterMeasure
        {rs | 12 * u * Real.sqrt ((HP.m : ℝ) * (2 : ℝ) ^ k) <
          |((signedFPosSlots rs).card : ℝ) - ((signedFNegSlots rs).card : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(12 * u * (2 : ℝ) ^ k))) := by
  intro ha hlam0 hlam8 hbd dev Q
  let δ : ℝ := 12 * u * Real.sqrt ((HP.m : ℝ) * (2 : ℝ) ^ k)
  let V (_ : Fin P.L) (_ : Fin P.L → SignedFRec des) : ℝ := 1
  have hfr := Q.freedman_final_of_le (Δ := signedFSurvDiff) (V := V) (R := 1) δ (2 * (HP.m : ℝ))
    (fun i _ _ h => by simp [signedFSurvDiff, h i le_rfl])
    (fun i rs => signedF_diff_condExp_zero P bs des hp ψ hψ HP.a ha hlam0 hlam8 hbd hq i rs)
    (fun i rs => by cases h : rs i with
      | sampled _ _ => simp [signedFSurvDiff, h]
      | discard => simp [signedFSurvDiff, h]
      | survive f => fin_cases f <;> simp [signedFSurvDiff, h, LC.flowSign])
    (fun i rs => by
      have hsq : ∀ r' : Fin P.L → SignedFRec des, signedFSurvDiff i r' ^ 2 ≤ 1 := fun r' => by
        dsimp only [signedFSurvDiff]
        cases r' i with
        | sampled _ _ => simp
        | discard => simp
        | survive f => fin_cases f <;> simp [LC.flowSign]
      exact Q.condExp_le_const zero_le_one hsq rs)
    (by dsimp [δ]; positivity)
  have hsum_diff : ∀ rs : Fin P.L → SignedFRec des, ∑ i : Fin P.L, signedFSurvDiff i rs =
      ((signedFPosSlots rs).card : ℝ) - ((signedFNegSlots rs).card : ℝ) := fun rs => by
    have hpt : ∀ i : Fin P.L, signedFSurvDiff i rs =
        (if rs i = .survive 0 then (1 : ℝ) else 0) -
        (if rs i = .survive 1 then (1 : ℝ) else 0) := fun i => by
      dsimp only [signedFSurvDiff]
      cases rs i with
      | sampled _ _ => simp
      | discard => simp
      | survive f => fin_cases f <;> simp [LC.flowSign]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_boole]; rfl
  have hsub : {rs | δ < |((signedFPosSlots rs).card : ℝ) - ((signedFNegSlots rs).card : ℝ)|} ⊆
      {rs | δ ≤ |∑ i : Fin P.L, signedFSurvDiff i rs| ∧ ∑ i : Fin P.L, V i rs ≤ 2 * (HP.m : ℝ)} := by
    intro rs hlt
    refine ⟨by rw [hsum_diff rs]; exact hlt.le, ?_⟩
    simp only [V, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast hL
  refine (MeasureTheory.measure_mono hsub).trans (hfr.trans (ENNReal.ofReal_le_ofReal ?_))
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  have hn : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hm : (2 : ℝ) ^ k ≤ (HP.m : ℝ) := by
    rw [HP.hm]
    calc (2 : ℝ) ^ k ≤ (4 : ℝ) ^ k := by exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ ≤ HP.b * (4 : ℝ) ^ k :=
        le_mul_of_one_le_left (by positivity) (le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) HP.n_le_b)
  have hsq : Real.sqrt ((HP.m : ℝ) * (2 : ℝ) ^ k) ≤ (HP.m : ℝ) := by
    rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
  have hδ_sq : δ ^ 2 = 144 * u ^ 2 * ((HP.m : ℝ) * (2 : ℝ) ^ k) := by
    dsimp [δ]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hm_pos : (0 : ℝ) < (HP.m : ℝ) := by
    rw [HP.hm]; exact mul_pos HP.b_pos (by positivity)
  have hden_pos : 0 < 2 * (2 * (HP.m : ℝ) + 1 * δ / 3) := by dsimp [δ]; positivity
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos, hδ_sq]
  have hδ_le : δ ≤ 12 * u * (HP.m : ℝ) := by dsimp [δ]; nlinarith
  calc 12 * u * (2 : ℝ) ^ k * (2 * (2 * (HP.m : ℝ) + 1 * δ / 3))
      ≤ 12 * u * (2 : ℝ) ^ k * (2 * (2 * u * (HP.m : ℝ) + 4 * u * (HP.m : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [hm_pos, hu, hδ_le]
    _ = 144 * u ^ 2 * ((HP.m : ℝ) * (2 : ℝ) ^ k) := by ring

end DirBounds

end SignedFDevice

/-! ### `costtwo_F`: the `F_t` half of `eq:costtwo` (`[H21]` (6)–(10)) -/

section CostTwoF

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
  (hoL : oL.Lawful) (hrL : rL.Lawful)
  (des : Design (TC.Dat k))

private theorem norm_FYSample_slotOut_le (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k) (t : Fin P.L) (ht : P.pattern t = true)
    (r : SampleSeq P.L des) :
    ‖FYSample P R oL rL hoL hrL des a (.slotOut t) r‖ ≤ 200 * (P.L : ℝ) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  have hterm : ∀ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
      ‖(2 : ℂ) • (slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref *
        sampleE ℛ (.slotOut s) (.slotOut t) (Cv des P.pattern a s r))‖ ≤ 200 := by
    intro s hs
    have hsA : P.pattern s = false := (Finset.mem_filter.1 hs).2.1
    have hst : s ≠ t := fun h => by subst h; rw [hsA] at ht; cases ht
    have h1 : ‖slotSignOp P R s‖ ≤ 1 := norm_slotSignOpCfg_le (k := k) (X := Out × P.Junk) (R := R) s
    have h2 : ‖ordSideOp P R k s‖ ≤ 1 := norm_ordSideOp_le P R s
    have h3 : ‖Ji ℛ des P.pattern a s r .ref‖ ≤ 15 :=
      norm_Ji_le_fifteen ℛ des P.pattern a ha hlam0 hlam8 hbd s r (by simp)
    have h4 : ‖sampleE ℛ (.slotOut s) (.slotOut t) (Cv des P.pattern a s r)‖ ≤ 25 / 4 := by
      rw [sampleE]
      have hRvs : ‖Rv des P.pattern a s r‖ ≤ 5 / 2 := by
        linarith [norm_Rv_le des P.pattern a ha hlam0 hbd s r]
      have hRop : ‖ℛ.op1 (.slotOut s) (normWeight (Cv des P.pattern a s r))‖ ≤ 5 / 2 :=
        (LAppBellWordsAux.norm_op1_le ℛ _ _).trans hRvs
      have hB : ‖ℛ.bellAt (.slotOut s) (.slotOut t)‖ ≤ 1 :=
        LAppBellWordsAux.norm_bellAt_le_one ℛ (by simpa [TC.Addr.slotOut.injEq] using hst)
      calc ‖ℛ.op1 (.slotOut s) (normWeight (Cv des P.pattern a s r)) *
              ℛ.bellAt (.slotOut s) (.slotOut t) *
              ℛ.op1 (.slotOut s) (normWeight (Cv des P.pattern a s r))‖
          ≤ ‖ℛ.op1 (.slotOut s) (normWeight (Cv des P.pattern a s r))‖ *
              ‖ℛ.bellAt (.slotOut s) (.slotOut t)‖ *
              ‖ℛ.op1 (.slotOut s) (normWeight (Cv des P.pattern a s r))‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (5 / 2) * 1 * (5 / 2) := by gcongr
        _ = 25 / 4 := by norm_num
    rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hmul : ‖slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref *
        sampleE ℛ (.slotOut s) (.slotOut t) (Cv des P.pattern a s r)‖ ≤ 1 * 1 * 15 * (25 / 4) := by
      refine (norm_mul_le _ _).trans (mul_le_mul ?_ h4 (norm_nonneg _) (by positivity))
      refine (norm_mul_le _ _).trans (mul_le_mul ?_ h3 (norm_nonneg _) (by positivity))
      exact (norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one)
    linarith
  calc ‖FYSample P R oL rL hoL hrL des a (.slotOut t) r‖
      ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none), _ :=
        norm_sum_le _ _
    _ ≤ ∑ _s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
          (200 : ℝ) := Finset.sum_le_sum hterm
    _ = ((Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none)).card : ℝ) *
          200 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (P.L : ℝ) * 200 := by
        gcongr; exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (by simp)
    _ = 200 * (P.L : ℝ) := by ring

private theorem signedFTestMat_sum {ι : Type*} (s : Finset ι) (a : ℝ)
    (Z : ι → CMatrix (TC.Dat k)) (r : SampleSeq P.L des) :
    signedFTestMat P R oL rL hoL hrL des a (∑ i ∈ s, Z i) r =
      ∑ i ∈ s, signedFTestMat P R oL rL hoL hrL des a (Z i) r := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  unfold signedFTestMat
  calc ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = false ∧ r t = none),
          (2 : ℂ) • (slotSignOp P R t * ordSideOp P R k t * Ji ℛ des P.pattern a t r .ref *
            ℛ.op1 (.slotOut t) (Rv des P.pattern a t r * (∑ i ∈ s, Z i) * Rv des P.pattern a t r))
      = ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = false ∧ r t = none),
          ∑ i ∈ s, (2 : ℂ) • (slotSignOp P R t * ordSideOp P R k t * Ji ℛ des P.pattern a t r .ref *
            ℛ.op1 (.slotOut t) (Rv des P.pattern a t r * Z i * Rv des P.pattern a t r)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Matrix.mul_sum, Matrix.sum_mul, ℛ.op1_sum, Matrix.mul_sum, Finset.smul_sum]
    _ = _ := Finset.sum_comm

private theorem signedFTestMat_smul (a : ℝ) (c : ℂ) (Z : CMatrix (TC.Dat k))
    (r : SampleSeq P.L des) :
    signedFTestMat P R oL rL hoL hrL des a (c • Z) r =
      c • signedFTestMat P R oL rL hoL hrL des a Z r := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  unfold signedFTestMat
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ℛ.op1_smul, Matrix.mul_smul, smul_comm]

private theorem re_star_dotProduct_eq_sum_norm_sq' {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm, Complex.ofReal_re]

private theorem sum_normSq_kraus_adj_cs {ι Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (s : Finset ι) (K : ι → CMatrix Ω) (hK : ∑ i ∈ s, (K i)ᴴ * K i = 1) (v : ι → Ω → ℂ) :
    ∑ ω, ‖(∑ i ∈ s, (K i)ᴴ *ᵥ v i) ω‖ ^ 2 ≤ ∑ i ∈ s, ∑ ω, ‖v i ω‖ ^ 2 := by
  set u : Ω → ℂ := ∑ i ∈ s, (K i)ᴴ *ᵥ v i
  have hnorm_u : ∑ ω, ‖u ω‖ ^ 2 = ∑ i ∈ s, (star (K i *ᵥ u) ⬝ᵥ v i).re := by
    calc ∑ ω, ‖u ω‖ ^ 2 = (star u ⬝ᵥ u).re := (re_star_dotProduct_eq_sum_norm_sq' u).symm
      _ = (star u ⬝ᵥ (∑ i ∈ s, (K i)ᴴ *ᵥ v i)).re := rfl
      _ = ∑ i ∈ s, (star u ⬝ᵥ ((K i)ᴴ *ᵥ v i)).re := by rw [dotProduct_sum, Complex.re_sum]
      _ = ∑ i ∈ s, (star (K i *ᵥ u) ⬝ᵥ v i).re := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1; rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
  have hsum_K : ∑ i ∈ s, ∑ ω, ‖(K i *ᵥ u) ω‖ ^ 2 = ∑ ω, ‖u ω‖ ^ 2 := by
    apply Complex.ofReal_injective
    have hsq : ∀ w : Ω → ℂ, ((∑ ω, ‖w ω‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := fun w => by
      simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
    rw [Complex.ofReal_sum]
    have hterm : ∀ i ∈ s, ((∑ ω, ‖(K i *ᵥ u) ω‖ ^ 2 : ℝ) : ℂ) = star u ᵥ* ((K i)ᴴ * K i) ⬝ᵥ u := fun i _ => by
      rw [hsq, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    rw [Finset.sum_congr rfl hterm, ← sum_dotProduct, ← Matrix.vecMul_sum, hK, Matrix.vecMul_one, ← hsq]
  have hcs_i : ∀ i ∈ s, (star (K i *ᵥ u) ⬝ᵥ v i).re ≤
      Real.sqrt (∑ ω, ‖(K i *ᵥ u) ω‖ ^ 2) * Real.sqrt (∑ ω, ‖v i ω‖ ^ 2) := fun i _ => by
    calc (star (K i *ᵥ u) ⬝ᵥ v i).re
        = ∑ ω, (star ((K i *ᵥ u) ω) * v i ω).re := by simp [dotProduct]
      _ ≤ ∑ ω, ‖(K i *ᵥ u) ω‖ * ‖v i ω‖ := Finset.sum_le_sum fun ω _ =>
          (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
      _ ≤ Real.sqrt (∑ ω, ‖(K i *ᵥ u) ω‖ ^ 2) * Real.sqrt (∑ ω, ‖v i ω‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
  have hbound : ∑ ω, ‖u ω‖ ^ 2 ≤
      Real.sqrt (∑ ω, ‖u ω‖ ^ 2) * Real.sqrt (∑ i ∈ s, ∑ ω, ‖v i ω‖ ^ 2) := by
    calc ∑ ω, ‖u ω‖ ^ 2
        ≤ ∑ i ∈ s, Real.sqrt (∑ ω, ‖(K i *ᵥ u) ω‖ ^ 2) * Real.sqrt (∑ ω, ‖v i ω‖ ^ 2) := by
          rw [hnorm_u]; exact Finset.sum_le_sum hcs_i
      _ ≤ Real.sqrt (∑ i ∈ s, Real.sqrt (∑ ω, ‖(K i *ᵥ u) ω‖ ^ 2) ^ 2) *
            Real.sqrt (∑ i ∈ s, Real.sqrt (∑ ω, ‖v i ω‖ ^ 2) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt s _ _
      _ = Real.sqrt (∑ ω, ‖u ω‖ ^ 2) * Real.sqrt (∑ i ∈ s, ∑ ω, ‖v i ω‖ ^ 2) := by
          congr 2
          · rw [← hsum_K]; exact Finset.sum_congr rfl fun _ _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          · exact Finset.sum_congr rfl fun _ _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hu_nn : 0 ≤ ∑ ω, ‖u ω‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv_nn : 0 ≤ ∑ i ∈ s, ∑ ω, ‖v i ω‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq_le : (∑ ω, ‖u ω‖ ^ 2) ^ 2 ≤ (∑ ω, ‖u ω‖ ^ 2) * (∑ i ∈ s, ∑ ω, ‖v i ω‖ ^ 2) := by
    calc (∑ ω, ‖u ω‖ ^ 2) ^ 2
        ≤ (Real.sqrt (∑ ω, ‖u ω‖ ^ 2) * Real.sqrt (∑ i ∈ s, ∑ ω, ‖v i ω‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ hu_nn hbound 2
      _ = (∑ ω, ‖u ω‖ ^ 2) * (∑ i ∈ s, ∑ ω, ‖v i ω‖ ^ 2) := by
          rw [mul_pow, Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn]
  rcases eq_or_lt_of_le hu_nn with h0 | hpos
  · rw [← h0]; exact hv_nn
  · nlinarith

private theorem regPresProj_mulVec_signedFOut (des : Design (TC.Dat k)) (a : ℝ)
    (q : TC.Dat k → ℂ) (rs : Fin P.L → SignedFRec des)
    (v : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    regPresProj ℛ (signedFPosAddrs rs ∪ signedFNegAddrs rs) *ᵥ (signedFOut P R des a q rs *ᵥ v) =
      signedFOut P R des a q rs *ᵥ v := by
  intro ℛ
  suffices h : regPresProj ℛ (signedFPosAddrs rs ∪ signedFNegAddrs rs) *
      signedFOut P R des a q rs = signedFOut P R des a q rs by
    rw [Matrix.mulVec_mulVec, h]
  by_cases hA_all : ∀ s : Fin P.L, (∃ f : Fin 2, rs s = .survive f) → P.pattern s = false
  · have hsingle : ∀ addr ∈ signedFPosAddrs rs ∪ signedFNegAddrs rs,
        ℛ.op1 addr 1 * signedFOut P R des a q rs = signedFOut P R des a q rs := by
      intro addr haddr
      have ⟨s, f, hsf, heq⟩ : ∃ s f, rs s = .survive f ∧ addr = .slotIn s := by
        rcases Finset.mem_union.1 haddr with h1 | h2
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h1
          exact ⟨s, 0, (Finset.mem_filter.1 hs).2, rfl⟩
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h2
          exact ⟨s, 1, (Finset.mem_filter.1 hs).2, rfl⟩
      subst heq
      have hpat := hA_all s ⟨f, hsf⟩
      have hsplit : signedFOut P R des a q rs =
          envRegOp (X := Out × P.Junk) (R := R) s
            (signedFStepKraus des P.pattern a q s (fun j => (rs j).sample) (rs s)) *
          envTensorOut P R (fun j => if j = s then 1 else
            signedFStepKraus des P.pattern a q j (fun j' => (rs j').sample) (rs j)) := by
        have h1 : envRegOp (X := Out × P.Junk) (R := R) s
              (signedFStepKraus des P.pattern a q s (fun j => (rs j).sample) (rs s)) =
            envTensorOut P R (fun j => if j = s then
              signedFStepKraus des P.pattern a q s (fun j' => (rs j').sample) (rs s) else 1) := by
          ext ω' ω; simp only [envRegOp_apply, envTensorOut, Matrix.of_apply]
          by_cases h12 : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
          · rw [if_pos h12]
            by_cases hrest : Function.update ω'.2.2 s none = Function.update ω.2.2 s none
            · rw [if_pos ⟨h12.1, h12.2, hrest⟩, Finset.prod_eq_single s]
              · simp
              · intro j _ hjs; have hj := congrFun hrest j; simp [hjs] at hj; simp [hjs, hj, Matrix.one_apply]
              · intro h; exact absurd (Finset.mem_univ s) h
            · rw [if_neg (fun h => hrest h.2.2)]
              have hex : ∃ j ≠ s, ω'.2.2 j ≠ ω.2.2 j := by
                by_contra hall; push Not at hall; apply hrest; funext j
                by_cases hj : j = s
                · subst hj; simp
                · simp [hj, hall j hj]
              obtain ⟨j, hjs, hne⟩ := hex
              exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjs, Matrix.one_apply_ne hne])).symm
          · rw [if_neg h12, if_neg (fun h => h12 ⟨h.1, h.2.1⟩)]
        rw [h1, ← envTensorOut_mul, signedFOut]
        congr 1; funext j; by_cases hj : j = s <;> simp [hj]
      have ho : envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp false 1) *
          signedFOut P R des a q rs = signedFOut P R des a q rs := by
        rw [hsplit, ← Matrix.mul_assoc, ← envRegOp_mul]
        congr 2; simp only [hsf, signedFStepKraus, hpat, ite_true, ← Matrix.mul_assoc,
          (commute_ordSignProj_ordPairOp false false f 1).symm.eq,
          Matrix.mul_assoc (ordSignProj k false f), ← ordPairOp_mul, Matrix.one_mul]
      have h1 := envRegOp_ordPairOp_liftList_eq P R oL rL hoL hrL false .uA s 1
      rw [liftList_one] at h1
      calc ℛ.op1 (.slotIn s) 1 * signedFOut P R des a q rs
          = ℛ.op1 (.slotIn s) 1 * (envRegOp s (ordPairOp false 1) * signedFOut P R des a q rs) := by rw [ho]
        _ = (ℛ.op1 (.slotIn s) 1 * envRegOp s (ordPairOp false 1)) * signedFOut P R des a q rs := by
            rw [← Matrix.mul_assoc]
        _ = envRegOp s (ordPairOp false 1) * signedFOut P R des a q rs := by
            congr 1; exact h1.symm
        _ = signedFOut P R des a q rs := ho
    unfold regPresProj
    refine Finset.noncommProd_induction (p := fun M => M * signedFOut P R des a q rs =
        signedFOut P R des a q rs) _ _ _ ?_ (Matrix.one_mul _) hsingle
    intro A B hA hB; rw [Matrix.mul_assoc, hB, hA]
  · push_neg at hA_all
    obtain ⟨s, ⟨f, hsf⟩, hpat⟩ := hA_all
    have hO0 : signedFOut P R des a q rs = 0 := by
      ext ω' ω; simp only [signedFOut, envTensorOut, Matrix.of_apply, Matrix.zero_apply]
      split_ifs
      · exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hsf, signedFStepKraus, hpat])
      · rfl
    rw [hO0, Matrix.mul_zero]

private theorem normSq_proj_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {Q : CMatrix Ω} (hH : Q.IsHermitian) (hQ2 : Q * Q = Q) (v : Ω → ℂ) :
    ∑ ω, ‖(Q *ᵥ v) ω‖ ^ 2 ≤ ∑ ω, ‖v ω‖ ^ 2 := by
  have h1 : (Q *ᵥ v) = Q *ᵥ v := rfl
  have hsub : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH.eq,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hQ2]; abel
  have hnn : 0 ≤ ∑ ω, ‖((1 - Q) *ᵥ v) ω‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid : ∑ ω, ‖(Q *ᵥ v) ω‖ ^ 2 + ∑ ω, ‖((1 - Q) *ᵥ v) ω‖ ^ 2 = ∑ ω, ‖v ω‖ ^ 2 := by
    rw [← re_star_dotProduct_eq_sum_norm_sq', ← re_star_dotProduct_eq_sum_norm_sq',
      ← re_star_dotProduct_eq_sum_norm_sq', Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      hH.eq, hQ2, hsub, ← Complex.add_re, ← dotProduct_add, ← Matrix.add_mulVec,
      add_sub_cancel, Matrix.one_mulVec]
  linarith

private theorem integrable_normSq_mulVec_gaussBra {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Ω] [DecidableEq Ω] (m : ℕ) (Q : CMatrix Ω)
    (v : Ω × TensorPowerProfile ι m → ℂ) :
    Integrable (fun g : ι → ℂ => ∑ ω, ‖(Q *ᵥ (gaussBra m g *ᵥ v)) ω‖ ^ 2) (cgaussPi ι) := by
  have hcont : Continuous (fun g : ι → ℂ => ∑ ω, ‖(Q *ᵥ (gaussBra m g *ᵥ v)) ω‖ ^ 2) := by
    refine continuous_finsetSum _ fun ω _ => ?_
    have h1 : Continuous (fun g : ι → ℂ => (Q *ᵥ (gaussBra m g *ᵥ v)) ω) := by
      have h2 : ∀ ω', (fun g : ι → ℂ => (gaussBra m g *ᵥ v) ω') =
          fun g : ι → ℂ => ∑ r, starRingEnd ℂ (gaussQ m g r) * v (ω', r) :=
        fun ω' => funext fun g => by rw [gaussBra_mulVec_apply]; rfl
      simp only [Matrix.mulVec, dotProduct]
      refine continuous_finsetSum _ fun ω' _ => continuous_const.mul ?_
      change Continuous (fun g : ι → ℂ => (gaussBra m g *ᵥ v) ω')
      rw [h2 ω']
      exact continuous_finsetSum _ fun r _ =>
        (Complex.continuous_conj.comp (continuous_gaussQ m r)).mul continuous_const
    exact h1.norm.pow 2
  have hbound : ∀ g : ι → ℂ, ∑ ω, ‖(Q *ᵥ (gaussBra m g *ᵥ v)) ω‖ ^ 2 ≤
      ‖Q‖ ^ 2 * (Fintype.card (TensorPowerProfile ι m) : ℝ) *
        ∑ ω, ∑ r, ‖gaussQ m g r‖ ^ 2 * ‖v (ω, r)‖ ^ 2 := fun g => by
    calc ∑ ω, ‖(Q *ᵥ (gaussBra m g *ᵥ v)) ω‖ ^ 2
        ≤ ‖Q‖ ^ 2 * ∑ ω, ‖(gaussBra m g *ᵥ v) ω‖ ^ 2 := TC.sum_norm_sq_mulVec_le Q _
      _ ≤ ‖Q‖ ^ 2 * ∑ ω, (Fintype.card (TensorPowerProfile ι m) : ℝ) *
            ∑ r, ‖gaussQ m g r‖ ^ 2 * ‖v (ω, r)‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => ?_) (sq_nonneg _)
          rw [gaussBra_mulVec_apply]
          calc ‖∑ r, starRingEnd ℂ (gaussQ m g r) * v (ω, r)‖ ^ 2
              ≤ (∑ r, ‖gaussQ m g r‖ * ‖v (ω, r)‖) ^ 2 := by
                refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2
                exact Finset.sum_congr rfl fun r _ => by rw [norm_mul, Complex.norm_conj]
            _ ≤ (Fintype.card (TensorPowerProfile ι m) : ℝ) *
                  ∑ r, (‖gaussQ m g r‖ * ‖v (ω, r)‖) ^ 2 := by
                have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
                  (f := fun _ : TensorPowerProfile ι m => (1 : ℝ))
                  (g := fun r => ‖gaussQ m g r‖ * ‖v (ω, r)‖)
                simpa [Finset.card_univ] using h
            _ = _ := by
                congr 1; exact Finset.sum_congr rfl fun r _ => mul_pow _ _ 2
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hq_int : ∀ r : TensorPowerProfile ι m,
      Integrable (fun g : ι → ℂ => ‖gaussQ m g r‖ ^ 2) (cgaussPi ι) := fun r => by
    have h : (fun g : ι → ℂ => ‖gaussQ m g r‖ ^ 2) =
        fun g : ι → ℂ => ‖gaussAmp m (Pi.single r (1 : ℂ)) g‖ ^ 2 := funext fun g => by
      rw [gaussAmp, dotProduct, Finset.sum_eq_single r]
      · simp [norm_star]
      · intro p _ hp; simp [Pi.single_eq_of_ne hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h]; exact integrable_normSq_gaussAmp m (Pi.single r 1)
  have hint_rhs : Integrable (fun g : ι → ℂ =>
      ‖Q‖ ^ 2 * (Fintype.card (TensorPowerProfile ι m) : ℝ) *
        ∑ ω, ∑ r, ‖gaussQ m g r‖ ^ 2 * ‖v (ω, r)‖ ^ 2) (cgaussPi ι) :=
    (integrable_finsetSum _ fun ω _ => integrable_finsetSum _ fun r _ =>
      (hq_int r).mul_const _).const_mul _
  exact hint_rhs.mono' hcont.aestronglyMeasurable (ae_of_all _ fun g => by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hbound g)

private theorem geom_tail_13_le (n : ℝ) (hn : 1 ≤ n) :
    ∑' j : ℕ, (13 + (j : ℝ)) ^ 2 * Real.exp (-((12 + (j : ℝ)) * n)) ≤ 1 := by
  have hterm : ∀ j : ℕ, (13 + (j : ℝ)) ^ 2 * Real.exp (-((12 + (j : ℝ)) * n)) ≤
      169 * Real.exp (-12) * (Real.exp (-(1 / 2 : ℝ))) ^ j := fun j => by
    have h1 : 13 + (j : ℝ) ≤ 13 * Real.exp ((j : ℝ) / 4) := by
      have := Real.add_one_le_exp ((j : ℝ) / 4); linarith
    have hsq : (13 + (j : ℝ)) ^ 2 ≤ 169 * Real.exp ((j : ℝ) / 2) := by
      calc (13 + (j : ℝ)) ^ 2 ≤ (13 * Real.exp ((j : ℝ) / 4)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = 169 * (Real.exp ((j : ℝ) / 4) * Real.exp ((j : ℝ) / 4)) := by ring
        _ = 169 * Real.exp ((j : ℝ) / 2) := by rw [← Real.exp_add]; ring_nf
    have hexp : Real.exp (-((12 + (j : ℝ)) * n)) ≤ Real.exp (-12) * Real.exp (-(j : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    calc (13 + (j : ℝ)) ^ 2 * Real.exp (-((12 + (j : ℝ)) * n))
        ≤ (169 * Real.exp ((j : ℝ) / 2)) * (Real.exp (-12) * Real.exp (-(j : ℝ))) :=
          mul_le_mul hsq hexp (by positivity) (by positivity)
      _ = 169 * Real.exp (-12) * (Real.exp ((j : ℝ) / 2) * Real.exp (-(j : ℝ))) := by ring
      _ = 169 * Real.exp (-12) * Real.exp (-(j : ℝ) / 2) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = 169 * Real.exp (-12) * (Real.exp (-(1 / 2 : ℝ))) ^ j := by
          rw [← Real.exp_nat_mul]; congr 2; ring
  have hr_lt : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hsum_g := summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt
  have hsum_lhs : Summable fun j : ℕ => (13 + (j : ℝ)) ^ 2 * Real.exp (-((12 + (j : ℝ)) * n)) :=
    (hsum_g.mul_left _).of_nonneg_of_le (fun _ => by positivity) hterm
  calc ∑' j : ℕ, (13 + (j : ℝ)) ^ 2 * Real.exp (-((12 + (j : ℝ)) * n))
      ≤ ∑' j : ℕ, 169 * Real.exp (-12) * (Real.exp (-(1 / 2 : ℝ))) ^ j :=
        hsum_lhs.tsum_le_tsum hterm (hsum_g.mul_left _)
    _ = 169 * Real.exp (-12) * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt]
    _ ≤ 169 * Real.exp (-12) * 3 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h12 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
          have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
        have he : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    _ = 507 / Real.exp 12 := by rw [Real.exp_neg]; ring
    _ ≤ 1 := by
        have h := Real.pow_div_factorial_le_exp (12 : ℝ) (by norm_num) 4
        norm_num [Nat.factorial] at h
        rw [div_le_one (Real.exp_pos _)]; linarith

private theorem geom_tail_62_le (n : ℝ) (hn : 1 ≤ n) :
    ∑' j : ℕ, (13 + (j : ℝ)) ^ 2 * Real.exp (-((62 + 6 * (j : ℝ)) * n)) ≤ 1 := by
  refine (Summable.tsum_le_tsum ?_ ?_ ?_).trans (geom_tail_13_le n hn)
  · intro j
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [Nat.cast_nonneg (α := ℝ) j])) (sq_nonneg _)
  · have hsum_g := summable_geometric_of_lt_one (Real.exp_pos (-(1 / 2 : ℝ))).le
      (Real.exp_lt_one_iff.2 (by norm_num))
    refine (hsum_g.mul_left (169 * Real.exp (-12))).of_nonneg_of_le (fun _ => by positivity) fun j => ?_
    have h1 : 13 + (j : ℝ) ≤ 13 * Real.exp ((j : ℝ) / 4) := by
      have := Real.add_one_le_exp ((j : ℝ) / 4); linarith
    have hsq : (13 + (j : ℝ)) ^ 2 ≤ 169 * Real.exp ((j : ℝ) / 2) := by
      calc (13 + (j : ℝ)) ^ 2 ≤ (13 * Real.exp ((j : ℝ) / 4)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = 169 * (Real.exp ((j : ℝ) / 4) * Real.exp ((j : ℝ) / 4)) := by ring
        _ = 169 * Real.exp ((j : ℝ) / 2) := by rw [← Real.exp_add]; ring_nf
    have hexp : Real.exp (-((62 + 6 * (j : ℝ)) * n)) ≤ Real.exp (-12) * Real.exp (-(j : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    calc (13 + (j : ℝ)) ^ 2 * Real.exp (-((62 + 6 * (j : ℝ)) * n))
        ≤ (169 * Real.exp ((j : ℝ) / 2)) * (Real.exp (-12) * Real.exp (-(j : ℝ))) :=
          mul_le_mul hsq hexp (by positivity) (by positivity)
      _ = 169 * Real.exp (-12) * Real.exp (-(j : ℝ) / 2) := by
          rw [show 169 * Real.exp ((j : ℝ) / 2) * (Real.exp (-12) * Real.exp (-(j : ℝ))) =
            169 * Real.exp (-12) * (Real.exp ((j : ℝ) / 2) * Real.exp (-(j : ℝ))) by ring,
            ← Real.exp_add]; ring_nf
      _ = 169 * Real.exp (-12) * (Real.exp (-(1 / 2 : ℝ))) ^ j := by
          rw [← Real.exp_nat_mul]; congr 2; ring
  · have hsum_g := summable_geometric_of_lt_one (Real.exp_pos (-(1 / 2 : ℝ))).le
      (Real.exp_lt_one_iff.2 (by norm_num))
    refine (hsum_g.mul_left (169 * Real.exp (-12))).of_nonneg_of_le (fun _ => by positivity) fun j => ?_
    have h1 : 13 + (j : ℝ) ≤ 13 * Real.exp ((j : ℝ) / 4) := by
      have := Real.add_one_le_exp ((j : ℝ) / 4); linarith
    have hsq : (13 + (j : ℝ)) ^ 2 ≤ 169 * Real.exp ((j : ℝ) / 2) := by
      calc (13 + (j : ℝ)) ^ 2 ≤ (13 * Real.exp ((j : ℝ) / 4)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = 169 * (Real.exp ((j : ℝ) / 4) * Real.exp ((j : ℝ) / 4)) := by ring
        _ = 169 * Real.exp ((j : ℝ) / 2) := by rw [← Real.exp_add]; ring_nf
    have hexp : Real.exp (-((12 + (j : ℝ)) * n)) ≤ Real.exp (-12) * Real.exp (-(j : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    calc (13 + (j : ℝ)) ^ 2 * Real.exp (-((12 + (j : ℝ)) * n))
        ≤ (169 * Real.exp ((j : ℝ) / 2)) * (Real.exp (-12) * Real.exp (-(j : ℝ))) :=
          mul_le_mul hsq hexp (by positivity) (by positivity)
      _ = 169 * Real.exp (-12) * Real.exp (-(j : ℝ) / 2) := by
          rw [show 169 * Real.exp ((j : ℝ) / 2) * (Real.exp (-12) * Real.exp (-(j : ℝ))) =
            169 * Real.exp (-12) * (Real.exp ((j : ℝ) / 2) * Real.exp (-(j : ℝ))) by ring,
            ← Real.exp_add]; ring_nf
      _ = 169 * Real.exp (-12) * (Real.exp (-(1 / 2 : ℝ))) ^ j := by
          rw [← Real.exp_nat_mul]; congr 2; ring

private theorem sum_tail_2_le (M : ℕ) (n : ℝ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range M, (2 + (j : ℝ)) ^ 2 * Real.exp (-((7 + 12 * (j : ℝ)) * n)) ≤ 8 := by
  have hterm : ∀ j : ℕ, (2 + (j : ℝ)) ^ 2 * Real.exp (-((7 + 12 * (j : ℝ)) * n)) ≤
      4 * (Real.exp (-1)) ^ j := fun j => by
    have h1 : 2 + (j : ℝ) ≤ 2 * Real.exp ((j : ℝ) / 2) := by
      have := Real.add_one_le_exp ((j : ℝ) / 2); linarith
    have hsq : (2 + (j : ℝ)) ^ 2 ≤ 4 * Real.exp (j : ℝ) := by
      calc (2 + (j : ℝ)) ^ 2 ≤ (2 * Real.exp ((j : ℝ) / 2)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = 4 * (Real.exp ((j : ℝ) / 2) * Real.exp ((j : ℝ) / 2)) := by ring
        _ = 4 * Real.exp (j : ℝ) := by rw [← Real.exp_add]; ring_nf
    have hexp : Real.exp (-((7 + 12 * (j : ℝ)) * n)) ≤ Real.exp (-(2 * (j : ℝ))) :=
      Real.exp_le_exp.2 (by nlinarith)
    calc (2 + (j : ℝ)) ^ 2 * Real.exp (-((7 + 12 * (j : ℝ)) * n))
        ≤ (4 * Real.exp (j : ℝ)) * Real.exp (-(2 * (j : ℝ))) :=
          mul_le_mul hsq hexp (by positivity) (by positivity)
      _ = 4 * Real.exp (-(j : ℝ)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ = 4 * (Real.exp (-1)) ^ j := by rw [← Real.exp_nat_mul]; congr 2; ring
  have hr_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hsg := summable_geometric_of_lt_one (Real.exp_pos (-1)).le hr_lt
  calc ∑ j ∈ Finset.range M, (2 + (j : ℝ)) ^ 2 * Real.exp (-((7 + 12 * (j : ℝ)) * n))
      ≤ ∑ j ∈ Finset.range M, 4 * (Real.exp (-1)) ^ j := Finset.sum_le_sum fun j _ => hterm j
    _ ≤ ∑' j : ℕ, 4 * (Real.exp (-1)) ^ j :=
        (hsg.mul_left 4).sum_le_tsum _ fun _ _ => by positivity
    _ = 4 * (1 - Real.exp (-1))⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt]
    _ ≤ 4 * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
        have he : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    _ = 8 := by norm_num

private theorem discrete_layer_cake_sq (M : ℕ) {δ₀ x : ℝ} (hδ₀ : 0 < δ₀) (hx : 0 ≤ x)
    (hxM : x ≤ δ₀ * (1 + (M : ℝ))) :
    x ^ 2 ≤ δ₀ ^ 2 + ∑ j ∈ Finset.range M,
      (δ₀ * (1 + (j : ℝ) + 1)) ^ 2 * (if δ₀ * (1 + (j : ℝ)) < x then (1 : ℝ) else 0) := by
  by_cases hle : x ≤ δ₀
  · have hnn : 0 ≤ ∑ j ∈ Finset.range M,
        (δ₀ * (1 + (j : ℝ) + 1)) ^ 2 * (if δ₀ * (1 + (j : ℝ)) < x then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    nlinarith
  · push_neg at hle
    have hex : ∃ j : ℕ, j < M ∧ δ₀ * (1 + (j : ℝ)) < x ∧ x ≤ δ₀ * (1 + (j : ℝ) + 1) := by
      have hpos : 0 < x / δ₀ - 1 := by rw [sub_pos, one_lt_div hδ₀]; exact hle
      let m := Nat.ceil (x / δ₀ - 1)
      have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h0 => by
        have := (Nat.ceil_le.1 (h0.le)); linarith
      let j := m - 1
      have hjm : (j : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm_pos]; norm_num
      have hlt : (j : ℝ) < x / δ₀ - 1 := by
        have := Nat.lt_ceil.1 (show j < m by omega); exact this
      have hle' : x / δ₀ - 1 ≤ (m : ℝ) := Nat.le_ceil _
      have hjM : j < M := by
        have hmM : m ≤ M := by
          have hceil : x / δ₀ - 1 ≤ (M : ℝ) := by
            rw [sub_le_iff_le_add, div_le_iff₀ hδ₀]; linarith
          exact_mod_cast (Nat.ceil_le.2 hceil : m ≤ M)
        omega
      refine ⟨j, hjM, ?_, ?_⟩
      · have := (lt_div_iff₀ hδ₀).1 (by linarith : 1 + (j : ℝ) < x / δ₀); linarith
      · have := (div_le_iff₀ hδ₀).1 (by linarith : x / δ₀ ≤ 1 + (j : ℝ) + 1); linarith
    obtain ⟨j, hjM, hlt, hup⟩ := hex
    have hterm : x ^ 2 ≤ (δ₀ * (1 + (j : ℝ) + 1)) ^ 2 *
        (if δ₀ * (1 + (j : ℝ)) < x then (1 : ℝ) else 0) := by
      rw [if_pos hlt, mul_one]; exact pow_le_pow_left₀ hx hup 2
    have hle_sum : (δ₀ * (1 + (j : ℝ) + 1)) ^ 2 *
          (if δ₀ * (1 + (j : ℝ)) < x then (1 : ℝ) else 0) ≤
        ∑ i ∈ Finset.range M,
          (δ₀ * (1 + (i : ℝ) + 1)) ^ 2 * (if δ₀ * (1 + (i : ℝ)) < x then (1 : ℝ) else 0) :=
      Finset.single_le_sum
        (f := fun i : ℕ => (δ₀ * (1 + (i : ℝ) + 1)) ^ 2 * (if δ₀ * (1 + (i : ℝ)) < x then (1 : ℝ) else 0))
        (fun i _ => mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)) (Finset.mem_range.2 hjM)
    nlinarith [sq_nonneg δ₀]

set_option maxHeartbeats 3200000 in
/-- **`costtwo_F` for arbitrary box-`B` supply states (`BSlotData`)** (`[H21]` (6)–(10),
`sampling.tex` lines 322 and 579):
`∑_r ∑_{t : B, r t = none} ‖F_t o_t (genRecFinal r)‖² ≤ (10¹⁶ / λ) b²`. -/
theorem costtwo_F_gen {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (bs : BSlotData P R rL hrL S p H Y θ)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    let rf (r : SampleSeq P.L des) := genRecFinal P bs des ψ r
    ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ ω, ‖(FtSample P R oL rL hoL hrL des HP.a t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 ≤
      (10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2 := by
  classical
  intro rf
  let Ω := LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  let μ := cgaussPi (TC.Dat k × TC.Dat k)
  let n : ℝ := (2 : ℝ) ^ k
  have hn_pos : 0 < n := by positivity
  have hn1 : 1 ≤ n := by dsimp only [n]; exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hm_pos : (0 : ℝ) < (HP.m : ℝ) := by
    rw [HP.hm]; exact mul_pos HP.b_pos (by positivity)
  have ha : 0 ≤ HP.a := HP.a_pos.le
  have hlam0 : 0 ≤ cs.lam := cs.lam_pos.le
  have hlam8 : cs.lam ≤ 1 / 8 := by linarith
  have hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * n := by
    have h1 : (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
    have h2 := mul_le_mul_of_nonneg_left h1 ha
    have h3 : HP.a * (2 * (HP.m : ℝ)) = 2 * cs.lam * n := by
      rw [TC.HighParams.a, TC.HighParams.T₀, HP.hm]
      have hb : HP.b ≠ 0 := HP.b_pos.ne'
      have h2p : (2 : ℝ) ^ k ≠ 0 := hn_pos.ne'
      have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      dsimp only [n]; rw [h4]; field_simp [hb, h2p]
    linarith
  have hm_eq : (HP.m : ℝ) = HP.b * n ^ 2 := by
    rw [HP.hm]; congr 1; dsimp only [n]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hsum_rf : ∑ r : SampleSeq P.L des, ∑ ω : Ω, ‖rf r ω‖ ^ 2 = 1 := by
    let Q := genRecordLaw P bs des hp ψ hψ
    simpa [Q, genRecordLaw, genDevLaw, Records.mass_ofMass, genDevMass, rf] using Q.sum_mass
  -- Step 1: Apply `F_extend` per `(t, r₀)` to replace `FtSample` by `FYSample (.slotOut t)`.
  have hstep1 :
      ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(FtSample P R oL rL hoL hrL des HP.a t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 ≤
        ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(FYSample P R oL rL hoL hrL des HP.a (.slotOut t) r *ᵥ
            (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 := by
    have hswap : ∀ (G : Fin P.L → SampleSeq P.L des → ℝ),
        ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none), G t r =
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
          ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t = none), G t r := fun G => by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : P.pattern t = true <;> simp [ht]
    rw [hswap, hswap]
    refine Finset.sum_le_sum fun t ht => ?_
    have hpat : P.pattern t = true := (Finset.mem_filter.1 ht).2
    let pref (r : SampleSeq P.L des) : SampleSeq P.L des := fun j => if j < t then r j else none
    let prefs := Finset.univ.filter (fun r₀ : SampleSeq P.L des => ∀ j : Fin P.L, t ≤ j → r₀ j = none)
    have hpart : ∀ (G : SampleSeq P.L des → ℝ),
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t = none), G r =
        ∑ r₀ ∈ prefs, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
          (∀ j : Fin P.L, j < t → r j = r₀ j) ∧ r t = none), G r := fun G => by
      rw [← Finset.sum_biUnion]
      · congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, prefs]
        constructor
        · intro hrt; exact ⟨pref r, fun j hj => by simp [pref, not_lt.2 hj],
            fun j hj => by simp [pref, hj], hrt⟩
        · rintro ⟨_, _, _, hrt⟩; exact hrt
      · intro r₁ hr₁ r₂ hr₂ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro r h1 h2
        apply hne; funext j
        by_cases hj : j < t
        · exact ((Finset.mem_filter.1 h1).2.1 j hj).symm.trans ((Finset.mem_filter.1 h2).2.1 j hj)
        · have hle : t ≤ j := le_of_not_gt hj
          rw [(Finset.mem_filter.1 hr₁).2 j hle, (Finset.mem_filter.1 hr₂).2 j hle]
    rw [hpart, hpart]
    exact Finset.sum_le_sum fun r₀ _ =>
      F_extend P oL rL hoL hrL des S hp H Y θ bs ψ HP.a t hpat r₀
  -- Step 2: Apply `undo_unsamp_sum` with `mask = P.pattern`.
  have hstep2 : ∀ r : SampleSeq P.L des,
      ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(FYSample P R oL rL hoL hrL des HP.a (.slotOut t) r *ᵥ
            (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 =
        ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
          ∑ addr ∈ maskedSurvAddrs .v P.pattern rs,
            ∑ ω, ‖(FYSample P R oL rL hoL hrL des HP.a addr r *ᵥ
              (unsampOut P R des P.pattern rs *ᵥ rf r)) ω‖ ^ 2 := fun r => by
    let G (i : Fin P.L) : CMatrix Ω :=
      (FYSample P R oL rL hoL hrL des HP.a (.slotOut i) r)ᴴ *
        FYSample P R oL rL hoL hrL des HP.a (.slotOut i) r
    have hG : ∀ i j, P.pattern i = true → P.pattern j = true → j ≠ i →
        ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
          Commute (G i) (envRegOp (X := Out × P.Junk) (R := R) j M) := fun i j hi hj hji M => by
      have hc := commute_envRegOp_FYSample P R oL rL hoL hrL des HP.a i j hi hj hji r M
      have hcd : Commute (envRegOp (X := Out × P.Junk) (R := R) j M)
          (FYSample P R oL rL hoL hrL des HP.a (.slotOut i) r)ᴴ := by
        have := congrArg Matrix.conjTranspose
          (commute_envRegOp_FYSample P R oL rL hoL hrL des HP.a i j hi hj hji r Mᴴ).eq
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, envRegOp_conjTranspose,
          Matrix.conjTranspose_conjTranspose] at this
        exact this.symm
      exact (hcd.mul_right hc).symm
    have hundo := undo_unsamp_sum P R des P.pattern G hG r (rf r)
    have hquad : ∀ (i : Fin P.L) (w : Ω → ℂ),
        (star w ⬝ᵥ (G i *ᵥ w)).re =
          ∑ ω, ‖(FYSample P R oL rL hoL hrL des HP.a (.slotOut i) r *ᵥ w) ω‖ ^ 2 := fun i w => by
      rw [← re_star_dotProduct_eq_sum_norm_sq', Matrix.star_mulVec,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    simp_rw [hquad] at hundo
    rw [← hundo]
    refine Finset.sum_congr rfl fun rs _ => ?_
    rw [maskedSurvAddrs, Finset.sum_image (fun _ _ _ _ h => listAddr_injective .v h)]
    rfl
  -- Step 3: Split `r` into `Good 40` and `(Good 40)ᶜ`.
  let G_r := Finset.univ.filter fun r : SampleSeq P.L des => r ∈ Good des P.pattern HP.T₀ 40
  let F_rs (r : SampleSeq P.L des) :=
    Finset.univ.filter fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r
  have hsplit_r :
      ∑ r, ∑ rs ∈ F_rs r, ∑ addr ∈ maskedSurvAddrs .v P.pattern rs,
          ∑ ω, ‖(FYSample P R oL rL hoL hrL des HP.a addr r *ᵥ
            (unsampOut P R des P.pattern rs *ᵥ rf r)) ω‖ ^ 2 =
        (∑ r ∈ G_r, ∑ rs ∈ F_rs r, ∑ addr ∈ maskedSurvAddrs .v P.pattern rs,
            ∑ ω, ‖(FYSample P R oL rL hoL hrL des HP.a addr r *ᵥ
              (unsampOut P R des P.pattern rs *ᵥ rf r)) ω‖ ^ 2) +
        (∑ r ∈ G_rᶜ, ∑ rs ∈ F_rs r, ∑ addr ∈ maskedSurvAddrs .v P.pattern rs,
            ∑ ω, ‖(FYSample P R oL rL hoL hrL des HP.a addr r *ᵥ
              (unsampOut P R des P.pattern rs *ᵥ rf r)) ω‖ ^ 2) := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  -- Bad part (`r ∉ Good 40`).
  have hbad :
      ∑ r ∈ G_rᶜ, ∑ rs ∈ F_rs r, ∑ addr ∈ maskedSurvAddrs .v P.pattern rs,
          ∑ ω, ‖(FYSample P R oL rL hoL hrL des HP.a addr r *ᵥ
            (unsampOut P R des P.pattern rs *ᵥ rf r)) ω‖ ^ 2 ≤
        3 * (10 : ℝ) ^ 7 * HP.b ^ 2 := by
    have hpt : ∀ r rs, ∑ addr ∈ maskedSurvAddrs .v P.pattern rs,
          ∑ ω, ‖(FYSample P R oL rL hoL hrL des HP.a addr r *ᵥ
            (unsampOut P R des P.pattern rs *ᵥ rf r)) ω‖ ^ 2 ≤
        (2 * (HP.m : ℝ)) * (400 * (HP.m : ℝ)) ^ 2 *
          ∑ ω, ‖(unsampOut P R des P.pattern rs *ᵥ rf r) ω‖ ^ 2 := fun r rs => by
      have hterm : ∀ addr ∈ maskedSurvAddrs .v P.pattern rs,
          ∑ ω, ‖(FYSample P R oL rL hoL hrL des HP.a addr r *ᵥ
            (unsampOut P R des P.pattern rs *ᵥ rf r)) ω‖ ^ 2 ≤
          (400 * (HP.m : ℝ)) ^ 2 * ∑ ω, ‖(unsampOut P R des P.pattern rs *ᵥ rf r) ω‖ ^ 2 := by
        intro addr haddr
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 haddr
        have hpat : P.pattern t = true := (Finset.mem_filter.1 ht).2.1
        have hnorm : ‖FYSample P R oL rL hoL hrL des HP.a (.slotOut t) r‖ ≤ 400 * (HP.m : ℝ) := by
          refine (norm_FYSample_slotOut_le P oL rL hoL hrL des HP.a ha hlam0 hlam8 hbd t hpat r).trans ?_
          have : (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
          linarith
        exact (TC.sum_norm_sq_mulVec_le _ _).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hcard : ((maskedSurvAddrs .v P.pattern rs).card : ℝ) ≤ 2 * (HP.m : ℝ) := by
        rw [card_maskedSurvAddrs]
        exact_mod_cast ((Finset.card_filter_le _ _).trans (by simpa using hL))
      calc _ ≤ ∑ _addr ∈ maskedSurvAddrs .v P.pattern rs,
              (400 * (HP.m : ℝ)) ^ 2 * ∑ ω, ‖(unsampOut P R des P.pattern rs *ᵥ rf r) ω‖ ^ 2 :=
            Finset.sum_le_sum hterm
        _ = ((maskedSurvAddrs .v P.pattern rs).card : ℝ) *
              ((400 * (HP.m : ℝ)) ^ 2 * ∑ ω, ‖(unsampOut P R des P.pattern rs *ᵥ rf r) ω‖ ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (HP.m : ℝ)) *
              ((400 * (HP.m : ℝ)) ^ 2 * ∑ ω, ‖(unsampOut P R des P.pattern rs *ᵥ rf r) ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hcard (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        _ = 2 * (HP.m : ℝ) * (400 * (HP.m : ℝ)) ^ 2 *
              ∑ ω, ‖(unsampOut P R des P.pattern rs *ᵥ rf r) ω‖ ^ 2 := by ring
    have hmass_bad : ∑ r ∈ G_rᶜ, ∑ ω, ‖rf r ω‖ ^ 2 ≤ 10 * Real.exp (-(5 / 2 : ℝ) * HP.b) := by
      let Q := genRecordLaw P bs des hp ψ hψ
      have hb := gen_bad_mass_le_exp P bs des hp ψ hψ HP hL (K := 40) (by norm_num)
      have hmeas : Q.law.toOuterMeasure (Good des P.pattern HP.T₀ 40)ᶜ =
          ENNReal.ofReal (∑ r ∈ G_rᶜ, ∑ ω, ‖rf r ω‖ ^ 2) := by
        rw [Q.toOuterMeasure_eq_ofReal_expect, Records.expect]
        congr 1
        rw [show G_rᶜ = Finset.univ.filter (fun r : SampleSeq P.L des => r ∈ (Good des P.pattern HP.T₀ 40)ᶜ) by
          ext r; simp [G_r], Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hm : Q.mass r = ∑ ω, ‖rf r ω‖ ^ 2 := by
          dsimp only [Q, genRecordLaw, genDevLaw]
          rw [Records.mass_ofMass]; rfl
        by_cases h : r ∈ (Good des P.pattern HP.T₀ 40)ᶜ <;> simp [h, hm]
      rw [hmeas] at hb
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hb
      simpa only [show -(1 / 16 : ℝ) * 40 * HP.b = -(5 / 2 : ℝ) * HP.b by ring] using hreal
    have hm_le_b3 : (HP.m : ℝ) ≤ HP.b ^ 3 := by
      rw [hm_eq]
      calc HP.b * n ^ 2 ≤ HP.b * HP.b ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hn_pos.le HP.n_le_b 2) HP.b_pos.le
        _ = HP.b ^ 3 := by ring
    have htail_b : HP.b ^ 7 * Real.exp (-(5 / 2 : ℝ) * HP.b) ≤ 9 := by
      have h := Real.pow_div_factorial_le_exp ((5 / 2 : ℝ) * HP.b) (by linarith [HP.b_pos]) 7
      have hexp : HP.b ^ 7 * Real.exp (-(5 / 2 : ℝ) * HP.b) =
          HP.b ^ 7 / Real.exp ((5 / 2 : ℝ) * HP.b) := by
        rw [show -(5 / 2 : ℝ) * HP.b = -((5 / 2 : ℝ) * HP.b) by ring, Real.exp_neg]; ring
      rw [hexp, div_le_iff₀ (Real.exp_pos _)]
      norm_num [Nat.factorial] at h
      rw [mul_pow] at h; norm_num at h
      nlinarith [pow_nonneg HP.b_pos.le 7]
    calc _ ≤ ∑ r ∈ G_rᶜ, (2 * (HP.m : ℝ)) * (400 * (HP.m : ℝ)) ^ 2 *
              ∑ rs ∈ F_rs r, ∑ ω, ‖(unsampOut P R des P.pattern rs *ᵥ rf r) ω‖ ^ 2 := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun rs _ => hpt r rs
      _ = 320000 * (HP.m : ℝ) ^ 3 * ∑ r ∈ G_rᶜ, ∑ ω, ‖rf r ω‖ ^ 2 := by
            have hfib : ∀ r : SampleSeq P.L des,
                ∑ rs ∈ F_rs r, ∑ ω, ‖(unsampOut P R des P.pattern rs *ᵥ rf r) ω‖ ^ 2 =
                ∑ ω, ‖rf r ω‖ ^ 2 := fun r =>
              sum_normSq_unsampOut_fiber P R des P.pattern r (rf r)
            simp_rw [hfib]
            rw [← Finset.mul_sum]; ring
      _ ≤ 320000 * (HP.m : ℝ) ^ 3 * (10 * Real.exp (-(5 / 2 : ℝ) * HP.b)) := by gcongr
      _ ≤ 320000 * (HP.b ^ 3) ^ 3 * (10 * Real.exp (-(5 / 2 : ℝ) * HP.b)) := by gcongr
      _ = 3200000 * HP.b ^ 2 * (HP.b ^ 7 * Real.exp (-(5 / 2 : ℝ) * HP.b)) := by ring
      _ ≤ 3200000 * HP.b ^ 2 * 9 := by gcongr
      _ ≤ 3 * (10 : ℝ) ^ 7 * HP.b ^ 2 := by nlinarith [sq_nonneg HP.b]
  -- Step 4: Good part (`r ∈ Good 40`) via `F_resolution_le_net`, `FYExt_mulVec_kron`,
  -- `rankOne_polarize`, `signedFTest_eq_sum`, and `signedBellSum_sq_le_pointwise`.
  let c₁ : ℝ := 1 / cs.lam + 306
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have h1_c1_le : 1 + c₁ ≤ 3 / cs.lam := by
    dsimp [c₁]
    have h160 : (160 : ℝ) ≤ 1 / cs.lam := by
      rw [le_div_iff₀ cs.lam_pos]; linarith
    have : (1 : ℝ) + (1 / cs.lam + 306) = 1 / cs.lam + 307 := by ring
    rw [this, show 3 / cs.lam = 1 / cs.lam + 2 * (1 / cs.lam) by ring]
    linarith
  let a₁ : ℝ := 144 * Real.sqrt (1 + c₁) * Real.sqrt (HP.b / n)
  have ha₁_sq : a₁ ^ 2 = 20736 * (1 + c₁) * HP.b / n := by
    dsimp [a₁]
    calc (144 * Real.sqrt (1 + c₁) * Real.sqrt (HP.b / n)) ^ 2
        = 20736 * Real.sqrt (1 + c₁) ^ 2 * Real.sqrt (HP.b / n) ^ 2 := by ring
      _ = 20736 * (1 + c₁) * (HP.b / n) := by
          rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (div_nonneg HP.b_pos.le hn_pos.le)]
      _ = 20736 * (1 + c₁) * HP.b / n := by ring
  let δ₀ : ℝ := 12 * Real.sqrt ((HP.m : ℝ) * n)
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hδ₀_div : (δ₀ / n ^ 2) ^ 2 = 144 * HP.b / n := by
    dsimp [δ₀]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), hm_eq]
    field_simp [hn_pos.ne']; ring
  let M_cap : ℕ := 2 * HP.m + 1
  let 𝒩 := sphereNet (TC.Dat k)
  have h𝒩_ne : 𝒩.Nonempty := sphereNet_nonempty (ι := TC.Dat k)
  have h𝒩_card : (𝒩.card : ℝ) ≤ Real.exp (5 * n) := by
    simpa [TC.card_dat, n] using card_sphereNet_le_exp (TC.Dat k)
  -- Helper: `rankOne_polarize` + `signedFTest_eq_sum` + `signedBellSum_sq_le_pointwise`
  -- + discrete layer-cake, choosing `q` as a function of `(j_dat, z, α)` independent of `r, rs, g`.
  have hpol_exists : ∀ (j : TC.Dat k) (z : EuclideanSpace ℂ (TC.Dat k)), z ∈ 𝒩 →
      ∃ (coeff : Fin 4 → ℂ) (q : Fin 4 → TC.Dat k → ℂ),
        (∀ α, ‖coeff α‖ ≤ 1) ∧
        (∀ α, star (q α) ⬝ᵥ q α = 1) ∧
        Matrix.vecMulVec (Pi.single j (1 : ℂ)) (star (star (WithLp.ofLp z))) =
          ∑ α : Fin 4, coeff α • Matrix.vecMulVec (q α) (star (q α)) := by
    intro j z hz
    have hw : star (star (WithLp.ofLp z)) ⬝ᵥ star (WithLp.ofLp z) = 1 := by
      rw [star_star, dotProduct_comm]
      have h1 : star (WithLp.ofLp z) ⬝ᵥ WithLp.ofLp z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
      rw [h1, norm_of_mem_sphereNet hz]; simp
    exact rankOne_polarize j hw
  choose coeffP qP hcoeffP hqP heqP using fun (j : TC.Dat k) (z : {z // z ∈ 𝒩}) =>
    hpol_exists j z.1 z.2
  -- For a fixed `r ∈ Good 40`, bound `∑ rs ∈ F_rs r, ∑ addr ∈ S_rs, ‖FYSample addr r * w_rs‖²`.
  let bad1Set (j₁ : ℕ) (rs' : Fin P.L → SignedFRec des) : Finset (ℕ × ℕ) :=
    (Finset.range ((signedFPosAddrs rs').card + 1) ×ˢ
      Finset.range ((signedFNegAddrs rs').card + 1)).filter fun q =>
      ⌊c₁ * (12 + (j₁ : ℝ)) * HP.b⌋₊ < q.1 + q.2 ∨
      24 * Real.sqrt (1 + c₁) * (12 + (j₁ : ℝ)) * Real.sqrt (n * HP.b) < |(q.1 : ℝ) - (q.2 : ℝ)|
  let bad2Cond (j₂ : ℕ) (rs' : Fin P.L → SignedFRec des) : Prop :=
    δ₀ * (1 + (j₂ : ℝ)) < |((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)|
  let F_rs_F (r : SampleSeq P.L des) :=
    Finset.univ.filter fun rs' : Fin P.L → SignedFRec des => (fun i => (rs' i).sample) = r
  have hgood_r : ∀ r ∈ G_r,
      ∑ rs ∈ F_rs r, ∑ addr ∈ maskedSurvAddrs .v P.pattern rs,
          ∑ ω, ‖(FYSample P R oL rL hoL hrL des HP.a addr r *ᵥ
            (unsampOut P R des P.pattern rs *ᵥ rf r)) ω‖ ^ 2 ≤
        26 * (HP.m : ℝ) * n⁻¹ ^ 2 * 4 * (150 : ℝ) ^ 2 * 2 *
          (n * 4 * ((a₁ * 12) ^ 2 + 4 * a₁ ^ 2 + 144 * HP.b / n) * ∑ ω, ‖rf r ω‖ ^ 2 +
           ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4,
             (∑ j₁ ∈ Finset.range M_cap, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
               ∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
                 ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → SignedFDirRec des =>
                   (fun i => (rd i).toSignedF) = rs' ∧ signedFHitPos rd = p.1 ∧ signedFHitNeg rd = p.2),
                   ∑ ω, ‖(signedFDirOut P R des (star (WithLp.ofLp w')) rd *ᵥ
                     (signedFOut P R des HP.a (qP j z α) rs' *ᵥ rf r)) ω‖ ^ 2 +
              ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
               ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂),
                 ∑ ω, ‖(signedFOut P R des HP.a (qP j z α) rs' *ᵥ rf r) ω‖ ^ 2)) +
        (2 : ℝ) * 10 ^ 6 * ∑ ω, ‖rf r ω‖ ^ 2 := by
    intro r _
    have hper_rs : ∀ rs ∈ F_rs r,
        ∑ addr ∈ maskedSurvAddrs .v P.pattern rs,
            ∑ ω, ‖(FYSample P R oL rL hoL hrL des HP.a addr r *ᵥ
              (unsampOut P R des P.pattern rs *ᵥ rf r)) ω‖ ^ 2 ≤
          26 * (HP.m : ℝ) * n⁻¹ ^ 2 * 4 * (150 : ℝ) ^ 2 * 2 *
            (n * 4 * ((a₁ * 12) ^ 2 + 4 * a₁ ^ 2 + 144 * HP.b / n) *
                ∑ ω, ‖(unsampOut P R des P.pattern rs *ᵥ rf r) ω‖ ^ 2 +
             ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4,
               (∑ j₁ ∈ Finset.range M_cap, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                 ∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
                   ∑ ω, ‖((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                     regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
                     signedFOut P R des HP.a (qP j z α) rs') *ᵥ
                     (unsampOut P R des P.pattern rs *ᵥ rf r)) ω‖ ^ 2 +
                ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                 ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂),
                   ∑ ω, ‖(signedFOut P R des HP.a (qP j z α) rs' *ᵥ
                     (unsampOut P R des P.pattern rs *ᵥ rf r)) ω‖ ^ 2)) +
          (2 : ℝ) * 10 ^ 6 * ∑ ω, ‖(unsampOut P R des P.pattern rs *ᵥ rf r) ω‖ ^ 2 := by
      intro rs _
      set S_rs := maskedSurvAddrs .v P.pattern rs
      set w_rs := unsampOut P R des P.pattern rs *ᵥ rf r
      have hScard : S_rs.card ≤ 2 * HP.m := by
        rw [card_maskedSurvAddrs]; exact (Finset.card_filter_le _ _).trans (by simpa using hL)
      have hS_ref : ∀ addr ∈ S_rs, addr ≠ .ref := fun addr haddr => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 haddr; simp [listAddr]
      have hS_A : ∀ addr ∈ S_rs, ∀ s : Fin P.L, P.pattern s = false →
          addr ≠ .slotIn s ∧ addr ≠ .slotOut s := fun addr haddr s hs => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 haddr
        have hpat : P.pattern t = true := (Finset.mem_filter.1 ht).2.1
        have hts : t ≠ s := fun h => by subst h; rw [hs] at hpat; cases hpat
        simp [listAddr, hts]
      have hsupp_rs : regPresProj ℛ S_rs *ᵥ w_rs = w_rs :=
        regPresProj_mulVec_unsampOut P R oL rL hoL hrL des .v P.pattern rs (rf r)
      obtain ⟨ψ_rs, hQA_rs, hres_rs⟩ :=
        F_resolution_le_net P oL rL hoL hrL des HP hL hlam r S_rs hScard hS_ref hS_A w_rs hsupp_rs
      refine hres_rs.trans (add_le_add ?_ le_rfl)
      let η (z' : Ω) (g : TC.Dat k × TC.Dat k → ℂ) : Ω → ℂ := gaussBra S_rs.card g *ᵥ ψ_rs z'
      have hpt_bound : ∀ (z' : Ω) (g : TC.Dat k × TC.Dat k → ℂ),
          𝒩.sup' h𝒩_ne (fun z => ∑ p : TC.Dat k × Ω,
            ‖(FYExt P R oL rL hoL hrL des HP.a r *ᵥ
              (fun q => WithLp.ofLp z q.1 * η z' g q.2)) p‖ ^ 2) ≤
          n⁻¹ ^ 2 * 4 * (150 : ℝ) ^ 2 * 2 *
            (n * 4 * ((a₁ * 12) ^ 2 + 4 * a₁ ^ 2 + 144 * HP.b / n) * ∑ ω, ‖η z' g ω‖ ^ 2 +
             ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4,
               (∑ j₁ ∈ Finset.range M_cap, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                 ∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
                   ∑ ω, ‖((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                     regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
                     signedFOut P R des HP.a (qP j z α) rs') *ᵥ η z' g) ω‖ ^ 2 +
                ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                 ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂),
                   ∑ ω, ‖(signedFOut P R des HP.a (qP j z α) rs' *ᵥ η z' g) ω‖ ^ 2)) := by
        intro z' g
        refine Finset.sup'_le h𝒩_ne _ fun z hz => ?_
        rw [FYExt_mulVec_kron]
        have hper_j : ∀ j : TC.Dat k,
            ∑ ω, ‖(signedFTestMat P R oL rL hoL hrL des HP.a
                (Matrix.vecMulVec (Pi.single j (1 : ℂ)) (star (star (WithLp.ofLp z)))) r *ᵥ η z' g) ω‖ ^ 2 ≤
            4 * (150 : ℝ) ^ 2 * 2 *
              (4 * ((a₁ * 12) ^ 2 + 4 * a₁ ^ 2 + 144 * HP.b / n) * ∑ ω, ‖η z' g ω‖ ^ 2 +
               ∑ α : Fin 4,
                 (∑ j₁ ∈ Finset.range M_cap, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                   ∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
                     ∑ ω, ‖((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                       regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
                       signedFOut P R des HP.a (qP j ⟨z, hz⟩ α) rs') *ᵥ η z' g) ω‖ ^ 2 +
                  ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                   ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂),
                     ∑ ω, ‖(signedFOut P R des HP.a (qP j ⟨z, hz⟩ α) rs' *ᵥ η z' g) ω‖ ^ 2)) := by
          intro j
          have hpol := heqP j ⟨z, hz⟩
          rw [hpol, signedFTestMat_sum]
          have hcs4 : ∑ ω, ‖((∑ α : Fin 4, signedFTestMat P R oL rL hoL hrL des HP.a
                (coeffP j ⟨z, hz⟩ α • Matrix.vecMulVec (qP j ⟨z, hz⟩ α) (star (qP j ⟨z, hz⟩ α))) r) *ᵥ
                η z' g) ω‖ ^ 2 ≤
              4 * ∑ α : Fin 4, ∑ ω, ‖(signedFTestMat P R oL rL hoL hrL des HP.a
                (Matrix.vecMulVec (qP j ⟨z, hz⟩ α) (star (qP j ⟨z, hz⟩ α))) r *ᵥ η z' g) ω‖ ^ 2 := by
            simp_rw [Matrix.sum_mulVec, Finset.sum_apply, signedFTestMat_smul,
              Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_le_sum fun ω _ => ?_
            rw [← Finset.mul_sum]
            calc ‖∑ α : Fin 4, coeffP j ⟨z, hz⟩ α *
                    (signedFTestMat P R oL rL hoL hrL des HP.a
                      (Matrix.vecMulVec (qP j ⟨z, hz⟩ α) (star (qP j ⟨z, hz⟩ α))) r *ᵥ η z' g) ω‖ ^ 2
                ≤ (∑ α : Fin 4, ‖(signedFTestMat P R oL rL hoL hrL des HP.a
                    (Matrix.vecMulVec (qP j ⟨z, hz⟩ α) (star (qP j ⟨z, hz⟩ α))) r *ᵥ η z' g) ω‖) ^ 2 := by
                  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
                  exact Finset.sum_le_sum fun α _ => by
                    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hcoeffP j ⟨z, hz⟩ α)
              _ ≤ 4 * ∑ α : Fin 4, ‖(signedFTestMat P R oL rL hoL hrL des HP.a
                    (Matrix.vecMulVec (qP j ⟨z, hz⟩ α) (star (qP j ⟨z, hz⟩ α))) r *ᵥ η z' g) ω‖ ^ 2 := by
                  simpa using Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
                    (f := fun _ : Fin 4 => (1 : ℝ))
                    (g := fun α : Fin 4 => ‖(signedFTestMat P R oL rL hoL hrL des HP.a
                      (Matrix.vecMulVec (qP j ⟨z, hz⟩ α) (star (qP j ⟨z, hz⟩ α))) r *ᵥ η z' g) ω‖)
          refine hcs4.trans ?_
          have hper_α : ∀ α : Fin 4,
              ∑ ω, ‖(signedFTestMat P R oL rL hoL hrL des HP.a
                  (Matrix.vecMulVec (qP j ⟨z, hz⟩ α) (star (qP j ⟨z, hz⟩ α))) r *ᵥ η z' g) ω‖ ^ 2 ≤
              (150 : ℝ) ^ 2 * 2 *
                (((a₁ * 12) ^ 2 + 4 * a₁ ^ 2 + 144 * HP.b / n) * ∑ ω, ‖η z' g ω‖ ^ 2 +
                 ∑ j₁ ∈ Finset.range M_cap, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                   ∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
                     ∑ ω, ‖((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                       regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
                       signedFOut P R des HP.a (qP j ⟨z, hz⟩ α) rs') *ᵥ η z' g) ω‖ ^ 2 +
                 ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                   ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂),
                     ∑ ω, ‖(signedFOut P R des HP.a (qP j ⟨z, hz⟩ α) rs' *ᵥ η z' g) ω‖ ^ 2) := by
            intro α
            set q := qP j ⟨z, hz⟩ α
            have hq := hqP j ⟨z, hz⟩ α
            rw [signedFTest_eq_sum P R oL rL hoL hrL des HP.a ha hlam0 hlam8 hbd hq r]
            have h32c : (32 * cF : ℝ) = 150 := by unfold cF; norm_num
            rw [h32c, Matrix.smul_mulVec]
            simp_rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 150), mul_pow, ← Finset.mul_sum]
            rw [Matrix.sum_mulVec]
            have hK_comp := sum_signedFOut_conjTranspose_mul_fiber P R des HP.a ha hlam0 hlam8 hbd hq r
            let ξ (rs' : Fin P.L → SignedFRec des) : Ω → ℂ := signedFOut P R des HP.a q rs' *ᵥ η z' g
            have hξ_sum : ∑ rs' ∈ F_rs_F r, ∑ ω, ‖ξ rs' ω‖ ^ 2 = ∑ ω, ‖η z' g ω‖ ^ 2 :=
              sum_normSq_signedFOut_fiber P R des HP.a ha hlam0 hlam8 hbd hq r (η z' g)
            have hcs_K : ∑ ω, ‖(∑ rs' ∈ F_rs_F r, ((signedFOut P R des HP.a q rs')ᴴ *
                  ((Ssum ℛ .ref (signedFPosAddrs rs') - Ssum ℛ .ref (signedFNegAddrs rs')) -
                    ((((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)) /
                      (4 : ℝ) ^ k : ℝ) • ℛ.op1 .ref 1) *
                  signedFOut P R des HP.a q rs') *ᵥ η z' g) ω‖ ^ 2 ≤
                2 * (∑ rs' ∈ F_rs_F r, ∑ ω, ‖((Ssum ℛ .ref (signedFPosAddrs rs') -
                      Ssum ℛ .ref (signedFNegAddrs rs')) *ᵥ ξ rs') ω‖ ^ 2) +
                2 * (∑ rs' ∈ F_rs_F r,
                      ((((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)) /
                        n ^ 2) ^ 2 * ∑ ω, ‖ξ rs' ω‖ ^ 2) := by
              have h1 := sum_normSq_kraus_adj_cs (F_rs_F r)
                (fun rs' => signedFOut P R des HP.a q rs') hK_comp
                (fun rs' => ((Ssum ℛ .ref (signedFPosAddrs rs') - Ssum ℛ .ref (signedFNegAddrs rs')) -
                  ((((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)) /
                    (4 : ℝ) ^ k : ℝ) • ℛ.op1 .ref 1) *ᵥ ξ rs')
              have hstep : ∑ ω, ‖(∑ rs' ∈ F_rs_F r, ((signedFOut P R des HP.a q rs')ᴴ *
                    ((Ssum ℛ .ref (signedFPosAddrs rs') - Ssum ℛ .ref (signedFNegAddrs rs')) -
                      ((((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)) /
                        (4 : ℝ) ^ k : ℝ) • ℛ.op1 .ref 1) *
                    signedFOut P R des HP.a q rs') *ᵥ η z' g) ω‖ ^ 2 ≤
                  ∑ rs' ∈ F_rs_F r, ∑ ω, ‖(((Ssum ℛ .ref (signedFPosAddrs rs') -
                    Ssum ℛ .ref (signedFNegAddrs rs')) -
                      ((((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)) /
                        (4 : ℝ) ^ k : ℝ) • ℛ.op1 .ref 1) *ᵥ ξ rs') ω‖ ^ 2 := by
                have hrew : ∑ rs' ∈ F_rs_F r, ((signedFOut P R des HP.a q rs')ᴴ *
                      ((Ssum ℛ .ref (signedFPosAddrs rs') - Ssum ℛ .ref (signedFNegAddrs rs')) -
                        ((((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)) /
                          (4 : ℝ) ^ k : ℝ) • ℛ.op1 .ref 1) *
                      signedFOut P R des HP.a q rs') *ᵥ η z' g =
                    ∑ rs' ∈ F_rs_F r, (signedFOut P R des HP.a q rs')ᴴ *ᵥ
                      (((Ssum ℛ .ref (signedFPosAddrs rs') - Ssum ℛ .ref (signedFNegAddrs rs')) -
                        ((((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)) /
                          (4 : ℝ) ^ k : ℝ) • ℛ.op1 .ref 1) *ᵥ ξ rs') := by
                  refine Finset.sum_congr rfl fun rs' _ => ?_
                  dsimp only [ξ]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
                rw [hrew]; exact h1
              refine hstep.trans ?_
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun rs' _ => ?_
              have h2 : ∑ ω, ‖(((Ssum ℛ .ref (signedFPosAddrs rs') - Ssum ℛ .ref (signedFNegAddrs rs')) -
                    ((((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)) /
                      (4 : ℝ) ^ k : ℝ) • ℛ.op1 .ref 1) *ᵥ ξ rs') ω‖ ^ 2 ≤
                  2 * ∑ ω, ‖((Ssum ℛ .ref (signedFPosAddrs rs') - Ssum ℛ .ref (signedFNegAddrs rs')) *ᵥ ξ rs') ω‖ ^ 2 +
                  2 * ∑ ω, ‖(((((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)) /
                    (4 : ℝ) ^ k : ℝ) • (ℛ.op1 .ref 1 *ᵥ ξ rs')) ω‖ ^ 2 := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_le_sum fun ω _ => ?_
                rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec]
                set x₁ := ‖((Ssum ℛ .ref (signedFPosAddrs rs') - Ssum ℛ .ref (signedFNegAddrs rs')) *ᵥ ξ rs') ω‖
                set x₂ := ‖((((((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)) /
                    (4 : ℝ) ^ k : ℝ) • (ℛ.op1 .ref 1 *ᵥ ξ rs')) ω)‖
                have htri : ‖(((Ssum ℛ .ref (signedFPosAddrs rs') - Ssum ℛ .ref (signedFNegAddrs rs')) *ᵥ ξ rs' -
                    ((((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)) /
                      (4 : ℝ) ^ k : ℝ) • (ℛ.op1 .ref 1 *ᵥ ξ rs')) ω)‖ ≤ x₁ + x₂ := by
                  simpa only [Pi.sub_apply] using norm_sub_le _ _
                calc ‖(((Ssum ℛ .ref (signedFPosAddrs rs') - Ssum ℛ .ref (signedFNegAddrs rs')) *ᵥ ξ rs' -
                      ((((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)) /
                        (4 : ℝ) ^ k : ℝ) • (ℛ.op1 .ref 1 *ᵥ ξ rs')) ω)‖ ^ 2
                    ≤ (x₁ + x₂) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
                  _ ≤ 2 * x₁ ^ 2 + 2 * x₂ ^ 2 := by nlinarith only [sq_nonneg (x₁ - x₂)]
              refine h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
              have h4n : (4 : ℝ) ^ k = n ^ 2 := by dsimp only [n]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
              rw [h4n]
              have hsc : ∀ ω : Ω, ‖(((((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)) /
                    n ^ 2 : ℝ) • (ℛ.op1 .ref 1 *ᵥ ξ rs')) ω‖ ^ 2 =
                  ((((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)) / n ^ 2) ^ 2 *
                    ‖(ℛ.op1 .ref 1 *ᵥ ξ rs') ω‖ ^ 2 := fun ω => by
                change ‖((((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)) / n ^ 2 : ℝ) •
                  ((ℛ.op1 .ref 1 *ᵥ ξ rs') ω)‖ ^ 2 = _
                rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
              simp_rw [hsc, ← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left
                (normSq_proj_le
                  (show (ℛ.op1 .ref 1)ᴴ = ℛ.op1 .ref 1 by rw [ℛ.op1_conjTranspose, Matrix.conjTranspose_one])
                  (show ℛ.op1 .ref 1 * ℛ.op1 .ref 1 = ℛ.op1 .ref 1 by rw [← ℛ.op1_mul, Matrix.one_mul])
                  (ξ rs')) (sq_nonneg _)
            -- Bound `T₁` via `signedBellSum_sq_le_pointwise`.
            have hT1 := signedBellSum_sq_le_pointwise ℛ .ref signedFPosAddrs signedFNegAddrs
              (F_rs_F r) (fun rs' _ => disjoint_signedFAddrs rs')
              (fun rs' _ => by
                simp [signedFPosAddrs, signedFNegAddrs])
              ξ (fun rs' _ => regPresProj_mulVec_signedFOut P oL rL hoL hrL des HP.a q rs' (η z' g))
              HP.n_le_b hc₁_pos (u₀ := 12) (by norm_num)
            have hT1' : ∑ rs' ∈ F_rs_F r, ∑ ω, ‖((Ssum ℛ .ref (signedFPosAddrs rs') -
                  Ssum ℛ .ref (signedFNegAddrs rs')) *ᵥ ξ rs') ω‖ ^ 2 ≤
                ((a₁ * 12) ^ 2 + 4 * a₁ ^ 2) * ∑ ω, ‖η z' g ω‖ ^ 2 +
                ∑ j₁ ∈ Finset.range M_cap, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                  ∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
                    ∑ ω, ‖((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                      regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
                      signedFOut P R des HP.a q rs') *ᵥ η z' g) ω‖ ^ 2 := by
              have hquad_eq : ∀ (rs' : Fin P.L → SignedFRec des) (w' : EuclideanSpace ℂ (TC.Dat k))
                  (hw' : w' ∈ 𝒩) (p : ℕ × ℕ),
                  (star (ξ rs') ⬝ᵥ ((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                    regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2) *ᵥ ξ rs')).re =
                  ∑ ω, ‖((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                    regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
                    signedFOut P R des HP.a q rs') *ᵥ η z' g) ω‖ ^ 2 := fun rs' w' hw' p => by
                have hw1 : star (star (WithLp.ofLp w')) ⬝ᵥ star (WithLp.ofLp w') = 1 := by
                  rw [star_star, dotProduct_comm]
                  have h1 : star (WithLp.ofLp w') ⬝ᵥ WithLp.ofLp w' = ((‖w'‖ ^ 2 : ℝ) : ℂ) := by
                    rw [EuclideanSpace.norm_sq_eq]
                    simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
                  rw [h1, norm_of_mem_sphereNet hw']; simp
                set P1 := regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1
                set P2 := regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2
                have hH1 : P1ᴴ = P1 := (regCountProj_isHermitian ℛ _ _ _).eq
                have hH2 : P2ᴴ = P2 := (regCountProj_isHermitian ℛ _ _ _).eq
                have hP1 : P1 * P1 = P1 := by simpa using regCountProj_mul_regCountProj ℛ _ hw1 p.1 p.1
                have hP2 : P2 * P2 = P2 := by simpa using regCountProj_mul_regCountProj ℛ _ hw1 p.2 p.2
                have hcomm : Commute P1 P2 := Commute.sum_right _ _ _ fun A _ =>
                  Finset.noncommProd_commute _ _ _ _ fun b hb =>
                    regCountProj_commute_op1 ℛ _ (Finset.disjoint_right.1 (disjoint_signedFAddrs rs') hb) _ _ _
                have hprod : (P1 * P2)ᴴ * (P1 * P2) = P1 * P2 := by
                  rw [Matrix.conjTranspose_mul, hH1, hH2, hcomm.symm.eq, Matrix.mul_assoc,
                    ← Matrix.mul_assoc P2, hcomm.symm.eq, Matrix.mul_assoc, hP2,
                    ← Matrix.mul_assoc, hP1]
                calc (star (ξ rs') ⬝ᵥ ((P1 * P2) *ᵥ ξ rs')).re
                    = (star (ξ rs') ⬝ᵥ (((P1 * P2)ᴴ * (P1 * P2)) *ᵥ ξ rs')).re := by rw [hprod]
                  _ = (star ((P1 * P2) *ᵥ ξ rs') ⬝ᵥ ((P1 * P2) *ᵥ ξ rs')).re := by
                      conv_rhs => rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
                  _ = ∑ ω, ‖((P1 * P2 * signedFOut P R des HP.a q rs') *ᵥ η z' g) ω‖ ^ 2 := by
                      rw [re_star_dotProduct_eq_sum_norm_sq']
                      dsimp only [ξ]; simp_rw [← Matrix.mulVec_mulVec]
              have hbad_empty : ∀ j₁ : ℕ, M_cap ≤ j₁ → ∀ rs' ∈ F_rs_F r, bad1Set j₁ rs' = ∅ := by
                intro j₁ hj₁ rs' _
                rw [Finset.eq_empty_iff_forall_notMem]
                intro q hq
                obtain ⟨hmem, hcond⟩ := Finset.mem_filter.1 hq
                obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hmem
                have h1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq1)
                have h2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq2)
                have hsum_le : q.1 + q.2 ≤ 2 * HP.m := by
                  have hd := Finset.card_union_of_disjoint (disjoint_signedFAddrs rs')
                  have hsub : (signedFPosAddrs rs' ∪ signedFNegAddrs rs').card ≤ P.L := by
                    calc (signedFPosAddrs rs' ∪ signedFNegAddrs rs').card
                        ≤ (Finset.univ.image (TC.Addr.slotIn (L := P.L))).card :=
                          Finset.card_le_card fun a ha => by
                            rcases Finset.mem_union.1 ha with h1' | h2'
                            · obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 h1'
                              exact Finset.mem_image_of_mem _ (Finset.mem_univ s)
                            · obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 h2'
                              exact Finset.mem_image_of_mem _ (Finset.mem_univ s)
                      _ ≤ P.L := (Finset.card_image_le).trans_eq (by simp)
                  omega
                rcases hcond with hlt1 | hlt2
                · have hge : (2 * HP.m : ℝ) ≤ c₁ * (12 + (j₁ : ℝ)) * HP.b := by
                    have hjm : (2 * HP.m : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast (by omega : 2 * HP.m ≤ j₁)
                    have hc : (1 : ℝ) ≤ c₁ := by dsimp [c₁]; linarith [show 0 ≤ 1 / cs.lam by positivity]
                    have hb1 : (1 : ℝ) ≤ HP.b :=
                      le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) HP.n_le_b
                    calc (2 * HP.m : ℝ) ≤ (j₁ : ℝ) := hjm
                      _ ≤ 12 + (j₁ : ℝ) := by linarith
                      _ ≤ c₁ * (12 + (j₁ : ℝ)) := le_mul_of_one_le_left (by positivity) hc
                      _ ≤ c₁ * (12 + (j₁ : ℝ)) * HP.b := le_mul_of_one_le_right (by positivity) hb1
                  have : 2 * HP.m ≤ ⌊c₁ * (12 + (j₁ : ℝ)) * HP.b⌋₊ := Nat.le_floor (by exact_mod_cast hge)
                  omega
                · have hdiff : |(q.1 : ℝ) - (q.2 : ℝ)| ≤ (2 * HP.m : ℝ) := by
                    have h1' : (q.1 : ℝ) ≤ (2 * HP.m : ℝ) := by exact_mod_cast (by omega : q.1 ≤ 2 * HP.m)
                    have h2' : (q.2 : ℝ) ≤ (2 * HP.m : ℝ) := by exact_mod_cast (by omega : q.2 ≤ 2 * HP.m)
                    exact abs_le.2 ⟨by linarith [Nat.cast_nonneg (α := ℝ) q.1],
                      by linarith [Nat.cast_nonneg (α := ℝ) q.2]⟩
                  have hge : (2 * HP.m : ℝ) ≤ 24 * Real.sqrt (1 + c₁) * (12 + (j₁ : ℝ)) * Real.sqrt (n * HP.b) := by
                    have hjm : (2 * HP.m : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast (by omega : 2 * HP.m ≤ j₁)
                    have hs1 : 1 ≤ Real.sqrt (1 + c₁) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
                    have hs2 : 1 ≤ Real.sqrt (n * HP.b) := by
                      rw [Real.le_sqrt (by norm_num) (mul_nonneg hn_pos.le HP.b_pos.le)]
                      simpa only [one_pow] using one_le_mul_of_one_le_of_one_le hn1 (le_trans hn1 HP.n_le_b)
                    calc (2 * HP.m : ℝ) ≤ 12 + (j₁ : ℝ) := by linarith
                      _ ≤ 24 * Real.sqrt (1 + c₁) * (12 + (j₁ : ℝ)) := by
                          have : 1 ≤ 24 * Real.sqrt (1 + c₁) := by linarith
                          exact le_mul_of_one_le_left (by positivity) this
                      _ ≤ 24 * Real.sqrt (1 + c₁) * (12 + (j₁ : ℝ)) * Real.sqrt (n * HP.b) :=
                          le_mul_of_one_le_right (by positivity) hs2
                  linarith
              have htsum_split :
                  ∑' j₁ : ℕ, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                    ((∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
                        (star (ξ rs') ⬝ᵥ ((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                          regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2) *ᵥ ξ rs')).re) +
                      4 * Real.exp (-((12 + (j₁ : ℝ)) * n)) * ∑ ω, ‖η z' g ω‖ ^ 2) =
                  (∑ j₁ ∈ Finset.range M_cap, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                    ∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
                      ∑ ω, ‖((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                        regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
                        signedFOut P R des HP.a q rs') *ᵥ η z' g) ω‖ ^ 2) +
                  (4 * a₁ ^ 2 * ∑' j₁ : ℕ, (13 + (j₁ : ℝ)) ^ 2 * Real.exp (-((12 + (j₁ : ℝ)) * n))) *
                    ∑ ω, ‖η z' g ω‖ ^ 2 := by
                have hs1 : Summable fun j₁ : ℕ => (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                    ∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
                      (star (ξ rs') ⬝ᵥ ((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                        regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2) *ᵥ ξ rs')).re :=
                  summable_of_ne_finset_zero (s := Finset.range M_cap) fun j₁ hj₁ => by
                    have hge : M_cap ≤ j₁ := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hj₁)
                    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w' _ =>
                      Finset.sum_eq_zero fun rs' hrs' => by rw [hbad_empty j₁ hge rs' hrs']; simp)
                have hs2 : Summable fun j₁ : ℕ => (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                    (4 * Real.exp (-((12 + (j₁ : ℝ)) * n)) * ∑ ω, ‖η z' g ω‖ ^ 2) := by
                  have hsg := summable_geometric_of_lt_one (Real.exp_pos (-(1 / 2 : ℝ))).le
                    (Real.exp_lt_one_iff.2 (by norm_num))
                  have hs_b : Summable fun j₁ : ℕ => (13 + (j₁ : ℝ)) ^ 2 * Real.exp (-((12 + (j₁ : ℝ)) * n)) :=
                    (hsg.mul_left (169 * Real.exp (-12))).of_nonneg_of_le (fun _ => by positivity) fun j₁ => by
                      have h1 := Real.add_one_le_exp ((j₁ : ℝ) / 4)
                      have hsq : (13 + (j₁ : ℝ)) ^ 2 ≤ 169 * Real.exp ((j₁ : ℝ) / 2) := by
                        calc (13 + (j₁ : ℝ)) ^ 2 ≤ (13 * Real.exp ((j₁ : ℝ) / 4)) ^ 2 :=
                              pow_le_pow_left₀ (by positivity) (by linarith) 2
                          _ = 169 * (Real.exp ((j₁ : ℝ) / 4) * Real.exp ((j₁ : ℝ) / 4)) := by ring
                          _ = 169 * Real.exp ((j₁ : ℝ) / 2) := by rw [← Real.exp_add]; ring_nf
                      have hexp : Real.exp (-((12 + (j₁ : ℝ)) * n)) ≤ Real.exp (-12) * Real.exp (-(j₁ : ℝ)) := by
                        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
                      calc (13 + (j₁ : ℝ)) ^ 2 * Real.exp (-((12 + (j₁ : ℝ)) * n))
                          ≤ (169 * Real.exp ((j₁ : ℝ) / 2)) * (Real.exp (-12) * Real.exp (-(j₁ : ℝ))) :=
                            mul_le_mul hsq hexp (by positivity) (by positivity)
                        _ = 169 * Real.exp (-12) * Real.exp (-(j₁ : ℝ) / 2) := by
                            rw [show 169 * Real.exp ((j₁ : ℝ) / 2) * (Real.exp (-12) * Real.exp (-(j₁ : ℝ))) =
                              169 * Real.exp (-12) * (Real.exp ((j₁ : ℝ) / 2) * Real.exp (-(j₁ : ℝ))) by ring,
                              ← Real.exp_add]; ring_nf
                        _ = 169 * Real.exp (-12) * (Real.exp (-(1 / 2 : ℝ))) ^ j₁ := by
                            rw [← Real.exp_nat_mul]; congr 2; ring
                  refine (hs_b.mul_left (4 * a₁ ^ 2 * ∑ ω, ‖η z' g ω‖ ^ 2)).congr fun j₁ => by ring
                rw [show (fun j₁ : ℕ => (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                      ((∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
                          (star (ξ rs') ⬝ᵥ ((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                            regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2) *ᵥ ξ rs')).re) +
                        4 * Real.exp (-((12 + (j₁ : ℝ)) * n)) * ∑ ω, ‖η z' g ω‖ ^ 2)) =
                    fun j₁ : ℕ =>
                      ((a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                        ∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
                          (star (ξ rs') ⬝ᵥ ((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                            regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2) *ᵥ ξ rs')).re) +
                      ((a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                        (4 * Real.exp (-((12 + (j₁ : ℝ)) * n)) * ∑ ω, ‖η z' g ω‖ ^ 2)) from
                  funext fun _ => mul_add _ _ _]
                rw [hs1.tsum_add hs2, tsum_eq_sum (s := Finset.range M_cap) fun j₁ hj₁ => by
                  have hge : M_cap ≤ j₁ := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hj₁)
                  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w' _ =>
                    Finset.sum_eq_zero fun rs' hrs' => by rw [hbad_empty j₁ hge rs' hrs']; simp)]
                congr 1
                · refine Finset.sum_congr rfl fun j₁ _ => ?_
                  congr 1; refine Finset.sum_congr rfl fun w' hw' =>
                    Finset.sum_congr rfl fun rs' _ => Finset.sum_congr rfl fun p _ =>
                      hquad_eq rs' w' hw' p
                · rw [show (fun j₁ : ℕ => (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                      (4 * Real.exp (-((12 + (j₁ : ℝ)) * n)) * ∑ ω, ‖η z' g ω‖ ^ 2)) =
                    fun j₁ : ℕ => (4 * a₁ ^ 2 * ∑ ω, ‖η z' g ω‖ ^ 2) *
                      ((13 + (j₁ : ℝ)) ^ 2 * Real.exp (-((12 + (j₁ : ℝ)) * n))) from by
                        funext j₁; ring, tsum_mul_left]; ring
              refine hT1.trans ?_
              rw [hξ_sum]
              change _ ≤ _
              rw [show (∑' j : ℕ, (a₁ * (12 + (j : ℝ) + 1)) ^ 2 *
                    ((∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j rs',
                        (star (ξ rs') ⬝ᵥ ((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                          regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2) *ᵥ ξ rs')).re) +
                      4 * Real.exp (-((12 + (j : ℝ)) * n)) * ∑ ω, ‖η z' g ω‖ ^ 2)) = _ from htsum_split]
              have hg := geom_tail_13_le n hn1
              have hnn_η : 0 ≤ ∑ ω, ‖η z' g ω‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
              have hmul : 4 * a₁ ^ 2 * ∑' j₁ : ℕ, (13 + (j₁ : ℝ)) ^ 2 * Real.exp (-((12 + (j₁ : ℝ)) * n)) ≤
                  4 * a₁ ^ 2 * 1 := mul_le_mul_of_nonneg_left hg (by positivity)
              have hmul2 := mul_le_mul_of_nonneg_right hmul hnn_η
              linarith
            -- Bound `T₂` via `discrete_layer_cake_sq`.
            have hT2 : ∑ rs' ∈ F_rs_F r,
                  ((((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)) /
                    n ^ 2) ^ 2 * ∑ ω, ‖ξ rs' ω‖ ^ 2 ≤
                (144 * HP.b / n) * ∑ ω, ‖η z' g ω‖ ^ 2 +
                ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                  ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂), ∑ ω, ‖ξ rs' ω‖ ^ 2 := by
              have hpt2 : ∀ rs' ∈ F_rs_F r,
                  ((((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)) / n ^ 2) ^ 2 ≤
                  (144 * HP.b / n) + ∑ j₂ ∈ Finset.range M_cap,
                    (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                      (if bad2Cond j₂ rs' then (1 : ℝ) else 0) := fun rs' _ => by
                set x : ℝ := |((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)|
                have hxM : x ≤ δ₀ * (1 + (M_cap : ℝ)) := by
                  have h1 : ((signedFPosSlots rs').card : ℝ) ≤ (2 * HP.m : ℝ) := by
                    exact_mod_cast ((Finset.card_filter_le _ _).trans (by simpa using hL))
                  have h2 : ((signedFNegSlots rs').card : ℝ) ≤ (2 * HP.m : ℝ) := by
                    exact_mod_cast ((Finset.card_filter_le _ _).trans (by simpa using hL))
                  have hx_le : x ≤ (2 * HP.m : ℝ) := abs_le.2 ⟨by linarith [Nat.cast_nonneg (α := ℝ) (signedFPosSlots rs').card],
                    by linarith [Nat.cast_nonneg (α := ℝ) (signedFNegSlots rs').card]⟩
                  have hδ1 : 1 ≤ δ₀ := by
                    dsimp [δ₀]; have : 1 ≤ Real.sqrt ((HP.m : ℝ) * n) := by
                      rw [Real.le_sqrt (by norm_num) (by positivity)]
                      rw [hm_eq]
                      nlinarith [show (1 : ℝ) ≤ n from one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2),
                        le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) HP.n_le_b]
                    linarith
                  have hM : (2 * HP.m : ℝ) ≤ 1 + (M_cap : ℝ) := by dsimp [M_cap]; push_cast; linarith
                  nlinarith
                have hlc := discrete_layer_cake_sq M_cap hδ₀_pos (abs_nonneg _) hxM
                rw [show ((((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)) / n ^ 2) ^ 2 =
                    x ^ 2 / (n ^ 2) ^ 2 by rw [div_pow, sq_abs]]
                calc x ^ 2 / (n ^ 2) ^ 2
                    ≤ (δ₀ ^ 2 + ∑ j₂ ∈ Finset.range M_cap,
                        (δ₀ * (1 + (j₂ : ℝ) + 1)) ^ 2 * (if bad2Cond j₂ rs' then (1 : ℝ) else 0)) / (n ^ 2) ^ 2 :=
                      div_le_div_of_nonneg_right hlc (by positivity)
                  _ = (δ₀ / n ^ 2) ^ 2 + ∑ j₂ ∈ Finset.range M_cap,
                        (δ₀ / n ^ 2) ^ 2 * (1 + (j₂ : ℝ) + 1) ^ 2 * (if bad2Cond j₂ rs' then (1 : ℝ) else 0) := by
                      rw [add_div, div_pow, Finset.sum_div]; congr 1
                      refine Finset.sum_congr rfl fun j₂ _ => by rw [mul_pow]; ring
                  _ = _ := by rw [hδ₀_div]
              calc ∑ rs' ∈ F_rs_F r,
                      ((((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)) / n ^ 2) ^ 2 *
                        ∑ ω, ‖ξ rs' ω‖ ^ 2
                  ≤ ∑ rs' ∈ F_rs_F r,
                      ((144 * HP.b / n) + ∑ j₂ ∈ Finset.range M_cap,
                        (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                          (if bad2Cond j₂ rs' then (1 : ℝ) else 0)) * ∑ ω, ‖ξ rs' ω‖ ^ 2 :=
                    Finset.sum_le_sum fun rs' hrs' =>
                      mul_le_mul_of_nonneg_right (hpt2 rs' hrs') (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                _ = (144 * HP.b / n) * ∑ rs' ∈ F_rs_F r, ∑ ω, ‖ξ rs' ω‖ ^ 2 +
                      ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                        ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂), ∑ ω, ‖ξ rs' ω‖ ^ 2 := by
                    have hsplit : ∑ rs' ∈ F_rs_F r,
                        ((144 * HP.b / n) + ∑ j₂ ∈ Finset.range M_cap,
                          (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                            (if bad2Cond j₂ rs' then (1 : ℝ) else 0)) * ∑ ω, ‖ξ rs' ω‖ ^ 2 =
                        (144 * HP.b / n) * ∑ rs' ∈ F_rs_F r, ∑ ω, ‖ξ rs' ω‖ ^ 2 +
                        ∑ rs' ∈ F_rs_F r, ∑ j₂ ∈ Finset.range M_cap,
                          (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                            (if bad2Cond j₂ rs' then (1 : ℝ) else 0) * ∑ ω, ‖ξ rs' ω‖ ^ 2 := by
                      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun rs' _ => ?_
                      rw [add_mul, Finset.sum_mul]
                    rw [hsplit]; congr 1
                    conv_lhs => rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun j₂ _ => ?_
                    conv_rhs => rw [Finset.sum_filter, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun rs' _ => ?_
                    by_cases h : bad2Cond j₂ rs'
                    · rw [if_pos h, if_pos h, mul_one, mul_assoc]
                    · rw [if_neg h, if_neg h, mul_zero, zero_mul]
                _ = _ := by rw [hξ_sum]
            refine (mul_le_mul_of_nonneg_left hcs_K (by norm_num)).trans ?_
            have hsum_12 := add_le_add (mul_le_mul_of_nonneg_left hT1' (by norm_num : (0 : ℝ) ≤ 2))
              (mul_le_mul_of_nonneg_left hT2 (by norm_num : (0 : ℝ) ≤ 2))
            refine (mul_le_mul_of_nonneg_left hsum_12 (by norm_num : (0 : ℝ) ≤ (150 : ℝ) ^ 2)).trans_eq ?_
            simp_rw [mul_pow]; ring
          calc 4 * ∑ α : Fin 4, _
              ≤ 4 * ∑ α : Fin 4, _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => hper_α α) (by norm_num)
            _ = _ := by
                simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
        calc n⁻¹ ^ 2 * ∑ j : TC.Dat k, _
            ≤ n⁻¹ ^ 2 * ∑ j : TC.Dat k, _ :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hper_j j) (by positivity)
          _ ≤ _ := by
              have hcard_d : (Fintype.card (TC.Dat k) : ℝ) = n := by dsimp [n]; simp [TC.Dat]
              rw [show ∀ (A B : TC.Dat k → ℝ),
                  ∑ j : TC.Dat k, (4 * (150 : ℝ) ^ 2 * 2 * (A j + B j)) =
                    4 * (150 : ℝ) ^ 2 * 2 * (∑ j : TC.Dat k, A j + ∑ j : TC.Dat k, B j) from
                fun A B => by rw [← Finset.mul_sum, Finset.sum_add_distrib]]
              simp only [Finset.sum_const, Finset.card_univ, hcard_d, nsmul_eq_mul]
              have hle_sum : ∀ j : TC.Dat k,
                  ∑ α : Fin 4,
                    (∑ j₁ ∈ Finset.range M_cap, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                      ∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
                        ∑ ω, ‖((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                          regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
                          signedFOut P R des HP.a (qP j ⟨z, hz⟩ α) rs') *ᵥ η z' g) ω‖ ^ 2 +
                     ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                      ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂),
                        ∑ ω, ‖(signedFOut P R des HP.a (qP j ⟨z, hz⟩ α) rs' *ᵥ η z' g) ω‖ ^ 2) ≤
                  ∑ z₀ ∈ (Finset.univ : Finset {z // z ∈ 𝒩}), ∑ α : Fin 4,
                    (∑ j₁ ∈ Finset.range M_cap, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                      ∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
                        ∑ ω, ‖((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                          regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
                          signedFOut P R des HP.a (qP j z₀ α) rs') *ᵥ η z' g) ω‖ ^ 2 +
                     ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                      ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂),
                        ∑ ω, ‖(signedFOut P R des HP.a (qP j z₀ α) rs' *ᵥ η z' g) ω‖ ^ 2) := fun j => by
                let F (z₀ : {z // z ∈ 𝒩}) : ℝ := ∑ α : Fin 4,
                  (∑ j₁ ∈ Finset.range M_cap, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                    ∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
                      ∑ ω, ‖((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                        regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
                        signedFOut P R des HP.a (qP j z₀ α) rs') *ᵥ η z' g) ω‖ ^ 2 +
                   ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                    ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂),
                      ∑ ω, ‖(signedFOut P R des HP.a (qP j z₀ α) rs' *ᵥ η z' g) ω‖ ^ 2)
                change F ⟨z, hz⟩ ≤ ∑ z₀ ∈ (Finset.univ : Finset {z // z ∈ 𝒩}), F z₀
                exact Finset.single_le_sum (f := F) (fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg
                  (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _)
                    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
                  (Finset.sum_nonneg fun _ _ =>
                    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) HP.b_pos.le) hn_pos.le) (sq_nonneg _))
                      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)))
                  (Finset.mem_univ (⟨z, hz⟩ : {z // z ∈ 𝒩}))
              have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun j _ => hle_sum j
              have hcoeff_nn : 0 ≤ n⁻¹ ^ 2 * 4 * (150 : ℝ) ^ 2 * 2 := by positivity
              nlinarith
      -- Integrate `hpt_bound` over `g` and sum over `z'`, using `hQA_rs`.
      have hcomm_out : ∀ (q : TC.Dat k → ℂ) (rs' : Fin P.L → SignedFRec des)
          (addr : TC.Addr P.L), addr ∈ S_rs → ∀ M : CMatrix (TC.Dat k),
          Commute (signedFOut P R des HP.a q rs') (ℛ.op1 addr M) := fun q rs' addr haddr M => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 haddr
        have hpat : P.pattern t = true := (Finset.mem_filter.1 ht).2.1
        have hlo : ℛ.op1 (.slotOut t) M =
            envRegOp t (Matrix.of fun c' c =>
              ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.link c' c).elim 0
                fun p => M p.1 p.2) := by
          let fOut := (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option
          ext ⟨a', b', d'⟩ ⟨a, b, d⟩; rw [TC.Regs.op1_apply, envRegOp_apply]
          have hlk : (ℛ.lens (.slotOut t)).link (a', b', d') (a, b, d) =
              if a' = a ∧ b' = b ∧ Function.update d' t none = Function.update d t none then
                fOut.link (d' t) (d t) else none := by
            change (TC.Lens.pi t fOut).snd.snd.link (a', b', d') (a, b, d) = _
            simp only [TC.Lens.link, TC.Lens.snd, TC.Lens.pi]
            cases h1' : fOut.get (d' t) <;> cases h2' : fOut.get (d t) <;>
              simp only [Option.bind_none, Option.bind_some, reduceCtorEq, ite_self, ite_false]
            rename_i v₁ v₂
            have heq : (Function.update d' t (fOut.set (d' t) v₂) = d) ↔
                (Function.update d' t none = Function.update d t none ∧ fOut.set (d' t) v₂ = d t) := by
              constructor
              · intro h; refine ⟨?_, by have := congrFun h t; simpa using this⟩
                funext j; by_cases hj : j = t
                · subst hj; simp
                · have := congrFun h j; simpa [Function.update_of_ne hj] using this
              · rintro ⟨h1'', h2''⟩; funext j; by_cases hj : j = t
                · subst hj; simp [h2'']
                · have := congrFun h1'' j; simpa [Function.update_of_ne hj] using this
            simp only [Prod.mk.injEq, heq]
            by_cases hx : a' = a <;> by_cases hr : b' = b <;>
              by_cases hu' : Function.update d' t none = Function.update d t none <;>
              by_cases hss : fOut.set (d' t) v₂ = d t <;> simp [hx, hr, hu', hss, h1', h2']
          rw [hlk]; by_cases h : a' = a ∧ b' = b ∧ Function.update d' t none = Function.update d t none <;> simp [h, fOut]
        rw [listAddr, hlo]
        exact commute_signedFOut_envRegOp_B P R des HP.a q rs' hpat _
      have hcomm_P : ∀ (rs' : Fin P.L → SignedFRec des) (w' : TC.Dat k → ℂ) (K1 K2 : ℕ)
          (addr : TC.Addr P.L), addr ∈ S_rs → ∀ M : CMatrix (TC.Dat k),
          Commute (regCountProj ℛ (signedFPosAddrs rs') w' K1 *
            regCountProj ℛ (signedFNegAddrs rs') w' K2) (ℛ.op1 addr M) :=
        fun rs' w' K1 K2 addr haddr M => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 haddr
        have hn1 : listAddr .v t ∉ signedFPosAddrs rs' := by
          simp [listAddr, signedFPosAddrs]
        have hn2 : listAddr .v t ∉ signedFNegAddrs rs' := by
          simp [listAddr, signedFNegAddrs]
        exact (regCountProj_commute_op1 ℛ _ hn1 _ _ M).mul_left
          (regCountProj_commute_op1 ℛ _ hn2 _ _ M)
      have hcont_sup : ∀ z' : Ω, Continuous fun g =>
          𝒩.sup' h𝒩_ne (fun z => ∑ p : TC.Dat k × Ω,
            ‖(FYExt P R oL rL hoL hrL des HP.a r *ᵥ
              (fun q => WithLp.ofLp z q.1 * η z' g q.2)) p‖ ^ 2) := fun z' => by
        have hterm : ∀ z : EuclideanSpace ℂ (TC.Dat k), Continuous fun g =>
            ∑ p : TC.Dat k × Ω, ‖(FYExt P R oL rL hoL hrL des HP.a r *ᵥ
              (fun q => WithLp.ofLp z q.1 * η z' g q.2)) p‖ ^ 2 := fun z =>
          continuous_finset_sum _ fun p _ =>
            (continuous_finset_sum _ fun q _ => continuous_const.mul (continuous_const.mul
              (by simp_rw [η, gaussBra_mulVec_apply]
                  exact continuous_finset_sum _ fun r' _ =>
                    (Complex.continuous_conj.comp (continuous_gaussQ S_rs.card r')).mul continuous_const))).norm.pow 2
        have hcont_s : ∀ s : Finset (EuclideanSpace ℂ (TC.Dat k)), ∀ hs : s.Nonempty,
            Continuous fun g => s.sup' hs (fun z => ∑ p : TC.Dat k × Ω,
              ‖(FYExt P R oL rL hoL hrL des HP.a r *ᵥ
                (fun q => WithLp.ofLp z q.1 * η z' g q.2)) p‖ ^ 2) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
          | @insert a s _ ih =>
            intro _
            rcases Finset.eq_empty_or_nonempty s with rfl | hs
            · simpa using hterm a
            · have h := (hterm a).max (ih hs)
              simpa only [Finset.sup'_insert hs] using h
        exact hcont_s 𝒩 h𝒩_ne
      have hint_rhs_z : ∀ z' : Ω, Integrable (fun g =>
          n⁻¹ ^ 2 * 4 * (150 : ℝ) ^ 2 * 2 *
            (n * 4 * ((a₁ * 12) ^ 2 + 4 * a₁ ^ 2 + 144 * HP.b / n) * ∑ ω, ‖η z' g ω‖ ^ 2 +
             ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4,
               (∑ j₁ ∈ Finset.range M_cap, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                 ∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
                   ∑ ω, ‖((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                     regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
                     signedFOut P R des HP.a (qP j z α) rs') *ᵥ η z' g) ω‖ ^ 2 +
                ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                 ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂),
                   ∑ ω, ‖(signedFOut P R des HP.a (qP j z α) rs' *ᵥ η z' g) ω‖ ^ 2))) μ := fun z' => by
        refine (Integrable.add ?_ ?_).const_mul _
        · simpa only [Matrix.one_mulVec] using
            (integrable_normSq_mulVec_gaussBra S_rs.card (1 : CMatrix Ω) (ψ_rs z')).const_mul _
        · refine integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun z _ =>
            integrable_finset_sum _ fun α _ => Integrable.add ?_ ?_
          · exact integrable_finset_sum _ fun j₁ _ => (integrable_finset_sum _ fun w' _ =>
              integrable_finset_sum _ fun rs' _ => integrable_finset_sum _ fun p _ =>
                integrable_normSq_mulVec_gaussBra S_rs.card _ (ψ_rs z')).const_mul _
          · exact integrable_finset_sum _ fun j₂ _ => (integrable_finset_sum _ fun rs' _ =>
              integrable_normSq_mulVec_gaussBra S_rs.card _ (ψ_rs z')).const_mul _
      have hint_z : ∀ z' : Ω,
          ∫ g, 𝒩.sup' h𝒩_ne (fun z => ∑ p : TC.Dat k × Ω,
            ‖(FYExt P R oL rL hoL hrL des HP.a r *ᵥ
              (fun q => WithLp.ofLp z q.1 * η z' g q.2)) p‖ ^ 2) ∂μ ≤
          ∫ g, n⁻¹ ^ 2 * 4 * (150 : ℝ) ^ 2 * 2 *
            (n * 4 * ((a₁ * 12) ^ 2 + 4 * a₁ ^ 2 + 144 * HP.b / n) * ∑ ω, ‖η z' g ω‖ ^ 2 +
             ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4,
               (∑ j₁ ∈ Finset.range M_cap, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                 ∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
                   ∑ ω, ‖((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                     regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
                     signedFOut P R des HP.a (qP j z α) rs') *ᵥ η z' g) ω‖ ^ 2 +
                ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                 ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂),
                   ∑ ω, ‖(signedFOut P R des HP.a (qP j z α) rs' *ᵥ η z' g) ω‖ ^ 2)) ∂μ := fun z' =>
        integral_mono_of_nonneg (ae_of_all _ fun g => by
          obtain ⟨z₀, hz₀⟩ := h𝒩_ne
          exact (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans
            (Finset.le_sup' (f := fun z : EuclideanSpace ℂ (TC.Dat k) => ∑ p : TC.Dat k × Ω,
              ‖(FYExt P R oL rL hoL hrL des HP.a r *ᵥ
                (fun q => WithLp.ofLp z q.1 * η z' g q.2)) p‖ ^ 2) hz₀))
          (hint_rhs_z z') (ae_of_all _ (hpt_bound z'))
      have hsum_int : ∑ z' : Ω, ∫ g, 𝒩.sup' h𝒩_ne (fun z => ∑ p : TC.Dat k × Ω,
            ‖(FYExt P R oL rL hoL hrL des HP.a r *ᵥ
              (fun q => WithLp.ofLp z q.1 * η z' g q.2)) p‖ ^ 2) ∂μ ≤
          n⁻¹ ^ 2 * 4 * (150 : ℝ) ^ 2 * 2 *
            (n * 4 * ((a₁ * 12) ^ 2 + 4 * a₁ ^ 2 + 144 * HP.b / n) * ∑ ω, ‖w_rs ω‖ ^ 2 +
             ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4,
               (∑ j₁ ∈ Finset.range M_cap, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                 ∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
                   ∑ ω, ‖((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                     regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
                     signedFOut P R des HP.a (qP j z α) rs') *ᵥ w_rs) ω‖ ^ 2 +
                ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                 ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂),
                   ∑ ω, ‖(signedFOut P R des HP.a (qP j z α) rs' *ᵥ w_rs) ω‖ ^ 2)) := by
        refine (Finset.sum_le_sum fun z' _ => hint_z z').trans_eq ?_
        have hpull : ∀ z' : Ω,
            ∫ g, n⁻¹ ^ 2 * 4 * (150 : ℝ) ^ 2 * 2 *
              (n * 4 * ((a₁ * 12) ^ 2 + 4 * a₁ ^ 2 + 144 * HP.b / n) * ∑ ω, ‖η z' g ω‖ ^ 2 +
               ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4,
                 (∑ j₁ ∈ Finset.range M_cap, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                   ∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
                     ∑ ω, ‖((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                       regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
                       signedFOut P R des HP.a (qP j z α) rs') *ᵥ η z' g) ω‖ ^ 2 +
                  ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                   ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂),
                     ∑ ω, ‖(signedFOut P R des HP.a (qP j z α) rs' *ᵥ η z' g) ω‖ ^ 2)) ∂μ =
            n⁻¹ ^ 2 * 4 * (150 : ℝ) ^ 2 * 2 *
              (n * 4 * ((a₁ * 12) ^ 2 + 4 * a₁ ^ 2 + 144 * HP.b / n) *
                  (∫ g, ∑ ω, ‖((1 : CMatrix Ω) *ᵥ η z' g) ω‖ ^ 2 ∂μ) +
               ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4,
                 (∑ j₁ ∈ Finset.range M_cap, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                   ∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
                     (∫ g, ∑ ω, ‖((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                       regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
                       signedFOut P R des HP.a (qP j z α) rs') *ᵥ η z' g) ω‖ ^ 2 ∂μ) +
                  ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                   ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂),
                     (∫ g, ∑ ω, ‖(signedFOut P R des HP.a (qP j z α) rs' *ᵥ η z' g) ω‖ ^ 2 ∂μ))) := by
          intro z'
          rw [integral_const_mul]; congr 1
          have hi1 : Integrable (fun g => n * 4 * ((a₁ * 12) ^ 2 + 4 * a₁ ^ 2 + 144 * HP.b / n) *
              ∑ ω, ‖η z' g ω‖ ^ 2) μ := by
            simpa only [Matrix.one_mulVec] using
              (integrable_normSq_mulVec_gaussBra S_rs.card (1 : CMatrix Ω) (ψ_rs z')).const_mul _
          have hi2 : Integrable (fun g => ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4,
              (∑ j₁ ∈ Finset.range M_cap, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                ∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
                  ∑ ω, ‖((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                    regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
                    signedFOut P R des HP.a (qP j z α) rs') *ᵥ η z' g) ω‖ ^ 2 +
               ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂),
                  ∑ ω, ‖(signedFOut P R des HP.a (qP j z α) rs' *ᵥ η z' g) ω‖ ^ 2)) μ :=
            integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun z _ =>
              integrable_finsetSum _ fun α _ => Integrable.add
                (integrable_finsetSum _ fun j₁ _ => (integrable_finsetSum _ fun w' _ =>
                  integrable_finsetSum _ fun rs' _ => integrable_finsetSum _ fun p _ =>
                    integrable_normSq_mulVec_gaussBra S_rs.card _ (ψ_rs z')).const_mul _)
                (integrable_finsetSum _ fun j₂ _ => (integrable_finsetSum _ fun rs' _ =>
                  integrable_normSq_mulVec_gaussBra S_rs.card _ (ψ_rs z')).const_mul _)
          rw [integral_add hi1 hi2]
          congr 1
          · simp only [Matrix.one_mulVec, integral_const_mul]
          · have hi_a : ∀ j z α, Integrable (fun g =>
                ∑ j₁ ∈ Finset.range M_cap, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                  ∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
                    ∑ ω, ‖((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                      regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
                      signedFOut P R des HP.a (qP j z α) rs') *ᵥ η z' g) ω‖ ^ 2) μ := fun j z α =>
              integrable_finsetSum _ fun j₁ _ => (integrable_finsetSum _ fun w' _ =>
                integrable_finsetSum _ fun rs' _ => integrable_finsetSum _ fun p _ =>
                  integrable_normSq_mulVec_gaussBra S_rs.card _ (ψ_rs z')).const_mul _
            have hi_b : ∀ j z α, Integrable (fun g =>
                ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                  ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂),
                    ∑ ω, ‖(signedFOut P R des HP.a (qP j z α) rs' *ᵥ η z' g) ω‖ ^ 2) μ := fun j z α =>
              integrable_finsetSum _ fun j₂ _ => (integrable_finsetSum _ fun rs' _ =>
                integrable_normSq_mulVec_gaussBra S_rs.card _ (ψ_rs z')).const_mul _
            refine (integral_finsetSum _ fun j _ => integrable_finsetSum _ fun z _ =>
              integrable_finsetSum _ fun α _ => (hi_a j z α).add (hi_b j z α)).trans ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            refine (integral_finsetSum _ fun z _ => integrable_finsetSum _ fun α _ =>
              (hi_a j z α).add (hi_b j z α)).trans ?_
            refine Finset.sum_congr rfl fun z _ => ?_
            refine (integral_finsetSum _ fun α _ => (hi_a j z α).add (hi_b j z α)).trans ?_
            refine Finset.sum_congr rfl fun α _ => ?_
            refine (integral_add (hi_a j z α) (hi_b j z α)).trans ?_
            congr 1
            · refine (integral_finsetSum _ fun j₁ _ => (integrable_finsetSum _ fun w' _ =>
                integrable_finsetSum _ fun rs' _ => integrable_finsetSum _ fun p _ =>
                  integrable_normSq_mulVec_gaussBra S_rs.card _ (ψ_rs z')).const_mul _).trans ?_
              refine Finset.sum_congr rfl fun j₁ _ => ?_
              rw [integral_const_mul]; congr 1
              refine (integral_finsetSum _ fun w' _ => integrable_finsetSum _ fun rs' _ =>
                integrable_finsetSum _ fun p _ => integrable_normSq_mulVec_gaussBra S_rs.card _ (ψ_rs z')).trans ?_
              refine Finset.sum_congr rfl fun w' _ => ?_
              refine (integral_finsetSum _ fun rs' _ => integrable_finsetSum _ fun p _ =>
                integrable_normSq_mulVec_gaussBra S_rs.card _ (ψ_rs z')).trans ?_
              refine Finset.sum_congr rfl fun rs' _ =>
                integral_finsetSum _ fun p _ => integrable_normSq_mulVec_gaussBra S_rs.card _ (ψ_rs z')
            · refine (integral_finsetSum _ fun j₂ _ => (integrable_finsetSum _ fun rs' _ =>
                integrable_normSq_mulVec_gaussBra S_rs.card _ (ψ_rs z')).const_mul _).trans ?_
              refine Finset.sum_congr rfl fun j₂ _ => ?_
              rw [integral_const_mul]; congr 1
              exact integral_finsetSum _ fun rs' _ => integrable_normSq_mulVec_gaussBra S_rs.card _ (ψ_rs z')
        simp_rw [hpull, ← Finset.mul_sum, Finset.sum_add_distrib]
        congr 1; congr 1
        · rw [← Finset.mul_sum]; congr 1
          simpa only [Matrix.one_mulVec] using hQA_rs 1 fun _ _ _ => Commute.one_left _
        · congr 1
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [← Finset.mul_sum]; congr 1
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w' _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun rs' _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
            exact hQA_rs _ fun addr haddr M =>
              (hcomm_P rs' (star (WithLp.ofLp w')) p.1 p.2 addr haddr M).mul_left
                (hcomm_out (qP j z α) rs' addr haddr M)
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₂ _ => ?_
            rw [← Finset.mul_sum]; congr 1
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun rs' _ => ?_
            exact hQA_rs _ fun addr haddr M => hcomm_out (qP j z α) rs' addr haddr M
      calc 26 * (HP.m : ℝ) * ∑ z' : Ω, _
          ≤ 26 * (HP.m : ℝ) * _ := mul_le_mul_of_nonneg_left hsum_int (by positivity)
        _ = _ := by ring
    -- Sum `hper_rs` over `rs ∈ F_rs r` and collapse `unsampOut rs`.
    have hcomm_unsamp_out : ∀ (q : TC.Dat k → ℂ) (rs' : Fin P.L → SignedFRec des)
        (rs : Fin P.L → SurvRec des),
        Commute (signedFOut P R des HP.a q rs') (unsampOut P R des P.pattern rs) :=
      fun q rs' rs => commute_unsampOut_of_envRegOp P R des P.pattern rs fun j hpat M =>
        commute_signedFOut_envRegOp_B P R des HP.a q rs' hpat M
    have hcomm_unsamp_P : ∀ (rs' : Fin P.L → SignedFRec des) (w' : TC.Dat k → ℂ)
        (K1 K2 : ℕ) (rs : Fin P.L → SurvRec des)
        (hA_all : ∀ s : Fin P.L, (∃ f : Fin 2, rs' s = .survive f) → P.pattern s = false),
        Commute (regCountProj ℛ (signedFPosAddrs rs') w' K1 *
          regCountProj ℛ (signedFNegAddrs rs') w' K2) (unsampOut P R des P.pattern rs) :=
      fun rs' w' K1 K2 rs hA_all => commute_unsampOut_of_envRegOp P R des P.pattern rs fun j hpat M => by
        refine Commute.mul_left ?_ ?_
        · refine Commute.sum_left _ _ _ fun A _ => (Finset.noncommProd_commute _ _ _ _ fun a ha => ?_).symm
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha
          have hsA : P.pattern s = false := hA_all s ⟨0, (Finset.mem_filter.1 hs).2⟩
          have hsj : s ≠ j := fun h => by subst h; rw [hsA] at hpat; cases hpat
          exact (commute_op1_envRegOp_of_ne P oL rL hoL hrL ⟨by simp [hsj], by simp⟩ _ _).symm
        · refine Commute.sum_left _ _ _ fun A _ => (Finset.noncommProd_commute _ _ _ _ fun a ha => ?_).symm
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha
          have hsA : P.pattern s = false := hA_all s ⟨1, (Finset.mem_filter.1 hs).2⟩
          have hsj : s ≠ j := fun h => by subst h; rw [hsA] at hpat; cases hpat
          exact (commute_op1_envRegOp_of_ne P oL rL hoL hrL ⟨by simp [hsj], by simp⟩ _ _).symm
    have hsum_rs := Finset.sum_le_sum hper_rs
    refine hsum_rs.trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show ∑ i ∈ F_rs r, ∑ ω, ‖(unsampOut P R des P.pattern i *ᵥ rf r) ω‖ ^ 2 =
        ∑ ω, ‖rf r ω‖ ^ 2 from sum_normSq_unsampOut_fiber P R des P.pattern r (rf r)]
    congr 1; congr 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      show ∑ i ∈ F_rs r, ∑ ω, ‖(unsampOut P R des P.pattern i *ᵥ rf r) ω‖ ^ 2 =
        ∑ ω, ‖rf r ω‖ ^ 2 from sum_normSq_unsampOut_fiber P R des P.pattern r (rf r)]
    congr 1
    have hsplit_lhs :
        ∀ (f1 f2 : (Fin P.L → SurvRec des) → TC.Dat k → {z // z ∈ 𝒩} → Fin 4 → ℝ),
          ∑ rs ∈ F_rs r, ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4, (f1 rs j z α + f2 rs j z α) =
          (∑ rs ∈ F_rs r, ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4, f1 rs j z α) +
          (∑ rs ∈ F_rs r, ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4, f2 rs j z α) :=
      fun _ _ => by simp only [Finset.sum_add_distrib]
    have hsplit_rhs :
        ∀ (f1 f2 : TC.Dat k → {z // z ∈ 𝒩} → Fin 4 → ℝ),
          ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4, (f1 j z α + f2 j z α) =
          (∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4, f1 j z α) +
          (∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4, f2 j z α) :=
      fun _ _ => by simp only [Finset.sum_add_distrib]
    rw [hsplit_lhs, hsplit_rhs]
    congr 1
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w' hw' => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun rs' _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      have hcoll : ∑ rs ∈ F_rs r, ∑ ω,
            ‖((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
              regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
              signedFOut P R des HP.a (qP j z α) rs') *ᵥ
              (unsampOut P R des P.pattern rs *ᵥ rf r)) ω‖ ^ 2 =
          ∑ ω, ‖((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
              regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
              signedFOut P R des HP.a (qP j z α) rs') *ᵥ rf r) ω‖ ^ 2 := by
        by_cases hA_all : ∀ s : Fin P.L, (∃ f : Fin 2, rs' s = .survive f) → P.pattern s = false
        · have hrew : ∀ rs ∈ F_rs r,
              (regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
                signedFOut P R des HP.a (qP j z α) rs') *ᵥ (unsampOut P R des P.pattern rs *ᵥ rf r) =
              unsampOut P R des P.pattern rs *ᵥ
                ((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
                  regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
                  signedFOut P R des HP.a (qP j z α) rs') *ᵥ rf r) := fun rs _ => by
            rw [Matrix.mulVec_mulVec, ((hcomm_unsamp_P rs' (star (WithLp.ofLp w')) p.1 p.2 rs hA_all).mul_left
              (hcomm_unsamp_out (qP j z α) rs' rs)).eq, ← Matrix.mulVec_mulVec]
          rw [Finset.sum_congr rfl fun rs hrs => by rw [hrew rs hrs]]
          exact sum_normSq_unsampOut_fiber P R des P.pattern r _
        · push_neg at hA_all
          obtain ⟨s, ⟨f, hsf⟩, hpat⟩ := hA_all
          have hO0 : signedFOut P R des HP.a (qP j z α) rs' = 0 := by
            ext ω' ω; simp only [signedFOut, envTensorOut, Matrix.of_apply, Matrix.zero_apply]
            split_ifs
            · exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hsf, signedFStepKraus, hpat])
            · rfl
          simp [hO0]
      rw [hcoll]
      have hw1 : star (star (WithLp.ofLp w')) ⬝ᵥ star (WithLp.ofLp w') = 1 := by
        rw [star_star, dotProduct_comm]
        have h1 : star (WithLp.ofLp w') ⬝ᵥ WithLp.ofLp w' = ((‖w'‖ ^ 2 : ℝ) : ℂ) := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
        rw [h1, norm_of_mem_sphereNet hw']; simp
      have hdir := regCountProj_signedFOut_eq_sum_signedFDirOut P R oL rL hoL hrL des HP.a (q := qP j z α) hw1 rs' p.1 p.2 (rf r)
      have hproj_eq : ∑ ω, ‖((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
            regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2 *
            signedFOut P R des HP.a (qP j z α) rs') *ᵥ rf r) ω‖ ^ 2 =
          (star (signedFOut P R des HP.a (qP j z α) rs' *ᵥ rf r) ⬝ᵥ
            ((regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1 *
              regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2) *ᵥ
              (signedFOut P R des HP.a (qP j z α) rs' *ᵥ rf r))).re := by
        set P1 := regCountProj ℛ (signedFPosAddrs rs') (star (WithLp.ofLp w')) p.1
        set P2 := regCountProj ℛ (signedFNegAddrs rs') (star (WithLp.ofLp w')) p.2
        have hH1 : P1ᴴ = P1 := (regCountProj_isHermitian ℛ _ _ _).eq
        have hH2 : P2ᴴ = P2 := (regCountProj_isHermitian ℛ _ _ _).eq
        have hP1 : P1 * P1 = P1 := by simpa using regCountProj_mul_regCountProj ℛ _ hw1 p.1 p.1
        have hP2 : P2 * P2 = P2 := by simpa using regCountProj_mul_regCountProj ℛ _ hw1 p.2 p.2
        have hcomm : Commute P1 P2 := Commute.sum_right _ _ _ fun A _ =>
          Finset.noncommProd_commute _ _ _ _ fun b hb =>
            regCountProj_commute_op1 ℛ _ (Finset.disjoint_right.1 (disjoint_signedFAddrs rs') hb) _ _ _
        have hprod : (P1 * P2)ᴴ * (P1 * P2) = P1 * P2 := by
          rw [Matrix.conjTranspose_mul, hH1, hH2, hcomm.symm.eq, Matrix.mul_assoc,
            ← Matrix.mul_assoc P2, hcomm.symm.eq, Matrix.mul_assoc, hP2, ← Matrix.mul_assoc, hP1]
        set u₀ := signedFOut P R des HP.a (qP j z α) rs' *ᵥ rf r
        calc ∑ ω, ‖((P1 * P2 * signedFOut P R des HP.a (qP j z α) rs') *ᵥ rf r) ω‖ ^ 2
            = ∑ ω, ‖((P1 * P2) *ᵥ u₀) ω‖ ^ 2 := by
                congr 1; funext ω; congr 2; dsimp only [u₀]
                exact congrFun (Matrix.mulVec_mulVec (rf r) (P1 * P2) _).symm ω
          _ = (star ((P1 * P2) *ᵥ u₀) ⬝ᵥ ((P1 * P2) *ᵥ u₀)).re :=
                (re_star_dotProduct_eq_sum_norm_sq' _).symm
          _ = (star u₀ ⬝ᵥ (((P1 * P2)ᴴ * (P1 * P2)) *ᵥ u₀)).re := by
                rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          _ = (star u₀ ⬝ᵥ ((P1 * P2) *ᵥ u₀)).re := by rw [hprod]
      rw [hproj_eq, hdir]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun rs' _ => ?_
      have hrew : ∀ rs ∈ F_rs r,
          signedFOut P R des HP.a (qP j z α) rs' *ᵥ (unsampOut P R des P.pattern rs *ᵥ rf r) =
          unsampOut P R des P.pattern rs *ᵥ (signedFOut P R des HP.a (qP j z α) rs' *ᵥ rf r) :=
        fun rs _ => by rw [Matrix.mulVec_mulVec, (hcomm_unsamp_out (qP j z α) rs' rs).eq, ← Matrix.mulVec_mulVec]
      rw [Finset.sum_congr rfl fun rs hrs => by rw [hrew rs hrs]]
      exact sum_normSq_unsampOut_fiber P R des P.pattern r _
  -- Step 5: Sum `hgood_r` over `r ∈ G_r` and apply `signedFDir_count_le`, `signedFDir_diff_le`, `signedF_diff_le`.
  have hdev_dir : ∀ (q w' : TC.Dat k → ℂ) (hq : star q ⬝ᵥ q = 1) (hw' : star w' ⬝ᵥ w' = 1)
      (rd : Fin P.L → SignedFDirRec des),
      let dev := signedFDirDevice des P.pattern HP.a ha hlam0 hlam8 hbd hq hw'
      (genDevLaw P dev bs hp ψ hψ).mass rd =
        ∑ ω, ‖(signedFDirOut P R des w' rd *ᵥ
          (signedFOut P R des HP.a q (fun i => (rd i).toSignedF) *ᵥ rf (fun i => (rd i).sample))) ω‖ ^ 2 := by
    intro q w' hq hw' rd dev
    dsimp only [dev, genDevLaw]; rw [Records.mass_ofMass]
    change ∑ ω, ‖genDevFinal P (signedFDirDevice des P.pattern HP.a ha hlam0 hlam8 hbd hq hw') bs ψ rd ω‖ ^ 2 = _
    congr 1; funext ω; congr 2
    rw [genDevFinal_eq P bs des _ ψ rd, show rf (fun i => (rd i).sample) =
      devOut P R (sampleDevice P.L des) (fun i => (rd i).sample) *ᵥ LC.finalWith P bs.slotOps ψ from
        genDevFinal_eq P bs des (sampleDevice P.L des) ψ _]
    simp only [Matrix.mulVec_mulVec]
    congr 1
    change envTensorOut P R _ = envTensorOut P R _ * (envTensorOut P R _ * envTensorOut P R _)
    rw [← envTensorOut_mul, ← envTensorOut_mul]; rfl
  have hdev_F : ∀ (q : TC.Dat k → ℂ) (hq : star q ⬝ᵥ q = 1) (rs' : Fin P.L → SignedFRec des),
      let dev := signedFDevice des P.pattern HP.a ha hlam0 hlam8 hbd hq
      (genDevLaw P dev bs hp ψ hψ).mass rs' =
        ∑ ω, ‖(signedFOut P R des HP.a q rs' *ᵥ rf (fun i => (rs' i).sample)) ω‖ ^ 2 := by
    intro q hq rs' dev
    dsimp only [dev, genDevLaw]; rw [Records.mass_ofMass]
    change ∑ ω, ‖genDevFinal P (signedFDevice des P.pattern HP.a ha hlam0 hlam8 hbd hq) bs ψ rs' ω‖ ^ 2 = _
    congr 1; funext ω; congr 2
    rw [genDevFinal_eq P bs des _ ψ rs', show rf (fun i => (rs' i).sample) =
      devOut P R (sampleDevice P.L des) (fun i => (rs' i).sample) *ᵥ LC.finalWith P bs.slotOps ψ from
        genDevFinal_eq P bs des (sampleDevice P.L des) ψ _]
    simp only [Matrix.mulVec_mulVec]
    congr 1
    change envTensorOut P R _ = envTensorOut P R _ * envTensorOut P R _
    rw [← envTensorOut_mul]; rfl
  have htail1 : ∀ (j : TC.Dat k) (z : {z // z ∈ 𝒩}) (α : Fin 4) (j₁ : ℕ) (w' : EuclideanSpace ℂ (TC.Dat k)),
      w' ∈ 𝒩 →
      ∑ r ∈ G_r, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
        ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → SignedFDirRec des =>
          (fun i => (rd i).toSignedF) = rs' ∧ signedFHitPos rd = p.1 ∧ signedFHitNeg rd = p.2),
          ∑ ω, ‖(signedFDirOut P R des (star (WithLp.ofLp w')) rd *ᵥ
            (signedFOut P R des HP.a (qP j z α) rs' *ᵥ rf r)) ω‖ ^ 2 ≤
        11 * Real.exp (-(6 * (12 + (j₁ : ℝ)) * n)) := by
    intro j z α j₁ w' hw'
    have hq := hqP j z α
    have hw1 : star (star (WithLp.ofLp w')) ⬝ᵥ star (WithLp.ofLp w') = 1 := by
      rw [star_star, dotProduct_comm]
      have h1 : star (WithLp.ofLp w') ⬝ᵥ WithLp.ofLp w' = ((‖w'‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
      rw [h1, norm_of_mem_sphereNet hw']; simp
    let dev := signedFDirDevice des P.pattern HP.a ha hlam0 hlam8 hbd hq hw1
    let Q := genDevLaw P dev bs hp ψ hψ
    let u : ℝ := 12 + (j₁ : ℝ)
    let E_cnt : Set (Fin P.L → SignedFDirRec des) :=
      {rd | (fun i => (rd i).sample) ∈ Good des P.pattern HP.T₀ 40 ∧
        c₁ * u * HP.b < (signedFHitPos rd + signedFHitNeg rd : ℝ)}
    let E_diff : Set (Fin P.L → SignedFDirRec des) :=
      {rd | (fun i => (rd i).sample) ∈ Good des P.pattern HP.T₀ 40 ∧
        24 * Real.sqrt (1 + c₁) * u * Real.sqrt (n * HP.b) < |(signedFHitPos rd : ℝ) - (signedFHitNeg rd : ℝ)|}
    let F_rd (rs' : Fin P.L → SignedFRec des) (p : ℕ × ℕ) :=
      Finset.univ.filter fun rd : Fin P.L → SignedFDirRec des =>
        (fun i => (rd i).toSignedF) = rs' ∧ signedFHitPos rd = p.1 ∧ signedFHitNeg rd = p.2
    let E_fin := Finset.univ.filter fun rd : Fin P.L → SignedFDirRec des => rd ∈ E_cnt ∪ E_diff
    have hsum_le : ∑ r ∈ G_r, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
          ∑ rd ∈ F_rd rs' p, ∑ ω, ‖(signedFDirOut P R des (star (WithLp.ofLp w')) rd *ᵥ
            (signedFOut P R des HP.a (qP j z α) rs' *ᵥ rf r)) ω‖ ^ 2 ≤
        ∑ rd ∈ E_fin, Q.mass rd := by
      have hrew : ∀ r rs' (hrs' : rs' ∈ F_rs_F r) p rd (hrd : rd ∈ F_rd rs' p),
          ∑ ω, ‖(signedFDirOut P R des (star (WithLp.ofLp w')) rd *ᵥ
            (signedFOut P R des HP.a (qP j z α) rs' *ᵥ rf r)) ω‖ ^ 2 = Q.mass rd := by
        intro r rs' hrs' p rd hrd
        have htos : (fun i => (rd i).toSignedF) = rs' := (Finset.mem_filter.1 hrd).2.1
        have hsr : (fun i => (rs' i).sample) = r := (Finset.mem_filter.1 hrs').2
        have hsamp : (fun i => (rd i).sample) = r := by
          rw [← hsr]; funext i; simp [SignedFDirRec.sample, congrFun htos i]
        rw [hdev_dir (qP j z α) (star (WithLp.ofLp w')) hq hw1 rd, htos, hsamp]
      calc _ = ∑ r ∈ G_r, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs', ∑ rd ∈ F_rd rs' p, Q.mass rd :=
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun rs' hrs' =>
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun rd hrd => hrew r rs' hrs' p rd hrd
        _ = ∑ r ∈ G_r, ∑ rs' ∈ F_rs_F r, ∑ rd ∈ (bad1Set j₁ rs').biUnion (F_rd rs'), Q.mass rd := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun rs' _ => (Finset.sum_biUnion ?_).symm
            intro p1 _ p2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro rd h1 h2
            exact hne (Prod.ext ((Finset.mem_filter.1 h1).2.2.1.symm.trans (Finset.mem_filter.1 h2).2.2.1)
              ((Finset.mem_filter.1 h1).2.2.2.symm.trans (Finset.mem_filter.1 h2).2.2.2))
        _ = ∑ r ∈ G_r, ∑ rd ∈ (F_rs_F r).biUnion (fun rs' => (bad1Set j₁ rs').biUnion (F_rd rs')), Q.mass rd := by
            refine Finset.sum_congr rfl fun r _ => (Finset.sum_biUnion ?_).symm
            intro rs1 _ rs2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro rd h1 h2
            obtain ⟨_, _, h1'⟩ := Finset.mem_biUnion.1 h1
            obtain ⟨_, _, h2'⟩ := Finset.mem_biUnion.1 h2
            exact hne ((Finset.mem_filter.1 h1').2.1.symm.trans (Finset.mem_filter.1 h2').2.1)
        _ = ∑ rd ∈ G_r.biUnion (fun r => (F_rs_F r).biUnion (fun rs' => (bad1Set j₁ rs').biUnion (F_rd rs'))),
              Q.mass rd := by
            refine (Finset.sum_biUnion ?_).symm
            intro r1 _ r2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro rd h1 h2
            obtain ⟨rs1, hrs1, h1'⟩ := Finset.mem_biUnion.1 h1
            obtain ⟨_, _, h1''⟩ := Finset.mem_biUnion.1 h1'
            obtain ⟨rs2, hrs2, h2'⟩ := Finset.mem_biUnion.1 h2
            obtain ⟨_, _, h2''⟩ := Finset.mem_biUnion.1 h2'
            have e1 : (fun i => (rd i).sample) = r1 := by
              rw [← (Finset.mem_filter.1 hrs1).2]; funext i
              simp [SignedFDirRec.sample, congrFun (Finset.mem_filter.1 h1'').2.1 i]
            have e2 : (fun i => (rd i).sample) = r2 := by
              rw [← (Finset.mem_filter.1 hrs2).2]; funext i
              simp [SignedFDirRec.sample, congrFun (Finset.mem_filter.1 h2'').2.1 i]
            exact hne (e1.symm.trans e2)
        _ ≤ ∑ rd ∈ E_fin, Q.mass rd := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun rd hrd => ?_) fun _ _ _ => Q.mass_nonneg _
            obtain ⟨r, hr, h1⟩ := Finset.mem_biUnion.1 hrd
            obtain ⟨rs', hrs', h2⟩ := Finset.mem_biUnion.1 h1
            obtain ⟨p, hp, h3⟩ := Finset.mem_biUnion.1 h2
            obtain ⟨htos, hp1, hp2⟩ := (Finset.mem_filter.1 h3).2
            have hsamp : (fun i => (rd i).sample) = r := by
              rw [← (Finset.mem_filter.1 hrs').2]; funext i; simp [SignedFDirRec.sample, congrFun htos i]
            have hgood : (fun i => (rd i).sample) ∈ Good des P.pattern HP.T₀ 40 :=
              hsamp ▸ (Finset.mem_filter.1 hr).2
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            rcases (Finset.mem_filter.1 hp).2 with hcnt | hdiff
            · left; refine ⟨hgood, ?_⟩
              have hfl : c₁ * u * HP.b < ((p.1 + p.2 : ℕ) : ℝ) :=
                (Nat.floor_lt (mul_nonneg (mul_nonneg hc₁_pos.le (by dsimp [u]; linarith)) HP.b_pos.le)).1 hcnt
              rw [← hp1, ← hp2] at hfl; exact_mod_cast hfl
            · right; refine ⟨hgood, ?_⟩; rwa [hp1, hp2]
    have hcnt_le := signedFDir_count_le P bs des hp ψ hψ HP hL hlam hq hw1 (u := u) (by dsimp [u]; linarith)
    have hdiff_le := signedFDir_diff_le P bs des hp ψ hψ HP hL hlam hq hw1 (u := u) (by dsimp [u]; linarith)
    have hmeas : ENNReal.ofReal (∑ rd ∈ E_fin, Q.mass rd) = Q.law.toOuterMeasure (E_cnt ∪ E_diff) := by
      rw [Q.toOuterMeasure_eq_ofReal_expect, Records.expect]
      congr 1; rw [show E_fin = Finset.univ.filter (fun rd => rd ∈ E_cnt ∪ E_diff) from rfl,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun rd _ => ?_
      by_cases h : rd ∈ E_cnt ∪ E_diff <;> simp [h]
    have hbound : ENNReal.ofReal (∑ rd ∈ E_fin, Q.mass rd) ≤
        ENNReal.ofReal (11 * Real.exp (-(6 * u * n))) := by
      calc ENNReal.ofReal (∑ rd ∈ E_fin, Q.mass rd)
          = Q.law.toOuterMeasure (E_cnt ∪ E_diff) := hmeas
        _ ≤ Q.law.toOuterMeasure E_cnt + Q.law.toOuterMeasure E_diff := MeasureTheory.measure_union_le _ _
        _ ≤ ENNReal.ofReal (5 * Real.exp (-(6 * u * n))) + ENNReal.ofReal (6 * Real.exp (-(6 * u * n))) :=
            add_le_add hcnt_le hdiff_le
        _ = ENNReal.ofReal (11 * Real.exp (-(6 * u * n))) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    exact hsum_le.trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbound)
  have htail2 : ∀ (j : TC.Dat k) (z : {z // z ∈ 𝒩}) (α : Fin 4) (j₂ : ℕ),
      ∑ r ∈ G_r, ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂),
        ∑ ω, ‖(signedFOut P R des HP.a (qP j z α) rs' *ᵥ rf r) ω‖ ^ 2 ≤
        2 * Real.exp (-(12 * (1 + (j₂ : ℝ)) * n)) := by
    intro j z α j₂
    have hq := hqP j z α
    let dev := signedFDevice des P.pattern HP.a ha hlam0 hlam8 hbd hq
    let Q := genDevLaw P dev bs hp ψ hψ
    let u : ℝ := 1 + (j₂ : ℝ)
    let E2 : Set (Fin P.L → SignedFRec des) :=
      {rs' | 12 * u * Real.sqrt ((HP.m : ℝ) * n) <
        |((signedFPosSlots rs').card : ℝ) - ((signedFNegSlots rs').card : ℝ)|}
    let E_fin := Finset.univ.filter fun rs' : Fin P.L → SignedFRec des => rs' ∈ E2
    have hsum_le : ∑ r ∈ G_r, ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂),
          ∑ ω, ‖(signedFOut P R des HP.a (qP j z α) rs' *ᵥ rf r) ω‖ ^ 2 ≤
        ∑ rs' ∈ E_fin, Q.mass rs' := by
      have hrew : ∀ r rs' (hrs' : rs' ∈ (F_rs_F r).filter (bad2Cond j₂)),
          ∑ ω, ‖(signedFOut P R des HP.a (qP j z α) rs' *ᵥ rf r) ω‖ ^ 2 = Q.mass rs' := by
        intro r rs' hrs'
        have hsr : (fun i => (rs' i).sample) = r := (Finset.mem_filter.1 (Finset.mem_filter.1 hrs').1).2
        rw [hdev_F (qP j z α) hq rs', hsr]
      calc _ = ∑ r ∈ G_r, ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂), Q.mass rs' :=
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun rs' hrs' => hrew r rs' hrs'
        _ = ∑ rs' ∈ G_r.biUnion (fun r => (F_rs_F r).filter (bad2Cond j₂)), Q.mass rs' := by
            refine (Finset.sum_biUnion ?_).symm
            intro r1 _ r2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro rs' h1 h2
            exact hne ((Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2.symm.trans
              (Finset.mem_filter.1 (Finset.mem_filter.1 h2).1).2)
        _ ≤ ∑ rs' ∈ E_fin, Q.mass rs' := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun rs' hrs' => ?_) fun _ _ _ => Q.mass_nonneg _
            obtain ⟨_, _, h1⟩ := Finset.mem_biUnion.1 hrs'
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            have h2 := (Finset.mem_filter.1 h1).2
            dsimp only [E2, bad2Cond, δ₀, u] at h2 ⊢
            rw [Real.sqrt_mul (Nat.cast_nonneg HP.m)] at h2 ⊢
            exact lt_of_eq_of_lt (by ring) h2
    have hdiff := signedF_diff_le P bs des hp ψ hψ HP hL hlam hq (u := u) (by dsimp [u]; linarith)
    have hmeas : ENNReal.ofReal (∑ rs' ∈ E_fin, Q.mass rs') = Q.law.toOuterMeasure E2 := by
      rw [Q.toOuterMeasure_eq_ofReal_expect, Records.expect]
      congr 1; rw [show E_fin = Finset.univ.filter (fun rs' => rs' ∈ E2) from rfl,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun rs' _ => ?_
      by_cases h : rs' ∈ E2 <;> simp [h]
    dsimp only at hdiff
    rw [← hmeas] at hdiff
    exact hsum_le.trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hdiff)
  have hgood_sum :
      ∑ r ∈ G_r, ∑ rs ∈ F_rs r, ∑ addr ∈ maskedSurvAddrs .v P.pattern rs,
          ∑ ω, ‖(FYSample P R oL rL hoL hrL des HP.a addr r *ᵥ
            (unsampOut P R des P.pattern rs *ᵥ rf r)) ω‖ ^ 2 ≤
        (2 * (10 : ℝ) ^ 14 / cs.lam) * HP.b ^ 2 := by
    have hsum_G := Finset.sum_le_sum hgood_r
    have hrf_G : ∑ r ∈ G_r, ∑ ω, ‖rf r ω‖ ^ 2 ≤ 1 := by
      calc ∑ r ∈ G_r, ∑ ω, ‖rf r ω‖ ^ 2
          ≤ ∑ r, ∑ ω, ‖rf r ω‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        _ = 1 := hsum_rf
    have hT1_ex : ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4,
          ∑ j₁ ∈ Finset.range M_cap, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
            ∑ w' ∈ 𝒩, ∑ r ∈ G_r, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
              ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → SignedFDirRec des =>
                (fun i => (rd i).toSignedF) = rs' ∧ signedFHitPos rd = p.1 ∧ signedFHitNeg rd = p.2),
                ∑ ω, ‖(signedFDirOut P R des (star (WithLp.ofLp w')) rd *ᵥ
                  (signedFOut P R des HP.a (qP j z α) rs' *ᵥ rf r)) ω‖ ^ 2 ≤
        n * 4 * (11 * a₁ ^ 2) := by
      calc _ ≤ ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4,
              ∑ j₁ ∈ Finset.range M_cap, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                ∑ _w' ∈ 𝒩, (11 * Real.exp (-(6 * (12 + (j₁ : ℝ)) * n))) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun z _ =>
              Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j₁ _ =>
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w' hw' => htail1 j z α j₁ w' hw')
                  (sq_nonneg _)
        _ ≤ ∑ j : TC.Dat k, ∑ _z : {z // z ∈ 𝒩}, ∑ _α : Fin 4, (11 * a₁ ^ 2 * Real.exp (-(5 * n))) := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun z _ =>
              Finset.sum_le_sum fun α _ => ?_
            have hper : ∀ j₁ ∈ Finset.range M_cap,
                (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
                  ∑ _w' ∈ 𝒩, (11 * Real.exp (-(6 * (12 + (j₁ : ℝ)) * n))) ≤
                11 * a₁ ^ 2 * Real.exp (-(5 * n)) *
                  ((13 + (j₁ : ℝ)) ^ 2 * Real.exp (-((62 + 6 * (j₁ : ℝ)) * n))) := fun j₁ _ => by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard_le : (𝒩.card : ℝ) ≤ Real.exp (5 * n) := h𝒩_card
              calc (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 * ((𝒩.card : ℝ) * (11 * Real.exp (-(6 * (12 + (j₁ : ℝ)) * n))))
                  ≤ (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 * (Real.exp (5 * n) * (11 * Real.exp (-(6 * (12 + (j₁ : ℝ)) * n)))) := by gcongr
                _ = 11 * a₁ ^ 2 * (13 + (j₁ : ℝ)) ^ 2 * (Real.exp (5 * n) * Real.exp (-(6 * (12 + (j₁ : ℝ)) * n))) := by ring
                _ = 11 * a₁ ^ 2 * (13 + (j₁ : ℝ)) ^ 2 * (Real.exp (-(5 * n)) * Real.exp (-((62 + 6 * (j₁ : ℝ)) * n))) := by
                    rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
                _ = _ := by ring
            have hsg := summable_geometric_of_lt_one (Real.exp_pos (-(1 / 2 : ℝ))).le
              (Real.exp_lt_one_iff.2 (by norm_num))
            have hs_62 : Summable fun j₁ : ℕ => (13 + (j₁ : ℝ)) ^ 2 * Real.exp (-((62 + 6 * (j₁ : ℝ)) * n)) :=
              (hsg.mul_left (169 * Real.exp (-12))).of_nonneg_of_le (fun _ => by positivity) fun j₁ => by
                have h1 := Real.add_one_le_exp ((j₁ : ℝ) / 4)
                have hsq : (13 + (j₁ : ℝ)) ^ 2 ≤ 169 * Real.exp ((j₁ : ℝ) / 2) := by
                  calc (13 + (j₁ : ℝ)) ^ 2 ≤ (13 * Real.exp ((j₁ : ℝ) / 4)) ^ 2 :=
                        pow_le_pow_left₀ (by positivity) (by linarith) 2
                    _ = 169 * (Real.exp ((j₁ : ℝ) / 4) * Real.exp ((j₁ : ℝ) / 4)) := by ring
                    _ = 169 * Real.exp ((j₁ : ℝ) / 2) := by rw [← Real.exp_add]; ring_nf
                have hexp : Real.exp (-((62 + 6 * (j₁ : ℝ)) * n)) ≤ Real.exp (-12) * Real.exp (-(j₁ : ℝ)) := by
                  rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
                calc (13 + (j₁ : ℝ)) ^ 2 * Real.exp (-((62 + 6 * (j₁ : ℝ)) * n))
                    ≤ (169 * Real.exp ((j₁ : ℝ) / 2)) * (Real.exp (-12) * Real.exp (-(j₁ : ℝ))) :=
                      mul_le_mul hsq hexp (by positivity) (by positivity)
                  _ = 169 * Real.exp (-12) * Real.exp (-(j₁ : ℝ) / 2) := by
                      rw [show 169 * Real.exp ((j₁ : ℝ) / 2) * (Real.exp (-12) * Real.exp (-(j₁ : ℝ))) =
                        169 * Real.exp (-12) * (Real.exp ((j₁ : ℝ) / 2) * Real.exp (-(j₁ : ℝ))) by ring,
                        ← Real.exp_add]; ring_nf
                  _ = 169 * Real.exp (-12) * (Real.exp (-(1 / 2 : ℝ))) ^ j₁ := by
                      rw [← Real.exp_nat_mul]; congr 2; ring
            calc _ ≤ ∑ j₁ ∈ Finset.range M_cap, 11 * a₁ ^ 2 * Real.exp (-(5 * n)) *
                      ((13 + (j₁ : ℝ)) ^ 2 * Real.exp (-((62 + 6 * (j₁ : ℝ)) * n))) :=
                  Finset.sum_le_sum hper
              _ = 11 * a₁ ^ 2 * Real.exp (-(5 * n)) *
                    ∑ j₁ ∈ Finset.range M_cap, (13 + (j₁ : ℝ)) ^ 2 * Real.exp (-((62 + 6 * (j₁ : ℝ)) * n)) := by
                  rw [← Finset.mul_sum]
              _ ≤ 11 * a₁ ^ 2 * Real.exp (-(5 * n)) *
                    ∑' j₁ : ℕ, (13 + (j₁ : ℝ)) ^ 2 * Real.exp (-((62 + 6 * (j₁ : ℝ)) * n)) :=
                  mul_le_mul_of_nonneg_left (hs_62.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
              _ ≤ 11 * a₁ ^ 2 * Real.exp (-(5 * n)) * 1 :=
                  mul_le_mul_of_nonneg_left (geom_tail_62_le n hn1) (by positivity)
              _ = _ := mul_one _
        _ = n * ((𝒩.card : ℝ) * (4 * (11 * a₁ ^ 2 * Real.exp (-(5 * n))))) := by
            simp [Finset.sum_const, Fintype.card_coe, TC.card_dat, n]
        _ ≤ n * (Real.exp (5 * n) * (4 * (11 * a₁ ^ 2 * Real.exp (-(5 * n))))) := by gcongr
        _ = n * 4 * (11 * a₁ ^ 2) * (Real.exp (5 * n) * Real.exp (-(5 * n))) := by ring
        _ = n * 4 * (11 * a₁ ^ 2) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hT2_ex : ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4,
          ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
            ∑ r ∈ G_r, ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂),
              ∑ ω, ‖(signedFOut P R des HP.a (qP j z α) rs' *ᵥ rf r) ω‖ ^ 2 ≤
        n * 4 * (16 * (144 * HP.b / n)) := by
      calc _ ≤ ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4,
              ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                (2 * Real.exp (-(12 * (1 + (j₂ : ℝ)) * n))) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun z _ =>
              Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j₂ _ =>
                mul_le_mul_of_nonneg_left (htail2 j z α j₂)
                  (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) HP.b_pos.le) hn_pos.le) (sq_nonneg _))
        _ ≤ ∑ _j : TC.Dat k, ∑ _z : {z // z ∈ 𝒩}, ∑ _α : Fin 4,
              (16 * (144 * HP.b / n) * Real.exp (-(5 * n))) := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun z _ =>
              Finset.sum_le_sum fun α _ => ?_
            have hrew : ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
                  (2 * Real.exp (-(12 * (1 + (j₂ : ℝ)) * n))) =
                2 * (144 * HP.b / n) * Real.exp (-(5 * n)) *
                  ∑ j₂ ∈ Finset.range M_cap, (2 + (j₂ : ℝ)) ^ 2 * Real.exp (-((7 + 12 * (j₂ : ℝ)) * n)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ => ?_
              have he : Real.exp (-(12 * (1 + (j₂ : ℝ)) * n)) =
                  Real.exp (-(5 * n)) * Real.exp (-((7 + 12 * (j₂ : ℝ)) * n)) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [he]; ring
            rw [hrew]
            have h8 := sum_tail_2_le M_cap n hn1
            have hc_nn : 0 ≤ 2 * (144 * HP.b / n) * Real.exp (-(5 * n)) :=
              mul_nonneg (mul_nonneg (by norm_num)
                (div_nonneg (mul_nonneg (by norm_num) HP.b_pos.le) hn_pos.le))
                (Real.exp_pos _).le
            calc 2 * (144 * HP.b / n) * Real.exp (-(5 * n)) *
                    ∑ j₂ ∈ Finset.range M_cap, (2 + (j₂ : ℝ)) ^ 2 * Real.exp (-((7 + 12 * (j₂ : ℝ)) * n))
                ≤ 2 * (144 * HP.b / n) * Real.exp (-(5 * n)) * 8 := mul_le_mul_of_nonneg_left h8 hc_nn
              _ = 16 * (144 * HP.b / n) * Real.exp (-(5 * n)) := by ring
        _ = n * ((𝒩.card : ℝ) * (4 * (16 * (144 * HP.b / n) * Real.exp (-(5 * n))))) := by
            simp [Finset.sum_const, n]
        _ ≤ n * (Real.exp (5 * n) * (4 * (16 * (144 * HP.b / n) * Real.exp (-(5 * n))))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h𝒩_card
                (mul_nonneg (by norm_num)
                  (mul_nonneg (mul_nonneg (by norm_num)
                    (div_nonneg (mul_nonneg (by norm_num) HP.b_pos.le) hn_pos.le))
                    (Real.exp_pos (-(5 * n))).le)))
              hn_pos.le
        _ = n * 4 * (16 * (144 * HP.b / n)) * (Real.exp (5 * n) * Real.exp (-(5 * n))) := by ring
        _ = n * 4 * (16 * (144 * HP.b / n)) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    refine hsum_G.trans ?_
    have hsplit_12 :
        ∀ (f1 f2 : SampleSeq P.L des → TC.Dat k → {z // z ∈ 𝒩} → Fin 4 → ℝ),
          ∑ r ∈ G_r, ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4, (f1 r j z α + f2 r j z α) =
          (∑ r ∈ G_r, ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4, f1 r j z α) +
          (∑ r ∈ G_r, ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4, f2 r j z α) :=
      fun _ _ => by simp only [Finset.sum_add_distrib]
    have hswap1 :
        ∑ r ∈ G_r, ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4,
          ∑ j₁ ∈ Finset.range M_cap, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
            ∑ w' ∈ 𝒩, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
              ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → SignedFDirRec des =>
                (fun i => (rd i).toSignedF) = rs' ∧ signedFHitPos rd = p.1 ∧ signedFHitNeg rd = p.2),
                ∑ ω, ‖(signedFDirOut P R des (star (WithLp.ofLp w')) rd *ᵥ
                  (signedFOut P R des HP.a (qP j z α) rs' *ᵥ rf r)) ω‖ ^ 2 =
        ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4,
          ∑ j₁ ∈ Finset.range M_cap, (a₁ * (12 + (j₁ : ℝ) + 1)) ^ 2 *
            ∑ w' ∈ 𝒩, ∑ r ∈ G_r, ∑ rs' ∈ F_rs_F r, ∑ p ∈ bad1Set j₁ rs',
              ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → SignedFDirRec des =>
                (fun i => (rd i).toSignedF) = rs' ∧ signedFHitPos rd = p.1 ∧ signedFHitNeg rd = p.2),
                ∑ ω, ‖(signedFDirOut P R des (star (WithLp.ofLp w')) rd *ᵥ
                  (signedFOut P R des HP.a (qP j z α) rs' *ᵥ rf r)) ω‖ ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm
    have hswap2 :
        ∑ r ∈ G_r, ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4,
          ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
            ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂),
              ∑ ω, ‖(signedFOut P R des HP.a (qP j z α) rs' *ᵥ rf r) ω‖ ^ 2 =
        ∑ j : TC.Dat k, ∑ z : {z // z ∈ 𝒩}, ∑ α : Fin 4,
          ∑ j₂ ∈ Finset.range M_cap, (144 * HP.b / n) * (1 + (j₂ : ℝ) + 1) ^ 2 *
            ∑ r ∈ G_r, ∑ rs' ∈ (F_rs_F r).filter (bad2Cond j₂),
              ∑ ω, ‖(signedFOut P R des HP.a (qP j z α) rs' *ᵥ rf r) ω‖ ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₂ _ => by rw [← Finset.mul_sum]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsplit_12, hswap1, hswap2]
    have hK_nn : 0 ≤ 26 * (HP.m : ℝ) * n⁻¹ ^ 2 * 4 * (150 : ℝ) ^ 2 * 2 := by positivity
    calc _ ≤ 26 * (HP.m : ℝ) * n⁻¹ ^ 2 * 4 * (150 : ℝ) ^ 2 * 2 *
              (n * 4 * ((a₁ * 12) ^ 2 + 4 * a₁ ^ 2 + 144 * HP.b / n) * 1 +
               (n * 4 * (11 * a₁ ^ 2) + n * 4 * (16 * (144 * HP.b / n)))) +
            (2 : ℝ) * 10 ^ 6 * 1 := by
          refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_ (add_le_add hT1_ex hT2_ex)) hK_nn)
            (mul_le_mul_of_nonneg_left hrf_G (by norm_num))
          exact mul_le_mul_of_nonneg_left hrf_G
            (mul_nonneg (mul_nonneg hn_pos.le (by norm_num))
              (add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))
                (div_nonneg (mul_nonneg (by norm_num) HP.b_pos.le) hn_pos.le)))
      _ = 18720000 * (HP.m : ℝ) / n * (159 * a₁ ^ 2 + 17 * (144 * HP.b / n)) + 2 * (10 : ℝ) ^ 6 := by
          field_simp [hn_pos.ne']; ring
      _ = 18720000 * HP.b * (159 * (20736 * (1 + c₁) * HP.b) + 17 * (144 * HP.b)) + 2 * (10 : ℝ) ^ 6 := by
          rw [hm_eq, ha₁_sq]; field_simp [hn_pos.ne']
      _ ≤ 18720000 * HP.b ^ 2 * (159 * 20736 * (3 / cs.lam) + 17 * 144 * (3 / cs.lam)) +
            2 * (10 : ℝ) ^ 6 * (3 / cs.lam * HP.b ^ 2) := by
          have h1l : (1 : ℝ) ≤ 3 / cs.lam := by rw [le_div_iff₀ cs.lam_pos]; linarith
          have hb1 : (1 : ℝ) ≤ HP.b ^ 2 := by
            nlinarith [le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) HP.n_le_b]
          have h1_c1 := h1_c1_le
          have hpos_b2 : 0 ≤ HP.b ^ 2 := sq_nonneg _
          nlinarith [mul_le_mul_of_nonneg_left h1_c1 hpos_b2, mul_le_mul_of_nonneg_left h1l hpos_b2]
      _ ≤ (2 * (10 : ℝ) ^ 14 / cs.lam) * HP.b ^ 2 := by
          have hb2 : 0 ≤ HP.b ^ 2 := sq_nonneg _
          have hc : (18720000 * (159 * 20736 * 3 + 17 * 144 * 3) + 2 * (10 : ℝ) ^ 6 * 3 : ℝ) ≤
              2 * (10 : ℝ) ^ 14 := by norm_num
          calc 18720000 * HP.b ^ 2 * (159 * 20736 * (3 / cs.lam) + 17 * 144 * (3 / cs.lam)) +
                2 * (10 : ℝ) ^ 6 * (3 / cs.lam * HP.b ^ 2)
              = (18720000 * (159 * 20736 * 3 + 17 * 144 * 3) + 2 * (10 : ℝ) ^ 6 * 3) * (HP.b ^ 2 / cs.lam) := by ring
            _ ≤ 2 * (10 : ℝ) ^ 14 * (HP.b ^ 2 / cs.lam) := mul_le_mul_of_nonneg_right hc (div_nonneg hb2 cs.lam_pos.le)
            _ = (2 * (10 : ℝ) ^ 14 / cs.lam) * HP.b ^ 2 := by ring
  calc _ ≤ ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ ω, ‖(FYSample P R oL rL hoL hrL des HP.a (.slotOut t) r *ᵥ
              (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 := hstep1
    _ = (∑ r ∈ G_r, ∑ rs ∈ F_rs r, ∑ addr ∈ maskedSurvAddrs .v P.pattern rs,
            ∑ ω, ‖(FYSample P R oL rL hoL hrL des HP.a addr r *ᵥ
              (unsampOut P R des P.pattern rs *ᵥ rf r)) ω‖ ^ 2) +
        (∑ r ∈ G_rᶜ, ∑ rs ∈ F_rs r, ∑ addr ∈ maskedSurvAddrs .v P.pattern rs,
            ∑ ω, ‖(FYSample P R oL rL hoL hrL des HP.a addr r *ᵥ
              (unsampOut P R des P.pattern rs *ᵥ rf r)) ω‖ ^ 2) := by
        simp_rw [hstep2]; exact hsplit_r
    _ ≤ (2 * (10 : ℝ) ^ 14 / cs.lam) * HP.b ^ 2 + 3 * (10 : ℝ) ^ 7 * HP.b ^ 2 :=
        add_le_add hgood_sum hbad
    _ ≤ (10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2 := by
        have h1l : (1 : ℝ) ≤ 1 / cs.lam := by rw [le_div_iff₀ cs.lam_pos]; linarith
        have hb2 : 0 ≤ HP.b ^ 2 := sq_nonneg _
        have h1 : (3 : ℝ) * 10 ^ 7 * HP.b ^ 2 ≤ (3 * 10 ^ 7 / cs.lam) * HP.b ^ 2 := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1l hb2)
            (by norm_num : (0 : ℝ) ≤ 3 * 10 ^ 7)
          rw [show (3 : ℝ) * 10 ^ 7 * (1 / cs.lam * HP.b ^ 2) = (3 * 10 ^ 7 / cs.lam) * HP.b ^ 2 by ring,
            one_mul] at this
          exact this
        have h2 : (2 * (10 : ℝ) ^ 14 / cs.lam) * HP.b ^ 2 + (3 * 10 ^ 7 / cs.lam) * HP.b ^ 2 ≤
            (10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2 := by
          have hc : (2 * (10 : ℝ) ^ 14 + 3 * 10 ^ 7 : ℝ) ≤ (10 : ℝ) ^ 16 := by norm_num
          rw [show (2 * (10 : ℝ) ^ 14 / cs.lam) * HP.b ^ 2 + (3 * 10 ^ 7 / cs.lam) * HP.b ^ 2 =
              (2 * (10 : ℝ) ^ 14 + 3 * 10 ^ 7) * (HP.b ^ 2 / cs.lam) by ring,
            show (10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2 = (10 : ℝ) ^ 16 * (HP.b ^ 2 / cs.lam) by ring]
          exact mul_le_mul_of_nonneg_right hc (div_nonneg hb2 cs.lam_pos.le)
        exact (add_le_add le_rfl h1).trans h2

/-- **`costtwo_F`** (plan §5.4, `[H21]` F part, `eq:costtwo`):
`∑_r ∑_{t : B, r t = none} ‖F_t o_t recFinal r‖² ≤ (10¹⁶ / λ) b²`.
Holds for all `k : ℕ`, `P.L ≤ 2 * HP.m`, `cs.lam ≤ 1 / 160`, any isometric `VB`, any ancilla `R`,
and any lawful lenses `oL, rL`. -/
theorem costtwo_F {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    let rf (r : SampleSeq P.L des) := recFinal P des (LC.boxA2 S p 0 H Y θ) VB ψ r
    ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ ω, ‖(FtSample P R oL rL hoL hrL des HP.a t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 ≤
      (10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2 :=
  costtwo_F_gen P oL rL hoL hrL des HP hL hlam S hp H Y θ
    (BSlotData.ofVB P R rL hrL S hp H Y θ VB hB) ψ hψ

/-- `costtwo_F` specialized to a protocol satisfying `P.CountLE HP.m HP.ℓ`. -/
theorem costtwo_F_countLE {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    let rf (r : SampleSeq P.L des) := recFinal P des (LC.boxA2 S p 0 H Y θ) VB ψ r
    ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ ω, ‖(FtSample P R oL rL hoL hrL des HP.a t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 ≤
      (10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2 := by
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le
    omega
  exact costtwo_F P oL rL hoL hrL des HP hL hlam S hp H Y θ VB hB ψ hψ

/-- **Prefix-history form of `costtwo_F_gen`** (for `LAppDerivUV` `[H27]`, arbitrary `B` supplies):
`∑_t ∑_{r_{<t}} ‖F_t ξ(t)‖₂² ≤ 2 * ((10¹⁶ / λ) b²)`. -/
theorem costtwo_F_gen_prefix {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (bs : BSlotData P R rL hrL S p H Y θ)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    let ξ (t : Fin P.L) (r : SampleSeq P.L des) :=
      envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
        (bs.slotOps t *ᵥ genRecHistory P bs des ψ r t)
    ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, t ≤ j → r j = none),
        ∑ ω, ‖(FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern HP.a t r *ᵥ
          ξ t r) ω‖ ^ 2 ≤
      2 * ((10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2) := by
  classical
  intro ξ
  let oL : TC.Lens (Out × P.Junk) (TC.Dat k) := TC.Lens.empty
  have hoL : oL.Lawful := TC.Lens.Lawful.empty
  have hmain := costtwo_F_gen P oL rL hoL hrL des HP hL hlam S hp H Y θ bs ψ hψ
  have heq_t : ∀ t : Fin P.L,
      ∑ r₀ ∈ Finset.univ.filter (fun r₀ : SampleSeq P.L des => ∀ j : Fin P.L, t ≤ j → r₀ j = none),
        ∑ ω, ‖(FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern HP.a t r₀ *ᵥ
          ξ t r₀) ω‖ ^ 2 =
      2 * ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t = none),
        ∑ ω, ‖(FtSample P R oL rL hoL hrL des HP.a t r *ᵥ
          (ordSideOp P R k t *ᵥ genRecFinal P bs des ψ r)) ω‖ ^ 2 := fun t => by
    have hpt : ∀ r₀ ∈ Finset.univ.filter (fun r₀ : SampleSeq P.L des => ∀ j : Fin P.L, t ≤ j → r₀ j = none),
        ∑ ω, ‖(FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern HP.a t r₀ *ᵥ
          ξ t r₀) ω‖ ^ 2 =
        2 * ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
          (∀ j : Fin P.L, j < t → r j = r₀ j) ∧ r t = none),
          ∑ ω, ‖(FtSample P R oL rL hoL hrL des HP.a t r *ᵥ
            (ordSideOp P R k t *ᵥ genRecFinal P bs des ψ r)) ω‖ ^ 2 := fun r₀ hr₀ =>
      normSq_FtSample_prefix_eq P oL rL hoL hrL des S hp H Y θ bs ψ HP.a t r₀
        (Finset.mem_filter.1 hr₀).2
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]; congr 1
    rw [← Finset.sum_biUnion]
    · congr 1; ext r; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, _, _, hrt⟩; exact hrt
      · intro hrt
        exact ⟨fun j => if j < t then r j else none, fun j hj => by simp [not_lt.2 hj],
          fun j hj => by simp [hj], hrt⟩
    · intro r₁ hr₁ r₂ hr₂ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro r h1 h2; apply hne; funext j
      by_cases hj : j < t
      · exact ((Finset.mem_filter.1 h1).2.1 j hj).symm.trans ((Finset.mem_filter.1 h2).2.1 j hj)
      · rw [(Finset.mem_filter.1 hr₁).2 j (le_of_not_gt hj),
            (Finset.mem_filter.1 hr₂).2 j (le_of_not_gt hj)]
  rw [Finset.sum_congr rfl fun t _ => heq_t t, ← Finset.mul_sum]
  have hswap :
      ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t = none),
          ∑ ω, ‖(FtSample P R oL rL hoL hrL des HP.a t r *ᵥ
            (ordSideOp P R k t *ᵥ genRecFinal P bs des ψ r)) ω‖ ^ 2 =
      ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ ω, ‖(FtSample P R oL rL hoL hrL des HP.a t r *ᵥ
          (ordSideOp P R k t *ᵥ genRecFinal P bs des ψ r)) ω‖ ^ 2 := by
    calc ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
            ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t = none),
              ∑ ω, ‖(FtSample P R oL rL hoL hrL des HP.a t r *ᵥ
                (ordSideOp P R k t *ᵥ genRecFinal P bs des ψ r)) ω‖ ^ 2
        = ∑ t : Fin P.L, ∑ r : SampleSeq P.L des,
            if P.pattern t = true ∧ r t = none then
              ∑ ω, ‖(FtSample P R oL rL hoL hrL des HP.a t r *ᵥ
                (ordSideOp P R k t *ᵥ genRecFinal P bs des ψ r)) ω‖ ^ 2
            else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_filter]
          by_cases hpt : P.pattern t = true <;> simp [hpt]
      _ = ∑ r : SampleSeq P.L des, ∑ t : Fin P.L,
            if P.pattern t = true ∧ r t = none then
              ∑ ω, ‖(FtSample P R oL rL hoL hrL des HP.a t r *ᵥ
                (ordSideOp P R k t *ᵥ genRecFinal P bs des ψ r)) ω‖ ^ 2
            else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_filter]
  rw [hswap]; exact mul_le_mul_of_nonneg_left hmain (by norm_num)

/-- **Prefix-history form of `costtwo_F`** (`sampling.tex` lines 316–321, matching
`LAppSignedL.costtwo_L_prefix`): `∑_t ‖F_t ξ(t)‖₂² ≤ 2 * ((10¹⁶ / λ) b²)`. -/
theorem costtwo_F_prefix {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    let ξ (t : Fin P.L) (r : SampleSeq P.L des) :=
      envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
        (LC.slotOp P R (LC.boxA2 S p 0 H Y θ) VB t *ᵥ
          recHistory P des (LC.boxA2 S p 0 H Y θ) VB ψ r t)
    ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, t ≤ j → r j = none),
        ∑ ω, ‖(FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern HP.a t r *ᵥ
          ξ t r) ω‖ ^ 2 ≤
      2 * ((10 : ℝ) ^ 16 / cs.lam * HP.b ^ 2) :=
  costtwo_F_gen_prefix P rL hrL des HP hL hlam S hp H Y θ
    (BSlotData.ofVB P R rL hrL S hp H Y θ VB hB) ψ hψ

end CostTwoF

end

end Indefinite.LApp
