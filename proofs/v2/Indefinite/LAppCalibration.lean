import Indefinite.LAppCalibrationA
import Indefinite.LAppPermSpan

/-!
# Calibration normalizations and weighted tests for Lemma 10 (`LAppCalibration`)

Register-level sampled tests (`J_i`, `J_i^+`, `E_{st}`) and regime-2 transferred-weight
calibration at box `B` (`[H7]` (6)–(10)).  The matrix-level and sampled-weight calibration
(`calibDenom`, `calibScalar`, `normWeight`, `calibU`, `calibD`, `ci`, `Rv`, `Ui`, `Ds`,
`calib_U`, `calib_D`, `avg_Ci_ge`, `norm_Ci_le`, `c_le`; `[H7]` (1)–(5)) is in
`Indefinite.LAppCalibrationA`, imported and re-exported here; consumers import `LAppCalibration`
only.

**Paper.**
* Appendix B (`sections/force.tex`), `sec:follow`, eq. `(calibration)`:
  `J_s(F) = N⁻¹ ∑_{H ≠ I} H_F 𝒰_s(Hᵀ)` and `E_{st} = N⁻¹ ∑_L D_s(L) L_{v_t}ᵀ`.
* Appendix E (`sections/sampling.tex`), `app:record`, eq. `(maps)`:
  `J_i(D) = c_i C_i^u (Φ_{D u_i} - I/N) C_i^u`, `J_i^+` with `+ I/N`, `E_{st} = R_s Φ_{v_s v_t} R_s`;
  `app:counts` (`J_i² ⪯ c_i ‖C_i‖² J_i^+`, `J_i^+ ⪯ c_i (C_i Φ C_i + ‖C_i‖²/N)`);
  `app:mark` (`±J_s ⪯ J_s^+` for `eq:sumchi`).
* Appendix F (`sections/unequal.tex`), "When the longer list supports sampling":
  at box `B`, `K_t = (I + (λ/β) ∑_{j < t} Φ_{R u_j})⁻¹`, `C_t^u = K_t^{T_R}|_{R → u_t}`,
  `c_t` is a bounded positive operator commuting with `C_t^u` and its averages,
  `N⁻¹ ∑_{H ≠ I} 𝒰_t(Hᵀ) Hᵀ = c_t (C_t^u av C_t^u - (C_t^u)²/N)` has normalized partial trace
  `κ I`, and `∑_t J_t(R)² ≲ β I`.

**Plan.**  Tier C outline Part 5.8 (row `LAppCalibration`: deps `LAppRecord`, `LCPauli`,
`LAppPermSpan`, `LAppLoewner`), R28, P39, P41; lower-bound appendix outline Def D.4, claim `[H7]`
steps (1)–(10), FL23, FL40, and §5.4 entry `LAppCalibration` (plus consumer rows
`LAppGoodSamples`, `LAppMarkScore`, `LAppSumChi`).

## Names (plan → Lean)

| plan | here / `LAppCalibrationA` |
|---|---|
| `c i`, `Rs s`, `Ui i Q`, `Ds s Q` | `ci`, `Rv`, `Ui`, `Ds` (`LAppCalibrationA`) |
| `calib_U`, `calib_D`, `avg_Ci_ge`, `norm_Ci_le`, `c_le` | same names (`LAppCalibrationA`, plus `c_le_two`) |
| `J i D`, `J⁺ i D` (sampled tests) | `Ji`, `JiPlus` (matrix-level `sampleJ`, `sampleJPlus`) |
| `Est s t` (`R_s Φ_{v_s v_t} R_s`) | `EstSample` (avoids clash with `LAppWeightsDef.Est`; matrix-level `sampleE`) |
| regime-2 `𝒰_t`, `J_t`, `J_t^+`, `c_t` at `B` | `transU`, `transJ` (`LAppPermSpan`), `transJPlus`, `transNormalizer` (`LAppPermSpan`) |
| `transferred_c_commute` | `transferred_c_commute` |
| `sum_J_sq_le_transferred` | `sum_J_sq_le_transferred` (plus `sum_J_sq_le_transferred_high`) |

## Conventions

* For the regime-2 labels `LC.Lab2 k` (`Lab2.instHasData`), `TC.Addr.slotIn s` is `u_s` and
  `TC.Addr.slotOut s` is `v_s`.
* **Zero convention for `sampleJ`/`sampleJPlus`:** defined via `ℛ.op2 D a` (carrying the pair
  presence projector `ℛ.op2 D a 1` on the `-I/N` term) so `sampleJ_eq_pauli_sum` holds on all of
  `Ω` even where `D` can be absent (e.g. `D = .out` on unused levels).  When `ℛ.op1 D 1 = 1`
  (e.g. `D = .ref`), it equals `c • (C_a (Φ_{Da} - N⁻¹ • 1) C_a)` (`sampleJ_eq_of_present`).
* **Block convention for `calib_transU`:** `transU` vanishes where `Y` is absent, so
  `av_Y (N⁻¹ ∑_{H ≠ I} transU(Hᵀ) (Hᵀ)_Y) = (1 - 1/N) • op1 Y 1`.

## Consumers

* `LAppGoodSamples` ([H9]): `Ci_posDef`, `Ci_le_two`, `norm_Ci_le`, `avg_Si_le`, `avg_Ci_ge`,
  `avg_Ci_ge_high`, `c_le`, `c_le_two`, `norm_Rv_le` (`LAppCalibrationA`).
* `LAppMarkScore` ([H17]): `ci`, `Ji`, `sampleJ_eq_of_present`, `calibScalar_sub_one_eq`,
  `avg_one_sub_sqrt_calibScalar_mul_sq_le`, `c_le`, `norm_Ci_le`, `avg_Ci_ge_high`,
  `ci_dependsBefore`.
* `LAppSumChi` ([H18]) and `LAppCounts`/`LAppCoherent` ([H13]–[H15]): `Ji`, `JiPlus`, `EstSample`,
  `Ji_pm_le`, `Ji_sq_le`, `JiPlus_le`, `sampleJ_pm_le`, `sampleJ_sq_le`, `sampleJPlus_le`,
  `Ji_dependsBefore`, `JiPlus_dependsBefore`, `EstSample_dependsBefore`.
* `LAppDerivUV`, `LAppDerivG`, `LAppLemma10`, `LCWeights`: `calib_U`, `calib_D`,
  `sum_calibU_mul_pauli`, `sum_calibD_mul_pauli`, `Ji_eq_pauli_sum`, `EstSample_eq_pauli_sum`,
  `transU`, `transferred_c_commute`, `sum_transU_mul_pauli`, `calib_transU`,
  `transJ_eq_pauli_sum`, `transJ_pm_le`, `norm_transU_le`, `sum_J_sq_le_transferred`,
  `sum_J_sq_le_transferred_high`.

## Proof routes

* `sampleJ_eq_pauli_sum`: `ℛ.op1_mul_op1 hDa`, `ℛ.op2_sum`, `ℛ.op2_smul`,
  `Matrix.mul_kronecker_mul`, `LC.bell_sub_eq_pauli_sum`.
* `sampleJ_pm_le`, `sampleJ_sq_le`, `sampleJPlus_le`: show `ℛ.op2 D a` preserves `PosSemidef`
  (`M = Rᴴ R` via `TC.cfc_sqrt_mul_self`, `ℛ.op2_mul hDa`, `ℛ.op2_conjTranspose hDa`); reduce to
  `±(Φ - N⁻¹ • 1) ≤ Φ + N⁻¹ • 1`, `(Φ - N⁻¹ • 1)² ≤ Φ + N⁻¹ • 1` (`LC.bellProj_mul_self`,
  `LC.bellProj_posSemidef`), `1 ⊗ₖ C² ≤ ‖C‖² • 1`, and `ℛ.op2 D a 1 ≤ 1` (Hermitian idempotent).
* `pauli_twirl_op1`: expand `LC.pauli Q = ∑_{v,w} (LC.pauli Q v w) • Matrix.single v w 1`
  (`Matrix.matrix_eq_sum_single`), swap sums, apply `LC.pauli_complete`, and compare with
  `ℛ.op1 a 1 * ℛ.avAt a X` via `ℛ.avAt_apply`.
* `transferWeight_commute_op1_one`: `Ssum` commutes with `ℛ.op1 Y 1`, hence `bellResolvent` does
  (`commute_nonsing_inv`); apply `ℛ.ptAt Y` with `ℛ.ptAt_op1_mul`, `ℛ.ptAt_mul_op1`.
* `sum_transU_mul_pauli`: `(LC.pauli H)ᵀ = ± LC.pauli H` (`LC.pauli_transpose`), apply
  `pauli_twirl_op1_erase` and commute `ℛ.op1 Y 1` past `transNormalizer` and `transferWeight`.
* `calib_transU`: apply `ℛ.avAt Y` to `sum_transU_mul_pauli`, pull `ℛ.op1 Y 1` out of `ℛ.avAt Y`
  (directly from `avAt_apply`), and substitute `avAt_transNormalizer_calib`.
* `transJ_eq_pauli_sum`: `ℛ.op1 D (LC.pauli H)` commutes with `transNormalizer`
  (`commute_op1_of_mem_permSpan` + `transNormalizer_mem`) and `transferWeight`
  (`commute_op1_of_mem_permSpan` + `pt_weight_mem` since `D ∉ insert Y P`); apply
  `LC.bell_sub_eq_pauli_sum` via `ℛ.op1_mul_op1 hDY`, and commute `ℛ.op2 D Y 1 = ℛ.op1 D 1 * ℛ.op1 Y 1`
  to the right (`transferWeight_commute_op1_one`).
* `transJ_pm_le`: `transNormalizer ≥ 0` (`transNormalizer_bounds`) commutes with `transferWeight`
  and `ℛ.bellAt D Y`, so `Commute.mul_nonneg` applies to `2 C Φ C ≥ 0` and `(2/N) C² ≥ 0`.
* `norm_transU_le`: `norm_mul_le`, `‖transNormalizer‖ ≤ 2` (`transNormalizer_bounds`),
  `‖transferWeight‖ ≤ 1 + θ` (`transfer_bounds`), and `LAppBellWordsAux.norm_op1_le`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Register-level sampled tests `J`, `J⁺`, `E` (`eq:maps`, `eq:calibration`, `[H13]` (6), `[H18]`) -/

section RegTests

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}

/-- **The weighted Bell test `J(D) = c C (Φ_{D a} - I/N) C`** on registers `(D, a)` (eq. `(maps)`),
written via `ℛ.op2 D a` so that the Pauli expansion `sampleJ_eq_pauli_sum` holds on all of `Ω`. -/
def sampleJ (ℛ : TC.Regs Ω L k) (D a : TC.Addr L) (C : CMatrix (TC.Dat k)) : Matrix Ω Ω ℂ :=
  (calibScalar C : ℂ) •
    ℛ.op2 D a (((1 : CMatrix (TC.Dat k)) ⊗ₖ C) *
      (LC.bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1) * ((1 : CMatrix (TC.Dat k)) ⊗ₖ C))

/-- **The positive dominating test `J⁺(D) = c C (Φ_{D a} + I/N) C`** (`app:record`, `eq:counts`,
`eq:sumchi`). -/
def sampleJPlus (ℛ : TC.Regs Ω L k) (D a : TC.Addr L) (C : CMatrix (TC.Dat k)) : Matrix Ω Ω ℂ :=
  (calibScalar C : ℂ) •
    ℛ.op2 D a (((1 : CMatrix (TC.Dat k)) ⊗ₖ C) *
      (LC.bellProj (TC.Dat k) + (4 ^ k : ℂ)⁻¹ • 1) * ((1 : CMatrix (TC.Dat k)) ⊗ₖ C))

/-- **The weighted middle Bell test `E_{a b} = R_a Φ_{a b} R_a`** with `R = normWeight C`
(eq. `(maps)`). -/
def sampleE (ℛ : TC.Regs Ω L k) (a b : TC.Addr L) (C : CMatrix (TC.Dat k)) : Matrix Ω Ω ℂ :=
  ℛ.op1 a (normWeight C) * ℛ.bellAt a b * ℛ.op1 a (normWeight C)

/-- **The sampled test `J_i(D)`** of slot `i` (`eq:maps`; plan `J i D`), on registers
`(D, u_i) = (D, .slotIn i)`. -/
def Ji (ℛ : TC.Regs Ω L k) (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) (i : Fin L)
    (r : SampleSeq L des) (D : TC.Addr L) : Matrix Ω Ω ℂ :=
  sampleJ ℛ D (.slotIn i) (Cu des pat a i r)

/-- **The positive dominating test `J_i⁺(D)`** of slot `i` (`app:record`, `eq:sumchi`). -/
def JiPlus (ℛ : TC.Regs Ω L k) (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) (i : Fin L)
    (r : SampleSeq L des) (D : TC.Addr L) : Matrix Ω Ω ℂ :=
  sampleJPlus ℛ D (.slotIn i) (Cu des pat a i r)

/-- **The weighted middle Bell test `E_{st} = R_s Φ_{v_s v_t} R_s`** (`eq:maps`; renamed from
`Est` to avoid clashing with `LAppWeightsDef.Est`), on `(v_s, v_t) = (.slotOut s, .slotOut t)`. -/
def EstSample (ℛ : TC.Regs Ω L k) (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (s t : Fin L) (r : SampleSeq L des) : Matrix Ω Ω ℂ :=
  sampleE ℛ (.slotOut s) (.slotOut t) (Cv des pat a s r)

variable (ℛ : TC.Regs Ω L k)

theorem sampleJ_eq {D a : TC.Addr L} (hDa : D ≠ a) (C : CMatrix (TC.Dat k)) :
    sampleJ ℛ D a C =
      (calibScalar C : ℂ) •
        (ℛ.op1 a C * (ℛ.bellAt D a - (4 ^ k : ℂ)⁻¹ • ℛ.op2 D a 1) * ℛ.op1 a C) := by
  rw [sampleJ, TC.Regs.bellAt]
  congr 1
  rw [← ℛ.op2_smul, ← ℛ.op2_sub, ℛ.op1_mul_op2_right hDa, ℛ.op2_mul_op1_right hDa]

theorem sampleJPlus_eq {D a : TC.Addr L} (hDa : D ≠ a) (C : CMatrix (TC.Dat k)) :
    sampleJPlus ℛ D a C =
      (calibScalar C : ℂ) •
        (ℛ.op1 a C * (ℛ.bellAt D a + (4 ^ k : ℂ)⁻¹ • ℛ.op2 D a 1) * ℛ.op1 a C) := by
  rw [sampleJPlus, TC.Regs.bellAt]
  congr 1
  rw [← ℛ.op2_smul, ← ℛ.op2_add, ℛ.op1_mul_op2_right hDa, ℛ.op2_mul_op1_right hDa]

/-- When register `D` is everywhere present (for instance `D = .ref` in `outRegs` or `refEnv`),
`sampleJ ℛ D a C` agrees with `c • (C_a (Φ_{Da} - I/N) C_a)` without a presence projector. -/
theorem sampleJ_eq_of_present {D a : TC.Addr L} (hDa : D ≠ a) (hD : ℛ.op1 D 1 = 1)
    (C : CMatrix (TC.Dat k)) :
    sampleJ ℛ D a C =
      (calibScalar C : ℂ) •
        (ℛ.op1 a C * (ℛ.bellAt D a - (4 ^ k : ℂ)⁻¹ • (1 : Matrix Ω Ω ℂ)) * ℛ.op1 a C) := by
  rw [sampleJ_eq ℛ hDa C, ℛ.op2_one hDa, hD, Matrix.one_mul]
  congr 1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    ← ℛ.op1_mul]

theorem sampleJPlus_eq_of_present {D a : TC.Addr L} (hDa : D ≠ a) (hD : ℛ.op1 D 1 = 1)
    (C : CMatrix (TC.Dat k)) :
    sampleJPlus ℛ D a C =
      (calibScalar C : ℂ) •
        (ℛ.op1 a C * (ℛ.bellAt D a + (4 ^ k : ℂ)⁻¹ • (1 : Matrix Ω Ω ℂ)) * ℛ.op1 a C) := by
  rw [sampleJPlus_eq ℛ hDa C, ℛ.op2_one hDa, hD, Matrix.one_mul]
  congr 1
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    ← ℛ.op1_mul]

namespace LAppCalibrationAux

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}

private theorem bellProj_posSemidef : (LC.bellProj (TC.Dat k)).PosSemidef := by
  rw [← LC.vecMulVec_bellVec]
  exact Matrix.posSemidef_vecMulVec_self_star _

private theorem op2_posSemidef (ℛ : TC.Regs Ω L k) {D a : TC.Addr L} (hDa : D ≠ a)
    {M : Matrix (TC.Dat k × TC.Dat k) (TC.Dat k × TC.Dat k) ℂ} (hM : M.PosSemidef) :
    (ℛ.op2 D a M).PosSemidef := by
  obtain ⟨R, hRR, hRh⟩ : ∃ R, R * R = M ∧ Rᴴ = R :=
    ⟨cfc Real.sqrt M, TC.cfc_sqrt_mul_self hM, TC.cfc_conjTranspose _ _⟩
  have hfact : Rᴴ * R = M := by rw [hRh, hRR]
  rw [← hfact, ℛ.op2_mul hDa, ← ℛ.op2_conjTranspose hDa]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem op2_mono (ℛ : TC.Regs Ω L k) {D a : TC.Addr L} (hDa : D ≠ a)
    {M₁ M₂ : Matrix (TC.Dat k × TC.Dat k) (TC.Dat k × TC.Dat k) ℂ} (h : M₁ ≤ M₂) :
    ℛ.op2 D a M₁ ≤ ℛ.op2 D a M₂ := by
  rw [Matrix.le_iff, ← ℛ.op2_sub]
  exact op2_posSemidef ℛ hDa (Matrix.le_iff.1 h)

private theorem op2_one_le_one (ℛ : TC.Regs Ω L k) {D a : TC.Addr L} (hDa : D ≠ a) :
    ℛ.op2 D a 1 ≤ (1 : Matrix Ω Ω ℂ) := by
  rw [Matrix.le_iff]
  have hP_herm : (ℛ.op2 D a 1).IsHermitian := ℛ.op2_isHermitian hDa Matrix.isHermitian_one
  have hP_idem : ℛ.op2 D a 1 * ℛ.op2 D a 1 = ℛ.op2 D a 1 := by
    rw [← ℛ.op2_mul hDa, Matrix.one_mul]
  have hQ : (1 - ℛ.op2 D a 1)ᴴ * (1 - ℛ.op2 D a 1) = 1 - ℛ.op2 D a 1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm.eq, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hP_idem]
    abel
  rw [← hQ]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem mul_self_le_norm_sq_smul_one {C : CMatrix (TC.Dat k)} (hC : C.PosSemidef) :
    C * C ≤ ((‖C‖ ^ 2 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
  have h := mul_le_smul_one_of_commute (norm_nonneg C)
    (TC.isHermitian_le_norm_smul_one hC.isHermitian) hC.nonneg
    (TC.isHermitian_le_norm_smul_one hC.isHermitian) (Commute.refl C)
  simpa only [sq] using h

private theorem kron_one_le_norm_sq {C : CMatrix (TC.Dat k)} (hC : C.PosSemidef) :
    (1 : CMatrix (TC.Dat k)) ⊗ₖ (C * C) ≤
      ((‖C‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (TC.Dat k × TC.Dat k) (TC.Dat k × TC.Dat k) ℂ) := by
  rw [Matrix.le_iff]
  have hD : (((‖C‖ ^ 2 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) - C * C).PosSemidef :=
    Matrix.le_iff.1 (mul_self_le_norm_sq_smul_one hC)
  have heq : ((‖C‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (TC.Dat k × TC.Dat k) (TC.Dat k × TC.Dat k) ℂ) -
        (1 : CMatrix (TC.Dat k)) ⊗ₖ (C * C) =
      (1 : CMatrix (TC.Dat k)) ⊗ₖ (((‖C‖ ^ 2 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) - C * C) := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    by_cases h : i = i' <;>
      simp [Matrix.one_apply, h, mul_sub]
  rw [heq]
  exact Matrix.PosSemidef.one.kronecker hD

end LAppCalibrationAux

/-- **Pauli expansion of `J`** (`eq:calibration`): `J(D) = N⁻¹ ∑_{H ≠ I} H_D 𝒰(Hᵀ)_a`. -/
theorem sampleJ_eq_pauli_sum {D a : TC.Addr L} (hDa : D ≠ a) (C : CMatrix (TC.Dat k)) :
    sampleJ ℛ D a C =
      (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        ℛ.op1 D (LC.pauli H) * ℛ.op1 a (calibU C (LC.pauli H)ᵀ) := by
  rw [sampleJ, LC.bell_sub_eq_pauli_sum k, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
    Matrix.sum_mul, ℛ.op2_smul, ℛ.op2_sum, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    ← ℛ.op1_mul_op1 hDa, calibU, ℛ.op1_smul, Matrix.mul_smul]

/-- **Pauli expansion of `E`** (`eq:calibration`): `E_{ab} = N⁻¹ ∑_L D(L)_a (Lᵀ)_b`. -/
theorem sampleE_eq_pauli_sum {a b : TC.Addr L} (hab : a ≠ b) (C : CMatrix (TC.Dat k)) :
    sampleE ℛ a b C =
      (4 ^ k : ℂ)⁻¹ • ∑ M : LC.PIdx k,
        ℛ.op1 a (calibD C (LC.pauli M)) * ℛ.op1 b (LC.pauli M)ᵀ := by
  rw [sampleE, ℛ.bellAt_eq_sum_pauli hab, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
    Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun M _ => ?_
  calc ℛ.op1 a (normWeight C) * (ℛ.op1 a (LC.pauli M) * ℛ.op1 b (LC.pauli M)ᵀ) *
        ℛ.op1 a (normWeight C)
      = ℛ.op1 a (normWeight C) * ℛ.op1 a (LC.pauli M) *
          (ℛ.op1 b (LC.pauli M)ᵀ * ℛ.op1 a (normWeight C)) := by
        simp only [Matrix.mul_assoc]
    _ = ℛ.op1 a (normWeight C) * ℛ.op1 a (LC.pauli M) *
          (ℛ.op1 a (normWeight C) * ℛ.op1 b (LC.pauli M)ᵀ) := by
        rw [(ℛ.op1_commute hab (normWeight C) (LC.pauli M)ᵀ).symm.eq]
    _ = ℛ.op1 a (calibD C (LC.pauli M)) * ℛ.op1 b (LC.pauli M)ᵀ := by
        rw [calibD, ℛ.op1_mul, ℛ.op1_mul]
        simp only [Matrix.mul_assoc]

theorem sampleJ_isHermitian {D a : TC.Addr L} (hDa : D ≠ a) {C : CMatrix (TC.Dat k)}
    (hC : C.IsHermitian) : (sampleJ ℛ D a C).IsHermitian := by
  rw [sampleJ_eq ℛ hDa C]
  have h1 : (ℛ.op1 a C).IsHermitian := ℛ.op1_isHermitian a hC
  have h2 : (ℛ.bellAt D a - (4 ^ k : ℂ)⁻¹ • ℛ.op2 D a 1).IsHermitian := by
    show (ℛ.bellAt D a - (4 ^ k : ℂ)⁻¹ • ℛ.op2 D a 1)ᴴ = _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, (ℛ.bellAt_isHermitian hDa).eq,
      ℛ.op2_conjTranspose hDa, Matrix.conjTranspose_one]
    simp
  show ((calibScalar C : ℂ) • (ℛ.op1 a C * (ℛ.bellAt D a - (4 ^ k : ℂ)⁻¹ • ℛ.op2 D a 1) *
      ℛ.op1 a C))ᴴ = _
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h1.eq, h2.eq,
    Matrix.mul_assoc, Complex.star_def, Complex.conj_ofReal]

theorem sampleE_posSemidef {a b : TC.Addr L} (hab : a ≠ b) {C : CMatrix (TC.Dat k)}
    (hC : C.IsHermitian) : (sampleE ℛ a b C).PosSemidef := by
  have hR : (ℛ.op1 a (normWeight C))ᴴ = ℛ.op1 a (normWeight C) :=
    (ℛ.op1_isHermitian a (normWeight_isHermitian hC)).eq
  rw [sampleE]
  nth_rw 1 [← hR]
  exact (bellAt_posSemidef ℛ hab).conjTranspose_mul_mul_same _

/-- **Two-sided domination `±J ⪯ J⁺`** (for `eq:rowsign` in `LAppSumChi` `[H18]` and `LAppCoherent`
`[H15]`): `-sampleJPlus ≤ sampleJ ∧ sampleJ ≤ sampleJPlus` for every `C ⪰ 0`. -/
theorem sampleJ_pm_le {D a : TC.Addr L} (hDa : D ≠ a) {C : CMatrix (TC.Dat k)}
    (hC : C.PosSemidef) :
    -sampleJPlus ℛ D a C ≤ sampleJ ℛ D a C ∧ sampleJ ℛ D a C ≤ sampleJPlus ℛ D a C := by
  have hc : (0 : ℂ) ≤ (calibScalar C : ℂ) := Complex.zero_le_real.2 (calibScalar_nonneg hC)
  have hX : ((1 : CMatrix (TC.Dat k)) ⊗ₖ C)ᴴ = (1 : CMatrix (TC.Dat k)) ⊗ₖ C := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hC.isHermitian.eq]
  constructor
  · rw [Matrix.le_iff, sub_neg_eq_add, sampleJ, sampleJPlus, ← smul_add, ← ℛ.op2_add]
    refine (LAppCalibrationAux.op2_posSemidef ℛ hDa ?_).smul hc
    have heq : ((1 : CMatrix (TC.Dat k)) ⊗ₖ C) *
            (LC.bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1) * ((1 : CMatrix (TC.Dat k)) ⊗ₖ C) +
          ((1 : CMatrix (TC.Dat k)) ⊗ₖ C) *
            (LC.bellProj (TC.Dat k) + (4 ^ k : ℂ)⁻¹ • 1) * ((1 : CMatrix (TC.Dat k)) ⊗ₖ C) =
        ((1 : CMatrix (TC.Dat k)) ⊗ₖ C)ᴴ * (((2 : ℝ) : ℂ) • LC.bellProj (TC.Dat k)) *
          ((1 : CMatrix (TC.Dat k)) ⊗ₖ C) := by
      rw [hX, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2
      simp only [Complex.ofReal_ofNat, two_smul]
      abel
    rw [heq]
    exact (LAppCalibrationAux.bellProj_posSemidef.smul
      (Complex.zero_le_real.2 (by norm_num : (0 : ℝ) ≤ 2))).conjTranspose_mul_mul_same _
  · rw [Matrix.le_iff, sampleJ, sampleJPlus, ← smul_sub, ← ℛ.op2_sub]
    refine (LAppCalibrationAux.op2_posSemidef ℛ hDa ?_).smul hc
    have heq : ((1 : CMatrix (TC.Dat k)) ⊗ₖ C) *
            (LC.bellProj (TC.Dat k) + (4 ^ k : ℂ)⁻¹ • 1) * ((1 : CMatrix (TC.Dat k)) ⊗ₖ C) -
          ((1 : CMatrix (TC.Dat k)) ⊗ₖ C) *
            (LC.bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1) * ((1 : CMatrix (TC.Dat k)) ⊗ₖ C) =
        ((1 : CMatrix (TC.Dat k)) ⊗ₖ C)ᴴ * (((2 / (4 : ℝ) ^ k : ℝ) : ℂ) • 1) *
          ((1 : CMatrix (TC.Dat k)) ⊗ₖ C) := by
      rw [hX, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      have hsc : (4 ^ k : ℂ)⁻¹ + (4 ^ k : ℂ)⁻¹ = ((2 / (4 : ℝ) ^ k : ℝ) : ℂ) := by
        push_cast; ring
      calc LC.bellProj (TC.Dat k) + (4 ^ k : ℂ)⁻¹ • 1 -
              (LC.bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1)
          = ((4 ^ k : ℂ)⁻¹ + (4 ^ k : ℂ)⁻¹) • (1 : Matrix (TC.Dat k × TC.Dat k) _ ℂ) := by
            rw [add_smul]; abel
        _ = ((2 / (4 : ℝ) ^ k : ℝ) : ℂ) • 1 := by rw [hsc]
    rw [heq]
    exact (Matrix.PosSemidef.one.smul
      (Complex.zero_le_real.2 (by positivity : (0 : ℝ) ≤ 2 / (4 : ℝ) ^ k))).conjTranspose_mul_mul_same _

theorem sampleJPlus_posSemidef {D a : TC.Addr L} (hDa : D ≠ a) {C : CMatrix (TC.Dat k)}
    (hC : C.PosSemidef) : (sampleJPlus ℛ D a C).PosSemidef :=
  posSemidef_of_pm (sampleJ_pm_le ℛ hDa hC)

/-- **Squared test bound** (`[H13]` (6)): `J(D)² ⪯ c(C) ‖C‖² J⁺(D)` for every `C ⪰ 0`. -/
theorem sampleJ_sq_le {D a : TC.Addr L} (hDa : D ≠ a) {C : CMatrix (TC.Dat k)}
    (hC : C.PosSemidef) :
    sampleJ ℛ D a C ^ 2 ≤ ((calibScalar C * ‖C‖ ^ 2 : ℝ) : ℂ) • sampleJPlus ℛ D a C := by
  set X : Matrix (TC.Dat k × TC.Dat k) (TC.Dat k × TC.Dat k) ℂ := (1 : CMatrix (TC.Dat k)) ⊗ₖ C
  set B : Matrix (TC.Dat k × TC.Dat k) (TC.Dat k × TC.Dat k) ℂ :=
    LC.bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1
  set Bp : Matrix (TC.Dat k × TC.Dat k) (TC.Dat k × TC.Dat k) ℂ :=
    LC.bellProj (TC.Dat k) + (4 ^ k : ℂ)⁻¹ • 1
  have hX : Xᴴ = X := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hC.isHermitian.eq]
  have hB : Bᴴ = B := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, LC.bellProj_isHermitian.eq,
      Matrix.conjTranspose_one]
    simp [B]
  have hX2 : X * X = (1 : CMatrix (TC.Dat k)) ⊗ₖ (C * C) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hB2_le : B * B ≤ Bp := by
    have hΦ2 : LC.bellProj (TC.Dat k) * LC.bellProj (TC.Dat k) = LC.bellProj (TC.Dat k) :=
      LC.bellProj_mul_self
    have h4ge : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hinv_le : ((4 : ℝ) ^ k)⁻¹ * ((4 : ℝ) ^ k)⁻¹ ≤ ((4 : ℝ) ^ k)⁻¹ := by
      have h1 : ((4 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h4ge
      nlinarith [inv_nonneg.2 (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ k)]
    have heq : Bp - B * B =
        ((2 / (4 : ℝ) ^ k : ℝ) : ℂ) • LC.bellProj (TC.Dat k) +
          ((((4 : ℝ) ^ k)⁻¹ - ((4 : ℝ) ^ k)⁻¹ * ((4 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) •
            (1 : Matrix (TC.Dat k × TC.Dat k) _ ℂ) := by
      simp only [B, Bp, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul, hΦ2]
      push_cast
      rw [sub_smul]
      have : (2 : ℂ) / (4 : ℂ) ^ k = (4 ^ k : ℂ)⁻¹ + (4 ^ k : ℂ)⁻¹ := by ring
      rw [this, add_smul]
      abel
    rw [Matrix.le_iff, heq]
    exact (LAppCalibrationAux.bellProj_posSemidef.smul
      (Complex.zero_le_real.2 (by positivity))).add
      (Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (sub_nonneg.2 hinv_le)))
  have hmat_le : X * B * X * (X * B * X) ≤ ((‖C‖ ^ 2 : ℝ) : ℂ) • (X * Bp * X) := by
    calc X * B * X * (X * B * X)
        = (B * X)ᴴ * (X * X) * (B * X) := by
          simp only [Matrix.conjTranspose_mul, hX, hB, Matrix.mul_assoc]
      _ ≤ (B * X)ᴴ * (((‖C‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (TC.Dat k × TC.Dat k) _ ℂ)) * (B * X) :=
          TC.conjTranspose_mul_mul_le (hX2.symm ▸ LAppCalibrationAux.kron_one_le_norm_sq hC) (B * X)
      _ = ((‖C‖ ^ 2 : ℝ) : ℂ) • (Xᴴ * (B * B) * X) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.conjTranspose_mul,
            hX, hB, Matrix.mul_assoc]
      _ ≤ ((‖C‖ ^ 2 : ℝ) : ℂ) • (Xᴴ * Bp * X) := by
          rw [Matrix.le_iff, ← smul_sub]
          exact (Matrix.le_iff.1 (TC.conjTranspose_mul_mul_le hB2_le X)).smul
            (Complex.zero_le_real.2 (sq_nonneg ‖C‖))
      _ = ((‖C‖ ^ 2 : ℝ) : ℂ) • (X * Bp * X) := by rw [hX]
  have hc0 : 0 ≤ calibScalar C := calibScalar_nonneg hC
  have hJ2 : sampleJ ℛ D a C ^ 2 =
      ((calibScalar C * calibScalar C : ℝ) : ℂ) • ℛ.op2 D a (X * B * X * (X * B * X)) := by
    rw [sampleJ, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← ℛ.op2_mul hDa,
      Complex.ofReal_mul]
  rw [hJ2, sampleJPlus, smul_smul, ← Complex.ofReal_mul]
  calc ((calibScalar C * calibScalar C : ℝ) : ℂ) • ℛ.op2 D a (X * B * X * (X * B * X))
      ≤ ((calibScalar C * calibScalar C : ℝ) : ℂ) •
          ℛ.op2 D a (((‖C‖ ^ 2 : ℝ) : ℂ) • (X * Bp * X)) := by
        rw [Matrix.le_iff, ← smul_sub]
        exact (Matrix.le_iff.1 (LAppCalibrationAux.op2_mono ℛ hDa hmat_le)).smul
          (Complex.zero_le_real.2 (mul_nonneg hc0 hc0))
    _ = ((calibScalar C * ‖C‖ ^ 2 * calibScalar C : ℝ) : ℂ) • ℛ.op2 D a (X * Bp * X) := by
        rw [ℛ.op2_smul, smul_smul, ← Complex.ofReal_mul]
        congr 2; ring

/-- **Positive test bound** (`[H13]` (6)): `J⁺(D) ⪯ c(C) (C_a Φ_{Da} C_a + (‖C‖²/N) I)`. -/
theorem sampleJPlus_le {D a : TC.Addr L} (hDa : D ≠ a) {C : CMatrix (TC.Dat k)}
    (hC : C.PosSemidef) :
    sampleJPlus ℛ D a C ≤
      (calibScalar C : ℂ) •
        (ℛ.op1 a C * ℛ.bellAt D a * ℛ.op1 a C +
          ((‖C‖ ^ 2 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ)) := by
  rw [sampleJPlus_eq ℛ hDa C, Matrix.le_iff, ← smul_sub]
  refine (Matrix.le_iff.1 ?_).smul (Complex.zero_le_real.2 (calibScalar_nonneg hC))
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine add_le_add le_rfl ?_
  have hmid : ℛ.op1 a C * ℛ.op2 D a 1 * ℛ.op1 a C ≤ ((‖C‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) := by
    calc ℛ.op1 a C * ℛ.op2 D a 1 * ℛ.op1 a C
        = ℛ.op2 D a ((1 : CMatrix (TC.Dat k)) ⊗ₖ (C * C)) := by
          rw [ℛ.op1_mul_op2_right hDa, ℛ.op2_mul_op1_right hDa, Matrix.mul_one,
            ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      _ ≤ ℛ.op2 D a (((‖C‖ ^ 2 : ℝ) : ℂ) •
            (1 : Matrix (TC.Dat k × TC.Dat k) (TC.Dat k × TC.Dat k) ℂ)) :=
          LAppCalibrationAux.op2_mono ℛ hDa (LAppCalibrationAux.kron_one_le_norm_sq hC)
      _ = ((‖C‖ ^ 2 : ℝ) : ℂ) • ℛ.op2 D a 1 := ℛ.op2_smul D a _ _
      _ ≤ ((‖C‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) := by
          rw [Matrix.le_iff, ← smul_sub]
          exact (Matrix.le_iff.1 (LAppCalibrationAux.op2_one_le_one ℛ hDa)).smul
            (Complex.zero_le_real.2 (sq_nonneg ‖C‖))
  have hcoe : (4 ^ k : ℂ)⁻¹ = ((((4 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcoe, show ‖C‖ ^ 2 / (4 : ℝ) ^ k = ((4 : ℝ) ^ k)⁻¹ * ‖C‖ ^ 2 by rw [div_eq_inv_mul],
    Complex.ofReal_mul, ← smul_smul, Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.1 hmid).smul (Complex.zero_le_real.2 (by positivity))

/-! #### Slot-indexed corollaries for `Ji`, `JiPlus`, `EstSample` -/

section SlotCorollaries

variable (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)

theorem Ji_eq_pauli_sum (i : Fin L) (r : SampleSeq L des) {D : TC.Addr L} (hD : D ≠ .slotIn i) :
    Ji ℛ des pat a i r D =
      (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        ℛ.op1 D (LC.pauli H) * ℛ.op1 (.slotIn i) (Ui des pat a i r (LC.pauli H)ᵀ) :=
  sampleJ_eq_pauli_sum ℛ hD (Cu des pat a i r)

theorem EstSample_eq_pauli_sum {s t : Fin L} (hst : s ≠ t) (r : SampleSeq L des) :
    EstSample ℛ des pat a s t r =
      (4 ^ k : ℂ)⁻¹ • ∑ M : LC.PIdx k,
        ℛ.op1 (.slotOut s) (Ds des pat a s r (LC.pauli M)) * ℛ.op1 (.slotOut t) (LC.pauli M)ᵀ :=
  sampleE_eq_pauli_sum ℛ (fun h => hst (TC.Addr.slotOut.inj h)) (Cv des pat a s r)

theorem Ji_pm_le (i : Fin L) (r : SampleSeq L des) {D : TC.Addr L} (hD : D ≠ .slotIn i) :
    -JiPlus ℛ des pat a i r D ≤ Ji ℛ des pat a i r D ∧
      Ji ℛ des pat a i r D ≤ JiPlus ℛ des pat a i r D :=
  sampleJ_pm_le ℛ hD (Cu_posDef des pat a i r).posSemidef

theorem Ji_sq_le (i : Fin L) (r : SampleSeq L des) {D : TC.Addr L} (hD : D ≠ .slotIn i) :
    Ji ℛ des pat a i r D ^ 2 ≤ ((4 * ci des pat a i r : ℝ) : ℂ) • JiPlus ℛ des pat a i r D := by
  have h1 := sampleJ_sq_le ℛ hD (Cu_posDef des pat a i r).posSemidef
  have h2 : ‖Cu des pat a i r‖ ^ 2 ≤ 4 := by
    have := norm_Cu_le des pat a i r
    nlinarith [norm_nonneg (Cu des pat a i r)]
  have h3 : ci des pat a i r * ‖Cu des pat a i r‖ ^ 2 ≤ 4 * ci des pat a i r := by
    nlinarith [ci_nonneg des pat a i r]
  refine h1.trans ?_
  show ((ci des pat a i r * ‖Cu des pat a i r‖ ^ 2 : ℝ) : ℂ) • JiPlus ℛ des pat a i r D ≤
    ((4 * ci des pat a i r : ℝ) : ℂ) • JiPlus ℛ des pat a i r D
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  exact (sampleJPlus_posSemidef ℛ hD (Cu_posDef des pat a i r).posSemidef).smul
    (Complex.zero_le_real.2 (sub_nonneg.2 h3))

theorem JiPlus_le (i : Fin L) (r : SampleSeq L des) {D : TC.Addr L} (hD : D ≠ .slotIn i) :
    JiPlus ℛ des pat a i r D ≤
      (ci des pat a i r : ℂ) •
        (ℛ.op1 (.slotIn i) (Cu des pat a i r) * ℛ.bellAt D (.slotIn i) *
            ℛ.op1 (.slotIn i) (Cu des pat a i r) +
          ((4 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ)) := by
  have h1 := sampleJPlus_le ℛ hD (Cu_posDef des pat a i r).posSemidef
  have h2 : ‖Cu des pat a i r‖ ^ 2 ≤ 4 := by
    have := norm_Cu_le des pat a i r
    nlinarith [norm_nonneg (Cu des pat a i r)]
  have hdiv : ‖Cu des pat a i r‖ ^ 2 / (4 : ℝ) ^ k ≤ 4 / (4 : ℝ) ^ k :=
    div_le_div_of_nonneg_right h2 (by positivity)
  refine h1.trans ?_
  change (ci des pat a i r : ℂ) • _ ≤ (ci des pat a i r : ℂ) • _
  rw [Matrix.le_iff, ← smul_sub]
  refine Matrix.PosSemidef.smul ?_ (Complex.zero_le_real.2 (ci_nonneg des pat a i r))
  rw [add_sub_add_left_eq_sub, ← sub_smul, ← Complex.ofReal_sub]
  exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (sub_nonneg.2 hdiv))

omit [Fintype Ω] in
theorem Ji_dependsBefore (i : Fin L) (D : TC.Addr L) :
    Records.DependsBefore (Rec := fun _ : Fin L => SampleRec des) i (fun r => Ji ℛ des pat a i r D) := by
  intro r r' h
  simp only [Ji, Cu_dependsBefore des pat a i r r' h]

omit [Fintype Ω] in
theorem JiPlus_dependsBefore (i : Fin L) (D : TC.Addr L) :
    Records.DependsBefore (Rec := fun _ : Fin L => SampleRec des) i
      (fun r => JiPlus ℛ des pat a i r D) := by
  intro r r' h
  simp only [JiPlus, Cu_dependsBefore des pat a i r r' h]

theorem EstSample_dependsBefore (s t : Fin L) :
    Records.DependsBefore (Rec := fun _ : Fin L => SampleRec des) s
      (fun r => EstSample ℛ des pat a s t r) := by
  intro r r' h
  simp only [EstSample, Cv_dependsBefore des pat a s r r' h]

end SlotCorollaries

end RegTests

/-! ### Regime-2 transferred weights at box `B` (`[H7]` (6)–(10), `unequal.tex`, FL23, FL40) -/

section Transferred

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}

/-- **The regime-2 calibrated map `𝒰_t(M) = c_t C_t^u M_Y C_t^u`** at box `B` (`[H7]` (9),
`unequal.tex`), with transferred weight `C_t^u = transferWeight ℛ Y P θ` and operator normalizer
`c_t = transNormalizer ℛ Y P θ` (`LAppPermSpan`). -/
def transU (ℛ : TC.Regs Ω L k) (Y : TC.Addr L) (P : Finset (TC.Addr L)) (θ : ℝ)
    (M : CMatrix (TC.Dat k)) : Matrix Ω Ω ℂ :=
  transNormalizer ℛ Y P θ *
    (transferWeight ℛ Y P θ * ℛ.op1 Y M * transferWeight ℛ Y P θ)

/-- **The positive dominating transferred test `J_t⁺(D) = c_t C_t^u (Φ_{D Y} + I/N) C_t^u`**
matching `LAppPermSpan.transJ`. -/
def transJPlus (ℛ : TC.Regs Ω L k) (D Y : TC.Addr L) (P : Finset (TC.Addr L)) (θ : ℝ) :
    Matrix Ω Ω ℂ :=
  transNormalizer ℛ Y P θ *
    (transferWeight ℛ Y P θ * (ℛ.bellAt D Y + (4 ^ k : ℂ)⁻¹ • 1) * transferWeight ℛ Y P θ)

variable (ℛ : TC.Regs Ω L k)

/-- **`transferred_c_commute`** (`[H7]` (7), (9); FL23; `LCWeights.comm_c`): the operator
normalizer `c_t` commutes with `C_t^u`, `av_{u_t} C_t^u` and `av_{u_t}((C_t^u)²)`. -/
theorem transferred_c_commute {Y : TC.Addr L} {P : Finset (TC.Addr L)} (hY : Y ∉ P) (θ : ℝ) :
    Commute (transNormalizer ℛ Y P θ) (transferWeight ℛ Y P θ) ∧
      Commute (transNormalizer ℛ Y P θ) (ℛ.avAt Y (transferWeight ℛ Y P θ)) ∧
      Commute (transNormalizer ℛ Y P θ) (ℛ.avAt Y (transferWeight ℛ Y P θ ^ 2)) := by
  refine ⟨transNormalizer_commute_weight ℛ hY θ, ?_, ?_⟩
  · have h := (avAt_weight_commute_permSpan ℛ hY θ 1 (transNormalizer_mem ℛ hY θ)).symm
    simpa only [pow_one] using h
  · exact (avAt_weight_commute_permSpan ℛ hY θ 2 (transNormalizer_mem ℛ hY θ)).symm

/-- **Pauli twirl on one register `a`** (`[H7]` (1)):
`N⁻¹ ∑_P P_a X P_a = P_a · av_a X`, where `P_a = op1 a 1` is the presence projector of `a`. -/
theorem pauli_twirl_op1 (a : TC.Addr L) (X : Matrix Ω Ω ℂ) :
    (4 ^ k : ℂ)⁻¹ • ∑ Q : LC.PIdx k,
        ℛ.op1 a (LC.pauli Q) * X * ℛ.op1 a (LC.pauli Q) =
      ℛ.op1 a 1 * ℛ.avAt a X := by
  have hop1_exp : ∀ Q : LC.PIdx k,
      ℛ.op1 a (LC.pauli Q) =
        ∑ v : TC.Dat k, ∑ w : TC.Dat k,
          LC.pauli Q v w • ℛ.op1 a (Matrix.single v w 1) := by
    intro Q
    conv_lhs => rw [Matrix.matrix_eq_sum_single (LC.pauli Q)]
    rw [ℛ.op1_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ℛ.op1_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← ℛ.op1_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have hterm : ∀ Q : LC.PIdx k,
      ℛ.op1 a (LC.pauli Q) * X * ℛ.op1 a (LC.pauli Q) =
        ∑ v : TC.Dat k, ∑ w : TC.Dat k, ∑ v' : TC.Dat k, ∑ w' : TC.Dat k,
          (LC.pauli Q v w * LC.pauli Q v' w') •
            (ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single v' w' 1)) := by
    intro Q
    rw [hop1_exp Q, Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hLHS : ∑ Q : LC.PIdx k, ℛ.op1 a (LC.pauli Q) * X * ℛ.op1 a (LC.pauli Q) =
      (2 ^ k : ℂ) • ∑ v : TC.Dat k, ∑ w : TC.Dat k,
        ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1) := by
    simp_rw [hterm]
    rw [Finset.sum_comm]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
    rw [show ∑ v' : TC.Dat k, ∑ Q : LC.PIdx k, ∑ w' : TC.Dat k,
          (LC.pauli Q v w * LC.pauli Q v' w') •
            (ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single v' w' 1)) =
        ∑ v' : TC.Dat k, ∑ w' : TC.Dat k,
          (∑ Q : LC.PIdx k, LC.pauli Q v w * LC.pauli Q v' w') •
            (ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single v' w' 1)) from
      Finset.sum_congr rfl fun v' _ => by rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]]
    simp_rw [LC.pauli_complete]
    rw [Finset.sum_eq_single w]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro w' _ hw'
        rw [if_neg fun h => hw' h.1.symm, zero_smul]
      · intro h; exact absurd (Finset.mem_univ v) h
    · intro v' _ hv'
      exact Finset.sum_eq_zero fun w' _ => by
        rw [if_neg fun h => hv' h.2.symm, zero_smul]
    · intro h; exact absurd (Finset.mem_univ w) h
  have hRHS : ℛ.op1 a 1 * ℛ.avAt a X =
      (2 ^ k : ℂ)⁻¹ • ∑ v : TC.Dat k, ∑ w : TC.Dat k,
        ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single w v 1) := by
    rw [ℛ.avAt_apply, Matrix.mul_add, Matrix.mul_smul]
    have hQ : ℛ.op1 a 1 * ((1 - ℛ.op1 a 1) * X * (1 - ℛ.op1 a 1)) = 0 := by
      have h1 : ℛ.op1 a 1 * (1 - ℛ.op1 a 1) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← ℛ.op1_mul, Matrix.mul_one, sub_self]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.zero_mul, Matrix.zero_mul]
    rw [hQ, add_zero, Matrix.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← ℛ.op1_mul, Matrix.one_mul]
  rw [hLHS, hRHS, smul_smul]
  congr 1
  have h4 : (4 : ℂ) ^ k = (2 : ℂ) ^ k * (2 : ℂ) ^ k := by rw [← mul_pow]; norm_num
  have h2ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  rw [h4]
  field_simp [h2ne]

/-- Pauli twirl on register `a` without the identity:
`N⁻¹ ∑_{H ≠ I} H_a X H_a = P_a · av_a X - N⁻¹ P_a X P_a`. -/
theorem pauli_twirl_op1_erase (a : TC.Addr L) (X : Matrix Ω Ω ℂ) :
    (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        ℛ.op1 a (LC.pauli H) * X * ℛ.op1 a (LC.pauli H) =
      ℛ.op1 a 1 * ℛ.avAt a X - (4 ^ k : ℂ)⁻¹ • (ℛ.op1 a 1 * X * ℛ.op1 a 1) := by
  have h := pauli_twirl_op1 ℛ a X
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : LC.PIdx k)), LC.pauli_zero, smul_add] at h
  rw [← h, add_sub_cancel_left]

/-- The transferred weight commutes with the presence projector `op1 Y 1` of its center. -/
theorem transferWeight_commute_op1_one {Y : TC.Addr L} {P : Finset (TC.Addr L)} (hY : Y ∉ P)
    (θ : ℝ) : Commute (transferWeight ℛ Y P θ) (ℛ.op1 Y 1) :=
  weight_commute_permSpan ℛ hY θ (op1_one_mem_permSpan ℛ P Y)

/-- **Operator-level Pauli average of `transU`** (`[H7]` (9), `unequal.tex`):
`N⁻¹ ∑_{H ≠ I} 𝒰_t(Hᵀ) (Hᵀ)_Y = P_Y · c_t (C_t^u av_Y C_t^u - (C_t^u)² / N)`. -/
theorem sum_transU_mul_pauli {Y : TC.Addr L} {P : Finset (TC.Addr L)} (hY : Y ∉ P) (θ : ℝ) :
    (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        transU ℛ Y P θ (LC.pauli H)ᵀ * ℛ.op1 Y (LC.pauli H)ᵀ =
      ℛ.op1 Y 1 * (transNormalizer ℛ Y P θ *
        (transferWeight ℛ Y P θ * ℛ.avAt Y (transferWeight ℛ Y P θ) -
          (4 ^ k : ℂ)⁻¹ • transferWeight ℛ Y P θ ^ 2)) := by
  set c := transNormalizer ℛ Y P θ
  set C := transferWeight ℛ Y P θ
  have hterm : ∀ H : LC.PIdx k,
      transU ℛ Y P θ (LC.pauli H)ᵀ * ℛ.op1 Y (LC.pauli H)ᵀ =
        c * C * (ℛ.op1 Y (LC.pauli H) * C * ℛ.op1 Y (LC.pauli H)) := by
    intro H
    have hsign : ((-1 : ℂ) ^ LC.wt H.1 H.2) * ((-1 : ℂ) ^ LC.wt H.1 H.2) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    unfold transU
    rw [LC.pauli_transpose H, ℛ.op1_smul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsign, one_smul, Matrix.mul_assoc]
    rfl
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← Matrix.mul_smul, pauli_twirl_op1_erase ℛ Y C]
  have hcP : Commute c (ℛ.op1 Y 1) := transNormalizer_commute_op1 ℛ hY θ 1
  have hCP : Commute C (ℛ.op1 Y 1) := transferWeight_commute_op1_one ℛ hY θ
  have hPP : ℛ.op1 Y 1 * ℛ.op1 Y 1 = ℛ.op1 Y 1 := by rw [← ℛ.op1_mul, Matrix.one_mul]
  rw [Matrix.mul_sub, Matrix.mul_smul]
  have ht1 : c * C * (ℛ.op1 Y 1 * ℛ.avAt Y C) = ℛ.op1 Y 1 * (c * (C * ℛ.avAt Y C)) := by
    calc c * C * (ℛ.op1 Y 1 * ℛ.avAt Y C)
        = c * (C * ℛ.op1 Y 1) * ℛ.avAt Y C := by simp only [Matrix.mul_assoc]
      _ = (c * ℛ.op1 Y 1) * (C * ℛ.avAt Y C) := by rw [hCP.eq]; simp only [Matrix.mul_assoc]
      _ = ℛ.op1 Y 1 * (c * (C * ℛ.avAt Y C)) := by rw [hcP.eq]; simp only [Matrix.mul_assoc]
  have ht2 : c * C * (ℛ.op1 Y 1 * C * ℛ.op1 Y 1) = ℛ.op1 Y 1 * (c * C ^ 2) := by
    calc c * C * (ℛ.op1 Y 1 * C * ℛ.op1 Y 1)
        = c * (C * ℛ.op1 Y 1) * (C * ℛ.op1 Y 1) := by simp only [Matrix.mul_assoc]
      _ = c * (ℛ.op1 Y 1 * C) * (ℛ.op1 Y 1 * C) := by rw [hCP.eq]
      _ = (c * ℛ.op1 Y 1) * (C * ℛ.op1 Y 1) * C := by simp only [Matrix.mul_assoc]
      _ = (ℛ.op1 Y 1 * c) * (ℛ.op1 Y 1 * C) * C := by rw [hcP.eq, hCP.eq]
      _ = ℛ.op1 Y 1 * (c * ℛ.op1 Y 1) * (C * C) := by simp only [Matrix.mul_assoc]
      _ = (ℛ.op1 Y 1 * ℛ.op1 Y 1) * (c * C ^ 2) := by
          rw [hcP.eq, sq]; simp only [Matrix.mul_assoc]
      _ = ℛ.op1 Y 1 * (c * C ^ 2) := by rw [hPP]
  rw [ht1, ht2, ← Matrix.mul_smul, ← Matrix.mul_sub, ← Matrix.mul_smul, ← Matrix.mul_sub]

/-- **Calibration of `transU`** (`[H7]` (9), `unequal.tex`, `LCWeights.calib_u`):
`av_Y (N⁻¹ ∑_{H ≠ I} 𝒰_t(Hᵀ) (Hᵀ)_Y) = (1 - 1/N) P_Y` (equals `κ I` where `Y` is present). -/
theorem calib_transU {Y : TC.Addr L} {P : Finset (TC.Addr L)} {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hk : 2 ≤ k) (hY : Y ∉ P) (hP : θ * P.card ≤ 4 ^ k / 8) :
    ℛ.avAt Y ((4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        transU ℛ Y P θ (LC.pauli H)ᵀ * ℛ.op1 Y (LC.pauli H)ᵀ) =
      (1 - (4 ^ k : ℂ)⁻¹) • ℛ.op1 Y 1 := by
  have hPcomm : ∀ A, Commute (ℛ.op1 Y 1) (ℛ.op1 Y A) := fun A => by
    show ℛ.op1 Y 1 * ℛ.op1 Y A = ℛ.op1 Y A * ℛ.op1 Y 1
    rw [← ℛ.op1_mul, ← ℛ.op1_mul, Matrix.one_mul, Matrix.mul_one]
  rw [sum_transU_mul_pauli ℛ hY θ, ℛ.avAt_mul_left hPcomm,
    avAt_transNormalizer_calib ℛ hθ hθ1 hk hY hP, Matrix.mul_smul, Matrix.mul_one]

/-- **Pauli expansion of `transJ`** (`eq:calibration` at box `B`):
`transJ ℛ D Y P θ * op2 D Y 1 = N⁻¹ ∑_{H ≠ I} H_D 𝒰_t(Hᵀ)`. -/
theorem transJ_eq_pauli_sum {D Y : TC.Addr L} {P : Finset (TC.Addr L)}
    (hY : Y ∉ P) (hD : D ∉ P) (hDY : D ≠ Y) (θ : ℝ) :
    transJ ℛ D Y P θ * ℛ.op2 D Y 1 =
      (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        ℛ.op1 D (LC.pauli H) * transU ℛ Y P θ (LC.pauli H)ᵀ := by
  set c := transNormalizer ℛ Y P θ
  set C := transferWeight ℛ Y P θ
  have hDins : D ∉ insert Y P := by simp [hDY, hD]
  have hcD : ∀ A, Commute c (ℛ.op1 D A) :=
    commute_op1_of_mem_permSpan ℛ hD (transNormalizer_mem ℛ hY θ)
  have hCD : ∀ A, Commute C (ℛ.op1 D A) :=
    commute_op1_of_mem_permSpan ℛ hDins (pt_weight_mem ℛ hY θ)
  have hCY : Commute C (ℛ.op1 Y 1) := transferWeight_commute_op1_one ℛ hY θ
  have hCproj : Commute C (ℛ.op2 D Y 1) := by
    rw [ℛ.op2_one hDY]
    exact (hCD 1).mul_right hCY
  have hterm : ∀ H : LC.PIdx k,
      ℛ.op1 D (LC.pauli H) * transU ℛ Y P θ (LC.pauli H)ᵀ =
        c * (C * (ℛ.op1 D (LC.pauli H) * ℛ.op1 Y (LC.pauli H)ᵀ) * C) := by
    intro H
    unfold transU
    calc ℛ.op1 D (LC.pauli H) * (c * (C * ℛ.op1 Y (LC.pauli H)ᵀ * C))
        = (ℛ.op1 D (LC.pauli H) * c) * C * ℛ.op1 Y (LC.pauli H)ᵀ * C := by
          simp only [Matrix.mul_assoc]
      _ = c * (ℛ.op1 D (LC.pauli H) * C) * ℛ.op1 Y (LC.pauli H)ᵀ * C := by
          rw [(hcD _).symm.eq]; simp only [Matrix.mul_assoc]
      _ = c * (C * (ℛ.op1 D (LC.pauli H) * ℛ.op1 Y (LC.pauli H)ᵀ) * C) := by
          rw [(hCD _).symm.eq]; simp only [Matrix.mul_assoc]
  have hpauli : (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        ℛ.op1 D (LC.pauli H) * ℛ.op1 Y (LC.pauli H)ᵀ =
      ℛ.bellAt D Y - (4 ^ k : ℂ)⁻¹ • ℛ.op2 D Y 1 := by
    calc (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
            ℛ.op1 D (LC.pauli H) * ℛ.op1 Y (LC.pauli H)ᵀ
        = ℛ.op2 D Y ((4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
            LC.pauli H ⊗ₖ (LC.pauli H)ᵀ) := by
          rw [ℛ.op2_smul, ℛ.op2_sum]
          congr 1
          exact Finset.sum_congr rfl fun H _ => ℛ.op1_mul_op1 hDY _ _
      _ = ℛ.bellAt D Y - (4 ^ k : ℂ)⁻¹ • ℛ.op2 D Y 1 := by
          rw [← LC.bell_sub_eq_pauli_sum k, ℛ.op2_sub, ℛ.op2_smul, TC.Regs.bellAt]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Matrix.mul_smul, hpauli]
  rw [transJ]
  calc c * (C * (ℛ.bellAt D Y - (4 ^ k : ℂ)⁻¹ • 1) * C) * ℛ.op2 D Y 1
      = c * (C * (ℛ.bellAt D Y - (4 ^ k : ℂ)⁻¹ • 1) * (C * ℛ.op2 D Y 1)) := by
        simp only [Matrix.mul_assoc]
    _ = c * (C * ((ℛ.bellAt D Y - (4 ^ k : ℂ)⁻¹ • 1) * ℛ.op2 D Y 1) * C) := by
        rw [hCproj.eq]; simp only [Matrix.mul_assoc]
    _ = c * (C * (ℛ.bellAt D Y - (4 ^ k : ℂ)⁻¹ • ℛ.op2 D Y 1) * C) := by
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, TC.Regs.bellAt, ← ℛ.op2_mul hDY,
          Matrix.mul_one]

/-- Two-sided domination `±transJ ⪯ transJPlus`. -/
theorem transJ_pm_le {D Y : TC.Addr L} {P : Finset (TC.Addr L)} {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hk : 2 ≤ k) (hY : Y ∉ P) (hD : D ∉ P) (hDY : D ≠ Y)
    (hP : θ * P.card ≤ 4 ^ k / 8) :
    -transJPlus ℛ D Y P θ ≤ transJ ℛ D Y P θ ∧ transJ ℛ D Y P θ ≤ transJPlus ℛ D Y P θ := by
  set c := transNormalizer ℛ Y P θ
  set C := transferWeight ℛ Y P θ
  set Φ := ℛ.bellAt D Y
  have hc0 : 0 ≤ c := (transNormalizer_bounds ℛ hθ hθ1 hk hY hP).1
  have hCH : Cᴴ = C := (transferWeight_isHermitian ℛ hY θ).eq
  have hcommC : Commute c C := transNormalizer_commute_weight ℛ hY θ
  have hcommΦ : Commute c Φ := transNormalizer_commute_bellAt ℛ hY hD hDY θ
  constructor
  · rw [Matrix.le_iff, sub_neg_eq_add, transJ, transJPlus, ← Matrix.mul_add]
    have heq : C * (Φ - (4 ^ k : ℂ)⁻¹ • 1) * C + C * (Φ + (4 ^ k : ℂ)⁻¹ • 1) * C =
        Cᴴ * (((2 : ℝ) : ℂ) • Φ) * C := by
      rw [hCH, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2
      simp only [Complex.ofReal_ofNat, two_smul]
      abel
    rw [heq]
    have hM0 : 0 ≤ Cᴴ * (((2 : ℝ) : ℂ) • Φ) * C :=
      ((bellAt_posSemidef ℛ hDY).smul
        (Complex.zero_le_real.2 (by norm_num : (0 : ℝ) ≤ 2))).conjTranspose_mul_mul_same C |>.nonneg
    have hcomm : Commute c (Cᴴ * (((2 : ℝ) : ℂ) • Φ) * C) := by
      rw [hCH]
      exact (hcommC.mul_right (hcommΦ.smul_right _)).mul_right hcommC
    exact Matrix.nonneg_iff_posSemidef.1 (Commute.mul_nonneg hc0 hM0 hcomm)
  · rw [Matrix.le_iff, transJ, transJPlus, ← Matrix.mul_sub]
    have heq : C * (Φ + (4 ^ k : ℂ)⁻¹ • 1) * C - C * (Φ - (4 ^ k : ℂ)⁻¹ • 1) * C =
        Cᴴ * (((2 / (4 : ℝ) ^ k : ℝ) : ℂ) • 1) * C := by
      rw [hCH, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      have hsc : (4 ^ k : ℂ)⁻¹ + (4 ^ k : ℂ)⁻¹ = ((2 / (4 : ℝ) ^ k : ℝ) : ℂ) := by
        push_cast; ring
      calc Φ + (4 ^ k : ℂ)⁻¹ • 1 - (Φ - (4 ^ k : ℂ)⁻¹ • 1)
          = ((4 ^ k : ℂ)⁻¹ + (4 ^ k : ℂ)⁻¹) • (1 : Matrix Ω Ω ℂ) := by rw [add_smul]; abel
        _ = ((2 / (4 : ℝ) ^ k : ℝ) : ℂ) • 1 := by rw [hsc]
    rw [heq]
    have hM0 : 0 ≤ Cᴴ * (((2 / (4 : ℝ) ^ k : ℝ) : ℂ) • 1) * C :=
      (Matrix.PosSemidef.one.smul
        (Complex.zero_le_real.2 (by positivity : (0 : ℝ) ≤ 2 / (4 : ℝ) ^ k))).conjTranspose_mul_mul_same
          C |>.nonneg
    have hcomm : Commute c (Cᴴ * (((2 / (4 : ℝ) ^ k : ℝ) : ℂ) • 1) * C) := by
      rw [hCH]
      exact (hcommC.mul_right ((Commute.one_right c).smul_right _)).mul_right hcommC
    exact Matrix.nonneg_iff_posSemidef.1 (Commute.mul_nonneg hc0 hM0 hcomm)

/-- Boundedness of the regime-2 map `transU` at box `B`: `‖𝒰_t(M)‖ ≤ 2 (1 + θ)² ‖M‖`. -/
theorem norm_transU_le {Y : TC.Addr L} {P : Finset (TC.Addr L)} {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hk : 2 ≤ k) (hY : Y ∉ P) (hP : θ * P.card ≤ 4 ^ k / 8)
    (M : CMatrix (TC.Dat k)) :
    ‖transU ℛ Y P θ M‖ ≤ 2 * (1 + θ) ^ 2 * ‖M‖ := by
  have hc_bd := transNormalizer_bounds ℛ hθ hθ1 hk hY hP
  have hc : ‖transNormalizer ℛ Y P θ‖ ≤ 2 :=
    (TC.norm_le_norm_of_nonneg_of_le hc_bd.1 hc_bd.2).trans
      ((TC.norm_smul_one_le _).trans (by rw [Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]))
  have hC_bd := transfer_bounds ℛ hθ hY
  have hC : ‖transferWeight ℛ Y P θ‖ ≤ 1 + θ :=
    (TC.norm_le_norm_of_nonneg_of_le hC_bd.1 hC_bd.2).trans
      ((TC.norm_smul_one_le _).trans (by rw [Complex.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + θ)]))
  have hM : ‖ℛ.op1 Y M‖ ≤ ‖M‖ := LAppBellWordsAux.norm_op1_le ℛ Y M
  unfold transU
  calc ‖transNormalizer ℛ Y P θ * (transferWeight ℛ Y P θ * ℛ.op1 Y M * transferWeight ℛ Y P θ)‖
      ≤ ‖transNormalizer ℛ Y P θ‖ *
          ‖transferWeight ℛ Y P θ * ℛ.op1 Y M * transferWeight ℛ Y P θ‖ := norm_mul_le _ _
    _ ≤ ‖transNormalizer ℛ Y P θ‖ *
          (‖transferWeight ℛ Y P θ * ℛ.op1 Y M‖ * ‖transferWeight ℛ Y P θ‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ‖transNormalizer ℛ Y P θ‖ *
          (‖transferWeight ℛ Y P θ‖ * ‖ℛ.op1 Y M‖ * ‖transferWeight ℛ Y P θ‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ 2 * ((1 + θ) * ‖M‖ * (1 + θ)) := by
        gcongr
    _ = 2 * (1 + θ) ^ 2 * ‖M‖ := by ring

/-- **`sum_J_sq_le_transferred`** (`[H7]` (10), `unequal.tex`): for any list `𝒮 : Finset (Fin L)`
of (unsampled ordinary `B`) slots with `|𝒮| ≤ β N`,
`∑_{t ∈ 𝒮} J_t(R)² ⪯ (33 β / λ) I` with `J_t(R) = transJ ℛ .ref (.slotIn t) (priorRegs …) (λ/β)`.
Handles `L = 0` without `[NeZero L]`. -/
theorem sum_J_sq_le_transferred (𝒮 : Finset (Fin L)) {lam β : ℝ}
    (hlam : 0 < lam) (hlam8 : lam ≤ 1 / 8) (hβ : 1 ≤ β) (hk : 2 ≤ k)
    (hS : (𝒮.card : ℝ) ≤ β * 4 ^ k) :
    ∑ t ∈ 𝒮, transJ ℛ .ref (.slotIn t) (priorRegs 𝒮 TC.Addr.slotIn t) (lam / β) ^ 2 ≤
      ((33 * β / lam : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have h𝒮 : 𝒮 = ∅ := Finset.eq_empty_of_isEmpty 𝒮
    subst h𝒮
    rw [Finset.sum_empty, Matrix.le_iff, sub_zero]
    have hpos : 0 ≤ 33 * β / lam := by positivity
    exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 hpos)
  · haveI : NeZero L := ⟨Nat.pos_iff_ne_zero.1 hL⟩
    exact sum_J_sq_le ℛ (fun _ _ _ _ h => TC.Addr.slotIn.inj h) (fun _ _ => by simp)
      hlam hlam8 hβ hk hS

/-- `sum_J_sq_le_transferred` for a protocol with `P.CountLE HP.m HP.ℓ` and any subset `𝒮` of its
`B` slots (`|𝒮| ≤ P.countB ≤ HP.ℓ = HP.β N`). -/
theorem sum_J_sq_le_transferred_high {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] {P : TC.Protocol D In Out} {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) (hc : P.CountLE HP.m HP.ℓ) (ℛ : TC.Regs Ω P.L k)
    (𝒮 : Finset (Fin P.L)) (h𝒮 : ∀ t ∈ 𝒮, P.pattern t = true) (hlam8 : cs.lam ≤ 1 / 8)
    (hk : 2 ≤ k) :
    ∑ t ∈ 𝒮, transJ ℛ .ref (.slotIn t) (priorRegs 𝒮 TC.Addr.slotIn t) (cs.lam / HP.β) ^ 2 ≤
      ((33 * HP.β / cs.lam : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) := by
  refine sum_J_sq_le_transferred ℛ 𝒮 cs.lam_pos hlam8 HP.one_le_β hk ?_
  have hsub : 𝒮 ⊆ Finset.univ.filter fun j : Fin P.L => P.pattern j = true :=
    fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ t, h𝒮 t ht⟩
  have hcard : 𝒮.card ≤ HP.ℓ := (Finset.card_le_card hsub).trans hc.countB_le
  calc (𝒮.card : ℝ) ≤ (HP.ℓ : ℝ) := by exact_mod_cast hcard
    _ = HP.β * 4 ^ k := HP.hℓ

end Transferred

end

end Indefinite.LApp
