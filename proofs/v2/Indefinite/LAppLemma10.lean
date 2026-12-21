import Indefinite.LAppMarkScore
import Indefinite.LAppMarkW
import Indefinite.LAppDerivG
import Indefinite.LAppDerivUV
import Indefinite.LAppOutputNorms
import Indefinite.TCInterfaces

/-!
# Assembly of Lemma 10′ (`LAppLemma10`, `[H30]`)

Tier C module `LAppLemma10` (claim `[H30]` of the high range, Lemma 10′): constructs the concrete
regime-2 `LC.WeightData` (sampled weights at box `A`, transferred-inverse weights at box `B`,
finite weighted 3-design `Design.std (TC.Dat k)`), identifies its score `aStar` and variation
norms `normW`, `normSecond`, `normFirst` with the quantities bounded in `LAppMarkScore`,
`LAppMarkW`, `LAppOutputNorms`, `LAppDerivUV`, and `LAppDerivG`, and proves `lemma10'` and the
Wave-3 interface `lemma10TwoList : TC.Lemma10TwoList` (consumed by `TCRegimeHigh`,
`LAppSeparateLarge`, and `TCFinal`).

**Paper.**
* Appendix B (`sections/force.tex`, `sec:follow`, Lemma `lem:adaptive` / Lemma 10): for
  sufficiently large `n`, `b ≥ n`, and `ε ≤ c₀ b⁻³`, the weighted mark score is at least `p / 2`,
  the `W`-variation norm is `O(√(pb))`, and the `U`- and combined `(V, G)`-variation norms are
  `O(b^{3/2})`.
* Appendix E (`sections/sampling.tex`, `app:sampling`): Definition D.4 (`app:record`),
  `app:counts`, `app:mark`, `app:signed`, `app:reserve`, and `app:remaining`.
* Appendix F (`sections/unequal.tex`, "When the longer list supports sampling"): the two-list
  generalization with `m = bN` slots of box `A` (carrying the marks), `ℓ = βN` slots of box `B`
  (with transferred-inverse weights at strength `θ = λ / β`), `p = δ / (βb)`, error threshold
  `ε ≤ c₀ / (βb²)`, `W`-norm `O(√(pb))`, and `U`- and `(V, G)`-norms `O(b√β)`.

**Plan.**  Tier C outline Part 3.5 (`Lemma10TwoList`), Part 4 resolutions R16 and R28,
Part 5.8 (row `LAppLemma10`: imports `LAppMarkScore`, `LAppMarkW`, `LAppDerivG`,
`LAppOutputNorms`, `TCInterfaces`; contains `lemma10'` and `lemma10TwoList : Lemma10TwoList`);
lower-bound appendix outline claim `[H30]` (Part 1.D, Part 2.D) and §5.4 entry `LAppLemma10`.

## Names (plan → Lean)

| plan | here |
|---|---|
| constants `δ, λ, K, u, c₀, C` | `lemma10Consts`, `lemma10C0`, `lemma10C` |
| regime-2 `WeightData` (sampled at `A`, transferred at `B`) | `highCu`, `highC`, `highWeightData` |
| `lemma10'` (`[H30]`) | `lemma10'` |
| `Lemma10TwoList` proof | `lemma10TwoList` |

## Constants

* `lemma10Consts.δ = 10⁻⁷` (`≤ 1 / 2` and `≤ 1 / (3 · 1326²)`);
* `lemma10Consts.lam = 10⁻¹¹` (`≤ 1 / 1024`, `1 / 768`, `1 / 160`, `1 / 8`, and
  `108 · lam · (1 + 40) ≤ 1 / (3 · 1326²)`);
* `lemma10Consts.K = 40` (matches `LAppGoodSamples.bad_mass_le_exp_countLE`, giving exponential
  tail `10 exp(-(5 / 2) b) ≤ 10 b³ exp(-(5 / 2) b)`);
* `lemma10Consts.u = 1020` (positive placeholder; unused by the imported bounds);
* `lemma10C0 = δ / 3000` (matches `LAppMarkScore.weighted_score_ge`);
* `lemma10C = 2 · 10¹⁶ / lam²` (covers `2600 / lam`, `16 · 10⁸ / √lam + 10¹⁴ / lam`, and
  `2 · 10⁸ / lam + 10¹⁶ / lam²`);
* `n₀ = max n_mark 4` (so `n₀ ≤ 2^k` ensures both `weighted_score_ge` and `hk : 2 ≤ k`).

## Proof routes

* `LAppLemma10Aux.uSupp_inv`: if `X ∈ LC.uSuppSubalgebra L k mask`, then `X⁻¹` is also in it
  (`0` when singular, and a polynomial in `X` by Cayley–Hamilton `Matrix.aeval_self_charpoly`
  when `IsUnit X.det`); combined with `uSupp_ptAt_slotIn` and `uSupp_avAt_slotIn`, this gives
  `uSupp_transferWeight` and `uSupp_transNormalizer` (since `permSpan` includes `op1 c 1` for all
  `c : TC.Addr L`, we prove `USupp` directly from `bellAt`, `inv`, `ptAt`, and `avAt`).
* `LAppLemma10Aux.highWeightData_calib_u`: split on `P.pattern i`.
  * At `A` (`false`): `highC` is scalar `(ci : ℂ) • 1` and `highCu` is `op1 (.slotIn i) Cu`, so
    the argument is `op1 (.slotIn i) (calibU Cu (pauli H)ᵀ * (pauli H)ᵀ)`; apply
    `LC.wtAvAt_op1` and `LAppCalibrationA.calibU_calib` (`Cu_posDef`).
  * At `B` (`true`): `wtAvAt` equals `TC.Regs.avAt` (`TC.Regs.avAt_apply`); the summand is
    `transU … (pauli H)ᵀ * op1 (.slotIn i) (pauli H)ᵀ`; apply `LAppCalibration.calib_transU`
    using `slotIn_notMem_priorRegsB` and `priorRegsB_mul_le`.
* `LAppLemma10Aux.lift_transNormalizer`, `lift_transferWeight`, `highWeightData_Jout_B_eq`:
  `fun X => LC.lift P (LC.envToRefEnv X)` is a unital `ℂ`-algebra homomorphism preserving
  `op1 (.slotIn j)`, `bellAt (.slotIn j₁) (.slotIn j₂)`, `avAt (.slotIn t)`, and `ptAt (.slotIn t)`,
  hence preserves the invertible resolvent `(1 + θ • Ssum)⁻¹`, `transferWeight`, `transDenom`
  (`half_le_transDenom`), and `transNormalizer`; then `transferWeight_commute_op1_one` and
  `commute_op1_of_mem_permSpan` move `op2 .out (.slotIn t) 1` to the right.
* `highWeightData_MW_eq`, `highWeightData_aStar_eq`, `highWeightData_DW_eq`,
  `highWeightData_DU_eq`, `highWeightData_DVG_eq`: unfold definitions and rewrite `W.Jref`,
  `W.Jout`, `W.Ui`, `W.Ds`, `W.Est`, `W.oEnv`, `wtMarkSignEnv`, `wtOrdSignEnv`, `W.sampOut`,
  `W.sampRefEnv` (noting `W.Rs s r = LApp.Rv des P.pattern HP.a s r` since `(Cv ...).IsHermitian`).
* `highWeightData_Mfirst_mulVec_eq`, `highWeightData_Msecond_mulVec_eq`: commute
  `outRefOp (wtCorrOut … ⊗ₖ 1)ᴴ` past `devOut r` and the ordinary projectors, apply
  `LAppCounts.ordSideOp_mulVec_recFinal_eq` at `s` and `t`, and match `W.Jref`, `W.Jout`, `W.Est`
  with `Ji`, `transJOut`, `EstSample` (dropping `r s ≠ none` or `r t ≠ none` terms where `oEnv = 0`).
* `lemma10'`: take `n₀ := max n_mark 4` from `LAppMarkScore.weighted_score_ge` (with `K_g = 40`,
  `C_bad = 10`, `c_bad = 5 / 2`, `c₀ = lemma10C0`), `des := Design.std (TC.Dat k)`,
  `W := highWeightData P S HP hk … hc des`; assemble:
  * `HP.p / 2 ≤ W.aStar` from `highWeightData_aStar_eq`, `weighted_score_ge`,
    `badSampleMass_eq_toOuterMeasure`, `bad_mass_le_exp_countLE` (`K = 40`), and `1 ≤ HP.b ^ 3`;
  * `W.normW ≤ lemma10C * √(HP.p * HP.b)` from `highWeightData_MW_eq`, `highWeightData_DW_eq`,
    `normW_le_of_unitary`, and `wtCorrOut_unitary`;
  * `W.normSecond ≤ lemma10C * (HP.b * √HP.β)` from `highWeightData_Msecond_mulVec_eq`,
    `highWeightData_DU_eq`, `output_second_le_L2_of_unitary`, `derivU_le`, `1 ≤ √HP.β`;
  * `W.normFirst ≤ lemma10C * (HP.b * √HP.β)` from `highWeightData_Mfirst_mulVec_eq`,
    `highWeightData_DVG_eq`, `output_first_le_L2_of_unitary`, `derivVG_le`, `0 < lam ≤ 1`,
    `1 ≤ √HP.β`.

Private helpers go in the namespace `Indefinite.LApp.LAppLemma10Aux`.
-/

set_option autoImplicit false

open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp

noncomputable section

/-! ### High-range constants for Lemma 10′ -/

section Constants

/-- Fixed absolute constants for Lemma 10′ (`δ = 10⁻⁷`, `λ = 10⁻¹¹`, `K = 40`, `u = 1020`). -/
def lemma10Consts : TC.HighConsts where
  δ := 1 / (10 : ℝ) ^ 7
  lam := 1 / (10 : ℝ) ^ 11
  K := 40
  u := 1020
  δ_pos := by norm_num
  δ_le_half := by norm_num
  lam_pos := by norm_num
  K_pos := by norm_num
  u_pos := by norm_num

/-- Error threshold constant `c₀ = δ / 3000` for Lemma 10′. -/
def lemma10C0 : ℝ := lemma10Consts.δ / 3000

/-- Norm constant `C = 2 · 10¹⁶ / λ²` for Lemma 10′ (covers `W`, `U`, and `(V, G)` variations). -/
def lemma10C : ℝ := 2 * (10 : ℝ) ^ 16 / lemma10Consts.lam ^ 2

theorem lemma10C0_pos : 0 < lemma10C0 := by
  unfold lemma10C0 lemma10Consts; norm_num

theorem lemma10C_pos : 0 < lemma10C := by
  unfold lemma10C lemma10Consts; norm_num

theorem lemma10Consts_lam_le_1024 : lemma10Consts.lam ≤ 1 / 1024 := by
  unfold lemma10Consts; norm_num

theorem lemma10Consts_lam_le_768 : lemma10Consts.lam ≤ 1 / 768 := by
  unfold lemma10Consts; norm_num

theorem lemma10Consts_lam_le_160 : lemma10Consts.lam ≤ 1 / 160 := by
  unfold lemma10Consts; norm_num

theorem lemma10Consts_lam_le_8 : lemma10Consts.lam ≤ 1 / 8 := by
  unfold lemma10Consts; norm_num

theorem lemma10Consts_lam_markScore :
    108 * lemma10Consts.lam * (1 + (40 : ℝ)) ≤ 1 / (3 * (1326 : ℝ) ^ 2) := by
  unfold lemma10Consts; norm_num

theorem lemma10Consts_δ_markScore : lemma10Consts.δ ≤ 1 / (3 * (1326 : ℝ) ^ 2) := by
  unfold lemma10Consts; norm_num

end Constants

/-! ### Auxiliary lemmas for `highWeightData` and `lemma10'` -/

namespace LAppLemma10Aux

section Helpers

variable {k D : ℕ}

/-- Cardinality bound `(cs.lam / HP.β) * |priorRegsB| ≤ 4^k / 8` under `CountLE HP.m HP.ℓ` and
`cs.lam ≤ 1 / 8`. -/
theorem priorRegsB_mul_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hc : P.CountLE HP.m HP.ℓ)
    (hlam8 : cs.lam ≤ 1 / 8) (des : Design (TC.Dat k)) (r : SampleSeq P.L des) (i : Fin P.L) :
    (cs.lam / HP.β) * ((priorRegsB P des r i).card : ℝ) ≤ (4 : ℝ) ^ k / 8 := by
  have hcard : ((priorRegsB P des r i).card : ℝ) ≤ HP.β * (4 : ℝ) ^ k := by
    calc ((priorRegsB P des r i).card : ℝ)
        ≤ (P.countB : ℝ) := by exact_mod_cast priorRegsB_card_le P des r i
      _ ≤ (HP.ℓ : ℝ) := by exact_mod_cast hc.countB_le
      _ = HP.β * (4 : ℝ) ^ k := HP.hℓ
  calc (cs.lam / HP.β) * ((priorRegsB P des r i).card : ℝ)
      ≤ (cs.lam / HP.β) * (HP.β * (4 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hcard (div_nonneg cs.lam_pos.le HP.β_pos.le)
    _ = cs.lam * (4 : ℝ) ^ k := by field_simp [HP.β_pos.ne']
    _ ≤ (1 / 8 : ℝ) * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_right hlam8 (by positivity)
    _ = (4 : ℝ) ^ k / 8 := by ring

/-- `LC.USupp mask` is closed under matrix inversion (`0` when singular; a polynomial in `X` via
Cayley–Hamilton when `IsUnit X.det`). -/
theorem uSupp_inv {L : ℕ} {mask : Fin L → Bool} {X : CMatrix (LC.Env2 L k)} (hX : LC.USupp mask X) :
    LC.USupp mask X⁻¹ :=
  nonsing_inv_mem_subalgebra (LC.uSuppSubalgebra L k mask) hX

/-- `ptAt (.slotIn i)` preserves `LC.USupp mask` whenever `mask i = true`. -/
theorem uSupp_ptAt_slotIn {L : ℕ} {mask : Fin L → Bool} {i : Fin L} (hi : mask i = true)
    {X : CMatrix (LC.Env2 L k)} (hX : LC.USupp mask X) :
    LC.USupp mask ((LC.wtEnvRegs L k).ptAt (.slotIn i) X) := by
  rw [TC.Regs.ptAt_apply]
  exact (LC.USupp.sum _ fun v _ => LC.USupp.sum _ fun w _ =>
    ((LC.uSupp_op1_slotIn hi _).mul hX).mul (LC.uSupp_op1_slotIn hi _)).add
    ((((LC.uSupp_one mask).sub (LC.uSupp_op1_slotIn hi 1)).mul hX).mul
      ((LC.uSupp_one mask).sub (LC.uSupp_op1_slotIn hi 1)))

/-- `avAt (.slotIn i)` preserves `LC.USupp mask` whenever `mask i = true`. -/
theorem uSupp_avAt_slotIn {L : ℕ} {mask : Fin L → Bool} {i : Fin L} (hi : mask i = true)
    {X : CMatrix (LC.Env2 L k)} (hX : LC.USupp mask X) :
    LC.USupp mask ((LC.wtEnvRegs L k).avAt (.slotIn i) X) := by
  rw [TC.Regs.avAt_apply]
  exact ((LC.USupp.sum _ fun v _ => LC.USupp.sum _ fun w _ =>
    ((LC.uSupp_op1_slotIn hi _).mul hX).mul (LC.uSupp_op1_slotIn hi _)).smul _).add
    ((((LC.uSupp_one mask).sub (LC.uSupp_op1_slotIn hi 1)).mul hX).mul
      ((LC.uSupp_one mask).sub (LC.uSupp_op1_slotIn hi 1)))

/-- `transferWeight` at center `.slotIn i` and partners `W` lies in `LC.USupp mask` when `i` and
all registers in `W` are `.slotIn j` with `mask j = true` and `.slotIn i ∉ W`. -/
theorem uSupp_transferWeight {L : ℕ} {mask : Fin L → Bool} {i : Fin L} {W : Finset (TC.Addr L)}
    (hi : mask i = true) (hnot : TC.Addr.slotIn i ∉ W)
    (hW : ∀ a ∈ W, ∃ j : Fin L, a = .slotIn j ∧ mask j = true) (θ : ℝ) :
    LC.USupp mask (transferWeight (LC.wtEnvRegs L k) (.slotIn i) W θ) := by
  unfold transferWeight bellResolvent Ssum
  refine uSupp_ptAt_slotIn hi (uSupp_inv ((LC.uSupp_one mask).add ((LC.USupp.sum W ?_).smul _)))
  intro a ha
  obtain ⟨j, rfl, hj⟩ := hW a ha
  have hij : i ≠ j := fun h => hnot (h ▸ ha)
  rw [TC.Regs.bellAt]
  exact LC.uSupp_op2_slotIn hij hi hj _

/-- `transNormalizer` at center `.slotIn i` and partners `W` lies in `LC.USupp mask` when `i` and
all registers in `W` are `.slotIn j` with `mask j = true` and `.slotIn i ∉ W`. -/
theorem uSupp_transNormalizer {L : ℕ} {mask : Fin L → Bool} {i : Fin L} {W : Finset (TC.Addr L)}
    (hi : mask i = true) (hnot : TC.Addr.slotIn i ∉ W)
    (hW : ∀ a ∈ W, ∃ j : Fin L, a = .slotIn j ∧ mask j = true) (θ : ℝ) :
    LC.USupp mask (transNormalizer (LC.wtEnvRegs L k) (.slotIn i) W θ) := by
  have hC := uSupp_transferWeight (k := k) hi hnot hW θ
  unfold transNormalizer transDenom
  rw [sq, sq]
  exact (uSupp_inv (((uSupp_avAt_slotIn hi hC).mul (uSupp_avAt_slotIn hi hC)).sub
    ((uSupp_avAt_slotIn hi (hC.mul hC)).smul _))).smul _

/-- For every `i : Fin P.L` and record `r`, every register in `insert (.slotIn i) (priorRegsB …)`
is an input register of box `B` at a slot `j ≤ i`. -/
theorem priorRegsB_insert_mask (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (r : SampleSeq P.L des) {i : Fin P.L} (hi : P.pattern i = true) :
    ∀ a ∈ insert (TC.Addr.slotIn i) (priorRegsB P des r i),
      ∃ j : Fin P.L, a = .slotIn j ∧ (j : ℕ) ≤ i ∧ P.pattern j = P.pattern i := by
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | hmem
  · exact ⟨i, rfl, le_rfl, rfl⟩
  · rw [priorRegsB, mem_priorRegs] at hmem
    obtain ⟨j, hj, hlt, rfl⟩ := hmem
    have hjB : P.pattern j = true := (Finset.mem_filter.mp hj).2.1
    exact ⟨j, rfl, le_of_lt hlt, hjB.trans hi.symm⟩

/-- `regKraus des x` preserves non-ordinary labels for `x ≠ none` (it vanishes off ordinary
labels). -/
theorem regKraus_ord_only (des : Design (TC.Dat k)) {x : SampleRec des} (hx : x ≠ none) :
    LC.wtOrdProjReg k * regKraus des x * LC.wtOrdProjReg k = regKraus des x := by
  cases x with
  | none => exact absurd rfl hx
  | some p =>
    rcases p with ⟨ku, kv⟩
    ext c' c
    change (ordProj k * regKraus des (some (ku, kv)) * ordProj k) c' c =
      regKraus des (some (ku, kv)) c' c
    rw [ordProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [regKraus, Matrix.of_apply]
    cases h1 : ordPart c' <;> cases h2 : ordPart c <;> simp

/-- `wtOrdProjReg` matches `ordProj` definitionally. -/
theorem wtOrdProjReg_eq_ordProj : LC.wtOrdProjReg k = ordProj k := rfl

private theorem wtRot_mul_wtRot (S : TC.Sectors k D) (x : TC.Path)
    (R R' : Fin 2 → CMatrix (TC.Dat k)) :
    LC.wtRot S x R * LC.wtRot S x R' = LC.wtRot S x (fun h => R h * R' h) := by
  simp only [LC.wtRot, Fin.sum_univ_two, add_mul, mul_add, TC.Sectors.coreOp_mul_coreOp,
    Matrix.single_mul_single_same, mul_one]
  rw [Matrix.single_mul_single_of_ne (1 : ℂ) (0 : Fin 2) 0 1 (by decide),
    Matrix.single_mul_single_of_ne (1 : ℂ) (1 : Fin 2) 1 0 (by decide)]
  simp only [TC.Sectors.coreOp_zero_mid, add_zero, zero_add]

private theorem wtRot_mul_wtRot_of_ne (S : TC.Sectors k D) {x y : TC.Path}
    (hxy : x ≠ y) (R R' : Fin 2 → CMatrix (TC.Dat k)) :
    LC.wtRot S x R * LC.wtRot S y R' = 0 := by
  simp only [LC.wtRot, Finset.sum_mul, Finset.mul_sum, TC.Sectors.coreOp_mul_coreOp]
  refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun h' _ => ?_
  rw [Matrix.single_mul_single_of_ne (1 : ℂ) x x y hxy, TC.Sectors.coreOp_zero_left]

private theorem conjTranspose_wtRot (S : TC.Sectors k D) (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) :
    (LC.wtRot S x R)ᴴ = LC.wtRot S x (fun h => (R h)ᴴ) := by
  simp only [LC.wtRot, Matrix.conjTranspose_sum, TC.Sectors.conjTranspose_coreOp,
    Matrix.conjTranspose_single, star_one]

private theorem single_zero_add_single_one :
    (Matrix.single (0 : Fin 2) 0 (1 : ℂ) : CMatrix (Fin 2)) + Matrix.single 1 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem wtRot_one (S : TC.Sectors k D) (x : TC.Path) :
    LC.wtRot S x (fun _ => 1) = S.pathProj x := by
  simp only [LC.wtRot, Fin.sum_univ_two, ← TC.Sectors.coreOp_add_mid, single_zero_add_single_one,
    TC.Sectors.pathProj]

private theorem pathProj_mul_wtRot_self (S : TC.Sectors k D) (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) : S.pathProj x * LC.wtRot S x R = LC.wtRot S x R := by
  rw [← wtRot_one S x, wtRot_mul_wtRot]; simp only [Matrix.one_mul]

private theorem wtRot_mul_pathProj_of_ne (S : TC.Sectors k D) {x y : TC.Path}
    (hxy : x ≠ y) (R : Fin 2 → CMatrix (TC.Dat k)) : LC.wtRot S x R * S.pathProj y = 0 := by
  rw [← wtRot_one S y]; exact wtRot_mul_wtRot_of_ne S hxy R _

private theorem pathProj_mul_wtRot_of_ne (S : TC.Sectors k D) {x y : TC.Path}
    (hxy : x ≠ y) (R : Fin 2 → CMatrix (TC.Dat k)) : S.pathProj x * LC.wtRot S y R = 0 := by
  rw [← wtRot_one S x]; exact wtRot_mul_wtRot_of_ne S hxy _ R

private theorem wtRot_mul_unusedProj (S : TC.Sectors k D) (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) : LC.wtRot S x R * S.unusedProj = 0 := by
  simp only [LC.wtRot, Finset.sum_mul, TC.Sectors.coreOp_mul_unusedProj, Finset.sum_const_zero]

private theorem unusedProj_mul_wtRot (S : TC.Sectors k D) (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) : S.unusedProj * LC.wtRot S x R = 0 := by
  simp only [LC.wtRot, Finset.mul_sum, TC.Sectors.unusedProj_mul_coreOp, Finset.sum_const_zero]

/-- `LC.wtCorrOut S π θ` is unitary on `Fin 2 × Fin D`. -/
theorem wtCorrOut_unitary (S : TC.Sectors k D) (π : Bool) (θ : LC.Theta2 k) :
    (LC.wtCorrOut S π θ)ᴴ * LC.wtCorrOut S π θ = 1 := by
  have hT : (LC.wtCorrTarget S π θ)ᴴ * LC.wtCorrTarget S π θ = 1 := by
    cases π with
    | false =>
      have hrest : (1 : CMatrix (Fin D)) - S.pathProj .zero - S.pathProj .bot =
          S.pathProj .one + S.unusedProj := by
        have hc := S.pathProj_three_add_unusedProj
        rw [← hc]; abel
      have hTeq : LC.wtCorrTarget S false θ =
          LC.wtRot S .zero (LC.gate2 θ.V) + LC.wtRot S .bot (LC.gate2 θ.W) +
            S.pathProj .one + S.unusedProj := by
        simp only [LC.wtCorrTarget, hrest, add_assoc]
      rw [hTeq]
      simp only [Matrix.conjTranspose_add, conjTranspose_wtRot,
        TC.Sectors.conjTranspose_pathProj, TC.Sectors.conjTranspose_unusedProj,
        add_mul, mul_add, wtRot_mul_wtRot,
        wtRot_mul_wtRot_of_ne S (show TC.Path.zero ≠ .bot by decide),
        wtRot_mul_wtRot_of_ne S (show TC.Path.bot ≠ .zero by decide),
        wtRot_mul_pathProj_of_ne S (show TC.Path.zero ≠ .one by decide),
        wtRot_mul_pathProj_of_ne S (show TC.Path.bot ≠ .one by decide),
        pathProj_mul_wtRot_of_ne S (show TC.Path.one ≠ .zero by decide),
        pathProj_mul_wtRot_of_ne S (show TC.Path.one ≠ .bot by decide),
        wtRot_mul_unusedProj, unusedProj_mul_wtRot,
        TC.Sectors.pathProj_mul_pathProj_self, TC.Sectors.pathProj_mul_unusedProj,
        TC.Sectors.unusedProj_mul_pathProj, TC.Sectors.unusedProj_mul_unusedProj,
        LC.conjTranspose_gate2_mul, wtRot_one, add_zero, zero_add]
      have hc := S.pathProj_three_add_unusedProj
      rw [← hc]; abel
    | true =>
      have hrest : (1 : CMatrix (Fin D)) - S.pathProj .zero =
          S.pathProj .one + S.pathProj .bot + S.unusedProj := by
        have hc := S.pathProj_three_add_unusedProj
        rw [← hc]; abel
      have hTeq : LC.wtCorrTarget S true θ =
          LC.wtRot S .zero (LC.gate2 θ.U) + S.pathProj .one + S.pathProj .bot + S.unusedProj := by
        simp only [LC.wtCorrTarget, hrest, add_assoc]
      rw [hTeq]
      simp only [Matrix.conjTranspose_add, conjTranspose_wtRot,
        TC.Sectors.conjTranspose_pathProj, TC.Sectors.conjTranspose_unusedProj,
        add_mul, mul_add, wtRot_mul_wtRot,
        wtRot_mul_pathProj_of_ne S (show TC.Path.zero ≠ .one by decide),
        wtRot_mul_pathProj_of_ne S (show TC.Path.zero ≠ .bot by decide),
        pathProj_mul_wtRot_of_ne S (show TC.Path.one ≠ .zero by decide),
        pathProj_mul_wtRot_of_ne S (show TC.Path.bot ≠ .zero by decide),
        TC.Sectors.pathProj_mul_pathProj_of_ne S (show TC.Path.one ≠ .bot by decide),
        TC.Sectors.pathProj_mul_pathProj_of_ne S (show TC.Path.bot ≠ .one by decide),
        wtRot_mul_unusedProj, unusedProj_mul_wtRot,
        TC.Sectors.pathProj_mul_pathProj_self, TC.Sectors.pathProj_mul_unusedProj,
        TC.Sectors.unusedProj_mul_pathProj, TC.Sectors.unusedProj_mul_unusedProj,
        LC.conjTranspose_gate2_mul, wtRot_one, add_zero, zero_add]
      have hc := S.pathProj_three_add_unusedProj
      rw [← hc]
  set c := LC.orderCtrl π
  set P : CMatrix (Fin 2) := Matrix.single c c 1
  have hPh : Pᴴ = P := by simp [P, Matrix.conjTranspose_single]
  have hPP : P * P = P := by simp [P, Matrix.single_mul_single_same]
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPP, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPP, sub_self]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, one_mul, hPQ, sub_zero]
  have hQh : (1 - P)ᴴ = 1 - P := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  rw [LC.wtCorrOut, LC.wtAtCtrl, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, hPh, hQh, Matrix.conjTranspose_one,
    add_mul, mul_add, mul_add,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hPP, hPQ, hQP, hQQ, hT, Matrix.mul_one, Matrix.one_mul,
    Matrix.zero_kronecker, Matrix.zero_kronecker, add_zero, zero_add,
    Matrix.mul_one, ← Matrix.add_kronecker, add_sub_cancel, Matrix.one_kronecker_one]

/-- The Hermitian projector `LC.wtCtrlPathProj S c` is a contraction (`‖·‖ ≤ 1`). -/
theorem norm_wtCtrlPathProj_le (S : TC.Sectors k D) (c : Fin 2) :
    ‖LC.wtCtrlPathProj S c‖ ≤ 1 := by
  set P := LC.wtCtrlPathProj S c
  have hH : Pᴴ = P := by
    show (LC.wtCtrlPathProj S c)ᴴ = LC.wtCtrlPathProj S c
    simp [LC.wtCtrlPathProj, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_single]
  have hI : P * P = P := by
    simp [P, LC.wtCtrlPathProj, ← Matrix.mul_kronecker_mul]
  have h0 : 0 ≤ P := by
    rw [Matrix.nonneg_iff_posSemidef]
    have : P = Pᴴ * P := by rw [hH, hI]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self P
  have h1 : P ≤ (1 : CMatrix ((Fin 2 × Fin D) × LC.Ref k)) := by
    rw [Matrix.le_iff]
    have : 1 - P = (1 - P)ᴴ * (1 - P) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH, sub_mul, one_mul, mul_sub,
        mul_one, hI, sub_self, sub_zero]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  exact (TC.norm_le_norm_of_nonneg_of_le h0 h1).trans TC.norm_one_le

/-- On `ctrlBotOut S`, `LC.wtCorr S false θ` agrees with `LC.markCorr S θ` (both apply
`LC.gate2 θ.W` on path `⊥` at control `0`). -/
theorem ctrlBotOut_mul_wtCorr_conjTranspose (S : TC.Sectors k D) (θ : LC.Theta2 k) :
    ctrlBotOut S * (LC.wtCorr S false θ)ᴴ = ctrlBotOut S * (LC.markCorr S θ)ᴴ := by
  have hrest : S.pathProj .bot * ((1 : CMatrix (Fin D)) - S.pathProj .zero - S.pathProj .bot) = 0 := by
    rw [mul_sub, mul_sub, mul_one,
      S.pathProj_mul_pathProj_of_ne (by decide), S.pathProj_mul_pathProj_self, sub_zero, sub_self]
  have hbotL : S.pathProj .bot * (LC.wtCorrTarget S false θ)ᴴ =
      S.pathProj .bot * (LC.markRot S θ)ᴴ := by
    simp only [LC.wtCorrTarget, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, S.conjTranspose_pathProj, conjTranspose_wtRot, mul_add,
      pathProj_mul_wtRot_of_ne S (show TC.Path.bot ≠ .zero by decide), hrest, zero_add, add_zero]
    rw [LC.markRot, Matrix.conjTranspose_sum]
    simp only [TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, star_one]
    rfl
  have hbotR : S.pathProj .bot * (LC.markRot S θ + (1 - S.pathProj .bot))ᴴ =
      S.pathProj .bot * (LC.markRot S θ)ᴴ := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      S.conjTranspose_pathProj, mul_add, mul_sub, mul_one, S.pathProj_mul_pathProj_self,
      sub_self, add_zero]
  have h01 : (Matrix.single (0 : Fin 2) 0 (1 : ℂ) : CMatrix (Fin 2)) * Matrix.single 1 1 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [ctrlBotOut, LC.wtCorr, LC.wtCorrOut, LC.wtAtCtrl, LC.orderCtrl, LC.markCorr]
  simp only [Bool.false_eq_true, ↓reduceIte, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_single, star_one, ← Matrix.mul_kronecker_mul,
    mul_add, Matrix.single_mul_single_same, h01,
    mul_sub, mul_one, S.conjTranspose_pathProj, S.pathProj_mul_pathProj_self,
    sub_self, Matrix.zero_kronecker, add_zero, hbotL]

/-- Positive definiteness of `LApp.Cv` implies `(Cv …).trace ≠ 0`. -/
theorem Cv_trace_ne_zero {L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (s : Fin L) (r : SampleSeq L des) : (Cv des pat a s r).trace ≠ 0 := by
  have hpos := re_avg_pos (Cv_posDef des pat a s r)
  rw [avg_bits_eq] at hpos
  intro hzero
  simp [hzero] at hpos

/-- For positive definite `C`, `(2^k / Tr C) • C = normWeight C`. -/
theorem Rs_eq_normWeight {C : CMatrix (TC.Dat k)} (hC : C.PosDef) :
    ((2 ^ k : ℂ) / C.trace) • C = normWeight C := by
  have htr : C.trace / (2 ^ k : ℂ) = ((avg C).re : ℂ) := by
    rw [← avg_bits_eq]
    exact (ofReal_re_avg hC.isHermitian).symm
  unfold normWeight
  congr 1
  rw [← htr, inv_div]

/-! ### Lifting `envToRefEnv` and `LC.lift` through `transferWeight` / `transNormalizer` -/

private theorem envToRefEnv_inv {L : ℕ} (X : CMatrix (LC.Env2 L k)) :
    LC.envToRefEnv X⁻¹ = (LC.envToRefEnv X)⁻¹ := by
  have hne : Nonempty (LC.Ref k) := ⟨(0, 0, 0)⟩
  by_cases hdet : IsUnit X.det
  · have hmul : LC.envToRefEnv X * LC.envToRefEnv X⁻¹ = 1 := by
      rw [← LC.envToRefEnv_mul, Matrix.mul_nonsing_inv X hdet, LC.envToRefEnv_one]
    exact (Matrix.inv_eq_right_inv hmul).symm
  · have hdet' : ¬ IsUnit (LC.envToRefEnv X).det := by
      rw [LC.envToRefEnv, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul]
      intro hu
      exact hdet (isUnit_of_mul_isUnit_right (by
        have hpos : 0 < Fintype.card (LC.Ref k) := Fintype.card_pos_iff.2 hne
        rw [show Fintype.card (LC.Ref k) = (Fintype.card (LC.Ref k) - 1) + 1 by omega,
          pow_succ] at hu
        exact hu))
    rw [Matrix.nonsing_inv_apply_not_isUnit X hdet,
      Matrix.nonsing_inv_apply_not_isUnit (LC.envToRefEnv X) hdet']
    simp [LC.envToRefEnv]

private theorem envToRefEnv_op1_slot {L : ℕ} {a : TC.Addr L}
    (ha : ∃ s : Fin L, a = .slotIn s ∨ a = .slotOut s) (A : CMatrix (TC.Dat k)) :
    LC.envToRefEnv ((LC.wtEnvRegs L k).op1 a A) = (LC.wtRefEnvRegs L k).op1 a A := by
  obtain ⟨s, rfl | rfl⟩ := ha
  · exact (LC.wtRefEnvRegs_op1_slotIn s A).symm
  · exact (LC.wtRefEnvRegs_op1_slotOut s A).symm

private theorem envToRefEnv_op2_slot {L : ℕ} {a b : TC.Addr L}
    (ha : ∃ s : Fin L, a = .slotIn s ∨ a = .slotOut s)
    (hb : ∃ s : Fin L, b = .slotIn s ∨ b = .slotOut s)
    (B : CMatrix (TC.Dat k × TC.Dat k)) :
    LC.envToRefEnv ((LC.wtEnvRegs L k).op2 a b B) = (LC.wtRefEnvRegs L k).op2 a b B := by
  have hlens : ∀ c : TC.Addr L, (∃ s : Fin L, c = .slotIn s ∨ c = .slotOut s) →
      (LC.wtRefEnvRegs L k).lens c = ((LC.wtEnvRegs L k).lens c).snd := by
    rintro c ⟨s, rfl | rfl⟩ <;> rfl
  ext ⟨r, κ⟩ ⟨r', κ'⟩
  simp only [LC.envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, TC.Regs.op2_apply, hlens a ha, hlens b hb, TC.Lens.link,
    TC.Lens.pair, TC.Lens.snd]
  by_cases hr : r = r'
  · subst hr
    simp only [↓reduceIte]
    by_cases hP : (((LC.wtEnvRegs L k).lens a).get κ).isSome = true ∧
        (((LC.wtEnvRegs L k).lens b).get κ).isSome = true
    · simp only [hP, ↓reduceIte, Prod.mk.injEq, true_and]
    · simp only [hP, ↓reduceIte, Prod.mk.injEq, true_and]
  · simp only [hr, ↓reduceIte]
    cases ((LC.wtEnvRegs L k).lens a).get κ <;>
      cases ((LC.wtEnvRegs L k).lens b).get κ <;>
      cases ((LC.wtEnvRegs L k).lens a).get κ' <;>
      cases ((LC.wtEnvRegs L k).lens b).get κ' <;> simp [hr]

private theorem envToRefEnv_avAt_slot {L : ℕ} {a : TC.Addr L}
    (ha : ∃ s : Fin L, a = .slotIn s ∨ a = .slotOut s) (X : CMatrix (LC.Env2 L k)) :
    LC.envToRefEnv ((LC.wtEnvRegs L k).avAt a X) =
      (LC.wtRefEnvRegs L k).avAt a (LC.envToRefEnv X) := by
  rw [TC.Regs.avAt_apply, TC.Regs.avAt_apply, LC.envToRefEnv_add, LC.envToRefEnv_smul,
    LC.envToRefEnv_sum]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun v _ => ?_
    rw [LC.envToRefEnv_sum]; refine Finset.sum_congr rfl fun w _ => ?_
    rw [LC.envToRefEnv_mul, LC.envToRefEnv_mul, envToRefEnv_op1_slot ha, envToRefEnv_op1_slot ha]
  · rw [LC.envToRefEnv_mul, LC.envToRefEnv_mul, LC.envToRefEnv_sub, LC.envToRefEnv_one,
      envToRefEnv_op1_slot ha]

private theorem envToRefEnv_ptAt_slot {L : ℕ} {a : TC.Addr L}
    (ha : ∃ s : Fin L, a = .slotIn s ∨ a = .slotOut s) (X : CMatrix (LC.Env2 L k)) :
    LC.envToRefEnv ((LC.wtEnvRegs L k).ptAt a X) =
      (LC.wtRefEnvRegs L k).ptAt a (LC.envToRefEnv X) := by
  rw [TC.Regs.ptAt_apply, TC.Regs.ptAt_apply, LC.envToRefEnv_add, LC.envToRefEnv_sum]
  congr 1
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [LC.envToRefEnv_sum]; refine Finset.sum_congr rfl fun w _ => ?_
    rw [LC.envToRefEnv_mul, LC.envToRefEnv_mul, envToRefEnv_op1_slot ha]
  · rw [LC.envToRefEnv_mul, LC.envToRefEnv_mul, LC.envToRefEnv_sub, LC.envToRefEnv_one,
      envToRefEnv_op1_slot ha]

private theorem lift_sub (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (X Y : CMatrix (LC.RefEnv2 P.L k)) :
    LC.lift P (X - Y) = LC.lift P X - LC.lift P Y := by
  ext i j; simp [LC.lift, Matrix.kroneckerMap_apply, mul_sub]

theorem envToRefEnv_trans_parts {L : ℕ} {Y : TC.Addr L} {Q : Finset (TC.Addr L)}
    (hY : ∃ s : Fin L, Y = .slotIn s ∨ Y = .slotOut s)
    (hQ : ∀ a ∈ Q, ∃ s : Fin L, a = .slotIn s ∨ a = .slotOut s) (θ : ℝ) :
    LC.envToRefEnv (transferWeight (LC.wtEnvRegs L k) Y Q θ) =
        transferWeight (LC.wtRefEnvRegs L k) Y Q θ ∧
      LC.envToRefEnv (transNormalizer (LC.wtEnvRegs L k) Y Q θ) =
        transNormalizer (LC.wtRefEnvRegs L k) Y Q θ := by
  have hS : LC.envToRefEnv (Ssum (LC.wtEnvRegs L k) Y Q) = Ssum (LC.wtRefEnvRegs L k) Y Q := by
    unfold Ssum; rw [LC.envToRefEnv_sum]
    exact Finset.sum_congr rfl fun a ha => by
      simp only [TC.Regs.bellAt]; exact envToRefEnv_op2_slot hY (hQ a ha) _
  have hK : LC.envToRefEnv (bellResolvent (LC.wtEnvRegs L k) Y Q θ) =
      bellResolvent (LC.wtRefEnvRegs L k) Y Q θ := by
    unfold bellResolvent
    rw [envToRefEnv_inv, LC.envToRefEnv_add, LC.envToRefEnv_one, LC.envToRefEnv_smul, hS]
  have hC : LC.envToRefEnv (transferWeight (LC.wtEnvRegs L k) Y Q θ) =
      transferWeight (LC.wtRefEnvRegs L k) Y Q θ := by
    unfold transferWeight
    rw [envToRefEnv_ptAt_slot hY, hK]
  have hD : LC.envToRefEnv (transDenom (LC.wtEnvRegs L k) Y Q θ) =
      transDenom (LC.wtRefEnvRegs L k) Y Q θ := by
    unfold transDenom
    rw [LC.envToRefEnv_sub, sq, sq, LC.envToRefEnv_mul, envToRefEnv_avAt_slot hY, hC,
      LC.envToRefEnv_smul, envToRefEnv_avAt_slot hY, sq, LC.envToRefEnv_mul, hC]
    simp [sq]
  refine ⟨hC, ?_⟩
  unfold transNormalizer
  rw [LC.envToRefEnv_smul, envToRefEnv_inv, hD]

private theorem lift_sum' {ι : Type*} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (s : Finset ι) (X : ι → CMatrix (LC.RefEnv2 P.L k)) :
    LC.lift P (∑ i ∈ s, X i) = ∑ i ∈ s, LC.lift P (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LC.lift]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, LC.lift_add, ih]

private theorem lift_inv (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (X : CMatrix (LC.RefEnv2 P.L k)) :
    LC.lift P X⁻¹ = (LC.lift P X)⁻¹ := by
  by_cases hne : Nonempty ((Fin 2 × Fin D) × P.Junk)
  · by_cases hdet : IsUnit X.det
    · have hmul : LC.lift P X * LC.lift P X⁻¹ = 1 := by
        rw [← LC.lift_mul, Matrix.mul_nonsing_inv X hdet, LC.lift_one]
      exact (Matrix.inv_eq_right_inv hmul).symm
    · have hdet' : ¬ IsUnit (LC.lift P X).det := by
        rw [LC.lift, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul]
        intro hu
        exact hdet (isUnit_of_mul_isUnit_right (by
          have hpos : 0 < Fintype.card ((Fin 2 × Fin D) × P.Junk) := Fintype.card_pos_iff.2 hne
          rw [show Fintype.card ((Fin 2 × Fin D) × P.Junk) =
              (Fintype.card ((Fin 2 × Fin D) × P.Junk) - 1) + 1 by omega, pow_succ] at hu
          exact hu))
      rw [Matrix.nonsing_inv_apply_not_isUnit X hdet,
        Matrix.nonsing_inv_apply_not_isUnit (LC.lift P X) hdet']
      simp [LC.lift]
  · ext ω ω'; exact (hne ⟨ω.1⟩).elim

private theorem lift_trans_parts (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) {Y : TC.Addr P.L} {Q : Finset (TC.Addr P.L)}
    (hY : Y ≠ .out) (hQ : .out ∉ Q) (θ : ℝ) :
    LC.lift P (transferWeight (LC.wtRefEnvRegs P.L k) Y Q θ) =
        transferWeight (LC.wtOutRegs P S) Y Q θ ∧
      LC.lift P (transNormalizer (LC.wtRefEnvRegs P.L k) Y Q θ) =
        transNormalizer (LC.wtOutRegs P S) Y Q θ := by
  have hS : LC.lift P (Ssum (LC.wtRefEnvRegs P.L k) Y Q) = Ssum (LC.wtOutRegs P S) Y Q := by
    unfold Ssum; rw [lift_sum']
    exact Finset.sum_congr rfl fun j hj => by
      simp only [TC.Regs.bellAt]
      exact (LC.wtOutRegs_op2_of_ne_out P S hY (fun h => hQ (h ▸ hj)) _).symm
  have hK : LC.lift P (bellResolvent (LC.wtRefEnvRegs P.L k) Y Q θ) =
      bellResolvent (LC.wtOutRegs P S) Y Q θ := by
    unfold bellResolvent
    rw [lift_inv, LC.lift_add, LC.lift_one, LC.lift_smul, hS]
  have hpt : ∀ X : CMatrix (LC.RefEnv2 P.L k),
      LC.lift P ((LC.wtRefEnvRegs P.L k).ptAt Y X) = (LC.wtOutRegs P S).ptAt Y (LC.lift P X) := by
    intro X
    rw [TC.Regs.ptAt_apply, TC.Regs.ptAt_apply, LC.lift_add, lift_sum']
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [lift_sum']; refine Finset.sum_congr rfl fun w _ => ?_
      rw [LC.lift_mul, LC.lift_mul, ← LC.wtOutRegs_op1_of_ne_out P S hY]
    · rw [LC.lift_mul, LC.lift_mul, lift_sub, LC.lift_one, ← LC.wtOutRegs_op1_of_ne_out P S hY]
  have hav : ∀ X : CMatrix (LC.RefEnv2 P.L k),
      LC.lift P ((LC.wtRefEnvRegs P.L k).avAt Y X) = (LC.wtOutRegs P S).avAt Y (LC.lift P X) := by
    intro X
    rw [TC.Regs.avAt_apply, TC.Regs.avAt_apply, LC.lift_add, LC.lift_smul, lift_sum']
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun v _ => ?_
      rw [lift_sum']; refine Finset.sum_congr rfl fun w _ => ?_
      rw [LC.lift_mul, LC.lift_mul, ← LC.wtOutRegs_op1_of_ne_out P S hY,
        ← LC.wtOutRegs_op1_of_ne_out P S hY]
    · rw [LC.lift_mul, LC.lift_mul, lift_sub, LC.lift_one, ← LC.wtOutRegs_op1_of_ne_out P S hY]
  have hC : LC.lift P (transferWeight (LC.wtRefEnvRegs P.L k) Y Q θ) =
      transferWeight (LC.wtOutRegs P S) Y Q θ := by
    unfold transferWeight; rw [hpt, hK]
  have hD : LC.lift P (transDenom (LC.wtRefEnvRegs P.L k) Y Q θ) =
      transDenom (LC.wtOutRegs P S) Y Q θ := by
    unfold transDenom
    rw [lift_sub, sq, sq, LC.lift_mul, hav, hC, LC.lift_smul, hav, sq, LC.lift_mul, hC]
    simp [sq]
  refine ⟨hC, ?_⟩
  unfold transNormalizer
  rw [LC.lift_smul, lift_inv, hD]

/-! ### Commutation helper for diagonal ordinary-label projectors -/

private theorem ordPart_eq_some {c : Option (LC.Lab2 k ⊕ LC.Lab2 k)} {s : Bool}
    {f : Fin 2} {u v : TC.Dat k} (hc : ordPart c = some (s, f, u, v)) :
    c = some (sideLab s (.ord f u v)) := by
  rcases c with _ | (l | l)
  · simp [ordPart] at hc
  · cases l <;> simp [ordPart] at hc
    rcases hc with ⟨rfl, rfl, rfl, rfl⟩; rfl
  · cases l <;> simp [ordPart] at hc
    rcases hc with ⟨rfl, rfl, rfl, rfl⟩; rfl

private theorem ordPairOp_one_eq_diagonal (b : Bool) :
    ordPairOp (k := k) b 1 = Matrix.diagonal fun c =>
      match ordPart c with
      | some (s, _, _, _) => if s = b then 1 else 0
      | none => 0 := by
  ext c' c
  rw [ordPairOp_apply, Matrix.diagonal_apply]
  by_cases h : c' = c
  · subst h
    rw [if_pos rfl]
    cases ordPart c' with
    | none => simp
    | some q => rcases q with ⟨s, f, u, v⟩; simp
  · rw [if_neg h]
    cases h1 : ordPart c' with
    | none => rfl
    | some q1 =>
      cases h2 : ordPart c with
      | none => rfl
      | some q2 =>
        rcases q1 with ⟨s', f', u', v'⟩
        rcases q2 with ⟨s, f, u, v⟩
        dsimp only
        split_ifs with hs
        · rcases hs with ⟨hs', hs, hf⟩
          have huv : (u', v') ≠ (u, v) := by
            intro heq; apply h
            have hc1 := ordPart_eq_some h1
            have hc2 := ordPart_eq_some h2
            have hu : u' = u := congrArg Prod.fst heq
            have hv : v' = v := congrArg Prod.snd heq
            rw [hc1, hc2, hs', hs, hf, hu, hv]
          exact Matrix.one_apply_ne huv
        · rfl

private theorem commute_envRegOp_diag_op1 {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (S : TC.Sectors k D) (j : Fin P.L) (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ)
    (hd_in : ∀ c v, d ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.set c v) = d c)
    (hd_out : ∀ c v, d ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.set c v) = d c)
    (a : TC.Addr P.L) (A : CMatrix (TC.Dat k)) :
    Commute (envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) j (Matrix.diagonal d))
      ((LC.outRegs P S).op1 a A) := by
  have hdiag : envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) j (Matrix.diagonal d) =
      Matrix.diagonal fun ω => d (ω.2.2 j) := by
    ext ω' ω
    rw [envRegOp_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases hω : ω' = ω
    · subst hω; simp
    · rw [if_neg hω]
      split_ifs with h1 h2
      · exfalso; exact hω (Prod.ext h1.1 (Prod.ext h1.2.1 (funext fun i => by
          by_cases hij : i = j
          · subst hij; exact h2
          · have := congrFun h1.2.2 i; simpa [Function.update_of_ne hij] using this)))
      · rfl
      · rfl
  rw [Commute, SemiconjBy, hdiag]
  ext ω' ω
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  suffices hkeep : (LC.outRegs P S).op1 a A ω' ω ≠ 0 → d (ω'.2.2 j) = d (ω.2.2 j) by
    by_cases h0 : (LC.outRegs P S).op1 a A ω' ω = 0
    · simp [h0]
    · rw [hkeep h0, mul_comm]
  intro hne
  cases a with
  | out =>
    simp only [LC.outRegs, TC.Regs.cfg_op1_out, Matrix.kroneckerMap_apply, Matrix.one_apply] at hne
    by_cases h : ω'.2 = ω.2
    · rw [h]
    · simp [h] at hne
  | ref =>
    simp only [LC.outRegs,
      TC.Regs.cfg_op1_of_ne_out _ _ _ _ (show (TC.Addr.ref : TC.Addr P.L) ≠ .out by simp),
      TC.Regs.refEnv_op1_ref, Matrix.kroneckerMap_apply, Matrix.one_apply] at hne
    by_cases h : ω'.1 = ω.1 ∧ ω'.2.2 = ω.2.2
    · rw [h.2]
    · rcases not_and_or.mp h with h1 | h2
      · simp [h1] at hne
      · simp [h2] at hne
  | slotIn s =>
    simp only [LC.outRegs,
      TC.Regs.cfg_op1_of_ne_out _ _ _ _ (show (TC.Addr.slotIn s : TC.Addr P.L) ≠ .out by simp),
      TC.Regs.refEnv_op1_slotIn, Matrix.kroneckerMap_apply, Matrix.one_apply,
      TC.slotInLens, TC.Lens.op_apply] at hne
    by_cases h1 : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
    · simp only [h1.1, h1.2, ↓reduceIte, one_mul] at hne
      cases hl : (TC.Lens.pi s ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option)).link ω'.2.2 ω.2.2 with
      | none => simp [hl] at hne
      | some p =>
        simp only [TC.Lens.link, TC.Lens.pi] at hl
        cases hg1 : ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (ω'.2.2 s) <;>
          cases hg2 : ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (ω.2.2 s) <;>
          simp only [hg1, hg2] at hl
        · exact absurd hl (by simp)
        · exact absurd hl (by simp)
        · exact absurd hl (by simp)
        · split_ifs at hl with hset
          by_cases hjs : j = s
          · subst hjs
            have := congrFun hset j; simp only [Function.update_self] at this
            rw [← this, hd_in]
          · have := congrFun hset j; simp only [Function.update_of_ne hjs] at this
            rw [this]
    · rcases not_and_or.mp h1 with h2 | h2 <;> simp [h2] at hne
  | slotOut s =>
    simp only [LC.outRegs,
      TC.Regs.cfg_op1_of_ne_out _ _ _ _ (show (TC.Addr.slotOut s : TC.Addr P.L) ≠ .out by simp),
      TC.Regs.refEnv_op1_slotOut, Matrix.kroneckerMap_apply, Matrix.one_apply,
      TC.slotOutLens, TC.Lens.op_apply] at hne
    by_cases h1 : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
    · simp only [h1.1, h1.2, ↓reduceIte, one_mul] at hne
      cases hl : (TC.Lens.pi s ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option)).link ω'.2.2 ω.2.2 with
      | none => simp [hl] at hne
      | some p =>
        simp only [TC.Lens.link, TC.Lens.pi] at hl
        cases hg1 : ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (ω'.2.2 s) <;>
          cases hg2 : ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (ω.2.2 s) <;>
          simp only [hg1, hg2] at hl
        · exact absurd hl (by simp)
        · exact absurd hl (by simp)
        · exact absurd hl (by simp)
        · split_ifs at hl with hset
          by_cases hjs : j = s
          · subst hjs
            have := congrFun hset j; simp only [Function.update_self] at this
            rw [← this, hd_out]
          · have := congrFun hset j; simp only [Function.update_of_ne hjs] at this
            rw [this]
    · rcases not_and_or.mp h1 with h2 | h2 <;> simp [h2] at hne

private theorem commute_diag_op2 {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (S : TC.Sectors k D) {M : CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))}
    (hM : ∀ a A, Commute M ((LC.outRegs P S).op1 a A))
    {a b : TC.Addr P.L} (hab : a ≠ b) (B : CMatrix (TC.Dat k × TC.Dat k)) :
    Commute M ((LC.outRegs P S).op2 a b B) := by
  have hB : B = ∑ p : TC.Dat k × TC.Dat k, ∑ q : TC.Dat k × TC.Dat k,
      B p q • (Matrix.single p.1 q.1 (1 : ℂ) ⊗ₖ Matrix.single p.2 q.2 (1 : ℂ)) := by
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single (x₁, x₂)]
    · rw [Finset.sum_eq_single (y₁, y₂)]
      · simp
      · intro q _ hq
        by_cases h1 : q.1 = y₁
        · simp [show q.2 ≠ y₂ from fun h2 => hq (Prod.ext h1 h2)]
        · simp [h1]
      · simp
    · intro p _ hp
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases h1 : p.1 = x₁
      · simp [show p.2 ≠ x₂ from fun h2 => hp (Prod.ext h1 h2)]
      · simp [h1]
    · simp
  rw [hB, (LC.outRegs P S).op2_sum]
  refine Commute.sum_right _ _ _ fun p _ => ?_
  rw [(LC.outRegs P S).op2_sum]
  refine Commute.sum_right _ _ _ fun q _ => ?_
  rw [(LC.outRegs P S).op2_smul, ← (LC.outRegs P S).op1_mul_op1 hab]
  exact ((hM a _).mul_right (hM b _)).smul_right _

private theorem commute_diag_transJ {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (S : TC.Sectors k D) {M : CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))}
    (hM : ∀ a A, Commute M ((LC.outRegs P S).op1 a A))
    {Y D_addr : TC.Addr P.L} {Q : Finset (TC.Addr P.L)}
    (hY : ∀ a ∈ Q, Y ≠ a) (hDY : D_addr ≠ Y) (θ : ℝ) :
    Commute M (transJ (LC.outRegs P S) D_addr Y Q θ * (LC.outRegs P S).op2 D_addr Y 1) := by
  have hS : Commute M (Ssum (LC.outRegs P S) Y Q) :=
    Commute.sum_right _ _ _ fun a ha => by
      simp only [TC.Regs.bellAt]; exact commute_diag_op2 S hM (hY a ha) _
  have hK : Commute M (bellResolvent (LC.outRegs P S) Y Q θ) :=
    commute_nonsing_inv ((Commute.one_right M).add_right (hS.smul_right _))
  have hpt : ∀ X, Commute M X → Commute M ((LC.outRegs P S).ptAt Y X) := fun X hX => by
    rw [TC.Regs.ptAt_apply]
    exact (Commute.sum_right _ _ _ fun v _ => Commute.sum_right _ _ _ fun w _ =>
      ((hM Y _).mul_right hX).mul_right (hM Y _)).add_right
      ((((Commute.one_right M).sub_right (hM Y 1)).mul_right hX).mul_right
        ((Commute.one_right M).sub_right (hM Y 1)))
  have hav : ∀ X, Commute M X → Commute M ((LC.outRegs P S).avAt Y X) := fun X hX => by
    rw [TC.Regs.avAt_apply]
    exact ((Commute.sum_right _ _ _ fun v _ => Commute.sum_right _ _ _ fun w _ =>
      ((hM Y _).mul_right hX).mul_right (hM Y _)).smul_right _).add_right
      ((((Commute.one_right M).sub_right (hM Y 1)).mul_right hX).mul_right
        ((Commute.one_right M).sub_right (hM Y 1)))
  have hC : Commute M (transferWeight (LC.outRegs P S) Y Q θ) := hpt _ hK
  have hc : Commute M (transNormalizer (LC.outRegs P S) Y Q θ) :=
    (commute_nonsing_inv ((((hav _ hC).pow_right 2).sub_right
      ((hav _ (hC.pow_right 2)).smul_right _)))).smul_right _
  have hB : Commute M ((LC.outRegs P S).bellAt D_addr Y) := commute_diag_op2 S hM hDY _
  exact (hc.mul_right ((hC.mul_right (hB.sub_right ((Commute.one_right M).smul_right _))).mul_right
    hC)).mul_right (commute_diag_op2 S hM hDY 1)

private theorem commute_diag_ord_outRegs {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (S : TC.Sectors k D) (j : Fin P.L) :
    (∀ a A, Commute (envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) j (ordProj k))
      ((LC.outRegs P S).op1 a A)) ∧
    (∀ a A, Commute (ordSideOp P (LC.Ref k) k j) ((LC.outRegs P S).op1 a A)) := by
  have hd1_in : ∀ (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) v,
      (ordPart ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.set c v)).isSome =
        (ordPart c).isSome := by
    intro c v; rcases c with _ | (l | l) <;> try rfl
    all_goals cases l <;> rfl
  have hd1_out : ∀ (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) v,
      (ordPart ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.set c v)).isSome =
        (ordPart c).isSome := by
    intro c v; rcases c with _ | (l | l) <;> try rfl
    all_goals cases l <;> rfl
  have hd2_in : ∀ (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) v,
      (match ordPart ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.set c v) with
        | some (s, _, _, _) => if s = P.pattern j then (1 : ℂ) else 0 | none => 0) =
      (match ordPart c with
        | some (s, _, _, _) => if s = P.pattern j then 1 else 0 | none => 0) := by
    intro c v; rcases c with _ | (l | l) <;> try rfl
    all_goals cases l <;> rfl
  have hd2_out : ∀ (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) v,
      (match ordPart ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.set c v) with
        | some (s, _, _, _) => if s = P.pattern j then (1 : ℂ) else 0 | none => 0) =
      (match ordPart c with
        | some (s, _, _, _) => if s = P.pattern j then 1 else 0 | none => 0) := by
    intro c v; rcases c with _ | (l | l) <;> try rfl
    all_goals cases l <;> rfl
  constructor
  · exact fun a A => commute_envRegOp_diag_op1 S j
      (fun c => if (ordPart c).isSome then 1 else 0)
      (fun c v => by simp [hd1_in c v]) (fun c v => by simp [hd1_out c v]) a A
  · intro a A
    rw [ordSideOp, ordPairOp_one_eq_diagonal]
    exact commute_envRegOp_diag_op1 S j _ hd2_in hd2_out a A

private theorem commute_outRefOp_envRegOp {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (O : CMatrix ((Fin 2 × Fin D) × LC.Ref k)) (j : Fin P.L)
    (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O)
      (envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) j M) := by
  rw [Commute, SemiconjBy]
  ext ⟨⟨o, z⟩, ref, κ⟩ ⟨⟨o', z'⟩, ref', κ'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single ((o', z'), ref', κ)
    (fun ⟨⟨o'', z''⟩, r'', κ''⟩ _ hne => by
      simp only [LC.outRefOp_apply, envRegOp_apply, Prod.mk.injEq]
      by_cases h1 : z = z'' ∧ κ = κ''
      · by_cases h2 : o'' = o' ∧ z'' = z' ∧ r'' = ref' ∧
            Function.update κ'' j none = Function.update κ' j none
        · exfalso; exact hne (Prod.ext (Prod.ext h2.1 h2.2.1) (Prod.ext h2.2.2.1 h1.2.symm))
        · rw [if_pos h1, if_neg (by tauto), mul_zero]
      · rw [if_neg h1, zero_mul])
    (by simp)]
  rw [Finset.sum_eq_single ((o, z), ref, κ')
    (fun ⟨⟨o'', z''⟩, r'', κ''⟩ _ hne => by
      simp only [LC.outRefOp_apply, envRegOp_apply, Prod.mk.injEq]
      by_cases h1 : z'' = z' ∧ κ'' = κ'
      · by_cases h2 : o = o'' ∧ z = z'' ∧ ref = r'' ∧
            Function.update κ j none = Function.update κ'' j none
        · exfalso; exact hne (Prod.ext (Prod.ext h2.1.symm h2.2.1.symm) (Prod.ext h2.2.2.1.symm h1.2))
        · rw [if_neg (by tauto), zero_mul]
      · rw [if_neg h1, mul_zero])
    (by simp)]
  simp only [LC.outRefOp_apply, envRegOp_apply, true_and]
  by_cases hz : z = z' <;> by_cases hu : Function.update κ j none = Function.update κ' j none <;>
    simp [hz, hu, mul_comm]

private theorem commute_outRefOp_devOut' {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (des : Design (TC.Dat k)) (O : CMatrix ((Fin 2 × Fin D) × LC.Ref k))
    (r : SampleSeq P.L des) :
    Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O)
      (devOut P (LC.Ref k) (sampleDevice P.L des) r) := by
  rw [Commute, SemiconjBy]
  ext ⟨⟨o, z⟩, ref, κ⟩ ⟨⟨o', z'⟩, ref', κ'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single ((o', z'), ref', κ)
    (fun ⟨⟨o'', z''⟩, r'', κ''⟩ _ hne => by
      simp only [LC.outRefOp_apply, devOut, Matrix.of_apply, Prod.mk.injEq]
      by_cases h1 : z = z'' ∧ κ = κ''
      · by_cases h2 : o'' = o' ∧ z'' = z' ∧ r'' = ref'
        · exfalso; exact hne (Prod.ext (Prod.ext h2.1 h2.2.1) (Prod.ext h2.2.2 h1.2.symm))
        · rw [if_pos h1, if_neg (by tauto), mul_zero]
      · rw [if_neg h1, zero_mul])
    (by simp)]
  rw [Finset.sum_eq_single ((o, z), ref, κ')
    (fun ⟨⟨o'', z''⟩, r'', κ''⟩ _ hne => by
      simp only [LC.outRefOp_apply, devOut, Matrix.of_apply, Prod.mk.injEq]
      by_cases h1 : z'' = z' ∧ κ'' = κ'
      · by_cases h2 : o = o'' ∧ z = z'' ∧ ref = r''
        · exfalso; exact hne (Prod.ext (Prod.ext h2.1.symm h2.2.1.symm) (Prod.ext h2.2.2.symm h1.2))
        · rw [if_neg (by tauto), zero_mul]
      · rw [if_neg h1, mul_zero])
    (by simp)]
  simp only [LC.outRefOp_apply, devOut, Matrix.of_apply, and_self, ↓reduceIte]
  by_cases hz : z = z' <;> simp [hz, mul_comm]

private theorem commute_envRegOp_ord_pair {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (j₁ j₂ : Fin P.L) (M₁ M₂ : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
    (hd : j₁ = j₂ → Commute M₁ M₂) :
    Commute (envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) j₁ M₁)
      (envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) j₂ M₂) := by
  by_cases h : j₁ = j₂
  · subst h
    rw [Commute, SemiconjBy, ← envRegOp_mul, ← envRegOp_mul, (hd rfl).eq]
  · exact envRegOp_commute h M₁ M₂

private theorem ordProj_commute_ordSignOp :
    Commute (ordProj k) (ordSignOp k) := by
  rw [Commute, SemiconjBy, ordProj, ordSignOp, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; funext c; ring

private theorem ordPairOp_one_commute_ordSignOp (b : Bool) :
    Commute (ordPairOp (k := k) b 1) (ordSignOp k) := by
  rw [Commute, SemiconjBy, ordPairOp_one_eq_diagonal, ordSignOp, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; funext c; ring

private theorem ordProj_commute_ordPairOp_one (b : Bool) :
    Commute (ordProj k) (ordPairOp (k := k) b 1) := by
  rw [Commute, SemiconjBy, ordProj, ordPairOp_one_eq_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; funext c; ring

private theorem ordPairOp_one_commute_ordPairOp_one (b₁ b₂ : Bool) :
    Commute (ordPairOp (k := k) b₁ 1) (ordPairOp (k := k) b₂ 1) := by
  rw [Commute, SemiconjBy, ordPairOp_one_eq_diagonal, ordPairOp_one_eq_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext c; ring

private theorem ordProj_mulVec_corr_final_eq {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (p : ℝ) (π : Bool) (θ : LC.Theta2 k)
    (r : SampleSeq P.L des) (j : Fin P.L) :
    let v := devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
      ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCorr S π θ))ᴴ *ᵥ
        LC.final P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S π))
    envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) j (ordProj k) *ᵥ v =
      ordSideOp P (LC.Ref k) k j *ᵥ v := by
  intro v
  have hv : v = (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCorr S π θ)ᴴ) *ᵥ
      recFinal P des (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S π) r := by
    dsimp only [v]
    rw [LC.outRefOp_conjTranspose, Matrix.mulVec_mulVec,
      (commute_outRefOp_devOut' des _ r).symm.eq, ← Matrix.mulVec_mulVec, ← devFinal_eq]
  rw [hv]
  calc envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) j (ordProj k) *ᵥ
          (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCorr S π θ)ᴴ *ᵥ
            recFinal P des (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S π) r)
      = (envRegOp j (ordProj k) * LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCorr S π θ)ᴴ) *ᵥ
          recFinal P des (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S π) r :=
        Matrix.mulVec_mulVec _ _ _
    _ = (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCorr S π θ)ᴴ * envRegOp j (ordProj k)) *ᵥ
          recFinal P des (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S π) r := by
        rw [(commute_outRefOp_envRegOp _ j _).symm.eq]
    _ = LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCorr S π θ)ᴴ *ᵥ
          (envRegOp j (ordProj k) *ᵥ
            recFinal P des (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S π) r) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCorr S π θ)ᴴ *ᵥ
          (ordSideOp P (LC.Ref k) k j *ᵥ
            recFinal P des (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S π) r) := by
        rw [(ordSideOp_mulVec_recFinal_eq (P := P) (R := LC.Ref k) des (LC.boxA2 S p 0 0 0 θ)
          (LC.boxB2 S θ) (LC.basisInput S π) r j).symm]
    _ = (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCorr S π θ)ᴴ * ordSideOp P (LC.Ref k) k j) *ᵥ
          recFinal P des (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S π) r :=
        Matrix.mulVec_mulVec _ _ _
    _ = (ordSideOp P (LC.Ref k) k j * LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCorr S π θ)ᴴ) *ᵥ
          recFinal P des (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S π) r := by
        rw [ordSideOp, (commute_outRefOp_envRegOp _ j _).eq]
    _ = ordSideOp P (LC.Ref k) k j *ᵥ
          (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCorr S π θ)ᴴ *ᵥ
            recFinal P des (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S π) r) :=
        (Matrix.mulVec_mulVec _ _ _).symm

private theorem envToRefEnv_wtMarkSignEnv {L : ℕ} (s : Fin L) :
    LC.envToRefEnv (LC.wtMarkSignEnv (L := L) (k := k) s) =
      LC.markSignAt (LC.Ref k) L k s := by
  ext ⟨r, κ'⟩ ⟨r', κ⟩
  simp only [LC.envToRefEnv, LC.wtMarkSignEnv, LC.wtEnvReg_apply, LC.wtMarkSignReg,
    LC.markSignAt, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply,
    Prod.mk.injEq]
  by_cases hr : r = r'
  · subst hr; simp only [↓reduceIte, one_mul, true_and]
    by_cases hκ : κ' = κ
    · subst hκ; simp only [↓reduceIte]
      rcases κ' s with _ | (l | l) <;> try rfl
      cases l <;> rfl
    · rw [if_neg hκ]
      split_ifs with hu h2
      · exfalso; exact hκ (funext fun i => by
          by_cases hi : i = s
          · subst hi; exact h2
          · have := congrFun hu i; simpa [Function.update_of_ne hi] using this)
      · rfl
      · rfl
  · simp [hr]

private theorem envToRefEnv_wtOrdSignEnv {L : ℕ} (s : Fin L) :
    LC.envToRefEnv (LC.wtOrdSignEnv (L := L) (k := k) s) =
      envRegOpRE (R := LC.Ref k) s (ordSignOp k) := by
  ext ⟨r, κ'⟩ ⟨r', κ⟩
  simp only [LC.envToRefEnv, LC.wtOrdSignEnv, LC.wtEnvReg_apply, envRegOpRE,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  rfl

private theorem envToRefEnv_wtOrdProjEnv {L : ℕ} (s : Fin L) :
    LC.envToRefEnv (LC.wtOrdProjEnv (L := L) (k := k) s) =
      envRegOpRE (R := LC.Ref k) s (ordProj k) := by
  ext ⟨r, κ'⟩ ⟨r', κ⟩
  simp only [LC.envToRefEnv, LC.wtOrdProjEnv, LC.wtEnvReg_apply, envRegOpRE,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  rfl

private theorem wtRefEnvRegs_eq_markW {L : ℕ} :
    LC.wtRefEnvRegs L k = markW_refEnvRegs L k := rfl

private theorem wtRefEnvRegs_eq_uv {L : ℕ} :
    LC.wtRefEnvRegs L k = uvRefEnvRegs L k := rfl

private theorem wtOutRegs_eq_outRegs (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) :
    LC.wtOutRegs P S = LC.outRegs P S := rfl

private theorem wtOutRegs_eq_uv (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) :
    LC.wtOutRegs P S =
      TC.Regs.cfg (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
        TC.Lens.Lawful.whole.fst.snd := rfl

private theorem wtCtrlBotProj_zero_eq (S : TC.Sectors k D) :
    LC.wtCtrlBotProj S 0 = ctrlBotOut S := rfl

private theorem lift_envRegOpRE' (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (j : Fin P.L) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    LC.lift P (envRegOpRE (R := LC.Ref k) j M) =
      envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) j M :=
  lift_envRegOpRE P j M

private theorem envRegOpRE_zero {L : ℕ} (j : Fin L) :
    envRegOpRE (R := LC.Ref k) j (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 := by
  ext ⟨a, κ'⟩ ⟨b, κ⟩; simp [envRegOpRE]

private theorem swap_ord_pair {α : Type*} [Fintype α] [DecidableEq α]
    (Ps Pt Qs Qt S T : CMatrix α) (v : α → ℂ)
    (hPsS : Commute Ps S) (hPsT : Commute Ps T)
    (hQsS : Commute Qs S) (hQsT : Commute Qs T)
    (hPtS : Commute Pt S) (hPtT : Commute Pt T)
    (hQtS : Commute Qt S) (hQtT : Commute Qt T)
    (hPsQt : Commute Ps Qt) (hQsQt : Commute Qs Qt)
    (hrep_s : Ps *ᵥ v = Qs *ᵥ v) (hrep_t : Pt *ᵥ v = Qt *ᵥ v) :
    (Ps * (Pt * (S * T))) *ᵥ v = (Qs * (Qt * (S * T))) *ᵥ v := by
  have h1 : Ps * (Pt * (S * T)) = (Ps * (S * T)) * Pt := by
    calc Ps * (Pt * (S * T))
        = Ps * (S * (Pt * T)) := by rw [← Matrix.mul_assoc Pt, hPtS.eq, Matrix.mul_assoc]
      _ = (Ps * (S * T)) * Pt := by
          rw [hPtT.eq, ← Matrix.mul_assoc S, ← Matrix.mul_assoc Ps]
  have h2 : (Ps * (S * T)) * Qt = (Qt * (S * T)) * Ps := by
    calc (Ps * (S * T)) * Qt
        = Ps * (S * (Qt * T)) := by rw [Matrix.mul_assoc Ps, Matrix.mul_assoc S, hQtT.symm.eq]
      _ = (Ps * Qt) * (S * T) := by
          rw [← Matrix.mul_assoc S, hQtS.symm.eq]; simp only [Matrix.mul_assoc]
      _ = Qt * (S * (Ps * T)) := by
          rw [hPsQt.eq, Matrix.mul_assoc Qt, ← Matrix.mul_assoc Ps, hPsS.eq, Matrix.mul_assoc S]
      _ = (Qt * (S * T)) * Ps := by
          rw [hPsT.eq, ← Matrix.mul_assoc S, ← Matrix.mul_assoc Qt]
  have h3 : (Qt * (S * T)) * Qs = Qs * (Qt * (S * T)) := by
    calc (Qt * (S * T)) * Qs
        = Qt * (S * (Qs * T)) := by rw [Matrix.mul_assoc Qt, Matrix.mul_assoc S, hQsT.symm.eq]
      _ = (Qt * Qs) * (S * T) := by
          rw [← Matrix.mul_assoc S, hQsS.symm.eq]; simp only [Matrix.mul_assoc]
      _ = Qs * (Qt * (S * T)) := by rw [hQsQt.symm.eq, Matrix.mul_assoc]
  calc (Ps * (Pt * (S * T))) *ᵥ v
      = ((Ps * (S * T)) * Pt) *ᵥ v := by rw [h1]
    _ = (Ps * (S * T)) *ᵥ (Pt *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (Ps * (S * T)) *ᵥ (Qt *ᵥ v) := by rw [hrep_t]
    _ = ((Ps * (S * T)) * Qt) *ᵥ v := Matrix.mulVec_mulVec _ _ _
    _ = ((Qt * (S * T)) * Ps) *ᵥ v := by rw [h2]
    _ = (Qt * (S * T)) *ᵥ (Ps *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (Qt * (S * T)) *ᵥ (Qs *ᵥ v) := by rw [hrep_s]
    _ = ((Qt * (S * T)) * Qs) *ᵥ v := Matrix.mulVec_mulVec _ _ _
    _ = (Qs * (Qt * (S * T))) *ᵥ v := by rw [h3]

end Helpers

end LAppLemma10Aux

/-! ### The concrete regime-2 `WeightData` (sampled at `A`, transferred at `B`) -/

section ConcreteWeightData

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
  {cs : TC.HighConsts} (HP : TC.HighParams cs k) (des : Design (TC.Dat k))

/-- Input-register weight `C_i^u(r)` on `LC.Env2 P.L k`: sampled `Cu` at box `A`, transferred
inverse `transferWeight` at strength `cs.lam / HP.β` at box `B`. -/
def highCu (i : Fin P.L) (r : SampleSeq P.L des) : CMatrix (LC.Env2 P.L k) :=
  if P.pattern i = false then
    (LC.wtEnvRegs P.L k).op1 (.slotIn i) (Cu des P.pattern HP.a i r)
  else
    transferWeight (LC.wtEnvRegs P.L k) (.slotIn i) (priorRegsB P des r i) (cs.lam / HP.β)

/-- Input-register normalizer `c_i(r)` on `LC.Env2 P.L k`: scalar `ci • 1` at box `A`, operator
normalizer `transNormalizer` at strength `cs.lam / HP.β` at box `B`. -/
def highC (i : Fin P.L) (r : SampleSeq P.L des) : CMatrix (LC.Env2 P.L k) :=
  if P.pattern i = false then
    (ci des P.pattern HP.a i r : ℂ) • (1 : CMatrix (LC.Env2 P.L k))
  else
    transNormalizer (LC.wtEnvRegs P.L k) (.slotIn i) (priorRegsB P des r i) (cs.lam / HP.β)

theorem highWeightData_calib_u (hk : 2 ≤ k) (hlam8 : cs.lam ≤ 1 / 8)
    (hc : P.CountLE HP.m HP.ℓ) (i : Fin P.L) (r : SampleSeq P.L des) :
    (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        LC.wtAvAt (LC.wtEnvRegs P.L k) (.slotIn i)
          (highC P HP des i r * highCu P HP des i r *
            (LC.wtEnvRegs P.L k).op1 (.slotIn i) (LC.pauli H)ᵀ * highCu P HP des i r *
            (LC.wtEnvRegs P.L k).op1 (.slotIn i) (LC.pauli H)ᵀ) =
      (1 - (4 ^ k : ℂ)⁻¹) • (LC.wtEnvRegs P.L k).op1 (.slotIn i) 1 := by
  by_cases hi : P.pattern i = false
  · have hterm : ∀ H : LC.PIdx k,
        LC.wtAvAt (LC.wtEnvRegs P.L k) (.slotIn i)
          (highC P HP des i r * highCu P HP des i r *
            (LC.wtEnvRegs P.L k).op1 (.slotIn i) (LC.pauli H)ᵀ * highCu P HP des i r *
            (LC.wtEnvRegs P.L k).op1 (.slotIn i) (LC.pauli H)ᵀ) =
        avg (calibU (Cu des P.pattern HP.a i r) (LC.pauli H)ᵀ * (LC.pauli H)ᵀ) •
          (LC.wtEnvRegs P.L k).op1 (.slotIn i) 1 := fun H => by
      simp only [highC, highCu, hi, ↓reduceIte, Matrix.smul_mul, Matrix.one_mul,
        ← (LC.wtEnvRegs P.L k).op1_mul, LC.wtAvAt_smul, LC.wtAvAt_op1, smul_smul, avg_bits_eq]
      congr 1
      simp only [calibU, ci, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
    simp_rw [hterm]
    rw [← Finset.sum_smul, smul_smul, calibU_calib (Cu_posDef des P.pattern HP.a i r)]
  · have hθ0 : 0 ≤ cs.lam / HP.β := div_nonneg cs.lam_pos.le HP.β_pos.le
    have hθ1 : cs.lam / HP.β ≤ 1 := div_le_one_of_le₀ (by linarith [HP.one_le_β]) HP.β_pos.le
    have hP := LAppLemma10Aux.priorRegsB_mul_le HP P hc hlam8 des r i
    have hav : ∀ X, LC.wtAvAt (LC.wtEnvRegs P.L k) (.slotIn i) X =
        (LC.wtEnvRegs P.L k).avAt (.slotIn i) X := fun X => by
      rw [LC.wtAvAt, TC.Regs.avAt_apply]
    simp_rw [hav, ← map_sum, ← map_smul]
    have hiB : P.pattern i = true := Bool.eq_true_of_not_eq_false hi
    have harg : ∀ H : LC.PIdx k,
        highC P HP des i r * highCu P HP des i r *
          (LC.wtEnvRegs P.L k).op1 (.slotIn i) (LC.pauli H)ᵀ * highCu P HP des i r *
          (LC.wtEnvRegs P.L k).op1 (.slotIn i) (LC.pauli H)ᵀ =
        transU (LC.wtEnvRegs P.L k) (.slotIn i) (priorRegsB P des r i) (cs.lam / HP.β)
          (LC.pauli H)ᵀ * (LC.wtEnvRegs P.L k).op1 (.slotIn i) (LC.pauli H)ᵀ := fun H => by
      simp only [highC, highCu, hiB, Bool.true_eq_false, ↓reduceIte, transU, Matrix.mul_assoc]
    simp_rw [harg]
    exact calib_transU (LC.wtEnvRegs P.L k) hθ0 hθ1 hk (slotIn_notMem_priorRegsB P des r i) hP

/-- **The concrete regime-2 `LC.WeightData`** instantiating `LCWeights.WeightData` with the
finite 3-design sample `des`, sampled weights at box `A`, and transferred-inverse weights at
strength `cs.lam / HP.β` at box `B` (Appendix F, `unequal.tex`). -/
def highWeightData (hk : 2 ≤ k) (hlam8 : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ) :
    LC.WeightData S HP.p P where
  Sm := SampleRec des
  tails := none
  sampK _ x := regKraus des x
  sampK_complete _ := regKraus_complete des
  sampK_tails _ := regKraus_none des
  sampK_ord_only _ _ hx := LAppLemma10Aux.regKraus_ord_only des hx
  Cu := highCu P HP des
  c := highC P HP des
  Cv s r := Cv des P.pattern HP.a s r
  Cu_past i r r' h := by
    have hlt : ∀ j : Fin P.L, j < i → r j = r' j := h
    unfold highCu
    split_ifs
    · rw [Cu_dependsBefore des P.pattern HP.a i r r' h]
    · rw [priorRegsB_congr P des i hlt]
  c_past i r r' h := by
    have hlt : ∀ j : Fin P.L, j < i → r j = r' j := h
    unfold highC
    split_ifs
    · rw [ci_dependsBefore des P.pattern HP.a i r r' h]
    · rw [priorRegsB_congr P des i hlt]
  Cv_past s r r' h := Cv_dependsBefore des P.pattern HP.a s r r' h
  Cu_isHermitian i r := by
    unfold highCu
    split_ifs
    · exact (LC.wtEnvRegs P.L k).op1_isHermitian (.slotIn i) (Cu_posDef des P.pattern HP.a i r).isHermitian
    · exact transferWeight_isHermitian (LC.wtEnvRegs P.L k) (slotIn_notMem_priorRegsB P des r i) _
  c_isHermitian i r := by
    unfold highC
    split_ifs
    · show ((ci des P.pattern HP.a i r : ℂ) • (1 : CMatrix (LC.Env2 P.L k)))ᴴ = _
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
        Complex.conj_ofReal]
    · exact transNormalizer_isHermitian (LC.wtEnvRegs P.L k) (slotIn_notMem_priorRegsB P des r i) _
  Cv_isHermitian s r := (Cv_posDef des P.pattern HP.a s r).isHermitian
  Cu_uSupp i r := by
    unfold highCu
    split_ifs with hi
    · exact LC.uSupp_op1_slotIn (by simp [LC.boxMask]) _
    · have hiB : P.pattern i = true := Bool.eq_true_of_not_eq_false hi
      exact LAppLemma10Aux.uSupp_transferWeight (by simp [LC.boxMask])
        (slotIn_notMem_priorRegsB P des r i)
        (fun a ha => by
          obtain ⟨j, rfl, hle, hpat⟩ :=
            LAppLemma10Aux.priorRegsB_insert_mask P des r hiB a (Finset.mem_insert_of_mem ha)
          exact ⟨j, rfl, by simp [LC.boxMask, hle, hpat]⟩) _
  c_uSupp i r := by
    unfold highC
    split_ifs with hi
    · exact (LC.uSupp_one _).smul _
    · have hiB : P.pattern i = true := Bool.eq_true_of_not_eq_false hi
      exact LAppLemma10Aux.uSupp_transNormalizer (by simp [LC.boxMask])
        (slotIn_notMem_priorRegsB P des r i)
        (fun a ha => by
          obtain ⟨j, rfl, hle, hpat⟩ :=
            LAppLemma10Aux.priorRegsB_insert_mask P des r hiB a (Finset.mem_insert_of_mem ha)
          exact ⟨j, rfl, by simp [LC.boxMask, hle, hpat]⟩) _
  c_comm_Cu i r := by
    unfold highC highCu
    split_ifs
    · exact (Commute.one_left _).smul_left _
    · exact transNormalizer_commute_weight (LC.wtEnvRegs P.L k) (slotIn_notMem_priorRegsB P des r i) _
  c_comm_op1 i r A := by
    unfold highC
    split_ifs
    · exact (Commute.one_left _).smul_left _
    · exact transNormalizer_commute_op1 (LC.wtEnvRegs P.L k) (slotIn_notMem_priorRegsB P des r i) _ A
  Cv_trace_ne_zero s r := LAppLemma10Aux.Cv_trace_ne_zero des P.pattern HP.a s r
  calib_u i r := highWeightData_calib_u P HP des hk hlam8 hc i r

/-! ### Exact identifications with `LAppMarkScore`, `LAppMarkW`, `LAppOutputNorms`, `LAppDerivUV`, `LAppDerivG` -/

variable (hk : 2 ≤ k) (hlam8 : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ)

private theorem highWeightData_Cu :
    (highWeightData P S HP des hk hlam8 hc).Cu = highCu P HP des := rfl

private theorem highWeightData_c :
    (highWeightData P S HP des hk hlam8 hc).c = highC P HP des := rfl

private theorem highWeightData_tails :
    (highWeightData P S HP des hk hlam8 hc).tails = none := rfl

private theorem highWeightData_dvW_eq (L : LC.PIdx k) (θ : LC.Theta2 k) :
    (highWeightData P S HP des hk hlam8 hc).dvW L θ = markDvW P S HP.p L θ := rfl

private theorem highWeightData_dvU_eq (H : LC.PIdx k) (θ : LC.Theta2 k) :
    (highWeightData P S HP des hk hlam8 hc).dvU H θ = derivDvU P S HP.p H θ := rfl

private theorem highWeightData_dvV_eq (H : LC.PIdx k) (θ : LC.Theta2 k) :
    (highWeightData P S HP des hk hlam8 hc).dvV H θ = derivDvV P S HP.p H θ := rfl

private theorem highWeightData_dvG_eq (L : LC.PIdx k) (θ : LC.Theta2 k) :
    (highWeightData P S HP des hk hlam8 hc).dvG L θ = derivDvG P S HP.p L θ := rfl

private theorem highWeightData_oEnv_eq (s : Fin P.L) (r : SampleSeq P.L des) :
    LC.envToRefEnv ((highWeightData P S HP des hk hlam8 hc).oEnv s r) =
      envRegOpRE (R := LC.Ref k) s (if r s = none then ordProj k else 0) := by
  rw [LC.WeightData.oEnv, highWeightData_tails]
  by_cases h : r s = none
  · simp only [h, ↓reduceIte]
    exact LAppLemma10Aux.envToRefEnv_wtOrdProjEnv s
  · simp only [h, ↓reduceIte]
    split_ifs with h'
    · exact absurd h' h
    · ext ⟨a, κ'⟩ ⟨b, κ⟩; simp [LC.envToRefEnv, envRegOpRE]

private theorem highWeightData_Jref_A_eq {s : Fin P.L} (hs : P.pattern s = false)
    (r : SampleSeq P.L des) :
    (highWeightData P S HP des hk hlam8 hc).Jref s r =
      Ji (LC.wtRefEnvRegs P.L k) des P.pattern HP.a s r .ref := by
  have hne : (TC.Addr.ref : TC.Addr P.L) ≠ .slotIn s := by simp
  rw [LC.WeightData.Jref, highWeightData_c, highWeightData_Cu]
  simp only [highC, highCu, hs, ↓reduceIte, Matrix.smul_mul, Matrix.one_mul,
    LC.envToRefEnv_smul, Ji, sampleJ, ci]
  rw [← LC.wtRefEnvRegs_op1_slotIn s _, (LC.wtRefEnvRegs P.L k).op1_mul_op2_right hne,
    (LC.wtRefEnvRegs P.L k).op2_mul_op1_right hne]

private theorem highWeightData_Jref_B_eq {t : Fin P.L} (ht : P.pattern t = true)
    (r : SampleSeq P.L des) :
    (highWeightData P S HP des hk hlam8 hc).Jref t r =
      transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des (cs.lam / HP.β) t r := by
  have ⟨hC, hc'⟩ := LAppLemma10Aux.envToRefEnv_trans_parts (k := k) (Y := .slotIn t)
    (Q := priorRegsB P des r t) ⟨t, Or.inl rfl⟩
    (fun a ha => by
      obtain ⟨j, rfl, _, _⟩ :=
        LAppLemma10Aux.priorRegsB_insert_mask P des r ht a (Finset.mem_insert_of_mem ha)
      exact ⟨j, Or.inl rfl⟩) (cs.lam / HP.β)
  have hne : (TC.Addr.ref : TC.Addr P.L) ≠ .slotIn t := by simp
  set ℛ := LC.wtRefEnvRegs P.L k
  set c := transNormalizer ℛ (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β)
  set C := transferWeight ℛ (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β)
  have hCproj : Commute C (ℛ.op2 .ref (.slotIn t) 1) := by
    rw [ℛ.op2_one hne]
    exact (commute_op1_of_mem_permSpan ℛ
      (by simp [hne, ref_notMem_priorRegsB P des r t] :
        TC.Addr.ref ∉ insert (.slotIn t) (priorRegsB P des r t))
      (pt_weight_mem ℛ (slotIn_notMem_priorRegsB P des r t) (cs.lam / HP.β)) 1).mul_right
      (transferWeight_commute_op1_one ℛ (slotIn_notMem_priorRegsB P des r t) (cs.lam / HP.β))
  rw [LC.WeightData.Jref, highWeightData_c, highWeightData_Cu, transJRef]
  change LC.envToRefEnv (highC P HP des t r * highCu P HP des t r) *
      ℛ.op2 .ref (.slotIn t) (LC.bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1) *
      LC.envToRefEnv (highCu P HP des t r) =
    transJ ℛ .ref (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β) * ℛ.op2 .ref (.slotIn t) 1
  simp only [highC, highCu, ht, Bool.true_eq_false, ↓reduceIte, LC.envToRefEnv_mul, hc', hC, transJ]
  have hbell : (ℛ.bellAt .ref (.slotIn t) - (4 ^ k : ℂ)⁻¹ • 1) * ℛ.op2 .ref (.slotIn t) 1 =
      ℛ.op2 .ref (.slotIn t) (LC.bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1) := by
    rw [TC.Regs.bellAt, sub_mul, smul_mul_assoc, one_mul, ← ℛ.op2_mul hne, mul_one,
      ← ℛ.op2_smul, ← ℛ.op2_sub]
  calc c * C * ℛ.op2 .ref (.slotIn t) (LC.bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1) * C
      = c * (C * ((ℛ.bellAt .ref (.slotIn t) - (4 ^ k : ℂ)⁻¹ • 1) * ℛ.op2 .ref (.slotIn t) 1) * C) := by
        rw [hbell]; simp only [Matrix.mul_assoc]
    _ = c * (C * (ℛ.bellAt .ref (.slotIn t) - (4 ^ k : ℂ)⁻¹ • 1) * (C * ℛ.op2 .ref (.slotIn t) 1)) := by
        simp only [Matrix.mul_assoc, hCproj.symm.eq]
    _ = c * (C * (ℛ.bellAt .ref (.slotIn t) - (4 ^ k : ℂ)⁻¹ • 1) * C) * ℛ.op2 .ref (.slotIn t) 1 := by
        simp only [Matrix.mul_assoc]

private theorem highWeightData_Jout_A_eq {s : Fin P.L} (hs : P.pattern s = false)
    (r : SampleSeq P.L des) :
    (highWeightData P S HP des hk hlam8 hc).Jout s r =
      Ji (LC.outRegs P S) des P.pattern HP.a s r .out := by
  have hne : (TC.Addr.out : TC.Addr P.L) ≠ .slotIn s := by simp
  rw [LC.WeightData.Jout, highWeightData_c, highWeightData_Cu,
    ← LAppLemma10Aux.wtOutRegs_eq_outRegs]
  simp only [highC, highCu, hs, ↓reduceIte, Matrix.smul_mul, Matrix.one_mul,
    LC.envToRefEnv_smul, LC.lift_smul, Ji, sampleJ, ci]
  rw [← LC.wtRefEnvRegs_op1_slotIn s _,
    ← LC.wtOutRegs_op1_of_ne_out P S (show (TC.Addr.slotIn s : TC.Addr P.L) ≠ .out by simp),
    (LC.wtOutRegs P S).op1_mul_op2_right hne,
    (LC.wtOutRegs P S).op2_mul_op1_right hne]

private theorem highWeightData_Jout_B_eq {t : Fin P.L} (ht : P.pattern t = true)
    (r : SampleSeq P.L des) :
    (highWeightData P S HP des hk hlam8 hc).Jout t r =
      transJOut P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
        TC.Lens.Lawful.whole.fst.snd des (cs.lam / HP.β) .out t r := by
  have ⟨hC1, hc1⟩ := LAppLemma10Aux.envToRefEnv_trans_parts (k := k) (Y := .slotIn t)
    (Q := priorRegsB P des r t) ⟨t, Or.inl rfl⟩
    (fun a ha => by
      obtain ⟨j, rfl, _, _⟩ :=
        LAppLemma10Aux.priorRegsB_insert_mask P des r ht a (Finset.mem_insert_of_mem ha)
      exact ⟨j, Or.inl rfl⟩) (cs.lam / HP.β)
  have ⟨hC2, hc2⟩ := LAppLemma10Aux.lift_trans_parts P S (Y := .slotIn t)
    (Q := priorRegsB P des r t) (by simp) (out_notMem_priorRegsB P des r t) (cs.lam / HP.β)
  have hne : (TC.Addr.out : TC.Addr P.L) ≠ .slotIn t := by simp
  set ℛ := LC.wtOutRegs P S
  set c := transNormalizer ℛ (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β)
  set C := transferWeight ℛ (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β)
  have hCproj : Commute C (ℛ.op2 .out (.slotIn t) 1) := by
    rw [ℛ.op2_one hne]
    exact (commute_op1_of_mem_permSpan ℛ
      (by simp [hne, out_notMem_priorRegsB P des r t] :
        TC.Addr.out ∉ insert (.slotIn t) (priorRegsB P des r t))
      (pt_weight_mem ℛ (slotIn_notMem_priorRegsB P des r t) (cs.lam / HP.β)) 1).mul_right
      (transferWeight_commute_op1_one ℛ (slotIn_notMem_priorRegsB P des r t) (cs.lam / HP.β))
  rw [LC.WeightData.Jout, highWeightData_c, highWeightData_Cu, transJOut]
  change LC.lift P (LC.envToRefEnv (highC P HP des t r * highCu P HP des t r)) *
      ℛ.op2 .out (.slotIn t) (LC.bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1) *
      LC.lift P (LC.envToRefEnv (highCu P HP des t r)) =
    transJ ℛ .out (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β) * ℛ.op2 .out (.slotIn t) 1
  simp only [highC, highCu, ht, Bool.true_eq_false, ↓reduceIte, LC.envToRefEnv_mul, LC.lift_mul,
    hc1, hC1, hc2, hC2, transJ]
  have hbell : (ℛ.bellAt .out (.slotIn t) - (4 ^ k : ℂ)⁻¹ • 1) * ℛ.op2 .out (.slotIn t) 1 =
      ℛ.op2 .out (.slotIn t) (LC.bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1) := by
    rw [TC.Regs.bellAt, sub_mul, smul_mul_assoc, one_mul, ← ℛ.op2_mul hne, mul_one,
      ← ℛ.op2_smul, ← ℛ.op2_sub]
  calc c * C * ℛ.op2 .out (.slotIn t) (LC.bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1) * C
      = c * (C * ((ℛ.bellAt .out (.slotIn t) - (4 ^ k : ℂ)⁻¹ • 1) * ℛ.op2 .out (.slotIn t) 1) * C) := by
        rw [hbell]; simp only [Matrix.mul_assoc]
    _ = c * (C * (ℛ.bellAt .out (.slotIn t) - (4 ^ k : ℂ)⁻¹ • 1) * (C * ℛ.op2 .out (.slotIn t) 1)) := by
        simp only [Matrix.mul_assoc, hCproj.symm.eq]
    _ = c * (C * (ℛ.bellAt .out (.slotIn t) - (4 ^ k : ℂ)⁻¹ • 1) * C) * ℛ.op2 .out (.slotIn t) 1 := by
        simp only [Matrix.mul_assoc]

private theorem highWeightData_Est_eq (s t : Fin P.L) (r : SampleSeq P.L des) :
    LC.envToRefEnv ((highWeightData P S HP des hk hlam8 hc).Est s t r) =
      EstSample (LC.wtRefEnvRegs P.L k) des P.pattern HP.a s t r := by
  have hR : (highWeightData P S HP des hk hlam8 hc).Rs s r = Rv des P.pattern HP.a s r :=
    LAppLemma10Aux.Rs_eq_normWeight (Cv_posDef des P.pattern HP.a s r)
  simp only [LC.WeightData.Est, LC.envToRefEnv_mul, hR, EstSample, sampleE, Rv, TC.Regs.bellAt]
  rw [LAppLemma10Aux.envToRefEnv_op1_slot ⟨s, Or.inr rfl⟩,
    LAppLemma10Aux.envToRefEnv_op2_slot ⟨s, Or.inr rfl⟩ ⟨t, Or.inr rfl⟩]

private theorem highWeightData_Ui_A_eq {s : Fin P.L} (hs : P.pattern s = false)
    (r : SampleSeq P.L des) (M : CMatrix (TC.Dat k)) :
    LC.envToRefEnv ((highWeightData P S HP des hk hlam8 hc).Ui s r M) =
      (LC.wtRefEnvRegs P.L k).op1 (.slotIn s) (Ui des P.pattern HP.a s r M) := by
  rw [LC.WeightData.Ui, highWeightData_c, highWeightData_Cu]
  simp only [highC, highCu, hs, ↓reduceIte, Matrix.smul_mul, Matrix.one_mul,
    ← (LC.wtEnvRegs P.L k).op1_mul, LC.envToRefEnv_smul, LC.wtRefEnvRegs_op1_slotIn,
    Ui, calibU, ci, (LC.wtRefEnvRegs P.L k).op1_smul]

private theorem highWeightData_Ui_B_eq {t : Fin P.L} (ht : P.pattern t = true)
    (r : SampleSeq P.L des) (M : CMatrix (TC.Dat k)) :
    LC.envToRefEnv ((highWeightData P S HP des hk hlam8 hc).Ui t r M) =
      transURef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des (cs.lam / HP.β) t r M := by
  have ⟨hC, hc'⟩ := LAppLemma10Aux.envToRefEnv_trans_parts (k := k) (Y := .slotIn t)
    (Q := priorRegsB P des r t) ⟨t, Or.inl rfl⟩
    (fun a ha => by
      obtain ⟨j, rfl, _, _⟩ :=
        LAppLemma10Aux.priorRegsB_insert_mask P des r ht a (Finset.mem_insert_of_mem ha)
      exact ⟨j, Or.inl rfl⟩) (cs.lam / HP.β)
  rw [LC.WeightData.Ui, highWeightData_c, highWeightData_Cu, transURef]
  change LC.envToRefEnv (highC P HP des t r * highCu P HP des t r *
      (LC.wtEnvRegs P.L k).op1 (.slotIn t) M * highCu P HP des t r) =
    transU (LC.wtRefEnvRegs P.L k) (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β) M
  simp only [highC, highCu, ht, Bool.true_eq_false, ↓reduceIte,
    LC.envToRefEnv_mul, hc', hC, ← LC.wtRefEnvRegs_op1_slotIn, transU, Matrix.mul_assoc]

private theorem highWeightData_Ds_eq (s : Fin P.L) (r : SampleSeq P.L des) (M : CMatrix (TC.Dat k)) :
    LC.envToRefEnv ((highWeightData P S HP des hk hlam8 hc).Ds s r M) =
      (LC.wtRefEnvRegs P.L k).op1 (.slotOut s) (Ds des P.pattern HP.a s r M) := by
  have hR : (highWeightData P S HP des hk hlam8 hc).Rs s r = Rv des P.pattern HP.a s r :=
    LAppLemma10Aux.Rs_eq_normWeight (Cv_posDef des P.pattern HP.a s r)
  simp only [LC.WeightData.Ds, hR, LC.wtRefEnvRegs_op1_slotOut, Ds, calibD, Rv]

private theorem highWeightData_sampOut_eq (r : SampleSeq P.L des) :
    (highWeightData P S HP des hk hlam8 hc).sampOut r =
      devOut P (LC.Ref k) (sampleDevice P.L des) r := by
  ext ⟨o', r', κ'⟩ ⟨o, r₀, κ⟩
  simp only [LC.WeightData.sampOut, LC.WeightData.sampRefEnv, LC.WeightData.sampEnv,
    LC.WeightData.sampEnvSet, highWeightData, LC.lift_apply, LC.envToRefEnv,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Finset.mem_univ, ↓reduceIte,
    devOut, sampleDevice]
  by_cases ho : o' = o <;> by_cases hr : r' = r₀ <;> simp [ho, hr]

private theorem highWeightData_sampRefEnv_eq (r : SampleSeq P.L des) :
    (highWeightData P S HP des hk hlam8 hc).sampRefEnv r =
      devOutRef (LC.Ref k) P.L des r := by
  ext ⟨r', κ'⟩ ⟨r₀, κ⟩
  simp only [LC.WeightData.sampRefEnv, LC.WeightData.sampEnv, LC.WeightData.sampEnvSet,
    highWeightData, LC.envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    Finset.mem_univ, ↓reduceIte, devOutRef]

private theorem highWeightData_compressOut_eq
    (f : SampleSeq P.L des → CMatrix (LC.OmegaOut2 P k)) :
    (highWeightData P S HP des hk hlam8 hc).compressOut f =
      ∑ r : SampleSeq P.L des,
        (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ * f r *
          devOut P (LC.Ref k) (sampleDevice P.L des) r := by
  rw [LC.WeightData.compressOut]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [highWeightData_sampOut_eq P S HP des hk hlam8 hc r]

private theorem highWeightData_compressRefEnv_eq
    (f : SampleSeq P.L des → CMatrix (LC.RefEnv2 P.L k)) :
    (highWeightData P S HP des hk hlam8 hc).compressRefEnv f =
      ∑ r : SampleSeq P.L des,
        (devOutRef (LC.Ref k) P.L des r)ᴴ * f r * devOutRef (LC.Ref k) P.L des r := by
  rw [LC.WeightData.compressRefEnv]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [highWeightData_sampRefEnv_eq P S HP des hk hlam8 hc r]

/-- `W.MW` equals `LAppMarkScore.weightedMarkTest`. -/
theorem highWeightData_MW_eq :
    (highWeightData P S HP des hk hlam8 hc).MW = weightedMarkTest P S des HP.a := by
  rw [LC.WeightData.MW, weightedMarkTest, LAppLemma10Aux.wtCtrlBotProj_zero_eq,
    highWeightData_compressOut_eq P S HP des hk hlam8 hc]
  refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
  refine congrArg (fun M => (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ * M *
    devOut P (LC.Ref k) (sampleDevice P.L des) r) ?_
  rw [weightedMarkSum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsA : P.pattern s = false := (Finset.mem_filter.mp hs).2
  rw [LC.lift_mul, LAppLemma10Aux.envToRefEnv_wtMarkSignEnv,
    highWeightData_Jref_A_eq P S HP des hk hlam8 hc hsA r]
  have hJ : LC.lift P (Ji (LC.wtRefEnvRegs P.L k) des P.pattern HP.a s r .ref) =
      Ji (LC.outRegs P S) des P.pattern HP.a s r .ref := by
    rw [← LAppLemma10Aux.wtOutRegs_eq_outRegs]
    simp only [Ji, sampleJ, LC.lift_smul,
      ← LC.wtOutRegs_op2_of_ne_out P S (show (TC.Addr.ref : TC.Addr P.L) ≠ .out by simp)
        (show (TC.Addr.slotIn s : TC.Addr P.L) ≠ .out by simp)]
  rw [hJ, ← LAppLemma10Aux.wtOutRegs_eq_outRegs, TC.Regs.bellAt]

/-- `W.aStar` equals `LAppMarkScore.aStarMark` (using `weightedScorePt_eq_of_corr` and
`ctrlBotOut_mul_wtCorr_conjTranspose`). -/
theorem highWeightData_aStar_eq :
    (highWeightData P S HP des hk hlam8 hc).aStar = aStarMark P S des HP.a HP.p := by
  rw [LC.WeightData.aStar, aStarMark]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  rw [highWeightData_MW_eq P S HP des hk hlam8 hc]
  exact weightedScorePt_eq_of_corr P S des HP.a HP.p θ (LC.wtCorr S false θ)
    (LAppLemma10Aux.ctrlBotOut_mul_wtCorr_conjTranspose S θ)

/-- `W.DW θ` equals `LAppMarkW.markDW`. -/
theorem highWeightData_DW_eq (θ : LC.Theta2 k) :
    (highWeightData P S HP des hk hlam8 hc).DW θ = markDW P S des HP.a HP.p θ := by
  rw [LC.WeightData.DW, markDW]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [highWeightData_dvW_eq P S HP des hk hlam8 hc L θ]
  refine congrArg (fun M => LC.lift P M *ᵥ markDvW P S HP.p L θ) ?_
  rw [LC.WeightData.BL, BL]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [LC.WeightData.BW, markBW]
  split_ifs with hs
  · rw [highWeightData_compressRefEnv_eq P S HP des hk hlam8 hc]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [markBW_r, hs, ↓reduceIte, LAppLemma10Aux.envToRefEnv_wtMarkSignEnv,
      highWeightData_Jref_A_eq P S HP des hk hlam8 hc hs r]
    have hdev : devOutRef (LC.Ref k) P.L des r = devOutRefEnv P.L des r := by
      ext ⟨r', κ'⟩ ⟨r₀, κ⟩
      simp [devOutRef, devOutRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
    rw [hdev, ← LAppLemma10Aux.wtRefEnvRegs_eq_markW]
  · rfl

/-- On `W.wFirst θ`, `W.Mfirst` agrees with `LAppOutputNorms.MfirstOp` (with
`Pout = outRefOp (wtCtrlPathProj S 0)` and `θ = cs.lam / HP.β`). -/
theorem highWeightData_Mfirst_mulVec_eq (θ : LC.Theta2 k) :
    let W := highWeightData P S HP des hk hlam8 hc
    W.Mfirst *ᵥ W.wFirst θ =
      MfirstOp P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
        TC.Lens.Lawful.whole.fst.snd des HP.a (cs.lam / HP.β)
        (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCtrlPathProj S 0)) *ᵥ W.wFirst θ := by
  intro W
  rw [LC.WeightData.Mfirst, MfirstOp, highWeightData_compressOut_eq P S HP des hk hlam8 hc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine congrArg _ ?_
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine congrArg _ ?_
  set v := devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ W.wFirst θ
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec, LC.slotsA, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hsA : P.pattern s = false
  swap
  · simp [hsA]
  by_cases hrs : r s = none
  · simp only [hsA, hrs, and_self, ↓reduceIte]
    rw [Matrix.sum_mulVec, Matrix.sum_mulVec]
    have hfilt : (Finset.univ.filter fun t : Fin P.L => P.pattern t = true ∧ (s : ℕ) < t) ⊇
        (Finset.univ.filter fun t : Fin P.L => P.pattern t = true ∧ r t = none ∧ s < t) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.1, ht.2.2⟩
    rw [← Finset.sum_subset hfilt]
    · refine Finset.sum_congr rfl fun t ht => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have htB : P.pattern t = true := ht.1
      have hrt : r t = none := ht.2.1
      rw [Matrix.smul_mulVec, Matrix.smul_mulVec]
      refine congrArg _ ?_
      have hOs : LC.lift P (LC.envToRefEnv (W.oEnv s r)) =
          envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) s (ordProj k) := by
        rw [highWeightData_oEnv_eq P S HP des hk hlam8 hc s r, if_pos hrs,
          LAppLemma10Aux.lift_envRegOpRE']
      have hOt : LC.lift P (LC.envToRefEnv (W.oEnv t r)) =
          envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) t (ordProj k) := by
        rw [highWeightData_oEnv_eq P S HP des hk hlam8 hc t r, if_pos hrt,
          LAppLemma10Aux.lift_envRegOpRE']
      have hSs : LC.lift P (LC.envToRefEnv (LC.wtOrdSignEnv (k := k) s)) = slotSignOpCfg (k := k) s := by
        rw [LAppLemma10Aux.envToRefEnv_wtOrdSignEnv, LAppLemma10Aux.lift_envRegOpRE']; rfl
      have hSt : LC.lift P (LC.envToRefEnv (LC.wtOrdSignEnv (k := k) t)) = slotSignOpCfg (k := k) t := by
        rw [LAppLemma10Aux.envToRefEnv_wtOrdSignEnv, LAppLemma10Aux.lift_envRegOpRE']; rfl
      have hJs : LC.lift P (W.Jref s r) =
          Ji (LC.outRegs P S) des P.pattern HP.a s r .ref := by
        rw [highWeightData_Jref_A_eq P S HP des hk hlam8 hc hsA r,
          ← LAppLemma10Aux.wtOutRegs_eq_outRegs]
        simp only [Ji, sampleJ, LC.lift_smul,
          ← LC.wtOutRegs_op2_of_ne_out P S (show (TC.Addr.ref : TC.Addr P.L) ≠ .out by simp)
            (show (TC.Addr.slotIn s : TC.Addr P.L) ≠ .out by simp)]
      have hJt : W.Jout t r =
          transJOut P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
            TC.Lens.Lawful.whole.fst.snd des (cs.lam / HP.β) .out t r :=
        highWeightData_Jout_B_eq P S HP des hk hlam8 hc htB r
      have hEst : LC.lift P (LC.envToRefEnv (W.Est s t r)) =
          EstSample (LC.outRegs P S) des P.pattern HP.a s t r := by
        rw [highWeightData_Est_eq P S HP des hk hlam8 hc s t r,
          ← LAppLemma10Aux.wtOutRegs_eq_outRegs]
        simp only [EstSample, sampleE, TC.Regs.bellAt, LC.lift_mul,
          ← LC.wtOutRegs_op1_of_ne_out P S (show (TC.Addr.slotOut s : TC.Addr P.L) ≠ .out by simp),
          ← LC.wtOutRegs_op2_of_ne_out P S (show (TC.Addr.slotOut s : TC.Addr P.L) ≠ .out by simp)
            (show (TC.Addr.slotOut t : TC.Addr P.L) ≠ .out by simp)]
      simp only [LC.envToRefEnv_mul, LC.lift_mul, hOs, hOt, hSs, hSt, hJs, hJt, hEst]
      set Ps := envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) s (ordProj k)
      set Pt := envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) t (ordProj k)
      set Qs := ordSideOp P (LC.Ref k) k s
      set Qt := ordSideOp P (LC.Ref k) k t
      set Ss := slotSignOpCfg (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) s
      set St := slotSignOpCfg (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) t
      set Js := Ji (LC.outRegs P S) des P.pattern HP.a s r .ref
      set Jt := transJOut P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
        TC.Lens.Lawful.whole.fst.snd des (cs.lam / HP.β) .out t r
      set E := EstSample (LC.outRegs P S) des P.pattern HP.a s t r
      have ⟨hPs_op1, hQs_op1⟩ := LAppLemma10Aux.commute_diag_ord_outRegs S s
      have ⟨hPt_op1, hQt_op1⟩ := LAppLemma10Aux.commute_diag_ord_outRegs S t
      have hcTail : ∀ (M : CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))),
          (∀ a A, Commute M ((LC.outRegs P S).op1 a A)) → Commute M (Js * Jt * E) := fun M hM => by
        have h1 : Commute M Js := by
          dsimp only [Js, Ji, sampleJ]
          exact (LAppLemma10Aux.commute_diag_op2 S hM (by simp) _).smul_right _
        have h2 : Commute M Jt :=
          LAppLemma10Aux.commute_diag_transJ S hM
            (fun a ha => by
              obtain ⟨j, rfl, _, _⟩ :=
                LAppLemma10Aux.priorRegsB_insert_mask P des r htB a (Finset.mem_insert_of_mem ha)
              exact fun he => slotIn_notMem_priorRegsB P des r t (by
                have hjt := TC.Addr.slotIn.inj he; subst hjt; exact ha))
            (by simp) (cs.lam / HP.β)
        have h3 : Commute M E := by
          dsimp only [E, EstSample, sampleE, TC.Regs.bellAt]
          have hst : s ≠ t := ne_of_lt ht.2.2
          exact ((hM _ _).mul_right
            (LAppLemma10Aux.commute_diag_op2 S hM (fun h => hst (TC.Addr.slotOut.inj h)) _)).mul_right
            (hM _ _)
        exact (h1.mul_right h2).mul_right h3
      have hPs_tail := hcTail Ps hPs_op1
      have hQs_tail := hcTail Qs hQs_op1
      have hPt_tail := hcTail Pt hPt_op1
      have hQt_tail := hcTail Qt hQt_op1
      have hPs_sig : Commute Ps (Ss * St) :=
        (LAppLemma10Aux.commute_envRegOp_ord_pair s s _ _ fun _ =>
          LAppLemma10Aux.ordProj_commute_ordSignOp).mul_right
        (LAppLemma10Aux.commute_envRegOp_ord_pair s t _ _ fun h => absurd h (ne_of_lt ht.2.2))
      have hQs_sig : Commute Qs (Ss * St) :=
        (LAppLemma10Aux.commute_envRegOp_ord_pair s s _ _ fun _ =>
          LAppLemma10Aux.ordPairOp_one_commute_ordSignOp _).mul_right
        (LAppLemma10Aux.commute_envRegOp_ord_pair s t _ _ fun h => absurd h (ne_of_lt ht.2.2))
      have hPt_sig : Commute Pt (Ss * St) :=
        (LAppLemma10Aux.commute_envRegOp_ord_pair t s _ _ fun h => absurd h (ne_of_gt ht.2.2)).mul_right
        (LAppLemma10Aux.commute_envRegOp_ord_pair t t _ _ fun _ =>
          LAppLemma10Aux.ordProj_commute_ordSignOp)
      have hQt_sig : Commute Qt (Ss * St) :=
        (LAppLemma10Aux.commute_envRegOp_ord_pair t s _ _ fun h => absurd h (ne_of_gt ht.2.2)).mul_right
        (LAppLemma10Aux.commute_envRegOp_ord_pair t t _ _ fun _ =>
          LAppLemma10Aux.ordPairOp_one_commute_ordSignOp _)
      have hPs_Qt : Commute Ps Qt :=
        LAppLemma10Aux.commute_envRegOp_ord_pair s t _ _ fun h => absurd h (ne_of_lt ht.2.2)
      have hQs_Qt : Commute Qs Qt :=
        LAppLemma10Aux.commute_envRegOp_ord_pair s t _ _ fun h => absurd h (ne_of_lt ht.2.2)
      have hrep_s : Ps *ᵥ v = Qs *ᵥ v :=
        LAppLemma10Aux.ordProj_mulVec_corr_final_eq S des HP.p false θ r s
      have hrep_t : Pt *ᵥ v = Qt *ᵥ v :=
        LAppLemma10Aux.ordProj_mulVec_corr_final_eq S des HP.p false θ r t
      have hSs_eq : slotSignOp P (LC.Ref k) s = Ss := rfl
      have hSt_eq : slotSignOp P (LC.Ref k) t = St := rfl
      have hcfg : TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
          (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
          TC.Lens.Lawful.whole.fst.snd = LC.outRegs P S := rfl
      rw [hSs_eq, hSt_eq, hcfg]
      rw [show Ps * Pt * Ss * St * Js * Jt * E = Ps * (Pt * ((Ss * St) * (Js * Jt * E))) by
          simp only [Matrix.mul_assoc],
        show Qs * Qt * Ss * St * Js * Jt * E = Qs * (Qt * ((Ss * St) * (Js * Jt * E))) by
          simp only [Matrix.mul_assoc]]
      exact LAppLemma10Aux.swap_ord_pair Ps Pt Qs Qt (Ss * St) (Js * Jt * E) v
        hPs_sig hPs_tail hQs_sig hQs_tail hPt_sig hPt_tail hQt_sig hQt_tail
        hPs_Qt hQs_Qt hrep_s hrep_t
    · intro t ht hnot
      have hrt : r t ≠ none := fun hn => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht.1, hn, ht.2⟩)
      rw [LC.envToRefEnv_mul, LC.lift_mul, LC.envToRefEnv_mul, LC.lift_mul,
        LC.envToRefEnv_mul, LC.lift_mul,
        highWeightData_oEnv_eq P S HP des hk hlam8 hc t r, if_neg hrt,
        LAppLemma10Aux.envRegOpRE_zero]
      simp [LC.lift]
  · simp only [hrs, hsA, and_false, ↓reduceIte]
    rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [LC.envToRefEnv_mul, LC.lift_mul, LC.envToRefEnv_mul, LC.lift_mul,
      LC.envToRefEnv_mul, LC.lift_mul,
      highWeightData_oEnv_eq P S HP des hk hlam8 hc s r, if_neg hrs,
      LAppLemma10Aux.envRegOpRE_zero]
    simp [LC.lift]

/-- On `W.wSecond θ`, `W.Msecond` agrees with `LAppOutputNorms.MsecondOp` (with
`Pout = outRefOp (wtCtrlPathProj S 1)` and `θ = cs.lam / HP.β`). -/
theorem highWeightData_Msecond_mulVec_eq (θ : LC.Theta2 k) :
    let W := highWeightData P S HP des hk hlam8 hc
    W.Msecond *ᵥ W.wSecond θ =
      MsecondOp P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
        TC.Lens.Lawful.whole.fst.snd des HP.a (cs.lam / HP.β)
        (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCtrlPathProj S 1)) *ᵥ W.wSecond θ := by
  intro W
  rw [LC.WeightData.Msecond, MsecondOp, highWeightData_compressOut_eq P S HP des hk hlam8 hc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine congrArg _ ?_
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine congrArg _ ?_
  set v := devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ W.wSecond θ
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec, LC.slotsA, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hsA : P.pattern s = false
  swap
  · simp [hsA]
  by_cases hrs : r s = none
  · simp only [hsA, hrs, and_self, ↓reduceIte]
    rw [Matrix.sum_mulVec, Matrix.sum_mulVec]
    have hfilt : (Finset.univ.filter fun t : Fin P.L => P.pattern t = true ∧ (s : ℕ) < t) ⊇
        (Finset.univ.filter fun t : Fin P.L => P.pattern t = true ∧ r t = none ∧ s < t) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.1, ht.2.2⟩
    rw [← Finset.sum_subset hfilt]
    · refine Finset.sum_congr rfl fun t ht => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have htB : P.pattern t = true := ht.1
      have hrt : r t = none := ht.2.1
      rw [Matrix.smul_mulVec, Matrix.smul_mulVec]
      refine congrArg _ ?_
      have hOs : LC.lift P (LC.envToRefEnv (W.oEnv s r)) =
          envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) s (ordProj k) := by
        rw [highWeightData_oEnv_eq P S HP des hk hlam8 hc s r, if_pos hrs,
          LAppLemma10Aux.lift_envRegOpRE']
      have hOt : LC.lift P (LC.envToRefEnv (W.oEnv t r)) =
          envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) t (ordProj k) := by
        rw [highWeightData_oEnv_eq P S HP des hk hlam8 hc t r, if_pos hrt,
          LAppLemma10Aux.lift_envRegOpRE']
      have hSs : LC.lift P (LC.envToRefEnv (LC.wtOrdSignEnv (k := k) s)) = slotSignOpCfg (k := k) s := by
        rw [LAppLemma10Aux.envToRefEnv_wtOrdSignEnv, LAppLemma10Aux.lift_envRegOpRE']; rfl
      have hSt : LC.lift P (LC.envToRefEnv (LC.wtOrdSignEnv (k := k) t)) = slotSignOpCfg (k := k) t := by
        rw [LAppLemma10Aux.envToRefEnv_wtOrdSignEnv, LAppLemma10Aux.lift_envRegOpRE']; rfl
      have hJs : W.Jout s r =
          Ji (LC.outRegs P S) des P.pattern HP.a s r .out :=
        highWeightData_Jout_A_eq P S HP des hk hlam8 hc hsA r
      have hJt : LC.lift P (W.Jref t r) =
          transJOut P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
            TC.Lens.Lawful.whole.fst.snd des (cs.lam / HP.β) .ref t r := by
        rw [highWeightData_Jref_B_eq P S HP des hk hlam8 hc htB r]
        exact lift_transJRef P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
          TC.Lens.Lawful.whole.fst.snd des (cs.lam / HP.β) t r
      have hEst : LC.lift P (LC.envToRefEnv (W.Est s t r)) =
          EstSample (LC.outRegs P S) des P.pattern HP.a s t r := by
        rw [highWeightData_Est_eq P S HP des hk hlam8 hc s t r,
          ← LAppLemma10Aux.wtOutRegs_eq_outRegs]
        simp only [EstSample, sampleE, TC.Regs.bellAt, LC.lift_mul,
          ← LC.wtOutRegs_op1_of_ne_out P S (show (TC.Addr.slotOut s : TC.Addr P.L) ≠ .out by simp),
          ← LC.wtOutRegs_op2_of_ne_out P S (show (TC.Addr.slotOut s : TC.Addr P.L) ≠ .out by simp)
            (show (TC.Addr.slotOut t : TC.Addr P.L) ≠ .out by simp)]
      simp only [LC.envToRefEnv_mul, LC.lift_mul, hOs, hOt, hSs, hSt, hJs, hJt, hEst]
      set Ps := envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) s (ordProj k)
      set Pt := envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) t (ordProj k)
      set Qs := ordSideOp P (LC.Ref k) k s
      set Qt := ordSideOp P (LC.Ref k) k t
      set Ss := slotSignOpCfg (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) s
      set St := slotSignOpCfg (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) t
      set Js := Ji (LC.outRegs P S) des P.pattern HP.a s r .out
      set Jt := transJOut P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
        TC.Lens.Lawful.whole.fst.snd des (cs.lam / HP.β) .ref t r
      set E := EstSample (LC.outRegs P S) des P.pattern HP.a s t r
      have ⟨hPs_op1, hQs_op1⟩ := LAppLemma10Aux.commute_diag_ord_outRegs S s
      have ⟨hPt_op1, hQt_op1⟩ := LAppLemma10Aux.commute_diag_ord_outRegs S t
      have hcTail : ∀ (M : CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))),
          (∀ a A, Commute M ((LC.outRegs P S).op1 a A)) → Commute M (Js * Jt * E) := fun M hM => by
        have h1 : Commute M Js := by
          dsimp only [Js, Ji, sampleJ]
          exact (LAppLemma10Aux.commute_diag_op2 S hM (by simp) _).smul_right _
        have h2 : Commute M Jt :=
          LAppLemma10Aux.commute_diag_transJ S hM
            (fun a ha => by
              obtain ⟨j, rfl, _, _⟩ :=
                LAppLemma10Aux.priorRegsB_insert_mask P des r htB a (Finset.mem_insert_of_mem ha)
              exact fun he => slotIn_notMem_priorRegsB P des r t (by
                have hjt := TC.Addr.slotIn.inj he; subst hjt; exact ha))
            (by simp) (cs.lam / HP.β)
        have h3 : Commute M E := by
          dsimp only [E, EstSample, sampleE, TC.Regs.bellAt]
          have hst : s ≠ t := ne_of_lt ht.2.2
          exact ((hM _ _).mul_right
            (LAppLemma10Aux.commute_diag_op2 S hM (fun h => hst (TC.Addr.slotOut.inj h)) _)).mul_right
            (hM _ _)
        exact (h1.mul_right h2).mul_right h3
      have hPs_tail := hcTail Ps hPs_op1
      have hQs_tail := hcTail Qs hQs_op1
      have hPt_tail := hcTail Pt hPt_op1
      have hQt_tail := hcTail Qt hQt_op1
      have hPs_sig : Commute Ps (Ss * St) :=
        (LAppLemma10Aux.commute_envRegOp_ord_pair s s _ _ fun _ =>
          LAppLemma10Aux.ordProj_commute_ordSignOp).mul_right
        (LAppLemma10Aux.commute_envRegOp_ord_pair s t _ _ fun h => absurd h (ne_of_lt ht.2.2))
      have hQs_sig : Commute Qs (Ss * St) :=
        (LAppLemma10Aux.commute_envRegOp_ord_pair s s _ _ fun _ =>
          LAppLemma10Aux.ordPairOp_one_commute_ordSignOp _).mul_right
        (LAppLemma10Aux.commute_envRegOp_ord_pair s t _ _ fun h => absurd h (ne_of_lt ht.2.2))
      have hPt_sig : Commute Pt (Ss * St) :=
        (LAppLemma10Aux.commute_envRegOp_ord_pair t s _ _ fun h => absurd h (ne_of_gt ht.2.2)).mul_right
        (LAppLemma10Aux.commute_envRegOp_ord_pair t t _ _ fun _ =>
          LAppLemma10Aux.ordProj_commute_ordSignOp)
      have hQt_sig : Commute Qt (Ss * St) :=
        (LAppLemma10Aux.commute_envRegOp_ord_pair t s _ _ fun h => absurd h (ne_of_gt ht.2.2)).mul_right
        (LAppLemma10Aux.commute_envRegOp_ord_pair t t _ _ fun _ =>
          LAppLemma10Aux.ordPairOp_one_commute_ordSignOp _)
      have hPs_Qt : Commute Ps Qt :=
        LAppLemma10Aux.commute_envRegOp_ord_pair s t _ _ fun h => absurd h (ne_of_lt ht.2.2)
      have hQs_Qt : Commute Qs Qt :=
        LAppLemma10Aux.commute_envRegOp_ord_pair s t _ _ fun h => absurd h (ne_of_lt ht.2.2)
      have hrep_s : Ps *ᵥ v = Qs *ᵥ v :=
        LAppLemma10Aux.ordProj_mulVec_corr_final_eq S des HP.p true θ r s
      have hrep_t : Pt *ᵥ v = Qt *ᵥ v :=
        LAppLemma10Aux.ordProj_mulVec_corr_final_eq S des HP.p true θ r t
      have hSs_eq : slotSignOp P (LC.Ref k) s = Ss := rfl
      have hSt_eq : slotSignOp P (LC.Ref k) t = St := rfl
      have hcfg : TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
          (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
          TC.Lens.Lawful.whole.fst.snd = LC.outRegs P S := rfl
      rw [hSs_eq, hSt_eq, hcfg]
      rw [show Ps * Pt * Ss * St * Js * (Jt * E) = Ps * (Pt * ((Ss * St) * (Js * Jt * E))) by
          simp only [Matrix.mul_assoc],
        show Qs * Qt * Ss * St * Js * Jt * E = Qs * (Qt * ((Ss * St) * (Js * Jt * E))) by
          simp only [Matrix.mul_assoc]]
      exact LAppLemma10Aux.swap_ord_pair Ps Pt Qs Qt (Ss * St) (Js * Jt * E) v
        hPs_sig hPs_tail hQs_sig hQs_tail hPt_sig hPt_tail hQt_sig hQt_tail
        hPs_Qt hQs_Qt hrep_s hrep_t
    · intro t ht hnot
      have hrt : r t ≠ none := fun hn => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht.1, hn, ht.2⟩)
      rw [LC.envToRefEnv_mul, LC.lift_mul, LC.envToRefEnv_mul, LC.lift_mul,
        LC.envToRefEnv_mul, LC.lift_mul,
        highWeightData_oEnv_eq P S HP des hk hlam8 hc t r, if_neg hrt,
        LAppLemma10Aux.envRegOpRE_zero]
      simp [LC.lift]
  · simp only [hrs, hsA, and_false, ↓reduceIte]
    rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [LC.envToRefEnv_mul, LC.lift_mul, LC.envToRefEnv_mul, LC.lift_mul,
      LC.envToRefEnv_mul, LC.lift_mul,
      highWeightData_oEnv_eq P S HP des hk hlam8 hc s r, if_neg hrs,
      LAppLemma10Aux.envRegOpRE_zero]
    simp [LC.lift]

/-- `W.DU θ` equals `LAppDerivUV.derivDU`. -/
theorem highWeightData_DU_eq (θ : LC.Theta2 k) :
    (highWeightData P S HP des hk hlam8 hc).DU θ =
      derivDU P S des HP.a (cs.lam / HP.β) HP.p θ := by
  rw [LC.WeightData.DU, derivDU]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [highWeightData_dvU_eq P S HP des hk hlam8 hc H θ]
  refine congrArg (fun M => LC.lift P M *ᵥ derivDvU P S HP.p H θ) ?_
  rw [LC.WeightData.BUsum, derivBUsum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [LC.WeightData.BU, derivBU]
  split_ifs with ht
  · rw [highWeightData_compressRefEnv_eq P S HP des hk hlam8 hc]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine congrArg (fun M => (devOutRef (LC.Ref k) P.L des r)ᴴ * M *
      devOutRef (LC.Ref k) P.L des r) ?_
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsA : P.pattern s = false := (Finset.mem_filter.mp hs).2.1
    simp only [LC.envToRefEnv_mul, highWeightData_Ui_A_eq P S HP des hk hlam8 hc hsA r,
      highWeightData_Jref_B_eq P S HP des hk hlam8 hc ht r,
      highWeightData_Est_eq P S HP des hk hlam8 hc s t r,
      highWeightData_oEnv_eq P S HP des hk hlam8 hc s r,
      highWeightData_oEnv_eq P S HP des hk hlam8 hc t r,
      LAppLemma10Aux.envToRefEnv_wtOrdSignEnv]
    rw [← LAppLemma10Aux.wtRefEnvRegs_eq_uv]
  · rfl

/-- `W.DVG θ` equals `LAppDerivUV.derivDV + LAppDerivUV.derivDG`. -/
theorem highWeightData_DVG_eq (θ : LC.Theta2 k) :
    (highWeightData P S HP des hk hlam8 hc).DVG θ =
      derivDV P S des HP.a (cs.lam / HP.β) HP.p θ + derivDG P S des HP.a HP.p θ := by
  rw [LC.WeightData.DVG]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [LC.WeightData.DV, derivDV]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [highWeightData_dvV_eq P S HP des hk hlam8 hc H θ]
    refine congrArg (fun M => LC.lift P M *ᵥ derivDvV P S HP.p H θ) ?_
    rw [LC.WeightData.BVsum, derivBVsum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [LC.WeightData.BV, derivBV]
    split_ifs with ht
    · rw [highWeightData_compressRefEnv_eq P S HP des hk hlam8 hc]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine congrArg (fun M => (devOutRef (LC.Ref k) P.L des r)ᴴ * M *
        devOutRef (LC.Ref k) P.L des r) ?_
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsA : P.pattern s = false := (Finset.mem_filter.mp hs).2.1
      simp only [LC.envToRefEnv_mul, highWeightData_Jref_A_eq P S HP des hk hlam8 hc hsA r,
        highWeightData_Ui_B_eq P S HP des hk hlam8 hc ht r,
        highWeightData_Est_eq P S HP des hk hlam8 hc s t r,
        highWeightData_oEnv_eq P S HP des hk hlam8 hc s r,
        highWeightData_oEnv_eq P S HP des hk hlam8 hc t r,
        LAppLemma10Aux.envToRefEnv_wtOrdSignEnv]
      rw [← LAppLemma10Aux.wtRefEnvRegs_eq_uv]
      simp only [Matrix.mul_assoc]
    · rfl
  · rw [LC.WeightData.DG, derivDG]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [highWeightData_dvG_eq P S HP des hk hlam8 hc L θ]
    refine congrArg (fun M => LC.lift P M *ᵥ derivDvG P S HP.p L θ) ?_
    rw [LC.WeightData.BGsum, derivBGsum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [LC.WeightData.BG, derivBG]
    split_ifs with hs
    · rw [highWeightData_compressRefEnv_eq P S HP des hk hlam8 hc]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [LC.envToRefEnv_mul, highWeightData_Jref_A_eq P S HP des hk hlam8 hc hs r,
        highWeightData_Ds_eq P S HP des hk hlam8 hc s r,
        highWeightData_oEnv_eq P S HP des hk hlam8 hc s r,
        LAppLemma10Aux.envToRefEnv_wtOrdSignEnv]
      rw [← LAppLemma10Aux.wtRefEnvRegs_eq_uv]
    · rfl

end ConcreteWeightData

/-! ### Main theorems: `lemma10'` (`[H30]`) and `lemma10TwoList` (`TC.Lemma10TwoList`) -/

section Main

/-- **`lemma10'`** (plan `[H30]`, lower-bound appendix outline §5.4, Tier C outline Part 5.8): for
`n₀ ≤ 2^k`, every `HP : TC.HighParams lemma10Consts k`, every `S : TC.Sectors k D`, and every
protocol `P` with `CountLE HP.m HP.ℓ` and `ErrLE ε` (`ε ≤ lemma10C0 / (β b²)`), the concrete
`WeightData` `highWeightData` satisfies `p / 2 ≤ W.aStar`, `W.normW ≤ C √(p b)`,
`W.normSecond ≤ C b √β`, and `W.normFirst ≤ C b √β`. -/
theorem lemma10' :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (_ : P.CountLE HP.m HP.ℓ)
      (S : TC.Sectors k D) {ε : ℝ} (_ : 0 ≤ ε) (_ : P.ErrLE ε)
      (_ : ε ≤ lemma10C0 / (HP.β * HP.b ^ 2)),
      (n₀ : ℝ) ≤ (2 : ℝ) ^ k →
      ∃ W : LC.WeightData S HP.p P,
        HP.p / 2 ≤ W.aStar ∧
        W.normW ≤ lemma10C * Real.sqrt (HP.p * HP.b) ∧
        W.normSecond ≤ lemma10C * (HP.b * Real.sqrt HP.β) ∧
        W.normFirst ≤ lemma10C * (HP.b * Real.sqrt HP.β) := by
  obtain ⟨n_mark, hn_mark⟩ := weighted_score_ge (cs := lemma10Consts)
    (K_g := 40) (C_bad := 10) (c_bad := 5 / 2) (c₀ := lemma10C0)
    (by norm_num) (by norm_num) (by norm_num)
    lemma10Consts_lam_markScore lemma10Consts_δ_markScore le_rfl
  refine ⟨max n_mark 4, ?_⟩
  intro k D _ HP P hc S ε _ hP hεb hn₀
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ k :=
    (by exact_mod_cast le_max_right n_mark 4 : (4 : ℝ) ≤ _).trans hn₀
  have hk : 2 ≤ k := by
    by_contra hlt
    have hk1 : k ≤ 1 := by omega
    have hle : (2 : ℝ) ^ k ≤ 2 := by
      calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hk1
        _ = 2 := by norm_num
    linarith
  have hn_m : (n_mark : ℝ) ≤ (2 : ℝ) ^ k :=
    (by exact_mod_cast le_max_left n_mark 4 : (n_mark : ℝ) ≤ _).trans hn₀
  let des : Design (TC.Dat k) := Design.std (TC.Dat k)
  let W := highWeightData P S HP des hk lemma10Consts_lam_le_8 hc
  have hlam0 : 0 < lemma10Consts.lam := lemma10Consts.lam_pos
  have hlam1 : lemma10Consts.lam ≤ 1 := lemma10Consts_lam_le_8.trans (by norm_num)
  have hinv_le : 1 / lemma10Consts.lam ≤ 1 / lemma10Consts.lam ^ 2 := by
    rw [div_le_div_iff₀ hlam0 (pow_pos hlam0 2)]; nlinarith
  have hsqrt_inv_le : 1 / Real.sqrt lemma10Consts.lam ≤ 1 / lemma10Consts.lam ^ 2 := by
    have hs0 : 0 < Real.sqrt lemma10Consts.lam := Real.sqrt_pos.2 hlam0
    have hs1 : Real.sqrt lemma10Consts.lam ≤ 1 := by
      have : (Real.sqrt lemma10Consts.lam) ^ 2 ≤ 1 ^ 2 := by
        rw [Real.sq_sqrt hlam0.le]; linarith
      nlinarith
    rw [div_le_div_iff₀ hs0 (pow_pos hlam0 2)]
    have hlam_sq_le : lemma10Consts.lam ^ 2 ≤ Real.sqrt lemma10Consts.lam := by
      calc lemma10Consts.lam ^ 2 ≤ lemma10Consts.lam := by nlinarith
        _ = Real.sqrt lemma10Consts.lam * Real.sqrt lemma10Consts.lam :=
            (Real.mul_self_sqrt hlam0.le).symm
        _ ≤ 1 * Real.sqrt lemma10Consts.lam := mul_le_mul_of_nonneg_right hs1 hs0.le
        _ = Real.sqrt lemma10Consts.lam := one_mul _
    linarith
  have hsqrtβ : 1 ≤ Real.sqrt HP.β := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt HP.β := Real.sqrt_le_sqrt HP.one_le_β
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · rw [highWeightData_aStar_eq P S HP des hk lemma10Consts_lam_le_8 hc]
    refine hn_mark HP P hc S des hP hεb (Good des P.pattern HP.T₀ 40) ?_ ?_ hn_m
    · intro r hr s _
      simpa [Complex.ofReal_neg] using hr.1 .uA s
    · intro θ
      have hbad_enn : ENNReal.ofReal (badSampleMass P S des HP.p θ
            (Good des P.pattern HP.T₀ 40)) ≤
          ENNReal.ofReal (10 * Real.exp (-(1 / 16 : ℝ) * 40 * HP.b)) := by
        rw [badSampleMass_eq_toOuterMeasure P S des (LC.highP_mem_Icc HP) θ]
        exact bad_mass_le_exp_countLE P des (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ)
          (LC.boxA2_iso S (LC.highP_mem_Icc HP) ⟨by norm_num, by norm_num⟩ 0 0 θ)
          (LC.boxB2_iso S θ) (LC.basisInput S false) (LC.basisInput_norm S false)
          HP hc (by norm_num : (40 : ℝ) ≤ 40)
      have hbad1 : badSampleMass P S des HP.p θ (Good des P.pattern HP.T₀ 40) ≤
          10 * Real.exp (-(5 / 2 : ℝ) * HP.b) := by
        have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbad_enn
        exact h.trans_eq (by congr 1; ring_nf)
      have hb3 : 1 ≤ HP.b ^ 3 := one_le_pow₀ HP.one_le_b
      calc badSampleMass P S des HP.p θ (Good des P.pattern HP.T₀ 40)
          ≤ 10 * Real.exp (-(5 / 2 : ℝ) * HP.b) := hbad1
        _ ≤ 10 * HP.b ^ 3 * Real.exp (-(5 / 2 : ℝ) * HP.b) := by
            have : 0 ≤ Real.exp (-(5 / 2 : ℝ) * HP.b) := (Real.exp_pos _).le
            nlinarith
  · rw [LC.WeightData.normW]
    have hMW := highWeightData_MW_eq P S HP des hk lemma10Consts_lam_le_8 hc
    have hDW : W.DW = markDW P S des HP.a HP.p :=
      funext fun θ => highWeightData_DW_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
    rw [hMW, hDW]
    have hW := normW_le_of_unitary P S des HP hc lemma10Consts_lam_le_768
      (LC.wtCorrOut S false) (LAppLemma10Aux.wtCorrOut_unitary S false)
    refine hW.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    unfold lemma10C
    have h1 : 2600 / lemma10Consts.lam ≤ 2600 / lemma10Consts.lam ^ 2 := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_le (by norm_num : (0 : ℝ) ≤ 2600)
    have h2 : 2600 / lemma10Consts.lam ^ 2 ≤ 2 * (10 : ℝ) ^ 16 / lemma10Consts.lam ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    exact h1.trans h2
  · rw [LC.WeightData.normSecond]
    have hM2 : (fun θ => W.Msecond *ᵥ W.wSecond θ) = fun θ =>
        MsecondOp P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
          TC.Lens.Lawful.whole.fst.snd des HP.a (lemma10Consts.lam / HP.β)
          (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCtrlPathProj S 1)) *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k)
            (LC.wtCorrOut S true θ ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *ᵥ
            LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S true)) :=
      funext fun θ => highWeightData_Msecond_mulVec_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
    have hDU : W.DU = derivDU P S des HP.a (lemma10Consts.lam / HP.β) HP.p :=
      funext fun θ => highWeightData_DU_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
    rw [hM2, hDU]
    have h1 := output_second_le_L2_of_unitary P (uvOutDataLens S) (uvRefDataLens k)
      S.lens_lawful.snd.fst TC.Lens.Lawful.whole.fst.snd des HP hk hc lemma10Consts_lam_le_160
      S (LC.highP_mem_Icc HP) 0 0 (LC.basisInput S true) (LC.basisInput_norm S true)
      (LC.wtCtrlPathProj S 1) (LAppLemma10Aux.norm_wtCtrlPathProj_le S 1)
      (LC.wtCorrOut S true) (LAppLemma10Aux.wtCorrOut_unitary S true)
    have h2 := derivU_le P S des HP hk hc lemma10Consts_lam_le_160 (LC.highP_mem_Icc HP)
    have hb0 : 0 ≤ HP.b := HP.b_pos.le
    have h1' : (2 * (10 : ℝ) ^ 8 / lemma10Consts.lam) * HP.b ≤
        (2 * (10 : ℝ) ^ 8 / lemma10Consts.lam ^ 2) * (HP.b * Real.sqrt HP.β) := by
      have hc1 : 2 * (10 : ℝ) ^ 8 / lemma10Consts.lam ≤ 2 * (10 : ℝ) ^ 8 / lemma10Consts.lam ^ 2 := by
        simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left hinv_le (by positivity : (0 : ℝ) ≤ 2 * 10 ^ 8)
      have hb1 : HP.b ≤ HP.b * Real.sqrt HP.β := le_mul_of_one_le_right hb0 hsqrtβ
      exact mul_le_mul hc1 hb1 hb0 (by positivity)
    calc _ ≤ (2 * (10 : ℝ) ^ 8 / lemma10Consts.lam) * HP.b +
            (10 : ℝ) ^ 16 / lemma10Consts.lam ^ 2 * (HP.b * Real.sqrt HP.β) := add_le_add h1 h2
      _ ≤ (2 * (10 : ℝ) ^ 8 / lemma10Consts.lam ^ 2) * (HP.b * Real.sqrt HP.β) +
            (10 : ℝ) ^ 16 / lemma10Consts.lam ^ 2 * (HP.b * Real.sqrt HP.β) :=
          add_le_add h1' le_rfl
      _ = ((2 * (10 : ℝ) ^ 8 + (10 : ℝ) ^ 16) / lemma10Consts.lam ^ 2) * (HP.b * Real.sqrt HP.β) := by
          ring
      _ ≤ lemma10C * (HP.b * Real.sqrt HP.β) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          unfold lemma10C
          exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  · rw [LC.WeightData.normFirst]
    have hM1 : (fun θ => W.Mfirst *ᵥ W.wFirst θ) = fun θ =>
        MfirstOp P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
          TC.Lens.Lawful.whole.fst.snd des HP.a (lemma10Consts.lam / HP.β)
          (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCtrlPathProj S 0)) *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k)
            (LC.wtCorrOut S false θ ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *ᵥ
            LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false)) :=
      funext fun θ => highWeightData_Mfirst_mulVec_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
    have hDVG : W.DVG = fun θ =>
        derivDV P S des HP.a (lemma10Consts.lam / HP.β) HP.p θ +
          derivDG P S des HP.a HP.p θ :=
      funext fun θ => highWeightData_DVG_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
    rw [hM1, hDVG]
    have h1 := output_first_le_L2_of_unitary P (uvOutDataLens S) (uvRefDataLens k)
      S.lens_lawful.snd.fst TC.Lens.Lawful.whole.fst.snd des HP hk hc lemma10Consts_lam_le_160
      S (LC.highP_mem_Icc HP) 0 0 (LC.basisInput S false) (LC.basisInput_norm S false)
      (LC.wtCtrlPathProj S 0) (LAppLemma10Aux.norm_wtCtrlPathProj_le S 0)
      (LC.wtCorrOut S false) (LAppLemma10Aux.wtCorrOut_unitary S false)
    have h2 := derivVG_le P S des HP hk hc lemma10Consts_lam_le_1024 (LC.highP_mem_Icc HP)
    have hb0 : 0 ≤ HP.b := HP.b_pos.le
    have h1' : (16 * (10 : ℝ) ^ 8 / Real.sqrt lemma10Consts.lam) * HP.b ≤
        (16 * (10 : ℝ) ^ 8 / lemma10Consts.lam ^ 2) * (HP.b * Real.sqrt HP.β) := by
      have hc1 : 16 * (10 : ℝ) ^ 8 / Real.sqrt lemma10Consts.lam ≤
          16 * (10 : ℝ) ^ 8 / lemma10Consts.lam ^ 2 := by
        simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left hsqrt_inv_le (by positivity : (0 : ℝ) ≤ 16 * 10 ^ 8)
      have hb1 : HP.b ≤ HP.b * Real.sqrt HP.β := le_mul_of_one_le_right hb0 hsqrtβ
      exact mul_le_mul hc1 hb1 hb0 (by positivity)
    have h2' : (10 : ℝ) ^ 14 / lemma10Consts.lam * (HP.b * Real.sqrt HP.β) ≤
        ((10 : ℝ) ^ 14 / lemma10Consts.lam ^ 2) * (HP.b * Real.sqrt HP.β) := by
      have hc2 : (10 : ℝ) ^ 14 / lemma10Consts.lam ≤ (10 : ℝ) ^ 14 / lemma10Consts.lam ^ 2 := by
        simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left hinv_le (by positivity : (0 : ℝ) ≤ 10 ^ 14)
      exact mul_le_mul_of_nonneg_right hc2 (by positivity)
    calc _ ≤ (16 * (10 : ℝ) ^ 8 / Real.sqrt lemma10Consts.lam) * HP.b +
            (10 : ℝ) ^ 14 / lemma10Consts.lam * (HP.b * Real.sqrt HP.β) := add_le_add h1 h2
      _ ≤ (16 * (10 : ℝ) ^ 8 / lemma10Consts.lam ^ 2) * (HP.b * Real.sqrt HP.β) +
            ((10 : ℝ) ^ 14 / lemma10Consts.lam ^ 2) * (HP.b * Real.sqrt HP.β) :=
          add_le_add h1' h2'
      _ = ((16 * (10 : ℝ) ^ 8 + (10 : ℝ) ^ 14) / lemma10Consts.lam ^ 2) *
            (HP.b * Real.sqrt HP.β) := by ring
      _ ≤ lemma10C * (HP.b * Real.sqrt HP.β) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          unfold lemma10C
          exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

/-- **`lemma10TwoList`** (Tier C outline Part 3.5 & Part 5.8): discharges the Wave-3 interface
`TC.Lemma10TwoList` by instantiating `lemma10'` at `TC.Sectors.std hD`. -/
theorem lemma10TwoList : TC.Lemma10TwoList := by
  obtain ⟨n₀, hn₀⟩ := lemma10'
  refine ⟨lemma10Consts, lemma10C0, lemma10C, n₀, lemma10C0_pos, lemma10C_pos, ?_⟩
  intro k D _ hD hn HP P hc ε hε hP hεb
  exact hn₀ HP P hc (TC.Sectors.std hD) hε hP hεb (by exact_mod_cast hn)

/-- The weighted-test estimates hold with the same constants and dimension threshold
for every finite weighted projective 3-design. The witness is exactly the shared-sample
construction with a transferred inverse on the unmarked list. -/
theorem lemma10_concrete_design :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hc : P.CountLE HP.m HP.ℓ)
      (S : TC.Sectors k D) {ε : ℝ} (_ : 0 ≤ ε) (_ : TC.ErrLEOnFam2 P S HP.p ε)
      (_ : ε ≤ lemma10C0 / (HP.β * HP.b ^ 2)),
      (n₀ : ℝ) ≤ (2 : ℝ) ^ k →
      ∀ des : Design (TC.Dat k),
      ∃ (hk : 2 ≤ k) (W : LC.WeightData S HP.p P),
        W = highWeightData P S HP des hk lemma10Consts_lam_le_8 hc ∧
        W.aStar = aStarMark P S des HP.a HP.p ∧
        W.MW = weightedMarkTest P S des HP.a ∧
        (∀ θ : LC.Theta2 k, W.DW θ = markDW P S des HP.a HP.p θ) ∧
        (∀ θ : LC.Theta2 k, W.DU θ = derivDU P S des HP.a (lemma10Consts.lam / HP.β) HP.p θ) ∧
        (∀ θ : LC.Theta2 k,
          W.DVG θ = derivDV P S des HP.a (lemma10Consts.lam / HP.β) HP.p θ +
            derivDG P S des HP.a HP.p θ) ∧
        HP.p / 2 ≤ W.aStar ∧
        W.normW ≤ lemma10C * Real.sqrt (HP.p * HP.b) ∧
        W.normSecond ≤ lemma10C * (HP.b * Real.sqrt HP.β) ∧
        W.normFirst ≤ lemma10C * (HP.b * Real.sqrt HP.β) := by
  obtain ⟨n_mark, hn_mark⟩ := weighted_score_ge_of_error (cs := lemma10Consts)
    (K_g := 40) (C_bad := 10) (c_bad := 5 / 2) (c₀ := lemma10C0)
    (by norm_num) (by norm_num) (by norm_num)
    lemma10Consts_lam_markScore lemma10Consts_δ_markScore le_rfl
  refine ⟨max n_mark 4, ?_⟩
  intro k D _ HP P hc S ε _ hP hεb hn₀ des
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ k :=
    (by exact_mod_cast le_max_right n_mark 4 : (4 : ℝ) ≤ _).trans hn₀
  have hk : 2 ≤ k := by
    by_contra hlt
    have hk1 : k ≤ 1 := by omega
    have hle : (2 : ℝ) ^ k ≤ 2 := by
      calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hk1
        _ = 2 := by norm_num
    linarith
  have hn_m : (n_mark : ℝ) ≤ (2 : ℝ) ^ k :=
    (by exact_mod_cast le_max_left n_mark 4 : (n_mark : ℝ) ≤ _).trans hn₀
  let W := highWeightData P S HP des hk lemma10Consts_lam_le_8 hc
  have hlam0 : 0 < lemma10Consts.lam := lemma10Consts.lam_pos
  have hlam1 : lemma10Consts.lam ≤ 1 := lemma10Consts_lam_le_8.trans (by norm_num)
  have hinv_le : 1 / lemma10Consts.lam ≤ 1 / lemma10Consts.lam ^ 2 := by
    rw [div_le_div_iff₀ hlam0 (pow_pos hlam0 2)]; nlinarith
  have hsqrt_inv_le : 1 / Real.sqrt lemma10Consts.lam ≤ 1 / lemma10Consts.lam ^ 2 := by
    have hs0 : 0 < Real.sqrt lemma10Consts.lam := Real.sqrt_pos.2 hlam0
    have hs1 : Real.sqrt lemma10Consts.lam ≤ 1 := by
      have : (Real.sqrt lemma10Consts.lam) ^ 2 ≤ 1 ^ 2 := by
        rw [Real.sq_sqrt hlam0.le]; linarith
      nlinarith
    rw [div_le_div_iff₀ hs0 (pow_pos hlam0 2)]
    have hlam_sq_le : lemma10Consts.lam ^ 2 ≤ Real.sqrt lemma10Consts.lam := by
      calc lemma10Consts.lam ^ 2 ≤ lemma10Consts.lam := by nlinarith
        _ = Real.sqrt lemma10Consts.lam * Real.sqrt lemma10Consts.lam :=
            (Real.mul_self_sqrt hlam0.le).symm
        _ ≤ 1 * Real.sqrt lemma10Consts.lam := mul_le_mul_of_nonneg_right hs1 hs0.le
        _ = Real.sqrt lemma10Consts.lam := one_mul _
    linarith
  have hsqrtβ : 1 ≤ Real.sqrt HP.β := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt HP.β := Real.sqrt_le_sqrt HP.one_le_β
  refine ⟨hk, W, rfl,
    highWeightData_aStar_eq P S HP des hk lemma10Consts_lam_le_8 hc,
    highWeightData_MW_eq P S HP des hk lemma10Consts_lam_le_8 hc,
    fun θ => highWeightData_DW_eq P S HP des hk lemma10Consts_lam_le_8 hc θ,
    fun θ => highWeightData_DU_eq P S HP des hk lemma10Consts_lam_le_8 hc θ,
    fun θ => highWeightData_DVG_eq P S HP des hk lemma10Consts_lam_le_8 hc θ,
    ?_, ?_, ?_, ?_⟩
  · rw [highWeightData_aStar_eq P S HP des hk lemma10Consts_lam_le_8 hc]
    refine hn_mark HP P hc S des
      (fun τ hτ H Y θ => hP.boxA2 (LC.highP_mem_Icc HP) τ hτ H Y θ)
      (fun θ => hP.mixA2 (LC.highP_mem_Icc HP) θ)
      hεb (Good des P.pattern HP.T₀ 40) ?_ ?_ hn_m
    · intro r hr s _
      simpa [Complex.ofReal_neg] using hr.1 .uA s
    · intro θ
      have hbad_enn : ENNReal.ofReal (badSampleMass P S des HP.p θ
            (Good des P.pattern HP.T₀ 40)) ≤
          ENNReal.ofReal (10 * Real.exp (-(1 / 16 : ℝ) * 40 * HP.b)) := by
        rw [badSampleMass_eq_toOuterMeasure P S des (LC.highP_mem_Icc HP) θ]
        exact bad_mass_le_exp_countLE P des (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ)
          (LC.boxA2_iso S (LC.highP_mem_Icc HP) ⟨by norm_num, by norm_num⟩ 0 0 θ)
          (LC.boxB2_iso S θ) (LC.basisInput S false) (LC.basisInput_norm S false)
          HP hc (by norm_num : (40 : ℝ) ≤ 40)
      have hbad1 : badSampleMass P S des HP.p θ (Good des P.pattern HP.T₀ 40) ≤
          10 * Real.exp (-(5 / 2 : ℝ) * HP.b) := by
        have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbad_enn
        exact h.trans_eq (by congr 1; ring_nf)
      have hb3 : 1 ≤ HP.b ^ 3 := one_le_pow₀ HP.one_le_b
      calc badSampleMass P S des HP.p θ (Good des P.pattern HP.T₀ 40)
          ≤ 10 * Real.exp (-(5 / 2 : ℝ) * HP.b) := hbad1
        _ ≤ 10 * HP.b ^ 3 * Real.exp (-(5 / 2 : ℝ) * HP.b) := by
            have : 0 ≤ Real.exp (-(5 / 2 : ℝ) * HP.b) := (Real.exp_pos _).le
            nlinarith
  · rw [LC.WeightData.normW]
    have hMW := highWeightData_MW_eq P S HP des hk lemma10Consts_lam_le_8 hc
    have hDW : W.DW = markDW P S des HP.a HP.p :=
      funext fun θ => highWeightData_DW_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
    rw [hMW, hDW]
    have hW := normW_le_of_unitary P S des HP hc lemma10Consts_lam_le_768
      (LC.wtCorrOut S false) (LAppLemma10Aux.wtCorrOut_unitary S false)
    refine hW.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    unfold lemma10C
    have h1 : 2600 / lemma10Consts.lam ≤ 2600 / lemma10Consts.lam ^ 2 := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_le (by norm_num : (0 : ℝ) ≤ 2600)
    have h2 : 2600 / lemma10Consts.lam ^ 2 ≤ 2 * (10 : ℝ) ^ 16 / lemma10Consts.lam ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    exact h1.trans h2
  · rw [LC.WeightData.normSecond]
    have hM2 : (fun θ => W.Msecond *ᵥ W.wSecond θ) = fun θ =>
        MsecondOp P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
          TC.Lens.Lawful.whole.fst.snd des HP.a (lemma10Consts.lam / HP.β)
          (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCtrlPathProj S 1)) *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k)
            (LC.wtCorrOut S true θ ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *ᵥ
            LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S true)) :=
      funext fun θ => highWeightData_Msecond_mulVec_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
    have hDU : W.DU = derivDU P S des HP.a (lemma10Consts.lam / HP.β) HP.p :=
      funext fun θ => highWeightData_DU_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
    rw [hM2, hDU]
    have h1 := output_second_le_L2_of_unitary P (uvOutDataLens S) (uvRefDataLens k)
      S.lens_lawful.snd.fst TC.Lens.Lawful.whole.fst.snd des HP hk hc lemma10Consts_lam_le_160
      S (LC.highP_mem_Icc HP) 0 0 (LC.basisInput S true) (LC.basisInput_norm S true)
      (LC.wtCtrlPathProj S 1) (LAppLemma10Aux.norm_wtCtrlPathProj_le S 1)
      (LC.wtCorrOut S true) (LAppLemma10Aux.wtCorrOut_unitary S true)
    have h2 := derivU_le P S des HP hk hc lemma10Consts_lam_le_160 (LC.highP_mem_Icc HP)
    have hb0 : 0 ≤ HP.b := HP.b_pos.le
    have h1' : (2 * (10 : ℝ) ^ 8 / lemma10Consts.lam) * HP.b ≤
        (2 * (10 : ℝ) ^ 8 / lemma10Consts.lam ^ 2) * (HP.b * Real.sqrt HP.β) := by
      have hc1 : 2 * (10 : ℝ) ^ 8 / lemma10Consts.lam ≤ 2 * (10 : ℝ) ^ 8 / lemma10Consts.lam ^ 2 := by
        simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left hinv_le (by positivity : (0 : ℝ) ≤ 2 * 10 ^ 8)
      have hb1 : HP.b ≤ HP.b * Real.sqrt HP.β := le_mul_of_one_le_right hb0 hsqrtβ
      exact mul_le_mul hc1 hb1 hb0 (by positivity)
    calc _ ≤ (2 * (10 : ℝ) ^ 8 / lemma10Consts.lam) * HP.b +
            (10 : ℝ) ^ 16 / lemma10Consts.lam ^ 2 * (HP.b * Real.sqrt HP.β) := add_le_add h1 h2
      _ ≤ (2 * (10 : ℝ) ^ 8 / lemma10Consts.lam ^ 2) * (HP.b * Real.sqrt HP.β) +
            (10 : ℝ) ^ 16 / lemma10Consts.lam ^ 2 * (HP.b * Real.sqrt HP.β) :=
          add_le_add h1' le_rfl
      _ = ((2 * (10 : ℝ) ^ 8 + (10 : ℝ) ^ 16) / lemma10Consts.lam ^ 2) * (HP.b * Real.sqrt HP.β) := by
          ring
      _ ≤ lemma10C * (HP.b * Real.sqrt HP.β) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          unfold lemma10C
          exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  · rw [LC.WeightData.normFirst]
    have hM1 : (fun θ => W.Mfirst *ᵥ W.wFirst θ) = fun θ =>
        MfirstOp P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
          TC.Lens.Lawful.whole.fst.snd des HP.a (lemma10Consts.lam / HP.β)
          (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCtrlPathProj S 0)) *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k)
            (LC.wtCorrOut S false θ ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *ᵥ
            LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false)) :=
      funext fun θ => highWeightData_Mfirst_mulVec_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
    have hDVG : W.DVG = fun θ =>
        derivDV P S des HP.a (lemma10Consts.lam / HP.β) HP.p θ +
          derivDG P S des HP.a HP.p θ :=
      funext fun θ => highWeightData_DVG_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
    rw [hM1, hDVG]
    have h1 := output_first_le_L2_of_unitary P (uvOutDataLens S) (uvRefDataLens k)
      S.lens_lawful.snd.fst TC.Lens.Lawful.whole.fst.snd des HP hk hc lemma10Consts_lam_le_160
      S (LC.highP_mem_Icc HP) 0 0 (LC.basisInput S false) (LC.basisInput_norm S false)
      (LC.wtCtrlPathProj S 0) (LAppLemma10Aux.norm_wtCtrlPathProj_le S 0)
      (LC.wtCorrOut S false) (LAppLemma10Aux.wtCorrOut_unitary S false)
    have h2 := derivVG_le P S des HP hk hc lemma10Consts_lam_le_1024 (LC.highP_mem_Icc HP)
    have hb0 : 0 ≤ HP.b := HP.b_pos.le
    have h1' : (16 * (10 : ℝ) ^ 8 / Real.sqrt lemma10Consts.lam) * HP.b ≤
        (16 * (10 : ℝ) ^ 8 / lemma10Consts.lam ^ 2) * (HP.b * Real.sqrt HP.β) := by
      have hc1 : 16 * (10 : ℝ) ^ 8 / Real.sqrt lemma10Consts.lam ≤
          16 * (10 : ℝ) ^ 8 / lemma10Consts.lam ^ 2 := by
        simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left hsqrt_inv_le (by positivity : (0 : ℝ) ≤ 16 * 10 ^ 8)
      have hb1 : HP.b ≤ HP.b * Real.sqrt HP.β := le_mul_of_one_le_right hb0 hsqrtβ
      exact mul_le_mul hc1 hb1 hb0 (by positivity)
    have h2' : (10 : ℝ) ^ 14 / lemma10Consts.lam * (HP.b * Real.sqrt HP.β) ≤
        ((10 : ℝ) ^ 14 / lemma10Consts.lam ^ 2) * (HP.b * Real.sqrt HP.β) := by
      have hc2 : (10 : ℝ) ^ 14 / lemma10Consts.lam ≤ (10 : ℝ) ^ 14 / lemma10Consts.lam ^ 2 := by
        simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left hinv_le (by positivity : (0 : ℝ) ≤ 10 ^ 14)
      exact mul_le_mul_of_nonneg_right hc2 (by positivity)
    calc _ ≤ (16 * (10 : ℝ) ^ 8 / Real.sqrt lemma10Consts.lam) * HP.b +
            (10 : ℝ) ^ 14 / lemma10Consts.lam * (HP.b * Real.sqrt HP.β) := add_le_add h1 h2
      _ ≤ (16 * (10 : ℝ) ^ 8 / lemma10Consts.lam ^ 2) * (HP.b * Real.sqrt HP.β) +
            ((10 : ℝ) ^ 14 / lemma10Consts.lam ^ 2) * (HP.b * Real.sqrt HP.β) :=
          add_le_add h1' h2'
      _ = ((16 * (10 : ℝ) ^ 8 + (10 : ℝ) ^ 14) / lemma10Consts.lam ^ 2) *
            (HP.b * Real.sqrt HP.β) := by ring
      _ ≤ lemma10C * (HP.b * Real.sqrt HP.β) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          unfold lemma10C
          exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

/-- **Concrete v2 Lemma 17 (`lemma10_concrete_score`)**:
under the family-local error bound `TC.ErrLEOnFam2 P S HP.p ε` with
`ε ≤ lemma10C0 / (HP.β * HP.b ^ 2)`, the concrete `LC.WeightData` constructed from the finite
weighted 3-design `des := Design.std (TC.Dat k)` and common sample device `sampleDevice P.L des`
explicitly ties its score and three variation terms (`W`, `U`, `(V, G)`) to `aStarMark`, `markMW`,
`markDW`, `derivDU`, `derivDV`, and `derivDG`, while satisfying all four bounds of Lemma 10′. -/
theorem lemma10_concrete_score :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (_ : P.CountLE HP.m HP.ℓ)
      (S : TC.Sectors k D) {ε : ℝ} (_ : 0 ≤ ε) (_ : TC.ErrLEOnFam2 P S HP.p ε)
      (_ : ε ≤ lemma10C0 / (HP.β * HP.b ^ 2)),
      (n₀ : ℝ) ≤ (2 : ℝ) ^ k →
      let des : Design (TC.Dat k) := Design.std (TC.Dat k)
      ∃ W : LC.WeightData S HP.p P,
        W.aStar = aStarMark P S des HP.a HP.p ∧
        W.MW = weightedMarkTest P S des HP.a ∧
        (∀ θ : LC.Theta2 k, W.DW θ = markDW P S des HP.a HP.p θ) ∧
        (∀ θ : LC.Theta2 k, W.DU θ = derivDU P S des HP.a (lemma10Consts.lam / HP.β) HP.p θ) ∧
        (∀ θ : LC.Theta2 k,
          W.DVG θ = derivDV P S des HP.a (lemma10Consts.lam / HP.β) HP.p θ +
            derivDG P S des HP.a HP.p θ) ∧
        HP.p / 2 ≤ W.aStar ∧
        W.normW ≤ lemma10C * Real.sqrt (HP.p * HP.b) ∧
        W.normSecond ≤ lemma10C * (HP.b * Real.sqrt HP.β) ∧
        W.normFirst ≤ lemma10C * (HP.b * Real.sqrt HP.β) := by
  obtain ⟨n₀, hn₀⟩ := lemma10_concrete_design
  refine ⟨n₀, ?_⟩
  intro k D _ HP P hc S ε hε hP hεb hn
  obtain ⟨_, W, _, h⟩ := hn₀ HP P hc S hε hP hεb hn (Design.std (TC.Dat k))
  exact ⟨W, h⟩

/-- **`lemma10'_of_error`** (family-local `[H30]`): same as `lemma10'`, requiring the protocol
error bound `≤ ε` only on the regime-2 family `TC.ErrLEOnFam2 P S HP.p ε` instead of global
`P.ErrLE ε`. -/
theorem lemma10'_of_error :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (_ : P.CountLE HP.m HP.ℓ)
      (S : TC.Sectors k D) {ε : ℝ} (_ : 0 ≤ ε) (_ : TC.ErrLEOnFam2 P S HP.p ε)
      (_ : ε ≤ lemma10C0 / (HP.β * HP.b ^ 2)),
      (n₀ : ℝ) ≤ (2 : ℝ) ^ k →
      ∃ W : LC.WeightData S HP.p P,
        HP.p / 2 ≤ W.aStar ∧
        W.normW ≤ lemma10C * Real.sqrt (HP.p * HP.b) ∧
        W.normSecond ≤ lemma10C * (HP.b * Real.sqrt HP.β) ∧
        W.normFirst ≤ lemma10C * (HP.b * Real.sqrt HP.β) := by
  obtain ⟨n₀, hn₀⟩ := lemma10_concrete_score
  refine ⟨n₀, fun HP P hc S ε hε hP hεb hn => ?_⟩
  obtain ⟨W, -, -, -, -, -, hA, hW, hS, hF⟩ := hn₀ HP P hc S hε hP hεb hn
  exact ⟨W, hA, hW, hS, hF⟩

/-- **`lemma10TwoListOn`** (family-local Wave-3 interface): discharges `TC.Lemma10TwoListOn` by
instantiating `lemma10'_of_error` at `TC.Sectors.std hD`. -/
theorem lemma10TwoListOn : TC.Lemma10TwoListOn := by
  obtain ⟨n₀, hn₀⟩ := lemma10'_of_error
  refine ⟨lemma10Consts, lemma10C0, lemma10C, n₀, lemma10C0_pos, lemma10C_pos, ?_⟩
  intro k D _ hD hn HP P hc ε hε hP hεb
  exact hn₀ HP P hc (TC.Sectors.std hD) hε hP hεb (by exact_mod_cast hn)

/-- Equal-budget weighted tests, in the parameters of v2 Lemma 17. This is the
existence statement. The shared finite-design construction giving its four bounds
is identified by `lemma10_concrete_design` before the equal-budget specialization. -/
theorem weighted_tests_equal_budget :
  ∃ (δ c₀ C : ℝ) (n₁₀ : ℕ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < c₀ ∧ 0 < C ∧
    ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₁₀ ≤ 2 ^ k →
      ∀ (b : ℝ) (m : ℕ), (2 : ℝ) ^ k ≤ b → (m : ℝ) = b * 4 ^ k →
        ∀ (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
          ∀ ε : ℝ, 0 ≤ ε → TC.ErrLEOnFam2 P (TC.Sectors.std hD) (δ / b ^ 2) ε →
            ε ≤ c₀ / b ^ 3 →
          ∃ W : LC.WeightData (TC.Sectors.std hD) (δ / b ^ 2) P,
            (δ / b ^ 2) / 2 ≤ W.aStar ∧ W.normW ≤ C * Real.sqrt (δ / b) ∧
            W.normSecond ≤ C * b ^ ((3 : ℝ) / 2) ∧ W.normFirst ≤ C * b ^ ((3 : ℝ) / 2) :=
  TC.lemma10StatementOn_of_twoListOn lemma10TwoListOn

end Main

end

end Indefinite.LApp
