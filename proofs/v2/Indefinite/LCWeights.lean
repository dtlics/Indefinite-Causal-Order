import Indefinite.LCWeightsA
import Indefinite.LCFamily2
import Indefinite.LCInsertions
import Indefinite.LCBackward

/-!
# Regime-2 sampling weights, C40 identities, and Lemma 10 quantities (`LCWeights`)

The abstract interface `WeightData` to the sampling and weighting scheme of Appendix E (`app:record`)
and Appendix F (`unequal.tex`, transferred-inverse weights at box `B`, R28), together with all
derived operators, expectations, derivatives and `L²` norms needed by Lemma 10 (`TCInterfaces`,
`LCPhase`, `LCTableV`, `LCTableG`, `LCOrders`, `TCRegimeHigh`, `LAppLemma10`), and the same-slot
identities C40(a)–(d).  Re-exports `Indefinite.LCWeightsA`; consumers import this file only.

**Paper.**  Appendix B (`sections/force.tex`, `sec:follow`, eqs. `(Tinput)`, `(calibration)`,
`(phase)`, `(transfer-orders)`, Lemma `lem:adaptive`, and the cancellation table), Appendix E
(`sections/sampling.tex`, `app:record`, eq. `(maps)`), and Appendix F (`sections/unequal.tex`,
"When the longer list supports sampling").

**Plan.**  Tier C outline: Part 5.3 (row `LCWeights`: imports `LCFamily2`, `LCInsertions`,
`LCBackward`; `WeightData` allowing LApp's transferred-inverse weights), Part 3.5 (`Lemma10TwoList`,
`Lemma10Statement`), and R28 (fields checked against LApp `[H7]` / `LAppPermSpan`).  Source:
lower-bound outline D14, C40, C41–C45, FL-19–FL-23 and §5.4 (`LCWeights`, `LCInterfaces`,
`LCPhase`, `LCTableV`, `LCTableG`, `LCOrders`); lower-bound appendix outline Def D.4, `[H7]`,
`[H19]`–`[H20]`, `[H30]`–`[H33]` and §5.4 (`LAppCalibration`, `LAppLemma10`).

## Contents

* `WeightData S p P`: abstract carrier of a slot-local sample measurement `sampK` (distinguished
  unsampled outcome `tails`, fair coin `1/√2` on ordinary labels and `1` on marks/blank),
  predictable Hermitian weights `Cu`, `c` (in `USupp (boxMask P i)` — covering both single-slot
  sampled weights `LAppRecord.Cu` at `A` and transferred-inverse weights/normalizers
  `LAppPermSpan.transferWeight`/`transNormalizer` at `B`, R28) and `Cv` (single-register `Dat k`
  matrix with nonzero trace), satisfying `c_comm_Cu`, `c_comm_op1`, and `calib_u`.
* Sample isometry & compressions: `sampEnvSet`, `sampEnv`, `sampRefEnv`, `sampOut`, `samp` with
  `samp_iso : W.sampᴴ * W.samp = 1`, unsampled ordinary indicator `oEnv`, and compressions
  `compressRefEnv`, `compressRefEnvSet`, `compressOut`, `compressOutSet` with the off-set
  cancellation lemma `compressRefEnvSet_eq_of_subset` and `suppLE_compressRefEnvSet`.
* Weighted operators: `Ui`, `Rs` (`(2^k / Tr Cv) • Cv`), `Ds`, `Jref`, `Jout`, `Est`, with
  Hermiticity (`Rs_isHermitian`, `Ui_isHermitian`, `Ds_isHermitian`, `Jref_isHermitian`,
  `Jout_isHermitian`, `Est_isHermitian`), `trace_Rs`, `Ui_uSupp`, and `c_comm_avg_Cu`.
* **C40 main theorems:**
  * C40(a): `coin_average_reg`, `coin_average`;
  * C40(b): `Jref_expand`, `Jout_expand`;
  * C40(c): `E_expand`;
  * C40(d): `calib_u_eq`, `calib_u_pauli`, `calib_v`.
* Derived states, insertions, expectations, variation coefficients, tests, derivatives and `L²`
  norms at `τ = 0`: `vFirst`, `vSecond`, `wFirst`, `wSecond` (definitionally `LCAlignment.alignW`),
  `chiVec` (`χ_s`), `zetaVec` (`ζ_t`), `Tθ` (`Tθ_eq_sum_samp`), `ET`, `Lstarθ`, `Lstar`, `BW`,
  `BL`, `MW`, `aStar`, `BV`, `BVsum`, `BG`, `BGsum`, `Mfirst`, `aFirst`, `BU`, `BUsum`, `Msecond`,
  `aSecond`, `dvW`, `dvU`, `dvV`, `dvG`, `DW`, `DU`, `DV`, `DG`, `DVG`, `normW`, `normFirst`,
  `normSecond`.

## Conventions & deviations (R28)

* **Zero convention in `Jref`, `Jout`, `calib_u`, `calib_v`:** `Jref`/`Jout` use
  `op2 D (.slotIn i) (bellProj (TC.Dat k) - (4^k : ℂ)⁻¹ • 1)` (zero where register `u_i` or `D` is
  absent), so `Jref_expand`/`Jout_expand` (C40(b)) hold verbatim everywhere and agree with
  `LAppPermSpan.transJ` wherever `u_i` and `D` are present (under `o_i`, `Π^mark_i`, `Π^C_c Π_0`).
  Similarly `calib_u` and `calib_v` carry `op1 (.slotIn i) 1` and `op1 (.slotOut s) 1` on the RHS,
  matching `TCRegisterOpsA.avAt_op1` and `LAppPermSpan.avAt_transNormalizer_calib` multiplied by
  `op1 (.slotIn i) 1`.  Every statement holds for all `k : ℕ` (including `k = 0`) and all `P.L`.
* **Transferred inverse at `B` (R28):** `Cu i r` and `c i r` are operators on `Env2 P.L k` in
  `USupp (boxMask P i)` (not restricted to single-slot matrices or `SuppLT i`), so
  `LAppPermSpan.transferWeight` and `LAppPermSpan.transNormalizer` (which depends on `op1 (.slotIn
  t) 1` via `avAt`) plug in directly.
* **No `θ`-dependence in `WeightData`:** `sampK`, `Cu`, `c`, `Cv` do not depend on `θ : Theta2 k`,
  so flow-invariance under `uFlow2`, `vFlow2`, `wFlow2`, `gFlow2` and continuity in `θ` are
  automatic.
* **`L_*` coin averaging:** `Lstarθ` uses `compressRefEnvSet (slotsLE P.L s)` (summing over
  records `r` with `r j = tails` for all `j > s`, applying `sampK j (r j)` only for `j ≤ s`),
  avoiding division by `|Sm|` and matching both C44 Case 3 (`LCTableV`, after `coin_average` at `t`
  and `compressRefEnvSet_eq_of_subset` for `s < j < t`) and Case 4 (`LCTableG`).
* **Sign of `BG`:** `BG L s` carries the factor `-(κ / N)` directly, so `DVG = DV + DG` is the
  sum of the `V` and `G` response terms with `K_G = 0`.
* Downstream assembly lemmas (Pauli-sum reconstructions of `MW`/`Mfirst`/`Msecond`, C43.1 order
  transfer `M_second_eq`, and centering/support of `BW`/`BV`/`BG`/`BU`) stay in their respective
  consumer modules `LCPhase`, `LCTableV`, `LCTableG` and `LCOrders` (lower-core §5.4).

## Proof route

* `samp_iso`: `TC.stine_isometry`, expanding `∑ r, (sampEnv r)ᴴ * sampEnv r` entrywise via
  `Fintype.prod_sum` and `W.sampK_complete`.
* `compressRefEnvSet_eq_of_subset`: induction on `J \ I`; at each removed slot `j`, factor out
  `wtEnvReg j (W.sampK j (r j))`, commute past `X r`, split `r` via `Function.update r' j x`, and
  apply `W.sampK_complete j`.  `suppLE_compressRefEnvSet`: each `sampEnvSet I r` is `SuppLE t`
  since `j > t → j ∉ I`.
* `coin_average_reg`, `coin_average`: direct from `W.sampK_tails` (`((√2)⁻¹)^2 * 2 = 1` on
  `wtOrdProjReg`).
* `Jref_expand`, `Jout_expand`: `LCPauli.bell_sub_eq_pauli_sum`, `TC.Regs.op2_sum`,
  `TC.Regs.op1_mul_op1`, and commutation of `op1 .ref` / `op1 .out` with `envToRefEnv` / `lift`.
* `E_expand`: `LCPauli.bell_expansion`, `TC.Regs.op2_sum`, `TC.Regs.op1_mul_op1`, and
  `TC.Regs.op1_commute` (using `s ≠ t`).
* `calib_v`: `TC.Regs.op1_mul`, `wtAvAt_op1`, `LCPauli.pauli_twirl_trace`, and `trace_Rs`.
* `Tθ_eq_sum_samp`: `compressOut_lift`, `outRefOp_kron_one_mul_lift` (commuting `refZh'` with
  `sampOut r`), and `Matrix.star_mulVec` / `Matrix.dotProduct_mulVec`.

Private helpers go in the namespace `Indefinite.LC.LCWeightsAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LC

noncomputable section

/-! ### `WeightData` (LC D14, R28) -/

/-- **Regime-2 sampling and weight data** (LC D14; R28: compatible with both `LAppRecord.Cu` at `A`
and `LAppPermSpan.transferWeight`/`transNormalizer` at `B`). -/
structure WeightData {k D : ℕ} (S : TC.Sectors k D) (p : ℝ)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) where
  /-- Single-slot sample outcome type (`SampleRec des` in `LAppRecord`). -/
  Sm : Type
  [fS : Fintype Sm]
  [dS : DecidableEq Sm]
  /-- Distinguished unsampled outcome (`none` in `LAppRecord`: tails or non-ordinary). -/
  tails : Sm
  /-- Single-register Kraus operators of the sample measurement `𝒲` at each slot. -/
  sampK : Fin P.L → Sm → CMatrix (Option (Lab2 k ⊕ Lab2 k))
  /-- Completeness of the single-slot measurement: `∑_x K_xᴴ K_x = 1`. -/
  sampK_complete : ∀ j, ∑ x : Sm, (sampK j x)ᴴ * sampK j x = 1
  /-- The unsampled outcome `tails` applies `1/√2` on ordinary labels and `1` elsewhere (marks,
  `bot`, `unused`, blank). -/
  sampK_tails : ∀ j,
    sampK j tails = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • wtOrdProjReg k + (1 - wtOrdProjReg k)
  /-- Sampled outcomes (`x ≠ tails`) act only on ordinary labels (so marks are never touched). -/
  sampK_ord_only : ∀ j x, x ≠ tails →
    wtOrdProjReg k * sampK j x * wtOrdProjReg k = sampK j x
  /-- Input-register weight `C_i^u(r)` on `Env2 P.L k` (sampled at `A`, transferred inverse at
  `B`). -/
  Cu : Fin P.L → (Fin P.L → Sm) → CMatrix (Env2 P.L k)
  /-- Input-register normalizer `c_i(r)` on `Env2 P.L k` (scalar at `A`, operator `transNormalizer`
  at `B`). -/
  c : Fin P.L → (Fin P.L → Sm) → CMatrix (Env2 P.L k)
  /-- Output-register weight `C_s^v(r)` on `Dat k` (common `v` list). -/
  Cv : Fin P.L → (Fin P.L → Sm) → CMatrix (TC.Dat k)
  /-- Predictability: `C_i^u(r)` depends only on records strictly before `i`. -/
  Cu_past : ∀ (i : Fin P.L) r r', (∀ j : Fin P.L, (j : ℕ) < i → r j = r' j) → Cu i r = Cu i r'
  /-- Predictability: `c_i(r)` depends only on records strictly before `i`. -/
  c_past : ∀ (i : Fin P.L) r r', (∀ j : Fin P.L, (j : ℕ) < i → r j = r' j) → c i r = c i r'
  /-- Predictability: `C_s^v(r)` depends only on records strictly before `s`. -/
  Cv_past : ∀ (s : Fin P.L) r r', (∀ j : Fin P.L, (j : ℕ) < s → r j = r' j) → Cv s r = Cv s r'
  Cu_isHermitian : ∀ i r, (Cu i r).IsHermitian
  c_isHermitian : ∀ i r, (c i r).IsHermitian
  Cv_isHermitian : ∀ s r, (Cv s r).IsHermitian
  /-- Register support of `C_i^u`: acts only on `u_j` for same-box slots `j ≤ i` (R28). -/
  Cu_uSupp : ∀ i r, USupp (boxMask P i) (Cu i r)
  /-- Register support of `c_i`: acts only on `u_j` for same-box slots `j ≤ i` (R28). -/
  c_uSupp : ∀ i r, USupp (boxMask P i) (c i r)
  /-- `c_i` commutes with `C_i^u` (`LAppPermSpan.transNormalizer_commute_weight` at `B`). -/
  c_comm_Cu : ∀ i r, Commute (c i r) (Cu i r)
  /-- `c_i` commutes with every single-register operator on `u_i`
  (`LAppPermSpan.transNormalizer_commute_op1` at `B`). -/
  c_comm_op1 : ∀ i r (A : CMatrix (TC.Dat k)),
    Commute (c i r) ((wtEnvRegs P.L k).op1 (.slotIn i) A)
  /-- `Tr C_s^v ≠ 0` so `R_s = C_s^v / av C_s^v` is well-defined and normalized. -/
  Cv_trace_ne_zero : ∀ s r, (Cv s r).trace ≠ 0
  /-- **`u`-calibration** (C40(d), `[H7]`):
  `N⁻¹ ∑_{H ≠ I} av_{u_i}(𝒰_i(Hᵀ) Hᵀ_{u_i}) = κ · P_{u_i}` with `κ = 1 - 1/N`. -/
  calib_u : ∀ i r,
    (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : PIdx k),
      wtAvAt (wtEnvRegs P.L k) (.slotIn i)
        (c i r * Cu i r * (wtEnvRegs P.L k).op1 (.slotIn i) (pauli H)ᵀ * Cu i r *
          (wtEnvRegs P.L k).op1 (.slotIn i) (pauli H)ᵀ) =
      (1 - (4 ^ k : ℂ)⁻¹) • (wtEnvRegs P.L k).op1 (.slotIn i) 1

attribute [instance] WeightData.fS WeightData.dS

namespace WeightData

variable {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
  (W : WeightData S p P)

/-! ### Sample measurement `𝒲` and compressions -/

/-- Joint sample Kraus operator on `Env2 P.L k` applying `W.sampK j (r j)` on slots `j ∈ I` and
the identity on slots `j ∉ I`. -/
def sampEnvSet (I : Finset (Fin P.L)) (r : Fin P.L → W.Sm) : CMatrix (Env2 P.L k) :=
  Matrix.of fun κ' κ =>
    ∏ j : Fin P.L, (if j ∈ I then W.sampK j (r j) else 1) (κ' j) (κ j)

/-- Joint sample Kraus operator on `Env2 P.L k` across all slots. -/
def sampEnv (r : Fin P.L → W.Sm) : CMatrix (Env2 P.L k) :=
  W.sampEnvSet Finset.univ r

/-- Joint sample Kraus operator on `RefEnv2 P.L k`. -/
def sampRefEnv (r : Fin P.L → W.Sm) : CMatrix (RefEnv2 P.L k) :=
  envToRefEnv (W.sampEnv r)

/-- Joint sample Kraus operator on `OmegaOut2 P k` for slots `j ∈ I`. -/
def sampOutSet (I : Finset (Fin P.L)) (r : Fin P.L → W.Sm) : CMatrix (OmegaOut2 P k) :=
  lift P (envToRefEnv (W.sampEnvSet I r))

/-- Joint sample Kraus operator on `OmegaOut2 P k` across all slots. -/
def sampOut (r : Fin P.L → W.Sm) : CMatrix (OmegaOut2 P k) :=
  lift P (W.sampRefEnv r)

/-- **The sample measurement isometry** `𝒲 : ℂ^{OmegaOut2} → ℂ^{OmegaOut2 × (Fin L → Sm)}`
(D14). -/
def samp : Matrix (OmegaOut2 P k × (Fin P.L → W.Sm)) (OmegaOut2 P k) ℂ :=
  TC.stine W.sampOut

private theorem lift_sum {ι : Type*}
    {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out)
    {R LA LB : Type} (s : Finset ι) (X : ι → CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    lift P (∑ i ∈ s, X i) = ∑ i ∈ s, lift P (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lift]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, lift_add, ih]

private theorem wtEnvReg_sum {ι : Type*} {L k : ℕ} (j : Fin L) (s : Finset ι)
    (M : ι → CMatrix (Option (Lab2 k ⊕ Lab2 k))) :
    wtEnvReg j (∑ i ∈ s, M i) = ∑ i ∈ s, wtEnvReg j (M i) := by
  ext κ' κ
  simp only [wtEnvReg_apply, Matrix.sum_apply]
  split_ifs <;> simp

private theorem sampEnvSet_apply (I : Finset (Fin P.L)) (r : Fin P.L → W.Sm)
    (κ' κ : Env2 P.L k) :
    W.sampEnvSet I r κ' κ =
      ∏ j : Fin P.L, (if j ∈ I then W.sampK j (r j) else 1) (κ' j) (κ j) :=
  rfl

private theorem sampEnvSet_congr {I : Finset (Fin P.L)} {r r' : Fin P.L → W.Sm}
    (h : ∀ j ∈ I, r j = r' j) : W.sampEnvSet I r = W.sampEnvSet I r' := by
  ext κ' κ
  simp only [sampEnvSet_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ I
  · simp [hj, h j hj]
  · simp [hj]

/-- `𝒲` is an isometry: `𝒲ᴴ 𝒲 = 1`. -/
theorem samp_iso : W.sampᴴ * W.samp = 1 := by
  refine TC.stine_isometry ?_
  have h1 : ∑ r : Fin P.L → W.Sm, (W.sampOut r)ᴴ * W.sampOut r =
      lift P (envToRefEnv (∑ r : Fin P.L → W.Sm, (W.sampEnv r)ᴴ * W.sampEnv r)) := by
    rw [envToRefEnv_sum, lift_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [sampOut, sampRefEnv, lift_conjTranspose, ← lift_mul, envToRefEnv_conjTranspose,
      ← envToRefEnv_mul]
  rw [h1]
  suffices hsum : ∑ r : Fin P.L → W.Sm, (W.sampEnv r)ᴴ * W.sampEnv r = 1 by
    rw [hsum, envToRefEnv_one, lift_one]
  ext κ₁ κ₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, sampEnv,
    sampEnvSet_apply, Finset.mem_univ, ↓reduceIte, star_prod, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  have hinner : ∀ κ' : Env2 P.L k,
      ∑ r : Fin P.L → W.Sm, ∏ j : Fin P.L,
          star (W.sampK j (r j) (κ' j) (κ₁ j)) * W.sampK j (r j) (κ' j) (κ₂ j) =
        ∏ j : Fin P.L, ∑ x : W.Sm,
          star (W.sampK j x (κ' j) (κ₁ j)) * W.sampK j x (κ' j) (κ₂ j) :=
    fun κ' => (Fintype.prod_sum fun j x =>
      star (W.sampK j x (κ' j) (κ₁ j)) * W.sampK j x (κ' j) (κ₂ j)).symm
  simp_rw [hinner]
  have houter := (Fintype.prod_sum fun (j : Fin P.L) (c : Option (Lab2 k ⊕ Lab2 k)) =>
    ∑ x : W.Sm, star (W.sampK j x c (κ₁ j)) * W.sampK j x c (κ₂ j)).symm
  rw [houter]
  have hfactor : ∀ j : Fin P.L,
      ∑ c : Option (Lab2 k ⊕ Lab2 k), ∑ x : W.Sm,
          star (W.sampK j x c (κ₁ j)) * W.sampK j x c (κ₂ j) =
        (1 : CMatrix (Option (Lab2 k ⊕ Lab2 k))) (κ₁ j) (κ₂ j) := by
    intro j
    rw [Finset.sum_comm]
    have hc := congrFun (congrFun (W.sampK_complete j) (κ₁ j)) (κ₂ j)
    simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using hc
  simp_rw [hfactor]
  rw [Matrix.one_apply]
  by_cases h : κ₁ = κ₂
  · subst h; simp
  · rw [if_neg h]
    have hex : ∃ j : Fin P.L, κ₁ j ≠ κ₂ j := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)

/-- The unsampled-ordinary indicator `o_i(r)` on `Env2 P.L k`: `wtOrdProjEnv i` when
`r i = W.tails`, `0` otherwise. -/
def oEnv (i : Fin P.L) (r : Fin P.L → W.Sm) : CMatrix (Env2 P.L k) :=
  if r i = W.tails then wtOrdProjEnv i else 0

theorem oEnv_isHermitian (i : Fin P.L) (r : Fin P.L → W.Sm) : (W.oEnv i r).IsHermitian := by
  unfold oEnv
  split_ifs
  · exact wtOrdProjEnv_isHermitian i
  · exact Matrix.isHermitian_zero

/-- Compress a record-dependent operator on `RefEnv2` by `𝒲` restricted to slots `j ∈ I` (summing
only over records with `r j = W.tails` for `j ∉ I`). -/
def compressRefEnvSet (I : Finset (Fin P.L))
    (X : (Fin P.L → W.Sm) → CMatrix (RefEnv2 P.L k)) : CMatrix (RefEnv2 P.L k) :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin P.L → W.Sm => ∀ j ∉ I, r j = W.tails),
    (envToRefEnv (W.sampEnvSet I r))ᴴ * X r * envToRefEnv (W.sampEnvSet I r)

/-- Compress a record-dependent operator on `RefEnv2` by the full sample measurement `𝒲`:
`∑_r (sampRefEnv r)ᴴ * X r * sampRefEnv r`. -/
def compressRefEnv (X : (Fin P.L → W.Sm) → CMatrix (RefEnv2 P.L k)) : CMatrix (RefEnv2 P.L k) :=
  ∑ r : Fin P.L → W.Sm, (W.sampRefEnv r)ᴴ * X r * W.sampRefEnv r

/-- Compress a record-dependent operator on `OmegaOut2` by `𝒲` restricted to slots `j ∈ I`. -/
def compressOutSet (I : Finset (Fin P.L))
    (X : (Fin P.L → W.Sm) → CMatrix (OmegaOut2 P k)) : CMatrix (OmegaOut2 P k) :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin P.L → W.Sm => ∀ j ∉ I, r j = W.tails),
    (W.sampOutSet I r)ᴴ * X r * W.sampOutSet I r

/-- Compress a record-dependent operator on `OmegaOut2` by the full sample measurement `𝒲`:
`∑_r (sampOut r)ᴴ * X r * sampOut r`. -/
def compressOut (X : (Fin P.L → W.Sm) → CMatrix (OmegaOut2 P k)) : CMatrix (OmegaOut2 P k) :=
  ∑ r : Fin P.L → W.Sm, (W.sampOut r)ᴴ * X r * W.sampOut r

theorem compressRefEnv_eq_set_univ (X : (Fin P.L → W.Sm) → CMatrix (RefEnv2 P.L k)) :
    W.compressRefEnv X = W.compressRefEnvSet Finset.univ X := by
  simp [compressRefEnv, compressRefEnvSet, sampRefEnv, sampEnv]

theorem compressOut_lift (X : (Fin P.L → W.Sm) → CMatrix (RefEnv2 P.L k)) :
    W.compressOut (fun r => lift P (X r)) = lift P (W.compressRefEnv X) := by
  simp only [compressOut, compressRefEnv, sampOut, lift_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [lift_conjTranspose, ← lift_mul, ← lift_mul]

theorem compressOutSet_lift (I : Finset (Fin P.L))
    (X : (Fin P.L → W.Sm) → CMatrix (RefEnv2 P.L k)) :
    W.compressOutSet I (fun r => lift P (X r)) = lift P (W.compressRefEnvSet I X) := by
  simp only [compressOutSet, compressRefEnvSet, sampOutSet, lift_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [lift_conjTranspose, ← lift_mul, ← lift_mul]

private theorem assoc_comm_sandwich {α : Type*} [Fintype α] [DecidableEq α] (S S' K K' X : CMatrix α)
    (h : K * X = X * K) : S' * K' * X * (K * S) = S' * ((K' * K) * X) * S := by
  calc S' * K' * X * (K * S)
      = S' * K' * (X * K) * S := by simp only [Matrix.mul_assoc]
    _ = S' * K' * (K * X) * S := by rw [← h]
    _ = S' * ((K' * K) * X) * S := by simp only [Matrix.mul_assoc]

private theorem wtEnvReg_mul_sampEnvSet {I : Finset (Fin P.L)} {j : Fin P.L} (hj : j ∉ I)
    (r : Fin P.L → W.Sm) :
    wtEnvReg j (W.sampK j (r j)) * W.sampEnvSet I r = W.sampEnvSet (insert j I) r := by
  ext κ' κ
  rw [Matrix.mul_apply, sampEnvSet_apply, Finset.sum_eq_single (Function.update κ' j (κ j))]
  · rw [wtEnvReg_apply, sampEnvSet_apply]
    have hu : Function.update κ' j none = Function.update (Function.update κ' j (κ j)) j none := by
      simp [Function.update_idem]
    rw [if_pos hu, Function.update_self]
    rw [← Finset.mul_prod_erase Finset.univ
          (fun i => (if i ∈ I then W.sampK i (r i) else 1) (Function.update κ' j (κ j) i) (κ i))
          (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ
          (fun i => (if i ∈ insert j I then W.sampK i (r i) else 1) (κ' i) (κ i))
          (Finset.mem_univ j)]
    simp only [hj, Finset.mem_insert_self, ↓reduceIte]
    rw [Function.update_self, Matrix.one_apply_eq, one_mul]
    refine congrArg (W.sampK j (r j) (κ' j) (κ j) * ·) (Finset.prod_congr rfl fun i hi => ?_)
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    simp [hij, Function.update_of_ne hij]
  · intro κ'' _ hne
    rw [wtEnvReg_apply, sampEnvSet_apply]
    split_ifs with hu
    · by_cases hkj : κ'' j = κ j
      · exfalso; apply hne; funext i
        by_cases hij : i = j
        · subst hij; simp [hkj]
        · have := congrFun hu i
          simpa [Function.update_of_ne hij] using this.symm
      · have hz : (∏ i : Fin P.L, (if i ∈ I then W.sampK i (r i) else 1) (κ'' i) (κ i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, Matrix.one_apply_ne hkj])
        rw [hz, mul_zero]
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem compressRefEnvSet_insert {I : Finset (Fin P.L)} {j : Fin P.L} (hj : j ∉ I)
    (X : (Fin P.L → W.Sm) → CMatrix (RefEnv2 P.L k))
    (hdep : ∀ r x, (∀ i ∉ insert j I, r i = W.tails) → X (Function.update r j x) = X r)
    (hact : ∀ r (M : CMatrix (Option (Lab2 k ⊕ Lab2 k))),
      Commute (envToRefEnv (wtEnvReg j M)) (X r)) :
    W.compressRefEnvSet (insert j I) X = W.compressRefEnvSet I X := by
  let F (S : Finset (Fin P.L)) : Finset (Fin P.L → W.Sm) :=
    Finset.univ.filter fun r : Fin P.L → W.Sm => ∀ i ∉ S, r i = W.tails
  have hterm : ∀ r : Fin P.L → W.Sm,
      (envToRefEnv (W.sampEnvSet (insert j I) r))ᴴ * X r *
          envToRefEnv (W.sampEnvSet (insert j I) r) =
        (envToRefEnv (W.sampEnvSet I r))ᴴ *
          (envToRefEnv (wtEnvReg j ((W.sampK j (r j))ᴴ * W.sampK j (r j))) * X r) *
          envToRefEnv (W.sampEnvSet I r) := by
    intro r
    rw [← W.wtEnvReg_mul_sampEnvSet hj r, envToRefEnv_mul, Matrix.conjTranspose_mul,
      envToRefEnv_conjTranspose, envToRefEnv_conjTranspose, wtEnvReg_conjTranspose,
      assoc_comm_sandwich _ _ _ _ _ (hact r (W.sampK j (r j))).eq,
      ← envToRefEnv_mul, ← wtEnvReg_mul, ← envToRefEnv_conjTranspose]
  change ∑ r ∈ F (insert j I),
      (envToRefEnv (W.sampEnvSet (insert j I) r))ᴴ * X r *
        envToRefEnv (W.sampEnvSet (insert j I) r) =
    ∑ r ∈ F I, (envToRefEnv (W.sampEnvSet I r))ᴴ * X r * envToRefEnv (W.sampEnvSet I r)
  simp_rw [hterm]
  have hbij :
      ∑ r ∈ F (insert j I),
          (envToRefEnv (W.sampEnvSet I r))ᴴ *
            (envToRefEnv (wtEnvReg j ((W.sampK j (r j))ᴴ * W.sampK j (r j))) * X r) *
            envToRefEnv (W.sampEnvSet I r) =
        ∑ p ∈ F I ×ˢ (Finset.univ : Finset W.Sm),
          (envToRefEnv (W.sampEnvSet I p.1))ᴴ *
            (envToRefEnv (wtEnvReg j ((W.sampK j p.2)ᴴ * W.sampK j p.2)) * X p.1) *
            envToRefEnv (W.sampEnvSet I p.1) := by
    refine Finset.sum_bij (fun r _ => (Function.update r j W.tails, r j)) ?_ ?_ ?_ ?_
    · intro r hr
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩,
        Finset.mem_univ _⟩
      by_cases hij : i = j
      · subst hij; simp
      · have hi' : i ∉ insert j I := by simp [hij, hi]
        simpa [Function.update_of_ne hij] using (Finset.mem_filter.mp hr).2 i hi'
    · intro r₁ _ r₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      funext i
      by_cases hij : i = j
      · subst hij; exact h2
      · have := congrFun h1 i
        simpa [Function.update_of_ne hij] using this
    · intro ⟨r₀, x⟩ hp
      have hr₀ := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      refine ⟨Function.update r₀ j x,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩, ?_⟩
      · have hij : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self j I)
        have hiI : i ∉ I := fun h => hi (Finset.mem_insert_of_mem h)
        simpa [Function.update_of_ne hij] using hr₀ i hiI
      · refine Prod.ext ?_ (by simp)
        funext i
        by_cases hij : i = j
        · subst hij
          have hi' : r₀ i = W.tails := hr₀ i hj
          simp [hi']
        · simp [Function.update_of_ne hij]
    · intro r hr
      have hsame : ∀ i ∈ I, r i = Function.update r j W.tails i := fun i hi => by
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp [Function.update_of_ne hij]
      have hx : X r = X (Function.update r j W.tails) := by
        have := hdep r W.tails (Finset.mem_filter.mp hr).2
        exact this.symm
      rw [W.sampEnvSet_congr hsame, hx]
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun r₀ _ => ?_
  calc ∑ x : W.Sm,
          (envToRefEnv (W.sampEnvSet I r₀))ᴴ *
            (envToRefEnv (wtEnvReg j ((W.sampK j x)ᴴ * W.sampK j x)) * X r₀) *
            envToRefEnv (W.sampEnvSet I r₀)
      = (envToRefEnv (W.sampEnvSet I r₀))ᴴ *
          ((∑ x : W.Sm, envToRefEnv (wtEnvReg j ((W.sampK j x)ᴴ * W.sampK j x))) * X r₀) *
          envToRefEnv (W.sampEnvSet I r₀) := by
        simp only [← Matrix.mul_sum, ← Matrix.sum_mul]
    _ = (envToRefEnv (W.sampEnvSet I r₀))ᴴ * X r₀ * envToRefEnv (W.sampEnvSet I r₀) := by
        rw [← envToRefEnv_sum, ← wtEnvReg_sum, W.sampK_complete j, wtEnvReg_one, envToRefEnv_one,
          Matrix.one_mul]

/-- **Slot cancellation in sample compression**: if `I ⊆ J` and `X r` neither depends on `r j` nor
acts on slot `j` for `j ∈ J \ I`, then the measurements on `J \ I` cancel by `sampK_complete`. -/
theorem compressRefEnvSet_eq_of_subset {I J : Finset (Fin P.L)} (hIJ : I ⊆ J)
    (X : (Fin P.L → W.Sm) → CMatrix (RefEnv2 P.L k))
    (hdep : ∀ r r', (∀ j ∈ I, r j = r' j) → (∀ j ∉ J, r j = r' j) → X r = X r')
    (hact : ∀ r (j : Fin P.L), j ∈ J → j ∉ I →
      ∀ M : CMatrix (Option (Lab2 k ⊕ Lab2 k)), Commute (envToRefEnv (wtEnvReg j M)) (X r)) :
    W.compressRefEnvSet J X = W.compressRefEnvSet I X := by
  have haux : ∀ (K : Finset (Fin P.L)), K ⊆ J \ I →
      W.compressRefEnvSet (I ∪ K) X = W.compressRefEnvSet I X := by
    intro K
    induction K using Finset.induction_on with
    | empty => intro _; simp
    | insert j K hjK ih =>
      intro hsub
      have hjJI : j ∈ J \ I := hsub (Finset.mem_insert_self j K)
      have hjJ : j ∈ J := (Finset.mem_sdiff.mp hjJI).1
      have hjI : j ∉ I := (Finset.mem_sdiff.mp hjJI).2
      have hKsub : K ⊆ J \ I := fun i hi => hsub (Finset.mem_insert_of_mem hi)
      have hjnot : j ∉ I ∪ K := by simp [hjI, hjK]
      rw [show I ∪ insert j K = insert j (I ∪ K) by ext i; simp]
      rw [W.compressRefEnvSet_insert hjnot X
        (fun r x hr => hdep _ _
          (fun i hi => by
            have hij : i ≠ j := fun h => hjI (h ▸ hi)
            simp [Function.update_of_ne hij])
          (fun i hi => by
            have hij : i ≠ j := fun h => hi (h ▸ hjJ)
            simp [Function.update_of_ne hij]))
        (fun r M => hact r j hjJ hjI M)]
      exact ih hKsub
  have heq : I ∪ (J \ I) = J := Finset.union_sdiff_of_subset hIJ
  simpa [heq] using haux (J \ I) (Finset.Subset.refl _)

theorem suppLE_compressRefEnvSet (t : Fin P.L) {I : Finset (Fin P.L)}
    (hI : ∀ j ∈ I, (j : ℕ) ≤ t) (X : (Fin P.L → W.Sm) → CMatrix (RefEnv2 P.L k))
    (hX : ∀ r, SuppLE (t : ℕ) (X r)) : SuppLE (t : ℕ) (W.compressRefEnvSet I X) := by
  have hsamp : ∀ r : Fin P.L → W.Sm, SuppLE (t : ℕ) (envToRefEnv (W.sampEnvSet I r)) := by
    intro r r₁ r₂ κ₁ κ₂
    simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul]
    by_cases hrr : r₁ = r₂
    · subst hrr
      simp only [↓reduceIte]
      by_cases htail : ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → κ₁ j = κ₂ j
      · rw [if_pos htail, sampEnvSet_apply, sampEnvSet_apply]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hlt : (j : ℕ) < (t : ℕ) + 1
        · simp only [cutEnv_apply, if_pos hlt]
        · have hjnot : j ∉ I := fun hj => by
            have := hI j hj; omega
          simp only [hjnot, ↓reduceIte, cutEnv_apply, if_neg hlt, Matrix.one_apply,
            htail j (not_lt.mp hlt)]
      · rw [if_neg htail, sampEnvSet_apply]
        push Not at htail
        obtain ⟨j, hge, hne⟩ := htail
        have hjnot : j ∉ I := fun hj => by
          have := hI j hj; omega
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjnot, Matrix.one_apply_ne hne])
    · simp [hrr]
  exact SuppLT.sum _ fun r _ => ((hsamp r).conjTranspose.mul (hX r)).mul (hsamp r)

/-! ### Weighted operators `𝒰_i`, `R_s`, `D_s`, `J_i`, `E_{st}` (D14) -/

/-- Weighted `u`-operator `𝒰_i(Q)(r) = c_i(r) C_i^u(r) Q_{u_i} C_i^u(r)` on `Env2 P.L k`. -/
def Ui (i : Fin P.L) (r : Fin P.L → W.Sm) (Q : CMatrix (TC.Dat k)) : CMatrix (Env2 P.L k) :=
  W.c i r * W.Cu i r * (wtEnvRegs P.L k).op1 (.slotIn i) Q * W.Cu i r

/-- Normalized `v`-weight `R_s(r) = (2^k / Tr C_s^v(r)) • C_s^v(r)` on `Dat k` (`av R_s = 1`). -/
def Rs (s : Fin P.L) (r : Fin P.L → W.Sm) : CMatrix (TC.Dat k) :=
  ((2 ^ k : ℂ) / (W.Cv s r).trace) • W.Cv s r

/-- Weighted `v`-operator `D_s(Q)(r) = (R_s(r) Q R_s(r))_{v_s}` on `Env2 P.L k`. -/
def Ds (s : Fin P.L) (r : Fin P.L → W.Sm) (Q : CMatrix (TC.Dat k)) : CMatrix (Env2 P.L k) :=
  (wtEnvRegs P.L k).op1 (.slotOut s) (W.Rs s r * Q * W.Rs s r)

/-- Weighted reference test `J_i(R)(r) = c_i C_i^u (Φ_{R u_i} - I/N) C_i^u` on `RefEnv2 P.L k`
(zero convention: vanishes where `u_i` is absent). -/
def Jref (i : Fin P.L) (r : Fin P.L → W.Sm) : CMatrix (RefEnv2 P.L k) :=
  envToRefEnv (W.c i r * W.Cu i r) *
    (wtRefEnvRegs P.L k).op2 .ref (.slotIn i) (bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1) *
    envToRefEnv (W.Cu i r)

/-- Weighted output test `J_i(F)(r) = c_i C_i^u (Φ_{F u_i} - I/N) C_i^u` on `OmegaOut2 P k`
(zero convention: vanishes where `F` or `u_i` is absent). -/
def Jout (i : Fin P.L) (r : Fin P.L → W.Sm) : CMatrix (OmegaOut2 P k) :=
  lift P (envToRefEnv (W.c i r * W.Cu i r)) *
    (wtOutRegs P S).op2 .out (.slotIn i) (bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1) *
    lift P (envToRefEnv (W.Cu i r))

/-- Weighted middle pair `E_{st}(r) = (R_s)_{v_s} Φ_{v_s v_t} (R_s)_{v_s}` on `Env2 P.L k`. -/
def Est (s t : Fin P.L) (r : Fin P.L → W.Sm) : CMatrix (Env2 P.L k) :=
  (wtEnvRegs P.L k).op1 (.slotOut s) (W.Rs s r) *
    (wtEnvRegs P.L k).op2 (.slotOut s) (.slotOut t) (bellProj (TC.Dat k)) *
    (wtEnvRegs P.L k).op1 (.slotOut s) (W.Rs s r)

theorem trace_Rs (s : Fin P.L) (r : Fin P.L → W.Sm) : (W.Rs s r).trace = 2 ^ k := by
  rw [Rs, Matrix.trace_smul, smul_eq_mul, div_mul_cancel₀ _ (W.Cv_trace_ne_zero s r)]

theorem Rs_isHermitian (s : Fin P.L) (r : Fin P.L → W.Sm) : (W.Rs s r).IsHermitian := by
  have htr : star (W.Cv s r).trace = (W.Cv s r).trace := by
    rw [← Matrix.trace_conjTranspose, (W.Cv_isHermitian s r).eq]
  show (W.Rs s r)ᴴ = W.Rs s r
  rw [Rs, Matrix.conjTranspose_smul, (W.Cv_isHermitian s r).eq]
  congr 1
  simp [htr]

theorem Ui_isHermitian (i : Fin P.L) (r : Fin P.L → W.Sm) {Q : CMatrix (TC.Dat k)}
    (hQ : Q.IsHermitian) : (W.Ui i r Q).IsHermitian := by
  show (W.c i r * W.Cu i r * (wtEnvRegs P.L k).op1 (.slotIn i) Q * W.Cu i r)ᴴ =
    W.c i r * W.Cu i r * (wtEnvRegs P.L k).op1 (.slotIn i) Q * W.Cu i r
  simp only [Matrix.conjTranspose_mul, (W.Cu_isHermitian i r).eq, (W.c_isHermitian i r).eq,
    ((wtEnvRegs P.L k).op1_isHermitian (.slotIn i) hQ).eq, Matrix.mul_assoc]
  rw [← (W.c_comm_Cu i r).eq,
    ← Matrix.mul_assoc ((wtEnvRegs P.L k).op1 (.slotIn i) Q) (W.c i r),
    ← (W.c_comm_op1 i r Q).eq, Matrix.mul_assoc (W.c i r),
    ← Matrix.mul_assoc (W.Cu i r) (W.c i r), ← (W.c_comm_Cu i r).eq, Matrix.mul_assoc]

theorem Ui_uSupp (i : Fin P.L) (r : Fin P.L → W.Sm) (Q : CMatrix (TC.Dat k)) :
    USupp (boxMask P i) (W.Ui i r Q) := by
  have hi : boxMask P i i = true := by simp [boxMask]
  exact (((W.c_uSupp i r).mul (W.Cu_uSupp i r)).mul (uSupp_op1_slotIn hi Q)).mul (W.Cu_uSupp i r)

theorem Ds_isHermitian (s : Fin P.L) (r : Fin P.L → W.Sm) {Q : CMatrix (TC.Dat k)}
    (hQ : Q.IsHermitian) : (W.Ds s r Q).IsHermitian := by
  refine (wtEnvRegs P.L k).op1_isHermitian (.slotOut s) ?_
  show (W.Rs s r * Q * W.Rs s r)ᴴ = W.Rs s r * Q * W.Rs s r
  simp only [Matrix.conjTranspose_mul, (W.Rs_isHermitian s r).eq, hQ.eq, Matrix.mul_assoc]

/-- Plan's `comm_c`: `c_i` commutes with `av_{u_i}(C_i^u)` and `av_{u_i}((C_i^u)²)`. -/
theorem c_comm_avg_Cu (i : Fin P.L) (r : Fin P.L → W.Sm) :
    Commute (W.c i r) (wtAvAt (wtEnvRegs P.L k) (.slotIn i) (W.Cu i r)) ∧
      Commute (W.c i r) (wtAvAt (wtEnvRegs P.L k) (.slotIn i) (W.Cu i r * W.Cu i r)) := by
  constructor
  · show W.c i r * wtAvAt (wtEnvRegs P.L k) (.slotIn i) (W.Cu i r) =
      wtAvAt (wtEnvRegs P.L k) (.slotIn i) (W.Cu i r) * W.c i r
    rw [← wtAvAt_mul_left _ (W.c_comm_op1 i r), ← wtAvAt_mul_right _ (W.c_comm_op1 i r),
      (W.c_comm_Cu i r).eq]
  · show W.c i r * wtAvAt (wtEnvRegs P.L k) (.slotIn i) (W.Cu i r * W.Cu i r) =
      wtAvAt (wtEnvRegs P.L k) (.slotIn i) (W.Cu i r * W.Cu i r) * W.c i r
    rw [← wtAvAt_mul_left _ (W.c_comm_op1 i r), ← wtAvAt_mul_right _ (W.c_comm_op1 i r),
      ((W.c_comm_Cu i r).mul_right (W.c_comm_Cu i r)).eq]

/-! ### C40: Same-slot identities -/

private theorem wtOrdProjReg_mul_sampK_tails (i : Fin P.L) :
    wtOrdProjReg k * W.sampK i W.tails = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • wtOrdProjReg k := by
  rw [W.sampK_tails i, Matrix.mul_add, Matrix.mul_smul, wtOrdProjReg_mul_self,
    Matrix.mul_sub, Matrix.mul_one, wtOrdProjReg_mul_self, sub_self, add_zero]

private theorem sampK_tails_adj_mul_wtOrdProjReg (i : Fin P.L) :
    (W.sampK i W.tails)ᴴ * wtOrdProjReg k = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • wtOrdProjReg k := by
  have h := congrArg Matrix.conjTranspose (W.wtOrdProjReg_mul_sampK_tails i)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
    wtOrdProjReg_isHermitian.eq, star_inv₀, Complex.star_def, Complex.conj_ofReal] using h

private theorem two_mul_inv_sqrt2_sq :
    (2 : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_inv, hsq]
  norm_num

/-- **C40(a) (single-register coin average)**:
`K_tailsᴴ (2 Π^ord X Π^ord) K_tails = Π^ord X Π^ord`. -/
theorem coin_average_reg (i : Fin P.L) (X : CMatrix (Option (Lab2 k ⊕ Lab2 k))) :
    (W.sampK i W.tails)ᴴ * ((2 : ℂ) • (wtOrdProjReg k * X * wtOrdProjReg k)) * W.sampK i W.tails =
      wtOrdProjReg k * X * wtOrdProjReg k := by
  rw [Matrix.mul_smul, Matrix.smul_mul]
  calc (2 : ℂ) • ((W.sampK i W.tails)ᴴ * (wtOrdProjReg k * X * wtOrdProjReg k) * W.sampK i W.tails)
      = (2 : ℂ) • (((W.sampK i W.tails)ᴴ * wtOrdProjReg k) * X *
          (wtOrdProjReg k * W.sampK i W.tails)) := by simp only [Matrix.mul_assoc]
    _ = (2 : ℂ) • ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • wtOrdProjReg k) * X *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • wtOrdProjReg k)) := by
        rw [W.sampK_tails_adj_mul_wtOrdProjReg i, W.wtOrdProjReg_mul_sampK_tails i]
    _ = ((2 : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) •
          (wtOrdProjReg k * X * wtOrdProjReg k) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = wtOrdProjReg k * X * wtOrdProjReg k := by
        rw [two_mul_inv_sqrt2_sq, one_smul]

private theorem coin_sandwich {α : Type*} [Fintype α] (S S' K K' P X : CMatrix α)
    (hL : K' * P = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • P)
    (hR : P * K = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • P) :
    S' * K' * ((2 : ℂ) • (P * X * P)) * (K * S) = S' * (P * X * P) * S := by
  calc S' * K' * ((2 : ℂ) • (P * X * P)) * (K * S)
      = (2 : ℂ) • (S' * ((K' * P) * X * (P * K)) * S) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = ((2 : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) •
          (S' * (P * X * P) * S) := by
        rw [hL, hR]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = S' * (P * X * P) * S := by
        rw [two_mul_inv_sqrt2_sq, one_smul]

/-- **C40(a) (compressed coin average)**: compressing `2 o_t(r) X(r) o_t(r)` by `𝒲` averages out
the coin at `t`, removing `sampK t` and leaving `Π^ord_t X Π^ord_t` under
`compressRefEnvSet (univ.erase t)`. -/
theorem coin_average (t : Fin P.L) (X : (Fin P.L → W.Sm) → CMatrix (RefEnv2 P.L k)) :
    W.compressRefEnv (fun r =>
        (2 : ℂ) • (envToRefEnv (W.oEnv t r) * X r * envToRefEnv (W.oEnv t r))) =
      W.compressRefEnvSet (Finset.univ.erase t) (fun r =>
        envToRefEnv (wtOrdProjEnv t) * X r * envToRefEnv (wtOrdProjEnv t)) := by
  let F : Finset (Fin P.L → W.Sm) :=
    Finset.univ.filter fun r : Fin P.L → W.Sm => ∀ j ∉ Finset.univ.erase t, r j = W.tails
  rw [compressRefEnv, compressRefEnvSet]
  change ∑ r : Fin P.L → W.Sm, _ = ∑ r ∈ F, _
  rw [← Finset.sum_subset (Finset.subset_univ F)]
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hrt : r t = W.tails := (Finset.mem_filter.mp hr).2 t (Finset.notMem_erase t _)
    have hsamp : W.sampEnv r = wtEnvReg t (W.sampK t W.tails) * W.sampEnvSet (Finset.univ.erase t) r := by
      have hins := W.wtEnvReg_mul_sampEnvSet (Finset.notMem_erase t Finset.univ) r
      simpa only [Finset.insert_erase (Finset.mem_univ t), hrt, sampEnv] using hins.symm
    rw [sampRefEnv, hsamp, oEnv, if_pos hrt, wtOrdProjEnv, envToRefEnv_mul,
      Matrix.conjTranspose_mul, envToRefEnv_conjTranspose, envToRefEnv_conjTranspose,
      wtEnvReg_conjTranspose]
    have hsmul : wtEnvReg (L := P.L) t (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • wtOrdProjReg k) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • wtEnvReg t (wtOrdProjReg k) := by
      ext κ' κ; simp only [wtEnvReg_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
    have hL : envToRefEnv (wtEnvReg t (W.sampK t W.tails)ᴴ) * envToRefEnv (wtEnvReg t (wtOrdProjReg k)) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • envToRefEnv (wtEnvReg t (wtOrdProjReg k)) := by
      rw [← envToRefEnv_mul, ← wtEnvReg_mul, W.sampK_tails_adj_mul_wtOrdProjReg t, hsmul,
        envToRefEnv_smul]
    have hR : envToRefEnv (wtEnvReg t (wtOrdProjReg k)) * envToRefEnv (wtEnvReg t (W.sampK t W.tails)) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • envToRefEnv (wtEnvReg t (wtOrdProjReg k)) := by
      rw [← envToRefEnv_mul, ← wtEnvReg_mul, W.wtOrdProjReg_mul_sampK_tails t, hsmul,
        envToRefEnv_smul]
    rw [coin_sandwich _ _ _ _ _ _ hL hR, ← envToRefEnv_conjTranspose]
  · intro r _ hnot
    have hne : r t ≠ W.tails := by
      intro hrt
      apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
      have hjt : j = t := by
        by_contra h; exact hj (Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩)
      exact hjt ▸ hrt
    simp [oEnv, hne]

/-- **C40(b) (`J` expansion at `R`)**: `J_i(R) = N⁻¹ ∑_{H ≠ I} H_R 𝒰_i(Hᵀ)`. -/
theorem Jref_expand (i : Fin P.L) (r : Fin P.L → W.Sm) :
    W.Jref i r = (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : PIdx k),
      (wtRefEnvRegs P.L k).op1 .ref (pauli H) * envToRefEnv (W.Ui i r (pauli H)ᵀ) := by
  have hne : (TC.Addr.ref : TC.Addr P.L) ≠ .slotIn i := by simp
  rw [Jref, show bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1 =
      (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : PIdx k), pauli H ⊗ₖ (pauli H)ᵀ from
    bell_sub_eq_pauli_sum k,
    (wtRefEnvRegs P.L k).op2_smul, (wtRefEnvRegs P.L k).op2_sum]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [← (wtRefEnvRegs P.L k).op1_mul_op1 hne, wtRefEnvRegs_op1_slotIn, Ui]
  have hc := (wtRefEnvRegs_op1_ref_comm_envToRefEnv (L := P.L) (k := k) (pauli H)
    (W.c i r * W.Cu i r)).eq
  calc envToRefEnv (W.c i r * W.Cu i r) *
          ((wtRefEnvRegs P.L k).op1 .ref (pauli H) *
            envToRefEnv ((wtEnvRegs P.L k).op1 (.slotIn i) (pauli H)ᵀ)) *
          envToRefEnv (W.Cu i r)
      = (envToRefEnv (W.c i r * W.Cu i r) * (wtRefEnvRegs P.L k).op1 .ref (pauli H)) *
          (envToRefEnv ((wtEnvRegs P.L k).op1 (.slotIn i) (pauli H)ᵀ) *
            envToRefEnv (W.Cu i r)) := by simp only [Matrix.mul_assoc]
    _ = ((wtRefEnvRegs P.L k).op1 .ref (pauli H) * envToRefEnv (W.c i r * W.Cu i r)) *
          (envToRefEnv ((wtEnvRegs P.L k).op1 (.slotIn i) (pauli H)ᵀ) *
            envToRefEnv (W.Cu i r)) := by rw [← hc]
    _ = _ := by simp only [envToRefEnv_mul, Matrix.mul_assoc]

/-- **C40(b) (`J` expansion at `F`)**: `J_i(F) = N⁻¹ ∑_{H ≠ I} H_F 𝒰_i(Hᵀ)`. -/
theorem Jout_expand (i : Fin P.L) (r : Fin P.L → W.Sm) :
    W.Jout i r = (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : PIdx k),
      (wtOutRegs P S).op1 .out (pauli H) * lift P (envToRefEnv (W.Ui i r (pauli H)ᵀ)) := by
  have hne : (TC.Addr.out : TC.Addr P.L) ≠ .slotIn i := by simp
  rw [Jout, show bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1 =
      (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : PIdx k), pauli H ⊗ₖ (pauli H)ᵀ from
    bell_sub_eq_pauli_sum k,
    (wtOutRegs P S).op2_smul, (wtOutRegs P S).op2_sum]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [← (wtOutRegs P S).op1_mul_op1 hne,
    wtOutRegs_op1_of_ne_out P S (show (TC.Addr.slotIn i : TC.Addr P.L) ≠ .out by simp),
    wtRefEnvRegs_op1_slotIn, Ui]
  have hc := (wtOutRegs_op1_out_comm_lift P S (pauli H) (envToRefEnv (W.c i r * W.Cu i r))).eq
  calc lift P (envToRefEnv (W.c i r * W.Cu i r)) *
          ((wtOutRegs P S).op1 .out (pauli H) *
            lift P (envToRefEnv ((wtEnvRegs P.L k).op1 (.slotIn i) (pauli H)ᵀ))) *
          lift P (envToRefEnv (W.Cu i r))
      = (lift P (envToRefEnv (W.c i r * W.Cu i r)) * (wtOutRegs P S).op1 .out (pauli H)) *
          (lift P (envToRefEnv ((wtEnvRegs P.L k).op1 (.slotIn i) (pauli H)ᵀ)) *
            lift P (envToRefEnv (W.Cu i r))) := by simp only [Matrix.mul_assoc]
    _ = ((wtOutRegs P S).op1 .out (pauli H) * lift P (envToRefEnv (W.c i r * W.Cu i r))) *
          (lift P (envToRefEnv ((wtEnvRegs P.L k).op1 (.slotIn i) (pauli H)ᵀ)) *
            lift P (envToRefEnv (W.Cu i r))) := by rw [← hc]
    _ = _ := by simp only [envToRefEnv_mul, lift_mul, Matrix.mul_assoc]

/-- **C40(c) (`E` expansion)**: for distinct slots `s ≠ t`,
`E_{st} = N⁻¹ ∑_L D_s(L) Lᵀ_{v_t}`. -/
theorem E_expand {s t : Fin P.L} (hst : s ≠ t) (r : Fin P.L → W.Sm) :
    W.Est s t r = (4 ^ k : ℂ)⁻¹ • ∑ L : PIdx k,
      W.Ds s r (pauli L) * (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ := by
  have hne : (TC.Addr.slotOut s : TC.Addr P.L) ≠ .slotOut t := fun h => hst (TC.Addr.slotOut.inj h)
  rw [Est, show bellProj (TC.Dat k) =
      (4 ^ k : ℂ)⁻¹ • ∑ L : PIdx k, pauli L ⊗ₖ (pauli L)ᵀ from bell_expansion k,
    (wtEnvRegs P.L k).op2_smul, (wtEnvRegs P.L k).op2_sum]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [← (wtEnvRegs P.L k).op1_mul_op1 hne, Ds]
  have hc := ((wtEnvRegs P.L k).op1_commute (Ne.symm hne) (pauli L)ᵀ (W.Rs s r)).eq
  calc (wtEnvRegs P.L k).op1 (.slotOut s) (W.Rs s r) *
          ((wtEnvRegs P.L k).op1 (.slotOut s) (pauli L) *
            (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ) *
          (wtEnvRegs P.L k).op1 (.slotOut s) (W.Rs s r)
      = ((wtEnvRegs P.L k).op1 (.slotOut s) (W.Rs s r) *
          (wtEnvRegs P.L k).op1 (.slotOut s) (pauli L)) *
          ((wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ *
            (wtEnvRegs P.L k).op1 (.slotOut s) (W.Rs s r)) := by simp only [Matrix.mul_assoc]
    _ = ((wtEnvRegs P.L k).op1 (.slotOut s) (W.Rs s r) *
          (wtEnvRegs P.L k).op1 (.slotOut s) (pauli L)) *
          ((wtEnvRegs P.L k).op1 (.slotOut s) (W.Rs s r) *
            (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ) := by rw [hc]
    _ = _ := by simp only [(wtEnvRegs P.L k).op1_mul, Matrix.mul_assoc]

/-- **C40(d) (`u`-calibration, `Ui` form)**:
`N⁻¹ ∑_{H ≠ I} av_{u_i}(𝒰_i(Hᵀ) Hᵀ_{u_i}) = κ · P_{u_i}`. -/
theorem calib_u_eq (i : Fin P.L) (r : Fin P.L → W.Sm) :
    (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : PIdx k),
        wtAvAt (wtEnvRegs P.L k) (.slotIn i)
          (W.Ui i r (pauli H)ᵀ * (wtEnvRegs P.L k).op1 (.slotIn i) (pauli H)ᵀ) =
      (1 - (4 ^ k : ℂ)⁻¹) • (wtEnvRegs P.L k).op1 (.slotIn i) 1 :=
  W.calib_u i r

/-- **C40(d) (`u`-calibration, untransposed Paulis)**:
`N⁻¹ ∑_{H ≠ I} av_{u_i}(𝒰_i(H) H_{u_i}) = κ · P_{u_i}`. -/
theorem calib_u_pauli (i : Fin P.L) (r : Fin P.L → W.Sm) :
    (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : PIdx k),
        wtAvAt (wtEnvRegs P.L k) (.slotIn i)
          (W.Ui i r (pauli H) * (wtEnvRegs P.L k).op1 (.slotIn i) (pauli H)) =
      (1 - (4 ^ k : ℂ)⁻¹) • (wtEnvRegs P.L k).op1 (.slotIn i) 1 := by
  rw [← W.calib_u_eq i r]
  refine congrArg ((4 ^ k : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun H _ => ?_)
  refine congrArg (wtAvAt (wtEnvRegs P.L k) (.slotIn i)) ?_
  have hs : ((-1 : ℂ) ^ wt H.1 H.2) * (-1 : ℂ) ^ wt H.1 H.2 = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp only [Ui, pauli_transpose, (wtEnvRegs P.L k).op1_smul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, hs, one_smul]

/-- **C40(d) (`v`-calibration)**: `N⁻¹ ∑_L av_{v_s}(D_s(L) L_{v_s}) = P_{v_s}` (follows from
`trace_Rs` and `LCPauli.pauli_twirl_trace`). -/
theorem calib_v (s : Fin P.L) (r : Fin P.L → W.Sm) :
    (4 ^ k : ℂ)⁻¹ • ∑ L : PIdx k,
        wtAvAt (wtEnvRegs P.L k) (.slotOut s)
          (W.Ds s r (pauli L) * (wtEnvRegs P.L k).op1 (.slotOut s) (pauli L)) =
      (wtEnvRegs P.L k).op1 (.slotOut s) 1 := by
  have hterm : ∀ L : PIdx k,
      wtAvAt (wtEnvRegs P.L k) (.slotOut s)
          (W.Ds s r (pauli L) * (wtEnvRegs P.L k).op1 (.slotOut s) (pauli L)) =
        ((W.Rs s r * pauli L * W.Rs s r * pauli L).trace / 2 ^ k) •
          (wtEnvRegs P.L k).op1 (.slotOut s) 1 := by
    intro L
    rw [Ds, ← (wtEnvRegs P.L k).op1_mul, wtAvAt_op1]
  simp_rw [hterm]
  rw [← Finset.sum_smul, smul_smul]
  have hcoeff :
      (4 ^ k : ℂ)⁻¹ * ∑ L : PIdx k, (W.Rs s r * pauli L * W.Rs s r * pauli L).trace / 2 ^ k =
        1 := by
    have h2ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    rw [← Finset.sum_div, ← mul_div_assoc, pauli_twirl_trace (W.Rs s r) (W.Rs s r),
      W.trace_Rs s r, mul_div_cancel_right₀ _ h2ne, div_self h2ne]
  rw [hcoeff, one_smul]

theorem Jref_isHermitian (i : Fin P.L) (r : Fin P.L → W.Sm) : (W.Jref i r).IsHermitian := by
  show (W.Jref i r)ᴴ = W.Jref i r
  rw [W.Jref_expand, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have h4 : star ((4 ^ k : ℂ)⁻¹) = (4 ^ k : ℂ)⁻¹ := by simp
  rw [h4]
  congr 1
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Matrix.conjTranspose_mul,
    ((wtRefEnvRegs P.L k).op1_isHermitian .ref (pauli_isHermitian H)).eq,
    (envToRefEnv_isHermitian (W.Ui_isHermitian i r (pauli_transpose_isHermitian H))).eq,
    (wtRefEnvRegs_op1_ref_comm_envToRefEnv _ _).eq]

theorem Jout_isHermitian (i : Fin P.L) (r : Fin P.L → W.Sm) : (W.Jout i r).IsHermitian := by
  show (W.Jout i r)ᴴ = W.Jout i r
  rw [W.Jout_expand, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have h4 : star ((4 ^ k : ℂ)⁻¹) = (4 ^ k : ℂ)⁻¹ := by simp
  rw [h4]
  congr 1
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Matrix.conjTranspose_mul,
    ((wtOutRegs P S).op1_isHermitian .out (pauli_isHermitian H)).eq,
    lift_conjTranspose,
    (envToRefEnv_isHermitian (W.Ui_isHermitian i r (pauli_transpose_isHermitian H))).eq,
    (wtOutRegs_op1_out_comm_lift P S _ _).eq]

theorem Est_isHermitian {s t : Fin P.L} (hst : s ≠ t) (r : Fin P.L → W.Sm) :
    (W.Est s t r).IsHermitian := by
  show (W.Est s t r)ᴴ = W.Est s t r
  rw [W.E_expand hst, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have h4 : star ((4 ^ k : ℂ)⁻¹) = (4 ^ k : ℂ)⁻¹ := by simp
  rw [h4]
  congr 1
  refine Finset.sum_congr rfl fun L _ => ?_
  have hne : TC.Addr.slotOut s ≠ TC.Addr.slotOut t := fun h => hst (TC.Addr.slotOut.inj h)
  rw [Matrix.conjTranspose_mul,
    ((wtEnvRegs P.L k).op1_isHermitian (.slotOut t) (pauli_transpose_isHermitian L)).eq,
    (W.Ds_isHermitian s r (pauli_isHermitian L)).eq, Ds,
    ((wtEnvRegs P.L k).op1_commute hne _ _).eq]

/-! ### Purified states, insertions, expectations, derivatives and norms (D14, C41–C45) -/

/-- Purified output `v_first(θ)` at `τ = 0`. -/
def vFirst (_ : WeightData S p P) (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  final P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false)

/-- Purified output `v_second(θ)` at `τ = 0`. -/
def vSecond (_ : WeightData S p P) (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  final P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S true)

/-- Corrected purified output `w_first(θ) = (C_first(θ) ⊗ 1)ᴴ v_first(θ)` at `τ = 0`
(definitionally `LCAlignment.alignW P S p 0 0 0 false θ`). -/
def wFirst (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  (outRefOp P (Lab2 k) (Lab2 k) (wtCorr S false θ))ᴴ *ᵥ W.vFirst θ

/-- Corrected purified output `w_second(θ) = (C_second(θ) ⊗ 1)ᴴ v_second(θ)` at `τ = 0`
(definitionally `LCAlignment.alignW P S p 0 0 0 true θ`). -/
def wSecond (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  (outRefOp P (Lab2 k) (Lab2 k) (wtCorr S true θ))ᴴ *ᵥ W.vSecond θ

/-- `χ_s(θ)` (D14, eq. `(Tinput)`): `v_first(θ)` with `Π_0 Z_h` inserted just before slot `s`. -/
def chiVec (_ : WeightData S p P) (s : Fin P.L) (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  runWith P (boxA2 S p 0 0 0 θ) (boxB2 S θ)
    (insAt P s (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s *
      liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .zero * S.Zh)))
    (basisInput S false)

/-- `ζ_t(θ)` (D14, C44): `v_first(θ)` with `Π_1 Z_h` inserted just before slot `t`. -/
def zetaVec (_ : WeightData S p P) (t : Fin P.L) (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  runWith P (boxA2 S p 0 0 0 θ) (boxB2 S θ)
    (insAt P t (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t *
      liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .one * S.Zh)))
    (basisInput S false)

/-- Pointwise input correlation `T(θ) = ∑_{s at A} ⟨𝒲 v_first | Z_{h'} (2 o_s J_s(R)) | 𝒲 χ_s⟩`
(D14, eq. `(Tinput)`). -/
def Tθ (θ : Theta2 k) : ℂ :=
  ∑ s ∈ slotsA P,
    star (W.vFirst θ) ⬝ᵥ
      ((outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *
        lift P (W.compressRefEnv fun r => (2 : ℂ) • (envToRefEnv (W.oEnv s r) * W.Jref s r))) *ᵥ
        W.chiVec s θ)

/-- Expected input correlation `E T`. -/
def ET : ℂ := ∫ θ, W.Tθ θ ∂(haar2 k)

/-- `Tθ` written explicitly as a sum over sample records `r` on `𝒲 v_first` and `𝒲 χ_s`. -/
theorem Tθ_eq_sum_samp (θ : Theta2 k) :
    W.Tθ θ = ∑ s ∈ slotsA P, ∑ r : Fin P.L → W.Sm,
      star (W.sampOut r *ᵥ W.vFirst θ) ⬝ᵥ
        ((outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *
          ((2 : ℂ) • lift P (envToRefEnv (W.oEnv s r) * W.Jref s r))) *ᵥ
          (W.sampOut r *ᵥ W.chiVec s θ)) := by
  rw [Tθ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← W.compressOut_lift, compressOut, Finset.mul_sum, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcomm : Commute (outRefOp P (Lab2 k) (Lab2 k) (refZh' k D)) (W.sampOut r)ᴴ := by
    show outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) * (W.sampOut r)ᴴ =
      (W.sampOut r)ᴴ * outRefOp P (Lab2 k) (Lab2 k) (refZh' k D)
    rw [refZh', outRefOp_one_kron, sampOut, sampRefEnv, lift_conjTranspose,
      envToRefEnv_conjTranspose, ← lift_mul, ← lift_mul, envToRefEnv,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
  rw [lift_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm.eq,
    Matrix.mul_assoc (W.sampOut r)ᴴ, Matrix.mul_assoc (W.sampOut r)ᴴ,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

/-- Pointwise intermediate overlap `L_*(θ)` of C44 cases 3 and 4 (with the sampling coin at `t`
and all slots `> s` averaged out via `compressRefEnvSet (slotsLE P.L s)`). -/
def Lstarθ (θ : Theta2 k) : ℂ :=
  ∑ s ∈ slotsA P,
    ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ (s : ℕ) < t),
      star (W.vFirst θ) ⬝ᵥ
        ((outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *
          lift P (W.compressRefEnvSet (slotsLE P.L s) fun r =>
            (2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
              envToRefEnv (W.Est s t r)))) *ᵥ
          W.zetaVec t θ)

/-- Expected intermediate overlap `L_* = E L_*(θ)`. -/
def Lstar : ℂ := ∫ θ, W.Lstarθ θ ∂(haar2 k)

/-- Slot coefficient `B^W_{L s}` of the `W`-variation (`N⁻¹ Π^mark_s x_s J_s(R) Lᵀ_{v_s}`,
compressed by `𝒲`; `0` at `B`-slots). -/
def BW (L : PIdx k) (s : Fin P.L) : CMatrix (RefEnv2 P.L k) :=
  if P.pattern s = false then
    W.compressRefEnv fun r =>
      (4 ^ k : ℂ)⁻¹ • (envToRefEnv (wtMarkSignEnv s) * W.Jref s r *
        (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ)
  else 0

/-- Summed `W`-variation coefficient `B_L = ∑_s B^W_{L s}` (D14, C42). -/
def BL (L : PIdx k) : CMatrix (RefEnv2 P.L k) :=
  ∑ s : Fin P.L, W.BW L s

/-- Weighted mark output test `M_W = Π^C_0 Π_⊥ 𝒲ᴴ (∑_{s at A} Π^mark_s x_s J_s(R) Φ_{F v_s}) 𝒲`
(D14, C42). -/
def MW : CMatrix (OmegaOut2 P k) :=
  outRefOp P (Lab2 k) (Lab2 k) (wtCtrlBotProj S 0) *
    W.compressOut fun r =>
      ∑ s ∈ slotsA P,
        lift P (envToRefEnv (wtMarkSignEnv s) * W.Jref s r) *
          (wtOutRegs P S).op2 .out (.slotOut s) (bellProj (TC.Dat k))

/-- Weighted mark score `a_* = E Re ⟨w_first | Σ M_W | w_first⟩` (D14, Lemma 10). -/
def aStar : ℝ :=
  ∫ θ, (star (W.wFirst θ) ⬝ᵥ
    ((outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.MW) *ᵥ W.wFirst θ)).re ∂(haar2 k)

/-- Slot coefficient `B^V_{H t}` of the `V`-variation in order `first`
(`N⁻¹ ∑_{s < t} 4 o_s o_t x_s y_t J_s(R) 𝒰_t(Hᵀ) E_{st}`, compressed by `𝒲`; `0` at `A`-slots). -/
def BV (H : PIdx k) (t : Fin P.L) : CMatrix (RefEnv2 P.L k) :=
  if P.pattern t = true then
    W.compressRefEnv fun r =>
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
        (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
          (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) *
            W.Jref s r * envToRefEnv (W.Ui t r (pauli H)ᵀ * W.Est s t r)))
  else 0

/-- Summed `V`-variation coefficient `B^V_H = ∑_t B^V_{H t}`. -/
def BVsum (H : PIdx k) : CMatrix (RefEnv2 P.L k) :=
  ∑ t : Fin P.L, W.BV H t

/-- Slot coefficient `B^G_{L s}` of the subtracted `G`-variation in order `first`
(`-(κ/N) 2 o_s x_s J_s(R) D_s(L)`, compressed by `𝒲`; `0` at `B`-slots). -/
def BG (L : PIdx k) (s : Fin P.L) : CMatrix (RefEnv2 P.L k) :=
  if P.pattern s = false then
    W.compressRefEnv fun r =>
      (-((1 - (4 ^ k : ℂ)⁻¹) * (4 ^ k : ℂ)⁻¹)) • ((2 : ℂ) •
        (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
          envToRefEnv (W.Ds s r (pauli L))))
  else 0

/-- Summed `G`-variation coefficient `B^G_L = ∑_s B^G_{L s}`. -/
def BGsum (L : PIdx k) : CMatrix (RefEnv2 P.L k) :=
  ∑ s : Fin P.L, W.BG L s

/-- Order-`first` output test `M_first = Π^C_0 Π_0 𝒲ᴴ (∑_{s < t} 4 o_s o_t x_s y_t J_s(R) J_t(F)
E_{st}) 𝒲` (D14). -/
def Mfirst : CMatrix (OmegaOut2 P k) :=
  outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 0) *
    W.compressOut fun r =>
      ∑ s ∈ slotsA P,
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ (s : ℕ) < t),
          (4 : ℂ) • (lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) *
            W.Jref s r) * W.Jout t r * lift P (envToRefEnv (W.Est s t r)))

/-- Order-`first` expectation `a_first = E Re ⟨w_first | Σ M_first | w_first⟩` (D14). -/
def aFirst : ℝ :=
  ∫ θ, (star (W.wFirst θ) ⬝ᵥ
    ((outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.Mfirst) *ᵥ W.wFirst θ)).re ∂(haar2 k)

/-- Slot coefficient `B^U_{H t}` of the `U`-variation in order `second` (C45:
`N⁻¹ ∑_{s < t} 4 o_s o_t x_s y_t 𝒰_s(Hᵀ) J_t(R) E_{st}`, compressed by `𝒲`; `0` at `A`-slots). -/
def BU (H : PIdx k) (t : Fin P.L) : CMatrix (RefEnv2 P.L k) :=
  if P.pattern t = true then
    W.compressRefEnv fun r =>
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
        (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
          (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) *
            envToRefEnv (W.Ui s r (pauli H)ᵀ) * W.Jref t r * envToRefEnv (W.Est s t r)))
  else 0

/-- Summed `U`-variation coefficient `B^U_H = ∑_t B^U_{H t}`. -/
def BUsum (H : PIdx k) : CMatrix (RefEnv2 P.L k) :=
  ∑ t : Fin P.L, W.BU H t

/-- Order-`second` output test `M_second = Π^C_1 Π_0 𝒲ᴴ (∑_{s < t} 4 o_s o_t x_s y_t J_s(F) J_t(R)
E_{st}) 𝒲` (D14, C43.1). -/
def Msecond : CMatrix (OmegaOut2 P k) :=
  outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 1) *
    W.compressOut fun r =>
      ∑ s ∈ slotsA P,
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ (s : ℕ) < t),
          (4 : ℂ) • (lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t)) *
            W.Jout s r * lift P (W.Jref t r * envToRefEnv (W.Est s t r)))

/-- Order-`second` expectation `a_second = E Re ⟨w_second | Σ M_second | w_second⟩` (D14). -/
def aSecond : ℝ :=
  ∫ θ, (star (W.wSecond θ) ⬝ᵥ
    ((outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.Msecond) *ᵥ W.wSecond θ)).re ∂(haar2 k)

/-- Derivative `∂_{W, L} v_first(θ)` at `τ = 0`. -/
def dvW (_ : WeightData S p P) (L : PIdx k) (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  derivFinal P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (dVA_w S p L θ) 0 (basisInput S false)

/-- Derivative `∂_{U, H} v_second(θ)` at `τ = 0`. -/
def dvU (_ : WeightData S p P) (H : PIdx k) (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  derivFinal P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (dVA_u S p H θ) 0 (basisInput S true)

/-- Derivative `∂_{V, H} v_first(θ)` at `τ = 0`. -/
def dvV (_ : WeightData S p P) (H : PIdx k) (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  derivFinal P (boxA2 S p 0 0 0 θ) (boxB2 S θ) 0 (dVB_v S H θ) (basisInput S false)

/-- Derivative `∂_{G, L} v_first(θ)` at `τ = 0`. -/
def dvG (_ : WeightData S p P) (L : PIdx k) (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  derivFinal P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (dVA_g S p L θ) (dVB_g S L θ) (basisInput S false)

/-- Weighted `W`-derivative `𝒟_W v_first(θ) = ∑_L B_L ∂_{W, L} v_first(θ)` (C41, C42). -/
def DW (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  ∑ L : PIdx k, lift P (W.BL L) *ᵥ W.dvW L θ

/-- Weighted `U`-derivative `𝒟_U v_second(θ) = ∑_{H ≠ I} B^U_H ∂_{U, H} v_second(θ)` (C41, C45). -/
def DU (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  ∑ H ∈ Finset.univ.erase (0 : PIdx k), lift P (W.BUsum H) *ᵥ W.dvU H θ

/-- Weighted `V`-derivative `∑_{H ≠ I} B^V_H ∂_{V, H} v_first(θ)`. -/
def DV (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  ∑ H ∈ Finset.univ.erase (0 : PIdx k), lift P (W.BVsum H) *ᵥ W.dvV H θ

/-- Weighted subtracted `G`-derivative `∑_L B^G_L ∂_{G, L} v_first(θ)`. -/
def DG (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  ∑ L : PIdx k, lift P (W.BGsum L) *ᵥ W.dvG L θ

/-- Combined `(V, G)`-derivative `𝒟_{V, G} v_first(θ)` (C41, C44). -/
def DVG (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  W.DV θ + W.DG θ

/-- Lemma 10 `W`-variation norm `‖M_W w_first‖₂ + ‖𝒟_W v_first‖₂`. -/
def normW : ℝ :=
  L2 (haar2 k) (fun θ => W.MW *ᵥ W.wFirst θ) + L2 (haar2 k) W.DW

/-- Lemma 10 `U`-variation norm `‖M_second w_second‖₂ + ‖𝒟_U v_second‖₂`. -/
def normSecond : ℝ :=
  L2 (haar2 k) (fun θ => W.Msecond *ᵥ W.wSecond θ) + L2 (haar2 k) W.DU

/-- Lemma 10 `(V, G)`-variation norm `‖M_first w_first‖₂ + ‖𝒟_{V, G} v_first‖₂`. -/
def normFirst : ℝ :=
  L2 (haar2 k) (fun θ => W.Mfirst *ᵥ W.wFirst θ) + L2 (haar2 k) W.DVG

end WeightData

end

end Indefinite.LC
