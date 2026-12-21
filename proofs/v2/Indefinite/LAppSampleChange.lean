import Indefinite.LAppSampleChangeA
import Indefinite.LAppRecord

/-!
# Perturbation of the middle Bell test by including an earlier sample (`LAppSampleChange`)

The effect of including an earlier `B`-slot sample outcome `t < s` in the common `v`-list weight
`C_s^v` on the compressed `G`-derivative operator `eq:samplechange` ([H28]), together with the
`LAppRecord` / `TC.HighParams` specialization and the slot-`t` sample compression identity needed
by `LAppDerivG` ([H29]).  The single-register `n × n` matrix perturbation (`sampleNorm`,
`perturbedMat`, `sampleDeltaMain`, `sampleDeltaRem`, `norm_sampleDelta_le`) lives in
`LAppSampleChangeA`, which this module imports and re-exports; consumers import only
`Indefinite.LAppSampleChange`.

**Paper.**  Appendix E (`sections/sampling.tex`), subsection `app:remaining` ("The two remaining
terms from the intermediate basis"): when `t < s` in the derivative of `G` at `B`, the test at `s`
can depend on whether `t` was sampled.  Omit trial `t` in `C = C_s^v` and work on samples with
`I + a S_s^{v,(-t)} ⪰ (3/4) I`.  Set `R_* = C / av C`, `P = Φ_{v_s v_t}`, `Q = n |g⟩⟨g|` on
`v_t`, `X = X_ḡ` on `v_s`, and let `R_X` normalize `(C⁻¹ + a X)⁻¹` to normalized trace one.
Holding all other measurement effects fixed on disjoint wires, the sampled contribution is
`∫ Q R_X P R_X dg` (in the finite 3-design model of decision (D-a), `∑_k Q_k R_{X_k} P R_{X_k}`
with `Q_k = des.povm k = n w_k |g_k⟩⟨g_k|`), and `eq:samplechange` bounds
`‖(∫ Q R_X P R_X dg - R_* P R_*) ζ‖ ≲ b⁻¹ ‖P R_* ζ‖ + a ‖ζ‖`.
Summing over the two coin outcomes at `t` (with the sampled `u_t` unused) gives
`R_* P R_* + ½ (∑_k Q_k R_{X_k} P R_{X_k} - R_* P R_*)`, allowing `LAppDerivG` to work entirely
on the unsampled branch at `t` with twice the average of the two coin outcomes.

**Plan.**  Tier C outline Part 5.8 (row `LAppSampleChange`: deps `LAppRecord`,
`LAppDesign`, `LAppLoewner`; consumer `LAppDerivG`); lower-bound appendix outline Part 1.D and 2.D
claim `[H28]`, flag FL16, and §5.4 entry `LAppSampleChange` (`eq_samplechange`).

## Contents

* **Two-register operators** on `v_s × v_t` (`ι × ι`, first factor `v_s`, second factor `v_t`):
  `sampledBellOp des a M` (`∑_k (1 ⊗ Q_k)(R_{X_k} ⊗ 1) Φ (R_{X_k} ⊗ 1)`), `omittedBellOp M`
  (`(R_* ⊗ 1) Φ (R_* ⊗ 1)`), and `sampleChangeOp des a M = sampledBellOp des a M - omittedBellOp M`.
* **Bell and 1-design estimates** ([H28](3)–(4)):
  * `norm_kraus_bellProj_le`: `‖(1 ⊗ K_k) Φ‖ ≤ √(w_k)` (weighted form of `‖Q^{1/2} P‖ = 1`);
  * `weighted_sum_bellProj_delta_sq_le`: `∑_k w_k ‖Φ (Δ_k ⊗ 1) ζ‖₂² ≤ (29 μ² a)² ‖ζ‖₂²`
    (the 1-design average `∫ ‖P Δ ζ‖² dg ≲ a² ‖ζ‖²`);
  * **`eq_samplechange`** ([H28]):
    `‖sampleChangeOp des a M *ᵥ ζ‖₂ ≤ 29 μ² (a n) ‖Φ (R_* ⊗ 1) ζ‖₂ + 78 μ³ a ‖ζ‖₂`;
  * `eq_samplechange_kron`: the same bound tensored with `1_α` on arbitrary spectator wires `α`
    (FL16);
  * `sampleChangeOp_gram_le`: the Loewner Gram form
    `Δ_opᴴ Δ_op ⪯ 2 (29 μ² a n)² omittedBellOp M + 2 (78 μ³ a)² · 1`.
* **Sample-record and `TC.HighParams` bridge**:
  * `Si_v_update_some_B`: restoring `(ku, kv)` at a `B`-slot `t < s` adds `shadow (star (des.g kv))`
    to `S_s^{v,(-t)}`;
  * `Cv_update_none_of_le` and `Cv_update_some_B_of_le`: under `I + a S_s^{v,(-t)} ⪰ (3/4) I` and
    `0 ≤ a ≤ 1/4`, no reset occurs on either branch and `C_s^v` at `some (ku, kv)` is
    `(perturbedMat a M (des.g kv))⁻¹` (independent of `ku`);
  * `re_avg_one_add_Si_le`, `re_avg_one_add_Si_high_le`: `(av (1 + a S_s)).re ≤ 1 + 2 λ`;
  * **`eq_samplechange_high`**: the `TC.HighParams` form with explicit constant `624`,
    `‖(sampleChangeOp ⊗ 1) ζ‖₂ ≤ 624 (b⁻¹ ‖(Φ (R_* ⊗ 1) ⊗ 1) ζ‖₂ + a ‖ζ‖₂)`.
* **Compression on slot `t`** (`sampling.tex` `app:remaining`, FL16):
  * `ordVOp B` (`B` on the `v`-component of ordinary labels of one register) and `liftVReg A`
    (lifting `A` on `v_s × v_t` to `v_s` and the `v`-component of ordinary labels of register `t`),
    with `liftVReg_kron`, `liftVReg_add`, `liftVReg_smul`, `liftVReg_sum`,
    `liftVReg_conjTranspose`, `liftVReg_mul`, `liftVReg_mono`, `liftVReg_one_le`;
  * `sum_ku_regKraus_conjTranspose_mul`: summing out `ku` gives `½ ordVOp (des.povm kv)`;
  * `regKraus_none_conjTranspose_mul_ordVOp`: on `none`, `(K_none)ᴴ K_none` scales `ordVOp B` by
    `½`;
  * `sum_pauli_calibD_eq`: `N⁻¹ ∑_L (R L R) ⊗ (Q Lᵀ) = (1 ⊗ Q)(R ⊗ 1) Φ (R ⊗ 1)`;
  * `sum_sampleRec_pauli_compressed`: summing the compressed `G`-derivative test over all sample
    outcomes `x : SampleRec des` at slot `t` gives
    `liftVReg (omittedBellOp M) + 2⁻¹ • liftVReg (sampleChangeOp des a M)`.

## Conventions

* On `ι × ι`, the first factor is `v_s` (later `A`-slot, where `R_*`, `R_X`, `Δ` act as `· ⊗ₖ 1`)
  and the second factor is `v_t` (earlier `B`-slot, where `Q_k = des.povm k` acts as `1 ⊗ₖ ·`).
* All vector L2 norms are `Real.sqrt (∑ x, ‖v x‖ ^ 2)` (squared: `∑ x, ‖v x‖ ^ 2`); matrix norms
  are L2 operator norms (`Matrix.Norms.L2Operator`).
* Every statement holds for all `k : ℕ` (including `k = 0`) and for `a = 0`.  `sampleNorm` is
  definitionally equal to `LAppCalibrationA.normWeight` on `TC.Dat k = LC.Bits k`.

## Use by `LAppDerivG`

* Restrict to good omitted samples `I + a S_s^{v,(-t)} ⪰ (3/4) I`: `Cv_update_none_of_le` and
  `Cv_update_some_B_of_le` identify the `v`-list weights on both branches without reset.
* `sum_sampleRec_pauli_compressed` rewrites the compressed sample sum over slot `t` as
  `liftVReg (omittedBellOp M) + 2⁻¹ • liftVReg (sampleChangeOp des P.a M)` (equivalently, twice
  the average on the unsampled branch `x = none`).
* `eq_samplechange_high` (or `sampleChangeOp_gram_le` pushed through `liftVReg_mono` and
  `TC.kronecker_one_le_kronecker_one`) bounds the error term by `O(b⁻¹ ‖P R_* ζ‖ + a ‖ζ‖)`.

## Proof routes

* `norm_kraus_bellProj_le`: compute the Gram matrix
  `((1 ⊗ₖ des.kraus k) * Φ)ᴴ * ((1 ⊗ₖ des.kraus k) * Φ) = Φ * (1 ⊗ₖ des.povm k) * Φ`
  (`Matrix.conjTranspose_kronecker`, `LC.bellProj_isHermitian`, `Design.kraus_conjTranspose_mul`);
  for any `B`, `Φ * (1 ⊗ₖ B) * Φ = (B.trace / card ι) • Φ` (from `LC.vecMulVec_bellVec` and
  `LC.bell_expect'`), and `(des.povm k).trace = card ι * des.w k` (`des.g_unit`); use
  `LC.bellProj_le_one` (or `TC.isProj_le_one`) and `TC.norm_le_of_gram`.
* `weighted_sum_bellProj_delta_sq_le`: rewrite `Δ_k = sampleDeltaMain + sampleDeltaRem`
  (`sampleNorm_sub_eq`); by the weighted `ℓ²` triangle inequality split into the `Δ_main` and
  `Δ_rem` sums.  For `Δ_rem`, `‖Φ‖ ≤ 1`, `norm_sampleDeltaRem_le`, `des.sum_w` give
  `(19 μ² a)² ‖ζ‖₂²`.  For `Δ_main`, set `ξ := (M⁻¹ ⊗ₖ 1) *ᵥ ζ` (`‖ξ‖₂ ≤ (4/3) ‖ζ‖₂`); compute
  `∑ x, ‖(Φ * ((R_k * |ḡ_k⟩⟨ḡ_k|) ⊗ₖ 1) *ᵥ ξ) x‖² = (card ι)⁻¹ * ‖∑_p (R_k *ᵥ ḡ_k) p * (star ḡ_k ⬝ᵥ ξ_p)‖²`
  (entrywise via `LC.bellProj_apply`), apply Cauchy–Schwarz over `p`, bound
  `‖R_k *ᵥ ḡ_k‖₂² ≤ ((8/3) μ)²` (`norm_sampleNorm_perturbed_le`, `des.g_unit`), and sum
  `∑_k w_k |⟨ḡ_k | ξ_p⟩|² = (card ι)⁻¹ ‖ξ_p‖₂²` using `des.conj.moment1_mat`; combine
  `(64/9) μ + 19 μ² ≤ 29 μ²` (since `3/4 ≤ μ`).
* `eq_samplechange`: since `∑_k (1 ⊗ₖ des.povm k) = 1` (`des.povm_sum`), expand
  `sampleChangeOp = ∑_k (1 ⊗ₖ Q_k) (Δ_k ⊗ₖ 1) Φ (R_* ⊗ₖ 1) + ∑_k (1 ⊗ₖ Q_k) (R_k ⊗ₖ 1) Φ (Δ_k ⊗ₖ 1)`.
  Apply the triangle inequality in `ℓ²`, factor `1 ⊗ₖ Q_k = K_k'ᴴ * K_k'` with
  `K_k' = 1 ⊗ₖ des.kraus k` (`∑_k K_k'ᴴ K_k' = 1`), commute `K_k'` past `Δ_k ⊗ₖ 1` / `R_k ⊗ₖ 1`,
  and apply `sum_norm_sq_sum_conjTranspose_mulVec_le` to both terms.  Term 1 uses
  `norm_sampleDelta_le` and `∑_k ‖K_k' *ᵥ v‖₂² = ‖v‖₂²` (`v = Φ (R_* ⊗ₖ 1) *ᵥ ζ`).  Term 2 inserts
  `Φ = Φ * Φ` (`LC.bellProj_mul_self`), uses `norm_sampleNorm_perturbed_le`,
  `norm_kraus_bellProj_le`, and `weighted_sum_bellProj_delta_sq_le` (`(8/3) * 29 ≤ 78`).
* `eq_samplechange_kron`: slice `ζ` along `a : α` (`ζ_a p = ζ (p, a)`), apply `eq_samplechange`
  to each `ζ_a`, and apply Minkowski's inequality in `ℓ²(α)` (from `Real.sum_mul_le_sqrt_mul_sqrt`).
* `sampleChangeOp_gram_le`: square `eq_samplechange` using `(u + v)² ≤ 2 u² + 2 v²`, rewrite
  squared norms as quadratic forms (`TC.sum_norm_sq_mulVec_eq`) using
  `(Φ * (R_* ⊗ₖ 1))ᴴ * (Φ * (R_* ⊗ₖ 1)) = omittedBellOp M` (`sampleNorm_isHermitian`,
  `LC.bellProj_isHermitian`, `LC.bellProj_mul_self`), and conclude by
  `Matrix.PosSemidef.of_dotProduct_mulVec_nonneg` (as in `LAppLoewner.sq_le_smul_of_pm`).
* `re_avg_one_add_Si_le`: `avg_add`, `avg_one`, `avg_smul`, `trace_Si`, `Finset.card_filter_le`,
  `TC.card_dat`.  `re_avg_one_add_Si_high_le`: `P.ℓ_le_m`, `P.hm`, `TC.HighParams.a`, `TC.HighParams.T₀`.
* `eq_samplechange_high`: instantiate `eq_samplechange_kron` with `μ = 2` (using
  `re_avg_one_add_Si_high_le`, `hlam : cs.lam ≤ 1/4`, `P.a ≤ cs.lam ≤ 1/4`,
  `P.a * 2^k = cs.lam * P.b⁻¹`, `116 * cs.lam ≤ 29 ≤ 624`).
* `ordVOp_mul`, `liftVReg_mul`: entrywise (`Matrix.mul_apply`); the intermediate sum over
  `Option (LC.Lab2 k ⊕ LC.Lab2 k)` restricts to `some (sideLab s (.ord f u v))` (`ordPart_sideLab`).
* `liftVReg_mono`: `Matrix.le_iff`, `liftVReg (B - A)` has quadratic form equal to
  `∑ s, ∑ f, ∑ u, star w_{s,f,u} ⬝ᵥ ((B - A) *ᵥ w_{s,f,u}) ≥ 0`.
* `liftVReg_one_le`: `liftVReg 1 = 1 ⊗ₖ ordProj k`, diagonal with entries `0` or `1`.
* `sum_ku_regKraus_conjTranspose_mul`: entrywise via `regKraus_some_conjTranspose_mul` and
  `des.povm_sum`.  `regKraus_none_conjTranspose_mul_ordVOp`: entrywise via `regKraus`,
  `Real.mul_self_sqrt`.
* `sum_sampleRec_pauli_compressed`: split `∑ x : SampleRec des` (`Fintype.sum_option`,
  `Fintype.sum_prod_type`), apply `regKraus_none_conjTranspose_mul_ordVOp` to `none` and
  `sum_ku_regKraus_conjTranspose_mul` + `ordVOp_mul` to `some (ku, kv)`, rewrite with
  `liftVReg_kron`, `liftVReg_sum`, `liftVReg_smul`, `sum_pauli_calibD_eq`, and combine
  `2⁻¹ • omitted + 2⁻¹ • sampled = omitted + 2⁻¹ • (sampled - omitted)`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### The two-register operators of `eq:samplechange` ([H28]) -/

section SampleChangeOp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sampled-at-`t` Bell operator `∑_k (1 ⊗ Q_k) (R_{X_k} ⊗ 1) Φ (R_{X_k} ⊗ 1)` on `v_s × v_t`
(finite 3-design form of `∫ Q R_X P R_X dg` in `eq:samplechange`): `Q_k = des.povm k` acts on
`v_t` (second factor) and `R_{X_k}` on `v_s` (first factor). -/
def sampledBellOp (des : Design ι) (a : ℝ) (M : CMatrix ι) : CMatrix (ι × ι) :=
  ∑ k : Fin des.K,
    ((1 : CMatrix ι) ⊗ₖ des.povm k) *
      (sampleNorm (perturbedMat a M (des.g k))⁻¹ ⊗ₖ (1 : CMatrix ι)) *
      LC.bellProj ι *
      (sampleNorm (perturbedMat a M (des.g k))⁻¹ ⊗ₖ (1 : CMatrix ι))

/-- The omitted-`t` Bell operator `(R_* ⊗ 1) Φ (R_* ⊗ 1)` on `v_s × v_t` (`R_* P R_*` in
`eq:samplechange`, i.e., `E_{st}` with trial `t` omitted from `C_s^v`). -/
def omittedBellOp (M : CMatrix ι) : CMatrix (ι × ι) :=
  (sampleNorm M⁻¹ ⊗ₖ (1 : CMatrix ι)) * LC.bellProj ι * (sampleNorm M⁻¹ ⊗ₖ (1 : CMatrix ι))

/-- The difference `∑_k Q_k R_{X_k} P R_{X_k} - R_* P R_*` bounded by `eq:samplechange` ([H28]). -/
def sampleChangeOp (des : Design ι) (a : ℝ) (M : CMatrix ι) : CMatrix (ι × ι) :=
  sampledBellOp des a M - omittedBellOp M

private theorem bellProj_mul_one_kron_mul_bellProj (B : CMatrix ι) :
    LC.bellProj ι * ((1 : CMatrix ι) ⊗ₖ B) * LC.bellProj ι =
      (B.trace / (Fintype.card ι : ℂ)) • LC.bellProj ι := by
  rw [← LC.vecMulVec_bellVec, ← LC.bell_expect' B]
  ext p q
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : ∀ r : ι × ι, (vecMulVec (LC.bellVec ι) (star (LC.bellVec ι)) *
      ((1 : CMatrix ι) ⊗ₖ B)) p r =
      LC.bellVec ι p * (star (LC.bellVec ι) ᵥ* ((1 : CMatrix ι) ⊗ₖ B)) r := fun r => by
    rw [Matrix.mul_apply]
    simp only [Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum, Matrix.vecMul, dotProduct]
  simp_rw [h1, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
  have h2 : ∑ i : ι × ι, (star (LC.bellVec ι) ᵥ* ((1 : CMatrix ι) ⊗ₖ B)) i *
        (LC.bellVec ι i * star (LC.bellVec ι) q) =
      (star (LC.bellVec ι) ⬝ᵥ (((1 : CMatrix ι) ⊗ₖ B) *ᵥ LC.bellVec ι)) *
        star (LC.bellVec ι) q := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← dotProduct, Matrix.dotProduct_mulVec]
  rw [h2]
  ring

private theorem sum_norm_sq_add_le {α : Type*} [Fintype α] (u v : α → ℂ) :
    Real.sqrt (∑ x, ‖(u + v) x‖ ^ 2) ≤
      Real.sqrt (∑ x, ‖u x‖ ^ 2) + Real.sqrt (∑ x, ‖v x‖ ^ 2) := by
  have hA : 0 ≤ ∑ x, ‖u x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ ∑ x, ‖v x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hpt : ∀ x, ‖(u + v) x‖ ^ 2 ≤ ‖u x‖ ^ 2 + ‖v x‖ ^ 2 + 2 * (‖u x‖ * ‖v x‖) := fun x => by
    have h := norm_add_le (u x) (v x)
    change ‖u x + v x‖ ^ 2 ≤ _
    nlinarith [norm_nonneg (u x + v x), norm_nonneg (u x), norm_nonneg (v x)]
  have hcs : ∑ x, ‖u x‖ * ‖v x‖ ≤ Real.sqrt (∑ x, ‖u x‖ ^ 2) * Real.sqrt (∑ x, ‖v x‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  calc ∑ x, ‖(u + v) x‖ ^ 2
      ≤ ∑ x, (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + 2 * (‖u x‖ * ‖v x‖)) := Finset.sum_le_sum fun x _ => hpt x
    _ = ∑ x, ‖u x‖ ^ 2 + ∑ x, ‖v x‖ ^ 2 + 2 * ∑ x, ‖u x‖ * ‖v x‖ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ ∑ x, ‖u x‖ ^ 2 + ∑ x, ‖v x‖ ^ 2 +
          2 * (Real.sqrt (∑ x, ‖u x‖ ^ 2) * Real.sqrt (∑ x, ‖v x‖ ^ 2)) := by linarith
    _ = (Real.sqrt (∑ x, ‖u x‖ ^ 2) + Real.sqrt (∑ x, ‖v x‖ ^ 2)) ^ 2 := by
        nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]

private theorem sum_norm_sq_kronecker_one_mulVec_le {β α : Type*}
    [Fintype β] [DecidableEq β] [Fintype α] [DecidableEq α]
    (A : CMatrix β) (ζ : β × α → ℂ) :
    ∑ x, ‖((A ⊗ₖ (1 : CMatrix α)) *ᵥ ζ) x‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ x, ‖ζ x‖ ^ 2 := by
  have heq : ∀ p : β, ∀ y : α,
      ((A ⊗ₖ (1 : CMatrix α)) *ᵥ ζ) (p, y) = (A *ᵥ fun q => ζ (q, y)) p := fun p y => by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  simp_rw [heq]
  exact TC.sum_norm_sq_mulVec_le A (fun q => ζ (q, y))

private theorem sum_norm_sq_sum_le {κ α : Type*} [Fintype κ] [Fintype α] (f : κ → α → ℂ) :
    Real.sqrt (∑ x, ‖(∑ k, f k) x‖ ^ 2) ≤ ∑ k, Real.sqrt (∑ x, ‖f k x‖ ^ 2) := by
  classical
  have h : ∀ s : Finset κ,
      Real.sqrt (∑ x, ‖(∑ k ∈ s, f k) x‖ ^ 2) ≤ ∑ k ∈ s, Real.sqrt (∑ x, ‖f k x‖ ^ 2) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (sum_norm_sq_add_le (f a) (∑ k ∈ s, f k)).trans (add_le_add le_rfl ih)
  exact h Finset.univ

/-- **`‖Q^{1/2} P‖ = 1` (weighted design form, [H28](4))**:
for `K_k = √(n w_k) |g_k⟩⟨g_k|` on `v_t`, `‖(1 ⊗ K_k) Φ‖ ≤ √(w_k)`. -/
theorem norm_kraus_bellProj_le [Nonempty ι] (des : Design ι) (k : Fin des.K) :
    ‖((1 : CMatrix ι) ⊗ₖ des.kraus k) * LC.bellProj ι‖ ≤ Real.sqrt (des.w k) := by
  refine TC.norm_le_of_gram (Real.sqrt_nonneg _) ?_
  have htr : (des.povm k).trace = (Fintype.card ι : ℂ) * (des.w k : ℂ) := by
    rw [Design.povm, Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct_comm,
      des.g_unit k, smul_eq_mul, mul_one]
  have hgram : (((1 : CMatrix ι) ⊗ₖ des.kraus k) * LC.bellProj ι)ᴴ *
      (((1 : CMatrix ι) ⊗ₖ des.kraus k) * LC.bellProj ι) = (des.w k : ℂ) • LC.bellProj ι := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      LC.bellProj_isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((1 : CMatrix ι) ⊗ₖ (des.kraus k)ᴴ),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, des.kraus_conjTranspose_mul k,
      ← Matrix.mul_assoc, bellProj_mul_one_kron_mul_bellProj, htr]
    have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := ι)
    rw [mul_div_cancel_left₀ _ hn]
  have hbell_le : LC.bellProj ι ≤ (1 : CMatrix (ι × ι)) := by
    have hnorm := TC.norm_le_one_of_isProj (LC.bellProj_isHermitian (ι := ι))
      (LC.bellProj_mul_self (ι := ι))
    calc LC.bellProj ι ≤ ((‖LC.bellProj ι‖ : ℝ) : ℂ) • (1 : CMatrix (ι × ι)) :=
          TC.isHermitian_le_norm_smul_one LC.bellProj_isHermitian
      _ ≤ ((1 : ℝ) : ℂ) • (1 : CMatrix (ι × ι)) := by
          rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
          exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (sub_nonneg.2 hnorm))
      _ = 1 := by simp
  rw [hgram, Real.sq_sqrt (des.w_nonneg k)]
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.1 hbell_le).smul (Complex.zero_le_real.2 (des.w_nonneg k))

private theorem weighted_sum_norm_sq_add_le {κ α : Type*} [Fintype κ] [Fintype α]
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (u v : κ → α → ℂ) :
    ∑ k, w k * ∑ x, ‖(u k + v k) x‖ ^ 2 ≤
      (Real.sqrt (∑ k, w k * ∑ x, ‖u k x‖ ^ 2) +
        Real.sqrt (∑ k, w k * ∑ x, ‖v k x‖ ^ 2)) ^ 2 := by
  set A := ∑ k, w k * ∑ x, ‖u k x‖ ^ 2
  set B := ∑ k, w k * ∑ x, ‖v k x‖ ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => mul_nonneg (hw k)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hB : 0 ≤ B := Finset.sum_nonneg fun k _ => mul_nonneg (hw k)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hpt : ∀ k, ∑ x, ‖(u k + v k) x‖ ^ 2 ≤
      ∑ x, ‖u k x‖ ^ 2 + ∑ x, ‖v k x‖ ^ 2 +
        2 * (Real.sqrt (∑ x, ‖u k x‖ ^ 2) * Real.sqrt (∑ x, ‖v k x‖ ^ 2)) := fun k => by
    have h := sum_norm_sq_add_le (u k) (v k)
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    have hu_nn : 0 ≤ ∑ x, ‖u k x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hv_nn : 0 ≤ ∑ x, ‖v k x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
    nlinarith [Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn]
  have hcs : ∑ k, (Real.sqrt (w k) * Real.sqrt (∑ x, ‖u k x‖ ^ 2)) *
        (Real.sqrt (w k) * Real.sqrt (∑ x, ‖v k x‖ ^ 2)) ≤ Real.sqrt A * Real.sqrt B := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun k => Real.sqrt (w k) * Real.sqrt (∑ x, ‖u k x‖ ^ 2))
      (fun k => Real.sqrt (w k) * Real.sqrt (∑ x, ‖v k x‖ ^ 2))
    convert h using 2 <;> refine congrArg Real.sqrt (Finset.sum_congr rfl fun k _ => ?_) <;>
      rw [mul_pow, Real.sq_sqrt (hw k), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  calc ∑ k, w k * ∑ x, ‖(u k + v k) x‖ ^ 2
      ≤ ∑ k, w k * (∑ x, ‖u k x‖ ^ 2 + ∑ x, ‖v k x‖ ^ 2 +
          2 * (Real.sqrt (∑ x, ‖u k x‖ ^ 2) * Real.sqrt (∑ x, ‖v k x‖ ^ 2))) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpt k) (hw k)
    _ = A + B + 2 * ∑ k, (Real.sqrt (w k) * Real.sqrt (∑ x, ‖u k x‖ ^ 2)) *
          (Real.sqrt (w k) * Real.sqrt (∑ x, ‖v k x‖ ^ 2)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show (Real.sqrt (w k) * Real.sqrt (∑ x, ‖u k x‖ ^ 2)) *
            (Real.sqrt (w k) * Real.sqrt (∑ x, ‖v k x‖ ^ 2)) =
            Real.sqrt (w k) ^ 2 *
              (Real.sqrt (∑ x, ‖u k x‖ ^ 2) * Real.sqrt (∑ x, ‖v k x‖ ^ 2)) by ring,
          Real.sq_sqrt (hw k)]
        ring
    _ ≤ A + B + 2 * (Real.sqrt A * Real.sqrt B) := by linarith
    _ = (Real.sqrt A + Real.sqrt B) ^ 2 := by nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]

private theorem norm_bellProj_le_one : ‖LC.bellProj ι‖ ≤ 1 :=
  TC.norm_le_one_of_isProj LC.bellProj_isHermitian LC.bellProj_mul_self

/-- **1-design average of `‖P Δ ζ‖²`** ([H28](3)):
`∑_k w_k ‖Φ (Δ_k ⊗ 1) ζ‖₂² ≤ (29 μ² a)² ‖ζ‖₂²`. -/
theorem weighted_sum_bellProj_delta_sq_le [Nonempty ι] (des : Design ι) {a μ : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4) {M : CMatrix ι}
    (hM : ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix ι) ≤ M) (havg : (avg M).re ≤ μ)
    (ζ : ι × ι → ℂ) :
    ∑ k : Fin des.K, des.w k *
        ∑ x, ‖((LC.bellProj ι *
          ((sampleNorm (perturbedMat a M (des.g k))⁻¹ - sampleNorm M⁻¹) ⊗ₖ
            (1 : CMatrix ι))) *ᵥ ζ) x‖ ^ 2 ≤
      (29 * μ ^ 2 * a) ^ 2 * ∑ x, ‖ζ x‖ ^ 2 := by
  have h34 : (3 / 4 : ℝ) ≤ μ := by
    have h := re_avg_mono hM
    rw [avg_smul_one, Complex.ofReal_re] at h
    linarith
  have hμ : 0 < μ := by linarith
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hn_ge1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hζ_nn : 0 ≤ ∑ x, ‖ζ x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set u : Fin des.K → ι × ι → ℂ := fun k =>
    (LC.bellProj ι * (sampleDeltaMain a M (des.g k) ⊗ₖ (1 : CMatrix ι))) *ᵥ ζ
  set v : Fin des.K → ι × ι → ℂ := fun k =>
    (LC.bellProj ι * (sampleDeltaRem a M (des.g k) ⊗ₖ (1 : CMatrix ι))) *ᵥ ζ
  have hsplit : ∀ k, (LC.bellProj ι *
      ((sampleNorm (perturbedMat a M (des.g k))⁻¹ - sampleNorm M⁻¹) ⊗ₖ (1 : CMatrix ι))) *ᵥ ζ =
      u k + v k := fun k => by
    rw [sampleNorm_sub_eq ha0 ha hM (des.g k), Matrix.add_kronecker, Matrix.mul_add,
      Matrix.add_mulVec]
  simp_rw [hsplit]
  have hrem_sum : ∑ k : Fin des.K, des.w k * ∑ x, ‖v k x‖ ^ 2 ≤
      (19 * μ ^ 2 * a) ^ 2 * ∑ x, ‖ζ x‖ ^ 2 := by
    calc ∑ k : Fin des.K, des.w k * ∑ x, ‖v k x‖ ^ 2
        ≤ ∑ k : Fin des.K, des.w k * ((19 * μ ^ 2 * a) ^ 2 * ∑ x, ‖ζ x‖ ^ 2) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (des.w_nonneg k)
          dsimp only [v]
          rw [← Matrix.mulVec_mulVec]
          calc ∑ x, ‖(LC.bellProj ι *ᵥ ((sampleDeltaRem a M (des.g k) ⊗ₖ (1 : CMatrix ι)) *ᵥ ζ)) x‖ ^ 2
              ≤ ‖LC.bellProj ι‖ ^ 2 *
                  ∑ x, ‖((sampleDeltaRem a M (des.g k) ⊗ₖ (1 : CMatrix ι)) *ᵥ ζ) x‖ ^ 2 :=
                TC.sum_norm_sq_mulVec_le _ _
            _ ≤ 1 ^ 2 * (‖sampleDeltaRem a M (des.g k)‖ ^ 2 * ∑ x, ‖ζ x‖ ^ 2) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) norm_bellProj_le_one 2)
                  (sum_norm_sq_kronecker_one_mulVec_le _ ζ)
                  (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
            _ ≤ (19 * μ ^ 2 * a) ^ 2 * ∑ x, ‖ζ x‖ ^ 2 := by
                rw [one_pow, one_mul]
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (norm_nonneg _)
                    (norm_sampleDeltaRem_le ha0 ha hM havg (des.g_unit k)) 2) hζ_nn
      _ = (∑ k : Fin des.K, des.w k) * ((19 * μ ^ 2 * a) ^ 2 * ∑ x, ‖ζ x‖ ^ 2) := by
          rw [← Finset.sum_mul]
      _ = (19 * μ ^ 2 * a) ^ 2 * ∑ x, ‖ζ x‖ ^ 2 := by rw [des.sum_w, one_mul]
  have hmain_sum : ∑ k : Fin des.K, des.w k * ∑ x, ‖u k x‖ ^ 2 ≤
      ((64 / 9 : ℝ) * μ * a) ^ 2 * ∑ x, ‖ζ x‖ ^ 2 := by
    set ξ : ι × ι → ℂ := (M⁻¹ ⊗ₖ (1 : CMatrix ι)) *ᵥ ζ
    have hnorm_C : ‖M⁻¹‖ ≤ 4 / 3 := by
      have h := norm_inv_le_of_scalar_le (by norm_num : (0 : ℝ) < 3 / 4) hM
      norm_num at h; exact h
    have hξ_norm : ∑ x, ‖ξ x‖ ^ 2 ≤ (4 / 3 : ℝ) ^ 2 * ∑ x, ‖ζ x‖ ^ 2 := by
      calc ∑ x, ‖ξ x‖ ^ 2 ≤ ‖M⁻¹‖ ^ 2 * ∑ x, ‖ζ x‖ ^ 2 := sum_norm_sq_kronecker_one_mulVec_le M⁻¹ ζ
        _ ≤ (4 / 3 : ℝ) ^ 2 * ∑ x, ‖ζ x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm_C 2) hζ_nn
    have hterm_k : ∀ k : Fin des.K,
        ∑ x, ‖u k x‖ ^ 2 ≤
          (a * ((Fintype.card ι : ℝ) + 1)) ^ 2 * (Fintype.card ι : ℝ)⁻¹ * ((8 / 3 : ℝ) * μ) ^ 2 *
            ∑ p : ι, ‖star (des.conj.g k) ⬝ᵥ (fun q => ξ (q, p))‖ ^ 2 := fun k => by
      set Rk := sampleNorm (perturbedMat a M (des.g k))⁻¹
      set gk := des.g k
      have hvec : u k = -((a * ((Fintype.card ι : ℝ) + 1) : ℝ) : ℂ) •
          ((LC.bellProj ι * ((Rk * vecMulVec (star gk) gk) ⊗ₖ (1 : CMatrix ι))) *ᵥ ξ) := by
        dsimp only [u, ξ]
        rw [sampleDeltaMain, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mulVec,
          show Rk * vecMulVec (star gk) gk * M⁻¹ = (Rk * vecMulVec (star gk) gk) * M⁻¹ from rfl,
          show ((Rk * vecMulVec (star gk) gk * M⁻¹) ⊗ₖ (1 : CMatrix ι)) =
            ((Rk * vecMulVec (star gk) gk) ⊗ₖ (1 : CMatrix ι)) * (M⁻¹ ⊗ₖ (1 : CMatrix ι)) by
            rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
          ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      have hentry : ∀ x : ι × ι,
          ((LC.bellProj ι * ((Rk * vecMulVec (star gk) gk) ⊗ₖ (1 : CMatrix ι))) *ᵥ ξ) x =
            if x.1 = x.2 then (Fintype.card ι : ℂ)⁻¹ *
              ∑ p : ι, (Rk *ᵥ star gk) p * (star (star gk) ⬝ᵥ fun q => ξ (q, p))
            else 0 := fun x => by
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        by_cases hx : x.1 = x.2
        · rw [if_pos hx]
          simp only [LC.bellProj_apply, hx, true_and, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
          simp only [Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
            ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_apply, star_star]
          ring
        · rw [if_neg hx]
          simp only [LC.bellProj_apply, hx, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      have hbell_sq : ∑ x : ι × ι,
          ‖((LC.bellProj ι * ((Rk * vecMulVec (star gk) gk) ⊗ₖ (1 : CMatrix ι))) *ᵥ ξ) x‖ ^ 2 =
          (Fintype.card ι : ℝ)⁻¹ *
            ‖∑ p : ι, (Rk *ᵥ star gk) p * (star (star gk) ⬝ᵥ fun q => ξ (q, p))‖ ^ 2 := by
        simp_rw [hentry]
        rw [Fintype.sum_prod_type]
        have hdiag : ∀ i : ι,
            ∑ j : ι, ‖(if i = j then (Fintype.card ι : ℂ)⁻¹ *
                ∑ p : ι, (Rk *ᵥ star gk) p * (star (star gk) ⬝ᵥ fun q => ξ (q, p))
              else 0)‖ ^ 2 =
            ((Fintype.card ι : ℝ)⁻¹ *
              ‖∑ p : ι, (Rk *ᵥ star gk) p * (star (star gk) ⬝ᵥ fun q => ξ (q, p))‖) ^ 2 := fun i => by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        simp_rw [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
        field_simp
      have hcs : ‖∑ p : ι, (Rk *ᵥ star gk) p * (star (star gk) ⬝ᵥ fun q => ξ (q, p))‖ ^ 2 ≤
          (∑ p : ι, ‖(Rk *ᵥ star gk) p‖ ^ 2) *
            ∑ p : ι, ‖star (star gk) ⬝ᵥ fun q => ξ (q, p)‖ ^ 2 := by
        calc ‖∑ p : ι, (Rk *ᵥ star gk) p * (star (star gk) ⬝ᵥ fun q => ξ (q, p))‖ ^ 2
            ≤ (∑ p : ι, ‖(Rk *ᵥ star gk) p‖ * ‖star (star gk) ⬝ᵥ fun q => ξ (q, p)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _)
                ((norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))) 2
          _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      have hg_sq : ∑ p : ι, ‖star gk p‖ ^ 2 = 1 := by
        have h := congrArg Complex.re (des.g_unit k)
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at h
        convert h using 2 with p
        rw [Pi.star_apply, norm_star, ← starRingEnd_apply, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.ofReal_re]
      have hRk_bound : ∑ p : ι, ‖(Rk *ᵥ star gk) p‖ ^ 2 ≤ ((8 / 3 : ℝ) * μ) ^ 2 := by
        calc ∑ p : ι, ‖(Rk *ᵥ star gk) p‖ ^ 2
            ≤ ‖Rk‖ ^ 2 * ∑ p : ι, ‖star gk p‖ ^ 2 := TC.sum_norm_sq_mulVec_le Rk (star gk)
          _ = ‖Rk‖ ^ 2 := by rw [hg_sq, mul_one]
          _ ≤ ((8 / 3 : ℝ) * μ) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              (norm_sampleNorm_perturbed_le ha0 ha hM havg (des.g_unit k)) 2
      have hscale : ∑ x, ‖u k x‖ ^ 2 = (a * ((Fintype.card ι : ℝ) + 1)) ^ 2 *
          ∑ x, ‖((LC.bellProj ι * ((Rk * vecMulVec (star gk) gk) ⊗ₖ (1 : CMatrix ι))) *ᵥ ξ) x‖ ^ 2 := by
        have hnorm_c : ‖-((a * ((Fintype.card ι : ℝ) + 1) : ℝ) : ℂ)‖ =
            a * ((Fintype.card ι : ℝ) + 1) := by
          rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [hvec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, hnorm_c, mul_pow]
      rw [hscale, hbell_sq]
      calc (a * ((Fintype.card ι : ℝ) + 1)) ^ 2 * ((Fintype.card ι : ℝ)⁻¹ *
              ‖∑ p : ι, (Rk *ᵥ star gk) p * (star (star gk) ⬝ᵥ fun q => ξ (q, p))‖ ^ 2)
          ≤ (a * ((Fintype.card ι : ℝ) + 1)) ^ 2 * ((Fintype.card ι : ℝ)⁻¹ *
              (((8 / 3 : ℝ) * μ) ^ 2 * ∑ p : ι, ‖star (star gk) ⬝ᵥ fun q => ξ (q, p)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (hcs.trans (mul_le_mul_of_nonneg_right hRk_bound
                  (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
                (by positivity))
              (by positivity)
        _ = (a * ((Fintype.card ι : ℝ) + 1)) ^ 2 * (Fintype.card ι : ℝ)⁻¹ * ((8 / 3 : ℝ) * μ) ^ 2 *
              ∑ p : ι, ‖star (des.conj.g k) ⬝ᵥ fun q => ξ (q, p)‖ ^ 2 := by
            simp only [Design.conj_g]; ring
    have h1des : ∀ p : ι,
        ∑ k : Fin des.K, des.w k * ‖star (des.conj.g k) ⬝ᵥ fun q => ξ (q, p)‖ ^ 2 =
          (Fintype.card ι : ℝ)⁻¹ * ∑ q : ι, ‖ξ (q, p)‖ ^ 2 := fun p => by
      set y : ι → ℂ := fun q => ξ (q, p)
      have hmat := congrArg (fun B : CMatrix ι => (star y ⬝ᵥ (B *ᵥ y)).re) des.conj.moment1_mat
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
        smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul, Matrix.one_mulVec,
        Design.conj_w] at hmat
      have hlhs : ∀ k : Fin des.K,
          (star y ⬝ᵥ (vecMulVec (des.conj.g k) (star (des.conj.g k)) *ᵥ y)).re =
            ‖star (des.conj.g k) ⬝ᵥ y‖ ^ 2 := fun k => by
        rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, mul_comm,
          show star y ⬝ᵥ des.conj.g k = star (star (des.conj.g k) ⬝ᵥ y) by
            simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
            exact Finset.sum_congr rfl fun _ _ => mul_comm _ _,
          ← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hrhs : ((Fintype.card ι : ℂ)⁻¹ * (star y ⬝ᵥ y)).re =
          (Fintype.card ι : ℝ)⁻¹ * ∑ q : ι, ‖y q‖ ^ 2 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
        congr 1
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      simp_rw [hlhs] at hmat
      rw [hrhs] at hmat
      exact hmat
    have hcoeff_le : (a * ((Fintype.card ι : ℝ) + 1)) ^ 2 * (Fintype.card ι : ℝ)⁻¹ *
        ((8 / 3 : ℝ) * μ) ^ 2 * ((Fintype.card ι : ℝ)⁻¹ * (4 / 3 : ℝ) ^ 2) ≤
        ((64 / 9 : ℝ) * μ * a) ^ 2 := by
      have hratio : ((Fintype.card ι : ℝ) + 1) / (Fintype.card ι : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hn_pos]; linarith
      have hlhs : (a * ((Fintype.card ι : ℝ) + 1)) ^ 2 * (Fintype.card ι : ℝ)⁻¹ *
          ((8 / 3 : ℝ) * μ) ^ 2 * ((Fintype.card ι : ℝ)⁻¹ * (4 / 3 : ℝ) ^ 2) =
          (a * (((Fintype.card ι : ℝ) + 1) / (Fintype.card ι : ℝ)) * ((8 / 3 : ℝ) * μ) *
            (4 / 3 : ℝ)) ^ 2 := by field_simp
      rw [hlhs]
      exact pow_le_pow_left₀ (by positivity)
        (by nlinarith [mul_nonneg ha0 hμ.le, hratio]) 2
    calc ∑ k : Fin des.K, des.w k * ∑ x, ‖u k x‖ ^ 2
        ≤ ∑ k : Fin des.K, des.w k * ((a * ((Fintype.card ι : ℝ) + 1)) ^ 2 *
            (Fintype.card ι : ℝ)⁻¹ * ((8 / 3 : ℝ) * μ) ^ 2 *
            ∑ p : ι, ‖star (des.conj.g k) ⬝ᵥ fun q => ξ (q, p)‖ ^ 2) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hterm_k k) (des.w_nonneg k)
      _ = (a * ((Fintype.card ι : ℝ) + 1)) ^ 2 * (Fintype.card ι : ℝ)⁻¹ * ((8 / 3 : ℝ) * μ) ^ 2 *
            ∑ p : ι, ∑ k : Fin des.K, des.w k *
              ‖star (des.conj.g k) ⬝ᵥ fun q => ξ (q, p)‖ ^ 2 := by
          rw [Finset.mul_sum]
          calc ∑ k : Fin des.K, des.w k * ((a * ((Fintype.card ι : ℝ) + 1)) ^ 2 *
                  (Fintype.card ι : ℝ)⁻¹ * ((8 / 3 : ℝ) * μ) ^ 2 *
                  ∑ p : ι, ‖star (des.conj.g k) ⬝ᵥ fun q => ξ (q, p)‖ ^ 2)
              = ∑ k : Fin des.K, (a * ((Fintype.card ι : ℝ) + 1)) ^ 2 *
                  (Fintype.card ι : ℝ)⁻¹ * ((8 / 3 : ℝ) * μ) ^ 2 *
                  ∑ p : ι, des.w k * ‖star (des.conj.g k) ⬝ᵥ fun q => ξ (q, p)‖ ^ 2 :=
                Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]; ring
            _ = ∑ p : ι, (a * ((Fintype.card ι : ℝ) + 1)) ^ 2 *
                  (Fintype.card ι : ℝ)⁻¹ * ((8 / 3 : ℝ) * μ) ^ 2 *
                  ∑ k : Fin des.K, des.w k * ‖star (des.conj.g k) ⬝ᵥ fun q => ξ (q, p)‖ ^ 2 := by
                simp_rw [Finset.mul_sum]
                exact Finset.sum_comm
      _ = (a * ((Fintype.card ι : ℝ) + 1)) ^ 2 * (Fintype.card ι : ℝ)⁻¹ * ((8 / 3 : ℝ) * μ) ^ 2 *
            ((Fintype.card ι : ℝ)⁻¹ * ∑ x, ‖ξ x‖ ^ 2) := by
          simp_rw [h1des, ← Finset.mul_sum, Fintype.sum_prod_type_right]
      _ ≤ (a * ((Fintype.card ι : ℝ) + 1)) ^ 2 * (Fintype.card ι : ℝ)⁻¹ * ((8 / 3 : ℝ) * μ) ^ 2 *
            ((Fintype.card ι : ℝ)⁻¹ * ((4 / 3 : ℝ) ^ 2 * ∑ x, ‖ζ x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hξ_norm (by positivity)) (by positivity)
      _ = ((a * ((Fintype.card ι : ℝ) + 1)) ^ 2 * (Fintype.card ι : ℝ)⁻¹ * ((8 / 3 : ℝ) * μ) ^ 2 *
            ((Fintype.card ι : ℝ)⁻¹ * (4 / 3 : ℝ) ^ 2)) * ∑ x, ‖ζ x‖ ^ 2 := by ring
      _ ≤ ((64 / 9 : ℝ) * μ * a) ^ 2 * ∑ x, ‖ζ x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff_le hζ_nn
  have hcomb : Real.sqrt (∑ k : Fin des.K, des.w k * ∑ x, ‖u k x‖ ^ 2) +
      Real.sqrt (∑ k : Fin des.K, des.w k * ∑ x, ‖v k x‖ ^ 2) ≤
      (29 * μ ^ 2 * a) * Real.sqrt (∑ x, ‖ζ x‖ ^ 2) := by
    have h1 : Real.sqrt (∑ k : Fin des.K, des.w k * ∑ x, ‖u k x‖ ^ 2) ≤
        ((64 / 9 : ℝ) * μ * a) * Real.sqrt (∑ x, ‖ζ x‖ ^ 2) := by
      refine (Real.sqrt_le_sqrt hmain_sum).trans ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have h2 : Real.sqrt (∑ k : Fin des.K, des.w k * ∑ x, ‖v k x‖ ^ 2) ≤
        (19 * μ ^ 2 * a) * Real.sqrt (∑ x, ‖ζ x‖ ^ 2) := by
      refine (Real.sqrt_le_sqrt hrem_sum).trans ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hμ2 : μ ≤ (4 / 3 : ℝ) * μ ^ 2 := by nlinarith
    have hc : (64 / 9 : ℝ) * μ * a + 19 * μ ^ 2 * a ≤ 29 * μ ^ 2 * a := by
      nlinarith [ha0, hμ2]
    calc Real.sqrt (∑ k : Fin des.K, des.w k * ∑ x, ‖u k x‖ ^ 2) +
            Real.sqrt (∑ k : Fin des.K, des.w k * ∑ x, ‖v k x‖ ^ 2)
        ≤ ((64 / 9 : ℝ) * μ * a + 19 * μ ^ 2 * a) * Real.sqrt (∑ x, ‖ζ x‖ ^ 2) := by linarith
      _ ≤ (29 * μ ^ 2 * a) * Real.sqrt (∑ x, ‖ζ x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
  calc ∑ k : Fin des.K, des.w k * ∑ x, ‖(u k + v k) x‖ ^ 2
      ≤ (Real.sqrt (∑ k : Fin des.K, des.w k * ∑ x, ‖u k x‖ ^ 2) +
          Real.sqrt (∑ k : Fin des.K, des.w k * ∑ x, ‖v k x‖ ^ 2)) ^ 2 :=
        weighted_sum_norm_sq_add_le des.w des.w_nonneg u v
    _ ≤ ((29 * μ ^ 2 * a) * Real.sqrt (∑ x, ‖ζ x‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcomb 2
    _ = (29 * μ ^ 2 * a) ^ 2 * ∑ x, ‖ζ x‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hζ_nn]

/-- **`eq:samplechange`** (Appendix E, `app:remaining`; plan [H28]):
`‖(∑_k Q_k R_{X_k} P R_{X_k} - R_* P R_*) ζ‖₂ ≤ 29 μ² (a n) ‖P R_* ζ‖₂ + 78 μ³ a ‖ζ‖₂`.
When `a = λ/(b n)` (`TC.HighParams`), `a n = λ/b`, giving the paper's `O(b⁻¹ ‖P R_* ζ‖ + a ‖ζ‖)`
(`eq_samplechange_high`). -/
theorem eq_samplechange [Nonempty ι] (des : Design ι) {a μ : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4)
    {M : CMatrix ι} (hM : ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix ι) ≤ M) (havg : (avg M).re ≤ μ)
    (ζ : ι × ι → ℂ) :
    Real.sqrt (∑ x, ‖(sampleChangeOp des a M *ᵥ ζ) x‖ ^ 2) ≤
      29 * μ ^ 2 * (a * (Fintype.card ι : ℝ)) *
        Real.sqrt (∑ x, ‖((LC.bellProj ι * (sampleNorm M⁻¹ ⊗ₖ (1 : CMatrix ι))) *ᵥ ζ) x‖ ^ 2) +
      78 * μ ^ 3 * a * Real.sqrt (∑ x, ‖ζ x‖ ^ 2) := by
  have h34 : (3 / 4 : ℝ) ≤ μ := by
    have h := re_avg_mono hM
    rw [avg_smul_one, Complex.ofReal_re] at h
    linarith
  have hμ : 0 < μ := by linarith
  set Rstar := sampleNorm M⁻¹
  set K : Fin des.K → CMatrix (ι × ι) := fun k => (1 : CMatrix ι) ⊗ₖ des.kraus k
  set Rk : Fin des.K → CMatrix ι := fun k => sampleNorm (perturbedMat a M (des.g k))⁻¹
  set Δk : Fin des.K → CMatrix ι := fun k => Rk k - Rstar
  have hKK : ∀ k, (K k)ᴴ * K k = (1 : CMatrix ι) ⊗ₖ des.povm k := fun k => by
    simp only [K, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, des.kraus_conjTranspose_mul k]
  have hKsum : ∑ k : Fin des.K, (K k)ᴴ * K k = 1 := by
    simp_rw [hKK]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.one_apply, ← Finset.mul_sum]
    have hp := congrFun (congrFun des.povm_sum b₁) b₂
    rw [Matrix.sum_apply, Matrix.one_apply] at hp
    rw [hp]
    by_cases ha' : a₁ = a₂ <;> by_cases hb' : b₁ = b₂ <;> simp [ha', hb']
  have hKcomm : ∀ (k : Fin des.K) (A : CMatrix ι),
      K k * (A ⊗ₖ (1 : CMatrix ι)) = (A ⊗ₖ (1 : CMatrix ι)) * K k := fun k A => by
    simp only [K, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  set v : ι × ι → ℂ := (LC.bellProj ι * (Rstar ⊗ₖ (1 : CMatrix ι))) *ᵥ ζ
  set u1 : Fin des.K → ι × ι → ℂ := fun k => (Δk k ⊗ₖ (1 : CMatrix ι)) *ᵥ (K k *ᵥ v)
  set u2 : Fin des.K → ι × ι → ℂ := fun k =>
    (Rk k ⊗ₖ (1 : CMatrix ι)) *ᵥ ((K k * LC.bellProj ι) *ᵥ
      ((LC.bellProj ι * (Δk k ⊗ₖ (1 : CMatrix ι))) *ᵥ ζ))
  have hdecomp : sampleChangeOp des a M *ᵥ ζ = (∑ k, (K k)ᴴ *ᵥ u1 k) + (∑ k, (K k)ᴴ *ᵥ u2 k) := by
    have hop : sampleChangeOp des a M =
        (∑ k, (K k)ᴴ * (Δk k ⊗ₖ (1 : CMatrix ι)) * K k * LC.bellProj ι *
            (Rstar ⊗ₖ (1 : CMatrix ι))) +
        (∑ k, (K k)ᴴ * (Rk k ⊗ₖ (1 : CMatrix ι)) * (K k * LC.bellProj ι) *
            (LC.bellProj ι * (Δk k ⊗ₖ (1 : CMatrix ι)))) := by
      rw [sampleChangeOp, sampledBellOp]
      have homit : omittedBellOp M = ∑ k, ((1 : CMatrix ι) ⊗ₖ des.povm k) *
          (Rstar ⊗ₖ (1 : CMatrix ι)) * LC.bellProj ι * (Rstar ⊗ₖ (1 : CMatrix ι)) := by
        simp_rw [← hKK]
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hKsum, Matrix.one_mul,
          omittedBellOp]
      rw [homit, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hKK k]
      have hterm1 : (K k)ᴴ * (Δk k ⊗ₖ (1 : CMatrix ι)) * K k * LC.bellProj ι *
            (Rstar ⊗ₖ (1 : CMatrix ι)) =
          (K k)ᴴ * K k * (Δk k ⊗ₖ (1 : CMatrix ι)) * LC.bellProj ι *
            (Rstar ⊗ₖ (1 : CMatrix ι)) := by
        rw [Matrix.mul_assoc (K k)ᴴ, ← hKcomm k (Δk k), ← Matrix.mul_assoc]
      have hterm2 : (K k)ᴴ * (Rk k ⊗ₖ (1 : CMatrix ι)) * (K k * LC.bellProj ι) *
            (LC.bellProj ι * (Δk k ⊗ₖ (1 : CMatrix ι))) =
          (K k)ᴴ * K k * (Rk k ⊗ₖ (1 : CMatrix ι)) * LC.bellProj ι *
            (Δk k ⊗ₖ (1 : CMatrix ι)) := by
        calc (K k)ᴴ * (Rk k ⊗ₖ (1 : CMatrix ι)) * (K k * LC.bellProj ι) *
                (LC.bellProj ι * (Δk k ⊗ₖ (1 : CMatrix ι)))
            = (K k)ᴴ * ((Rk k ⊗ₖ (1 : CMatrix ι)) * K k) *
                (LC.bellProj ι * LC.bellProj ι) * (Δk k ⊗ₖ (1 : CMatrix ι)) := by
              simp only [Matrix.mul_assoc]
          _ = (K k)ᴴ * K k * (Rk k ⊗ₖ (1 : CMatrix ι)) * LC.bellProj ι *
                (Δk k ⊗ₖ (1 : CMatrix ι)) := by
              rw [← hKcomm k (Rk k), LC.bellProj_mul_self]
              simp only [Matrix.mul_assoc]
      rw [hterm1, hterm2]
      have hsub_kron : ∀ (X Y : CMatrix ι),
          (X - Y) ⊗ₖ (1 : CMatrix ι) = X ⊗ₖ (1 : CMatrix ι) - Y ⊗ₖ (1 : CMatrix ι) := by
        intro X Y; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [sub_mul]
      dsimp only [Δk]
      rw [hsub_kron, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hop, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;>
      simp only [u1, u2, v, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h1 : Real.sqrt (∑ x, ‖(∑ k, (K k)ᴴ *ᵥ u1 k) x‖ ^ 2) ≤
      29 * μ ^ 2 * (a * (Fintype.card ι : ℝ)) * Real.sqrt (∑ x, ‖v x‖ ^ 2) := by
    have hKv : ∑ k : Fin des.K, ∑ x, ‖(K k *ᵥ v) x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
      simp_rw [TC.sum_norm_sq_mulVec_eq]
      rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, hKsum, Matrix.one_mulVec]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hsq : ∑ x, ‖(∑ k, (K k)ᴴ *ᵥ u1 k) x‖ ^ 2 ≤
        (29 * μ ^ 2 * (a * (Fintype.card ι : ℝ))) ^ 2 * ∑ x, ‖v x‖ ^ 2 := by
      calc ∑ x, ‖(∑ k, (K k)ᴴ *ᵥ u1 k) x‖ ^ 2
          ≤ ∑ k : Fin des.K, ∑ x, ‖u1 k x‖ ^ 2 :=
            sum_norm_sq_sum_conjTranspose_mulVec_le (le_of_eq hKsum) u1
        _ ≤ ∑ k : Fin des.K, (29 * μ ^ 2 * (a * (Fintype.card ι : ℝ))) ^ 2 *
              ∑ x, ‖(K k *ᵥ v) x‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact (sum_norm_sq_kronecker_one_mulVec_le (Δk k) (K k *ᵥ v)).trans
              (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg _)
                  (norm_sampleDelta_le ha0 ha hM havg (des.g_unit k)) 2)
                (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        _ = (29 * μ ^ 2 * (a * (Fintype.card ι : ℝ))) ^ 2 * ∑ x, ‖v x‖ ^ 2 := by
            rw [← Finset.mul_sum, hKv]
    refine (Real.sqrt_le_sqrt hsq).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h2 : Real.sqrt (∑ x, ‖(∑ k, (K k)ᴴ *ᵥ u2 k) x‖ ^ 2) ≤
      78 * μ ^ 3 * a * Real.sqrt (∑ x, ‖ζ x‖ ^ 2) := by
    have hsq : ∑ x, ‖(∑ k, (K k)ᴴ *ᵥ u2 k) x‖ ^ 2 ≤
        (78 * μ ^ 3 * a) ^ 2 * ∑ x, ‖ζ x‖ ^ 2 := by
      calc ∑ x, ‖(∑ k, (K k)ᴴ *ᵥ u2 k) x‖ ^ 2
          ≤ ∑ k : Fin des.K, ∑ x, ‖u2 k x‖ ^ 2 :=
            sum_norm_sq_sum_conjTranspose_mulVec_le (le_of_eq hKsum) u2
        _ ≤ ∑ k : Fin des.K, ((8 / 3 : ℝ) * μ) ^ 2 *
              (des.w k * ∑ x, ‖((LC.bellProj ι * (Δk k ⊗ₖ (1 : CMatrix ι))) *ᵥ ζ) x‖ ^ 2) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hRk_le := norm_sampleNorm_perturbed_le ha0 ha hM havg (des.g_unit k)
            have hKΦ_le := norm_kraus_bellProj_le des k
            calc ∑ x, ‖u2 k x‖ ^ 2
                ≤ ‖Rk k‖ ^ 2 * ∑ x, ‖((K k * LC.bellProj ι) *ᵥ
                    ((LC.bellProj ι * (Δk k ⊗ₖ (1 : CMatrix ι))) *ᵥ ζ)) x‖ ^ 2 :=
                  sum_norm_sq_kronecker_one_mulVec_le (Rk k) _
              _ ≤ ((8 / 3 : ℝ) * μ) ^ 2 * (‖K k * LC.bellProj ι‖ ^ 2 *
                    ∑ x, ‖((LC.bellProj ι * (Δk k ⊗ₖ (1 : CMatrix ι))) *ᵥ ζ) x‖ ^ 2) :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hRk_le 2)
                    (TC.sum_norm_sq_mulVec_le _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                    (by positivity)
              _ ≤ ((8 / 3 : ℝ) * μ) ^ 2 * (des.w k *
                    ∑ x, ‖((LC.bellProj ι * (Δk k ⊗ₖ (1 : CMatrix ι))) *ᵥ ζ) x‖ ^ 2) := by
                  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
                    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
                  calc ‖K k * LC.bellProj ι‖ ^ 2 ≤ Real.sqrt (des.w k) ^ 2 :=
                        pow_le_pow_left₀ (norm_nonneg _) hKΦ_le 2
                    _ = des.w k := Real.sq_sqrt (des.w_nonneg k)
        _ = ((8 / 3 : ℝ) * μ) ^ 2 * ∑ k : Fin des.K,
              des.w k * ∑ x, ‖((LC.bellProj ι * (Δk k ⊗ₖ (1 : CMatrix ι))) *ᵥ ζ) x‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ ((8 / 3 : ℝ) * μ) ^ 2 * ((29 * μ ^ 2 * a) ^ 2 * ∑ x, ‖ζ x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (weighted_sum_bellProj_delta_sq_le des ha0 ha hM havg ζ) (by positivity)
        _ ≤ (78 * μ ^ 3 * a) ^ 2 * ∑ x, ‖ζ x‖ ^ 2 := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            rw [← mul_pow]
            exact pow_le_pow_left₀ (by positivity) (by nlinarith [pow_nonneg hμ.le 3, ha0]) 2
    refine (Real.sqrt_le_sqrt hsq).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hdecomp]
  exact (sum_norm_sq_add_le _ _).trans (add_le_add h1 h2)

/-- **`eq:samplechange` with spectator wires** (FL16: "holding all other measurement effects fixed
on disjoint wires"): lifting `eq_samplechange` by `⊗ 1_α` preserves the inequality. -/
theorem eq_samplechange_kron [Nonempty ι] {α : Type*} [Fintype α] [DecidableEq α]
    (des : Design ι) {a μ : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4) {M : CMatrix ι}
    (hM : ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix ι) ≤ M) (havg : (avg M).re ≤ μ)
    (ζ : (ι × ι) × α → ℂ) :
    Real.sqrt (∑ x, ‖((sampleChangeOp des a M ⊗ₖ (1 : CMatrix α)) *ᵥ ζ) x‖ ^ 2) ≤
      29 * μ ^ 2 * (a * (Fintype.card ι : ℝ)) *
        Real.sqrt (∑ x, ‖(((LC.bellProj ι * (sampleNorm M⁻¹ ⊗ₖ (1 : CMatrix ι))) ⊗ₖ
          (1 : CMatrix α)) *ᵥ ζ) x‖ ^ 2) +
      78 * μ ^ 3 * a * Real.sqrt (∑ x, ‖ζ x‖ ^ 2) := by
  have h34 : (3 / 4 : ℝ) ≤ μ := by
    have h := re_avg_mono hM
    rw [avg_smul_one, Complex.ofReal_re] at h
    linarith
  have hslice : ∀ (A : CMatrix (ι × ι)) (p : ι × ι) (y : α),
      ((A ⊗ₖ (1 : CMatrix α)) *ᵥ ζ) (p, y) = (A *ᵥ fun q => ζ (q, y)) p := fun A p y => by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  set c1 : ℝ := 29 * μ ^ 2 * (a * (Fintype.card ι : ℝ))
  set c2 : ℝ := 78 * μ ^ 3 * a
  set u : α → ℝ := fun y =>
    Real.sqrt (∑ p, ‖((LC.bellProj ι * (sampleNorm M⁻¹ ⊗ₖ (1 : CMatrix ι))) *ᵥ
      fun q => ζ (q, y)) p‖ ^ 2)
  set v : α → ℝ := fun y => Real.sqrt (∑ p, ‖ζ (p, y)‖ ^ 2)
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  have hu_sq : ∑ y, u y ^ 2 = ∑ x, ‖(((LC.bellProj ι * (sampleNorm M⁻¹ ⊗ₖ (1 : CMatrix ι))) ⊗ₖ
      (1 : CMatrix α)) *ᵥ ζ) x‖ ^ 2 := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp_rw [hslice]
  have hv_sq : ∑ y, v y ^ 2 = ∑ x, ‖ζ x‖ ^ 2 := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hsum_sq : ∑ x, ‖((sampleChangeOp des a M ⊗ₖ (1 : CMatrix α)) *ᵥ ζ) x‖ ^ 2 ≤
      (c1 * Real.sqrt (∑ y, u y ^ 2) + c2 * Real.sqrt (∑ y, v y ^ 2)) ^ 2 := by
    rw [Fintype.sum_prod_type_right]
    have hpt : ∀ y, ∑ p, ‖((sampleChangeOp des a M ⊗ₖ (1 : CMatrix α)) *ᵥ ζ) (p, y)‖ ^ 2 ≤
        (c1 * u y + c2 * v y) ^ 2 := fun y => by
      simp_rw [hslice]
      have h := eq_samplechange des ha0 ha hM havg (fun q => ζ (q, y))
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    have hcs : ∑ y, (c1 * u y) * (c2 * v y) ≤
        c1 * c2 * (Real.sqrt (∑ y, u y ^ 2) * Real.sqrt (∑ y, v y ^ 2)) := by
      rw [show ∑ y, (c1 * u y) * (c2 * v y) = c1 * c2 * ∑ y, u y * v y by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring]
      exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (by positivity)
    calc ∑ y, ∑ p, ‖((sampleChangeOp des a M ⊗ₖ (1 : CMatrix α)) *ᵥ ζ) (p, y)‖ ^ 2
        ≤ ∑ y, (c1 * u y + c2 * v y) ^ 2 := Finset.sum_le_sum fun y _ => hpt y
      _ = c1 ^ 2 * ∑ y, u y ^ 2 + c2 ^ 2 * ∑ y, v y ^ 2 + 2 * ∑ y, (c1 * u y) * (c2 * v y) := by
          simp_rw [show ∀ y, (c1 * u y + c2 * v y) ^ 2 =
            c1 ^ 2 * u y ^ 2 + c2 ^ 2 * v y ^ 2 + 2 * ((c1 * u y) * (c2 * v y)) from fun _ => by ring,
            Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ c1 ^ 2 * ∑ y, u y ^ 2 + c2 ^ 2 * ∑ y, v y ^ 2 +
            2 * (c1 * c2 * (Real.sqrt (∑ y, u y ^ 2) * Real.sqrt (∑ y, v y ^ 2))) := by linarith
      _ = (c1 * Real.sqrt (∑ y, u y ^ 2) + c2 * Real.sqrt (∑ y, v y ^ 2)) ^ 2 := by
          have h1' : (c1 * Real.sqrt (∑ y, u y ^ 2)) ^ 2 = c1 ^ 2 * ∑ y, u y ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun y _ => sq_nonneg (u y))]
          have h2' : (c2 * Real.sqrt (∑ y, v y ^ 2)) ^ 2 = c2 ^ 2 * ∑ y, v y ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun y _ => sq_nonneg (v y))]
          linarith [h1', h2', show (c1 * Real.sqrt (∑ y, u y ^ 2) +
              c2 * Real.sqrt (∑ y, v y ^ 2)) ^ 2 =
            (c1 * Real.sqrt (∑ y, u y ^ 2)) ^ 2 + (c2 * Real.sqrt (∑ y, v y ^ 2)) ^ 2 +
              2 * (c1 * c2 * (Real.sqrt (∑ y, u y ^ 2) * Real.sqrt (∑ y, v y ^ 2))) by ring]
  rw [← hu_sq, ← hv_sq]
  exact Real.sqrt_le_iff.2 ⟨by positivity, hsum_sq⟩

/-- **Loewner Gram form of `eq:samplechange`**:
`Δ_opᴴ Δ_op ⪯ 2 (29 μ² a n)² R_* P R_* + 2 (78 μ³ a)² I`, where `R_* P R_* = omittedBellOp M`.
Lifts to any spectator space via `TC.kronecker_one_le_kronecker_one` or to ordinary register labels
via `liftVReg_mono`. -/
theorem sampleChangeOp_gram_le [Nonempty ι] (des : Design ι) {a μ : ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ 1 / 4) {M : CMatrix ι} (hM : ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix ι) ≤ M)
    (havg : (avg M).re ≤ μ) :
    (sampleChangeOp des a M)ᴴ * sampleChangeOp des a M ≤
      ((2 * (29 * μ ^ 2 * (a * (Fintype.card ι : ℝ))) ^ 2 : ℝ) : ℂ) • omittedBellOp M +
      ((2 * (78 * μ ^ 3 * a) ^ 2 : ℝ) : ℂ) • (1 : CMatrix (ι × ι)) := by
  have hMpd : M.PosDef := posDef_of_scalar_le (by norm_num : (0 : ℝ) < 3 / 4) hM
  set PR : CMatrix (ι × ι) := LC.bellProj ι * (sampleNorm M⁻¹ ⊗ₖ (1 : CMatrix ι))
  have hPRgram : PRᴴ * PR = omittedBellOp M := by
    simp only [PR, omittedBellOp, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, (sampleNorm_isHermitian hMpd.inv.isHermitian).eq,
      LC.bellProj_isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (LC.bellProj ι), LC.bellProj_mul_self]
  set c1 : ℝ := 2 * (29 * μ ^ 2 * (a * (Fintype.card ι : ℝ))) ^ 2
  set c2 : ℝ := 2 * (78 * μ ^ 3 * a) ^ 2
  have hH : (((c1 : ℝ) : ℂ) • omittedBellOp M + ((c2 : ℝ) : ℂ) • (1 : CMatrix (ι × ι)) -
      (sampleChangeOp des a M)ᴴ * sampleChangeOp des a M).IsHermitian := by
    rw [← hPRgram]
    exact (((Matrix.isHermitian_conjTranspose_mul_self PR).smul
        (show IsSelfAdjoint (c1 : ℂ) by simp [IsSelfAdjoint])).add
      (Matrix.isHermitian_one.smul (show IsSelfAdjoint (c2 : ℂ) by simp [IsSelfAdjoint]))).sub
      (Matrix.isHermitian_conjTranspose_mul_self _)
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun ζ => ?_
  have hre : 0 ≤ (star ζ ⬝ᵥ (((c1 : ℂ) • omittedBellOp M + (c2 : ℂ) • (1 : CMatrix (ι × ι)) -
      (sampleChangeOp des a M)ᴴ * sampleChangeOp des a M) *ᵥ ζ)).re := by
    rw [← hPRgram, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, ← TC.sum_norm_sq_mulVec_eq, ← TC.sum_norm_sq_mulVec_eq]
    have hself : (star ζ ⬝ᵥ ζ).re = ∑ x, ‖ζ x‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hself]
    have h := eq_samplechange des ha0 ha hM havg ζ
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    have hPR_nn : 0 ≤ ∑ x, ‖(PR *ᵥ ζ) x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hζ_nn : 0 ≤ ∑ x, ‖ζ x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq' : ∑ x, ‖(sampleChangeOp des a M *ᵥ ζ) x‖ ^ 2 ≤
        c1 * ∑ x, ‖(PR *ᵥ ζ) x‖ ^ 2 + c2 * ∑ x, ‖ζ x‖ ^ 2 := by
      calc ∑ x, ‖(sampleChangeOp des a M *ᵥ ζ) x‖ ^ 2
          ≤ (29 * μ ^ 2 * (a * (Fintype.card ι : ℝ)) * Real.sqrt (∑ x, ‖(PR *ᵥ ζ) x‖ ^ 2) +
              78 * μ ^ 3 * a * Real.sqrt (∑ x, ‖ζ x‖ ^ 2)) ^ 2 := hsq
        _ ≤ 2 * (29 * μ ^ 2 * (a * (Fintype.card ι : ℝ)) * Real.sqrt (∑ x, ‖(PR *ᵥ ζ) x‖ ^ 2)) ^ 2 +
            2 * (78 * μ ^ 3 * a * Real.sqrt (∑ x, ‖ζ x‖ ^ 2)) ^ 2 := by
            nlinarith [sq_nonneg (29 * μ ^ 2 * (a * (Fintype.card ι : ℝ)) *
              Real.sqrt (∑ x, ‖(PR *ᵥ ζ) x‖ ^ 2) -
              78 * μ ^ 3 * a * Real.sqrt (∑ x, ‖ζ x‖ ^ 2))]
        _ = c1 * ∑ x, ‖(PR *ᵥ ζ) x‖ ^ 2 + c2 * ∑ x, ‖ζ x‖ ^ 2 := by
            have h1' : (29 * μ ^ 2 * (a * (Fintype.card ι : ℝ)) *
                Real.sqrt (∑ x, ‖(PR *ᵥ ζ) x‖ ^ 2)) ^ 2 =
                (29 * μ ^ 2 * (a * (Fintype.card ι : ℝ))) ^ 2 * ∑ x, ‖(PR *ᵥ ζ) x‖ ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hPR_nn]
            have h2' : (78 * μ ^ 3 * a * Real.sqrt (∑ x, ‖ζ x‖ ^ 2)) ^ 2 =
                (78 * μ ^ 3 * a) ^ 2 * ∑ x, ‖ζ x‖ ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hζ_nn]
            rw [h1', h2']
            dsimp only [c1, c2]
            ring
    linarith
  refine Complex.nonneg_iff.2 ⟨hre, ?_⟩
  have him := hH.im_star_dotProduct_mulVec_self ζ
  rw [RCLike.im_to_complex] at him
  exact him.symm

end SampleChangeOp

/-! ### Bridge to `LAppRecord` and `TC.HighParams` -/

section RecordBridge

variable {k L : ℕ}

/-- Restoring a sampled outcome `(ku, kv)` at a `B`-slot `t < s` adds `X_{ḡ_{kv}}` to the omitted
`v`-list partial sum `S_s^{v,(-t)}`. -/
theorem Si_v_update_some_B (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    {t : Fin L} (ht : pat t = true) {s : ℕ} (hts : (t : ℕ) < s)
    (r : SampleSeq L des) (ku kv : Fin des.K) :
    Si des pat .v s (Function.update r t (some (ku, kv))) =
      Si des pat .v s (Function.update r t none) + shadow (star (des.g kv)) := by
  have h1 := Si_update des pat .v s t (some (ku, kv)) (Function.update r t none)
  rw [Function.update_idem, Function.update_self, est_none, sub_zero, if_pos hts, est_v,
    estV, if_pos ht] at h1
  exact h1

/-- On samples with `I + a S_s^{v,(-t)} ⪰ (3/4) I`, the weight `C_s^v` with trial `t` omitted
does not reset. -/
theorem Cv_update_none_of_le (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    {a : ℝ} (s t : Fin L) (r : SampleSeq L des)
    (hgood : ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
      1 + (a : ℂ) • Si des pat .v s (Function.update r t none)) :
    Cv des pat a s (Function.update r t none) =
      (1 + (a : ℂ) • Si des pat .v s (Function.update r t none))⁻¹ := by
  refine Ci_of_le des pat a .v s (Function.update r t none) ?_
  have h12 : (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
    rw [Matrix.le_iff, ← sub_smul]
    have hpos : (0 : ℂ) ≤ ((3 / 4 : ℝ) : ℂ) - (2⁻¹ : ℂ) := by
      have : ((3 / 4 : ℝ) : ℂ) - (2⁻¹ : ℂ) = (((1 / 4 : ℝ) : ℂ)) := by push_cast; norm_num
      rw [this]
      exact Complex.zero_le_real.2 (by norm_num)
    exact Matrix.PosSemidef.one.smul hpos
  exact h12.trans hgood

/-- On samples with `I + a S_s^{v,(-t)} ⪰ (3/4) I` and `0 ≤ a ≤ 1/4`, restoring any sampled
outcome `(ku, kv)` at a `B`-slot `t < s` cannot cause a reset (`sampling.tex`, `app:remaining`),
and `C_s^v` equals `(M + a X_{ḡ_{kv}})⁻¹` (independent of `ku`). -/
theorem Cv_update_some_B_of_le (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4) {s t : Fin L} (ht : pat t = true) (hts : t < s)
    (r : SampleSeq L des) (ku kv : Fin des.K)
    (hgood : ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
      1 + (a : ℂ) • Si des pat .v s (Function.update r t none)) :
    Cv des pat a s (Function.update r t (some (ku, kv))) =
      (perturbedMat a (1 + (a : ℂ) • Si des pat .v s (Function.update r t none))
        (des.g kv))⁻¹ := by
  have heq : 1 + (a : ℂ) • Si des pat .v s (Function.update r t (some (ku, kv))) =
      perturbedMat a (1 + (a : ℂ) • Si des pat .v s (Function.update r t none)) (des.g kv) := by
    rw [Si_v_update_some_B des pat ht hts r ku kv, smul_add, ← add_assoc, perturbedMat]
  have hle : (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
      1 + (a : ℂ) • Si des pat .v s (Function.update r t (some (ku, kv))) := by
    rw [heq]
    simpa [Complex.ofReal_inv, Complex.ofReal_ofNat] using
      half_le_perturbedMat ha0 ha hgood (des.g kv)
  rw [Cv, Ci_of_le des pat a .v s _ hle, heq]

/-- Trace-average upper bound for `1 + a S_s` (`Tr X_g = 1`, at most `L` slots). -/
theorem re_avg_one_add_Si_le (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (ℓ : SampleList) (s : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (r : SampleSeq L des) :
    (avg (1 + (a : ℂ) • Si des pat ℓ s r)).re ≤ 1 + a * (L : ℝ) / (2 : ℝ) ^ k := by
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  rw [avg_add, avg_one, avg_smul, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, avg,
    trace_Si, TC.card_dat k, Complex.div_natCast_re, Complex.natCast_re]
  have hcard : ((Finset.univ.filter fun j : Fin L =>
      (j : ℕ) < s ∧ inList pat ℓ j = true ∧ (r j).isSome = true).card : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans (by simp)
  have hdiv : ((Finset.univ.filter fun j : Fin L =>
      (j : ℕ) < s ∧ inList pat ℓ j = true ∧ (r j).isSome = true).card : ℝ) / (2 : ℝ) ^ k ≤
      (L : ℝ) / (2 : ℝ) ^ k := div_le_div_of_nonneg_right hcard (by positivity)
  rw [mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by simpa [Nat.cast_pow] using hdiv) ha0)

/-- For `TC.HighParams` with `L ≤ m + ℓ` (`≤ 2 m`), `(av (1 + a S_s)).re ≤ 1 + 2 λ`. -/
theorem re_avg_one_add_Si_high_le {cs : TC.HighConsts} (P : TC.HighParams cs k)
    (hL : L ≤ P.m + P.ℓ) (des : Design (TC.Dat k)) (pat : Fin L → Bool) (ℓ : SampleList)
    (s : ℕ) (r : SampleSeq L des) :
    (avg (1 + (P.a : ℂ) • Si des pat ℓ s r)).re ≤ 1 + 2 * cs.lam := by
  refine (re_avg_one_add_Si_le des pat ℓ s P.a_pos.le r).trans ?_
  have hL' : (L : ℝ) ≤ 2 * (P.m : ℝ) := by
    exact_mod_cast hL.trans (by have := P.ℓ_le_m; omega)
  have hcalc : P.a * (2 * (P.m : ℝ)) / (2 : ℝ) ^ k = 2 * cs.lam := by
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hb : P.b ≠ 0 := P.b_pos.ne'
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    rw [TC.HighParams.a, TC.HighParams.T₀, P.hm, h4]
    field_simp
  calc 1 + P.a * (L : ℝ) / (2 : ℝ) ^ k
      ≤ 1 + P.a * (2 * (P.m : ℝ)) / (2 : ℝ) ^ k :=
        add_le_add le_rfl
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL' P.a_pos.le) (by positivity))
    _ = 1 + 2 * cs.lam := by rw [hcalc]

/-- **`eq:samplechange` in `TC.HighParams` form** (`sampling.tex` `eq:samplechange`, [H28]):
for `λ ≤ 1/4`, `L ≤ m + ℓ`, and a sample with `M := I + a S_s^{v,(-t)} ⪰ (3/4) I`,
`‖(sampleChangeOp ⊗ 1) ζ‖₂ ≤ 624 (b⁻¹ ‖(P R_* ⊗ 1) ζ‖₂ + a ‖ζ‖₂)`. -/
theorem eq_samplechange_high {α : Type*} [Fintype α] [DecidableEq α]
    {cs : TC.HighConsts} (P : TC.HighParams cs k) (hlam : cs.lam ≤ 1 / 4) (hL : L ≤ P.m + P.ℓ)
    (des : Design (TC.Dat k)) (pat : Fin L → Bool) (s : ℕ) (t : Fin L) (r : SampleSeq L des)
    (hgood : ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
      1 + (P.a : ℂ) • Si des pat .v s (Function.update r t none))
    (ζ : (TC.Dat k × TC.Dat k) × α → ℂ) :
    let M := 1 + (P.a : ℂ) • Si des pat .v s (Function.update r t none)
    Real.sqrt (∑ x, ‖((sampleChangeOp des P.a M ⊗ₖ (1 : CMatrix α)) *ᵥ ζ) x‖ ^ 2) ≤
      624 * (P.b⁻¹ * Real.sqrt (∑ x, ‖(((LC.bellProj (TC.Dat k) *
          (sampleNorm M⁻¹ ⊗ₖ (1 : CMatrix (TC.Dat k)))) ⊗ₖ (1 : CMatrix α)) *ᵥ ζ) x‖ ^ 2) +
        P.a * Real.sqrt (∑ x, ‖ζ x‖ ^ 2)) := by
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  dsimp only
  have h1_le_T0 : (1 : ℝ) ≤ P.T₀ := by
    rw [TC.HighParams.T₀]
    exact one_le_mul_of_one_le_of_one_le P.one_le_b (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have ha_le : P.a ≤ 1 / 4 := by
    calc P.a = cs.lam / P.T₀ := rfl
      _ ≤ cs.lam := div_le_self cs.lam_pos.le h1_le_T0
      _ ≤ 1 / 4 := hlam
  have havg : (avg (1 + (P.a : ℂ) • Si des pat .v s (Function.update r t none))).re ≤ 2 := by
    have h := re_avg_one_add_Si_high_le P hL des pat .v s (Function.update r t none)
    linarith
  have h := eq_samplechange_kron des P.a_pos.le ha_le hgood havg ζ
  have han : P.a * (Fintype.card (TC.Dat k) : ℝ) = cs.lam * P.b⁻¹ := by
    rw [TC.card_dat k, Nat.cast_pow, Nat.cast_ofNat, TC.HighParams.a, TC.HighParams.T₀]
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hb : P.b ≠ 0 := P.b_pos.ne'
    field_simp
  rw [han] at h
  have hc1 : 29 * (2 : ℝ) ^ 2 * (cs.lam * P.b⁻¹) ≤ 624 * P.b⁻¹ := by
    have hinv : 0 ≤ P.b⁻¹ := inv_nonneg.2 P.b_pos.le
    nlinarith
  have hc2 : 78 * (2 : ℝ) ^ 3 * P.a = 624 * P.a := by norm_num
  rw [hc2] at h
  calc _ ≤ 29 * 2 ^ 2 * (cs.lam * P.b⁻¹) *
            Real.sqrt (∑ x, ‖(((LC.bellProj (TC.Dat k) *
              (sampleNorm (1 + (P.a : ℂ) • Si des pat .v s (Function.update r t none))⁻¹ ⊗ₖ
                (1 : CMatrix (TC.Dat k)))) ⊗ₖ (1 : CMatrix α)) *ᵥ ζ) x‖ ^ 2) +
          624 * P.a * Real.sqrt (∑ x, ‖ζ x‖ ^ 2) := h
    _ ≤ 624 * P.b⁻¹ *
            Real.sqrt (∑ x, ‖(((LC.bellProj (TC.Dat k) *
              (sampleNorm (1 + (P.a : ℂ) • Si des pat .v s (Function.update r t none))⁻¹ ⊗ₖ
                (1 : CMatrix (TC.Dat k)))) ⊗ₖ (1 : CMatrix α)) *ᵥ ζ) x‖ ^ 2) +
          624 * P.a * Real.sqrt (∑ x, ‖ζ x‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right hc1 (Real.sqrt_nonneg _)) le_rfl
    _ = _ := by ring

end RecordBridge

/-! ### Compression of the slot-`t` sample measurement (`regKraus`) and Pauli sum -/

section Compression

variable {k : ℕ}

/-- An operator `B` acting on the `v`-component of ordinary labels of one environment register
(preserving box side, flip sign and `u`), vanishing on non-ordinary labels. -/
def ordVOp (B : CMatrix (TC.Dat k)) : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  Matrix.of fun c' c =>
    match ordPart c', ordPart c with
    | some (s', f', u', v'), some (s, f, u, v) =>
        if s' = s ∧ f' = f ∧ u' = u then B v' v else 0
    | _, _ => 0

/-- Lift an operator on `(v_s, v_t)` to `v_s` and the `v`-component of ordinary labels of
register `t` (preserving box side, flip sign and `u_t`), vanishing off ordinary labels. -/
def liftVReg (A : CMatrix (TC.Dat k × TC.Dat k)) :
    CMatrix (TC.Dat k × Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  Matrix.of fun p' p =>
    match ordPart p'.2, ordPart p.2 with
    | some (s', f', u', v'), some (s, f, u, v) =>
        if s' = s ∧ f' = f ∧ u' = u then A (p'.1, v') (p.1, v) else 0
    | _, _ => 0

theorem liftVReg_kron (A B : CMatrix (TC.Dat k)) :
    liftVReg (A ⊗ₖ B) = A ⊗ₖ ordVOp B := by
  ext ⟨a', c'⟩ ⟨a, c⟩
  simp only [liftVReg, ordVOp, Matrix.of_apply, Matrix.kronecker_apply]
  rcases ordPart c' with _ | ⟨s', f', u', v'⟩ <;> rcases ordPart c with _ | ⟨s, f, u, v⟩ <;> simp

theorem liftVReg_add (A B : CMatrix (TC.Dat k × TC.Dat k)) :
    liftVReg (A + B) = liftVReg A + liftVReg B := by
  ext ⟨a', c'⟩ ⟨a, c⟩
  simp only [liftVReg, Matrix.add_apply, Matrix.of_apply]
  rcases ordPart c' with _ | ⟨s', f', u', v'⟩ <;> rcases ordPart c with _ | ⟨s, f, u, v⟩ <;> simp
  split_ifs <;> simp

theorem liftVReg_smul (c : ℂ) (A : CMatrix (TC.Dat k × TC.Dat k)) :
    liftVReg (c • A) = c • liftVReg A := by
  ext ⟨a', c'⟩ ⟨a, d⟩
  simp only [liftVReg, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rcases ordPart c' with _ | ⟨s', f', u', v'⟩ <;> rcases ordPart d with _ | ⟨s, f, u, v⟩ <;> simp

theorem liftVReg_sum {κ : Type*} (s : Finset κ) (A : κ → CMatrix (TC.Dat k × TC.Dat k)) :
    liftVReg (∑ i ∈ s, A i) = ∑ i ∈ s, liftVReg (A i) := by
  ext ⟨a', c'⟩ ⟨a, d⟩
  simp only [liftVReg, Matrix.sum_apply, Matrix.of_apply]
  rcases ordPart c' with _ | ⟨s', f', u', v'⟩ <;> rcases ordPart d with _ | ⟨s, f, u, v⟩ <;> simp

theorem liftVReg_conjTranspose (A : CMatrix (TC.Dat k × TC.Dat k)) :
    (liftVReg A)ᴴ = liftVReg Aᴴ := by
  ext ⟨a', c'⟩ ⟨a, d⟩
  simp only [liftVReg, Matrix.conjTranspose_apply, Matrix.of_apply]
  rcases ordPart d with _ | ⟨s, f, u, v⟩ <;> rcases ordPart c' with _ | ⟨s', f', u', v'⟩ <;> simp
  have hiff : (s = s' ∧ f = f' ∧ u = u') ↔ (s' = s ∧ f' = f ∧ u' = u) :=
    ⟨fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩, fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp

private theorem ordPart_eq_some_iff' (c : Option (LC.Lab2 k ⊕ LC.Lab2 k))
    (s : Bool) (f : Fin 2) (u v : TC.Dat k) :
    ordPart c = some (s, f, u, v) ↔ c = some (sideLab s (.ord f u v)) := by
  cases c with
  | none => cases s <;> simp [ordPart, sideLab]
  | some l =>
    cases l with
    | inl l => cases l <;> cases s <;> simp [ordPart, sideLab]
    | inr l => cases l <;> cases s <;> simp [ordPart, sideLab]

private theorem sideLab_ord_inj (s : Bool) (f : Fin 2) (u : TC.Dat k) :
    Function.Injective (fun v : TC.Dat k => some (sideLab s (.ord f u v))) := by
  intro v₁ v₂ h
  cases s <;> simpa [sideLab] using h

private theorem sideLab_ord_inj4 :
    Function.Injective (fun p : Bool × Fin 2 × TC.Dat k × TC.Dat k =>
      some (sideLab p.1 (.ord p.2.1 p.2.2.1 p.2.2.2))) := by
  rintro ⟨s₁, f₁, u₁, v₁⟩ ⟨s₂, f₂, u₂, v₂⟩ h
  cases s₁ <;> cases s₂ <;> simp [sideLab] at h ⊢
  · exact ⟨h.1, h.2.1, h.2.2⟩
  · exact ⟨h.1, h.2.1, h.2.2⟩

theorem ordVOp_mul (A B : CMatrix (TC.Dat k)) :
    ordVOp A * ordVOp B = ordVOp (A * B) := by
  ext c' c
  rw [Matrix.mul_apply]
  cases h' : ordPart c' with
  | none =>
    simp only [ordVOp, Matrix.of_apply, h']
    exact Finset.sum_eq_zero fun d _ => by simp
  | some p' =>
    rcases p' with ⟨s', f', u', v'⟩
    cases h : ordPart c with
    | none =>
      simp only [ordVOp, Matrix.of_apply, h', h]
      exact Finset.sum_eq_zero fun d _ => by simp
    | some p =>
      rcases p with ⟨s, f, u, v⟩
      by_cases hsfu : s' = s ∧ f' = f ∧ u' = u
      · obtain ⟨rfl, rfl, rfl⟩ := hsfu
        simp only [ordVOp, Matrix.of_apply, h', h, and_self, ↓reduceIte, Matrix.mul_apply]
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.image fun v'' : TC.Dat k => some (sideLab s' (.ord f' u' v''))))]
        · rw [Finset.sum_image fun _ _ _ _ he => sideLab_ord_inj s' f' u' he]
          refine Finset.sum_congr rfl fun v'' _ => ?_
          simp [ordPart_sideLab]
        · intro d _ hnot
          cases hd : ordPart d with
          | none => simp
          | some pd =>
            rcases pd with ⟨sd, fd, ud, vd⟩
            by_cases hsd : s' = sd ∧ f' = fd ∧ u' = ud
            · obtain ⟨rfl, rfl, rfl⟩ := hsd
              exfalso; apply hnot
              exact Finset.mem_image.mpr ⟨vd, Finset.mem_univ _,
                ((ordPart_eq_some_iff' d s' f' u' vd).mp hd).symm⟩
            · simp [hsd]
      · simp only [ordVOp, Matrix.of_apply, h', h, if_neg hsfu]
        refine Finset.sum_eq_zero fun d _ => ?_
        cases hd : ordPart d with
        | none => simp
        | some pd =>
          rcases pd with ⟨sd, fd, ud, vd⟩
          by_cases h1 : s' = sd ∧ f' = fd ∧ u' = ud
          · obtain ⟨rfl, rfl, rfl⟩ := h1
            simp [hsfu]
          · simp [h1]

theorem liftVReg_mul (A B : CMatrix (TC.Dat k × TC.Dat k)) :
    liftVReg (A * B) = liftVReg A * liftVReg B := by
  ext ⟨a', c'⟩ ⟨a, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  cases h' : ordPart c' with
  | none =>
    simp only [liftVReg, Matrix.of_apply, h']
    symm
    exact Finset.sum_eq_zero fun a'' _ => Finset.sum_eq_zero fun d _ => by simp
  | some p' =>
    rcases p' with ⟨s', f', u', v'⟩
    cases h : ordPart c with
    | none =>
      simp only [liftVReg, Matrix.of_apply, h', h]
      symm
      exact Finset.sum_eq_zero fun a'' _ => Finset.sum_eq_zero fun d _ => by simp
    | some p =>
      rcases p with ⟨s, f, u, v⟩
      by_cases hsfu : s' = s ∧ f' = f ∧ u' = u
      · obtain ⟨rfl, rfl, rfl⟩ := hsfu
        simp only [liftVReg, Matrix.of_apply, h', h, and_self, ↓reduceIte, Matrix.mul_apply,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a'' _ => ?_
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.image fun v'' : TC.Dat k => some (sideLab s' (.ord f' u' v''))))]
        · rw [Finset.sum_image fun _ _ _ _ he => sideLab_ord_inj s' f' u' he]
          refine Finset.sum_congr rfl fun v'' _ => ?_
          simp [ordPart_sideLab]
        · intro d _ hnot
          cases hd : ordPart d with
          | none => simp
          | some pd =>
            rcases pd with ⟨sd, fd, ud, vd⟩
            by_cases hsd : s' = sd ∧ f' = fd ∧ u' = ud
            · obtain ⟨rfl, rfl, rfl⟩ := hsd
              exfalso; apply hnot
              exact Finset.mem_image.mpr ⟨vd, Finset.mem_univ _,
                ((ordPart_eq_some_iff' d s' f' u' vd).mp hd).symm⟩
            · simp [hsd]
      · simp only [liftVReg, Matrix.of_apply, h', h, if_neg hsfu]
        symm
        refine Finset.sum_eq_zero fun a'' _ => Finset.sum_eq_zero fun d _ => ?_
        cases hd : ordPart d with
        | none => simp
        | some pd =>
          rcases pd with ⟨sd, fd, ud, vd⟩
          by_cases h1 : s' = sd ∧ f' = fd ∧ u' = ud
          · obtain ⟨rfl, rfl, rfl⟩ := h1
            simp [hsfu]
          · simp [h1]

theorem liftVReg_mono {A B : CMatrix (TC.Dat k × TC.Dat k)} (h : A ≤ B) :
    liftVReg A ≤ liftVReg B := by
  have hBA : (B - A).PosSemidef := Matrix.le_iff.1 h
  have hsub : liftVReg B - liftVReg A = liftVReg (B - A) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, show -(liftVReg A) = (-1 : ℂ) • liftVReg A by simp,
      show -A = (-1 : ℂ) • A by simp, ← liftVReg_smul, ← liftVReg_add]
  rw [Matrix.le_iff, hsub]
  have hH : (liftVReg (B - A)).IsHermitian := by
    show (liftVReg (B - A))ᴴ = liftVReg (B - A)
    rw [liftVReg_conjTranspose, hBA.isHermitian.eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  let emb : Bool × Fin 2 × TC.Dat k × TC.Dat k → Option (LC.Lab2 k ⊕ LC.Lab2 k) :=
    fun p => some (sideLab p.1 (.ord p.2.1 p.2.2.1 p.2.2.2))
  let w : Bool → Fin 2 → TC.Dat k → TC.Dat k × TC.Dat k → ℂ :=
    fun s f u p => x (p.1, some (sideLab s (.ord f u p.2)))
  have hrestrict : ∀ (f : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ),
      (∀ c, ordPart c = none → f c = 0) →
      ∑ c : Option (LC.Lab2 k ⊕ LC.Lab2 k), f c =
        ∑ p : Bool × Fin 2 × TC.Dat k × TC.Dat k, f (emb p) := fun f h0 => by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · exact Finset.sum_image fun _ _ _ _ he => sideLab_ord_inj4 he
    · intro c _ hnot
      cases hc : ordPart c with
      | none => exact h0 c hc
      | some p =>
        rcases p with ⟨s, fl, u, v⟩
        exfalso; apply hnot
        exact Finset.mem_image.mpr ⟨(s, fl, u, v), Finset.mem_univ _,
          ((ordPart_eq_some_iff' c s fl u v).mp hc).symm⟩
  have hquad : star x ⬝ᵥ (liftVReg (B - A) *ᵥ x) =
      ∑ s : Bool, ∑ fl : Fin 2, ∑ u : TC.Dat k,
        star (w s fl u) ⬝ᵥ ((B - A) *ᵥ w s fl u) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
    calc ∑ a' : TC.Dat k, ∑ c' : Option (LC.Lab2 k ⊕ LC.Lab2 k),
            star (x (a', c')) * ∑ a : TC.Dat k, ∑ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
              liftVReg (B - A) (a', c') (a, c) * x (a, c)
        = ∑ c' : Option (LC.Lab2 k ⊕ LC.Lab2 k), ∑ a' : TC.Dat k,
            star (x (a', c')) * ∑ a : TC.Dat k, ∑ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
              liftVReg (B - A) (a', c') (a, c) * x (a, c) := Finset.sum_comm
      _ = ∑ p : Bool × Fin 2 × TC.Dat k × TC.Dat k, ∑ a' : TC.Dat k,
            star (x (a', emb p)) * ∑ a : TC.Dat k, ∑ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
              liftVReg (B - A) (a', emb p) (a, c) * x (a, c) :=
          hrestrict (fun c' => ∑ a' : TC.Dat k,
            star (x (a', c')) * ∑ a : TC.Dat k, ∑ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
              liftVReg (B - A) (a', c') (a, c) * x (a, c))
            (fun c' hc' => Finset.sum_eq_zero fun a' _ => by
              have hzero : ∑ a : TC.Dat k, ∑ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
                  liftVReg (B - A) (a', c') (a, c) * x (a, c) = 0 :=
                Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => by
                  simp [liftVReg, hc']
              rw [hzero, mul_zero])
      _ = _ := by
          simp only [Fintype.sum_prod_type, emb]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun fl _ =>
            Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun v' _ => ?_
          simp only [w]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hrestrict (fun c => liftVReg (B - A) (a', some (sideLab s (.ord fl u v'))) (a, c) * x (a, c))
            (fun c hc => by simp [liftVReg, hc])]
          simp only [Fintype.sum_prod_type, emb, liftVReg, Matrix.of_apply, ordPart_sideLab]
          rw [Finset.sum_eq_single s]
          · rw [Finset.sum_eq_single fl]
            · rw [Finset.sum_eq_single u]
              · simp
              · intro u'' _ hu''; simp [Ne.symm hu'']
              · intro hu; exact absurd (Finset.mem_univ u) hu
            · intro fl'' _ hfl''; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                simp [Ne.symm hfl'']
            · intro hfl; exact absurd (Finset.mem_univ fl) hfl
          · intro s'' _ hs''; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hs'']
          · intro hs; exact absurd (Finset.mem_univ s) hs
  rw [hquad]
  exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun fl _ => Finset.sum_nonneg fun u _ =>
    hBA.dotProduct_mulVec_nonneg (w s fl u)

theorem liftVReg_one_le :
    liftVReg (1 : CMatrix (TC.Dat k × TC.Dat k)) ≤ 1 := by
  have heq : (1 : CMatrix (TC.Dat k × Option (LC.Lab2 k ⊕ LC.Lab2 k))) -
      liftVReg (1 : CMatrix (TC.Dat k × TC.Dat k)) =
      Matrix.diagonal fun p => if (ordPart p.2).isSome then (0 : ℂ) else 1 := by
    ext ⟨a', c'⟩ ⟨a, c⟩
    simp only [Matrix.sub_apply, Matrix.one_apply, liftVReg, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hp : (a', c') = (a, c)
    · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      simp only [↓reduceIte]
      cases ordPart c' with
      | none => simp
      | some p => rcases p with ⟨s, f, u, v⟩; simp
    · simp only [if_neg hp, zero_sub, neg_eq_zero]
      cases h' : ordPart c' with
      | none => rfl
      | some p' =>
        rcases p' with ⟨s', f', u', v'⟩
        cases h : ordPart c with
        | none => rfl
        | some p =>
          rcases p with ⟨s, f, u, v⟩
          dsimp only
          split_ifs with h1 h2
          · obtain ⟨rfl, rfl, rfl⟩ := h1
            rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
            exfalso; apply hp; ext
            · rfl
            · rw [(ordPart_eq_some_iff' c' s' f' u' v').mp h',
                (ordPart_eq_some_iff' c s' f' u' v').mp h]
          · rfl
          · rfl
  rw [Matrix.le_iff, heq]
  exact Matrix.PosSemidef.diagonal fun p => by split_ifs <;> norm_num

/-- Summing out the unused `u_t` design outcome leaves `½ Q_{kv}` on the `v_t` register
(`sampling.tex`, `app:remaining`: "since the sampled `u_t` is unused"). -/
theorem sum_ku_regKraus_conjTranspose_mul (des : Design (TC.Dat k)) (kv : Fin des.K) :
    ∑ ku : Fin des.K, (regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv)) =
      (2 : ℂ)⁻¹ • ordVOp (des.povm kv) := by
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  ext c₁ c₂
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [regKraus_some_conjTranspose_mul]
  cases h1 : ordPart c₁ with
  | none => simp [ordVOp, h1]
  | some p₁ =>
    rcases p₁ with ⟨s₁, f₁, u₁, v₁⟩
    cases h2 : ordPart c₂ with
    | none => simp [ordVOp, h1, h2]
    | some p₂ =>
      rcases p₂ with ⟨s₂, f₂, u₂, v₂⟩
      by_cases hsf : s₁ = s₂ ∧ f₁ = f₂
      · obtain ⟨rfl, rfl⟩ := hsf
        simp only [ordVOp, Matrix.of_apply, h1, h2, and_self, true_and, ↓reduceIte]
        have hpu := congrFun (congrFun des.povm_sum u₁) u₂
        rw [Matrix.sum_apply, Matrix.one_apply] at hpu
        rw [show ∑ ku : Fin des.K, (2 : ℂ)⁻¹ * des.povm ku u₁ u₂ * des.povm kv v₁ v₂ =
            (2 : ℂ)⁻¹ * (∑ ku : Fin des.K, des.povm ku u₁ u₂) * des.povm kv v₁ v₂ by
          rw [Finset.mul_sum, Finset.sum_mul]]
        rw [hpu]
        by_cases hu : u₁ = u₂ <;> simp [hu]
      · simp only [ordVOp, Matrix.of_apply, h1, h2, if_neg hsf, Finset.sum_const_zero]
        have hne : ¬ (s₁ = s₂ ∧ f₁ = f₂ ∧ u₁ = u₂) := fun h => hsf ⟨h.1, h.2.1⟩
        simp [hne]

/-- On the unsampled outcome `none`, `(K_none)ᴴ K_none` scales any `v`-register operator on
ordinary labels by `½`. -/
theorem regKraus_none_conjTranspose_mul_ordVOp (des : Design (TC.Dat k))
    (B : CMatrix (TC.Dat k)) :
    (regKraus des none)ᴴ * regKraus des none * ordVOp B = (2 : ℂ)⁻¹ • ordVOp B := by
  have hsq : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hdiag : (regKraus des none)ᴴ * regKraus des none =
      Matrix.diagonal fun d => if (ordPart d).isSome then (2 : ℂ)⁻¹ else 1 := by
    ext d₁ d₂
    simp only [regKraus, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    by_cases h1 : d₁ = d₂
    · subst h1
      by_cases hs : (ordPart d₁).isSome
      · simp only [Pi.star_apply, hs, ↓reduceIte]
        exact hsq
      · simp [hs]
    · simp [h1]
  rw [hdiag]
  ext c' c
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, ordVOp, Matrix.of_apply]
  cases ordPart c' with
  | none => simp
  | some p' => simp

/-- The Pauli sum `N⁻¹ ∑_L (R L R) ⊗ (Q Lᵀ)` equals `(1 ⊗ Q) (R ⊗ 1) Φ (R ⊗ 1)`. -/
theorem sum_pauli_calibD_eq (R Q : CMatrix (TC.Dat k)) :
    (4 ^ k : ℂ)⁻¹ • ∑ L : LC.PIdx k, (R * LC.pauli L * R) ⊗ₖ (Q * (LC.pauli L)ᵀ) =
      ((1 : CMatrix (TC.Dat k)) ⊗ₖ Q) * (R ⊗ₖ (1 : CMatrix (TC.Dat k))) *
        LC.bellProj (TC.Dat k) * (R ⊗ₖ (1 : CMatrix (TC.Dat k))) := by
  have h1 : ((1 : CMatrix (TC.Dat k)) ⊗ₖ Q) * (R ⊗ₖ (1 : CMatrix (TC.Dat k))) = R ⊗ₖ Q := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [h1, LC.bell_expansion k, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **Compressed average over the sample at slot `t`** (`sampling.tex`, `app:remaining`, FL16):
summing the compressed `G`-derivative test over all sample outcomes `x : SampleRec des` at a
`B`-slot `t < s` (when `R_s` on `x = none` is `R_*` and on `x = some (ku, kv)` is `R_{X_{kv}}`)
equals `R_* P R_* + ½ (∑_{kv} Q_{kv} R_{X_{kv}} P R_{X_{kv}} - R_* P R_*)` on `(v_s, v_t)`,
lifted to the ordinary labels of register `t`. -/
theorem sum_sampleRec_pauli_compressed (des : Design (TC.Dat k)) (a : ℝ)
    (M : CMatrix (TC.Dat k)) :
    let R : SampleRec des → CMatrix (TC.Dat k) := fun x =>
      match x with
      | none => sampleNorm M⁻¹
      | some (_, kv) => sampleNorm (perturbedMat a M (des.g kv))⁻¹
    ∑ x : SampleRec des, (4 ^ k : ℂ)⁻¹ • ∑ L : LC.PIdx k,
        (R x * LC.pauli L * R x) ⊗ₖ
          ((regKraus des x)ᴴ * regKraus des x * ordVOp (LC.pauli L)ᵀ) =
      liftVReg (omittedBellOp M) + (2 : ℂ)⁻¹ • liftVReg (sampleChangeOp des a M) := by
  dsimp only
  rw [Fintype.sum_option,
    show (∑ p : Fin des.K × Fin des.K, (4 ^ k : ℂ)⁻¹ • ∑ L : LC.PIdx k,
        ((match some p with
          | none => sampleNorm M⁻¹
          | some (_, kv) => sampleNorm (perturbedMat a M (des.g kv))⁻¹) * LC.pauli L *
          (match some p with
          | none => sampleNorm M⁻¹
          | some (_, kv) => sampleNorm (perturbedMat a M (des.g kv))⁻¹)) ⊗ₖ
          ((regKraus des (some p))ᴴ * regKraus des (some p) * ordVOp (LC.pauli L)ᵀ)) =
      ∑ ku : Fin des.K, ∑ kv : Fin des.K, (4 ^ k : ℂ)⁻¹ • ∑ L : LC.PIdx k,
        (sampleNorm (perturbedMat a M (des.g kv))⁻¹ * LC.pauli L *
          sampleNorm (perturbedMat a M (des.g kv))⁻¹) ⊗ₖ
          ((regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv)) *
            ordVOp (LC.pauli L)ᵀ) from Fintype.sum_prod_type _]
  have hnone : (4 ^ k : ℂ)⁻¹ • ∑ L : LC.PIdx k,
        (sampleNorm M⁻¹ * LC.pauli L * sampleNorm M⁻¹) ⊗ₖ
          ((regKraus des none)ᴴ * regKraus des none * ordVOp (LC.pauli L)ᵀ) =
      (2 : ℂ)⁻¹ • liftVReg (omittedBellOp M) := by
    simp_rw [regKraus_none_conjTranspose_mul_ordVOp, Matrix.kronecker_smul, ← Finset.smul_sum,
      ← liftVReg_kron, ← liftVReg_sum]
    rw [smul_comm, ← liftVReg_smul,
      show (4 ^ k : ℂ)⁻¹ • ∑ L : LC.PIdx k,
          (sampleNorm M⁻¹ * LC.pauli L * sampleNorm M⁻¹) ⊗ₖ (LC.pauli L)ᵀ =
        (4 ^ k : ℂ)⁻¹ • ∑ L : LC.PIdx k,
          (sampleNorm M⁻¹ * LC.pauli L * sampleNorm M⁻¹) ⊗ₖ
            ((1 : CMatrix (TC.Dat k)) * (LC.pauli L)ᵀ) by simp,
      sum_pauli_calibD_eq, Matrix.one_kronecker_one, Matrix.one_mul, omittedBellOp]
  have hsome : ∑ ku : Fin des.K, ∑ kv : Fin des.K, (4 ^ k : ℂ)⁻¹ • ∑ L : LC.PIdx k,
        (sampleNorm (perturbedMat a M (des.g kv))⁻¹ * LC.pauli L *
            sampleNorm (perturbedMat a M (des.g kv))⁻¹) ⊗ₖ
          ((regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv)) *
            ordVOp (LC.pauli L)ᵀ) =
      (2 : ℂ)⁻¹ • liftVReg (sampledBellOp des a M) := by
    rw [Finset.sum_comm]
    calc ∑ kv : Fin des.K, ∑ ku : Fin des.K, (4 ^ k : ℂ)⁻¹ • ∑ L : LC.PIdx k,
            (sampleNorm (perturbedMat a M (des.g kv))⁻¹ * LC.pauli L *
                sampleNorm (perturbedMat a M (des.g kv))⁻¹) ⊗ₖ
              ((regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv)) *
                ordVOp (LC.pauli L)ᵀ)
        = ∑ kv : Fin des.K, (4 ^ k : ℂ)⁻¹ • ∑ L : LC.PIdx k,
            (sampleNorm (perturbedMat a M (des.g kv))⁻¹ * LC.pauli L *
                sampleNorm (perturbedMat a M (des.g kv))⁻¹) ⊗ₖ
              ((∑ ku : Fin des.K, (regKraus des (some (ku, kv)))ᴴ *
                  regKraus des (some (ku, kv))) * ordVOp (LC.pauli L)ᵀ) := by
          refine Finset.sum_congr rfl fun kv _ => ?_
          rw [← Finset.smul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [Finset.sum_mul]
          ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
          simp [Matrix.sum_apply, Finset.mul_sum]
      _ = ∑ kv : Fin des.K, (2 : ℂ)⁻¹ • liftVReg
            (((1 : CMatrix (TC.Dat k)) ⊗ₖ des.povm kv) *
              (sampleNorm (perturbedMat a M (des.g kv))⁻¹ ⊗ₖ (1 : CMatrix (TC.Dat k))) *
              LC.bellProj (TC.Dat k) *
              (sampleNorm (perturbedMat a M (des.g kv))⁻¹ ⊗ₖ (1 : CMatrix (TC.Dat k)))) := by
          refine Finset.sum_congr rfl fun kv _ => ?_
          simp_rw [sum_ku_regKraus_conjTranspose_mul, Matrix.smul_mul, ordVOp_mul,
            Matrix.kronecker_smul, ← Finset.smul_sum, ← liftVReg_kron, ← liftVReg_sum]
          rw [smul_comm, ← liftVReg_smul, sum_pauli_calibD_eq]
      _ = (2 : ℂ)⁻¹ • liftVReg (sampledBellOp des a M) := by
          rw [← Finset.smul_sum, ← liftVReg_sum, sampledBellOp]
  rw [hnone, hsome, sampleChangeOp, sub_eq_add_neg, liftVReg_add,
    show -(omittedBellOp M) = (-1 : ℂ) • omittedBellOp M by simp, liftVReg_smul,
    smul_add, smul_smul]
  norm_num
  module

end Compression

end

end Indefinite.LApp
