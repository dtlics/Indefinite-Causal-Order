import Indefinite.LAppFixedMiddle
import Indefinite.LAppWeightsDef
import Indefinite.LAppLeg

/-!
# Fixed-error weights, part A: constants, fresh-half bounds and total norms (`LAppFixedWeightsA`)

First, self-contained part of the Tier C module `LAppFixedWeights` (row `LAppFixedWeights` of
Tier C outline Part 5.9, fixed-error track), split at a lemma boundary following
Tier C outline 3.2.  Consumers (`LAppFixedBound`) import `Indefinite.LAppFixedWeights`,
which imports and re-exports this file.

**Paper.**
* Appendix C (`sections/locations.tex`), subsection `app:sequences` (lines 274–285,
  `eq:orderedmass`, second setting): "In the second setting simply drop the reference test and use
  the two bounds on fresh halves.  Each pair puts the return before the outward call on one side.
  Split the sum according to which side this is.  Cauchy--Schwarz over positions and hidden
  parameters selects one order for the whole ensemble and gives `eq:orderedmass`, with `(D, E)`
  equal to `(D_Y, I)` or `(D_X, D_Z)`."
* Appendix C (`sections/locations.tex`), subsection `app:fixed` (lines 298–302): for the `I - K_t`
  part of `[X3]`, replacing the reference test by `(q / N) I` reduces the sum to the exact same
  two fresh bounds as in `[X2b]`.
* Constants (fixed-error estimates, TD-35): bare overlap `≥ Δ ρ³ / (2 h₀²)`, both total squared
  norms `≤ 4`, ordered backward mass `≥ fixedMassC fp = Δ² ρ⁶ / (64 h₀⁴)`, against `≤ 12 q / N`
  from `[X3]`, giving the threshold `fixedMaxC fp = Δ² ρ⁶ / (768 h₀⁴)`.

**Plan.**  Tier C outline Part 3.2 (split rule), Part 5.9 (row `LAppFixedWeights`:
imports `LAppFixedMiddle`, `LAppWeightsDef`, `LAppLeg`; consumer `LAppFixedBound`), TD-35;
lower-bound appendix outline §1.C `[X2b]`, `[X3]`, §2.C `[X2b]`, `[X3]`, §5.6.

## Contents

* **Fixed-error mass constants:** `fixedMassC` (`Δ² ρ⁶ / (64 h₀⁴)`), `fixedMaxC`
  (`fixedMassC / 12 = Δ² ρ⁶ / (768 h₀⁴)`), positivity and arithmetic bridges.
* **`FixedMiddleReady` / `fixedBeta` bridges:** `fixedBeta_le_eighth` (since `fixedBeta < 1/16`)
  and `fixedTail_of_ready` (`16 n⁴ (1/4)^(a + 1) ≤ 1`).
* **`lam = 0` weight simplifications:** `Rs_zero`, `RsEnv_zero`, `Est_zero`, `EstEnv_zero`.
* **Fresh-half `O_t` extraction (`braIO`) and `PortBound` bound:** `liftEnvMid`, `braIO`,
  `braIO_mulVec_apply`, `braIO_conjTranspose_mul_braIO`, `normSq_braIO_mulVec_le`,
  `braFO_mul_liftEnv_fresh`, `midCenterOp_commute_liftEnvMid`, `sum_normSq_braIO_sector_le`.
* **Two-fresh-halves norm bounds (`≤ 4`)** used by both `[X2b]` and the `I - K_t` part of `[X3]`:
  `normSq_one_sub_freshCP_fixedPsi_le`, `sum_normSq_dropped_ref_le`, `fixed_total_normSq_le`,
  `fixed_total_normSq_le_of_ready`.

## Proof routes

* `braIO_mulVec_apply`, `braIO_conjTranspose_mul_braIO`: entrywise from `braIO`, matching the
  pattern of `LAppTestsLow.braFO_mulVec_apply` and `braFO_conjTranspose_mul_braFO`; note `p.1`
  matches `ω'.2.1.2.1` (`R`) and `p.2` matches `I_t` inside `tagP`, while `O_t` is matched with
  `.out` (`I_s`).
* `normSq_braIO_mulVec_le`: `braIO_conjTranspose_mul_braIO` is a Hermitian idempotent, hence `≤ 1`
  (`TC.isProj_le_one`).
* `braFO_mul_liftEnv_fresh`: entrywise, since `braFO s` only updates slot `s ∉ sites` and
  `envFreshSites false` reads only slots in `sites`.
* `midCenterOp_commute_liftEnvMid`: entrywise, since `midCenterOp` acts on `(R, I_s)` and
  `liftEnvMid` acts on `env`.
* `sum_normSq_braIO_sector_le`: mirror of `LAppOrderedMass.sum_normSq_braFO_sector_le` using
  `PortBoundAt.norm_conjTranspose_sq_le` (`LAppPortBound`): partition `MidCfg` by the `P`-tagged
  subset `U ⊆ sites`; for each `U` store the input halves `(I_j)_{j ∈ U}` and `(h, z, ref,
  env|_{∉ U})` in the spectator `E_U`, identifying `(braIO t)ᴴ` on slice `U` with `insertVE U
  (TC.Dat k) E_U` and the sector projection with `fullSectorE U (TC.Dat k) E_U false a`.
* `normSq_one_sub_freshCP_fixedPsi_le`: both `envFreshSites true` on `slotSet P (!π)` and
  `envFreshSites false` on `slotSet P π` (twist `false`, level `a = fixedSectorBound β' k`) are
  commuting Hermitian idempotent factors of `twoSidedSectorProj P k (fp.Rows k) (slotsA P)
  (slotsB P) (uniform a) (uniform a)` (`LAppChangeOps`).  Thus `1 - G_C G_P = (1 - G_C G_P)
  (1 - G_two)` with `1 - G_C G_P` a contraction; apply `fixed_exceptional_twoSided_le`.
* `sum_normSq_dropped_ref_le`: for `s ∈ slotSet P (!π)` and `t' ∈ slotSet P π` (`s ≠ t'`), move
  `E₀` across `bellAt (Ireg s) (Oreg t')` to `Ireg s` (transposing `E₀` to `E₀ᵀ`, with
  `‖E₀ᵀ‖ = ‖E₀‖ ≤ 1`), rewrite `(op1 (Oreg t') E₀)ᴴ * (Qs s * Pst s t') * op1 (Oreg t') E₀` as
  `(braIO t' * midCenterOp 1 E₀ᵀ * braFO s)ᴴ * (...)`, and split `v = G v + (1 - G) v` with
  `G = G_C G_P`.  On `G v`, push `G_P` past `braFO s` (`braFO_mul_liftEnv_fresh`) and
  `midCenterOp 1 E₀ᵀ` (`midCenterOp_commute_liftEnvMid`), apply `sum_normSq_braIO_sector_le`,
  `normSq_midCenterOp_mulVec_le`, and `sum_normSq_braFO_sector_le`, giving
  `2 (1 + a / 2^k)² ‖v‖² ≤ 2 (1 + β')² ≤ 81/32 ≤ 3` (for `β' ≤ 1/8`, `normSq_fixedPsi_le_one`).
  On `(1 - G) v`, bound each of the `≤ q² ≤ n⁴` terms by `‖(1 - G) v‖² ≤ 8 (1/4)^(a + 1)`
  (`fixedTailC_le_one`, `normSq_one_sub_freshCP_fixedPsi_le`), giving `≤ 16 n⁴ (1/4)^(a + 1) ≤ 1`.
* `fixed_total_normSq_le`: by `normSq_Γ_mulVec` (`s ≠ t'` via `ne_of_mem_slotSet_ne`), drop the
  commuting projection `bellAt .ref (Ireg t') ≤ 1`, commute `op1 .ref D₀` past `Qs s * Pst s t'`,
  use `(op1 .ref D₀)ᴴ * op1 .ref D₀ ≤ 1` (from `‖D₀‖ ≤ 1`), and apply `sum_normSq_dropped_ref_le`.

Private helpers go in the namespace `Indefinite.LApp.LAppFixedWeightsAux`.
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp
noncomputable section

/-! ### Fixed-error ordered-mass constants and `FixedMiddleReady` bridges -/

section Constants

/-- Lower-bound constant `fixedMassC fp = Δ² ρ⁶ / (64 h₀⁴)` of `[X2b]` (fixed-error estimates,
TD-35): `(Δ ρ³ / (2 h₀²))² / (4 · 4) = Δ² ρ⁶ / (64 h₀⁴)`. -/
def fixedMassC (fp : FixedParams) : ℝ :=
  fp.Δ ^ 2 * fp.ρ ^ 6 / (64 * fp.h0 ^ 4)

/-- Maximum query-budget coefficient `fixedMaxC fp = fixedMassC fp / 12 = Δ² ρ⁶ / (768 h₀⁴)`
above which `[X3]` (`≤ 12 q / N`) contradicts `[X2b]` (`≥ fixedMassC fp`). -/
def fixedMaxC (fp : FixedParams) : ℝ :=
  fixedMassC fp / 12

theorem fixedMassC_pos (fp : FixedParams) : 0 < fixedMassC fp := by
  unfold fixedMassC
  have := fp.Δ_pos; have := fp.ρ_pos; have := fp.h0_pos
  positivity

theorem fixedMaxC_pos (fp : FixedParams) : 0 < fixedMaxC fp :=
  div_pos (fixedMassC_pos fp) (by norm_num)

theorem fixedMaxC_eq (fp : FixedParams) :
    fixedMaxC fp = fp.Δ ^ 2 * fp.ρ ^ 6 / (768 * fp.h0 ^ 4) := by
  unfold fixedMaxC fixedMassC
  ring

theorem fixedMassC_eq_overlap_sq_div_16 (fp : FixedParams) :
    (fp.Δ * fp.ρ ^ 3 / (2 * fp.h0 ^ 2)) ^ 2 / (4 * 4) = fixedMassC fp := by
  unfold fixedMassC
  have h : fp.h0 ≠ 0 := fp.h0_pos.ne'
  field_simp [h]
  ring

theorem fixedBeta_le_eighth (fp : FixedParams) : fixedBeta fp ≤ 1 / 8 := by
  have hC : 1 ≤ fixedSeqConst fp := one_le_fixedSeqConst fp
  have hΔ : fp.Δ < 1 := fp.Δ_lt_one
  unfold fixedBeta
  have hden : (16 : ℝ) ≤ 16 * fixedSeqConst fp ^ 2 := by nlinarith
  have hlt : fp.Δ / (16 * fixedSeqConst fp ^ 2) < 1 / 16 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  linarith

/-- `FixedMiddleReady fp (fixedBeta fp) k` already forces the atypical fresh-sector term
`16 n⁴ (1/4)^(a + 1)` to be at most `1` (in fact `≤ fixedAtypTail ≤ Δ / 16`). -/
theorem fixedTail_of_ready (fp : FixedParams) {k : ℕ}
    (hready : FixedMiddleReady fp (fixedBeta fp) k) :
    16 * ((2 : ℝ) ^ k) ^ 4 * (1 / 4 : ℝ) ^ (fixedSectorBound (fixedBeta fp) k + 1) ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hn4_8 : ((2 : ℝ) ^ k) ^ 4 ≤ ((2 : ℝ) ^ k) ^ 8 :=
    pow_le_pow_right₀ hn1 (by norm_num)
  have hbase : 2 * ((2 : ℝ) ^ k) ^ 2 ≤ fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2 :=
    mul_le_mul_of_nonneg_right (two_le_fixedAtypBase fp) (by positivity)
  have hbase1 : (1 : ℝ) ≤ fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2 := by
    have : (1 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := by nlinarith
    linarith
  have hpowL : 16 * ((2 : ℝ) ^ k) ^ 8 ≤ (fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2) ^ fixedDepth k := by
    calc 16 * ((2 : ℝ) ^ k) ^ 8
        = (2 * ((2 : ℝ) ^ k) ^ 2) ^ 4 := by ring
      _ ≤ (fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) hbase 4
      _ ≤ (fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2) ^ fixedDepth k :=
          pow_le_pow_right₀ hbase1 (four_le_fixedDepth k)
  have hcoeff : (1 : ℝ) ≤ 12 / fp.ρ + 3 * ((2 : ℝ) ^ k) ^ 6 := by
    have hρ : 0 < 12 / fp.ρ := div_pos (by norm_num) fp.ρ_pos
    have hn6 : (1 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 6 := one_le_pow₀ hn1
    linarith
  have hq : (1 / 4 : ℝ) ^ (fixedSectorBound (fixedBeta fp) k + 1) ≤
      (1 / 2 : ℝ) ^ (fixedSectorBound (fixedBeta fp) k + 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hle_tail :
      16 * ((2 : ℝ) ^ k) ^ 4 * (1 / 4 : ℝ) ^ (fixedSectorBound (fixedBeta fp) k + 1) ≤
        fixedAtypTail fp (fixedBeta fp) k (fixedDepth k) := by
    unfold fixedAtypTail
    refine mul_le_mul ?_ hq (by positivity) (by positivity)
    calc 16 * ((2 : ℝ) ^ k) ^ 4
        ≤ 1 * (16 * ((2 : ℝ) ^ k) ^ 8) := by linarith
      _ ≤ (12 / fp.ρ + 3 * ((2 : ℝ) ^ k) ^ 6) *
            (fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2) ^ fixedDepth k :=
          mul_le_mul hcoeff hpowL (by positivity) (by positivity)
  linarith [hready.2.2.2.2, fp.Δ_lt_one]

end Constants

/-! ### `lam = 0` simplifications of `Rs`, `RsEnv`, `Est`, `EstEnv` -/

section LamZero

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem Rs_zero (π : Bool) (s : Fin P.L) : Rs P k κ π 0 s = 1 := by
  simp [Rs, weightRAt, bellResolventAt, TC.Regs.ptAt_one]

theorem RsEnv_zero (π : Bool) (s : Fin P.L) : RsEnv P k κ π 0 s = 1 := by
  simp [RsEnv, weightRAt, bellResolventAt, TC.Regs.ptAt_one]

theorem Est_zero (π : Bool) (E₀ : CMatrix (TC.Dat k)) (s t : Fin P.L) :
    Est P k κ π 0 E₀ s t =
      ((psiRegs P k κ).op1 (Oreg t) E₀)ᴴ * Pst P k κ s t * (psiRegs P k κ).op1 (Oreg t) E₀ := by
  simp [Est, weightEAt, Pst, weightPAt, weightRAt, bellResolventAt, TC.Regs.ptAt_one]

theorem EstEnv_zero (π : Bool) (E₀ : CMatrix (TC.Dat k)) (s t : Fin P.L) :
    EstEnv P k κ π 0 E₀ s t =
      ((refEnvRegs P.L k κ).op1 (Oreg t) E₀)ᴴ * PstEnv P k κ s t *
        (refEnvRegs P.L k κ).op1 (Oreg t) E₀ := by
  simp [EstEnv, weightEAt, PstEnv, weightPAt, weightRAt, bellResolventAt, TC.Regs.ptAt_one]

end LamZero

/-! ### Fresh-half outward Bell bra `braIO` and two-fresh-halves norm bounds (`≤ 4`) -/

section BraIO

namespace LAppFixedWeightsAux

private theorem env_eq_update_iff {L : ℕ} {α : Type*} [DecidableEq α] {s : Fin L}
    {env env' : Fin L → Option α} {x : α} (hs : env' s = none) :
    (Function.update env s none = env' ∧ env s = some x) ↔
      env = Function.update env' s (some x) := by
  constructor
  · rintro ⟨hupd, hx⟩
    funext j
    by_cases hj : j = s
    · subst hj; simp [hx]
    · have := congrFun hupd j; simpa [Function.update_of_ne hj] using this
  · rintro rfl
    refine ⟨?_, Function.update_self _ _ _⟩
    rw [Function.update_idem]
    funext j
    by_cases hj : j = s
    · subst hj; simp [hs]
    · simp [Function.update_of_ne hj]

private theorem slotLab_tagP_inj {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type}
    (j : Fin P.L) {i₁ u₁ i₂ u₂ : TC.Dat k}
    (h : slotLab (κ := κ) P j (.tagP i₁ u₁) = slotLab P j (.tagP i₂ u₂)) :
    i₁ = i₂ ∧ u₁ = u₂ := by
  cases hpat : P.pattern j <;> simp [slotLab, hpat] at h <;> exact h

private theorem star_inv_sqrt_mul_self {x : ℝ} (hx : 0 ≤ x) :
    star (Real.sqrt x : ℂ)⁻¹ * (Real.sqrt x : ℂ)⁻¹ = (x : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hx]

private theorem norm_add_sq_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private theorem re_dotProduct_star_self {α : Type*} [Fintype α] (v : α → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i : α, ‖v i‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add, Complex.sq_norm, Complex.normSq_apply]

private theorem re_quad_nonneg {α : Type*} [Fintype α] {A : CMatrix α} (hA : A.PosSemidef)
    (v : α → ℂ) : 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re :=
  (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v)).1

private theorem re_quad_mono {α : Type*} [Fintype α] [DecidableEq α] {A B : CMatrix α}
    (h : A ≤ B) (v : α → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).re ≤ (star v ⬝ᵥ (B *ᵥ v)).re := by
  have hnn := re_quad_nonneg (Matrix.le_iff.mp h) v
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hnn
  linarith

private theorem re_quad_conj {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix β α ℂ) (M : CMatrix β) (v : α → ℂ) :
    star v ⬝ᵥ ((Aᴴ * M * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (M *ᵥ (A *ᵥ v)) :=
  calc star v ⬝ᵥ ((Aᴴ * M * A) *ᵥ v)
      = (star v ᵥ* (Aᴴ * M * A)) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
    _ = (((star v ᵥ* Aᴴ) ᵥ* M) ᵥ* A) ⬝ᵥ v := by
        rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc]
    _ = ((star v ᵥ* Aᴴ) ᵥ* M) ⬝ᵥ (A *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = (star v ᵥ* Aᴴ) ⬝ᵥ (M *ᵥ (A *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = star (A *ᵥ v) ⬝ᵥ (M *ᵥ (A *ᵥ v)) := by rw [Matrix.star_mulVec]

private theorem normSq_mulVec_eq_re_quad {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix β α ℂ) (v : α → ℂ) :
    ∑ i : β, ‖(A *ᵥ v) i‖ ^ 2 = (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)).re := by
  rw [← re_dotProduct_star_self]
  congr 1
  have h := re_quad_conj A (1 : CMatrix β) v
  simpa only [Matrix.mul_one, Matrix.one_mulVec] using h.symm

private theorem normSq_hermIdem_mulVec_le {α : Type*} [Fintype α] [DecidableEq α]
    {G : CMatrix α} (hGh : G.IsHermitian) (hGp : G * G = G) (v : α → ℂ) :
    ∑ i : α, ‖(G *ᵥ v) i‖ ^ 2 ≤ ∑ i : α, ‖v i‖ ^ 2 := by
  rw [normSq_mulVec_eq_re_quad, hGh.eq, hGp, ← re_dotProduct_star_self]
  simpa only [Matrix.one_mulVec] using re_quad_mono (TC.isProj_le_one hGh hGp) v

private theorem nullProj_eq_of_isHermitian_idem {α : Type*} [Fintype α] [DecidableEq α]
    {A Q : CMatrix α} (hA : A.IsHermitian) (hQh : Q.IsHermitian) (hQp : Q * Q = Q)
    (hiff : ∀ v : α → ℂ, Q *ᵥ v = v ↔ A *ᵥ v = 0) : Q = nullProj A := by
  have h1 : Q * nullProj A = nullProj A := by
    ext i j
    have hv := (hiff (nullProj A *ᵥ Pi.single j 1)).mpr (by
      rw [Matrix.mulVec_mulVec]
      have hAn : A * nullProj A = 0 := by
        have h := congrArg Matrix.conjTranspose (nullProj_mul A)
        simpa [Matrix.conjTranspose_mul, hA.eq, (nullProj_isHermitian A).eq] using h
      rw [hAn, Matrix.zero_mulVec])
    simpa [Matrix.mulVec_mulVec, Matrix.mul_apply] using congrFun hv i
  have h2 : nullProj A * Q = Q := by
    ext i j
    have hv := (nullProj_mulVec_eq_self_iff hA (Q *ᵥ Pi.single j 1)).mpr (
      (hiff (Q *ᵥ Pi.single j 1)).mp (by rw [Matrix.mulVec_mulVec, hQp]))
    simpa [Matrix.mulVec_mulVec, Matrix.mul_apply] using congrFun hv i
  have h3 : Q * nullProj A = Q := by
    have h := congrArg Matrix.conjTranspose h2
    simpa [Matrix.conjTranspose_mul, hQh.eq, (nullProj_isHermitian A).eq] using h
  exact h3.symm.trans h1

private theorem nullProj_mul_eq_of_mul_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : CMatrix α} {B : CMatrix β} {X : Matrix α β ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A * X = X * B) :
    nullProj A * X = X * nullProj B := by
  have h1 : (1 - nullProj A) * X * nullProj B = 0 := by
    ext i j
    have hBn : B * nullProj B = 0 := by
      have hh := congrArg Matrix.conjTranspose (nullProj_mul B)
      simpa [Matrix.conjTranspose_mul, hB.eq, (nullProj_isHermitian B).eq] using hh
    have hker : A *ᵥ ((X * nullProj B) *ᵥ Pi.single j 1) = 0 := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h, Matrix.mul_assoc, hBn, Matrix.mul_zero,
        Matrix.zero_mulVec]
    have hfix := (nullProj_mulVec_eq_self_iff hA _).mpr hker
    have hz : ((1 - nullProj A) * X * nullProj B) *ᵥ Pi.single j 1 = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hfix,
        sub_self]
    simpa [Matrix.mulVec_single] using congrFun hz i
  have h2 : nullProj A * X * (1 - nullProj B) = 0 := by
    have h' : B * Xᴴ = Xᴴ * A := by
      have hh := congrArg Matrix.conjTranspose h
      simpa [Matrix.conjTranspose_mul, hA.eq, hB.eq] using hh.symm
    have h1' : (1 - nullProj B) * Xᴴ * nullProj A = 0 := by
      ext i j
      have hAn : A * nullProj A = 0 := by
        have hh := congrArg Matrix.conjTranspose (nullProj_mul A)
        simpa [Matrix.conjTranspose_mul, hA.eq, (nullProj_isHermitian A).eq] using hh
      have hker : B *ᵥ ((Xᴴ * nullProj A) *ᵥ Pi.single j 1) = 0 := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h', Matrix.mul_assoc, hAn, Matrix.mul_zero,
          Matrix.zero_mulVec]
      have hfix := (nullProj_mulVec_eq_self_iff hB _).mpr hker
      have hz : ((1 - nullProj B) * Xᴴ * nullProj A) *ᵥ Pi.single j 1 = 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hfix,
          sub_self]
      simpa [Matrix.mulVec_single] using congrFun hz i
    have hh := congrArg Matrix.conjTranspose h1'
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (nullProj_isHermitian A).eq, (nullProj_isHermitian B).eq, Matrix.mul_assoc] using hh
  have ha : nullProj A * X = nullProj A * X * nullProj B := by
    have := sub_eq_zero.mp (by simpa [Matrix.mul_sub] using h2)
    exact this
  have hb : X * nullProj B = nullProj A * X * nullProj B := by
    have := sub_eq_zero.mp (by simpa [Matrix.sub_mul] using h1)
    exact this
  exact ha.trans hb.symm

private theorem one_kron_mulVec_apply {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (M : CMatrix β) (v : α × β → ℂ) (a : α) (b : β) :
    (((1 : CMatrix α) ⊗ₖ M) *ᵥ v) (a, b) = (M *ᵥ fun b' => v (a, b')) b := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [Matrix.kroneckerMap_apply, Matrix.mulVec, dotProduct]
  · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by
      simp [Matrix.kroneckerMap_apply, ha'.symm]
  · intro h; exact absurd (Finset.mem_univ a) h

private theorem nullProj_one_kron {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : CMatrix β} (hA : A.IsHermitian) :
    nullProj ((1 : CMatrix α) ⊗ₖ A) = (1 : CMatrix α) ⊗ₖ nullProj A := by
  have hLA : ((1 : CMatrix α) ⊗ₖ A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hA.eq]
  have hQh : ((1 : CMatrix α) ⊗ₖ nullProj A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (nullProj_isHermitian A).eq]
  have hQp : ((1 : CMatrix α) ⊗ₖ nullProj A) * ((1 : CMatrix α) ⊗ₖ nullProj A) =
      (1 : CMatrix α) ⊗ₖ nullProj A := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, nullProj_mul_self]
  refine (nullProj_eq_of_isHermitian_idem hLA hQh hQp fun v => ?_).symm
  constructor
  · intro hv; funext ⟨a, b⟩
    have ha : nullProj A *ᵥ (fun b' => v (a, b')) = fun b' => v (a, b') := by
      funext b'
      have := congrFun hv (a, b')
      rwa [one_kron_mulVec_apply] at this
    rw [one_kron_mulVec_apply, (nullProj_mulVec_eq_self_iff hA _).mp ha]; rfl
  · intro hv; funext ⟨a, b⟩
    have ha : A *ᵥ (fun b' => v (a, b')) = 0 := by
      funext b'
      have := congrFun hv (a, b')
      rwa [one_kron_mulVec_apply] at this
    rw [one_kron_mulVec_apply, (nullProj_mulVec_eq_self_iff hA _).mpr ha]

private theorem liftEnv_isHermitian {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    {G : CMatrix (LowEnv P k κ)} (hG : G.IsHermitian) :
    (liftEnv P k κ G).IsHermitian := by
  ext ω' ω
  simp only [Matrix.conjTranspose_apply, liftEnv, Matrix.of_apply]
  by_cases h : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
  · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h]
    exact congrFun (congrFun hG.eq ω'.2.2) ω.2.2
  · have h' : ¬ (ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1) := fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
    simp [h, h']

private theorem liftEnv_mulVec_apply {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (M : CMatrix (LowEnv P k κ)) (v : PsiCfg P k κ → ℂ)
    (a : (TC.Dat k × Fin 2) × P.Junk) (r : LC.Ref k) (e : LowEnv P k κ) :
    (liftEnv P k κ M *ᵥ v) (a, r, e) = (M *ᵥ fun e' => v (a, r, e')) e := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
    · simp [liftEnv, Matrix.mulVec, dotProduct]
    · intro r' _ hr'; refine Finset.sum_eq_zero fun _ _ => by simp [liftEnv, hr'.symm]
    · intro h; exact absurd (Finset.mem_univ r) h
  · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by simp [liftEnv, ha'.symm]
  · intro h; exact absurd (Finset.mem_univ a) h

private theorem nullProj_liftEnv {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {A : CMatrix (LowEnv P k κ)} (hA : A.IsHermitian) :
    nullProj (liftEnv P k κ A) = liftEnv P k κ (nullProj A) := by
  have hLA : (liftEnv P k κ A).IsHermitian := liftEnv_isHermitian P hA
  have hQh : (liftEnv P k κ (nullProj A)).IsHermitian :=
    liftEnv_isHermitian P (nullProj_isHermitian A)
  have hQp : liftEnv P k κ (nullProj A) * liftEnv P k κ (nullProj A) =
      liftEnv P k κ (nullProj A) := by
    rw [← liftEnv_mul, nullProj_mul_self]
  refine (nullProj_eq_of_isHermitian_idem hLA hQh hQp fun v => ?_).symm
  constructor
  · intro hv; funext ⟨a, r, e⟩
    have ha : nullProj A *ᵥ (fun e' => v (a, r, e')) = fun e' => v (a, r, e') := by
      funext e'
      have := congrFun hv (a, r, e')
      rwa [liftEnv_mulVec_apply] at this
    rw [liftEnv_mulVec_apply, (nullProj_mulVec_eq_self_iff hA _).mp ha]; rfl
  · intro hv; funext ⟨a, r, e⟩
    have ha : A *ᵥ (fun e' => v (a, r, e')) = 0 := by
      funext e'
      have := congrFun hv (a, r, e')
      rwa [liftEnv_mulVec_apply] at this
    rw [liftEnv_mulVec_apply, (nullProj_mulVec_eq_self_iff hA _).mpr ha]

private theorem envFreshP_lens_get_tagP {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (j : Fin P.L) (i u : TC.Dat k) (e : LowEnv P k κ)
    (he : e j = some (slotLab P j (.tagP i u))) :
    ((envFreshSites P k κ false).lens j).get e = some u := by
  cases hpat : P.pattern j <;>
    simp [envFreshSites, TC.Lens.pi, TC.Lens.option, slotTagLens, TC.Lens.sum, TC.Lens.empty,
      tagPOutLens, slotLab, hpat, he]

private theorem envFreshP_lens_set_tagP {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (j : Fin P.L) (i u u' : TC.Dat k) (e : LowEnv P k κ)
    (he : e j = some (slotLab P j (.tagP i u))) :
    ((envFreshSites P k κ false).lens j).set e u' =
      Function.update e j (some (slotLab P j (.tagP i u'))) := by
  cases hpat : P.pattern j <;>
    simp [envFreshSites, TC.Lens.pi, TC.Lens.option, slotTagLens, TC.Lens.sum, TC.Lens.empty,
      tagPOutLens, slotLab, hpat, he]

private theorem envFreshP_preserves_tagP {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (j : Fin P.L) (e : LowEnv P k κ) (v : TC.Dat k) (i : Fin P.L) :
    isSlotTagP P i ((((envFreshSites P k κ false).lens j).set e v) i) = isSlotTagP P i (e i) := by
  by_cases hij : i = j
  · subst hij
    change isSlotTagP P i (Function.update e i
      ((slotTagLens P tagPOutLens i).option.set (e i) v) i) = isSlotTagP P i (e i)
    rw [Function.update_self]
    cases hpat : P.pattern i <;> cases he : e i with
    | none => rfl
    | some l =>
      cases l with
      | inl l₁ => cases l₁ <;>
          simp [TC.Lens.option, slotTagLens, TC.Lens.sum, TC.Lens.empty, tagPOutLens,
            isSlotTagP, isTagPLab, hpat]
      | inr l₂ => cases l₂ <;>
          simp [TC.Lens.option, slotTagLens, TC.Lens.sum, TC.Lens.empty, tagPOutLens,
            isSlotTagP, isTagPLab, hpat]
  · simp [envFreshSites, TC.Lens.pi, Function.update_of_ne hij]

private theorem envSites_sectorProj_preserves_tag {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {V : Type} [Fintype V] [DecidableEq V]
    (F : SiteFamily (LowEnv P k κ) (Fin P.L) V)
    (tag : Fin P.L → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ) → Bool)
    (hpres : ∀ (j : Fin P.L) (e : LowEnv P k κ) (v : V),
      ∀ i : Fin P.L, tag i (((F.lens j).set e v) i) = tag i (e i))
    (sites : Finset (Fin P.L)) (a : ℕ) (U : Finset (Fin P.L)) :
    let d : LowEnv P k κ → Prop := fun e => ∀ j ∈ sites, tag j (e j) = true ↔ j ∈ U
    let _ : DecidablePred d := inferInstance
    Commute (F.sectorProj false a sites) (Matrix.diagonal fun e => if d e then (1 : ℂ) else 0) := by
  intro d _
  have hwrite : ∀ (T : Finset (Fin P.L)) (g : T → V) (e : LowEnv P k κ) (i : Fin P.L),
      tag i ((F.writeOn T g e) i) = tag i (e i) := by
    intro T g e i
    unfold SiteFamily.writeOn
    suffices h : ∀ (l : List T),
        tag i ((l.foldr (fun (q : T) e' => (F.lens q.1).set e' (g q)) e) i) = tag i (e i) from
      h T.attach.toList
    intro l
    induction l with
    | nil => rfl
    | cons q tl ih => simp only [List.foldr_cons]; rw [hpres, ih]
  have hN : Commute (F.Nsym false (a + 1) sites)
      (Matrix.diagonal fun e => if d e then (1 : ℂ) else 0) := by
    change F.Nsym false (a + 1) sites * _ = _ * F.Nsym false (a + 1) sites
    ext e₁ e₂
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hde : d e₁ ↔ d e₂
    · by_cases h1 : d e₁
      · rw [if_pos h1, if_pos (hde.mp h1), mul_one, one_mul]
      · rw [if_neg h1, if_neg (mt hde.mpr h1), mul_zero, zero_mul]
    · suffices h0 : F.Nsym false (a + 1) sites e₁ e₂ = 0 by simp [h0]
      rw [SiteFamily.Nsym_def, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun T _ => ?_
      rw [SiteFamily.symProjAt, TC.Lens.op_apply]
      cases hlk : (F.lensOn T).link e₁ e₂ with
      | none => rfl
      | some p =>
        obtain ⟨_, hset⟩ := (TC.Lens.link_eq_some_iff (F.lensOn_lawful T)).mp hlk
        have htag : ∀ i : Fin P.L, tag i (e₂ i) = tag i (e₁ i) := by
          intro i
          rw [← hset, SiteFamily.lensOn]
          dsimp only
          split_ifs
          · exact hwrite T p.2 e₁ i
          · rfl
        exact absurd (forall_congr' fun j => imp_congr_right fun _ => by rw [htag j]) hde
  exact nullProj_commute hN

private theorem envFreshP_symProjAt_of_not_mem {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (T : Finset (Fin P.L)) {s : Fin P.L} (hs : s ∉ T) (e₁ e₂ : LowEnv P k κ) :
    let F := envFreshSites P k κ false
    (e₁ s ≠ e₂ s → F.symProjAt false T e₁ e₂ = 0) ∧
    (e₁ s = e₂ s → ∀ o, F.symProjAt false T (Function.update e₁ s o) (Function.update e₂ s o) =
      F.symProjAt false T e₁ e₂) := by
  intro F
  have hwrite_at : ∀ (g : T → TC.Dat k) (e : LowEnv P k κ), (F.writeOn T g e) s = e s := by
    intro g e
    unfold SiteFamily.writeOn
    suffices h : ∀ (l : List T),
        (l.foldr (fun (q : T) e' => (F.lens q.1).set e' (g q)) e) s = e s from
      h T.attach.toList
    intro l
    induction l with
    | nil => rfl
    | cons q tl ih =>
      simp only [List.foldr_cons]
      have hne : s ≠ q.1 := fun h => hs (h ▸ q.2)
      simp only [F, envFreshSites, TC.Lens.pi, Function.update_of_ne hne]
      exact ih
  have hwrite_upd : ∀ (g : T → TC.Dat k) (e : LowEnv P k κ) (o),
      F.writeOn T g (Function.update e s o) = Function.update (F.writeOn T g e) s o := by
    intro g e o
    unfold SiteFamily.writeOn
    suffices h : ∀ (l : List T),
        l.foldr (fun (q : T) e' => (F.lens q.1).set e' (g q)) (Function.update e s o) =
          Function.update (l.foldr (fun (q : T) e' => (F.lens q.1).set e' (g q)) e) s o from
      h T.attach.toList
    intro l
    induction l with
    | nil => rfl
    | cons q tl ih =>
      simp only [List.foldr_cons, ih]
      have hne : q.1 ≠ s := fun h => hs (h ▸ q.2)
      funext j
      by_cases hjq : j = q.1
      · subst hjq
        simp [F, envFreshSites, TC.Lens.pi, Function.update_of_ne hne]
      · by_cases hjs : j = s
        · subst hjs
          simp [F, envFreshSites, TC.Lens.pi, Function.update_of_ne hne.symm]
        · simp [F, envFreshSites, TC.Lens.pi, Function.update_of_ne hjq, Function.update_of_ne hjs]
  constructor
  · intro hne
    rw [SiteFamily.symProjAt, TC.Lens.op_apply]
    cases hlk : (F.lensOn T).link e₁ e₂ with
    | none => rfl
    | some p =>
      obtain ⟨_, hset⟩ := (TC.Lens.link_eq_some_iff (F.lensOn_lawful T)).mp hlk
      have heq : e₂ s = e₁ s := by
        rw [← hset, SiteFamily.lensOn]
        dsimp only
        split_ifs
        · exact hwrite_at p.2 e₁
        · rfl
      exact absurd heq.symm hne
  · intro heq o
    have hget_upd : ∀ (e : LowEnv P k κ),
        (F.lensOn T).get (Function.update e s o) = (F.lensOn T).get e := by
      intro e
      have hi : ∀ i : T, (F.lens i.1).get (Function.update e s o) = (F.lens i.1).get e := by
        intro i
        have hne : i.1 ≠ s := fun h => hs (h ▸ i.2)
        simp [F, envFreshSites, TC.Lens.pi, Function.update_of_ne hne]
      have hiff : (∀ a ∈ T, ((F.lens a).get (Function.update e s o)).isSome = true) ↔
          (∀ a ∈ T, ((F.lens a).get e).isSome = true) :=
        forall₂_congr fun a ha => by rw [hi ⟨a, ha⟩]
      simp only [SiteFamily.lensOn, hi]
    have hset_upd : ∀ (e : LowEnv P k κ) (g : T → TC.Dat k),
        (F.lensOn T).set (Function.update e s o) g =
          Function.update ((F.lensOn T).set e g) s o := by
      intro e g
      have hi : ∀ i : T, (F.lens i.1).get (Function.update e s o) = (F.lens i.1).get e := by
        intro i
        have hne : i.1 ≠ s := fun h => hs (h ▸ i.2)
        simp [F, envFreshSites, TC.Lens.pi, Function.update_of_ne hne]
      simp only [SiteFamily.lensOn, hi]
      split_ifs
      · exact hwrite_upd g e o
      · rfl
    have hlink : (F.lensOn T).link (Function.update e₁ s o) (Function.update e₂ s o) =
        (F.lensOn T).link e₁ e₂ := by
      simp only [TC.Lens.link, hget_upd]
      cases h1 : (F.lensOn T).get e₁ <;> cases h2 : (F.lensOn T).get e₂ <;> try rfl
      rename_i a b
      refine if_congr ?_ rfl rfl
      constructor
      · intro h
        rw [hset_upd] at h
        have h1s : ((F.lensOn T).set e₁ b) s = e₁ s := by
          simp only [SiteFamily.lensOn]
          split_ifs
          · exact hwrite_at b e₁
          · rfl
        funext j
        by_cases hjs : j = s
        · subst hjs; exact h1s.trans heq
        · have := congrFun h j; simpa [Function.update_of_ne hjs] using this
      · intro h; rw [hset_upd, h]
    simp only [SiteFamily.symProjAt, TC.Lens.op_apply, hlink]

private theorem symProjAt_pullback_of_embed {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {V : Type} [Fintype V] [DecidableEq V] {E : Type} [Fintype E] [DecidableEq E]
    (F : SiteFamily (LowEnv P k κ) (Fin P.L) V)
    (U : Finset (Fin P.L)) (mkEnv : (U → V) → E → LowEnv P k κ)
    (hget : ∀ f e (j : U), (F.lens j.1).get (mkEnv f e) = some (f j))
    (hset : ∀ f e (j : U) (v : V), (F.lens j.1).set (mkEnv f e) v = mkEnv (Function.update f j v) e)
    (hfull_get_inj : ∀ f₁ f₂ e, mkEnv f₁ e = mkEnv f₂ e → f₁ = f₂)
    (T : Finset U) (p : FullIdx U V) (e : E) (w : LowEnv P k κ → ℂ) :
    let T' : Finset (Fin P.L) := T.map ⟨Subtype.val, Subtype.val_injective⟩
    ((fullSitesE U V E).symProjAt false T *ᵥ
        fun q : FullIdx U V × E => w (mkEnv q.1.2 q.2)) (p, e) =
      (F.symProjAt false T' *ᵥ w) (mkEnv p.2 e) := by
  intro T'
  have hmemU : ∀ i : T', i.1 ∈ U := fun i => by
    obtain ⟨u, _, hu⟩ := Finset.mem_map.mp i.2; exact hu ▸ u.2
  have hmemT : ∀ i : T', (⟨i.1, hmemU i⟩ : U) ∈ T := fun i => by
    obtain ⟨u, huT, hu⟩ := Finset.mem_map.mp i.2
    have : (⟨i.1, hmemU i⟩ : U) = u := Subtype.ext hu.symm
    exact this ▸ huT
  let eTT' : T ≃ T' :=
    { toFun := fun q => ⟨q.1.1, Finset.mem_map.mpr ⟨q.1, q.2, rfl⟩⟩
      invFun := fun i => ⟨⟨i.1, hmemU i⟩, hmemT i⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hfold_mk : ∀ (l : List T') (g' : T' → V) (f₀ : U → V), l.Nodup →
      l.foldr (fun (i : T') env => (F.lens i.1).set env (g' i)) (mkEnv f₀ e) =
        mkEnv (fun j : U => if hj : ∃ i ∈ l, i.1 = j.1 then g' hj.choose else f₀ j) e := by
    intro l g' f₀ hnd
    induction l with
    | nil => simp
    | cons i tl ih =>
      obtain ⟨hi, htl⟩ := List.nodup_cons.mp hnd
      simp only [List.foldr_cons, ih htl]
      rw [show (F.lens i.1).set _ (g' i) =
          (F.lens (⟨i.1, hmemU i⟩ : U).1).set _ (g' i) from rfl, hset]
      congr 1; funext j
      by_cases hji : j = ⟨i.1, hmemU i⟩
      · subst hji
        have hex : ∃ r ∈ i :: tl, r.1 = i.1 := ⟨i, List.mem_cons_self, rfl⟩
        rw [Function.update_self, dif_pos hex]
        obtain ⟨hr, hreq⟩ := hex.choose_spec
        have : hex.choose = i := by
          rcases List.mem_cons.mp hr with h1 | h1
          · exact h1
          · exact absurd ((Subtype.ext hreq.symm : i = hex.choose) ▸ h1) hi
        rw [this]
      · have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
        rw [Function.update_of_ne hji]
        by_cases h2 : ∃ r ∈ tl, r.1 = j.1
        · have h1 : ∃ r ∈ i :: tl, r.1 = j.1 :=
            ⟨h2.choose, List.mem_cons_of_mem _ h2.choose_spec.1, h2.choose_spec.2⟩
          rw [dif_pos h2, dif_pos h1]
          congr 1
          rcases List.mem_cons.mp h1.choose_spec.1 with ha | ha
          · exact absurd (by rw [← h1.choose_spec.2, ha]) hne
          · exact Subtype.ext (h2.choose_spec.2.trans h1.choose_spec.2.symm)
        · rw [dif_neg h2, dif_neg]
          rintro ⟨r, hr, hreq⟩
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact hne hreq
          · exact h2 ⟨r, hr', hreq⟩
  have hwrite_F : ∀ (f₀ : U → V) (g' : T' → V),
      F.writeOn T' g' (mkEnv f₀ e) =
        mkEnv (fun j : U => if hj : j ∈ T then g' (eTT' ⟨j, hj⟩) else f₀ j) e := by
    intro f₀ g'
    unfold SiteFamily.writeOn
    rw [hfold_mk T'.attach.toList g' f₀ (Finset.nodup_toList _)]
    congr 1; funext j
    by_cases hj : j ∈ T
    · have hex : ∃ i ∈ T'.attach.toList, i.1 = j.1 :=
        ⟨eTT' ⟨j, hj⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
      rw [dif_pos hex, dif_pos hj]
      congr 1
      exact Subtype.ext hex.choose_spec.2
    · rw [dif_neg hj, dif_neg]
      rintro ⟨i, _, hi⟩
      exact hj ((show (⟨i.1, hmemU i⟩ : U) = j from Subtype.ext hi) ▸ hmemT i)
  have hfold_full : ∀ (l : List T) (g : T → V) (f₀ : U → V), l.Nodup →
      l.foldr (fun (q : T) x => ((fullSitesE U V E).lens q.1).set x (g q)) ((p.1, f₀), e) =
        ((p.1, fun j : U => if hj : ∃ q ∈ l, q.1 = j then g hj.choose else f₀ j), e) := by
    intro l g f₀ hnd
    induction l with
    | nil => simp
    | cons q tl ih =>
      obtain ⟨hq, htl⟩ := List.nodup_cons.mp hnd
      simp only [List.foldr_cons, ih htl]
      have hupd : ((fullSitesE U V E).lens q.1).set
          ((p.1, fun j : U => if hj : ∃ r ∈ tl, r.1 = j then g hj.choose else f₀ j), e) (g q) =
          ((p.1, Function.update
            (fun j : U => if hj : ∃ r ∈ tl, r.1 = j then g hj.choose else f₀ j) q.1 (g q)), e) := rfl
      rw [hupd]
      congr 1; congr 1; funext j
      by_cases hjq : j = q.1
      · subst hjq
        have hex : ∃ r ∈ q :: tl, r.1 = q.1 := ⟨q, List.mem_cons_self, rfl⟩
        rw [Function.update_self, dif_pos hex]
        obtain ⟨hr, hreq⟩ := hex.choose_spec
        have : hex.choose = q := by
          rcases List.mem_cons.mp hr with h1 | h1
          · exact h1
          · exact absurd ((Subtype.ext hreq.symm : q = hex.choose) ▸ h1) hq
        rw [this]
      · rw [Function.update_of_ne hjq]
        by_cases h2 : ∃ r ∈ tl, r.1 = j
        · have h1 : ∃ r ∈ q :: tl, r.1 = j :=
            ⟨h2.choose, List.mem_cons_of_mem _ h2.choose_spec.1, h2.choose_spec.2⟩
          rw [dif_pos h2, dif_pos h1]
          congr 1
          rcases List.mem_cons.mp h1.choose_spec.1 with ha | ha
          · exact absurd (by rw [← h1.choose_spec.2, ha]) hjq
          · exact Subtype.ext (h2.choose_spec.2.trans h1.choose_spec.2.symm)
        · rw [dif_neg h2, dif_neg]
          rintro ⟨r, hr, hreq⟩
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact hjq hreq.symm
          · exact h2 ⟨r, hr', hreq⟩
  have hwrite_full : ∀ (g : T → V),
      (fullSitesE U V E).writeOn T g (p, e) =
        ((p.1, fun j : U => if hj : j ∈ T then g ⟨j, hj⟩ else p.2 j), e) := by
    intro g
    unfold SiteFamily.writeOn
    rw [hfold_full T.attach.toList g p.2 (Finset.nodup_toList _)]
    congr 1; congr 1; funext j
    by_cases hj : j ∈ T
    · have hex : ∃ q ∈ T.attach.toList, q.1 = j :=
        ⟨⟨j, hj⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
      rw [dif_pos hex, dif_pos hj]
      congr 1
      exact Subtype.ext hex.choose_spec.2
    · rw [dif_neg hj, dif_neg]
      rintro ⟨q, _, rfl⟩; exact hj q.2
  have hget_full_T : ((fullSitesE U V E).lensOn T).get (p, e) = some (fun q : T => p.2 q.1) := by
    have hall : ∀ i : T, (((fullSitesE U V E).lens i.1).get (p, e)).isSome = true := fun _ => rfl
    change (if h : ∀ i : T, (((fullSitesE U V E).lens i.1).get (p, e)).isSome = true then
        some (fun i : T => (((fullSitesE U V E).lens i.1).get (p, e)).get (h i)) else none) = _
    rw [dif_pos hall]
    rfl
  have hget_F_T' : (F.lensOn T').get (mkEnv p.2 e) =
      some (fun i : T' => p.2 (eTT'.symm i).1) := by
    simp only [SiteFamily.lensOn]
    have h1 : ∀ i : T', (F.lens i.1).get (mkEnv p.2 e) = some (p.2 (eTT'.symm i).1) :=
      fun i => hget p.2 e (eTT'.symm i)
    simp [h1]
  have hsymMat_eq : ∀ (g₁ g₂ : T → V),
      SiteFamily.symMat (κ := T) (V := V) false g₁ g₂ =
        SiteFamily.symMat (κ := T') (V := V) false (g₁ ∘ eTT'.symm) (g₂ ∘ eTT'.symm) := by
    intro g₁ g₂
    simp only [SiteFamily.symMat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      SiteFamily.twist_false, one_smul]
    have hcard : Fintype.card T = Fintype.card T' := Fintype.card_congr eTT'
    rw [hcard]
    congr 1
    refine Fintype.sum_equiv eTT'.permCongr _ _ fun σ => ?_
    rw [SiteFamily.wordMat_apply, SiteFamily.wordMat_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h; funext i
      simpa [Function.comp, Equiv.permCongr_apply] using congrFun h (eTT'.symm i)
    · intro h; funext q
      have := congrFun h (eTT' q)
      simpa [Function.comp, Equiv.permCongr_apply] using this
  have hL : ((fullSitesE U V E).symProjAt false T *ᵥ
      fun q : FullIdx U V × E => w (mkEnv q.1.2 q.2)) (p, e) =
      ∑ g : T → V, SiteFamily.symMat false (fun q : T => p.2 q.1) g *
        w (mkEnv (fun j : U => if hj : j ∈ T then g ⟨j, hj⟩ else p.2 j) e) := by
    rw [Matrix.mulVec, dotProduct]
    let emb : (T → V) → FullIdx U V × E :=
      fun g => ((p.1, fun j : U => if hj : j ∈ T then g ⟨j, hj⟩ else p.2 j), e)
    have hemb : Function.Injective emb := fun g₁ g₂ h => funext fun q => by
      have := congrFun (congrArg (fun x => x.1.2) h) q.1
      simpa [emb, dif_pos q.2] using this
    have hall_full : ∀ i : T, (((fullSitesE U V E).lens i.1).get (p, e)).isSome = true :=
      fun _ => rfl
    calc ∑ q : FullIdx U V × E, (fullSitesE U V E).symProjAt false T (p, e) q * w (mkEnv q.1.2 q.2)
        = ∑ q ∈ Finset.univ.image emb,
            (fullSitesE U V E).symProjAt false T (p, e) q * w (mkEnv q.1.2 q.2) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
          rw [SiteFamily.symProjAt, TC.Lens.op_apply]
          cases hlk : ((fullSitesE U V E).lensOn T).link (p, e) q with
          | none => simp
          | some r =>
            exfalso; apply hq
            obtain ⟨_, hset_eq⟩ := (TC.Lens.link_eq_some_iff ((fullSitesE U V E).lensOn_lawful T)).mp hlk
            refine Finset.mem_image.mpr ⟨r.2, Finset.mem_univ _, ?_⟩
            rw [← hset_eq, SiteFamily.lensOn]
            dsimp only
            rw [if_pos hall_full, hwrite_full]
      _ = ∑ g : T → V, (fullSitesE U V E).symProjAt false T (p, e) (emb g) * w (mkEnv (emb g).1.2 e) :=
          Finset.sum_image fun _ _ _ _ h => hemb h
      _ = _ := by
          refine Finset.sum_congr rfl fun g _ => ?_
          congr 1
          rw [SiteFamily.symProjAt, TC.Lens.op_apply,
            (TC.Lens.link_eq_some_iff ((fullSitesE U V E).lensOn_lawful T)).mpr
              ⟨hget_full_T, by rw [SiteFamily.lensOn]; dsimp only; rw [if_pos hall_full, hwrite_full]⟩]
          rfl
  have hR : (F.symProjAt false T' *ᵥ w) (mkEnv p.2 e) =
      ∑ g' : T' → V, SiteFamily.symMat false (fun i : T' => p.2 (eTT'.symm i).1) g' *
        w (mkEnv (fun j : U => if hj : j ∈ T then g' (eTT' ⟨j, hj⟩) else p.2 j) e) := by
    rw [Matrix.mulVec, dotProduct]
    let emb : (T' → V) → LowEnv P k κ :=
      fun g' => mkEnv (fun j : U => if hj : j ∈ T then g' (eTT' ⟨j, hj⟩) else p.2 j) e
    have hemb : Function.Injective emb := fun g₁ g₂ h => funext fun i => by
      have := congrFun (hfull_get_inj _ _ e h) (eTT'.symm i).1
      simpa [dif_pos (eTT'.symm i).2] using this
    have hall_F : ∀ i : T', ((F.lens i.1).get (mkEnv p.2 e)).isSome = true :=
      fun i => by rw [show (F.lens i.1).get (mkEnv p.2 e) = some (p.2 (eTT'.symm i).1) from
        hget p.2 e (eTT'.symm i)]; rfl
    calc ∑ e' : LowEnv P k κ, F.symProjAt false T' (mkEnv p.2 e) e' * w e'
        = ∑ e' ∈ Finset.univ.image emb, F.symProjAt false T' (mkEnv p.2 e) e' * w e' := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun e' _ he' => ?_
          rw [SiteFamily.symProjAt, TC.Lens.op_apply]
          cases hlk : (F.lensOn T').link (mkEnv p.2 e) e' with
          | none => simp
          | some r =>
            exfalso; apply he'
            obtain ⟨_, hset_eq⟩ := (TC.Lens.link_eq_some_iff (F.lensOn_lawful T')).mp hlk
            refine Finset.mem_image.mpr ⟨r.2, Finset.mem_univ _, ?_⟩
            rw [← hset_eq, SiteFamily.lensOn]
            dsimp only
            rw [if_pos hall_F, hwrite_F]
      _ = ∑ g' : T' → V, F.symProjAt false T' (mkEnv p.2 e) (emb g') * w (emb g') :=
          Finset.sum_image fun _ _ _ _ h => hemb h
      _ = _ := by
          refine Finset.sum_congr rfl fun g' _ => ?_
          congr 1
          rw [SiteFamily.symProjAt, TC.Lens.op_apply,
            (TC.Lens.link_eq_some_iff (F.lensOn_lawful T')).mpr
              ⟨hget_F_T', by rw [SiteFamily.lensOn]; dsimp only; rw [if_pos hall_F, hwrite_F]⟩]
          rfl
  rw [hL, hR]
  refine Fintype.sum_equiv (Equiv.arrowCongr eTT' (Equiv.refl V)) _ _ fun g => ?_
  have h1 : (fun i : T' => p.2 (eTT'.symm i).1) = (fun q : T => p.2 q.1) ∘ eTT'.symm := rfl
  have h2 : Equiv.arrowCongr eTT' (Equiv.refl V) g = g ∘ eTT'.symm := rfl
  rw [h1, h2, ← hsymMat_eq]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

section NormHelpers

open scoped Matrix.Norms.L2Operator

private theorem norm_transpose_le {α : Type*} [Fintype α] [DecidableEq α]
    (M : CMatrix α) : ‖Mᵀ‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x => ?_
  have h1 : (Mᵀ *ᵥ x.ofLp) = star (Mᴴ *ᵥ star x.ofLp) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul', star_star]
  have hnorm_star : ∀ y : α → ℂ, ‖WithLp.toLp 2 (star y)‖ = ‖WithLp.toLp 2 y‖ := fun y => by
    have : ‖WithLp.toLp 2 (star y)‖ ^ 2 = ‖WithLp.toLp 2 y‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg (WithLp.toLp 2 (star y)), norm_nonneg (WithLp.toLp 2 y)]
  calc ‖Matrix.toEuclideanLin Mᵀ x‖
      = ‖WithLp.toLp 2 (Mᵀ *ᵥ x.ofLp)‖ := rfl
    _ = ‖WithLp.toLp 2 (star (Mᴴ *ᵥ star x.ofLp))‖ := by rw [h1]
    _ = ‖WithLp.toLp 2 (Mᴴ *ᵥ star x.ofLp)‖ := hnorm_star _
    _ ≤ ‖Mᴴ‖ * ‖WithLp.toLp 2 (star x.ofLp)‖ := Matrix.l2_opNorm_mulVec Mᴴ _
    _ = ‖M‖ * ‖x‖ := by rw [Matrix.l2_opNorm_conjTranspose, hnorm_star]

private theorem conjTranspose_mul_self_le_one_of_norm_le {α : Type*} [Fintype α] [DecidableEq α]
    {M : CMatrix α} (hM : ‖M‖ ≤ 1) : Mᴴ * M ≤ 1 := by
  rw [Matrix.le_iff]
  refine (Matrix.posSemidef_iff_dotProduct_mulVec).mpr ⟨?_, fun v => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · have hquad : star v ⬝ᵥ ((1 - Mᴴ * M) *ᵥ v) =
        ((∑ i, ‖v i‖ ^ 2 - ∑ i, ‖(M *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      have h1 : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
      have h2 : star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) = ((∑ i, ‖(M *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        change (star v ᵥ* Mᴴ) ⬝ᵥ (M *ᵥ v) = _
        rw [← Matrix.star_mulVec]
        simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
      rw [h1, h2, Complex.ofReal_sub]
    rw [hquad]
    refine Complex.zero_le_real.mpr ?_
    let x : EuclideanSpace ℂ α := WithLp.toLp 2 v
    have hnorm := Matrix.l2_opNorm_mulVec M x
    have hle : ‖Matrix.toEuclideanLin M x‖ ≤ ‖x‖ :=
      hnorm.trans (mul_le_of_le_one_left (norm_nonneg x) hM)
    have hsq : ‖Matrix.toEuclideanLin M x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    simp only [x, EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply] at hsq
    linarith

private theorem op1_ref_conjTranspose_mul_le_one {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {D₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) :
    ((psiRegs P k κ).op1 .ref D₀)ᴴ * (psiRegs P k κ).op1 .ref D₀ ≤ 1 := by
  have h1 : D₀ᴴ * D₀ ≤ 1 := conjTranspose_mul_self_le_one_of_norm_le hD
  have hpsd : (1 - D₀ᴴ * D₀).PosSemidef := Matrix.le_iff.mp h1
  set hsh := hpsd.isHermitian
  set U : CMatrix (TC.Dat k) := (hsh.eigenvectorUnitary : CMatrix (TC.Dat k))
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hsh.eigenvectorUnitary.2
  set B : CMatrix (TC.Dat k) :=
    U * Matrix.diagonal (fun i => (Real.sqrt (hsh.eigenvalues i) : ℂ)) * Uᴴ
  have hBh : Bᴴ = B := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc]
    congr 2; ext i j
    simp [Matrix.diagonal_apply]
  have hB : 1 - D₀ᴴ * D₀ = Bᴴ * B := by
    rw [hBh]
    have hsp := hsh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hsp
    change 1 - D₀ᴴ * D₀ = U * Matrix.diagonal (RCLike.ofReal ∘ hsh.eigenvalues) * Uᴴ at hsp
    rw [hsp]
    symm
    calc B * B
        = U * Matrix.diagonal (fun i => (Real.sqrt (hsh.eigenvalues i) : ℂ)) *
            (Uᴴ * U) *
            Matrix.diagonal (fun i => (Real.sqrt (hsh.eigenvalues i) : ℂ)) * Uᴴ := by
          simp only [B, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (Real.sqrt (hsh.eigenvalues i) : ℂ) *
            (Real.sqrt (hsh.eigenvalues i) : ℂ)) * Uᴴ := by
          rw [hUU, Matrix.mul_one, Matrix.mul_assoc U _ (Matrix.diagonal _),
            Matrix.diagonal_mul_diagonal]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hsh.eigenvalues) * Uᴴ := by
          congr 2; ext i j
          simp only [Matrix.diagonal_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
          split_ifs
          · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hpsd.eigenvalues_nonneg i)]
          · rfl
  rw [Matrix.le_iff, (psiRegs P k κ).op1_conjTranspose, ← (psiRegs P k κ).op1_mul]
  have href1 : (psiRegs P k κ).op1 .ref 1 = 1 := by
    ext ω ω'
    rw [TC.Regs.op1, TC.Lens.op_apply, Matrix.one_apply]
    have hℓ := (psiRegs P k κ).lawful .ref
    have hv : ((psiRegs P k κ).lens .ref).get ω = some ω.2.1.2.1 := rfl
    cases hl : ((psiRegs P k κ).lens .ref).link ω ω' with
    | none =>
      simp only [Option.elim_none]
      rw [if_neg]; intro heq; subst heq
      have := (TC.Lens.link_eq_some_iff hℓ).mpr ⟨hv, hℓ.set_get ω _ hv⟩
      rw [hl] at this; cases this
    | some p =>
      obtain ⟨p1, p2⟩ := p
      obtain ⟨hg, hs⟩ := (TC.Lens.link_eq_some_iff hℓ).mp hl
      have hp1 : p1 = ω.2.1.2.1 := Option.some.inj (hg.symm.trans hv)
      subst hp1
      simp only [Option.elim_some, Matrix.one_apply]
      by_cases hp : ω.2.1.2.1 = p2
      · subst hp; rw [if_pos ((hℓ.set_get ω ω.2.1.2.1 hv).symm.trans hs), if_pos rfl]
      · rw [if_neg hp, if_neg]; intro heq; subst heq
        have h' := congrArg ((psiRegs P k κ).lens .ref).get hs
        rw [hℓ.get_set, hv, Option.map_some] at h'
        exact hp (Option.some.inj h').symm
  rw [← href1, ← (psiRegs P k κ).op1_sub, hB, (psiRegs P k κ).op1_mul,
    ← (psiRegs P k κ).op1_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

end NormHelpers

private theorem bellAt_eq_sum_single {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {a b : TC.Addr L} (hab : a ≠ b) :
    ℛ.bellAt a b = (2 ^ k : ℂ)⁻¹ •
      ∑ x : TC.Dat k, ∑ y : TC.Dat k,
        ℛ.op1 a (Matrix.single x y 1) * ℛ.op1 b (Matrix.single x y 1) := by
  have hbp : LC.bellProj (TC.Dat k) = (2 ^ k : ℂ)⁻¹ •
      ∑ x : TC.Dat k, ∑ y : TC.Dat k,
        Matrix.single x y (1 : ℂ) ⊗ₖ Matrix.single x y (1 : ℂ) := by
    ext ⟨x1, x2⟩ ⟨y1, y2⟩
    rw [LC.bellProj_apply, TC.card_dat, Nat.cast_pow, Nat.cast_ofNat, Matrix.smul_apply,
      smul_eq_mul]
    simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.single_apply]
    by_cases hx : x1 = x2
    · by_cases hy : y1 = y2
      · subst hx; subst hy
        rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single x1]
        · rw [Finset.sum_eq_single y1]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ y1) h
        · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
        · intro h; exact absurd (Finset.mem_univ x1) h
      · rw [if_neg fun h => hy h.2]
        have hz : ∑ a : TC.Dat k, ∑ b : TC.Dat k,
            (if a = x1 ∧ b = y1 then (1 : ℂ) else 0) * (if a = x2 ∧ b = y2 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
            by_cases h1 : a = x1 ∧ b = y1
            · rw [if_pos h1, if_neg (fun hh => hy (h1.2.symm.trans hh.2)), mul_zero]
            · rw [if_neg h1, zero_mul]
        rw [hz, mul_zero]
    · rw [if_neg fun h => hx h.1]
      have hz : ∑ a : TC.Dat k, ∑ b : TC.Dat k,
          (if a = x1 ∧ b = y1 then (1 : ℂ) else 0) * (if a = x2 ∧ b = y2 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          by_cases h1 : a = x1 ∧ b = y1
          · rw [if_pos h1, if_neg (fun hh => hx (h1.1.symm.trans hh.1)), mul_zero]
          · rw [if_neg h1, zero_mul]
      rw [hz, mul_zero]
  rw [TC.Regs.bellAt, hbp, ℛ.op2_smul, ℛ.op2_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ℛ.op2_sum]
  exact Finset.sum_congr rfl fun y _ => (ℛ.op1_mul_op1 hab _ _).symm

private theorem rect_mul_op_apply_of_get {α Ω V : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype V] [DecidableEq V] {ℓ : TC.Lens Ω V} (hℓ : ℓ.Lawful) {ω : Ω} {u : V}
    (hω : ℓ.get ω = some u) (M : Matrix V V ℂ) (A : Matrix α Ω ℂ) (a : α) :
    (A * ℓ.op M) a ω = ∑ x : V, A a (ℓ.set ω x) * M x u := by
  rw [Matrix.mul_apply]
  have h1 : ∀ ω' : Ω, ℓ.op M ω' ω =
      if ∃ x : V, ω' = ℓ.set ω x then M (Option.getD (ℓ.get ω') u) u else 0 := by
    intro ω'
    rw [TC.Lens.op_apply]
    cases hl : ℓ.link ω' ω with
    | none =>
      simp only [Option.elim_none]
      rw [if_neg]
      rintro ⟨x, rfl⟩
      have hget : ℓ.get (ℓ.set ω x) = some x := by rw [hℓ.get_set, hω, Option.map_some]
      have hset : ℓ.set (ℓ.set ω x) u = ω := by rw [hℓ.set_set, hℓ.set_get ω u hω]
      have := (TC.Lens.link_eq_some_iff hℓ).mpr ⟨hget, hset⟩
      rw [hl] at this; cases this
    | some p =>
      obtain ⟨p1, p2⟩ := p
      obtain ⟨hg, hs⟩ := (TC.Lens.link_eq_some_iff hℓ).mp hl
      have hp2 : p2 = u := by
        have := congrArg ℓ.get hs
        rw [hℓ.get_set, hg, Option.map_some, hω] at this
        exact Option.some.inj this
      have hω' : ω' = ℓ.set ω p1 := by
        calc ω' = ℓ.set ω' p1 := (hℓ.set_get ω' p1 hg).symm
          _ = ℓ.set (ℓ.set ω' p2) p1 := (hℓ.set_set ω' p2 p1).symm
          _ = ℓ.set ω p1 := by rw [hs]
      subst hp2
      rw [if_pos ⟨p1, hω'⟩]
      simp [hg]
  have hinj : Function.Injective (fun x : V => ℓ.set ω x) := fun x₁ x₂ h => by
    have := congrArg ℓ.get h
    rw [hℓ.get_set, hℓ.get_set, hω, Option.map_some, Option.map_some] at this
    exact Option.some.inj this
  calc ∑ ω' : Ω, A a ω' * ℓ.op M ω' ω
      = ∑ ω' ∈ Finset.univ.image (fun x : V => ℓ.set ω x), A a ω' * ℓ.op M ω' ω := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun ω' _ hω' => ?_
        rw [h1 ω', if_neg, mul_zero]
        rintro ⟨x, rfl⟩
        exact hω' (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
    _ = ∑ x : V, A a (ℓ.set ω x) * ℓ.op M (ℓ.set ω x) ω :=
        Finset.sum_image fun _ _ _ _ h => hinj h
    _ = ∑ x : V, A a (ℓ.set ω x) * M x u := by
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        have hget : ℓ.get (ℓ.set ω x) = some x := by rw [hℓ.get_set, hω, Option.map_some]
        rw [h1 (ℓ.set ω x), if_pos ⟨x, rfl⟩, hget]
        rfl

private theorem rect_mul_op_apply_of_get_none {α Ω V : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype V] [DecidableEq V] {ℓ : TC.Lens Ω V} (hℓ : ℓ.Lawful) {ω : Ω}
    (hω : ℓ.get ω = none) (M : Matrix V V ℂ) (A : Matrix α Ω ℂ) (a : α) :
    (A * ℓ.op M) a ω = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun ω' _ => ?_
  rw [TC.Lens.op_apply]
  cases hl : ℓ.link ω' ω with
  | none => simp
  | some p =>
    obtain ⟨hg, hs⟩ := (TC.Lens.link_eq_some_iff hℓ).mp hl
    have := congrArg ℓ.get hs
    rw [hℓ.get_set, hg, Option.map_some, hω] at this
    cases this

private theorem midRegs_bellAt_out_Oreg_apply {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (t : Fin P.L) (ω₁ ω₂ : MidCfg P k κ) :
    (midRegs P k κ).bellAt .out (Oreg t) ω₁ ω₂ =
      match ((midRegs P k κ).lens (Oreg t)).get ω₁, ((midRegs P k κ).lens (Oreg t)).get ω₂ with
      | some w₁, some w₂ =>
        if ω₁.1.1 = w₁ ∧ ω₂.1.1 = w₂ ∧
            (((midRegs P k κ).lens .out).pair ((midRegs P k κ).lens (Oreg t))).set ω₁ (ω₂.1.1, w₂) = ω₂ then
          (2 ^ k : ℂ)⁻¹
        else 0
      | _, _ => 0 := by
  have h1 : ((midRegs P k κ).lens .out).get ω₁ = some ω₁.1.1 := rfl
  have h2 : ((midRegs P k κ).lens .out).get ω₂ = some ω₂.1.1 := rfl
  rw [TC.Regs.bellAt, TC.Regs.op2_apply]
  cases ha1 : ((midRegs P k κ).lens (Oreg t)).get ω₁ with
  | none => simp [TC.Lens.link, TC.Lens.pair, h1, ha1]
  | some w₁ =>
    cases ha2 : ((midRegs P k κ).lens (Oreg t)).get ω₂ with
    | none => simp [TC.Lens.link, TC.Lens.pair, h1, h2, ha1, ha2]
    | some w₂ =>
      simp only [TC.Lens.link, TC.Lens.pair, h1, h2, ha1, ha2, LC.bellProj_apply,
        TC.card_dat, Nat.cast_pow, Nat.cast_ofNat, Option.isSome_some, Option.bind_some,
        Option.map_some, and_self, if_true]
      by_cases heq : ((midRegs P k κ).lens .out).set
          (((midRegs P k κ).lens (Oreg t)).set ω₁ w₂) ω₂.1.1 = ω₂
      · rw [if_pos heq]; simp only [Option.elim_some]; split_ifs <;> simp_all
      · rw [if_neg heq]; simp only [Option.elim_none]
        rw [if_neg]; rintro ⟨_, _, h⟩; exact heq h

private theorem Qs_commute_Pst {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {s t : Fin P.L} (hst : s ≠ t) :
    Commute (Qs P k κ s) (Pst P k κ s t) := by
  have hOsOt : Oreg s ≠ Oreg t := fun h => hst (Oreg_injective h)
  have h1 : Commute (Qs P k κ s) (tagCProj P k κ s) :=
    ((psiTagProjData P k κ).tagC_commute_tagC s s).mul_left
      (tagCProj_commute_op2 P (k := k) (κ := κ) s (a := .out) (b := Oreg s)
        (by intro h; cases h) _).symm
  have h2 : Commute (Qs P k κ s) (tagPProj P k κ t) :=
    (tagPProj_commute_tagCProj P (k := k) (κ := κ) t s).symm.mul_left
      (tagPProj_commute_op2 P (k := k) (κ := κ) t (a := .out) (b := Oreg s)
        (by intro h; cases h) _).symm
  have h3 : Commute (Qs P k κ s) ((psiRegs P k κ).bellAt (Ireg s) (Oreg t)) :=
    (tagCProj_commute_op2 P (k := k) (κ := κ) s (a := Ireg s) (b := Oreg t)
      (Ireg_ne_Oreg s t) _).mul_left
      ((psiRegs P k κ).op2_commute_of_disjoint (a := .out) (b := Oreg s) (c := Ireg s) (e := Oreg t)
        (by intro h; cases h) (Ireg_ne_Oreg s t)
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) hOsOt _ _)
  exact (h1.mul_right h2).mul_right h3

private theorem Pst_isHermitian {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (s t : Fin P.L) : (Pst P k κ s t).IsHermitian := by
  have hc1 := commute_bellAt_of_commute_op1 (psiRegs P k κ) (tagCProj_commute_op1 P s)
    (Ireg_ne_Oreg s t)
  have hc2 := commute_bellAt_of_commute_op1 (psiRegs P k κ) (tagPProj_commute_op1 P t)
    (Ireg_ne_Oreg s t)
  have hc3 := tagPProj_commute_tagCProj P (k := k) (κ := κ) t s
  rw [Pst, weightPAt, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    ((psiRegs P k κ).bellAt_isHermitian (Ireg_ne_Oreg s t)).eq,
    (tagPProj_isHermitian P t).eq, (tagCProj_isHermitian P s).eq,
    hc3.eq, Matrix.mul_assoc, (hc1.mul_left hc2).symm.eq, Matrix.mul_assoc]

private theorem Pst_mul_self {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (s t : Fin P.L) : Pst P k κ s t * Pst P k κ s t = Pst P k κ s t := by
  have hc1 := commute_bellAt_of_commute_op1 (psiRegs P k κ) (tagCProj_commute_op1 P s)
    (Ireg_ne_Oreg s t)
  have hc2 := commute_bellAt_of_commute_op1 (psiRegs P k κ) (tagPProj_commute_op1 P t)
    (Ireg_ne_Oreg s t)
  have hc3 := tagPProj_commute_tagCProj P (k := k) (κ := κ) t s
  have hCP_idem : (tagCProj P k κ s * tagPProj P k κ t) * (tagCProj P k κ s * tagPProj P k κ t) =
      tagCProj P k κ s * tagPProj P k κ t := by
    calc (tagCProj P k κ s * tagPProj P k κ t) * (tagCProj P k κ s * tagPProj P k κ t)
        = tagCProj P k κ s * (tagPProj P k κ t * tagCProj P k κ s) * tagPProj P k κ t := by
          simp only [Matrix.mul_assoc]
      _ = (tagCProj P k κ s * tagCProj P k κ s) * (tagPProj P k κ t * tagPProj P k κ t) := by
          rw [hc3.eq]; simp only [Matrix.mul_assoc]
      _ = tagCProj P k κ s * tagPProj P k κ t := by rw [tagCProj_mul_self, tagPProj_mul_self]
  have hc := hc1.mul_left hc2
  calc Pst P k κ s t * Pst P k κ s t
      = (tagCProj P k κ s * tagPProj P k κ t) *
          ((psiRegs P k κ).bellAt (Ireg s) (Oreg t) * (tagCProj P k κ s * tagPProj P k κ t)) *
          (psiRegs P k κ).bellAt (Ireg s) (Oreg t) := by
        simp only [Pst, weightPAt, Matrix.mul_assoc]
    _ = ((tagCProj P k κ s * tagPProj P k κ t) * (tagCProj P k κ s * tagPProj P k κ t)) *
          ((psiRegs P k κ).bellAt (Ireg s) (Oreg t) * (psiRegs P k κ).bellAt (Ireg s) (Oreg t)) := by
        rw [hc.symm.eq]; simp only [Matrix.mul_assoc]
    _ = Pst P k κ s t := by
        rw [hCP_idem, (psiRegs P k κ).bellAt_mul_self (Ireg_ne_Oreg s t)]; rfl

private theorem Qs_mul_Pst_isHermitian_idem {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {s t : Fin P.L} (hst : s ≠ t) :
    (Qs P k κ s * Pst P k κ s t).IsHermitian ∧
      (Qs P k κ s * Pst P k κ s t) * (Qs P k κ s * Pst P k κ s t) = Qs P k κ s * Pst P k κ s t := by
  have hc := Qs_commute_Pst (k := k) (κ := κ) P hst
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (Pst_isHermitian P s t).eq,
      (Qs_isHermitian P s).eq, hc.symm.eq]
  · calc Qs P k κ s * Pst P k κ s t * (Qs P k κ s * Pst P k κ s t)
        = Qs P k κ s * (Pst P k κ s t * Qs P k κ s) * Pst P k κ s t := by
          simp only [Matrix.mul_assoc]
      _ = (Qs P k κ s * Qs P k κ s) * (Pst P k κ s t * Pst P k κ s t) := by
          rw [hc.symm.eq]; simp only [Matrix.mul_assoc]
      _ = Qs P k κ s * Pst P k κ s t := by rw [Qs_mul_self, Pst_mul_self]

private theorem slotsA_disjoint_slotsB {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) :
    Disjoint (slotsA P) (slotsB P) :=
  Finset.disjoint_left.mpr fun _ hA hB => ne_of_mem_slotSet_ne Bool.false_ne_true hA hB rfl

private theorem freshCP_mul_twoSided {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (a : ℕ) :
    ((envFreshSites P k κ true).sectorProj false a (slotSet P (!π)) *
      (envFreshSites P k κ false).sectorProj false a (slotSet P π)) *
      twoSidedSectorProj P k κ (slotsA P) (slotsB P)
        (FreshBounds.uniform a) (FreshBounds.uniform a) =
      twoSidedSectorProj P k κ (slotsA P) (slotsB P)
        (FreshBounds.uniform a) (FreshBounds.uniform a) := by
  have hdisj := slotsA_disjoint_slotsB P
  have hcomm_left : ∀ (isC : Bool) (b : Bool),
      let G := (envFreshSites P k κ isC).sectorProj false a (if b then slotsB P else slotsA P)
      G * rowSectorProj P k κ (slotsA P) (slotsB P) (FreshBounds.uniform a) =
        rowSectorProj P k κ (slotsA P) (slotsB P) (FreshBounds.uniform a) := by
    intro isC b G
    set cA := (envFreshSites P k κ true).sectorProj false a (slotsA P)
    set pA := (envFreshSites P k κ false).sectorProj false a (slotsA P)
    set cB := (envFreshSites P k κ true).sectorProj false a (slotsB P)
    set pB := (envFreshSites P k κ false).sectorProj false a (slotsB P)
    have hc_cA : Commute G cA := by
      cases b
      · cases isC
        · exact (envFreshSites_sectorProj_commute_other_tag P false false a a _ _).symm
        · exact Commute.refl _
      · exact envFreshSites_sectorProj_commute_disjoint P isC true false false a a hdisj.symm
    have hc_pA : Commute G pA := by
      cases b
      · cases isC
        · exact Commute.refl _
        · exact envFreshSites_sectorProj_commute_other_tag P false false a a _ _
      · exact envFreshSites_sectorProj_commute_disjoint P isC false false false a a hdisj.symm
    have hc_cB : Commute G cB := by
      cases b
      · exact envFreshSites_sectorProj_commute_disjoint P isC true false false a a hdisj
      · cases isC
        · exact (envFreshSites_sectorProj_commute_other_tag P false false a a _ _).symm
        · exact Commute.refl _
    change G * (cA * pA * cB * pB) = cA * pA * cB * pB
    cases b <;> cases isC
    · calc G * (cA * pA * cB * pB)
          = (G * cA) * pA * cB * pB := by simp only [Matrix.mul_assoc]
        _ = cA * (G * pA) * cB * pB := by rw [hc_cA.eq]; simp only [Matrix.mul_assoc]
        _ = cA * pA * cB * pB := by
            rw [show G = pA from rfl, (envFreshSites P k κ false).sectorProj_mul_self]
    · calc G * (cA * pA * cB * pB)
          = (G * cA) * pA * cB * pB := by simp only [Matrix.mul_assoc]
        _ = cA * pA * cB * pB := by
            rw [show G = cA from rfl, (envFreshSites P k κ true).sectorProj_mul_self]
    · calc G * (cA * pA * cB * pB)
          = (G * cA) * pA * cB * pB := by simp only [Matrix.mul_assoc]
        _ = cA * (G * pA) * cB * pB := by rw [hc_cA.eq]; simp only [Matrix.mul_assoc]
        _ = cA * pA * (G * cB) * pB := by rw [hc_pA.eq]; simp only [Matrix.mul_assoc]
        _ = cA * pA * cB * (G * pB) := by rw [hc_cB.eq]; simp only [Matrix.mul_assoc]
        _ = cA * pA * cB * pB := by
            rw [show G = pB from rfl, (envFreshSites P k κ false).sectorProj_mul_self]
    · calc G * (cA * pA * cB * pB)
          = (G * cA) * pA * cB * pB := by simp only [Matrix.mul_assoc]
        _ = cA * (G * pA) * cB * pB := by rw [hc_cA.eq]; simp only [Matrix.mul_assoc]
        _ = cA * pA * (G * cB) * pB := by rw [hc_pA.eq]; simp only [Matrix.mul_assoc]
        _ = cA * pA * cB * pB := by
            rw [show G = cB from rfl, (envFreshSites P k κ true).sectorProj_mul_self]
  have h1 : (envFreshSites P k κ true).sectorProj false a (slotSet P (!π)) *
      rowSectorProj P k κ (slotsA P) (slotsB P) (FreshBounds.uniform a) =
      rowSectorProj P k κ (slotsA P) (slotsB P) (FreshBounds.uniform a) := by
    cases π
    · simpa [slotSet] using hcomm_left true true
    · simpa [slotSet] using hcomm_left true false
  have h2 : (envFreshSites P k κ false).sectorProj false a (slotSet P π) *
      rowSectorProj P k κ (slotsA P) (slotsB P) (FreshBounds.uniform a) =
      rowSectorProj P k κ (slotsA P) (slotsB P) (FreshBounds.uniform a) := by
    cases π
    · simpa [slotSet] using hcomm_left false false
    · simpa [slotSet] using hcomm_left false true
  rw [twoSidedSectorProj, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (rowSectorProj _ _ _ _ _ _),
    h2, h1]

private theorem freshCP_isHermitian_idem {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (a : ℕ) :
    let G := (envFreshSites P k κ true).sectorProj false a (slotSet P (!π)) *
      (envFreshSites P k κ false).sectorProj false a (slotSet P π)
    G.IsHermitian ∧ G * G = G := by
  intro G
  have hdisj : Disjoint (slotSet P (!π)) (slotSet P π) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => ne_of_mem_slotSet_ne (Bool.not_ne_self π) h1 h2 rfl
  have hc := envFreshSites_sectorProj_commute_disjoint (k := k) (κ := κ) P true false false false a a hdisj
  have h1h := (envFreshSites P k κ true).sectorProj_isHermitian false a (slotSet P (!π))
  have h2h := (envFreshSites P k κ false).sectorProj_isHermitian false a (slotSet P π)
  have h1p := (envFreshSites P k κ true).sectorProj_mul_self false a (slotSet P (!π))
  have h2p := (envFreshSites P k κ false).sectorProj_mul_self false a (slotSet P π)
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, h2h.eq, h1h.eq, hc.symm.eq]
  · set GC := (envFreshSites P k κ true).sectorProj false a (slotSet P (!π))
    set GP := (envFreshSites P k κ false).sectorProj false a (slotSet P π)
    calc G * G
        = GC * (GP * GC) * GP := by simp only [G, GC, GP, Matrix.mul_assoc]
      _ = (GC * GC) * (GP * GP) := by rw [hc.symm.eq]; simp only [Matrix.mul_assoc]
      _ = G := by rw [h1p, h2p]

end LAppFixedWeightsAux

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [DecidableEq κ]

variable (k κ) in
/-- Lift a pure-`LowEnv` operator to `MidCfg` (identity on `(I_s, h, z)` and `Ref`). -/
def liftEnvMid (X : CMatrix (LowEnv P k κ)) : CMatrix (MidCfg P k κ) :=
  (1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ ((1 : CMatrix (LC.Ref k)) ⊗ₖ X)

variable (k κ) in
/-- Outward Bell bra on `(I_s, O_t)` alone (reference test `Φ_{R I_t}` dropped): selects a
`P`-tagged outward call at slot `t`, applies the normalized Bell bra `⟨Φ|_{I_s, O_t}`, drops tag
`t`, and retains `(R, I_t)` in the extra `TC.Dat k × TC.Dat k` coordinate. -/
def braIO (t : Fin P.L) :
    Matrix (RestCfg P k κ × (TC.Dat k × TC.Dat k)) (MidCfg P k κ) ℂ :=
  Matrix.of fun q ω' =>
    if q.1.1 = ω'.1.2 ∧ q.1.2.1 = (ω'.2.1.1, ω'.2.1.2.2) ∧ q.2.1 = ω'.2.1.2.1 ∧
        q.1.2.2 t = none ∧ Function.update ω'.2.2 t none = q.1.2.2 ∧
        ω'.2.2 t = some (slotLab P t (.tagP q.2.2 ω'.1.1)) then
      (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹
    else 0

variable [Fintype κ]

theorem braIO_mulVec_apply (t : Fin P.L) (x : MidCfg P k κ → ℂ) (h : Fin 2) (z : P.Junk)
    (c h' : Fin 2) (env'' : LowEnv P k κ) (r i : TC.Dat k) :
    (braIO P k κ t *ᵥ x) (((h, z), (c, h'), env''), (r, i)) =
      if env'' t = none then
        (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ *
          ∑ u : TC.Dat k,
            x ((u, h, z), (c, r, h'), Function.update env'' t (some (slotLab P t (.tagP i u))))
      else 0 := by
  simp only [Matrix.mulVec, dotProduct, braIO, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases ht : env'' t = none
  · rw [if_pos ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single h]
    · rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single r]
          · rw [Finset.sum_eq_single h']
            · rw [Finset.sum_eq_single (Function.update env'' t (some (slotLab P t (.tagP i u))))]
              · obtain ⟨hupd, hval⟩ :=
                  (LAppFixedWeightsAux.env_eq_update_iff (s := t)
                    (x := slotLab P t (.tagP i u)) ht).mpr rfl
                simp [ht, hupd]
              · intro env' _ henv'
                rw [if_neg]
                · ring
                · intro hcond
                  exact henv' ((LAppFixedWeightsAux.env_eq_update_iff ht).mp
                    ⟨hcond.2.2.2.2.1, hcond.2.2.2.2.2⟩)
              · intro h0; exact absurd (Finset.mem_univ _) h0
            · intro h'' _ hh''
              refine Finset.sum_eq_zero fun env' _ => ?_
              simp [Ne.symm hh'']
            · intro h0; exact absurd (Finset.mem_univ h') h0
          · intro r' _ hr'
            refine Finset.sum_eq_zero fun h'' _ => Finset.sum_eq_zero fun env' _ => ?_
            simp [Ne.symm hr']
          · intro h0; exact absurd (Finset.mem_univ r) h0
        · intro c' _ hc'
          refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun h'' _ =>
            Finset.sum_eq_zero fun env' _ => ?_
          simp [Ne.symm hc']
        · intro h0; exact absurd (Finset.mem_univ c) h0
      · intro z' _ hz'
        refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun r' _ =>
          Finset.sum_eq_zero fun h'' _ => Finset.sum_eq_zero fun env' _ => ?_
        simp [Ne.symm hz']
      · intro h0; exact absurd (Finset.mem_univ z) h0
    · intro h₁ _ hh₁
      refine Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun c' _ =>
        Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun h'' _ =>
        Finset.sum_eq_zero fun env' _ => ?_
      simp [Ne.symm hh₁]
    · intro h0; exact absurd (Finset.mem_univ h) h0
  · rw [if_neg ht]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun h₁ _ =>
      Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun c' _ =>
      Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun h'' _ =>
      Finset.sum_eq_zero fun env' _ => ?_
    simp [ht]

/-- Gram matrix of `braIO t`: `Π^P_t Φ_{I_s, O_t}` on `MidCfg` (where `I_s` sits at `.out`). -/
theorem braIO_conjTranspose_mul_braIO (t : Fin P.L) :
    (braIO P k κ t)ᴴ * braIO P k κ t =
      tagPProjMid P k κ t * (midRegs P k κ).bellAt .out (Oreg t) := by
  have hsq : star (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ =
      (2 ^ k : ℂ)⁻¹ := by
    rw [LAppFixedWeightsAux.star_inv_sqrt_mul_self (pow_nonneg zero_le_two k), Complex.ofReal_pow,
      Complex.ofReal_ofNat]
  have htagP_diag : tagPProjMid P k κ t =
      Matrix.diagonal fun ω' : MidCfg P k κ => if isSlotTagP P t (ω'.2.2 t) then (1 : ℂ) else 0 := by
    ext ⟨a₁, r₁, e₁⟩ ⟨a₂, r₂, e₂⟩
    simp only [tagPProjMid, tagPProjEnv, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases h1 : a₁ = a₂ ∧ r₁ = r₂ ∧ e₁ = e₂
    · rcases h1 with ⟨rfl, rfl, rfl⟩; simp
    · simp only [h1, if_false]
      split_ifs <;> simp_all
  ext ⟨⟨u₁, h₁, z₁⟩, ⟨c₁, r₁, h'₁⟩, env₁⟩ ⟨⟨u₂, h₂, z₂⟩, ⟨c₂, r₂, h'₂⟩, env₂⟩
  rw [Matrix.mul_apply, htagP_diag, Matrix.diagonal_mul,
    LAppFixedWeightsAux.midRegs_bellAt_out_Oreg_apply]
  simp only [Matrix.conjTranspose_apply, braIO, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hP₁ : isSlotTagP P t (env₁ t) = true
  · rw [if_pos hP₁, one_mul]
    obtain ⟨i₁, u₁', htu₁⟩ := (isSlotTagP_eq_true_iff P t _).mp hP₁
    have hO₁ : ((midRegs P k κ).lens (Oreg t)).get ((u₁, h₁, z₁), (c₁, r₁, h'₁), env₁) = some u₁' := by
      cases hp : P.pattern t <;>
        simp [midRegs, TC.Regs.cfg, Oreg, TC.cfgLens_of_ne_out, TC.Lens.snd,
          TC.refEnvLens, TC.slotOutLens, TC.Lens.pi, TC.Lens.option, htu₁, hp,
          slotLab, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
    rw [hO₁]
    by_cases hmatch : u₁ = u₁' ∧ h₁ = h₂ ∧ z₁ = z₂ ∧ c₁ = c₂ ∧ r₁ = r₂ ∧ h'₁ = h'₂ ∧
        env₂ = Function.update env₁ t (some (slotLab P t (.tagP i₁ u₂)))
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmatch
      have hO₂ : ((midRegs P k κ).lens (Oreg t)).get
          ((u₂, h₁, z₁), (c₁, r₁, h'₁), Function.update env₁ t (some (slotLab P t (.tagP i₁ u₂)))) =
          some u₂ := by
        cases hp : P.pattern t <;>
          simp [midRegs, TC.Regs.cfg, Oreg, TC.cfgLens_of_ne_out, TC.Lens.snd,
            TC.refEnvLens, TC.slotOutLens, TC.Lens.pi, TC.Lens.option, hp,
            slotLab, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
      rw [hO₂]
      have hset : (((midRegs P k κ).lens .out).pair ((midRegs P k κ).lens (Oreg t))).set
          ((u₁, h₁, z₁), (c₁, r₁, h'₁), env₁) (u₂, u₂) =
          ((u₂, h₁, z₁), (c₁, r₁, h'₁), Function.update env₁ t (some (slotLab P t (.tagP i₁ u₂)))) := by
        simp [TC.Lens.pair, midRegs, midOutLens, TC.Lens.fst, TC.Lens.whole,
          htu₁, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens, slotLab]
        cases ht : P.pattern t <;> simp
      dsimp only
      rw [hset, if_pos ⟨rfl, rfl, rfl⟩]
      let env' := Function.update env₁ t none
      have hupd₁ : Function.update env₁ t none = env' := rfl
      have hupd₂ : Function.update (Function.update env₁ t (some (slotLab P t (.tagP i₁ u₂))))
          t none = env' := by rw [Function.update_idem]
      have ht' : env' t = none := Function.update_self _ _ _
      rw [Finset.sum_eq_single h₁]
      · rw [Finset.sum_eq_single z₁]
        · rw [Finset.sum_eq_single c₁]
          · rw [Finset.sum_eq_single h'₁]
            · rw [Finset.sum_eq_single env']
              · rw [Finset.sum_eq_single r₁]
                · rw [Finset.sum_eq_single i₁]
                  · rw [if_pos ⟨rfl, rfl, rfl, ht', hupd₁, htu₁⟩,
                      if_pos ⟨rfl, rfl, rfl, ht', hupd₂, Function.update_self _ _ _⟩, hsq]
                  · intro i' _ hi'
                    split_ifs with h1 h2
                    · exact absurd (LAppFixedWeightsAux.slotLab_tagP_inj P t
                        (Option.some.inj (h1.2.2.2.2.2.symm.trans htu₁))).1 hi'
                    · simp
                    · simp
                    · simp
                  · intro h0; exact absurd (Finset.mem_univ i₁) h0
                · intro r' _ hr'
                  refine Finset.sum_eq_zero fun i' _ => ?_
                  split_ifs with h1 h2
                  · exact absurd h1.2.2.1 hr'
                  · simp
                  · simp
                  · simp
                · intro h0; exact absurd (Finset.mem_univ r₁) h0
              · intro env _ henv
                refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun i' _ => ?_
                split_ifs with h1 h2
                · exact absurd (h1.2.2.2.2.1.symm.trans hupd₁) henv
                · simp
                · simp
                · simp
              · intro h0; exact absurd (Finset.mem_univ env') h0
            · intro h'' _ hh''
              refine Finset.sum_eq_zero fun env _ => Finset.sum_eq_zero fun r' _ =>
                Finset.sum_eq_zero fun i' _ => ?_
              split_ifs with h1 h2
              · exact absurd (congrArg Prod.snd h1.2.1) hh''
              · simp
              · simp
              · simp
            · intro h0; exact absurd (Finset.mem_univ h'₁) h0
          · intro c' _ hc'
            refine Finset.sum_eq_zero fun h'' _ => Finset.sum_eq_zero fun env _ =>
              Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun i' _ => ?_
            split_ifs with h1 h2
            · exact absurd (congrArg Prod.fst h1.2.1) hc'
            · simp
            · simp
            · simp
          · intro h0; exact absurd (Finset.mem_univ c₁) h0
        · intro z' _ hz'
          refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun h'' _ =>
            Finset.sum_eq_zero fun env _ => Finset.sum_eq_zero fun r' _ =>
            Finset.sum_eq_zero fun i' _ => ?_
          split_ifs with h1 h2
          · exact absurd (congrArg Prod.snd h1.1) hz'
          · simp
          · simp
          · simp
        · intro h0; exact absurd (Finset.mem_univ z₁) h0
      · intro h' _ hh'
        refine Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun c' _ =>
          Finset.sum_eq_zero fun h'' _ => Finset.sum_eq_zero fun env _ =>
          Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun i' _ => ?_
        split_ifs with h1 h2
        · exact absurd (congrArg Prod.fst h1.1) hh'
        · simp
        · simp
        · simp
      · intro h0; exact absurd (Finset.mem_univ h₁) h0
    · have hRHS : (match ((midRegs P k κ).lens (Oreg t)).get ((u₂, h₂, z₂), (c₂, r₂, h'₂), env₂) with
          | some w₂ =>
            if u₁ = u₁' ∧ u₂ = w₂ ∧
                (((midRegs P k κ).lens .out).pair ((midRegs P k κ).lens (Oreg t))).set
                  ((u₁, h₁, z₁), (c₁, r₁, h'₁), env₁) (u₂, w₂) =
                  ((u₂, h₂, z₂), (c₂, r₂, h'₂), env₂) then
              (2 ^ k : ℂ)⁻¹
            else 0
          | none => 0) = 0 := by
        cases hO₂ : ((midRegs P k κ).lens (Oreg t)).get ((u₂, h₂, z₂), (c₂, r₂, h'₂), env₂) with
        | none => rfl
        | some w₂ =>
          dsimp only
          rw [if_neg]
          rintro ⟨hu1, hu2, hset⟩
          apply hmatch
          have hset' : ((u₂, h₁, z₁), (c₁, r₁, h'₁),
              Function.update env₁ t (some (slotLab P t (.tagP i₁ w₂)))) =
              ((u₂, h₂, z₂), (c₂, r₂, h'₂), env₂) := by
            convert hset using 1
            simp [TC.Lens.pair, midRegs, midOutLens, TC.Lens.fst, TC.Lens.whole,
              htu₁, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens, slotLab]
            cases ht : P.pattern t <;> simp
          have h1 := Prod.mk.inj hset'
          have h2 := Prod.mk.inj h1.1
          have h3 := Prod.mk.inj h2.2
          have h4 := Prod.mk.inj h1.2
          have h5 := Prod.mk.inj h4.1
          have h6 := Prod.mk.inj h5.2
          exact ⟨hu1, h3.1, h3.2, h5.1, h6.1, h6.2, by rw [← h4.2, hu2]⟩
      refine Eq.trans ?_ (Eq.symm (by
        cases hO₂ : ((midRegs P k κ).lens (Oreg t)).get ((u₂, h₂, z₂), (c₂, r₂, h'₂), env₂)
        · rfl
        · simpa [hO₂] using hRHS))
      refine Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun z' _ =>
        Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun h'' _ =>
        Finset.sum_eq_zero fun env _ => Finset.sum_eq_zero fun r' _ =>
        Finset.sum_eq_zero fun i' _ => ?_
      split_ifs with h1 h2
      · exfalso
        apply hmatch
        have heq1 := LAppFixedWeightsAux.slotLab_tagP_inj P t
          (Option.some.inj (h1.2.2.2.2.2.symm.trans htu₁))
        have hi1 : i' = i₁ := heq1.1
        have hu1 : u₁ = u₁' := heq1.2
        subst hi1
        have hch1 : c' = c₁ ∧ h'' = h'₁ := Prod.mk.inj h1.2.1
        have hch2 : c' = c₂ ∧ h'' = h'₂ := Prod.mk.inj h2.2.1
        refine ⟨hu1, (congrArg Prod.fst h1.1).symm.trans (congrArg Prod.fst h2.1),
          (congrArg Prod.snd h1.1).symm.trans (congrArg Prod.snd h2.1),
          hch1.1.symm.trans hch2.1, h1.2.2.1.symm.trans h2.2.2.1,
          hch1.2.symm.trans hch2.2, ?_⟩
        have hupd2 := (LAppFixedWeightsAux.env_eq_update_iff h1.2.2.2.1).mp
          ⟨h2.2.2.2.2.1, h2.2.2.2.2.2⟩
        rw [hupd2, ← h1.2.2.2.2.1, Function.update_idem]
      · simp
      · simp
      · simp
  · rw [if_neg hP₁, zero_mul]
    refine Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun z' _ =>
      Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun h'' _ =>
      Finset.sum_eq_zero fun env _ => Finset.sum_eq_zero fun r' _ =>
      Finset.sum_eq_zero fun i' _ => ?_
    split_ifs with h1 h2
    · exact absurd ((isSlotTagP_eq_true_iff P t _).mpr ⟨i', u₁, h1.2.2.2.2.2⟩) hP₁
    · simp
    · simp
    · simp

theorem normSq_braIO_mulVec_le (t : Fin P.L) (x : MidCfg P k κ → ℂ) :
    ∑ q : RestCfg P k κ × (TC.Dat k × TC.Dat k), ‖(braIO P k κ t *ᵥ x) q‖ ^ 2 ≤
      ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
  rw [LAppFixedWeightsAux.normSq_mulVec_eq_re_quad, braIO_conjTranspose_mul_braIO,
    ← LAppFixedWeightsAux.re_dotProduct_star_self]
  let hT := midTagProjData P k κ
  have hc : Commute (tagPProjMid P k κ t) ((midRegs P k κ).bellAt .out (Oreg t)) :=
    commute_bellAt_of_commute_op1 (midRegs P k κ) (hT.tagP_commute_op1 t)
      (a := .out) (b := Oreg t) (by intro h; cases h)
  have hH : (tagPProjMid P k κ t * (midRegs P k κ).bellAt .out (Oreg t)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
      ((midRegs P k κ).bellAt_isHermitian (by intro h; cases h)).eq,
      (show (tagPProjMid P k κ t).IsHermitian from hT.tagP_isHermitian t).eq, hc.symm.eq]
  have hI : (tagPProjMid P k κ t * (midRegs P k κ).bellAt .out (Oreg t)) *
      (tagPProjMid P k κ t * (midRegs P k κ).bellAt .out (Oreg t)) =
      tagPProjMid P k κ t * (midRegs P k κ).bellAt .out (Oreg t) := by
    calc tagPProjMid P k κ t * (midRegs P k κ).bellAt .out (Oreg t) *
            (tagPProjMid P k κ t * (midRegs P k κ).bellAt .out (Oreg t))
        = tagPProjMid P k κ t *
            ((midRegs P k κ).bellAt .out (Oreg t) * tagPProjMid P k κ t) *
            (midRegs P k κ).bellAt .out (Oreg t) := by simp only [Matrix.mul_assoc]
      _ = (tagPProjMid P k κ t * tagPProjMid P k κ t) *
            ((midRegs P k κ).bellAt .out (Oreg t) * (midRegs P k κ).bellAt .out (Oreg t)) := by
          rw [hc.symm.eq]; simp only [Matrix.mul_assoc]
      _ = tagPProjMid P k κ t * (midRegs P k κ).bellAt .out (Oreg t) := by
          rw [show tagPProjMid P k κ t * tagPProjMid P k κ t = tagPProjMid P k κ t from
              hT.tagP_mul_self t,
            (midRegs P k κ).bellAt_mul_self (by intro h; cases h)]
  simpa only [Matrix.one_mulVec] using
    LAppFixedWeightsAux.re_quad_mono (TC.isProj_le_one hH hI) x

namespace LAppFixedWeightsAux

private theorem sum_normSq_braIO_slice {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (hPB : PortBound) (sites : Finset (Fin P.L)) (a : ℕ) (U : Finset (Fin P.L))
    (hU : U ⊆ sites) (x : MidCfg P k κ → ℂ)
    (hx : ∀ ω' : MidCfg P k κ,
      ¬ (∀ j ∈ sites, isSlotTagP P j (ω'.2.2 j) = true ↔ j ∈ U) → x ω' = 0) :
    ∑ t ∈ U, ∑ q : RestCfg P k κ × (TC.Dat k × TC.Dat k),
        ‖(braIO P k κ t *ᵥ
          (liftEnvMid P k κ ((envFreshSites P k κ false).sectorProj false a sites) *ᵥ x)) q‖ ^ 2 ≤
      (1 + (a : ℝ) / (2 : ℝ) ^ k) * ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
  classical
  let Spec : Type := ((Fin 2 × P.Junk) × (Fin 2 × TC.Dat k × Fin 2)) × (U → TC.Dat k) ×
    ({j : Fin P.L // j ∉ U} → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ))
  let validRest : ({j : Fin P.L // j ∉ U} → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) → Prop :=
    fun rest => ∀ j : {j : Fin P.L // j ∉ U}, j.1 ∈ sites → isSlotTagP P j.1 (rest j) = false
  let mkEnv : (U → TC.Dat k) → Spec → LowEnv P k κ := fun f spec j =>
    if hj : j ∈ U then some (slotLab P j (.tagP (spec.2.1 ⟨j, hj⟩) (f ⟨j, hj⟩)))
    else spec.2.2 ⟨j, hj⟩
  let fullToMid : FullIdx U (TC.Dat k) × Spec → MidCfg P k κ :=
    fun ⟨p, spec⟩ => ((p.1, spec.1.1.1, spec.1.1.2), spec.1.2, mkEnv p.2 spec)
  let holeToQ : HoleIdx U (TC.Dat k) × Spec → RestCfg P k κ × (TC.Dat k × TC.Dat k) :=
    fun ⟨hole, spec⟩ =>
      ((spec.1.1, (spec.1.2.1, spec.1.2.2.2), fun j =>
        if hj : j = hole.1.1 then none
        else if hjU : j ∈ U then
          some (slotLab P j (.tagP (spec.2.1 ⟨j, hjU⟩) (hole.2 ⟨⟨j, hjU⟩, fun h => hj (congrArg Subtype.val h)⟩)))
        else spec.2.2 ⟨j, hjU⟩),
       (spec.1.2.2.1, spec.2.1 hole.1))
  set G := (envFreshSites P k κ false).sectorProj false a sites
  set GP := liftEnvMid P k κ G
  set y : MidCfg P k κ → ℂ := GP *ᵥ x
  have hy_slice : ∀ (a₁ : TC.Dat k × Fin 2 × P.Junk) (r₁ : LC.Ref k) (e : LowEnv P k κ),
      y (a₁, r₁, e) = (G *ᵥ fun e' => x (a₁, r₁, e')) e := by
    intro a₁ r₁ e
    show (GP *ᵥ x) (a₁, r₁, e) = _
    rw [show GP = (1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ ((1 : CMatrix (LC.Ref k)) ⊗ₖ G) from rfl,
      one_kron_mulVec_apply, one_kron_mulVec_apply]
  have hy_supp : ∀ ω' : MidCfg P k κ,
      ¬ (∀ j ∈ sites, isSlotTagP P j (ω'.2.2 j) = true ↔ j ∈ U) → y ω' = 0 := by
    intro ω' hω'
    have hcomm := envSites_sectorProj_preserves_tag P (envFreshSites P k κ false) (isSlotTagP P)
      (envFreshP_preserves_tagP P) sites a U
    have hproj : (Matrix.diagonal fun e => if (∀ j ∈ sites, isSlotTagP P j (e j) = true ↔ j ∈ U)
        then (1 : ℂ) else 0) *ᵥ (fun e => x (ω'.1, ω'.2.1, e)) = fun e => x (ω'.1, ω'.2.1, e) := by
      funext e; rw [Matrix.mulVec_diagonal]; split_ifs with h; exact one_mul _; rw [hx _ h, zero_mul]
    rw [hy_slice, ← hproj, Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_diagonal, if_neg hω', zero_mul]
  have hfull_inj : Function.Injective fullToMid := by
    rintro ⟨⟨u₁, f₁⟩, ⟨⟨h₁, z₁⟩, r₁⟩, i₁, rest₁⟩ ⟨⟨u₂, f₂⟩, ⟨⟨h₂, z₂⟩, r₂⟩, i₂, rest₂⟩ heq
    have hu : u₁ = u₂ := congrArg (fun ω' => ω'.1.1) heq
    have hh : h₁ = h₂ := congrArg (fun ω' => ω'.1.2.1) heq
    have hz : z₁ = z₂ := congrArg (fun ω' => ω'.1.2.2) heq
    have hr : r₁ = r₂ := congrArg (fun ω' => ω'.2.1) heq
    have he := congrArg (fun ω' => ω'.2.2) heq
    subst hu hh hz hr
    have hi : i₁ = i₂ := funext fun j => by
      have hj := congrFun he j.1
      simp only [fullToMid, mkEnv, dif_pos j.2, Option.some.injEq] at hj
      exact (slotLab_tagP_inj P j.1 hj).1
    have hf : f₁ = f₂ := funext fun j => by
      have hj := congrFun he j.1
      simp only [fullToMid, mkEnv, dif_pos j.2, Option.some.injEq] at hj
      exact (slotLab_tagP_inj P j.1 hj).2
    have hrest : rest₁ = rest₂ := funext fun j => by
      have hj := congrFun he j.1
      simpa [fullToMid, mkEnv, dif_neg j.2] using hj
    subst hi hf hrest; rfl
  let φ : EuclideanSpace ℂ (FullIdx U (TC.Dat k) × Spec) :=
    WithLp.toLp 2 fun q => if validRest q.2.2.2 then y (fullToMid q) else 0
  have hφ_mem : φ ∈ fullSectorE U (TC.Dat k) Spec false a := by
    rw [fullSectorE]
    refine ((fullSitesE U (TC.Dat k) Spec).mem_sector_iff_forall false a Finset.univ φ).mpr ?_
    intro T _ hTcard
    funext ⟨p, spec⟩
    have hpres_sp : ∀ q : FullIdx U (TC.Dat k) × Spec,
        (fullSitesE U (TC.Dat k) Spec).symProjAt false T (p, spec) q ≠ 0 →
          q.2 = spec ∧ q.1.1 = p.1 := by
      intro q hne
      rw [SiteFamily.symProjAt, TC.Lens.op_apply] at hne
      cases hlk : ((fullSitesE U (TC.Dat k) Spec).lensOn T).link (p, spec) q with
      | none => simp [hlk] at hne
      | some r =>
        obtain ⟨_, hset⟩ := (TC.Lens.link_eq_some_iff
          ((fullSitesE U (TC.Dat k) Spec).lensOn_lawful T)).mp hlk
        have hwr : ∀ (l : List T) (x₀ : FullIdx U (TC.Dat k) × Spec),
            (l.foldr (fun (i : T) z => ((fullSitesE U (TC.Dat k) Spec).lens i.1).set z (r.2 i)) x₀).2 = x₀.2 ∧
            (l.foldr (fun (i : T) z => ((fullSitesE U (TC.Dat k) Spec).lens i.1).set z (r.2 i)) x₀).1.1 = x₀.1.1 := by
          intro l x₀; induction l with
          | nil => exact ⟨rfl, rfl⟩
          | cons i tl ih => simp only [List.foldr_cons]; exact ih
        rw [SiteFamily.lensOn] at hset
        dsimp only at hset
        split_ifs at hset
        · have hw := hwr T.attach.toList (p, spec)
          exact ⟨(congrArg Prod.snd hset).symm.trans hw.1,
            (congrArg (fun z => z.1.1) hset).symm.trans hw.2⟩
        · exact ⟨(congrArg Prod.snd hset).symm, (congrArg (fun z => z.1.1) hset).symm⟩
    by_cases hvr : validRest spec.2.2
    · let T' : Finset (Fin P.L) := T.map ⟨Subtype.val, Subtype.val_injective⟩
      have hT'_sub : T' ⊆ sites := fun j hj => by
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hj; exact hU u.2
      have hT'_card : T'.card = a + 1 := by rw [Finset.card_map]; exact hTcard
      have hG_ker : (envFreshSites P k κ false).symProjAt false T' *ᵥ
          (fun e => y ((p.1, spec.1.1.1, spec.1.1.2), spec.1.2, e)) = 0 := by
        let w₀ : LowEnv P k κ → ℂ := fun e => y ((p.1, spec.1.1.1, spec.1.1.2), spec.1.2, e)
        have hw₀ : w₀ = G *ᵥ (fun e' => x ((p.1, spec.1.1.1, spec.1.1.2), spec.1.2, e')) :=
          funext fun e => hy_slice _ _ e
        have hself : G *ᵥ w₀ = w₀ := by
          rw [hw₀, Matrix.mulVec_mulVec, (envFreshSites P k κ false).sectorProj_mul_self]
        exact ((envFreshSites P k κ false).mem_sector_iff_forall false a sites
            (WithLp.toLp 2 w₀)).mp
          (((envFreshSites P k κ false).mem_sector_iff_sectorProj false a sites
            (WithLp.toLp 2 w₀)).mpr hself) T' hT'_sub hT'_card
      have hagree : ((fullSitesE U (TC.Dat k) Spec).symProjAt false T *ᵥ φ.ofLp) (p, spec) =
          ((fullSitesE U (TC.Dat k) Spec).symProjAt false T *ᵥ
            fun q => y ((p.1, spec.1.1.1, spec.1.1.2), spec.1.2, mkEnv q.1.2 q.2)) (p, spec) := by
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h0 : (fullSitesE U (TC.Dat k) Spec).symProjAt false T (p, spec) q = 0
        · simp [h0]
        · obtain ⟨hsp, h1⟩ := hpres_sp q h0
          simp [φ, hsp, h1, hvr, fullToMid]
      rw [hagree]
      have hpb_eq := symProjAt_pullback_of_embed P (envFreshSites P k κ false) U mkEnv
        (fun f sp j => envFreshP_lens_get_tagP P j.1 _ _ _ (dif_pos j.2))
        (fun f sp j v' => by
          rw [envFreshP_lens_set_tagP P j.1 _ _ v' _ (dif_pos j.2)]
          funext i; by_cases hi : i = j.1
          · subst hi; simp [mkEnv, j.2]
          · simp only [Function.update_of_ne hi, mkEnv]
            by_cases hiU : i ∈ U
            · simp [hiU, show (⟨i, hiU⟩ : U) ≠ j from fun h => hi (congrArg Subtype.val h)]
            · simp [hiU])
        (fun f₁ f₂ sp h => funext fun j => by
          have := congrFun h j.1
          simp only [mkEnv, dif_pos j.2, Option.some.injEq] at this
          exact (slotLab_tagP_inj P j.1 this).2)
        T p spec (fun e => y ((p.1, spec.1.1.1, spec.1.1.2), spec.1.2, e))
      change _ = 0
      exact hpb_eq.trans (congrFun hG_ker (mkEnv p.2 spec))
    · simp only [Pi.zero_apply]
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases h0 : (fullSitesE U (TC.Dat k) Spec).symProjAt false T (p, spec) q = 0
      · simp [h0]
      · simp [φ, (hpres_sp q h0).1, hvr]
  have hpb := (hPB a).norm_conjTranspose_sq_le U (TC.Dat k) Spec φ hφ_mem
  have hcard_dat : Fintype.card (TC.Dat k) = 2 ^ k := by simp [TC.Dat]
  have hφ_norm : ‖φ‖ ^ 2 ≤ ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
    have h1 : ‖φ‖ ^ 2 ≤ ∑ ω' : MidCfg P k κ, ‖y ω'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ q : FullIdx U (TC.Dat k) × Spec, ‖φ q‖ ^ 2
          ≤ ∑ q : FullIdx U (TC.Dat k) × Spec, ‖y (fullToMid q)‖ ^ 2 :=
            Finset.sum_le_sum fun q _ => by
              change ‖(if validRest q.2.2.2 then y (fullToMid q) else 0)‖ ^ 2 ≤ _
              split_ifs; exact le_rfl; simp
        _ = ∑ ω' ∈ Finset.univ.image fullToMid, ‖y ω'‖ ^ 2 :=
            (Finset.sum_image (f := fun ω' => ‖y ω'‖ ^ 2) fun _ _ _ _ h => hfull_inj h).symm
        _ ≤ ∑ ω' : MidCfg P k κ, ‖y ω'‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have h2 : ∑ ω' : MidCfg P k κ, ‖y ω'‖ ^ 2 ≤ ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
      have hGh : GP.IsHermitian := by
        rw [show GP = (1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ ((1 : CMatrix (LC.Ref k)) ⊗ₖ G) from rfl,
          Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ((envFreshSites P k κ false).sectorProj_isHermitian false a sites).eq]
      have hGp : GP * GP = GP := by
        simp only [GP, liftEnvMid, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        rw [show G * G = G from (envFreshSites P k κ false).sectorProj_mul_self false a sites]
      exact normSq_hermIdem_mulVec_le hGh hGp x
    exact h1.trans h2
  have hLHS : ∑ t ∈ U, ∑ q : RestCfg P k κ × (TC.Dat k × TC.Dat k),
        ‖(braIO P k κ t *ᵥ y) q‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin (insertVE U (TC.Dat k) Spec)ᴴ φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum_split : (∑ q : HoleIdx U (TC.Dat k) × Spec,
        ‖(Matrix.toEuclideanLin (insertVE U (TC.Dat k) Spec)ᴴ φ) q‖ ^ 2) =
        ∑ t : U, ∑ f : {j : U // j ≠ t} → TC.Dat k, ∑ spec : Spec,
          ‖((insertVE U (TC.Dat k) Spec)ᴴ *ᵥ φ.ofLp) (⟨t, f⟩, spec)‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_sigma]
      rfl
    rw [hsum_split, ← Finset.sum_coe_sort U]
    refine Finset.sum_le_sum fun t _ => ?_
    have hact : ∀ (f : {j : U // j ≠ t} → TC.Dat k) (spec : Spec), validRest spec.2.2 →
        ((insertVE U (TC.Dat k) Spec)ᴴ *ᵥ φ.ofLp) (⟨t, f⟩, spec) =
          (braIO P k κ t.1 *ᵥ y) (holeToQ (⟨t, f⟩, spec)) := by
      intro f spec hvr
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      have hspec : (∑ p : FullIdx U (TC.Dat k), ∑ spec' : Spec,
          ((insertVE U (TC.Dat k) Spec)ᴴ) (⟨t, f⟩, spec) (p, spec') * φ.ofLp (p, spec')) =
          ∑ p : FullIdx U (TC.Dat k),
            star (insertV U (TC.Dat k) p ⟨t, f⟩) * φ.ofLp (p, spec) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single spec]
        · simp [insertVE, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
        · intro spec' _ hsp; simp [insertVE, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, hsp]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      rw [hspec, Fintype.sum_prod_type]
      let mkFull : TC.Dat k → FullIdx U (TC.Dat k) := fun u =>
        (u, fun j => if hj : j = t then u else f ⟨j, hj⟩)
      have hL : (∑ u : TC.Dat k, ∑ g : U → TC.Dat k,
          star (insertV U (TC.Dat k) (u, g) ⟨t, f⟩) * φ.ofLp ((u, g), spec)) =
          ∑ u : TC.Dat k, ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) * y (fullToMid (mkFull u, spec)) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single (mkFull u).2]
        · have hcond : (u = (mkFull u).2 t) ∧ ∀ j : {j : U // j ≠ t}, (mkFull u).2 j.1 = f j :=
            ⟨by simp [mkFull], fun j => by simp [mkFull, j.2]⟩
          rw [insertV_apply, if_pos hcond, hcard_dat, star_inv₀, Complex.star_def,
            Complex.conj_ofReal]
          change _ * (if validRest spec.2.2 then y (fullToMid (mkFull u, spec)) else 0) = _
          rw [if_pos hvr, Nat.cast_pow, Nat.cast_ofNat]
        · intro g _ hg
          simp only [insertV_apply]
          rw [if_neg, star_zero, zero_mul]
          rintro ⟨h1, h2⟩
          apply hg; funext j; by_cases hj : j = t
          · subst hj; simpa [mkFull] using h1.symm
          · simpa [mkFull, dif_neg hj] using h2 ⟨j, hj⟩
        · intro h0; exact absurd (Finset.mem_univ _) h0
      have hR : (∑ ω' : MidCfg P k κ, braIO P k κ t.1 (holeToQ (⟨t, f⟩, spec)) ω' * y ω') =
          ∑ u : TC.Dat k, ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) * y (fullToMid (mkFull u, spec)) := by
        let emb : TC.Dat k → MidCfg P k κ := fun u => fullToMid (mkFull u, spec)
        have hemb : Function.Injective emb := fun u₁ u₂ h => congrArg (fun ω' => ω'.1.1) h
        calc ∑ ω' : MidCfg P k κ, braIO P k κ t.1 (holeToQ (⟨t, f⟩, spec)) ω' * y ω'
            = ∑ ω' ∈ Finset.univ.image emb,
                braIO P k κ t.1 (holeToQ (⟨t, f⟩, spec)) ω' * y ω' := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun ω' _ hω' => ?_
              rw [show braIO P k κ t.1 (holeToQ (⟨t, f⟩, spec)) ω' = 0 from ?_, zero_mul]
              simp only [braIO, Matrix.of_apply]
              rw [if_neg]
              rintro ⟨hhz, hch, hr, _, hupd, ht_tag⟩
              apply hω'
              refine Finset.mem_image.mpr ⟨ω'.1.1, Finset.mem_univ _, ?_⟩
              obtain ⟨hh, hz⟩ := Prod.mk.inj hhz
              obtain ⟨hc, hh'⟩ := Prod.mk.inj hch
              refine Prod.ext (Prod.ext rfl (Prod.ext hh hz))
                (Prod.ext (Prod.ext hc (Prod.ext hr hh')) ?_)
              funext j
              by_cases hj : j = t.1
              · subst hj; simp [emb, mkFull, mkEnv, fullToMid, ht_tag, holeToQ]
              · have := congrFun hupd j
                simp only [Function.update_of_ne hj] at this
                simp only [emb, fullToMid, mkEnv, mkFull, holeToQ] at this ⊢
                rw [this, dif_neg hj]
                by_cases hjU : j ∈ U
                · rw [dif_pos hjU, dif_pos hjU, dif_neg (fun h => hj (congrArg Subtype.val h))]
                · rw [dif_neg hjU, dif_neg hjU]
          _ = ∑ u : TC.Dat k, braIO P k κ t.1 (holeToQ (⟨t, f⟩, spec)) (emb u) * y (emb u) :=
              Finset.sum_image fun _ _ _ _ h => hemb h
          _ = _ := by
              refine Finset.sum_congr rfl fun u _ => ?_
              congr 1
              have hupd : Function.update (emb u).2.2 t.1 none = (holeToQ (⟨t, f⟩, spec)).1.2.2 := by
                funext j; by_cases hj : j = t.1
                · subst hj; simp [holeToQ]
                · simp only [Function.update_of_ne hj, emb, fullToMid, mkEnv, mkFull, holeToQ,
                    dif_neg hj]
                  by_cases hjU : j ∈ U
                  · simp [hjU, show (⟨j, hjU⟩ : U) ≠ t from fun h => hj (congrArg Subtype.val h)]
                  · simp [hjU]
              simp [braIO, holeToQ, emb, fullToMid, mkEnv, mkFull, t.2, hupd]
      rw [Matrix.mulVec, dotProduct, hL, hR]
    let embQ : ({j : U // j ≠ t} → TC.Dat k) × Spec → RestCfg P k κ × (TC.Dat k × TC.Dat k) :=
      fun ⟨f, spec⟩ => holeToQ (⟨t, f⟩, spec)
    have hembQ : Function.Injective embQ := by
      rintro ⟨f₁, ⟨hz₁, c₁, r₁, h'₁⟩, i₁, rest₁⟩ ⟨f₂, ⟨hz₂, c₂, r₂, h'₂⟩, i₂, rest₂⟩ heq
      have hhz : hz₁ = hz₂ := congrArg (fun q => q.1.1) heq
      have hc : c₁ = c₂ := congrArg (fun q => q.1.2.1.1) heq
      have hh' : h'₁ = h'₂ := congrArg (fun q => q.1.2.1.2) heq
      have hr : r₁ = r₂ := congrArg (fun q => q.2.1) heq
      have hit : i₁ t = i₂ t := congrArg (fun q => q.2.2) heq
      have he := congrArg (fun q => q.1.2.2) heq
      subst hhz hc hh' hr
      have hi : i₁ = i₂ := funext fun j => by
        by_cases hj : j = t
        · subst hj; exact hit
        · have hne : j.1 ≠ t.1 := fun h => hj (Subtype.ext h)
          have hj' := congrFun he j.1
          simp only [embQ, holeToQ, dif_neg hne, dif_pos j.2, Option.some.injEq] at hj'
          exact (slotLab_tagP_inj P j.1 hj').1
      have hf : f₁ = f₂ := funext fun ⟨j, hj⟩ => by
        have hne : j.1 ≠ t.1 := fun h => hj (Subtype.ext h)
        have hj' := congrFun he j.1
        simp only [embQ, holeToQ, dif_neg hne, dif_pos j.2, Option.some.injEq] at hj'
        exact (slotLab_tagP_inj P j.1 hj').2
      have hrest : rest₁ = rest₂ := funext fun j => by
        have hne : j.1 ≠ t.1 := fun h => j.2 (h ▸ t.2)
        have hj' := congrFun he j.1
        simpa [embQ, holeToQ, dif_neg hne, dif_neg j.2] using hj'
      subst hi hf hrest; rfl
    calc ∑ q : RestCfg P k κ × (TC.Dat k × TC.Dat k), ‖(braIO P k κ t.1 *ᵥ y) q‖ ^ 2
        = ∑ q ∈ Finset.univ.image embQ, ‖(braIO P k κ t.1 *ᵥ y) q‖ ^ 2 := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
          have h0 : (braIO P k κ t.1 *ᵥ y) q = 0 := by
            rw [Matrix.mulVec, dotProduct]
            refine Finset.sum_eq_zero fun ω' _ => ?_
            by_cases hcond : ∀ j ∈ sites, isSlotTagP P j (ω'.2.2 j) = true ↔ j ∈ U
            · rw [show braIO P k κ t.1 q ω' = 0 from ?_, zero_mul]
              simp only [braIO, Matrix.of_apply]
              rw [if_neg]
              rintro ⟨hhz, hch, hr, ht_none, hupd, ht_tag⟩
              apply hq
              have hchoose : ∀ j : U, ∃ i u, ω'.2.2 j.1 = some (slotLab P j.1 (.tagP i u)) :=
                fun j => (isSlotTagP_eq_true_iff P j.1 _).mp ((hcond j.1 (hU j.2)).mpr j.2)
              let iFn : U → TC.Dat k := fun j => (hchoose j).choose
              let uFn : U → TC.Dat k := fun j => (hchoose j).choose_spec.choose
              let spec : Spec := ((q.1.1, (q.1.2.1.1, q.2.1, q.1.2.1.2)), iFn, fun j => q.1.2.2 j.1)
              let f : {j : U // j ≠ t} → TC.Dat k := fun j => uFn j.1
              refine Finset.mem_image.mpr ⟨(f, spec), Finset.mem_univ _, ?_⟩
              refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (Prod.ext rfl ?_)
              · funext j
                by_cases hj : j = t.1
                · subst hj; simp [embQ, holeToQ, ht_none]
                · by_cases hjU : j ∈ U
                  · have heq_j := congrFun hupd j
                    simp only [Function.update_of_ne hj] at heq_j
                    simp only [embQ, holeToQ, dif_neg hj, dif_pos hjU]
                    rw [← heq_j]
                    exact (hchoose ⟨j, hjU⟩).choose_spec.choose_spec.symm
                  · simp [embQ, holeToQ, dif_neg hj, dif_neg hjU, spec]
              · have ht_eq : ω'.2.2 t.1 =
                    some (slotLab P t.1 (.tagP (iFn t) (uFn t))) :=
                  (hchoose t).choose_spec.choose_spec
                exact (slotLab_tagP_inj P t.1 (Option.some.inj (ht_eq.symm.trans ht_tag))).1
            · simp [hy_supp ω' hcond]
          simp [h0]
      _ = ∑ p : ({j : U // j ≠ t} → TC.Dat k) × Spec, ‖(braIO P k κ t.1 *ᵥ y) (embQ p)‖ ^ 2 :=
          Finset.sum_image fun _ _ _ _ h => hembQ h
      _ = ∑ f : {j : U // j ≠ t} → TC.Dat k, ∑ spec : Spec,
            ‖(braIO P k κ t.1 *ᵥ y) (holeToQ (⟨t, f⟩, spec))‖ ^ 2 := by
          simp [Fintype.sum_prod_type, embQ]
      _ ≤ ∑ f : {j : U // j ≠ t} → TC.Dat k, ∑ spec : Spec,
            ‖((insertVE U (TC.Dat k) Spec)ᴴ *ᵥ φ.ofLp) (⟨t, f⟩, spec)‖ ^ 2 := by
          refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun spec _ => ?_
          by_cases hvr : validRest spec.2.2
          · rw [hact f spec hvr]
          · have h0 : (braIO P k κ t.1 *ᵥ y) (holeToQ (⟨t, f⟩, spec)) = 0 := by
              rw [Matrix.mulVec, dotProduct]
              refine Finset.sum_eq_zero fun ω' _ => ?_
              by_cases hcond : ∀ j ∈ sites, isSlotTagP P j (ω'.2.2 j) = true ↔ j ∈ U
              · rw [show braIO P k κ t.1 (holeToQ (⟨t, f⟩, spec)) ω' = 0 from ?_, zero_mul]
                simp only [braIO, Matrix.of_apply]
                rw [if_neg]
                rintro ⟨_, _, _, _, hupd, _⟩
                apply hvr
                intro j hj
                have hne : j.1 ≠ t.1 := fun h => j.2 (h ▸ t.2)
                have h1 := congrFun hupd j.1
                simp only [Function.update_of_ne hne, holeToQ, dif_neg hne, dif_neg j.2] at h1
                have h2 : isSlotTagP P j.1 (ω'.2.2 j.1) = false := by
                  cases hb : isSlotTagP P j.1 (ω'.2.2 j.1)
                  · rfl
                  · exact absurd ((hcond j.1 hj).mp hb) j.2
                rwa [← h1]
              · simp [hy_supp ω' hcond]
            simp [h0]
  calc ∑ t ∈ U, ∑ q : RestCfg P k κ × (TC.Dat k × TC.Dat k), ‖(braIO P k κ t *ᵥ y) q‖ ^ 2
      ≤ ‖Matrix.toEuclideanLin (insertVE U (TC.Dat k) Spec)ᴴ φ‖ ^ 2 := hLHS
    _ ≤ (1 + (a : ℝ) / Fintype.card (TC.Dat k)) * ‖φ‖ ^ 2 := hpb
    _ = (1 + (a : ℝ) / (2 : ℝ) ^ k) * ‖φ‖ ^ 2 := by rw [hcard_dat]; push_cast; rfl
    _ ≤ (1 + (a : ℝ) / (2 : ℝ) ^ k) * ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hφ_norm (by positivity)

private theorem braIO_mul_op1_slotOut_eq {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (t : Fin P.L) (E₀ : CMatrix (TC.Dat k)) :
    braIO P k κ t * (midRegs P k κ).op1 (Oreg t) E₀ =
      braIO P k κ t * midCenterOp P k κ 1 E₀ᵀ := by
  ext ⟨⟨⟨h, z⟩, ⟨c, h'⟩, env''⟩, ⟨r, i⟩⟩ ⟨⟨u₁, h₁, z₁⟩, ⟨c₁, r₁, h'₁⟩, env₁⟩
  have hmid_eq : midCenterOp P k κ 1 E₀ᵀ = (midRegs P k κ).op1 .out E₀ᵀ := by
    ext ⟨⟨a₁, x₁, w₁⟩, ⟨d₁, j₁, x'₁⟩, e₁⟩ ⟨⟨a₂, x₂, w₂⟩, ⟨d₂, j₂, x'₂⟩, e₂⟩
    simp only [midCenterOp, Matrix.of_apply, TC.Regs.op1, TC.Lens.op_apply,
      TC.Lens.link, midRegs, TC.Regs.cfg, TC.cfgLens, midOutLens, TC.Lens.fst, TC.Lens.whole,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : x₁ = x₂ ∧ w₁ = w₂ ∧ d₁ = d₂ ∧ j₁ = j₂ ∧ x'₁ = x'₂ ∧ e₁ = e₂
    · rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; simp
    · by_cases h2 : (x₁ = x₂ ∧ w₁ = w₂) ∧ d₁ = d₂ ∧ x'₁ = x'₂ ∧ e₁ = e₂
      · have hj : j₁ ≠ j₂ := fun hj => h1 ⟨h2.1.1, h2.1.2, h2.2.1, hj, h2.2.2.1, h2.2.2.2⟩
        simp [h2, hj]
      · split_ifs <;> simp_all
  rw [hmid_eq]
  have hR : (braIO P k κ t * (midRegs P k κ).op1 .out E₀ᵀ)
      (((h, z), (c, h'), env''), (r, i)) ((u₁, h₁, z₁), (c₁, r₁, h'₁), env₁) =
      if (h, z) = (h₁, z₁) ∧ (c, h') = (c₁, h'₁) ∧ r = r₁ ∧
          env'' t = none ∧ Function.update env₁ t none = env'' ∧
          isSlotTagP P t (env₁ t) = true ∧
          ∃ u₂ : TC.Dat k, env₁ t = some (slotLab P t (.tagP i u₂)) then
        (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ *
          ∑ u₂ : TC.Dat k,
            if env₁ t = some (slotLab P t (.tagP i u₂)) then E₀ u₁ u₂ else 0
      else 0 := by
    have hget : ((midRegs P k κ).lens .out).get ((u₁, h₁, z₁), (c₁, r₁, h'₁), env₁) = some u₁ := rfl
    rw [TC.Regs.op1, rect_mul_op_apply_of_get ((midRegs P k κ).lawful .out) hget]
    by_cases hcond : (h, z) = (h₁, z₁) ∧ (c, h') = (c₁, h'₁) ∧ r = r₁ ∧
        env'' t = none ∧ Function.update env₁ t none = env'' ∧
        isSlotTagP P t (env₁ t) = true ∧
        ∃ u₂ : TC.Dat k, env₁ t = some (slotLab P t (.tagP i u₂))
    · rcases hcond with ⟨hhz, hch, hr, ht'', hupd, hP, u₂, htu⟩
      rw [if_pos ⟨hhz, hch, hr, ht'', hupd, hP, u₂, htu⟩, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change braIO P k κ t _ ((x, h₁, z₁), (c₁, r₁, h'₁), env₁) * E₀ u₁ x = _
      simp only [braIO, Matrix.of_apply]
      by_cases hxu : x = u₂
      · subst hxu; rw [if_pos ⟨hhz, hch, hr, ht'', hupd, htu⟩, if_pos htu]
      · have hne : env₁ t ≠ some (slotLab P t (.tagP i x)) := by
          rw [htu]; intro heq; exact hxu (slotLab_tagP_inj P t (Option.some.inj heq)).2.symm
        rw [if_neg (fun hc => hne hc.2.2.2.2.2), if_neg hne, zero_mul, mul_zero]
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun x _ => ?_
      change braIO P k κ t _ ((x, h₁, z₁), (c₁, r₁, h'₁), env₁) * E₀ u₁ x = 0
      simp only [braIO, Matrix.of_apply]
      rw [if_neg, zero_mul]
      rintro ⟨hhz, hch, hr, ht'', hupd, htx⟩
      exact hcond ⟨hhz, hch, hr, ht'', hupd,
        (isSlotTagP_eq_true_iff P t _).mpr ⟨i, x, htx⟩, x, htx⟩
  rw [hR]
  cases hP : isSlotTagP P t (env₁ t)
  · have hL0 : (braIO P k κ t * (midRegs P k κ).op1 (Oreg t) E₀)
        (((h, z), (c, h'), env''), (r, i)) ((u₁, h₁, z₁), (c₁, r₁, h'₁), env₁) = 0 := by
      cases hO : ((midRegs P k κ).lens (Oreg t)).get ((u₁, h₁, z₁), (c₁, r₁, h'₁), env₁) with
      | none => exact rect_mul_op_apply_of_get_none ((midRegs P k κ).lawful (Oreg t)) hO _ _ _
      | some w =>
        rw [TC.Regs.op1, rect_mul_op_apply_of_get ((midRegs P k κ).lawful (Oreg t)) hO]
        refine Finset.sum_eq_zero fun x _ => ?_
        simp only [braIO, Matrix.of_apply]
        rw [if_neg, zero_mul]
        rintro ⟨_, _, _, _, _, htx⟩
        have hP' : isSlotTagP P t ((((midRegs P k κ).lens (Oreg t)).set
            ((u₁, h₁, z₁), (c₁, r₁, h'₁), env₁) x).2.2 t) = true :=
          (isSlotTagP_eq_true_iff P t _).mpr ⟨i, u₁, htx⟩
        have hpres : isSlotTagP P t ((((midRegs P k κ).lens (Oreg t)).set
            ((u₁, h₁, z₁), (c₁, r₁, h'₁), env₁) x).2.2 t) = isSlotTagP P t (env₁ t) := by
          simp only [midRegs, TC.Regs.cfg_set_slotOut, Function.update_self]
          cases ht : env₁ t with
          | none => rfl
          | some val =>
            cases val with
            | inl l => cases l <;> cases hp : P.pattern t <;>
                simp [isSlotTagP, isTagPLab, hp, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
            | inr l => cases l <;> cases hp : P.pattern t <;>
                simp [isSlotTagP, isTagPLab, hp, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
        rw [hpres, hP] at hP'; cases hP'
    rw [hL0, if_neg (by simp)]
  · obtain ⟨i₀, u₂, htu⟩ := (isSlotTagP_eq_true_iff P t _).mp hP
    have hO : ((midRegs P k κ).lens (Oreg t)).get ((u₁, h₁, z₁), (c₁, r₁, h'₁), env₁) = some u₂ := by
      cases hp : P.pattern t <;>
        simp [midRegs, TC.Regs.cfg, Oreg, TC.cfgLens_of_ne_out, TC.Lens.snd,
          TC.refEnvLens, TC.slotOutLens, TC.Lens.pi, TC.Lens.option, htu, hp,
          slotLab, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
    have hsetO : ∀ x : TC.Dat k, ((midRegs P k κ).lens (Oreg t)).set
        ((u₁, h₁, z₁), (c₁, r₁, h'₁), env₁) x =
        ((u₁, h₁, z₁), (c₁, r₁, h'₁), Function.update env₁ t (some (slotLab P t (.tagP i₀ x)))) := by
      intro x
      cases hp : P.pattern t <;>
        simp [midRegs, TC.Regs.cfg_set_slotOut, htu, slotLab, hp,
          TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
    rw [TC.Regs.op1, rect_mul_op_apply_of_get ((midRegs P k κ).lawful (Oreg t)) hO]
    by_cases hcond : (h, z) = (h₁, z₁) ∧ (c, h') = (c₁, h'₁) ∧ r = r₁ ∧
        env'' t = none ∧ Function.update env₁ t none = env'' ∧ i = i₀
    · rcases hcond with ⟨hhz, hch, hr, ht'', hupd, rfl⟩
      rw [if_pos ⟨hhz, hch, hr, ht'', hupd, rfl, u₂, htu⟩,
        Finset.sum_eq_single u₁]
      · have hupd_x : Function.update (Function.update env₁ t (some (slotLab P t (.tagP i u₁))))
            t none = env'' := by rw [Function.update_idem, hupd]
        rw [hsetO u₁]
        simp only [braIO, Matrix.of_apply, Function.update_self]
        rw [if_pos ⟨hhz, hch, hr, ht'', hupd_x, trivial⟩]
        rw [Finset.sum_eq_single u₂]
        · rw [if_pos htu]
        · intro x _ hx
          rw [if_neg]; intro heq
          exact hx (slotLab_tagP_inj P t (Option.some.inj (heq.symm.trans htu))).2
        · intro h0; exact absurd (Finset.mem_univ u₂) h0
      · intro x _ hx
        rw [hsetO x]
        simp only [braIO, Matrix.of_apply, Function.update_self]
        rw [if_neg, zero_mul]
        rintro ⟨_, _, _, _, _, heq⟩
        exact hx (slotLab_tagP_inj P t (Option.some.inj heq)).2
      · intro h0; exact absurd (Finset.mem_univ u₁) h0
    · rw [if_neg]
      · refine Finset.sum_eq_zero fun x _ => ?_
        rw [hsetO x]
        simp only [braIO, Matrix.of_apply, Function.update_self]
        rw [if_neg, zero_mul]
        rintro ⟨hhz, hch, hr, ht'', hupd_x, heq⟩
        rw [Function.update_idem] at hupd_x
        exact hcond ⟨hhz, hch, hr, ht'', hupd_x,
          (slotLab_tagP_inj P t (Option.some.inj heq)).1.symm⟩
      · rintro ⟨hhz, hch, hr, ht'', hupd, _, u₂', htu'⟩
        exact hcond ⟨hhz, hch, hr, ht'', hupd,
          (slotLab_tagP_inj P t (Option.some.inj (htu'.symm.trans htu))).1⟩

private theorem braIO_mul_braFO_conj {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {s t : Fin P.L} (hst : s ≠ t) :
    (braIO P k κ t * braFO P k κ s)ᴴ * (braIO P k κ t * braFO P k κ s) =
      Qs P k κ s * Pst P k κ s t := by
  have hbell : braFO P k κ s * (psiRegs P k κ).bellAt (Ireg s) (Oreg t) =
      (midRegs P k κ).bellAt .out (Oreg t) * braFO P k κ s := by
    rw [bellAt_eq_sum_single (psiRegs P k κ) (Ireg_ne_Oreg s t),
      bellAt_eq_sum_single (midRegs P k κ) (by intro h; cases h),
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    calc braFO P k κ s * ((psiRegs P k κ).op1 (Ireg s) (Matrix.single x y 1) *
            (psiRegs P k κ).op1 (Oreg t) (Matrix.single x y 1))
        = (braFO P k κ s * (psiRegs P k κ).op1 (Ireg s) (Matrix.single x y 1)) *
            (psiRegs P k κ).op1 (Oreg t) (Matrix.single x y 1) := (Matrix.mul_assoc _ _ _).symm
      _ = ((midRegs P k κ).op1 .out (Matrix.single x y 1) * braFO P k κ s) *
            (psiRegs P k κ).op1 (Oreg t) (Matrix.single x y 1) := by
          rw [braFO_mul_op1_slotIn_self P s]
      _ = (midRegs P k κ).op1 .out (Matrix.single x y 1) *
            (braFO P k κ s * (psiRegs P k κ).op1 (Oreg t) (Matrix.single x y 1)) :=
          Matrix.mul_assoc _ _ _
      _ = (midRegs P k κ).op1 .out (Matrix.single x y 1) *
            ((midRegs P k κ).op1 (Oreg t) (Matrix.single x y 1) * braFO P k κ s) := by
          rw [braFO_mul_op1_of_ne P (by intro h; cases h) (Ireg_ne_Oreg s t).symm
            (fun h => hst (Oreg_injective h).symm)]
      _ = (midRegs P k κ).op1 .out (Matrix.single x y 1) *
            (midRegs P k κ).op1 (Oreg t) (Matrix.single x y 1) * braFO P k κ s :=
          (Matrix.mul_assoc _ _ _).symm
  have hQ_C : Qs P k κ s * tagCProj P k κ s = Qs P k κ s := by
    have hc : Commute (tagCProj P k κ s) ((psiRegs P k κ).bellAt .out (Oreg s)) :=
      tagCProj_commute_op2 P (k := k) (κ := κ) s (a := .out) (b := Oreg s)
        (by intro h; cases h) _
    rw [Qs, Matrix.mul_assoc, hc.symm.eq, ← Matrix.mul_assoc, tagCProj_mul_self]
  calc (braIO P k κ t * braFO P k κ s)ᴴ * (braIO P k κ t * braFO P k κ s)
      = (braFO P k κ s)ᴴ * ((braIO P k κ t)ᴴ * braIO P k κ t) * braFO P k κ s := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = (braFO P k κ s)ᴴ * (tagPProjMid P k κ t * ((midRegs P k κ).bellAt .out (Oreg t) *
          braFO P k κ s)) := by
        rw [braIO_conjTranspose_mul_braIO]; simp only [Matrix.mul_assoc]
    _ = (braFO P k κ s)ᴴ * (tagPProjMid P k κ t * braFO P k κ s) *
          (psiRegs P k κ).bellAt (Ireg s) (Oreg t) := by
        rw [← hbell]; simp only [Matrix.mul_assoc]
    _ = ((braFO P k κ s)ᴴ * braFO P k κ s) *
          (tagPProj P k κ t * (psiRegs P k κ).bellAt (Ireg s) (Oreg t)) := by
        rw [← braFO_mul_tagPProj_of_ne P hst.symm]; simp only [Matrix.mul_assoc]
    _ = Qs P k κ s * (tagCProj P k κ s * tagPProj P k κ t *
          (psiRegs P k κ).bellAt (Ireg s) (Oreg t)) := by
        rw [braFO_conjTranspose_mul_braFO, ← Qs]
        calc Qs P k κ s * (tagPProj P k κ t * (psiRegs P k κ).bellAt (Ireg s) (Oreg t))
            = (Qs P k κ s * tagCProj P k κ s) *
                (tagPProj P k κ t * (psiRegs P k κ).bellAt (Ireg s) (Oreg t)) := by rw [hQ_C]
          _ = Qs P k κ s * (tagCProj P k κ s * tagPProj P k κ t *
                (psiRegs P k κ).bellAt (Ireg s) (Oreg t)) := by simp only [Matrix.mul_assoc]
    _ = Qs P k κ s * Pst P k κ s t := rfl

end LAppFixedWeightsAux

/-- For `s ∉ sites`, `braFO s` intertwines the lifted fresh `P`-out sector projection on `PsiCfg`
with `liftEnvMid` on `MidCfg`. -/
theorem braFO_mul_liftEnv_fresh {s : Fin P.L} {sites : Finset (Fin P.L)} (hs : s ∉ sites)
    (a : ℕ) :
    braFO P k κ s * liftEnv P k κ ((envFreshSites P k κ false).sectorProj false a sites) =
      liftEnvMid P k κ ((envFreshSites P k κ false).sectorProj false a sites) * braFO P k κ s := by
  set F := envFreshSites P k κ false
  have hsym : ∀ T ∈ sites.powersetCard (a + 1),
      liftEnvMid P k κ (F.symProjAt false T) * braFO P k κ s =
        braFO P k κ s * liftEnv P k κ (F.symProjAt false T) := by
    intro T hT
    have hsT : s ∉ T := fun h => hs ((Finset.mem_powersetCard.mp hT).1 h)
    ext ⟨⟨u, h, z⟩, ref, e'⟩ ⟨⟨⟨a₁, h₁⟩, z₁⟩, ref₁, e⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : (∑ ω₂ : MidCfg P k κ,
        liftEnvMid P k κ (F.symProjAt false T) ((u, h, z), ref, e') ω₂ *
        braFO P k κ s ω₂ (((a₁, h₁), z₁), ref₁, e)) =
        if (h, z) = (h₁, z₁) ∧ ref = ref₁ ∧ e s = some (slotLab P s (.tagC u a₁)) then
          F.symProjAt false T e' (Function.update e s none) * (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹
        else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (u, h, z)]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single ref]
        · rw [Finset.sum_eq_single (Function.update e s none)]
          · simp only [liftEnvMid, Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte,
              one_mul, braFO, Matrix.of_apply, Function.update_self, true_and]
            by_cases hc : (h, z) = (h₁, z₁) ∧ ref = ref₁ ∧ e s = some (slotLab P s (.tagC u a₁))
            · simp [hc]
            · simp
          · intro e₂ _ he₂
            simp only [braFO, Matrix.of_apply]
            rw [if_neg (by tauto), mul_zero]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro ref₂ _ hr₂; refine Finset.sum_eq_zero fun e₂ _ => by
            simp [liftEnvMid, Matrix.kroneckerMap_apply, hr₂.symm]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro uhz₂ _ hne; refine Finset.sum_eq_zero fun re₂ _ => by
          simp [liftEnvMid, Matrix.kroneckerMap_apply, Matrix.one_apply, hne.symm]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hR : (∑ ω₂ : PsiCfg P k κ,
        braFO P k κ s ((u, h, z), ref, e') ω₂ *
        liftEnv P k κ (F.symProjAt false T) ω₂ (((a₁, h₁), z₁), ref₁, e)) =
        if (h, z) = (h₁, z₁) ∧ ref = ref₁ ∧ e' s = none then
          (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ *
            F.symProjAt false T (Function.update e' s (some (slotLab P s (.tagC u a₁)))) e
        else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ((a₁, h₁), z₁)]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single ref₁]
        · by_cases hc : (h, z) = (h₁, z₁) ∧ ref = ref₁ ∧ e' s = none
          · rw [if_pos hc]
            rw [Finset.sum_eq_single (Function.update e' s (some (slotLab P s (.tagC u a₁))))]
            · have hupd : Function.update
                  (Function.update e' s (some (slotLab P s (.tagC u a₁)))) s none = e' :=
                ((LAppFixedWeightsAux.env_eq_update_iff hc.2.2).mpr rfl).1
              simp [braFO, liftEnv, hc, hupd]
            · intro e₂ _ he₂
              simp only [braFO, Matrix.of_apply]
              rw [if_neg, zero_mul]
              rintro ⟨_, _, _, hu, hs2⟩
              exact he₂ ((LAppFixedWeightsAux.env_eq_update_iff hc.2.2).mp ⟨hu, hs2⟩)
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · rw [if_neg hc]
            refine Finset.sum_eq_zero fun e₂ _ => ?_
            simp only [braFO, Matrix.of_apply]
            rw [if_neg (by tauto), zero_mul]
        · intro ref₂ _ hr₂; refine Finset.sum_eq_zero fun e₂ _ => by simp [liftEnv, hr₂]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro ahz₂ _ hne; refine Finset.sum_eq_zero fun re₂ _ => by simp [liftEnv, hne]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hL, hR]
    by_cases hbase : (h, z) = (h₁, z₁) ∧ ref = ref₁
    · rcases hbase with ⟨h1, r1⟩
      simp only [h1, r1, true_and]
      by_cases hs1 : e' s = none
      · by_cases hs2 : e s = some (slotLab P s (.tagC u a₁))
        · simp only [hs1, hs2, ↓reduceIte]
          rw [mul_comm]
          congr 1
          have := (LAppFixedWeightsAux.envFreshP_symProjAt_of_not_mem P T hsT
            e' (Function.update e s none)).2 (by rw [hs1, Function.update_self])
            (some (slotLab P s (.tagC u a₁)))
          have heq1 : Function.update (Function.update e s none) s
              (some (slotLab P s (.tagC u a₁))) = e := by
            rw [Function.update_idem]
            funext j; by_cases hj : j = s
            · subst hj; simp [hs2]
            · simp [Function.update_of_ne hj]
          rw [heq1] at this
          exact this.symm
        · simp only [hs1, hs2, ↓reduceIte]
          have h0 := (LAppFixedWeightsAux.envFreshP_symProjAt_of_not_mem P T hsT
            (Function.update e' s (some (slotLab P s (.tagC u a₁)))) e).1
            (by rw [Function.update_self]; exact Ne.symm hs2)
          rw [show F.symProjAt false T _ e = 0 from h0, mul_zero]
      · by_cases hs2 : e s = some (slotLab P s (.tagC u a₁))
        · simp only [hs1, hs2, ↓reduceIte]
          have h0 := (LAppFixedWeightsAux.envFreshP_symProjAt_of_not_mem P T hsT
            e' (Function.update e s none)).1 (by rw [Function.update_self]; exact hs1)
          rw [show F.symProjAt false T e' _ = 0 from h0, zero_mul]
        · simp [hs1, hs2]
    · have hL0 : ¬ ((h, z) = (h₁, z₁) ∧ ref = ref₁ ∧ e s = some (slotLab P s (.tagC u a₁))) :=
        fun ⟨a, b, _⟩ => hbase ⟨a, b⟩
      have hR0 : ¬ ((h, z) = (h₁, z₁) ∧ ref = ref₁ ∧ e' s = none) :=
        fun ⟨a, b, _⟩ => hbase ⟨a, b⟩
      rw [if_neg hL0, if_neg hR0]
  have hN : liftEnvMid P k κ (F.Nsym false (a + 1) sites) * braFO P k κ s =
      braFO P k κ s * liftEnv P k κ (F.Nsym false (a + 1) sites) := by
    rw [SiteFamily.Nsym_def]
    have hsum1 : ∀ (S' : Finset (Finset (Fin P.L))) (f : Finset (Fin P.L) → CMatrix (LowEnv P k κ)),
        liftEnvMid P k κ (∑ x ∈ S', f x) = ∑ x ∈ S', liftEnvMid P k κ (f x) := by
      intro S' f; ext ⟨a₁, r₁, e₁⟩ ⟨a₂, r₂, e₂⟩
      simp [liftEnvMid, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    have hsum2 : ∀ (S' : Finset (Finset (Fin P.L))) (f : Finset (Fin P.L) → CMatrix (LowEnv P k κ)),
        liftEnv P k κ (∑ x ∈ S', f x) = ∑ x ∈ S', liftEnv P k κ (f x) := by
      intro S' f; ext ω' ω
      simp [liftEnv, Matrix.sum_apply]
    rw [hsum1, hsum2, Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl hsym
  have hNh : (F.Nsym false (a + 1) sites).IsHermitian := F.Nsym_isHermitian false (a + 1) sites
  have hLNh : (liftEnvMid P k κ (F.Nsym false (a + 1) sites)).IsHermitian := by
    rw [liftEnvMid, Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hNh.eq]
  have hRNh : (liftEnv P k κ (F.Nsym false (a + 1) sites)).IsHermitian :=
    LAppFixedWeightsAux.liftEnv_isHermitian P hNh
  have hres := LAppFixedWeightsAux.nullProj_mul_eq_of_mul_eq hLNh hRNh hN
  have h1 : nullProj (liftEnvMid P k κ (F.Nsym false (a + 1) sites)) =
      liftEnvMid P k κ (F.sectorProj false a sites) := by
    rw [liftEnvMid, LAppFixedWeightsAux.nullProj_one_kron (by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hNh.eq]),
      LAppFixedWeightsAux.nullProj_one_kron hNh]
    rfl
  have h2 : nullProj (liftEnv P k κ (F.Nsym false (a + 1) sites)) =
      liftEnv P k κ (F.sectorProj false a sites) :=
    LAppFixedWeightsAux.nullProj_liftEnv P hNh
  rw [h1, h2] at hres
  exact hres.symm

theorem midCenterOp_commute_liftEnvMid (M_R M_I : CMatrix (TC.Dat k)) (X : CMatrix (LowEnv P k κ)) :
    Commute (midCenterOp P k κ M_R M_I) (liftEnvMid P k κ X) := by
  change midCenterOp P k κ M_R M_I * liftEnvMid P k κ X =
    liftEnvMid P k κ X * midCenterOp P k κ M_R M_I
  ext ⟨⟨u₁, h₁, z₁⟩, ⟨c₁, i₁, h'₁⟩, e₁⟩ ⟨⟨u₂, h₂, z₂⟩, ⟨c₂, i₂, h'₂⟩, e₂⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [midCenterOp, liftEnvMid, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have hL : (∑ u : TC.Dat k, ∑ h : Fin 2, ∑ z : P.Junk, ∑ c : Fin 2, ∑ i : TC.Dat k,
      ∑ h' : Fin 2, ∑ e : LowEnv P k κ,
        (if (h₁, z₁) = (h, z) ∧ c₁ = c ∧ h'₁ = h' ∧ e₁ = e then M_R i₁ i * M_I u₁ u else 0) *
        ((if (u, h, z) = (u₂, h₂, z₂) then (1 : ℂ) else 0) *
          ((if (c, i, h') = (c₂, i₂, h'₂) then (1 : ℂ) else 0) * X e e₂))) =
      if (h₁, z₁) = (h₂, z₂) ∧ c₁ = c₂ ∧ h'₁ = h'₂ then
        M_R i₁ i₂ * M_I u₁ u₂ * X e₁ e₂
      else 0 := by
    rw [Finset.sum_eq_single u₂]
    · rw [Finset.sum_eq_single h₂]
      · rw [Finset.sum_eq_single z₂]
        · rw [Finset.sum_eq_single c₂]
          · rw [Finset.sum_eq_single i₂]
            · rw [Finset.sum_eq_single h'₂]
              · rw [Finset.sum_eq_single e₁]
                · simp
                · intro e _ he; simp [he.symm]
                · intro h0; exact absurd (Finset.mem_univ _) h0
              · intro h' _ hh'; refine Finset.sum_eq_zero fun e _ => by simp [hh']
              · intro h0; exact absurd (Finset.mem_univ _) h0
            · intro i _ hi; refine Finset.sum_eq_zero fun h' _ =>
                Finset.sum_eq_zero fun e _ => by simp [hi]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · intro c _ hc; refine Finset.sum_eq_zero fun i _ =>
              Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun e _ => by simp [hc]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro z _ hz; refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun i _ =>
            Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun e _ => by simp [hz]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro h _ hh; refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun c _ =>
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun h' _ =>
          Finset.sum_eq_zero fun e _ => by simp [hh]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro u _ hu; refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun z _ =>
        Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun i _ =>
        Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun e _ => by simp [hu]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hR : (∑ u : TC.Dat k, ∑ h : Fin 2, ∑ z : P.Junk, ∑ c : Fin 2, ∑ i : TC.Dat k,
      ∑ h' : Fin 2, ∑ e : LowEnv P k κ,
        ((if (u₁, h₁, z₁) = (u, h, z) then (1 : ℂ) else 0) *
          ((if (c₁, i₁, h'₁) = (c, i, h') then (1 : ℂ) else 0) * X e₁ e)) *
        (if (h, z) = (h₂, z₂) ∧ c = c₂ ∧ h' = h'₂ ∧ e = e₂ then M_R i i₂ * M_I u u₂ else 0)) =
      if (h₁, z₁) = (h₂, z₂) ∧ c₁ = c₂ ∧ h'₁ = h'₂ then
        X e₁ e₂ * (M_R i₁ i₂ * M_I u₁ u₂)
      else 0 := by
    rw [Finset.sum_eq_single u₁]
    · rw [Finset.sum_eq_single h₁]
      · rw [Finset.sum_eq_single z₁]
        · rw [Finset.sum_eq_single c₁]
          · rw [Finset.sum_eq_single i₁]
            · rw [Finset.sum_eq_single h'₁]
              · rw [Finset.sum_eq_single e₂]
                · simp
                · intro e _ he; simp [he]
                · intro h0; exact absurd (Finset.mem_univ _) h0
              · intro h' _ hh'; refine Finset.sum_eq_zero fun e _ => by simp [Ne.symm hh']
              · intro h0; exact absurd (Finset.mem_univ _) h0
            · intro i _ hi; refine Finset.sum_eq_zero fun h' _ =>
                Finset.sum_eq_zero fun e _ => by simp [Ne.symm hi]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · intro c _ hc; refine Finset.sum_eq_zero fun i _ =>
              Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun e _ => by simp [Ne.symm hc]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro z _ hz; refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun i _ =>
            Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun e _ => by simp [Ne.symm hz]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro h _ hh; refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun c _ =>
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun h' _ =>
          Finset.sum_eq_zero fun e _ => by simp [Ne.symm hh]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro u _ hu; refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun z _ =>
        Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun i _ =>
        Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun e _ => by simp [Ne.symm hu]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hL, hR]
  split_ifs <;> ring

/-- `PortBound` on the fresh outward `O_t` list (dimension `n = 2^k`):
`∑_{t ∈ sites} ‖braIO t *ᵥ (G_P *ᵥ x)‖² ≤ (1 + a / 2^k) ‖x‖²`. -/
theorem sum_normSq_braIO_sector_le (hPB : PortBound) (sites : Finset (Fin P.L)) (a : ℕ)
    (x : MidCfg P k κ → ℂ) :
    ∑ t ∈ sites, ∑ q : RestCfg P k κ × (TC.Dat k × TC.Dat k),
        ‖(braIO P k κ t *ᵥ
          (liftEnvMid P k κ ((envFreshSites P k κ false).sectorProj false a sites) *ᵥ x)) q‖ ^ 2 ≤
      (1 + (a : ℝ) / (2 : ℝ) ^ k) * ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
  set G := (envFreshSites P k κ false).sectorProj false a sites
  set GP := liftEnvMid P k κ G
  let slice : Finset (Fin P.L) → MidCfg P k κ → ℂ := fun U ω' =>
    if ∀ j ∈ sites, isSlotTagP P j (ω'.2.2 j) = true ↔ j ∈ U then x ω' else 0
  let tagSet : LowEnv P k κ → Finset (Fin P.L) := fun e =>
    sites.filter fun j => isSlotTagP P j (e j) = true
  have hmem_iff : ∀ (U : Finset (Fin P.L)) (hU : U ⊆ sites) (e : LowEnv P k κ),
      (∀ j ∈ sites, isSlotTagP P j (e j) = true ↔ j ∈ U) ↔ tagSet e = U := by
    intro U hU e
    constructor
    · intro h; ext j; simp only [tagSet, Finset.mem_filter]
      exact ⟨fun ⟨hj, ht⟩ => (h j hj).mp ht, fun hj => ⟨hU hj, (h j (hU hj)).mpr hj⟩⟩
    · intro h j hj; rw [← h]; simp [tagSet, hj]
  have hx_sum : x = ∑ U ∈ sites.powerset, slice U := by
    funext ω'; rw [Finset.sum_apply, Finset.sum_eq_single (tagSet ω'.2.2)]
    · have h := (hmem_iff (tagSet ω'.2.2) (Finset.filter_subset _ _) ω'.2.2).mpr rfl
      exact (if_pos h).symm
    · intro U hU hne
      have := mt (hmem_iff U (Finset.mem_powerset.mp hU) ω'.2.2).mp (Ne.symm hne)
      exact if_neg this
    · intro h0; exact absurd (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) h0
  have hnorm_sum : ∑ U ∈ sites.powerset, ∑ ω' : MidCfg P k κ, ‖slice U ω'‖ ^ 2 =
      ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    rw [Finset.sum_eq_single (tagSet ω'.2.2)]
    · have h := (hmem_iff (tagSet ω'.2.2) (Finset.filter_subset _ _) ω'.2.2).mpr rfl
      exact congrArg (fun z => ‖z‖ ^ 2) (if_pos h)
    · intro U hU hne
      have := mt (hmem_iff U (Finset.mem_powerset.mp hU) ω'.2.2).mp (Ne.symm hne)
      simp only [slice, if_neg this, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
    · intro h0; exact absurd (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) h0
  have hslice_orth : ∀ t ∈ sites, ∀ q : RestCfg P k κ × (TC.Dat k × TC.Dat k),
      ‖(braIO P k κ t *ᵥ (GP *ᵥ x)) q‖ ^ 2 =
        ∑ U ∈ sites.powerset.filter (fun U => t ∈ U),
          ‖(braIO P k κ t *ᵥ (GP *ᵥ slice U)) q‖ ^ 2 := by
    intro t ht q
    let U₀ : Finset (Fin P.L) := insert t (sites.filter fun j => isSlotTagP P j (q.1.2.2 j) = true)
    have hU₀_mem : U₀ ∈ sites.powerset.filter (fun U => t ∈ U) := by
      simp only [Finset.mem_filter, Finset.mem_powerset, U₀]
      refine ⟨Finset.insert_subset ht (Finset.filter_subset _ _), Finset.mem_insert_self _ _⟩
    have hvan : ∀ U ∈ sites.powerset, U ≠ U₀ →
        (braIO P k κ t *ᵥ (GP *ᵥ slice U)) q = 0 := by
      intro U hU hne
      have hcomm := LAppFixedWeightsAux.envSites_sectorProj_preserves_tag P
        (envFreshSites P k κ false) (isSlotTagP P) (LAppFixedWeightsAux.envFreshP_preserves_tagP P)
        sites a U
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun ω' _ => ?_
      by_cases hcond : ∀ j ∈ sites, isSlotTagP P j (ω'.2.2 j) = true ↔ j ∈ U
      · rw [show braIO P k κ t q ω' = 0 from ?_, zero_mul]
        simp only [braIO, Matrix.of_apply]
        rw [if_neg]
        rintro ⟨_, _, _, _, hupd, ht_tag⟩
        apply hne
        ext j
        have h1 := hcond j
        by_cases hjt : j = t
        · subst hjt
          simp only [U₀, Finset.mem_insert, true_or, iff_true]
          exact (h1 ht).mp ((isSlotTagP_eq_true_iff P j _).mpr ⟨_, _, ht_tag⟩)
        · simp only [U₀, Finset.mem_insert, hjt, false_or, Finset.mem_filter]
          constructor
          · intro hjU
            have hjS : j ∈ sites := Finset.mem_powerset.mp hU hjU
            have heq_j := congrFun hupd j
            simp only [Function.update_of_ne hjt] at heq_j
            exact ⟨hjS, by rwa [← heq_j, h1 hjS]⟩
          · rintro ⟨hjS, htag⟩
            have heq_j := congrFun hupd j
            simp only [Function.update_of_ne hjt] at heq_j
            exact (h1 hjS).mp (by rwa [heq_j])
      · have h0 : (GP *ᵥ slice U) ω' = 0 := by
          have hslice_eq : (GP *ᵥ slice U) ω' =
              (G *ᵥ fun e => slice U (ω'.1, ω'.2.1, e)) ω'.2.2 := by
            show (((1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ
              ((1 : CMatrix (LC.Ref k)) ⊗ₖ G)) *ᵥ slice U) (ω'.1, ω'.2.1, ω'.2.2) = _
            rw [LAppFixedWeightsAux.one_kron_mulVec_apply,
              LAppFixedWeightsAux.one_kron_mulVec_apply]
          have hp : (Matrix.diagonal fun e => if (∀ j ∈ sites, isSlotTagP P j (e j) = true ↔ j ∈ U)
              then (1 : ℂ) else 0) *ᵥ (fun e => slice U (ω'.1, ω'.2.1, e)) =
              fun e => slice U (ω'.1, ω'.2.1, e) := by
            funext e; rw [Matrix.mulVec_diagonal]; simp only [slice]; split_ifs <;> simp
          rw [hslice_eq, ← hp, Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec,
            Matrix.mulVec_diagonal, if_neg hcond, zero_mul]
        simp [h0]
    have hval : (braIO P k κ t *ᵥ (GP *ᵥ x)) q =
        (braIO P k κ t *ᵥ (GP *ᵥ slice U₀)) q := by
      conv_lhs => rw [hx_sum]
      rw [Matrix.mulVec_sum, Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_eq_single U₀]
      · intro U hU hne; exact hvan U hU hne
      · intro h0; exact absurd (Finset.mem_filter.mp hU₀_mem).1 h0
    rw [hval, Finset.sum_eq_single U₀]
    · intro U hU hne
      rw [hvan U (Finset.mem_filter.mp hU).1 hne]; simp
    · intro h0; exact absurd hU₀_mem h0
  calc ∑ t ∈ sites, ∑ q : RestCfg P k κ × (TC.Dat k × TC.Dat k),
          ‖(braIO P k κ t *ᵥ (GP *ᵥ x)) q‖ ^ 2
      = ∑ t ∈ sites, ∑ U ∈ sites.powerset.filter (fun U => t ∈ U),
          ∑ q : RestCfg P k κ × (TC.Dat k × TC.Dat k),
            ‖(braIO P k κ t *ᵥ (GP *ᵥ slice U)) q‖ ^ 2 := by
        refine Finset.sum_congr rfl fun t ht => ?_
        simp_rw [hslice_orth t ht]
        exact Finset.sum_comm
    _ = ∑ U ∈ sites.powerset, ∑ t ∈ U,
          ∑ q : RestCfg P k κ × (TC.Dat k × TC.Dat k),
            ‖(braIO P k κ t *ᵥ (GP *ᵥ slice U)) q‖ ^ 2 := by
        have h1 : ∀ t ∈ sites,
            ∑ U ∈ sites.powerset.filter (fun U => t ∈ U),
              ∑ q : RestCfg P k κ × (TC.Dat k × TC.Dat k),
                ‖(braIO P k κ t *ᵥ (GP *ᵥ slice U)) q‖ ^ 2 =
            ∑ U ∈ sites.powerset,
              if t ∈ U then ∑ q : RestCfg P k κ × (TC.Dat k × TC.Dat k),
                ‖(braIO P k κ t *ᵥ (GP *ᵥ slice U)) q‖ ^ 2 else 0 :=
          fun _ _ => Finset.sum_filter _ _
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun U hU => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hU)]
    _ ≤ ∑ U ∈ sites.powerset,
          (1 + (a : ℝ) / (2 : ℝ) ^ k) * ∑ ω' : MidCfg P k κ, ‖slice U ω'‖ ^ 2 :=
        Finset.sum_le_sum fun U hU =>
          LAppFixedWeightsAux.sum_normSq_braIO_slice P hPB sites a U (Finset.mem_powerset.mp hU)
            (slice U) (fun ω' hω' => if_neg hω')
    _ = (1 + (a : ℝ) / (2 : ℝ) ^ k) * ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
        rw [← Finset.mul_sum, hnorm_sum]

end BraIO

section FreshNorms

open scoped Matrix.Norms.L2Operator

/-- The mass of `fixedPsi` outside `G_C G_P` (both fresh row sectors at level
`fixedSectorBound β' k`) is at most `8 · (1/4)^(fixedSectorBound β' k + 1)` via
`fixed_exceptional_twoSided_le`. -/
theorem normSq_one_sub_freshCP_fixedPsi_le (fp : FixedParams) {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    {q : ℕ} (hP : P.CountLE q q) {β' : ℝ} (hβ0 : 0 < β') (hβ1 : β' ≤ 1 / 2)
    (hq : (q : ℝ) ≤ fixedTailC β' * ((2 : ℝ) ^ k) ^ 2)
    (π : Bool) (t : FixedHidden fp k) :
    ∑ ω : PsiCfg P k (fp.Rows k),
      ‖((1 - liftEnv P k (fp.Rows k)
          ((envFreshSites P k (fp.Rows k) true).sectorProj false
              (fixedSectorBound β' k) (slotSet P (!π)) *
            (envFreshSites P k (fp.Rows k) false).sectorProj false
              (fixedSectorBound β' k) (slotSet P π))) *ᵥ
        fixedPsi fp P S π t) ω‖ ^ 2 ≤
      8 * (1 / 4 : ℝ) ^ (fixedSectorBound β' k + 1) := by
  set a := fixedSectorBound β' k
  set GCP := (envFreshSites P k (fp.Rows k) true).sectorProj false a (slotSet P (!π)) *
    (envFreshSites P k (fp.Rows k) false).sectorProj false a (slotSet P π)
  set Gtwo := twoSidedSectorProj P k (fp.Rows k) (slotsA P) (slotsB P)
    (FreshBounds.uniform a) (FreshBounds.uniform a)
  set v := fixedPsi fp P S π t
  have hfac_env : (1 - GCP) * (1 - Gtwo) = 1 - GCP := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
      LAppFixedWeightsAux.freshCP_mul_twoSided (k := k) (κ := fp.Rows k) P π a, sub_self, sub_zero]
  have hlift_one : liftEnv P k (fp.Rows k) (1 : CMatrix (LowEnv P k (fp.Rows k))) = 1 := by
    ext ⟨a₁, r₁, e₁⟩ ⟨a₂, r₂, e₂⟩
    simp only [liftEnv, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h : a₁ = a₂ ∧ r₁ = r₂ ∧ e₁ = e₂
    · rcases h with ⟨rfl, rfl, rfl⟩; simp
    · rw [if_neg h]
      by_cases ha : a₁ = a₂ ∧ r₁ = r₂
      · rw [if_pos ha, if_neg (fun he => h ⟨ha.1, ha.2, he⟩)]
      · rw [if_neg ha]
  have hlift_sub : ∀ X Y : CMatrix (LowEnv P k (fp.Rows k)),
      liftEnv P k (fp.Rows k) (X - Y) = liftEnv P k (fp.Rows k) X - liftEnv P k (fp.Rows k) Y := by
    intro X Y; ext ω' ω; simp only [liftEnv, Matrix.of_apply, Matrix.sub_apply]
    split_ifs <;> simp
  have hfac : (1 - liftEnv P k (fp.Rows k) GCP) * (1 - liftEnv P k (fp.Rows k) Gtwo) =
      1 - liftEnv P k (fp.Rows k) GCP := by
    rw [← hlift_one, ← hlift_sub, ← hlift_sub, ← liftEnv_mul, hfac_env]
  obtain ⟨hGh, hGp⟩ := LAppFixedWeightsAux.freshCP_isHermitian_idem (k := k) (κ := fp.Rows k) P π a
  have h1Gh : (1 - liftEnv P k (fp.Rows k) GCP).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (LAppFixedWeightsAux.liftEnv_isHermitian P hGh).eq]
  have h1Gp : (1 - liftEnv P k (fp.Rows k) GCP) * (1 - liftEnv P k (fp.Rows k) GCP) =
      1 - liftEnv P k (fp.Rows k) GCP := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, ← liftEnv_mul, hGp]
    abel
  have h1 : (1 - liftEnv P k (fp.Rows k) GCP) *ᵥ v =
      (1 - liftEnv P k (fp.Rows k) GCP) *ᵥ ((1 - liftEnv P k (fp.Rows k) Gtwo) *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, hfac]
  have h2 := LAppFixedWeightsAux.normSq_hermIdem_mulVec_le h1Gh h1Gp
    ((1 - liftEnv P k (fp.Rows k) Gtwo) *ᵥ v)
  have h3 := fixed_exceptional_twoSided_le fp P S hP hβ0 hβ1 hq π t
  rw [h1]
  exact h2.trans h3

/-- **Two-fresh-halves bound (`≤ 4`)** with the reference test `Φ_{R I_{t'}}` dropped (reused by
both `[X2b]` and the `I - K_t` part of `[X3]`, `locations.tex` lines 278–279, 301–302). -/
theorem sum_normSq_dropped_ref_le (hPB : PortBound) (fp : FixedParams) {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    {q : ℕ} (hP : P.CountLE q q) {β' : ℝ} (hβ0 : 0 < β') (hβ1 : β' ≤ 1 / 8)
    (hq : (q : ℝ) ≤ fixedTailC β' * ((2 : ℝ) ^ k) ^ 2)
    (htail : 16 * ((2 : ℝ) ^ k) ^ 4 * (1 / 4 : ℝ) ^ (fixedSectorBound β' k + 1) ≤ 1)
    (π : Bool) (t : FixedHidden fp k) {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1) :
    ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
      (star (fixedPsi fp P S π t) ⬝ᵥ
        ((((psiRegs P k (fp.Rows k)).op1 (Oreg t') E₀)ᴴ *
          (Qs P k (fp.Rows k) s * Pst P k (fp.Rows k) s t') *
          (psiRegs P k (fp.Rows k)).op1 (Oreg t') E₀) *ᵥ
          fixedPsi fp P S π t)).re ≤ 4 := by
  set a := fixedSectorBound β' k
  set κ := fp.Rows k
  set v := fixedPsi fp P S π t
  set GC_env := (envFreshSites P k κ true).sectorProj false a (slotSet P (!π))
  set GP_env := (envFreshSites P k κ false).sectorProj false a (slotSet P π)
  set G_psi := liftEnv P k κ (GC_env * GP_env)
  set GP_mid := liftEnvMid P k κ GP_env
  set C := midCenterOp P k κ 1 E₀ᵀ
  have h1 : ‖(1 : CMatrix (TC.Dat k))‖ ≤ 1 := TC.norm_one_le
  have hET : ‖E₀ᵀ‖ ≤ 1 := (LAppFixedWeightsAux.norm_transpose_le E₀).trans hE
  have hterm_eq : ∀ s ∈ slotSet P (!π), ∀ t' ∈ slotSet P π,
      (star v ⬝ᵥ
        ((((psiRegs P k κ).op1 (Oreg t') E₀)ᴴ *
          (Qs P k κ s * Pst P k κ s t') *
          (psiRegs P k κ).op1 (Oreg t') E₀) *ᵥ v)).re =
      ∑ r : RestCfg P k κ × (TC.Dat k × TC.Dat k),
        ‖((braIO P k κ t' * C * braFO P k κ s) *ᵥ v) r‖ ^ 2 := by
    intro s hs t' ht'
    have hst : s ≠ t' := fun h => ne_of_mem_slotSet_ne (Bool.not_ne_self π) hs ht' h
    have hfac : braIO P k κ t' * braFO P k κ s * (psiRegs P k κ).op1 (Oreg t') E₀ =
        braIO P k κ t' * C * braFO P k κ s := by
      calc braIO P k κ t' * braFO P k κ s * (psiRegs P k κ).op1 (Oreg t') E₀
          = braIO P k κ t' * (braFO P k κ s * (psiRegs P k κ).op1 (Oreg t') E₀) :=
            Matrix.mul_assoc _ _ _
        _ = braIO P k κ t' * ((midRegs P k κ).op1 (Oreg t') E₀ * braFO P k κ s) := by
            rw [braFO_mul_op1_of_ne P (by intro h; cases h) (Ireg_ne_Oreg s t').symm
              (fun h => hst (Oreg_injective h).symm)]
        _ = (braIO P k κ t' * (midRegs P k κ).op1 (Oreg t') E₀) * braFO P k κ s :=
            (Matrix.mul_assoc _ _ _).symm
        _ = (braIO P k κ t' * C) * braFO P k κ s := by
            rw [LAppFixedWeightsAux.braIO_mul_op1_slotOut_eq]
    rw [LAppFixedWeightsAux.normSq_mulVec_eq_re_quad, ← hfac, Matrix.conjTranspose_mul]
    congr 2
    rw [← LAppFixedWeightsAux.braIO_mul_braFO_conj P hst]
    simp only [Matrix.mul_assoc]
  have hsplit : ∀ s ∈ slotSet P (!π), ∀ t' ∈ slotSet P π,
      ∀ r : RestCfg P k κ × (TC.Dat k × TC.Dat k),
      ‖((braIO P k κ t' * C * braFO P k κ s) *ᵥ v) r‖ ^ 2 ≤
        2 * ‖(braIO P k κ t' *ᵥ (GP_mid *ᵥ (C *ᵥ (braFO P k κ s *ᵥ (liftEnv P k κ GC_env *ᵥ v))))) r‖ ^ 2 +
        2 * ‖(braIO P k κ t' *ᵥ (C *ᵥ (braFO P k κ s *ᵥ ((1 - G_psi) *ᵥ v)))) r‖ ^ 2 := by
    intro s hs t' _ r
    have hs_not : s ∉ slotSet P π := fun hs' =>
      ne_of_mem_slotSet_ne (Bool.not_ne_self π) hs hs' rfl
    have hv : v = G_psi *ᵥ v + (1 - G_psi) *ᵥ v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    have htyp : (braIO P k κ t' * C * braFO P k κ s) *ᵥ (G_psi *ᵥ v) =
        braIO P k κ t' *ᵥ (GP_mid *ᵥ (C *ᵥ (braFO P k κ s *ᵥ (liftEnv P k κ GC_env *ᵥ v)))) := by
      have hG_split : G_psi *ᵥ v = liftEnv P k κ GP_env *ᵥ (liftEnv P k κ GC_env *ᵥ v) := by
        have hdisj : Disjoint (slotSet P (!π)) (slotSet P π) :=
          Finset.disjoint_left.mpr fun _ h1 h2 =>
            ne_of_mem_slotSet_ne (Bool.not_ne_self π) h1 h2 rfl
        have hc := envFreshSites_sectorProj_commute_disjoint (k := k) (κ := κ) P true false false false a a hdisj
        rw [Matrix.mulVec_mulVec, ← liftEnv_mul, hc.symm.eq]
      rw [hG_split]
      calc (braIO P k κ t' * C * braFO P k κ s) *ᵥ
              (liftEnv P k κ GP_env *ᵥ (liftEnv P k κ GC_env *ᵥ v))
          = braIO P k κ t' *ᵥ (C *ᵥ (braFO P k κ s *ᵥ
              (liftEnv P k κ GP_env *ᵥ (liftEnv P k κ GC_env *ᵥ v)))) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = braIO P k κ t' *ᵥ (C *ᵥ (GP_mid *ᵥ
              (braFO P k κ s *ᵥ (liftEnv P k κ GC_env *ᵥ v)))) := by
            congr 2
            rw [Matrix.mulVec_mulVec, braFO_mul_liftEnv_fresh P hs_not a, ← Matrix.mulVec_mulVec]
        _ = braIO P k κ t' *ᵥ (GP_mid *ᵥ (C *ᵥ
              (braFO P k κ s *ᵥ (liftEnv P k κ GC_env *ᵥ v)))) := by
            congr 1
            rw [Matrix.mulVec_mulVec, (midCenterOp_commute_liftEnvMid P 1 E₀ᵀ GP_env).eq,
              ← Matrix.mulVec_mulVec]
    have hatyp : (braIO P k κ t' * C * braFO P k κ s) *ᵥ ((1 - G_psi) *ᵥ v) =
        braIO P k κ t' *ᵥ (C *ᵥ (braFO P k κ s *ᵥ ((1 - G_psi) *ᵥ v))) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    conv_lhs => rw [hv, Matrix.mulVec_add, htyp, hatyp, Pi.add_apply]
    exact LAppFixedWeightsAux.norm_add_sq_le _ _
  have ha_div : (a : ℝ) / (2 : ℝ) ^ k ≤ β' := by
    have hn : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [div_le_iff₀ hn]
    exact fixedSectorBound_le hβ0.le k
  have htyp_le : ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
      ∑ r : RestCfg P k κ × (TC.Dat k × TC.Dat k),
        ‖(braIO P k κ t' *ᵥ (GP_mid *ᵥ (C *ᵥ (braFO P k κ s *ᵥ (liftEnv P k κ GC_env *ᵥ v))))) r‖ ^ 2 ≤
      3 / 2 := by
    calc ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
            ∑ r : RestCfg P k κ × (TC.Dat k × TC.Dat k),
              ‖(braIO P k κ t' *ᵥ (GP_mid *ᵥ (C *ᵥ (braFO P k κ s *ᵥ (liftEnv P k κ GC_env *ᵥ v))))) r‖ ^ 2
        ≤ ∑ s ∈ slotSet P (!π), (1 + (a : ℝ) / (2 : ℝ) ^ k) *
            ∑ ω' : MidCfg P k κ,
              ‖(C *ᵥ (braFO P k κ s *ᵥ (liftEnv P k κ GC_env *ᵥ v))) ω'‖ ^ 2 :=
          Finset.sum_le_sum fun s _ => sum_normSq_braIO_sector_le P hPB (slotSet P π) a _
      _ ≤ ∑ s ∈ slotSet P (!π), (1 + (a : ℝ) / (2 : ℝ) ^ k) *
            ∑ ω' : MidCfg P k κ, ‖(braFO P k κ s *ᵥ (liftEnv P k κ GC_env *ᵥ v)) ω'‖ ^ 2 :=
          Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left (normSq_midCenterOp_mulVec_le P h1 hET _) (by positivity)
      _ = (1 + (a : ℝ) / (2 : ℝ) ^ k) *
            ∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k κ,
              ‖(braFO P k κ s *ᵥ (liftEnv P k κ GC_env *ᵥ v)) ω'‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + (a : ℝ) / (2 : ℝ) ^ k) *
            ((1 + (a : ℝ) / (2 : ℝ) ^ k) * ∑ ω : PsiCfg P k κ, ‖v ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_normSq_braFO_sector_le P hPB (slotSet P (!π)) a v)
            (by positivity)
      _ ≤ (1 + β') * ((1 + β') * 1) := by
          have hv1 : ∑ ω : PsiCfg P k κ, ‖v ω‖ ^ 2 ≤ 1 := normSq_fixedPsi_le_one fp P S π t
          refine mul_le_mul (by linarith)
            (mul_le_mul (by linarith) hv1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (by linarith))
            (by positivity) (by linarith)
      _ ≤ 3 / 2 := by nlinarith
  have hcard_le : ∀ b : Bool, ((slotSet P b).card : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := by
    intro b
    have hq_le : (q : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 :=
      hq.trans (mul_le_of_le_one_left (by positivity)
        (fixedTailC_le_one hβ0.le (by linarith)))
    have hc : (slotSet P b).card ≤ q := by
      rw [card_slotSet]; cases b; exact hP.1; exact hP.2
    exact (Nat.cast_le.mpr hc).trans hq_le
  have hatyp_le : ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
      ∑ r : RestCfg P k κ × (TC.Dat k × TC.Dat k),
        ‖(braIO P k κ t' *ᵥ (C *ᵥ (braFO P k κ s *ᵥ ((1 - G_psi) *ᵥ v)))) r‖ ^ 2 ≤
      8 * ((2 : ℝ) ^ k) ^ 4 * (1 / 4 : ℝ) ^ (a + 1) := by
    calc ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
            ∑ r : RestCfg P k κ × (TC.Dat k × TC.Dat k),
              ‖(braIO P k κ t' *ᵥ (C *ᵥ (braFO P k κ s *ᵥ ((1 - G_psi) *ᵥ v)))) r‖ ^ 2
        ≤ ∑ _s ∈ slotSet P (!π), ∑ _t' ∈ slotSet P π,
            ∑ ω : PsiCfg P k κ, ‖((1 - G_psi) *ᵥ v) ω‖ ^ 2 :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t' _ =>
            (normSq_braIO_mulVec_le P t' _).trans
              ((normSq_midCenterOp_mulVec_le P h1 hET _).trans
                (normSq_braFO_mulVec_le P s _))
      _ = ((slotSet P (!π)).card : ℝ) * ((slotSet P π).card : ℝ) *
            ∑ ω : PsiCfg P k κ, ‖((1 - G_psi) *ᵥ v) ω‖ ^ 2 := by
          simp [mul_assoc]
      _ ≤ (((2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ k) ^ 2) * (8 * (1 / 4 : ℝ) ^ (a + 1)) :=
          mul_le_mul
            (mul_le_mul (hcard_le (!π)) (hcard_le π) (by positivity) (by positivity))
            (normSq_one_sub_freshCP_fixedPsi_le fp P S hP hβ0 (by linarith) hq π t)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 8 * ((2 : ℝ) ^ k) ^ 4 * (1 / 4 : ℝ) ^ (a + 1) := by ring
  calc ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
          (star v ⬝ᵥ
            ((((psiRegs P k κ).op1 (Oreg t') E₀)ᴴ *
              (Qs P k κ s * Pst P k κ s t') *
              (psiRegs P k κ).op1 (Oreg t') E₀) *ᵥ v)).re
      = ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
          ∑ r : RestCfg P k κ × (TC.Dat k × TC.Dat k),
            ‖((braIO P k κ t' * C * braFO P k κ s) *ᵥ v) r‖ ^ 2 :=
        Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t' ht' => hterm_eq s hs t' ht'
    _ ≤ ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
          ∑ r : RestCfg P k κ × (TC.Dat k × TC.Dat k),
            (2 * ‖(braIO P k κ t' *ᵥ (GP_mid *ᵥ (C *ᵥ (braFO P k κ s *ᵥ (liftEnv P k κ GC_env *ᵥ v))))) r‖ ^ 2 +
             2 * ‖(braIO P k κ t' *ᵥ (C *ᵥ (braFO P k κ s *ᵥ ((1 - G_psi) *ᵥ v)))) r‖ ^ 2) :=
        Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t' ht' =>
          Finset.sum_le_sum fun r _ => hsplit s hs t' ht' r
    _ = 2 * ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
            ∑ r : RestCfg P k κ × (TC.Dat k × TC.Dat k),
              ‖(braIO P k κ t' *ᵥ (GP_mid *ᵥ (C *ᵥ (braFO P k κ s *ᵥ (liftEnv P k κ GC_env *ᵥ v))))) r‖ ^ 2 +
        2 * ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
            ∑ r : RestCfg P k κ × (TC.Dat k × TC.Dat k),
              ‖(braIO P k κ t' *ᵥ (C *ᵥ (braFO P k κ s *ᵥ ((1 - G_psi) *ᵥ v)))) r‖ ^ 2 := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * (3 / 2) + 2 * (8 * ((2 : ℝ) ^ k) ^ 4 * (1 / 4 : ℝ) ^ (a + 1)) := by linarith
    _ ≤ 4 := by linarith

/-- **Pointwise total squared-norm bound (`≤ 4`) for `[X2b]`**: dropping the reference test
`Φ_{R I_{t'}}` and the contraction `(D₀)_R` reduces the sum to `sum_normSq_dropped_ref_le`. -/
theorem fixed_total_normSq_le (hPB : PortBound) (fp : FixedParams) {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    {q : ℕ} (hP : P.CountLE q q) {β' : ℝ} (hβ0 : 0 < β') (hβ1 : β' ≤ 1 / 8)
    (hq : (q : ℝ) ≤ fixedTailC β' * ((2 : ℝ) ^ k) ^ 2)
    (htail : 16 * ((2 : ℝ) ^ k) ^ 4 * (1 / 4 : ℝ) ^ (fixedSectorBound β' k + 1) ≤ 1)
    (π : Bool) (t : FixedHidden fp k) {D₀ E₀ : CMatrix (TC.Dat k)}
    (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1) :
    ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π, ∑ ω' : RestCfg P k (fp.Rows k),
      ‖(Γ P k (fp.Rows k) s t' *ᵥ
        ((psiRegs P k (fp.Rows k)).op1 .ref D₀ *ᵥ
          ((psiRegs P k (fp.Rows k)).op1 (Oreg t') E₀ *ᵥ
            fixedPsi fp P S π t))) ω'‖ ^ 2 ≤ 4 := by
  set κ := fp.Rows k
  set v := fixedPsi fp P S π t
  have hdrop := sum_normSq_dropped_ref_le hPB fp P S hP hβ0 hβ1 hq htail π t hE
  have hsum : ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π, ∑ ω' : RestCfg P k κ,
        ‖(Γ P k κ s t' *ᵥ
          ((psiRegs P k κ).op1 .ref D₀ *ᵥ
            ((psiRegs P k κ).op1 (Oreg t') E₀ *ᵥ v))) ω'‖ ^ 2 ≤
      ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
        (star v ⬝ᵥ ((((psiRegs P k κ).op1 (Oreg t') E₀)ᴴ *
          (Qs P k κ s * Pst P k κ s t') *
          (psiRegs P k κ).op1 (Oreg t') E₀) *ᵥ v)).re := by
    refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t' ht' => ?_
    have hst : s ≠ t' := fun h => ne_of_mem_slotSet_ne (Bool.not_ne_self π) hs ht' h
    rw [normSq_Γ_mulVec P hst]
    set ℛ := psiRegs P k κ
    set QP := Qs P k κ s * Pst P k κ s t'
    obtain ⟨hQPh, hQPp⟩ := LAppFixedWeightsAux.Qs_mul_Pst_isHermitian_idem (k := k) (κ := κ) P hst
    have hL_comm_QP : Commute QP (Lt P k κ t') := by
      have h1 : Commute (Qs P k κ s) (Lt P k κ t') :=
        ((tagPProj_commute_tagCProj P t' s).symm.mul_left
          (tagPProj_commute_op2 P t' (a := .out) (b := Oreg s) (by intro h; cases h) _).symm).mul_right
          ((tagCProj_commute_op2 P s (a := .ref) (b := Ireg t') (by intro h; cases h) _).mul_left
            (ℛ.op2_commute_of_disjoint (a := .out) (b := Oreg s) (c := .ref) (e := Ireg t')
              (by intro h; cases h) (by intro h; cases h)
              (by intro h; cases h) (by intro h; cases h)
              (by intro h; cases h) (Ireg_ne_Oreg t' s).symm _ _))
      have h2 : Commute (Pst P k κ s t') (Lt P k κ t') := by
        have hcC : Commute (tagCProj P k κ s) (Lt P k κ t') :=
          (tagPProj_commute_tagCProj P t' s).symm.mul_right
            (tagCProj_commute_op2 P s (a := .ref) (b := Ireg t') (by intro h; cases h) _)
        have hcP : Commute (tagPProj P k κ t') (Lt P k κ t') :=
          (Commute.refl _).mul_right
            (tagPProj_commute_op2 P t' (a := .ref) (b := Ireg t') (by intro h; cases h) _)
        have hcB : Commute (ℛ.bellAt (Ireg s) (Oreg t')) (Lt P k κ t') :=
          (tagPProj_commute_op2 P t' (a := Ireg s) (b := Oreg t') (Ireg_ne_Oreg s t') _).symm.mul_right
            (ℛ.op2_commute_of_disjoint (a := Ireg s) (b := Oreg t') (c := .ref) (e := Ireg t')
              (Ireg_ne_Oreg s t') (by intro h; cases h)
              (by intro h; cases h) (fun h => hst (TC.Addr.slotIn.inj h))
              (by intro h; cases h) (Ireg_ne_Oreg t' t').symm _ _)
        exact (hcC.mul_left hcP).mul_left hcB
      exact h1.mul_left h2
    have hmid_eq : tagCProj P k κ s * tagPProj P k κ t' *
        ℛ.bellAt .out (Oreg s) * ℛ.bellAt (Ireg s) (Oreg t') * ℛ.bellAt .ref (Ireg t') =
        QP * Lt P k κ t' := by
      set C := tagCProj P k κ s
      set Pt := tagPProj P k κ t'
      set Bo := ℛ.bellAt .out (Oreg s)
      set Bi := ℛ.bellAt (Ireg s) (Oreg t')
      set Br := ℛ.bellAt .ref (Ireg t')
      have hP_Bo : Pt * Bo = Bo * Pt :=
        (tagPProj_commute_op2 P t' (a := .out) (b := Oreg s) (by intro h; cases h) _).eq
      have hP_Bi : Pt * Bi = Bi * Pt :=
        (tagPProj_commute_op2 P t' (a := Ireg s) (b := Oreg t') (Ireg_ne_Oreg s t') _).eq
      have hC_Bo : C * Bo = Bo * C :=
        (tagCProj_commute_op2 P s (a := .out) (b := Oreg s) (by intro h; cases h) _).eq
      have hCC : C * C = C := tagCProj_mul_self P s
      have hPP : Pt * Pt = Pt := tagPProj_mul_self P t'
      change C * Pt * Bo * Bi * Br = (C * Bo) * (C * Pt * Bi) * (Pt * Br)
      symm
      calc (C * Bo) * (C * Pt * Bi) * (Pt * Br)
          = C * ((Bo * C) * (Pt * ((Bi * Pt) * Br))) := by simp only [Matrix.mul_assoc]
        _ = C * ((C * Bo) * (Pt * ((Pt * Bi) * Br))) := by rw [← hC_Bo, ← hP_Bi]
        _ = (C * C) * (Bo * ((Pt * Pt) * (Bi * Br))) := by simp only [Matrix.mul_assoc]
        _ = C * ((Bo * Pt) * (Bi * Br)) := by rw [hCC, hPP]; simp only [Matrix.mul_assoc]
        _ = C * ((Pt * Bo) * (Bi * Br)) := by rw [← hP_Bo]
        _ = C * Pt * Bo * Bi * Br := by simp only [Matrix.mul_assoc]
    have hL_le : Lt P k κ t' ≤ 1 := by
      have hH : (Lt P k κ t').IsHermitian :=
        weightL_isHermitian ℛ (tagPProj P k κ) (tagPProj_isHermitian P) (tagPProj_commute_op1 P) t'
      have hI : Lt P k κ t' * Lt P k κ t' = Lt P k κ t' :=
        weightL_mul_self ℛ (tagPProj P k κ) (tagPProj_mul_self P) (tagPProj_commute_op1 P) t'
      exact TC.isProj_le_one hH hI
    have hstep1 : QP * Lt P k κ t' ≤ QP := by
      rw [Matrix.le_iff]
      have hsub : QP - QP * Lt P k κ t' = QP * (1 - Lt P k κ t') := by
        rw [Matrix.mul_sub, Matrix.mul_one]
      rw [hsub]
      exact Matrix.nonneg_iff_posSemidef.mp (Commute.mul_nonneg
        (TC.posSemidef_of_isProj hQPh hQPp).nonneg
        (Matrix.le_iff.mp hL_le).nonneg
        ((Commute.one_right QP).sub_right hL_comm_QP))
    have hcomm_QP_ref : ∀ A : CMatrix (TC.Dat k), Commute QP (ℛ.op1 .ref A) := fun A => by
      have hcC : Commute (tagCProj P k κ s) (ℛ.op1 .ref A) :=
        tagCProj_commute_op1 (k := k) (κ := κ) P s .ref A
      have hcP : Commute (tagPProj P k κ t') (ℛ.op1 .ref A) :=
        tagPProj_commute_op1 (k := k) (κ := κ) P t' .ref A
      have hcBo : Commute (ℛ.bellAt .out (Oreg s)) (ℛ.op1 .ref A) :=
        (ℛ.op1_op2_commute (a := .out) (b := Oreg s) (c := .ref)
          (by intro h; cases h) (by intro h; cases h)
          (by intro h; cases h) A (LC.bellProj (TC.Dat k))).symm
      have hcBi : Commute (ℛ.bellAt (Ireg s) (Oreg t')) (ℛ.op1 .ref A) :=
        (ℛ.op1_op2_commute (a := Ireg s) (b := Oreg t') (c := .ref)
          (Ireg_ne_Oreg s t') (by intro h; cases h)
          (by intro h; cases h) A (LC.bellProj (TC.Dat k))).symm
      exact (hcC.mul_left hcBo).mul_left ((hcC.mul_left hcP).mul_left hcBi)
    have hD_comm_QP : Commute QP (ℛ.op1 .ref D₀) := hcomm_QP_ref D₀
    have hD_le : (ℛ.op1 .ref D₀)ᴴ * ℛ.op1 .ref D₀ ≤ 1 :=
      LAppFixedWeightsAux.op1_ref_conjTranspose_mul_le_one P hD
    have hstep2 : (ℛ.op1 .ref D₀)ᴴ * QP * ℛ.op1 .ref D₀ ≤ QP := by
      rw [Matrix.mul_assoc, hD_comm_QP.eq, ← Matrix.mul_assoc, Matrix.le_iff]
      have hsub : QP - ((ℛ.op1 .ref D₀)ᴴ * ℛ.op1 .ref D₀) * QP =
          (1 - (ℛ.op1 .ref D₀)ᴴ * ℛ.op1 .ref D₀) * QP := by
        rw [Matrix.sub_mul, Matrix.one_mul]
      have hcomm2 : Commute ((ℛ.op1 .ref D₀)ᴴ * ℛ.op1 .ref D₀) QP := by
        have hc1 : Commute (ℛ.op1 .ref D₀)ᴴ QP := by
          rw [ℛ.op1_conjTranspose]; exact (hcomm_QP_ref D₀ᴴ).symm
        exact hc1.mul_left hD_comm_QP.symm
      rw [hsub]
      exact Matrix.nonneg_iff_posSemidef.mp (Commute.mul_nonneg
        (Matrix.le_iff.mp hD_le).nonneg
        (TC.posSemidef_of_isProj hQPh hQPp).nonneg
        ((Commute.one_left QP).sub_left hcomm2))
    rw [hmid_eq]
    have ha := LAppFixedWeightsAux.re_quad_mono hstep1 (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v))
    have hb : (star (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v)) ⬝ᵥ
        (QP *ᵥ (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v)))).re =
        (star (ℛ.op1 (Oreg t') E₀ *ᵥ v) ⬝ᵥ
          (((ℛ.op1 .ref D₀)ᴴ * QP * ℛ.op1 .ref D₀) *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v))).re := by
      rw [LAppFixedWeightsAux.re_quad_conj]
    have hc := LAppFixedWeightsAux.re_quad_mono hstep2 (ℛ.op1 (Oreg t') E₀ *ᵥ v)
    have hd : (star (ℛ.op1 (Oreg t') E₀ *ᵥ v) ⬝ᵥ (QP *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v))).re =
        (star v ⬝ᵥ (((ℛ.op1 (Oreg t') E₀)ᴴ * QP * ℛ.op1 (Oreg t') E₀) *ᵥ v)).re := by
      rw [LAppFixedWeightsAux.re_quad_conj]
    exact (ha.trans_eq hb).trans (hc.trans_eq hd)
  exact hsum.trans hdrop

/-- Ready-size specialization of `fixed_total_normSq_le` at `β' = fixedBeta fp`. -/
theorem fixed_total_normSq_le_of_ready (hPB : PortBound) (fp : FixedParams) {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (hready : FixedMiddleReady fp (fixedBeta fp) k)
    {q : ℕ} (hP : P.CountLE q q) (hq : (q : ℝ) ≤ fixedMiddleC fp * (4 : ℝ) ^ k)
    (π : Bool) (t : FixedHidden fp k) {D₀ E₀ : CMatrix (TC.Dat k)}
    (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1) :
    ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π, ∑ ω' : RestCfg P k (fp.Rows k),
      ‖(Γ P k (fp.Rows k) s t' *ᵥ
        ((psiRegs P k (fp.Rows k)).op1 .ref D₀ *ᵥ
          ((psiRegs P k (fp.Rows k)).op1 (Oreg t') E₀ *ᵥ
            fixedPsi fp P S π t))) ω'‖ ^ 2 ≤ 4 := by
  have hq' : (q : ℝ) ≤ fixedTailC (fixedBeta fp) * ((2 : ℝ) ^ k) ^ 2 := by
    simpa only [fixedMiddleC, two_pow_sq_eq_four_pow] using hq
  exact fixed_total_normSq_le hPB fp P S hP (fixedBeta_pos fp) (fixedBeta_le_eighth fp) hq'
    (fixedTail_of_ready fp hready) π t hD hE

end FreshNorms

end
end Indefinite.LApp
