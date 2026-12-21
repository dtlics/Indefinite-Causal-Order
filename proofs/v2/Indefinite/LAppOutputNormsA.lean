import Indefinite.LAppSignedF

/-!
# Output norms, part A: `B`-sign orthogonality and transferred `costtwo_L` (`LAppOutputNormsA`, `[H21]`, `[H23]`)

First, self-contained part of the Tier C module `LAppOutputNorms` (claim `[H23]`, with the
`B`-slot sign-orthogonality helper and the regime-2 transferred version of `costtwo_L`).
`Indefinite.LAppOutputNorms` imports and re-exports this file; consumers (`LAppDerivUV`,
`LAppLemma10`) import only `Indefinite.LAppOutputNorms`.

**Paper.**
* Appendix E (`sections/sampling.tex`), subsection `app:signed` ("Two signed sums of Bell
  tests", lines 416–425): the Pauli coefficients of `M_first`, `M_second` have increments
  `(2 y_t / N) 𝒰_t(Hᵀ) F_t` and `(2 y_t / N) J_t(R) L_t(Hᵀ)`; the last sign `y_t` centers both;
  `𝒰_t(Hᵀ)` commutes with `F_t` for each sample.
* Appendix E (`sections/sampling.tex`), subsection `app:reserve` (lines 559–568): in `derivU_le`,
  the last `B` sign `y_t` still centers.
* Appendix F (`sections/unequal.tex`, lines 113–134): in regime 2, box `B` uses the
  transferred-inverse weights `K_t = (I + (λ/β) ∑_{j < t} Φ_{R u_j})⁻¹`,
  `C_t^u = K_t^{T_R}|_{R → u_t}`, operator normalizer `c_t`, calibrated map `𝒰_t`, and test
  `J_t(D)`, satisfying `∑_t J_t(R)² ⪯ (33 β / λ) I` (`LAppCalibration.sum_J_sq_le_transferred_high`)
  and `‖𝒰_t(M)‖ ≤ 2 (1 + θ)² ‖M‖` (`LAppCalibration.norm_transU_le`).

**Plan.**  Tier C outline Part 4 resolution R28, Part 5.8 (row `LAppOutputNorms`:
imports `LAppSignedF`; consumers `LAppDerivUV`, `LAppLemma10`); lower-bound appendix outline claim
`[H23]` and §5.4 entry `LAppOutputNorms`.

## Contents

1. **Reference-environment lifting helpers** (`envRegOpRE`, `devOutRef`, `devPrefixRef`):
   exact `R × Env` counterparts of `envRegOp`, `devOut`, and `devPrefix`, lifting to
   `LC.OmegaOut` under `LC.lift P` (matching `LAppMarkWA.devOutRefEnv` without importing
   `LAppMarkWA`), plus `devOut_conjTranspose_sum_mulVec_normSq_le`.
2. **`B`-slot sign involution and `y_t`-orthogonality** (`flipOrdB`, `flipOrdBOpCfg`,
   `B_sign_cancel_slot`, `sum_normSq_B_orth_eq`): flipping the ordinary sign bit `f_t ↦ f_t + 1`
   on box `B` at slot `t` leaves the Gram product `(K_{l₁})ᴴ K_{l₂}` of `LC.boxB2 S θ` invariant
   when `f₁ = f₂`, kills cross terms `t₁ ≠ t₂` in sums `∑_{t ∈ B, r t = none} 2 y_t o_t A_t(r) rf r`,
   and is reused by `LAppDerivUV` (`[H27]`).
3. **Regime-2 transferred weights at box `B`** (`unsampB`, `priorRegsB`, `transURef`, `transJRef`,
   `transUOut`, `transJOut`): `priorRegs` over unsampled `B` slots `< t` (`bot`/`unused` have
   `uField = none`, so their Bell terms vanish identically), commutation helper
   `commute_trans_of_commute_op1`, norm bound `norm_transJ_le` (`≤ 8`), `lift` bridges,
   predictability (`*_dependsBefore`), `SuppLE`, and commutation with `flipOrdBOpCfg`,
   `slotSignOpCfg`, `ordSideOp`, `envRegOp` on `A` slots, and `op1 (.slotOut t)`.
4. **Transferred `costtwo_L`** (`costtwo_L_trans`, `costtwo_L_trans_prefix`): instantiates
   `LAppSignedL.costtwo_L_gen` with `transJRef * op2 .ref (.slotIn t) 1`, `C_J = 8`, `u₀ = 4`,
   and `LAppCalibration.sum_J_sq_le_transferred_high`, giving `≤ (10¹⁶ / λ²) b²` (and `2 *` for
   the prefix-history form).

## Conventions

* `k ≥ 2` is assumed in the regime-2 transferred norm bounds (`norm_transJ_le`, `costtwo_L_trans`,
  `costtwo_L_trans_prefix`), matching `LAppPermSpan.transNormalizer_bounds` and
  `LAppCalibration.sum_J_sq_le_transferred_high`.
* `transJRef` uses `transJ ℛ .ref (.slotIn t) (priorRegsB P des r t) θ`; multiplying by
  `ℛ.op2 .ref (.slotIn t) 1` matches `LC.WeightData.Jref` (zero convention) verbatim while
  preserving Hermiticity, `‖·‖ ≤ 8`, and `∑ J_t² ≤ (33 β / λ) • 1`.
* All statements hold at edge cases `P.L = 0`, `P.countB = 0`, `t = 0`, and partial lenses `oL, rL`.

## Proof routes

* `lift_envRegOpRE`, `lift_devOutRef`, `lift_devPrefixRef`, `devOut_conjTranspose_sum_mulVec_normSq_le`:
  entrywise (`LC.lift_apply`, `envRegOp_apply`, `devOut`); for the contraction bound, apply
  Cauchy–Schwarz on `∑_r (devOut r)ᴴ x r` using `devOut_complete` (`TC.stine` isometry).
* `flipOrdBOpCfg_isHermitian`, `flipOrdBOpCfg_mul_self`, `flipOrdBOpCfg_mul_ordSignOp`,
  `commute_flipOrdBOpCfg_regKraus_none`, `commute_flipOrdBOpCfg_op1`, `commute_flipOrdBOpCfg_op2`:
  entrywise using `flipOrdB_involutive`, `LC.flowSign`, `LC.Lab2.uField`/`vField`, and
  `ordPart`.
* `B_sign_cancel_slot`: let `U = flipOrdBOpCfg t` and `M = K0ᴴ (y_t o_t X) K0`.  Then
  `U * M * U = -M`, `hX_sign` forces `f₁ = f₂` on ordinary box-`B` labels where `M ≠ 0`, and
  `(branchB2 S θ (.ord (f + 1) u₁ v₁))ᴴ * branchB2 S θ (.ord (f + 1) u₂ v₂) =
  (branchB2 S θ (.ord f u₁ v₁))ᴴ * branchB2 S θ (.ord f u₂ v₂)` by unitarity of `LC.gate2 θ.V`.
  Reindexing by `flipOrdB` gives `S = -S`, hence `S = 0`.
* `sum_normSq_B_orth_eq`: expand the square over `t₁, t₂`; for `t₁ < t₂`, cancel `r_{> t₂}` via
  `regKraus_complete`, slots `> t₂` via `LC.postOp_isometry`/`LC.midOp_isometry`/`hA`/`LC.boxB2_iso`,
  pull `W_{t₁}ᴴ` into `h₁` (valid by `hdep`, `hsupp`), and apply `B_sign_cancel_slot`.  For
  `t₁ = t₂`, use `hord` and `(slotSignOp t * ordSideOp t)ᴴ * (slotSignOp t * ordSideOp t) =
  ordSideOp t`.
* `commute_trans_of_commute_op1`: `bellAt` (`bellAt_eq_sum_pauli`), `Ssum`, `commute_nonsing_inv`,
  `avAt_apply`, `ptAt_apply` (all expressed via `op1 Y (single v w 1)` and `op1 Y 1`).
* `norm_transJ_le`: `transNormalizer_bounds` (`‖c‖ ≤ 2`), `transfer_bounds` (`‖C‖ ≤ 1 + θ ≤ 2`),
  and `‖bellAt - N⁻¹ • 1‖ ≤ 1` (`0 ≤ bellAt ≤ 1`, `0 ≤ N⁻¹ ≤ 1`), giving `2 * 2 * 1 * 2 = 8`.
* `costtwo_L_trans`: instantiate `LAppSignedL.costtwo_L_gen` with `C_J = 8`, `u₀ = 4`; on the
  first term use `commute_transJOut_ordSideOp`, `transJOut_isHermitian`, `op2 .ref (.slotIn t) 1`
  commuting projection, `sum_J_sq_le_transferred_high` (`≤ 33 β / λ`), and `devMass_sum` (`= 1`).
  Numerical bounds: `1 + c₁ ≤ 3 / λ`, `4^k exp(-2 · 2^k) ≤ 1` (`Real.add_one_le_exp`),
  `HP.b^7 exp(-(5/2) HP.b) ≤ (14/5)^7 ≤ 2000` (`Real.add_one_le_exp`), sum `≤ 2 · 10¹⁵ / λ² ≤
  10¹⁶ / λ²`.
* `costtwo_L_trans_prefix`: marginalize future records `j > t` (`regKraus_complete`) and apply
  `ordPairOp_mul_regKraus_none` at slot `t` (same proof as `LAppSignedL.costtwo_L_prefix`).
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Reference-environment lifting helpers and `𝒲ᴴ` contraction -/

section RefEnvHelpers

variable {k D L : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  {R : Type} [Fintype R] [DecidableEq R]

/-- Supported up to `t` on `R × TC.Env L Lab`: acts as the identity on environment registers
`j > t` (definitionally equal to `LC.SuppLE` in `LCHistoryA`). -/
def SuppLERE {R : Type} {L : ℕ} {Lab : Type} [DecidableEq Lab] (t : ℕ)
    (X : CMatrix (R × TC.Env L Lab)) : Prop :=
  ∀ (r r' : R) (κ κ' : TC.Env L Lab), X (r, κ) (r', κ') =
    if ∀ j : Fin L, t + 1 ≤ (j : ℕ) → κ j = κ' j then
      X (r, fun j => if (j : ℕ) < t + 1 then κ j else none)
        (r', fun j => if (j : ℕ) < t + 1 then κ' j else none)
    else 0

/-- Lift `X` on `R × Env` to the run space `LC.Omega` (definitionally equal to `LC.liftRun`). -/
def liftRunRE (P : TC.Protocol D In Out) {LA LB : Type}
    (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) : CMatrix (LC.Omega P R LA LB) :=
  (1 : CMatrix (Fin D × P.Mem)) ⊗ₖ X

/-- Lift `X` on `R × Env` to the output space `LC.OmegaOut` (definitionally equal to `LC.lift`). -/
def liftRE (P : TC.Protocol D In Out) {LA LB : Type}
    (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) : CMatrix (LC.OmegaOut P R LA LB) :=
  (1 : CMatrix (Out × P.Junk)) ⊗ₖ X

omit [Fintype R] [DecidableEq R] in
theorem liftRunRE_apply (P : TC.Protocol D In Out) {LA LB : Type}
    (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) (ω ω' : LC.Omega P R LA LB) :
    liftRunRE P X ω ω' = if ω.1 = ω'.1 then X ω.2 ω'.2 else 0 := by
  simp only [liftRunRE, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]

omit [Fintype R] [DecidableEq R] in
theorem liftRE_apply (P : TC.Protocol D In Out) {LA LB : Type}
    (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) (ω ω' : LC.OmegaOut P R LA LB) :
    liftRE P X ω ω' = if ω.1 = ω'.1 then X ω.2 ω'.2 else 0 := by
  simp only [liftRE, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]

omit [Fintype R] [DecidableEq R] in
theorem liftRE_add (P : TC.Protocol D In Out) {LA LB : Type}
    (X Y : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRE P (X + Y) = liftRE P X + liftRE P Y := by
  simp [liftRE, Matrix.kronecker_add]

/-- Single-register environment operator on `R × TC.Env L Lab` (lifts under `liftRE P` to
`envRegOp`). -/
def envRegOpRE {Lab : Type} [DecidableEq Lab] (j : Fin L) (M : CMatrix (Option Lab)) :
    CMatrix (R × TC.Env L Lab) :=
  (1 : CMatrix R) ⊗ₖ Matrix.of fun e' e =>
    if Function.update e' j none = Function.update e j none then M (e' j) (e j) else 0

/-- Sample measurement Kraus operator on `R × TC.Env L (Lab2 k ⊕ Lab2 k)` for record sequence `r`
(lifts under `liftRE P` to `devOut P R (sampleDevice L des) r`). -/
def devOutRef (R : Type) [Fintype R] [DecidableEq R] (L : ℕ) (des : Design (TC.Dat k))
    (r : SampleSeq L des) : CMatrix (R × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  (1 : CMatrix R) ⊗ₖ Matrix.of fun e' e => ∏ j : Fin L, regKraus des (r j) (e' j) (e j)

/-- Prefix sample measurement Kraus operator on `R × TC.Env L (Lab2 k ⊕ Lab2 k)` restricted to
slots `j < t`. -/
def devPrefixRef (R : Type) [Fintype R] [DecidableEq R] (L : ℕ) (des : Design (TC.Dat k))
    (t : ℕ) (r : SampleSeq L des) : CMatrix (R × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  (1 : CMatrix R) ⊗ₖ Matrix.of fun e' e =>
    ∏ j : Fin L, (if (j : ℕ) < t then regKraus des (r j) else 1) (e' j) (e j)

omit [Fintype R] in
theorem lift_envRegOpRE (P : TC.Protocol D In Out) {LA LB : Type} [DecidableEq LA] [DecidableEq LB]
    (j : Fin P.L) (M : CMatrix (Option (LA ⊕ LB))) :
    liftRE P (envRegOpRE (R := R) j M) = envRegOp (X := Out × P.Junk) (R := R) j M := by
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  simp only [liftRE_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, envRegOp_apply]
  by_cases hx : x' = x <;> by_cases hr : r' = r <;> simp [hx, hr]

omit [Fintype R] in
theorem liftRun_envRegOpRE (P : TC.Protocol D In Out) {LA LB : Type} [DecidableEq LA] [DecidableEq LB]
    (j : Fin P.L) (M : CMatrix (Option (LA ⊕ LB))) :
    liftRunRE P (envRegOpRE (R := R) j M) = envRegOp (X := Fin D × P.Mem) (R := R) j M := by
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  simp only [liftRunRE_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, envRegOp_apply]
  by_cases hx : x' = x <;> by_cases hr : r' = r <;> simp [hx, hr]

theorem lift_devOutRef (P : TC.Protocol D In Out) (des : Design (TC.Dat k))
    (r : SampleSeq P.L des) :
    liftRE P (devOutRef R P.L des r) = devOut P R (sampleDevice P.L des) r := by
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  simp only [liftRE_apply, devOutRef, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, devOut, sampleDevice]
  by_cases hx : x' = x <;> by_cases hr : r' = r <;> simp [hx, hr]

omit [Fintype R] [DecidableEq R] in
theorem lift_sum_RE {ι : Type*} (P : TC.Protocol D In Out) {LA LB : Type}
    (s : Finset ι) (X : ι → CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRE P (∑ i ∈ s, X i) = ∑ i ∈ s, liftRE P (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [liftRE]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, liftRE_add, ih]

/-- Since `𝒲 = TC.stine devOut` is an isometry, `𝒲ᴴ` is a contraction:
`‖∑_r (devOut r)ᴴ x_r‖² ≤ ∑_r ‖x_r‖²`. -/
theorem devOut_conjTranspose_sum_mulVec_normSq_le (P : TC.Protocol D In Out)
    (des : Design (TC.Dat k))
    (x : SampleSeq P.L des → LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ ω, ‖(∑ r : SampleSeq P.L des,
        (devOut P R (sampleDevice P.L des) r)ᴴ *ᵥ x r) ω‖ ^ 2 ≤
      ∑ r : SampleSeq P.L des, ∑ ω, ‖x r ω‖ ^ 2 := by
  let K := fun r => devOut P R (sampleDevice P.L des) r
  let u := ∑ r : SampleSeq P.L des, (K r)ᴴ *ᵥ x r
  have hcomp : ∑ r : SampleSeq P.L des, (K r)ᴴ * K r = 1 :=
    devOut_complete P R (sampleDevice P.L des)
  have hu_sq : ∀ v : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ,
      (star v ⬝ᵥ v).re = ∑ ω, ‖v ω‖ ^ 2 := fun v => by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hKu : ∑ r : SampleSeq P.L des, ∑ ω, ‖(K r *ᵥ u) ω‖ ^ 2 = ∑ ω, ‖u ω‖ ^ 2 := by
    have h1 : ∑ r : SampleSeq P.L des, star (K r *ᵥ u) ⬝ᵥ (K r *ᵥ u) = star u ⬝ᵥ u := by
      have : ∀ r, star (K r *ᵥ u) ⬝ᵥ (K r *ᵥ u) = star u ⬝ᵥ (((K r)ᴴ * K r) *ᵥ u) := fun r => by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          Matrix.dotProduct_mulVec]
      simp_rw [this, ← dotProduct_sum, ← Matrix.sum_mulVec, hcomp, Matrix.one_mulVec]
    have hre := congrArg Complex.re h1
    rw [Complex.re_sum, hu_sq] at hre
    simpa only [hu_sq] using hre
  have hmain : ∑ ω, ‖u ω‖ ^ 2 = (∑ r : SampleSeq P.L des, star (K r *ᵥ u) ⬝ᵥ x r).re := by
    rw [← hu_sq u]
    congr 1
    calc star u ⬝ᵥ u
        = star u ⬝ᵥ ∑ r : SampleSeq P.L des, (K r)ᴴ *ᵥ x r := rfl
      _ = ∑ r : SampleSeq P.L des, star u ⬝ᵥ ((K r)ᴴ *ᵥ x r) := by
          rw [dotProduct_sum]
      _ = ∑ r : SampleSeq P.L des, star (K r *ᵥ u) ⬝ᵥ x r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
  have hcs : (∑ ω, ‖u ω‖ ^ 2) ^ 2 ≤
      (∑ r : SampleSeq P.L des, ∑ ω, ‖(K r *ᵥ u) ω‖ ^ 2) *
        (∑ r : SampleSeq P.L des, ∑ ω, ‖x r ω‖ ^ 2) := by
    have hle : ∑ ω, ‖u ω‖ ^ 2 ≤
        ∑ p : SampleSeq P.L des × LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k),
          ‖(K p.1 *ᵥ u) p.2‖ * ‖x p.1 p.2‖ := by
      rw [hmain, Complex.re_sum]
      calc ∑ r : SampleSeq P.L des, (star (K r *ᵥ u) ⬝ᵥ x r).re
          ≤ ∑ r : SampleSeq P.L des, ‖star (K r *ᵥ u) ⬝ᵥ x r‖ :=
            Finset.sum_le_sum fun r _ => Complex.re_le_norm _
        _ ≤ ∑ r : SampleSeq P.L des, ∑ ω, ‖(K r *ᵥ u) ω‖ * ‖x r ω‖ := by
            refine Finset.sum_le_sum fun r _ => ?_
            simp only [dotProduct, Pi.star_apply]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
            rw [norm_mul, norm_star]
        _ = ∑ p : SampleSeq P.L des × LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k),
              ‖(K p.1 *ᵥ u) p.2‖ * ‖x p.1 p.2‖ := by
            rw [Fintype.sum_prod_type]
    have hS0 : 0 ≤ ∑ ω, ‖u ω‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    calc (∑ ω, ‖u ω‖ ^ 2) ^ 2
        ≤ (∑ p : SampleSeq P.L des × LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k),
            ‖(K p.1 *ᵥ u) p.2‖ * ‖x p.1 p.2‖) ^ 2 :=
          pow_le_pow_left₀ hS0 hle 2
      _ ≤ (∑ p : SampleSeq P.L des × LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k),
            ‖(K p.1 *ᵥ u) p.2‖ ^ 2) *
          (∑ p : SampleSeq P.L des × LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k),
            ‖x p.1 p.2‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ r : SampleSeq P.L des, ∑ ω, ‖(K r *ᵥ u) ω‖ ^ 2) *
          (∑ r : SampleSeq P.L des, ∑ ω, ‖x r ω‖ ^ 2) := by
          simp only [Fintype.sum_prod_type]
  rw [hKu] at hcs
  have hS0 : 0 ≤ ∑ ω, ‖u ω‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hT0 : 0 ≤ ∑ r : SampleSeq P.L des, ∑ ω, ‖x r ω‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  by_cases h0 : ∑ ω, ‖u ω‖ ^ 2 = 0
  · linarith
  · have hpos : 0 < ∑ ω, ‖u ω‖ ^ 2 := lt_of_le_of_ne hS0 (Ne.symm h0)
    nlinarith

end RefEnvHelpers

/-! ### `B`-slot sign involution and `y_t`-orthogonality (`[H23]`, `[H27]`) -/

section BSignOrth

/-- Involution flipping the ordinary sign bit `f ↦ f + 1` on box `B` (`Sum.inr (.ord f u v)`),
fixing `A` labels, marks, `bot`, `unused`, and blank. -/
def flipOrdB {k : ℕ} : Option (LC.Lab2 k ⊕ LC.Lab2 k) → Option (LC.Lab2 k ⊕ LC.Lab2 k)
  | some (Sum.inr (.ord f u v)) => some (Sum.inr (.ord (f + 1) u v))
  | x => x

theorem flipOrdB_involutive (k : ℕ) : Function.Involutive (flipOrdB (k := k)) := by
  intro x
  rcases x with _ | (l | l)
  · rfl
  · rfl
  · cases l with
    | ord f u v =>
      change some (Sum.inr (LC.Lab2.ord (f + 1 + 1) u v)) = some (Sum.inr (LC.Lab2.ord f u v))
      congr 3
      fin_cases f <;> rfl
    | mark _ _ _ => rfl
    | bot => rfl
    | unused => rfl

/-- Single-register unitary Hermitian matrix implementing `flipOrdB`. -/
def flipOrdBReg (k : ℕ) : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  Matrix.of fun l' l => if l' = flipOrdB l then 1 else 0

/-- Unitary Hermitian involution flipping `f_t ↦ f_t + 1` on ordinary box-`B` labels of register
`t` in any configuration space `TC.Cfg X R L (Lab2 k ⊕ Lab2 k)`. -/
def flipOrdBOpCfg {k L : ℕ} {X R : Type} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] (t : Fin L) :
    CMatrix (TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  envRegOp (X := X) (R := R) t (flipOrdBReg k)

theorem flipOrdBReg_isHermitian (k : ℕ) : (flipOrdBReg k).IsHermitian := by
  ext c' c
  simp only [Matrix.conjTranspose_apply, flipOrdBReg, Matrix.of_apply]
  have hiff : c = flipOrdB c' ↔ c' = flipOrdB c := by
    constructor <;> intro h
    · rw [h, flipOrdB_involutive k]
    · rw [h, flipOrdB_involutive k]
  by_cases h : c' = flipOrdB c
  · rw [if_pos (hiff.2 h), if_pos h, star_one]
  · rw [if_neg (mt hiff.1 h), if_neg h, star_zero]

theorem flipOrdBReg_mul_self (k : ℕ) : flipOrdBReg k * flipOrdBReg k = 1 := by
  ext c' c
  simp only [Matrix.mul_apply, flipOrdBReg, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (flipOrdB c)]
  · rw [flipOrdB_involutive k c]; simp
  · intro x _ hx; simp [hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem flipOrdBReg_mul_apply (k : ℕ) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
    (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) :
    (flipOrdBReg k * M) c' c = M (flipOrdB c') c := by
  simp only [Matrix.mul_apply, flipOrdBReg, Matrix.of_apply]
  rw [Finset.sum_eq_single (flipOrdB c')]
  · rw [flipOrdB_involutive k c']; simp
  · intro x _ hx
    have hne : c' ≠ flipOrdB x := fun h => hx (by rw [h, flipOrdB_involutive k])
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem mul_flipOrdBReg_apply (k : ℕ) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
    (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) :
    (M * flipOrdBReg k) c' c = M c' (flipOrdB c) := by
  simp only [Matrix.mul_apply, flipOrdBReg, Matrix.of_apply]
  rw [Finset.sum_eq_single (flipOrdB c)]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem ordPart_flipOrdB {k : ℕ} (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) :
    ordPart (flipOrdB c) =
      match ordPart c with
      | some (true, f, u, v) => some (true, f + 1, u, v)
      | x => x := by
  rcases c with _ | (l | l)
  · rfl
  · cases l <;> rfl
  · cases l <;> rfl

private theorem ordPart_eq_some_inj {k : ℕ} {c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)}
    {p : Bool × Fin 2 × TC.Dat k × TC.Dat k}
    (h1 : ordPart c' = some p) (h2 : ordPart c = some p) : c' = c := by
  rcases p with ⟨s, f, u, v⟩
  have hinv : ∀ x : Option (LC.Lab2 k ⊕ LC.Lab2 k),
      ordPart x = some (s, f, u, v) →
        x = if s then some (Sum.inr (.ord f u v)) else some (Sum.inl (.ord f u v)) := by
    intro x hx
    rcases x with _ | (l | l)
    · cases hx
    · cases l <;> simp [ordPart] at hx
      rcases hx with ⟨rfl, rfl, rfl, rfl⟩; rfl
    · cases l <;> simp [ordPart] at hx
      rcases hx with ⟨rfl, rfl, rfl, rfl⟩; rfl
  exact (hinv c' h1).trans (hinv c h2).symm

private theorem ordSignOp_mul_ordPairOp_true (k : ℕ) :
    ordSignOp k * ordPairOp true 1 =
      Matrix.diagonal fun c =>
        match ordPart c with
        | some (true, f, _, _) => (LC.flowSign f : ℂ)
        | _ => 0 := by
  ext c' c
  simp only [Matrix.mul_apply, ordSignOp, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ordPairOp_apply]
  by_cases hcc : c' = c
  · subst hcc
    simp only [if_true]
    cases ordPart c' with
    | none => simp
    | some p => rcases p with ⟨s, f, u, v⟩; cases s <;> simp
  · rw [if_neg hcc]
    cases h1 : ordPart c' with
    | none => simp
    | some p' =>
      rcases p' with ⟨s', f', u', v'⟩
      cases h2 : ordPart c with
      | none => simp
      | some p =>
        rcases p with ⟨s, f, u, v⟩
        simp only [Matrix.one_apply, Prod.mk.injEq]
        split_ifs with hcond heq
        · exfalso; apply hcc
          have hpeq : (s', f', u', v') = (s, f, u, v) := by
            rcases hcond with ⟨hs1, hs2, hf⟩; rcases heq with ⟨hu, hv⟩
            subst hs1; subst hs2; subst hf; subst hu; subst hv; rfl
          exact ordPart_eq_some_inj (hpeq ▸ h1) h2
        · simp
        · simp

theorem flipOrdBReg_conj_ordSignOp (k : ℕ) :
    flipOrdBReg k * (ordSignOp k * ordPairOp true 1) * flipOrdBReg k =
      -(ordSignOp k * ordPairOp true 1) := by
  ext c' c
  rw [mul_flipOrdBReg_apply, flipOrdBReg_mul_apply, ordSignOp_mul_ordPairOp_true,
    Matrix.neg_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  have hinj : flipOrdB c' = flipOrdB c ↔ c' = c := (flipOrdB_involutive k).injective.eq_iff
  rw [if_congr hinj rfl rfl]
  by_cases h : c' = c
  · subst h
    simp only [if_true, ordPart_flipOrdB]
    cases ordPart c' with
    | none => simp
    | some p =>
      rcases p with ⟨s, f, u, v⟩
      cases s
      · simp
      · fin_cases f <;> simp [LC.flowSign]
  · simp [h]

theorem commute_flipOrdBReg_ordPairOp_true (k : ℕ) (M : CMatrix (TC.Dat k × TC.Dat k)) :
    Commute (flipOrdBReg k) (ordPairOp true M) := by
  show flipOrdBReg k * ordPairOp true M = ordPairOp true M * flipOrdBReg k
  ext c' c
  rw [flipOrdBReg_mul_apply, mul_flipOrdBReg_apply, ordPairOp_apply, ordPairOp_apply,
    ordPart_flipOrdB, ordPart_flipOrdB]
  cases ordPart c' with
  | none => cases ordPart c <;> simp
  | some p' =>
    rcases p' with ⟨s', f', u', v'⟩
    cases ordPart c with
    | none => cases s' <;> simp
    | some p =>
      rcases p with ⟨s, f, u, v⟩
      cases s' <;> cases s <;> try simp
      fin_cases f' <;> fin_cases f <;> simp

theorem commute_flipOrdBReg_regKraus_none {k : ℕ} (des : Design (TC.Dat k)) :
    Commute (flipOrdBReg k) (regKraus des none) := by
  show flipOrdBReg k * regKraus des none = regKraus des none * flipOrdBReg k
  ext c' c
  rw [flipOrdBReg_mul_apply, mul_flipOrdBReg_apply]
  simp only [regKraus, Matrix.diagonal_apply]
  have h1 : flipOrdB c' = c ↔ c' = flipOrdB c := by
    constructor <;> intro h
    · rw [← h, flipOrdB_involutive k]
    · rw [h, flipOrdB_involutive k]
  have his : (ordPart (flipOrdB c)).isSome = (ordPart c).isSome := by
    rw [ordPart_flipOrdB]
    cases ordPart c with
    | none => rfl
    | some p => rcases p with ⟨s, f, u, v⟩; cases s <;> rfl
  by_cases h : c' = flipOrdB c
  · rw [if_pos (h1.2 h), if_pos h, h, flipOrdB_involutive k, his]
  · rw [if_neg (mt h1.1 h), if_neg h]

private theorem envRegOp_diagonal_eq {k L : ℕ} {X R : Type} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] (t : Fin L) (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ) :
    envRegOp (X := X) (R := R) t (Matrix.diagonal d) =
      Matrix.diagonal fun c => d (c.2.2 t) := by
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  simp only [envRegOp_apply, Matrix.diagonal_apply]
  by_cases he : (x', r', e') = (x, r, e)
  · rcases Prod.mk.inj he with ⟨rfl, hre⟩; rcases Prod.mk.inj hre with ⟨rfl, rfl⟩; simp
  · rw [if_neg he]
    split_ifs with h1 h2
    · exfalso; apply he; rcases h1 with ⟨rfl, rfl, hupd⟩
      refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
      by_cases hj : j = t
      · subst hj; exact h2
      · have := congrFun hupd j; simpa [Function.update_of_ne hj] using this
    · rfl
    · rfl

private theorem envRegOp_eq_kronecker {k L : ℕ} {X R : Type} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] (t : Fin L) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    envRegOp (X := X) (R := R) t M =
      (1 : CMatrix X) ⊗ₖ ((1 : CMatrix R) ⊗ₖ Matrix.of fun e' e =>
        if Function.update e' t none = Function.update e t none then M (e' t) (e t) else 0) := by
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  simp only [envRegOp_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  by_cases hx : x' = x <;> by_cases hr : r' = r <;> simp [hx, hr]

private theorem envRegOp_env_commute_pi_lens {k L : ℕ} {t s : Fin L} (hst : s ≠ t)
    (ℓ : TC.Lens (Option (LC.Lab2 k ⊕ LC.Lab2 k)) (TC.Dat k))
    (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) (A : CMatrix (TC.Dat k)) :
    let EM : CMatrix (TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) := Matrix.of fun e' e =>
      if Function.update e' t none = Function.update e t none then M (e' t) (e t) else 0
    EM * (TC.Lens.pi s ℓ).op A = (TC.Lens.pi s ℓ).op A * EM := by
  dsimp only
  set EM : CMatrix (TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) := Matrix.of fun e' e =>
    if Function.update e' t none = Function.update e t none then M (e' t) (e t) else 0
  have hop_s : ∀ e' e : TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k),
      (TC.Lens.pi s ℓ).op A e' e =
        if Function.update e' s none = Function.update e s none then ℓ.op A (e' s) (e s) else 0 := by
    intro e' e
    simp only [TC.Lens.op_apply, TC.Lens.link, TC.Lens.pi]
    cases h1 : ℓ.get (e' s) <;> cases h2 : ℓ.get (e s)
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · rename_i u v
      have hiff : Function.update e' s (ℓ.set (e' s) v) = e ↔
          Function.update e' s none = Function.update e s none ∧ ℓ.set (e' s) v = e s := by
        simp only [funext_iff]
        refine ⟨fun h => ⟨fun j => ?_, by simpa using h s⟩, fun ⟨hu, hs⟩ j => ?_⟩
        · by_cases hj : j = s
          · subst hj; simp
          · simpa [Function.update_of_ne hj] using h j
        · by_cases hj : j = s
          · subst hj; simpa using hs
          · simpa [Function.update_of_ne hj] using hu j
      rcases Classical.em (Function.update e' s none = Function.update e s none ∧
          ℓ.set (e' s) v = e s) with hc | hnc
      · dsimp only
        rw [if_pos (hiff.2 hc), if_pos hc.1, if_pos hc.2]
      · dsimp only
        rw [if_neg (mt hiff.1 hnc)]
        by_cases hu : Function.update e' s none = Function.update e s none
        · have hs : ℓ.set (e' s) v ≠ e s := fun hs => hnc ⟨hu, hs⟩
          simp [hu, hs]
        · simp [hu]
  ext e' e
  simp only [Matrix.mul_apply, EM, Matrix.of_apply, hop_s]
  have hL_eq : ∑ f : TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k),
      (if Function.update e' t none = Function.update f t none then M (e' t) (f t) else 0) *
      (if Function.update f s none = Function.update e s none then ℓ.op A (f s) (e s) else 0) =
      if ∀ j : Fin L, j ≠ t → j ≠ s → e' j = e j then
        M (e' t) (e t) * ℓ.op A (e' s) (e s)
      else 0 := by
    by_cases hrest : ∀ j : Fin L, j ≠ t → j ≠ s → e' j = e j
    · rw [if_pos hrest]
      rw [Finset.sum_eq_single (Function.update e' t (e t))]
      · have h1 : Function.update e' t none =
            Function.update (Function.update e' t (e t)) t none := by
          rw [Function.update_idem]
        have h2 : Function.update (Function.update e' t (e t)) s none =
            Function.update e s none := by
          funext j
          by_cases hjs : j = s
          · subst hjs; simp
          · by_cases hjt : j = t
            · subst hjt; simp [Function.update_of_ne hjs]
            · simp [Function.update_of_ne hjs, Function.update_of_ne hjt, hrest j hjt hjs]
        rw [if_pos h1, if_pos h2, Function.update_self, Function.update_of_ne hst]
      · intro f _ hne
        split_ifs with h1 h2
        · exfalso; apply hne; funext j
          by_cases hjt : j = t
          · rw [hjt]; simpa [Function.update_of_ne hst.symm] using congrFun h2 t
          · simpa [Function.update_of_ne hjt] using (congrFun h1 j).symm
        · simp
        · simp
        · simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [if_neg hrest]
      refine Finset.sum_eq_zero fun f _ => ?_
      split_ifs with h1 h2
      · exfalso; apply hrest; intro j hjt hjs
        have a1 : e' j = f j := by simpa [Function.update_of_ne hjt] using congrFun h1 j
        have a2 : f j = e j := by simpa [Function.update_of_ne hjs] using congrFun h2 j
        exact a1.trans a2
      · simp
      · simp
      · simp
  have hR_eq : ∑ f : TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k),
      (if Function.update e' s none = Function.update f s none then ℓ.op A (e' s) (f s) else 0) *
      (if Function.update f t none = Function.update e t none then M (f t) (e t) else 0) =
      if ∀ j : Fin L, j ≠ t → j ≠ s → e' j = e j then
        ℓ.op A (e' s) (e s) * M (e' t) (e t)
      else 0 := by
    by_cases hrest : ∀ j : Fin L, j ≠ t → j ≠ s → e' j = e j
    · rw [if_pos hrest]
      rw [Finset.sum_eq_single (Function.update e' s (e s))]
      · have h1 : Function.update e' s none =
            Function.update (Function.update e' s (e s)) s none := by
          rw [Function.update_idem]
        have h2 : Function.update (Function.update e' s (e s)) t none =
            Function.update e t none := by
          funext j
          by_cases hjt : j = t
          · subst hjt; simp
          · by_cases hjs : j = s
            · subst hjs; simp [Function.update_of_ne hjt]
            · simp [Function.update_of_ne hjs, Function.update_of_ne hjt, hrest j hjt hjs]
        rw [if_pos h1, if_pos h2, Function.update_self, Function.update_of_ne hst.symm]
      · intro f _ hne
        split_ifs with h1 h2
        · exfalso; apply hne; funext j
          by_cases hjs : j = s
          · rw [hjs]; simpa [Function.update_of_ne hst] using congrFun h2 s
          · simpa [Function.update_of_ne hjs] using (congrFun h1 j).symm
        · simp
        · simp
        · simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [if_neg hrest]
      refine Finset.sum_eq_zero fun f _ => ?_
      split_ifs with h1 h2
      · exfalso; apply hrest; intro j hjt hjs
        have a1 : e' j = f j := by simpa [Function.update_of_ne hjs] using congrFun h1 j
        have a2 : f j = e j := by simpa [Function.update_of_ne hjt] using congrFun h2 j
        exact a1.trans a2
      · simp
      · simp
      · simp
  rw [hL_eq, hR_eq]
  split_ifs <;> ring

private theorem envRegOp_commute_cfg_op1_of_ne {k L : ℕ} {X R : Type} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) {t : Fin L} {a : TC.Addr L}
    (ha : a ≠ .slotIn t ∧ a ≠ .slotOut t) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
    (A : CMatrix (TC.Dat k)) :
    Commute (envRegOp (X := X) (R := R) t M)
      ((TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 a A) := by
  let ℛ := TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  show envRegOp (X := X) (R := R) t M * ℛ.op1 a A = ℛ.op1 a A * envRegOp (X := X) (R := R) t M
  rw [envRegOp_eq_kronecker]
  cases a with
  | out =>
    rw [show ℛ.op1 .out A = oL.op A ⊗ₖ ((1 : CMatrix R) ⊗ₖ (1 : CMatrix (TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)))) by
      rw [TC.Regs.cfg_op1_out oL rL hoL hrL A, Matrix.one_kronecker_one]]
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  | ref =>
    rw [show ℛ.op1 .ref A =
        (1 : CMatrix X) ⊗ₖ (rL.op A ⊗ₖ (1 : CMatrix (TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)))) by
      rw [TC.Regs.cfg_op1_of_ne_out oL rL hoL hrL (by simp), TC.Regs.refEnv_op1_ref]]
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  | slotIn s =>
    have hst : s ≠ t := fun h => ha.1 (by subst h; rfl)
    rw [show ℛ.op1 (.slotIn s) A =
        (1 : CMatrix X) ⊗ₖ ((1 : CMatrix R) ⊗ₖ (TC.slotInLens s).op A) by
      rw [TC.Regs.cfg_op1_of_ne_out oL rL hoL hrL (by simp), TC.Regs.refEnv_op1_slotIn]]
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    congr 2; exact envRegOp_env_commute_pi_lens hst _ M A
  | slotOut s =>
    have hst : s ≠ t := fun h => ha.2 (by subst h; rfl)
    rw [show ℛ.op1 (.slotOut s) A =
        (1 : CMatrix X) ⊗ₖ ((1 : CMatrix R) ⊗ₖ (TC.slotOutLens s).op A) by
      rw [TC.Regs.cfg_op1_of_ne_out oL rL hoL hrL (by simp), TC.Regs.refEnv_op1_slotOut]]
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    congr 2; exact envRegOp_env_commute_pi_lens hst _ M A

theorem commute_flipOrdBOpCfg_op1 {k L : ℕ} {X R : Type} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (t : Fin L) (a : TC.Addr L) (A : CMatrix (TC.Dat k)) :
    Commute (flipOrdBOpCfg (k := k) (X := X) (R := R) t)
      ((TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 a A) := by
  let ℛ := TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  by_cases ha : a ≠ .slotIn t ∧ a ≠ .slotOut t
  · exact envRegOp_commute_cfg_op1_of_ne oL rL hoL hrL ha (flipOrdBReg k) A
  · have hflip_in : ∀ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
        ((TC.Lens.option (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).get (flipOrdB c)) =
          ((TC.Lens.option (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).get c) := by
      intro c; rcases c with _ | (l | l) <;> try rfl
      cases l <;> rfl
    have hflip_out : ∀ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
        ((TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).get (flipOrdB c)) =
          ((TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).get c) := by
      intro c; rcases c with _ | (l | l) <;> try rfl
      cases l <;> rfl
    have hflip_set_in : ∀ (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (w : TC.Dat k),
        Option.map (fun a => TC.HasData.inField.set a w) (flipOrdB c) =
          flipOrdB (Option.map (fun a => TC.HasData.inField.set a w) c) := by
      intro c w; rcases c with _ | (l | l) <;> try rfl
      cases l <;> rfl
    have hflip_set_out : ∀ (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (w : TC.Dat k),
        Option.map (fun a => TC.HasData.outField.set a w) (flipOrdB c) =
          flipOrdB (Option.map (fun a => TC.HasData.outField.set a w) c) := by
      intro c w; rcases c with _ | (l | l) <;> try rfl
      cases l <;> rfl
    show flipOrdBOpCfg t * ℛ.op1 a A = ℛ.op1 a A * flipOrdBOpCfg t
    ext ⟨x', r', e'⟩ ⟨x, r, e⟩
    simp only [Matrix.mul_apply, flipOrdBOpCfg, envRegOp_apply, flipOrdBReg, Matrix.of_apply]
    have hL : ∑ ω : TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k),
        (if x' = ω.1 ∧ r' = ω.2.1 ∧ Function.update e' t none = Function.update ω.2.2 t none
         then (if e' t = flipOrdB (ω.2.2 t) then (1 : ℂ) else 0) else 0) * ℛ.op1 a A ω (x, r, e) =
        ℛ.op1 a A (x', r', Function.update e' t (flipOrdB (e' t))) (x, r, e) := by
      rw [Finset.sum_eq_single (x', r', Function.update e' t (flipOrdB (e' t)))]
      · have heq_t : e' t = flipOrdB ((x', r', Function.update e' t (flipOrdB (e' t))).2.2 t) := by
          dsimp only; rw [Function.update_self, flipOrdB_involutive k]
        rw [if_pos ⟨rfl, rfl, by dsimp only; rw [Function.update_idem]⟩, if_pos heq_t, one_mul]
      · intro ⟨x1, r1, e1⟩ _ hne
        split_ifs with h1 h2
        · exfalso; apply hne
          rcases h1 with ⟨rfl, rfl, hupd⟩
          refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
          dsimp only at h2 hupd ⊢
          by_cases hj : j = t
          · subst hj; rw [Function.update_self, h2, flipOrdB_involutive k]
          · have := congrFun hupd j; simpa [Function.update_of_ne hj] using this.symm
        · simp
        · simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hR : ∑ ω : TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k),
        ℛ.op1 a A (x', r', e') ω *
        (if ω.1 = x ∧ ω.2.1 = r ∧ Function.update ω.2.2 t none = Function.update e t none
         then (if ω.2.2 t = flipOrdB (e t) then (1 : ℂ) else 0) else 0) =
        ℛ.op1 a A (x', r', e') (x, r, Function.update e t (flipOrdB (e t))) := by
      rw [Finset.sum_eq_single (x, r, Function.update e t (flipOrdB (e t)))]
      · simp [Function.update_idem]
      · intro ⟨x1, r1, e1⟩ _ hne
        split_ifs with h1 h2
        · exfalso; apply hne
          rcases h1 with ⟨rfl, rfl, hupd⟩
          refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
          dsimp only at h2 hupd ⊢
          by_cases hj : j = t
          · subst hj; rw [Function.update_self, h2]
          · have := congrFun hupd j; simpa [Function.update_of_ne hj] using this
        · simp
        · simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL, hR]
    simp only [not_and_or, not_not] at ha
    have hget_in : ∀ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
        Option.bind (flipOrdB c) TC.HasData.inField.get =
          Option.bind c TC.HasData.inField.get := hflip_in
    have hget_out : ∀ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
        Option.bind (flipOrdB c) TC.HasData.outField.get =
          Option.bind c TC.HasData.outField.get := hflip_out
    rcases ha with rfl | rfl <;>
      simp only [TC.Regs.op1_apply, ℛ, TC.Regs.cfg, TC.cfgLens, TC.cfgLens_of_ne_out,
        TC.refEnvLens, TC.Lens.link, TC.Lens.snd, TC.Lens.pi, TC.slotInLens, TC.slotOutLens,
        TC.Lens.option, Function.update_self, hget_in, hget_out, hflip_set_in, hflip_set_out]
    all_goals
      by_cases hx : x' = x <;> by_cases hr : r' = r
      · subst hx; subst hr
        have heq_iff : ∀ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
            Function.update e' t (flipOrdB c) = e ↔
            Function.update e' t c = Function.update e t (flipOrdB (e t)) := fun c => by
          rw [funext_iff, funext_iff]
          refine forall_congr' fun j => ?_
          by_cases hj : j = t
          · subst hj; simp only [Function.update_self]
            constructor <;> intro h
            · rw [← h, flipOrdB_involutive k]
            · rw [h, flipOrdB_involutive k]
          · simp [Function.update_of_ne hj]
        cases Option.bind (e' t) _ <;> cases Option.bind (e t) _ <;> simp [heq_iff]
      · split <;> simp [hx, hr]
      · split <;> simp [hx, hr]
      · split <;> simp [hx, hr]

private theorem ordPart_set_in {k : ℕ} (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (w : TC.Dat k) :
    (ordPart ((TC.Lens.option (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).set c w)).map
      (fun p => (p.1, p.2.1)) = (ordPart c).map (fun p => (p.1, p.2.1)) := by
  cases c with
  | none => rfl
  | some x => cases x with
    | inl l => cases l <;> rfl
    | inr l => cases l <;> rfl

private theorem ordPart_set_out {k : ℕ} (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (w : TC.Dat k) :
    (ordPart ((TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).set c w)).map
      (fun p => (p.1, p.2.1)) = (ordPart c).map (fun p => (p.1, p.2.1)) := by
  cases c with
  | none => rfl
  | some x => cases x with
    | inl l => cases l <;> rfl
    | inr l => cases l <;> rfl

theorem commute_slotSignOpCfg_op1 {k L : ℕ} {X R : Type} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (t : Fin L) (a : TC.Addr L) (A : CMatrix (TC.Dat k)) :
    Commute (slotSignOpCfg (k := k) (X := X) (R := R) t)
      ((TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 a A) := by
  let ℛ := TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  have hd : slotSignOpCfg (k := k) (X := X) (R := R) t = Matrix.diagonal fun c =>
      match ordPart (c.2.2 t) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0 :=
    envRegOp_diagonal_eq t _
  have hval : ∀ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
      (match ordPart c with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) =
      (match (ordPart c).map (fun p => (p.1, p.2.1)) with | some (_, f) => (LC.flowSign f : ℂ) | none => 0) :=
    fun c => by cases ordPart c <;> rfl
  show slotSignOpCfg t * ℛ.op1 a A = ℛ.op1 a A * slotSignOpCfg t
  ext ω' ω
  rw [hd, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h0 : ℛ.op1 a A ω' ω = 0
  · simp [h0]
  · rw [mul_comm]; congr 1
    have hlink : (ℛ.lens a).link ω' ω ≠ none := fun hn => h0 (by simp [TC.Regs.op1_apply, hn])
    cases hg1 : (ℛ.lens a).get ω' <;> cases hg2 : (ℛ.lens a).get ω <;>
      simp [TC.Lens.link, hg1, hg2] at hlink
    have hset := congrFun (congrArg (fun c => c.2.2) hlink) t
    cases a with
    | out => change ω'.2.2 t = ω.2.2 t at hset; rw [hset]
    | ref => change ω'.2.2 t = ω.2.2 t at hset; rw [hset]
    | slotIn s =>
      by_cases hst : s = t
      · subst hst
        simp only [ℛ, TC.Regs.cfg, TC.cfgLens, TC.cfgLens_of_ne_out, TC.refEnvLens,
          TC.Lens.snd, TC.Lens.pi, TC.slotInLens, Function.update_self] at hset
        rw [← hset, hval, hval, ordPart_set_in]
      · simp only [ℛ, TC.Regs.cfg, TC.cfgLens, TC.cfgLens_of_ne_out, TC.refEnvLens,
          TC.Lens.snd, TC.Lens.pi, TC.slotInLens, Function.update_of_ne (Ne.symm hst)] at hset
        rw [hset]
    | slotOut s =>
      by_cases hst : s = t
      · subst hst
        simp only [ℛ, TC.Regs.cfg, TC.cfgLens, TC.cfgLens_of_ne_out, TC.refEnvLens,
          TC.Lens.snd, TC.Lens.pi, TC.slotOutLens, Function.update_self] at hset
        rw [← hset, hval, hval, ordPart_set_out]
      · simp only [ℛ, TC.Regs.cfg, TC.cfgLens, TC.cfgLens_of_ne_out, TC.refEnvLens,
          TC.Lens.snd, TC.Lens.pi, TC.slotOutLens, Function.update_of_ne (Ne.symm hst)] at hset
        rw [hset]

theorem commute_ordPairOp_true_op1 {k L : ℕ} {X R : Type} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (t : Fin L) (a : TC.Addr L) (A : CMatrix (TC.Dat k)) :
    Commute (envRegOp (X := X) (R := R) t (ordPairOp true 1))
      ((TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 a A) := by
  let ℛ := TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  have hord_d : ordPairOp (k := k) true (1 : CMatrix (TC.Dat k × TC.Dat k)) =
      Matrix.diagonal fun c => match ordPart c with | some (true, _, _, _) => (1 : ℂ) | _ => 0 := by
    ext c' c; simp only [ordPairOp_apply, Matrix.diagonal_apply]
    by_cases hcc : c' = c
    · subst hcc; simp only [if_true]; cases ordPart c' with
      | none => rfl
      | some p => rcases p with ⟨s, f, u, v⟩; cases s <;> simp
    · rw [if_neg hcc]; cases h1 : ordPart c' with
      | none => rfl
      | some p' =>
        rcases p' with ⟨s', f', u', v'⟩
        cases h2 : ordPart c with
        | none => rfl
        | some p =>
          rcases p with ⟨s, f, u, v⟩
          simp only [Matrix.one_apply, Prod.mk.injEq]
          split_ifs with hcond heq
          · exfalso; apply hcc
            have hpeq : (s', f', u', v') = (s, f, u, v) := by
              rcases hcond with ⟨hs1, hs2, hf⟩; rcases heq with ⟨hu, hv⟩
              subst hs1; subst hs2; subst hf; subst hu; subst hv; rfl
            exact ordPart_eq_some_inj (hpeq ▸ h1) h2
          · rfl
          · rfl
  have hdiag : envRegOp (X := X) (R := R) t (ordPairOp true (1 : CMatrix (TC.Dat k × TC.Dat k))) =
      Matrix.diagonal fun c =>
        match ordPart (c.2.2 t) with | some (true, _, _, _) => (1 : ℂ) | _ => 0 := by
    rw [hord_d]; exact envRegOp_diagonal_eq t _
  have hval : ∀ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
      (match ordPart c with | some (true, _, _, _) => (1 : ℂ) | _ => 0) =
      (match (ordPart c).map (fun p => (p.1, p.2.1)) with | some (true, _) => (1 : ℂ) | _ => 0) :=
    fun c => by cases ordPart c with | none => rfl | some p => rcases p with ⟨s, f, u, v⟩; cases s <;> rfl
  show envRegOp t (ordPairOp true 1) * ℛ.op1 a A = ℛ.op1 a A * envRegOp t (ordPairOp true 1)
  ext ω' ω
  rw [hdiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h0 : ℛ.op1 a A ω' ω = 0
  · simp [h0]
  · rw [mul_comm]; congr 1
    have hlink : (ℛ.lens a).link ω' ω ≠ none := fun hn => h0 (by simp [TC.Regs.op1_apply, hn])
    cases hg1 : (ℛ.lens a).get ω' <;> cases hg2 : (ℛ.lens a).get ω <;>
      simp [TC.Lens.link, hg1, hg2] at hlink
    have hset := congrFun (congrArg (fun c => c.2.2) hlink) t
    cases a with
    | out => change ω'.2.2 t = ω.2.2 t at hset; rw [hset]
    | ref => change ω'.2.2 t = ω.2.2 t at hset; rw [hset]
    | slotIn s =>
      by_cases hst : s = t
      · subst hst
        simp only [ℛ, TC.Regs.cfg, TC.cfgLens, TC.cfgLens_of_ne_out, TC.refEnvLens,
          TC.Lens.snd, TC.Lens.pi, TC.slotInLens, Function.update_self] at hset
        rw [← hset, hval, hval, ordPart_set_in]
      · simp only [ℛ, TC.Regs.cfg, TC.cfgLens, TC.cfgLens_of_ne_out, TC.refEnvLens,
          TC.Lens.snd, TC.Lens.pi, TC.slotInLens, Function.update_of_ne (Ne.symm hst)] at hset
        rw [hset]
    | slotOut s =>
      by_cases hst : s = t
      · subst hst
        simp only [ℛ, TC.Regs.cfg, TC.cfgLens, TC.cfgLens_of_ne_out, TC.refEnvLens,
          TC.Lens.snd, TC.Lens.pi, TC.slotOutLens, Function.update_self] at hset
        rw [← hset, hval, hval, ordPart_set_out]
      · simp only [ℛ, TC.Regs.cfg, TC.cfgLens, TC.cfgLens_of_ne_out, TC.refEnvLens,
          TC.Lens.snd, TC.Lens.pi, TC.slotOutLens, Function.update_of_ne (Ne.symm hst)] at hset
        rw [hset]

section CancelAndOrth

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]

private theorem sectors_coreOp_mul {k D : ℕ} (S : TC.Sectors k D)
    (P₁ P₂ : Matrix TC.Path TC.Path ℂ) (Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (A₁ A₂ : CMatrix (TC.Dat k)) :
    S.coreOp P₁ Q₁ A₁ * S.coreOp P₂ Q₂ A₂ = S.coreOp (P₁ * P₂) (Q₁ * Q₂) (A₁ * A₂) := by
  ext i j
  rcases S.lvl_or_unusedLvl i with ⟨x1, h1, u1, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl j with ⟨x2, h2, u2, rfl⟩ | ⟨b, rfl⟩
  · rw [Matrix.mul_apply, S.sum_eq]
    simp only [TC.Sectors.coreOp_apply_lvl_lvl,
      TC.Sectors.coreOp_apply_unusedLvl_right, TC.Sectors.coreOp_apply_unusedLvl_left,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [show (P₁ * P₂) x1 x2 = ∑ x3, P₁ x1 x3 * P₂ x3 x2 from Matrix.mul_apply ..,
      show (Q₁ * Q₂) h1 h2 = ∑ h3, Q₁ h1 h3 * Q₂ h3 h2 from Matrix.mul_apply ..,
      show (A₁ * A₂) u1 u2 = ∑ u3, A₁ u1 u3 * A₂ u3 u2 from Matrix.mul_apply ..]
    calc ∑ x3 : TC.Path, ∑ h3 : Fin 2, ∑ u3 : TC.Dat k,
          P₁ x1 x3 * (Q₁ h1 h3 * A₁ u1 u3) * (P₂ x3 x2 * (Q₂ h3 h2 * A₂ u3 u2))
        = ∑ x3 : TC.Path, ∑ h3 : Fin 2, ∑ u3 : TC.Dat k,
          (P₁ x1 x3 * P₂ x3 x2) * (Q₁ h1 h3 * Q₂ h3 h2) * (A₁ u1 u3 * A₂ u3 u2) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ x3 : TC.Path, ∑ h3 : Fin 2,
          (P₁ x1 x3 * P₂ x3 x2) * (Q₁ h1 h3 * Q₂ h3 h2) * ∑ u3 : TC.Dat k, A₁ u1 u3 * A₂ u3 u2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
      _ = (∑ x3 : TC.Path, ∑ h3 : Fin 2, (P₁ x1 x3 * P₂ x3 x2) * (Q₁ h1 h3 * Q₂ h3 h2)) *
          ∑ u3 : TC.Dat k, A₁ u1 u3 * A₂ u3 u2 := by
          simp_rw [← Finset.sum_mul]
      _ = (∑ x3 : TC.Path, (P₁ x1 x3 * P₂ x3 x2) * ∑ h3 : Fin 2, Q₁ h1 h3 * Q₂ h3 h2) *
          ∑ u3 : TC.Dat k, A₁ u1 u3 * A₂ u3 u2 := by
          congr 1; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
      _ = (∑ x3 : TC.Path, P₁ x1 x3 * P₂ x3 x2) * (∑ h3 : Fin 2, Q₁ h1 h3 * Q₂ h3 h2) *
          ∑ u3 : TC.Dat k, A₁ u1 u3 * A₂ u3 u2 := by
          rw [← Finset.sum_mul]
      _ = _ := by rw [mul_assoc]
  · simp [Matrix.mul_apply, TC.Sectors.sum_eq, TC.Sectors.coreOp_apply_unusedLvl_right,
      TC.Sectors.coreOp_apply_unusedLvl_left]
  · simp [Matrix.mul_apply, TC.Sectors.sum_eq, TC.Sectors.coreOp_apply_unusedLvl_right,
      TC.Sectors.coreOp_apply_unusedLvl_left]
  · simp [Matrix.mul_apply, TC.Sectors.sum_eq, TC.Sectors.coreOp_apply_unusedLvl_right,
      TC.Sectors.coreOp_apply_unusedLvl_left]

private theorem branchB2_ord_gram_flip_aux {k D : ℕ} (S : TC.Sectors k D) (θ : LC.Theta2 k)
    (f : Fin 2) (u₁ v₁ u₂ v₂ : TC.Dat k) :
    (LC.branchB2 S θ (.ord (f + 1) u₁ v₁))ᴴ * LC.branchB2 S θ (.ord (f + 1) u₂ v₂) =
      (LC.branchB2 S θ (.ord f u₁ v₁))ᴴ * LC.branchB2 S θ (.ord f u₂ v₂) := by
  have hfw : ∀ (x y : TC.Path) (f' : Fin 2) (R G : Fin 2 → CMatrix (TC.Dat k))
      (hR : ∀ h, (R h)ᴴ * R h = 1) (a₁ b₁ a₂ b₂ : TC.Dat k),
      (LC.flipWire S x y f' R G a₁ b₁)ᴴ * LC.flipWire S x y f' R G a₂ b₂ =
        if a₁ = a₂ then
          ∑ h : Fin 2, S.coreOp (Matrix.single x x 1) (Matrix.single h h 1)
            ((G h)ᴴ * Matrix.single b₁ b₂ 1 * G h)
        else 0 := fun x y f' R G hR a₁ b₁ a₂ b₂ => by
    simp only [LC.flipWire, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum]
    have hcore := sectors_coreOp_mul S
    have hct : ∀ (P : Matrix TC.Path TC.Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
        (A : CMatrix (TC.Dat k)),
        (S.coreOp P Q A)ᴴ = S.coreOp Pᴴ Qᴴ Aᴴ := fun P Q A => by
      ext i j
      rcases S.lvl_or_unusedLvl i with ⟨x1, h1, u1, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases S.lvl_or_unusedLvl j with ⟨x2, h2, u2, rfl⟩ | ⟨b, rfl⟩ <;>
        simp [Matrix.conjTranspose_apply, TC.Sectors.coreOp_apply_lvl_lvl,
          TC.Sectors.coreOp_apply_unusedLvl_left, TC.Sectors.coreOp_apply_unusedLvl_right, mul_comm]
        <;> ring
    have hcross : ∀ h₁ h₂ : Fin 2,
        (S.coreOp (Matrix.single y x 1) (Matrix.single (h₁ + f') h₁ 1)
          (R (h₁ + f') * Matrix.single a₁ b₁ 1 * G h₁))ᴴ *
        S.coreOp (Matrix.single y x 1) (Matrix.single (h₂ + f') h₂ 1)
          (R (h₂ + f') * Matrix.single a₂ b₂ 1 * G h₂) =
        if h₁ = h₂ ∧ a₁ = a₂ then
          S.coreOp (Matrix.single x x 1) (Matrix.single h₁ h₁ 1)
            ((G h₁)ᴴ * Matrix.single b₁ b₂ 1 * G h₁)
        else 0 := fun h₁ h₂ => by
      rw [hct, hcore]
      have hP : (Matrix.single y x (1 : ℂ))ᴴ * Matrix.single y x 1 = Matrix.single x x 1 := by
        simp [Matrix.conjTranspose_single, Matrix.single_mul_single_same]
      have hQ : (Matrix.single (h₁ + f') h₁ (1 : ℂ))ᴴ * Matrix.single (h₂ + f') h₂ 1 =
          if h₁ = h₂ then Matrix.single h₁ h₁ 1 else 0 := by
        rw [Matrix.conjTranspose_single, star_one]
        by_cases h : h₁ = h₂
        · subst h; simp [Matrix.single_mul_single_same]
        · have hne : h₁ + f' ≠ h₂ + f' := fun he => h (add_right_cancel he)
          simp [h, Matrix.single_mul_single_of_ne _ _ _ _ hne]
      rw [hP, hQ]
      by_cases hh : h₁ = h₂
      · subst hh
        rw [if_pos rfl]
        have hA : (R (h₁ + f') * Matrix.single a₁ b₁ 1 * G h₁)ᴴ *
            (R (h₁ + f') * Matrix.single a₂ b₂ 1 * G h₁) =
            if a₁ = a₂ then (G h₁)ᴴ * Matrix.single b₁ b₂ 1 * G h₁ else 0 := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one,
            Matrix.mul_assoc]
          have hmid : (R (h₁ + f'))ᴴ * (R (h₁ + f') * (Matrix.single a₂ b₂ 1 * G h₁)) =
              Matrix.single a₂ b₂ 1 * G h₁ := by
            rw [← Matrix.mul_assoc, hR (h₁ + f'), Matrix.one_mul]
          rw [hmid]
          by_cases ha : a₁ = a₂
          · subst ha
            simp only [if_true]
            rw [← Matrix.mul_assoc (Matrix.single b₁ a₁ 1), Matrix.single_mul_single_same, one_mul]
          · simp only [if_neg ha]
            rw [← Matrix.mul_assoc (Matrix.single b₁ a₁ 1),
              Matrix.single_mul_single_of_ne _ _ _ _ ha, zero_mul, mul_zero]
        rw [hA]
        by_cases ha : a₁ = a₂ <;> simp [ha, TC.Sectors.coreOp_zero_right]
      · simp [hh, TC.Sectors.coreOp_zero_mid]
    simp_rw [hcross]
    by_cases ha : a₁ = a₂
    · rw [if_pos ha]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.sum_eq_single h₁]
      · simp [ha]
      · intro h₂ _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [ha]
  have hcross0 : ∀ (f' : Fin 2) (a₁ b₁ a₂ b₂ : TC.Dat k),
      (LC.flipWire S .zero .one f' 1 1 a₁ b₁)ᴴ *
        LC.flipWire S .one .zero f' (LC.gate2 θ.V) (LC.gate2 θ.G) a₂ b₂ = 0 := fun f' a₁ b₁ a₂ b₂ => by
    have hcore0 := sectors_coreOp_mul S
    have hct0 : ∀ (P : Matrix TC.Path TC.Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
        (A : CMatrix (TC.Dat k)), (S.coreOp P Q A)ᴴ = S.coreOp Pᴴ Qᴴ Aᴴ := fun P Q A => by
      ext i j
      rcases S.lvl_or_unusedLvl i with ⟨x1, h1, u1, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases S.lvl_or_unusedLvl j with ⟨x2, h2, u2, rfl⟩ | ⟨b, rfl⟩ <;>
        simp [Matrix.conjTranspose_apply, TC.Sectors.coreOp_apply_lvl_lvl,
          TC.Sectors.coreOp_apply_unusedLvl_left, TC.Sectors.coreOp_apply_unusedLvl_right, mul_comm]
    simp only [LC.flipWire, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum, hct0, hcore0,
      Matrix.conjTranspose_single, star_one,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide : TC.Path.one ≠ TC.Path.zero),
      TC.Sectors.coreOp_zero_left, Finset.sum_const_zero]
  have hcross1 : ∀ (f' : Fin 2) (a₁ b₁ a₂ b₂ : TC.Dat k),
      (LC.flipWire S .one .zero f' (LC.gate2 θ.V) (LC.gate2 θ.G) a₁ b₁)ᴴ *
        LC.flipWire S .zero .one f' 1 1 a₂ b₂ = 0 := fun f' a₁ b₁ a₂ b₂ => by
    have h := congrArg Matrix.conjTranspose (hcross0 f' a₂ b₂ a₁ b₁)
    simpa [Matrix.conjTranspose_mul] using h
  have hgram : ∀ f' : Fin 2,
      (LC.branchB2 S θ (.ord f' u₁ v₁))ᴴ * LC.branchB2 S θ (.ord f' u₂ v₂) =
        (star (LC.amp2 k) * LC.amp2 k) •
          ((if v₁ = v₂ then
              ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                (Matrix.single u₁ u₂ 1)
            else 0) +
           (if u₁ = u₂ then
              ∑ h : Fin 2, S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                ((LC.gate2 θ.G h)ᴴ * Matrix.single v₁ v₂ 1 * LC.gate2 θ.G h)
            else 0)) := fun f' => by
    set W0 := LC.flipWire S .zero .one f' 1 1 v₁ u₁
    set W1 := LC.flipWire S .one .zero f' (LC.gate2 θ.V) (LC.gate2 θ.G) u₁ v₁
    set W0' := LC.flipWire S .zero .one f' 1 1 v₂ u₂
    set W1' := LC.flipWire S .one .zero f' (LC.gate2 θ.V) (LC.gate2 θ.G) u₂ v₂
    have hsplit : (LC.amp2 k • (W0 + W1))ᴴ * (LC.amp2 k • (W0' + W1')) =
        (star (LC.amp2 k) * LC.amp2 k) • (W0ᴴ * W0' + W1ᴴ * W1') := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        hcross0, hcross1, add_zero, zero_add]
    change (LC.amp2 k • (W0 + W1))ᴴ * (LC.amp2 k • (W0' + W1')) = _
    rw [hsplit]
    congr 1
    refine congrArg₂ (· + ·) ?_ ?_
    · simpa only [W0, W0', Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using
        hfw .zero .one f' (fun _ => 1) (fun _ => 1) (fun _ => by simp) v₁ u₁ v₂ u₂
    · exact hfw .one .zero f' (LC.gate2 θ.V) (LC.gate2 θ.G)
        (fun h => LC.conjTranspose_gate2_mul θ.V h) u₁ v₁ u₂ v₂
  rw [hgram (f + 1), hgram f]

/-- **Sign orthogonality at an ordinary box-`B` slot `t`** (`sampling.tex` lines 422, 561;
reused by `LAppDerivUV` `[H27]`): for any `X₀` on `R × Env` commuting with `flipOrdBOpCfg t` and
`slotSignOpCfg t`, and any vectors `h₁, h₂` blank at slot `t`, the fair flip sign `y_t` of
`LC.boxB2 S θ` kills `⟨K₀ S_t h₁, y_t o_t X₀ (K₀ S_t h₂)⟩`. -/
theorem B_sign_cancel_slot (S : TC.Sectors k D) (des : Design (TC.Dat k))
    (VA : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (θ : LC.Theta2 k)
    {t : Fin P.L} (ht : P.pattern t = true)
    (X₀ : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    (hX_flip : Commute (flipOrdBOpCfg (k := k) (X := Fin D × P.Mem) (R := R) t)
      (liftRunRE P X₀))
    (hX_sign : Commute (slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := R) t)
      (liftRunRE P X₀))
    {h₁ h₂ : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hh₁ : ∀ ω, ω.2.2 t ≠ none → h₁ ω = 0)
    (hh₂ : ∀ ω, ω.2.2 t ≠ none → h₂ ω = 0) :
    let S_t := LC.slotOp P R VA (LC.boxB2 S θ) t
    let K0 := envRegOp (X := Fin D × P.Mem) (R := R) t (regKraus des none)
    star (K0 *ᵥ (S_t *ᵥ h₁)) ⬝ᵥ
      ((slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := R) t *
          envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp true 1) *
          liftRunRE P X₀) *ᵥ
        (K0 *ᵥ (S_t *ᵥ h₂))) = 0 := by
  dsimp only
  let S_t := LC.slotOp P R VA (LC.boxB2 S θ) t
  let K0 := envRegOp (X := Fin D × P.Mem) (R := R) t (regKraus des none)
  let U := flipOrdBOpCfg (k := k) (X := Fin D × P.Mem) (R := R) t
  let Y := slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := R) t *
    envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp true 1)
  let M := K0ᴴ * (Y * liftRunRE P X₀) * K0
  -- First show `U * M * U = -M`.
  have hU_Y : U * Y * U = -Y := by
    change envRegOp t (flipOrdBReg k) * (envRegOp t (ordSignOp k) * envRegOp t (ordPairOp true 1)) *
      envRegOp t (flipOrdBReg k) = -(envRegOp t (ordSignOp k) * envRegOp t (ordPairOp true 1))
    rw [← envRegOp_mul, ← envRegOp_mul, ← envRegOp_mul, flipOrdBReg_conj_ordSignOp,
      ← neg_one_smul ℂ, envRegOp_smul, neg_one_smul]
  have hU_K0 : Commute U K0 := by
    change Commute (envRegOp t (flipOrdBReg k)) (envRegOp t (regKraus des none))
    show envRegOp t (flipOrdBReg k) * envRegOp t (regKraus des none) =
      envRegOp t (regKraus des none) * envRegOp t (flipOrdBReg k)
    rw [← envRegOp_mul, ← envRegOp_mul, (commute_flipOrdBReg_regKraus_none des).eq]
  have hK0d : K0 = Matrix.diagonal fun c =>
      if (ordPart (c.2.2 t)).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1 :=
    envRegOp_diagonal_eq t _
  have hK0h : K0ᴴ = K0 := by
    rw [hK0d, Matrix.diagonal_conjTranspose]; congr 1; funext c
    by_cases hc : (ordPart (c.2.2 t)).isSome
    · simp [hc, Complex.star_def, map_inv₀, Complex.conj_ofReal]
    · simp [hc]
  have hU_K0h : Commute U K0ᴴ := by
    rw [hK0h]; exact hU_K0
  have hU_M : U * M * U = -M := by
    calc U * (K0ᴴ * (Y * liftRunRE P X₀) * K0) * U
        = (U * K0ᴴ) * (Y * liftRunRE P X₀) * (K0 * U) := by simp only [Matrix.mul_assoc]
      _ = (K0ᴴ * U) * (Y * liftRunRE P X₀) * (U * K0) := by rw [hU_K0h.eq, hU_K0.eq]
      _ = K0ᴴ * (U * Y * liftRunRE P X₀ * U) * K0 := by simp only [Matrix.mul_assoc]
      _ = K0ᴴ * (U * Y * (U * liftRunRE P X₀)) * K0 := by
          rw [Matrix.mul_assoc (U * Y), hX_flip.symm.eq]
      _ = K0ᴴ * ((U * Y * U) * liftRunRE P X₀) * K0 := by simp only [Matrix.mul_assoc]
      _ = K0ᴴ * ((-Y) * liftRunRE P X₀) * K0 := by rw [hU_Y]
      _ = -M := by simp [M]
  -- Next show `S_tᴴ * M * S_t` is invariant under `M ↦ U * M * U` on blank inputs!
  have hflip_slot : ∀ (ω₁ ω₂ : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)),
      ω₁.2.2 t = none → ω₂.2.2 t = none →
      (S_tᴴ * (U * M * U) * S_t) ω₁ ω₂ = (S_tᴴ * M * S_t) ω₁ ω₂ := fun ω₁ ω₂ h1 h2 => by
    have hYd : Y = Matrix.diagonal fun c =>
        match ordPart (c.2.2 t) with | some (true, f, _, _) => (LC.flowSign f : ℂ) | _ => 0 := by
      change envRegOp t (ordSignOp k) * envRegOp t (ordPairOp true 1) = _
      rw [← envRegOp_mul, ordSignOp_mul_ordPairOp_true]; exact envRegOp_diagonal_eq t _
    have hsignd : slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := R) t = Matrix.diagonal fun c =>
        match ordPart (c.2.2 t) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0 :=
      envRegOp_diagonal_eq t _
    have hM_val : ∀ (x' x : Fin D × P.Mem) (r' r : R)
        (e' e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
        M (x', r', e') (x, r, e) =
          if x' = x then
            (if (ordPart (e' t)).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) *
            (match ordPart (e' t) with | some (true, f, _, _) => (LC.flowSign f : ℂ) | _ => 0) *
            X₀ (r', e') (r, e) *
            (if (ordPart (e t)).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1)
          else 0 := fun x' x r' r e' e => by
      dsimp only [M]
      rw [hK0h, hK0d, hYd]
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, liftRunRE_apply]
      by_cases hx : x' = x <;> simp [hx, mul_assoc]
    have hsum_eq : ∀ (N : CMatrix (LC.Omega P R (LC.Lab2 k) (LC.Lab2 k))),
        (∀ a' a, N a' a =
          (if a'.1 = a.1 then (1 : ℂ) else 0) *
          (if (ordPart (a'.2.2 t)).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) *
          (match ordPart (a'.2.2 t) with | some (true, f, _, _) => (LC.flowSign f : ℂ) | _ => 0) *
          X₀ a'.2 a.2 *
          (if (ordPart (a.2.2 t)).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1)) →
        (S_tᴴ * N * S_t) ω₁ ω₂ =
          if ω₁.1.2 = ω₂.1.2 then
            ∑ l' : LC.Lab2 k, ∑ l : LC.Lab2 k,
              ((LC.branchB2 S θ l')ᴴ * LC.branchB2 S θ l) ω₁.1.1 ω₂.1.1 *
                ((if (ordPart (some (Sum.inr l'))).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) *
                 (match ordPart (some (Sum.inr l')) with
                  | some (true, f, _, _) => (LC.flowSign f : ℂ) | _ => 0) *
                 X₀ (ω₁.2.1, Function.update ω₁.2.2 t (some (Sum.inr l')))
                    (ω₂.2.1, Function.update ω₂.2.2 t (some (Sum.inr l))) *
                 (if (ordPart (some (Sum.inr l))).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1))
          else 0 := fun N hN => by
      let emb₁ : Fin D × LC.Lab2 k → LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) :=
        fun p => ((p.1, ω₁.1.2), ω₁.2.1, Function.update ω₁.2.2 t (some (Sum.inr p.2)))
      let emb₂ : Fin D × LC.Lab2 k → LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) :=
        fun p => ((p.1, ω₂.1.2), ω₂.2.1, Function.update ω₂.2.2 t (some (Sum.inr p.2)))
      have hS_emb : ∀ (ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)) (hω : ω.2.2 t = none)
          (d : Fin D) (l : LC.Lab2 k),
          S_t ((d, ω.1.2), ω.2.1, Function.update ω.2.2 t (some (Sum.inr l))) ω =
            LC.branchB2 S θ l d ω.1.1 := fun ω hω d l => by
        simp [S_t, LC.slotOp_apply, ht, hω, TC.Protocol.slotKraus, LC.krausOf_boxB2]
      have hS_zero : ∀ (ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)) (hω : ω.2.2 t = none)
          (a : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)),
          (∀ p : Fin D × LC.Lab2 k,
            a ≠ ((p.1, ω.1.2), ω.2.1, Function.update ω.2.2 t (some (Sum.inr p.2)))) →
          S_t a ω = 0 := fun ω hω a hne => by
        simp only [S_t, LC.slotOp_apply, ht, ↓reduceIte, hω]
        cases hta : a.2.2 t with
        | none => simp
        | some lab =>
          rcases lab with l | l
          · simp [TC.Protocol.slotKraus, ht]
          · simp only [Option.elim_some]
            refine if_neg ?_
            rintro ⟨h1, h2, h3⟩
            exact hne (a.1.1, l) (Prod.ext (Prod.ext rfl h1) (Prod.ext h2 (funext fun j => by
              by_cases hj : j = t
              · subst hj; simpa [Function.update_self] using hta
              · simpa [Function.update_of_ne hj] using congrFun h3 j)))
      have hcol : ∀ (ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)) (hω : ω.2.2 t = none)
          (g : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ),
          (∀ a, S_t a ω = 0 → g a = 0) →
          ∑ a, g a = ∑ p : Fin D × LC.Lab2 k,
            g ((p.1, ω.1.2), ω.2.1, Function.update ω.2.2 t (some (Sum.inr p.2))) := by
        intro ω hω g hg
        let f : Fin D × LC.Lab2 k → LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) :=
          fun p => ((p.1, ω.1.2), ω.2.1, Function.update ω.2.2 t (some (Sum.inr p.2)))
        have hinj : Function.Injective f := fun p₁ p₂ he =>
          Prod.ext (congrArg (fun c => c.1.1) he)
            (Sum.inr.inj (Option.some.inj
              (by simpa only [f, Function.update_self] using congrFun (congrArg (fun c => c.2.2) he) t)))
        have hsum_im : ∑ p : Fin D × LC.Lab2 k, g (f p) =
            ∑ a ∈ Finset.univ.image f, g a :=
          (Finset.sum_image fun _ _ _ _ h => hinj h).symm
        rw [hsum_im]
        refine (Finset.sum_subset (Finset.subset_univ _) fun a _ hna => hg a ?_).symm
        exact hS_zero ω hω a fun p hp => hna (Finset.mem_image.2 ⟨p, Finset.mem_univ p, hp.symm⟩)
      rw [show (S_tᴴ * N * S_t) ω₁ ω₂ =
          ∑ a, ∑ a', star (S_t a' ω₁) * N a' a * S_t a ω₂ by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]]
      rw [hcol ω₂ h2 _ fun a ha => by simp [ha]]
      have h1_col : ∀ p₂ : Fin D × LC.Lab2 k,
          ∑ a', star (S_t a' ω₁) * N a' (emb₂ p₂) * S_t (emb₂ p₂) ω₂ =
            ∑ p₁ : Fin D × LC.Lab2 k,
              star (S_t (emb₁ p₁) ω₁) * N (emb₁ p₁) (emb₂ p₂) * S_t (emb₂ p₂) ω₂ := fun p₂ =>
        hcol ω₁ h1 _ fun a' ha' => by simp [ha']
      have hS1 : ∀ p₁ : Fin D × LC.Lab2 k, S_t (emb₁ p₁) ω₁ = LC.branchB2 S θ p₁.2 p₁.1 ω₁.1.1 :=
        fun p₁ => hS_emb ω₁ h1 p₁.1 p₁.2
      have hS2 : ∀ p₂ : Fin D × LC.Lab2 k, S_t (emb₂ p₂) ω₂ = LC.branchB2 S θ p₂.2 p₂.1 ω₂.1.1 :=
        fun p₂ => hS_emb ω₂ h2 p₂.1 p₂.2
      simp_rw [show ∀ p₂ : Fin D × LC.Lab2 k,
          ((p₂.1, ω₂.1.2), ω₂.2.1, Function.update ω₂.2.2 t (some (Sum.inr p₂.2))) = emb₂ p₂ from
            fun _ => rfl, h1_col, hS1, hS2, hN]
      by_cases hm : ω₁.1.2 = ω₂.1.2
      · rw [if_pos hm]
        simp_rw [Fintype.sum_prod_type]
        calc ∑ d : Fin D, ∑ l : LC.Lab2 k, ∑ d' : Fin D, ∑ l' : LC.Lab2 k, _
            = ∑ l' : LC.Lab2 k, ∑ l : LC.Lab2 k, ∑ d : Fin D, ∑ d' : Fin D, _ := by
                calc ∑ d, ∑ l, ∑ d', ∑ l', _
                    = ∑ d, ∑ d', ∑ l, ∑ l', _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ d, ∑ d', ∑ l', ∑ l, _ := Finset.sum_congr rfl fun _ _ =>
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ d, ∑ l', ∑ d', ∑ l, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ l', ∑ d, ∑ d', ∑ l, _ := Finset.sum_comm
                  _ = ∑ l', ∑ d, ∑ l, ∑ d', _ := Finset.sum_congr rfl fun _ _ =>
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ l', ∑ l, ∑ d, ∑ d', _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun l _ => ?_
              simp only [emb₁, emb₂, Prod.mk.injEq, hm, and_true,
                Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Function.update_self]
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.sum_eq_single d]
              · simp only [if_true, one_mul]; ring
              · intro d' _ hne; simp [hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [if_neg hm]
        refine Finset.sum_eq_zero fun p₂ _ => Finset.sum_eq_zero fun p₁ _ => ?_
        simp [emb₁, emb₂, hm]
    rw [hU_M, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply,
      hsum_eq M (fun a' a => by rw [hM_val]; split_ifs <;> ring)]
    by_cases hm : ω₁.1.2 = ω₂.1.2
    · rw [if_pos hm]
      -- Wait: `hflip_slot` wants `S_tᴴ * (U*M*U) * S_t = S_tᴴ * M * S_t`, so we show `RHS = -RHS`!
      suffices hzero : ∑ l' : LC.Lab2 k, ∑ l : LC.Lab2 k,
          ((LC.branchB2 S θ l')ᴴ * LC.branchB2 S θ l) ω₁.1.1 ω₂.1.1 *
            ((if (ordPart (some (Sum.inr l'))).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) *
             (match ordPart (some (Sum.inr l')) with
              | some (true, f, _, _) => (LC.flowSign f : ℂ) | _ => 0) *
             X₀ (ω₁.2.1, Function.update ω₁.2.2 t (some (Sum.inr l')))
                (ω₂.2.1, Function.update ω₂.2.2 t (some (Sum.inr l))) *
             (if (ordPart (some (Sum.inr l))).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1)) = 0 by
        rw [hzero, neg_zero]
      let fl : LC.Lab2 k → LC.Lab2 k := fun
        | .ord f u v => .ord (f + 1) u v
        | l => l
      have hfl_inv : Function.Involutive fl := fun l => by
        cases l with
        | ord f u v => change LC.Lab2.ord (f + 1 + 1) u v = .ord f u v; congr 1; fin_cases f <;> rfl
        | mark _ _ _ => rfl
        | bot => rfl
        | unused => rfl
      have hfl_sum : ∀ l : LC.Lab2 k, some (Sum.inr (fl l)) = flipOrdB (some (Sum.inr l)) :=
        fun l => by cases l <;> rfl
      have hX_fl : ∀ l' l : LC.Lab2 k,
          X₀ (ω₁.2.1, Function.update ω₁.2.2 t (some (Sum.inr (fl l'))))
             (ω₂.2.1, Function.update ω₂.2.2 t (some (Sum.inr (fl l)))) =
          X₀ (ω₁.2.1, Function.update ω₁.2.2 t (some (Sum.inr l')))
             (ω₂.2.1, Function.update ω₂.2.2 t (some (Sum.inr l))) := fun l' l => by
        have hUU : U * liftRunRE P X₀ * U = liftRunRE P X₀ := by
          rw [hX_flip.eq, Matrix.mul_assoc]
          have hU2 : U * U = 1 := by
            change envRegOp t (flipOrdBReg k) * envRegOp t (flipOrdBReg k) = 1
            rw [← envRegOp_mul, flipOrdBReg_mul_self, envRegOp_one]
          rw [hU2, Matrix.mul_one]
        have he := congrFun (congrFun hUU
          (ω₁.1, ω₁.2.1, Function.update ω₁.2.2 t (some (Sum.inr l'))))
          (ω₁.1, ω₂.2.1, Function.update ω₂.2.2 t (some (Sum.inr l)))
        have hL_u : (U * liftRunRE P X₀ * U)
            (ω₁.1, ω₁.2.1, Function.update ω₁.2.2 t (some (Sum.inr l')))
            (ω₁.1, ω₂.2.1, Function.update ω₂.2.2 t (some (Sum.inr l))) =
            X₀ (ω₁.2.1, Function.update ω₁.2.2 t (some (Sum.inr (fl l'))))
               (ω₂.2.1, Function.update ω₂.2.2 t (some (Sum.inr (fl l)))) := by
          simp only [Matrix.mul_apply, U, flipOrdBOpCfg, envRegOp_apply, flipOrdBReg, Matrix.of_apply]
          rw [Finset.sum_eq_single (ω₁.1, ω₂.2.1, Function.update ω₂.2.2 t (some (Sum.inr (fl l))))]
          · rw [Finset.sum_eq_single (ω₁.1, ω₁.2.1, Function.update ω₁.2.2 t (some (Sum.inr (fl l'))))]
            · have heq_t : some (Sum.inr l') =
                  flipOrdB (Function.update ω₁.2.2 t (some (Sum.inr (fl l'))) t) := by
                rw [Function.update_self, hfl_sum, flipOrdB_involutive k]
              have heq_t2 : Function.update ω₂.2.2 t (some (Sum.inr (fl l))) t =
                  flipOrdB (Function.update ω₂.2.2 t (some (Sum.inr l)) t) := by
                rw [Function.update_self, Function.update_self, hfl_sum]
              rw [Function.update_self, Function.update_self, if_pos ⟨rfl, rfl, by simp [Function.update_idem]⟩,
                if_pos heq_t, if_pos ⟨rfl, rfl, by simp [Function.update_idem]⟩]
              dsimp only; simp [Function.update_self, hfl_sum, liftRunRE_apply]
            · intro ⟨x1, r1, e1⟩ _ hne
              split_ifs with h1 h2
              · exfalso; apply hne; rcases h1 with ⟨rfl, rfl, hupd⟩
                refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
                dsimp only at h2 hupd ⊢
                by_cases hj : j = t
                · subst hj; rw [Function.update_self] at h2 ⊢
                  have he1 : e1 j = flipOrdB (some (Sum.inr l')) := by
                    rw [h2, flipOrdB_involutive k]
                  rw [he1, ← hfl_sum]
                · have := congrFun hupd j; simpa [Function.update_of_ne hj] using this.symm
              · simp
              · simp
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro ⟨x1, r1, e1⟩ _ hne
            split_ifs with h1 h2
            · exfalso; apply hne; rcases h1 with ⟨rfl, rfl, hupd⟩
              refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
              dsimp only at h2 hupd ⊢
              by_cases hj : j = t
              · subst hj; rw [Function.update_self] at h2 ⊢; rw [hfl_sum, h2]
              · have := congrFun hupd j; simpa [Function.update_of_ne hj] using this
            · simp
            · simp
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hL_u, liftRunRE_apply, if_pos rfl] at he
        exact he
      have hsign_eq : ∀ l' l : LC.Lab2 k,
          (match ordPart (some (Sum.inr l')) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) *
            X₀ (ω₁.2.1, Function.update ω₁.2.2 t (some (Sum.inr l')))
               (ω₂.2.1, Function.update ω₂.2.2 t (some (Sum.inr l))) =
          X₀ (ω₁.2.1, Function.update ω₁.2.2 t (some (Sum.inr l')))
             (ω₂.2.1, Function.update ω₂.2.2 t (some (Sum.inr l))) *
          (match ordPart (some (Sum.inr l)) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) :=
        fun l' l => by
          have := congrFun (congrFun hX_sign.eq
            (ω₁.1, ω₁.2.1, Function.update ω₁.2.2 t (some (Sum.inr l'))))
            (ω₁.1, ω₂.2.1, Function.update ω₂.2.2 t (some (Sum.inr l)))
          simpa [hsignd, Matrix.diagonal_mul, Matrix.mul_diagonal, liftRunRE_apply] using this
      have hneg_self : ∀ Sval : ℂ, Sval = -Sval → Sval = 0 := fun Sval h =>
        (mul_eq_zero.1 (show (2 : ℂ) * Sval = 0 by linear_combination h)).resolve_left two_ne_zero
      refine hneg_self _ ?_
      have hreindex := hfl_inv.bijective
      conv_lhs => rw [← Equiv.sum_comp (Equiv.ofBijective fl hreindex)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l' _ => ?_
      dsimp only [Equiv.ofBijective_apply]
      conv_lhs => rw [← Equiv.sum_comp (Equiv.ofBijective fl hreindex)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only [Equiv.ofBijective_apply]
      rw [hX_fl]
      cases l' with
      | ord f' u' v' =>
        cases l with
        | ord f u v =>
          by_cases hff : f' = f
          · subst hff
            change ((LC.branchB2 S θ (.ord (f' + 1) u' v'))ᴴ *
              LC.branchB2 S θ (.ord (f' + 1) u v)) ω₁.1.1 ω₂.1.1 * _ = _
            rw [branchB2_ord_gram_flip_aux]
            fin_cases f'
            · simp only [fl, ordPart, Option.isSome_some, ↓reduceIte, LC.flowSign,
                show ∀ h, (⟨0, h⟩ : Fin 2) + 1 = (1 : Fin 2) from fun _ => rfl,
                show ((1 : Fin 2) = 0) ↔ False from by decide,
                show ((⟨0, by decide⟩ : Fin 2) = 0) ↔ True from by decide,
                Complex.ofReal_one, Complex.ofReal_neg]; ring
            · simp only [fl, ordPart, Option.isSome_some, ↓reduceIte, LC.flowSign,
                show ∀ h, (⟨1, h⟩ : Fin 2) + 1 = (0 : Fin 2) from fun _ => rfl,
                show ((0 : Fin 2) = 0) ↔ True from by decide,
                show ((⟨1, by decide⟩ : Fin 2) = 0) ↔ False from by decide,
                Complex.ofReal_one, Complex.ofReal_neg]; ring
          · have hX0 : X₀ (ω₁.2.1, Function.update ω₁.2.2 t (some (Sum.inr (.ord f' u' v'))))
                (ω₂.2.1, Function.update ω₂.2.2 t (some (Sum.inr (.ord f u v)))) = 0 := by
              have hs := hsign_eq (.ord f' u' v') (.ord f u v)
              simp only [ordPart] at hs
              fin_cases f' <;> fin_cases f
              · exact (hff rfl).elim
              · exact hneg_self _ (by simpa [LC.flowSign] using hs)
              · exact hneg_self _ (by simpa [LC.flowSign] using hs.symm)
              · exact (hff rfl).elim
            simp [hX0]
        | mark fm um vm =>
          have hX0 := hsign_eq (.ord f' u' v') (.mark fm um vm)
          simp only [ordPart, mul_zero] at hX0
          have hf0 : (LC.flowSign f' : ℂ) ≠ 0 := by fin_cases f' <;> simp [LC.flowSign]
          simp [(mul_eq_zero.1 hX0).resolve_left hf0]
        | bot =>
          have hX0 := hsign_eq (.ord f' u' v') .bot
          simp only [ordPart, mul_zero] at hX0
          have hf0 : (LC.flowSign f' : ℂ) ≠ 0 := by fin_cases f' <;> simp [LC.flowSign]
          simp [(mul_eq_zero.1 hX0).resolve_left hf0]
        | unused =>
          have hX0 := hsign_eq (.ord f' u' v') .unused
          simp only [ordPart, mul_zero] at hX0
          have hf0 : (LC.flowSign f' : ℂ) ≠ 0 := by fin_cases f' <;> simp [LC.flowSign]
          simp [(mul_eq_zero.1 hX0).resolve_left hf0]
      | mark _ _ _ => simp [fl, ordPart]
      | bot => simp [fl, ordPart]
      | unused => simp [fl, ordPart]
    · simp [hm]
  have hS : star (K0 *ᵥ (S_t *ᵥ h₁)) ⬝ᵥ ((Y * liftRunRE P X₀) *ᵥ (K0 *ᵥ (S_t *ᵥ h₂))) =
      star h₁ ⬝ᵥ ((S_tᴴ * M * S_t) *ᵥ h₂) := by
    simp only [M, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.mul_assoc]
  have hneg : star h₁ ⬝ᵥ ((S_tᴴ * M * S_t) *ᵥ h₂) = -(star h₁ ⬝ᵥ ((S_tᴴ * M * S_t) *ᵥ h₂)) := by
    have heq : star h₁ ⬝ᵥ ((S_tᴴ * (U * M * U) * S_t) *ᵥ h₂) =
        star h₁ ⬝ᵥ ((S_tᴴ * M * S_t) *ᵥ h₂) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
      by_cases h1 : ω₁.2.2 t = none
      · by_cases h2 : ω₂.2.2 t = none
        · rw [hflip_slot ω₁ ω₂ h1 h2]
        · simp [hh₂ ω₂ h2]
      · simp [hh₁ ω₁ h1]
    rw [hU_M] at heq
    simpa [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mulVec, dotProduct_neg] using heq.symm
  rw [hS]
  have h2z : (2 : ℂ) * (star h₁ ⬝ᵥ ((S_tᴴ * M * S_t) *ᵥ h₂)) = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.1 h2z).resolve_left two_ne_zero

private theorem liftRunRE_mul {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [Fintype LB] (X Y : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRunRE P (X * Y) = liftRunRE P X * liftRunRE P Y := by
  rw [liftRunRE, liftRunRE, liftRunRE, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

private theorem liftRE_mul {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [Fintype LB] (X Y : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRE P (X * Y) = liftRE P X * liftRE P Y := by
  rw [liftRE, liftRE, liftRE, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

private theorem liftRunRE_conjTranspose {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    (liftRunRE P X)ᴴ = liftRunRE P Xᴴ := by
  simp [liftRunRE, Matrix.conjTranspose_kronecker]

private theorem liftRE_conjTranspose {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    (liftRE P X)ᴴ = liftRE P Xᴴ := by
  simp [liftRE, Matrix.conjTranspose_kronecker]

private theorem liftRE_mul_postOp {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRE P X * LC.postOp P R LA LB = LC.postOp P R LA LB * liftRunRE P X := by
  simp [liftRE, liftRunRE, LC.postOp, ← Matrix.mul_kronecker_mul]

private theorem liftRunRE_commute_midOp {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) (j : Fin P.L) :
    Commute (liftRunRE P X) (LC.midOp P R LA LB j) := by
  show liftRunRE P X * LC.midOp P R LA LB j = LC.midOp P R LA LB j * liftRunRE P X
  simp [liftRunRE, LC.midOp, ← Matrix.mul_kronecker_mul]

private theorem suppLERE_mono {R : Type} {L : ℕ} {Lab : Type} [DecidableEq Lab]
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) {X : CMatrix (R × TC.Env L Lab)} (hX : SuppLERE t₁ X) :
    SuppLERE t₂ X := fun r r' κ κ' => by
  rw [hX r r' κ κ']
  by_cases h₂ : ∀ j : Fin L, t₂ + 1 ≤ (j : ℕ) → κ j = κ' j
  · rw [if_pos h₂]
    conv_rhs => rw [hX]
    by_cases h₁ : ∀ j : Fin L, t₁ + 1 ≤ (j : ℕ) → κ j = κ' j
    · rw [if_pos h₁, if_pos]
      · congr 1
        · refine Prod.ext rfl (funext fun j => ?_)
          by_cases hj : (j : ℕ) < t₁ + 1
          · simp [hj, Nat.lt_of_lt_of_le hj (Nat.add_le_add_right h 1)]
          · simp [hj]
        · refine Prod.ext rfl (funext fun j => ?_)
          by_cases hj : (j : ℕ) < t₁ + 1
          · simp [hj, Nat.lt_of_lt_of_le hj (Nat.add_le_add_right h 1)]
          · simp [hj]
      · intro j hj
        by_cases hj2 : (j : ℕ) < t₂ + 1
        · simp [hj2, h₁ j hj]
        · simp [hj2]
    · rw [if_neg h₁, if_neg]
      intro hall; apply h₁; intro j hj
      by_cases hj2 : (j : ℕ) < t₂ + 1
      · simpa [hj2] using hall j hj
      · exact h₂ j (Nat.le_of_not_lt hj2)
  · rw [if_neg h₂, if_neg]
    intro hall; apply h₂; intro j hj
    exact hall j (le_trans (Nat.add_le_add_right h 1) hj)

private theorem suppLERE_envRegOpRE {R : Type} [DecidableEq R] {L : ℕ} {Lab : Type} [DecidableEq Lab]
    (t : Fin L) (M : CMatrix (Option Lab)) :
    SuppLERE (t : ℕ) (envRegOpRE (R := R) t M) := fun r r' κ κ' => by
  simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  have ht_lt : (t : ℕ) < (t : ℕ) + 1 := Nat.lt_succ_self _
  by_cases hgt : ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → κ j = κ' j
  · rw [if_pos hgt]
    simp only [if_pos ht_lt]
    congr 1; refine if_congr ?_ rfl rfl
    simp only [funext_iff]
    constructor
    · intro hall j
      by_cases hjt : j = t
      · subst hjt; simp
      · by_cases hlt : (j : ℕ) < (t : ℕ) + 1
        · rw [Function.update_of_ne hjt, Function.update_of_ne hjt, if_pos hlt, if_pos hlt]
          simpa [Function.update_of_ne hjt] using hall j
        · rw [Function.update_of_ne hjt, Function.update_of_ne hjt, if_neg hlt, if_neg hlt]
    · intro hall j
      by_cases hjt : j = t
      · subst hjt; simp
      · by_cases hlt : (j : ℕ) < (t : ℕ) + 1
        · have hj := hall j
          rw [Function.update_of_ne hjt, Function.update_of_ne hjt, if_pos hlt, if_pos hlt] at hj
          rw [Function.update_of_ne hjt, Function.update_of_ne hjt]
          exact hj
        · simpa [Function.update_of_ne hjt] using hgt j (Nat.le_of_not_lt hlt)
  · rw [if_neg hgt]
    by_cases hrr : r = r'
    · subst hrr; simp only [if_true, one_mul]
      refine if_neg fun hall => hgt fun j hj => ?_
      have hjt : j ≠ t := fun he => by subst he; omega
      simpa [Function.update_of_ne hjt] using congrFun hall j
    · simp [hrr]

private theorem suppLERE_mul {R : Type} [Fintype R] {L : ℕ} {Lab : Type} [Fintype Lab]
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
      funext ⟨j, hj⟩; simp [split, Nat.not_lt_of_ge hj, show ¬ (j : ℕ) ≤ t by omega]
    rw [if_pos htail]
    exact congrArg₂ (X₀ * Y₀)
      (Prod.ext rfl (funext fun ⟨j, hj⟩ => by simp [split, hj, Nat.lt_succ_iff.1 hj]))
      (Prod.ext rfl (funext fun ⟨j, hj⟩ => by simp [split, hj, Nat.lt_succ_iff.1 hj]))
  · rw [if_neg hgt, if_neg (mt hiff.2 hgt)]

private theorem suppLERE_commute_envRegOp_gt {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    {t : ℕ} {j : Fin P.L} (hj : t + 1 ≤ (j : ℕ))
    {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hX : SuppLERE t X)
    (M : CMatrix (Option (LA ⊕ LB))) :
    Commute (liftRunRE P X) (envRegOp (X := Fin D × P.Mem) (R := R) j M) := by
  show liftRunRE P X * envRegOp j M = envRegOp j M * liftRunRE P X
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  simp only [Matrix.mul_apply, liftRunRE_apply, envRegOp_apply]
  have hnotlt : ¬ (j : ℕ) < t + 1 := Nat.not_lt_of_ge hj
  have hL : ∑ ω : LC.Omega P R LA LB,
      (if x' = ω.1 then X (r', e') ω.2 else 0) *
      (if ω.1 = x ∧ ω.2.1 = r ∧ Function.update ω.2.2 j none = Function.update e j none
       then M (ω.2.2 j) (e j) else 0) =
      if x' = x then X (r', e') (r, Function.update e j (e' j)) * M (e' j) (e j) else 0 := by
    by_cases hx : x' = x
    · subst hx; rw [if_pos rfl]
      rw [Finset.sum_eq_single (x', r, Function.update e j (e' j))]
      · simp [Function.update_idem]
      · intro ⟨x1, r1, e1⟩ _ hne
        by_cases h1 : x' = x1
        · subst h1
          by_cases h2 : r1 = r ∧ Function.update e1 j none = Function.update e j none
          · rcases h2 with ⟨hr, hupd⟩
            have hne_j : e' j ≠ e1 j := fun hej => hne <|
              Prod.ext rfl (Prod.ext hr (funext fun i => by
                by_cases hij : i = j
                · subst hij; simpa using hej.symm
                · have := congrFun hupd i; simpa [Function.update_of_ne hij] using this))
            simp only [hr, hupd, and_self, if_true, one_mul, hX r' r e' e1]
            have hf : ¬ ∀ i : Fin P.L, t < (i : ℕ) → e' i = e1 i := fun hall => hne_j (hall j hj)
            simp [hf]
          · simp [h2]
        · simp [h1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [if_neg hx]; refine Finset.sum_eq_zero fun ω _ => ?_
      split_ifs with h1 h2
      · exact absurd (h1.trans h2.1) hx
      · simp
      · simp
      · simp
  have hR : ∑ ω : LC.Omega P R LA LB,
      (if x' = ω.1 ∧ r' = ω.2.1 ∧ Function.update e' j none = Function.update ω.2.2 j none
       then M (e' j) (ω.2.2 j) else 0) * (if ω.1 = x then X ω.2 (r, e) else 0) =
      if x' = x then M (e' j) (e j) * X (r', Function.update e' j (e j)) (r, e) else 0 := by
    by_cases hx : x' = x
    · subst hx; rw [if_pos rfl]
      rw [Finset.sum_eq_single (x', r', Function.update e' j (e j))]
      · simp [Function.update_idem]
      · intro ⟨x1, r1, e1⟩ _ hne
        by_cases h1 : x1 = x'
        · subst h1
          by_cases h2 : r' = r1 ∧ Function.update e' j none = Function.update e1 j none
          · rcases h2 with ⟨hr, hupd⟩
            have hne_j : e1 j ≠ e j := fun hej => hne <|
              Prod.ext rfl (Prod.ext hr.symm (funext fun i => by
                by_cases hij : i = j
                · subst hij; simpa using hej
                · have := congrFun hupd i; simpa [Function.update_of_ne hij] using this.symm))
            simp only [hr, hupd, and_self, if_true, mul_one, hX r1 r e1 e]
            have hf : ¬ ∀ i : Fin P.L, t < (i : ℕ) → e1 i = e i := fun hall => hne_j (hall j hj)
            simp [hf]
          · simp [h2]
        · simp [h1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [if_neg hx]; refine Finset.sum_eq_zero fun ω _ => ?_
      split_ifs with h1 h2
      · exact absurd (h1.1.trans h2) hx
      · simp
      · simp
      · simp
  rw [hL, hR]
  by_cases hx : x' = x
  · rw [if_pos hx, if_pos hx, mul_comm]
    congr 1
    rw [hX r' r e' (Function.update e j (e' j)), hX r' r (Function.update e' j (e j)) e]
    have hiff : (∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → e' i = Function.update e j (e' j) i) ↔
        (∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → Function.update e' j (e j) i = e i) :=
      forall_congr' fun i => imp_congr_right fun _ => by
        by_cases hij : i = j
        · subst hij; simp
        · simp [Function.update_of_ne hij]
    refine if_congr hiff ?_ rfl
    congr 1
    · refine Prod.ext rfl (funext fun i => ?_)
      by_cases hi : (i : ℕ) < t + 1
      · have hij : i ≠ j := fun he => by subst he; omega
        simp [hi, Function.update_of_ne hij]
      · simp [hi]
    · refine Prod.ext rfl (funext fun i => ?_)
      by_cases hi : (i : ℕ) < t + 1
      · have hij : i ≠ j := fun he => by subst he; omega
        simp [hi, Function.update_of_ne hij]
      · simp [hi]
  · simp [hx]

private theorem suppLERE_commute_slotOp_gt {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    {t : ℕ} {j : Fin P.L} (hj : t + 1 ≤ (j : ℕ))
    {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hX : SuppLERE t X) :
    Commute (liftRunRE P X) (LC.slotOp P R VA VB j) := by
  show liftRunRE P X * LC.slotOp P R VA VB j = LC.slotOp P R VA VB j * liftRunRE P X
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  simp only [Matrix.mul_apply, liftRunRE_apply, LC.slotOp_apply]
  have hnotlt : ¬ (j : ℕ) < t + 1 := Nat.not_lt_of_ge hj
  let K : Option (LA ⊕ LB) → ℂ := fun o =>
    o.elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x'.1 x.1
  have hL : ∑ ω : LC.Omega P R LA LB,
      (if x' = ω.1 then X (r', e') ω.2 else 0) *
      (if ω.1.2 = x.2 ∧ ω.2.1 = r ∧ Function.update ω.2.2 j none = e
       then (ω.2.2 j).elim 0 (fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l ω.1.1 x.1) else 0) =
      if x'.2 = x.2 ∧ e j = none then
        X (r', e') (r, Function.update e j (e' j)) * K (e' j)
      else 0 := by
    by_cases hcond : x'.2 = x.2 ∧ e j = none
    · rw [if_pos hcond]
      have hupd_e : Function.update e j none = e := funext fun i => by
        by_cases hi : i = j
        · subst hi; simp [hcond.2]
        · simp [Function.update_of_ne hi]
      rw [Finset.sum_eq_single (x', r, Function.update e j (e' j))]
      · simp only [hcond.1, Function.update_idem, Function.update_self, hupd_e,
          and_self, if_true, K, mul_comm]
      · intro ⟨x1, r1, e1⟩ _ hne
        by_cases h1 : x' = x1
        · subst h1
          by_cases h2 : x'.2 = x.2 ∧ r1 = r ∧ Function.update e1 j none = e
          · rcases h2 with ⟨_, rfl, hupd⟩
            have hne_j : e' j ≠ e1 j := fun hej => hne <|
              Prod.ext rfl (Prod.ext rfl (funext fun i => by
                by_cases hij : i = j
                · subst hij; simpa using hej.symm
                · have := congrFun hupd i; simpa [Function.update_of_ne hij] using this))
            simp only [hcond.1, hupd, and_self, if_true, hX r' r1 e' e1]
            have hf : ¬ ∀ i : Fin P.L, t < (i : ℕ) → e' i = e1 i := fun hall => hne_j (hall j hj)
            simp [hf]
          · simp [h2]
        · simp [h1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [if_neg hcond]; refine Finset.sum_eq_zero fun ⟨x1, r1, e1⟩ _ => ?_
      split_ifs with h1 h2
      · exfalso; apply hcond
        refine ⟨h1 ▸ h2.1, ?_⟩
        have := congrFun h2.2.2 j; simpa using this.symm
      · simp
      · simp
      · simp
  have hR : ∑ ω : LC.Omega P R LA LB,
      (if x'.2 = ω.1.2 ∧ r' = ω.2.1 ∧ Function.update e' j none = ω.2.2
       then (e' j).elim 0 (fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x'.1 ω.1.1) else 0) *
      (if ω.1 = x then X ω.2 (r, e) else 0) =
      if x'.2 = x.2 ∧ e j = none then
        K (e' j) * X (r', Function.update e' j none) (r, e)
      else 0 := by
    by_cases hcond : x'.2 = x.2 ∧ e j = none
    · rw [if_pos hcond]
      rw [Finset.sum_eq_single (x, r', Function.update e' j none)]
      · simp [hcond.1, K]
      · intro ⟨x1, r1, e1⟩ _ hne
        by_cases h2 : x1 = x
        · subst h2
          by_cases h1 : x'.2 = x1.2 ∧ r' = r1 ∧ Function.update e' j none = e1
          · exact absurd (show (x1, r1, e1) = (x1, r', Function.update e' j none) from
              Prod.ext rfl (Prod.ext h1.2.1.symm h1.2.2.symm)) hne
          · simp [h1]
        · simp [h2]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [if_neg hcond]; refine Finset.sum_eq_zero fun ⟨x1, r1, e1⟩ _ => ?_
      split_ifs with h1 h2
      · by_cases hej : e j = none
        · exact (hcond ⟨h2 ▸ h1.1, hej⟩).elim
        · have he1 : e1 j = none := by have := congrFun h1.2.2 j; simpa using this.symm
          have hf : ¬ ∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → e1 i = e i := fun hall =>
            hej (by rw [← hall j hj, he1])
          rw [hX r1 r e1 e, if_neg hf, mul_zero]
      · simp
      · simp
      · simp
  rw [hL, hR]
  by_cases hcond : x'.2 = x.2 ∧ e j = none
  · rw [if_pos hcond, if_pos hcond, mul_comm]
    congr 1
    rw [hX r' r e' (Function.update e j (e' j)), hX r' r (Function.update e' j none) e]
    have hiff : (∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → e' i = Function.update e j (e' j) i) ↔
        (∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → Function.update e' j none i = e i) :=
      forall_congr' fun i => imp_congr_right fun _ => by
        by_cases hij : i = j
        · subst hij; simp [hcond.2]
        · simp [Function.update_of_ne hij]
    refine if_congr hiff ?_ rfl
    congr 1
    · refine Prod.ext rfl (funext fun i => ?_)
      by_cases hi : (i : ℕ) < t + 1
      · have hij : i ≠ j := fun he => by subst he; omega
        simp [hi, Function.update_of_ne hij]
      · simp [hi]
    · refine Prod.ext rfl (funext fun i => ?_)
      by_cases hi : (i : ℕ) < t + 1
      · have hij : i ≠ j := fun he => by subst he; omega
        simp [hi, Function.update_of_ne hij]
      · simp [hi]
  · simp [hcond]

private theorem sum_inner_post_tail {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k)) (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : In × R → ℂ)
    (m : ℕ) (r₀ : SampleSeq P.L des)
    (Z₁ Z₂ : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    (hZ₁_env : ∀ j : Fin P.L, m ≤ (j : ℕ) → ∀ M, Commute (liftRunRE P Z₁) (envRegOp j M))
    (hZ₂_env : ∀ j : Fin P.L, m ≤ (j : ℕ) → ∀ M, Commute (liftRunRE P Z₂) (envRegOp j M))
    (hZ₁_slot : ∀ j : Fin P.L, m ≤ (j : ℕ) → Commute (liftRunRE P Z₁) (LC.slotOp P R VA VB j))
    (hZ₂_slot : ∀ j : Fin P.L, m ≤ (j : ℕ) → Commute (liftRunRE P Z₂) (LC.slotOp P R VA VB j)) :
    ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, (j : ℕ) < m → r j = r₀ j),
      star (liftRE P Z₁ *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
        (liftRE P Z₂ *ᵥ recFinal P des VA VB ψ r) =
      star (liftRunRE P Z₁ *ᵥ recHistory P des VA VB ψ r₀ m) ⬝ᵥ
        (liftRunRE P Z₂ *ᵥ recHistory P des VA VB ψ r₀ m) := by
  have hstep : ∀ d : ℕ, ∀ m : ℕ, P.L - m = d → ∀ r₀ : SampleSeq P.L des,
      (∀ j : Fin P.L, m ≤ (j : ℕ) → ∀ M, Commute (liftRunRE P Z₁) (envRegOp j M)) →
      (∀ j : Fin P.L, m ≤ (j : ℕ) → ∀ M, Commute (liftRunRE P Z₂) (envRegOp j M)) →
      (∀ j : Fin P.L, m ≤ (j : ℕ) → Commute (liftRunRE P Z₁) (LC.slotOp P R VA VB j)) →
      (∀ j : Fin P.L, m ≤ (j : ℕ) → Commute (liftRunRE P Z₂) (LC.slotOp P R VA VB j)) →
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, (j : ℕ) < m → r j = r₀ j),
        star (liftRE P Z₁ *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
          (liftRE P Z₂ *ᵥ recFinal P des VA VB ψ r) =
        star (liftRunRE P Z₁ *ᵥ recHistory P des VA VB ψ r₀ m) ⬝ᵥ
          (liftRunRE P Z₂ *ᵥ recHistory P des VA VB ψ r₀ m) := by
    intro d
    induction d with
    | zero =>
      intro m hm r₀ _ _ _ _
      have hge : P.L ≤ m := Nat.le_of_sub_eq_zero hm
      have hfilt : Finset.univ.filter
          (fun r : SampleSeq P.L des => ∀ j : Fin P.L, (j : ℕ) < m → r j = r₀ j) = {r₀} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; funext j; exact h j (lt_of_lt_of_le j.2 hge)
        · rintro rfl _ _; rfl
      rw [hfilt, Finset.sum_singleton]
      have hhist : recHistory P des VA VB ψ r₀ m = recHistory P des VA VB ψ r₀ P.L := by
        have haux : ∀ n : ℕ, P.L ≤ n → recHistory P des VA VB ψ r₀ n = recHistory P des VA VB ψ r₀ P.L := by
          intro n; induction n with
          | zero => intro h0; have : P.L = 0 := Nat.eq_zero_of_le_zero h0; rw [this]
          | succ n ih =>
            intro hn
            by_cases hlt : n < P.L
            · have : n + 1 = P.L := by omega
              rw [this]
            · simp only [recHistory, devHistory, LC.historyWith, hlt, ↓reduceDIte]
              exact ih (Nat.le_of_not_lt hlt)
        exact haux m hge
      rw [hhist]
      have hfin : recFinal P des VA VB ψ r₀ =
          LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ recHistory P des VA VB ψ r₀ P.L := rfl
      rw [hfin, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        liftRE_mul_postOp, liftRE_mul_postOp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        LC.postOp_isometry, Matrix.vecMul_one]
    | succ d ih =>
      intro m hm r₀ he₁ he₂ hs₁ hs₂
      have hlt : m < P.L := by omega
      let j₀ : Fin P.L := ⟨m, hlt⟩
      have hsplit : Finset.univ.filter
          (fun r : SampleSeq P.L des => ∀ j : Fin P.L, (j : ℕ) < m → r j = r₀ j) =
          Finset.univ.biUnion fun x : SampleRec des =>
            Finset.univ.filter (fun r : SampleSeq P.L des =>
              ∀ j : Fin P.L, (j : ℕ) < m + 1 → r j = Function.update r₀ j₀ x j) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro h; refine ⟨r j₀, fun j hj => ?_⟩
          by_cases hjj : j = j₀
          · subst hjj; simp
          · rw [Function.update_of_ne hjj]
            exact h j (lt_of_le_of_ne (Nat.lt_succ_iff.1 hj) fun he => hjj (Fin.ext he))
        · rintro ⟨x, h⟩ j hj
          have hjj : j ≠ j₀ := fun he => by
            have hv : (j : ℕ) = m := by simpa [j₀] using congrArg Fin.val he
            omega
          simpa [Function.update_of_ne hjj] using h j (Nat.lt_succ_of_lt hj)
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (SampleRec des)) fun x =>
          Finset.univ.filter (fun r : SampleSeq P.L des =>
            ∀ j : Fin P.L, (j : ℕ) < m + 1 → r j = Function.update r₀ j₀ x j) := by
        intro x _ y _ hxy
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro r hr1 hr2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
        have h1 := hr1 j₀ (Nat.lt_succ_self m)
        have h2 := hr2 j₀ (Nat.lt_succ_self m)
        simp only [Function.update_self] at h1 h2
        exact hxy (h1.symm.trans h2)
      rw [hsplit, Finset.sum_biUnion hdisj]
      calc ∑ x : SampleRec des,
            ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
              ∀ j : Fin P.L, (j : ℕ) < m + 1 → r j = Function.update r₀ j₀ x j),
              star (liftRE P Z₁ *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
                (liftRE P Z₂ *ᵥ recFinal P des VA VB ψ r)
          = ∑ x : SampleRec des,
              star (liftRunRE P Z₁ *ᵥ recHistory P des VA VB ψ (Function.update r₀ j₀ x) (m + 1)) ⬝ᵥ
                (liftRunRE P Z₂ *ᵥ recHistory P des VA VB ψ (Function.update r₀ j₀ x) (m + 1)) := by
            refine Finset.sum_congr rfl fun x _ =>
              ih (m + 1) (by omega) (Function.update r₀ j₀ x)
                (fun j hj => he₁ j (by omega)) (fun j hj => he₂ j (by omega))
                (fun j hj => hs₁ j (by omega)) (fun j hj => hs₂ j (by omega))
        _ = star (liftRunRE P Z₁ *ᵥ recHistory P des VA VB ψ r₀ m) ⬝ᵥ
              (liftRunRE P Z₂ *ᵥ recHistory P des VA VB ψ r₀ m) := by
            have hhist_eq : ∀ x : SampleRec des,
                recHistory P des VA VB ψ (Function.update r₀ j₀ x) (m + 1) =
                  LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j₀ *ᵥ
                    (envRegOp j₀ (regKraus des x) *ᵥ
                      (LC.slotOp P R VA VB j₀ *ᵥ recHistory P des VA VB ψ r₀ m)) := fun x => by
              have hcong : recHistory P des VA VB ψ (Function.update r₀ j₀ x) m =
                  recHistory P des VA VB ψ r₀ m := by
                refine devHistory_congr P (sampleDevice P.L des) VA VB ψ fun j hj => ?_
                exact Function.update_of_ne (fun he => by
                  have hv : (j : ℕ) = m := by simpa [j₀] using congrArg Fin.val he
                  omega) _ _
              show LC.historyWith P (devSlot P R (sampleDevice P.L des) VA VB (Function.update r₀ j₀ x)) ψ (m + 1) = _
              rw [LC.historyWith, dif_pos hlt]
              change LC.midOp P R _ _ j₀ *ᵥ (devSlot P R (sampleDevice P.L des) VA VB (Function.update r₀ j₀ x) j₀ *ᵥ
                recHistory P des VA VB ψ (Function.update r₀ j₀ x) m) = _
              rw [hcong, devSlot, sampleDevice, Function.update_self, ← Matrix.mulVec_mulVec]
            simp_rw [hhist_eq]
            have hterm : ∀ x : SampleRec des,
                star (liftRunRE P Z₁ *ᵥ (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j₀ *ᵥ
                    (envRegOp j₀ (regKraus des x) *ᵥ
                      (LC.slotOp P R VA VB j₀ *ᵥ recHistory P des VA VB ψ r₀ m)))) ⬝ᵥ
                  (liftRunRE P Z₂ *ᵥ (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j₀ *ᵥ
                    (envRegOp j₀ (regKraus des x) *ᵥ
                      (LC.slotOp P R VA VB j₀ *ᵥ recHistory P des VA VB ψ r₀ m)))) =
                star (LC.slotOp P R VA VB j₀ *ᵥ (liftRunRE P Z₁ *ᵥ recHistory P des VA VB ψ r₀ m)) ⬝ᵥ
                  ((envRegOp j₀ ((regKraus des x)ᴴ * regKraus des x)) *ᵥ
                    (LC.slotOp P R VA VB j₀ *ᵥ (liftRunRE P Z₂ *ᵥ recHistory P des VA VB ψ r₀ m))) :=
              fun x => by
                have hpull : ∀ (Z : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
                    Commute (liftRunRE P Z) (LC.slotOp P R VA VB j₀) →
                    (∀ M, Commute (liftRunRE P Z) (envRegOp j₀ M)) →
                    liftRunRE P Z *ᵥ (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j₀ *ᵥ
                      (envRegOp j₀ (regKraus des x) *ᵥ
                        (LC.slotOp P R VA VB j₀ *ᵥ recHistory P des VA VB ψ r₀ m))) =
                    LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j₀ *ᵥ
                      (envRegOp j₀ (regKraus des x) *ᵥ
                        (LC.slotOp P R VA VB j₀ *ᵥ (liftRunRE P Z *ᵥ recHistory P des VA VB ψ r₀ m))) :=
                  fun Z hZs hZe => by
                    calc liftRunRE P Z *ᵥ (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j₀ *ᵥ
                            (envRegOp j₀ (regKraus des x) *ᵥ
                              (LC.slotOp P R VA VB j₀ *ᵥ recHistory P des VA VB ψ r₀ m)))
                        = (liftRunRE P Z * LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j₀) *ᵥ
                            (envRegOp j₀ (regKraus des x) *ᵥ
                              (LC.slotOp P R VA VB j₀ *ᵥ recHistory P des VA VB ψ r₀ m)) :=
                          Matrix.mulVec_mulVec _ _ _
                      _ = LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j₀ *ᵥ
                            (liftRunRE P Z *ᵥ (envRegOp j₀ (regKraus des x) *ᵥ
                              (LC.slotOp P R VA VB j₀ *ᵥ recHistory P des VA VB ψ r₀ m))) := by
                          rw [(liftRunRE_commute_midOp P Z j₀).eq]
                          exact (Matrix.mulVec_mulVec _ _ _).symm
                      _ = LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j₀ *ᵥ
                            ((liftRunRE P Z * envRegOp j₀ (regKraus des x)) *ᵥ
                              (LC.slotOp P R VA VB j₀ *ᵥ recHistory P des VA VB ψ r₀ m)) :=
                          congrArg _ (Matrix.mulVec_mulVec _ _ _)
                      _ = LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j₀ *ᵥ
                            (envRegOp j₀ (regKraus des x) *ᵥ
                              (liftRunRE P Z *ᵥ (LC.slotOp P R VA VB j₀ *ᵥ recHistory P des VA VB ψ r₀ m))) := by
                          rw [(hZe (regKraus des x)).eq]
                          exact congrArg _ (Matrix.mulVec_mulVec _ _ _).symm
                      _ = LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j₀ *ᵥ
                            (envRegOp j₀ (regKraus des x) *ᵥ
                              ((liftRunRE P Z * LC.slotOp P R VA VB j₀) *ᵥ recHistory P des VA VB ψ r₀ m)) :=
                          congrArg _ (congrArg _ (Matrix.mulVec_mulVec _ _ _))
                      _ = _ := by
                          rw [hZs.eq]
                          exact congrArg _ (congrArg _ (Matrix.mulVec_mulVec _ _ _).symm)
                rw [hpull Z₁ (hs₁ j₀ le_rfl) (he₁ j₀ le_rfl),
                  hpull Z₂ (hs₂ j₀ le_rfl) (he₂ j₀ le_rfl),
                  Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
                  LC.midOp_isometry, Matrix.vecMul_one,
                  Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
                  envRegOp_conjTranspose, ← envRegOp_mul, ← Matrix.dotProduct_mulVec]
            simp_rw [hterm, ← dotProduct_sum, ← Matrix.sum_mulVec, ← envRegOp_sum,
              regKraus_complete, envRegOp_one, Matrix.one_mulVec]
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
              LC.slotOp_adj_mul P VA VB hA hB j₀, ← Matrix.dotProduct_mulVec]
            have hbl : ∀ (Z : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
                Commute (liftRunRE P Z) (LC.slotOp P R VA VB j₀) →
                (∀ M, Commute (liftRunRE P Z) (envRegOp j₀ M)) →
                LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) j₀ *ᵥ
                  (liftRunRE P Z *ᵥ recHistory P des VA VB ψ r₀ m) =
                liftRunRE P Z *ᵥ recHistory P des VA VB ψ r₀ m := fun Z _ hZe => by
              have hbp : LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) j₀ =
                  envRegOp j₀ (Matrix.diagonal fun c => if c = none then 1 else 0) := by
                ext ⟨x', r', e'⟩ ⟨x, r, e⟩
                simp only [LC.blankProj, envRegOp_apply, Matrix.diagonal_apply]
                by_cases he : (x', r', e') = (x, r, e)
                · rcases Prod.mk.inj he with ⟨rfl, hre⟩; rcases Prod.mk.inj hre with ⟨rfl, rfl⟩; simp
                · rw [if_neg he]
                  split_ifs with h1 h2
                  · exfalso; apply he; rcases h1 with ⟨rfl, rfl, hupd⟩
                    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
                    by_cases hi : i = j₀
                    · subst hi; simp [h2]
                    · have := congrFun hupd i; simpa [Function.update_of_ne hi] using this
                  · rfl
                  · rfl
                  · rfl
              rw [hbp, Matrix.mulVec_mulVec, (hZe _).symm.eq, ← Matrix.mulVec_mulVec, ← hbp]
              congr 1; funext ω
              simp only [LC.blankProj, Matrix.mulVec_diagonal]
              by_cases hω : ω.2.2 j₀ = none
              · simp [hω]
              · have hb : recHistory P des VA VB ψ r₀ m ω = 0 :=
                  devHistory_blank P (sampleDevice P.L des) VA VB ψ r₀ (t := m) (j := j₀) le_rfl hω
                simp [hω, hb]
            rw [hbl Z₂ (hs₂ j₀ le_rfl) (he₂ j₀ le_rfl)]
  exact hstep (P.L - m) m rfl r₀ hZ₁_env hZ₂_env hZ₁_slot hZ₂_slot

/-- **Exact `y_t`-orthogonality across unsampled `B` slots** (`sampling.tex` line 422):
for any predictable family `A₀ t r` on `R × Env` supported on slots `≤ t` and commuting with
`flipOrdBOpCfg t`, `slotSignOpCfg t`, and `ordPairOp true 1` at every `B` slot `t`, all cross
terms `t₁ ≠ t₂` vanish upon summing over `r`, and `y_t² = 1` on `o_t`. -/
theorem sum_normSq_B_orth_eq (S : TC.Sectors k D) (des : Design (TC.Dat k))
    (VA : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (θ : LC.Theta2 k)
    (ψ : In × R → ℂ)
    (A₀ : Fin P.L → SampleSeq P.L des → CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    (hdep : ∀ t, P.pattern t = true → Records.DependsBefore t (A₀ t))
    (hsupp : ∀ t r, P.pattern t = true → SuppLERE (t : ℕ) (A₀ t r))
    (hflip : ∀ t r, P.pattern t = true →
      Commute (flipOrdBOpCfg (k := k) (X := Fin D × P.Mem) (R := R) t) (liftRunRE P (A₀ t r)))
    (hsign : ∀ t r, P.pattern t = true →
      Commute (slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := R) t) (liftRunRE P (A₀ t r)))
    (hord : ∀ t r, P.pattern t = true →
      Commute (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp true 1)) (liftRunRE P (A₀ t r))) :
    let rf (r : SampleSeq P.L des) := recFinal P des VA (LC.boxB2 S θ) ψ r
    ∑ r : SampleSeq P.L des, ∑ ω,
        ‖(∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          (2 : ℂ) • ((slotSignOp P R t * ordSideOp P R k t * liftRE P (A₀ t r)) *ᵥ rf r)) ω‖ ^ 2 =
      4 * ∑ r : SampleSeq P.L des,
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(liftRE P (A₀ t r) *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 := by
  dsimp only
  let rf (r : SampleSeq P.L des) := recFinal P des VA (LC.boxB2 S θ) ψ r
  let B₀ (t : Fin P.L) (r : SampleSeq P.L des) : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    envRegOpRE t (ordSignOp k) * envRegOpRE t (ordPairOp true 1) * A₀ t r
  let W (t : Fin P.L) (r : SampleSeq P.L des) :=
    slotSignOp P R t * ordSideOp P R k t * liftRE P (A₀ t r)
  have hW_eq : ∀ t r, P.pattern t = true → W t r = liftRE P (B₀ t r) := fun t r ht => by
    simp only [W, B₀, slotSignOp, slotSignOpCfg, ordSideOp, ht, liftRE_mul, lift_envRegOpRE]
  have hB_supp : ∀ t r, P.pattern t = true → SuppLERE (t : ℕ) (B₀ t r) := fun t r ht =>
    suppLERE_mul (suppLERE_mul (suppLERE_envRegOpRE t _) (suppLERE_envRegOpRE t _)) (hsupp t r ht)
  have hcross : ∀ t₁ t₂ : Fin P.L, P.pattern t₁ = true → P.pattern t₂ = true → t₁ < t₂ →
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t₁ = none ∧ r t₂ = none),
        star (W t₁ r *ᵥ rf r) ⬝ᵥ (W t₂ r *ᵥ rf r) = 0 := by
    intro t₁ t₂ ht₁ ht₂ hlt
    -- Partition by prefix `r₀` on `≤ t₂` (with `r₀ j = none` for `j > t₂`, `r₀ t₁ = none`, `r₀ t₂ = none`).
    let Pset := Finset.univ.filter (fun r₀ : SampleSeq P.L des =>
      r₀ t₁ = none ∧ r₀ t₂ = none ∧ ∀ j : Fin P.L, t₂ < j → r₀ j = none)
    have hpart : Finset.univ.filter (fun r : SampleSeq P.L des => r t₁ = none ∧ r t₂ = none) =
        Pset.biUnion fun r₀ => Finset.univ.filter (fun r : SampleSeq P.L des =>
          ∀ j : Fin P.L, (j : ℕ) < (t₂ : ℕ) + 1 → r j = r₀ j) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Pset]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨fun j => if (j : ℕ) < (t₂ : ℕ) + 1 then r j else none,
          ⟨by simp [Nat.lt_succ_of_lt hlt, h1], by simp [h2],
            fun j hj => by dsimp only; rw [if_neg (by omega)]⟩,
          fun j hj => by simp [hj]⟩
      · rintro ⟨r₀, ⟨h1, h2, _⟩, h⟩
        exact ⟨(h t₁ (Nat.lt_succ_of_lt hlt)).trans h1, (h t₂ (Nat.lt_succ_self _)).trans h2⟩
    have hdisj : Set.PairwiseDisjoint (Pset : Set (SampleSeq P.L des)) fun r₀ =>
        Finset.univ.filter (fun r : SampleSeq P.L des =>
          ∀ j : Fin P.L, (j : ℕ) < (t₂ : ℕ) + 1 → r j = r₀ j) := by
      intro r₁ hr₁ r₂ hr₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro r hr1 hr2
      simp only [Finset.mem_coe, Pset, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂ hr1 hr2
      apply hne; funext j
      by_cases hj : (j : ℕ) < (t₂ : ℕ) + 1
      · exact (hr1 j hj).symm.trans (hr2 j hj)
      · have hgt : t₂ < j := by omega
        exact (hr₁.2.2 j hgt).trans (hr₂.2.2 j hgt).symm
    rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_eq_zero fun r₀ hr₀ => ?_
    simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and] at hr₀
    have hcongr_sum : ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
          ∀ j : Fin P.L, (j : ℕ) < (t₂ : ℕ) + 1 → r j = r₀ j),
        star (W t₁ r *ᵥ rf r) ⬝ᵥ (W t₂ r *ᵥ rf r) =
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
          ∀ j : Fin P.L, (j : ℕ) < (t₂ : ℕ) + 1 → r j = r₀ j),
        star (liftRE P (B₀ t₁ r₀) *ᵥ rf r) ⬝ᵥ (liftRE P (B₀ t₂ r₀) *ᵥ rf r) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [hW_eq t₁ r ht₁, hW_eq t₂ r ht₂]
      have h1 : A₀ t₁ r = A₀ t₁ r₀ := hdep t₁ ht₁ r r₀ fun j hj => hr j (by omega)
      have h2 : A₀ t₂ r = A₀ t₂ r₀ := hdep t₂ ht₂ r r₀ fun j hj => hr j (by omega)
      simp only [B₀, h1, h2]
    rw [hcongr_sum]
    have htail := sum_inner_post_tail P des VA (LC.boxB2 S θ) hA (LC.boxB2_iso S θ) ψ
      ((t₂ : ℕ) + 1) r₀ (B₀ t₁ r₀) (B₀ t₂ r₀)
      (fun j hj M => suppLERE_commute_envRegOp_gt P hj (suppLERE_mono (by omega) (hB_supp t₁ r₀ ht₁)) M)
      (fun j hj M => suppLERE_commute_envRegOp_gt P hj (hB_supp t₂ r₀ ht₂) M)
      (fun j hj => suppLERE_commute_slotOp_gt P VA (LC.boxB2 S θ) hj (suppLERE_mono (by omega) (hB_supp t₁ r₀ ht₁)))
      (fun j hj => suppLERE_commute_slotOp_gt P VA (LC.boxB2 S θ) hj (hB_supp t₂ r₀ ht₂))
    rw [htail]
    have hhist_step : recHistory P des VA (LC.boxB2 S θ) ψ r₀ ((t₂ : ℕ) + 1) =
        LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) t₂ *ᵥ
          (envRegOp t₂ (regKraus des none) *ᵥ
            (LC.slotOp P R VA (LC.boxB2 S θ) t₂ *ᵥ recHistory P des VA (LC.boxB2 S θ) ψ r₀ t₂)) := by
      show LC.historyWith P (devSlot P R (sampleDevice P.L des) VA (LC.boxB2 S θ) r₀) ψ ((t₂ : ℕ) + 1) = _
      rw [LC.historyWith, dif_pos t₂.2]
      change LC.midOp P R _ _ t₂ *ᵥ (devSlot P R (sampleDevice P.L des) VA (LC.boxB2 S θ) r₀ t₂ *ᵥ
        recHistory P des VA (LC.boxB2 S θ) ψ r₀ t₂) = _
      rw [devSlot, sampleDevice, hr₀.2.1]; dsimp only
      rw [← Matrix.mulVec_mulVec]
    rw [hhist_step]
    have hB1_s := suppLERE_mono (by omega : (t₁ : ℕ) ≤ (t₂ : ℕ) - 1) (hB_supp t₁ r₀ ht₁)
    have hB1_env := suppLERE_commute_envRegOp_gt P (j := t₂) (by omega) (hB_supp t₁ r₀ ht₁)
    have hB1_slot := suppLERE_commute_slotOp_gt P VA (LC.boxB2 S θ) (j := t₂) (by omega) (hB_supp t₁ r₀ ht₁)
    have hmid_c1 := liftRunRE_commute_midOp P (B₀ t₁ r₀) t₂
    have hmid_c2 := liftRunRE_commute_midOp P (B₀ t₂ r₀) t₂
    have hpull_mid : ∀ (Z : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
        liftRunRE P Z *ᵥ (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) t₂ *ᵥ
          (envRegOp t₂ (regKraus des none) *ᵥ
            (LC.slotOp P R VA (LC.boxB2 S θ) t₂ *ᵥ recHistory P des VA (LC.boxB2 S θ) ψ r₀ t₂))) =
        LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) t₂ *ᵥ
          (liftRunRE P Z *ᵥ (envRegOp t₂ (regKraus des none) *ᵥ
            (LC.slotOp P R VA (LC.boxB2 S θ) t₂ *ᵥ recHistory P des VA (LC.boxB2 S θ) ψ r₀ t₂))) :=
      fun Z => by
        rw [Matrix.mulVec_mulVec, (liftRunRE_commute_midOp P Z t₂).eq]
        exact (Matrix.mulVec_mulVec _ _ _).symm
    rw [hpull_mid (B₀ t₁ r₀), hpull_mid (B₀ t₂ r₀),
      Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      LC.midOp_isometry, Matrix.vecMul_one]
    have hpull_1 : liftRunRE P (B₀ t₁ r₀) *ᵥ (envRegOp t₂ (regKraus des none) *ᵥ
          (LC.slotOp P R VA (LC.boxB2 S θ) t₂ *ᵥ recHistory P des VA (LC.boxB2 S θ) ψ r₀ t₂)) =
        envRegOp t₂ (regKraus des none) *ᵥ (LC.slotOp P R VA (LC.boxB2 S θ) t₂ *ᵥ
          (liftRunRE P (B₀ t₁ r₀) *ᵥ recHistory P des VA (LC.boxB2 S θ) ψ r₀ t₂)) := by
      calc liftRunRE P (B₀ t₁ r₀) *ᵥ (envRegOp t₂ (regKraus des none) *ᵥ
              (LC.slotOp P R VA (LC.boxB2 S θ) t₂ *ᵥ recHistory P des VA (LC.boxB2 S θ) ψ r₀ t₂))
          = (liftRunRE P (B₀ t₁ r₀) * envRegOp t₂ (regKraus des none)) *ᵥ
              (LC.slotOp P R VA (LC.boxB2 S θ) t₂ *ᵥ recHistory P des VA (LC.boxB2 S θ) ψ r₀ t₂) :=
            Matrix.mulVec_mulVec _ _ _
        _ = envRegOp t₂ (regKraus des none) *ᵥ
              (liftRunRE P (B₀ t₁ r₀) *ᵥ
                (LC.slotOp P R VA (LC.boxB2 S θ) t₂ *ᵥ recHistory P des VA (LC.boxB2 S θ) ψ r₀ t₂)) := by
            rw [(hB1_env (regKraus des none)).eq]; exact (Matrix.mulVec_mulVec _ _ _).symm
        _ = envRegOp t₂ (regKraus des none) *ᵥ
              ((liftRunRE P (B₀ t₁ r₀) * LC.slotOp P R VA (LC.boxB2 S θ) t₂) *ᵥ
                recHistory P des VA (LC.boxB2 S θ) ψ r₀ t₂) :=
            congrArg _ (Matrix.mulVec_mulVec _ _ _)
        _ = _ := by
            rw [hB1_slot.eq]; exact congrArg _ (Matrix.mulVec_mulVec _ _ _).symm
    rw [hpull_1]
    have hh1 : ∀ ω, ω.2.2 t₂ ≠ none →
        (liftRunRE P (B₀ t₁ r₀) *ᵥ recHistory P des VA (LC.boxB2 S θ) ψ r₀ t₂) ω = 0 := by
      intro ⟨x, r, e⟩ hne
      simp only [Matrix.mulVec, dotProduct, liftRunRE_apply]
      refine Finset.sum_eq_zero fun ⟨x', r', e'⟩ _ => ?_
      split_ifs with hx
      · rw [hB_supp t₁ r₀ ht₁ r r' e e']
        split_ifs with hgt
        · have he' : e' t₂ = e t₂ := (hgt t₂ (by omega)).symm
          rw [recHistory_blank P des VA (LC.boxB2 S θ) ψ r₀ t₂ (x', r', e')
            (by dsimp only; rwa [he']), mul_zero]
        · simp
      · simp
    have hh2 : ∀ ω, ω.2.2 t₂ ≠ none → recHistory P des VA (LC.boxB2 S θ) ψ r₀ t₂ ω = 0 :=
      recHistory_blank P des VA (LC.boxB2 S θ) ψ r₀ t₂
    have hB2_eq : liftRunRE P (B₀ t₂ r₀) =
        slotSignOpCfg t₂ * envRegOp t₂ (ordPairOp true 1) * liftRunRE P (A₀ t₂ r₀) := by
      simp only [B₀, slotSignOpCfg, liftRunRE_mul, liftRun_envRegOpRE]
    rw [hB2_eq]
    exact B_sign_cancel_slot P S des VA θ ht₂ (A₀ t₂ r₀) (hflip t₂ r₀ ht₂) (hsign t₂ r₀ ht₂) hh1 hh2
  by_cases hne_run : Nonempty (Fin D × P.Mem)
  swap
  · have hrf0 : ∀ r, recFinal P des VA (LC.boxB2 S θ) ψ r = 0 := fun r => by
      funext ω
      show (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ recHistory P des VA (LC.boxB2 S θ) ψ r P.L) ω = 0
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun ω' _ => (hne_run ⟨ω'.1⟩).elim
    simp only [rf, hrf0, Matrix.mulVec_zero, smul_zero, Finset.sum_const_zero,
      Pi.zero_apply, norm_zero, zero_pow two_ne_zero, mul_zero]
  have hdiag : ∀ r t, P.pattern t = true →
      ∑ ω, ‖(W t r *ᵥ rf r) ω‖ ^ 2 =
        ∑ ω, ‖(liftRE P (A₀ t r) *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 := fun r t ht => by
    have hsq : ∀ v : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ,
        ∑ ω, ‖v ω‖ ^ 2 = (star v ⬝ᵥ v).re := fun v => by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsq, hsq]; congr 1
    have hord_re : Commute (ordSideOp P R k t) (liftRE P (A₀ t r)) := by
      have h := hord t r ht
      show envRegOp t (ordPairOp (P.pattern t) 1) * liftRE P (A₀ t r) =
        liftRE P (A₀ t r) * envRegOp t (ordPairOp (P.pattern t) 1)
      rw [ht, ← lift_envRegOpRE, ← liftRE_mul, ← liftRE_mul]
      congr 1
      have h' : liftRunRE P (envRegOpRE t (ordPairOp true 1) * A₀ t r) =
          liftRunRE P (A₀ t r * envRegOpRE t (ordPairOp true 1)) := by
        rw [liftRunRE_mul, liftRunRE_mul, liftRun_envRegOpRE, h.eq]
      obtain ⟨x₀⟩ := hne_run
      ext a b; simpa [liftRunRE_apply] using congrFun (congrFun h' (x₀, a)) (x₀, b)
    rw [show W t r *ᵥ rf r = (slotSignOp P R t * ordSideOp P R k t) *ᵥ (liftRE P (A₀ t r) *ᵥ rf r) by
        rw [Matrix.mulVec_mulVec]]
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    have hproj : (slotSignOp P R t * ordSideOp P R k t)ᴴ * (slotSignOp P R t * ordSideOp P R k t) =
        ordSideOp P R k t := by
      simp only [slotSignOp, slotSignOpCfg, ordSideOp, ht, ← envRegOp_mul, envRegOp_conjTranspose]
      congr 1
      rw [Matrix.conjTranspose_mul, (ordPairOp_one_isHermitian true).eq, (ordSignOp_isHermitian k).eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc (ordSignOp k), ordSignOp_mul_self]
      have habs : ordPairOp (k := k) true 1 * ordProj k = ordPairOp true 1 := by
        ext c₁ c₂
        simp only [Matrix.mul_apply, ordProj, Matrix.diagonal_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ordPairOp_apply]
        cases ordPart c₁ with
        | none => simp
        | some p₁ =>
          cases ordPart c₂ with
          | none => simp
          | some p₂ => simp
      rw [← Matrix.mul_assoc, habs, ordPairOp_one_mul]
    rw [hproj, ← ordSideOp_mul_self P R k t, ← Matrix.dotProduct_mulVec]
    calc star (liftRE P (A₀ t r) *ᵥ rf r) ⬝ᵥ
          ((ordSideOp P R k t * ordSideOp P R k t) *ᵥ (liftRE P (A₀ t r) *ᵥ rf r))
        = star (liftRE P (A₀ t r) *ᵥ rf r) ⬝ᵥ
          ((ordSideOp P R k t)ᴴ *ᵥ (ordSideOp P R k t *ᵥ (liftRE P (A₀ t r) *ᵥ rf r))) := by
            rw [(ordSideOp_isHermitian P R k t).eq, ← Matrix.mulVec_mulVec]
      _ = star (ordSideOp P R k t *ᵥ (liftRE P (A₀ t r) *ᵥ rf r)) ⬝ᵥ
          (ordSideOp P R k t *ᵥ (liftRE P (A₀ t r) *ᵥ rf r)) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      _ = _ := by
            have hc : ordSideOp P R k t *ᵥ (liftRE P (A₀ t r) *ᵥ rf r) =
                liftRE P (A₀ t r) *ᵥ (ordSideOp P R k t *ᵥ rf r) := by
              rw [Matrix.mulVec_mulVec, hord_re.eq, ← Matrix.mulVec_mulVec]
            rw [hc, ordSideOp_mul_self]
  -- Expand the square over `t₁, t₂`.
  have hexp : ∀ r : SampleSeq P.L des,
      ∑ ω, ‖(∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          (2 : ℂ) • (W t r *ᵥ rf r)) ω‖ ^ 2 =
      4 * (∑ t₁ ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ t₂ ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
              star (W t₁ r *ᵥ rf r) ⬝ᵥ (W t₂ r *ᵥ rf r)).re := fun r => by
    have hsq : ∀ v : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ,
        ∑ ω, ‖v ω‖ ^ 2 = (star v ⬝ᵥ v).re := fun v => by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsq]
    set s := Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none)
    have h1 : star (∑ t ∈ s, (2 : ℂ) • (W t r *ᵥ rf r)) ⬝ᵥ (∑ t ∈ s, (2 : ℂ) • (W t r *ᵥ rf r)) =
        (4 : ℂ) * ∑ t₁ ∈ s, ∑ t₂ ∈ s, star (W t₁ r *ᵥ rf r) ⬝ᵥ (W t₂ r *ᵥ rf r) := by
      simp only [star_sum, star_smul, Complex.star_def, map_ofNat, sum_dotProduct,
        dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
      ring
    rw [h1, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  rw [Finset.sum_congr rfl fun r _ => hexp r, ← Finset.mul_sum, ← Complex.re_sum]
  congr 1
  have hswap : ∑ r : SampleSeq P.L des,
      ∑ t₁ ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ t₂ ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          star (W t₁ r *ᵥ rf r) ⬝ᵥ (W t₂ r *ᵥ rf r) =
      ∑ t₁ ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
        ∑ t₂ ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
          ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t₁ = none ∧ r t₂ = none),
            star (W t₁ r *ᵥ rf r) ⬝ᵥ (W t₂ r *ᵥ rf r) := by
    let g (t₁ t₂ : Fin P.L) (r : SampleSeq P.L des) : ℂ := star (W t₁ r *ᵥ rf r) ⬝ᵥ (W t₂ r *ᵥ rf r)
    change ∑ r, ∑ t₁ ∈ Finset.univ.filter (fun t => P.pattern t = true ∧ r t = none),
        ∑ t₂ ∈ Finset.univ.filter (fun t => P.pattern t = true ∧ r t = none), g t₁ t₂ r =
      ∑ t₁ ∈ Finset.univ.filter (fun t => P.pattern t = true),
        ∑ t₂ ∈ Finset.univ.filter (fun t => P.pattern t = true),
          ∑ r ∈ Finset.univ.filter (fun r => r t₁ = none ∧ r t₂ = none), g t₁ t₂ r
    simp_rw [Finset.sum_filter]
    have h1 : ∀ r, ∑ t₁, (if P.pattern t₁ = true ∧ r t₁ = none then
          ∑ t₂, (if P.pattern t₂ = true ∧ r t₂ = none then g t₁ t₂ r else 0) else 0) =
        ∑ t₁, ∑ t₂, if P.pattern t₁ = true ∧ P.pattern t₂ = true ∧ r t₁ = none ∧ r t₂ = none
          then g t₁ t₂ r else 0 := fun r => Finset.sum_congr rfl fun t₁ _ => by
      by_cases ht₁ : P.pattern t₁ = true ∧ r t₁ = none
      · rw [if_pos ht₁]; refine Finset.sum_congr rfl fun t₂ _ => ?_
        by_cases ht₂ : P.pattern t₂ = true ∧ r t₂ = none
        · rw [if_pos ht₂, if_pos ⟨ht₁.1, ht₂.1, ht₁.2, ht₂.2⟩]
        · rw [if_neg ht₂, if_neg fun h => ht₂ ⟨h.2.1, h.2.2.2⟩]
      · rw [if_neg ht₁]; symm; exact Finset.sum_eq_zero fun t₂ _ => if_neg fun h => ht₁ ⟨h.1, h.2.2.1⟩
    have h2 : ∑ t₁, ∑ t₂, ∑ r,
          (if P.pattern t₁ = true ∧ P.pattern t₂ = true ∧ r t₁ = none ∧ r t₂ = none
           then g t₁ t₂ r else 0) =
        ∑ t₁, (if P.pattern t₁ = true then
          ∑ t₂, (if P.pattern t₂ = true then
            ∑ r, (if r t₁ = none ∧ r t₂ = none then g t₁ t₂ r else 0) else 0) else 0) :=
      Finset.sum_congr rfl fun t₁ _ => by
        by_cases ht₁ : P.pattern t₁ = true
        · rw [if_pos ht₁]; refine Finset.sum_congr rfl fun t₂ _ => ?_
          by_cases ht₂ : P.pattern t₂ = true
          · rw [if_pos ht₂]; exact Finset.sum_congr rfl fun r _ => by simp [ht₁, ht₂]
          · rw [if_neg ht₂]; exact Finset.sum_eq_zero fun r _ => by simp [ht₂]
        · rw [if_neg ht₁]; exact Finset.sum_eq_zero fun t₂ _ => Finset.sum_eq_zero fun r _ => by simp [ht₁]
    rw [Finset.sum_congr rfl fun r _ => h1 r, Finset.sum_comm,
      Finset.sum_congr rfl fun t₁ _ => Finset.sum_comm, h2]
  rw [hswap]
  have hoff : ∑ t₁ ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
      ∑ t₂ ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t₁ = none ∧ r t₂ = none),
          star (W t₁ r *ᵥ rf r) ⬝ᵥ (W t₂ r *ᵥ rf r) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t = none),
          star (W t r *ᵥ rf r) ⬝ᵥ (W t r *ᵥ rf r) := by
    refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁
    rw [Finset.sum_eq_single t₁]
    · simp
    · intro t₂ ht₂ hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hcross t₂ t₁ ht₂ ht₁ hlt
        have hconj := congrArg star this
        simp only [star_sum, star_zero] at hconj
        rw [← hconj]
        refine Finset.sum_congr (by ext r; simp [and_comm]) fun r _ => ?_
        dsimp only [dotProduct]
        rw [star_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Pi.star_apply, Pi.star_apply, star_mul', star_star, mul_comm]
      · exact hcross t₁ t₂ ht₁ ht₂ hgt
    · intro h; exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ t₁, ht₁⟩)).elim
  rw [hoff, Complex.re_sum]
  have hRHS_swap : ∑ r : SampleSeq P.L des,
      ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ ω, ‖(liftRE P (A₀ t r) *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 =
      ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t = none),
          ∑ ω, ‖(liftRE P (A₀ t r) *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht <;> simp [ht]
  rw [hRHS_swap]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← hdiag r t ht]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

end CancelAndOrth

end BSignOrth

/-! ### Regime-2 transferred weights at box `B` (`unequal.tex`, `LAppPermSpan`, `LAppCalibration`) -/

section TransferredB

private theorem bellAt_self_eq_op1_aux {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) (a : TC.Addr L) :
    ℛ.bellAt a a = ℛ.op1 a (Matrix.of fun _ _ => ((2 : ℂ) ^ k)⁻¹) := by
  ext ω ω'
  have hl : (ℛ.lens a).Lawful := ℛ.lawful a
  rcases hg : (ℛ.lens a).get ω with _ | u <;> rcases hg' : (ℛ.lens a).get ω' with _ | v
  · simp [TC.Regs.bellAt, TC.Regs.op2_apply, TC.Regs.op1_apply, TC.Lens.link, TC.Lens.pair, hg, hg']
  · simp [TC.Regs.bellAt, TC.Regs.op2_apply, TC.Regs.op1_apply, TC.Lens.link, TC.Lens.pair, hg, hg']
  · simp [TC.Regs.bellAt, TC.Regs.op2_apply, TC.Regs.op1_apply, TC.Lens.link, TC.Lens.pair, hg, hg']
  · simp only [TC.Regs.bellAt, TC.Regs.op2_apply, TC.Regs.op1_apply, TC.Lens.link, TC.Lens.pair,
      hg, hg', Option.bind_some, Option.map_some, Option.isSome_some, and_self, ↓reduceIte,
      hl.set_set, Option.elim_some, LC.bellProj_apply, Matrix.of_apply]
    split_ifs with hs
    · simp [Fintype.card_fun, Fintype.card_fin]
    · rfl

private theorem commute_bellAt_of_commute_op1 {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {a b : TC.Addr L} {E : Matrix Ω Ω ℂ}
    (ha : ∀ A : CMatrix (TC.Dat k), Commute E (ℛ.op1 a A))
    (hb : ∀ A : CMatrix (TC.Dat k), Commute E (ℛ.op1 b A)) :
    Commute E (ℛ.bellAt a b) := by
  by_cases hab : a = b
  · subst hab; rw [bellAt_self_eq_op1_aux]; exact ha _
  · rw [ℛ.bellAt_eq_sum_pauli hab]
    exact (Commute.sum_right Finset.univ _ _ fun Q _ =>
      (ha _).mul_right (hb _)).smul_right _

private theorem commute_avAt_of_commute {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {Y : TC.Addr L} {E X : Matrix Ω Ω ℂ}
    (hEY : ∀ A : CMatrix (TC.Dat k), Commute E (ℛ.op1 Y A)) (hEX : Commute E X) :
    Commute E (ℛ.avAt Y X) := by
  rw [ℛ.avAt_apply]
  refine ((Commute.sum_right Finset.univ _ _ fun v _ =>
    Commute.sum_right Finset.univ _ _ fun w _ =>
      ((hEY _).mul_right hEX).mul_right (hEY _)).smul_right _).add_right ?_
  have hQ : Commute E (1 - ℛ.op1 Y 1) := (Commute.one_right E).sub_right (hEY 1)
  exact (hQ.mul_right hEX).mul_right hQ

private theorem commute_ptAt_of_commute {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {Y : TC.Addr L} {E X : Matrix Ω Ω ℂ}
    (hEY : ∀ A : CMatrix (TC.Dat k), Commute E (ℛ.op1 Y A)) (hEX : Commute E X) :
    Commute E (ℛ.ptAt Y X) := by
  rw [ℛ.ptAt_apply]
  refine (Commute.sum_right Finset.univ _ _ fun v _ =>
    Commute.sum_right Finset.univ _ _ fun w _ =>
      ((hEY _).mul_right hEX).mul_right (hEY _)).add_right ?_
  have hQ : Commute E (1 - ℛ.op1 Y 1) := (Commute.one_right E).sub_right (hEY 1)
  exact (hQ.mul_right hEX).mul_right hQ

/-- General commutation transfer from `op1` generators to `transferWeight`, `transNormalizer`,
`transU`, and `transJ`. -/
theorem commute_trans_of_commute_op1 {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {D Y : TC.Addr L} {P : Finset (TC.Addr L)} {E : Matrix Ω Ω ℂ}
    (hEY : ∀ A : CMatrix (TC.Dat k), Commute E (ℛ.op1 Y A))
    (hEP : ∀ j ∈ P, ∀ A : CMatrix (TC.Dat k), Commute E (ℛ.op1 j A)) (θ : ℝ) :
    Commute E (transferWeight ℛ Y P θ) ∧
      Commute E (transNormalizer ℛ Y P θ) ∧
      (∀ M : CMatrix (TC.Dat k), Commute E (transU ℛ Y P θ M)) ∧
      ((∀ A : CMatrix (TC.Dat k), Commute E (ℛ.op1 D A)) →
        Commute E (transJ ℛ D Y P θ)) := by
  have hS : Commute E (Ssum ℛ Y P) :=
    Commute.sum_right P _ _ fun j hj => commute_bellAt_of_commute_op1 ℛ hEY (hEP j hj)
  have hK : Commute E (bellResolvent ℛ Y P θ) :=
    commute_nonsing_inv ((Commute.one_right E).add_right (hS.smul_right _))
  have hC : Commute E (transferWeight ℛ Y P θ) := commute_ptAt_of_commute ℛ hEY hK
  have hD : Commute E (transDenom ℛ Y P θ) := by
    unfold transDenom
    exact ((commute_avAt_of_commute ℛ hEY hC).pow_right 2).sub_right
      ((commute_avAt_of_commute ℛ hEY (hC.pow_right 2)).smul_right _)
  have hc : Commute E (transNormalizer ℛ Y P θ) :=
    (commute_nonsing_inv hD).smul_right _
  refine ⟨hC, hc, fun M => ?_, fun hED => ?_⟩
  · unfold transU
    exact hc.mul_right ((hC.mul_right (hEY M)).mul_right hC)
  · unfold transJ
    have hB := (commute_bellAt_of_commute_op1 ℛ hED hEY).sub_right
      ((Commute.one_right E).smul_right (4 ^ k : ℂ)⁻¹)
    exact hc.mul_right ((hC.mul_right hB).mul_right hC)

/-- Operator-norm bound `‖transJ ℛ D Y P θ‖ ≤ 8` for `0 ≤ θ ≤ 1`, `2 ≤ k`, `θ |P| ≤ 4^k / 8`. -/
theorem norm_transJ_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {D Y : TC.Addr L} {P : Finset (TC.Addr L)} {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hk : 2 ≤ k) (hY : Y ∉ P) (hD : D ∉ P) (hDY : D ≠ Y)
    (hP : θ * P.card ≤ 4 ^ k / 8) :
    ‖transJ ℛ D Y P θ‖ ≤ 8 := by
  have hc_bd := transNormalizer_bounds ℛ hθ hθ1 hk hY hP
  have hC_bd := transfer_bounds ℛ hθ hY
  have hc_norm : ‖transNormalizer ℛ Y P θ‖ ≤ 2 := by
    calc ‖transNormalizer ℛ Y P θ‖
        ≤ ‖((2 : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ)‖ :=
          TC.norm_le_norm_of_nonneg_of_le hc_bd.1 hc_bd.2
      _ = 2 * ‖(1 : Matrix Ω Ω ℂ)‖ := by rw [norm_smul, Complex.norm_of_nonneg (by norm_num)]
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left TC.norm_one_le (by norm_num)
      _ = 2 := by ring
  have hC_norm : ‖transferWeight ℛ Y P θ‖ ≤ 2 := by
    have h1θ : 0 ≤ 1 + θ := by linarith
    calc ‖transferWeight ℛ Y P θ‖
        ≤ ‖((1 + θ : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ)‖ :=
          TC.norm_le_norm_of_nonneg_of_le hC_bd.1 hC_bd.2
      _ = (1 + θ) * ‖(1 : Matrix Ω Ω ℂ)‖ := by rw [norm_smul, Complex.norm_of_nonneg h1θ]
      _ ≤ (1 + θ) * 1 := mul_le_mul_of_nonneg_left TC.norm_one_le h1θ
      _ ≤ 2 := by linarith
  have hB_norm : ‖ℛ.bellAt D Y - (4 ^ k : ℂ)⁻¹ • (1 : Matrix Ω Ω ℂ)‖ ≤ 1 := by
    set B := ℛ.bellAt D Y
    set N : ℝ := (4 : ℝ) ^ k
    have hN_ge : 1 ≤ N := one_le_pow₀ (by norm_num)
    have hN_pos : 0 < N := by positivity
    have hB_herm : B.IsHermitian := ℛ.bellAt_isHermitian hDY
    have hB_sq : B * B = B := ℛ.bellAt_mul_self hDY
    have hB_psd : B.PosSemidef := bellAt_posSemidef ℛ hDY
    have hcoe : (4 ^ k : ℂ)⁻¹ = ((N⁻¹ : ℝ) : ℂ) := by
      dsimp only [N]; rw [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
    have hsq_le : (B - (4 ^ k : ℂ)⁻¹ • (1 : Matrix Ω Ω ℂ))ᴴ *
        (B - (4 ^ k : ℂ)⁻¹ • (1 : Matrix Ω Ω ℂ)) ≤ ((1 : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) := by
      have hH : (B - (4 ^ k : ℂ)⁻¹ • (1 : Matrix Ω Ω ℂ))ᴴ =
          B - (4 ^ k : ℂ)⁻¹ • (1 : Matrix Ω Ω ℂ) := by
        rw [Matrix.conjTranspose_sub, hB_herm.eq, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, hcoe, Complex.star_def, Complex.conj_ofReal]
      rw [hH, hcoe]
      have hcalc : (B - ((N⁻¹ : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ)) *
          (B - ((N⁻¹ : ℝ) : ℂ) • 1) =
          (((1 - 2 * N⁻¹ : ℝ) : ℂ) • B) + (((N⁻¹ ^ 2 : ℝ) : ℂ) • 1) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, hB_sq, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul,
          show ((N⁻¹ : ℝ) : ℂ) * ((N⁻¹ : ℝ) : ℂ) = ((N⁻¹ ^ 2 : ℝ) : ℂ) by push_cast; ring,
          show ((1 - 2 * N⁻¹ : ℝ) : ℂ) • B =
            B - ((N⁻¹ : ℝ) : ℂ) • B - ((N⁻¹ : ℝ) : ℂ) • B by
            push_cast; rw [sub_smul, one_smul, two_mul, add_smul, sub_add_eq_sub_sub]]
        abel
      rw [hcalc]
      have hNinv_le : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN_ge
      have hN16 : (16 : ℝ) ≤ N := calc (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
        _ ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      have hcoeff_nn : 0 ≤ 1 - 2 * N⁻¹ := by
        have : N⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num : (0 : ℝ) < 16) hN16
        linarith
      have hB_le_1 : B ≤ (1 : Matrix Ω Ω ℂ) := by
        rw [Matrix.le_iff]
        have := Matrix.posSemidef_conjTranspose_mul_self (1 - B)
        have heq : (1 - B)ᴴ * (1 - B) = 1 - B := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hB_herm.eq,
            Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hB_sq]
          simp [Matrix.one_mul]
        rwa [heq] at this
      calc (((1 - 2 * N⁻¹ : ℝ) : ℂ) • B) + (((N⁻¹ ^ 2 : ℝ) : ℂ) • 1)
          ≤ (((1 - 2 * N⁻¹ : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ)) + (((N⁻¹ ^ 2 : ℝ) : ℂ) • 1) :=
            add_le_add (by
              rw [Matrix.le_iff, ← smul_sub]
              exact (Matrix.le_iff.1 hB_le_1).smul (Complex.zero_le_real.2 hcoeff_nn)) le_rfl
        _ = (((1 - N⁻¹) ^ 2 : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) := by
            rw [← add_smul, ← Complex.ofReal_add]
            exact congrArg (fun r : ℝ => (r : ℂ) • (1 : Matrix Ω Ω ℂ)) (by ring)
        _ ≤ ((1 : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) := by
            rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
            exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by nlinarith [inv_nonneg.2 hN_pos.le]))
    have hsq_le' : (B - (4 ^ k : ℂ)⁻¹ • (1 : Matrix Ω Ω ℂ))ᴴ *
        (B - (4 ^ k : ℂ)⁻¹ • (1 : Matrix Ω Ω ℂ)) ≤ (((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) := by
      rwa [one_pow]
    have := TC.norm_le_of_gram (c := 1) zero_le_one hsq_le'
    exact this
  unfold transJ
  calc ‖transNormalizer ℛ Y P θ *
        (transferWeight ℛ Y P θ * (ℛ.bellAt D Y - (4 ^ k : ℂ)⁻¹ • 1) * transferWeight ℛ Y P θ)‖
      ≤ ‖transNormalizer ℛ Y P θ‖ *
        ‖transferWeight ℛ Y P θ * (ℛ.bellAt D Y - (4 ^ k : ℂ)⁻¹ • 1) * transferWeight ℛ Y P θ‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ ‖transNormalizer ℛ Y P θ‖ *
        (‖transferWeight ℛ Y P θ * (ℛ.bellAt D Y - (4 ^ k : ℂ)⁻¹ • 1)‖ *
          ‖transferWeight ℛ Y P θ‖) :=
        mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ‖transNormalizer ℛ Y P θ‖ *
        ((‖transferWeight ℛ Y P θ‖ * ‖ℛ.bellAt D Y - (4 ^ k : ℂ)⁻¹ • 1‖) *
          ‖transferWeight ℛ Y P θ‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ 2 * ((2 * 1) * 2) := by
        gcongr
    _ = 8 := by norm_num

private theorem norm_op2_one_le_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {D Y : TC.Addr L} (hDY : D ≠ Y) :
    ‖ℛ.op2 D Y 1‖ ≤ 1 := by
  have hH : (ℛ.op2 D Y 1)ᴴ = ℛ.op2 D Y 1 := (ℛ.op2_isHermitian hDY Matrix.isHermitian_one).eq
  have hP : ℛ.op2 D Y 1 * ℛ.op2 D Y 1 = ℛ.op2 D Y 1 := by rw [← ℛ.op2_mul hDY, Matrix.mul_one]
  have hle : (ℛ.op2 D Y 1)ᴴ * ℛ.op2 D Y 1 ≤ (((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) := by
    rw [one_pow, Complex.ofReal_one, one_smul, hH, hP, Matrix.le_iff]
    have h := Matrix.posSemidef_conjTranspose_mul_self (1 - ℛ.op2 D Y 1)
    have heq : (1 - ℛ.op2 D Y 1)ᴴ * (1 - ℛ.op2 D Y 1) = 1 - ℛ.op2 D Y 1 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, hP, sub_self, sub_zero]
    rwa [heq] at h
  exact TC.norm_le_of_gram (c := 1) zero_le_one hle

/-- Operator-norm bound `‖transJ ℛ D Y P θ * ℛ.op2 D Y 1‖ ≤ 8`. -/
theorem norm_transJ_mul_op2_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {D Y : TC.Addr L} {P : Finset (TC.Addr L)} {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hk : 2 ≤ k) (hY : Y ∉ P) (hD : D ∉ P) (hDY : D ≠ Y)
    (hP : θ * P.card ≤ 4 ^ k / 8) :
    ‖transJ ℛ D Y P θ * ℛ.op2 D Y 1‖ ≤ 8 := by
  calc ‖transJ ℛ D Y P θ * ℛ.op2 D Y 1‖
      ≤ ‖transJ ℛ D Y P θ‖ * ‖ℛ.op2 D Y 1‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 8 * 1 := mul_le_mul (norm_transJ_le ℛ hθ hθ1 hk hY hD hDY hP)
        (norm_op2_one_le_one ℛ hDY) (norm_nonneg _) (by norm_num)
    _ = 8 := by ring

theorem transJ_mul_op2_isHermitian {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {D Y : TC.Addr L} {P : Finset (TC.Addr L)}
    (hY : Y ∉ P) (hD : D ∉ P) (hDY : D ≠ Y) (θ : ℝ) :
    (transJ ℛ D Y P θ * ℛ.op2 D Y 1).IsHermitian := by
  have hJ := transJ_isHermitian ℛ hY hD hDY θ
  have hO := ℛ.op2_isHermitian hDY (Matrix.isHermitian_one (n := TC.Dat k × TC.Dat k) (α := ℂ))
  have hcomm : Commute (transJ ℛ D Y P θ) (ℛ.op2 D Y 1) := by
    rw [ℛ.op2_one hDY]
    have hD_c : Commute (transJ ℛ D Y P θ) (ℛ.op1 D 1) := by
      have hc := (commute_trans_of_commute_op1 ℛ (D := D) (Y := Y) (P := P) (E := ℛ.op1 D 1)
        (fun B => ℛ.op1_commute hDY 1 B)
        (fun j hj B => ℛ.op1_commute (fun he => hD (by subst he; exact hj)) 1 B) θ).2.1.symm
      have hC := transferWeight_commute_op1 ℛ hY hDY hD θ 1
      have hB : Commute (ℛ.bellAt D Y) (ℛ.op1 D 1) := by
        show ℛ.op2 D Y _ * ℛ.op1 D 1 = ℛ.op1 D 1 * ℛ.op2 D Y _
        rw [ℛ.op2_mul_op1_left hDY, ℛ.op1_mul_op2_left hDY,
          Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
      unfold transJ
      exact hc.mul_left ((hC.mul_left (hB.sub_left ((Commute.one_left _).smul_left _))).mul_left hC)
    have hY_c : Commute (transJ ℛ D Y P θ) (ℛ.op1 Y 1) := by
      have hc : Commute (transNormalizer ℛ Y P θ) (ℛ.op1 Y 1) := by
        have hS : Commute (ℛ.op1 Y 1) (Ssum ℛ Y P) :=
          Commute.sum_right P _ _ fun j hj => by
            have hYj : Y ≠ j := fun he => hY (he ▸ hj)
            rw [ℛ.bellAt_eq_sum_pauli hYj]
            refine (Commute.sum_right Finset.univ _ _ fun Q _ => ?_).smul_right _
            have h1 : Commute (ℛ.op1 Y 1) (ℛ.op1 Y (LC.pauli Q)) := by
              show ℛ.op1 Y 1 * ℛ.op1 Y _ = ℛ.op1 Y _ * ℛ.op1 Y 1
              rw [← ℛ.op1_mul, ← ℛ.op1_mul, Matrix.one_mul, Matrix.mul_one]
            exact h1.mul_right (ℛ.op1_commute hYj 1 _)
        have hK : Commute (ℛ.op1 Y 1) (bellResolvent ℛ Y P θ) :=
          commute_nonsing_inv ((Commute.one_right _).add_right (hS.smul_right _))
        have hC := (transferWeight_commute_op1_one ℛ hY θ).symm
        have hD_c : Commute (ℛ.op1 Y 1) (transDenom ℛ Y P θ) := by
          unfold transDenom
          exact ((ℛ.avAt_commute_op1 Y _ 1).symm.pow_right 2).sub_right
            ((ℛ.avAt_commute_op1 Y _ 1).symm.smul_right _)
        exact (commute_nonsing_inv hD_c).symm.smul_left _
      have hC := transferWeight_commute_op1_one ℛ hY θ
      have hB : Commute (ℛ.bellAt D Y) (ℛ.op1 Y 1) := by
        show ℛ.op2 D Y _ * ℛ.op1 Y 1 = ℛ.op1 Y 1 * ℛ.op2 D Y _
        rw [ℛ.op2_mul_op1_right hDY, ℛ.op1_mul_op2_right hDY,
          Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
      unfold transJ
      exact hc.mul_left ((hC.mul_left (hB.sub_left ((Commute.one_left _).smul_left _))).mul_left hC)
    exact hD_c.mul_right hY_c
  show (transJ ℛ D Y P θ * ℛ.op2 D Y 1)ᴴ = transJ ℛ D Y P θ * ℛ.op2 D Y 1
  rw [Matrix.conjTranspose_mul, hO.eq, hJ.eq, hcomm.eq]

section ProtocolTrans

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]

/-- Unsampled `B` slots in a sample sequence `r` (non-ordinary labels have `uField = none`, so
their Bell projectors in `Ssum` vanish identically). -/
def unsampB (des : Design (TC.Dat k)) (r : SampleSeq P.L des) : Finset (Fin P.L) :=
  Finset.univ.filter fun j : Fin P.L => P.pattern j = true ∧ r j = none

/-- Prior unsampled `B` input registers `{u_j : j < t, P.pattern j = true, r j = none}` used by
regime-2 transferred weights at `B`-slot `t`. -/
def priorRegsB (des : Design (TC.Dat k)) (r : SampleSeq P.L des) (t : Fin P.L) :
    Finset (TC.Addr P.L) :=
  priorRegs (unsampB P des r) TC.Addr.slotIn t

theorem slotIn_notMem_priorRegsB (des : Design (TC.Dat k)) (r : SampleSeq P.L des) (t : Fin P.L) :
    TC.Addr.slotIn t ∉ priorRegsB P des r t := by
  simp only [priorRegsB, priorRegs, Finset.mem_image, Finset.mem_filter, not_exists, not_and]
  intro j hj h
  exact (ne_of_lt hj.2) (TC.Addr.slotIn.inj h)

theorem ref_notMem_priorRegsB (des : Design (TC.Dat k)) (r : SampleSeq P.L des) (t : Fin P.L) :
    TC.Addr.ref ∉ priorRegsB P des r t := by
  simp [priorRegsB, priorRegs]

theorem out_notMem_priorRegsB (des : Design (TC.Dat k)) (r : SampleSeq P.L des) (t : Fin P.L) :
    TC.Addr.out ∉ priorRegsB P des r t := by
  simp [priorRegsB, priorRegs]

theorem priorRegsB_congr (des : Design (TC.Dat k)) (t : Fin P.L) {r r' : SampleSeq P.L des}
    (h : ∀ j : Fin P.L, j < t → r j = r' j) :
    priorRegsB P des r t = priorRegsB P des r' t := by
  ext a
  simp only [priorRegsB, priorRegs, unsampB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨j, ⟨⟨hj, hr⟩, hlt⟩, rfl⟩
    exact ⟨j, ⟨⟨hj, (h j hlt).symm.trans hr⟩, hlt⟩, rfl⟩
  · rintro ⟨j, ⟨⟨hj, hr⟩, hlt⟩, rfl⟩
    exact ⟨j, ⟨⟨hj, (h j hlt).trans hr⟩, hlt⟩, rfl⟩

theorem priorRegsB_card_le (des : Design (TC.Dat k)) (r : SampleSeq P.L des) (t : Fin P.L) :
    (priorRegsB P des r t).card ≤ P.countB := by
  have h1 : (priorRegsB P des r t).card ≤ ((unsampB P des r).filter (· < t)).card :=
    Finset.card_image_le
  have h2 : ((unsampB P des r).filter (· < t)).card ≤ (unsampB P des r).card :=
    Finset.card_filter_le _ _
  have h3 : (unsampB P des r).card ≤ P.countB :=
    Finset.card_le_card fun j hj => by
      simp only [unsampB, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_filter.2 ⟨Finset.mem_univ j, hj.1⟩
  exact h1.trans (h2.trans h3)

/-- Regime-2 transferred map `𝒰_t(M)` on `R × TC.Env P.L (Lab2 k ⊕ Lab2 k)`. -/
def transURef (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) (t : Fin P.L) (r : SampleSeq P.L des)
    (M : CMatrix (TC.Dat k)) : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  transU (TC.Regs.refEnv rL hrL) (.slotIn t) (priorRegsB P des r t) θ M

/-- Regime-2 transferred reference test `J_t(R) * op2 .ref (.slotIn t) 1` on
`R × TC.Env P.L (Lab2 k ⊕ Lab2 k)` (matches `LC.WeightData.Jref` verbatim). -/
def transJRef (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) (t : Fin P.L) (r : SampleSeq P.L des) :
    CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  let ℛ := TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL
  transJ ℛ .ref (.slotIn t) (priorRegsB P des r t) θ * ℛ.op2 .ref (.slotIn t) 1

/-- Regime-2 transferred map `𝒰_t(M)` on `LC.OmegaOut P R (Lab2 k) (Lab2 k)`. -/
def transUOut (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) (t : Fin P.L) (r : SampleSeq P.L des)
    (M : CMatrix (TC.Dat k)) : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
  transU (TC.Regs.cfg oL rL hoL hrL) (.slotIn t) (priorRegsB P des r t) θ M

/-- Regime-2 transferred test `J_t(D) * op2 D (.slotIn t) 1` on `LC.OmegaOut P R (Lab2 k) (Lab2 k)`
(matches `LC.WeightData.Jout` at `D = .out` and `LC.WeightData.Jref` at `D = .ref` verbatim). -/
def transJOut (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) (D : TC.Addr P.L) (t : Fin P.L) (r : SampleSeq P.L des) :
    CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  transJ ℛ D (.slotIn t) (priorRegsB P des r t) θ * ℛ.op2 D (.slotIn t) 1

private theorem liftRE_one (P : TC.Protocol D In Out) {LA LB : Type}
    [DecidableEq LA] [DecidableEq LB] :
    liftRE P (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB))) = 1 := by
  simp [liftRE, Matrix.one_kronecker_one]

private theorem liftRE_sub (P : TC.Protocol D In Out) {LA LB : Type}
    (X Y : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRE P (X - Y) = liftRE P X - liftRE P Y := by
  ext ω ω'; simp only [liftRE_apply, Matrix.sub_apply]; split_ifs <;> simp

private theorem liftRE_smul (P : TC.Protocol D In Out) {LA LB : Type}
    (c : ℂ) (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRE P (c • X) = c • liftRE P X := by
  simp [liftRE, Matrix.kronecker_smul]

private theorem liftRE_inv (P : TC.Protocol D In Out) {LA LB : Type}
    [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRE P X⁻¹ = (liftRE P X)⁻¹ := by
  by_cases hne : Nonempty (Out × P.Junk)
  · by_cases hdet : IsUnit X.det
    · have hmul : liftRE P X * liftRE P X⁻¹ = 1 := by
        rw [← liftRE_mul, Matrix.mul_nonsing_inv X hdet, liftRE_one]
      exact (Matrix.inv_eq_right_inv hmul).symm
    · have hdet' : ¬ IsUnit (liftRE P X).det := by
        rw [liftRE, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul]
        intro hu
        exact hdet (isUnit_of_mul_isUnit_right (by
          have hpos : 0 < Fintype.card (Out × P.Junk) := Fintype.card_pos_iff.2 hne
          rw [show Fintype.card (Out × P.Junk) = (Fintype.card (Out × P.Junk) - 1) + 1 by omega,
            pow_succ] at hu
          exact hu))
      rw [Matrix.nonsing_inv_apply_not_isUnit X hdet,
        Matrix.nonsing_inv_apply_not_isUnit (liftRE P X) hdet']
      simp [liftRE]
  · ext ω ω'; exact (hne ⟨ω.1⟩).elim

private theorem liftRE_op1_of_ne_out (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    {a : TC.Addr P.L} (ha : a ≠ .out) (A : CMatrix (TC.Dat k)) :
    liftRE P ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op1 a A) =
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 a A := by
  simpa [liftRE] using (TC.Regs.cfg_op1_of_ne_out oL rL hoL hrL ha A).symm

private theorem liftRE_op2_of_ne_out (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    {a b : TC.Addr P.L} (ha : a ≠ .out) (hb : b ≠ .out)
    (B : CMatrix (TC.Dat k × TC.Dat k)) :
    liftRE P ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op2 a b B) =
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op2 a b B := by
  simpa [liftRE] using (TC.Regs.cfg_op2_of_ne_out oL rL hoL hrL ha hb B).symm

private theorem liftRE_bellAt_of_ne_out (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    {a b : TC.Addr P.L} (ha : a ≠ .out) (hb : b ≠ .out) :
    liftRE P ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).bellAt a b) =
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).bellAt a b :=
  liftRE_op2_of_ne_out P oL rL hoL hrL ha hb _

private theorem liftRE_avAt_of_ne_out (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    {a : TC.Addr P.L} (ha : a ≠ .out) (X : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) :
    liftRE P ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).avAt a X) =
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).avAt a (liftRE P X) := by
  rw [TC.Regs.avAt_apply, TC.Regs.avAt_apply, liftRE_add, liftRE_smul, lift_sum_RE]
  refine congrArg₂ (· + ·) ?_ ?_
  · congr 1; refine Finset.sum_congr rfl fun v _ => ?_
    rw [lift_sum_RE]; refine Finset.sum_congr rfl fun w _ => ?_
    simp only [liftRE_mul, liftRE_op1_of_ne_out P oL rL hoL hrL ha]
  · simp only [liftRE_mul, liftRE_sub, liftRE_one, liftRE_op1_of_ne_out P oL rL hoL hrL ha]

private theorem liftRE_ptAt_of_ne_out (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    {a : TC.Addr P.L} (ha : a ≠ .out) (X : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) :
    liftRE P ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).ptAt a X) =
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).ptAt a (liftRE P X) := by
  rw [TC.Regs.ptAt_apply, TC.Regs.ptAt_apply, liftRE_add, lift_sum_RE]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [lift_sum_RE]; refine Finset.sum_congr rfl fun w _ => ?_
    simp only [liftRE_mul, liftRE_op1_of_ne_out P oL rL hoL hrL ha]
  · simp only [liftRE_mul, liftRE_sub, liftRE_one, liftRE_op1_of_ne_out P oL rL hoL hrL ha]

private theorem liftRE_trans_parts (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    {Y : TC.Addr P.L} {Q : Finset (TC.Addr P.L)} (hY : Y ≠ .out) (hQ : .out ∉ Q) (θ : ℝ) :
    let ℛ₀ := TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    liftRE P (transferWeight ℛ₀ Y Q θ) = transferWeight ℛ Y Q θ ∧
      liftRE P (transNormalizer ℛ₀ Y Q θ) = transNormalizer ℛ Y Q θ := by
  dsimp only
  let ℛ₀ := TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  have hS : liftRE P (Ssum ℛ₀ Y Q) = Ssum ℛ Y Q := by
    unfold Ssum; rw [lift_sum_RE]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact liftRE_bellAt_of_ne_out P oL rL hoL hrL hY (fun he => hQ (he ▸ hj))
  have hK : liftRE P (bellResolvent ℛ₀ Y Q θ) = bellResolvent ℛ Y Q θ := by
    unfold bellResolvent
    rw [liftRE_inv, liftRE_add, liftRE_one, liftRE_smul, hS]
  have hC : liftRE P (transferWeight ℛ₀ Y Q θ) = transferWeight ℛ Y Q θ := by
    unfold transferWeight
    rw [liftRE_ptAt_of_ne_out P oL rL hoL hrL hY, hK]
  have hD : liftRE P (transDenom ℛ₀ Y Q θ) = transDenom ℛ Y Q θ := by
    unfold transDenom
    rw [liftRE_sub, sq, sq, liftRE_mul, liftRE_avAt_of_ne_out P oL rL hoL hrL hY, hC,
      liftRE_smul, liftRE_avAt_of_ne_out P oL rL hoL hrL hY, sq, liftRE_mul, hC]
    dsimp only [ℛ]
    rw [show transferWeight (TC.Regs.cfg oL rL hoL hrL) Y Q θ ^ 2 =
        transferWeight (TC.Regs.cfg oL rL hoL hrL) Y Q θ *
          transferWeight (TC.Regs.cfg oL rL hoL hrL) Y Q θ from sq _]
  refine ⟨hC, ?_⟩
  unfold transNormalizer
  rw [liftRE_smul, liftRE_inv, hD]

theorem lift_transURef (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) (t : Fin P.L) (r : SampleSeq P.L des)
    (M : CMatrix (TC.Dat k)) :
    liftRE P (transURef P rL hrL des θ t r M) =
      transUOut P oL rL hoL hrL des θ t r M := by
  have ⟨hC, hc⟩ := liftRE_trans_parts P oL rL hoL hrL (Y := .slotIn t)
    (Q := priorRegsB P des r t) (by simp) (out_notMem_priorRegsB P des r t) θ
  simp only [transURef, transUOut, transU, liftRE_mul, hc, hC,
    liftRE_op1_of_ne_out P oL rL hoL hrL (by simp : (TC.Addr.slotIn t) ≠ .out)]

theorem lift_transJRef (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) (t : Fin P.L) (r : SampleSeq P.L des) :
    liftRE P (transJRef P rL hrL des θ t r) =
      transJOut P oL rL hoL hrL des θ .ref t r := by
  have ⟨hC, hc⟩ := liftRE_trans_parts P oL rL hoL hrL (Y := .slotIn t)
    (Q := priorRegsB P des r t) (by simp) (out_notMem_priorRegsB P des r t) θ
  simp only [transJRef, transJOut, transJ, liftRE_mul, liftRE_sub, liftRE_smul, liftRE_one,
    hc, hC,
    liftRE_bellAt_of_ne_out P oL rL hoL hrL (a := .ref) (b := .slotIn t) (by simp) (by simp),
    liftRE_op2_of_ne_out P oL rL hoL hrL (a := .ref) (b := .slotIn t) (by simp) (by simp)]

private theorem suppLERE_one {R : Type} [DecidableEq R] {L : ℕ} {Lab : Type} [DecidableEq Lab] (t : ℕ) :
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
    refine if_neg fun ⟨_, he⟩ => hgt fun j _ => congrFun he j

private theorem suppLERE_add {R : Type} {L : ℕ} {Lab : Type} [DecidableEq Lab] {t : ℕ}
    {X Y : CMatrix (R × TC.Env L Lab)} (hX : SuppLERE t X) (hY : SuppLERE t Y) :
    SuppLERE t (X + Y) := fun r r' κ κ' => by
  simp only [Matrix.add_apply, hX r r' κ κ', hY r r' κ κ']
  split_ifs <;> simp

private theorem suppLERE_sub {R : Type} {L : ℕ} {Lab : Type} [DecidableEq Lab] {t : ℕ}
    {X Y : CMatrix (R × TC.Env L Lab)} (hX : SuppLERE t X) (hY : SuppLERE t Y) :
    SuppLERE t (X - Y) := fun r r' κ κ' => by
  simp only [Matrix.sub_apply, hX r r' κ κ', hY r r' κ κ']
  split_ifs <;> simp

private theorem suppLERE_smul {R : Type} {L : ℕ} {Lab : Type} [DecidableEq Lab] {t : ℕ}
    (c : ℂ) {X : CMatrix (R × TC.Env L Lab)} (hX : SuppLERE t X) :
    SuppLERE t (c • X) := fun r r' κ κ' => by
  simp only [Matrix.smul_apply, smul_eq_mul, hX r r' κ κ']
  split_ifs <;> simp

private theorem suppLERE_sum {ι : Type*} {R : Type} {L : ℕ} {Lab : Type} [DecidableEq Lab] {t : ℕ}
    (s : Finset ι) {X : ι → CMatrix (R × TC.Env L Lab)} (hX : ∀ i ∈ s, SuppLERE t (X i)) :
    SuppLERE t (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro r r' κ κ'; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact suppLERE_add (hX a (Finset.mem_insert_self a s))
      (ih fun i hi => hX i (Finset.mem_insert_of_mem hi))

private theorem suppLERE_inv {R : Type} [Fintype R] [DecidableEq R] {L : ℕ} {Lab : Type}
    [Fintype Lab] [DecidableEq Lab] {t : ℕ} {X : CMatrix (R × TC.Env L Lab)}
    (hX : SuppLERE t X) : SuppLERE t X⁻¹ := by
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
  let X₀ : CMatrix (R × ({j : Fin L // (j : ℕ) < t + 1} → Option Lab)) := Matrix.of fun p q =>
    X (p.1, fun j => if h : (j : ℕ) < t + 1 then p.2 ⟨j, h⟩ else none)
      (q.1, fun j => if h : (j : ℕ) < t + 1 then q.2 ⟨j, h⟩ else none)
  have hXeq : X = Matrix.reindex split.symm split.symm
      (X₀ ⊗ₖ (1 : CMatrix ({j : Fin L // t + 1 ≤ (j : ℕ)} → Option Lab))) := by
    ext ⟨r, κ⟩ ⟨r', κ'⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, hX r r' κ κ']
    have hiff : (∀ j : Fin L, t + 1 ≤ (j : ℕ) → κ j = κ' j) ↔
        (split (r, κ)).2 = (split (r', κ')).2 := by
      simp [split, funext_iff, Subtype.forall]
    refine if_congr hiff ?_ rfl
    simp only [X₀, Matrix.of_apply]
    congr 1 <;> refine Prod.ext rfl (funext fun j => by split_ifs <;> rfl)
  have hne : Nonempty ({j : Fin L // t + 1 ≤ (j : ℕ)} → Option Lab) := ⟨fun _ => none⟩
  have hinv_eq : X⁻¹ = Matrix.reindex split.symm split.symm
      (X₀⁻¹ ⊗ₖ (1 : CMatrix ({j : Fin L // t + 1 ≤ (j : ℕ)} → Option Lab))) := by
    rw [hXeq]
    by_cases hu : IsUnit X₀.det
    · have hmul :
          Matrix.reindex split.symm split.symm
            (X₀ ⊗ₖ (1 : CMatrix ({j : Fin L // t + 1 ≤ (j : ℕ)} → Option Lab))) *
          Matrix.reindex split.symm split.symm
            (X₀⁻¹ ⊗ₖ (1 : CMatrix ({j : Fin L // t + 1 ≤ (j : ℕ)} → Option Lab))) = 1 := by
        simp [Matrix.reindex_apply, ← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv X₀ hu,
          Matrix.one_kronecker_one]
      exact Matrix.inv_eq_right_inv hmul
    · have hu' : ¬ IsUnit (Matrix.reindex split.symm split.symm
          (X₀ ⊗ₖ (1 : CMatrix ({j : Fin L // t + 1 ≤ (j : ℕ)} → Option Lab)))).det := by
        rw [Matrix.det_reindex_self, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one]
        intro h
        have hpos : 0 < Fintype.card ({j : Fin L // t + 1 ≤ (j : ℕ)} → Option Lab) :=
          Fintype.card_pos_iff.2 hne
        rw [show Fintype.card ({j : Fin L // t + 1 ≤ (j : ℕ)} → Option Lab) =
            (Fintype.card ({j : Fin L // t + 1 ≤ (j : ℕ)} → Option Lab) - 1) + 1 by omega,
          pow_succ] at h
        exact hu (isUnit_of_mul_isUnit_right h)
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hu',
        Matrix.nonsing_inv_apply_not_isUnit X₀ hu]
      simp
  intro r r' κ κ'
  rw [hinv_eq]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  have hiff : (∀ j : Fin L, t + 1 ≤ (j : ℕ) → κ j = κ' j) ↔
      (split (r, κ)).2 = (split (r', κ')).2 := by
    simp [split, funext_iff, Subtype.forall]
  by_cases hgt : ∀ j : Fin L, t + 1 ≤ (j : ℕ) → κ j = κ' j
  · rw [if_pos hgt, if_pos (hiff.1 hgt)]
    have htail : (split (r, fun j => if (j : ℕ) < t + 1 then κ j else none)).2 =
        (split (r', fun j => if (j : ℕ) < t + 1 then κ' j else none)).2 := by
      funext ⟨j, hj⟩; simp [split, Nat.not_lt_of_ge hj, show ¬ (j : ℕ) ≤ t by omega]
    rw [if_pos htail]
    have h1 : (split (r, κ)).1 = (split (r, fun j => if (j : ℕ) < t + 1 then κ j else none)).1 :=
      Prod.ext rfl (funext fun ⟨j, hj⟩ => by simp [split, hj, Nat.lt_succ_iff.1 hj])
    have h2 : (split (r', κ')).1 = (split (r', fun j => if (j : ℕ) < t + 1 then κ' j else none)).1 :=
      Prod.ext rfl (funext fun ⟨j, hj⟩ => by simp [split, hj, Nat.lt_succ_iff.1 hj])
    rw [h1, h2]
  · rw [if_neg hgt, if_neg (mt hiff.2 hgt)]

private theorem suppLERE_op1_le (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    {t : ℕ} {a : TC.Addr P.L}
    (ha : a = .ref ∨ ∃ s : Fin P.L, (s : ℕ) < t + 1 ∧ (a = .slotIn s ∨ a = .slotOut s))
    (A : CMatrix (TC.Dat k)) :
    SuppLERE t ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op1 a A) := by
  intro r r' κ κ'
  simp only [TC.Regs.op1_apply, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.link]
  rcases ha with rfl | ⟨s, hs, rfl | rfl⟩
  · simp only [TC.Lens.fst]
    cases rL.get r <;> cases rL.get r' <;> simp only [Option.elim_none, Option.elim_some]
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · by_cases hgt : ∀ j : Fin P.L, t + 1 ≤ (j : ℕ) → κ j = κ' j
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
  · simp only [TC.Lens.snd, TC.Lens.pi]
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
  · simp only [TC.Lens.snd, TC.Lens.pi]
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

private theorem suppLERE_trans_parts (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) (t : Fin P.L) (r : SampleSeq P.L des) :
    let ℛ₀ := TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL
    SuppLERE (t : ℕ) (transferWeight ℛ₀ (.slotIn t) (priorRegsB P des r t) θ) ∧
      SuppLERE (t : ℕ) (transNormalizer ℛ₀ (.slotIn t) (priorRegsB P des r t) θ) := by
  dsimp only
  let ℛ₀ := TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL
  have ht_ok : (TC.Addr.slotIn t) = .ref ∨
      ∃ s : Fin P.L, (s : ℕ) < (t : ℕ) + 1 ∧
        (TC.Addr.slotIn t = .slotIn s ∨ TC.Addr.slotIn t = .slotOut s) :=
    Or.inr ⟨t, Nat.lt_succ_self _, Or.inl rfl⟩
  have hQ_ok : ∀ j ∈ priorRegsB P des r t,
      j = .ref ∨ ∃ s : Fin P.L, (s : ℕ) < (t : ℕ) + 1 ∧ (j = .slotIn s ∨ j = .slotOut s) := by
    intro j hj
    simp only [priorRegsB, priorRegs, Finset.mem_image, Finset.mem_filter] at hj
    rcases hj with ⟨s, ⟨_, hlt⟩, rfl⟩
    exact Or.inr ⟨s, Nat.lt_succ_of_lt hlt, Or.inl rfl⟩
  have hbell : ∀ a b, (a = .ref ∨ ∃ s : Fin P.L, (s : ℕ) < (t : ℕ) + 1 ∧ (a = .slotIn s ∨ a = .slotOut s)) →
      (b = .ref ∨ ∃ s : Fin P.L, (s : ℕ) < (t : ℕ) + 1 ∧ (b = .slotIn s ∨ b = .slotOut s)) →
      SuppLERE (t : ℕ) (ℛ₀.bellAt a b) := fun a b ha hb => by
    by_cases hab : a = b
    · subst hab; rw [bellAt_self_eq_op1_aux]; exact suppLERE_op1_le P rL hrL ha _
    · rw [ℛ₀.bellAt_eq_sum_pauli hab]
      exact suppLERE_smul _ (suppLERE_sum _ fun Q _ =>
        suppLERE_mul (suppLERE_op1_le P rL hrL ha _) (suppLERE_op1_le P rL hrL hb _))
  have hav : ∀ X, SuppLERE (t : ℕ) X → SuppLERE (t : ℕ) (ℛ₀.avAt (.slotIn t) X) := fun X hX => by
    rw [ℛ₀.avAt_apply]
    refine suppLERE_add
      (suppLERE_smul _ (suppLERE_sum _ fun v _ => suppLERE_sum _ fun w _ =>
        suppLERE_mul (suppLERE_mul (suppLERE_op1_le P rL hrL ht_ok _) hX)
          (suppLERE_op1_le P rL hrL ht_ok _))) ?_
    have hQ := suppLERE_sub (suppLERE_one (t : ℕ)) (suppLERE_op1_le P rL hrL ht_ok 1)
    exact suppLERE_mul (suppLERE_mul hQ hX) hQ
  have hpt : ∀ X, SuppLERE (t : ℕ) X → SuppLERE (t : ℕ) (ℛ₀.ptAt (.slotIn t) X) := fun X hX => by
    rw [ℛ₀.ptAt_apply]
    refine suppLERE_add
      (suppLERE_sum _ fun v _ => suppLERE_sum _ fun w _ =>
        suppLERE_mul (suppLERE_mul (suppLERE_op1_le P rL hrL ht_ok _) hX)
          (suppLERE_op1_le P rL hrL ht_ok _)) ?_
    have hQ := suppLERE_sub (suppLERE_one (t : ℕ)) (suppLERE_op1_le P rL hrL ht_ok 1)
    exact suppLERE_mul (suppLERE_mul hQ hX) hQ
  have hS : SuppLERE (t : ℕ) (Ssum ℛ₀ (.slotIn t) (priorRegsB P des r t)) :=
    suppLERE_sum _ fun j hj => hbell (.slotIn t) j ht_ok (hQ_ok j hj)
  have hK : SuppLERE (t : ℕ) (bellResolvent ℛ₀ (.slotIn t) (priorRegsB P des r t) θ) :=
    suppLERE_inv (suppLERE_add (suppLERE_one (t : ℕ)) (suppLERE_smul _ hS))
  have hC : SuppLERE (t : ℕ) (transferWeight ℛ₀ (.slotIn t) (priorRegsB P des r t) θ) := hpt _ hK
  have hD : SuppLERE (t : ℕ) (transDenom ℛ₀ (.slotIn t) (priorRegsB P des r t) θ) := by
    unfold transDenom; simp only [sq]
    exact suppLERE_sub (suppLERE_mul (hav _ hC) (hav _ hC))
      (suppLERE_smul _ (hav _ (suppLERE_mul hC hC)))
  exact ⟨hC, suppLERE_smul _ (suppLERE_inv hD)⟩

theorem suppLE_transURef (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) (t : Fin P.L) (r : SampleSeq P.L des)
    (M : CMatrix (TC.Dat k)) :
    SuppLERE (t : ℕ) (transURef P rL hrL des θ t r M) := by
  have ⟨hC, hc⟩ := suppLERE_trans_parts P rL hrL des θ t r
  exact suppLERE_mul hc (suppLERE_mul (suppLERE_mul hC
    (suppLERE_op1_le P rL hrL (Or.inr ⟨t, Nat.lt_succ_self _, Or.inl rfl⟩) M)) hC)

theorem suppLE_transJRef (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) (t : Fin P.L) (r : SampleSeq P.L des) :
    SuppLERE (t : ℕ) (transJRef P rL hrL des θ t r) := by
  have ⟨hC, hc⟩ := suppLERE_trans_parts P rL hrL des θ t r
  let ℛ₀ := TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL
  have hB : SuppLERE (t : ℕ) (ℛ₀.bellAt .ref (.slotIn t)) := by
    rw [ℛ₀.bellAt_eq_sum_pauli (by simp)]
    exact suppLERE_smul _ (suppLERE_sum _ fun Q _ =>
      suppLERE_mul (suppLERE_op1_le P rL hrL (Or.inl rfl) _)
        (suppLERE_op1_le P rL hrL (Or.inr ⟨t, Nat.lt_succ_self _, Or.inl rfl⟩) _))
  have hO : SuppLERE (t : ℕ) (ℛ₀.op2 .ref (.slotIn t) 1) := by
    rw [ℛ₀.op2_one (by simp)]
    exact suppLERE_mul (suppLERE_op1_le P rL hrL (Or.inl rfl) 1)
      (suppLERE_op1_le P rL hrL (Or.inr ⟨t, Nat.lt_succ_self _, Or.inl rfl⟩) 1)
  exact suppLERE_mul
    (suppLERE_mul hc (suppLERE_mul (suppLERE_mul hC (suppLERE_sub hB (suppLERE_smul _ (suppLERE_one _)))) hC))
    hO

private theorem ne_priorRegsB_of_pat_false (des : Design (TC.Dat k)) {t s : Fin P.L}
    (hs : P.pattern s = false) (r : SampleSeq P.L des) :
    ∀ j ∈ priorRegsB P des r t, j ≠ .slotIn s ∧ j ≠ .slotOut s := by
  intro j hj
  simp only [priorRegsB, priorRegs, unsampB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at hj
  rcases hj with ⟨i, ⟨⟨hi, _⟩, _⟩, rfl⟩
  refine ⟨fun he => ?_, by simp⟩
  have his : i = s := TC.Addr.slotIn.inj he
  subst his; rw [hs] at hi; cases hi

theorem commute_transUOut_envRegOp_A (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) {t s : Fin P.L} (ht : P.pattern t = true)
    (hs : P.pattern s = false) (r : SampleSeq P.L des) (M : CMatrix (TC.Dat k))
    (A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute (transUOut P oL rL hoL hrL des θ t r M)
      (envRegOp (X := Out × P.Junk) (R := R) s A) := by
  have hts : t ≠ s := fun he => by subst he; rw [hs] at ht; cases ht
  exact ((commute_trans_of_commute_op1
    (TC.Regs.cfg oL rL hoL hrL)
    (D := .ref) (Y := .slotIn t) (P := priorRegsB P des r t)
    (fun B => (commute_op1_envRegOp_of_ne P oL rL hoL hrL ⟨fun h => hts (TC.Addr.slotIn.inj h), by simp⟩ B A).symm)
    (fun j hj B => (commute_op1_envRegOp_of_ne P oL rL hoL hrL (ne_priorRegsB_of_pat_false P des hs r j hj) B A).symm)
    θ).2.2.1 M).symm

theorem commute_transJOut_ref_envRegOp_A (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (θ : ℝ) {t s : Fin P.L} (ht : P.pattern t = true)
    (hs : P.pattern s = false) (r : SampleSeq P.L des)
    (A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute (transJOut P oL rL hoL hrL des θ .ref t r)
      (envRegOp (X := Out × P.Junk) (R := R) s A) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  have hts : t ≠ s := fun he => by subst he; rw [hs] at ht; cases ht
  have hY : ∀ B, Commute (envRegOp (X := Out × P.Junk) (R := R) s A) (ℛ.op1 (.slotIn t) B) :=
    fun B => (commute_op1_envRegOp_of_ne P oL rL hoL hrL ⟨fun h => hts (TC.Addr.slotIn.inj h), by simp⟩ B A).symm
  have hR : ∀ B, Commute (envRegOp (X := Out × P.Junk) (R := R) s A) (ℛ.op1 .ref B) :=
    fun B => (commute_op1_envRegOp_of_ne P oL rL hoL hrL ⟨by simp, by simp⟩ B A).symm
  have hP : ∀ j ∈ priorRegsB P des r t, ∀ B,
      Commute (envRegOp (X := Out × P.Junk) (R := R) s A) (ℛ.op1 j B) :=
    fun j hj B => (commute_op1_envRegOp_of_ne P oL rL hoL hrL (ne_priorRegsB_of_pat_false P des hs r j hj) B A).symm
  have hJ := (commute_trans_of_commute_op1 ℛ hY hP θ).2.2.2 hR
  have hO : Commute (envRegOp (X := Out × P.Junk) (R := R) s A) (ℛ.op2 .ref (.slotIn t) 1) := by
    rw [ℛ.op2_one (by simp)]; exact (hR 1).mul_right (hY 1)
  exact (hJ.mul_right hO).symm

theorem commute_transUOut_FtSample (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a θ : ℝ) {t : Fin P.L} (ht : P.pattern t = true)
    (r : SampleSeq P.L des) (M : CMatrix (TC.Dat k)) :
    Commute (transUOut P oL rL hoL hrL des θ t r M)
      (FtSample P R oL rL hoL hrL des a t r) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  have h_op1 : ∀ (b : TC.Addr P.L), b ≠ .slotIn t →
      (∀ j ∈ priorRegsB P des r t, b ≠ j) → ∀ A : CMatrix (TC.Dat k),
      Commute (transUOut P oL rL hoL hrL des θ t r M) (ℛ.op1 b A) := fun b hbt hbP A =>
    ((commute_trans_of_commute_op1 ℛ (D := .ref) (Y := .slotIn t) (P := priorRegsB P des r t)
      (fun B => (ℛ.op1_commute hbt A B))
      (fun j hj B => (ℛ.op1_commute (hbP j hj) A B)) θ).2.2.1 M).symm
  have h_ref : ∀ A : CMatrix (TC.Dat k),
      Commute (transUOut P oL rL hoL hrL des θ t r M) (ℛ.op1 .ref A) :=
    h_op1 .ref (by simp) fun j hj => (fun he => ref_notMem_priorRegsB P des r t (he ▸ hj))
  have h_vt : ∀ A : CMatrix (TC.Dat k),
      Commute (transUOut P oL rL hoL hrL des θ t r M) (ℛ.op1 (.slotOut t) A) :=
    h_op1 (.slotOut t) (by simp) fun j hj => by
      simp only [priorRegsB, priorRegs, Finset.mem_image] at hj
      rcases hj with ⟨i, _, rfl⟩; simp
  unfold FtSample FtCfg
  refine Commute.sum_right _ _ _ fun s hs => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  refine Commute.smul_right ?_ _
  have hc1 := commute_transUOut_envRegOp_A P oL rL hoL hrL des θ ht hs.1 r M (ordSignOp k)
  have hc2 := commute_transUOut_envRegOp_A P oL rL hoL hrL des θ ht hs.1 r M (ordPairOp (P.pattern s) 1)
  have hc3 : Commute (transUOut P oL rL hoL hrL des θ t r M) (Ji ℛ des P.pattern a s r .ref) := by
    rw [Ji_eq_pauli_sum ℛ des P.pattern a s r (by simp)]
    exact (Commute.sum_right _ _ _ fun H _ =>
      (h_ref _).mul_right (h_op1 (.slotIn s)
        (fun he => by have := TC.Addr.slotIn.inj he; subst this; exact (ne_of_lt hs.2.1) rfl)
        (fun j hj he => (ne_priorRegsB_of_pat_false P des hs.1 r j hj).1 he.symm) _)).smul_right _
  have hc4 : Commute (transUOut P oL rL hoL hrL des θ t r M) (EstSample ℛ des P.pattern a s t r) := by
    rw [EstSample_eq_pauli_sum ℛ des P.pattern a (ne_of_lt hs.2.1) r]
    exact (Commute.sum_right _ _ _ fun H _ =>
      (h_op1 (.slotOut s) (by simp)
        (fun j hj he => (ne_priorRegsB_of_pat_false P des hs.1 r j hj).2 he.symm) _).mul_right
        (h_vt _)).smul_right _
  exact ((hc1.mul_right hc2).mul_right hc3).mul_right hc4

theorem commute_transJOut_ref_LtSample (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a θ : ℝ) {t : Fin P.L} (ht : P.pattern t = true)
    (r : SampleSeq P.L des) (M : CMatrix (TC.Dat k)) :
    Commute (transJOut P oL rL hoL hrL des θ .ref t r)
      (LtSample P R oL rL hoL hrL des a M t r) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  have h_op1 : ∀ (b : TC.Addr P.L), b ≠ .ref → b ≠ .slotIn t →
      (∀ j ∈ priorRegsB P des r t, b ≠ j) → ∀ A : CMatrix (TC.Dat k),
      Commute (transJOut P oL rL hoL hrL des θ .ref t r) (ℛ.op1 b A) := fun b hbr hbt hbP A => by
    have hJ := ((commute_trans_of_commute_op1 ℛ (D := .ref) (Y := .slotIn t) (P := priorRegsB P des r t)
      (fun B => ℛ.op1_commute hbt A B)
      (fun j hj B => ℛ.op1_commute (hbP j hj) A B) θ).2.2.2 (fun B => ℛ.op1_commute hbr A B)).symm
    have hO : Commute (ℛ.op1 b A) (ℛ.op2 .ref (.slotIn t) 1) := by
      rw [ℛ.op2_one (by simp)]
      exact (ℛ.op1_commute hbr A 1).mul_right (ℛ.op1_commute hbt A 1)
    exact hJ.mul_left hO.symm
  unfold LtSample LtCfg
  refine Commute.sum_right _ _ _ fun s hs => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  refine Commute.smul_right ?_ _
  have hc1 := commute_transJOut_ref_envRegOp_A P oL rL hoL hrL des θ ht hs.1 r (ordSignOp k)
  have hc2 := commute_transJOut_ref_envRegOp_A P oL rL hoL hrL des θ ht hs.1 r (ordPairOp (P.pattern s) 1)
  have hc3 : Commute (transJOut P oL rL hoL hrL des θ .ref t r)
      (ℛ.op1 (.slotIn s) (Ui des P.pattern a s r M)) :=
    h_op1 (.slotIn s) (by simp)
      (fun he => by have := TC.Addr.slotIn.inj he; subst this; exact (ne_of_lt hs.2.1) rfl)
      (fun j hj he => (ne_priorRegsB_of_pat_false P des hs.1 r j hj).1 he.symm) _
  have hc4 : Commute (transJOut P oL rL hoL hrL des θ .ref t r) (EstSample ℛ des P.pattern a s t r) := by
    rw [EstSample_eq_pauli_sum ℛ des P.pattern a (ne_of_lt hs.2.1) r]
    exact (Commute.sum_right _ _ _ fun H _ =>
      (h_op1 (.slotOut s) (by simp) (by simp)
        (fun j hj he => (ne_priorRegsB_of_pat_false P des hs.1 r j hj).2 he.symm) _).mul_right
        (h_op1 (.slotOut t) (by simp) (by simp)
          (fun j hj he => by
            simp only [priorRegsB, priorRegs, Finset.mem_image] at hj
            rcases hj with ⟨i, _, rfl⟩; simp at he) _)).smul_right _
  exact ((hc1.mul_right hc2).mul_right hc3).mul_right hc4

/-! ### Transferred `costtwo_L` (`[H21]` L part with regime-2 weights at `B`) -/

private theorem costtwo_L_trans_arith {cs : TC.HighConsts} {k : ℕ} (HP : TC.HighParams cs k)
    (hlam : cs.lam ≤ 1 / 160) :
    let c₁ : ℝ := 1 / cs.lam + 306
    let aSq : ℝ := 20736 * (1 + c₁) * HP.b
    150 ^ 2 * (aSq * (4 : ℝ) ^ 2) * (33 * HP.β / cs.lam) +
      150 ^ 2 * 96 * 11 * (8 : ℝ) ^ 2 * (2 * (HP.m : ℝ)) * aSq *
        Real.exp (-(4 * (2 : ℝ) ^ k / 2)) +
      10 * (8 : ℝ) ^ 2 * (2 * (HP.m : ℝ)) * (300 * (HP.m : ℝ)) ^ 2 *
        Real.exp (-(5 / 2 : ℝ) * HP.b) ≤
      (10 : ℝ) ^ 16 / cs.lam ^ 2 * HP.b ^ 2 := by
  dsimp only
  have hlam0 : 0 < cs.lam := cs.lam_pos
  have hlam1 : cs.lam ≤ 1 := by linarith
  have hb0 : 0 < HP.b := HP.b_pos
  have hβb : HP.β ≤ HP.b := HP.β_le_b
  have hinv_ge : 1 ≤ 1 / cs.lam := (one_le_div hlam0).2 hlam1
  have hinv_le_sq : 1 / cs.lam ≤ 1 / cs.lam ^ 2 := by
    rw [div_le_div_iff₀ hlam0 (pow_pos hlam0 2)]; nlinarith
  have h1_le_sq : 1 ≤ 1 / cs.lam ^ 2 := by nlinarith
  have hβ0 : 0 < HP.β := HP.β_pos
  have h1c1 : 1 + (1 / cs.lam + 306) ≤ 3 / cs.lam := by
    have h307 : 307 ≤ 2 / cs.lam := by
      rw [le_div_iff₀ hlam0]; linarith
    have hadd : 2 / cs.lam + 1 / cs.lam = 3 / cs.lam := by ring
    linarith
  have haSq_le : 20736 * (1 + (1 / cs.lam + 306)) * HP.b ≤ 62208 * HP.b / cs.lam := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1c1 (by norm_num : (0 : ℝ) ≤ 20736)) hb0.le
    have heq : 20736 * (3 / cs.lam) * HP.b = 62208 * HP.b / cs.lam := by ring
    linarith
  have ht1 : 150 ^ 2 * (20736 * (1 + (1 / cs.lam + 306)) * HP.b * (4 : ℝ) ^ 2) *
        (33 * HP.β / cs.lam) ≤ (10 : ℝ) ^ 15 / cs.lam ^ 2 * HP.b ^ 2 := by
    have hβ_le : 33 * HP.β / cs.lam ≤ 33 * HP.b / cs.lam :=
      div_le_div_of_nonneg_right (by linarith) hlam0.le
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right haSq_le (by norm_num : (0 : ℝ) ≤ 4 ^ 2)) (by norm_num : (0 : ℝ) ≤ 150 ^ 2))
      hβ_le (by positivity) (by positivity)
    calc _ ≤ 150 ^ 2 * (62208 * HP.b / cs.lam * 4 ^ 2) * (33 * HP.b / cs.lam) := h1
      _ = 739031040000 / cs.lam ^ 2 * HP.b ^ 2 := by field_simp [hlam0.ne']; ring
      _ ≤ (10 : ℝ) ^ 15 / cs.lam ^ 2 * HP.b ^ 2 := by
          gcongr; norm_num
  have ht2 : 150 ^ 2 * 96 * 11 * (8 : ℝ) ^ 2 * (2 * (HP.m : ℝ)) *
        (20736 * (1 + (1 / cs.lam + 306)) * HP.b) * Real.exp (-(4 * (2 : ℝ) ^ k / 2)) ≤
      (10 : ℝ) ^ 15 / cs.lam ^ 2 * HP.b ^ 2 := by
    have hexp : (4 : ℝ) ^ k * Real.exp (-(4 * (2 : ℝ) ^ k / 2)) ≤ 1 := by
      have h1 : (2 : ℝ) ^ k ≤ Real.exp ((2 : ℝ) ^ k) := by linarith [Real.add_one_le_exp ((2 : ℝ) ^ k)]
      have h2 : (4 : ℝ) ^ k ≤ Real.exp (2 * (2 : ℝ) ^ k) := by
        calc (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          _ ≤ (Real.exp ((2 : ℝ) ^ k)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          _ = Real.exp (2 * (2 : ℝ) ^ k) := by rw [← Real.exp_nat_mul]; push_cast; rfl
      rw [show -(4 * (2 : ℝ) ^ k / 2) = -(2 * (2 : ℝ) ^ k) by ring, Real.exp_neg]
      calc (4 : ℝ) ^ k * (Real.exp (2 * (2 : ℝ) ^ k))⁻¹
          ≤ Real.exp (2 * (2 : ℝ) ^ k) * (Real.exp (2 * (2 : ℝ) ^ k))⁻¹ :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
    calc 150 ^ 2 * 96 * 11 * (8 : ℝ) ^ 2 * (2 * (HP.m : ℝ)) *
          (20736 * (1 + (1 / cs.lam + 306)) * HP.b) * Real.exp (-(4 * (2 : ℝ) ^ k / 2))
        = 150 ^ 2 * 96 * 11 * (8 : ℝ) ^ 2 * 2 * HP.b *
          (20736 * (1 + (1 / cs.lam + 306)) * HP.b) *
          ((4 : ℝ) ^ k * Real.exp (-(4 * (2 : ℝ) ^ k / 2))) := by
            rw [HP.hm]; ring
      _ ≤ 150 ^ 2 * 96 * 11 * (8 : ℝ) ^ 2 * 2 * HP.b *
          (62208 * HP.b / cs.lam) * 1 := by
            gcongr
      _ = 189191946240000 * (1 / cs.lam) * HP.b ^ 2 := by ring
      _ ≤ 189191946240000 * (1 / cs.lam ^ 2) * HP.b ^ 2 := by gcongr
      _ ≤ (10 : ℝ) ^ 15 / cs.lam ^ 2 * HP.b ^ 2 := by
          rw [show (10 : ℝ) ^ 15 / cs.lam ^ 2 = (10 : ℝ) ^ 15 * (1 / cs.lam ^ 2) by ring]
          gcongr; norm_num
  have ht3 : 10 * (8 : ℝ) ^ 2 * (2 * (HP.m : ℝ)) * (300 * (HP.m : ℝ)) ^ 2 *
        Real.exp (-(5 / 2 : ℝ) * HP.b) ≤ (10 : ℝ) ^ 15 / cs.lam ^ 2 * HP.b ^ 2 := by
    have hb7 : HP.b ^ 7 * Real.exp (-(5 / 2 : ℝ) * HP.b) ≤ 2000 := by
      have h1 : (5 / 14 : ℝ) * HP.b ≤ Real.exp ((5 / 14 : ℝ) * HP.b) := by
        linarith [Real.add_one_le_exp ((5 / 14 : ℝ) * HP.b)]
      have h2 : ((5 / 14 : ℝ) * HP.b) ^ 7 ≤ Real.exp ((5 / 2 : ℝ) * HP.b) := by
        calc ((5 / 14 : ℝ) * HP.b) ^ 7
            ≤ (Real.exp ((5 / 14 : ℝ) * HP.b)) ^ 7 := pow_le_pow_left₀ (by positivity) h1 7
          _ = Real.exp (7 * ((5 / 14 : ℝ) * HP.b)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
          _ = Real.exp ((5 / 2 : ℝ) * HP.b) := by ring_nf
      rw [show -(5 / 2 : ℝ) * HP.b = -((5 / 2 : ℝ) * HP.b) by ring, Real.exp_neg]
      have h3 : HP.b ^ 7 * (Real.exp ((5 / 2 : ℝ) * HP.b))⁻¹ ≤ (14 / 5 : ℝ) ^ 7 := by
        rw [mul_inv_le_iff₀ (Real.exp_pos _)]
        calc HP.b ^ 7 = (14 / 5 : ℝ) ^ 7 * ((5 / 14 : ℝ) * HP.b) ^ 7 := by ring
          _ ≤ (14 / 5 : ℝ) ^ 7 * Real.exp ((5 / 2 : ℝ) * HP.b) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
      exact h3.trans (by norm_num)
    have hm3 : (HP.m : ℝ) ^ 3 ≤ HP.b ^ 9 := by
      calc (HP.m : ℝ) ^ 3 ≤ (HP.b ^ 3) ^ 3 := pow_le_pow_left₀ (by positivity) HP.m_le_b_cube 3
        _ = HP.b ^ 9 := by ring
    calc 10 * (8 : ℝ) ^ 2 * (2 * (HP.m : ℝ)) * (300 * (HP.m : ℝ)) ^ 2 *
          Real.exp (-(5 / 2 : ℝ) * HP.b)
        = 115200000 * (HP.m : ℝ) ^ 3 * Real.exp (-(5 / 2 : ℝ) * HP.b) := by ring
      _ ≤ 115200000 * HP.b ^ 9 * Real.exp (-(5 / 2 : ℝ) * HP.b) := by gcongr
      _ = 115200000 * HP.b ^ 2 * (HP.b ^ 7 * Real.exp (-(5 / 2 : ℝ) * HP.b)) := by ring
      _ ≤ 115200000 * HP.b ^ 2 * 2000 := by gcongr
      _ = 230400000000 * 1 * HP.b ^ 2 := by ring
      _ ≤ 230400000000 * (1 / cs.lam ^ 2) * HP.b ^ 2 := by gcongr
      _ ≤ (10 : ℝ) ^ 15 / cs.lam ^ 2 * HP.b ^ 2 := by
          rw [show (10 : ℝ) ^ 15 / cs.lam ^ 2 = (10 : ℝ) ^ 15 * (1 / cs.lam ^ 2) by ring]
          gcongr; norm_num
  have hsum3 : (10 : ℝ) ^ 15 / cs.lam ^ 2 * HP.b ^ 2 + (10 : ℝ) ^ 15 / cs.lam ^ 2 * HP.b ^ 2 +
      (10 : ℝ) ^ 15 / cs.lam ^ 2 * HP.b ^ 2 ≤ (10 : ℝ) ^ 16 / cs.lam ^ 2 * HP.b ^ 2 := by
    have : (3 : ℝ) * (10 : ℝ) ^ 15 ≤ (10 : ℝ) ^ 16 := by norm_num
    calc _ = (3 * (10 : ℝ) ^ 15) * (1 / cs.lam ^ 2 * HP.b ^ 2) := by ring
      _ ≤ (10 : ℝ) ^ 16 * (1 / cs.lam ^ 2 * HP.b ^ 2) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  linarith

/-- **Regime-2 transferred `costtwo_L`** (combines `LAppSignedL.costtwo_L_gen` with
`LAppCalibration.sum_J_sq_le_transferred_high`):
`∑_r ∑_{t : B, r t = none} ‖J_t(R) L_t(M) o_t recFinal r‖² ≤ (10¹⁶ / λ²) b²`,
where `J_t(R) = transJOut ... .ref t r` with `θ = cs.lam / HP.β`. -/
theorem costtwo_L_trans (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (des : Design (TC.Dat k))
    {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hk : 2 ≤ k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : LC.PIdx k)
    (θ_h : LC.Theta2 k) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1) :
    let rf (r : SampleSeq P.L des) := recFinal P des (LC.boxA2 S p 0 H Y θ_h) VB ψ r
    ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ ω, ‖(transJOut P oL rL hoL hrL des (cs.lam / HP.β) .ref t r *ᵥ
          (LtSample P R oL rL hoL hrL des HP.a M t r *ᵥ
            (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2 ≤
      (10 : ℝ) ^ 16 / cs.lam ^ 2 * HP.b ^ 2 := by
  dsimp only
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le
    omega
  have hθ0 : 0 ≤ cs.lam / HP.β := div_nonneg cs.lam_pos.le HP.β_pos.le
  have hθ1 : cs.lam / HP.β ≤ 1 := (div_le_one HP.β_pos).2 (by linarith [HP.one_le_β])
  have hlam8 : cs.lam ≤ 1 / 8 := by linarith
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  let J_op (t : Fin P.L) (r : SampleSeq P.L des) :=
    transJOut P oL rL hoL hrL des (cs.lam / HP.β) .ref t r
  have hP_bd : ∀ t r, (cs.lam / HP.β) * (priorRegsB P des r t).card ≤ 4 ^ k / 8 := fun t r => by
    have hcard : (priorRegsB P des r t).card ≤ HP.ℓ :=
      (priorRegsB_card_le P des r t).trans hc.countB_le
    calc (cs.lam / HP.β) * ((priorRegsB P des r t).card : ℝ)
        ≤ (cs.lam / HP.β) * (HP.ℓ : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hθ0
      _ = cs.lam * 4 ^ k := by rw [HP.hℓ]; field_simp [HP.β_pos.ne']
      _ ≤ (1 / 8) * 4 ^ k := by gcongr
      _ = 4 ^ k / 8 := by ring
  have hgen := costtwo_L_gen P oL rL hoL hrL des HP hL hlam S hp H Y θ_h VB hB ψ hψ hM hM_norm
    J_op (C_J := 8) (u₀ := 4) (by norm_num) (by norm_num)
    (fun t r _ => norm_transJ_mul_op2_le ℛ hθ0 hθ1 hk
      (slotIn_notMem_priorRegsB P des r t) (ref_notMem_priorRegsB P des r t) (by simp) (hP_bd t r))
    (fun t r s ht hs _ A => commute_transJOut_ref_envRegOp_A P oL rL hoL hrL des _ ht hs r A)
    (fun t r _ A => by
      have hJ := (commute_trans_of_commute_op1 ℛ (D := .ref) (Y := .slotIn t) (P := priorRegsB P des r t)
        (E := ℛ.op1 (.slotOut t) A)
        (fun B => ℛ.op1_commute (by simp) A B)
        (fun j hj B => ℛ.op1_commute (by
          simp only [priorRegsB, priorRegs, Finset.mem_image] at hj
          rcases hj with ⟨i, _, rfl⟩; simp) A B)
        (cs.lam / HP.β)).2.2.2 (fun B => ℛ.op1_commute (by simp) A B)
      have hO : Commute (ℛ.op1 (.slotOut t) A) (ℛ.op2 .ref (.slotIn t) 1) := by
        rw [ℛ.op2_one (by simp)]
        exact (ℛ.op1_commute (by simp) A 1).mul_right (ℛ.op1_commute (by simp) A 1)
      exact (hJ.mul_right hO).symm)
  dsimp only at hgen
  refine hgen.trans ?_
  -- Bound the main sum via `sum_J_sq_le_transferred_high`.
  let rf (r : SampleSeq P.L des) := recFinal P des (LC.boxA2 S p 0 H Y θ_h) VB ψ r
  have hmain : ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ ω, ‖(J_op t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 ≤ 33 * HP.β / cs.lam := by
    have hper_r : ∀ r : SampleSeq P.L des,
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(J_op t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 ≤
        (33 * HP.β / cs.lam) * ∑ ω, ‖rf r ω‖ ^ 2 := fun r => by
      have hsq : ∀ v : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ,
          ∑ ω, ‖v ω‖ ^ 2 = (star v ⬝ᵥ v).re := fun v => by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hterm : ∀ t : Fin P.L, P.pattern t = true →
          ∑ ω, ‖(J_op t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 ≤
            (star (rf r) ⬝ᵥ
              ((transJ ℛ .ref (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β) ^ 2) *ᵥ rf r)).re :=
        fun t ht => by
          have hcOrd : Commute (ordSideOp P R k t) (J_op t r) := by
            show Commute (envRegOp t (ordPairOp (P.pattern t) 1)) (J_op t r)
            rw [ht]
            have hJ := (commute_trans_of_commute_op1 ℛ (D := .ref) (Y := .slotIn t) (P := priorRegsB P des r t)
              (fun B => commute_ordPairOp_true_op1 oL rL hoL hrL t (.slotIn t) B)
              (fun j hj B => commute_ordPairOp_true_op1 oL rL hoL hrL t j B)
              (cs.lam / HP.β)).2.2.2 (fun B => commute_ordPairOp_true_op1 oL rL hoL hrL t .ref B)
            have hO : Commute (envRegOp t (ordPairOp true 1)) (ℛ.op2 .ref (.slotIn t) 1) := by
              rw [ℛ.op2_one (by simp)]
              exact (commute_ordPairOp_true_op1 oL rL hoL hrL t .ref 1).mul_right
                (commute_ordPairOp_true_op1 oL rL hoL hrL t (.slotIn t) 1)
            exact hJ.mul_right hO
          rw [Matrix.mulVec_mulVec, ← hcOrd.eq, ← Matrix.mulVec_mulVec]
          have hord_le : ∀ v : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ,
              ∑ ω, ‖(ordSideOp P R k t *ᵥ v) ω‖ ^ 2 ≤ ∑ ω, ‖v ω‖ ^ 2 := fun v => by
            have hdiag_op : ordPairOp (k := k) (P.pattern t) (1 : CMatrix (TC.Dat k × TC.Dat k)) =
                Matrix.diagonal fun c =>
                  match ordPart c with | some (s, _, _, _) => if s = P.pattern t then 1 else 0 | none => 0 := by
              ext c₁ c₂; simp only [ordPairOp_apply, Matrix.diagonal_apply]
              by_cases hc : c₁ = c₂
              · subst hc; simp only [if_true]
                cases ordPart c₁ with
                | none => rfl
                | some p => rcases p with ⟨s, f, u, v⟩; by_cases hs : s = P.pattern t <;> simp [hs]
              · rw [if_neg hc]
                cases h1 : ordPart c₁ with
                | none => rfl
                | some p₁ =>
                  rcases p₁ with ⟨s₁, f₁, u₁, v₁⟩
                  cases h2 : ordPart c₂ with
                  | none => rfl
                  | some p₂ =>
                    rcases p₂ with ⟨s₂, f₂, u₂, v₂⟩
                    simp only [Matrix.one_apply, Prod.mk.injEq]
                    split_ifs with hcond heq
                    · exfalso; apply hc
                      have hpeq : (s₁, f₁, u₁, v₁) = (s₂, f₂, u₂, v₂) := by
                        rcases hcond with ⟨hs1, hs2, hf⟩; rcases heq with ⟨hu, hv⟩
                        subst hs1; subst hs2; subst hf; subst hu; subst hv; rfl
                      exact ordPart_eq_some_inj (hpeq ▸ h1) h2
                    · rfl
                    · rfl
            rw [ordSideOp, hdiag_op, envRegOp_diagonal_eq]
            refine Finset.sum_le_sum fun ω _ => ?_
            rw [Matrix.mulVec_diagonal]
            cases ordPart (ω.2.2 t) with
            | none => simp
            | some p => rcases p with ⟨s, f, u, w⟩; by_cases hs : s = P.pattern t <;> simp [hs]
          refine (hord_le (J_op t r *ᵥ rf r)).trans ?_
          rw [hsq]
          have hJ_herm := transJ_mul_op2_isHermitian ℛ (slotIn_notMem_priorRegsB P des r t)
            (ref_notMem_priorRegsB P des r t) (by simp) (cs.lam / HP.β)
          have hJ_sq : (J_op t r)ᴴ * J_op t r ≤
              transJ ℛ .ref (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β) ^ 2 := by
            have hJ_eq : J_op t r =
                transJ ℛ .ref (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β) *
                  ℛ.op2 .ref (.slotIn t) 1 := rfl
            rw [hJ_eq, hJ_herm.eq]
            set T := transJ ℛ .ref (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β)
            set Q := ℛ.op2 .ref (.slotIn t) 1
            have hTh := transJ_isHermitian ℛ (slotIn_notMem_priorRegsB P des r t)
              (ref_notMem_priorRegsB P des r t) (by simp) (cs.lam / HP.β)
            have hQh : Qᴴ = Q := (ℛ.op2_isHermitian (by simp) Matrix.isHermitian_one).eq
            have hQp : Q * Q = Q := by rw [← ℛ.op2_mul (by simp), Matrix.mul_one]
            have hTQ : Commute T Q := by
              have h := hJ_herm.eq
              rw [Matrix.conjTranspose_mul, hQh, hTh.eq] at h; exact h.symm
            have hprod : (T * Q) * (T * Q) = T * Q * T := by
              calc (T * Q) * (T * Q) = T * (Q * T) * Q := by simp only [Matrix.mul_assoc]
                _ = T * (T * Q) * Q := by rw [hTQ.symm.eq]
                _ = T * T * (Q * Q) := by simp only [Matrix.mul_assoc]
                _ = T * T * Q := by rw [hQp]
                _ = T * (T * Q) := by simp only [Matrix.mul_assoc]
                _ = T * (Q * T) := by rw [hTQ.eq]
                _ = T * Q * T := (Matrix.mul_assoc T Q T).symm
            rw [hprod, sq, Matrix.le_iff]
            have h1Q : (1 - Q).PosSemidef := by
              have hh := Matrix.posSemidef_conjTranspose_mul_self (1 - Q)
              have heq : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
                rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQh,
                  Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hQp,
                  Matrix.one_mul]
                abel
              rwa [heq] at hh
            have heq : T * T - T * Q * T = Tᴴ * (1 - Q) * T := by
              rw [hTh.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
            rw [heq]; exact h1Q.conjTranspose_mul_mul_same T
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            ← Matrix.dotProduct_mulVec]
          have hpsd := Matrix.le_iff.1 hJ_sq
          have hnn := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg (rf r))).1
          simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hnn
          exact sub_nonneg.mp hnn
      calc ∑ t ∈ unsampB P des r, ∑ ω, ‖(J_op t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2
          ≤ ∑ t ∈ unsampB P des r,
              (star (rf r) ⬝ᵥ
                ((transJ ℛ .ref (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β) ^ 2) *ᵥ rf r)).re :=
            Finset.sum_le_sum fun t ht => hterm t (Finset.mem_filter.1 ht).2.1
        _ = (star (rf r) ⬝ᵥ
              ((∑ t ∈ unsampB P des r,
                transJ ℛ .ref (.slotIn t) (priorRegs (unsampB P des r) TC.Addr.slotIn t)
                  (cs.lam / HP.β) ^ 2) *ᵥ rf r)).re := by
            rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
            rfl
        _ ≤ (star (rf r) ⬝ᵥ ((((33 * HP.β / cs.lam : ℝ) : ℂ) • (1 : CMatrix _)) *ᵥ rf r)).re := by
            have hsum_le := sum_J_sq_le_transferred_high HP hc ℛ (unsampB P des r)
              (fun t ht => (Finset.mem_filter.1 ht).2.1) hlam8 hk
            have hpsd := Matrix.le_iff.1 hsum_le
            have hnn := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg (rf r))).1
            simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hnn
            exact sub_nonneg.mp hnn
        _ = (33 * HP.β / cs.lam) * ∑ ω, ‖rf r ω‖ ^ 2 := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
              Complex.re_ofReal_mul, ← hsq]
    calc ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ ω, ‖(J_op t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2
        ≤ ∑ r, (33 * HP.β / cs.lam) * ∑ ω, ‖rf r ω‖ ^ 2 :=
          Finset.sum_le_sum fun r _ => hper_r r
      _ = (33 * HP.β / cs.lam) * ∑ r, ∑ ω, ‖rf r ω‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = 33 * HP.β / cs.lam := by
          have hA := LC.boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) H Y θ_h
          have hsum1 : ∑ r, ∑ ω, ‖rf r ω‖ ^ 2 = 1 := by
            have hd := devMass_sum P (sampleDevice P.L des) (LC.boxA2 S p 0 H Y θ_h) VB hA hB ψ
            rw [hψ] at hd
            simpa only [rf, recFinal, devMass] using hd
          rw [hsum1, mul_one]
  have hc_nn : 0 ≤ (150 : ℝ) ^ 2 * (20736 * (1 + (1 / cs.lam + 306)) * HP.b * 4 ^ 2) := by
    have := cs.lam_pos; have := HP.b_pos; positivity
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hmain hc_nn) le_rfl) le_rfl).trans ?_
  exact costtwo_L_trans_arith HP hlam

/-- **Prefix-history form of `costtwo_L_trans`** (matches `LAppSignedL.costtwo_L_prefix`):
`∑_t ‖J_t(R) L_t(M) ξ(t)‖₂² ≤ 2 * ((10¹⁶ / λ²) b²)`. -/
theorem costtwo_L_trans_prefix (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k))
    {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hk : 2 ≤ k)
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
        ∑ ω, ‖((transJ ℛ_pre .ref (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β) *
              ℛ_pre.op2 .ref (.slotIn t) 1) *ᵥ
          (LtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern HP.a M t r *ᵥ
            ξ t r)) ω‖ ^ 2 ≤
      2 * ((10 : ℝ) ^ 16 / cs.lam ^ 2 * HP.b ^ 2) := by
  dsimp only
  have hA := LC.boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) H Y θ_h
  let VA := LC.boxA2 S p 0 H Y θ_h
  let oE := TC.Lens.empty (α := Out × P.Junk) (V := TC.Dat k)
  let hoE := TC.Lens.Lawful.empty (α := Out × P.Junk) (V := TC.Dat k)
  let ℛ₀ := TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL
  let ℛ_pre := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
    (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL TC.Lens.Lawful.empty hrL
  let ℛ_out := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oE rL hoE hrL
  let LtRef' (t : Fin P.L) (r : SampleSeq P.L des) :
      CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r s = none),
      (2 : ℂ) • (envRegOpRE (R := R) s (ordSignOp k) *
        envRegOpRE (R := R) s (ordPairOp (P.pattern s) 1) *
        ℛ₀.op1 (.slotIn s) (Ui des P.pattern HP.a s r M) *
        EstSample ℛ₀ des P.pattern HP.a s t r)
  let Z (t : Fin P.L) (r : SampleSeq P.L des) :
      CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    transJRef P rL hrL des (cs.lam / HP.β) t r * LtRef' t r *
      envRegOpRE (R := R) t (ordPairOp (P.pattern t) 1)
  have hZ_out : ∀ t r, liftRE P (Z t r) =
      transJOut P oE rL hoE hrL des (cs.lam / HP.β) .ref t r *
        LtSample P R oE rL hoE hrL des HP.a M t r * ordSideOp P R k t := fun t r => by
    have hLt_eq : liftRE P (LtRef' t r) = LtSample P R oE rL hoE hrL des HP.a M t r := by
      simp only [LtRef', lift_sum_RE, liftRE_smul, liftRE_mul, lift_envRegOpRE, LtSample, LtCfg,
        slotSignOpCfg]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1; congr 1
      · congr 1; exact liftRE_op1_of_ne_out P oE rL hoE hrL (a := .slotIn s) (by simp) _
      · dsimp only [EstSample, sampleE, ℛ₀]
        simp only [liftRE_mul,
          liftRE_op1_of_ne_out P oE rL hoE hrL (a := .slotOut s) (by simp),
          liftRE_bellAt_of_ne_out P oE rL hoE hrL (a := .slotOut s) (b := .slotOut t) (by simp) (by simp)]
    dsimp only [Z]
    rw [liftRE_mul, liftRE_mul, lift_transJRef, hLt_eq, lift_envRegOpRE]
    rfl
  have hZ_pre : ∀ t r, liftRunRE P (Z t r) =
      (transJ ℛ_pre .ref (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β) *
          ℛ_pre.op2 .ref (.slotIn t) 1) *
        LtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern HP.a M t r *
        envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) := by
    intro t r
    have hrun_op1 : ∀ {a : TC.Addr P.L}, a ≠ .out → ∀ A : CMatrix (TC.Dat k),
        liftRunRE P (ℛ₀.op1 a A) = ℛ_pre.op1 a A := fun ha A => by
      simpa [liftRunRE] using (TC.Regs.cfg_op1_of_ne_out TC.Lens.empty rL TC.Lens.Lawful.empty hrL ha A).symm
    have hrun_op2 : ∀ {a b : TC.Addr P.L}, a ≠ .out → b ≠ .out → ∀ B,
        liftRunRE P (ℛ₀.op2 a b B) = ℛ_pre.op2 a b B := fun ha hb B => by
      simpa [liftRunRE] using (TC.Regs.cfg_op2_of_ne_out TC.Lens.empty rL TC.Lens.Lawful.empty hrL ha hb B).symm
    have hrun_inv : ∀ X : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
        liftRunRE P X⁻¹ = (liftRunRE P X)⁻¹ := fun X => by
      by_cases hne : Nonempty (Fin D × P.Mem)
      · by_cases hdet : IsUnit X.det
        · exact (Matrix.inv_eq_right_inv (by rw [← liftRunRE_mul, Matrix.mul_nonsing_inv X hdet]; simp [liftRunRE, Matrix.one_kronecker_one])).symm
        · have hdet' : ¬ IsUnit (liftRunRE P X).det := by
            rw [liftRunRE, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul]; intro hu
            have hpos : 0 < Fintype.card (Fin D × P.Mem) := Fintype.card_pos_iff.2 hne
            rw [show Fintype.card (Fin D × P.Mem) = (Fintype.card (Fin D × P.Mem) - 1) + 1 by omega, pow_succ] at hu
            exact hdet (isUnit_of_mul_isUnit_right hu)
          rw [Matrix.nonsing_inv_apply_not_isUnit X hdet, Matrix.nonsing_inv_apply_not_isUnit _ hdet']
          simp [liftRunRE]
      · ext ω ω'; exact (hne ⟨ω.1⟩).elim
    have hrun_add : ∀ X Y : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
        liftRunRE P (X + Y) = liftRunRE P X + liftRunRE P Y := fun X Y => by
      ext ω ω'; simp only [liftRunRE_apply, Matrix.add_apply]; split_ifs <;> simp
    have hrun_sub : ∀ X Y : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
        liftRunRE P (X - Y) = liftRunRE P X - liftRunRE P Y := fun X Y => by
      ext ω ω'; simp only [liftRunRE_apply, Matrix.sub_apply]; split_ifs <;> simp
    have hrun_smul : ∀ (c : ℂ) (X : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
        liftRunRE P (c • X) = c • liftRunRE P X := fun c X => by
      ext ω ω'; simp only [liftRunRE_apply, Matrix.smul_apply]; split_ifs <;> simp
    have hrun_sum : ∀ {ι : Type} (s : Finset ι) (X : ι → CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
        liftRunRE P (∑ i ∈ s, X i) = ∑ i ∈ s, liftRunRE P (X i) := fun s X => by
      classical
      induction s using Finset.induction_on with
      | empty => simp [liftRunRE]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hrun_add, ih]
    have hrun_av : ∀ {a : TC.Addr P.L}, a ≠ .out → ∀ X,
        liftRunRE P (ℛ₀.avAt a X) = ℛ_pre.avAt a (liftRunRE P X) := fun ha X => by
      rw [TC.Regs.avAt_apply, TC.Regs.avAt_apply, hrun_add, hrun_smul, hrun_sum]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun v _ => ?_
        rw [hrun_sum]; refine Finset.sum_congr rfl fun w _ => ?_
        rw [liftRunRE_mul, liftRunRE_mul, hrun_op1 ha, hrun_op1 ha]
      · rw [liftRunRE_mul, liftRunRE_mul, hrun_sub, show liftRunRE P 1 = 1 by simp [liftRunRE, Matrix.one_kronecker_one], hrun_op1 ha]
    have hrun_pt : ∀ {a : TC.Addr P.L}, a ≠ .out → ∀ X,
        liftRunRE P (ℛ₀.ptAt a X) = ℛ_pre.ptAt a (liftRunRE P X) := fun ha X => by
      rw [TC.Regs.ptAt_apply, TC.Regs.ptAt_apply, hrun_add, hrun_sum]
      congr 1
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [hrun_sum]; refine Finset.sum_congr rfl fun w _ => ?_
        rw [liftRunRE_mul, liftRunRE_mul, hrun_op1 ha]
      · rw [liftRunRE_mul, liftRunRE_mul, hrun_sub, show liftRunRE P 1 = 1 by simp [liftRunRE, Matrix.one_kronecker_one], hrun_op1 ha]
    have hS : liftRunRE P (Ssum ℛ₀ (.slotIn t) (priorRegsB P des r t)) =
        Ssum ℛ_pre (.slotIn t) (priorRegsB P des r t) := by
      unfold Ssum; rw [hrun_sum]
      refine Finset.sum_congr rfl fun j hj => hrun_op2 (by simp)
        (fun he => out_notMem_priorRegsB P des r t (he ▸ hj)) _
    have hK : liftRunRE P (bellResolvent ℛ₀ (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β)) =
        bellResolvent ℛ_pre (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β) := by
      unfold bellResolvent; rw [hrun_inv, hrun_add, show liftRunRE P 1 = 1 by simp [liftRunRE, Matrix.one_kronecker_one], hrun_smul, hS]
    have hC : liftRunRE P (transferWeight ℛ₀ (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β)) =
        transferWeight ℛ_pre (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β) := by
      unfold transferWeight; rw [hrun_pt (by simp), hK]
    have hD : liftRunRE P (transDenom ℛ₀ (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β)) =
        transDenom ℛ_pre (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β) := by
      unfold transDenom; simp only [sq]
      rw [hrun_sub, liftRunRE_mul, hrun_av (by simp), hC, hrun_smul, hrun_av (by simp), liftRunRE_mul, hC]
    have hc : liftRunRE P (transNormalizer ℛ₀ (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β)) =
        transNormalizer ℛ_pre (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β) := by
      unfold transNormalizer; rw [hrun_smul, hrun_inv, hD]
    have hJ_pre : liftRunRE P (transJRef P rL hrL des (cs.lam / HP.β) t r) =
        transJ ℛ_pre .ref (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β) *
          ℛ_pre.op2 .ref (.slotIn t) 1 := by
      have h1 : liftRunRE P (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) = 1 := by
        simp [liftRunRE]
      dsimp only [transJRef, transJ]
      rw [liftRunRE_mul, liftRunRE_mul, liftRunRE_mul, liftRunRE_mul, hrun_sub, hrun_smul, h1, hc, hC]
      unfold TC.Regs.bellAt
      rw [hrun_op2 (a := .ref) (b := .slotIn t) (by simp) (by simp),
        hrun_op2 (a := .ref) (b := .slotIn t) (by simp) (by simp)]
    have hLt_pre : liftRunRE P (LtRef' t r) =
        LtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern HP.a M t r := by
      simp only [LtRef', hrun_sum, hrun_smul, liftRunRE_mul, liftRun_envRegOpRE, LtCfg, slotSignOpCfg]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1; congr 1
      · congr 1; exact hrun_op1 (a := .slotIn s) (by simp) _
      · unfold EstSample sampleE TC.Regs.bellAt
        simp only [liftRunRE_mul, hrun_op1 (a := .slotOut s) (by simp)]
        congr 1; congr 1
        exact hrun_op2 (a := .slotOut s) (b := .slotOut t) (by simp) (by simp) _
    simp only [Z, liftRunRE_mul, hJ_pre, hLt_pre, liftRun_envRegOpRE]
  have hZ_supp : ∀ (t : Fin P.L) r, SuppLERE (t : ℕ) (Z t r) := fun t r => by
    have hLt_s : SuppLERE (t : ℕ) (LtRef' t r) := suppLERE_sum _ fun s hs => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine suppLERE_smul _ (suppLERE_mul (suppLERE_mul (suppLERE_mul
        (suppLERE_mono (le_of_lt hs.2.1) (suppLERE_envRegOpRE s _))
        (suppLERE_mono (le_of_lt hs.2.1) (suppLERE_envRegOpRE s _)))
        (suppLERE_mono (le_of_lt hs.2.1) (suppLERE_op1_le P rL hrL (Or.inr ⟨s, Nat.lt_succ_self _, Or.inl rfl⟩) _)))
        ?_)
      rw [EstSample_eq_pauli_sum ℛ₀ des P.pattern HP.a (ne_of_lt hs.2.1) r]
      exact suppLERE_smul _ (suppLERE_sum _ fun Q _ =>
        suppLERE_mul
          (suppLERE_op1_le P rL hrL (Or.inr ⟨s, Nat.lt_succ_of_lt hs.2.1, Or.inr rfl⟩) _)
          (suppLERE_op1_le P rL hrL (Or.inr ⟨t, Nat.lt_succ_self _, Or.inr rfl⟩) _))
    exact suppLERE_mul (suppLERE_mul (suppLE_transJRef P rL hrL des _ t r) hLt_s)
      (suppLERE_envRegOpRE t _)
  have hZ_dep : ∀ t, Records.DependsBefore t (Z t) := fun t r r' h => by
    have hJ : transJRef P rL hrL des (cs.lam / HP.β) t r =
        transJRef P rL hrL des (cs.lam / HP.β) t r' := by
      simp only [transJRef, priorRegsB_congr P des t h]
    have hL : LtRef' t r = LtRef' t r' := by
      unfold LtRef'
      refine Finset.sum_congr (by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact and_congr_right fun _ => and_congr_right fun hlt => by rw [h s hlt]) fun s hs => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rw [show Ui des P.pattern HP.a s r M = Ui des P.pattern HP.a s r' M from
            Ui_dependsBefore des P.pattern HP.a s M r r' (fun j hj => h j (hj.trans hs.2.1)),
        show EstSample ℛ₀ des P.pattern HP.a s t r = EstSample ℛ₀ des P.pattern HP.a s t r' from
            EstSample_dependsBefore ℛ₀ des P.pattern HP.a s t r r' (fun j hj => h j (hj.trans hs.2.1))]
    simp only [Z, hJ, hL]
  have hrel : ∀ t : Fin P.L, P.pattern t = true →
      ∀ r₀ ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, t ≤ j → r j = none),
        ∑ ω, ‖((transJ ℛ_pre .ref (.slotIn t) (priorRegsB P des r₀ t) (cs.lam / HP.β) *
              ℛ_pre.op2 .ref (.slotIn t) 1) *ᵥ
          (LtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern HP.a M t r₀ *ᵥ
            (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
              (LC.slotOp P R VA VB t *ᵥ recHistory P des VA VB ψ r₀ t)))) ω‖ ^ 2 =
        2 * ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
              r t = none ∧ ∀ j : Fin P.L, (j : ℕ) < (t : ℕ) → r j = r₀ j),
            ∑ ω, ‖(transJOut P oE rL hoE hrL des (cs.lam / HP.β) .ref t r *ᵥ
              (LtSample P R oE rL hoE hrL des HP.a M t r *ᵥ
                (ordSideOp P R k t *ᵥ recFinal P des VA VB ψ r))) ω‖ ^ 2 := by
    intro t ht r₀ hr₀
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₀
    have hsq : ∀ {ι : Type} [Fintype ι] (v : ι → ℂ), ∑ ω, ‖v ω‖ ^ 2 = (star v ⬝ᵥ v).re :=
      fun v => by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hfilt_eq : Finset.univ.filter (fun r : SampleSeq P.L des =>
          r t = none ∧ ∀ j : Fin P.L, (j : ℕ) < (t : ℕ) → r j = r₀ j) =
        Finset.univ.filter (fun r : SampleSeq P.L des =>
          ∀ j : Fin P.L, (j : ℕ) < (t : ℕ) + 1 → r j = r₀ j) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hrt, hlt⟩ j hj
        by_cases hjt : j = t
        · subst hjt; rw [hrt, hr₀ j le_rfl]
        · exact hlt j (by have : (j : ℕ) ≠ t := fun he => hjt (Fin.ext he); omega)
      · intro h; exact ⟨(h t (Nat.lt_succ_self _)).trans (hr₀ t le_rfl), fun j hj => h j (by omega)⟩
    rw [hfilt_eq]
    have htail_sum :
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
              ∀ j : Fin P.L, (j : ℕ) < (t : ℕ) + 1 → r j = r₀ j),
          ∑ ω, ‖(transJOut P oE rL hoE hrL des (cs.lam / HP.β) .ref t r *ᵥ
            (LtSample P R oE rL hoE hrL des HP.a M t r *ᵥ
              (ordSideOp P R k t *ᵥ recFinal P des VA VB ψ r))) ω‖ ^ 2 =
        (star (liftRunRE P (Z t r₀) *ᵥ recHistory P des VA VB ψ r₀ ((t : ℕ) + 1)) ⬝ᵥ
          (liftRunRE P (Z t r₀) *ᵥ recHistory P des VA VB ψ r₀ ((t : ℕ) + 1))).re := by
      have h1 : ∀ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
            ∀ j : Fin P.L, (j : ℕ) < (t : ℕ) + 1 → r j = r₀ j),
          ∑ ω, ‖(transJOut P oE rL hoE hrL des (cs.lam / HP.β) .ref t r *ᵥ
            (LtSample P R oE rL hoE hrL des HP.a M t r *ᵥ
              (ordSideOp P R k t *ᵥ recFinal P des VA VB ψ r))) ω‖ ^ 2 =
          (star (liftRE P (Z t r₀) *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
            (liftRE P (Z t r₀) *ᵥ recFinal P des VA VB ψ r)).re := fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have hv : transJOut P oE rL hoE hrL des (cs.lam / HP.β) .ref t r *ᵥ
              (LtSample P R oE rL hoE hrL des HP.a M t r *ᵥ
                (ordSideOp P R k t *ᵥ recFinal P des VA VB ψ r)) =
            liftRE P (Z t r₀) *ᵥ recFinal P des VA VB ψ r := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hZ_out t r,
            hZ_dep t r r₀ fun j hj => hr j (by omega)]
        rw [hsq _, hv]
      rw [Finset.sum_congr rfl h1, ← Complex.re_sum]
      congr 1
      exact sum_inner_post_tail P des VA VB hA hB ψ ((t : ℕ) + 1) r₀ (Z t r₀) (Z t r₀)
        (fun j hj A => suppLERE_commute_envRegOp_gt P hj (hZ_supp t r₀) A)
        (fun j hj A => suppLERE_commute_envRegOp_gt P hj (hZ_supp t r₀) A)
        (fun j hj => suppLERE_commute_slotOp_gt P VA VB hj (hZ_supp t r₀))
        (fun j hj => suppLERE_commute_slotOp_gt P VA VB hj (hZ_supp t r₀))
    rw [htail_sum]
    have hhist_step : recHistory P des VA VB ψ r₀ ((t : ℕ) + 1) =
        LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) t *ᵥ
          (envRegOp t (regKraus des none) *ᵥ
            (LC.slotOp P R VA VB t *ᵥ recHistory P des VA VB ψ r₀ t)) := by
      show LC.historyWith P (devSlot P R (sampleDevice P.L des) VA VB r₀) ψ ((t : ℕ) + 1) = _
      rw [LC.historyWith, dif_pos t.2]
      change LC.midOp P R _ _ t *ᵥ (devSlot P R (sampleDevice P.L des) VA VB r₀ t *ᵥ
        recHistory P des VA VB ψ r₀ t) = _
      rw [devSlot, sampleDevice, hr₀ t le_rfl]; dsimp only
      exact congrArg _ (Matrix.mulVec_mulVec _ _ _).symm
    have hpull_mid : liftRunRE P (Z t r₀) *ᵥ (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) t *ᵥ
          (envRegOp t (regKraus des none) *ᵥ
            (LC.slotOp P R VA VB t *ᵥ recHistory P des VA VB ψ r₀ t))) =
        LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) t *ᵥ
          (liftRunRE P (Z t r₀) *ᵥ (envRegOp t (regKraus des none) *ᵥ
            (LC.slotOp P R VA VB t *ᵥ recHistory P des VA VB ψ r₀ t))) := by
      rw [Matrix.mulVec_mulVec, (liftRunRE_commute_midOp P (Z t r₀) t).eq]
      exact (Matrix.mulVec_mulVec _ _ _).symm
    rw [hhist_step, hpull_mid, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      LC.midOp_isometry, Matrix.vecMul_one]
    have hZ_k0 : liftRunRE P (Z t r₀) * envRegOp t (regKraus des none) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • liftRunRE P (Z t r₀) := by
      rw [show liftRunRE P (Z t r₀) =
          liftRunRE P (transJRef P rL hrL des (cs.lam / HP.β) t r₀ * LtRef' t r₀) *
            envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) by
          simp only [Z, liftRunRE_mul, liftRun_envRegOpRE]]
      rw [Matrix.mul_assoc, ← envRegOp_mul, ordPairOp_mul_regKraus_none, envRegOp_smul,
        Matrix.mul_smul]
    have hpull_k0 : liftRunRE P (Z t r₀) *ᵥ (envRegOp t (regKraus des none) *ᵥ
          (LC.slotOp P R VA VB t *ᵥ recHistory P des VA VB ψ r₀ t)) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
          (liftRunRE P (Z t r₀) *ᵥ (LC.slotOp P R VA VB t *ᵥ recHistory P des VA VB ψ r₀ t)) := by
      rw [Matrix.mulVec_mulVec, hZ_k0, Matrix.smul_mulVec]
    rw [hpull_k0, star_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hhalf : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast; rfl
    rw [hhalf, Complex.re_ofReal_mul, ← mul_assoc, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_mul,
      hsq, hZ_pre t r₀, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  -- Wait: rewrite `envRegOpRE_mul_aux` and `envRegOpRE_smul_aux` directly in `hZ_k0` cleanly!
  calc ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, t ≤ j → r j = none),
          ∑ ω, ‖((transJ ℛ_pre .ref (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β) *
                ℛ_pre.op2 .ref (.slotIn t) 1) *ᵥ
            (LtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern HP.a M t r *ᵥ
              (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
                (LC.slotOp P R VA VB t *ᵥ recHistory P des VA VB ψ r t)))) ω‖ ^ 2
      = 2 * ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
          ∑ r₀ ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, t ≤ j → r j = none),
            ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
                  r t = none ∧ ∀ j : Fin P.L, (j : ℕ) < (t : ℕ) → r j = r₀ j),
              ∑ ω, ‖(transJOut P oE rL hoE hrL des (cs.lam / HP.β) .ref t r *ᵥ
                (LtSample P R oE rL hoE hrL des HP.a M t r *ᵥ
                  (ordSideOp P R k t *ᵥ recFinal P des VA VB ψ r))) ω‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
        exact hrel t (Finset.mem_filter.1 ht).2 r₀ hr₀
    _ = 2 * ∑ r : SampleSeq P.L des,
          ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ ω, ‖(transJOut P oE rL hoE hrL des (cs.lam / HP.β) .ref t r *ᵥ
              (LtSample P R oE rL hoE hrL des HP.a M t r *ᵥ
                (ordSideOp P R k t *ᵥ recFinal P des VA VB ψ r))) ω‖ ^ 2 := by
        congr 1
        have hpart : ∀ t : Fin P.L,
            ∑ r₀ ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, t ≤ j → r j = none),
              ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
                    r t = none ∧ ∀ j : Fin P.L, (j : ℕ) < (t : ℕ) → r j = r₀ j),
                ∑ ω, ‖(transJOut P oE rL hoE hrL des (cs.lam / HP.β) .ref t r *ᵥ
                  (LtSample P R oE rL hoE hrL des HP.a M t r *ᵥ
                    (ordSideOp P R k t *ᵥ recFinal P des VA VB ψ r))) ω‖ ^ 2 =
            ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t = none),
              ∑ ω, ‖(transJOut P oE rL hoE hrL des (cs.lam / HP.β) .ref t r *ᵥ
                (LtSample P R oE rL hoE hrL des HP.a M t r *ᵥ
                  (ordSideOp P R k t *ᵥ recFinal P des VA VB ψ r))) ω‖ ^ 2 := fun t => by
          rw [← Finset.sum_biUnion]
          · congr 1; ext r; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨_, _, hr, _⟩; exact hr
            · intro hr
              refine ⟨fun j => if (j : ℕ) < (t : ℕ) then r j else none,
                fun j hj => by simp [Nat.not_lt_of_ge hj],
                hr, fun j hj => by simp [hj]⟩
          · intro r₁ hr₁ r₂ hr₂ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro r hr1 hr2
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
            apply hne; funext j
            by_cases hj : (j : ℕ) < (t : ℕ)
            · exact (hr1.2 j hj).symm.trans (hr2.2 j hj)
            · exact (hr₁ j (by omega)).trans (hr₂ j (by omega)).symm
        simp_rw [hpart, Finset.sum_filter]
        trans ∑ t : Fin P.L, ∑ r : SampleSeq P.L des,
            if P.pattern t = true ∧ r t = none then
              ∑ ω, ‖(transJOut P oE rL hoE hrL des (cs.lam / HP.β) .ref t r *ᵥ
                (LtSample P R oE rL hoE hrL des HP.a M t r *ᵥ
                  (ordSideOp P R k t *ᵥ recFinal P des VA VB ψ r))) ω‖ ^ 2
            else 0
        · refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : P.pattern t = true <;> simp [ht]
        · exact Finset.sum_comm
    _ ≤ 2 * ((10 : ℝ) ^ 16 / cs.lam ^ 2 * HP.b ^ 2) :=
        mul_le_mul_of_nonneg_left
          (costtwo_L_trans P oE rL hoE hrL des HP hk hc hlam S hp H Y θ_h VB hB ψ hψ hM hM_norm)
          (by norm_num)

end ProtocolTrans

end TransferredB

end

end Indefinite.LApp
