import Indefinite.LAppFirstTerm
import Indefinite.LAppDyadic
import Indefinite.LAppOrderedMass

/-!
# Retained weight `[L20]`, part A: constants, `eq:splitweights` and slices (`LAppRetainedA`)

First, self-contained part of the Tier C module `LAppRetained` (row `LAppRetained` of
Tier C outline Part 5.7, Lemma 9 chain), split at a lemma boundary
(Tier C outline 3.2).  Consumers (`LAppMeanLow`) import
only `Indefinite.LAppRetained`, which imports and re-exports this file.

**Paper.**  Appendix D (`sections/weights.tex`), opening (`eq:retained`) and subsection `app:lost`
(lines 124–141 and 210–214, `eq:splitweights`), and Appendix F (`sections/unequal.tex`, lines
80–85):
* Per pair `(s, t)` with `s ∈ slotSet P (!π)` and `t ∈ slotSet P π`, the weighted vector is
  `K_t D_R ⟨Φ|_{I_s, O_t} E_{I_s}ᵀ R_s ⟨Φ|_{F, O_s} ψ_π`, whose squared norm is
  `⟨Q_s B_t E_{st}⟩_{ψ_π}` (disjoint registers, `weighted_vector_normSq`).
* The difference between the unweighted vector `Γ_{st} D_R E_{O_t} ψ_π` and the weighted vector
  splits as `eq:splitweights`:
  `V_t† E_{I_s}ᵀ (1 - R_s) D_R (braFO_s ψ_π) + V_t† (1 - K_t) E_{I_s}ᵀ R_s D_R (braFO_s ψ_π)`.
* Exceptional-event counts for both terms (`LAppExceptional.successes_le`): at most `2 δ N`
  successful `C`-tagged returns before `s` (tail `exp(-δ N / 3)`), and at most `2 y N` active
  outward calls (`y = outLen LP π`, tail `exp(-y N / 3)`).

**Plan.**  Tier C outline Part 5.7 (row `LAppRetained`: imports `LAppFirstTerm`,
`LAppDyadic`, `LAppOrderedMass`; consumer `LAppMeanLow`), Part 3.2 (split rule), R5, R21;
lower-bound appendix outline §1.B `[L20]`, §1.F (constants order), §2.B `[L20]`, and §5.3 entry
`LAppRetained` (`weighted_vector_normSq`).

## Contents

* **Explicit constants and arithmetic (`[L20]`(3)–(4), §1.F):** `c3Ret` (`= c2Ord / 4`),
  `retTarget`, `retErrFirst`, `retErrSecond`, `retErr`, `retTail`, `retLamMax`, `retAlphaMax`,
  `nRet`, `jointRow_effMB_div_le`, `log_two_div_lam_bound`, `rpow_neg_half_mul_log_bound`,
  `dyadic_factor_le`, `retErr_le_retTarget`, `retTail_sq_le`, `ret_arith_final`.
* **Weighted vector and `eq:splitweights` (`[L20]`(1)–(2)):** `weightedVec`,
  `weightedVec_eq_Γ`, **`weighted_vector_normSq`**, `unweighted_sub_weighted_eq`, and contraction
  lemmas `norm_one_sub_RsMid_le`, `norm_one_sub_KtMid_le`, `norm_RsMid_le`, `norm_midRegs_op1_le`,
  `sum_normSq_braPair_mulVec_le_card`.
* **Return-count and outward-activation slices (`[L8]`(5)):** `activeTagLens`, `outActiveSet`,
  `outActProjEnv`, `outActProjMid`, `outActProjPsi`, `retCountMax`, `outActMax`,
  `box1_tagCIn_effect_le`, `box1_active_effect_le`, `normSq_one_sub_retCountLE_ψ_le`,
  `sum_normSq_outActProj_gt_ψ_le`.

## Conventions

* All explicit constants `retLamMax`, `retAlphaMax` are absolute (stronger than depending on
  `δ, γ`), and `nRet cs` depends only on `cs.δ, cs.γ` (`nOrd_le_nRet`), matching §1.F.
* The outward activation projectors are named `outActProjEnv`/`outActProjMid`/`outActProjPsi`
  to avoid clashing with `LAppExtract.actProj`.
* `weighted_vector_normSq` holds for `s ∈ slotSet P (!π)` and `t ∈ slotSet P π` (hence `s ≠ t`
  by `ne_of_mem_slotSet_ne`).
* `ret_arith_final` uses `U² ≤ 2 W² + 4 (retErr · R)² + 4 retTail²`: with
  `4 · 133 · retTarget² = c2Ord / 4` and `4 · (c2Ord / 16) = c2Ord / 4`, we get
  `U² ≤ 2 W² + (c2Ord / 2) π_x`, so integrating against `mu1` yields `c2Ord / 4 · π_x ≤ E[W²]`.

## Proof routes

* `jointRow_effMB_div_le`: from `1 ≤ LP.c ≤ cs.α * 2^k / 2`, `1 ≤ LP.c * 4^k`, so
  `effMB LP ≤ 2 * LP.c * 4^k ≤ cs.α * (2^k)^3`; apply `jointRow_lt` (`Cj = 32`).
* `log_two_div_lam_bound`: `log (2 / lam) = 4 * log ((2 / lam) ^ (1/4)) ≤ 4 * (2 / lam) ^ (1/4)`
  via `Real.log_le_sub_one_of_pos`, and `2^(1/4) ≤ 2`, `lam^(1/2) ≤ lam^(1/4)` for `0 < lam ≤ 1`.
* `rpow_neg_half_mul_log_bound`: `log (2^k) = 4 * log ((2^k)^(1/4)) ≤ 4 * (2^k)^(1/4)`.
* `dyadic_factor_le`: `log (2 y² / lam) = log (2 / lam) + 2 log y ≤ log (2 / lam) + 4 √y` for
  `1 ≤ y`, `0 < lam ≤ 1`; divide by `√y ≥ 1`, multiply by `√lam`, and bound `(y / 2^k)^(1/4) ≤
  α^(1/4)`.
* `retErr_le_retTarget`: bound `retErrFirst ≤ retTarget / 4` and `retErrSecond ≤ 3 * retTarget / 8`
  directly from the `min` branches of `retLamMax`, `retAlphaMax` and `max` branches of `nRet`.
* `retTail_sq_le`: `retTail² ≤ 32 n^11 (1/2)^(32 n + 1) + 18 n^8 exp(-δ 4^k / 3)`; use
  `14 k ≤ 32 * 2^k + 1` (induction) and `Real.pow_div_factorial_le_exp` at degree `6`
  (`6! * 3^6 = 524880`).
* `weightedVec_eq_Γ`: push `RsMid`, `op1 .out E₀ᵀ`, `op1 .ref D₀`, `KtMid` across `braFO s` via
  `braFO_mul_Rs`, `braFO_mul_op1_slotIn_self`, `braFO_mul_op1_of_ne`, `braFO_mul_Kt`, and fold
  `braPair t * braFO s = Γ s t` (`braPair_mul_braFO`).
* `weighted_vector_normSq`: rewrite via `weightedVec_eq_Γ`, expand `star (M *ᵥ v) ⬝ᵥ (M *ᵥ v)`,
  substitute `Γ_conjTranspose_mul_Γ`, transfer `op1 (Ireg s) E₀ᵀ` (and its adjoint) across
  `bellAt (Ireg s) (Oreg t)` to `op1 (Oreg t) E₀`, and commute the disjoint factors into
  `Qs s * Bt t * Est s t`.
* `unweighted_sub_weighted_eq`: rewrite `Γ s t * op1 .ref D₀ * op1 (Oreg t) E₀` via
  `move_E_across_bell`, `braPair_mul_braFO`, `braFO_mul_op1_ref_slotIn`, `midRegs_op1_ref_mul_out`,
  commute `op1 .ref D₀` past `op1 .out E₀ᵀ` and `RsMid s`, and apply
  `A - K A R = A (1 - R) + (1 - K) A R`.
* `box1_tagCIn_effect_le`: `tagCInLens.op 1 = tagCOutLens.op 1`, then `box1_tagCOut_effect` at
  `E = 1`.
* `box1_active_effect_le`: `activeTagLens.op 1` is diagonal `{l | l ≠ .idle}`; use
  `kraus_box1_of_ne_idle` and completeness of `box1` at `r = 1`.
* `normSq_one_sub_retCountLE_ψ_le`, `sum_normSq_outActProj_gt_ψ_le`: commute `corrLow` past
  `liftEnv`, drop fibers outside path `0` / control `orderCtrl π`, apply
  `LAppExceptional.successes_le` with `LC.basisInput_norm`, and simplify the count condition
  (`⌊2 μ⌋₊ < m → 2 μ ≤ m`).

Private helpers go in the namespace `Indefinite.LApp.LAppRetainedAux`.
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Explicit constants and arithmetic for `[L20]` -/

section Constants

/-- Absolute constant `c₃ = c₂ / 4` of `[L20]` (`eq:retained`). -/
def c3Ret : ℝ := c2Ord / 4

theorem c3Ret_eq : c3Ret = c2Ord / 4 := rfl

theorem c3Ret_pos : (0 : ℝ) < c3Ret := by
  rw [c3Ret_eq]
  linarith [c2Ord_pos]

/-- Target threshold `√(c₂ / 2128)` for `retErr` (so `4 · 133 · retTarget² = c₂ / 4`). -/
def retTarget : ℝ := Real.sqrt (c2Ord / 2128)

theorem retTarget_pos : (0 : ℝ) < retTarget :=
  Real.sqrt_pos.mpr (div_pos c2Ord_pos (by norm_num))

theorem four_mul_133_mul_retTarget_sq : 4 * 133 * retTarget ^ 2 = c2Ord / 4 := by
  rw [retTarget, Real.sq_sqrt (div_pos c2Ord_pos (by norm_num)).le]
  ring

/-- Small factor multiplying `√(∑_s ‖Q_s ψ_π‖²)` from the first term `[L18]`. -/
def retErrFirst (lam α : ℝ) (k : ℕ) : ℝ :=
  3 * Real.sqrt (lam + 32 * Real.sqrt α + 33 / (2 : ℝ) ^ k)

/-- Small factor multiplying `√(∑_s ‖Q_s ψ_π‖²)` from the second term `[L19]`. -/
def retErrSecond (lam α : ℝ) (k : ℕ) : ℝ :=
  (1 + lam) * (Real.sqrt Cd * CdSum *
    (Real.sqrt lam + Real.sqrt lam * (Real.log (2 / lam) + 4) +
      α ^ (1 / 4 : ℝ) + ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) * Real.log ((2 : ℝ) ^ k)))

/-- Combined typical-sector error factor `retErrFirst + retErrSecond`. -/
def retErr (lam α : ℝ) (k : ℕ) : ℝ :=
  retErrFirst lam α k + retErrSecond lam α k

/-- Combined atypical-sector `L²` tail from `[L8]`(5), `[L9]` and dyadic `[L9]`. -/
def retTail (δ : ℝ) (k : ℕ) : ℝ :=
  4 * Real.sqrt (((2 : ℝ) ^ k) ^ 11 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) +
    3 * Real.sqrt (((2 : ℝ) ^ k) ^ 8 * Real.exp (-(δ * (4 : ℝ) ^ k / 3)))

/-- Explicit upper bound on `cs.lam` for `[L20]`. -/
def retLamMax : ℝ :=
  min (1 / 4) (min ((retTarget / 12) ^ 2 / 3)
    ((retTarget / (10 * Real.sqrt Cd * CdSum * 13)) ^ 4))

theorem retLamMax_pos : (0 : ℝ) < retLamMax := by
  have hT := retTarget_pos
  have hC := Real.sqrt_pos.mpr Cd_pos
  have hS := CdSum_pos
  unfold retLamMax
  refine lt_min (by norm_num) (lt_min (by positivity) (by positivity))

theorem retLamMax_le_quarter : retLamMax ≤ 1 / 4 :=
  min_le_left _ _

/-- Explicit upper bound on `cs.α` for `[L20]`. -/
def retAlphaMax : ℝ :=
  min 1 (min ((retLamMax / 32) ^ 2) ((retTarget / (10 * Real.sqrt Cd * CdSum)) ^ 4))

theorem retAlphaMax_pos : (0 : ℝ) < retAlphaMax := by
  have hT := retTarget_pos
  have hL := retLamMax_pos
  have hC := Real.sqrt_pos.mpr Cd_pos
  have hS := CdSum_pos
  unfold retAlphaMax
  refine lt_min one_pos (lt_min (by positivity) (by positivity))

theorem retAlphaMax_le_one : retAlphaMax ≤ 1 :=
  min_le_left _ _

/-- Explicit dimension threshold `n₀(δ, γ)` for `[L20]` (depends only on `cs.δ, cs.γ`). -/
def nRet (cs : TC.LowConsts) : ℕ :=
  max (nOrd cs)
    (max ⌈33 / retLamMax⌉₊
      (max ⌈(40 * Real.sqrt Cd * CdSum / retTarget) ^ 4⌉₊
        (max ⌈1024 / (c2Ord * cs.δ)⌉₊ ⌈576 * 524880 / (c2Ord * cs.δ ^ 7)⌉₊)))

theorem nOrd_le_nRet (cs : TC.LowConsts) : nOrd cs ≤ nRet cs :=
  le_max_left _ _

theorem jointRow_effMB_div_le {cs : TC.LowConsts} {k : ℕ} (LP : TC.LowParams cs k) :
    (jointRow (2 ^ k) (effMB LP) : ℝ) / (4 : ℝ) ^ k ≤
      32 * Real.sqrt cs.α + 33 / (2 : ℝ) ^ k := by
  have hn1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hN : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have hNpos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hc1 : (1 : ℝ) ≤ LP.c * (4 : ℝ) ^ k :=
    one_le_mul_of_one_le_of_one_le LP.one_le_c (one_le_pow₀ (by norm_num))
  have hm_le : (effMB LP : ℝ) ≤ cs.α * ((2 : ℝ) ^ k) ^ 3 := by
    have hceil : (effMB LP : ℝ) < LP.c * (4 : ℝ) ^ k + 1 :=
      Nat.ceil_lt_add_one (by have := LP.c_pos; positivity)
    have hc_le := LP.c_le
    rw [hN] at hceil hc1
    nlinarith [sq_nonneg ((2 : ℝ) ^ k)]
  have hsqrt : Real.sqrt (((2 ^ k : ℕ) : ℝ) * (effMB LP : ℝ)) ≤ Real.sqrt cs.α * (4 : ℝ) ^ k := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    refine (Real.sqrt_le_sqrt (y := cs.α * ((4 : ℝ) ^ k) ^ 2) ?_).trans_eq ?_
    · calc (2 : ℝ) ^ k * (effMB LP : ℝ)
          ≤ (2 : ℝ) ^ k * (cs.α * ((2 : ℝ) ^ k) ^ 3) :=
            mul_le_mul_of_nonneg_left hm_le (by positivity)
        _ = cs.α * ((4 : ℝ) ^ k) ^ 2 := by rw [hN]; ring
    · rw [Real.sqrt_mul cs.α_pos.le, Real.sqrt_sq hNpos.le]
  have hjr : (jointRow (2 ^ k) (effMB LP) : ℝ) <
      32 * (Real.sqrt (((2 ^ k : ℕ) : ℝ) * (effMB LP : ℝ)) + (2 : ℝ) ^ k) + 1 := by
    have h := jointRow_lt (2 ^ k) (effMB LP)
    rw [Cj_eq, Nat.cast_ofNat] at h
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  rw [div_le_iff₀ hNpos]
  have hcalc : (32 * Real.sqrt cs.α + 33 / (2 : ℝ) ^ k) * (4 : ℝ) ^ k =
      32 * Real.sqrt cs.α * (4 : ℝ) ^ k + 33 * (2 : ℝ) ^ k := by
    rw [hN]; field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
  rw [hcalc]
  linarith

theorem log_two_div_lam_bound {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1) :
    Real.sqrt lam + Real.sqrt lam * (Real.log (2 / lam) + 4) ≤ 13 * lam ^ (1 / 4 : ℝ) := by
  have hpos : 0 < 2 / lam := div_pos two_pos hl0
  have hlog : Real.log (2 / lam) ≤ 4 * (2 / lam) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos (1 / 4 : ℝ))
    rw [Real.log_rpow hpos] at h1
    linarith
  have h2le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hlam_mul : Real.sqrt lam * (2 / lam) ^ (1 / 4 : ℝ) ≤ 2 * lam ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow two_pos.le hl0.le]
    have heq : lam ^ (1 / 2 : ℝ) * (2 ^ (1 / 4 : ℝ) / lam ^ (1 / 4 : ℝ)) =
        2 ^ (1 / 4 : ℝ) * lam ^ (1 / 4 : ℝ) := by
      rw [mul_div_assoc', mul_comm (lam ^ (1 / 2 : ℝ)), mul_div_assoc,
        ← Real.rpow_sub hl0]
      norm_num
    rw [heq]
    exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hl0.le _)
  have hsqrt_le : Real.sqrt lam ≤ lam ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hl0 hl1 (by norm_num)
  calc Real.sqrt lam + Real.sqrt lam * (Real.log (2 / lam) + 4)
      = Real.sqrt lam * Real.log (2 / lam) + 5 * Real.sqrt lam := by ring
    _ ≤ Real.sqrt lam * (4 * (2 / lam) ^ (1 / 4 : ℝ)) + 5 * Real.sqrt lam := by
        gcongr
    _ = 4 * (Real.sqrt lam * (2 / lam) ^ (1 / 4 : ℝ)) + 5 * Real.sqrt lam := by ring
    _ ≤ 4 * (2 * lam ^ (1 / 4 : ℝ)) + 5 * lam ^ (1 / 4 : ℝ) := by gcongr
    _ = 13 * lam ^ (1 / 4 : ℝ) := by ring

theorem rpow_neg_half_mul_log_bound (k : ℕ) :
    ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) * Real.log ((2 : ℝ) ^ k) ≤
      4 * ((2 : ℝ) ^ k) ^ (-(1 / 4 : ℝ)) := by
  set x : ℝ := (2 : ℝ) ^ k
  have hx : 0 < x := by positivity
  have hlog : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 4 : ℝ))
    rw [Real.log_rpow hx] at h1
    linarith
  calc x ^ (-(1 / 2 : ℝ)) * Real.log x
      ≤ x ^ (-(1 / 2 : ℝ)) * (4 * x ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx.le _)
    _ = 4 * (x ^ (-(1 / 2 : ℝ)) * x ^ (1 / 4 : ℝ)) := by ring
    _ = 4 * x ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add hx]; norm_num

theorem dyadic_factor_le {cs : TC.LowConsts} {k : ℕ} (LP : TC.LowParams cs k) (π : Bool) :
    (1 + cs.lam) * (Real.sqrt Cd * CdSum *
      (Real.sqrt cs.lam +
        Real.sqrt (cs.lam / outLen LP π) * Real.log (2 * outLen LP π ^ 2 / cs.lam) +
        (outLen LP π / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ) +
        ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) * Real.log ((2 : ℝ) ^ k))) ≤
      retErrSecond cs.lam cs.α k := by
  set y : ℝ := outLen LP π
  have hy1 : 1 ≤ y := one_le_outLen LP π
  have hy0 : 0 < y := outLen_pos LP π
  have hsqy1 : 1 ≤ Real.sqrt y := Real.one_le_sqrt.mpr hy1
  have hl0 : 0 < cs.lam := cs.lam_pos
  have hl1 : cs.lam ≤ 1 := cs.lam_le_one
  have hlog_eq : Real.log (2 * y ^ 2 / cs.lam) = Real.log (2 / cs.lam) + 2 * Real.log y := by
    have : 2 * y ^ 2 / cs.lam = (2 / cs.lam) * y ^ 2 := by ring
    rw [this, Real.log_mul (div_pos two_pos hl0).ne' (pow_pos hy0 2).ne', Real.log_pow]
    norm_num
  have hlogy : 2 * Real.log y ≤ 4 * Real.sqrt y := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy0)
    rw [Real.log_sqrt hy0.le] at h1
    linarith
  have hterm_log : Real.sqrt (cs.lam / y) * Real.log (2 * y ^ 2 / cs.lam) ≤
      Real.sqrt cs.lam * (Real.log (2 / cs.lam) + 4) := by
    rw [Real.sqrt_div hl0.le, hlog_eq]
    have hlog2 : 0 ≤ Real.log (2 / cs.lam) :=
      Real.log_nonneg ((one_le_div hl0).mpr (by linarith))
    calc Real.sqrt cs.lam / Real.sqrt y * (Real.log (2 / cs.lam) + 2 * Real.log y)
        ≤ Real.sqrt cs.lam / Real.sqrt y * (Real.log (2 / cs.lam) + 4 * Real.sqrt y) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Real.sqrt cs.lam * (Real.log (2 / cs.lam) / Real.sqrt y + 4) := by
          field_simp [(Real.sqrt_pos.mpr hy0).ne']
      _ ≤ Real.sqrt cs.lam * (Real.log (2 / cs.lam) + 4) := by
          have : Real.log (2 / cs.lam) / Real.sqrt y ≤ Real.log (2 / cs.lam) :=
            div_le_self hlog2 hsqy1
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
  have hterm_α : (y / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ) ≤ cs.α ^ (1 / 4 : ℝ) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
    have hyc : y ≤ LP.c := by cases π <;> simp [y, outLen, LP.β_le_c]
    have hc := LP.c_le
    have hpos : (0 : ℝ) ≤ cs.α * (2 : ℝ) ^ k := by have := cs.α_pos; positivity
    linarith
  unfold retErrSecond
  have hC : 0 ≤ Real.sqrt Cd * CdSum := mul_nonneg (Real.sqrt_nonneg _) CdSum_pos.le
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC) (by linarith)
  linarith

theorem retErr_le_retTarget {cs : TC.LowConsts} {k : ℕ} (hlam : cs.lam ≤ retLamMax)
    (hα : cs.α ≤ retAlphaMax) (hn : nRet cs ≤ 2 ^ k) :
    retErr cs.lam cs.α k ≤ retTarget := by
  have hT : 0 < retTarget := retTarget_pos
  have hC : 0 < Real.sqrt Cd * CdSum := mul_pos (Real.sqrt_pos.mpr Cd_pos) CdSum_pos
  have hL : 0 < retLamMax := retLamMax_pos
  have hn_real : (nRet cs : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hn
  have hlam1 : cs.lam ≤ (retTarget / 12) ^ 2 / 3 :=
    hlam.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlam2 : cs.lam ≤ (retTarget / (10 * Real.sqrt Cd * CdSum * 13)) ^ 4 :=
    hlam.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlam_q : cs.lam ≤ 1 / 4 := hlam.trans retLamMax_le_quarter
  have hα1 : cs.α ≤ (retLamMax / 32) ^ 2 :=
    hα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα2 : cs.α ≤ (retTarget / (10 * Real.sqrt Cd * CdSum)) ^ 4 :=
    hα.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hn1 : 33 / retLamMax ≤ (2 : ℝ) ^ k := by
    have h1 : ⌈33 / retLamMax⌉₊ ≤ nRet cs := (le_max_left _ _).trans (le_max_right _ _)
    exact (Nat.le_ceil _).trans ((Nat.cast_le.mpr h1).trans hn_real)
  have hn2 : (40 * Real.sqrt Cd * CdSum / retTarget) ^ 4 ≤ (2 : ℝ) ^ k := by
    have h1 : ⌈(40 * Real.sqrt Cd * CdSum / retTarget) ^ 4⌉₊ ≤ nRet cs :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (Nat.le_ceil _).trans ((Nat.cast_le.mpr h1).trans hn_real)
  have hfirst : retErrFirst cs.lam cs.α k ≤ retTarget / 4 := by
    unfold retErrFirst
    have hsqα : 32 * Real.sqrt cs.α ≤ retLamMax := by
      have : Real.sqrt cs.α ≤ retLamMax / 32 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, hα1⟩
      linarith
    have h33 : 33 / (2 : ℝ) ^ k ≤ retLamMax := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
      have := (div_le_iff₀ hL).mp hn1
      linarith
    have hlam_sq : retLamMax ≤ (retTarget / 12) ^ 2 / 3 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hsum : cs.lam + 32 * Real.sqrt cs.α + 33 / (2 : ℝ) ^ k ≤ (retTarget / 12) ^ 2 := by
      linarith
    have hsr : Real.sqrt (cs.lam + 32 * Real.sqrt cs.α + 33 / (2 : ℝ) ^ k) ≤ retTarget / 12 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩
    linarith
  have hsecond : retErrSecond cs.lam cs.α k ≤ 3 * retTarget / 8 := by
    unfold retErrSecond
    have hCd : 0 < Real.sqrt Cd := Real.sqrt_pos.mpr Cd_pos
    have hCs : 0 < CdSum := CdSum_pos
    have hlog := log_two_div_lam_bound cs.lam_pos cs.lam_le_one
    have hlam_r : cs.lam ^ (1 / 4 : ℝ) ≤ retTarget / (10 * Real.sqrt Cd * CdSum * 13) := by
      calc cs.lam ^ (1 / 4 : ℝ)
          ≤ ((retTarget / (10 * Real.sqrt Cd * CdSum * 13)) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow cs.lam_pos.le hlam2 (by norm_num)
        _ = retTarget / (10 * Real.sqrt Cd * CdSum * 13) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h1 : Real.sqrt cs.lam + Real.sqrt cs.lam * (Real.log (2 / cs.lam) + 4) ≤
        retTarget / (10 * Real.sqrt Cd * CdSum) := by
      have : 13 * (retTarget / (10 * Real.sqrt Cd * CdSum * 13)) =
          retTarget / (10 * Real.sqrt Cd * CdSum) := by field_simp [hCd.ne', hCs.ne']
      linarith [mul_le_mul_of_nonneg_left hlam_r (by norm_num : (0 : ℝ) ≤ 13)]
    have h2 : cs.α ^ (1 / 4 : ℝ) ≤ retTarget / (10 * Real.sqrt Cd * CdSum) := by
      calc cs.α ^ (1 / 4 : ℝ)
          ≤ ((retTarget / (10 * Real.sqrt Cd * CdSum)) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow cs.α_pos.le hα2 (by norm_num)
        _ = retTarget / (10 * Real.sqrt Cd * CdSum) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h3 : ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) * Real.log ((2 : ℝ) ^ k) ≤
        retTarget / (10 * Real.sqrt Cd * CdSum) := by
      refine (rpow_neg_half_mul_log_bound k).trans ?_
      have hbase_le : 40 * Real.sqrt Cd * CdSum / retTarget ≤ ((2 : ℝ) ^ k) ^ (1 / 4 : ℝ) := by
        calc 40 * Real.sqrt Cd * CdSum / retTarget
            = ((40 * Real.sqrt Cd * CdSum / retTarget) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ ((2 : ℝ) ^ k) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hn2 (by norm_num)
      have hinv : ((2 : ℝ) ^ k) ^ (-(1 / 4 : ℝ)) ≤ retTarget / (40 * Real.sqrt Cd * CdSum) := by
        rw [Real.rpow_neg (by positivity)]
        refine (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos (by positivity) _)).mpr ?_
        calc (1 : ℝ) = (40 * Real.sqrt Cd * CdSum / retTarget) *
              (retTarget / (40 * Real.sqrt Cd * CdSum)) := by field_simp [hT.ne', hCd.ne', hCs.ne']
          _ ≤ ((2 : ℝ) ^ k) ^ (1 / 4 : ℝ) * (retTarget / (40 * Real.sqrt Cd * CdSum)) :=
              mul_le_mul_of_nonneg_right hbase_le (by positivity)
          _ = (retTarget / (40 * Real.sqrt Cd * CdSum)) * ((2 : ℝ) ^ k) ^ (1 / 4 : ℝ) := mul_comm _ _
      have heq : 4 * (retTarget / (40 * Real.sqrt Cd * CdSum)) =
          retTarget / (10 * Real.sqrt Cd * CdSum) := by field_simp [hCd.ne', hCs.ne']; ring
      linarith
    have hsum : Real.sqrt cs.lam + Real.sqrt cs.lam * (Real.log (2 / cs.lam) + 4) +
        cs.α ^ (1 / 4 : ℝ) + ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) * Real.log ((2 : ℝ) ^ k) ≤
        3 * retTarget / (10 * Real.sqrt Cd * CdSum) := by
      have : 3 * (retTarget / (10 * Real.sqrt Cd * CdSum)) =
          3 * retTarget / (10 * Real.sqrt Cd * CdSum) := by ring
      linarith
    calc (1 + cs.lam) * (Real.sqrt Cd * CdSum *
            (Real.sqrt cs.lam + Real.sqrt cs.lam * (Real.log (2 / cs.lam) + 4) +
              cs.α ^ (1 / 4 : ℝ) + ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) * Real.log ((2 : ℝ) ^ k)))
        ≤ (5 / 4) * (Real.sqrt Cd * CdSum * (3 * retTarget / (10 * Real.sqrt Cd * CdSum))) := by
          refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hsum hC.le) ?_ (by norm_num)
          have hlog2 : 0 ≤ Real.log (2 / cs.lam) :=
            Real.log_nonneg ((one_le_div cs.lam_pos).mpr (by linarith [cs.lam_le_one]))
          have hlogn : 0 ≤ Real.log ((2 : ℝ) ^ k) :=
            Real.log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
          have := cs.lam_pos.le; have := cs.α_pos.le
          positivity
      _ = 3 * retTarget / 8 := by
          have hCd : Real.sqrt Cd ≠ 0 := (Real.sqrt_pos.mpr Cd_pos).ne'
          have hCs : CdSum ≠ 0 := CdSum_pos.ne'
          field_simp [hCd, hCs]; ring
  unfold retErr
  linarith

theorem retTail_sq_le {cs : TC.LowConsts} {k : ℕ} (hn : nRet cs ≤ 2 ^ k) :
    retTail cs.δ k ^ 2 ≤ (c2Ord / 16) * (cs.δ / (4 : ℝ) ^ k) := by
  have hδ : 0 < cs.δ := cs.δ_pos
  have hc2 : 0 < c2Ord := c2Ord_pos
  have hN : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have hn_real : (nRet cs : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hn_one : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hsq : retTail cs.δ k ^ 2 ≤
      32 * ((2 : ℝ) ^ k) ^ 11 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) +
        18 * ((2 : ℝ) ^ k) ^ 8 * Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3)) := by
    unfold retTail
    set a := Real.sqrt (((2 : ℝ) ^ k) ^ 11 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1))
    set b := Real.sqrt (((2 : ℝ) ^ k) ^ 8 * Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3)))
    have ha : a ^ 2 = ((2 : ℝ) ^ k) ^ 11 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) :=
      Real.sq_sqrt (by positivity)
    have hb : b ^ 2 = ((2 : ℝ) ^ k) ^ 8 * Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3)) :=
      Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (4 * a - 3 * b)]
  have h14k : ∀ m : ℕ, 14 * m ≤ 32 * 2 ^ m + 1 := by
    intro m; induction m with
    | zero => norm_num
    | succ m ih =>
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ]; omega
  have ht1 : 32 * ((2 : ℝ) ^ k) ^ 11 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) ≤
      (c2Ord / 32) * (cs.δ / (4 : ℝ) ^ k) := by
    have hna : 1024 / (c2Ord * cs.δ) ≤ (2 : ℝ) ^ k := by
      have h1 : ⌈1024 / (c2Ord * cs.δ)⌉₊ ≤ nRet cs :=
        (le_max_left _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      exact (Nat.le_ceil _).trans ((Nat.cast_le.mpr h1).trans hn_real)
    have hpow : (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) ≤ (1 / 2 : ℝ) ^ (14 * k) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (h14k k)
    have hsimp : ((2 : ℝ) ^ k) ^ 13 * (1 / 2 : ℝ) ^ (14 * k) = ((2 : ℝ) ^ k)⁻¹ := by
      rw [← pow_mul, mul_comm k 13, one_div, inv_pow]
      have : 14 * k = 13 * k + k := by ring
      rw [this, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [show (c2Ord / 32) * (cs.δ / (4 : ℝ) ^ k) = (c2Ord * cs.δ / 32) / (4 : ℝ) ^ k by ring,
      le_div_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ k)]
    have h1024 : 1024 * ((2 : ℝ) ^ k)⁻¹ ≤ c2Ord * cs.δ := by
      have := (div_le_iff₀ (mul_pos hc2 hδ)).mp hna
      rw [mul_inv_le_iff₀ hn_pos]; linarith
    calc 32 * ((2 : ℝ) ^ k) ^ 11 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) * (4 : ℝ) ^ k
        = 32 * (((2 : ℝ) ^ k) ^ 13 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) := by rw [hN]; ring
      _ ≤ 32 * (((2 : ℝ) ^ k) ^ 13 * (1 / 2 : ℝ) ^ (14 * k)) := by gcongr
      _ = 32 * ((2 : ℝ) ^ k)⁻¹ := by rw [hsimp]
      _ = (1024 * ((2 : ℝ) ^ k)⁻¹) / 32 := by ring
      _ ≤ c2Ord * cs.δ / 32 := by linarith
  have ht2 : 18 * ((2 : ℝ) ^ k) ^ 8 * Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3)) ≤
      (c2Ord / 32) * (cs.δ / (4 : ℝ) ^ k) := by
    have hnb : 576 * 524880 / (c2Ord * cs.δ ^ 7) ≤ (2 : ℝ) ^ k := by
      have h1 : ⌈576 * 524880 / (c2Ord * cs.δ ^ 7)⌉₊ ≤ nRet cs :=
        (le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      exact (Nat.le_ceil _).trans ((Nat.cast_le.mpr h1).trans hn_real)
    have hexp_ge : (cs.δ * (4 : ℝ) ^ k / 3) ^ 6 / 720 ≤ Real.exp (cs.δ * (4 : ℝ) ^ k / 3) := by
      have := Real.pow_div_factorial_le_exp (cs.δ * (4 : ℝ) ^ k / 3) (by positivity) 6
      norm_num [Nat.factorial] at this
      exact this
    have hexp_le : Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3)) ≤
        524880 / (cs.δ ^ 6 * ((2 : ℝ) ^ k) ^ 12) := by
      rw [Real.exp_neg]
      have hpos : 0 < cs.δ ^ 6 * ((2 : ℝ) ^ k) ^ 12 / 524880 := by positivity
      have heq : (cs.δ * (4 : ℝ) ^ k / 3) ^ 6 / 720 = cs.δ ^ 6 * ((2 : ℝ) ^ k) ^ 12 / 524880 := by
        rw [hN]; ring
      rw [heq] at hexp_ge
      calc (Real.exp (cs.δ * (4 : ℝ) ^ k / 3))⁻¹
          ≤ (cs.δ ^ 6 * ((2 : ℝ) ^ k) ^ 12 / 524880)⁻¹ := inv_anti₀ hpos hexp_ge
        _ = 524880 / (cs.δ ^ 6 * ((2 : ℝ) ^ k) ^ 12) := by rw [inv_div]
    rw [show (c2Ord / 32) * (cs.δ / (4 : ℝ) ^ k) = (c2Ord * cs.δ / 32) / (4 : ℝ) ^ k by ring,
      le_div_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ k)]
    have hbd : 576 * 524880 ≤ (2 : ℝ) ^ k * (c2Ord * cs.δ ^ 7) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < c2Ord * cs.δ ^ 7)).mp hnb
    calc 18 * ((2 : ℝ) ^ k) ^ 8 * Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3)) * (4 : ℝ) ^ k
        = 18 * ((2 : ℝ) ^ k) ^ 10 * Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3)) := by rw [hN]; ring
      _ ≤ 18 * ((2 : ℝ) ^ k) ^ 10 * (524880 / (cs.δ ^ 6 * ((2 : ℝ) ^ k) ^ 12)) := by gcongr
      _ = 18 * 524880 / (cs.δ ^ 6 * ((2 : ℝ) ^ k) ^ 2) := by
          field_simp [hδ.ne', hn_pos.ne']
      _ ≤ 18 * 524880 / (cs.δ ^ 6 * (2 : ℝ) ^ k) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ ≤ c2Ord * cs.δ / 32 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  linarith

theorem ret_arith_final {cs : TC.LowConsts} {k : ℕ} {U W R pi_x : ℝ}
    (hU : 0 ≤ U)
    (hle : U ≤ W + retErr cs.lam cs.α k * R + retTail cs.δ k)
    (hR : R ^ 2 ≤ 133 * pi_x) (hpi : cs.δ / (4 : ℝ) ^ k ≤ pi_x)
    (hlam : cs.lam ≤ retLamMax) (hα : cs.α ≤ retAlphaMax) (hn : nRet cs ≤ 2 ^ k) :
    U ^ 2 ≤ 2 * W ^ 2 + (c2Ord / 2) * pi_x := by
  have herr : retErr cs.lam cs.α k ≤ retTarget := retErr_le_retTarget hlam hα hn
  have herr0 : 0 ≤ retErr cs.lam cs.α k := by
    unfold retErr retErrFirst retErrSecond
    have hlam0 := cs.lam_pos.le
    have hα0 := cs.α_pos.le
    have hlog : 0 ≤ Real.log (2 / cs.lam) :=
      Real.log_nonneg (by
        rw [one_le_div cs.lam_pos]
        linarith [cs.lam_le_one])
    have hlog2 : 0 ≤ Real.log ((2 : ℝ) ^ k) :=
      Real.log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hCd : 0 ≤ Cd := Cd_pos.le
    have hCs : 0 ≤ CdSum := CdSum_pos.le
    positivity
  have hsq1 : U ^ 2 ≤ 2 * W ^ 2 + 4 * (retErr cs.lam cs.α k * R) ^ 2 + 4 * retTail cs.δ k ^ 2 := by
    have h1 : U ^ 2 ≤ (W + (retErr cs.lam cs.α k * R + retTail cs.δ k)) ^ 2 := by
      have : U ≤ W + (retErr cs.lam cs.α k * R + retTail cs.δ k) := by linarith
      nlinarith
    nlinarith [sq_nonneg (W - (retErr cs.lam cs.α k * R + retTail cs.δ k)),
      sq_nonneg (retErr cs.lam cs.α k * R - retTail cs.δ k)]
  have hpi0 : 0 ≤ pi_x := le_trans (by have := cs.δ_pos; positivity) hpi
  have hterm1 : 4 * (retErr cs.lam cs.α k * R) ^ 2 ≤ (c2Ord / 4) * pi_x := by
    calc 4 * (retErr cs.lam cs.α k * R) ^ 2
        = 4 * (retErr cs.lam cs.α k) ^ 2 * R ^ 2 := by ring
      _ ≤ 4 * retTarget ^ 2 * (133 * pi_x) := by
          gcongr
      _ = (4 * 133 * retTarget ^ 2) * pi_x := by ring
      _ = (c2Ord / 4) * pi_x := by rw [four_mul_133_mul_retTarget_sq]
  have hterm2 : 4 * retTail cs.δ k ^ 2 ≤ (c2Ord / 4) * pi_x := by
    have ht := (retTail_sq_le hn).trans (mul_le_mul_of_nonneg_left hpi (by linarith [c2Ord_pos]))
    linarith
  linarith

end Constants

/-! ### Weighted vector, `weighted_vector_normSq` and `eq:splitweights` -/

section WeightedVec

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

variable (k κ) in
/-- **Plan `weightedVec`** (`[L20]`(1)):
`K_t D_R ⟨Φ|_{I_s, O_t} E_{I_s}ᵀ R_s ⟨Φ|_{F, O_s}` mapping `PsiCfg` to `RestCfg`. -/
def weightedVec (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) (s t : Fin P.L) :
    Matrix (RestCfg P k κ) (PsiCfg P k κ) ℂ :=
  braPair P k κ t * KtMid P k κ π θ t * (midRegs P k κ).op1 .ref D₀ *
    (midRegs P k κ).op1 .out E₀ᵀ * RsMid P k κ π lam s * braFO P k κ s

namespace LAppRetainedAux

private theorem op1_commute_of_ne {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {a b : TC.Addr L} (hab : a ≠ b) (A B : CMatrix (TC.Dat k)) :
    Commute (ℛ.op1 a A) (ℛ.op1 b B) :=
  ℛ.op1_commute hab A B

set_option maxHeartbeats 800000 in
private theorem norm_op1_le_aux {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) (a : TC.Addr L) (A : CMatrix (TC.Dat k)) :
    ‖ℛ.op1 a A‖ ≤ ‖A‖ := by
  let z : TC.Dat k := fun _ => 0
  let Base := {ω : Ω // (ℛ.lens a).get ω = some z}
  have hmulVec_eq : ∀ (x : Ω → ℂ) (ω : Ω),
      (ℛ.op1 a A *ᵥ x) ω =
        match (ℛ.lens a).get ω with
        | none => 0
        | some u => ∑ u' : TC.Dat k, A u u' * x ((ℛ.lens a).set ω u') := by
    intro x ω
    let M : Matrix Ω Ω ℂ := Matrix.of fun ω' _ => x ω'
    have h1 : (ℛ.op1 a A *ᵥ x) ω = (ℛ.op1 a A * M) ω ω := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, M, Matrix.of_apply]
    rw [h1]
    cases hω : (ℛ.lens a).get ω with
    | none => exact TC.Lens.op_mul_apply_of_get_eq_none hω A M ω
    | some u => exact TC.Lens.op_mul_apply_of_get (ℛ.lawful a) hω A M ω
  let S := Finset.univ.filter fun ω : Ω => ((ℛ.lens a).get ω).isSome
  let e : Base × TC.Dat k ≃ {ω : Ω // ω ∈ S} :=
    { toFun := fun p =>
        ⟨(ℛ.lens a).set p.1.1 p.2, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(ℛ.lawful a).get_set, p.1.2]; rfl⟩
      invFun := fun ω =>
        (⟨(ℛ.lens a).set ω.1 z, by
          have hs : ((ℛ.lens a).get ω.1).isSome := (Finset.mem_filter.1 ω.2).2
          obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hs
          rw [(ℛ.lawful a).get_set, hu]; rfl⟩,
         Option.get _ (Finset.mem_filter.1 ω.2).2)
      left_inv := fun ⟨⟨ω₀, hω₀⟩, u⟩ => by
        apply Prod.ext
        · apply Subtype.ext
          change (ℛ.lens a).set ((ℛ.lens a).set ω₀ u) z = ω₀
          rw [(ℛ.lawful a).set_set, (ℛ.lawful a).set_get ω₀ z hω₀]
        · change Option.get ((ℛ.lens a).get ((ℛ.lens a).set ω₀ u)) _ = u
          have hg : (ℛ.lens a).get ((ℛ.lens a).set ω₀ u) = some u := by
            rw [(ℛ.lawful a).get_set, hω₀]; rfl
          simp only [hg, Option.get_some]
      right_inv := fun ⟨ω, hω⟩ => by
        apply Subtype.ext
        have hs : ((ℛ.lens a).get ω).isSome := (Finset.mem_filter.1 hω).2
        change (ℛ.lens a).set ((ℛ.lens a).set ω z) (Option.get ((ℛ.lens a).get ω) hs) = ω
        rw [(ℛ.lawful a).set_set, (ℛ.lawful a).set_get ω _ (Option.some_get hs).symm] }
  have hsum_split : ∀ (f : Ω → ℝ),
      (∀ ω, (ℛ.lens a).get ω = none → f ω = 0) →
      ∑ ω : Ω, f ω = ∑ ω₀ : Base, ∑ u : TC.Dat k, f ((ℛ.lens a).set ω₀.1 u) := by
    intro f hf
    have h1 : ∑ ω : Ω, f ω = ∑ ω ∈ S, f ω := by
      refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
      intro ω _ hω
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true,
        Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hω
      exact hf ω hω
    rw [h1, ← Finset.sum_coe_sort S f, ← Equiv.sum_comp e (fun ω : {ω : Ω // ω ∈ S} => f ω.1),
      Fintype.sum_prod_type]
    rfl
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
  have hsq : ‖Matrix.toEuclideanLin (ℛ.op1 a A) x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
    have hL : ‖Matrix.toEuclideanLin (ℛ.op1 a A) x‖ ^ 2 =
        ∑ ω₀ : Base, ‖WithLp.toLp 2 (A *ᵥ fun u => x.ofLp ((ℛ.lens a).set ω₀.1 u))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hsum_split _ fun ω hω => by
        simp [Matrix.toLpLin_apply, hmulVec_eq, hω]]
      refine Finset.sum_congr rfl fun ω₀ _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hg : (ℛ.lens a).get ((ℛ.lens a).set ω₀.1 u) = some u := by
        rw [(ℛ.lawful a).get_set, ω₀.2]; rfl
      have he : (ℛ.op1 a A *ᵥ x.ofLp) ((ℛ.lens a).set ω₀.1 u) =
          (A *ᵥ fun u' => x.ofLp ((ℛ.lens a).set ω₀.1 u')) u := by
        rw [hmulVec_eq, hg]
        simp only [(ℛ.lawful a).set_set, Matrix.mulVec, dotProduct]
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, he]
    have hR : ∑ ω₀ : Base, ‖WithLp.toLp 2 (fun u => x.ofLp ((ℛ.lens a).set ω₀.1 u))‖ ^ 2 ≤
        ‖x‖ ^ 2 := by
      have hS_eq : ∑ ω₀ : Base, ‖WithLp.toLp 2 (fun u => x.ofLp ((ℛ.lens a).set ω₀.1 u))‖ ^ 2 =
          ∑ ω ∈ S, ‖x.ofLp ω‖ ^ 2 := by
        calc ∑ ω₀ : Base, ‖WithLp.toLp 2 (fun u => x.ofLp ((ℛ.lens a).set ω₀.1 u))‖ ^ 2
            = ∑ ω₀ : Base, ∑ u : TC.Dat k, ‖x.ofLp ((ℛ.lens a).set ω₀.1 u)‖ ^ 2 :=
              Finset.sum_congr rfl fun _ _ => EuclideanSpace.norm_sq_eq _
          _ = ∑ p : Base × TC.Dat k, ‖x.ofLp (e p).1‖ ^ 2 :=
              (Fintype.sum_prod_type (fun p : Base × TC.Dat k => ‖x.ofLp (e p).1‖ ^ 2)).symm
          _ = ∑ ω : {ω : Ω // ω ∈ S}, ‖x.ofLp ω.1‖ ^ 2 :=
              Equiv.sum_comp e (fun ω : {ω : Ω // ω ∈ S} => ‖x.ofLp ω.1‖ ^ 2)
          _ = ∑ ω ∈ S, ‖x.ofLp ω‖ ^ 2 := Finset.sum_coe_sort S (fun ω => ‖x.ofLp ω‖ ^ 2)
      rw [EuclideanSpace.norm_sq_eq x, hS_eq]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    calc ‖Matrix.toEuclideanLin (ℛ.op1 a A) x‖ ^ 2
        = ∑ ω₀ : Base, ‖WithLp.toLp 2 (A *ᵥ fun u => x.ofLp ((ℛ.lens a).set ω₀.1 u))‖ ^ 2 := hL
      _ ≤ ∑ ω₀ : Base, (‖A‖ * ‖WithLp.toLp 2 (fun u => x.ofLp ((ℛ.lens a).set ω₀.1 u))‖) ^ 2 := by
          refine Finset.sum_le_sum fun ω₀ _ => ?_
          have hbd := Matrix.l2_opNorm_mulVec A
            (WithLp.toLp 2 (fun u => x.ofLp ((ℛ.lens a).set ω₀.1 u)))
          exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
      _ = ‖A‖ ^ 2 * ∑ ω₀ : Base,
            ‖WithLp.toLp 2 (fun u => x.ofLp ((ℛ.lens a).set ω₀.1 u))‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
      _ ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hR (sq_nonneg _)
      _ = (‖A‖ * ‖x‖) ^ 2 := by ring
  have h1 : ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (ℛ.op1 a A)) x‖ =
      ‖Matrix.toEuclideanLin (ℛ.op1 a A) x‖ := rfl
  rw [h1]
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (ℛ.op1 a A) x),
    mul_nonneg (norm_nonneg A) (norm_nonneg x)]

private theorem commute_tagCProj_Rs {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (lam : ℝ) (s : Fin P.L) :
    Commute (tagCProj P k κ s) (Rs P k κ π lam s) :=
  weightRAt_commute_of_commute (psiRegs P k κ) (slotSet P (!π)) (psiTagProjData P k κ)
    (Ireg s) s lam (fun i => (psiTagProjData P k κ).tagC_commute_tagC s i)
    (tagCProj_commute_op1 P s)

private theorem commute_tagPProj_Rs {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (lam : ℝ) (s t : Fin P.L) :
    Commute (tagPProj P k κ t) (Rs P k κ π lam s) :=
  weightRAt_commute_of_commute (psiRegs P k κ) (slotSet P (!π)) (psiTagProjData P k κ)
    (Ireg s) s lam (fun i => tagPProj_commute_tagCProj P t i) (tagPProj_commute_op1 P t)

private theorem commute_op1_out_Rs {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (lam : ℝ) (s : Fin P.L) (A : CMatrix (TC.Dat k)) :
    Commute ((psiRegs P k κ).op1 .out A) (Rs P k κ π lam s) :=
  (weightRAt_commute_op1 (psiRegs P k κ) (slotSet P (!π)) (psiTagProjData P k κ)
    (Ireg s) s lam (by show TC.Addr.out ≠ Ireg s; intro h; cases h)
    (fun i _ => by show TC.Addr.out ≠ Ireg i; intro h; cases h) A).symm

private theorem commute_op1_ref_Rs {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (lam : ℝ) (s : Fin P.L) (A : CMatrix (TC.Dat k)) :
    Commute ((psiRegs P k κ).op1 .ref A) (Rs P k κ π lam s) :=
  (weightRAt_commute_op1 (psiRegs P k κ) (slotSet P (!π)) (psiTagProjData P k κ)
    (Ireg s) s lam (by show TC.Addr.ref ≠ Ireg s; intro h; cases h)
    (fun i _ => by show TC.Addr.ref ≠ Ireg i; intro h; cases h) A).symm

private theorem commute_op1_slotOut_Rs {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (lam : ℝ) (s t : Fin P.L) (A : CMatrix (TC.Dat k)) :
    Commute ((psiRegs P k κ).op1 (Oreg t) A) (Rs P k κ π lam s) :=
  (weightRAt_commute_op1 (psiRegs P k κ) (slotSet P (!π)) (psiTagProjData P k κ)
    (Ireg s) s lam (Ireg_ne_Oreg s t).symm (fun i _ => (Ireg_ne_Oreg i t).symm) A).symm

private theorem commute_op1_bellAt_of_ne {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {c a b : TC.Addr L} (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b)
    (A : CMatrix (TC.Dat k)) :
    Commute (ℛ.op1 c A) (ℛ.bellAt a b) := by
  have hB : LC.bellProj (TC.Dat k) =
      ∑ p : TC.Dat k × TC.Dat k, ∑ q : TC.Dat k × TC.Dat k,
        LC.bellProj (TC.Dat k) p q •
          (Matrix.single p.1 q.1 1 ⊗ₖ Matrix.single p.2 q.2 1) := by
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (x₁, x₂)]
    · rw [Finset.sum_eq_single (y₁, y₂)]
      · simp
      · rintro ⟨q₁, q₂⟩ _ hq
        by_cases h1 : q₁ = y₁
        · have h2 : q₂ ≠ y₂ := fun h2 => hq (Prod.ext h1 h2); simp [h2]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rintro ⟨p₁, p₂⟩ _ hp
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases h1 : p₁ = x₁
      · have h2 : p₂ ≠ x₂ := fun h2 => hp (Prod.ext h1 h2); simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  change Commute (ℛ.op1 c A) (ℛ.op2 a b (LC.bellProj (TC.Dat k)))
  rw [hB, ℛ.op2_sum]
  refine Commute.sum_right _ _ _ fun p _ => ?_
  rw [ℛ.op2_sum]
  refine Commute.sum_right _ _ _ fun q _ => ?_
  rw [ℛ.op2_smul, ← ℛ.op1_mul_op1 hab]
  exact ((op1_commute_of_ne ℛ hca A _).mul_right (op1_commute_of_ne ℛ hcb A _)).smul_right _

private theorem commute_inv_left {α : Type*} [Fintype α] [DecidableEq α]
    {A B : CMatrix α} (hA : IsUnit A.det) (h : Commute A B) :
    Commute A⁻¹ B := by
  change A⁻¹ * B = B * A⁻¹
  calc A⁻¹ * B = A⁻¹ * (B * (A * A⁻¹)) := by rw [Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
    _ = A⁻¹ * ((B * A) * A⁻¹) := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * ((A * B) * A⁻¹) := by rw [h.eq]
    _ = (A⁻¹ * A) * B * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = B * A⁻¹ := by rw [Matrix.nonsing_inv_mul A hA, Matrix.one_mul]

private theorem commute_Kt_of_commute_Lt {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) (t : Fin P.L) {X : CMatrix (PsiCfg P k κ)}
    (hL : ∀ j ∈ (slotSet P π).filter (· < t), Commute (Lt P k κ j) X) :
    Commute (Kt P k κ π θ t) X := by
  have hsum : Commute (1 + (θ : ℂ) • ∑ j ∈ (slotSet P π).filter (· < t), Lt P k κ j) X :=
    (Commute.one_left X).add_left ((Commute.sum_left _ _ _ hL).smul_left _)
  have hunit : IsUnit (1 + (θ : ℂ) • ∑ j ∈ (slotSet P π).filter (· < t), Lt P k κ j).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (LC.posDef_one_add_smul (Matrix.posSemidef_sum _ fun j _ =>
        weightL_posSemidef _ _ (tagPProj_isHermitian P) (tagPProj_mul_self P)
          (tagPProj_commute_op1 P) j) hθ).isUnit
  exact commute_inv_left hunit hsum

private theorem commute_Kt_op1_slotIn {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) {s : Fin P.L} (hs : s ∉ slotSet P π) (t : Fin P.L)
    (A : CMatrix (TC.Dat k)) :
    Commute (Kt P k κ π θ t) ((psiRegs P k κ).op1 (Ireg s) A) :=
  commute_Kt_of_commute_Lt P π hθ t fun j hj => by
    have hjs : s ≠ j := fun heq => hs (heq ▸ (Finset.mem_filter.mp hj).1)
    have hIj : Ireg s ≠ Ireg j := fun h => hjs (Ireg_injective h)
    exact (tagPProj_commute_op1 P j (Ireg s) A).mul_left
      (commute_op1_bellAt_of_ne (psiRegs P k κ) (by intro h; cases h) hIj
        (by intro h; cases h) A).symm

private theorem commute_Kt_op1_out {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) (t : Fin P.L) (A : CMatrix (TC.Dat k)) :
    Commute (Kt P k κ π θ t) ((psiRegs P k κ).op1 .out A) :=
  commute_Kt_of_commute_Lt P π hθ t fun j _ =>
    (tagPProj_commute_op1 P j .out A).mul_left
      (commute_op1_bellAt_of_ne (psiRegs P k κ) (by intro h; cases h) (by intro h; cases h)
        (by intro h; cases h) A).symm

private theorem commute_Kt_op1_slotOut {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) (t t' : Fin P.L) (A : CMatrix (TC.Dat k)) :
    Commute (Kt P k κ π θ t) ((psiRegs P k κ).op1 (Oreg t') A) :=
  commute_Kt_of_commute_Lt P π hθ t fun j _ =>
    (tagPProj_commute_op1 P j (Oreg t') A).mul_left
      (commute_op1_bellAt_of_ne (psiRegs P k κ) (by intro h; cases h) (by intro h; cases h)
        (by intro h; cases h) A).symm

private theorem commute_Kt_tagCProj {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) (s t : Fin P.L) :
    Commute (Kt P k κ π θ t) (tagCProj P k κ s) :=
  commute_Kt_of_commute_Lt P π hθ t fun j _ =>
    (tagPProj_commute_tagCProj P j s).mul_left
      (commute_bellAt_of_commute_op1 (psiRegs P k κ) (tagCProj_commute_op1 P s)
        (a := .ref) (b := Ireg j) (by intro h; cases h)).symm

private theorem commute_Kt_tagPProj {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) (t t' : Fin P.L) :
    Commute (Kt P k κ π θ t) (tagPProj P k κ t') :=
  commute_Kt_of_commute_Lt P π hθ t fun j _ =>
    ((psiTagProjData P k κ).tagP_commute_tagP j t').mul_left
      (commute_bellAt_of_commute_op1 (psiRegs P k κ) (tagPProj_commute_op1 P t')
        (a := .ref) (b := Ireg j) (by intro h; cases h)).symm

private theorem commute_of_commute_op1_bellAt {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {X : CMatrix Ω} {a b : TC.Addr L} (hab : a ≠ b)
    (h1 : ∀ A, Commute X (ℛ.op1 a A)) (h2 : ∀ B, Commute X (ℛ.op1 b B)) :
    Commute X (ℛ.bellAt a b) := by
  have hB : LC.bellProj (TC.Dat k) =
      ∑ p : TC.Dat k × TC.Dat k, ∑ q : TC.Dat k × TC.Dat k,
        LC.bellProj (TC.Dat k) p q •
          (Matrix.single p.1 q.1 1 ⊗ₖ Matrix.single p.2 q.2 1) := by
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (x₁, x₂)]
    · rw [Finset.sum_eq_single (y₁, y₂)]
      · simp
      · rintro ⟨q₁, q₂⟩ _ hq
        by_cases h1 : q₁ = y₁
        · have h2 : q₂ ≠ y₂ := fun h2 => hq (Prod.ext h1 h2); simp [h2]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rintro ⟨p₁, p₂⟩ _ hp
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases h1 : p₁ = x₁
      · have h2 : p₂ ≠ x₂ := fun h2 => hp (Prod.ext h1 h2); simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  change Commute X (ℛ.op2 a b (LC.bellProj (TC.Dat k)))
  rw [hB, ℛ.op2_sum]
  refine Commute.sum_right _ _ _ fun p _ => ?_
  rw [ℛ.op2_sum]
  refine Commute.sum_right _ _ _ fun q _ => ?_
  rw [ℛ.op2_smul, ← ℛ.op1_mul_op1 hab]
  exact ((h1 _).mul_right (h2 _)).smul_right _

private theorem commute_Rs_bellAt_out_slotOut {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (lam : ℝ) (s : Fin P.L) :
    Commute ((psiRegs P k κ).bellAt .out (Oreg s)) (Rs P k κ π lam s) :=
  (commute_of_commute_op1_bellAt (psiRegs P k κ) (by intro h; cases h)
    (fun A => (commute_op1_out_Rs P π lam s A).symm)
    (fun B => (commute_op1_slotOut_Rs P π lam s s B).symm)).symm

private theorem baseEnvMask_full_commute_diag {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (f : LowEnv P k κ → ℂ) :
    Commute (Matrix.diagonal f) (baseEnvMask P κ (fun _ => (SlotInsert.full : SlotInsert k))) := by
  classical
  let okSlot : Fin P.L → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ) → Prop := fun i o =>
    match P.pattern i, o with
    | false, some (.inl _) => True
    | true, some (.inr _) => True
    | _, _ => False
  have hdiag : baseEnvMask P κ (fun _ => (SlotInsert.full : SlotInsert k)) =
      Matrix.diagonal fun e : LowEnv P k κ =>
        if ∀ i : Fin P.L, okSlot i (e i) then (1 : ℂ) else 0 := by
    ext e' e
    simp only [baseEnvMask, envMaskOp, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases h : e' = e
    · subst h; rw [if_pos rfl]
      by_cases hok : ∀ i : Fin P.L, okSlot i (e' i)
      · rw [if_pos hok]
        refine Finset.prod_eq_one fun i _ => ?_
        have hi := hok i
        cases he : e' i with
        | none => rw [he] at hi; cases hpat : P.pattern i <;> simp [okSlot, hpat] at hi
        | some x =>
          rw [he] at hi
          cases x with
          | inl l => cases hpat : P.pattern i <;> simp [okSlot, hpat, SlotInsert.toLabOp] at hi ⊢
          | inr l => cases hpat : P.pattern i <;> simp [okSlot, hpat, SlotInsert.toLabOp] at hi ⊢
      · rw [if_neg hok]
        push Not at hok; obtain ⟨i, hi⟩ := hok
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        cases he : e' i with
        | none => simp
        | some x =>
          rw [he] at hi
          cases x with
          | inl l => cases hpat : P.pattern i <;> simp [okSlot, hpat] at hi ⊢
          | inr l => cases hpat : P.pattern i <;> simp [okSlot, hpat] at hi ⊢
    · rw [if_neg h]
      obtain ⟨i, hi⟩ : ∃ i, e' i ≠ e i := Function.ne_iff.mp h
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      cases h1 : e' i with
      | none => simp
      | some x =>
        cases h2 : e i with
        | none => simp
        | some y =>
          have hxy : x ≠ y := fun he => hi (by rw [h1, h2, he])
          cases x with
          | inl l₁ => cases y with
            | inl l₂ =>
              have hl : l₁ ≠ l₂ := fun he => hxy (congrArg Sum.inl he)
              cases hpat : P.pattern i <;> simp [SlotInsert.toLabOp, hl]
            | inr _ => cases hpat : P.pattern i <;> simp
          | inr l₁ => cases y with
            | inl _ => cases hpat : P.pattern i <;> simp
            | inr l₂ =>
              have hl : l₁ ≠ l₂ := fun he => hxy (congrArg Sum.inr he)
              cases hpat : P.pattern i <;> simp [SlotInsert.toLabOp, hl]
  rw [hdiag]
  change Matrix.diagonal f * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal f
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext e; exact mul_comm _ _

private theorem tagCInLens_op_one_eq_tagCOutLens_op_one {k : ℕ} {κ : Type} [DecidableEq κ] :
    (tagCInLens (k := k) (κ := κ)).op 1 = (tagCOutLens (k := k) (κ := κ)).op 1 := by
  ext l l'
  cases l <;> cases l' <;>
    simp [TC.Lens.op_apply, TC.Lens.link, tagCInLens, tagCOutLens, Matrix.one_apply]
  all_goals split_ifs <;> simp_all

private theorem weighted_gram_alg {α : Type*} [Fintype α] [DecidableEq α]
    (K D_op R E_op tc tp bQ bP bL : CMatrix α)
    (htc2 : tc * tc = tc) (htp2 : tp * tp = tp)
    (htc_tp : Commute tc tp) (htc_bQ : Commute tc bQ) (htc_bL : Commute tc bL)
    (htp_bQ : Commute tp bQ) (htp_bL : Commute tp bL) (hbP_bL : Commute bP bL)
    (htc_K : Commute tc K) (htp_K : Commute tp K) (hbP_K : Commute bP K)
    (htc_D : Commute tc D_op) (htp_D : Commute tp D_op) (hbP_D : Commute bP D_op)
    (htc_Dh : Commute tc D_opᴴ) (hbQ_Dh : Commute bQ D_opᴴ)
    (htc_Eh : Commute tc E_opᴴ) (hbQ_Eh : Commute bQ E_opᴴ)
    (htc_R : Commute tc R) (hbQ_R : Commute bQ R)
    (hbQ_K : Commute bQ K)
    (hB_Eh : Commute (D_opᴴ * K * (tp * bL) * K * D_op) E_opᴴ)
    (hB_R : Commute (D_opᴴ * K * (tp * bL) * K * D_op) R) :
    E_opᴴ * R * D_opᴴ * K * (tc * tp * bQ * bP * bL) * K * D_op * R * E_op =
      (tc * bQ) * (D_opᴴ * K * (tp * bL) * K * D_op) * (E_opᴴ * R * (tc * tp * bP) * R * E_op) := by
  have hmid : tc * tp * bQ * bP * bL = (tc * bQ) * (tp * bL) * (tc * tp * bP) := by
    symm
    calc (tc * bQ) * (tp * bL) * (tc * tp * bP)
        = tc * bQ * tp * (bL * tc) * tp * bP := by simp only [Matrix.mul_assoc]
      _ = tc * bQ * tp * tc * (bL * tp) * bP := by
          rw [← htc_bL.eq]; simp only [Matrix.mul_assoc]
      _ = tc * bQ * (tp * tc) * tp * (bL * bP) := by
          rw [← htp_bL.eq]; simp only [Matrix.mul_assoc]
      _ = tc * (bQ * tc) * tp * tp * (bP * bL) := by
          rw [← htc_tp.eq, ← hbP_bL.eq]; simp only [Matrix.mul_assoc]
      _ = (tc * tc) * bQ * (tp * tp) * bP * bL := by
          rw [← htc_bQ.eq]; simp only [Matrix.mul_assoc]
      _ = tc * (bQ * tp) * bP * bL := by
          rw [htc2, htp2]; simp only [Matrix.mul_assoc]
      _ = tc * tp * bQ * bP * bL := by
          rw [← htp_bQ.eq]; simp only [Matrix.mul_assoc]
  have hQ_Eh : Commute (tc * bQ) E_opᴴ := htc_Eh.mul_left hbQ_Eh
  have hQ_R : Commute (tc * bQ) R := htc_R.mul_left hbQ_R
  have hQ_Dh : Commute (tc * bQ) D_opᴴ := htc_Dh.mul_left hbQ_Dh
  have hQ_K : Commute (tc * bQ) K := htc_K.mul_left hbQ_K
  have hpullQ : E_opᴴ * R * D_opᴴ * K * (tc * bQ) = (tc * bQ) * (E_opᴴ * R * D_opᴴ * K) :=
    (((hQ_Eh.symm.mul_left hQ_R.symm).mul_left hQ_Dh.symm).mul_left hQ_K.symm).eq
  have hpullKD : (tc * tp * bP) * K * D_op = K * D_op * (tc * tp * bP) := by
    have hcK : Commute (tc * tp * bP) K := (htc_K.mul_left htp_K).mul_left hbP_K
    have hcD : Commute (tc * tp * bP) D_op := (htc_D.mul_left htp_D).mul_left hbP_D
    calc (tc * tp * bP) * K * D_op
        = K * ((tc * tp * bP) * D_op) := by rw [hcK.eq, Matrix.mul_assoc]
      _ = K * D_op * (tc * tp * bP) := by rw [hcD.eq]; simp only [Matrix.mul_assoc]
  have hpullER : E_opᴴ * R * (D_opᴴ * K * (tp * bL) * K * D_op) =
      (D_opᴴ * K * (tp * bL) * K * D_op) * (E_opᴴ * R) :=
    (hB_Eh.symm.mul_left hB_R.symm).eq
  calc E_opᴴ * R * D_opᴴ * K * (tc * tp * bQ * bP * bL) * K * D_op * R * E_op
      = (E_opᴴ * R * D_opᴴ * K * (tc * bQ)) * (tp * bL) * ((tc * tp * bP) * K * D_op) * R * E_op := by
        rw [hmid]; simp only [Matrix.mul_assoc]
    _ = (tc * bQ) * (E_opᴴ * R * (D_opᴴ * K * (tp * bL) * K * D_op)) * (tc * tp * bP) * R * E_op := by
        rw [hpullQ, hpullKD]; simp only [Matrix.mul_assoc]
    _ = (tc * bQ) * (D_opᴴ * K * (tp * bL) * K * D_op) * (E_opᴴ * R * (tc * tp * bP) * R * E_op) := by
        rw [hpullER]; simp only [Matrix.mul_assoc]

end LAppRetainedAux

/-- Pushing the weights across `braFO s` expresses `weightedVec` directly through `Γ_{st}`. -/
theorem weightedVec_eq_Γ {π : Bool} {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) {s : Fin P.L} (hs : s ∉ slotSet P π) (t : Fin P.L) :
    weightedVec P k κ π θ lam D₀ E₀ s t =
      Γ P k κ s t * (Kt P k κ π θ t * (psiRegs P k κ).op1 .ref D₀ *
        (psiRegs P k κ).op1 (Ireg s) E₀ᵀ * Rs P k κ π lam s) := by
  unfold weightedVec
  calc braPair P k κ t * KtMid P k κ π θ t * (midRegs P k κ).op1 .ref D₀ *
          (midRegs P k κ).op1 .out E₀ᵀ * RsMid P k κ π lam s * braFO P k κ s
      = braPair P k κ t * KtMid P k κ π θ t * (midRegs P k κ).op1 .ref D₀ *
          ((midRegs P k κ).op1 .out E₀ᵀ * braFO P k κ s) * Rs P k κ π lam s := by
        simp only [Matrix.mul_assoc]; rw [← braFO_mul_Rs P π hlam s]
    _ = braPair P k κ t * KtMid P k κ π θ t *
          ((midRegs P k κ).op1 .ref D₀ * braFO P k κ s) *
          (psiRegs P k κ).op1 (Ireg s) E₀ᵀ * Rs P k κ π lam s := by
        rw [← braFO_mul_op1_slotIn_self P s E₀ᵀ]; simp only [Matrix.mul_assoc]
    _ = braPair P k κ t * (KtMid P k κ π θ t * braFO P k κ s) *
          (psiRegs P k κ).op1 .ref D₀ * (psiRegs P k κ).op1 (Ireg s) E₀ᵀ * Rs P k κ π lam s := by
        rw [← braFO_mul_op1_of_ne P (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) D₀]
        simp only [Matrix.mul_assoc]
    _ = (braPair P k κ t * braFO P k κ s) *
          (Kt P k κ π θ t * (psiRegs P k κ).op1 .ref D₀ *
            (psiRegs P k κ).op1 (Ireg s) E₀ᵀ * Rs P k κ π lam s) := by
        rw [← braFO_mul_Kt P π hθ hs t]; simp only [Matrix.mul_assoc]
    _ = Γ P k κ s t * (Kt P k κ π θ t * (psiRegs P k κ).op1 .ref D₀ *
          (psiRegs P k κ).op1 (Ireg s) E₀ᵀ * Rs P k κ π lam s) := by
        rw [braPair_mul_braFO]

private theorem weightedVec_eq_factor {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {π : Bool} {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) {s t : Fin P.L} (hs : s ∈ slotSet P (!π)) :
    weightedVec P k κ π θ lam D₀ E₀ s t =
      Γ P k κ s t * Kt P k κ π θ t * (psiRegs P k κ).op1 .ref D₀ *
        Rs P k κ π lam s * (psiRegs P k κ).op1 (Oreg t) E₀ := by
  have hs_n : s ∉ slotSet P π := fun h => ne_of_mem_slotSet_ne (by cases π <;> simp) hs h rfl
  have hD_Ein : Commute ((psiRegs P k κ).op1 .ref D₀) ((psiRegs P k κ).op1 (Ireg s) E₀ᵀ) :=
    LAppRetainedAux.op1_commute_of_ne (psiRegs P k κ) (by intro h; cases h) _ _
  have hK_Ein : Commute (Kt P k κ π θ t) ((psiRegs P k κ).op1 (Ireg s) E₀ᵀ) :=
    LAppRetainedAux.commute_Kt_op1_slotIn P π hθ hs_n t E₀ᵀ
  have hK_Eop : Commute (Kt P k κ π θ t) ((psiRegs P k κ).op1 (Oreg t) E₀) :=
    LAppRetainedAux.commute_Kt_op1_slotOut P π hθ t t E₀
  have hD_Eop : Commute ((psiRegs P k κ).op1 .ref D₀) ((psiRegs P k κ).op1 (Oreg t) E₀) :=
    LAppRetainedAux.op1_commute_of_ne (psiRegs P k κ) (by intro h; cases h) _ _
  have hEop_R : Commute ((psiRegs P k κ).op1 (Oreg t) E₀) (Rs P k κ π lam s) :=
    LAppRetainedAux.commute_op1_slotOut_Rs P π lam s t E₀
  rw [weightedVec_eq_Γ P hθ hlam D₀ E₀ hs_n t]
  calc Γ P k κ s t * (Kt P k κ π θ t * (psiRegs P k κ).op1 .ref D₀ *
          (psiRegs P k κ).op1 (Ireg s) E₀ᵀ * Rs P k κ π lam s)
      = (Γ P k κ s t * (psiRegs P k κ).op1 (Ireg s) E₀ᵀ) *
          (Kt P k κ π θ t * (psiRegs P k κ).op1 .ref D₀ * Rs P k κ π lam s) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((psiRegs P k κ).op1 .ref D₀), hD_Ein.eq,
          Matrix.mul_assoc ((psiRegs P k κ).op1 (Ireg s) E₀ᵀ),
          ← Matrix.mul_assoc (Kt P k κ π θ t), hK_Ein.eq]
        simp only [Matrix.mul_assoc]
    _ = (Γ P k κ s t * (psiRegs P k κ).op1 (Oreg t) E₀) *
          (Kt P k κ π θ t * (psiRegs P k κ).op1 .ref D₀ * Rs P k κ π lam s) := by
        rw [move_E_across_bell]
    _ = Γ P k κ s t * Kt P k κ π θ t * (psiRegs P k κ).op1 .ref D₀ *
          Rs P k κ π lam s * (psiRegs P k κ).op1 (Oreg t) E₀ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((psiRegs P k κ).op1 (Oreg t) E₀) (Kt P k κ π θ t), hK_Eop.symm.eq,
          Matrix.mul_assoc (Kt P k κ π θ t),
          ← Matrix.mul_assoc ((psiRegs P k κ).op1 (Oreg t) E₀) ((psiRegs P k κ).op1 .ref D₀),
          hD_Eop.symm.eq, Matrix.mul_assoc ((psiRegs P k κ).op1 .ref D₀), hEop_R.eq]

private theorem wvg_comm_R_bL {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {π : Bool} (lam : ℝ) {s t : Fin P.L} (hs : s ∈ slotSet P (!π)) (ht : t ∈ slotSet P π) :
    Commute (Rs P k κ π lam s) ((psiRegs P k κ).bellAt .ref (Ireg t)) := by
  have hst : s ≠ t := ne_of_mem_slotSet_ne (by cases π <;> simp) hs ht
  exact LAppRetainedAux.commute_of_commute_op1_bellAt (psiRegs P k κ) (by intro h; cases h)
    (fun A => (LAppRetainedAux.commute_op1_ref_Rs P π lam s A).symm)
    (fun B => weightRAt_commute_op1 (psiRegs P k κ) (slotSet P (!π)) (psiTagProjData P k κ)
      (Ireg s) s lam (fun h => hst (Ireg_injective h).symm)
      (fun i hi h => (ne_of_mem_slotSet_ne (by cases π <;> simp)
        (Finset.mem_filter.mp hi).1 ht) (Ireg_injective h).symm) B)

private theorem wvg_comm_R_K {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {π : Bool} {θ lam : ℝ} (hθ : 0 ≤ θ) {s t : Fin P.L} (hs : s ∈ slotSet P (!π)) :
    Commute (Rs P k κ π lam s) (Kt P k κ π θ t) := by
  have hL : ∀ j ∈ (slotSet P π).filter (· < t), Commute (Lt P k κ j) (Rs P k κ π lam s) :=
    fun j hj => by
      have hjπ : j ∈ slotSet P π := (Finset.mem_filter.mp hj).1
      have hsj : s ≠ j := ne_of_mem_slotSet_ne (by cases π <;> simp) hs hjπ
      exact (LAppRetainedAux.commute_tagPProj_Rs P π lam s j).mul_left
        (LAppRetainedAux.commute_of_commute_op1_bellAt (psiRegs P k κ) (by intro h; cases h)
          (fun A => (LAppRetainedAux.commute_op1_ref_Rs P π lam s A).symm)
          (fun B => weightRAt_commute_op1 (psiRegs P k κ) (slotSet P (!π)) (psiTagProjData P k κ)
            (Ireg s) s lam (fun h => hsj (Ireg_injective h).symm)
            (fun i hi h => (ne_of_mem_slotSet_ne (by cases π <;> simp)
              (Finset.mem_filter.mp hi).1 hjπ) (Ireg_injective h).symm) B)).symm
  exact (LAppRetainedAux.commute_Kt_of_commute_Lt P π hθ t hL).symm

private theorem wvg_comm_tc_Eh {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (E₀ : CMatrix (TC.Dat k)) (s t : Fin P.L) :
    Commute (tagCProj P k κ s) ((psiRegs P k κ).op1 (Oreg t) E₀)ᴴ := by
  rw [TC.Regs.op1_conjTranspose]; exact tagCProj_commute_op1 P s (Oreg t) E₀ᴴ

private theorem wvg_comm_tp_Eh {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (E₀ : CMatrix (TC.Dat k)) (t : Fin P.L) :
    Commute (tagPProj P k κ t) ((psiRegs P k κ).op1 (Oreg t) E₀)ᴴ := by
  rw [TC.Regs.op1_conjTranspose]; exact tagPProj_commute_op1 P t (Oreg t) E₀ᴴ

private theorem wvg_comm_tc_Dh {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (D₀ : CMatrix (TC.Dat k)) (s : Fin P.L) :
    Commute (tagCProj P k κ s) ((psiRegs P k κ).op1 .ref D₀)ᴴ := by
  rw [TC.Regs.op1_conjTranspose]; exact tagCProj_commute_op1 P s .ref D₀ᴴ

private theorem wvg_comm_R_Dh {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (lam : ℝ) (D₀ : CMatrix (TC.Dat k)) (s : Fin P.L) :
    Commute (Rs P k κ π lam s) ((psiRegs P k κ).op1 .ref D₀)ᴴ := by
  rw [TC.Regs.op1_conjTranspose]; exact (LAppRetainedAux.commute_op1_ref_Rs P π lam s D₀ᴴ).symm

private theorem wvg_comm_Eh_Dh {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (D₀ E₀ : CMatrix (TC.Dat k)) (t : Fin P.L) :
    Commute ((psiRegs P k κ).op1 (Oreg t) E₀)ᴴ ((psiRegs P k κ).op1 .ref D₀)ᴴ := by
  rw [TC.Regs.op1_conjTranspose, TC.Regs.op1_conjTranspose]
  exact LAppRetainedAux.op1_commute_of_ne (psiRegs P k κ) (by intro h; cases h) _ _

private theorem wvg_comm_Eh_K {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {π : Bool} {θ : ℝ} (hθ : 0 ≤ θ) (E₀ : CMatrix (TC.Dat k)) (t : Fin P.L) :
    Commute ((psiRegs P k κ).op1 (Oreg t) E₀)ᴴ (Kt P k κ π θ t) := by
  rw [TC.Regs.op1_conjTranspose]
  exact (LAppRetainedAux.commute_Kt_op1_slotOut P π hθ t t E₀ᴴ).symm

private theorem wvg_comm_Eh_bQ {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (E₀ : CMatrix (TC.Dat k)) {s t : Fin P.L} (hst : s ≠ t) :
    Commute ((psiRegs P k κ).op1 (Oreg t) E₀)ᴴ ((psiRegs P k κ).bellAt .out (Oreg s)) := by
  rw [TC.Regs.op1_conjTranspose]
  exact LAppRetainedAux.commute_op1_bellAt_of_ne (psiRegs P k κ) (by intro h; cases h)
    (fun h => hst (Oreg_injective h).symm) (by intro h; cases h) E₀ᴴ

private theorem wvg_comm_Eh_bL {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (E₀ : CMatrix (TC.Dat k)) (t : Fin P.L) :
    Commute ((psiRegs P k κ).op1 (Oreg t) E₀)ᴴ ((psiRegs P k κ).bellAt .ref (Ireg t)) := by
  rw [TC.Regs.op1_conjTranspose]
  exact LAppRetainedAux.commute_op1_bellAt_of_ne (psiRegs P k κ) (by intro h; cases h)
    (by intro h; cases h) (by intro h; cases h) E₀ᴴ

private theorem wvg_comm_bQ_Dh {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (D₀ : CMatrix (TC.Dat k)) (s : Fin P.L) :
    Commute ((psiRegs P k κ).bellAt .out (Oreg s)) ((psiRegs P k κ).op1 .ref D₀)ᴴ := by
  rw [TC.Regs.op1_conjTranspose]
  exact (LAppRetainedAux.commute_op1_bellAt_of_ne (psiRegs P k κ) (by intro h; cases h)
    (by intro h; cases h) (by intro h; cases h) D₀ᴴ).symm

private theorem wvg_comm_D_Eh {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (D₀ E₀ : CMatrix (TC.Dat k)) (t : Fin P.L) :
    Commute ((psiRegs P k κ).op1 .ref D₀) ((psiRegs P k κ).op1 (Oreg t) E₀)ᴴ := by
  rw [TC.Regs.op1_conjTranspose]
  exact LAppRetainedAux.op1_commute_of_ne (psiRegs P k κ) (by intro h; cases h) _ _

private theorem wvg_hKh {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {π : Bool} {θ : ℝ} (hθ : 0 ≤ θ) (t : Fin P.L) :
    (Kt P k κ π θ t)ᴴ = Kt P k κ π θ t :=
  (weightK_isHermitian _ _ _ (tagPProj_isHermitian P) (tagPProj_mul_self P)
    (tagPProj_commute_op1 P) hθ t).eq

private theorem wvg_comm_bQ_K {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {π : Bool} {θ : ℝ} (hθ : 0 ≤ θ) (s t : Fin P.L) :
    Commute ((psiRegs P k κ).bellAt .out (Oreg s)) (Kt P k κ π θ t) :=
  (LAppRetainedAux.commute_of_commute_op1_bellAt (psiRegs P k κ)
    (by intro h; cases h) (fun A => LAppRetainedAux.commute_Kt_op1_out P π hθ t A)
    (fun B => LAppRetainedAux.commute_Kt_op1_slotOut P π hθ t s B)).symm

private theorem wvg_comm_bP_K {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {π : Bool} {θ : ℝ} (hθ : 0 ≤ θ) {s t : Fin P.L} (hs_n : s ∉ slotSet P π) :
    Commute ((psiRegs P k κ).bellAt (Ireg s) (Oreg t)) (Kt P k κ π θ t) :=
  (LAppRetainedAux.commute_of_commute_op1_bellAt (psiRegs P k κ) (Ireg_ne_Oreg s t)
    (fun A => LAppRetainedAux.commute_Kt_op1_slotIn P π hθ hs_n t A)
    (fun B => LAppRetainedAux.commute_Kt_op1_slotOut P π hθ t t B)).symm

private theorem wvg_comm_bP_bL {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {s t : Fin P.L} (hst : s ≠ t) :
    Commute ((psiRegs P k κ).bellAt (Ireg s) (Oreg t))
      ((psiRegs P k κ).bellAt .ref (Ireg t)) :=
  LAppRetainedAux.commute_of_commute_op1_bellAt (psiRegs P k κ)
    (X := (psiRegs P k κ).bellAt (Ireg s) (Oreg t)) (by intro h; cases h)
    (fun A => (LAppRetainedAux.commute_op1_bellAt_of_ne (psiRegs P k κ)
      (by intro h; cases h) (by intro h; cases h) (Ireg_ne_Oreg s t) A).symm)
    (fun B => (LAppRetainedAux.commute_op1_bellAt_of_ne (psiRegs P k κ)
      (fun h => hst (Ireg_injective h).symm) (by intro h; cases h)
      (Ireg_ne_Oreg s t) B).symm)

private theorem wvg_comm_B_Eh {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {π : Bool} {θ : ℝ} (hθ : 0 ≤ θ) (D₀ E₀ : CMatrix (TC.Dat k)) (t : Fin P.L) :
    Commute (((psiRegs P k κ).op1 .ref D₀)ᴴ * Kt P k κ π θ t *
      (tagPProj P k κ t * (psiRegs P k κ).bellAt .ref (Ireg t)) * Kt P k κ π θ t *
      (psiRegs P k κ).op1 .ref D₀) ((psiRegs P k κ).op1 (Oreg t) E₀)ᴴ :=
  ((((wvg_comm_Eh_Dh P D₀ E₀ t).symm.mul_left (wvg_comm_Eh_K P hθ E₀ t).symm).mul_left
    ((wvg_comm_tp_Eh P E₀ t).mul_left (wvg_comm_Eh_bL P E₀ t).symm)).mul_left
    (wvg_comm_Eh_K P hθ E₀ t).symm).mul_left (wvg_comm_D_Eh P D₀ E₀ t)

private theorem wvg_comm_B_R {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {π : Bool} {θ lam : ℝ} (hθ : 0 ≤ θ) (D₀ : CMatrix (TC.Dat k))
    {s t : Fin P.L} (hs : s ∈ slotSet P (!π)) (ht : t ∈ slotSet P π) :
    Commute (((psiRegs P k κ).op1 .ref D₀)ᴴ * Kt P k κ π θ t *
      (tagPProj P k κ t * (psiRegs P k κ).bellAt .ref (Ireg t)) * Kt P k κ π θ t *
      (psiRegs P k κ).op1 .ref D₀) (Rs P k κ π lam s) :=
  ((((wvg_comm_R_Dh P π lam D₀ s).symm.mul_left (wvg_comm_R_K P hθ hs).symm).mul_left
    ((LAppRetainedAux.commute_tagPProj_Rs P π lam s t).mul_left
      (wvg_comm_R_bL P lam hs ht).symm)).mul_left
    (wvg_comm_R_K P hθ hs).symm).mul_left (LAppRetainedAux.commute_op1_ref_Rs P π lam s D₀)

private theorem wvg_h_alg {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {π : Bool} {θ lam : ℝ} (hθ : 0 ≤ θ)
    (D₀ E₀ : CMatrix (TC.Dat k)) {s t : Fin P.L} (hs : s ∈ slotSet P (!π))
    (ht : t ∈ slotSet P π) :
    ((psiRegs P k κ).op1 (Oreg t) E₀)ᴴ * Rs P k κ π lam s *
        ((psiRegs P k κ).op1 .ref D₀)ᴴ * Kt P k κ π θ t *
        (tagCProj P k κ s * tagPProj P k κ t *
          (psiRegs P k κ).bellAt .out (Oreg s) *
          (psiRegs P k κ).bellAt (Ireg s) (Oreg t) *
          (psiRegs P k κ).bellAt .ref (Ireg t)) *
        Kt P k κ π θ t * (psiRegs P k κ).op1 .ref D₀ *
        Rs P k κ π lam s * (psiRegs P k κ).op1 (Oreg t) E₀ =
      (tagCProj P k κ s * (psiRegs P k κ).bellAt .out (Oreg s)) *
        (((psiRegs P k κ).op1 .ref D₀)ᴴ * Kt P k κ π θ t *
          (tagPProj P k κ t * (psiRegs P k κ).bellAt .ref (Ireg t)) *
          Kt P k κ π θ t * (psiRegs P k κ).op1 .ref D₀) *
        (((psiRegs P k κ).op1 (Oreg t) E₀)ᴴ * Rs P k κ π lam s *
          (tagCProj P k κ s * tagPProj P k κ t *
            (psiRegs P k κ).bellAt (Ireg s) (Oreg t)) *
          Rs P k κ π lam s * (psiRegs P k κ).op1 (Oreg t) E₀) := by
  have hs_n : s ∉ slotSet P π := fun h => ne_of_mem_slotSet_ne (by cases π <;> simp) hs h rfl
  have hst : s ≠ t := ne_of_mem_slotSet_ne (by cases π <;> simp) hs ht
  exact LAppRetainedAux.weighted_gram_alg
    (Kt P k κ π θ t) ((psiRegs P k κ).op1 .ref D₀) (Rs P k κ π lam s)
    ((psiRegs P k κ).op1 (Oreg t) E₀) (tagCProj P k κ s) (tagPProj P k κ t)
    ((psiRegs P k κ).bellAt .out (Oreg s)) ((psiRegs P k κ).bellAt (Ireg s) (Oreg t))
    ((psiRegs P k κ).bellAt .ref (Ireg t))
    (tagCProj_mul_self P s) (tagPProj_mul_self P t)
    (tagPProj_commute_tagCProj P t s).symm
    (commute_bellAt_of_commute_op1 (psiRegs P k κ) (tagCProj_commute_op1 P s) (by intro h; cases h))
    (commute_bellAt_of_commute_op1 (psiRegs P k κ) (tagCProj_commute_op1 P s) (by intro h; cases h))
    (commute_bellAt_of_commute_op1 (psiRegs P k κ) (tagPProj_commute_op1 P t) (by intro h; cases h))
    (commute_bellAt_of_commute_op1 (psiRegs P k κ) (tagPProj_commute_op1 P t) (by intro h; cases h))
    (wvg_comm_bP_bL P hst)
    (LAppRetainedAux.commute_Kt_tagCProj P π hθ s t).symm
    (LAppRetainedAux.commute_Kt_tagPProj P π hθ t t).symm
    (wvg_comm_bP_K P hθ hs_n)
    (tagCProj_commute_op1 P s .ref D₀)
    (tagPProj_commute_op1 P t .ref D₀)
    (LAppRetainedAux.commute_op1_bellAt_of_ne (psiRegs P k κ)
      (by intro h; cases h) (by intro h; cases h) (Ireg_ne_Oreg s t) D₀).symm
    (wvg_comm_tc_Dh P D₀ s)
    (wvg_comm_bQ_Dh P D₀ s)
    (wvg_comm_tc_Eh P E₀ s t)
    (wvg_comm_Eh_bQ P E₀ hst).symm
    (LAppRetainedAux.commute_tagCProj_Rs P π lam s)
    (LAppRetainedAux.commute_Rs_bellAt_out_slotOut P π lam s)
    (wvg_comm_bQ_K P hθ s t)
    (wvg_comm_B_Eh P hθ D₀ E₀ t)
    (wvg_comm_B_R P hθ D₀ hs ht)

private theorem weightedVec_gram_eq {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {π : Bool} {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) {s t : Fin P.L} (hs : s ∈ slotSet P (!π))
    (ht : t ∈ slotSet P π) :
    (weightedVec P k κ π θ lam D₀ E₀ s t)ᴴ * weightedVec P k κ π θ lam D₀ E₀ s t =
      Qs P k κ s * Bt P k κ π θ D₀ t * Est P k κ π lam E₀ s t := by
  have hst : s ≠ t := ne_of_mem_slotSet_ne (by cases π <;> simp) hs ht
  have hM := weightedVec_eq_factor P (κ := κ) hθ hlam D₀ E₀ (t := t) hs
  have hKh := wvg_hKh P (k := k) (κ := κ) (π := π) hθ t
  have hRh : (Rs P k κ π lam s)ᴴ = Rs P k κ π lam s := (Rs_isHermitian P π hlam s).eq
  have h_assoc1 :
      ((psiRegs P k κ).op1 (Oreg t) E₀)ᴴ * (Rs P k κ π lam s *
          (((psiRegs P k κ).op1 .ref D₀)ᴴ * (Kt P k κ π θ t * (Γ P k κ s t)ᴴ))) *
        (Γ P k κ s t * Kt P k κ π θ t * (psiRegs P k κ).op1 .ref D₀ *
          Rs P k κ π lam s * (psiRegs P k κ).op1 (Oreg t) E₀) =
      ((psiRegs P k κ).op1 (Oreg t) E₀)ᴴ * Rs P k κ π lam s *
        ((psiRegs P k κ).op1 .ref D₀)ᴴ * Kt P k κ π θ t *
        ((Γ P k κ s t)ᴴ * Γ P k κ s t) *
        Kt P k κ π θ t * (psiRegs P k κ).op1 .ref D₀ *
        Rs P k κ π lam s * (psiRegs P k κ).op1 (Oreg t) E₀ := by
    simp only [Matrix.mul_assoc]
  have h_alg := wvg_h_alg P (k := k) (κ := κ) (π := π) (lam := lam) hθ D₀ E₀ hs ht
  have h_rhs :
      (tagCProj P k κ s * (psiRegs P k κ).bellAt .out (Oreg s)) *
        (((psiRegs P k κ).op1 .ref D₀)ᴴ * Kt P k κ π θ t *
          (tagPProj P k κ t * (psiRegs P k κ).bellAt .ref (Ireg t)) *
          Kt P k κ π θ t * (psiRegs P k κ).op1 .ref D₀) *
        (((psiRegs P k κ).op1 (Oreg t) E₀)ᴴ * Rs P k κ π lam s *
          (tagCProj P k κ s * tagPProj P k κ t *
            (psiRegs P k κ).bellAt (Ireg s) (Oreg t)) *
          Rs P k κ π lam s * (psiRegs P k κ).op1 (Oreg t) E₀) =
      Qs P k κ s * Bt P k κ π θ D₀ t * Est P k κ π lam E₀ s t := by
    simp only [Qs, Bt, Est, weightB, weightL, weightEAt, weightPAt, Kt, Rs]
  rw [hM, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hKh, hRh, h_assoc1, Γ_conjTranspose_mul_Γ P hst, h_alg, h_rhs]

/-- **Plan `weighted_vector_normSq`** (`[L20]`(1)): for `s ∈ slotSet P (!π)` and
`t ∈ slotSet P π`, `‖weightedVec s t *ᵥ v‖² = ⟨Q_s B_t E_{st}⟩_v`. -/
theorem weighted_vector_normSq {π : Bool} {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) {s t : Fin P.L} (hs : s ∈ slotSet P (!π))
    (ht : t ∈ slotSet P π) (v : PsiCfg P k κ → ℂ) :
    ∑ ω'' : RestCfg P k κ, ‖(weightedVec P k κ π θ lam D₀ E₀ s t *ᵥ v) ω''‖ ^ 2 =
      (star v ⬝ᵥ
        ((Qs P k κ s * Bt P k κ π θ D₀ t * Est P k κ π lam E₀ s t) *ᵥ v)).re := by
  have hG := weightedVec_gram_eq P (κ := κ) hθ hlam D₀ E₀ hs ht
  rw [← hG, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
    star_star, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun ω'' _ => ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- **Eq. `eq:splitweights`** (`weights.tex` lines 130–133): for `s ∈ slotSet P (!π)` and
`t ∈ slotSet P π`, the unweighted minus weighted operator splits into the `1 - R_s` term
(`LAppFirstTerm`) and the `1 - K_t` term (`LAppDyadic`). -/
theorem unweighted_sub_weighted_eq {π : Bool} {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) {s t : Fin P.L} (hs : s ∈ slotSet P (!π))
    (ht : t ∈ slotSet P π) :
    Γ P k κ s t * (psiRegs P k κ).op1 .ref D₀ * (psiRegs P k κ).op1 (Oreg t) E₀ -
        weightedVec P k κ π θ lam D₀ E₀ s t =
      braPair P k κ t * (midRegs P k κ).op1 .out E₀ᵀ * (1 - RsMid P k κ π lam s) *
          (midRegs P k κ).op1 .ref D₀ * braFO P k κ s +
        braPair P k κ t * (1 - KtMid P k κ π θ t) * (midRegs P k κ).op1 .out E₀ᵀ *
          RsMid P k κ π lam s * (midRegs P k κ).op1 .ref D₀ * braFO P k κ s := by
  have hDE : Commute ((midRegs P k κ).op1 .ref D₀) ((midRegs P k κ).op1 .out E₀ᵀ) :=
    LAppRetainedAux.op1_commute_of_ne (midRegs P k κ) (by intro h; cases h) _ _
  have hDR : Commute ((midRegs P k κ).op1 .ref D₀) (RsMid P k κ π lam s) :=
    (weightRAt_commute_op1 (midRegs P k κ) (slotSet P (!π)) (midTagProjData P k κ)
      .out s lam (by intro h; cases h) (fun i _ => by intro h; cases h) D₀).symm
  have hLHS : Γ P k κ s t * (psiRegs P k κ).op1 .ref D₀ * (psiRegs P k κ).op1 (Oreg t) E₀ =
      braPair P k κ t * (midRegs P k κ).op1 .out E₀ᵀ * (midRegs P k κ).op1 .ref D₀ *
        braFO P k κ s := by
    rw [Matrix.mul_assoc,
      LAppRetainedAux.op1_commute_of_ne (psiRegs P k κ) (by intro h; cases h) D₀ E₀ |>.eq,
      ← Matrix.mul_assoc, move_E_across_bell, Matrix.mul_assoc,
      LAppRetainedAux.op1_commute_of_ne (psiRegs P k κ) (by intro h; cases h) E₀ᵀ D₀ |>.eq,
      ← Matrix.mul_assoc, ← braPair_mul_braFO, Matrix.mul_assoc (braPair P k κ t),
      Matrix.mul_assoc (braPair P k κ t), braFO_mul_op1_ref_slotIn,
      ← midRegs_op1_ref_mul_out, ← Matrix.mul_assoc, hDE.eq]
    simp only [Matrix.mul_assoc]
  have hW : weightedVec P k κ π θ lam D₀ E₀ s t =
      braPair P k κ t * KtMid P k κ π θ t * (midRegs P k κ).op1 .out E₀ᵀ *
        RsMid P k κ π lam s * (midRegs P k κ).op1 .ref D₀ * braFO P k κ s := by
    unfold weightedVec
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((midRegs P k κ).op1 .ref D₀), hDE.eq,
      Matrix.mul_assoc ((midRegs P k κ).op1 .out E₀ᵀ),
      ← Matrix.mul_assoc ((midRegs P k κ).op1 .ref D₀), hDR.eq]
    simp only [Matrix.mul_assoc]
  rw [hLHS, hW]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  abel

theorem norm_RsMid_le (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (s : Fin P.L) :
    ‖RsMid P k κ π lam s‖ ≤ 1 + lam := by
  have hb := RsMid_bounds P (k := k) (κ := κ) π hlam s
  exact (TC.norm_le_norm_of_nonneg_of_le hb.1 hb.2).trans (by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith [TC.norm_one_le (n := MidCfg P k κ)])

theorem norm_one_sub_RsMid_le (π : Bool) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (s : Fin P.L) :
    ‖(1 : CMatrix (MidCfg P k κ)) - RsMid P k κ π lam s‖ ≤ 1 := by
  have hb := RsMid_bounds P (k := k) (κ := κ) π hl0 s
  have hlo : -(((1 : ℝ) : ℂ) • (1 : CMatrix (MidCfg P k κ))) ≤ 1 - RsMid P k κ π lam s := by
    rw [Matrix.le_iff]
    have h1 : (1 - RsMid P k κ π lam s) - -(((1 : ℝ) : ℂ) • 1) =
        (2 : ℂ) • 1 - RsMid P k κ π lam s := by
      simp only [Complex.ofReal_one, one_smul, sub_neg_eq_add, two_smul]
      abel
    rw [h1]
    have h2 : RsMid P k κ π lam s ≤ (2 : ℂ) • 1 :=
      hb.2.trans (by
        rw [Matrix.le_iff, ← sub_smul]
        have : (2 : ℂ) - ((1 + lam : ℝ) : ℂ) = ((1 - lam : ℝ) : ℂ) := by push_cast; ring
        rw [this]
        exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by linarith)))
    exact Matrix.le_iff.mp h2
  have hhi : 1 - RsMid P k κ π lam s ≤ ((1 : ℝ) : ℂ) • (1 : CMatrix (MidCfg P k κ)) := by
    rw [Complex.ofReal_one, one_smul, Matrix.le_iff]
    simpa only [sub_sub_cancel] using Matrix.nonneg_iff_posSemidef.mp hb.1
  exact TC.norm_le_of_le_le (Matrix.isHermitian_one.sub (RsMid_isHermitian P π hl0 s))
    zero_le_one hlo hhi

theorem norm_one_sub_KtMid_le (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) (t : Fin P.L) :
    ‖(1 : CMatrix (MidCfg P k κ)) - KtMid P k κ π θ t‖ ≤ 1 := by
  have hpd := weightK_posDef (midRegs P k κ) (tagPProjMid P k κ) (slotSet P π)
    (midTagProjData P k κ).tagP_isHermitian (midTagProjData P k κ).tagP_mul_self
    (midTagProjData P k κ).tagP_commute_op1 hθ t
  have hle := weightK_le_one (midRegs P k κ) (tagPProjMid P k κ) (slotSet P π)
    (midTagProjData P k κ).tagP_isHermitian (midTagProjData P k κ).tagP_mul_self
    (midTagProjData P k κ).tagP_commute_op1 hθ t
  have hnn : 0 ≤ (1 : CMatrix (MidCfg P k κ)) - KtMid P k κ π θ t :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.le_iff.mp hle)
  have hhi : 1 - KtMid P k κ π θ t ≤ 1 := by
    rw [Matrix.le_iff]
    simpa only [sub_sub_cancel] using hpd.posSemidef
  exact (TC.norm_le_norm_of_nonneg_of_le hnn hhi).trans TC.norm_one_le

theorem norm_midRegs_op1_le (a : TC.Addr P.L) (M : CMatrix (TC.Dat k)) :
    ‖(midRegs P k κ).op1 a M‖ ≤ ‖M‖ :=
  LAppRetainedAux.norm_op1_le_aux (midRegs P k κ) a M

theorem sum_normSq_braPair_mulVec_le_card (S : Finset (Fin P.L)) (x : MidCfg P k κ → ℂ) :
    ∑ t ∈ S, ∑ ω'' : RestCfg P k κ, ‖(braPair P k κ t *ᵥ x) ω''‖ ^ 2 ≤
      (S.card : ℝ) * ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
  calc ∑ t ∈ S, ∑ ω'' : RestCfg P k κ, ‖(braPair P k κ t *ᵥ x) ω''‖ ^ 2
      ≤ ∑ _t ∈ S, ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 :=
        Finset.sum_le_sum fun t _ => normSq_braPair_mulVec_le P t x
    _ = (S.card : ℝ) * ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]

end WeightedVec

/-! ### Return-count and outward-activation slices (`[L8]`(5)) -/

section Slices

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [DecidableEq κ]

/-- Presence lens detecting active calls (`l ≠ .idle`) of `LC.Lab1 k κ`. -/
def activeTagLens (k : ℕ) (κ : Type) : TC.Lens (LC.Lab1 k κ) Unit where
  get
    | .idle => none
    | _ => some ()
  set l _ := l

theorem activeTagLens_lawful (k : ℕ) (κ : Type) : (activeTagLens k κ).Lawful where
  get_set l _ := by cases l <;> rfl
  set_set l _ _ := rfl
  set_get l _ _ := rfl
  set_of_get_eq_none l _ _ := rfl

/-- The subset of outward slots `slotSet P π` carrying an active (non-`idle`) label. -/
def outActiveSet (π : Bool) (e : LowEnv P k κ) : Finset (Fin P.L) :=
  (slotSet P π).filter fun j => ((e j).bind (slotTagLens P (activeTagLens k κ) j).get).isSome

variable (k κ) in
/-- Diagonal projector on `LowEnv` selecting environments with active outward set `act`. -/
def outActProjEnv (π : Bool) (act : Finset (Fin P.L)) : CMatrix (LowEnv P k κ) :=
  Matrix.diagonal fun e => if outActiveSet P π e = act then 1 else 0

variable (k κ) in
/-- `outActProjEnv` lifted to `MidCfg`. -/
def outActProjMid (π : Bool) (act : Finset (Fin P.L)) : CMatrix (MidCfg P k κ) :=
  (1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ
    ((1 : CMatrix (LC.Ref k)) ⊗ₖ outActProjEnv P k κ π act)

variable (k κ) in
/-- `outActProjEnv` lifted to `PsiCfg`. -/
def outActProjPsi (π : Bool) (act : Finset (Fin P.L)) : CMatrix (PsiCfg P k κ) :=
  liftEnv P k κ (outActProjEnv P k κ π act)

/-- Return-count cutoff `⌊2 δ N⌋₊ ≤ 2 N` for `[L18]` (`LAppFirstTerm.first_term_le`). -/
def retCountMax (cs : TC.LowConsts) (k : ℕ) : ℕ :=
  ⌊2 * cs.δ * (4 : ℝ) ^ k⌋₊

theorem retCountMax_le (cs : TC.LowConsts) (k : ℕ) : retCountMax cs k ≤ 2 * 4 ^ k := by
  have h : 2 * cs.δ * (4 : ℝ) ^ k ≤ ((2 * 4 ^ k : ℕ) : ℝ) := by
    push_cast
    have hδ := cs.δ_le_one
    have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ k := by positivity
    nlinarith
  exact Nat.floor_le_of_le h

/-- Outward active-call cutoff `⌊2 y N⌋₊` (`y = outLen LP π`). -/
def outActMax {cs : TC.LowConsts} {k : ℕ} (LP : TC.LowParams cs k) (π : Bool) : ℕ :=
  ⌊2 * outLen LP π * (4 : ℝ) ^ k⌋₊

variable [Fintype κ]

/-- `tagCInLens.op 1` has effect at most `r * p • 1` on `LC.box1`. -/
theorem box1_tagCIn_effect_le (S : TC.Sectors k D) {p η r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) :
    labelEffect (TC.krausOf (LC.box1 S p η r X Z T).iso) (tagCInLens.op 1) ≤
      ((r * p : ℝ) : ℂ) • (1 : CMatrix (Fin D)) := by
  rw [LAppRetainedAux.tagCInLens_op_one_eq_tagCOutLens_op_one, labelEffect]
  have h1 := box1_tagCOut_effect S hp.1 hη.2 hr.1 X Z T (1 : CMatrix (TC.Dat k))
  have hkraus : ∀ l : LC.Lab1 k κ,
      TC.krausOf (LC.box1 S p η r X Z T).iso l = (LC.box1 S p η r X Z T).kraus l := fun _ => rfl
  simp_rw [hkraus]
  rw [h1]
  have htr : (1 : CMatrix (TC.Dat k)).trace = (2 ^ k : ℂ) := by
    simp [Matrix.trace, TC.Dat]
  rw [htr, smul_smul]
  have hsimp : (2 ^ k : ℂ) * ((((1 - η) * r * p / (2 ^ k : ℝ) : ℝ) : ℂ)) =
      (((1 - η) * r * p : ℝ) : ℂ) := by
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    push_cast; field_simp [h2]
  rw [hsimp]
  have hrp : 0 ≤ r * p := mul_nonneg hr.1 hp.1
  have hcoef : (1 - η) * r * p ≤ r * p := by nlinarith [hη.1]
  have h1η_nn : 0 ≤ (1 - η) * r * p := by
    rw [mul_assoc]; exact mul_nonneg (sub_nonneg.mpr hη.2) hrp
  have hPh : (S.pathProj .one).IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply, S.pathProj_apply, S.pathProj_apply]
    by_cases h : i = j
    · subst h; split_ifs <;> simp
    · simp [h, Ne.symm h]
  have hPle : S.pathProj .one ≤ 1 :=
    TC.isProj_le_one hPh (S.pathProj_mul_pathProj_self .one)
  calc (((1 - η) * r * p : ℝ) : ℂ) • S.pathProj .one
      ≤ (((1 - η) * r * p : ℝ) : ℂ) • (1 : CMatrix (Fin D)) := by
        rw [Matrix.le_iff, ← smul_sub]
        exact (Matrix.le_iff.mp hPle).smul (Complex.zero_le_real.mpr h1η_nn)
    _ ≤ ((r * p : ℝ) : ℂ) • (1 : CMatrix (Fin D)) := by
        rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
        exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hcoef))

/-- `activeTagLens.op 1` has effect at most `r • 1` on `LC.box1`. -/
theorem box1_active_effect_le (S : TC.Sectors k D) {p η r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) :
    labelEffect (TC.krausOf (LC.box1 S p η r X Z T).iso) ((activeTagLens k κ).op 1) ≤
      (r : ℂ) • (1 : CMatrix (Fin D)) := by
  have hcomp : ∑ l : LC.Lab1 k κ,
      (TC.krausOf (LC.box1 S p η r X Z T).iso l)ᴴ *
        TC.krausOf (LC.box1 S p η r X Z T).iso l = 1 :=
    TC.krausOf_complete (LC.box1_iso S hp hη hr X Z T)
  have hdiag : (activeTagLens k κ).op 1 =
      Matrix.diagonal fun l : LC.Lab1 k κ => if l = .idle then (0 : ℂ) else 1 := by
    ext l l'
    cases l <;> cases l' <;>
      simp [TC.Lens.op_apply, TC.Lens.link, activeTagLens, Matrix.diagonal_apply]
    all_goals split_ifs <;> simp
  have heq : labelEffect (TC.krausOf (LC.box1 S p η r X Z T).iso) ((activeTagLens k κ).op 1) =
      (r : ℂ) • (1 : CMatrix (Fin D)) := by
    rw [labelEffect, hdiag]
    let K := TC.krausOf (LC.box1 S p η r X Z T).iso
    have hK_idle : K .idle = (Real.sqrt (1 - r) : ℂ) • 1 := LC.kraus_box1_idle S p η r X Z T
    calc ∑ l : LC.Lab1 k κ, ∑ l' : LC.Lab1 k κ,
            (Matrix.diagonal fun l : LC.Lab1 k κ => if l = .idle then (0 : ℂ) else 1) l l' •
              ((K l)ᴴ * K l')
        = ∑ l : LC.Lab1 k κ, (if l = .idle then (0 : CMatrix (Fin D)) else (K l)ᴴ * K l) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_eq_single l]
          · simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
          · intro l' _ hne; simp [Matrix.diagonal_apply_ne _ (Ne.symm hne)]
          · intro hm; exact absurd (Finset.mem_univ l) hm
      _ = (∑ l : LC.Lab1 k κ, (K l)ᴴ * K l) - (K .idle)ᴴ * K .idle := by
          rw [← Finset.add_sum_erase Finset.univ (fun l => (K l)ᴴ * K l) (Finset.mem_univ .idle),
            add_sub_cancel_left,
            ← Finset.add_sum_erase Finset.univ
              (fun l : LC.Lab1 k κ => if l = .idle then (0 : CMatrix (Fin D)) else (K l)ᴴ * K l)
              (Finset.mem_univ .idle),
            if_pos rfl, zero_add]
          exact Finset.sum_congr rfl fun l hl => if_neg (Finset.ne_of_mem_erase hl)
      _ = 1 - (K .idle)ᴴ * K .idle := by rw [hcomp]
      _ = (r : ℂ) • (1 : CMatrix (Fin D)) := by
          rw [hK_idle]
          simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_smul,
            Matrix.mul_one, smul_smul, Complex.star_def, Complex.conj_ofReal]
          have hsq : ((Real.sqrt (1 - r) : ℂ) * (Real.sqrt (1 - r) : ℂ)) = ((1 - r : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [hr.2])]
          rw [hsq]
          ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
          split_ifs <;> push_cast <;> ring
  rw [heq]

/-- By `LAppExceptional.successes_le`, more than `retCountMax cs k = ⌊2 δ N⌋₊` successful returns
in `slotSet P (!π)` occur on mass at most `exp(-δ N / 3)`. -/
theorem normSq_one_sub_retCountLE_ψ_le [NeZero D] {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB) (π : Bool)
    (θ : LC.Theta1 k (TC.Dat k)) :
    ∑ ω : PsiCfg P k (TC.Dat k),
        ‖((1 - liftEnv P k (TC.Dat k)
            (retCountLEEnv P k (TC.Dat k) (slotSet P (!π)) (retCountMax cs k))) *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ω‖ ^ 2 ≤
      Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3)) := by
  set G := retCountLEEnv P k (TC.Dat k) (slotSet P (!π)) (retCountMax cs k)
  have hGh : G.IsHermitian := by
    show (retCountLEEnv _ _ _ _ _).IsHermitian
    rw [retCountLEEnv, Matrix.isHermitian_diagonal_iff]; intro e; split_ifs <;> simp
  have hGp : G * G = G := by
    show retCountLEEnv _ _ _ _ _ * retCountLEEnv _ _ _ _ _ = retCountLEEnv _ _ _ _ _
    rw [retCountLEEnv, Matrix.diagonal_mul_diagonal]; congr 1; funext e; split_ifs <;> simp
  have hbridge := normSq_one_sub_liftEnv_mulVec_ψ_le P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c)
    (LP.η LP.c) LP.r π θ (validBaseCfg_full P) hGh hGp
    (LAppRetainedAux.baseEnvMask_full_commute_diag P _)
  rw [basePsiMask_full_mulVec_ψ] at hbridge
  refine hbridge.trans ?_
  have hηA : LP.η LP.β ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
  have hηB : LP.η LP.c ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
  have hpA : LP.p LP.β ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
  have hpB : LP.p LP.c ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
  have hVA := LC.boxA1_iso S hpA hηA θ
  have hVB := LC.boxB1_iso S hpB hηB ⟨LP.r_pos.le, LP.r_le⟩ θ
  let g : Fin P.L → TC.Lens (LC.Lab1 k (TC.Dat k) ⊕ LC.Lab1 k (TC.Dat k)) (TC.Dat k) :=
    slotTagLens P tagCInLens
  have hg : ∀ s, (g s).Lawful := fun s => slotTagLens_lawful P tagCInLens_lawful s
  have hle_diag : (1 : CMatrix (LC.Ref k × LowEnv P k (TC.Dat k))) - (1 : CMatrix (LC.Ref k)) ⊗ₖ G ≤
      Matrix.diagonal fun q : LC.Ref k × LowEnv P k (TC.Dat k) =>
        if 2 * (cs.δ * (4 : ℝ) ^ k) ≤ (presentCount g (slotSet P (!π)) q.2 : ℝ) then (1 : ℂ) else 0 := by
    rw [Matrix.le_iff]
    have hEq : (1 : CMatrix (LC.Ref k × LowEnv P k (TC.Dat k))) - (1 : CMatrix (LC.Ref k)) ⊗ₖ G =
        (1 : CMatrix (LC.Ref k)) ⊗ₖ (1 - G) := by
      ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      by_cases hr : r₁ = r₂ <;> by_cases he : e₁ = e₂ <;>
        simp [Matrix.kroneckerMap_apply, hr, he]
    rw [hEq, one_sub_retCountLEEnv_eq_diag]
    have hkron : (1 : CMatrix (LC.Ref k)) ⊗ₖ Matrix.diagonal (fun e =>
          if retCountMax cs k < presentCount g (slotSet P (!π)) e then (1 : ℂ) else 0) =
        Matrix.diagonal fun q : LC.Ref k × LowEnv P k (TC.Dat k) =>
          if retCountMax cs k < presentCount g (slotSet P (!π)) q.2 then (1 : ℂ) else 0 := by
      ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      by_cases hr : r₁ = r₂ <;> by_cases he : e₁ = e₂ <;>
        simp [Matrix.kroneckerMap_apply, hr, he]
    rw [hkron, Matrix.diagonal_sub]
    refine Matrix.PosSemidef.diagonal fun q => ?_
    by_cases h1 : retCountMax cs k < presentCount g (slotSet P (!π)) q.2
    · have h2 : 2 * (cs.δ * (4 : ℝ) ^ k) ≤ (presentCount g (slotSet P (!π)) q.2 : ℝ) := by
        have hlt : 2 * cs.δ * (4 : ℝ) ^ k < (presentCount g (slotSet P (!π)) q.2 : ℝ) :=
          (Nat.floor_lt (by have := cs.δ_pos; positivity)).mp h1
        linarith
      simp [h2, h1]
    · simp [h1]; split_ifs <;> norm_num
  refine (finalExp_mono P _ _ (LC.basisInput S π) hle_diag).trans ?_
  have hres : finalExp P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
      (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso (LC.basisInput S π)
      (Matrix.diagonal fun q : LC.Ref k × LowEnv P k (TC.Dat k) =>
        if 2 * (cs.δ * (4 : ℝ) ^ k) ≤ (presentCount g (slotSet P (!π)) q.2 : ℝ) then (1 : ℂ) else 0) ≤
      Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3)) * ∑ x, ‖LC.basisInput S π x‖ ^ 2 := by
    cases π
    · refine successes_le P _ _ hVA hVB g hg (slotSet P true) (z := LP.r * LP.p LP.c) ?_ ?_ _
      · intro s hs
        have hpat : P.pattern s = true := mem_slotSet.mp hs
        rw [show g s = TC.Lens.empty.sum tagCInLens by simp [g, slotTagLens, hpat],
          labelEffect_slotKraus_of_true hpat]
        exact box1_tagCIn_effect_le S hpB hηB ⟨LP.r_pos.le, LP.r_le⟩ θ.Yh
          (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB
      · rw [card_slotSet]
        calc ((P.countB : ℕ) : ℝ) * (LP.r * LP.p LP.c)
            ≤ (LP.mB : ℝ) * (LP.r * LP.p LP.c) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCount.2) (by have := LP.r_pos; have := hpB.1; positivity)
          _ = LP.r * (LP.mB : ℝ) * LP.p LP.c := by ring
          _ = cs.δ * (4 : ℝ) ^ k := LP.expected_successes.2
    · refine successes_le P _ _ hVA hVB g hg (slotSet P false) (z := LP.p LP.β) ?_ ?_ _
      · intro s hs
        have hpat : P.pattern s = false := mem_slotSet.mp hs
        rw [show g s = tagCInLens.sum TC.Lens.empty by simp [g, slotTagLens, hpat],
          labelEffect_slotKraus_of_false hpat]
        simpa [one_mul] using box1_tagCIn_effect_le S hpA hηA ⟨zero_le_one, le_rfl⟩ θ.Xh θ.Zh θ.UA
      · rw [card_slotSet]
        calc ((P.countA : ℕ) : ℝ) * LP.p LP.β
            ≤ (LP.mA : ℝ) * LP.p LP.β :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCount.1) hpA.1
          _ = cs.δ * (4 : ℝ) ^ k := LP.expected_successes.1
  rwa [LC.basisInput_norm S π, mul_one] at hres

/-- By `LAppExceptional.successes_le`, more than `outActMax LP π = ⌊2 y N⌋₊` active outward calls
in `slotSet P π` occur on mass at most `exp(-y N / 3)`. -/
theorem sum_normSq_outActProj_gt_ψ_le [NeZero D] {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB) (π : Bool)
    (θ : LC.Theta1 k (TC.Dat k)) :
    ∑ act ∈ (slotSet P π).powerset.filter (fun act => outActMax LP π < act.card),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖(outActProjPsi P k (TC.Dat k) π act *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ω‖ ^ 2 ≤
      Real.exp (-(outLen LP π * (4 : ℝ) ^ k / 3)) := by
  set v := ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ
  let g : Fin P.L → TC.Lens (LC.Lab1 k (TC.Dat k) ⊕ LC.Lab1 k (TC.Dat k)) Unit :=
    slotTagLens P (activeTagLens k (TC.Dat k))
  have hg : ∀ s, (g s).Lawful := fun s => slotTagLens_lawful P (activeTagLens_lawful k _) s
  set G : CMatrix (LowEnv P k (TC.Dat k)) :=
    Matrix.diagonal fun e => if (outActiveSet P π e).card ≤ outActMax LP π then (1 : ℂ) else 0
  have hGh : G.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]; intro e; split_ifs <;> simp
  have hGp : G * G = G := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext e; split_ifs <;> simp
  have hsum_eq :
      ∑ act ∈ (slotSet P π).powerset.filter (fun act => outActMax LP π < act.card),
        ∑ ω : PsiCfg P k (TC.Dat k), ‖(outActProjPsi P k (TC.Dat k) π act *ᵥ v) ω‖ ^ 2 =
      ∑ ω : PsiCfg P k (TC.Dat k), ‖((1 - liftEnv P k (TC.Dat k) G) *ᵥ v) ω‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hdiag_act : ∀ act : Finset (Fin P.L),
        (outActProjPsi P k (TC.Dat k) π act *ᵥ v) ω =
          if outActiveSet P π ω.2.2 = act then v ω else 0 := fun act => by
      have hM : outActProjPsi P k (TC.Dat k) π act =
          Matrix.diagonal fun ω' : PsiCfg P k (TC.Dat k) =>
            if outActiveSet P π ω'.2.2 = act then (1 : ℂ) else 0 := by
        ext ω₁ ω₂
        by_cases h : ω₁ = ω₂
        · subst h; simp [outActProjPsi, liftEnv, outActProjEnv]
        · by_cases h1 : ω₁.1 = ω₂.1
          · by_cases h2 : ω₁.2.1 = ω₂.2.1
            · have h3 : ω₁.2.2 ≠ ω₂.2.2 := fun h3 => h (Prod.ext h1 (Prod.ext h2 h3))
              simp [outActProjPsi, liftEnv, outActProjEnv, h, h1, h2, h3]
            · simp [outActProjPsi, liftEnv, outActProjEnv, h, h2]
          · simp [outActProjPsi, liftEnv, outActProjEnv, h, h1]
      rw [hM, Matrix.mulVec_diagonal]; split_ifs <;> simp
    have hdiag_G : ((1 - liftEnv P k (TC.Dat k) G) *ᵥ v) ω =
        if outActMax LP π < (outActiveSet P π ω.2.2).card then v ω else 0 := by
      have hM : (1 : CMatrix (PsiCfg P k (TC.Dat k))) - liftEnv P k (TC.Dat k) G =
          Matrix.diagonal fun ω' : PsiCfg P k (TC.Dat k) =>
            if outActMax LP π < (outActiveSet P π ω'.2.2).card then (1 : ℂ) else 0 := by
        ext ω₁ ω₂
        by_cases h : ω₁ = ω₂
        · subst h
          simp only [Matrix.sub_apply, Matrix.one_apply_eq, liftEnv, Matrix.of_apply, true_and,
            if_true, G, Matrix.diagonal_apply_eq]
          by_cases hc : (outActiveSet P π ω₁.2.2).card ≤ outActMax LP π
          · rw [if_pos hc, if_neg (not_lt.mpr hc), sub_self]
          · rw [if_neg hc, if_pos (lt_of_not_ge hc), sub_zero]
        · by_cases h1 : ω₁.1 = ω₂.1
          · by_cases h2 : ω₁.2.1 = ω₂.2.1
            · have h3 : ω₁.2.2 ≠ ω₂.2.2 := fun h3 => h (Prod.ext h1 (Prod.ext h2 h3))
              simp [liftEnv, G, h, h1, h2, h3]
            · simp [liftEnv, G, h, h2]
          · simp [liftEnv, G, h, h1]
      rw [hM, Matrix.mulVec_diagonal]; split_ifs <;> simp
    simp_rw [hdiag_act, hdiag_G]
    by_cases hc : outActMax LP π < (outActiveSet P π ω.2.2).card
    · rw [if_pos hc, Finset.sum_eq_single (outActiveSet P π ω.2.2)
        (fun act _ hne => by rw [if_neg (Ne.symm hne), norm_zero, sq, mul_zero])
        (fun hmem => absurd (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hc⟩) hmem), if_pos rfl]
    · rw [if_neg hc, norm_zero, sq, mul_zero]
      refine Finset.sum_eq_zero fun act hact => ?_
      have hne : outActiveSet P π ω.2.2 ≠ act := fun heq => hc (heq ▸ (Finset.mem_filter.mp hact).2)
      rw [if_neg hne, norm_zero, sq, mul_zero]
  rw [hsum_eq]
  have hbridge := normSq_one_sub_liftEnv_mulVec_ψ_le P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c)
    (LP.η LP.c) LP.r π θ (validBaseCfg_full P) hGh hGp
    (LAppRetainedAux.baseEnvMask_full_commute_diag P _)
  rw [basePsiMask_full_mulVec_ψ] at hbridge
  refine hbridge.trans ?_
  have hηA : LP.η LP.β ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
  have hηB : LP.η LP.c ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
  have hpA : LP.p LP.β ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
  have hpB : LP.p LP.c ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
  have hVA := LC.boxA1_iso S hpA hηA θ
  have hVB := LC.boxB1_iso S hpB hηB ⟨LP.r_pos.le, LP.r_le⟩ θ
  have hle_diag : (1 : CMatrix (LC.Ref k × LowEnv P k (TC.Dat k))) - (1 : CMatrix (LC.Ref k)) ⊗ₖ G ≤
      Matrix.diagonal fun q : LC.Ref k × LowEnv P k (TC.Dat k) =>
        if 2 * (outLen LP π * (4 : ℝ) ^ k) ≤ (presentCount g (slotSet P π) q.2 : ℝ) then (1 : ℂ) else 0 := by
    rw [Matrix.le_iff]
    have hEq : (1 : CMatrix (LC.Ref k × LowEnv P k (TC.Dat k))) - (1 : CMatrix (LC.Ref k)) ⊗ₖ G =
        Matrix.diagonal fun q : LC.Ref k × LowEnv P k (TC.Dat k) =>
          if outActMax LP π < presentCount g (slotSet P π) q.2 then (1 : ℂ) else 0 := by
      ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      by_cases hr : r₁ = r₂ <;> by_cases he : e₁ = e₂
      · subst hr; subst he
        have hcnt : presentCount g (slotSet P π) e₁ = (outActiveSet P π e₁).card := rfl
        simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.kroneckerMap_apply,
          one_mul, G, Matrix.diagonal_apply_eq, hcnt]
        by_cases hc : (outActiveSet P π e₁).card ≤ outActMax LP π
        · rw [if_pos hc, if_neg (not_lt.mpr hc), sub_self]
        · rw [if_neg hc, if_pos (lt_of_not_ge hc), sub_zero]
      · simp [Matrix.kroneckerMap_apply, G, hr, he]
      · simp [Matrix.kroneckerMap_apply, G, hr, he]
      · simp [Matrix.kroneckerMap_apply, G, hr, he]
    rw [hEq, Matrix.diagonal_sub]
    refine Matrix.PosSemidef.diagonal fun q => ?_
    by_cases h1 : outActMax LP π < presentCount g (slotSet P π) q.2
    · have h2 : 2 * (outLen LP π * (4 : ℝ) ^ k) ≤ (presentCount g (slotSet P π) q.2 : ℝ) := by
        have hlt : 2 * outLen LP π * (4 : ℝ) ^ k < (presentCount g (slotSet P π) q.2 : ℝ) :=
          (Nat.floor_lt (by have := outLen_pos LP π; positivity)).mp h1
        linarith
      simp [h2, h1]
    · simp [h1]; split_ifs <;> norm_num
  refine (finalExp_mono P _ _ (LC.basisInput S π) hle_diag).trans ?_
  have hres : finalExp P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
      (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso (LC.basisInput S π)
      (Matrix.diagonal fun q : LC.Ref k × LowEnv P k (TC.Dat k) =>
        if 2 * (outLen LP π * (4 : ℝ) ^ k) ≤ (presentCount g (slotSet P π) q.2 : ℝ) then (1 : ℂ) else 0) ≤
      Real.exp (-(outLen LP π * (4 : ℝ) ^ k / 3)) * ∑ x, ‖LC.basisInput S π x‖ ^ 2 := by
    cases π
    · refine successes_le P _ _ hVA hVB g hg (slotSet P false) (z := 1) ?_ ?_ _
      · intro s hs
        have hpat : P.pattern s = false := mem_slotSet.mp hs
        rw [show g s = (activeTagLens k (TC.Dat k)).sum TC.Lens.empty by simp [g, slotTagLens, hpat],
          labelEffect_slotKraus_of_false hpat]
        simpa using box1_active_effect_le S hpA hηA ⟨zero_le_one, le_rfl⟩ θ.Xh θ.Zh θ.UA
      · rw [mul_one, card_slotSet]
        calc ((P.countA : ℕ) : ℝ) ≤ (LP.mA : ℝ) := Nat.cast_le.mpr hCount.1
          _ = LP.β * (4 : ℝ) ^ k := LP.hmA
          _ = outLen LP false * (4 : ℝ) ^ k := rfl
    · refine successes_le P _ _ hVA hVB g hg (slotSet P true) (z := LP.r) ?_ ?_ _
      · intro s hs
        have hpat : P.pattern s = true := mem_slotSet.mp hs
        rw [show g s = TC.Lens.empty.sum (activeTagLens k (TC.Dat k)) by simp [g, slotTagLens, hpat],
          labelEffect_slotKraus_of_true hpat]
        exact box1_active_effect_le S hpB hηB ⟨LP.r_pos.le, LP.r_le⟩ θ.Yh
          (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB
      · rw [card_slotSet]
        calc ((P.countB : ℕ) : ℝ) * LP.r ≤ (LP.mB : ℝ) * LP.r :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCount.2) LP.r_pos.le
          _ = LP.r * (LP.mB : ℝ) := mul_comm _ _
          _ = LP.c * (4 : ℝ) ^ k := LP.expected_active
          _ = outLen LP true * (4 : ℝ) ^ k := rfl
  rwa [LC.basisInput_norm S π, mul_one] at hres

end Slices

end

end Indefinite.LApp
