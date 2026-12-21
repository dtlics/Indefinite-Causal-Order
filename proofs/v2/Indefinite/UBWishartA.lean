import Indefinite.UBHermCoord
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# The middle ensemble, part A: weight, expectation, `τ` and `Y` (`UBWishartA`)

Paper: Appendix G (`decoder.tex`), §G.2 "Preparing the middle ports" (`sec:ub-ports`): "Choose
the density proportional to `det(τ)^r` with respect to Hilbert–Schmidt volume on trace-one
positive matrices, with `r = 4d`, and set `σ_k = E τ^{⊗k}`", and "Put `Y = τ^{-1}` and
`c = d² − 1 + rd`". The integration by parts `(upper-ibp)` then needs that "the density times each
function below is polynomial with a determinant factor, hence vanishes at the boundary".

Plan: upper-bound outline §1.1 D9, §2.3 W2–W3 (domain bounds, weight and expectation),
§5.2 module 12 (`UBWishart`); Tier C outline §5.5, row `UBWishart` ("weight
`1_{X≻0} det(X)^{4d} e^{−Tr X}`; integrability; `τ = X/Tr X`"), and Part 7, P2 (FLAG-2) and P3
(FLAG-3). By the size rule of master plan §3.2 the module `UBWishart` is split in two: this file
holds the analysis (weight, normalization, expectation, `τ`, `Y`); `UBWishart` imports it and adds
`σ_k` with its properties (W4). Consumers import `UBWishart` only.

## Formal realization (FLAG-2, FLAG-3)

The paper's law of `τ` on the trace-one slice is never used. On the Euclidean space `HE d` of
Hilbert–Schmidt coordinates (`UBHermCoord`, `ψ = hermCoord d`) put
* `weight x = 1_{ψx ≻ 0} det(ψx)^r e^{−Tr ψx}` with `r = rexp d = 4d` (zero off the open cone
  `posCone d`);
* `Zc d = ∫ weight` (positive: `Zc_pos`);
* `wexp F = Zc⁻¹ ∫ weight(x) F(x) dx` for `F : HE d → ℂ` (matrix-valued expectations are taken
  entrywise, FLAG-3);
* `tau x = ψx / Tr ψx` and `Yinv x = (tau x)⁻¹ = Tr ψx • (ψx)⁻¹`.

Expectations of functions of `τ` are written `wexp (fun x => G (tau x))`. (The law of `tau` under
`weight` is the paper's law of `τ`; this fact is not used.) If `x ↦ weight x • F x` is not
integrable then `wexp F = 0` (Bochner convention); the linearity lemmas carry integrability
hypotheses, the others need none.

## Contents

* exponents: `rexp d = 4d`, `cW d = d² − 1 + rd` (`cW_eq : cW d = 5d² − 1`), the paper's `r` and
  `c`;
* the weight: `weight_of_mem`, `weight_of_notMem`, `weight_pos`, `weight_nonneg`,
  `support_weight`, `continuousOn_weight`, `weight_eventuallyEq`, `weight_conjIso`, and the two
  bounds used for integrability and at the boundary of the cone: `weight_div_detR_pow_le`
  (`w/det^K ≤ d^{d(r−K)} (1+‖x‖)^{d(r−K)} e^{−‖x‖}`) and `weight_div_detR_pow_le_detR_pow`
  (`w/det^K ≤ det^{r−K}`), both for `K ≤ r`;
* integrability template (W3): `integrable_weight_mul` (`‖F x‖ ≤ C (1+‖x‖)^p / det(ψx)^K` on the
  cone with `K ≤ r`, `F` measurable on the cone), `integrable_weight_mul_of_le` (bounded `F`),
  `integrable_weight`;
* normalization: `Zc_pos`;
* expectation: `wexp_def`, `integral_weight_smul_eq` (`∫ w F = Z · E[F]`), `wexp_congr` (only
  values on the cone matter), `wexp_const`, `wexp_add`, `wexp_sub`, `wexp_neg`, `wexp_const_mul`,
  `wexp_mul_const`, `wexp_sum`, `star_wexp`, `wexp_nonneg`, `wexp_pos` (the unitary invariance
  `wexp_conj_invariant`, W4.5, is in `UBWishart`);
* `τ`: `tau_def`, `tau_apply`, `tau_isHermitian`, `trace_tau`, `trR_smul_tau`, `tau_posDef`,
  `norm_tau_apply_le` (`|τ_ab| ≤ 1` on the cone), `tau_conjIso`, `continuousOn_tau`;
* `Y`: `Yinv_def`, `Yinv_eq_smul_inv`, `Yinv_mul_tau`, `tau_mul_Yinv`, `Yinv_isHermitian`,
  `Yinv_posDef`, `norm_Yinv_apply_le` (`|Y_ab| ≤ d! (1+‖x‖)^d / det ψx` on the cone),
  `continuousOn_Yinv`.

**Warning (`open Real`).** Mathlib declares `scoped notation "rexp" => Real.exp` in namespace
`Real`. In a file that opens `Real` (`open Real` or `open scoped Real`), the token `rexp` is that
notation, so `rexp d` silently becomes `Real.exp ↑d` (and `K ≤ rexp d` still elaborates, with
casts). Files that use this module's `rexp` must not open `Real` (write `Real.exp`, `Real.…`
qualified), or must write `UB.rexp`.

Edge cases: everything holds for every `d`, except `trace_tau` and `trR_smul_tau`, which need
`d ≥ 1` (`[NeZero d]`; for `d = 0` the trace of `τ` is `0`). For `d = 0` the space `HE 0` is a
point, `weight = 1` and `wexp F = F 0`.

Consumers: `UBWishart`, and through it `UBWishartIBP` (zero extension: `weight_eventuallyEq`,
`weight_div_detR_pow_le_detR_pow`; integration by parts: `integral_weight_smul_eq`,
`integrable_weight_mul`, `weight_div_detR_pow_le`, `Yinv_eq_smul_inv`, `trR_smul_tau`,
`norm_Yinv_apply_le`), then `UBInverseMoments` and `UBMiddleProgram`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

namespace Indefinite
namespace UB

noncomputable section

variable {d : ℕ}

/-! ### The exponents `r` and `c` -/

/-- The exponent `r = 4d` of the determinant tilt (paper: "density proportional to `det(τ)^r`
… with `r = 4d`"). Do not `open Real` where this name is used: Mathlib's scoped notation
`rexp` (for `Real.exp`) would shadow it (see the module docstring). -/
def rexp (d : ℕ) : ℕ := 4 * d

/-- The constant `c = d² − 1 + r d` of the integration by parts `(upper-ibp)`. -/
def cW (d : ℕ) : ℝ := (d : ℝ) ^ 2 - 1 + (rexp d : ℝ) * d

theorem cW_eq (d : ℕ) : cW d = 5 * (d : ℝ) ^ 2 - 1 := by
  simp only [cW, rexp]
  push_cast
  ring

/-! ### The weight -/

/-- W3: the weight `w(x) = 1_{ψx ≻ 0} det(ψx)^r e^{−Tr ψx}` on `HE d`, zero off the open cone. -/
def weight (x : HE d) : ℝ :=
  (posCone d).indicator (fun y => detR y ^ rexp d * Real.exp (-trR y)) x

theorem weight_of_mem {x : HE d} (hx : x ∈ posCone d) :
    weight x = detR x ^ rexp d * Real.exp (-trR x) :=
  Set.indicator_of_mem hx _

theorem weight_of_notMem {x : HE d} (hx : x ∉ posCone d) : weight x = 0 :=
  Set.indicator_of_notMem hx _

theorem weight_pos {x : HE d} (hx : x ∈ posCone d) : 0 < weight x := by
  rw [weight_of_mem hx]
  exact mul_pos (pow_pos (detR_pos hx) _) (Real.exp_pos _)

theorem weight_nonneg (x : HE d) : 0 ≤ weight x := by
  by_cases hx : x ∈ posCone d
  · exact (weight_pos hx).le
  · rw [weight_of_notMem hx]

/-- The weight is positive exactly on the cone. -/
theorem support_weight (d : ℕ) : Function.support (weight (d := d)) = posCone d := by
  ext x
  rw [Function.mem_support]
  constructor
  · intro hx
    by_contra h
    exact hx (weight_of_notMem h)
  · intro hx
    exact (weight_pos hx).ne'

theorem continuousOn_weight (d : ℕ) : ContinuousOn (weight (d := d)) (posCone d) :=
  ((continuous_detR.pow (rexp d)).mul continuous_trR.neg.rexp).continuousOn.congr
    fun _ hx => weight_of_mem hx

/-- Near a point of the (open) cone the weight is the smooth function `det^r e^{−Tr}`. -/
theorem weight_eventuallyEq {x : HE d} (hx : x ∈ posCone d) :
    weight =ᶠ[nhds x] fun y => detR y ^ rexp d * Real.exp (-trR y) := by
  filter_upwards [(isOpen_posCone d).mem_nhds hx] with y hy
  exact weight_of_mem hy

/-- The weight is invariant under unitary conjugation (W4.5). -/
theorem weight_conjIso {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (x : HE d) : weight (conjIso hU x) = weight x := by
  by_cases hx : x ∈ posCone d
  · rw [weight_of_mem ((conjIso_mem_posCone_iff hU).2 hx), weight_of_mem hx, detR_conjIso,
      trR_conjIso]
  · rw [weight_of_notMem (mt (conjIso_mem_posCone_iff hU).1 hx), weight_of_notMem hx]

/-- W3, decay: on the cone, for `K ≤ r`,
`w(x) / det(ψx)^K ≤ d^{d(r−K)} (1 + ‖x‖)^{d(r−K)} e^{−‖x‖}`.

Proof sketch: `w / det^K = det^{r−K} e^{−Tr}` (`detR_pos`); `det ≤ Tr^d` (`detR_le_trR_pow`),
`0 ≤ ‖x‖ ≤ Tr ≤ d ‖x‖ ≤ d (1 + ‖x‖)` (`norm_le_trR`, `abs_trR_le`), and `e^{−Tr} ≤ e^{−‖x‖}`. -/
theorem weight_div_detR_pow_le {x : HE d} (hx : x ∈ posCone d) {K : ℕ} (hK : K ≤ rexp d) :
    weight x / detR x ^ K ≤
      (d : ℝ) ^ (d * (rexp d - K)) * (1 + ‖x‖) ^ (d * (rexp d - K)) * Real.exp (-‖x‖) := by
  have hdet := detR_pos hx
  have hnorm := norm_le_trR hx
  have htr : 0 ≤ trR x := (norm_nonneg x).trans hnorm
  have htr2 : trR x ≤ (d : ℝ) * (1 + ‖x‖) := by
    have h1 : trR x ≤ (d : ℝ) * ‖x‖ := (le_abs_self _).trans (abs_trR_le x)
    have h2 : (d : ℝ) * ‖x‖ ≤ (d : ℝ) * (1 + ‖x‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
    exact h1.trans h2
  have h1 : weight x / detR x ^ K = detR x ^ (rexp d - K) * Real.exp (-trR x) := by
    rw [weight_of_mem hx, div_eq_iff (pow_pos hdet K).ne', mul_right_comm, ← pow_add,
      Nat.sub_add_cancel hK]
  have h2 : detR x ^ (rexp d - K) ≤
      (d : ℝ) ^ (d * (rexp d - K)) * (1 + ‖x‖) ^ (d * (rexp d - K)) := by
    calc detR x ^ (rexp d - K) ≤ (trR x ^ d) ^ (rexp d - K) :=
          pow_le_pow_left₀ hdet.le (detR_le_trR_pow hx) _
      _ = trR x ^ (d * (rexp d - K)) := by rw [← pow_mul]
      _ ≤ ((d : ℝ) * (1 + ‖x‖)) ^ (d * (rexp d - K)) := pow_le_pow_left₀ htr htr2 _
      _ = (d : ℝ) ^ (d * (rexp d - K)) * (1 + ‖x‖) ^ (d * (rexp d - K)) := mul_pow _ _ _
  have h3 : Real.exp (-trR x) ≤ Real.exp (-‖x‖) := Real.exp_le_exp.2 (neg_le_neg hnorm)
  rw [h1]
  exact mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)

/-- At the boundary: on the cone, for `K ≤ r`, `w(x) / det(ψx)^K ≤ det(ψx)^{r−K}`
(`e^{−Tr ψx} ≤ 1`). With `detR` continuous and `0` on `closure Ω \ Ω`, this makes the zero
extension of `w · G` vanish to order `r − K` at the boundary (`UBWishartIBP`, W5). -/
theorem weight_div_detR_pow_le_detR_pow {x : HE d} (hx : x ∈ posCone d) {K : ℕ}
    (hK : K ≤ rexp d) : weight x / detR x ^ K ≤ detR x ^ (rexp d - K) := by
  have hdet := detR_pos hx
  have htr : 0 ≤ trR x := (norm_nonneg x).trans (norm_le_trR hx)
  rw [weight_of_mem hx, div_le_iff₀ (pow_pos hdet K), ← pow_add, Nat.sub_add_cancel hK]
  exact mul_le_of_le_one_right (pow_nonneg hdet.le _) (Real.exp_le_one_iff.2 (by linarith))

/-! ### Integrability (W3) -/

namespace UBWishartAAux

/-- `(1 + t)^p e^{−t} ≤ (p + k)! · e · (1 + t)^{−k}` for `t ≥ 0`: from
`(1 + t)^(p+k) ≤ (p + k)! e^{1+t}` (`Real.pow_div_factorial_le_exp`). (A copy of
`UBLinearIBPAux.poly_exp_le`.) -/
theorem poly_exp_le (p k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(1 + t) ^ p * Real.exp (-t)‖ ≤
      ((p + k).factorial : ℝ) * Real.exp 1 * (1 + t) ^ (-((k : ℕ) : ℝ)) := by
  have ha : (0 : ℝ) < 1 + t := by linarith
  have hak : (0 : ℝ) < (1 + t) ^ k := pow_pos ha k
  have hfac : (0 : ℝ) < ((p + k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg ha.le p) (Real.exp_pos _).le),
    Real.rpow_neg ha.le, Real.rpow_natCast, le_mul_inv_iff₀ hak]
  have hkey := Real.pow_div_factorial_le_exp (x := 1 + t) ha.le (p + k)
  rw [div_le_iff₀ hfac] at hkey
  calc (1 + t) ^ p * Real.exp (-t) * (1 + t) ^ k
      = (1 + t) ^ (p + k) * Real.exp (-t) := by rw [pow_add]; ring
    _ ≤ (Real.exp (1 + t) * ((p + k).factorial : ℝ)) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hkey (Real.exp_pos _).le
    _ = ((p + k).factorial : ℝ) * Real.exp 1 * (Real.exp t * Real.exp (-t)) := by
        rw [Real.exp_add]; ring
    _ = ((p + k).factorial : ℝ) * Real.exp 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- `(1 + ‖x‖)^p e^{−‖x‖}` is integrable on `HE d` (a copy of `UBLinearIBP.integrable_poly_exp`,
which this file cannot import): `(1 + t)^{p+n+1} ≤ (p+n+1)! e^{1+t}` with `n = d²`, then
`integrable_one_add_norm`. -/
theorem integrable_one_add_norm_pow_mul_exp (d p : ℕ) :
    Integrable (fun x : HE d => (1 + ‖x‖) ^ p * Real.exp (-‖x‖)) := by
  have hr : (Module.finrank ℝ (HE d) : ℝ) < ((Module.finrank ℝ (HE d) + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hc : Continuous (fun x : HE d => (1 + ‖x‖) ^ p * Real.exp (-‖x‖)) := by fun_prop
  exact ((integrable_one_add_norm (μ := (volume : Measure (HE d))) hr).const_mul
    (((p + (Module.finrank ℝ (HE d) + 1)).factorial : ℝ) * Real.exp 1)).mono'
    hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x =>
      poly_exp_le p (Module.finrank ℝ (HE d) + 1) (norm_nonneg x))

end UBWishartAAux

/-- **W3, integrability template.** If `‖F x‖ ≤ C (1 + ‖x‖)^p / det(ψx)^K` on the cone with
`K ≤ r`, and `F` is a.e. strongly measurable on the cone, then `w F` is integrable.

Proof sketch: `w • F` is the indicator of the cone applied to `det^r e^{−Tr} • F`, measurable for
`volume.restrict (posCone d)` (`integrable_indicator_iff`); on the cone
`‖w F‖ ≤ |C| (1+‖x‖)^p · w/det^K ≤ |C| d^{d(r−K)} (1+‖x‖)^{p + d(r−K)} e^{−‖x‖}`
(`weight_div_detR_pow_le`), which is integrable
(`UBWishartAAux.integrable_one_add_norm_pow_mul_exp`). -/
theorem integrable_weight_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : HE d → V} {C : ℝ} {p K : ℕ}
    (hF : ∀ x ∈ posCone d, ‖F x‖ ≤ C * (1 + ‖x‖) ^ p / detR x ^ K) (hK : K ≤ rexp d)
    (hmeas : AEStronglyMeasurable F (volume.restrict (posCone d))) :
    Integrable (fun x => weight x • F x) := by
  have hfun : (fun x => weight x • F x) =
      (posCone d).indicator (fun x => (detR x ^ rexp d * Real.exp (-trR x)) • F x) := by
    funext x
    by_cases hx : x ∈ posCone d
    · rw [Set.indicator_of_mem hx, weight_of_mem hx]
    · rw [Set.indicator_of_notMem hx, weight_of_notMem hx, zero_smul]
  rw [hfun, integrable_indicator_iff (measurableSet_posCone d)]
  have hbd : Integrable (fun x : HE d => (|C| * (d : ℝ) ^ (d * (rexp d - K))) *
      ((1 + ‖x‖) ^ (p + d * (rexp d - K)) * Real.exp (-‖x‖))) :=
    (UBWishartAAux.integrable_one_add_norm_pow_mul_exp d (p + d * (rexp d - K))).const_mul _
  refine Integrable.mono' hbd.integrableOn
    (((continuous_detR.pow (rexp d)).mul continuous_trR.neg.rexp).aestronglyMeasurable.smul
      hmeas) ?_
  refine (ae_restrict_iff' (measurableSet_posCone d)).2
    (Filter.Eventually.of_forall fun x hx => ?_)
  have hdetK : 0 < detR x ^ K := pow_pos (detR_pos hx) K
  have hw : 0 ≤ weight x := weight_nonneg x
  have hnorm : ‖(detR x ^ rexp d * Real.exp (-trR x)) • F x‖ = weight x * ‖F x‖ := by
    rw [norm_smul, ← weight_of_mem hx, Real.norm_eq_abs, abs_of_nonneg hw]
  have hF' : ‖F x‖ ≤ |C| * (1 + ‖x‖) ^ p / detR x ^ K :=
    (hF x hx).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (by positivity) p)) hdetK.le)
  have hwd := weight_div_detR_pow_le hx hK
  calc ‖(detR x ^ rexp d * Real.exp (-trR x)) • F x‖ = weight x * ‖F x‖ := hnorm
    _ ≤ weight x * (|C| * (1 + ‖x‖) ^ p / detR x ^ K) := mul_le_mul_of_nonneg_left hF' hw
    _ = |C| * (1 + ‖x‖) ^ p * (weight x / detR x ^ K) := by ring
    _ ≤ |C| * (1 + ‖x‖) ^ p * ((d : ℝ) ^ (d * (rexp d - K)) * (1 + ‖x‖) ^ (d * (rexp d - K)) *
          Real.exp (-‖x‖)) := mul_le_mul_of_nonneg_left hwd (by positivity)
    _ = (|C| * (d : ℝ) ^ (d * (rexp d - K))) *
          ((1 + ‖x‖) ^ (p + d * (rexp d - K)) * Real.exp (-‖x‖)) := by rw [pow_add]; ring

/-- The template for functions bounded on the cone (`p = K = 0`). -/
theorem integrable_weight_mul_of_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : HE d → V} {C : ℝ} (hF : ∀ x ∈ posCone d, ‖F x‖ ≤ C)
    (hmeas : AEStronglyMeasurable F (volume.restrict (posCone d))) :
    Integrable (fun x => weight x • F x) :=
  integrable_weight_mul (p := 0) (K := 0) (fun x hx => by simpa using hF x hx)
    (Nat.zero_le _) hmeas

theorem integrable_weight (d : ℕ) : Integrable (weight (d := d)) := by
  have h := integrable_weight_mul_of_le (F := fun _ : HE d => (1 : ℝ)) (C := 1)
    (fun x _ => by simp) aestronglyMeasurable_const
  simpa using h

/-! ### Normalization and expectation -/

/-- W3: the normalization `Z = ∫ w`. -/
def Zc (d : ℕ) : ℝ := ∫ x : HE d, weight x

/-- W3: `Z > 0` (the weight is positive on the nonempty open cone, `volume_posCone_pos`). -/
theorem Zc_pos (d : ℕ) : 0 < Zc d := by
  have h0 : (0 : HE d → ℝ) ≤ weight := fun x => weight_nonneg x
  have h := (integral_pos_iff_support_of_nonneg h0 (integrable_weight d)).2
    (by rw [support_weight]; exact volume_posCone_pos d)
  exact h

/-- W3: the expectation `E[F] = Z⁻¹ ∫ w(x) F(x) dx` (complex-valued; FLAG-3). -/
def wexp (F : HE d → ℂ) : ℂ := (Zc d)⁻¹ • ∫ x, weight x • F x

theorem wexp_def (F : HE d → ℂ) : wexp F = (Zc d)⁻¹ • ∫ x, weight x • F x :=
  rfl

/-- `∫ w F = Z · E[F]` (the form in which `UBWishartIBP` meets the integration by parts). -/
theorem integral_weight_smul_eq (F : HE d → ℂ) : ∫ x, weight x • F x = Zc d • wexp F := by
  rw [wexp_def, smul_smul, mul_inv_cancel₀ (Zc_pos d).ne', one_smul]

/-- Only the values on the cone matter. -/
theorem wexp_congr {F G : HE d → ℂ} (h : ∀ x ∈ posCone d, F x = G x) : wexp F = wexp G := by
  have h' : (fun x => weight x • F x) = fun x => weight x • G x := by
    funext x
    by_cases hx : x ∈ posCone d
    · rw [h x hx]
    · rw [weight_of_notMem hx, zero_smul, zero_smul]
  rw [wexp_def, wexp_def, h']

theorem wexp_const (c : ℂ) : wexp (fun _ : HE d => c) = c := by
  rw [wexp_def, integral_smul_const]
  change (Zc d)⁻¹ • (Zc d • c) = c
  rw [smul_smul, inv_mul_cancel₀ (Zc_pos d).ne', one_smul]

theorem wexp_add {F G : HE d → ℂ} (hF : Integrable (fun x => weight x • F x))
    (hG : Integrable (fun x => weight x • G x)) :
    wexp (fun x => F x + G x) = wexp F + wexp G := by
  simp only [wexp_def, smul_add]
  rw [integral_add hF hG, smul_add]

theorem wexp_sub {F G : HE d → ℂ} (hF : Integrable (fun x => weight x • F x))
    (hG : Integrable (fun x => weight x • G x)) :
    wexp (fun x => F x - G x) = wexp F - wexp G := by
  simp only [wexp_def, smul_sub]
  rw [integral_sub hF hG, smul_sub]

theorem wexp_neg (F : HE d → ℂ) : wexp (fun x => -F x) = -wexp F := by
  simp only [wexp_def, smul_neg, integral_neg]

theorem wexp_const_mul (c : ℂ) (F : HE d → ℂ) : wexp (fun x => c * F x) = c * wexp F := by
  have h : (fun x => weight x • (c * F x)) = fun x => c * (weight x • F x) :=
    funext fun x => (mul_smul_comm (weight x) c (F x)).symm
  rw [wexp_def, wexp_def, h, integral_const_mul]
  exact (mul_smul_comm (Zc d)⁻¹ c _).symm

theorem wexp_mul_const (F : HE d → ℂ) (c : ℂ) : wexp (fun x => F x * c) = wexp F * c := by
  rw [show (fun x => F x * c) = fun x => c * F x from funext fun x => mul_comm _ _,
    wexp_const_mul, mul_comm]

theorem wexp_sum {ι : Type*} (s : Finset ι) {F : ι → HE d → ℂ}
    (hF : ∀ i ∈ s, Integrable (fun x => weight x • F i x)) :
    wexp (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, wexp (F i) := by
  simp only [wexp_def, Finset.smul_sum]
  rw [integral_finsetSum s hF, Finset.smul_sum]

/-- The expectation commutes with complex conjugation (`integral_conj`; `w` and `Z` are real). -/
theorem star_wexp (F : HE d → ℂ) : star (wexp F) = wexp (fun x => star (F x)) := by
  have h1 : ∫ x, weight x • star (F x) = star (∫ x, weight x • F x) := by
    have h := integral_conj (μ := (volume : Measure (HE d))) (f := fun x => weight x • F x)
    simp only [starRingEnd_apply, star_smul, star_trivial] at h
    exact h
  simp only [wexp_def]
  rw [h1, star_smul, star_trivial ((Zc d)⁻¹)]

/-- Positivity: if `F ≥ 0` on the cone (in the order of `ℂ`: real and nonnegative) then
`E[F] ≥ 0`. No integrability is needed (`integral_ofReal`, `integral_nonneg`). -/
theorem wexp_nonneg {F : HE d → ℂ} (hF : ∀ x ∈ posCone d, 0 ≤ F x) : 0 ≤ wexp F := by
  have hpt : ∀ x, weight x • F x = ((weight x * (F x).re : ℝ) : ℂ) := by
    intro x
    by_cases hx : x ∈ posCone d
    · have him : (F x).im = 0 := (Complex.nonneg_iff.1 (hF x hx)).2.symm
      apply Complex.ext
      · simp only [Complex.smul_re, smul_eq_mul, Complex.ofReal_re]
      · simp only [Complex.smul_im, smul_eq_mul, Complex.ofReal_im, him, mul_zero]
    · rw [weight_of_notMem hx, zero_smul, zero_mul, Complex.ofReal_zero]
  have hnn : ∀ x, 0 ≤ weight x * (F x).re := by
    intro x
    by_cases hx : x ∈ posCone d
    · exact mul_nonneg (weight_nonneg x) (Complex.nonneg_iff.1 (hF x hx)).1
    · rw [weight_of_notMem hx, zero_mul]
  rw [wexp_def]
  simp only [hpt]
  rw [integral_complex_ofReal, Complex.real_smul, ← Complex.ofReal_mul]
  exact Complex.zero_le_real.2 (mul_nonneg (inv_nonneg.2 (Zc_pos d).le) (integral_nonneg hnn))

/-- Strict positivity: if `F > 0` on the cone and `w F` is integrable, then `E[F] > 0`
(`integral_pos_iff_support_of_nonneg`: the support of `w · Re F` is the cone, which has positive
measure). -/
theorem wexp_pos {F : HE d → ℂ} (hF : ∀ x ∈ posCone d, 0 < F x)
    (hint : Integrable (fun x => weight x • F x)) : 0 < wexp F := by
  have hpt : ∀ x, weight x • F x = ((weight x * (F x).re : ℝ) : ℂ) := by
    intro x
    by_cases hx : x ∈ posCone d
    · have him : (F x).im = 0 := (Complex.pos_iff.1 (hF x hx)).2.symm
      apply Complex.ext
      · simp only [Complex.smul_re, smul_eq_mul, Complex.ofReal_re]
      · simp only [Complex.smul_im, smul_eq_mul, Complex.ofReal_im, him, mul_zero]
    · rw [weight_of_notMem hx, zero_smul, zero_mul, Complex.ofReal_zero]
  have hnn : ∀ x, 0 ≤ weight x * (F x).re := by
    intro x
    by_cases hx : x ∈ posCone d
    · exact mul_nonneg (weight_nonneg x) (Complex.pos_iff.1 (hF x hx)).1.le
    · rw [weight_of_notMem hx, zero_mul]
  have hint' : Integrable (fun x => weight x * (F x).re) := by
    refine hint.re.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [hpt x, RCLike.re_to_complex, Complex.ofReal_re]
  have hsupp : Function.support (fun x => weight x * (F x).re) = posCone d := by
    ext x
    rw [Function.mem_support]
    constructor
    · intro h
      by_contra hx
      exact h (by rw [weight_of_notMem hx, zero_mul])
    · intro hx
      exact (mul_pos (weight_pos hx) (Complex.pos_iff.1 (hF x hx)).1).ne'
  have hpos : 0 < ∫ x, weight x * (F x).re := by
    rw [integral_pos_iff_support_of_nonneg (fun x => hnn x) hint', hsupp]
    exact volume_posCone_pos d
  rw [wexp_def]
  simp only [hpt]
  rw [integral_complex_ofReal, Complex.real_smul, ← Complex.ofReal_mul]
  exact Complex.zero_lt_real.2 (mul_pos (inv_pos.2 (Zc_pos d)) hpos)

/-! ### The random density matrix `τ = ψx / Tr ψx` -/

/-- W3: `τ(x) = ψx / Tr ψx`, a density matrix for `x` in the cone (`d ≥ 1`). -/
def tau (x : HE d) : Matrix (Fin d) (Fin d) ℂ := (trR x)⁻¹ • hermCoord d x

theorem tau_def (x : HE d) : tau x = (trR x)⁻¹ • hermCoord d x :=
  rfl

theorem tau_apply (x : HE d) (a b : Fin d) : tau x a b = (trR x)⁻¹ • hermCoord d x a b :=
  rfl

theorem tau_isHermitian (x : HE d) : (tau x).IsHermitian :=
  (hermCoord_isHermitian x).smul (IsSelfAdjoint.all _)

/-- `Tr τ = 1` on the cone (needs `d ≥ 1`). -/
theorem trace_tau [NeZero d] {x : HE d} (hx : x ∈ posCone d) : (tau x).trace = 1 := by
  rw [tau_def, Matrix.trace_smul, trace_hermCoord, Complex.real_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (trR_pos hx).ne', Complex.ofReal_one]

/-- `ψx = Tr ψx • τ(x)` on the cone (needs `d ≥ 1`). -/
theorem trR_smul_tau [NeZero d] {x : HE d} (hx : x ∈ posCone d) :
    trR x • tau x = hermCoord d x := by
  rw [tau_def, smul_smul, mul_inv_cancel₀ (trR_pos hx).ne', one_smul]

/-- `τ ≻ 0` on the cone (for `d = 0` every `0 × 0` matrix is positive definite). -/
theorem tau_posDef {x : HE d} (hx : x ∈ posCone d) : (tau x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (tau_isHermitian x) fun v hv => ?_
  obtain ⟨i, -⟩ := Function.ne_iff.1 hv
  haveI : NeZero d := NeZero.of_pos i.pos
  rw [tau_def, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]
  exact mul_pos (Complex.zero_lt_real.2 (inv_pos.2 (trR_pos hx)))
    ((mem_posCone.1 hx).dotProduct_mulVec_pos hv)

/-- `|τ_{ab}| ≤ 1` on the cone: `|ψx_{ab}| ≤ ‖x‖ ≤ Tr ψx` (`norm_hermCoord_apply_le`,
`norm_le_trR`). -/
theorem norm_tau_apply_le {x : HE d} (hx : x ∈ posCone d) (a b : Fin d) : ‖tau x a b‖ ≤ 1 := by
  haveI : NeZero d := NeZero.of_pos a.pos
  have htr := trR_pos hx
  rw [tau_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos htr, inv_mul_le_iff₀ htr,
    mul_one]
  exact (norm_hermCoord_apply_le x a b).trans (norm_le_trR hx)

/-- W4.5: `τ(U · U†) = U τ U†`. -/
theorem tau_conjIso {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (x : HE d) : tau (conjIso hU x) = U * tau x * Uᴴ := by
  rw [tau_def, tau_def, hermCoord_conjIso, trR_conjIso, Matrix.mul_smul, Matrix.smul_mul]

/-- `τ` is continuous on the cone (`Tr ψx > 0` there for `d ≥ 1`; `HE 0` is a point). -/
theorem continuousOn_tau (d : ℕ) : ContinuousOn (tau (d := d)) (posCone d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine (continuous_of_const fun x y => ?_).continuousOn
    ext i j
    exact Fin.elim0 i
  · haveI : NeZero d := NeZero.of_pos hd
    exact (continuous_trR.continuousOn.inv₀ fun x hx => (trR_pos hx).ne').smul
      continuous_hermCoord.continuousOn

/-! ### `Y = τ⁻¹` -/

/-- W3: `Y = τ⁻¹` (the paper's `Y = τ^{-1}`). -/
def Yinv (x : HE d) : Matrix (Fin d) (Fin d) ℂ := (tau x)⁻¹

theorem Yinv_def (x : HE d) : Yinv x = (tau x)⁻¹ :=
  rfl

/-- `Y = Tr ψx • (ψx)⁻¹`, for every `x` (both sides are `0` if `Tr ψx = 0` or `ψx` is singular). -/
theorem Yinv_eq_smul_inv (x : HE d) : Yinv x = trR x • (hermCoord d x)⁻¹ := by
  rw [Yinv_def, tau_def]
  by_cases ht : trR x = 0
  · rw [ht, _root_.inv_zero, zero_smul, zero_smul, Matrix.inv_zero]
  by_cases hA : IsUnit (hermCoord d x).det
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht, one_smul,
      Matrix.nonsing_inv_mul _ hA]
  · have hA0 : (hermCoord d x).det = 0 := by
      by_contra h
      exact hA (isUnit_iff_ne_zero.2 h)
    have hsm : (trR x)⁻¹ • hermCoord d x = (((trR x)⁻¹ : ℝ) : ℂ) • hermCoord d x := by
      ext i j
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hA, smul_zero,
      Matrix.nonsing_inv_apply_not_isUnit]
    rw [hsm, Matrix.det_smul, hA0, mul_zero]
    exact not_isUnit_zero

theorem Yinv_mul_tau {x : HE d} (hx : x ∈ posCone d) : Yinv x * tau x = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (tau_posDef hx).det_pos.ne')

theorem tau_mul_Yinv {x : HE d} (hx : x ∈ posCone d) : tau x * Yinv x = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (tau_posDef hx).det_pos.ne')

theorem Yinv_isHermitian (x : HE d) : (Yinv x).IsHermitian :=
  (tau_isHermitian x).inv

theorem Yinv_posDef {x : HE d} (hx : x ∈ posCone d) : (Yinv x).PosDef :=
  (tau_posDef hx).inv

/-- Growth of `Y` on the cone: `|Y_{ab}| ≤ d! (1 + ‖x‖)^d / det ψx`, from
`Y = Tr ψx · adj(ψx) / det ψx`, `|adj(ψx)_{ab}| ≤ (d−1)! (1+‖x‖)^{d−1}`
(`norm_adjugate_hermCoord_le`) and `Tr ψx ≤ d ‖x‖` (`abs_trR_le`). -/
theorem norm_Yinv_apply_le {x : HE d} (hx : x ∈ posCone d) (a b : Fin d) :
    ‖Yinv x a b‖ ≤ (d.factorial : ℝ) * (1 + ‖x‖) ^ d / detR x := by
  have hdet := detR_pos hx
  have htr0 : 0 ≤ trR x := (norm_nonneg x).trans (norm_le_trR hx)
  have htr : trR x ≤ (d : ℝ) * (1 + ‖x‖) :=
    ((le_abs_self _).trans (abs_trR_le x)).trans
      (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg x]) (Nat.cast_nonneg d))
  have hYab : Yinv x a b =
      (trR x : ℂ) * (((detR x : ℂ))⁻¹ * (hermCoord d x).adjugate a b) := by
    rw [Yinv_eq_smul_inv, Matrix.inv_def, det_hermCoord, Ring.inverse_eq_inv]
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  have hadj := norm_adjugate_hermCoord_le x a b
  rw [hYab]
  simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htr0,
    abs_of_pos hdet]
  have hinv : 0 ≤ (detR x)⁻¹ := (inv_pos.2 hdet).le
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := a.pos; omega⟩
  rw [Nat.add_sub_cancel] at hadj
  calc trR x * ((detR x)⁻¹ * ‖(hermCoord (n + 1) x).adjugate a b‖)
      ≤ (((n + 1 : ℕ) : ℝ) * (1 + ‖x‖)) *
          ((detR x)⁻¹ * ((n.factorial : ℝ) * (1 + ‖x‖) ^ n)) :=
        mul_le_mul htr (mul_le_mul_of_nonneg_left hadj hinv)
          (mul_nonneg hinv (norm_nonneg _)) (by positivity)
    _ = ((n + 1).factorial : ℝ) * (1 + ‖x‖) ^ (n + 1) / detR x := by
        rw [Nat.factorial_succ]
        push_cast
        ring

/-- `Y` is continuous on the cone (`Y = Tr ψx • det(ψx)⁻¹ • adj(ψx)` with `det ψx > 0`). -/
theorem continuousOn_Yinv (d : ℕ) : ContinuousOn (Yinv (d := d)) (posCone d) := by
  have h1 : ContinuousOn (fun x : HE d =>
      trR x • (((detR x : ℂ))⁻¹ • (hermCoord d x).adjugate)) (posCone d) := by
    refine continuous_trR.continuousOn.smul
      (ContinuousOn.smul ?_ continuous_hermCoord.matrix_adjugate.continuousOn)
    exact (Complex.continuous_ofReal.comp continuous_detR).continuousOn.inv₀ fun x hx =>
      Complex.ofReal_ne_zero.2 (detR_pos hx).ne'
  refine h1.congr fun x _ => ?_
  rw [Yinv_eq_smul_inv, Matrix.inv_def, det_hermCoord, Ring.inverse_eq_inv]

end

end UB
end Indefinite
