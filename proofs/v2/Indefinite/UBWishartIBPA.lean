import Indefinite.UBWishart
import Indefinite.UBLinearIBP
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Integration by parts on the middle ensemble, part A: the field, the weight and `upper-ibp`

Paper: Appendix G (`decoder.tex`), §G.2 "Preparing the middle ports" (`sec:ub-ports`),
eq. `(upper-ibp)`: "Put `Y = τ^{-1}` and `c = d² − 1 + rd`. For a constant matrix `H`, the
tangent field `H − (Tr H)τ` has divergence `−(d² − 1) Tr H`. Integrating by parts gives
`E ∂_{H−(Tr H)τ} F(τ) = E[(c Tr H − r Tr(YH)) F(τ)]`. We extend from Hermitian `H` by linearity.
The density times each function below is polynomial with a determinant factor, hence vanishes at
the boundary."

Plan: upper-bound outline §2.4 (W5 zero extension, W6 integration by parts for linear fields,
B6 steps 1–4) and §5.2 module 14 (`UBWishartIBP`); Tier C outline §5.5, row
`UBWishartIBP` ("IBP identities; zero extension at the boundary (FLAG-2)"), and Part 7, P2. By the
size rule of master plan §3.2 the module `UBWishartIBP` is split in two: this file holds the
generic identity `upper_ibp` (B6 steps 1–4) and its ingredients; `UBWishartIBP` imports it and
adds the two instances (entries of `τ^{⊗N}` and of `Y^j`) with the `ℂ`-linear extension in `H`
(B6 step 5). Consumers import `UBWishartIBP` only.

## Formal route (FLAG-2)

The paper integrates by parts on the trace-one slice and dismisses the boundary in one line. Here
everything lives on the Euclidean space `HE d` of Hilbert–Schmidt coordinates (`UBHermCoord`,
`ψ = hermCoord d`), with the weight `w = 1_Ω det(ψx)^r e^{−Tr ψx}` of `UBWishartA` on the open
cone `Ω = posCone d`:
* the paper's tangent field becomes the *linear* field
  `L_H x = ψ⁻¹((Tr ψx) H − (Tr H) ψx)` (`ibpField`; `hermCoord_ibpField`). Along it the trace is
  constant (`trR_ibpField`) and `τ` moves on the line `τ + ε (H − (Tr H) τ)`
  (`tau_add_smul_ibpField`); its trace (divergence) is `−(d² − 1) Re Tr H` (`trace_field`);
* the weight is differentiable on `Ω` with logarithmic derivative
  `dlogWeight x = r Re Tr((ψx)⁻¹ ψ ·) − Tr ψ ·` (`hasFDerivAt_weight`, from the Jacobi formula
  `jacobi_line`); along the field it is `r (Re Tr(YH) − d Re Tr H)` (`dlogWeight_field`);
* the zero extension `w · G` is differentiable everywhere when `G` is differentiable on `Ω` and
  `‖G‖ ≤ C (1 + ‖x‖)^p det(ψx)^{−K}` with `K + 2 ≤ r`: at a boundary point `det ψ = 0`, so
  `w · G = O(det^{r−K}) = O(‖y − x₀‖²)` (`hasFDerivAt_weight_mul_frontier`,
  `differentiable_weight_mul`);
* `UBLinearIBP.integral_linear_field_zero_ext_of_exp_bound` (W6) then gives `upper_ibp`.

The plan's hypothesis `K + 3 ≤ r` (W5) is weakened to `K + 2 ≤ r`, which is what the argument
needs; with `r = 4d` the instance `F = (Y²)_{ab}` (`K = 2`) then also covers `d = 1`.

## Contents

* `ibpField H` (the plan's `field`, renamed: `field` is a Mathlib tactic keyword), defined for
  every matrix `H` as `x ↦ (Tr ψx) • ψ⁻¹ H − (Re Tr H) • x`; `ibpField_apply`,
  `hermCoord_ibpField`, `trR_ibpField`, `tau_add_smul_ibpField`, `trace_field` (B6.1);
* `jacobi_line` (the derivative of `ε ↦ det(X + εK)` at `0`, for invertible `X`);
* `dlogWeight x : HE d →L[ℝ] ℝ`, `dlogWeight_apply`, `hasFDerivAt_weight`, `dlogWeight_field`
  (B6.2), `norm_dlogWeight_le`;
* zero extension (W5): `hasFDerivAt_weight_mul_of_mem`, `hasFDerivAt_weight_mul_frontier`,
  `differentiable_weight_mul`;
* **`upper_ibp`** (B6.3–4, Hermitian `H`): `E[DG(x)[L_H x]] = E[(c Tr H − r Tr(YH)) G]`;
* growth and integrability of polynomials in `Y` (for `UBWishartIBP`, `UBInverseMoments`):
  `integrable_weight_mul_of_continuousOn`, `norm_Ypow_apply_le`,
  `integrable_weight_mul_Ypow_apply_mul`, `integrable_weight_mul_Ypow_apply`.

Notation: `r = rexp d = 4d` and `c = cW d = d² − 1 + rd` (`UBWishartA`). Do not `open Real` in
files that use `rexp` (see the warning in `UBWishartA`).

Edge cases: every statement holds for every `d`; `d ≥ 1` is needed only where `[NeZero d]` is
assumed, and in `upper_ibp` it follows from `K + 2 ≤ rexp d`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

namespace Indefinite.UB

noncomputable section

variable {d : ℕ}

namespace UBWishartIBPAAux

/-- The trace of a Hermitian matrix is real. -/
theorem trace_eq_ofReal_re {n : Type*} [Fintype n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    H.trace = (H.trace.re : ℂ) := by
  have h : star H.trace = H.trace := by
    rw [← Matrix.trace_conjTranspose, hH.eq]
  exact (Complex.conj_eq_iff_re.1 h).symm

/-- The trace of a product of two Hermitian matrices is real. -/
theorem trace_mul_eq_ofReal_re {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace = ((A * B).trace.re : ℂ) := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  exact (Complex.conj_eq_iff_re.1 h).symm

/-- A non-identity permutation cannot fix every element other than a single `i`. -/
theorem exists_ne_fixed_of_ne_one {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Equiv.Perm n} (hσ : σ ≠ 1) (i : n) :
    ∃ j ∈ Finset.univ.erase i, σ j ≠ j := by
  by_contra h
  push Not at h
  apply hσ
  ext k
  by_cases hk : k = i
  · subst hk
    by_contra hki
    have h1 : σ (σ k) = σ k := h (σ k) (Finset.mem_erase.2 ⟨hki, Finset.mem_univ _⟩)
    exact hki (σ.injective h1)
  · exact h k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩)

/-- Derivative of `ε ↦ det(1 + ε M)` at `0` is `Tr M`. -/
theorem hasDerivAt_det_one_add_smul {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    HasDerivAt (fun ε : ℝ => ((1 : Matrix n n ℂ) + ε • M).det) M.trace 0 := by
  have hterm : ∀ σ : Equiv.Perm n,
      HasDerivAt (fun ε : ℝ => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : n, ((1 : Matrix n n ℂ) + ε • M) (σ i) i)
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * if σ = 1 then M.trace else 0) 0 := by
    intro σ
    have hf : ∀ i ∈ (Finset.univ : Finset n),
        HasDerivAt (fun ε : ℝ => ((1 : Matrix n n ℂ) + ε • M) (σ i) i) (M (σ i) i) 0 := by
      intro i _
      have h1 := ((hasDerivAt_id' (0 : ℝ)).smul_const (M (σ i) i)).const_add
        ((1 : Matrix n n ℂ) (σ i) i)
      simpa only [Matrix.add_apply, Matrix.smul_apply, one_smul] using h1
    have hprod := HasDerivAt.fun_finsetProd hf
    have hval : (∑ i : n, (∏ j ∈ Finset.univ.erase i,
          ((1 : Matrix n n ℂ) + (0 : ℝ) • M) (σ j) j) • M (σ i) i) =
        if σ = 1 then M.trace else 0 := by
      simp only [zero_smul, add_zero, smul_eq_mul]
      split_ifs with hσ
      · subst hσ
        refine (Finset.sum_congr rfl fun i _ => ?_).trans rfl
        have h1 : ∏ j ∈ Finset.univ.erase i, (1 : Matrix n n ℂ) ((1 : Equiv.Perm n) j) j = 1 :=
          Finset.prod_eq_one fun j _ => by rw [Equiv.Perm.one_apply, Matrix.one_apply_eq]
        rw [h1, one_mul, Equiv.Perm.one_apply]
        rfl
      · refine Finset.sum_eq_zero fun i _ => ?_
        obtain ⟨j, hj_mem, hj_ne⟩ := exists_ne_fixed_of_ne_one hσ i
        rw [Finset.prod_eq_zero (f := fun k => (1 : Matrix n n ℂ) (σ k) k) hj_mem
          (Matrix.one_apply_ne hj_ne), zero_mul]
    exact (hprod.congr_deriv hval).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm n)))
    fun σ _ => hterm σ
  have hdet_eq : (fun ε : ℝ => ((1 : Matrix n n ℂ) + ε • M).det) =
      fun ε : ℝ => ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : n, ((1 : Matrix n n ℂ) + ε • M) (σ i) i :=
    funext fun ε => Matrix.det_apply' _
  have htr : (∑ σ : Equiv.Perm n,
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * if σ = 1 then M.trace else 0) = M.trace := by
    rw [Fintype.sum_eq_single (1 : Equiv.Perm n)]
    · simp
    · intro σ hσ
      simp [hσ]
  rw [hdet_eq]
  exact hsum.congr_deriv htr

/-- The Fréchet derivative candidate for `detR` on the cone. -/
def ddetR (x : HE d) : HE d →L[ℝ] ℝ :=
  detR x • LinearMap.toContinuousLinearMap
    (Complex.reLm ∘ₗ Matrix.traceLinearMap (Fin d) ℝ ℂ ∘ₗ
      LinearMap.mulLeft ℝ (hermCoord d x)⁻¹ ∘ₗ hermCoord d)

theorem ddetR_apply (x v : HE d) :
    ddetR x v = detR x * ((hermCoord d x)⁻¹ * hermCoord d v).trace.re :=
  rfl

/-- `n * a^(n - 1) * a = n * a^n` for all `n : ℕ` and `a : ℝ` (including `n = 0`). -/
theorem nat_mul_pow_sub_one_mul (n : ℕ) (a : ℝ) :
    (n : ℝ) * a ^ (n - 1) * a = (n : ℝ) * a ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- Entry bound for `(ψx)⁻¹` on the cone. -/
theorem norm_inv_hermCoord_apply_le {x : HE d} (hx : x ∈ posCone d) (a b : Fin d) :
    ‖(hermCoord d x)⁻¹ a b‖ ≤ ((d - 1).factorial : ℝ) * (1 + ‖x‖) ^ (d - 1) / detR x := by
  have hdet := detR_pos hx
  have hinv : (hermCoord d x)⁻¹ a b = ((detR x : ℂ))⁻¹ * (hermCoord d x).adjugate a b := by
    rw [Matrix.inv_def, det_hermCoord, Ring.inverse_eq_inv]
    simp only [Matrix.smul_apply, smul_eq_mul]
  rw [hinv, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdet, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_adjugate_hermCoord_le x a b) (inv_nonneg.2 hdet.le)

/-- Operator norm bound for `L.smulRight c`. -/
theorem norm_smulRight_le {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L : E →L[ℝ] ℝ) (c : V) :
    ‖L.smulRight c‖ ≤ ‖L‖ * ‖c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul]
  calc ‖L v‖ * ‖c‖ ≤ (‖L‖ * ‖v‖) * ‖c‖ :=
        mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg c)
    _ = ‖L‖ * ‖c‖ * ‖v‖ := by ring

/-- `detR x ≤ d^d (1 + ‖x‖)^d` on the cone. -/
theorem detR_le_pow_one_add_norm {x : HE d} (hx : x ∈ posCone d) :
    detR x ≤ (d : ℝ) ^ d * (1 + ‖x‖) ^ d := by
  have htr0 : 0 ≤ trR x := (norm_nonneg x).trans (norm_le_trR hx)
  have htr : trR x ≤ (d : ℝ) * (1 + ‖x‖) :=
    ((le_abs_self _).trans (abs_trR_le x)).trans
      (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg x]) (Nat.cast_nonneg d))
  calc detR x ≤ trR x ^ d := detR_le_trR_pow hx
    _ ≤ ((d : ℝ) * (1 + ‖x‖)) ^ d := pow_le_pow_left₀ htr0 htr d
    _ = (d : ℝ) ^ d * (1 + ‖x‖) ^ d := mul_pow _ _ _

end UBWishartIBPAAux

open UBWishartIBPAAux

/-! ### The linear field `L_H` (B6.1) -/

/-- **B6, the linear field** (the plan's `field`; renamed because `field` is a Mathlib tactic
keyword): `L_H x = (Tr ψx) • ψ⁻¹ H − (Re Tr H) • x`. For Hermitian `H` this is
`ψ⁻¹((Tr ψx) H − (Tr H) ψx)` (`hermCoord_ibpField`), the paper's tangent field `H − (Tr H) τ`
scaled by `Tr ψx`: along `L_H` the trace is constant (`trR_ibpField`) and `τ` moves in the
direction `H − (Tr H) τ` (`tau_add_smul_ibpField`). For non-Hermitian `H` it is some linear
field; only Hermitian `H` are used. -/
def ibpField (H : Matrix (Fin d) (Fin d) ℂ) : HE d →ₗ[ℝ] HE d :=
  (trRLin d).smulRight (hermCoordInv d H) - H.trace.re • LinearMap.id

theorem ibpField_apply (H : Matrix (Fin d) (Fin d) ℂ) (x : HE d) :
    ibpField H x = trR x • hermCoordInv d H - H.trace.re • x :=
  rfl

/-- For Hermitian `H`: `ψ(L_H x) = (Tr ψx) H − (Tr H) ψx`. -/
theorem hermCoord_ibpField {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (x : HE d) :
    hermCoord d (ibpField H x) = (trR x : ℂ) • H - H.trace • hermCoord d x := by
  rw [ibpField_apply, map_sub, map_smul, map_smul, hermCoord_hermCoordInv hH]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [← trace_eq_ofReal_re hH]

/-- The trace is constant along `L_H`: `Tr ψ(L_H x) = (Tr ψx)(Tr H) − (Tr H)(Tr ψx) = 0`. -/
theorem trR_ibpField {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (x : HE d) :
    trR (ibpField H x) = 0 := by
  have h : (hermCoord d (ibpField H x)).trace = 0 := by
    rw [hermCoord_ibpField hH, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      trace_hermCoord, smul_eq_mul, smul_eq_mul]
    ring
  simp only [trR, h, Complex.zero_re]

/-- Along the field `τ` moves on a line: `τ(x + ε L_H x) = τ(x) + ε (H − (Tr H) τ(x))` on the cone
(`d ≥ 1`). This is the paper's "tangent field `H − (Tr H)τ`"; with `hasDerivAt_tpow_apply`
(`UBProdOp`) it gives the derivative of `τ^{⊗N}` along `L_H`. -/
theorem tau_add_smul_ibpField [NeZero d] {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {x : HE d} (hx : x ∈ posCone d) (ε : ℝ) :
    tau (x + ε • ibpField H x) = tau x + ε • (H - H.trace • tau x) := by
  have htr : trR (x + ε • ibpField H x) = trR x := by
    rw [← trRLin_apply, map_add, map_smul, trRLin_apply, trRLin_apply, trR_ibpField hH,
      smul_zero, add_zero]
  have hne : ((trR x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (trR_pos hx).ne'
  rw [tau_def, tau_def, htr, map_add, map_smul, hermCoord_ibpField hH]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
    smul_eq_mul, Complex.ofReal_inv]
  linear_combination ((ε : ℂ) * H i j) * inv_mul_cancel₀ hne

/-- **B6.1, the divergence.** `tr L_H = Re Tr H − d² Re Tr H = −(d² − 1) Re Tr H`
(`trace_smulRight_sub_smul_id`, `trR_hermCoordInv`, `finrank_HE`). -/
theorem trace_field {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    LinearMap.trace ℝ (HE d) (ibpField H) = -(((d : ℝ) ^ 2 - 1) * H.trace.re) := by
  rw [ibpField, trace_smulRight_sub_smul_id, trRLin_apply, trR_hermCoordInv hH, finrank_HE]
  push_cast
  ring

/-! ### The Jacobi formula and the derivative of the weight (B6.2) -/

/-- **Jacobi's formula on a line** (B6.2): for invertible `X`,
`d/dε det(X + εK) |_{ε=0} = det X · Tr(X⁻¹ K)`. (The plan assumes `X ≻ 0`; invertibility is what
is used.)

Proof sketch: `X + εK = X (1 + (ε : ℂ) • X⁻¹K)` (`Matrix.mul_nonsing_inv`), so
`det(X + εK) = det X · det(1 + ε X⁻¹K)` (`Matrix.det_mul`), and by `Matrix.det_one_add_smul`
`det(1 + εM) = 1 + Tr M · ε + q(ε) ε²` with `q` a polynomial evaluation; differentiate at `0`. -/
theorem jacobi_line {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ}
    (hX : IsUnit X.det) (K : Matrix n n ℂ) :
    HasDerivAt (fun ε : ℝ => (X + ε • K).det) (X.det * (X⁻¹ * K).trace) 0 := by
  have hmul : ∀ ε : ℝ, X + ε • K = X * ((1 : Matrix n n ℂ) + ε • (X⁻¹ * K)) := fun ε => by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv X hX, Matrix.one_mul]
  have hdet : (fun ε : ℝ => (X + ε • K).det) =
      fun ε : ℝ => X.det * ((1 : Matrix n n ℂ) + ε • (X⁻¹ * K)).det :=
    funext fun ε => by rw [hmul ε, Matrix.det_mul]
  rw [hdet]
  exact (hasDerivAt_det_one_add_smul (X⁻¹ * K)).const_mul X.det

/-- The logarithmic derivative of the weight at `x` (meaningful on the cone):
`dlogWeight x v = r Re Tr((ψx)⁻¹ ψv) − Tr ψv` (`hasFDerivAt_weight`). -/
def dlogWeight (x : HE d) : HE d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((rexp d : ℝ) • (Complex.reLm ∘ₗ Matrix.traceLinearMap (Fin d) ℝ ℂ ∘ₗ
      LinearMap.mulLeft ℝ (hermCoord d x)⁻¹ ∘ₗ hermCoord d) - trRLin d)

theorem dlogWeight_apply (x v : HE d) :
    dlogWeight x v = (rexp d : ℝ) * ((hermCoord d x)⁻¹ * hermCoord d v).trace.re - trR v :=
  rfl

/-- **The derivative of the weight on the cone**: `Dw(x) = w(x) · dlogWeight x`.

Proof sketch: near `x` the weight is `det(ψ·)^r e^{−Tr ψ·}` (`weight_eventuallyEq`). `detR` is
smooth (`contDiff_detR`); its derivative in the direction `v` is the line derivative, which by
`jacobi_line` (with `X = ψx`, `K = ψv`, `ψ(x + εv) = ψx + ε • ψv`, `det_hermCoord`, and
`Complex.reCLM`) is `detR x · Re Tr((ψx)⁻¹ ψv)`. Then the chain and product rules
(`HasFDerivAt.pow`, `HasFDerivAt.exp`, `HasFDerivAt.mul`, `HasFDerivAt.congr_of_eventuallyEq`)
and `detR x ≠ 0` (`detR_pos`). -/
private theorem hasFDerivAt_detR {x : HE d} (hx : x ∈ posCone d) :
    HasFDerivAt detR (ddetR x) x := by
  have hF : HasFDerivAt detR (fderiv ℝ detR x) x :=
    (contDiff_detR.differentiable (by simp) x).hasFDerivAt
  refine hF.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hγ : HasDerivAt (fun ε : ℝ => x + ε • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have h1 : HasDerivAt (fun ε : ℝ => detR (x + ε • v)) (fderiv ℝ detR x v) 0 :=
    hF.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
  have hdet_ne : (hermCoord d x).det ≠ 0 := by
    rw [det_hermCoord]
    exact Complex.ofReal_ne_zero.2 (detR_pos hx).ne'
  have hjac := jacobi_line (isUnit_iff_ne_zero.2 hdet_ne) (hermCoord d v)
  have h2 : HasDerivAt (fun ε : ℝ => detR (x + ε • v)) (ddetR x v) 0 := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hjac
    have hfun : (fun ε : ℝ => detR (x + ε • v)) =
        Complex.reCLM ∘ fun ε : ℝ => (hermCoord d x + ε • hermCoord d v).det := by
      funext ε
      simp only [Function.comp_apply, Complex.reCLM_apply, detR, map_add, map_smul]
    rw [hfun]
    refine hre.congr_deriv ?_
    simp only [Complex.reCLM_apply, det_hermCoord, Complex.re_ofReal_mul, ddetR_apply]
  exact h1.unique h2

theorem hasFDerivAt_weight {x : HE d} (hx : x ∈ posCone d) :
    HasFDerivAt weight (weight x • dlogWeight x) x := by
  have hpow : HasFDerivAt (fun y : HE d => detR y ^ rexp d)
      ((rexp d • detR x ^ (rexp d - 1)) • ddetR x) x :=
    (hasFDerivAt_detR hx).pow (rexp d)
  have htr : HasFDerivAt (fun y : HE d => -trR y)
      (-LinearMap.toContinuousLinearMap (trRLin d)) x := by
    have h := (LinearMap.toContinuousLinearMap (trRLin d)).hasFDerivAt (x := x)
    exact h.neg
  have hexp : HasFDerivAt (fun y : HE d => Real.exp (-trR y))
      (Real.exp (-trR x) • -LinearMap.toContinuousLinearMap (trRLin d)) x :=
    htr.exp
  have hprod := hpow.fun_mul hexp
  refine (hprod.congr_fderiv ?_).congr_of_eventuallyEq (weight_eventuallyEq hx)
  ext v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.neg_apply, LinearMap.coe_toContinuousLinearMap', trRLin_apply,
    ddetR_apply, dlogWeight_apply, weight_of_mem hx, smul_eq_mul, nsmul_eq_mul]
  have hmul := nat_mul_pow_sub_one_mul (rexp d) (detR x)
  linear_combination Real.exp (-trR x) * ((hermCoord d x)⁻¹ * hermCoord d v).trace.re * hmul

/-- **B6.2, the logarithmic derivative along the field**: for Hermitian `H` and `x` in the cone,
`dlogWeight x (L_H x) = r (Re Tr(YH) − d Re Tr H)`.

Proof sketch: `dlogWeight_apply`, `hermCoord_ibpField`, `trR_ibpField`;
`(ψx)⁻¹ ((Tr ψx) H − (Tr H) ψx) = (Tr ψx) (ψx)⁻¹ H − (Tr H) 1` (`Matrix.nonsing_inv_mul`, the
determinant being nonzero on the cone), `Tr 1 = d`, and `Y H = (Tr ψx) (ψx)⁻¹ H`
(`Yinv_eq_smul_inv`). -/
theorem dlogWeight_field {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) {x : HE d}
    (hx : x ∈ posCone d) :
    dlogWeight x (ibpField H x) = (rexp d : ℝ) * ((Yinv x * H).trace.re - H.trace.re * d) := by
  rw [dlogWeight_apply, trR_ibpField hH, sub_zero, hermCoord_ibpField hH]
  have hdet : IsUnit (hermCoord d x).det :=
    isUnit_iff_ne_zero.2 (by rw [det_hermCoord]; exact Complex.ofReal_ne_zero.2 (detR_pos hx).ne')
  have hmat : (hermCoord d x)⁻¹ * ((trR x : ℂ) • H - H.trace • hermCoord d x) =
      Yinv x * H - H.trace • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hdet,
      Yinv_eq_smul_inv, Matrix.smul_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [hmat, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]

/-- Growth of the logarithmic derivative on the cone:
`‖dlogWeight x‖ ≤ r d² (d−1)! (1 + ‖x‖)^{d−1} / det ψx + d`.

Proof sketch: `ContinuousLinearMap.opNorm_le_bound`; `|Re Tr(A ψv)| ≤ ∑_{a,b} |A_{ab}| |ψv_{ba}|`
with `A = (ψx)⁻¹ = (det ψx)⁻¹ adj(ψx)` (`Matrix.inv_def`, `det_hermCoord`, `detR_pos`),
`norm_adjugate_hermCoord_le` and `norm_hermCoord_apply_le`; `|Tr ψv| ≤ d ‖v‖` (`abs_trR_le`). -/
theorem norm_dlogWeight_le {x : HE d} (hx : x ∈ posCone d) :
    ‖dlogWeight x‖ ≤
      (rexp d : ℝ) * (d : ℝ) ^ 2 * ((d - 1).factorial : ℝ) * (1 + ‖x‖) ^ (d - 1) / detR x +
        d := by
  have hdet := detR_pos hx
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [Real.norm_eq_abs, dlogWeight_apply]
  have htr : |((hermCoord d x)⁻¹ * hermCoord d v).trace.re| ≤
      (d : ℝ) ^ 2 * ((d - 1).factorial : ℝ) * (1 + ‖x‖) ^ (d - 1) / detR x * ‖v‖ := by
    calc |((hermCoord d x)⁻¹ * hermCoord d v).trace.re|
        ≤ ‖((hermCoord d x)⁻¹ * hermCoord d v).trace‖ := Complex.abs_re_le_norm _
      _ = ‖∑ a : Fin d, ∑ b : Fin d, (hermCoord d x)⁻¹ a b * hermCoord d v b a‖ := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      _ ≤ ∑ a : Fin d, ‖∑ b : Fin d, (hermCoord d x)⁻¹ a b * hermCoord d v b a‖ :=
          norm_sum_le _ _
      _ ≤ ∑ a : Fin d, ∑ b : Fin d, ‖(hermCoord d x)⁻¹ a b‖ * ‖hermCoord d v b a‖ := by
          refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_
          simp only [norm_mul, le_refl]
      _ ≤ ∑ _a : Fin d, ∑ _b : Fin d,
            (((d - 1).factorial : ℝ) * (1 + ‖x‖) ^ (d - 1) / detR x) * ‖v‖ :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            mul_le_mul (norm_inv_hermCoord_apply_le hx a b) (norm_hermCoord_apply_le v b a)
              (norm_nonneg _) (by positivity)
      _ = (d : ℝ) ^ 2 * ((d - 1).factorial : ℝ) * (1 + ‖x‖) ^ (d - 1) / detR x * ‖v‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc |(rexp d : ℝ) * ((hermCoord d x)⁻¹ * hermCoord d v).trace.re - trR v|
      ≤ |(rexp d : ℝ) * ((hermCoord d x)⁻¹ * hermCoord d v).trace.re| + |trR v| := abs_sub _ _
    _ = (rexp d : ℝ) * |((hermCoord d x)⁻¹ * hermCoord d v).trace.re| + |trR v| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ (rexp d : ℝ) * ((d : ℝ) ^ 2 * ((d - 1).factorial : ℝ) * (1 + ‖x‖) ^ (d - 1) / detR x *
          ‖v‖) + (d : ℝ) * ‖v‖ :=
        add_le_add (mul_le_mul_of_nonneg_left htr (Nat.cast_nonneg _)) (abs_trR_le v)
    _ = ((rexp d : ℝ) * (d : ℝ) ^ 2 * ((d - 1).factorial : ℝ) * (1 + ‖x‖) ^ (d - 1) / detR x +
          d) * ‖v‖ := by ring

/-! ### Zero extension (W5) -/

/-- **W5, on the cone**: the product rule for `w · G` (`HasFDerivAt.smul`). -/
theorem hasFDerivAt_weight_mul_of_mem {G : HE d → ℂ} {G' : HE d →L[ℝ] ℂ} {x : HE d}
    (hx : x ∈ posCone d) (hG : HasFDerivAt G G' x) :
    HasFDerivAt (fun y => weight y • G y)
      (weight x • G' + (weight x • dlogWeight x).smulRight (G x)) x :=
  (hasFDerivAt_weight hx).fun_smul hG

/-- **W5, at the boundary** (FLAG-2): if `‖G‖ ≤ C (1 + ‖y‖)^p / det(ψy)^K` on the cone and
`K + 2 ≤ r`, the zero extension `w · G` has derivative `0` at every point of `closure Ω \ Ω`.

Proof sketch: `hasFDerivAt_zero_of_le_pow` (`UBLinearIBP`) with `h = detR` (differentiable,
`contDiff_detR`; zero at `x`, `detR_eq_zero_of_mem_frontier`) and `n = r − K ≥ 2`: on the unit
ball around `x`, for `y` in the cone `‖w(y) G(y)‖ ≤ |C| (2 + ‖x‖)^p det(ψy)^{r−K}`
(`weight_div_detR_pow_le_detR_pow`), and `w(y) = 0` off the cone (`weight_of_notMem`). -/
theorem hasFDerivAt_weight_mul_frontier {G : HE d → ℂ} {C : ℝ} {p K : ℕ} (hK : K + 2 ≤ rexp d)
    (hG : ∀ y ∈ posCone d, ‖G y‖ ≤ C * (1 + ‖y‖) ^ p / detR y ^ K) {x : HE d}
    (hx : x ∈ closure (posCone d) \ posCone d) :
    HasFDerivAt (fun y => weight y • G y) (0 : HE d →L[ℝ] ℂ) x := by
  have hn : 2 ≤ rexp d - K := by omega
  have hK' : K ≤ rexp d := by omega
  refine hasFDerivAt_zero_of_le_pow (h := detR) (C := |C| * (2 + ‖x‖) ^ p) hn
    (contDiff_detR.differentiable (by simp) x) (detR_eq_zero_of_mem_frontier hx) ?_
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  by_cases hyc : y ∈ posCone d
  · have hdet := detR_pos hyc
    have hw := weight_nonneg y
    have hy1 : 1 + ‖y‖ ≤ 2 + ‖x‖ := by
      have hball : ‖y - x‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
      have hnorm : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
        simpa only [sub_add_cancel] using norm_add_le (y - x) x
      linarith
    have hpow : (1 + ‖y‖) ^ p ≤ (2 + ‖x‖) ^ p := pow_le_pow_left₀ (by positivity) hy1 p
    have hG' : ‖G y‖ ≤ |C| * (2 + ‖x‖) ^ p / detR y ^ K := by
      refine (hG y hyc).trans (div_le_div_of_nonneg_right ?_ (pow_nonneg hdet.le K))
      calc C * (1 + ‖y‖) ^ p ≤ |C| * (1 + ‖y‖) ^ p :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| * (2 + ‖x‖) ^ p := mul_le_mul_of_nonneg_left hpow (abs_nonneg C)
    calc ‖weight y • G y‖ = weight y * ‖G y‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
      _ ≤ weight y * (|C| * (2 + ‖x‖) ^ p / detR y ^ K) := mul_le_mul_of_nonneg_left hG' hw
      _ = |C| * (2 + ‖x‖) ^ p * (weight y / detR y ^ K) := by ring
      _ ≤ |C| * (2 + ‖x‖) ^ p * detR y ^ (rexp d - K) :=
          mul_le_mul_of_nonneg_left (weight_div_detR_pow_le_detR_pow hyc hK') (by positivity)
      _ = |C| * (2 + ‖x‖) ^ p * |detR y| ^ (rexp d - K) := by rw [abs_of_pos hdet]
  · rw [weight_of_notMem hyc, zero_smul, norm_zero]
    positivity

/-- **W5** (the plan's `differentiable_weight_mul`): the zero extension `w · G` of a function `G`
differentiable on the cone, with `‖G‖ ≤ C (1 + ‖x‖)^p / det(ψx)^K` there and `K + 2 ≤ r`, is
differentiable on all of `HE d`. -/
theorem differentiable_weight_mul {G : HE d → ℂ} {G' : HE d → HE d →L[ℝ] ℂ} {C : ℝ} {p K : ℕ}
    (hK : K + 2 ≤ rexp d) (hderiv : ∀ x ∈ posCone d, HasFDerivAt G (G' x) x)
    (hG : ∀ x ∈ posCone d, ‖G x‖ ≤ C * (1 + ‖x‖) ^ p / detR x ^ K) :
    Differentiable ℝ (fun x => weight x • G x) := by
  intro x
  by_cases hx : x ∈ posCone d
  · exact (hasFDerivAt_weight_mul_of_mem hx (hderiv x hx)).differentiableAt
  · by_cases hc : x ∈ closure (posCone d)
    · exact (hasFDerivAt_weight_mul_frontier hK hG ⟨hc, hx⟩).differentiableAt
    · exact (hasFDerivAt_zero_of_notMem_closure (φ := fun y => weight y • G y)
        (fun y hy => by simp only [weight_of_notMem hy, zero_smul]) hc).differentiableAt

/-! ### The integration by parts (B6.3–4) -/

/-- **B6, eq. `(upper-ibp)`, Hermitian `H`.** Let `G` be differentiable on the cone with
derivative `G'`, and `‖G x‖ ≤ C₁ (1 + ‖x‖)^{p₁} / det(ψx)^K`,
`‖G' x‖ ≤ C₂ (1 + ‖x‖)^{p₂} / det(ψx)^{K+1}` there, with `K + 2 ≤ r`. Then
`E[DG(x)[L_H x]] = E[(c Tr H − r Tr(YH)) G]` with `c = cW d = d² − 1 + rd`. For `G = F ∘ τ`,
`DG(x)[L_H x] = DF(τ)[H − (Tr H) τ]` (`tau_add_smul_ibpField`): this is the paper's
`E ∂_{H−(Tr H)τ} F(τ) = E[(c Tr H − r Tr(YH)) F(τ)]`.

Proof sketch: put `φ = w · G` and `φ' x = 1_Ω(x) (w(x) • G' x + (w(x) • dlogWeight x).smulRight
(G x))`. Then `φ = 0` and `φ' = 0` off the cone, `HasFDerivAt φ (φ' x) x` on the cone
(`hasFDerivAt_weight_mul_of_mem`), `HasFDerivAt φ 0` on `closure Ω \ Ω`
(`hasFDerivAt_weight_mul_frontier`), and on the cone
`‖φ x‖, ‖φ' x‖ ≤ C (1 + ‖x‖)^q e^{−‖x‖}` (`weight_div_detR_pow_le` with `K` and `K + 1`,
`norm_dlogWeight_le`). `integral_linear_field_zero_ext_of_exp_bound` (`UBLinearIBP`) with
`L = L_H` and `trace_field` give `∫ φ'(x)[L_H x] = (d² − 1) Re Tr H ∫ w G`. On the cone
`φ'(x)[L_H x] = w(x) G'(x)[L_H x] + w(x) r (Re Tr(YH) − d Re Tr H) G(x)` (`dlogWeight_field`),
and `Tr(YH)`, `Tr H` are real (`Yinv_isHermitian`, `hH`). Split the integral (integrability from
the same bounds, measurability from continuity on the cone and `measurable_fderiv`), divide by
`Z` (`integral_weight_smul_eq`) and use `c = d² − 1 + rd`. -/
theorem upper_ibp {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) {G : HE d → ℂ}
    {G' : HE d → HE d →L[ℝ] ℂ} {C₁ C₂ : ℝ} {p₁ p₂ K : ℕ} (hK : K + 2 ≤ rexp d)
    (hderiv : ∀ x ∈ posCone d, HasFDerivAt G (G' x) x)
    (hG : ∀ x ∈ posCone d, ‖G x‖ ≤ C₁ * (1 + ‖x‖) ^ p₁ / detR x ^ K)
    (hG' : ∀ x ∈ posCone d, ‖G' x‖ ≤ C₂ * (1 + ‖x‖) ^ p₂ / detR x ^ (K + 1)) :
    wexp (fun x => G' x (ibpField H x)) =
      wexp (fun x => ((cW d : ℂ) * H.trace - (rexp d : ℂ) * (Yinv x * H).trace) * G x) := by
  have hK0 : K ≤ rexp d := by omega
  have hK1 : K + 1 ≤ rexp d := by omega
  let φ : HE d → ℂ := fun x => weight x • G x
  let φ' : HE d → HE d →L[ℝ] ℂ := (posCone d).indicator fun x =>
    weight x • G' x + (weight x • dlogWeight x).smulRight (G x)
  have hφ : ∀ x ∉ posCone d, φ x = 0 := fun x hx => by
    simp only [φ, weight_of_notMem hx, zero_smul]
  have hφ' : ∀ x ∉ posCone d, φ' x = 0 := fun x hx => Set.indicator_of_notMem hx _
  have hderiv_φ : ∀ x ∈ posCone d, HasFDerivAt φ (φ' x) x := fun x hx => by
    simp only [φ', Set.indicator_of_mem hx]
    exact hasFDerivAt_weight_mul_of_mem hx (hderiv x hx)
  have hfront : ∀ x ∈ closure (posCone d) \ posCone d, HasFDerivAt φ 0 x :=
    fun x hx => hasFDerivAt_weight_mul_frontier hK hG hx
  -- Exponential decay bounds on `posCone d` for `φ` and `φ'`
  let B : ℝ := (rexp d : ℝ) * (d : ℝ) ^ 2 * ((d - 1).factorial : ℝ)
  let A₀ : ℝ := |C₁| * (d : ℝ) ^ (d * (rexp d - K))
  let A₁ : ℝ := |C₂| * (d : ℝ) ^ (d * (rexp d - (K + 1)))
  let A₂ : ℝ := B * |C₁| * (d : ℝ) ^ (d * (rexp d - (K + 1)))
  let A₃ : ℝ := (d : ℝ) * A₀
  let q₀ : ℕ := p₁ + d * (rexp d - K)
  let q₁ : ℕ := p₂ + d * (rexp d - (K + 1))
  let q₂ : ℕ := p₁ + (d - 1) + d * (rexp d - (K + 1))
  let q : ℕ := max (max q₀ q₁) q₂
  let A : ℝ := A₀ + A₁ + A₂ + A₃
  have hA₀ : 0 ≤ A₀ := by positivity
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  have hA₃ : 0 ≤ A₃ := by positivity
  have hφ_bd0 : ∀ x ∈ posCone d, ‖φ x‖ ≤ A₀ * (1 + ‖x‖) ^ q₀ * Real.exp (-‖x‖) := by
    intro x hx
    have hw := weight_nonneg x
    have hdet := detR_pos hx
    have hG1 : ‖G x‖ ≤ |C₁| * (1 + ‖x‖) ^ p₁ / detR x ^ K :=
      (hG x hx).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity)) (pow_nonneg hdet.le K))
    calc ‖φ x‖ = weight x * ‖G x‖ := by
          simp only [φ, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
      _ ≤ weight x * (|C₁| * (1 + ‖x‖) ^ p₁ / detR x ^ K) := mul_le_mul_of_nonneg_left hG1 hw
      _ = |C₁| * (1 + ‖x‖) ^ p₁ * (weight x / detR x ^ K) := by ring
      _ ≤ |C₁| * (1 + ‖x‖) ^ p₁ * ((d : ℝ) ^ (d * (rexp d - K)) *
            (1 + ‖x‖) ^ (d * (rexp d - K)) * Real.exp (-‖x‖)) :=
          mul_le_mul_of_nonneg_left (weight_div_detR_pow_le hx hK0) (by positivity)
      _ = A₀ * (1 + ‖x‖) ^ q₀ * Real.exp (-‖x‖) := by
          simp only [A₀, q₀, pow_add]; ring
  have hφb : ∀ x ∈ posCone d, ‖φ x‖ ≤ A * (1 + ‖x‖) ^ q * Real.exp (-‖x‖) := by
    intro x hx
    have h1x : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hpow : (1 + ‖x‖) ^ q₀ ≤ (1 + ‖x‖) ^ q :=
      pow_le_pow_right₀ h1x (le_trans (le_max_left _ _) (le_max_left _ _))
    calc ‖φ x‖ ≤ A₀ * (1 + ‖x‖) ^ q₀ * Real.exp (-‖x‖) := hφ_bd0 x hx
      _ ≤ A₀ * (1 + ‖x‖) ^ q * Real.exp (-‖x‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hA₀) (Real.exp_pos _).le
      _ ≤ A * (1 + ‖x‖) ^ q * Real.exp (-‖x‖) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (by positivity))
            (Real.exp_pos _).le
  have hφ'b : ∀ x ∈ posCone d, ‖φ' x‖ ≤ A * (1 + ‖x‖) ^ q * Real.exp (-‖x‖) := by
    intro x hx
    have hw := weight_nonneg x
    have hdet := detR_pos hx
    have h1x : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hG1 : ‖G x‖ ≤ |C₁| * (1 + ‖x‖) ^ p₁ / detR x ^ K :=
      (hG x hx).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity)) (pow_nonneg hdet.le K))
    have hG'1 : ‖G' x‖ ≤ |C₂| * (1 + ‖x‖) ^ p₂ / detR x ^ (K + 1) :=
      (hG' x hx).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity)) (pow_nonneg hdet.le _))
    have ht1 : weight x * ‖G' x‖ ≤ A₁ * (1 + ‖x‖) ^ q₁ * Real.exp (-‖x‖) := by
      calc weight x * ‖G' x‖ ≤ weight x * (|C₂| * (1 + ‖x‖) ^ p₂ / detR x ^ (K + 1)) :=
            mul_le_mul_of_nonneg_left hG'1 hw
        _ = |C₂| * (1 + ‖x‖) ^ p₂ * (weight x / detR x ^ (K + 1)) := by ring
        _ ≤ |C₂| * (1 + ‖x‖) ^ p₂ * ((d : ℝ) ^ (d * (rexp d - (K + 1))) *
              (1 + ‖x‖) ^ (d * (rexp d - (K + 1))) * Real.exp (-‖x‖)) :=
            mul_le_mul_of_nonneg_left (weight_div_detR_pow_le hx hK1) (by positivity)
        _ = A₁ * (1 + ‖x‖) ^ q₁ * Real.exp (-‖x‖) := by
            simp only [A₁, q₁, pow_add]; ring
    have ht2a : weight x * (B * (1 + ‖x‖) ^ (d - 1) / detR x) * ‖G x‖ ≤
        A₂ * (1 + ‖x‖) ^ q₂ * Real.exp (-‖x‖) := by
      calc weight x * (B * (1 + ‖x‖) ^ (d - 1) / detR x) * ‖G x‖
          ≤ weight x * (B * (1 + ‖x‖) ^ (d - 1) / detR x) *
              (|C₁| * (1 + ‖x‖) ^ p₁ / detR x ^ K) :=
            mul_le_mul_of_nonneg_left hG1 (by positivity)
        _ = B * |C₁| * (1 + ‖x‖) ^ (p₁ + (d - 1)) * (weight x / detR x ^ (K + 1)) := by
            rw [pow_add, pow_succ]; ring
        _ ≤ B * |C₁| * (1 + ‖x‖) ^ (p₁ + (d - 1)) * ((d : ℝ) ^ (d * (rexp d - (K + 1))) *
              (1 + ‖x‖) ^ (d * (rexp d - (K + 1))) * Real.exp (-‖x‖)) :=
            mul_le_mul_of_nonneg_left (weight_div_detR_pow_le hx hK1) (by positivity)
        _ = A₂ * (1 + ‖x‖) ^ q₂ * Real.exp (-‖x‖) := by
            simp only [A₂, q₂, pow_add]; ring
    have ht2b : weight x * (d : ℝ) * ‖G x‖ ≤ A₃ * (1 + ‖x‖) ^ q₀ * Real.exp (-‖x‖) := by
      have hφ0 := hφ_bd0 x hx
      simp only [φ, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw] at hφ0
      calc weight x * (d : ℝ) * ‖G x‖ = (d : ℝ) * (weight x * ‖G x‖) := by ring
        _ ≤ (d : ℝ) * (A₀ * (1 + ‖x‖) ^ q₀ * Real.exp (-‖x‖)) :=
            mul_le_mul_of_nonneg_left hφ0 (Nat.cast_nonneg d)
        _ = A₃ * (1 + ‖x‖) ^ q₀ * Real.exp (-‖x‖) := by simp only [A₃]; ring
    have hlog := norm_dlogWeight_le hx
    have hstep : ‖φ' x‖ ≤ weight x * ‖G' x‖ +
        weight x * (B * (1 + ‖x‖) ^ (d - 1) / detR x) * ‖G x‖ +
        weight x * (d : ℝ) * ‖G x‖ := by
      simp only [φ', Set.indicator_of_mem hx]
      calc ‖weight x • G' x + (weight x • dlogWeight x).smulRight (G x)‖
          ≤ ‖weight x • G' x‖ + ‖(weight x • dlogWeight x).smulRight (G x)‖ := norm_add_le _ _
        _ ≤ weight x * ‖G' x‖ + ‖weight x • dlogWeight x‖ * ‖G x‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
            exact add_le_add le_rfl (norm_smulRight_le (weight x • dlogWeight x) (G x))
        _ = weight x * ‖G' x‖ + weight x * ‖dlogWeight x‖ * ‖G x‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
        _ ≤ weight x * ‖G' x‖ +
              weight x * (B * (1 + ‖x‖) ^ (d - 1) / detR x + d) * ‖G x‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog hw) (norm_nonneg _))
        _ = weight x * ‖G' x‖ + weight x * (B * (1 + ‖x‖) ^ (d - 1) / detR x) * ‖G x‖ +
              weight x * (d : ℝ) * ‖G x‖ := by ring
    have hpow0 : (1 + ‖x‖) ^ q₀ ≤ (1 + ‖x‖) ^ q :=
      pow_le_pow_right₀ h1x (le_trans (le_max_left _ _) (le_max_left _ _))
    have hpow1 : (1 + ‖x‖) ^ q₁ ≤ (1 + ‖x‖) ^ q :=
      pow_le_pow_right₀ h1x (le_trans (le_max_right _ _) (le_max_left _ _))
    have hpow2 : (1 + ‖x‖) ^ q₂ ≤ (1 + ‖x‖) ^ q :=
      pow_le_pow_right₀ h1x (le_max_right _ _)
    calc ‖φ' x‖ ≤ A₁ * (1 + ‖x‖) ^ q₁ * Real.exp (-‖x‖) +
            A₂ * (1 + ‖x‖) ^ q₂ * Real.exp (-‖x‖) +
            A₃ * (1 + ‖x‖) ^ q₀ * Real.exp (-‖x‖) :=
          hstep.trans (add_le_add (add_le_add ht1 ht2a) ht2b)
      _ ≤ A₁ * (1 + ‖x‖) ^ q * Real.exp (-‖x‖) +
            A₂ * (1 + ‖x‖) ^ q * Real.exp (-‖x‖) +
            A₃ * (1 + ‖x‖) ^ q * Real.exp (-‖x‖) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 hA₁)
              (Real.exp_pos _).le
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 hA₂)
              (Real.exp_pos _).le
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow0 hA₃)
              (Real.exp_pos _).le
      _ = (A₁ + A₂ + A₃) * (1 + ‖x‖) ^ q * Real.exp (-‖x‖) := by ring
      _ ≤ A * (1 + ‖x‖) ^ q * Real.exp (-‖x‖) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (by positivity))
            (Real.exp_pos _).le
  -- Apply linear-field IBP
  have hIBP := integral_linear_field_zero_ext_of_exp_bound (μ := (volume : Measure (HE d)))
    (ibpField H) hφ hφ' hderiv_φ hfront hφb hφ'b
  rw [trace_field hH] at hIBP
  -- Pointwise decomposition of `φ' x (ibpField H x)`
  let F₂ : HE d → ℂ := fun x =>
    ((rexp d : ℂ) * ((Yinv x * H).trace - H.trace * (d : ℂ))) * G x
  have hpt : ∀ x : HE d, φ' x (ibpField H x) =
      weight x • G' x (ibpField H x) + weight x • F₂ x := by
    intro x
    by_cases hx : x ∈ posCone d
    · simp only [φ', Set.indicator_of_mem hx, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply]
      congr 1
      have hre : ((dlogWeight x (ibpField H x) : ℝ) : ℂ) =
          (rexp d : ℂ) * ((Yinv x * H).trace - H.trace * (d : ℂ)) := by
        rw [dlogWeight_field hH hx]
        push_cast
        rw [← trace_mul_eq_ofReal_re (Yinv_isHermitian x) hH, ← trace_eq_ofReal_re hH]
      simp only [F₂, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, hre]
      ring
    · simp only [hφ' x hx, ContinuousLinearMap.zero_apply, weight_of_notMem hx, zero_smul,
        add_zero]
  -- Integrability of `φ' x (ibpField H x)`, `weight x • F₂ x`, `weight x • G' x (ibpField H x)`, `φ`
  have hF_eq : fderiv ℝ φ = φ' := fderiv_of_zero_ext hφ hφ' hderiv_φ hfront
  have hInt_phi' : Integrable (fun x : HE d => φ' x (ibpField H x)) := by
    obtain ⟨b⟩ : Nonempty (Module.Basis (Fin (Module.finrank ℝ (HE d))) ℝ (HE d)) :=
      ⟨Module.finBasis ℝ (HE d)⟩
    let ℓ : Fin (Module.finrank ℝ (HE d)) → HE d →L[ℝ] ℝ :=
      fun k => LinearMap.toContinuousLinearMap (b.coord k ∘ₗ ibpField H)
    have hsum : ∀ x, φ' x (ibpField H x) =
        ∑ k, ((ℓ k x : ℝ) : ℂ) * fderiv ℝ φ x (b k) := by
      intro x
      rw [← hF_eq]
      calc fderiv ℝ φ x (ibpField H x)
          = fderiv ℝ φ x (∑ k, b.repr (ibpField H x) k • b k) := by rw [b.sum_repr]
        _ = ∑ k, ((ℓ k x : ℝ) : ℂ) * fderiv ℝ φ x (b k) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_smul, Complex.real_smul]
            rfl
    have hterm : ∀ k, Integrable (fun x : HE d => ((ℓ k x : ℝ) : ℂ) * fderiv ℝ φ x (b k)) := by
      intro k
      have hmeas : AEStronglyMeasurable
          (fun x : HE d => ((ℓ k x : ℝ) : ℂ) * fderiv ℝ φ x (b k)) volume :=
        (Complex.continuous_ofReal.comp (ℓ k).continuous).aestronglyMeasurable.mul
          (measurable_fderiv_apply_const ℝ φ (b k)).aestronglyMeasurable
      refine integrable_of_le_poly_exp hmeas (‖ℓ k‖ * ‖b k‖ * A) (q + 1) fun x => ?_
      rw [norm_mul, Complex.norm_real, hF_eq]
      have hφ'x : ‖φ' x‖ ≤ A * (1 + ‖x‖) ^ q * Real.exp (-‖x‖) := by
        by_cases hx : x ∈ posCone d
        · exact hφ'b x hx
        · rw [hφ' x hx, norm_zero]; positivity
      calc ‖ℓ k x‖ * ‖φ' x (b k)‖
          ≤ (‖ℓ k‖ * ‖x‖) * (‖φ' x‖ * ‖b k‖) :=
            mul_le_mul ((ℓ k).le_opNorm x) ((φ' x).le_opNorm (b k)) (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ (‖ℓ k‖ * (1 + ‖x‖)) * ((A * (1 + ‖x‖) ^ q * Real.exp (-‖x‖)) * ‖b k‖) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hφ'x (norm_nonneg _))
              (by positivity) (by positivity)
        _ = (‖ℓ k‖ * ‖b k‖ * A) * (1 + ‖x‖) ^ (q + 1) * Real.exp (-‖x‖) := by
            rw [pow_succ]; ring
    exact (integrable_finsetSum Finset.univ fun k _ => hterm k).congr
      (Filter.Eventually.of_forall fun x => (hsum x).symm)
  have hcG : ContinuousOn G (posCone d) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hcF₂ : ContinuousOn F₂ (posCone d) := by
    have htrY : ContinuousOn (fun x : HE d => (Yinv x * H).trace) (posCone d) := by
      have h : (fun x : HE d => (Yinv x * H).trace) =
          fun x => ∑ a : Fin d, ∑ b : Fin d, Yinv x a b * H b a := by
        funext x
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [h]
      exact continuousOn_finsetSum Finset.univ fun a _ =>
        continuousOn_finsetSum Finset.univ fun b _ =>
          ((continuous_id.matrix_elem a b).comp_continuousOn (continuousOn_Yinv d)).mul
            continuousOn_const
    exact (continuousOn_const.mul (htrY.sub continuousOn_const)).mul hcG
  have hInt2 : Integrable (fun x : HE d => weight x • F₂ x) := by
    let CH : ℝ := (∑ a : Fin d, ∑ b : Fin d, ‖H b a‖) * (d.factorial : ℝ) +
      ‖H.trace * (d : ℂ)‖ * (d : ℝ) ^ d
    refine integrable_weight_mul (C := (rexp d : ℝ) * CH * |C₁|)
      (p := d + p₁) (K := K + 1) (fun x hx => ?_) hK1
      (hcF₂.aestronglyMeasurable (measurableSet_posCone d))
    have hdet := detR_pos hx
    have hG1 : ‖G x‖ ≤ |C₁| * (1 + ‖x‖) ^ p₁ / detR x ^ K :=
      (hG x hx).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity)) (pow_nonneg hdet.le K))
    have htrYH : ‖(Yinv x * H).trace‖ ≤
        (∑ a : Fin d, ∑ b : Fin d, ‖H b a‖) * (d.factorial : ℝ) * (1 + ‖x‖) ^ d / detR x := by
      calc ‖(Yinv x * H).trace‖
          = ‖∑ a : Fin d, ∑ b : Fin d, Yinv x a b * H b a‖ := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        _ ≤ ∑ a : Fin d, ‖∑ b : Fin d, Yinv x a b * H b a‖ := norm_sum_le _ _
        _ ≤ ∑ a : Fin d, ∑ b : Fin d, ‖Yinv x a b‖ * ‖H b a‖ := by
              refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_
              simp only [norm_mul, le_refl]
        _ ≤ ∑ a : Fin d, ∑ b : Fin d,
              ((d.factorial : ℝ) * (1 + ‖x‖) ^ d / detR x) * ‖H b a‖ :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
                mul_le_mul_of_nonneg_right (norm_Yinv_apply_le hx a b) (norm_nonneg _)
        _ = (∑ a : Fin d, ∑ b : Fin d, ‖H b a‖) * (d.factorial : ℝ) * (1 + ‖x‖) ^ d / detR x := by
              simp only [← Finset.mul_sum]; ring
    have htrH : ‖H.trace * (d : ℂ)‖ ≤
        ‖H.trace * (d : ℂ)‖ * (d : ℝ) ^ d * (1 + ‖x‖) ^ d / detR x := by
      rw [le_div_iff₀ hdet]
      calc ‖H.trace * (d : ℂ)‖ * detR x
          ≤ ‖H.trace * (d : ℂ)‖ * ((d : ℝ) ^ d * (1 + ‖x‖) ^ d) :=
            mul_le_mul_of_nonneg_left (detR_le_pow_one_add_norm hx) (norm_nonneg _)
        _ = ‖H.trace * (d : ℂ)‖ * (d : ℝ) ^ d * (1 + ‖x‖) ^ d := by ring
    have hdiff : ‖(Yinv x * H).trace - H.trace * (d : ℂ)‖ ≤ CH * (1 + ‖x‖) ^ d / detR x := by
      calc ‖(Yinv x * H).trace - H.trace * (d : ℂ)‖
          ≤ ‖(Yinv x * H).trace‖ + ‖H.trace * (d : ℂ)‖ := norm_sub_le _ _
        _ ≤ (∑ a : Fin d, ∑ b : Fin d, ‖H b a‖) * (d.factorial : ℝ) * (1 + ‖x‖) ^ d / detR x +
              ‖H.trace * (d : ℂ)‖ * (d : ℝ) ^ d * (1 + ‖x‖) ^ d / detR x :=
            add_le_add htrYH htrH
        _ = CH * (1 + ‖x‖) ^ d / detR x := by simp only [CH]; ring
    simp only [F₂, norm_mul, Complex.norm_natCast]
    calc (rexp d : ℝ) * ‖(Yinv x * H).trace - H.trace * (d : ℂ)‖ * ‖G x‖
        ≤ (rexp d : ℝ) * (CH * (1 + ‖x‖) ^ d / detR x) *
            (|C₁| * (1 + ‖x‖) ^ p₁ / detR x ^ K) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _)) hG1 (norm_nonneg _)
            (by positivity)
      _ = (rexp d : ℝ) * CH * |C₁| * (1 + ‖x‖) ^ (d + p₁) / detR x ^ (K + 1) := by
          rw [pow_add, pow_succ]; ring
  have hInt1 : Integrable (fun x : HE d => weight x • G' x (ibpField H x)) := by
    refine (hInt_phi'.sub hInt2).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, hpt x, add_sub_cancel_right]
  have hIntG : Integrable (fun x : HE d => weight x • G x) :=
    integrable_weight_mul hG hK0 (hcG.aestronglyMeasurable (measurableSet_posCone d))
  -- Combine integrals
  have hsplit : ∫ x, φ' x (ibpField H x) =
      (∫ x, weight x • G' x (ibpField H x)) + ∫ x, weight x • F₂ x := by
    rw [← integral_add hInt1 hInt2]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  have hcoeff : -((-(((d : ℝ) ^ 2 - 1) * H.trace.re) : ℝ) : ℂ) =
      (((d : ℝ) ^ 2 - 1 : ℝ) : ℂ) * H.trace := by
    push_cast
    rw [← trace_eq_ofReal_re hH]
    ring
  rw [hsplit, hcoeff] at hIBP
  have hIeq : ∫ x, weight x • G' x (ibpField H x) =
      ∫ x, weight x • (((cW d : ℂ) * H.trace - (rexp d : ℂ) * (Yinv x * H).trace) * G x) := by
    have h1 : ∫ x, weight x • G' x (ibpField H x) =
        ((((d : ℝ) ^ 2 - 1 : ℝ) : ℂ) * H.trace) * (∫ x, weight x • G x) -
          ∫ x, weight x • F₂ x := eq_sub_of_add_eq hIBP
    rw [h1, ← integral_const_mul, ← integral_sub (hIntG.const_mul _) hInt2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [F₂, cW, Complex.real_smul]
    push_cast
    ring
  rw [wexp_def, wexp_def, hIeq]

/-! ### Growth and integrability of polynomials in `Y` -/

/-- The integrability template (`integrable_weight_mul`) for a function continuous on the cone. -/
theorem integrable_weight_mul_of_continuousOn {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {F : HE d → V} {C : ℝ} {p K : ℕ} (hc : ContinuousOn F (posCone d))
    (hF : ∀ x ∈ posCone d, ‖F x‖ ≤ C * (1 + ‖x‖) ^ p / detR x ^ K) (hK : K ≤ rexp d) :
    Integrable (fun x => weight x • F x) :=
  integrable_weight_mul hF hK (hc.aestronglyMeasurable (measurableSet_posCone d))

/-- Entries of `Y^j` on the cone: `|(Y^j)_{ab}| ≤ (d · d!)^j (1 + ‖x‖)^{dj} / det(ψx)^j`.

Proof sketch: induction on `j` (`pow_succ`, `Matrix.mul_apply`, `norm_sum_le`), with
`norm_Yinv_apply_le` and `d! ≤ d · d!` (`d ≥ 1`, since `a : Fin d`). -/
theorem norm_Ypow_apply_le {x : HE d} (hx : x ∈ posCone d) (j : ℕ) (a b : Fin d) :
    ‖(Yinv x ^ j) a b‖ ≤
      ((d : ℝ) * d.factorial) ^ j * (1 + ‖x‖) ^ (d * j) / detR x ^ j := by
  induction j generalizing a b with
  | zero =>
    simp only [pow_zero, mul_zero, one_mul, div_one]
    rw [Matrix.one_apply]
    split_ifs <;> simp
  | succ j ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hdet := detR_pos hx
    calc ‖∑ c : Fin d, (Yinv x ^ j) a c * Yinv x c b‖
        ≤ ∑ c : Fin d, ‖(Yinv x ^ j) a c * Yinv x c b‖ := norm_sum_le _ _
      _ = ∑ c : Fin d, ‖(Yinv x ^ j) a c‖ * ‖Yinv x c b‖ := by simp only [norm_mul]
      _ ≤ ∑ _c : Fin d,
            (((d : ℝ) * d.factorial) ^ j * (1 + ‖x‖) ^ (d * j) / detR x ^ j) *
              ((d.factorial : ℝ) * (1 + ‖x‖) ^ d / detR x) :=
          Finset.sum_le_sum fun c _ =>
            mul_le_mul (ih a c) (norm_Yinv_apply_le hx c b) (norm_nonneg _) (by positivity)
      _ = ((d : ℝ) * d.factorial) ^ (j + 1) * (1 + ‖x‖) ^ (d * (j + 1)) / detR x ^ (j + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [mul_add, mul_one, pow_add, pow_succ, pow_succ]
          ring

/-- `w · (Y^t)_{ab} (Y^s)_{a'b'}` is integrable when `t + s ≤ r`
(`integrable_weight_mul_of_continuousOn`, `continuousOn_Yinv` and `ContinuousOn.pow` for the
continuity, `norm_Ypow_apply_le` for the growth, with exponent `K = t + s`). -/
theorem integrable_weight_mul_Ypow_apply_mul {t s : ℕ} (hts : t + s ≤ rexp d)
    (a b a' b' : Fin d) :
    Integrable (fun x : HE d => weight x • ((Yinv x ^ t) a b * (Yinv x ^ s) a' b')) := by
  have hc : ContinuousOn (fun x : HE d => (Yinv x ^ t) a b * (Yinv x ^ s) a' b') (posCone d) :=
    ((continuous_id.matrix_elem a b).comp_continuousOn ((continuousOn_Yinv d).pow t)).mul
      ((continuous_id.matrix_elem a' b').comp_continuousOn ((continuousOn_Yinv d).pow s))
  refine integrable_weight_mul_of_continuousOn hc
    (C := ((d : ℝ) * d.factorial) ^ (t + s)) (p := d * (t + s)) (K := t + s) (fun x hx => ?_) hts
  have hdet := detR_pos hx
  rw [norm_mul]
  calc ‖(Yinv x ^ t) a b‖ * ‖(Yinv x ^ s) a' b'‖
      ≤ (((d : ℝ) * d.factorial) ^ t * (1 + ‖x‖) ^ (d * t) / detR x ^ t) *
          (((d : ℝ) * d.factorial) ^ s * (1 + ‖x‖) ^ (d * s) / detR x ^ s) :=
        mul_le_mul (norm_Ypow_apply_le hx t a b) (norm_Ypow_apply_le hx s a' b')
          (norm_nonneg _) (by positivity)
    _ = ((d : ℝ) * d.factorial) ^ (t + s) * (1 + ‖x‖) ^ (d * (t + s)) / detR x ^ (t + s) := by
        rw [mul_add, pow_add, pow_add, pow_add]; ring

/-- `w · (Y^j)_{ab}` is integrable when `j ≤ r`. -/
theorem integrable_weight_mul_Ypow_apply {j : ℕ} (hj : j ≤ rexp d) (a b : Fin d) :
    Integrable (fun x : HE d => weight x • (Yinv x ^ j) a b) := by
  simpa using integrable_weight_mul_Ypow_apply_mul (t := j) (s := 0) (by simpa using hj) a b a a

end

end Indefinite.UB
