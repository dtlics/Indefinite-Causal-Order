import Indefinite.UBWishartIBPA
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Integration by parts on the middle ensemble (`UBWishartIBP`)

Paper: Appendix G (`decoder.tex`), §G.2 "Preparing the middle ports" (`sec:ub-ports`),
eq. `(upper-ibp)` and its two uses:
* "Its `i,j` block on the target, multiplied by `N`, is now
  `∑_{s=1}^N (E_ij)_s ⊗ σ_{N−1,ŝ} − N δ_ij σ_N`. This is exactly the average derivative of
  `F(τ) = τ^{⊗N}` in (upper-ibp) for `H = E_ij`" (`upper_ibp_tpow`);
* "Take `F = (Y^j)_{ij'}`, `H = E_{ij'}` in (upper-ibp) and sum over `i, j'`. Using
  `∂_H Y = −YHY` and `u_j = E Tr Y^j` gives, for `j = 0, 1, 2`,
  `r u_{j+1} = (c − j) u_j + ∑_{t=1}^j E[(Tr Y^t)(Tr Y^{j+1−t})]`" (`upper_ibp_Ypow`; the sum
  over `i, j'` is done in `UBInverseMoments`).
"We extend from Hermitian `H` by linearity."

Plan: upper-bound outline §2.4 B6 (step 5, the `ℂ`-linear extension, and the two instances
"each with explicit derivative and growth bound"), §2.5 step 1, §2.6 B7 steps 2–3, and §5.2
module 14; Tier C outline §5.5, row `UBWishartIBP`, and Part 7, P2 (FLAG-2) and P3
(FLAG-3: all expectations are entrywise and complex-valued). The generic identity `upper_ibp`
(Hermitian `H`) and its ingredients are in `UBWishartIBPA`, imported here (split by the size rule
of master plan §3.2). Consumers (`UBInverseMoments`, `UBMiddleProgram`) import this file only;
it re-exports `UBWishartIBPA`, `UBWishart`, `UBWishartA`, `UBHermCoord`, `UBProdOp` and
`UBLinearIBP`.

## Contents

* `integrable_weight_mul_Yinv_apply_mul_tpow`: `w · Y_{ab} (τ^{⊗k})_{xy}` is integrable (with
  `integrable_weight_mul_tpow` of `UBWishart` and `integrable_weight_mul_Ypow_apply_mul` of
  `UBWishartIBPA`, this covers the integrands of both identities);
* **`upper_ibp_tpow`** (B6 for `F = τ^{⊗(k+1)}`, B7 steps 2–3, every `H`):
  `∑_s H_s ⊗ σ_{k,ŝ} − (k+1) (Tr H) σ_{k+1} = E[(c Tr H − r Tr(YH)) τ^{⊗(k+1)}]`, entrywise;
* **`upper_ibp_Ypow`** (B6 for `F = (Y^j)_{ab}`, `j ≤ 2`, every `H`), with the derivative
  `D(Y^j)[H − (Tr H)τ] = j (Tr H) Y^j − ∑_{t=1}^{j} Y^t H Y^{j+1−t}` already simplified on the
  cone and the expectations split.

Notation: `r = rexp d = 4d`, `c = cW d = d² − 1 + rd` (`UBWishartA`); `σ_k = sigmaW d k`
(`UBWishart`); `slotKron s K M` is `K` on slot `s` and `M` on the other slots (`UBProdOp`).

Edge cases: the two identities assume `d ≥ 1` (`[NeZero d]`); for `d = 0` they are vacuous or
trivial (empty index types). `k = 0` is allowed in `upper_ibp_tpow` (`σ_0 = 1`).
-/

open Matrix MeasureTheory
open scoped ComplexOrder

namespace Indefinite.UB

noncomputable section

variable {d : ℕ}

namespace UBWishartIBPAux

/-- Every complex matrix decomposes as `A + i B` with `A, B` Hermitian. -/
theorem matrix_hermitian_decomp (H : Matrix (Fin d) (Fin d) ℂ) :
    ∃ A B : Matrix (Fin d) (Fin d) ℂ, A.IsHermitian ∧ B.IsHermitian ∧ H = A + Complex.I • B := by
  refine ⟨(2⁻¹ : ℂ) • (H + Hᴴ), (-(2⁻¹ : ℂ) * Complex.I) • (H - Hᴴ), ?_, ?_, ?_⟩
  · show ((2⁻¹ : ℂ) • (H + Hᴴ))ᴴ = (2⁻¹ : ℂ) • (H + Hᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm]
    congr 1
    simp
  · show ((-(2⁻¹ : ℂ) * Complex.I) • (H - Hᴴ))ᴴ = (-(2⁻¹ : ℂ) * Complex.I) • (H - Hᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_mul', star_neg, star_inv₀,
      star_ofNat, Complex.star_def, Complex.conj_I]
    ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI : Complex.I * (-(2⁻¹ : ℂ) * Complex.I * (H i j - Hᴴ i j)) =
        -(2⁻¹ : ℂ) * (Complex.I * Complex.I) * (H i j - Hᴴ i j) := by ring
    rw [hI, Complex.I_mul_I]
    ring

/-- Integrability of `w · F` survives multiplying `F` by a constant. -/
theorem integrable_const_mul (c : ℂ) {F : HE d → ℂ}
    (h : Integrable (fun x => weight x • F x)) :
    Integrable (fun x => weight x • (c * F x)) :=
  (h.const_mul c).congr (Filter.Eventually.of_forall fun x => mul_smul_comm (weight x) c (F x))

/-- Derivative of `z ↦ τ(z)_{ab}` on the cone (`d ≥ 1`). -/
def dtauApply (z : HE d) (a b : Fin d) : HE d →L[ℝ] ℂ :=
  (trR z)⁻¹ • (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b ∘ₗ hermCoord d) -
    (LinearMap.toContinuousLinearMap (trRLin d)).smulRight (tau z a b))

theorem dtauApply_apply (z v : HE d) (a b : Fin d) :
    dtauApply z a b v = (trR z)⁻¹ • (hermCoord d v a b - trR v • tau z a b) :=
  rfl

theorem hasFDerivAt_tau_apply [NeZero d] {z : HE d} (hz : z ∈ posCone d) (a b : Fin d) :
    HasFDerivAt (fun w : HE d => tau w a b) (dtauApply z a b) z := by
  have htr : HasFDerivAt (trR (d := d)) (LinearMap.toContinuousLinearMap (trRLin d)) z :=
    (LinearMap.toContinuousLinearMap (trRLin d)).hasFDerivAt
  have hinv : HasFDerivAt (fun w : HE d => (trR w)⁻¹)
      ((-(trR z ^ 2)⁻¹) • LinearMap.toContinuousLinearMap (trRLin d)) z :=
    (hasDerivAt_inv (trR_pos hz).ne').comp_hasFDerivAt z htr
  have hψ : HasFDerivAt (fun w : HE d => hermCoord d w a b)
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b ∘ₗ hermCoord d)) z :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b ∘ₗ hermCoord d)).hasFDerivAt
  refine (hinv.fun_smul hψ).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap', trRLin_apply,
    LinearMap.comp_apply, Matrix.entryLinearMap_apply, dtauApply_apply, tau_apply, smul_eq_mul,
    Complex.real_smul]
  push_cast
  rw [← inv_pow]
  ring

theorem norm_dtauApply_le [NeZero d] {z : HE d} (hz : z ∈ posCone d) (a b : Fin d) :
    ‖dtauApply z a b‖ ≤
      ((1 + (d : ℝ)) * (d : ℝ) ^ (d - 1)) * (1 + ‖z‖) ^ (d - 1) / detR z := by
  have hdet := detR_pos hz
  have htr := trR_pos hz
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hinv : (trR z)⁻¹ ≤ trR z ^ (d - 1) / detR z := by
    rw [le_div_iff₀ hdet, inv_mul_le_iff₀ htr]
    calc detR z ≤ trR z ^ d := detR_le_trR_pow hz
      _ = trR z * trR z ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
  have htr_le : trR z ≤ (d : ℝ) * (1 + ‖z‖) :=
    ((le_abs_self _).trans (abs_trR_le z)).trans
      (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg z]) (Nat.cast_nonneg d))
  have htr_pow : trR z ^ (d - 1) ≤ (d : ℝ) ^ (d - 1) * (1 + ‖z‖) ^ (d - 1) := by
    calc trR z ^ (d - 1) ≤ ((d : ℝ) * (1 + ‖z‖)) ^ (d - 1) :=
          pow_le_pow_left₀ htr.le htr_le (d - 1)
      _ = (d : ℝ) ^ (d - 1) * (1 + ‖z‖) ^ (d - 1) := mul_pow _ _ _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [dtauApply_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 htr)]
  have hinner : ‖hermCoord d v a b - trR v • tau z a b‖ ≤ (1 + (d : ℝ)) * ‖v‖ := by
    calc ‖hermCoord d v a b - trR v • tau z a b‖
        ≤ ‖hermCoord d v a b‖ + ‖trR v • tau z a b‖ := norm_sub_le _ _
      _ = ‖hermCoord d v a b‖ + |trR v| * ‖tau z a b‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖v‖ + ((d : ℝ) * ‖v‖) * 1 :=
          add_le_add (norm_hermCoord_apply_le v a b)
            (mul_le_mul (abs_trR_le v) (norm_tau_apply_le hz a b) (norm_nonneg _) (by positivity))
      _ = (1 + (d : ℝ)) * ‖v‖ := by ring
  calc (trR z)⁻¹ * ‖hermCoord d v a b - trR v • tau z a b‖
      ≤ (trR z ^ (d - 1) / detR z) * ((1 + (d : ℝ)) * ‖v‖) :=
        mul_le_mul hinv hinner (norm_nonneg _) (by positivity)
    _ ≤ ((d : ℝ) ^ (d - 1) * (1 + ‖z‖) ^ (d - 1) / detR z) * ((1 + (d : ℝ)) * ‖v‖) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htr_pow hdet.le) (by positivity)
    _ = ((1 + (d : ℝ)) * (d : ℝ) ^ (d - 1)) * (1 + ‖z‖) ^ (d - 1) / detR z * ‖v‖ := by ring

/-- Each entry of `adj(ψy)` is smooth in `y`. -/
theorem contDiff_adjugate_hermCoord_apply (a b : Fin d) :
    ContDiff ℝ ⊤ (fun y : HE d => (hermCoord d y).adjugate a b) := by
  cases d with
  | zero => exact Fin.elim0 a
  | succ n =>
    have h : (fun y : HE (n + 1) => (hermCoord (n + 1) y).adjugate a b) =
        fun y => (-1 : ℂ) ^ ((b : ℕ) + (a : ℕ)) *
          ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i : Fin n, hermCoord (n + 1) y (b.succAbove (σ i)) (a.succAbove i) := by
      funext y
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_apply']
      rfl
    rw [h]
    exact contDiff_const.mul (ContDiff.sum fun σ _ =>
      contDiff_const.mul (contDiff_prod fun i _ =>
        contDiff_hermCoord_apply (b.succAbove (σ i)) (a.succAbove i)))

/-- Each entry of `Y(y) = Tr ψy · (ψy)⁻¹` is differentiable on the cone. -/
theorem differentiableAt_Yinv_apply {x : HE d} (hx : x ∈ posCone d) (a b : Fin d) :
    DifferentiableAt ℝ (fun y : HE d => Yinv y a b) x := by
  have hfun : (fun y : HE d => Yinv y a b) = fun y =>
      ((trR y : ℝ) : ℂ) * ((((detR y)⁻¹ : ℝ) : ℂ) * (hermCoord d y).adjugate a b) := by
    funext y
    rw [Yinv_eq_smul_inv, Matrix.inv_def, det_hermCoord, Ring.inverse_eq_inv, Complex.ofReal_inv]
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [hfun]
  have h1 : DifferentiableAt ℝ (fun y : HE d => ((trR y : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x (contDiff_trR.differentiable (by simp) x)
  have hdet_inv : DifferentiableAt ℝ (fun y : HE d => (detR y)⁻¹) x :=
    ((hasDerivAt_inv (detR_pos hx).ne').comp_hasFDerivAt x
      (contDiff_detR.differentiable (by simp) x).hasFDerivAt).differentiableAt
  have h2 : DifferentiableAt ℝ (fun y : HE d => (((detR y)⁻¹ : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hdet_inv
  have h3 : DifferentiableAt ℝ (fun y : HE d => (hermCoord d y).adjugate a b) x :=
    (contDiff_adjugate_hermCoord_apply a b).differentiable (by simp) x
  exact h1.mul (h2.mul h3)

/-- Fréchet derivative of `y ↦ Y(y)_{ab}` on the cone:
`v ↦ Tr(ψv) (ψx)⁻¹_{ab} − Tr(ψx) ((ψx)⁻¹ ψv (ψx)⁻¹)_{ab}`. -/
def dYinvApply (x : HE d) (a b : Fin d) : HE d →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v =>
        trR v • (hermCoord d x)⁻¹ a b -
          trR x • ((hermCoord d x)⁻¹ * hermCoord d v * (hermCoord d x)⁻¹) a b
      map_add' := fun u v => by
        have htr : trR (u + v) = trR u + trR v := (trRLin d).map_add u v
        rw [htr, map_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, add_smul, smul_add]
        ring
      map_smul' := fun r v => by
        have htr : trR (r • v) = r * trR v := (trRLin d).map_smul r v
        rw [htr, map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, RingHom.id_apply]
        simp only [Complex.real_smul, Complex.ofReal_mul]
        ring }

theorem dYinvApply_apply (x v : HE d) (a b : Fin d) :
    dYinvApply x a b v =
      trR v • (hermCoord d x)⁻¹ a b -
        trR x • ((hermCoord d x)⁻¹ * hermCoord d v * (hermCoord d x)⁻¹) a b :=
  rfl

theorem hasFDerivAt_Yinv_apply {x : HE d} (hx : x ∈ posCone d) (a b : Fin d) :
    HasFDerivAt (fun y : HE d => Yinv y a b) (dYinvApply x a b) x := by
  have hF := (differentiableAt_Yinv_apply hx a b).hasFDerivAt
  refine hF.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  let DY : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => fderiv ℝ (fun y => Yinv y i j) x v
  have hγ : HasDerivAt (fun ε : ℝ => x + ε • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hdet_u : IsUnit (hermCoord d x).det :=
    isUnit_iff_ne_zero.2 (by rw [det_hermCoord]; exact Complex.ofReal_ne_zero.2 (detR_pos hx).ne')
  have hev_cone : ∀ᶠ ε : ℝ in nhds 0, x + ε • v ∈ posCone d := by
    have hc : ContinuousAt (fun ε : ℝ => x + ε • v) 0 := hγ.continuousAt
    exact hc.preimage_mem_nhds (by simpa only [zero_smul, add_zero] using (isOpen_posCone d).mem_nhds hx)
  have hmat : DY * hermCoord d x + Yinv x * hermCoord d v =
      ((trR v : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext p q
    have hprod : ∀ k ∈ (Finset.univ : Finset (Fin d)),
        HasDerivAt (fun ε : ℝ => Yinv (x + ε • v) p k * hermCoord d (x + ε • v) k q)
          (DY p k * hermCoord d x k q + Yinv x p k * hermCoord d v k q) 0 := by
      intro k _
      have hB : HasDerivAt (fun ε : ℝ => Yinv (x + ε • v) p k) (DY p k) 0 :=
        (differentiableAt_Yinv_apply hx p k).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
      have hψ : HasDerivAt (fun ε : ℝ => hermCoord d (x + ε • v) k q) (hermCoord d v k q) 0 := by
        have h1 := ((hasDerivAt_id' (0 : ℝ)).smul_const (hermCoord d v k q)).const_add
          (hermCoord d x k q)
        have hfun : (fun ε : ℝ => hermCoord d (x + ε • v) k q) =
            fun ε : ℝ => hermCoord d x k q + ε • hermCoord d v k q := by
          funext ε
          rw [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply]
        rw [hfun]
        simpa only [one_smul] using h1
      simpa only [zero_smul, add_zero] using hB.mul hψ
    have hLHS := HasDerivAt.fun_sum hprod
    have hEq : (fun ε : ℝ => ∑ k : Fin d, Yinv (x + ε • v) p k * hermCoord d (x + ε • v) k q) =ᶠ[nhds 0]
        fun ε : ℝ => ((trR x + ε * trR v : ℝ) : ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ) p q := by
      filter_upwards [hev_cone] with ε hε
      have hdetε : IsUnit (hermCoord d (x + ε • v)).det :=
        isUnit_iff_ne_zero.2 (by rw [det_hermCoord]; exact Complex.ofReal_ne_zero.2 (detR_pos hε).ne')
      have h1 : Yinv (x + ε • v) * hermCoord d (x + ε • v) =
          trR (x + ε • v) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        rw [Yinv_eq_smul_inv, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hdetε]
      have htrε : trR (x + ε • v) = trR x + ε * trR v := by
        rw [← trRLin_apply, map_add, map_smul, trRLin_apply, trRLin_apply, smul_eq_mul]
      change (Yinv (x + ε • v) * hermCoord d (x + ε • v)) p q = _
      rw [h1, htrε, Matrix.smul_apply, Complex.real_smul]
    have hRHS : HasDerivAt
        (fun ε : ℝ => ((trR x + ε * trR v : ℝ) : ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ) p q)
        (((trR v : ℝ) : ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ) p q) 0 := by
      have h1 := ((hasDerivAt_id' (0 : ℝ)).mul_const (trR v)).const_add (trR x)
      have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
      have h3 := h2.mul_const ((1 : Matrix (Fin d) (Fin d) ℂ) p q)
      simpa only [Function.comp_apply, Complex.ofRealCLM_apply, one_mul] using h3
    have huniq := (hLHS.congr_of_eventuallyEq hEq.symm).unique hRHS
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib]
    exact huniq
  have hDY : DY = trR v • (hermCoord d x)⁻¹ -
      trR x • ((hermCoord d x)⁻¹ * hermCoord d v * (hermCoord d x)⁻¹) := by
    have h1 := congrArg (· * (hermCoord d x)⁻¹) hmat
    dsimp only at h1
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet_u, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul] at h1
    have h2 : DY = ((trR v : ℝ) : ℂ) • (hermCoord d x)⁻¹ -
        Yinv x * hermCoord d v * (hermCoord d x)⁻¹ := eq_sub_of_add_eq h1
    rw [h2, Yinv_eq_smul_inv, Matrix.smul_mul, Matrix.smul_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  have hentry := congrFun (congrFun hDY a) b
  simpa only [DY, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, dYinvApply_apply] using
    hentry

theorem dYinvApply_ibpField {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {x : HE d} (hx : x ∈ posCone d) (a b : Fin d) :
    dYinvApply x a b (ibpField H x) = (H.trace • Yinv x - Yinv x * H * Yinv x) a b := by
  have hdet_u : IsUnit (hermCoord d x).det :=
    isUnit_iff_ne_zero.2 (by rw [det_hermCoord]; exact Complex.ofReal_ne_zero.2 (detR_pos hx).ne')
  rw [dYinvApply_apply, trR_ibpField hH, zero_smul, zero_sub, hermCoord_ibpField hH]
  have hmat : -(trR x • ((hermCoord d x)⁻¹ * ((trR x : ℂ) • H - H.trace • hermCoord d x) *
      (hermCoord d x)⁻¹)) = H.trace • Yinv x - Yinv x * H * Yinv x := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.nonsing_inv_mul _ hdet_u, Matrix.one_mul, smul_sub, neg_sub]
    have hsm : ∀ (M : Matrix (Fin d) (Fin d) ℂ), trR x • ((trR x : ℂ) • M) =
        (trR x • (trR x • M)) := fun M => by
      ext i j; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [Yinv_eq_smul_inv, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_comm (trR x) H.trace,
      hsm]
  exact congrFun (congrFun hmat a) b

theorem norm_dYinvApply_le {x : HE d} (hx : x ∈ posCone d) (a b : Fin d) :
    ‖dYinvApply x a b‖ ≤
      ((d : ℝ) * ((d - 1).factorial : ℝ) * (d : ℝ) ^ d +
        (d : ℝ) ^ 3 * ((d - 1).factorial : ℝ) ^ 2) * (1 + ‖x‖) ^ (2 * d + 1) / detR x ^ 2 := by
  have hdet := detR_pos hx
  have h1x : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  let M : ℝ := ((d - 1).factorial : ℝ)
  have hM : 0 ≤ M := by positivity
  have htr_le : |trR x| ≤ (d : ℝ) * (1 + ‖x‖) :=
    (abs_trR_le x).trans
      (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg x]) (Nat.cast_nonneg d))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [dYinvApply_apply]
  have h1 : ‖trR v • (hermCoord d x)⁻¹ a b‖ ≤
      (d : ℝ) * M * (d : ℝ) ^ d * (1 + ‖x‖) ^ (2 * d + 1) / detR x ^ 2 * ‖v‖ := by
    have hdet_le := UBWishartIBPAAux.detR_le_pow_one_add_norm hx
    have hinv_le : 1 / detR x ≤ (d : ℝ) ^ d * (1 + ‖x‖) ^ d / detR x ^ 2 := by
      rw [div_le_div_iff₀ hdet (pow_pos hdet 2)]
      calc 1 * detR x ^ 2 = detR x * detR x := by ring
        _ ≤ (d : ℝ) ^ d * (1 + ‖x‖) ^ d * detR x :=
            mul_le_mul_of_nonneg_right hdet_le hdet.le
    have hpow : (1 + ‖x‖) ^ ((d - 1) + d) ≤ (1 + ‖x‖) ^ (2 * d + 1) :=
      pow_le_pow_right₀ h1x (by omega)
    rw [norm_smul, Real.norm_eq_abs]
    calc |trR v| * ‖(hermCoord d x)⁻¹ a b‖
        ≤ ((d : ℝ) * ‖v‖) * (M * (1 + ‖x‖) ^ (d - 1) / detR x) :=
          mul_le_mul (abs_trR_le v) (UBWishartIBPAAux.norm_inv_hermCoord_apply_le hx a b)
            (norm_nonneg _) (by positivity)
      _ = (d : ℝ) * M * (1 + ‖x‖) ^ (d - 1) * (1 / detR x) * ‖v‖ := by ring
      _ ≤ (d : ℝ) * M * (1 + ‖x‖) ^ (d - 1) *
            ((d : ℝ) ^ d * (1 + ‖x‖) ^ d / detR x ^ 2) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by positivity))
            (norm_nonneg v)
      _ = (d : ℝ) * M * (d : ℝ) ^ d * (1 + ‖x‖) ^ ((d - 1) + d) / detR x ^ 2 * ‖v‖ := by
          rw [pow_add]; ring
      _ ≤ (d : ℝ) * M * (d : ℝ) ^ d * (1 + ‖x‖) ^ (2 * d + 1) / detR x ^ 2 * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
              (pow_nonneg hdet.le 2)) (norm_nonneg v)
  have h2 : ‖trR x • ((hermCoord d x)⁻¹ * hermCoord d v * (hermCoord d x)⁻¹) a b‖ ≤
      (d : ℝ) ^ 3 * M ^ 2 * (1 + ‖x‖) ^ (2 * d + 1) / detR x ^ 2 * ‖v‖ := by
    have hpow : (1 + ‖x‖) ^ (1 + (d - 1) + (d - 1)) ≤ (1 + ‖x‖) ^ (2 * d + 1) :=
      pow_le_pow_right₀ h1x (by omega)
    have hmat_le : ‖((hermCoord d x)⁻¹ * hermCoord d v * (hermCoord d x)⁻¹) a b‖ ≤
        (d : ℝ) ^ 2 * M ^ 2 * (1 + ‖x‖) ^ ((d - 1) + (d - 1)) / detR x ^ 2 * ‖v‖ := by
      have hexp : ((hermCoord d x)⁻¹ * hermCoord d v * (hermCoord d x)⁻¹) a b =
          ∑ q : Fin d, ∑ p : Fin d,
            (hermCoord d x)⁻¹ a p * hermCoord d v p q * (hermCoord d x)⁻¹ q b := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [hexp]
      calc ‖∑ q : Fin d, ∑ p : Fin d,
              (hermCoord d x)⁻¹ a p * hermCoord d v p q * (hermCoord d x)⁻¹ q b‖
          ≤ ∑ q : Fin d, ‖∑ p : Fin d,
              (hermCoord d x)⁻¹ a p * hermCoord d v p q * (hermCoord d x)⁻¹ q b‖ :=
            norm_sum_le _ _
        _ ≤ ∑ q : Fin d, ∑ p : Fin d,
              ‖(hermCoord d x)⁻¹ a p‖ * ‖hermCoord d v p q‖ * ‖(hermCoord d x)⁻¹ q b‖ := by
            refine Finset.sum_le_sum fun q _ => (norm_sum_le _ _).trans ?_
            simp only [norm_mul, le_refl]
        _ ≤ ∑ _q : Fin d, ∑ _p : Fin d,
              (M * (1 + ‖x‖) ^ (d - 1) / detR x) * ‖v‖ *
                (M * (1 + ‖x‖) ^ (d - 1) / detR x) :=
            Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun p _ =>
              mul_le_mul
                (mul_le_mul (UBWishartIBPAAux.norm_inv_hermCoord_apply_le hx a p)
                  (norm_hermCoord_apply_le v p q) (norm_nonneg _) (by positivity))
                (UBWishartIBPAAux.norm_inv_hermCoord_apply_le hx q b)
                (norm_nonneg _) (by positivity)
        _ = (d : ℝ) ^ 2 * M ^ 2 * (1 + ‖x‖) ^ ((d - 1) + (d - 1)) / detR x ^ 2 * ‖v‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [pow_add]; ring
    rw [norm_smul, Real.norm_eq_abs]
    calc |trR x| * ‖((hermCoord d x)⁻¹ * hermCoord d v * (hermCoord d x)⁻¹) a b‖
        ≤ ((d : ℝ) * (1 + ‖x‖)) *
            ((d : ℝ) ^ 2 * M ^ 2 * (1 + ‖x‖) ^ ((d - 1) + (d - 1)) / detR x ^ 2 * ‖v‖) :=
          mul_le_mul htr_le hmat_le (norm_nonneg _) (by positivity)
      _ = (d : ℝ) ^ 3 * M ^ 2 * (1 + ‖x‖) ^ (1 + (d - 1) + (d - 1)) / detR x ^ 2 * ‖v‖ := by
          rw [pow_add, pow_add, pow_add, pow_one]; ring
      _ ≤ (d : ℝ) ^ 3 * M ^ 2 * (1 + ‖x‖) ^ (2 * d + 1) / detR x ^ 2 * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
              (pow_nonneg hdet.le 2)) (norm_nonneg v)
  calc ‖trR v • (hermCoord d x)⁻¹ a b -
          trR x • ((hermCoord d x)⁻¹ * hermCoord d v * (hermCoord d x)⁻¹) a b‖
      ≤ ‖trR v • (hermCoord d x)⁻¹ a b‖ +
          ‖trR x • ((hermCoord d x)⁻¹ * hermCoord d v * (hermCoord d x)⁻¹) a b‖ :=
        norm_sub_le _ _
    _ ≤ (d : ℝ) * M * (d : ℝ) ^ d * (1 + ‖x‖) ^ (2 * d + 1) / detR x ^ 2 * ‖v‖ +
          (d : ℝ) ^ 3 * M ^ 2 * (1 + ‖x‖) ^ (2 * d + 1) / detR x ^ 2 * ‖v‖ :=
        add_le_add h1 h2
    _ = ((d : ℝ) * M * (d : ℝ) ^ d + (d : ℝ) ^ 3 * M ^ 2) *
          (1 + ‖x‖) ^ (2 * d + 1) / detR x ^ 2 * ‖v‖ := by ring

/-- Recursive Fréchet derivative of `y ↦ (Y(y)^j)_{ab}` on the cone. -/
def dYpowApply : ℕ → HE d → Fin d → Fin d → (HE d →L[ℝ] ℂ)
  | 0, _, _, _ => 0
  | j + 1, x, a, b =>
      ∑ c : Fin d, (((Yinv x ^ j) a c) • dYinvApply x c b + (Yinv x c b) • dYpowApply j x a c)

theorem hasFDerivAt_Ypow_apply (j : ℕ) {x : HE d} (hx : x ∈ posCone d) (a b : Fin d) :
    HasFDerivAt (fun y : HE d => (Yinv y ^ j) a b) (dYpowApply j x a b) x := by
  induction j generalizing a b with
  | zero =>
    simpa only [pow_zero, dYpowApply] using hasFDerivAt_const ((1 : Matrix (Fin d) (Fin d) ℂ) a b) x
  | succ j ih =>
    have hfun : (fun y : HE d => (Yinv y ^ (j + 1)) a b) =
        fun y => ∑ c : Fin d, (Yinv y ^ j) a c * Yinv y c b := by
      funext y
      rw [pow_succ, Matrix.mul_apply]
    rw [hfun, dYpowApply]
    exact HasFDerivAt.fun_sum fun c _ => (ih a c).fun_mul (hasFDerivAt_Yinv_apply hx c b)

theorem dYpowApply_ibpField (j : ℕ) {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {x : HE d} (hx : x ∈ posCone d) (a b : Fin d) :
    dYpowApply j x a b (ibpField H x) =
      (j : ℂ) * H.trace * (Yinv x ^ j) a b -
        ∑ t ∈ Finset.Icc 1 j,
          (Yinv x ^ t * H * Yinv x ^ (j + 1 - t) : Matrix (Fin d) (Fin d) ℂ) a b := by
  induction j generalizing a b with
  | zero =>
    simp [dYpowApply]
  | succ j ih =>
    simp only [dYpowApply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, dYinvApply_ibpField hH hx, ih]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have hA : (∑ c : Fin d, (Yinv x ^ j) a c * (H.trace * Yinv x c b)) =
        H.trace * (Yinv x ^ (j + 1)) a b := by
      rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    have hB : (∑ c : Fin d, (Yinv x ^ j) a c * (Yinv x * H * Yinv x) c b) =
        (Yinv x ^ (j + 1) * H * Yinv x ^ 1) a b := by
      have h1 : Yinv x ^ j * (Yinv x * H * Yinv x) = Yinv x ^ (j + 1) * H * Yinv x ^ 1 := by
        rw [pow_succ, pow_one]
        simp only [Matrix.mul_assoc]
      rw [← h1, Matrix.mul_apply]
    have hC : (∑ c : Fin d, Yinv x c b * ((j : ℂ) * H.trace * (Yinv x ^ j) a c)) =
        (j : ℂ) * H.trace * (Yinv x ^ (j + 1)) a b := by
      rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    have hD : (∑ c : Fin d, Yinv x c b * ∑ t ∈ Finset.Icc 1 j,
          (Yinv x ^ t * H * Yinv x ^ (j + 1 - t)) a c) =
        ∑ t ∈ Finset.Icc 1 j, (Yinv x ^ t * H * Yinv x ^ (j + 2 - t)) a b := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht_le : t ≤ j := (Finset.mem_Icc.1 ht).2
      have hexp : j + 2 - t = (j + 1 - t) + 1 := by omega
      rw [hexp, pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [hA, hB, hC, hD, Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1)]
    have hsub : j + 1 + 1 - (j + 1) = 1 := by omega
    rw [hsub]
    push_cast
    ring

theorem exists_norm_dYpowApply_le (j : ℕ) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ x ∈ posCone d, ∀ a b : Fin d,
      ‖dYpowApply j x a b‖ ≤ C * (1 + ‖x‖) ^ p / detR x ^ (j + 1) := by
  induction j with
  | zero =>
    refine ⟨0, 0, le_rfl, fun x _ a b => ?_⟩
    simp [dYpowApply]
  | succ j ih =>
    obtain ⟨Cj, pj, hCj, hbd⟩ := ih
    let CdY : ℝ := (d : ℝ) * ((d - 1).factorial : ℝ) * (d : ℝ) ^ d +
      (d : ℝ) ^ 3 * ((d - 1).factorial : ℝ) ^ 2
    let C1 : ℝ := ((d : ℝ) * d.factorial) ^ j * CdY
    let C2 : ℝ := (d.factorial : ℝ) * Cj
    let p1 : ℕ := d * j + (2 * d + 1)
    let p2 : ℕ := d + pj
    refine ⟨(d : ℝ) * (C1 + C2), max p1 p2, by positivity, fun x hx a b => ?_⟩
    have hdet := detR_pos hx
    have h1x : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    rw [dYpowApply]
    calc ‖∑ c : Fin d, (((Yinv x ^ j) a c) • dYinvApply x c b +
            (Yinv x c b) • dYpowApply j x a c)‖
        ≤ ∑ c : Fin d, ‖((Yinv x ^ j) a c) • dYinvApply x c b +
            (Yinv x c b) • dYpowApply j x a c‖ := norm_sum_le _ _
      _ ≤ ∑ c : Fin d, (‖(Yinv x ^ j) a c‖ * ‖dYinvApply x c b‖ +
            ‖Yinv x c b‖ * ‖dYpowApply j x a c‖) := by
          refine Finset.sum_le_sum fun c _ => (norm_add_le _ _).trans ?_
          simp only [norm_smul, le_refl]
      _ ≤ ∑ _c : Fin d,
            ((C1 + C2) * (1 + ‖x‖) ^ max p1 p2 / detR x ^ (j + 2)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have ht1 : ‖(Yinv x ^ j) a c‖ * ‖dYinvApply x c b‖ ≤
              C1 * (1 + ‖x‖) ^ max p1 p2 / detR x ^ (j + 2) := by
            calc ‖(Yinv x ^ j) a c‖ * ‖dYinvApply x c b‖
                ≤ (((d : ℝ) * d.factorial) ^ j * (1 + ‖x‖) ^ (d * j) / detR x ^ j) *
                    (CdY * (1 + ‖x‖) ^ (2 * d + 1) / detR x ^ 2) :=
                  mul_le_mul (norm_Ypow_apply_le hx j a c) (norm_dYinvApply_le hx c b)
                    (norm_nonneg _) (by positivity)
              _ = C1 * (1 + ‖x‖) ^ p1 / detR x ^ (j + 2) := by
                  simp only [C1, p1, pow_add]; ring
              _ ≤ C1 * (1 + ‖x‖) ^ max p1 p2 / detR x ^ (j + 2) :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1x (le_max_left _ _))
                      (by positivity)) (pow_nonneg hdet.le _)
          have ht2 : ‖Yinv x c b‖ * ‖dYpowApply j x a c‖ ≤
              C2 * (1 + ‖x‖) ^ max p1 p2 / detR x ^ (j + 2) := by
            calc ‖Yinv x c b‖ * ‖dYpowApply j x a c‖
                ≤ ((d.factorial : ℝ) * (1 + ‖x‖) ^ d / detR x) *
                    (Cj * (1 + ‖x‖) ^ pj / detR x ^ (j + 1)) :=
                  mul_le_mul (norm_Yinv_apply_le hx c b) (hbd x hx a c)
                    (norm_nonneg _) (by positivity)
              _ = C2 * (1 + ‖x‖) ^ p2 / detR x ^ (j + 2) := by
                  simp only [C2, p2, pow_add, pow_succ]; ring
              _ ≤ C2 * (1 + ‖x‖) ^ max p1 p2 / detR x ^ (j + 2) :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1x (le_max_right _ _))
                      (by positivity)) (pow_nonneg hdet.le _)
          calc ‖(Yinv x ^ j) a c‖ * ‖dYinvApply x c b‖ + ‖Yinv x c b‖ * ‖dYpowApply j x a c‖
              ≤ C1 * (1 + ‖x‖) ^ max p1 p2 / detR x ^ (j + 2) +
                  C2 * (1 + ‖x‖) ^ max p1 p2 / detR x ^ (j + 2) := add_le_add ht1 ht2
            _ = (C1 + C2) * (1 + ‖x‖) ^ max p1 p2 / detR x ^ (j + 2) := by ring
      _ = (d : ℝ) * (C1 + C2) * (1 + ‖x‖) ^ max p1 p2 / detR x ^ (j + 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- `w · (Y^t H Y^s)_{ab}` is integrable when `t + s ≤ rexp d`. -/
theorem integrable_weight_mul_Ypow_mul_H_mul_Ypow {t s : ℕ} (hts : t + s ≤ rexp d)
    (H : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) :
    Integrable (fun x : HE d => weight x • ((Yinv x ^ t * H * Yinv x ^ s) a b)) := by
  have hexp : ∀ x : HE d, (Yinv x ^ t * H * Yinv x ^ s) a b =
      ∑ q : Fin d, ∑ p : Fin d, H p q * ((Yinv x ^ t) a p * (Yinv x ^ s) q b) := fun x => by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
  refine (integrable_finsetSum Finset.univ fun q _ =>
    integrable_finsetSum Finset.univ fun p _ =>
      integrable_const_mul (H p q) (integrable_weight_mul_Ypow_apply_mul hts a p q b)).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [hexp x, Finset.smul_sum]

/-- `w · Tr(YH) (Y^j)_{ab}` is integrable when `1 + j ≤ rexp d`. -/
theorem integrable_weight_mul_trace_Yinv_mul_H_mul_Ypow {j : ℕ} (hj : 1 + j ≤ rexp d)
    (H : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) :
    Integrable (fun x : HE d => weight x • ((Yinv x * H).trace * (Yinv x ^ j) a b)) := by
  have hexp : ∀ x : HE d, (Yinv x * H).trace * (Yinv x ^ j) a b =
      ∑ p : Fin d, ∑ q : Fin d, H q p * ((Yinv x ^ 1) p q * (Yinv x ^ j) a b) := fun x => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul, pow_one]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  refine (integrable_finsetSum Finset.univ fun p _ =>
    integrable_finsetSum Finset.univ fun q _ =>
      integrable_const_mul (H q p) (integrable_weight_mul_Ypow_apply_mul hj p q a b)).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [hexp x, Finset.smul_sum]

end UBWishartIBPAux

open UBWishartIBPAux

/-- `w · Y_{ab} (τ^{⊗k})_{xy}` is integrable: on the cone `|Y_{ab}| ≤ d! (1+‖z‖)^d / det ψz`
(`norm_Yinv_apply_le`) and `|(τ^{⊗k})_{xy}| ≤ 1` (`norm_tpow_tau_apply_le`), both continuous on the
cone (`continuousOn_Yinv`, `continuousOn_tau`); exponent `K = 1 ≤ r` since `d ≥ 1` (`a : Fin d`).
Use `integrable_weight_mul_of_continuousOn`. -/
theorem integrable_weight_mul_Yinv_apply_mul_tpow (k : ℕ) (a b : Fin d) (x y : Fin k → Fin d) :
    Integrable (fun z : HE d => weight z • (Yinv z a b * tpow k (tau z) x y)) := by
  have hd : 1 ≤ rexp d := by
    have := a.pos
    unfold rexp
    omega
  have hc : ContinuousOn (fun z : HE d => Yinv z a b * tpow k (tau z) x y) (posCone d) := by
    refine ((continuous_id.matrix_elem a b).comp_continuousOn (continuousOn_Yinv d)).mul ?_
    show ContinuousOn (fun z : HE d => ∏ s, tau z (x s) (y s)) (posCone d)
    exact continuousOn_finsetProd Finset.univ fun s _ =>
      (continuous_id.matrix_elem (x s) (y s)).comp_continuousOn (continuousOn_tau d)
  refine integrable_weight_mul_of_continuousOn hc (C := (d.factorial : ℝ)) (p := d) (K := 1)
    (fun z hz => ?_) hd
  rw [norm_mul, pow_one]
  calc ‖Yinv z a b‖ * ‖tpow k (tau z) x y‖
      ≤ ((d.factorial : ℝ) * (1 + ‖z‖) ^ d / detR z) * 1 :=
        mul_le_mul (norm_Yinv_apply_le hz a b) (norm_tpow_tau_apply_le hz x y)
          (norm_nonneg _) (by have := detR_pos hz; positivity)
    _ = (d.factorial : ℝ) * (1 + ‖z‖) ^ d / detR z := mul_one _

private theorem integrable_rhs_tpow (k : ℕ) (H : Matrix (Fin d) (Fin d) ℂ)
    (x y : Fin (k + 1) → Fin d) :
    Integrable (fun z : HE d => weight z •
      (((cW d : ℂ) * H.trace - (rexp d : ℂ) * (Yinv z * H).trace) *
        tpow (k + 1) (tau z) x y)) := by
  have h1 : Integrable (fun z : HE d => weight z •
      (((cW d : ℂ) * H.trace) * tpow (k + 1) (tau z) x y)) :=
    integrable_const_mul _ (integrable_weight_mul_tpow x y)
  have h2 : Integrable (fun z : HE d => weight z •
      ((rexp d : ℂ) * (Yinv z * H).trace * tpow (k + 1) (tau z) x y)) := by
    have hexp : ∀ z : HE d, (rexp d : ℂ) * (Yinv z * H).trace * tpow (k + 1) (tau z) x y =
        ∑ a : Fin d, ∑ b : Fin d,
          ((rexp d : ℂ) * H b a) * (Yinv z a b * tpow (k + 1) (tau z) x y) := fun z => by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    refine (integrable_finsetSum Finset.univ fun a _ =>
      integrable_finsetSum Finset.univ fun b _ =>
        integrable_const_mul ((rexp d : ℂ) * H b a)
          (integrable_weight_mul_Yinv_apply_mul_tpow (k + 1) a b x y)).congr
      (Filter.Eventually.of_forall fun z => ?_)
    simp only [hexp z, Finset.smul_sum]
  refine (h1.sub h2).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.sub_apply, ← smul_sub]
  congr 1
  ring

private theorem upper_ibp_tpow_hermitian [NeZero d] (k : ℕ) {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) :
    ∑ s : Fin (k + 1), slotKron s H (sigmaW d k) -
        (((k + 1 : ℕ) : ℂ) * H.trace) • sigmaW d (k + 1) =
      Matrix.of fun x y => wexp fun z =>
        ((cW d : ℂ) * H.trace - (rexp d : ℂ) * (Yinv z * H).trace) *
          tpow (k + 1) (tau z) x y := by
  ext x y
  simp only [Matrix.of_apply]
  let G : HE d → ℂ := fun z => tpow (k + 1) (tau z) x y
  let G' : HE d → HE d →L[ℝ] ℂ := fun z =>
    ∑ s : Fin (k + 1), (∏ r ∈ Finset.univ.erase s, tau z (x r) (y r)) • dtauApply z (x s) (y s)
  have hK : 0 + 2 ≤ rexp d := by
    have := NeZero.pos d
    unfold rexp
    omega
  have hderiv : ∀ z ∈ posCone d, HasFDerivAt G (G' z) z := fun z hz =>
    HasFDerivAt.finsetProd (u := Finset.univ) fun s _ => hasFDerivAt_tau_apply hz (x s) (y s)
  have hG : ∀ z ∈ posCone d, ‖G z‖ ≤ 1 * (1 + ‖z‖) ^ 0 / detR z ^ 0 := fun z hz => by
    simpa only [pow_zero, mul_one, div_one] using norm_tpow_tau_apply_le hz x y
  have hG' : ∀ z ∈ posCone d, ‖G' z‖ ≤
      ((k + 1 : ℝ) * ((1 + (d : ℝ)) * (d : ℝ) ^ (d - 1))) * (1 + ‖z‖) ^ (d - 1) /
        detR z ^ (0 + 1) := by
    intro z hz
    have hdet := detR_pos hz
    rw [zero_add, pow_one]
    calc ‖G' z‖ ≤ ∑ s : Fin (k + 1),
            ‖(∏ r ∈ Finset.univ.erase s, tau z (x r) (y r)) • dtauApply z (x s) (y s)‖ :=
          norm_sum_le _ _
      _ = ∑ s : Fin (k + 1),
            ‖∏ r ∈ Finset.univ.erase s, tau z (x r) (y r)‖ * ‖dtauApply z (x s) (y s)‖ := by
          simp only [norm_smul]
      _ ≤ ∑ _s : Fin (k + 1),
            1 * (((1 + (d : ℝ)) * (d : ℝ) ^ (d - 1)) * (1 + ‖z‖) ^ (d - 1) / detR z) := by
          refine Finset.sum_le_sum fun s _ =>
            mul_le_mul ?_ (norm_dtauApply_le hz (x s) (y s)) (norm_nonneg _) zero_le_one
          rw [norm_prod]
          exact Finset.prod_le_one (fun r _ => norm_nonneg _)
            (fun r _ => norm_tau_apply_le hz (x r) (y r))
      _ = ((k + 1 : ℝ) * ((1 + (d : ℝ)) * (d : ℝ) ^ (d - 1))) * (1 + ‖z‖) ^ (d - 1) / detR z := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]
          push_cast
          ring
  have hibp := upper_ibp hH hK hderiv hG hG'
  have hdir : ∀ z ∈ posCone d, G' z (ibpField H z) =
      (∑ s : Fin (k + 1), H (x s) (y s) * tpow k (tau z) (s.removeNth x) (s.removeNth y)) -
        (((k + 1 : ℕ) : ℂ) * H.trace) * tpow (k + 1) (tau z) x y := by
    intro z hz
    have hγ : HasDerivAt (fun ε : ℝ => z + ε • ibpField H z) (ibpField H z) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (ibpField H z)).const_add z
    have h1 : HasDerivAt (fun ε : ℝ => G (z + ε • ibpField H z)) (G' z (ibpField H z)) 0 :=
      (hderiv z hz).comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
    have h2 : HasDerivAt (fun ε : ℝ => G (z + ε • ibpField H z))
        (∑ s : Fin (k + 1), slotKron s (H - H.trace • tau z) (tpow k (tau z)) x y) 0 := by
      have hfun : (fun ε : ℝ => G (z + ε • ibpField H z)) =
          fun ε : ℝ => tpow (k + 1) (tau z + ε • (H - H.trace • tau z)) x y := by
        funext ε
        simp only [G, tau_add_smul_ibpField hH hz]
      rw [hfun]
      exact hasDerivAt_tpow_apply (tau z) (H - H.trace • tau z) x y
    rw [h1.unique h2]
    have hslot : ∀ s : Fin (k + 1),
        slotKron s (H - H.trace • tau z) (tpow k (tau z)) x y =
          H (x s) (y s) * tpow k (tau z) (s.removeNth x) (s.removeNth y) -
            H.trace * tpow (k + 1) (tau z) x y := fun s => by
      rw [slotKron_sub_left, slotKron_smul_left, ← tpow_split (tau z) s, Matrix.sub_apply,
        Matrix.smul_apply, slotKron_apply, smul_eq_mul]
    simp only [hslot, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [← hibp, wexp_congr hdir]
  have hint_sum : Integrable (fun z : HE d => weight z •
      ∑ s : Fin (k + 1), H (x s) (y s) * tpow k (tau z) (s.removeNth x) (s.removeNth y)) := by
    refine (integrable_finsetSum Finset.univ fun s _ =>
      integrable_const_mul (H (x s) (y s))
        (integrable_weight_mul_tpow (s.removeNth x) (s.removeNth y))).congr
      (Filter.Eventually.of_forall fun z => by simp only [Finset.smul_sum])
  have hint_sub : Integrable (fun z : HE d => weight z •
      ((((k + 1 : ℕ) : ℂ) * H.trace) * tpow (k + 1) (tau z) x y)) :=
    integrable_const_mul _ (integrable_weight_mul_tpow x y)
  rw [wexp_sub hint_sum hint_sub, wexp_sum Finset.univ
    (fun s _ => integrable_const_mul (H (x s) (y s))
      (integrable_weight_mul_tpow (s.removeNth x) (s.removeNth y))),
    wexp_const_mul]
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, slotKron_apply, smul_eq_mul,
    sigmaW_apply_tpow]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [wexp_const_mul]

/-- **B6 for `F = τ^{⊗(k+1)}`, and B7 steps 2–3** (every complex `H`; `N = k + 1`):
`∑_s H_s ⊗ σ_{k,ŝ} − (k+1)(Tr H) σ_{k+1} = E[(c Tr H − r Tr(YH)) τ^{⊗(k+1)}]`, entrywise. With
`H = E_ij` the left side is `N` times the `(i,j)` target block of `σ^{1/2} L σ^{1/2}` and the right
side is `E[(c δ_ij − r Y_ji) τ^{⊗N}]` (`UBMiddleProgram`, `block_eq_wexp`).

Proof sketch.
1. Hermitian `H`, fixed `x y`: apply `upper_ibp` to `G z = (τ(z)^{⊗(k+1)})_{xy} =
   ∏_s τ(z)_{x_s y_s}` with `K = 0` (`4 ≤ rexp d`). On the cone each entry
   `τ_{ab} = (Tr ψ)⁻¹ ψ_{ab}` has derivative `D_{ab}(z) v = (Tr ψz)⁻¹ (ψv_{ab} − Tr ψv · τ(z)_{ab})`
   (`trR_pos`, `HasFDerivAt.inv`, `HasFDerivAt.smul`), and `HasFDerivAt.finsetProd` gives
   `G' z = ∑_s (∏_{r ≠ s} τ_{x_r y_r}) • D_{x_s y_s}(z)`. Growth: `‖G z‖ ≤ 1`
   (`norm_tpow_tau_apply_le`) and `‖D_{ab}(z)‖ ≤ (1 + d) / Tr ψz ≤
   (1 + d) d^{d−1} (1 + ‖z‖)^{d−1} / det ψz` (`norm_hermCoord_apply_le`, `abs_trR_le`,
   `norm_tau_apply_le`, `detR_le_trR_pow`). Along the field
   `D_{ab}(z)(L_H z) = (H − (Tr H) τ(z))_{ab}` (`hermCoord_ibpField`, `trR_ibpField`, `tau_def`;
   or `tau_add_smul_ibpField` with `hasDerivAt_tpow_apply` and `HasDerivAt.unique`), so
   `G' z (L_H z) = ∑_s slotKron s (H − (Tr H) • τ z) (tpow k (τ z)) x y` (`slotKron_apply`,
   `Fin.prod_univ_succAbove`, `Fin.removeNth`).
2. Split the left expectation (`wexp_sum`, `wexp_sub`, `wexp_const_mul`,
   `integrable_weight_mul_tpow`): `E[slotKron s H (tpow k τ) x y] = slotKron s H σ_k x y`
   (`sigmaW_apply_tpow`) and `slotKron s τ (tpow k τ) = tpow (k+1) τ` (`tpow_split`), whose
   expectation is `σ_{k+1}`.
3. `ℂ`-linear extension: both sides are `ℂ`-linear in `H` (the right side by
   `integrable_weight_mul_Yinv_apply_mul_tpow`, `wexp_add`, `wexp_const_mul`); write
   `H = A + i B` with `A = (H + Hᴴ)/2` and `B = (H − Hᴴ)/(2i)` Hermitian. -/
theorem upper_ibp_tpow [NeZero d] (k : ℕ) (H : Matrix (Fin d) (Fin d) ℂ) :
    ∑ s : Fin (k + 1), slotKron s H (sigmaW d k) -
        (((k + 1 : ℕ) : ℂ) * H.trace) • sigmaW d (k + 1) =
      Matrix.of fun x y => wexp fun z =>
        ((cW d : ℂ) * H.trace - (rexp d : ℂ) * (Yinv z * H).trace) *
          tpow (k + 1) (tau z) x y := by
  obtain ⟨A, B, hA, hB, rfl⟩ := matrix_hermitian_decomp H
  have h1 := upper_ibp_tpow_hermitian k hA
  have h2 := upper_ibp_tpow_hermitian k hB
  ext x y
  have h1xy := congrFun (congrFun h1 x) y
  have h2xy := congrFun (congrFun h2 x) y
  simp only [Matrix.of_apply] at h1xy h2xy ⊢
  have hLHS : (∑ s : Fin (k + 1), slotKron s (A + Complex.I • B) (sigmaW d k) -
        (((k + 1 : ℕ) : ℂ) * (A + Complex.I • B).trace) • sigmaW d (k + 1)) x y =
      (∑ s : Fin (k + 1), slotKron s A (sigmaW d k) -
        (((k + 1 : ℕ) : ℂ) * A.trace) • sigmaW d (k + 1)) x y +
      Complex.I * (∑ s : Fin (k + 1), slotKron s B (sigmaW d k) -
        (((k + 1 : ℕ) : ℂ) * B.trace) • sigmaW d (k + 1)) x y := by
    simp only [slotKron_add_left, slotKron_smul_left, Matrix.trace_add, Matrix.trace_smul,
      Finset.sum_add_distrib, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  have hRHS : wexp (fun z =>
        ((cW d : ℂ) * (A + Complex.I • B).trace -
          (rexp d : ℂ) * (Yinv z * (A + Complex.I • B)).trace) * tpow (k + 1) (tau z) x y) =
      wexp (fun z => ((cW d : ℂ) * A.trace - (rexp d : ℂ) * (Yinv z * A).trace) *
          tpow (k + 1) (tau z) x y) +
      Complex.I * wexp (fun z => ((cW d : ℂ) * B.trace - (rexp d : ℂ) * (Yinv z * B).trace) *
          tpow (k + 1) (tau z) x y) := by
    have hfun : (fun z : HE d =>
          ((cW d : ℂ) * (A + Complex.I • B).trace -
            (rexp d : ℂ) * (Yinv z * (A + Complex.I • B)).trace) * tpow (k + 1) (tau z) x y) =
        fun z => ((cW d : ℂ) * A.trace - (rexp d : ℂ) * (Yinv z * A).trace) *
            tpow (k + 1) (tau z) x y +
          Complex.I * (((cW d : ℂ) * B.trace - (rexp d : ℂ) * (Yinv z * B).trace) *
            tpow (k + 1) (tau z) x y) := by
      funext z
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.mul_add, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_smul]
      simp only [smul_eq_mul]
      ring
    rw [hfun, wexp_add (integrable_rhs_tpow k A x y)
      (integrable_const_mul Complex.I (integrable_rhs_tpow k B x y)), wexp_const_mul]
  rw [hLHS, hRHS, h1xy, h2xy]

private theorem upper_ibp_Ypow_hermitian [NeZero d] {j : ℕ} (hj : j ≤ 2) (a b : Fin d)
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    (j : ℂ) * H.trace * wexp (fun x => (Yinv x ^ j) a b) -
        ∑ t ∈ Finset.Icc 1 j,
          wexp (fun x => (Yinv x ^ t * H * Yinv x ^ (j + 1 - t) : Matrix (Fin d) (Fin d) ℂ) a b) =
      (cW d : ℂ) * H.trace * wexp (fun x => (Yinv x ^ j) a b) -
        (rexp d : ℂ) * wexp (fun x => (Yinv x * H).trace * (Yinv x ^ j) a b) := by
  have hK : j + 2 ≤ rexp d := by
    have := NeZero.pos d
    unfold rexp
    omega
  have hjr : j ≤ rexp d := by omega
  have h1jr : 1 + j ≤ rexp d := by omega
  obtain ⟨C₂, p₂, _, hG'⟩ := exists_norm_dYpowApply_le (d := d) j
  have hibp := upper_ibp (G := fun x : HE d => (Yinv x ^ j) a b)
    (G' := fun x => dYpowApply j x a b)
    (C₁ := ((d : ℝ) * d.factorial) ^ j) (C₂ := C₂) (p₁ := d * j) (p₂ := p₂) (K := j)
    hH hK (fun x hx => hasFDerivAt_Ypow_apply j hx a b)
    (fun x hx => norm_Ypow_apply_le hx j a b) (fun x hx => hG' x hx a b)
  have hdir : ∀ x ∈ posCone d, dYpowApply j x a b (ibpField H x) =
      ((j : ℂ) * H.trace) * (Yinv x ^ j) a b -
        ∑ t ∈ Finset.Icc 1 j,
          (Yinv x ^ t * H * Yinv x ^ (j + 1 - t) : Matrix (Fin d) (Fin d) ℂ) a b :=
    fun x hx => dYpowApply_ibpField j hH hx a b
  have hint_t : ∀ t ∈ Finset.Icc 1 j,
      Integrable (fun x : HE d =>
        weight x • ((Yinv x ^ t * H * Yinv x ^ (j + 1 - t) : Matrix (Fin d) (Fin d) ℂ) a b)) := by
    intro t ht
    have hts : t + (j + 1 - t) ≤ rexp d := by
      have := (Finset.mem_Icc.1 ht).2
      omega
    exact integrable_weight_mul_Ypow_mul_H_mul_Ypow hts H a b
  have hint_sum : Integrable (fun x : HE d => weight x •
      ∑ t ∈ Finset.Icc 1 j,
        (Yinv x ^ t * H * Yinv x ^ (j + 1 - t) : Matrix (Fin d) (Fin d) ℂ) a b) := by
    refine (integrable_finsetSum _ hint_t).congr
      (Filter.Eventually.of_forall fun x => by simp only [Finset.smul_sum])
  have hLHS : wexp (fun x => dYpowApply j x a b (ibpField H x)) =
      (j : ℂ) * H.trace * wexp (fun x => (Yinv x ^ j) a b) -
        ∑ t ∈ Finset.Icc 1 j,
          wexp (fun x => (Yinv x ^ t * H * Yinv x ^ (j + 1 - t) : Matrix (Fin d) (Fin d) ℂ) a b) := by
    rw [wexp_congr hdir,
      wexp_sub (integrable_const_mul _ (integrable_weight_mul_Ypow_apply hjr a b)) hint_sum,
      wexp_const_mul, wexp_sum _ hint_t]
  have hRHS : wexp (fun x => ((cW d : ℂ) * H.trace - (rexp d : ℂ) * (Yinv x * H).trace) *
        (Yinv x ^ j) a b) =
      (cW d : ℂ) * H.trace * wexp (fun x => (Yinv x ^ j) a b) -
        (rexp d : ℂ) * wexp (fun x => (Yinv x * H).trace * (Yinv x ^ j) a b) := by
    have hfun : (fun x : HE d => ((cW d : ℂ) * H.trace - (rexp d : ℂ) * (Yinv x * H).trace) *
          (Yinv x ^ j) a b) =
        fun x => ((cW d : ℂ) * H.trace) * (Yinv x ^ j) a b -
          (rexp d : ℂ) * ((Yinv x * H).trace * (Yinv x ^ j) a b) := by
      funext x; ring
    rw [hfun, wexp_sub
      (integrable_const_mul _ (integrable_weight_mul_Ypow_apply hjr a b))
      (integrable_const_mul _ (integrable_weight_mul_trace_Yinv_mul_H_mul_Ypow h1jr H a b)),
      wexp_const_mul, wexp_const_mul]
  rw [← hLHS, ← hRHS, hibp]

/-- **B6 for `F = (Y^j)_{ab}`, `j ≤ 2`** (every complex `H`), with the expectations split:
`j (Tr H) E[(Y^j)_{ab}] − ∑_{t=1}^{j} E[(Y^t H Y^{j+1−t})_{ab}]
  = c (Tr H) E[(Y^j)_{ab}] − r E[Tr(YH) (Y^j)_{ab}]`.
The left side is `E[D(Y^j)[H − (Tr H)τ]_{ab}]` with `∂_K Y = −Y K Y`:
`D(Y^j)[K] = −∑_{t=1}^{j} Y^t K Y^{j+1−t}`, and `Y^t τ Y^{j+1−t} = Y^j` on the cone. Taking
`H = E_ab` and summing over `a, b` gives the moment recursion of `UBInverseMoments`
(`(Y^t E_ab Y^s)_{ab} = (Y^t)_{aa} (Y^s)_{bb}`, `Tr(Y E_ab) = Y_{ba}`; the summands are
integrable by `integrable_weight_mul_Ypow_apply_mul`).

Proof sketch.
1. Hermitian `H`: apply `upper_ibp` to `G z = (Y(z)^j)_{ab}` with `K = j` (`j + 2 ≤ 4 ≤ rexp d`).
   On the cone `Y = Tr ψ · (ψ)⁻¹` (`Yinv_eq_smul_inv`); the inverse has derivative
   `v ↦ −(ψz)⁻¹ ψv (ψz)⁻¹` (entrywise from `(ψz)⁻¹ = (det ψz)⁻¹ adj ψz`, or
   `hasFDerivAt_ringInverse` under a normed-ring structure on matrices), so
   `DY(z)[v] = Tr ψv · (ψz)⁻¹ − Tr ψz · (ψz)⁻¹ ψv (ψz)⁻¹` and
   `D(Y^j)(z)[v] = ∑_{t<j} Y^t DY[v] Y^{j−1−t}` (product rule, induction on `j`). Along the field
   `DY(z)[L_H z] = (Tr H) Y − Y H Y` (`hermCoord_ibpField`, `trR_ibpField`), hence
   `D(Y^j)(z)[L_H z] = j (Tr H) Y^j − ∑_{t=1}^{j} Y^t H Y^{j+1−t}`. Growth:
   `‖G z‖ ≤ (d·d!)^j (1+‖z‖)^{dj} / det^j` (`norm_Ypow_apply_le`) and
   `‖G' z‖ ≤ C (1+‖z‖)^p / det^{j+1}` (`norm_Yinv_apply_le`, `norm_adjugate_hermCoord_le`,
   `abs_trR_le`).
2. Split both expectations (`wexp_sub`, `wexp_sum`, `wexp_const_mul`; integrability by
   `integrable_weight_mul_Ypow_apply_mul`, `integrable_weight_mul_Ypow_apply`, sums of these).
3. `ℂ`-linear extension in `H` as in `upper_ibp_tpow`. -/
theorem upper_ibp_Ypow [NeZero d] {j : ℕ} (hj : j ≤ 2) (a b : Fin d)
    (H : Matrix (Fin d) (Fin d) ℂ) :
    (j : ℂ) * H.trace * wexp (fun x => (Yinv x ^ j) a b) -
        ∑ t ∈ Finset.Icc 1 j,
          wexp (fun x => (Yinv x ^ t * H * Yinv x ^ (j + 1 - t) : Matrix (Fin d) (Fin d) ℂ) a b) =
      (cW d : ℂ) * H.trace * wexp (fun x => (Yinv x ^ j) a b) -
        (rexp d : ℂ) * wexp (fun x => (Yinv x * H).trace * (Yinv x ^ j) a b) := by
  have h1jr : 1 + j ≤ rexp d := by
    have := NeZero.pos d
    unfold rexp
    omega
  obtain ⟨A, B, hA, hB, rfl⟩ := matrix_hermitian_decomp H
  have h1 := upper_ibp_Ypow_hermitian hj a b hA
  have h2 := upper_ibp_Ypow_hermitian hj a b hB
  have hterm : ∀ t ∈ Finset.Icc 1 j,
      wexp (fun x =>
          (Yinv x ^ t * (A + Complex.I • B) * Yinv x ^ (j + 1 - t) : Matrix (Fin d) (Fin d) ℂ) a b) =
        wexp (fun x => (Yinv x ^ t * A * Yinv x ^ (j + 1 - t) : Matrix (Fin d) (Fin d) ℂ) a b) +
        Complex.I * wexp (fun x =>
          (Yinv x ^ t * B * Yinv x ^ (j + 1 - t) : Matrix (Fin d) (Fin d) ℂ) a b) := by
    intro t ht
    have hts : t + (j + 1 - t) ≤ rexp d := by
      have := (Finset.mem_Icc.1 ht).2
      omega
    have hfun : (fun x : HE d =>
          (Yinv x ^ t * (A + Complex.I • B) * Yinv x ^ (j + 1 - t) : Matrix (Fin d) (Fin d) ℂ) a b) =
        fun x => (Yinv x ^ t * A * Yinv x ^ (j + 1 - t)) a b +
          Complex.I * (Yinv x ^ t * B * Yinv x ^ (j + 1 - t)) a b := by
      funext x
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hfun, wexp_add (integrable_weight_mul_Ypow_mul_H_mul_Ypow hts A a b)
      (integrable_const_mul Complex.I (integrable_weight_mul_Ypow_mul_H_mul_Ypow hts B a b)),
      wexp_const_mul]
  have htr : wexp (fun x => (Yinv x * (A + Complex.I • B)).trace * (Yinv x ^ j) a b) =
      wexp (fun x => (Yinv x * A).trace * (Yinv x ^ j) a b) +
      Complex.I * wexp (fun x => (Yinv x * B).trace * (Yinv x ^ j) a b) := by
    have hfun : (fun x : HE d => (Yinv x * (A + Complex.I • B)).trace * (Yinv x ^ j) a b) =
        fun x => (Yinv x * A).trace * (Yinv x ^ j) a b +
          Complex.I * ((Yinv x * B).trace * (Yinv x ^ j) a b) := by
      funext x
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul]
      simp only [smul_eq_mul]
      ring
    rw [hfun, wexp_add (integrable_weight_mul_trace_Yinv_mul_H_mul_Ypow h1jr A a b)
      (integrable_const_mul Complex.I (integrable_weight_mul_trace_Yinv_mul_H_mul_Ypow h1jr B a b)),
      wexp_const_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, htr,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  linear_combination h1 + Complex.I * h2

end

end Indefinite.UB
