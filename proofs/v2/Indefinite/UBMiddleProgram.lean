import Indefinite.UBPortDecoder
import Indefinite.UBWishartIBP

/-!
# The middle program: the block identity and `L = Φ(Λ)` (`UBMiddleProgram`)

Upper-bound track, wave 3.  The middle batch `B` of the upper bound uses the port data of
`UBPortProgram` with the middle state `σ_k = E τ^{⊗k}` of `UBWishart`:
`rt = σ_N^{1/2}`, `irt = σ_N^{-1/2}`, `rt' = σ_{N-1}^{1/2}` (`middleData`, UB D9), so that the
Gram operator `G_B` and `L = G_B − 1` (`Lop`) are explicit.  This file proves the facts about `L`
that need neither Schur–Weyl duality nor the commutation `[L, ω] = 0`: `E_B L = 0` (B1), the block
identity (B7) in its two forms, the representation `L = Φ(Λ)` through the positive unital map `Φ`
(B8, reformulated, FLAG-4), and the `Ū ⊗ U^{⊗N}` invariance of `G_B` (B9b, step 1).

**Plan.**  Tier C outline, Part 5.5, row `UBMiddleProgram` ("`σ_N = E τ^{⊗N}` as
entrywise integrals (FLAG-3)"; imports `UBPortDecoder`, `UBWishartIBP`).  Source plan
upper-bound outline, §5.2, module 16 (`middleData`, `Lop`, `block_identity`, `block_eq_wexp`,
`Phi`, `Phi_mono`, `Phi_one`, `trace_omega_Phi`, `Lop_eq_Phi`, `gram_invariant`), with §2.6
(B1, B7, B8 reformulated, B9b step 1) and FLAG-3, FLAG-4 of §2.14.

**Paper.**  Appendix `app:ports` (`sections/decoder.tex`), subsection "Preparing the middle
ports" (`sec:ub-ports`): `L = G_B − I` and `E_B L = 0` by eq. `upper-port`; after multiplying `L`
on both sides by `σ_N^{1/2}`, its `i,j` block on the target, times `N`, is
`∑_s (E_ij)_s ⊗ σ_{N−1,ŝ} − N δ_ij σ_N`, the average derivative of `F(τ) = τ^{⊗N}` in
eq. `upper-ibp` for `H = E_ij`; restoring the inverse factors gives the representation
`L = E[C_τ† ((cI − rYᵀ)/N ⊗ I) C_τ]`; and `G_B` has the `Ū ⊗ U^{⊗N}` symmetry.

## Conventions

* `N = N' + 1` ports; `σ_k = sigmaW d k` (entrywise expectations, FLAG-3); `c = cW d`,
  `r = rexp d`, `τ = tau z` and `Y = Yinv z` for `z ∈ posCone d`.
* `wexpM F` is the entrywise expectation of a family of matrices and `WIntegrable F` its entrywise
  integrability (`w · F_ab` integrable for all `a, b`).  `sigmaW d k = wexpM (τ^{⊗k})` by `rfl`.
* The square roots come from the functional calculus of `TCFunCalc`, as `sqrtGram` in
  `UBPortDecoderA`: `rt = cfc Real.sqrt σ_N`, `irt = cfc TC.invSqrtFn σ_N`,
  `rt' = cfc Real.sqrt σ_{N'}`.  The plan names QIT `psdSqrt` / `psdInvSqrt`; the matrices are the
  same, and `cfc_sqrt_mul_self`, `cfc_invSqrtFn_mul_sqrt_of_posDef`,
  `cfc_sqrt_mul_invSqrtFn_of_posDef`, `cfc_invSqrtFn_mul_mul_of_posDef` give the fields.
* `targetBlock i j M x y = M (i, x) (j, y)` is the plan's `blk i j`.  The paper's
  `(E_ij)_s ⊗ σ_{N−1,ŝ}` is `slotKron s (Matrix.single i j 1) (sigmaW d N')` (`UBProdOp`), and
  `δ_ij` is written `if i = j then 1 else 0`.
* `σ^{±1/2} = 1 ⊗ σ_N^{±1/2}` and `ω = 1 ⊗ σ_N` act on `target × ℐ`, target first, as in
  `PortData.gram`.
* `middleLam d N' z = Λ_τ = ((N' : ℝ) + 1)⁻¹ • (c • 1 − r • Yᵀ)`, with a real scalar so that
  `UBMoments` removes it with `cfc_comp_smul` (consumer note of `UBInverseMoments`).
* `Phi d N' K = σ^{-1/2} E[K_τ ⊗ τ^{⊗N}] σ^{-1/2}` (FLAG-4).  The paper's
  `C_τ = 1 ⊗ (τ^{⊗N})^{1/2} σ_N^{−1/2}` gives the same map; no square root of `τ^{⊗N}` and no
  Kadison–Schwarz step is needed.
* `Ū = U.map star`.  `gram_invariant` and `Lop_invariant` are the plan's form
  `(Ū ⊗ U^{⊗N}) G (Ū ⊗ U^{⊗N})† = G`.  The primed forms are the same statements for `Ū`, in the
  shape `(U ⊗ Ū^{⊗N}) K (…)† = K` of `UBSchur.ptExp_scalar_of_tpow`.

## Edge cases

* Everything built from `middleData` assumes `[NeZero d]`: for `d = 0`, `Tr σ_N = 0 ≠ 1`, so no
  `PortData` exists.  `wexpM`, `WIntegrable`, `targetBlock`, `middleLam`, `omegaSlot_conj` need
  no hypothesis on `d`.
* `N' = 0` (one port) is allowed: `σ_0 = 1` (`sigmaW_zero`), so `rt' = 1`.
* Linearity, trace and positivity of `wexpM` and `Phi` assume `WIntegrable`: with the Bochner
  convention a non-integrable entry has expectation `0`, and a family of positive semidefinite
  matrices with non-integrable diagonal entries can have a non-positive expectation.
  `wexpM_smul`, `wexpM_conjTranspose`, `wexpM_isHermitian`, `Phi_smul`, `Phi_congr`,
  `Phi_const`, `Phi_isHermitian` need no integrability.
* Only the values on the cone matter (`wexpM_congr`, `Phi_congr`); pointwise hypotheses on `K z`
  are required for `z ∈ posCone d` only.

## Contents

* Entrywise expectations: `WIntegrable` (closure lemmas, `wIntegrable_tpow_tau`,
  `WIntegrable.kronecker_tpow_tau`), `wexpM` with `sigmaW_eq_wexpM`, `wexpM_congr`,
  `wexpM_const`, `wexpM_add`, `wexpM_sub`, `wexpM_smul`, `wexpM_sum`, `kronecker_wexpM`,
  `slotKron_wexpM`, `mul_wexpM`, `wexpM_mul`, `commute_wexpM`, `wexpM_conjTranspose`,
  `wexpM_isHermitian`, `trace_wexpM`, `wexpM_posSemidef`, `wexpM_mono`.
* Target blocks: `targetBlock` with `targetBlock_ext`, linearity, `targetBlock_kronecker`,
  `targetBlock_omegaSlot`, `targetBlock_wexpM`, `targetBlock_mul_one_kronecker`,
  `targetBlock_one_kronecker_mul`, `commute_one_kronecker_of_targetBlock`.
* The middle data `middleData` (D9) and `Lop` with `Lop_isHermitian` and `expect_Lop` (B1).
* **B7**: `rt_Lop_rt` (B7.1), `block_identity`, `block_eq_wexp` (B7.2–3).
* **B8**: `middleLam` (`Λ_τ`), `rt_Lop_rt_eq_wexpM`, `Phi` with `Phi_add`, `Phi_sub`,
  `Phi_smul`, `Phi_congr`, `Phi_const`, `Phi_one`, `Phi_isHermitian`, `Phi_posSemidef`,
  `Phi_mono`, `trace_omega_Phi`, and `Lop_eq_Phi`.
* **B9b.1**: `omegaSlot_conj`, `gram_invariant`, `Lop_invariant`, the primed forms,
  `cfc_Lop_invariant'` and `middleData_sigma_commute_tpow`.

## Consumers

`UBTensorCommute` (B9a, `Lop_commute_omega`: `rt_Lop_rt`, `targetBlock_omegaSlot`,
`commute_one_kronecker_of_targetBlock`, `slotKron_wexpM`, `commute_wexpM`), and through it
`UBMoments` (`Lop_eq_Phi`, `Phi_mono`, `Phi_const`, `trace_omega_Phi`, `wIntegrable_middleLam`,
`cfc_Lop_invariant'`, `middleData_sigma_commute_tpow`, `expect_Lop`) and `UBCentered` (`Lop`).
-/

open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Indefinite.UB

noncomputable section

namespace UBMiddleProgramAux

/-- Integrability of `w · F` survives multiplying `F` by a constant. -/
theorem integrable_const_mul {d : ℕ} (c : ℂ) {F : HE d → ℂ}
    (h : Integrable (fun x => weight x • F x)) :
    Integrable (fun x => weight x • (c * F x)) :=
  (h.const_mul c).congr (Filter.Eventually.of_forall fun x => mul_smul_comm (weight x) c (F x))

/-- Linearity of `wexp` on a finite linear combination of `w`-integrable functions. -/
theorem wexp_sum_const_mul {d : ℕ} {ι : Type*} [Fintype ι] (c : ι → ℂ) (F : ι → HE d → ℂ)
    (hF : ∀ i, Integrable (fun x => weight x • F i x)) :
    wexp (fun x => ∑ i, c i * F i x) = ∑ i, c i * wexp (F i) := by
  rw [wexp_sum (F := fun i x => c i * F i x) Finset.univ
    (fun i _ => integrable_const_mul (c i) (hF i))]
  exact Finset.sum_congr rfl fun i _ => wexp_const_mul (c i) (F i)

end UBMiddleProgramAux

/-! ### Entrywise expectations of matrix families (FLAG-3) -/

section WexpM

variable {d : ℕ} {l m n : Type*}

/-- Entrywise weighted integrability of a family of matrices: `w · F_{ab}` is integrable for every
entry (W3).  It is the hypothesis of the linearity, trace and positivity lemmas below: with the
Bochner convention a non-integrable entry has expectation `0`. -/
def WIntegrable (F : HE d → Matrix m n ℂ) : Prop :=
  ∀ a b, Integrable fun z : HE d => weight z • F z a b

/-- **FLAG-3.** The entrywise expectation of a family of matrices, `(E F)_{ab} = E[F_{ab}]`. -/
def wexpM (F : HE d → Matrix m n ℂ) : Matrix m n ℂ :=
  Matrix.of fun a b => wexp fun z => F z a b

@[simp] theorem wexpM_apply (F : HE d → Matrix m n ℂ) (a : m) (b : n) :
    wexpM F a b = wexp fun z => F z a b :=
  rfl

/-- `σ_k = E τ^{⊗k}` (W3, `sigmaW_apply_tpow`). -/
theorem sigmaW_eq_wexpM (d k : ℕ) : sigmaW d k = wexpM fun z : HE d => tpow k (tau z) :=
  rfl

theorem WIntegrable.add {F G : HE d → Matrix m n ℂ} (hF : WIntegrable F) (hG : WIntegrable G) :
    WIntegrable fun z => F z + G z := fun a b => by
  simpa only [Matrix.add_apply, smul_add] using (hF a b).fun_add (hG a b)

theorem WIntegrable.sub {F G : HE d → Matrix m n ℂ} (hF : WIntegrable F) (hG : WIntegrable G) :
    WIntegrable fun z => F z - G z := fun a b => by
  simpa only [Matrix.sub_apply, smul_sub] using (hF a b).sub' (hG a b)

theorem WIntegrable.const_smul {F : HE d → Matrix m n ℂ} (hF : WIntegrable F) (c : ℂ) :
    WIntegrable fun z => c • F z := fun a b =>
  ((hF a b).const_mul c).congr
    (Filter.Eventually.of_forall fun z => mul_smul_comm (weight z) c (F z a b))

/-- A constant family is integrable (the weight is integrable, `integrable_weight`). -/
theorem WIntegrable.const (A : Matrix m n ℂ) : WIntegrable fun _ : HE d => A := fun a b =>
  (integrable_weight d).smul_const (A a b)

theorem WIntegrable.sum {ι : Type*} (s : Finset ι) {F : ι → HE d → Matrix m n ℂ}
    (hF : ∀ i ∈ s, WIntegrable (F i)) : WIntegrable fun z => ∑ i ∈ s, F i z := fun a b => by
  simpa only [Matrix.sum_apply, Finset.smul_sum] using
    integrable_finsetSum s fun i hi => hF i hi a b

/-- A constant left Kronecker factor keeps integrability (each entry is a constant multiple). -/
theorem WIntegrable.kronecker_left {l' m' : Type*} (K : Matrix l l' ℂ)
    {F : HE d → Matrix m m' ℂ} (hF : WIntegrable F) : WIntegrable fun z => K ⊗ₖ F z := by
  rintro ⟨a, x⟩ ⟨b, y⟩
  exact ((hF x y).const_mul (K a b)).congr
    (Filter.Eventually.of_forall fun z => mul_smul_comm (weight z) (K a b) (F z x y))

/-- A constant factor on slot `s` keeps integrability. -/
theorem WIntegrable.slotKron_left {k : ℕ} {α β : Type*} (s : Fin (k + 1)) (K : Matrix α β ℂ)
    {F : HE d → Matrix (Fin k → α) (Fin k → β) ℂ} (hF : WIntegrable F) :
    WIntegrable fun z => slotKron s K (F z) := fun x y =>
  ((hF (s.removeNth x) (s.removeNth y)).const_mul (K (x s) (y s))).congr
    (Filter.Eventually.of_forall fun z =>
      mul_smul_comm (weight z) (K (x s) (y s)) (F z (s.removeNth x) (s.removeNth y)))

/-- `τ^{⊗k}` is entrywise integrable (`integrable_weight_mul_tpow`). -/
theorem wIntegrable_tpow_tau (k : ℕ) : WIntegrable fun z : HE d => tpow k (tau z) :=
  fun x y => integrable_weight_mul_tpow x y

/-- `K_τ ⊗ τ^{⊗k}` is entrywise integrable when `K` is: on the cone `|(τ^{⊗k})_{xy}| ≤ 1`
(`norm_tpow_tau_apply_le`) and `τ` is continuous (`continuousOn_tau`), and the weight vanishes
off the cone (`weight_of_notMem`).

Proof sketch.  For an entry `((a, x), (b, y))` write
`w · (K_ab · T_xy) = (w · K_ab) · 1_cone T_xy` with `T = τ^{⊗k}` (both sides vanish off the cone).
The second factor is a.e.-strongly measurable (`ContinuousOn.aestronglyMeasurable` with
`measurableSet_posCone`, then `indicator`) and bounded by `1`, so `Integrable.mul_bdd` (or
`Integrable.bdd_mul`) applies to `hK a b`. -/
theorem WIntegrable.kronecker_tpow_tau {K : HE d → Matrix (Fin d) (Fin d) ℂ}
    (hK : WIntegrable K) (k : ℕ) : WIntegrable fun z => K z ⊗ₖ tpow k (tau z) := by
  rintro ⟨a, x⟩ ⟨b, y⟩
  have hc : ContinuousOn (fun z : HE d => tpow k (tau z) x y) (posCone d) := by
    show ContinuousOn (fun z : HE d => ∏ s, tau z (x s) (y s)) (posCone d)
    exact continuousOn_finsetProd Finset.univ fun s _ =>
      (continuous_id.matrix_elem (x s) (y s)).comp_continuousOn (continuousOn_tau d)
  have hind : AEStronglyMeasurable
      ((posCone d).indicator fun z : HE d => tpow k (tau z) x y) volume :=
    (aestronglyMeasurable_indicator_iff (measurableSet_posCone d)).2
      (hc.aestronglyMeasurable (measurableSet_posCone d))
  have hprod : Integrable fun z : HE d =>
      (weight z • K z a b) * (posCone d).indicator (fun z : HE d => tpow k (tau z) x y) z := by
    refine Integrable.mono' (hK a b).norm ((hK a b).aestronglyMeasurable.mul hind)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul]
    have h1 : ‖(posCone d).indicator (fun z : HE d => tpow k (tau z) x y) z‖ ≤ 1 := by
      by_cases hz : z ∈ posCone d
      · rw [Set.indicator_of_mem hz]
        exact norm_tpow_tau_apply_le hz x y
      · rw [Set.indicator_of_notMem hz, norm_zero]
        exact zero_le_one
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  refine hprod.congr (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [kronecker_apply]
  by_cases hz : z ∈ posCone d
  · rw [Set.indicator_of_mem hz, smul_mul_assoc]
  · rw [Set.indicator_of_notMem hz, weight_of_notMem hz, zero_smul, zero_smul, zero_mul]

/-- Only the values on the cone matter (`wexp_congr`). -/
theorem wexpM_congr {F G : HE d → Matrix m n ℂ} (h : ∀ z ∈ posCone d, F z = G z) :
    wexpM F = wexpM G := by
  ext a b
  rw [wexpM_apply, wexpM_apply]
  exact wexp_congr fun z hz => congrArg (fun A : Matrix m n ℂ => A a b) (h z hz)

theorem wexpM_const (A : Matrix m n ℂ) : wexpM (fun _ : HE d => A) = A := by
  ext a b
  rw [wexpM_apply]
  exact wexp_const (A a b)

theorem wexpM_add {F G : HE d → Matrix m n ℂ} (hF : WIntegrable F) (hG : WIntegrable G) :
    wexpM (fun z => F z + G z) = wexpM F + wexpM G := by
  ext a b
  simp only [wexpM_apply, Matrix.add_apply]
  exact wexp_add (hF a b) (hG a b)

theorem wexpM_sub {F G : HE d → Matrix m n ℂ} (hF : WIntegrable F) (hG : WIntegrable G) :
    wexpM (fun z => F z - G z) = wexpM F - wexpM G := by
  ext a b
  simp only [wexpM_apply, Matrix.sub_apply]
  exact wexp_sub (hF a b) (hG a b)

/-- Scalars come out without any integrability (`wexp_const_mul`). -/
theorem wexpM_smul (c : ℂ) (F : HE d → Matrix m n ℂ) :
    wexpM (fun z => c • F z) = c • wexpM F := by
  ext a b
  simp only [wexpM_apply, Matrix.smul_apply, smul_eq_mul]
  exact wexp_const_mul c _

theorem wexpM_sum {ι : Type*} (s : Finset ι) {F : ι → HE d → Matrix m n ℂ}
    (hF : ∀ i ∈ s, WIntegrable (F i)) :
    wexpM (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, wexpM (F i) := by
  ext a b
  simp only [wexpM_apply, Matrix.sum_apply]
  exact wexp_sum s fun i hi => hF i hi a b

/-- A constant left Kronecker factor comes out (each entry is a constant multiple;
`wexp_const_mul`, no integrability). -/
theorem kronecker_wexpM {l' m' : Type*} (K : Matrix l l' ℂ) (F : HE d → Matrix m m' ℂ) :
    K ⊗ₖ wexpM F = wexpM fun z => K ⊗ₖ F z := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [kronecker_apply, wexpM_apply]
  exact (wexp_const_mul (K a b) _).symm

/-- A constant factor on slot `s` comes out: `(K)_s ⊗ (E F)_ŝ = E[(K)_s ⊗ F_ŝ]` (no
integrability).  With `sigmaW_eq_wexpM`: `∑_s (E_ij)_s ⊗ σ_{N−1,ŝ} = E[∑_s (E_ij)_s ⊗ τ^{⊗(N−1)}_ŝ]`
(`wexpM_sum`, `WIntegrable.slotKron_left`, `wIntegrable_tpow_tau`), as used in B9a step 4. -/
theorem slotKron_wexpM {k : ℕ} {α β : Type*} (s : Fin (k + 1)) (K : Matrix α β ℂ)
    (F : HE d → Matrix (Fin k → α) (Fin k → β) ℂ) :
    slotKron s K (wexpM F) = wexpM fun z => slotKron s K (F z) := by
  ext x y
  simp only [slotKron_apply, wexpM_apply]
  exact (wexp_const_mul _ _).symm

/-- `A E[F] = E[A F]`: entrywise `∑_c A_ac E[F_cb] = E[∑_c A_ac F_cb]`
(`UBMiddleProgramAux.wexp_sum_const_mul`). -/
theorem mul_wexpM [Fintype m] (A : Matrix l m ℂ) {F : HE d → Matrix m n ℂ}
    (hF : WIntegrable F) : A * wexpM F = wexpM fun z => A * F z := by
  ext a b
  simp only [Matrix.mul_apply, wexpM_apply]
  exact (UBMiddleProgramAux.wexp_sum_const_mul (fun c => A a c) (fun c z => F z c b)
    fun c => hF c b).symm

/-- `E[F] B = E[F B]` (as `mul_wexpM`). -/
theorem wexpM_mul [Fintype m] {F : HE d → Matrix l m ℂ} (hF : WIntegrable F)
    (B : Matrix m n ℂ) : wexpM F * B = wexpM fun z => F z * B := by
  ext a b
  simp only [Matrix.mul_apply, wexpM_apply]
  have h := UBMiddleProgramAux.wexp_sum_const_mul (fun c => B c b) (fun c z => F z a c)
    fun c => hF a c
  simp only [mul_comm (B _ b)] at h
  exact h.symm

/-- A matrix that commutes with `F z` for every `z` in the cone commutes with `E[F]`
(B9a step 4: "take `E` over `τ`"). -/
theorem commute_wexpM [Fintype n] {A : Matrix n n ℂ} {F : HE d → Matrix n n ℂ}
    (hF : WIntegrable F) (h : ∀ z ∈ posCone d, Commute A (F z)) : Commute A (wexpM F) := by
  show A * wexpM F = wexpM F * A
  rw [mul_wexpM A hF, wexpM_mul hF A]
  exact wexpM_congr fun z hz => (h z hz).eq

/-- `(E F)ᴴ = E[Fᴴ]` (`star_wexp`, no integrability). -/
theorem wexpM_conjTranspose (F : HE d → Matrix m n ℂ) :
    (wexpM F)ᴴ = wexpM fun z => (F z)ᴴ := by
  ext a b
  simp only [conjTranspose_apply, wexpM_apply]
  exact star_wexp _

/-- A family that is Hermitian on the cone has a Hermitian expectation (no integrability). -/
theorem wexpM_isHermitian {F : HE d → Matrix n n ℂ}
    (h : ∀ z ∈ posCone d, (F z).IsHermitian) : (wexpM F).IsHermitian := by
  show (wexpM F)ᴴ = wexpM F
  rw [wexpM_conjTranspose]
  exact wexpM_congr fun z hz => (h z hz).eq

/-- `Tr E[F] = E[Tr F]` (`wexp_sum` over the diagonal). -/
theorem trace_wexpM [Fintype n] {F : HE d → Matrix n n ℂ} (hF : WIntegrable F) :
    (wexpM F).trace = wexp fun z => (F z).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, wexpM_apply]
  exact (wexp_sum Finset.univ fun a _ => hF a a).symm

/-- **Positivity of the expectation.**  An integrable family that is positive semidefinite on the
cone has a positive semidefinite expectation.

Proof sketch.  Hermitian by `wexpM_isHermitian`.  For a vector `v`,
`v† E[F] v = ∑_{a,b} (v̄_a v_b) E[F_ab] = E[v† F v]` (`dotProduct`, `mulVec`, `Finset.mul_sum`,
`wexp_const_mul`, `wexp_sum` with `hF`), and `E[v† F v] ≥ 0` by `wexp_nonneg`, since
`v† F(z) v ≥ 0` on the cone (`Matrix.PosSemidef.dotProduct_mulVec_nonneg`); conclude with
`Matrix.posSemidef_iff_dotProduct_mulVec`. -/
theorem wexpM_posSemidef [Fintype n] {F : HE d → Matrix n n ℂ} (hF : WIntegrable F)
    (h : ∀ z ∈ posCone d, (F z).PosSemidef) : (wexpM F).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (wexpM_isHermitian fun z hz => (h z hz).isHermitian) fun v => ?_
  have hquad : ∀ M : Matrix n n ℂ,
      star v ⬝ᵥ (M *ᵥ v) = ∑ p : n × n, (star (v p.1) * v p.2) * M p.1 p.2 := by
    intro M
    simp only [Fintype.sum_prod_type, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hE : star v ⬝ᵥ (wexpM F *ᵥ v) = wexp fun z => star v ⬝ᵥ (F z *ᵥ v) := by
    have h1 := UBMiddleProgramAux.wexp_sum_const_mul
      (fun p : n × n => star (v p.1) * v p.2)
      (fun p z => F z p.1 p.2) (fun p => hF p.1 p.2)
    simp only [hquad]
    exact h1.symm
  rw [hE]
  exact wexp_nonneg fun z hz => (h z hz).dotProduct_mulVec_nonneg v

/-- Monotonicity of the expectation in the Loewner order. -/
theorem wexpM_mono [Fintype n] {F G : HE d → Matrix n n ℂ} (hF : WIntegrable F)
    (hG : WIntegrable G) (h : ∀ z ∈ posCone d, F z ≤ G z) : wexpM F ≤ wexpM G := by
  rw [Matrix.le_iff, ← wexpM_sub hG hF]
  exact wexpM_posSemidef (hG.sub hF) fun z hz => Matrix.le_iff.1 (h z hz)

end WexpM

/-! ### Target blocks -/

section TargetBlock

variable {α ι ι' : Type*}

/-- The `(i, j)` target block of an operator on `target × ℐ` (the plan's `blk i j`):
`targetBlock i j M x y = M (i, x) (j, y)`. -/
def targetBlock (i j : α) (M : Matrix (α × ι) (α × ι') ℂ) : Matrix ι ι' ℂ :=
  Matrix.of fun x y => M (i, x) (j, y)

@[simp] theorem targetBlock_apply (i j : α) (M : Matrix (α × ι) (α × ι') ℂ) (x : ι) (y : ι') :
    targetBlock i j M x y = M (i, x) (j, y) :=
  rfl

/-- An operator on `target × ℐ` is determined by its target blocks. -/
theorem targetBlock_ext {M M' : Matrix (α × ι) (α × ι') ℂ}
    (h : ∀ i j, targetBlock i j M = targetBlock i j M') : M = M' := by
  ext ⟨i, x⟩ ⟨j, y⟩
  exact congrArg (fun A : Matrix ι ι' ℂ => A x y) (h i j)

theorem targetBlock_add (i j : α) (M M' : Matrix (α × ι) (α × ι') ℂ) :
    targetBlock i j (M + M') = targetBlock i j M + targetBlock i j M' := by
  ext x y
  simp only [targetBlock_apply, Matrix.add_apply]

theorem targetBlock_sub (i j : α) (M M' : Matrix (α × ι) (α × ι') ℂ) :
    targetBlock i j (M - M') = targetBlock i j M - targetBlock i j M' := by
  ext x y
  simp only [targetBlock_apply, Matrix.sub_apply]

theorem targetBlock_smul (c : ℂ) (i j : α) (M : Matrix (α × ι) (α × ι') ℂ) :
    targetBlock i j (c • M) = c • targetBlock i j M := by
  ext x y
  simp only [targetBlock_apply, Matrix.smul_apply]

theorem targetBlock_sum {κ : Type*} (s : Finset κ) (i j : α)
    (M : κ → Matrix (α × ι) (α × ι') ℂ) :
    targetBlock i j (∑ t ∈ s, M t) = ∑ t ∈ s, targetBlock i j (M t) := by
  ext x y
  simp only [targetBlock_apply, Matrix.sum_apply]

/-- `(K ⊗ M)_{ij} = K_ij M`. -/
theorem targetBlock_kronecker (i j : α) (K : Matrix α α ℂ) (M : Matrix ι ι' ℂ) :
    targetBlock i j (K ⊗ₖ M) = K i j • M := by
  ext x y
  simp only [targetBlock_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul]

/-- **UB B7.1, the blocks of `|Ω⟩⟨Ω|`.**  The `(i, j)` target block of
`|Ω⟩⟨Ω|_{𝒯ℐ_s} ⊗ M_ŝ` is `(E_ij)_s ⊗ M_ŝ`. -/
theorem targetBlock_omegaSlot {d k' : ℕ} (i j : Fin d) (s : Fin (k' + 1))
    (M : Matrix (Fin k' → Fin d) (Fin k' → Fin d) ℂ) :
    targetBlock i j (omegaSlot s M) = slotKron s (Matrix.single i j 1) M := by
  ext x y
  simp only [targetBlock_apply, omegaSlot_apply, slotKron_apply, Matrix.single_apply, ite_mul,
    one_mul, zero_mul]

theorem targetBlock_wexpM {d : ℕ} (i j : α) (F : HE d → Matrix (α × ι) (α × ι') ℂ) :
    targetBlock i j (wexpM F) = wexpM fun z => targetBlock i j (F z) := by
  ext x y
  simp only [targetBlock_apply, wexpM_apply]

/-- `(M (1 ⊗ S))_{ij} = M_ij S`.

Proof sketch.  Entrywise: `Matrix.mul_apply`, `Fintype.sum_prod_type`, `kronecker_apply`,
`Matrix.one_apply`, and `Finset.sum_ite_eq'` on the target index. -/
theorem targetBlock_mul_one_kronecker [Fintype α] [DecidableEq α] [Fintype ι'] (i j : α)
    (M : Matrix (α × ι) (α × ι') ℂ) (S : Matrix ι' ι' ℂ) :
    targetBlock i j (M * ((1 : Matrix α α ℂ) ⊗ₖ S)) = targetBlock i j M * S := by
  ext x y
  rw [targetBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single j]
  · simp only [kronecker_apply, Matrix.one_apply_eq, one_mul, Matrix.mul_apply, targetBlock_apply]
  · intro a ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [kronecker_apply, Matrix.one_apply_ne ha, zero_mul, mul_zero]

/-- `((1 ⊗ S) M)_{ij} = S M_ij` (as `targetBlock_mul_one_kronecker`). -/
theorem targetBlock_one_kronecker_mul [Fintype α] [DecidableEq α] [Fintype ι] (i j : α)
    (S : Matrix ι ι ℂ) (M : Matrix (α × ι) (α × ι') ℂ) :
    targetBlock i j (((1 : Matrix α α ℂ) ⊗ₖ S) * M) = S * targetBlock i j M := by
  ext x y
  rw [targetBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single i]
  · simp only [kronecker_apply, Matrix.one_apply_eq, one_mul, Matrix.mul_apply, targetBlock_apply]
  · intro a ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [kronecker_apply, Matrix.one_apply_ne (Ne.symm ha), zero_mul, zero_mul]

/-- An operator commutes with `1 ⊗ S` as soon as every target block commutes with `S`
(B9a step 5). -/
theorem commute_one_kronecker_of_targetBlock [Fintype α] [DecidableEq α] [Fintype ι]
    {M : Matrix (α × ι) (α × ι) ℂ} {S : Matrix ι ι ℂ}
    (h : ∀ i j, Commute (targetBlock i j M) S) : Commute M ((1 : Matrix α α ℂ) ⊗ₖ S) := by
  show M * ((1 : Matrix α α ℂ) ⊗ₖ S) = ((1 : Matrix α α ℂ) ⊗ₖ S) * M
  refine targetBlock_ext fun i j => ?_
  rw [targetBlock_mul_one_kronecker, targetBlock_one_kronecker_mul]
  exact (h i j).eq

end TargetBlock

/-! ### The middle data and `L = G_B − 1` (UB D9, B1) -/

/-- **UB D9, the middle data.**  The port data of the middle program `B` with `N = N' + 1` ports:
`rt = σ_N^{1/2}`, `irt = σ_N^{-1/2}`, `rt' = σ_{N'}^{1/2}` for the middle states
`σ_k = sigmaW d k` (positive definite, `sigmaW_posDef`, of trace one, `trace_sigmaW`), with the
square roots of the `TCFunCalc` functional calculus.  `[NeZero d]` is needed for `Tr σ_k = 1`. -/
def middleData (d N' : ℕ) [NeZero d] : PortData d N' where
  rt := cfc Real.sqrt (sigmaW d (N' + 1))
  irt := cfc TC.invSqrtFn (sigmaW d (N' + 1))
  rt' := cfc Real.sqrt (sigmaW d N')
  rt_herm := TC.cfc_isHermitian _ _
  irt_herm := TC.cfc_isHermitian _ _
  rt'_herm := TC.cfc_isHermitian _ _
  irt_rt := TC.cfc_invSqrtFn_mul_sqrt_of_posDef (sigmaW_posDef d (N' + 1))
  rt_irt := TC.cfc_sqrt_mul_invSqrtFn_of_posDef (sigmaW_posDef d (N' + 1))
  tr := by
    rw [TC.cfc_sqrt_mul_self (sigmaW_posDef d (N' + 1)).posSemidef]
    exact trace_sigmaW d (N' + 1)
  tr' := by
    rw [TC.cfc_sqrt_mul_self (sigmaW_posDef d N').posSemidef]
    exact trace_sigmaW d N'

/-- **UB §2.6.**  `L = G_B − 1`, the deviation of the middle Gram operator from the identity, on the
target and the `N` retained halves. -/
def Lop (d N' : ℕ) [NeZero d] :
    Matrix (Fin d × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ :=
  (middleData d N').gram - 1

section MiddleData

variable {d N' : ℕ} [NeZero d]

theorem middleData_rt : (middleData d N').rt = cfc Real.sqrt (sigmaW d (N' + 1)) :=
  rfl

theorem middleData_irt : (middleData d N').irt = cfc TC.invSqrtFn (sigmaW d (N' + 1)) :=
  rfl

theorem middleData_rt' : (middleData d N').rt' = cfc Real.sqrt (sigmaW d N') :=
  rfl

theorem middleData_rt_mul_rt :
    (middleData d N').rt * (middleData d N').rt = sigmaW d (N' + 1) :=
  TC.cfc_sqrt_mul_self (sigmaW_posDef d (N' + 1)).posSemidef

/-- The state of the retained halves of `B` is `σ_N`. -/
theorem middleData_sigma : (middleData d N').sigma = sigmaW d (N' + 1) :=
  middleData_rt_mul_rt

/-- The state of the unused retained halves after a retrieval is `σ_{N−1}`. -/
theorem middleData_sigma' : (middleData d N').sigma' = sigmaW d N' :=
  TC.cfc_sqrt_mul_self (sigmaW_posDef d N').posSemidef

/-- `σ_N^{-1/2}` commutes with `U^{⊗N}` for every unitary `U` (W4.5 and `TC.commute_cfc`). -/
theorem middleData_irt_commute_tpow {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) :
    Commute (middleData d N').irt (tpow (N' + 1) U) :=
  (TC.commute_cfc (sigmaW_commute_tpow (N' + 1) hU).symm TC.invSqrtFn).symm

/-- `σ_N` commutes with `U^{⊗N}` for every unitary `U` (W4.5), in the form of the hypothesis `hσ`
of `UBSchur.ptExp_scalar_of_tpow` (`P.expect = ptExp P.sigma` by `rfl`). -/
theorem middleData_sigma_commute_tpow {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) :
    Commute (middleData d N').sigma (tpow (N' + 1) U) := by
  rw [middleData_sigma]
  exact sigmaW_commute_tpow (N' + 1) hU

theorem Lop_isHermitian : (Lop d N').IsHermitian :=
  (middleData d N').gram_isHermitian.sub isHermitian_one

/-- **UB B1.**  `E_B L = E_B G_B − 1 = 0` (A1', `PortData.expect_gram`). -/
theorem expect_Lop : (middleData d N').expect (Lop d N') = 0 := by
  rw [Lop, PortData.expect_sub, PortData.expect_gram, PortData.expect_one, sub_self]

/-- **UB B7.1.**  `σ^{1/2} L σ^{1/2} = N⁻¹ ∑_s |Ω⟩⟨Ω|_{𝒯ℐ_s} ⊗ σ_{N−1,ŝ} − 1 ⊗ σ_N`
(`PortData.rt_gram_rt`, `σ^{1/2} σ^{1/2} = σ_N`). -/
theorem rt_Lop_rt :
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').rt) * Lop d N' *
        ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').rt) =
      ((N' : ℂ) + 1)⁻¹ • ∑ s, omegaSlot s (sigmaW d N') -
        (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sigmaW d (N' + 1) := by
  rw [Lop, Matrix.mul_sub, Matrix.sub_mul, PortData.rt_gram_rt, Matrix.mul_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, middleData_sigma', middleData_rt_mul_rt]

end MiddleData

namespace UBMiddleProgramAux

/-- `Tr E_ij = δ_ij`. -/
theorem trace_single_one {d : ℕ} (i j : Fin d) :
    (Matrix.single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Matrix.trace_single_eq_same _ _
  · exact Matrix.trace_single_eq_of_ne _ _ _ h

/-- `Tr(A E_ij) = A_ji`. -/
theorem trace_mul_single_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    (A * Matrix.single i j (1 : ℂ)).trace = A j i := by
  rw [Matrix.trace_mul_comm, Matrix.trace_single_mul, one_smul]

theorem sub_kronecker {l m n p : Type*} (A B : Matrix l m ℂ) (C : Matrix n p ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [kronecker_apply, Matrix.sub_apply, sub_mul]

end UBMiddleProgramAux

/-! ### B7: the block identity -/

section BlockIdentity

variable {d N' : ℕ} [NeZero d]

/-- **UB B7 (block identity), paper form.**  `N` times the `(i, j)` target block of
`σ^{1/2} L σ^{1/2}` is `∑_s (E_ij)_s ⊗ σ_{N−1,ŝ} − N δ_ij σ_N` (`rt_Lop_rt`,
`targetBlock_omegaSlot`, `targetBlock_kronecker`, `N · N⁻¹ = 1`). -/
theorem block_identity (i j : Fin d) :
    ((N' + 1 : ℕ) : ℂ) • targetBlock i j
        (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').rt) * Lop d N' *
          ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').rt)) =
      ∑ s : Fin (N' + 1), slotKron s (Matrix.single i j 1) (sigmaW d N') -
        (((N' + 1 : ℕ) : ℂ) * (if i = j then 1 else 0)) • sigmaW d (N' + 1) := by
  have hN : ((N' + 1 : ℕ) : ℂ) * ((N' : ℂ) + 1)⁻¹ = 1 := by
    rw [Nat.cast_add_one]
    exact mul_inv_cancel₀ (Nat.cast_add_one_ne_zero N')
  rw [rt_Lop_rt, targetBlock_sub, targetBlock_smul, targetBlock_sum, targetBlock_kronecker]
  simp only [smul_sub, smul_smul, hN, one_smul, Matrix.one_apply, targetBlock_omegaSlot]

/-- **UB B7.2–3 (block identity), expectation form.**  With eq. `upper-ibp` for
`F = τ^{⊗N}` and `H = E_ij` (`upper_ibp_tpow`; `Tr E_ij = δ_ij`, `Tr(Y E_ij) = Y_ji`):
`N (σ^{1/2} L σ^{1/2})_{ij} = E[(c δ_ij − r Y_ji) τ^{⊗N}]`, entrywise. -/
theorem block_eq_wexp (i j : Fin d) :
    ((N' + 1 : ℕ) : ℂ) • targetBlock i j
        (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').rt) * Lop d N' *
          ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').rt)) =
      Matrix.of fun x y => wexp fun z : HE d =>
        ((cW d : ℂ) * (if i = j then 1 else 0) - (rexp d : ℂ) * Yinv z j i) *
          tpow (N' + 1) (tau z) x y := by
  rw [block_identity, ← UBMiddleProgramAux.trace_single_one i j, upper_ibp_tpow]
  simp only [UBMiddleProgramAux.trace_mul_single_one]

end BlockIdentity

/-! ### B8 reformulated: `Λ_τ` and the positive unital map `Φ` (FLAG-4) -/

/-- **UB B8.**  `Λ_τ = (c·1 − r·Yᵀ)/N` at the point `z` of the cone (`Y = Yinv z`), with the real
scalar `N⁻¹ = ((N' : ℝ) + 1)⁻¹`. -/
def middleLam (d N' : ℕ) (z : HE d) : Matrix (Fin d) (Fin d) ℂ :=
  ((N' : ℝ) + 1)⁻¹ • ((cW d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (rexp d : ℂ) • (Yinv z)ᵀ)

section MiddleLam

variable {d N' : ℕ}

/-- `Λ_τ` is Hermitian (everywhere: `Yinv_isHermitian`, `IsHermitian.transpose`, real scalars).

Proof sketch.  `Matrix.IsHermitian.sub` of `(c : ℂ) • 1` and `(r : ℂ) • Yᵀ` (Hermitian since
`star (c : ℂ) = c` for real `c`, `Matrix.IsHermitian.smul_real` or `IsSelfAdjoint.smul`), then the
real scalar `N⁻¹` (`IsSelfAdjoint.smul` with `IsSelfAdjoint` of a real number). -/
theorem middleLam_isHermitian (z : HE d) : (middleLam d N' z).IsHermitian := by
  refine Matrix.IsHermitian.ext fun a b => ?_
  simp only [middleLam, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.transpose_apply, Complex.real_smul, smul_eq_mul, Complex.star_def, map_mul, map_sub,
    Complex.conj_ofReal, Complex.conj_natCast]
  have h1 : (starRingEnd ℂ) (if b = a then (1 : ℂ) else 0) = if a = b then 1 else 0 := by
    by_cases h : a = b <;> simp [h, eq_comm]
  have h2 : (starRingEnd ℂ) (Yinv z a b) = Yinv z b a := (Yinv_isHermitian z).apply b a
  rw [h1, h2]

/-- `Λ_τ` is entrywise integrable.

Proof sketch.  Entry `(a, b)` is `N⁻¹ (c δ_ab − r Y_ba)`.  The constant part is integrable by
`integrable_weight`; `w · Y_ba` by `integrable_weight_mul_Ypow_apply` with `j = 1 ≤ rexp d = 4d`
(`d ≥ 1` since `a : Fin d`) and `pow_one`; combine with `Integrable.sub'`, `Integrable.const_mul`. -/
theorem wIntegrable_middleLam : WIntegrable (middleLam d N') := by
  have hY : WIntegrable fun z : HE d => (Yinv z)ᵀ := fun a b => by
    have h1 : 1 ≤ rexp d := by
      have := a.pos
      rw [rexp]
      omega
    simpa only [Matrix.transpose_apply, pow_one] using
      integrable_weight_mul_Ypow_apply (d := d) h1 b a
  have h0 : WIntegrable fun z : HE d =>
      ((((N' : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
        ((cW d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (rexp d : ℂ) • (Yinv z)ᵀ) :=
    (((WIntegrable.const 1).const_smul (cW d : ℂ)).sub (hY.const_smul (rexp d : ℂ))).const_smul _
  intro a b
  refine (h0 a b).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [middleLam, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

end MiddleLam

/-- **UB B8, reformulated (FLAG-4).**  The map `Φ(K) = σ^{-1/2} E[K_τ ⊗ τ^{⊗N}] σ^{-1/2}` on
families `K` of `d × d` matrices (`σ^{-1/2} = 1 ⊗ σ_N^{-1/2}`).  It is linear (`Phi_add`,
`Phi_sub`, `Phi_smul`), positive (`Phi_posSemidef`, `Phi_mono`) and unital (`Phi_one`), with
`Tr(ω Φ(K)) = E[Tr K_τ]` (`trace_omega_Phi`), and `L = Φ(Λ)` (`Lop_eq_Phi`). -/
def Phi (d N' : ℕ) [NeZero d] (K : HE d → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ :=
  ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').irt) *
      wexpM (fun z => K z ⊗ₖ tpow (N' + 1) (tau z)) *
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').irt)

section PhiMap

variable {d N' : ℕ} [NeZero d]

/-- **UB B8.**  `σ^{1/2} L σ^{1/2} = E[Λ_τ ⊗ τ^{⊗N}]`.

Proof sketch.  `targetBlock_ext`.  For each `(i, j)`: by `block_eq_wexp` the left block is
`N⁻¹ E[(c δ_ij − r Y_ji) τ^{⊗N}]` (divide by `N ≠ 0`); the right block is
`E[(Λ_τ)_ij τ^{⊗N}]` (`targetBlock_wexpM`, `targetBlock_kronecker`) with
`(Λ_τ)_ij = N⁻¹ (c δ_ij − r Y_ji)` (`Matrix.smul_apply`, `Matrix.sub_apply`, `Matrix.one_apply`,
`Matrix.transpose_apply`, `Complex.real_smul`); pull `N⁻¹` out with `wexp_const_mul`. -/
theorem rt_Lop_rt_eq_wexpM :
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').rt) * Lop d N' *
        ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').rt) =
      wexpM fun z => middleLam d N' z ⊗ₖ tpow (N' + 1) (tau z) := by
  refine targetBlock_ext fun i j => ?_
  have h := congrArg (fun M => ((N' + 1 : ℕ) : ℂ)⁻¹ • M) (block_eq_wexp (d := d) (N' := N') i j)
  dsimp only at h
  rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero N')), one_smul] at h
  rw [h]
  ext x y
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, targetBlock_apply, wexpM_apply,
    kronecker_apply, middleLam, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply,
    Complex.real_smul]
  rw [← wexp_const_mul]
  congr 1
  funext z
  push_cast
  ring

/-- Only the values of `K` on the cone matter. -/
theorem Phi_congr {K K' : HE d → Matrix (Fin d) (Fin d) ℂ}
    (h : ∀ z ∈ posCone d, K z = K' z) : Phi d N' K = Phi d N' K' := by
  have hw : wexpM (fun z => K z ⊗ₖ tpow (N' + 1) (tau z)) =
      wexpM (fun z => K' z ⊗ₖ tpow (N' + 1) (tau z)) :=
    wexpM_congr fun z hz => by rw [h z hz]
  rw [Phi, Phi, hw]

theorem Phi_add {K K' : HE d → Matrix (Fin d) (Fin d) ℂ} (hK : WIntegrable K)
    (hK' : WIntegrable K') :
    Phi d N' (fun z => K z + K' z) = Phi d N' K + Phi d N' K' := by
  have h := wexpM_add (hK.kronecker_tpow_tau (N' + 1)) (hK'.kronecker_tpow_tau (N' + 1))
  simp only [Phi, add_kronecker]
  rw [h, Matrix.mul_add, Matrix.add_mul]

theorem Phi_sub {K K' : HE d → Matrix (Fin d) (Fin d) ℂ} (hK : WIntegrable K)
    (hK' : WIntegrable K') :
    Phi d N' (fun z => K z - K' z) = Phi d N' K - Phi d N' K' := by
  have h := wexpM_sub (hK.kronecker_tpow_tau (N' + 1)) (hK'.kronecker_tpow_tau (N' + 1))
  simp only [Phi, UBMiddleProgramAux.sub_kronecker]
  rw [h, Matrix.mul_sub, Matrix.sub_mul]

theorem Phi_smul (c : ℂ) (K : HE d → Matrix (Fin d) (Fin d) ℂ) :
    Phi d N' (fun z => c • K z) = c • Phi d N' K := by
  simp only [Phi, smul_kronecker, wexpM_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- `Φ(K) = K ⊗ 1` for a constant `K`: `E[K ⊗ τ^{⊗N}] = K ⊗ σ_N` and
`σ_N^{-1/2} σ_N σ_N^{-1/2} = 1` (`cfc_invSqrtFn_mul_mul_of_posDef`). -/
theorem Phi_const (K : Matrix (Fin d) (Fin d) ℂ) :
    Phi d N' (fun _ => K) =
      K ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ) := by
  rw [Phi, ← kronecker_wexpM, ← sigmaW_eq_wexpM, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, middleData_irt,
    TC.cfc_invSqrtFn_mul_mul_of_posDef (sigmaW_posDef d (N' + 1))]

/-- **`Φ` is unital**: `Φ(1) = σ^{-1/2} ω σ^{-1/2} = 1`. -/
theorem Phi_one : Phi d N' (fun _ => 1) = 1 := by
  rw [Phi_const, Matrix.one_kronecker_one]

/-- `Φ` maps families that are Hermitian on the cone to Hermitian matrices (no integrability).

Proof sketch.  `K z ⊗ τ^{⊗N}` is Hermitian on the cone (`Matrix.conjTranspose_kronecker`,
`tpow_isHermitian`, `tau_isHermitian`), so `wexpM_isHermitian`; then
`(A X A)ᴴ = A X A` for the Hermitian `A = 1 ⊗ σ_N^{-1/2}` (`conjTranspose_mul`,
`(middleData d N').irt_herm`). -/
theorem Phi_isHermitian {K : HE d → Matrix (Fin d) (Fin d) ℂ}
    (h : ∀ z ∈ posCone d, (K z).IsHermitian) : (Phi d N' K).IsHermitian := by
  have hX : (wexpM fun z => K z ⊗ₖ tpow (N' + 1) (tau z)).IsHermitian :=
    wexpM_isHermitian fun z hz => by
      show (K z ⊗ₖ tpow (N' + 1) (tau z))ᴴ = K z ⊗ₖ tpow (N' + 1) (tau z)
      rw [Matrix.conjTranspose_kronecker, (h z hz).eq, (tpow_isHermitian (tau_isHermitian z)).eq]
  have hA : ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').irt)ᴴ =
      (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').irt := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (middleData d N').irt_herm.eq]
  show (Phi d N' K)ᴴ = Phi d N' K
  rw [Phi, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA, hX.eq, ← Matrix.mul_assoc]

/-- **`Φ` is positive.**  An integrable family that is positive semidefinite on the cone has a
positive semidefinite image.

Proof sketch.  On the cone `K z ⊗ τ^{⊗N} ⪰ 0` (`Matrix.PosSemidef.kronecker`, `tpow_posSemidef`,
`(tau_posDef hz).posSemidef`), so `wexpM_posSemidef` with `hK.kronecker_tpow_tau`; conjugation by
the Hermitian `1 ⊗ σ_N^{-1/2}` keeps positivity (`Matrix.PosSemidef.conjTranspose_mul_mul_same`). -/
theorem Phi_posSemidef {K : HE d → Matrix (Fin d) (Fin d) ℂ} (hK : WIntegrable K)
    (h : ∀ z ∈ posCone d, (K z).PosSemidef) : (Phi d N' K).PosSemidef := by
  have hX : (wexpM fun z => K z ⊗ₖ tpow (N' + 1) (tau z)).PosSemidef :=
    wexpM_posSemidef (hK.kronecker_tpow_tau (N' + 1)) fun z hz =>
      (h z hz).kronecker (tpow_posSemidef (tau_posDef hz).posSemidef)
  have hA : ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').irt)ᴴ =
      (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').irt := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (middleData d N').irt_herm.eq]
  have hP := hX.conjTranspose_mul_mul_same ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').irt)
  rw [hA] at hP
  exact hP

/-- **`Φ` is monotone** in the Loewner order (`Phi_sub`, `Phi_posSemidef`). -/
theorem Phi_mono {K K' : HE d → Matrix (Fin d) (Fin d) ℂ} (hK : WIntegrable K)
    (hK' : WIntegrable K') (h : ∀ z ∈ posCone d, K z ≤ K' z) : Phi d N' K ≤ Phi d N' K' := by
  rw [Matrix.le_iff, ← Phi_sub hK' hK]
  exact Phi_posSemidef (hK'.sub hK) fun z hz => Matrix.le_iff.1 (h z hz)

/-- **UB B8, the trace against `ω = 1 ⊗ σ_N`**: `Tr(ω Φ(K)) = E[Tr K_τ]`.

Proof sketch.  Cyclicity (`Matrix.trace_mul_comm`, `Matrix.mul_assoc`) gives
`Tr(ω σ^{-1/2} X σ^{-1/2}) = Tr((σ^{-1/2} ω σ^{-1/2}) X) = Tr X` (`Matrix.mul_kronecker_mul`,
`cfc_invSqrtFn_mul_mul_of_posDef`, `Matrix.one_kronecker_one`).  Then `trace_wexpM` with
`hK.kronecker_tpow_tau`, `Matrix.trace_kronecker`, `trace_tpow` and `trace_tau` on the cone
(`Tr τ^{⊗N} = 1`), `wexp_congr`. -/
theorem trace_omega_Phi {K : HE d → Matrix (Fin d) (Fin d) ℂ} (hK : WIntegrable K) :
    (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sigmaW d (N' + 1)) * Phi d N' K).trace =
      wexp fun z => (K z).trace := by
  have h1 : ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').irt) *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sigmaW d (N' + 1)) *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').irt) = 1 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
      middleData_irt, TC.cfc_invSqrtFn_mul_mul_of_posDef (sigmaW_posDef d (N' + 1)),
      Matrix.one_kronecker_one]
  rw [Phi, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    h1, Matrix.one_mul, trace_wexpM (hK.kronecker_tpow_tau (N' + 1))]
  refine wexp_congr fun z hz => ?_
  rw [Matrix.trace_kronecker, trace_tpow, trace_tau hz, one_pow, mul_one]

/-- **UB B8.**  `L = Φ(Λ)`: restore the inverse factors in `rt_Lop_rt_eq_wexpM`
(`irt * rt = rt * irt = 1`). -/
theorem Lop_eq_Phi : Lop d N' = Phi d N' (middleLam d N') := by
  have h1 : ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').irt) *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').rt) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, (middleData d N').irt_rt,
      Matrix.one_kronecker_one]
  have h2 : ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').rt) *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').irt) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, (middleData d N').rt_irt,
      Matrix.one_kronecker_one]
  rw [Phi, ← rt_Lop_rt_eq_wexpM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul,
    Matrix.mul_assoc, h2, Matrix.mul_one]

end PhiMap

/-! ### B9b, step 1: the `Ū ⊗ U^{⊗N}` invariance of `G_B` -/

private def omegaOp (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0

private theorem omegaSlot_eq_reindex {d k' : ℕ} (s : Fin (k' + 1))
    (M : Matrix (Fin k' → Fin d) (Fin k' → Fin d) ℂ) :
    omegaSlot s M =
      Matrix.reindex (regSlotEquiv (Fin d) (Fin d) s) (regSlotEquiv (Fin d) (Fin d) s)
        (omegaOp d ⊗ₖ M) := by
  ext ⟨t, x⟩ ⟨t₂, x₂⟩
  simp only [omegaSlot_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    regSlotEquiv_symm_apply, kronecker_apply, omegaOp, Matrix.of_apply, ite_mul, one_mul,
    zero_mul]

private theorem omegaOp_conj {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) :
    (U.map star ⊗ₖ U) * omegaOp d * (U.map star ⊗ₖ U)ᴴ = omegaOp d := by
  have hUU : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem hU
  have hrow : ∀ a b : Fin d,
      ∑ p : Fin d × Fin d,
          (U.map star ⊗ₖ U) (a, b) p * (if p.1 = p.2 then (1 : ℂ) else 0) =
        if a = b then 1 else 0 := by
    intro a b
    rw [Fintype.sum_prod_type]
    simp only [kronecker_apply, Matrix.map_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hba : ∑ t : Fin d, star (U a t) * U b t = (U * Uᴴ) b a := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Matrix.conjTranspose_apply, mul_comm]
    rw [hba, hUU, Matrix.one_apply]
    by_cases h : a = b <;> simp [h, eq_comm]
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, omegaOp, Matrix.of_apply]
  have hsplit : ∀ p q : Fin d × Fin d,
      (if p.1 = p.2 ∧ q.1 = q.2 then (1 : ℂ) else 0) =
        (if p.1 = p.2 then 1 else 0) * star (if q.1 = q.2 then 1 else 0) := by
    intro p q
    by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2 <;> simp [h1, h2]
  simp only [hsplit]
  calc ∑ q : Fin d × Fin d,
        (∑ p : Fin d × Fin d, (U.map star ⊗ₖ U) (a, b) p *
          ((if p.1 = p.2 then (1 : ℂ) else 0) * star (if q.1 = q.2 then 1 else 0))) *
        star ((U.map star ⊗ₖ U) (a', b') q)
      = (∑ p : Fin d × Fin d, (U.map star ⊗ₖ U) (a, b) p * (if p.1 = p.2 then 1 else 0)) *
        star (∑ q : Fin d × Fin d, (U.map star ⊗ₖ U) (a', b') q *
          (if q.1 = q.2 then 1 else 0)) := by
        rw [star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [star_mul']
        ring
    _ = (if a = b then 1 else 0) * star (if a' = b' then 1 else 0) := by
        rw [hrow a b, hrow a' b']
    _ = if a = b ∧ a' = b' then 1 else 0 := (hsplit (a, b) (a', b')).symm

/-- `(Ū ⊗ U^{⊗(k'+1)}) (|Ω⟩⟨Ω|_{𝒯ℐ_s} ⊗ M_ŝ) (Ū ⊗ U^{⊗(k'+1)})† =
|Ω⟩⟨Ω|_{𝒯ℐ_s} ⊗ (U^{⊗k'} M U^{⊗k'}†)_ŝ` for unitary `U`: `(Ū ⊗ U)|Ω⟩ = |Ω⟩`, since
`∑_t conj(U_{at}) U_{bt} = (U U†)_{ba} = δ_ab`.

Proof sketch.  Entrywise (`Matrix.mul_apply`, `kronecker_apply`, `prodOp_apply`,
`omegaSlot_apply`): split the sums over `Fin (k'+1) → Fin d` at slot `s` (`sum_insertNth`,
`Fin.removeNth_insertNth`, `prodOp_apply_insertNth`); the slot-`s` sums are
`∑_t conj(U_{a t}) U_{x_s t} = (U Uᴴ)_{x_s a} = δ` (`Unitary.mul_star_self_of_mem`,
`Matrix.star_eq_conjTranspose`); the remaining sums are the entries of `U^{⊗k'} M U^{⊗k'}†`. -/
theorem omegaSlot_conj {d k' : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) (s : Fin (k' + 1))
    (M : Matrix (Fin k' → Fin d) (Fin k' → Fin d) ℂ) :
    (U.map star ⊗ₖ tpow (k' + 1) U) * omegaSlot s M * (U.map star ⊗ₖ tpow (k' + 1) U)ᴴ =
      omegaSlot s (tpow k' U * M * (tpow k' U)ᴴ) := by
  rw [tpow_split U s, kronecker_slotKron, omegaSlot_eq_reindex, omegaSlot_eq_reindex,
    Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    omegaOp_conj hU]

section Invariance

variable {d N' : ℕ} [NeZero d]

/-- **UB B9b.1.**  `(Ū ⊗ U^{⊗N}) G_B (Ū ⊗ U^{⊗N})† = G_B` for every unitary `U`.

Proof sketch.  Write `W = Ū ⊗ U^{⊗N}`.  `W (1 ⊗ σ^{-1/2}) = (1 ⊗ σ^{-1/2}) W` and likewise for
`W†` (`Matrix.mul_kronecker_mul`, `middleData_irt_commute_tpow`; `σ^{-1/2}` also commutes with
`(U^{⊗N})† = U^{⊗N}⁻¹`).  Each summand `|Ω⟩⟨Ω|_s ⊗ σ_{N−1,ŝ}` is invariant (`omegaSlot_conj`,
`sigmaW_conj_tpow N'`, `middleData_sigma'`); distribute with `Finset.mul_sum`, `Finset.sum_mul`,
`Matrix.mul_smul`, `Matrix.smul_mul`, and use `W W† = 1`. -/
theorem gram_invariant {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) :
    (U.map star ⊗ₖ tpow (N' + 1) U) * (middleData d N').gram *
        (U.map star ⊗ₖ tpow (N' + 1) U)ᴴ = (middleData d N').gram := by
  set W : Matrix (Fin d × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ :=
    U.map star ⊗ₖ tpow (N' + 1) U
  set Irt : Matrix (Fin d × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ :=
    (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').irt
  have hIrt : Irtᴴ = Irt := by
    simp only [Irt, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (middleData d N').irt_herm.eq]
  have hW : W * Irt = Irt * W := by
    simp only [W, Irt, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      (middleData_irt_commute_tpow (N' := N') hU).eq]
  have hWh : Irt * Wᴴ = Wᴴ * Irt := by
    have h := congrArg Matrix.conjTranspose hW
    simpa only [Matrix.conjTranspose_mul, hIrt] using h
  have hsum : W * (∑ s : Fin (N' + 1), omegaSlot s (middleData d N').sigma') * Wᴴ =
      ∑ s : Fin (N' + 1), omegaSlot s (middleData d N').sigma' := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [omegaSlot_conj hU, middleData_sigma', sigmaW_conj_tpow N' hU]
  show W * (middleData d N').gram * Wᴴ = (middleData d N').gram
  rw [PortData.gram, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  change W * (Irt * (∑ s, omegaSlot s (middleData d N').sigma') * Irt) * Wᴴ =
    Irt * (∑ s, omegaSlot s (middleData d N').sigma') * Irt
  calc W * (Irt * (∑ s, omegaSlot s (middleData d N').sigma') * Irt) * Wᴴ
      = (W * Irt) * (∑ s, omegaSlot s (middleData d N').sigma') * (Irt * Wᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = (Irt * W) * (∑ s, omegaSlot s (middleData d N').sigma') * (Wᴴ * Irt) := by
        rw [hW, hWh]
    _ = Irt * (W * (∑ s, omegaSlot s (middleData d N').sigma') * Wᴴ) * Irt := by
        simp only [Matrix.mul_assoc]
    _ = Irt * (∑ s, omegaSlot s (middleData d N').sigma') * Irt := by
        rw [hsum]

/-- `gram_invariant` for `Ū` (the form `(U ⊗ Ū^{⊗N}) G (…)† = G` of
`UBSchur.ptExp_scalar_of_tpow`). -/
theorem gram_invariant' {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) :
    (U ⊗ₖ tpow (N' + 1) (U.map star)) * (middleData d N').gram *
        (U ⊗ₖ tpow (N' + 1) (U.map star))ᴴ = (middleData d N').gram := by
  have hU' : U.map star ∈ unitary (Matrix (Fin d) (Fin d) ℂ) :=
    Matrix.map_star_mem_unitaryGroup_iff.mpr hU
  have hUU : (U.map star).map star = U := by
    ext a b
    simp
  have h := gram_invariant (N' := N') hU'
  rwa [hUU] at h

/-- `L = G_B − 1` has the same invariance (`W W† = 1`). -/
theorem Lop_invariant {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) :
    (U.map star ⊗ₖ tpow (N' + 1) U) * Lop d N' * (U.map star ⊗ₖ tpow (N' + 1) U)ᴴ =
      Lop d N' := by
  have hW : (U.map star ⊗ₖ tpow (N' + 1) U) * (U.map star ⊗ₖ tpow (N' + 1) U)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem (Matrix.kronecker_mem_unitary
      (Matrix.map_star_mem_unitaryGroup_iff.mpr hU) (tpow_mem_unitary hU))
  rw [Lop, Matrix.mul_sub, Matrix.sub_mul, gram_invariant hU, Matrix.mul_one, hW]

/-- `Lop_invariant` for `Ū`, in the shape of `UBSchur.ptExp_scalar_of_tpow`. -/
theorem Lop_invariant' {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) :
    (U ⊗ₖ tpow (N' + 1) (U.map star)) * Lop d N' * (U ⊗ₖ tpow (N' + 1) (U.map star))ᴴ =
      Lop d N' := by
  have hU' : U.map star ∈ unitary (Matrix (Fin d) (Fin d) ℂ) :=
    Matrix.map_star_mem_unitaryGroup_iff.mpr hU
  have hUU : (U.map star).map star = U := by
    ext a b
    simp
  have h := Lop_invariant (N' := N') hU'
  rwa [hUU] at h

/-- Every function `g(L)` is invariant as well (`TC.cfc_unitary_conj`): the hypothesis `hK` of
`UBSchur.ptExp_scalar_of_tpow` for `K = cfc g L` (B9b.2, `UBMoments`). -/
theorem cfc_Lop_invariant' (g : ℝ → ℝ) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) :
    (U ⊗ₖ tpow (N' + 1) (U.map star)) * cfc g (Lop d N') *
        (U ⊗ₖ tpow (N' + 1) (U.map star))ᴴ = cfc g (Lop d N') := by
  have hW : (U ⊗ₖ tpow (N' + 1) (U.map star)) ∈
      unitary (Matrix (Fin d × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ) :=
    Matrix.kronecker_mem_unitary hU
      (tpow_mem_unitary (Matrix.map_star_mem_unitaryGroup_iff.mpr hU))
  rw [← TC.cfc_unitary_conj hW g, Lop_invariant' hU]

end Invariance

end

end Indefinite.UB
