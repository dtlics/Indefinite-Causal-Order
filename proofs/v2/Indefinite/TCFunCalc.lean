import Indefinite.TCFunCalcA
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Linarith

/-!
# Tier C shared layer: functional calculus of Hermitian matrices (`TCFunCalc`)

Master plan Tier C outline, Part 5.1, row `TCFunCalc` ("`cfc` on Hermitian matrices,
square root and inverse square root, polar part, monotonicity (`Matrix.IsHermitian.cfc_eq`,
`StarAlgHomClass.map_cfc`)"). Detailed specification: upper-bound outline, Part 5.2,
module 2 (`UBFunCalc`), the generic tools G2 and G3 of Part 2.0, and the polar decoder A2 of
Part 2.1 (FLAG-20, FLAG-23). Consumers: `LCResolvent` (LC C30, LApp [L13] and E17),
`UBTwoProgram` (UB 2.8), `UBSchur` (G4, G5), `UBPortProgram` and `UBPortDecoder` (UB 2.1), and
through them `UBMoments`, `UBCentered`, `UBDeltaBound`, `LAppLoewner`.

This module imports `Indefinite.TCFunCalcA` (conventions, the explicit formula, algebra without
side conditions, Loewner order and spectrum, norms, commutation and covariance; read its header
for the conventions) and adds:

* **spectral projections** (G3.6): `specVals`, `specProj` with `specProj_isHermitian`,
  `specProj_mul_self`, `specProj_mul_specProj`, `specProj_eq_zero`, `sum_specProj`,
  `mul_specProj`, `specProj_mul`, `cfc_eq_sum_specProj`, `commute_specProj`; the bundled form
  `SpecDecomp`, `specDecomp`, `specDecomp_exists` (pinching–Jensen G6 in `UBMoments`);
* **square root, inverse square root, kernel projection**: `invSqrtFn`, `kerProj`,
  `cfc_sqrt_mul_self`, `mul_cfc_invSqrtFn`, `cfc_invSqrtFn_mul_mul`, `cfc_invSqrtFn_mul_sqrt`
  and their positive definite forms (`σ^{-1/2} σ^{1/2} = 1` for the port programs);
* **inverses** (LC C30, LApp E17): `inv_cfc`, `inv_eq_cfc`, `inv_cfc_sqrt`,
  `inv_le_inv_of_posDef`;
* **polar part and polar decoder** (UB A2; Section 4 and Appendix G: `R_C = U_C √G_C`, and on
  the support `U_C = R_C (G_C⁺)^{1/2}`): `polarPart`, `polarPart_gram`, `polarPart_mul_sqrt`,
  `polarPart_isometry`, `polarPart_partialIsometry`, `polarDecoder`, `polarDecoder_isometry`,
  `polarDecoder_mul_sqrt`, `conjTranspose_fromRows_mul_polarDecoder`;
* **scalar functions of the upper bound** (Section 4: `p(x) = √(1+x)`, `f = 1/p`, clipping to
  `[−1/8, 1/8]`): `pf`, `ff`, `clip` with `pf_mul_self`, `pf_pos`, `ff_mul_pf`, `abs_clip_le`.

Conventions: the pseudo-inverse square root is `cfc invSqrtFn G` with `invSqrtFn x = (√x)⁻¹`,
which is `x^{-1/2}` for `x > 0` and `0` for `x ≤ 0` (so it vanishes on the kernel); the kernel
projection is the spectral projection at `0`; matrix inverses are Mathlib's `A⁻¹`
(`Matrix.inv`, which is `0` for singular `A`).
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Indefinite.TC

noncomputable section

section Spectral

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace TCFunCalcAux

omit [Fintype n] [DecidableEq n] in
/-- `(r : ℂ) • M = r • M` for real `r`. -/
theorem ofReal_smul_eq (r : ℝ) (M : Matrix n n ℂ) : (r : ℂ) • M = r • M :=
  (RCLike.real_smul_eq_coe_smul (K := ℂ) r M).symm

/-- `1 = cfc 1 A` for Hermitian `A`. -/
theorem one_eq_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (1 : Matrix n n ℂ) = cfc (fun _ : ℝ => (1 : ℝ)) A := by
  rw [cfc_const_eq hA, Complex.ofReal_one, one_smul]

end TCFunCalcAux

/-! ### Spectral projections (G3.6) -/

/-- The finite set of real eigenvalues of `A` (its real spectrum). -/
def specVals (A : Matrix n n ℂ) : Finset ℝ :=
  A.finite_real_spectrum.toFinset

theorem mem_specVals {A : Matrix n n ℂ} {x : ℝ} : x ∈ specVals A ↔ x ∈ spectrum ℝ A :=
  Set.Finite.mem_toFinset _

/-- The spectral projection of `A` at `ℓ`, `cfc 1_{ℓ} A` (it is `0` unless `ℓ` is an eigenvalue
of the Hermitian matrix `A`). -/
def specProj (A : Matrix n n ℂ) (ℓ : ℝ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => if x = ℓ then (1 : ℝ) else 0) A

theorem specProj_isHermitian (A : Matrix n n ℂ) (ℓ : ℝ) : (specProj A ℓ).IsHermitian :=
  cfc_isHermitian _ A

theorem specProj_mul_self (A : Matrix n n ℂ) (ℓ : ℝ) :
    specProj A ℓ * specProj A ℓ = specProj A ℓ := by
  rw [specProj, cfc_mul_cfc]
  refine cfc_congr fun x _ => ?_
  by_cases hx : x = ℓ <;> simp [hx]

/-- Spectral projections at different points are orthogonal. -/
theorem specProj_mul_specProj {A : Matrix n n ℂ} {ℓ ℓ' : ℝ} (h : ℓ ≠ ℓ') :
    specProj A ℓ * specProj A ℓ' = 0 := by
  rw [specProj, specProj, cfc_mul_cfc, ← cfc_const_zero ℝ A]
  refine cfc_congr fun x _ => ?_
  by_cases hx : x = ℓ <;> simp [hx, h]

theorem specProj_eq_zero {A : Matrix n n ℂ} {ℓ : ℝ} (h : ℓ ∉ spectrum ℝ A) :
    specProj A ℓ = 0 := by
  rw [specProj, ← cfc_const_zero ℝ A]
  refine cfc_congr fun x hx => ?_
  have hxl : x ≠ ℓ := fun hxl => h (hxl ▸ hx)
  simp [hxl]

/-- The spectral projections of a Hermitian matrix sum to the identity. -/
theorem sum_specProj {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∑ ℓ ∈ specVals A, specProj A ℓ = 1 := by
  have h1 : ∑ ℓ ∈ specVals A, specProj A ℓ =
      cfc (∑ ℓ ∈ specVals A, fun x : ℝ => if x = ℓ then (1 : ℝ) else 0) A :=
    (cfc_sum (fun ℓ x => if x = ℓ then (1 : ℝ) else 0) A (specVals A)
      fun ℓ _ => continuousOn_spectrum _ A).symm
  have key : ∀ x ∈ spectrum ℝ A,
      (∑ ℓ ∈ specVals A, fun x : ℝ => if x = ℓ then (1 : ℝ) else 0) x = (1 : ℝ) := by
    intro x hx
    rw [Finset.sum_apply]
    exact Finset.sum_ite_eq_of_mem (specVals A) x (fun _ => (1 : ℝ)) (mem_specVals.2 hx)
  rw [h1, cfc_congr key, ← TCFunCalcAux.one_eq_cfc hA]

/-- `A Q_ℓ = ℓ Q_ℓ`. -/
theorem mul_specProj {A : Matrix n n ℂ} (hA : A.IsHermitian) (ℓ : ℝ) :
    A * specProj A ℓ = (ℓ : ℂ) • specProj A ℓ := by
  have key : ∀ x ∈ spectrum ℝ A, x * (if x = ℓ then (1 : ℝ) else 0) =
      ℓ * (if x = ℓ then (1 : ℝ) else 0) := by
    intro x _
    by_cases hx : x = ℓ
    · rw [hx]
    · rw [if_neg hx, mul_zero, mul_zero]
  calc A * specProj A ℓ = cfc (fun x : ℝ => x) A * specProj A ℓ := by rw [cfc_id_eq hA]
    _ = cfc (fun x : ℝ => ℓ * (if x = ℓ then (1 : ℝ) else 0)) A := by
        rw [specProj, cfc_mul_cfc, cfc_congr key]
    _ = (ℓ : ℂ) • specProj A ℓ := by
        rw [TCFunCalcAux.ofReal_smul_eq]
        exact cfc_const_mul ℓ (fun x : ℝ => if x = ℓ then (1 : ℝ) else 0) A
          (continuousOn_spectrum _ A)

/-- `Q_ℓ A = ℓ Q_ℓ`. -/
theorem specProj_mul {A : Matrix n n ℂ} (hA : A.IsHermitian) (ℓ : ℝ) :
    specProj A ℓ * A = (ℓ : ℂ) • specProj A ℓ := by
  have hc : A * specProj A ℓ = specProj A ℓ * A :=
    (commute_cfc (Commute.refl A) (fun x : ℝ => if x = ℓ then (1 : ℝ) else 0)).eq
  rw [← hc]
  exact mul_specProj hA ℓ

/-- **Spectral decomposition**: `cfc f A = ∑_ℓ f(ℓ) Q_ℓ` over the eigenvalues. -/
theorem cfc_eq_sum_specProj {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = ∑ ℓ ∈ specVals A, (f ℓ : ℂ) • specProj A ℓ := by
  have key : ∀ x ∈ spectrum ℝ A, f x =
      (∑ ℓ ∈ specVals A, fun x : ℝ => f ℓ * (if x = ℓ then (1 : ℝ) else 0)) x := by
    intro x hx
    rw [Finset.sum_apply]
    simp only [mul_ite, mul_one, mul_zero]
    exact (Finset.sum_ite_eq_of_mem (specVals A) x f (mem_specVals.2 hx)).symm
  rw [cfc_congr key, cfc_sum (fun ℓ x => f ℓ * (if x = ℓ then (1 : ℝ) else 0)) A (specVals A)
    fun ℓ _ => continuousOn_spectrum _ A]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [TCFunCalcAux.ofReal_smul_eq]
  exact cfc_const_mul (f ℓ) (fun x : ℝ => if x = ℓ then (1 : ℝ) else 0) A
    (continuousOn_spectrum _ A)

/-- Whatever commutes with `A` commutes with its spectral projections. -/
theorem commute_specProj {A B : Matrix n n ℂ} (hB : Commute B A) (ℓ : ℝ) :
    Commute B (specProj A ℓ) :=
  commute_cfc hB _

/-- **G3.6, bundled.** A spectral decomposition of `L`: the eigenvalues `vals`, orthogonal
spectral projections `Q ℓ` summing to `1`, with `L Q_ℓ = ℓ Q_ℓ` and
`cfc f L = ∑_ℓ f(ℓ) Q_ℓ`. -/
structure SpecDecomp (L : Matrix n n ℂ) where
  /-- The eigenvalues. -/
  vals : Finset ℝ
  /-- The spectral projections (meaningful at `ℓ ∈ vals`). -/
  Q : ℝ → Matrix n n ℂ
  /-- `vals` is the real spectrum. -/
  mem_vals : ∀ ℓ, ℓ ∈ vals ↔ ℓ ∈ spectrum ℝ L
  /-- Each `Q ℓ` is Hermitian. -/
  herm : ∀ ℓ, (Q ℓ).IsHermitian
  /-- Each `Q ℓ` is idempotent. -/
  idem : ∀ ℓ, Q ℓ * Q ℓ = Q ℓ
  /-- Projections at different points are orthogonal. -/
  orth : ∀ ℓ ℓ', ℓ ≠ ℓ' → Q ℓ * Q ℓ' = 0
  /-- The projections at the eigenvalues sum to `1`. -/
  sum_one : ∑ ℓ ∈ vals, Q ℓ = 1
  /-- `L Q_ℓ = ℓ Q_ℓ`. -/
  mul_L : ∀ ℓ, L * Q ℓ = (ℓ : ℂ) • Q ℓ
  /-- `cfc f L = ∑_ℓ f(ℓ) Q_ℓ`. -/
  cfc_eq_sum : ∀ f : ℝ → ℝ, cfc f L = ∑ ℓ ∈ vals, (f ℓ : ℂ) • Q ℓ

/-- The canonical spectral decomposition of a Hermitian matrix (`specVals`, `specProj`). -/
def specDecomp {L : Matrix n n ℂ} (hL : L.IsHermitian) : SpecDecomp L where
  vals := specVals L
  Q := specProj L
  mem_vals _ := mem_specVals
  herm := specProj_isHermitian L
  idem := specProj_mul_self L
  orth _ _ h := specProj_mul_specProj h
  sum_one := sum_specProj hL
  mul_L := mul_specProj hL
  cfc_eq_sum := cfc_eq_sum_specProj hL

/-- **G3.6** (UB module 2): a spectral decomposition whose projections commute with everything
that commutes with `L`. -/
theorem specDecomp_exists {L : Matrix n n ℂ} (hL : L.IsHermitian) :
    ∃ D : SpecDecomp L, ∀ B : Matrix n n ℂ, Commute B L → ∀ ℓ, Commute B (D.Q ℓ) :=
  ⟨specDecomp hL, fun _ hB ℓ => commute_specProj hB ℓ⟩

/-! ### Square root, inverse square root and the kernel projection -/

/-- `x ↦ x^{-1/2}` on `(0, ∞)` and `0` on `(-∞, 0]` (as `√x = 0` there). `cfc invSqrtFn G` is the
pseudo-inverse square root `(G⁺)^{1/2}`. -/
def invSqrtFn (x : ℝ) : ℝ := (Real.sqrt x)⁻¹

/-- `x · x^{-1/2} = √x` for every real `x`. -/
theorem mul_invSqrtFn (x : ℝ) : x * invSqrtFn x = Real.sqrt x := by
  unfold invSqrtFn
  rcases le_or_gt x 0 with hx | hx
  · rw [Real.sqrt_eq_zero'.2 hx, inv_zero, mul_zero]
  · have h := Real.sqrt_pos.2 hx
    calc x * (Real.sqrt x)⁻¹ = (Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹ := by
          rw [Real.mul_self_sqrt hx.le]
      _ = Real.sqrt x := by rw [mul_assoc, mul_inv_cancel₀ h.ne', mul_one]

/-- The projection onto the kernel of `A`: the spectral projection at `0`. -/
def kerProj (A : Matrix n n ℂ) : Matrix n n ℂ := specProj A 0

theorem kerProj_isHermitian (A : Matrix n n ℂ) : (kerProj A).IsHermitian :=
  specProj_isHermitian A 0

theorem kerProj_mul_self (A : Matrix n n ℂ) : kerProj A * kerProj A = kerProj A :=
  specProj_mul_self A 0

/-- `A Π_ker = 0`. -/
theorem mul_kerProj {A : Matrix n n ℂ} (hA : A.IsHermitian) : A * kerProj A = 0 := by
  rw [kerProj, mul_specProj hA, Complex.ofReal_zero, zero_smul]

/-- `Π_ker f(A) = 0` when `f 0 = 0` (for instance `Π_ker √G = 0`). -/
theorem kerProj_mul_cfc (A : Matrix n n ℂ) {f : ℝ → ℝ} (hf : f 0 = 0) :
    kerProj A * cfc f A = 0 := by
  rw [kerProj, specProj, cfc_mul_cfc, ← cfc_const_zero ℝ A]
  refine cfc_congr fun x _ => ?_
  by_cases hx : x = 0 <;> simp [hx, hf]

/-- A positive definite matrix has trivial kernel projection. -/
theorem kerProj_eq_zero_of_posDef {A : Matrix n n ℂ} (hA : A.PosDef) : kerProj A = 0 :=
  specProj_eq_zero fun h => lt_irrefl 0 (spectrum_pos_of_posDef hA 0 h)

/-- The square root `cfc Real.sqrt A` is positive semidefinite. -/
theorem cfc_sqrt_posSemidef (A : Matrix n n ℂ) : (cfc Real.sqrt A).PosSemidef :=
  cfc_posSemidef fun x _ => Real.sqrt_nonneg x

/-- `√A √A = A` for positive semidefinite `A`. -/
theorem cfc_sqrt_mul_self {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    cfc Real.sqrt A * cfc Real.sqrt A = A := by
  rw [cfc_mul_cfc]
  conv_rhs => rw [← cfc_id_eq hA.isHermitian]
  exact cfc_congr fun x hx => Real.mul_self_sqrt (spectrum_nonneg_of_posSemidef hA x hx)

/-- The inverse square root `cfc invSqrtFn A` is positive semidefinite. -/
theorem cfc_invSqrtFn_posSemidef (A : Matrix n n ℂ) : (cfc invSqrtFn A).PosSemidef :=
  cfc_posSemidef fun x _ => inv_nonneg.2 (Real.sqrt_nonneg x)

/-- `A (A⁺)^{1/2} = √A` for every Hermitian `A` (UB A2 step 3: `(G⁺)^{1/2} G = √G`). -/
theorem mul_cfc_invSqrtFn {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A * cfc invSqrtFn A = cfc Real.sqrt A := by
  calc A * cfc invSqrtFn A = cfc (fun x : ℝ => x) A * cfc invSqrtFn A := by
        rw [cfc_id_eq hA]
    _ = cfc Real.sqrt A := by
        rw [cfc_mul_cfc]
        exact cfc_congr fun x _ => mul_invSqrtFn x

/-- `(A⁺)^{1/2} A = √A` for every Hermitian `A`. -/
theorem cfc_invSqrtFn_mul {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    cfc invSqrtFn A * A = cfc Real.sqrt A := by
  rw [← (commute_cfc (Commute.refl A) invSqrtFn).eq]
  exact mul_cfc_invSqrtFn hA

/-- **Support projection** (UB A2 step 1): `(G⁺)^{1/2} G (G⁺)^{1/2} = 1 − Π_ker` for positive
semidefinite `G`. -/
theorem cfc_invSqrtFn_mul_mul {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    cfc invSqrtFn A * A * cfc invSqrtFn A = 1 - kerProj A := by
  have h1 : cfc (fun _ : ℝ => (1 : ℝ)) A - kerProj A =
      cfc (fun x : ℝ => 1 - (if x = 0 then (1 : ℝ) else 0)) A :=
    cfc_sub_cfc _ _ A
  rw [← TCFunCalcAux.one_eq_cfc hA.isHermitian] at h1
  have key : ∀ x ∈ spectrum ℝ A,
      Real.sqrt x * invSqrtFn x = 1 - (if x = 0 then (1 : ℝ) else 0) := by
    intro x hx
    rcases (spectrum_nonneg_of_posSemidef hA x hx).lt_or_eq with hpos | hzero
    · rw [if_neg hpos.ne', sub_zero, invSqrtFn, mul_inv_cancel₀ (Real.sqrt_pos.2 hpos).ne']
    · rw [← hzero, if_pos rfl, sub_self, Real.sqrt_zero, zero_mul]
  rw [cfc_invSqrtFn_mul hA.isHermitian, cfc_mul_cfc, h1]
  exact cfc_congr key

/-- `(G⁺)^{1/2} √G = 1 − Π_ker` for positive semidefinite `G` (UB A2 step 2). -/
theorem cfc_invSqrtFn_mul_sqrt {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    cfc invSqrtFn A * cfc Real.sqrt A = 1 - kerProj A := by
  rw [← cfc_invSqrtFn_mul_mul hA, Matrix.mul_assoc, mul_cfc_invSqrtFn hA.isHermitian]

/-- `√G (G⁺)^{1/2} = 1 − Π_ker` for positive semidefinite `G`. -/
theorem cfc_sqrt_mul_invSqrtFn {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    cfc Real.sqrt A * cfc invSqrtFn A = 1 - kerProj A := by
  rw [← (cfc_commute_cfc invSqrtFn Real.sqrt A).eq]
  exact cfc_invSqrtFn_mul_sqrt hA

/-- `σ^{-1/2} σ σ^{-1/2} = 1` for positive definite `σ`. -/
theorem cfc_invSqrtFn_mul_mul_of_posDef {A : Matrix n n ℂ} (hA : A.PosDef) :
    cfc invSqrtFn A * A * cfc invSqrtFn A = 1 := by
  rw [cfc_invSqrtFn_mul_mul hA.posSemidef, kerProj_eq_zero_of_posDef hA, sub_zero]

/-- `σ^{-1/2} σ^{1/2} = 1` for positive definite `σ` (the port data `irt * rt = 1`). -/
theorem cfc_invSqrtFn_mul_sqrt_of_posDef {A : Matrix n n ℂ} (hA : A.PosDef) :
    cfc invSqrtFn A * cfc Real.sqrt A = 1 := by
  rw [cfc_invSqrtFn_mul_sqrt hA.posSemidef, kerProj_eq_zero_of_posDef hA, sub_zero]

/-- `σ^{1/2} σ^{-1/2} = 1` for positive definite `σ` (the port data `rt * irt = 1`). -/
theorem cfc_sqrt_mul_invSqrtFn_of_posDef {A : Matrix n n ℂ} (hA : A.PosDef) :
    cfc Real.sqrt A * cfc invSqrtFn A = 1 := by
  rw [cfc_sqrt_mul_invSqrtFn hA.posSemidef, kerProj_eq_zero_of_posDef hA, sub_zero]

/-! ### Inverses (LC C30, LApp [L13] and E17) -/

/-- **Inverse of a function of `A`**: if `f` has no zero on the spectrum, then
`(cfc f A)⁻¹ = cfc (1/f) A` (no Hermitian hypothesis: otherwise both sides are `0`). For
instance `(1 + X)⁻¹ = cfc (fun x => (1 + x)⁻¹) X` for `X ⪰ 0`. -/
theorem inv_cfc (f : ℝ → ℝ) (A : Matrix n n ℂ) (hf : ∀ x ∈ spectrum ℝ A, f x ≠ 0) :
    (cfc f A)⁻¹ = cfc (fun x => (f x)⁻¹) A := by
  by_cases hA : A.IsHermitian
  · refine Matrix.inv_eq_right_inv ?_
    have key : ∀ x ∈ spectrum ℝ A, f x * (f x)⁻¹ = (1 : ℝ) := fun x hx =>
      mul_inv_cancel₀ (hf x hx)
    rw [cfc_mul_cfc, cfc_congr key, ← TCFunCalcAux.one_eq_cfc hA]
  · have hA' : ¬ IsSelfAdjoint A := fun h => hA h
    rw [cfc_apply_of_not_predicate A hA', cfc_apply_of_not_predicate A hA', Matrix.inv_zero]

/-- The inverse of an invertible Hermitian matrix is `cfc (·⁻¹)`. -/
theorem inv_eq_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (h : IsUnit A) :
    A⁻¹ = cfc (fun x : ℝ => x⁻¹) A := by
  have h0 : ∀ x ∈ spectrum ℝ A, x ≠ 0 := by
    intro x hx hx0
    rw [hx0] at hx
    exact spectrum.zero_notMem ℝ h hx
  have h1 := inv_cfc (fun x : ℝ => x) A h0
  rwa [cfc_id_eq hA] at h1

/-- `(√σ)⁻¹ = σ^{-1/2}` for positive definite `σ`. -/
theorem inv_cfc_sqrt {A : Matrix n n ℂ} (hA : A.PosDef) :
    (cfc Real.sqrt A)⁻¹ = cfc invSqrtFn A :=
  inv_cfc Real.sqrt A fun x hx => (Real.sqrt_pos.2 (spectrum_pos_of_posDef hA x hx)).ne'

/-- **The inverse is operator antitone** (LApp E17): `0 < A ≤ B` gives `B⁻¹ ≤ A⁻¹`. -/
theorem inv_le_inv_of_posDef {A B : Matrix n n ℂ} (hA : A.PosDef) (h : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  rw [Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_eq_ringInverse]
  exact CStarAlgebra.ringInverse_le_ringInverse h hA.isStrictlyPositive

end Spectral

section Polar

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-! ### The polar part and the polar decoder (UB A2) -/

/-- The polar part `B (Bᴴ B)^{-1/2}` of a rectangular matrix, with the pseudo-inverse on the
kernel of `Bᴴ B` (Section 4: `U_C = R_C (G_C⁺)^{1/2}` on the support of `G_C = R_Cᴴ R_C`). -/
def polarPart (B : Matrix m n ℂ) : Matrix m n ℂ :=
  B * cfc invSqrtFn (Bᴴ * B)

/-- `Bᴴ W = √(Bᴴ B)` for the polar part `W` (UB A2 step 3, `(inl ∘ R)ᴴ U = √G`). -/
theorem conjTranspose_mul_polarPart (B : Matrix m n ℂ) :
    Bᴴ * polarPart B = cfc Real.sqrt (Bᴴ * B) := by
  rw [polarPart, ← Matrix.mul_assoc,
    mul_cfc_invSqrtFn (Matrix.isHermitian_conjTranspose_mul_self B)]

/-- `B Π_ker(Bᴴ B) = 0` (UB A2 step 2: `‖R Π_ker v‖² = ⟨Π_ker v, G Π_ker v⟩ = 0`). -/
theorem mul_kerProj_gram (B : Matrix m n ℂ) : B * kerProj (Bᴴ * B) = 0 := by
  have h1 : (B * kerProj (Bᴴ * B))ᴴ * (B * kerProj (Bᴴ * B)) = 0 := by
    rw [Matrix.conjTranspose_mul, (kerProj_isHermitian (Bᴴ * B)).eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc Bᴴ B, mul_kerProj (Matrix.isHermitian_conjTranspose_mul_self B),
      Matrix.mul_zero]
  exact Matrix.conjTranspose_mul_self_eq_zero.1 h1

/-- **The polar part is a partial isometry onto the support**: `Wᴴ W = 1 − Π_ker(Bᴴ B)`. -/
theorem polarPart_gram (B : Matrix m n ℂ) :
    (polarPart B)ᴴ * polarPart B = 1 - kerProj (Bᴴ * B) := by
  rw [polarPart, Matrix.conjTranspose_mul, cfc_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Bᴴ B, ← Matrix.mul_assoc]
  exact cfc_invSqrtFn_mul_mul (Matrix.posSemidef_conjTranspose_mul_self B)

/-- **Polar decomposition**: `W √(Bᴴ B) = B`. -/
theorem polarPart_mul_sqrt (B : Matrix m n ℂ) : polarPart B * cfc Real.sqrt (Bᴴ * B) = B := by
  rw [polarPart, Matrix.mul_assoc,
    cfc_invSqrtFn_mul_sqrt (Matrix.posSemidef_conjTranspose_mul_self B), Matrix.mul_sub,
    Matrix.mul_one, mul_kerProj_gram, sub_zero]

/-- If `Bᴴ B` is positive definite, the polar part is an isometry. -/
theorem polarPart_isometry {B : Matrix m n ℂ} (h : (Bᴴ * B).PosDef) :
    (polarPart B)ᴴ * polarPart B = 1 := by
  rw [polarPart_gram, kerProj_eq_zero_of_posDef h, sub_zero]

/-- The polar part is a partial isometry: `W Wᴴ W = W`. -/
theorem polarPart_partialIsometry (B : Matrix m n ℂ) :
    polarPart B * (polarPart B)ᴴ * polarPart B = polarPart B := by
  have h : cfc invSqrtFn (Bᴴ * B) * kerProj (Bᴴ * B) = 0 := by
    have key : ∀ x ∈ spectrum ℝ (Bᴴ * B),
        invSqrtFn x * (if x = 0 then (1 : ℝ) else 0) = 0 := by
      intro x _
      by_cases hx : x = 0
      · rw [hx, invSqrtFn, Real.sqrt_zero, inv_zero, zero_mul]
      · rw [if_neg hx, mul_zero]
    rw [kerProj, specProj, cfc_mul_cfc, cfc_congr key, cfc_const_zero]
  have h2 : polarPart B * kerProj (Bᴴ * B) = 0 := by
    rw [polarPart, Matrix.mul_assoc, h, Matrix.mul_zero]
  rw [Matrix.mul_assoc, polarPart_gram, Matrix.mul_sub, Matrix.mul_one, h2, sub_zero]

/-- **The polar decoder** (UB A2, FLAG-20, FLAG-23): `U = inl ∘ W + inr ∘ Π_ker(Bᴴ B)`, an isometry
on the whole input space; on the kernel it stores the input in a fresh register (`inr`). For the
port decoder `B = R_C` and the output `Fin d × Z_C` is reached by a reindexing. -/
def polarDecoder (B : Matrix m n ℂ) : Matrix (m ⊕ n) n ℂ :=
  Matrix.fromRows (polarPart B) (kerProj (Bᴴ * B))

/-- `Uᴴ U = 1`: the polar decoder is an isometry. -/
theorem polarDecoder_isometry (B : Matrix m n ℂ) :
    (polarDecoder B)ᴴ * polarDecoder B = 1 := by
  rw [polarDecoder, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows, polarPart_gram, (kerProj_isHermitian (Bᴴ * B)).eq,
    kerProj_mul_self, sub_add_cancel]

/-- `U √(Bᴴ B) = inl ∘ B` (Section 4, `eq:upper-port`: `U_C √G_C T_C = Λ_C V_C` from `R_C T_C`). -/
theorem polarDecoder_mul_sqrt (B : Matrix m n ℂ) :
    polarDecoder B * cfc Real.sqrt (Bᴴ * B) = Matrix.fromRows B (0 : Matrix n n ℂ) := by
  rw [polarDecoder, Matrix.fromRows_mul, polarPart_mul_sqrt,
    kerProj_mul_cfc (Bᴴ * B) Real.sqrt_zero]

/-- `(inl ∘ B)ᴴ U = √(Bᴴ B)` (Appendix G: `V_Cᴴ Λ_Cᴴ U_C = T_Cᴴ R_Cᴴ U_C = T_Cᴴ √G_C`). -/
theorem conjTranspose_fromRows_mul_polarDecoder (B : Matrix m n ℂ) :
    (Matrix.fromRows B (0 : Matrix n n ℂ))ᴴ * polarDecoder B = cfc Real.sqrt (Bᴴ * B) := by
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, polarDecoder,
    Matrix.fromCols_mul_fromRows, Matrix.conjTranspose_zero, Matrix.zero_mul, add_zero,
    conjTranspose_mul_polarPart]

end Polar

/-! ### Scalar functions of the upper bound (Section 4, Appendix G) -/

/-- `p(x) = √(1 + x)`. -/
def pf (x : ℝ) : ℝ := Real.sqrt (1 + x)

/-- `f(x) = 1 / p(x)`. -/
def ff (x : ℝ) : ℝ := 1 / pf x

/-- Clipping to `[-1/8, 1/8]`. -/
def clip (x : ℝ) : ℝ := max (-1/8) (min (1/8) x)

theorem pf_mul_self {x : ℝ} (hx : -1 ≤ x) : pf x * pf x = 1 + x :=
  Real.mul_self_sqrt (by linarith)

theorem pf_pos {x : ℝ} (hx : -1 < x) : 0 < pf x :=
  Real.sqrt_pos.2 (by linarith)

theorem ff_mul_pf {x : ℝ} (hx : -1 < x) : ff x * pf x = 1 :=
  one_div_mul_cancel (pf_pos hx).ne'

theorem abs_clip_le (x : ℝ) : |clip x| ≤ 1 / 8 := by
  unfold clip
  rw [abs_le]
  constructor
  · exact le_trans (by norm_num) (le_max_left _ _)
  · exact max_le (by norm_num) (min_le_left _ _)

end

end Indefinite.TC
