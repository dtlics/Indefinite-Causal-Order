import Indefinite.TCOpNorm
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Tier C shared layer, part A: functional calculus of Hermitian matrices (`TCFunCalcA`)

First half of the shared module `TCFunCalc` (master plan Tier C outline, Part 5.1, row
`TCFunCalc`: "`cfc` on Hermitian matrices, square root and inverse square root, polar part,
monotonicity"). The detailed specification is upper-bound outline, Part 5.2, module 2
(`UBFunCalc`) and the generic tools G2 and G3.1–G3.5 of Part 2.0. Consumers import
`Indefinite.TCFunCalc`, which imports this file and adds the spectral projections (G3.6), the
square root, the inverse square root and the kernel projection, inverses, the polar part and
the polar decoder, and the scalar functions `pf`, `ff`, `clip` of the upper bound.

The paper uses these facts without comment: in Section 4 (`ports.tex`: "the polar decomposition
`R_C = U_C √G_C`", "`(√G_C − I)² ⪯ (G_C − I)²`", "`p(x) = √(1+x)`", "clip `G_B − I` to
`[−1/8, 1/8]`"), in Appendix G (`decoder.tex`, `sec:ub-ports`: "`D` commutes with `L`", "by
unitary covariance `E_B g(L)` is scalar", "apply scalar Jensen … to each common eigenvector";
`app:crossing-final`) and in Appendix B (`force.tex`, `eq:resolvent`, through `LCResolvent`).

## Conventions (binding for all consumers)

* `cfc f A` is Mathlib's continuous functional calculus with real scalars, `f : ℝ → ℝ` and
  `A : Matrix n n ℂ`; its instance for matrices is
  `Matrix.IsHermitian.instContinuousFunctionalCalculus`
  (`Mathlib/Analysis/Matrix/HermitianFunctionalCalculus.lean`). The instance class is a `Prop`,
  so the `cfc` terms built with or without the scope `Matrix.Norms.L2Operator` agree.
* If `A` is not Hermitian then `cfc f A = 0` (junk value). Hence many statements below need no
  Hermitian hypothesis; the ones that do take `hA : A.IsHermitian` (or `A.PosSemidef`,
  `A.PosDef`).
* Every function is continuous on the finite spectrum of a matrix (`continuousOn_spectrum`).
  This discharges the continuity side conditions of Mathlib's `cfc_mul`, `cfc_add`, `cfc_comp`,
  `cfc_mono`, …; the wrappers `cfc_mul_cfc`, `cfc_add_cfc`, `cfc_sub_cfc`, `cfc_cfc` and
  `cfc_le_cfc_of_le` have no side condition at all.
* Loewner bounds use complex scalars, `A ≤ (c : ℂ) • 1` with `c : ℝ` (as in `TCOpNormA`), and
  `open scoped MatrixOrder`. Norms are the L2 operator norm of `TCOpNormA`.

## Contents

* the finite spectrum and the explicit formula: `continuousOn_spectrum`, `cfc_isHermitian`,
  `cfc_conjTranspose`, `cfc_eq_conj_diagonal`, `trace_cfc`;
* algebra without side conditions (G3.1): `cfc_mul_cfc`, `cfc_add_cfc`, `cfc_sub_cfc`,
  `cfc_id_eq`, `cfc_const_eq`, `cfc_cfc`, `cfc_one_add`;
* Loewner order, spectrum and norm (G3.2, G3.3, G2): `le_smul_one_iff`, `smul_one_le_iff`,
  `spectrum_subset_Icc`, `spectrum_nonneg_of_posSemidef`, `spectrum_pos_of_posDef`,
  `cfc_le_cfc_of_le`, `cfc_posSemidef`, `norm_cfc_le`, `conjTranspose_mul_mul_le`,
  `posSemidef_of_isProj`, `isProj_le_one`, `re_trace_mul_le`;
* commutation and covariance (G3.4, G3.5): `commute_cfc`, `cfc_unitary_conj`, `cfc_reindex`,
  `cfc_kronecker_one`, `cfc_one_kronecker`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Indefinite.TC

noncomputable section

section Basic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The finite spectrum and the explicit formula -/

/-- Every function is continuous on the (finite) real spectrum of a complex matrix. Pass it to
discharge the continuity side conditions of Mathlib's `cfc` lemmas (`cfc_mul`, `cfc_add`,
`cfc_sum`, `cfc_mono`, `cfc_inv`, …). -/
theorem continuousOn_spectrum (f : ℝ → ℝ) (A : Matrix n n ℂ) :
    ContinuousOn f (spectrum ℝ A) :=
  A.finite_real_spectrum.continuousOn f

/-- `cfc f A` is Hermitian (when `A` is not Hermitian it is `0`). -/
theorem cfc_isHermitian (f : ℝ → ℝ) (A : Matrix n n ℂ) : (cfc f A).IsHermitian :=
  (cfc_predicate f A : IsSelfAdjoint (cfc f A))

/-- `(cfc f A)ᴴ = cfc f A`. -/
@[simp] theorem cfc_conjTranspose (f : ℝ → ℝ) (A : Matrix n n ℂ) : (cfc f A)ᴴ = cfc f A :=
  (cfc_isHermitian f A).eq

/-- **Explicit formula** (`Matrix.IsHermitian.cfc_eq`): `cfc f A = U diag(f ∘ λ) Uᴴ`, where
`U = hA.eigenvectorUnitary` and `λ = hA.eigenvalues`. -/
theorem cfc_eq_conj_diagonal {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- The trace of `cfc f A` is the sum of `f` over the eigenvalues (with multiplicity). -/
theorem trace_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  have hU : ((hA.eigenvectorUnitary : Matrix n n ℂ))ᴴ * (hA.eigenvectorUnitary : Matrix n n ℂ) =
      1 :=
    Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  rw [cfc_eq_conj_diagonal hA f, Matrix.trace_mul_cycle, hU, Matrix.one_mul,
    Matrix.trace_diagonal]

/-! ### Algebra without side conditions (G3.1) -/

/-- `cfc f A * cfc g A = cfc (f g) A`, with no side condition. -/
theorem cfc_mul_cfc (f g : ℝ → ℝ) (A : Matrix n n ℂ) :
    cfc f A * cfc g A = cfc (fun x => f x * g x) A :=
  (cfc_mul f g A (continuousOn_spectrum f A) (continuousOn_spectrum g A)).symm

/-- `cfc f A + cfc g A = cfc (f + g) A`, with no side condition. -/
theorem cfc_add_cfc (f g : ℝ → ℝ) (A : Matrix n n ℂ) :
    cfc f A + cfc g A = cfc (fun x => f x + g x) A :=
  (cfc_add (a := A) f g (continuousOn_spectrum f A) (continuousOn_spectrum g A)).symm

/-- `cfc f A - cfc g A = cfc (f - g) A`, with no side condition. -/
theorem cfc_sub_cfc (f g : ℝ → ℝ) (A : Matrix n n ℂ) :
    cfc f A - cfc g A = cfc (fun x => f x - g x) A :=
  (cfc_sub f g A (continuousOn_spectrum f A) (continuousOn_spectrum g A)).symm

/-- `cfc id A = A` for Hermitian `A`. -/
theorem cfc_id_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) : cfc (fun x : ℝ => x) A = A :=
  cfc_id' ℝ A hA.isSelfAdjoint

/-- A constant function gives a scalar matrix: `cfc (fun _ => c) A = c · 1` for Hermitian `A`. -/
theorem cfc_const_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) :
    cfc (fun _ : ℝ => c) A = (c : ℂ) • (1 : Matrix n n ℂ) := by
  rw [cfc_const c A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) c (1 : Matrix n n ℂ)

/-- **Composition**: `cfc g (cfc f A) = cfc (g ∘ f) A` for Hermitian `A` (for instance
`√G_B = cfc pf L` with `G_B = 1 + L`, and `I + Z = p(L) p(D)` with `D = cfc (clip − μ) L`). -/
theorem cfc_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc g (cfc f A) = cfc (fun x => g (f x)) A :=
  (cfc_comp g f A hA.isSelfAdjoint ((A.finite_real_spectrum.image f).continuousOn g)
    (continuousOn_spectrum f A)).symm

/-- `cfc f (1 + A) = cfc (fun x => f (1 + x)) A` for Hermitian `A` (for instance
`√G_B = cfc pf L` with `G_B = 1 + L`, and `(1 + X)⁻¹ = cfc (fun x => (1 + x)⁻¹) X`). -/
theorem cfc_one_add {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f (1 + A) = cfc (fun x => f (1 + x)) A := by
  have h : (1 : Matrix n n ℂ) + A = cfc (fun x : ℝ => 1 + x) A := by
    rw [← cfc_add_cfc, cfc_const_eq hA, cfc_id_eq hA, Complex.ofReal_one, one_smul]
  rw [h, cfc_cfc hA]

/-! ### Loewner order, spectrum and norm (G3.2, G3.3, G2) -/

/-- **Loewner upper bounds and the spectrum.** For Hermitian `A`, `A ≤ c · 1` iff every
eigenvalue is at most `c`. -/
theorem le_smul_one_iff {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) :
    A ≤ (c : ℂ) • (1 : Matrix n n ℂ) ↔ ∀ x ∈ spectrum ℝ A, x ≤ c := by
  have h := le_algebraMap_iff_spectrum_le (r := c) (a := A) hA.isSelfAdjoint
  rw [Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  exact h

/-- **Loewner lower bounds and the spectrum.** For Hermitian `A`, `c · 1 ≤ A` iff every
eigenvalue is at least `c`. -/
theorem smul_one_le_iff {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) :
    (c : ℂ) • (1 : Matrix n n ℂ) ≤ A ↔ ∀ x ∈ spectrum ℝ A, c ≤ x := by
  have h := algebraMap_le_iff_le_spectrum (r := c) (a := A) hA.isSelfAdjoint
  rw [Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  exact h

/-- **G3.3.** A norm bound confines the spectrum of a Hermitian matrix: `‖L‖ ≤ c` gives
`spectrum ℝ L ⊆ [-c, c]` (UB F1–F4: `spec X ⊆ [-1/4, 1/4]` from `‖X‖ ≤ 1/4`). -/
theorem spectrum_subset_Icc {L : Matrix n n ℂ} (hL : L.IsHermitian) {c : ℝ} (h : ‖L‖ ≤ c) :
    spectrum ℝ L ⊆ Set.Icc (-c) c := by
  intro x hx
  rw [hL.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact abs_le.1 ((isHermitian_abs_eigenvalues_le_norm hL i).trans h)

/-- The spectrum of a positive semidefinite matrix is nonnegative. -/
theorem spectrum_nonneg_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∀ x ∈ spectrum ℝ A, 0 ≤ x := fun _ hx =>
  spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hA) hx

/-- The spectrum of a positive definite matrix is positive. -/
theorem spectrum_pos_of_posDef {A : Matrix n n ℂ} (hA : A.PosDef) :
    ∀ x ∈ spectrum ℝ A, 0 < x := by
  intro x hx
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hA.eigenvalues_pos i

/-- **G3.2 (monotonicity).** If `f ≤ g` on the spectrum then `cfc f A ≤ cfc g A` (no Hermitian
hypothesis: otherwise both sides are `0`). -/
theorem cfc_le_cfc_of_le {A : Matrix n n ℂ} {f g : ℝ → ℝ}
    (h : ∀ x ∈ spectrum ℝ A, f x ≤ g x) : cfc f A ≤ cfc g A :=
  cfc_mono h (continuousOn_spectrum f A) (continuousOn_spectrum g A)

/-- A function that is nonnegative on the spectrum gives a positive semidefinite matrix. -/
theorem cfc_posSemidef {A : Matrix n n ℂ} {f : ℝ → ℝ} (h : ∀ x ∈ spectrum ℝ A, 0 ≤ f x) :
    (cfc f A).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.1 (cfc_nonneg h)

/-- **G3.3 (norm).** `‖cfc f A‖ ≤ c` as soon as `|f| ≤ c` on the spectrum (`0 ≤ c` is needed for
an empty index type). -/
theorem norm_cfc_le {A : Matrix n n ℂ} {f : ℝ → ℝ} {c : ℝ}
    (h : ∀ x ∈ spectrum ℝ A, |f x| ≤ c) (hc : 0 ≤ c) : ‖cfc f A‖ ≤ c :=
  _root_.norm_cfc_le hc fun x hx => by simpa [Real.norm_eq_abs] using h x hx

omit [DecidableEq n] in
/-- **G2 (congruence is monotone).** `A ≤ B` gives `Tᴴ A T ≤ Tᴴ B T` for any rectangular `T`
(for instance `Tᴴ (K ⊗ 1) T ≤ Tᴴ (K' ⊗ 1) T`, with `kronecker_one_le_kronecker_one`). -/
theorem conjTranspose_mul_mul_le {m : Type*} [Fintype m] {A B : Matrix n n ℂ} (h : A ≤ B)
    (T : Matrix n m ℂ) : Tᴴ * A * T ≤ Tᴴ * B * T := by
  rw [Matrix.le_iff] at h ⊢
  have h' := h.conjTranspose_mul_mul_same T
  rwa [Matrix.mul_sub, Matrix.sub_mul] at h'

omit [DecidableEq n] in
/-- An orthogonal projection (Hermitian idempotent) is positive semidefinite. -/
theorem posSemidef_of_isProj {P : Matrix n n ℂ} (hP : P.IsHermitian) (hPP : P * P = P) :
    P.PosSemidef := by
  have h : P = Pᴴ * P := by rw [hP.eq, hPP]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self P

/-- An orthogonal projection lies below the identity (LC C30 step 2: `0 ⪯ PKP ⪯ P ⪯ I`). -/
theorem isProj_le_one {P : Matrix n n ℂ} (hP : P.IsHermitian) (hPP : P * P = P) : P ≤ 1 := by
  rw [Matrix.le_iff]
  refine posSemidef_of_isProj (Matrix.isHermitian_one.sub hP) ?_
  rw [sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]

/-- **G2 (trace against a positive weight is monotone).** For `ω ⪰ 0` and `A ≤ B`,
`re Tr(ω A) ≤ re Tr(ω B)` (write `ω = √ω √ω`; used for `ptExp_mono` and pinching–Jensen). -/
theorem re_trace_mul_le {ω A B : Matrix n n ℂ} (hω : ω.PosSemidef) (h : A ≤ B) :
    (ω * A).trace.re ≤ (ω * B).trace.re := by
  obtain ⟨X, hXh, hsq⟩ : ∃ X : Matrix n n ℂ, Xᴴ = X ∧ X * X = ω := by
    refine ⟨cfc Real.sqrt ω, cfc_conjTranspose _ _, ?_⟩
    rw [cfc_mul_cfc]
    conv_rhs => rw [← cfc_id_eq hω.isHermitian]
    exact cfc_congr fun x hx => Real.mul_self_sqrt (spectrum_nonneg_of_posSemidef hω x hx)
  have hBA : (B - A).PosSemidef := Matrix.le_iff.1 h
  have h1 : 0 ≤ (X * (B - A) * Xᴴ).trace := (hBA.mul_mul_conjTranspose_same X).trace_nonneg
  have h2 : (ω * (B - A)).trace = (X * (B - A) * Xᴴ).trace := by
    rw [← hsq, hXh, Matrix.mul_assoc, Matrix.trace_mul_comm]
  have h3 : (ω * (B - A)).trace = (ω * B).trace - (ω * A).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub]
  have h4 := (Complex.nonneg_iff.1 h1).1
  rw [← h2, h3, Complex.sub_re] at h4
  linarith

/-! ### Commutation and covariance (G3.4, G3.5) -/

/-- **G3.4.** Whatever commutes with `A` commutes with every `cfc f A` (no Hermitian hypothesis). -/
theorem commute_cfc {A B : Matrix n n ℂ} (hB : Commute B A) (f : ℝ → ℝ) :
    Commute B (cfc f A) :=
  (hB.symm.cfc_real f).symm

namespace TCFunCalcAAux

/-- Continuous star algebra homomorphisms between matrix algebras commute with `cfc` on Hermitian
matrices (`StarAlgHomClass.map_cfc`). -/
theorem map_cfc_aux {m F : Type*} [Fintype m] [DecidableEq m]
    [FunLike F (Matrix n n ℂ) (Matrix m m ℂ)] [AlgHomClass F ℝ (Matrix n n ℂ) (Matrix m m ℂ)]
    [StarHomClass F (Matrix n n ℂ) (Matrix m m ℂ)] (φ : F) (hφ : Continuous φ) (f : ℝ → ℝ)
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : φ (cfc f A) = cfc f (φ A) :=
  StarAlgHomClass.map_cfc (S := ℝ) φ f A (continuousOn_spectrum f A) hφ hA.isSelfAdjoint
    (hA.isSelfAdjoint.map φ)

end TCFunCalcAAux

/-- **G3.5 (unitary covariance).** `cfc f (U A Uᴴ) = U (cfc f A) Uᴴ` for unitary `U` (no Hermitian
hypothesis: if `A` is not Hermitian, neither is `U A Uᴴ`, and both sides are `0`). -/
theorem cfc_unitary_conj {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (f : ℝ → ℝ)
    (A : Matrix n n ℂ) : cfc f (U * A * Uᴴ) = U * cfc f A * Uᴴ := by
  by_cases hA : A.IsHermitian
  · have hφ : ∀ X : Matrix n n ℂ,
        Unitary.conjStarAlgAut ℝ (Matrix n n ℂ) ⟨U, hU⟩ X = U * X * Uᴴ := fun X => rfl
    have hcont : Continuous (Unitary.conjStarAlgAut ℝ (Matrix n n ℂ) ⟨U, hU⟩) := by
      have e : ((Unitary.conjStarAlgAut ℝ (Matrix n n ℂ) ⟨U, hU⟩ :
          Matrix n n ℂ ≃⋆ₐ[ℝ] Matrix n n ℂ) : Matrix n n ℂ → Matrix n n ℂ) =
          fun X => U * X * Uᴴ := funext hφ
      rw [e]
      exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    have h := TCFunCalcAAux.map_cfc_aux (Unitary.conjStarAlgAut ℝ (Matrix n n ℂ) ⟨U, hU⟩)
      hcont f hA
    rw [hφ, hφ] at h
    exact h.symm
  · have hUU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
    have hA' : ¬ IsSelfAdjoint (U * A * Uᴴ) := by
      intro h
      apply hA
      have h2 := Matrix.isHermitian_conjTranspose_mul_mul U
        (show (U * A * Uᴴ).IsHermitian from h)
      have e : Uᴴ * (U * A * Uᴴ) * U = A := by
        simp only [← Matrix.mul_assoc, hUU, Matrix.one_mul]
        rw [Matrix.mul_assoc, hUU, Matrix.mul_one]
      rwa [e] at h2
    have hA'' : ¬ IsSelfAdjoint A := fun h => hA h
    rw [cfc_apply_of_not_predicate _ hA', cfc_apply_of_not_predicate _ hA'', Matrix.mul_zero,
      Matrix.zero_mul]

end Basic

section Registers

variable {n m w : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype w] [DecidableEq w]

namespace TCFunCalcAAux

/-- Reindexing as a star algebra homomorphism. -/
def reindexStarAlgHom (e : n ≃ m) : Matrix n n ℂ →⋆ₐ[ℝ] Matrix m m ℂ where
  toAlgHom := (Matrix.reindexAlgEquiv ℝ ℂ e).toAlgHom
  map_star' X := (Matrix.conjTranspose_reindex e e X).symm

theorem reindexStarAlgHom_apply (e : n ≃ m) (X : Matrix n n ℂ) :
    reindexStarAlgHom e X = Matrix.reindex e e X :=
  rfl

theorem continuous_reindexStarAlgHom (e : n ≃ m) : Continuous (reindexStarAlgHom e) := by
  have h : (reindexStarAlgHom e : Matrix n n ℂ → Matrix m m ℂ) =
      fun X => Matrix.reindex e e X :=
    funext fun X => rfl
  rw [h]
  exact continuous_id.matrix_reindex e e

/-- `X ↦ X ⊗ₖ 1` as a star algebra homomorphism. -/
def kroneckerOneStarAlgHom : Matrix n n ℂ →⋆ₐ[ℝ] Matrix (n × w) (n × w) ℂ where
  toFun X := X ⊗ₖ (1 : Matrix w w ℂ)
  map_one' := Matrix.one_kronecker_one
  map_mul' X Y := by
    show (X * Y) ⊗ₖ (1 : Matrix w w ℂ) =
      X ⊗ₖ (1 : Matrix w w ℂ) * Y ⊗ₖ (1 : Matrix w w ℂ)
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  map_zero' := Matrix.zero_kronecker _
  map_add' X Y := Matrix.add_kronecker _ _ _
  commutes' r := by
    show (algebraMap ℝ (Matrix n n ℂ) r) ⊗ₖ (1 : Matrix w w ℂ) =
      algebraMap ℝ (Matrix (n × w) (n × w) ℂ) r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker,
      Matrix.one_kronecker_one]
  map_star' X := by
    show (star X) ⊗ₖ (1 : Matrix w w ℂ) = star (X ⊗ₖ (1 : Matrix w w ℂ))
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem kroneckerOneStarAlgHom_apply (X : Matrix n n ℂ) :
    (kroneckerOneStarAlgHom (w := w)) X = X ⊗ₖ (1 : Matrix w w ℂ) :=
  rfl

theorem continuous_kroneckerOneStarAlgHom :
    Continuous (kroneckerOneStarAlgHom (n := n) (w := w)) := by
  have h : (kroneckerOneStarAlgHom (n := n) (w := w) :
      Matrix n n ℂ → Matrix (n × w) (n × w) ℂ) = fun X => X ⊗ₖ (1 : Matrix w w ℂ) :=
    funext fun X => rfl
  rw [h]
  refine continuous_matrix fun p q => ?_
  show Continuous fun X : Matrix n n ℂ => X p.1 q.1 * (1 : Matrix w w ℂ) p.2 q.2
  exact (continuous_id.matrix_elem p.1 q.1).mul continuous_const

/-- `X ↦ 1 ⊗ₖ X` as a star algebra homomorphism. -/
def oneKroneckerStarAlgHom : Matrix n n ℂ →⋆ₐ[ℝ] Matrix (w × n) (w × n) ℂ where
  toFun X := (1 : Matrix w w ℂ) ⊗ₖ X
  map_one' := Matrix.one_kronecker_one
  map_mul' X Y := by
    show (1 : Matrix w w ℂ) ⊗ₖ (X * Y) =
      (1 : Matrix w w ℂ) ⊗ₖ X * (1 : Matrix w w ℂ) ⊗ₖ Y
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  map_zero' := Matrix.kronecker_zero _
  map_add' X Y := Matrix.kronecker_add _ _ _
  commutes' r := by
    show (1 : Matrix w w ℂ) ⊗ₖ (algebraMap ℝ (Matrix n n ℂ) r) =
      algebraMap ℝ (Matrix (w × n) (w × n) ℂ) r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.kronecker_smul,
      Matrix.one_kronecker_one]
  map_star' X := by
    show (1 : Matrix w w ℂ) ⊗ₖ (star X) = star ((1 : Matrix w w ℂ) ⊗ₖ X)
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem oneKroneckerStarAlgHom_apply (X : Matrix n n ℂ) :
    (oneKroneckerStarAlgHom (w := w)) X = (1 : Matrix w w ℂ) ⊗ₖ X :=
  rfl

theorem continuous_oneKroneckerStarAlgHom :
    Continuous (oneKroneckerStarAlgHom (n := n) (w := w)) := by
  have h : (oneKroneckerStarAlgHom (n := n) (w := w) :
      Matrix n n ℂ → Matrix (w × n) (w × n) ℂ) = fun X => (1 : Matrix w w ℂ) ⊗ₖ X :=
    funext fun X => rfl
  rw [h]
  refine continuous_matrix fun p q => ?_
  show Continuous fun X : Matrix n n ℂ => (1 : Matrix w w ℂ) p.1 q.1 * X p.2 q.2
  exact continuous_const.mul (continuous_id.matrix_elem p.2 q.2)

end TCFunCalcAAux

/-- **Covariance under reindexing** (register bookkeeping):
`cfc f (reindex e e A) = reindex e e (cfc f A)`. -/
theorem cfc_reindex (e : n ≃ m) (f : ℝ → ℝ) (A : Matrix n n ℂ) :
    cfc f (Matrix.reindex e e A) = Matrix.reindex e e (cfc f A) := by
  by_cases hA : A.IsHermitian
  · have h := TCFunCalcAAux.map_cfc_aux (TCFunCalcAAux.reindexStarAlgHom e)
      (TCFunCalcAAux.continuous_reindexStarAlgHom e) f hA
    rw [TCFunCalcAAux.reindexStarAlgHom_apply, TCFunCalcAAux.reindexStarAlgHom_apply] at h
    exact h.symm
  · have hA' : ¬ IsSelfAdjoint (Matrix.reindex e e A) := by
      intro h
      apply hA
      have h2 : (A.submatrix e.symm e.symm).IsHermitian := h
      exact (Matrix.isHermitian_submatrix_equiv e.symm).1 h2
    have hA'' : ¬ IsSelfAdjoint A := fun h => hA h
    rw [cfc_apply_of_not_predicate _ hA', cfc_apply_of_not_predicate _ hA'']
    exact (map_zero (TCFunCalcAAux.reindexStarAlgHom e)).symm

/-- **A function of an operator acting on one register**: `cfc f (A ⊗ 1) = cfc f A ⊗ 1` (for
instance `√(Rᴴ R) = √G ⊗ 1` when `Rᴴ R = G ⊗ₖ 1`). No hypothesis: for empty `w` both sides are
matrices over an empty index type. -/
theorem cfc_kronecker_one (f : ℝ → ℝ) (A : Matrix n n ℂ) :
    cfc f (A ⊗ₖ (1 : Matrix w w ℂ)) = cfc f A ⊗ₖ (1 : Matrix w w ℂ) := by
  by_cases hA : A.IsHermitian
  · have h := TCFunCalcAAux.map_cfc_aux (TCFunCalcAAux.kroneckerOneStarAlgHom (w := w))
      TCFunCalcAAux.continuous_kroneckerOneStarAlgHom f hA
    rw [TCFunCalcAAux.kroneckerOneStarAlgHom_apply,
      TCFunCalcAAux.kroneckerOneStarAlgHom_apply] at h
    exact h.symm
  · rcases isEmpty_or_nonempty w with hw | ⟨⟨a⟩⟩
    · ext ⟨_, x⟩ _
      exact hw.elim x
    · have hA' : ¬ IsSelfAdjoint (A ⊗ₖ (1 : Matrix w w ℂ)) := by
        intro h
        apply hA
        refine Matrix.IsHermitian.ext fun i j => ?_
        have h2 := (show (A ⊗ₖ (1 : Matrix w w ℂ)).IsHermitian from h).apply (i, a) (j, a)
        simpa [Matrix.kroneckerMap_apply] using h2
      have hA'' : ¬ IsSelfAdjoint A := fun h => hA h
      rw [cfc_apply_of_not_predicate _ hA', cfc_apply_of_not_predicate _ hA'',
        Matrix.zero_kronecker]

/-- `cfc f (1 ⊗ A) = 1 ⊗ cfc f A` (for instance `(1 ⊗ σ_N)^{±1/2} = 1 ⊗ σ_N^{±1/2}`). -/
theorem cfc_one_kronecker (f : ℝ → ℝ) (A : Matrix n n ℂ) :
    cfc f ((1 : Matrix w w ℂ) ⊗ₖ A) = (1 : Matrix w w ℂ) ⊗ₖ cfc f A := by
  by_cases hA : A.IsHermitian
  · have h := TCFunCalcAAux.map_cfc_aux (TCFunCalcAAux.oneKroneckerStarAlgHom (w := w))
      TCFunCalcAAux.continuous_oneKroneckerStarAlgHom f hA
    rw [TCFunCalcAAux.oneKroneckerStarAlgHom_apply,
      TCFunCalcAAux.oneKroneckerStarAlgHom_apply] at h
    exact h.symm
  · rcases isEmpty_or_nonempty w with hw | ⟨⟨a⟩⟩
    · ext ⟨x, _⟩ _
      exact hw.elim x
    · have hA' : ¬ IsSelfAdjoint ((1 : Matrix w w ℂ) ⊗ₖ A) := by
        intro h
        apply hA
        refine Matrix.IsHermitian.ext fun i j => ?_
        have h2 := (show ((1 : Matrix w w ℂ) ⊗ₖ A).IsHermitian from h).apply (a, i) (a, j)
        simpa [Matrix.kroneckerMap_apply] using h2
      have hA'' : ¬ IsSelfAdjoint A := fun h => hA h
      rw [cfc_apply_of_not_predicate _ hA', cfc_apply_of_not_predicate _ hA'',
        Matrix.kronecker_zero]

end Registers

end

end Indefinite.TC
