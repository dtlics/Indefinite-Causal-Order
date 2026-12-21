import Indefinite.Selector
import Indefinite.TCDiamondOps
import Indefinite.TCFunCalc

/-!
# Mixed-unitary channels, part A: definitions and algebra (`TDMixedUnitaryA`)

Tier D.  First half of the module `TDMixedUnitary`, which formalizes the gaps **TD-20**,
**TD-23** and **TD-24** of the coverage audit (coverage review, section "Gaps", module
`TDMixedUnitary`).  This file holds the definitions and the algebra that needs no analysis; the
paper's claims are stated in `TDMixedUnitary`.  Tier D part 2 (TD-21, TD-22, TD-25, TD-26) reuses
`IsMixedUnitary`, `IsUnitaryMixture`, `mixedUnitaryKraus` and `uniformKraus`.

## Paper (`readypaper/sections/force.tex`, Appendix B)

* `sec:both`, `force.tex:97-100`: "Take `X,Y,Z` to be the leading `n×n` blocks of independent
  Haar unitaries of size `2n`. Each mean in the table is a contraction. To realize it, replace
  every singular value `s` by `s ± i√(1-s²)` with one shared fair sign."
* `sec:completion`, `force.tex:462-463`: "To realize the channels by mixtures of unitaries,
  dephase `⊥` against the live paths by a random sign." (the steps that follow are composed).
* `force.tex:476-478`: "Let `E` have Kraus operators `|1⟩⟨0| ⊗ A_i` and `|0⟩⟨1| ⊗ B_j`. Measure
  the selector qubit, call the indicated box and flip the selector. If both boxes are mixed
  unitary, so is `E`, by dephasing and using controlled unitaries."
* `force.tex:494-495`: "Uniform mixtures suffice by continuity, since repetitions approximate any
  weights."

## Conventions

* Matrices live on a finite type `X : Type` (`[Fintype X] [DecidableEq X]`).  A channel is a
  Kraus family `A : I → Matrix X X ℂ` over a finite index type with `∑ i, (A i)ᴴ * A i = 1`; its
  map is QIT's `MatrixMap.ofKraus A` and its channel ICO's `krausChannel A hA`, as in the frozen
  statements (`QueryCost.lean`, mirrored in `TCBase`).
* `unitaryConj U` is the map `ρ ↦ U ρ Uᴴ` (`unitaryConj_apply`).
* **Mixed unitary.**  `IsUnitaryMixture w U Φ` says that the weights `w : κ → ℝ` are a
  probability vector and `Φ = ∑ₖ wₖ Uₖ (·) Uₖᴴ` for the unitaries `U : κ → unitaryGroup X ℂ`;
  `IsMixedUnitary Φ` says that such data exist for some finite index type `κ : Type`, i.e. `Φ` is
  a finite convex combination of unitary conjugations.  Every finite mixture can be indexed by a
  `Fin N`, so asking `κ : Type` loses nothing.  Both are predicates on the linear map, so they do
  not depend on the Kraus family that presents a channel.
* `mixedUnitaryKraus w U` is the Kraus family `√wₖ Uₖ` of a mixture (complete when `w` is a
  probability vector: `mixedUnitaryKraus_complete`), and `uniformKraus U` is the Kraus family
  `Uₖ/√K` of the uniform mixture `(1/K) ∑ₖ Uₖ (·) Uₖᴴ` of `U : Fin K → unitaryGroup X ℂ`
  (complete for `K ≥ 1`, written `[NeZero K]`: `uniformKraus_complete`).
* **Contractions.**  `IsContraction M` is `Mᴴ M ≤ 1` in the Loewner order (`MatrixOrder`),
  equivalently `‖M‖ ≤ 1` in the operator norm.  The modulus `matAbs M = √(Mᴴ M)` (eigenvalues: the
  singular values `s` of `M`) and the defect `matDefect M = √(1 - Mᴴ M)` (eigenvalues
  `√(1 - s²)`) are the real functional calculus `cfc` of the Hermitian matrix `Mᴴ M` (conventions
  of `TCFunCalcA`).  For the fair sign `σ` (`signOf : Bool → ℂ`, `true ↦ +1`, `false ↦ -1`) the
  realisation is `signRealization W M σ = W (|M| + σ i √(1 - |M|²))`; with the polar decomposition
  `M = W |M|` this replaces every singular value `s` of `M` by `s + σ i √(1 - s²)`
  (`TDMixedUnitary.signRealization_of_svd`).
* **Selector** (conventions of `Selector.lean`): selector ⊗ target is `n ⊕ n`, `inl` = selector
  `0`; `selectorKraus A B` has the Kraus operators `|1⟩⟨0| ⊗ A_i` and `|0⟩⟨1| ⊗ B_j`.  Here
  `selFlip = X ⊗ 1`, `selPhase s = Z^s ⊗ 1` (`Z^false = 1`, `Z^true = Z`),
  `ctrlUnitary U V = |0⟩⟨0| ⊗ U + |1⟩⟨1| ⊗ V`, and
  `selectorUnitary U V s = selFlip · ctrlUnitary U V · selPhase s` (bundled as an element of the
  unitary group; `selFlip_mem`, `selPhase_mem`, `ctrlUnitary_mem`).

## Contents

* `unitaryConj`, `unitaryConj_apply`; `IsUnitaryMixture`, `IsMixedUnitary`,
  `IsUnitaryMixture.isMixedUnitary`, `isMixedUnitary_unitaryConj`, `IsMixedUnitary.comp`.
* `mixedUnitaryKraus`, `mixedUnitaryKraus_complete`, `ofKraus_mixedUnitaryKraus`,
  `isUnitaryMixture_mixedUnitaryKraus`, `IsUnitaryMixture.eq_ofKraus`; `uniformKraus`,
  `uniformKraus_complete`, `uniformKraus_eq_mixedUnitaryKraus`, `isUnitaryMixture_uniformKraus`,
  `isMixedUnitary_uniformKraus`.
* `IsContraction`, `matAbs`, `matDefect`, `signOf`, `signRealization`.
* `selFlip`, `selPhase`, `ctrlUnitary`, `selFlip_mem`, `selPhase_mem`, `ctrlUnitary_mem`,
  `selectorUnitary`, `selectorUnitary_coe`.

## Proof routes

* `mixedUnitaryKraus_complete`: `(c • U)ᴴ (c • U) = (star c * c) • (Uᴴ U)` (`conjTranspose_smul`,
  `Matrix.smul_mul`, `Matrix.mul_smul`, `smul_smul`), `Uᴴ U = 1` (`Unitary.star_mul_self_of_mem`),
  `star c * c = wₖ` for `c = √wₖ` (`Complex.conj_ofReal`, `Real.mul_self_sqrt`), then
  `∑ₖ wₖ • 1 = 1` (`Finset.sum_smul`, `Complex.ofReal_sum`).  `uniformKraus_complete` follows
  from it and `uniformKraus_eq_mixedUnitaryKraus` (`Real.sqrt_inv`, `Complex.ofReal_inv`), with
  `∑ₖ 1/K = 1` for `K ≠ 0`.
* `ofKraus_mixedUnitaryKraus`: `LinearMap.ext`, `TC.ofKraus_apply`, `unitaryConj_apply`,
  `LinearMap.sum_apply`, `LinearMap.smul_apply`; each term `(c • U) ρ (c • U)ᴴ = (c * star c) • U ρ Uᴴ`.
* `IsMixedUnitary.comp`: the product index `κ × λ`, weights `wₖ vₗ`, unitaries `Uₖ Vₗ`
  (`unitaryConj (U V) = unitaryConj U ∘ unitaryConj V`), and `Finset.sum_mul_sum`.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT
open ICO.EmbeddingChannels (krausChannel)

namespace Indefinite.TD

noncomputable section

/-! ### Mixed-unitary maps -/

section MixedUnitary

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Conjugation by `U`: the map `ρ ↦ U ρ Uᴴ`, the Kraus map with the single Kraus operator `U`.
For a unitary `U` this is the unitary channel of `U` (the paper's "unitary" box, `force.tex:462`,
`force.tex:478`, `force.tex:496`). -/
def unitaryConj (U : Matrix X X ℂ) : MatrixMap X X :=
  MatrixMap.ofKraus (fun _ : Unit => U)

/-- `unitaryConj U ρ = U ρ Uᴴ`. -/
theorem unitaryConj_apply (U ρ : Matrix X X ℂ) : unitaryConj U ρ = U * ρ * Uᴴ := by
  rw [unitaryConj, TC.ofKraus_apply, Fintype.sum_unique]

/-- **A mixture of unitaries with given data** (`force.tex:462`, "mixtures of unitaries";
`force.tex:478`, "mixed unitary"): the weights `w` form a probability vector and
`Φ = ∑ₖ wₖ Uₖ (·) Uₖᴴ`.  The real weights act on maps through `ℝ → ℂ`. -/
def IsUnitaryMixture {κ : Type} [Fintype κ] (w : κ → ℝ) (U : κ → Matrix.unitaryGroup X ℂ)
    (Φ : MatrixMap X X) : Prop :=
  (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ Φ = ∑ k, (w k : ℂ) • unitaryConj (U k : Matrix X X ℂ)

/-- **Mixed unitary** (`force.tex:476-478`: "If both boxes are mixed unitary, so is `E`";
`force.tex:462`: "To realize the channels by mixtures of unitaries"; `force.tex:496`:
"uniform mixtures of unitaries"): `Φ` is a finite convex combination `∑ₖ wₖ Uₖ (·) Uₖᴴ` of
unitary conjugations, for some finite index type `κ`, probability weights `w` and unitaries `U`.
It is a predicate on the linear map, so for a channel given by a Kraus family `A` it reads
`IsMixedUnitary (MatrixMap.ofKraus A)` and does not depend on the Kraus family. -/
def IsMixedUnitary (Φ : MatrixMap X X) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (w : κ → ℝ) (U : κ → Matrix.unitaryGroup X ℂ),
    IsUnitaryMixture w U Φ

/-- A mixture with explicit data is mixed unitary. -/
theorem IsUnitaryMixture.isMixedUnitary {κ : Type} [Fintype κ] {w : κ → ℝ}
    {U : κ → Matrix.unitaryGroup X ℂ} {Φ : MatrixMap X X} (h : IsUnitaryMixture w U Φ) :
    IsMixedUnitary Φ :=
  ⟨κ, inferInstance, w, U, h⟩

/-- A single unitary channel is mixed unitary (one term with weight `1`; the steps "apply the
live unitaries and exchange paths 0 and 1" of `force.tex:466`). -/
theorem isMixedUnitary_unitaryConj (U : Matrix.unitaryGroup X ℂ) :
    IsMixedUnitary (unitaryConj (U : Matrix X X ℂ)) := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => U, fun _ => zero_le_one, ?_, ?_⟩
  · simp
  · simp

/-- Mixed-unitary maps are closed under composition (`force.tex:462-466`: the realisation of the
channels of the hard families is a sequence of mixed-unitary steps, "dephase `⊥` against the live
paths by a random sign ... depolarize ... rotate ... dephase again. Apply the live unitaries and
exchange paths 0 and 1").  Here `Φ ∘ₗ Ψ` applies `Ψ` first. -/
theorem IsMixedUnitary.comp {Φ Ψ : MatrixMap X X} (hΦ : IsMixedUnitary Φ)
    (hΨ : IsMixedUnitary Ψ) : IsMixedUnitary (Φ ∘ₗ Ψ) := by
  rcases hΦ with ⟨κ, _, w, U, hw0, hw1, rfl⟩
  rcases hΨ with ⟨ι, _, v, V, hv0, hv1, rfl⟩
  refine ⟨κ × ι, inferInstance, fun p => w p.1 * v p.2, fun p => U p.1 * V p.2,
    fun p => mul_nonneg (hw0 p.1) (hv0 p.2), ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hv1, mul_one]
    exact hw1
  · have hUV : ∀ (k : κ) (i : ι) (ρ : Matrix X X ℂ),
        unitaryConj (U k : Matrix X X ℂ) (unitaryConj (V i : Matrix X X ℂ) ρ) =
          unitaryConj ((U k * V i : Matrix.unitaryGroup X ℂ) : Matrix X X ℂ) ρ := by
      intro k i ρ
      have hmul : ((U k * V i : Matrix.unitaryGroup X ℂ) : Matrix X X ℂ) =
          (U k : Matrix X X ℂ) * (V i : Matrix X X ℂ) := rfl
      rw [hmul]
      simp only [unitaryConj_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    refine LinearMap.ext fun ρ => ?_
    calc
      ((∑ k, (w k : ℂ) • unitaryConj (U k : Matrix X X ℂ)) ∘ₗ
          (∑ i, (v i : ℂ) • unitaryConj (V i : Matrix X X ℂ))) ρ
          = ∑ k, (w k : ℂ) • unitaryConj (U k : Matrix X X ℂ)
              (∑ i, (v i : ℂ) • unitaryConj (V i : Matrix X X ℂ) ρ) := by
            rw [LinearMap.comp_apply, LinearMap.sum_apply]
            simp_rw [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply]
      _ = ∑ k, ∑ i, ((w k : ℂ) * (v i : ℂ)) •
              unitaryConj (U k : Matrix X X ℂ) (unitaryConj (V i : Matrix X X ℂ) ρ) := by
            simp_rw [map_sum, map_smul, Finset.smul_sum, smul_smul]
      _ = ∑ k, ∑ i, ((w k * v i : ℝ) : ℂ) •
              unitaryConj ((U k * V i : Matrix.unitaryGroup X ℂ) : Matrix X X ℂ) ρ := by
            simp_rw [Complex.ofReal_mul, hUV]
      _ = (∑ p : κ × ι, ((w p.1 * v p.2 : ℝ) : ℂ) •
              unitaryConj ((U p.1 * V p.2 : Matrix.unitaryGroup X ℂ) : Matrix X X ℂ)) ρ := by
            rw [LinearMap.sum_apply, Fintype.sum_prod_type]
            simp_rw [LinearMap.smul_apply]

/-! ### Kraus families of mixtures -/

/-- The Kraus family `√wₖ Uₖ` of the mixture `∑ₖ wₖ Uₖ (·) Uₖᴴ` (`ofKraus_mixedUnitaryKraus`). -/
def mixedUnitaryKraus {κ : Type} (w : κ → ℝ) (U : κ → Matrix.unitaryGroup X ℂ) :
    κ → Matrix X X ℂ :=
  fun k => ((Real.sqrt (w k) : ℝ) : ℂ) • (U k : Matrix X X ℂ)

/-- The Kraus family of a mixture with probability weights is complete. -/
theorem mixedUnitaryKraus_complete {κ : Type} [Fintype κ] (w : κ → ℝ)
    (U : κ → Matrix.unitaryGroup X ℂ) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) :
    ∑ k, (mixedUnitaryKraus w U k)ᴴ * mixedUnitaryKraus w U k = 1 := by
  have hterm : ∀ k, (mixedUnitaryKraus w U k)ᴴ * mixedUnitaryKraus w U k =
      (w k : ℂ) • (1 : Matrix X X ℂ) := by
    intro k
    have hU : (U k : Matrix X X ℂ)ᴴ * (U k : Matrix X X ℂ) = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.star_mul_self_of_mem (U k).2
    rw [mixedUnitaryKraus, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hU]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw0 k)]
  simp_rw [hterm]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_smul]

/-- The Kraus map of `√wₖ Uₖ` is `∑ₖ wₖ Uₖ (·) Uₖᴴ` (for nonnegative weights). -/
theorem ofKraus_mixedUnitaryKraus {κ : Type} [Fintype κ] (w : κ → ℝ)
    (U : κ → Matrix.unitaryGroup X ℂ) (hw0 : ∀ k, 0 ≤ w k) :
    MatrixMap.ofKraus (mixedUnitaryKraus w U) =
      ∑ k, (w k : ℂ) • unitaryConj (U k : Matrix X X ℂ) := by
  refine LinearMap.ext fun ρ => ?_
  rw [TC.ofKraus_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, unitaryConj_apply, mixedUnitaryKraus, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw0 k)]

/-- The channel of `mixedUnitaryKraus w U` is the mixture of the `U` with the weights `w`. -/
theorem isUnitaryMixture_mixedUnitaryKraus {κ : Type} [Fintype κ] (w : κ → ℝ)
    (U : κ → Matrix.unitaryGroup X ℂ) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) :
    IsUnitaryMixture w U (MatrixMap.ofKraus (mixedUnitaryKraus w U)) :=
  ⟨hw0, hw1, ofKraus_mixedUnitaryKraus w U hw0⟩

/-- A mixture is the Kraus map of `mixedUnitaryKraus`. -/
theorem IsUnitaryMixture.eq_ofKraus {κ : Type} [Fintype κ] {w : κ → ℝ}
    {U : κ → Matrix.unitaryGroup X ℂ} {Φ : MatrixMap X X} (h : IsUnitaryMixture w U Φ) :
    Φ = MatrixMap.ofKraus (mixedUnitaryKraus w U) :=
  h.2.2.trans (ofKraus_mixedUnitaryKraus w U h.1).symm

/-- The Kraus family `Uₖ/√K` of the **uniform mixture** `(1/K) ∑ₖ Uₖ (·) Uₖᴴ` of the unitaries
`U : Fin K → unitaryGroup X ℂ` (`force.tex:494-496`, "uniform mixtures of unitaries"; the same
family as in the audit sketch of TD-25). -/
def uniformKraus {K : ℕ} (U : Fin K → Matrix.unitaryGroup X ℂ) : Fin K → Matrix X X ℂ :=
  fun k => ((Real.sqrt K : ℝ) : ℂ)⁻¹ • (U k : Matrix X X ℂ)

/-- The uniform family of `K ≥ 1` unitaries is complete. -/
theorem uniformKraus_complete {K : ℕ} [NeZero K] (U : Fin K → Matrix.unitaryGroup X ℂ) :
    ∑ k, (uniformKraus U k)ᴴ * uniformKraus U k = 1 := by
  have hEq : uniformKraus U = mixedUnitaryKraus (fun _ => ((K : ℝ))⁻¹) U := by
    funext k
    simp [uniformKraus, mixedUnitaryKraus, Real.sqrt_inv, Complex.ofReal_inv]
  rw [hEq]
  refine mixedUnitaryKraus_complete (fun _ => ((K : ℝ))⁻¹) U
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg K)) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne K))]

/-- The uniform family is the mixture family with the weights `1/K`. -/
theorem uniformKraus_eq_mixedUnitaryKraus {K : ℕ} (U : Fin K → Matrix.unitaryGroup X ℂ) :
    uniformKraus U = mixedUnitaryKraus (fun _ => ((K : ℝ))⁻¹) U := by
  funext k
  simp [uniformKraus, mixedUnitaryKraus, Real.sqrt_inv, Complex.ofReal_inv]

/-- The uniform family presents the mixture of the `U` with the uniform weights `1/K`. -/
theorem isUnitaryMixture_uniformKraus {K : ℕ} [NeZero K] (U : Fin K → Matrix.unitaryGroup X ℂ) :
    IsUnitaryMixture (fun _ => ((K : ℝ))⁻¹) U (MatrixMap.ofKraus (uniformKraus U)) := by
  rw [uniformKraus_eq_mixedUnitaryKraus]
  refine isUnitaryMixture_mixedUnitaryKraus (fun _ => ((K : ℝ))⁻¹) U
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg K)) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne K))]

/-- A uniform mixture of unitaries is mixed unitary. -/
theorem isMixedUnitary_uniformKraus {K : ℕ} [NeZero K] (U : Fin K → Matrix.unitaryGroup X ℂ) :
    IsMixedUnitary (MatrixMap.ofKraus (uniformKraus U)) :=
  (isUnitaryMixture_uniformKraus U).isMixedUnitary

end MixedUnitary

/-! ### Contractions, modulus, defect and the sign realisation (TD-20) -/

section Contraction

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `M` is a **contraction** (`force.tex:98`, "Each mean in the table is a contraction"):
`Mᴴ M ≤ 1` in the Loewner order, equivalently `‖M‖ ≤ 1` in the operator norm. -/
def IsContraction (M : Matrix n n ℂ) : Prop :=
  Mᴴ * M ≤ 1

/-- The modulus `|M| = √(Mᴴ M)` (real functional calculus of the Hermitian matrix `Mᴴ M`); its
eigenvalues are the singular values `s` of `M` (`force.tex:99`). -/
def matAbs (M : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc Real.sqrt (Mᴴ * M)

/-- The defect `√(1 - |M|²) = √(1 - Mᴴ M)`: the function `s ↦ √(1 - s²)` of the singular values
(`force.tex:99`), as the function `x ↦ √(1 - x)` of `Mᴴ M`. -/
def matDefect (M : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => Real.sqrt (1 - x)) (Mᴴ * M)

/-- The fair sign `±1` of `σ : Bool` (`true ↦ +1`, `false ↦ -1`; `force.tex:100`, "one shared
fair sign"). -/
def signOf (σ : Bool) : ℂ :=
  if σ then 1 else -1

/-- The **sign realisation** `W (|M| + σ i √(1 - |M|²))` of `M` for the sign `σ` and a unitary
`W` with `M = W |M|` (`force.tex:99-100`: "replace every singular value `s` by `s ± i√(1-s²)`
with one shared fair sign"): the same sign `σ` is used for every singular value. -/
def signRealization (W M : Matrix n n ℂ) (σ : Bool) : Matrix n n ℂ :=
  W * (matAbs M + (signOf σ * Complex.I) • matDefect M)

end Contraction

/-! ### Selector unitaries (TD-23) -/

section Selector

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `X ⊗ 1` on selector ⊗ target (`n ⊕ n`, `inl` = selector `0`): flip the selector. -/
def selFlip : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks 0 1 1 0

/-- `Z^s ⊗ 1` on selector ⊗ target: the phase `-1` on selector `1` if `s = true`, the identity
if `s = false`.  The fair random choice of `s` dephases the selector (`force.tex:478`, "by
dephasing"). -/
def selPhase (s : Bool) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks 1 0 0 (if s then -1 else 1)

/-- The controlled unitary `|0⟩⟨0| ⊗ U + |1⟩⟨1| ⊗ V` (`force.tex:478`, "using controlled
unitaries"). -/
def ctrlUnitary (U V : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks U 0 0 V

/-- The selector flip `X ⊗ 1` is unitary (`force.tex:477`, "flip the selector"). -/
theorem selFlip_mem : (selFlip : Matrix (n ⊕ n) (n ⊕ n) ℂ) ∈ Matrix.unitaryGroup (n ⊕ n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, selFlip,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_one, mul_zero, mul_one, add_zero,
    zero_add, Matrix.fromBlocks_one]

/-- The selector phase `Z^s ⊗ 1` is unitary (`force.tex:478`, "by dephasing"). -/
theorem selPhase_mem (s : Bool) :
    (selPhase s : Matrix (n ⊕ n) (n ⊕ n) ℂ) ∈ Matrix.unitaryGroup (n ⊕ n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, selPhase,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  cases s <;> simp

/-- The controlled unitary `|0⟩⟨0| ⊗ U + |1⟩⟨1| ⊗ V` of two unitaries is unitary
(`force.tex:478`, "using controlled unitaries"). -/
theorem ctrlUnitary_mem (U V : Matrix.unitaryGroup n ℂ) :
    ctrlUnitary (U : Matrix n n ℂ) (V : Matrix n n ℂ) ∈ Matrix.unitaryGroup (n ⊕ n) ℂ := by
  have hU : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem U.2
  have hV : (V : Matrix n n ℂ) * (V : Matrix n n ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem V.2
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ctrlUnitary,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_zero, mul_zero, zero_mul, add_zero, zero_add, hU, hV,
    Matrix.fromBlocks_one]

/-- The unitary `(X ⊗ 1) · (|0⟩⟨0| ⊗ U + |1⟩⟨1| ⊗ V) · (Z^s ⊗ 1)` of the mixed-unitary
realisation of the selector channel (`force.tex:478`, "by dephasing and using controlled
unitaries"): dephase the selector by the random phase `Z^s`, apply `U` or `V` controlled by the
selector, and flip the selector. -/
def selectorUnitary (U V : Matrix.unitaryGroup n ℂ) (s : Bool) : Matrix.unitaryGroup (n ⊕ n) ℂ :=
  ⟨selFlip * ctrlUnitary (U : Matrix n n ℂ) (V : Matrix n n ℂ) * selPhase s,
    Submonoid.mul_mem _ (Submonoid.mul_mem _ selFlip_mem (ctrlUnitary_mem U V)) (selPhase_mem s)⟩

/-- The matrix of `selectorUnitary U V s` is `X_sel · (|0⟩⟨0| ⊗ U + |1⟩⟨1| ⊗ V) · Z_sel^s`
(`force.tex:478`). -/
theorem selectorUnitary_coe (U V : Matrix.unitaryGroup n ℂ) (s : Bool) :
    (selectorUnitary U V s : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
      selFlip * ctrlUnitary (U : Matrix n n ℂ) (V : Matrix n n ℂ) * selPhase s :=
  rfl

end Selector

end

end Indefinite.TD
