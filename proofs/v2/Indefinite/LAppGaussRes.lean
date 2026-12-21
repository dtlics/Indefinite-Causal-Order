import Indefinite.LAppGaussResA

/-!
# Gaussian resolution of the symmetric subspace: the compression `𝒯`

Tier C module `LAppGaussRes` (sub-project X7, including the Kadison–Schwarz inequality E10). The
first part (`LAppGaussResA`: the vectors `q(g)`, the scalar compression `gaussTs`, unitality,
covariance, the resolution of `Π_sym`) is imported and re-exported; consumers import only this
file.

**Paper.** Appendix D (`weights.tex`), subsection `app:gaussian-moments`: for a standard complex
Gaussian `g` and `q(g) = g^{⊗k}/√(k!)`,
`𝒯(f) = ∫ f(g) ⊗ |q(g)⟩⟨q(g)| dμ(g)` is a unital positive map (the compression of multiplication
operators to the symmetric space, `[harrow2013]`); it yields the moment table `eq:moments` and the
inverse-compression bound `eq:invcompression`
`0 ⪯ 𝒯(H⁻¹) - A⁻¹ ⪯ 2A⁻¹(𝒯(H²) - A²)A⁻¹`, `A = 𝒯(H)`. Appendix E (`sampling.tex`) uses the same
map with `D = gg†` (survivor sums `𝒯(D^T/n - I)`, the Pauli bound, the Gaussian measurement).

**Plan.** lower-bound appendix outline §5.1 (module `LAppGaussRes`), Def B.6, `[L16]` steps (2) and (7),
`[L17]` (pointwise integrals), `[H13](2)`, `[H22](5)`, `[H24](5)`, Part 3 item E10, flag FL10.
Tier C outline Part 5.6 (row `LAppGaussRes`) and Part 6 (X7).

## Names (plan → Lean)

All `LApp*` modules share the namespace `Indefinite.LApp`, so the plan's one-letter names are
replaced by distinctive ones:

| plan | here |
|---|---|
| `q k g` | `gaussQ k g` (occupation coordinates), `gaussQTensor k g` (tensor-power coordinates) |
| `T f` | `gaussT k f` (matrix-valued `f`), `gaussTs k F` (scalar `F`, center `ℂ`) |
| `T_one` | `gaussT_one`, `gaussTs_one` |
| `T_nonneg` | `gaussT_nonneg`, `gaussT_posSemidef` (also `gaussT_mono`) |
| `T_kadison` | `gaussT_kadison` (vector form `norm_gaussT_mulVec_sq_le`) |
| `norm_integral_tensor_conj_le` | `norm_integral_tensor_conj_le` |
| `T_equivariant` | `gaussT_comp_unitary`, `gaussTs_comp_unitary` |

## Conventions

* The center is a finite type `Z` (`ℂ^Z`); `𝒯(f)` acts on `ℂ^Z ⊗ Sym^k(ℂ^ι)`, indexed by
  `Z × TensorPowerProfile ι k` (center first, as `f g ⊗ₖ |q⟩⟨q|`).
* `𝒯(f)` is the entrywise integral: its `((z, n), (z', m))` entry is
  `∫ f(g)_{z z'} ⟨n|q(g)⟩ conj ⟨m|q(g)⟩ dμ(g)`; the `(z, z')` block is `gaussTs k (f · z z')`.
  Equalities that need integrals to split carry the hypothesis `GaussTIntegrable k f` (every entry
  of `f` is integrable against every entry of `|q⟩⟨q|`); measurable entries with a bound
  `C e^{s‖g‖²}(1 + ‖g‖²)^m`, `s < 1`, qualify (`gaussTIntegrable_of_norm_le`).
* The pointwise analysis map `1 ⊗ ⟨q(g)|` is `gaussBra k g`; `ξ_g = gaussBra k g *ᵥ ξ` is the
  slice of `[H13](2)`, and `𝒯(f) = ∫ (1 ⊗ |q⟩) f (1 ⊗ ⟨q|) dμ` (`gaussT_eq_integral_gaussBra`).
  This replaces the paper's `L²` isometry `W` (flag FL10).
* `W_sym = ICO.MHSymmetric.occupationRotation W k` (`= E† W^{⊗k} E`).
* Loewner order: `open scoped MatrixOrder` (`A ≤ B ↔ (B - A).PosSemidef`).

## Consumers

* `LAppGaussMoments`: `gaussT_apply_gaussTs`, `gaussTs_sum`, `gaussTs_const_mul`, linearity; with
  ICO's `creator`, `gaussTs k (fun g => g i * conj (g j)) = (creator k i)ᴴ * creator k j`
  (`[L16](3)`; matrix elements from `cgaussPi_monomial'`).
* `LAppGaussMGF`: `gaussTs_comp_unitary` (rotate a direction), `gaussTs_inner` and
  `integral_normSq_gaussAmp` (the probability measures `ν_ψ`).
* `LAppSymExt`: the symmetric-subspace API re-exported through the imports, `gaussQTensor`,
  `symmetricProjectionMatrix_eq_integral_gaussQTensor`.
* `LAppInvCompression`: `gaussT_eq_integral_gaussBra` (pointwise `Z(g)` of `[L17]`),
  `gaussT_mono`, `gaussT_one`, `gaussT_const_mul`, `gaussT_kadison`, linearity.
* Also `LAppCounts` (survivor sums), `LAppSupply` (`norm_integral_tensor_conj_le`, `[H24](5)`),
  `LAppFirstTerm` (Kadison–Schwarz, `[L18](4)`).
-/

namespace Indefinite.LApp

open MeasureTheory ComplexConjugate QIT
open scoped Nat Matrix ComplexOrder MatrixOrder Kronecker

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Z : Type*} [Fintype Z] [DecidableEq Z]

/-! ### The compression and its integrability class -/

/-- **The Gaussian compression** (Def B.6; plan: `T`): `𝒯(f) = ∫ f(g) ⊗ |q(g)⟩⟨q(g)| dμ(g)` on
`ℂ^Z ⊗ Sym^k(ℂ^ι)`, entrywise: the `(z, z')` block is the scalar compression `gaussTs` of the
entry `g ↦ f(g)_{z z'}`. -/
def gaussT (k : ℕ) (f : (ι → ℂ) → Matrix Z Z ℂ) :
    Matrix (Z × TensorPowerProfile ι k) (Z × TensorPowerProfile ι k) ℂ :=
  Matrix.of fun i j => gaussTs k (fun g => f g i.1 j.1) i.2 j.2

omit [Fintype Z] [DecidableEq Z] in
theorem gaussT_apply (k : ℕ) (f : (ι → ℂ) → Matrix Z Z ℂ) (i j : Z × TensorPowerProfile ι k) :
    gaussT k f i j = ∫ g, f g i.1 j.1 * (gaussQ k g i.2 * conj (gaussQ k g j.2)) ∂cgaussPi ι :=
  rfl

omit [Fintype Z] [DecidableEq Z] in
/-- The blocks of `𝒯(f)` are the scalar compressions of the entries of `f`. -/
theorem gaussT_apply_gaussTs (k : ℕ) (f : (ι → ℂ) → Matrix Z Z ℂ)
    (i j : Z × TensorPowerProfile ι k) :
    gaussT k f i j = gaussTs k (fun g => f g i.1 j.1) i.2 j.2 :=
  rfl

/-- Entrywise integrability: every entry of `f` is in the class `GaussTsIntegrable`. -/
def GaussTIntegrable (k : ℕ) (f : (ι → ℂ) → Matrix Z Z ℂ) : Prop :=
  ∀ z z' : Z, GaussTsIntegrable k fun g => f g z z'

omit [Fintype Z] [DecidableEq Z] in
theorem gaussTIntegrable_const (k : ℕ) (M : Matrix Z Z ℂ) :
    GaussTIntegrable (ι := ι) k fun _ => M :=
  fun z z' => gaussTsIntegrable_const k (M z z')

omit [Fintype Z] [DecidableEq Z] in
/-- **Integrability criterion** (`[L17]`: "integrable since the integrands are polynomially
bounded against the Gaussian"). -/
theorem gaussTIntegrable_of_norm_le {k : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ}
    (hf : ∀ z z', AEStronglyMeasurable (fun g => f g z z') (cgaussPi ι)) {C s : ℝ} (hs : s < 1)
    {m : ℕ}
    (hb : ∀ g z z', ‖f g z z'‖ ≤ C * Real.exp (s * ∑ x, ‖g x‖ ^ 2) * (1 + ∑ x, ‖g x‖ ^ 2) ^ m) :
    GaussTIntegrable k f :=
  fun z z' => gaussTsIntegrable_of_norm_le (hf z z') hs fun g => hb g z z'

omit [Fintype Z] [DecidableEq Z] in
/-- The polynomial case `s = 0` of `gaussTIntegrable_of_norm_le`. -/
theorem gaussTIntegrable_of_norm_le_poly {k : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ}
    (hf : ∀ z z', AEStronglyMeasurable (fun g => f g z z') (cgaussPi ι)) {C : ℝ} {m : ℕ}
    (hb : ∀ g z z', ‖f g z z'‖ ≤ C * (1 + ∑ x, ‖g x‖ ^ 2) ^ m) :
    GaussTIntegrable k f :=
  fun z z' => gaussTsIntegrable_of_norm_le_poly (hf z z') fun g => hb g z z'

namespace LAppGaussResAux

theorem integrable_entry {k : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ} (hf : GaussTIntegrable k f)
    (i j : Z × TensorPowerProfile ι k) :
    Integrable (fun g => f g i.1 j.1 * (gaussQ k g i.2 * conj (gaussQ k g j.2))) (cgaussPi ι) :=
  hf i.1 j.1 i.2 j.2

end LAppGaussResAux

theorem gaussTIntegrable_smul_const {k : ℕ} {F : (ι → ℂ) → ℂ} (hF : GaussTsIntegrable k F)
    (M : Matrix Z Z ℂ) : GaussTIntegrable k fun g => F g • M := by
  intro z z'
  exact LAppGaussResAux.gaussTsIntegrable_congr
    (LAppGaussResAux.gaussTsIntegrable_mul_const hF (M z z')) fun g => by
      first
      | rfl
      | simp only [Matrix.smul_apply, smul_eq_mul]

theorem GaussTIntegrable.add {k : ℕ} {f f' : (ι → ℂ) → Matrix Z Z ℂ}
    (hf : GaussTIntegrable k f) (hf' : GaussTIntegrable k f') :
    GaussTIntegrable k fun g => f g + f' g := by
  intro z z'
  exact LAppGaussResAux.gaussTsIntegrable_congr ((hf z z').add (hf' z z')) fun g => by
    first
    | rfl
    | simp only [Matrix.add_apply]

theorem GaussTIntegrable.neg {k : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ} (hf : GaussTIntegrable k f) :
    GaussTIntegrable k fun g => -f g := by
  intro z z'
  exact LAppGaussResAux.gaussTsIntegrable_congr (hf z z').neg fun g => by
    first
    | rfl
    | simp only [Matrix.neg_apply]

theorem GaussTIntegrable.sub {k : ℕ} {f f' : (ι → ℂ) → Matrix Z Z ℂ}
    (hf : GaussTIntegrable k f) (hf' : GaussTIntegrable k f') :
    GaussTIntegrable k fun g => f g - f' g := by
  intro z z'
  exact LAppGaussResAux.gaussTsIntegrable_congr ((hf z z').sub (hf' z z')) fun g => by
    first
    | rfl
    | simp only [Matrix.sub_apply]

theorem GaussTIntegrable.smul {k : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ} (hf : GaussTIntegrable k f)
    (c : ℂ) : GaussTIntegrable k fun g => c • f g := by
  intro z z'
  exact LAppGaussResAux.gaussTsIntegrable_congr ((hf z z').const_mul c) fun g => by
    first
    | rfl
    | simp only [Matrix.smul_apply, smul_eq_mul]

theorem GaussTIntegrable.conjTranspose {k : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ}
    (hf : GaussTIntegrable k f) : GaussTIntegrable k fun g => (f g)ᴴ := by
  intro z z'
  exact LAppGaussResAux.gaussTsIntegrable_congr (hf z' z).map_conj fun g => by
    first
    | rfl
    | simp only [Matrix.conjTranspose_apply, LAppGaussResAux.star_eq_conj]

theorem GaussTIntegrable.const_mul {k : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ}
    (hf : GaussTIntegrable k f) (A : Matrix Z Z ℂ) : GaussTIntegrable k fun g => A * f g := by
  intro z z'
  exact LAppGaussResAux.gaussTsIntegrable_congr
    (gaussTsIntegrable_sum Finset.univ fun y _ => (hf y z').const_mul (A z y)) fun g => by
      first
      | rfl
      | simp only [Matrix.mul_apply]

theorem GaussTIntegrable.mul_const {k : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ}
    (hf : GaussTIntegrable k f) (B : Matrix Z Z ℂ) : GaussTIntegrable k fun g => f g * B := by
  intro z z'
  exact LAppGaussResAux.gaussTsIntegrable_congr
    (gaussTsIntegrable_sum Finset.univ fun y _ =>
      LAppGaussResAux.gaussTsIntegrable_mul_const (hf z y) (B y z')) fun g => by
      first
      | rfl
      | simp only [Matrix.mul_apply]

theorem gaussTIntegrable_sum {α : Type*} {k : ℕ} (s : Finset α)
    {f : α → (ι → ℂ) → Matrix Z Z ℂ} (hf : ∀ a ∈ s, GaussTIntegrable k (f a)) :
    GaussTIntegrable k fun g => ∑ a ∈ s, f a g := by
  intro z z'
  exact LAppGaussResAux.gaussTsIntegrable_congr
    (gaussTsIntegrable_sum s fun a ha => hf a ha z z') fun g => by
      simp only [Matrix.sum_apply]

/-! ### Unitality and linearity -/

/-- Scalar functions times a constant center: `𝒯(F · M) = M ⊗ 𝒯(F)` (no integrability needed). -/
theorem gaussT_smul_const (k : ℕ) (F : (ι → ℂ) → ℂ) (M : Matrix Z Z ℂ) :
    gaussT k (fun g => F g • M) = M ⊗ₖ gaussTs k F := by
  ext i j
  rw [gaussT_apply, Matrix.kroneckerMap_apply, gaussTs_apply, ← integral_const_mul]
  congr 1
  funext g
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

/-- Constants: `𝒯(M) = M ⊗ I` (from `gaussTs_const`). -/
theorem gaussT_const (k : ℕ) (M : Matrix Z Z ℂ) :
    gaussT (ι := ι) k (fun _ => M) =
      M ⊗ₖ (1 : Matrix (TensorPowerProfile ι k) (TensorPowerProfile ι k) ℂ) := by
  have h := gaussT_smul_const (ι := ι) (Z := Z) k (fun _ => 1) M
  simp only [one_smul, gaussTs_one] at h
  exact h

/-- **Unitality** (plan: `T_one`): `𝒯(1) = I`. -/
theorem gaussT_one (k : ℕ) : gaussT (ι := ι) k (fun _ => (1 : Matrix Z Z ℂ)) = 1 := by
  rw [gaussT_const, Matrix.one_kronecker_one]

theorem gaussT_add {k : ℕ} {f f' : (ι → ℂ) → Matrix Z Z ℂ} (hf : GaussTIntegrable k f)
    (hf' : GaussTIntegrable k f') :
    gaussT k (fun g => f g + f' g) = gaussT k f + gaussT k f' := by
  ext i j
  simp only [gaussT_apply_gaussTs, Matrix.add_apply]
  rw [gaussTs_add (hf i.1 j.1) (hf' i.1 j.1), Matrix.add_apply]

theorem gaussT_sub {k : ℕ} {f f' : (ι → ℂ) → Matrix Z Z ℂ} (hf : GaussTIntegrable k f)
    (hf' : GaussTIntegrable k f') :
    gaussT k (fun g => f g - f' g) = gaussT k f - gaussT k f' := by
  ext i j
  simp only [gaussT_apply_gaussTs, Matrix.sub_apply]
  rw [gaussTs_sub (hf i.1 j.1) (hf' i.1 j.1), Matrix.sub_apply]

theorem gaussT_neg (k : ℕ) (f : (ι → ℂ) → Matrix Z Z ℂ) :
    gaussT k (fun g => -f g) = -gaussT k f := by
  ext i j
  simp only [gaussT_apply_gaussTs, Matrix.neg_apply]
  rw [gaussTs_neg, Matrix.neg_apply]

theorem gaussT_smul (k : ℕ) (c : ℂ) (f : (ι → ℂ) → Matrix Z Z ℂ) :
    gaussT k (fun g => c • f g) = c • gaussT k f := by
  ext i j
  simp only [gaussT_apply_gaussTs, Matrix.smul_apply, smul_eq_mul]
  rw [gaussTs_const_mul, Matrix.smul_apply, smul_eq_mul]

theorem gaussT_sum {α : Type*} {k : ℕ} (s : Finset α) {f : α → (ι → ℂ) → Matrix Z Z ℂ}
    (hf : ∀ a ∈ s, GaussTIntegrable k (f a)) :
    gaussT k (fun g => ∑ a ∈ s, f a g) = ∑ a ∈ s, gaussT k (f a) := by
  ext i j
  simp only [gaussT_apply_gaussTs, Matrix.sum_apply]
  rw [gaussTs_sum s fun a ha => hf a ha i.1 j.1, Matrix.sum_apply]

namespace LAppGaussResAux

theorem kronecker_one_mul_apply {P : Type*} [Fintype P] [DecidableEq P]
    (A : Matrix Z Z ℂ) (X : Matrix (Z × P) (Z × P) ℂ) (i b : Z × P) :
    ((A ⊗ₖ (1 : Matrix P P ℂ)) * X) i b = ∑ z, A i.1 z * X (z, i.2) b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single i.2]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
  · intro n _ hn
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne' hn, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mul_kronecker_one_apply {P : Type*} [Fintype P] [DecidableEq P]
    (X : Matrix (Z × P) (Z × P) ℂ) (B : Matrix Z Z ℂ) (a j : Z × P) :
    (X * (B ⊗ₖ (1 : Matrix P P ℂ))) a j = ∑ z, X a (z, j.2) * B z j.1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single j.2]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
  · intro n _ hn
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hn, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end LAppGaussResAux

/-- Constant left factors on the center: `𝒯(A f) = (A ⊗ I) 𝒯(f)`. -/
theorem gaussT_const_mul {k : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ} (hf : GaussTIntegrable k f)
    (A : Matrix Z Z ℂ) :
    gaussT k (fun g => A * f g) =
      (A ⊗ₖ (1 : Matrix (TensorPowerProfile ι k) (TensorPowerProfile ι k) ℂ)) * gaussT k f := by
  ext i j
  rw [LAppGaussResAux.kronecker_one_mul_apply]
  simp only [gaussT_apply_gaussTs, Matrix.mul_apply]
  rw [gaussTs_sum Finset.univ fun y _ => (hf y j.1).const_mul (A i.1 y), Matrix.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [gaussTs_const_mul, Matrix.smul_apply, smul_eq_mul]

/-- Constant right factors on the center: `𝒯(f B) = 𝒯(f) (B ⊗ I)`. -/
theorem gaussT_mul_const {k : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ} (hf : GaussTIntegrable k f)
    (B : Matrix Z Z ℂ) :
    gaussT k (fun g => f g * B) =
      gaussT k f * (B ⊗ₖ (1 : Matrix (TensorPowerProfile ι k) (TensorPowerProfile ι k) ℂ)) := by
  ext i j
  rw [LAppGaussResAux.mul_kronecker_one_apply]
  simp only [gaussT_apply_gaussTs, Matrix.mul_apply]
  rw [gaussTs_sum Finset.univ fun y _ =>
    LAppGaussResAux.gaussTsIntegrable_mul_const (hf i.1 y) (B y j.1), Matrix.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [LAppGaussResAux.gaussTs_mul_const, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- The adjoint: `𝒯(f)† = 𝒯(f†)` (no integrability needed). -/
theorem gaussT_conjTranspose (k : ℕ) (f : (ι → ℂ) → Matrix Z Z ℂ) :
    (gaussT k f)ᴴ = gaussT k fun g => (f g)ᴴ := by
  ext i j
  rw [Matrix.conjTranspose_apply, gaussT_apply, gaussT_apply, LAppGaussResAux.star_eq_conj,
    ← integral_conj]
  congr 1
  funext g
  simp only [Matrix.conjTranspose_apply, LAppGaussResAux.star_eq_conj, map_mul,
    Complex.conj_conj]
  ring

theorem gaussT_isHermitian {k : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ}
    (hf : ∀ g, (f g).IsHermitian) : (gaussT k f).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [gaussT_conjTranspose]
  congr 1
  funext g
  exact (hf g).eq

/-! ### The pointwise form (flag FL10) -/

/-- The pointwise analysis map `1 ⊗ ⟨q(g)|` from `ℂ^Z ⊗ Sym^k` to `ℂ^Z`:
`(gaussBra k g *ᵥ ξ)_z = ∑ₙ conj ⟨n|q(g)⟩ ξ_{(z, n)}` (the slice `ξ_g` of `[H13](2)`). -/
def gaussBra (k : ℕ) (g : ι → ℂ) : Matrix Z (Z × TensorPowerProfile ι k) ℂ :=
  Matrix.of fun z j => if z = j.1 then conj (gaussQ k g j.2) else 0

namespace LAppGaussResAux

theorem gaussBra_conj_mul_mul_apply (k : ℕ) (g : ι → ℂ) (M : Matrix Z Z ℂ)
    (i j : Z × TensorPowerProfile ι k) :
    ((gaussBra (Z := Z) k g)ᴴ * M * gaussBra (Z := Z) k g) i j =
      M i.1 j.1 * (gaussQ k g i.2 * conj (gaussQ k g j.2)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.1]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i.1]
    · simp only [Matrix.conjTranspose_apply, gaussBra, Matrix.of_apply, eq_self_iff_true,
        if_true, star_eq_conj, Complex.conj_conj]
      ring
    · intro z _ hz
      simp only [Matrix.conjTranspose_apply, gaussBra, Matrix.of_apply, if_neg hz, star_zero,
        zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    simp only [gaussBra, Matrix.of_apply, if_neg hz, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem gaussBra_inner_expand (k : ℕ) (g : ι → ℂ) (M : Matrix Z Z ℂ)
    (ξ η : Z × TensorPowerProfile ι k → ℂ) :
    star (gaussBra (Z := Z) k g *ᵥ ξ) ⬝ᵥ (M *ᵥ (gaussBra (Z := Z) k g *ᵥ η)) =
      ∑ i, ∑ j, star (ξ i) * η j * (M i.1 j.1 * (gaussQ k g i.2 * conj (gaussQ k g j.2))) := by
  have h1 : star (gaussBra (Z := Z) k g *ᵥ ξ) ⬝ᵥ (M *ᵥ (gaussBra (Z := Z) k g *ᵥ η)) =
      star ξ ⬝ᵥ (((gaussBra (Z := Z) k g)ᴴ * M * gaussBra (Z := Z) k g) *ᵥ η) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply,
    gaussBra_conj_mul_mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem integrable_gaussT_integrand {k : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ}
    (hf : GaussTIntegrable k f) (ξ η : Z × TensorPowerProfile ι k → ℂ) :
    Integrable (fun g => star (gaussBra k g *ᵥ ξ) ⬝ᵥ (f g *ᵥ (gaussBra k g *ᵥ η)))
      (cgaussPi ι) := by
  simp only [gaussBra_inner_expand]
  exact integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
    (integrable_entry hf i j).const_mul (star (ξ i) * η j)

end LAppGaussResAux

theorem gaussBra_mulVec_apply (k : ℕ) (g : ι → ℂ) (ξ : Z × TensorPowerProfile ι k → ℂ) (z : Z) :
    (gaussBra k g *ᵥ ξ) z = gaussAmp k (fun p => ξ (z, p)) g := by
  rw [LAppGaussResAux.gaussAmp_eq_sum]
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single z]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [gaussBra, Matrix.of_apply, eq_self_iff_true, if_true]
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun p _ => ?_
    simp only [gaussBra, Matrix.of_apply, if_neg (Ne.symm hb'), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Pointwise form** of the compression (`[L16](7)`, `[L17]`):
`𝒯(f) = ∫ (1 ⊗ |q(g)⟩) f(g) (1 ⊗ ⟨q(g)|) dμ(g)`, entrywise (the integrands agree pointwise, so no
integrability is needed). -/
theorem gaussT_eq_integral_gaussBra (k : ℕ) (f : (ι → ℂ) → Matrix Z Z ℂ) :
    gaussT k f =
      Matrix.of fun i j =>
        ∫ g, ((gaussBra (Z := Z) k g)ᴴ * f g * gaussBra (Z := Z) k g) i j ∂cgaussPi ι := by
  ext i j
  rw [gaussT_apply, Matrix.of_apply]
  congr 1
  funext g
  rw [LAppGaussResAux.gaussBra_conj_mul_mul_apply]

/-- The sesquilinear form of `𝒯(f)` (`[H13](2)`): `⟨ξ, 𝒯(f) η⟩ = ∫ ⟨ξ_g, f(g) η_g⟩ dμ(g)` with
`ξ_g = (1 ⊗ ⟨q(g)|) ξ`. -/
theorem gaussT_inner {k : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ} (hf : GaussTIntegrable k f)
    (ξ η : Z × TensorPowerProfile ι k → ℂ) :
    star ξ ⬝ᵥ (gaussT k f *ᵥ η) =
      ∫ g, star (gaussBra k g *ᵥ ξ) ⬝ᵥ (f g *ᵥ (gaussBra k g *ᵥ η)) ∂cgaussPi ι := by
  have hint : ∀ i j : Z × TensorPowerProfile ι k, Integrable (fun g =>
      star (ξ i) * η j * (f g i.1 j.1 * (gaussQ k g i.2 * conj (gaussQ k g j.2))))
      (cgaussPi ι) :=
    fun i j => (LAppGaussResAux.integrable_entry hf i j).const_mul (star (ξ i) * η j)
  simp only [LAppGaussResAux.gaussBra_inner_expand]
  rw [integral_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => hint i j]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum Finset.univ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, gaussT_apply]
  ring

/-- The slices are isometric: `∫ ⟨ξ_g, η_g⟩ dμ(g) = ⟨ξ, η⟩` (unitality). -/
theorem integral_gaussBra_inner (k : ℕ) (ξ η : Z × TensorPowerProfile ι k → ℂ) :
    ∫ g, star (gaussBra k g *ᵥ ξ) ⬝ᵥ (gaussBra k g *ᵥ η) ∂cgaussPi ι = star ξ ⬝ᵥ η := by
  have h := gaussT_inner (gaussTIntegrable_const (ι := ι) k (1 : Matrix Z Z ℂ)) ξ η
  simp only [gaussT_one, Matrix.one_mulVec] at h
  exact h.symm

theorem integrable_normSq_gaussBra (k : ℕ) (ξ : Z × TensorPowerProfile ι k → ℂ) :
    Integrable (fun g => ∑ z, ‖(gaussBra k g *ᵥ ξ) z‖ ^ 2) (cgaussPi ι) := by
  simp only [gaussBra_mulVec_apply]
  exact integrable_finsetSum Finset.univ fun z _ =>
    integrable_normSq_gaussAmp k (fun p => ξ (z, p))

/-- `∫ ‖ξ_g‖² dμ(g) = ‖ξ‖²`. -/
theorem integral_normSq_gaussBra (k : ℕ) (ξ : Z × TensorPowerProfile ι k → ℂ) :
    ∫ g, ∑ z, ‖(gaussBra k g *ᵥ ξ) z‖ ^ 2 ∂cgaussPi ι = ∑ i, ‖ξ i‖ ^ 2 := by
  simp only [gaussBra_mulVec_apply]
  rw [integral_finsetSum Finset.univ fun z _ => integrable_normSq_gaussAmp k (fun p => ξ (z, p)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact integral_normSq_gaussAmp k (fun p => ξ (z, p))

namespace LAppGaussResAux

theorem integral_nonneg_complex {α : Type*} [MeasurableSpace α] {μ : Measure α} {h : α → ℂ}
    (hh : ∀ x, 0 ≤ h x) : 0 ≤ ∫ x, h x ∂μ := by
  have hre : ∀ x, h x = ((h x).re : ℂ) := fun x =>
    Complex.ext (by simp) (by simp [(Complex.nonneg_iff.mp (hh x)).2.symm])
  rw [integral_congr_ae (ae_of_all _ hre), integral_complex_ofReal]
  exact Complex.zero_le_real.mpr (integral_nonneg fun x => (Complex.nonneg_iff.mp (hh x)).1)

theorem integral_complex_re {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℂ}
    (hF : Integrable F μ) : ∫ x, (F x).re ∂μ = (∫ x, F x ∂μ).re := by
  first
  | exact integral_re hF
  | simpa only [RCLike.re_to_complex] using integral_re hF

theorem integrable_complex_re {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℂ}
    (hF : Integrable F μ) : Integrable (fun x => (F x).re) μ := by
  first
  | exact hF.re
  | simpa only [RCLike.re_to_complex] using hF.re

theorem re_star_dotProduct_self {n : Type*} [Fintype n] (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, star_eq_conj, Complex.conj_mul']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem re_sum_mul_le {n : Type*} [Fintype n] (u v : n → ℂ) :
    (∑ i, u i * v i).re ≤ (∑ i, ‖u i‖ ^ 2 + ∑ i, ‖v i‖ ^ 2) / 2 := by
  rw [Complex.re_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := Complex.re_le_norm (u i * v i)
  rw [norm_mul] at h1
  nlinarith [sq_nonneg (‖u i‖ - ‖v i‖), norm_nonneg (u i), norm_nonneg (v i)]

theorem re_star_dotProduct_le {n : Type*} [Fintype n] (u v : n → ℂ) :
    (star u ⬝ᵥ v).re ≤ (∑ i, ‖u i‖ ^ 2 + ∑ i, ‖v i‖ ^ 2) / 2 := by
  have h := re_sum_mul_le (fun i => conj (u i)) v
  simp only [Complex.norm_conj] at h
  simp only [dotProduct, Pi.star_apply, star_eq_conj]
  exact h

theorem normSq_mulVec_eq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ)
    (w : n → ℂ) : ∑ z, ‖(A *ᵥ w) z‖ ^ 2 = (star w ⬝ᵥ ((Aᴴ * A) *ᵥ w)).re := by
  have h : star w ⬝ᵥ ((Aᴴ * A) *ᵥ w) = star (A *ᵥ w) ⬝ᵥ (A *ᵥ w) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
      star_star]
  rw [h, re_star_dotProduct_self]

theorem integrable_mul_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {F G : α → ℂ}
    (hF : AEStronglyMeasurable F μ) (hG : AEStronglyMeasurable G μ)
    (hF2 : Integrable (fun x => ‖F x‖ ^ 2) μ) (hG2 : Integrable (fun x => ‖G x‖ ^ 2) μ) :
    Integrable (fun x => F x * G x) μ := by
  refine ((hF2.fun_add hG2).div_const 2).mono' (hF.mul hG) (ae_of_all _ fun x => ?_)
  show ‖F x * G x‖ ≤ (‖F x‖ ^ 2 + ‖G x‖ ^ 2) / 2
  rw [norm_mul]
  nlinarith [sq_nonneg (‖F x‖ - ‖G x‖), norm_nonneg (F x), norm_nonneg (G x)]

end LAppGaussResAux

/-! ### Positivity -/

/-- **Positivity** (`[L16](7)`): `𝒯` maps pointwise positive semidefinite functions to positive
semidefinite matrices (`gaussT_inner` and `gaussT_conjTranspose`). -/
theorem gaussT_posSemidef {k : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ} (hf : GaussTIntegrable k f)
    (hpos : ∀ g, (f g).PosSemidef) : (gaussT k f).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (gaussT_isHermitian fun g => (hpos g).isHermitian) fun ξ => ?_
  rw [gaussT_inner hf]
  exact LAppGaussResAux.integral_nonneg_complex fun g => (hpos g).dotProduct_mulVec_nonneg _

/-- Plan: `T_nonneg`, in the Loewner order. -/
theorem gaussT_nonneg {k : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ} (hf : GaussTIntegrable k f)
    (hpos : ∀ g, 0 ≤ f g) : 0 ≤ gaussT k f :=
  Matrix.nonneg_iff_posSemidef.mpr
    (gaussT_posSemidef hf fun g => Matrix.nonneg_iff_posSemidef.mp (hpos g))

/-- Monotonicity in the Loewner order. -/
theorem gaussT_mono {k : ℕ} {f f' : (ι → ℂ) → Matrix Z Z ℂ} (hf : GaussTIntegrable k f)
    (hf' : GaussTIntegrable k f') (h : ∀ g, f g ≤ f' g) : gaussT k f ≤ gaussT k f' := by
  rw [Matrix.le_iff, ← gaussT_sub hf' hf]
  exact gaussT_posSemidef (hf'.sub hf) fun g => Matrix.le_iff.mp (h g)

namespace LAppGaussResAux

theorem norm_gaussT_mulVec_sq_le_aux {k : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ}
    (hf : GaussTIntegrable k f) (hff : GaussTIntegrable k fun g => (f g)ᴴ * f g)
    (ξ : Z × TensorPowerProfile ι k → ℂ) :
    ∑ i, ‖(gaussT k f *ᵥ ξ) i‖ ^ 2 ≤
      (star ξ ⬝ᵥ (gaussT k (fun g => (f g)ᴴ * f g) *ᵥ ξ)).re := by
  have hI1 := integrable_gaussT_integrand hf (gaussT k f *ᵥ ξ) ξ
  have hI2 := integrable_gaussT_integrand hff ξ ξ
  have hA : ∑ i, ‖(gaussT k f *ᵥ ξ) i‖ ^ 2 =
      ∫ g, (star (gaussBra k g *ᵥ (gaussT k f *ᵥ ξ)) ⬝ᵥ
        (f g *ᵥ (gaussBra k g *ᵥ ξ))).re ∂cgaussPi ι := by
    rw [integral_complex_re hI1, ← gaussT_inner hf, re_star_dotProduct_self]
  have hV : ∫ g, ∑ z, ‖(f g *ᵥ (gaussBra k g *ᵥ ξ)) z‖ ^ 2 ∂cgaussPi ι =
      (star ξ ⬝ᵥ (gaussT k (fun g => (f g)ᴴ * f g) *ᵥ ξ)).re := by
    rw [gaussT_inner hff, ← integral_complex_re hI2]
    congr 1
    funext g
    exact normSq_mulVec_eq (f g) (gaussBra k g *ᵥ ξ)
  have hU := integral_normSq_gaussBra k (gaussT k f *ᵥ ξ)
  have hint1 := integrable_normSq_gaussBra k (gaussT k f *ᵥ ξ)
  have hint3 : Integrable (fun g => ∑ z, ‖(f g *ᵥ (gaussBra k g *ᵥ ξ)) z‖ ^ 2)
      (cgaussPi ι) :=
    (integrable_complex_re hI2).congr (ae_of_all _ fun g =>
      (normSq_mulVec_eq (f g) (gaussBra k g *ᵥ ξ)).symm)
  have hle := integral_mono (integrable_complex_re hI1) ((hint1.fun_add hint3).div_const 2)
    fun g => re_star_dotProduct_le (gaussBra k g *ᵥ (gaussT k f *ᵥ ξ))
      (f g *ᵥ (gaussBra k g *ᵥ ξ))
  rw [integral_div, integral_add hint1 hint3, hU, hV] at hle
  linarith [hA, hle]

theorem norm_integral_tensor_conj_le_aux {V : Type*} [Fintype V] (k : ℕ)
    (a : (ι → ℂ) → V → ℂ) (ha : ∀ v, AEStronglyMeasurable (fun g => a g v) (cgaussPi ι))
    (hint : Integrable (fun g => ∑ v, ‖a g v‖ ^ 2) (cgaussPi ι))
    (c : V × TensorPowerProfile ι k → ℂ)
    (hc : ∀ i, c i = ∫ g, a g i.1 * conj (gaussQ k g i.2) ∂cgaussPi ι) :
    ∑ i, ‖c i‖ ^ 2 ≤ ∫ g, ∑ v, ‖a g v‖ ^ 2 ∂cgaussPi ι := by
  have ha2 : ∀ v, Integrable (fun g => ‖a g v‖ ^ 2) (cgaussPi ι) := fun v =>
    hint.mono' ((continuous_pow 2).comp_aestronglyMeasurable (ha v).norm)
      (ae_of_all _ fun g => by
        show ‖‖a g v‖ ^ 2‖ ≤ ∑ v', ‖a g v'‖ ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact Finset.single_le_sum (f := fun v' => ‖a g v'‖ ^ 2) (fun v' _ => sq_nonneg _)
          (Finset.mem_univ v))
  have hq2 : ∀ n : TensorPowerProfile ι k,
      Integrable (fun g => ‖conj (gaussQ k g n)‖ ^ 2) (cgaussPi ι) := fun n => by
    simp only [Complex.norm_conj]
    exact integrable_norm_gaussQ_sq k n
  have haq : ∀ v n, Integrable (fun g => a g v * conj (gaussQ k g n)) (cgaussPi ι) :=
    fun v n => integrable_mul_of_sq (ha v)
      (Complex.continuous_conj.comp_aestronglyMeasurable
        (continuous_gaussQ k n).aestronglyMeasurable) (ha2 v) (hq2 n)
  have hab : ∀ v, Integrable (fun g => a g v * gaussAmp k (fun n => conj (c (v, n))) g)
      (cgaussPi ι) := fun v =>
    integrable_mul_of_sq (ha v)
      (continuous_gaussAmp k (fun n => conj (c (v, n)))).aestronglyMeasurable (ha2 v)
      (integrable_normSq_gaussAmp k (fun n => conj (c (v, n))))
  have hbb : ∀ v, Integrable (fun g => ‖gaussAmp k (fun n => conj (c (v, n))) g‖ ^ 2)
      (cgaussPi ι) := fun v => integrable_normSq_gaussAmp k (fun n => conj (c (v, n)))
  have hkey : ∫ g, ∑ v, a g v * gaussAmp k (fun n => conj (c (v, n))) g ∂cgaussPi ι =
      ((∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    have hpt : ∀ g, ∑ v, a g v * gaussAmp k (fun n => conj (c (v, n))) g =
        ∑ v, ∑ n, conj (c (v, n)) * (a g v * conj (gaussQ k g n)) := by
      intro g
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [gaussAmp_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    simp only [hpt]
    rw [integral_finsetSum Finset.univ fun v _ =>
      integrable_finsetSum Finset.univ fun n _ => (haq v n).const_mul (conj (c (v, n))),
      Complex.ofReal_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [integral_finsetSum Finset.univ fun n _ => (haq v n).const_mul (conj (c (v, n)))]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hcv : c (v, n) = ∫ g, a g v * conj (gaussQ k g n) ∂cgaussPi ι := hc (v, n)
    rw [integral_const_mul, ← hcv, Complex.conj_mul', Complex.ofReal_pow]
  have hS : ∑ i, ‖c i‖ ^ 2 =
      ∫ g, (∑ v, a g v * gaussAmp k (fun n => conj (c (v, n))) g).re ∂cgaussPi ι := by
    rw [integral_complex_re (integrable_finsetSum Finset.univ fun v _ => hab v), hkey,
      Complex.ofReal_re]
  have hB : ∫ g, ∑ v, ‖gaussAmp k (fun n => conj (c (v, n))) g‖ ^ 2 ∂cgaussPi ι =
      ∑ i, ‖c i‖ ^ 2 := by
    rw [integral_finsetSum Finset.univ fun v _ => hbb v, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [integral_normSq_gaussAmp]
    simp only [Complex.norm_conj]
  have hle := integral_mono
    (integrable_complex_re (integrable_finsetSum Finset.univ fun v _ => hab v))
    ((hint.fun_add (integrable_finsetSum Finset.univ fun v _ => hbb v)).div_const 2)
    fun g => re_sum_mul_le (fun v => a g v)
      (fun v => gaussAmp k (fun n => conj (c (v, n))) g)
  rw [integral_div, integral_add hint (integrable_finsetSum Finset.univ fun v _ => hbb v),
    hB] at hle
  linarith [hS, hle]

end LAppGaussResAux

/-! ### Kadison–Schwarz (E10) and the pointwise-integral lemma (FL10) -/

/-- **Kadison–Schwarz** for the unital compression (E10; plan: `T_kadison`):
`𝒯(f)† 𝒯(f) ⪯ 𝒯(f† f)`. Proof: `⟨η, 𝒯(f) ξ⟩ = ∫ ⟨η_g, f(g) ξ_g⟩`, pointwise Cauchy–Schwarz,
`∫ ‖η_g‖² = ‖η‖²` and `∫ ‖f(g) ξ_g‖² = ⟨ξ, 𝒯(f†f) ξ⟩`. -/
theorem gaussT_kadison {k : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ} (hf : GaussTIntegrable k f)
    (hff : GaussTIntegrable k fun g => (f g)ᴴ * f g) :
    (gaussT k f)ᴴ * gaussT k f ≤ gaussT k fun g => (f g)ᴴ * f g := by
  rw [Matrix.le_iff]
  have hH : (gaussT k (fun g => (f g)ᴴ * f g) - (gaussT k f)ᴴ * gaussT k f).IsHermitian :=
    (gaussT_isHermitian fun g => Matrix.isHermitian_conjTranspose_mul_self (f g)).sub
      (Matrix.isHermitian_conjTranspose_mul_self _)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun ξ => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star,
      LAppGaussResAux.re_star_dotProduct_self]
    exact LAppGaussResAux.norm_gaussT_mulVec_sq_le_aux hf hff ξ
  · exact (hH.im_star_dotProduct_mulVec_self ξ).symm

/-- Vector form of Kadison–Schwarz (`[H22](5)`): `‖𝒯(f) ξ‖² ≤ ⟨ξ, 𝒯(f†f) ξ⟩`. -/
theorem norm_gaussT_mulVec_sq_le {k : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ}
    (hf : GaussTIntegrable k f) (hff : GaussTIntegrable k fun g => (f g)ᴴ * f g)
    (ξ : Z × TensorPowerProfile ι k → ℂ) :
    ∑ i, ‖(gaussT k f *ᵥ ξ) i‖ ^ 2 ≤
      (star ξ ⬝ᵥ (gaussT k (fun g => (f g)ᴴ * f g) *ᵥ ξ)).re := by
  exact LAppGaussResAux.norm_gaussT_mulVec_sq_le_aux hf hff ξ

/-- **Pointwise-integral lemma** (FL10, `[L17]`, `[H24](5)`):
`‖∫ a(g) ⊗ conj q(g) dμ(g)‖² ≤ ∫ ‖a(g)‖² dμ(g)` for `a : (ι → ℂ) → (V → ℂ)` square integrable
(Bessel's inequality for the orthonormal family `g ↦ ⟨n|q(g)⟩`; proof: pair with itself,
Cauchy–Schwarz, unitality). Norms are Euclidean, written as sums of squares. -/
theorem norm_integral_tensor_conj_le {V : Type*} [Fintype V] (k : ℕ) (a : (ι → ℂ) → V → ℂ)
    (ha : ∀ v, AEStronglyMeasurable (fun g => a g v) (cgaussPi ι))
    (hint : Integrable (fun g => ∑ v, ‖a g v‖ ^ 2) (cgaussPi ι)) :
    ∑ i : V × TensorPowerProfile ι k, ‖∫ g, a g i.1 * conj (gaussQ k g i.2) ∂cgaussPi ι‖ ^ 2 ≤
      ∫ g, ∑ v, ‖a g v‖ ^ 2 ∂cgaussPi ι := by
  exact LAppGaussResAux.norm_integral_tensor_conj_le_aux k a ha hint
    (fun i => ∫ g, a g i.1 * conj (gaussQ k g i.2) ∂cgaussPi ι) fun _ => rfl

namespace LAppGaussResAux

theorem one_kronecker_mul_apply {N N' M : Type*} [Fintype N]
    (P : Matrix N' N ℂ) (X : Matrix (Z × N) M ℂ) (i : Z × N') (b : M) :
    (((1 : Matrix Z Z ℂ) ⊗ₖ P) * X) i b = ∑ n, P i.2 n * X (i.1, n) b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i.1]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
  · intro z _ hz
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne' hz, zero_mul,
      Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mul_one_kronecker_apply {N M M' : Type*} [Fintype M]
    (Y : Matrix N (Z × M) ℂ) (Q : Matrix M M' ℂ) (a : N) (j : Z × M') :
    (Y * ((1 : Matrix Z Z ℂ) ⊗ₖ Q)) a j = ∑ m, Y a (j.1, m) * Q m j.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j.1]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
  · intro z _ hz
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hz, zero_mul, mul_zero,
      Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem one_kronecker_mul_mul_apply {N N' M M' : Type*} [Fintype N] [Fintype M]
    (P : Matrix N' N ℂ) (X : Matrix (Z × N) (Z × M) ℂ) (Q : Matrix M M' ℂ) (i : Z × N')
    (j : Z × M') :
    (((1 : Matrix Z Z ℂ) ⊗ₖ P) * X * ((1 : Matrix Z Z ℂ) ⊗ₖ Q)) i j =
      (P * Matrix.of (fun n m => X (i.1, n) (j.1, m)) * Q) i.2 j.2 := by
  rw [mul_one_kronecker_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_kronecker_mul_apply, Matrix.mul_apply]
  simp only [Matrix.of_apply]

theorem gaussT_block (k : ℕ) (f : (ι → ℂ) → Matrix Z Z ℂ) (z z' : Z) :
    Matrix.of (fun n m => gaussT k f (z, n) (z', m)) = gaussTs k (fun g => f g z z') := by
  ext n m
  rfl

end LAppGaussResAux

/-! ### Equivariance and the tensor-power form -/

/-- **Equivariance** (plan: `T_equivariant`):
`𝒯(f ∘ W) = (1 ⊗ W_sym)† 𝒯(f) (1 ⊗ W_sym)` for a unitary `W` on `ℂ^ι`
(blockwise `gaussTs_comp_unitary`). -/
theorem gaussT_comp_unitary {k : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ} (hf : GaussTIntegrable k f)
    (W : Matrix.unitaryGroup ι ℂ) :
    gaussT k (fun g => f ((W : Matrix ι ι ℂ) *ᵥ g)) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationRotation W k)ᴴ * gaussT k f *
        ((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationRotation W k) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  ext i j
  rw [LAppGaussResAux.one_kronecker_mul_mul_apply, LAppGaussResAux.gaussT_block,
    gaussT_apply_gaussTs, gaussTs_comp_unitary (hf i.1 j.1) W]

/-- **Tensor-power form**: `(1 ⊗ E) 𝒯(f) (1 ⊗ E)† = ∫ f(g) ⊗ g^{⊗k}(g^{⊗k})†/k! dμ(g)`, entrywise,
with `E = ICO.MHSymmetric.occupationEmbedding k` (blockwise `gaussTs_tensorForm`). -/
theorem gaussT_tensorForm {k : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ} (hf : GaussTIntegrable k f) :
    ((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := ι) k) * gaussT k f *
        ((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := ι) k)ᴴ =
      Matrix.of fun i j =>
        ∫ g, f g i.1 j.1 * (gaussQTensor k g i.2 * conj (gaussQTensor k g j.2)) ∂cgaussPi ι := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  ext i j
  rw [LAppGaussResAux.one_kronecker_mul_mul_apply, LAppGaussResAux.gaussT_block,
    gaussTs_tensorForm (hf i.1 j.1)]
  simp only [Matrix.of_apply]

end

end Indefinite.LApp
