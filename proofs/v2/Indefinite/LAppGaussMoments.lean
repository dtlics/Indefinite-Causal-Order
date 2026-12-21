import Indefinite.LAppGaussMomentsA

/-!
# Bosonic moments of the Gaussian compression: the moment table `eq:moments`

Tier C module `LAppGaussMoments` (sub-project X7). The first part (`LAppGaussMomentsA`: the
second quantization `symOneBody`, the link with ICO's creators, the lowering identity and the
Wick rule for quadratic forms) is imported and re-exported; consumers import only this file.

**Paper.** Appendix D (`weights.tex`), subsection `app:gaussian-moments`. A standard complex
Gaussian `h × h` matrix `g` (`E |g_{iα}|² = 1`) is viewed as a vector of `ℂ^h ⊗ ℂ^h`;
`q(g) = g^{⊗k}/√(k!)`, `Y = gg†/h` and `𝒯(f) = ∫ f(g) ⊗ |q(g)⟩⟨q(g)| dμ(g)`. "With `S` testing the
first legs against an extra `h`-dimensional center, the moments are"

| `L` | `𝒯(L)` | `𝒯(L²) - 𝒯(L)²` |
|---|---|---|
| `Y` | `I + S^{T_center}` | `𝒯(Y)` |
| `Yᵀ` | `I + S` | `(1 + k/h²) I` |

Appendix E (`sampling.tex`) uses the same resolution with `D = gg†`: the survivor Bell sums are
`𝒯(Dᵀ/n - I)` (`eq:counts`); `𝒯((D_B)_{ji} - nδ_{ij}) = ∑ₜ |i⟩⟨j|_{v_t}` (proof of `eq:costtwo`);
`Q_H = 𝒯(Tr(Hᵀ D))` (`eq:deriv`).

**Plan.** lower-bound appendix outline:
* §5.1, module `LAppGaussMoments` (`T_linear`, `T_Y`, `T_Yt`, `T_Y_sq`, `T_Yt_sq`, `T_entry_D`,
  `T_trace_pauli`);
* `[L16]` (Part 1.B) and its proof steps (3)–(6) (Part 2.B); `[L14]` step (6) and flag FL8
  (`I + S^{T_Y} ⪰ 0` from `𝒯(Y) = I + S^{T_center}` and positivity); `[L18]` steps (3), (5);
  `[H13](1)`; `[H21](7)`; `[H24](4)`;
* Part 3, external result E3 (ICO `C6BosonicCCR`).

Tier C outline: Part 5.6 (row `LAppGaussMoments`: imports `LAppGaussRes`, ICO
`C6BosonicCCR`) and Part 6, row X7.

## Names (plan → Lean)

All `LApp*` modules share the namespace `Indefinite.LApp`; as in `LAppGaussRes` the plan's `T` is
`gaussT` (matrix-valued integrands, center `ℂ^c`) or `gaussTs` (scalar integrands).

| plan | here |
|---|---|
| `g` (as an `h × h` matrix), `g * gᴴ`, `Ymat` | `gaussMat g`, `gaussD g`, `gaussY g` |
| `S` | `bellSum k` (tensor-power coordinates), `symBellSum k` (occupation basis) |
| `ptCenter` | QIT `partialTransposeA` (the center is the first factor) |
| `annihilate i * create j` | `(ICO.C6BosonicCCR.creator k i)ᴴ * ICO.C6BosonicCCR.creator k j` |
| `∑ t, unit i j at v t`, `∑ i, Hᵀ at i` | `symOneBody k (single i j 1 ⊗ₖ 1)`, `symOneBody k (Hᵀ ⊗ₖ 1)` |
| `T_linear` | `gaussTs_linear` (part A) |
| `T_Y`, `T_Yt` | `gaussT_Y`, `gaussT_Yt` |
| `T_Y_sq`, `T_Yt_sq` | `gaussT_Y_sq`, `gaussT_Yt_sq` |
| `T_entry_D` | `gaussTs_entry_D` |
| `T_trace_pauli` | `gaussTs_trace_pauli` (general trace: `gaussTs_trace_mul_gaussD`) |

## Conventions

* `c` is the leg type, `h = Fintype.card c`. The Gaussian coordinates are `ι = c × c`, the
  coordinate `(i, α)` being the matrix entry `g_{iα}`: the first component is the *first leg*
  (the leg tested against the center, the original site in the symmetric extension of
  `LAppSymExt`), the second is the purifying leg.
* `Sym^k(ℂ^c ⊗ ℂ^c)` is used in the occupation basis `TensorPowerProfile (c × c) k`; the center
  `ℂ^c` is the first tensor factor: `𝒯(f)` is indexed by `c × TensorPowerProfile (c × c) k`.
* `bellSum k = ∑ₜ Φ_{center, t}` acts on `ℂ^c ⊗ (ℂ^c ⊗ ℂ^c)^{⊗k}` (QIT's recursive tensor power),
  `Φ = h⁻¹ ∑_{i,j} |i⟩⟨j| ⊗ |i⟩⟨j|` being the Bell projector between the center and the first leg of
  the pair `t` (identity on its second leg); `symBellSum k` is its compression by `1 ⊗ E`,
  `E = ICO.MHSymmetric.occupationEmbedding k` (`symBellSum_eq_compression`).
* For `h = 0` (empty `c`) every matrix indexed by `c × _` is empty, so the statements are trivial.

## Consumers

* `LAppTransfer` (`[L14]`, FL8): `gaussT_Y`, `one_add_partialTransposeA_symBellSum_nonneg`, and
  `partialTransposeA_symBellSum_eq_compression` to pass to tensor-power coordinates, where the
  symmetric purification of `LAppSymExt` (E11) transfers the positivity to all states.
* `LAppGaussMGF` (`[H12]`): `gaussD`, `gaussMat_kronecker_mulVec`, `gaussD_kronecker_mulVec`
  (rotate a direction with `gaussTs_comp_unitary`), `gaussTs_dir`, `gaussTs_trace_gaussD`, and
  from part A `symOneBody_conj_unitary`, `symOneBody_single_self` (count operators).
* `LAppSupply` (`[H24](4)`): `gaussTs_trace_pauli`; `symOneBody` unfolds to the compression of
  `∑ₜ (Hᵀ ⊗ 1)_t`.
* Through `LAppTransfer`: `LAppCounts` (`gaussT_Yt_sub_one`, the survivor sums of `[H13](1)`),
  `LAppSignedF` (`gaussTs_entry_D`, `[H21](7)`), `LAppFirstTerm` and `LAppDyadic` (`gaussT_Y_sq`,
  `gaussT_Yt_sq`, `gaussTs_trace_gaussD`: `𝒯(av Y) = 1 + k/h²`).
-/

namespace Indefinite.LApp

open MeasureTheory ComplexConjugate QIT
open scoped Nat Matrix ComplexOrder MatrixOrder Kronecker

noncomputable section

variable {c : Type*} [Fintype c] [DecidableEq c]

/-! ### The random matrices `g`, `D = gg†` and `Y = gg†/h` -/

/-- The paper's `h × h` matrix `g`: the coordinate `(i, α)` of `ℂ^c ⊗ ℂ^c` is the entry
`g_{iα}` (row `i`: first leg). -/
def gaussMat (g : c × c → ℂ) : Matrix c c ℂ :=
  Matrix.of fun i α => g (i, α)

/-- `D = g g†` (Appendix E: `D = gg†`, `D_B`, `D_±`, `D_l`). -/
def gaussD (g : c × c → ℂ) : Matrix c c ℂ :=
  gaussMat g * (gaussMat g)ᴴ

/-- `Y = g g† / h` with `h = card c` (`eq:moments`; plan: `Ymat`). -/
def gaussY (g : c × c → ℂ) : Matrix c c ℂ :=
  (Fintype.card c : ℂ)⁻¹ • gaussD g

omit [Fintype c] [DecidableEq c] in
theorem gaussMat_apply (g : c × c → ℂ) (i α : c) : gaussMat g i α = g (i, α) :=
  rfl

omit [DecidableEq c] in
theorem gaussD_apply (g : c × c → ℂ) (i j : c) :
    gaussD g i j = ∑ α, g (i, α) * conj (g (j, α)) := by
  simp only [gaussD, Matrix.mul_apply, Matrix.conjTranspose_apply, gaussMat_apply,
    Complex.star_def]

omit [DecidableEq c] in
theorem gaussY_apply (g : c × c → ℂ) (i j : c) :
    gaussY g i j = (Fintype.card c : ℂ)⁻¹ * gaussD g i j := by
  rw [gaussY, Matrix.smul_apply, smul_eq_mul]

namespace LAppGaussMomentsAux

/-- `⟨g, (M ⊗ 1) g⟩ = Tr(M D)`. -/
theorem gaussQuad_kronecker_one (M : Matrix c c ℂ) (g : c × c → ℂ) :
    gaussQuad (M ⊗ₖ (1 : Matrix c c ℂ)) g = (M * gaussD g).trace := by
  rw [gaussQuad_apply]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, gaussD_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

end LAppGaussMomentsAux

/-- The entries of `D` are quadratic forms: `D_{ij} = ⟨g, (|j⟩⟨i| ⊗ 1) g⟩`. -/
theorem gaussD_apply_eq_gaussQuad (g : c × c → ℂ) (i j : c) :
    gaussD g i j = gaussQuad (Matrix.single j i (1 : ℂ) ⊗ₖ (1 : Matrix c c ℂ)) g := by
  rw [LAppGaussMomentsAux.gaussQuad_kronecker_one, Matrix.trace_single_mul, one_smul]

/-- `Tr D = ‖g‖² = ⟨g, g⟩`. -/
theorem trace_gaussD (g : c × c → ℂ) : (gaussD g).trace = gaussQuad 1 g := by
  have h := LAppGaussMomentsAux.gaussQuad_kronecker_one (1 : Matrix c c ℂ) g
  rw [Matrix.one_kronecker_one, Matrix.one_mul] at h
  exact h.symm

/-- `Tr(Hᵀ D) = ⟨g, (Hᵀ ⊗ 1) g⟩`. -/
theorem trace_mul_gaussD (H : Matrix c c ℂ) (g : c × c → ℂ) :
    (Hᵀ * gaussD g).trace = gaussQuad (Hᵀ ⊗ₖ (1 : Matrix c c ℂ)) g :=
  (LAppGaussMomentsAux.gaussQuad_kronecker_one Hᵀ g).symm

/-- Directional forms: `⟨z, D z⟩ = ⟨g, (|z⟩⟨z| ⊗ 1) g⟩`. -/
theorem star_dotProduct_gaussD_mulVec (z : c → ℂ) (g : c × c → ℂ) :
    star z ⬝ᵥ (gaussD g *ᵥ z) =
      gaussQuad (Matrix.vecMulVec z (star z) ⊗ₖ (1 : Matrix c c ℂ)) g := by
  rw [LAppGaussMomentsAux.gaussQuad_kronecker_one]
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq c] in
theorem gaussD_posSemidef (g : c × c → ℂ) : (gaussD g).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

omit [DecidableEq c] in
theorem gaussY_posSemidef (g : c × c → ℂ) : (gaussY g).PosSemidef := by
  have h : (0 : ℂ) ≤ (Fintype.card c : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact (gaussD_posSemidef g).smul h

omit [DecidableEq c] in
/-- Rotations act on `g` as `(A ⊗ B) g ↦ A g Bᵀ`. -/
theorem gaussMat_kronecker_mulVec (A B : Matrix c c ℂ) (g : c × c → ℂ) :
    gaussMat ((A ⊗ₖ B) *ᵥ g) = A * gaussMat g * Bᵀ := by
  ext i α
  simp only [gaussMat_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `D` is covariant under the first leg and invariant under unitaries of the second leg:
`D((A ⊗ W) g) = A D(g) A†` (used with `gaussTs_comp_unitary` to rotate a direction `z` to a basis
vector, `[H12](2)`). -/
theorem gaussD_kronecker_mulVec (A : Matrix c c ℂ) (W : Matrix.unitaryGroup c ℂ)
    (g : c × c → ℂ) :
    gaussD ((A ⊗ₖ (W : Matrix c c ℂ)) *ᵥ g) = A * gaussD g * Aᴴ := by
  have hWW : (W : Matrix c c ℂ)ᴴ * (W : Matrix c c ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact W.2.1
  have hW : (W : Matrix c c ℂ)ᵀ * ((W : Matrix c c ℂ)ᵀ)ᴴ = 1 := by
    have h1 : ((W : Matrix c c ℂ)ᵀ)ᴴ = ((W : Matrix c c ℂ)ᴴ)ᵀ := by
      ext i j
      rfl
    rw [h1, ← Matrix.transpose_mul, hWW, Matrix.transpose_one]
  rw [gaussD, gaussD, gaussMat_kronecker_mulVec, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((W : Matrix c c ℂ)ᵀ), hW, Matrix.one_mul]

/-! ### Integrability -/

theorem gaussTsIntegrable_gaussD_apply (k : ℕ) (i j : c) :
    GaussTsIntegrable k fun g : c × c → ℂ => gaussD g i j := by
  simp only [gaussD_apply_eq_gaussQuad]
  exact gaussTsIntegrable_gaussQuad k _

theorem gaussTIntegrable_gaussD (k : ℕ) : GaussTIntegrable k (gaussD (c := c)) :=
  fun i j => gaussTsIntegrable_gaussD_apply k i j

namespace LAppGaussMomentsAux

theorem gaussTsIntegrable_congr {k : ℕ} {F F' : (c × c → ℂ) → ℂ} (hF : GaussTsIntegrable k F)
    (h : ∀ g, F g = F' g) : GaussTsIntegrable k F' := by
  have hFF : F = F' := funext h
  subst hFF
  exact hF

theorem gaussTsIntegrable_gaussD_mul_gaussD (k : ℕ) (i j i' j' : c) :
    GaussTsIntegrable k fun g : c × c → ℂ => gaussD g i j * gaussD g i' j' :=
  gaussTsIntegrable_congr
    (gaussTsIntegrable_gaussQuad_mul k (Matrix.single j i (1 : ℂ) ⊗ₖ (1 : Matrix c c ℂ))
      (Matrix.single j' i' (1 : ℂ) ⊗ₖ (1 : Matrix c c ℂ)))
    fun g => by rw [gaussD_apply_eq_gaussQuad g i j, gaussD_apply_eq_gaussQuad g i' j']

theorem gaussTsIntegrable_gaussD_mul (k : ℕ) (a b : ℂ) (i j i' j' : c) :
    GaussTsIntegrable k fun g : c × c → ℂ => a * gaussD g i j * (b * gaussD g i' j') :=
  gaussTsIntegrable_congr ((gaussTsIntegrable_gaussD_mul_gaussD k i j i' j').const_mul (a * b))
    fun g => by ring

end LAppGaussMomentsAux

theorem gaussTIntegrable_gaussY (k : ℕ) : GaussTIntegrable k (gaussY (c := c)) := by
  intro z z'
  simp only [gaussY_apply]
  exact (gaussTsIntegrable_gaussD_apply k z z').const_mul _

theorem gaussTIntegrable_gaussY_transpose (k : ℕ) :
    GaussTIntegrable k fun g : c × c → ℂ => (gaussY g)ᵀ := by
  intro z z'
  simp only [Matrix.transpose_apply, gaussY_apply]
  exact (gaussTsIntegrable_gaussD_apply k z' z).const_mul _

theorem gaussTIntegrable_gaussY_sq (k : ℕ) :
    GaussTIntegrable k fun g : c × c → ℂ => gaussY g ^ 2 := by
  intro z z'
  simp only [sq, Matrix.mul_apply, gaussY_apply]
  exact gaussTsIntegrable_sum _ fun l _ =>
    LAppGaussMomentsAux.gaussTsIntegrable_gaussD_mul k (Fintype.card c : ℂ)⁻¹
      (Fintype.card c : ℂ)⁻¹ z l l z'

theorem gaussTIntegrable_gaussY_transpose_sq (k : ℕ) :
    GaussTIntegrable k fun g : c × c → ℂ => (gaussY g)ᵀ ^ 2 := by
  intro z z'
  simp only [sq, Matrix.mul_apply, Matrix.transpose_apply, gaussY_apply]
  exact gaussTsIntegrable_sum _ fun l _ =>
    LAppGaussMomentsAux.gaussTsIntegrable_gaussD_mul k (Fintype.card c : ℂ)⁻¹
      (Fintype.card c : ℂ)⁻¹ l z z' l

/-! ### The Bell sums `S` -/

/-- **The Bell sum** `S = ∑ₜ Φ_{center, t}` on `ℂ^c ⊗ (ℂ^c ⊗ ℂ^c)^{⊗k}` ("`S` testing the first
legs against an extra `h`-dimensional center"): with `Φ = h⁻¹ ∑_{i,j} |i⟩⟨j| ⊗ |i⟩⟨j|`,
`S = h⁻¹ ∑_{i,j} |i⟩⟨j| ⊗ ∑ₜ (|i⟩⟨j| ⊗ 1)_t`, the identity acting on the second legs. -/
def bellSum (k : ℕ) :
    Matrix (c × QIT.TensorPower (c × c) k) (c × QIT.TensorPower (c × c) k) ℂ :=
  (Fintype.card c : ℂ)⁻¹ •
    ∑ i : c, ∑ j : c,
      Matrix.single i j (1 : ℂ) ⊗ₖ
        tpOneBody k (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : Matrix c c ℂ))

/-- The Bell sum compressed to `ℂ^c ⊗ Sym^k(ℂ^c ⊗ ℂ^c)`, in the occupation basis:
`h⁻¹ ∑_{i,j} |i⟩⟨j| ⊗ dΓ(|i⟩⟨j| ⊗ 1)` (`symBellSum_eq_compression`). -/
def symBellSum (k : ℕ) :
    Matrix (c × TensorPowerProfile (c × c) k) (c × TensorPowerProfile (c × c) k) ℂ :=
  (Fintype.card c : ℂ)⁻¹ •
    ∑ i : c, ∑ j : c,
      Matrix.single i j (1 : ℂ) ⊗ₖ
        symOneBody k (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : Matrix c c ℂ))

namespace LAppGaussMomentsAux

/-- `(1 ⊗ E)† (X ⊗ Y) (1 ⊗ E) = X ⊗ E† Y E`. -/
theorem compress_kronecker (k : ℕ) (X : Matrix c c ℂ)
    (Y : Matrix (QIT.TensorPower (c × c) k) (QIT.TensorPower (c × c) k) ℂ) :
    ((1 : Matrix c c ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := c × c) k)ᴴ * (X ⊗ₖ Y) *
        ((1 : Matrix c c ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := c × c) k) =
      X ⊗ₖ ((ICO.MHSymmetric.occupationEmbedding (a := c × c) k)ᴴ * Y *
        ICO.MHSymmetric.occupationEmbedding (a := c × c) k) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem partialTransposeA_smul' {a b : Type*} (r : ℂ) (X : Matrix (a × b) (a × b) ℂ) :
    partialTransposeA (r • X) = r • partialTransposeA X := by
  ext x y
  rfl

theorem partialTransposeA_sum' {a b α : Type*} (s : Finset α)
    (X : α → Matrix (a × b) (a × b) ℂ) :
    partialTransposeA (∑ i ∈ s, X i) = ∑ i ∈ s, partialTransposeA (X i) := by
  ext ⟨x1, x2⟩ ⟨y1, y2⟩
  simp only [partialTransposeA_apply, Matrix.sum_apply]

theorem partialTransposeA_kronecker' {a b : Type*} (M : Matrix a a ℂ) (N : Matrix b b ℂ) :
    partialTransposeA (M ⊗ₖ N) = Mᵀ ⊗ₖ N := by
  ext x y
  rfl

theorem symBellSum_apply (k : ℕ) (a b : c) (p p' : TensorPowerProfile (c × c) k) :
    symBellSum (c := c) k (a, p) (b, p') =
      (Fintype.card c : ℂ)⁻¹ *
        symOneBody k (Matrix.single a b (1 : ℂ) ⊗ₖ (1 : Matrix c c ℂ)) p p' := by
  rw [symBellSum, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.single_apply]
  rw [Fintype.sum_eq_single a]
  · rw [Fintype.sum_eq_single b]
    · simp
    · intro j hj
      simp [hj]
  · intro i hi
    simp [hi]

end LAppGaussMomentsAux

/-- `S` on the symmetric subspace is the compression of the tensor-power Bell sum:
`symBellSum = (1 ⊗ E)† bellSum (1 ⊗ E)`. -/
theorem symBellSum_eq_compression (k : ℕ) :
    symBellSum (c := c) k =
      ((1 : Matrix c c ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := c × c) k)ᴴ *
          bellSum k *
        ((1 : Matrix c c ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := c × c) k) := by
  rw [bellSum, symBellSum, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Matrix.mul_sum, Matrix.sum_mul, LAppGaussMomentsAux.compress_kronecker, symOneBody]

/-- The same for the partial transposes on the center: `S^{T_center}` on the symmetric subspace
is the compression of `(∑ₜ Φ_{center, t})^{T_center}`. -/
theorem partialTransposeA_symBellSum_eq_compression (k : ℕ) :
    partialTransposeA (symBellSum (c := c) k) =
      ((1 : Matrix c c ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := c × c) k)ᴴ *
          partialTransposeA (bellSum k) *
        ((1 : Matrix c c ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := c × c) k) := by
  rw [bellSum, symBellSum, LAppGaussMomentsAux.partialTransposeA_smul',
    LAppGaussMomentsAux.partialTransposeA_smul', Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [LAppGaussMomentsAux.partialTransposeA_sum',
    LAppGaussMomentsAux.partialTransposeA_kronecker', Matrix.mul_sum, Matrix.sum_mul,
    LAppGaussMomentsAux.compress_kronecker, symOneBody]

namespace LAppGaussMomentsAux

/-- `𝒯(D_{ab}) = δ_{ab} h I + dΓ(|b⟩⟨a| ⊗ 1)`. -/
theorem gaussTs_gaussD_apply (k : ℕ) (a b : c) :
    gaussTs k (fun g : c × c → ℂ => gaussD g a b) =
      (if a = b then (Fintype.card c : ℂ) else 0) • 1 +
        symOneBody k (Matrix.single b a (1 : ℂ) ⊗ₖ (1 : Matrix c c ℂ)) := by
  have h : (fun g : c × c → ℂ => gaussD g a b) =
      gaussQuad (Matrix.single b a (1 : ℂ) ⊗ₖ (1 : Matrix c c ℂ)) :=
    funext fun g => gaussD_apply_eq_gaussQuad g a b
  rw [h, gaussTs_gaussQuad, Matrix.trace_kronecker, Matrix.trace_one]
  by_cases hab : a = b
  · subst hab
    rw [Matrix.trace_single_eq_same, one_mul, if_pos rfl]
  · rw [Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm hab), zero_mul, if_neg hab]

theorem gaussTs_gaussY_eq (k : ℕ) (a b : c) :
    gaussTs k (fun g : c × c → ℂ => gaussY g a b) =
      (Fintype.card c : ℂ)⁻¹ • gaussTs k (fun g : c × c → ℂ => gaussD g a b) := by
  rw [← gaussTs_const_mul]
  exact congrArg (gaussTs k) (funext fun g => gaussY_apply g a b)

theorem gaussTs_gaussYt_eq (k : ℕ) (a b : c) :
    gaussTs k (fun g : c × c → ℂ => (gaussY g)ᵀ a b) =
      (Fintype.card c : ℂ)⁻¹ • gaussTs k (fun g : c × c → ℂ => gaussD g b a) :=
  gaussTs_gaussY_eq k b a

/-- Entries of a product of two compressions. -/
theorem gaussT_mul_apply (k : ℕ) (f f' : (c × c → ℂ) → Matrix c c ℂ) (a b : c)
    (p p' : TensorPowerProfile (c × c) k) :
    (gaussT k f * gaussT k f') (a, p) (b, p') =
      ∑ l, (gaussTs k (fun g => f g a l) * gaussTs k (fun g => f' g l b)) p p' := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, gaussT_apply_gaussTs]

/-- **Wick rule for the entries of `D`**: `𝒯(D_{al} D_{l'b}) = 𝒯(D_{al}) 𝒯(D_{l'b}) +
δ_{l'l} 𝒯(D_{ab})`. -/
theorem gaussTs_gaussD_mul_gaussD (k : ℕ) (a l l' b : c) :
    gaussTs k (fun g : c × c → ℂ => gaussD g a l * gaussD g l' b) =
      gaussTs k (fun g : c × c → ℂ => gaussD g a l) *
          gaussTs k (fun g : c × c → ℂ => gaussD g l' b) +
        if l' = l then gaussTs k (fun g : c × c → ℂ => gaussD g a b) else 0 := by
  have hD : ∀ i j : c, (fun g : c × c → ℂ => gaussD g i j) =
      gaussQuad (Matrix.single j i (1 : ℂ) ⊗ₖ (1 : Matrix c c ℂ)) :=
    fun i j => funext fun g => gaussD_apply_eq_gaussQuad g i j
  have hprod : (fun g : c × c → ℂ => gaussD g a l * gaussD g l' b) = fun g =>
      gaussQuad (Matrix.single l a (1 : ℂ) ⊗ₖ (1 : Matrix c c ℂ)) g *
        gaussQuad (Matrix.single b l' (1 : ℂ) ⊗ₖ (1 : Matrix c c ℂ)) g :=
    funext fun g => by rw [gaussD_apply_eq_gaussQuad g a l, gaussD_apply_eq_gaussQuad g l' b]
  rw [hprod, gaussTs_gaussQuad_mul, hD a l, hD l' b, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  congr 1
  by_cases hl : l' = l
  · subst hl
    rw [Matrix.single_mul_single_same, mul_one, if_pos rfl, hD a b]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ hl, if_neg hl, Matrix.zero_kronecker,
      gaussTs_gaussQuad, Matrix.trace_zero, zero_smul, symOneBody_zero, add_zero]

theorem gaussTs_gaussY_sq_eq (k : ℕ) (a b : c) :
    gaussTs k (fun g : c × c → ℂ => (gaussY g ^ 2) a b) =
      ((Fintype.card c : ℂ)⁻¹ * (Fintype.card c : ℂ)⁻¹) •
        ∑ l, gaussTs k (fun g : c × c → ℂ => gaussD g a l * gaussD g l b) := by
  have h : (fun g : c × c → ℂ => (gaussY g ^ 2) a b) = fun g =>
      ((Fintype.card c : ℂ)⁻¹ * (Fintype.card c : ℂ)⁻¹) * ∑ l, gaussD g a l * gaussD g l b := by
    funext g
    rw [sq, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [gaussY_apply, gaussY_apply]
    ring
  rw [h, gaussTs_const_mul,
    gaussTs_sum _ fun l _ => gaussTsIntegrable_gaussD_mul_gaussD k a l l b]

theorem gaussTs_gaussYt_sq_eq (k : ℕ) (a b : c) :
    gaussTs k (fun g : c × c → ℂ => ((gaussY g)ᵀ ^ 2) a b) =
      ((Fintype.card c : ℂ)⁻¹ * (Fintype.card c : ℂ)⁻¹) •
        ∑ l, gaussTs k (fun g : c × c → ℂ => gaussD g l a * gaussD g b l) := by
  have h : (fun g : c × c → ℂ => ((gaussY g)ᵀ ^ 2) a b) = fun g =>
      ((Fintype.card c : ℂ)⁻¹ * (Fintype.card c : ℂ)⁻¹) * ∑ l, gaussD g l a * gaussD g b l := by
    funext g
    rw [sq, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.transpose_apply, Matrix.transpose_apply, gaussY_apply, gaussY_apply]
    ring
  rw [h, gaussTs_const_mul,
    gaussTs_sum _ fun l _ => gaussTsIntegrable_gaussD_mul_gaussD k l a b l]

/-- `𝒯(Tr D) = (h² + k) I`. -/
theorem gaussTs_trace_gaussD_aux (k : ℕ) :
    gaussTs k (fun g : c × c → ℂ => (gaussD g).trace) =
      (((Fintype.card c) ^ 2 + k : ℕ) : ℂ) • 1 := by
  have h : (fun g : c × c → ℂ => (gaussD g).trace) = gaussQuad 1 := funext trace_gaussD
  rw [h, gaussTs_gaussQuad, symOneBody_one, Matrix.trace_one, ← add_smul]
  congr 1
  rw [Fintype.card_prod]
  push_cast
  ring

theorem sum_gaussTs_gaussD_diag (k : ℕ) :
    ∑ l, gaussTs k (fun g : c × c → ℂ => gaussD g l l) =
      gaussTs k (fun g : c × c → ℂ => (gaussD g).trace) := by
  rw [← gaussTs_sum _ fun l _ => gaussTsIntegrable_gaussD_apply k l l]
  rfl

/-- The `(a, b)` block of `𝒯(Y²) - 𝒯(Y)²`. -/
theorem gaussTs_gaussY_sq_sub (k : ℕ) (a b : c) (hc : (Fintype.card c : ℂ) ≠ 0) :
    gaussTs k (fun g : c × c → ℂ => (gaussY g ^ 2) a b) -
        ∑ l, gaussTs k (fun g : c × c → ℂ => gaussY g a l) *
          gaussTs k (fun g : c × c → ℂ => gaussY g l b) =
      gaussTs k (fun g : c × c → ℂ => gaussY g a b) := by
  have h1 : ∀ l, gaussTs k (fun g : c × c → ℂ => gaussY g a l) *
        gaussTs k (fun g : c × c → ℂ => gaussY g l b) =
      ((Fintype.card c : ℂ)⁻¹ * (Fintype.card c : ℂ)⁻¹) •
        (gaussTs k (fun g : c × c → ℂ => gaussD g a l) *
          gaussTs k (fun g : c × c → ℂ => gaussD g l b)) := by
    intro l
    rw [gaussTs_gaussY_eq, gaussTs_gaussY_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h2 : ∀ l, gaussTs k (fun g : c × c → ℂ => gaussD g a l * gaussD g l b) =
      gaussTs k (fun g : c × c → ℂ => gaussD g a l) *
          gaussTs k (fun g : c × c → ℂ => gaussD g l b) +
        gaussTs k (fun g : c × c → ℂ => gaussD g a b) := by
    intro l
    rw [gaussTs_gaussD_mul_gaussD, if_pos rfl]
  rw [gaussTs_gaussY_sq_eq]
  simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
  rw [← Finset.smul_sum, smul_add, add_sub_cancel_left, gaussTs_gaussY_eq,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-- The `(a, b)` block of `𝒯((Yᵀ)²) - 𝒯(Yᵀ)²`. -/
theorem gaussTs_gaussYt_sq_sub (k : ℕ) (a b : c) (hc : (Fintype.card c : ℂ) ≠ 0) :
    gaussTs k (fun g : c × c → ℂ => ((gaussY g)ᵀ ^ 2) a b) -
        ∑ l, gaussTs k (fun g : c × c → ℂ => (gaussY g)ᵀ a l) *
          gaussTs k (fun g : c × c → ℂ => (gaussY g)ᵀ l b) =
      if a = b then
        (1 + (k : ℂ) / (Fintype.card c : ℂ) ^ 2) •
          (1 : Matrix (TensorPowerProfile (c × c) k) (TensorPowerProfile (c × c) k) ℂ)
      else 0 := by
  have h1 : ∀ l, gaussTs k (fun g : c × c → ℂ => (gaussY g)ᵀ a l) *
        gaussTs k (fun g : c × c → ℂ => (gaussY g)ᵀ l b) =
      ((Fintype.card c : ℂ)⁻¹ * (Fintype.card c : ℂ)⁻¹) •
        (gaussTs k (fun g : c × c → ℂ => gaussD g l a) *
          gaussTs k (fun g : c × c → ℂ => gaussD g b l)) := by
    intro l
    rw [gaussTs_gaussYt_eq, gaussTs_gaussYt_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h2 : ∀ l, gaussTs k (fun g : c × c → ℂ => gaussD g l a * gaussD g b l) =
      gaussTs k (fun g : c × c → ℂ => gaussD g l a) *
          gaussTs k (fun g : c × c → ℂ => gaussD g b l) +
        if b = a then gaussTs k (fun g : c × c → ℂ => gaussD g l l) else 0 :=
    fun l => gaussTs_gaussD_mul_gaussD k l a b l
  rw [gaussTs_gaussYt_sq_eq]
  simp only [h1, h2, Finset.sum_add_distrib]
  rw [← Finset.smul_sum, smul_add, add_sub_cancel_left]
  by_cases hab : a = b
  · have hsum : ∑ l, (if b = a then gaussTs k (fun g : c × c → ℂ => gaussD g l l) else 0) =
        ∑ l, gaussTs k (fun g : c × c → ℂ => gaussD g l l) :=
      Finset.sum_congr rfl fun l _ => if_pos hab.symm
    rw [hsum, sum_gaussTs_gaussD_diag, gaussTs_trace_gaussD_aux, smul_smul, if_pos hab]
    congr 1
    push_cast
    field_simp
  · have hsum : ∑ l, (if b = a then gaussTs k (fun g : c × c → ℂ => gaussD g l l) else 0) =
        0 :=
      Finset.sum_eq_zero fun l _ => if_neg (Ne.symm hab)
    rw [hsum, smul_zero, if_neg hab]

end LAppGaussMomentsAux

/-! ### The moment table `eq:moments` (`[L16]`) -/

/-- Plan: `T_Y`. `𝒯(Y) = I + S^{T_center}`: blockwise
`𝒯(Y)_{ij} = h⁻¹ ∑_α a_{iα} a†_{jα} = δ_{ij} + h⁻¹ dΓ(|j⟩⟨i| ⊗ 1)` (`gaussTs_gaussQuad`). -/
theorem gaussT_Y (k : ℕ) :
    gaussT k (gaussY (c := c)) = 1 + partialTransposeA (symBellSum k) := by
  ext ⟨a, p⟩ ⟨b, p'⟩
  haveI : Nonempty c := ⟨a⟩
  have hc : (Fintype.card c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  show gaussTs k (fun g => gaussY g a b) p p' =
    (1 + partialTransposeA (symBellSum (c := c) k)) (a, p) (b, p')
  rw [LAppGaussMomentsAux.gaussTs_gaussY_eq, LAppGaussMomentsAux.gaussTs_gaussD_apply,
    Matrix.add_apply, partialTransposeA_apply, LAppGaussMomentsAux.symBellSum_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply,
    smul_eq_mul, smul_eq_mul, mul_add]
  congr 1
  by_cases hab : a = b
  · rw [if_pos hab]
    by_cases hpp : p = p'
    · have he : ((a, p) : c × TensorPowerProfile (c × c) k) = (b, p') := by rw [hab, hpp]
      rw [if_pos hpp, if_pos he, mul_one, inv_mul_cancel₀ hc]
    · have hne : ((a, p) : c × TensorPowerProfile (c × c) k) ≠ (b, p') :=
        fun h => hpp (congrArg Prod.snd h)
      rw [if_neg hpp, if_neg hne, mul_zero, mul_zero]
  · have hne : ((a, p) : c × TensorPowerProfile (c × c) k) ≠ (b, p') :=
      fun h => hab (congrArg Prod.fst h)
    rw [if_neg hab, if_neg hne, zero_mul, mul_zero]

/-- Plan: `T_Yt`. `𝒯(Yᵀ) = I + S`. -/
theorem gaussT_Yt (k : ℕ) :
    gaussT k (fun g : c × c → ℂ => (gaussY g)ᵀ) = 1 + symBellSum k := by
  ext ⟨a, p⟩ ⟨b, p'⟩
  haveI : Nonempty c := ⟨a⟩
  have hc : (Fintype.card c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  show gaussTs k (fun g => gaussY g b a) p p' = (1 + symBellSum (c := c) k) (a, p) (b, p')
  rw [LAppGaussMomentsAux.gaussTs_gaussY_eq, LAppGaussMomentsAux.gaussTs_gaussD_apply,
    Matrix.add_apply, LAppGaussMomentsAux.symBellSum_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply,
    smul_eq_mul, smul_eq_mul, mul_add]
  congr 1
  by_cases hab : a = b
  · rw [if_pos hab.symm]
    by_cases hpp : p = p'
    · have he : ((a, p) : c × TensorPowerProfile (c × c) k) = (b, p') := by rw [hab, hpp]
      rw [if_pos hpp, if_pos he, mul_one, inv_mul_cancel₀ hc]
    · have hne : ((a, p) : c × TensorPowerProfile (c × c) k) ≠ (b, p') :=
        fun h => hpp (congrArg Prod.snd h)
      rw [if_neg hpp, if_neg hne, mul_zero, mul_zero]
  · have hne : ((a, p) : c × TensorPowerProfile (c × c) k) ≠ (b, p') :=
      fun h => hab (congrArg Prod.fst h)
    rw [if_neg (Ne.symm hab), if_neg hne, zero_mul, mul_zero]

/-- Plan: `T_Y_sq`. `𝒯(Y²) - 𝒯(Y)² = 𝒯(Y)` (Wick rule `gaussTs_gaussQuad_mul`:
`∑_l 𝒯(D_{il} D_{lj}) = ∑_l 𝒯(D_{il}) 𝒯(D_{lj}) + h 𝒯(D_{ij})`). -/
theorem gaussT_Y_sq (k : ℕ) :
    gaussT k (fun g : c × c → ℂ => gaussY g ^ 2) - gaussT k (gaussY (c := c)) ^ 2 =
      gaussT k (gaussY (c := c)) := by
  ext ⟨a, p⟩ ⟨b, p'⟩
  haveI : Nonempty c := ⟨a⟩
  have hc : (Fintype.card c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := congrFun (congrFun (LAppGaussMomentsAux.gaussTs_gaussY_sq_sub k a b hc) p) p'
  rw [Matrix.sub_apply, Matrix.sum_apply] at h
  rw [Matrix.sub_apply, sq (gaussT k (gaussY (c := c))), LAppGaussMomentsAux.gaussT_mul_apply]
  exact h

/-- Plan: `T_Yt_sq`. `𝒯((Yᵀ)²) - 𝒯(Yᵀ)² = (1 + k/h²) I` (Wick rule:
`∑_l 𝒯(D_{li} D_{jl}) = ∑_l 𝒯(D_{li}) 𝒯(D_{jl}) + δ_{ij} 𝒯(Tr D)` and `𝒯(Tr D) = (h² + k) I`). -/
theorem gaussT_Yt_sq (k : ℕ) :
    gaussT k (fun g : c × c → ℂ => (gaussY g)ᵀ ^ 2) -
        gaussT k (fun g : c × c → ℂ => (gaussY g)ᵀ) ^ 2 =
      (1 + (k : ℂ) / (Fintype.card c : ℂ) ^ 2) • 1 := by
  ext ⟨a, p⟩ ⟨b, p'⟩
  haveI : Nonempty c := ⟨a⟩
  have hc : (Fintype.card c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := congrFun (congrFun (LAppGaussMomentsAux.gaussTs_gaussYt_sq_sub k a b hc) p) p'
  rw [Matrix.sub_apply, Matrix.sum_apply] at h
  rw [Matrix.sub_apply, sq (gaussT k (fun g : c × c → ℂ => (gaussY g)ᵀ)),
    LAppGaussMomentsAux.gaussT_mul_apply]
  refine h.trans ?_
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    by_cases hpp : p = p'
    · subst hpp
      simp
    · simp [hpp]
  · have hne : ((a, p) : c × TensorPowerProfile (c × c) k) ≠ (b, p') :=
      fun h => hab (congrArg Prod.fst h)
    rw [if_neg hab, Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply, if_neg hne, smul_zero]

/-- `S^{T_center} = 𝒯(Y - I)`. -/
theorem gaussT_Y_sub_one (k : ℕ) :
    gaussT k (fun g : c × c → ℂ => gaussY g - 1) = partialTransposeA (symBellSum k) := by
  rw [gaussT_sub (gaussTIntegrable_gaussY k) (gaussTIntegrable_const k 1), gaussT_Y, gaussT_one,
    add_sub_cancel_left]

/-- The survivor Bell sums `[H13](1)`: `S = 𝒯(Dᵀ/h - I) = 𝒯(Yᵀ - I)`. -/
theorem gaussT_Yt_sub_one (k : ℕ) :
    gaussT k (fun g : c × c → ℂ => (gaussY g)ᵀ - 1) = symBellSum k := by
  rw [gaussT_sub (gaussTIntegrable_gaussY_transpose k) (gaussTIntegrable_const k 1), gaussT_Yt,
    gaussT_one, add_sub_cancel_left]

/-- **FL8** in the symmetric picture (`[L14]` step (6)): `I + S^{T_center} = 𝒯(Y) ⪰ 0`, since
`Y(g) ⪰ 0` pointwise and `𝒯` is positive. -/
theorem one_add_partialTransposeA_symBellSum_posSemidef (k : ℕ) :
    (1 + partialTransposeA (symBellSum (c := c) k)).PosSemidef := by
  rw [← gaussT_Y]
  exact gaussT_posSemidef (gaussTIntegrable_gaussY k) gaussY_posSemidef

/-- FL8 in the Loewner order (plan: `one_add_pt_nonneg` on the symmetric extension). -/
theorem one_add_partialTransposeA_symBellSum_nonneg (k : ℕ) :
    0 ≤ 1 + partialTransposeA (symBellSum (c := c) k) :=
  Matrix.nonneg_iff_posSemidef.mpr (one_add_partialTransposeA_symBellSum_posSemidef k)

/-! ### Entries, traces and directions of `D` (`[H21](7)`, `[H24](4)`, `[H12]`, `[L18]`) -/

/-- Plan: `T_entry_D` (`[H21](7)`). `𝒯(D_{ji} - h δ_{ij}) = ∑ₜ |i⟩⟨j|_{v_t}`, the one-body
operator `|i⟩⟨j|` on the first legs. -/
theorem gaussTs_entry_D (k : ℕ) (i j : c) :
    gaussTs k (fun g => gaussD g j i - (Fintype.card c : ℂ) * (if i = j then 1 else 0)) =
      symOneBody k (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : Matrix c c ℂ)) := by
  rw [gaussTs_sub (gaussTsIntegrable_gaussD_apply k j i) (gaussTsIntegrable_const k _),
    LAppGaussMomentsAux.gaussTs_gaussD_apply, gaussTs_const]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos rfl, mul_one, add_sub_cancel_left]
  · rw [if_neg (Ne.symm hij), if_neg hij, mul_zero, zero_smul, zero_add, sub_zero]

/-- `𝒯(Tr(Hᵀ D)) = h Tr(H) I + ∑ₜ (Hᵀ)_t` (first legs). -/
theorem gaussTs_trace_mul_gaussD (k : ℕ) (H : Matrix c c ℂ) :
    gaussTs k (fun g => (Hᵀ * gaussD g).trace) =
      ((Fintype.card c : ℂ) * H.trace) • 1 + symOneBody k (Hᵀ ⊗ₖ (1 : Matrix c c ℂ)) := by
  have h : (fun g : c × c → ℂ => (Hᵀ * gaussD g).trace) =
      gaussQuad (Hᵀ ⊗ₖ (1 : Matrix c c ℂ)) :=
    funext fun g => trace_mul_gaussD H g
  rw [h, gaussTs_gaussQuad, Matrix.trace_kronecker, Matrix.trace_transpose, Matrix.trace_one,
    mul_comm (Matrix.trace H)]

/-- Plan: `T_trace_pauli` (`[H24](4)`, `Q_H = 𝒯(Tr(Hᵀ D))`): for traceless `H`,
`𝒯(Tr(Hᵀ D)) = ∑ₜ (Hᵀ)_t` on the first legs. -/
theorem gaussTs_trace_pauli (k : ℕ) {H : Matrix c c ℂ} (hH : H.trace = 0) :
    gaussTs k (fun g => (Hᵀ * gaussD g).trace) = symOneBody k (Hᵀ ⊗ₖ (1 : Matrix c c ℂ)) := by
  rw [gaussTs_trace_mul_gaussD, hH, mul_zero, zero_smul, zero_add]

/-- The trace: `𝒯(Tr D) = (h² + k) I` (first moment of the gamma law of `Tr D`, `[H12](5)`;
`𝒯(av Y) = 1 + k/h²` in `[L18](5)`). -/
theorem gaussTs_trace_gaussD (k : ℕ) :
    gaussTs k (fun g : c × c → ℂ => (gaussD g).trace) =
      (((Fintype.card c) ^ 2 + k : ℕ) : ℂ) • 1 :=
  LAppGaussMomentsAux.gaussTs_trace_gaussD_aux k

/-- A direction `z`: `𝒯(⟨z, D z⟩) = h ‖z‖² I + dΓ(|z⟩⟨z| ⊗ 1)`, the second term being the count
operator of the first legs in the direction `z` (first moment of `[H12]`). -/
theorem gaussTs_dir (k : ℕ) (z : c → ℂ) :
    gaussTs k (fun g => star z ⬝ᵥ (gaussD g *ᵥ z)) =
      ((Fintype.card c : ℂ) * (star z ⬝ᵥ z)) • 1 +
        symOneBody k (Matrix.vecMulVec z (star z) ⊗ₖ (1 : Matrix c c ℂ)) := by
  have h : (fun g : c × c → ℂ => star z ⬝ᵥ (gaussD g *ᵥ z)) =
      gaussQuad (Matrix.vecMulVec z (star z) ⊗ₖ (1 : Matrix c c ℂ)) :=
    funext fun g => star_dotProduct_gaussD_mulVec z g
  rw [h, gaussTs_gaussQuad, Matrix.trace_kronecker, Matrix.trace_vecMulVec, Matrix.trace_one,
    mul_comm (z ⬝ᵥ star z), dotProduct_comm z (star z)]

end

end Indefinite.LApp
