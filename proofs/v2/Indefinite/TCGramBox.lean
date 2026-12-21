import Indefinite.TCGramBoxA
import Mathlib.Topology.Instances.Matrix

/-!
# Tier C shared layer: boxes in Gram form (`TCGramBox`)

**Plan.** Master plan Tier C outline, Part 3.3 (`TC.EnvBox`: "operators `B b` and
environment vectors `e b`, giving Kraus operators `Σ_b e b κ • B b` and the isometry `V`; all
lower-bound families are built as `EnvBox`es"), Part 5.1 row `TCGramBox` (`EnvBox`, `kraus`,
`iso`, `kraus_complete_of`, `channel_eq_gram`, `gram_insertion`, `multilinear_in_grams`) and
resolution R15 (LC families are built through it, so `VA θ = (box θ).iso`).  Source:
lower-bound appendix outline §5.2 `LAppGramBox`, with the claims [L1](3)–(6), [L4], [H1](4)–(6)
(§2.B, §2.C), and lower-bound outline D3, D11, D13 and §5.4 (`Family`: isometries `VA θ`,
continuity).  The generic part (`conjMap`, `gramMap`, `mapChain`, `gramChain`,
`multilinear_in_grams`, `gramChain_expand`) is in `TCGramBoxA`, imported here; consumers import
this file only.  Consumers: `LCFamily1`, `LCFamily2`, `LAppExtract` (and the fixed-error family,
built from `LCFamily1`'s environment vectors).

**Paper.**
* Appendix A (`sec:bitprecision`): "give the two environment states overlap `r e^{iφ}`. This
  preserves isometry since `K_0†K_1 = 0`" and "each environment is untouched after its call, so we
  can insert its Gram matrix ... at the end" (`kraus_complete_of_paths`, `gram_insertion`).
* Appendix B (`app:variation`, `eq:family`; `sec:both`): the boxes are given by their branches
  on the paths and by the inner products of the environment states ("The inner product of their
  environment states, up to normalization, is ...").
* Appendix C (`app:extract`): the dilation is the direct sum of the tagged vector (coefficient
  `√(1-η)`) and the untagged one (coefficient `√η`), orthonormal within each path; the reduced
  cross block "is multilinear in its channel slots and depends polynomially on these overlaps",
  and differentiating `X_{al}` inserts an operator on one tagged `A` position, so "no derivative
  of a particular dilation is needed" (`channel_eq_gram`, `gram_insertion`,
  `multilinear_in_grams`).
* Appendix B (`sec:follow`, marks): the bias acts "on the two environment registers with
  `√(I + τ x_s H_{u_s} Y_{v_s}^T)` before tracing it out", so the slope inserts
  `x_s H_{u_s} Y_{v_s}^T` (`mapEnv`, `gram_mapEnv`).
* Appendix E (`app:mark`): "Let `A'` use the same mark with probability one on path 0 ... both
  `A'` and `(A + pA')/(1+p)` are mixtures of unitaries" (`mix`, `channel_mix`, `mix_complete`).

## Conventions

* `EnvBox a β E` has branch operators `B : β → CMatrix a` and, for each branch `b`, an environment
  vector `e b : E → ℂ` in `ℂ^E`.  The carrier `a` is a type: the plan's `EnvBox d β E` is
  `EnvBox (Fin d) β E`; a general carrier lets the oracle `A ⊗ id_M` and the spectator registers
  of the purified model be boxes again (`liftRight`).
* Kraus operators `kraus κ = ∑_b e b κ • B b` (`κ : E`), and the Stinespring isometry
  `iso = ∑_κ kraus κ ⊗ |κ⟩ = stine kraus` (`TCKraus`: output first, environment second), so
  `krausOf X.iso = X.kraus` by `rfl`.  LC's families take `VA θ = (box θ).iso`.
* Vectors are functions `E → ℂ`; `⟨φ|ψ⟩ = star φ ⬝ᵥ ψ` (conjugate-linear in the first slot).
  `gram b b' = ⟨e b|e b'⟩` and `gramWith Q b b' = ⟨e b|Q|e b'⟩`, with `gramWith 1 = gram`.
* `∑_κ (K κ)ᴴ K κ = ∑_{b,b'} gram b b' • (B b)ᴴ B b'` (`sum_kraus_conjTranspose_mul`), and the
  Kraus map is `gramMap B gram = ∑_{b,b'} gram b' b • conjMap (B b) (B b')` (`channel_eq_gram`,
  `channel_eq_sum_conjMap`).
* An operator `O ⊗ Q` after the box, with `Q` on the environment, pulls back to
  `isoᴴ (O ⊗ Q) iso = ∑_{b,b'} gramWith Q b b' • (B b)ᴴ O B b'` (`gram_insertion`).

## How the consumers use this file

* `LCFamily1`, `LCFamily2`: a box is an `EnvBox (Fin D) β E`; its isometry `(box θ).iso` is
  `VA θ`.  Isometry: `iso_isometry_of_paths` (branches with different output paths are
  orthogonal, environment vectors are orthonormal within a path, and the branches sum to `1`),
  or `iso_isometry_of` with the Gram condition directly (e.g. for the biased marks, through
  `gram_insertion` with `O = 1`).  Continuity in the hidden parameters: `continuous_iso`.
  Output rotations and input gates: `mulLeft`, `mulRight` (`iso_mulLeft`, `iso_mulRight`; the
  flows of LC D9).  The bias `√(I + τX)` on the environment: `mapEnv` (`iso_mapEnv`,
  `gram_mapEnv`), so the Gram
  matrix is `gramWith (I + τX)` and the channel is affine in `τ` (`channel_eq_gram`,
  `gramWith_add`, `gramWith_smul`, `gramMap_add`, `gramMap_smul`).  The mixture
  `(A + pA')/(1+p)`: `mix` (`channel_mix`, `mix_complete`).  A factorisation `Fᴴ F = G` of a
  prescribed Gram matrix: `ofFactor`.
* `LAppExtract`: `gram_insertion` (and `gram_insertion_inner`, `gram_insertion_partialTrace`)
  turns an operator `Q` on the environment register of a slot into the Gram matrix `gramWith Q`
  of that slot; `multilinear_in_grams` and `gramChain_expand` (in `TCGramBoxA`) give the
  product rule over slots; `liftRight` and `kraus_liftRight` put the box next to the memory.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite.TC
noncomputable section

/-- A box in Gram form (LApp `EnvBox`, master plan 3.3): branch operators `B b` on the carrier
`a` and environment vectors `e b ∈ ℂ^E`.  The box acts by the isometry
`ψ ↦ ∑_b B b ψ ⊗ e b` (`EnvBox.iso`), with Kraus operators `∑_b e b κ • B b` (`EnvBox.kraus`). -/
structure EnvBox (a β E : Type*) where
  /-- The branch operators. -/
  B : β → CMatrix a
  /-- The environment vector `e b : E → ℂ` of branch `b`. -/
  e : β → E → ℂ

namespace EnvBox

/-! ### Kraus operators, isometry and Gram matrices -/

section Basic

variable {a β E : Type*}

/-- The Kraus operators `K κ = ∑_b e b κ • B b`, indexed by the environment basis `κ : E`. -/
def kraus [Fintype β] (X : EnvBox a β E) : E → CMatrix a :=
  fun κ => ∑ b, X.e b κ • X.B b

theorem kraus_apply [Fintype β] (X : EnvBox a β E) (κ : E) :
    X.kraus κ = ∑ b, X.e b κ • X.B b :=
  rfl

/-- The Stinespring isometry `V = ∑_κ K κ ⊗ |κ⟩ : ℂ^a → ℂ^a ⊗ ℂ^E` (environment second, as in
`TCKraus.stine`); LC's family isometries are `VA θ = (box θ).iso`. -/
def iso [Fintype β] (X : EnvBox a β E) : Matrix (a × E) a ℂ :=
  stine X.kraus

@[simp] theorem krausOf_iso [Fintype β] (X : EnvBox a β E) : krausOf X.iso = X.kraus :=
  rfl

@[simp] theorem stine_kraus [Fintype β] (X : EnvBox a β E) : stine X.kraus = X.iso :=
  rfl

theorem iso_apply [Fintype β] (X : EnvBox a β E) (x : a) (κ : E) (y : a) :
    X.iso (x, κ) y = X.kraus κ x y :=
  rfl

/-- The Gram matrix of the environment vectors, `gram b b' = ⟨e b|e b'⟩`. -/
def gram [Fintype E] (X : EnvBox a β E) : Matrix β β ℂ :=
  Matrix.of fun b b' => star (X.e b) ⬝ᵥ X.e b'

@[simp] theorem gram_apply [Fintype E] (X : EnvBox a β E) (b b' : β) :
    X.gram b b' = star (X.e b) ⬝ᵥ X.e b' :=
  rfl

/-- The Gram matrix with an insertion `Q` on the environment, `gramWith Q b b' = ⟨e b|Q|e b'⟩`
(LApp: "expectation with gram `s` := `⟪e b, Q e b'⟫`"). -/
def gramWith [Fintype E] (X : EnvBox a β E) (Q : CMatrix E) : Matrix β β ℂ :=
  Matrix.of fun b b' => star (X.e b) ⬝ᵥ (Q *ᵥ X.e b')

@[simp] theorem gramWith_apply [Fintype E] (X : EnvBox a β E) (Q : CMatrix E) (b b' : β) :
    X.gramWith Q b b' = star (X.e b) ⬝ᵥ (Q *ᵥ X.e b') :=
  rfl

@[simp] theorem gramWith_one [Fintype E] [DecidableEq E] (X : EnvBox a β E) :
    X.gramWith 1 = X.gram := by
  ext b b'
  simp [Matrix.one_mulVec]

/-- `gramWith` is linear in the insertion. -/
def gramWithₗ [Fintype E] (X : EnvBox a β E) : CMatrix E →ₗ[ℂ] Matrix β β ℂ where
  toFun := X.gramWith
  map_add' Q Q' := by
    ext b b'
    simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' c Q := by
    ext b b'
    simp [Matrix.smul_mulVec, dotProduct_smul]

@[simp] theorem gramWithₗ_apply [Fintype E] (X : EnvBox a β E) (Q : CMatrix E) :
    X.gramWithₗ Q = X.gramWith Q :=
  rfl

theorem gramWith_add [Fintype E] (X : EnvBox a β E) (Q Q' : CMatrix E) :
    X.gramWith (Q + Q') = X.gramWith Q + X.gramWith Q' :=
  X.gramWithₗ.map_add Q Q'

theorem gramWith_smul [Fintype E] (X : EnvBox a β E) (c : ℂ) (Q : CMatrix E) :
    X.gramWith (c • Q) = c • X.gramWith Q :=
  X.gramWithₗ.map_smul c Q

end Basic

/-! ### Completeness, the channel and insertions on the environment -/

section Main

variable {a β E : Type*} [Fintype a] [Fintype β] [Fintype E]

/-- Two boxes with the same branches and environment: `∑_κ (K_X κ)ᴴ K_Y κ` in Gram form. -/
private theorem sum_conjTranspose_kraus_mul_kraus_aux (X Y : EnvBox a β E) :
    ∑ κ, (X.kraus κ)ᴴ * Y.kraus κ =
      ∑ b, ∑ b', (star (X.e b) ⬝ᵥ Y.e b') • ((X.B b)ᴴ * Y.B b') := by
  have hterm : ∀ κ, (X.kraus κ)ᴴ * Y.kraus κ =
      ∑ b, ∑ b', (star (X.e b κ) * Y.e b' κ) • ((X.B b)ᴴ * Y.B b') := by
    intro κ
    rw [kraus_apply, kraus_apply, Matrix.conjTranspose_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  calc ∑ κ, (X.kraus κ)ᴴ * Y.kraus κ
      = ∑ κ, ∑ b, ∑ b', (star (X.e b κ) * Y.e b' κ) • ((X.B b)ᴴ * Y.B b') :=
        Finset.sum_congr rfl fun κ _ => hterm κ
    _ = ∑ b, ∑ b', (∑ κ, star (X.e b κ) * Y.e b' κ) • ((X.B b)ᴴ * Y.B b') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_smul]
    _ = ∑ b, ∑ b', (star (X.e b) ⬝ᵥ Y.e b') • ((X.B b)ᴴ * Y.B b') := rfl

/-- Two boxes with the same branches and environment: `∑_κ K_Y κ ρ (K_X κ)ᴴ` in Gram form. -/
private theorem sum_kraus_mul_mul_conjTranspose_aux (X Y : EnvBox a β E) (ρ : CMatrix a) :
    ∑ κ, Y.kraus κ * ρ * (X.kraus κ)ᴴ =
      ∑ i, ∑ j, (star (X.e j) ⬝ᵥ Y.e i) • (Y.B i * ρ * (X.B j)ᴴ) := by
  have hterm : ∀ κ, Y.kraus κ * ρ * (X.kraus κ)ᴴ =
      ∑ i, ∑ j, (Y.e i κ * star (X.e j κ)) • (Y.B i * ρ * (X.B j)ᴴ) := by
    intro κ
    rw [kraus_apply, kraus_apply, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  calc ∑ κ, Y.kraus κ * ρ * (X.kraus κ)ᴴ
      = ∑ κ, ∑ i, ∑ j, (Y.e i κ * star (X.e j κ)) • (Y.B i * ρ * (X.B j)ᴴ) :=
        Finset.sum_congr rfl fun κ _ => hterm κ
    _ = ∑ i, ∑ j, (∑ κ, Y.e i κ * star (X.e j κ)) • (Y.B i * ρ * (X.B j)ᴴ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_smul]
    _ = ∑ i, ∑ j, (star (X.e j) ⬝ᵥ Y.e i) • (Y.B i * ρ * (X.B j)ᴴ) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        congr 1
        simp only [dotProduct, Pi.star_apply]
        exact Finset.sum_congr rfl fun κ _ => mul_comm _ _

omit [Fintype a] in
/-- The Kraus operators after an operator `W` on the environment (`kraus_mapEnv`, stated before
`mapEnv` is defined). -/
private theorem kraus_envMap_aux {E' : Type*} (W : Matrix E' E ℂ) (X : EnvBox a β E) (κ' : E') :
    (⟨X.B, fun b => W *ᵥ X.e b⟩ : EnvBox a β E').kraus κ' = ∑ κ, W κ' κ • X.kraus κ := by
  simp only [kraus, Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- `(1 ⊗ W) V` is the isometry of the box with environment vectors `W e b` (`iso_mapEnv`,
stated before `mapEnv` is defined). -/
private theorem one_kron_mul_iso_aux [DecidableEq a] {E' : Type*} (W : Matrix E' E ℂ)
    (X : EnvBox a β E) :
    ((1 : CMatrix a) ⊗ₖ W) * X.iso = (⟨X.B, fun b => W *ᵥ X.e b⟩ : EnvBox a β E').iso := by
  ext ⟨x, κ'⟩ y
  rw [iso_apply, kraus_envMap_aux, Matrix.mul_apply, Fintype.sum_prod_type_right]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    iso_apply]

/-- `(U ⊗ 1) V` is the isometry of the box with branch operators `U B b` (`iso_mulLeft`, stated
before `mulLeft` is defined). -/
private theorem kron_one_mul_iso_aux [DecidableEq E] (U : CMatrix a) (X : EnvBox a β E) :
    (U ⊗ₖ (1 : CMatrix E)) * X.iso = (⟨fun b => U * X.B b, X.e⟩ : EnvBox a β E).iso := by
  ext ⟨x, κ⟩ y
  rw [iso_apply, ← krausOf_apply ((U ⊗ₖ (1 : CMatrix E)) * X.iso), krausOf_kron_one_mul,
    krausOf_iso]
  simp only [kraus, Matrix.mul_sum, Matrix.mul_smul]

/-- `Tr_E (V ρ Wᴴ) = ∑_κ (krausOf V κ) ρ (krausOf W κ)ᴴ`. -/
private theorem partialTraceB_mul_mul_conjTranspose_aux (V W : Matrix (a × E) a ℂ)
    (ρ : CMatrix a) :
    QIT.partialTraceB (V * ρ * Wᴴ) = ∑ κ, krausOf V κ * ρ * (krausOf W κ)ᴴ := by
  ext y y'
  simp only [Matrix.sum_apply, QIT.partialTraceB, Matrix.mul_apply, krausOf_apply,
    Matrix.conjTranspose_apply]

/-- `⟨Vψ|M|V'φ⟩ = ⟨ψ|(Vᴴ M V') φ⟩`. -/
private theorem star_mulVec_dotProduct_mulVec_aux {m n : Type*} [Fintype m] [Fintype n]
    (V V' : Matrix m n ℂ) (M : Matrix m m ℂ) (ψ φ : n → ℂ) :
    star (V *ᵥ ψ) ⬝ᵥ (M *ᵥ (V' *ᵥ φ)) = star ψ ⬝ᵥ ((Vᴴ * M * V') *ᵥ φ) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Gram form of completeness (LApp [L1](5)):
`∑_κ (K κ)ᴴ K κ = ∑_{b,b'} ⟨e b|e b'⟩ • (B b)ᴴ B b'`. -/
theorem sum_kraus_conjTranspose_mul (X : EnvBox a β E) :
    ∑ κ, (X.kraus κ)ᴴ * X.kraus κ = ∑ b, ∑ b', X.gram b b' • ((X.B b)ᴴ * X.B b') :=
  sum_conjTranspose_kraus_mul_kraus_aux X X

/-- **Completeness from the Gram matrix** (LApp `kraus_complete_of`): if
`∑_{b,b'} ⟨e b|e b'⟩ • (B b)ᴴ B b' = 1`, the Kraus family is complete. -/
theorem kraus_complete_of [DecidableEq a] {X : EnvBox a β E}
    (h : ∑ b, ∑ b', X.gram b b' • ((X.B b)ᴴ * X.B b') = 1) :
    ∑ κ, (X.kraus κ)ᴴ * X.kraus κ = 1 :=
  X.sum_kraus_conjTranspose_mul.trans h

theorem conjTranspose_iso_mul_iso (X : EnvBox a β E) :
    X.isoᴴ * X.iso = ∑ b, ∑ b', X.gram b b' • ((X.B b)ᴴ * X.B b') :=
  (conjTranspose_stine_mul_stine X.kraus X.kraus).trans X.sum_kraus_conjTranspose_mul

/-- The isometry `V` of a box whose Gram condition holds (LC C25, C34: the boxes are
isometries for every value of the hidden parameters). -/
theorem iso_isometry_of [DecidableEq a] {X : EnvBox a β E}
    (h : ∑ b, ∑ b', X.gram b b' • ((X.B b)ᴴ * X.B b') = 1) : X.isoᴴ * X.iso = 1 :=
  X.conjTranspose_iso_mul_iso.trans h

/-- **Completeness by the path structure** (LApp [L1](5), [H1](4); Appendix A: "This preserves
isometry since `K_0†K_1 = 0`").  Give every branch an output label `out b` (its output path, or
its recorded label).  If branches with different labels have orthogonal ranges
(`(B b)ᴴ B b' = 0`), the environment vectors of branches with the same label are orthonormal, and
`∑_b (B b)ᴴ B b = 1`, then the Kraus family is complete, whatever the overlaps of environment
vectors across labels. -/
theorem kraus_complete_of_paths [DecidableEq a] [DecidableEq β] {ι : Type*} (X : EnvBox a β E)
    (out : β → ι) (hB : ∀ b b', out b ≠ out b' → (X.B b)ᴴ * X.B b' = 0)
    (he : ∀ b b', out b = out b' → X.gram b b' = if b = b' then 1 else 0)
    (hsum : ∑ b, (X.B b)ᴴ * X.B b = 1) :
    ∑ κ, (X.kraus κ)ᴴ * X.kraus κ = 1 := by
  rw [X.sum_kraus_conjTranspose_mul]
  refine (Finset.sum_congr rfl fun b _ => ?_).trans hsum
  -- only the diagonal term `b' = b` survives
  rw [Fintype.sum_eq_single b]
  · rw [he b b rfl, if_pos rfl, one_smul]
  · intro b' hb'
    by_cases hout : out b = out b'
    · rw [he b b' hout, if_neg (Ne.symm hb'), zero_smul]
    · rw [hB b b' hout, smul_zero]

/-- `kraus_complete_of_paths` for the isometry (LC: `boxA1_iso`, `boxB1_iso`). -/
theorem iso_isometry_of_paths [DecidableEq a] [DecidableEq β] {ι : Type*} (X : EnvBox a β E)
    (out : β → ι) (hB : ∀ b b', out b ≠ out b' → (X.B b)ᴴ * X.B b' = 0)
    (he : ∀ b b', out b = out b' → X.gram b b' = if b = b' then 1 else 0)
    (hsum : ∑ b, (X.B b)ᴴ * X.B b = 1) : X.isoᴴ * X.iso = 1 :=
  (conjTranspose_stine_mul_stine X.kraus X.kraus).trans
    (X.kraus_complete_of_paths out hB he hsum)

/-- **The channel in Gram form** (LApp `channel_eq_gram`, [L1](4)):
`ofKraus K = ∑_{b,b'} ⟨e b'|e b⟩ • conjMap (B b) (B b') = gramMap B gram`. -/
theorem channel_eq_gram [DecidableEq a] (X : EnvBox a β E) :
    MatrixMap.ofKraus X.kraus = gramMap X.B X.gram := by
  apply LinearMap.ext
  intro ρ
  rw [ofKraus_apply, gramMap_apply]
  exact sum_kraus_mul_mul_conjTranspose_aux X X ρ

/-- `channel_eq_gram` in the plan's form:
`ofKraus K = ∑_{b,b'} ⟨e b'|e b⟩ • conjMap (B b) (B b')` (`gramMap` unfolded). -/
theorem channel_eq_sum_conjMap [DecidableEq a] (X : EnvBox a β E) :
    MatrixMap.ofKraus X.kraus = ∑ b, ∑ b', X.gram b' b • conjMap (X.B b) (X.B b') :=
  X.channel_eq_gram

/-- The channel depends on the environment vectors only through their Gram matrix: any two
factorisations of the same Gram matrix, even with different environment spaces, give the same
channel (LApp [L1]: "the channel depends only on the Gram matrix"). -/
theorem ofKraus_eq_of_gram_eq [DecidableEq a] {E' : Type*} [Fintype E'] (X : EnvBox a β E)
    (Y : EnvBox a β E') (hB : X.B = Y.B) (hG : X.gram = Y.gram) :
    MatrixMap.ofKraus X.kraus = MatrixMap.ofKraus Y.kraus := by
  rw [channel_eq_gram, channel_eq_gram, hB, hG]

/-- **Gram insertion** (master plan `gram_insertion`; Appendix A: "each environment is untouched
after its call, so we can insert its Gram matrix ... at the end").  An operator `O ⊗ Q` after the
box, with `Q` on the environment register, pulls back to
`Vᴴ (O ⊗ Q) V = ∑_{b,b'} ⟨e b|Q|e b'⟩ • (B b)ᴴ O B b'`: the environment enters only through the
Gram matrix `gramWith Q`. -/
theorem gram_insertion (X : EnvBox a β E) (O : CMatrix a) (Q : CMatrix E) :
    X.isoᴴ * (O ⊗ₖ Q) * X.iso = ∑ b, ∑ b', X.gramWith Q b b' • ((X.B b)ᴴ * O * X.B b') := by
  classical
  -- `(O ⊗ Q) V` is the isometry of the box with branches `O B b` and environment vectors `Q e b`
  have hY : (O ⊗ₖ Q) * X.iso =
      (⟨fun b => O * X.B b, fun b => Q *ᵥ X.e b⟩ : EnvBox a β E).iso := by
    have hOQ : O ⊗ₖ Q = (O ⊗ₖ (1 : CMatrix E)) * ((1 : CMatrix a) ⊗ₖ Q) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hOQ, Matrix.mul_assoc, one_kron_mul_iso_aux]
    exact kron_one_mul_iso_aux O _
  rw [Matrix.mul_assoc, hY]
  refine (conjTranspose_stine_mul_stine X.kraus _).trans ?_
  rw [sum_conjTranspose_kraus_mul_kraus_aux]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  rw [Matrix.mul_assoc]
  rfl

/-- `gram_insertion` for matrix elements: `⟨Vψ|(O ⊗ Q)|Vφ⟩ = ∑_{b,b'} ⟨e b|Q|e b'⟩ ⟨B b ψ|O|B b' φ⟩`
(LApp: "`⟪v, (Q at s) v⟫` = expectation with gram `s` := `⟪e b, Q e b'⟫`"). -/
theorem gram_insertion_inner (X : EnvBox a β E) (O : CMatrix a) (Q : CMatrix E)
    (ψ φ : a → ℂ) :
    star (X.iso *ᵥ ψ) ⬝ᵥ ((O ⊗ₖ Q) *ᵥ (X.iso *ᵥ φ)) =
      ∑ b, ∑ b', X.gramWith Q b b' * (star (X.B b *ᵥ ψ) ⬝ᵥ (O *ᵥ (X.B b' *ᵥ φ))) := by
  rw [star_mulVec_dotProduct_mulVec_aux, gram_insertion, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, star_mulVec_dotProduct_mulVec_aux]

/-- `gram_insertion` in the Schrödinger picture: applying the box, then `Q` on the environment,
then tracing the environment out gives the Gram map of `gramWith Q`:
`Tr_E[(1 ⊗ Q) V ρ Vᴴ] = gramMap B (gramWith Q) ρ`.  For `Q = 1` this is `channel_eq_gram`. -/
theorem gram_insertion_partialTrace [DecidableEq a] (X : EnvBox a β E) (Q : CMatrix E)
    (ρ : CMatrix a) :
    QIT.partialTraceB (((1 : CMatrix a) ⊗ₖ Q) * (X.iso * ρ * X.isoᴴ)) =
      gramMap X.B (X.gramWith Q) ρ := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, one_kron_mul_iso_aux,
    partialTraceB_mul_mul_conjTranspose_aux, krausOf_iso, krausOf_iso, gramMap_apply]
  exact sum_kraus_mul_mul_conjTranspose_aux X ⟨X.B, fun b => Q *ᵥ X.e b⟩ ρ

end Main

/-! ### Constructions -/

section Constructions

variable {a β E : Type*}

/-- The box next to a spectator register `R`: branch operators `B b ⊗ 1_R`, the same environment
vectors (the oracle `A ⊗ id_M` of trees and protocols, and the memory and reference registers of
the purified model). -/
def liftRight (R : Type*) [DecidableEq R] (X : EnvBox a β E) : EnvBox (a × R) β E :=
  ⟨fun b => X.B b ⊗ₖ (1 : CMatrix R), X.e⟩

theorem kraus_liftRight [Fintype β] (R : Type*) [DecidableEq R] (X : EnvBox a β E) (κ : E) :
    (X.liftRight R).kraus κ = X.kraus κ ⊗ₖ (1 : CMatrix R) := by
  ext ⟨x, r⟩ ⟨y, r'⟩
  simp [kraus, liftRight, Matrix.sum_apply, Finset.sum_mul, mul_assoc]

@[simp] theorem gram_liftRight [Fintype E] (R : Type*) [DecidableEq R] (X : EnvBox a β E) :
    (X.liftRight R).gram = X.gram :=
  rfl

@[simp] theorem gramWith_liftRight [Fintype E] (R : Type*) [DecidableEq R] (X : EnvBox a β E)
    (Q : CMatrix E) : (X.liftRight R).gramWith Q = X.gramWith Q :=
  rfl

/-- A gate `U` after the box: branch operators `U * B b` (output rotations, e.g. the terminal
rotations varied by the flows of LC D9). -/
def mulLeft [Fintype a] (U : CMatrix a) (X : EnvBox a β E) : EnvBox a β E :=
  ⟨fun b => U * X.B b, X.e⟩

theorem kraus_mulLeft [Fintype a] [Fintype β] (U : CMatrix a) (X : EnvBox a β E) (κ : E) :
    (X.mulLeft U).kraus κ = U * X.kraus κ := by
  simp only [kraus, mulLeft, Matrix.mul_sum, Matrix.mul_smul]

theorem iso_mulLeft [Fintype a] [Fintype β] [Fintype E] [DecidableEq E] (U : CMatrix a)
    (X : EnvBox a β E) : (X.mulLeft U).iso = (U ⊗ₖ (1 : CMatrix E)) * X.iso := by
  ext ⟨x, κ⟩ y
  rw [iso_apply, kraus_mulLeft, ← krausOf_apply ((U ⊗ₖ (1 : CMatrix E)) * X.iso),
    krausOf_kron_one_mul, krausOf_iso]

@[simp] theorem gram_mulLeft [Fintype a] [Fintype E] (U : CMatrix a) (X : EnvBox a β E) :
    (X.mulLeft U).gram = X.gram :=
  rfl

/-- A gate `V` before the box: branch operators `B b * V` (input gates, e.g. `G_h` at the return
of `B` in LC D13). -/
def mulRight [Fintype a] (V : CMatrix a) (X : EnvBox a β E) : EnvBox a β E :=
  ⟨fun b => X.B b * V, X.e⟩

theorem kraus_mulRight [Fintype a] [Fintype β] (V : CMatrix a) (X : EnvBox a β E) (κ : E) :
    (X.mulRight V).kraus κ = X.kraus κ * V := by
  simp only [kraus, mulRight, Matrix.sum_mul, Matrix.smul_mul]

theorem iso_mulRight [Fintype a] [Fintype β] (V : CMatrix a) (X : EnvBox a β E) :
    (X.mulRight V).iso = X.iso * V := by
  ext ⟨x, κ⟩ y
  rw [iso_apply, kraus_mulRight, ← krausOf_apply (X.iso * V), krausOf_mul, krausOf_iso]

@[simp] theorem gram_mulRight [Fintype a] [Fintype E] (V : CMatrix a) (X : EnvBox a β E) :
    (X.mulRight V).gram = X.gram :=
  rfl

/-- An operator `W : ℂ^E → ℂ^{E'}` on the environment after the box: environment vectors
`W e b` (the bias `√(I + τ x H_u Y_vᵀ)` of a mark, Appendix D; records written on the
environment). -/
def mapEnv {E' : Type*} [Fintype E] (W : Matrix E' E ℂ) (X : EnvBox a β E) : EnvBox a β E' :=
  ⟨X.B, fun b => W *ᵥ X.e b⟩

theorem kraus_mapEnv [Fintype β] [Fintype E] {E' : Type*} (W : Matrix E' E ℂ)
    (X : EnvBox a β E) (κ' : E') : (X.mapEnv W).kraus κ' = ∑ κ, W κ' κ • X.kraus κ := by
  simp only [kraus, mapEnv, Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum,
    smul_smul]
  exact Finset.sum_comm

theorem iso_mapEnv [Fintype a] [DecidableEq a] [Fintype β] [Fintype E] {E' : Type*}
    (W : Matrix E' E ℂ) (X : EnvBox a β E) :
    (X.mapEnv W).iso = ((1 : CMatrix a) ⊗ₖ W) * X.iso :=
  (one_kron_mul_iso_aux W X).symm

/-- After `W` on the environment the Gram matrix is `gramWith (Wᴴ W)`; for the bias of a mark,
`Wᴴ W = I + τ X`, so the Gram matrix, hence the channel, is affine in `τ`. -/
theorem gram_mapEnv [Fintype E] {E' : Type*} [Fintype E'] (W : Matrix E' E ℂ)
    (X : EnvBox a β E) : (X.mapEnv W).gram = X.gramWith (Wᴴ * W) := by
  ext b b'
  simp only [gram_apply, gramWith_apply, mapEnv, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul]

theorem gramWith_mapEnv [Fintype E] {E' : Type*} [Fintype E'] (W : Matrix E' E ℂ)
    (X : EnvBox a β E) (Q : CMatrix E') :
    (X.mapEnv W).gramWith Q = X.gramWith (Wᴴ * Q * W) := by
  ext b b'
  simp only [gramWith_apply, mapEnv, Matrix.star_mulVec, Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]

/-- The box whose environment vectors are the columns of `F : ℂ^β → ℂ^E`, so that
`K κ = ∑_b F κ b • B b` (LApp [L1](3): "choose any `F` with `F†F = G` and set
`K_κ = Σ_β F_{κβ} B_β`"). -/
def ofFactor (B : β → CMatrix a) (F : Matrix E β ℂ) : EnvBox a β E :=
  ⟨B, fun b κ => F κ b⟩

theorem gram_ofFactor [Fintype E] (B : β → CMatrix a) (F : Matrix E β ℂ) :
    (ofFactor B F).gram = Fᴴ * F := by
  ext b b'
  simp [ofFactor, dotProduct, Matrix.mul_apply]

/-- The mixture `s·X + t·Y` of two boxes on the same carrier (Appendix E: `(A + pA')/(1+p)`):
branches `β ⊕ β'`, environment `E ⊕ E'`, environment vectors `√s e b ⊕ 0` and `0 ⊕ √t e' b'`.
Its Kraus family is `√s K ⊕ √t K'` (`kraus_mix_inl`, `kraus_mix_inr`). -/
def mix {β' E' : Type*} (s t : ℝ) (X : EnvBox a β E) (Y : EnvBox a β' E') :
    EnvBox a (β ⊕ β') (E ⊕ E') where
  B := Sum.elim X.B Y.B
  e := Sum.elim (fun b => Sum.elim (fun κ => (Real.sqrt s : ℂ) * X.e b κ) fun _ => 0)
    (fun b' => Sum.elim (fun _ => 0) fun κ' => (Real.sqrt t : ℂ) * Y.e b' κ')

theorem kraus_mix_inl [Fintype β] {β' E' : Type*} [Fintype β'] (s t : ℝ) (X : EnvBox a β E)
    (Y : EnvBox a β' E') (κ : E) :
    (mix s t X Y).kraus (Sum.inl κ) = (Real.sqrt s : ℂ) • X.kraus κ := by
  simp [kraus, mix, Fintype.sum_sum_type, Finset.smul_sum, smul_smul]

theorem kraus_mix_inr [Fintype β] {β' E' : Type*} [Fintype β'] (s t : ℝ) (X : EnvBox a β E)
    (Y : EnvBox a β' E') (κ' : E') :
    (mix s t X Y).kraus (Sum.inr κ') = (Real.sqrt t : ℂ) • Y.kraus κ' := by
  simp [kraus, mix, Fintype.sum_sum_type, Finset.smul_sum, smul_smul]

/-- `√s · conj √s = s` for `s ≥ 0`. -/
private theorem ofReal_sqrt_mul_star_aux {s : ℝ} (hs : 0 ≤ s) :
    (Real.sqrt s : ℂ) * star (Real.sqrt s : ℂ) = (s : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hs]

/-- `conj √s · √s = s` for `s ≥ 0`. -/
private theorem star_ofReal_sqrt_mul_aux {s : ℝ} (hs : 0 ≤ s) :
    star (Real.sqrt s : ℂ) * (Real.sqrt s : ℂ) = (s : ℂ) := by
  rw [mul_comm]
  exact ofReal_sqrt_mul_star_aux hs

/-- The channel of the mixture is the mixture of the channels (for `s, t ≥ 0`). -/
theorem channel_mix [Fintype a] [DecidableEq a] [Fintype β] [Fintype E] {β' E' : Type*}
    [Fintype β'] [Fintype E'] {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (X : EnvBox a β E)
    (Y : EnvBox a β' E') :
    MatrixMap.ofKraus (mix s t X Y).kraus =
      (s : ℂ) • MatrixMap.ofKraus X.kraus + (t : ℂ) • MatrixMap.ofKraus Y.kraus := by
  apply LinearMap.ext
  intro ρ
  have hinl : ∀ κ, (mix s t X Y).kraus (Sum.inl κ) * ρ * ((mix s t X Y).kraus (Sum.inl κ))ᴴ =
      (s : ℂ) • (X.kraus κ * ρ * (X.kraus κ)ᴴ) := by
    intro κ
    rw [kraus_mix_inl, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ofReal_sqrt_mul_star_aux hs]
  have hinr : ∀ κ', (mix s t X Y).kraus (Sum.inr κ') * ρ * ((mix s t X Y).kraus (Sum.inr κ'))ᴴ =
      (t : ℂ) • (Y.kraus κ' * ρ * (Y.kraus κ')ᴴ) := by
    intro κ'
    rw [kraus_mix_inr, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ofReal_sqrt_mul_star_aux ht]
  rw [ofKraus_apply, Fintype.sum_sum_type, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, ofKraus_apply, ofKraus_apply, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun κ _ => hinl κ
  · exact Finset.sum_congr rfl fun κ' _ => hinr κ'

/-- A convex mixture of complete boxes is complete ([H1](5): `(A + pA')/(1+p)` is a channel). -/
theorem mix_complete [Fintype a] [DecidableEq a] [Fintype β] [Fintype E] {β' E' : Type*}
    [Fintype β'] [Fintype E'] {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    {X : EnvBox a β E} {Y : EnvBox a β' E'} (hX : ∑ κ, (X.kraus κ)ᴴ * X.kraus κ = 1)
    (hY : ∑ κ', (Y.kraus κ')ᴴ * Y.kraus κ' = 1) :
    ∑ κ, ((mix s t X Y).kraus κ)ᴴ * (mix s t X Y).kraus κ = 1 := by
  calc ∑ κ, ((mix s t X Y).kraus κ)ᴴ * (mix s t X Y).kraus κ
      = (s : ℂ) • ∑ κ, (X.kraus κ)ᴴ * X.kraus κ +
          (t : ℂ) • ∑ κ', (Y.kraus κ')ᴴ * Y.kraus κ' := by
        rw [Fintype.sum_sum_type, Finset.smul_sum, Finset.smul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun κ _ => ?_
          rw [kraus_mix_inl, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, star_ofReal_sqrt_mul_aux hs]
        · refine Finset.sum_congr rfl fun κ' _ => ?_
          rw [kraus_mix_inr, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, star_ofReal_sqrt_mul_aux ht]
    _ = 1 := by
        rw [hX, hY, ← add_smul, ← Complex.ofReal_add, hst, Complex.ofReal_one, one_smul]

end Constructions

/-! ### Continuity in the hidden parameters -/

/-- The isometry depends continuously on parameters on which the branch operators and the
environment vectors depend continuously (LC §5.4 `Family`: `contA : Continuous VA`). -/
theorem continuous_iso {a β E Θ : Type*} [TopologicalSpace Θ] [Fintype β]
    (X : Θ → EnvBox a β E) (hB : ∀ b, Continuous fun θ => (X θ).B b)
    (he : ∀ b κ, Continuous fun θ => (X θ).e b κ) :
    Continuous fun θ => (X θ).iso := by
  refine continuous_matrix fun p y => ?_
  simp only [iso, stine_apply, kraus, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact continuous_finsetSum _ fun b _ => (he b p.2).mul ((hB b).matrix_elem p.1 y)

end EnvBox

end
end Indefinite.TC
