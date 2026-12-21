import Indefinite.TDMixedUnitaryA
import Indefinite.TCHaarBlocks

/-!
# Mixed-unitary channels: contractions, the selector channel, uniform mixtures (`TDMixedUnitary`)

Tier D.  Coverage audit coverage review, section "Gaps", module `TDMixedUnitary`, gap ids
**TD-20**, **TD-23** and **TD-24**.  The definitions (`IsMixedUnitary`, `IsUnitaryMixture`,
`unitaryConj`, `mixedUnitaryKraus`, `uniformKraus`, `IsContraction`, `matAbs`, `matDefect`,
`signOf`, `signRealization`, `selectorUnitary`) and the algebra that needs no analysis are in
`TDMixedUnitaryA`; read its header for the conventions.  The gaps TD-21, TD-22, TD-25 and TD-26
need Tier C and belong to Tier D part 2, which reuses `IsMixedUnitary`, `uniformKraus` and the
transfer theorems `simulationError_le_of_uniform` and `plusError_le_of_uniform`.

## Paper (`readypaper/sections`)

* **TD-20**, `force.tex:97-100` (`sec:both`): "Take `X,Y,Z` to be the leading `n×n` blocks of
  independent Haar unitaries of size `2n`. Each mean in the table is a contraction. To realize
  it, replace every singular value `s` by `s ± i√(1-s²)` with one shared fair sign."  The table
  (`force.tex:88-95`, "Reducing each overlap by a factor `η=γ/b` gives") lists the means
  `E L₀ = ηX̄`, `E L₁ = Z†` at `A` and `E L₀ = ηȲ`, `E L₁ = Z̄` at `B`.
* **TD-23**, `force.tex:475-478` (`sec:completion`): "Let `E` have Kraus operators
  `|1⟩⟨0| ⊗ A_i` and `|0⟩⟨1| ⊗ B_j`. Measure the selector qubit, call the indicated box and flip
  the selector. If both boxes are mixed unitary, so is `E`, by dephasing and using controlled
  unitaries."
* **TD-24**, `force.tex:494-498`: "Uniform mixtures suffice by continuity, since repetitions
  approximate any weights. Thus for all sufficiently large `d` the approximation lower bound
  already holds for uniform mixtures of unitaries on the original `d` levels. The number of
  unitaries may grow with `d` and the required accuracy."  The error is the one of
  `intro.tex:78`, `sup_{A,B} ½‖QC[A,B] - SW[A,B]‖_◇ ≤ ε`, and of Theorem 2
  (`thm:simulation-summary`, `intro.tex:99-108`): "The lower bound holds even when `A=B` and the
  control starts in `|+⟩`."

## How the claims are read

**TD-20.**
* *Each mean in the table is a contraction* (`table_means_isContraction`): for all unitaries
  `X̂, Ŷ, Ẑ` of size `2n` (on `ι ⊕ ι`, `n = card ι`) with leading blocks `X = TC.block X̂`, `Y`,
  `Z` (`TCHaarBlocks`), and every `0 ≤ η ≤ 1`, the four means `ηX̄`, `Z†`, `ηȲ`, `Z̄`
  (`X̄ = X.map star`, the entrywise conjugate) are contractions, `Mᴴ M ≤ 1`.  It is stated for
  every unitary, hence holds surely for independent Haar unitaries.  `η = γ/b` lies in `[0, 1]`
  because `b ≥ 1` (`force.tex:70`, "Suppose `1 ≤ b ≤ αn`") and `γ ≤ 1` (`force.tex:100`, "Take
  `δ,γ,α` sufficiently small").
* *To realize it* (`contraction_sign_realization`): a mean `M` is realized by a random unitary
  `L` with `E L = M`.  A contraction `M` has a polar decomposition `M = W|M|` with `W` unitary,
  and for every such `W` and both values of the shared fair sign `σ` the matrix
  `W(|M| + σ i √(1-|M|²))` is unitary; the average of the two is `M`.
  `contraction_eq_average_unitaries` is the existential form of the audit sketch.
* *Replace every singular value `s` by `s ± i√(1-s²)` with one shared fair sign*
  (`signRealization_of_svd`, `svd_sign_realization`): for a singular value decomposition
  `M = P diag(s) Qᴴ`, the unitary `W = PQᴴ` satisfies `M = W|M|`, the realization is
  `P diag(s + σ i √(1-s²)) Qᴴ`, with one sign `σ` for all singular values, and for a contraction
  these two matrices are unitary with average `M`.  (Mathlib has no SVD; the decomposition is a
  hypothesis.)  The sign is shared by the singular values of one mean; the `L_r` are drawn
  independently, with fresh coins on each call (`force.tex:32-33`, `force.tex:82`), so different
  means and different calls use independent signs.

**TD-23.**
* *Mixed unitary* is `IsMixedUnitary` of `TDMixedUnitaryA`: a finite convex combination of
  unitary conjugations.  It is a predicate on the map `MatrixMap.ofKraus A`, so it does not
  depend on the Kraus family that presents a box.
* *If both boxes are mixed unitary, so is `E`* (`selector_isMixedUnitary`), for the selector
  channel `selectorKraus A B` of `Selector.lean` (Kraus operators `|1⟩⟨0| ⊗ A_i` and
  `|0⟩⟨1| ⊗ B_j`).  No completeness hypothesis is needed.
* *By dephasing and using controlled unitaries* (`selector_isUnitaryMixture`): the explicit
  mixture over `κA × κB × Bool`, with weights `wₖ vₗ / 2` and unitaries
  `selectorUnitary Uₖ Vₗ s = X_sel · (|0⟩⟨0| ⊗ Uₖ + |1⟩⟨1| ⊗ Vₗ) · Z_sel^s`.

**TD-24.**
* *Repetitions approximate any weights* (`exists_repetition_approx`): for probability weights
  `w` on `κ`, unitaries `U` and every `K ≥ 1`, some list `U ∘ f` of `K` unitaries taken from `U`
  (each `Uₖ` repeated `#f⁻¹(k)` times) has a uniform mixture within half diamond distance
  `card κ / K` of `∑ₖ wₖ Uₖ(·)Uₖᴴ`.  `exists_uniform_approx`: every mixed-unitary channel has a
  constant `N` such that, for every `K ≥ 1`, a uniform mixture of `K` unitaries lies within `N/K`.
  "Approximate" is read as: the half diamond distance tends to `0`, with the explicit rate `N/K`.
* *By continuity* (`simulationError_lipschitz`, `plusError_lipschitz`): the error is Lipschitz in
  each box for the half diamond distance:
  `|err(A,B) - err(A',B')| ≤ (c_A + 1)·◇(A,A') + (c_B + 1)·◇(B,B')`, where
  `c_A = TC.boxCalls false tree` and `c_B = TC.boxCalls true tree` count the calls to each box on
  the worst path (`diamond_treeChannel_le`) and the `+1` is the switch
  (`diamond_fullSwitchChannel_le`).  For the plus error the constant is `c_A + c_B + 2`.
* *Uniform mixtures suffice* (`simulationError_le_of_uniform`, `plusError_le_of_uniform`): if a
  circuit has error `≤ ε` for every pair of uniform mixtures of `K` unitaries on `ℂ^d` (every
  `K ≥ 1`, the same `K` for both boxes), then it has error `≤ ε` for every pair of mixed-unitary
  boxes.  For the plus error the hypothesis is for every uniform mixture `A = B`.  The
  contrapositives (`exists_uniform_simulationError_gt`, `exists_uniform_plusError_gt`) are the
  step from "the approximation lower bound holds for mixed-unitary boxes" to "it already holds
  for uniform mixtures": a mixed-unitary pair with error `> ε` yields a pair of uniform mixtures
  of some number `K` of unitaries with error `> ε`.  This `K` depends on the circuit, on `d` and
  on `ε` ("The number of unitaries may grow with `d` and the required accuracy").  The theorems
  hold for every circuit and every `d ≥ 1`, so in particular "for all sufficiently large `d`".
  The lower bound for uniform mixtures itself (constants, threshold `d₀`) is gap TD-25 of Tier D
  part 2, which combines these transfer theorems with the hard families of TD-21.

## Standing assumptions

* `d ≥ 1` (`[NeZero d]`), as in `TC.simulationError` (the paper has `d ≥ 2`), and `K ≥ 1`
  (`[NeZero K]`) for uniform mixtures of `K` unitaries.
* `Nonempty X` wherever a diamond distance on `X` is taken (QIT's `diamondTraceDistance` is
  defined for a nonempty input).
* `0 ≤ η ≤ 1` in `table_means_isContraction` (see TD-20 above).

## Mirrors and conventions

`TC.simulationError` and `TC.boxCalls` (`TCBase`) are definitionally equal to the frozen
`Indefinite.simulationError` and `Indefinite.boxCalls` of `QueryCost.lean` (checked by `rfl`, see
`TCBase`).  `TC.plusError` is the quantity that the frozen `simulation_lower_bound_plus` states
inline.  This file does not import `Indefinite.QueryCost`.  Diamond distances are QIT's
`Channel.diamondTraceDistance`, which is already half the diamond norm (`½‖·‖_◇`, with a reference
system of the input's size).  Box `A` is `query false` and box `B` is `query true`.

## Main declarations

* TD-20: `table_means_isContraction`, `contraction_sign_realization`,
  `contraction_eq_average_unitaries`, `signRealization_of_svd`, `svd_sign_realization`.
* TD-23: `selector_isUnitaryMixture`, `selector_isMixedUnitary`.
* TD-24: `exists_repetition_approx`, `exists_uniform_approx`, `simulationError_lipschitz`,
  `plusError_lipschitz`, `simulationError_le_of_uniform`, `plusError_le_of_uniform`,
  `exists_uniform_simulationError_gt`, `exists_uniform_plusError_gt`.  Auxiliary:
  `diamond_prod_id_le` (stabilization), `diamond_treeChannel_le`,
  `diamond_fullSwitchChannel_le`, `diamond_plusSwitchChannel_le`.

## Deviations from the audit sketch

* TD-20: besides the existential `contraction_eq_average_unitaries` of the sketch, the explicit
  realization `contraction_sign_realization` (for every polar factor `W`), the singular-value
  forms `signRealization_of_svd` and `svd_sign_realization`, and the table lemma
  `table_means_isContraction` (reusing `TC.block`).  The sketch's existential alone covers
  neither "with one shared fair sign" nor "each mean in the table is a contraction".  The sketch
  comment "one shared sign for all blocks of the table" is not followed: the paper draws `L₀, L₁`
  independently with fresh coins on each call (`force.tex:32-33`, `force.tex:82`), so the sign is
  shared by the singular values of one mean.
* `IsMixedUnitary` is defined in `TDMixedUnitaryA` (the sketch lists it under TD-21), factored
  through `IsUnitaryMixture` with the real weights acting through `ℝ → ℂ`; same content.
* TD-23: the explicit mixture `selector_isUnitaryMixture` is added.
* TD-24: the approximation is stated with the rate `N/K` for every `K ≥ 1` instead of
  `∀ η > 0, ∃ K, …`.  The continuity constant is `boxCalls + 1` instead of `boxCalls + 2`
  (stronger; the switch is `1`-Lipschitz in each box).  The plus version and the transfer
  theorems are added; their hypotheses have the form of the TD-25 sketch.

## Proof routes

* `table_means_isContraction`: `IsContraction M ↔ ‖M‖ ≤ 1` (L2 operator norm, `TCOpNormA`) and
  `TC.norm_block_le`; `(X.map star)ᴴ (X.map star) = (Xᴴ X)ᵀ`, and the transpose preserves the
  Loewner order; `Z Zᴴ ≤ 1 ↔ Zᴴ Z ≤ 1`; `η² ≤ 1`.
* `contraction_sign_realization`: existence of a unitary polar factor `W` (complete
  `TC.polarPart M` on the kernel of `|M|`, or use an eigenbasis of `Mᴴ M`).  For any `W`:
  `matAbs M` and `matDefect M` are Hermitian and commute (`TC.cfc_mul_cfc`), and
  `matAbs M ^ 2 + matDefect M ^ 2 = 1` (`TC.cfc_add_cfc`, with the spectrum of `Mᴴ M` in
  `[0, 1]`); hence `|M| + σ i √(1-|M|²)` is unitary, so is its product with `W`
  (`Matrix.mem_unitaryGroup_iff'`), and the sum over `σ` is `2 W|M| = 2M`.
* `signRealization_of_svd`: `Mᴴ M = Q diag(s²) Qᴴ`, `TC.cfc_unitary_conj`, and `cfc` of a real
  diagonal matrix.
* `selector_isUnitaryMixture`: `LinearMap.ext`; write the input as `fromBlocks P Q R S`; both
  sides are `fromBlocks (B S) 0 0 (A P)`: the fair phase removes the off-diagonal blocks,
  `ctrlUnitary` acts blockwise and `selFlip` swaps the diagonal blocks; `∑ w = ∑ v = 1`.
* `diamond_prod_id_le`: purify the state of input ⊗ reference, Schmidt-decompose it across the
  input, and use the invariance of the trace distance under isometries of the reference.
* `diamond_treeChannel_le`: induction on the tree, for a nonempty input type.  `stop`:
  `TC.diamond_self`.  `query`: triangle inequality, `TC.diamond_precompose_le_of_embedding` (the
  identity embedding), `TC.diamond_postcompose_le`, the oracle is `A ⊗ id_M`
  (`TC.oracleChannel_map`), and `diamond_prod_id_le`.  `node`: triangle inequality over the
  outcomes and stabilization for the subnormalized branch states; an instrument out of a
  nonempty system has nonempty output and outcome types.
* `diamond_fullSwitchChannel_le`: for a fixed `B`, `SW[A,B] = Post_B ∘ (A ⊗ id) ∘ Pre_B`, with a
  unitary dilation of `B` applied before `A` on control `1` and after `A` on control `0`;
  `TC.diamond_sandwich_le` and `diamond_prod_id_le`; the same for `B`; triangle inequality.
  `diamond_plusSwitchChannel_le`: `fullSwitch_prepare_plus` and
  `TC.diamond_precompose_le_of_embedding`.
* `simulationError_lipschitz`, `plusError_lipschitz`: the reverse triangle inequality for `◇`
  (`TC.diamond_triangle`, `TC.diamond_comm`) and the lemmas above.
* `exists_repetition_approx`: round `K wₖ` down except at one index, which takes the remainder;
  `f` lists each `k` that many times; `◇ ≤ ½ ∑ₖ |wₖ - nₖ/K| ≤ (card κ - 1)/K`, because
  `(U(·)Uᴴ) ⊗ id` preserves the trace norm.
* `simulationError_le_of_uniform`: `exists_uniform_approx` for `A` and for `B` with a common `K`,
  then `simulationError_lipschitz`: `err(A,B) ≤ ε + C/K` for every `K ≥ 1`.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT
open ICO.EmbeddingChannels (krausChannel)

namespace Indefinite.TD

noncomputable section

/-! ### TD-20: the means of the table and their realization by two unitaries -/

section Contraction

variable {n : Type} [Fintype n] [DecidableEq n]

section ContractionAux

open scoped Matrix.Norms.L2Operator

private theorem norm_map_star_le (M : Matrix n n ℂ) : ‖M.map star‖ ≤ ‖M‖ := by
  refine TC.norm_le_of_sum_norm_sq_le (norm_nonneg M) fun v => ?_
  have hv : ∀ i, ‖((M.map star) *ᵥ v) i‖ ^ 2 = ‖(M *ᵥ star v) i‖ ^ 2 := by
    intro i
    have h1 : ((M.map star) *ᵥ v) i = star ((M *ᵥ star v) i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.star_apply, star_sum, star_mul',
        star_star, mul_comm]
    rw [h1, norm_star]
  have hvs : ∑ j, ‖(star v) j‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply, norm_star]
  simp_rw [hv]
  calc ∑ i, ‖(M *ᵥ star v) i‖ ^ 2
      ≤ ‖M‖ ^ 2 * ∑ j, ‖(star v) j‖ ^ 2 := TC.sum_norm_sq_mulVec_le M (star v)
    _ = ‖M‖ ^ 2 * ∑ j, ‖v j‖ ^ 2 := by rw [hvs]

private theorem isContraction_of_norm_le_one (M : Matrix n n ℂ) (hM : ‖M‖ ≤ 1) :
    IsContraction M :=
  TC.TCDiamondOpsAux.conjTranspose_mul_self_le_one hM

private theorem table_means_isContraction_aux {ι : Type} [Fintype ι] [DecidableEq ι]
    (Xh Yh Zh : LC.U (ι ⊕ ι)) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    IsContraction ((η : ℂ) • (TC.block Xh).map star) ∧ IsContraction (TC.block Zh)ᴴ ∧
      IsContraction ((η : ℂ) • (TC.block Yh).map star) ∧
      IsContraction ((TC.block Zh).map star) := by
  have hη : ‖(η : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hη0]
    exact hη1
  have hX : ‖(η : ℂ) • (TC.block Xh).map star‖ ≤ 1 := by
    rw [norm_smul]
    exact mul_le_one₀ hη (norm_nonneg _) ((norm_map_star_le _).trans (TC.norm_block_le Xh))
  have hZadj : ‖(TC.block Zh)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact TC.norm_block_le Zh
  have hY : ‖(η : ℂ) • (TC.block Yh).map star‖ ≤ 1 := by
    rw [norm_smul]
    exact mul_le_one₀ hη (norm_nonneg _) ((norm_map_star_le _).trans (TC.norm_block_le Yh))
  have hZbar : ‖(TC.block Zh).map star‖ ≤ 1 :=
    (norm_map_star_le _).trans (TC.norm_block_le Zh)
  exact ⟨isContraction_of_norm_le_one _ hX, isContraction_of_norm_le_one _ hZadj,
    isContraction_of_norm_le_one _ hY, isContraction_of_norm_le_one _ hZbar⟩

end ContractionAux

/-- **TD-20: each mean in the table is a contraction** (`force.tex:97-98`: "Take `X,Y,Z` to be
the leading `n×n` blocks of independent Haar unitaries of size `2n`. Each mean in the table is a
contraction.").  The table (`force.tex:88-95`, "Reducing each overlap by a factor `η=γ/b`
gives") has the means `ηX̄` and `Z†` at `A`, `ηȲ` and `Z̄` at `B`.  Here `X = TC.block X̂` is the
leading block of a unitary `X̂` of size `2n` on `ι ⊕ ι` (likewise `Y`, `Z`), `X̄ = X.map star` is
the entrywise complex conjugate, and `0 ≤ η ≤ 1` (`η = γ/b` with `b ≥ 1` and `γ ≤ 1`).  The
claim holds for every unitary, so independence and the Haar measure play no role. -/
theorem table_means_isContraction {ι : Type} [Fintype ι] [DecidableEq ι]
    (Xh Yh Zh : LC.U (ι ⊕ ι)) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    IsContraction ((η : ℂ) • (TC.block Xh).map star) ∧ IsContraction (TC.block Zh)ᴴ ∧
      IsContraction ((η : ℂ) • (TC.block Yh).map star) ∧
      IsContraction ((TC.block Zh).map star) :=
  table_means_isContraction_aux Xh Yh Zh hη0 hη1

private theorem exists_unitary_polar (M : Matrix n n ℂ) :
    ∃ W : Matrix.unitaryGroup n ℂ, (W : Matrix n n ℂ) * matAbs M = M := by
  have hpos := Matrix.posSemidef_conjTranspose_mul_self M
  have hGram : (matAbs M)ᴴ * ((matAbs M)ᴴ)ᴴ = Mᴴ * (Mᴴ)ᴴ := by
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
      matAbs, TC.cfc_conjTranspose, TC.cfc_sqrt_mul_self hpos]
  obtain ⟨V, hV⟩ :=
    QIT.ReferenceIsometry.exists_eq_mul_transpose_of_mul_conjTranspose_eq
      (matAbs M)ᴴ Mᴴ hGram le_rfl
  let Wmat : Matrix n n ℂ := (V.matrixᵀ)ᴴ
  have hWmem : Wmat ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have h1 : Wmatᴴ * Wmat = (V.matrixᴴ * V.matrix)ᵀ := by
      rw [Matrix.transpose_mul]
      simp only [Wmat, Matrix.conjTranspose_conjTranspose]
      rfl
    rw [h1, V.isometry, Matrix.transpose_one]
  refine ⟨⟨Wmat, hWmem⟩, ?_⟩
  have hV' := congrArg Matrix.conjTranspose hV
  rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] at hV'
  exact hV'.symm

private theorem matAbs_sq_add_matDefect_sq (M : Matrix n n ℂ) (hM : IsContraction M) :
    matAbs M * matAbs M + matDefect M * matDefect M = 1 := by
  have hpos := Matrix.posSemidef_conjTranspose_mul_self M
  have hspec0 : ∀ x ∈ spectrum ℝ (Mᴴ * M), 0 ≤ x :=
    TC.spectrum_nonneg_of_posSemidef hpos
  have hspec1 : ∀ x ∈ spectrum ℝ (Mᴴ * M), x ≤ 1 :=
    (TC.le_smul_one_iff hpos.isHermitian 1).mp (by simpa [IsContraction] using hM)
  rw [matAbs, matDefect, TC.cfc_mul_cfc, TC.cfc_mul_cfc, TC.cfc_add_cfc]
  have hkey : ∀ x ∈ spectrum ℝ (Mᴴ * M),
      Real.sqrt x * Real.sqrt x + Real.sqrt (1 - x) * Real.sqrt (1 - x) = (1 : ℝ) := by
    intro x hx
    rw [Real.mul_self_sqrt (hspec0 x hx), Real.mul_self_sqrt (sub_nonneg.mpr (hspec1 x hx))]
    ring
  rw [cfc_congr hkey, TC.cfc_const_eq hpos.isHermitian 1, Complex.ofReal_one, one_smul]

private theorem matAbs_mul_matDefect (M : Matrix n n ℂ) :
    matAbs M * matDefect M = matDefect M * matAbs M := by
  rw [matAbs, matDefect, TC.cfc_mul_cfc, TC.cfc_mul_cfc]
  congr 1
  funext x
  exact mul_comm _ _

/-- **TD-20: realizing a contraction with one shared fair sign** (`force.tex:98-100`: "Each mean
in the table is a contraction. To realize it, replace every singular value `s` by `s ± i√(1-s²)`
with one shared fair sign.").  A contraction `M` has a polar decomposition `M = W|M|` with `W`
unitary, and for **every** such `W` and both values of the shared sign `σ` the matrix
`signRealization W M σ = W(|M| + σ i √(1-|M|²))` is unitary, and the fair average of the two is
`M`.  So the random unitary `L = signRealization W M σ`, with `σ` a fair sign, has mean
`E L = M`: "realize" is read as "is the mean of a random unitary".  The one sign `σ` is shared by
all singular values of the one mean `M`; different means use independent signs ("Draw `L₀,L₁`
independently", `force.tex:82`; "any coins used by `L_r,W_r` are fresh on each call",
`force.tex:32-33`).  Since the statement holds for every polar factor `W`, it applies to
`W = PQᴴ` of any singular value decomposition `M = P diag(s) Qᴴ`; with `signRealization_of_svd`
this gives the singular-value form `svd_sign_realization`. -/
theorem contraction_sign_realization (M : Matrix n n ℂ) (hM : IsContraction M) :
    (∃ W : Matrix.unitaryGroup n ℂ, (W : Matrix n n ℂ) * matAbs M = M) ∧
      ∀ W : Matrix.unitaryGroup n ℂ, (W : Matrix n n ℂ) * matAbs M = M →
        (∀ σ : Bool, signRealization (W : Matrix n n ℂ) M σ ∈ Matrix.unitaryGroup n ℂ) ∧
          (1 / 2 : ℂ) • ∑ σ : Bool, signRealization (W : Matrix n n ℂ) M σ = M := by
  refine ⟨exists_unitary_polar M, fun W hW => ⟨fun σ => ?_, ?_⟩⟩
  · have hphase : matAbs M + (signOf σ * Complex.I) • matDefect M ∈ Matrix.unitaryGroup n ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul]
      have hA : (matAbs M)ᴴ = matAbs M := TC.cfc_conjTranspose _ _
      have hD : (matDefect M)ᴴ = matDefect M := TC.cfc_conjTranspose _ _
      have hcstar : star (signOf σ * Complex.I) = -(signOf σ * Complex.I) := by
        cases σ <;> simp [signOf]
      have hcnorm : -(signOf σ * Complex.I) * (signOf σ * Complex.I) = 1 := by
        cases σ <;> simp [signOf]
      rw [hA, hD, hcstar, add_mul, mul_add, mul_add, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcnorm, one_smul, neg_smul,
        matAbs_mul_matDefect]
      calc matAbs M * matAbs M + (signOf σ * Complex.I) • (matDefect M * matAbs M) +
            (-((signOf σ * Complex.I) • (matDefect M * matAbs M)) + matDefect M * matDefect M)
          = matAbs M * matAbs M + matDefect M * matDefect M := by abel
        _ = 1 := matAbs_sq_add_matDefect_sq M hM
    exact Submonoid.mul_mem _ W.2 hphase
  · rw [Fintype.sum_bool]
    simp only [signRealization, signOf, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul,
      neg_smul, ← Matrix.mul_add]
    have hadd : (matAbs M + Complex.I • matDefect M) + (matAbs M + -(Complex.I • matDefect M)) =
        (2 : ℂ) • matAbs M := by
      rw [two_smul]
      abel
    rw [hadd, Matrix.mul_smul, smul_smul]
    norm_num
    exact hW

/-- **TD-20, existential form** (the audit sketch; `force.tex:98-100`, "Each mean in the table
is a contraction. To realize it, replace every singular value `s` by `s ± i√(1-s²)` with one
shared fair sign."): every contraction is the average of two unitaries. -/
theorem contraction_eq_average_unitaries (M : Matrix n n ℂ) (hM : IsContraction M) :
    ∃ U : Bool → Matrix.unitaryGroup n ℂ, (1 / 2 : ℂ) • ∑ σ : Bool, (U σ : Matrix n n ℂ) = M := by
  obtain ⟨⟨W, hW⟩, hall⟩ := contraction_sign_realization M hM
  obtain ⟨hU, hsum⟩ := hall W hW
  exact ⟨fun σ => ⟨signRealization (W : Matrix n n ℂ) M σ, hU σ⟩, hsum⟩

private theorem cfc_diagonal_real (d : n → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal (fun i => (d i : ℂ))) = Matrix.diagonal (fun i => (f (d i) : ℂ)) := by
  set D : Matrix n n ℂ := Matrix.diagonal (fun i => (d i : ℂ))
  have hD : D.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, D, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun h' => h h'.symm
      simp [h, h']
  have hzero : ∀ (ℓ : ℝ) (i j : n), ℓ ≠ d i → TC.specProj D ℓ i j = 0 := by
    intro ℓ i j hne
    have hm := congrFun (congrFun (TC.mul_specProj hD ℓ) i) j
    simp only [D, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at hm
    have hsub : ((d i : ℂ) - (ℓ : ℂ)) * TC.specProj D ℓ i j = 0 := by
      rw [sub_mul]
      exact sub_eq_zero.mpr hm
    have hneC : (d i : ℂ) - (ℓ : ℂ) ≠ 0 := by
      intro h0
      exact hne (Complex.ofReal_injective (sub_eq_zero.mp h0).symm)
    exact (mul_eq_zero.mp hsub).resolve_left hneC
  rw [TC.cfc_eq_sum_specProj hD f]
  ext i j
  rw [Matrix.sum_apply]
  have hsum : ∑ ℓ ∈ TC.specVals D, ((f ℓ : ℂ) • TC.specProj D ℓ) i j =
      (f (d i) : ℂ) * (∑ ℓ ∈ TC.specVals D, TC.specProj D ℓ) i j := by
    rw [Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    by_cases h : ℓ = d i
    · rw [h]
    · rw [hzero ℓ i j h, mul_zero, mul_zero]
  rw [hsum, TC.sum_specProj hD, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- **TD-20: the singular values** (`force.tex:99-100`: "replace every singular value `s` by
`s ± i√(1-s²)` with one shared fair sign").  If `M = P diag(s) Qᴴ` with `P`, `Q` unitary and
`s ≥ 0` (a singular value decomposition), then `W = P Qᴴ` satisfies `M = W|M|`, and the sign
realization of `M` is `P diag(s + σ i √(1 - s²)) Qᴴ`: every singular value `s` is replaced by
`s + σ i √(1 - s²)`, with the same sign `σ` for all of them. -/
theorem signRealization_of_svd (M : Matrix n n ℂ) (P Q : Matrix.unitaryGroup n ℂ) (s : n → ℝ)
    (hs : ∀ i, 0 ≤ s i)
    (hM : M = (P : Matrix n n ℂ) * Matrix.diagonal (fun i => (s i : ℂ)) * (Q : Matrix n n ℂ)ᴴ) :
    (P : Matrix n n ℂ) * (Q : Matrix n n ℂ)ᴴ * matAbs M = M ∧
      ∀ σ : Bool, signRealization ((P : Matrix n n ℂ) * (Q : Matrix n n ℂ)ᴴ) M σ =
        (P : Matrix n n ℂ) *
          Matrix.diagonal
            (fun i => (s i : ℂ) + signOf σ * Complex.I * (Real.sqrt (1 - s i ^ 2) : ℂ)) *
          (Q : Matrix n n ℂ)ᴴ := by
  have hP : (P : Matrix n n ℂ)ᴴ * (P : Matrix n n ℂ) = 1 :=
    TC.isometry_of_mem_unitaryGroup P.2
  have hQ : (Q : Matrix n n ℂ)ᴴ * (Q : Matrix n n ℂ) = 1 :=
    TC.isometry_of_mem_unitaryGroup Q.2
  have hD : (Matrix.diagonal (fun i => (s i : ℂ)))ᴴ = Matrix.diagonal (fun i => (s i : ℂ)) := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun h' => h h'.symm
      simp [h, h']
  have hGram : Mᴴ * M =
      (Q : Matrix n n ℂ) * Matrix.diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) * (Q : Matrix n n ℂ)ᴴ := by
    rw [hM, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD]
    calc (Q : Matrix n n ℂ) * (Matrix.diagonal (fun i => (s i : ℂ)) * (P : Matrix n n ℂ)ᴴ) *
          ((P : Matrix n n ℂ) * Matrix.diagonal (fun i => (s i : ℂ)) * (Q : Matrix n n ℂ)ᴴ)
        = (Q : Matrix n n ℂ) * Matrix.diagonal (fun i => (s i : ℂ)) *
            ((P : Matrix n n ℂ)ᴴ * (P : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => (s i : ℂ)) * (Q : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (Q : Matrix n n ℂ) *
            (Matrix.diagonal (fun i => (s i : ℂ)) * Matrix.diagonal (fun i => (s i : ℂ))) *
            (Q : Matrix n n ℂ)ᴴ := by
          rw [hP, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (Q : Matrix n n ℂ) * Matrix.diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) *
            (Q : Matrix n n ℂ)ᴴ := by
          have hsq : (fun i => (s i : ℂ) * (s i : ℂ)) = fun i => ((s i ^ 2 : ℝ) : ℂ) := by
            funext i
            push_cast
            ring
          rw [Matrix.diagonal_mul_diagonal, hsq]
  have habs : matAbs M =
      (Q : Matrix n n ℂ) * Matrix.diagonal (fun i => (s i : ℂ)) * (Q : Matrix n n ℂ)ᴴ := by
    rw [matAbs, hGram, TC.cfc_unitary_conj Q.2, cfc_diagonal_real]
    have hsq : (fun i => (Real.sqrt (s i ^ 2) : ℂ)) = fun i => (s i : ℂ) := by
      funext i
      rw [Real.sqrt_sq (hs i)]
    rw [hsq]
  have hdef : matDefect M =
      (Q : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.sqrt (1 - s i ^ 2) : ℂ)) *
        (Q : Matrix n n ℂ)ᴴ := by
    rw [matDefect, hGram, TC.cfc_unitary_conj Q.2, cfc_diagonal_real]
  refine ⟨?_, fun σ => ?_⟩
  · rw [habs, hM]
    calc (P : Matrix n n ℂ) * (Q : Matrix n n ℂ)ᴴ *
          ((Q : Matrix n n ℂ) * Matrix.diagonal (fun i => (s i : ℂ)) * (Q : Matrix n n ℂ)ᴴ)
        = (P : Matrix n n ℂ) * ((Q : Matrix n n ℂ)ᴴ * (Q : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => (s i : ℂ)) * (Q : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (P : Matrix n n ℂ) * Matrix.diagonal (fun i => (s i : ℂ)) * (Q : Matrix n n ℂ)ᴴ := by
          rw [hQ, Matrix.mul_one]
  · rw [signRealization, habs, hdef]
    have hdiag :
        (Q : Matrix n n ℂ) * Matrix.diagonal (fun i => (s i : ℂ)) * (Q : Matrix n n ℂ)ᴴ +
          (signOf σ * Complex.I) •
            ((Q : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.sqrt (1 - s i ^ 2) : ℂ)) *
              (Q : Matrix n n ℂ)ᴴ) =
        (Q : Matrix n n ℂ) *
          Matrix.diagonal
            (fun i => (s i : ℂ) + signOf σ * Complex.I * (Real.sqrt (1 - s i ^ 2) : ℂ)) *
          (Q : Matrix n n ℂ)ᴴ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add,
        ← Matrix.diagonal_smul, ← Matrix.diagonal_add]
      rfl
    rw [hdiag]
    calc (P : Matrix n n ℂ) * (Q : Matrix n n ℂ)ᴴ *
          ((Q : Matrix n n ℂ) *
            Matrix.diagonal
              (fun i => (s i : ℂ) + signOf σ * Complex.I * (Real.sqrt (1 - s i ^ 2) : ℂ)) *
            (Q : Matrix n n ℂ)ᴴ)
        = (P : Matrix n n ℂ) * ((Q : Matrix n n ℂ)ᴴ * (Q : Matrix n n ℂ)) *
            Matrix.diagonal
              (fun i => (s i : ℂ) + signOf σ * Complex.I * (Real.sqrt (1 - s i ^ 2) : ℂ)) *
            (Q : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (P : Matrix n n ℂ) *
            Matrix.diagonal
              (fun i => (s i : ℂ) + signOf σ * Complex.I * (Real.sqrt (1 - s i ^ 2) : ℂ)) *
            (Q : Matrix n n ℂ)ᴴ := by
          rw [hQ, Matrix.mul_one]

/-- **TD-20: the singular-value recipe realizes the mean** (`force.tex:98-100`: "Each mean in the
table is a contraction. To realize it, replace every singular value `s` by `s ± i√(1-s²)` with
one shared fair sign.").  If the contraction `M` has a singular value decomposition
`M = P diag(s) Qᴴ` (`P`, `Q` unitary, `s ≥ 0`), then for both values of the one shared sign `σ`
the matrix `P diag(s + σ i √(1 - s²)) Qᴴ`, in which every singular value `s` is replaced by
`s + σ i √(1 - s²)`, is unitary, and the fair average of the two is `M`.  Proved from
`signRealization_of_svd` and `contraction_sign_realization` (with `W = PQᴴ`). -/
theorem svd_sign_realization (M : Matrix n n ℂ) (hM : IsContraction M)
    (P Q : Matrix.unitaryGroup n ℂ) (s : n → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hMs : M = (P : Matrix n n ℂ) * Matrix.diagonal (fun i => (s i : ℂ)) * (Q : Matrix n n ℂ)ᴴ) :
    (∀ σ : Bool, (P : Matrix n n ℂ) *
        Matrix.diagonal
          (fun i => (s i : ℂ) + signOf σ * Complex.I * (Real.sqrt (1 - s i ^ 2) : ℂ)) *
        (Q : Matrix n n ℂ)ᴴ ∈ Matrix.unitaryGroup n ℂ) ∧
      (1 / 2 : ℂ) • ∑ σ : Bool, (P : Matrix n n ℂ) *
        Matrix.diagonal
          (fun i => (s i : ℂ) + signOf σ * Complex.I * (Real.sqrt (1 - s i ^ 2) : ℂ)) *
        (Q : Matrix n n ℂ)ᴴ = M := by
  obtain ⟨hW, hform⟩ := signRealization_of_svd M P Q s hs hMs
  have hmem : (P : Matrix n n ℂ) * (Q : Matrix n n ℂ)ᴴ ∈ Matrix.unitaryGroup n ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Submonoid.mul_mem _ P.2 (Unitary.star_mem Q.2)
  obtain ⟨hU, hsum⟩ := (contraction_sign_realization M hM).2 ⟨_, hmem⟩ hW
  refine ⟨fun σ => ?_, ?_⟩
  · rw [← hform σ]
    exact hU σ
  · simp only [← hform]
    exact hsum

end Contraction

/-! ### TD-23: the selector channel of two mixed-unitary boxes -/

section Selector

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem selectorUnitary_avg (U V : Matrix.unitaryGroup n ℂ) (P Q R S : Matrix n n ℂ) :
    (1 / 2 : ℂ) • ∑ s : Bool,
        unitaryConj (selectorUnitary U V s : Matrix (n ⊕ n) (n ⊕ n) ℂ)
          (Matrix.fromBlocks P Q R S) =
      Matrix.fromBlocks ((V : Matrix n n ℂ) * S * (V : Matrix n n ℂ)ᴴ) 0 0
        ((U : Matrix n n ℂ) * P * (U : Matrix n n ℂ)ᴴ) := by
  rw [Fintype.sum_bool]
  simp only [unitaryConj_apply, selectorUnitary_coe, selFlip, ctrlUnitary, selPhase,
    ↓reduceIte, Bool.false_eq_true, Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_neg,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
    Matrix.neg_mul, add_zero, zero_add, neg_neg, Matrix.fromBlocks_add, Matrix.fromBlocks_smul,
    add_neg_cancel, neg_add_cancel, smul_zero]
  congr 1 <;>
  · rw [← two_smul ℂ, smul_smul]
    norm_num

/-- **TD-23, explicit mixture** (`force.tex:476-478`: "Let `E` have Kraus operators
`|1⟩⟨0| ⊗ A_i` and `|0⟩⟨1| ⊗ B_j`. Measure the selector qubit, call the indicated box and flip
the selector. If both boxes are mixed unitary, so is `E`, by dephasing and using controlled
unitaries.").  If `A = ∑ₖ wₖ Uₖ(·)Uₖᴴ` and `B = ∑ₗ vₗ Vₗ(·)Vₗᴴ`, then the selector channel
`E = selectorKraus A B` is the mixture, with weights `wₖ vₗ / 2`, of the unitaries
`X_sel · (|0⟩⟨0| ⊗ Uₖ + |1⟩⟨1| ⊗ Vₗ) · Z_sel^s` (`selectorUnitary`): the fair phase `Z_sel^s`
dephases the selector, the controlled unitary calls the indicated box, and `X_sel` flips the
selector. -/
theorem selector_isUnitaryMixture {I J κA κB : Type} [Fintype I] [Fintype J] [Fintype κA]
    [Fintype κB] (A : I → Matrix n n ℂ) (B : J → Matrix n n ℂ) {wA : κA → ℝ}
    {UA : κA → Matrix.unitaryGroup n ℂ} {wB : κB → ℝ} {UB : κB → Matrix.unitaryGroup n ℂ}
    (hA : IsUnitaryMixture wA UA (MatrixMap.ofKraus A))
    (hB : IsUnitaryMixture wB UB (MatrixMap.ofKraus B)) :
    IsUnitaryMixture (fun k : κA × κB × Bool => wA k.1 * wB k.2.1 / 2)
      (fun k : κA × κB × Bool => selectorUnitary (UA k.1) (UB k.2.1) k.2.2)
      (MatrixMap.ofKraus (selectorKraus A B)) := by
  refine ⟨fun k => div_nonneg (mul_nonneg (hA.1 k.1) (hB.1 k.2.1)) (by norm_num), ?_, ?_⟩
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have h1 : ∀ a b, wA a * wB b / 2 + wA a * wB b / 2 = wA a * wB b := fun a b => by ring
    simp_rw [h1, ← Finset.mul_sum, hB.2.1, mul_one, hA.2.1]
  · apply LinearMap.ext
    intro X
    obtain ⟨P, Q, R, S, rfl⟩ :
        ∃ P Q R S : Matrix n n ℂ, X = Matrix.fromBlocks P Q R S :=
      ⟨_, _, _, _, (Matrix.fromBlocks_toBlocks X).symm⟩
    have hLHS : MatrixMap.ofKraus (selectorKraus A B) (Matrix.fromBlocks P Q R S) =
        Matrix.fromBlocks (MatrixMap.ofKraus B S) 0 0 (MatrixMap.ofKraus A P) := by
      rw [TC.ofKraus_apply, Fintype.sum_sum_type]
      simp only [selectorKraus, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      ext (a | a) (b | b) <;> simp [TC.ofKraus_apply, Matrix.sum_apply]
    have hRHS : (∑ k : κA × κB × Bool, ((wA k.1 * wB k.2.1 / 2 : ℝ) : ℂ) •
          unitaryConj (selectorUnitary (UA k.1) (UB k.2.1) k.2.2 : Matrix (n ⊕ n) (n ⊕ n) ℂ))
          (Matrix.fromBlocks P Q R S) =
        Matrix.fromBlocks (MatrixMap.ofKraus B S) 0 0 (MatrixMap.ofKraus A P) := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Fintype.sum_prod_type]
      have hterm : ∀ (a : κA) (b : κB),
          ∑ s : Bool, ((wA a * wB b / 2 : ℝ) : ℂ) •
            unitaryConj (selectorUnitary (UA a) (UB b) s : Matrix (n ⊕ n) (n ⊕ n) ℂ)
              (Matrix.fromBlocks P Q R S) =
          Matrix.fromBlocks
            (((wA a : ℂ) * (wB b : ℂ)) • ((UB b : Matrix n n ℂ) * S * (UB b : Matrix n n ℂ)ᴴ))
            0 0
            (((wA a : ℂ) * (wB b : ℂ)) • ((UA a : Matrix n n ℂ) * P * (UA a : Matrix n n ℂ)ᴴ)) := by
        intro a b
        have hcoef : ∀ s : Bool, ((wA a * wB b / 2 : ℝ) : ℂ) •
            unitaryConj (selectorUnitary (UA a) (UB b) s : Matrix (n ⊕ n) (n ⊕ n) ℂ)
              (Matrix.fromBlocks P Q R S) =
            ((wA a : ℂ) * (wB b : ℂ)) • ((1 / 2 : ℂ) •
              unitaryConj (selectorUnitary (UA a) (UB b) s : Matrix (n ⊕ n) (n ⊕ n) ℂ)
                (Matrix.fromBlocks P Q R S)) := fun s => by
          rw [smul_smul]
          congr 1
          push_cast
          ring
        simp_rw [hcoef, ← Finset.smul_sum, selectorUnitary_avg, Matrix.fromBlocks_smul, smul_zero]
      simp_rw [hterm]
      have hA_sum : ∑ a : κA, (wA a : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, hA.2.1, Complex.ofReal_one]
      have hB_sum : ∑ b : κB, (wB b : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, hB.2.1, Complex.ofReal_one]
      have hA_map : ∑ a : κA, (wA a : ℂ) • ((UA a : Matrix n n ℂ) * P * (UA a : Matrix n n ℂ)ᴴ) =
          MatrixMap.ofKraus A P := by
        have := congrArg (fun Φ : MatrixMap n n => Φ P) hA.2.2
        simpa [LinearMap.sum_apply, LinearMap.smul_apply, unitaryConj_apply] using this.symm
      have hB_map : ∑ b : κB, (wB b : ℂ) • ((UB b : Matrix n n ℂ) * S * (UB b : Matrix n n ℂ)ᴴ) =
          MatrixMap.ofKraus B S := by
        have := congrArg (fun Φ : MatrixMap n n => Φ S) hB.2.2
        simpa [LinearMap.sum_apply, LinearMap.smul_apply, unitaryConj_apply] using this.symm
      ext (i | i) (j | j)
      · simp only [Matrix.sum_apply, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul]
        calc ∑ a : κA, ∑ b : κB,
              (wA a : ℂ) * (wB b : ℂ) * ((UB b : Matrix n n ℂ) * S * (UB b : Matrix n n ℂ)ᴴ) i j
            = (∑ a : κA, (wA a : ℂ)) *
                (∑ b : κB, (wB b : ℂ) * ((UB b : Matrix n n ℂ) * S * (UB b : Matrix n n ℂ)ᴴ) i j) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
          _ = (MatrixMap.ofKraus B S) i j := by
              rw [hA_sum, one_mul, ← hB_map, Matrix.sum_apply]
              simp only [Matrix.smul_apply, smul_eq_mul]
      · simp [Matrix.sum_apply]
      · simp [Matrix.sum_apply]
      · simp only [Matrix.sum_apply, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
        calc ∑ a : κA, ∑ b : κB,
              (wA a : ℂ) * (wB b : ℂ) * ((UA a : Matrix n n ℂ) * P * (UA a : Matrix n n ℂ)ᴴ) i j
            = (∑ b : κB, (wB b : ℂ)) *
                (∑ a : κA, (wA a : ℂ) * ((UA a : Matrix n n ℂ) * P * (UA a : Matrix n n ℂ)ᴴ) i j) := by
              rw [Finset.sum_comm, Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by ring
          _ = (MatrixMap.ofKraus A P) i j := by
              rw [hB_sum, one_mul, ← hA_map, Matrix.sum_apply]
              simp only [Matrix.smul_apply, smul_eq_mul]
    rw [hLHS, hRHS]

/-- **TD-23** (`force.tex:477-478`: "If both boxes are mixed unitary, so is `E`, by dephasing and
using controlled unitaries."): the selector channel `E` with Kraus operators `|1⟩⟨0| ⊗ A_i` and
`|0⟩⟨1| ⊗ B_j` (`selectorKraus`, `Selector.lean`) is mixed unitary when `A` and `B` are. -/
theorem selector_isMixedUnitary {I J : Type} [Fintype I] [Fintype J] (A : I → Matrix n n ℂ)
    (B : J → Matrix n n ℂ) (hA : IsMixedUnitary (MatrixMap.ofKraus A))
    (hB : IsMixedUnitary (MatrixMap.ofKraus B)) :
    IsMixedUnitary (MatrixMap.ofKraus (selectorKraus A B)) := by
  obtain ⟨κA, _, wA, UA, hA'⟩ := hA
  obtain ⟨κB, _, wB, UB, hB'⟩ := hB
  exact (selector_isUnitaryMixture A B hA' hB').isMixedUnitary

end Selector

/-! ### TD-24: continuity of the error and uniform mixtures -/

section Uniform

private theorem traceNorm_sum_le {a ι : Type} [Fintype a] [DecidableEq a] [DecidableEq ι]
    (s : Finset ι) (f : ι → CMatrix a) :
    traceNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, traceNorm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem traceNorm_real_abs_smul {a : Type} [Fintype a] [DecidableEq a] (r : ℝ)
    (M : CMatrix a) :
    traceNorm ((r : ℂ) • M) = |r| * traceNorm M := by
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr, traceNorm_real_smul_eq hr]
  · have hneg : (r : ℂ) • M = -(((-r : ℝ) : ℂ) • M) := by
      simp [neg_smul]
    rw [hneg, traceNorm_neg, traceNorm_real_smul_eq (neg_nonneg.mpr hr.le), abs_of_neg hr]

private theorem mapKron_zero_left {a b r s : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    (Γ : MatrixMap r s) :
    MatrixMap.kron (0 : MatrixMap a b) Γ = 0 := by
  apply LinearMap.ext
  intro X
  ext br br'
  simp [MatrixMap.kron]

private theorem mapKron_sum_left {a b r s ι : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s] [DecidableEq ι]
    (t : Finset ι) (f : ι → MatrixMap a b) (Γ : MatrixMap r s) :
    MatrixMap.kron (∑ i ∈ t, f i) Γ = ∑ i ∈ t, MatrixMap.kron (f i) Γ := by
  induction t using Finset.induction_on with
  | empty => exact mapKron_zero_left Γ
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, SimulationEdgesAux.mapKron_add_left, ih]

/-- **Arbitrary-reference stabilization**: for any finite reference `r` (possibly larger than `a`)
and any state `ω` on `a × r`, the trace distance between `(Φ ⊗ id_r)(ω)` and `(Ψ ⊗ id_r)(ω)` is
bounded by `Φ.diamondTraceDistance Ψ`. -/
private theorem td_prod_id_le_diamond {a b r : Type} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r]
    (Φ Ψ : Channel a b) (ω : State (a × r)) :
    ((Φ.prod (Channel.idChannel r)).applyState ω).normalizedTraceDistance
        ((Ψ.prod (Channel.idChannel r)).applyState ω) ≤ Φ.diamondTraceDistance Ψ := by
  have hr : Nonempty r := ⟨(Classical.choice ω.nonempty).2⟩
  let R' : Type := r × (a × r)
  let S : CMatrix (a × r) := psdSqrt ω.matrix
  have hSherm : S.IsHermitian := psdSqrt_isHermitian ω.matrix
  have hSsq : S * S = ω.matrix := psdSqrt_mul_self_of_posSemidef ω.pos
  let ψAmp : a × R' → ℂ := fun p => S (p.1, p.2.1) p.2.2
  have hψ_marginal : ∀ (i i' : a) (j j' : r),
      ∑ k : a × r, ψAmp (i, (j, k)) * star (ψAmp (i', (j', k))) = ω.matrix (i, j) (i', j') := by
    intro i i' j j'
    calc ∑ k : a × r, S (i, j) k * star (S (i', j') k)
        = ∑ k : a × r, S (i, j) k * S k (i', j') := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hSherm.apply k (i', j')]
      _ = (S * S) (i, j) (i', j') := by simp [Matrix.mul_apply]
      _ = ω.matrix (i, j) (i', j') := by rw [hSsq]
  have hψ_tr : (rankOneMatrix ψAmp).trace = 1 := by
    rw [rankOneMatrix_trace, dotProduct, Fintype.sum_prod_type]
    have hstep : ∀ i : a,
        ∑ q : R', ψAmp (i, q) * star (ψAmp (i, q)) = ∑ j : r, ω.matrix (i, j) (i, j) := by
      intro i
      rw [show (∑ q : R', ψAmp (i, q) * star (ψAmp (i, q))) =
          ∑ j : r, ∑ k : a × r, ψAmp (i, (j, k)) * star (ψAmp (i, (j, k))) from
        Fintype.sum_prod_type _]
      exact Finset.sum_congr rfl fun j _ => hψ_marginal i i j j
    simp_rw [hstep]
    simpa [Matrix.trace, Fintype.sum_prod_type] using ω.trace_eq_one
  let Ψp : PureVector (a × R') := ⟨ψAmp, hψ_tr⟩
  let D : Channel (b × R') (b × r) :=
    (Channel.traceOutRight (b × r) (a × r)).comp
      (Channel.reindex (Equiv.prodAssoc b r (a × r)).symm)
  have hD : ∀ Θ : Channel a b,
      D.applyState ((Θ.prod (Channel.idChannel R')).applyState Ψp.state) =
        (Θ.prod (Channel.idChannel r)).applyState ω := by
    intro Θ
    apply State.ext
    ext ⟨y, j⟩ ⟨y', j'⟩
    simp only [D, Channel.applyState_comp, Channel.traceOutRight_applyState, State.marginalA_matrix,
      Channel.reindex_applyState, State.reindex_matrix, partialTraceB, Matrix.submatrix_apply,
      Equiv.symm_symm]
    change ∑ k : a × r, MatrixMap.kron Θ.map (Channel.idChannel R').map Ψp.state.matrix
          (y, (j, k)) (y', (j', k)) =
      MatrixMap.kron Θ.map (Channel.idChannel r).map ω.matrix (y, j) (y', j')
    rw [MatrixMap.kron_idChannel_apply_slice]
    let fslice : a × r → CMatrix a := fun k => fun i i' => Ψp.state.matrix (i, (j, k)) (i', (j', k))
    have hslice : (fun i i' : a => ω.matrix (i, j) (i', j') : CMatrix a) = ∑ k : a × r, fslice k := by
      ext i i'
      rw [Matrix.sum_apply]
      simp only [fslice, PureVector.state_matrix_apply, Ψp]
      exact (hψ_marginal i i' j j').symm
    change ∑ k : a × r, MatrixMap.kron Θ.map (Channel.idChannel R').map Ψp.state.matrix
          (y, (j, k)) (y', (j', k)) =
      Θ.map (fun i i' : a => ω.matrix (i, j) (i', j') : CMatrix a) y y'
    rw [hslice, map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact MatrixMap.kron_idChannel_apply_slice Θ.map Ψp.state.matrix (y, (j, k)) (y', (j', k))
  have hstep1 :
      ((Φ.prod (Channel.idChannel r)).applyState ω).normalizedTraceDistance
          ((Ψ.prod (Channel.idChannel r)).applyState ω) ≤
        ((Φ.prod (Channel.idChannel R')).applyState Ψp.state).normalizedTraceDistance
          ((Ψ.prod (Channel.idChannel R')).applyState Ψp.state) := by
    rw [← hD Φ, ← hD Ψ]
    exact Channel.normalizedTraceDistance_applyState_le D _ _
  -- Compare `Ψp` with the canonical purification of `ρA := Ψp.state.marginalA` on `a × a`
  let ρA : State a := Ψp.state.marginalA
  let T : CMatrix a := psdSqrt ρA.matrix
  have hTherm : T.IsHermitian := psdSqrt_isHermitian ρA.matrix
  have hTsq : T * T = ρA.matrix := psdSqrt_mul_self_of_posSemidef ρA.pos
  let φAmp : a × a → ℂ := fun p => T p.1 p.2
  have hφ_tr : (rankOneMatrix φAmp).trace = 1 := by
    rw [rankOneMatrix_trace, dotProduct, Fintype.sum_prod_type]
    have hrow : ∀ i : a, ∑ j : a, T i j * star (T i j) = ρA.matrix i i := by
      intro i
      calc ∑ j : a, T i j * star (T i j)
          = ∑ j : a, T i j * T j i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hTherm.apply j i]
        _ = (T * T) i i := by simp [Matrix.mul_apply]
        _ = ρA.matrix i i := by rw [hTsq]
    simp_rw [φAmp, hrow]
    exact ρA.trace_eq_one
  let Φp : PureVector (a × a) := ⟨φAmp, hφ_tr⟩
  let A : Matrix a a ℂ := fun i j => φAmp (i, j)
  let B : Matrix a R' ℂ := fun i k => ψAmp (i, k)
  have hGram : A * Aᴴ = B * Bᴴ := by
    ext i i'
    have hA' : (A * Aᴴ) i i' = ρA.matrix i i' := by
      calc (A * Aᴴ) i i' = (T * Tᴴ) i i' := rfl
        _ = (T * T) i i' := by rw [hTherm.eq]
        _ = ρA.matrix i i' := by rw [hTsq]
    have hB' : (B * Bᴴ) i i' = ρA.matrix i i' := by
      simp [B, ρA, State.marginalA_matrix, partialTraceB, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Ψp]
    rw [hA', hB']
  have hcard : Fintype.card a ≤ Fintype.card R' := by
    have hr1 : 1 ≤ Fintype.card r := Fintype.card_pos
    simp only [R', Fintype.card_prod]
    calc Fintype.card a = 1 * (Fintype.card a * 1) := by ring
      _ ≤ Fintype.card r * (Fintype.card a * Fintype.card r) := by gcongr
  obtain ⟨V, hV⟩ :=
    ReferenceIsometry.exists_eq_mul_transpose_of_mul_conjTranspose_eq A B hGram hcard
  have hΨ_eq : Ψp.state.matrix = (V.applyPureVectorRight Φp).state.matrix := by
    have hamp : Ψp.amp = (V.applyPureVectorRight Φp).amp := by
      funext ⟨i, k⟩
      have hik := congrFun (congrFun hV i) k
      simpa [Ψp, Φp, A, B, ReferenceIsometry.applyPureVectorRight_amp,
        ReferenceIsometry.applyAmpRight, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.mulVec, dotProduct, mul_comm] using hik
    rw [PureVector.state_matrix, PureVector.state_matrix, hamp]
  have hstep2 :
      ((Φ.prod (Channel.idChannel R')).applyState Ψp.state).normalizedTraceDistance
          ((Ψ.prod (Channel.idChannel R')).applyState Ψp.state) ≤
        ((Φ.prod (Channel.idChannel a)).applyState Φp.state).normalizedTraceDistance
          ((Ψ.prod (Channel.idChannel a)).applyState Φp.state) := by
    rw [Channel.ancillaChannelTraceDistance_eq_channelDifferenceAction,
      Channel.ancillaChannelTraceDistance_eq_channelDifferenceAction,
      MatrixMap.ancillaNormalizedTraceAction, MatrixMap.ancillaNormalizedTraceAction,
      MatrixMap.normalizedTraceAction, MatrixMap.normalizedTraceAction, hΨ_eq,
      MatrixMap.channelDifference_kron_id_apply_applyPureVectorRight]
    exact mul_le_mul_of_nonneg_left
      (MatrixMap.traceNorm_applyMatrixRight_le_of_isHermitian_trace_zero V
        (MatrixMap.channelDifference_kron_id_apply_isHermitian Φ Ψ Φp.state)
        (MatrixMap.channelDifference_kron_id_apply_trace_eq_zero Φ Ψ Φp.state))
      (by norm_num)
  exact hstep1.trans (hstep2.trans (SimulationEdgesAux.input_le_diamond Φ Ψ Φp.state))

/-- **Stabilization** (auxiliary for TD-24, "by continuity", `force.tex:494`): an identity on an
extra reference system `r` does not increase the half diamond distance.  QIT's
`diamondTraceDistance` uses a reference of the input's size; this is the standard fact that a
larger reference does not help. -/
theorem diamond_prod_id_le {a b r : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b]
    [DecidableEq b] [Fintype r] [DecidableEq r] [Nonempty r] (Φ Ψ : Channel a b) :
    (Φ.prod (Channel.idChannel r)).diamondTraceDistance (Ψ.prod (Channel.idChannel r)) ≤
      Φ.diamondTraceDistance Ψ := by
  apply Channel.diamondTraceDistance_le_of_inputReferenceBound
  intro ω
  let eIn : (a × r) × (a × r) ≃ a × (r × (a × r)) := Equiv.prodAssoc a r (a × r)
  let eOut : (b × r) × (a × r) ≃ b × (r × (a × r)) := Equiv.prodAssoc b r (a × r)
  have hre : ∀ Θ : Channel a b,
      ((Θ.prod (Channel.idChannel r)).prod (Channel.idChannel (a × r))).applyState ω =
        (Channel.reindex eOut.symm).applyState
          ((Θ.prod (Channel.idChannel (r × (a × r)))).applyState (ω.reindex eIn)) := by
    intro Θ
    apply State.ext
    ext ⟨⟨y, j⟩, u⟩ ⟨⟨y', j'⟩, u'⟩
    rw [Channel.reindex_applyState, State.reindex_matrix]
    change MatrixMap.kron (Θ.prod (Channel.idChannel r)).map (Channel.idChannel (a × r)).map
        ω.matrix ((y, j), u) ((y', j'), u') =
      MatrixMap.kron Θ.map (Channel.idChannel (r × (a × r))).map (ω.reindex eIn).matrix
        (y, (j, u)) (y', (j', u'))
    rw [MatrixMap.kron_idChannel_apply_slice, MatrixMap.kron_idChannel_apply_slice]
    change MatrixMap.kron Θ.map (Channel.idChannel r).map
        (fun p p' => ω.matrix (p, u) (p', u')) (y, j) (y', j') = _
    rw [MatrixMap.kron_idChannel_apply_slice]
    rfl
  rw [hre Φ, hre Ψ]
  exact (Channel.normalizedTraceDistance_applyState_le (Channel.reindex eOut.symm) _ _).trans
    (td_prod_id_le_diamond Φ Ψ (ω.reindex eIn))

private theorem nonempty_output_of_instrument {B C L : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L]
    (I : ICO.InstrumentCompression.Instrument B C L) : Nonempty C := by
  by_contra hC
  haveI : IsEmpty C := not_nonempty_iff.mp hC
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have h := congrFun (congrFun I.complete b₀) b₀
  simp [Matrix.sum_apply, Matrix.mul_apply] at h

private theorem diamond_adaptiveChannel_le {B C L O : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype C] [DecidableEq C] [Nonempty C] [Fintype L] [DecidableEq L] [Fintype O] [DecidableEq O]
    (I : ICO.InstrumentCompression.Instrument B C L) (F G : L → Channel C O) {ε : ℝ}
    (hFG : ∀ l, (F l).diamondTraceDistance (G l) ≤ ε) :
    (ICO.InstrumentCompression.adaptiveChannel I F).diamondTraceDistance
      (ICO.InstrumentCompression.adaptiveChannel I G) ≤ ε := by
  apply Channel.diamondTraceDistance_le_of_inputReferenceBound
  intro ω
  let K : L → Matrix (C × B) (B × B) ℂ := fun l => I.op l ⊗ₖ (1 : CMatrix B)
  let σ : L → CMatrix (C × B) := fun l => K l * ω.matrix * (K l)ᴴ
  have hbranch : ∀ (H : L → Channel C O),
      ((ICO.InstrumentCompression.adaptiveChannel I H).prod (Channel.idChannel B)).map ω.matrix =
        ∑ l : L, (H l |>.prod (Channel.idChannel B)).map (σ l) := by
    intro H
    change MatrixMap.kron (∑ l : L, (H l).map.comp (ICO.InstrumentCompression.branchMap I l))
        (Channel.idChannel B).map ω.matrix = _
    rw [mapKron_sum_left, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hid : (Channel.idChannel B).map = (Channel.idChannel B).map.comp (Channel.idChannel B).map := by
      rw [ICO.DiamondPreprocessing.identity_map, LinearMap.id_comp]
    conv_lhs => rw [hid]
    rw [← MatrixMap.kron_comp_apply_general]
    congr 1
    have hbr : MatrixMap.kron (ICO.InstrumentCompression.branchMap I l) (Channel.idChannel B).map =
        MatrixMap.ofKraus (fun _ : Unit => K l) := by
      rw [ICO.InstrumentCompression.branchMap,
        show (Channel.idChannel B).map = MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix B)) from rfl,
        TC.kron_ofKraus]
      exact (TC.ofKraus_equiv (Equiv.prodPUnit Unit).symm (fun _ : Unit × Unit => K l)).symm
    rw [hbr, TC.ofKraus_apply, Fintype.sum_unique]
  have hsub :
      (((ICO.InstrumentCompression.adaptiveChannel I F).prod (Channel.idChannel B)).applyState ω).matrix -
        (((ICO.InstrumentCompression.adaptiveChannel I G).prod (Channel.idChannel B)).applyState ω).matrix =
      ∑ l : L, (((F l).prod (Channel.idChannel B)).map (σ l) -
        ((G l).prod (Channel.idChannel B)).map (σ l)) := by
    change ((ICO.InstrumentCompression.adaptiveChannel I F).prod (Channel.idChannel B)).map ω.matrix -
        ((ICO.InstrumentCompression.adaptiveChannel I G).prod (Channel.idChannel B)).map ω.matrix = _
    rw [hbranch F, hbranch G, Finset.sum_sub_distrib]
  have hterm : ∀ l : L,
      traceNorm (((F l).prod (Channel.idChannel B)).map (σ l) -
          ((G l).prod (Channel.idChannel B)).map (σ l)) ≤
        2 * (σ l).trace.re * ε := by
    intro l
    have hpos : (σ l).PosSemidef := ω.pos.mul_mul_conjTranspose_same (K l)
    by_cases htr : (σ l).trace.re = 0
    · have hσ0 : σ l = 0 := by
        by_contra hne
        exact State.posSemidef_trace_ne_zero_of_ne_zero hpos hne htr
      simp [hσ0]
    · have hp : 0 ≤ (σ l).trace.re := (Matrix.PosSemidef.trace_nonneg hpos).1
      let ρl : State (C × B) := State.normalizePSD (σ l) hpos htr
      have hσ_eq : σ l = (((σ l).trace.re : ℝ) : ℂ) • ρl.matrix := by
        ext i j
        simp only [ρl, State.normalizePSD_matrix, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ htr, Complex.ofReal_one, one_mul]
      conv_lhs => rw [hσ_eq]
      rw [map_smul, map_smul, ← smul_sub, traceNorm_real_smul_eq hp]
      have htd := (td_prod_id_le_diamond (F l) (G l) ρl).trans (hFG l)
      rw [State.normalizedTraceDistance_eq_matrix, normalizedTraceDistance_eq,
        traceNormDistance_eq_traceNorm_sub] at htd
      change (1 / 2 : ℝ) * traceNorm (((F l).prod (Channel.idChannel B)).map ρl.matrix -
          ((G l).prod (Channel.idChannel B)).map ρl.matrix) ≤ ε at htd
      have htn : traceNorm (((F l).prod (Channel.idChannel B)).map ρl.matrix -
          ((G l).prod (Channel.idChannel B)).map ρl.matrix) ≤ 2 * ε := by
        linarith
      calc (σ l).trace.re * traceNorm (((F l).prod (Channel.idChannel B)).map ρl.matrix -
              ((G l).prod (Channel.idChannel B)).map ρl.matrix)
          ≤ (σ l).trace.re * (2 * ε) := mul_le_mul_of_nonneg_left htn hp
        _ = 2 * (σ l).trace.re * ε := by ring
  have hsum_tr : ∑ l : L, (σ l).trace.re = 1 := by
    have hsumC : ∑ l : L, (σ l).trace = 1 := by
      have h1 : ∀ l : L, (σ l).trace = ((K l)ᴴ * K l * ω.matrix).trace := fun l => by
        rw [Matrix.trace_mul_cycle]
      have hKsum : ∑ l : L, (K l)ᴴ * K l = 1 := by
        have htermK : ∀ l : L, (K l)ᴴ * K l = ((I.op l)ᴴ * I.op l) ⊗ₖ (1 : CMatrix B) := fun l => by
          simp only [K, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
            ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        simp_rw [htermK]
        have hsum_kron : ∑ l : L, ((I.op l)ᴴ * I.op l) ⊗ₖ (1 : CMatrix B) =
            (∑ l : L, (I.op l)ᴴ * I.op l) ⊗ₖ (1 : CMatrix B) := by
          ext ⟨x, y⟩ ⟨x', y'⟩
          simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
        rw [hsum_kron, I.complete, Matrix.one_kronecker_one]
      calc ∑ l : L, (σ l).trace = ∑ l : L, ((K l)ᴴ * K l * ω.matrix).trace :=
            Finset.sum_congr rfl fun l _ => h1 l
        _ = ((∑ l : L, (K l)ᴴ * K l) * ω.matrix).trace := by
            rw [Matrix.sum_mul, Matrix.trace_sum]
        _ = 1 := by rw [hKsum, Matrix.one_mul, ω.trace_eq_one]
    have hre := congrArg Complex.re hsumC
    simpa [Complex.re_sum] using hre
  rw [State.normalizedTraceDistance_eq_matrix, normalizedTraceDistance_eq,
    traceNormDistance_eq_traceNorm_sub, hsub]
  calc (1 / 2 : ℝ) * traceNorm (∑ l : L, (((F l).prod (Channel.idChannel B)).map (σ l) -
          ((G l).prod (Channel.idChannel B)).map (σ l)))
      ≤ (1 / 2 : ℝ) * ∑ l : L, traceNorm (((F l).prod (Channel.idChannel B)).map (σ l) -
          ((G l).prod (Channel.idChannel B)).map (σ l)) :=
        mul_le_mul_of_nonneg_left (traceNorm_sum_le Finset.univ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∑ l : L, 2 * (σ l).trace.re * ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hterm l) (by norm_num)
    _ = ε := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_tr]
        ring

/-- **Circuits are Lipschitz in the boxes** (auxiliary for TD-24, "by continuity",
`force.tex:494`): for every tree with a nonempty input, replacing the boxes `A, B` by `A', B'`
changes the circuit by at most `c_A·◇(A,A') + c_B·◇(B,B')` in half diamond distance, where
`c_A = TC.boxCalls false tree` and `c_B = TC.boxCalls true tree` are the largest numbers of calls
to `A` and to `B` on a path of the tree. -/
theorem diamond_treeChannel_le {d q : ℕ} [NeZero d] {M O Bt : Type} [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] [Fintype Bt] [DecidableEq Bt] [Nonempty Bt]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O q Bt)
    {I I' J J' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] [Fintype J]
    [DecidableEq J] [Fintype J'] [DecidableEq J']
    (A : I → CMatrix (Fin d)) (A' : I' → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (B' : J' → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) (hA' : ∑ i, (A' i)ᴴ * A' i = 1)
    (hB : ∑ j, (B j)ᴴ * B j = 1) (hB' : ∑ j, (B' j)ᴴ * B' j = 1) :
    (tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
        (ICO.AllChannelDilation.oracleChannel (M := M) B hB)).diamondTraceDistance
      (tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) A' hA')
        (ICO.AllChannelDilation.oracleChannel (M := M) B' hB')) ≤
      (TC.boxCalls false tree : ℝ) *
          (krausChannel A hA).diamondTraceDistance (krausChannel A' hA') +
        (TC.boxCalls true tree : ℝ) *
          (krausChannel B hB).diamondTraceDistance (krausChannel B' hB') := by
  let OA := ICO.AllChannelDilation.oracleChannel (M := M) A hA
  let OA' := ICO.AllChannelDilation.oracleChannel (M := M) A' hA'
  let OB := ICO.AllChannelDilation.oracleChannel (M := M) B hB
  let OB' := ICO.AllChannelDilation.oracleChannel (M := M) B' hB'
  have hOA_eq : OA = (krausChannel A hA).prod (Channel.idChannel M) := by
    rw [TC.krausChannel_prod_id]
    exact TC.channel_ext (TC.oracleChannel_map A hA)
  have hOA'_eq : OA' = (krausChannel A' hA').prod (Channel.idChannel M) := by
    rw [TC.krausChannel_prod_id]
    exact TC.channel_ext (TC.oracleChannel_map A' hA')
  have hOB_eq : OB = (krausChannel B hB).prod (Channel.idChannel M) := by
    rw [TC.krausChannel_prod_id]
    exact TC.channel_ext (TC.oracleChannel_map B hB)
  have hOB'_eq : OB' = (krausChannel B' hB').prod (Channel.idChannel M) := by
    rw [TC.krausChannel_prod_id]
    exact TC.channel_ext (TC.oracleChannel_map B' hB')
  have hA0 : 0 ≤ (krausChannel A hA).diamondTraceDistance (krausChannel A' hA') :=
    TC.diamond_nonneg _ _
  have hB0 : 0 ≤ (krausChannel B hB).diamondTraceDistance (krausChannel B' hB') :=
    TC.diamond_nonneg _ _
  have hmain : ∀ {q' : ℕ} {Bt' : Type} [Fintype Bt'] [DecidableEq Bt']
      (t : ICO.BudgetQueryTree.Tree (Fin d × M) O q' Bt') [Nonempty Bt'],
      (t.channel OA OB).diamondTraceDistance (t.channel OA' OB') ≤
        (TC.boxCalls false t : ℝ) *
            (krausChannel A hA).diamondTraceDistance (krausChannel A' hA') +
          (TC.boxCalls true t : ℝ) *
            (krausChannel B hB).diamondTraceDistance (krausChannel B' hB') := by
    intro q' Bt' _ _ t
    induction t with
    | stop after =>
      intro _
      simp only [ICO.BudgetQueryTree.Tree.channel, TC.boxCalls_stop, Nat.cast_zero,
        zero_mul, add_zero]
      exact (TC.diamond_self after).le
    | query b after ih =>
      intro hne
      haveI : Nonempty (Fin d × M) := hne
      haveI hM : Nonempty M := ⟨(Classical.choice hne).2⟩
      have hch1 : (ICO.BudgetQueryTree.Tree.query b after).channel OA OB =
          (after.channel OA OB).comp (if b then OB else OA) := rfl
      have hch2 : (ICO.BudgetQueryTree.Tree.query b after).channel OA' OB' =
          (after.channel OA' OB').comp (if b then OB' else OA') := rfl
      rw [hch1, hch2]
      have htri := TC.diamond_triangle
        ((after.channel OA OB).comp (if b then OB else OA))
        ((after.channel OA OB).comp (if b then OB' else OA'))
        ((after.channel OA' OB').comp (if b then OB' else OA'))
      have h1 : ((after.channel OA OB).comp (if b then OB else OA)).diamondTraceDistance
          ((after.channel OA OB).comp (if b then OB' else OA')) ≤
          (if b then OB else OA).diamondTraceDistance (if b then OB' else OA') :=
        TC.diamond_postcompose_le _ _ _
      have h2 : ((after.channel OA OB).comp (if b then OB' else OA')).diamondTraceDistance
          ((after.channel OA' OB').comp (if b then OB' else OA')) ≤
          (after.channel OA OB).diamondTraceDistance (after.channel OA' OB') :=
        TC.diamond_precompose_le_of_embedding (Function.Embedding.refl _) _ _ _
      have hstep : (if b then OB else OA).diamondTraceDistance (if b then OB' else OA') ≤
          (if b = false then (1 : ℝ) else 0) *
              (krausChannel A hA).diamondTraceDistance (krausChannel A' hA') +
            (if b = true then (1 : ℝ) else 0) *
              (krausChannel B hB).diamondTraceDistance (krausChannel B' hB') := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero, hOA_eq, hOA'_eq]
          exact diamond_prod_id_le _ _
        · simp only [↓reduceIte, Bool.true_eq_false, zero_mul, one_mul, zero_add, hOB_eq, hOB'_eq]
          exact diamond_prod_id_le _ _
      have hih := ih
      rw [TC.boxCalls_query, TC.boxCalls_query]
      cases b <;>
      · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Nat.cast_add, Nat.cast_one,
          zero_add, zero_mul, one_mul, add_zero] at htri h1 h2 hstep ⊢
        linarith
    | node inst next ih =>
      intro hne
      haveI := hne
      haveI hC : Nonempty _ := nonempty_output_of_instrument inst
      have hch1 : (ICO.BudgetQueryTree.Tree.node inst next).channel OA OB =
          ICO.InstrumentCompression.adaptiveChannel inst (fun l => (next l).channel OA OB) := rfl
      have hch2 : (ICO.BudgetQueryTree.Tree.node inst next).channel OA' OB' =
          ICO.InstrumentCompression.adaptiveChannel inst (fun l => (next l).channel OA' OB') := rfl
      rw [hch1, hch2]
      refine diamond_adaptiveChannel_le inst _ _ fun l => (ih l).trans ?_
      have hleA : (TC.boxCalls false (next l) : ℝ) ≤
          (TC.boxCalls false (ICO.BudgetQueryTree.Tree.node inst next) : ℝ) := by
        exact_mod_cast (Finset.le_sup (f := fun l => TC.boxCalls false (next l)) (Finset.mem_univ l))
      have hleB : (TC.boxCalls true (next l) : ℝ) ≤
          (TC.boxCalls true (ICO.BudgetQueryTree.Tree.node inst next) : ℝ) := by
        exact_mod_cast (Finset.le_sup (f := fun l => TC.boxCalls true (next l)) (Finset.mem_univ l))
      exact add_le_add (mul_le_mul_of_nonneg_right hleA hA0) (mul_le_mul_of_nonneg_right hleB hB0)
  exact hmain tree

private def switchPre {d : ℕ} {J : Type} (B : J → CMatrix (Fin d)) :
    Matrix (Fin d × (Unit ⊕ J)) (Fin 2 × Fin d) ℂ :=
  Matrix.of fun y x =>
    match y.2 with
    | Sum.inl () => if x.1 = 0 ∧ y.1 = x.2 then 1 else 0
    | Sum.inr j => if x.1 = 1 then B j y.1 x.2 else 0

private def switchPost {d : ℕ} {J : Type} [DecidableEq J] (B : J → CMatrix (Fin d)) (j : J) :
    Matrix (Fin 2 × Fin d) (Fin d × (Unit ⊕ J)) ℂ :=
  Matrix.of fun y x =>
    match x.2 with
    | Sum.inl () => if y.1 = 0 then B j y.2 x.1 else 0
    | Sum.inr j' => if y.1 = 1 ∧ j = j' ∧ y.2 = x.1 then 1 else 0

private theorem switchPre_isometry {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (B : J → CMatrix (Fin d)) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (switchPre B)ᴴ * switchPre B = 1 := by
  ext ⟨c₁, t₁⟩ ⟨c₂, t₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type, Fintype.sum_unique]
  fin_cases c₁ <;> fin_cases c₂
  · simp [switchPre, Matrix.conjTranspose_apply, Matrix.one_apply,
      SimulationEdgesAux.star_ite_aux, eq_comm]
  · simp [switchPre, Matrix.conjTranspose_apply]
  · simp [switchPre, Matrix.conjTranspose_apply]
  · have hB' := congrFun (congrFun hB t₁) t₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply] at hB'
    have h1 : ∀ h, (⟨1, h⟩ : Fin 2) = 1 := fun _ => rfl
    simp only [switchPre, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Prod.mk.injEq, true_and, h1, one_ne_zero, false_and, ↓reduceIte, star_zero, mul_zero,
      zero_add]
    rw [Finset.sum_comm]
    exact hB'

private theorem switchPost_complete {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (B : J → CMatrix (Fin d)) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ∑ j : J, (switchPost B j)ᴴ * switchPost B j = 1 := by
  ext ⟨t₁, w₁⟩ ⟨t₂, w₂⟩
  rw [Matrix.sum_apply]
  simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  cases w₁ with
  | inl u₁ =>
    cases u₁
    cases w₂ with
    | inl u₂ =>
      cases u₂
      have hB' := congrFun (congrFun hB t₁) t₂
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at hB'
      simpa [switchPost, Matrix.conjTranspose_apply, Matrix.one_apply] using hB'
    | inr j₂ =>
      simp [switchPost, Matrix.conjTranspose_apply]
  | inr j₁ =>
    cases w₂ with
    | inl u₂ =>
      cases u₂
      simp [switchPost, Matrix.conjTranspose_apply]
    | inr j₂ =>
      simp only [switchPost, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.isValue, zero_ne_one,
        false_and, ↓reduceIte, star_zero, mul_zero, Finset.sum_const_zero, zero_add, true_and,
        SimulationEdgesAux.star_ite_aux, star_one, ite_mul, one_mul, zero_mul, Matrix.one_apply,
        Prod.mk.injEq, Sum.inr.injEq]
      by_cases h12 : j₁ = j₂
      · subst h12
        rw [Finset.sum_eq_single j₁]
        · simp [Finset.sum_ite_eq']
        · intro j _ hj
          simp [hj]
        · intro hnot; exact (hnot (Finset.mem_univ j₁)).elim
      · rw [Finset.sum_eq_zero]
        · simp [h12]
        · intro j _
          by_cases hj : j = j₁
          · subst hj
            simp [h12]
          · simp [hj]

private theorem switchPost_mul_kron_mul_switchPre {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (Amat : CMatrix (Fin d)) (B : J → CMatrix (Fin d)) (j : J) :
    switchPost B j * (Amat ⊗ₖ (1 : CMatrix (Unit ⊕ J))) * switchPre B =
      switchKrausFull Amat (B j) := by
  have hstep : ∀ (s : Fin d) (w : Unit ⊕ J) (c : Fin 2) (t : Fin d),
      ((Amat ⊗ₖ (1 : CMatrix (Unit ⊕ J))) * switchPre B) (s, w) (c, t) =
        match w with
        | Sum.inl () => if c = 0 then Amat s t else 0
        | Sum.inr j' => if c = 1 then (Amat * B j') s t else 0 := by
    intro s w c t
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h1 : ∀ u : Fin d, ∑ w' : Unit ⊕ J,
        (Amat ⊗ₖ (1 : CMatrix (Unit ⊕ J))) (s, w) (u, w') * switchPre B (u, w') (c, t) =
        Amat s u * switchPre B (u, w) (c, t) := by
      intro u
      rw [Finset.sum_eq_single w]
      · simp [Matrix.kroneckerMap_apply]
      · intro w' _ hw'
        have hne : w ≠ w' := hw'.symm
        simp [Matrix.kroneckerMap_apply, hne]
      · intro hnot; exact (hnot (Finset.mem_univ w)).elim
    simp_rw [h1]
    cases w with
    | inl u =>
      cases u
      fin_cases c <;> simp [switchPre, Finset.sum_ite_eq']
    | inr j' =>
      fin_cases c <;> simp [switchPre, Matrix.mul_apply]
  ext ⟨c', t'⟩ ⟨c, t⟩
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type, Fintype.sum_unique, hstep]
  fin_cases c' <;> fin_cases c
  · simp [switchPost, switchKrausFull, Matrix.mul_apply]
  · simp [switchPost, switchKrausFull]
  · simp [switchPost, switchKrausFull]
  · have h1 : ∀ h, (⟨1, h⟩ : Fin 2) = 1 := fun _ => rfl
    simp only [switchPost, switchKrausFull, Matrix.of_apply, h1, one_ne_zero, ↓reduceIte,
      zero_mul, zero_add, true_and, ite_mul, one_mul]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      have hne : j ≠ j' := hj'.symm
      simp [hne]
    · intro hnot; exact (hnot (Finset.mem_univ j)).elim

private theorem nonempty_of_kraus_complete {d : ℕ} [NeZero d] {J : Type} [Fintype J]
    (B : J → CMatrix (Fin d)) (hB : ∑ j, (B j)ᴴ * B j = 1) : Nonempty J := by
  by_contra hJ
  haveI : IsEmpty J := not_nonempty_iff.mp hJ
  have h := congrFun (congrFun hB 0) 0
  simp at h

private theorem diamond_fullSwitchChannel_left_le {d : ℕ} [NeZero d] {I I' J : Type} [Fintype I]
    [DecidableEq I] [Fintype I'] [DecidableEq I'] [Fintype J] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (A' : I' → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hA' : ∑ i, (A' i)ᴴ * A' i = 1)
    (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (fullSwitchChannel A B hA hB).diamondTraceDistance (fullSwitchChannel A' B hA' hB) ≤
      (krausChannel A hA).diamondTraceDistance (krausChannel A' hA') := by
  let W : Type := Unit ⊕ J
  let PreCh : Channel (Fin 2 × Fin d) (Fin d × W) :=
    TC.isoChannel (switchPre B) (switchPre_isometry B hB)
  let PostCh : Channel (Fin d × W) (Fin 2 × Fin d) :=
    krausChannel (switchPost B) (switchPost_complete B hB)
  have hfact : ∀ {K : Type} [Fintype K] [DecidableEq K] (X : K → CMatrix (Fin d))
      (hX : ∑ k, (X k)ᴴ * X k = 1),
      fullSwitchChannel X B hX hB =
        PostCh.comp (((krausChannel X hX).prod (Channel.idChannel W)).comp PreCh) := by
    intro K _ _ X hX
    apply TC.channel_ext
    rw [TC.krausChannel_prod_id, TC.krausChannel_comp_isoChannel,
      TC.krausChannel_comp_krausChannel]
    simp only [TC.krausChannel_map, fullSwitchChannel]
    congr 1
    funext p
    rw [← Matrix.mul_assoc]
    exact (switchPost_mul_kron_mul_switchPre (X p.1) B p.2).symm
  obtain ⟨j₀⟩ := nonempty_of_kraus_complete B hB
  let emb : Fin 2 × Fin d ↪ Fin d × W :=
    ⟨fun p => (p.2, if p.1 = 0 then Sum.inl () else Sum.inr j₀), by
      rintro ⟨c₁, t₁⟩ ⟨c₂, t₂⟩ h
      simp only [Prod.mk.injEq] at h
      have hc : c₁ = c₂ := by
        fin_cases c₁ <;> fin_cases c₂ <;> simp at h ⊢
      exact Prod.ext hc h.1⟩
  rw [hfact A hA, hfact A' hA']
  exact (TC.diamond_sandwich_le emb _ _ PreCh PostCh).trans (diamond_prod_id_le _ _)

/-- **The switch is `1`-Lipschitz in each box** (auxiliary for TD-24, "by continuity",
`force.tex:494`): `◇(SW[A,B], SW[A',B']) ≤ ◇(A,A') + ◇(B,B')` for the switch of `eq:switch` on
control ⊗ target (`fullSwitchChannel`). -/
theorem diamond_fullSwitchChannel_le {d : ℕ} [NeZero d] {I I' J J' : Type} [Fintype I]
    [DecidableEq I] [Fintype I'] [DecidableEq I'] [Fintype J] [DecidableEq J] [Fintype J']
    [DecidableEq J'] (A : I → CMatrix (Fin d)) (A' : I' → CMatrix (Fin d))
    (B : J → CMatrix (Fin d)) (B' : J' → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1)
    (hA' : ∑ i, (A' i)ᴴ * A' i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1)
    (hB' : ∑ j, (B' j)ᴴ * B' j = 1) :
    (fullSwitchChannel A B hA hB).diamondTraceDistance (fullSwitchChannel A' B' hA' hB') ≤
      (krausChannel A hA).diamondTraceDistance (krausChannel A' hA') +
        (krausChannel B hB).diamondTraceDistance (krausChannel B' hB') := by
  have h1 := diamond_fullSwitchChannel_left_le A A' B hA hA' hB
  have h2 : (fullSwitchChannel A' B hA' hB).diamondTraceDistance
      (fullSwitchChannel A' B' hA' hB') ≤
      (krausChannel B hB).diamondTraceDistance (krausChannel B' hB') := by
    rw [TC.fullSwitch_relabel B A' hB hA', TC.fullSwitch_relabel B' A' hB' hA',
      TC.diamond_controlX_conj]
    exact diamond_fullSwitchChannel_left_le B B' A' hB hB' hA'
  exact (TC.diamond_triangle _ (fullSwitchChannel A' B hA' hB) _).trans (add_le_add h1 h2)

private theorem plusEncode_isometry (d : ℕ) : (plusEncode d)ᴴ * plusEncode d = 1 := by
  ext t₁ t₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]
  simp only [plusEncode, Matrix.conjTranspose_apply, Matrix.of_apply,
    SimulationEdgesAux.star_ite_aux, star_zero, SimulationEdgesAux.star_sqrt2_inv, ite_mul,
    zero_mul, mul_ite, mul_zero]
  by_cases h : t₁ = t₂
  · subst h
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      SimulationEdgesAux.sqrt2_inv_sq]
    norm_num
  · simp [h, Ne.symm h]

/-- **The switch with control `|+⟩` is `1`-Lipschitz in each box** (auxiliary for TD-24, "by
continuity", `force.tex:494`): `◇(SW₊[A,B], SW₊[A',B']) ≤ ◇(A,A') + ◇(B,B')`
(`plusSwitchChannel`). -/
theorem diamond_plusSwitchChannel_le {d : ℕ} [NeZero d] {I I' J J' : Type} [Fintype I]
    [DecidableEq I] [Fintype I'] [DecidableEq I'] [Fintype J] [DecidableEq J] [Fintype J']
    [DecidableEq J'] (A : I → CMatrix (Fin d)) (A' : I' → CMatrix (Fin d))
    (B : J → CMatrix (Fin d)) (B' : J' → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1)
    (hA' : ∑ i, (A' i)ᴴ * A' i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1)
    (hB' : ∑ j, (B' j)ᴴ * B' j = 1) :
    (plusSwitchChannel A B hA hB).diamondTraceDistance (plusSwitchChannel A' B' hA' hB') ≤
      (krausChannel A hA).diamondTraceDistance (krausChannel A' hA') +
        (krausChannel B hB).diamondTraceDistance (krausChannel B' hB') := by
  let P : Channel (Fin d) (Fin 2 × Fin d) := TC.isoChannel (plusEncode d) (plusEncode_isometry d)
  have h1 : plusSwitchChannel A B hA hB = (fullSwitchChannel A B hA hB).comp P :=
    TC.channel_ext (fullSwitch_prepare_plus A B hA hB).symm
  have h2 : plusSwitchChannel A' B' hA' hB' = (fullSwitchChannel A' B' hA' hB').comp P :=
    TC.channel_ext (fullSwitch_prepare_plus A' B' hA' hB').symm
  let e : Fin d ↪ Fin 2 × Fin d :=
    ⟨fun t => (0, t), fun t₁ t₂ h => (Prod.mk.inj h).2⟩
  rw [h1, h2]
  exact (TC.diamond_precompose_le_of_embedding e _ _ P).trans
    (diamond_fullSwitchChannel_le A A' B B' hA hA' hB hB')

/-- **TD-24: the simulation error is continuous in the boxes** (`force.tex:494`: "Uniform
mixtures suffice by continuity"; the error is `½‖QC[A,B] - SW[A,B]‖_◇` of `intro.tex:78`).  The
error `TC.simulationError` (definitionally `Indefinite.simulationError`) is Lipschitz in each box
for the half diamond distance, with constants `TC.boxCalls false tree + 1` for `A` and
`TC.boxCalls true tree + 1` for `B`. -/
theorem simulationError_lipschitz {d q : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d))
    {I I' J J' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] [Fintype J]
    [DecidableEq J] [Fintype J'] [DecidableEq J']
    (A : I → CMatrix (Fin d)) (A' : I' → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (B' : J' → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) (hA' : ∑ i, (A' i)ᴴ * A' i = 1)
    (hB : ∑ j, (B j)ᴴ * B j = 1) (hB' : ∑ j, (B' j)ᴴ * B' j = 1) :
    |TC.simulationError tree A B hA hB - TC.simulationError tree A' B' hA' hB'| ≤
      ((TC.boxCalls false tree : ℝ) + 1) *
          (krausChannel A hA).diamondTraceDistance (krausChannel A' hA') +
        ((TC.boxCalls true tree : ℝ) + 1) *
          (krausChannel B hB).diamondTraceDistance (krausChannel B' hB') := by
  let C := tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
    (ICO.AllChannelDilation.oracleChannel (M := M) B hB)
  let C' := tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) A' hA')
    (ICO.AllChannelDilation.oracleChannel (M := M) B' hB')
  let S := fullSwitchChannel A B hA hB
  let S' := fullSwitchChannel A' B' hA' hB'
  have hC := diamond_treeChannel_le tree A A' B B' hA hA' hB hB'
  have hS := diamond_fullSwitchChannel_le A A' B B' hA hA' hB hB'
  have h1 : C.diamondTraceDistance S - C'.diamondTraceDistance S' ≤
      C.diamondTraceDistance C' + S.diamondTraceDistance S' := by
    have ht1 := TC.diamond_triangle C C' S
    have ht2 := TC.diamond_triangle C' S' S
    rw [TC.diamond_comm S' S] at ht2
    linarith
  have h2 : C'.diamondTraceDistance S' - C.diamondTraceDistance S ≤
      C.diamondTraceDistance C' + S.diamondTraceDistance S' := by
    have ht1 := TC.diamond_triangle C' C S'
    have ht2 := TC.diamond_triangle C S S'
    rw [TC.diamond_comm C' C] at ht1
    linarith
  change |C.diamondTraceDistance S - C'.diamondTraceDistance S'| ≤ _
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- **TD-24: the plus error is continuous in the box** (`force.tex:494`: "Uniform mixtures
suffice by continuity"; `intro.tex:106-107`: "The lower bound holds even when `A=B` and the
control starts in `|+⟩`").  The error `TC.plusError` of a circuit given only the target, with
both boxes equal to `A`, against the switch with control `|+⟩`, is Lipschitz in `A` with
constant `TC.boxCalls false tree + TC.boxCalls true tree + 2`. -/
theorem plusError_lipschitz {d q : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    (A : I → CMatrix (Fin d)) (A' : I' → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1)
    (hA' : ∑ i, (A' i)ᴴ * A' i = 1) :
    |TC.plusError tree A hA - TC.plusError tree A' hA'| ≤
      ((TC.boxCalls false tree : ℝ) + TC.boxCalls true tree + 2) *
        (krausChannel A hA).diamondTraceDistance (krausChannel A' hA') := by
  let C := tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
    (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
  let C' := tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) A' hA')
    (ICO.AllChannelDilation.oracleChannel (M := M) A' hA')
  let S := plusSwitchChannel A A hA hA
  let S' := plusSwitchChannel A' A' hA' hA'
  have hC := diamond_treeChannel_le tree A A' A A' hA hA' hA hA'
  have hS := diamond_plusSwitchChannel_le A A' A A' hA hA' hA hA'
  have h1 : C.diamondTraceDistance S - C'.diamondTraceDistance S' ≤
      C.diamondTraceDistance C' + S.diamondTraceDistance S' := by
    have ht1 := TC.diamond_triangle C C' S
    have ht2 := TC.diamond_triangle C' S' S
    rw [TC.diamond_comm S' S] at ht2
    linarith
  have h2 : C'.diamondTraceDistance S' - C.diamondTraceDistance S ≤
      C.diamondTraceDistance C' + S.diamondTraceDistance S' := by
    have ht1 := TC.diamond_triangle C' C S'
    have ht2 := TC.diamond_triangle C S S'
    rw [TC.diamond_comm C' C] at ht1
    linarith
  change |C.diamondTraceDistance S - C'.diamondTraceDistance S'| ≤ _
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- **TD-24: repetitions approximate any weights** (`force.tex:494-495`: "Uniform mixtures
suffice by continuity, since repetitions approximate any weights.").  For probability weights
`w` on `κ`, unitaries `U` and every `K ≥ 1`, there is a list `U ∘ f` of `K` unitaries taken from
`U` (the unitary `Uₖ` repeated `#f⁻¹(k)` times) whose uniform mixture is within half diamond
distance `card κ / K` of the mixture `∑ₖ wₖ Uₖ(·)Uₖᴴ`. -/
theorem exists_repetition_approx {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {κ : Type} [Fintype κ] [DecidableEq κ] (w : κ → ℝ) (U : κ → Matrix.unitaryGroup X ℂ)
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (K : ℕ) [NeZero K] :
    ∃ f : Fin K → κ,
      (krausChannel (mixedUnitaryKraus w U)
          (mixedUnitaryKraus_complete w U hw0 hw1)).diamondTraceDistance
        (krausChannel (uniformKraus (U ∘ f)) (uniformKraus_complete (U ∘ f))) ≤
        (Fintype.card κ : ℝ) / K := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  have hκ : Nonempty κ := by
    by_contra h
    haveI : IsEmpty κ := not_nonempty_iff.mp h
    simp at hw1
  obtain ⟨k₀⟩ := hκ
  let rest : Finset κ := Finset.univ.erase k₀
  let c0 : κ → ℕ := fun k => Nat.floor ((K : ℝ) * w k)
  have hsum_rest_le : ∑ k ∈ rest, c0 k ≤ K := by
    have hR : (∑ k ∈ rest, (c0 k : ℝ)) ≤ (K : ℝ) := by
      calc ∑ k ∈ rest, (c0 k : ℝ)
          ≤ ∑ k ∈ rest, (K : ℝ) * w k :=
            Finset.sum_le_sum fun k _ => Nat.floor_le (mul_nonneg hKpos.le (hw0 k))
        _ ≤ ∑ k : κ, (K : ℝ) * w k :=
            Finset.sum_le_univ_sum_of_nonneg fun k => mul_nonneg hKpos.le (hw0 k)
        _ = (K : ℝ) := by rw [← Finset.mul_sum, hw1, mul_one]
    exact_mod_cast hR
  let c : κ → ℕ := fun k => if k = k₀ then K - ∑ j ∈ rest, c0 j else c0 k
  have hsum_c : ∑ k : κ, c k = K := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    have hrest : ∑ k ∈ rest, c k = ∑ k ∈ rest, c0 k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [c, (Finset.mem_erase.mp hk).1]
    simp only [c, ↓reduceIte, rest, hrest]
    exact Nat.sub_add_cancel hsum_rest_le
  have hcard : Fintype.card (Fin K) = Fintype.card (Σ k : κ, Fin (c k)) := by
    rw [Fintype.card_fin, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact hsum_c.symm
  let e : Fin K ≃ (Σ k : κ, Fin (c k)) := Fintype.equivOfCardEq hcard
  let f : Fin K → κ := fun i => (e i).1
  refine ⟨f, ?_⟩
  let p : κ → ℝ := fun k => (c k : ℝ) / K
  have hΦmap : (krausChannel (mixedUnitaryKraus w U)
        (mixedUnitaryKraus_complete w U hw0 hw1)).map =
      ∑ k : κ, (w k : ℂ) • unitaryConj (U k : Matrix X X ℂ) :=
    ofKraus_mixedUnitaryKraus w U hw0
  have hΨmap : (krausChannel (uniformKraus (U ∘ f)) (uniformKraus_complete (U ∘ f))).map =
      ∑ k : κ, (p k : ℂ) • unitaryConj (U k : Matrix X X ℂ) := by
    rw [TC.krausChannel_map, (isUnitaryMixture_uniformKraus (U ∘ f)).2.2]
    calc ∑ i : Fin K, (((K : ℝ)⁻¹ : ℝ) : ℂ) • unitaryConj ((U (f i) : Matrix X X ℂ))
        = ∑ q : (Σ k : κ, Fin (c k)), (((K : ℝ)⁻¹ : ℝ) : ℂ) •
            unitaryConj ((U q.1 : Matrix X X ℂ)) :=
          Fintype.sum_equiv e _ _ fun _ => rfl
      _ = ∑ k : κ, ∑ _ : Fin (c k), (((K : ℝ)⁻¹ : ℝ) : ℂ) •
            unitaryConj ((U k : Matrix X X ℂ)) := Fintype.sum_sigma _
      _ = ∑ k : κ, (p k : ℂ) • unitaryConj ((U k : Matrix X X ℂ)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
          congr 1
          simp only [p, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
            Complex.ofReal_natCast]
  -- Bound `∑ k, |w k - p k| ≤ 2 * card κ / K`
  have hl1 : ∑ k : κ, |w k - p k| ≤ 2 * (Fintype.card κ : ℝ) / K := by
    have hrest_nonneg : ∀ k ∈ rest, 0 ≤ w k - p k := by
      intro k hk
      have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      have hfl : (c0 k : ℝ) ≤ (K : ℝ) * w k := Nat.floor_le (mul_nonneg hKpos.le (hw0 k))
      have hck : (c k : ℝ) = (c0 k : ℝ) := by simp [c, hne]
      rw [sub_nonneg]
      simp only [p, hck, div_le_iff₀ hKpos]
      linarith
    have hrest_le : ∀ k ∈ rest, w k - p k ≤ 1 / (K : ℝ) := by
      intro k hk
      have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      have hlt : (K : ℝ) * w k < (c0 k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hck : (c k : ℝ) = (c0 k : ℝ) := by simp [c, hne]
      simp only [p, hck]
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hKpos]
      linarith
    have hp1 : ∑ k : κ, p k = 1 := by
      simp only [p, ← Finset.sum_div, ← Nat.cast_sum, hsum_c, div_self hKne]
    have hsum_diff : ∑ k : κ, (w k - p k) = 0 := by
      rw [Finset.sum_sub_distrib, hw1, hp1, sub_self]
    have hk0_eq : p k₀ - w k₀ = ∑ k ∈ rest, (w k - p k) := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun k => w k - p k) (Finset.mem_univ k₀)
      rw [hsum_diff] at hsplit
      linarith
    have hk0_abs : |w k₀ - p k₀| = ∑ k ∈ rest, (w k - p k) := by
      rw [abs_sub_comm, hk0_eq, abs_of_nonneg (Finset.sum_nonneg hrest_nonneg)]
    have hrest_abs : ∑ k ∈ rest, |w k - p k| = ∑ k ∈ rest, (w k - p k) :=
      Finset.sum_congr rfl fun k hk => abs_of_nonneg (hrest_nonneg k hk)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), show Finset.univ.erase k₀ = rest from rfl,
      hk0_abs, hrest_abs]
    have hcard_rest : (rest.card : ℝ) ≤ (Fintype.card κ : ℝ) := by
      exact_mod_cast (Finset.card_le_univ rest)
    have hsum_rest_bound : ∑ k ∈ rest, (w k - p k) ≤ (Fintype.card κ : ℝ) / K := by
      calc ∑ k ∈ rest, (w k - p k)
          ≤ ∑ _k ∈ rest, (1 / (K : ℝ)) := Finset.sum_le_sum hrest_le
        _ = (rest.card : ℝ) / K := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (Fintype.card κ : ℝ) / K := div_le_div_of_nonneg_right hcard_rest hKpos.le
    rw [mul_div_assoc]
    linarith
  apply Channel.diamondTraceDistance_le_of_inputReferenceBound
  intro ω
  have hdiff :
      (((krausChannel (mixedUnitaryKraus w U) (mixedUnitaryKraus_complete w U hw0 hw1)).prod
          (Channel.idChannel X)).applyState ω).matrix -
        (((krausChannel (uniformKraus (U ∘ f)) (uniformKraus_complete (U ∘ f))).prod
          (Channel.idChannel X)).applyState ω).matrix =
      ∑ k : κ, (((w k - p k : ℝ)) : ℂ) •
        (((U k : Matrix X X ℂ) ⊗ₖ (1 : CMatrix X)) * ω.matrix *
          ((U k : Matrix X X ℂ) ⊗ₖ (1 : CMatrix X))ᴴ) := by
    change MatrixMap.kron (krausChannel (mixedUnitaryKraus w U) _).map (Channel.idChannel X).map
          ω.matrix -
        MatrixMap.kron (krausChannel (uniformKraus (U ∘ f)) _).map (Channel.idChannel X).map
          ω.matrix = _
    rw [hΦmap, hΨmap, mapKron_sum_left, mapKron_sum_left, LinearMap.sum_apply, LinearMap.sum_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [SimulationEdgesAux.mapKron_smul_left, SimulationEdgesAux.mapKron_smul_left,
      LinearMap.smul_apply, LinearMap.smul_apply, ← sub_smul, ← Complex.ofReal_sub]
    congr 1
    have huk : MatrixMap.kron (unitaryConj (U k : Matrix X X ℂ)) (Channel.idChannel X).map =
        MatrixMap.ofKraus (fun _ : Unit => (U k : Matrix X X ℂ) ⊗ₖ (1 : CMatrix X)) := by
      rw [unitaryConj,
        show (Channel.idChannel X).map = MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix X)) from rfl,
        TC.kron_ofKraus]
      exact (TC.ofKraus_equiv (Equiv.prodPUnit Unit).symm
        (fun _ : Unit × Unit => (U k : Matrix X X ℂ) ⊗ₖ (1 : CMatrix X))).symm
    rw [huk, TC.ofKraus_apply, Fintype.sum_unique]
  rw [State.normalizedTraceDistance_eq_matrix, normalizedTraceDistance_eq,
    traceNormDistance_eq_traceNorm_sub, hdiff]
  have htn_term : ∀ k : κ,
      traceNorm ((((w k - p k : ℝ)) : ℂ) •
          (((U k : Matrix X X ℂ) ⊗ₖ (1 : CMatrix X)) * ω.matrix *
            ((U k : Matrix X X ℂ) ⊗ₖ (1 : CMatrix X))ᴴ)) =
        |w k - p k| := by
    intro k
    have hiso : ((U k : Matrix X X ℂ) ⊗ₖ (1 : CMatrix X))ᴴ *
        ((U k : Matrix X X ℂ) ⊗ₖ (1 : CMatrix X)) = 1 :=
      TC.iso_kron_one (TC.isometry_of_mem_unitaryGroup (U k).2)
    rw [traceNorm_real_abs_smul, TC.traceNorm_embed_eq _ hiso,
      traceNorm_posSemidef_eq_trace_re _ ω.pos, ω.trace_re_eq_one, mul_one]
  calc (1 / 2 : ℝ) * traceNorm (∑ k : κ, (((w k - p k : ℝ)) : ℂ) •
          (((U k : Matrix X X ℂ) ⊗ₖ (1 : CMatrix X)) * ω.matrix *
            ((U k : Matrix X X ℂ) ⊗ₖ (1 : CMatrix X))ᴴ))
      ≤ (1 / 2 : ℝ) * ∑ k : κ, traceNorm ((((w k - p k : ℝ)) : ℂ) •
          (((U k : Matrix X X ℂ) ⊗ₖ (1 : CMatrix X)) * ω.matrix *
            ((U k : Matrix X X ℂ) ⊗ₖ (1 : CMatrix X))ᴴ)) :=
        mul_le_mul_of_nonneg_left (traceNorm_sum_le Finset.univ _) (by norm_num)
    _ = (1 / 2 : ℝ) * ∑ k : κ, |w k - p k| := by simp_rw [htn_term]
    _ ≤ (1 / 2 : ℝ) * (2 * (Fintype.card κ : ℝ) / K) :=
        mul_le_mul_of_nonneg_left hl1 (by norm_num)
    _ = (Fintype.card κ : ℝ) / K := by ring

/-- **TD-24: uniform mixtures approximate every mixed-unitary channel** (`force.tex:494-496`:
"since repetitions approximate any weights ... uniform mixtures of unitaries").  For a
mixed-unitary channel `A` there is a constant `N` (the number of unitaries in a mixture
presenting `A`) such that, for every `K ≥ 1`, some uniform mixture of `K` unitaries is within
half diamond distance `N / K` of `A`. -/
theorem exists_uniform_approx {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {I : Type}
    [Fintype I] [DecidableEq I] (A : I → Matrix X X ℂ) (hA : ∑ i, (A i)ᴴ * A i = 1)
    (hmu : IsMixedUnitary (MatrixMap.ofKraus A)) :
    ∃ N : ℕ, ∀ (K : ℕ) [NeZero K], ∃ U : Fin K → Matrix.unitaryGroup X ℂ,
      (krausChannel A hA).diamondTraceDistance
          (krausChannel (uniformKraus U) (uniformKraus_complete U)) ≤ (N : ℝ) / K := by
  classical
  obtain ⟨κ, _, w, U, h⟩ := hmu
  refine ⟨Fintype.card κ, ?_⟩
  intro K _
  obtain ⟨f, hf⟩ := exists_repetition_approx w U h.1 h.2.1 K
  refine ⟨U ∘ f, ?_⟩
  calc (krausChannel A hA).diamondTraceDistance
          (krausChannel (uniformKraus (U ∘ f)) (uniformKraus_complete (U ∘ f)))
        = (krausChannel (mixedUnitaryKraus w U)
            (mixedUnitaryKraus_complete w U h.1 h.2.1)).diamondTraceDistance
            (krausChannel (uniformKraus (U ∘ f)) (uniformKraus_complete (U ∘ f))) :=
          TC.diamond_congr h.eq_ofKraus rfl
      _ ≤ (Fintype.card κ : ℝ) / K := hf

private theorem le_of_forall_add_div {x ε C : ℝ}
    (h : ∀ (K : ℕ) [NeZero K], x ≤ ε + C / K) : x ≤ ε := by
  by_contra hlt
  have hδ : 0 < x - ε := sub_pos.mpr (not_le.mp hlt)
  let K : ℕ := Nat.floor (C / (x - ε)) + 1
  haveI : NeZero K := ⟨Nat.succ_ne_zero _⟩
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hKgt : C / (x - ε) < (K : ℝ) := by
    simpa [K, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (C / (x - ε))
  have hdiv : C / (K : ℝ) < x - ε := by
    rw [div_lt_iff₀ hKpos]
    have hmul := (div_lt_iff₀ hδ).mp hKgt
    linarith
  have hx := h K
  linarith

/-- **TD-24: uniform mixtures suffice** (`force.tex:494-497`: "Uniform mixtures suffice by
continuity, since repetitions approximate any weights. Thus for all sufficiently large `d` the
approximation lower bound already holds for uniform mixtures of unitaries on the original `d`
levels.").  If a circuit simulates the switch with error at most `ε` (`intro.tex:78`) for every
pair of uniform mixtures of `K` unitaries on `ℂ^d` (every `K ≥ 1`, the same `K` for both
boxes), then it does so for every pair of mixed-unitary boxes. -/
theorem simulationError_le_of_uniform {d q : ℕ} [NeZero d] {M : Type} [Fintype M]
    [DecidableEq M]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)) {ε : ℝ}
    (hunif : ∀ (K : ℕ) [NeZero K] (U V : Fin K → Matrix.unitaryGroup (Fin d) ℂ),
      TC.simulationError tree (uniformKraus U) (uniformKraus V) (uniformKraus_complete U)
        (uniformKraus_complete V) ≤ ε)
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1)
    (hB : ∑ j, (B j)ᴴ * B j = 1) (hAmu : IsMixedUnitary (MatrixMap.ofKraus A))
    (hBmu : IsMixedUnitary (MatrixMap.ofKraus B)) :
    TC.simulationError tree A B hA hB ≤ ε := by
  obtain ⟨NA, hNA⟩ := exists_uniform_approx A hA hAmu
  obtain ⟨NB, hNB⟩ := exists_uniform_approx B hB hBmu
  let C : ℝ := ((TC.boxCalls false tree : ℝ) + 1) * NA + ((TC.boxCalls true tree : ℝ) + 1) * NB
  refine le_of_forall_add_div (C := C) fun K _ => ?_
  obtain ⟨U, hU⟩ := hNA K
  obtain ⟨V, hV⟩ := hNB K
  have hlip := simulationError_lipschitz tree A (uniformKraus U) B (uniformKraus V)
    hA (uniformKraus_complete U) hB (uniformKraus_complete V)
  have hle := (abs_sub_le_iff.mp hlip).1
  have hε := hunif K U V
  have h1 : ((TC.boxCalls false tree : ℝ) + 1) *
      (krausChannel A hA).diamondTraceDistance
        (krausChannel (uniformKraus U) (uniformKraus_complete U)) ≤
      ((TC.boxCalls false tree : ℝ) + 1) * ((NA : ℝ) / K) :=
    mul_le_mul_of_nonneg_left hU (by positivity)
  have h2 : ((TC.boxCalls true tree : ℝ) + 1) *
      (krausChannel B hB).diamondTraceDistance
        (krausChannel (uniformKraus V) (uniformKraus_complete V)) ≤
      ((TC.boxCalls true tree : ℝ) + 1) * ((NB : ℝ) / K) :=
    mul_le_mul_of_nonneg_left hV (by positivity)
  have hCdiv : C / K = ((TC.boxCalls false tree : ℝ) + 1) * ((NA : ℝ) / K) +
      ((TC.boxCalls true tree : ℝ) + 1) * ((NB : ℝ) / K) := by
    simp only [C]
    ring
  linarith

/-- **TD-24: uniform mixtures suffice, control `|+⟩` and `A = B`** (`force.tex:494-497`:
"Uniform mixtures suffice by continuity, since repetitions approximate any weights. Thus for all
sufficiently large `d` the approximation lower bound already holds for uniform mixtures of
unitaries on the original `d` levels."; `intro.tex:106-107`: "The lower bound holds even when
`A=B` and the control starts in `|+⟩`.").  If the plus error is at most `ε` for every uniform
mixture of `K` unitaries on `ℂ^d` (every `K ≥ 1`), then it is at most `ε` for every
mixed-unitary box. -/
theorem plusError_le_of_uniform {d q : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) {ε : ℝ}
    (hunif : ∀ (K : ℕ) [NeZero K] (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ),
      TC.plusError tree (uniformKraus U) (uniformKraus_complete U) ≤ ε)
    {I : Type} [Fintype I] [DecidableEq I] (A : I → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hAmu : IsMixedUnitary (MatrixMap.ofKraus A)) :
    TC.plusError tree A hA ≤ ε := by
  obtain ⟨NA, hNA⟩ := exists_uniform_approx A hA hAmu
  let C : ℝ := ((TC.boxCalls false tree : ℝ) + TC.boxCalls true tree + 2) * NA
  refine le_of_forall_add_div (C := C) fun K _ => ?_
  obtain ⟨U, hU⟩ := hNA K
  have hlip := plusError_lipschitz tree A (uniformKraus U) hA (uniformKraus_complete U)
  have hle := (abs_sub_le_iff.mp hlip).1
  have hε := hunif K U
  have h1 : ((TC.boxCalls false tree : ℝ) + TC.boxCalls true tree + 2) *
      (krausChannel A hA).diamondTraceDistance
        (krausChannel (uniformKraus U) (uniformKraus_complete U)) ≤
      ((TC.boxCalls false tree : ℝ) + TC.boxCalls true tree + 2) * ((NA : ℝ) / K) :=
    mul_le_mul_of_nonneg_left hU (by positivity)
  have hCdiv : C / K = ((TC.boxCalls false tree : ℝ) + TC.boxCalls true tree + 2) * ((NA : ℝ) / K) := by
    simp only [C]
    ring
  linarith

/-- **TD-24: lower bounds transfer to uniform mixtures** (`force.tex:494-498`: "Uniform mixtures
suffice by continuity, since repetitions approximate any weights. Thus for all sufficiently large
`d` the approximation lower bound already holds for uniform mixtures of unitaries on the original
`d` levels. The number of unitaries may grow with `d` and the required accuracy.").  If a pair of
mixed-unitary boxes forces error `> ε`, then so does a pair of uniform mixtures of `K` unitaries
on `ℂ^d`, for some `K ≥ 1` depending on the circuit, `d` and `ε`.  Contrapositive of
`simulationError_le_of_uniform`.  This is the transfer step only: the lower bound for uniform
mixtures itself (with its constants and threshold on `d`) is gap TD-25, which applies this
theorem to the mixed-unitary hard families of TD-21. -/
theorem exists_uniform_simulationError_gt {d q : ℕ} [NeZero d] {M : Type} [Fintype M]
    [DecidableEq M]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)) {ε : ℝ}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1)
    (hB : ∑ j, (B j)ᴴ * B j = 1) (hAmu : IsMixedUnitary (MatrixMap.ofKraus A))
    (hBmu : IsMixedUnitary (MatrixMap.ofKraus B))
    (hgt : ε < TC.simulationError tree A B hA hB) :
    ∃ (K : ℕ) (_ : NeZero K) (U V : Fin K → Matrix.unitaryGroup (Fin d) ℂ),
      ε < TC.simulationError tree (uniformKraus U) (uniformKraus V) (uniformKraus_complete U)
        (uniformKraus_complete V) := by
  by_contra h
  have hle : TC.simulationError tree A B hA hB ≤ ε := by
    refine simulationError_le_of_uniform tree ?_ A B hA hB hAmu hBmu
    intro K _ U V
    exact not_lt.mp fun hlt => h ⟨K, inferInstance, U, V, hlt⟩
  exact (not_le.mpr hgt) hle

/-- **TD-24: lower bounds transfer to uniform mixtures, control `|+⟩` and `A = B`**
(`force.tex:494-498`: "Uniform mixtures suffice by continuity, since repetitions approximate any
weights. Thus for all sufficiently large `d` the approximation lower bound already holds for
uniform mixtures of unitaries on the original `d` levels. The number of unitaries may grow with
`d` and the required accuracy."; `intro.tex:106-107`: "The lower bound holds even when `A=B` and
the control starts in `|+⟩`.").  If a mixed-unitary box forces plus error `> ε`, then so does a
uniform mixture of `K` unitaries on `ℂ^d`, for some `K ≥ 1`.  Contrapositive of
`plusError_le_of_uniform`.  This is the transfer step only; the lower bound itself is TD-25. -/
theorem exists_uniform_plusError_gt {d q : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) {ε : ℝ}
    {I : Type} [Fintype I] [DecidableEq I] (A : I → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hAmu : IsMixedUnitary (MatrixMap.ofKraus A))
    (hgt : ε < TC.plusError tree A hA) :
    ∃ (K : ℕ) (_ : NeZero K) (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ),
      ε < TC.plusError tree (uniformKraus U) (uniformKraus_complete U) := by
  by_contra h
  have hle : TC.plusError tree A hA ≤ ε := by
    refine plusError_le_of_uniform tree ?_ A hA hAmu
    intro K _ U
    exact not_lt.mp fun hlt => h ⟨K, inferInstance, U, hlt⟩
  exact (not_le.mpr hgt) hle

end Uniform

end

end Indefinite.TD
