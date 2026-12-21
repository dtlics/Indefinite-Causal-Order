import Indefinite.PBTContentVectors2

/-!
# PBT track: shape projections (module `PBTShapeProjections`)

* **Plan.** Tier C outline, Part 5.11, row `PBTShapeProjections` ("shape projections
  `Π_λ` (central, sum to 1); `C_k Π_λ = (Σ contents)·Π_λ`"), for the external results X1
  (one-sided port-based-teleportation spectrum, `PortBound`, used by Lemma 9) and X2 (two-sided,
  `PortBoundTwoSided`, used by the fixed-error track) of Part 6, along the Okounkov–Vershik
  route.  It replaces the isotypic decomposition (requirement (R1)) and the class-sum content
  rule `LAppClassSumContent` (requirement (R2)) of the `LAppYoung*` track
  (lower-bound appendix outline, Part 3 item E1 and §5.1).  Imports only `PBTContentVectors2`.
* **Paper.** Appendix C (`sections/locations.tex`), subsection "How many Bell pairs can share a
  register?" (`app:port`), bound `eq:portbound`, citing Christandl et al. (CMP 2021,
  Lemmas 3.6–3.7): `h(V†V − I)` is the difference of the transposition sums on all sites and on
  the remaining sites, "on each Young diagram the sum acts by the total content", and "branching
  adds just one box, so the difference acts by the content of that box".  The shape projections
  are the projections onto these Young-diagram sectors; the vectors of the sectors "where the
  remaining sites have Young diagrams of first row at most `a` and first column at most `a'`"
  are those killed by the projections of the other shapes (`mem_iSup_shapeSpace_iff`,
  `iSup_shapeSpace_inf`), and the sector argument after `eq:rows` uses that these projections
  are central ("the sum is central").  The same content rule is used in Appendix D
  (`sections/weights.tex`, after `eq:transfer`).

## Main results

For a representation `ρ` of `S_k` on a finite-dimensional complex inner product space `E`:

* `shapeProj ρ μ` (the paper's `Π_μ`): the orthogonal projection onto the shape space
  `shapeSpace ρ μ` (`PBTContentVectors2`), as an endomorphism of `E`.  Without unitarity:
  `shapeProj_apply_mem`, `shapeProj_apply_of_mem`, `range_shapeProj`,
  `isSymmetricProjection_shapeProj`, `isSymmetric_shapeProj`, `shapeProj_mul_self`,
  `shapeProj_eq_zero_of_card_ne`, `shapeProj_eq_zero_iff` (zero exactly off the realised shapes)
  and **the content rule** `transpSumOp_mul_shapeProj : C_k Π_μ = (totalContent μ)·Π_μ`.
* For a unitary `ρ` (`hρ : IsUnitaryRep ρ`):
  * orthogonality: `shapeProj_apply_eq_zero_of_mem`, `shapeProj_mul_shapeProj_of_ne`;
  * **sum to one**: `sum_shapeProj : Σ_{μ ∈ shapes k} Π_μ = 1`, so the shape projections form a
    complete family of orthogonal projections (`isProjFamily_shapeProj`); `sum_shapeProj_apply`,
    `norm_sq_eq_sum_shapeProj`, and the spectral decomposition of the class sum
    `transpSumOp_eq_sum_shapeProj : C_k = Σ_μ (totalContent μ)·Π_μ`;
  * **centrality**: `commute_shapeProj_of_le_comap` (an operator preserving every shape space
    commutes with every `Π_μ`), `shapeProj_commute` (with every `ρ σ`),
    `shapeProj_commute_algRep` (with the image of `ℂ[S_k]`), `shapeProj_commute_jmOp`,
    `shapeProj_commute_transpSumOp`, `shapeProj_mul_transpSumOp`, and
    `commute_shapeProj_of_commute_jmOp` (an operator commuting with the Jucys–Murphy operators
    commutes with every `Π_μ`);
  * block form of quadratic forms: `inner_map_self_eq_sum_shapeProj`;
  * sectors of prescribed shapes: `mem_iSup_shapeSpace_iff`,
    `sum_filter_shapeProj_apply_of_mem_iSup`, `iSup_shapeSpace_inf`;
  * invariant subspaces are stable under every `Π_μ`: `shapeProj_apply_mem_of_le_comap`.
* Generic: `IsProjFamily s P` (on any complex inner product space `F`, a finite family of
  symmetric operators `P i` with `P i P j = 0` for `i ≠ j` and `Σ P i = 1`), with
  `IsProjFamily.sum_apply`, `IsProjFamily.mul_self`, the block decomposition
  `IsProjFamily.inner_map_self_eq_sum` (`⟪v, A v⟫ = Σ_i ⟪P i v, A (P i v)⟫` for `A` commuting
  with every `P i`) and `IsProjFamily.norm_sq_eq_sum`.
* Intertwining maps: `apply_mem_weightSpace_of_intertwines`,
  `apply_mem_shapeSpace_of_intertwines` (no unitarity) and
  `IsUnitaryRep.shapeProj_apply_of_intertwines` (`Π'_μ ∘ f = f ∘ Π_μ`).
* Branching from `S_{k+1}` to `S_k` on shape spaces: `IsUnitaryRep.shapeSpace_restrictRep_le`
  (the shape space of `α` for `restrictRep ρ` lies in the shape spaces of the one-box
  extensions of `α`) and `IsUnitaryRep.aeval_jmOp_last_apply_eq_zero_of_mem_shapeSpace`
  (on it the last Jucys–Murphy operator `X_k` is killed by `∏_c (X − content c)` over the cells
  `c` addable to `α`).

## Conventions

* `shapeProj ρ μ : Module.End ℂ E` is defined for every Young diagram `μ`; it is `0` unless `μ`
  is a realised shape (`shapeProj_eq_zero_iff`), in particular unless `μ.card = k`, so sums over
  all realised shapes are sums over the finite set `shapes k`.  It needs only
  `[FiniteDimensional ℂ E]` (so that every shape space has an orthogonal projection); unitarity
  is the hypothesis `hρ : IsUnitaryRep ρ`, assumed only where needed.
* Operators are linear endomorphisms (`Module.End ℂ E`), like `ρ σ`, `jmOp ρ i` and
  `transpSumOp ρ`; products are compositions; symmetry is `LinearMap.IsSymmetric`.
* An intertwining map `f : E →ₗ[ℂ] F` from `ρ` to `ρ'` is given pointwise,
  `hf : ∀ σ v, f (ρ σ v) = ρ' σ (f v)` (the field of Mathlib's `Representation.IsIntertwiningMap`).
* Sectors of prescribed shapes are written `⨆ (μ : YoungDiagram) (_ : P μ), shapeSpace ρ μ`, the
  form of `IsUnitaryRep.le_iSup_shapeSpace` (`PBTContentVectors2`); for the first-row sectors
  `P μ := μ.rowLen 0 ≤ a`, for the first-column sectors `P μ := μ.colLen 0 ≤ a'`.
* The branching polynomial is written exactly as in `PBTContentVectors`
  (`aeval_jmOp_last_apply_eq_zero`):
  `∏ c ∈ addableCells α, (Polynomial.X - Polynomial.C (content c : ℂ))`.

## Consumers

* `PBTInduced` (induced module from `S_{k−1}`; right multiplication by `X_k`; its eigenvalues on
  shape `α` are the contents of boxes addable to `α`): the slotwise shape projections
  `Π_α` of the inducing representation (`isSymmetric_shapeProj`,
  `shapeProj_mul_shapeProj_of_ne`, `sum_shapeProj`) form a complete family of orthogonal
  projections of the induced module (`IsProjFamily`, with `IsProjFamily.inner_map_self_eq_sum`
  and `IsProjFamily.norm_sq_eq_sum`) commuting with the right multiplication by `X_k`, because
  `Π_α` is central (`shapeProj_commute`); the cyclic vectors `1 ⊗ w` of shape `α`
  (`apply_mem_shapeSpace_of_intertwines` for the inclusion, an intertwiner into the restriction)
  are killed by the branching polynomial of `α`
  (`aeval_jmOp_last_apply_eq_zero_of_mem_shapeSpace`); the first-row sectors of `PBTFirstRow`
  (`le_iSup_shapeSpace`) are handled by `mem_iSup_shapeSpace_iff` and
  `sum_filter_shapeProj_apply_of_mem_iSup`.
* Later `PBTOneHole` (`shapeProj_apply_of_intertwines` for the identification of the one-hole
  space with the induced module, `shapeProj_apply_mem_of_le_comap`), `PBTPortBound` and
  `PBTTwoSided` (two-sided sectors, `iSup_shapeSpace_inf`).
-/

namespace Indefinite
namespace PBT

open scoped InnerProductSpace

noncomputable section

/-! ### Complete families of orthogonal projections (generic) -/

section Projections

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {ι : Type*}

/-- A **complete family of orthogonal projections** indexed by the finite set `s`: symmetric
operators `P i` (`i ∈ s`) with `P i * P j = 0` for `i ≠ j` in `s` and `Σ_{i ∈ s} P i = 1`.  Each
`P i` (`i ∈ s`) is then idempotent (`IsProjFamily.mul_self`).  The shape projections of a unitary
representation form one (`IsUnitaryRep.isProjFamily_shapeProj`); so do their slotwise copies on
an induced module (`PBTInduced`). -/
structure IsProjFamily (s : Finset ι) (P : ι → Module.End ℂ F) : Prop where
  /-- Every member is symmetric. -/
  isSymmetric : ∀ i ∈ s, (P i).IsSymmetric
  /-- Different members are orthogonal. -/
  mul_eq_zero_of_ne : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i * P j = 0
  /-- The members sum to the identity. -/
  sum_eq_one : ∑ i ∈ s, P i = 1

namespace IsProjFamily

variable {s : Finset ι} {P : ι → Module.End ℂ F}

theorem sum_apply (h : IsProjFamily s P) (v : F) : ∑ i ∈ s, P i v = v := by
  have h' := LinearMap.congr_fun h.sum_eq_one v
  rwa [LinearMap.sum_apply, Module.End.one_apply] at h'

/-- Each member is idempotent: `P i = P i * Σ_j P j = P i * P i`. -/
theorem mul_self (h : IsProjFamily s P) {i : ι} (hi : i ∈ s) : P i * P i = P i := by
  calc P i * P i = P i * ∑ j ∈ s, P j := by
        rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi
          fun j hj hji => h.mul_eq_zero_of_ne i hi j hj hji.symm]
    _ = P i := by rw [h.sum_eq_one, mul_one]

/-- **Block decomposition of a quadratic form.**  If `A` commutes with every member of a
complete family of orthogonal projections, then `⟪v, A v⟫ = Σ_{i ∈ s} ⟪P i v, A (P i v)⟫`.

Proof route: expand `v = Σ_i P i v` in both slots (`sum_apply`, `map_sum`, `inner_sum`,
`sum_inner`).  For `i ≠ j`,
`⟪P i v, A (P j v)⟫ = ⟪P i v, P j (A (P j v))⟫ = ⟪P j (P i v), A (P j v)⟫ = 0`
(`mul_self` and `hA j`, then `isSymmetric j`, then `mul_eq_zero_of_ne j i`), so only the
diagonal terms remain (`Finset.sum_eq_single_of_mem`). -/
theorem inner_map_self_eq_sum (h : IsProjFamily s P) {A : Module.End ℂ F}
    (hA : ∀ i ∈ s, Commute A (P i)) (v : F) :
    ⟪v, A v⟫_ℂ = ∑ i ∈ s, ⟪P i v, A (P i v)⟫_ℂ := by
  calc ⟪v, A v⟫_ℂ
      = ⟪∑ i ∈ s, P i v, A (∑ j ∈ s, P j v)⟫_ℂ := by rw [h.sum_apply v]
    _ = ∑ i ∈ s, ⟪P i v, ∑ j ∈ s, A (P j v)⟫_ℂ := by rw [map_sum, sum_inner]
    _ = ∑ i ∈ s, ⟪P i v, A (P i v)⟫_ℂ := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [inner_sum]
        refine Finset.sum_eq_single_of_mem i hi fun j hj hji => ?_
        have h1 : A (P j v) = P j (A v) := by
          simpa [Module.End.mul_apply] using LinearMap.congr_fun (hA j hj).eq v
        have h2 : P j (P i v) = 0 := by
          simpa [Module.End.mul_apply] using
            LinearMap.congr_fun (h.mul_eq_zero_of_ne j hj i hi hji) v
        rw [h1, ← h.isSymmetric j hj, h2, inner_zero_left]

/-- **Pythagoras** for a complete family of orthogonal projections (`A = 1` above). -/
theorem norm_sq_eq_sum (h : IsProjFamily s P) (v : F) : ‖v‖ ^ 2 = ∑ i ∈ s, ‖P i v‖ ^ 2 := by
  have h' := h.inner_map_self_eq_sum (A := 1) (fun i _ => Commute.one_left (P i)) v
  simp only [Module.End.one_apply, inner_self_eq_norm_sq_to_K] at h'
  exact_mod_cast h'

end IsProjFamily

end Projections

/-! ### Shape projections -/

section ShapeProj

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- The **shape projection** `Π_μ`: the orthogonal projection of `E` onto the shape space of `μ`
(for a unitary representation, the `μ`-isotypic component), as an endomorphism of `E`.  It is
`0` unless `μ` is a realised shape of `ρ` (`shapeProj_eq_zero_iff`). -/
def shapeProj (ρ : Representation ℂ (Equiv.Perm (Fin k)) E) (μ : YoungDiagram) :
    Module.End ℂ E :=
  ((shapeSpace ρ μ).starProjection : E →ₗ[ℂ] E)

variable {ρ : Representation ℂ (Equiv.Perm (Fin k)) E}

theorem shapeProj_apply (μ : YoungDiagram) (v : E) :
    shapeProj ρ μ v = (shapeSpace ρ μ).starProjection v := rfl

theorem shapeProj_apply_mem (μ : YoungDiagram) (v : E) : shapeProj ρ μ v ∈ shapeSpace ρ μ :=
  Submodule.starProjection_apply_mem (shapeSpace ρ μ) v

theorem shapeProj_apply_eq_self_iff {μ : YoungDiagram} {v : E} :
    shapeProj ρ μ v = v ↔ v ∈ shapeSpace ρ μ := by
  rw [shapeProj_apply]
  exact Submodule.starProjection_eq_self_iff

theorem shapeProj_apply_of_mem {μ : YoungDiagram} {v : E} (hv : v ∈ shapeSpace ρ μ) :
    shapeProj ρ μ v = v :=
  shapeProj_apply_eq_self_iff.mpr hv

theorem range_shapeProj (μ : YoungDiagram) :
    LinearMap.range (shapeProj ρ μ) = shapeSpace ρ μ := by
  ext v
  refine ⟨?_, fun hv => ⟨v, shapeProj_apply_of_mem hv⟩⟩
  rintro ⟨w, rfl⟩
  exact shapeProj_apply_mem μ w

/-- `Π_μ` is a symmetric projection (Mathlib `Submodule.isSymmetricProjection_starProjection`). -/
theorem isSymmetricProjection_shapeProj (μ : YoungDiagram) :
    (shapeProj ρ μ).IsSymmetricProjection :=
  (shapeSpace ρ μ).isSymmetricProjection_starProjection

theorem isSymmetric_shapeProj (μ : YoungDiagram) : (shapeProj ρ μ).IsSymmetric :=
  (isSymmetricProjection_shapeProj μ).isSymmetric

theorem shapeProj_mul_self (μ : YoungDiagram) : shapeProj ρ μ * shapeProj ρ μ = shapeProj ρ μ :=
  (isSymmetricProjection_shapeProj μ).isIdempotentElem.eq

/-- A diagram without `k` cells has shape projection `0` (`shapeSpace_eq_bot_of_card_ne`). -/
theorem shapeProj_eq_zero_of_card_ne {μ : YoungDiagram} (h : μ.card ≠ k) :
    shapeProj ρ μ = 0 := by
  have h0 : shapeSpace ρ μ = ⊥ := shapeSpace_eq_bot_of_card_ne h
  ext v
  have hv := shapeProj_apply_mem (ρ := ρ) μ v
  rw [h0, Submodule.mem_bot] at hv
  exact hv

/-- The shape projection of `μ` vanishes iff `μ` is not a realised shape
(`shapeSpace_ne_bot_iff`). -/
theorem shapeProj_eq_zero_iff {μ : YoungDiagram} : shapeProj ρ μ = 0 ↔ ¬ IsShape ρ μ := by
  rw [← shapeSpace_ne_bot_iff, not_ne_iff, ← range_shapeProj, LinearMap.range_eq_bot]

/-- The content rule, pointwise: `C_k` acts on the range of `Π_μ` by the total content of `μ`
(`transpSumOp_apply_of_mem_shapeSpace`). -/
theorem transpSumOp_shapeProj_apply (μ : YoungDiagram) (v : E) :
    transpSumOp ρ (shapeProj ρ μ v) = (totalContent μ : ℂ) • shapeProj ρ μ v :=
  transpSumOp_apply_of_mem_shapeSpace (shapeProj_apply_mem μ v)

/-- **The content rule** `C_k Π_μ = (Σ_{(i,j) ∈ μ} (j − i)) · Π_μ`: the class sum of
transpositions acts on the range of the shape projection of `μ` by the total content of `μ`.
No unitarity is needed. -/
theorem transpSumOp_mul_shapeProj (μ : YoungDiagram) :
    transpSumOp ρ * shapeProj ρ μ = (totalContent μ : ℂ) • shapeProj ρ μ :=
  LinearMap.ext fun v => transpSumOp_shapeProj_apply μ v

/-! #### Unitary representations -/

namespace IsUnitaryRep

/-- **Orthogonality**: `Π_μ` kills the shape space of every other shape
(`orthogonalFamily_shapeSpace`, `Submodule.starProjection_apply_eq_zero_iff`). -/
theorem shapeProj_apply_eq_zero_of_mem (hρ : IsUnitaryRep ρ) {μ ν : YoungDiagram} (h : μ ≠ ν)
    {v : E} (hv : v ∈ shapeSpace ρ ν) : shapeProj ρ μ v = 0 := by
  rw [shapeProj_apply, Submodule.starProjection_apply_eq_zero_iff]
  exact (hρ.orthogonalFamily_shapeSpace.isOrtho h.symm).le hv

/-- The shape projections of different shapes are orthogonal: `Π_μ Π_ν = 0` for `μ ≠ ν`. -/
theorem shapeProj_mul_shapeProj_of_ne (hρ : IsUnitaryRep ρ) {μ ν : YoungDiagram} (h : μ ≠ ν) :
    shapeProj ρ μ * shapeProj ρ ν = 0 :=
  LinearMap.ext fun v => hρ.shapeProj_apply_eq_zero_of_mem h (shapeProj_apply_mem ν v)

/-- **The shape projections sum to the identity**: `Σ_{μ ∈ shapes k} Π_μ = 1`.

Proof route: `LinearMap.ext`; apply `OrthogonalFamily.sum_projection_of_mem_iSup` to the family
`fun μ : ↥(shapes k) => shapeSpace ρ μ` (a `Fintype` index; orthogonal by
`hρ.orthogonalFamily_shapeSpace.comp Subtype.val_injective`), with
`v ∈ ⨆ μ : ↥(shapes k), shapeSpace ρ μ` because `⨆ μ, shapeSpace ρ μ = ⊤`
(`iSup_shapeSpace_eq_top`) and `shapeSpace ρ μ = ⊥` off `shapes k`
(`shapeSpace_eq_bot_of_card_ne`, `mem_shapes`); then `Finset.sum_coe_sort` and
`shapeProj_apply`. -/
theorem sum_shapeProj (hρ : IsUnitaryRep ρ) : ∑ μ ∈ shapes k, shapeProj ρ μ = 1 := by
  have hle : (⊤ : Submodule ℂ E) ≤ LinearMap.ker ((∑ μ ∈ shapes k, shapeProj ρ μ) - 1) := by
    rw [← hρ.iSup_shapeSpace_eq_top]
    refine iSup_le fun ν v hv => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.sum_apply,
      Module.End.one_apply]
    by_cases hν : ν.card = k
    · rw [Finset.sum_eq_single_of_mem ν (mem_shapes.mpr hν) fun μ _ hμν =>
        hρ.shapeProj_apply_eq_zero_of_mem hμν hv]
      exact shapeProj_apply_of_mem hv
    · have hv0 : v = 0 := by
        rwa [shapeSpace_eq_bot_of_card_ne hν, Submodule.mem_bot] at hv
      subst hv0
      simp
  exact LinearMap.ext fun v =>
    sub_eq_zero.mp (LinearMap.mem_ker.mp (hle (Submodule.mem_top (x := v))))

/-- **The shape projections form a complete family of orthogonal projections**, indexed by the
diagrams with `k` cells. -/
theorem isProjFamily_shapeProj (hρ : IsUnitaryRep ρ) : IsProjFamily (shapes k) (shapeProj ρ) :=
  ⟨fun μ _ => isSymmetric_shapeProj μ, fun _ _ _ _ h => hρ.shapeProj_mul_shapeProj_of_ne h,
    hρ.sum_shapeProj⟩

theorem sum_shapeProj_apply (hρ : IsUnitaryRep ρ) (v : E) :
    ∑ μ ∈ shapes k, shapeProj ρ μ v = v :=
  hρ.isProjFamily_shapeProj.sum_apply v

/-- Pythagoras: `‖v‖² = Σ_μ ‖Π_μ v‖²`. -/
theorem norm_sq_eq_sum_shapeProj (hρ : IsUnitaryRep ρ) (v : E) :
    ‖v‖ ^ 2 = ∑ μ ∈ shapes k, ‖shapeProj ρ μ v‖ ^ 2 :=
  hρ.isProjFamily_shapeProj.norm_sq_eq_sum v

/-- **An operator preserving every shape space commutes with every shape projection.**

Proof route: decompose `v = Σ_ν Π_ν v` (`sum_shapeProj_apply`); `A (Π_ν v) ∈ shapeSpace ρ ν`
(`hA ν`, `shapeProj_apply_mem`), so `Π_μ (A v) = Σ_ν Π_μ (A (Π_ν v)) = A (Π_μ v)`: the term
`ν = μ` is fixed (`shapeProj_apply_of_mem`) and the others vanish
(`shapeProj_apply_eq_zero_of_mem`); if `μ ∉ shapes k` both sides vanish
(`shapeProj_eq_zero_of_card_ne`, `mem_shapes`).  (Alternatively
`LinearMap.IsIdempotentElem.commute_iff`: the range `shapeSpace ρ μ` and the kernel
`(shapeSpace ρ μ)ᗮ = ⨆_{ν ≠ μ} shapeSpace ρ ν` are both `A`-invariant.) -/
theorem commute_shapeProj_of_le_comap (hρ : IsUnitaryRep ρ) {A : Module.End ℂ E}
    (hA : ∀ ν, shapeSpace ρ ν ≤ (shapeSpace ρ ν).comap A) (μ : YoungDiagram) :
    Commute A (shapeProj ρ μ) := by
  have hle : (⊤ : Submodule ℂ E) ≤
      LinearMap.ker (A * shapeProj ρ μ - shapeProj ρ μ * A) := by
    rw [← hρ.iSup_shapeSpace_eq_top]
    refine iSup_le fun ν v hv => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, Module.End.mul_apply,
      Module.End.mul_apply]
    have hAv : A v ∈ shapeSpace ρ ν := hA ν hv
    by_cases hμν : μ = ν
    · rw [hμν, shapeProj_apply_of_mem hv, shapeProj_apply_of_mem hAv]
    · rw [hρ.shapeProj_apply_eq_zero_of_mem hμν hv, map_zero,
        hρ.shapeProj_apply_eq_zero_of_mem hμν hAv]
  show A * shapeProj ρ μ = shapeProj ρ μ * A
  exact LinearMap.ext fun v =>
    sub_eq_zero.mp (LinearMap.mem_ker.mp (hle (Submodule.mem_top (x := v))))

/-- **The shape projections are central**: `Π_μ` commutes with every `ρ σ`, because every shape
space is invariant (`shapeSpace_le_comap`). -/
theorem shapeProj_commute (hρ : IsUnitaryRep ρ) (μ : YoungDiagram) (σ : Equiv.Perm (Fin k)) :
    Commute (shapeProj ρ μ) (ρ σ) :=
  (hρ.commute_shapeProj_of_le_comap (fun ν => hρ.shapeSpace_le_comap ν σ) μ).symm

/-- `Π_μ` commutes with the image of every element of `ℂ[S_k]`. -/
theorem shapeProj_commute_algRep (hρ : IsUnitaryRep ρ) (μ : YoungDiagram) (x : PermAlg k) :
    Commute (shapeProj ρ μ) (algRep ρ x) := by
  induction x using induction_ofPerm with
  | hσ σ => rw [algRep_ofPerm]; exact hρ.shapeProj_commute μ σ
  | hadd x y hx hy => rw [map_add]; exact hx.add_right hy
  | hsmul c x hx => rw [map_smul]; exact hx.smul_right c

theorem shapeProj_commute_jmOp (hρ : IsUnitaryRep ρ) (μ : YoungDiagram) (i : Fin k) :
    Commute (shapeProj ρ μ) (jmOp ρ i) :=
  hρ.shapeProj_commute_algRep μ (jm i)

theorem shapeProj_commute_transpSumOp (hρ : IsUnitaryRep ρ) (μ : YoungDiagram) :
    Commute (shapeProj ρ μ) (transpSumOp ρ) :=
  hρ.shapeProj_commute_algRep μ (transpSum k)

theorem shapeProj_mul_transpSumOp (hρ : IsUnitaryRep ρ) (μ : YoungDiagram) :
    shapeProj ρ μ * transpSumOp ρ = (totalContent μ : ℂ) • shapeProj ρ μ := by
  rw [(hρ.shapeProj_commute_transpSumOp μ).eq, transpSumOp_mul_shapeProj]

/-- **Spectral decomposition of the class sum**: `C_k = Σ_{μ ∈ shapes k} (totalContent μ)·Π_μ`
(`sum_shapeProj`, `transpSumOp_mul_shapeProj`). -/
theorem transpSumOp_eq_sum_shapeProj (hρ : IsUnitaryRep ρ) :
    transpSumOp ρ = ∑ μ ∈ shapes k, (totalContent μ : ℂ) • shapeProj ρ μ := by
  calc transpSumOp ρ = transpSumOp ρ * ∑ μ ∈ shapes k, shapeProj ρ μ := by
        rw [hρ.sum_shapeProj, mul_one]
    _ = ∑ μ ∈ shapes k, (totalContent μ : ℂ) • shapeProj ρ μ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ => transpSumOp_mul_shapeProj μ

/-- An operator commuting with every Jucys–Murphy operator preserves every weight space
(`mem_weightSpace_of_commute`), hence every shape space, so it commutes with every shape
projection (`commute_shapeProj_of_le_comap`). -/
theorem commute_shapeProj_of_commute_jmOp (hρ : IsUnitaryRep ρ) {A : Module.End ℂ E}
    (hA : ∀ i, Commute A (jmOp ρ i)) (μ : YoungDiagram) : Commute A (shapeProj ρ μ) := by
  refine hρ.commute_shapeProj_of_le_comap (fun ν => shapeSpace_le_iff.mpr fun T hT => ?_) μ
  intro v hv
  rw [Submodule.mem_comap]
  exact weightSpace_le_shapeSpace hT (mem_weightSpace_of_commute hA hv)

/-- **Block form of a quadratic form** of an operator commuting with the shape projections:
`⟪v, A v⟫ = Σ_μ ⟪Π_μ v, A (Π_μ v)⟫` (`IsProjFamily.inner_map_self_eq_sum`). -/
theorem inner_map_self_eq_sum_shapeProj (hρ : IsUnitaryRep ρ) {A : Module.End ℂ E}
    (hA : ∀ μ, Commute A (shapeProj ρ μ)) (v : E) :
    ⟪v, A v⟫_ℂ = ∑ μ ∈ shapes k, ⟪shapeProj ρ μ v, A (shapeProj ρ μ v)⟫_ℂ :=
  hρ.isProjFamily_shapeProj.inner_map_self_eq_sum (fun μ _ => hA μ) v

/-! #### Sectors of prescribed shapes -/

/-- **The sector of the shapes satisfying `P`** consists of the vectors killed by the shape
projections of all other shapes.  (`PBTFirstRow`: `P μ := μ.rowLen 0 ≤ a`; the column version
`P μ := μ.colLen 0 ≤ a'`.)

Proof route: `→`: `Submodule.iSup_induction` (twice, for the nested supremum): a vector of
`shapeSpace ρ ν` with `P ν` is killed by `Π_μ` for `¬ P μ`, since `μ ≠ ν`
(`shapeProj_apply_eq_zero_of_mem`); zero and sums by `map_zero`, `map_add`.  `←`:
`v = Σ_{μ ∈ shapes k} Π_μ v` (`sum_shapeProj_apply`), the terms with `¬ P μ` vanish, and every
other term lies in `shapeSpace ρ μ ≤ ⨆_{P μ} shapeSpace ρ μ` (`shapeProj_apply_mem`,
`le_iSup₂_of_le`, `Submodule.sum_mem`). -/
theorem mem_iSup_shapeSpace_iff (hρ : IsUnitaryRep ρ) {P : YoungDiagram → Prop} {v : E} :
    v ∈ ⨆ (μ : YoungDiagram) (_ : P μ), shapeSpace ρ μ ↔ ∀ μ, ¬ P μ → shapeProj ρ μ v = 0 := by
  constructor
  · intro hv μ hPμ
    have hle : (⨆ (ν : YoungDiagram) (_ : P ν), shapeSpace ρ ν) ≤
        LinearMap.ker (shapeProj ρ μ) := by
      refine iSup₂_le fun ν hPν w hw => ?_
      rw [LinearMap.mem_ker]
      exact hρ.shapeProj_apply_eq_zero_of_mem (by rintro rfl; exact hPμ hPν) hw
    exact LinearMap.mem_ker.mp (hle hv)
  · intro hv
    rw [← hρ.sum_shapeProj_apply v]
    refine Submodule.sum_mem _ fun μ _ => ?_
    by_cases hPμ : P μ
    · exact le_iSup₂_of_le (f := fun (ν : YoungDiagram) (_ : P ν) => shapeSpace ρ ν) μ hPμ le_rfl
        (shapeProj_apply_mem μ v)
    · rw [hv μ hPμ]
      exact Submodule.zero_mem _

/-- A vector of the sector of the shapes satisfying `P` is the sum of its components of these
shapes (`Finset.sum_filter_of_ne`, `mem_iSup_shapeSpace_iff`, `sum_shapeProj_apply`). -/
theorem sum_filter_shapeProj_apply_of_mem_iSup (hρ : IsUnitaryRep ρ)
    {P : YoungDiagram → Prop} [DecidablePred P] {v : E}
    (hv : v ∈ ⨆ (μ : YoungDiagram) (_ : P μ), shapeSpace ρ μ) :
    ∑ μ ∈ (shapes k).filter P, shapeProj ρ μ v = v := by
  rw [Finset.sum_filter_of_ne fun μ _ h =>
    Classical.byContradiction fun hP => h (hρ.mem_iSup_shapeSpace_iff.mp hv μ hP)]
  exact hρ.sum_shapeProj_apply v

/-- Intersection of sectors: the sector of `P` meets the sector of `Q` in the sector of
`P ∧ Q` (two-sided sectors: first row `≤ a` and first column `≤ a'`). -/
theorem iSup_shapeSpace_inf (hρ : IsUnitaryRep ρ) (P Q : YoungDiagram → Prop) :
    (⨆ (μ : YoungDiagram) (_ : P μ), shapeSpace ρ μ) ⊓
        (⨆ (μ : YoungDiagram) (_ : Q μ), shapeSpace ρ μ) =
      ⨆ (μ : YoungDiagram) (_ : P μ ∧ Q μ), shapeSpace ρ μ := by
  ext v
  rw [Submodule.mem_inf, hρ.mem_iSup_shapeSpace_iff, hρ.mem_iSup_shapeSpace_iff,
    hρ.mem_iSup_shapeSpace_iff]
  constructor
  · rintro ⟨hP, hQ⟩ μ hPQ
    by_cases h : P μ
    · exact hQ μ fun hq => hPQ ⟨h, hq⟩
    · exact hP μ h
  · intro h
    exact ⟨fun μ hP => h μ fun hPQ => hP hPQ.1, fun μ hQ => h μ fun hPQ => hQ hPQ.2⟩

/-- **Invariant subspaces are stable under the shape projections**: if `W` is invariant under
every `ρ σ`, then `Π_μ` maps `W` into itself.

Proof route: `W = ⨆_T (W ⊓ weightSpace ρ T.weight)` (`iSup_inf_weightSpace_tableau`); by
`Submodule.iSup_induction`, for `w ∈ W ⊓ weightSpace ρ T.weight` either `T.shape = μ` and
`Π_μ w = w` (`shapeProj_apply_of_mem`, `weightSpace_le_shapeSpace`), or `T.shape ≠ μ` and
`Π_μ w = 0` (`shapeProj_apply_eq_zero_of_mem`, `weightSpace_le_shapeSpace rfl`); both lie in `W`;
zero and sums by `map_zero`, `map_add`. -/
theorem shapeProj_apply_mem_of_le_comap (hρ : IsUnitaryRep ρ) {W : Submodule ℂ E}
    (hW : ∀ σ, W ≤ W.comap (ρ σ)) (μ : YoungDiagram) {v : E} (hv : v ∈ W) :
    shapeProj ρ μ v ∈ W := by
  have hle : W ≤ W.comap (shapeProj ρ μ) := by
    refine (hρ.iSup_inf_weightSpace_tableau hW).symm.le.trans (iSup_le fun T w hw => ?_)
    rw [Submodule.mem_comap]
    have hwS : w ∈ shapeSpace ρ T.shape := weightSpace_le_shapeSpace (T := T) rfl hw.2
    by_cases hT : μ = T.shape
    · rw [hT, shapeProj_apply_of_mem hwS]
      exact hw.1
    · rw [hρ.shapeProj_apply_eq_zero_of_mem hT hwS]
      exact W.zero_mem
  exact hle hv

end IsUnitaryRep

end ShapeProj

/-! ### Intertwining maps -/

section Intertwining

variable {k : ℕ} {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {ρ : Representation ℂ (Equiv.Perm (Fin k)) E} {ρ' : Representation ℂ (Equiv.Perm (Fin k)) F}
  {f : E →ₗ[ℂ] F}

/-- An intertwining map sends weight vectors to weight vectors of the same weight: it
intertwines the Jucys–Murphy operators (`jmOp_eq_sum`). -/
theorem apply_mem_weightSpace_of_intertwines (hf : ∀ σ v, f (ρ σ v) = ρ' σ (f v))
    {α : Fin k → ℂ} {v : E} (hv : v ∈ weightSpace ρ α) : f v ∈ weightSpace ρ' α := by
  rw [mem_weightSpace_iff] at hv ⊢
  intro i
  have h : jmOp ρ' i (f v) = f (jmOp ρ i v) := by
    rw [jmOp_eq_sum, jmOp_eq_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => (hf _ v).symm
  rw [h, hv i, map_smul]

/-- An intertwining map sends the shape space of `μ` into the shape space of `μ`. -/
theorem apply_mem_shapeSpace_of_intertwines (hf : ∀ σ v, f (ρ σ v) = ρ' σ (f v))
    {μ : YoungDiagram} {v : E} (hv : v ∈ shapeSpace ρ μ) : f v ∈ shapeSpace ρ' μ := by
  have hle : shapeSpace ρ μ ≤ (shapeSpace ρ' μ).comap f := by
    refine shapeSpace_le_iff.mpr fun T hT => ?_
    intro w hw
    rw [Submodule.mem_comap]
    exact weightSpace_le_shapeSpace hT (apply_mem_weightSpace_of_intertwines hf hw)
  exact hle hv

end Intertwining

section IntertwiningUnitary

variable {k : ℕ} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ρ : Representation ℂ (Equiv.Perm (Fin k)) E} {ρ' : Representation ℂ (Equiv.Perm (Fin k)) F}
  {f : E →ₗ[ℂ] F}

/-- **Naturality of the shape projections**: an intertwining map between unitary
representations commutes with the shape projections, `Π'_μ (f v) = f (Π_μ v)`.

Proof route: `v = Σ_ν Π_ν v` (`hρ.sum_shapeProj_apply`), so `f v = Σ_ν f (Π_ν v)` (`map_sum`)
with `f (Π_ν v) ∈ shapeSpace ρ' ν` (`apply_mem_shapeSpace_of_intertwines`,
`shapeProj_apply_mem`); apply `Π'_μ` (`map_sum`): the term `ν = μ` is fixed
(`shapeProj_apply_of_mem`) and the others vanish (`hρ'.shapeProj_apply_eq_zero_of_mem`),
`Finset.sum_eq_single`; if `μ ∉ shapes k` both sides vanish (`shapeProj_eq_zero_of_card_ne`,
`mem_shapes`, `map_zero`). -/
theorem IsUnitaryRep.shapeProj_apply_of_intertwines (hρ : IsUnitaryRep ρ)
    (hρ' : IsUnitaryRep ρ') (hf : ∀ σ v, f (ρ σ v) = ρ' σ (f v)) (μ : YoungDiagram) (v : E) :
    shapeProj ρ' μ (f v) = f (shapeProj ρ μ v) := by
  have hle : (⊤ : Submodule ℂ E) ≤
      LinearMap.ker (shapeProj ρ' μ ∘ₗ f - f ∘ₗ shapeProj ρ μ) := by
    rw [← hρ.iSup_shapeSpace_eq_top]
    refine iSup_le fun ν w hw => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.comp_apply,
      LinearMap.comp_apply]
    have hfw : f w ∈ shapeSpace ρ' ν := apply_mem_shapeSpace_of_intertwines hf hw
    by_cases hμν : μ = ν
    · rw [hμν, shapeProj_apply_of_mem hfw, shapeProj_apply_of_mem hw]
    · rw [hρ'.shapeProj_apply_eq_zero_of_mem hμν hfw, hρ.shapeProj_apply_eq_zero_of_mem hμν hw,
        map_zero]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle (Submodule.mem_top (x := v))))

end IntertwiningUnitary

/-! ### Branching from `S_{k+1}` to `S_k` on shape spaces -/

section Branching

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {ρ : Representation ℂ (Equiv.Perm (Fin (k + 1))) E}

namespace IsUnitaryRep

/-- **Branching adds one box** (shape spaces): the vectors of shape `α` for the restriction to
`S_k` lie in the shape spaces of `ρ` of the diagrams obtained from `α` by adding one box
(`weightSpace_restrictRep_eq_iSup`, `StdTableau.shape_extend`). -/
theorem shapeSpace_restrictRep_le (hρ : IsUnitaryRep ρ) (α : YoungDiagram) :
    shapeSpace (restrictRep ρ) α ≤
      ⨆ (c : ℕ × ℕ) (hc : IsAddable α c), shapeSpace ρ (addCell α c hc) := by
  refine shapeSpace_le_iff.mpr fun T hT => ?_
  subst hT
  rw [hρ.weightSpace_restrictRep_eq_iSup T]
  refine iSup₂_le fun c hc => ?_
  exact (weightSpace_le_shapeSpace (StdTableau.shape_extend T c hc)).trans
    (le_iSup₂_of_le c hc le_rfl)

/-- **The last Jucys–Murphy operator on a restricted shape space**: on the vectors of shape `α`
for the restriction `restrictRep ρ`, the operator `X_k = jmOp ρ (Fin.last k)` is killed by
`∏_c (X − content c)` over the cells `c` addable to `α`; so its eigenvalues there are contents of
cells addable to `α`, which lie between `−α.colLen 0` and `α.rowLen 0`
(`IsAddable.neg_colLen_le_content`, `IsAddable.content_le_rowLen`).  This is the shape-space
form of `aeval_jmOp_last_apply_eq_zero` (summed over the tableaux of shape `α`). -/
theorem aeval_jmOp_last_apply_eq_zero_of_mem_shapeSpace (hρ : IsUnitaryRep ρ)
    (α : YoungDiagram) {v : E} (hv : v ∈ shapeSpace (restrictRep ρ) α) :
    Polynomial.aeval (jmOp ρ (Fin.last k))
        (∏ c ∈ addableCells α, (Polynomial.X - Polynomial.C (content c : ℂ))) v = 0 := by
  have hle : shapeSpace (restrictRep ρ) α ≤ LinearMap.ker (Polynomial.aeval (jmOp ρ (Fin.last k))
      (∏ c ∈ addableCells α, (Polynomial.X - Polynomial.C (content c : ℂ)))) := by
    refine shapeSpace_le_iff.mpr fun T hT => ?_
    intro w hw
    rw [LinearMap.mem_ker, ← hT]
    exact hρ.aeval_jmOp_last_apply_eq_zero T hw
  exact hle hv

end IsUnitaryRep

end Branching

end

end PBT
end Indefinite
