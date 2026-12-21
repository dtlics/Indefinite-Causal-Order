import Indefinite.PBTContentVectors
import Indefinite.PBTTableauxMoves

/-!
# PBT track: realised shapes and shape spaces (module `PBTContentVectors2`)

* **Plan.** Tier C outline, Part 5.11, row `PBTContentVectors2` ("realised weights are
  closed under admissible moves; all tableaux of a realised shape occur"), for the external
  results X1 (one-sided port-based-teleportation spectrum, `PortBound`, used by Lemma 9) and X2
  (two-sided, `PortBoundTwoSided`, used by the fixed-error track) of Part 6, along the
  Okounkov–Vershik route.  It replaces the half "every content vector of a realised shape is a
  weight" of `LAppOVSpectrum1..3` and the decomposition by Young diagrams (requirement (R1)) of
  the `LAppYoung*` track (lower-bound appendix outline, Part 3 item E1 and §5.1).  Imports only
  `PBTContentVectors` and `PBTTableauxMoves`.
* **Paper.** Appendix C (`sections/locations.tex`), subsection "How many Bell pairs can share a
  register?" (`app:port`), bound `eq:portbound`, citing Christandl et al. (CMP 2021,
  Lemmas 3.6–3.7): "on each Young diagram the sum acts by the total content", on the sectors
  "where the remaining sites have Young diagrams of first row at most `a` and first column at
  most `a'`"; and the sector argument after `eq:portbound` ("the sum of the `a`-site
  symmetrizers … is central and by branching at least one summand has norm one there"), which
  needs, together with one tableau of a shape, the tableau whose first entries fill the first
  row (column).  The same content rule is used in Appendix D (`sections/weights.tex`, after
  `eq:transfer`).

## Main results

For a unitary representation `ρ` of `S_k` (`hρ : IsUnitaryRep ρ`) on a complex inner product
space `E`:

* **Realised weights are closed under admissible moves**: `IsUnitaryRep.isWeight_swap_tableau`
  (weights); `swap_apply_mem_sup_swap`, `heckeSwap_mem_weightSpace_swap` (vectors: `s_a` maps the
  weight space of `T` into those of `T` and `s_a T`); for non-admissible adjacent pairs `s_a`
  acts by `+1` (`swap_apply_of_cell_right`, same row) or `−1` (`swap_apply_of_cell_below`, same
  column).  The adjacent-pair forms `swap_apply_eq_self_of_adj`, `swap_apply_eq_neg_of_adj`,
  `heckeSwap_mem_weightSpace_of_adj`, `swap_apply_mem_sup_of_adj` restate `PBTWeightsLocal` for
  `a, b : Fin k` with `b = a + 1`.
* **All tableaux of a realised shape occur**: `IsUnitaryRep.isWeight_of_shape_eq`; with the
  predicate `IsShape ρ μ` ("some tableau of shape `μ` labels a weight"),
  `IsUnitaryRep.isWeight_of_isShape` and `isShape_iff`.
* **Shape spaces** `shapeSpace ρ μ = ⨆_{T.shape = μ} weightSpace ρ T.weight` (the
  `μ`-isotypic component): `C_k` acts on it by the total content of `μ`
  (`transpSumOp_apply_of_mem_shapeSpace`, no unitarity); it is nonzero iff `μ` is realised
  (`shapeSpace_ne_bot_iff`); it is invariant under every `ρ σ`
  (**`IsUnitaryRep.shapeSpace_le_comap`**, through `swap_apply_mem_shapeSpace`); the shape
  spaces are mutually orthogonal (**`orthogonalFamily_shapeSpace`**) and span `E`
  (`iSup_shapeSpace_eq_top`, `isInternal_shapeSpace`).
* **Invariant subspaces** `W` (`hW : ∀ σ, W ≤ W.comap (ρ σ)`, the hypothesis of Mathlib's
  `Representation.subrepresentation`): the restriction is unitary
  (`IsUnitaryRep.subrepresentation`), its Jucys–Murphy operators and weight spaces are those of
  `ρ` cut down to `W` (`jmOp_subrepresentation_apply`, `mem_weightSpace_subrepresentation_iff`,
  `map_weightSpace_subrepresentation`, `isWeight_subrepresentation_iff`,
  `isShape_subrepresentation_iff`), so all results above apply inside `W`.  In particular all
  tableaux of a shape realised in `W` occur in `W` (`inf_weightSpace_ne_bot_of_shape_eq`),
  `W` is the sum of its Gelfand–Tsetlin parts (**`iSup_inf_weightSpace_tableau`**), and `W`
  lies in the sum of the shape spaces of the shapes realised in `W`
  (**`le_iSup_shapeSpace`**).

## Conventions

* As in `PBTContentVectors`: weights are complex (`T.weight i = (T.contentVec i : ℂ)`),
  indices are 0-based, an adjacent pair is `a, b : Fin k` with `(b : ℕ) = a + 1`
  (`PBTTableauxMoves`), and the Coxeter generator `s_a` is `Equiv.swap a b`.  The weight of the
  admissible transposition `T.swap a b h` is `T.weight ∘ Equiv.swap a b` (`weight_swap`, `rfl`).
* A shape is a Young diagram `μ`; `IsShape ρ μ` forces `μ.card = k` (`IsShape.card_eq`), and
  `shapeSpace ρ μ = ⊥` when `μ.card ≠ k` (`shapeSpace_eq_bot_of_card_ne`), so sums over all
  diagrams and over `shapes k` agree.
* Invariant subspaces are given as Mathlib does for `Representation.subrepresentation`; the
  restricted representation is `Representation.subrepresentation ρ W hW`, a representation on
  the inner product space `↥W` (finite-dimensional when `E` is).

## Consumers

* `PBTShapeProjections` (shape projections `Π_μ`, central, summing to `1`,
  `C_k Π_μ = (Σ contents)·Π_μ`): `shapeSpace`, `shapeSpace_le_comap` (centrality, with
  `IsUnitaryRep.adjoint_eq`), `orthogonalFamily_shapeSpace`, `iSup_shapeSpace_eq_top`,
  `isInternal_shapeSpace`, `shapeSpace_eq_bot_of_card_ne` (sum to `1` over `shapes k`),
  `transpSumOp_apply_of_mem_shapeSpace`, `shapeSpace_ne_bot_iff`.
* `PBTFirstRow` (`ker N_{a+1}` contains only shapes with `α₁ ≤ a`; the column version):
  for the invariant subspace `W = ker N_{a+1}`, `le_iSup_shapeSpace` with
  `P μ := μ.rowLen 0 ≤ a` reduces the claim to the shapes realised in
  `Representation.subrepresentation ρ W hW`; for such a shape with `α₁ > a`,
  `StdTableau.exists_firstRow` and `IsUnitaryRep.isWeight_of_isShape` (applied to
  `hρ.subrepresentation hW`) give a nonzero vector of `W` whose first `a + 1` entries fill the
  first row, fixed by the transpositions of the first `a + 1` sites (`swap_apply_of_cell_right`;
  `swap_apply_of_cell_below` and `exists_firstCol` for the column version).
* Later `PBTInduced`, `PBTTwoSided` (shape spaces of `restrictRep ρ`, the two-sided sectors as
  the invariant subspace `ker N_{a+1} ⊓ ker N'_{a'+1}`).
-/

namespace Indefinite
namespace PBT

noncomputable section

/-! ### Weights of tableaux under admissible transpositions -/

namespace StdTableau

variable {k : ℕ}

/-- The weight of the admissible transposition `s_a T` is the swapped weight
(`contentVec_swap`). -/
theorem weight_swap (T : StdTableau k) (a b : Fin k) (h : T.Admissible a b) :
    (T.swap a b h).weight = T.weight ∘ Equiv.swap a b := rfl

@[simp] theorem weight_swap_apply (T : StdTableau k) (a b : Fin k) (h : T.Admissible a b)
    (i : Fin k) : (T.swap a b h).weight i = T.weight (Equiv.swap a b i) := rfl

/-- Admissibility in terms of the complex weight (`admissible_iff_cast_contentVec`). -/
theorem admissible_iff_weight (T : StdTableau k) (a b : Fin k) :
    T.Admissible a b ↔ (b : ℕ) = (a : ℕ) + 1 ∧ T.weight b ≠ T.weight a + 1 ∧
      T.weight b ≠ T.weight a - 1 :=
  admissible_iff_cast_contentVec (R := ℂ) T a b

/-- If the cell of `b` lies directly right of the cell of `a`, the weights differ by `+1`. -/
theorem weight_of_cell_right (T : StdTableau k) {a b : Fin k}
    (hc : T.cell b = ((T.cell a).1, (T.cell a).2 + 1)) : T.weight b = T.weight a + 1 := by
  have h : T.contentVec b = T.contentVec a + 1 := by
    simp only [contentVec_apply, hc, content]
    omega
  rw [weight_apply, weight_apply, h, Int.cast_add, Int.cast_one]

/-- If the cell of `b` lies directly below the cell of `a`, the weights differ by `−1`. -/
theorem weight_of_cell_below (T : StdTableau k) {a b : Fin k}
    (hc : T.cell b = ((T.cell a).1 + 1, (T.cell a).2)) : T.weight b = T.weight a - 1 := by
  have h : T.contentVec b = T.contentVec a - 1 := by
    simp only [contentVec_apply, hc, content]
    omega
  rw [weight_apply, weight_apply, h, Int.cast_sub, Int.cast_one]

end StdTableau

/-! ### Realised shapes and shape spaces (no unitarity needed) -/

section General

variable {k : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The Young diagram `μ` is a *realised shape* of `ρ`: the content vector of some standard
tableau of shape `μ` is a weight of `ρ`.  For a unitary `ρ` the content vector of *every*
standard tableau of shape `μ` is then a weight (`IsUnitaryRep.isWeight_of_isShape`). -/
def IsShape (ρ : Representation ℂ (Equiv.Perm (Fin k)) E) (μ : YoungDiagram) : Prop :=
  ∃ T : StdTableau k, T.shape = μ ∧ IsWeight ρ T.weight

/-- The *shape space* of `μ`: the sum of the weight spaces of the standard tableaux of shape
`μ`.  For a unitary representation it is invariant (`IsUnitaryRep.shapeSpace_le_comap`), the
shape spaces are mutually orthogonal and span the space (`IsUnitaryRep.isInternal_shapeSpace`):
it is the `μ`-isotypic component, whose orthogonal projection is the shape projection `Π_μ` of
`PBTShapeProjections`. -/
def shapeSpace (ρ : Representation ℂ (Equiv.Perm (Fin k)) E) (μ : YoungDiagram) :
    Submodule ℂ E :=
  ⨆ (T : StdTableau k) (_ : T.shape = μ), weightSpace ρ T.weight

variable {ρ : Representation ℂ (Equiv.Perm (Fin k)) E}

theorem isShape_of_isWeight {T : StdTableau k} (hT : IsWeight ρ T.weight) : IsShape ρ T.shape :=
  ⟨T, rfl, hT⟩

/-- A realised shape has `k` cells. -/
theorem IsShape.card_eq {μ : YoungDiagram} (h : IsShape ρ μ) : μ.card = k := by
  obtain ⟨T, rfl, -⟩ := h
  exact T.card_shape

theorem shapeSpace_le_iff {μ : YoungDiagram} {U : Submodule ℂ E} :
    shapeSpace ρ μ ≤ U ↔ ∀ T : StdTableau k, T.shape = μ → weightSpace ρ T.weight ≤ U :=
  iSup₂_le_iff

theorem weightSpace_le_shapeSpace {T : StdTableau k} {μ : YoungDiagram} (h : T.shape = μ) :
    weightSpace ρ T.weight ≤ shapeSpace ρ μ :=
  le_iSup₂_of_le T h le_rfl

/-- **The content rule on a shape space**: `C_k = Σ_i X_i` acts on the shape space of `μ` by the
total content of `μ` (`transpSumOp_apply_of_mem_tableau` on each weight space). -/
theorem transpSumOp_apply_of_mem_shapeSpace {μ : YoungDiagram} {v : E}
    (hv : v ∈ shapeSpace ρ μ) : transpSumOp ρ v = (totalContent μ : ℂ) • v := by
  have hle : shapeSpace ρ μ ≤ Module.End.eigenspace (transpSumOp ρ) (totalContent μ : ℂ) := by
    refine shapeSpace_le_iff.mpr fun T hT => ?_
    intro w hw
    rw [Module.End.mem_eigenspace_iff, transpSumOp_apply_of_mem_tableau hw, hT]
  exact Module.End.mem_eigenspace_iff.mp (hle hv)

/-- The shape space of `μ` is nonzero iff `μ` is a realised shape. -/
theorem shapeSpace_ne_bot_iff {μ : YoungDiagram} : shapeSpace ρ μ ≠ ⊥ ↔ IsShape ρ μ := by
  constructor
  · intro h
    by_contra hμ
    refine h (eq_bot_iff.mpr (shapeSpace_le_iff.mpr fun T hT => ?_))
    have hw : weightSpace ρ T.weight = ⊥ := by
      by_contra hw
      exact hμ ⟨T, hT, hw⟩
    exact hw.le
  · rintro ⟨T, rfl, hT⟩
    exact ne_bot_of_le_ne_bot hT (weightSpace_le_shapeSpace rfl)

/-- A diagram without `k` cells has shape space `0`. -/
theorem shapeSpace_eq_bot_of_card_ne {μ : YoungDiagram} (h : μ.card ≠ k) :
    shapeSpace ρ μ = ⊥ :=
  eq_bot_iff.mpr (shapeSpace_le_iff.mpr fun T hT =>
    (h (by rw [← hT]; exact T.card_shape)).elim)

/-! #### Restriction to an invariant subspace -/

variable {W : Submodule ℂ E}

/-- The Jucys–Murphy operators of the restriction to an invariant subspace are those of `ρ`. -/
theorem jmOp_subrepresentation_apply (hW : ∀ σ, W ≤ W.comap (ρ σ)) (i : Fin k) (w : W) :
    (jmOp (Representation.subrepresentation ρ W hW) i w : E) = jmOp ρ i w := by
  rw [jmOp_eq_sum, jmOp_eq_sum, LinearMap.sum_apply, LinearMap.sum_apply, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun j _ => rfl

theorem mem_weightSpace_subrepresentation_iff (hW : ∀ σ, W ≤ W.comap (ρ σ))
    {α : Fin k → ℂ} {w : W} :
    w ∈ weightSpace (Representation.subrepresentation ρ W hW) α ↔ (w : E) ∈ weightSpace ρ α := by
  rw [mem_weightSpace_iff, mem_weightSpace_iff]
  refine forall_congr' fun i => ?_
  rw [← jmOp_subrepresentation_apply hW, ← Submodule.coe_smul, SetLike.coe_eq_coe]

/-- The weight spaces of the restriction to `W` are the weight spaces of `ρ` cut down to `W`. -/
theorem map_weightSpace_subrepresentation (hW : ∀ σ, W ≤ W.comap (ρ σ)) (α : Fin k → ℂ) :
    (weightSpace (Representation.subrepresentation ρ W hW) α).map W.subtype =
      W ⊓ weightSpace ρ α := by
  ext v
  rw [Submodule.mem_map, Submodule.mem_inf]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, (mem_weightSpace_subrepresentation_iff hW).mp hw⟩
  · rintro ⟨hvW, hv⟩
    exact ⟨⟨v, hvW⟩, (mem_weightSpace_subrepresentation_iff hW).mpr hv, rfl⟩

/-- `α` is a weight of the restriction to `W` iff `W` contains a nonzero vector of weight `α`. -/
theorem isWeight_subrepresentation_iff (hW : ∀ σ, W ≤ W.comap (ρ σ)) {α : Fin k → ℂ} :
    IsWeight (Representation.subrepresentation ρ W hW) α ↔ W ⊓ weightSpace ρ α ≠ ⊥ := by
  rw [isWeight_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨w, hw, hw0⟩
    exact ⟨(w : E), ⟨w.2, (mem_weightSpace_subrepresentation_iff hW).mp hw⟩,
      fun h => hw0 (Submodule.coe_eq_zero.mp h)⟩
  · rintro ⟨v, ⟨hvW, hv⟩, hv0⟩
    exact ⟨⟨v, hvW⟩, (mem_weightSpace_subrepresentation_iff hW).mpr hv,
      fun h => hv0 (Submodule.coe_eq_zero.mpr h)⟩

/-- The realised shapes of the restriction to `W`. -/
theorem isShape_subrepresentation_iff (hW : ∀ σ, W ≤ W.comap (ρ σ)) {μ : YoungDiagram} :
    IsShape (Representation.subrepresentation ρ W hW) μ ↔
      ∃ T : StdTableau k, T.shape = μ ∧ W ⊓ weightSpace ρ T.weight ≠ ⊥ :=
  exists_congr fun _ => and_congr_right fun _ => isWeight_subrepresentation_iff hW

end General

/-- An adjacent pair `(a, b)` of `Fin (n + 1)` (`b = a + 1`) is `(i.castSucc, i.succ)`. -/
private theorem exists_castSucc_succ_eq {n : ℕ} {a b : Fin (n + 1)}
    (hab : (b : ℕ) = (a : ℕ) + 1) : ∃ i : Fin n, i.castSucc = a ∧ i.succ = b :=
  ⟨⟨a, by have := b.isLt; omega⟩, Fin.ext rfl, Fin.ext (by rw [Fin.val_succ]; exact hab.symm)⟩

/-! ### Unitary representations -/

section Unitary

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ρ : Representation ℂ (Equiv.Perm (Fin k)) E}

namespace IsUnitaryRep

/-! #### The local rules for an adjacent pair `b = a + 1` of `Fin k` -/

/-- `PBTWeightsLocal.swap_apply_eq_self` for an adjacent pair: `a_b = a_a + 1 ⇒ s_a v = v`. -/
theorem swap_apply_eq_self_of_adj (hρ : IsUnitaryRep ρ) {α : Fin k → ℂ} {v : E}
    (hv : v ∈ weightSpace ρ α) {a b : Fin k} (hab : (b : ℕ) = (a : ℕ) + 1)
    (h : α b = α a + 1) : ρ (Equiv.swap a b) v = v := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := b.isLt; omega⟩
  obtain ⟨i, rfl, rfl⟩ := exists_castSucc_succ_eq hab
  exact hρ.swap_apply_eq_self hv i h

/-- `PBTWeightsLocal.swap_apply_eq_neg` for an adjacent pair: `a_b = a_a − 1 ⇒ s_a v = −v`. -/
theorem swap_apply_eq_neg_of_adj (hρ : IsUnitaryRep ρ) {α : Fin k → ℂ} {v : E}
    (hv : v ∈ weightSpace ρ α) {a b : Fin k} (hab : (b : ℕ) = (a : ℕ) + 1)
    (h : α b = α a - 1) : ρ (Equiv.swap a b) v = -v := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := b.isLt; omega⟩
  obtain ⟨i, rfl, rfl⟩ := exists_castSucc_succ_eq hab
  exact hρ.swap_apply_eq_neg hv i h

/-- `PBTWeightsLocal.heckeSwap_mem_weightSpace` for an adjacent pair: the Okounkov–Vershik swap
`s_a v − (a_b − a_a)⁻¹ v` of a weight vector has the swapped weight. -/
theorem heckeSwap_mem_weightSpace_of_adj (hρ : IsUnitaryRep ρ) {α : Fin k → ℂ} {v : E}
    (hv : v ∈ weightSpace ρ α) {a b : Fin k} (hab : (b : ℕ) = (a : ℕ) + 1) :
    heckeSwap (ρ (Equiv.swap a b)) (α a) (α b) v ∈ weightSpace ρ (α ∘ Equiv.swap a b) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := b.isLt; omega⟩
  obtain ⟨i, rfl, rfl⟩ := exists_castSucc_succ_eq hab
  exact hρ.heckeSwap_mem_weightSpace hv i

/-- `PBTWeightsLocal.swap_apply_mem_sup` for an adjacent pair. -/
theorem swap_apply_mem_sup_of_adj (hρ : IsUnitaryRep ρ) {α : Fin k → ℂ} {v : E}
    (hv : v ∈ weightSpace ρ α) {a b : Fin k} (hab : (b : ℕ) = (a : ℕ) + 1) :
    ρ (Equiv.swap a b) v ∈ weightSpace ρ α ⊔ weightSpace ρ (α ∘ Equiv.swap a b) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := b.isLt; omega⟩
  obtain ⟨i, rfl, rfl⟩ := exists_castSucc_succ_eq hab
  exact hρ.swap_apply_mem_sup hv i

/-! #### Gelfand–Tsetlin vectors of tableaux under the Coxeter generators -/

/-- **Same row**: if the cell of `b = a + 1` lies directly right of the cell of `a`, then `s_a`
fixes every vector of the weight space of `T`. -/
theorem swap_apply_of_cell_right (hρ : IsUnitaryRep ρ) {T : StdTableau k} {v : E}
    (hv : v ∈ weightSpace ρ T.weight) {a b : Fin k} (hab : (b : ℕ) = (a : ℕ) + 1)
    (hc : T.cell b = ((T.cell a).1, (T.cell a).2 + 1)) : ρ (Equiv.swap a b) v = v :=
  hρ.swap_apply_eq_self_of_adj hv hab (T.weight_of_cell_right hc)

/-- **Same column**: if the cell of `b = a + 1` lies directly below the cell of `a`, then `s_a`
negates every vector of the weight space of `T`. -/
theorem swap_apply_of_cell_below (hρ : IsUnitaryRep ρ) {T : StdTableau k} {v : E}
    (hv : v ∈ weightSpace ρ T.weight) {a b : Fin k} (hab : (b : ℕ) = (a : ℕ) + 1)
    (hc : T.cell b = ((T.cell a).1 + 1, (T.cell a).2)) : ρ (Equiv.swap a b) v = -v :=
  hρ.swap_apply_eq_neg_of_adj hv hab (T.weight_of_cell_below hc)

/-- For an admissible pair, `s_a` maps the weight space of `T` into the sum of the weight spaces
of `T` and of the moved tableau `s_a T`. -/
theorem swap_apply_mem_sup_swap (hρ : IsUnitaryRep ρ) {T : StdTableau k} {v : E}
    (hv : v ∈ weightSpace ρ T.weight) {a b : Fin k} (h : T.Admissible a b) :
    ρ (Equiv.swap a b) v ∈ weightSpace ρ T.weight ⊔ weightSpace ρ (T.swap a b h).weight := by
  rw [StdTableau.weight_swap]
  exact hρ.swap_apply_mem_sup_of_adj hv h.adj

/-- **Realised weights are closed under admissible moves (vector form)**: the Okounkov–Vershik
swap of a Gelfand–Tsetlin vector of `T` is a Gelfand–Tsetlin vector of `s_a T` (nonzero for
`v ≠ 0`, `IsH2.heckeSwap_ne_zero`). -/
theorem heckeSwap_mem_weightSpace_swap (hρ : IsUnitaryRep ρ) {T : StdTableau k} {v : E}
    (hv : v ∈ weightSpace ρ T.weight) {a b : Fin k} (h : T.Admissible a b) :
    heckeSwap (ρ (Equiv.swap a b)) (T.weight a) (T.weight b) v ∈
      weightSpace ρ (T.swap a b h).weight := by
  rw [StdTableau.weight_swap]
  exact hρ.heckeSwap_mem_weightSpace_of_adj hv h.adj

/-! #### Realised weights and realised shapes -/

/-- **Realised weights are closed under admissible moves**: if the content vector of `T` is a
weight, so is the content vector of `s_a T` for every admissible pair (`localRules.swap_mem`,
`StdTableau.admissible_iff_weight`). -/
theorem isWeight_swap_tableau (hρ : IsUnitaryRep ρ) {T : StdTableau k}
    (hT : IsWeight ρ T.weight) {a b : Fin k} (h : T.Admissible a b) :
    IsWeight ρ (T.swap a b h).weight := by
  obtain ⟨hab, h1, h2⟩ := (T.admissible_iff_weight a b).mp h
  rw [StdTableau.weight_swap]
  exact hρ.localRules.swap_mem T.weight hT a b hab h1 h2

/-- **All tableaux of a realised shape occur**: if the content vector of `T` is a weight, so is
the content vector of every standard tableau of the same shape
(`StdTableau.contentVec_mem_of_shape_eq` for the set of weights, closed under the swaps of
`localRules.swap_mem`). -/
theorem isWeight_of_shape_eq (hρ : IsUnitaryRep ρ) {T T' : StdTableau k}
    (hs : T.shape = T'.shape) (hT : IsWeight ρ T.weight) : IsWeight ρ T'.weight :=
  StdTableau.contentVec_mem_of_shape_eq (R := ℂ) {α | IsWeight ρ α}
    (fun α hα a b hab _ h1 h2 => hρ.localRules.swap_mem α hα a b hab h1 h2) hs hT

theorem isWeight_iff_of_shape_eq (hρ : IsUnitaryRep ρ) {T T' : StdTableau k}
    (hs : T.shape = T'.shape) : IsWeight ρ T.weight ↔ IsWeight ρ T'.weight :=
  ⟨hρ.isWeight_of_shape_eq hs, hρ.isWeight_of_shape_eq hs.symm⟩

/-- Every standard tableau of a realised shape labels a weight. -/
theorem isWeight_of_isShape (hρ : IsUnitaryRep ρ) {μ : YoungDiagram} (hμ : IsShape ρ μ)
    {T : StdTableau k} (hT : T.shape = μ) : IsWeight ρ T.weight := by
  obtain ⟨T₀, h₀, hw⟩ := hμ
  exact hρ.isWeight_of_shape_eq (h₀.trans hT.symm) hw

theorem isShape_iff (hρ : IsUnitaryRep ρ) (T : StdTableau k) :
    IsShape ρ T.shape ↔ IsWeight ρ T.weight :=
  ⟨fun h => hρ.isWeight_of_isShape h rfl, isShape_of_isWeight⟩

/-- A unitary representation on a nonzero finite-dimensional space has a realised shape
(`exists_isWeight`, `exists_tableau`). -/
theorem exists_isShape [FiniteDimensional ℂ E] [Nontrivial E] (hρ : IsUnitaryRep ρ) :
    ∃ μ, IsShape ρ μ := by
  obtain ⟨α, hα⟩ := hρ.exists_isWeight
  obtain ⟨T, rfl⟩ := hρ.exists_tableau hα
  exact ⟨T.shape, isShape_of_isWeight hα⟩

/-! #### Shape spaces -/

/-- `s_a` (`b = a + 1`) maps the weight space of `T` into the shape space of the shape of `T`.

Proof route: by cases on `T.Admissible a b`.  Admissible: `swap_apply_mem_sup_swap`, and both
weight spaces lie in `shapeSpace ρ T.shape` (`weightSpace_le_shapeSpace`, with
`StdTableau.shape_swap` for `s_a T`).  Not admissible: `StdTableau.cell_eq_of_not_admissible`
puts the cell of `b` directly right of or directly below the cell of `a`, so `s_a v = v`
(`swap_apply_of_cell_right`) or `s_a v = −v` (`swap_apply_of_cell_below`, `Submodule.neg_mem`),
and `v ∈ weightSpace ρ T.weight ≤ shapeSpace ρ T.shape`. -/
theorem swap_apply_mem_shapeSpace_of_mem (hρ : IsUnitaryRep ρ) {T : StdTableau k} {v : E}
    (hv : v ∈ weightSpace ρ T.weight) {a b : Fin k} (hab : (b : ℕ) = (a : ℕ) + 1) :
    ρ (Equiv.swap a b) v ∈ shapeSpace ρ T.shape := by
  have hvS : v ∈ shapeSpace ρ T.shape := (weightSpace_le_shapeSpace (T := T) rfl) hv
  by_cases h : T.Admissible a b
  · have hle : weightSpace ρ T.weight ⊔ weightSpace ρ (T.swap a b h).weight ≤
        shapeSpace ρ T.shape :=
      sup_le (weightSpace_le_shapeSpace (T := T) rfl)
        (weightSpace_le_shapeSpace (T := T.swap a b h) (T.shape_swap a b h))
    exact hle (hρ.swap_apply_mem_sup_swap hv h)
  · rcases T.cell_eq_of_not_admissible hab h with hc | hc
    · rw [hρ.swap_apply_of_cell_right hv hab hc]
      exact hvS
    · rw [hρ.swap_apply_of_cell_below hv hab hc]
      exact Submodule.neg_mem _ hvS

/-- The Coxeter generators preserve every shape space. -/
theorem swap_apply_mem_shapeSpace (hρ : IsUnitaryRep ρ) {μ : YoungDiagram} {v : E}
    (hv : v ∈ shapeSpace ρ μ) {a b : Fin k} (hab : (b : ℕ) = (a : ℕ) + 1) :
    ρ (Equiv.swap a b) v ∈ shapeSpace ρ μ := by
  have hle : shapeSpace ρ μ ≤ (shapeSpace ρ μ).comap (ρ (Equiv.swap a b)) := by
    refine shapeSpace_le_iff.mpr fun T hT => ?_
    intro w hw
    rw [Submodule.mem_comap, ← hT]
    exact hρ.swap_apply_mem_shapeSpace_of_mem hw hab
  exact hle hv

/-- **The shape spaces are invariant**: every `ρ σ` maps the shape space of `μ` into itself (the
hypothesis of `Representation.subrepresentation`; with `IsUnitaryRep.adjoint_eq`, the
orthogonal projection onto it is central, `PBTShapeProjections`).

Proof route: `k = 0`: `σ = 1` (`Subsingleton (Equiv.Perm (Fin 0))`).  `k = n + 1`: induction on
`σ` along the Coxeter generators (`perm_induction_sAdj`) with the motive
`shapeSpace ρ μ ≤ (shapeSpace ρ μ).comap (ρ σ)`: `ρ 1 = 1`, and
`ρ (τ * s_i) v = ρ τ (ρ s_i v)` (`map_mul`, `Module.End.mul_apply`) with
`swap_apply_mem_shapeSpace` at `a = i.castSucc`, `b = i.succ`. -/
theorem shapeSpace_le_comap (hρ : IsUnitaryRep ρ) (μ : YoungDiagram)
    (σ : Equiv.Perm (Fin k)) : shapeSpace ρ μ ≤ (shapeSpace ρ μ).comap (ρ σ) := by
  cases k with
  | zero =>
    have hσ : σ = 1 := Equiv.ext fun i => Fin.elim0 i
    intro v hv
    rw [Submodule.mem_comap, hσ, map_one, Module.End.one_apply]
    exact hv
  | succ n =>
    induction σ using perm_induction_sAdj with
    | one =>
      intro v hv
      rw [Submodule.mem_comap, map_one, Module.End.one_apply]
      exact hv
    | mul τ i hτ =>
      intro v hv
      have h1 : ρ (Equiv.swap i.castSucc i.succ) v ∈ shapeSpace ρ μ :=
        hρ.swap_apply_mem_shapeSpace hv (by rw [Fin.val_succ, Fin.val_castSucc])
      have h2 := hτ h1
      rw [Submodule.mem_comap] at h2 ⊢
      rw [map_mul, Module.End.mul_apply]
      exact h2

/-- **Shape spaces of different shapes are orthogonal.**

Proof route: `orthogonalFamily_iff_pairwise`; for `μ ≠ ν`, `Submodule.isOrtho_iSup_left` and
`Submodule.isOrtho_iSup_right` reduce `shapeSpace ρ μ ⟂ shapeSpace ρ ν` to the weight spaces of
tableaux `T`, `T'` with `T.shape = μ`, `T'.shape = ν`; then `T ≠ T'`, and
`orthogonalFamily_weightSpace_tableau.isOrtho` applies. -/
theorem orthogonalFamily_shapeSpace (hρ : IsUnitaryRep ρ) :
    OrthogonalFamily ℂ (fun μ : YoungDiagram => shapeSpace ρ μ)
      fun μ => (shapeSpace ρ μ).subtypeₗᵢ := by
  refine orthogonalFamily_iff_pairwise.mpr fun μ ν hμν => ?_
  show (⨆ (T : StdTableau k) (_ : T.shape = μ), weightSpace ρ T.weight) ⟂
    (⨆ (T : StdTableau k) (_ : T.shape = ν), weightSpace ρ T.weight)
  refine Submodule.isOrtho_iSup_left.mpr fun T => Submodule.isOrtho_iSup_left.mpr fun hT => ?_
  refine Submodule.isOrtho_iSup_right.mpr fun T' =>
    Submodule.isOrtho_iSup_right.mpr fun hT' => ?_
  have hne : T ≠ T' := by
    rintro rfl
    exact hμν (hT.symm.trans hT')
  exact hρ.orthogonalFamily_weightSpace_tableau.isOrtho hne

/-- **The shape spaces span the space** (each weight space of a tableau lies in the shape space
of its shape, `iSup_weightSpace_tableau_eq_top`). -/
theorem iSup_shapeSpace_eq_top [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ) :
    ⨆ μ : YoungDiagram, shapeSpace ρ μ = ⊤ := by
  rw [eq_top_iff, ← hρ.iSup_weightSpace_tableau_eq_top]
  exact iSup_le fun T => le_iSup_of_le T.shape (weightSpace_le_shapeSpace rfl)

/-- **The space is the internal direct sum of the shape spaces.** -/
theorem isInternal_shapeSpace [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ) :
    DirectSum.IsInternal fun μ : YoungDiagram => shapeSpace ρ μ :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨hρ.orthogonalFamily_shapeSpace.independent, hρ.iSup_shapeSpace_eq_top⟩

/-! #### Invariant subspaces -/

variable {W : Submodule ℂ E}

/-- The restriction of a unitary representation to an invariant subspace is unitary
(`Submodule.coe_inner`). -/
theorem subrepresentation (hρ : IsUnitaryRep ρ) (hW : ∀ σ, W ≤ W.comap (ρ σ)) :
    IsUnitaryRep (Representation.subrepresentation ρ W hW) := fun σ x y => by
  rw [Submodule.coe_inner, Submodule.coe_inner]
  exact hρ σ x y

/-- **All tableaux of a shape realised in an invariant subspace occur in it**: if `W` contains a
nonzero vector of weight `T.weight`, it contains a nonzero vector of weight `T'.weight` for every
`T'` of the same shape (`isWeight_of_shape_eq` for `hρ.subrepresentation hW`). -/
theorem inf_weightSpace_ne_bot_of_shape_eq (hρ : IsUnitaryRep ρ)
    (hW : ∀ σ, W ≤ W.comap (ρ σ)) {T T' : StdTableau k} (hs : T.shape = T'.shape)
    (hT : W ⊓ weightSpace ρ T.weight ≠ ⊥) : W ⊓ weightSpace ρ T'.weight ≠ ⊥ := by
  rw [← isWeight_subrepresentation_iff hW] at hT ⊢
  exact (hρ.subrepresentation hW).isWeight_of_shape_eq hs hT

/-- **An invariant subspace is the sum of its Gelfand–Tsetlin parts** `W ⊓ weightSpace ρ T.weight`
(finite dimension).

Proof route: `iSup_weightSpace_tableau_eq_top` for the unitary (`subrepresentation`)
finite-dimensional (`FiniteDimensional.finiteDimensional_submodule`) restriction, mapped by
`W.subtype` (`Submodule.map_iSup`, `map_weightSpace_subrepresentation`,
`Submodule.map_subtype_top`). -/
theorem iSup_inf_weightSpace_tableau [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ)
    (hW : ∀ σ, W ≤ W.comap (ρ σ)) : ⨆ T : StdTableau k, W ⊓ weightSpace ρ T.weight = W := by
  have h := congrArg (Submodule.map W.subtype)
    (hρ.subrepresentation hW).iSup_weightSpace_tableau_eq_top
  rw [Submodule.map_iSup, Submodule.map_subtype_top] at h
  simpa only [map_weightSpace_subrepresentation hW] using h

/-- **An invariant subspace lies in the shape spaces of its realised shapes**: if every shape
realised in `W` (a realised shape of the restriction, `isShape_subrepresentation_iff`) satisfies
`P`, then `W ≤ ⨆_{P μ} shapeSpace ρ μ`.  (`PBTFirstRow`: `W = ker N_{a+1}`,
`P μ := μ.rowLen 0 ≤ a`.)

Proof route: rewrite `W` by `iSup_inf_weightSpace_tableau` and bound each term: either
`W ⊓ weightSpace ρ T.weight = ⊥`, or `T.shape` is realised in `W`
(`isWeight_subrepresentation_iff`, `isShape_of_isWeight`), so `P T.shape`, and
`W ⊓ weightSpace ρ T.weight ≤ weightSpace ρ T.weight ≤ shapeSpace ρ T.shape` (`inf_le_right`,
`weightSpace_le_shapeSpace`, `le_iSup₂_of_le`). -/
theorem le_iSup_shapeSpace [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ)
    (hW : ∀ σ, W ≤ W.comap (ρ σ)) {P : YoungDiagram → Prop}
    (hP : ∀ μ, IsShape (Representation.subrepresentation ρ W hW) μ → P μ) :
    W ≤ ⨆ (μ : YoungDiagram) (_ : P μ), shapeSpace ρ μ := by
  refine (hρ.iSup_inf_weightSpace_tableau hW).symm.le.trans (iSup_le fun T => ?_)
  by_cases hT : W ⊓ weightSpace ρ T.weight = ⊥
  · rw [hT]
    exact bot_le
  · have hPT : P T.shape := hP _ ((isShape_subrepresentation_iff hW).mpr ⟨T, rfl, hT⟩)
    exact inf_le_right.trans ((weightSpace_le_shapeSpace (T := T) rfl).trans
      (le_iSup₂_of_le (f := fun (μ : YoungDiagram) (_ : P μ) => shapeSpace ρ μ) T.shape hPT
        le_rfl))

end IsUnitaryRep

end Unitary

end

end PBT
end Indefinite
