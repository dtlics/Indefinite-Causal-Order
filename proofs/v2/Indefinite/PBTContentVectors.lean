import Indefinite.PBTWeightsLocal
import Indefinite.PBTTableaux

/-!
# PBT track: every Jucys–Murphy weight is a content vector (module `PBTContentVectors`)

* **Plan.** Tier C outline, Part 5.11, row `PBTContentVectors` ("every weight is the
  content vector of a standard tableau"), for the external results X1 (one-sided
  port-based-teleportation spectrum, `PortBound`, used by Lemma 9) and X2 (two-sided,
  `PortBoundTwoSided`, used by the fixed-error track) of Part 6, along the Okounkov–Vershik route.
  It replaces the global half of `LAppOVSpectrum1..3` ("JM spectrum = content vectors") and
  `LAppOVBranching` of the `LAppYoung*` track (lower-bound appendix outline, Part 3 item E1,
  requirements (R1)–(R3), and §5.1).  Imports only `PBTWeightsLocal` and `PBTTableaux`.
* **Paper.** Appendix C (`sections/locations.tex`), subsection "How many Bell pairs can share a
  register?" (`app:port`), bound `eq:portbound`, citing Christandl et al. (CMP 2021,
  Lemmas 3.6–3.7): `h(V†V − I)` is the difference of the transposition sums on all sites and on
  the remaining sites; on each Young diagram such a sum acts by the total content, and branching
  adds one box, so the difference acts by the content of that box.  The same content rule is used
  in Appendix D (`sections/weights.tex`, after `eq:transfer`).  On the Okounkov–Vershik route both
  facts rest on the two theorems of this module: every joint eigenvalue vector (*weight*) of the
  Jucys–Murphy operators of a unitary representation of `S_k` is the content vector of a standard
  tableau, and the last entry of a weight of `S_{k+1}` is the content of a box addable to the
  shape of its first `k` entries.

## Main results

* `StdTableau.weight T : Fin k → ℂ`, the content vector of `T` cast to `ℂ` (the candidate weight
  of the Gelfand–Tsetlin vector of `T`), with `weight_injective`, `weight_zero`,
  `weight_restrict`, `weight_extend_castSucc`, `weight_extend_last`, `weight_extend` (as a
  `Fin.snoc`) and `sum_weight` (the entries sum to the total content of the shape).
* Combinatorial core, for any set `W` of vectors satisfying `PBTWeightsLocal`'s `LocalRules`:
  * `LocalRules.restrict`: the first `k` entries of the vectors of `W` satisfy the local rules;
  * `LocalRules.exists_addable`, `LocalRules.exists_extend_eq` (**branching**): if the first `k`
    entries of `α ∈ W` are the content vector of `T`, the last entry is the content of a cell
    addable to the shape of `T`, and `α` is the content vector of `T` extended by that cell;
  * `LocalRules.exists_weight_eq` (**`Spec ⊆ Cont`**): every `α ∈ W` is the content vector of a
    standard tableau.
* For a unitary representation `ρ` of `S_k` (`hρ : IsUnitaryRep ρ`):
  * **`IsUnitaryRep.exists_tableau`**: every weight is `T.weight` for a standard tableau `T`,
    unique by `existsUnique_tableau`; every other weight space is `0` (`weightSpace_eq_bot`);
  * `orthogonalFamily_weightSpace_tableau`, `iSup_weightSpace_tableau_eq_top`,
    **`isInternal_weightSpace_tableau`**: the space is the orthogonal direct sum of the weight
    spaces of the standard tableaux with `k` boxes (finite dimension for the last two);
  * `transpSumOp_apply_of_mem_tableau` (no unitarity needed): `C_k = Σ_i X_i` acts on the weight
    space of `T` by the total content of the shape of `T` (the content rule).
* Branching for a unitary representation `ρ` of `S_{k+1}`:
  * `IsUnitaryRep.exists_addable`, `IsUnitaryRep.exists_extend_eq` (the representation forms of
    the combinatorial branching);
  * `IsUnitaryRep.exists_addable_of_eigen`: an eigenvalue of the last Jucys–Murphy operator `X_k`
    on the weight space of `T` for the restriction `restrictRep ρ` is the content of a cell
    addable to the shape of `T`;
  * `weightSpace_extend_le_restrictRep` and **`IsUnitaryRep.weightSpace_restrictRep_eq_iSup`**:
    that weight space of the restriction is the sum of the weight spaces of `ρ` of the one-cell
    extensions of `T` (multiplicity-free branching at the level of Gelfand–Tsetlin vectors);
  * `IsUnitaryRep.aeval_jmOp_last_apply_eq_zero`: on that weight space `X_k` is killed by the
    polynomial `∏_c (X − content c)` over the cells `c` addable to the shape of `T`.

## Conventions

* Indices are 0-based as in `PBTGroupAlgebra`: a weight `α : Fin k → ℂ` lists the eigenvalues of
  `jm 0, …, jm (k − 1)` (the paper's `X_1, …, X_k`).  `S_k ⊂ S_{k+1}` is the stabiliser of
  `Fin.last k` (`restrictRep`), so the first `k` entries of `α : Fin (k + 1) → ℂ` are
  `fun i => α i.castSucc`, the form of `IsWeight.restrict` (`PBTPermRep`) and of
  `LocalRules.false_of_obstruction` (`PBTWeightsLocal`).
* `T.weight = fun i => (T.contentVec i : ℂ)` is the complex form of the vectors in
  `PBTTableauxMoves.contentVec_mem_of_shape_eq` (`R = ℂ`), so `IsWeight ρ T.weight` can be fed
  to it directly (with `W = {α | IsWeight ρ α}`), and the admissible swap satisfies
  `(T.swap a b h).weight = T.weight ∘ Equiv.swap a b` by `rfl`.
* Cells are `(row, column)` with `content (i, j) = j − i` (`PBTTableauxA`); the first-row and
  first-column bounds on contents of addable cells are `IsAddable.content_le_rowLen` and
  `IsAddable.neg_colLen_le_content`.

## Consumers

* `PBTContentVectors2` (realised weights are closed under admissible moves; all tableaux of a
  realised shape occur): `StdTableau.weight`, `IsUnitaryRep.exists_tableau`, and
  `hρ.localRules.swap_mem` with `StdTableau.contentVec_mem_of_shape_eq`.
* Later `PBTShapeProjections` (`isInternal_weightSpace_tableau`,
  `orthogonalFamily_weightSpace_tableau`, `transpSumOp_apply_of_mem_tableau`), `PBTInduced`
  (`weightSpace_restrictRep_eq_iSup`, `exists_addable_of_eigen`,
  `aeval_jmOp_last_apply_eq_zero`: the eigenvalues of `X_k` on the vectors of restricted shape
  `α` are contents of cells addable to `α`), `PBTFirstRow` and `PBTTwoSided` (`exists_tableau`
  on invariant subspaces).
-/

namespace Indefinite
namespace PBT

noncomputable section

/-! ### The complex content vector of a standard tableau -/

namespace StdTableau

variable {k : ℕ}

/-- The content vector of `T` cast to `ℂ`: the content of the cell of each entry.  In the
Okounkov–Vershik theory it is the joint eigenvalue (*weight*) of the Jucys–Murphy operators
`X_0, …, X_{k−1}` on the Gelfand–Tsetlin vector of `T`. -/
def weight (T : StdTableau k) : Fin k → ℂ := fun i => (T.contentVec i : ℂ)

theorem weight_apply (T : StdTableau k) (i : Fin k) : T.weight i = (T.contentVec i : ℂ) := rfl

/-- The weight determines the tableau (`contentVec_injective`). -/
theorem weight_injective : Function.Injective (weight : StdTableau k → Fin k → ℂ) := by
  intro T T' h
  apply contentVec_injective
  funext i
  have h' := congrFun h i
  rw [weight_apply, weight_apply, Int.cast_inj] at h'
  exact h'

theorem weight_inj {T T' : StdTableau k} : T.weight = T'.weight ↔ T = T' :=
  weight_injective.eq_iff

/-- The first entry of a weight is `0` (`X_0 = 0`). -/
@[simp] theorem weight_zero (T : StdTableau (k + 1)) : T.weight 0 = 0 := by
  rw [weight_apply, contentVec_zero, Int.cast_zero]

@[simp] theorem weight_restrict (T : StdTableau (k + 1)) (i : Fin k) :
    T.restrict.weight i = T.weight i.castSucc := rfl

@[simp] theorem weight_extend_castSucc (T : StdTableau k) (c : ℕ × ℕ) (hc : IsAddable T.shape c)
    (i : Fin k) : (T.extend c hc).weight i.castSucc = T.weight i := by
  rw [weight_apply, weight_apply, contentVec_extend_castSucc]

@[simp] theorem weight_extend_last (T : StdTableau k) (c : ℕ × ℕ) (hc : IsAddable T.shape c) :
    (T.extend c hc).weight (Fin.last k) = (content c : ℂ) := by
  rw [weight_apply, contentVec_extend_last]

/-- The weight of a one-cell extension: the weight of `T` followed by the content of the cell. -/
theorem weight_extend (T : StdTableau k) (c : ℕ × ℕ) (hc : IsAddable T.shape c) :
    (T.extend c hc).weight = Fin.snoc (α := fun _ => ℂ) T.weight (content c : ℂ) := by
  funext i
  cases i using Fin.lastCases with
  | last => rw [weight_extend_last, Fin.snoc_last]
  | cast i => rw [weight_extend_castSucc, Fin.snoc_castSucc]

/-- The entries of the weight of `T` sum to the total content of its shape (`sum_contentVec`). -/
theorem sum_weight (T : StdTableau k) : ∑ i, T.weight i = (totalContent T.shape : ℂ) := by
  show ∑ i, (T.contentVec i : ℂ) = (totalContent T.shape : ℂ)
  rw [← sum_contentVec, Int.cast_sum]

end StdTableau

/-! ### The combinatorial core: vectors satisfying the local rules are content vectors -/

namespace LocalRules

variable {k : ℕ}

/-- **Restriction.**  If a set `W` of vectors `Fin (k + 1) → ℂ` satisfies the local rules, so
does the set of their first `k` entries (`fun i => α i.castSucc`; for the weights of a
representation these are weights of `restrictRep`, `IsWeight.restrict`).  Each rule for the
positions `a, b, c : Fin k` is the rule of `W` at `a.castSucc, b.castSucc, c.castSucc` (the
values of `castSucc` are those of its argument); for `swap_mem` the witness is
`α ∘ Equiv.swap a.castSucc b.castSucc ∈ W`, whose first `k` entries are those of `α` swapped
(`(Fin.castSucc_injective k).swap_apply`). -/
theorem restrict {W : Set (Fin (k + 1) → ℂ)} (hW : LocalRules W) :
    LocalRules ((fun α : Fin (k + 1) → ℂ => fun i : Fin k => α i.castSucc) '' W) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨α, hα, rfl⟩ i hi
    exact hW.apply_zero α hα i.castSucc hi
  · rintro _ ⟨α, hα, rfl⟩ a b hab
    exact hW.adj_ne α hα a.castSucc b.castSucc hab
  · rintro _ ⟨α, hα, rfl⟩ a b hab h₁ h₂
    refine ⟨α ∘ Equiv.swap a.castSucc b.castSucc,
      hW.swap_mem α hα a.castSucc b.castSucc hab h₁ h₂, funext fun i => ?_⟩
    show α (Equiv.swap a.castSucc b.castSucc i.castSucc) = α (Equiv.swap a b i).castSucc
    rw [(Fin.castSucc_injective k).swap_apply]
  · rintro _ ⟨α, hα, rfl⟩ a b c hab hbc hca
    exact hW.no_braid α hα a.castSucc b.castSucc c.castSucc hab hbc hca

/-- **Branching** (combinatorial form).  Let `W` satisfy the local rules and let the first `k`
entries of `α ∈ W` be the content vector of the standard tableau `T`.  Then the last entry of
`α` is the content of a cell addable to the shape of `T`: otherwise
`StdTableau.obstruction_of_not_addable` produces one of the patterns that
`false_of_obstruction` excludes. -/
theorem exists_addable {W : Set (Fin (k + 1) → ℂ)} (hW : LocalRules W) {α : Fin (k + 1) → ℂ}
    (hα : α ∈ W) {T : StdTableau k} (hT : ∀ i, α i.castSucc = T.weight i) :
    ∃ c, IsAddable T.shape c ∧ α (Fin.last k) = (content c : ℂ) := by
  by_contra h
  exact hW.false_of_obstruction hα hT rfl
    (StdTableau.obstruction_of_not_addable T (α (Fin.last k)) fun c hc he => h ⟨c, hc, he.symm⟩)

/-- Branching, as an extension: `α` is the content vector of `T` extended by an addable cell. -/
theorem exists_extend_eq {W : Set (Fin (k + 1) → ℂ)} (hW : LocalRules W)
    {α : Fin (k + 1) → ℂ} (hα : α ∈ W) {T : StdTableau k}
    (hT : ∀ i, α i.castSucc = T.weight i) :
    ∃ (c : ℕ × ℕ) (hc : IsAddable T.shape c), (T.extend c hc).weight = α := by
  obtain ⟨c, hc, he⟩ := hW.exists_addable hα hT
  refine ⟨c, hc, funext fun i => ?_⟩
  cases i using Fin.lastCases with
  | last => rw [StdTableau.weight_extend_last, he]
  | cast i => rw [StdTableau.weight_extend_castSucc, hT]

/-- **Every vector satisfying the local rules is a content vector** (the combinatorial core of
the Okounkov–Vershik theorem `Spec ⊆ Cont`).  Induction on `k`: the first `k` entries satisfy
the local rules (`restrict`), so they are the content vector of a tableau `T`, and
`exists_extend_eq` extends `T` by one cell.  (`k = 0`: the empty tableau.) -/
theorem exists_weight_eq {W : Set (Fin k → ℂ)} (hW : LocalRules W) {α : Fin k → ℂ}
    (hα : α ∈ W) : ∃ T : StdTableau k, T.weight = α := by
  induction k with
  | zero => exact ⟨StdTableau.empty, funext fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨T, hT⟩ := ih hW.restrict ⟨α, hα, rfl⟩
    obtain ⟨c, hc, he⟩ := hW.exists_extend_eq hα fun i => (congrFun hT i).symm
    exact ⟨T.extend c hc, he⟩

end LocalRules

/-! ### Statements without unitarity -/

section General

variable {k : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- **The content rule** on a Gelfand–Tsetlin vector: the transposition sum `C_k = Σ_i X_i`
acts on the weight space of the content vector of `T` by the total content of the shape of `T`
(`transpSumOp_apply_of_mem`, `StdTableau.sum_weight`). -/
theorem transpSumOp_apply_of_mem_tableau {ρ : Representation ℂ (Equiv.Perm (Fin k)) E}
    {T : StdTableau k} {v : E} (hv : v ∈ weightSpace ρ T.weight) :
    transpSumOp ρ v = (totalContent T.shape : ℂ) • v := by
  rw [transpSumOp_apply_of_mem hv, StdTableau.sum_weight]

/-- If the content vector of `U` is a weight of `ρ`, the content vector of `U.restrict` is a
weight of the restriction (`IsWeight.restrict`, read with `weight_restrict`). -/
theorem IsWeight.restrict_tableau {ρ : Representation ℂ (Equiv.Perm (Fin (k + 1))) E}
    {U : StdTableau (k + 1)} (hU : IsWeight ρ U.weight) :
    IsWeight (restrictRep ρ) U.restrict.weight :=
  hU.restrict

/-- The weight space of a one-cell extension of `T` lies in the weight space of `T` for the
restriction (`X_i` of `restrictRep ρ` is `X_{i.castSucc}` of `ρ`, `jmOp_restrictRep`). -/
theorem weightSpace_extend_le_restrictRep (ρ : Representation ℂ (Equiv.Perm (Fin (k + 1))) E)
    (T : StdTableau k) (c : ℕ × ℕ) (hc : IsAddable T.shape c) :
    weightSpace ρ (T.extend c hc).weight ≤ weightSpace (restrictRep ρ) T.weight := by
  intro v hv
  rw [mem_weightSpace_iff] at hv ⊢
  intro i
  rw [jmOp_restrictRep, hv i.castSucc, StdTableau.weight_extend_castSucc]

end General

/-! ### Unitary representations: the weights are the content vectors -/

section Unitary

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace IsUnitaryRep

section Spectrum

variable {ρ : Representation ℂ (Equiv.Perm (Fin k)) E}

/-- **Every Jucys–Murphy weight of a unitary representation of `S_k` is the content vector of a
standard tableau** (Okounkov–Vershik; the weights satisfy the local rules,
`IsUnitaryRep.localRules`, and `LocalRules.exists_weight_eq`).  No finite dimension is needed. -/
theorem exists_tableau (hρ : IsUnitaryRep ρ) {α : Fin k → ℂ} (hα : IsWeight ρ α) :
    ∃ T : StdTableau k, T.weight = α :=
  hρ.localRules.exists_weight_eq hα

/-- The tableau of a weight is unique (`StdTableau.weight_injective`). -/
theorem existsUnique_tableau (hρ : IsUnitaryRep ρ) {α : Fin k → ℂ} (hα : IsWeight ρ α) :
    ∃! T : StdTableau k, T.weight = α := by
  obtain ⟨T, hT⟩ := hρ.exists_tableau hα
  exact ⟨T, hT, fun T' hT' => StdTableau.weight_injective (hT'.trans hT.symm)⟩

/-- A vector that is not the content vector of a standard tableau has weight space `0`. -/
theorem weightSpace_eq_bot (hρ : IsUnitaryRep ρ) {α : Fin k → ℂ}
    (hα : ∀ T : StdTableau k, T.weight ≠ α) : weightSpace ρ α = ⊥ := by
  by_contra h
  obtain ⟨T, hT⟩ := hρ.exists_tableau h
  exact hα T hT

/-- The weight spaces of the standard tableaux are mutually orthogonal
(`orthogonalFamily_weightSpace` along the injective `StdTableau.weight`). -/
theorem orthogonalFamily_weightSpace_tableau (hρ : IsUnitaryRep ρ) :
    OrthogonalFamily ℂ (fun T : StdTableau k => weightSpace ρ T.weight)
      fun T => (weightSpace ρ T.weight).subtypeₗᵢ :=
  hρ.orthogonalFamily_weightSpace.comp StdTableau.weight_injective

/-- **The weight spaces of the standard tableaux span the space** (`iSup_weightSpace_eq_top`;
the other weight spaces vanish, `weightSpace_eq_bot`). -/
theorem iSup_weightSpace_tableau_eq_top [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ) :
    ⨆ T : StdTableau k, weightSpace ρ T.weight = ⊤ := by
  rw [eq_top_iff, ← hρ.iSup_weightSpace_eq_top]
  refine iSup_le fun α => ?_
  by_cases h : ∃ T : StdTableau k, T.weight = α
  · obtain ⟨T, rfl⟩ := h
    exact le_iSup (fun T : StdTableau k => weightSpace ρ T.weight) T
  · rw [hρ.weightSpace_eq_bot fun T hT => h ⟨T, hT⟩]
    exact bot_le

/-- **The space is the internal direct sum of the weight spaces of the standard tableaux with
`k` boxes** (independence from orthogonality, `OrthogonalFamily.independent`). -/
theorem isInternal_weightSpace_tableau [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ) :
    DirectSum.IsInternal (fun T : StdTableau k => weightSpace ρ T.weight) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨hρ.orthogonalFamily_weightSpace_tableau.independent, hρ.iSup_weightSpace_tableau_eq_top⟩

end Spectrum

/-! ### Branching from `S_{k+1}` to `S_k` -/

section Branching

variable {ρ : Representation ℂ (Equiv.Perm (Fin (k + 1))) E}

/-- **Branching adds one box.**  If the first `k` entries of a weight `α` of a unitary
representation of `S_{k+1}` are the content vector of `T`, the last entry (the eigenvalue of the
last Jucys–Murphy operator `X_k`) is the content of a cell addable to the shape of `T`. -/
theorem exists_addable (hρ : IsUnitaryRep ρ) {α : Fin (k + 1) → ℂ} (hα : IsWeight ρ α)
    {T : StdTableau k} (hT : ∀ i, α i.castSucc = T.weight i) :
    ∃ c, IsAddable T.shape c ∧ α (Fin.last k) = (content c : ℂ) :=
  hρ.localRules.exists_addable hα hT

/-- Branching, as an extension: the weight `α` is the content vector of `T` extended by a cell
addable to the shape of `T`. -/
theorem exists_extend_eq (hρ : IsUnitaryRep ρ) {α : Fin (k + 1) → ℂ} (hα : IsWeight ρ α)
    {T : StdTableau k} (hT : ∀ i, α i.castSucc = T.weight i) :
    ∃ (c : ℕ × ℕ) (hc : IsAddable T.shape c), (T.extend c hc).weight = α :=
  hρ.localRules.exists_extend_eq hα hT

/-- **The eigenvalues of `X_k` on a restricted weight space are contents of addable cells.**  If
`v ≠ 0` lies in the weight space of `T` for the restriction `restrictRep ρ` (so `X_0, …, X_{k−1}`
act on `v` by the content vector of `T`) and is an eigenvector of the last Jucys–Murphy operator
`X_k` with eigenvalue `a`, then `v` is a weight vector of `Fin.snoc T.weight a`, and `a` is the
content of a cell addable to the shape of `T` (`exists_addable`). -/
theorem exists_addable_of_eigen (hρ : IsUnitaryRep ρ) {T : StdTableau k} {v : E}
    (hv : v ∈ weightSpace (restrictRep ρ) T.weight) (hv0 : v ≠ 0) {a : ℂ}
    (ha : jmOp ρ (Fin.last k) v = a • v) : ∃ c, IsAddable T.shape c ∧ a = (content c : ℂ) := by
  have hmem : v ∈ weightSpace ρ (Fin.snoc (α := fun _ => ℂ) T.weight a) := by
    rw [mem_weightSpace_iff]
    intro i
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact ha
    | cast i =>
      rw [Fin.snoc_castSucc, ← jmOp_restrictRep]
      exact jmOp_apply_of_mem hv i
  obtain ⟨c, hc, he⟩ := hρ.exists_addable (isWeight_iff.mpr ⟨v, hmem, hv0⟩) (T := T)
    fun i => by rw [Fin.snoc_castSucc]
  rw [Fin.snoc_last] at he
  exact ⟨c, hc, he⟩

/-- **Multiplicity-free branching of Gelfand–Tsetlin vectors.**  For a unitary representation of
`S_{k+1}` on a finite-dimensional space, the vectors on which `X_0, …, X_{k−1}` act by the content
vector of `T` (the weight space of `T` for `restrictRep ρ`) are exactly the sums of weight vectors
of `ρ` for the one-cell extensions `T.extend c hc` of `T`; in particular `X_k` acts on them with
eigenvalues the contents of the cells addable to the shape of `T`.

Proof route: `≥` is `weightSpace_extend_le_restrictRep`.  For `≤`, let `U` be the right side
(`U ≤ weightSpace (restrictRep ρ) T.weight`, `HasOrthogonalProjection` by finite dimension) and
`w` the component of `v` in `Uᗮ` (`Submodule.sup_orthogonal_inf_of_completeSpace`); `w` lies in
the weight space of `T` for the restriction, so it is orthogonal to `weightSpace ρ β` for every
`β`: if `(fun i => β i.castSucc) ≠ T.weight`, by `inner_eq_zero_of_ne` for `hρ.restrict` and
`weightSpace_le_restrictRep`; otherwise either `weightSpace ρ β = ⊥` or `β` is a weight, hence
`β = (T.extend c hc).weight` (`exists_extend_eq`) and `weightSpace ρ β ≤ U`.  So `w` is orthogonal
to `⨆ β, weightSpace ρ β = ⊤` (`iSup_weightSpace_eq_top`), and `w = 0`. -/
theorem weightSpace_restrictRep_eq_iSup [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ)
    (T : StdTableau k) :
    weightSpace (restrictRep ρ) T.weight =
      ⨆ (c : ℕ × ℕ) (hc : IsAddable T.shape c), weightSpace ρ (T.extend c hc).weight := by
  set U := ⨆ (c : ℕ × ℕ) (hc : IsAddable T.shape c), weightSpace ρ (T.extend c hc).weight
  have hUV : U ≤ weightSpace (restrictRep ρ) T.weight :=
    iSup₂_le fun c hc => weightSpace_extend_le_restrictRep ρ T c hc
  -- a vector of the restricted weight space orthogonal to `U` is orthogonal to everything
  have key : Uᗮ ⊓ weightSpace (restrictRep ρ) T.weight = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_inf] at hw
    obtain ⟨hwU, hwV⟩ := hw
    rw [Submodule.mem_bot]
    have hle : ∀ β : Fin (k + 1) → ℂ,
        weightSpace ρ β ≤ (Submodule.span ℂ ({w} : Set E))ᗮ := by
      intro β u hu
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      by_cases hβ : (fun i => β i.castSucc) = T.weight
      · by_cases hu0 : u = 0
        · rw [hu0, inner_zero_right]
        · obtain ⟨c, hc, he⟩ := hρ.exists_extend_eq (isWeight_iff.mpr ⟨u, hu, hu0⟩)
            (T := T) fun i => congrFun hβ i
          have huU : u ∈ U := by
            rw [← he] at hu
            exact Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hc hu)
          exact Submodule.inner_left_of_mem_orthogonal huU hwU
      · exact hρ.restrict.inner_eq_zero_of_ne hwV (weightSpace_le_restrictRep ρ β hu)
          (Ne.symm hβ)
    have htop : (⊤ : Submodule ℂ E) ≤ (Submodule.span ℂ ({w} : Set E))ᗮ := by
      rw [← hρ.iSup_weightSpace_eq_top]
      exact iSup_le hle
    exact inner_self_eq_zero.mp
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (htop Submodule.mem_top))
  calc weightSpace (restrictRep ρ) T.weight
      = U ⊔ Uᗮ ⊓ weightSpace (restrictRep ρ) T.weight :=
        (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hUV).symm
    _ = U := by rw [key, sup_bot_eq]

/-- **`X_k` on a restricted weight space is killed by `∏_c (X − content c)`**, the product over
the cells `c` addable to the shape of `T` (the operator form of "branching adds one box", for the
right multiplication by `X_k` on the induced module of `PBTInduced`: the cyclic vectors `1 ⊗ v`
of the induced module lie in such restricted weight spaces).

Proof route: by `weightSpace_restrictRep_eq_iSup`, `v` is a finite sum of vectors
`v_c ∈ weightSpace ρ (T.extend c hc).weight` (`Submodule.iSup_induction`); on `v_c` the operator
`X_k` acts by `content c` (`jmOp_apply_of_mem`, `StdTableau.weight_extend_last`), so the
polynomial acts by its value at `content c` (`Module.End.aeval_apply_of_hasEigenvector` for
`v_c ≠ 0`), which is `0` (`Polynomial.eval_prod`, `Finset.prod_eq_zero` at
`c ∈ addableCells T.shape`, `mem_addableCells`). -/
theorem aeval_jmOp_last_apply_eq_zero [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ)
    (T : StdTableau k) {v : E} (hv : v ∈ weightSpace (restrictRep ρ) T.weight) :
    Polynomial.aeval (jmOp ρ (Fin.last k))
        (∏ c ∈ addableCells T.shape, (Polynomial.X - Polynomial.C (content c : ℂ))) v = 0 := by
  rw [hρ.weightSpace_restrictRep_eq_iSup T] at hv
  have hle : (⨆ (c : ℕ × ℕ) (hc : IsAddable T.shape c), weightSpace ρ (T.extend c hc).weight) ≤
      LinearMap.ker (Polynomial.aeval (jmOp ρ (Fin.last k))
        (∏ c ∈ addableCells T.shape, (Polynomial.X - Polynomial.C (content c : ℂ)))) := by
    refine iSup₂_le fun c hc => ?_
    intro u hu
    rw [LinearMap.mem_ker]
    by_cases hu0 : u = 0
    · rw [hu0, map_zero]
    · have hXu : u ∈ Module.End.eigenspace (jmOp ρ (Fin.last k)) (content c : ℂ) := by
        rw [Module.End.mem_eigenspace_iff, jmOp_apply_of_mem hu, StdTableau.weight_extend_last]
      have h0 : ∏ j ∈ addableCells T.shape,
          Polynomial.eval (content c : ℂ) (Polynomial.X - Polynomial.C (content j : ℂ)) = 0 :=
        Finset.prod_eq_zero (mem_addableCells.mpr hc) (by simp)
      rw [Module.End.aeval_apply_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨hXu, hu0⟩), Polynomial.eval_prod, h0, zero_smul]
  exact LinearMap.mem_ker.mp (hle hv)

end Branching

end IsUnitaryRep

end Unitary

end

end PBT
end Indefinite
