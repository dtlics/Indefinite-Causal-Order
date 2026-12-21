import Indefinite.PBTInducedA

/-!
# PBT track: the induced module, right multiplication by `X_k`, and its eigenvalues (module `PBTInduced`)

The module has two files: `PBTInducedA` (the generic spectral bounds, hole decompositions and the
operator `T`) and this file (sectors of prescribed shapes, the branching rule for `T`, and the
spectral bounds on sectors).  Consumers import only `Indefinite.PBTInduced`.

* **Plan.** Tier C outline, Part 5.11, row `PBTInduced` ("induced module from `S_{k−1}`;
  right multiplication by `X_k` is well defined; its eigenvalues on shape `α` are the contents of
  boxes addable to `α`"), for the external results X1 (one-sided port-based-teleportation
  spectrum `V†V ⪯ (1 + a/h) I`, `PortBound`, used by Lemma 9) and X2 (two-sided,
  `‖V†V − I‖ ≤ max(a,a')/h`, `PortBoundTwoSided`, used by the fixed-error track) of Part 6, along
  the Okounkov–Vershik route: "`h(V†V − I)` is right multiplication by `X_k` on the induced module;
  its eigenvalues are contents of addable boxes, which are `≤ α₁ ≤ a`".  It replaces the
  representation-theoretic half of `LAppOneHole` of the `LAppYoung*` track
  (lower-bound appendix outline, Part 3 item E1 and §5.1): requirement (R3), multiplicity-free
  branching by one box, in operator form, and the induced-module side of (R5), the one-hole
  space as a subrepresentation.  No Part 4 resolution concerns this module.  Imports only
  `PBTShapeProjections` (through `PBTInducedA`).
* **Paper.** Appendix C (`sections/locations.tex`), subsection "How many Bell pairs can share a
  register?" (`app:port`), bound `eq:portbound`, citing Christandl et al. (CMP 2021,
  Lemmas 3.6–3.7): on "sectors where the remaining sites have Young diagrams of first row at most
  `a` and first column at most `a'`", `‖V‖² ≤ 1 + a/h` and `‖V†V − I‖ ≤ max(a,a')/h`, because
  `h(V†V − I)` "sums the transpositions that move the missing position", the difference of the
  transposition sums on all sites and on the remaining sites; "on each Young diagram the sum acts
  by the total content"; "branching adds just one box, so the difference acts by the content of
  that box", which is at most the first row `α₁ ≤ a` (and at least minus the first column).

## Main results

For a representation `ρ` of `S_{k+1}` on a complex inner product space `E` with a hole
decomposition `P` (`hP : IsHoleDecomp ρ P`, part A: `E` is the module induced from
`restrictRep ρ` on `range (P (Fin.last k))`) and the operator `T = holeOp ρ P` (part A: the right
multiplication by `X_k`, `commute_holeOp`, `holeOp_mul_proj_last`, `eq_holeOp_of_commute`,
`holeOp_eq_sum`, `isSymmetric_holeOp`):

* `holeShapeSector ρ P Q` (**the sector of the shapes satisfying `Q`**): the vectors whose
  hole components, carried to the last hole, lie in the shape spaces of `restrictRep ρ` of the
  diagrams `α` with `Q α` ("the remaining sites have Young diagrams satisfying `Q`");
  `mem_holeShapeSector_iff`, `holeShapeSector_mono`, `holeShapeSector_inf` (two-sided sectors);
  invariant under `P i`, `ρ π` and `T` (`IsHoleDecomp.proj_apply_mem_holeShapeSector`,
  `IsHoleDecomp.rep_apply_mem_holeShapeSector`, `IsHoleDecomp.holeOp_apply_mem_holeShapeSector`).
  The shape-`α` part is `holeShapeSector ρ P (· = α)`.
* **Branching for `T`** (its eigenvalues on shape `α` are contents of boxes addable to `α`):
  `IsHoleDecomp.aeval_holeOp_apply_eq_zero` (on the sector of `Q`, `T` is killed by
  `∏_{m ∈ s} (X − m)` whenever `s` contains the contents of the boxes addable to the shapes with
  `Q`), `IsHoleDecomp.aeval_holeOp_apply_eq_zero_of_shape` (on shape `α`, by
  `∏_{c addable to α} (X − content c)`) and the eigenvalue form
  `IsHoleDecomp.exists_addable_of_holeOp_apply_eq_smul`.
* **Spectral bounds on sectors** (unitary `ρ`, finite dimension):
  * generic: `IsHoleDecomp.re_inner_holeOp_le_of_content_le`,
    `IsHoleDecomp.le_re_inner_holeOp_of_le_content`,
    `IsHoleDecomp.norm_holeOp_apply_le_of_abs_content_le`;
  * **X1**: `IsHoleDecomp.re_inner_holeOp_le` — first row `≤ a` gives `re ⟪v, T v⟫ ≤ a ‖v‖²`
    (`IsAddable.content_le_rowLen`);
  * the column version `IsHoleDecomp.neg_le_re_inner_holeOp` — first column `≤ a'` gives
    `−a' ‖v‖² ≤ re ⟪v, T v⟫` (`IsAddable.neg_colLen_le_content`);
  * **X2**: `IsHoleDecomp.norm_holeOp_apply_le` — both give `‖T v‖ ≤ max(a,a') ‖v‖`.
* Generic: `apply_mem_iSup_shapeSpace_of_intertwines` (an intertwining map preserves the sectors
  `⨆_{Q μ} shapeSpace ρ μ`).

## Conventions

* As in part A: 0-based indices, `S_k ⊂ S_{k+1}` the stabiliser of `Fin.last k`, the plan's `X_k`
  is `jmOp ρ (Fin.last k)`, the hole at `i` is carried to the last position by
  `Equiv.swap i (Fin.last k)`, real parts are `RCLike.re`.
* Sectors of prescribed shapes are written as in `PBTShapeProjections` and `PBTFirstRow`:
  `⨆ (α : YoungDiagram) (_ : Q α), shapeSpace (restrictRep ρ) α`, with `Q α := α.rowLen 0 ≤ a`
  for the first rows, `Q α := α.colLen 0 ≤ a'` for the first columns, and their conjunction.
* The hypotheses on contents quantify only over the diagrams with `k` cells (`α.card = k`): the
  shape spaces of the other diagrams are `0` (`shapeSpace_eq_bot_of_card_ne`).
* Edge cases: `k = 0` (one hole, no remaining site) gives `T = 0`, and the only shape `⊥` has the
  addable box `(0, 0)` of content `0`; a sector without realisable shapes is `0`.  No hypothesis
  on `k`, `a`, `a'` is needed.

## Consumers

* `PBTOneHole` ("one-hole space ≅ induced module; `h(V†V − I) = T`"): on the one-hole space
  `⊕_i (ℂ^h)^{⊗([k+1] ∖ {i})}` it defines the unitary representation of `S_{k+1}` permuting the
  `k + 1` partner sites (the hole included) and the coordinate projections onto the hole
  components, proves `IsHoleDecomp`, and identifies `h(V†V − I)` with `holeOp ρ P`, blockwise
  (`IsHoleDecomp.holeOp_eq_sum`: `h V_i† V_j = P_i ρ (i j) P_j` for `i ≠ j`) or through
  `IsHoleDecomp.eq_holeOp_of_commute`.
* `PBTPortBound` (`contentBound : ContentBound`): a one-hole vector whose components lie in
  `ker N_{a+1}` of their remaining sites has transported components (hole at the last position,
  remaining sites `0, …, k − 1`) in `symSector (restrictRep ρ) false a` (`PBTFirstRow`), which
  lies in the first-row sector `⨆_{α₁ ≤ a} shapeSpace (restrictRep ρ) α`
  (`IsUnitaryRep.symSector_le_iSup_shapeSpace_rowLen` for `hρ.restrict`; for tensor sites
  `tensor_sector_le_iSup_shapeSpace_rowLen` or `tensor_sector_castSucc_le_iSup_shapeSpace_rowLen`,
  moved into `E` by `apply_mem_iSup_shapeSpace_of_intertwines` along the inclusion of the last
  hole component).  So the vector lies in `holeShapeSector ρ P (fun α => α.rowLen 0 ≤ a)`
  (`mem_holeShapeSector_iff`), and `IsHoleDecomp.re_inner_holeOp_le` gives
  `‖V ψ‖² = ‖ψ‖² + re ⟪ψ, T ψ⟫ / h ≤ (1 + a/h) ‖ψ‖²`.
* `PBTTwoSided` (`portBoundTwoSided`): the two-sided sectors (`holeShapeSector_inf`;
  `symSector_inf_le_iSup_shapeSpace`, `tensor_sector_castSucc_inf_le_iSup_shapeSpace` of
  `PBTFirstRow`), `IsHoleDecomp.norm_holeOp_apply_le` (or `IsHoleDecomp.neg_le_re_inner_holeOp`
  with `re_inner_holeOp_le`), and the invariance `IsHoleDecomp.holeOp_apply_mem_holeShapeSector`
  for operator norms on the sector.

The converse of the branching statement (every content of a box addable to `α` occurs as an
eigenvalue of `T` on a nonzero sector of shape `α`) is true but neither stated nor needed.
-/

namespace Indefinite
namespace PBT

open scoped InnerProductSpace

noncomputable section

/-! ### Intertwining maps preserve the sectors of prescribed shapes -/

section Intertwining

variable {k : ℕ} {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {ρ : Representation ℂ (Equiv.Perm (Fin k)) E} {ρ' : Representation ℂ (Equiv.Perm (Fin k)) F}
  {f : E →ₗ[ℂ] F}

/-- An intertwining map sends the sector of the shapes satisfying `Q` into the corresponding
sector (`apply_mem_shapeSpace_of_intertwines` on each shape space).  No unitarity is needed. -/
theorem apply_mem_iSup_shapeSpace_of_intertwines (hf : ∀ σ v, f (ρ σ v) = ρ' σ (f v))
    {Q : YoungDiagram → Prop} {v : E}
    (hv : v ∈ ⨆ (μ : YoungDiagram) (_ : Q μ), shapeSpace ρ μ) :
    f v ∈ ⨆ (μ : YoungDiagram) (_ : Q μ), shapeSpace ρ' μ := by
  have hle : (⨆ (μ : YoungDiagram) (_ : Q μ), shapeSpace ρ μ) ≤
      (⨆ (μ : YoungDiagram) (_ : Q μ), shapeSpace ρ' μ).comap f :=
    iSup₂_le fun μ hμ w hw =>
      (le_iSup₂_of_le μ hμ le_rfl :
        shapeSpace ρ' μ ≤ ⨆ (ν : YoungDiagram) (_ : Q ν), shapeSpace ρ' ν)
        (apply_mem_shapeSpace_of_intertwines hf hw)
  exact hle hv

end Intertwining

/-! ### Sectors of prescribed shapes in the induced module -/

section HoleSector

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **The sector of the shapes satisfying `Q`** in a module with hole projections `P`: the vectors
`v` such that for every hole position `i`, the component `P i v`, carried to the last hole by the
transposition `(i, last)`, lies in the shape spaces of the restriction `restrictRep ρ` (the
permutations of the remaining sites) of the diagrams `α` with `Q α` — "the remaining sites have
Young diagrams satisfying `Q`".  For `Q α := α.rowLen 0 ≤ a` these are the paper's sectors "of
first row at most `a`"; `holeShapeSector ρ P (· = α)` is the part of shape `α`, the induced module
of the `α`-isotypic part of the inducing representation. -/
def holeShapeSector (ρ : Representation ℂ (Equiv.Perm (Fin (k + 1))) E)
    (P : Fin (k + 1) → Module.End ℂ E) (Q : YoungDiagram → Prop) : Submodule ℂ E :=
  ⨅ i : Fin (k + 1), (⨆ (α : YoungDiagram) (_ : Q α), shapeSpace (restrictRep ρ) α).comap
    (ρ (Equiv.swap i (Fin.last k)) * P i)

variable {ρ : Representation ℂ (Equiv.Perm (Fin (k + 1))) E} {P : Fin (k + 1) → Module.End ℂ E}

theorem mem_holeShapeSector_iff {Q : YoungDiagram → Prop} {v : E} :
    v ∈ holeShapeSector ρ P Q ↔ ∀ i : Fin (k + 1),
      ρ (Equiv.swap i (Fin.last k)) (P i v) ∈
        ⨆ (α : YoungDiagram) (_ : Q α), shapeSpace (restrictRep ρ) α := by
  simp only [holeShapeSector, Submodule.mem_iInf, Submodule.mem_comap, Module.End.mul_apply]

theorem holeShapeSector_mono {Q Q' : YoungDiagram → Prop} (h : ∀ α, Q α → Q' α) :
    holeShapeSector ρ P Q ≤ holeShapeSector ρ P Q' := by
  have hle : (⨆ (α : YoungDiagram) (_ : Q α), shapeSpace (restrictRep ρ) α) ≤
      ⨆ (α : YoungDiagram) (_ : Q' α), shapeSpace (restrictRep ρ) α :=
    iSup₂_le fun α hα => le_iSup₂_of_le α (h α hα) le_rfl
  intro v hv
  rw [mem_holeShapeSector_iff] at hv ⊢
  exact fun i => hle (hv i)

/-- **Two-sided sectors**: the sector of `Q` meets the sector of `Q'` in the sector of `Q ∧ Q'`
(first row `≤ a` and first column `≤ a'`; `IsUnitaryRep.iSup_shapeSpace_inf` for the unitary
restriction). -/
theorem holeShapeSector_inf [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ)
    (Q Q' : YoungDiagram → Prop) :
    holeShapeSector ρ P Q ⊓ holeShapeSector ρ P Q' =
      holeShapeSector ρ P (fun α => Q α ∧ Q' α) := by
  ext v
  rw [Submodule.mem_inf, mem_holeShapeSector_iff, mem_holeShapeSector_iff,
    mem_holeShapeSector_iff, ← forall_and]
  refine forall_congr' fun i => ?_
  rw [← Submodule.mem_inf, hρ.restrict.iSup_shapeSpace_inf Q Q']

namespace IsHoleDecomp

/-- The hole projections preserve every sector. -/
theorem proj_apply_mem_holeShapeSector (hP : IsHoleDecomp ρ P) {Q : YoungDiagram → Prop}
    (i : Fin (k + 1)) {v : E} (hv : v ∈ holeShapeSector ρ P Q) :
    P i v ∈ holeShapeSector ρ P Q := by
  rw [mem_holeShapeSector_iff] at hv ⊢
  intro j
  by_cases h : j = i
  · rw [h, hP.proj_apply_proj_apply]
    exact hv i
  · rw [hP.proj_apply_proj_apply_of_ne h, map_zero]
    exact Submodule.zero_mem _

/-- **The sectors are subrepresentations**: every `ρ π` preserves them.

Proof route: `mem_holeShapeSector_iff`.  Fix `j` and put `i = π⁻¹ j`, `g_l = swap l last`.  Then
`P_j (ρ π v) = ρ π (P_i v)` (`rep_proj_apply`, `Equiv.Perm.apply_inv_self`) and
`ρ g_j (ρ π (P_i v)) = ρ (g_j π g_i) (ρ g_i (P_i v))` (`g_i g_i = 1`, `Equiv.swap_mul_self`,
`map_mul`).  The permutation `g_j π g_i` fixes `last`, so it is `castPerm σ`
(`exists_castPerm_iff`) and acts as `restrictRep ρ σ`, which preserves every shape space of the
restriction (`IsUnitaryRep.shapeSpace_le_comap` for `hρ.restrict`), hence their sum over `Q`
(`iSup₂_le`, `le_iSup₂_of_le`, `Submodule.comap_mono`). -/
theorem rep_apply_mem_holeShapeSector (hρ : IsUnitaryRep ρ) (hP : IsHoleDecomp ρ P)
    {Q : YoungDiagram → Prop} (π : Equiv.Perm (Fin (k + 1))) {v : E}
    (hv : v ∈ holeShapeSector ρ P Q) : ρ π v ∈ holeShapeSector ρ P Q := by
  rw [mem_holeShapeSector_iff] at hv ⊢
  intro j
  set i := π⁻¹ j
  set gj := Equiv.swap j (Fin.last k)
  set gi := Equiv.swap i (Fin.last k)
  have hπj : π i = j := π.apply_symm_apply j
  have hPπ : P j (ρ π v) = ρ π (P i v) := by
    rw [hP.rep_proj_apply, hπj]
  have hfix : (gj * π * gi) (Fin.last k) = Fin.last k := by
    simp only [Equiv.Perm.mul_apply, gi, gj, Equiv.swap_apply_right, hπj, Equiv.swap_apply_left]
  obtain ⟨σ, hσ⟩ := (exists_castPerm_iff (gj * π * gi)).mpr hfix
  have hact : ρ gj (P j (ρ π v)) = restrictRep ρ σ (ρ gi (P i v)) := by
    rw [hPπ, restrictRep_apply, hσ, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    dsimp only [gi]
    rw [rep_swap_swap_apply]
  rw [hact]
  have hle : (⨆ (α : YoungDiagram) (_ : Q α), shapeSpace (restrictRep ρ) α) ≤
      (⨆ (α : YoungDiagram) (_ : Q α), shapeSpace (restrictRep ρ) α).comap (restrictRep ρ σ) :=
    iSup₂_le fun α hα => (hρ.restrict.shapeSpace_le_comap α σ).trans
      (Submodule.comap_mono (le_iSup₂_of_le α hα le_rfl))
  exact hle (hv i)

/-- **`T` preserves every sector** (`holeOp_apply`: a sum of `ρ (i j) (P j v)`). -/
theorem holeOp_apply_mem_holeShapeSector (hρ : IsUnitaryRep ρ) (hP : IsHoleDecomp ρ P)
    {Q : YoungDiagram → Prop} {v : E} (hv : v ∈ holeShapeSector ρ P Q) :
    holeOp ρ P v ∈ holeShapeSector ρ P Q := by
  rw [holeOp_apply]
  exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun i _ =>
    hP.rep_apply_mem_holeShapeSector hρ _ (hP.proj_apply_mem_holeShapeSector j hv)

/-! ### Branching: the eigenvalues of `T` on shape `α` are contents of boxes addable to `α` -/

private theorem commute_aeval_left {A B : Module.End ℂ E} (h : Commute A B) (p : Polynomial ℂ) :
    Commute (Polynomial.aeval A p) B := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C]
    exact Algebra.commutes a B
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_left hq
  | monomial n a _ =>
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
    have ha : Commute (algebraMap ℂ (Module.End ℂ E) a) B := Algebra.commutes a B
    exact ha.mul_left (h.pow_left (n + 1))

/-- **`T` on a sector is killed by the polynomial of the allowed contents**: if `s` contains the
contents of the boxes addable to every diagram `α` with `k` cells and `Q α`, then
`∏_{m ∈ s} (T − m)` kills the sector of `Q`.

Proof route: `v = Σ_i P_i v` (`sum_proj_apply`) and `P_i v = ρ g_i w_i` with `g_i = swap i last`,
`w_i = ρ g_i (P_i v)` (`Equiv.swap_mul_self`).  `w_i` has its hole at the last position
(`rep_swap_proj_apply`, `proj_apply_proj_apply`) and lies in `⨆_{Q α} shapeSpace (restrictRep ρ) α`
(`mem_holeShapeSector_iff`).  `p(T)` commutes with `ρ g_i` (`commute_holeOp`, `Commute` of
`Polynomial.aeval`), and `p(T) w_i = p(X_k) w_i` (`aeval_holeOp_apply_of_proj_last`).  Finally
`p(X_k)` kills the sector of `Q` of the restriction (`Submodule.iSup_induction`): on
`shapeSpace (restrictRep ρ) α` with `Q α`, either `α.card ≠ k` and the space is `0`
(`shapeSpace_eq_bot_of_card_ne`), or `∏_{c addable to α} (X − content c)` divides `p`
(`Finset.prod_image` with the injectivity `IsAddable.eq_of_content_eq`, `mem_addableCells`,
`Finset.prod_dvd_prod_of_subset`, `hs`) and kills it
(`IsUnitaryRep.aeval_jmOp_last_apply_eq_zero_of_mem_shapeSpace`, `Polynomial.aeval_mul`). -/
theorem aeval_holeOp_apply_eq_zero [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ)
    (hP : IsHoleDecomp ρ P) {Q : YoungDiagram → Prop} {s : Finset ℤ}
    (hs : ∀ α : YoungDiagram, Q α → α.card = k → ∀ c, IsAddable α c → content c ∈ s)
    {v : E} (hv : v ∈ holeShapeSector ρ P Q) :
    Polynomial.aeval (holeOp ρ P) (∏ m ∈ s, (Polynomial.X - Polynomial.C (m : ℂ))) v = 0 := by
  set p : Polynomial ℂ := ∏ m ∈ s, (Polynomial.X - Polynomial.C (m : ℂ))
  have hp_ker : (⨆ (α : YoungDiagram) (_ : Q α), shapeSpace (restrictRep ρ) α) ≤
      LinearMap.ker (Polynomial.aeval (jmOp ρ (Fin.last k)) p) := by
    refine iSup₂_le fun α hα => ?_
    by_cases hcard : α.card = k
    · have hsub : (addableCells α).image content ⊆ s := by
        intro m hm
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hm
        exact hs α hα hcard c (mem_addableCells.mp hc)
      have hprod : ∏ m ∈ (addableCells α).image content, (Polynomial.X - Polynomial.C (m : ℂ)) =
          ∏ c ∈ addableCells α, (Polynomial.X - Polynomial.C (content c : ℂ)) :=
        Finset.prod_image fun c hc c' hc' he =>
          IsAddable.eq_of_content_eq (mem_addableCells.mp hc) (mem_addableCells.mp hc') he
      obtain ⟨q, hq⟩ := Finset.prod_dvd_prod_of_subset _ _
        (fun m : ℤ => Polynomial.X - Polynomial.C (m : ℂ)) hsub
      rw [hprod] at hq
      intro w hw
      rw [LinearMap.mem_ker, show p = (∏ c ∈ addableCells α,
          (Polynomial.X - Polynomial.C (content c : ℂ))) * q from hq,
        mul_comm, map_mul, Module.End.mul_apply,
        hρ.aeval_jmOp_last_apply_eq_zero_of_mem_shapeSpace α hw, map_zero]
    · rw [shapeSpace_eq_bot_of_card_ne hcard]
      exact bot_le
  rw [← hP.sum_proj_apply v, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  set g := Equiv.swap i (Fin.last k)
  set w := ρ g (P i v)
  have hPi : P i v = ρ g w := (rep_swap_swap_apply ρ i (Fin.last k) (P i v)).symm
  have hw_last : P (Fin.last k) w = w := by
    show P (Fin.last k) (ρ (Equiv.swap i (Fin.last k)) (P i v)) =
      ρ (Equiv.swap i (Fin.last k)) (P i v)
    rw [hP.rep_swap_proj_apply, hP.proj_apply_proj_apply]
  have hw_mem : w ∈ ⨆ (α : YoungDiagram) (_ : Q α), shapeSpace (restrictRep ρ) α :=
    mem_holeShapeSector_iff.mp hv i
  have hcomm := LinearMap.congr_fun (commute_aeval_left (hP.commute_holeOp g) p).eq w
  simp only [Module.End.mul_apply] at hcomm
  rw [hPi, hcomm, hP.aeval_holeOp_apply_of_proj_last p hw_last,
    LinearMap.mem_ker.mp (hp_ker hw_mem), map_zero]

/-- **On shape `α`, `T` is killed by `∏_{c addable to α} (X − content c)`** (the plan's "its
eigenvalues on shape `α` are the contents of boxes addable to `α`").

Proof route: `aeval_holeOp_apply_eq_zero` with `Q := (· = α)` and
`s := (addableCells α).image content` (`Finset.mem_image`, `mem_addableCells`), and
`Finset.prod_image` (contents of distinct addable boxes differ, `IsAddable.eq_of_content_eq`). -/
theorem aeval_holeOp_apply_eq_zero_of_shape [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ)
    (hP : IsHoleDecomp ρ P) (α : YoungDiagram) {v : E}
    (hv : v ∈ holeShapeSector ρ P (· = α)) :
    Polynomial.aeval (holeOp ρ P)
      (∏ c ∈ addableCells α, (Polynomial.X - Polynomial.C (content c : ℂ))) v = 0 := by
  have hprod : ∏ m ∈ (addableCells α).image content, (Polynomial.X - Polynomial.C (m : ℂ)) =
      ∏ c ∈ addableCells α, (Polynomial.X - Polynomial.C (content c : ℂ)) :=
    Finset.prod_image fun c hc c' hc' he =>
      IsAddable.eq_of_content_eq (mem_addableCells.mp hc) (mem_addableCells.mp hc') he
  rw [← hprod]
  refine hP.aeval_holeOp_apply_eq_zero hρ (fun β hβ _ c hc => ?_) hv
  subst hβ
  exact Finset.mem_image_of_mem content (mem_addableCells.mpr hc)

/-- **The eigenvalues of `T` on shape `α` are contents of boxes addable to `α`.** -/
theorem exists_addable_of_holeOp_apply_eq_smul [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ)
    (hP : IsHoleDecomp ρ P) {α : YoungDiagram} {v : E}
    (hv : v ∈ holeShapeSector ρ P (· = α)) (hv0 : v ≠ 0) {μ : ℂ}
    (hμ : holeOp ρ P v = μ • v) : ∃ c, IsAddable α c ∧ μ = (content c : ℂ) := by
  have h := hP.aeval_holeOp_apply_eq_zero_of_shape hρ α hv
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul hμ] at h
  have h2 := (smul_eq_zero.mp h).resolve_right hv0
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h2
  obtain ⟨c, hc, hc0⟩ := h2
  refine ⟨c, mem_addableCells.mp hc, ?_⟩
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hc0
  exact hc0

/-! ### Spectral bounds on sectors -/

private theorem aeval_holeOp_apply_eq_zero_of_filter [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ)
    (hP : IsHoleDecomp ρ P) {Q : YoungDiagram → Prop} [DecidablePred Q] {v : E}
    (hv : v ∈ holeShapeSector ρ P Q) :
    Polynomial.aeval (holeOp ρ P)
      (∏ m ∈ ((shapes k).filter Q).biUnion fun α => (addableCells α).image content,
        (Polynomial.X - Polynomial.C (((m : ℝ) : ℂ)))) v = 0 := by
  simpa only [Complex.ofReal_intCast] using
    hP.aeval_holeOp_apply_eq_zero hρ
      (fun α hα hcard c hc =>
        Finset.mem_biUnion.mpr
          ⟨α, Finset.mem_filter.mpr ⟨mem_shapes.mpr hcard, hα⟩,
            Finset.mem_image_of_mem content (mem_addableCells.mpr hc)⟩) hv

/-- **Upper bound on a sector** from an upper bound `t` on the contents of the boxes addable to
the allowed shapes: `re ⟪v, T v⟫ ≤ t ‖v‖²`.

Proof route: `classical`; `s := (Finset.Icc (-(k : ℤ)) k).filter (fun m => (m : ℝ) ≤ t)`.  The
content of a box addable to `α` with `k` cells lies in `[−k, k]`
(`IsAddable.content_le_rowLen`, `rowLen_le_card`, `IsAddable.neg_colLen_le_content`,
`colLen_le_card`) and is `≤ t` by `hQ`, so `aeval_holeOp_apply_eq_zero` applies; conclude with
`re_inner_map_le_of_aeval_prod_eq_zero` for `r := fun m : ℤ => (m : ℝ)` (`Complex.ofReal_intCast`)
and `isSymmetric_holeOp`. -/
theorem re_inner_holeOp_le_of_content_le [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ)
    (hP : IsHoleDecomp ρ P) {Q : YoungDiagram → Prop} {t : ℝ}
    (hQ : ∀ α : YoungDiagram, Q α → α.card = k → ∀ c, IsAddable α c → (content c : ℝ) ≤ t)
    {v : E} (hv : v ∈ holeShapeSector ρ P Q) :
    RCLike.re ⟪v, holeOp ρ P v⟫_ℂ ≤ t * ‖v‖ ^ 2 := by
  classical
  refine re_inner_map_le_of_aeval_prod_eq_zero (hP.isSymmetric_holeOp hρ) _ (fun m : ℤ => (m : ℝ))
    (fun m hm => ?_) (aeval_holeOp_apply_eq_zero_of_filter hρ hP hv)
  obtain ⟨α, hα, hm⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨hcard, hQα⟩ := Finset.mem_filter.mp hα
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hm
  exact hQ α hQα (mem_shapes.mp hcard) c (mem_addableCells.mp hc)

/-- **Lower bound on a sector** from a lower bound `t` on the contents of the addable boxes:
`t ‖v‖² ≤ re ⟪v, T v⟫` (as `re_inner_holeOp_le_of_content_le`, with
`le_re_inner_map_of_aeval_prod_eq_zero`). -/
theorem le_re_inner_holeOp_of_le_content [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ)
    (hP : IsHoleDecomp ρ P) {Q : YoungDiagram → Prop} {t : ℝ}
    (hQ : ∀ α : YoungDiagram, Q α → α.card = k → ∀ c, IsAddable α c → t ≤ (content c : ℝ))
    {v : E} (hv : v ∈ holeShapeSector ρ P Q) :
    t * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, holeOp ρ P v⟫_ℂ := by
  classical
  refine le_re_inner_map_of_aeval_prod_eq_zero (hP.isSymmetric_holeOp hρ) _ (fun m : ℤ => (m : ℝ))
    (fun m hm => ?_) (aeval_holeOp_apply_eq_zero_of_filter hρ hP hv)
  obtain ⟨α, hα, hm⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨hcard, hQα⟩ := Finset.mem_filter.mp hα
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hm
  exact hQ α hQα (mem_shapes.mp hcard) c (mem_addableCells.mp hc)

/-- **Norm bound on a sector** from a bound `t` on the absolute contents of the addable boxes:
`‖T v‖ ≤ t ‖v‖` (as `re_inner_holeOp_le_of_content_le`, with
`norm_map_le_of_aeval_prod_eq_zero`). -/
theorem norm_holeOp_apply_le_of_abs_content_le [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ)
    (hP : IsHoleDecomp ρ P) {Q : YoungDiagram → Prop} {t : ℝ}
    (hQ : ∀ α : YoungDiagram, Q α → α.card = k → ∀ c, IsAddable α c → |(content c : ℝ)| ≤ t)
    {v : E} (hv : v ∈ holeShapeSector ρ P Q) :
    ‖holeOp ρ P v‖ ≤ t * ‖v‖ := by
  classical
  refine norm_map_le_of_aeval_prod_eq_zero (hP.isSymmetric_holeOp hρ) _ (fun m : ℤ => (m : ℝ))
    (fun m hm => ?_) (aeval_holeOp_apply_eq_zero_of_filter hρ hP hv)
  obtain ⟨α, hα, hm⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨hcard, hQα⟩ := Finset.mem_filter.mp hα
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hm
  exact hQ α hQα (mem_shapes.mp hcard) c (mem_addableCells.mp hc)

/-- **X1, the one-sided port bound**: on the sector where the remaining sites have first row at
most `a`, `re ⟪v, T v⟫ ≤ a ‖v‖²`, since a box addable to `α` has content at most `α₁ ≤ a`
(`IsAddable.content_le_rowLen`).  With `T = h(V†V − I)` this is `V†V ⪯ (1 + a/h) I`. -/
theorem re_inner_holeOp_le [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ) (hP : IsHoleDecomp ρ P)
    {a : ℕ} {v : E} (hv : v ∈ holeShapeSector ρ P (fun α => α.rowLen 0 ≤ a)) :
    RCLike.re ⟪v, holeOp ρ P v⟫_ℂ ≤ (a : ℝ) * ‖v‖ ^ 2 :=
  hP.re_inner_holeOp_le_of_content_le hρ (fun α hα _ c hc => by
    have h1 := hc.content_le_rowLen
    have h2 : (α.rowLen 0 : ℤ) ≤ a := Nat.cast_le.mpr hα
    exact_mod_cast h1.trans h2) hv

/-- **The column version**: on the sector where the remaining sites have first column at most
`a'`, `−a' ‖v‖² ≤ re ⟪v, T v⟫`, since a box addable to `α` has content at least `−ℓ(α) ≥ −a'`
(`IsAddable.neg_colLen_le_content`). -/
theorem neg_le_re_inner_holeOp [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ)
    (hP : IsHoleDecomp ρ P) {a' : ℕ} {v : E}
    (hv : v ∈ holeShapeSector ρ P (fun α => α.colLen 0 ≤ a')) :
    -(a' : ℝ) * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, holeOp ρ P v⟫_ℂ :=
  hP.le_re_inner_holeOp_of_le_content hρ (fun α hα _ c hc => by
    have h1 := hc.neg_colLen_le_content
    have h2 : (α.colLen 0 : ℤ) ≤ a' := Nat.cast_le.mpr hα
    have h3 : -(a' : ℤ) ≤ content c := by omega
    exact_mod_cast h3) hv

/-- **X2, the two-sided port bound**: on the sector where the remaining sites have first row at
most `a` and first column at most `a'`, `‖T v‖ ≤ max(a, a') ‖v‖`; with `T = h(V†V − I)` and the
invariance `holeOp_apply_mem_holeShapeSector` this is `‖V†V − I‖ ≤ max(a,a')/h` on the sector. -/
theorem norm_holeOp_apply_le [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ)
    (hP : IsHoleDecomp ρ P) {a a' : ℕ} {v : E}
    (hv : v ∈ holeShapeSector ρ P (fun α => α.rowLen 0 ≤ a ∧ α.colLen 0 ≤ a')) :
    ‖holeOp ρ P v‖ ≤ max (a : ℝ) (a' : ℝ) * ‖v‖ :=
  hP.norm_holeOp_apply_le_of_abs_content_le hρ (fun α hα _ c hc => by
    have h1 := hc.content_le_rowLen
    have h2 := hc.neg_colLen_le_content
    have h3 : (α.rowLen 0 : ℤ) ≤ a := Nat.cast_le.mpr hα.1
    have h4 : (α.colLen 0 : ℤ) ≤ a' := Nat.cast_le.mpr hα.2
    have h5 : (content c : ℝ) ≤ a := by exact_mod_cast h1.trans h3
    have h6 : -(a' : ℝ) ≤ content c := by
      have h7 : -(a' : ℤ) ≤ content c := by omega
      exact_mod_cast h7
    rw [abs_le]
    exact ⟨(neg_le_neg (le_max_right _ _)).trans h6, h5.trans (le_max_left _ _)⟩) hv

end IsHoleDecomp

end HoleSector

end

end PBT
end Indefinite
