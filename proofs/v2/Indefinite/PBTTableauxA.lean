import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Linarith

/-!
# PBT track, part A: contents, addable cells, standard tableaux as chains of diagrams

First half of the module `PBTTableaux` (consumers import `Indefinite.PBTTableaux`, which
re-exports this file).

* **Plan.** Tier C outline, Part 5.11, row `PBTTableaux` ("standard tableaux as chains
  of diagrams; contents; addable boxes; max content of an addable box `≤ λ₁`, min `≥ −ℓ(λ)`"),
  for the external results X1 and X2 of Part 6 (the port-based-teleportation spectrum, one- and
  two-sided).  It replaces `LAppYoungShapes` and `LAppYoungStdTableaux` of the `LAppYoung*`
  track (lower-bound appendix outline, Part 3 item E1 and §5.1).
* **Paper.** Appendix C (`sections/locations.tex`), subsection "How many Bell pairs can share a
  register?" (`app:port`), bound `eq:portbound`: `h(V†V − I)` is the difference of the
  transposition class sums on all sites and on the remaining sites; on each Young diagram a class
  sum acts by the total content `Σ (j − i)` (`totalContent`); branching adds one box
  (`addCell`), so the difference acts by the content of that box, which lies between
  `−ℓ(α)` and `α₁` for the shape `α` of the remaining sites
  (`IsAddable.neg_colLen_le_content`, `IsAddable.content_le_rowLen`).

## Conventions

* Cells are `(row, column) ∈ ℕ × ℕ` as in Mathlib's `YoungDiagram`; `content (i, j) = j − i`.
  For a diagram `μ`, `α₁ = μ.rowLen 0` is the first-row length and `ℓ(μ) = μ.colLen 0` the
  first-column length (number of rows).
* A standard tableau `T : StdTableau k` records the cell `T.cell i` of each entry `i : Fin k`
  (entries `0, …, k−1`).  Standardness (`exists_le`): every cell weakly up-left of `T.cell i`
  carries an entry `≤ i`.  Equivalently the cells of the entries `< j` form a Young diagram
  `T.diag j`, so `T` is the chain `⊥ = diag 0 ⊂ diag 1 ⊂ ⋯ ⊂ diag k = shape`, each step adding
  one addable cell (`diag_succ`).
* `T.contentVec i = content (T.cell i)` is, in the Okounkov–Vershik theory, the joint eigenvalue
  of the Jucys–Murphy elements `X_0, …, X_{k−1}` on the Gelfand–Tsetlin vector of `T`.
* `restrict` removes the largest entry, `extend` adds one in an addable cell of the shape.
-/

namespace Indefinite
namespace PBT

/-! ### Contents and addable cells -/

/-- The content `j − i` of the cell `(i, j)` (row `i`, column `j`). -/
def content (c : ℕ × ℕ) : ℤ := (c.2 : ℤ) - (c.1 : ℤ)

@[simp] theorem content_mk (i j : ℕ) : content (i, j) = (j : ℤ) - (i : ℤ) := rfl

/-- Young diagrams have decidable equality (equality of their cell sets). -/
instance decEqYoungDiagram : DecidableEq YoungDiagram := fun μ ν =>
  decidable_of_iff (μ.cells = ν.cells) YoungDiagram.ext_iff.symm

/-- The cell `c` is *addable* to `μ`: `c ∉ μ`, and its upper and left neighbours (when they
exist) lie in `μ`.  Then `μ ∪ {c}` is again a Young diagram (`addCell`). -/
def IsAddable (μ : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  c ∉ μ ∧ (c.1 = 0 ∨ (c.1 - 1, c.2) ∈ μ) ∧ (c.2 = 0 ∨ (c.1, c.2 - 1) ∈ μ)

instance decidableIsAddable (μ : YoungDiagram) : DecidablePred (IsAddable μ) := fun c => by
  unfold IsAddable; infer_instance

/-- Inserting an addable cell keeps the lower-set property. -/
theorem isLowerSet_insert_of_isAddable {μ : YoungDiagram} {c : ℕ × ℕ} (h : IsAddable μ c) :
    IsLowerSet ((insert c μ.cells : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  obtain ⟨c1, c2⟩ := c
  obtain ⟨_, hup, hleft⟩ := h
  dsimp only at hup hleft
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hba ha
  rw [Prod.mk_le_mk] at hba
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Prod.mk.injEq,
    YoungDiagram.mem_cells] at ha ⊢
  rcases ha with ⟨e1, e2⟩ | ha
  · by_cases hb : b1 = c1 ∧ b2 = c2
    · exact Or.inl hb
    · right
      rcases Nat.lt_or_ge b1 c1 with h1 | h1
      · rcases hup with h0 | hup
        · omega
        · exact μ.up_left_mem (by omega) (by omega) hup
      · have hb2 : b2 ≠ c2 := fun h => hb ⟨by omega, h⟩
        rcases hleft with h0 | hleft
        · omega
        · exact μ.up_left_mem (by omega) (by omega) hleft
  · exact Or.inr (μ.up_left_mem hba.1 hba.2 ha)

/-- A cell weakly up-left of an addable cell, and different from it, lies in the diagram. -/
private theorem mem_of_le_of_isAddable {μ : YoungDiagram} {c c' : ℕ × ℕ} (h : IsAddable μ c)
    (hle : c' ≤ c) (hne : c' ≠ c) : c' ∈ μ := by
  have hmem := isLowerSet_insert_of_isAddable h hle
    (Finset.mem_coe.mpr (Finset.mem_insert_self c μ.cells))
  rw [Finset.mem_coe, Finset.mem_insert] at hmem
  exact hmem.resolve_left hne

/-- `μ ∪ {c}` for a cell `c` addable to `μ` (branching adds one box). -/
def addCell (μ : YoungDiagram) (c : ℕ × ℕ) (h : IsAddable μ c) : YoungDiagram where
  cells := insert c μ.cells
  isLowerSet := isLowerSet_insert_of_isAddable h

@[simp] theorem addCell_cells (μ : YoungDiagram) (c : ℕ × ℕ) (h : IsAddable μ c) :
    (addCell μ c h).cells = insert c μ.cells := rfl

@[simp] theorem mem_addCell {μ : YoungDiagram} {c : ℕ × ℕ} {h : IsAddable μ c} {x : ℕ × ℕ} :
    x ∈ addCell μ c h ↔ x = c ∨ x ∈ μ :=
  Finset.mem_insert

theorem le_addCell (μ : YoungDiagram) (c : ℕ × ℕ) (h : IsAddable μ c) : μ ≤ addCell μ c h :=
  YoungDiagram.cells_subset_iff.mp (Finset.subset_insert c μ.cells)

theorem card_addCell (μ : YoungDiagram) (c : ℕ × ℕ) (h : IsAddable μ c) :
    (addCell μ c h).card = μ.card + 1 :=
  Finset.card_insert_of_notMem h.1

namespace IsAddable

variable {μ : YoungDiagram} {c : ℕ × ℕ}

theorem not_mem (h : IsAddable μ c) : c ∉ μ := h.1

/-- An addable cell lies at most one row below the last row: `c.1 ≤ ℓ(μ)`. -/
theorem fst_le_colLen (h : IsAddable μ c) : c.1 ≤ μ.colLen 0 := by
  rcases h.2.1 with h0 | hup
  · omega
  · have h1 := YoungDiagram.mem_iff_lt_colLen.mp hup
    have h2 := μ.colLen_anti 0 c.2 (Nat.zero_le _)
    omega

/-- An addable cell lies at most one column right of the first row: `c.2 ≤ α₁`. -/
theorem snd_le_rowLen (h : IsAddable μ c) : c.2 ≤ μ.rowLen 0 := by
  rcases h.2.2 with h0 | hleft
  · omega
  · have h1 := YoungDiagram.mem_iff_lt_rowLen.mp hleft
    have h2 := μ.rowLen_anti 0 c.1 (Nat.zero_le _)
    omega

/-- **Upper content bound** (X1): the content of a box addable to `μ` is at most the length
`α₁ = μ.rowLen 0` of the first row. -/
theorem content_le_rowLen (h : IsAddable μ c) : content c ≤ (μ.rowLen 0 : ℤ) := by
  have := h.snd_le_rowLen
  unfold content
  omega

/-- **Lower content bound** (X2): the content of a box addable to `μ` is at least `−ℓ(μ)`, minus
the length `μ.colLen 0` of the first column. -/
theorem neg_colLen_le_content (h : IsAddable μ c) : -(μ.colLen 0 : ℤ) ≤ content c := by
  have := h.fst_le_colLen
  unfold content
  omega

/-- Distinct addable cells of one diagram have distinct contents (each diagonal has at most one
addable cell): branching is multiplicity free. -/
theorem eq_of_content_eq {c' : ℕ × ℕ} (h : IsAddable μ c) (h' : IsAddable μ c')
    (he : content c = content c') : c = c' := by
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d1, d2⟩ := c'
  simp only [content] at he
  rcases lt_trichotomy c1 d1 with hlt | heq | hgt
  · exfalso
    rcases h'.2.1 with h0 | hup
    · dsimp only at h0
      omega
    · dsimp only at hup
      exact h.1 (μ.up_left_mem (by omega) (by omega) hup)
  · have h2 : c2 = d2 := by omega
    rw [heq, h2]
  · exfalso
    rcases h.2.1 with h0 | hup
    · dsimp only at h0
      omega
    · dsimp only at hup
      exact h'.1 (μ.up_left_mem (by omega) (by omega) hup)

end IsAddable

/-- The finite set of cells addable to `μ`. -/
def addableCells (μ : YoungDiagram) : Finset (ℕ × ℕ) :=
  (Finset.range (μ.colLen 0 + 1) ×ˢ Finset.range (μ.rowLen 0 + 1)).filter (IsAddable μ)

theorem mem_addableCells {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ addableCells μ ↔ IsAddable μ c := by
  unfold addableCells
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨Nat.lt_succ_of_le h.fst_le_colLen, Nat.lt_succ_of_le h.snd_le_rowLen⟩, h⟩

/-- The total content `Σ_{(i,j) ∈ μ} (j − i)`: the eigenvalue of the class sum of transpositions
`C_k = Σ_i X_i` on the isotypic component of shape `μ`. -/
def totalContent (μ : YoungDiagram) : ℤ := ∑ c ∈ μ.cells, content c

/-- Adding a box adds its content to the total content. -/
theorem totalContent_addCell (μ : YoungDiagram) (c : ℕ × ℕ) (h : IsAddable μ c) :
    totalContent (addCell μ c h) = totalContent μ + content c := by
  have hc : c ∉ μ.cells := h.1
  unfold totalContent
  rw [addCell_cells, Finset.sum_insert hc, add_comm]

/-- The first row is no longer than the number of cells. -/
theorem rowLen_le_card (μ : YoungDiagram) : μ.rowLen 0 ≤ μ.card := by
  rw [μ.rowLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- The first column is no longer than the number of cells. -/
theorem colLen_le_card (μ : YoungDiagram) : μ.colLen 0 ≤ μ.card := by
  rw [μ.colLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-! ### Standard tableaux -/

/-- A standard Young tableau with `k` boxes: the entry `i : Fin k` sits in the cell `cell i`.
Standardness: every cell weakly up-left of `cell i` carries an entry `≤ i`. -/
@[ext]
structure StdTableau (k : ℕ) where
  /-- The cell `(row, column)` of the entry `i`. -/
  cell : Fin k → ℕ × ℕ
  /-- Distinct entries sit in distinct cells. -/
  cell_injective : Function.Injective cell
  /-- Every cell weakly up-left of the cell of `i` carries an entry `≤ i`. -/
  exists_le : ∀ i c, c ≤ cell i → ∃ j, j ≤ i ∧ cell j = c

namespace StdTableau

variable {k : ℕ}

instance (k : ℕ) : DecidableEq (StdTableau k) := fun T T' =>
  decidable_of_iff (T.cell = T'.cell) StdTableau.ext_iff.symm

/-- Entries increase along the product order of cells. -/
theorem le_of_cell_le (T : StdTableau k) {i j : Fin k} (h : T.cell i ≤ T.cell j) : i ≤ j := by
  obtain ⟨j', hj', he⟩ := T.exists_le j (T.cell i) h
  rwa [T.cell_injective he] at hj'

/-- The entry `0` sits in the corner `(0, 0)`. -/
theorem cell_zero (T : StdTableau (k + 1)) : T.cell 0 = (0, 0) := by
  obtain ⟨j, hj, he⟩ := T.exists_le 0 (0, 0) (Prod.le_def.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩)
  rwa [Fin.le_zero_iff.mp hj] at he

/-- A cell weakly up-left of the cell of `i`, and different from it, carries a smaller entry. -/
private theorem exists_lt_cell (T : StdTableau k) (i : Fin k) {c : ℕ × ℕ}
    (hc : c ≤ T.cell i) (hne : c ≠ T.cell i) : ∃ j, j < i ∧ T.cell j = c := by
  obtain ⟨j, hj, hjc⟩ := T.exists_le i c hc
  refine ⟨j, lt_of_le_of_ne hj ?_, hjc⟩
  rintro rfl
  exact hne hjc.symm

/-- The cell of `i` lies on an antidiagonal `≤ i`: `row + column ≤ i`. -/
theorem cell_fst_add_snd_le (T : StdTableau k) (i : Fin k) :
    (T.cell i).1 + (T.cell i).2 ≤ (i : ℕ) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases h : T.cell i with ⟨r, s⟩
    dsimp only
    rcases Nat.eq_zero_or_pos r with hr | hr
    · rcases Nat.eq_zero_or_pos s with hs | hs
      · omega
      · obtain ⟨j, hj, hjc⟩ := exists_lt_cell T i (c := (r, s - 1))
          (by rw [h]; exact Prod.mk_le_mk.mpr ⟨le_rfl, Nat.sub_le _ _⟩)
          (by rw [h]; intro he; rw [Prod.mk.injEq] at he; omega)
        have h1 := ih j hj
        rw [hjc] at h1
        dsimp only at h1
        have h2 : (j : ℕ) < (i : ℕ) := hj
        omega
    · obtain ⟨j, hj, hjc⟩ := exists_lt_cell T i (c := (r - 1, s))
        (by rw [h]; exact Prod.mk_le_mk.mpr ⟨Nat.sub_le _ _, le_rfl⟩)
        (by rw [h]; intro he; rw [Prod.mk.injEq] at he; omega)
      have h1 := ih j hj
      rw [hjc] at h1
      dsimp only at h1
      have h2 : (j : ℕ) < (i : ℕ) := hj
      omega

theorem cell_fst_lt (T : StdTableau k) (i : Fin k) : (T.cell i).1 < k := by
  have h1 := T.cell_fst_add_snd_le i
  have h2 := i.isLt
  omega

theorem cell_snd_lt (T : StdTableau k) (i : Fin k) : (T.cell i).2 < k := by
  have h1 := T.cell_fst_add_snd_le i
  have h2 := i.isLt
  omega

/-- The cells of a tableau as a tuple in the finite type `Fin k × Fin k`. -/
private def finCells (T : StdTableau k) : Fin k → Fin k × Fin k := fun i =>
  (⟨(T.cell i).1, T.cell_fst_lt i⟩, ⟨(T.cell i).2, T.cell_snd_lt i⟩)

instance (k : ℕ) : Finite (StdTableau k) :=
  Finite.of_injective (finCells (k := k)) (fun T T' h => StdTableau.ext (funext fun i => by
    have h' := congrFun h i
    simp only [finCells, Prod.mk.injEq, Fin.mk.injEq] at h'
    exact Prod.ext h'.1 h'.2))

noncomputable instance (k : ℕ) : Fintype (StdTableau k) := Fintype.ofFinite _

/-! #### The chain of diagrams -/

/-- The `j`-th diagram of the chain of `T`: the cells of the entries `< j`. -/
def diag (T : StdTableau k) (j : ℕ) : YoungDiagram where
  cells := (Finset.univ.filter fun i : Fin k => (i : ℕ) < j).image T.cell
  isLowerSet := by
    intro a b hba ha
    rw [Finset.mem_coe, Finset.mem_image] at ha ⊢
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨i', hi', rfl⟩ := T.exists_le i b hba
    rw [Finset.mem_filter] at hi
    exact ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_lt (Fin.le_def.mp hi') hi.2⟩, rfl⟩

/-- The shape of `T`: the last diagram `diag k` of its chain. -/
def shape (T : StdTableau k) : YoungDiagram := T.diag k

theorem mem_diag (T : StdTableau k) {j : ℕ} {c : ℕ × ℕ} :
    c ∈ T.diag j ↔ ∃ i : Fin k, (i : ℕ) < j ∧ T.cell i = c := by
  change c ∈ (Finset.univ.filter fun i : Fin k => (i : ℕ) < j).image T.cell ↔ _
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_shape (T : StdTableau k) {c : ℕ × ℕ} : c ∈ T.shape ↔ ∃ i, T.cell i = c := by
  simp only [shape, mem_diag, Fin.is_lt, true_and]

theorem cell_mem_shape (T : StdTableau k) (i : Fin k) : T.cell i ∈ T.shape :=
  T.mem_shape.mpr ⟨i, rfl⟩

@[simp] theorem diag_zero (T : StdTableau k) : T.diag 0 = ⊥ := by
  apply YoungDiagram.ext
  rw [YoungDiagram.cells_bot, Finset.eq_empty_iff_forall_notMem]
  intro c hc
  rw [YoungDiagram.mem_cells, mem_diag] at hc
  obtain ⟨i, hi, -⟩ := hc
  exact Nat.not_lt_zero _ hi

theorem diag_of_le (T : StdTableau k) {j : ℕ} (hj : k ≤ j) : T.diag j = T.shape := by
  apply YoungDiagram.ext
  apply Finset.ext
  intro c
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, shape, mem_diag, mem_diag]
  constructor
  · rintro ⟨i, -, h⟩
    exact ⟨i, i.isLt, h⟩
  · rintro ⟨i, -, h⟩
    exact ⟨i, lt_of_lt_of_le i.isLt hj, h⟩

theorem diag_mono (T : StdTableau k) {j j' : ℕ} (h : j ≤ j') : T.diag j ≤ T.diag j' := by
  rw [← YoungDiagram.cells_subset_iff]
  intro c hc
  rw [YoungDiagram.mem_cells, mem_diag] at hc ⊢
  obtain ⟨i, hi, rfl⟩ := hc
  exact ⟨i, lt_of_lt_of_le hi h, rfl⟩

/-- The `j`-th diagram of the chain has `min j k` cells. -/
theorem card_diag (T : StdTableau k) (j : ℕ) : (T.diag j).card = min j k := by
  change ((Finset.univ.filter fun i : Fin k => (i : ℕ) < j).image T.cell).card = min j k
  rw [Finset.card_image_of_injective _ T.cell_injective, Fin.card_filter_val_lt, min_comm]

/-- The shape of a tableau with `k` entries has `k` cells. -/
theorem card_shape (T : StdTableau k) : T.shape.card = k := by
  rw [shape, card_diag, min_self]

theorem cell_not_mem_diag (T : StdTableau k) (i : Fin k) : T.cell i ∉ T.diag (i : ℕ) := by
  rw [mem_diag]
  rintro ⟨j, hj, he⟩
  rw [T.cell_injective he] at hj
  exact lt_irrefl _ hj

/-- The cell of `i` is addable to the diagram of the entries `< i`. -/
theorem cell_isAddable (T : StdTableau k) (i : Fin k) : IsAddable (T.diag (i : ℕ)) (T.cell i) := by
  have hnm := T.cell_not_mem_diag i
  have key : ∀ c, c ≤ T.cell i → c ≠ T.cell i → c ∈ T.diag (i : ℕ) := by
    intro c hc hne
    obtain ⟨j, hj, hjc⟩ := exists_lt_cell T i hc hne
    exact T.mem_diag.mpr ⟨j, hj, hjc⟩
  rcases hci : T.cell i with ⟨r, s⟩
  rw [hci] at hnm key
  refine ⟨hnm, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos r with h | h
    · exact Or.inl h
    · refine Or.inr (key _ (Prod.mk_le_mk.mpr ⟨Nat.sub_le _ _, le_rfl⟩) ?_)
      intro he
      rw [Prod.mk.injEq] at he
      omega
  · rcases Nat.eq_zero_or_pos s with h | h
    · exact Or.inl h
    · refine Or.inr (key _ (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.sub_le _ _⟩) ?_)
      intro he
      rw [Prod.mk.injEq] at he
      omega

/-- The chain adds one box at a time: `diag (i + 1) = diag i ∪ {cell i}`. -/
theorem diag_succ (T : StdTableau k) (i : Fin k) :
    T.diag ((i : ℕ) + 1) = addCell (T.diag (i : ℕ)) (T.cell i) (T.cell_isAddable i) := by
  apply YoungDiagram.ext
  apply Finset.ext
  intro c
  rw [addCell_cells, Finset.mem_insert, YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_diag,
    mem_diag]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_or_ge (j : ℕ) i with h | h
    · exact Or.inr ⟨j, h, rfl⟩
    · left
      have hji : j = i := Fin.ext (by omega)
      rw [hji]
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨i, Nat.lt_succ_self _, rfl⟩
    · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩

/-! #### Content vectors -/

/-- The content vector of `T`: the content of the cell of each entry.  In the Okounkov–Vershik
theory it is the joint eigenvalue of the Jucys–Murphy elements `X_0, …, X_{k−1}` on the
Gelfand–Tsetlin vector of `T`. -/
def contentVec (T : StdTableau k) (i : Fin k) : ℤ := content (T.cell i)

theorem contentVec_apply (T : StdTableau k) (i : Fin k) :
    T.contentVec i = content (T.cell i) := rfl

/-- The first entry has content `0` (the Jucys–Murphy element `X_0` is `0`). -/
theorem contentVec_zero (T : StdTableau (k + 1)) : T.contentVec 0 = 0 := by
  simp [contentVec, cell_zero]

/-- The content vector sums to the total content of the shape (the eigenvalue of
`C_k = Σ_i X_i` depends only on the shape). -/
theorem sum_contentVec (T : StdTableau k) : ∑ i, T.contentVec i = totalContent T.shape := by
  have hcells : T.shape.cells = Finset.univ.image T.cell := by
    apply Finset.ext
    intro c
    rw [Finset.mem_image, YoungDiagram.mem_cells, mem_shape]
    simp only [Finset.mem_univ, true_and]
  unfold totalContent
  rw [hcells, Finset.sum_image (by intro x _ y _ h; exact T.cell_injective h)]
  rfl

/-! #### Removing and adding the largest entry -/

/-- Remove the largest entry: the tableau of the entries `0, …, k−1`. -/
def restrict (T : StdTableau (k + 1)) : StdTableau k where
  cell := T.cell ∘ Fin.castSucc
  cell_injective := T.cell_injective.comp (Fin.castSucc_injective k)
  exists_le := by
    intro i c hc
    obtain ⟨j, hj, hjc⟩ := T.exists_le i.castSucc c hc
    have hj' : (j : ℕ) < k := lt_of_le_of_lt (Fin.le_def.mp hj) i.isLt
    refine ⟨⟨j, hj'⟩, Fin.le_def.mpr (Fin.le_def.mp hj), ?_⟩
    have e : (Fin.castSucc ⟨(j : ℕ), hj'⟩ : Fin (k + 1)) = j := Fin.ext rfl
    simp only [Function.comp_apply, e, hjc]

/-- Add a new largest entry `k` in a cell `c` addable to the shape. -/
def extend (T : StdTableau k) (c : ℕ × ℕ) (hc : IsAddable T.shape c) : StdTableau (k + 1) where
  cell := Fin.snoc (α := fun _ => ℕ × ℕ) T.cell c
  cell_injective := by
    intro i j h
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd (by rw [h]; exact T.cell_mem_shape j) hc.1
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd (by rw [← h]; exact T.cell_mem_shape i) hc.1
      | cast j =>
        simp only [Fin.snoc_castSucc] at h
        rw [T.cell_injective h]
  exists_le := by
    intro i c' hc'
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last] at hc'
      by_cases he : c' = c
      · exact ⟨Fin.last k, le_rfl, by simp only [Fin.snoc_last, he]⟩
      · obtain ⟨j, hj⟩ := T.mem_shape.mp (mem_of_le_of_isAddable hc hc' he)
        exact ⟨j.castSucc, Fin.le_last _, by simp only [Fin.snoc_castSucc, hj]⟩
    | cast i =>
      simp only [Fin.snoc_castSucc] at hc'
      obtain ⟨j, hj, hjc⟩ := T.exists_le i c' hc'
      exact ⟨j.castSucc, Fin.le_def.mpr (Fin.le_def.mp hj),
        by simp only [Fin.snoc_castSucc, hjc]⟩

@[simp] theorem restrict_cell (T : StdTableau (k + 1)) (i : Fin k) :
    T.restrict.cell i = T.cell i.castSucc := rfl

@[simp] theorem extend_cell_castSucc (T : StdTableau k) (c : ℕ × ℕ) (hc : IsAddable T.shape c)
    (i : Fin k) : (T.extend c hc).cell i.castSucc = T.cell i := by
  simp [extend]

@[simp] theorem extend_cell_last (T : StdTableau k) (c : ℕ × ℕ) (hc : IsAddable T.shape c) :
    (T.extend c hc).cell (Fin.last k) = c := by
  simp [extend]

@[simp] theorem restrict_extend (T : StdTableau k) (c : ℕ × ℕ) (hc : IsAddable T.shape c) :
    (T.extend c hc).restrict = T := by
  apply StdTableau.ext
  funext i
  simp

/-- The shape of the other entries is the `k`-th diagram of the chain. -/
private theorem restrict_shape_eq_diag (T : StdTableau (k + 1)) : T.restrict.shape = T.diag k := by
  apply YoungDiagram.ext
  apply Finset.ext
  intro c
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_shape, mem_diag]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.castSucc, i.isLt, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩

/-- The cell of the largest entry is addable to the shape of the other entries. -/
theorem isAddable_last (T : StdTableau (k + 1)) :
    IsAddable T.restrict.shape (T.cell (Fin.last k)) := by
  rw [restrict_shape_eq_diag]
  exact T.cell_isAddable (Fin.last k)

theorem extend_restrict (T : StdTableau (k + 1)) :
    T.restrict.extend (T.cell (Fin.last k)) T.isAddable_last = T := by
  apply StdTableau.ext
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simp

theorem shape_extend (T : StdTableau k) (c : ℕ × ℕ) (hc : IsAddable T.shape c) :
    (T.extend c hc).shape = addCell T.shape c hc := by
  apply YoungDiagram.ext
  apply Finset.ext
  intro x
  rw [addCell_cells, Finset.mem_insert, YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_shape,
    mem_shape]
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.lastCases with
    | last => exact Or.inl (extend_cell_last T c hc)
    | cast i => exact Or.inr ⟨i, (extend_cell_castSucc T c hc i).symm⟩
  · rintro (hx | ⟨i, rfl⟩)
    · exact ⟨Fin.last k, (extend_cell_last T c hc).trans hx.symm⟩
    · exact ⟨i.castSucc, extend_cell_castSucc T c hc i⟩

/-- Branching: the shape is the shape of the other entries plus the box of the largest one. -/
theorem shape_eq_addCell (T : StdTableau (k + 1)) :
    T.shape = addCell T.restrict.shape (T.cell (Fin.last k)) T.isAddable_last := by
  have h := shape_extend T.restrict (T.cell (Fin.last k)) T.isAddable_last
  rwa [extend_restrict] at h

/-- The shape of the other entries is the shape minus the box of the largest entry. -/
theorem restrict_shape_cells (T : StdTableau (k + 1)) :
    T.restrict.shape.cells = T.shape.cells.erase (T.cell (Fin.last k)) := by
  have hc : T.cell (Fin.last k) ∉ T.restrict.shape.cells := T.isAddable_last.1
  rw [T.shape_eq_addCell, addCell_cells, Finset.erase_insert hc]

@[simp] theorem contentVec_restrict (T : StdTableau (k + 1)) (i : Fin k) :
    T.restrict.contentVec i = T.contentVec i.castSucc := rfl

@[simp] theorem contentVec_extend_castSucc (T : StdTableau k) (c : ℕ × ℕ)
    (hc : IsAddable T.shape c) (i : Fin k) :
    (T.extend c hc).contentVec i.castSucc = T.contentVec i := by
  simp [contentVec]

@[simp] theorem contentVec_extend_last (T : StdTableau k) (c : ℕ × ℕ)
    (hc : IsAddable T.shape c) : (T.extend c hc).contentVec (Fin.last k) = content c := by
  simp [contentVec]

/-! #### The empty tableau -/

/-- The empty tableau. -/
def empty : StdTableau 0 where
  cell := Fin.elim0
  cell_injective := by
    intro i
    exact Fin.elim0 i
  exists_le := by
    intro i
    exact Fin.elim0 i

theorem eq_empty (T : StdTableau 0) : T = empty :=
  StdTableau.ext (funext fun i => Fin.elim0 i)

@[simp] theorem shape_empty : empty.shape = ⊥ := by
  rw [shape, diag_zero]

end StdTableau

end PBT
end Indefinite
