import Indefinite.PBTTableaux
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Relation

/-!
# PBT track: admissible transpositions of standard tableaux (module `PBTTableauxMoves`)

* **Plan.** Tier C outline, Part 5.11, row `PBTTableauxMoves` ("admissible
  transpositions; standard tableaux of one shape are connected"), for the external results X1
  (one-sided PBT spectrum, `PortBound`) and X2 (two-sided, `PortBoundTwoSided`) of Part 6, along
  the Okounkov–Vershik route.  It replaces the tableau part (connectivity under admissible
  transpositions) of `LAppOVSpectrum1..3` in the `LAppYoung*` track (lower-bound appendix outline,
  Part 3 item E1 and §5.1).  Imports only `PBTTableaux` (and Mathlib).
* **Consumer.** `PBTContentVectors2` ("realised weights are closed under admissible moves; all
  tableaux of a realised shape occur"): `contentVec_mem_of_shape_eq` (for a set of weights closed
  under the swaps of `PBTWeightsLocal`) and the general `induction_on_moves`; the conversion
  between weights and moves is `admissible_iff_cast_contentVec` / `exists_contentVec_swap`.
  Later `PBTShapeProjections` (the span of the Gelfand–Tsetlin vectors of one shape is stable
  under `s_a`: `shape_swap`, `contentVec_swap`, and `contentVec_of_not_admissible` for the pairs
  where `s_a` acts by `±1`).
* **Paper.** Appendix C (`sections/locations.tex`), subsection "How many Bell pairs can share a
  register?" (`app:port`), bound `eq:portbound`, citing Christandl et al. (CMP 2021,
  Lemmas 3.6–3.7): "on each Young diagram the sum acts by the total content".  In the
  Okounkov–Vershik proof of this content rule one needs that, together with one standard tableau
  of a shape, *every* standard tableau of that shape labels a Jucys–Murphy weight of the
  representation.  The weights are closed under the swaps `s_a` whose values do not differ by
  `±1` (`PBTWeightsLocal`); this module supplies the combinatorial half: such swaps are exactly
  the admissible transpositions of tableaux, and they connect all standard tableaux of one shape.

## Conventions

* Entries are `0, …, k − 1` and cells are `(row, column)`, as in `PBTTableaux`.  The Coxeter
  generator `s_i = (i, i + 1)` of the paper and of Okounkov–Vershik is `Equiv.swap a b` with
  `(b : ℕ) = a + 1` (0-based, as in `PBTGroupAlgebra`); for `T : StdTableau (n + 1)` and
  `i : Fin n` take `a = i.castSucc`, `b = i.succ`.
* `T.Admissible a b`: `b = a + 1`, and the cells of `a` and `b` lie in different rows and in
  different columns.  Then `T.swap a b h`, with cells `T.cell ∘ Equiv.swap a b`, is again
  standard (`Admissible.exists_le_swap`), of the same shape (`shape_swap`), with content vector
  `T.contentVec ∘ Equiv.swap a b` (`contentVec_swap`, by `rfl`).
* `admissible_iff_contentVec`: for `b = a + 1` the transposition is admissible iff the contents
  of `a` and `b` do not differ by `±1`.  Otherwise the cell of `b` lies directly right of or
  directly below the cell of `a` (`cell_eq_of_not_admissible`), and the contents differ by
  exactly `+1` or `−1` (`contentVec_of_not_admissible`).  Consecutive contents never coincide
  (`contentVec_ne_of_adj`), and admissible ones differ by at least `2`
  (`Admissible.contentVec_gap`).
* `Move T T'`: `T'` is `T.swap a b h` for some admissible `(a, b)`.  It is symmetric
  (`Move.symm`) and preserves the shape (`Move.shape_eq`).

## Main results

* `reflTransGen_move_of_shape_eq` (**connectedness**): two standard tableaux of the same shape
  are joined by a chain of admissible transpositions; with `shape_eq_of_reflTransGen` this is
  `shape_eq_iff_reflTransGen_move`.
* `induction_on_moves`: a property of tableaux that is preserved by admissible transpositions
  and holds for one tableau holds for every tableau of the same shape.
* `contentVec_mem_of_shape_eq`: a set `W` of vectors (in a ring of characteristic zero) that is
  closed under swapping adjacent values that do not differ by `0` or `±1` and contains the content
  vector of `T` contains the content vector of every standard tableau of the shape of `T`.

## Proof route of the connectedness (induction on `k`)

Let `T, T'` have the same shape and let `c` be the cell of the largest entry of `T'`; no cell of
the shape lies right of or below `c` (`PBTTableauxMovesAux.cell_last_right_not_mem`,
`cell_last_down_not_mem`).  If `j` sits in `c` in `T` and `j` is not the largest entry, the
transposition of `j` and `j + 1` is admissible (the cell of `j + 1` is neither right of nor
below `c`, and not above or left of it by standardness); repeating moves the largest entry of
`T` into `c` (`exists_reflTransGen_move_cell_last`).  The restrictions of the two tableaux then
have the same shape (`PBTTableauxMovesAux.restrict_shape_eq`), so they are connected by
induction, and moves of the restrictions lift to moves of the extensions by the same cell `c`
(`move_extend`, `reflTransGen_move_extend`).
-/

namespace Indefinite
namespace PBT

/-! ### A Young-diagram fact: addable cells are far apart in content -/

namespace PBTTableauxMovesAux

/-- Two distinct cells addable to the same diagram have contents at least `2` apart.  (Two
addable cells never share a row or a column.  If `c` lies in an earlier row than `d`
(`c.1 < d.1`), the cell above `d` lies in `μ` while `c` does not, so `c.2 > d.2` and
`content c ≥ content d + 2`.) -/
theorem content_gap_of_isAddable {μ : YoungDiagram} {c d : ℕ × ℕ} (hc : IsAddable μ c)
    (hd : IsAddable μ d) (hne : c ≠ d) :
    content c + 2 ≤ content d ∨ content d + 2 ≤ content c := by
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d1, d2⟩ := d
  obtain ⟨hcn, hcu, hcl⟩ := hc
  obtain ⟨hdn, hdu, hdl⟩ := hd
  dsimp only at hcu hcl hdu hdl
  simp only [content_mk]
  rcases lt_trichotomy c1 d1 with h1 | h1 | h1
  · -- `c` lies in an earlier row: the cell above `d` lies in `μ`, so `d2 < c2`
    rcases hdu with h0 | hup
    · omega
    · have h2 : d2 < c2 := by
        by_contra hle
        exact hcn (μ.up_left_mem (by omega) (by omega) hup)
      right
      omega
  · -- the same row: only possible for `c = d`
    exfalso
    rcases lt_trichotomy c2 d2 with h2 | h2 | h2
    · rcases hdl with h0 | hleft
      · omega
      · exact hcn (μ.up_left_mem (by omega) (by omega) hleft)
    · exact hne (by rw [h1, h2])
    · rcases hcl with h0 | hleft
      · omega
      · exact hdn (μ.up_left_mem (by omega) (by omega) hleft)
  · -- `d` lies in an earlier row: the cell above `c` lies in `μ`, so `c2 < d2`
    rcases hcu with h0 | hup
    · omega
    · have h2 : c2 < d2 := by
        by_contra hle
        exact hdn (μ.up_left_mem (by omega) (by omega) hup)
      left
      omega

end PBTTableauxMovesAux

namespace StdTableau

variable {k : ℕ}

/-! ### Admissible transpositions -/

/-- The transposition of the adjacent entries `a` and `b = a + 1` is *admissible* for `T` if
their cells lie in different rows and in different columns.  Then exchanging the two entries
gives again a standard tableau (`swap`).  In terms of contents: the contents of `a` and `b` do
not differ by `±1` (`admissible_iff_contentVec`). -/
structure Admissible (T : StdTableau k) (a b : Fin k) : Prop where
  /-- `b` is the entry right after `a`. -/
  adj : (b : ℕ) = (a : ℕ) + 1
  /-- The cells of `a` and `b` lie in different rows. -/
  row_ne : (T.cell a).1 ≠ (T.cell b).1
  /-- The cells of `a` and `b` lie in different columns. -/
  col_ne : (T.cell a).2 ≠ (T.cell b).2

instance decidableAdmissible (T : StdTableau k) (a b : Fin k) : Decidable (T.Admissible a b) :=
  decidable_of_iff
    ((b : ℕ) = (a : ℕ) + 1 ∧ (T.cell a).1 ≠ (T.cell b).1 ∧ (T.cell a).2 ≠ (T.cell b).2)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.adj, h.row_ne, h.col_ne⟩⟩

theorem Admissible.lt {T : StdTableau k} {a b : Fin k} (h : T.Admissible a b) : a < b := by
  have := h.adj
  rw [Fin.lt_def]
  omega

theorem Admissible.ne {T : StdTableau k} {a b : Fin k} (h : T.Admissible a b) : a ≠ b :=
  h.lt.ne

/-- For an admissible pair `(a, b)`, the cell of `a` is not weakly up-left of the cell of `b`:
otherwise (rows and columns being different) the left neighbour of the cell of `b` would carry
an entry strictly between `a` and `b = a + 1`. -/
private theorem not_cell_le_of_admissible {T : StdTableau k} {a b : Fin k}
    (h : T.Admissible a b) : ¬ T.cell a ≤ T.cell b := by
  intro hle
  have hab := h.adj
  have hrow := h.row_ne
  have hcol := h.col_ne
  rw [Prod.le_def] at hle
  -- the left neighbour of the cell of `b`
  obtain ⟨j, hj, hjc⟩ := T.exists_le b ((T.cell b).1, (T.cell b).2 - 1)
    (Prod.le_def.mpr ⟨le_rfl, Nat.sub_le _ _⟩)
  have haj : a ≤ j := T.le_of_cell_le (by
    rw [hjc]
    exact Prod.le_def.mpr ⟨hle.1, show (T.cell a).2 ≤ (T.cell b).2 - 1 by omega⟩)
  rw [Fin.le_def] at hj haj
  rcases Nat.lt_or_ge (j : ℕ) b with h1 | h1
  · have hja : j = a := Fin.ext (by omega)
    rw [hja] at hjc
    have h2 := congrArg Prod.fst hjc
    have h3 : (T.cell a).1 = (T.cell b).1 := h2
    omega
  · have hjb : j = b := Fin.ext (by omega)
    rw [hjb] at hjc
    have h2 := congrArg Prod.snd hjc
    have h3 : (T.cell b).2 = (T.cell b).2 - 1 := h2
    omega

/-- The value of `Equiv.swap a b x`, by cases. -/
private theorem swap_val_cases (a b x : Fin k) :
    ((x : ℕ) = a ∧ ((Equiv.swap a b x : Fin k) : ℕ) = b) ∨
    ((x : ℕ) = b ∧ ((Equiv.swap a b x : Fin k) : ℕ) = a) ∨
    ((x : ℕ) ≠ a ∧ (x : ℕ) ≠ b ∧ ((Equiv.swap a b x : Fin k) : ℕ) = x) := by
  by_cases h1 : x = a
  · left
    rw [h1, Equiv.swap_apply_left]
    exact ⟨rfl, rfl⟩
  · by_cases h2 : x = b
    · right
      left
      rw [h2, Equiv.swap_apply_right]
      exact ⟨rfl, rfl⟩
    · right
      right
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact ⟨fun e => h1 (Fin.ext e), fun e => h2 (Fin.ext e), rfl⟩

/-- **The swapped tableau is standard.**  Every cell weakly up-left of the new cell of `i`
carries a new entry `≤ i`.  The only critical case is `i = a` (new cell `T.cell b`) and the
old entry `a`: its cell is not weakly up-left of `T.cell b`, since otherwise, rows and columns
being different, the left neighbour of `T.cell b` would carry an entry strictly between `a` and
`a + 1`. -/
theorem Admissible.exists_le_swap {T : StdTableau k} {a b : Fin k} (h : T.Admissible a b)
    (i : Fin k) (c : ℕ × ℕ) (hc : c ≤ T.cell (Equiv.swap a b i)) :
    ∃ j, j ≤ i ∧ T.cell (Equiv.swap a b j) = c := by
  obtain ⟨j', hj', hjc⟩ := T.exists_le _ c hc
  refine ⟨Equiv.swap a b j', ?_, by rw [Equiv.swap_apply_self]; exact hjc⟩
  -- the critical case `i = a`, `j' = a` does not occur
  have hcrit : ¬ ((i : ℕ) = a ∧ (j' : ℕ) = a) := by
    rintro ⟨h1, h2⟩
    have hia : i = a := Fin.ext h1
    have hja : j' = a := Fin.ext h2
    rw [hia, Equiv.swap_apply_left] at hc
    rw [hja] at hjc
    rw [← hjc] at hc
    exact not_cell_le_of_admissible h hc
  have hab := h.adj
  rw [Fin.le_def] at hj' ⊢
  rcases swap_val_cases a b i with h1 | h1 | h1 <;>
    rcases swap_val_cases a b j' with h2 | h2 | h2 <;> omega

/-- The admissible transposition `s_a T`: exchange the entries `a` and `b = a + 1` of `T`.  The
new cell of `i` is the old cell of `Equiv.swap a b i`. -/
def swap (T : StdTableau k) (a b : Fin k) (h : T.Admissible a b) : StdTableau k where
  cell i := T.cell (Equiv.swap a b i)
  cell_injective := T.cell_injective.comp (Equiv.swap a b).injective
  exists_le := h.exists_le_swap

@[simp] theorem swap_cell (T : StdTableau k) (a b : Fin k) (h : T.Admissible a b) (i : Fin k) :
    (T.swap a b h).cell i = T.cell (Equiv.swap a b i) := rfl

/-- The content vector of `s_a T` is the content vector of `T` with the entries `a`, `b`
exchanged: the swapped weight of `PBTWeightsLocal`. -/
theorem contentVec_swap (T : StdTableau k) (a b : Fin k) (h : T.Admissible a b) :
    (T.swap a b h).contentVec = T.contentVec ∘ Equiv.swap a b := rfl

@[simp] theorem contentVec_swap_apply (T : StdTableau k) (a b : Fin k) (h : T.Admissible a b)
    (i : Fin k) : (T.swap a b h).contentVec i = T.contentVec (Equiv.swap a b i) := rfl

/-- An admissible transposition keeps the shape (it permutes the cells). -/
@[simp] theorem shape_swap (T : StdTableau k) (a b : Fin k) (h : T.Admissible a b) :
    (T.swap a b h).shape = T.shape := by
  apply YoungDiagram.ext
  ext c
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_shape, mem_shape]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨Equiv.swap a b i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨Equiv.swap a b i, by rw [swap_cell, Equiv.swap_apply_self, hi]⟩

/-- The same transposition is admissible for the swapped tableau. -/
theorem admissible_swap {T : StdTableau k} {a b : Fin k} (h : T.Admissible a b) :
    (T.swap a b h).Admissible a b where
  adj := h.adj
  row_ne := by
    simp only [swap_cell, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact h.row_ne.symm
  col_ne := by
    simp only [swap_cell, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact h.col_ne.symm

/-- Admissible transpositions are involutions. -/
@[simp] theorem swap_swap (T : StdTableau k) (a b : Fin k) (h : T.Admissible a b) :
    (T.swap a b h).swap a b (admissible_swap h) = T := by
  apply StdTableau.ext
  funext i
  simp only [swap_cell, Equiv.swap_apply_self]

end StdTableau

/-! ### Helpers on cells (statements used by the proofs below) -/

namespace PBTTableauxMovesAux

variable {k : ℕ}

/-- For an admissible pair `(a, b)`, the cell of `b` is addable already to the diagram of the
entries `< a` (its upper and left neighbours are not the cell of `a`, which lies in another row
and another column). -/
theorem isAddable_diag_of_admissible {T : StdTableau k} {a b : Fin k}
    (h : T.Admissible a b) : IsAddable (T.diag (a : ℕ)) (T.cell b) := by
  have hadd := T.cell_isAddable b
  rw [h.adj] at hadd
  obtain ⟨hn, hu, hl⟩ := hadd
  -- a cell of `diag (a + 1)` other than the cell of `a` lies in `diag a`
  have hlt : ∀ x, x ∈ T.diag ((a : ℕ) + 1) → x ≠ T.cell a → x ∈ T.diag (a : ℕ) := by
    intro x hx hne
    rw [T.mem_diag] at hx ⊢
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨i, ?_, rfl⟩
    rcases Nat.lt_or_ge (i : ℕ) a with h' | h'
    · exact h'
    · exact absurd (congrArg T.cell (Fin.ext (by omega) : i = a)) hne
  refine ⟨fun hm => hn (T.diag_mono (Nat.le_succ _) hm), ?_, ?_⟩
  · rcases hu with h0 | hu
    · exact Or.inl h0
    · right
      refine hlt _ hu ?_
      intro he
      exact h.col_ne (congrArg Prod.snd he).symm
  · rcases hl with h0 | hl
    · exact Or.inl h0
    · right
      refine hlt _ hl ?_
      intro he
      exact h.row_ne (congrArg Prod.fst he).symm

/-- No cell of the shape lies directly right of the cell of the largest entry. -/
theorem cell_last_right_not_mem (T : StdTableau (k + 1)) :
    ((T.cell (Fin.last k)).1, (T.cell (Fin.last k)).2 + 1) ∉ T.shape := by
  intro hmem
  obtain ⟨j, hj⟩ := T.mem_shape.mp hmem
  have hle : T.cell (Fin.last k) ≤ T.cell j := by
    rw [hj]
    exact Prod.le_def.mpr ⟨le_rfl, Nat.le_succ _⟩
  have hj' : j = Fin.last k := le_antisymm (Fin.le_last j) (T.le_of_cell_le hle)
  rw [hj'] at hj
  have h2 : (T.cell (Fin.last k)).2 = (T.cell (Fin.last k)).2 + 1 := congrArg Prod.snd hj
  omega

/-- No cell of the shape lies directly below the cell of the largest entry. -/
theorem cell_last_down_not_mem (T : StdTableau (k + 1)) :
    ((T.cell (Fin.last k)).1 + 1, (T.cell (Fin.last k)).2) ∉ T.shape := by
  intro hmem
  obtain ⟨j, hj⟩ := T.mem_shape.mp hmem
  have hle : T.cell (Fin.last k) ≤ T.cell j := by
    rw [hj]
    exact Prod.le_def.mpr ⟨Nat.le_succ _, le_rfl⟩
  have hj' : j = Fin.last k := le_antisymm (Fin.le_last j) (T.le_of_cell_le hle)
  rw [hj'] at hj
  have h1 : (T.cell (Fin.last k)).1 = (T.cell (Fin.last k)).1 + 1 := congrArg Prod.fst hj
  omega

/-- Two tableaux of the same shape whose largest entries sit in the same cell have restrictions
of the same shape. -/
theorem restrict_shape_eq {T T' : StdTableau (k + 1)} (hs : T.shape = T'.shape)
    (hl : T.cell (Fin.last k) = T'.cell (Fin.last k)) :
    T.restrict.shape = T'.restrict.shape := by
  apply YoungDiagram.ext
  rw [StdTableau.restrict_shape_cells, StdTableau.restrict_shape_cells, hs, hl]

end PBTTableauxMovesAux

namespace StdTableau

variable {k : ℕ}

/-! ### Admissibility in terms of contents -/

/-- The contents of an admissible pair differ by at least `2` (both cells are addable to the
diagram of the entries `< a`, `PBTTableauxMovesAux.content_gap_of_isAddable`). -/
theorem Admissible.contentVec_gap {T : StdTableau k} {a b : Fin k} (h : T.Admissible a b) :
    T.contentVec a + 2 ≤ T.contentVec b ∨ T.contentVec b + 2 ≤ T.contentVec a :=
  PBTTableauxMovesAux.content_gap_of_isAddable (T.cell_isAddable a)
    (PBTTableauxMovesAux.isAddable_diag_of_admissible h) (fun he => h.ne (T.cell_injective he))

/-- **Non-admissible adjacent pairs.**  If the transposition of `a` and `b = a + 1` is not
admissible, the cell of `b` lies directly right of the cell of `a` (same row) or directly below
it (same column). -/
theorem cell_eq_of_not_admissible (T : StdTableau k) {a b : Fin k}
    (hab : (b : ℕ) = (a : ℕ) + 1) (h : ¬ T.Admissible a b) :
    T.cell b = ((T.cell a).1, (T.cell a).2 + 1) ∨ T.cell b = ((T.cell a).1 + 1, (T.cell a).2) := by
  have hba : ¬ b ≤ a := by
    rw [Fin.le_def]
    omega
  -- no entry lies strictly between `a` and `b`
  have hbetween : ∀ j : Fin k, a ≤ j → j ≤ b → j = a ∨ j = b := by
    intro j h1 h2
    rw [Fin.le_def] at h1 h2
    rcases Nat.lt_or_ge (j : ℕ) b with h3 | h3
    · exact Or.inl (Fin.ext (by omega))
    · exact Or.inr (Fin.ext (by omega))
  have hrc : (T.cell a).1 = (T.cell b).1 ∨ (T.cell a).2 = (T.cell b).2 := by
    by_cases h1 : (T.cell a).1 = (T.cell b).1
    · exact Or.inl h1
    · by_cases h2 : (T.cell a).2 = (T.cell b).2
      · exact Or.inr h2
      · exact (h ⟨hab, h1, h2⟩).elim
  rcases hrc with hrow | hcol
  · -- same row: the cell of `b` lies right of the cell of `a`, and next to it
    left
    have hlt : (T.cell a).2 < (T.cell b).2 := by
      by_contra hn
      exact hba (T.le_of_cell_le (Prod.le_def.mpr ⟨le_of_eq hrow.symm, by omega⟩))
    obtain ⟨j, hj, hjc⟩ := T.exists_le b ((T.cell a).1, (T.cell a).2 + 1)
      (Prod.le_def.mpr ⟨le_of_eq hrow, show (T.cell a).2 + 1 ≤ (T.cell b).2 by omega⟩)
    have haj : a ≤ j := T.le_of_cell_le (by
      rw [hjc]
      exact Prod.le_def.mpr ⟨le_rfl, Nat.le_succ _⟩)
    rcases hbetween j haj hj with hja | hjb
    · rw [hja] at hjc
      have h2 := congrArg Prod.snd hjc
      have h3 : (T.cell a).2 = (T.cell a).2 + 1 := h2
      omega
    · rw [hjb] at hjc
      exact hjc
  · -- same column: the cell of `b` lies below the cell of `a`, and next to it
    right
    have hlt : (T.cell a).1 < (T.cell b).1 := by
      by_contra hn
      exact hba (T.le_of_cell_le (Prod.le_def.mpr ⟨by omega, le_of_eq hcol.symm⟩))
    obtain ⟨j, hj, hjc⟩ := T.exists_le b ((T.cell a).1 + 1, (T.cell a).2)
      (Prod.le_def.mpr ⟨show (T.cell a).1 + 1 ≤ (T.cell b).1 by omega, le_of_eq hcol⟩)
    have haj : a ≤ j := T.le_of_cell_le (by
      rw [hjc]
      exact Prod.le_def.mpr ⟨Nat.le_succ _, le_rfl⟩)
    rcases hbetween j haj hj with hja | hjb
    · rw [hja] at hjc
      have h2 := congrArg Prod.fst hjc
      have h3 : (T.cell a).1 = (T.cell a).1 + 1 := h2
      omega
    · rw [hjb] at hjc
      exact hjc

/-- For a non-admissible adjacent pair the contents differ by exactly `+1` (same row) or `−1`
(same column); on the Gelfand–Tsetlin vector `s_a` then acts by `+1` or `−1`. -/
theorem contentVec_of_not_admissible (T : StdTableau k) {a b : Fin k}
    (hab : (b : ℕ) = (a : ℕ) + 1) (h : ¬ T.Admissible a b) :
    T.contentVec b = T.contentVec a + 1 ∨ T.contentVec b = T.contentVec a - 1 := by
  rcases T.cell_eq_of_not_admissible hab h with he | he
  · left
    simp only [contentVec_apply, he, content]
    omega
  · right
    simp only [contentVec_apply, he, content]
    omega

/-- **Admissibility in terms of contents**: for `b = a + 1`, the transposition is admissible iff
the contents of `a` and `b` do not differ by `±1`. -/
theorem admissible_iff_contentVec (T : StdTableau k) (a b : Fin k) :
    T.Admissible a b ↔ (b : ℕ) = (a : ℕ) + 1 ∧ T.contentVec b ≠ T.contentVec a + 1 ∧
      T.contentVec b ≠ T.contentVec a - 1 := by
  constructor
  · intro h
    refine ⟨h.adj, ?_, ?_⟩ <;> rcases h.contentVec_gap with h2 | h2 <;> omega
  · rintro ⟨hab, h1, h2⟩
    by_contra hn
    rcases T.contentVec_of_not_admissible hab hn with h3 | h3
    · exact h1 h3
    · exact h2 h3

/-- `admissible_iff_contentVec` with the contents cast to a ring of characteristic zero (the
Jucys–Murphy weights are complex). -/
theorem admissible_iff_cast_contentVec {R : Type*} [Ring R] [CharZero R] (T : StdTableau k)
    (a b : Fin k) :
    T.Admissible a b ↔ (b : ℕ) = (a : ℕ) + 1 ∧ (T.contentVec b : R) ≠ T.contentVec a + 1 ∧
      (T.contentVec b : R) ≠ T.contentVec a - 1 := by
  rw [admissible_iff_contentVec]
  have e1 : (T.contentVec b : R) = T.contentVec a + 1 ↔ T.contentVec b = T.contentVec a + 1 :=
    ⟨fun he => by exact_mod_cast he, fun he => by exact_mod_cast he⟩
  have e2 : (T.contentVec b : R) = T.contentVec a - 1 ↔ T.contentVec b = T.contentVec a - 1 :=
    ⟨fun he => by exact_mod_cast he, fun he => by exact_mod_cast he⟩
  simp only [ne_eq, e1, e2]

/-- Consecutive entries never have equal contents (the tableau form of `a_{i+1} ≠ a_i`). -/
theorem contentVec_ne_of_adj (T : StdTableau k) {a b : Fin k} (hab : (b : ℕ) = (a : ℕ) + 1) :
    T.contentVec b ≠ T.contentVec a := by
  by_cases h : T.Admissible a b
  · rcases h.contentVec_gap with h2 | h2 <;> omega
  · rcases T.contentVec_of_not_admissible hab h with h2 | h2 <;> omega

/-- If the contents of the adjacent entries `a`, `b = a + 1` (cast to a ring of characteristic
zero) do not differ by `±1`, the swapped content vector is the content vector of a standard
tableau of the same shape, namely `T.swap a b _`. -/
theorem exists_contentVec_swap {R : Type*} [Ring R] [CharZero R] (T : StdTableau k)
    {a b : Fin k} (hab : (b : ℕ) = (a : ℕ) + 1) (h1 : (T.contentVec b : R) ≠ T.contentVec a + 1)
    (h2 : (T.contentVec b : R) ≠ T.contentVec a - 1) :
    ∃ T' : StdTableau k, T'.shape = T.shape ∧ T'.contentVec = T.contentVec ∘ Equiv.swap a b :=
  have h := (admissible_iff_cast_contentVec (R := R) T a b).mpr ⟨hab, h1, h2⟩
  ⟨T.swap a b h, T.shape_swap a b h, rfl⟩

/-! ### Moves -/

/-- One admissible move: `T'` arises from `T` by an admissible transposition. -/
def Move (T T' : StdTableau k) : Prop :=
  ∃ (a b : Fin k) (h : T.Admissible a b), T.swap a b h = T'

theorem Move.symm {T T' : StdTableau k} (hm : Move T T') : Move T' T := by
  obtain ⟨a, b, h, rfl⟩ := hm
  exact ⟨a, b, admissible_swap h, T.swap_swap a b h⟩

theorem Move.shape_eq {T T' : StdTableau k} (hm : Move T T') : T.shape = T'.shape := by
  obtain ⟨a, b, h, rfl⟩ := hm
  exact (T.shape_swap a b h).symm

/-- Chains of moves preserve the shape. -/
theorem shape_eq_of_reflTransGen {T T' : StdTableau k} (hm : Relation.ReflTransGen Move T T') :
    T.shape = T'.shape := by
  induction hm with
  | refl => rfl
  | tail _ hUV ih => exact ih.trans hUV.shape_eq

/-- **Moves lift along `extend`**: if `T'` is a move of `T`, adding the same new largest entry in
the same cell `c` to both gives a move (the transposition of `a.castSucc` and `b.castSucc`). -/
theorem move_extend {T T' : StdTableau k} (hm : Move T T') {c : ℕ × ℕ}
    (hc : IsAddable T.shape c) (hc' : IsAddable T'.shape c) :
    Move (T.extend c hc) (T'.extend c hc') := by
  obtain ⟨a, b, h, rfl⟩ := hm
  have h' : (T.extend c hc).Admissible a.castSucc b.castSucc := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.val_castSucc, Fin.val_castSucc]
      exact h.adj
    · rw [extend_cell_castSucc, extend_cell_castSucc]
      exact h.row_ne
    · rw [extend_cell_castSucc, extend_cell_castSucc]
      exact h.col_ne
  refine ⟨a.castSucc, b.castSucc, h', ?_⟩
  apply StdTableau.ext
  funext i
  cases i using Fin.lastCases with
  | last =>
    rw [swap_cell, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm
      (Fin.castSucc_ne_last b).symm, extend_cell_last, extend_cell_last]
  | cast i =>
    rw [swap_cell, (Fin.castSucc_injective k).swap_apply, extend_cell_castSucc,
      extend_cell_castSucc, swap_cell]

/-- Chains of moves lift along `extend` by a common cell. -/
theorem reflTransGen_move_extend {T T' : StdTableau k} (hm : Relation.ReflTransGen Move T T')
    {c : ℕ × ℕ} (hc : IsAddable T.shape c) (hc' : IsAddable T'.shape c) :
    Relation.ReflTransGen Move (T.extend c hc) (T'.extend c hc') := by
  revert hc'
  induction hm with
  | refl => intro hc'; exact Relation.ReflTransGen.refl
  | @tail U V hTU hUV ih =>
    intro hc'
    have hU : IsAddable U.shape c := by
      rw [← shape_eq_of_reflTransGen hTU]
      exact hc
    exact (ih hU).tail (move_extend hUV hU hc')

/-- If `j` sits in a cell with no cell of the shape directly right of it or directly below it,
the transposition of `j` and `b = j + 1` is admissible: the cell of `b` is not weakly up-left of
the cell of `j` (standardness), and a cell in the same row further right (in the same column
further down) would force the right (lower) neighbour of the cell of `j` into the shape. -/
private theorem admissible_of_corner (T : StdTableau k) {j b : Fin k}
    (hjb : (b : ℕ) = (j : ℕ) + 1) (hr : ((T.cell j).1, (T.cell j).2 + 1) ∉ T.shape)
    (hd : ((T.cell j).1 + 1, (T.cell j).2) ∉ T.shape) : T.Admissible j b := by
  have hbj : ¬ b ≤ j := by
    rw [Fin.le_def]
    omega
  have hmem : ((T.cell b).1, (T.cell b).2) ∈ T.shape := T.cell_mem_shape b
  refine ⟨hjb, ?_, ?_⟩
  · intro hrow
    rcases Nat.lt_or_ge (T.cell j).2 (T.cell b).2 with h1 | h1
    · exact hr (T.shape.up_left_mem (le_of_eq hrow) (by omega) hmem)
    · exact hbj (T.le_of_cell_le (Prod.le_def.mpr ⟨le_of_eq hrow.symm, h1⟩))
  · intro hcol
    rcases Nat.lt_or_ge (T.cell j).1 (T.cell b).1 with h1 | h1
    · exact hd (T.shape.up_left_mem (by omega) (le_of_eq hcol) hmem)
    · exact hbj (T.le_of_cell_le (Prod.le_def.mpr ⟨h1, le_of_eq hcol.symm⟩))

/-- The induction behind `exists_reflTransGen_move_cell_last`, on the distance `n = k − j`
of the entry `j` in the corner cell from the largest entry `k`. -/
private theorem exists_reflTransGen_move_cell_last_aux (n : ℕ) :
    ∀ (T : StdTableau (k + 1)) (j : Fin (k + 1)), k - (j : ℕ) = n →
      ((T.cell j).1, (T.cell j).2 + 1) ∉ T.shape → ((T.cell j).1 + 1, (T.cell j).2) ∉ T.shape →
      ∃ T' : StdTableau (k + 1), Relation.ReflTransGen Move T T' ∧
        T'.cell (Fin.last k) = T.cell j := by
  induction n with
  | zero =>
    intro T j hn _ _
    have hj : j = Fin.last k := Fin.ext (by
      have := j.isLt
      rw [Fin.val_last]
      omega)
    exact ⟨T, Relation.ReflTransGen.refl, by rw [hj]⟩
  | succ n ih =>
    intro T j hn hr hd
    obtain ⟨b, hb⟩ : ∃ b : Fin (k + 1), (b : ℕ) = (j : ℕ) + 1 :=
      ⟨⟨(j : ℕ) + 1, by omega⟩, rfl⟩
    have hadm : T.Admissible j b := admissible_of_corner T hb hr hd
    have hcb : (T.swap j b hadm).cell b = T.cell j := by
      rw [swap_cell, Equiv.swap_apply_right]
    obtain ⟨T', hT', hT'c⟩ := ih (T.swap j b hadm) b (by omega)
      (by rw [hcb, shape_swap]; exact hr) (by rw [hcb, shape_swap]; exact hd)
    have hmove : Move T (T.swap j b hadm) := ⟨j, b, hadm, rfl⟩
    exact ⟨T', Relation.ReflTransGen.head hmove hT', hT'c.trans hcb⟩

/-- **Moving a corner entry to the end.**  If `c` is a cell of the shape with no cell of the
shape directly right of it or directly below it, a chain of admissible transpositions moves the
largest entry into `c`.  (If `j < k` sits in `c`, the transposition of `j` and `j + 1` is
admissible: the cell of `j + 1` is not right of or below `c` since those cells are not in the
shape, and not left of or above `c` by standardness.) -/
theorem exists_reflTransGen_move_cell_last (T : StdTableau (k + 1)) {c : ℕ × ℕ}
    (hc : c ∈ T.shape) (hr : (c.1, c.2 + 1) ∉ T.shape) (hd : (c.1 + 1, c.2) ∉ T.shape) :
    ∃ T' : StdTableau (k + 1), Relation.ReflTransGen Move T T' ∧ T'.cell (Fin.last k) = c := by
  obtain ⟨j, rfl⟩ := T.mem_shape.mp hc
  exact exists_reflTransGen_move_cell_last_aux _ T j rfl hr hd

/-- **Connectedness**: two standard tableaux of the same shape are joined by a chain of
admissible transpositions.  (Induction on `k`; see the module docstring.) -/
theorem reflTransGen_move_of_shape_eq {T T' : StdTableau k} (h : T.shape = T'.shape) :
    Relation.ReflTransGen Move T T' := by
  induction k with
  | zero =>
    obtain rfl : T = T' := (eq_empty T).trans (eq_empty T').symm
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    -- move the largest entry of `T` into the cell of the largest entry of `T'`
    have hcT : T'.cell (Fin.last k) ∈ T.shape := by
      rw [h]
      exact T'.cell_mem_shape _
    have hr : ((T'.cell (Fin.last k)).1, (T'.cell (Fin.last k)).2 + 1) ∉ T.shape := by
      rw [h]
      exact PBTTableauxMovesAux.cell_last_right_not_mem T'
    have hd : ((T'.cell (Fin.last k)).1 + 1, (T'.cell (Fin.last k)).2) ∉ T.shape := by
      rw [h]
      exact PBTTableauxMovesAux.cell_last_down_not_mem T'
    obtain ⟨T₁, hT₁, hl⟩ := exists_reflTransGen_move_cell_last T hcT hr hd
    have hs₁ : T₁.shape = T'.shape := (shape_eq_of_reflTransGen hT₁).symm.trans h
    -- connect the restrictions by induction and lift the chain
    have hres : Relation.ReflTransGen Move T₁.restrict T'.restrict := by
      apply ih
      exact PBTTableauxMovesAux.restrict_shape_eq hs₁ hl
    have hc₁ : IsAddable T₁.restrict.shape (T'.cell (Fin.last k)) := by
      rw [← hl]
      exact T₁.isAddable_last
    have hext := reflTransGen_move_extend hres hc₁ T'.isAddable_last
    have e1 : T₁.restrict.extend (T'.cell (Fin.last k)) hc₁ = T₁ := by
      apply StdTableau.ext
      funext i
      cases i using Fin.lastCases with
      | last => rw [extend_cell_last, hl]
      | cast i => rw [extend_cell_castSucc, restrict_cell]
    rw [e1, T'.extend_restrict] at hext
    exact hT₁.trans hext

/-- Two standard tableaux have the same shape iff they are joined by admissible
transpositions. -/
theorem shape_eq_iff_reflTransGen_move {T T' : StdTableau k} :
    T.shape = T'.shape ↔ Relation.ReflTransGen Move T T' :=
  ⟨reflTransGen_move_of_shape_eq, shape_eq_of_reflTransGen⟩

/-- **Induction along admissible transpositions**: a property preserved by every admissible
transposition that holds for one standard tableau holds for every standard tableau of the same
shape. -/
theorem induction_on_moves {P : StdTableau k → Prop}
    (hP : ∀ (T : StdTableau k) (a b : Fin k) (h : T.Admissible a b), P T → P (T.swap a b h))
    {T T' : StdTableau k} (hs : T.shape = T'.shape) (hT : P T) : P T' := by
  have hm := reflTransGen_move_of_shape_eq hs
  clear hs
  induction hm with
  | refl => exact hT
  | tail _ hUV ih =>
    obtain ⟨a, b, h, rfl⟩ := hUV
    exact hP _ a b h ih

/-- **All tableaux of a realised shape occur** (the form used by `PBTContentVectors2`).  Let `W`
be a set of vectors in a ring of characteristic zero that is closed under exchanging adjacent
values `α a`, `α b` (`b = a + 1`) that differ and do not differ by `±1` — the realised
Jucys–Murphy weights (`PBTWeightsLocal`).  If `W` contains the content vector of `T`, it
contains the content vector of every standard tableau of the shape of `T`. -/
theorem contentVec_mem_of_shape_eq {R : Type*} [Ring R] [CharZero R] (W : Set (Fin k → R))
    (hW : ∀ α ∈ W, ∀ a b : Fin k, (b : ℕ) = (a : ℕ) + 1 → α b ≠ α a → α b ≠ α a + 1 →
      α b ≠ α a - 1 → α ∘ Equiv.swap a b ∈ W)
    {T T' : StdTableau k} (hs : T.shape = T'.shape)
    (hT : (fun i => (T.contentVec i : R)) ∈ W) : (fun i => (T'.contentVec i : R)) ∈ W := by
  refine induction_on_moves (P := fun U : StdTableau k => (fun i => (U.contentVec i : R)) ∈ W)
    (fun U a b h hU => ?_) hs hT
  obtain ⟨-, h1, h2⟩ := (admissible_iff_cast_contentVec (R := R) U a b).mp h
  have h0 : (U.contentVec b : R) ≠ U.contentVec a := by
    exact_mod_cast U.contentVec_ne_of_adj h.adj
  exact hW _ hU a b h.adj h0 h1 h2

end StdTableau

end PBT
end Indefinite
