import Indefinite.PBTTableauxA

/-!
# PBT track: standard tableaux and contents (module `PBTTableaux`)

* **Plan.** Tier C outline, Part 5.11, row `PBTTableaux` ("standard tableaux as chains
  of diagrams; contents; addable boxes; max content of an addable box `≤ λ₁`, min `≥ −ℓ(λ)`"),
  for the external results X1 (one-sided PBT spectrum, `PortBound`) and X2 (two-sided,
  `PortBoundTwoSided`) of Part 6, along the Okounkov–Vershik route.  It replaces
  `LAppYoungShapes` and `LAppYoungStdTableaux` of the `LAppYoung*` track
  (lower-bound appendix outline, Part 3 item E1 and §5.1).  Consumers: `PBTTableauxMoves`
  (admissible transpositions, connectedness) and `PBTContentVectors` (every Jucys–Murphy weight is
  a content vector); later `PBTShapeProjections`, `PBTInduced`, `PBTFirstRow`, `PBTPortBound`,
  `PBTTwoSided`.
* **Paper.** Appendix C (`sections/locations.tex`), subsection "How many Bell pairs can share a
  register?" (`app:port`), bound `eq:portbound`, citing Christandl et al. (CMP 2021,
  Lemmas 3.6–3.7): on each Young diagram the transposition class sum acts by the total content;
  branching adds one box; its content is at most the first row (and at least minus the first
  column) of the remaining sites' diagram.

The definitions (contents, addable cells, `StdTableau`, the chain `diag`, `contentVec`,
`restrict`, `extend`) and the content bounds are in `Indefinite.PBTTableauxA`, imported here.
This file adds:

* `contentVec_injective`: the content vector determines the tableau (so a Jucys–Murphy weight
  determines its shape);
* `obstruction_of_not_addable`: the combinatorial input of the Okounkov–Vershik theorem
  "every weight is a content vector" — if `a` is not the content of a box addable to the shape
  of `T`, the content vector of `T` followed by `a` contains a pattern that the local weight
  lemmas (`PBTWeightsLocal`) exclude after admissible moves;
* `exists_extension`, `exists_firstRow`, `exists_firstCol`, `exists_shape`: every partial
  tableau extends to every larger shape; in particular each shape `μ` has a standard tableau whose
  first `a ≤ α₁` entries fill the first row (or whose first `a ≤ ℓ(μ)` entries fill the first
  column), as `PBTFirstRow` needs for the symmetrisers (antisymmetrisers);
* `shapes k`, the finite set of diagrams with `k` cells.
-/

namespace Indefinite
namespace PBT
namespace StdTableau

variable {k : ℕ}

/-! ### The content vector determines the tableau -/

/-- **The content vector determines the tableau**: by induction on `k`, the largest entry sits in
the unique cell of its content addable to the shape of the other entries
(`IsAddable.eq_of_content_eq`). -/
theorem contentVec_injective : Function.Injective (contentVec : StdTableau k → Fin k → ℤ) := by
  induction k with
  | zero =>
    intro T T' _
    rw [eq_empty T, eq_empty T']
  | succ k ih =>
    intro T T' h
    have hr : T.restrict = T'.restrict := by
      apply ih
      funext i
      exact congrFun h i.castSucc
    have hlast : T.cell (Fin.last k) = T'.cell (Fin.last k) := by
      have h2 := T'.isAddable_last
      rw [← hr] at h2
      exact IsAddable.eq_of_content_eq T.isAddable_last h2 (congrFun h (Fin.last k))
    apply StdTableau.ext
    funext i
    cases i using Fin.lastCases with
    | last => exact hlast
    | cast i => exact congrFun (congrArg StdTableau.cell hr) i

/-! ### The combinatorial input of the spectrum theorem -/

/-- Integer obstruction lemma, when `m` occurs in the content vector: let `p` be the last entry
of content `m`, in the cell `(u, v)`.  The next cell `(u + 1, v + 1)` of the diagonal is missing
and not addable, so the cell `(u + 1, v)` below `p` or the cell `(u, v + 1)` right of `p` is
missing; the first case gives pattern 2, the second pattern 3. -/
private theorem obstruction_occurs (T : StdTableau k) (m : ℤ)
    (ha : ∀ c, IsAddable T.shape c → content c ≠ m) (hex : ∃ i, T.contentVec i = m) :
    (∃ p, T.contentVec p = m ∧ (∀ i, p < i → T.contentVec i ≠ m) ∧
        (∀ i, p < i → T.contentVec i ≠ m - 1) ∧
        ∀ i j, p < i → p < j → T.contentVec i = m + 1 → T.contentVec j = m + 1 → i = j) ∨
    (∃ p, T.contentVec p = m ∧ (∀ i, p < i → T.contentVec i ≠ m) ∧
        (∀ i, p < i → T.contentVec i ≠ m + 1) ∧
        ∀ i j, p < i → p < j → T.contentVec i = m - 1 → T.contentVec j = m - 1 → i = j) := by
  obtain ⟨p, hpS, hpmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun i => T.contentVec i = m) id
    (by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  have hpm : T.contentVec p = m := (Finset.mem_filter.mp hpS).2
  have hmax : ∀ i, T.contentVec i = m → i ≤ p := fun i hi =>
    hpmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hafter : ∀ i, p < i → T.contentVec i ≠ m := fun i hi he =>
    absurd (hmax i he) (not_le.mpr hi)
  have hcv : ∀ i t w, T.cell i = (t, w) → T.contentVec i = (w : ℤ) - t := by
    intro i t w h
    rw [contentVec_apply, h, content_mk]
  have hmem : ∀ i t w, T.cell i = (t, w) → (t, w) ∈ T.shape := by
    intro i t w h
    rw [← h]
    exact T.cell_mem_shape i
  rcases hcp : T.cell p with ⟨u, v⟩
  have hpm' : (v : ℤ) - u = m := by
    rw [← hcv p u v hcp]
    exact hpm
  have hle_p : ∀ i t w, T.cell i = (t, w) → t ≤ u → w ≤ v → i ≤ p := by
    intro i t w h h1 h2
    apply T.le_of_cell_le
    rw [h, hcp]
    exact Prod.mk_le_mk.mpr ⟨h1, h2⟩
  have hdiag : (u + 1, v + 1) ∉ T.shape := by
    intro hm
    obtain ⟨q, hq⟩ := T.mem_shape.mp hm
    have hqm : T.contentVec q = m := by
      rw [hcv q _ _ hq]
      push_cast
      omega
    have hqp : q ≤ p := hmax q hqm
    have hpq : p ≤ q := T.le_of_cell_le (by
      rw [hcp, hq]
      exact Prod.mk_le_mk.mpr ⟨Nat.le_succ u, Nat.le_succ v⟩)
    have hcc : T.cell p = T.cell q := by rw [le_antisymm hpq hqp]
    rw [hcp, hq, Prod.mk.injEq] at hcc
    omega
  have hnadd : ¬ IsAddable T.shape (u + 1, v + 1) := fun h =>
    ha _ h (by
      rw [content_mk]
      push_cast
      omega)
  have hor : (u + 1, v) ∉ T.shape ∨ (u, v + 1) ∉ T.shape := by
    by_cases h1 : (u + 1, v) ∈ T.shape
    · by_cases h2 : (u, v + 1) ∈ T.shape
      · exact (hnadd ⟨hdiag, Or.inr (by simpa using h2), Or.inr (by simpa using h1)⟩).elim
      · exact Or.inr h2
    · exact Or.inl h1
  rcases hor with hbelow | hright
  · -- the cell below `p` is missing
    left
    refine ⟨p, hpm, hafter, ?_, ?_⟩
    · intro i hi he
      rcases hci : T.cell i with ⟨t, w⟩
      have hw := hcv i t w hci
      rw [he] at hw
      by_cases ht : u + 1 ≤ t
      · exact hbelow (T.shape.up_left_mem ht (by omega) (hmem i t w hci))
      · exact absurd (hle_p i t w hci (by omega) (by omega)) (not_le.mpr hi)
    · have key : ∀ l, p < l → T.contentVec l = m + 1 → T.cell l = (u, v + 1) := by
        intro l hl he
        rcases hcl : T.cell l with ⟨t, w⟩
        have hw := hcv l t w hcl
        rw [he] at hw
        by_cases ht : u + 1 ≤ t
        · exact (hbelow (T.shape.up_left_mem ht (by omega) (hmem l t w hcl))).elim
        · by_cases ht' : t + 1 ≤ u
          · exact absurd (hle_p l t w hcl (by omega) (by omega)) (not_le.mpr hl)
          · rw [Prod.mk.injEq]
            exact ⟨by omega, by omega⟩
      intro i j hi hj he1 he2
      exact T.cell_injective ((key i hi he1).trans (key j hj he2).symm)
  · -- the cell right of `p` is missing
    right
    refine ⟨p, hpm, hafter, ?_, ?_⟩
    · intro i hi he
      rcases hci : T.cell i with ⟨t, w⟩
      have hw := hcv i t w hci
      rw [he] at hw
      by_cases hw' : v + 1 ≤ w
      · exact hright (T.shape.up_left_mem (by omega) hw' (hmem i t w hci))
      · exact absurd (hle_p i t w hci (by omega) (by omega)) (not_le.mpr hi)
    · have key : ∀ l, p < l → T.contentVec l = m - 1 → T.cell l = (u + 1, v) := by
        intro l hl he
        rcases hcl : T.cell l with ⟨t, w⟩
        have hw := hcv l t w hcl
        rw [he] at hw
        by_cases hw' : v + 1 ≤ w
        · exact (hright (T.shape.up_left_mem (by omega) hw' (hmem l t w hcl))).elim
        · by_cases hw'' : w + 1 ≤ v
          · exact absurd (hle_p l t w hcl (by omega) (by omega)) (not_le.mpr hl)
          · rw [Prod.mk.injEq]
            exact ⟨by omega, by omega⟩
      intro i j hi hj he1 he2
      exact T.cell_injective ((key i hi he1).trans (key j hj he2).symm)

/-- Integer obstruction lemma, when `m` does not occur in the content vector: then `m ≠ 0`
(the corner is in the shape or addable), and the first cell `(0, n)` (or `(n, 0)`) of the
diagonal `m` is missing and not addable, so the first row (column) is shorter than `n − 1`: all
contents are `< m − 1` (or `> m + 1`). -/
private theorem obstruction_absent (T : StdTableau k) (m : ℤ)
    (ha : ∀ c, IsAddable T.shape c → content c ≠ m) (hex : ∀ i, T.contentVec i ≠ m) :
    m ≠ 0 ∧ ∀ i, T.contentVec i ≠ m - 1 ∧ T.contentVec i ≠ m ∧ T.contentVec i ≠ m + 1 := by
  have hnot : ∀ x : ℕ × ℕ, content x = m → x ∉ T.shape := by
    intro x hx hm
    obtain ⟨i, rfl⟩ := T.mem_shape.mp hm
    exact hex i hx
  have hcv : ∀ i t w, T.cell i = (t, w) → T.contentVec i = (w : ℤ) - t := by
    intro i t w h
    rw [contentVec_apply, h, content_mk]
  have hmem : ∀ i t w, T.cell i = (t, w) → (t, w) ∈ T.shape := by
    intro i t w h
    rw [← h]
    exact T.cell_mem_shape i
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact ha (0, 0) ⟨hnot (0, 0) (by simp), Or.inl rfl, Or.inl rfl⟩ (by simp)
  have hfar : ∀ i, T.contentVec i + 1 < m ∨ m + 1 < T.contentVec i := by
    intro i
    rcases hci : T.cell i with ⟨t, w⟩
    rw [hcv i t w hci]
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · -- `m = n > 0`: the first row is shorter than `n − 1`
      have hn : 1 ≤ n := by omega
      have h0n : ((0 : ℕ), n) ∉ T.shape := hnot (0, n) (by simp)
      have h0n1 : ((0 : ℕ), n - 1) ∉ T.shape := by
        intro h
        exact ha (0, n) ⟨h0n, Or.inl rfl, Or.inr h⟩ (by simp)
      have hw : w < n - 1 := by
        by_contra hge
        exact h0n1 (T.shape.up_left_mem (Nat.zero_le t) (by omega) (hmem i t w hci))
      left
      omega
    · -- `m = −n < 0`: the first column is shorter than `n − 1`
      have hn : 1 ≤ n := by omega
      have hn0 : (n, (0 : ℕ)) ∉ T.shape := hnot (n, 0) (by simp)
      have hn1 : (n - 1, (0 : ℕ)) ∉ T.shape := by
        intro h
        exact ha (n, 0) ⟨hn0, Or.inr h, Or.inl rfl⟩ (by simp)
      have ht : t < n - 1 := by
        by_contra hge
        exact hn1 (T.shape.up_left_mem (by omega) (Nat.zero_le w) (hmem i t w hci))
      right
      omega
  refine ⟨hm0, fun i => ⟨?_, hex i, ?_⟩⟩
  · have := hfar i
    omega
  · have := hfar i
    omega

/-- The obstruction lemma for an integer value `m`. -/
private theorem obstruction_int (T : StdTableau k) (m : ℤ)
    (ha : ∀ c, IsAddable T.shape c → content c ≠ m) :
    (m ≠ 0 ∧ ∀ i, T.contentVec i ≠ m - 1 ∧ T.contentVec i ≠ m ∧ T.contentVec i ≠ m + 1) ∨
    (∃ p, T.contentVec p = m ∧ (∀ i, p < i → T.contentVec i ≠ m) ∧
        (∀ i, p < i → T.contentVec i ≠ m - 1) ∧
        ∀ i j, p < i → p < j → T.contentVec i = m + 1 → T.contentVec j = m + 1 → i = j) ∨
    (∃ p, T.contentVec p = m ∧ (∀ i, p < i → T.contentVec i ≠ m) ∧
        (∀ i, p < i → T.contentVec i ≠ m + 1) ∧
        ∀ i j, p < i → p < j → T.contentVec i = m - 1 → T.contentVec j = m - 1 → i = j) := by
  by_cases hex : ∃ i, T.contentVec i = m
  · exact Or.inr (obstruction_occurs T m ha hex)
  · exact Or.inl (obstruction_absent T m ha (fun i hi => hex ⟨i, hi⟩))

/-- **Obstruction lemma** (Okounkov–Vershik, conditions (2) and (3) of the content vectors).
Let `T` be a standard tableau and `a` a value (in a ring of characteristic zero, since the
Jucys–Murphy weights are complex) that is *not* the content of a box addable to the shape of `T`.
Then the content vector `c` of `T` has one of the following patterns:

1. `a ≠ 0`, and none of `a − 1`, `a`, `a + 1` occurs in `c` (then `a` can be moved to the front
   by admissible transpositions, against `a₁ = 0`);
2. `a` occurs, last at position `p`; after `p` the value `a − 1` never occurs and `a + 1` occurs
   at most once (moves then produce `(a, a)` or `(a, a + 1, a)` in adjacent positions);
3. the same as 2 with `a − 1` and `a + 1` exchanged.

For `k = 0` (shape `⊥`, whose only addable box `(0, 0)` has content `0`) the first case holds. -/
theorem obstruction_of_not_addable {R : Type*} [Ring R] [CharZero R] (T : StdTableau k) (a : R)
    (ha : ∀ c, IsAddable T.shape c → (content c : R) ≠ a) :
    (a ≠ 0 ∧ ∀ i, (T.contentVec i : R) ≠ a - 1 ∧ (T.contentVec i : R) ≠ a ∧
        (T.contentVec i : R) ≠ a + 1) ∨
    (∃ p, (T.contentVec p : R) = a ∧ (∀ i, p < i → (T.contentVec i : R) ≠ a) ∧
        (∀ i, p < i → (T.contentVec i : R) ≠ a - 1) ∧
        ∀ i j, p < i → p < j → (T.contentVec i : R) = a + 1 → (T.contentVec j : R) = a + 1 →
          i = j) ∨
    (∃ p, (T.contentVec p : R) = a ∧ (∀ i, p < i → (T.contentVec i : R) ≠ a) ∧
        (∀ i, p < i → (T.contentVec i : R) ≠ a + 1) ∧
        ∀ i j, p < i → p < j → (T.contentVec i : R) = a - 1 → (T.contentVec j : R) = a - 1 →
          i = j) := by
  by_cases hint : ∃ m : ℤ, (m : R) = a
  · obtain ⟨m, rfl⟩ := hint
    have ha' : ∀ c, IsAddable T.shape c → content c ≠ m := fun c hc he => ha c hc (by rw [he])
    have e0 : ∀ x : ℤ, ((x : R) = (m : R) ↔ x = m) := fun x => Int.cast_inj
    have e1 : ∀ x : ℤ, ((x : R) = (m : R) - 1 ↔ x = m - 1) := fun x => by
      have hc : ((m - 1 : ℤ) : R) = (m : R) - 1 := by rw [Int.cast_sub, Int.cast_one]
      rw [← hc, Int.cast_inj]
    have e2 : ∀ x : ℤ, ((x : R) = (m : R) + 1 ↔ x = m + 1) := fun x => by
      have hc : ((m + 1 : ℤ) : R) = (m : R) + 1 := by rw [Int.cast_add, Int.cast_one]
      rw [← hc, Int.cast_inj]
    simp only [ne_eq, e0, e1, e2, Int.cast_eq_zero]
    exact obstruction_int T m ha'
  · -- `a` is not an integer, so neither are `a − 1` and `a + 1`
    left
    have hnot : ∀ x : ℤ, (x : R) ≠ a := fun x hx => hint ⟨x, hx⟩
    refine ⟨fun h0 => hnot 0 (by rw [Int.cast_zero, h0]),
      fun i => ⟨fun he => ?_, hnot _, fun he => ?_⟩⟩
    · apply hnot (T.contentVec i + 1)
      rw [Int.cast_add, Int.cast_one, he, sub_add_cancel]
    · apply hnot (T.contentVec i - 1)
      rw [Int.cast_sub, Int.cast_one, he, add_sub_cancel_right]

/-! ### Existence of standard tableaux of a given shape -/

/-- The one-row tableau: the entry `i` in the cell `(0, i)` (contents `0, 1, …, a − 1`). -/
def oneRow (a : ℕ) : StdTableau a where
  cell i := (0, (i : ℕ))
  cell_injective := by
    intro i j h
    exact Fin.ext (Prod.mk.inj h).2
  exists_le := by
    intro i c hc
    obtain ⟨h1, h2⟩ := Prod.le_def.mp hc
    dsimp only at h1 h2
    refine ⟨⟨c.2, lt_of_le_of_lt h2 i.isLt⟩, Fin.le_def.mpr h2, ?_⟩
    obtain ⟨c1, c2⟩ := c
    dsimp only at h1 ⊢
    rw [Nat.le_zero.mp h1]

/-- The one-column tableau: the entry `i` in the cell `(i, 0)` (contents `0, −1, …, 1 − a`). -/
def oneCol (a : ℕ) : StdTableau a where
  cell i := ((i : ℕ), 0)
  cell_injective := by
    intro i j h
    exact Fin.ext (Prod.mk.inj h).1
  exists_le := by
    intro i c hc
    obtain ⟨h1, h2⟩ := Prod.le_def.mp hc
    dsimp only at h1 h2
    refine ⟨⟨c.1, lt_of_le_of_lt h1 i.isLt⟩, Fin.le_def.mpr h1, ?_⟩
    obtain ⟨c1, c2⟩ := c
    dsimp only at h2 ⊢
    rw [Nat.le_zero.mp h2]

@[simp] theorem oneRow_cell (a : ℕ) (i : Fin a) : (oneRow a).cell i = (0, (i : ℕ)) := rfl

@[simp] theorem oneCol_cell (a : ℕ) (i : Fin a) : (oneCol a).cell i = ((i : ℕ), 0) := rfl

theorem oneRow_shape_le {μ : YoungDiagram} {a : ℕ} (h : a ≤ μ.rowLen 0) :
    (oneRow a).shape ≤ μ := by
  rw [← YoungDiagram.cells_subset_iff]
  intro c hc
  rw [YoungDiagram.mem_cells, mem_shape] at hc
  obtain ⟨i, rfl⟩ := hc
  rw [YoungDiagram.mem_cells, oneRow_cell, YoungDiagram.mem_iff_lt_rowLen]
  exact lt_of_lt_of_le i.isLt h

theorem oneCol_shape_le {μ : YoungDiagram} {a : ℕ} (h : a ≤ μ.colLen 0) :
    (oneCol a).shape ≤ μ := by
  rw [← YoungDiagram.cells_subset_iff]
  intro c hc
  rw [YoungDiagram.mem_cells, mem_shape] at hc
  obtain ⟨i, rfl⟩ := hc
  rw [YoungDiagram.mem_cells, oneCol_cell, YoungDiagram.mem_iff_lt_colLen]
  exact lt_of_lt_of_le i.isLt h

/-- The extension lemma by induction on the number `d` of missing cells: a cell of `μ` outside
the shape with the least `row + column` is addable to the shape. -/
private theorem extension_aux (μ : YoungDiagram) (n : ℕ) (hn : μ.card = n) (d : ℕ) :
    ∀ (k : ℕ) (T : StdTableau k), T.shape ≤ μ → n = k + d →
      ∃ (hk : k ≤ n) (T' : StdTableau n), T'.shape = μ ∧
        ∀ i : Fin k, T'.cell (Fin.castLE hk i) = T.cell i := by
  induction d with
  | zero =>
    intro k T hμ hd
    have hkn : k = n := by omega
    subst hkn
    refine ⟨le_rfl, T, ?_, fun i => rfl⟩
    apply YoungDiagram.ext
    apply Finset.eq_of_subset_of_card_le (YoungDiagram.cells_subset_iff.mpr hμ)
    show μ.card ≤ T.shape.card
    have h1 := T.card_shape
    omega
  | succ d ih =>
    intro k T hμ hd
    have hsub : T.shape.cells ⊆ μ.cells := YoungDiagram.cells_subset_iff.mpr hμ
    have hne : (μ.cells \ T.shape.cells).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub'
      have h1 := Finset.card_le_card hsub'
      have h2 : T.shape.card = k := T.card_shape
      change μ.card ≤ T.shape.card at h1
      omega
    obtain ⟨c, hc, hcmin⟩ := Finset.exists_min_image (μ.cells \ T.shape.cells)
      (fun x => x.1 + x.2) hne
    rw [Finset.mem_sdiff] at hc
    obtain ⟨c1, c2⟩ := c
    have hc1 : (c1, c2) ∈ μ := hc.1
    have hadd : IsAddable T.shape (c1, c2) := by
      refine ⟨hc.2, ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos c1 with h0 | hpos
        · exact Or.inl h0
        · right
          by_contra hnot
          have hmemμ : (c1 - 1, c2) ∈ μ := μ.up_left_mem (Nat.sub_le _ _) le_rfl hc1
          have h := hcmin (c1 - 1, c2) (Finset.mem_sdiff.mpr ⟨hmemμ, hnot⟩)
          dsimp only at h
          omega
      · rcases Nat.eq_zero_or_pos c2 with h0 | hpos
        · exact Or.inl h0
        · right
          by_contra hnot
          have hmemμ : (c1, c2 - 1) ∈ μ := μ.up_left_mem le_rfl (Nat.sub_le _ _) hc1
          have h := hcmin (c1, c2 - 1) (Finset.mem_sdiff.mpr ⟨hmemμ, hnot⟩)
          dsimp only at h
          omega
    have hle : (T.extend (c1, c2) hadd).shape ≤ μ := by
      rw [shape_extend, ← YoungDiagram.cells_subset_iff, addCell_cells]
      exact Finset.insert_subset hc.1 hsub
    obtain ⟨hk', T', hT', hcell⟩ := ih (k + 1) (T.extend (c1, c2) hadd) hle (by omega)
    refine ⟨by omega, T', hT', fun i => ?_⟩
    have h := hcell i.castSucc
    rw [extend_cell_castSucc] at h
    exact h

/-- **Every standard tableau extends to every larger shape**: if the shape of `T` is contained in
`μ` (with `n` cells), there is a standard tableau of shape `μ` whose first `k` entries are those
of `T`.  (Repeatedly add a minimal cell of `μ` outside the current shape.) -/
theorem exists_extension (T : StdTableau k) {μ : YoungDiagram} (hμ : T.shape ≤ μ) {n : ℕ}
    (hn : μ.card = n) :
    ∃ (hk : k ≤ n) (T' : StdTableau n), T'.shape = μ ∧
      ∀ i : Fin k, T'.cell (Fin.castLE hk i) = T.cell i := by
  have hkn : k ≤ n := by
    have h1 := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hμ)
    have h2 := T.card_shape
    change T.shape.card ≤ μ.card at h1
    omega
  exact extension_aux μ n hn (n - k) k T hμ (by omega)

/-- A standard tableau of shape `μ` whose first `a ≤ α₁` entries fill the first row: their
contents are `0, 1, …, a − 1`, so on its Gelfand–Tsetlin vector the transpositions of the first
`a` sites act by `+1` (`PBTFirstRow`, symmetrisers). -/
theorem exists_firstRow (μ : YoungDiagram) {a : ℕ} (ha : a ≤ μ.rowLen 0) :
    ∃ T : StdTableau μ.card, T.shape = μ ∧
      ∀ i : Fin μ.card, (i : ℕ) < a → T.cell i = (0, (i : ℕ)) := by
  obtain ⟨hk, T', hT', hcell⟩ := exists_extension (oneRow a) (oneRow_shape_le ha) rfl
  refine ⟨T', hT', fun i hi => ?_⟩
  have e : Fin.castLE hk ⟨(i : ℕ), hi⟩ = i := Fin.ext rfl
  have h := hcell ⟨(i : ℕ), hi⟩
  rw [e] at h
  exact h

/-- A standard tableau of shape `μ` whose first `a ≤ ℓ(μ)` entries fill the first column: their
contents are `0, −1, …, 1 − a`, so on its Gelfand–Tsetlin vector the transpositions of the first
`a` sites act by `−1` (`PBTFirstRow`, antisymmetrisers; `PBTTwoSided`). -/
theorem exists_firstCol (μ : YoungDiagram) {a : ℕ} (ha : a ≤ μ.colLen 0) :
    ∃ T : StdTableau μ.card, T.shape = μ ∧
      ∀ i : Fin μ.card, (i : ℕ) < a → T.cell i = ((i : ℕ), 0) := by
  obtain ⟨hk, T', hT', hcell⟩ := exists_extension (oneCol a) (oneCol_shape_le ha) rfl
  refine ⟨T', hT', fun i hi => ?_⟩
  have e : Fin.castLE hk ⟨(i : ℕ), hi⟩ = i := Fin.ext rfl
  have h := hcell ⟨(i : ℕ), hi⟩
  rw [e] at h
  exact h

/-- Every Young diagram is the shape of a standard tableau. -/
theorem exists_shape (μ : YoungDiagram) : ∃ T : StdTableau μ.card, T.shape = μ := by
  obtain ⟨T, hT, -⟩ := exists_firstRow μ (Nat.zero_le _)
  exact ⟨T, hT⟩

end StdTableau

/-- The Young diagrams with `k` cells: the shapes of the standard tableaux with `k` entries. -/
noncomputable def shapes (k : ℕ) : Finset YoungDiagram :=
  Finset.univ.image (StdTableau.shape (k := k))

theorem mem_shapes {k : ℕ} {μ : YoungDiagram} : μ ∈ shapes k ↔ μ.card = k := by
  unfold shapes
  rw [Finset.mem_image]
  constructor
  · rintro ⟨T, -, rfl⟩
    exact T.card_shape
  · rintro rfl
    obtain ⟨T, hT⟩ := StdTableau.exists_shape μ
    exact ⟨T, Finset.mem_univ _, hT⟩

end PBT
end Indefinite
