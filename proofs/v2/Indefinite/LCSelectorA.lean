import Indefinite.LCSwitchBridge

/-!
# LC glue: the selector block and the padded switch (`LCSelectorA`)

First, self-contained part of `LCSelector` (consumers import `Indefinite.LCSelector` only).  It
holds the objects of D15 that do not depend on the boxes: the selector equivalence `selEquiv`,
the sector isometries and the unused-level projectors on `Fin d`; and the generic block algebra
of C51 steps 4–5 (padding a summand-form switch by unused levels).  `LCSelector` builds the
selector channel `E(A,B)`, the encoder, the decoder and proves C51.

**Paper.** Appendix B (`force.tex`, `sec:completion`): "Let `E` have Kraus operators
`|1⟩⟨0| ⊗ A_i` and `|0⟩⟨1| ⊗ B_j`. […] Store the desired control in the selector and switch
`E` with itself with physical control `|+⟩`. Only mixed Kraus pairs survive."  Section 3
(`lower.tex`, the paragraph "To use identical boxes, store the desired control in a selector").
The paper works on `12n ≤ d < 24n` levels after an embedding with random signs; here the
dimension is halved directly, with at most one unused level (FL-12, FL-30).

**Plan.** Tier C outline 5.4 (row `LCSelector`: `selEquiv : Fin d ≃ (Fin 2 × Fin (d/2))
⊕ Fin (d % 2)`), Part 7 P48 and P49 (one unused level for odd `d`); lower-bound outline D15
(selector objects), C51 with its proof (steps 1, 4 and 5 are prepared here), FL-12, FL-13, FL-30
and 5.5 (`LCSelector`).  Consumers: `LCSelector`, and through it `LCGadget` (C52: the sector
measurement of the gadget uses `secIso`, `selUnusedProj` and `sector_resolution`; the diamond
bound uses `selEmb` and `neZero_of_neZero_half`).

## Conventions

* `d` is the physical dimension, `D' = d / 2` the dimension of the reduced problem and
  `r = d % 2 ≤ 1` the number of unused levels.  `selEquiv d : Fin d ≃ (Fin 2 × Fin D') ⊕ Fin r`
  (the plan's `e`) sends the level `σ·D' + x` to `inl (σ, x)` (selector `σ`, data `x`) and, for
  odd `d`, the last level to `inr 0`.  Consumers use only that it is an equivalence.
* The *selector block* is the range of `inl`; *sector* `c` is `{e⁻¹(inl (c, x))}`.
  `secIso d c : Fin D' → Fin d` is the isometry `|x⟩ ↦ |e⁻¹(inl (c, x))⟩`, and
  `selUnusedProj d u` the projector `|e⁻¹(inr u)⟩⟨e⁻¹(inr u)|`, by definition
  `Matrix.single (e⁻¹(inr u)) (e⁻¹(inr u)) 1` (so Mathlib's `Matrix.single` lemmas apply after
  unfolding).  The sector projectors are `secIso d c * (secIso d c)ᴴ`.
* The summand convention of `Selector`/`Visibility`/`ICO.SwitchObservable` (see
  `LCSwitchBridge`): selector ⊗ data is `Fin D' ⊕ Fin D'` (`inl` = selector `0`), physical control
  ⊗ target is `T ⊕ T` (`inl` = control `0`).  `selSumEquiv d : Fin d ≃ (Fin D' ⊕ Fin D') ⊕ Fin r`
  is `selEquiv d` followed by `sumEquiv D'` on the block.
* Padding (generic, any finite `n`, `r`): `padKraus G H : κ ⊕ ι → Matrix (n ⊕ r) (n ⊕ r) ℂ` is
  `G k ⊕ 0` and `0 ⊕ H v`; `padSwitch Z` extends a matrix `Z` on control ⊗ `n` by zero to control
  ⊗ (`n ⊕ r`), block by block.  With `n = Fin D' ⊕ Fin D'`, `G = selectorKraus A B` and
  `H u = |u⟩⟨u|`, `padKraus G H` is the selector channel `E(A,B)` in selector coordinates.
* Every statement holds for every `d` (including `d = 0, 1`) and all finite types, the empty
  ones included.

## Main statements

* `selEquiv`, `selSumEquiv` (with `selSumEquiv_apply`), `selEmb : Fin 2 × Fin D' ↪ Fin d`,
  `neZero_of_neZero_half` (`NeZero (d / 2) → NeZero d`; not an instance, to avoid a loop),
  `neZero_half_of_two_le` (`2 ≤ d → NeZero (d / 2)`);
* sectors: `secIso` with `secIso_apply`, `secIso_isometry`, `secIso_orth`; `selUnusedProj` with
  `selUnusedProj_apply`, `selUnusedProj_conjTranspose`, `selUnusedProj_mul_self`,
  `selUnusedProj_mul_secIso`, `secIso_conjTranspose_mul_selUnusedProj`; `sector_resolution`
  (`∑_c P_c + ∑_u P_u = 1`);
* padding: `padKraus` (`padKraus_inl`, `padKraus_inr`), `padKraus_complete` (C51 step 1),
  `padSwitch` (`padSwitch_fromBlocks`), `unused_terms_vanish` (**C51 step 4**: a switch Kraus
  operator with at least one unused factor kills `|+⟩⟨+| ⊗ (X ⊕ 0)`), `pad_block_term` and
  `fullSwitch_padKraus` (**C51 steps 4–5**: `fullSwitch (padKraus G H) (padKraus G H)
  (plusTarget (X ⊕ 0)) = padSwitch (fullSwitch G G (plusTarget X))`);
* helpers in `LCSelectorAux`: `padSwitch_sum`, `single_diag_complete`.

## Proof route

* Padding lemmas: pure block algebra.  `Matrix.fromBlocks_multiply`,
  `Matrix.fromBlocks_conjTranspose`, `Matrix.fromBlocks_smul`, `Matrix.toBlocks_fromBlocks₁₁` …,
  `Matrix.fromBlocks_add`, `Matrix.fromBlocks_one`; sums of block matrices are blockwise
  (`ext (a | a) (b | b) <;> simp [Matrix.sum_apply]`, as `selector_fromBlocks_sum` in
  `Selector`).  `unused_terms_vanish`: `rcases a, b`, the case `inl, inl` is excluded by `hab`;
  in the mixed cases the switch Kraus operator itself is `0`, in the case `inr, inr` its blocks are
  `0 ⊕ M`, which kill `X ⊕ 0`.  `fullSwitch_padKraus`: unfold `fullSwitch`,
  `Fintype.sum_sum_type` twice, kill the terms with an `inr` by `unused_terms_vanish`, rewrite the
  others by `pad_block_term`, then `LCSelectorAux.padSwitch_sum`.
* Sector lemmas: entrywise.  `Matrix.mul_apply`, `Matrix.conjTranspose_apply`; move sums over
  `Fin d` to `(Fin 2 × Fin D') ⊕ Fin r` by `Fintype.sum_equiv (selEquiv d)`, then
  `Fintype.sum_sum_type`, `Fintype.sum_prod_type`, `Finset.sum_ite_eq`; or case on `selEquiv d a`
  (`rcases h : selEquiv d a with ⟨c, x⟩ | u`) and use `Equiv.apply_eq_iff_eq_symm_apply`.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite.LC
noncomputable section

/-! ### The selector equivalence (D15, FL-12, FL-30) -/

section Equivs

/-- `Fin d ≃ (Fin 2 × Fin (d / 2)) ⊕ Fin (d % 2)` (D15's `e`): the level `σ·(d/2) + x` is
`inl (σ, x)` (selector `σ`, data `x`), and for odd `d` the last level is the unused level
`inr 0`.  Built from `d = 2·(d/2) + d % 2`. -/
def selEquiv (d : ℕ) : Fin d ≃ (Fin 2 × Fin (d / 2)) ⊕ Fin (d % 2) :=
  (finCongr (Nat.div_add_mod d 2).symm).trans
    ((finSumFinEquiv (m := 2 * (d / 2)) (n := d % 2)).symm.trans
      (Equiv.sumCongr (finProdFinEquiv (m := 2) (n := d / 2)).symm (Equiv.refl _)))

/-- `selEquiv d` in the summand convention of `Selector` on the block:
`Fin d ≃ (Fin (d / 2) ⊕ Fin (d / 2)) ⊕ Fin (d % 2)`, with `inl (inl x)` the level of selector
`0` and data `x`, `inl (inr x)` that of selector `1`. -/
def selSumEquiv (d : ℕ) : Fin d ≃ (Fin (d / 2) ⊕ Fin (d / 2)) ⊕ Fin (d % 2) :=
  (selEquiv d).trans (Equiv.sumCongr (sumEquiv (d / 2)) (Equiv.refl _))

theorem selSumEquiv_apply (d : ℕ) (a : Fin d) :
    selSumEquiv d a = Sum.map (sumEquiv (d / 2)) id (selEquiv d a) :=
  rfl

theorem selSumEquiv_symm_apply (d : ℕ) (s : (Fin (d / 2) ⊕ Fin (d / 2)) ⊕ Fin (d % 2)) :
    (selSumEquiv d).symm s = (selEquiv d).symm (Sum.map (sumEquiv (d / 2)).symm id s) :=
  rfl

/-- The selector block as a subset of the levels: `(c, x) ↦ e⁻¹(inl (c, x))`.  This is the
embedding `Fin 2 × Fin D' ↪ Fin d` of the encoder, needed by `TC.diamond_sandwich_le` (C52
step 5). -/
def selEmb (d : ℕ) : Fin 2 × Fin (d / 2) ↪ Fin d :=
  ⟨fun p => (selEquiv d).symm (Sum.inl p),
    fun _ _ h => Sum.inl_injective ((selEquiv d).symm.injective h)⟩

theorem selEmb_apply (d : ℕ) (p : Fin 2 × Fin (d / 2)) :
    selEmb d p = (selEquiv d).symm (Sum.inl p) :=
  rfl

/-- `d / 2 ≠ 0` forces `d ≠ 0` (for `Nonempty (Fin d)` in the diamond bounds of C52).  Not an
instance: as an instance it would search `NeZero (d / 2 / 2)`, … -/
theorem neZero_of_neZero_half (d : ℕ) [NeZero (d / 2)] : NeZero d :=
  ⟨fun h => NeZero.ne (d / 2) (by simp [h])⟩

/-- `2 ≤ d` gives `NeZero (d / 2)` (the hypothesis of `decCh`; C58 step 4). -/
theorem neZero_half_of_two_le {d : ℕ} (h : 2 ≤ d) : NeZero (d / 2) :=
  ⟨by omega⟩

end Equivs

/-! ### Sectors and unused levels on `Fin d` -/

section Sectors

variable {d : ℕ}

/-- The isometry `|x⟩ ↦ |e⁻¹(inl (c, x))⟩` of `Fin (d / 2)` onto sector `c` of the selector
block. -/
def secIso (d : ℕ) (c : Fin 2) : Matrix (Fin d) (Fin (d / 2)) ℂ :=
  Matrix.of fun a x => if selEquiv d a = Sum.inl (c, x) then 1 else 0

theorem secIso_apply (c : Fin 2) (a : Fin d) (x : Fin (d / 2)) :
    secIso d c a x = if selEquiv d a = Sum.inl (c, x) then 1 else 0 :=
  rfl

/-- `secIso d c` is an isometry. -/
theorem secIso_isometry (d : ℕ) (c : Fin 2) : (secIso d c)ᴴ * secIso d c = 1 := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single ((selEquiv d).symm (Sum.inl (c, x)))]
  · simp [Matrix.conjTranspose_apply, secIso_apply, Matrix.one_apply]
  · intro a _ ha
    have h : selEquiv d a ≠ Sum.inl (c, x) := fun h => ha (by rw [← h, Equiv.symm_apply_apply])
    simp [Matrix.conjTranspose_apply, secIso_apply, h]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Different sectors are orthogonal. -/
theorem secIso_orth {c c' : Fin 2} (h : c ≠ c') : (secIso d c)ᴴ * secIso d c' = 0 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.conjTranspose_apply, secIso_apply, secIso_apply]
  by_cases h1 : selEquiv d a = Sum.inl (c, x) <;> simp [h1, h]

/-- The projector `|e⁻¹(inr u)⟩⟨e⁻¹(inr u)|` on the unused level `u` (D15: `E(inr u)`; the
outcome "unused" of the sector measurement in C52). -/
def selUnusedProj (d : ℕ) (u : Fin (d % 2)) : CMatrix (Fin d) :=
  Matrix.single ((selEquiv d).symm (Sum.inr u)) ((selEquiv d).symm (Sum.inr u)) 1

theorem selUnusedProj_apply (u : Fin (d % 2)) (a b : Fin d) :
    selUnusedProj d u a b =
      if selEquiv d a = Sum.inr u ∧ selEquiv d b = Sum.inr u then 1 else 0 := by
  have h : ∀ x : Fin d, ((selEquiv d).symm (Sum.inr u) = x) ↔ (selEquiv d x = Sum.inr u) :=
    fun x => by rw [Equiv.symm_apply_eq, eq_comm]
  simp only [selUnusedProj, Matrix.single_apply, h]

theorem selUnusedProj_conjTranspose (u : Fin (d % 2)) :
    (selUnusedProj d u)ᴴ = selUnusedProj d u := by
  simp [selUnusedProj]

theorem selUnusedProj_mul_self (u : Fin (d % 2)) :
    selUnusedProj d u * selUnusedProj d u = selUnusedProj d u := by
  simp [selUnusedProj]

/-- The selector block is orthogonal to the unused levels. -/
theorem selUnusedProj_mul_secIso (u : Fin (d % 2)) (c : Fin 2) :
    selUnusedProj d u * secIso d c = 0 := by
  ext a x
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [selUnusedProj_apply, secIso_apply]
  by_cases h : selEquiv d b = Sum.inr u <;> simp [h]

theorem secIso_conjTranspose_mul_selUnusedProj (c : Fin 2) (u : Fin (d % 2)) :
    (secIso d c)ᴴ * selUnusedProj d u = 0 := by
  rw [← selUnusedProj_conjTranspose, ← Matrix.conjTranspose_mul, selUnusedProj_mul_secIso,
    Matrix.conjTranspose_zero]

/-- The sector projector `P_c` as a sum of the rank-one projectors on the levels of sector `c`. -/
private lemma secIso_mul_conjTranspose_eq (d : ℕ) (c : Fin 2) :
    secIso d c * (secIso d c)ᴴ = ∑ x : Fin (d / 2),
      Matrix.single ((selEquiv d).symm (Sum.inl (c, x))) ((selEquiv d).symm (Sum.inl (c, x)))
        (1 : ℂ) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : ∀ z : Fin d,
      ((selEquiv d).symm (Sum.inl (c, x)) = z) ↔ (selEquiv d z = Sum.inl (c, x)) :=
    fun z => by rw [Equiv.symm_apply_eq, eq_comm]
  simp only [Matrix.conjTranspose_apply, secIso_apply, Matrix.single_apply, h]
  by_cases ha : selEquiv d a = Sum.inl (c, x) <;> by_cases hb : selEquiv d b = Sum.inl (c, x) <;>
    simp [ha, hb]

/-- The two sectors and the unused levels resolve the identity:
`∑_c P_c + ∑_u P_u = 1` with `P_c = secIso d c (secIso d c)ᴴ` (the projective sector measurement
of the gadget, C52 step 2). -/
theorem sector_resolution (d : ℕ) :
    ∑ c : Fin 2, secIso d c * (secIso d c)ᴴ + ∑ u : Fin (d % 2), selUnusedProj d u = 1 := by
  have h := (selEquiv d).symm.sum_comp (fun a => Matrix.single a a (1 : ℂ))
  rw [Matrix.sum_single_one, Fintype.sum_sum_type, Fintype.sum_prod_type] at h
  simp only [secIso_mul_conjTranspose_eq, selUnusedProj]
  exact h

end Sectors

/-! ### Padding a summand-form switch by unused levels (C51 steps 4–5) -/

section Pad

variable {κ ι n r : Type*}

/-- A Kraus family on `n` padded by a family on the unused levels `r`: `G k ⊕ 0` and `0 ⊕ H v`.
With `G = selectorKraus A B` and `H u = |u⟩⟨u|` this is D15's `E(A,B)` in selector
coordinates. -/
def padKraus (G : κ → Matrix n n ℂ) (H : ι → Matrix r r ℂ) :
    κ ⊕ ι → Matrix (n ⊕ r) (n ⊕ r) ℂ :=
  Sum.elim (fun k => Matrix.fromBlocks (G k) 0 0 0) (fun v => Matrix.fromBlocks 0 0 0 (H v))

@[simp] theorem padKraus_inl (G : κ → Matrix n n ℂ) (H : ι → Matrix r r ℂ) (k : κ) :
    padKraus G H (Sum.inl k) = Matrix.fromBlocks (G k) 0 0 0 :=
  rfl

@[simp] theorem padKraus_inr (G : κ → Matrix n n ℂ) (H : ι → Matrix r r ℂ) (v : ι) :
    padKraus G H (Sum.inr v) = Matrix.fromBlocks 0 0 0 (H v) :=
  rfl

/-- Finite sums of block matrices are computed blockwise. -/
private lemma fromBlocks_finset_sum {α n' m' l' o' : Type*} (s : Finset α)
    (P : α → Matrix n' l' ℂ) (Q : α → Matrix n' m' ℂ) (R : α → Matrix o' l' ℂ)
    (T : α → Matrix o' m' ℂ) :
    ∑ k ∈ s, Matrix.fromBlocks (P k) (Q k) (R k) (T k) =
      Matrix.fromBlocks (∑ k ∈ s, P k) (∑ k ∈ s, Q k) (∑ k ∈ s, R k) (∑ k ∈ s, T k) := by
  ext (a | a) (b | b) <;> simp [Matrix.sum_apply]

/-- C51 step 1 (generic): the padding of two complete families is complete. -/
theorem padKraus_complete [Fintype κ] [Fintype ι] [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] (G : κ → Matrix n n ℂ) (H : ι → Matrix r r ℂ)
    (hG : ∑ k, (G k)ᴴ * G k = 1) (hH : ∑ v, (H v)ᴴ * H v = 1) :
    ∑ a, (padKraus G H a)ᴴ * padKraus G H a = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [padKraus_inl, padKraus_inr, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]
  rw [fromBlocks_finset_sum, fromBlocks_finset_sum, Matrix.fromBlocks_add, hG, hH]
  simp

/-- A summand-form matrix on control ⊗ `n` (`n ⊕ n`, the outer summand is the control), extended
by zero to control ⊗ (`n ⊕ r`): each of the four control blocks `Z_cc'` becomes `Z_cc' ⊕ 0`. -/
def padSwitch (Z : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    Matrix ((n ⊕ r) ⊕ (n ⊕ r)) ((n ⊕ r) ⊕ (n ⊕ r)) ℂ :=
  Matrix.fromBlocks (Matrix.fromBlocks Z.toBlocks₁₁ 0 0 0) (Matrix.fromBlocks Z.toBlocks₁₂ 0 0 0)
    (Matrix.fromBlocks Z.toBlocks₂₁ 0 0 0) (Matrix.fromBlocks Z.toBlocks₂₂ 0 0 0)

theorem padSwitch_fromBlocks (P Q R S : Matrix n n ℂ) :
    padSwitch (Matrix.fromBlocks P Q R S) =
      Matrix.fromBlocks (Matrix.fromBlocks P 0 0 (0 : Matrix r r ℂ)) (Matrix.fromBlocks Q 0 0 0)
        (Matrix.fromBlocks R 0 0 0) (Matrix.fromBlocks S 0 0 0) := by
  simp only [padSwitch, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]

/-- `padSwitch` commutes with finite sums (used before `LCSelectorAux.padSwitch_sum`, which is
stated after this section). -/
private lemma padSwitch_finset_sum {α : Type*} (s : Finset α)
    (Z : α → Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    (padSwitch (∑ i ∈ s, Z i) : Matrix ((n ⊕ r) ⊕ (n ⊕ r)) ((n ⊕ r) ⊕ (n ⊕ r)) ℂ) =
      ∑ i ∈ s, padSwitch (Z i) := by
  ext ((a | a) | (a | a)) ((b | b) | (b | b)) <;>
    simp [padSwitch, Matrix.sum_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
      Matrix.toBlocks₂₂]

/-- A switch Kraus operator kills `|+⟩⟨+| ⊗ Y` as soon as both orders kill `Y`. -/
private lemma switchKraus_mul_plusTarget_eq_zero {m : Type*} [Fintype m] (P Q Y : Matrix m m ℂ)
    (h1 : Q * P * Y = 0) (h2 : P * Q * Y = 0) :
    ICO.SwitchObservable.switchKraus P Q * ICO.SwitchObservable.plusTarget Y = 0 := by
  simp only [ICO.SwitchObservable.switchKraus, ICO.SwitchObservable.plusTarget,
    Matrix.fromBlocks_multiply, Matrix.mul_smul, h1, h2, Matrix.zero_mul, add_zero, smul_zero,
    Matrix.fromBlocks_zero]

/-- **C51 step 4** (unused terms vanish): a switch Kraus operator of the padded family with at
least one unused factor annihilates `|+⟩⟨+| ⊗ (X ⊕ 0)`, the plus-encoded inputs supported on the
block.  (For one unused and one block factor the switch Kraus operator is itself `0`; for two
unused factors its blocks are `0 ⊕ M`.) -/
theorem unused_terms_vanish [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (G : κ → Matrix n n ℂ) (H : ι → Matrix r r ℂ) {a b : κ ⊕ ι}
    (hab : a.isRight ∨ b.isRight) (X : Matrix n n ℂ) :
    ICO.SwitchObservable.switchKraus (padKraus G H a) (padKraus G H b) *
        ICO.SwitchObservable.plusTarget (Matrix.fromBlocks X 0 0 (0 : Matrix r r ℂ)) = 0 := by
  rcases a with k | v <;> rcases b with k' | v'
  · simp at hab
  all_goals
    apply switchKraus_mul_plusTarget_eq_zero <;>
      simp only [padKraus_inl, padKraus_inr, Matrix.fromBlocks_multiply, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, Matrix.fromBlocks_zero]

/-- **C51 step 5**, one Kraus pair: for two block operators the switch term on
`|+⟩⟨+| ⊗ (X ⊕ 0)` is the padding of the switch term on `|+⟩⟨+| ⊗ X`. -/
theorem pad_block_term [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (P Q X : Matrix n n ℂ) :
    ICO.SwitchObservable.switchKraus (Matrix.fromBlocks P 0 0 (0 : Matrix r r ℂ))
          (Matrix.fromBlocks Q 0 0 0) *
        ICO.SwitchObservable.plusTarget (Matrix.fromBlocks X 0 0 (0 : Matrix r r ℂ)) *
        (ICO.SwitchObservable.switchKraus (Matrix.fromBlocks P 0 0 (0 : Matrix r r ℂ))
          (Matrix.fromBlocks Q 0 0 0))ᴴ =
      padSwitch (ICO.SwitchObservable.switchKraus P Q * ICO.SwitchObservable.plusTarget X *
        (ICO.SwitchObservable.switchKraus P Q)ᴴ) := by
  simp only [ICO.SwitchObservable.switchKraus, ICO.SwitchObservable.plusTarget,
    Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.fromBlocks_smul, smul_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    padSwitch_fromBlocks]

/-- **C51 steps 4–5**: switching the padded family with itself on `|+⟩⟨+| ⊗ (X ⊕ 0)` gives the
padding of the switch of the block family on `|+⟩⟨+| ⊗ X`.  Only block Kraus pairs contribute. -/
theorem fullSwitch_padKraus [Fintype κ] [Fintype ι] [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] (G : κ → Matrix n n ℂ) (H : ι → Matrix r r ℂ) (X : Matrix n n ℂ) :
    fullSwitch (padKraus G H) (padKraus G H)
        (ICO.SwitchObservable.plusTarget (Matrix.fromBlocks X 0 0 (0 : Matrix r r ℂ))) =
      padSwitch (fullSwitch G G (ICO.SwitchObservable.plusTarget X)) := by
  have hz : ∀ a b : κ ⊕ ι, (a.isRight ∨ b.isRight) →
      ICO.SwitchObservable.switchKraus (padKraus G H a) (padKraus G H b) *
          ICO.SwitchObservable.plusTarget (Matrix.fromBlocks X 0 0 (0 : Matrix r r ℂ)) *
          (ICO.SwitchObservable.switchKraus (padKraus G H a) (padKraus G H b))ᴴ = 0 := by
    intro a b hab
    rw [unused_terms_vanish G H hab X, Matrix.zero_mul]
  have h1 : ∀ (k : κ) (v : ι),
      ICO.SwitchObservable.switchKraus (padKraus G H (Sum.inl k)) (padKraus G H (Sum.inr v)) *
          ICO.SwitchObservable.plusTarget (Matrix.fromBlocks X 0 0 (0 : Matrix r r ℂ)) *
          (ICO.SwitchObservable.switchKraus (padKraus G H (Sum.inl k))
            (padKraus G H (Sum.inr v)))ᴴ = 0 :=
    fun k v => hz _ _ (Or.inr rfl)
  have h2 : ∀ (v : ι) (b : κ ⊕ ι),
      ICO.SwitchObservable.switchKraus (padKraus G H (Sum.inr v)) (padKraus G H b) *
          ICO.SwitchObservable.plusTarget (Matrix.fromBlocks X 0 0 (0 : Matrix r r ℂ)) *
          (ICO.SwitchObservable.switchKraus (padKraus G H (Sum.inr v)) (padKraus G H b))ᴴ = 0 :=
    fun v b => hz _ _ (Or.inl rfl)
  simp only [fullSwitch, Fintype.sum_sum_type, h1, h2, Finset.sum_const_zero, add_zero]
  rw [padSwitch_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [padSwitch_finset_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  exact pad_block_term (G k) (G k') X

end Pad

namespace LCSelectorAux

variable {n r : Type*}

/-- `padSwitch` commutes with finite sums. -/
theorem padSwitch_sum {α : Type*} (s : Finset α) (Z : α → Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    (padSwitch (∑ i ∈ s, Z i) : Matrix ((n ⊕ r) ⊕ (n ⊕ r)) ((n ⊕ r) ⊕ (n ⊕ r)) ℂ) =
      ∑ i ∈ s, padSwitch (Z i) :=
  padSwitch_finset_sum s Z

/-- The rank-one projectors `|u⟩⟨u|` form a complete Kraus family (the unused part of `E`). -/
theorem single_diag_complete [Fintype r] [DecidableEq r] :
    ∑ u : r, (Matrix.single u u (1 : ℂ))ᴴ * Matrix.single u u 1 = 1 := by
  simp only [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]
  exact Matrix.sum_single_one

end LCSelectorAux

end
end Indefinite.LC
