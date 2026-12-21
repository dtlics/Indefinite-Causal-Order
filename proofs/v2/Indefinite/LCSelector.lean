import Indefinite.LCSelectorA

/-!
# LC glue: identical boxes through a selector (`LCSelector`)

Paper: Appendix B (`force.tex`, `sec:completion`): "Finally we can store the choice of box in
the input to a single channel. Let `E` have Kraus operators `|1⟩⟨0| ⊗ A_i` and `|0⟩⟨1| ⊗ B_j`.
Measure the selector qubit, call the indicated box and flip the selector. […] Store the desired
control in the selector and switch `E` with itself with physical control `|+⟩`. Only mixed Kraus
pairs survive. XOR the selector into the physical control. […] Discarding the physical control
gives `SW[A,B]`."  Section 3 (`lower.tex`, the paragraph "To use identical boxes, store the
desired control in a selector").  Theorem 2 (`intro.tex`): the lower bound holds even when
`A = B` and the control starts in `|+⟩`.

Plan: Tier C outline 5.4 (row `LCSelector`: `selEquiv`, `selE`, `selE_complete`,
`selector_channel`), Part 7 P48–P49; lower-bound outline D15 (selector objects), C51 (selector,
channel level) with its proof (steps 1–7), FL-12 (halve `d` directly, `D' = ⌊d/2⌋`), FL-13
(conventions), FL-30 (odd `d`: one unused level) and 5.5 (`LCSelector`).  The first part,
`LCSelectorA`, holds `selEquiv`, the sectors and the generic padding algebra.
Consumer: `LCGadget` (C52): `gadget_map` identifies the gadget with `oracleChannel (selE d A B)`
through `selE_inl_inl`, `selE_inl_inr`, `selE_inr` and the sector API of `LCSelectorA`;
`reduceTree_map` uses `encCh`, `decCh`; `selector_reduction` uses `selector_channel` with
`TC.diamond_sandwich_le (selEmb d)`.

## Definitions (D15)

Write `D' = d / 2`, `r = d % 2`, `e = selEquiv d`, `τ = selSumEquiv d` (`LCSelectorA`).

* `selE d A B : (I ⊕ J) ⊕ Fin r → CMatrix (Fin d)`, the selector channel `E(A,B)`, is the
  transport along `τ` of `padKraus (selectorKraus A B) (fun u => |u⟩⟨u|)`:
  `E(inl (inl i)) = |1⟩⟨0| ⊗ A_i ⊕ 0`, `E(inl (inr j)) = |0⟩⟨1| ⊗ B_j ⊕ 0`,
  `E(inr u) = |e⁻¹(inr u)⟩⟨e⁻¹(inr u)|` (`selE_inl_inl`, `selE_inl_inr`, `selE_inr` in terms of
  the sector isometries).  The master plan's index `Fin (d % 2)` replaces D15's `Unit`.
* `encCh d : Channel (Fin 2 × Fin D') (Fin d)`, the isometry `encIso d : |c, x⟩ ↦
  |e⁻¹(inl (c, x))⟩` (the control `c` is stored in the selector).
* `decCh d : Channel (Fin 2 × Fin d) (Fin 2 × Fin D')` (needs `[NeZero (d / 2)]`: for `d = 1`
  there is no channel into the empty space `Fin 2 × Fin 0`).  Kraus operators `decKraus d`:
  * `inl c` (`c : Fin 2`): `∑_{σ,x} |σ, x⟩⟨c + σ, e⁻¹(inl (σ, x))|`: XOR the selector `σ` into
    the physical control (whose value after the XOR is `c`), discard the physical control and
    keep the selector as the new control;
  * `inr u`: `∑_p |p, 0⟩⟨p, e⁻¹(inr u)|`, a measure-and-prepare map on the unused level (never
    reached from the range of the encoder).

## Main statements

* `selE_apply` (entries through `selSumEquiv`), `selE_inl_inl`, `selE_inl_inr`, `selE_inr`;
* `selE_complete` (**C51(a)**), from `padKraus_complete` and `selectorKraus_complete`;
* `encIso_isometry`, `encCh_apply`, `encCh_apply_reindex` (the encoded input is `X ⊕ 0` in
  selector coordinates);
* `decKraus_complete`, `decCh_map`, `decCh_block` (**C51 step 6**: on the padded block, `decCh`
  is `selectorDecode`, transported);
* `plusSwitch_encCh` (**C51 steps 2–5**: the switch of `E` with itself on encoded inputs is the
  padded switch of `selectorKraus A B`, by `plusSwitch_reindex`, `plusTarget_reindex_target`,
  `fullSwitch_reindex_target` of `LCSwitchBridge` and `fullSwitch_padKraus`);
* `selector_channel_map` and `selector_channel` (**C51(b)**):
  `decCh d ∘ plusSwitch(E, E) ∘ encCh d = SW[A,B]`, by `Selector.selector_switch` and
  `fullSwitch_reindex` (C51 step 7).

## Proof route

* `selE_inl_inl`, `selE_inl_inr`, `selE_inr`, `encIso_isometry`, `encCh_apply_reindex`,
  `decKraus_complete`: entrywise (`ext a b`), with `selE_apply`, `selSumEquiv_apply`,
  `Matrix.mul_apply`, `Matrix.conjTranspose_apply`; case on `selEquiv d a`
  (`rcases h : selEquiv d a with ⟨c, x⟩ | u`, then `Equiv.apply_eq_iff_eq_symm_apply`), or move a
  sum over `Fin d` to `(Fin 2 × Fin D') ⊕ Fin r` with `Fintype.sum_equiv (selEquiv d)` and
  collapse with `Finset.sum_ite_eq`.  In `decKraus_complete`, `∑_c (K_c)ᴴ K_c` is the projector
  on `Fin 2 × block` (for each `(p, a)` with `a` in the block exactly one `c` has
  `p = c + σ(a)`) and `∑_u (K_u)ᴴ K_u` the projector on `Fin 2 × unused`.
* `decCh_block`: `decCh_map`, `TC.ofKraus_apply`, `Fintype.sum_sum_type` on the Kraus index.
  The `inr u` terms vanish: they read the entries of `padSwitch Z` at unused levels, which are
  `0`.  For `inl c` the sums collapse to `Y (c + y.1, e⁻¹(inl y)) (c + y'.1, e⁻¹(inl y'))`; this
  is `Z (xorIndex b (σ' y)) (xorIndex b (σ' y'))` with `σ' = sumEquiv D'` and `b ↔ c`
  (`Fin.sum_univ_two`, `Fintype.sum_bool`, `fin_cases y.1`).
* `plusSwitch_encCh`: `rw [encCh_apply_reindex, plusSwitch_reindex, plusTarget_reindex_target,
  ← fullSwitch_padKraus …, ← fullSwitch_reindex_target]`, then `rfl` (unfolds `selE`).
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT
open ICO.EmbeddingChannels (krausChannel)

namespace Indefinite.LC
noncomputable section

/-! ### Entry helpers (private) -/

section Helpers

variable {d : ℕ}

private lemma fin2_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> simp

private lemma fin2_one_add_one : (1 : Fin 2) + 1 = 0 := rfl

private lemma star_ite_one_zero (p : Prop) [Decidable p] :
    star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

private lemma secIso_symm_inl (c : Fin 2) (p : Fin 2 × Fin (d / 2)) (x : Fin (d / 2)) :
    secIso d c ((selEquiv d).symm (Sum.inl p)) x = if p = (c, x) then 1 else 0 := by
  simp [secIso_apply]

private lemma secIso_symm_inr (c : Fin 2) (u : Fin (d % 2)) (x : Fin (d / 2)) :
    secIso d c ((selEquiv d).symm (Sum.inr u)) x = 0 := by
  rw [secIso_apply, Equiv.apply_symm_apply, if_neg Sum.inr_ne_inl]

private lemma secIso_mul_apply_inl (c : Fin 2) {β : Type*} (M : Matrix (Fin (d / 2)) β ℂ)
    (p : Fin 2 × Fin (d / 2)) (y : β) :
    (secIso d c * M) ((selEquiv d).symm (Sum.inl p)) y = if p.1 = c then M p.2 y else 0 := by
  obtain ⟨c₁, x₁⟩ := p
  rw [Matrix.mul_apply]
  simp only [secIso_symm_inl, Prod.mk.injEq]
  by_cases h : c₁ = c
  · subst h
    simp
  · simp [h]

private lemma secIso_mul_apply_inr (c : Fin 2) {β : Type*} (M : Matrix (Fin (d / 2)) β ℂ)
    (u : Fin (d % 2)) (y : β) :
    (secIso d c * M) ((selEquiv d).symm (Sum.inr u)) y = 0 := by
  rw [Matrix.mul_apply]
  simp [secIso_symm_inr]

private lemma mul_secIso_conjTranspose_apply_inl (c' : Fin 2) {α : Type*}
    (N : Matrix α (Fin (d / 2)) ℂ) (a : α) (q : Fin 2 × Fin (d / 2)) :
    (N * (secIso d c')ᴴ) a ((selEquiv d).symm (Sum.inl q)) =
      if q.1 = c' then N a q.2 else 0 := by
  obtain ⟨c₂, y₂⟩ := q
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, secIso_symm_inl, Prod.mk.injEq, star_ite_one_zero]
  by_cases h : c₂ = c'
  · subst h
    simp
  · simp [h]

private lemma mul_secIso_conjTranspose_apply_inr (c' : Fin 2) {α : Type*}
    (N : Matrix α (Fin (d / 2)) ℂ) (a : α) (u : Fin (d % 2)) :
    (N * (secIso d c')ᴴ) a ((selEquiv d).symm (Sum.inr u)) = 0 := by
  rw [Matrix.mul_apply]
  simp [Matrix.conjTranspose_apply, secIso_symm_inr]

end Helpers

/-! ### The selector channel `E(A,B)` (D15, C51(a)) -/

section SelectorChannel

variable (d : ℕ) {I J : Type}

/-- The selector channel `E(A,B)` on `Fin d` (D15): `|1⟩⟨0| ⊗ A_i ⊕ 0`, `|0⟩⟨1| ⊗ B_j ⊕ 0` and
the projectors on the unused levels, transported from selector coordinates
`(Fin (d/2) ⊕ Fin (d/2)) ⊕ Fin (d % 2)` along `selSumEquiv d`.  On the block it is
`selectorKraus A B`. -/
def selE (A : I → CMatrix (Fin (d / 2))) (B : J → CMatrix (Fin (d / 2))) :
    (I ⊕ J) ⊕ Fin (d % 2) → CMatrix (Fin d) := fun k =>
  Matrix.reindex (selSumEquiv d).symm (selSumEquiv d).symm
    (padKraus (selectorKraus A B) (fun u : Fin (d % 2) => Matrix.single u u (1 : ℂ)) k)

variable {d}
variable (A : I → CMatrix (Fin (d / 2))) (B : J → CMatrix (Fin (d / 2)))

/-- The entries of `E(A,B)` in selector coordinates. -/
theorem selE_apply (k : (I ⊕ J) ⊕ Fin (d % 2)) (a b : Fin d) :
    selE d A B k a b =
      padKraus (selectorKraus A B) (fun u : Fin (d % 2) => Matrix.single u u (1 : ℂ)) k
        (selSumEquiv d a) (selSumEquiv d b) :=
  rfl

/-- `E(inl (inl i)) = |1⟩⟨0| ⊗ A_i`: read the data in sector `0`, apply `A_i`, write it to
sector `1`. -/
theorem selE_inl_inl (i : I) :
    selE d A B (Sum.inl (Sum.inl i)) = secIso d 1 * A i * (secIso d 0)ᴴ := by
  ext a b
  obtain ⟨s, rfl⟩ := (selEquiv d).symm.surjective a
  obtain ⟨t, rfl⟩ := (selEquiv d).symm.surjective b
  simp only [selE_apply, selSumEquiv_apply, Equiv.apply_symm_apply]
  rcases t with ⟨c₂, y⟩ | v
  · rw [mul_secIso_conjTranspose_apply_inl]
    rcases s with ⟨c₁, x⟩ | u
    · rw [secIso_mul_apply_inl]
      rcases fin2_cases c₁ with rfl | rfl <;> rcases fin2_cases c₂ with rfl | rfl <;>
        simp [selectorKraus]
    · rw [secIso_mul_apply_inr]
      simp
  · rw [mul_secIso_conjTranspose_apply_inr]
    rcases s with p | u <;> simp

/-- `E(inl (inr j)) = |0⟩⟨1| ⊗ B_j`. -/
theorem selE_inl_inr (j : J) :
    selE d A B (Sum.inl (Sum.inr j)) = secIso d 0 * B j * (secIso d 1)ᴴ := by
  ext a b
  obtain ⟨s, rfl⟩ := (selEquiv d).symm.surjective a
  obtain ⟨t, rfl⟩ := (selEquiv d).symm.surjective b
  simp only [selE_apply, selSumEquiv_apply, Equiv.apply_symm_apply]
  rcases t with ⟨c₂, y⟩ | v
  · rw [mul_secIso_conjTranspose_apply_inl]
    rcases s with ⟨c₁, x⟩ | u
    · rw [secIso_mul_apply_inl]
      rcases fin2_cases c₁ with rfl | rfl <;> rcases fin2_cases c₂ with rfl | rfl <;>
        simp [selectorKraus]
    · rw [secIso_mul_apply_inr]
      simp
  · rw [mul_secIso_conjTranspose_apply_inr]
    rcases s with p | u <;> simp

/-- `E(inr u)` is the projector on the unused level `u`. -/
theorem selE_inr (u : Fin (d % 2)) : selE d A B (Sum.inr u) = selUnusedProj d u := by
  ext a b
  obtain ⟨s, rfl⟩ := (selEquiv d).symm.surjective a
  obtain ⟨t, rfl⟩ := (selEquiv d).symm.surjective b
  simp only [selE_apply, selSumEquiv_apply, Equiv.apply_symm_apply, selUnusedProj,
    Matrix.single_apply, Equiv.apply_eq_iff_eq]
  rcases s with p | u' <;> rcases t with q | v <;> simp [Matrix.single_apply]

variable (d) in
/-- **C51(a)**: `E(A,B)` is complete when `A` and `B` are. -/
theorem selE_complete [Fintype I] [Fintype J] (hA : ∑ i, (A i)ᴴ * A i = 1)
    (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ∑ k, (selE d A B k)ᴴ * selE d A B k = 1 :=
  TC.kraus_complete_reindex (selSumEquiv d).symm (selSumEquiv d).symm
    (padKraus_complete (selectorKraus A B) (fun u : Fin (d % 2) => Matrix.single u u (1 : ℂ))
      (selectorKraus_complete A B hA hB) LCSelectorAux.single_diag_complete)

end SelectorChannel

/-! ### The encoder (D15) -/

section Encoder

variable {d : ℕ}

/-- The isometry `|c, x⟩ ↦ |e⁻¹(inl (c, x))⟩`: store the control in the selector. -/
def encIso (d : ℕ) : Matrix (Fin d) (Fin 2 × Fin (d / 2)) ℂ :=
  Matrix.of fun a p => if selEquiv d a = Sum.inl p then 1 else 0

theorem encIso_apply (a : Fin d) (p : Fin 2 × Fin (d / 2)) :
    encIso d a p = if selEquiv d a = Sum.inl p then 1 else 0 :=
  rfl

private lemma encIso_symm_inl (p q : Fin 2 × Fin (d / 2)) :
    encIso d ((selEquiv d).symm (Sum.inl p)) q = if p = q then 1 else 0 := by
  simp [encIso_apply]

private lemma encIso_symm_inr (u : Fin (d % 2)) (q : Fin 2 × Fin (d / 2)) :
    encIso d ((selEquiv d).symm (Sum.inr u)) q = 0 := by
  rw [encIso_apply, Equiv.apply_symm_apply, if_neg Sum.inr_ne_inl]

private lemma encIso_mul_apply_inl {β : Type*} (M : Matrix (Fin 2 × Fin (d / 2)) β ℂ)
    (p : Fin 2 × Fin (d / 2)) (y : β) :
    (encIso d * M) ((selEquiv d).symm (Sum.inl p)) y = M p y := by
  rw [Matrix.mul_apply]
  simp only [encIso_symm_inl, boole_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma encIso_mul_apply_inr {β : Type*} (M : Matrix (Fin 2 × Fin (d / 2)) β ℂ)
    (u : Fin (d % 2)) (y : β) :
    (encIso d * M) ((selEquiv d).symm (Sum.inr u)) y = 0 := by
  rw [Matrix.mul_apply]
  simp [encIso_symm_inr]

private lemma mul_encIso_conjTranspose_apply_inl {α : Type*}
    (N : Matrix α (Fin 2 × Fin (d / 2)) ℂ) (a : α) (q : Fin 2 × Fin (d / 2)) :
    (N * (encIso d)ᴴ) a ((selEquiv d).symm (Sum.inl q)) = N a q := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, encIso_symm_inl, star_ite_one_zero, mul_boole,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma mul_encIso_conjTranspose_apply_inr {α : Type*}
    (N : Matrix α (Fin 2 × Fin (d / 2)) ℂ) (a : α) (u : Fin (d % 2)) :
    (N * (encIso d)ᴴ) a ((selEquiv d).symm (Sum.inr u)) = 0 := by
  rw [Matrix.mul_apply]
  simp [Matrix.conjTranspose_apply, encIso_symm_inr]

theorem encIso_isometry (d : ℕ) : (encIso d)ᴴ * encIso d = 1 := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single ((selEquiv d).symm (Sum.inl p))]
  · simp [Matrix.conjTranspose_apply, encIso_apply, Matrix.one_apply]
  · intro a _ ha
    have h : selEquiv d a ≠ Sum.inl p := fun h => ha (by rw [← h, Equiv.symm_apply_apply])
    simp [Matrix.conjTranspose_apply, encIso_apply, h]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The encoder `Enc : Fin 2 × Fin (d / 2) → Fin d` of D15 (the isometry channel of
`encIso d`). -/
def encCh (d : ℕ) : Channel (Fin 2 × Fin (d / 2)) (Fin d) :=
  TC.isoChannel (encIso d) (encIso_isometry d)

@[simp] theorem encCh_apply (X : CMatrix (Fin 2 × Fin (d / 2))) :
    (encCh d).map X = encIso d * X * (encIso d)ᴴ :=
  TC.isoChannel_apply _ _ X

/-- The encoded input in selector coordinates: `X ⊕ 0`, with `X` read in the summand convention
(`sumEquiv (d / 2)`). -/
theorem encCh_apply_reindex (X : CMatrix (Fin 2 × Fin (d / 2))) :
    (encCh d).map X =
      Matrix.reindex (selSumEquiv d).symm (selSumEquiv d).symm
        (Matrix.fromBlocks (Matrix.reindex (sumEquiv (d / 2)) (sumEquiv (d / 2)) X) 0 0
          (0 : CMatrix (Fin (d % 2)))) := by
  rw [encCh_apply]
  ext a b
  obtain ⟨s, rfl⟩ := (selEquiv d).symm.surjective a
  obtain ⟨t, rfl⟩ := (selEquiv d).symm.surjective b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, selSumEquiv_apply,
    Equiv.apply_symm_apply]
  rcases t with q | v
  · rw [mul_encIso_conjTranspose_apply_inl]
    rcases s with p | u
    · rw [encIso_mul_apply_inl]
      simp
    · rw [encIso_mul_apply_inr]
      simp
  · rw [mul_encIso_conjTranspose_apply_inr]
    rcases s with p | u <;> simp

end Encoder

/-! ### The decoder (D15, C51 step 6) -/

section Decoder

variable {d : ℕ}

/-- Kraus operators of the decoder (D15).  `inl c`: `|σ, x⟩⟨c + σ, e⁻¹(inl (σ, x))|` summed over
`(σ, x)` (XOR the selector into the physical control, discard the physical control, keep the
selector as the control).  `inr u`: `|p, 0⟩⟨p, e⁻¹(inr u)|` summed over `p` (measure and prepare
on the unused level). -/
def decKraus (d : ℕ) [NeZero (d / 2)] :
    Fin 2 ⊕ Fin (d % 2) → Matrix (Fin 2 × Fin (d / 2)) (Fin 2 × Fin d) ℂ
  | Sum.inl c => Matrix.of fun y z =>
      if selEquiv d z.2 = Sum.inl y ∧ z.1 = c + y.1 then 1 else 0
  | Sum.inr u => Matrix.of fun y z =>
      if selEquiv d z.2 = Sum.inr u ∧ z.1 = y.1 ∧ y.2 = 0 then 1 else 0

theorem decKraus_inl_apply [NeZero (d / 2)] (c : Fin 2) (y : Fin 2 × Fin (d / 2))
    (z : Fin 2 × Fin d) :
    decKraus d (Sum.inl c) y z = if selEquiv d z.2 = Sum.inl y ∧ z.1 = c + y.1 then 1 else 0 :=
  rfl

theorem decKraus_inr_apply [NeZero (d / 2)] (u : Fin (d % 2)) (y : Fin 2 × Fin (d / 2))
    (z : Fin 2 × Fin d) :
    decKraus d (Sum.inr u) y z =
      if selEquiv d z.2 = Sum.inr u ∧ z.1 = y.1 ∧ y.2 = 0 then 1 else 0 :=
  rfl

/-- A `0/1` matrix whose column `z` has its single `1` in row `f z`, with `f` injective, is an
isometry. -/
private lemma isometry_of_indicator {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (V : Matrix β α ℂ) (f : α → β) (hf : Function.Injective f)
    (hV : ∀ w z, V w z = if f z = w then 1 else 0) : Vᴴ * V = 1 := by
  ext z z'
  rw [Matrix.mul_apply, Finset.sum_eq_single (f z)]
  · rw [Matrix.conjTranspose_apply, hV, hV, if_pos (Eq.refl (f z)), star_one, one_mul,
      Matrix.one_apply]
    by_cases h : z = z'
    · subst h
      simp
    · rw [if_neg h, if_neg (show ¬ (f z' = f z) from fun h' => h (hf h').symm)]
  · intro w _ hw
    rw [Matrix.conjTranspose_apply, hV, if_neg (Ne.symm hw), star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The position `(y, k)` of the single `1` in column `z` of the Stinespring matrix of the
decoder: on the block, `y = e(z.2)` and `k = inl (z.1 - y.1)`; on the unused level `u`,
`y = (z.1, 0)` and `k = inr u`. -/
private def decFun (d : ℕ) [NeZero (d / 2)] (z : Fin 2 × Fin d) :
    (Fin 2 × Fin (d / 2)) × (Fin 2 ⊕ Fin (d % 2)) :=
  Sum.elim (fun y => (y, Sum.inl (z.1 - y.1))) (fun u => ((z.1, 0), Sum.inr u)) (selEquiv d z.2)

/-- A left inverse of `decFun`. -/
private def decInv (d : ℕ) (w : (Fin 2 × Fin (d / 2)) × (Fin 2 ⊕ Fin (d % 2))) :
    Fin 2 × Fin d :=
  Sum.elim (fun c => (c + w.1.1, (selEquiv d).symm (Sum.inl w.1)))
    (fun u => (w.1.1, (selEquiv d).symm (Sum.inr u))) w.2

private lemma decInv_decFun (d : ℕ) [NeZero (d / 2)] (z : Fin 2 × Fin d) :
    decInv d (decFun d z) = z := by
  obtain ⟨p, a⟩ := z
  rcases h : selEquiv d a with y | u
  · simp only [decFun, decInv, h, Sum.elim_inl, sub_add_cancel]
    rw [← h, Equiv.symm_apply_apply]
  · simp only [decFun, decInv, h, Sum.elim_inr]
    rw [← h, Equiv.symm_apply_apply]

private lemma decFun_injective (d : ℕ) [NeZero (d / 2)] : Function.Injective (decFun d) :=
  Function.LeftInverse.injective (decInv_decFun d)

private lemma decKraus_eq_ind [NeZero (d / 2)] (k : Fin 2 ⊕ Fin (d % 2))
    (y : Fin 2 × Fin (d / 2)) (z : Fin 2 × Fin d) :
    decKraus d k y z = if decFun d z = (y, k) then 1 else 0 := by
  obtain ⟨p, a⟩ := z
  rcases h : selEquiv d a with y₀ | u₀ <;> rcases k with c | u
  · simp only [decKraus_inl_apply, decFun, h, Sum.elim_inl, Prod.mk.injEq, Sum.inl.injEq,
      sub_eq_iff_eq_add]
    by_cases hy : y₀ = y
    · subst hy
      simp
    · simp [hy]
  · simp [decKraus_inr_apply, decFun, h]
  · simp [decKraus_inl_apply, decFun, h]
  · obtain ⟨y1, y2⟩ := y
    simp only [decKraus_inr_apply, decFun, h, Sum.elim_inr, Prod.mk.injEq, Sum.inr.injEq]
    rcases eq_or_ne u₀ u with rfl | h1
    · rcases eq_or_ne p y1 with rfl | h2
      · rcases eq_or_ne y2 0 with rfl | h3
        · simp
        · simp [h3, Ne.symm h3]
      · simp [h2]
    · simp [h1]

theorem decKraus_complete (d : ℕ) [NeZero (d / 2)] :
    ∑ k, (decKraus d k)ᴴ * decKraus d k = 1 :=
  (TC.stine_isometry_iff (decKraus d)).mp
    (isometry_of_indicator (TC.stine (decKraus d)) (decFun d) (decFun_injective d)
      (fun w z => by simp only [TC.stine_apply, decKraus_eq_ind, Prod.mk.eta]))

/-- The decoder `Dec : Fin 2 × Fin d → Fin 2 × Fin (d / 2)` of D15. -/
def decCh (d : ℕ) [NeZero (d / 2)] : Channel (Fin 2 × Fin d) (Fin 2 × Fin (d / 2)) :=
  krausChannel (decKraus d) (decKraus_complete d)

theorem decCh_map [NeZero (d / 2)] : (decCh d).map = MatrixMap.ofKraus (decKraus d) :=
  rfl

/-- Entries of `K Y Kᴴ` for a `0/1` operator `K` whose row `y` has its single `1` in column
`g y`. -/
private lemma indicator_sandwich_apply {α β : Type*} [Fintype α] [DecidableEq α]
    (K : Matrix β α ℂ) (g : β → α) (hK : ∀ y z, K y z = if z = g y then 1 else 0)
    (Y : Matrix α α ℂ) (y y' : β) :
    (K * Y * Kᴴ) y y' = Y (g y) (g y') := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hK, star_ite_one_zero, boole_mul,
    mul_boole, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma decKraus_inl_eq [NeZero (d / 2)] (c : Fin 2) (y : Fin 2 × Fin (d / 2))
    (z : Fin 2 × Fin d) :
    decKraus d (Sum.inl c) y z =
      if z = (c + y.1, (selEquiv d).symm (Sum.inl y)) then 1 else 0 := by
  rw [decKraus_inl_apply]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩
    exact Prod.ext h2 (by rw [← h1, Equiv.symm_apply_apply])
  · rintro rfl
    exact ⟨by simp, rfl⟩

private lemma decKraus_inl_sandwich [NeZero (d / 2)] (c : Fin 2) (Y : CMatrix (Fin 2 × Fin d))
    (y y' : Fin 2 × Fin (d / 2)) :
    (decKraus d (Sum.inl c) * Y * (decKraus d (Sum.inl c))ᴴ) y y' =
      Y (c + y.1, (selEquiv d).symm (Sum.inl y)) (c + y'.1, (selEquiv d).symm (Sum.inl y')) :=
  indicator_sandwich_apply _
    (fun y : Fin 2 × Fin (d / 2) => (c + y.1, (selEquiv d).symm (Sum.inl y)))
    (decKraus_inl_eq c) Y y y'

/-- The measure-and-prepare operators of the unused levels kill a matrix whose rows at the
unused levels vanish. -/
private lemma decKraus_inr_mul_eq_zero [NeZero (d / 2)] (u : Fin (d % 2))
    (Y : CMatrix (Fin 2 × Fin d))
    (hY : ∀ z z' : Fin 2 × Fin d, selEquiv d z.2 = Sum.inr u → Y z z' = 0) :
    decKraus d (Sum.inr u) * Y = 0 := by
  ext y z'
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [decKraus_inr_apply]
  split_ifs with h
  · rw [hY z z' h.1, mul_zero]
  · rw [zero_mul]

section PadEntries

variable {n r : Type*} (Z : Matrix (n ⊕ n) (n ⊕ n) ℂ)

private lemma padSwitch_ll (w w' : n) :
    padSwitch (r := r) Z (Sum.inl (Sum.inl w)) (Sum.inl (Sum.inl w')) =
      Z (Sum.inl w) (Sum.inl w') :=
  rfl

private lemma padSwitch_lr (w w' : n) :
    padSwitch (r := r) Z (Sum.inl (Sum.inl w)) (Sum.inr (Sum.inl w')) =
      Z (Sum.inl w) (Sum.inr w') :=
  rfl

private lemma padSwitch_rl (w w' : n) :
    padSwitch (r := r) Z (Sum.inr (Sum.inl w)) (Sum.inl (Sum.inl w')) =
      Z (Sum.inr w) (Sum.inl w') :=
  rfl

private lemma padSwitch_rr (w w' : n) :
    padSwitch (r := r) Z (Sum.inr (Sum.inl w)) (Sum.inr (Sum.inl w')) =
      Z (Sum.inr w) (Sum.inr w') :=
  rfl

private lemma padSwitch_inl_inr (u : r) (w : (n ⊕ r) ⊕ (n ⊕ r)) :
    padSwitch Z (Sum.inl (Sum.inr u)) w = 0 := by
  rcases w with (w | w) | (w | w) <;> rfl

private lemma padSwitch_inr_inr (u : r) (w : (n ⊕ r) ⊕ (n ⊕ r)) :
    padSwitch Z (Sum.inr (Sum.inr u)) w = 0 := by
  rcases w with (w | w) | (w | w) <;> rfl

end PadEntries

/-- `decCh_block` for any matrix `Y` with the entries of the transported `padSwitch Z`. -/
private lemma decCh_block_aux [NeZero (d / 2)]
    (Z : Matrix ((Fin (d / 2) ⊕ Fin (d / 2)) ⊕ (Fin (d / 2) ⊕ Fin (d / 2)))
      ((Fin (d / 2) ⊕ Fin (d / 2)) ⊕ (Fin (d / 2) ⊕ Fin (d / 2))) ℂ)
    (Y : CMatrix (Fin 2 × Fin d))
    (hYapply : ∀ z z' : Fin 2 × Fin d, Y z z' =
      padSwitch Z (Sum.map (selSumEquiv d) (selSumEquiv d) (sumEquiv d z))
        (Sum.map (selSumEquiv d) (selSumEquiv d) (sumEquiv d z'))) :
    (decCh d).map Y =
      Matrix.reindex (sumEquiv (d / 2)).symm (sumEquiv (d / 2)).symm (selectorDecode Z) := by
  have hτ : ∀ p : Fin 2 × Fin (d / 2),
      selSumEquiv d ((selEquiv d).symm (Sum.inl p)) = Sum.inl (sumEquiv (d / 2) p) := by
    intro p
    rw [selSumEquiv_apply, Equiv.apply_symm_apply, Sum.map_inl]
  have hrow : ∀ (u : Fin (d % 2)) (z z' : Fin 2 × Fin d),
      selEquiv d z.2 = Sum.inr u → Y z z' = 0 := by
    rintro u ⟨p, a⟩ z' hz
    change selEquiv d a = Sum.inr u at hz
    have hτu : selSumEquiv d a = Sum.inr u := by
      rw [selSumEquiv_apply, hz, Sum.map_inr, id_eq]
    rw [hYapply]
    rcases fin2_cases p with rfl | rfl
    · rw [sumEquiv_zero, Sum.map_inl, hτu]
      exact padSwitch_inl_inr Z u _
    · rw [sumEquiv_one, Sum.map_inr, hτu]
      exact padSwitch_inr_inr Z u _
  have hK : ∀ u : Fin (d % 2), decKraus d (Sum.inr u) * Y = 0 :=
    fun u => decKraus_inr_mul_eq_zero u Y (hrow u)
  rw [decCh_map, TC.ofKraus_apply, Fintype.sum_sum_type]
  simp only [hK, Matrix.zero_mul, Finset.sum_const_zero, add_zero]
  ext ⟨y1, y2⟩ ⟨y1', y2'⟩
  rw [Matrix.sum_apply, Fin.sum_univ_two, decKraus_inl_sandwich, decKraus_inl_sandwich, hYapply,
    hYapply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, selectorDecode,
    Matrix.of_apply, Fintype.sum_bool]
  rcases fin2_cases y1 with rfl | rfl <;> rcases fin2_cases y1' with rfl | rfl <;>
    simp [xorIndex, fin2_one_add_one, padSwitch_ll, padSwitch_lr, padSwitch_rl, padSwitch_rr,
      hτ] <;>
    ring

/-- **C51 step 6**: on the padded block (control-first form of `padSwitch Z`, transported along
`selSumEquiv d` and `sumEquiv d`), the decoder is `Selector.selectorDecode`, read back in the
control-first convention of `Fin 2 × Fin (d / 2)`. -/
theorem decCh_block [NeZero (d / 2)]
    (Z : Matrix ((Fin (d / 2) ⊕ Fin (d / 2)) ⊕ (Fin (d / 2) ⊕ Fin (d / 2)))
      ((Fin (d / 2) ⊕ Fin (d / 2)) ⊕ (Fin (d / 2) ⊕ Fin (d / 2))) ℂ) :
    (decCh d).map
        (Matrix.reindex (sumEquiv d).symm (sumEquiv d).symm
          (Matrix.reindex ((selSumEquiv d).symm.sumCongr (selSumEquiv d).symm)
            ((selSumEquiv d).symm.sumCongr (selSumEquiv d).symm) (padSwitch Z))) =
      Matrix.reindex (sumEquiv (d / 2)).symm (sumEquiv (d / 2)).symm (selectorDecode Z) := by
  refine decCh_block_aux Z _ ?_
  intro z z'
  rfl

end Decoder

/-! ### The selector identity (C51(b)) -/

section Identity

variable (d : ℕ) {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (A : I → CMatrix (Fin (d / 2))) (B : J → CMatrix (Fin (d / 2)))
  (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1)

/-- **C51 steps 2–5**: switching `E(A,B)` with itself, control `|+⟩`, on an encoded input gives
the padded switch of the selector family `selectorKraus A B` on `|+⟩⟨+| ⊗ X` (summand
convention), transported to the control-first convention on `Fin 2 × Fin d`. -/
theorem plusSwitch_encCh (X : CMatrix (Fin 2 × Fin (d / 2))) :
    (plusSwitchChannel (selE d A B) (selE d A B) (selE_complete d A B hA hB)
        (selE_complete d A B hA hB)).map ((encCh d).map X) =
      Matrix.reindex (sumEquiv d).symm (sumEquiv d).symm
        (Matrix.reindex ((selSumEquiv d).symm.sumCongr (selSumEquiv d).symm)
          ((selSumEquiv d).symm.sumCongr (selSumEquiv d).symm)
          (padSwitch (fullSwitch (selectorKraus A B) (selectorKraus A B)
            (ICO.SwitchObservable.plusTarget
              (Matrix.reindex (sumEquiv (d / 2)) (sumEquiv (d / 2)) X))))) := by
  rw [encCh_apply_reindex, plusSwitch_reindex, plusTarget_reindex_target,
    ← fullSwitch_padKraus (selectorKraus A B) (fun u : Fin (d % 2) => Matrix.single u u (1 : ℂ)),
    ← fullSwitch_reindex_target]
  rfl

/-- **C51(b)**, pointwise: decoding the switch of `E(A,B)` with itself (control `|+⟩`) on an
encoded input gives `SW[A,B]`. -/
theorem selector_channel_map [NeZero (d / 2)] (X : CMatrix (Fin 2 × Fin (d / 2))) :
    (decCh d).map ((plusSwitchChannel (selE d A B) (selE d A B) (selE_complete d A B hA hB)
        (selE_complete d A B hA hB)).map ((encCh d).map X)) =
      (fullSwitchChannel A B hA hB).map X := by
  rw [plusSwitch_encCh d A B hA hB X, decCh_block, selector_switch,
    fullSwitch_reindex A B hA hB X]

/-- **C51(b)** (the selector identity): `Dec ∘ plusSwitch(E, E) ∘ Enc = SW[A,B]` as channels, with
`E = E(A,B)`. -/
theorem selector_channel [NeZero (d / 2)] :
    (decCh d).comp ((plusSwitchChannel (selE d A B) (selE d A B) (selE_complete d A B hA hB)
        (selE_complete d A B hA hB)).comp (encCh d)) =
      fullSwitchChannel A B hA hB :=
  TC.channel_ext (LinearMap.ext fun X => selector_channel_map d A B hA hB X)

end Identity

end
end Indefinite.LC
