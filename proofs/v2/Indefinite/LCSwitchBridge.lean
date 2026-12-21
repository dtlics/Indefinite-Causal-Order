import Indefinite.SimulationEdges
import Indefinite.Visibility
import Indefinite.Selector
import Indefinite.TCKraus

/-!
# LC glue: the switch in its two conventions (`LCSwitchBridge`)

Paper: Section 1 (`intro.tex`, eq. `(switch)`: `S_ij = |0⟩⟨0| ⊗ B_j A_i + |1⟩⟨1| ⊗ A_i B_j`, the
control written first, so that `A` acts first when the control is `|0⟩`), Theorem 2
(`thm:simulation-summary`: "the lower bound holds even when `A = B` and the control starts in
`|+⟩`"), Section 3 (`lower.tex`, the paragraph "To use identical boxes, store the desired control in
a selector …") and Appendix B (`force.tex`, `sec:completion`: "Store the desired control in the
selector and switch `E` with itself with physical control `|+⟩`. […] Discarding the physical
control gives `SW[A,B]`").

Plan: Tier C outline 5.4 (row `LCSwitchBridge`: `fullSwitch_reindex`,
`plusSwitch_eq_comp`); lower-bound outline 5.5 (`LCSwitchBridge`), claim C51 steps 2–3 (the two
bridges of the selector argument), claim C56 step 2 (`plusSwitchChannel A A =
(fullSwitchChannel A A).comp Enc₊`) and flag FL-13 (the conventions of `switchKrausFull`,
`selectorKraus` and the XOR decoder agree).  Consumer: `LCSelector` (claim C51,
`selector_channel`), and through it `LCGadget` and `LCMain` (claim C56).

## Conventions

The project writes control ⊗ target in two ways.

* *Control first*, on `Fin 2 × Fin m` (`SimulationEdges`): `switchKrausFull A B`,
  `fullSwitchChannel A B hA hB` (`SW[A,B]`), the isometry `plusEncode m : |t⟩ ↦ |+⟩|t⟩`, ICO's
  `EmbeddedSwitch.switchKraus` and `plusSwitchChannel A B hA hB` (the control prepared in `|+⟩`;
  a channel from the target).
* *Control as the summand*, on `Fin m ⊕ Fin m` with `inl` the control `|0⟩` (`Visibility`,
  `Selector`, ICO `SwitchObservable`): `switchKraus A B = fromBlocks (B * A) 0 0 (A * B)`,
  `fullSwitch A B X = ∑ᵢ ∑ⱼ switchKraus (A i) (B j) * X * (switchKraus (A i) (B j))ᴴ`,
  `plusTarget ρ` (that is `|+⟩⟨+| ⊗ ρ`: `ρ / 2` in all four blocks), `selectorKraus`,
  `selectorDecode`.

`sumEquiv m : Fin 2 × Fin m ≃ Fin m ⊕ Fin m` (`(0, x) ↦ inl x`, `(1, x) ↦ inr x`; called `σ` in
the plan) translates between them.  Matrices are transported by `Matrix.reindex`, and
`Matrix.reindex e e M i j = M (e.symm i) (e.symm j)`.  So `Matrix.reindex (sumEquiv m) (sumEquiv m)`
goes from the control-first form to the summand form, and
`Matrix.reindex (sumEquiv m).symm (sumEquiv m).symm` goes back.  The ICO name `switchKraus`
exists in two namespaces; both are always written in full here.

`encPlus m : Channel (Fin m) (Fin 2 × Fin m)` is C56's `Enc₊ = ofKraus plusEncode`, the channel
`ρ ↦ plusEncode ρ plusEncodeᴴ` of the isometry `plusEncode m` (a `TC.isoChannel`).

Every statement holds for every `m`, including `m = 0`, and for all Kraus families (complete
families where a channel is formed).

## Main statements

* `sumEquiv` with its `simp` equations, and `reindex_sumEquiv` (the four control blocks of a
  control-first matrix);
* `switchKrausFull_reindex` : `reindex σ σ (switchKrausFull A B) = switchKraus A B` (C51 step 2;
  FL-13: both are `fromBlocks (B * A) 0 0 (A * B)`);
* `fullSwitch_reindex` (**bridge 1**, C51 step 2) : `(fullSwitchChannel A B hA hB).map X =
  reindex σ⁻¹ σ⁻¹ (fullSwitch A B (reindex σ σ X))`, and its transported form
  `reindex_fullSwitchChannel_map`;
* `plusEncode_isometry`, `encPlus`, `encPlus_map`, `encPlus_apply`;
* `plusEncode_conj` (**bridge 2**, C51 step 3) : `plusEncode ρ plusEncodeᴴ =
  reindex σ⁻¹ σ⁻¹ (plusTarget ρ)`;
* `plusSwitch_eq_comp` (C56 step 2) : `plusSwitchChannel A B hA hB =
  (fullSwitchChannel A B hA hB).comp (encPlus m)` as channels.  It is stated for any two
  families; C56 and `LCSelector` use it with `B = A`;
* `plusSwitch_reindex` (C51 steps 2–3 combined) : `(plusSwitchChannel A B hA hB).map ρ =
  reindex σ⁻¹ σ⁻¹ (fullSwitch A B (plusTarget ρ))`, the form in which `LCSelector` meets
  `Selector.selector_switch`, and its transported form `reindex_plusSwitchChannel_map`;
* naturality of the summand form under a relabelling `e : n ≃ n'` of the target, used to
  transport the selector channel `E` along `selEquiv` (C51 step 5): `switchKraus_reindex_target`,
  `plusTarget_reindex_target`, `fullSwitch_reindex_target` (the target relabelled by `e`, the
  control-plus-target space by `e.sumCongr e`).

How `LCSelector` combines them (C51 steps 2–7): `plusSwitch_reindex` turns the switch of `E` with
itself into `fullSwitch E E (plusTarget ρ)`; `plusTarget_reindex_target` and
`fullSwitch_reindex_target` move it to the selector block; `Selector.selector_switch` gives
`fullSwitch A B`; `fullSwitch_reindex` turns that back into `SW[A,B]`.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite.LC
noncomputable section

/-! ### Control first versus control as the summand -/

section SumEquiv

/-- `Fin 2 × Fin m ≃ Fin m ⊕ Fin m`, `(0, x) ↦ inl x` and `(1, x) ↦ inr x` (the plan's `σ`): the
control-first convention of `SimulationEdges` against the summand convention of `Visibility`,
`Selector` and `ICO.SwitchObservable`, where `inl` is the control `|0⟩`. -/
def sumEquiv (m : ℕ) : Fin 2 × Fin m ≃ Fin m ⊕ Fin m where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun s := Sum.elim (fun x => ((0 : Fin 2), x)) (fun x => ((1 : Fin 2), x)) s
  left_inv := by
    rintro ⟨c, x⟩
    fin_cases c <;> rfl
  right_inv := by
    rintro (x | x) <;> rfl

theorem sumEquiv_apply (m : ℕ) (p : Fin 2 × Fin m) :
    sumEquiv m p = if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2 :=
  rfl

theorem sumEquiv_symm_apply (m : ℕ) (s : Fin m ⊕ Fin m) :
    (sumEquiv m).symm s = Sum.elim (fun x => ((0 : Fin 2), x)) (fun x => ((1 : Fin 2), x)) s :=
  rfl

@[simp] theorem sumEquiv_zero (m : ℕ) (x : Fin m) : sumEquiv m (0, x) = Sum.inl x :=
  rfl

@[simp] theorem sumEquiv_one (m : ℕ) (x : Fin m) : sumEquiv m (1, x) = Sum.inr x :=
  rfl

@[simp] theorem sumEquiv_symm_inl (m : ℕ) (x : Fin m) :
    (sumEquiv m).symm (Sum.inl x) = (0, x) :=
  rfl

@[simp] theorem sumEquiv_symm_inr (m : ℕ) (x : Fin m) :
    (sumEquiv m).symm (Sum.inr x) = (1, x) :=
  rfl

/-- A control-first matrix in the summand convention, by its four control blocks: block `(c, c')`
is `x, y ↦ X (c, x) (c', y)`. -/
theorem reindex_sumEquiv {α : Type*} {m : ℕ} (X : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) α) :
    Matrix.reindex (sumEquiv m) (sumEquiv m) X =
      Matrix.fromBlocks (Matrix.of fun x y => X (0, x) (0, y))
        (Matrix.of fun x y => X (0, x) (1, y)) (Matrix.of fun x y => X (1, x) (0, y))
        (Matrix.of fun x y => X (1, x) (1, y)) := by
  ext (x | x) (y | y) <;> rfl

end SumEquiv

/-! ### Bridge 1: `SW[A,B]` in the summand convention (C51 step 2) -/

section Bridge1

variable {m : ℕ}

/-- The Kraus map of `SW[A,B]` (definitional). -/
theorem fullSwitchChannel_map {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (A : I → CMatrix (Fin m)) (B : J → CMatrix (Fin m))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (fullSwitchChannel A B hA hB).map =
      MatrixMap.ofKraus (fun ij : I × J => switchKrausFull (A ij.1) (B ij.2)) :=
  rfl

/-- The switch Kraus operator of `SimulationEdges`, transported to the summand convention, is the
one of `ICO.SwitchObservable` (FL-13): both are `|0⟩⟨0| ⊗ B A + |1⟩⟨1| ⊗ A B`, that is
`fromBlocks (B * A) 0 0 (A * B)`. -/
theorem switchKrausFull_reindex (A B : CMatrix (Fin m)) :
    Matrix.reindex (sumEquiv m) (sumEquiv m) (switchKrausFull A B) =
      ICO.SwitchObservable.switchKraus A B := by
  ext (x | x) (y | y) <;> simp [switchKrausFull, ICO.SwitchObservable.switchKraus]

/-- Bridge 1 in transported form: `SW[A,B]` on `Fin 2 × Fin m`, read in the summand convention, is
`Visibility.fullSwitch` on `Fin m ⊕ Fin m`. -/
theorem reindex_fullSwitchChannel_map {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (A : I → CMatrix (Fin m)) (B : J → CMatrix (Fin m))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) (X : CMatrix (Fin 2 × Fin m)) :
    Matrix.reindex (sumEquiv m) (sumEquiv m) ((fullSwitchChannel A B hA hB).map X) =
      fullSwitch A B (Matrix.reindex (sumEquiv m) (sumEquiv m) X) := by
  rw [fullSwitchChannel_map, ← TC.ofKraus_reindex (sumEquiv m) (sumEquiv m)]
  simp only [switchKrausFull_reindex, TC.ofKraus_apply, fullSwitch, Fintype.sum_prod_type]

/-- **Bridge 1** (C51 step 2): `SW[A,B]` on `Fin 2 × Fin m` is `Visibility.fullSwitch` on
`Fin m ⊕ Fin m`, transported along `sumEquiv m`. -/
theorem fullSwitch_reindex {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin m)) (B : J → CMatrix (Fin m)) (hA : ∑ i, (A i)ᴴ * A i = 1)
    (hB : ∑ j, (B j)ᴴ * B j = 1) (X : CMatrix (Fin 2 × Fin m)) :
    (fullSwitchChannel A B hA hB).map X =
      Matrix.reindex (sumEquiv m).symm (sumEquiv m).symm
        (fullSwitch A B (Matrix.reindex (sumEquiv m) (sumEquiv m) X)) := by
  rw [← reindex_fullSwitchChannel_map A B hA hB X, ← Matrix.reindex_symm, Equiv.symm_apply_apply]

end Bridge1

/-! ### The control prepared in `|+⟩` (C51 step 3, C56 step 2) -/

section Plus

variable {m : ℕ}

/-- `plusEncode m : |t⟩ ↦ |+⟩|t⟩` is an isometry. -/
theorem plusEncode_isometry (m : ℕ) : (plusEncode m)ᴴ * plusEncode m = 1 := by
  have h1 : switchKrausFull (1 : CMatrix (Fin m)) 1 = 1 := by
    rw [SimulationEdgesAux.switchKrausFull_eq_ctrlBlock, Matrix.mul_one,
      SimulationEdgesAux.ctrlBlock_one]
  have h2 : ICO.EmbeddedSwitch.switchKraus (1 : CMatrix (Fin m)) 1 = plusEncode m := by
    rw [← SimulationEdgesAux.switchKrausFull_mul_plusEncode, h1, Matrix.one_mul]
  have h3 := embeddedSwitchKraus_complete (fun _ : Unit => (1 : CMatrix (Fin m)))
    (fun _ : Unit => (1 : CMatrix (Fin m))) (by simp) (by simp)
  simpa [h2] using h3

/-- `Enc₊` (claim C56): prepare the control in `|+⟩`, `ρ ↦ plusEncode ρ plusEncodeᴴ`. -/
def encPlus (m : ℕ) : Channel (Fin m) (Fin 2 × Fin m) :=
  TC.isoChannel (plusEncode m) (plusEncode_isometry m)

/-- The Kraus map of `Enc₊` (definitional); this is the form of `fullSwitch_prepare_plus`. -/
theorem encPlus_map (m : ℕ) :
    (encPlus m).map = MatrixMap.ofKraus (fun _ : Unit => plusEncode m) :=
  rfl

@[simp] theorem encPlus_apply (ρ : CMatrix (Fin m)) :
    (encPlus m).map ρ = plusEncode m * ρ * (plusEncode m)ᴴ :=
  TC.isoChannel_apply _ _ ρ

/-- **Bridge 2** (C51 step 3): `|+⟩⟨+| ⊗ ρ`, written control first, is `plusTarget ρ` transported
along `sumEquiv m`.  Entrywise: `plusEncode` has the entries `1/√2`, so the product has the
entries `ρ / 2` in all four control blocks. -/
theorem plusEncode_conj (ρ : CMatrix (Fin m)) :
    plusEncode m * ρ * (plusEncode m)ᴴ =
      Matrix.reindex (sumEquiv m).symm (sumEquiv m).symm (ICO.SwitchObservable.plusTarget ρ) := by
  rw [← Matrix.reindex_symm, Equiv.eq_symm_apply]
  ext (x | x) (y | y) <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, sumEquiv_symm_inl, sumEquiv_symm_inr,
      Matrix.mul_apply, Matrix.conjTranspose_apply, plusEncode, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, SimulationEdgesAux.star_ite_aux, star_zero,
      mul_ite, mul_zero, SimulationEdgesAux.star_sqrt2_inv, ICO.SwitchObservable.plusTarget,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul] <;>
    rw [mul_right_comm, SimulationEdgesAux.sqrt2_inv_sq]

/-- C56 step 2: the switch with control `|+⟩` is `SW[A,B]` after `Enc₊`, as channels
(`fullSwitch_prepare_plus` and `plusSwitchChannel_map`).  C56 and `LCSelector` use it with
`B = A`. -/
theorem plusSwitch_eq_comp {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin m)) (B : J → CMatrix (Fin m)) (hA : ∑ i, (A i)ᴴ * A i = 1)
    (hB : ∑ j, (B j)ᴴ * B j = 1) :
    plusSwitchChannel A B hA hB = (fullSwitchChannel A B hA hB).comp (encPlus m) :=
  TC.channel_ext
    ((plusSwitchChannel_map A B hA hB).trans (fullSwitch_prepare_plus A B hA hB).symm)

/-- Bridges 1 and 2 combined (C51 steps 2–3): the switch with control `|+⟩`, read in the summand
convention, is `fullSwitch A B (plusTarget ρ)` (Visibility's `switchOutput A B ρ`). -/
theorem plusSwitch_reindex {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin m)) (B : J → CMatrix (Fin m)) (hA : ∑ i, (A i)ᴴ * A i = 1)
    (hB : ∑ j, (B j)ᴴ * B j = 1) (ρ : CMatrix (Fin m)) :
    (plusSwitchChannel A B hA hB).map ρ =
      Matrix.reindex (sumEquiv m).symm (sumEquiv m).symm
        (fullSwitch A B (ICO.SwitchObservable.plusTarget ρ)) := by
  rw [plusSwitch_eq_comp A B hA hB, TC.channel_comp_map, LinearMap.comp_apply, encPlus_apply,
    plusEncode_conj, fullSwitch_reindex, ← Matrix.reindex_symm, Equiv.apply_symm_apply]

/-- `plusSwitch_reindex` in transported form. -/
theorem reindex_plusSwitchChannel_map {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (A : I → CMatrix (Fin m)) (B : J → CMatrix (Fin m))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) (ρ : CMatrix (Fin m)) :
    Matrix.reindex (sumEquiv m) (sumEquiv m) ((plusSwitchChannel A B hA hB).map ρ) =
      fullSwitch A B (ICO.SwitchObservable.plusTarget ρ) := by
  rw [plusSwitch_reindex, ← Matrix.reindex_symm, Equiv.apply_symm_apply]

end Plus

/-! ### Relabelling the target in the summand convention (used by C51 step 5)

A relabelling `e : n ≃ n'` of the target acts on control ⊗ target `n ⊕ n` by `e.sumCongr e`; the
switch, the `|+⟩` preparation and the switch Kraus operators commute with it.  `LCSelector` uses
this with `e` built from `selEquiv`, to move the selector channel `E` from `Fin d` to the selector
block. -/

section TargetNaturality

variable {n n' : Type*} [Fintype n] [Fintype n']

theorem switchKraus_reindex_target (e : n ≃ n') (A B : Matrix n n ℂ) :
    ICO.SwitchObservable.switchKraus (Matrix.reindex e e A) (Matrix.reindex e e B) =
      Matrix.reindex (e.sumCongr e) (e.sumCongr e) (ICO.SwitchObservable.switchKraus A B) := by
  simp only [ICO.SwitchObservable.switchKraus, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  ext (i | i) (j | j) <;> simp

omit [Fintype n] [Fintype n'] in
theorem plusTarget_reindex_target (e : n ≃ n') (ρ : Matrix n n ℂ) :
    ICO.SwitchObservable.plusTarget (Matrix.reindex e e ρ) =
      Matrix.reindex (e.sumCongr e) (e.sumCongr e) (ICO.SwitchObservable.plusTarget ρ) := by
  ext (i | i) (j | j) <;> simp [ICO.SwitchObservable.plusTarget]

/-- The switch commutes with relabelling the target: relabel the Kraus operators by `e` and the
input by `e.sumCongr e`, and the output is relabelled by `e.sumCongr e`. -/
theorem fullSwitch_reindex_target {ι κ : Type*} [Fintype ι] [Fintype κ] (e : n ≃ n')
    (A : ι → Matrix n n ℂ) (B : κ → Matrix n n ℂ) (X : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    fullSwitch (fun i => Matrix.reindex e e (A i)) (fun j => Matrix.reindex e e (B j))
        (Matrix.reindex (e.sumCongr e) (e.sumCongr e) X) =
      Matrix.reindex (e.sumCongr e) (e.sumCongr e) (fullSwitch A B X) := by
  simp only [fullSwitch, switchKraus_reindex_target]
  simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  ext a b
  simp only [Matrix.sum_apply, Matrix.submatrix_apply]

end TargetNaturality

end
end Indefinite.LC
