import Indefinite.LCHistory

/-!
# Lower core: compressions by a box and label operators (`LCInsertionsA`)

The first part of `LCInsertions`, split at the boundary between the algebra of one box and the
slots of the purified model (consumers import `LCInsertions`, which re-exports this file).  It
holds the box-level content of the local centering lemmas L1–L4 of the lower-core plan and the
label operators `regOp t Q` on one environment register.

**Paper.**  Section 3 (`lower.tex`, `sec:causal`): a test `B_{Ht}` on `R` and the environments
through `t` is centered if `T_t† B_{Ht} T_t = 0`; the example test is centered because `v_t` is
fresh, and `T_i† ∂_H T_i = 0` because `H` is traceless and acts on a fresh Bell half.
Appendix B (`force.tex`, `app:variation`): an insertion `E` replacing an isometry `T` is centered
if `T†E = 0`; the examples are a traceless operator on a fresh Bell half and the sign of a fair
coin choosing a trace-preserving operation.  `force.tex`, `sec:follow`: the sign `y_t` stays fair
after both environment registers at `t` are specified, so the coefficient is centered.

**Plan.**  Tier C outline Part 5.2 (row `LCInsertions`: L1–L4, H6) and R11 (the
purified model is LC's); lower-bound outline 2.B (L1)–(L4) and (H6), D10, and the §5.3 entry
`LCInsertions` (`FairSignBox`, `fairSign_test_centered`, `fairSign_deriv_centered`,
`traceless_fresh_centered`, `label_restrict`, `slot_compression`).

## Contents

* `labProj p` (the projector onto the labels satisfying `p`) and `coinSign` (`(-1)^f`).
* Boxes `V W : Matrix (b × Lab) a ℂ` (output `b` first, label second, as `TC.stine`), Kraus
  operators `TC.krausOf V l`:
  * `compress_eq_sum`: `Vᴴ (O ⊗ Q) W = Σ_{l,l'} Q l l' • K_lᴴ O K'_{l'}` (the compression formula
    behind H6; for Gram-form boxes it is `TC.EnvBox.gram_insertion`);
  * L4 at the box level: `compress_labProj` (a label projector keeps the diagonal terms of its
    labels) and `compress_restrict` (a label operator supported on the image of an injective
    relabelling `e` only sees the box restricted to that image);
  * L1: `FairSign V Q` (flipping the coin negates every term of the compression),
    `FairSign.of_odd` (`Q` odd under the flip, Gram matrix invariant on the support of `Q`),
    `FairSign.compress_eq_zero`;
  * L2: `FairSignDeriv V W` (flipping the coin negates `K_lᴴ K'_l`),
    `FairSignDeriv.conjTranspose_mul_eq_zero` (`Vᴴ W = 0`);
  * L3: `FreshHalf V e` (on the labels `e (u, v)` the Gram matrix is diagonal and uniform in the
    fresh half `v`), `compress_fresh` (the compression is the partial trace over the fresh half)
    and `FreshHalf.compress_eq_zero`;
  * the plan's product form `FairSignBox V` (`K_{(f,l')} = 2^{-1/2} O_f K^{base}_{l'}` with
    isometries `O_f`), `FairSignBox.fairSign` (L1 for `coinSign ⊗ Q'`) and
    `FairSignBox.fairSignDeriv` (L2).
* Label operators on register `t`: `regOp t Q` on `R × Env L Lab` (`Q` on the label of register
  `t`, zero convention on a blank register), with `suppLE_regOp`, `SuppLT.mul_regOp_comm`,
  `SuppLT.suppLE_mul_regOp`, the algebra (`regOp_zero`, `_add`, `_smul`, `_mul`,
  `_conjTranspose`) and the bridge to the register layouts of `TCRegisters`
  (`lens_op_eq_regOp`, `refEnv_op1_slotIn_eq_regOp`, `refEnv_op1_slotOut_eq_regOp`).

## Conventions

* `TC.krausOf V l x y = V (x, l) y`; the compression of a label operator `Q` by the box `V` is
  `Vᴴ * (1 ⊗ₖ Q) * V` (no new name: this is the left side of `TC.EnvBox.gram_insertion` with
  `O = 1`).
* A fair coin `f : Bool` has sign `(-1)^f` (`coinSign`, `true ↦ -1`).  "Flipping the coin" is
  an arbitrary permutation `σ` of the labels, so labels that carry no coin (`bot`, `unused`) are
  allowed: they are fixed by `σ` and the termwise condition of `FairSign` holds there when `Q`
  vanishes on them or the box has no amplitude on them.
* `regOp t Q` follows the zero convention of `TC.Lens.op`: it vanishes where register `t` is
  blank, so `regOp t 1` is the projector onto "register `t` is filled".  Slot operators always
  fill their register, so compressions only see `Q` on the labels.

## Deviations from the plans

* The plan's `FairSignBox` (product labels `Bool × Lab'`) is kept, with its field `eq` in Kraus
  form; the slot-level lemmas use the more general `FairSign`/`FairSignDeriv`, because the
  regime-2 labels (`Lab2`: `ord f u v`, `mark f u v`, `ret f u v`, `bot`, `unused`) are not a
  product with `Bool`.
* Added: `FreshHalf` and `compress_fresh` (L3 at the box level, with the partial trace over the
  fresh half, which also covers sums of products), `compress_labProj`, `compress_restrict`, and
  the label operators `regOp` with their bridge to `TCRegisters`.

## Proof route

* `compress_eq_sum`: `ext x y`; `Matrix.mul_apply`, `Matrix.conjTranspose_apply`,
  `Matrix.kroneckerMap_apply`, `Fintype.sum_prod_type`, `Matrix.sum_apply`, `Matrix.smul_apply`,
  `TC.krausOf_apply`; both sides are `Σ_{i,l,j,l'} conj (V (i,l) x) O i j Q l l' W (j,l') y`
  (`Finset.sum_comm`, `Finset.mul_sum`, `Finset.sum_mul`, `ring`).
* `compress_restrict`: `compress_eq_sum` on both sides; `TC.krausOf (V.submatrix (Prod.map id e)
  id) p = TC.krausOf V (e p)` by `rfl`; on the left the terms with `l ∉ range e` or
  `l' ∉ range e` vanish (`hQ`), and `Finset.sum_image`/`Function.Injective.sum_comp`-style
  reindexing (`Finset.sum_subset` onto `Finset.univ.image e`) gives the right side.
* `FairSign.compress_eq_zero`: `compress_eq_sum`, `Matrix.mul_one`; reindex the double sum by
  `σ` (`Equiv.sum_comp` twice) and use the hypothesis: `S = -S`, hence `S = 0`
  (`self_eq_neg ℂ`, or `two_smul` and `smul_eq_zero`).
* `FairSignDeriv.conjTranspose_mul_eq_zero`: `← TC.sum_krausOf_conjTranspose_mul`, reindex by
  `σ` (`Equiv.sum_comp`), `Finset.sum_neg_distrib`, `self_eq_neg`.
* `compress_fresh`: `compress_eq_sum`, `Fintype.sum_prod_type`, `hK`, `ite_smul` /
  `smul_ite`, `Finset.sum_ite_eq`; collect `Σ_v X (u,v) (u',v) = partialTraceB X u u'`
  (`Finset.sum_smul`).
* `FairSignBox.fairSign`: `FairSign.of_odd` with the flip of the coin,
  `σ = Equiv.prodCongr Equiv.boolNot (Equiv.refl _)`, `σ (f, l') = (!f, l')`; `coinSign ⊗ Q'`
  is odd (`Matrix.kroneckerMap_apply`, `Matrix.diagonal_apply`, `Bool.not_inj`); on its support
  `f = g`, and `K_{(!f,l')}ᴴ K_{(!f,m')} = |c|² K^bᴴ O_{!f}ᴴ O_{!f} K^b = |c|² K^bᴴ K^b =
  K_{(f,l')}ᴴ K_{(f,m')}` (`eq`, `Matrix.conjTranspose_smul`, `Matrix.smul_mul`,
  `Matrix.mul_smul`, `O_isometry`).
* `FairSignBox.fairSignDeriv`: the same `σ`; `K_{(f,l')}ᴴ K'_{(f,l')} = |c|² (±1) K^bᴴ G K^b`
  by `eq`, `hV'`, `hO'`; the sign flips with `f`.
* `regOp` lemmas: entrywise (`regOp_apply`, `Matrix.mul_apply`, `Fintype.sum_prod_type`).  The
  middle environment of a product with `regOp t Q` ranges over `Function.update κ t w`
  (`w : Option Lab`), and a `SuppLT t` factor forces `w` to be the value of the other side at
  `t` (`cutEnv t (Function.update κ t w) = cutEnv t κ`, `Function.update_eq_self`,
  `Function.update_idem`, `Function.update_comm`).  `suppLE_regOp`: `cutEnv (t+1)` keeps the
  registers `≤ t`, so the condition `update κ t none = update κ' t none` becomes agreement on
  `j < t` once `κ, κ'` agree on `j > t`.
* `lens_op_eq_regOp`: entrywise, `TC.Lens.op_apply`, `TC.Lens.link`; cases on `κ t`, `κ' t`
  and on `ℓ.get`; `(r, Function.update κ t (some s)) = (r', κ')` iff `r = r'`, `κ' t = some s`
  and `update κ t none = update κ' t none` (`Function.update_eq_iff`, `funext`).  No lawfulness
  is needed.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix QIT

namespace Indefinite.LC

noncomputable section

/-! ### Label projectors and the coin sign -/

section Labels

variable {Lab : Type*} [DecidableEq Lab]

/-- The projector `Π^{p}` onto the labels satisfying `p` (LC L4: the tags, `mark`, `ord`,
`fail` branches). -/
def labProj (p : Lab → Prop) [DecidablePred p] : CMatrix Lab :=
  Matrix.diagonal fun l => if p l then 1 else 0

end Labels

/-- The sign `(-1)^f` of a fair coin `f : Bool` (LC L1: `Z_{lab}`; `true` has the sign `-1`). -/
def coinSign : CMatrix Bool :=
  Matrix.diagonal fun f => if f then -1 else 1

/-! ### Compressions by a box (H6, L4 at the box level) -/

section Boxes

variable {a b Lab : Type*} [Fintype b] [Fintype Lab]

/-- **The compression formula** (C1 in Kraus form; LC H6 at the box level): an operator `O ⊗ Q`
after the boxes, `O` on the output and `Q` on the label, pulls back to
`Vᴴ (O ⊗ Q) W = Σ_{l,l'} Q l l' • K_lᴴ O K'_{l'}` with `K = krausOf V`, `K' = krausOf W`. -/
theorem compress_eq_sum (V W : Matrix (b × Lab) a ℂ) (O : CMatrix b) (Q : CMatrix Lab) :
    Vᴴ * (O ⊗ₖ Q) * W = ∑ l, ∑ l', Q l l' • ((TC.krausOf V l)ᴴ * O * TC.krausOf W l') := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply, TC.krausOf_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  calc ∑ j, ∑ l', ∑ i, ∑ l, star (V (i, l) x) * (O i j * Q l l') * W (j, l') y
      = ∑ j, ∑ l', ∑ l, ∑ i, star (V (i, l) x) * (O i j * Q l l') * W (j, l') y :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ l', ∑ i, star (V (i, l) x) * (O i j * Q l l') * W (j, l') y :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l, ∑ j, ∑ l', ∑ i, star (V (i, l) x) * (O i j * Q l l') * W (j, l') y :=
        Finset.sum_comm
    _ = ∑ l, ∑ l', ∑ j, ∑ i, star (V (i, l) x) * (O i j * Q l l') * W (j, l') y :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l, ∑ l', ∑ j, ∑ i, Q l l' * (star (V (i, l) x) * O i j * W (j, l') y) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **(L4) Branch restriction** at the box level: a label projector keeps the branches with its
labels, and the cross terms between different labels vanish. -/
theorem compress_labProj [DecidableEq Lab] (V W : Matrix (b × Lab) a ℂ) (O : CMatrix b)
    (p : Lab → Prop) [DecidablePred p] :
    Vᴴ * (O ⊗ₖ labProj p) * W =
      ∑ l ∈ Finset.univ.filter p, (TC.krausOf V l)ᴴ * O * TC.krausOf W l := by
  rw [compress_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single l]
  · simp [labProj]
  · intro l' _ hl'
    simp [labProj, Matrix.diagonal_apply_ne _ (Ne.symm hl')]
  · intro h
    exact absurd (Finset.mem_univ l) h

/-- **(L4) Restriction to a family of labels**: a label operator supported on the image of an
injective relabelling `e` only sees the boxes restricted to that image. -/
theorem compress_restrict {β : Type*} [Fintype β] {e : β → Lab} (he : Function.Injective e)
    (V W : Matrix (b × Lab) a ℂ) (O : CMatrix b) {Q : CMatrix Lab}
    (hQ : ∀ l l', Q l l' ≠ 0 → (∃ p, e p = l) ∧ ∃ p', e p' = l') :
    Vᴴ * (O ⊗ₖ Q) * W =
      (V.submatrix (Prod.map id e) id)ᴴ * (O ⊗ₖ Q.submatrix e e) *
        W.submatrix (Prod.map id e) id := by
  classical
  rw [compress_eq_sum, compress_eq_sum]
  have hk : ∀ (U : Matrix (b × Lab) a ℂ) (p : β),
      TC.krausOf (U.submatrix (Prod.map id e) id) p = TC.krausOf U (e p) := fun _ _ => rfl
  simp only [hk, Matrix.submatrix_apply]
  have hinner : ∀ l : Lab, ∑ l' : Lab, Q l l' • ((TC.krausOf V l)ᴴ * O * TC.krausOf W l') =
      ∑ p' : β, Q l (e p') • ((TC.krausOf V l)ᴴ * O * TC.krausOf W (e p')) := by
    intro l
    refine (Fintype.sum_of_injective e he _ _ (fun l' hl' => ?_) (fun _ => rfl)).symm
    have hz : Q l l' = 0 := by
      by_contra hne
      exact hl' (hQ l l' hne).2
    rw [hz, zero_smul]
  simp_rw [hinner]
  refine (Fintype.sum_of_injective e he _ _ (fun l hl => ?_) (fun _ => rfl)).symm
  refine Finset.sum_eq_zero fun p' _ => ?_
  have hz : Q l (e p') = 0 := by
    by_contra hne
    exact hl (hQ l (e p') hne).1
  rw [hz, zero_smul]

/-! ### (L1) Fair signs -/

/-- **A fair sign** of the box `V` for the label operator `Q` (LC L1): a permutation `σ` of the
labels (flipping the fair coin) that negates every term `Q l l' • K_lᴴ K_{l'}` of the
compression.  `FairSign.of_odd` gives it from `Q` odd under `σ` and the Gram matrix of the box
invariant under `σ` on the support of `Q`; `FairSignBox.fairSign` is the paper's form. -/
def FairSign (V : Matrix (b × Lab) a ℂ) (Q : CMatrix Lab) : Prop :=
  ∃ σ : Equiv.Perm Lab, ∀ l l',
    Q (σ l) (σ l') • ((TC.krausOf V (σ l))ᴴ * TC.krausOf V (σ l')) =
      -(Q l l' • ((TC.krausOf V l)ᴴ * TC.krausOf V l'))

omit [Fintype Lab] in
theorem FairSign.of_odd {V : Matrix (b × Lab) a ℂ} {Q : CMatrix Lab} (σ : Equiv.Perm Lab)
    (hQ : ∀ l l', Q (σ l) (σ l') = -Q l l')
    (hK : ∀ l l', Q l l' ≠ 0 →
      (TC.krausOf V (σ l))ᴴ * TC.krausOf V (σ l') = (TC.krausOf V l)ᴴ * TC.krausOf V l') :
    FairSign V Q := by
  refine ⟨σ, fun l l' => ?_⟩
  by_cases h : Q l l' = 0
  · rw [hQ, h]
    simp
  · rw [hQ, hK l l' h, neg_smul]

/-- **(L1) A fair sign centers the compression**: `Vᴴ (1 ⊗ Q) V = 0`. -/
theorem FairSign.compress_eq_zero [DecidableEq b] {V : Matrix (b × Lab) a ℂ} {Q : CMatrix Lab}
    (h : FairSign V Q) : Vᴴ * ((1 : CMatrix b) ⊗ₖ Q) * V = 0 := by
  obtain ⟨σ, hσ⟩ := h
  rw [compress_eq_sum]
  simp only [Matrix.mul_one]
  set S := ∑ l, ∑ l', Q l l' • ((TC.krausOf V l)ᴴ * TC.krausOf V l')
  have hneg : S = -S := by
    calc S = ∑ l, ∑ l', Q (σ l) (σ l') • ((TC.krausOf V (σ l))ᴴ * TC.krausOf V (σ l')) := by
          dsimp only [S]
          rw [← Equiv.sum_comp σ]
          exact Finset.sum_congr rfl fun l _ => (Equiv.sum_comp σ _).symm
      _ = ∑ l, ∑ l', -(Q l l' • ((TC.krausOf V l)ᴴ * TC.krausOf V l')) := by
          simp_rw [hσ]
      _ = -S := by
          simp only [Finset.sum_neg_distrib, S]
  ext i j
  have hij : S i j = -(S i j) := by
    simpa only [Matrix.neg_apply] using congrFun (congrFun hneg i) j
  have h2 : (2 : ℂ) * S i j = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hij
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### (L2) Fair-sign derivatives -/

/-- **A fair-sign derivative** (LC L2): flipping the coin (a permutation `σ` of the labels)
negates the diagonal terms `K_lᴴ K'_l` of the box `V` and the insertion `W`
(`K = krausOf V`, `K' = krausOf W`). -/
def FairSignDeriv (V W : Matrix (b × Lab) a ℂ) : Prop :=
  ∃ σ : Equiv.Perm Lab, ∀ l,
    (TC.krausOf V (σ l))ᴴ * TC.krausOf W (σ l) = -((TC.krausOf V l)ᴴ * TC.krausOf W l)

/-- **(L2) A fair-sign derivative is centered**: `Vᴴ W = 0`. -/
theorem FairSignDeriv.conjTranspose_mul_eq_zero {V W : Matrix (b × Lab) a ℂ}
    (h : FairSignDeriv V W) : Vᴴ * W = 0 := by
  obtain ⟨σ, hσ⟩ := h
  rw [← TC.sum_krausOf_conjTranspose_mul V W]
  set S := ∑ l, (TC.krausOf V l)ᴴ * TC.krausOf W l
  have hneg : S = -S := by
    calc S = ∑ l, (TC.krausOf V (σ l))ᴴ * TC.krausOf W (σ l) := (Equiv.sum_comp σ _).symm
      _ = ∑ l, -((TC.krausOf V l)ᴴ * TC.krausOf W l) := by simp_rw [hσ]
      _ = -S := by simp only [Finset.sum_neg_distrib, S]
  ext i j
  have hij : S i j = -(S i j) := by
    simpa only [Matrix.neg_apply] using congrFun (congrFun hneg i) j
  have h2 : (2 : ℂ) * S i j = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hij
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### (L3) Fresh halves -/

/-- **A fresh half** (LC L3): on the labels `e (u, v)` (`e` injective) the box `V` stores its
input in `u` and Bell-pairs its output with the fresh half `v`: the Gram matrix of these Kraus
operators is diagonal and uniform in `v`,
`K_{e(u,v)}ᴴ K_{e(u',v')} = [v = v'] M u u'`. -/
structure FreshHalf {ι φ : Type*} [DecidableEq φ] (V : Matrix (b × Lab) a ℂ)
    (e : ι × φ → Lab) : Prop where
  injective : Function.Injective e
  gram : ∃ M : ι → ι → Matrix a a ℂ, ∀ u v u' v',
    (TC.krausOf V (e (u, v)))ᴴ * TC.krausOf V (e (u', v')) = if v = v' then M u u' else 0

/-- **(L3) The compression on a fresh half is its partial trace**: if the Gram matrix with `O`
inserted is diagonal and uniform in the fresh half `v`, a label operator `X` on `(u, v)`
compresses to `Σ_{u,u'} (Tr_v X) u u' • M u u'`. -/
theorem compress_fresh {ι φ : Type*} [Fintype ι] [Fintype φ] [DecidableEq φ]
    (V W : Matrix (b × (ι × φ)) a ℂ) (O : CMatrix b) (M : ι → ι → Matrix a a ℂ)
    (hK : ∀ u v u' v',
      (TC.krausOf V (u, v))ᴴ * O * TC.krausOf W (u', v') = if v = v' then M u u' else 0)
    (X : CMatrix (ι × φ)) :
    Vᴴ * (O ⊗ₖ X) * W = ∑ u, ∑ u', partialTraceB X u u' • M u u' := by
  rw [compress_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  calc ∑ v, ∑ l', X (u, v) l' • ((TC.krausOf V (u, v))ᴴ * O * TC.krausOf W l')
      = ∑ v, ∑ u', ∑ v', X (u, v) (u', v') • (if v = v' then M u u' else 0) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
        rw [hK]
    _ = ∑ v, ∑ u', X (u, v) (u', v) • M u u' := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u' _ => ?_
        simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = ∑ u', ∑ v, X (u, v) (u', v) • M u u' := Finset.sum_comm
    _ = ∑ u', partialTraceB X u u' • M u u' := by
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [← Finset.sum_smul]
        rfl

/-- **(L3) Traceless on a fresh half**: a label operator `Q` supported on the labels of a fresh
half whose partial trace over the fresh half vanishes is centered, `Vᴴ (1 ⊗ Q) V = 0`. -/
theorem FreshHalf.compress_eq_zero [DecidableEq b] {ι φ : Type*} [Fintype ι] [Fintype φ]
    [DecidableEq φ] {V : Matrix (b × Lab) a ℂ} {e : ι × φ → Lab} (h : FreshHalf V e)
    {Q : CMatrix Lab} (hQ : ∀ l l', Q l l' ≠ 0 → (∃ p, e p = l) ∧ ∃ p', e p' = l')
    (hX : partialTraceB (Q.submatrix e e) = 0) :
    Vᴴ * ((1 : CMatrix b) ⊗ₖ Q) * V = 0 := by
  obtain ⟨he, M, hM⟩ := h
  rw [compress_restrict he V V 1 hQ, compress_fresh _ _ 1 M]
  · simp [hX]
  · intro u v u' v'
    rw [Matrix.mul_one]
    exact hM u v u' v'

/-! ### The plan's fair-sign boxes (product labels) -/

/-- **A fair-sign box** (LC L1, the plan's `FairSignBox`): the labels are `(f, l')` with a fair
coin `f`, and `V = 2^{-1/2} Σ_f |f⟩ ⊗ (O_f ⊗ 1) V_base` with isometries `O_f` on the output
side; the field `eq` states this in Kraus form,
`K_{(f,l')} = 2^{-1/2} O_f K^{base}_{l'}`. -/
structure FairSignBox [DecidableEq b] {Lab' : Type*} (V : Matrix (b × (Bool × Lab')) a ℂ) where
  /-- The operation on the output chosen by the coin. -/
  O : Bool → CMatrix b
  /-- The common part `V_base`. -/
  Vbase : Matrix (b × Lab') a ℂ
  O_isometry : ∀ f, (O f)ᴴ * O f = 1
  eq : ∀ f l', TC.krausOf V (f, l') = (Real.sqrt 2 : ℂ)⁻¹ • (O f * TC.krausOf Vbase l')

variable [DecidableEq b] {Lab' : Type*}

/-- **(L1) for a fair-sign box**: the coin sign times any operator `Q'` on the other labels is a
fair sign, so `Vᴴ (1 ⊗ (Z_f ⊗ Q')) V = ½ Σ_f (-1)^f V_baseᴴ (1 ⊗ Q') V_base = 0`. -/
theorem FairSignBox.fairSign {V : Matrix (b × (Bool × Lab')) a ℂ} (hV : FairSignBox V)
    (Q' : CMatrix Lab') : FairSign V (coinSign ⊗ₖ Q') := by
  let flip : Equiv.Perm Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  refine FairSign.of_odd (Equiv.prodCongr flip (Equiv.refl Lab')) ?_ ?_
  · rintro ⟨f, l'⟩ ⟨g, m'⟩
    simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, flip, Equiv.coe_fn_mk,
      Matrix.kroneckerMap_apply, coinSign, Matrix.diagonal_apply]
    cases f <;> cases g <;> simp
  · rintro ⟨f, l'⟩ ⟨g, m'⟩ hQ
    have hfg : f = g := by
      by_contra hne
      apply hQ
      simp [coinSign, hne]
    subst hfg
    simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, flip, Equiv.coe_fn_mk,
      hV.eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (hV.O (!f))ᴴ, hV.O_isometry, Matrix.one_mul,
      ← Matrix.mul_assoc (hV.O f)ᴴ, hV.O_isometry, Matrix.one_mul]

/-- **(L2) for a fair-sign box**: an insertion `V'` with `K'_{(f,l')} = 2^{-1/2} O'_f
K^{base}_{l'}` and `O_fᴴ O'_f = (-1)^f G` with `G` independent of `f` (for example
`O'_f = (-1)^f O_f G`; this is the computation behind the plan's
`∂V = 2^{-1/2} Σ_f |f⟩ ⊗ (i (-1)^{h⊕f} O_f L ⊗ 1) V_base`) is a fair-sign derivative, so
`Vᴴ V' = 0`. -/
theorem FairSignBox.fairSignDeriv {V V' : Matrix (b × (Bool × Lab')) a ℂ} (hV : FairSignBox V)
    {O' : Bool → CMatrix b} {G : CMatrix b}
    (hV' : ∀ f l', TC.krausOf V' (f, l') = (Real.sqrt 2 : ℂ)⁻¹ • (O' f * TC.krausOf hV.Vbase l'))
    (hO' : ∀ f, (hV.O f)ᴴ * O' f = (if f then -1 else 1 : ℂ) • G) :
    FairSignDeriv V V' := by
  let flip : Equiv.Perm Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  refine ⟨Equiv.prodCongr flip (Equiv.refl Lab'), ?_⟩
  rintro ⟨f, l'⟩
  have hcalc : ∀ g : Bool, (TC.krausOf V (g, l'))ᴴ * TC.krausOf V' (g, l') =
      (if g then -1 else 1 : ℂ) • ((star ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹) •
        ((TC.krausOf hV.Vbase l')ᴴ * G * TC.krausOf hV.Vbase l')) := by
    intro g
    rw [hV.eq g l', hV' g l', Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmid : (TC.krausOf hV.Vbase l')ᴴ * (hV.O g)ᴴ * (O' g * TC.krausOf hV.Vbase l') =
        (if g then -1 else 1 : ℂ) • ((TC.krausOf hV.Vbase l')ᴴ * G * TC.krausOf hV.Vbase l') := by
      calc (TC.krausOf hV.Vbase l')ᴴ * (hV.O g)ᴴ * (O' g * TC.krausOf hV.Vbase l')
          = (TC.krausOf hV.Vbase l')ᴴ * ((hV.O g)ᴴ * O' g) * TC.krausOf hV.Vbase l' := by
            simp only [Matrix.mul_assoc]
        _ = (TC.krausOf hV.Vbase l')ᴴ * ((if g then -1 else 1 : ℂ) • G) *
              TC.krausOf hV.Vbase l' := by rw [hO' g]
        _ = (if g then -1 else 1 : ℂ) • ((TC.krausOf hV.Vbase l')ᴴ * G *
              TC.krausOf hV.Vbase l') := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hmid, smul_comm]
  simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, flip, Equiv.coe_fn_mk]
  rw [hcalc (!f), hcalc f]
  cases f <;> simp

end Boxes

/-! ### Label operators on one environment register -/

section Registers

variable {R : Type} {L : ℕ} {Lab : Type} [DecidableEq R] [DecidableEq Lab]

/-- **The label operator `Q` on register `t`**, on the reference and environment space
`R × Env L Lab`: `Q` on the label held by register `t`, `0` where register `t` is blank (the zero
convention of `TC.Lens.op`), and the identity on the reference and on the other registers. -/
def regOp (t : Fin L) (Q : CMatrix Lab) : CMatrix (R × TC.Env L Lab) :=
  Matrix.of fun q q' =>
    if q.1 = q'.1 ∧ Function.update q.2 t none = Function.update q'.2 t none then
      (q.2 t).elim 0 fun l => (q'.2 t).elim 0 fun l' => Q l l'
    else 0

theorem regOp_apply (t : Fin L) (Q : CMatrix Lab) (q q' : R × TC.Env L Lab) :
    regOp t Q q q' =
      if q.1 = q'.1 ∧ Function.update q.2 t none = Function.update q'.2 t none then
        (q.2 t).elim 0 (fun l => (q'.2 t).elim 0 fun l' => Q l l')
      else 0 :=
  rfl

@[simp] theorem regOp_zero (t : Fin L) : regOp (R := R) t (0 : CMatrix Lab) = 0 := by
  ext q q'
  rw [regOp_apply, Matrix.zero_apply]
  split_ifs
  · cases q.2 t <;> cases q'.2 t <;> rfl
  · rfl

theorem regOp_add (t : Fin L) (Q Q' : CMatrix Lab) :
    regOp (R := R) t (Q + Q') = regOp t Q + regOp t Q' := by
  ext q q'
  rw [Matrix.add_apply, regOp_apply, regOp_apply, regOp_apply]
  split_ifs
  · cases q.2 t <;> cases q'.2 t <;> simp
  · simp

theorem regOp_smul (t : Fin L) (c : ℂ) (Q : CMatrix Lab) :
    regOp (R := R) t (c • Q) = c • regOp t Q := by
  ext q q'
  rw [Matrix.smul_apply, regOp_apply, regOp_apply]
  split_ifs
  · cases q.2 t <;> cases q'.2 t <;> simp
  · simp

theorem regOp_conjTranspose (t : Fin L) (Q : CMatrix Lab) :
    (regOp (R := R) t Q)ᴴ = regOp t Qᴴ := by
  ext q q'
  rw [Matrix.conjTranspose_apply, regOp_apply, regOp_apply]
  by_cases h : q.1 = q'.1 ∧ Function.update q.2 t none = Function.update q'.2 t none
  · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h]
    cases q.2 t <;> cases q'.2 t <;> simp [Matrix.conjTranspose_apply]
  · rw [if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), if_neg h, star_zero]

omit [DecidableEq Lab] in
private theorem sum_env_eq_sum_option [Fintype Lab] (t : Fin L) (κ₀ : TC.Env L Lab)
    (f : TC.Env L Lab → ℂ)
    (hf : ∀ κ, Function.update κ t none ≠ Function.update κ₀ t none → f κ = 0) :
    ∑ κ : TC.Env L Lab, f κ = ∑ w : Option Lab, f (Function.update κ₀ t w) := by
  have hinj : Function.Injective (Function.update κ₀ t) := by
    intro w₁ w₂ h
    simpa using congrFun h t
  refine (Fintype.sum_of_injective (Function.update κ₀ t) hinj _ _ (fun κ hκ => ?_)
    (fun _ => rfl)).symm
  refine hf κ fun heq => hκ ⟨κ t, ?_⟩
  funext j
  by_cases hj : j = t
  · subst hj; simp
  · simpa [Function.update_of_ne hj] using (congrFun heq j).symm

omit [DecidableEq Lab] in
private theorem cutEnv_update_self (t : Fin L) (κ : TC.Env L Lab) (w : Option Lab) :
    cutEnv (t : ℕ) (Function.update κ t w) = cutEnv (t : ℕ) κ := by
  funext j
  rw [cutEnv_apply, cutEnv_apply]
  split_ifs with h
  · exact Function.update_of_ne (Fin.ne_of_lt h) _ _
  · rfl

/-- Label operators on the same register multiply as their labels. -/
theorem regOp_mul [Fintype R] [Fintype Lab] (t : Fin L) (Q Q' : CMatrix Lab) :
    regOp (R := R) t Q * regOp t Q' = regOp t (Q * Q') := by
  ext ⟨r, κ⟩ ⟨r', κ'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
  · by_cases hr : r = r'
    · subst hr
      simp only [regOp_apply, true_and]
      rw [sum_env_eq_sum_option t κ _ (fun κ'' hne => by rw [if_neg hne.symm, zero_mul])]
      simp only [Function.update_idem, Function.update_self, if_true]
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some]
      split_ifs with h
      · cases κ t with
        | none => simp
        | some l =>
          cases κ' t with
          | none => simp
          | some l' => simp [Matrix.mul_apply]
      · simp
    · simp only [regOp_apply, hr, false_and, if_false]
      refine Finset.sum_eq_zero fun κ'' _ => by rw [mul_zero]
  · intro r'' _ hr''
    refine Finset.sum_eq_zero fun κ'' _ => ?_
    rw [regOp_apply, if_neg (fun h => hr'' h.1.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ r) h

/-- A label operator on register `t` is supported up to `t`. -/
theorem suppLE_regOp (t : Fin L) (Q : CMatrix Lab) : SuppLE (t : ℕ) (regOp (R := R) t Q) := by
  intro r r' κ κ'
  have ht1 : cutEnv ((t : ℕ) + 1) κ t = κ t := if_pos (Nat.lt_succ_self _)
  have ht2 : cutEnv ((t : ℕ) + 1) κ' t = κ' t := if_pos (Nat.lt_succ_self _)
  by_cases h : ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → κ j = κ' j
  · rw [if_pos h, regOp_apply, regOp_apply]
    dsimp only
    rw [ht1, ht2]
    have hupd : Function.update κ t none = Function.update κ' t none ↔
        Function.update (cutEnv ((t : ℕ) + 1) κ) t none =
          Function.update (cutEnv ((t : ℕ) + 1) κ') t none := by
      constructor
      · intro heq
        funext j
        by_cases hjt : j = t
        · subst hjt; simp
        · simp only [Function.update_of_ne hjt, cutEnv_apply]
          split_ifs
          · simpa [Function.update_of_ne hjt] using congrFun heq j
          · rfl
      · intro heq
        funext j
        by_cases hjt : j = t
        · subst hjt; simp
        · by_cases hlt : (j : ℕ) < (t : ℕ) + 1
          · simpa [Function.update_of_ne hjt, cutEnv_apply, hlt] using congrFun heq j
          · simp only [Function.update_of_ne hjt]
            exact h j (not_lt.mp hlt)
    simp only [hupd]
  · rw [if_neg h, regOp_apply]
    push Not at h
    obtain ⟨j, hj, hne⟩ := h
    have hjt : j ≠ t := Fin.ne_of_gt (Nat.lt_of_succ_le hj)
    rw [if_neg]
    intro heq
    exact hne (by simpa [Function.update_of_ne hjt] using congrFun heq.2 j)

/-- **(L4) Label operators commute with the tests supported before their register.** -/
theorem SuppLT.mul_regOp_comm [Fintype R] [Fintype Lab] {t : Fin L}
    {Z : CMatrix (R × TC.Env L Lab)} (hZ : SuppLT (t : ℕ) Z) (Q : CMatrix Lab) :
    Z * regOp t Q = regOp t Q * Z := by
  ext ⟨r, κ⟩ ⟨r', κ'⟩
  have hLHS : (Z * regOp (R := R) t Q) (r, κ) (r', κ') =
      if ∀ j : Fin L, (t : ℕ) ≤ (j : ℕ) → j ≠ t → κ j = κ' j then
        Z (r, cutEnv (t : ℕ) κ) (r', cutEnv (t : ℕ) κ') *
          ((κ t).elim 0 fun l => (κ' t).elim 0 fun l' => Q l l')
      else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r']
    · rw [sum_env_eq_sum_option t κ' _ (fun κ'' hne => by
        rw [regOp_apply, if_neg (fun h => hne h.2), mul_zero])]
      simp only [regOp_apply, Function.update_idem, Function.update_self, true_and, if_true]
      by_cases hrest : ∀ j : Fin L, (t : ℕ) ≤ (j : ℕ) → j ≠ t → κ j = κ' j
      · rw [if_pos hrest, Finset.sum_eq_single (κ t)]
        · have hall : ∀ j : Fin L, (t : ℕ) ≤ (j : ℕ) → κ j = Function.update κ' t (κ t) j := by
            intro j hj
            by_cases hjt : j = t
            · subst hjt; simp
            · rw [Function.update_of_ne hjt]; exact hrest j hj hjt
          rw [hZ r r' κ (Function.update κ' t (κ t)), if_pos hall, cutEnv_update_self]
        · intro w _ hw
          have hnot : ¬ ∀ j : Fin L, (t : ℕ) ≤ (j : ℕ) → κ j = Function.update κ' t w j := by
            intro hall
            have := hall t le_rfl
            simp only [Function.update_self] at this
            exact hw this.symm
          rw [hZ r r' κ (Function.update κ' t w), if_neg hnot, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hrest]
        refine Finset.sum_eq_zero fun w _ => ?_
        have hnot : ¬ ∀ j : Fin L, (t : ℕ) ≤ (j : ℕ) → κ j = Function.update κ' t w j := by
          intro hall
          apply hrest
          intro j hj hjt
          have := hall j hj
          rwa [Function.update_of_ne hjt] at this
        rw [hZ r r' κ (Function.update κ' t w), if_neg hnot, zero_mul]
    · intro r'' _ hr''
      refine Finset.sum_eq_zero fun κ'' _ => ?_
      rw [regOp_apply, if_neg (fun h => hr'' h.1), mul_zero]
    · intro h; exact absurd (Finset.mem_univ r') h
  have hRHS : (regOp (R := R) t Q * Z) (r, κ) (r', κ') =
      if ∀ j : Fin L, (t : ℕ) ≤ (j : ℕ) → j ≠ t → κ j = κ' j then
        ((κ t).elim 0 fun l => (κ' t).elim 0 fun l' => Q l l') *
          Z (r, cutEnv (t : ℕ) κ) (r', cutEnv (t : ℕ) κ')
      else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · rw [sum_env_eq_sum_option t κ _ (fun κ'' hne => by
        rw [regOp_apply, if_neg (fun h => hne h.2.symm), zero_mul])]
      simp only [regOp_apply, Function.update_idem, Function.update_self, true_and, if_true]
      by_cases hrest : ∀ j : Fin L, (t : ℕ) ≤ (j : ℕ) → j ≠ t → κ j = κ' j
      · rw [if_pos hrest, Finset.sum_eq_single (κ' t)]
        · have hall : ∀ j : Fin L, (t : ℕ) ≤ (j : ℕ) → Function.update κ t (κ' t) j = κ' j := by
            intro j hj
            by_cases hjt : j = t
            · subst hjt; simp
            · rw [Function.update_of_ne hjt]; exact hrest j hj hjt
          rw [hZ r r' (Function.update κ t (κ' t)) κ', if_pos hall, cutEnv_update_self]
        · intro w _ hw
          have hnot : ¬ ∀ j : Fin L, (t : ℕ) ≤ (j : ℕ) → Function.update κ t w j = κ' j := by
            intro hall
            have := hall t le_rfl
            simp only [Function.update_self] at this
            exact hw this
          rw [hZ r r' (Function.update κ t w) κ', if_neg hnot, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hrest]
        refine Finset.sum_eq_zero fun w _ => ?_
        have hnot : ¬ ∀ j : Fin L, (t : ℕ) ≤ (j : ℕ) → Function.update κ t w j = κ' j := by
          intro hall
          apply hrest
          intro j hj hjt
          have := hall j hj
          rwa [Function.update_of_ne hjt] at this
        rw [hZ r r' (Function.update κ t w) κ', if_neg hnot, mul_zero]
    · intro r'' _ hr''
      refine Finset.sum_eq_zero fun κ'' _ => ?_
      rw [regOp_apply, if_neg (fun h => hr'' h.1.symm), zero_mul]
    · intro h; exact absurd (Finset.mem_univ r) h
  rw [hLHS, hRHS]
  split_ifs
  · exact mul_comm _ _
  · rfl

/-- The products `Z * regOp t Q` of the slot compressions are tests supported up to `t`. -/
theorem SuppLT.suppLE_mul_regOp [Fintype R] [Fintype Lab] {t : Fin L}
    {Z : CMatrix (R × TC.Env L Lab)} (hZ : SuppLT (t : ℕ) Z) (Q : CMatrix Lab) :
    SuppLE (t : ℕ) (Z * regOp t Q) :=
  (hZ.mono (Nat.le_succ _)).mul (suppLE_regOp t Q)

/-- **Bridge to `TCRegisters`**: the operator of a field of the label in register `t` (the
fields `slotInLens`, `slotOutLens` of `TCRegisters` are of this form) is the label operator of
the field's operator. -/
theorem lens_op_eq_regOp {V : Type*} (t : Fin L) (ℓ : TC.Lens Lab V) (A : Matrix V V ℂ) :
    ((TC.Lens.pi t ℓ.option).snd (α := R)).op A = regOp t (ℓ.op A) := by
  ext ⟨r, κ⟩ ⟨r', κ'⟩
  rw [TC.Lens.op_apply, regOp_apply]
  dsimp only
  have hupd_iff : ∀ s : Lab, Function.update κ t (some s) = κ' ↔
      Function.update κ t none = Function.update κ' t none ∧ κ' t = some s := by
    intro s
    constructor
    · intro h
      refine ⟨?_, by simpa using (congrFun h t).symm⟩
      funext j
      by_cases hjt : j = t
      · subst hjt; simp
      · simpa [Function.update_of_ne hjt] using congrFun h j
    · rintro ⟨hu, ht⟩
      funext j
      by_cases hjt : j = t
      · subst hjt; simp [ht]
      · simpa [Function.update_of_ne hjt] using congrFun hu j
  cases hκ : κ t with
  | none =>
    have hg : ((TC.Lens.pi t ℓ.option).snd (α := R)).get (r, κ) = none := by
      simp [TC.Lens.snd, TC.Lens.pi, TC.Lens.option, hκ]
    rw [TC.Lens.link_of_get_left_eq_none hg]
    split_ifs <;> simp
  | some l =>
    cases hκ' : κ' t with
    | none =>
      have hg : ((TC.Lens.pi t ℓ.option).snd (α := R)).get (r', κ') = none := by
        simp [TC.Lens.snd, TC.Lens.pi, TC.Lens.option, hκ']
      rw [TC.Lens.link_of_get_right_eq_none hg]
      split_ifs <;> simp
    | some l' =>
      cases hℓ : ℓ.get l with
      | none =>
        have hg : ((TC.Lens.pi t ℓ.option).snd (α := R)).get (r, κ) = none := by
          simp [TC.Lens.snd, TC.Lens.pi, TC.Lens.option, hκ, hℓ]
        rw [TC.Lens.link_of_get_left_eq_none hg, Option.elim_none]
        split_ifs
        · simp [TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none hℓ]
        · rfl
      | some v =>
        cases hℓ' : ℓ.get l' with
        | none =>
          have hg : ((TC.Lens.pi t ℓ.option).snd (α := R)).get (r', κ') = none := by
            simp [TC.Lens.snd, TC.Lens.pi, TC.Lens.option, hκ', hℓ']
          rw [TC.Lens.link_of_get_right_eq_none hg, Option.elim_none]
          split_ifs
          · simp [TC.Lens.op_apply, TC.Lens.link_of_get_right_eq_none hℓ']
          · rfl
        | some v' =>
          have hg : ((TC.Lens.pi t ℓ.option).snd (α := R)).get (r, κ) = some v := by
            simp [TC.Lens.snd, TC.Lens.pi, TC.Lens.option, hκ, hℓ]
          have hg' : ((TC.Lens.pi t ℓ.option).snd (α := R)).get (r', κ') = some v' := by
            simp [TC.Lens.snd, TC.Lens.pi, TC.Lens.option, hκ', hℓ']
          rw [TC.Lens.link_of_get hg hg']
          have hset : ((TC.Lens.pi t ℓ.option).snd (α := R)).set (r, κ) v' = (r', κ') ↔
              (r = r' ∧ Function.update κ t none = Function.update κ' t none) ∧
                ℓ.set l v' = l' := by
            simp only [TC.Lens.snd, TC.Lens.pi, TC.Lens.option, hκ, Option.map_some, Prod.mk.injEq,
              hupd_iff, hκ', Option.some.injEq]
            tauto
          by_cases hcond : r = r' ∧ Function.update κ t none = Function.update κ' t none
          · rw [if_pos hcond, Option.elim_some, Option.elim_some, TC.Lens.op_apply,
              TC.Lens.link_of_get hℓ hℓ']
            by_cases hs : ℓ.set l v' = l'
            · rw [if_pos (hset.mpr ⟨hcond, hs⟩), if_pos hs]
            · rw [if_neg (fun h => hs (hset.mp h).2), if_neg hs]
          · rw [if_neg hcond, if_neg (fun h => hcond (hset.mp h).1)]
            rfl

/-- The register `slotIn s` of the layout `Regs.refEnv` carries label operators on register
`s`. -/
theorem refEnv_op1_slotIn_eq_regOp {k : ℕ} [TC.HasData Lab k] (rL : TC.Lens R (TC.Dat k))
    (hrL : rL.Lawful) (s : Fin L) (A : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    (TC.Regs.refEnv (L := L) (Lab := Lab) rL hrL).op1 (.slotIn s) A =
      regOp s ((TC.HasData.inField (Lab := Lab) (k := k)).op A) :=
  lens_op_eq_regOp s _ A

/-- The register `slotOut s` of the layout `Regs.refEnv` carries label operators on register
`s`. -/
theorem refEnv_op1_slotOut_eq_regOp {k : ℕ} [TC.HasData Lab k] (rL : TC.Lens R (TC.Dat k))
    (hrL : rL.Lawful) (s : Fin L) (A : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    (TC.Regs.refEnv (L := L) (Lab := Lab) rL hrL).op1 (.slotOut s) A =
      regOp s ((TC.HasData.outField (Lab := Lab) (k := k)).op A) :=
  lens_op_eq_regOp s _ A

end Registers

end

end Indefinite.LC
