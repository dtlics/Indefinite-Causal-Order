import Indefinite.TCKraus
import Indefinite.TCBase
import ICO.MemoryEmbedding
import ICO.AllChannelDilation

/-!
# A batch of parallel calls, made one call at a time (`UBBatchSlots`)

Upper-bound track, wave 1.

**Plan.**  Tier C outline, Part 5.5, row `UBBatchSlots` (`slotEmb`, `slotOp`,
`slots_eq_batch`; `OneAData`), and resolution R27: `OneAData` is defined here, because `UBTree`
proves `exists_tree_oneA` without importing `UBOneA`.  Source plan upper-bound outline, §2.11
("Memory and embeddings", "Slot lemma", "Product of slots"), §2.10 and D3 (the one-`A` circuit),
and §5.2, module 29.  Renames: the UB plan's `UBKrausCalc` is `TCKraus`, and the mirrors
`batch`, `piKraus` are in `TCBase`.

**Paper.**
* Theorem 5 (Section 4, `sections/ports.tex`, `thm:ub-three-batch`) runs "an ordinary circuit with
  the fixed schedule `A^{⊗m} → B^{⊗N} → A^{⊗m}`".  Theorem 2 (Section 1, `sections/intro.tex`,
  `thm:simulation-summary`) counts its `2m + N` calls: "Three batches of parallel calls in a fixed
  order achieve the upper bound".
* The proof of Theorem 6 (Section 4.4, `sec:budgets`, `thm:separate`) uses, for `M_A < 2d²`, "the
  one-`A` circuit of Section 4.1" (`sec:late-input`): `N` parallel calls to `B`, then one call to
  `A`.

A batch `TC.batch k W A hA` calls `A` on `k` registers at once.  The box of an ordinary circuit
(an ICO query tree) is `A ⊗ id_M` on one query register `Fin d` next to the memory `M`.  The paper
identifies the two without comment.  This file supplies the identification: the `k` calls of a
batch are made one after the other, the `s`-th after moving register `s` of the batch into the
query register.

## Contents

* `embChannel e`: the isometry channel of a memory embedding `e : X ↪ Y` (ICO
  `MemoryEmbedding.embedding`).  `retract_comp_embChannel`: the ICO retraction undoes it, whatever
  its reset value.  `parkEmb d inj : x ↦ (0, inj x)` parks a whole register set in the memory
  (UB plan §2.11, `ι_fin`).
* `slotEmb inj s : (x, w) ↦ (x s, inj (update x s 0, w))` moves slot `s` into the query register
  and the rest into the memory (UB plan `ι_{i,s}`; injective for every `k`).
* `slotOp W K s`: the operator `K` on slot `s` of `(Fin k → Fin d) × W`, the identity elsewhere
  (UB plan `Slot_s(K)`).  Its algebra: `slotOp_mul`, `slotOp_conjTranspose`, `slotOp_one`,
  `slotOp_sum`, `slotOp_complete`.  `slotChannel W A hA s` is the channel `A` on slot `s`.
* `oracle_mul_embedding`: `(K ⊗ 1_Mem) E_s = E_s Slot_s(K)` (the slot lemma).  `slot_channel`:
  embed, call `A ⊗ id_Mem`, retract is `slotChannel W A hA s`; `slot_channel_comp` is the same in
  front of any channel, and `slot_channel_step` is the same between any two channels, in the
  shape of a step of `TC.lineChannel`.
* `slotChain k W A hA j = Slot_{j-1}(A) ∘ ⋯ ∘ Slot_0(A)` (`slotChain_zero`, `slotChain_succ`) and
  `slots_eq_batch : slotChain k W A hA k = TC.batch k W A hA`.  `batch_zero`: an empty batch is
  the identity (UB FLAG-17: the frozen `ThreeBatch.exists_tree` allows `m = 0` and `N = 0`).
* `OneAData d N` with `oneAChannel` (`dec ∘ A^{⊗1} ∘ mid ∘ B^{⊗N} ∘ enc`) and `oneAChannel_map`.
* In `UBBatchSlotsAux` (proof route of `slots_eq_batch`): `prefixKraus`, the Kraus operators of
  the first `j` slots, with `prefixKraus_zero`, `slotOp_mul_prefixKraus`, `prefixKraus_self` and
  `slotChain_map`.  Helpers: the product operators `piMat M = M 0 ⊗ ⋯ ⊗ M (k-1)` with
  `piMat_mul` and `piMat_one`; `slotOp_eq_piMat` and `prefixKraus_eq_piMat` (both operators are
  `piMat _ ⊗ₖ 1_W`, so their algebra is factorwise); `prefixFactors_snoc`; the Kraus index
  bijection `snocIdx j : (Fin j → I) × I ≃ (Fin (j + 1) → I)`; `sum_slot`,
  `embedding_slotEmb_update`, `slotOp_update_left` (entries for the slot lemma) and
  `conj_intertwine` (`X E = E S ⇒ X (E ρ Eᴴ) Xᴴ = E (S ρ Sᴴ) Eᴴ`, for `slot_channel`).

## Conventions

* `Ψ.comp Φ` applies `Φ` first.  Every channel identity here is an equality of `Channel`s, which
  is stronger than the equality of maps written in the UB plan (`TC.channel_ext`).
* The parked value of the query register is `0 : Fin d`, so the embeddings need `[NeZero d]`; the
  frozen `ThreeBatch.exists_tree` has it.
* `ICO.MemoryEmbedding.retractChannel e w₀` needs an element `w₀` of the source of `e`.  The
  identities here hold for every `w₀`.  `UBTree` obtains one from `TC.nonempty_of_channel`: the
  channels `enc`, `mid₁`, `mid₂` of a circuit leave nonempty types.
* `W` and `k` are explicit arguments of `slotOp`, `slotChannel` and `slotChain`, as in
  `TC.batch k W A hA`, because the other arguments do not determine them.

## Use by `UBTree`

A segment of `k = k' + 1` calls to a box `C` (`= oracleChannel (M := Mem) C hC`) with
continuation `next` starts with `emb_0` and has the steps `(b, emb_{s+1} ∘ retr_s)` for `s < k'`,
then `(b, next ∘ retr_{k'})`, where `emb_s = embChannel (slotEmb inj s)` and
`retr_s = retractChannel (slotEmb inj s) w₀`.  At the start the accumulated channel is
`emb_0 ∘ Y = emb_0 ∘ slotChain k W C hC 0 ∘ Y` (`slotChain_zero`, `TC.idChannel_comp`).  After `j`
steps (`j ≤ k'`) it is `emb_j ∘ slotChain k W C hC j ∘ Y`, by `slot_channel_step`,
`slotChain_succ` and `TC.channel_comp_assoc`.  After all `k` steps it is
`next ∘ TC.batch k W C hC ∘ Y`, by `slots_eq_batch`.  A segment with `k = 0` is `(next, [])` and
uses `batch_zero`.  `retract_comp_embChannel (parkEmb d inj₃) x₀` closes the line.

For example, take a segment of two calls with `TC.lineChannel`.
The line unfolds by `rw`
with the `rfl` lemmas `lineChannel_cons`, `lineChannel_nil`, and the box is resolved by
`rw [if_neg Bool.false_ne_true]`.  Unfolding it by
`simp only [List.foldl_cons, Bool.false_eq_true, if_false]` instead made the kernel time out.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite.UB
noncomputable section

/-! ### Memory embeddings as channels -/

section Embeddings

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The isometry channel `ρ ↦ E ρ Eᴴ` of a memory embedding `e : X ↪ Y`, where
`E = ICO.MemoryEmbedding.embedding e` (UB plan §2.11: `emb ι`). -/
def embChannel (e : X ↪ Y) : Channel X Y :=
  TC.isoChannel (ICO.MemoryEmbedding.embedding e) (ICO.MemoryEmbedding.embedding_isometry e)

theorem embChannel_map (e : X ↪ Y) :
    (embChannel e).map = MatrixMap.ofKraus (fun _ : Unit => ICO.MemoryEmbedding.embedding e) :=
  rfl

@[simp] theorem embChannel_apply (e : X ↪ Y) (ρ : CMatrix X) :
    (embChannel e).map ρ =
      ICO.MemoryEmbedding.embedding e * ρ * (ICO.MemoryEmbedding.embedding e)ᴴ :=
  TC.isoChannel_apply _ _ ρ

/-- The retraction undoes the embedding, whatever its reset value `x₀` (UB plan §2.11:
`retr ι_fin ∘ emb ι_fin = id`; ICO `retract_embedding_identity`). -/
theorem retract_comp_embChannel (e : X ↪ Y) (x₀ : X) :
    (ICO.MemoryEmbedding.retractChannel e x₀).comp (embChannel e) = Channel.idChannel X := by
  apply TC.channel_ext
  apply LinearMap.ext
  intro ρ
  rw [TC.channel_comp_map, LinearMap.comp_apply, embChannel_apply,
    ICO.MemoryEmbedding.retract_embedding_identity, TC.idChannel_map_apply]

end Embeddings

/-- Park a whole register set in the memory, with the query register at `0`: `x ↦ (0, inj x)`
(UB plan §2.11: the final embedding `ι_fin (x, w) = (0, inj₃ (x, w))`). -/
def parkEmb (d : ℕ) [NeZero d] {X Mem : Type} (inj : X ↪ Mem) : X ↪ Fin d × Mem where
  toFun x := (0, inj x)
  inj' _ _ h := inj.injective (congrArg Prod.snd h)

@[simp] theorem parkEmb_apply (d : ℕ) [NeZero d] {X Mem : Type} (inj : X ↪ Mem) (x : X) :
    parkEmb d inj x = (0, inj x) :=
  rfl

/-! ### One slot of a batch -/

section Slots

variable {d : ℕ} {I : Type}

/-- Move slot `s` of a batch into the query register and the rest into the memory:
`(x, w) ↦ (x s, inj (update x s 0, w))` (UB plan §2.11: `ι_{i,s}`).  It is injective for every
`k`, since the value `x s` and the updated tuple together determine `x`. -/
def slotEmb [NeZero d] {k : ℕ} {W Mem : Type} (inj : (Fin k → Fin d) × W ↪ Mem) (s : Fin k) :
    (Fin k → Fin d) × W ↪ Fin d × Mem where
  toFun p := (p.1 s, inj (Function.update p.1 s 0, p.2))
  inj' := by
    rintro ⟨x, w⟩ ⟨x', w'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    obtain ⟨h₃, h₄⟩ := Prod.mk.inj (inj.injective h₂)
    refine Prod.ext (funext fun t => ?_) h₄
    by_cases ht : t = s
    · subst ht
      exact h₁
    · simpa [Function.update_of_ne ht] using congrFun h₃ t

@[simp] theorem slotEmb_apply [NeZero d] {k : ℕ} {W Mem : Type} (inj : (Fin k → Fin d) × W ↪ Mem)
    (s : Fin k) (p : (Fin k → Fin d) × W) :
    slotEmb inj s p = (p.1 s, inj (Function.update p.1 s 0, p.2)) :=
  rfl

/-- The operator `K` on slot `s` of `(Fin k → Fin d) × W`, and the identity on the other slots
and on `W` (UB plan §2.11: `Slot_s(K) (x', w') (x, w) = [w' = w] [x' = x off s] K (x' s) (x s)`). -/
def slotOp (W : Type) [DecidableEq W] {k : ℕ} (K : CMatrix (Fin d)) (s : Fin k) :
    CMatrix ((Fin k → Fin d) × W) :=
  Matrix.of fun p q => if p.2 = q.2 ∧ ∀ t, t ≠ s → p.1 t = q.1 t then K (p.1 s) (q.1 s) else 0

theorem slotOp_apply (W : Type) [DecidableEq W] {k : ℕ} (K : CMatrix (Fin d)) (s : Fin k)
    (p q : (Fin k → Fin d) × W) :
    slotOp W K s p q = if p.2 = q.2 ∧ ∀ t, t ≠ s → p.1 t = q.1 t then K (p.1 s) (q.1 s) else 0 :=
  rfl

/- Proof route for the algebra: `slotOp W K s` is the product operator
`piMat (update 1 s K) ⊗ₖ 1_W` (`UBBatchSlotsAux.slotOp_eq_piMat`), and product operators multiply
factorwise (`UBBatchSlotsAux.piMat_mul`, the product-of-sums formula `Fintype.prod_sum`).  The
same description serves the prefix operators of a batch below. -/

namespace UBBatchSlotsAux

/-- The product operator `M 0 ⊗ ⋯ ⊗ M (k-1)` on `Fin k → Fin d`. -/
def piMat {k : ℕ} (M : Fin k → CMatrix (Fin d)) : CMatrix (Fin k → Fin d) :=
  Matrix.of fun x y => ∏ t, M t (x t) (y t)

theorem piMat_apply {k : ℕ} (M : Fin k → CMatrix (Fin d)) (x y : Fin k → Fin d) :
    piMat M x y = ∏ t, M t (x t) (y t) :=
  rfl

/-- Product operators multiply factorwise. -/
theorem piMat_mul {k : ℕ} (M N : Fin k → CMatrix (Fin d)) :
    piMat M * piMat N = piMat (fun t => M t * N t) := by
  ext x z
  simp only [Matrix.mul_apply, piMat_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun (t : Fin k) (b : Fin d) => M t (x t) b * N t b (z t)).symm

/-- The product of identities is the identity. -/
theorem piMat_one {k : ℕ} : piMat (fun _ : Fin k => (1 : CMatrix (Fin d))) = 1 := by
  ext x y
  rw [piMat_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [Matrix.one_apply_eq]
    exact Finset.prod_eq_one fun t _ => Matrix.one_apply_eq (x t)
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp hxy
    rw [Matrix.one_apply_ne hxy]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (Matrix.one_apply_ne ht)

/-- `slotOp W K s` is the product operator with `K` on slot `s` and the identity on the other
slots, next to `1_W`. -/
theorem slotOp_eq_piMat (W : Type) [DecidableEq W] {k : ℕ} (K : CMatrix (Fin d)) (s : Fin k) :
    slotOp W K s =
      piMat (Function.update (fun _ : Fin k => (1 : CMatrix (Fin d))) s K) ⊗ₖ (1 : CMatrix W) := by
  ext ⟨x, w⟩ ⟨y, v⟩
  have hrest : ∏ t ∈ Finset.univ.erase s,
      Function.update (fun _ : Fin k => (1 : CMatrix (Fin d))) s K t (x t) (y t) =
        if ∀ t, t ≠ s → x t = y t then 1 else 0 := by
    by_cases h : ∀ t, t ≠ s → x t = y t
    · rw [if_pos h]
      refine Finset.prod_eq_one fun t ht => ?_
      have hts : t ≠ s := Finset.ne_of_mem_erase ht
      rw [Function.update_of_ne hts, h t hts, Matrix.one_apply_eq]
    · rw [if_neg h]
      obtain ⟨t, hts, ht⟩ : ∃ t, t ≠ s ∧ x t ≠ y t := by
        by_contra hcon
        exact h fun t hts => Classical.byContradiction fun hne => hcon ⟨t, hts, hne⟩
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hts, Finset.mem_univ t⟩) ?_
      rw [Function.update_of_ne hts, Matrix.one_apply_ne ht]
  rw [slotOp_apply, Matrix.kronecker_apply, piMat_apply, Matrix.one_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), Function.update_self, hrest]
  dsimp only
  by_cases hw : w = v
  · by_cases hx : ∀ t, t ≠ s → x t = y t
    · rw [if_pos (And.intro hw hx), if_pos hx, if_pos hw, mul_one, mul_one]
    · rw [if_neg (show ¬ (w = v ∧ ∀ t, t ≠ s → x t = y t) from fun h' => hx h'.2), if_neg hx,
        mul_zero, zero_mul]
  · rw [if_neg (show ¬ (w = v ∧ ∀ t, t ≠ s → x t = y t) from fun h' => hw h'.1), if_neg hw,
      mul_zero]

/-- A sum over `(Fin k → Fin d) × W` of terms that vanish unless the index agrees with `(x, w)`
off slot `s` runs over the values `a` of slot `s`. -/
theorem sum_slot {W : Type} [Fintype W] {k : ℕ} (s : Fin k) (x : Fin k → Fin d) (w : W)
    (f : (Fin k → Fin d) × W → ℂ)
    (hf : ∀ r : (Fin k → Fin d) × W, ¬ (r.2 = w ∧ ∀ t, t ≠ s → r.1 t = x t) → f r = 0) :
    ∑ r, f r = ∑ a : Fin d, f (Function.update x s a, w) := by
  let g : Fin d ↪ (Fin k → Fin d) × W :=
    ⟨fun a => (Function.update x s a, w), fun a b hab => by
      simpa using congrArg (fun r : (Fin k → Fin d) × W => r.1 s) hab⟩
  have hsub : ∑ r ∈ Finset.univ.map g, f r = ∑ r, f r := by
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => hf r ?_
    rintro ⟨h2, h1⟩
    refine hr (Finset.mem_map.mpr ⟨r.1 s, Finset.mem_univ _, ?_⟩)
    have hx : Function.update x s (r.1 s) = r.1 := by
      funext t
      by_cases ht : t = s
      · rw [ht, Function.update_self]
      · rw [Function.update_of_ne ht]
        exact (h1 t ht).symm
    show (Function.update x s (r.1 s), w) = r
    exact Prod.ext hx h2.symm
  exact hsub.symm.trans (Finset.sum_map _ _ _)

/-- An entry of the slot embedding on a column `(update x s a, w)`. -/
theorem embedding_slotEmb_update [NeZero d] {k : ℕ} {W Mem : Type} [Fintype W] [DecidableEq W]
    [Fintype Mem] [DecidableEq Mem] (inj : (Fin k → Fin d) × W ↪ Mem) (s : Fin k) (t' : Fin d)
    (m' : Mem) (x : Fin k → Fin d) (w : W) (a : Fin d) :
    ICO.MemoryEmbedding.embedding (slotEmb inj s) (t', m') (Function.update x s a, w) =
      if t' = a ∧ m' = inj (Function.update x s 0, w) then 1 else 0 := by
  simp only [ICO.MemoryEmbedding.embedding, slotEmb_apply, Function.update_self,
    Function.update_idem, Prod.mk.injEq]

/-- An entry of `slotOp` on a row `(update x s a, w)` and the column `(x, w)`. -/
theorem slotOp_update_left (W : Type) [DecidableEq W] {k : ℕ} (K : CMatrix (Fin d)) (s : Fin k)
    (x : Fin k → Fin d) (w : W) (a : Fin d) :
    slotOp W K s (Function.update x s a, w) (x, w) = K a (x s) := by
  have hc : (Function.update x s a, w).2 = (x, w).2 ∧
      ∀ t, t ≠ s → (Function.update x s a, w).1 t = (x, w).1 t :=
    ⟨rfl, fun t ht => Function.update_of_ne ht a x⟩
  rw [slotOp_apply, if_pos hc]
  simp only [Function.update_self]

/-- Conjugation through an intertwiner: if `X E = E S`, then `X (E ρ Eᴴ) Xᴴ = E (S ρ Sᴴ) Eᴴ`. -/
theorem conj_intertwine {m n : Type*} [Fintype m] [Fintype n] {X : CMatrix n}
    {E : Matrix n m ℂ} {S : CMatrix m} (h : X * E = E * S) (ρ : CMatrix m) :
    X * (E * ρ * Eᴴ) * Xᴴ = E * (S * ρ * Sᴴ) * Eᴴ := by
  calc X * (E * ρ * Eᴴ) * Xᴴ = X * E * ρ * (X * E)ᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = E * S * ρ * (E * S)ᴴ := by rw [h]
    _ = E * (S * ρ * Sᴴ) * Eᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]

end UBBatchSlotsAux

theorem slotOp_mul (W : Type) [Fintype W] [DecidableEq W] {k : ℕ} (K L : CMatrix (Fin d))
    (s : Fin k) : slotOp W (K * L) s = slotOp W K s * slotOp W L s := by
  have hF : Function.update (fun _ : Fin k => (1 : CMatrix (Fin d))) s (K * L) =
      fun t => Function.update (fun _ : Fin k => (1 : CMatrix (Fin d))) s K t *
        Function.update (fun _ : Fin k => (1 : CMatrix (Fin d))) s L t := by
    funext t
    by_cases ht : t = s
    · subst ht
      simp only [Function.update_self]
    · simp only [Function.update_of_ne ht, Matrix.one_mul]
  rw [UBBatchSlotsAux.slotOp_eq_piMat, UBBatchSlotsAux.slotOp_eq_piMat,
    UBBatchSlotsAux.slotOp_eq_piMat, ← Matrix.mul_kronecker_mul, UBBatchSlotsAux.piMat_mul,
    Matrix.one_mul, hF]

theorem slotOp_conjTranspose (W : Type) [DecidableEq W] {k : ℕ} (K : CMatrix (Fin d))
    (s : Fin k) : (slotOp W K s)ᴴ = slotOp W Kᴴ s := by
  ext p q
  rw [Matrix.conjTranspose_apply, slotOp_apply, slotOp_apply, Matrix.conjTranspose_apply]
  by_cases h : p.2 = q.2 ∧ ∀ t, t ≠ s → p.1 t = q.1 t
  · have h' : q.2 = p.2 ∧ ∀ t, t ≠ s → q.1 t = p.1 t :=
      ⟨h.1.symm, fun t ht => (h.2 t ht).symm⟩
    rw [if_pos h, if_pos h']
  · have h' : ¬ (q.2 = p.2 ∧ ∀ t, t ≠ s → q.1 t = p.1 t) :=
      fun h'' => h ⟨h''.1.symm, fun t ht => (h''.2 t ht).symm⟩
    rw [if_neg h, if_neg h', star_zero]

theorem slotOp_one (W : Type) [DecidableEq W] {k : ℕ} (s : Fin k) :
    slotOp W (1 : CMatrix (Fin d)) s = 1 := by
  rw [UBBatchSlotsAux.slotOp_eq_piMat,
    show Function.update (fun _ : Fin k => (1 : CMatrix (Fin d))) s 1 = fun _ => 1 from
      Function.update_eq_self s _,
    UBBatchSlotsAux.piMat_one, Matrix.one_kronecker_one]

theorem slotOp_sum (W : Type) [DecidableEq W] {k : ℕ} {ι : Type*} [Fintype ι]
    (K : ι → CMatrix (Fin d)) (s : Fin k) :
    slotOp W (∑ i, K i) s = ∑ i, slotOp W (K i) s := by
  ext p q
  simp only [slotOp_apply, Matrix.sum_apply]
  by_cases h : p.2 = q.2 ∧ ∀ t, t ≠ s → p.1 t = q.1 t
  · simp only [if_pos h]
  · simp only [if_neg h, Finset.sum_const_zero]

/-- A complete Kraus family on one slot is complete on the whole register set. -/
theorem slotOp_complete (W : Type) [Fintype W] [DecidableEq W] {k : ℕ} [Fintype I]
    (A : I → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) (s : Fin k) :
    ∑ i, (slotOp W (A i) s)ᴴ * slotOp W (A i) s = 1 := by
  simp_rw [slotOp_conjTranspose, ← slotOp_mul]
  rw [← slotOp_sum, hA, slotOp_one]

/-- The channel `A` on slot `s` of `(Fin k → Fin d) × W`: Kraus operators `slotOp W (A i) s`. -/
def slotChannel (W : Type) [Fintype W] [DecidableEq W] {k : ℕ} [Fintype I] [DecidableEq I]
    (A : I → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) (s : Fin k) :
    Channel ((Fin k → Fin d) × W) ((Fin k → Fin d) × W) :=
  ICO.EmbeddingChannels.krausChannel (fun i => slotOp W (A i) s) (slotOp_complete W A hA s)

theorem slotChannel_map (W : Type) [Fintype W] [DecidableEq W] {k : ℕ} [Fintype I]
    [DecidableEq I] (A : I → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) (s : Fin k) :
    (slotChannel W A hA s).map = MatrixMap.ofKraus (fun i => slotOp W (A i) s) :=
  rfl

/-- **Slot lemma** (UB plan §2.11).  After slot `s` is moved into the query register, the box
`K ⊗ 1_Mem` acts as `K` on slot `s`: `(K ⊗ 1_Mem) E_s = E_s Slot_s(K)` with
`E_s = embedding (slotEmb inj s)`.

Proof route: entrywise.  At `((t', m'), (x, w))` the left side is
`K t' (x s) · [m' = inj (update x s 0, w)]`.  On the right only `(update x s t', w)` contributes
(`Finset.sum_eq_single`), and `update (update x s t') s 0 = update x s 0`
(`Function.update_idem`). -/
theorem oracle_mul_embedding [NeZero d] {k : ℕ} {W Mem : Type} [Fintype W] [DecidableEq W]
    [Fintype Mem] [DecidableEq Mem] (K : CMatrix (Fin d)) (inj : (Fin k → Fin d) × W ↪ Mem)
    (s : Fin k) :
    (K ⊗ₖ (1 : CMatrix Mem)) * ICO.MemoryEmbedding.embedding (slotEmb inj s) =
      ICO.MemoryEmbedding.embedding (slotEmb inj s) * slotOp W K s := by
  ext ⟨t', m'⟩ ⟨x, w⟩
  -- the column `(x, w)` of the embedding has its only `1` at `slotEmb inj s (x, w)`
  have hL : ((K ⊗ₖ (1 : CMatrix Mem)) * ICO.MemoryEmbedding.embedding (slotEmb inj s)) (t', m')
      (x, w) = K t' (x s) * (1 : CMatrix Mem) m' (inj (Function.update x s 0, w)) := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single (slotEmb inj s (x, w))]
    · simp [ICO.MemoryEmbedding.embedding]
    · intro r hr
      simp only [ICO.MemoryEmbedding.embedding, if_neg hr, mul_zero]
  -- on the right only the rows `(update x s a, w)` contribute
  have hR : (ICO.MemoryEmbedding.embedding (slotEmb inj s) * slotOp W K s) (t', m') (x, w) =
      ∑ a : Fin d, (if t' = a ∧ m' = inj (Function.update x s 0, w) then 1 else 0) * K a (x s) := by
    rw [Matrix.mul_apply, UBBatchSlotsAux.sum_slot s x w]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [UBBatchSlotsAux.embedding_slotEmb_update, UBBatchSlotsAux.slotOp_update_left]
    · intro r hr
      simp only [slotOp_apply]
      rw [if_neg hr, mul_zero]
  rw [hL, hR, Fintype.sum_eq_single t']
  · by_cases hm : m' = inj (Function.update x s 0, w)
    · rw [if_pos (And.intro rfl hm), hm, Matrix.one_apply_eq, mul_one, one_mul]
    · rw [if_neg (show ¬ (t' = t' ∧ m' = inj (Function.update x s 0, w)) from fun h => hm h.2),
        Matrix.one_apply_ne hm, mul_zero, zero_mul]
  · intro a ha
    rw [if_neg (show ¬ (t' = a ∧ m' = inj (Function.update x s 0, w)) from fun h => ha h.1.symm),
      zero_mul]

/-- Embed slot `s` into the query register, call `A ⊗ id_Mem`, retract: this is the channel `A`
on slot `s`, for every reset value `w₀` of the retraction (UB plan §2.11; stated there as an
equality of maps).

Proof route: `TC.channel_ext`, `LinearMap.ext`.  By `oracle_mul_embedding` and
`Matrix.conjTranspose_mul`, `(A i ⊗ 1) E ρ Eᴴ (A i ⊗ 1)ᴴ = E (S_i ρ S_iᴴ) Eᴴ` with
`S_i = slotOp W (A i) s`; pull `E` and `Eᴴ` out of the sum over `i` (`Finset.mul_sum`,
`Finset.sum_mul`) and apply ICO `retract_embedding_identity`. -/
theorem slot_channel [NeZero d] {k : ℕ} {W Mem : Type} [Fintype W] [DecidableEq W] [Fintype Mem]
    [DecidableEq Mem] [Fintype I] [DecidableEq I] (inj : (Fin k → Fin d) × W ↪ Mem) (s : Fin k)
    (w₀ : (Fin k → Fin d) × W) (A : I → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    (ICO.MemoryEmbedding.retractChannel (slotEmb inj s) w₀).comp
        ((ICO.AllChannelDilation.oracleChannel (M := Mem) A hA).comp
          (embChannel (slotEmb inj s))) =
      slotChannel W A hA s := by
  apply TC.channel_ext
  apply LinearMap.ext
  intro ρ
  have hmid : (ICO.AllChannelDilation.oracleChannel (M := Mem) A hA).map
      (ICO.MemoryEmbedding.embedding (slotEmb inj s) * ρ *
        (ICO.MemoryEmbedding.embedding (slotEmb inj s))ᴴ) =
      ICO.MemoryEmbedding.embedding (slotEmb inj s) *
        (∑ i, slotOp W (A i) s * ρ * (slotOp W (A i) s)ᴴ) *
          (ICO.MemoryEmbedding.embedding (slotEmb inj s))ᴴ := by
    rw [TC.oracleChannel_map, TC.ofKraus_apply, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ =>
      UBBatchSlotsAux.conj_intertwine (oracle_mul_embedding (A i) inj s) ρ
  rw [TC.channel_comp_map, LinearMap.comp_apply, TC.channel_comp_map, LinearMap.comp_apply,
    embChannel_apply, hmid, ICO.MemoryEmbedding.retract_embedding_identity, slotChannel_map,
    TC.ofKraus_apply]

/-- `slot_channel` in front of any channel `Y`, in the association of `TC.lineChannel`. -/
theorem slot_channel_comp [NeZero d] {k : ℕ} {W Mem Z : Type} [Fintype W] [DecidableEq W]
    [Fintype Mem] [DecidableEq Mem] [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I]
    (inj : (Fin k → Fin d) × W ↪ Mem) (s : Fin k) (w₀ : (Fin k → Fin d) × W)
    (A : I → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) (Y : Channel Z ((Fin k → Fin d) × W)) :
    (ICO.MemoryEmbedding.retractChannel (slotEmb inj s) w₀).comp
        ((ICO.AllChannelDilation.oracleChannel (M := Mem) A hA).comp
          ((embChannel (slotEmb inj s)).comp Y)) =
      (slotChannel W A hA s).comp Y := by
  rw [← slot_channel inj s w₀ A hA]
  exact TC.channel_ext rfl

/-- One step of a segment in `UBTree`, in the shape of a `TC.lineChannel` step
`c' ∘ box ∘ acc` with `c' = c ∘ retr_s` (`c` is the next embedding `emb_{s+1}` or the
continuation) and `acc = emb_s ∘ Y`: the result is `c ∘ Slot_s(A) ∘ Y`. -/
theorem slot_channel_step [NeZero d] {k : ℕ} {W Mem Z Z' : Type} [Fintype W] [DecidableEq W]
    [Fintype Mem] [DecidableEq Mem] [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']
    [Fintype I] [DecidableEq I] (inj : (Fin k → Fin d) × W ↪ Mem) (s : Fin k)
    (w₀ : (Fin k → Fin d) × W) (A : I → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1)
    (c : Channel ((Fin k → Fin d) × W) Z') (Y : Channel Z ((Fin k → Fin d) × W)) :
    (c.comp (ICO.MemoryEmbedding.retractChannel (slotEmb inj s) w₀)).comp
        ((ICO.AllChannelDilation.oracleChannel (M := Mem) A hA).comp
          ((embChannel (slotEmb inj s)).comp Y)) =
      c.comp ((slotChannel W A hA s).comp Y) := by
  rw [← slot_channel_comp inj s w₀ A hA Y]
  exact TC.channel_ext rfl

end Slots

/-! ### A batch as a chain of slots -/

section Chain

variable {d : ℕ} {I : Type}

/-- The first `j` slots of a batch, one call at a time: `Slot_{j-1}(A) ∘ ⋯ ∘ Slot_0(A)`.  Slots
`j ≥ k` do not exist and are skipped (UB plan §2.11, "Product of slots"). -/
def slotChain (k : ℕ) (W : Type) [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    (A : I → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    ℕ → Channel ((Fin k → Fin d) × W) ((Fin k → Fin d) × W)
  | 0 => Channel.idChannel _
  | j + 1 =>
    if h : j < k then (slotChannel W A hA ⟨j, h⟩).comp (slotChain k W A hA j)
    else slotChain k W A hA j

@[simp] theorem slotChain_zero (k : ℕ) (W : Type) [Fintype W] [DecidableEq W] [Fintype I]
    [DecidableEq I] (A : I → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    slotChain k W A hA 0 = Channel.idChannel _ :=
  rfl

theorem slotChain_succ {k : ℕ} (W : Type) [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    (A : I → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) {j : ℕ} (h : j < k) :
    slotChain k W A hA (j + 1) = (slotChannel W A hA ⟨j, h⟩).comp (slotChain k W A hA j) := by
  rw [slotChain, dif_pos h]

namespace UBBatchSlotsAux

/-- Kraus operators of the first `j` slots of a batch: `A (i t)` on each slot `t < j`, and the
identity on the slots `t ≥ j` and on `W`. -/
def prefixKraus (k : ℕ) (W : Type) [DecidableEq W] (A : I → CMatrix (Fin d)) {j : ℕ}
    (i : Fin j → I) : CMatrix ((Fin k → Fin d) × W) :=
  Matrix.of fun p q =>
    if p.2 = q.2 then
      ∏ t : Fin k, if h : (t : ℕ) < j then A (i ⟨t, h⟩) (p.1 t) (q.1 t)
        else (1 : CMatrix (Fin d)) (p.1 t) (q.1 t)
    else 0

/-- The factors of `prefixKraus k W A i`: `A (i t)` on the slots `t < j`, the identity on the
others. -/
def prefixFactors (k : ℕ) (A : I → CMatrix (Fin d)) {j : ℕ} (i : Fin j → I) (t : Fin k) :
    CMatrix (Fin d) :=
  if h : (t : ℕ) < j then A (i ⟨t, h⟩) else 1

/-- `prefixKraus k W A i` is the product operator of its factors, next to `1_W`. -/
theorem prefixKraus_eq_piMat (k : ℕ) (W : Type) [DecidableEq W] (A : I → CMatrix (Fin d))
    {j : ℕ} (i : Fin j → I) :
    prefixKraus k W A i = piMat (prefixFactors k A i) ⊗ₖ (1 : CMatrix W) := by
  ext ⟨x, w⟩ ⟨y, v⟩
  have hprod : piMat (prefixFactors k A i) x y = ∏ t : Fin k, (if h : (t : ℕ) < j then
      A (i ⟨t, h⟩) (x t) (y t) else (1 : CMatrix (Fin d)) (x t) (y t)) := by
    rw [piMat_apply]
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases ht : (t : ℕ) < j
    · rw [prefixFactors, dif_pos ht, dif_pos ht]
    · rw [prefixFactors, dif_neg ht, dif_neg ht]
  rw [Matrix.kronecker_apply, hprod, Matrix.one_apply]
  show (if w = v then ∏ t : Fin k, (if h : (t : ℕ) < j then A (i ⟨t, h⟩) (x t) (y t)
      else (1 : CMatrix (Fin d)) (x t) (y t)) else 0) = _
  by_cases hw : w = v
  · rw [if_pos hw, if_pos hw, mul_one]
  · rw [if_neg hw, if_neg hw, mul_zero]

/-- One more slot, on the factors: `A a` on slot `j` and the factors of `i` elsewhere are the
factors of `Fin.snoc i a`. -/
theorem prefixFactors_snoc {k : ℕ} (A : I → CMatrix (Fin d)) {j : ℕ} (h : j < k)
    (i : Fin j → I) (a : I) :
    (fun t : Fin k => Function.update (fun _ : Fin k => (1 : CMatrix (Fin d))) ⟨j, h⟩ (A a) t *
        prefixFactors k A i t) = prefixFactors k A (Fin.snoc (α := fun _ => I) i a) := by
  funext t
  by_cases hts : t = ⟨j, h⟩
  · subst hts
    rw [Function.update_self, prefixFactors, prefixFactors, dif_neg (lt_irrefl j),
      dif_pos (Nat.lt_add_one j), Matrix.mul_one]
    exact congrArg A (Fin.snoc_last (α := fun _ => I) (x := a) (p := i)).symm
  · rw [Function.update_of_ne hts, Matrix.one_mul, prefixFactors, prefixFactors]
    by_cases htj : (t : ℕ) < j
    · rw [dif_pos htj, dif_pos (Nat.lt_succ_of_lt htj)]
      exact congrArg A
        (Fin.snoc_castSucc (α := fun _ => I) (x := a) (p := i) (i := ⟨(t : ℕ), htj⟩)).symm
    · have htj' : ¬ (t : ℕ) < j + 1 := fun h' => hts (Fin.ext (show (t : ℕ) = j by omega))
      rw [dif_neg htj, dif_neg htj']

/-- `(i, a) ↦ Fin.snoc i a`: the Kraus index of one more slot. -/
def snocIdx (j : ℕ) : (Fin j → I) × I ≃ (Fin (j + 1) → I) where
  toFun p := Fin.snoc (α := fun _ => I) p.1 p.2
  invFun f := (Fin.init f, f (Fin.last j))
  left_inv p := by
    obtain ⟨i, a⟩ := p
    simp
  right_inv f := by simp

/-- No slot yet: the identity. -/
theorem prefixKraus_zero (k : ℕ) (W : Type) [DecidableEq W] (A : I → CMatrix (Fin d))
    (i : Fin 0 → I) : prefixKraus k W A i = 1 := by
  have h : prefixFactors k A i = fun _ => 1 := by
    funext t
    rw [prefixFactors, dif_neg (Nat.not_lt_zero _)]
  rw [prefixKraus_eq_piMat, h, piMat_one, Matrix.one_kronecker_one]

/-- One more slot: `Slot_j(A a) · prefix(i) = prefix(snoc i a)`.  Entrywise as for
`slotOp_mul`; `Fin.snoc_castSucc` and `Fin.snoc_last` identify the factors. -/
theorem slotOp_mul_prefixKraus {k : ℕ} (W : Type) [Fintype W] [DecidableEq W]
    (A : I → CMatrix (Fin d)) {j : ℕ} (h : j < k) (i : Fin j → I) (a : I) :
    slotOp W (A a) (⟨j, h⟩ : Fin k) * prefixKraus k W A i =
      prefixKraus k W A (Fin.snoc (α := fun _ => I) i a) := by
  rw [slotOp_eq_piMat, prefixKraus_eq_piMat, prefixKraus_eq_piMat, ← Matrix.mul_kronecker_mul,
    piMat_mul, Matrix.one_mul, prefixFactors_snoc A h i a]

/-- All `k` slots: the batch Kraus operator `piKraus A i ⊗ 1_W` (`TC.batch_map`). -/
theorem prefixKraus_self (k : ℕ) (W : Type) [DecidableEq W] (A : I → CMatrix (Fin d))
    (i : Fin k → I) : prefixKraus k W A i = TC.piKraus A i ⊗ₖ (1 : CMatrix W) := by
  have h : piMat (prefixFactors k A i) = TC.piKraus A i := by
    ext x y
    rw [piMat_apply, TC.piKraus_apply]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp [prefixFactors]
  rw [prefixKraus_eq_piMat, h]

/-- The Kraus family of the first `j ≤ k` slots.  Induction on `j`: `slotChain_succ`,
`TC.comp_map_ofKraus`, `slotOp_mul_prefixKraus`, and `TC.ofKraus_equiv` along
`(Fin j → I) × I ≃ (Fin (j + 1) → I)`, `(i, a) ↦ Fin.snoc i a` (`Fin.snocEquiv`); for `j = 0`,
`prefixKraus_zero` and `Unit ≃ (Fin 0 → I)`.  (For `j > k` the statement fails: the unused
indices repeat every Kraus operator.) -/
theorem slotChain_map {k : ℕ} (W : Type) [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    (A : I → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) {j : ℕ} (hj : j ≤ k) :
    (slotChain k W A hA j).map =
      MatrixMap.ofKraus (fun i : Fin j → I => prefixKraus k W A i) := by
  induction j with
  | zero =>
    apply LinearMap.ext
    intro X
    rw [slotChain_zero, TC.idChannel_map_apply, TC.ofKraus_apply, Fintype.sum_unique,
      prefixKraus_zero, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  | succ j ih =>
    have h : j < k := hj
    rw [slotChain_succ W A hA h, TC.comp_map_ofKraus (ih h.le) (slotChannel_map W A hA ⟨j, h⟩)]
    refine Eq.trans ?_
      (TC.ofKraus_equiv (snocIdx j) (fun i : Fin (j + 1) → I => prefixKraus k W A i))
    congr 1
    funext p
    exact slotOp_mul_prefixKraus W A h p.1 p.2

end UBBatchSlotsAux

/-- **Product of slots** (UB plan §2.11): the `k` slot channels, one after the other, are the
batch `A^{⊗k} ⊗ id_W`.  This holds for every `k`, including `k = 0`. -/
theorem slots_eq_batch (k : ℕ) (W : Type) [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    (A : I → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    slotChain k W A hA k = TC.batch k W A hA := by
  apply TC.channel_ext
  rw [UBBatchSlotsAux.slotChain_map W A hA le_rfl, TC.batch_map]
  congr 1
  funext i
  exact UBBatchSlotsAux.prefixKraus_self k W A i

/-- An empty batch is the identity (a segment with `k = 0` in `UBTree`; UB FLAG-17). -/
theorem batch_zero (W : Type) [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    (A : I → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    TC.batch 0 W A hA = Channel.idChannel ((Fin 0 → Fin d) × W) := by
  have hpi : ∀ i : Fin 0 → I, TC.piKraus A i ⊗ₖ (1 : CMatrix W) = 1 := by
    intro i
    have h0 : TC.piKraus A i = 1 := by
      ext x y
      rw [Subsingleton.elim x y, TC.piKraus_apply, Matrix.one_apply_eq]
      exact Fin.prod_univ_zero _
    rw [h0, Matrix.one_kronecker_one]
  apply TC.channel_ext
  apply LinearMap.ext
  intro X
  rw [TC.batch_map, TC.ofKraus_apply, Fintype.sum_unique, hpi, TC.idChannel_map_apply]
  simp

end Chain

/-! ### One-`A` circuits -/

/-- A one-`A` circuit: known channels around `N` parallel calls to `B` followed by one call to
`A` (UB plan D3 and §2.10; the one-`A` circuit of Section 4.1, used in Theorem 6 when
`M_A < 2d²`).  The workspace is `W₁` after `enc` and `W₂` after `mid`.  It is defined here, not
in `UBOneA`, so that `UBTree` can state `exists_tree_oneA` (master plan R27).  The fields follow
`TC.ThreeBatchData`. -/
structure OneAData (d N : ℕ) where
  W₁ : Type
  W₂ : Type
  [fintype₁ : Fintype W₁]
  [fintype₂ : Fintype W₂]
  [decEq₁ : DecidableEq W₁]
  [decEq₂ : DecidableEq W₂]
  enc : Channel (Fin 2 × Fin d) ((Fin N → Fin d) × W₁)
  mid : Channel ((Fin N → Fin d) × W₁) ((Fin 1 → Fin d) × W₂)
  dec : Channel ((Fin 1 → Fin d) × W₂) (Fin 2 × Fin d)

attribute [instance] OneAData.fintype₁ OneAData.fintype₂ OneAData.decEq₁ OneAData.decEq₂

/-- `QC[A,B] = dec ∘ A^{⊗1} ∘ mid ∘ B^{⊗N} ∘ enc` for a one-`A` circuit. -/
def oneAChannel {d N : ℕ} (circ : OneAData d N) {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    Channel (Fin 2 × Fin d) (Fin 2 × Fin d) :=
  circ.dec.comp ((TC.batch 1 circ.W₂ A hA).comp (circ.mid.comp
    ((TC.batch N circ.W₁ B hB).comp circ.enc)))

theorem oneAChannel_map {d N : ℕ} (circ : OneAData d N) {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (oneAChannel circ A B hA hB).map =
      circ.dec.map.comp ((TC.batch 1 circ.W₂ A hA).map.comp (circ.mid.map.comp
        ((TC.batch N circ.W₁ B hB).map.comp circ.enc.map))) :=
  rfl

end
end Indefinite.UB
