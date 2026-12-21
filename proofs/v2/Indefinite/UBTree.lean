import Indefinite.UBBatchSlots
import Indefinite.TCTreeOps

/-!
# Three-batch and one-`A` circuits as query trees (`UBTree`)

Upper-bound track, wave 1.

**Plan.**  Tier C outline, Part 5.5, row `UBTree` ("`exists_tree` for
`TC.ThreeBatchData` (segments with `k = 0` allowed), `exists_tree_oneA`,
`boxCalls_measureControlTree`"); Part 3.1, item 6 (the proof of the frozen
`ThreeBatch.exists_tree` uses `TC.exists_tree` in `TCFinal`). Resolutions R2 (the
mirrors `boxCalls`, `ThreeBatchData`, `threeBatchChannel` are in `TCBase`), R18 (`lineTree` is in
`TCTreeOps`) and R27 (`OneAData` is in `UBBatchSlots`).  Source plan upper-bound outline: §1.3
(TR, TR1, TR0), §2.11 ("Line trees", "Segments", the assembly, FLAG-17) and §5.2, module 30.

**Paper.**
* Theorem 2 (Section 1, `sections/intro.tex`, `thm:simulation-summary`): three batches of
  parallel calls in a fixed order achieve the upper bound.  The query count is that of an
  ordinary circuit, so the three batches must be read as an ordinary circuit with `2m + N` calls.
* Theorem 5 (Section 4, `sections/ports.tex`, `thm:ub-three-batch`): an ordinary circuit with the
  fixed schedule `A^{⊗m} → B^{⊗N} → A^{⊗m}`.
* Theorem 6 (Section 4.4, `sec:budgets`, `thm:separate`), proof of the upper half: for `M_B < d²`
  the trivial bound (the two-call circuit that measures the control, `measureControlTree`; "at
  `1/2` two calls suffice", Section 1); for `M_A < 2d²` the one-`A` circuit of Section 4.1
  (`sec:late-input`): `N` parallel calls to `B`, then one call to `A`.

The paper treats a batch of parallel calls as a part of an ordinary circuit without comment.  An
ordinary circuit (ICO `BudgetQueryTree.Tree`) has one query register `Fin d` next to a memory
`M`, and its box is `A ⊗ id_M`.  This file turns a three-batch circuit `TC.ThreeBatchData d m N`
(resp. a one-`A` circuit `OneAData d N`) into a tree of budget `2*m + N` (resp. `N + 1`) with the
same channel for every pair of boxes, at most `2m` calls to `A` and `N` calls to `B` on every path
(resp. one call to `A` and `N` to `B`).

## Construction (UB plan §2.11)

* The memory `ThreeBatchMem circ = (𝒫 × W₁) ⊕ (𝒬 × W₂) ⊕ (𝒫 × W₃)` (`𝒫 = Fin m → Fin d`,
  `𝒬 = Fin N → Fin d`) holds the three register sets of the circuit side by side.  A batch is
  made one call at a time: the `s`-th call moves slot `s` into the query register (`slotEmb`,
  `UBBatchSlots`), calls the box and retracts.
* A *segment* of `k` calls to box `b` on the register set `(Fin k → Fin d) × W` (embedded in the
  memory by `inj`), with continuation `next`, is `segment inj w₀ b next = (first, steps)`, with
  `first = segNext inj next 0` and the `s`-th step `(b, segNext inj next (s + 1) ∘ retr_s)`.
  Here `segNext inj next j` is the embedding `emb_j` of slot `j` if `j < k`, and `next` if
  `j = k`, and `retr_s` is the ICO retraction of `slotEmb inj s` with reset value `w₀`.  For
  `k = 0` the segment is `(next, [])` (FLAG-17: the frozen statement allows `m = 0` and `N = 0`).
  `segment_map`: the steps of a segment, run from `first ∘ Y`, give `next ∘ batch k W C ∘ Y`.
* The tree is the line (`TC.lineTree`) of the concatenated segments, built from the end:
  `seg₃ = segment inj₃ w₃ false (emb fin)`, `seg₂ = segment inj₂ w₂ true (seg₃.1 ∘ mid₂)`,
  `seg₁ = segment inj₁ w₁ false (seg₂.1 ∘ mid₁)`, with `pre = seg₁.1 ∘ enc` and
  `post = dec ∘ retr fin w₃`, where `fin = parkEmb d inj₃`; it is cast to the budget `2*m + N`
  (`TC.castTree`).  The one-`A` tree has the two segments `B^{⊗N}` and `A^{⊗1}`.
* The retractions need reset values `w_i` in the register sets.  The trees take them as
  arguments; `exists_tree` obtains them from `TC.nonempty_of_channel`, since the channels `enc`,
  `mid₁`, `mid₂` (resp. `enc`, `mid`) leave nonempty types.

## Contents

* `segNext`, `segNext_of_lt`, `segNext_self`; `segment`, `segment_fst`, `segment_length`,
  `segment_boxes` (the boxes of a segment are `replicate k b`), `segment_map`.
* `ThreeBatchMem`, `threeBatchTree`, `threeBatchTree_map`, `boxCalls_threeBatchTree_false`,
  `boxCalls_threeBatchTree_true`; **`exists_tree`** (TR; the mirror of the frozen
  `ThreeBatch.exists_tree`) and `exists_tree_error` (the same with `TC.simulationError`).
* `OneAMem`, `oneATree`, `oneATree_map`, `boxCalls_oneATree_false`, `boxCalls_oneATree_true`;
  **`exists_tree_oneA`** (TR1) and `exists_tree_oneA_error`.
* **`boxCalls_measureControlTree`** (TR0) and `simulationError_measureControlTree` (the two-call
  tree has error at most `1/2`; `measureControl_error`).
* In `UBTreeAux`: `lineChannel_segment_take` (the induction behind `segment_map`), with
  `take_ofFn_succ` and `segment_take_succ` (one more step of a segment); the memory
  injections `tbInj₁`, `tbInj₂`, `tbInj₃`, `oaInj₁`, `oaInj₂`; the segments `tbSeg₁`, `tbSeg₂`,
  `tbSeg₃`, `oaSeg₁`, `oaSeg₂`; the budget equations `tb_length`, `oa_length`.

## Conventions

* `Ψ.comp Φ` applies `Φ` first.  Every channel identity is an equality of `Channel`s
  (`TC.channel_ext`).  `T.channel F G` runs a tree with box `A = F` (`query false`) and box
  `B = G` (`query true`); here the boxes are `ICO.AllChannelDilation.oracleChannel (M := Mem) A hA`
  and `… B hB`.
* `[NeZero d]` is needed for the parked value `0 : Fin d` of the query register (`slotEmb`,
  `parkEmb`); the frozen `ThreeBatch.exists_tree` has it.
* The `boxCalls` bounds are stated as `≤`, which is what the frozen statement and `UBTheorems`
  use (they are equalities, but `TC.boxCalls_lineTree` needs nonempty types).

## Use by `UBTheorems`

* `simulation_upper_bound'` and case 2 of `separate_budgets_upper'`: `exists_tree_error` for the
  circuit of `three_batch_simulation'`, with `q = 2*m + N`.
* Case 3 of `separate_budgets_upper'` and `oneA_query_cost`: `exists_tree_oneA_error` for the
  one-`A` circuit of `UBOneA`, with `q = N + 1`.
* Case 1 of `separate_budgets_upper'`: `measureControlTree d` (memory `Fin 2`, `q = 2`), with
  `boxCalls_measureControlTree` and `simulationError_measureControlTree`.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree` (the root namespace
already has a `Tree`, so that namespace is not opened). -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite.UB
noncomputable section

/-! ### Segments: a batch of calls, one call at a time -/

section Segments

variable {d : ℕ} [NeZero d] {k : ℕ} {W Mem : Type} [Fintype W] [DecidableEq W] [Fintype Mem]
  [DecidableEq Mem]

/-- What follows the call on slot `j - 1` of a segment: the embedding `emb_j` of slot `j` into
the query register if `j < k`, and the continuation `next` after the last call (`j = k`). -/
def segNext (inj : (Fin k → Fin d) × W ↪ Mem)
    (next : Channel ((Fin k → Fin d) × W) (Fin d × Mem)) (j : ℕ) :
    Channel ((Fin k → Fin d) × W) (Fin d × Mem) :=
  if h : j < k then embChannel (slotEmb inj ⟨j, h⟩) else next

theorem segNext_of_lt (inj : (Fin k → Fin d) × W ↪ Mem)
    (next : Channel ((Fin k → Fin d) × W) (Fin d × Mem)) {j : ℕ} (h : j < k) :
    segNext inj next j = embChannel (slotEmb inj ⟨j, h⟩) :=
  dif_pos h

theorem segNext_self (inj : (Fin k → Fin d) × W ↪ Mem)
    (next : Channel ((Fin k → Fin d) × W) (Fin d × Mem)) : segNext inj next k = next :=
  dif_neg (lt_irrefl k)

/-- A segment of `k` calls to box `b` on the register set `(Fin k → Fin d) × W`, embedded in the
memory by `inj`, followed by the continuation `next` (UB plan §2.11, "Segments").  It is a pair
`(first, steps)`: `first = emb_0` moves slot `0` into the query register, and the `s`-th step
calls box `b`, then retracts slot `s` (reset value `w₀`) and moves slot `s + 1` in, or applies
`next` after the last call.  For `k = 0` it is `(next, [])`. -/
def segment (inj : (Fin k → Fin d) × W ↪ Mem) (w₀ : (Fin k → Fin d) × W) (b : Bool)
    (next : Channel ((Fin k → Fin d) × W) (Fin d × Mem)) :
    Channel ((Fin k → Fin d) × W) (Fin d × Mem) ×
      List (Bool × Channel (Fin d × Mem) (Fin d × Mem)) :=
  (segNext inj next 0, List.ofFn fun s : Fin k =>
    (b, (segNext inj next ((s : ℕ) + 1)).comp
      (ICO.MemoryEmbedding.retractChannel (slotEmb inj s) w₀)))

theorem segment_fst (inj : (Fin k → Fin d) × W ↪ Mem) (w₀ : (Fin k → Fin d) × W) (b : Bool)
    (next : Channel ((Fin k → Fin d) × W) (Fin d × Mem)) :
    (segment inj w₀ b next).1 = segNext inj next 0 :=
  rfl

/-- A segment has one step per call (UB plan: `segment_length`). -/
@[simp] theorem segment_length (inj : (Fin k → Fin d) × W ↪ Mem) (w₀ : (Fin k → Fin d) × W)
    (b : Bool) (next : Channel ((Fin k → Fin d) × W) (Fin d × Mem)) :
    (segment inj w₀ b next).2.length = k :=
  List.length_ofFn

/-- Every step of a segment calls box `b`. -/
theorem segment_boxes (inj : (Fin k → Fin d) × W ↪ Mem) (w₀ : (Fin k → Fin d) × W) (b : Bool)
    (next : Channel ((Fin k → Fin d) × W) (Fin d × Mem)) :
    (segment inj w₀ b next).2.map Prod.fst = List.replicate k b := by
  rw [← List.ofFn_const k b]
  exact List.map_ofFn

namespace UBTreeAux

/-- The first `j + 1` entries of `List.ofFn f` are the first `j` entries and `f j`. -/
theorem take_ofFn_succ {α : Type*} {n : ℕ} (f : Fin n → α) {j : ℕ} (h : j < n) :
    (List.ofFn f).take (j + 1) = (List.ofFn f).take j ++ [f ⟨j, h⟩] := by
  rw [List.take_add_one, List.getElem?_ofFn, dif_pos h, Option.toList_some]

/-- The first `j + 1` steps of a segment are its first `j` steps and the step of slot `j`: a call
to box `b`, the retraction of slot `j`, then `segNext (j + 1)`. -/
theorem segment_take_succ (inj : (Fin k → Fin d) × W ↪ Mem) (w₀ : (Fin k → Fin d) × W)
    (b : Bool) (next : Channel ((Fin k → Fin d) × W) (Fin d × Mem)) {j : ℕ} (h : j < k) :
    (segment inj w₀ b next).2.take (j + 1) =
      (segment inj w₀ b next).2.take j ++
        [(b, (segNext inj next (j + 1)).comp
          (ICO.MemoryEmbedding.retractChannel (slotEmb inj ⟨j, h⟩) w₀))] :=
  take_ofFn_succ _ h

/-- The first `j ≤ k` steps of a segment, run from `emb_0 ∘ Y`, give `segNext j ∘ Slot_{j-1}(C)
∘ ⋯ ∘ Slot_0(C) ∘ Y`, provided the box `b` of the segment is `C ⊗ id_Mem` (`hbox`; `F` is box
`A`, `G` is box `B`).

Proof route: induction on `j`.  For `j = 0`: `List.take_zero`, `TC.lineChannel_nil`,
`slotChain_zero`, `TC.idChannel_comp`.  Step `j → j + 1` with `j < k`: `List.take_succ` and
`List.getElem?_ofFn` give `take (j+1) steps = take j steps ++ [(b, segNext (j+1) ∘ retr_j)]`;
then `TC.lineChannel_append`, `TC.lineChannel_cons`, `TC.lineChannel_nil`, the induction
hypothesis, `hbox`, `segNext_of_lt` (so `segNext j = emb_j`), `slot_channel_step` (with
`c = segNext (j+1)` and `Y := slotChain … j ∘ Y`) and `slotChain_succ`; the associativity of
`comp` is `rfl` (`TC.channel_comp_assoc`).  This is the route of the UBBatchSlots docstring,
checked there on a segment of two calls.  Unfold the line only by `rw` with the `rfl` lemmas
`TC.lineChannel_cons`, `TC.lineChannel_nil`, `TC.lineChannel_append`, and resolve the box by
`hbox`: unfolding `List.foldl` by `simp` made the kernel time out there. -/
theorem lineChannel_segment_take {Z : Type} [Fintype Z] [DecidableEq Z] {I : Type} [Fintype I]
    [DecidableEq I] (inj : (Fin k → Fin d) × W ↪ Mem) (w₀ : (Fin k → Fin d) × W) (b : Bool)
    (next : Channel ((Fin k → Fin d) × W) (Fin d × Mem))
    (F G : Channel (Fin d × Mem) (Fin d × Mem)) (C : I → CMatrix (Fin d))
    (hC : ∑ i, (C i)ᴴ * C i = 1)
    (hbox : (if b then G else F) = ICO.AllChannelDilation.oracleChannel (M := Mem) C hC)
    (Y : Channel Z ((Fin k → Fin d) × W)) {j : ℕ} (hj : j ≤ k) :
    TC.lineChannel F G ((segNext inj next 0).comp Y) ((segment inj w₀ b next).2.take j) =
      (segNext inj next j).comp ((slotChain k W C hC j).comp Y) := by
  induction j with
  | zero =>
    rw [List.take_zero, TC.lineChannel_nil, slotChain_zero, TC.idChannel_comp]
  | succ j ih =>
    have h : j < k := hj
    rw [segment_take_succ inj w₀ b next h, TC.lineChannel_append, ih h.le, TC.lineChannel_cons,
      TC.lineChannel_nil, hbox, segNext_of_lt inj next h,
      slot_channel_step inj ⟨j, h⟩ w₀ C hC (segNext inj next (j + 1))
        ((slotChain k W C hC j).comp Y),
      slotChain_succ W C hC h, TC.channel_comp_assoc]

end UBTreeAux

/-- **A segment makes a batch** (UB plan §2.11: "the composite `retr`/`emb`/oracle chain of a
segment equals `next ∘ batch k W_i box_b`").  If box `b` is `C ⊗ id_Mem`, the steps of the
segment, run from `first ∘ Y`, give `next ∘ C^{⊗k} ∘ Y`.  This holds for every `k`, including
`k = 0`. -/
theorem segment_map {Z : Type} [Fintype Z] [DecidableEq Z] {I : Type} [Fintype I]
    [DecidableEq I] (inj : (Fin k → Fin d) × W ↪ Mem) (w₀ : (Fin k → Fin d) × W) (b : Bool)
    (next : Channel ((Fin k → Fin d) × W) (Fin d × Mem))
    (F G : Channel (Fin d × Mem) (Fin d × Mem)) (C : I → CMatrix (Fin d))
    (hC : ∑ i, (C i)ᴴ * C i = 1)
    (hbox : (if b then G else F) = ICO.AllChannelDilation.oracleChannel (M := Mem) C hC)
    (Y : Channel Z ((Fin k → Fin d) × W)) :
    TC.lineChannel F G ((segment inj w₀ b next).1.comp Y) (segment inj w₀ b next).2 =
      next.comp ((TC.batch k W C hC).comp Y) := by
  have h := UBTreeAux.lineChannel_segment_take inj w₀ b next F G C hC hbox Y (le_refl k)
  rw [List.take_of_length_le (segment_length inj w₀ b next).le, segNext_self,
    slots_eq_batch] at h
  exact h

end Segments

/-! ### The tree of a three-batch circuit -/

section ThreeBatchTree

variable {d m N : ℕ}

/-- The memory of the tree of a three-batch circuit: its three register sets side by side
(UB plan §2.11: `M := (𝒫 × W₁) ⊕ (𝒬 × W₂) ⊕ (𝒫 × W₃)`).  It is a plain `def` with its own
`Fintype` and `DecidableEq` instances: as an `abbrev`, the instance for `Fin d × ThreeBatchMem
circ` exceeds the size bound of instance synthesis. -/
def ThreeBatchMem (circ : TC.ThreeBatchData d m N) : Type :=
  ((Fin m → Fin d) × circ.W₁) ⊕ ((Fin N → Fin d) × circ.W₂) ⊕ ((Fin m → Fin d) × circ.W₃)

instance ThreeBatchMem.instFintype (circ : TC.ThreeBatchData d m N) :
    Fintype (ThreeBatchMem circ) :=
  inferInstanceAs (Fintype
    (((Fin m → Fin d) × circ.W₁) ⊕ ((Fin N → Fin d) × circ.W₂) ⊕ ((Fin m → Fin d) × circ.W₃)))

instance ThreeBatchMem.instDecidableEq (circ : TC.ThreeBatchData d m N) :
    DecidableEq (ThreeBatchMem circ) :=
  inferInstanceAs (DecidableEq
    (((Fin m → Fin d) × circ.W₁) ⊕ ((Fin N → Fin d) × circ.W₂) ⊕ ((Fin m → Fin d) × circ.W₃)))

namespace UBTreeAux

/-- The first register set of a three-batch circuit in the memory. -/
def tbInj₁ (circ : TC.ThreeBatchData d m N) : (Fin m → Fin d) × circ.W₁ ↪ ThreeBatchMem circ where
  toFun x := Sum.inl x
  inj' _ _ h := Sum.inl_injective h

/-- The second register set of a three-batch circuit in the memory. -/
def tbInj₂ (circ : TC.ThreeBatchData d m N) : (Fin N → Fin d) × circ.W₂ ↪ ThreeBatchMem circ where
  toFun x := Sum.inr (Sum.inl x)
  inj' _ _ h := Sum.inl_injective (Sum.inr_injective h)

/-- The third register set of a three-batch circuit in the memory. -/
def tbInj₃ (circ : TC.ThreeBatchData d m N) : (Fin m → Fin d) × circ.W₃ ↪ ThreeBatchMem circ where
  toFun x := Sum.inr (Sum.inr x)
  inj' _ _ h := Sum.inr_injective (Sum.inr_injective h)

/-- The third segment: `m` calls to `A` on the third register set, then park it
(`emb ι_fin`). -/
def tbSeg₃ [NeZero d] (circ : TC.ThreeBatchData d m N) (w₃ : (Fin m → Fin d) × circ.W₃) :=
  segment (tbInj₃ circ) w₃ false (embChannel (parkEmb d (tbInj₃ circ)))

/-- The second segment: `N` calls to `B` on the second register set, then `mid₂` and the start
of the third segment. -/
def tbSeg₂ [NeZero d] (circ : TC.ThreeBatchData d m N) (w₂ : (Fin N → Fin d) × circ.W₂)
    (w₃ : (Fin m → Fin d) × circ.W₃) :=
  segment (tbInj₂ circ) w₂ true ((tbSeg₃ circ w₃).1.comp circ.mid₂)

/-- The first segment: `m` calls to `A` on the first register set, then `mid₁` and the start of
the second segment. -/
def tbSeg₁ [NeZero d] (circ : TC.ThreeBatchData d m N) (w₁ : (Fin m → Fin d) × circ.W₁)
    (w₂ : (Fin N → Fin d) × circ.W₂) (w₃ : (Fin m → Fin d) × circ.W₃) :=
  segment (tbInj₁ circ) w₁ false ((tbSeg₂ circ w₂ w₃).1.comp circ.mid₁)

/-- The line of a three-batch circuit has `m + N + m = 2*m + N` steps. -/
theorem tb_length [NeZero d] (circ : TC.ThreeBatchData d m N) (w₁ : (Fin m → Fin d) × circ.W₁)
    (w₂ : (Fin N → Fin d) × circ.W₂) (w₃ : (Fin m → Fin d) × circ.W₃) :
    ((tbSeg₁ circ w₁ w₂ w₃).2 ++ (tbSeg₂ circ w₂ w₃).2 ++ (tbSeg₃ circ w₃).2).length =
      2 * m + N := by
  simp only [List.length_append, tbSeg₁, tbSeg₂, tbSeg₃, segment_length]
  omega

end UBTreeAux

/-- **The tree of a three-batch circuit** (UB plan §2.11, TR): the line of the three segments
`A^{⊗m}`, `B^{⊗N}`, `A^{⊗m}` between `pre = seg₁.first ∘ enc` and `post = dec ∘ retr ι_fin`,
cast to the budget `2*m + N`.  The reset values `w₁, w₂, w₃` of the retractions are arbitrary. -/
def threeBatchTree [NeZero d] (circ : TC.ThreeBatchData d m N)
    (w₁ : (Fin m → Fin d) × circ.W₁) (w₂ : (Fin N → Fin d) × circ.W₂)
    (w₃ : (Fin m → Fin d) × circ.W₃) :
    QTree (Fin d × ThreeBatchMem circ) (Fin 2 × Fin d) (2 * m + N) (Fin 2 × Fin d) :=
  TC.castTree (UBTreeAux.tb_length circ w₁ w₂ w₃)
    (TC.lineTree ((UBTreeAux.tbSeg₁ circ w₁ w₂ w₃).1.comp circ.enc)
      ((UBTreeAux.tbSeg₁ circ w₁ w₂ w₃).2 ++ (UBTreeAux.tbSeg₂ circ w₂ w₃).2 ++
        (UBTreeAux.tbSeg₃ circ w₃).2)
      (circ.dec.comp
        (ICO.MemoryEmbedding.retractChannel (parkEmb d (UBTreeAux.tbInj₃ circ)) w₃)))

/-- The tree of a three-batch circuit has the channel of the circuit, for every pair of boxes.

Proof via `segment_map`.
`rw [threeBatchTree, TC.castTree_map, TC.lineTree_map, TC.lineChannel_append,
TC.lineChannel_append]`; three instances `k₁ k₂ k₃` of `segment_map` with the explicit boxes
`F = oracleChannel A hA`, `G = oracleChannel B hB`, `hbox := rfl`, and `Y := circ.enc`,
`Y := circ.mid₁ ∘ A^{⊗m} ∘ enc`, `Y := circ.mid₂ ∘ B^{⊗N} ∘ circ.mid₁ ∘ A^{⊗m} ∘ enc`;
`erw [k₁, k₂, k₃]` (the goal matches up to unfolding `UBTreeAux.tbSeg_i` and the associativity
of `comp`, which is `rfl`); then `TC.channel_comp_assoc`, `retract_comp_embChannel`,
`TC.idChannel_comp` and `rfl`. -/
theorem threeBatchTree_map [NeZero d] (circ : TC.ThreeBatchData d m N)
    (w₁ : (Fin m → Fin d) × circ.W₁) (w₂ : (Fin N → Fin d) × circ.W₂)
    (w₃ : (Fin m → Fin d) × circ.W₃) {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (threeBatchTree circ w₁ w₂ w₃).channel
        (ICO.AllChannelDilation.oracleChannel (M := ThreeBatchMem circ) A hA)
        (ICO.AllChannelDilation.oracleChannel (M := ThreeBatchMem circ) B hB) =
      TC.threeBatchChannel circ A B hA hB := by
  rw [threeBatchTree, TC.castTree_map, TC.lineTree_map, TC.lineChannel_append,
    TC.lineChannel_append]
  have k₁ := segment_map (UBTreeAux.tbInj₁ circ) w₁ false
    ((UBTreeAux.tbSeg₂ circ w₂ w₃).1.comp circ.mid₁)
    (ICO.AllChannelDilation.oracleChannel (M := ThreeBatchMem circ) A hA)
    (ICO.AllChannelDilation.oracleChannel (M := ThreeBatchMem circ) B hB) A hA rfl circ.enc
  have k₂ := segment_map (UBTreeAux.tbInj₂ circ) w₂ true
    ((UBTreeAux.tbSeg₃ circ w₃).1.comp circ.mid₂)
    (ICO.AllChannelDilation.oracleChannel (M := ThreeBatchMem circ) A hA)
    (ICO.AllChannelDilation.oracleChannel (M := ThreeBatchMem circ) B hB) B hB rfl
    (circ.mid₁.comp ((TC.batch m circ.W₁ A hA).comp circ.enc))
  have k₃ := segment_map (UBTreeAux.tbInj₃ circ) w₃ false
    (embChannel (parkEmb d (UBTreeAux.tbInj₃ circ)))
    (ICO.AllChannelDilation.oracleChannel (M := ThreeBatchMem circ) A hA)
    (ICO.AllChannelDilation.oracleChannel (M := ThreeBatchMem circ) B hB) A hA rfl
    (circ.mid₂.comp ((TC.batch N circ.W₂ B hB).comp
      (circ.mid₁.comp ((TC.batch m circ.W₁ A hA).comp circ.enc))))
  erw [k₁, k₂, k₃]
  rw [TC.channel_comp_assoc circ.dec
      (ICO.MemoryEmbedding.retractChannel (parkEmb d (UBTreeAux.tbInj₃ circ)) w₃),
    ← TC.channel_comp_assoc
      (ICO.MemoryEmbedding.retractChannel (parkEmb d (UBTreeAux.tbInj₃ circ)) w₃)
      (embChannel (parkEmb d (UBTreeAux.tbInj₃ circ))),
    retract_comp_embChannel, TC.idChannel_comp]
  rfl

/-- The tree of a three-batch circuit calls `A` at most `2m` times on every path. -/
theorem boxCalls_threeBatchTree_false [NeZero d] (circ : TC.ThreeBatchData d m N)
    (w₁ : (Fin m → Fin d) × circ.W₁) (w₂ : (Fin N → Fin d) × circ.W₂)
    (w₃ : (Fin m → Fin d) × circ.W₃) :
    TC.boxCalls false (threeBatchTree circ w₁ w₂ w₃) ≤ 2 * m := by
  rw [threeBatchTree, TC.boxCalls_castTree]
  refine (TC.boxCalls_lineTree_le false _ _ _).trans (le_of_eq ?_)
  simp only [UBTreeAux.tbSeg₁, UBTreeAux.tbSeg₂, UBTreeAux.tbSeg₃, List.map_append,
    segment_boxes, List.count_append, List.count_replicate]
  simp
  omega

/-- The tree of a three-batch circuit calls `B` at most `N` times on every path. -/
theorem boxCalls_threeBatchTree_true [NeZero d] (circ : TC.ThreeBatchData d m N)
    (w₁ : (Fin m → Fin d) × circ.W₁) (w₂ : (Fin N → Fin d) × circ.W₂)
    (w₃ : (Fin m → Fin d) × circ.W₃) :
    TC.boxCalls true (threeBatchTree circ w₁ w₂ w₃) ≤ N := by
  rw [threeBatchTree, TC.boxCalls_castTree]
  refine (TC.boxCalls_lineTree_le true _ _ _).trans (le_of_eq ?_)
  simp only [UBTreeAux.tbSeg₁, UBTreeAux.tbSeg₂, UBTreeAux.tbSeg₃, List.map_append,
    segment_boxes, List.count_append, List.count_replicate]
  simp

end ThreeBatchTree

/-- **A three-batch circuit is an ordinary circuit with `2m + N` calls** (UB plan TR; the mirror
of the frozen `ThreeBatch.exists_tree`, with `TC.ThreeBatchData`, `TC.boxCalls` and
`TC.threeBatchChannel`).  There is no hypothesis on `m` or `N` (FLAG-17). -/
theorem exists_tree {d m N : ℕ} [NeZero d] (circ : TC.ThreeBatchData d m N) :
    ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M)
      (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) (2 * m + N) (Fin 2 × Fin d)),
      TC.boxCalls false tree ≤ 2 * m ∧ TC.boxCalls true tree ≤ N ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        (tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
          (ICO.AllChannelDilation.oracleChannel (M := M) B hB)) =
          TC.threeBatchChannel circ A B hA hB := by
  obtain ⟨w₁⟩ : Nonempty ((Fin m → Fin d) × circ.W₁) := TC.nonempty_of_channel circ.enc
  have : Nonempty ((Fin m → Fin d) × circ.W₁) := ⟨w₁⟩
  obtain ⟨w₂⟩ : Nonempty ((Fin N → Fin d) × circ.W₂) := TC.nonempty_of_channel circ.mid₁
  have : Nonempty ((Fin N → Fin d) × circ.W₂) := ⟨w₂⟩
  obtain ⟨w₃⟩ : Nonempty ((Fin m → Fin d) × circ.W₃) := TC.nonempty_of_channel circ.mid₂
  exact ⟨ThreeBatchMem circ, inferInstance, inferInstance, threeBatchTree circ w₁ w₂ w₃,
    boxCalls_threeBatchTree_false circ w₁ w₂ w₃, boxCalls_threeBatchTree_true circ w₁ w₂ w₃,
    fun A B hA hB => threeBatchTree_map circ w₁ w₂ w₃ A B hA hB⟩

/-- `exists_tree` with the error of the tree: `TC.simulationError` of the tree is the half
diamond distance between the three-batch channel and the switch (the form used by
`simulation_upper_bound'` and `separate_budgets_upper'` in `UBTheorems`). -/
theorem exists_tree_error {d m N : ℕ} [NeZero d] (circ : TC.ThreeBatchData d m N) :
    ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M)
      (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) (2 * m + N) (Fin 2 × Fin d)),
      TC.boxCalls false tree ≤ 2 * m ∧ TC.boxCalls true tree ≤ N ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        TC.simulationError tree A B hA hB =
          (TC.threeBatchChannel circ A B hA hB).diamondTraceDistance
            (fullSwitchChannel A B hA hB) := by
  obtain ⟨M, hM, hM', tree, h₁, h₂, h₃⟩ := exists_tree circ
  exact ⟨M, hM, hM', tree, h₁, h₂, fun A B hA hB =>
    congrArg (fun Φ : Channel (Fin 2 × Fin d) (Fin 2 × Fin d) =>
      Φ.diamondTraceDistance (fullSwitchChannel A B hA hB)) (h₃ A B hA hB)⟩

/-! ### The tree of a one-`A` circuit -/

section OneATree

variable {d N : ℕ}

/-- The memory of the tree of a one-`A` circuit: its two register sets side by side.  A plain
`def` with its own instances, as `ThreeBatchMem`. -/
def OneAMem (circ : OneAData d N) : Type :=
  ((Fin N → Fin d) × circ.W₁) ⊕ ((Fin 1 → Fin d) × circ.W₂)

instance OneAMem.instFintype (circ : OneAData d N) : Fintype (OneAMem circ) :=
  inferInstanceAs (Fintype (((Fin N → Fin d) × circ.W₁) ⊕ ((Fin 1 → Fin d) × circ.W₂)))

instance OneAMem.instDecidableEq (circ : OneAData d N) : DecidableEq (OneAMem circ) :=
  inferInstanceAs (DecidableEq (((Fin N → Fin d) × circ.W₁) ⊕ ((Fin 1 → Fin d) × circ.W₂)))

namespace UBTreeAux

/-- The first register set of a one-`A` circuit (the `B` batch) in the memory. -/
def oaInj₁ (circ : OneAData d N) : (Fin N → Fin d) × circ.W₁ ↪ OneAMem circ where
  toFun x := Sum.inl x
  inj' _ _ h := Sum.inl_injective h

/-- The second register set of a one-`A` circuit (the call to `A`) in the memory. -/
def oaInj₂ (circ : OneAData d N) : (Fin 1 → Fin d) × circ.W₂ ↪ OneAMem circ where
  toFun x := Sum.inr x
  inj' _ _ h := Sum.inr_injective h

/-- The second segment: one call to `A`, then park the register set. -/
def oaSeg₂ [NeZero d] (circ : OneAData d N) (w₂ : (Fin 1 → Fin d) × circ.W₂) :=
  segment (oaInj₂ circ) w₂ false (embChannel (parkEmb d (oaInj₂ circ)))

/-- The first segment: `N` calls to `B`, then `mid` and the start of the second segment. -/
def oaSeg₁ [NeZero d] (circ : OneAData d N) (w₁ : (Fin N → Fin d) × circ.W₁)
    (w₂ : (Fin 1 → Fin d) × circ.W₂) :=
  segment (oaInj₁ circ) w₁ true ((oaSeg₂ circ w₂).1.comp circ.mid)

/-- The line of a one-`A` circuit has `N + 1` steps. -/
theorem oa_length [NeZero d] (circ : OneAData d N) (w₁ : (Fin N → Fin d) × circ.W₁)
    (w₂ : (Fin 1 → Fin d) × circ.W₂) :
    ((oaSeg₁ circ w₁ w₂).2 ++ (oaSeg₂ circ w₂).2).length = N + 1 := by
  simp only [List.length_append, oaSeg₁, oaSeg₂, segment_length]

end UBTreeAux

/-- **The tree of a one-`A` circuit** (UB plan §2.11, TR1): the line of the two segments
`B^{⊗N}`, `A^{⊗1}` between `seg₁.first ∘ enc` and `dec ∘ retr ι_fin`, cast to the budget
`N + 1`. -/
def oneATree [NeZero d] (circ : OneAData d N) (w₁ : (Fin N → Fin d) × circ.W₁)
    (w₂ : (Fin 1 → Fin d) × circ.W₂) :
    QTree (Fin d × OneAMem circ) (Fin 2 × Fin d) (N + 1) (Fin 2 × Fin d) :=
  TC.castTree (UBTreeAux.oa_length circ w₁ w₂)
    (TC.lineTree ((UBTreeAux.oaSeg₁ circ w₁ w₂).1.comp circ.enc)
      ((UBTreeAux.oaSeg₁ circ w₁ w₂).2 ++ (UBTreeAux.oaSeg₂ circ w₂).2)
      (circ.dec.comp
        (ICO.MemoryEmbedding.retractChannel (parkEmb d (UBTreeAux.oaInj₂ circ)) w₂)))

/-- The tree of a one-`A` circuit has the channel of the circuit, for every pair of boxes.

Proof via `segment_map`, as for
`threeBatchTree_map`, with two segments: `rw [oneATree, TC.castTree_map, TC.lineTree_map,
TC.lineChannel_append]`, `segment_map` for `UBTreeAux.oaSeg₁` (`C := B`, `Y := circ.enc`) and
for `UBTreeAux.oaSeg₂` (`C := A`, `Y := circ.mid ∘ B^{⊗N} ∘ enc`), `erw` with both; close with
`TC.channel_comp_assoc`, `retract_comp_embChannel (parkEmb d _) w₂`, `TC.idChannel_comp` and
`rfl`. -/
theorem oneATree_map [NeZero d] (circ : OneAData d N) (w₁ : (Fin N → Fin d) × circ.W₁)
    (w₂ : (Fin 1 → Fin d) × circ.W₂) {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (oneATree circ w₁ w₂).channel
        (ICO.AllChannelDilation.oracleChannel (M := OneAMem circ) A hA)
        (ICO.AllChannelDilation.oracleChannel (M := OneAMem circ) B hB) =
      oneAChannel circ A B hA hB := by
  rw [oneATree, TC.castTree_map, TC.lineTree_map, TC.lineChannel_append]
  have k₁ := segment_map (UBTreeAux.oaInj₁ circ) w₁ true
    ((UBTreeAux.oaSeg₂ circ w₂).1.comp circ.mid)
    (ICO.AllChannelDilation.oracleChannel (M := OneAMem circ) A hA)
    (ICO.AllChannelDilation.oracleChannel (M := OneAMem circ) B hB) B hB rfl circ.enc
  have k₂ := segment_map (UBTreeAux.oaInj₂ circ) w₂ false
    (embChannel (parkEmb d (UBTreeAux.oaInj₂ circ)))
    (ICO.AllChannelDilation.oracleChannel (M := OneAMem circ) A hA)
    (ICO.AllChannelDilation.oracleChannel (M := OneAMem circ) B hB) A hA rfl
    (circ.mid.comp ((TC.batch N circ.W₁ B hB).comp circ.enc))
  erw [k₁, k₂]
  rw [TC.channel_comp_assoc circ.dec
      (ICO.MemoryEmbedding.retractChannel (parkEmb d (UBTreeAux.oaInj₂ circ)) w₂),
    ← TC.channel_comp_assoc
      (ICO.MemoryEmbedding.retractChannel (parkEmb d (UBTreeAux.oaInj₂ circ)) w₂)
      (embChannel (parkEmb d (UBTreeAux.oaInj₂ circ))),
    retract_comp_embChannel, TC.idChannel_comp]
  rfl

/-- The tree of a one-`A` circuit calls `A` at most once on every path. -/
theorem boxCalls_oneATree_false [NeZero d] (circ : OneAData d N)
    (w₁ : (Fin N → Fin d) × circ.W₁) (w₂ : (Fin 1 → Fin d) × circ.W₂) :
    TC.boxCalls false (oneATree circ w₁ w₂) ≤ 1 := by
  rw [oneATree, TC.boxCalls_castTree]
  refine (TC.boxCalls_lineTree_le false _ _ _).trans (le_of_eq ?_)
  simp only [UBTreeAux.oaSeg₁, UBTreeAux.oaSeg₂, List.map_append, segment_boxes,
    List.count_append, List.count_replicate]
  simp

/-- The tree of a one-`A` circuit calls `B` at most `N` times on every path. -/
theorem boxCalls_oneATree_true [NeZero d] (circ : OneAData d N)
    (w₁ : (Fin N → Fin d) × circ.W₁) (w₂ : (Fin 1 → Fin d) × circ.W₂) :
    TC.boxCalls true (oneATree circ w₁ w₂) ≤ N := by
  rw [oneATree, TC.boxCalls_castTree]
  refine (TC.boxCalls_lineTree_le true _ _ _).trans (le_of_eq ?_)
  simp only [UBTreeAux.oaSeg₁, UBTreeAux.oaSeg₂, List.map_append, segment_boxes,
    List.count_append, List.count_replicate]
  simp

end OneATree

/-- **A one-`A` circuit is an ordinary circuit with `N + 1` calls**: one call to `A` and `N`
calls to `B` (UB plan TR1; used for Theorem 6 when `M_A < 2d²` and for the corollary O1). -/
theorem exists_tree_oneA {d N : ℕ} [NeZero d] (circ : OneAData d N) :
    ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M)
      (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) (N + 1) (Fin 2 × Fin d)),
      TC.boxCalls false tree ≤ 1 ∧ TC.boxCalls true tree ≤ N ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        (tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
          (ICO.AllChannelDilation.oracleChannel (M := M) B hB)) =
          oneAChannel circ A B hA hB := by
  obtain ⟨w₁⟩ : Nonempty ((Fin N → Fin d) × circ.W₁) := TC.nonempty_of_channel circ.enc
  have : Nonempty ((Fin N → Fin d) × circ.W₁) := ⟨w₁⟩
  obtain ⟨w₂⟩ : Nonempty ((Fin 1 → Fin d) × circ.W₂) := TC.nonempty_of_channel circ.mid
  exact ⟨OneAMem circ, inferInstance, inferInstance, oneATree circ w₁ w₂,
    boxCalls_oneATree_false circ w₁ w₂, boxCalls_oneATree_true circ w₁ w₂,
    fun A B hA hB => oneATree_map circ w₁ w₂ A B hA hB⟩

/-- `exists_tree_oneA` with the error of the tree (the form used by `separate_budgets_upper'`
and `oneA_query_cost` in `UBTheorems`). -/
theorem exists_tree_oneA_error {d N : ℕ} [NeZero d] (circ : OneAData d N) :
    ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M)
      (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) (N + 1) (Fin 2 × Fin d)),
      TC.boxCalls false tree ≤ 1 ∧ TC.boxCalls true tree ≤ N ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        TC.simulationError tree A B hA hB =
          (oneAChannel circ A B hA hB).diamondTraceDistance (fullSwitchChannel A B hA hB) := by
  obtain ⟨M, hM, hM', tree, h₁, h₂, h₃⟩ := exists_tree_oneA circ
  exact ⟨M, hM, hM', tree, h₁, h₂, fun A B hA hB =>
    congrArg (fun Φ : Channel (Fin 2 × Fin d) (Fin 2 × Fin d) =>
      Φ.diamondTraceDistance (fullSwitchChannel A B hA hB)) (h₃ A B hA hB)⟩

/-! ### The two-call tree that measures the control -/

/-- **The two-call tree calls each box at most once on every path** (UB plan TR0):
`measureControlTree d` (`SimulationEdges`) measures the control and calls `A` then `B`, or `B`
then `A`. -/
theorem boxCalls_measureControlTree (b : Bool) (d : ℕ) :
    TC.boxCalls b (measureControlTree d) ≤ 1 := by
  rw [measureControlTree, TC.boxCalls_node]
  refine Finset.sup_le fun c _ => ?_
  by_cases hc : c = 0
  · rw [if_pos hc, TC.boxCalls_query, TC.boxCalls_query, TC.boxCalls_stop]
    cases b <;> simp
  · rw [if_neg hc, TC.boxCalls_query, TC.boxCalls_query, TC.boxCalls_stop]
    cases b <;> simp

/-- The two-call tree has error at most `1/2` (`measureControl_error`, restated with
`TC.simulationError`; case 1 of Theorem 6). -/
theorem simulationError_measureControlTree {d : ℕ} [NeZero d] {I J : Type} [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] (A : I → CMatrix (Fin d))
    (B : J → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    TC.simulationError (measureControlTree d) A B hA hB ≤ 1 / 2 :=
  measureControl_error A B hA hB

end
end Indefinite.UB
