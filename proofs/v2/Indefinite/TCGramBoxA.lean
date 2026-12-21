import Indefinite.TCKraus
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Tier C shared layer: Gram maps and chains of slot maps (`TCGramBoxA`)

First part of `TCGramBox` (master plan Tier C outline, Part 3.3 `TC.EnvBox`, Part 5.1
row `TCGramBox`, resolution R15; source lower-bound appendix outline §5.2 `LAppGramBox`, claims
[L1](4)(6), [L4](4) and [H1](6)).  This file holds the part of the Gram form that does not
mention a single box: the two-sided multiplication maps `conjMap`, the Gram maps `gramMap B G`,
and time-ordered chains of slot maps with the statement `multilinear_in_grams`.  Consumers
(`LCFamily1`, `LCFamily2`, `LAppExtract`) import `TCGramBox`, which imports this file; the boxes
themselves (`EnvBox`, `kraus`, `iso`, `kraus_complete_of`, `channel_eq_gram`, `gram_insertion`)
are there.

**Paper.**
* Appendix A (`sec:bitprecision`, proof of `prop:qubit`): "each environment is untouched after
  its call, so we can insert its Gram matrix ... at the end".
* Appendix C (`app:extract`): "The reduced cross block is multilinear in its channel slots and
  depends polynomially on these overlaps", and "Each channel slot occurs linearly and can be used
  only once".
* Appendix E (`app:mark`): "In the expansion of the circuit into completely positive maps, a term
  with `K` marks has at least `2^K/(1+p)^m` times its original weight" (an expansion of the chain
  of slot maps, `mapChainML` with `MultilinearMap.map_sum`).

## Conventions

* `conjMap B B' ρ = B ρ B'ᴴ`.
* `gramMap B G = ∑ᵢ ∑ⱼ G j i • conjMap (B i) (B j)`, that is `ρ ↦ ∑_{i,j} G_{ji} B_i ρ B_jᴴ`.  The
  Gram matrix enters with its indices exchanged: a Kraus family `K κ = ∑ᵢ e i κ • B i` has the map
  `gramMap B G` with `G i j = ⟪e i, e j⟫` (`EnvBox.channel_eq_gram`), which is the LApp plan's
  `∑ b b', ⟪e b', e b⟫ • conjMap (B b) (B b')`.
* `mapChain F = F (L-1) ∘ ⋯ ∘ F 0`: slot `0` acts first, as in a protocol
  `post ∘ (mid_{L-1} ∘ box_{L-1}) ∘ ⋯ ∘ (mid_0 ∘ box_0) ∘ pre` (LC D4, `TC.Protocol`).  It is the
  product `F (L-1) * ⋯ * F 0` in `Module.End ℂ (CMatrix a)` (`mapChain_succ`, `mapChain_succ'`).
* Slot `j` of a Gram chain has its own branch type `β j` (box `A` or box `B`), its branch
  operators `B j`, a fixed map `W j` applied after the box, and a Gram matrix `G j`.
  `gramChain B W` is the `MultilinearMap` `G ↦ mapChain (fun j => W j ∘ gramMap (B j) (G j))`.

## Contents

* `conjMap`, `gramMap`, `gramMap_apply`, `gramMapₗ` (linear in the Gram matrix), `gramMap_add`,
  `gramMap_smul`, `gramMap_zero`.
* `mapChain`, `mapChain_zero`, `mapChain_succ` (the last slot is outermost), `mapChain_succ'`
  (the first slot is innermost), `mapChainML` (multilinear in the slot maps).
* `slotGramₗ`, `gramChain`, `gramChain_apply`, **`multilinear_in_grams`** (the chain is affine in
  each slot's Gram matrix), **`gramChain_expand`** (the label-string expansion: one Gram entry per
  slot, so the chain is a polynomial in the Gram entries, LApp FL27).
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite.TC
noncomputable section

/-! ### Two-sided multiplication maps and Gram maps -/

section GramMaps

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The two-sided multiplication `ρ ↦ B ρ B'ᴴ` (LApp plan, `LAppGramBox`).  For `B = B'` it is
the conjugation by `B`; for `B ≠ B'` it is an off-diagonal term of a Kraus map in Gram form. -/
def conjMap (B B' : Matrix b a ℂ) : MatrixMap a b where
  toFun ρ := B * ρ * B'ᴴ
  map_add' ρ σ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c ρ := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

@[simp] theorem conjMap_apply (B B' : Matrix b a ℂ) (ρ : CMatrix a) :
    conjMap B B' ρ = B * ρ * B'ᴴ :=
  rfl

/-- The Gram map of branch operators `B i` and a Gram matrix `G`:
`ρ ↦ ∑_{i,j} G j i • B i ρ (B j)ᴴ`.  A Kraus family `K κ = ∑ᵢ e i κ • B i` has the map
`gramMap B G` with `G i j = ⟪e i, e j⟫` (`EnvBox.channel_eq_gram`): the channel depends on the
environment vectors only through their Gram matrix (LApp [L1](4)). -/
def gramMap {β : Type*} [Fintype β] (B : β → Matrix b a ℂ) (G : Matrix β β ℂ) : MatrixMap a b :=
  ∑ i, ∑ j, G j i • conjMap (B i) (B j)

theorem gramMap_apply {β : Type*} [Fintype β] (B : β → Matrix b a ℂ) (G : Matrix β β ℂ)
    (ρ : CMatrix a) : gramMap B G ρ = ∑ i, ∑ j, G j i • (B i * ρ * (B j)ᴴ) := by
  simp only [gramMap, LinearMap.sum_apply, LinearMap.smul_apply, conjMap_apply]

/-- `gramMap B` is linear in the Gram matrix. -/
def gramMapₗ {β : Type*} [Fintype β] (B : β → Matrix b a ℂ) :
    Matrix β β ℂ →ₗ[ℂ] MatrixMap a b where
  toFun := gramMap B
  map_add' G G' := by
    simp only [gramMap, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c G := by
    simp only [gramMap, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

@[simp] theorem gramMapₗ_apply {β : Type*} [Fintype β] (B : β → Matrix b a ℂ)
    (G : Matrix β β ℂ) : gramMapₗ B G = gramMap B G :=
  rfl

theorem gramMap_add {β : Type*} [Fintype β] (B : β → Matrix b a ℂ) (G G' : Matrix β β ℂ) :
    gramMap B (G + G') = gramMap B G + gramMap B G' :=
  (gramMapₗ B).map_add G G'

theorem gramMap_smul {β : Type*} [Fintype β] (B : β → Matrix b a ℂ) (c : ℂ)
    (G : Matrix β β ℂ) : gramMap B (c • G) = c • gramMap B G :=
  (gramMapₗ B).map_smul c G

@[simp] theorem gramMap_zero {β : Type*} [Fintype β] (B : β → Matrix b a ℂ) :
    gramMap B (0 : Matrix β β ℂ) = 0 :=
  (gramMapₗ B).map_zero

end GramMaps

/-! ### Chains of slot maps -/

section Chains

variable {a : Type*} [Fintype a] [DecidableEq a]

/-- The time-ordered composition `F (L-1) ∘ ⋯ ∘ F 0` of slot maps on one space: slot `0` acts
first.  It is the product `F (L-1) * ⋯ * F 0` in `Module.End ℂ (CMatrix a)`. -/
def mapChain {L : ℕ} (F : Fin L → MatrixMap a a) : MatrixMap a a :=
  (List.ofFn fun j => (F (Fin.rev j) : Module.End ℂ (CMatrix a))).prod

@[simp] theorem mapChain_zero (F : Fin 0 → MatrixMap a a) : mapChain F = LinearMap.id := by
  simp [mapChain, Module.End.one_eq_id]

/-- The last slot is applied last. -/
theorem mapChain_succ {L : ℕ} (F : Fin (L + 1) → MatrixMap a a) :
    mapChain F = (F (Fin.last L)).comp (mapChain fun j : Fin L => F j.castSucc) := by
  simp only [mapChain, List.ofFn_succ, List.prod_cons, Fin.rev_zero, Fin.rev_succ]
  rfl

/-- The first slot is applied first. -/
theorem mapChain_succ' {L : ℕ} (F : Fin (L + 1) → MatrixMap a a) :
    mapChain F = (mapChain fun j : Fin L => F j.succ).comp (F 0) := by
  simp only [mapChain, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one, Fin.rev_last, Fin.rev_castSucc]
  rfl

variable (a) in
/-- `mapChain` as a multilinear map of the slot maps (each slot map occurs exactly once, in
order).  With `MultilinearMap.map_sum` this expands a chain whose slot maps are sums, e.g. of
completely positive pieces (Appendix E, `app:mark`). -/
def mapChainML (L : ℕ) : MultilinearMap ℂ (fun _ : Fin L => MatrixMap a a) (MatrixMap a a) :=
  (MultilinearMap.mkPiAlgebraFin ℂ L (Module.End ℂ (CMatrix a))).domDomCongr Fin.revPerm

@[simp] theorem mapChainML_apply {L : ℕ} (F : Fin L → MatrixMap a a) :
    mapChainML a L F = mapChain F :=
  rfl

/-- One slot of a Gram chain, as a linear map of the slot's Gram matrix:
`G ↦ W ∘ gramMap B G` (the box in Gram form, followed by the fixed map `W`). -/
def slotGramₗ {β : Type*} [Fintype β] (B : β → CMatrix a) (W : MatrixMap a a) :
    Matrix β β ℂ →ₗ[ℂ] MatrixMap a a where
  toFun G := W.comp (gramMap B G)
  map_add' G G' := by rw [gramMap_add, LinearMap.comp_add]
  map_smul' c G := by rw [gramMap_smul, LinearMap.comp_smul, RingHom.id_apply]

@[simp] theorem slotGramₗ_apply {β : Type*} [Fintype β] (B : β → CMatrix a)
    (W : MatrixMap a a) (G : Matrix β β ℂ) : slotGramₗ B W G = W.comp (gramMap B G) :=
  rfl

/-- The chain of the slot maps `W j ∘ gramMap (B j) (G j)`, as a multilinear map of the slot Gram
matrices `G j` (each slot has its own branch type `β j`). -/
def gramChain {L : ℕ} {β : Fin L → Type*} [∀ j, Fintype (β j)] (B : ∀ j, β j → CMatrix a)
    (W : Fin L → MatrixMap a a) :
    MultilinearMap ℂ (fun j => Matrix (β j) (β j) ℂ) (MatrixMap a a) :=
  (mapChainML a L).compLinearMap fun j => slotGramₗ (B j) (W j)

theorem gramChain_apply {L : ℕ} {β : Fin L → Type*} [∀ j, Fintype (β j)]
    (B : ∀ j, β j → CMatrix a) (W : Fin L → MatrixMap a a) (G : ∀ j, Matrix (β j) (β j) ℂ) :
    gramChain B W G = mapChain fun j => (W j).comp (gramMap (B j) (G j)) :=
  rfl

/-- **Multilinearity in the Gram matrices** (master plan `multilinear_in_grams`; LApp [L1](6),
[L4](4); `app:extract`: "the reduced cross block is multilinear in its channel slots").  The
chain of slot maps `W j ∘ gramMap (B j) (G j)` is affine in the Gram matrix of each slot `s` when
the other slots are fixed: replacing `G s` by `G₁ + c • G₂` gives the chain at `G₁` plus `c`
times the chain at `G₂`.  (Derivatives in a parameter of one slot's Gram matrix therefore enter
linearly, and the product rule over slots follows from `gramChain_expand`.) -/
theorem multilinear_in_grams {L : ℕ} {β : Fin L → Type*} [∀ j, Fintype (β j)]
    (B : ∀ j, β j → CMatrix a) (W : Fin L → MatrixMap a a) (G : ∀ j, Matrix (β j) (β j) ℂ)
    (s : Fin L) (G₁ G₂ : Matrix (β s) (β s) ℂ) (c : ℂ) :
    (mapChain fun j => (W j).comp (gramMap (B j) (Function.update G s (G₁ + c • G₂) j))) =
      (mapChain fun j => (W j).comp (gramMap (B j) (Function.update G s G₁ j))) +
        c • mapChain fun j => (W j).comp (gramMap (B j) (Function.update G s G₂ j)) := by
  have h := (gramChain B W).map_update_add G s G₁ (c • G₂)
  rw [(gramChain B W).map_update_smul G s c G₂] at h
  simpa only [gramChain_apply] using h

/-- **Label-string expansion** (LApp FL27, [L1](6)): the chain is the sum, over the choices of a
pair of branches `r j = (i, i')` at every slot, of the product of one Gram entry `G j i' i` per
slot times the chain of the off-diagonal maps `W j ∘ conjMap (B j i) (B j i')`.  So the chain is a
polynomial in the Gram entries, of degree one in each slot. -/
theorem gramChain_expand {L : ℕ} {β : Fin L → Type*} [∀ j, Fintype (β j)]
    (B : ∀ j, β j → CMatrix a) (W : Fin L → MatrixMap a a) (G : ∀ j, Matrix (β j) (β j) ℂ) :
    gramChain B W G = ∑ r : ∀ j, β j × β j, (∏ j, G j (r j).2 (r j).1) •
      mapChain fun j => (W j).comp (conjMap (B j (r j).1) (B j (r j).2)) := by
  -- each slot map is the sum over pairs of branches of its off-diagonal pieces
  have hslot : ∀ j, slotGramₗ (B j) (W j) (G j) =
      ∑ p : β j × β j, G j p.2 p.1 • (W j).comp (conjMap (B j p.1) (B j p.2)) := by
    intro j
    apply LinearMap.ext
    intro ρ
    simp only [slotGramₗ_apply, LinearMap.comp_apply, gramMap_apply, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, conjMap_apply, Fintype.sum_prod_type]
  calc gramChain B W G
      = mapChainML a L (fun j => slotGramₗ (B j) (W j) (G j)) := rfl
    _ = mapChainML a L (fun j => ∑ p : β j × β j,
          G j p.2 p.1 • (W j).comp (conjMap (B j p.1) (B j p.2))) := by
        simp only [hslot]
    _ = ∑ r : ∀ j, β j × β j, mapChainML a L (fun j =>
          G j (r j).2 (r j).1 • (W j).comp (conjMap (B j (r j).1) (B j (r j).2))) :=
        (mapChainML a L).map_sum
          (fun j (p : β j × β j) => G j p.2 p.1 • (W j).comp (conjMap (B j p.1) (B j p.2)))
    _ = ∑ r : ∀ j, β j × β j, (∏ j, G j (r j).2 (r j).1) •
          mapChain fun j => (W j).comp (conjMap (B j (r j).1) (B j (r j).2)) :=
        Finset.sum_congr rfl fun r _ =>
          (mapChainML a L).map_smul_univ (fun j => G j (r j).2 (r j).1)
            (fun j => (W j).comp (conjMap (B j (r j).1) (B j (r j).2)))

end Chains

end
end Indefinite.TC
