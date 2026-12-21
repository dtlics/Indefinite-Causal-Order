import Indefinite.SimulationEdges

/-!
# Tier C base: mirrors of the frozen definitions of `QueryCost.lean`

`Indefinite/QueryCost.lean` states Theorem 2 (`Q_ε(d) = Θ(d²/ε^{1/3})`, Section 1), Theorem 5
(three batches of parallel calls, Section 4) and Theorem 6 (separate budgets, Section 4 and
Appendix F), and it defines the objects these statements use.  `QueryCost.lean` imports the
Tier C proofs, so no Tier C module may import it.  Every Tier C module imports this file instead.
It holds verbatim mirrors of the frozen definitions (master plan Tier C outline,
Part 3.1 item 1, Part 5.1 row `TCBase`, resolutions R1 and R2):

* `boxCalls b tree`: the largest number of calls to box `b` (`false` = `A`, `true` = `B`) on a
  path of the tree.  It is written with the same `induction` script as the frozen definition.
  Its `@[simp]` equations are `boxCalls_stop`, `boxCalls_query` and `boxCalls_node`;
  `boxCalls_le_budget` bounds it by the budget.
* `simulationError tree A B hA hB = ½‖QC[A,B] - SW[A,B]‖_◇`.  New: `plusError tree A hA`, the
  error of a circuit that receives only the target, with both boxes equal to `A`, against the
  switch with control `|+⟩` (`plusSwitchChannel A A`).  This is the quantity of
  `simulation_lower_bound_plus` ("even when `A = B` and the control starts in `|+⟩`").
* `piKraus` (`A_{i_1} ⊗ ⋯ ⊗ A_{i_k}`) with `piKraus_complete` and `batchKraus_complete`, and
  `batch k W A hA`: `k` parallel calls to `A`, one on each register, next to a workspace `W`.
* `ThreeBatchData`, a field-for-field copy of `ThreeBatch` with its instances, and
  `threeBatchChannel`: `dec ∘ A^{⊗m} ∘ mid₂ ∘ B^{⊗N} ∘ mid₁ ∘ A^{⊗m} ∘ enc` (Theorem 5).
* `channel_ext : Φ.map = Ψ.map → Φ = Ψ`, since QIT `Channel` has no extensionality lemma.

Each mirror is definitionally equal to its frozen original.  The bridge proofs in
`QueryCost.lean` therefore use `rfl` or `exact` with the mirror theorem.
A `ThreeBatch` and a `ThreeBatchData` are converted field by
field (`⟨c.W₁, c.W₂, c.W₃, c.enc, c.mid₁, c.mid₂, c.dec⟩`); the channels then agree by `rfl`.
This file must never import `Indefinite.QueryCost`.
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite.TC
noncomputable section

/-! ### Extensionality of channels -/

/-- Channels with the same map are equal: the other fields of a QIT `Channel` are
propositions. -/
theorem channel_ext {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {Φ Ψ : Channel a b} (h : Φ.map = Ψ.map) : Φ = Ψ := by
  obtain ⟨m, _, _, _⟩ := Φ
  obtain ⟨m', _, _, _⟩ := Ψ
  change m = m' at h
  subst h
  rfl

theorem channel_ext_iff {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {Φ Ψ : Channel a b} : Φ = Ψ ↔ Φ.map = Ψ.map :=
  ⟨by rintro rfl; rfl, channel_ext⟩

/-! ### Calls per box -/

/-- The largest number of calls to box `b` (`false` = first box `A`, `true` = second box `B`) on
a path of the tree.  Mirror of `Indefinite.boxCalls` (same `induction` script). -/
def boxCalls {H O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O] (b : Bool)
    {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (tree : ICO.BudgetQueryTree.Tree H O q B) : ℕ := by
  induction tree with
  | stop _ => exact 0
  | query b' _ ih => exact (if b' = b then 1 else 0) + ih
  | node _ _ ih => exact Finset.univ.sup ih

section BoxCalls

variable {H O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]

@[simp] theorem boxCalls_stop (b : Bool) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (after : Channel B O) :
    boxCalls b (ICO.BudgetQueryTree.Tree.stop after : ICO.BudgetQueryTree.Tree H O q B) = 0 :=
  rfl

@[simp] theorem boxCalls_query (b b' : Bool) {q : ℕ} (after : ICO.BudgetQueryTree.Tree H O q H) :
    boxCalls b (ICO.BudgetQueryTree.Tree.query b' after) =
      (if b' = b then 1 else 0) + boxCalls b after :=
  rfl

@[simp] theorem boxCalls_node (b : Bool) {q : ℕ} {B C L : Type} [Fintype B] [Fintype C]
    [Fintype L] [DecidableEq B] [DecidableEq C] [DecidableEq L]
    (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → ICO.BudgetQueryTree.Tree H O q C) :
    boxCalls b (ICO.BudgetQueryTree.Tree.node I next) =
      Finset.univ.sup fun l => boxCalls b (next l) :=
  rfl

/-- On every path of a tree of budget `q` each box is called at most `q` times. -/
theorem boxCalls_le_budget (b : Bool) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (tree : ICO.BudgetQueryTree.Tree H O q B) : boxCalls b tree ≤ q := by
  induction tree with
  | stop _ => simp
  | query b' _ ih =>
    rw [boxCalls_query]
    split_ifs <;> omega
  | node _ _ ih =>
    rw [boxCalls_node]
    exact Finset.sup_le fun l _ => ih l

end BoxCalls

/-! ### Errors -/

/-- `½‖QC[A,B] - SW[A,B]‖_◇` for a circuit that receives the control and the target.  Mirror of
`Indefinite.simulationError`. -/
def simulationError {d q : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d))
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) : ℝ :=
  (tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
      (ICO.AllChannelDilation.oracleChannel (M := M) B hB)).diamondTraceDistance
    (fullSwitchChannel A B hA hB)

/-- The plus error `½‖QC₊[A,A] - SW₊[A,A]‖_◇` of a circuit that receives only the target: both
boxes are `A ⊗ id_M`, and the circuit is compared with the switch with control `|+⟩`
(`plusSwitchChannel A A`).  This is the quantity bounded in the frozen
`simulation_lower_bound_plus`, which states it inline. -/
def plusError {d q : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    {I : Type} [Fintype I] [DecidableEq I]
    (A : I → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) : ℝ :=
  (tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
      (ICO.AllChannelDilation.oracleChannel (M := M) A hA)).diamondTraceDistance
    (plusSwitchChannel A A hA hA)

/-! ### Theorem 5: three batches of parallel calls -/

/-- `A_{i_1} ⊗ ⋯ ⊗ A_{i_k}` on `k` registers.  Mirror of `Indefinite.piKraus`. -/
def piKraus {d k : ℕ} {I : Type} (A : I → CMatrix (Fin d)) (i : Fin k → I) :
    CMatrix (Fin k → Fin d) :=
  Matrix.of fun x y => ∏ s, A (i s) (x s) (y s)

@[simp] theorem piKraus_apply {d k : ℕ} {I : Type} (A : I → CMatrix (Fin d)) (i : Fin k → I)
    (x y : Fin k → Fin d) : piKraus A i x y = ∏ s, A (i s) (x s) (y s) :=
  rfl

/-- The product family is complete (for every `k`, including `k = 0`). -/
theorem piKraus_complete {d k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (A : I → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    ∑ i : Fin k → I, (piKraus A i)ᴴ * piKraus A i = 1 := by
  ext x y
  -- one register: `∑_a A_aᴴ A_a = 1`, entrywise
  have hs : ∀ s : Fin k, ∑ a : I, ∑ b : Fin d, star (A a b (x s)) * A a b (y s) =
      (1 : CMatrix (Fin d)) (x s) (y s) := fun s => by
    simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrFun (congrFun hA (x s)) (y s)
  have hone : ∏ s, (1 : CMatrix (Fin d)) (x s) (y s) = (1 : CMatrix (Fin k → Fin d)) x y := by
    by_cases hxy : x = y
    · subst hxy
      simp
    · obtain ⟨s, hs'⟩ := Function.ne_iff.mp hxy
      rw [Matrix.one_apply_ne hxy]
      exact Finset.prod_eq_zero (Finset.mem_univ s) (Matrix.one_apply_ne hs')
  calc (∑ i : Fin k → I, (piKraus A i)ᴴ * piKraus A i) x y
      = ∑ i : Fin k → I, ∑ z : Fin k → Fin d,
          ∏ s, star (A (i s) (z s) (x s)) * A (i s) (z s) (y s) := by
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, piKraus_apply,
          star_prod, Finset.prod_mul_distrib]
    _ = ∑ i : Fin k → I, ∏ s, ∑ b : Fin d, star (A (i s) b (x s)) * A (i s) b (y s) :=
        Finset.sum_congr rfl fun i _ => (Fintype.prod_sum fun (s : Fin k) (b : Fin d) =>
          star (A (i s) b (x s)) * A (i s) b (y s)).symm
    _ = ∏ s, ∑ a : I, ∑ b : Fin d, star (A a b (x s)) * A a b (y s) :=
        (Fintype.prod_sum fun (s : Fin k) (a : I) =>
          ∑ b : Fin d, star (A a b (x s)) * A a b (y s)).symm
    _ = ∏ s, (1 : CMatrix (Fin d)) (x s) (y s) := Finset.prod_congr rfl fun s _ => hs s
    _ = (1 : CMatrix (Fin k → Fin d)) x y := hone

theorem batchKraus_complete {d k : ℕ} {I W : Type} [Fintype I] [DecidableEq I] [Fintype W]
    [DecidableEq W] (A : I → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    ∑ i : Fin k → I, (piKraus A i ⊗ₖ (1 : CMatrix W))ᴴ * (piKraus A i ⊗ₖ (1 : CMatrix W)) = 1 :=
  ICO.EmbeddingChannels.tensor_complete (M := W) (fun i : Fin k → I => piKraus A i)
    (piKraus_complete A hA)

/-- `k` parallel calls to `A`, one on each of `k` registers, next to a workspace `W`.  Mirror of
`Indefinite.batch`. -/
def batch {d : ℕ} (k : ℕ) (W : Type) [Fintype W] [DecidableEq W] {I : Type} [Fintype I]
    [DecidableEq I] (A : I → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    Channel ((Fin k → Fin d) × W) ((Fin k → Fin d) × W) :=
  ICO.EmbeddingChannels.krausChannel (fun i : Fin k → I => piKraus A i ⊗ₖ (1 : CMatrix W))
    (batchKraus_complete A hA)

theorem batch_map {d : ℕ} (k : ℕ) (W : Type) [Fintype W] [DecidableEq W] {I : Type} [Fintype I]
    [DecidableEq I] (A : I → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    (batch k W A hA).map =
      MatrixMap.ofKraus fun i : Fin k → I => piKraus A i ⊗ₖ (1 : CMatrix W) :=
  rfl

/-- An ordinary circuit with the fixed schedule `A^{⊗m} → B^{⊗N} → A^{⊗m}`: known channels
before, between and after three batches of parallel calls.  Field-for-field mirror of
`Indefinite.ThreeBatch`. -/
structure ThreeBatchData (d m N : ℕ) where
  W₁ : Type
  W₂ : Type
  W₃ : Type
  [fintype₁ : Fintype W₁]
  [fintype₂ : Fintype W₂]
  [fintype₃ : Fintype W₃]
  [decEq₁ : DecidableEq W₁]
  [decEq₂ : DecidableEq W₂]
  [decEq₃ : DecidableEq W₃]
  enc : Channel (Fin 2 × Fin d) ((Fin m → Fin d) × W₁)
  mid₁ : Channel ((Fin m → Fin d) × W₁) ((Fin N → Fin d) × W₂)
  mid₂ : Channel ((Fin N → Fin d) × W₂) ((Fin m → Fin d) × W₃)
  dec : Channel ((Fin m → Fin d) × W₃) (Fin 2 × Fin d)

attribute [instance] ThreeBatchData.fintype₁ ThreeBatchData.fintype₂ ThreeBatchData.fintype₃
  ThreeBatchData.decEq₁ ThreeBatchData.decEq₂ ThreeBatchData.decEq₃

/-- `QC[A,B]` for a three-batch circuit.  Mirror of `Indefinite.ThreeBatch.channel`. -/
def threeBatchChannel {d m N : ℕ} (circ : ThreeBatchData d m N) {I J : Type} [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] (A : I → CMatrix (Fin d))
    (B : J → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    Channel (Fin 2 × Fin d) (Fin 2 × Fin d) :=
  circ.dec.comp ((batch m circ.W₃ A hA).comp (circ.mid₂.comp ((batch N circ.W₂ B hB).comp
    (circ.mid₁.comp ((batch m circ.W₁ A hA).comp circ.enc)))))

theorem threeBatchChannel_map {d m N : ℕ} (circ : ThreeBatchData d m N) {I J : Type} [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] (A : I → CMatrix (Fin d))
    (B : J → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (threeBatchChannel circ A B hA hB).map =
      circ.dec.map.comp ((batch m circ.W₃ A hA).map.comp (circ.mid₂.map.comp
        ((batch N circ.W₂ B hB).map.comp (circ.mid₁.map.comp
          ((batch m circ.W₁ A hA).map.comp circ.enc.map))))) :=
  rfl

end
end Indefinite.TC
