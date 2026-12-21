import ICO.BudgetQueryTree
import Indefinite.Calculus

/-!
# Kraus operators along the paths of an adaptive tree

Let `tree : Tree H O q B` be a finite adaptive circuit (`ICO.BudgetQueryTree`) and suppose both of
its oracles are the Kraus map of one family `Ko : Fin 2 → CMatrix H`.  Then the channel of the tree
is the Kraus map indexed by root-to-leaf *paths*.  A path records, in order, every instrument
outcome, the oracle Kraus index (`0` or `1`) used at every query, and finally the index of a Kraus
operator of the terminal channel.  A path through `query` contributes one environment bit; these
bits are the "environment bits kept in order" of Section 2 of the paper.

* `Tree.Path`, `Tree.pathOp` : the path type and the path Kraus operators;
* `Tree.channel_map_eq_ofKraus` : the expansion theorem;
* `Tree.pathDeriv` : the first-order variation of `pathOp` when the oracle family is varied in the
  direction `Kd` (sum over all queries along the path of replacing that query's Kraus operator);
* `Tree.hasMatDerivAt_pathOp` : `pathDeriv` is the actual derivative along a differentiable curve
  of oracle families.

The declarations about trees extend the namespace `ICO.BudgetQueryTree.Tree` so that dot notation
(`tree.pathOp Ko π`) is available; nothing in the October library is modified.
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite
noncomputable section
universe u

variable {O : Type u} [Fintype O] [DecidableEq O]

/-- A Kraus family for a channel, chosen once and for all (from its Choi matrix). -/
def channelKraus {B : Type u} [Fintype B] [DecidableEq B] (Φ : Channel B O) :
    B × O → Matrix O B ℂ :=
  Classical.choose (MatrixMap.exists_kraus_of_choi_psd Φ.map Φ.completelyPositive)

theorem channelKraus_spec {B : Type u} [Fintype B] [DecidableEq B] (Φ : Channel B O) :
    Φ.map = MatrixMap.ofKraus (channelKraus Φ) :=
  Classical.choose_spec (MatrixMap.exists_kraus_of_choi_psd Φ.map Φ.completelyPositive)

/-- The chosen Kraus family of a channel is complete (trace preservation). -/
theorem channelKraus_complete {B : Type u} [Fintype B] [DecidableEq B] (Φ : Channel B O) :
    ∑ k, (channelKraus Φ k)ᴴ * channelKraus Φ k = 1 := by
  have hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus (channelKraus Φ)) := by
    rw [← channelKraus_spec Φ]
    exact Φ.tracePreserving
  have h := MatrixMap.krausAdjoint_one_of_tracePreserving (channelKraus Φ) hTP
  rw [MatrixMap.krausAdjoint] at h
  simpa only [Matrix.mul_one] using h

end
end Indefinite

namespace ICO.BudgetQueryTree
noncomputable section
universe u

open Indefinite

variable {H O : Type u} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]

/-- Root-to-leaf paths of an adaptive tree: instrument outcomes, one oracle Kraus index per query
(in query order), and the index of a Kraus operator of the terminal channel. -/
def Tree.Path {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B] (tree : Tree H O q B) : Type u := by
  induction tree with
  | @stop q B _ _ after => exact B × O
  | query b after ih => exact ULift.{u} (Fin 2) × ih
  | @node q B C L _ _ _ _ _ _ I next ih => exact (l : L) × ih l

/-- Paths form a finite type. -/
instance Tree.instFintypePath {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B]
    (tree : Tree H O q B) : Fintype tree.Path := by
  induction tree with
  | @stop q B _ _ after => exact (inferInstance : Fintype (B × O))
  | query b after ih => exact (inferInstance : Fintype (ULift.{u} (Fin 2) × after.Path))
  | @node q B C L _ _ _ _ _ _ I next ih => exact (inferInstance : Fintype ((l : L) × (next l).Path))

/-- The Kraus operator of a path, when both oracles have Kraus family `Ko`. -/
def Tree.pathOp (Ko : Fin 2 → CMatrix H) {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B]
    (tree : Tree H O q B) : tree.Path → Matrix O B ℂ := by
  induction tree with
  | @stop q B _ _ after => exact fun k => channelKraus after k
  | query b after ih => exact fun p => ih p.2 * Ko p.1.down
  | @node q B C L _ _ _ _ _ _ I next ih => exact fun p => ih p.1 p.2 * I.op p.1

/-- First-order variation of `pathOp Ko` in the direction `Kd`: the sum, over the queries along
the path, of the path operator with that query's Kraus operator `Ko j` replaced by `Kd j`. -/
def Tree.pathDeriv (Ko Kd : Fin 2 → CMatrix H) {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B]
    (tree : Tree H O q B) : tree.Path → Matrix O B ℂ := by
  induction tree with
  | @stop q B _ _ after => exact fun _ => 0
  | query b after ih => exact fun p => ih p.2 * Ko p.1.down + after.pathOp Ko p.2 * Kd p.1.down
  | @node q B C L _ _ _ _ _ _ I next ih => exact fun p => ih p.1 p.2 * I.op p.1

/-! ### Unfolding lemmas (all definitional) -/

section unfold
variable {q : ℕ} {B C L : Type u} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype L] [DecidableEq L]

theorem Tree.pathOp_stop (Ko : Fin 2 → CMatrix H) (after : Channel B O) (k : B × O) :
    (Tree.stop after : Tree H O q B).pathOp Ko k = channelKraus after k := rfl

theorem Tree.pathOp_query (Ko : Fin 2 → CMatrix H) (b : Bool) (after : Tree H O q H)
    (j : ULift.{u} (Fin 2)) (π : after.Path) :
    (Tree.query b after).pathOp Ko (j, π) = after.pathOp Ko π * Ko j.down := rfl

theorem Tree.pathOp_node (Ko : Fin 2 → CMatrix H) (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (l : L) (π : (next l).Path) :
    (Tree.node I next).pathOp Ko (Sigma.mk l π) = (next l).pathOp Ko π * I.op l := rfl

theorem Tree.pathDeriv_stop (Ko Kd : Fin 2 → CMatrix H) (after : Channel B O) (k : B × O) :
    (Tree.stop after : Tree H O q B).pathDeriv Ko Kd k = 0 := rfl

theorem Tree.pathDeriv_query (Ko Kd : Fin 2 → CMatrix H) (b : Bool) (after : Tree H O q H)
    (j : ULift.{u} (Fin 2)) (π : after.Path) :
    (Tree.query b after).pathDeriv Ko Kd (j, π) =
      after.pathDeriv Ko Kd π * Ko j.down + after.pathOp Ko π * Kd j.down := rfl

theorem Tree.pathDeriv_node (Ko Kd : Fin 2 → CMatrix H)
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → Tree H O q C) (l : L)
    (π : (next l).Path) :
    (Tree.node I next).pathDeriv Ko Kd (Sigma.mk l π) = (next l).pathDeriv Ko Kd π * I.op l := rfl

theorem Tree.sum_path_stop {M : Type*} [AddCommMonoid M] (after : Channel B O)
    (f : (Tree.stop after : Tree H O q B).Path → M) : ∑ π, f π = ∑ k : B × O, f k := rfl

theorem Tree.sum_path_query {M : Type*} [AddCommMonoid M] (b : Bool) (after : Tree H O q H)
    (f : (Tree.query b after).Path → M) :
    ∑ π, f π = ∑ j : ULift.{u} (Fin 2), ∑ π : after.Path, f (j, π) := by
  change ∑ π : ULift.{u} (Fin 2) × after.Path, f π = _
  exact Fintype.sum_prod_type (α₁ := ULift.{u} (Fin 2)) (α₂ := after.Path) f

theorem Tree.sum_path_node {M : Type*} [AddCommMonoid M]
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → Tree H O q C)
    (f : (Tree.node I next).Path → M) :
    ∑ π, f π = ∑ l : L, ∑ π : (next l).Path, f (Sigma.mk l π) := by
  change ∑ π : (l : L) × (next l).Path, f π = _
  exact Fintype.sum_sigma (α := fun l => (next l).Path) f

end unfold

/-! ### Kraus-map bookkeeping (private helpers) -/

section helpers
variable {a b c : Type u} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c]

/-- Reindexing a Kraus family along an equivalence does not change its Kraus map. -/
private theorem pathKraus_ofKraus_equiv {κ ι : Type*} [Fintype κ] [Fintype ι] (e : κ ≃ ι)
    (K : ι → Matrix b a ℂ) :
    MatrixMap.ofKraus (fun k => K (e k)) = MatrixMap.ofKraus K := by
  apply LinearMap.ext
  intro X
  show ∑ k, K (e k) * X * (K (e k))ᴴ = ∑ i, K i * X * (K i)ᴴ
  exact Equiv.sum_comp e (fun i => K i * X * (K i)ᴴ)

/-- A finite sum of Kraus maps is the Kraus map of the sigma-indexed family. -/
private theorem pathKraus_sum_ofKraus {L : Type*} [Fintype L] {κ : L → Type*}
    [∀ l, Fintype (κ l)] (K : (l : L) → κ l → Matrix b a ℂ) :
    ∑ l, MatrixMap.ofKraus (K l) = MatrixMap.ofKraus (fun p : (l : L) × κ l => K p.1 p.2) := by
  apply LinearMap.ext
  intro X
  rw [LinearMap.sum_apply]
  show ∑ l, ∑ k, K l k * X * (K l k)ᴴ = ∑ p : (l : L) × κ l, K p.1 p.2 * X * (K p.1 p.2)ᴴ
  exact (Fintype.sum_sigma (α := κ) (fun p => K p.1 p.2 * X * (K p.1 p.2)ᴴ)).symm

/-- Composing a Kraus map after one branch of an instrument. -/
private theorem pathKraus_comp_branch {L : Type u} [Fintype L] [DecidableEq L] {κ : Type*}
    [Fintype κ] (K : κ → Matrix c b ℂ) (I : ICO.InstrumentCompression.Instrument a b L) (l : L) :
    (MatrixMap.ofKraus K).comp (ICO.InstrumentCompression.branchMap I l) =
      MatrixMap.ofKraus (fun k => K k * I.op l) := by
  apply LinearMap.ext
  intro X
  rw [LinearMap.comp_apply, ICO.InstrumentCompression.branchMap_apply]
  show ∑ k, K k * (I.op l * X * (I.op l)ᴴ) * (K k)ᴴ = ∑ k, K k * I.op l * X * (K k * I.op l)ᴴ
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end helpers

/-- **Expansion.**  If both oracle channels are the Kraus map of `Ko`, the channel of the tree is
the Kraus map of its path operators. -/
theorem Tree.channel_map_eq_ofKraus (Ko : Fin 2 → CMatrix H) {first second : Channel H H}
    (hf : first.map = MatrixMap.ofKraus Ko) (hs : second.map = MatrixMap.ofKraus Ko)
    {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B] (tree : Tree H O q B) :
    (tree.channel first second).map = MatrixMap.ofKraus (tree.pathOp Ko) := by
  induction tree with
  | stop after => exact channelKraus_spec after
  | query b after ih =>
    have hb : (if b then second else first).map = MatrixMap.ofKraus Ko := by
      cases b
      · simpa using hf
      · simpa using hs
    rw [Tree.query_map, ih, hb, MatrixMap.ofKraus_comp_ofKraus]
    exact pathKraus_ofKraus_equiv
      (Equiv.prodCongr Equiv.ulift.symm (Equiv.refl after.Path)) ((Tree.query b after).pathOp Ko)
  | node I next ih =>
    change (∑ l, ((next l).channel first second).map.comp
      (ICO.InstrumentCompression.branchMap I l)) = _
    calc (∑ l, ((next l).channel first second).map.comp
          (ICO.InstrumentCompression.branchMap I l))
        = ∑ l, MatrixMap.ofKraus (fun k : (next l).Path => (next l).pathOp Ko k * I.op l) := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [ih l]
          exact pathKraus_comp_branch _ I l
      _ = MatrixMap.ofKraus ((Tree.node I next).pathOp Ko) :=
          pathKraus_sum_ofKraus (κ := fun l => (next l).Path)
            (fun l k => (next l).pathOp Ko k * I.op l)

/-- The path operators form a complete Kraus family when `Ko` does. -/
theorem Tree.pathOp_complete (Ko : Fin 2 → CMatrix H) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1)
    {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B] (tree : Tree H O q B) :
    ∑ π, (tree.pathOp Ko π)ᴴ * tree.pathOp Ko π = 1 := by
  induction tree with
  | stop after => exact channelKraus_complete after
  | query b after ih =>
    rw [Tree.sum_path_query]
    calc ∑ j : ULift.{u} (Fin 2), ∑ π : after.Path,
          ((Tree.query b after).pathOp Ko (j, π))ᴴ * (Tree.query b after).pathOp Ko (j, π)
        = ∑ j : ULift.{u} (Fin 2), (Ko j.down)ᴴ *
            (∑ π : after.Path, (after.pathOp Ko π)ᴴ * after.pathOp Ko π) * Ko j.down := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl (fun π _ => ?_)
          rw [Tree.pathOp_query, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = ∑ j : ULift.{u} (Fin 2), (Ko j.down)ᴴ * Ko j.down := by
          rw [ih]
          simp only [Matrix.mul_one]
      _ = 1 := by
          rw [← hK]
          exact Equiv.sum_comp Equiv.ulift (fun j => (Ko j)ᴴ * Ko j)
  | node I next ih =>
    rw [Tree.sum_path_node]
    calc ∑ l, ∑ π : (next l).Path,
          ((Tree.node I next).pathOp Ko ⟨l, π⟩)ᴴ * (Tree.node I next).pathOp Ko ⟨l, π⟩
        = ∑ l, (I.op l)ᴴ *
            (∑ π : (next l).Path, ((next l).pathOp Ko π)ᴴ * (next l).pathOp Ko π) * I.op l := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl (fun π _ => ?_)
          rw [Tree.pathOp_node, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = ∑ l, (I.op l)ᴴ * I.op l := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [ih l, Matrix.mul_one]
      _ = 1 := I.complete

/-- `pathDeriv` is linear in the direction. -/
theorem Tree.pathDeriv_smul (Ko Kd : Fin 2 → CMatrix H) (c : ℂ)
    {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B] (tree : Tree H O q B) (π : tree.Path) :
    tree.pathDeriv Ko (fun j => c • Kd j) π = c • tree.pathDeriv Ko Kd π := by
  induction tree with
  | stop after => exact (smul_zero c).symm
  | query b after ih =>
    obtain ⟨j, π⟩ := π
    show after.pathDeriv Ko (fun j => c • Kd j) π * Ko j.down + after.pathOp Ko π * (c • Kd j.down)
      = c • (after.pathDeriv Ko Kd π * Ko j.down + after.pathOp Ko π * Kd j.down)
    rw [ih π, Matrix.smul_mul, Matrix.mul_smul, smul_add]
  | node I next ih =>
    obtain ⟨l, π⟩ := π
    show (next l).pathDeriv Ko (fun j => c • Kd j) π * I.op l
      = c • ((next l).pathDeriv Ko Kd π * I.op l)
    rw [ih l π, Matrix.smul_mul]

/-- `pathDeriv` is the derivative of the path operators along a differentiable curve of oracle
Kraus families. -/
theorem Tree.hasMatDerivAt_pathOp (Ko : ℝ → Fin 2 → CMatrix H) (Kd : Fin 2 → CMatrix H) (t : ℝ)
    (hK : ∀ j, HasMatDerivAt (fun s => Ko s j) (Kd j) t)
    {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B] (tree : Tree H O q B) (π : tree.Path) :
    HasMatDerivAt (fun s => tree.pathOp (Ko s) π) (tree.pathDeriv (Ko t) Kd π) t := by
  induction tree with
  | stop after => exact hasMatDerivAt_const (channelKraus after π) t
  | query b after ih =>
    obtain ⟨j, π⟩ := π
    exact (ih π).mul (hK j.down)
  | node I next ih =>
    obtain ⟨l, π⟩ := π
    have h := (ih l π).mul (hasMatDerivAt_const (I.op l) t)
    rw [Matrix.mul_zero, add_zero] at h
    exact h

end
end ICO.BudgetQueryTree
