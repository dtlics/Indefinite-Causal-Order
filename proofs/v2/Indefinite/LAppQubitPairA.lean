import Indefinite.QCGram
import Indefinite.TCBase

/-!
# Two boxes on an adaptive tree: path operators, cross operator, environment Gram form

Tier C module `LAppQubitPairA`, the first part of `LAppQubitPair` (consumers import
`Indefinite.LAppQubitPair`, which imports this file).

**Plan.** Tier C outline Part 5.10, row `LAppQubitPair` ("[S2] steps 1–3.  Bit-flip
families with `r_A`, `r_B`; time-ordered cross operator `T` (FL37); mixed coefficient
`≥ 1 − C·M_A·M_B·ε`"), resolution R25 (generalise the QC track to two Kraus families; the QC
files are not edited) and P51 (the cross operator must be time-ordered);
lower-bound appendix outline §5.5 (`LAppQubitPair`: `Tree.crossOp`, "tree recursion like
`Tree.tOp`") and the route of `[S2]` in Part 2, steps (2)–(3), with E7 (the degrees are taken in
`r_A`, `r_B` directly, since the boxes are affine in the Gram entries).

**Paper.** Appendix A (`sec:bitprecision`, proof of Proposition 8): "In the circuit, each
environment is untouched after its call, so we can insert its Gram matrix
`I + r(e^{iφ}W + e^{-iφ}W†)` at the end, with `W = |0⟩⟨1|`", and the quadratic coefficient
`2 Re⟨v₀|X_C T|v₀⟩`, `T = ∑_{s<t} W_s† W_t`.  Appendix F (`app:separate`): "use the qubit
channels of Appendix A with independent overlaps `r_A, r_B` and a common phase ... The mixed
derivative at zero picks out the `r_A r_B` coefficient, restricting `T` to pairs of different
boxes."

## Contents

The QC track (`QCGram`, `QCShift`) puts one Kraus pair in both boxes.  Here the two boxes carry
different pairs.  Box `A` is `query false` (the channel `first` of
`ICO.BudgetQueryTree.Tree.channel`), box `B` is `query true` (the channel `second`), as in
`TC.boxCalls` and `TC.simulationError`.
* `pathOp2 KA KB tree`, `pv2`: path operators and path vectors with the pair `KA` at the calls of
  box `A` and `KB` at those of box `B`.  `channel_map_eq_ofKraus2`: the circuit is the Kraus map
  of its path operators.  `pathOp2_self`, `pv2_self`: equal pairs give the QC `Tree.pathOp`,
  `Tree.pv`.  `pinner_stop`, `pinner_query`, `pinner_node`: the path inner product splits at the
  root.
* `lowerOpB c`, `raiseOpB c`: `∑_{t ∈ box c} W_t` and its adjoint `∑_{t ∈ box c} W_t†`.
  `crossOp`, `crossAdj`: the time-ordered cross operator `T = ∑_{s<t, box s ≠ box t} W_s† W_t`
  (FL37, the earlier position `s` is nearer the root) and `T† = ∑_{s<t, box s ≠ box t} W_t† W_s`.
  Same recursions as `Tree.lowerOp`, `Tree.raiseOp`, `Tree.tOp`, `Tree.tAdj`, with the box
  restriction.
* `gramForm2 αA βA αB βB`: the form of the environment Gram matrices `[[1, αA], [βA, 1]]` at the
  calls of box `A` and `[[1, αB], [βB, 1]]` at those of box `B`.  `gram_identity2`: inserting the
  Gram matrices (two-box `Tree.gram_identity`).
* `pcoef u v tree a b`: the coefficient of `x^a y^b` in `gramForm2 (x u) (x v) (y u) (y v)`
  (`u` is the phase of an `α` insertion, `v` that of a `β` insertion).  `gramForm2_expand`: the
  degree is `≤ M_A` in `x` and `≤ M_B` in `y` when every path calls box `A` at most `M_A` times
  and box `B` at most `M_B` times (`TC.boxCalls`).  `pcoef_zero_zero`, `pcoef_one_zero`,
  `pcoef_zero_one`, `pcoef_one_one`; `pcoef_two_phase`: with the two phases `(u, v) = (1, 1)` and
  `(i, -i)` the `xy` coefficients add up to `2 (⟨f, T g⟩ + ⟨T f, g⟩)`.

The paper averages over all phases `φ`.  For the `r_A r_B` coefficient two phases suffice: its
terms `α_A α_B` and `β_A β_B` change sign between `u = 1` and `u = i`, and the terms `α_A β_B`,
`β_A α_B` do not.  So no roots of unity are needed here.
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT ICO.BudgetQueryTree

namespace Indefinite.LApp
noncomputable section

variable {H O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]

/-! ### Path operators with two Kraus pairs -/

/-- The Kraus operator of a path when box `A` (`query false`, the channel `first`) has Kraus
pair `KA` and box `B` (`query true`, the channel `second`) has Kraus pair `KB`. -/
def pathOp2 (KA KB : Fin 2 → CMatrix H) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (tree : Tree H O q B) : tree.Path → Matrix O B ℂ := by
  induction tree with
  | @stop q B _ _ after => exact fun k => channelKraus after k
  | query b after ih => exact fun p => ih p.2 * (if b then KB else KA) p.1.down
  | @node q B C L _ _ _ _ _ _ I next ih => exact fun p => ih p.1 p.2 * I.op p.1

/-- The path vectors `π ↦ pathOp2 KA KB tree π ψ` of an input `ψ`. -/
def pv2 (KA KB : Fin 2 → CMatrix H) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (tree : Tree H O q B) (ψ : B → ℂ) : tree.Path → O → ℂ :=
  fun π => pathOp2 KA KB tree π *ᵥ ψ

section unfold
variable {q : ℕ} {B C L : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype L] [DecidableEq L]

theorem pathOp2_stop (KA KB : Fin 2 → CMatrix H) (after : Channel B O) (k : B × O) :
    pathOp2 KA KB (Tree.stop after : Tree H O q B) k = channelKraus after k := rfl

theorem pathOp2_query (KA KB : Fin 2 → CMatrix H) (b : Bool) (after : Tree H O q H)
    (j : ULift.{0} (Fin 2)) (π : after.Path) :
    pathOp2 KA KB (Tree.query b after) (j, π) =
      pathOp2 KA KB after π * (if b then KB else KA) j.down := rfl

theorem pathOp2_node (KA KB : Fin 2 → CMatrix H)
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → Tree H O q C) (l : L)
    (π : (next l).Path) :
    pathOp2 KA KB (ICO.BudgetQueryTree.Tree.node I next) (Sigma.mk l π) =
      pathOp2 KA KB (next l) π * I.op l := rfl

/-- The path inner product of a `stop` tree. -/
theorem pinner_stop {W : Type} [Fintype W] (after : Channel B O)
    (f g : (Tree.stop after : Tree H O q B).Path → W → ℂ) :
    pinner f g = ∑ k : B × O, star (f k) ⬝ᵥ g k := rfl

/-- The path inner product of a `query` splits by the first oracle bit. -/
theorem pinner_query {W : Type} [Fintype W] (b : Bool) (after : Tree H O q H)
    (f g : (Tree.query b after).Path → W → ℂ) :
    pinner f g = ∑ j : ULift.{0} (Fin 2),
      pinner (fun π : after.Path => f (j, π)) (fun π : after.Path => g (j, π)) := by
  unfold pinner
  exact Tree.sum_path_query b after (fun π => star (f π) ⬝ᵥ g π)

/-- The path inner product of a `node` splits by the instrument outcome. -/
theorem pinner_node {W : Type} [Fintype W] (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (f g : (ICO.BudgetQueryTree.Tree.node I next).Path → W → ℂ) :
    pinner f g = ∑ l : L,
      pinner (fun π : (next l).Path => f (Sigma.mk l π))
        (fun π : (next l).Path => g (Sigma.mk l π)) := by
  unfold pinner
  exact Tree.sum_path_node I next (fun π => star (f π) ⬝ᵥ g π)

end unfold

/-- With the same Kraus pair in both boxes, `pathOp2` is the QC path operator. -/
theorem pathOp2_self (K : Fin 2 → CMatrix H) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (tree : Tree H O q B) : pathOp2 K K tree = tree.pathOp K := by
  induction tree with
  | stop after => rfl
  | query b after ih =>
    funext p
    obtain ⟨j, π⟩ := p
    show pathOp2 K K after π * (if b then K else K) j.down = after.pathOp K π * K j.down
    rw [ih, ite_self]
  | node I next ih =>
    funext p
    obtain ⟨l, π⟩ := p
    show pathOp2 K K (next l) π * I.op l = (next l).pathOp K π * I.op l
    rw [ih l]

/-- With the same Kraus pair in both boxes, `pv2` is the QC path vector. -/
theorem pv2_self (K : Fin 2 → CMatrix H) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (tree : Tree H O q B) (ψ : B → ℂ) : pv2 K K tree ψ = tree.pv K ψ := by
  show (fun π => pathOp2 K K tree π *ᵥ ψ) = fun π => tree.pathOp K π *ᵥ ψ
  rw [pathOp2_self]

/-! ### Helpers (namespace `LAppQubitPairAux`, also used by `LAppQubitPair`) -/

namespace LAppQubitPairAux

theorem sum_ulift_two {M : Type*} [AddCommMonoid M] (F : ULift.{0} (Fin 2) → M) :
    ∑ j, F j = F (ULift.up 0) + F (ULift.up 1) :=
  (Equiv.sum_comp Equiv.ulift.symm F).symm.trans (Fin.sum_univ_two _)

theorem fin_one_ne_zero : ¬ ((1 : Fin 2) = 0) := by decide

theorem fin_zero_ne_one : ¬ ((0 : Fin 2) = 1) := by decide

theorem bool_false_ne_true : false ≠ true := by decide

theorem bool_true_ne_false : true ≠ false := by decide

theorem pinner_zero_right' {P X : Type*} [Fintype P] [Fintype X] (f : P → X → ℂ) :
    pinner f (fun _ => (0 : X → ℂ)) = 0 := by
  simp only [pinner, dotProduct_zero, Finset.sum_const_zero]

theorem pinner_zero_left' {P X : Type*} [Fintype P] [Fintype X] (g : P → X → ℂ) :
    pinner (fun _ => (0 : X → ℂ)) g = 0 := by
  simp only [pinner, star_zero, zero_dotProduct, Finset.sum_const_zero]

/-- The path inner product of a `query`, split into the two values of the first oracle bit. -/
theorem pinner_query2 {q : ℕ} {X : Type*} [Fintype X] (b : Bool) (after : Tree H O q H)
    (f g : (Tree.query b after).Path → X → ℂ) :
    pinner f g =
      pinner (fun π : after.Path => f (ULift.up 0, π))
          (fun π : after.Path => g (ULift.up 0, π)) +
        pinner (fun π : after.Path => f (ULift.up 1, π))
          (fun π : after.Path => g (ULift.up 1, π)) := by
  show ∑ π, star (f π) ⬝ᵥ g π = _
  exact (Tree.sum_path_query b after _).trans (sum_ulift_two _)

/-- Reindexing a Kraus family along an equivalence does not change its Kraus map. -/
theorem ofKraus_equiv_aux {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {κ ι : Type*} [Fintype κ] [Fintype ι] (e : κ ≃ ι) (K : ι → Matrix b a ℂ) :
    MatrixMap.ofKraus (fun k => K (e k)) = MatrixMap.ofKraus K := by
  apply LinearMap.ext
  intro X
  show ∑ k, K (e k) * X * (K (e k))ᴴ = ∑ i, K i * X * (K i)ᴴ
  exact Equiv.sum_comp e (fun i => K i * X * (K i)ᴴ)

/-- A finite sum of Kraus maps is the Kraus map of the sigma-indexed family. -/
theorem sum_ofKraus_aux {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {L : Type*} [Fintype L] {κ : L → Type*} [∀ l, Fintype (κ l)]
    (K : (l : L) → κ l → Matrix b a ℂ) :
    ∑ l, MatrixMap.ofKraus (K l) = MatrixMap.ofKraus (fun p : (l : L) × κ l => K p.1 p.2) := by
  apply LinearMap.ext
  intro X
  rw [LinearMap.sum_apply]
  show ∑ l, ∑ k, K l k * X * (K l k)ᴴ = ∑ p : (l : L) × κ l, K p.1 p.2 * X * (K p.1 p.2)ᴴ
  exact (Fintype.sum_sigma (α := κ) (fun p => K p.1 p.2 * X * (K p.1 p.2)ᴴ)).symm

/-- Composing a Kraus map after one branch of an instrument. -/
theorem comp_branch_aux {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] {L : Type} [Fintype L] [DecidableEq L] {κ : Type*} [Fintype κ]
    (K : κ → Matrix c b ℂ) (I : ICO.InstrumentCompression.Instrument a b L) (l : L) :
    (MatrixMap.ofKraus K).comp (ICO.InstrumentCompression.branchMap I l) =
      MatrixMap.ofKraus (fun k => K k * I.op l) := by
  apply LinearMap.ext
  intro X
  rw [LinearMap.comp_apply, ICO.InstrumentCompression.branchMap_apply]
  show ∑ k, K k * (I.op l * X * (I.op l)ᴴ) * (K k)ᴴ = ∑ k, K k * I.op l * X * (K k * I.op l)ᴴ
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end LAppQubitPairAux

/-- **Expansion with two boxes.**  If the channel of box `A` is the Kraus map of `KA` and the
channel of box `B` that of `KB`, the channel of the tree is the Kraus map of its path operators
`pathOp2 KA KB`.  (Two-box `Tree.channel_map_eq_ofKraus`; same proof, with the Kraus pair of a
`query b` chosen by `b`.) -/
theorem channel_map_eq_ofKraus2 (KA KB : Fin 2 → CMatrix H) {first second : Channel H H}
    (hf : first.map = MatrixMap.ofKraus KA) (hs : second.map = MatrixMap.ofKraus KB)
    {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (tree : Tree H O q B) :
    (tree.channel first second).map = MatrixMap.ofKraus (pathOp2 KA KB tree) := by
  induction tree with
  | stop after => exact channelKraus_spec after
  | query b after ih =>
    have hb : (if b then second else first).map = MatrixMap.ofKraus (if b then KB else KA) := by
      cases b
      · simpa using hf
      · simpa using hs
    rw [Tree.query_map, ih, hb, MatrixMap.ofKraus_comp_ofKraus]
    exact LAppQubitPairAux.ofKraus_equiv_aux
      (Equiv.prodCongr Equiv.ulift.symm (Equiv.refl after.Path))
      (pathOp2 KA KB (Tree.query b after))
  | node I next ih =>
    change (∑ l, ((next l).channel first second).map.comp
      (ICO.InstrumentCompression.branchMap I l)) = _
    calc (∑ l, ((next l).channel first second).map.comp
          (ICO.InstrumentCompression.branchMap I l))
        = ∑ l, MatrixMap.ofKraus (fun k : (next l).Path => pathOp2 KA KB (next l) k * I.op l) := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [ih l]
          exact LAppQubitPairAux.comp_branch_aux _ I l
      _ = MatrixMap.ofKraus (pathOp2 KA KB (ICO.BudgetQueryTree.Tree.node I next)) :=
          LAppQubitPairAux.sum_ofKraus_aux (κ := fun l => (next l).Path)
            (fun l k => pathOp2 KA KB (next l) k * I.op l)

/-! ### Lowering, raising and the time-ordered cross operator -/

section shift
variable {W : Type}

/-- `∑_{t ∈ box c} W_t` (`W = |0⟩⟨1|`), lowering at the calls of box `c` (`false` = `A`,
`true` = `B`): `(lowerOpB c f) π = ∑_{t : box t = c, π_t = 0} f (π with bit t set to 1)`. -/
def lowerOpB (c : Bool) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (tree : Tree H O q B) :
    (tree.Path → W → ℂ) → (tree.Path → W → ℂ) := by
  induction tree with
  | @stop q B _ _ after => exact fun _ _ => 0
  | query b after ih =>
      exact fun f p => ih (fun π => f (p.1, π)) p.2 +
        (if b = c ∧ p.1.down = 0 then f (ULift.up 1, p.2) else 0)
  | @node q B C L _ _ _ _ _ _ I next ih =>
      exact fun f p => ih p.1 (fun π => f (Sigma.mk p.1 π)) p.2

/-- `∑_{t ∈ box c} W_t†`: `(raiseOpB c f) π = ∑_{t : box t = c, π_t = 1} f (π with bit t set
to 0)`. -/
def raiseOpB (c : Bool) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (tree : Tree H O q B) :
    (tree.Path → W → ℂ) → (tree.Path → W → ℂ) := by
  induction tree with
  | @stop q B _ _ after => exact fun _ _ => 0
  | query b after ih =>
      exact fun f p => ih (fun π => f (p.1, π)) p.2 +
        (if b = c ∧ p.1.down = 1 then f (ULift.up 0, p.2) else 0)
  | @node q B C L _ _ _ _ _ _ I next ih =>
      exact fun f p => ih p.1 (fun π => f (Sigma.mk p.1 π)) p.2

/-- **The time-ordered cross operator** (FL37) `T = ∑_{s<t, box s ≠ box t} W_s† W_t`: the earlier
position `s` is nearer the root.  At a call `s` of box `b`, `W_s†` is followed by the lowering
`∑_{t > s, box t = !b} W_t` of the subtree. -/
def crossOp {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (tree : Tree H O q B) :
    (tree.Path → W → ℂ) → (tree.Path → W → ℂ) := by
  induction tree with
  | @stop q B _ _ after => exact fun _ _ => 0
  | query b after ih =>
      exact fun f p => ih (fun π => f (p.1, π)) p.2 +
        (if p.1.down = 1 then lowerOpB (!b) after (fun π => f (ULift.up 0, π)) p.2 else 0)
  | @node q B C L _ _ _ _ _ _ I next ih =>
      exact fun f p => ih p.1 (fun π => f (Sigma.mk p.1 π)) p.2

/-- The adjoint `T† = ∑_{s<t, box s ≠ box t} W_t† W_s` of the cross operator. -/
def crossAdj {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (tree : Tree H O q B) :
    (tree.Path → W → ℂ) → (tree.Path → W → ℂ) := by
  induction tree with
  | @stop q B _ _ after => exact fun _ _ => 0
  | query b after ih =>
      exact fun f p => ih (fun π => f (p.1, π)) p.2 +
        (if p.1.down = 0 then raiseOpB (!b) after (fun π => f (ULift.up 1, π)) p.2 else 0)
  | @node q B C L _ _ _ _ _ _ I next ih =>
      exact fun f p => ih p.1 (fun π => f (Sigma.mk p.1 π)) p.2

section unfold
variable {q : ℕ} {B C L : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype L] [DecidableEq L]

theorem lowerOpB_stop (c : Bool) (after : Channel B O)
    (f : (Tree.stop after : Tree H O q B).Path → W → ℂ) (k : B × O) :
    lowerOpB c (Tree.stop after : Tree H O q B) f k = 0 := rfl

theorem lowerOpB_query (c b : Bool) (after : Tree H O q H)
    (f : (Tree.query b after).Path → W → ℂ) (j : ULift.{0} (Fin 2)) (π : after.Path) :
    lowerOpB c (Tree.query b after) f (j, π) =
      lowerOpB c after (fun π' => f (j, π')) π +
        (if b = c ∧ j.down = 0 then f (ULift.up 1, π) else 0) := rfl

theorem lowerOpB_node (c : Bool) (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (f : (ICO.BudgetQueryTree.Tree.node I next).Path → W → ℂ) (l : L)
    (π : (next l).Path) :
    lowerOpB c (ICO.BudgetQueryTree.Tree.node I next) f (Sigma.mk l π) =
      lowerOpB c (next l) (fun π' => f (Sigma.mk l π')) π := rfl

theorem raiseOpB_stop (c : Bool) (after : Channel B O)
    (f : (Tree.stop after : Tree H O q B).Path → W → ℂ) (k : B × O) :
    raiseOpB c (Tree.stop after : Tree H O q B) f k = 0 := rfl

theorem raiseOpB_query (c b : Bool) (after : Tree H O q H)
    (f : (Tree.query b after).Path → W → ℂ) (j : ULift.{0} (Fin 2)) (π : after.Path) :
    raiseOpB c (Tree.query b after) f (j, π) =
      raiseOpB c after (fun π' => f (j, π')) π +
        (if b = c ∧ j.down = 1 then f (ULift.up 0, π) else 0) := rfl

theorem raiseOpB_node (c : Bool) (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (f : (ICO.BudgetQueryTree.Tree.node I next).Path → W → ℂ) (l : L)
    (π : (next l).Path) :
    raiseOpB c (ICO.BudgetQueryTree.Tree.node I next) f (Sigma.mk l π) =
      raiseOpB c (next l) (fun π' => f (Sigma.mk l π')) π := rfl

theorem crossOp_stop (after : Channel B O)
    (f : (Tree.stop after : Tree H O q B).Path → W → ℂ) (k : B × O) :
    crossOp (Tree.stop after : Tree H O q B) f k = 0 := rfl

theorem crossOp_query (b : Bool) (after : Tree H O q H)
    (f : (Tree.query b after).Path → W → ℂ) (j : ULift.{0} (Fin 2)) (π : after.Path) :
    crossOp (Tree.query b after) f (j, π) =
      crossOp after (fun π' => f (j, π')) π +
        (if j.down = 1 then lowerOpB (!b) after (fun π' => f (ULift.up 0, π')) π else 0) := rfl

theorem crossOp_node (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (f : (ICO.BudgetQueryTree.Tree.node I next).Path → W → ℂ) (l : L)
    (π : (next l).Path) :
    crossOp (ICO.BudgetQueryTree.Tree.node I next) f (Sigma.mk l π) =
      crossOp (next l) (fun π' => f (Sigma.mk l π')) π := rfl

theorem crossAdj_stop (after : Channel B O)
    (f : (Tree.stop after : Tree H O q B).Path → W → ℂ) (k : B × O) :
    crossAdj (Tree.stop after : Tree H O q B) f k = 0 := rfl

theorem crossAdj_query (b : Bool) (after : Tree H O q H)
    (f : (Tree.query b after).Path → W → ℂ) (j : ULift.{0} (Fin 2)) (π : after.Path) :
    crossAdj (Tree.query b after) f (j, π) =
      crossAdj after (fun π' => f (j, π')) π +
        (if j.down = 0 then raiseOpB (!b) after (fun π' => f (ULift.up 1, π')) π else 0) := rfl

theorem crossAdj_node (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (f : (ICO.BudgetQueryTree.Tree.node I next).Path → W → ℂ) (l : L)
    (π : (next l).Path) :
    crossAdj (ICO.BudgetQueryTree.Tree.node I next) f (Sigma.mk l π) =
      crossAdj (next l) (fun π' => f (Sigma.mk l π')) π := rfl

end unfold

/-! Slices of the shift operators at the first oracle bit or instrument outcome. -/

namespace LAppQubitPairAux

theorem lowerOpB_up0_eq {q : ℕ} {c b : Bool} (h : b = c) (after : Tree H O q H)
    (g : (Tree.query b after).Path → W → ℂ) :
    (fun π : after.Path => lowerOpB c (Tree.query b after) g (ULift.up 0, π)) =
      lowerOpB c after (fun π : after.Path => g (ULift.up 0, π)) +
        (fun π : after.Path => g (ULift.up 1, π)) := by
  funext π
  show lowerOpB c after (fun π' : after.Path => g (ULift.up 0, π')) π +
      (if b = c ∧ (0 : Fin 2) = 0 then g (ULift.up 1, π) else 0) =
    lowerOpB c after (fun π' : after.Path => g (ULift.up 0, π')) π + g (ULift.up 1, π)
  rw [if_pos (show b = c ∧ (0 : Fin 2) = 0 from ⟨h, rfl⟩)]

theorem lowerOpB_up0_ne {q : ℕ} {c b : Bool} (h : b ≠ c) (after : Tree H O q H)
    (g : (Tree.query b after).Path → W → ℂ) :
    (fun π : after.Path => lowerOpB c (Tree.query b after) g (ULift.up 0, π)) =
      lowerOpB c after (fun π : after.Path => g (ULift.up 0, π)) := by
  funext π
  show lowerOpB c after (fun π' : after.Path => g (ULift.up 0, π')) π +
      (if b = c ∧ (0 : Fin 2) = 0 then g (ULift.up 1, π) else 0) =
    lowerOpB c after (fun π' : after.Path => g (ULift.up 0, π')) π
  rw [if_neg (show ¬ (b = c ∧ (0 : Fin 2) = 0) from fun h' => h h'.1), add_zero]

theorem lowerOpB_up1 {q : ℕ} (c b : Bool) (after : Tree H O q H)
    (g : (Tree.query b after).Path → W → ℂ) :
    (fun π : after.Path => lowerOpB c (Tree.query b after) g (ULift.up 1, π)) =
      lowerOpB c after (fun π : after.Path => g (ULift.up 1, π)) := by
  funext π
  show lowerOpB c after (fun π' : after.Path => g (ULift.up 1, π')) π +
      (if b = c ∧ (1 : Fin 2) = 0 then g (ULift.up 1, π) else 0) =
    lowerOpB c after (fun π' : after.Path => g (ULift.up 1, π')) π
  rw [if_neg (show ¬ (b = c ∧ (1 : Fin 2) = 0) from fun h' => fin_one_ne_zero h'.2), add_zero]

theorem raiseOpB_up0 {q : ℕ} (c b : Bool) (after : Tree H O q H)
    (f : (Tree.query b after).Path → W → ℂ) :
    (fun π : after.Path => raiseOpB c (Tree.query b after) f (ULift.up 0, π)) =
      raiseOpB c after (fun π : after.Path => f (ULift.up 0, π)) := by
  funext π
  show raiseOpB c after (fun π' : after.Path => f (ULift.up 0, π')) π +
      (if b = c ∧ (0 : Fin 2) = 1 then f (ULift.up 0, π) else 0) =
    raiseOpB c after (fun π' : after.Path => f (ULift.up 0, π')) π
  rw [if_neg (show ¬ (b = c ∧ (0 : Fin 2) = 1) from fun h' => fin_zero_ne_one h'.2), add_zero]

theorem raiseOpB_up1_eq {q : ℕ} {c b : Bool} (h : b = c) (after : Tree H O q H)
    (f : (Tree.query b after).Path → W → ℂ) :
    (fun π : after.Path => raiseOpB c (Tree.query b after) f (ULift.up 1, π)) =
      raiseOpB c after (fun π : after.Path => f (ULift.up 1, π)) +
        (fun π : after.Path => f (ULift.up 0, π)) := by
  funext π
  show raiseOpB c after (fun π' : after.Path => f (ULift.up 1, π')) π +
      (if b = c ∧ (1 : Fin 2) = 1 then f (ULift.up 0, π) else 0) =
    raiseOpB c after (fun π' : after.Path => f (ULift.up 1, π')) π + f (ULift.up 0, π)
  rw [if_pos (show b = c ∧ (1 : Fin 2) = 1 from ⟨h, rfl⟩)]

theorem raiseOpB_up1_ne {q : ℕ} {c b : Bool} (h : b ≠ c) (after : Tree H O q H)
    (f : (Tree.query b after).Path → W → ℂ) :
    (fun π : after.Path => raiseOpB c (Tree.query b after) f (ULift.up 1, π)) =
      raiseOpB c after (fun π : after.Path => f (ULift.up 1, π)) := by
  funext π
  show raiseOpB c after (fun π' : after.Path => f (ULift.up 1, π')) π +
      (if b = c ∧ (1 : Fin 2) = 1 then f (ULift.up 0, π) else 0) =
    raiseOpB c after (fun π' : after.Path => f (ULift.up 1, π')) π
  rw [if_neg (show ¬ (b = c ∧ (1 : Fin 2) = 1) from fun h' => h h'.1), add_zero]

theorem crossOp_up0 {q : ℕ} (b : Bool) (after : Tree H O q H)
    (g : (Tree.query b after).Path → W → ℂ) :
    (fun π : after.Path => crossOp (Tree.query b after) g (ULift.up 0, π)) =
      crossOp after (fun π : after.Path => g (ULift.up 0, π)) := by
  funext π
  show crossOp after (fun π' : after.Path => g (ULift.up 0, π')) π +
      (if (0 : Fin 2) = 1 then lowerOpB (!b) after (fun π' : after.Path => g (ULift.up 0, π')) π
        else 0) =
    crossOp after (fun π' : after.Path => g (ULift.up 0, π')) π
  rw [if_neg fin_zero_ne_one, add_zero]

theorem crossOp_up1 {q : ℕ} {b c : Bool} (h : (!b) = c) (after : Tree H O q H)
    (g : (Tree.query b after).Path → W → ℂ) :
    (fun π : after.Path => crossOp (Tree.query b after) g (ULift.up 1, π)) =
      crossOp after (fun π : after.Path => g (ULift.up 1, π)) +
        lowerOpB c after (fun π : after.Path => g (ULift.up 0, π)) := by
  subst h
  funext π
  show crossOp after (fun π' : after.Path => g (ULift.up 1, π')) π +
      (if (1 : Fin 2) = 1 then lowerOpB (!b) after (fun π' : after.Path => g (ULift.up 0, π')) π
        else 0) =
    crossOp after (fun π' : after.Path => g (ULift.up 1, π')) π +
      lowerOpB (!b) after (fun π' : after.Path => g (ULift.up 0, π')) π
  rw [if_pos (rfl : (1 : Fin 2) = 1)]

theorem crossAdj_up0 {q : ℕ} {b c : Bool} (h : (!b) = c) (after : Tree H O q H)
    (f : (Tree.query b after).Path → W → ℂ) :
    (fun π : after.Path => crossAdj (Tree.query b after) f (ULift.up 0, π)) =
      crossAdj after (fun π : after.Path => f (ULift.up 0, π)) +
        raiseOpB c after (fun π : after.Path => f (ULift.up 1, π)) := by
  subst h
  funext π
  show crossAdj after (fun π' : after.Path => f (ULift.up 0, π')) π +
      (if (0 : Fin 2) = 0 then raiseOpB (!b) after (fun π' : after.Path => f (ULift.up 1, π')) π
        else 0) =
    crossAdj after (fun π' : after.Path => f (ULift.up 0, π')) π +
      raiseOpB (!b) after (fun π' : after.Path => f (ULift.up 1, π')) π
  rw [if_pos (rfl : (0 : Fin 2) = 0)]

theorem crossAdj_up1 {q : ℕ} (b : Bool) (after : Tree H O q H)
    (f : (Tree.query b after).Path → W → ℂ) :
    (fun π : after.Path => crossAdj (Tree.query b after) f (ULift.up 1, π)) =
      crossAdj after (fun π : after.Path => f (ULift.up 1, π)) := by
  funext π
  show crossAdj after (fun π' : after.Path => f (ULift.up 1, π')) π +
      (if (1 : Fin 2) = 0 then raiseOpB (!b) after (fun π' : after.Path => f (ULift.up 1, π')) π
        else 0) =
    crossAdj after (fun π' : after.Path => f (ULift.up 1, π')) π
  rw [if_neg fin_one_ne_zero, add_zero]

section node
variable {q : ℕ} {B C L : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype L] [DecidableEq L]

theorem lowerOpB_node_slice (c : Bool) (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (g : (ICO.BudgetQueryTree.Tree.node I next).Path → W → ℂ) (l : L) :
    (fun π : (next l).Path =>
        lowerOpB c (ICO.BudgetQueryTree.Tree.node I next) g (Sigma.mk l π)) =
      lowerOpB c (next l) (fun π : (next l).Path => g (Sigma.mk l π)) :=
  funext fun π => lowerOpB_node c I next g l π

theorem raiseOpB_node_slice (c : Bool) (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (g : (ICO.BudgetQueryTree.Tree.node I next).Path → W → ℂ) (l : L) :
    (fun π : (next l).Path =>
        raiseOpB c (ICO.BudgetQueryTree.Tree.node I next) g (Sigma.mk l π)) =
      raiseOpB c (next l) (fun π : (next l).Path => g (Sigma.mk l π)) :=
  funext fun π => raiseOpB_node c I next g l π

theorem crossOp_node_slice (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (g : (ICO.BudgetQueryTree.Tree.node I next).Path → W → ℂ) (l : L) :
    (fun π : (next l).Path => crossOp (ICO.BudgetQueryTree.Tree.node I next) g (Sigma.mk l π)) =
      crossOp (next l) (fun π : (next l).Path => g (Sigma.mk l π)) :=
  funext fun π => crossOp_node I next g l π

theorem crossAdj_node_slice (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (g : (ICO.BudgetQueryTree.Tree.node I next).Path → W → ℂ) (l : L) :
    (fun π : (next l).Path => crossAdj (ICO.BudgetQueryTree.Tree.node I next) g (Sigma.mk l π)) =
      crossAdj (next l) (fun π : (next l).Path => g (Sigma.mk l π)) :=
  funext fun π => crossAdj_node I next g l π

end node

end LAppQubitPairAux

end shift

/-! ### The environment Gram form of two boxes and its coefficients -/

section gram
variable {W : Type} [Fintype W]

/-- The form of the environment Gram matrices `[[1, αA], [βA, 1]]` on the oracle bits of box `A`
and `[[1, αB], [βB, 1]]` on those of box `B`: `∑_{π ~ π'} ∏_t G_{π_t π'_t} ⟨f π, g π'⟩` over pairs
of paths with the same classical record.  An `α` insertion pairs bit `0` of `f` with bit `1`
of `g`, a `β` insertion bit `1` of `f` with bit `0` of `g`. -/
def gramForm2 (αA βA αB βB : ℂ) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (tree : Tree H O q B) : (tree.Path → W → ℂ) → (tree.Path → W → ℂ) → ℂ := by
  induction tree with
  | @stop q B _ _ after => exact fun f g => ∑ k : B × O, star (f k) ⬝ᵥ g k
  | query b after ih =>
      exact fun f g =>
        (∑ j : ULift.{0} (Fin 2), ih (fun π => f (j, π)) (fun π => g (j, π))) +
          (if b then αB else αA) *
            ih (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 1, π)) +
          (if b then βB else βA) *
            ih (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 0, π))
  | @node q B C L _ _ _ _ _ _ I next ih =>
      exact fun f g => ∑ l : L, ih l (fun π => f (Sigma.mk l π)) (fun π => g (Sigma.mk l π))

/-- The coefficient of `x^a y^b` in `gramForm2 (x u) (x v) (y u) (y v)`: `a` insertions at calls of
box `A` and `b` at calls of box `B`, each `α` insertion weighted by `u` and each `β` insertion
by `v`. -/
def pcoef (u v : ℂ) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (tree : Tree H O q B) :
    ℕ → ℕ → (tree.Path → W → ℂ) → (tree.Path → W → ℂ) → ℂ := by
  induction tree with
  | @stop q B _ _ after =>
      exact fun a b f g => if a = 0 ∧ b = 0 then ∑ k : B × O, star (f k) ⬝ᵥ g k else 0
  | query s after ih =>
      exact fun a b f g =>
        (∑ j : ULift.{0} (Fin 2), ih a b (fun π => f (j, π)) (fun π => g (j, π))) +
          (if s then
            (if 1 ≤ b then
              u * ih a (b - 1) (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 1, π)) +
                v * ih a (b - 1) (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 0, π))
            else 0)
          else
            (if 1 ≤ a then
              u * ih (a - 1) b (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 1, π)) +
                v * ih (a - 1) b (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 0, π))
            else 0))
  | @node q B C L _ _ _ _ _ _ I next ih =>
      exact fun a b f g =>
        ∑ l : L, ih l a b (fun π => f (Sigma.mk l π)) (fun π => g (Sigma.mk l π))

section unfold
variable {q : ℕ} {B C L : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype L] [DecidableEq L]

theorem gramForm2_stop (αA βA αB βB : ℂ) (after : Channel B O)
    (f g : (Tree.stop after : Tree H O q B).Path → W → ℂ) :
    gramForm2 αA βA αB βB (Tree.stop after : Tree H O q B) f g =
      ∑ k : B × O, star (f k) ⬝ᵥ g k := rfl

theorem gramForm2_query (αA βA αB βB : ℂ) (b : Bool) (after : Tree H O q H)
    (f g : (Tree.query b after).Path → W → ℂ) :
    gramForm2 αA βA αB βB (Tree.query b after) f g =
      (∑ j : ULift.{0} (Fin 2),
          gramForm2 αA βA αB βB after (fun π => f (j, π)) (fun π => g (j, π))) +
        (if b then αB else αA) *
          gramForm2 αA βA αB βB after (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 1, π)) +
        (if b then βB else βA) *
          gramForm2 αA βA αB βB after (fun π => f (ULift.up 1, π))
            (fun π => g (ULift.up 0, π)) := rfl

theorem gramForm2_node (αA βA αB βB : ℂ) (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (f g : (ICO.BudgetQueryTree.Tree.node I next).Path → W → ℂ) :
    gramForm2 αA βA αB βB (ICO.BudgetQueryTree.Tree.node I next) f g =
      ∑ l : L, gramForm2 αA βA αB βB (next l) (fun π => f (Sigma.mk l π))
        (fun π => g (Sigma.mk l π)) := rfl

theorem pcoef_stop (u v : ℂ) (a b : ℕ) (after : Channel B O)
    (f g : (Tree.stop after : Tree H O q B).Path → W → ℂ) :
    pcoef u v (Tree.stop after : Tree H O q B) a b f g =
      if a = 0 ∧ b = 0 then ∑ k : B × O, star (f k) ⬝ᵥ g k else 0 := rfl

theorem pcoef_query (u v : ℂ) (a b : ℕ) (s : Bool) (after : Tree H O q H)
    (f g : (Tree.query s after).Path → W → ℂ) :
    pcoef u v (Tree.query s after) a b f g =
      (∑ j : ULift.{0} (Fin 2), pcoef u v after a b (fun π => f (j, π)) (fun π => g (j, π))) +
        (if s then
          (if 1 ≤ b then
            u * pcoef u v after a (b - 1) (fun π => f (ULift.up 0, π))
                (fun π => g (ULift.up 1, π)) +
              v * pcoef u v after a (b - 1) (fun π => f (ULift.up 1, π))
                (fun π => g (ULift.up 0, π))
          else 0)
        else
          (if 1 ≤ a then
            u * pcoef u v after (a - 1) b (fun π => f (ULift.up 0, π))
                (fun π => g (ULift.up 1, π)) +
              v * pcoef u v after (a - 1) b (fun π => f (ULift.up 1, π))
                (fun π => g (ULift.up 0, π))
          else 0)) := rfl

theorem pcoef_node (u v : ℂ) (a b : ℕ) (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (f g : (ICO.BudgetQueryTree.Tree.node I next).Path → W → ℂ) :
    pcoef u v (ICO.BudgetQueryTree.Tree.node I next) a b f g =
      ∑ l : L, pcoef u v (next l) a b (fun π => f (Sigma.mk l π)) (fun π => g (Sigma.mk l π)) :=
  rfl

end unfold

variable {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]

namespace LAppQubitPairAux

/-! Path vectors sliced at the root, sesquilinearity of `gramForm2`, and the bookkeeping of the
expansion in the two overlaps. -/

theorem pv2_query_slice (KA KB : Fin 2 → CMatrix H) (s : Bool) (after : Tree H O q H)
    (v : H → ℂ) (j : Fin 2) :
    (fun π : after.Path => pv2 KA KB (Tree.query s after) v (ULift.up j, π)) =
      pv2 KA KB after ((if s then KB else KA) j *ᵥ v) := by
  funext π
  show (pathOp2 KA KB after π * (if s then KB else KA) j) *ᵥ v =
    pathOp2 KA KB after π *ᵥ ((if s then KB else KA) j *ᵥ v)
  rw [Matrix.mulVec_mulVec v (pathOp2 KA KB after π) ((if s then KB else KA) j)]

theorem fib_pv2_query_slice (Y : Matrix O O ℂ) (KA KB : Fin 2 → CMatrix H) (s : Bool)
    (after : Tree H O q H) (v : H → ℂ) (j : Fin 2) :
    (fun π : after.Path => fib Y (pv2 KA KB (Tree.query s after) v) (ULift.up j, π)) =
      fib Y (pv2 KA KB after ((if s then KB else KA) j *ᵥ v)) := by
  funext π
  show Y *ᵥ ((pathOp2 KA KB after π * (if s then KB else KA) j) *ᵥ v) =
    Y *ᵥ (pathOp2 KA KB after π *ᵥ ((if s then KB else KA) j *ᵥ v))
  rw [Matrix.mulVec_mulVec v (pathOp2 KA KB after π) ((if s then KB else KA) j)]

theorem pv2_self_query_slice (Ko : Fin 2 → CMatrix H) (s : Bool) (after : Tree H O q H)
    (v : H → ℂ) (j : Fin 2) :
    (fun π : after.Path => pv2 Ko Ko (Tree.query s after) v (ULift.up j, π)) =
      pv2 Ko Ko after (Ko j *ᵥ v) := by
  funext π
  show (pathOp2 Ko Ko after π * (if s then Ko else Ko) j) *ᵥ v =
    pathOp2 Ko Ko after π *ᵥ (Ko j *ᵥ v)
  rw [ite_self, Matrix.mulVec_mulVec v (pathOp2 Ko Ko after π) (Ko j)]

theorem fib_pv2_self_query_slice (Y : Matrix O O ℂ) (Ko : Fin 2 → CMatrix H) (s : Bool)
    (after : Tree H O q H) (v : H → ℂ) (j : Fin 2) :
    (fun π : after.Path => fib Y (pv2 Ko Ko (Tree.query s after) v) (ULift.up j, π)) =
      fib Y (pv2 Ko Ko after (Ko j *ᵥ v)) := by
  funext π
  show Y *ᵥ ((pathOp2 Ko Ko after π * (if s then Ko else Ko) j) *ᵥ v) =
    Y *ᵥ (pathOp2 Ko Ko after π *ᵥ (Ko j *ᵥ v))
  rw [ite_self, Matrix.mulVec_mulVec v (pathOp2 Ko Ko after π) (Ko j)]

section node
variable {C L : Type} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L]

theorem pv2_node_slice (KA KB : Fin 2 → CMatrix H)
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → Tree H O q C) (v : B → ℂ)
    (l : L) :
    (fun π : (next l).Path =>
        pv2 KA KB (ICO.BudgetQueryTree.Tree.node I next) v (Sigma.mk l π)) =
      pv2 KA KB (next l) (I.op l *ᵥ v) := by
  funext π
  show (pathOp2 KA KB (next l) π * I.op l) *ᵥ v = pathOp2 KA KB (next l) π *ᵥ (I.op l *ᵥ v)
  rw [Matrix.mulVec_mulVec v (pathOp2 KA KB (next l) π) (I.op l)]

theorem fib_pv2_node_slice (Y : Matrix O O ℂ) (KA KB : Fin 2 → CMatrix H)
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → Tree H O q C) (v : B → ℂ)
    (l : L) :
    (fun π : (next l).Path =>
        fib Y (pv2 KA KB (ICO.BudgetQueryTree.Tree.node I next) v) (Sigma.mk l π)) =
      fib Y (pv2 KA KB (next l) (I.op l *ᵥ v)) := by
  funext π
  show Y *ᵥ ((pathOp2 KA KB (next l) π * I.op l) *ᵥ v) =
    Y *ᵥ (pathOp2 KA KB (next l) π *ᵥ (I.op l *ᵥ v))
  rw [Matrix.mulVec_mulVec v (pathOp2 KA KB (next l) π) (I.op l)]

end node

/-- `gramForm2` is conjugate-linear in its first slot. -/
theorem gramForm2_lin_left (αA βA αB βB : ℂ) (tree : Tree H O q B) (a b : ℂ) :
    ∀ f1 f2 g : tree.Path → W → ℂ,
      gramForm2 αA βA αB βB tree (fun p => a • f1 p + b • f2 p) g =
        star a * gramForm2 αA βA αB βB tree f1 g + star b * gramForm2 αA βA αB βB tree f2 g := by
  induction tree with
  | stop after =>
    intro f1 f2 g
    simp only [gramForm2_stop, star_add, star_smul, add_dotProduct, smul_dotProduct,
      smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
  | query s after ih =>
    intro f1 f2 g
    simp only [gramForm2_query, ih, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  | node I next ih =>
    intro f1 f2 g
    simp only [gramForm2_node, ih, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- `gramForm2` is linear in its second slot. -/
theorem gramForm2_lin_right (αA βA αB βB : ℂ) (tree : Tree H O q B) (a b : ℂ) :
    ∀ f g1 g2 : tree.Path → W → ℂ,
      gramForm2 αA βA αB βB tree f (fun p => a • g1 p + b • g2 p) =
        a * gramForm2 αA βA αB βB tree f g1 + b * gramForm2 αA βA αB βB tree f g2 := by
  induction tree with
  | stop after =>
    intro f g1 g2
    simp only [gramForm2_stop, dotProduct_add, dotProduct_smul, smul_eq_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
  | query s after ih =>
    intro f g1 g2
    simp only [gramForm2_query, ih, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  | node I next ih =>
    intro f g1 g2
    simp only [gramForm2_node, ih, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Sesquilinearity of `(u, v) ↦ gramForm2 (pv2 Ko Ko u) (Y pv2 Ko Ko v)` on two-term
combinations. -/
theorem gramForm2_pv_lin (αA βA αB βB : ℂ) (Ko : Fin 2 → CMatrix H) (Y : Matrix O O ℂ)
    (tree : Tree H O q B) (a1 b1 a2 b2 : ℂ) (u0 u1 v0 v1 : B → ℂ) :
    gramForm2 αA βA αB βB tree (pv2 Ko Ko tree (a1 • u0 + b1 • u1))
        (fib Y (pv2 Ko Ko tree (a2 • v0 + b2 • v1))) =
      star a1 * (a2 * gramForm2 αA βA αB βB tree (pv2 Ko Ko tree u0)
            (fib Y (pv2 Ko Ko tree v0)) +
          b2 * gramForm2 αA βA αB βB tree (pv2 Ko Ko tree u0) (fib Y (pv2 Ko Ko tree v1))) +
        star b1 * (a2 * gramForm2 αA βA αB βB tree (pv2 Ko Ko tree u1)
            (fib Y (pv2 Ko Ko tree v0)) +
          b2 * gramForm2 αA βA αB βB tree (pv2 Ko Ko tree u1) (fib Y (pv2 Ko Ko tree v1))) := by
  have e1 : pv2 Ko Ko tree (a1 • u0 + b1 • u1) =
      fun π => a1 • pv2 Ko Ko tree u0 π + b1 • pv2 Ko Ko tree u1 π := by
    funext π
    show pathOp2 Ko Ko tree π *ᵥ (a1 • u0 + b1 • u1) =
      a1 • (pathOp2 Ko Ko tree π *ᵥ u0) + b1 • (pathOp2 Ko Ko tree π *ᵥ u1)
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
  have e2 : fib Y (pv2 Ko Ko tree (a2 • v0 + b2 • v1)) =
      fun π => a2 • fib Y (pv2 Ko Ko tree v0) π + b2 • fib Y (pv2 Ko Ko tree v1) π := by
    funext π
    show Y *ᵥ (pathOp2 Ko Ko tree π *ᵥ (a2 • v0 + b2 • v1)) =
      a2 • (Y *ᵥ (pathOp2 Ko Ko tree π *ᵥ v0)) + b2 • (Y *ᵥ (pathOp2 Ko Ko tree π *ᵥ v1))
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [e2, e1, gramForm2_lin_left, gramForm2_lin_right, gramForm2_lin_right]

/-- The scalar identity behind `gram_identity2` at a query: the Gram entries
`G_{kk'} = ∑_j c̄_{kj} c_{k'j}`. -/
theorem gram_alg (c : Fin 2 → Fin 2 → ℂ) (α β F00 F01 F10 F11 : ℂ)
    (h00 : ∑ j, star (c 0 j) * c 0 j = 1) (h11 : ∑ j, star (c 1 j) * c 1 j = 1)
    (hα : ∑ j, star (c 0 j) * c 1 j = α) (hβ : ∑ j, star (c 1 j) * c 0 j = β) :
    star (c 0 0) * (c 0 0 * F00 + c 1 0 * F01) + star (c 1 0) * (c 0 0 * F10 + c 1 0 * F11) +
        (star (c 0 1) * (c 0 1 * F00 + c 1 1 * F01) +
          star (c 1 1) * (c 0 1 * F10 + c 1 1 * F11)) =
      F00 + F11 + α * F01 + β * F10 := by
  rw [Fin.sum_univ_two] at h00 h11 hα hβ
  subst hα hβ
  linear_combination F00 * h00 + F11 * h11

/-- One query step of `gram_identity2`, for the Kraus pair `Kq = ∑_k c_{kj} Ko_k` of the box
called at the root. -/
theorem gram_step (Ko KA KB Kq : Fin 2 → CMatrix H) (c : Fin 2 → Fin 2 → ℂ)
    (hc : ∀ j, Kq j = ∑ k, c k j • Ko k)
    (h00 : ∑ j, star (c 0 j) * c 0 j = 1) (h11 : ∑ j, star (c 1 j) * c 1 j = 1)
    (αA βA αB βB α β : ℂ) (hα : ∑ j, star (c 0 j) * c 1 j = α)
    (hβ : ∑ j, star (c 1 j) * c 0 j = β)
    (Y : Matrix O O ℂ) (s : Bool) (after : Tree H O q H)
    (hK : (if s then KB else KA) = Kq) (hαs : (if s then αB else αA) = α)
    (hβs : (if s then βB else βA) = β)
    (ih : ∀ φ ψ : H → ℂ, pinner (pv2 KA KB after φ) (fib Y (pv2 KA KB after ψ)) =
      gramForm2 αA βA αB βB after (pv2 Ko Ko after φ) (fib Y (pv2 Ko Ko after ψ)))
    (φ ψ : H → ℂ) :
    pinner (pv2 KA KB (Tree.query s after) φ) (fib Y (pv2 KA KB (Tree.query s after) ψ)) =
      gramForm2 αA βA αB βB (Tree.query s after) (pv2 Ko Ko (Tree.query s after) φ)
        (fib Y (pv2 Ko Ko (Tree.query s after) ψ)) := by
  have hKv : ∀ (j : Fin 2) (v : H → ℂ),
      Kq j *ᵥ v = c 0 j • (Ko 0 *ᵥ v) + c 1 j • (Ko 1 *ᵥ v) := by
    intro j v
    rw [hc j, Fin.sum_univ_two, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  rw [pinner_query2, gramForm2_query, sum_ulift_two, hαs, hβs,
    pv2_query_slice KA KB s after φ 0, pv2_query_slice KA KB s after φ 1,
    fib_pv2_query_slice Y KA KB s after ψ 0, fib_pv2_query_slice Y KA KB s after ψ 1,
    pv2_self_query_slice Ko s after φ 0, pv2_self_query_slice Ko s after φ 1,
    fib_pv2_self_query_slice Y Ko s after ψ 0, fib_pv2_self_query_slice Y Ko s after ψ 1,
    hK, ih (Kq 0 *ᵥ φ) (Kq 0 *ᵥ ψ), ih (Kq 1 *ᵥ φ) (Kq 1 *ᵥ ψ),
    hKv 0 φ, hKv 1 φ, hKv 0 ψ, hKv 1 ψ, gramForm2_pv_lin, gramForm2_pv_lin]
  exact gram_alg c α β _ _ _ _ h00 h11 hα hβ

theorem gram_identity2_aux (Ko KA KB : Fin 2 → CMatrix H) (cA cB : Fin 2 → Fin 2 → ℂ)
    (hA : ∀ j, KA j = ∑ k, cA k j • Ko k) (hB : ∀ j, KB j = ∑ k, cB k j • Ko k)
    (hA00 : ∑ j, star (cA 0 j) * cA 0 j = 1) (hA11 : ∑ j, star (cA 1 j) * cA 1 j = 1)
    (hB00 : ∑ j, star (cB 0 j) * cB 0 j = 1) (hB11 : ∑ j, star (cB 1 j) * cB 1 j = 1)
    (αA βA αB βB : ℂ) (hαA : ∑ j, star (cA 0 j) * cA 1 j = αA)
    (hβA : ∑ j, star (cA 1 j) * cA 0 j = βA) (hαB : ∑ j, star (cB 0 j) * cB 1 j = αB)
    (hβB : ∑ j, star (cB 1 j) * cB 0 j = βB) (Y : Matrix O O ℂ) (tree : Tree H O q B) :
    ∀ φ ψ : B → ℂ, pinner (pv2 KA KB tree φ) (fib Y (pv2 KA KB tree ψ)) =
      gramForm2 αA βA αB βB tree (pv2 Ko Ko tree φ) (fib Y (pv2 Ko Ko tree ψ)) := by
  induction tree with
  | stop after =>
    intro φ ψ
    rfl
  | query s after ih =>
    intro φ ψ
    cases s
    · exact gram_step Ko KA KB KA cA hA hA00 hA11 αA βA αB βB αA βA hαA hβA Y false after
        (if_neg bool_false_ne_true) (if_neg bool_false_ne_true) (if_neg bool_false_ne_true)
        ih φ ψ
    · exact gram_step Ko KA KB KB cB hB hB00 hB11 αA βA αB βB αB βB hαB hβB Y true after
        (if_pos rfl) (if_pos rfl) (if_pos rfl) ih φ ψ
  | node I next ih =>
    intro φ ψ
    rw [pinner_node, gramForm2_node]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [pv2_node_slice KA KB I next φ l, fib_pv2_node_slice Y KA KB I next ψ l,
      pv2_node_slice Ko Ko I next φ l, fib_pv2_node_slice Y Ko Ko I next ψ l]
    exact ih l _ _

/-! The recursions of `gramForm2` and `pcoef` at a call of box `A` (`false`) or `B` (`true`). -/

theorem gramForm2_queryA (αA βA αB βB : ℂ) (after : Tree H O q H)
    (f g : (Tree.query false after).Path → W → ℂ) :
    gramForm2 αA βA αB βB (Tree.query false after) f g =
      gramForm2 αA βA αB βB after (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 0, π)) +
        gramForm2 αA βA αB βB after (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 1, π)) +
        αA * gramForm2 αA βA αB βB after (fun π => f (ULift.up 0, π))
          (fun π => g (ULift.up 1, π)) +
        βA * gramForm2 αA βA αB βB after (fun π => f (ULift.up 1, π))
          (fun π => g (ULift.up 0, π)) := by
  rw [gramForm2_query, sum_ulift_two, if_neg bool_false_ne_true, if_neg bool_false_ne_true]

theorem gramForm2_queryB (αA βA αB βB : ℂ) (after : Tree H O q H)
    (f g : (Tree.query true after).Path → W → ℂ) :
    gramForm2 αA βA αB βB (Tree.query true after) f g =
      gramForm2 αA βA αB βB after (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 0, π)) +
        gramForm2 αA βA αB βB after (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 1, π)) +
        αB * gramForm2 αA βA αB βB after (fun π => f (ULift.up 0, π))
          (fun π => g (ULift.up 1, π)) +
        βB * gramForm2 αA βA αB βB after (fun π => f (ULift.up 1, π))
          (fun π => g (ULift.up 0, π)) := by
  rw [gramForm2_query, sum_ulift_two, if_pos rfl, if_pos rfl]

theorem pcoef_queryA (u v : ℂ) (a b : ℕ) (after : Tree H O q H)
    (f g : (Tree.query false after).Path → W → ℂ) :
    pcoef u v (Tree.query false after) a b f g =
      (∑ j : ULift.{0} (Fin 2), pcoef u v after a b (fun π => f (j, π)) (fun π => g (j, π))) +
        (if 1 ≤ a then
          u * pcoef u v after (a - 1) b (fun π => f (ULift.up 0, π))
              (fun π => g (ULift.up 1, π)) +
            v * pcoef u v after (a - 1) b (fun π => f (ULift.up 1, π))
              (fun π => g (ULift.up 0, π))
        else 0) := by
  rw [pcoef_query, if_neg bool_false_ne_true]

theorem pcoef_queryB (u v : ℂ) (a b : ℕ) (after : Tree H O q H)
    (f g : (Tree.query true after).Path → W → ℂ) :
    pcoef u v (Tree.query true after) a b f g =
      (∑ j : ULift.{0} (Fin 2), pcoef u v after a b (fun π => f (j, π)) (fun π => g (j, π))) +
        (if 1 ≤ b then
          u * pcoef u v after a (b - 1) (fun π => f (ULift.up 0, π))
              (fun π => g (ULift.up 1, π)) +
            v * pcoef u v after a (b - 1) (fun π => f (ULift.up 1, π))
              (fun π => g (ULift.up 0, π))
        else 0) := by
  rw [pcoef_query, if_pos rfl]

theorem pcoef_queryA0 (u v : ℂ) (b : ℕ) (after : Tree H O q H)
    (f g : (Tree.query false after).Path → W → ℂ) :
    pcoef u v (Tree.query false after) 0 b f g =
      pcoef u v after 0 b (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 0, π)) +
        pcoef u v after 0 b (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 1, π)) := by
  rw [pcoef_queryA, if_neg (show ¬ (1 ≤ 0) by decide), add_zero, sum_ulift_two]

theorem pcoef_queryB0 (u v : ℂ) (a : ℕ) (after : Tree H O q H)
    (f g : (Tree.query true after).Path → W → ℂ) :
    pcoef u v (Tree.query true after) a 0 f g =
      pcoef u v after a 0 (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 0, π)) +
        pcoef u v after a 0 (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 1, π)) := by
  rw [pcoef_queryB, if_neg (show ¬ (1 ≤ 0) by decide), add_zero, sum_ulift_two]

theorem pcoef_queryA1 (u v : ℂ) (b : ℕ) (after : Tree H O q H)
    (f g : (Tree.query false after).Path → W → ℂ) :
    pcoef u v (Tree.query false after) 1 b f g =
      pcoef u v after 1 b (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 0, π)) +
        pcoef u v after 1 b (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 1, π)) +
        (u * pcoef u v after 0 b (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 1, π)) +
          v * pcoef u v after 0 b (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 0, π))) := by
  rw [pcoef_queryA, if_pos (Nat.le_refl 1), Nat.sub_self, sum_ulift_two]

theorem pcoef_queryB1 (u v : ℂ) (a : ℕ) (after : Tree H O q H)
    (f g : (Tree.query true after).Path → W → ℂ) :
    pcoef u v (Tree.query true after) a 1 f g =
      pcoef u v after a 1 (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 0, π)) +
        pcoef u v after a 1 (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 1, π)) +
        (u * pcoef u v after a 0 (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 1, π)) +
          v * pcoef u v after a 0 (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 0, π))) := by
  rw [pcoef_queryB, if_pos (Nat.le_refl 1), Nat.sub_self, sum_ulift_two]

/-- Shifting the exponent of `x` (an insertion at a call of box `A`). -/
theorem sum_shift_x (n1 n2 : ℕ) (x y : ℂ) (C : ℕ → ℕ → ℂ) :
    ∑ a ∈ Finset.range (n1 + 1), ∑ b ∈ Finset.range n2,
        x ^ a * y ^ b * (if 1 ≤ a then C (a - 1) b else 0) =
      x * ∑ a ∈ Finset.range n1, ∑ b ∈ Finset.range n2, x ^ a * y ^ b * C a b := by
  rw [Finset.sum_range_succ']
  have h0 : ∑ b ∈ Finset.range n2, x ^ 0 * y ^ b * (if 1 ≤ 0 then C (0 - 1) b else 0) = 0 :=
    Finset.sum_eq_zero (fun b _ => by simp)
  rw [h0, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [if_pos (Nat.le_add_left 1 a), Nat.add_sub_cancel]
  ring

/-- Shifting the exponent of `y` (an insertion at a call of box `B`). -/
theorem sum_shift_y (n1 n2 : ℕ) (x y : ℂ) (C : ℕ → ℕ → ℂ) :
    ∑ a ∈ Finset.range n1, ∑ b ∈ Finset.range (n2 + 1),
        x ^ a * y ^ b * (if 1 ≤ b then C a (b - 1) else 0) =
      y * ∑ a ∈ Finset.range n1, ∑ b ∈ Finset.range n2, x ^ a * y ^ b * C a b := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_range_succ', Finset.mul_sum]
  have h0 : x ^ a * y ^ 0 * (if 1 ≤ 0 then C a (0 - 1) else 0) = 0 := by simp
  rw [h0, add_zero]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [if_pos (Nat.le_add_left 1 b), Nat.add_sub_cancel]
  ring

theorem sum_lin2 (n1 n2 : ℕ) (x y u v : ℂ) (P Q : ℕ → ℕ → ℂ) :
    ∑ a ∈ Finset.range n1, ∑ b ∈ Finset.range n2, x ^ a * y ^ b * (u * P a b + v * Q a b) =
      u * ∑ a ∈ Finset.range n1, ∑ b ∈ Finset.range n2, x ^ a * y ^ b * P a b +
        v * ∑ a ∈ Finset.range n1, ∑ b ∈ Finset.range n2, x ^ a * y ^ b * Q a b := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

/-- The expansion of `gramForm2 (x u) (x v) (y u) (y v)` over any box of exponents containing the
numbers of calls per box. -/
theorem gramForm2_expand_aux (u v x y : ℂ) (tree : Tree H O q B) :
    ∀ MA MB : ℕ, TC.boxCalls false tree ≤ MA → TC.boxCalls true tree ≤ MB →
      ∀ f g : tree.Path → W → ℂ,
        gramForm2 (x * u) (x * v) (y * u) (y * v) tree f g =
          ∑ a ∈ Finset.range (MA + 1), ∑ b ∈ Finset.range (MB + 1),
            x ^ a * y ^ b * pcoef u v tree a b f g := by
  induction tree with
  | stop after =>
    intro MA MB _ _ f g
    rw [gramForm2_stop]
    simp only [pcoef_stop]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp
  | query s after ih =>
    intro MA MB hA hB f g
    cases s
    · rw [TC.boxCalls_query, if_pos rfl] at hA
      rw [TC.boxCalls_query, if_neg bool_false_ne_true, zero_add] at hB
      obtain ⟨m, rfl⟩ : ∃ m, MA = m + 1 := ⟨MA - 1, by omega⟩
      rw [gramForm2_queryA]
      simp only [pcoef_queryA, sum_ulift_two, mul_add, Finset.sum_add_distrib]
      rw [sum_shift_x (m + 1) (MB + 1) x y
          (fun a b => u * pcoef u v after a b (fun π => f (ULift.up 0, π))
              (fun π => g (ULift.up 1, π)) +
            v * pcoef u v after a b (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 0, π))),
        sum_lin2 (m + 1) (MB + 1) x y u v
          (fun a b => pcoef u v after a b (fun π => f (ULift.up 0, π))
            (fun π => g (ULift.up 1, π)))
          (fun a b => pcoef u v after a b (fun π => f (ULift.up 1, π))
            (fun π => g (ULift.up 0, π))),
        ih (m + 1) MB (by omega) hB (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 0, π)),
        ih (m + 1) MB (by omega) hB (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 1, π)),
        ih m MB (by omega) hB (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 1, π)),
        ih m MB (by omega) hB (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 0, π))]
      ring
    · rw [TC.boxCalls_query, if_neg bool_true_ne_false, zero_add] at hA
      rw [TC.boxCalls_query, if_pos rfl] at hB
      obtain ⟨m, rfl⟩ : ∃ m, MB = m + 1 := ⟨MB - 1, by omega⟩
      rw [gramForm2_queryB]
      simp only [pcoef_queryB, sum_ulift_two, mul_add, Finset.sum_add_distrib]
      rw [sum_shift_y (MA + 1) (m + 1) x y
          (fun a b => u * pcoef u v after a b (fun π => f (ULift.up 0, π))
              (fun π => g (ULift.up 1, π)) +
            v * pcoef u v after a b (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 0, π))),
        sum_lin2 (MA + 1) (m + 1) x y u v
          (fun a b => pcoef u v after a b (fun π => f (ULift.up 0, π))
            (fun π => g (ULift.up 1, π)))
          (fun a b => pcoef u v after a b (fun π => f (ULift.up 1, π))
            (fun π => g (ULift.up 0, π))),
        ih MA (m + 1) hA (by omega) (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 0, π)),
        ih MA (m + 1) hA (by omega) (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 1, π)),
        ih MA m hA (by omega) (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 1, π)),
        ih MA m hA (by omega) (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 0, π))]
      ring
  | node I next ih =>
    intro MA MB hA hB f g
    rw [TC.boxCalls_node] at hA hB
    rw [gramForm2_node]
    calc ∑ l, gramForm2 (x * u) (x * v) (y * u) (y * v) (next l) (fun π => f (Sigma.mk l π))
          (fun π => g (Sigma.mk l π))
        = ∑ l, ∑ a ∈ Finset.range (MA + 1), ∑ b ∈ Finset.range (MB + 1),
            x ^ a * y ^ b *
              pcoef u v (next l) a b (fun π => f (Sigma.mk l π)) (fun π => g (Sigma.mk l π)) :=
          Finset.sum_congr rfl (fun l _ => ih l MA MB
            (Finset.sup_le_iff.mp hA l (Finset.mem_univ l))
            (Finset.sup_le_iff.mp hB l (Finset.mem_univ l)) _ _)
      _ = ∑ a ∈ Finset.range (MA + 1), ∑ l, ∑ b ∈ Finset.range (MB + 1),
            x ^ a * y ^ b *
              pcoef u v (next l) a b (fun π => f (Sigma.mk l π)) (fun π => g (Sigma.mk l π)) :=
          Finset.sum_comm
      _ = ∑ a ∈ Finset.range (MA + 1), ∑ b ∈ Finset.range (MB + 1), ∑ l,
            x ^ a * y ^ b *
              pcoef u v (next l) a b (fun π => f (Sigma.mk l π)) (fun π => g (Sigma.mk l π)) :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = _ := by simp only [pcoef_node, Finset.mul_sum]

end LAppQubitPairAux

/-- **Inserting the environment Gram matrices of two boxes.**  If `KA_j = ∑_k cA_{kj} Ko_k` and
`KB_j = ∑_k cB_{kj} Ko_k` with normalized diagonal Gram entries, then the path sum of the
circuit with pairs `KA`, `KB` is the `gramForm2` of `G^A_{kk'} = ∑_j c̄A_{kj} cA_{k'j}` and
`G^B_{kk'} = ∑_j c̄B_{kj} cB_{k'j}` evaluated on the circuit with the pair `Ko` in both boxes.
(Two-box `Tree.gram_identity`: "each environment is untouched after its call, so we can insert
its Gram matrix at the end".) -/
theorem gram_identity2 (Ko KA KB : Fin 2 → CMatrix H) (cA cB : Fin 2 → Fin 2 → ℂ)
    (hA : ∀ j, KA j = ∑ k, cA k j • Ko k) (hB : ∀ j, KB j = ∑ k, cB k j • Ko k)
    (hA00 : ∑ j, star (cA 0 j) * cA 0 j = 1) (hA11 : ∑ j, star (cA 1 j) * cA 1 j = 1)
    (hB00 : ∑ j, star (cB 0 j) * cB 0 j = 1) (hB11 : ∑ j, star (cB 1 j) * cB 1 j = 1)
    (Y : Matrix O O ℂ) (tree : Tree H O q B) (φ ψ : B → ℂ) :
    pinner (pv2 KA KB tree φ) (fib Y (pv2 KA KB tree ψ)) =
      gramForm2 (∑ j, star (cA 0 j) * cA 1 j) (∑ j, star (cA 1 j) * cA 0 j)
        (∑ j, star (cB 0 j) * cB 1 j) (∑ j, star (cB 1 j) * cB 0 j) tree
        (tree.pv Ko φ) (fib Y (tree.pv Ko ψ)) := by
  rw [← pv2_self Ko tree φ, ← pv2_self Ko tree ψ]
  exact LAppQubitPairAux.gram_identity2_aux Ko KA KB cA cB hA hB hA00 hA11 hB00 hB11
    _ _ _ _ rfl rfl rfl rfl Y tree φ ψ

/-- **Expansion in the two overlaps** (E7: the degrees are taken in `r_A`, `r_B` directly).  If
every path calls box `A` at most `M_A` times and box `B` at most `M_B` times, then
`gramForm2 (x u) (x v) (y u) (y v)` is a polynomial in `x, y` of degree `≤ M_A` in `x` and
`≤ M_B` in `y`, with coefficients `pcoef u v tree a b`. -/
theorem gramForm2_expand (u v x y : ℂ) (tree : Tree H O q B) {MA MB : ℕ}
    (hA : TC.boxCalls false tree ≤ MA) (hB : TC.boxCalls true tree ≤ MB)
    (f g : tree.Path → W → ℂ) :
    gramForm2 (x * u) (x * v) (y * u) (y * v) tree f g =
      ∑ a ∈ Finset.range (MA + 1), ∑ b ∈ Finset.range (MB + 1),
        x ^ a * y ^ b * pcoef u v tree a b f g := by
  exact LAppQubitPairAux.gramForm2_expand_aux u v x y tree MA MB hA hB f g

/-- The constant coefficient is the path inner product. -/
theorem pcoef_zero_zero (u v : ℂ) (tree : Tree H O q B) (f g : tree.Path → W → ℂ) :
    pcoef u v tree 0 0 f g = pinner f g := by
  induction tree with
  | stop after =>
    rw [pcoef_stop, if_pos (⟨rfl, rfl⟩ : (0 : ℕ) = 0 ∧ (0 : ℕ) = 0)]
    rfl
  | query s after ih =>
    cases s
    · rw [LAppQubitPairAux.pcoef_queryA0, ih, ih, LAppQubitPairAux.pinner_query2]
    · rw [LAppQubitPairAux.pcoef_queryB0, ih, ih, LAppQubitPairAux.pinner_query2]
  | node I next ih =>
    rw [pcoef_node, pinner_node]
    exact Finset.sum_congr rfl fun l _ => ih l _ _

/-- The `x` coefficient: one insertion at a call of box `A`. -/
theorem pcoef_one_zero (u v : ℂ) (tree : Tree H O q B) (f g : tree.Path → W → ℂ) :
    pcoef u v tree 1 0 f g =
      u * pinner f (lowerOpB false tree g) + v * pinner (lowerOpB false tree f) g := by
  induction tree with
  | stop after =>
    rw [pcoef_stop, if_neg (by decide : ¬ ((1 : ℕ) = 0 ∧ (0 : ℕ) = 0))]
    show (0 : ℂ) = u * pinner f (fun _ => (0 : W → ℂ)) + v * pinner (fun _ => (0 : W → ℂ)) g
    rw [LAppQubitPairAux.pinner_zero_right', LAppQubitPairAux.pinner_zero_left']
    ring
  | query s after ih =>
    cases s
    · rw [LAppQubitPairAux.pcoef_queryA1, ih, ih, pcoef_zero_zero, pcoef_zero_zero,
        LAppQubitPairAux.pinner_query2, LAppQubitPairAux.pinner_query2,
        LAppQubitPairAux.lowerOpB_up0_eq rfl, LAppQubitPairAux.lowerOpB_up1,
        LAppQubitPairAux.lowerOpB_up0_eq rfl, LAppQubitPairAux.lowerOpB_up1,
        pinner_add_right, pinner_add_left]
      ring
    · rw [LAppQubitPairAux.pcoef_queryB0, ih, ih,
        LAppQubitPairAux.pinner_query2, LAppQubitPairAux.pinner_query2,
        LAppQubitPairAux.lowerOpB_up0_ne LAppQubitPairAux.bool_true_ne_false,
        LAppQubitPairAux.lowerOpB_up1,
        LAppQubitPairAux.lowerOpB_up0_ne LAppQubitPairAux.bool_true_ne_false,
        LAppQubitPairAux.lowerOpB_up1]
      ring
  | node I next ih =>
    rw [pcoef_node, pinner_node, pinner_node, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LAppQubitPairAux.lowerOpB_node_slice, LAppQubitPairAux.lowerOpB_node_slice]
    exact ih l _ _

/-- The `y` coefficient: one insertion at a call of box `B`. -/
theorem pcoef_zero_one (u v : ℂ) (tree : Tree H O q B) (f g : tree.Path → W → ℂ) :
    pcoef u v tree 0 1 f g =
      u * pinner f (lowerOpB true tree g) + v * pinner (lowerOpB true tree f) g := by
  induction tree with
  | stop after =>
    rw [pcoef_stop, if_neg (by decide : ¬ ((0 : ℕ) = 0 ∧ (1 : ℕ) = 0))]
    show (0 : ℂ) = u * pinner f (fun _ => (0 : W → ℂ)) + v * pinner (fun _ => (0 : W → ℂ)) g
    rw [LAppQubitPairAux.pinner_zero_right', LAppQubitPairAux.pinner_zero_left']
    ring
  | query s after ih =>
    cases s
    · rw [LAppQubitPairAux.pcoef_queryA0, ih, ih,
        LAppQubitPairAux.pinner_query2, LAppQubitPairAux.pinner_query2,
        LAppQubitPairAux.lowerOpB_up0_ne LAppQubitPairAux.bool_false_ne_true,
        LAppQubitPairAux.lowerOpB_up1,
        LAppQubitPairAux.lowerOpB_up0_ne LAppQubitPairAux.bool_false_ne_true,
        LAppQubitPairAux.lowerOpB_up1]
      ring
    · rw [LAppQubitPairAux.pcoef_queryB1, ih, ih, pcoef_zero_zero, pcoef_zero_zero,
        LAppQubitPairAux.pinner_query2, LAppQubitPairAux.pinner_query2,
        LAppQubitPairAux.lowerOpB_up0_eq rfl, LAppQubitPairAux.lowerOpB_up1,
        LAppQubitPairAux.lowerOpB_up0_eq rfl, LAppQubitPairAux.lowerOpB_up1,
        pinner_add_right, pinner_add_left]
      ring
  | node I next ih =>
    rw [pcoef_node, pinner_node, pinner_node, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LAppQubitPairAux.lowerOpB_node_slice, LAppQubitPairAux.lowerOpB_node_slice]
    exact ih l _ _

/-- **The `xy` coefficient.**  It is a quadratic form in the phases `u, v`; its `uv` part (one `α`
and one `β` insertion, at calls of different boxes) is `⟨f, T g⟩ + ⟨T f, g⟩` with the
time-ordered cross operator `T`, and its `u²` and `v²` parts are the values at `(u, v) = (1, 0)`
and `(0, 1)`. -/
theorem pcoef_one_one (u v : ℂ) (tree : Tree H O q B) (f g : tree.Path → W → ℂ) :
    pcoef u v tree 1 1 f g =
      u * v * (pinner f (crossOp tree g) + pinner (crossOp tree f) g) +
        u ^ 2 * pcoef 1 0 tree 1 1 f g + v ^ 2 * pcoef 0 1 tree 1 1 f g := by
  induction tree with
  | stop after =>
    rw [pcoef_stop, if_neg (by decide : ¬ ((1 : ℕ) = 0 ∧ (1 : ℕ) = 0))]
    show (0 : ℂ) = u * v * (pinner f (fun _ => (0 : W → ℂ)) + pinner (fun _ => (0 : W → ℂ)) g) +
      u ^ 2 * 0 + v ^ 2 * 0
    rw [LAppQubitPairAux.pinner_zero_right', LAppQubitPairAux.pinner_zero_left']
    ring
  | query s after ih =>
    cases s
    · rw [LAppQubitPairAux.pcoef_queryA1 u v 1, LAppQubitPairAux.pcoef_queryA1 1 0 1,
        LAppQubitPairAux.pcoef_queryA1 0 1 1, ih, ih,
        pcoef_zero_one u v, pcoef_zero_one u v,
        pcoef_zero_one 1 0, pcoef_zero_one 1 0,
        pcoef_zero_one 0 1, pcoef_zero_one 0 1,
        LAppQubitPairAux.pinner_query2, LAppQubitPairAux.pinner_query2,
        LAppQubitPairAux.crossOp_up0, LAppQubitPairAux.crossOp_up1 (c := true) rfl,
        LAppQubitPairAux.crossOp_up0, LAppQubitPairAux.crossOp_up1 (c := true) rfl,
        pinner_add_right, pinner_add_left]
      ring
    · rw [LAppQubitPairAux.pcoef_queryB1 u v 1, LAppQubitPairAux.pcoef_queryB1 1 0 1,
        LAppQubitPairAux.pcoef_queryB1 0 1 1, ih, ih,
        pcoef_one_zero u v, pcoef_one_zero u v,
        pcoef_one_zero 1 0, pcoef_one_zero 1 0,
        pcoef_one_zero 0 1, pcoef_one_zero 0 1,
        LAppQubitPairAux.pinner_query2, LAppQubitPairAux.pinner_query2,
        LAppQubitPairAux.crossOp_up0, LAppQubitPairAux.crossOp_up1 (c := false) rfl,
        LAppQubitPairAux.crossOp_up0, LAppQubitPairAux.crossOp_up1 (c := false) rfl,
        pinner_add_right, pinner_add_left]
      ring
  | node I next ih =>
    simp only [pcoef_node, pinner_node, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LAppQubitPairAux.crossOp_node_slice, LAppQubitPairAux.crossOp_node_slice, ih l]

/-- **Two phases suffice** ("the mixed derivative at zero picks out the `r_A r_B` coefficient,
restricting `T` to pairs of different boxes"): adding the phases `(u, v) = (1, 1)` (`φ = 0`) and
`(i, -i)` (`φ = π/2`) cancels the `α_A α_B` and `β_A β_B` terms. -/
theorem pcoef_two_phase (tree : Tree H O q B) (f g : tree.Path → W → ℂ) :
    pcoef 1 1 tree 1 1 f g + pcoef Complex.I (-Complex.I) tree 1 1 f g =
      2 * (pinner f (crossOp tree g) + pinner (crossOp tree f) g) := by
  rw [pcoef_one_one 1 1, pcoef_one_one Complex.I (-Complex.I)]
  linear_combination (pcoef 1 0 tree 1 1 f g + pcoef 0 1 tree 1 1 f g -
    (pinner f (crossOp tree g) + pinner (crossOp tree f) g)) * Complex.I_sq

end gram

end
end Indefinite.LApp
