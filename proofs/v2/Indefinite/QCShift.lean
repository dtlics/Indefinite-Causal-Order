import Indefinite.QCPathSpace

/-!
# Proposition 8: the operators `W_t` and `T = ∑_{s<t} W_s† W_t` on oracle bits

Blueprint module for the proof of Proposition 8 (`Indefinite.qubit_cubic_lower_bound`).

The oracle bits of a path are the environment bits of the purified circuit, "kept in order".
For `W = |0⟩⟨1|` acting on the bit recorded at query `t`, define on path-indexed families
`f : tree.Path → X → ℂ`:

* `lowerOp = ∑_t W_t` and `raiseOp = ∑_t W_t†`;
* `tOp = T = ∑_{s<t} W_s† W_t` (positions root first) and `tAdj = T†`.

All four are defined by recursion on the tree; they vanish at `stop` and act branchwise at `node`.

* `pinner_lowerOp`, `pinner_tOp` : adjointness;
* `tOp_fib`, `tAdj_fib` : they commute with fibre matrices (such as `X_C`, `⟨0|`);
* `chain_identity` : the algebraic identity behind the final estimate of the paper ("Subtracting
  the zero inner product therefore gives ...").
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace ICO.BudgetQueryTree
noncomputable section
universe u v

open Indefinite

variable {H O : Type u} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]
variable {W : Type v}

/-- `∑_t W_t`, `W = |0⟩⟨1|`: `(lowerOp f) π = ∑_{t : π_t = 0} f (π with bit t set to 1)`. -/
def Tree.lowerOp {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B] (tree : Tree H O q B) :
    (tree.Path → W → ℂ) → (tree.Path → W → ℂ) := by
  induction tree with
  | @stop q B _ _ after => exact fun _ _ => 0
  | query b after ih =>
      exact fun f p => ih (fun π => f (p.1, π)) p.2 +
        (if p.1.down = 0 then f (ULift.up 1, p.2) else 0)
  | @node q B C L _ _ _ _ _ _ I next ih =>
      exact fun f p => ih p.1 (fun π => f (Sigma.mk p.1 π)) p.2

/-- `∑_t W_t†`: `(raiseOp f) π = ∑_{t : π_t = 1} f (π with bit t set to 0)`. -/
def Tree.raiseOp {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B] (tree : Tree H O q B) :
    (tree.Path → W → ℂ) → (tree.Path → W → ℂ) := by
  induction tree with
  | @stop q B _ _ after => exact fun _ _ => 0
  | query b after ih =>
      exact fun f p => ih (fun π => f (p.1, π)) p.2 +
        (if p.1.down = 1 then f (ULift.up 0, p.2) else 0)
  | @node q B C L _ _ _ _ _ _ I next ih =>
      exact fun f p => ih p.1 (fun π => f (Sigma.mk p.1 π)) p.2

/-- `T = ∑_{s<t} W_s† W_t` (the earlier position `s` is nearer the root). -/
def Tree.tOp {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B] (tree : Tree H O q B) :
    (tree.Path → W → ℂ) → (tree.Path → W → ℂ) := by
  induction tree with
  | @stop q B _ _ after => exact fun _ _ => 0
  | query b after ih =>
      exact fun f p => ih (fun π => f (p.1, π)) p.2 +
        (if p.1.down = 1 then after.lowerOp (fun π => f (ULift.up 0, π)) p.2 else 0)
  | @node q B C L _ _ _ _ _ _ I next ih =>
      exact fun f p => ih p.1 (fun π => f (Sigma.mk p.1 π)) p.2

/-- `T† = ∑_{s<t} W_t† W_s`. -/
def Tree.tAdj {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B] (tree : Tree H O q B) :
    (tree.Path → W → ℂ) → (tree.Path → W → ℂ) := by
  induction tree with
  | @stop q B _ _ after => exact fun _ _ => 0
  | query b after ih =>
      exact fun f p => ih (fun π => f (p.1, π)) p.2 +
        (if p.1.down = 0 then after.raiseOp (fun π => f (ULift.up 1, π)) p.2 else 0)
  | @node q B C L _ _ _ _ _ _ I next ih =>
      exact fun f p => ih p.1 (fun π => f (Sigma.mk p.1 π)) p.2

/-! ### Unfolding lemmas -/

section unfold
variable {q : ℕ} {B C L : Type u} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype L] [DecidableEq L]

theorem Tree.lowerOp_stop (after : Channel B O) (f : (Tree.stop after : Tree H O q B).Path → W → ℂ)
    (k : B × O) : (Tree.stop after : Tree H O q B).lowerOp f k = 0 := rfl

theorem Tree.lowerOp_query (b : Bool) (after : Tree H O q H)
    (f : (Tree.query b after).Path → W → ℂ) (j : ULift.{u} (Fin 2)) (π : after.Path) :
    (Tree.query b after).lowerOp f (j, π) =
      after.lowerOp (fun π' => f (j, π')) π + (if j.down = 0 then f (ULift.up 1, π) else 0) :=
  rfl

theorem Tree.lowerOp_node (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (f : (Tree.node I next).Path → W → ℂ) (l : L) (π : (next l).Path) :
    (Tree.node I next).lowerOp f (Sigma.mk l π) =
      (next l).lowerOp (fun π' => f (Sigma.mk l π')) π := rfl

theorem Tree.raiseOp_stop (after : Channel B O) (f : (Tree.stop after : Tree H O q B).Path → W → ℂ)
    (k : B × O) : (Tree.stop after : Tree H O q B).raiseOp f k = 0 := rfl

theorem Tree.raiseOp_query (b : Bool) (after : Tree H O q H)
    (f : (Tree.query b after).Path → W → ℂ) (j : ULift.{u} (Fin 2)) (π : after.Path) :
    (Tree.query b after).raiseOp f (j, π) =
      after.raiseOp (fun π' => f (j, π')) π + (if j.down = 1 then f (ULift.up 0, π) else 0) :=
  rfl

theorem Tree.raiseOp_node (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (f : (Tree.node I next).Path → W → ℂ) (l : L) (π : (next l).Path) :
    (Tree.node I next).raiseOp f (Sigma.mk l π) =
      (next l).raiseOp (fun π' => f (Sigma.mk l π')) π := rfl

theorem Tree.tOp_stop (after : Channel B O) (f : (Tree.stop after : Tree H O q B).Path → W → ℂ)
    (k : B × O) : (Tree.stop after : Tree H O q B).tOp f k = 0 := rfl

theorem Tree.tOp_query (b : Bool) (after : Tree H O q H)
    (f : (Tree.query b after).Path → W → ℂ) (j : ULift.{u} (Fin 2)) (π : after.Path) :
    (Tree.query b after).tOp f (j, π) =
      after.tOp (fun π' => f (j, π')) π +
        (if j.down = 1 then after.lowerOp (fun π' => f (ULift.up 0, π')) π else 0) := rfl

theorem Tree.tOp_node (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (f : (Tree.node I next).Path → W → ℂ) (l : L) (π : (next l).Path) :
    (Tree.node I next).tOp f (Sigma.mk l π) = (next l).tOp (fun π' => f (Sigma.mk l π')) π :=
  rfl

theorem Tree.tAdj_stop (after : Channel B O) (f : (Tree.stop after : Tree H O q B).Path → W → ℂ)
    (k : B × O) : (Tree.stop after : Tree H O q B).tAdj f k = 0 := rfl

theorem Tree.tAdj_query (b : Bool) (after : Tree H O q H)
    (f : (Tree.query b after).Path → W → ℂ) (j : ULift.{u} (Fin 2)) (π : after.Path) :
    (Tree.query b after).tAdj f (j, π) =
      after.tAdj (fun π' => f (j, π')) π +
        (if j.down = 0 then after.raiseOp (fun π' => f (ULift.up 1, π')) π else 0) := rfl

theorem Tree.tAdj_node (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (f : (Tree.node I next).Path → W → ℂ) (l : L) (π : (next l).Path) :
    (Tree.node I next).tAdj f (Sigma.mk l π) = (next l).tAdj (fun π' => f (Sigma.mk l π')) π :=
  rfl

end unfold

variable {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B]

/-! ### Private helpers

Slices of path families at the first oracle bit (`query`) or at the first instrument outcome
(`node`), and the way the four operators act on them. -/

section qcs_helpers

private theorem qcs_sum_ulift_two {M : Type*} [AddCommMonoid M] (F : ULift.{u} (Fin 2) → M) :
    ∑ j, F j = F (ULift.up 0) + F (ULift.up 1) :=
  (Equiv.sum_comp Equiv.ulift.symm F).symm.trans (Fin.sum_univ_two _)

private theorem qcs_fin_one_ne_zero : ¬ ((1 : Fin 2) = 0) := by decide

private theorem qcs_fin_zero_ne_one : ¬ ((0 : Fin 2) = 1) := by decide

private theorem qcs_mulVec_add_ite {X Y : Type*} [Fintype Y] (A : Matrix X Y ℂ) (c : Prop)
    [Decidable c] (x y : Y → ℂ) :
    A *ᵥ (x + if c then y else 0) = A *ᵥ x + if c then A *ᵥ y else 0 := by
  split_ifs
  · exact Matrix.mulVec_add A x y
  · simp only [add_zero]

private theorem qcs_fib_one {P X : Type*} [Fintype X] [DecidableEq X] (f : P → X → ℂ) :
    fib (1 : Matrix X X ℂ) f = f := by
  funext π
  simp only [fib, Matrix.one_mulVec]

private theorem qcs_fib_sub {P X Y : Type*} [Fintype Y] (A A' : Matrix X Y ℂ)
    (f : P → Y → ℂ) : fib (A - A') f = fib A f - fib A' f := by
  funext π
  simp only [fib, Pi.sub_apply, Matrix.sub_mulVec]

/-- The inner product over the paths of a `query` splits by the first oracle bit. -/
private theorem qcs_pinner_query {X : Type*} [Fintype X] (b : Bool) (after : Tree H O q H)
    (f g : (Tree.query b after).Path → X → ℂ) :
    pinner f g =
      pinner (fun π : after.Path => f (ULift.up 0, π))
          (fun π : after.Path => g (ULift.up 0, π)) +
        pinner (fun π : after.Path => f (ULift.up 1, π))
          (fun π : after.Path => g (ULift.up 1, π)) := by
  show ∑ π, star (f π) ⬝ᵥ g π = _
  exact (Tree.sum_path_query b after _).trans (qcs_sum_ulift_two _)

private theorem qcs_lowerOp_up0 (b : Bool) (after : Tree H O q H)
    (g : (Tree.query b after).Path → W → ℂ) :
    (fun π : after.Path => (Tree.query b after).lowerOp g (ULift.up 0, π)) =
      after.lowerOp (fun π : after.Path => g (ULift.up 0, π)) +
        (fun π : after.Path => g (ULift.up 1, π)) := by
  funext π
  show after.lowerOp (fun π' : after.Path => g (ULift.up 0, π')) π +
      (if (0 : Fin 2) = 0 then g (ULift.up 1, π) else 0) =
    after.lowerOp (fun π' : after.Path => g (ULift.up 0, π')) π + g (ULift.up 1, π)
  rw [if_pos (rfl : (0 : Fin 2) = 0)]

private theorem qcs_lowerOp_up1 (b : Bool) (after : Tree H O q H)
    (g : (Tree.query b after).Path → W → ℂ) :
    (fun π : after.Path => (Tree.query b after).lowerOp g (ULift.up 1, π)) =
      after.lowerOp (fun π : after.Path => g (ULift.up 1, π)) := by
  funext π
  show after.lowerOp (fun π' : after.Path => g (ULift.up 1, π')) π +
      (if (1 : Fin 2) = 0 then g (ULift.up 1, π) else 0) =
    after.lowerOp (fun π' : after.Path => g (ULift.up 1, π')) π
  rw [if_neg qcs_fin_one_ne_zero, add_zero]

private theorem qcs_raiseOp_up0 (b : Bool) (after : Tree H O q H)
    (f : (Tree.query b after).Path → W → ℂ) :
    (fun π : after.Path => (Tree.query b after).raiseOp f (ULift.up 0, π)) =
      after.raiseOp (fun π : after.Path => f (ULift.up 0, π)) := by
  funext π
  show after.raiseOp (fun π' : after.Path => f (ULift.up 0, π')) π +
      (if (0 : Fin 2) = 1 then f (ULift.up 0, π) else 0) =
    after.raiseOp (fun π' : after.Path => f (ULift.up 0, π')) π
  rw [if_neg qcs_fin_zero_ne_one, add_zero]

private theorem qcs_raiseOp_up1 (b : Bool) (after : Tree H O q H)
    (f : (Tree.query b after).Path → W → ℂ) :
    (fun π : after.Path => (Tree.query b after).raiseOp f (ULift.up 1, π)) =
      after.raiseOp (fun π : after.Path => f (ULift.up 1, π)) +
        (fun π : after.Path => f (ULift.up 0, π)) := by
  funext π
  show after.raiseOp (fun π' : after.Path => f (ULift.up 1, π')) π +
      (if (1 : Fin 2) = 1 then f (ULift.up 0, π) else 0) =
    after.raiseOp (fun π' : after.Path => f (ULift.up 1, π')) π + f (ULift.up 0, π)
  rw [if_pos (rfl : (1 : Fin 2) = 1)]

private theorem qcs_tOp_up0 (b : Bool) (after : Tree H O q H)
    (g : (Tree.query b after).Path → W → ℂ) :
    (fun π : after.Path => (Tree.query b after).tOp g (ULift.up 0, π)) =
      after.tOp (fun π : after.Path => g (ULift.up 0, π)) := by
  funext π
  show after.tOp (fun π' : after.Path => g (ULift.up 0, π')) π +
      (if (0 : Fin 2) = 1 then after.lowerOp (fun π' : after.Path => g (ULift.up 0, π')) π
        else 0) =
    after.tOp (fun π' : after.Path => g (ULift.up 0, π')) π
  rw [if_neg qcs_fin_zero_ne_one, add_zero]

private theorem qcs_tOp_up1 (b : Bool) (after : Tree H O q H)
    (g : (Tree.query b after).Path → W → ℂ) :
    (fun π : after.Path => (Tree.query b after).tOp g (ULift.up 1, π)) =
      after.tOp (fun π : after.Path => g (ULift.up 1, π)) +
        after.lowerOp (fun π : after.Path => g (ULift.up 0, π)) := by
  funext π
  show after.tOp (fun π' : after.Path => g (ULift.up 1, π')) π +
      (if (1 : Fin 2) = 1 then after.lowerOp (fun π' : after.Path => g (ULift.up 0, π')) π
        else 0) =
    after.tOp (fun π' : after.Path => g (ULift.up 1, π')) π +
      after.lowerOp (fun π' : after.Path => g (ULift.up 0, π')) π
  rw [if_pos (rfl : (1 : Fin 2) = 1)]

private theorem qcs_tAdj_up0 (b : Bool) (after : Tree H O q H)
    (f : (Tree.query b after).Path → W → ℂ) :
    (fun π : after.Path => (Tree.query b after).tAdj f (ULift.up 0, π)) =
      after.tAdj (fun π : after.Path => f (ULift.up 0, π)) +
        after.raiseOp (fun π : after.Path => f (ULift.up 1, π)) := by
  funext π
  show after.tAdj (fun π' : after.Path => f (ULift.up 0, π')) π +
      (if (0 : Fin 2) = 0 then after.raiseOp (fun π' : after.Path => f (ULift.up 1, π')) π
        else 0) =
    after.tAdj (fun π' : after.Path => f (ULift.up 0, π')) π +
      after.raiseOp (fun π' : after.Path => f (ULift.up 1, π')) π
  rw [if_pos (rfl : (0 : Fin 2) = 0)]

private theorem qcs_tAdj_up1 (b : Bool) (after : Tree H O q H)
    (f : (Tree.query b after).Path → W → ℂ) :
    (fun π : after.Path => (Tree.query b after).tAdj f (ULift.up 1, π)) =
      after.tAdj (fun π : after.Path => f (ULift.up 1, π)) := by
  funext π
  show after.tAdj (fun π' : after.Path => f (ULift.up 1, π')) π +
      (if (1 : Fin 2) = 0 then after.raiseOp (fun π' : after.Path => f (ULift.up 1, π')) π
        else 0) =
    after.tAdj (fun π' : after.Path => f (ULift.up 1, π')) π
  rw [if_neg qcs_fin_one_ne_zero, add_zero]

section node
variable {C L : Type u} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L]

/-- The inner product over the paths of a `node` splits by the instrument outcome. -/
private theorem qcs_pinner_node {X : Type*} [Fintype X]
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → Tree H O q C)
    (f g : (Tree.node I next).Path → X → ℂ) :
    pinner f g = ∑ l, pinner (fun π : (next l).Path => f (Sigma.mk l π))
      (fun π : (next l).Path => g (Sigma.mk l π)) := by
  show ∑ π, star (f π) ⬝ᵥ g π = _
  exact Tree.sum_path_node I next _

private theorem qcs_lowerOp_node (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (g : (Tree.node I next).Path → W → ℂ) (l : L) :
    (fun π : (next l).Path => (Tree.node I next).lowerOp g (Sigma.mk l π)) =
      (next l).lowerOp (fun π : (next l).Path => g (Sigma.mk l π)) :=
  funext fun π => Tree.lowerOp_node I next g l π

private theorem qcs_raiseOp_node (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (g : (Tree.node I next).Path → W → ℂ) (l : L) :
    (fun π : (next l).Path => (Tree.node I next).raiseOp g (Sigma.mk l π)) =
      (next l).raiseOp (fun π : (next l).Path => g (Sigma.mk l π)) :=
  funext fun π => Tree.raiseOp_node I next g l π

private theorem qcs_tOp_node (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (g : (Tree.node I next).Path → W → ℂ) (l : L) :
    (fun π : (next l).Path => (Tree.node I next).tOp g (Sigma.mk l π)) =
      (next l).tOp (fun π : (next l).Path => g (Sigma.mk l π)) :=
  funext fun π => Tree.tOp_node I next g l π

private theorem qcs_tAdj_node (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (g : (Tree.node I next).Path → W → ℂ) (l : L) :
    (fun π : (next l).Path => (Tree.node I next).tAdj g (Sigma.mk l π)) =
      (next l).tAdj (fun π : (next l).Path => g (Sigma.mk l π)) :=
  funext fun π => Tree.tAdj_node I next g l π

end node

/-- `∑_t W_t` commutes with fibre matrices. -/
private theorem qcs_lowerOp_fib {X Y : Type v} [Fintype X] [Fintype Y] (tree : Tree H O q B)
    (A : Matrix X Y ℂ) (f : tree.Path → Y → ℂ) :
    tree.lowerOp (fib A f) = fib A (tree.lowerOp f) := by
  induction tree with
  | stop after =>
    funext π
    exact (Matrix.mulVec_zero A).symm
  | query b after ih =>
    funext p
    obtain ⟨j, π⟩ := p
    show after.lowerOp (fib A (fun π' : after.Path => f (j, π'))) π +
        (if j.down = 0 then A *ᵥ f (ULift.up 1, π) else 0) =
      A *ᵥ (after.lowerOp (fun π' : after.Path => f (j, π')) π +
        if j.down = 0 then f (ULift.up 1, π) else 0)
    rw [ih, qcs_mulVec_add_ite]
    all_goals rfl
  | node I next ih =>
    funext p
    obtain ⟨l, π⟩ := p
    show (next l).lowerOp (fib A (fun π' : (next l).Path => f (Sigma.mk l π'))) π =
      A *ᵥ (next l).lowerOp (fun π' : (next l).Path => f (Sigma.mk l π')) π
    rw [ih l]
    all_goals rfl

/-- `∑_t W_t†` commutes with fibre matrices. -/
private theorem qcs_raiseOp_fib {X Y : Type v} [Fintype X] [Fintype Y] (tree : Tree H O q B)
    (A : Matrix X Y ℂ) (f : tree.Path → Y → ℂ) :
    tree.raiseOp (fib A f) = fib A (tree.raiseOp f) := by
  induction tree with
  | stop after =>
    funext π
    exact (Matrix.mulVec_zero A).symm
  | query b after ih =>
    funext p
    obtain ⟨j, π⟩ := p
    show after.raiseOp (fib A (fun π' : after.Path => f (j, π'))) π +
        (if j.down = 1 then A *ᵥ f (ULift.up 0, π) else 0) =
      A *ᵥ (after.raiseOp (fun π' : after.Path => f (j, π')) π +
        if j.down = 1 then f (ULift.up 0, π) else 0)
    rw [ih, qcs_mulVec_add_ite]
    all_goals rfl
  | node I next ih =>
    funext p
    obtain ⟨l, π⟩ := p
    show (next l).raiseOp (fib A (fun π' : (next l).Path => f (Sigma.mk l π'))) π =
      A *ᵥ (next l).raiseOp (fun π' : (next l).Path => f (Sigma.mk l π')) π
    rw [ih l]
    all_goals rfl

end qcs_helpers

/-- `(∑_t W_t)† = ∑_t W_t†`. -/
theorem Tree.pinner_lowerOp [Fintype W] (tree : Tree H O q B) (f g : tree.Path → W → ℂ) :
    pinner f (tree.lowerOp g) = pinner (tree.raiseOp f) g := by
  induction tree with
  | stop after =>
    show ∑ π, star (f π) ⬝ᵥ (0 : W → ℂ) = ∑ π, star (0 : W → ℂ) ⬝ᵥ g π
    simp only [dotProduct_zero, star_zero, zero_dotProduct, Finset.sum_const_zero]
  | query b after ih =>
    rw [qcs_pinner_query, qcs_pinner_query, qcs_lowerOp_up0, qcs_lowerOp_up1, qcs_raiseOp_up0,
      qcs_raiseOp_up1, pinner_add_right, pinner_add_left, ih, ih]
    ring
  | node I next ih =>
    rw [qcs_pinner_node, qcs_pinner_node]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [qcs_lowerOp_node, qcs_raiseOp_node]
    exact ih l _ _

/-- `T† = tAdj`. -/
theorem Tree.pinner_tOp [Fintype W] (tree : Tree H O q B) (f g : tree.Path → W → ℂ) :
    pinner f (tree.tOp g) = pinner (tree.tAdj f) g := by
  induction tree with
  | stop after =>
    show ∑ π, star (f π) ⬝ᵥ (0 : W → ℂ) = ∑ π, star (0 : W → ℂ) ⬝ᵥ g π
    simp only [dotProduct_zero, star_zero, zero_dotProduct, Finset.sum_const_zero]
  | query b after ih =>
    rw [qcs_pinner_query, qcs_pinner_query, qcs_tOp_up0, qcs_tOp_up1, qcs_tAdj_up0,
      qcs_tAdj_up1, pinner_add_right, pinner_add_left, ih, ih, Tree.pinner_lowerOp]
    ring
  | node I next ih =>
    rw [qcs_pinner_node, qcs_pinner_node]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [qcs_tOp_node, qcs_tAdj_node]
    exact ih l _ _

/-- `T` commutes with matrices acting on the fibre. -/
theorem Tree.tOp_fib {X Y : Type v} [Fintype X] [Fintype Y] (tree : Tree H O q B)
    (A : Matrix X Y ℂ) (f : tree.Path → Y → ℂ) : tree.tOp (fib A f) = fib A (tree.tOp f) := by
  induction tree with
  | stop after =>
    funext π
    exact (Matrix.mulVec_zero A).symm
  | query b after ih =>
    funext p
    obtain ⟨j, π⟩ := p
    show after.tOp (fib A (fun π' : after.Path => f (j, π'))) π +
        (if j.down = 1 then after.lowerOp (fib A (fun π' : after.Path => f (ULift.up 0, π'))) π
          else 0) =
      A *ᵥ (after.tOp (fun π' : after.Path => f (j, π')) π +
        if j.down = 1 then after.lowerOp (fun π' : after.Path => f (ULift.up 0, π')) π else 0)
    rw [ih, qcs_lowerOp_fib, qcs_mulVec_add_ite]
    all_goals rfl
  | node I next ih =>
    funext p
    obtain ⟨l, π⟩ := p
    show (next l).tOp (fib A (fun π' : (next l).Path => f (Sigma.mk l π'))) π =
      A *ᵥ (next l).tOp (fun π' : (next l).Path => f (Sigma.mk l π')) π
    rw [ih l]
    all_goals rfl

/-- `T†` commutes with matrices acting on the fibre. -/
theorem Tree.tAdj_fib {X Y : Type v} [Fintype X] [Fintype Y] (tree : Tree H O q B)
    (A : Matrix X Y ℂ) (f : tree.Path → Y → ℂ) : tree.tAdj (fib A f) = fib A (tree.tAdj f) := by
  induction tree with
  | stop after =>
    funext π
    exact (Matrix.mulVec_zero A).symm
  | query b after ih =>
    funext p
    obtain ⟨j, π⟩ := p
    show after.tAdj (fib A (fun π' : after.Path => f (j, π'))) π +
        (if j.down = 0 then after.raiseOp (fib A (fun π' : after.Path => f (ULift.up 1, π'))) π
          else 0) =
      A *ᵥ (after.tAdj (fun π' : after.Path => f (j, π')) π +
        if j.down = 0 then after.raiseOp (fun π' : after.Path => f (ULift.up 1, π')) π else 0)
    rw [ih, qcs_raiseOp_fib, qcs_mulVec_add_ite]
    all_goals rfl
  | node I next ih =>
    funext p
    obtain ⟨l, π⟩ := p
    show (next l).tAdj (fib A (fun π' : (next l).Path => f (Sigma.mk l π'))) π =
      A *ᵥ (next l).tAdj (fun π' : (next l).Path => f (Sigma.mk l π')) π
    rw [ih l]
    all_goals rfl

/-- **The final identity of the proof** ("Subtracting the zero inner product therefore gives
...").  For a Hermitian fibre matrix `P` commuting with `Y` and `⟨f, T h⟩ = 0`:
`⟨f, Y T f⟩ = ⟨T† f, Y P f - P h⟩ - ⟨(1 - P) f, T h⟩ + ⟨(1 - P) f, Y T f⟩`.
(In the application `Y = X_C`, `P` projects the target onto `|0⟩`, `f = v₀`, `h = v₁'(0)`.) -/
theorem Tree.chain_identity {X : Type v} [Fintype X] [DecidableEq X] (tree : Tree H O q B)
    (Y P : Matrix X X ℂ) (hP : Pᴴ = P) (hYP : Y * P = P * Y) (f h : tree.Path → X → ℂ)
    (hfh : pinner f (tree.tOp h) = 0) :
    pinner f (fib Y (tree.tOp f)) =
      pinner (tree.tAdj f) (fib Y (fib P f) - fib P h) - pinner (fib (1 - P) f) (tree.tOp h) +
        pinner (fib (1 - P) f) (fib Y (tree.tOp f)) := by
  have hP1 : (1 - P)ᴴ = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP]
  have t1 : pinner (tree.tAdj f) (fib Y (fib P f) - fib P h) =
      pinner f (fib Y (fib P (tree.tOp f))) - pinner f (fib P (tree.tOp h)) := by
    rw [pinner_sub_right, ← Tree.pinner_tOp, ← Tree.pinner_tOp, Tree.tOp_fib, Tree.tOp_fib,
      Tree.tOp_fib]
  have t2 : pinner (fib (1 - P) f) (tree.tOp h) = -pinner f (fib P (tree.tOp h)) := by
    rw [pinner_fib, hP1, qcs_fib_sub, qcs_fib_one, pinner_sub_right, hfh, zero_sub]
  have t3 : pinner (fib (1 - P) f) (fib Y (tree.tOp f)) =
      pinner f (fib Y (tree.tOp f)) - pinner f (fib P (fib Y (tree.tOp f))) := by
    rw [pinner_fib, hP1, qcs_fib_sub, qcs_fib_one, pinner_sub_right]
  have t4 : fib Y (fib P (tree.tOp f)) = fib P (fib Y (tree.tOp f)) := by
    rw [fib_fib, fib_fib, hYP]
  rw [t1, t2, t3, t4]
  ring

end
end ICO.BudgetQueryTree
