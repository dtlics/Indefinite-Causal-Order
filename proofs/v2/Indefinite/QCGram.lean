import Indefinite.QCAnalysis
import Indefinite.QCRepOp
import Indefinite.QCShift

/-!
# Proposition 8: environment Gram matrices and their coefficients

Blueprint module for the proof of Proposition 8 (`Indefinite.qubit_cubic_lower_bound`).

"Give the two environment states overlap `r e^{iφ}` ... In the circuit, each environment is
untouched after its call, so we can insert its Gram matrix `I + r(e^{iφ} W + e^{-iφ} W†)` at the
end."  For the Gram matrix `G = [[1, α], [β, 1]]` on every oracle bit:

* `gramForm α β f g = ∑_{π ~ π'} ∏_t G_{π_t π'_t} ⟨f π, g π'⟩` (pairs of paths with the same
  classical record), defined by recursion on the tree;
* `coef a b f g` : the coefficient of `α^a β^b` (`a` positions with bits `(0,1)`, `b` positions
  with bits `(1,0)`);
* `gram_identity` : the path sum of a circuit whose Kraus pair is a mixture `Ko'_j = ∑_k c_{kj} Ko_k`
  is the `gramForm` of the Gram matrix `G_{kk'} = ∑_j c̄_{kj} c_{k'j}`;
* `phase_average` : averaging over `α = r ω^k`, `β = r ω̄^k` keeps `∑_a r^{2a} coef a a`;
* `coef_one_one` : "the quadratic coefficient ... is `⟨v₀|X_C T|v₀⟩ + c.c.`", here
  `coef 1 1 f g = ⟨f, T g⟩ + ⟨T f, g⟩`.
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace ICO.BudgetQueryTree
noncomputable section
universe u v

open Indefinite

variable {H O : Type u} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]
variable {W : Type v} [Fintype W]

/-- The form of the environment Gram matrix `[[1, α], [β, 1]]` on every oracle bit. -/
def Tree.gramForm (α β : ℂ) {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B]
    (tree : Tree H O q B) : (tree.Path → W → ℂ) → (tree.Path → W → ℂ) → ℂ := by
  induction tree with
  | @stop q B _ _ after => exact fun f g => ∑ k : B × O, star (f k) ⬝ᵥ g k
  | query b after ih =>
      exact fun f g =>
        (∑ j : ULift.{u} (Fin 2), ih (fun π => f (j, π)) (fun π => g (j, π))) +
          α * ih (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 1, π)) +
          β * ih (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 0, π))
  | @node q B C L _ _ _ _ _ _ I next ih =>
      exact fun f g => ∑ l : L, ih l (fun π => f (Sigma.mk l π)) (fun π => g (Sigma.mk l π))

/-- The coefficient of `α^a β^b` in `gramForm α β`. -/
def Tree.coef {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B] (tree : Tree H O q B) :
    ℕ → ℕ → (tree.Path → W → ℂ) → (tree.Path → W → ℂ) → ℂ := by
  induction tree with
  | @stop q B _ _ after =>
      exact fun a b f g => if a = 0 ∧ b = 0 then ∑ k : B × O, star (f k) ⬝ᵥ g k else 0
  | query s after ih =>
      exact fun a b f g =>
        (∑ j : ULift.{u} (Fin 2), ih a b (fun π => f (j, π)) (fun π => g (j, π))) +
          (if 1 ≤ a then ih (a - 1) b (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 1, π))
            else 0) +
          (if 1 ≤ b then ih a (b - 1) (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 0, π))
            else 0)
  | @node q B C L _ _ _ _ _ _ I next ih =>
      exact fun a b f g =>
        ∑ l : L, ih l a b (fun π => f (Sigma.mk l π)) (fun π => g (Sigma.mk l π))

/-! ### Unfolding lemmas -/

section unfold
variable {q : ℕ} {B C L : Type u} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype L] [DecidableEq L]

theorem Tree.gramForm_stop (α β : ℂ) (after : Channel B O)
    (f g : (Tree.stop after : Tree H O q B).Path → W → ℂ) :
    (Tree.stop after : Tree H O q B).gramForm α β f g = ∑ k : B × O, star (f k) ⬝ᵥ g k := rfl

theorem Tree.gramForm_query (α β : ℂ) (b : Bool) (after : Tree H O q H)
    (f g : (Tree.query b after).Path → W → ℂ) :
    (Tree.query b after).gramForm α β f g =
      (∑ j : ULift.{u} (Fin 2), after.gramForm α β (fun π => f (j, π)) (fun π => g (j, π))) +
        α * after.gramForm α β (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 1, π)) +
        β * after.gramForm α β (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 0, π)) := rfl

theorem Tree.gramForm_node (α β : ℂ) (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (f g : (Tree.node I next).Path → W → ℂ) :
    (Tree.node I next).gramForm α β f g =
      ∑ l : L, (next l).gramForm α β (fun π => f (Sigma.mk l π)) (fun π => g (Sigma.mk l π)) :=
  rfl

theorem Tree.coef_stop (a b : ℕ) (after : Channel B O)
    (f g : (Tree.stop after : Tree H O q B).Path → W → ℂ) :
    (Tree.stop after : Tree H O q B).coef a b f g =
      if a = 0 ∧ b = 0 then ∑ k : B × O, star (f k) ⬝ᵥ g k else 0 := rfl

theorem Tree.coef_query (a b : ℕ) (s : Bool) (after : Tree H O q H)
    (f g : (Tree.query s after).Path → W → ℂ) :
    (Tree.query s after).coef a b f g =
      (∑ j : ULift.{u} (Fin 2), after.coef a b (fun π => f (j, π)) (fun π => g (j, π))) +
        (if 1 ≤ a then after.coef (a - 1) b (fun π => f (ULift.up 0, π))
          (fun π => g (ULift.up 1, π)) else 0) +
        (if 1 ≤ b then after.coef a (b - 1) (fun π => f (ULift.up 1, π))
          (fun π => g (ULift.up 0, π)) else 0) := rfl

theorem Tree.coef_node (a b : ℕ) (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (f g : (Tree.node I next).Path → W → ℂ) :
    (Tree.node I next).coef a b f g =
      ∑ l : L, (next l).coef a b (fun π => f (Sigma.mk l π)) (fun π => g (Sigma.mk l π)) := rfl

end unfold

variable {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B]

/-! ### Private helpers

Slices of path families at the first oracle bit (`query`) or the first instrument outcome
(`node`), sesquilinearity of `gramForm`, and the bookkeeping of the expansion in `α`, `β`. -/

section qcg_helpers

private theorem qcg_sum_ulift_two {M : Type*} [AddCommMonoid M] (F : ULift.{u} (Fin 2) → M) :
    ∑ j, F j = F (ULift.up 0) + F (ULift.up 1) := by
  rw [Fintype.sum_equiv Equiv.ulift F (fun i => F (ULift.up i)) (fun _ => rfl), Fin.sum_univ_two]

private theorem qcg_fin_one_ne_zero : ¬ ((1 : Fin 2) = 0) := by decide

private theorem qcg_fin_zero_ne_one : ¬ ((0 : Fin 2) = 1) := by decide

private theorem qcg_pinner_zero_right {P X : Type*} [Fintype P] [Fintype X] (f : P → X → ℂ) :
    pinner f (fun _ => (0 : X → ℂ)) = 0 := by
  simp only [pinner, dotProduct_zero, Finset.sum_const_zero]

private theorem qcg_pinner_zero_left {P X : Type*} [Fintype P] [Fintype X] (g : P → X → ℂ) :
    pinner (fun _ => (0 : X → ℂ)) g = 0 := by
  simp only [pinner, star_zero, zero_dotProduct, Finset.sum_const_zero]

/-- The inner product over the paths of a `query` splits by the first oracle bit. -/
private theorem qcg_pinner_query {X : Type*} [Fintype X] (s : Bool) (after : Tree H O q H)
    (f g : (Tree.query s after).Path → X → ℂ) :
    pinner f g =
      pinner (fun π : after.Path => f (ULift.up 0, π))
          (fun π : after.Path => g (ULift.up 0, π)) +
        pinner (fun π : after.Path => f (ULift.up 1, π))
          (fun π : after.Path => g (ULift.up 1, π)) := by
  show ∑ π, star (f π) ⬝ᵥ g π = _
  exact (Tree.sum_path_query s after _).trans (qcg_sum_ulift_two _)

/-- The inner product over the paths of a `node` splits by the instrument outcome. -/
private theorem qcg_pinner_node {C L : Type u} [Fintype C] [DecidableEq C] [Fintype L]
    [DecidableEq L] {X : Type*} [Fintype X]
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → Tree H O q C)
    (f g : (Tree.node I next).Path → X → ℂ) :
    pinner f g = ∑ l, pinner (fun π : (next l).Path => f (Sigma.mk l π))
      (fun π : (next l).Path => g (Sigma.mk l π)) := by
  show ∑ π, star (f π) ⬝ᵥ g π = _
  exact Tree.sum_path_node I next _

omit [Fintype W] in
private theorem qcg_lowerOp_up0 (s : Bool) (after : Tree H O q H)
    (g : (Tree.query s after).Path → W → ℂ) :
    (fun π : after.Path => (Tree.query s after).lowerOp g (ULift.up 0, π)) =
      after.lowerOp (fun π : after.Path => g (ULift.up 0, π)) +
        (fun π : after.Path => g (ULift.up 1, π)) := by
  funext π
  show after.lowerOp (fun π' : after.Path => g (ULift.up 0, π')) π +
      (if (0 : Fin 2) = 0 then g (ULift.up 1, π) else 0) =
    after.lowerOp (fun π' : after.Path => g (ULift.up 0, π')) π + g (ULift.up 1, π)
  rw [if_pos (rfl : (0 : Fin 2) = 0)]

omit [Fintype W] in
private theorem qcg_lowerOp_up1 (s : Bool) (after : Tree H O q H)
    (g : (Tree.query s after).Path → W → ℂ) :
    (fun π : after.Path => (Tree.query s after).lowerOp g (ULift.up 1, π)) =
      after.lowerOp (fun π : after.Path => g (ULift.up 1, π)) := by
  funext π
  show after.lowerOp (fun π' : after.Path => g (ULift.up 1, π')) π +
      (if (1 : Fin 2) = 0 then g (ULift.up 1, π) else 0) =
    after.lowerOp (fun π' : after.Path => g (ULift.up 1, π')) π
  rw [if_neg qcg_fin_one_ne_zero, add_zero]

omit [Fintype W] in
private theorem qcg_tOp_up0 (s : Bool) (after : Tree H O q H)
    (g : (Tree.query s after).Path → W → ℂ) :
    (fun π : after.Path => (Tree.query s after).tOp g (ULift.up 0, π)) =
      after.tOp (fun π : after.Path => g (ULift.up 0, π)) := by
  funext π
  show after.tOp (fun π' : after.Path => g (ULift.up 0, π')) π +
      (if (0 : Fin 2) = 1 then after.lowerOp (fun π' : after.Path => g (ULift.up 0, π')) π
        else 0) =
    after.tOp (fun π' : after.Path => g (ULift.up 0, π')) π
  rw [if_neg qcg_fin_zero_ne_one, add_zero]

omit [Fintype W] in
private theorem qcg_tOp_up1 (s : Bool) (after : Tree H O q H)
    (g : (Tree.query s after).Path → W → ℂ) :
    (fun π : after.Path => (Tree.query s after).tOp g (ULift.up 1, π)) =
      after.tOp (fun π : after.Path => g (ULift.up 1, π)) +
        after.lowerOp (fun π : after.Path => g (ULift.up 0, π)) := by
  funext π
  show after.tOp (fun π' : after.Path => g (ULift.up 1, π')) π +
      (if (1 : Fin 2) = 1 then after.lowerOp (fun π' : after.Path => g (ULift.up 0, π')) π
        else 0) =
    after.tOp (fun π' : after.Path => g (ULift.up 1, π')) π +
      after.lowerOp (fun π' : after.Path => g (ULift.up 0, π')) π
  rw [if_pos (rfl : (1 : Fin 2) = 1)]

omit [Fintype W] in
private theorem qcg_lowerOp_node {C L : Type u} [Fintype C] [DecidableEq C] [Fintype L]
    [DecidableEq L] (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (g : (Tree.node I next).Path → W → ℂ) (l : L) :
    (fun π : (next l).Path => (Tree.node I next).lowerOp g (Sigma.mk l π)) =
      (next l).lowerOp (fun π : (next l).Path => g (Sigma.mk l π)) :=
  funext fun π => Tree.lowerOp_node I next g l π

omit [Fintype W] in
private theorem qcg_tOp_node {C L : Type u} [Fintype C] [DecidableEq C] [Fintype L]
    [DecidableEq L] (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (g : (Tree.node I next).Path → W → ℂ) (l : L) :
    (fun π : (next l).Path => (Tree.node I next).tOp g (Sigma.mk l π)) =
      (next l).tOp (fun π : (next l).Path => g (Sigma.mk l π)) :=
  funext fun π => Tree.tOp_node I next g l π

/-- The path vectors of a `query`, sliced at the first oracle bit. -/
private theorem qcg_pv_query (K : Fin 2 → CMatrix H) (s : Bool) (after : Tree H O q H)
    (v : H → ℂ) (j : Fin 2) :
    (fun π : after.Path => (Tree.query s after).pv K v (ULift.up j, π)) =
      after.pv K (K j *ᵥ v) := by
  funext π
  show (after.pathOp K π * K j) *ᵥ v = after.pathOp K π *ᵥ (K j *ᵥ v)
  rw [Matrix.mulVec_mulVec v (after.pathOp K π) (K j)]

private theorem qcg_fib_pv_query (Y : Matrix O O ℂ) (K : Fin 2 → CMatrix H) (s : Bool)
    (after : Tree H O q H) (v : H → ℂ) (j : Fin 2) :
    (fun π : after.Path => fib Y ((Tree.query s after).pv K v) (ULift.up j, π)) =
      fib Y (after.pv K (K j *ᵥ v)) := by
  funext π
  show Y *ᵥ ((after.pathOp K π * K j) *ᵥ v) = Y *ᵥ (after.pathOp K π *ᵥ (K j *ᵥ v))
  rw [Matrix.mulVec_mulVec v (after.pathOp K π) (K j)]

/-- The path vectors of a `node`, sliced at the instrument outcome. -/
private theorem qcg_pv_node {C L : Type u} [Fintype C] [DecidableEq C] [Fintype L]
    [DecidableEq L] (K : Fin 2 → CMatrix H) (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (v : B → ℂ) (l : L) :
    (fun π : (next l).Path => (Tree.node I next).pv K v (Sigma.mk l π)) =
      (next l).pv K (I.op l *ᵥ v) := by
  funext π
  show ((next l).pathOp K π * I.op l) *ᵥ v = (next l).pathOp K π *ᵥ (I.op l *ᵥ v)
  rw [Matrix.mulVec_mulVec v ((next l).pathOp K π) (I.op l)]

private theorem qcg_fib_pv_node {C L : Type u} [Fintype C] [DecidableEq C] [Fintype L]
    [DecidableEq L] (Y : Matrix O O ℂ) (K : Fin 2 → CMatrix H)
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → Tree H O q C) (v : B → ℂ)
    (l : L) :
    (fun π : (next l).Path => fib Y ((Tree.node I next).pv K v) (Sigma.mk l π)) =
      fib Y ((next l).pv K (I.op l *ᵥ v)) := by
  funext π
  show Y *ᵥ (((next l).pathOp K π * I.op l) *ᵥ v) =
    Y *ᵥ ((next l).pathOp K π *ᵥ (I.op l *ᵥ v))
  rw [Matrix.mulVec_mulVec v ((next l).pathOp K π) (I.op l)]

/-- `gramForm` is conjugate-linear in its first slot. -/
private theorem qcg_gramForm_lin_left (α β : ℂ) (tree : Tree H O q B) (a b : ℂ) :
    ∀ f1 f2 g : tree.Path → W → ℂ,
      tree.gramForm α β (fun p => a • f1 p + b • f2 p) g =
        star a * tree.gramForm α β f1 g + star b * tree.gramForm α β f2 g := by
  induction tree with
  | stop after =>
    intro f1 f2 g
    simp only [Tree.gramForm_stop, star_add, star_smul, add_dotProduct, smul_dotProduct,
      smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
  | query s after ih =>
    intro f1 f2 g
    simp only [Tree.gramForm_query, ih, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  | node I next ih =>
    intro f1 f2 g
    simp only [Tree.gramForm_node, ih, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- `gramForm` is linear in its second slot. -/
private theorem qcg_gramForm_lin_right (α β : ℂ) (tree : Tree H O q B) (a b : ℂ) :
    ∀ f g1 g2 : tree.Path → W → ℂ,
      tree.gramForm α β f (fun p => a • g1 p + b • g2 p) =
        a * tree.gramForm α β f g1 + b * tree.gramForm α β f g2 := by
  induction tree with
  | stop after =>
    intro f g1 g2
    simp only [Tree.gramForm_stop, dotProduct_add, dotProduct_smul, smul_eq_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
  | query s after ih =>
    intro f g1 g2
    simp only [Tree.gramForm_query, ih, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  | node I next ih =>
    intro f g1 g2
    simp only [Tree.gramForm_node, ih, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Sesquilinearity of `(u, v) ↦ gramForm (pv u) (Y pv v)` on two-term combinations. -/
private theorem qcg_gramForm_pv_lin (α β : ℂ) (Ko : Fin 2 → CMatrix H) (Y : Matrix O O ℂ)
    (tree : Tree H O q B) (a1 b1 a2 b2 : ℂ) (u0 u1 v0 v1 : B → ℂ) :
    tree.gramForm α β (tree.pv Ko (a1 • u0 + b1 • u1))
        (fib Y (tree.pv Ko (a2 • v0 + b2 • v1))) =
      star a1 * (a2 * tree.gramForm α β (tree.pv Ko u0) (fib Y (tree.pv Ko v0)) +
          b2 * tree.gramForm α β (tree.pv Ko u0) (fib Y (tree.pv Ko v1))) +
        star b1 * (a2 * tree.gramForm α β (tree.pv Ko u1) (fib Y (tree.pv Ko v0)) +
          b2 * tree.gramForm α β (tree.pv Ko u1) (fib Y (tree.pv Ko v1))) := by
  have e1 : tree.pv Ko (a1 • u0 + b1 • u1) =
      fun π => a1 • tree.pv Ko u0 π + b1 • tree.pv Ko u1 π := by
    funext π
    show tree.pathOp Ko π *ᵥ (a1 • u0 + b1 • u1) =
      a1 • (tree.pathOp Ko π *ᵥ u0) + b1 • (tree.pathOp Ko π *ᵥ u1)
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
  have e2 : fib Y (tree.pv Ko (a2 • v0 + b2 • v1)) =
      fun π => a2 • fib Y (tree.pv Ko v0) π + b2 • fib Y (tree.pv Ko v1) π := by
    funext π
    show Y *ᵥ (tree.pathOp Ko π *ᵥ (a2 • v0 + b2 • v1)) =
      a2 • (Y *ᵥ (tree.pathOp Ko π *ᵥ v0)) + b2 • (Y *ᵥ (tree.pathOp Ko π *ᵥ v1))
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [e2, e1, qcg_gramForm_lin_left, qcg_gramForm_lin_right, qcg_gramForm_lin_right]

/-- The scalar identity behind `gram_identity` at a query: the Gram entries
`G_{kk'} = ∑_j c̄_{kj} c_{k'j}`. -/
private theorem qcg_gram_alg (c : Fin 2 → Fin 2 → ℂ) (α β F00 F01 F10 F11 : ℂ)
    (h00 : ∑ j, star (c 0 j) * c 0 j = 1) (h11 : ∑ j, star (c 1 j) * c 1 j = 1)
    (hα : ∑ j, star (c 0 j) * c 1 j = α) (hβ : ∑ j, star (c 1 j) * c 0 j = β) :
    star (c 0 0) * (c 0 0 * F00 + c 1 0 * F01) + star (c 1 0) * (c 0 0 * F10 + c 1 0 * F11) +
        (star (c 0 1) * (c 0 1 * F00 + c 1 1 * F01) +
          star (c 1 1) * (c 0 1 * F10 + c 1 1 * F11)) =
      F00 + F11 + α * F01 + β * F10 := by
  rw [Fin.sum_univ_two] at h00 h11 hα hβ
  subst hα hβ
  linear_combination F00 * h00 + F11 * h11

private theorem qcg_gram_identity_aux (Ko Ko' : Fin 2 → CMatrix H) (c : Fin 2 → Fin 2 → ℂ)
    (hc : ∀ j, Ko' j = ∑ k, c k j • Ko k)
    (h00 : ∑ j, star (c 0 j) * c 0 j = 1) (h11 : ∑ j, star (c 1 j) * c 1 j = 1)
    (α β : ℂ) (hα : ∑ j, star (c 0 j) * c 1 j = α) (hβ : ∑ j, star (c 1 j) * c 0 j = β)
    (Y : Matrix O O ℂ) (tree : Tree H O q B) :
    ∀ φ ψ : B → ℂ, pinner (tree.pv Ko' φ) (fib Y (tree.pv Ko' ψ)) =
      tree.gramForm α β (tree.pv Ko φ) (fib Y (tree.pv Ko ψ)) := by
  have hKv : ∀ (j : Fin 2) (v : H → ℂ),
      Ko' j *ᵥ v = c 0 j • (Ko 0 *ᵥ v) + c 1 j • (Ko 1 *ᵥ v) := by
    intro j v
    rw [hc j, Fin.sum_univ_two, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  induction tree with
  | stop after =>
    intro φ ψ
    rfl
  | query s after ih =>
    intro φ ψ
    rw [qcg_pinner_query, Tree.gramForm_query, qcg_sum_ulift_two,
      qcg_pv_query Ko' s after φ 0, qcg_pv_query Ko' s after φ 1,
      qcg_fib_pv_query Y Ko' s after ψ 0, qcg_fib_pv_query Y Ko' s after ψ 1,
      qcg_pv_query Ko s after φ 0, qcg_pv_query Ko s after φ 1,
      qcg_fib_pv_query Y Ko s after ψ 0, qcg_fib_pv_query Y Ko s after ψ 1,
      ih (Ko' 0 *ᵥ φ) (Ko' 0 *ᵥ ψ), ih (Ko' 1 *ᵥ φ) (Ko' 1 *ᵥ ψ),
      hKv 0 φ, hKv 1 φ, hKv 0 ψ, hKv 1 ψ, qcg_gramForm_pv_lin, qcg_gramForm_pv_lin]
    exact qcg_gram_alg c α β _ _ _ _ h00 h11 hα hβ
  | node I next ih =>
    intro φ ψ
    rw [qcg_pinner_node, Tree.gramForm_node]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [qcg_pv_node Ko' I next φ l, qcg_fib_pv_node Y Ko' I next ψ l,
      qcg_pv_node Ko I next φ l, qcg_fib_pv_node Y Ko I next ψ l]
    exact ih l _ _

/-- Shifting the exponent of `α` (the coefficients with bits `(0,1)` at the first query). -/
private theorem qcg_sum_shift_left (n1 n2 : ℕ) (α β : ℂ) (C : ℕ → ℕ → ℂ) :
    ∑ a ∈ Finset.range (n1 + 1), ∑ b ∈ Finset.range n2,
        α ^ a * β ^ b * (if 1 ≤ a then C (a - 1) b else 0) =
      α * ∑ a ∈ Finset.range n1, ∑ b ∈ Finset.range n2, α ^ a * β ^ b * C a b := by
  rw [Finset.sum_range_succ']
  have h0 : ∑ b ∈ Finset.range n2, α ^ 0 * β ^ b * (if 1 ≤ 0 then C (0 - 1) b else 0) = 0 :=
    Finset.sum_eq_zero (fun b _ => by simp)
  rw [h0, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [if_pos (Nat.le_add_left 1 a), Nat.add_sub_cancel]
  ring

/-- Shifting the exponent of `β` (the coefficients with bits `(1,0)` at the first query). -/
private theorem qcg_sum_shift_right (n1 n2 : ℕ) (α β : ℂ) (C : ℕ → ℕ → ℂ) :
    ∑ a ∈ Finset.range n1, ∑ b ∈ Finset.range (n2 + 1),
        α ^ a * β ^ b * (if 1 ≤ b then C a (b - 1) else 0) =
      β * ∑ a ∈ Finset.range n1, ∑ b ∈ Finset.range n2, α ^ a * β ^ b * C a b := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_range_succ', Finset.mul_sum]
  have h0 : α ^ a * β ^ 0 * (if 1 ≤ 0 then C a (0 - 1) else 0) = 0 := by simp
  rw [h0, add_zero]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [if_pos (Nat.le_add_left 1 b), Nat.add_sub_cancel]
  ring

/-- The expansion of `gramForm` over any box of exponents containing `[0, q]²`. -/
private theorem qcg_gramForm_expand_aux (α β : ℂ) (tree : Tree H O q B) :
    ∀ n1 n2 : ℕ, q ≤ n1 → q ≤ n2 → ∀ f g : tree.Path → W → ℂ,
      tree.gramForm α β f g =
        ∑ a ∈ Finset.range (n1 + 1), ∑ b ∈ Finset.range (n2 + 1),
          α ^ a * β ^ b * tree.coef a b f g := by
  induction tree with
  | stop after =>
    intro n1 n2 _ _ f g
    rw [Tree.gramForm_stop]
    simp only [Tree.coef_stop]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp
  | query s after ih =>
    intro n1 n2 h1 h2 f g
    obtain ⟨m1, rfl⟩ : ∃ m1, n1 = m1 + 1 := ⟨n1 - 1, by omega⟩
    obtain ⟨m2, rfl⟩ : ∃ m2, n2 = m2 + 1 := ⟨n2 - 1, by omega⟩
    rw [Tree.gramForm_query, qcg_sum_ulift_two]
    simp only [Tree.coef_query, qcg_sum_ulift_two, mul_add, Finset.sum_add_distrib]
    rw [qcg_sum_shift_left (m1 + 1) (m2 + 1 + 1) α β
        (fun a b => after.coef a b (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 1, π))),
      qcg_sum_shift_right (m1 + 1 + 1) (m2 + 1) α β
        (fun a b => after.coef a b (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 0, π))),
      ih (m1 + 1) (m2 + 1) (by omega) (by omega) (fun π => f (ULift.up 0, π))
        (fun π => g (ULift.up 0, π)),
      ih (m1 + 1) (m2 + 1) (by omega) (by omega) (fun π => f (ULift.up 1, π))
        (fun π => g (ULift.up 1, π)),
      ih m1 (m2 + 1) (by omega) (by omega) (fun π => f (ULift.up 0, π))
        (fun π => g (ULift.up 1, π)),
      ih (m1 + 1) m2 (by omega) (by omega) (fun π => f (ULift.up 1, π))
        (fun π => g (ULift.up 0, π))]
  | node I next ih =>
    intro n1 n2 h1 h2 f g
    rw [Tree.gramForm_node]
    calc ∑ l, (next l).gramForm α β (fun π => f (Sigma.mk l π)) (fun π => g (Sigma.mk l π))
        = ∑ l, ∑ a ∈ Finset.range (n1 + 1), ∑ b ∈ Finset.range (n2 + 1),
            α ^ a * β ^ b *
              (next l).coef a b (fun π => f (Sigma.mk l π)) (fun π => g (Sigma.mk l π)) :=
          Finset.sum_congr rfl (fun l _ => ih l n1 n2 h1 h2 _ _)
      _ = ∑ a ∈ Finset.range (n1 + 1), ∑ l, ∑ b ∈ Finset.range (n2 + 1),
            α ^ a * β ^ b *
              (next l).coef a b (fun π => f (Sigma.mk l π)) (fun π => g (Sigma.mk l π)) :=
          Finset.sum_comm
      _ = ∑ a ∈ Finset.range (n1 + 1), ∑ b ∈ Finset.range (n2 + 1), ∑ l,
            α ^ a * β ^ b *
              (next l).coef a b (fun π => f (Sigma.mk l π)) (fun π => g (Sigma.mk l π)) :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = _ := by simp only [Tree.coef_node, Finset.mul_sum]

/-- A coefficient with more than `q` changed bits vanishes (all arguments universally
quantified, for the induction). -/
private theorem qcg_coef_eq_zero_aux (tree : Tree H O q B) :
    ∀ a b : ℕ, q < a + b → ∀ f g : tree.Path → W → ℂ, tree.coef a b f g = 0 := by
  induction tree with
  | stop after =>
    intro a b h f g
    have hab : ¬ (a = 0 ∧ b = 0) := by
      rintro ⟨rfl, rfl⟩
      exact absurd h (by omega)
    rw [Tree.coef_stop, if_neg hab]
  | query s after ih =>
    intro a b h f g
    have e1 : ∀ j : ULift.{u} (Fin 2),
        after.coef a b (fun π => f (j, π)) (fun π => g (j, π)) = 0 :=
      fun j => ih a b (by omega) _ _
    have e2 : (if 1 ≤ a then after.coef (a - 1) b (fun π => f (ULift.up 0, π))
        (fun π => g (ULift.up 1, π)) else 0) = 0 := by
      split_ifs with ha
      · exact ih (a - 1) b (by omega) _ _
      · rfl
    have e3 : (if 1 ≤ b then after.coef a (b - 1) (fun π => f (ULift.up 1, π))
        (fun π => g (ULift.up 0, π)) else 0) = 0 := by
      split_ifs with hb
      · exact ih a (b - 1) (by omega) _ _
      · rfl
    rw [Tree.coef_query, Finset.sum_eq_zero (fun j _ => e1 j), e2, e3, add_zero, add_zero]
  | node I next ih =>
    intro a b h f g
    rw [Tree.coef_node]
    exact Finset.sum_eq_zero (fun l _ => ih l a b h _ _)

end qcg_helpers

/-- A coefficient with more than `q` changed bits vanishes. -/
theorem Tree.coef_eq_zero_of_lt (tree : Tree H O q B) {a b : ℕ} (h : q < a + b)
    (f g : tree.Path → W → ℂ) : tree.coef a b f g = 0 := by
  exact qcg_coef_eq_zero_aux tree a b h f g

/-- Expansion of the Gram form in powers of `α` and `β`. -/
theorem Tree.gramForm_expand (α β : ℂ) (tree : Tree H O q B) (f g : tree.Path → W → ℂ) :
    tree.gramForm α β f g =
      ∑ a ∈ Finset.range (q + 1), ∑ b ∈ Finset.range (q + 1),
        α ^ a * β ^ b * tree.coef a b f g := by
  exact qcg_gramForm_expand_aux α β tree q q le_rfl le_rfl f g

/-- **Inserting the environment Gram matrix.**  If `Ko'_j = ∑_k c_{kj} Ko_k` with
`∑_j |c_{0j}|² = ∑_j |c_{1j}|² = 1`, then the path sum of the circuit with oracle `Ko'` is the
`gramForm` of `G_{kk'} = ∑_j c̄_{kj} c_{k'j}` evaluated on the circuit with oracle `Ko`. -/
theorem Tree.gram_identity (Ko Ko' : Fin 2 → CMatrix H) (c : Fin 2 → Fin 2 → ℂ)
    (hc : ∀ j, Ko' j = ∑ k, c k j • Ko k)
    (h00 : ∑ j, star (c 0 j) * c 0 j = 1) (h11 : ∑ j, star (c 1 j) * c 1 j = 1)
    (Y : Matrix O O ℂ) (tree : Tree H O q B) (φ ψ : B → ℂ) :
    pinner (tree.pv Ko' φ) (fib Y (tree.pv Ko' ψ)) =
      tree.gramForm (∑ j, star (c 0 j) * c 1 j) (∑ j, star (c 1 j) * c 0 j)
        (tree.pv Ko φ) (fib Y (tree.pv Ko ψ)) := by
  exact qcg_gram_identity_aux Ko Ko' c hc h00 h11 _ _ rfl rfl Y tree φ ψ

/-- **Phase average** ("Average over `φ`"): with `N > q` and `ω` a primitive `N`-th root of unity,
`∑_{k<N} gramForm (r ω^k) (r ω̄^k) = N ∑_a r^{2a} coef a a`. -/
theorem Tree.phase_average (tree : Tree H O q B) (f g : tree.Path → W → ℂ) {N : ℕ}
    (hN : q < N) {ω : ℂ} (hω : IsPrimitiveRoot ω N) (r : ℝ) :
    ∑ k ∈ Finset.range N, tree.gramForm ((r : ℂ) * ω ^ k) ((r : ℂ) * star ω ^ k) f g =
      (N : ℂ) * ∑ a ∈ Finset.range (q + 1), (r : ℂ) ^ (2 * a) * tree.coef a a f g := by
  calc ∑ k ∈ Finset.range N, tree.gramForm ((r : ℂ) * ω ^ k) ((r : ℂ) * star ω ^ k) f g
      = ∑ k ∈ Finset.range N, ∑ a ∈ Finset.range (q + 1), ∑ b ∈ Finset.range (q + 1),
          tree.coef a b f g * ((r : ℂ) * ω ^ k) ^ a * ((r : ℂ) * star ω ^ k) ^ b := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Tree.gramForm_expand]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        ring
    _ = (N : ℂ) * ∑ a ∈ Finset.range (q + 1), tree.coef a a f g * (r : ℂ) ^ (2 * a) :=
        qc_phase_filter hN hω r (fun a b => tree.coef a b f g)
    _ = (N : ℂ) * ∑ a ∈ Finset.range (q + 1), (r : ℂ) ^ (2 * a) * tree.coef a a f g := by
        congr 1
        exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)

theorem Tree.coef_zero_zero (tree : Tree H O q B) (f g : tree.Path → W → ℂ) :
    tree.coef 0 0 f g = pinner f g := by
  induction tree with
  | stop after =>
    rw [Tree.coef_stop, if_pos (⟨rfl, rfl⟩ : (0 : ℕ) = 0 ∧ (0 : ℕ) = 0)]
    rfl
  | query s after ih =>
    rw [Tree.coef_query, qcg_sum_ulift_two, ih, ih, if_neg (by decide : ¬ (1 ≤ 0)),
      if_neg (by decide : ¬ (1 ≤ 0)), add_zero, add_zero, qcg_pinner_query]
  | node I next ih =>
    rw [Tree.coef_node, qcg_pinner_node]
    exact Finset.sum_congr rfl (fun l _ => ih l _ _)

theorem Tree.coef_one_zero (tree : Tree H O q B) (f g : tree.Path → W → ℂ) :
    tree.coef 1 0 f g = pinner f (tree.lowerOp g) := by
  induction tree with
  | stop after =>
    rw [Tree.coef_stop, if_neg (by decide : ¬ ((1 : ℕ) = 0 ∧ (0 : ℕ) = 0))]
    show (0 : ℂ) = pinner f (fun _ => (0 : W → ℂ))
    rw [qcg_pinner_zero_right]
  | query s after ih =>
    rw [Tree.coef_query, qcg_sum_ulift_two, ih, ih, if_pos (Nat.le_refl 1),
      if_neg (by decide : ¬ (1 ≤ 0)), Nat.sub_self, Tree.coef_zero_zero, qcg_pinner_query,
      qcg_lowerOp_up0 s after g, qcg_lowerOp_up1 s after g, pinner_add_right]
    ring
  | node I next ih =>
    rw [Tree.coef_node, qcg_pinner_node]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [qcg_lowerOp_node I next g l]
    exact ih l _ _

theorem Tree.coef_zero_one (tree : Tree H O q B) (f g : tree.Path → W → ℂ) :
    tree.coef 0 1 f g = pinner (tree.lowerOp f) g := by
  induction tree with
  | stop after =>
    rw [Tree.coef_stop, if_neg (by decide : ¬ ((0 : ℕ) = 0 ∧ (1 : ℕ) = 0))]
    show (0 : ℂ) = pinner (fun _ => (0 : W → ℂ)) g
    rw [qcg_pinner_zero_left]
  | query s after ih =>
    rw [Tree.coef_query, qcg_sum_ulift_two, ih, ih, if_neg (by decide : ¬ (1 ≤ 0)),
      if_pos (Nat.le_refl 1), Nat.sub_self, Tree.coef_zero_zero, qcg_pinner_query,
      qcg_lowerOp_up0 s after f, qcg_lowerOp_up1 s after f, pinner_add_left]
    ring
  | node I next ih =>
    rw [Tree.coef_node, qcg_pinner_node]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [qcg_lowerOp_node I next f l]
    exact ih l _ _

/-- **The quadratic coefficient** "is `2 Re⟨v₀|X_C T|v₀⟩`": `coef 1 1 f g = ⟨f, T g⟩ + ⟨T f, g⟩`. -/
theorem Tree.coef_one_one (tree : Tree H O q B) (f g : tree.Path → W → ℂ) :
    tree.coef 1 1 f g = pinner f (tree.tOp g) + pinner (tree.tOp f) g := by
  induction tree with
  | stop after =>
    rw [Tree.coef_stop, if_neg (by decide : ¬ ((1 : ℕ) = 0 ∧ (1 : ℕ) = 0))]
    show (0 : ℂ) = pinner f (fun _ => (0 : W → ℂ)) + pinner (fun _ => (0 : W → ℂ)) g
    rw [qcg_pinner_zero_right, qcg_pinner_zero_left, add_zero]
  | query s after ih =>
    rw [Tree.coef_query, qcg_sum_ulift_two, ih, ih, if_pos (Nat.le_refl 1),
      if_pos (Nat.le_refl 1), Nat.sub_self, Tree.coef_zero_one, Tree.coef_one_zero,
      qcg_pinner_query, qcg_pinner_query, qcg_tOp_up0 s after g, qcg_tOp_up1 s after g,
      qcg_tOp_up0 s after f, qcg_tOp_up1 s after f, pinner_add_right, pinner_add_left]
    ring
  | node I next ih =>
    rw [Tree.coef_node, qcg_pinner_node, qcg_pinner_node, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [qcg_tOp_node I next g l, qcg_tOp_node I next f l]
    exact ih l _ _

end
end ICO.BudgetQueryTree
