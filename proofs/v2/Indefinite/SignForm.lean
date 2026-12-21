import Indefinite.PathKraus

/-!
# The two path forms: all-ones and lexicographic sign

For vector-valued functions `f g : tree.Path → W → ℂ` on the paths of a tree:

* `tree.sameForm f g = ∑_{π ~ π'} ⟨f π, g π'⟩`, where `π ~ π'` means that the two paths agree on
  every instrument outcome and on the terminal Kraus index (the oracle bits may differ);
* `tree.twistForm f g = ∑_{π ~ π'} sgn(r - s) ⟨f π, g π'⟩`, where `r, s` are the oracle bit
  strings of `π, π'` read as binary integers with the earliest call first.

`twistForm` is the form of the operator `J_q` of the paper (`⟨r|J|s⟩ = sgn(r - s)`), restricted to
paths with the same classical record.  Both are defined by recursion on the tree.

Main facts, for an oracle Kraus pair `Ko` (`T = pathOp Ko`):
* `sameForm_pathOp` : `sameForm (T a) (T b) = ⟨a, b⟩` if `(Ko₀ + Ko₁)ᴴ (Ko₀ + Ko₁) = 1`;
* `twistForm_pathOp` : `twistForm (T a) (T b) = 0` if moreover `Ko₀ᴴ Ko₁ = Ko₁ᴴ Ko₀ = 0`;
* `twistForm_core` : `twistForm (T x) (∂_w T y) = ∑_π ⟨T_π x, ∂_u T_π y⟩` if `Ko₀ᴴ Ko₁ = Ko₁ᴴ Ko₀ = 0`
  and `Ko₀ᴴ Ko₀ + Ko₁ᴴ Ko₁ = 1`, where `∂_u` replaces one call by `(Z, Z)` and `∂_w` by `(Z, -Z)`
  (the vectors `u = |0⟩ + |1⟩`, `w = |0⟩ - |1⟩`);
* `twistForm_antisymm` : `J_q` is anti-Hermitian (for all `f, g`).
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace ICO.BudgetQueryTree
noncomputable section
universe u v

open Indefinite

variable {H O : Type u} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]
variable {W : Type v} [Fintype W]

/-- The all-ones form on oracle bits (equality on the classical record). -/
def Tree.sameForm {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B] (tree : Tree H O q B) :
    (tree.Path → W → ℂ) → (tree.Path → W → ℂ) → ℂ := by
  induction tree with
  | @stop q B _ _ after => exact fun f g => ∑ k : B × O, star (f k) ⬝ᵥ g k
  | query b after ih =>
      exact fun f g => ih (fun π => ∑ j : ULift.{u} (Fin 2), f (j, π))
        (fun π => ∑ j : ULift.{u} (Fin 2), g (j, π))
  | @node q B C L _ _ _ _ _ _ I next ih =>
      exact fun f g => ∑ l : L, ih l (fun π => f (Sigma.mk l π)) (fun π => g (Sigma.mk l π))

/-- The lexicographic sign form on oracle bits (equality on the classical record). -/
def Tree.twistForm {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B] (tree : Tree H O q B) :
    (tree.Path → W → ℂ) → (tree.Path → W → ℂ) → ℂ := by
  induction tree with
  | @stop q B _ _ after => exact fun _ _ => 0
  | query b after ih =>
      exact fun f g =>
        (∑ j : ULift.{u} (Fin 2), ih (fun π => f (j, π)) (fun π => g (j, π))) +
          (after.sameForm (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 0, π)) -
            after.sameForm (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 1, π)))
  | @node q B C L _ _ _ _ _ _ I next ih =>
      exact fun f g => ∑ l : L, ih l (fun π => f (Sigma.mk l π)) (fun π => g (Sigma.mk l π))

/-! ### Unfolding lemmas (all definitional) -/

section unfold
variable {q : ℕ} {B C L : Type u} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype L] [DecidableEq L]

theorem Tree.sameForm_stop (after : Channel B O)
    (f g : (Tree.stop after : Tree H O q B).Path → W → ℂ) :
    (Tree.stop after : Tree H O q B).sameForm f g = ∑ k : B × O, star (f k) ⬝ᵥ g k := rfl

theorem Tree.sameForm_query (b : Bool) (after : Tree H O q H)
    (f g : (Tree.query b after).Path → W → ℂ) :
    (Tree.query b after).sameForm f g =
      after.sameForm (fun π => ∑ j : ULift.{u} (Fin 2), f (j, π))
        (fun π => ∑ j : ULift.{u} (Fin 2), g (j, π)) := rfl

theorem Tree.sameForm_node (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (f g : (Tree.node I next).Path → W → ℂ) :
    (Tree.node I next).sameForm f g =
      ∑ l : L, (next l).sameForm (fun π => f (Sigma.mk l π)) (fun π => g (Sigma.mk l π)) := rfl

theorem Tree.twistForm_stop (after : Channel B O)
    (f g : (Tree.stop after : Tree H O q B).Path → W → ℂ) :
    (Tree.stop after : Tree H O q B).twistForm f g = 0 := rfl

theorem Tree.twistForm_query (b : Bool) (after : Tree H O q H)
    (f g : (Tree.query b after).Path → W → ℂ) :
    (Tree.query b after).twistForm f g =
      (∑ j : ULift.{u} (Fin 2), after.twistForm (fun π => f (j, π)) (fun π => g (j, π))) +
        (after.sameForm (fun π => f (ULift.up 1, π)) (fun π => g (ULift.up 0, π)) -
          after.sameForm (fun π => f (ULift.up 0, π)) (fun π => g (ULift.up 1, π))) := rfl

theorem Tree.twistForm_node (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (f g : (Tree.node I next).Path → W → ℂ) :
    (Tree.node I next).twistForm f g =
      ∑ l : L, (next l).twistForm (fun π => f (Sigma.mk l π)) (fun π => g (Sigma.mk l π)) := rfl

end unfold

variable {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B]

/-! ### Private helpers -/

private theorem sum_ulift_two {M : Type*} [AddCommMonoid M] (F : ULift.{u} (Fin 2) → M) :
    ∑ j, F j = F (ULift.up 0) + F (ULift.up 1) := by
  rw [Fintype.sum_equiv Equiv.ulift F (fun i => F (ULift.up i)) (fun _ => rfl), Fin.sum_univ_two]

private theorem dot_unit (c e : ℂ) :
    star (fun _ : Unit => c) ⬝ᵥ (fun _ : Unit => e) = star c * e := by
  simp [dotProduct]

private theorem inner_mulVec {m n : Type*} [Fintype m] [Fintype n] (M N : Matrix m n ℂ)
    (a b : n → ℂ) : star (M *ᵥ a) ⬝ᵥ (N *ᵥ b) = star a ⬝ᵥ ((Mᴴ * N) *ᵥ b) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

private theorem hX_of (Ko : Fin 2 → CMatrix H) (h01 : (Ko 0)ᴴ * Ko 1 = 0)
    (h10 : (Ko 1)ᴴ * Ko 0 = 0) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1) :
    (Ko 0 + Ko 1)ᴴ * (Ko 0 + Ko 1) = 1 := by
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h01, h10,
    add_zero, zero_add, ← hK, Fin.sum_univ_two]

private theorem sameForm_add_left (tree : Tree H O q B) (f₁ f₂ g : tree.Path → W → ℂ) :
    tree.sameForm (fun π => f₁ π + f₂ π) g = tree.sameForm f₁ g + tree.sameForm f₂ g := by
  induction tree with
  | stop after =>
      simp only [Tree.sameForm_stop, star_add, add_dotProduct, Finset.sum_add_distrib]
  | query s after ih =>
      simp only [Tree.sameForm_query, Finset.sum_add_distrib, ih]
  | node I next ih =>
      simp only [Tree.sameForm_node, ih, Finset.sum_add_distrib]

private theorem sameForm_add_right (tree : Tree H O q B) (f g₁ g₂ : tree.Path → W → ℂ) :
    tree.sameForm f (fun π => g₁ π + g₂ π) = tree.sameForm f g₁ + tree.sameForm f g₂ := by
  induction tree with
  | stop after =>
      simp only [Tree.sameForm_stop, dotProduct_add, Finset.sum_add_distrib]
  | query s after ih =>
      simp only [Tree.sameForm_query, Finset.sum_add_distrib, ih]
  | node I next ih =>
      simp only [Tree.sameForm_node, ih, Finset.sum_add_distrib]

private theorem sameForm_smul_right (tree : Tree H O q B) (f g : tree.Path → W → ℂ) (c : ℂ) :
    tree.sameForm f (fun π => c • g π) = c * tree.sameForm f g := by
  induction tree with
  | stop after =>
      simp only [Tree.sameForm_stop, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
  | query s after ih =>
      simp only [Tree.sameForm_query, ← Finset.smul_sum, ih]
  | node I next ih =>
      simp only [Tree.sameForm_node, ih, ← Finset.mul_sum]

private theorem sameForm_scalarize (tree : Tree H O q B) (φ : tree.Path → ℂ) (v : W → ℂ)
    (g : tree.Path → W → ℂ) :
    tree.sameForm (fun π => φ π • v) g =
      tree.sameForm (W := Unit) (fun π _ => φ π) (fun π _ => star v ⬝ᵥ g π) := by
  induction tree with
  | stop after =>
      simp only [Tree.sameForm_stop, dot_unit, star_smul, smul_dotProduct, smul_eq_mul]
  | query s after ih =>
      have e2 : ∀ π : after.Path, (∑ j : ULift.{u} (Fin 2), fun _ : Unit => φ (j, π)) =
          fun _ => ∑ j : ULift.{u} (Fin 2), φ (j, π) := fun π => by
        funext w
        simp only [Finset.sum_apply]
      have e3 : ∀ π : after.Path,
          (∑ j : ULift.{u} (Fin 2), fun _ : Unit => star v ⬝ᵥ g (j, π)) =
            fun _ => star v ⬝ᵥ ∑ j : ULift.{u} (Fin 2), g (j, π) := fun π => by
        funext w
        simp only [Finset.sum_apply, dotProduct_sum]
      simp only [Tree.sameForm_query, ← Finset.sum_smul, e2, e3]
      exact ih _ _
  | node I next ih =>
      rw [Tree.sameForm_node, Tree.sameForm_node]
      exact Finset.sum_congr rfl fun l _ => ih l _ _

private theorem twistForm_add_right (tree : Tree H O q B) (f g₁ g₂ : tree.Path → W → ℂ) :
    tree.twistForm f (fun π => g₁ π + g₂ π) = tree.twistForm f g₁ + tree.twistForm f g₂ := by
  induction tree with
  | stop after => simp only [Tree.twistForm_stop, add_zero]
  | query s after ih =>
      simp only [Tree.twistForm_query, ih, sameForm_add_right, Finset.sum_add_distrib]
      ring
  | node I next ih =>
      simp only [Tree.twistForm_node, ih, Finset.sum_add_distrib]

private theorem sum_pathOp_query (Ko : Fin 2 → CMatrix H) (s : Bool) (after : Tree H O q H)
    (π : after.Path) (a : H → ℂ) :
    ∑ j : ULift.{u} (Fin 2), (Tree.query s after).pathOp Ko (j, π) *ᵥ a =
      after.pathOp Ko π *ᵥ ((Ko 0 + Ko 1) *ᵥ a) := by
  simp only [sum_ulift_two, Tree.pathOp_query, Matrix.add_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_mulVec]

private theorem sum_pathDeriv_query (Ko Kd : Fin 2 → CMatrix H) (s : Bool)
    (after : Tree H O q H) (π : after.Path) (v : H → ℂ) :
    ∑ j : ULift.{u} (Fin 2), (Tree.query s after).pathDeriv Ko Kd (j, π) *ᵥ v =
      after.pathDeriv Ko Kd π *ᵥ ((Ko 0 + Ko 1) *ᵥ v) +
        after.pathOp Ko π *ᵥ ((Kd 0 + Kd 1) *ᵥ v) := by
  simp only [sum_ulift_two, Tree.pathDeriv_query, Matrix.add_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_mulVec]
  abel

private theorem sum_inner_pathOp (Ko : Fin 2 → CMatrix H) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1)
    (tree : Tree H O q B) (a b : B → ℂ) :
    ∑ π, star (tree.pathOp Ko π *ᵥ a) ⬝ᵥ (tree.pathOp Ko π *ᵥ b) = star a ⬝ᵥ b := by
  simp only [inner_mulVec]
  rw [← dotProduct_sum, ← Matrix.sum_mulVec, Tree.pathOp_complete Ko hK, Matrix.one_mulVec]

/-! ### Algebra -/

theorem Tree.sameForm_conj_symm (tree : Tree H O q B) (f g : tree.Path → W → ℂ) :
    tree.sameForm f g = star (tree.sameForm g f) := by
  induction tree with
  | stop after =>
      rw [Tree.sameForm_stop, Tree.sameForm_stop, star_sum]
      exact Finset.sum_congr rfl fun k _ => Matrix.star_dotProduct _ _
  | query s after ih =>
      rw [Tree.sameForm_query, Tree.sameForm_query]
      exact ih _ _
  | node I next ih =>
      rw [Tree.sameForm_node, Tree.sameForm_node, star_sum]
      exact Finset.sum_congr rfl fun l _ => ih l _ _

theorem Tree.twistForm_antisymm (tree : Tree H O q B) (f g : tree.Path → W → ℂ) :
    tree.twistForm f g = -star (tree.twistForm g f) := by
  induction tree with
  | stop after => simp only [Tree.twistForm_stop, star_zero, neg_zero]
  | query s after ih =>
      have h1 : ∑ j : ULift.{u} (Fin 2), after.twistForm (fun π => f (j, π)) (fun π => g (j, π)) =
          ∑ j : ULift.{u} (Fin 2),
            -star (after.twistForm (fun π => g (j, π)) (fun π => f (j, π))) :=
        Finset.sum_congr rfl fun j _ => ih _ _
      rw [Tree.twistForm_query, Tree.twistForm_query, h1,
        Tree.sameForm_conj_symm after (fun π => f (ULift.up 1, π)),
        Tree.sameForm_conj_symm after (fun π => f (ULift.up 0, π)),
        star_add, star_sub, star_sum, Finset.sum_neg_distrib]
      ring
  | node I next ih =>
      rw [Tree.twistForm_node, Tree.twistForm_node, star_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => ih l _ _

theorem Tree.twistForm_add_left (tree : Tree H O q B) (f₁ f₂ g : tree.Path → W → ℂ) :
    tree.twistForm (fun π => f₁ π + f₂ π) g = tree.twistForm f₁ g + tree.twistForm f₂ g := by
  induction tree with
  | stop after => simp only [Tree.twistForm_stop, add_zero]
  | query s after ih =>
      simp only [Tree.twistForm_query, ih, sameForm_add_left, Finset.sum_add_distrib]
      ring
  | node I next ih =>
      simp only [Tree.twistForm_node, ih, Finset.sum_add_distrib]

theorem Tree.twistForm_smul_right (tree : Tree H O q B) (f g : tree.Path → W → ℂ) (c : ℂ) :
    tree.twistForm f (fun π => c • g π) = c * tree.twistForm f g := by
  induction tree with
  | stop after => simp only [Tree.twistForm_stop, mul_zero]
  | query s after ih =>
      simp only [Tree.twistForm_query, ih, sameForm_smul_right, ← Finset.mul_sum]
      ring
  | node I next ih =>
      simp only [Tree.twistForm_node, ih, ← Finset.mul_sum]

theorem Tree.twistForm_zero_right (tree : Tree H O q B) (f : tree.Path → W → ℂ) :
    tree.twistForm f (fun _ => 0) = 0 := by
  have h := Tree.twistForm_smul_right tree f (fun _ => 0) 0
  simp only [smul_zero, zero_mul] at h
  exact h

/-- Pulling a fixed vector out of the first argument. -/
theorem Tree.twistForm_scalarize (tree : Tree H O q B) (φ : tree.Path → ℂ) (v : W → ℂ)
    (g : tree.Path → W → ℂ) :
    tree.twistForm (fun π => φ π • v) g =
      tree.twistForm (W := Unit) (fun π _ => φ π) (fun π _ => star v ⬝ᵥ g π) := by
  induction tree with
  | stop after => rfl
  | query s after ih =>
      simp only [Tree.twistForm_query, sameForm_scalarize, ih]
  | node I next ih =>
      simp only [Tree.twistForm_node, ih]

/-! ### The path identities -/

/-- Summing out the oracle bits leaves the inner product. -/
theorem Tree.sameForm_pathOp (Ko : Fin 2 → CMatrix H)
    (hX : (Ko 0 + Ko 1)ᴴ * (Ko 0 + Ko 1) = 1) (tree : Tree H O q B) (a b : B → ℂ) :
    tree.sameForm (fun π => tree.pathOp Ko π *ᵥ a) (fun π => tree.pathOp Ko π *ᵥ b) =
      star a ⬝ᵥ b := by
  induction tree with
  | stop after =>
      rw [Tree.sameForm_stop]
      simp only [Tree.pathOp_stop, inner_mulVec]
      rw [← dotProduct_sum, ← Matrix.sum_mulVec, channelKraus_complete, Matrix.one_mulVec]
  | query s after ih =>
      rw [Tree.sameForm_query]
      simp only [sum_pathOp_query]
      rw [ih, inner_mulVec, hX, Matrix.one_mulVec]
  | node I next ih =>
      rw [Tree.sameForm_node]
      simp only [Tree.pathOp_node, ← Matrix.mulVec_mulVec]
      simp only [ih, inner_mulVec]
      rw [← dotProduct_sum, ← Matrix.sum_mulVec, I.complete, Matrix.one_mulVec]

/-- A variation `Kd` with `Kd 0 + Kd 1 = 0` is invisible to the all-ones form.  (The
hypothesis on `Ko 0 + Ko 1` is not needed by the proof; it is kept so that the statement reads
like `sameForm_pathOp`.) -/
theorem Tree.sameForm_pathOp_pathDeriv (Ko Kd : Fin 2 → CMatrix H)
    (_hX : (Ko 0 + Ko 1)ᴴ * (Ko 0 + Ko 1) = 1) (hKd : Kd 0 + Kd 1 = 0)
    (tree : Tree H O q B) (a b : B → ℂ) :
    tree.sameForm (fun π => tree.pathOp Ko π *ᵥ a) (fun π => tree.pathDeriv Ko Kd π *ᵥ b) = 0 := by
  induction tree with
  | stop after =>
      rw [Tree.sameForm_stop]
      simp only [Tree.pathDeriv_stop, Matrix.zero_mulVec, dotProduct_zero, Finset.sum_const_zero]
  | query s after ih =>
      rw [Tree.sameForm_query]
      simp only [sum_pathOp_query, sum_pathDeriv_query, hKd, Matrix.zero_mulVec,
        Matrix.mulVec_zero, add_zero]
      exact ih _ _
  | node I next ih =>
      rw [Tree.sameForm_node]
      simp only [Tree.pathOp_node, Tree.pathDeriv_node, ← Matrix.mulVec_mulVec]
      simp only [ih, Finset.sum_const_zero]

/-- The sign form vanishes on the unperturbed path vectors. -/
theorem Tree.twistForm_pathOp (Ko : Fin 2 → CMatrix H)
    (h01 : (Ko 0)ᴴ * Ko 1 = 0) (h10 : (Ko 1)ᴴ * Ko 0 = 0)
    (hX : (Ko 0 + Ko 1)ᴴ * (Ko 0 + Ko 1) = 1) (tree : Tree H O q B) (a b : B → ℂ) :
    tree.twistForm (fun π => tree.pathOp Ko π *ᵥ a) (fun π => tree.pathOp Ko π *ᵥ b) = 0 := by
  induction tree with
  | stop after => rfl
  | query s after ih =>
      rw [Tree.twistForm_query]
      simp only [Tree.pathOp_query, ← Matrix.mulVec_mulVec]
      simp only [ih, Tree.sameForm_pathOp Ko hX, inner_mulVec, h01, h10, Matrix.zero_mulVec,
        dotProduct_zero, Finset.sum_const_zero, sub_zero, add_zero]
  | node I next ih =>
      rw [Tree.twistForm_node]
      simp only [Tree.pathOp_node, ← Matrix.mulVec_mulVec]
      simp only [ih, Finset.sum_const_zero]

/-- **The two rules** (`⟨v₀|J_q|k⟩ = ⟨v₀|h⟩` in the paper): the sign form turns the variation
`(Z, -Z)` into the variation `(Z, Z)`. -/
theorem Tree.twistForm_core (Ko : Fin 2 → CMatrix H)
    (h01 : (Ko 0)ᴴ * Ko 1 = 0) (h10 : (Ko 1)ᴴ * Ko 0 = 0) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1)
    (Z : CMatrix H) (tree : Tree H O q B) (x y : B → ℂ) :
    tree.twistForm (fun π => tree.pathOp Ko π *ᵥ x) (fun π => tree.pathDeriv Ko ![Z, -Z] π *ᵥ y) =
      ∑ π, star (tree.pathOp Ko π *ᵥ x) ⬝ᵥ (tree.pathDeriv Ko (fun _ => Z) π *ᵥ y) := by
  have hX : (Ko 0 + Ko 1)ᴴ * (Ko 0 + Ko 1) = 1 := hX_of Ko h01 h10 hK
  have hW0 : (![Z, -Z] : Fin 2 → CMatrix H) 0 = Z := rfl
  have hW1 : (![Z, -Z] : Fin 2 → CMatrix H) 1 = -Z := rfl
  have hW : (![Z, -Z] : Fin 2 → CMatrix H) 0 + (![Z, -Z] : Fin 2 → CMatrix H) 1 = 0 := by
    rw [hW0, hW1, add_neg_cancel]
  induction tree with
  | stop after =>
      rw [Tree.twistForm_stop, Tree.sum_path_stop]
      simp only [Tree.pathDeriv_stop, Matrix.zero_mulVec, dotProduct_zero, Finset.sum_const_zero]
  | query s after ih =>
      rw [Tree.twistForm_query, Tree.sum_path_query]
      simp only [Tree.pathOp_query, Tree.pathDeriv_query, Matrix.add_mulVec,
        ← Matrix.mulVec_mulVec]
      simp only [twistForm_add_right, sameForm_add_right, ih, Tree.twistForm_pathOp Ko h01 h10 hX,
        Tree.sameForm_pathOp_pathDeriv Ko ![Z, -Z] hX hW, Tree.sameForm_pathOp Ko hX,
        dotProduct_add, Finset.sum_add_distrib, sum_inner_pathOp Ko hK, add_zero, zero_add]
      simp only [sum_ulift_two, hW0, hW1, Matrix.neg_mulVec, dotProduct_neg]
      ring
  | node I next ih =>
      rw [Tree.twistForm_node, Tree.sum_path_node]
      simp only [Tree.pathOp_node, Tree.pathDeriv_node, ← Matrix.mulVec_mulVec, ih]

end
end ICO.BudgetQueryTree
