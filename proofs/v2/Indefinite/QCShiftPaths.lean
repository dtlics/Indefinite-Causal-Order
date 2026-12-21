import Indefinite.QCRepOp
import Indefinite.QCShift

/-!
# Proposition 8: `T` on the purified circuit, as replaced path operators

Blueprint module for the proof of Proposition 8 (`Indefinite.qubit_cubic_lower_bound`).

On the path vectors `π ↦ T_π ψ` of the purified circuit, the bit operators of `QCShift` become
replaced path operators (`QCRepOp`): `W_t` applied after the call at `t` turns `D` into `W D`,
i.e. the Kraus operator `Ko₁` is now recorded with bit `0` (`JB`), and `W_t†` turns `D` into
`W† D` (`JA`).  "Each term chooses positions `s < t` for `T` and one for `L`."

* `lowerOp_pv`, `raiseOp_pv`, `tOp_pv`, `tAdj_pv` : `W`, `W†`, `T`, `T†` on `v = (T_π ψ)_π`;
* `lowerOp_rv_single`, `tOp_rv_single` : the same on `h = (R^{[L]}_π ψ)_π` for a replacement `L`
  with `L₁ = 0` ("If `L` lands at `t`, our choice of orientation gives `WL = 0`").
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace ICO.BudgetQueryTree
noncomputable section
universe u

open Indefinite

variable {H O : Type u} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]
variable {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B]

/-! ### Private helpers

Values of the replacement families, vanishing at `stop`, slices of path vectors at the root of a
`query` or `node`, and additivity of `lowerOp` and `tOp`. -/

section helpers

omit [DecidableEq H] in
private theorem qsp_JA_mulVec (Ko : Fin 2 → CMatrix H) (j : Fin 2) (ψ : H → ℂ) :
    JA Ko j *ᵥ ψ = if j = 1 then Ko 0 *ᵥ ψ else 0 := by
  fin_cases j <;> simp [JA]

omit [DecidableEq H] in
private theorem qsp_JB_mulVec (Ko : Fin 2 → CMatrix H) (j : Fin 2) (ψ : H → ℂ) :
    JB Ko j *ᵥ ψ = if j = 0 then Ko 1 *ᵥ ψ else 0 := by
  fin_cases j <;> simp [JB]

omit [DecidableEq H] in
private theorem qsp_JC_mulVec (L : Fin 2 → CMatrix H) (j : Fin 2) (ψ : H → ℂ) :
    JC L j *ᵥ ψ = if j = 1 then L 0 *ᵥ ψ else 0 := by
  fin_cases j <;> simp [JC]

/-- Local copy of `Tree.repOp_nil` (no replacement gives `pathOp`), so that this file does not
depend on the proof status of `QCRepOp`. -/
private theorem Tree.qsp_repOp_nil (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B) :
    tree.repOp Ko [] = tree.pathOp Ko := by
  induction tree with
  | stop after => rfl
  | query b after ih =>
    have key : ∀ (j : ULift.{u} (Fin 2)) (π : after.Path),
        (Tree.query b after).repOp Ko [] (j, π) = (Tree.query b after).pathOp Ko (j, π) := by
      intro j π
      rw [Tree.repOp_query_nil, ih, Tree.pathOp_query]
    funext p
    obtain ⟨j, π⟩ := p
    exact key j π
  | node I next ih =>
    have key : ∀ l (π : (next l).Path),
        (Tree.node I next).repOp Ko [] (Sigma.mk l π) =
          (Tree.node I next).pathOp Ko (Sigma.mk l π) := by
      intro l π
      rw [Tree.repOp_node, ih, Tree.pathOp_node]
    funext p
    obtain ⟨l, π⟩ := p
    exact key l π

/-- Local copy of `Tree.rv_nil`. -/
private theorem Tree.qsp_rv_nil (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B) (ψ : B → ℂ) :
    tree.rv Ko [] ψ = tree.pv Ko ψ := by
  funext π
  simp only [Tree.rv, Tree.pv, Tree.qsp_repOp_nil]

private theorem Tree.qsp_pv_zero (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B) :
    tree.pv Ko 0 = 0 := by
  funext π
  rw [Pi.zero_apply]
  exact Matrix.mulVec_zero _

private theorem Tree.qsp_rv_zero (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B)
    (Js : List (Fin 2 → CMatrix H)) : tree.rv Ko Js 0 = 0 := by
  funext π
  rw [Pi.zero_apply]
  exact Matrix.mulVec_zero _

private theorem Tree.qsp_rv_stop_cons (Ko : Fin 2 → CMatrix H) (after : Channel B O)
    (J : Fin 2 → CMatrix H) (Js : List (Fin 2 → CMatrix H)) (ψ : B → ℂ) :
    (Tree.stop after : Tree H O q B).rv Ko (J :: Js) ψ = 0 := by
  funext k
  rw [Pi.zero_apply]
  exact Matrix.zero_mulVec ψ

private theorem Tree.qsp_lowerOp_stop {W : Type*} (after : Channel B O)
    (f : (Tree.stop after : Tree H O q B).Path → W → ℂ) :
    (Tree.stop after : Tree H O q B).lowerOp f = 0 := by
  funext k
  rfl

private theorem Tree.qsp_raiseOp_stop {W : Type*} (after : Channel B O)
    (f : (Tree.stop after : Tree H O q B).Path → W → ℂ) :
    (Tree.stop after : Tree H O q B).raiseOp f = 0 := by
  funext k
  rfl

private theorem Tree.qsp_tOp_stop {W : Type*} (after : Channel B O)
    (f : (Tree.stop after : Tree H O q B).Path → W → ℂ) :
    (Tree.stop after : Tree H O q B).tOp f = 0 := by
  funext k
  rfl

private theorem Tree.qsp_tAdj_stop {W : Type*} (after : Channel B O)
    (f : (Tree.stop after : Tree H O q B).Path → W → ℂ) :
    (Tree.stop after : Tree H O q B).tAdj f = 0 := by
  funext k
  rfl

private theorem Tree.qsp_pv_query_apply (Ko : Fin 2 → CMatrix H) (b : Bool)
    (after : Tree H O q H) (ψ : H → ℂ) (j : ULift.{u} (Fin 2)) (π : after.Path) :
    (Tree.query b after).pv Ko ψ (j, π) = after.pv Ko (Ko j.down *ᵥ ψ) π := by
  show (after.pathOp Ko π * Ko j.down) *ᵥ ψ = after.pathOp Ko π *ᵥ (Ko j.down *ᵥ ψ)
  rw [Matrix.mulVec_mulVec]

private theorem Tree.qsp_pv_query_slice (Ko : Fin 2 → CMatrix H) (b : Bool)
    (after : Tree H O q H) (ψ : H → ℂ) (j : ULift.{u} (Fin 2)) :
    (fun π' : after.Path => (Tree.query b after).pv Ko ψ (j, π')) =
      after.pv Ko (Ko j.down *ᵥ ψ) := by
  funext π'
  exact Tree.qsp_pv_query_apply Ko b after ψ j π'

private theorem Tree.qsp_rv_query_apply (Ko : Fin 2 → CMatrix H) (b : Bool)
    (after : Tree H O q H) (J : Fin 2 → CMatrix H) (Js : List (Fin 2 → CMatrix H))
    (ψ : H → ℂ) (j : ULift.{u} (Fin 2)) (π : after.Path) :
    (Tree.query b after).rv Ko (J :: Js) ψ (j, π) =
      after.rv Ko (J :: Js) (Ko j.down *ᵥ ψ) π + after.rv Ko Js (J j.down *ᵥ ψ) π := by
  show (after.repOp Ko (J :: Js) π * Ko j.down + after.repOp Ko Js π * J j.down) *ᵥ ψ =
    after.repOp Ko (J :: Js) π *ᵥ (Ko j.down *ᵥ ψ) + after.repOp Ko Js π *ᵥ (J j.down *ᵥ ψ)
  rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private theorem Tree.qsp_rv_query_slice (Ko : Fin 2 → CMatrix H) (b : Bool)
    (after : Tree H O q H) (J : Fin 2 → CMatrix H) (Js : List (Fin 2 → CMatrix H))
    (ψ : H → ℂ) (j : ULift.{u} (Fin 2)) :
    (fun π' : after.Path => (Tree.query b after).rv Ko (J :: Js) ψ (j, π')) =
      after.rv Ko (J :: Js) (Ko j.down *ᵥ ψ) + after.rv Ko Js (J j.down *ᵥ ψ) := by
  funext π'
  exact Tree.qsp_rv_query_apply Ko b after J Js ψ j π'

section nodeHelpers
variable {C Q : Type u} [Fintype C] [DecidableEq C] [Fintype Q] [DecidableEq Q]

private theorem Tree.qsp_pv_node_apply (Ko : Fin 2 → CMatrix H)
    (I : ICO.InstrumentCompression.Instrument B C Q) (next : Q → Tree H O q C) (ψ : B → ℂ)
    (l : Q) (π : (next l).Path) :
    (Tree.node I next).pv Ko ψ (Sigma.mk l π) = (next l).pv Ko (I.op l *ᵥ ψ) π := by
  show ((next l).pathOp Ko π * I.op l) *ᵥ ψ = (next l).pathOp Ko π *ᵥ (I.op l *ᵥ ψ)
  rw [Matrix.mulVec_mulVec]

private theorem Tree.qsp_pv_node_slice (Ko : Fin 2 → CMatrix H)
    (I : ICO.InstrumentCompression.Instrument B C Q) (next : Q → Tree H O q C) (ψ : B → ℂ)
    (l : Q) :
    (fun π' : (next l).Path => (Tree.node I next).pv Ko ψ (Sigma.mk l π')) =
      (next l).pv Ko (I.op l *ᵥ ψ) := by
  funext π'
  exact Tree.qsp_pv_node_apply Ko I next ψ l π'

private theorem Tree.qsp_rv_node_apply (Ko : Fin 2 → CMatrix H)
    (I : ICO.InstrumentCompression.Instrument B C Q) (next : Q → Tree H O q C)
    (Js : List (Fin 2 → CMatrix H)) (ψ : B → ℂ) (l : Q) (π : (next l).Path) :
    (Tree.node I next).rv Ko Js ψ (Sigma.mk l π) = (next l).rv Ko Js (I.op l *ᵥ ψ) π := by
  show ((next l).repOp Ko Js π * I.op l) *ᵥ ψ = (next l).repOp Ko Js π *ᵥ (I.op l *ᵥ ψ)
  rw [Matrix.mulVec_mulVec]

private theorem Tree.qsp_rv_node_slice (Ko : Fin 2 → CMatrix H)
    (I : ICO.InstrumentCompression.Instrument B C Q) (next : Q → Tree H O q C)
    (Js : List (Fin 2 → CMatrix H)) (ψ : B → ℂ) (l : Q) :
    (fun π' : (next l).Path => (Tree.node I next).rv Ko Js ψ (Sigma.mk l π')) =
      (next l).rv Ko Js (I.op l *ᵥ ψ) := by
  funext π'
  exact Tree.qsp_rv_node_apply Ko I next Js ψ l π'

end nodeHelpers

/-- `lowerOp` is additive. -/
private theorem Tree.qsp_lowerOp_add {W : Type*} (tree : Tree H O q B)
    (f g : tree.Path → W → ℂ) : tree.lowerOp (f + g) = tree.lowerOp f + tree.lowerOp g := by
  induction tree with
  | stop after =>
    funext k
    show (0 : W → ℂ) = 0 + 0
    rw [add_zero]
  | query b after ih =>
    have key : ∀ (j : ULift.{u} (Fin 2)) (π : after.Path),
        (Tree.query b after).lowerOp (f + g) (j, π) =
          (Tree.query b after).lowerOp f (j, π) + (Tree.query b after).lowerOp g (j, π) := by
      intro j π
      rw [Tree.lowerOp_query, Tree.lowerOp_query, Tree.lowerOp_query,
        show (fun π' : after.Path => (f + g) (j, π')) =
          (fun π' : after.Path => f (j, π')) + (fun π' : after.Path => g (j, π')) from rfl, ih]
      simp only [Pi.add_apply]
      split_ifs <;> abel
    funext p
    obtain ⟨j, π⟩ := p
    exact key j π
  | node I next ih =>
    have key : ∀ l (π : (next l).Path),
        (Tree.node I next).lowerOp (f + g) (Sigma.mk l π) =
          (Tree.node I next).lowerOp f (Sigma.mk l π) +
            (Tree.node I next).lowerOp g (Sigma.mk l π) := by
      intro l π
      rw [Tree.lowerOp_node, Tree.lowerOp_node, Tree.lowerOp_node]
      exact congrFun (ih l (fun π' => f (Sigma.mk l π')) (fun π' => g (Sigma.mk l π'))) π
    funext p
    obtain ⟨l, π⟩ := p
    exact key l π

/-- `tOp` is additive. -/
private theorem Tree.qsp_tOp_add {W : Type*} (tree : Tree H O q B)
    (f g : tree.Path → W → ℂ) : tree.tOp (f + g) = tree.tOp f + tree.tOp g := by
  induction tree with
  | stop after =>
    funext k
    show (0 : W → ℂ) = 0 + 0
    rw [add_zero]
  | query b after ih =>
    have key : ∀ (j : ULift.{u} (Fin 2)) (π : after.Path),
        (Tree.query b after).tOp (f + g) (j, π) =
          (Tree.query b after).tOp f (j, π) + (Tree.query b after).tOp g (j, π) := by
      intro j π
      rw [Tree.tOp_query, Tree.tOp_query, Tree.tOp_query,
        show (fun π' : after.Path => (f + g) (j, π')) =
          (fun π' : after.Path => f (j, π')) + (fun π' : after.Path => g (j, π')) from rfl,
        show (fun π' : after.Path => (f + g) (ULift.up 0, π')) =
          (fun π' : after.Path => f (ULift.up 0, π')) +
            (fun π' : after.Path => g (ULift.up 0, π')) from rfl,
        ih, Tree.qsp_lowerOp_add]
      simp only [Pi.add_apply]
      split_ifs <;> abel
    funext p
    obtain ⟨j, π⟩ := p
    exact key j π
  | node I next ih =>
    have key : ∀ l (π : (next l).Path),
        (Tree.node I next).tOp (f + g) (Sigma.mk l π) =
          (Tree.node I next).tOp f (Sigma.mk l π) +
            (Tree.node I next).tOp g (Sigma.mk l π) := by
      intro l π
      rw [Tree.tOp_node, Tree.tOp_node, Tree.tOp_node]
      exact congrFun (ih l (fun π' => f (Sigma.mk l π')) (fun π' => g (Sigma.mk l π'))) π
    funext p
    obtain ⟨l, π⟩ := p
    exact key l π

end helpers

theorem Tree.lowerOp_pv (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B) (ψ : B → ℂ) :
    tree.lowerOp (tree.pv Ko ψ) = tree.rv Ko [JB Ko] ψ := by
  induction tree with
  | stop after => rw [Tree.qsp_lowerOp_stop, Tree.qsp_rv_stop_cons]
  | query b after ih =>
    have key : ∀ (j : ULift.{u} (Fin 2)) (π : after.Path),
        (Tree.query b after).lowerOp ((Tree.query b after).pv Ko ψ) (j, π) =
          (Tree.query b after).rv Ko [JB Ko] ψ (j, π) := by
      intro j π
      rw [Tree.lowerOp_query, Tree.qsp_pv_query_slice, ih, Tree.qsp_rv_query_apply,
        Tree.qsp_pv_query_apply, Tree.qsp_rv_nil, qsp_JB_mulVec]
      split_ifs
      · rfl
      · rw [Tree.qsp_pv_zero, Pi.zero_apply]
    funext p
    obtain ⟨j, π⟩ := p
    exact key j π
  | node I next ih =>
    have key : ∀ l (π : (next l).Path),
        (Tree.node I next).lowerOp ((Tree.node I next).pv Ko ψ) (Sigma.mk l π) =
          (Tree.node I next).rv Ko [JB Ko] ψ (Sigma.mk l π) := by
      intro l π
      rw [Tree.lowerOp_node, Tree.qsp_pv_node_slice, ih, Tree.qsp_rv_node_apply]
    funext p
    obtain ⟨l, π⟩ := p
    exact key l π

theorem Tree.raiseOp_pv (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B) (ψ : B → ℂ) :
    tree.raiseOp (tree.pv Ko ψ) = tree.rv Ko [JA Ko] ψ := by
  induction tree with
  | stop after => rw [Tree.qsp_raiseOp_stop, Tree.qsp_rv_stop_cons]
  | query b after ih =>
    have key : ∀ (j : ULift.{u} (Fin 2)) (π : after.Path),
        (Tree.query b after).raiseOp ((Tree.query b after).pv Ko ψ) (j, π) =
          (Tree.query b after).rv Ko [JA Ko] ψ (j, π) := by
      intro j π
      rw [Tree.raiseOp_query, Tree.qsp_pv_query_slice, ih, Tree.qsp_rv_query_apply,
        Tree.qsp_pv_query_apply, Tree.qsp_rv_nil, qsp_JA_mulVec]
      split_ifs
      · rfl
      · rw [Tree.qsp_pv_zero, Pi.zero_apply]
    funext p
    obtain ⟨j, π⟩ := p
    exact key j π
  | node I next ih =>
    have key : ∀ l (π : (next l).Path),
        (Tree.node I next).raiseOp ((Tree.node I next).pv Ko ψ) (Sigma.mk l π) =
          (Tree.node I next).rv Ko [JA Ko] ψ (Sigma.mk l π) := by
      intro l π
      rw [Tree.raiseOp_node, Tree.qsp_pv_node_slice, ih, Tree.qsp_rv_node_apply]
    funext p
    obtain ⟨l, π⟩ := p
    exact key l π

/-- `T v = R^{[WD, W†D]} ψ`. -/
theorem Tree.tOp_pv (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B) (ψ : B → ℂ) :
    tree.tOp (tree.pv Ko ψ) = tree.rv Ko [JA Ko, JB Ko] ψ := by
  induction tree with
  | stop after => rw [Tree.qsp_tOp_stop, Tree.qsp_rv_stop_cons]
  | query b after ih =>
    have key : ∀ (j : ULift.{u} (Fin 2)) (π : after.Path),
        (Tree.query b after).tOp ((Tree.query b after).pv Ko ψ) (j, π) =
          (Tree.query b after).rv Ko [JA Ko, JB Ko] ψ (j, π) := by
      intro j π
      rw [Tree.tOp_query, Tree.qsp_pv_query_slice, Tree.qsp_pv_query_slice, ih,
        Tree.lowerOp_pv, Tree.qsp_rv_query_apply, qsp_JA_mulVec]
      split_ifs
      · rfl
      · rw [Tree.qsp_rv_zero, Pi.zero_apply]
    funext p
    obtain ⟨j, π⟩ := p
    exact key j π
  | node I next ih =>
    have key : ∀ l (π : (next l).Path),
        (Tree.node I next).tOp ((Tree.node I next).pv Ko ψ) (Sigma.mk l π) =
          (Tree.node I next).rv Ko [JA Ko, JB Ko] ψ (Sigma.mk l π) := by
      intro l π
      rw [Tree.tOp_node, Tree.qsp_pv_node_slice, ih, Tree.qsp_rv_node_apply]
    funext p
    obtain ⟨l, π⟩ := p
    exact key l π

/-- `T† v = R^{[W†D, WD]} ψ`. -/
theorem Tree.tAdj_pv (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B) (ψ : B → ℂ) :
    tree.tAdj (tree.pv Ko ψ) = tree.rv Ko [JB Ko, JA Ko] ψ := by
  induction tree with
  | stop after => rw [Tree.qsp_tAdj_stop, Tree.qsp_rv_stop_cons]
  | query b after ih =>
    have key : ∀ (j : ULift.{u} (Fin 2)) (π : after.Path),
        (Tree.query b after).tAdj ((Tree.query b after).pv Ko ψ) (j, π) =
          (Tree.query b after).rv Ko [JB Ko, JA Ko] ψ (j, π) := by
      intro j π
      rw [Tree.tAdj_query, Tree.qsp_pv_query_slice, Tree.qsp_pv_query_slice, ih,
        Tree.raiseOp_pv, Tree.qsp_rv_query_apply, qsp_JB_mulVec]
      split_ifs
      · rfl
      · rw [Tree.qsp_rv_zero, Pi.zero_apply]
    funext p
    obtain ⟨j, π⟩ := p
    exact key j π
  | node I next ih =>
    have key : ∀ l (π : (next l).Path),
        (Tree.node I next).tAdj ((Tree.node I next).pv Ko ψ) (Sigma.mk l π) =
          (Tree.node I next).rv Ko [JB Ko, JA Ko] ψ (Sigma.mk l π) := by
      intro l π
      rw [Tree.tAdj_node, Tree.qsp_pv_node_slice, ih, Tree.qsp_rv_node_apply]
    funext p
    obtain ⟨l, π⟩ := p
    exact key l π

theorem Tree.lowerOp_rv_single (Ko L : Fin 2 → CMatrix H) (hL : L 1 = 0) (tree : Tree H O q B)
    (ψ : B → ℂ) :
    tree.lowerOp (tree.rv Ko [L] ψ) = tree.rv Ko [L, JB Ko] ψ + tree.rv Ko [JB Ko, L] ψ := by
  induction tree with
  | stop after => simp only [Tree.qsp_lowerOp_stop, Tree.qsp_rv_stop_cons, add_zero]
  | query b after ih =>
    have key : ∀ (j : ULift.{u} (Fin 2)) (π : after.Path),
        (Tree.query b after).lowerOp ((Tree.query b after).rv Ko [L] ψ) (j, π) =
          ((Tree.query b after).rv Ko [L, JB Ko] ψ + (Tree.query b after).rv Ko [JB Ko, L] ψ)
            (j, π) := by
      intro j π
      rw [Tree.lowerOp_query, Tree.qsp_rv_query_slice, Tree.qsp_lowerOp_add, ih,
        Tree.qsp_rv_nil, Tree.lowerOp_pv]
      simp only [Pi.add_apply, Tree.qsp_rv_query_apply, hL, Matrix.zero_mulVec,
        Tree.qsp_rv_zero, Pi.zero_apply, add_zero, qsp_JB_mulVec]
      split_ifs <;> (try simp only [Tree.qsp_rv_zero, Pi.zero_apply, add_zero]) <;> abel
    funext p
    obtain ⟨j, π⟩ := p
    exact key j π
  | node I next ih =>
    have key : ∀ l (π : (next l).Path),
        (Tree.node I next).lowerOp ((Tree.node I next).rv Ko [L] ψ) (Sigma.mk l π) =
          ((Tree.node I next).rv Ko [L, JB Ko] ψ + (Tree.node I next).rv Ko [JB Ko, L] ψ)
            (Sigma.mk l π) := by
      intro l π
      rw [Tree.lowerOp_node, Tree.qsp_rv_node_slice, ih]
      simp only [Pi.add_apply, Tree.qsp_rv_node_apply]
    funext p
    obtain ⟨l, π⟩ := p
    exact key l π

/-- `T h` for `h = R^{[L]} ψ`, `L₁ = 0`: the positions `s < t` of `T` and the position `u` of `L`
are in one of the orders `u < s < t`, `s < u < t`, `s < t < u`, or `u = s` (then the call at `s`
reads `L₀` and records bit `1`: `JC L`); `u = t` gives `W L = 0`. -/
theorem Tree.tOp_rv_single (Ko L : Fin 2 → CMatrix H) (hL : L 1 = 0) (tree : Tree H O q B)
    (ψ : B → ℂ) :
    tree.tOp (tree.rv Ko [L] ψ) =
      tree.rv Ko [L, JA Ko, JB Ko] ψ + tree.rv Ko [JA Ko, L, JB Ko] ψ +
        tree.rv Ko [JA Ko, JB Ko, L] ψ + tree.rv Ko [JC L, JB Ko] ψ := by
  induction tree with
  | stop after => simp only [Tree.qsp_tOp_stop, Tree.qsp_rv_stop_cons, add_zero]
  | query b after ih =>
    have key : ∀ (j : ULift.{u} (Fin 2)) (π : after.Path),
        (Tree.query b after).tOp ((Tree.query b after).rv Ko [L] ψ) (j, π) =
          ((Tree.query b after).rv Ko [L, JA Ko, JB Ko] ψ +
            (Tree.query b after).rv Ko [JA Ko, L, JB Ko] ψ +
            (Tree.query b after).rv Ko [JA Ko, JB Ko, L] ψ +
            (Tree.query b after).rv Ko [JC L, JB Ko] ψ) (j, π) := by
      intro j π
      rw [Tree.tOp_query, Tree.qsp_rv_query_slice, Tree.qsp_rv_query_slice, Tree.qsp_tOp_add,
        Tree.qsp_lowerOp_add, ih, Tree.lowerOp_rv_single Ko L hL, Tree.qsp_rv_nil,
        Tree.qsp_rv_nil, Tree.tOp_pv, Tree.lowerOp_pv]
      simp only [Pi.add_apply, Tree.qsp_rv_query_apply, qsp_JA_mulVec, qsp_JC_mulVec]
      split_ifs <;> (try simp only [Tree.qsp_rv_zero, Pi.zero_apply, add_zero]) <;> abel
    funext p
    obtain ⟨j, π⟩ := p
    exact key j π
  | node I next ih =>
    have key : ∀ l (π : (next l).Path),
        (Tree.node I next).tOp ((Tree.node I next).rv Ko [L] ψ) (Sigma.mk l π) =
          ((Tree.node I next).rv Ko [L, JA Ko, JB Ko] ψ +
            (Tree.node I next).rv Ko [JA Ko, L, JB Ko] ψ +
            (Tree.node I next).rv Ko [JA Ko, JB Ko, L] ψ +
            (Tree.node I next).rv Ko [JC L, JB Ko] ψ) (Sigma.mk l π) := by
      intro l π
      rw [Tree.tOp_node, Tree.qsp_rv_node_slice, ih]
      simp only [Pi.add_apply, Tree.qsp_rv_node_apply]
    funext p
    obtain ⟨l, π⟩ := p
    exact key l π

end
end ICO.BudgetQueryTree
