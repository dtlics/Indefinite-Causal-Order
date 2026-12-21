import Indefinite.QCPathSpace

/-!
# Proposition 8: path operators with several replaced calls

Blueprint module for the proof of Proposition 8 (`Indefinite.qubit_cubic_lower_bound`).

For an oracle Kraus pair `Ko` and a list `Js = [J₁, …, J_k]` of pairs `J_i : Fin 2 → CMatrix H`,
`tree.repOp Ko Js π` is the sum, over all choices of `k` query positions `t₁ < … < t_k` along the
path `π` (root first), of the path operator in which the Kraus operator `Ko_{j}` used at position
`t_i` is replaced by `(J_i)_{j}` (`j` the oracle bit of `π` there).  The paper: "Replace `D` at `k`
increasing positions by a fixed list of contractions `J`".

* `repOp_nil` : no replacement gives `pathOp`;
* `sum_pathOp_adj_repOp` : if the last replacement is centred (`∑_j Ko_jᴴ J_j = 0`, "`D†J = 0`"),
  then `∑_π T_πᴴ R_π = 0` ("Cancel backwards to the last chosen position");
* `pathOp_add_smul` : `pathOp (Ko + z L)` is the polynomial `∑_k z^k repOp (L, …, L)`;
* `pathOp_smul_family` : rescaling the Kraus operators rescales every path operator
  ("On a history with m zeros this multiplies the physical vector by `(1+|z|²)^{m/2}`").
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite
noncomputable section
universe u

section families
variable {H : Type u} [Fintype H] [DecidableEq H]

/-- `J` is centred against the oracle family `Ko`: `∑_j Ko_jᴴ J_j = 0` (the paper's `D†J = 0`). -/
def IsCentered (Ko J : Fin 2 → CMatrix H) : Prop := ∑ j, (Ko j)ᴴ * J j = 0

/-- `J` is a contraction: `∑_j ‖J_j ψ‖² ≤ ‖ψ‖²` for every `ψ`. -/
def IsContr (J : Fin 2 → CMatrix H) : Prop := ∀ ψ : H → ℂ, ∑ j, vsq (J j *ᵥ ψ) ≤ vsq ψ

/-- The replacement `W† D` of the paper (`W = |0⟩⟨1|` on the oracle bit): the call reads `Ko₀` but
records oracle bit `1`. -/
def JA (Ko : Fin 2 → CMatrix H) : Fin 2 → CMatrix H := ![0, Ko 0]

/-- The replacement `W D`: the call reads `Ko₁` but records oracle bit `0`. -/
def JB (Ko : Fin 2 → CMatrix H) : Fin 2 → CMatrix H := ![Ko 1, 0]

/-- The replacement `W† L`: the call applies `L₀` but records oracle bit `1`. -/
def JC (L : Fin 2 → CMatrix H) : Fin 2 → CMatrix H := ![0, L 0]

end families

end
end Indefinite

namespace Indefinite.QCRepOpAux

/-- The squared norm `‖v‖²`, as a complex number, is `⟨v, v⟩ = star v ⬝ᵥ v`. -/
theorem ofReal_vsq {X : Type*} [Fintype X] (v : X → ℂ) :
    ((vsq v : ℝ) : ℂ) = star v ⬝ᵥ v := by
  rw [vsq, Complex.ofReal_sum]
  show _ = ∑ x, star v x * v x
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Pi.star_apply, Complex.ofReal_pow, ← Complex.conj_mul', starRingEnd_apply]

end Indefinite.QCRepOpAux

namespace ICO.BudgetQueryTree
noncomputable section
universe u

open Indefinite

variable {H O : Type u} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]

/-- Path operators with the calls at `Js.length` increasing positions replaced by the members of
`Js` (in order, root first).  `repOp Ko [] = pathOp Ko`. -/
def Tree.repOp (Ko : Fin 2 → CMatrix H) {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B]
    (tree : Tree H O q B) : List (Fin 2 → CMatrix H) → tree.Path → Matrix O B ℂ := by
  induction tree with
  | @stop q B _ _ after =>
      exact fun Js k => match Js with
        | [] => channelKraus after k
        | _ :: _ => 0
  | query b after ih =>
      exact fun Js p => ih Js p.2 * Ko p.1.down +
        (match Js with
          | [] => 0
          | J :: Js' => ih Js' p.2 * J p.1.down)
  | @node q B C L _ _ _ _ _ _ I next ih => exact fun Js p => ih p.1 Js p.2 * I.op p.1

/-! ### Unfolding lemmas -/

section unfold
variable {q : ℕ} {B C L : Type u} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype L] [DecidableEq L]

theorem Tree.repOp_stop_nil (Ko : Fin 2 → CMatrix H) (after : Channel B O) (k : B × O) :
    (Tree.stop after : Tree H O q B).repOp Ko [] k = channelKraus after k := rfl

theorem Tree.repOp_stop_cons (Ko : Fin 2 → CMatrix H) (after : Channel B O)
    (J : Fin 2 → CMatrix H) (Js : List (Fin 2 → CMatrix H)) (k : B × O) :
    (Tree.stop after : Tree H O q B).repOp Ko (J :: Js) k = 0 := rfl

theorem Tree.repOp_query_nil (Ko : Fin 2 → CMatrix H) (b : Bool) (after : Tree H O q H)
    (j : ULift.{u} (Fin 2)) (π : after.Path) :
    (Tree.query b after).repOp Ko [] (j, π) = after.repOp Ko [] π * Ko j.down :=
  add_zero _

theorem Tree.repOp_query_cons (Ko : Fin 2 → CMatrix H) (b : Bool) (after : Tree H O q H)
    (J : Fin 2 → CMatrix H) (Js : List (Fin 2 → CMatrix H)) (j : ULift.{u} (Fin 2))
    (π : after.Path) :
    (Tree.query b after).repOp Ko (J :: Js) (j, π) =
      after.repOp Ko (J :: Js) π * Ko j.down + after.repOp Ko Js π * J j.down := rfl

theorem Tree.repOp_node (Ko : Fin 2 → CMatrix H)
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → Tree H O q C)
    (Js : List (Fin 2 → CMatrix H)) (l : L) (π : (next l).Path) :
    (Tree.node I next).repOp Ko Js (Sigma.mk l π) = (next l).repOp Ko Js π * I.op l := rfl

end unfold

variable {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B]

/-- The path vectors `π ↦ R_π ψ` of a replacement list. -/
def Tree.rv (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B) (Js : List (Fin 2 → CMatrix H))
    (ψ : B → ℂ) : tree.Path → O → ℂ :=
  fun π => tree.repOp Ko Js π *ᵥ ψ

/-- The path vectors `π ↦ T_π ψ` of the purified circuit. -/
def Tree.pv (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B) (ψ : B → ℂ) : tree.Path → O → ℂ :=
  fun π => tree.pathOp Ko π *ᵥ ψ

/-- No replacement: the path operators themselves. -/
theorem Tree.repOp_nil (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B) :
    tree.repOp Ko [] = tree.pathOp Ko := by
  induction tree with
  | stop after => rfl
  | query b after ih =>
    funext p
    obtain ⟨j, π⟩ := p
    rw [Tree.repOp_query_nil, Tree.pathOp_query, ih]
  | node I next ih =>
    funext p
    obtain ⟨l, π⟩ := p
    rw [Tree.repOp_node, Tree.pathOp_node, ih l]

theorem Tree.rv_nil (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B) (ψ : B → ℂ) :
    tree.rv Ko [] ψ = tree.pv Ko ψ := by
  funext π
  simp only [Tree.rv, Tree.pv, Tree.repOp_nil]

/-- A path makes at most `q` calls, so more than `q` replacements give zero. -/
theorem Tree.repOp_eq_zero_of_length (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B)
    (Js : List (Fin 2 → CMatrix H)) (h : q < Js.length) (π : tree.Path) :
    tree.repOp Ko Js π = 0 := by
  induction tree generalizing Js with
  | stop after =>
    rcases Js with _ | ⟨J, Js'⟩
    · simp at h
    · exact Tree.repOp_stop_cons Ko after J Js' π
  | @query n b after ih =>
    obtain ⟨j, π⟩ := π
    rcases Js with _ | ⟨J, Js'⟩
    · simp at h
    · have h' : n < Js'.length := by
        simp only [List.length_cons] at h
        omega
      have h'' : n < (J :: Js').length := by
        simp only [List.length_cons]
        omega
      rw [Tree.repOp_query_cons, ih (J :: Js') h'' π, ih Js' h' π, Matrix.zero_mul,
        Matrix.zero_mul, add_zero]
  | node I next ih =>
    obtain ⟨l, π⟩ := π
    rw [Tree.repOp_node, ih l Js h π, Matrix.zero_mul]

/-- The purified circuit is an isometry: `∑_π ‖T_π ψ‖² = ‖ψ‖²`. -/
theorem Tree.psq_pv (Ko : Fin 2 → CMatrix H) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1)
    (tree : Tree H O q B) (ψ : B → ℂ) : psq (tree.pv Ko ψ) = vsq ψ := by
  apply Complex.ofReal_injective
  calc ((psq (tree.pv Ko ψ) : ℝ) : ℂ)
      = ∑ π, star ψ ⬝ᵥ (((tree.pathOp Ko π)ᴴ * tree.pathOp Ko π) *ᵥ ψ) := by
        rw [psq, Complex.ofReal_sum]
        refine Finset.sum_congr rfl (fun π _ => ?_)
        show ((vsq (tree.pathOp Ko π *ᵥ ψ) : ℝ) : ℂ) = _
        rw [QCRepOpAux.ofReal_vsq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec]
    _ = star ψ ⬝ᵥ ((∑ π, (tree.pathOp Ko π)ᴴ * tree.pathOp Ko π) *ᵥ ψ) := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
    _ = ((vsq ψ : ℝ) : ℂ) := by
        rw [Tree.pathOp_complete Ko hK tree, Matrix.one_mulVec, QCRepOpAux.ofReal_vsq]

/-- **Cancellation at the last replaced position** ("Cancel backwards to the last chosen
position.  There we find `D†WD = 0` or `D†L = 0`"): if the last member of a nonempty replacement
list is centred, the replaced path operators are orthogonal to the path operators. -/
theorem Tree.sum_pathOp_adj_repOp (Ko : Fin 2 → CMatrix H) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1)
    (tree : Tree H O q B) (Js : List (Fin 2 → CMatrix H)) (hne : Js ≠ [])
    (hc : IsCentered Ko (Js.getLast hne)) :
    ∑ π, (tree.pathOp Ko π)ᴴ * tree.repOp Ko Js π = 0 := by
  induction tree generalizing Js with
  | stop after =>
    obtain ⟨J, Js', rfl⟩ := List.exists_cons_of_ne_nil hne
    exact Finset.sum_eq_zero (fun k _ => by rw [Tree.repOp_stop_cons, Matrix.mul_zero])
  | @query n b after ih =>
    obtain ⟨J, Js', rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [Tree.sum_path_query]
    calc ∑ j : ULift.{u} (Fin 2), ∑ π : after.Path,
          ((Tree.query b after).pathOp Ko (j, π))ᴴ *
            (Tree.query b after).repOp Ko (J :: Js') (j, π)
        = ∑ j : ULift.{u} (Fin 2),
            ((Ko j.down)ᴴ * (∑ π : after.Path, (after.pathOp Ko π)ᴴ *
                after.repOp Ko (J :: Js') π) * Ko j.down +
              (Ko j.down)ᴴ * (∑ π : after.Path, (after.pathOp Ko π)ᴴ *
                after.repOp Ko Js' π) * J j.down) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun π _ => ?_)
          rw [Tree.pathOp_query, Tree.repOp_query_cons, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = ∑ j : ULift.{u} (Fin 2), (Ko j.down)ᴴ *
            (∑ π : after.Path, (after.pathOp Ko π)ᴴ * after.repOp Ko Js' π) * J j.down := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [ih (J :: Js') hne hc, Matrix.mul_zero, Matrix.zero_mul, zero_add]
      _ = 0 := by
          rcases Js' with _ | ⟨J', Js''⟩
          · have hc' : ∑ j, (Ko j)ᴴ * J j = 0 := hc
            rw [Tree.repOp_nil, Tree.pathOp_complete Ko hK after]
            simp only [Matrix.mul_one]
            exact (Equiv.sum_comp Equiv.ulift (fun j => (Ko j)ᴴ * J j)).trans hc'
          · rw [ih (J' :: Js'') (List.cons_ne_nil J' Js'') hc]
            simp only [Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero]
  | node I next ih =>
    rw [Tree.sum_path_node]
    calc ∑ l, ∑ π : (next l).Path,
          ((Tree.node I next).pathOp Ko ⟨l, π⟩)ᴴ * (Tree.node I next).repOp Ko Js ⟨l, π⟩
        = ∑ l, (I.op l)ᴴ *
            (∑ π : (next l).Path, ((next l).pathOp Ko π)ᴴ * (next l).repOp Ko Js π) *
              I.op l := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl (fun π _ => ?_)
          rw [Tree.pathOp_node, Tree.repOp_node, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = 0 := by
          refine Finset.sum_eq_zero (fun l _ => ?_)
          rw [ih l Js hne hc, Matrix.mul_zero, Matrix.zero_mul]

/-- **Polynomial expansion** of the path operators of the unnormalized family `Ko + z L`
("the polynomial `v₁(z)` obtained by inserting the unnormalized map `D + zL`"). -/
theorem Tree.pathOp_add_smul (Ko L : Fin 2 → CMatrix H) (z : ℂ) (tree : Tree H O q B)
    (π : tree.Path) :
    tree.pathOp (fun j => Ko j + z • L j) π =
      ∑ k ∈ Finset.range (q + 1), z ^ k • tree.repOp Ko (List.replicate k L) π := by
  induction tree with
  | stop after =>
    rw [Finset.sum_range_succ', Finset.sum_eq_zero, zero_add, pow_zero, one_smul]
    · rfl
    · intro k _
      rw [List.replicate_succ, Tree.repOp_stop_cons, smul_zero]
  | @query n b after ih =>
    obtain ⟨i, π⟩ := π
    have hz : after.repOp Ko (List.replicate (n + 1) L) π = 0 :=
      Tree.repOp_eq_zero_of_length Ko after _ (by simp) π
    have ih2 : after.pathOp (fun j => Ko j + z • L j) π =
        ∑ k ∈ Finset.range (n + 1 + 1), z ^ k • after.repOp Ko (List.replicate k L) π := by
      rw [Finset.sum_range_succ, hz, smul_zero, add_zero, ih π]
    have hQ : ∀ k : ℕ, (Tree.query b after).repOp Ko (List.replicate (k + 1) L) (i, π) =
        after.repOp Ko (List.replicate (k + 1) L) π * Ko i.down +
          after.repOp Ko (List.replicate k L) π * L i.down := fun k => rfl
    have hQ0 : (Tree.query b after).repOp Ko (List.replicate 0 L) (i, π) =
        after.repOp Ko (List.replicate 0 L) π * Ko i.down := add_zero _
    calc (Tree.query b after).pathOp (fun j => Ko j + z • L j) (i, π)
        = after.pathOp (fun j => Ko j + z • L j) π * Ko i.down +
            after.pathOp (fun j => Ko j + z • L j) π * (z • L i.down) := by
          rw [Tree.pathOp_query, Matrix.mul_add]
      _ = (∑ k ∈ Finset.range (n + 1 + 1), z ^ k • after.repOp Ko (List.replicate k L) π) *
              Ko i.down +
            (∑ k ∈ Finset.range (n + 1), z ^ k • after.repOp Ko (List.replicate k L) π) *
              (z • L i.down) := by
          rw [← ih2, ← ih π]
      _ = ∑ k ∈ Finset.range (n + 1 + 1),
            z ^ k • (Tree.query b after).repOp Ko (List.replicate k L) (i, π) := by
          rw [Finset.sum_range_succ'
              (fun k => z ^ k • (Tree.query b after).repOp Ko (List.replicate k L) (i, π)),
            Finset.sum_range_succ' (fun k => z ^ k • after.repOp Ko (List.replicate k L) π)
              (n + 1)]
          simp only [hQ, hQ0, Matrix.add_mul, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul,
            smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib, ← pow_succ']
          abel
  | node I next ih =>
    obtain ⟨l, π⟩ := π
    rw [Tree.pathOp_node, ih l π, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Tree.repOp_node, Matrix.smul_mul]

/-- **Rescaled Kraus operators** rescale every path operator by a scalar of modulus squared at
most `μ^q` ("On a history with `m` zeros this multiplies the physical vector by
`(1+|z|²)^{m/2}`"). -/
theorem Tree.pathOp_smul_family (Ko : Fin 2 → CMatrix H) (c : Fin 2 → ℂ) {μ : ℝ} (hμ : 1 ≤ μ)
    (hc : ∀ j, ‖c j‖ ^ 2 ≤ μ) (tree : Tree H O q B) (π : tree.Path) :
    ∃ w : ℂ, tree.pathOp (fun j => c j • Ko j) π = w • tree.pathOp Ko π ∧ ‖w‖ ^ 2 ≤ μ ^ q := by
  induction tree with
  | stop after =>
    refine ⟨1, (one_smul ℂ _).symm, ?_⟩
    rw [norm_one, one_pow]
    exact one_le_pow₀ hμ
  | @query n b after ih =>
    obtain ⟨i, π⟩ := π
    obtain ⟨w, hw, hwn⟩ := ih π
    refine ⟨w * c i.down, ?_, ?_⟩
    · rw [Tree.pathOp_query, Tree.pathOp_query, hw, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    · rw [norm_mul, mul_pow, pow_succ μ n]
      exact mul_le_mul hwn (hc i.down) (sq_nonneg _) (pow_nonneg (by linarith) _)
  | node I next ih =>
    obtain ⟨l, π⟩ := π
    obtain ⟨w, hw, hwn⟩ := ih l π
    refine ⟨w, ?_, hwn⟩
    rw [Tree.pathOp_node, Tree.pathOp_node, hw, Matrix.smul_mul]

end
end ICO.BudgetQueryTree
