import Indefinite.LAppQubitPair

/-!
# Box-restricted replacements on a two-box tree (`LAppQubitPairTiltA`)

Tier C module, the first part of `LAppQubitPairTilt` (consumers import
`Indefinite.LAppQubitPairTilt`, which imports this file).

**Plan.** Tier C outline Part 5.10, row `LAppQubitPairTilt` ("[S2] steps 4–9"),
resolutions R25 (generalise the QC track to two Kraus families; the QC files are not edited) and
P51 (the time order of the cross operator `T`); lower-bound appendix outline §5.5
(`LAppQubitPairTilt`: `T_h_orth`, `T_norms`) and the route of `[S2]` in Part 2, steps (6)–(7),
with FL37 ("`⟨v_0|T|h⟩ = 0`: for `(s < t, j)`, cancel to the last position"; "Norms by 'distinct
last positions are orthogonal' + induction").

**Paper.** Appendix A (`sec:bitprecision`, proof of Proposition 8): "Cancel backwards to the last
chosen position", "In the sum over choices, distinct last positions are orthogonal".  Appendix F
(`app:separate`): "The same last-position argument gives `‖T v₀‖, ‖T† v₀‖ ≤ √(mℓ)`,
`‖T h‖ = O(√(mℓ(m+ℓ)))`".

## Why per-box counts

The QC track (`QCRepOp`, `QCShiftPaths`, `QCRepBound`) replaces the Kraus pair at increasing
positions of any box and bounds the result by powers of the budget `q` of the tree type.  Here
the cross operator `T = crossOp` (`LAppQubitPairA`) pairs a call of one box with a later call of
the other box, and the norms must count the calls of each box on a path (`TC.boxCalls`): with the
budget `q ≥ M_A + M_B` the QC bounds would only give `ε ≳ 1/M_B³`.  So each member of a
replacement list carries a tag: `some c` (it sits at a call of box `c`; `false` = `A`,
`true` = `B`) or `none` (it sits at any call).

## Contents

* `qpt_boxCount t tree`: `TC.boxCalls c tree` for `t = some c`, `boxCalls false + boxCalls true`
  for `t = none` (a bound for the number of calls on every path).
* `repOpB Ko tree Js`, `rvB`: replaced path operators and path vectors for tagged lists, with
  their unfolding lemmas; `repOpB_nil`, `rvB_nil` (no replacement: `Tree.pathOp`, `Tree.pv`);
  `repOpB_none`, `rvB_none` (all tags `none`: the QC `Tree.repOp`, `Tree.rv`).
* `pinner_pv_rvB_eq_zero`: the path vectors are orthogonal to a replacement whose last member is
  centred ("cancel backwards to the last chosen position").
* `lowerOpB_pv`, `raiseOpB_pv`, `crossOp_pv`, `crossAdj_pv`: the lowering and raising at the
  calls of one box, `T` and `T†` on the path vectors `v = (T_π ψ)_π`, e.g.
  `T v = ∑_c R^{[(c, W†D), (!c, WD)]} ψ` (the earlier position `s` is a call of box `c`, the later
  one `t` a call of box `!c`).  `lowerOpB_rv_single`, `crossOp_rv_single`: the same on
  `h = R^{[L]} ψ` for a replacement `L` with `L₁ = 0` ("If `L` lands at `t`, our choice of
  orientation gives `WL = 0`"); `pinner_pv_crossOp_rv`: `⟨v_φ, T h⟩ = 0` (step (6)).
* `repOpB_bound`: `‖R^{Js} ψ‖² ≤ ∏_{(t, J) ∈ Js} qpt_boxCount t · ‖ψ‖²` for centred contractions
  ("Grouping by that position and inducting on `k`", with the count of the admissible calls of
  each member instead of `q`).
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT ICO.BudgetQueryTree

namespace Indefinite.LApp
noncomputable section

variable {H O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]

/-! ### Tags and counts -/

/-- The largest number of calls on a path that a replacement with tag `t` may use: the calls of
box `c` for `t = some c` (`TC.boxCalls c`), all calls for `t = none`
(`boxCalls false + boxCalls true`, which bounds the number of calls on every path). -/
def qpt_boxCount (t : Option Bool) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (tree : Tree H O q B) : ℕ :=
  match t with
  | none => TC.boxCalls false tree + TC.boxCalls true tree
  | some c => TC.boxCalls c tree

@[simp] theorem boxCount_none {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (tree : Tree H O q B) :
    qpt_boxCount none tree = TC.boxCalls false tree + TC.boxCalls true tree := rfl

@[simp] theorem boxCount_some (c : Bool) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (tree : Tree H O q B) : qpt_boxCount (some c) tree = TC.boxCalls c tree := rfl

/-! ### Replacements with tagged lists -/

/-- **Box-restricted replaced path operators.**  `repOpB Ko tree Js π` is the path operator of `π`
with the Kraus pair `Ko` at every call, except at `Js.length` increasing positions (root first),
where the members `(t, J)` of `Js` replace `Ko` by `J` in order; a member with tag `some c` may
only sit at a call of box `c` (`query c`), a member with tag `none` at any call.  With every tag
`none` this is the QC `Tree.repOp` (`repOpB_none`), and `repOpB Ko tree [] = Tree.pathOp Ko`
(`repOpB_nil`). -/
def repOpB (Ko : Fin 2 → CMatrix H) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (tree : Tree H O q B) :
    List (Option Bool × (Fin 2 → CMatrix H)) → tree.Path → Matrix O B ℂ := by
  induction tree with
  | @stop q B _ _ after =>
      exact fun Js k => match Js with
        | [] => channelKraus after k
        | _ :: _ => 0
  | query b after ih =>
      exact fun Js p => ih Js p.2 * Ko p.1.down +
        (match Js with
          | [] => 0
          | J :: Js' => if J.1 = none ∨ J.1 = some b then ih Js' p.2 * J.2 p.1.down else 0)
  | @node q B C L _ _ _ _ _ _ I next ih => exact fun Js p => ih p.1 Js p.2 * I.op p.1

/-- The path vectors `π ↦ R^{Js}_π ψ` of a tagged replacement list. -/
def rvB (Ko : Fin 2 → CMatrix H) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (tree : Tree H O q B) (Js : List (Option Bool × (Fin 2 → CMatrix H))) (ψ : B → ℂ) :
    tree.Path → O → ℂ :=
  fun π => repOpB Ko tree Js π *ᵥ ψ

section unfold
variable {q : ℕ} {B C L : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype L] [DecidableEq L]

theorem repOpB_stop_nil (Ko : Fin 2 → CMatrix H) (after : Channel B O) (k : B × O) :
    repOpB Ko (Tree.stop after : Tree H O q B) [] k = channelKraus after k := rfl

theorem repOpB_stop_cons (Ko : Fin 2 → CMatrix H) (after : Channel B O)
    (J : Option Bool × (Fin 2 → CMatrix H)) (Js : List (Option Bool × (Fin 2 → CMatrix H)))
    (k : B × O) : repOpB Ko (Tree.stop after : Tree H O q B) (J :: Js) k = 0 := rfl

theorem repOpB_query_nil (Ko : Fin 2 → CMatrix H) (b : Bool) (after : Tree H O q H)
    (j : ULift.{0} (Fin 2)) (π : after.Path) :
    repOpB Ko (Tree.query b after) [] (j, π) = repOpB Ko after [] π * Ko j.down :=
  add_zero _

theorem repOpB_query_cons (Ko : Fin 2 → CMatrix H) (b : Bool) (after : Tree H O q H)
    (J : Option Bool × (Fin 2 → CMatrix H)) (Js : List (Option Bool × (Fin 2 → CMatrix H)))
    (j : ULift.{0} (Fin 2)) (π : after.Path) :
    repOpB Ko (Tree.query b after) (J :: Js) (j, π) =
      repOpB Ko after (J :: Js) π * Ko j.down +
        (if J.1 = none ∨ J.1 = some b then repOpB Ko after Js π * J.2 j.down else 0) := rfl

theorem repOpB_node (Ko : Fin 2 → CMatrix H) (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (Js : List (Option Bool × (Fin 2 → CMatrix H))) (l : L)
    (π : (next l).Path) :
    repOpB Ko (ICO.BudgetQueryTree.Tree.node I next) Js (Sigma.mk l π) =
      repOpB Ko (next l) Js π * I.op l := rfl

end unfold

variable {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]

/-- No replacement: the path operators themselves. -/
theorem repOpB_nil (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B) :
    repOpB Ko tree [] = tree.pathOp Ko := by
  induction tree with
  | stop after => rfl
  | query b after ih =>
    funext p
    obtain ⟨j, π⟩ := p
    rw [repOpB_query_nil, Tree.pathOp_query, ih]
  | node I next ih =>
    funext p
    obtain ⟨l, π⟩ := p
    rw [repOpB_node, Tree.pathOp_node, ih l]

theorem rvB_nil (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B) (ψ : B → ℂ) :
    rvB Ko tree [] ψ = tree.pv Ko ψ := by
  funext π
  simp only [rvB, Tree.pv, repOpB_nil]

section tiltA_helpers

omit [DecidableEq H] in
private theorem ta_JA_mulVec (Ko : Fin 2 → CMatrix H) (j : Fin 2) (ψ : H → ℂ) :
    JA Ko j *ᵥ ψ = if j = 1 then Ko 0 *ᵥ ψ else 0 := by
  fin_cases j <;> simp [JA]

omit [DecidableEq H] in
private theorem ta_JB_mulVec (Ko : Fin 2 → CMatrix H) (j : Fin 2) (ψ : H → ℂ) :
    JB Ko j *ᵥ ψ = if j = 0 then Ko 1 *ᵥ ψ else 0 := by
  fin_cases j <;> simp [JB]

omit [DecidableEq H] in
private theorem ta_JC_mulVec (L : Fin 2 → CMatrix H) (j : Fin 2) (ψ : H → ℂ) :
    JC L j *ᵥ ψ = if j = 1 then L 0 *ᵥ ψ else 0 := by
  fin_cases j <;> simp [JC]

private theorem ta_vsq_zero {X : Type*} [Fintype X] : vsq (0 : X → ℂ) = 0 := by
  simp [vsq]

private theorem ta_vsq_eq_dot {X : Type*} [Fintype X] (v : X → ℂ) :
    (vsq v : ℂ) = star v ⬝ᵥ v := by
  simp only [vsq, dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Complex.conj_mul', starRingEnd_apply]

private theorem ta_sum_dot_mulVec {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι]
    (K J : ι → Matrix X Y ℂ) (a b : Y → ℂ) :
    ∑ i, star (K i *ᵥ a) ⬝ᵥ (J i *ᵥ b) = star a ⬝ᵥ ((∑ i, (K i)ᴴ * J i) *ᵥ b) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]

private theorem ta_sum_vsq_mulVec {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι]
    [DecidableEq Y] (K : ι → Matrix X Y ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) (ψ : Y → ℂ) :
    ∑ i, vsq (K i *ᵥ ψ) = vsq ψ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [ta_vsq_eq_dot]
  rw [ta_sum_dot_mulVec, hK, Matrix.one_mulVec]

private theorem ta_sum_vsq_add {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι]
    (K J : ι → Matrix X Y ℂ) (h : ∑ i, (K i)ᴴ * J i = 0) (a b : Y → ℂ) :
    ∑ i, vsq (K i *ᵥ a + J i *ᵥ b) = ∑ i, vsq (K i *ᵥ a) + ∑ i, vsq (J i *ᵥ b) := by
  have h1 : ∑ i, star (K i *ᵥ a) ⬝ᵥ (J i *ᵥ b) = 0 := by
    rw [ta_sum_dot_mulVec, h, Matrix.zero_mulVec, dotProduct_zero]
  have h' : ∑ i, (J i)ᴴ * K i = 0 := by
    have h2 := congrArg Matrix.conjTranspose h
    rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_zero] at h2
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h2
  have h2 : ∑ i, star (J i *ᵥ b) ⬝ᵥ (K i *ᵥ a) = 0 := by
    rw [ta_sum_dot_mulVec, h', Matrix.zero_mulVec, dotProduct_zero]
  have key : ∀ i, (vsq (K i *ᵥ a + J i *ᵥ b) : ℂ) = (vsq (K i *ᵥ a) : ℂ) +
      (vsq (J i *ᵥ b) : ℂ) + (star (K i *ᵥ a) ⬝ᵥ (J i *ᵥ b) + star (J i *ᵥ b) ⬝ᵥ (K i *ᵥ a)) := by
    intro i
    rw [ta_vsq_eq_dot, ta_vsq_eq_dot, ta_vsq_eq_dot, star_add, add_dotProduct,
      dotProduct_add, dotProduct_add]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum, Complex.ofReal_sum,
    Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, h1, h2]
  simp

private theorem ta_sum_ulift {α : Type*} [AddCommMonoid α] (g : Fin 2 → α) :
    ∑ j : ULift.{0} (Fin 2), g j.down = ∑ j, g j :=
  Equiv.sum_comp Equiv.ulift g

private theorem ta_pv_zero (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B) :
    tree.pv Ko 0 = 0 := by
  funext π
  exact Matrix.mulVec_zero _

private theorem ta_rv_zero (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B)
    (Js : List (Fin 2 → CMatrix H)) : tree.rv Ko Js 0 = 0 := by
  funext π
  exact Matrix.mulVec_zero _

private theorem ta_pv_zero_apply (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B) (π : tree.Path) :
    tree.pv Ko 0 π = 0 :=
  Matrix.mulVec_zero _

private theorem ta_rvB_zero_apply (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B)
    (Js : List (Option Bool × (Fin 2 → CMatrix H))) (π : tree.Path) :
    rvB Ko tree Js 0 π = 0 :=
  Matrix.mulVec_zero _

private theorem ta_rvB_stop_cons (Ko : Fin 2 → CMatrix H) (after : Channel B O)
    (J : Option Bool × (Fin 2 → CMatrix H)) (Js : List (Option Bool × (Fin 2 → CMatrix H)))
    (ψ : B → ℂ) : rvB Ko (Tree.stop after : Tree H O q B) (J :: Js) ψ = 0 := by
  funext k
  exact Matrix.zero_mulVec ψ

private theorem ta_pv_query_apply (Ko : Fin 2 → CMatrix H) (b : Bool) (after : Tree H O q H)
    (ψ : H → ℂ) (j : ULift.{0} (Fin 2)) (π : after.Path) :
    (Tree.query b after).pv Ko ψ (j, π) = after.pv Ko (Ko j.down *ᵥ ψ) π := by
  show (after.pathOp Ko π * Ko j.down) *ᵥ ψ = after.pathOp Ko π *ᵥ (Ko j.down *ᵥ ψ)
  rw [Matrix.mulVec_mulVec]

private theorem ta_rv_query_apply (Ko : Fin 2 → CMatrix H) (b : Bool) (after : Tree H O q H)
    (J : Fin 2 → CMatrix H) (Js : List (Fin 2 → CMatrix H)) (ψ : H → ℂ)
    (j : ULift.{0} (Fin 2)) (π : after.Path) :
    (Tree.query b after).rv Ko (J :: Js) ψ (j, π) =
      after.rv Ko (J :: Js) (Ko j.down *ᵥ ψ) π + after.rv Ko Js (J j.down *ᵥ ψ) π := by
  show (after.repOp Ko (J :: Js) π * Ko j.down + after.repOp Ko Js π * J j.down) *ᵥ ψ =
    after.repOp Ko (J :: Js) π *ᵥ (Ko j.down *ᵥ ψ) + after.repOp Ko Js π *ᵥ (J j.down *ᵥ ψ)
  rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private theorem ta_rvB_query_apply (Ko : Fin 2 → CMatrix H) (b : Bool) (after : Tree H O q H)
    (J : Option Bool × (Fin 2 → CMatrix H)) (Js : List (Option Bool × (Fin 2 → CMatrix H)))
    (ψ : H → ℂ) (j : ULift.{0} (Fin 2)) (π : after.Path) :
    rvB Ko (Tree.query b after) (J :: Js) ψ (j, π) =
      rvB Ko after (J :: Js) (Ko j.down *ᵥ ψ) π +
        (if J.1 = none ∨ J.1 = some b then rvB Ko after Js (J.2 j.down *ᵥ ψ) π else 0) := by
  show (repOpB Ko after (J :: Js) π * Ko j.down +
      (if J.1 = none ∨ J.1 = some b then repOpB Ko after Js π * J.2 j.down else 0)) *ᵥ ψ = _
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
  split_ifs
  · rw [← Matrix.mulVec_mulVec]; rfl
  · rw [Matrix.zero_mulVec]; rfl

private theorem ta_lowerOpB_add {W : Type} (c : Bool) (tree : Tree H O q B)
    (f g : tree.Path → W → ℂ) : lowerOpB c tree (f + g) = lowerOpB c tree f + lowerOpB c tree g := by
  induction tree with
  | stop after =>
    funext k
    show (0 : W → ℂ) = 0 + 0
    rw [add_zero]
  | query b after ih =>
    funext p
    obtain ⟨j, π⟩ := p
    rw [Pi.add_apply, lowerOpB_query, lowerOpB_query, lowerOpB_query,
      show (fun π' : after.Path => (f + g) (j, π')) =
        (fun π' : after.Path => f (j, π')) + (fun π' : after.Path => g (j, π')) from rfl, ih]
    simp only [Pi.add_apply]
    split_ifs <;> abel
  | node I next ih =>
    funext p
    obtain ⟨l, π⟩ := p
    rw [Pi.add_apply, lowerOpB_node, lowerOpB_node, lowerOpB_node,
      show (fun π' : (next l).Path => (f + g) (Sigma.mk l π')) =
        (fun π' : (next l).Path => f (Sigma.mk l π')) +
          (fun π' : (next l).Path => g (Sigma.mk l π')) from rfl, ih l]
    rfl

private theorem ta_crossOp_add {W : Type} (tree : Tree H O q B)
    (f g : tree.Path → W → ℂ) : crossOp tree (f + g) = crossOp tree f + crossOp tree g := by
  induction tree with
  | stop after =>
    funext k
    show (0 : W → ℂ) = 0 + 0
    rw [add_zero]
  | query b after ih =>
    funext p
    obtain ⟨j, π⟩ := p
    rw [Pi.add_apply, crossOp_query, crossOp_query, crossOp_query,
      show (fun π' : after.Path => (f + g) (j, π')) =
        (fun π' : after.Path => f (j, π')) + (fun π' : after.Path => g (j, π')) from rfl,
      show (fun π' : after.Path => (f + g) (ULift.up 0, π')) =
        (fun π' : after.Path => f (ULift.up 0, π')) +
          (fun π' : after.Path => g (ULift.up 0, π')) from rfl,
      ih, ta_lowerOpB_add]
    simp only [Pi.add_apply]
    split_ifs <;> abel
  | node I next ih =>
    funext p
    obtain ⟨l, π⟩ := p
    rw [Pi.add_apply, crossOp_node, crossOp_node, crossOp_node,
      show (fun π' : (next l).Path => (f + g) (Sigma.mk l π')) =
        (fun π' : (next l).Path => f (Sigma.mk l π')) +
          (fun π' : (next l).Path => g (Sigma.mk l π')) from rfl, ih l]
    rfl

private theorem ta_sum_bool {α : Type*} [AddCommMonoid α] (b : Bool) (f : Bool → α) :
    ∑ c : Bool, f c = f b + f (!b) := by
  cases b <;> simp [add_comm]

private theorem ta_boxCount_query (t : Option Bool) (b : Bool) (after : Tree H O q H) :
    qpt_boxCount t (Tree.query b after) =
      qpt_boxCount t after + if t = none ∨ t = some b then 1 else 0 := by
  cases t with
  | none =>
    cases b <;> simp <;> omega
  | some c =>
    cases b <;> cases c <;> simp <;> omega

private theorem ta_boxCount_node_le (t : Option Bool) {C L : Type} [Fintype C] [DecidableEq C]
    [Fintype L] [DecidableEq L] (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (l : L) :
    qpt_boxCount t (next l) ≤ qpt_boxCount t (ICO.BudgetQueryTree.Tree.node I next) := by
  cases t with
  | none =>
    simp only [boxCount_none, TC.boxCalls_node]
    exact Nat.add_le_add
      (Finset.le_sup (f := fun l' => TC.boxCalls false (next l')) (Finset.mem_univ l))
      (Finset.le_sup (f := fun l' => TC.boxCalls true (next l')) (Finset.mem_univ l))
  | some c =>
    simp only [boxCount_some, TC.boxCalls_node]
    exact Finset.le_sup (f := fun l' => TC.boxCalls c (next l')) (Finset.mem_univ l)

private def taShift {V : Type*} [Zero V] (f : ℕ → V) : ℕ → V
  | 0 => 0
  | i + 1 => f i

private def taAdmits (b : Bool) (t : Option Bool) : Prop :=
  t = none ∨ t = some b

private instance (b : Bool) (t : Option Bool) : Decidable (taAdmits b t) :=
  inferInstanceAs (Decidable (t = none ∨ t = some b))

private def taHeadOp (b : Bool) (Js : List (Option Bool × (Fin 2 → CMatrix H))) (i : ℕ) :
    Fin 2 → CMatrix H :=
  match Js[i]? with
  | some J => if taAdmits b J.1 then J.2 else 0
  | none => 0

private def taAdmitsAt (b : Bool) (Js : List (Option Bool × (Fin 2 → CMatrix H))) (i : ℕ) :
    Prop :=
  match Js[i]? with
  | some J => taAdmits b J.1
  | none => False

private instance (b : Bool) (Js : List (Option Bool × (Fin 2 → CMatrix H))) (i : ℕ) :
    Decidable (taAdmitsAt b Js i) := by
  unfold taAdmitsAt
  cases Js[i]? <;> infer_instance

private def taInput (Ko : Fin 2 → CMatrix H) (b : Bool)
    (Js : List (Option Bool × (Fin 2 → CMatrix H))) (ψ : ℕ → H → ℂ) (j : Fin 2) (i : ℕ) :
    H → ℂ :=
  Ko j *ᵥ ψ i + taShift (fun i' => taHeadOp b Js i' j *ᵥ ψ i') i

private def taWeight (tree : Tree H O q B) (Js : List (Option Bool × (Fin 2 → CMatrix H)))
    (i : ℕ) : ℝ :=
  ((Js.drop i).map fun J => (qpt_boxCount J.1 tree : ℝ)).prod

private theorem taWeight_nonneg (tree : Tree H O q B)
    (Js : List (Option Bool × (Fin 2 → CMatrix H))) (i : ℕ) :
    0 ≤ taWeight tree Js i :=
  List.prod_nonneg fun _ hx => by
    obtain ⟨J, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.cast_nonneg _

private theorem taWeight_length (tree : Tree H O q B)
    (Js : List (Option Bool × (Fin 2 → CMatrix H))) :
    taWeight tree Js Js.length = 1 := by
  simp [taWeight]

private theorem taWeight_zero (tree : Tree H O q B)
    (Js : List (Option Bool × (Fin 2 → CMatrix H))) :
    taWeight tree Js 0 = (Js.map fun J => (qpt_boxCount J.1 tree : ℝ)).prod := by
  simp [taWeight]

private theorem taWeight_cons (tree : Tree H O q B)
    (Js : List (Option Bool × (Fin 2 → CMatrix H))) {i : ℕ} (hi : i < Js.length) :
    taWeight tree Js i = (qpt_boxCount (Js[i]).1 tree : ℝ) * taWeight tree Js (i + 1) := by
  simp only [taWeight, List.drop_eq_getElem_cons hi, List.map_cons, List.prod_cons]

private theorem taWeight_mono_list {α : Type*} (f g : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hfg : ∀ x, f x ≤ g x) (l : List α) :
    (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul (hfg a) ih (List.prod_nonneg fun _ hx => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hx; exact hf x)
      ((hf a).trans (hfg a))

private theorem taWeight_node_le {C L : Type} [Fintype C] [DecidableEq C] [Fintype L]
    [DecidableEq L] (I : ICO.InstrumentCompression.Instrument B C L) (next : L → Tree H O q C)
    (l : L) (Js : List (Option Bool × (Fin 2 → CMatrix H))) (i : ℕ) :
    taWeight (next l) Js i ≤ taWeight (ICO.BudgetQueryTree.Tree.node I next) Js i :=
  taWeight_mono_list
    (fun J : Option Bool × (Fin 2 → CMatrix H) => (qpt_boxCount J.1 (next l) : ℝ))
    (fun J : Option Bool × (Fin 2 → CMatrix H) =>
      (qpt_boxCount J.1 (ICO.BudgetQueryTree.Tree.node I next) : ℝ))
    (fun _ => Nat.cast_nonneg _)
    (fun J => Nat.cast_le.mpr (ta_boxCount_node_le J.1 I next l)) (Js.drop i)

private theorem taWeight_query_mono (b : Bool) (after : Tree H O q H)
    (Js : List (Option Bool × (Fin 2 → CMatrix H))) (i : ℕ) :
    taWeight after Js i ≤ taWeight (Tree.query b after) Js i :=
  taWeight_mono_list
    (fun J : Option Bool × (Fin 2 → CMatrix H) => (qpt_boxCount J.1 after : ℝ))
    (fun J : Option Bool × (Fin 2 → CMatrix H) => (qpt_boxCount J.1 (Tree.query b after) : ℝ))
    (fun _ => Nat.cast_nonneg _)
    (fun J => Nat.cast_le.mpr (by rw [ta_boxCount_query]; omega)) (Js.drop i)

private theorem taWeight_query_step (b : Bool) (after : Tree H O q H)
    (Js : List (Option Bool × (Fin 2 → CMatrix H))) (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∑ i ∈ Finset.range (Js.length + 1),
        taWeight after Js i * (v i + taShift (fun i' => if taAdmitsAt b Js i' then v i' else 0) i) ≤
      ∑ i ∈ Finset.range (Js.length + 1), taWeight (Tree.query b after) Js i * v i := by
  have hsplit : ∑ i ∈ Finset.range (Js.length + 1),
        taWeight after Js i *
          (v i + taShift (fun i' => if taAdmitsAt b Js i' then v i' else 0) i) =
      (∑ i ∈ Finset.range Js.length, taWeight after Js i * v i + v Js.length) +
        ∑ i ∈ Finset.range Js.length,
          taWeight after Js (i + 1) * (if taAdmitsAt b Js i then v i else 0) := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun i => taWeight after Js i * v i), taWeight_length, one_mul,
      Finset.sum_range_succ'
        (fun i => taWeight after Js i * taShift (fun i' => if taAdmitsAt b Js i' then v i' else 0) i)]
    simp [taShift]
  have hR : ∑ i ∈ Finset.range (Js.length + 1), taWeight (Tree.query b after) Js i * v i =
      ∑ i ∈ Finset.range Js.length, taWeight (Tree.query b after) Js i * v i + v Js.length := by
    rw [Finset.sum_range_succ, taWeight_length, one_mul]
  rw [hsplit, hR]
  have hterm : ∀ i ∈ Finset.range Js.length,
      taWeight after Js i * v i +
          taWeight after Js (i + 1) * (if taAdmitsAt b Js i then v i else 0) ≤
        taWeight (Tree.query b after) Js i * v i := by
    intro i hi
    have hi' : i < Js.length := Finset.mem_range.mp hi
    have hadm : taAdmitsAt b Js i ↔ taAdmits b (Js[i]).1 := by
      simp [taAdmitsAt, List.getElem?_eq_getElem hi']
    rw [taWeight_cons after Js hi', taWeight_cons (Tree.query b after) Js hi',
      ta_boxCount_query]
    have hcoeff : ((qpt_boxCount (Js[i]).1 after + if taAdmits b (Js[i]).1 then 1 else 0 : ℕ) : ℝ) =
        (qpt_boxCount (Js[i]).1 after : ℝ) + if taAdmits b (Js[i]).1 then 1 else 0 := by
      split_ifs <;> push_cast <;> rfl
    change ((qpt_boxCount (Js[i]).1 after : ℝ) * taWeight after Js (i + 1)) * v i +
        taWeight after Js (i + 1) * (if taAdmitsAt b Js i then v i else 0) ≤
      ((qpt_boxCount (Js[i]).1 after + if taAdmits b (Js[i]).1 then 1 else 0 : ℕ) : ℝ) *
        taWeight (Tree.query b after) Js (i + 1) * v i
    rw [hcoeff]
    have hL : (qpt_boxCount (Js[i]).1 after : ℝ) * taWeight after Js (i + 1) * v i +
          taWeight after Js (i + 1) * (if taAdmitsAt b Js i then v i else 0) =
        ((qpt_boxCount (Js[i]).1 after : ℝ) + if taAdmits b (Js[i]).1 then 1 else 0) *
          taWeight after Js (i + 1) * v i := by
      by_cases ha : taAdmits b (Js[i]).1
      · rw [if_pos (hadm.mpr ha), if_pos ha]; ring
      · rw [if_neg (mt hadm.mp ha), if_neg ha]; ring
    rw [hL]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (taWeight_query_mono b after Js (i + 1)) ?_) (hv i)
    have h1 : (0 : ℝ) ≤ qpt_boxCount (Js[i]).1 after := Nat.cast_nonneg _
    split_ifs <;> linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib] at hsum
  linarith

private theorem ta_headOp_facts (Ko : Fin 2 → CMatrix H) (b : Bool)
    (Js : List (Option Bool × (Fin 2 → CMatrix H)))
    (hJs : ∀ J ∈ Js, IsCentered Ko J.2 ∧ IsContr J.2) (i : ℕ) :
    IsCentered Ko (taHeadOp b Js i) ∧
      ∀ ψ : H → ℂ, ∑ j, vsq (taHeadOp b Js i j *ᵥ ψ) ≤ if taAdmitsAt b Js i then vsq ψ else 0 := by
  by_cases h : i < Js.length
  · have hget : Js[i]? = some Js[i] := List.getElem?_eq_getElem h
    have hmem : Js[i] ∈ Js := List.getElem_mem h
    by_cases ha : taAdmits b (Js[i]).1
    · have hh : taHeadOp b Js i = (Js[i]).2 := by simp [taHeadOp, hget, ha]
      have hadm : taAdmitsAt b Js i := by simp [taAdmitsAt, hget, ha]
      rw [hh]
      simp only [hadm, if_true]
      exact hJs _ hmem
    · have hh : taHeadOp b Js i = 0 := by simp [taHeadOp, hget, ha]
      rw [hh]
      refine ⟨?_, fun ψ => ?_⟩
      · show ∑ j, (Ko j)ᴴ * (0 : Fin 2 → CMatrix H) j = 0
        simp
      · simp only [Pi.zero_apply, Matrix.zero_mulVec, ta_vsq_zero, Finset.sum_const_zero]
        split_ifs
        · exact vsq_nonneg ψ
        · exact le_rfl
  · have hget : Js[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt h)
    have hh : taHeadOp b Js i = 0 := by simp [taHeadOp, hget]
    have hadm : ¬ taAdmitsAt b Js i := by simp [taAdmitsAt, hget]
    rw [hh]
    simp only [hadm, if_false]
    refine ⟨?_, fun ψ => ?_⟩
    · show ∑ j, (Ko j)ᴴ * (0 : Fin 2 → CMatrix H) j = 0
      simp
    · simp only [Pi.zero_apply, Matrix.zero_mulVec, ta_vsq_zero, Finset.sum_const_zero, le_refl]

private theorem ta_sum_input_le (Ko : Fin 2 → CMatrix H) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1) (b : Bool)
    (Js : List (Option Bool × (Fin 2 → CMatrix H)))
    (hJs : ∀ J ∈ Js, IsCentered Ko J.2 ∧ IsContr J.2) (ψ : ℕ → H → ℂ) (i : ℕ) :
    ∑ j, vsq (taInput Ko b Js ψ j i) ≤
      vsq (ψ i) + taShift (fun i' => if taAdmitsAt b Js i' then vsq (ψ i') else 0) i := by
  cases i with
  | zero =>
    simp only [taInput, taShift, add_zero]
    exact le_of_eq (ta_sum_vsq_mulVec Ko hK (ψ 0))
  | succ i =>
    obtain ⟨hc, hle⟩ := ta_headOp_facts Ko b Js hJs i
    simp only [taInput, taShift]
    rw [ta_sum_vsq_add Ko (taHeadOp b Js i) hc, ta_sum_vsq_mulVec Ko hK]
    linarith [hle (ψ i)]

private theorem ta_stopSumDrop (Ko : Fin 2 → CMatrix H) (after : Channel B O)
    (Js : List (Option Bool × (Fin 2 → CMatrix H))) (ψ : ℕ → B → ℂ) (κ : B × O) :
    ∑ i ∈ Finset.range (Js.length + 1),
        repOpB Ko (Tree.stop after : Tree H O q B) (Js.drop i) κ *ᵥ ψ i =
      channelKraus after κ *ᵥ ψ Js.length := by
  rw [Finset.sum_range_succ, List.drop_length, repOpB_stop_nil, Finset.sum_eq_zero, zero_add]
  intro i hi
  rw [List.drop_eq_getElem_cons (Finset.mem_range.mp hi), repOpB_stop_cons, Matrix.zero_mulVec]

private theorem ta_queryRepOpBDrop (Ko : Fin 2 → CMatrix H) (b : Bool) (after : Tree H O q H)
    (Js : List (Option Bool × (Fin 2 → CMatrix H))) (i : ℕ) (j : ULift.{0} (Fin 2))
    (π : after.Path) :
    repOpB Ko (Tree.query b after) (Js.drop i) (j, π) =
      repOpB Ko after (Js.drop i) π * Ko j.down +
        repOpB Ko after (Js.drop (i + 1)) π * taHeadOp b Js i j.down := by
  by_cases h : i < Js.length
  · rw [List.drop_eq_getElem_cons h, repOpB_query_cons]
    simp only [taHeadOp, List.getElem?_eq_getElem h, taAdmits]
    split_ifs <;> simp
  · have h1 : Js.drop i = [] := List.drop_of_length_le (by omega)
    have h2 : Js.drop (i + 1) = [] := List.drop_of_length_le (by omega)
    have h3 : taHeadOp b Js i = 0 := by
      simp [taHeadOp, List.getElem?_eq_none (show Js.length ≤ i by omega)]
    rw [h1, h2, h3, repOpB_query_nil, Pi.zero_apply, Matrix.mul_zero, add_zero]

private theorem ta_querySumDrop (Ko : Fin 2 → CMatrix H) (b : Bool) (after : Tree H O q H)
    (Js : List (Option Bool × (Fin 2 → CMatrix H))) (ψ : ℕ → H → ℂ) (j : ULift.{0} (Fin 2))
    (π : after.Path) :
    ∑ i ∈ Finset.range (Js.length + 1),
        repOpB Ko (Tree.query b after) (Js.drop i) (j, π) *ᵥ ψ i =
      ∑ i ∈ Finset.range (Js.length + 1),
        repOpB Ko after (Js.drop i) π *ᵥ taInput Ko b Js ψ j.down i := by
  simp only [ta_queryRepOpBDrop, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, taInput,
    Matrix.mulVec_add, Finset.sum_add_distrib]
  congr 1
  conv_lhs => rw [Finset.sum_range_succ]
  conv_rhs => rw [Finset.sum_range_succ']
  have hk : taHeadOp b Js Js.length = 0 := by
    simp [taHeadOp]
  simp only [taShift, hk, Pi.zero_apply, Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero]

private theorem ta_repOpB_multi_bound (Ko : Fin 2 → CMatrix H) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1)
    (Js : List (Option Bool × (Fin 2 → CMatrix H)))
    (hJs : ∀ J ∈ Js, IsCentered Ko J.2 ∧ IsContr J.2) (tree : Tree H O q B) (ψ : ℕ → B → ℂ) :
    psq (fun π => ∑ i ∈ Finset.range (Js.length + 1), repOpB Ko tree (Js.drop i) π *ᵥ ψ i) ≤
      ∑ i ∈ Finset.range (Js.length + 1), taWeight tree Js i * vsq (ψ i) := by
  induction tree with
  | @stop n B _ _ after =>
    have h1 : psq (fun π => ∑ i ∈ Finset.range (Js.length + 1),
        repOpB Ko (Tree.stop after : Tree H O n B) (Js.drop i) π *ᵥ ψ i) = vsq (ψ Js.length) := by
      simp only [psq]
      rw [Tree.sum_path_stop]
      simp only [ta_stopSumDrop]
      exact ta_sum_vsq_mulVec (channelKraus after) (channelKraus_complete after) _
    rw [h1, Finset.sum_range_succ, taWeight_length, one_mul]
    have h2 : 0 ≤ ∑ i ∈ Finset.range Js.length,
        taWeight (Tree.stop after : Tree H O n B) Js i * vsq (ψ i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (taWeight_nonneg _ _ _) (vsq_nonneg _)
    linarith
  | @query n b after ih =>
    have h1 : psq (fun π => ∑ i ∈ Finset.range (Js.length + 1),
        repOpB Ko (Tree.query b after) (Js.drop i) π *ᵥ ψ i) =
        ∑ j : ULift.{0} (Fin 2), psq (fun π => ∑ i ∈ Finset.range (Js.length + 1),
          repOpB Ko after (Js.drop i) π *ᵥ taInput Ko b Js ψ j.down i) := by
      simp only [psq]
      rw [Tree.sum_path_query]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun π _ => ?_
      rw [ta_querySumDrop]
    rw [h1]
    calc ∑ j : ULift.{0} (Fin 2), psq (fun π => ∑ i ∈ Finset.range (Js.length + 1),
          repOpB Ko after (Js.drop i) π *ᵥ taInput Ko b Js ψ j.down i)
        ≤ ∑ j : ULift.{0} (Fin 2), ∑ i ∈ Finset.range (Js.length + 1),
          taWeight after Js i * vsq (taInput Ko b Js ψ j.down i) :=
          Finset.sum_le_sum fun j _ => ih (taInput Ko b Js ψ j.down)
      _ = ∑ i ∈ Finset.range (Js.length + 1),
          taWeight after Js i * ∑ j : Fin 2, vsq (taInput Ko b Js ψ j i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact ta_sum_ulift fun j => taWeight after Js i * vsq (taInput Ko b Js ψ j i)
      _ ≤ ∑ i ∈ Finset.range (Js.length + 1), taWeight after Js i *
          (vsq (ψ i) + taShift (fun i' => if taAdmitsAt b Js i' then vsq (ψ i') else 0) i) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (ta_sum_input_le Ko hK b Js hJs ψ i)
              (taWeight_nonneg _ _ _)
      _ ≤ ∑ i ∈ Finset.range (Js.length + 1), taWeight (Tree.query b after) Js i * vsq (ψ i) :=
          taWeight_query_step b after Js (fun i => vsq (ψ i)) (fun i => vsq_nonneg _)
  | @node n B C L _ _ _ _ _ _ I next ih =>
    have h1 : psq (fun π => ∑ i ∈ Finset.range (Js.length + 1),
        repOpB Ko (ICO.BudgetQueryTree.Tree.node I next) (Js.drop i) π *ᵥ ψ i) =
        ∑ l, psq (fun π => ∑ i ∈ Finset.range (Js.length + 1),
          repOpB Ko (next l) (Js.drop i) π *ᵥ (I.op l *ᵥ ψ i)) := by
      simp only [psq]
      rw [Tree.sum_path_node]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun π _ => ?_
      simp only [repOpB_node, Matrix.mulVec_mulVec]
    rw [h1]
    calc ∑ l, psq (fun π => ∑ i ∈ Finset.range (Js.length + 1),
          repOpB Ko (next l) (Js.drop i) π *ᵥ (I.op l *ᵥ ψ i))
        ≤ ∑ l, ∑ i ∈ Finset.range (Js.length + 1),
          taWeight (next l) Js i * vsq (I.op l *ᵥ ψ i) :=
          Finset.sum_le_sum fun l _ => ih l (fun i => I.op l *ᵥ ψ i)
      _ ≤ ∑ l, ∑ i ∈ Finset.range (Js.length + 1),
          taWeight (ICO.BudgetQueryTree.Tree.node I next) Js i * vsq (I.op l *ᵥ ψ i) :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (taWeight_node_le I next l Js i) (vsq_nonneg _)
      _ = ∑ i ∈ Finset.range (Js.length + 1),
          taWeight (ICO.BudgetQueryTree.Tree.node I next) Js i * vsq (ψ i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, ta_sum_vsq_mulVec I.op I.complete]

private theorem ta_sum_pathOp_adj_repOpB (Ko : Fin 2 → CMatrix H) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1)
    (tree : Tree H O q B) (Js : List (Option Bool × (Fin 2 → CMatrix H))) (hne : Js ≠ [])
    (hc : IsCentered Ko (Js.getLast hne).2) :
    ∑ π, (tree.pathOp Ko π)ᴴ * repOpB Ko tree Js π = 0 := by
  induction tree generalizing Js with
  | stop after =>
    obtain ⟨J, Js', rfl⟩ := List.exists_cons_of_ne_nil hne
    exact Finset.sum_eq_zero fun k _ => by rw [repOpB_stop_cons, Matrix.mul_zero]
  | query b after ih =>
    obtain ⟨⟨t, J⟩, Js', rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [Tree.sum_path_query]
    calc ∑ j : ULift.{0} (Fin 2), ∑ π : after.Path,
          ((Tree.query b after).pathOp Ko (j, π))ᴴ *
            repOpB Ko (Tree.query b after) ((t, J) :: Js') (j, π)
        = ∑ j : ULift.{0} (Fin 2),
            ((Ko j.down)ᴴ * (∑ π : after.Path, (after.pathOp Ko π)ᴴ *
                repOpB Ko after ((t, J) :: Js') π) * Ko j.down +
              if t = none ∨ t = some b then
                (Ko j.down)ᴴ * (∑ π : after.Path, (after.pathOp Ko π)ᴴ *
                  repOpB Ko after Js' π) * J j.down
              else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsec : ∑ π : after.Path, (Ko j.down)ᴴ * (after.pathOp Ko π)ᴴ *
                (if t = none ∨ t = some b then repOpB Ko after Js' π * J j.down else 0) =
              if t = none ∨ t = some b then
                (Ko j.down)ᴴ * (∑ π : after.Path, (after.pathOp Ko π)ᴴ *
                  repOpB Ko after Js' π) * J j.down
              else 0 := by
            by_cases ht : t = none ∨ t = some b
            · simp only [if_pos ht, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
            · simp only [if_neg ht, Matrix.mul_zero, Finset.sum_const_zero]
          rw [← hsec, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [Tree.pathOp_query, repOpB_query_cons, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = ∑ j : ULift.{0} (Fin 2),
            if t = none ∨ t = some b then
              (Ko j.down)ᴴ * (∑ π : after.Path, (after.pathOp Ko π)ᴴ *
                repOpB Ko after Js' π) * J j.down
            else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ih ((t, J) :: Js') hne hc, Matrix.mul_zero, Matrix.zero_mul, zero_add]
      _ = 0 := by
          by_cases ht : t = none ∨ t = some b
          · simp only [if_pos ht]
            rcases Js' with _ | ⟨J', Js''⟩
            · have hc' : ∑ j, (Ko j)ᴴ * J j = 0 := hc
              rw [repOpB_nil, Tree.pathOp_complete Ko hK after]
              simp only [Matrix.mul_one]
              exact (ta_sum_ulift fun j => (Ko j)ᴴ * J j).trans hc'
            · rw [ih (J' :: Js'') (List.cons_ne_nil J' Js'') hc]
              simp only [Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero]
          · simp only [if_neg ht, Finset.sum_const_zero]
  | node I next ih =>
    rw [Tree.sum_path_node]
    calc ∑ l, ∑ π : (next l).Path,
          ((ICO.BudgetQueryTree.Tree.node I next).pathOp Ko ⟨l, π⟩)ᴴ *
            repOpB Ko (ICO.BudgetQueryTree.Tree.node I next) Js ⟨l, π⟩
        = ∑ l, (I.op l)ᴴ *
            (∑ π : (next l).Path, ((next l).pathOp Ko π)ᴴ * repOpB Ko (next l) Js π) *
              I.op l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [Tree.pathOp_node, repOpB_node, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = 0 := by
          refine Finset.sum_eq_zero fun l _ => ?_
          rw [ih l Js hne hc, Matrix.mul_zero, Matrix.zero_mul]

end tiltA_helpers

/-- With every tag `none` the box-restricted replacement is the QC replacement `Tree.repOp`. -/
theorem repOpB_none (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B)
    (Js : List (Fin 2 → CMatrix H)) :
    repOpB Ko tree (Js.map fun J => ((none : Option Bool), J)) = tree.repOp Ko Js := by
  induction tree generalizing Js with
  | stop after =>
    funext k
    rcases Js with _ | ⟨J, Js'⟩ <;> rfl
  | query b after ih =>
    funext p
    obtain ⟨j, π⟩ := p
    rcases Js with _ | ⟨J, Js'⟩
    · have h0 := ih []
      simp only [List.map_nil] at h0
      rw [List.map_nil, repOpB_query_nil, Tree.repOp_query_nil, h0]
    · have h1 := ih (J :: Js')
      simp only [List.map_cons] at h1
      simp only [List.map_cons, repOpB_query_cons, Tree.repOp_query_cons, true_or, if_true,
        h1, ih Js']
  | node I next ih =>
    funext p
    obtain ⟨l, π⟩ := p
    simp only [repOpB_node, Tree.repOp_node, ih l Js]

theorem rvB_none (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B) (Js : List (Fin 2 → CMatrix H))
    (ψ : B → ℂ) :
    rvB Ko tree (Js.map fun J => ((none : Option Bool), J)) ψ = tree.rv Ko Js ψ := by
  funext π
  simp only [rvB, Tree.rv, repOpB_none]

/-! ### Cancellation at the last replaced position -/

/-- **Cancel backwards to the last chosen position** (box-restricted
`QCNormsAux.pinner_pv_rv_eq_zero`): if the last member of a nonempty tagged list is centred, the
replaced path vectors are orthogonal to the path vectors. -/
theorem pinner_pv_rvB_eq_zero (Ko : Fin 2 → CMatrix H) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1)
    (tree : Tree H O q B) (Js : List (Option Bool × (Fin 2 → CMatrix H))) (hne : Js ≠ [])
    (hc : IsCentered Ko (Js.getLast hne).2) (φ ψ : B → ℂ) :
    pinner (tree.pv Ko φ) (rvB Ko tree Js ψ) = 0 := by
  have h := ta_sum_pathOp_adj_repOpB Ko hK tree Js hne hc
  calc pinner (tree.pv Ko φ) (rvB Ko tree Js ψ)
      = ∑ π, star φ ⬝ᵥ (((tree.pathOp Ko π)ᴴ * repOpB Ko tree Js π) *ᵥ ψ) := by
        simp only [pinner, Tree.pv, rvB]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = star φ ⬝ᵥ ((∑ π, (tree.pathOp Ko π)ᴴ * repOpB Ko tree Js π) *ᵥ ψ) := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
    _ = 0 := by rw [h, Matrix.zero_mulVec, dotProduct_zero]

/-! ### Lowering, raising and the cross operator on path vectors -/

/-- `∑_{t ∈ box c} W_t` on the path vectors: `W_t` after the call at `t` records the Kraus
operator `Ko₁` with bit `0`, i.e. replaces `D` by `W D` (`JB`) at a call of box `c`
(box-restricted `Tree.lowerOp_pv`). -/
theorem lowerOpB_pv (c : Bool) (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B) (ψ : B → ℂ) :
    lowerOpB c tree (tree.pv Ko ψ) = rvB Ko tree [(some c, JB Ko)] ψ := by
  induction tree with
  | stop after =>
    rw [ta_rvB_stop_cons]
    funext k
    rfl
  | query b after ih =>
    funext p
    obtain ⟨j, π⟩ := p
    have hslice : (fun π' : after.Path => (Tree.query b after).pv Ko ψ (j, π')) =
        after.pv Ko (Ko j.down *ᵥ ψ) := funext fun π' => ta_pv_query_apply Ko b after ψ j π'
    rw [lowerOpB_query, hslice, ih, ta_rvB_query_apply, rvB_nil]
    have hcond : (some c = (none : Option Bool) ∨ some c = some b) ↔ b = c := by
      simp [eq_comm]
    rw [if_congr hcond rfl rfl]
    by_cases hbc : b = c
    · simp only [hbc, true_and, if_true, ta_JB_mulVec]
      split_ifs with hj
      · rw [hj, ta_pv_query_apply]
      · rw [ta_pv_zero]; rfl
    · simp only [hbc, false_and, if_false]
  | node I next ih =>
    funext p
    obtain ⟨l, π⟩ := p
    have hslice : (fun π' : (next l).Path =>
        (ICO.BudgetQueryTree.Tree.node I next).pv Ko ψ (Sigma.mk l π')) =
        (next l).pv Ko (I.op l *ᵥ ψ) := funext fun π' => by
      show ((next l).pathOp Ko π' * I.op l) *ᵥ ψ = (next l).pathOp Ko π' *ᵥ (I.op l *ᵥ ψ)
      rw [Matrix.mulVec_mulVec]
    rw [lowerOpB_node, hslice, ih l]
    show repOpB Ko (next l) [(some c, JB Ko)] π *ᵥ (I.op l *ᵥ ψ) =
      (repOpB Ko (next l) [(some c, JB Ko)] π * I.op l) *ᵥ ψ
    rw [Matrix.mulVec_mulVec]

/-- `∑_{t ∈ box c} W_t†` on the path vectors: `W† D` (`JA`) at a call of box `c`
(box-restricted `Tree.raiseOp_pv`). -/
theorem raiseOpB_pv (c : Bool) (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B) (ψ : B → ℂ) :
    raiseOpB c tree (tree.pv Ko ψ) = rvB Ko tree [(some c, JA Ko)] ψ := by
  induction tree with
  | stop after =>
    rw [ta_rvB_stop_cons]
    funext k
    rfl
  | query b after ih =>
    funext p
    obtain ⟨j, π⟩ := p
    have hslice : (fun π' : after.Path => (Tree.query b after).pv Ko ψ (j, π')) =
        after.pv Ko (Ko j.down *ᵥ ψ) := funext fun π' => ta_pv_query_apply Ko b after ψ j π'
    rw [raiseOpB_query, hslice, ih, ta_rvB_query_apply, rvB_nil]
    have hcond : (some c = (none : Option Bool) ∨ some c = some b) ↔ b = c := by
      simp [eq_comm]
    rw [if_congr hcond rfl rfl]
    by_cases hbc : b = c
    · simp only [hbc, true_and, if_true, ta_JA_mulVec]
      split_ifs with hj
      · rw [hj, ta_pv_query_apply]
      · rw [ta_pv_zero]; rfl
    · simp only [hbc, false_and, if_false]
  | node I next ih =>
    funext p
    obtain ⟨l, π⟩ := p
    have hslice : (fun π' : (next l).Path =>
        (ICO.BudgetQueryTree.Tree.node I next).pv Ko ψ (Sigma.mk l π')) =
        (next l).pv Ko (I.op l *ᵥ ψ) := funext fun π' => by
      show ((next l).pathOp Ko π' * I.op l) *ᵥ ψ = (next l).pathOp Ko π' *ᵥ (I.op l *ᵥ ψ)
      rw [Matrix.mulVec_mulVec]
    rw [raiseOpB_node, hslice, ih l]
    show repOpB Ko (next l) [(some c, JA Ko)] π *ᵥ (I.op l *ᵥ ψ) =
      (repOpB Ko (next l) [(some c, JA Ko)] π * I.op l) *ᵥ ψ
    rw [Matrix.mulVec_mulVec]

/-- **The time-ordered cross operator on the path vectors** (two-box `Tree.tOp_pv`):
`T v = ∑_c R^{[(c, W†D), (!c, WD)]} ψ`, the earlier position `s` a call of box `c`, the later
position `t` a call of the other box. -/
theorem crossOp_pv (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B) (ψ : B → ℂ) :
    crossOp tree (tree.pv Ko ψ) =
      ∑ c : Bool, rvB Ko tree [(some c, JA Ko), (some (!c), JB Ko)] ψ := by
  induction tree with
  | stop after =>
    funext k
    simp only [crossOp_stop, Finset.sum_apply, ta_rvB_stop_cons, Pi.zero_apply,
      Finset.sum_const_zero]
  | query b after ih =>
    funext p
    obtain ⟨j, π⟩ := p
    have hslice : ∀ j' : ULift.{0} (Fin 2),
        (fun π' : after.Path => (Tree.query b after).pv Ko ψ (j', π')) =
          after.pv Ko (Ko j'.down *ᵥ ψ) :=
      fun j' => funext fun π' => ta_pv_query_apply Ko b after ψ j' π'
    rw [crossOp_query, hslice j, hslice (ULift.up 0), ih, lowerOpB_pv]
    simp only [Finset.sum_apply, ta_rvB_query_apply]
    rw [Finset.sum_add_distrib, ta_sum_bool b]
    have hsimp : ∀ c : Bool, (some c = (none : Option Bool) ∨ some c = some b) ↔ c = b :=
      fun c => by cases c <;> cases b <;> decide
    simp only [hsimp, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hj : j.down = 1
    · simp only [hj, if_true, ta_JA_mulVec]
    · simp only [hj, if_false, ta_JA_mulVec, ta_rvB_zero_apply]
  | node I next ih =>
    funext p
    obtain ⟨l, π⟩ := p
    have hslice : (fun π' : (next l).Path =>
        (ICO.BudgetQueryTree.Tree.node I next).pv Ko ψ (Sigma.mk l π')) =
        (next l).pv Ko (I.op l *ᵥ ψ) := funext fun π' => by
      show ((next l).pathOp Ko π' * I.op l) *ᵥ ψ = (next l).pathOp Ko π' *ᵥ (I.op l *ᵥ ψ)
      rw [Matrix.mulVec_mulVec]
    rw [crossOp_node, hslice, ih l]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    show repOpB Ko (next l) [(some c, JA Ko), (some (!c), JB Ko)] π *ᵥ (I.op l *ᵥ ψ) =
      (repOpB Ko (next l) [(some c, JA Ko), (some (!c), JB Ko)] π * I.op l) *ᵥ ψ
    rw [Matrix.mulVec_mulVec]

/-- `T† v = ∑_c R^{[(c, WD), (!c, W†D)]} ψ` (two-box `Tree.tAdj_pv`). -/
theorem crossAdj_pv (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B) (ψ : B → ℂ) :
    crossAdj tree (tree.pv Ko ψ) =
      ∑ c : Bool, rvB Ko tree [(some c, JB Ko), (some (!c), JA Ko)] ψ := by
  induction tree with
  | stop after =>
    funext k
    simp only [crossAdj_stop, Finset.sum_apply, ta_rvB_stop_cons, Pi.zero_apply,
      Finset.sum_const_zero]
  | query b after ih =>
    funext p
    obtain ⟨j, π⟩ := p
    have hslice : ∀ j' : ULift.{0} (Fin 2),
        (fun π' : after.Path => (Tree.query b after).pv Ko ψ (j', π')) =
          after.pv Ko (Ko j'.down *ᵥ ψ) :=
      fun j' => funext fun π' => ta_pv_query_apply Ko b after ψ j' π'
    rw [crossAdj_query, hslice j, hslice (ULift.up 1), ih, raiseOpB_pv]
    simp only [Finset.sum_apply, ta_rvB_query_apply]
    rw [Finset.sum_add_distrib, ta_sum_bool b]
    have hsimp : ∀ c : Bool, (some c = (none : Option Bool) ∨ some c = some b) ↔ c = b :=
      fun c => by cases c <;> cases b <;> decide
    simp only [hsimp, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hj : j.down = 0
    · simp only [hj, if_true, ta_JB_mulVec]
    · simp only [hj, if_false, ta_JB_mulVec, ta_rvB_zero_apply]
  | node I next ih =>
    funext p
    obtain ⟨l, π⟩ := p
    have hslice : (fun π' : (next l).Path =>
        (ICO.BudgetQueryTree.Tree.node I next).pv Ko ψ (Sigma.mk l π')) =
        (next l).pv Ko (I.op l *ᵥ ψ) := funext fun π' => by
      show ((next l).pathOp Ko π' * I.op l) *ᵥ ψ = (next l).pathOp Ko π' *ᵥ (I.op l *ᵥ ψ)
      rw [Matrix.mulVec_mulVec]
    rw [crossAdj_node, hslice, ih l]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    show repOpB Ko (next l) [(some c, JB Ko), (some (!c), JA Ko)] π *ᵥ (I.op l *ᵥ ψ) =
      (repOpB Ko (next l) [(some c, JB Ko), (some (!c), JA Ko)] π * I.op l) *ᵥ ψ
    rw [Matrix.mulVec_mulVec]

/-- The lowering at the calls of box `c` on `h = R^{[L]} ψ`, `L₁ = 0` (box-restricted
`Tree.lowerOp_rv_single`): `L` before or after the lowered position; `L` at the lowered position
gives `W L = 0`. -/
theorem lowerOpB_rv_single (c : Bool) (Ko L : Fin 2 → CMatrix H) (hL : L 1 = 0)
    (tree : Tree H O q B) (ψ : B → ℂ) :
    lowerOpB c tree (tree.rv Ko [L] ψ) =
      rvB Ko tree [(none, L), (some c, JB Ko)] ψ + rvB Ko tree [(some c, JB Ko), (none, L)] ψ := by
  induction tree with
  | stop after =>
    funext k
    simp only [lowerOpB_stop, Pi.add_apply, ta_rvB_stop_cons, Pi.zero_apply, add_zero]
  | query b after ih =>
    funext p
    obtain ⟨j, π⟩ := p
    have hslice : ∀ j' : ULift.{0} (Fin 2),
        (fun π' : after.Path => (Tree.query b after).rv Ko [L] ψ (j', π')) =
          after.rv Ko [L] (Ko j'.down *ᵥ ψ) + after.pv Ko (L j'.down *ᵥ ψ) := fun j' =>
      funext fun π' => by
        rw [ta_rv_query_apply, Tree.rv_nil]
        rfl
    have hL1 : after.pv Ko (L (1 : Fin 2) *ᵥ ψ) π = 0 := by
      rw [hL, Matrix.zero_mulVec, ta_pv_zero_apply]
    rw [lowerOpB_query, hslice j, ta_rv_query_apply, Tree.rv_nil, ta_lowerOpB_add, ih, lowerOpB_pv]
    have hnone_rv : rvB Ko after [(none, L)] (Ko 1 *ᵥ ψ) π = after.rv Ko [L] (Ko 1 *ᵥ ψ) π :=
      congrFun (rvB_none Ko after [L] (Ko 1 *ᵥ ψ)) π
    simp only [Pi.add_apply, ta_rvB_query_apply, true_or, if_true, hL1, add_zero]
    have hcond : (some c = (none : Option Bool) ∨ some c = some b) ↔ b = c := by
      simp [eq_comm]
    rw [if_congr hcond rfl rfl]
    by_cases hbc : b = c
    · simp only [hbc, true_and, if_true, ta_JB_mulVec]
      split_ifs
      · rw [hnone_rv]; abel
      · simp only [ta_rvB_zero_apply, add_zero]
        abel
    · simp only [hbc, false_and, if_false, add_zero]
      abel
  | node I next ih =>
    funext p
    obtain ⟨l, π⟩ := p
    have hslice : (fun π' : (next l).Path =>
        (ICO.BudgetQueryTree.Tree.node I next).rv Ko [L] ψ (Sigma.mk l π')) =
        (next l).rv Ko [L] (I.op l *ᵥ ψ) := funext fun π' => by
      show ((next l).repOp Ko [L] π' * I.op l) *ᵥ ψ = (next l).repOp Ko [L] π' *ᵥ (I.op l *ᵥ ψ)
      rw [Matrix.mulVec_mulVec]
    rw [lowerOpB_node, hslice, ih l]
    simp only [Pi.add_apply]
    have hm : ∀ Js : List (Option Bool × (Fin 2 → CMatrix H)),
        rvB Ko (next l) Js (I.op l *ᵥ ψ) π =
          rvB Ko (ICO.BudgetQueryTree.Tree.node I next) Js ψ (Sigma.mk l π) := fun Js => by
      show repOpB Ko (next l) Js π *ᵥ (I.op l *ᵥ ψ) = (repOpB Ko (next l) Js π * I.op l) *ᵥ ψ
      rw [Matrix.mulVec_mulVec]
    rw [hm, hm]

/-- **`T h` for `h = R^{[L]} ψ`, `L₁ = 0`** (two-box `Tree.tOp_rv_single`): the positions `s < t`
of `T` (`s` a call of box `c`, `t` a call of box `!c`) and the position `u` of `L` (any call)
are in one of the orders `u < s < t`, `s < u < t`, `s < t < u`, or `u = s` (the call at `s` reads
`L₀` and records bit `1`: `JC L`); `u = t` gives `W L = 0`. -/
theorem crossOp_rv_single (Ko L : Fin 2 → CMatrix H) (hL : L 1 = 0) (tree : Tree H O q B)
    (ψ : B → ℂ) :
    crossOp tree (tree.rv Ko [L] ψ) =
      ∑ c : Bool, (rvB Ko tree [(none, L), (some c, JA Ko), (some (!c), JB Ko)] ψ +
        rvB Ko tree [(some c, JA Ko), (none, L), (some (!c), JB Ko)] ψ +
        rvB Ko tree [(some c, JA Ko), (some (!c), JB Ko), (none, L)] ψ +
        rvB Ko tree [(some c, JC L), (some (!c), JB Ko)] ψ) := by
  induction tree with
  | stop after =>
    funext k
    simp only [crossOp_stop, Finset.sum_apply, ta_rvB_stop_cons, Pi.zero_apply, add_zero,
      Finset.sum_const_zero]
  | query b after ih =>
    funext p
    obtain ⟨j, π⟩ := p
    have hslice : ∀ j' : ULift.{0} (Fin 2),
        (fun π' : after.Path => (Tree.query b after).rv Ko [L] ψ (j', π')) =
          after.rv Ko [L] (Ko j'.down *ᵥ ψ) + after.pv Ko (L j'.down *ᵥ ψ) := fun j' =>
      funext fun π' => by
        rw [ta_rv_query_apply, Tree.rv_nil]
        rfl
    rw [crossOp_query, hslice j, hslice (ULift.up 0), ta_crossOp_add, ta_lowerOpB_add, ih,
      crossOp_pv, lowerOpB_rv_single (!b) Ko L hL, lowerOpB_pv]
    simp only [Finset.sum_apply, Pi.add_apply, ta_rvB_query_apply, true_or, if_true,
      Finset.sum_add_distrib]
    have hsimp : ∀ c : Bool, (some c = (none : Option Bool) ∨ some c = some b) ↔ c = b :=
      fun c => by cases c <;> cases b <;> decide
    simp only [hsimp, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hj : j.down = 1
    · simp only [hj, if_true, ta_JA_mulVec, ta_JC_mulVec]
      abel
    · simp only [hj, if_false, ta_JA_mulVec, ta_JC_mulVec, ta_rvB_zero_apply, add_zero]
      abel
  | node I next ih =>
    funext p
    obtain ⟨l, π⟩ := p
    have hslice : (fun π' : (next l).Path =>
        (ICO.BudgetQueryTree.Tree.node I next).rv Ko [L] ψ (Sigma.mk l π')) =
        (next l).rv Ko [L] (I.op l *ᵥ ψ) := funext fun π' => by
      show ((next l).repOp Ko [L] π' * I.op l) *ᵥ ψ = (next l).repOp Ko [L] π' *ᵥ (I.op l *ᵥ ψ)
      rw [Matrix.mulVec_mulVec]
    rw [crossOp_node, hslice, ih l]
    simp only [Finset.sum_apply, Pi.add_apply]
    have hm : ∀ Js : List (Option Bool × (Fin 2 → CMatrix H)),
        rvB Ko (next l) Js (I.op l *ᵥ ψ) π =
          rvB Ko (ICO.BudgetQueryTree.Tree.node I next) Js ψ (Sigma.mk l π) := fun Js => by
      show repOpB Ko (next l) Js π *ᵥ (I.op l *ᵥ ψ) = (repOpB Ko (next l) Js π * I.op l) *ᵥ ψ
      rw [Matrix.mulVec_mulVec]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [hm]

/-- **Step (6), `⟨v_φ, T h⟩ = 0`** (two-box `QCNormsAux.inner_pv_tOp_rv`; this is where the time
order of `T` is used, P51/FL37): every term of `crossOp_rv_single` ends with the centred `W D` or
`L`. -/
theorem pinner_pv_crossOp_rv (Ko L : Fin 2 → CMatrix H) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1)
    (hBc : IsCentered Ko (JB Ko)) (hLc : IsCentered Ko L) (hL1 : L 1 = 0)
    (tree : Tree H O q B) (φ ψ : B → ℂ) :
    pinner (tree.pv Ko φ) (crossOp tree (tree.rv Ko [L] ψ)) = 0 := by
  rw [crossOp_rv_single Ko L hL1 tree ψ]
  have hsum : ∀ (s : Finset Bool) (g : Bool → tree.Path → O → ℂ),
      pinner (tree.pv Ko φ) (∑ c ∈ s, g c) = ∑ c ∈ s, pinner (tree.pv Ko φ) (g c) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, pinner, Pi.zero_apply, dotProduct_zero, Finset.sum_const_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, pinner_add_right, ih]
  rw [hsum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [pinner_add_right, pinner_add_right, pinner_add_right,
    pinner_pv_rvB_eq_zero Ko hK tree [(none, L), (some c, JA Ko), (some (!c), JB Ko)]
      (List.cons_ne_nil _ _) hBc,
    pinner_pv_rvB_eq_zero Ko hK tree [(some c, JA Ko), (none, L), (some (!c), JB Ko)]
      (List.cons_ne_nil _ _) hBc,
    pinner_pv_rvB_eq_zero Ko hK tree [(some c, JA Ko), (some (!c), JB Ko), (none, L)]
      (List.cons_ne_nil _ _) hLc,
    pinner_pv_rvB_eq_zero Ko hK tree [(some c, JC L), (some (!c), JB Ko)]
      (List.cons_ne_nil _ _) hBc]
  simp

/-! ### The norm bound with per-box counts -/

/-- **Norm bound with per-box counts** ("Replace `D` at `k` increasing positions by a fixed list
of contractions `J` satisfying `D†J = 0` ... Grouping by that position and inducting on `k`"):
for a tagged list of centred contractions,
`∑_π ‖R^{Js}_π ψ‖² ≤ ∏_{(t, J) ∈ Js} qpt_boxCount t tree · ‖ψ‖²`.  (Route: the multi-input induction
of `Tree.repOp_multi_bound` with the weights `w_i = ∏_{i' ≥ i} qpt_boxCount t_{i'}`; at a call of box
`b` the members admitting `b` raise their count by one, and
`∏_{i' ≥ i} (n_{i'} + a_{i'}) ≥ ∏_{i' ≥ i} n_{i'} + a_i ∏_{i' > i} n_{i'}`.) -/
theorem repOpB_bound (Ko : Fin 2 → CMatrix H) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1)
    (Js : List (Option Bool × (Fin 2 → CMatrix H)))
    (hJs : ∀ J ∈ Js, IsCentered Ko J.2 ∧ IsContr J.2) (tree : Tree H O q B) (ψ : B → ℂ) :
    psq (rvB Ko tree Js ψ) ≤ (Js.map fun J => (qpt_boxCount J.1 tree : ℝ)).prod * vsq ψ := by
  have h := ta_repOpB_multi_bound Ko hK Js hJs tree (fun i => if i = 0 then ψ else 0)
  have hL : (fun π => ∑ i ∈ Finset.range (Js.length + 1),
        repOpB Ko tree (Js.drop i) π *ᵥ (if i = 0 then ψ else 0)) = rvB Ko tree Js ψ := by
    funext π
    rw [Finset.sum_range_succ']
    simp [rvB]
  have hR : ∑ i ∈ Finset.range (Js.length + 1),
        taWeight tree Js i * vsq (if i = 0 then ψ else 0) =
      (Js.map fun J => (qpt_boxCount J.1 tree : ℝ)).prod * vsq ψ := by
    rw [Finset.sum_range_succ']
    simp [taWeight_zero, ta_vsq_zero]
  rwa [hL, hR] at h

end
end Indefinite.LApp
