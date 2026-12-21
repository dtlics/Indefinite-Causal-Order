import Indefinite.LAppQubitPairTiltA
import Indefinite.QCNorms
import Indefinite.QCExperiments

/-!
# The two-box qubit bound, steps (4)–(9) (`LAppQubitPairTilt`)

Tier C module, the separate-budget version of Proposition 8 (`[S2]`) from the tilt to the final
bound.  Its first part, the box-restricted replacement operators (`repOpB`, `rvB`, `repOpB_bound`,
`T` and `T†` on path vectors, `⟨v_φ, T h⟩ = 0`), is `Indefinite/LAppQubitPairTiltA.lean`,
imported here; consumers import this file only.  Consumer: `LAppSeparate` (the case `d < d₀` of
Theorem 6, through `Sep.mul_rate_le_of_small`).

**Plan.** Tier C outline Part 5.10, row `LAppQubitPairTilt` ("[S2] steps 4–9.
`qubit_pair_lower : ∃ c_q > 0, … c_q/(M_A·M_B²) ≤ TC.simulationError`"), resolutions R25 (the QC
files are not edited), R26 (step (5) uses `QCAnalysis.qc_linear_coeff_le`) and P51 (time order of
`T`); lower-bound appendix outline §5.5 (`tilt_bound`, `h_close`, `T_h_orth`, `T_norms`,
`qubit_pair_lower`) and the route of `[S2]` in Part 2, steps (4)–(9), with FL37 (time order) and
FL38 (exact coefficient extraction at roots of unity).

**Paper.** Appendix A (`sec:bitprecision`, proof of Proposition 8): "Use the polynomial `v₁(z)`
obtained by inserting the unnormalized map `D+zL`", "Averaging the vector inside the norm after
division by `z` picks out its linear coefficient", "Now `⟨v₀|T|h⟩ = 0`", and the final estimate
`|⟨v₀|X_C T|v₀⟩| ≤ ‖T†a‖ ‖X_C a - ⟨0|h‖ + ‖b‖(‖Tb‖ + ‖Th‖)`.  Appendix F (`app:separate`): "Tilt
both boxes together", "Thus `1 ≤ 4mℓε + O(√(mℓ(m+ℓ)ε))`.  This gives `ε ≳ 1/(M_A M_B²)`".

## Setting

As in `LAppQubitPair`: `tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)` receives only the
target, and every path calls box `A` at most `M_A` times and box `B` at most `M_B` times
(`TC.boxCalls`; these per-path counts, not the budget `q`, enter every bound).
`v₀ = tree.pv (liftK M (Kb d)) (eb hd 0)` and `v₁ = tree.pv (liftK M (Kb d)) (eb hd 1)` are the
path vectors at `r_A = r_B = 0`; `h = tree.rv (liftK M (Kb d)) [Lf M d] (eb hd 1)` is `v₁'(0)`
(one call replaced by `L = |0,0⟩⟨0|`); `T = crossOp tree`, `P = tgt0 d`, `c = shift10 d v₁`.
Both boxes are tilted together (`tiltKraus d z` in both boxes, so the error is the one-box
`simErr`, `simErr2_self`).

## Main statements

* `pathOp_smul_calls`, `repOp_eq_zero_of_calls`: `Tree.pathOp_smul_family` and
  `Tree.repOp_eq_zero_of_length` with the number of calls on the path in place of `q`.
* Step (4) `tilt_bound`: `‖(⟨0| - z⟨1|) v₁(z)‖² ≤ 4 (1+|z|²)^{M_A+M_B+1} ε`.
* Step (5) `h_close`: `‖⟨0|h - c‖² ≤ 32 (M_A+M_B) ε` (roots of unity on `|z|² = 1/(M_A+M_B)`).
* Step (6) `T_h_orth`: `⟨v₀, T h⟩ = 0`.
* Step (7) `repOpB_pair_bound` (a pair whose first member is not centred) and `T_norms`:
  `‖T v₀‖, ‖T† v₀‖ ≤ 2√(M_A M_B)`, `‖T h‖ ≤ 8√(M_A M_B (M_A+M_B))`.
* Steps (8)–(9) `pair_core_ineq`: `1 ≤ 4 C_B² M_A M_B ε + 80 √(M_A M_B (M_A+M_B) ε)` when every
  pair of qubit channels is simulated with error `≤ ε`; `qubit_pair_lower`:
  `c_q/(M_A M_B²) ≤ TC.simulationError` for a circuit of Theorem 6 and some pair of qubit
  channels.

## Deviations from the statements of the plan (constants and normal forms only)

* `tilt_bound` and `h_close` are stated for the squared norms `psq`, with the constants of the QC
  tests (`test_tilt`: `4 (1+|z|²) ε` in place of the paper's `2 ε`), as `Indefinite.tilt_poly`
  and `Indefinite.tilt_bound` of `QCExperiments` (whose exponents are the budget `q`).
* `T_norms` has the factors `2, 2, 8`: the two orders of the boxes (`c = false, true` in
  `crossOp_pv`, `crossAdj_pv`) and the eight terms of `crossOp_rv_single` are bounded separately
  (`repOpB_bound`, `repOpB_pair_bound`) and added with the triangle inequality.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT ICO.BudgetQueryTree

namespace Indefinite.LApp
noncomputable section

/-! ### Per-path counts -/

section counts
variable {H O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]
variable {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]

private theorem qpt_boxCalls_node_le (c : Bool) {C L : Type} [Fintype C] [DecidableEq C]
    [Fintype L] [DecidableEq L] (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (l : L) :
    TC.boxCalls c (next l) ≤ TC.boxCalls c (ICO.BudgetQueryTree.Tree.node I next) := by
  simp only [TC.boxCalls_node]
  exact Finset.le_sup (f := fun l' => TC.boxCalls c (next l')) (Finset.mem_univ l)

private theorem qpt_boxCount_query (t : Option Bool) (b : Bool) (after : Tree H O q H) :
    qpt_boxCount t (Tree.query b after) =
      qpt_boxCount t after + if t = none ∨ t = some b then 1 else 0 := by
  cases t with
  | none => cases b <;> simp <;> omega
  | some c => cases b <;> cases c <;> simp <;> omega

private theorem qpt_boxCount_node_le (t : Option Bool) {C L : Type} [Fintype C] [DecidableEq C]
    [Fintype L] [DecidableEq L] (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → Tree H O q C) (l : L) :
    qpt_boxCount t (next l) ≤ qpt_boxCount t (ICO.BudgetQueryTree.Tree.node I next) := by
  cases t with
  | none =>
    simp only [boxCount_none]
    exact Nat.add_le_add (qpt_boxCalls_node_le false I next l)
      (qpt_boxCalls_node_le true I next l)
  | some c =>
    simp only [boxCount_some]
    exact qpt_boxCalls_node_le c I next l

private theorem qpt_sum_ulift {α : Type*} [AddCommMonoid α] (g : Fin 2 → α) :
    ∑ j : ULift.{0} (Fin 2), g j.down = ∑ j, g j :=
  Equiv.sum_comp Equiv.ulift g

private theorem qpt_vsq_eq_dot {X : Type*} [Fintype X] (v : X → ℂ) :
    (vsq v : ℂ) = star v ⬝ᵥ v := by
  simp only [vsq, dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Complex.conj_mul', starRingEnd_apply]

private theorem qpt_sum_vsq_mulVec {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι]
    [DecidableEq Y] (K : ι → Matrix X Y ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) (ψ : Y → ℂ) :
    ∑ i, vsq (K i *ᵥ ψ) = vsq ψ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [qpt_vsq_eq_dot]
  have hdot : ∑ i, star (K i *ᵥ ψ) ⬝ᵥ (K i *ᵥ ψ) = star ψ ⬝ᵥ ((∑ i, (K i)ᴴ * K i) *ᵥ ψ) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  rw [hdot, hK, Matrix.one_mulVec]

private theorem qpt_vsq_zero {X : Type*} [Fintype X] : vsq (0 : X → ℂ) = 0 := by
  simp [vsq]

private theorem qpt_psq_zero {P X : Type*} [Fintype P] [Fintype X] :
    psq (0 : P → X → ℂ) = 0 := by
  simp [psq, vsq]

private theorem qpt_norm_add_sq_weighted (t : ℝ) (ht : 0 ≤ t) (x y : ℂ) :
    t * ‖x + y‖ ^ 2 ≤ (t + 1) * ‖x‖ ^ 2 + t * (t + 1) * ‖y‖ ^ 2 := by
  have h1 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have h2 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : 0 ≤ (‖x‖ - t * ‖y‖) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h2 ht]

private theorem qpt_psq_add_weighted {P X : Type*} [Fintype P] [Fintype X] (t : ℝ) (ht : 0 ≤ t)
    (f g : P → X → ℂ) : t * psq (f + g) ≤ (t + 1) * psq f + t * (t + 1) * psq g := by
  simp only [psq, vsq, Finset.mul_sum, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun π _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => qpt_norm_add_sq_weighted t ht (f π x) (g π x)

private theorem qpt_repOpB_eq_zero_of_boxCount_zero (Ko : Fin 2 → CMatrix H)
    (t : Option Bool) (J : Fin 2 → CMatrix H)
    (Js : List (Option Bool × (Fin 2 → CMatrix H))) (tree : Tree H O q B)
    (h0 : qpt_boxCount t tree = 0) (π : tree.Path) :
    repOpB Ko tree ((t, J) :: Js) π = 0 := by
  induction tree with
  | stop after => exact repOpB_stop_cons Ko after (t, J) Js π
  | query b after ih =>
    obtain ⟨j, π⟩ := π
    rw [qpt_boxCount_query] at h0
    have h1 : qpt_boxCount t after = 0 := by omega
    have h2 : ¬ (t = none ∨ t = some b) := by
      intro h
      rw [if_pos h] at h0
      omega
    rw [repOpB_query_cons, ih h1 π, Matrix.zero_mul, if_neg h2, add_zero]
  | node I next ih =>
    obtain ⟨l, π⟩ := π
    have h1 : qpt_boxCount t (next l) = 0 := by
      have := qpt_boxCount_node_le t I next l
      omega
    rw [repOpB_node, ih l h1 π, Matrix.zero_mul]

/-- **Rescaled Kraus operators, per path** (`Tree.pathOp_smul_family` with the number of calls on
the path in place of the budget `q`): every path operator is rescaled by a scalar of modulus
squared at most `μ^{boxCalls false + boxCalls true}` ("On a history with `m` zeros this multiplies
the physical vector by `(1+|z|²)^{m/2}`"). -/
theorem pathOp_smul_calls (Ko : Fin 2 → CMatrix H) (c : Fin 2 → ℂ) {μ : ℝ} (hμ : 1 ≤ μ)
    (hc : ∀ j, ‖c j‖ ^ 2 ≤ μ) (tree : Tree H O q B) (π : tree.Path) :
    ∃ w : ℂ, tree.pathOp (fun j => c j • Ko j) π = w • tree.pathOp Ko π ∧
      ‖w‖ ^ 2 ≤ μ ^ (TC.boxCalls false tree + TC.boxCalls true tree) := by
  induction tree with
  | stop after =>
    refine ⟨1, (one_smul ℂ _).symm, ?_⟩
    rw [norm_one, one_pow]
    exact one_le_pow₀ hμ
  | query b after ih =>
    obtain ⟨i, π⟩ := π
    obtain ⟨w, hw, hwn⟩ := ih π
    refine ⟨w * c i.down, ?_, ?_⟩
    · rw [Tree.pathOp_query, Tree.pathOp_query, hw, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    · have hcnt : TC.boxCalls false (Tree.query b after) + TC.boxCalls true (Tree.query b after) =
          (TC.boxCalls false after + TC.boxCalls true after) + 1 := by
        cases b <;> simp <;> omega
      rw [hcnt, norm_mul, mul_pow, pow_succ]
      exact mul_le_mul hwn (hc i.down) (sq_nonneg _) (pow_nonneg (by linarith) _)
  | node I next ih =>
    obtain ⟨l, π⟩ := π
    obtain ⟨w, hw, hwn⟩ := ih l π
    refine ⟨w, ?_, ?_⟩
    · rw [Tree.pathOp_node, Tree.pathOp_node, hw, Matrix.smul_mul]
    · refine hwn.trans (pow_le_pow_right₀ hμ ?_)
      exact Nat.add_le_add (qpt_boxCalls_node_le false I next l)
        (qpt_boxCalls_node_le true I next l)

/-- A path makes at most `boxCalls false + boxCalls true` calls, so more replacements give zero
(`Tree.repOp_eq_zero_of_length` with per-path counts; it bounds the degree of the tilted
polynomial of step (5) by `M_A + M_B + 1`). -/
theorem repOp_eq_zero_of_calls (Ko : Fin 2 → CMatrix H) (tree : Tree H O q B)
    (Js : List (Fin 2 → CMatrix H))
    (h : TC.boxCalls false tree + TC.boxCalls true tree < Js.length) (π : tree.Path) :
    tree.repOp Ko Js π = 0 := by
  induction tree generalizing Js with
  | stop after =>
    rcases Js with _ | ⟨J, Js'⟩
    · simp at h
    · exact Tree.repOp_stop_cons Ko after J Js' π
  | query b after ih =>
    obtain ⟨j, π⟩ := π
    rcases Js with _ | ⟨J, Js'⟩
    · simp at h
    · have hcnt : TC.boxCalls false (Tree.query b after) + TC.boxCalls true (Tree.query b after) =
          (TC.boxCalls false after + TC.boxCalls true after) + 1 := by
        cases b <;> simp <;> omega
      rw [hcnt, List.length_cons] at h
      have h' : TC.boxCalls false after + TC.boxCalls true after < Js'.length := by omega
      have h'' : TC.boxCalls false after + TC.boxCalls true after < (J :: Js').length := by
        simp only [List.length_cons]; omega
      rw [Tree.repOp_query_cons, ih (J :: Js') h'' π, ih Js' h' π, Matrix.zero_mul,
        Matrix.zero_mul, add_zero]
  | node I next ih =>
    obtain ⟨l, π⟩ := π
    have hle : TC.boxCalls false (next l) + TC.boxCalls true (next l) ≤
        TC.boxCalls false (ICO.BudgetQueryTree.Tree.node I next) +
          TC.boxCalls true (ICO.BudgetQueryTree.Tree.node I next) :=
      Nat.add_le_add (qpt_boxCalls_node_le false I next l) (qpt_boxCalls_node_le true I next l)
    rw [Tree.repOp_node, ih l Js (lt_of_le_of_lt hle h) π, Matrix.zero_mul]

/-- **A pair whose first member is not centred, per-box counts** (two-box
`Tree.repOp_pair_bound`; "The coincident terms cost at most `∑_t k_t²`"): for a contraction `J`
and a centred contraction `J'`,
`‖R^{[(t, J), (t', J')]} ψ‖² ≤ qpt_boxCount t ² · qpt_boxCount t' · ‖ψ‖²`.  (Route: induction on the tree;
at a call admitting `t`, with `x = qpt_boxCount t` and `y = qpt_boxCount t'` of the subtree, the weighted
triangle inequality `‖X + Y‖² ≤ (1 + 1/x) ‖X‖² + (1 + x) ‖Y‖²` and `repOpB_bound` for `[(t', J')]`
give `(1 + 1/x) x² y + (1 + x) y = (x + 1)² y`.) -/
theorem repOpB_pair_bound (Ko : Fin 2 → CMatrix H) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1)
    (t t' : Option Bool) (J J' : Fin 2 → CMatrix H) (hJ : IsContr J)
    (hJ'c : IsCentered Ko J') (hJ' : IsContr J') (tree : Tree H O q B) (ψ : B → ℂ) :
    psq (rvB Ko tree [(t, J), (t', J')] ψ) ≤
      (qpt_boxCount t tree : ℝ) ^ 2 * qpt_boxCount t' tree * vsq ψ := by
  have hJ'1 : ∀ J0 ∈ [(t', J')], IsCentered Ko J0.2 ∧ IsContr J0.2 := by
    intro J0 hJ0
    rw [List.mem_singleton] at hJ0
    rw [hJ0]
    exact ⟨hJ'c, hJ'⟩
  induction tree with
  | @stop n B' _ _ after =>
    have h0 : psq (rvB Ko (Tree.stop after : Tree H O n B') [(t, J), (t', J')] ψ) = 0 := by
      simp only [psq, rvB]
      rw [Tree.sum_path_stop]
      simp only [repOpB_stop_cons, Matrix.zero_mulVec, qpt_vsq_zero, Finset.sum_const_zero]
    rw [h0]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (vsq_nonneg _)
  | query b after ih =>
    have hKsum : ∑ j : ULift.{0} (Fin 2), vsq (Ko j.down *ᵥ ψ) = vsq ψ := by
      rw [qpt_sum_ulift fun j => vsq (Ko j *ᵥ ψ)]
      exact qpt_sum_vsq_mulVec Ko hK ψ
    have hJsum : ∑ j : ULift.{0} (Fin 2), vsq (J j.down *ᵥ ψ) ≤ vsq ψ := by
      rw [qpt_sum_ulift fun j => vsq (J j *ᵥ ψ)]
      exact hJ ψ
    have hy_le : (qpt_boxCount t' after : ℝ) ≤ qpt_boxCount t' (Tree.query b after) := by
      exact_mod_cast (show qpt_boxCount t' after ≤ qpt_boxCount t' (Tree.query b after) by
        rw [qpt_boxCount_query]; omega)
    have hy0 : (0 : ℝ) ≤ qpt_boxCount t' after := Nat.cast_nonneg _
    have hv0 : 0 ≤ vsq ψ := vsq_nonneg ψ
    by_cases ht : t = none ∨ t = some b
    · have hx_eq : (qpt_boxCount t (Tree.query b after) : ℝ) = (qpt_boxCount t after : ℝ) + 1 := by
        rw [qpt_boxCount_query, if_pos ht]
        push_cast
        rfl
      have hsplit : psq (rvB Ko (Tree.query b after) [(t, J), (t', J')] ψ) =
          ∑ j : ULift.{0} (Fin 2),
            psq (rvB Ko after [(t, J), (t', J')] (Ko j.down *ᵥ ψ) +
              rvB Ko after [(t', J')] (J j.down *ᵥ ψ)) := by
        simp only [psq]
        rw [Tree.sum_path_query]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun π _ => ?_
        simp only [rvB, Pi.add_apply, repOpB_query_cons, if_pos ht, Matrix.add_mulVec,
          Matrix.mulVec_mulVec]
      rw [hsplit, hx_eq]
      by_cases hx0 : qpt_boxCount t after = 0
      · have hzero : ∀ j : ULift.{0} (Fin 2),
            rvB Ko after [(t, J), (t', J')] (Ko j.down *ᵥ ψ) = 0 := fun j =>
          funext fun π => by
            simp only [rvB, qpt_repOpB_eq_zero_of_boxCount_zero Ko t J [(t', J')] after hx0 π,
              Matrix.zero_mulVec, Pi.zero_apply]
        calc ∑ j : ULift.{0} (Fin 2),
              psq (rvB Ko after [(t, J), (t', J')] (Ko j.down *ᵥ ψ) +
                rvB Ko after [(t', J')] (J j.down *ᵥ ψ))
            = ∑ j : ULift.{0} (Fin 2), psq (rvB Ko after [(t', J')] (J j.down *ᵥ ψ)) := by
              refine Finset.sum_congr rfl fun j _ => by rw [hzero j, zero_add]
          _ ≤ ∑ j : ULift.{0} (Fin 2), (qpt_boxCount t' after : ℝ) * vsq (J j.down *ᵥ ψ) :=
              Finset.sum_le_sum fun j _ => by
                simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
                  using repOpB_bound Ko hK [(t', J')] hJ'1 after (J j.down *ᵥ ψ)
          _ = (qpt_boxCount t' after : ℝ) * ∑ j : ULift.{0} (Fin 2), vsq (J j.down *ᵥ ψ) := by
              rw [← Finset.mul_sum]
          _ ≤ (qpt_boxCount t' after : ℝ) * vsq ψ :=
              mul_le_mul_of_nonneg_left hJsum hy0
          _ ≤ ((qpt_boxCount t after : ℝ) + 1) ^ 2 * qpt_boxCount t' (Tree.query b after) *
                vsq ψ := by
              rw [hx0, Nat.cast_zero, zero_add, one_pow, one_mul]
              exact mul_le_mul_of_nonneg_right hy_le hv0
      · set x : ℝ := (qpt_boxCount t after : ℝ)
        set y : ℝ := (qpt_boxCount t' after : ℝ)
        have hxpos : 0 < x := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx0)
        have hstep : ∀ j : ULift.{0} (Fin 2),
            x * psq (rvB Ko after [(t, J), (t', J')] (Ko j.down *ᵥ ψ) +
              rvB Ko after [(t', J')] (J j.down *ᵥ ψ)) ≤
              (x + 1) * x ^ 2 * y * vsq (Ko j.down *ᵥ ψ) +
                x * (x + 1) * y * vsq (J j.down *ᵥ ψ) := by
          intro j
          have h1 := qpt_psq_add_weighted x hxpos.le
            (rvB Ko after [(t, J), (t', J')] (Ko j.down *ᵥ ψ))
            (rvB Ko after [(t', J')] (J j.down *ᵥ ψ))
          have h2 := ih (Ko j.down *ᵥ ψ)
          have h3 := repOpB_bound Ko hK [(t', J')] hJ'1 after (J j.down *ᵥ ψ)
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h3
          have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ x + 1)
          have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ x * (x + 1))
          linarith
        have hsum : x * ∑ j : ULift.{0} (Fin 2),
              psq (rvB Ko after [(t, J), (t', J')] (Ko j.down *ᵥ ψ) +
                rvB Ko after [(t', J')] (J j.down *ᵥ ψ)) ≤
            x * ((x + 1) ^ 2 * y * vsq ψ) := by
          rw [Finset.mul_sum]
          calc ∑ j : ULift.{0} (Fin 2),
                x * psq (rvB Ko after [(t, J), (t', J')] (Ko j.down *ᵥ ψ) +
                  rvB Ko after [(t', J')] (J j.down *ᵥ ψ))
              ≤ ∑ j : ULift.{0} (Fin 2), ((x + 1) * x ^ 2 * y * vsq (Ko j.down *ᵥ ψ) +
                  x * (x + 1) * y * vsq (J j.down *ᵥ ψ)) :=
                Finset.sum_le_sum fun j _ => hstep j
            _ = (x + 1) * x ^ 2 * y * ∑ j : ULift.{0} (Fin 2), vsq (Ko j.down *ᵥ ψ) +
                  x * (x + 1) * y * ∑ j : ULift.{0} (Fin 2), vsq (J j.down *ᵥ ψ) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ (x + 1) * x ^ 2 * y * vsq ψ + x * (x + 1) * y * vsq ψ := by
                rw [hKsum]
                have h6 := mul_le_mul_of_nonneg_left hJsum (by positivity : (0 : ℝ) ≤ x * (x + 1) * y)
                linarith
            _ = x * ((x + 1) ^ 2 * y * vsq ψ) := by ring
        have hdiv := le_of_mul_le_mul_left hsum hxpos
        refine hdiv.trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hy_le (sq_nonneg _)) hv0
    · have hx_eq : (qpt_boxCount t (Tree.query b after) : ℝ) = qpt_boxCount t after := by
        rw [qpt_boxCount_query, if_neg ht, add_zero]
      have hsplit : psq (rvB Ko (Tree.query b after) [(t, J), (t', J')] ψ) =
          ∑ j : ULift.{0} (Fin 2), psq (rvB Ko after [(t, J), (t', J')] (Ko j.down *ᵥ ψ)) := by
        simp only [psq]
        rw [Tree.sum_path_query]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun π _ => ?_
        simp only [rvB, repOpB_query_cons, if_neg ht, add_zero, Matrix.mulVec_mulVec]
      rw [hsplit, hx_eq]
      calc ∑ j : ULift.{0} (Fin 2), psq (rvB Ko after [(t, J), (t', J')] (Ko j.down *ᵥ ψ))
          ≤ ∑ j : ULift.{0} (Fin 2),
              (qpt_boxCount t after : ℝ) ^ 2 * qpt_boxCount t' after * vsq (Ko j.down *ᵥ ψ) :=
            Finset.sum_le_sum fun j _ => ih (Ko j.down *ᵥ ψ)
        _ = (qpt_boxCount t after : ℝ) ^ 2 * qpt_boxCount t' after * vsq ψ := by
            rw [← Finset.mul_sum, hKsum]
        _ ≤ (qpt_boxCount t after : ℝ) ^ 2 * qpt_boxCount t' (Tree.query b after) * vsq ψ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_le (sq_nonneg _)) hv0
  | node I next ih =>
    have h1 : psq (rvB Ko (ICO.BudgetQueryTree.Tree.node I next) [(t, J), (t', J')] ψ) =
        ∑ l, psq (rvB Ko (next l) [(t, J), (t', J')] (I.op l *ᵥ ψ)) := by
      simp only [psq]
      rw [Tree.sum_path_node]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun π _ => ?_
      simp only [rvB, repOpB_node, Matrix.mulVec_mulVec]
    rw [h1]
    calc ∑ l, psq (rvB Ko (next l) [(t, J), (t', J')] (I.op l *ᵥ ψ))
        ≤ ∑ l, (qpt_boxCount t (next l) : ℝ) ^ 2 * qpt_boxCount t' (next l) *
            vsq (I.op l *ᵥ ψ) :=
          Finset.sum_le_sum fun l _ => ih l _
      _ ≤ ∑ l, (qpt_boxCount t (ICO.BudgetQueryTree.Tree.node I next) : ℝ) ^ 2 *
            qpt_boxCount t' (ICO.BudgetQueryTree.Tree.node I next) * vsq (I.op l *ᵥ ψ) :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right
            (mul_le_mul
              (pow_le_pow_left₀ (Nat.cast_nonneg _)
                (Nat.cast_le.mpr (qpt_boxCount_node_le t I next l)) 2)
              (Nat.cast_le.mpr (qpt_boxCount_node_le t' I next l))
              (Nat.cast_nonneg _) (sq_nonneg _))
            (vsq_nonneg _)
      _ = (qpt_boxCount t (ICO.BudgetQueryTree.Tree.node I next) : ℝ) ^ 2 *
            qpt_boxCount t' (ICO.BudgetQueryTree.Tree.node I next) * vsq ψ := by
          rw [← Finset.mul_sum, qpt_sum_vsq_mulVec I.op I.complete]

end counts

/-! ### Steps (4)–(9) -/

section steps
variable {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ}

private theorem qpt_norm_ofReal_mul_pow {r : ℝ} (hr : 0 ≤ r) {ω : ℂ} (hω : ‖ω‖ = 1) (k : ℕ) :
    ‖(r : ℂ) * ω ^ k‖ = r := by
  rw [norm_mul, norm_pow, hω, one_pow, mul_one, Complex.norm_of_nonneg hr]

private theorem qpt_vsq_smul {X : Type*} [Fintype X] (c : ℂ) (v : X → ℂ) :
    vsq (c • v) = ‖c‖ ^ 2 * vsq v := by
  simp only [vsq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem qpt_psq_smul_le {P X : Type*} [Fintype P] [Fintype X] (w : P → ℂ)
    (F : P → X → ℂ) {C : ℝ} (hw : ∀ π, ‖w π‖ ^ 2 ≤ C) :
    psq (fun π => w π • F π) ≤ C * psq F := by
  simp only [psq, Finset.mul_sum, qpt_vsq_smul]
  exact Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_right (hw π) (vsq_nonneg _)

private theorem qpt_psq_eq_sum_prod {P X : Type*} [Fintype P] [Fintype X] (F : P → X → ℂ) :
    psq F = ∑ i : P × X, ‖F i.1 i.2‖ ^ 2 :=
  (Fintype.sum_prod_type' fun π x => ‖F π x‖ ^ 2).symm

private theorem qpt_pnorm_add4_le {P X : Type*} [Fintype P] [Fintype X] (a b c e : P → X → ℂ)
    {r : ℝ} (ha : pnorm a ≤ r) (hb : pnorm b ≤ r) (hc : pnorm c ≤ r) (he : pnorm e ≤ r) :
    pnorm (a + b + c + e) ≤ 4 * r := by
  have h1 := pnorm_add_le (a + b + c) e
  have h2 := pnorm_add_le (a + b) c
  have h3 := pnorm_add_le a b
  linarith

private def qpt_tiltR (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) (n : ℕ) :
    tree.Path → Fin 2 × Fin d → ℂ :=
  tree.rv (liftK M (Kb d)) (List.replicate n (Lf M d)) (eb hd 1)

private def qpt_tiltShift (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    (i : tree.Path × (Fin 2 × Fin d)) : ℕ → ℂ
  | 0 => 0
  | n + 1 => (shift10 d *ᵥ qpt_tiltR hd tree n i.1) i.2

private def qpt_tiltCoef (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    (i : tree.Path × (Fin 2 × Fin d)) (n : ℕ) : ℂ :=
  (tgt0 d *ᵥ qpt_tiltR hd tree n i.1) i.2 - qpt_tiltShift hd tree i n

private theorem qpt_tiltCoef_one (hd : 2 ≤ d)
    (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) (i : tree.Path × (Fin 2 × Fin d)) :
    qpt_tiltCoef hd tree i 1 =
      (fib (tgt0 d) (tree.rv (liftK M (Kb d)) [Lf M d] (eb hd 1)) -
        fib (shift10 d) (tree.pv (liftK M (Kb d)) (eb hd 1))) i.1 i.2 := by
  have h0 : qpt_tiltR hd tree 0 = tree.pv (liftK M (Kb d)) (eb hd 1) := Tree.rv_nil _ _ _
  have h1 : qpt_tiltR hd tree 1 = tree.rv (liftK M (Kb d)) [Lf M d] (eb hd 1) := rfl
  show (tgt0 d *ᵥ qpt_tiltR hd tree 1 i.1) i.2 - (shift10 d *ᵥ qpt_tiltR hd tree 0 i.1) i.2 = _
  rw [h0, h1]
  rfl

private theorem qpt_tilt_expand_m (hd : 2 ≤ d)
    (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) {MA MB : ℕ}
    (hA : TC.boxCalls false tree ≤ MA) (hB : TC.boxCalls true tree ≤ MB) (z : ℂ)
    (i : tree.Path × (Fin 2 × Fin d)) :
    (fib (tgt0 d) (tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1)) -
        z • fib (shift10 d) (tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1)))
          i.1 i.2 =
      ∑ n ∈ Finset.range (MA + MB + 1 + 1), qpt_tiltCoef hd tree i n * z ^ n := by
  set m : ℕ := MA + MB
  have hR_m : ∀ n, m < n → ∀ π, qpt_tiltR hd tree n π = 0 := by
    intro n hn π
    have h0 := repOp_eq_zero_of_calls (liftK M (Kb d)) tree (List.replicate n (Lf M d))
      (by rw [List.length_replicate]; omega) π
    simp only [qpt_tiltR, Tree.rv, h0, Matrix.zero_mulVec]
  have hR_q : ∀ n, q < n → ∀ π, qpt_tiltR hd tree n π = 0 := by
    intro n hn π
    have h0 := Tree.repOp_eq_zero_of_length (liftK M (Kb d)) tree (List.replicate n (Lf M d))
      (by rw [List.length_replicate]; exact hn) π
    simp only [qpt_tiltR, Tree.rv, h0, Matrix.zero_mulVec]
  have hpv : ∀ π, tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1) π =
      ∑ k ∈ Finset.range (m + 1), z ^ k • qpt_tiltR hd tree k π := by
    intro π
    have hq : tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1) π =
        ∑ k ∈ Finset.range (q + 1), z ^ k • qpt_tiltR hd tree k π := by
      simp only [Tree.pv, qpt_tiltR, Tree.rv]
      rw [Tree.pathOp_add_smul (liftK M (Kb d)) (Lf M d) z tree π, Matrix.sum_mulVec]
      simp only [Matrix.smul_mulVec]
    rw [hq]
    have h1 : ∑ k ∈ Finset.range (q + 1), z ^ k • qpt_tiltR hd tree k π =
        ∑ k ∈ Finset.range (max q m + 1), z ^ k • qpt_tiltR hd tree k π := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
      rw [Finset.mem_range] at hk
      rw [hR_q k (by omega) π, smul_zero]
    have h2 : ∑ k ∈ Finset.range (m + 1), z ^ k • qpt_tiltR hd tree k π =
        ∑ k ∈ Finset.range (max q m + 1), z ^ k • qpt_tiltR hd tree k π := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
      rw [Finset.mem_range] at hk
      rw [hR_m k (by omega) π, smul_zero]
    exact h1.trans h2.symm
  have hA_eq : ∑ n ∈ Finset.range (m + 1 + 1), (tgt0 d *ᵥ qpt_tiltR hd tree n i.1) i.2 * z ^ n =
      ∑ k ∈ Finset.range (m + 1), z ^ k * (tgt0 d *ᵥ qpt_tiltR hd tree k i.1) i.2 := by
    rw [Finset.sum_range_succ, hR_m (m + 1) (by omega) i.1, Matrix.mulVec_zero, Pi.zero_apply,
      zero_mul, add_zero]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hB_eq : ∑ n ∈ Finset.range (m + 1 + 1), qpt_tiltShift hd tree i n * z ^ n =
      z * ∑ k ∈ Finset.range (m + 1), z ^ k * (shift10 d *ᵥ qpt_tiltR hd tree k i.1) i.2 := by
    rw [Finset.sum_range_succ', show qpt_tiltShift hd tree i 0 = 0 from rfl, zero_mul, add_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (shift10 d *ᵥ qpt_tiltR hd tree k i.1) i.2 * z ^ (k + 1) = _
    ring
  have hL : (fib (tgt0 d) (tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1)) -
        z • fib (shift10 d) (tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1)))
          i.1 i.2 =
      ∑ k ∈ Finset.range (m + 1), z ^ k * (tgt0 d *ᵥ qpt_tiltR hd tree k i.1) i.2 -
        z * ∑ k ∈ Finset.range (m + 1), z ^ k * (shift10 d *ᵥ qpt_tiltR hd tree k i.1) i.2 := by
    simp only [Pi.sub_apply, Pi.smul_apply, fib, hpv, Matrix.mulVec_sum, Matrix.mulVec_smul,
      Finset.sum_apply, smul_eq_mul]
  rw [hL, ← hA_eq, ← hB_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [qpt_tiltCoef]
  ring

/-- **Step (4): the tilt** ("Tilt both boxes together"; "Testing against the perpendicular state
gives `‖(⟨0| - z⟨1|) v₁(z)‖ ≤ (1+|z|²)^{(m+ℓ+1)/2} √(2ε)`"), squared and with the constant of
`test_tilt`.  `v₁(z)` is the path vector of `|1⟩` for the unnormalized map `D + zL` in both boxes;
`D + zL = tiltScale z • tiltKraus d z` (`liftK_tilt_scale`), and a path with
`k ≤ M_A + M_B` calls is rescaled by at most `(1+|z|²)^{k/2}` (`pathOp_smul_calls`). -/
theorem tilt_bound (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    {MA MB : ℕ} (hA : TC.boxCalls false tree ≤ MA) (hB : TC.boxCalls true tree ≤ MB) {ε : ℝ}
    (hε : ∀ z : ℂ, simErr hd tree (tiltKraus d z) (tiltKraus_complete hd z) ≤ ε) (z : ℂ) :
    psq (fib (tgt0 d) (tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1)) -
        z • fib (shift10 d) (tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1))) ≤
      4 * (1 + ‖z‖ ^ 2) ^ (MA + MB + 1) * ε := by
  have hμ : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hfam : (fun j => liftK M (Kb d) j + z • Lf M d j) =
      (fun j => tiltScale z j • liftK M (tiltKraus d z) j) := funext (liftK_tilt_scale M z)
  choose w hw1 hw2 using fun π => pathOp_smul_calls (liftK M (tiltKraus d z))
    (tiltScale z) hμ (tiltScale_norm_sq_le z) tree π
  have hw1' : ∀ π, tree.pathOp (fun j => liftK M (Kb d) j + z • Lf M d j) π =
      w π • tree.pathOp (liftK M (tiltKraus d z)) π :=
    fun π => (congrArg (fun K => tree.pathOp K π) hfam).trans (hw1 π)
  have hw2' : ∀ π, ‖w π‖ ^ 2 ≤ (1 + ‖z‖ ^ 2) ^ (MA + MB) := fun π =>
    (hw2 π).trans (pow_le_pow_right₀ hμ (Nat.add_le_add hA hB))
  have heq : fib (tgt0 d) (tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1)) -
      z • fib (shift10 d) (tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1)) =
      fun π => w π • (fib (tgt0 d) (tree.pv (liftK M (tiltKraus d z)) (eb hd 1)) -
        z • fib (shift10 d) (tree.pv (liftK M (tiltKraus d z)) (eb hd 1))) π := by
    funext π x
    simp only [Pi.sub_apply, Pi.smul_apply, fib, Tree.pv, hw1' π, Matrix.smul_mulVec,
      Matrix.mulVec_smul, smul_eq_mul]
    ring
  rw [heq]
  refine (qpt_psq_smul_le w _ hw2').trans ?_
  have ht := test_tilt hd tree z (hε z)
  calc (1 + ‖z‖ ^ 2) ^ (MA + MB) *
          psq (fib (tgt0 d) (tree.pv (liftK M (tiltKraus d z)) (eb hd 1)) -
            z • fib (shift10 d) (tree.pv (liftK M (tiltKraus d z)) (eb hd 1)))
      ≤ (1 + ‖z‖ ^ 2) ^ (MA + MB) * (4 * (1 + ‖z‖ ^ 2) * ε) :=
        mul_le_mul_of_nonneg_left ht (pow_nonneg (by positivity) _)
    _ = 4 * (1 + ‖z‖ ^ 2) ^ (MA + MB + 1) * ε := by ring

/-- **Step (5): `‖⟨0|h - c‖² ≤ 32 (M_A+M_B) ε`** ("Averaging the vector inside the norm after
division by `z` picks out its linear coefficient", FL38).  The entries of the tilted vector are
polynomials in `z` of degree `≤ M_A + M_B + 1` (`QCExperimentsAux.tilt_expand`,
`repOp_eq_zero_of_calls`) whose linear coefficients are the entries of `⟨0|h - c`
(`QCExperimentsAux.tiltCoef_one`); on `|z|² = 1/(M_A+M_B)` the bound of `tilt_bound` is at most
`32 ε` (`qc_one_add_inv_pow_le`), and the average over the `(M_A+M_B+2)`-th roots of unity
(`qc_linear_coeff_le`, R26) extracts the linear coefficient exactly. -/
theorem h_close (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    {MA MB : ℕ} (hAB : 1 ≤ MA + MB) (hA : TC.boxCalls false tree ≤ MA)
    (hB : TC.boxCalls true tree ≤ MB) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ z : ℂ, simErr hd tree (tiltKraus d z) (tiltKraus_complete hd z) ≤ ε) :
    psq (fib (tgt0 d) (tree.rv (liftK M (Kb d)) [Lf M d] (eb hd 1)) -
        fib (shift10 d) (tree.pv (liftK M (Kb d)) (eb hd 1))) ≤ 32 * ((MA : ℝ) + MB) * ε := by
  set m : ℕ := MA + MB
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hpsq_eq : ∀ z : ℂ,
      psq (fib (tgt0 d) (tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1)) -
          z • fib (shift10 d) (tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1))) =
        ∑ i : tree.Path × (Fin 2 × Fin d),
          ‖∑ n ∈ Finset.range (m + 1 + 1), qpt_tiltCoef hd tree i n * z ^ n‖ ^ 2 := by
    intro z
    rw [qpt_psq_eq_sum_prod]
    exact Finset.sum_congr rfl fun i _ => by rw [qpt_tilt_expand_m hd tree hA hB z i]
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = 1 / (m : ℝ) :=
    ⟨Real.sqrt (1 / (m : ℝ)), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  obtain ⟨ω, hω⟩ := qc_exists_primitiveRoot (N := m + 2) (by omega)
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
  have h8 := qc_one_add_inv_pow_le hAB
  have hk : ∀ k ∈ Finset.range (m + 2), ∑ i : tree.Path × (Fin 2 × Fin d),
      ‖∑ n ∈ Finset.range (m + 1 + 1),
        qpt_tiltCoef hd tree i n * ((r : ℂ) * ω ^ k) ^ n‖ ^ 2 ≤ 32 * ε := by
    intro k _
    have hp := tilt_bound hd tree hA hB hε ((r : ℂ) * ω ^ k)
    rw [hpsq_eq] at hp
    rw [qpt_norm_ofReal_mul_pow hr0 hω1 k, hr2] at hp
    refine hp.trans ?_
    have h4 : 4 * (1 + 1 / (m : ℝ)) ^ (m + 1) ≤ 4 * 8 :=
      mul_le_mul_of_nonneg_left h8 (by norm_num)
    calc 4 * (1 + 1 / (m : ℝ)) ^ (m + 1) * ε ≤ 4 * 8 * ε := mul_le_mul_of_nonneg_right h4 hε0
      _ = 32 * ε := by norm_num
  have hlin := qc_linear_coeff_le (ι := tree.Path × (Fin 2 × Fin d)) (D := m + 1) (N := m + 2)
    (by omega) (by omega) hω r (qpt_tiltCoef hd tree)
  have hsum := Finset.sum_le_sum hk
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hS : ∑ i : tree.Path × (Fin 2 × Fin d), ‖qpt_tiltCoef hd tree i 1‖ ^ 2 =
      psq (fib (tgt0 d) (tree.rv (liftK M (Kb d)) [Lf M d] (eb hd 1)) -
        fib (shift10 d) (tree.pv (liftK M (Kb d)) (eb hd 1))) := by
    rw [qpt_psq_eq_sum_prod]
    exact Finset.sum_congr rfl fun i _ => by rw [qpt_tiltCoef_one]
  rw [hS] at hlin
  have h1 := le_of_mul_le_mul_left (hlin.trans hsum) (Nat.cast_pos.mpr (by omega))
  have hmr : (m : ℝ) * r ^ 2 = 1 := by rw [hr2, mul_one_div_cancel hm0.ne']
  have hmc : (m : ℝ) = (MA : ℝ) + MB := by simp [m]
  calc psq (fib (tgt0 d) (tree.rv (liftK M (Kb d)) [Lf M d] (eb hd 1)) -
        fib (shift10 d) (tree.pv (liftK M (Kb d)) (eb hd 1)))
      = (m : ℝ) * (r ^ 2 * psq (fib (tgt0 d) (tree.rv (liftK M (Kb d)) [Lf M d] (eb hd 1)) -
        fib (shift10 d) (tree.pv (liftK M (Kb d)) (eb hd 1)))) := by
        rw [← mul_assoc, hmr, one_mul]
    _ ≤ (m : ℝ) * (32 * ε) := mul_le_mul_of_nonneg_left h1 hm0.le
    _ = 32 * ((MA : ℝ) + MB) * ε := by rw [hmc]; ring

/-- **Step (6): `⟨v₀, T h⟩ = 0`** ("Now `⟨v₀|T|h⟩ = 0`"; the time-ordered `T`, P51/FL37):
`pinner_pv_crossOp_rv` with `W D` and `L` centred and `L₁ = 0` (`base_J_facts`, `Lf_facts`). -/
theorem T_h_orth (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) :
    pinner (tree.pv (liftK M (Kb d)) (eb hd 0))
      (crossOp tree (tree.rv (liftK M (Kb d)) [Lf M d] (eb hd 1))) = 0 := by
  obtain ⟨-, -, hBc, -⟩ := base_J_facts (M := M) hd
  obtain ⟨hLc, -, -, hL1⟩ := Lf_facts (M := M) (d := d)
  exact pinner_pv_crossOp_rv _ _ (liftK_complete M (Kb_complete hd)) hBc hLc hL1 tree _ _

/-- **Step (7): the norms** ("The same last-position argument gives `‖T v₀‖, ‖T† v₀‖ ≤ √(mℓ)`,
`‖T h‖ = O(√(mℓ(m+ℓ)))`"), with the factors of the triangle inequality: `crossOp_pv` and
`crossAdj_pv` give two terms with `‖·‖² ≤ M_A M_B` (`repOpB_bound`, `base_J_facts`),
`crossOp_rv_single` gives eight terms with `‖·‖² ≤ M_A M_B (M_A+M_B)` (`repOpB_bound` for the six
strict triples, `repOpB_pair_bound` with `JC L` (`Lf_facts`) for the two coincident pairs). -/
theorem T_norms (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    {MA MB : ℕ} (hA : TC.boxCalls false tree ≤ MA) (hB : TC.boxCalls true tree ≤ MB) :
    pnorm (crossOp tree (tree.pv (liftK M (Kb d)) (eb hd 0))) ≤
        2 * Real.sqrt ((MA : ℝ) * MB) ∧
      pnorm (crossAdj tree (tree.pv (liftK M (Kb d)) (eb hd 0))) ≤
        2 * Real.sqrt ((MA : ℝ) * MB) ∧
      pnorm (crossOp tree (tree.rv (liftK M (Kb d)) [Lf M d] (eb hd 1))) ≤
        8 * Real.sqrt ((MA : ℝ) * MB * (MA + MB)) := by
  have hK := liftK_complete M (Kb_complete hd)
  obtain ⟨hAc, hAc', hBc, hBc'⟩ := base_J_facts (M := M) hd
  obtain ⟨hLc, hL, hCL, hL1⟩ := Lf_facts (M := M) (d := d)
  have hA' : (TC.boxCalls false tree : ℝ) ≤ MA := Nat.cast_le.mpr hA
  have hB' : (TC.boxCalls true tree : ℝ) ≤ MB := Nat.cast_le.mpr hB
  have hA0 : (0 : ℝ) ≤ TC.boxCalls false tree := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ TC.boxCalls true tree := Nat.cast_nonneg _
  have hMA0 : (0 : ℝ) ≤ MA := Nat.cast_nonneg _
  have hMB0 : (0 : ℝ) ≤ MB := Nat.cast_nonneg _
  have hAB : ∀ c : Bool, (TC.boxCalls c tree : ℝ) * (TC.boxCalls (!c) tree : ℝ) ≤ (MA : ℝ) * MB := by
    intro c
    cases c
    · simpa using mul_le_mul hA' hB' hB0 hMA0
    · simpa [mul_comm] using mul_le_mul hA' hB' hB0 hMA0
  have hABsum : (TC.boxCalls false tree : ℝ) + TC.boxCalls true tree ≤ (MA : ℝ) + MB :=
    add_le_add hA' hB'
  have hsum_bool : ∀ f : Bool → tree.Path → Fin 2 × Fin d → ℂ,
      ∑ c : Bool, f c = f false + f true := fun f => by rw [Fintype.sum_bool, add_comm]
  have hpair : ∀ (J₁ J₂ : Fin 2 → CMatrix (Fin d × M)) (c : Bool),
      IsCentered (liftK M (Kb d)) J₁ ∧ IsContr J₁ →
      IsCentered (liftK M (Kb d)) J₂ ∧ IsContr J₂ →
      pnorm (rvB (liftK M (Kb d)) tree [(some c, J₁), (some (!c), J₂)] (eb hd 0)) ≤
        Real.sqrt ((MA : ℝ) * MB) := by
    intro J₁ J₂ c h1 h2
    refine Real.sqrt_le_sqrt ?_
    have hb := repOpB_bound (liftK M (Kb d)) hK [(some c, J₁), (some (!c), J₂)]
      (by intro J hJ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ; rcases hJ with rfl | rfl <;> assumption)
      tree (eb hd 0)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      boxCount_some, vsq_eb hd 0] at hb
    exact hb.trans (hAB c)
  have htri : ∀ (J₁ J₂ J₃ : Fin 2 → CMatrix (Fin d × M)) (t₁ t₂ t₃ : Option Bool),
      IsCentered (liftK M (Kb d)) J₁ ∧ IsContr J₁ →
      IsCentered (liftK M (Kb d)) J₂ ∧ IsContr J₂ →
      IsCentered (liftK M (Kb d)) J₃ ∧ IsContr J₃ →
      (qpt_boxCount t₁ tree : ℝ) * qpt_boxCount t₂ tree * qpt_boxCount t₃ tree ≤
        (MA : ℝ) * MB * (MA + MB) →
      pnorm (rvB (liftK M (Kb d)) tree [(t₁, J₁), (t₂, J₂), (t₃, J₃)] (eb hd 1)) ≤
        Real.sqrt ((MA : ℝ) * MB * (MA + MB)) := by
    intro J₁ J₂ J₃ t₁ t₂ t₃ h1 h2 h3 hprod
    refine Real.sqrt_le_sqrt ?_
    have hb := repOpB_bound (liftK M (Kb d)) hK [(t₁, J₁), (t₂, J₂), (t₃, J₃)]
      (by intro J hJ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ; rcases hJ with rfl | rfl | rfl <;> assumption)
      tree (eb hd 1)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      vsq_eb hd 1] at hb
    refine hb.trans ?_
    linarith [hprod]
  have hprod_none : ∀ c : Bool,
      ((TC.boxCalls false tree : ℝ) + TC.boxCalls true tree) *
        (TC.boxCalls c tree : ℝ) * (TC.boxCalls (!c) tree : ℝ) ≤ (MA : ℝ) * MB * (MA + MB) := by
    intro c
    have h1 : ((TC.boxCalls false tree : ℝ) + TC.boxCalls true tree) *
          ((TC.boxCalls c tree : ℝ) * (TC.boxCalls (!c) tree : ℝ)) ≤
        ((MA : ℝ) + MB) * ((MA : ℝ) * MB) :=
      mul_le_mul hABsum (hAB c) (by positivity) (by positivity)
    linarith
  have hprod_sq : ∀ c : Bool,
      (TC.boxCalls c tree : ℝ) ^ 2 * (TC.boxCalls (!c) tree : ℝ) ≤ (MA : ℝ) * MB * (MA + MB) := by
    intro c
    have hc_le : (TC.boxCalls c tree : ℝ) ≤ (TC.boxCalls false tree : ℝ) + TC.boxCalls true tree := by
      cases c <;> linarith
    have h1 : (TC.boxCalls c tree : ℝ) ^ 2 * (TC.boxCalls (!c) tree : ℝ) ≤
        ((TC.boxCalls false tree : ℝ) + TC.boxCalls true tree) *
          (TC.boxCalls c tree : ℝ) * (TC.boxCalls (!c) tree : ℝ) := by
      have : (TC.boxCalls c tree : ℝ) ^ 2 * (TC.boxCalls (!c) tree : ℝ) =
          (TC.boxCalls c tree : ℝ) * ((TC.boxCalls c tree : ℝ) * (TC.boxCalls (!c) tree : ℝ)) := by
        ring
      have h2 := mul_le_mul_of_nonneg_right hc_le
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) :
          0 ≤ (TC.boxCalls c tree : ℝ) * (TC.boxCalls (!c) tree : ℝ))
      linarith
    exact h1.trans (hprod_none c)
  refine ⟨?_, ?_, ?_⟩
  · rw [crossOp_pv, hsum_bool]
    have hf := hpair _ _ false ⟨hAc, hAc'⟩ ⟨hBc, hBc'⟩
    have ht := hpair _ _ true ⟨hAc, hAc'⟩ ⟨hBc, hBc'⟩
    have ha := pnorm_add_le
      (rvB (liftK M (Kb d)) tree [(some false, JA (liftK M (Kb d))), (some (!false), JB (liftK M (Kb d)))] (eb hd 0))
      (rvB (liftK M (Kb d)) tree [(some true, JA (liftK M (Kb d))), (some (!true), JB (liftK M (Kb d)))] (eb hd 0))
    linarith
  · rw [crossAdj_pv, hsum_bool]
    have hf := hpair _ _ false ⟨hBc, hBc'⟩ ⟨hAc, hAc'⟩
    have ht := hpair _ _ true ⟨hBc, hBc'⟩ ⟨hAc, hAc'⟩
    have ha := pnorm_add_le
      (rvB (liftK M (Kb d)) tree [(some false, JB (liftK M (Kb d))), (some (!false), JA (liftK M (Kb d)))] (eb hd 0))
      (rvB (liftK M (Kb d)) tree [(some true, JB (liftK M (Kb d))), (some (!true), JA (liftK M (Kb d)))] (eb hd 0))
    linarith
  · rw [crossOp_rv_single _ _ hL1, hsum_bool]
    have h4c : ∀ c : Bool,
        pnorm (rvB (liftK M (Kb d)) tree [(none, Lf M d), (some c, JA (liftK M (Kb d))), (some (!c), JB (liftK M (Kb d)))] (eb hd 1) +
          rvB (liftK M (Kb d)) tree [(some c, JA (liftK M (Kb d))), (none, Lf M d), (some (!c), JB (liftK M (Kb d)))] (eb hd 1) +
          rvB (liftK M (Kb d)) tree [(some c, JA (liftK M (Kb d))), (some (!c), JB (liftK M (Kb d))), (none, Lf M d)] (eb hd 1) +
          rvB (liftK M (Kb d)) tree [(some c, JC (Lf M d)), (some (!c), JB (liftK M (Kb d)))] (eb hd 1)) ≤
        4 * Real.sqrt ((MA : ℝ) * MB * (MA + MB)) := by
      intro c
      have b1 := htri _ _ _ none (some c) (some (!c)) ⟨hLc, hL⟩ ⟨hAc, hAc'⟩ ⟨hBc, hBc'⟩
        (by simpa [boxCount_none, boxCount_some] using hprod_none c)
      have b2 := htri _ _ _ (some c) none (some (!c)) ⟨hAc, hAc'⟩ ⟨hLc, hL⟩ ⟨hBc, hBc'⟩
        (by
          simp only [boxCount_none, boxCount_some, Nat.cast_add]
          rw [show (TC.boxCalls c tree : ℝ) * ((TC.boxCalls false tree : ℝ) + TC.boxCalls true tree) *
            TC.boxCalls (!c) tree = ((TC.boxCalls false tree : ℝ) + TC.boxCalls true tree) *
            TC.boxCalls c tree * TC.boxCalls (!c) tree by ring]
          exact hprod_none c)
      have b3 := htri _ _ _ (some c) (some (!c)) none ⟨hAc, hAc'⟩ ⟨hBc, hBc'⟩ ⟨hLc, hL⟩
        (by
          simp only [boxCount_none, boxCount_some, Nat.cast_add]
          rw [show (TC.boxCalls c tree : ℝ) * TC.boxCalls (!c) tree *
            ((TC.boxCalls false tree : ℝ) + TC.boxCalls true tree) =
            ((TC.boxCalls false tree : ℝ) + TC.boxCalls true tree) *
            TC.boxCalls c tree * TC.boxCalls (!c) tree by ring]
          exact hprod_none c)
      have b4 : pnorm (rvB (liftK M (Kb d)) tree [(some c, JC (Lf M d)), (some (!c), JB (liftK M (Kb d)))] (eb hd 1)) ≤
          Real.sqrt ((MA : ℝ) * MB * (MA + MB)) := by
        refine Real.sqrt_le_sqrt ?_
        have hb := repOpB_pair_bound (liftK M (Kb d)) hK (some c) (some (!c))
          (JC (Lf M d)) (JB (liftK M (Kb d))) hCL hBc hBc' tree (eb hd 1)
        simp only [boxCount_some, vsq_eb hd 1, mul_one] at hb
        exact hb.trans (hprod_sq c)
      exact qpt_pnorm_add4_le _ _ _ _ b1 b2 b3 b4
    have hadd := pnorm_add_le
      (rvB (liftK M (Kb d)) tree [(none, Lf M d), (some false, JA (liftK M (Kb d))), (some (!false), JB (liftK M (Kb d)))] (eb hd 1) +
        rvB (liftK M (Kb d)) tree [(some false, JA (liftK M (Kb d))), (none, Lf M d), (some (!false), JB (liftK M (Kb d)))] (eb hd 1) +
        rvB (liftK M (Kb d)) tree [(some false, JA (liftK M (Kb d))), (some (!false), JB (liftK M (Kb d))), (none, Lf M d)] (eb hd 1) +
        rvB (liftK M (Kb d)) tree [(some false, JC (Lf M d)), (some (!false), JB (liftK M (Kb d)))] (eb hd 1))
      (rvB (liftK M (Kb d)) tree [(none, Lf M d), (some true, JA (liftK M (Kb d))), (some (!true), JB (liftK M (Kb d)))] (eb hd 1) +
        rvB (liftK M (Kb d)) tree [(some true, JA (liftK M (Kb d))), (none, Lf M d), (some (!true), JB (liftK M (Kb d)))] (eb hd 1) +
        rvB (liftK M (Kb d)) tree [(some true, JA (liftK M (Kb d))), (some (!true), JB (liftK M (Kb d))), (none, Lf M d)] (eb hd 1) +
        rvB (liftK M (Kb d)) tree [(some true, JC (Lf M d)), (some (!true), JB (liftK M (Kb d)))] (eb hd 1))
    linarith [h4c false, h4c true]

/-- **Steps (8)–(9): the core inequality** ("Thus `1 ≤ 4mℓε + O(√(mℓ(m+ℓ)ε))`"): if the circuit
simulates every pair of qubit channels (box `A`: `KA`, box `B`: `KB`) with error at most `ε` on the
Bell pair, then `1 ≤ 4 C_B² M_A M_B ε + 80 √(M_A M_B (M_A+M_B) ε)`.  (Route, as
`qc_core_of_bounds` of `QCAssembly`: `cross_chain_identity` with `Y = X_C`, `P = tgt0`, `f = v₀`
and `h`, using `T_h_orth`; Cauchy–Schwarz on its three terms; `mixed_coefficient` (the overlap
pairs `ovKraus d z_A`, `ovKraus d z_B`), `leak_small` and `swap_close` (the pair `Kb d`, `Kb d`),
`h_close` (the pairs `tiltKraus d z`, `tiltKraus d z`; `simErr2_self`) and `T_norms` give
`2 |⟨v₀, X_C T v₀⟩| ≤ (24√2 + 40) √(M_A M_B (M_A+M_B) ε)`, using `M_A + M_B ≥ 1`.) -/
private theorem pair_core_real {ma mb ε I a b c A B C : ℝ}
    (hma : 1 ≤ ma) (hmb : 1 ≤ mb) (hε : 0 ≤ ε)
    (ha : a ≤ 2 * Real.sqrt (ma * mb)) (hb0 : 0 ≤ b)
    (hb : b ≤ 8 * Real.sqrt (ma * mb * (ma + mb)))
    (hc0 : 0 ≤ c) (hc : c ≤ 2 * Real.sqrt (ma * mb))
    (hA0 : 0 ≤ A) (hA : A ≤ 2 * Real.sqrt (2 * ε))
    (hB0 : 0 ≤ B) (hB : B ^ 2 ≤ 32 * (ma + mb) * ε)
    (hC0 : 0 ≤ C) (hC : C ≤ 2 * Real.sqrt ε)
    (hI1 : 1 - 4 * LC.C_B ^ 2 * ma * mb * ε ≤ 2 * I)
    (hI2 : I ≤ a * (A + B) + C * b + C * c) :
    1 ≤ 4 * LC.C_B ^ 2 * ma * mb * ε + 80 * Real.sqrt (ma * mb * (ma + mb) * ε) := by
  have hmab0 : 0 ≤ ma * mb := by positivity
  have hsum1 : 1 ≤ ma + mb := by linarith
  have hsum0 : 0 ≤ ma + mb := by linarith
  set s : ℝ := Real.sqrt (ma * mb * (ma + mb) * ε)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hle_s : Real.sqrt (ma * mb * ε) ≤ s := by
    refine Real.sqrt_le_sqrt ?_
    calc ma * mb * ε = ma * mb * 1 * ε := by ring
      _ ≤ ma * mb * (ma + mb) * ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum1 hmab0) hε
  have hs2 : Real.sqrt 2 ≤ 5 / 3 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have hB' : B ≤ 4 * Real.sqrt 2 * Real.sqrt ((ma + mb) * ε) := by
    refine (Real.le_sqrt_of_sq_le hB).trans (le_of_eq ?_)
    have h32 : (32 : ℝ) * (ma + mb) * ε = 4 ^ 2 * 2 * ((ma + mb) * ε) := by ring
    rw [h32, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h1 : a * A ≤ 4 * Real.sqrt 2 * s := by
    calc a * A ≤ (2 * Real.sqrt (ma * mb)) * (2 * Real.sqrt (2 * ε)) :=
          mul_le_mul ha hA hA0 (by positivity)
      _ = 4 * Real.sqrt 2 * Real.sqrt (ma * mb * ε) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
            show 2 * Real.sqrt (ma * mb) * (2 * (Real.sqrt 2 * Real.sqrt ε)) =
              4 * Real.sqrt 2 * (Real.sqrt (ma * mb) * Real.sqrt ε) by ring,
            ← Real.sqrt_mul hmab0 ε]
      _ ≤ 4 * Real.sqrt 2 * s := mul_le_mul_of_nonneg_left hle_s (by positivity)
  have h2 : a * B ≤ 8 * Real.sqrt 2 * s := by
    calc a * B ≤ (2 * Real.sqrt (ma * mb)) * (4 * Real.sqrt 2 * Real.sqrt ((ma + mb) * ε)) :=
          mul_le_mul ha hB' hB0 (by positivity)
      _ = 8 * Real.sqrt 2 * (Real.sqrt (ma * mb) * Real.sqrt ((ma + mb) * ε)) := by ring
      _ = 8 * Real.sqrt 2 * s := by
          rw [← Real.sqrt_mul hmab0]
          congr 2
          ring
  have h3 : C * b ≤ 16 * s := by
    calc C * b ≤ (2 * Real.sqrt ε) * (8 * Real.sqrt (ma * mb * (ma + mb))) :=
          mul_le_mul hC hb hb0 (by positivity)
      _ = 16 * (Real.sqrt (ma * mb * (ma + mb)) * Real.sqrt ε) := by ring
      _ = 16 * s := by rw [← Real.sqrt_mul (by positivity)]
  have h4 : C * c ≤ 4 * s := by
    calc C * c ≤ (2 * Real.sqrt ε) * (2 * Real.sqrt (ma * mb)) :=
          mul_le_mul hC hc hc0 (by positivity)
      _ = 4 * (Real.sqrt (ma * mb) * Real.sqrt ε) := by ring
      _ = 4 * Real.sqrt (ma * mb * ε) := by rw [← Real.sqrt_mul hmab0]
      _ ≤ 4 * s := mul_le_mul_of_nonneg_left hle_s (by norm_num)
  have h2I : 2 * I ≤ (24 * Real.sqrt 2 + 40) * s := by linarith
  have hcoeff : 24 * Real.sqrt 2 + 40 ≤ 80 := by linarith
  have hlast : (24 * Real.sqrt 2 + 40) * s ≤ 80 * s := mul_le_mul_of_nonneg_right hcoeff hs0
  linarith

theorem pair_core_ineq (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    {MA MB : ℕ} (hMA : 1 ≤ MA) (hMB : 1 ≤ MB)
    (hA : TC.boxCalls false tree ≤ MA) (hB : TC.boxCalls true tree ≤ MB) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (KA KB : Fin 2 → CMatrix (Fin d)) (hKA : ∑ j, (KA j)ᴴ * KA j = 1)
      (hKB : ∑ j, (KB j)ᴴ * KB j = 1), simErr2 hd tree KA KB hKA hKB ≤ ε) :
    1 ≤ 4 * LC.C_B ^ 2 * (MA : ℝ) * MB * ε +
      80 * Real.sqrt ((MA : ℝ) * MB * (MA + MB) * ε) := by
  let v0 := tree.pv (liftK M (Kb d)) (eb hd 0)
  let v1 := tree.pv (liftK M (Kb d)) (eb hd 1)
  let h := tree.rv (liftK M (Kb d)) [Lf M d] (eb hd 1)
  have hself : ∀ (K : Fin 2 → CMatrix (Fin d)) (hK : ∑ j, (K j)ᴴ * K j = 1),
      simErr hd tree K hK ≤ ε := fun K hK => by
    rw [← simErr2_self]
    exact hε K K hK hK
  have hmixed := mixed_coefficient hd tree hMA hMB hA hB
    (fun zA zB hzA hzB => hε _ _ (ovKraus_complete hd hzA) (ovKraus_complete hd hzB))
  have hov : 1 - 4 * LC.C_B ^ 2 * (MA : ℝ) * MB * ε ≤
      2 * ‖pinner v0 (fib (ctrlX d) (crossOp tree v0))‖ := by
    have hre := Complex.re_le_norm (pinner v0 (fib (ctrlX d) (crossOp tree v0)))
    linarith
  have hleak := leak_small hd tree (hself (Kb d) (Kb_complete hd))
  have hswap := swap_close hd tree (hself (Kb d) (Kb_complete hd))
  have hclose := h_close hd tree (by omega : 1 ≤ MA + MB) hA hB hε0
    (fun z => hself (tiltKraus d z) (tiltKraus_complete hd z))
  have horth := T_h_orth hd tree
  obtain ⟨hTv0, hTadj, hTh⟩ := T_norms hd tree hA hB
  obtain ⟨-, hPh, hXP⟩ := fibre_facts (d := d)
  have hchain := cross_chain_identity tree (ctrlX d) (tgt0 d) hPh hXP v0 h horth
  have h1 := norm_pinner_le (crossAdj tree v0) (fib (ctrlX d) (fib (tgt0 d) v0) - fib (tgt0 d) h)
  have h2 := norm_pinner_le (fib (1 - tgt0 d) v0) (crossOp tree h)
  have h3 := norm_pinner_le (fib (1 - tgt0 d) v0) (fib (ctrlX d) (crossOp tree v0))
  rw [pnorm_fib_ctrlX] at h3
  have h4 := pnorm_add_le (fib (ctrlX d) (fib (tgt0 d) v0) - fib (shift10 d) v1)
    (fib (shift10 d) v1 - fib (tgt0 d) h)
  rw [sub_add_sub_cancel, pnorm_sub_comm (fib (shift10 d) v1) (fib (tgt0 d) h)] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (pnorm_nonneg (crossAdj tree v0))
  have h6 := norm_add_le
    (pinner (crossAdj tree v0) (fib (ctrlX d) (fib (tgt0 d) v0) - fib (tgt0 d) h) -
      pinner (fib (1 - tgt0 d) v0) (crossOp tree h))
    (pinner (fib (1 - tgt0 d) v0) (fib (ctrlX d) (crossOp tree v0)))
  have h7 := norm_sub_le
    (pinner (crossAdj tree v0) (fib (ctrlX d) (fib (tgt0 d) v0) - fib (tgt0 d) h))
    (pinner (fib (1 - tgt0 d) v0) (crossOp tree h))
  have hI2 : ‖pinner v0 (fib (ctrlX d) (crossOp tree v0))‖ ≤
      pnorm (crossAdj tree v0) * (pnorm (fib (ctrlX d) (fib (tgt0 d) v0) - fib (shift10 d) v1) +
          pnorm (fib (tgt0 d) h - fib (shift10 d) v1)) +
        pnorm (fib (1 - tgt0 d) v0) * pnorm (crossOp tree h) +
        pnorm (fib (1 - tgt0 d) v0) * pnorm (crossOp tree v0) := by
    rw [hchain]
    linarith
  have hBsq : pnorm (fib (tgt0 d) h - fib (shift10 d) v1) ^ 2 ≤ 32 * ((MA : ℝ) + MB) * ε := by
    rw [pnorm_sq]
    exact hclose
  exact pair_core_real (by exact_mod_cast hMA) (by exact_mod_cast hMB) hε0
    hTadj (pnorm_nonneg _) hTh (pnorm_nonneg _) hTv0 (pnorm_nonneg _) hswap
    (pnorm_nonneg _) hBsq (pnorm_nonneg _) hleak hov hI2

end steps

/-- **`[S2]`: the two-box qubit bound** (Theorem 6 for bounded `d`; "This gives
`ε ≳ 1/(M_A M_B²)`, enough for bounded `d`"): for a circuit of Theorem 6 (it receives the control
and the target) whose paths call box `A` at most `M_A` times and box `B` at most `M_B ≥ M_A`
times, some pair of qubit channels (Kraus rank two, on the levels `{0, 1}` of `Fin d`) has
`c_q/(M_A M_B²) ≤ ½‖QC[A,B] - SW[A,B]‖_◇`.  (Route: `by_contra`; `plusTree T` makes the same calls
per box (`boxCalls_plusTree`) with no larger error (`simErr2_plusTree_le`), so `pair_core_ineq`
holds for `plusTree T` with `ε = c_q/(M_A M_B²)`; `M_A M_B (M_A+M_B) ≤ 2 M_A M_B²` and
`M_A M_B ε ≤ c_q` make its right side `< 1` for small `c_q`, e.g. `c_q = 2⁻¹⁶`.) -/
theorem qubit_pair_lower : ∃ c_q : ℝ, 0 < c_q ∧
    ∀ (d MA MB : ℕ) [NeZero d], 2 ≤ d → 1 ≤ MA → MA ≤ MB →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
        TC.boxCalls false tree ≤ MA → TC.boxCalls true tree ≤ MB →
        ∃ (KA KB : Fin 2 → CMatrix (Fin d)) (hKA : ∑ j, (KA j)ᴴ * KA j = 1)
          (hKB : ∑ j, (KB j)ᴴ * KB j = 1),
          c_q / ((MA : ℝ) * (MB : ℝ) ^ 2) ≤ TC.simulationError tree KA KB hKA hKB := by
  refine ⟨1 / 65536, by norm_num, ?_⟩
  intro d MA MB _ hd hMA hAB q M _ _ tree hA hB
  by_contra hcon
  have hle : ∀ (KA KB : Fin 2 → CMatrix (Fin d)) (hKA : ∑ j, (KA j)ᴴ * KA j = 1)
      (hKB : ∑ j, (KB j)ᴴ * KB j = 1),
      simErr2 hd (plusTree tree) KA KB hKA hKB ≤ (1 / 65536 : ℝ) / ((MA : ℝ) * (MB : ℝ) ^ 2) := by
    intro KA KB hKA hKB
    exact (simErr2_plusTree_le hd tree KA KB hKA hKB).trans
      (le_of_lt (not_le.mp fun h => hcon ⟨KA, KB, hKA, hKB, h⟩))
  have hMB : 1 ≤ MB := le_trans hMA hAB
  have hMA' : (1 : ℝ) ≤ MA := by exact_mod_cast hMA
  have hMB' : (1 : ℝ) ≤ MB := by exact_mod_cast hMB
  have hAB' : (MA : ℝ) ≤ MB := by exact_mod_cast hAB
  have hε0 : (0 : ℝ) ≤ (1 / 65536 : ℝ) / ((MA : ℝ) * (MB : ℝ) ^ 2) := by positivity
  have hcore := pair_core_ineq hd (plusTree tree) hMA hMB
    (by rw [boxCalls_plusTree]; exact hA) (by rw [boxCalls_plusTree]; exact hB) hε0 hle
  rw [LC.C_B_eq] at hcore
  have hterm1 : 4 * (25 : ℝ) ^ 2 * (MA : ℝ) * MB * ((1 / 65536 : ℝ) / ((MA : ℝ) * (MB : ℝ) ^ 2)) ≤
      1 / 16 := by
    have hpos : (0 : ℝ) < (MA : ℝ) * (MB : ℝ) ^ 2 := by positivity
    have hne : (MA : ℝ) * (MB : ℝ) ≠ 0 := by positivity
    have heq : (MA : ℝ) * MB * ((1 / 65536 : ℝ) / ((MA : ℝ) * (MB : ℝ) ^ 2)) =
        (1 / 65536 : ℝ) / MB := by field_simp
    rw [show 4 * (25 : ℝ) ^ 2 * (MA : ℝ) * MB * ((1 / 65536 : ℝ) / ((MA : ℝ) * (MB : ℝ) ^ 2)) =
      2500 * ((MA : ℝ) * MB * ((1 / 65536 : ℝ) / ((MA : ℝ) * (MB : ℝ) ^ 2))) by ring, heq]
    have hdiv : (1 / 65536 : ℝ) / MB ≤ 1 / 65536 :=
      div_le_self (by norm_num) hMB'
    linarith
  have hterm2 : 80 * Real.sqrt ((MA : ℝ) * MB * (MA + MB) *
      ((1 / 65536 : ℝ) / ((MA : ℝ) * (MB : ℝ) ^ 2))) ≤ 5 / 8 := by
    have hrad : (MA : ℝ) * MB * (MA + MB) * ((1 / 65536 : ℝ) / ((MA : ℝ) * (MB : ℝ) ^ 2)) ≤
        (1 / 128 : ℝ) ^ 2 := by
      have h1 : (MA : ℝ) + MB ≤ 2 * MB := by linarith
      have h2 : (MA : ℝ) * MB * (MA + MB) ≤ 2 * ((MA : ℝ) * (MB : ℝ) ^ 2) := by
        calc (MA : ℝ) * MB * (MA + MB) ≤ (MA : ℝ) * MB * (2 * MB) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * ((MA : ℝ) * (MB : ℝ) ^ 2) := by ring
      have hpos : (0 : ℝ) < (MA : ℝ) * (MB : ℝ) ^ 2 := by positivity
      calc (MA : ℝ) * MB * (MA + MB) * ((1 / 65536 : ℝ) / ((MA : ℝ) * (MB : ℝ) ^ 2))
          ≤ 2 * ((MA : ℝ) * (MB : ℝ) ^ 2) * ((1 / 65536 : ℝ) / ((MA : ℝ) * (MB : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right h2 hε0
        _ = 2 * (1 / 65536 : ℝ) := by field_simp
        _ ≤ (1 / 128 : ℝ) ^ 2 := by norm_num
    have hsq : Real.sqrt ((MA : ℝ) * MB * (MA + MB) *
        ((1 / 65536 : ℝ) / ((MA : ℝ) * (MB : ℝ) ^ 2))) ≤ 1 / 128 :=
      (Real.sqrt_le_sqrt hrad).trans (le_of_eq (Real.sqrt_sq (by norm_num)))
    linarith
  linarith

end
end Indefinite.LApp
