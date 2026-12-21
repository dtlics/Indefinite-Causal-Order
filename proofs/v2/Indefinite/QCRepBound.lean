import Indefinite.QCRepOp

/-!
# Proposition 8: norm bounds for replaced path operators

Blueprint module for the proof of Proposition 8 (`Indefinite.qubit_cubic_lower_bound`).

"The same cancellation controls the norms.  Replace `D` at `k` increasing positions by a fixed list
of contractions `J` satisfying `D†J = 0`.  In the sum over choices, distinct last positions are
orthogonal.  Grouping by that position and inducting on `k` bounds the norm by `q^{k/2}`."

* `repOp_multi_bound` : the inductive statement (several inputs at once);
* `repOp_bound` : `‖R_{Js} ψ‖² ≤ q^k ‖ψ‖²` for a list of `k` centred contractions;
* `repOp_pair_bound` : `‖R_{[J, J']} ψ‖² ≤ q³ ‖ψ‖²` if only the last member `J'` is centred
  ("If `L` lands at `s`, sum over `s` by the triangle inequality at cost `q`.  The later position
  still costs `√q`");
* `JA_JB_facts` : `W D` and `W† D` are centred contractions when `Ko₀ᴴ Ko₁ = Ko₁ᴴ Ko₀ = 0`.
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite
noncomputable section
universe u

namespace QCRepBoundAux

/-! ### Private helpers: squared norms of vectors and Kraus families -/

section vectors
variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem qcrb_vsq_zero : vsq (0 : X → ℂ) = 0 := by
  simp [vsq]

private theorem qcrb_vsq_eq_dot (v : X → ℂ) : (vsq v : ℂ) = star v ⬝ᵥ v := by
  simp only [vsq, dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Complex.conj_mul', starRingEnd_apply]

/-- `∑ᵢ ⟨Kᵢ a, Jᵢ b⟩ = ⟨a, (∑ᵢ Kᵢᴴ Jᵢ) b⟩`. -/
private theorem qcrb_sum_dot_mulVec {ι : Type*} [Fintype ι] (K J : ι → Matrix X Y ℂ)
    (a b : Y → ℂ) :
    ∑ i, star (K i *ᵥ a) ⬝ᵥ (J i *ᵥ b) = star a ⬝ᵥ ((∑ i, (K i)ᴴ * J i) *ᵥ b) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]

/-- A complete Kraus family is an isometry: `∑ᵢ ‖Kᵢ ψ‖² = ‖ψ‖²`. -/
private theorem qcrb_sum_vsq_mulVec {ι : Type*} [Fintype ι] [DecidableEq Y] (K : ι → Matrix X Y ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (ψ : Y → ℂ) : ∑ i, vsq (K i *ᵥ ψ) = vsq ψ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [qcrb_vsq_eq_dot]
  rw [qcrb_sum_dot_mulVec, hK, Matrix.one_mulVec]

/-- Cross terms vanish when `∑ᵢ Kᵢᴴ Jᵢ = 0`. -/
private theorem qcrb_sum_vsq_add {ι : Type*} [Fintype ι] (K J : ι → Matrix X Y ℂ)
    (h : ∑ i, (K i)ᴴ * J i = 0) (a b : Y → ℂ) :
    ∑ i, vsq (K i *ᵥ a + J i *ᵥ b) = ∑ i, vsq (K i *ᵥ a) + ∑ i, vsq (J i *ᵥ b) := by
  have h1 : ∑ i, star (K i *ᵥ a) ⬝ᵥ (J i *ᵥ b) = 0 := by
    rw [qcrb_sum_dot_mulVec, h, Matrix.zero_mulVec, dotProduct_zero]
  have h' : ∑ i, (J i)ᴴ * K i = 0 := by
    have h2 := congrArg Matrix.conjTranspose h
    rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_zero] at h2
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h2
  have h2 : ∑ i, star (J i *ᵥ b) ⬝ᵥ (K i *ᵥ a) = 0 := by
    rw [qcrb_sum_dot_mulVec, h', Matrix.zero_mulVec, dotProduct_zero]
  have key : ∀ i, (vsq (K i *ᵥ a + J i *ᵥ b) : ℂ) = (vsq (K i *ᵥ a) : ℂ) +
      (vsq (J i *ᵥ b) : ℂ) + (star (K i *ᵥ a) ⬝ᵥ (J i *ᵥ b) + star (J i *ᵥ b) ⬝ᵥ (K i *ᵥ a)) := by
    intro i
    rw [qcrb_vsq_eq_dot, qcrb_vsq_eq_dot, qcrb_vsq_eq_dot, star_add, add_dotProduct,
      dotProduct_add, dotProduct_add]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum, Complex.ofReal_sum,
    Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, h1, h2]
  simp

/-- Weighted triangle inequality `t ‖x + y‖² ≤ (t + 1) ‖x‖² + t (t + 1) ‖y‖²`. -/
private theorem qcrb_norm_add_sq_weighted (t : ℝ) (ht : 0 ≤ t) (x y : ℂ) :
    t * ‖x + y‖ ^ 2 ≤ (t + 1) * ‖x‖ ^ 2 + t * (t + 1) * ‖y‖ ^ 2 := by
  have h1 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have h2 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : 0 ≤ (‖x‖ - t * ‖y‖) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h2 ht]

private theorem qcrb_psq_add_weighted {P : Type*} [Fintype P] (t : ℝ) (ht : 0 ≤ t)
    (f g : P → X → ℂ) : t * psq (f + g) ≤ (t + 1) * psq f + t * (t + 1) * psq g := by
  simp only [psq, vsq, Finset.mul_sum, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun π _ => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun x _ => qcrb_norm_add_sq_weighted t ht (f π x) (g π x))

end vectors

/-! ### Private helpers: shifted sequences and the weights `q^{k-i}` -/

section seqs

/-- `qcrbShift f = (0, f 0, f 1, …)`. -/
private def qcrbShift {V : Type*} [Zero V] (f : ℕ → V) : ℕ → V
  | 0 => 0
  | i + 1 => f i

private theorem qcrb_pow_add_pow_le (n : ℝ) (hn : 0 ≤ n) (m : ℕ) :
    n ^ (m + 1) + n ^ m ≤ (n + 1) ^ (m + 1) := by
  have h1 : n ^ m ≤ (n + 1) ^ m := pow_le_pow_left₀ hn (by linarith) m
  have h2 : (0 : ℝ) ≤ n + 1 := by linarith
  calc n ^ (m + 1) + n ^ m = n ^ m * (n + 1) := by ring
    _ ≤ (n + 1) ^ m * (n + 1) := mul_le_mul_of_nonneg_right h1 h2
    _ = (n + 1) ^ (m + 1) := by ring

/-- The weights: `∑ᵢ nᵏ⁻ⁱ (wᵢ + wᵢ₋₁) ≤ ∑ᵢ (n+1)ᵏ⁻ⁱ wᵢ` (with `w₋₁ = 0`), from
`n^m + n^(m-1) ≤ (n+1)^m`. -/
private theorem qcrb_weights_le (n : ℝ) (hn : 0 ≤ n) (k : ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ Finset.range (k + 1), n ^ (k - i) * (w i + qcrbShift w i) ≤
      ∑ i ∈ Finset.range (k + 1), (n + 1) ^ (k - i) * w i := by
  have hsplit : ∑ i ∈ Finset.range (k + 1), n ^ (k - i) * (w i + qcrbShift w i) =
      (∑ i ∈ Finset.range k, n ^ (k - i) * w i + w k) +
        ∑ i ∈ Finset.range k, n ^ (k - (i + 1)) * w i := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun i => n ^ (k - i) * w i),
      Finset.sum_range_succ' (fun i => n ^ (k - i) * qcrbShift w i)]
    simp [qcrbShift]
  have hR : ∑ i ∈ Finset.range (k + 1), (n + 1) ^ (k - i) * w i =
      ∑ i ∈ Finset.range k, (n + 1) ^ (k - i) * w i + w k := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
  rw [hsplit, hR]
  have hterm : ∀ i ∈ Finset.range k,
      n ^ (k - i) * w i + n ^ (k - (i + 1)) * w i ≤ (n + 1) ^ (k - i) * w i := by
    intro i hi
    have hik : k - i = (k - (i + 1)) + 1 := by
      have := Finset.mem_range.mp hi
      omega
    rw [hik, ← add_mul]
    exact mul_le_mul_of_nonneg_right (qcrb_pow_add_pow_le n hn _) (hw i)
  have h := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib] at h
  linarith

end seqs

/-! ### Private helpers: the members of a replacement list -/

section lists
variable {H : Type u} [Fintype H] [DecidableEq H]

/-- The input vectors of the subtree after one query, in the inductive multi-bound:
`φ_i = Ko_j ψ_i + (Js[i-1])_j ψ_{i-1}` (the second term absent for `i = 0`). -/
private def qcrbInput (Ko : Fin 2 → CMatrix H) (Js : List (Fin 2 → CMatrix H))
    (ψ : ℕ → H → ℂ) (j : Fin 2) (i : ℕ) : H → ℂ :=
  Ko j *ᵥ ψ i + qcrbShift (fun i' => Js.getD i' 0 j *ᵥ ψ i') i

private theorem qcrb_sum_ulift {M : Type*} [AddCommMonoid M] (g : Fin 2 → M) :
    ∑ j : ULift.{u} (Fin 2), g j.down = ∑ j, g j :=
  Equiv.sum_comp Equiv.ulift g

/-- Every member of the list, and the default `0` past its end, is a centred contraction. -/
private theorem qcrb_getD_facts (Ko : Fin 2 → CMatrix H) (Js : List (Fin 2 → CMatrix H))
    (hJs : ∀ J ∈ Js, IsCentered Ko J ∧ IsContr J) (i : ℕ) :
    IsCentered Ko (Js.getD i 0) ∧ IsContr (Js.getD i 0) := by
  by_cases h : i < Js.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    exact hJs _ (List.getElem_mem h)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    refine ⟨?_, ?_⟩
    · show ∑ j, (Ko j)ᴴ * (0 : Fin 2 → CMatrix H) j = 0
      simp
    · intro ψ
      show ∑ j, vsq ((0 : Fin 2 → CMatrix H) j *ᵥ ψ) ≤ vsq ψ
      simp only [Pi.zero_apply, Matrix.zero_mulVec, qcrb_vsq_zero, Finset.sum_const_zero]
      exact vsq_nonneg ψ

/-- One query step of the multi-bound: cross terms vanish by centring, the contraction costs at
most `‖ψ_{i-1}‖²`. -/
private theorem qcrb_sum_input_le (Ko : Fin 2 → CMatrix H) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1)
    (Js : List (Fin 2 → CMatrix H))
    (hD : ∀ i, IsCentered Ko (Js.getD i 0) ∧ IsContr (Js.getD i 0)) (ψ : ℕ → H → ℂ) (i : ℕ) :
    ∑ j, vsq (qcrbInput Ko Js ψ j i) ≤ vsq (ψ i) + qcrbShift (fun i => vsq (ψ i)) i := by
  cases i with
  | zero =>
    simp only [qcrbInput, qcrbShift, add_zero]
    exact le_of_eq (qcrb_sum_vsq_mulVec Ko hK (ψ 0))
  | succ i =>
    simp only [qcrbInput, qcrbShift]
    rw [qcrb_sum_vsq_add Ko (Js.getD i 0) (hD i).1, qcrb_sum_vsq_mulVec Ko hK]
    have := (hD i).2 (ψ i)
    linarith

end lists

end QCRepBoundAux

/-- `W D` and `W† D` (`JA Ko`, `JB Ko`) are centred contractions for an orthogonal complete pair. -/
theorem JA_JB_facts {H : Type u} [Fintype H] [DecidableEq H] (Ko : Fin 2 → CMatrix H)
    (hK : ∑ j, (Ko j)ᴴ * Ko j = 1) (h01 : (Ko 0)ᴴ * Ko 1 = 0) (h10 : (Ko 1)ᴴ * Ko 0 = 0) :
    IsCentered Ko (JA Ko) ∧ IsContr (JA Ko) ∧ IsCentered Ko (JB Ko) ∧ IsContr (JB Ko) := by
  have hsum : ∀ ψ : H → ℂ, vsq (Ko 0 *ᵥ ψ) + vsq (Ko 1 *ᵥ ψ) = vsq ψ := by
    intro ψ
    have h := QCRepBoundAux.qcrb_sum_vsq_mulVec Ko hK ψ
    rwa [Fin.sum_univ_two] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ∑ j, (Ko j)ᴴ * JA Ko j = 0
    rw [Fin.sum_univ_two]
    simp [JA, h10]
  · intro ψ
    show ∑ j, vsq (JA Ko j *ᵥ ψ) ≤ vsq ψ
    rw [Fin.sum_univ_two]
    have h1 := hsum ψ
    have h2 := vsq_nonneg (Ko 1 *ᵥ ψ)
    simp only [JA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_mulVec,
      QCRepBoundAux.qcrb_vsq_zero]
    linarith
  · show ∑ j, (Ko j)ᴴ * JB Ko j = 0
    rw [Fin.sum_univ_two]
    simp [JB, h01]
  · intro ψ
    show ∑ j, vsq (JB Ko j *ᵥ ψ) ≤ vsq ψ
    rw [Fin.sum_univ_two]
    have h1 := hsum ψ
    have h2 := vsq_nonneg (Ko 0 *ᵥ ψ)
    simp only [JB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_mulVec,
      QCRepBoundAux.qcrb_vsq_zero]
    linarith

end
end Indefinite

namespace ICO.BudgetQueryTree
noncomputable section
universe u

open Indefinite

variable {H O : Type u} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]
variable {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B]

open Indefinite.QCRepBoundAux

/-! ### Private helpers: one constructor at a time -/

/-- At a terminal node only the empty replacement survives. -/
private theorem Tree.qcrbStopSumDrop (Ko : Fin 2 → CMatrix H) (after : Channel B O)
    (Js : List (Fin 2 → CMatrix H)) (ψ : ℕ → B → ℂ) (κ : B × O) :
    ∑ i ∈ Finset.range (Js.length + 1),
        (Tree.stop after : Tree H O q B).repOp Ko (Js.drop i) κ *ᵥ ψ i =
      channelKraus after κ *ᵥ ψ Js.length := by
  rw [Finset.sum_range_succ, List.drop_length, Tree.repOp_stop_nil, Finset.sum_eq_zero, zero_add]
  intro i hi
  rw [List.drop_eq_getElem_cons (Finset.mem_range.mp hi), Tree.repOp_stop_cons, Matrix.zero_mulVec]

/-- At a query, the tail `Js.drop i` either keeps the oracle or uses its head `Js.getD i 0`
(which is `0` past the end of the list). -/
private theorem Tree.qcrbQueryRepOpDrop (Ko : Fin 2 → CMatrix H) (b : Bool)
    (after : Tree H O q H) (Js : List (Fin 2 → CMatrix H)) (i : ℕ) (j : ULift.{u} (Fin 2))
    (π : after.Path) :
    (Tree.query b after).repOp Ko (Js.drop i) (j, π) =
      after.repOp Ko (Js.drop i) π * Ko j.down +
        after.repOp Ko (Js.drop (i + 1)) π * Js.getD i 0 j.down := by
  by_cases h : i < Js.length
  · rw [List.drop_eq_getElem_cons h, Tree.repOp_query_cons, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h, Option.getD_some]
  · have h1 : Js.drop i = [] := List.drop_of_length_le (by omega)
    have h2 : Js.drop (i + 1) = [] := List.drop_of_length_le (by omega)
    have h3 : Js.getD i (0 : Fin 2 → CMatrix H) = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    rw [h1, h2, h3, Tree.repOp_query_nil, Pi.zero_apply, Matrix.mul_zero, add_zero]

/-- The multi-sum after a query is the multi-sum of the subtree with the inputs `qcrbInput`. -/
private theorem Tree.qcrbQuerySumDrop (Ko : Fin 2 → CMatrix H) (b : Bool) (after : Tree H O q H)
    (Js : List (Fin 2 → CMatrix H)) (ψ : ℕ → H → ℂ) (j : ULift.{u} (Fin 2)) (π : after.Path) :
    ∑ i ∈ Finset.range (Js.length + 1), (Tree.query b after).repOp Ko (Js.drop i) (j, π) *ᵥ ψ i =
      ∑ i ∈ Finset.range (Js.length + 1),
        after.repOp Ko (Js.drop i) π *ᵥ qcrbInput Ko Js ψ j.down i := by
  simp only [Tree.qcrbQueryRepOpDrop, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, qcrbInput,
    Matrix.mulVec_add, Finset.sum_add_distrib]
  congr 1
  conv_lhs => rw [Finset.sum_range_succ]
  conv_rhs => rw [Finset.sum_range_succ']
  have hk : Js.getD Js.length (0 : Fin 2 → CMatrix H) = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_refl _), Option.getD_none]
  simp only [qcrbShift, hk, Pi.zero_apply, Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero]

/-- **Inductive norm bound** for lists of centred contractions, with one input vector `ψ i` for
each tail `Js.drop i` of the list:
`∑_π ‖∑_i R^{(Js.drop i)}_π ψ_i‖² ≤ ∑_i q^{k-i} ‖ψ_i‖²`, `k = Js.length`. -/
theorem Tree.repOp_multi_bound (Ko : Fin 2 → CMatrix H) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1)
    (Js : List (Fin 2 → CMatrix H)) (hJs : ∀ J ∈ Js, IsCentered Ko J ∧ IsContr J)
    (tree : Tree H O q B) (ψ : ℕ → B → ℂ) :
    psq (fun π => ∑ i ∈ Finset.range (Js.length + 1), tree.repOp Ko (Js.drop i) π *ᵥ ψ i) ≤
      ∑ i ∈ Finset.range (Js.length + 1), (q : ℝ) ^ (Js.length - i) * vsq (ψ i) := by
  induction tree with
  | @stop n B _ _ after =>
    have h1 : psq (fun π => ∑ i ∈ Finset.range (Js.length + 1),
        (Tree.stop after : Tree H O n B).repOp Ko (Js.drop i) π *ᵥ ψ i) = vsq (ψ Js.length) := by
      simp only [psq]
      rw [Tree.sum_path_stop]
      simp only [Tree.qcrbStopSumDrop]
      exact qcrb_sum_vsq_mulVec (channelKraus after) (channelKraus_complete after) _
    rw [h1, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have h2 : 0 ≤ ∑ i ∈ Finset.range Js.length, (n : ℝ) ^ (Js.length - i) * vsq (ψ i) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (vsq_nonneg _))
    linarith
  | @query n b after ih =>
    have hD := qcrb_getD_facts Ko Js hJs
    have h1 : psq (fun π => ∑ i ∈ Finset.range (Js.length + 1),
        (Tree.query b after).repOp Ko (Js.drop i) π *ᵥ ψ i) =
        ∑ j : ULift.{u} (Fin 2), psq (fun π => ∑ i ∈ Finset.range (Js.length + 1),
          after.repOp Ko (Js.drop i) π *ᵥ qcrbInput Ko Js ψ j.down i) := by
      simp only [psq]
      rw [Tree.sum_path_query]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun π _ => ?_))
      rw [Tree.qcrbQuerySumDrop]
    rw [h1]
    calc ∑ j : ULift.{u} (Fin 2), psq (fun π => ∑ i ∈ Finset.range (Js.length + 1),
          after.repOp Ko (Js.drop i) π *ᵥ qcrbInput Ko Js ψ j.down i)
        ≤ ∑ j : ULift.{u} (Fin 2), ∑ i ∈ Finset.range (Js.length + 1),
          (n : ℝ) ^ (Js.length - i) * vsq (qcrbInput Ko Js ψ j.down i) :=
          Finset.sum_le_sum (fun j _ => ih (qcrbInput Ko Js ψ j.down))
      _ = ∑ i ∈ Finset.range (Js.length + 1),
          (n : ℝ) ^ (Js.length - i) * ∑ j : Fin 2, vsq (qcrbInput Ko Js ψ j i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          exact qcrb_sum_ulift
            (fun j => (n : ℝ) ^ (Js.length - i) * vsq (qcrbInput Ko Js ψ j i))
      _ ≤ ∑ i ∈ Finset.range (Js.length + 1), (n : ℝ) ^ (Js.length - i) *
          (vsq (ψ i) + qcrbShift (fun i => vsq (ψ i)) i) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          exact mul_le_mul_of_nonneg_left (qcrb_sum_input_le Ko hK Js hD ψ i)
            (pow_nonneg (Nat.cast_nonneg n) _)
      _ ≤ ∑ i ∈ Finset.range (Js.length + 1), ((n + 1 : ℕ) : ℝ) ^ (Js.length - i) * vsq (ψ i) := by
          push_cast
          exact qcrb_weights_le (n : ℝ) (Nat.cast_nonneg n) Js.length
            (fun i => vsq (ψ i)) (fun i => vsq_nonneg _)
  | @node n B C L _ _ _ _ _ _ I next ih =>
    have h1 : psq (fun π => ∑ i ∈ Finset.range (Js.length + 1),
        (Tree.node I next).repOp Ko (Js.drop i) π *ᵥ ψ i) =
        ∑ l, psq (fun π => ∑ i ∈ Finset.range (Js.length + 1),
          (next l).repOp Ko (Js.drop i) π *ᵥ (I.op l *ᵥ ψ i)) := by
      simp only [psq]
      rw [Tree.sum_path_node]
      refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun π _ => ?_))
      simp only [Tree.repOp_node, Matrix.mulVec_mulVec]
    rw [h1]
    calc ∑ l, psq (fun π => ∑ i ∈ Finset.range (Js.length + 1),
          (next l).repOp Ko (Js.drop i) π *ᵥ (I.op l *ᵥ ψ i))
        ≤ ∑ l, ∑ i ∈ Finset.range (Js.length + 1),
          (n : ℝ) ^ (Js.length - i) * vsq (I.op l *ᵥ ψ i) :=
          Finset.sum_le_sum (fun l _ => ih l (fun i => I.op l *ᵥ ψ i))
      _ = ∑ i ∈ Finset.range (Js.length + 1), (n : ℝ) ^ (Js.length - i) * vsq (ψ i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Finset.mul_sum, qcrb_sum_vsq_mulVec I.op I.complete]

/-- **Norm bound** `‖R_{Js} ψ‖² ≤ q^k ‖ψ‖²` for a list of `k` centred contractions ("bounds the
norm by `q^{k/2}`"). -/
theorem Tree.repOp_bound (Ko : Fin 2 → CMatrix H) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1)
    (Js : List (Fin 2 → CMatrix H)) (hJs : ∀ J ∈ Js, IsCentered Ko J ∧ IsContr J)
    (tree : Tree H O q B) (ψ : B → ℂ) :
    psq (tree.rv Ko Js ψ) ≤ (q : ℝ) ^ Js.length * vsq ψ := by
  have h := Tree.repOp_multi_bound Ko hK Js hJs tree (fun i => if i = 0 then ψ else 0)
  simpa [Tree.rv, Finset.sum_range_succ', qcrb_vsq_zero] using h

/-- **Norm bound for a pair whose first member is not centred**: `‖R_{[J, J']} ψ‖² ≤ q³ ‖ψ‖²`
when `J` is a contraction and `J'` a centred contraction. -/
theorem Tree.repOp_pair_bound (Ko : Fin 2 → CMatrix H) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1)
    (J J' : Fin 2 → CMatrix H) (hJ : IsContr J) (hJ'c : IsCentered Ko J') (hJ' : IsContr J')
    (tree : Tree H O q B) (ψ : B → ℂ) :
    psq (tree.rv Ko [J, J'] ψ) ≤ (q : ℝ) ^ 3 * vsq ψ := by
  have hJ'1 : ∀ J0 ∈ [J'], IsCentered Ko J0 ∧ IsContr J0 := by
    intro J0 hJ0
    rw [List.mem_singleton] at hJ0
    rw [hJ0]
    exact ⟨hJ'c, hJ'⟩
  induction tree with
  | @stop n B _ _ after =>
    have h0 : psq ((Tree.stop after : Tree H O n B).rv Ko [J, J'] ψ) = 0 := by
      simp only [psq, Tree.rv]
      rw [Tree.sum_path_stop]
      simp only [Tree.repOp_stop_cons, Matrix.zero_mulVec, qcrb_vsq_zero, Finset.sum_const_zero]
    rw [h0]
    exact mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 3) (vsq_nonneg ψ)
  | @query n b after ih =>
    have hsplit : psq ((Tree.query b after).rv Ko [J, J'] ψ) =
        ∑ j : ULift.{u} (Fin 2), psq (after.rv Ko [J, J'] (Ko j.down *ᵥ ψ) +
          after.rv Ko [J'] (J j.down *ᵥ ψ)) := by
      simp only [psq]
      rw [Tree.sum_path_query]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun π _ => ?_))
      simp only [Tree.rv, Pi.add_apply, Tree.repOp_query_cons, Matrix.add_mulVec,
        Matrix.mulVec_mulVec]
    rw [hsplit]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hv : 0 ≤ vsq ψ := vsq_nonneg ψ
    have hKsum : ∑ j : ULift.{u} (Fin 2), vsq (Ko j.down *ᵥ ψ) = vsq ψ := by
      rw [qcrb_sum_ulift (fun j => vsq (Ko j *ᵥ ψ))]
      exact qcrb_sum_vsq_mulVec Ko hK ψ
    have hJsum : ∑ j : ULift.{u} (Fin 2), vsq (J j.down *ᵥ ψ) ≤ vsq ψ := by
      rw [qcrb_sum_ulift (fun j => vsq (J j *ᵥ ψ))]
      exact hJ ψ
    -- "If `J` lands at the root, the later position still costs `√q`": weighted triangle
    -- inequality between the two ways the root query can be used.
    have hstep : ∀ j : ULift.{u} (Fin 2),
        ((n : ℝ) + 1) * psq (after.rv Ko [J, J'] (Ko j.down *ᵥ ψ) +
          after.rv Ko [J'] (J j.down *ᵥ ψ)) ≤
          ((n : ℝ) + 2) * (n : ℝ) ^ 3 * vsq (Ko j.down *ᵥ ψ) +
            ((n : ℝ) + 1) * ((n : ℝ) + 2) * (n : ℝ) * vsq (J j.down *ᵥ ψ) := by
      intro j
      have h1 := qcrb_psq_add_weighted ((n : ℝ) + 1) (by linarith)
        (after.rv Ko [J, J'] (Ko j.down *ᵥ ψ)) (after.rv Ko [J'] (J j.down *ᵥ ψ))
      have h2 := ih (Ko j.down *ᵥ ψ)
      have h3 := Tree.repOp_bound Ko hK [J'] hJ'1 after (J j.down *ᵥ ψ)
      simp only [List.length_singleton, pow_one] at h3
      have h4 : ((n : ℝ) + 1 + 1) * psq (after.rv Ko [J, J'] (Ko j.down *ᵥ ψ)) ≤
          ((n : ℝ) + 1 + 1) * ((n : ℝ) ^ 3 * vsq (Ko j.down *ᵥ ψ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : ((n : ℝ) + 1) * ((n : ℝ) + 1 + 1) * psq (after.rv Ko [J'] (J j.down *ᵥ ψ)) ≤
          ((n : ℝ) + 1) * ((n : ℝ) + 1 + 1) * ((n : ℝ) * vsq (J j.down *ᵥ ψ)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith
    have hsum : ((n : ℝ) + 1) * ∑ j : ULift.{u} (Fin 2), psq (after.rv Ko [J, J'] (Ko j.down *ᵥ ψ) +
        after.rv Ko [J'] (J j.down *ᵥ ψ)) ≤
        ((n : ℝ) + 2) * (n : ℝ) ^ 3 * vsq ψ + ((n : ℝ) + 1) * ((n : ℝ) + 2) * (n : ℝ) * vsq ψ := by
      rw [Finset.mul_sum]
      calc ∑ j : ULift.{u} (Fin 2), ((n : ℝ) + 1) * psq (after.rv Ko [J, J'] (Ko j.down *ᵥ ψ) +
            after.rv Ko [J'] (J j.down *ᵥ ψ))
          ≤ ∑ j : ULift.{u} (Fin 2), (((n : ℝ) + 2) * (n : ℝ) ^ 3 * vsq (Ko j.down *ᵥ ψ) +
              ((n : ℝ) + 1) * ((n : ℝ) + 2) * (n : ℝ) * vsq (J j.down *ᵥ ψ)) :=
            Finset.sum_le_sum (fun j _ => hstep j)
        _ = ((n : ℝ) + 2) * (n : ℝ) ^ 3 * ∑ j : ULift.{u} (Fin 2), vsq (Ko j.down *ᵥ ψ) +
              ((n : ℝ) + 1) * ((n : ℝ) + 2) * (n : ℝ) *
                ∑ j : ULift.{u} (Fin 2), vsq (J j.down *ᵥ ψ) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ ((n : ℝ) + 2) * (n : ℝ) ^ 3 * vsq ψ +
              ((n : ℝ) + 1) * ((n : ℝ) + 2) * (n : ℝ) * vsq ψ := by
            rw [hKsum]
            have h6 : (0 : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) * (n : ℝ) := by positivity
            have h7 := mul_le_mul_of_nonneg_left hJsum h6
            linarith
    -- `q (q+1)² ≤ (q+1)³`, in the form `(n+2) n³ + (n+1)(n+2) n ≤ (n+1)⁴`.
    have key : ((n : ℝ) + 2) * (n : ℝ) ^ 3 * vsq ψ +
        ((n : ℝ) + 1) * ((n : ℝ) + 2) * (n : ℝ) * vsq ψ ≤
        ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 3 * vsq ψ) := by
      have h4 : ((n : ℝ) + 2) * (n : ℝ) ^ 3 + ((n : ℝ) + 1) * ((n : ℝ) + 2) * (n : ℝ) ≤
          ((n : ℝ) + 1) ^ 4 := by
        nlinarith [pow_nonneg hn 3, sq_nonneg (n : ℝ)]
      have h5 := mul_le_mul_of_nonneg_right h4 hv
      calc ((n : ℝ) + 2) * (n : ℝ) ^ 3 * vsq ψ +
            ((n : ℝ) + 1) * ((n : ℝ) + 2) * (n : ℝ) * vsq ψ
          = (((n : ℝ) + 2) * (n : ℝ) ^ 3 + ((n : ℝ) + 1) * ((n : ℝ) + 2) * (n : ℝ)) * vsq ψ := by
            ring
        _ ≤ ((n : ℝ) + 1) ^ 4 * vsq ψ := h5
        _ = ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 3 * vsq ψ) := by ring
    push_cast
    exact le_of_mul_le_mul_left (hsum.trans key) (by linarith)
  | @node n B C L _ _ _ _ _ _ I next ih =>
    have h1 : psq ((Tree.node I next).rv Ko [J, J'] ψ) =
        ∑ l, psq ((next l).rv Ko [J, J'] (I.op l *ᵥ ψ)) := by
      simp only [psq]
      rw [Tree.sum_path_node]
      refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun π _ => ?_))
      simp only [Tree.rv, Tree.repOp_node, Matrix.mulVec_mulVec]
    rw [h1]
    calc ∑ l, psq ((next l).rv Ko [J, J'] (I.op l *ᵥ ψ))
        ≤ ∑ l, (n : ℝ) ^ 3 * vsq (I.op l *ᵥ ψ) := Finset.sum_le_sum (fun l _ => ih l _)
      _ = (n : ℝ) ^ 3 * vsq ψ := by
          rw [← Finset.mul_sum, qcrb_sum_vsq_mulVec I.op I.complete]

end
end ICO.BudgetQueryTree
