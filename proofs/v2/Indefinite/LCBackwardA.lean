import Indefinite.LCInsertions
import Indefinite.LCResponse
import Mathlib.Topology.Instances.Matrix

/-!
# Lower core: product rule and generic C13 cancellation (`LCBackwardA`)

First, self-contained part of `LCBackward`, split at the boundary between the generic
purified-model calculus (arbitrary `In`, `Out`, `R`) and the `Ref k` / `Family` /
`BackwardData` layer in `LCBackward`.  Consumers import `Indefinite.LCBackward` only, which
re-exports this file.

**Paper.**  Section 3 (`lower.tex`, `sec:causal`): "In a circuit the same derivative is a sum
over calls"; expanding the derivative over calls `i` to the returning box and cancelling
backwards makes each `(t, i)` circuit term vanish (`i < t` by centering at `t`, `i > t` by
centering of `∂T_i`, `i = t` impossible).  Appendix B (`force.tex`, `app:variation`): varying a
gate fixed across all calls produces a sum of single-slot insertions `∂S_j`.  Appendix D
(`weights.tex`, `app:derivlow`): prefix derivatives `∂_H v(t)` and
`‖∂_H v(t)‖² = ∑_{i < t} ‖(∂_H S_i) v(i)‖²` for centered derivative insertions.

**Plan.**  Tier C outline Part 5.2 (row `LCBackward`: `hasDerivAt_final`), R12
(`[L24]` `slotDeriv_gram` stays in `LAppDerivLow`), Part 5.3 (`LCWeights`), Part 5.7
(`LAppDerivLow`).  Source: lower-bound outline 2.B (H7 product rule, C13 cancellation),
FL-26 and §5.3 entry `LCBackward`; lower-bound appendix outline `LAppDeriv` (`deriv_eq_sum_slots`)
and `[L24]`(4).

## Contents

* Zero slot operators and zero insertions: `slotOp_eq_zero_of_false`, `slotOp_eq_zero_of_true`,
  `runHist_insAt_zero`, `runWith_insAt_zero`.
* First-order variations of the purified run: `derivHist` (prefix form, for `LAppDerivLow`),
  `derivFinal` (LApp `deriv_eq_sum_slots`), with `derivHist_zero`, `derivHist_succ`,
  `derivHist_succ_of_le`, `derivHist_of_le`, `derivFinal_eq_postOp_mulVec`,
  `derivHist_blankFrom`, `derivFinal_eq_sum_pattern`.
* Orthogonality of centered derivative insertions (LApp `[L24]`(4)): `derivHist_normSq` and
  `derivFinal_normSq`.
* Continuity: `continuous_slotOp`, `continuous_runHist_insAt`, `continuous_runWith_insAt`,
  `continuous_derivHist`, `continuous_derivFinal`, `continuous_outRefOp`, `continuous_lift`.
* **H7, product rule**: `hasDerivAt_slotOp`, `hasDerivAt_history`, `hasDerivAt_final`,
  `hasDerivAt_final_flow`.
* Generic `outRefOp`/`lift` bridges: `outRefOp_one_kron`, `outRefOp_kron_one_mul_lift`,
  `suppLT_zero_kron_one`, `hasDerivAt_outRefOp`.
* **Generic C13 cancellation**: `circuit_term_zero_single` (one `(t, i)` pair) and
  `circuit_term_zero_gen` (summed over `t` and `i`).

## Proof route

* `runHist_insAt_zero`: `Nat.le_induction` on `t ≥ j + 1`; base via `runHist_succ`,
  `insOps_of_eq_some (insAt_self …)`, `Matrix.zero_mulVec`, `Matrix.mulVec_zero`; step via
  `runHist_succ` / `runHist_succ_of_le`.
* `derivHist_succ`: split `{j | (j : ℕ) < t + 1}` into `insert ⟨t, ht⟩` and `{j | j < t}`;
  for `j = ⟨t, ht⟩` use `runHist_succ`, `insOps_of_eq_some (insAt_self …)` and `runHist_congr`
  against `runHist_none`; for `j < t` use `insOps_of_eq_none (insAt_of_ne …)`; pull `midOp t`
  and `S_t` out by `Matrix.mulVec_sum`, `Matrix.mulVec_add`.
* `derivHist_normSq`: induction on `t` with `derivHist_succ`,
  `LCHistoryAAux.sum_normSq_mulVec_of_isometry` (`midOp_isometry`),
  `LCPurifiedAux.star_dotProduct_self`, `hc` (cross terms vanish), `slotOp_adj_mul` and
  `derivHist_blankFrom`.
* `continuous_slotOp`, `continuous_runHist_insAt`: `continuous_pi_iff` and `slotOp_apply`, then
  induction on `t` with `Continuous.matrix_mulVec`.
* `hasDerivAt_history`: induction on `k` generalizing `ω` using `history_succ`, `derivHist_succ`,
  `LCBackwardAAux.hasDerivAt_mulVec_apply` (for `midOp k`), and `HasDerivAt.fun_sum` /
  `HasDerivAt.fun_mul` (`hasDerivAt_slotOp` and `ih`).
* `outRefOp_one_kron`, `outRefOp_kron_one_mul_lift`, `suppLT_zero_kron_one`: entrywise via
  `outRefOp_apply`, `lift_apply`, `Matrix.kroneckerMap_apply`, `Matrix.one_apply`,
  `Matrix.mul_apply`, `Fintype.sum_prod_type`, `Finset.sum_ite_eq`, `cutEnv_zero`.
* `circuit_term_zero_single`: `lt_trichotomy (i : ℕ) (t : ℕ)`: `i < t` by `test_last` with
  `Z * X` (`SuppLT.mul`, `CenteredTest.mul_left`); `i = t` by splitting on `P.pattern t = b`
  (`hXo` vs `hdo` + `runWith_insAt_zero`); `t < i` by `insertion_last` (`SuppLT.mono`, `hdc` or
  `hdo` + `centeredIns_zero`).
* `circuit_term_zero_gen`: expand `lift P (∑ t, coeff t)` (`LCBackwardAAux.lift_sum`, `lift_mul`,
  `Finset.sum_mul`) and `derivFinal` (`Matrix.mulVec_sum`, `dotProduct_sum`), rewrite with
  `Matrix.mulVec_mulVec`, `← lift_mul`, and apply `circuit_term_zero_single`.

Private helpers go in the namespace `Indefinite.LC.LCBackwardAAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix QIT

namespace Indefinite.LC

noncomputable section

namespace LCBackwardAAux

/-- Entrywise derivative of `A *ᵥ p t` for a constant (possibly rectangular) matrix `A`. -/
theorem hasDerivAt_mulVec_apply {m n : Type*} [Fintype n] {p : ℝ → n → ℂ} {p' : n → ℂ} {z : ℝ}
    (hp : ∀ j, HasDerivAt (fun t => p t j) (p' j) z) (A : Matrix m n ℂ) (i : m) :
    HasDerivAt (fun t => (A *ᵥ p t) i) ((A *ᵥ p') i) z := by
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ => (hp j).const_mul (A i j)

theorem lift_sum {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    {ι : Type*} (s : Finset ι) (X : ι → CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    lift P (∑ i ∈ s, X i) = ∑ i ∈ s, lift P (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lift]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lift_add, ih]

end LCBackwardAAux

section ProductRule

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]

/-! ### Zero slot operators and zero insertions -/

omit [Fintype R] [Fintype LA] [Fintype LB] in
/-- At an `A`-slot, the slot operator vanishes when the `A`-box is `0`. -/
theorem slotOp_eq_zero_of_false (VB : Matrix (Fin D × LB) (Fin D) ℂ) {j : Fin P.L}
    (hj : P.pattern j = false) :
    slotOp P R (0 : Matrix (Fin D × LA) (Fin D) ℂ) VB j = 0 := by
  ext ω' ω
  simp only [slotOp_apply, Matrix.zero_apply]
  split_ifs
  · cases h : ω'.2.2 j with
    | none => rfl
    | some l => cases l <;> simp [TC.Protocol.slotKraus, hj, TC.krausOf]
  · rfl

omit [Fintype R] [Fintype LA] [Fintype LB] in
/-- At a `B`-slot, the slot operator vanishes when the `B`-box is `0`. -/
theorem slotOp_eq_zero_of_true (VA : Matrix (Fin D × LA) (Fin D) ℂ) {j : Fin P.L}
    (hj : P.pattern j = true) :
    slotOp P R VA (0 : Matrix (Fin D × LB) (Fin D) ℂ) j = 0 := by
  ext ω' ω
  simp only [slotOp_apply, Matrix.zero_apply]
  split_ifs
  · cases h : ω'.2.2 j with
    | none => rfl
    | some l => cases l <;> simp [TC.Protocol.slotKraus, hj, TC.krausOf]
  · rfl

/-- Inserting `0` at slot `j` makes the history vanish at every time `t > j`. -/
theorem runHist_insAt_zero (VA : Matrix (Fin D × LA) (Fin D) ℂ)
    (VB : Matrix (Fin D × LB) (Fin D) ℂ) (ψ : In × R → ℂ) (j : Fin P.L) {t : ℕ}
    (ht : (j : ℕ) < t) :
    runHist P VA VB (insAt P j 0) ψ t = 0 := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [runHist_succ P VA VB _ ψ j.isLt]
    have hself : insAt P j (0 : CMatrix (Omega P R LA LB)) ⟨(j : ℕ), j.isLt⟩ = some 0 :=
      insAt_self P j 0
    rw [insOps_of_eq_some P VA VB hself, Matrix.zero_mulVec, Matrix.mulVec_zero]
  | succ t ht ih =>
    by_cases htl : t < P.L
    · rw [runHist_succ P VA VB _ ψ htl, ih, Matrix.mulVec_zero, Matrix.mulVec_zero]
    · rw [runHist_succ_of_le P VA VB _ ψ (not_lt.mp htl), ih]

/-- Inserting `0` at any slot makes the output vanish. -/
theorem runWith_insAt_zero (VA : Matrix (Fin D × LA) (Fin D) ℂ)
    (VB : Matrix (Fin D × LB) (Fin D) ℂ) (ψ : In × R → ℂ) (j : Fin P.L) :
    runWith P VA VB (insAt P j 0) ψ = 0 := by
  rw [runWith_def, runHist_insAt_zero P VA VB ψ j j.isLt, Matrix.mulVec_zero]

/-! ### First-order variations of `history` and `final` -/

/-- The first-order variation `∂v(t)` of the purified history when the boxes `(VA, VB)` vary with
derivatives `(dVA, dVB)` (LC H7, prefix form, used by `LAppDerivLow`): the sum over the slots
`j < t` of the run with `S_j` replaced by `∂S_j = slotOp P R dVA dVB j`. -/
def derivHist (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    (dVA : Matrix (Fin D × LA) (Fin D) ℂ) (dVB : Matrix (Fin D × LB) (Fin D) ℂ)
    (ψ : In × R → ℂ) (t : ℕ) : Omega P R LA LB → ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < t),
    runHist P VA VB (insAt P j (slotOp P R dVA dVB j)) ψ t

/-- The first-order variation `∂v` of the purified output when the boxes `(VA, VB)` vary with
derivatives `(dVA, dVB)` (LC H7; LApp `deriv_eq_sum_slots`): the sum over all slots `j` of the
run with `S_j` replaced by `∂S_j = slotOp P R dVA dVB j`. -/
def derivFinal (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    (dVA : Matrix (Fin D × LA) (Fin D) ℂ) (dVB : Matrix (Fin D × LB) (Fin D) ℂ)
    (ψ : In × R → ℂ) : OmegaOut P R LA LB → ℂ :=
  ∑ j : Fin P.L, runWith P VA VB (insAt P j (slotOp P R dVA dVB j)) ψ

section DerivLemmas

variable (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
  (dVA : Matrix (Fin D × LA) (Fin D) ℂ) (dVB : Matrix (Fin D × LB) (Fin D) ℂ)

@[simp] theorem derivHist_zero (ψ : In × R → ℂ) : derivHist P VA VB dVA dVB ψ 0 = 0 := by
  simp [derivHist]

/-- **Recurrence for `derivHist`** (the increment form of `LCHistory.prefix_le`/`prefix_ineq`):
at slot `t < P.L`, `∂v(t + 1) = mid_t (S_t ∂v(t) + ∂S_t v(t))`. -/
theorem derivHist_succ (ψ : In × R → ℂ) {t : ℕ} (ht : t < P.L) :
    derivHist P VA VB dVA dVB ψ (t + 1) =
      midOp P R LA LB ⟨t, ht⟩ *ᵥ
        (slotOp P R VA VB ⟨t, ht⟩ *ᵥ derivHist P VA VB dVA dVB ψ t +
          slotOp P R dVA dVB ⟨t, ht⟩ *ᵥ history P VA VB ψ t) := by
  have hset : Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < t + 1) =
      insert ⟨t, ht⟩ (Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < t)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨t, ht⟩ : Fin P.L) ∉ Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < t) := by
    simp
  have hterm_eq :
      runHist P VA VB (insAt P ⟨t, ht⟩ (slotOp P R dVA dVB ⟨t, ht⟩)) ψ (t + 1) =
        midOp P R LA LB ⟨t, ht⟩ *ᵥ (slotOp P R dVA dVB ⟨t, ht⟩ *ᵥ history P VA VB ψ t) := by
    rw [runHist_succ P VA VB _ ψ ht, insOps_of_eq_some P VA VB (insAt_self P _ _)]
    congr 2
    rw [← runHist_none P VA VB ψ t]
    exact runHist_congr P VA VB ψ fun j hj =>
      insAt_of_ne P (fun heq => Nat.ne_of_lt hj (congrArg Fin.val heq)) _
  have hterm_lt : ∀ j ∈ Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < t),
      runHist P VA VB (insAt P j (slotOp P R dVA dVB j)) ψ (t + 1) =
        midOp P R LA LB ⟨t, ht⟩ *ᵥ
          (slotOp P R VA VB ⟨t, ht⟩ *ᵥ
            runHist P VA VB (insAt P j (slotOp P R dVA dVB j)) ψ t) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [runHist_succ P VA VB _ ψ ht,
      insOps_of_eq_none P VA VB
        (insAt_of_ne P (fun heq => Nat.ne_of_gt hj (congrArg Fin.val heq)) _)]
  rw [derivHist, hset, Finset.sum_insert hnotmem, hterm_eq, Finset.sum_congr rfl hterm_lt,
    ← Matrix.mulVec_sum, ← Matrix.mulVec_sum, add_comm, ← Matrix.mulVec_add]
  rfl

theorem derivHist_succ_of_le (ψ : In × R → ℂ) {t : ℕ} (ht : P.L ≤ t) :
    derivHist P VA VB dVA dVB ψ (t + 1) = derivHist P VA VB dVA dVB ψ t := by
  have h1 : Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < t + 1) = Finset.univ :=
    Finset.filter_eq_self.2 fun j _ => lt_of_lt_of_le j.isLt (Nat.le_succ_of_le ht)
  have h2 : Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < t) = Finset.univ :=
    Finset.filter_eq_self.2 fun j _ => lt_of_lt_of_le j.isLt ht
  simp only [derivHist, h1, h2]
  exact Finset.sum_congr rfl fun j _ => runHist_succ_of_le P VA VB _ ψ ht

theorem derivHist_of_le (ψ : In × R → ℂ) {t : ℕ} (ht : P.L ≤ t) :
    derivHist P VA VB dVA dVB ψ t = derivHist P VA VB dVA dVB ψ P.L := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => rw [derivHist_succ_of_le P VA VB dVA dVB ψ ht, ih]

/-- `derivFinal` is `post` applied to `derivHist` at time `P.L`. -/
theorem derivFinal_eq_postOp_mulVec (ψ : In × R → ℂ) :
    derivFinal P VA VB dVA dVB ψ = postOp P R LA LB *ᵥ derivHist P VA VB dVA dVB ψ P.L := by
  have h : Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < P.L) = Finset.univ :=
    Finset.filter_eq_self.2 fun j _ => j.isLt
  rw [derivHist, h, Matrix.mulVec_sum]
  rfl

/-- The registers `j ≥ t` of the prefix derivative `∂v(t)` are blank. -/
theorem derivHist_blankFrom (ψ : In × R → ℂ) (t : ℕ) :
    BlankFrom P t (derivHist P VA VB dVA dVB ψ t) :=
  BlankFrom.sum _ fun j _ =>
    runHist_blankFrom P VA VB (insLocal_insAt P (keepsBlank_slotOp P dVA dVB j)) ψ t

/-- When only box `b` varies (so `∂S_j = 0` at every slot `j` of the other box), `derivFinal`
sums only over the slots calling box `b`. -/
theorem derivFinal_eq_sum_pattern {b : Bool}
    (h : ∀ j : Fin P.L, P.pattern j ≠ b → slotOp P R dVA dVB j = 0) (ψ : In × R → ℂ) :
    derivFinal P VA VB dVA dVB ψ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin P.L => P.pattern j = b),
        runWith P VA VB (insAt P j (slotOp P R dVA dVB j)) ψ := by
  rw [derivFinal, ← Finset.sum_subset (Finset.filter_subset (fun j : Fin P.L => P.pattern j = b) _)]
  intro j _ hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rw [h j hj, runWith_insAt_zero]

/-! ### Squared norm of centered derivatives (LApp `[L24]`(4)) -/

/-- **Orthogonality of centered derivative insertions on prefixes** (LApp `[L24]`(4)): for
isometric boxes whose slot derivatives are centered at every slot,
`‖∂v(t)‖² = ∑_{j < t} ‖∂S_j v(j)‖²`. -/
theorem derivHist_normSq (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (hc : ∀ j : Fin P.L, CenteredIns P VA VB j (slotOp P R dVA dVB j))
    (ψ : In × R → ℂ) (t : ℕ) :
    ∑ ω, ‖derivHist P VA VB dVA dVB ψ t ω‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < t),
        ∑ ω, ‖(slotOp P R dVA dVB j *ᵥ history P VA VB ψ (j : ℕ)) ω‖ ^ 2 := by
  induction t with
  | zero => simp [derivHist_zero]
  | succ t ih =>
    by_cases ht : t < P.L
    · rw [derivHist_succ P VA VB dVA dVB ψ ht,
        LCHistoryAAux.sum_normSq_mulVec_of_isometry (midOp P R LA LB ⟨t, ht⟩)
          (midOp_isometry P ⟨t, ht⟩)]
      set dv := derivHist P VA VB dVA dVB ψ t
      set a := slotOp P R VA VB ⟨t, ht⟩ *ᵥ dv
      set b := slotOp P R dVA dVB ⟨t, ht⟩ *ᵥ history P VA VB ψ t
      have hcross : star a ⬝ᵥ b = 0 := by
        show star (slotOp P R VA VB ⟨t, ht⟩ *ᵥ dv) ⬝ᵥ
          (slotOp P R dVA dVB ⟨t, ht⟩ *ᵥ history P VA VB ψ t) = 0
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          hc ⟨t, ht⟩, Matrix.zero_mulVec, dotProduct_zero]
      have hcross' : star b ⬝ᵥ a = 0 := by
        have hst : star (star a ⬝ᵥ b) = star b ⬝ᵥ a := by
          simp [dotProduct, star_sum, star_mul, mul_comm]
        rw [← hst, hcross, star_zero]
      have ha_self : star a ⬝ᵥ a = star dv ⬝ᵥ dv := by
        show star (slotOp P R VA VB ⟨t, ht⟩ *ᵥ dv) ⬝ᵥ (slotOp P R VA VB ⟨t, ht⟩ *ᵥ dv) =
          star dv ⬝ᵥ dv
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          slotOp_adj_mul P VA VB hA hB ⟨t, ht⟩,
          derivHist_blankFrom P VA VB dVA dVB ψ t ⟨t, ht⟩ le_rfl]
      have hpyth_c : ((∑ ω, ‖(a + b) ω‖ ^ 2 : ℝ) : ℂ) =
          ((∑ ω, ‖dv ω‖ ^ 2 + ∑ ω, ‖b ω‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_add, ← LCPurifiedAux.star_dotProduct_self,
          ← LCPurifiedAux.star_dotProduct_self, ← LCPurifiedAux.star_dotProduct_self,
          star_add, add_dotProduct, dotProduct_add, dotProduct_add,
          hcross, hcross', ha_self, add_zero, zero_add]
      have hpyth : ∑ ω, ‖(a + b) ω‖ ^ 2 = ∑ ω, ‖dv ω‖ ^ 2 + ∑ ω, ‖b ω‖ ^ 2 :=
        Complex.ofReal_injective hpyth_c
      have hset : Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < t + 1) =
          insert ⟨t, ht⟩ (Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < t)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨t, ht⟩ : Fin P.L) ∉ Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < t) := by
        simp
      rw [hpyth, ih, hset, Finset.sum_insert hnotmem, add_comm]
    · have hge : P.L ≤ t := not_lt.mp ht
      rw [derivHist_succ_of_le P VA VB dVA dVB ψ hge, ih]
      have hfilt : Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < t + 1) =
          Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < t) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ => lt_of_lt_of_le j.isLt hge, fun h => Nat.lt_succ_of_lt h⟩
      rw [hfilt]

/-- **Orthogonality of centered derivative insertions on the output** (LApp `[L24]`(4)):
`‖∂v‖² = ∑_j ‖∂S_j v(j)‖²`. -/
theorem derivFinal_normSq (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (hc : ∀ j : Fin P.L, CenteredIns P VA VB j (slotOp P R dVA dVB j))
    (ψ : In × R → ℂ) :
    ∑ ω, ‖derivFinal P VA VB dVA dVB ψ ω‖ ^ 2 =
      ∑ j : Fin P.L, ∑ ω, ‖(slotOp P R dVA dVB j *ᵥ history P VA VB ψ (j : ℕ)) ω‖ ^ 2 := by
  rw [derivFinal_eq_postOp_mulVec,
    LCHistoryAAux.sum_normSq_mulVec_of_isometry (postOp P R LA LB) (postOp_isometry P),
    derivHist_normSq P VA VB dVA dVB hA hB hc ψ P.L]
  have h : Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < P.L) = Finset.univ :=
    Finset.filter_eq_self.2 fun j _ => j.isLt
  rw [h]

end DerivLemmas

/-! ### Continuity in parameters -/

section Continuity

variable {Θ : Type*} [TopologicalSpace Θ]

omit [Fintype R] [Fintype LA] [Fintype LB] in
/-- The slot operator depends continuously on the pair of boxes. -/
theorem continuous_slotOp {VA : Θ → Matrix (Fin D × LA) (Fin D) ℂ}
    {VB : Θ → Matrix (Fin D × LB) (Fin D) ℂ} (hVA : Continuous VA) (hVB : Continuous VB)
    (j : Fin P.L) : Continuous fun θ => slotOp P R (VA θ) (VB θ) j := by
  refine continuous_matrix fun ω' ω => ?_
  simp only [slotOp_apply]
  split_ifs
  · cases ω'.2.2 j with
    | none => exact continuous_const
    | some l =>
      cases hpat : P.pattern j <;> cases l
      · simpa [TC.Protocol.slotKraus, hpat, TC.krausOf] using hVA.matrix_elem (ω'.1.1, _) ω.1.1
      · simpa [TC.Protocol.slotKraus, hpat] using continuous_const
      · simpa [TC.Protocol.slotKraus, hpat] using continuous_const
      · simpa [TC.Protocol.slotKraus, hpat, TC.krausOf] using hVB.matrix_elem (ω'.1.1, _) ω.1.1
  · exact continuous_const

/-- A history with a single continuous insertion depends continuously on the parameter. -/
theorem continuous_runHist_insAt {VA : Θ → Matrix (Fin D × LA) (Fin D) ℂ}
    {VB : Θ → Matrix (Fin D × LB) (Fin D) ℂ} {E : Θ → CMatrix (Omega P R LA LB)}
    (hVA : Continuous VA) (hVB : Continuous VB) (hE : Continuous E)
    (j : Fin P.L) (ψ : In × R → ℂ) (t : ℕ) :
    Continuous fun θ => runHist P (VA θ) (VB θ) (insAt P j (E θ)) ψ t := by
  induction t with
  | zero =>
    simp_rw [runHist_zero]
    exact continuous_const
  | succ t ih =>
    by_cases ht : t < P.L
    · simp_rw [runHist_succ P _ _ _ ψ ht]
      have hins : Continuous fun θ => insOps P (VA θ) (VB θ) (insAt P j (E θ)) ⟨t, ht⟩ := by
        by_cases htj : (⟨t, ht⟩ : Fin P.L) = j
        · subst htj
          simpa only [insOps_of_eq_some P _ _ (insAt_self P _ _)] using hE
        · simpa only [insOps_of_eq_none P _ _ (insAt_of_ne P htj _)] using
            continuous_slotOp P hVA hVB ⟨t, ht⟩
      exact continuous_const.matrix_mulVec (hins.matrix_mulVec ih)
    · simp_rw [runHist_succ_of_le P _ _ _ ψ (not_lt.mp ht)]
      exact ih

/-- The output of a run with a single continuous insertion depends continuously on the
parameter. -/
theorem continuous_runWith_insAt {VA : Θ → Matrix (Fin D × LA) (Fin D) ℂ}
    {VB : Θ → Matrix (Fin D × LB) (Fin D) ℂ} {E : Θ → CMatrix (Omega P R LA LB)}
    (hVA : Continuous VA) (hVB : Continuous VB) (hE : Continuous E)
    (j : Fin P.L) (ψ : In × R → ℂ) :
    Continuous fun θ => runWith P (VA θ) (VB θ) (insAt P j (E θ)) ψ :=
  continuous_const.matrix_mulVec (continuous_runHist_insAt P hVA hVB hE j ψ P.L)

/-- The prefix derivative `derivHist` depends continuously on the parameter. -/
theorem continuous_derivHist {VA dVA : Θ → Matrix (Fin D × LA) (Fin D) ℂ}
    {VB dVB : Θ → Matrix (Fin D × LB) (Fin D) ℂ}
    (hVA : Continuous VA) (hVB : Continuous VB) (hdVA : Continuous dVA) (hdVB : Continuous dVB)
    (ψ : In × R → ℂ) (t : ℕ) :
    Continuous fun θ => derivHist P (VA θ) (VB θ) (dVA θ) (dVB θ) ψ t :=
  continuous_finsetSum _ fun j _ =>
    continuous_runHist_insAt P hVA hVB (continuous_slotOp P hdVA hdVB j) j ψ t

/-- The output derivative `derivFinal` depends continuously on the parameter (for
`ResponseSetting.continuous_dv`). -/
theorem continuous_derivFinal {VA dVA : Θ → Matrix (Fin D × LA) (Fin D) ℂ}
    {VB dVB : Θ → Matrix (Fin D × LB) (Fin D) ℂ}
    (hVA : Continuous VA) (hVB : Continuous VB) (hdVA : Continuous dVA) (hdVB : Continuous dVB)
    (ψ : In × R → ℂ) :
    Continuous fun θ => derivFinal P (VA θ) (VB θ) (dVA θ) (dVB θ) ψ :=
  continuous_finsetSum _ fun j _ =>
    continuous_runWith_insAt P hVA hVB (continuous_slotOp P hdVA hdVB j) j ψ

end Continuity

/-! ### (H7) Product rule for `slotOp`, `history` and `final` -/

section HasDerivAt

omit [Fintype R] [Fintype LA] [Fintype LB] in
/-- **Product rule at one slot**: if the box isometries `(VA t, VB t)` have derivatives
`(dVA, dVB)` at `z`, then `t ↦ slotOp P R (VA t) (VB t) j` has derivative
`slotOp P R dVA dVB j` at `z`, entrywise. -/
theorem hasDerivAt_slotOp {VA : ℝ → Matrix (Fin D × LA) (Fin D) ℂ}
    {VB : ℝ → Matrix (Fin D × LB) (Fin D) ℂ}
    {dVA : Matrix (Fin D × LA) (Fin D) ℂ} {dVB : Matrix (Fin D × LB) (Fin D) ℂ} {z : ℝ}
    (hVA : ∀ p y, HasDerivAt (fun t => VA t p y) (dVA p y) z)
    (hVB : ∀ p y, HasDerivAt (fun t => VB t p y) (dVB p y) z)
    (j : Fin P.L) (ω' ω : Omega P R LA LB) :
    HasDerivAt (fun t => slotOp P R (VA t) (VB t) j ω' ω) (slotOp P R dVA dVB j ω' ω) z := by
  simp only [slotOp_apply]
  split_ifs
  · cases ω'.2.2 j with
    | none => exact hasDerivAt_const z 0
    | some l =>
      cases hpat : P.pattern j <;> cases l
      · simpa [TC.Protocol.slotKraus, hpat, TC.krausOf] using hVA (ω'.1.1, _) ω.1.1
      · simpa [TC.Protocol.slotKraus, hpat] using hasDerivAt_const z (0 : ℂ)
      · simpa [TC.Protocol.slotKraus, hpat] using hasDerivAt_const z (0 : ℂ)
      · simpa [TC.Protocol.slotKraus, hpat, TC.krausOf] using hVB (ω'.1.1, _) ω.1.1
  · exact hasDerivAt_const z 0

/-- **H7, product rule for the purified history** (prefix form, used by `LAppDerivLow`):
`d/dt history(VA t, VB t, ψ, k) |_{t=z} = derivHist(VA z, VB z, dVA, dVB, ψ, k)`, entrywise. -/
theorem hasDerivAt_history {VA : ℝ → Matrix (Fin D × LA) (Fin D) ℂ}
    {VB : ℝ → Matrix (Fin D × LB) (Fin D) ℂ}
    {dVA : Matrix (Fin D × LA) (Fin D) ℂ} {dVB : Matrix (Fin D × LB) (Fin D) ℂ} {z : ℝ}
    (hVA : ∀ p y, HasDerivAt (fun t => VA t p y) (dVA p y) z)
    (hVB : ∀ p y, HasDerivAt (fun t => VB t p y) (dVB p y) z)
    (ψ : In × R → ℂ) (k : ℕ) (ω : Omega P R LA LB) :
    HasDerivAt (fun t => history P (VA t) (VB t) ψ k ω)
      (derivHist P (VA z) (VB z) dVA dVB ψ k ω) z := by
  induction k generalizing ω with
  | zero =>
    simpa only [history_zero, derivHist_zero, Pi.zero_apply] using
      hasDerivAt_const z (initVec P LA LB ψ ω)
  | succ k ih =>
    by_cases hk : k < P.L
    · simp_rw [history_succ P _ _ ψ hk, derivHist_succ P _ _ _ _ ψ hk]
      refine LCBackwardAAux.hasDerivAt_mulVec_apply ?_ (midOp P R LA LB ⟨k, hk⟩) ω
      intro ω'
      simp only [Matrix.mulVec, dotProduct]
      have hterm : ∀ ω'',
          HasDerivAt (fun t => slotOp P R (VA t) (VB t) ⟨k, hk⟩ ω' ω'' *
              history P (VA t) (VB t) ψ k ω'')
            (slotOp P R (VA z) (VB z) ⟨k, hk⟩ ω' ω'' *
                derivHist P (VA z) (VB z) dVA dVB ψ k ω'' +
              slotOp P R dVA dVB ⟨k, hk⟩ ω' ω'' *
                history P (VA z) (VB z) ψ k ω'') z := by
        intro ω''
        have h := (hasDerivAt_slotOp P hVA hVB ⟨k, hk⟩ ω' ω'').fun_mul (ih ω'')
        rwa [add_comm] at h
      have hs := HasDerivAt.fun_sum (u := Finset.univ) fun ω'' _ => hterm ω''
      rwa [Finset.sum_add_distrib] at hs
    · simp_rw [history_succ_of_le P _ _ ψ (not_lt.mp hk),
        derivHist_succ_of_le P _ _ _ _ ψ (not_lt.mp hk)]
      exact ih ω

/-- **H7, product rule for the purified output** (`LCBackward`, LApp `deriv_eq_sum_slots`):
`d/dt final(VA t, VB t, ψ) |_{t=z} = ∑_j runWith (insAt j (∂S_j)) ψ`, entrywise. -/
theorem hasDerivAt_final {VA : ℝ → Matrix (Fin D × LA) (Fin D) ℂ}
    {VB : ℝ → Matrix (Fin D × LB) (Fin D) ℂ}
    {dVA : Matrix (Fin D × LA) (Fin D) ℂ} {dVB : Matrix (Fin D × LB) (Fin D) ℂ} {z : ℝ}
    (hVA : ∀ p y, HasDerivAt (fun t => VA t p y) (dVA p y) z)
    (hVB : ∀ p y, HasDerivAt (fun t => VB t p y) (dVB p y) z)
    (ψ : In × R → ℂ) (ω : OmegaOut P R LA LB) :
    HasDerivAt (fun t => final P (VA t) (VB t) ψ ω)
      (derivFinal P (VA z) (VB z) dVA dVB ψ ω) z := by
  have h := LCBackwardAAux.hasDerivAt_mulVec_apply
    (hasDerivAt_history P hVA hVB ψ P.L) (postOp P R LA LB) ω
  simpa only [final_def, ← derivFinal_eq_postOp_mulVec] using h

/-- H7 along a flow `φ` with `φ 0 = id` (at `z = 0`, for `ResponseSetting.hasDerivAt_v`). -/
theorem hasDerivAt_final_flow {Θ : Type*} {φ : ℝ → Θ → Θ} (hφ0 : φ 0 = id)
    {VA : Θ → Matrix (Fin D × LA) (Fin D) ℂ} {VB : Θ → Matrix (Fin D × LB) (Fin D) ℂ}
    {dVA : Θ → Matrix (Fin D × LA) (Fin D) ℂ} {dVB : Θ → Matrix (Fin D × LB) (Fin D) ℂ}
    {θ : Θ}
    (hVA : ∀ p y, HasDerivAt (fun t => VA (φ t θ) p y) (dVA θ p y) 0)
    (hVB : ∀ p y, HasDerivAt (fun t => VB (φ t θ) p y) (dVB θ p y) 0)
    (ψ : In × R → ℂ) (ω : OmegaOut P R LA LB) :
    HasDerivAt (fun t => final P (VA (φ t θ)) (VB (φ t θ)) ψ ω)
      (derivFinal P (VA θ) (VB θ) (dVA θ) (dVB θ) ψ ω) 0 := by
  have h := hasDerivAt_final P hVA hVB ψ ω
  rwa [congrFun hφ0 θ] at h

end HasDerivAt

/-! ### Generic bridges between `outRefOp` and `lift` -/

section OutRefLift

omit [Fintype R] [Fintype LA] [Fintype LB] in
/-- An operator on the reference only (`1_Out ⊗ Q`) lifts identically via `outRefOp` and via
`lift` (`Q ⊗ 1_Env`). -/
theorem outRefOp_one_kron (Q : CMatrix R) :
    outRefOp P LA LB ((1 : CMatrix Out) ⊗ₖ Q) =
      lift P (Q ⊗ₖ (1 : CMatrix (TC.Env P.L (LA ⊕ LB)))) := by
  ext ω ω'
  rw [outRefOp_apply, lift_apply]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : ω.1.1 = ω'.1.1 <;> by_cases h2 : ω.1.2 = ω'.1.2 <;>
    by_cases h3 : ω.2.2 = ω'.2.2 <;> simp [h1, h2, h3]

/-- Operators on the output only (`T ⊗ 1_R`) commute with all lifted tests on `R × Env`. -/
theorem outRefOp_kron_one_mul_lift (T : CMatrix Out) (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    outRefOp P LA LB (T ⊗ₖ (1 : CMatrix R)) * lift P X =
      lift P X * outRefOp P LA LB (T ⊗ₖ (1 : CMatrix R)) := by
  have hT : outRefOp P LA LB (T ⊗ₖ (1 : CMatrix R)) =
      (T ⊗ₖ (1 : CMatrix P.Junk)) ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB))) := by
    ext ω ω'
    rw [outRefOp_apply]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff]
    by_cases h1 : ω.1.2 = ω'.1.2 <;> by_cases h2 : ω.2.1 = ω'.2.1 <;>
      by_cases h3 : ω.2.2 = ω'.2.2 <;> simp [h1, h2, h3]
  rw [hT, lift, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

omit [Fintype R] [DecidableEq R] [Fintype LA] [Fintype LB] in
/-- An operator acting on the reference only (`Q ⊗ 1_Env`) is supported before slot `0`. -/
theorem suppLT_zero_kron_one (Q : CMatrix R) :
    SuppLT 0 (Q ⊗ₖ (1 : CMatrix (TC.Env P.L (LA ⊕ LB)))) := by
  intro r r' κ κ'
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Nat.zero_le, true_implies, cutEnv_zero]
  by_cases h : κ = κ'
  · subst h; simp
  · have hne : ¬ ∀ j : Fin P.L, κ j = κ' j := fun hall => h (funext hall)
    simp [h, hne]

omit [Fintype R] [DecidableEq R] [Fintype LA] [Fintype LB] in
/-- Entrywise derivative of `outRefOp` along a curve of operators on output ⊗ reference. -/
theorem hasDerivAt_outRefOp {O : ℝ → CMatrix (Out × R)} {dO : CMatrix (Out × R)} {z : ℝ}
    (hO : ∀ p q, HasDerivAt (fun t => O t p q) (dO p q) z) (ω ω' : OmegaOut P R LA LB) :
    HasDerivAt (fun t => outRefOp P LA LB (O t) ω ω') (outRefOp P LA LB dO ω ω') z := by
  simp only [outRefOp_apply]
  split_ifs
  · exact hO _ _
  · exact hasDerivAt_const z 0

omit [Fintype R] [DecidableEq R] [Fintype LA] [Fintype LB] in
theorem continuous_outRefOp {Θ : Type*} [TopologicalSpace Θ] {O : Θ → CMatrix (Out × R)}
    (hO : Continuous O) : Continuous fun θ => outRefOp P LA LB (O θ) :=
  continuous_matrix fun ω ω' => by
    simp only [outRefOp_apply]
    split_ifs
    · exact hO.matrix_elem _ _
    · exact continuous_const

omit [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB] in
theorem continuous_lift {Θ : Type*} [TopologicalSpace Θ]
    {X : Θ → CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hX : Continuous X) :
    Continuous fun θ => lift P (X θ) :=
  continuous_matrix fun ω ω' => by
    simp only [lift_apply]
    split_ifs
    · exact hX.matrix_elem _ _
    · exact continuous_const

end OutRefLift

/-! ### (C13) Generic pointwise vanishing of the circuit term -/

section CircuitTermZero

variable (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
  (dVA : Matrix (Fin D × LA) (Fin D) ℂ) (dVB : Matrix (Fin D × LB) (Fin D) ℂ)

/-- **C13, single `(t, i)` term**: for a reference operator `Z` (`SuppLT 0 Z`), a test `X`
supported up to `t`, centered at `t`, and vanishing if `P.pattern t = b`, and box derivatives
`(dVA, dVB)` supported on box `b` with centered slot insertions, the `(t, i)` term of the
circuit inner product vanishes (`i < t` by `test_last`, `i > t` by `insertion_last`, `i = t` by
disjointness of the two boxes). -/
theorem circuit_term_zero_single (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    {Z : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hZ : SuppLT 0 Z)
    (b : Bool) {t i : Fin P.L} {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (hXs : SuppLE (t : ℕ) X) (hXc : CenteredTest P VA VB t X)
    (hXo : P.pattern t = b → X = 0)
    (hdo : P.pattern i ≠ b → slotOp P R dVA dVB i = 0)
    (hdc : P.pattern i = b → CenteredIns P VA VB i (slotOp P R dVA dVB i))
    (ψ : In × R → ℂ) :
    star (final P VA VB ψ) ⬝ᵥ
        (lift P (Z * X) *ᵥ runWith P VA VB (insAt P i (slotOp P R dVA dVB i)) ψ) = 0 := by
  rcases lt_trichotomy (i : ℕ) (t : ℕ) with hlt | heq | hgt
  · rw [← runWith_none P VA VB ψ]
    exact test_last P VA VB hA hB ((hZ.mono (Nat.zero_le _)).mul hXs)
      (hXc.mul_left (hZ.mono (Nat.zero_le _)))
      (fun _ _ => rfl)
      (fun j hj => insAt_of_ne P (ne_of_gt (lt_of_lt_of_le hlt hj)) _)
      (insLocal_insAt P (keepsBlank_slotOp P dVA dVB i)) ψ ψ
  · have hit : i = t := Fin.ext heq
    subst hit
    by_cases hpat : P.pattern i = b
    · rw [hXo hpat, Matrix.mul_zero, lift, Matrix.kronecker_zero, Matrix.zero_mulVec,
        dotProduct_zero]
    · rw [hdo hpat, runWith_insAt_zero, Matrix.mulVec_zero, dotProduct_zero]
  · by_cases hpat : P.pattern i = b
    · rw [← runWith_none P VA VB ψ]
      exact insertion_last P VA VB hA hB (hdc hpat)
        (((hZ.mono (Nat.zero_le _)).mul hXs).mono hgt)
        (fun _ _ => rfl)
        (insAt_self P i _)
        (fun j hj => insAt_of_ne P (ne_of_gt hj) _)
        (insLocal_insAt P (keepsBlank_slotOp P dVA dVB i)) ψ ψ
    · rw [hdo hpat, runWith_insAt_zero, Matrix.mulVec_zero, dotProduct_zero]

/-- **C13, generic form** (for one variation, without families or flows): summing
`circuit_term_zero_single` over all test slots `t` and derivative slots `i` gives
`⟨v | Z (∑_t coeff t) (∂v)⟩ = 0`. -/
theorem circuit_term_zero_gen (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    {Z : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hZ : SuppLT 0 Z)
    (b : Bool) (coeff : Fin P.L → CMatrix (R × TC.Env P.L (LA ⊕ LB)))
    (hsupp : ∀ t : Fin P.L, SuppLE (t : ℕ) (coeff t))
    (hcent : ∀ t, CenteredTest P VA VB t (coeff t))
    (hout : ∀ t, P.pattern t = b → coeff t = 0)
    (hdo : ∀ i, P.pattern i ≠ b → slotOp P R dVA dVB i = 0)
    (hdc : ∀ i, P.pattern i = b → CenteredIns P VA VB i (slotOp P R dVA dVB i))
    (ψ : In × R → ℂ) :
    star (final P VA VB ψ) ⬝ᵥ
        (lift P Z *ᵥ (lift P (∑ t, coeff t) *ᵥ derivFinal P VA VB dVA dVB ψ)) = 0 := by
  rw [Matrix.mulVec_mulVec, ← lift_mul, Finset.mul_sum, LCBackwardAAux.lift_sum,
    derivFinal, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Matrix.mulVec_sum, dotProduct_sum]
  exact Finset.sum_eq_zero fun i _ =>
    circuit_term_zero_single P VA VB dVA dVB hA hB hZ b (hsupp t) (hcent t) (hout t)
      (hdo i) (hdc i) ψ

end CircuitTermZero

end ProductRule

end

end Indefinite.LC
