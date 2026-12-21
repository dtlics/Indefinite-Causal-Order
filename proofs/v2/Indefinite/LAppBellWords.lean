import Indefinite.LAppBellWordsA

/-!
# The stack of Bell extractions and the block Schur test (`LAppBellWords`)

Tier C module `LAppBellWords` (formerly `LAppBell`), namespace `Indefinite.LApp`. It imports its
self-contained first part `LAppBellWordsA` (Bell words with a common center and the permutation
span: `bellWord`, `permSpan`, `bellAlg`, `ptr_center_pair`, `ptr_center_word_mem`,
`pt_center_word_mem`, `avAt_bellAlg_mem`, `ptAt_bellAlg_mem`, ...; FL23, [H7](7)), which
consumers get from here, and through it `TCRegisterOps` and `LCPauli`; no other Tier C module.

**Paper.** Appendix E (`sampling.tex`, `app:mark`, claim [H17](1)): for each sample the Bell bras
on `(R, u_s)` and `(F, v_s)` are stacked over the `K` marks; the stack has squared norm at most
`1 + K/N` "since the off-diagonal Gram blocks have norm `1/N`". After inserting `I - √c_s C_s^u`
before each extraction, the diagonal Gram blocks are `O(λ)` (by `eq:maps` and the normalized
trace estimate) and the off-diagonal ones `O(1/N)` (Bell contraction), so the difference of the
two stacks has squared norm `O(λ + K/N)`.

**Plan.** lower-bound appendix outline §5.1 `LAppBell` (`stack_gram_le`, `block_schur_test`), claim
[H17](1) and the consumer row `LAppMarkScore` (`stack_gram : ‖Vstackᴴ * Vstack - 1‖ ≤ K / N`);
Tier C outline §5.6 (row `LAppBellWords`), resolution R7 and §5.13.

## Names (plan → Lean)

| plan | here |
|---|---|
| `block_schur_test : ‖blockMatrix‖ ≤ max_row_sum_of_block_norms` | `block_schur_test`: `‖∑_{s∈M} X_sᴴ X_s‖ ≤ r` when `0 ≤ r` and `∑_{t∈M} ‖X_s X_tᴴ‖ ≤ r` for every `s ∈ M` (the block matrix `[X_s X_tᴴ]` is the Gram matrix of the stack `(X_s)_s`, whose squared norm is `‖∑_s X_sᴴ X_s‖`) |
| Bell bra `⟨Φ_{R u_s}\| ⟨Φ_{F v_s}\|` after the weight `D_s` on `u_s` | `bellExtract ℛ R F (u s) (v s) (D s) = Φ_{R u_s} Φ_{F v_s} (D_s)_{u_s}` |
| `stack_gram_le (marks) : ‖stackGram marks - 1‖ ≤ marks.card / N` | `stack_gram_le : ‖∑_{s∈M} Φ_{R u_s} Φ_{F v_s}‖ ≤ 1 + M.card / N` |
| the weighted stack of [H17](1) | `stack_gram_le_weighted : ‖∑_{s∈M} X_sᴴ X_s‖ ≤ α + M.card β² / N` |
| the Gram blocks | `bellExtract_mul_conjTranspose_self` (diagonal), `norm_bellExtract_mul_conjTranspose_le` (off-diagonal) |

## Conventions

* `‖·‖` is the L2 operator norm (`open scoped Matrix.Norms.L2Operator`); `n = 2 ^ k`, `N = 4 ^ k`.
* Single-space form. The registers live in one configuration space `Ω` (`TC.Regs`), so a Bell bra
  is not a map to a smaller space. The stack of the bras `V_s = ⟨Φ_{R u_s}| ⟨Φ_{F v_s}|` (weighted
  by `D_s`) is replaced by the blocks `X_s = Φ_{R u_s} Φ_{F v_s} (D_s)_{u_s} = V_sᴴ V_s D_s` on `Ω`:
  `X_sᴴ X_s = (V_s D_s)ᴴ (V_s D_s)` and `‖X_s X_tᴴ‖ = ‖V_s D_s D_tᴴ V_tᴴ‖`. The plan's
  `‖Gram - 1‖ ≤ K/N` becomes the paper's squared-norm form `‖∑_s X_sᴴ X_s‖ ≤ 1 + K/N`; since
  `∑_s X_sᴴ X_s ⪰ 0` this is the Loewner bound `∑_s X_sᴴ X_s ⪯ (1 + K/N) I`.
* Distinct registers are hypotheses `List.Nodup` of literal lists (`[R, F, a, b].Nodup`); for the
  canonical layout (`R = .ref`, `F = .out`, slot registers for `u s`, `v s`) they follow by `simp`
  from constructor disjointness and injectivity.
* Zero convention of `TC.Regs` as in `LAppBellWordsA`: all operators vanish where one of their
  registers holds no data; the bounds are unaffected.

## Main statements

* `block_schur_test`;
* `bellExtract` with `bellExtract_one`, `conjTranspose_bellExtract`;
* the Gram blocks: `bellExtract_mul_conjTranspose_self` (`X Xᴴ = (Tr(DDᴴ)/n) Φ_{Ra} Φ_{Fb}`) and
  `norm_bellExtract_mul_conjTranspose_le` (`‖X_s X_tᴴ‖ ≤ ‖D_s‖ ‖D_t‖ / N` for disjoint marks);
* the stacks ([H17](1)): `stack_gram_le_weighted` and `stack_gram_le`;
* helpers in `LAppBellWordsAux`: `norm_bellAt_le_one`, `norm_op1_le`, `ne_of_nodup_four`,
  `ne_of_nodup_six`.

## Consumers

* `LAppMarkScore` ([H17]): `stack_gram` is `stack_gram_le` (the marks `M`, the registers
  `u s`, `v s` of mark `s`); `replace_by_J` uses `stack_gram_le_weighted` with
  `D s = 1 - √c_s C_s` (`α = O(λ)` from `eq:maps` and the normalized trace estimate, `β = O(1)`)
  followed by Cauchy–Schwarz over the stack.

## Route

1. `block_schur_test`: put `T = ∑_s X_sᴴ X_s`. For a vector `y`,
   `‖T y‖² = ∑_{s,t} ⟪X_s y, (X_s X_tᴴ) (X_t y)⟫ ≤ ∑_{s,t} ‖X_s X_tᴴ‖ ‖X_s y‖ ‖X_t y‖
   ≤ ∑_s ‖X_s y‖² ∑_t ‖X_s X_tᴴ‖ ≤ r ⟪y, T y⟫ ≤ r ‖y‖ ‖T y‖` (AM–GM `xy ≤ (x² + y²)/2` and the
   symmetry `‖X_s X_tᴴ‖ = ‖X_t X_sᴴ‖`, `Matrix.l2_opNorm_conjTranspose`); hence `‖T y‖ ≤ r ‖y‖`,
   and `ContinuousLinearMap.opNorm_le_bound` with `Matrix.l2_opNorm_def`, `Matrix.l2_opNorm_mulVec`.
2. `norm_op1_le`: `op1 a` is a non-unital star algebra homomorphism (`op1_add`, `op1_smul`,
   `op1_mul`, `op1_conjTranspose`), hence contractive (`NonUnitalStarAlgHom.norm_apply_le`, with a
   local `CStarAlgebra` instance on square matrices from `Matrix.instCStarRing`); or directly:
   `‖op1 a A‖² = ‖op1 a (AᴴA)‖` and `op1 a (AᴴA) ⪯ ‖A‖² P_a ⪯ ‖A‖² I` (`op1` of `‖A‖² - AᴴA ⪰ 0`).
3. `bellExtract_mul_conjTranspose_self`: `conjTranspose_bellExtract`, `op1_mul`, commute `Φ_{Fb}`
   past `op1 a _` and `Φ_{Ra}` (`op1_op2_commute`, `op2_commute_of_disjoint`), `bellAt_mul_self`,
   then `TC.Regs.bellAt_mul_op1_mul_bellAt_right` for the pair `(R, a)`.
4. `norm_bellExtract_mul_conjTranspose_le`: for `Z = X Yᴴ` use `‖Z‖² = ‖Z Zᴴ‖`
   (`Matrix.l2_opNorm_conjTranspose_mul_self`, `Matrix.l2_opNorm_conjTranspose`). In `Z Zᴴ` the
   `F`-part is `Φ_{Fb} Φ_{Fe} Φ_{Fb} = N⁻¹ Φ_{Fb} P_e` (`bell_contract` after `bellAt_comm`); for
   the `R`-part put `H = D Dᴴ`, expand `Φ_{Rc} = N⁻¹ ∑_P P_R (Pᵀ)_c` (`bellAt_eq_sum_pauli`), use
   `Φ_{Ra} P_R H_a Φ_{Ra} = (Tr (Pᵀ H) / n) Φ_{Ra}` (`bell_transfer`,
   `bellAt_mul_op1_mul_bellAt_right`) and `∑_P Tr (Pᵀ H) Pᵀ = n H`
   (`LC.trace_transpose_smul_transpose`, `LC.pauli_expand`). Altogether
   `Z Zᴴ = N⁻² (D'ᴴ D Dᴴ D')_c Φ_{Ra} Φ_{Fb} P_e`, so `‖Z‖² ≤ N⁻² ‖D‖² ‖D'‖²`
   (`norm_mul_le`, `norm_bellAt_le_one`, `norm_op1_le`).
5. `stack_gram_le_weighted`: `block_schur_test` with `r = α + M.card β² / N`; in the row of `s`
   the diagonal term is at most `α` (`bellExtract_mul_conjTranspose_self`, `norm_smul`,
   `norm_bellAt_le_one`; `Tr (D Dᴴ) / n` is a nonnegative real) and each of the other terms at
   most `β² / N` (`norm_bellExtract_mul_conjTranspose_le`).
6. `stack_gram_le`: `stack_gram_le_weighted` with `D = 1`, `α = β = 1` (`Tr 1 / n = 1` by
   `TC.card_dat`, `‖1‖ ≤ 1`), `bellExtract_one` and `(Φ_{Ra} Φ_{Fb})ᴴ (Φ_{Ra} Φ_{Fb}) = Φ_{Ra} Φ_{Fb}`
   (commuting Hermitian projectors).
-/

set_option autoImplicit false

open scoped Kronecker Matrix.Norms.L2Operator
open Matrix

namespace Indefinite.LApp

noncomputable section

/-! ### The block Schur test -/

private theorem mulVec_l2_opNorm_le {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (A : Matrix p q ℂ) (v : EuclideanSpace ℂ q) :
    ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ ‖A‖ * ‖v‖ := by
  rw [Matrix.l2_opNorm_def]
  have h := (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm v
  simpa [Matrix.toLpLin_apply] using h

private theorem inner_toLp_mulVec {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (A : Matrix p q ℂ) (u : EuclideanSpace ℂ p) (v : EuclideanSpace ℂ q) :
    inner ℂ u (WithLp.toLp 2 (A *ᵥ v.ofLp)) =
      inner ℂ (WithLp.toLp 2 (Aᴴ *ᵥ u.ofLp)) v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  rw [dotProduct_comm (A *ᵥ v.ofLp), Matrix.dotProduct_mulVec, dotProduct_comm v.ofLp,
    Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

/-- **Block Schur test** (plan `block_schur_test`): the squared norm `‖∑_{s∈M} X_sᴴ X_s‖` of the
stack `(X_s)_{s∈M}` is at most any common bound `r ≥ 0` of the row sums `∑_{t∈M} ‖X_s X_tᴴ‖` of
the block norms of its Gram matrix `[X_s X_tᴴ]_{s,t}`. -/
theorem block_schur_test {ι m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Finset ι) (X : ι → Matrix m n ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s ∈ M, ∑ t ∈ M, ‖X s * (X t)ᴴ‖ ≤ r) :
    ‖∑ s ∈ M, (X s)ᴴ * X s‖ ≤ r := by
  set T : Matrix n n ℂ := ∑ s ∈ M, (X s)ᴴ * X s
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun y => ?_
  set Ty : EuclideanSpace ℂ n := Matrix.toEuclideanLin T y
  have hTy_eq : Ty = WithLp.toLp 2 (T *ᵥ y.ofLp) := rfl
  let xs : ι → EuclideanSpace ℂ m := fun s => WithLp.toLp 2 (X s *ᵥ y.ofLp)
  have hinner_Ty : ∀ u : EuclideanSpace ℂ n,
      inner ℂ u Ty = ∑ s ∈ M, inner ℂ (WithLp.toLp 2 (X s *ᵥ u.ofLp)) (xs s) := by
    intro u
    rw [hTy_eq]
    have hsum_mv : T *ᵥ y.ofLp = ∑ s ∈ M, ((X s)ᴴ * X s) *ᵥ y.ofLp := by
      simp only [T, Matrix.sum_mulVec]
    have hsum_lp : WithLp.toLp 2 (T *ᵥ y.ofLp) =
        ∑ s ∈ M, WithLp.toLp 2 ((X s)ᴴ *ᵥ (xs s).ofLp) := by
      rw [hsum_mv]
      simp only [xs, Matrix.mulVec_mulVec]
      exact map_sum (WithLp.linearEquiv 2 ℂ (n → ℂ)).symm _ _
    rw [hsum_lp, inner_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [inner_toLp_mulVec (A := (X s)ᴴ) u (xs s), Matrix.conjTranspose_conjTranspose]
  have hsum_norm_eq : ∑ s ∈ M, ‖xs s‖ ^ 2 = (inner ℂ y Ty).re := by
    rw [hinner_Ty y, Complex.re_sum]
    exact Finset.sum_congr rfl fun s _ => (inner_self_eq_norm_sq (𝕜 := ℂ) (xs s)).symm
  have hTy_sq_eq : ‖Ty‖ ^ 2 = ∑ s ∈ M, ∑ t ∈ M,
      (inner ℂ (xs s) (WithLp.toLp 2 ((X s * (X t)ᴴ) *ᵥ (xs t).ofLp))).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) Ty, hinner_Ty Ty]
    rw [RCLike.re_to_complex, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hXTy : WithLp.toLp 2 (X s *ᵥ Ty.ofLp) =
        ∑ t ∈ M, WithLp.toLp 2 ((X s * (X t)ᴴ) *ᵥ (xs t).ofLp) := by
      rw [hTy_eq]
      simp only [T, Matrix.sum_mulVec, Matrix.mulVec_sum, xs,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
      exact map_sum (WithLp.linearEquiv 2 ℂ (m → ℂ)).symm _ _
    rw [hXTy, sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← inner_conj_symm, Complex.conj_re]
  have hterm_le : ∀ s t : ι,
      (inner ℂ (xs s) (WithLp.toLp 2 ((X s * (X t)ᴴ) *ᵥ (xs t).ofLp))).re ≤
        ‖X s * (X t)ᴴ‖ * ((‖xs s‖ ^ 2 + ‖xs t‖ ^ 2) / 2) := by
    intro s t
    calc (inner ℂ (xs s) (WithLp.toLp 2 ((X s * (X t)ᴴ) *ᵥ (xs t).ofLp))).re
        ≤ ‖inner ℂ (xs s) (WithLp.toLp 2 ((X s * (X t)ᴴ) *ᵥ (xs t).ofLp))‖ := Complex.re_le_norm _
      _ ≤ ‖xs s‖ * ‖WithLp.toLp 2 ((X s * (X t)ᴴ) *ᵥ (xs t).ofLp)‖ := norm_inner_le_norm _ _
      _ ≤ ‖xs s‖ * (‖X s * (X t)ᴴ‖ * ‖xs t‖) :=
          mul_le_mul_of_nonneg_left (mulVec_l2_opNorm_le _ _) (norm_nonneg _)
      _ = ‖X s * (X t)ᴴ‖ * (‖xs s‖ * ‖xs t‖) := by ring
      _ ≤ ‖X s * (X t)ᴴ‖ * ((‖xs s‖ ^ 2 + ‖xs t‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖xs s‖ - ‖xs t‖)]) (norm_nonneg _)
  have hsymm : ∀ s t : ι, ‖X t * (X s)ᴴ‖ = ‖X s * (X t)ᴴ‖ := by
    intro s t
    rw [← Matrix.l2_opNorm_conjTranspose (X t * (X s)ᴴ), conjTranspose_mul,
      conjTranspose_conjTranspose]
  have hTy_sq_le : ‖Ty‖ ^ 2 ≤ r * ‖y‖ * ‖Ty‖ := by
    calc ‖Ty‖ ^ 2
        = ∑ s ∈ M, ∑ t ∈ M,
            (inner ℂ (xs s) (WithLp.toLp 2 ((X s * (X t)ᴴ) *ᵥ (xs t).ofLp))).re := hTy_sq_eq
      _ ≤ ∑ s ∈ M, ∑ t ∈ M, ‖X s * (X t)ᴴ‖ * ((‖xs s‖ ^ 2 + ‖xs t‖ ^ 2) / 2) :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => hterm_le s t
      _ = (∑ s ∈ M, ∑ t ∈ M, ‖X s * (X t)ᴴ‖ * ‖xs s‖ ^ 2) / 2 +
            (∑ s ∈ M, ∑ t ∈ M, ‖X s * (X t)ᴴ‖ * ‖xs t‖ ^ 2) / 2 := by
          have hsp : ∀ a b c : ℝ, a * ((b + c) / 2) = a * b / 2 + a * c / 2 := fun a b c => by ring
          simp_rw [hsp, Finset.sum_add_distrib, ← Finset.sum_div]
      _ = ∑ s ∈ M, ‖xs s‖ ^ 2 * ∑ t ∈ M, ‖X s * (X t)ᴴ‖ := by
          have h2 : ∑ s ∈ M, ∑ t ∈ M, ‖X s * (X t)ᴴ‖ * ‖xs t‖ ^ 2 =
              ∑ s ∈ M, ∑ t ∈ M, ‖X s * (X t)ᴴ‖ * ‖xs s‖ ^ 2 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by
              rw [hsymm t s]
          rw [h2, add_halves]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => mul_comm _ _
      _ ≤ ∑ s ∈ M, ‖xs s‖ ^ 2 * r :=
          Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (h s hs) (sq_nonneg _)
      _ = r * (inner ℂ y Ty).re := by rw [← Finset.sum_mul, mul_comm, hsum_norm_eq]
      _ ≤ r * ‖inner ℂ y Ty‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hr
      _ ≤ r * (‖y‖ * ‖Ty‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hr
      _ = r * ‖y‖ * ‖Ty‖ := by ring
  change ‖Ty‖ ≤ r * ‖y‖
  by_cases h0 : ‖Ty‖ = 0
  · rw [h0]; exact mul_nonneg hr (norm_nonneg y)
  · have hpos : 0 < ‖Ty‖ := lt_of_le_of_ne (norm_nonneg Ty) (Ne.symm h0)
    have hmul : ‖Ty‖ * ‖Ty‖ ≤ (r * ‖y‖) * ‖Ty‖ := by rw [← sq]; exact hTy_sq_le
    exact le_of_mul_le_mul_right hmul hpos

section Stack

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ} (ℛ : TC.Regs Ω L k)

namespace LAppBellWordsAux

theorem ne_of_nodup_four {α : Type*} {x₁ x₂ x₃ x₄ : α} (h : [x₁, x₂, x₃, x₄].Nodup) :
    x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ x₄ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

theorem ne_of_nodup_six {α : Type*} {x₁ x₂ x₃ x₄ x₅ x₆ : α}
    (h : [x₁, x₂, x₃, x₄, x₅, x₆].Nodup) :
    x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₁ ≠ x₅ ∧ x₁ ≠ x₆ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₂ ≠ x₅ ∧
      x₂ ≠ x₆ ∧ x₃ ≠ x₄ ∧ x₃ ≠ x₅ ∧ x₃ ≠ x₆ ∧ x₄ ≠ x₅ ∧ x₄ ≠ x₆ ∧ x₅ ≠ x₆ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

/-- A Bell pair is a Hermitian projector, so its operator norm is at most one. -/
theorem norm_bellAt_le_one {a b : TC.Addr L} (hab : a ≠ b) : ‖ℛ.bellAt a b‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (ℛ.bellAt a b)
  rw [(ℛ.bellAt_isHermitian hab).eq, ℛ.bellAt_mul_self hab] at h
  nlinarith [norm_nonneg (ℛ.bellAt a b)]

/-- An operator on one register has at most the norm of its data matrix. -/
theorem norm_op1_le (a : TC.Addr L) (A : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    ‖ℛ.op1 a A‖ ≤ ‖A‖ := by
  let z : TC.Dat k := fun _ => 0
  let Base := {ω : Ω // (ℛ.lens a).get ω = some z}
  have hmulVec_eq : ∀ (x : Ω → ℂ) (ω : Ω),
      (ℛ.op1 a A *ᵥ x) ω =
        match (ℛ.lens a).get ω with
        | none => 0
        | some u => ∑ u' : TC.Dat k, A u u' * x ((ℛ.lens a).set ω u') := by
    intro x ω
    let M : Matrix Ω Ω ℂ := Matrix.of fun ω' _ => x ω'
    have h1 : (ℛ.op1 a A *ᵥ x) ω = (ℛ.op1 a A * M) ω ω := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, M, Matrix.of_apply]
    rw [h1]
    cases hω : (ℛ.lens a).get ω with
    | none => exact TC.Lens.op_mul_apply_of_get_eq_none hω A M ω
    | some u => exact TC.Lens.op_mul_apply_of_get (ℛ.lawful a) hω A M ω
  let S := Finset.univ.filter fun ω : Ω => ((ℛ.lens a).get ω).isSome
  let e : Base × TC.Dat k ≃ {ω : Ω // ω ∈ S} :=
    { toFun := fun p =>
        ⟨(ℛ.lens a).set p.1.1 p.2, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(ℛ.lawful a).get_set, p.1.2]
          rfl⟩
      invFun := fun ω =>
        (⟨(ℛ.lens a).set ω.1 z, by
          have hs : ((ℛ.lens a).get ω.1).isSome := (Finset.mem_filter.1 ω.2).2
          obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hs
          rw [(ℛ.lawful a).get_set, hu]
          rfl⟩,
         Option.get _ (Finset.mem_filter.1 ω.2).2)
      left_inv := fun ⟨⟨ω₀, hω₀⟩, u⟩ => by
        apply Prod.ext
        · apply Subtype.ext
          change (ℛ.lens a).set ((ℛ.lens a).set ω₀ u) z = ω₀
          rw [(ℛ.lawful a).set_set, (ℛ.lawful a).set_get ω₀ z hω₀]
        · change Option.get ((ℛ.lens a).get ((ℛ.lens a).set ω₀ u)) _ = u
          have hg : (ℛ.lens a).get ((ℛ.lens a).set ω₀ u) = some u := by
            rw [(ℛ.lawful a).get_set, hω₀]; rfl
          simp only [hg, Option.get_some]
      right_inv := fun ⟨ω, hω⟩ => by
        apply Subtype.ext
        have hs : ((ℛ.lens a).get ω).isSome := (Finset.mem_filter.1 hω).2
        change (ℛ.lens a).set ((ℛ.lens a).set ω z) (Option.get ((ℛ.lens a).get ω) hs) = ω
        rw [(ℛ.lawful a).set_set, (ℛ.lawful a).set_get ω _ (Option.some_get hs).symm] }
  have hsum_split : ∀ (f : Ω → ℝ),
      (∀ ω, (ℛ.lens a).get ω = none → f ω = 0) →
      ∑ ω : Ω, f ω = ∑ ω₀ : Base, ∑ u : TC.Dat k, f ((ℛ.lens a).set ω₀.1 u) := by
    intro f hf
    have h1 : ∑ ω : Ω, f ω = ∑ ω ∈ S, f ω := by
      refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
      intro ω _ hω
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true,
        Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hω
      exact hf ω hω
    rw [h1, ← Finset.sum_coe_sort S f, ← Fintype.sum_equiv e (fun p => f (e p).1) (fun ω => f ω.1)
      (fun _ => rfl), Fintype.sum_prod_type]
    rfl
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
  have hsq : ‖Matrix.toEuclideanLin (ℛ.op1 a A) x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
    have hL : ‖Matrix.toEuclideanLin (ℛ.op1 a A) x‖ ^ 2 =
        ∑ ω₀ : Base, ‖WithLp.toLp 2 (A *ᵥ fun u => x.ofLp ((ℛ.lens a).set ω₀.1 u))‖ ^ 2 := by
      have hLHS : ‖Matrix.toEuclideanLin (ℛ.op1 a A) x‖ ^ 2 =
          ∑ ω : Ω, ‖(ℛ.op1 a A *ᵥ x.ofLp) ω‖ ^ 2 := EuclideanSpace.norm_sq_eq _
      rw [hLHS, hsum_split _ fun ω hω => by simp [hmulVec_eq, hω]]
      refine Finset.sum_congr rfl fun ω₀ _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hg : (ℛ.lens a).get ((ℛ.lens a).set ω₀.1 u) = some u := by
        rw [(ℛ.lawful a).get_set, ω₀.2]; rfl
      have he : (ℛ.op1 a A *ᵥ x.ofLp) ((ℛ.lens a).set ω₀.1 u) =
          (A *ᵥ fun u' => x.ofLp ((ℛ.lens a).set ω₀.1 u')) u := by
        rw [hmulVec_eq, hg]
        simp only [(ℛ.lawful a).set_set, Matrix.mulVec, dotProduct]
      rw [he]
    have hR : ∑ ω₀ : Base, ‖WithLp.toLp 2 (fun u => x.ofLp ((ℛ.lens a).set ω₀.1 u))‖ ^ 2 ≤
        ‖x‖ ^ 2 := by
      have hS_eq : ∑ ω₀ : Base, ‖WithLp.toLp 2 (fun u => x.ofLp ((ℛ.lens a).set ω₀.1 u))‖ ^ 2 =
          ∑ ω ∈ S, ‖x.ofLp ω‖ ^ 2 := by
        have hstep : ∀ ω₀ : Base,
            ‖WithLp.toLp 2 (fun u => x.ofLp ((ℛ.lens a).set ω₀.1 u))‖ ^ 2 =
              ∑ u : TC.Dat k, ‖x.ofLp ((ℛ.lens a).set ω₀.1 u)‖ ^ 2 := fun ω₀ =>
          EuclideanSpace.norm_sq_eq _
        simp_rw [hstep]
        calc ∑ ω₀ : Base, ∑ u : TC.Dat k, ‖x.ofLp ((ℛ.lens a).set ω₀.1 u)‖ ^ 2
            = ∑ p : Base × TC.Dat k, ‖x.ofLp (e p).1‖ ^ 2 :=
              (Fintype.sum_prod_type fun p : Base × TC.Dat k => ‖x.ofLp (e p).1‖ ^ 2).symm
          _ = ∑ ω : {ω : Ω // ω ∈ S}, ‖x.ofLp ω.1‖ ^ 2 :=
              Fintype.sum_equiv e (fun p => ‖x.ofLp (e p).1‖ ^ 2) (fun ω => ‖x.ofLp ω.1‖ ^ 2)
                (fun _ => rfl)
          _ = ∑ ω ∈ S, ‖x.ofLp ω‖ ^ 2 := Finset.sum_coe_sort S (fun ω => ‖x.ofLp ω‖ ^ 2)
      rw [EuclideanSpace.norm_sq_eq x, hS_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
    rw [hL, mul_pow]
    calc ∑ ω₀ : Base, ‖WithLp.toLp 2 (A *ᵥ fun u => x.ofLp ((ℛ.lens a).set ω₀.1 u))‖ ^ 2
        ≤ ∑ ω₀ : Base, ‖A‖ ^ 2 * ‖WithLp.toLp 2 (fun u => x.ofLp ((ℛ.lens a).set ω₀.1 u))‖ ^ 2 := by
          refine Finset.sum_le_sum fun ω₀ _ => ?_
          rw [← mul_pow]
          have hb : ‖WithLp.toLp 2 (A *ᵥ fun u => x.ofLp ((ℛ.lens a).set ω₀.1 u))‖ ≤
              ‖A‖ * ‖WithLp.toLp 2 (fun u => x.ofLp ((ℛ.lens a).set ω₀.1 u))‖ :=
            mulVec_l2_opNorm_le A (WithLp.toLp 2 (fun u => x.ofLp ((ℛ.lens a).set ω₀.1 u)))
          exact pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = ‖A‖ ^ 2 * ∑ ω₀ : Base, ‖WithLp.toLp 2 (fun u => x.ofLp ((ℛ.lens a).set ω₀.1 u))‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hR (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).1 hsq

theorem norm_one_dat_le : ‖(1 : Matrix (TC.Dat k) (TC.Dat k) ℂ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simp

end LAppBellWordsAux

open LAppBellWordsAux

/-! ### Bell extractions and their Gram blocks -/

/-- The **Bell extraction** `Φ_{Ra} Φ_{Fb} D_a` of [H17](1): the projector form of the Bell bra
`⟨Φ_{Ra}| ⟨Φ_{Fb}|` preceded by the weight `D` on register `a` (`D = 1` for the plain stack,
`D = I - √c_s C_s^u` for the weighted one). -/
def bellExtract (R F a b : TC.Addr L) (D : Matrix (TC.Dat k) (TC.Dat k) ℂ) : Matrix Ω Ω ℂ :=
  ℛ.bellAt R a * ℛ.bellAt F b * ℛ.op1 a D

/-- Without weight the extraction is the product of the two Bell projectors. -/
theorem bellExtract_one {R F a b : TC.Addr L} (h : [R, F, a, b].Nodup) :
    bellExtract ℛ R F a b 1 = ℛ.bellAt R a * ℛ.bellAt F b := by
  obtain ⟨-, hRa, -, hFa, hFb, hab⟩ := ne_of_nodup_four h
  have hc : Commute (ℛ.op1 a 1) (ℛ.bellAt F b) := ℛ.op1_op2_commute hFb (Ne.symm hFa) hab 1 _
  rw [bellExtract, Matrix.mul_assoc, ← hc.eq, ← Matrix.mul_assoc, TC.Regs.bellAt,
    ℛ.op2_mul_op1_right hRa, one_kronecker_one, Matrix.mul_one]

theorem conjTranspose_bellExtract {R F a b : TC.Addr L} (hRa : R ≠ a) (hFb : F ≠ b)
    (D : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    (bellExtract ℛ R F a b D)ᴴ = ℛ.op1 a Dᴴ * ℛ.bellAt F b * ℛ.bellAt R a := by
  rw [bellExtract, conjTranspose_mul, conjTranspose_mul, ℛ.op1_conjTranspose,
    (ℛ.bellAt_isHermitian hRa).eq, (ℛ.bellAt_isHermitian hFb).eq, Matrix.mul_assoc]

/-- **Diagonal Gram block** ([H17](1), "the normalized trace estimate"):
`X Xᴴ = (Tr (D Dᴴ) / n) Φ_{Ra} Φ_{Fb}` for `X = Φ_{Ra} Φ_{Fb} D_a`. -/
theorem bellExtract_mul_conjTranspose_self {R F a b : TC.Addr L} (h : [R, F, a, b].Nodup)
    (D : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    bellExtract ℛ R F a b D * (bellExtract ℛ R F a b D)ᴴ =
      ((D * Dᴴ).trace / 2 ^ k) • (ℛ.bellAt R a * ℛ.bellAt F b) := by
  obtain ⟨hRF, hRa, hRb, hFa, hFb, hab⟩ := ne_of_nodup_four h
  have hc1 : Commute (ℛ.bellAt F b) (ℛ.op1 a (D * Dᴴ)) :=
    (ℛ.op1_op2_commute hFb hFa.symm hab _ _).symm
  have hc2 : Commute (ℛ.bellAt F b) (ℛ.bellAt R a) :=
    (ℛ.op2_commute_of_disjoint hRa hFb hRF hRb hFa.symm hab _ _).symm
  calc bellExtract ℛ R F a b D * (bellExtract ℛ R F a b D)ᴴ
      = ℛ.bellAt R a * ℛ.bellAt F b * (ℛ.op1 a D * ℛ.op1 a Dᴴ) * ℛ.bellAt F b * ℛ.bellAt R a := by
        rw [conjTranspose_bellExtract ℛ hRa hFb, bellExtract]
        simp only [Matrix.mul_assoc]
    _ = ℛ.bellAt R a * (ℛ.bellAt F b * ℛ.op1 a (D * Dᴴ)) * ℛ.bellAt F b * ℛ.bellAt R a := by
        rw [← ℛ.op1_mul, Matrix.mul_assoc (ℛ.bellAt R a)]
    _ = ℛ.bellAt R a * ℛ.op1 a (D * Dᴴ) * (ℛ.bellAt F b * ℛ.bellAt F b) * ℛ.bellAt R a := by
        rw [hc1.eq]; simp only [Matrix.mul_assoc]
    _ = ℛ.bellAt R a * ℛ.op1 a (D * Dᴴ) * (ℛ.bellAt F b * ℛ.bellAt R a) := by
        rw [ℛ.bellAt_mul_self hFb, Matrix.mul_assoc]
    _ = (ℛ.bellAt R a * ℛ.op1 a (D * Dᴴ) * ℛ.bellAt R a) * ℛ.bellAt F b := by
        rw [hc2.eq]; simp only [Matrix.mul_assoc]
    _ = ((D * Dᴴ).trace / 2 ^ k) • (ℛ.bellAt R a * ℛ.bellAt F b) := by
        rw [ℛ.bellAt_mul_op1_mul_bellAt_right hRa, Matrix.smul_mul]

/-- **Off-diagonal Gram block** ([H17](1), "Bell contraction"): for extractions on disjoint
registers, `‖X Yᴴ‖ ≤ ‖D‖ ‖D'‖ / N`; for `D = D' = 1` this is the paper's `1/N`. -/
theorem norm_bellExtract_mul_conjTranspose_le {R F a b c e : TC.Addr L}
    (h : [R, F, a, b, c, e].Nodup) (D D' : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    ‖bellExtract ℛ R F a b D * (bellExtract ℛ R F c e D')ᴴ‖ ≤ ‖D‖ * ‖D'‖ / 4 ^ k := by
  obtain ⟨hRF, hRa, hRb, hRc, hRe, hFa, hFb, hFc, hFe, hab, hac, hae, hbc, hbe, hce⟩ :=
    ne_of_nodup_six h
  set Z := bellExtract ℛ R F a b D * (bellExtract ℛ R F c e D')ᴴ
  set H := D * Dᴴ
  -- Commute the `F`-part to the right in `Z`
  have hZ : Z = (ℛ.bellAt R a * ℛ.op1 a D * ℛ.op1 c D'ᴴ * ℛ.bellAt R c) *
      (ℛ.bellAt F b * ℛ.bellAt F e) := by
    have hc_a_Fb : Commute (ℛ.bellAt F b) (ℛ.op1 a D) :=
      (ℛ.op1_op2_commute hFb hFa.symm hab _ _).symm
    have hc_c_Fb : Commute (ℛ.bellAt F b) (ℛ.op1 c D'ᴴ) :=
      (ℛ.op1_op2_commute hFb hFc.symm hbc.symm _ _).symm
    have hc_Rc_Fb : Commute (ℛ.bellAt F b) (ℛ.bellAt R c) :=
      (ℛ.op2_commute_of_disjoint hRc hFb hRF hRb hFc.symm hbc.symm _ _).symm
    have hc_Rc_Fe : Commute (ℛ.bellAt F e) (ℛ.bellAt R c) :=
      (ℛ.op2_commute_of_disjoint hRc hFe hRF hRe hFc.symm hce _ _).symm
    dsimp only [Z]
    rw [conjTranspose_bellExtract ℛ hRc hFe, bellExtract]
    have h1 : ℛ.bellAt R a * ℛ.bellAt F b * ℛ.op1 a D *
        (ℛ.op1 c D'ᴴ * ℛ.bellAt F e * ℛ.bellAt R c) =
        ℛ.bellAt R a * (ℛ.bellAt F b * ℛ.op1 a D) * ℛ.op1 c D'ᴴ * ℛ.bellAt F e * ℛ.bellAt R c := by
      simp only [Matrix.mul_assoc]
    rw [h1, hc_a_Fb.eq]
    have h2 : ℛ.bellAt R a * (ℛ.op1 a D * ℛ.bellAt F b) * ℛ.op1 c D'ᴴ * ℛ.bellAt F e * ℛ.bellAt R c =
        ℛ.bellAt R a * ℛ.op1 a D * (ℛ.bellAt F b * ℛ.op1 c D'ᴴ) * ℛ.bellAt F e * ℛ.bellAt R c := by
      simp only [Matrix.mul_assoc]
    rw [h2, hc_c_Fb.eq]
    have h3 : ℛ.bellAt R a * ℛ.op1 a D * (ℛ.op1 c D'ᴴ * ℛ.bellAt F b) * ℛ.bellAt F e * ℛ.bellAt R c =
        ℛ.bellAt R a * ℛ.op1 a D * ℛ.op1 c D'ᴴ * (ℛ.bellAt F b * (ℛ.bellAt F e * ℛ.bellAt R c)) := by
      simp only [Matrix.mul_assoc]
    rw [h3, hc_Rc_Fe.eq, ← Matrix.mul_assoc (ℛ.bellAt F b), hc_Rc_Fb.eq]
    simp only [Matrix.mul_assoc]
  have hZZh_split : Z * Zᴴ =
      (ℛ.bellAt R a * ℛ.op1 a H * (ℛ.op1 c D'ᴴ * ℛ.bellAt R c * ℛ.op1 c D') * ℛ.bellAt R a) *
        (ℛ.bellAt F b * ℛ.bellAt F e * ℛ.bellAt F b) := by
    have hZh : Zᴴ = (ℛ.bellAt F e * ℛ.bellAt F b) *
        (ℛ.bellAt R c * ℛ.op1 c D' * ℛ.op1 a Dᴴ * ℛ.bellAt R a) := by
      rw [hZ, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_mul, (ℛ.bellAt_isHermitian hFe).eq, (ℛ.bellAt_isHermitian hFb).eq,
        (ℛ.bellAt_isHermitian hRc).eq, (ℛ.bellAt_isHermitian hRa).eq,
        ℛ.op1_conjTranspose, ℛ.op1_conjTranspose, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    have hc_a_c : Commute (ℛ.op1 a D) (ℛ.op1 c D'ᴴ * ℛ.bellAt R c * ℛ.op1 c D') :=
      ((ℛ.op1_commute hac D D'ᴴ).mul_right
        (ℛ.op1_op2_commute hRc hRa.symm hac D _)).mul_right (ℛ.op1_commute hac D D')
    rw [hZh, hZ]
    calc (ℛ.bellAt R a * ℛ.op1 a D * ℛ.op1 c D'ᴴ * ℛ.bellAt R c) *
            (ℛ.bellAt F b * ℛ.bellAt F e) *
            ((ℛ.bellAt F e * ℛ.bellAt F b) *
              (ℛ.bellAt R c * ℛ.op1 c D' * ℛ.op1 a Dᴴ * ℛ.bellAt R a))
        = (ℛ.bellAt R a * ℛ.op1 a D * ℛ.op1 c D'ᴴ * ℛ.bellAt R c) *
            ((ℛ.bellAt F b * (ℛ.bellAt F e * ℛ.bellAt F e) * ℛ.bellAt F b) *
              (ℛ.bellAt R c * ℛ.op1 c D' * ℛ.op1 a Dᴴ * ℛ.bellAt R a)) := by
          simp only [Matrix.mul_assoc]
      _ = (ℛ.bellAt R a * ℛ.op1 a D * ℛ.op1 c D'ᴴ * ℛ.bellAt R c) *
            ((ℛ.bellAt R c * ℛ.op1 c D' * ℛ.op1 a Dᴴ * ℛ.bellAt R a) *
              (ℛ.bellAt F b * ℛ.bellAt F e * ℛ.bellAt F b)) := by
          have hcF : Commute (ℛ.bellAt F b * ℛ.bellAt F e * ℛ.bellAt F b)
              (ℛ.bellAt R c * ℛ.op1 c D' * ℛ.op1 a Dᴴ * ℛ.bellAt R a) := by
            have hFb_all : Commute (ℛ.bellAt F b)
                (ℛ.bellAt R c * ℛ.op1 c D' * ℛ.op1 a Dᴴ * ℛ.bellAt R a) :=
              (((ℛ.op2_commute_of_disjoint hRc hFb hRF hRb hFc.symm hbc.symm _ _).symm.mul_right
                (ℛ.op1_op2_commute hFb hFc.symm hbc.symm _ _).symm).mul_right
                (ℛ.op1_op2_commute hFb hFa.symm hab _ _).symm).mul_right
                (ℛ.op2_commute_of_disjoint hRa hFb hRF hRb hFa.symm hab _ _).symm
            have hFe_all : Commute (ℛ.bellAt F e)
                (ℛ.bellAt R c * ℛ.op1 c D' * ℛ.op1 a Dᴴ * ℛ.bellAt R a) :=
              (((ℛ.op2_commute_of_disjoint hRc hFe hRF hRe hFc.symm hce _ _).symm.mul_right
                (ℛ.op1_op2_commute hFe hFc.symm hce _ _).symm).mul_right
                (ℛ.op1_op2_commute hFe hFa.symm hae _ _).symm).mul_right
                (ℛ.op2_commute_of_disjoint hRa hFe hRF hRe hFa.symm hae _ _).symm
            exact (hFb_all.mul_left hFe_all).mul_left hFb_all
          rw [ℛ.bellAt_mul_self hFe, hcF.eq]
      _ = (ℛ.bellAt R a * (ℛ.op1 a D * (ℛ.op1 c D'ᴴ * (ℛ.bellAt R c * ℛ.bellAt R c) *
            ℛ.op1 c D')) * ℛ.op1 a Dᴴ * ℛ.bellAt R a) *
            (ℛ.bellAt F b * ℛ.bellAt F e * ℛ.bellAt F b) := by
          simp only [Matrix.mul_assoc]
      _ = (ℛ.bellAt R a * ((ℛ.op1 c D'ᴴ * ℛ.bellAt R c * ℛ.op1 c D') * ℛ.op1 a D) *
            ℛ.op1 a Dᴴ * ℛ.bellAt R a) *
            (ℛ.bellAt F b * ℛ.bellAt F e * ℛ.bellAt F b) := by
          rw [ℛ.bellAt_mul_self hRc, hc_a_c.eq]
      _ = (ℛ.bellAt R a * ℛ.op1 a H * (ℛ.op1 c D'ᴴ * ℛ.bellAt R c * ℛ.op1 c D') *
            ℛ.bellAt R a) *
            (ℛ.bellAt F b * ℛ.bellAt F e * ℛ.bellAt F b) := by
          have hc_H_c : Commute (ℛ.op1 a H) (ℛ.op1 c D'ᴴ * ℛ.bellAt R c * ℛ.op1 c D') :=
            ((ℛ.op1_commute hac H D'ᴴ).mul_right
              (ℛ.op1_op2_commute hRc hRa.symm hac H _)).mul_right (ℛ.op1_commute hac H D')
          have hmid : (ℛ.op1 c D'ᴴ * ℛ.bellAt R c * ℛ.op1 c D') * ℛ.op1 a D * ℛ.op1 a Dᴴ =
              ℛ.op1 a H * (ℛ.op1 c D'ᴴ * ℛ.bellAt R c * ℛ.op1 c D') := by
            rw [Matrix.mul_assoc, ← ℛ.op1_mul, ← hc_H_c.eq]
          rw [Matrix.mul_assoc (ℛ.bellAt R a) _ (ℛ.op1 a Dᴴ), hmid,
            ← Matrix.mul_assoc (ℛ.bellAt R a)]
  have hFpart : ℛ.bellAt F b * ℛ.bellAt F e * ℛ.bellAt F b =
      (4 ^ k : ℂ)⁻¹ • (ℛ.bellAt F b * ℛ.op1 e 1) := by
    rw [← ℛ.bellAt_comm hFb, ℛ.bell_contract hFb.symm hFe hbe, ℛ.bellAt_comm hFb]
  have hRpart : ℛ.bellAt R a * ℛ.op1 a H * (ℛ.op1 c D'ᴴ * ℛ.bellAt R c * ℛ.op1 c D') *
      ℛ.bellAt R a = (4 ^ k : ℂ)⁻¹ • (ℛ.bellAt R a * ℛ.op1 c (D'ᴴ * H * D')) := by
    rw [ℛ.bellAt_eq_sum_pauli hRc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    have hterm : ∀ P : LC.PIdx k,
        ℛ.bellAt R a * ℛ.op1 a H *
            (ℛ.op1 c D'ᴴ * (ℛ.op1 R (LC.pauli P) * ℛ.op1 c (LC.pauli P)ᵀ) * ℛ.op1 c D') *
            ℛ.bellAt R a =
          ((2 ^ k : ℂ)⁻¹ • ℛ.bellAt R a) *
            ℛ.op1 c (D'ᴴ * (((LC.pauli P)ᵀ * H).trace • (LC.pauli P)ᵀ) * D') := by
      intro P
      have hcPR : Commute (ℛ.op1 c D'ᴴ) (ℛ.op1 R (LC.pauli P)) :=
        ℛ.op1_commute hRc.symm _ _
      have hc_mid : Commute (ℛ.op1 c (D'ᴴ * (LC.pauli P)ᵀ * D')) (ℛ.bellAt R a) :=
        ℛ.op1_op2_commute hRa hRc.symm hac.symm _ _
      have hmid : ℛ.op1 c D'ᴴ * (ℛ.op1 R (LC.pauli P) * ℛ.op1 c (LC.pauli P)ᵀ) * ℛ.op1 c D' =
          ℛ.op1 R (LC.pauli P) * ℛ.op1 c (D'ᴴ * (LC.pauli P)ᵀ * D') := by
        rw [← Matrix.mul_assoc (ℛ.op1 c D'ᴴ), hcPR.eq, Matrix.mul_assoc,
          Matrix.mul_assoc (ℛ.op1 R (LC.pauli P)), ← ℛ.op1_mul, ← ℛ.op1_mul, Matrix.mul_assoc]
      rw [hmid]
      calc ℛ.bellAt R a * ℛ.op1 a H *
              (ℛ.op1 R (LC.pauli P) * ℛ.op1 c (D'ᴴ * (LC.pauli P)ᵀ * D')) * ℛ.bellAt R a
          = ℛ.bellAt R a * ℛ.op1 a H *
              (ℛ.op1 R (LC.pauli P) * (ℛ.op1 c (D'ᴴ * (LC.pauli P)ᵀ * D') * ℛ.bellAt R a)) := by
            simp only [Matrix.mul_assoc]
        _ = (ℛ.bellAt R a * ℛ.op1 a H * (ℛ.op1 R (LC.pauli P) * ℛ.bellAt R a)) *
              ℛ.op1 c (D'ᴴ * (LC.pauli P)ᵀ * D') := by
            rw [hc_mid.eq]; simp only [Matrix.mul_assoc]
        _ = (ℛ.bellAt R a * ℛ.op1 a (H * (LC.pauli P)ᵀ) * ℛ.bellAt R a) *
              ℛ.op1 c (D'ᴴ * (LC.pauli P)ᵀ * D') := by
            rw [ℛ.bell_transfer_left hRa, ← Matrix.mul_assoc (ℛ.bellAt R a * ℛ.op1 a H),
              Matrix.mul_assoc (ℛ.bellAt R a), ← ℛ.op1_mul]
        _ = ((H * (LC.pauli P)ᵀ).trace / 2 ^ k) • ℛ.bellAt R a *
              ℛ.op1 c (D'ᴴ * (LC.pauli P)ᵀ * D') := by
            rw [ℛ.bellAt_mul_op1_mul_bellAt_right hRa]
        _ = ((2 ^ k : ℂ)⁻¹ • ℛ.bellAt R a) *
              ℛ.op1 c (D'ᴴ * (((LC.pauli P)ᵀ * H).trace • (LC.pauli P)ᵀ) * D') := by
            rw [Matrix.trace_mul_comm H (LC.pauli P)ᵀ]
            simp only [Matrix.mul_smul, Matrix.smul_mul, ℛ.op1_smul, smul_smul, div_eq_inv_mul]
            rw [mul_comm]
    simp_rw [hterm]
    rw [← Matrix.mul_sum, ← ℛ.op1_sum]
    have hsum_pauli : ∑ P : LC.PIdx k, D'ᴴ * (((LC.pauli P)ᵀ * H).trace • (LC.pauli P)ᵀ) * D' =
        (2 ^ k : ℂ) • (D'ᴴ * H * D') := by
      simp_rw [LC.trace_transpose_smul_transpose]
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Matrix.smul_mul, ← Matrix.mul_smul]
      have hpa := LC.pauli_expand H
      have h2ne : (2 ^ k : ℂ) ≠ 0 := pow_ne_zero k (two_ne_zero : (2 : ℂ) ≠ 0)
      have hsum : ∑ P : LC.PIdx k, (LC.pauli P * H).trace • LC.pauli P = (2 ^ k : ℂ) • H := by
        calc ∑ P : LC.PIdx k, (LC.pauli P * H).trace • LC.pauli P
            = (2 ^ k : ℂ) • ((2 ^ k : ℂ)⁻¹ • ∑ P : LC.PIdx k, (LC.pauli P * H).trace • LC.pauli P) := by
              rw [smul_smul, mul_inv_cancel₀ h2ne, one_smul]
          _ = (2 ^ k : ℂ) • H := by rw [← hpa]
      rw [hsum, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsum_pauli, ℛ.op1_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero k (two_ne_zero : (2 : ℂ) ≠ 0)), one_smul]
  have hZZh : Z * Zᴴ = ((4 ^ k : ℂ)⁻¹ * (4 ^ k : ℂ)⁻¹) •
      (ℛ.bellAt R a * ℛ.op1 c (D'ᴴ * H * D') * (ℛ.bellAt F b * ℛ.op1 e 1)) := by
    rw [hZZh_split, hRpart, hFpart, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsq : ‖Z‖ ^ 2 ≤ (‖D‖ * ‖D'‖ / 4 ^ k) ^ 2 := by
    have hnorm_eq : ‖Z‖ ^ 2 = ‖Z * Zᴴ‖ := by
      have h1 := Matrix.l2_opNorm_conjTranspose_mul_self Zᴴ
      rw [conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, ← sq] at h1
      exact h1.symm
    rw [hnorm_eq, hZZh, norm_smul]
    have hsc : ‖((4 ^ k : ℂ)⁻¹ * (4 ^ k : ℂ)⁻¹)‖ = ((4 : ℝ) ^ k)⁻¹ * ((4 : ℝ) ^ k)⁻¹ := by
      simp [norm_inv, norm_pow]
    rw [hsc]
    have hmat1 : ‖ℛ.bellAt R a * ℛ.op1 c (D'ᴴ * H * D')‖ ≤ ‖D'ᴴ * H * D'‖ := by
      calc ‖ℛ.bellAt R a * ℛ.op1 c (D'ᴴ * H * D')‖
          ≤ ‖ℛ.bellAt R a‖ * ‖ℛ.op1 c (D'ᴴ * H * D')‖ := norm_mul_le _ _
        _ ≤ 1 * ‖D'ᴴ * H * D'‖ :=
            mul_le_mul (norm_bellAt_le_one ℛ hRa) (norm_op1_le ℛ c _) (norm_nonneg _) zero_le_one
        _ = ‖D'ᴴ * H * D'‖ := one_mul _
    have hmat2 : ‖ℛ.bellAt F b * ℛ.op1 e 1‖ ≤ 1 := by
      calc ‖ℛ.bellAt F b * ℛ.op1 e 1‖
          ≤ ‖ℛ.bellAt F b‖ * ‖ℛ.op1 e 1‖ := norm_mul_le _ _
        _ ≤ 1 * 1 :=
            mul_le_mul (norm_bellAt_le_one ℛ hFb) ((norm_op1_le ℛ e 1).trans norm_one_dat_le)
              (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hmat3 : ‖D'ᴴ * H * D'‖ ≤ ‖D‖ ^ 2 * ‖D'‖ ^ 2 := by
      have hH : ‖H‖ ≤ ‖D‖ ^ 2 := by
        calc ‖D * Dᴴ‖ ≤ ‖D‖ * ‖Dᴴ‖ := norm_mul_le _ _
          _ = ‖D‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose, sq]
      calc ‖D'ᴴ * H * D'‖
          ≤ ‖D'ᴴ * H‖ * ‖D'‖ := norm_mul_le _ _
        _ ≤ (‖D'ᴴ‖ * ‖H‖) * ‖D'‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (‖D'‖ * ‖D‖ ^ 2) * ‖D'‖ := by
            rw [Matrix.l2_opNorm_conjTranspose]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hH (norm_nonneg _)) (norm_nonneg _)
        _ = ‖D‖ ^ 2 * ‖D'‖ ^ 2 := by ring
    have hmat : ‖ℛ.bellAt R a * ℛ.op1 c (D'ᴴ * H * D') * (ℛ.bellAt F b * ℛ.op1 e 1)‖ ≤
        ‖D‖ ^ 2 * ‖D'‖ ^ 2 := by
      calc ‖ℛ.bellAt R a * ℛ.op1 c (D'ᴴ * H * D') * (ℛ.bellAt F b * ℛ.op1 e 1)‖
          ≤ ‖ℛ.bellAt R a * ℛ.op1 c (D'ᴴ * H * D')‖ * ‖ℛ.bellAt F b * ℛ.op1 e 1‖ :=
            norm_mul_le _ _
        _ ≤ ‖D'ᴴ * H * D'‖ * 1 := mul_le_mul hmat1 hmat2 (norm_nonneg _) (norm_nonneg _)
        _ = ‖D'ᴴ * H * D'‖ := mul_one _
        _ ≤ ‖D‖ ^ 2 * ‖D'‖ ^ 2 := hmat3
    calc ((4 : ℝ) ^ k)⁻¹ * ((4 : ℝ) ^ k)⁻¹ *
            ‖ℛ.bellAt R a * ℛ.op1 c (D'ᴴ * H * D') * (ℛ.bellAt F b * ℛ.op1 e 1)‖
        ≤ ((4 : ℝ) ^ k)⁻¹ * ((4 : ℝ) ^ k)⁻¹ * (‖D‖ ^ 2 * ‖D'‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmat (by positivity)
      _ = (‖D‖ * ‖D'‖ / 4 ^ k) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg Z) (by positivity)).1 hsq

/-! ### The stacks ([H17](1)) -/

/-- **The weighted stack** ([H17](1)): if the weights have normalized trace `Tr (D_s D_sᴴ)/n ≤ α`
and norm `‖D_s‖ ≤ β`, the stack of the extractions `X_s = Φ_{R u_s} Φ_{F v_s} (D_s)_{u_s}` over
the marks `s ∈ M` has squared norm at most `α + |M| β² / N`. -/
theorem stack_gram_le_weighted {ι : Type*} (M : Finset ι) {R F : TC.Addr L}
    (u v : ι → TC.Addr L) (D : ι → Matrix (TC.Dat k) (TC.Dat k) ℂ) {α β : ℝ}
    (hdiag : ∀ s ∈ M, [R, F, u s, v s].Nodup)
    (hoff : ∀ s ∈ M, ∀ t ∈ M, s ≠ t → [R, F, u s, v s, u t, v t].Nodup)
    (hα : 0 ≤ α) (hDα : ∀ s ∈ M, ((D s * (D s)ᴴ).trace / 2 ^ k).re ≤ α)
    (hDβ : ∀ s ∈ M, ‖D s‖ ≤ β) :
    ‖∑ s ∈ M, (bellExtract ℛ R F (u s) (v s) (D s))ᴴ * bellExtract ℛ R F (u s) (v s) (D s)‖ ≤
      α + (M.card : ℝ) * β ^ 2 / 4 ^ k := by
  classical
  refine block_schur_test M (fun s => bellExtract ℛ R F (u s) (v s) (D s)) (by positivity) ?_
  intro s hs
  rw [← Finset.add_sum_erase _ _ hs]
  have hdiag_le : ‖bellExtract ℛ R F (u s) (v s) (D s) *
      (bellExtract ℛ R F (u s) (v s) (D s))ᴴ‖ ≤ α := by
    obtain ⟨-, hRu, -, -, hFv, -⟩ := ne_of_nodup_four (hdiag s hs)
    rw [bellExtract_mul_conjTranspose_self ℛ (hdiag s hs), norm_smul]
    have htr_real : (D s * (D s)ᴴ).trace =
        (((∑ i : TC.Dat k, ∑ j : TC.Dat k, ‖D s i j‖ ^ 2) : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.ofReal_sum, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hsc_norm : ‖(D s * (D s)ᴴ).trace / 2 ^ k‖ = ((D s * (D s)ᴴ).trace / 2 ^ k).re := by
      rw [htr_real, show ((2 : ℂ) ^ k) = (((2 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_div, Complex.norm_real, Complex.ofReal_re,
        Real.norm_of_nonneg (by positivity)]
    have hprod_le : ‖ℛ.bellAt R (u s) * ℛ.bellAt F (v s)‖ ≤ 1 := by
      calc ‖ℛ.bellAt R (u s) * ℛ.bellAt F (v s)‖
          ≤ ‖ℛ.bellAt R (u s)‖ * ‖ℛ.bellAt F (v s)‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := by
            gcongr
            · exact norm_bellAt_le_one ℛ hRu
            · exact norm_bellAt_le_one ℛ hFv
        _ = 1 := one_mul 1
    calc ‖(D s * (D s)ᴴ).trace / 2 ^ k‖ * ‖ℛ.bellAt R (u s) * ℛ.bellAt F (v s)‖
        ≤ α * 1 := by
          rw [hsc_norm]
          exact mul_le_mul (hDα s hs) hprod_le (norm_nonneg _) hα
      _ = α := mul_one α
  have hoff_le : ∑ t ∈ M.erase s,
      ‖bellExtract ℛ R F (u s) (v s) (D s) * (bellExtract ℛ R F (u t) (v t) (D t))ᴴ‖ ≤
        (M.card : ℝ) * β ^ 2 / 4 ^ k := by
    calc ∑ t ∈ M.erase s,
            ‖bellExtract ℛ R F (u s) (v s) (D s) * (bellExtract ℛ R F (u t) (v t) (D t))ᴴ‖
        ≤ ∑ _t ∈ M.erase s, (β ^ 2 / 4 ^ k) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have htM : t ∈ M := Finset.mem_of_mem_erase ht
          have hst : s ≠ t := (Finset.ne_of_mem_erase ht).symm
          calc ‖bellExtract ℛ R F (u s) (v s) (D s) * (bellExtract ℛ R F (u t) (v t) (D t))ᴴ‖
              ≤ ‖D s‖ * ‖D t‖ / 4 ^ k :=
                norm_bellExtract_mul_conjTranspose_le ℛ (hoff s hs t htM hst) (D s) (D t)
            _ ≤ β * β / 4 ^ k :=
                div_le_div_of_nonneg_right
                  (mul_le_mul (hDβ s hs) (hDβ t htM) (norm_nonneg _)
                    ((norm_nonneg _).trans (hDβ s hs)))
                  (by positivity)
            _ = β ^ 2 / 4 ^ k := by ring
      _ = ((M.erase s).card : ℝ) * (β ^ 2 / 4 ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M.card : ℝ) * (β ^ 2 / 4 ^ k) := by
          have hc : ((M.erase s).card : ℝ) ≤ (M.card : ℝ) := by exact_mod_cast Finset.card_erase_le
          exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (M.card : ℝ) * β ^ 2 / 4 ^ k := by ring
  linarith

/-- **`stack_gram_le`** ([H17](1)): the stack of the Bell bras on `(R, u_s)` and `(F, v_s)` over
the marks `s ∈ M` has squared norm at most `1 + |M| / N`. -/
theorem stack_gram_le {ι : Type*} (M : Finset ι) {R F : TC.Addr L} (u v : ι → TC.Addr L)
    (hdiag : ∀ s ∈ M, [R, F, u s, v s].Nodup)
    (hoff : ∀ s ∈ M, ∀ t ∈ M, s ≠ t → [R, F, u s, v s, u t, v t].Nodup) :
    ‖∑ s ∈ M, ℛ.bellAt R (u s) * ℛ.bellAt F (v s)‖ ≤ 1 + (M.card : ℝ) / 4 ^ k := by
  have heq : ∑ s ∈ M, ℛ.bellAt R (u s) * ℛ.bellAt F (v s) =
      ∑ s ∈ M, (bellExtract ℛ R F (u s) (v s) 1)ᴴ * bellExtract ℛ R F (u s) (v s) 1 := by
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨hRF, hRu, hRv, hFu, hFv, huv⟩ := ne_of_nodup_four (hdiag s hs)
    have hc : Commute (ℛ.bellAt F (v s)) (ℛ.bellAt R (u s)) :=
      (ℛ.op2_commute_of_disjoint hRu hFv hRF hRv hFu.symm huv _ _).symm
    rw [bellExtract_one ℛ (hdiag s hs), conjTranspose_mul, (ℛ.bellAt_isHermitian hRu).eq,
      (ℛ.bellAt_isHermitian hFv).eq]
    symm
    calc (ℛ.bellAt F (v s) * ℛ.bellAt R (u s)) * (ℛ.bellAt R (u s) * ℛ.bellAt F (v s))
        = ℛ.bellAt F (v s) * (ℛ.bellAt R (u s) * ℛ.bellAt R (u s)) * ℛ.bellAt F (v s) := by
          simp only [Matrix.mul_assoc]
      _ = ℛ.bellAt F (v s) * ℛ.bellAt R (u s) * ℛ.bellAt F (v s) := by
          rw [ℛ.bellAt_mul_self hRu]
      _ = ℛ.bellAt R (u s) * (ℛ.bellAt F (v s) * ℛ.bellAt F (v s)) := by
          rw [hc.eq]; simp only [Matrix.mul_assoc]
      _ = ℛ.bellAt R (u s) * ℛ.bellAt F (v s) := by
          rw [ℛ.bellAt_mul_self hFv]
  rw [heq]
  have hbound := stack_gram_le_weighted ℛ M u v (fun _ => 1) hdiag hoff (α := 1) (β := 1)
    zero_le_one
    (fun _ _ => by
      rw [conjTranspose_one, Matrix.mul_one, Matrix.trace_one, TC.card_dat, Nat.cast_pow,
        Nat.cast_ofNat, div_self (pow_ne_zero k (two_ne_zero : (2 : ℂ) ≠ 0)), Complex.one_re])
    (fun _ _ => norm_one_dat_le)
  simpa using hbound

end Stack

end

end Indefinite.LApp
