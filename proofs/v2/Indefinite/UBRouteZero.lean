import Indefinite.UBRouteZeroLift

/-!
# Three-batch circuit, route 0: `Z_A` and first-program contractions (`UBRouteZero`)

Upper-bound track, wave 3.  Completes the route-0 projection calculation begun in
`UBRouteZeroLift`: after `UBRouteZeroLift.route_zero_after_alpha` contracts the fillers `(β, γ)`
and the `B` junk `(α, j')` via `PortData.port_projection`, this module contracts the second `A`
program's junk `(Z_A, i₂')` (`contract_ZA`, producing `W = Λ_A† U_A^ℰ`) and the first `A` program
`(ℐ¹, O¹, ℰ¹)` (`contract_first_program`, producing `T₁† p(X₁) T₁`), identifying the two `A`
program spaces to obtain `B jj * TC.krausOf (Mop d m' N' A) i` (`proj_route_zero`).

**Paper.**
* Section 4.2 (`sections/ports.tex`, `sec:simulation`, Theorem 5 `thm:ub-three-batch`, eq.
  `upper-M`): "The projection removes the first program by `T†` and the last batch inserts `J`.
  Hence in the overlap calculation the map `S = J T†` separates the corrections.  Write
  `W = Λ_A† U` and `I + Z = √G_B p(D)`.  The projected route is `V_B M`, where
  `M = E_B[(I + Z) W f(X) S p(X) T]`."
* Appendix G.3 (`sections/decoder.tex`, `app:two-programs`): "Equation (`port-projection`) for the
  middle batch leaves `V_B` times `E_B[√G_B p(D) (W₂ f(X₂) J₂)(T₁† p(X₁) T₁)]`.  Once we identify
  the two copies of the `A` program space, their product contains `S = J₂ T₁†`, giving (`upper-M`).
  The projected map on the two routes is therefore `|0⟩⟨0| ⊗ V_B M + |1⟩⟨1| ⊗ V_A V_B`, with
  selected environments ordered identically on both routes."

**Plan.**  Tier C outline, Part 5.5, row `UBRouteZero` ("`contract_ZA`,
`contract_first_program` (FLAG-21), `proj_route_zero`"; imports `UBRouteZeroLift`) and Part 5.13
(`UBRouteZero` split into `UBRouteZeroLift` and `UBRouteZero`).  Source plan
upper-bound outline: §1.2 (S9, C2, C3), §2.9 ((R2) steps 3–7, FLAG-8, FLAG-9, FLAG-21, FLAG-22)
and §5.2 module 26 (`contract_ZA`, `contract_first_program`, `proj_route_zero`).
Consumer: `UBThreeBatchTheorem` (which imports `UBRouteOne`, `UBRouteZero` and `UBProjection`).

## Conventions

* As in `UBRouteZeroLift`, this module does not import `UBRouteOne` (the DAG keeps route 1 and
  route 0 parallel until `UBThreeBatchTheorem`), so no top-level name here duplicates
  `UBRouteOne`'s `Ubig`, `kbij`, `lam`.  The LHS of `proj_route_zero` matches
  `UBRouteZeroLift.route_zero_after_alpha` verbatim and agrees definitionally with `UBRouteOne.Ubig`,
  `(UBRouteOne.kbij …).symm` and `UBRouteOne.lam` in `UBThreeBatchTheorem`.
* The slice `M_i = (⟨i| ⊗ 1) M` of `UBTwoProgInst.Mop` is `TC.krausOf (Mop d m' N' A) i`
  (`TC.sum_krausOf_conjTranspose_mul` pairs directly with `Mop_sub_stine_gram` in
  `UBThreeBatchTheorem.gram_defect`).
* All statements hold for every `d ≥ 1` (`[NeZero d]`) and every `m', N' : ℕ` (including `d = 1`,
  `m' = 0`, `N' = 0`).  No completeness hypothesis on `A` is needed; `proj_route_zero` assumes
  completeness of `B` only (via `route_zero_after_alpha`).

## Contents

* Contracted factors `r0TopW` (`√G_B p(D) · W f(X₂) J₂`), `r0BotT` (`T₁† p(X₁) T₁`) and the
  intermediate slice `r0AfterZA` (`E_B[r0TopW · r0Bot]` before contracting the first `A` program),
  with `r0AfterZA_apply`, `Mop_eq_expect_r0TopW_mul_r0BotT` and `krausOf_Mop_apply`;
* In `UBRouteZeroAux`: `junkMap_conjTranspose_mul_midLift` (`(Λ_A ⊗ 1)†` commutes past
  `√G_B p(D)`), `sum_star_junkVecZ_mul`, `contract_ZA_top` and `contract_first_program_bot`;
* **`contract_ZA`**: contracting `(zA, i₂')` against `λ_A*` on `r0ExpectSlice` yields `r0AfterZA`;
* **`contract_first_program`** (FLAG-21): contracting `(i1, o1, i₁)` against `(progCalls¹)*` on
  `r0AfterZA` yields `TC.krausOf (Mop d m' N' A) i`;
* **`proj_route_zero`**: combining `route_zero_after_alpha`, `contract_ZA` and
  `contract_first_program` to recover `B jj * TC.krausOf (Mop d m' N' A) i`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix QIT

namespace Indefinite.UB

noncomputable section

/-! ### Contracted route-0 factors (`r0TopW`, `r0BotT`, `r0AfterZA`) -/

section ContractedOps

variable (d m' N' : ℕ) [NeZero d] {I : Type} [Fintype I] [DecidableEq I]
  (A : I → CMatrix (Fin d))

/-- The top factor of `Mop_eq_sqrtGram_split` after contracting `(Z_A, i₂')` against `λ_A*`:
`√G_B p(D) · (W f(X₂) J₂)` on `(target × ℰ_sel) × ℐ^B ← target × ℐ^B` (UB plan §2.9 (R2)
steps 3–4). -/
def r0TopW :
    Matrix ((Fin d × I) × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ :=
  midLift I ((middleData d N').sqrtGram * cfc TC.pf (Dop d N')) *
    ((crossW m' A ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) *
      midLift (Fin (m' + 1) → I) (fXacc d m' N') *
      (crossJ m' A ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))))

/-- The bottom factor of `Mop_eq_sqrtGram_split` after contracting `(ℐ¹, O¹, ℰ¹)` against
`(progCalls¹)*`: `T₁† p(X₁) T₁` on `target × ℐ^B` (UB plan §2.9 (R2) step 5, FLAG-21). -/
def r0BotT :
    Matrix (Fin d × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ :=
  (crossT m' A ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d)))ᴴ *
    midLift (Fin (m' + 1) → I) (pXacc d m' N') *
    (crossT m' A ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d)))

/-- The `(i, a1)` slice of the route-0 expectation after contracting `(Z_A, i₂')` against `λ_A*`
(`contract_ZA`) and before contracting the first `A` program `a1 = (i1, o1, i₁)`
(`contract_first_program`). -/
def r0AfterZA (i : I) (a1 : R0ExtA1 d m' I) : CMatrix (Fin d) :=
  Matrix.of fun t' t =>
    ∑ x₁ : Fin (N' + 1) → Fin d, ∑ x₂ : Fin (N' + 1) → Fin d,
      (middleData d N').sigma x₂ x₁ *
        ∑ p₂ : Fin d × (Fin (N' + 1) → Fin d),
          r0TopW d m' N' A ((t', i), x₁) p₂ * r0Bot d m' N' A (p₂, a1) (t, x₂)

@[simp] theorem r0AfterZA_apply (i : I) (a1 : R0ExtA1 d m' I) (t' t : Fin d) :
    r0AfterZA d m' N' A i a1 t' t =
      ∑ x₁ : Fin (N' + 1) → Fin d, ∑ x₂ : Fin (N' + 1) → Fin d,
        (middleData d N').sigma x₂ x₁ *
          ∑ p₂ : Fin d × (Fin (N' + 1) → Fin d),
            r0TopW d m' N' A ((t', i), x₁) p₂ * r0Bot d m' N' A (p₂, a1) (t, x₂) :=
  rfl

/-- `Mop = E_B[r0TopW · r0BotT]` (Appendix G.3 form `Mop_eq_sqrtGram_split`, using `1 + Z =
√G_B p(D)` and identifying the two copies of `AReg d m' I`, FLAG-22). -/
theorem Mop_eq_expect_r0TopW_mul_r0BotT :
    Mop d m' N' A = (middleData d N').expect (r0TopW d m' N' A * r0BotT d m' N' A) :=
  Mop_eq_sqrtGram_split m' N' A

/-- Entry formula for the `i`-th slice `TC.krausOf (Mop d m' N' A) i` of `Mop`, expanded as
`E_B[r0TopW · r0BotT]`. -/
theorem krausOf_Mop_apply (i : I) (t' t : Fin d) :
    TC.krausOf (Mop d m' N' A) i t' t =
      ∑ x₁ : Fin (N' + 1) → Fin d, ∑ x₂ : Fin (N' + 1) → Fin d,
        (middleData d N').sigma x₂ x₁ *
          ∑ p₂ : Fin d × (Fin (N' + 1) → Fin d),
            r0TopW d m' N' A ((t', i), x₁) p₂ * r0BotT d m' N' A p₂ (t, x₂) := by
  rw [TC.krausOf_apply, Mop_eq_expect_r0TopW_mul_r0BotT, PortData.expect_apply]
  simp only [Matrix.mul_apply]

end ContractedOps

/-! ### Entrywise contraction helpers (`UBRouteZeroAux`) -/

namespace UBRouteZeroAux

/-- `(Λ_C ⊗ 1)†` commutes past an operator `F` on `(target, 𝒳)` lifted across `(Z_C, ℰ_sel, ℰ')`
(adjoint form of `UBCrossingA`'s `midLift_mul_junkMap_kron`; no completeness of `A` is needed).

Proof sketch.  Check entrywise at `((t', i), ξ')` and `(((t, z), (i₁, e₁)), ξ)` using
`Matrix.mul_apply`, `UBRouteZeroLiftAux.sum_kron_one_mul` / `sum_mul_kron_one`,
`PortData.junkMap_apply` and `midLift_apply`.  On both sides the sums collapse to a single term
giving `if i = i₁ then star (P.junkVecZ A z e₁) * F (t', ξ') (t, ξ) else 0` (up to `mul_comm`). -/
theorem junkMap_conjTranspose_mul_midLift {d m' : ℕ} (P : PortData d m')
    {I 𝒳 𝒳' : Type*} [Fintype I] [DecidableEq I]
    [Fintype 𝒳] [DecidableEq 𝒳] [Fintype 𝒳'] [DecidableEq 𝒳']
    (A : I → CMatrix (Fin d)) (F : Matrix (Fin d × 𝒳') (Fin d × 𝒳) ℂ) :
    (P.junkMap A ⊗ₖ (1 : Matrix 𝒳' 𝒳' ℂ))ᴴ *
        midLift (I × (Fin m' → I)) (midLift (ZC d m') F) =
      midLift I F * (P.junkMap A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))ᴴ := by
  ext ⟨⟨t', i⟩, ξ'⟩ ⟨⟨⟨t, z⟩, ⟨i₁, e₁⟩⟩, ξ⟩
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [Matrix.mul_apply, UBRouteZeroLiftAux.sum_kron_one_mul,
    Matrix.mul_apply, UBRouteZeroLiftAux.sum_mul_kron_one]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_eq_single t']
  · rw [Fintype.sum_eq_single z]
    · rw [Fintype.sum_prod_type, Fintype.sum_eq_single i]
      · rw [Fintype.sum_eq_single e₁]
        · rw [Fintype.sum_prod_type, Fintype.sum_eq_single t]
          · rw [Fintype.sum_eq_single i₁]
            · simp only [Matrix.conjTranspose_apply, PortData.junkMap_apply, midLift_apply,
                and_self, if_true]
              by_cases hi : i = i₁
              · subst hi
                simp only [if_true]
                ring
              · simp only [Prod.mk.injEq, hi, false_and, if_false, mul_zero, zero_mul]
            · intro i₂ hi₂
              simp only [Matrix.conjTranspose_apply, PortData.junkMap_apply,
                Ne.symm hi₂, and_false, if_false, star_zero, mul_zero]
          · intro t₁ ht₁
            refine Finset.sum_eq_zero fun i₂ _ => ?_
            simp only [Matrix.conjTranspose_apply, PortData.junkMap_apply,
              Ne.symm ht₁, false_and, if_false, star_zero, mul_zero]
        · intro e₂ he₂
          simp only [midLift_apply, Prod.mk.injEq, he₂, and_false, if_false, mul_zero]
      · intro i₂ hi₂
        refine Finset.sum_eq_zero fun e₂ _ => ?_
        simp only [Matrix.conjTranspose_apply, PortData.junkMap_apply,
          hi₂, and_false, if_false, star_zero, zero_mul]
    · intro z₁ hz₁
      refine Finset.sum_eq_zero fun ε₁ _ => ?_
      simp only [midLift_apply, hz₁, if_false, ite_self, mul_zero]
  · intro t₁ ht₁
    refine Finset.sum_eq_zero fun z₁ _ => Finset.sum_eq_zero fun ⟨i₂, e₂⟩ _ => ?_
    simp only [Matrix.conjTranspose_apply, PortData.junkMap_apply,
      ht₁, false_and, if_false, star_zero, zero_mul]

/-- Summing `(zA, i₂')` against `star (P.junkVecZ A zA i₂')` computes left multiplication by
`(P.junkMap A ⊗ₖ 1_𝒳)ᴴ`.

Proof sketch.  Expand the RHS with `Matrix.mul_apply`, `Matrix.conjTranspose_kronecker`,
`Matrix.conjTranspose_one`, `UBRouteZeroLiftAux.sum_kron_one_mul`, `Fintype.sum_prod_type` and
`PortData.junkMap_apply`; the delta conditions `t₁ = t'` and `i₁ = i` collapse the `Fin d` and
`I` sums, leaving `∑ zA, ∑ i₂', star (P.junkVecZ A zA i₂') * M (((t', zA), (i, i₂')), x) b`. -/
theorem sum_star_junkVecZ_mul {d m' : ℕ} (P : PortData d m')
    {I 𝒳 β : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒳] [DecidableEq 𝒳]
    (A : I → CMatrix (Fin d))
    (M : Matrix (((Fin d × ZC d m') × (I × (Fin m' → I))) × 𝒳) β ℂ)
    (t' : Fin d) (i : I) (x : 𝒳) (b : β) :
    ∑ zA : ZC d m', ∑ i₂' : Fin m' → I,
        star (P.junkVecZ A zA i₂') * M (((t', zA), (i, i₂')), x) b =
      ((P.junkMap A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))ᴴ * M) ((t', i), x) b := by
  symm
  rw [Matrix.mul_apply, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    UBRouteZeroLiftAux.sum_kron_one_mul, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_eq_single t']
  · refine Finset.sum_congr rfl fun zA _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single i]
    · refine Finset.sum_congr rfl fun i₂' _ => ?_
      simp only [Matrix.conjTranspose_apply, PortData.junkMap_apply, and_self, if_true]
    · intro i₁ hi₁
      refine Finset.sum_eq_zero fun i₂' _ => ?_
      simp only [Matrix.conjTranspose_apply, PortData.junkMap_apply, hi₁, and_false, if_false,
        star_zero, zero_mul]
  · intro t₁ ht₁
    refine Finset.sum_eq_zero fun zA _ => Finset.sum_eq_zero fun ⟨i₁, i₂'⟩ _ => ?_
    simp only [Matrix.conjTranspose_apply, PortData.junkMap_apply, ht₁, false_and, if_false,
      star_zero, zero_mul]

/-- Top-factor contraction over `(zA, i₂')`: contracting `(√G_B ⊗ 1) · r0Top` against `λ_A*` moves
`(Λ_A ⊗ 1)†` past `√G_B p(D)` and combines it with `U_A^ℰ ⊗ 1` into `W ⊗ 1`, yielding `r0TopW`.

Proof sketch.  Rewrite each summand with `sqrtGram_mul_r0Top_apply` and collapse the double sum
via `sum_star_junkVecZ_mul`.  Reassociate the matrix product so `((bellData d m').junkMap A ⊗ₖ 1)ᴴ`
meets `midLift (I × (Fin m' → I)) (midLift (ZC d m') _)`, push it past with
`junkMap_conjTranspose_mul_midLift`, combine
`((bellData d m').junkMap A ⊗ₖ 1)ᴴ * ((bellData d m').decoderEnv I ⊗ₖ 1) = crossW m' A ⊗ₖ 1`
(`Matrix.conjTranspose_kronecker`, `Matrix.mul_kronecker_mul`, `crossW`), and reassociate into
`r0TopW`. -/
theorem contract_ZA_top (d m' N' : ℕ) [NeZero d] {I : Type} [Fintype I] [DecidableEq I]
    (A : I → CMatrix (Fin d)) (t' : Fin d) (i : I) (x₁ : Fin (N' + 1) → Fin d)
    (p₂ : Fin d × (Fin (N' + 1) → Fin d)) :
    ∑ zA : ZC d m', ∑ i₂' : Fin m' → I,
        star ((bellData d m').junkVecZ A zA i₂') *
        (((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (R0ExtA2 d m' I))) * r0Top d m' N' A)
          ((t', x₁), R0ExtA2.mk zA i i₂') p₂ =
      r0TopW d m' N' A ((t', i), x₁) p₂ := by
  simp_rw [sqrtGram_mul_r0Top_apply, R0ExtA2.zA_mk, R0ExtA2.i_mk, R0ExtA2.e2'_mk]
  rw [sum_star_junkVecZ_mul]
  simp only [r0TopW, ← Matrix.mul_assoc]
  rw [junkMap_conjTranspose_mul_midLift]
  have hW : ((bellData d m').junkMap A ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d)))ᴴ *
        ((bellData d m').decoderEnv I ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) =
      crossW m' A ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d)) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, crossW]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((bellData d m').junkMap A ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d)))ᴴ,
    hW]

/-- Bottom-factor contraction over `(i1, o1, i₁)` (FLAG-21): contracting `r0Bot = p(X₁) T₁` against
`(progCalls¹)*` applies `(T₁ ⊗ 1)†` on the left, yielding `r0BotT = T₁† p(X₁) T₁`.

Proof sketch.  Rewrite `r0BotT` as `(crossT m' A ⊗ₖ 1)ᴴ * r0BotRaw d m' N' A` (`r0BotRaw`,
`Matrix.mul_assoc`) and expand at `(p₂, (t, x₂))` with `Matrix.mul_apply`,
`Matrix.conjTranspose_kronecker`, `Matrix.conjTranspose_one` and
`UBRouteZeroLiftAux.sum_kron_one_mul`.  Expand the sum over `AReg d m' I` into `(t', i1, o1, i₁)`
using `crossT` and `PortData.progT_apply`: the indicator `t' = p₂.1` collapses `t'` to `p₂.1`,
matching `r0Bot_apply`. -/
theorem contract_first_program_bot (d m' N' : ℕ) [NeZero d] {I : Type} [Fintype I] [DecidableEq I]
    (A : I → CMatrix (Fin d)) (p₂ : Fin d × (Fin (N' + 1) → Fin d))
    (t : Fin d) (x₂ : Fin (N' + 1) → Fin d) :
    ∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d, ∑ i₁ : Fin (m' + 1) → I,
        star (progCalls (bellData d m').rt A i1 o1 i₁) *
        r0Bot d m' N' A (p₂, R0ExtA1.mk i1 o1 i₁) (t, x₂) =
      r0BotT d m' N' A p₂ (t, x₂) := by
  rcases p₂ with ⟨t₂, x₁⟩
  symm
  have hr : r0BotT d m' N' A =
      (crossT m' A ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d)))ᴴ * r0BotRaw d m' N' A := by
    simp only [r0BotT, r0BotRaw, Matrix.mul_assoc]
  rw [hr, Matrix.mul_apply, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    UBRouteZeroLiftAux.sum_kron_one_mul, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fintype.sum_eq_single t₂]
  · refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun o1 _ =>
      Finset.sum_congr rfl fun i₁ _ => ?_
    simp only [Matrix.conjTranspose_apply, crossT, PortData.progT_apply, if_true,
      r0Bot_apply, R0ExtA1.i1_mk, R0ExtA1.o1_mk, R0ExtA1.e1_mk]
  · intro t' ht'
    refine Finset.sum_eq_zero fun i1 _ => Finset.sum_eq_zero fun o1 _ =>
      Finset.sum_eq_zero fun i₁ _ => ?_
    simp only [Matrix.conjTranspose_apply, crossT, PortData.progT_apply, ht', if_false,
      star_zero, zero_mul]

end UBRouteZeroAux

/-! ### `Z_A` contraction, first-program contraction and `proj_route_zero` (UB plan §2.9 (R2)) -/

/-- **`Z_A` contraction** (UB plan §2.9 (R2) steps 3–4, module 26 `contract_ZA`): contracting the
second `A` program's decoded junk `(zA, i₂')` against `λ_A*` replaces `U_A^ℰ` by `W = Λ_A† U_A^ℰ`
inside `r0ExpectSlice`, leaving `r0AfterZA`.  No completeness of `A` is needed.

Proof sketch.  Check entrywise at `(t', t)`.  Expand `r0ExpectSlice_apply`, distribute
`star (junkVecZ A zA i₂')` and swap the `(zA, i₂')` sums inside `∑ x₁, ∑ x₂, sigma x₂ x₁ * ∑ p₂`,
factoring `r0Bot (p₂, a1) (t, x₂)` out of the `(zA, i₂')` sum, and apply
`UBRouteZeroAux.contract_ZA_top`. -/
theorem contract_ZA (d m' N' : ℕ) [NeZero d] {I : Type} [Fintype I] [DecidableEq I]
    (A : I → CMatrix (Fin d)) (i : I) (a1 : R0ExtA1 d m' I) :
    ∑ zA : ZC d m', ∑ i₂' : Fin m' → I,
        star ((bellData d m').junkVecZ A zA i₂') •
        r0ExpectSlice d m' N' A (R0ExtA2.mk zA i i₂') a1 =
      r0AfterZA d m' N' A i a1 := by
  ext t' t
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, r0ExpectSlice_apply, r0AfterZA_apply]
  let G : (ZC d m' × (Fin m' → I)) → (Fin (N' + 1) → Fin d) → (Fin (N' + 1) → Fin d) →
      (Fin d × (Fin (N' + 1) → Fin d)) → ℂ := fun p x₁ x₂ p₂ =>
    (middleData d N').sigma x₂ x₁ *
      ((star ((bellData d m').junkVecZ A p.1 p.2) *
          (((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (R0ExtA2 d m' I))) * r0Top d m' N' A)
            ((t', x₁), R0ExtA2.mk p.1 i p.2) p₂) *
        r0Bot d m' N' A (p₂, a1) (t, x₂))
  calc ∑ zA : ZC d m', ∑ i₂' : Fin m' → I,
          star ((bellData d m').junkVecZ A zA i₂') *
            ∑ x₁, ∑ x₂, (middleData d N').sigma x₂ x₁ *
              ∑ p₂, (((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (R0ExtA2 d m' I))) *
                  r0Top d m' N' A) ((t', x₁), R0ExtA2.mk zA i i₂') p₂ *
                r0Bot d m' N' A (p₂, a1) (t, x₂)
      = ∑ p : ZC d m' × (Fin m' → I), ∑ x₁, ∑ x₂, ∑ p₂, G p x₁ x₂ p₂ := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun zA _ => Finset.sum_congr rfl fun i₂' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [← mul_assoc, mul_comm (star _), mul_assoc, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₂ _ => by simp only [G]; ring
    _ = ∑ x₁, ∑ x₂, ∑ p₂, ∑ p : ZC d m' × (Fin m' → I), G p x₁ x₂ p₂ := by
          trans ∑ x₁, ∑ p, ∑ x₂, ∑ p₂, G p x₁ x₂ p₂
          · exact Finset.sum_comm
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          trans ∑ x₂, ∑ p, ∑ p₂, G p x₁ x₂ p₂
          · exact Finset.sum_comm
          refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₂ _ => ?_
          simp only [G, ← Finset.mul_sum, ← Finset.sum_mul, Fintype.sum_prod_type]
          rw [UBRouteZeroAux.contract_ZA_top]

/-- **First-program contraction** (UB plan §2.9 (R2) steps 5–6, FLAG-21, FLAG-22, module 26
`contract_first_program`): contracting the first `A` program `(i1, o1, i₁)` against `(progCalls¹)*`
on `r0AfterZA` produces `T₁† p(X₁) T₁` and recovers the `i`-th slice `TC.krausOf (Mop d m' N' A) i`
of `M = E_B[(1 + Z) W f(X) S p(X) T]`.  No completeness of `A` is needed.

Proof sketch.  Check entrywise at `(t', t)`.  Expand `r0AfterZA_apply`, distribute
`star (progCalls (bellData d m').rt A i1 o1 i₁)` and swap the `(i1, o1, i₁)` sums inside
`∑ x₁, ∑ x₂, sigma x₂ x₁ * ∑ p₂`, factoring `r0TopW ((t', i), x₁) p₂` out of the `(i1, o1, i₁)`
sum, and apply `UBRouteZeroAux.contract_first_program_bot` together with `krausOf_Mop_apply`. -/
theorem contract_first_program (d m' N' : ℕ) [NeZero d] {I : Type} [Fintype I] [DecidableEq I]
    (A : I → CMatrix (Fin d)) (i : I) :
    ∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d, ∑ i₁ : Fin (m' + 1) → I,
        star (progCalls (bellData d m').rt A i1 o1 i₁) •
        r0AfterZA d m' N' A i (R0ExtA1.mk i1 o1 i₁) =
      TC.krausOf (Mop d m' N' A) i := by
  ext t' t
  rw [krausOf_Mop_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, r0AfterZA_apply]
  let G : R0ExtA1 d m' I → (Fin (N' + 1) → Fin d) → (Fin (N' + 1) → Fin d) →
      (Fin d × (Fin (N' + 1) → Fin d)) → ℂ := fun a1 x₁ x₂ p₂ =>
    (middleData d N').sigma x₂ x₁ *
      (r0TopW d m' N' A ((t', i), x₁) p₂ *
        (star (progCalls (bellData d m').rt A a1.i1 a1.o1 a1.e1) *
          r0Bot d m' N' A (p₂, a1) (t, x₂)))
  calc ∑ i1, ∑ o1, ∑ i₁,
          star (progCalls (bellData d m').rt A i1 o1 i₁) *
            ∑ x₁, ∑ x₂, (middleData d N').sigma x₂ x₁ *
              ∑ p₂, r0TopW d m' N' A ((t', i), x₁) p₂ *
                r0Bot d m' N' A (p₂, R0ExtA1.mk i1 o1 i₁) (t, x₂)
      = ∑ a1 : R0ExtA1 d m' I, ∑ x₁, ∑ x₂, ∑ p₂, G a1 x₁ x₂ p₂ := by
          rw [R0ExtA1.sum_eq]
          refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun o1 _ =>
            Finset.sum_congr rfl fun i₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [← mul_assoc, mul_comm (star _), mul_assoc, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₂ _ => by
            simp only [G, R0ExtA1.i1_mk, R0ExtA1.o1_mk, R0ExtA1.e1_mk]
            ring
    _ = ∑ x₁, ∑ x₂, ∑ p₂, ∑ a1 : R0ExtA1 d m' I, G a1 x₁ x₂ p₂ := by
          trans ∑ x₁, ∑ a1, ∑ x₂, ∑ p₂, G a1 x₁ x₂ p₂
          · exact Finset.sum_comm
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          trans ∑ x₂, ∑ a1, ∑ p₂, G a1 x₁ x₂ p₂
          · exact Finset.sum_comm
          refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₂ _ => ?_
          simp only [G, ← Finset.mul_sum, R0ExtA1.sum_eq,
            R0ExtA1.i1_mk, R0ExtA1.o1_mk, R0ExtA1.e1_mk]
          rw [UBRouteZeroAux.contract_first_program_bot]

/-- **Route 0, projected** (Section 4.2 eq. `upper-M`, Appendix G.3, UB plan §2.9 (R2) and
module 26 `proj_route_zero`): projecting branch `c = 0` of the three-batch circuit onto `lam`
at selected environments `(i, jj)` equals `B jj * TC.krausOf (Mop d m' N' A) i`.

The LHS agrees definitionally with
`∑ u : Ubig d m' N' I J, star (lam d m' N' A B u) • K0 d m' N' A B ((kbij d m' N' I J).symm (u, (i, jj)))`
in `UBThreeBatchTheorem`. -/
theorem proj_route_zero (d m' N' : ℕ) [NeZero d] {I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hB : ∑ j, (B j)ᴴ * B j = 1) (i : I) (jj : J) :
    ∑ u : (Fin (m' + 1) → I) × (Fin N' → J) × (Fin m' → I) × TBJunk d m' N',
        star (if u.2.2.2.beta = z0 d N' ∧ u.2.2.2.gamma = blank d N' then
          progCalls (bellData d m').rt A u.2.2.2.i1 u.2.2.2.o1 u.1 *
            (bellData d m').junkVecZ A u.2.2.2.zA u.2.2.1 *
            (middleData d N').junkVecZ B u.2.2.2.alpha u.2.1
        else 0) •
        K0 d m' N' A B
          (u.1, Fin.insertNth (zcSlot u.2.2.2.alpha) jj u.2.1,
            Fin.insertNth (zcSlot u.2.2.2.zA) i u.2.2.1, u.2.2.2) =
      B jj * TC.krausOf (Mop d m' N' A) i := by
  rw [route_zero_after_alpha d m' N' A B hB i jj]
  congr 1
  let G : (ZC d m' × (Fin m' → I)) → R0ExtA1 d m' I → CMatrix (Fin d) := fun p a1 =>
    (star (progCalls (bellData d m').rt A a1.i1 a1.o1 a1.e1) *
      star ((bellData d m').junkVecZ A p.1 p.2)) •
    r0ExpectSlice d m' N' A (R0ExtA2.mk p.1 i p.2) a1
  have hswap :
      ∑ zA : ZC d m', ∑ i₂' : Fin m' → I,
        ∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d, ∑ i₁ : Fin (m' + 1) → I,
          (star (progCalls (bellData d m').rt A i1 o1 i₁) *
            star ((bellData d m').junkVecZ A zA i₂')) •
          r0ExpectSlice d m' N' A (R0ExtA2.mk zA i i₂') (R0ExtA1.mk i1 o1 i₁) =
        ∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d, ∑ i₁ : Fin (m' + 1) → I,
          star (progCalls (bellData d m').rt A i1 o1 i₁) •
            ∑ zA : ZC d m', ∑ i₂' : Fin m' → I,
              star ((bellData d m').junkVecZ A zA i₂') •
              r0ExpectSlice d m' N' A (R0ExtA2.mk zA i i₂') (R0ExtA1.mk i1 o1 i₁) := by
    calc _ = ∑ p : ZC d m' × (Fin m' → I), ∑ a1 : R0ExtA1 d m' I, G p a1 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun zA _ => Finset.sum_congr rfl fun i₂' _ => ?_
            rw [R0ExtA1.sum_eq]
            rfl
      _ = ∑ a1 : R0ExtA1 d m' I, ∑ p : ZC d m' × (Fin m' → I), G p a1 := Finset.sum_comm
      _ = _ := by
            rw [R0ExtA1.sum_eq]
            refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun o1 _ =>
              Finset.sum_congr rfl fun i₁ _ => ?_
            rw [Fintype.sum_prod_type, Finset.smul_sum]
            refine Finset.sum_congr rfl fun zA _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i₂' _ => ?_
            simp only [G, R0ExtA1.i1_mk, R0ExtA1.o1_mk, R0ExtA1.e1_mk, mul_smul]
  rw [hswap]
  simp_rw [contract_ZA]
  exact contract_first_program d m' N' A i

end

end Indefinite.UB
