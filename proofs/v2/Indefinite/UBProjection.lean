import Indefinite.TCOpNorm
import Indefinite.TCKraus
import Indefinite.TCDiamondOps

/-!
# The projection lemma and the pure-state reduction (`UBProjection`)

Upper-bound track, wave 2.

**Plan.**  Tier C outline, Part 5.5, row `UBProjection` ("projection lemma PL (Kraus
defect `δ` ⇒ half diamond `≤ 2δ`); pure-state reduction (FLAG-13)"), resolution R17 (the shared
diamond operations are in `TCDiamondOps`; this module keeps the projection lemma and the
pure-state reduction, which only the upper bound uses) and gap X18.  Source plan
upper-bound outline: §1.3 (statement PL), §2.0 G10 (its proof, steps 1–8), §2.9 (assembly of
Theorem 5), §2.10 (the one-`A` circuit, L9), FLAG-13 (the remainder needs a case split) and
Part 5, module 6.  Renames: the UB plan's `UBOpNorm` is `TCOpNorm` and `UBKrausCalc` is
`TCKraus`.

**Paper.**  Section 4 (`sections/ports.tex`, `sec:simulation`), end of the proof of Theorem 5
(`thm:ub-three-batch`) in Section 4.3 "Why the errors multiply": for a pure input with a
reference, the projected vector is `δ = ‖M − V‖`-close to the ideal switch vector, so the outer
products differ by at most `2δ` in trace norm, the remaining vector has squared norm at most
`2δ`, its cross terms vanish on the unused registers, and the half diamond error is at most `2δ`.
The same step closes the estimate of the one-`A` circuit (Section 4.1, `sec:late-input`), which
Theorem 6 (Section 4.4, `thm:separate`) uses for small budgets of `A`.

**The projection lemma (PL).**  Finite `a`, `b` with `a` nonempty; Kraus families
`K : α → Matrix b a ℂ` and `S : β → Matrix b a ℂ` of channels `Φ` and `Ψ`; a bijection
`e : α ≃ 𝒰 × β` (the index `u : 𝒰` labels the unused registers); `lam : 𝒰 → ℂ` with
`Σ_u |lam u|² = 1`; `δ ≥ 0`.  Put `M_j := Σ_u conj(lam u) K_{e⁻¹(u,j)}` (`projKraus`).  If
`Σ_j (M_j − S_j)ᴴ (M_j − S_j) ≤ δ² · 1`, then `Δ◇(Φ, Ψ) ≤ 2δ` (`projection_bound`).

## Contents

* `projKraus K e lam j = Σ_u conj(lam u) • K (e.symm (u, j))`, the projected Kraus operators
  `M_j`, and `projRem K e lam (u, j) = K (e.symm (u, j)) − lam u • M_j`, the remainder `Y`
  (G10, step 3).  `kraus_eq_smul_projKraus_add_projRem`: `K = lam u • M_j + Y`.
  `sum_star_smul_projRem`: `Σ_u conj(lam u) • Y_{(u,j)} = 0`.  `projKraus_kron_one`,
  `projRem_kron_one`: both constructions commute with `· ⊗ₖ 1_R`.
* `ofKraus_proj_add_rem`, `gram_proj_add_rem`: the cross terms vanish (G10, step 4), as an
  identity of Kraus maps and of Gram sums.
* `traceNorm_rankOne_le`, `traceNorm_pure_sub_le`: `‖|x⟩⟨y|‖₁ ≤ ‖x‖ ‖y‖` and
  `‖|x⟩⟨x| − |z⟩⟨z|‖₁ ≤ ‖x − z‖ (‖x‖ + ‖z‖)` (G10, step 6).
* `traceNorm_split_le`: the vector estimate of G10, steps 6–8, with the case split of FLAG-13.
* `pure_projection_bound`: PL on one pure, possibly unnormalized, input `v` with any reference
  `R`: `‖(Φ ⊗ id_R)|v⟩⟨v| − (Ψ ⊗ id_R)|v⟩⟨v|‖₁ ≤ 4δ ‖v‖²` (G10, steps 2–8).
* `state_purification`: every state is `Σ_k |v_k⟩⟨v_k|` with `Σ_k ‖v_k‖² = 1` (G10, step 1).
* `projection_bound`: PL.
* In `UBProjectionAux` (proof route): `stack` (a family of vectors as one vector),
  `ofKraus_rankOne`, `sum_rankOne_eq_partialTraceB`, `traceNorm_sum_rankOne`,
  `sum_norm_sq_kron_mulVec` and the scalar inequality `remainder_le` (FLAG-13).  Further proof
  helpers: the one-index expansions `conj_expand`, `gram_expand` and their sums over the unused
  registers `sum_conj_expand`, `sum_gram_expand` (step 4); `partialTraceB_sub`,
  `sum_kronecker_one`, `sub_kronecker_one`, `re_star_dotProduct_self`, the norms of stacked
  vectors `norm_toLp_stack_sq`, `norm_toLp_stack_sub_sq`, and the scalar bookkeeping of
  steps 6–8, `split_scalar`.

## Use

* `UBThreeBatchTheorem` (Theorem 5): `K` the Kraus family of the three-batch circuit,
  `S q = switchKrausFull (A q.1) (B q.2)` (for `fullSwitchChannel` the hypothesis `hΨ` is `rfl`),
  `e = kbij`, `lam = lam A B` (`hlam` is `UBRouteOne.lam_norm`, `projKraus` is computed by
  `UBRouteOne.proj_route_one`) and `δ = 3770 a_A a_B²` from `gram_defect`.
* `UBOneA`: the same lemma with `δ = (25/6) a_B²`.
* A bound stated with a real scalar, `X ≤ r • 1`, is the hypothesis `h` after
  `Complex.coe_smul`.

## Deviations from the UB plan

1. Step 1 of G10 stacks the columns `v_k` of `√ω` into one unit vector with a larger reference
   and traces out `k`.  Here `state_purification` states the decomposition
   `ω = Σ_k |v_k⟩⟨v_k|`, `Σ_k ‖v_k‖² = 1` itself (the `v_k` are the slices of that purification),
   and `projection_bound` is meant to use the linearity of `Φ ⊗ id` and the triangle inequality
   of the trace norm (QIT `traceNorm_sum_le_sum_traceNorm`) in place of the partial-trace
   contraction.  So `pure_projection_bound` is stated for every vector `v`, homogeneously
   (`≤ 4δ Σ_p |v_p|²`), not only for unit vectors.
2. `projection_bound` has no completeness hypotheses `hK hS`: they follow from `hΦ` and `hΨ`
   (`TC.kraus_complete_of_map`).  `pure_projection_bound`, which has no channels, keeps them.
3. Steps 4 and 6–8 of G10 are the named lemmas `ofKraus_proj_add_rem`, `gram_proj_add_rem` and
   `traceNorm_split_le`.

## Conventions

* Euclidean norms of vectors `x : m → ℂ` are written `‖(WithLp.toLp 2 x : EuclideanSpace ℂ m)‖`
  or `∑ i, ‖x i‖ ^ 2`, never `‖x‖` (the sup norm).  Loewner bounds read
  `A ≤ ((c : ℝ) : ℂ) • 1` (scoped `MatrixOrder`), as in `TCOpNorm`.
* `|x⟩⟨y|` is `vecMulVec x (star y)`.  `MatrixMap.ofKraus K X = ∑ k, K k * X * (K k)ᴴ`
  (`TC.ofKraus_apply`), and `Φ ⊗ id_R` has the Kraus family `K k ⊗ₖ 1`
  (`TC.prod_id_map_ofKraus`).
* `lam` is the plan's `λ`, and `𝒰` its index type.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.UB

noncomputable section

/-! ### Projected and remainder Kraus operators (G10, steps 2–3) -/

section Projection

variable {a b α β 𝒰 : Type*} [Fintype 𝒰]

/-- The projected Kraus operators of the projection lemma (UB plan §1.3, PL):
`M_j = Σ_u conj(λ_u) K_{e⁻¹(u, j)}`. -/
def projKraus (K : α → Matrix b a ℂ) (e : α ≃ 𝒰 × β) (lam : 𝒰 → ℂ) (j : β) : Matrix b a ℂ :=
  ∑ u, star (lam u) • K (e.symm (u, j))

/-- The remainder Kraus operators (UB plan G10, step 3): `Y_{(u,j)} = K_{e⁻¹(u,j)} − λ_u M_j`. -/
def projRem (K : α → Matrix b a ℂ) (e : α ≃ 𝒰 × β) (lam : 𝒰 → ℂ) (p : 𝒰 × β) :
    Matrix b a ℂ :=
  K (e.symm p) - lam p.1 • projKraus K e lam p.2

theorem projKraus_apply (K : α → Matrix b a ℂ) (e : α ≃ 𝒰 × β) (lam : 𝒰 → ℂ) (j : β) :
    projKraus K e lam j = ∑ u, star (lam u) • K (e.symm (u, j)) :=
  rfl

theorem projRem_apply (K : α → Matrix b a ℂ) (e : α ≃ 𝒰 × β) (lam : 𝒰 → ℂ) (u : 𝒰) (j : β) :
    projRem K e lam (u, j) = K (e.symm (u, j)) - lam u • projKraus K e lam j :=
  rfl

/-- Every Kraus operator splits as `K_{e⁻¹(u,j)} = λ_u M_j + Y_{(u,j)}` (G10, step 3). -/
theorem kraus_eq_smul_projKraus_add_projRem (K : α → Matrix b a ℂ) (e : α ≃ 𝒰 × β)
    (lam : 𝒰 → ℂ) (u : 𝒰) (j : β) :
    K (e.symm (u, j)) = lam u • projKraus K e lam j + projRem K e lam (u, j) := by
  rw [projRem_apply]
  abel

/-- The remainder is orthogonal to `λ` on the unused registers (G10, step 3):
`Σ_u conj(λ_u) Y_{(u,j)} = 0` for every `j`.  This is where `Σ_u |λ_u|² = 1` enters. -/
theorem sum_star_smul_projRem (K : α → Matrix b a ℂ) (e : α ≃ 𝒰 × β) (lam : 𝒰 → ℂ)
    (hlam : ∑ u, ‖lam u‖ ^ 2 = 1) (j : β) :
    ∑ u, star (lam u) • projRem K e lam (u, j) = 0 := by
  have h1 : ∑ u, star (lam u) * lam u = 1 := by
    have h2 : ∀ u, star (lam u) * lam u = ((‖lam u‖ ^ 2 : ℝ) : ℂ) := fun u => by
      rw [Complex.ofReal_pow, ← starRingEnd_apply, Complex.conj_mul']
    rw [Finset.sum_congr rfl fun u _ => h2 u, ← Complex.ofReal_sum, hlam, Complex.ofReal_one]
  have hsplit : ∀ u, star (lam u) • projRem K e lam (u, j) =
      star (lam u) • K (e.symm (u, j)) - (star (lam u) * lam u) • projKraus K e lam j :=
    fun u => by rw [projRem_apply, smul_sub, smul_smul]
  rw [Finset.sum_congr rfl fun u _ => hsplit u, Finset.sum_sub_distrib, ← Finset.sum_smul, h1,
    one_smul]
  exact sub_self _

/-- The projected operators of `K ⊗ 1_R` are `M_j ⊗ 1_R` (the reference of G10, step 2). -/
theorem projKraus_kron_one {R : Type*} [DecidableEq R] (K : α → Matrix b a ℂ) (e : α ≃ 𝒰 × β)
    (lam : 𝒰 → ℂ) (j : β) :
    projKraus (fun k => K k ⊗ₖ (1 : CMatrix R)) e lam j =
      projKraus K e lam j ⊗ₖ (1 : CMatrix R) := by
  ext ⟨i, r⟩ ⟨i', r'⟩
  simp only [projKraus, Matrix.sum_apply, Matrix.smul_apply, Matrix.kronecker_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

/-- The remainder operators of `K ⊗ 1_R` are `Y_p ⊗ 1_R`. -/
theorem projRem_kron_one {R : Type*} [DecidableEq R] (K : α → Matrix b a ℂ) (e : α ≃ 𝒰 × β)
    (lam : 𝒰 → ℂ) (p : 𝒰 × β) :
    projRem (fun k => K k ⊗ₖ (1 : CMatrix R)) e lam p =
      projRem K e lam p ⊗ₖ (1 : CMatrix R) := by
  ext ⟨i, r⟩ ⟨i', r'⟩
  simp only [projRem, projKraus_kron_one, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.kronecker_apply, smul_eq_mul]
  ring

end Projection

/-! ### Helpers for the cross terms (G10, step 4) -/

namespace UBProjectionAux

/-- `Σ_u conj(λ_u) λ_u = 1` from `Σ_u |λ_u|² = 1`. -/
theorem sum_star_mul_eq_one {𝒰 : Type*} [Fintype 𝒰] (lam : 𝒰 → ℂ)
    (hlam : ∑ u, ‖lam u‖ ^ 2 = 1) : ∑ u, star (lam u) * lam u = 1 := by
  have h2 : ∀ u, star (lam u) * lam u = ((‖lam u‖ ^ 2 : ℝ) : ℂ) := fun u => by
    rw [Complex.ofReal_pow, ← starRingEnd_apply, Complex.conj_mul']
  rw [Finset.sum_congr rfl fun u _ => h2 u, ← Complex.ofReal_sum, hlam, Complex.ofReal_one]

/-- `Σ_u λ_u conj(λ_u) = 1` from `Σ_u |λ_u|² = 1`. -/
theorem sum_mul_star_eq_one {𝒰 : Type*} [Fintype 𝒰] (lam : 𝒰 → ℂ)
    (hlam : ∑ u, ‖lam u‖ ^ 2 = 1) : ∑ u, lam u * star (lam u) = 1 :=
  calc ∑ u, lam u * star (lam u) = ∑ u, star (lam u) * lam u :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = 1 := sum_star_mul_eq_one lam hlam

/-- One term of a Kraus map, expanded along `K = l • M + Y`. -/
theorem conj_expand {a b : Type*} [Fintype a] (l : ℂ) (M Y : Matrix b a ℂ)
    (X : Matrix a a ℂ) :
    (l • M + Y) * X * (l • M + Y)ᴴ =
      (l * star l) • (M * X * Mᴴ) + M * X * (star l • Y)ᴴ + (star l • Y) * X * Mᴴ +
        Y * X * Yᴴ := by
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, star_star,
    mul_comm (star l) l]
  abel

/-- One term of a Gram sum, expanded along `K = l • M + Y`. -/
theorem gram_expand {a b : Type*} [Fintype b] (l : ℂ) (M Y : Matrix b a ℂ) :
    (l • M + Y)ᴴ * (l • M + Y) =
      (star l * l) • (Mᴴ * M) + Mᴴ * (star l • Y) + (star l • Y)ᴴ * M + Yᴴ * Y := by
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, star_star,
    mul_comm (star l) l]
  abel

/-- The cross terms vanish in a Kraus map (G10, step 4), for one value of the used index. -/
theorem sum_conj_expand {a b 𝒰 : Type*} [Fintype a] [Fintype 𝒰] (lam : 𝒰 → ℂ)
    (h1 : ∑ u, lam u * star (lam u) = 1) (M : Matrix b a ℂ) (Y : 𝒰 → Matrix b a ℂ)
    (hY : ∑ u, star (lam u) • Y u = 0) (X : Matrix a a ℂ) :
    ∑ u, (lam u • M + Y u) * X * (lam u • M + Y u)ᴴ = M * X * Mᴴ + ∑ u, Y u * X * (Y u)ᴴ :=
  calc ∑ u, (lam u • M + Y u) * X * (lam u • M + Y u)ᴴ
      = ∑ u, ((lam u * star (lam u)) • (M * X * Mᴴ) + M * X * (star (lam u) • Y u)ᴴ +
          (star (lam u) • Y u) * X * Mᴴ + Y u * X * (Y u)ᴴ) :=
        Finset.sum_congr rfl fun u _ => conj_expand (lam u) M (Y u) X
    _ = (∑ u, lam u * star (lam u)) • (M * X * Mᴴ) + M * X * (∑ u, star (lam u) • Y u)ᴴ +
          (∑ u, star (lam u) • Y u) * X * Mᴴ + ∑ u, Y u * X * (Y u)ᴴ := by
        simp only [Finset.sum_add_distrib, Finset.sum_smul, Matrix.conjTranspose_sum,
          Matrix.mul_sum, Matrix.sum_mul]
    _ = M * X * Mᴴ + ∑ u, Y u * X * (Y u)ᴴ := by
        simp only [h1, hY, one_smul, Matrix.conjTranspose_zero, Matrix.mul_zero,
          Matrix.zero_mul, add_zero]

/-- The cross terms vanish in a Gram sum (G10, step 4), for one value of the used index. -/
theorem sum_gram_expand {a b 𝒰 : Type*} [Fintype b] [Fintype 𝒰] (lam : 𝒰 → ℂ)
    (h1 : ∑ u, star (lam u) * lam u = 1) (M : Matrix b a ℂ) (Y : 𝒰 → Matrix b a ℂ)
    (hY : ∑ u, star (lam u) • Y u = 0) :
    ∑ u, (lam u • M + Y u)ᴴ * (lam u • M + Y u) = Mᴴ * M + ∑ u, (Y u)ᴴ * Y u :=
  calc ∑ u, (lam u • M + Y u)ᴴ * (lam u • M + Y u)
      = ∑ u, ((star (lam u) * lam u) • (Mᴴ * M) + Mᴴ * (star (lam u) • Y u) +
          (star (lam u) • Y u)ᴴ * M + (Y u)ᴴ * Y u) :=
        Finset.sum_congr rfl fun u _ => gram_expand (lam u) M (Y u)
    _ = (∑ u, star (lam u) * lam u) • (Mᴴ * M) + Mᴴ * (∑ u, star (lam u) • Y u) +
          (∑ u, star (lam u) • Y u)ᴴ * M + ∑ u, (Y u)ᴴ * Y u := by
        simp only [Finset.sum_add_distrib, Finset.sum_smul, Matrix.conjTranspose_sum,
          Matrix.mul_sum, Matrix.sum_mul]
    _ = Mᴴ * M + ∑ u, (Y u)ᴴ * Y u := by
        simp only [h1, hY, one_smul, Matrix.conjTranspose_zero, Matrix.mul_zero,
          Matrix.zero_mul, add_zero]

end UBProjectionAux

/-! ### Cross terms vanish (G10, step 4) -/

/-- **Cross terms vanish** (UB plan G10, step 4), as an identity of Kraus maps:
`ofKraus K = ofKraus M + ofKraus Y`.  The cross terms `Σ_u λ_u M_j X Y_{(u,j)}ᴴ` and their
adjoints vanish by `sum_star_smul_projRem`, and `Σ_u |λ_u|² = 1`. -/
theorem ofKraus_proj_add_rem {a b α β 𝒰 : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype α] [Fintype β] [Fintype 𝒰] (K : α → Matrix b a ℂ)
    (e : α ≃ 𝒰 × β) (lam : 𝒰 → ℂ) (hlam : ∑ u, ‖lam u‖ ^ 2 = 1) :
    MatrixMap.ofKraus K =
      MatrixMap.ofKraus (projKraus K e lam) + MatrixMap.ofKraus (projRem K e lam) := by
  have h1 := UBProjectionAux.sum_mul_star_eq_one lam hlam
  apply LinearMap.ext
  intro X
  rw [LinearMap.add_apply, TC.ofKraus_apply, TC.ofKraus_apply, TC.ofKraus_apply]
  have hre : ∑ k, K k * X * (K k)ᴴ = ∑ p : 𝒰 × β, K (e.symm p) * X * (K (e.symm p))ᴴ :=
    (Fintype.sum_equiv e.symm (fun p => K (e.symm p) * X * (K (e.symm p))ᴴ)
      (fun k => K k * X * (K k)ᴴ) fun _ => rfl).symm
  rw [hre, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hK : ∀ u, K (e.symm (u, j)) * X * (K (e.symm (u, j)))ᴴ =
      (lam u • projKraus K e lam j + projRem K e lam (u, j)) * X *
        (lam u • projKraus K e lam j + projRem K e lam (u, j))ᴴ := fun u => by
    rw [← kraus_eq_smul_projKraus_add_projRem K e lam u j]
  refine (Finset.sum_congr rfl fun u _ => hK u).trans ?_
  exact UBProjectionAux.sum_conj_expand lam h1 (projKraus K e lam j)
    (fun u => projRem K e lam (u, j)) (sum_star_smul_projRem K e lam hlam j) X

/-- The Gram form of step 4: `Σ_α K_αᴴ K_α = Σ_j M_jᴴ M_j + Σ_p Y_pᴴ Y_p`.  Applied to a vector
it gives `‖x‖² = ‖x'‖² + ‖y‖²` in G10, step 4. -/
theorem gram_proj_add_rem {a b α β 𝒰 : Type*} [Fintype b] [Fintype α] [Fintype β] [Fintype 𝒰]
    (K : α → Matrix b a ℂ) (e : α ≃ 𝒰 × β) (lam : 𝒰 → ℂ) (hlam : ∑ u, ‖lam u‖ ^ 2 = 1) :
    ∑ k, (K k)ᴴ * K k =
      ∑ j, (projKraus K e lam j)ᴴ * projKraus K e lam j +
        ∑ p, (projRem K e lam p)ᴴ * projRem K e lam p := by
  have h1 := UBProjectionAux.sum_star_mul_eq_one lam hlam
  have hre : ∑ k, (K k)ᴴ * K k = ∑ p : 𝒰 × β, (K (e.symm p))ᴴ * K (e.symm p) :=
    (Fintype.sum_equiv e.symm (fun p => (K (e.symm p))ᴴ * K (e.symm p))
      (fun k => (K k)ᴴ * K k) fun _ => rfl).symm
  rw [hre, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hK : ∀ u, (K (e.symm (u, j)))ᴴ * K (e.symm (u, j)) =
      (lam u • projKraus K e lam j + projRem K e lam (u, j))ᴴ *
        (lam u • projKraus K e lam j + projRem K e lam (u, j)) := fun u => by
    rw [← kraus_eq_smul_projKraus_add_projRem K e lam u j]
  refine (Finset.sum_congr rfl fun u _ => hK u).trans ?_
  exact UBProjectionAux.sum_gram_expand lam h1 (projKraus K e lam j)
    (fun u => projRem K e lam (u, j)) (sum_star_smul_projRem K e lam hlam j)

/-! ### Trace norms of rank-one matrices (G10, step 6) -/

/-- `‖|x⟩⟨y|‖₁ ≤ ‖x‖ ‖y‖` (UB plan module 6; in fact an equality). -/
theorem traceNorm_rankOne_le {m : Type*} [Fintype m] [DecidableEq m] (x y : m → ℂ) :
    traceNorm (vecMulVec x (star y)) ≤
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ m)‖ * ‖(WithLp.toLp 2 y : EuclideanSpace ℂ m)‖ := by
  obtain ⟨U, hU⟩ := traceNorm_variational_exists_unitary_abs_trace (vecMulVec x (star y))
  have hU1 : (U : CMatrix m)ᴴ * (U : CMatrix m) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp U.2
  -- `Tr(|x⟩⟨y| U) = ⟨y, U x⟩`
  have htr : (vecMulVec x (star y) * (U : CMatrix m)).trace =
      ((U : CMatrix m) *ᵥ x) ⬝ᵥ star y := by
    rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm x,
      ← Matrix.dotProduct_mulVec, dotProduct_comm (star y)]
  -- Cauchy–Schwarz
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 y : EuclideanSpace ℂ m)
    (WithLp.toLp 2 ((U : CMatrix m) *ᵥ x) : EuclideanSpace ℂ m)
  rw [EuclideanSpace.inner_toLp_toLp] at hcs
  -- `‖U x‖ ≤ ‖x‖`
  have hUx : ‖(WithLp.toLp 2 ((U : CMatrix m) *ᵥ x) : EuclideanSpace ℂ m)‖ ≤
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ m)‖ := by
    have h1 := TC.norm_mulVec_le (U : CMatrix m) x
    have h2 := TC.norm_le_one_of_isometry hU1
    calc ‖(WithLp.toLp 2 ((U : CMatrix m) *ᵥ x) : EuclideanSpace ℂ m)‖
        ≤ ‖(U : CMatrix m)‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ m)‖ := h1
      _ ≤ 1 * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ m)‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ m)‖ := one_mul _
  rw [← hU, htr]
  calc Complex.abs (((U : CMatrix m) *ᵥ x) ⬝ᵥ star y)
      = ‖((U : CMatrix m) *ᵥ x) ⬝ᵥ star y‖ := rfl
    _ ≤ ‖(WithLp.toLp 2 y : EuclideanSpace ℂ m)‖ *
          ‖(WithLp.toLp 2 ((U : CMatrix m) *ᵥ x) : EuclideanSpace ℂ m)‖ := hcs
    _ ≤ ‖(WithLp.toLp 2 y : EuclideanSpace ℂ m)‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ m)‖ :=
        mul_le_mul_of_nonneg_left hUx (norm_nonneg _)
    _ = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ m)‖ * ‖(WithLp.toLp 2 y : EuclideanSpace ℂ m)‖ :=
        mul_comm _ _

/-- `‖|x⟩⟨x| − |z⟩⟨z|‖₁ ≤ ‖x − z‖ (‖x‖ + ‖z‖)`, from
`|x⟩⟨x| − |z⟩⟨z| = |x − z⟩⟨x| + |z⟩⟨x − z|` (UB plan module 6, G10 step 6). -/
theorem traceNorm_pure_sub_le {m : Type*} [Fintype m] [DecidableEq m] (x z : m → ℂ) :
    traceNorm (vecMulVec x (star x) - vecMulVec z (star z)) ≤
      ‖(WithLp.toLp 2 (x - z) : EuclideanSpace ℂ m)‖ *
        (‖(WithLp.toLp 2 x : EuclideanSpace ℂ m)‖ + ‖(WithLp.toLp 2 z : EuclideanSpace ℂ m)‖) := by
  have hsplit : vecMulVec x (star x) - vecMulVec z (star z) =
      vecMulVec (x - z) (star x) + vecMulVec z (star (x - z)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.sub_apply,
      Pi.star_apply, star_sub]
    ring
  rw [hsplit]
  have h1 := traceNorm_rankOne_le (x - z) x
  have h2 := traceNorm_rankOne_le z (x - z)
  have h3 := traceNorm_add_le (vecMulVec (x - z) (star x)) (vecMulVec z (star (x - z)))
  calc traceNorm (vecMulVec (x - z) (star x) + vecMulVec z (star (x - z)))
      ≤ traceNorm (vecMulVec (x - z) (star x)) + traceNorm (vecMulVec z (star (x - z))) := h3
    _ ≤ ‖(WithLp.toLp 2 (x - z) : EuclideanSpace ℂ m)‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ m)‖ +
          ‖(WithLp.toLp 2 z : EuclideanSpace ℂ m)‖ *
            ‖(WithLp.toLp 2 (x - z) : EuclideanSpace ℂ m)‖ := add_le_add h1 h2
    _ = ‖(WithLp.toLp 2 (x - z) : EuclideanSpace ℂ m)‖ *
          (‖(WithLp.toLp 2 x : EuclideanSpace ℂ m)‖ +
            ‖(WithLp.toLp 2 z : EuclideanSpace ℂ m)‖) := by ring

/-! ### Helpers -/

namespace UBProjectionAux

/-- A family of vectors `x_j : m → ℂ` as one vector on `m × β` (the stacked vectors of G10,
step 6). -/
def stack {m β : Type*} (x : β → m → ℂ) : m × β → ℂ := fun p => x p.2 p.1

@[simp] theorem stack_apply {m β : Type*} (x : β → m → ℂ) (i : m) (j : β) :
    stack x (i, j) = x j i :=
  rfl

/-- A Kraus map on a pure input: `ofKraus L |v⟩⟨v| = Σ_k |L_k v⟩⟨L_k v|`. -/
theorem ofKraus_rankOne {κ m n : Type*} [Fintype κ] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (L : κ → Matrix m n ℂ) (v : n → ℂ) :
    MatrixMap.ofKraus L (vecMulVec v (star v)) =
      ∑ k, vecMulVec (L k *ᵥ v) (star (L k *ᵥ v)) := by
  rw [TC.ofKraus_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

/-- `Σ_j |x_j⟩⟨x_j|` is the partial trace over `β` of the rank-one matrix of the stacked
vector. -/
theorem sum_rankOne_eq_partialTraceB {β m : Type*} [Fintype β] (x : β → m → ℂ) :
    ∑ j, vecMulVec (x j) (star (x j)) =
      QIT.partialTraceB (vecMulVec (stack x) (star (stack x))) := by
  ext i i'
  simp [QIT.partialTraceB, Matrix.sum_apply, Matrix.vecMulVec_apply, stack]

/-- The trace norm of a sum of rank-one positive matrices is the total squared norm. -/
theorem traceNorm_sum_rankOne {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (y : ι → m → ℂ) :
    traceNorm (∑ k, vecMulVec (y k) (star (y k))) = ∑ k, ∑ i, ‖y k i‖ ^ 2 := by
  rw [traceNorm_posSemidef_eq_trace_re _
      (Matrix.posSemidef_sum Finset.univ fun k _ => Matrix.posSemidef_vecMulVec_self_star (y k)),
    Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.trace_vecMulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, ← starRingEnd_apply, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- `(Σ_k A_k) ⊗ 1 = Σ_k A_k ⊗ 1`. -/
theorem sum_kronecker_one {ι m n R : Type*} [Fintype ι] [DecidableEq R]
    (A : ι → Matrix m n ℂ) :
    (∑ k, A k) ⊗ₖ (1 : Matrix R R ℂ) = ∑ k, A k ⊗ₖ (1 : Matrix R R ℂ) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [Matrix.kronecker_apply, Matrix.sum_apply, Finset.sum_mul]

/-- `(A − B) ⊗ 1 = A ⊗ 1 − B ⊗ 1`. -/
theorem sub_kronecker_one {m n R : Type*} [DecidableEq R] (A B : Matrix m n ℂ) :
    (A - B) ⊗ₖ (1 : Matrix R R ℂ) = A ⊗ₖ (1 : Matrix R R ℂ) - B ⊗ₖ (1 : Matrix R R ℂ) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [Matrix.kronecker_apply, Matrix.sub_apply, sub_mul]

/-- `Re ⟨w, w⟩ = Σ_i |w_i|²`. -/
theorem re_star_dotProduct_self {n : Type*} [Fintype n] (w : n → ℂ) :
    (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Squared norms of the images of `v` under a Kraus family tensored with `1_R`:
`Σ_k ‖(L_k ⊗ 1) v‖² = ⟨v, ((Σ_k L_kᴴ L_k) ⊗ 1) v⟩` (G10, steps 4–5). -/
theorem sum_norm_sq_kron_mulVec {κ m n R : Type*} [Fintype κ] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype R] [DecidableEq R] (L : κ → Matrix m n ℂ)
    (v : n × R → ℂ) :
    ∑ k, ∑ i, ‖((L k ⊗ₖ (1 : CMatrix R)) *ᵥ v) i‖ ^ 2 =
      (star v ⬝ᵥ (((∑ k, (L k)ᴴ * L k) ⊗ₖ (1 : CMatrix R)) *ᵥ v)).re := by
  have hk : ∀ k, (L k ⊗ₖ (1 : CMatrix R))ᴴ * (L k ⊗ₖ (1 : CMatrix R)) =
      ((L k)ᴴ * L k) ⊗ₖ (1 : CMatrix R) := fun k => by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
  simp only [TC.sum_norm_sq_mulVec_eq, hk]
  rw [sum_kronecker_one, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

/-- `Tr_B` is subtractive. -/
theorem partialTraceB_sub {m β : Type*} [Fintype β] (A B : CMatrix (m × β)) :
    QIT.partialTraceB (A - B) = QIT.partialTraceB A - QIT.partialTraceB B := by
  ext i i'
  simp only [QIT.partialTraceB, Matrix.sub_apply, Finset.sum_sub_distrib]

/-- The squared Euclidean norm of a stacked vector. -/
theorem norm_toLp_stack_sq {m β : Type*} [Fintype m] [Fintype β] (x : β → m → ℂ) :
    ‖(WithLp.toLp 2 (stack x) : EuclideanSpace ℂ (m × β))‖ ^ 2 = ∑ j, ∑ i, ‖x j i‖ ^ 2 :=
  calc ‖(WithLp.toLp 2 (stack x) : EuclideanSpace ℂ (m × β))‖ ^ 2
      = ∑ p : m × β, ‖stack x p‖ ^ 2 := EuclideanSpace.norm_sq_eq _
    _ = ∑ j, ∑ i, ‖stack x (i, j)‖ ^ 2 := Fintype.sum_prod_type_right _
    _ = ∑ j, ∑ i, ‖x j i‖ ^ 2 := rfl

/-- The squared Euclidean norm of a difference of stacked vectors. -/
theorem norm_toLp_stack_sub_sq {m β : Type*} [Fintype m] [Fintype β] (x z : β → m → ℂ) :
    ‖(WithLp.toLp 2 (stack x - stack z) : EuclideanSpace ℂ (m × β))‖ ^ 2 =
      ∑ j, ∑ i, ‖x j i - z j i‖ ^ 2 :=
  calc ‖(WithLp.toLp 2 (stack x - stack z) : EuclideanSpace ℂ (m × β))‖ ^ 2
      = ∑ p : m × β, ‖(stack x - stack z) p‖ ^ 2 := EuclideanSpace.norm_sq_eq _
    _ = ∑ j, ∑ i, ‖(stack x - stack z) (i, j)‖ ^ 2 := Fintype.sum_prod_type_right _
    _ = ∑ j, ∑ i, ‖x j i - z j i‖ ^ 2 := rfl

/-- The scalar core of FLAG-13 (G10, step 7).  With `w = ‖z‖`, `t = ‖x'‖` and `s = ‖y‖²`: if
`t ≥ (1 − δ) w` and `s + t² = w²`, then `s ≤ 2δ w²`.  Case `δ ≥ 1/2`: `s ≤ w²`.  Case
`δ < 1/2`: `t² ≥ (1 − δ)² w²`. -/
theorem remainder_le {δ w t s : ℝ} (hw : 0 ≤ w) (htw : (1 - δ) * w ≤ t)
    (hs : s + t ^ 2 = w ^ 2) : s ≤ 2 * δ * w ^ 2 := by
  rcases le_or_gt (1 / 2) δ with h | h
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * δ - 1) (sq_nonneg w), sq_nonneg t]
  · have h1 : 0 ≤ (1 - δ) * w := mul_nonneg (by linarith) hw
    have h2 := pow_le_pow_left₀ h1 htw 2
    nlinarith [h2, sq_nonneg (δ * w)]

/-- The scalar bookkeeping of G10, steps 6–8: with `tX = ‖x'‖`, `tZ = ‖z‖`, `tD = ‖x' − z‖`,
`s = ‖y‖²`, `tZ² = c`, `tX² + s = c`, `tD² ≤ δ² c` and the triangle inequality
`tZ ≤ tX + tD`, the bound `tD (tX + tZ) + s ≤ 4δc` holds. -/
theorem split_scalar {δ c tX tZ tD s : ℝ} (hδ : 0 ≤ δ) (hX0 : 0 ≤ tX) (hZ0 : 0 ≤ tZ)
    (hD0 : 0 ≤ tD) (hs0 : 0 ≤ s) (hZ2 : tZ ^ 2 = c) (hXs : tX ^ 2 + s = c)
    (hD2 : tD ^ 2 ≤ δ ^ 2 * c) (htri : tZ ≤ tX + tD) :
    tD * (tX + tZ) + s ≤ 4 * δ * c := by
  have hDle : tD ≤ δ * tZ := by
    rw [← sq_le_sq₀ hD0 (mul_nonneg hδ hZ0), mul_pow, hZ2]
    exact hD2
  have hXle : tX ≤ tZ := by
    rw [← sq_le_sq₀ hX0 hZ0, hZ2]
    linarith
  have htw : (1 - δ) * tZ ≤ tX := by linarith
  have hsle : s ≤ 2 * δ * tZ ^ 2 := remainder_le hZ0 htw (by linarith)
  have h1 : tD * (tX + tZ) ≤ δ * tZ * (tZ + tZ) :=
    mul_le_mul hDle (by linarith) (by linarith) (mul_nonneg hδ hZ0)
  calc tD * (tX + tZ) + s ≤ δ * tZ * (tZ + tZ) + 2 * δ * tZ ^ 2 := add_le_add h1 hsle
    _ = 4 * δ * tZ ^ 2 := by ring
    _ = 4 * δ * c := by rw [hZ2]

end UBProjectionAux

/-! ### The vector estimate (G10, steps 6–8) -/

/-- **The vector estimate** (UB plan G10, steps 6–8, with FLAG-13).  Let `x_j` (projected
vectors), `y_p` (remainder vectors) and `z_j` (ideal vectors) satisfy `‖z‖² = c`,
`‖x‖² + ‖y‖² = c` and `‖x − z‖² ≤ δ² c`.  Then
`‖Σ_j |x_j⟩⟨x_j| + Σ_p |y_p⟩⟨y_p| − Σ_j |z_j⟩⟨z_j|‖₁ ≤ 4δc`: the first difference is at most
`‖x − z‖ (‖x‖ + ‖z‖) ≤ 2δc` (stacking, `traceNorm_pure_sub_le`, partial-trace contraction), and
`‖y‖² ≤ 2δc` (`UBProjectionAux.remainder_le`, with `‖x‖ ≥ ‖z‖ − ‖x − z‖ ≥ (1 − δ)√c`). -/
theorem traceNorm_split_le {m β γ : Type*} [Fintype m] [DecidableEq m] [Fintype β] [Fintype γ]
    (x z : β → m → ℂ) (y : γ → m → ℂ) {c δ : ℝ} (hδ : 0 ≤ δ)
    (hz : ∑ j, ∑ i, ‖z j i‖ ^ 2 = c)
    (hxy : ∑ j, ∑ i, ‖x j i‖ ^ 2 + ∑ p, ∑ i, ‖y p i‖ ^ 2 = c)
    (hxz : ∑ j, ∑ i, ‖x j i - z j i‖ ^ 2 ≤ δ ^ 2 * c) :
    traceNorm (∑ j, vecMulVec (x j) (star (x j)) + ∑ p, vecMulVec (y p) (star (y p)) -
        ∑ j, vecMulVec (z j) (star (z j))) ≤ 4 * δ * c := by
  classical
  have hX2 := UBProjectionAux.norm_toLp_stack_sq x
  have hZ2 := UBProjectionAux.norm_toLp_stack_sq z
  have hD2 := UBProjectionAux.norm_toLp_stack_sub_sq x z
  -- the triangle inequality `‖z‖ ≤ ‖x‖ + ‖x − z‖` for the stacked vectors
  have htri : ‖(WithLp.toLp 2 (UBProjectionAux.stack z) : EuclideanSpace ℂ (m × β))‖ ≤
      ‖(WithLp.toLp 2 (UBProjectionAux.stack x) : EuclideanSpace ℂ (m × β))‖ +
        ‖(WithLp.toLp 2 (UBProjectionAux.stack x - UBProjectionAux.stack z) :
          EuclideanSpace ℂ (m × β))‖ := by
    rw [WithLp.toLp_sub]
    have h := norm_sub_norm_le
      (WithLp.toLp 2 (UBProjectionAux.stack z) : EuclideanSpace ℂ (m × β))
      (WithLp.toLp 2 (UBProjectionAux.stack x))
    rw [norm_sub_rev] at h
    linarith
  -- step 6: the projected part, through the stacked vectors and the partial trace
  have hmain : traceNorm (∑ j, vecMulVec (x j) (star (x j)) - ∑ j, vecMulVec (z j) (star (z j))) ≤
      ‖(WithLp.toLp 2 (UBProjectionAux.stack x - UBProjectionAux.stack z) :
          EuclideanSpace ℂ (m × β))‖ *
        (‖(WithLp.toLp 2 (UBProjectionAux.stack x) : EuclideanSpace ℂ (m × β))‖ +
          ‖(WithLp.toLp 2 (UBProjectionAux.stack z) : EuclideanSpace ℂ (m × β))‖) := by
    rw [UBProjectionAux.sum_rankOne_eq_partialTraceB x,
      UBProjectionAux.sum_rankOne_eq_partialTraceB z, ← UBProjectionAux.partialTraceB_sub]
    exact (traceNorm_partialTraceB_le_matrix _).trans (traceNorm_pure_sub_le _ _)
  -- step 7: the remainder part
  have hy : traceNorm (∑ p, vecMulVec (y p) (star (y p))) = ∑ p, ∑ i, ‖y p i‖ ^ 2 :=
    UBProjectionAux.traceNorm_sum_rankOne y
  have hs0 : 0 ≤ ∑ p, ∑ i, ‖y p i‖ ^ 2 :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  -- step 8: assembly
  rw [add_sub_right_comm]
  refine (traceNorm_add_le _ _).trans ?_
  rw [hy]
  refine (add_le_add hmain le_rfl).trans ?_
  exact UBProjectionAux.split_scalar hδ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hs0
    (hZ2.trans hz) (by rw [hX2]; exact hxy) (by rw [hD2]; exact hxz) htri

/-! ### The projection lemma -/

/-- **The projection lemma on one pure input** (UB plan module 6 and G10, steps 2–8).  For
complete Kraus families `K`, `S`, the projected operators `M = projKraus K e lam` with
`Σ_j (M_j − S_j)ᴴ (M_j − S_j) ≤ δ² · 1`, any reference `R` and any vector `v` on `a × R`:
`‖(ofKraus K ⊗ id_R)|v⟩⟨v| − (ofKraus S ⊗ id_R)|v⟩⟨v|‖₁ ≤ 4δ ‖v‖²`.
(`x_j = (M_j ⊗ 1) v`, `y_p = (Y_p ⊗ 1) v`, `z_j = (S_j ⊗ 1) v` in `traceNorm_split_le`.) -/
theorem pure_projection_bound {a b R α β 𝒰 : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype R] [DecidableEq R] [Fintype α] [Fintype β] [Fintype 𝒰]
    (K : α → Matrix b a ℂ) (S : β → Matrix b a ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1)
    (hS : ∑ j, (S j)ᴴ * S j = 1) (e : α ≃ 𝒰 × β) (lam : 𝒰 → ℂ)
    (hlam : ∑ u, ‖lam u‖ ^ 2 = 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∑ j, (projKraus K e lam j - S j)ᴴ * (projKraus K e lam j - S j) ≤
      ((δ ^ 2 : ℝ) : ℂ) • (1 : CMatrix a))
    (v : a × R → ℂ) :
    traceNorm (MatrixMap.ofKraus (fun k => K k ⊗ₖ (1 : CMatrix R)) (vecMulVec v (star v)) -
        MatrixMap.ofKraus (fun j => S j ⊗ₖ (1 : CMatrix R)) (vecMulVec v (star v))) ≤
      4 * δ * ∑ p, ‖v p‖ ^ 2 := by
  -- steps 2–4: split the Kraus map of `K ⊗ 1` into its projected and remainder parts
  have hsplit := ofKraus_proj_add_rem (fun k => K k ⊗ₖ (1 : CMatrix R)) e lam hlam
  have hP : projKraus (fun k => K k ⊗ₖ (1 : CMatrix R)) e lam =
      fun j => projKraus K e lam j ⊗ₖ (1 : CMatrix R) := funext (projKraus_kron_one K e lam)
  have hY : projRem (fun k => K k ⊗ₖ (1 : CMatrix R)) e lam =
      fun p => projRem K e lam p ⊗ₖ (1 : CMatrix R) := funext (projRem_kron_one K e lam)
  rw [hP, hY] at hsplit
  rw [hsplit, LinearMap.add_apply, UBProjectionAux.ofKraus_rankOne,
    UBProjectionAux.ofKraus_rankOne, UBProjectionAux.ofKraus_rankOne]
  -- steps 4–5: the squared norms
  have hv : (star v ⬝ᵥ v).re = ∑ p, ‖v p‖ ^ 2 := UBProjectionAux.re_star_dotProduct_self v
  have hz : ∑ j, ∑ i, ‖((S j ⊗ₖ (1 : CMatrix R)) *ᵥ v) i‖ ^ 2 = ∑ p, ‖v p‖ ^ 2 := by
    rw [UBProjectionAux.sum_norm_sq_kron_mulVec, hS, Matrix.one_kronecker_one,
      Matrix.one_mulVec, hv]
  have hxy : ∑ j, ∑ i, ‖((projKraus K e lam j ⊗ₖ (1 : CMatrix R)) *ᵥ v) i‖ ^ 2 +
      ∑ p, ∑ i, ‖((projRem K e lam p ⊗ₖ (1 : CMatrix R)) *ᵥ v) i‖ ^ 2 = ∑ p, ‖v p‖ ^ 2 := by
    rw [UBProjectionAux.sum_norm_sq_kron_mulVec, UBProjectionAux.sum_norm_sq_kron_mulVec,
      ← Complex.add_re, ← dotProduct_add, ← Matrix.add_mulVec, ← Matrix.add_kronecker,
      ← gram_proj_add_rem K e lam hlam, hK, Matrix.one_kronecker_one, Matrix.one_mulVec, hv]
  have hxz : ∑ j, ∑ i, ‖((projKraus K e lam j ⊗ₖ (1 : CMatrix R)) *ᵥ v) i -
      ((S j ⊗ₖ (1 : CMatrix R)) *ᵥ v) i‖ ^ 2 ≤ δ ^ 2 * ∑ p, ‖v p‖ ^ 2 := by
    have hsub : ∀ j i, ((projKraus K e lam j ⊗ₖ (1 : CMatrix R)) *ᵥ v) i -
        ((S j ⊗ₖ (1 : CMatrix R)) *ᵥ v) i =
          (((projKraus K e lam j - S j) ⊗ₖ (1 : CMatrix R)) *ᵥ v) i := by
      intro j i
      rw [UBProjectionAux.sub_kronecker_one, Matrix.sub_mulVec, Pi.sub_apply]
    simp only [hsub]
    rw [UBProjectionAux.sum_norm_sq_kron_mulVec]
    have hle : (∑ j, (projKraus K e lam j - S j)ᴴ * (projKraus K e lam j - S j)) ⊗ₖ
        (1 : CMatrix R) ≤ ((δ ^ 2 : ℝ) : ℂ) • (1 : CMatrix (a × R)) := by
      have h' := TC.kronecker_one_le_kronecker_one (w := R) h
      rwa [Matrix.smul_kronecker, Matrix.one_kronecker_one] at h'
    exact TC.re_dotProduct_mulVec_le_of_le hle v
  -- steps 6–8
  exact traceNorm_split_le (fun j => (projKraus K e lam j ⊗ₖ (1 : CMatrix R)) *ᵥ v)
    (fun j => (S j ⊗ₖ (1 : CMatrix R)) *ᵥ v)
    (fun p => (projRem K e lam p ⊗ₖ (1 : CMatrix R)) *ᵥ v) hδ hz hxy hxz

/-- **Pure-state reduction** (UB plan G10, step 1).  Every state is a sum of rank-one terms
`ω = Σ_k |v_k⟩⟨v_k|` with `Σ_k ‖v_k‖² = 1`: take `v_k i = (√ω) i k`, the columns of the
positive square root (QIT `psdSqrt`).  Equivalently, the stacked vector `(i, k) ↦ v_k i` is a
unit vector purifying `ω`. -/
theorem state_purification {n : Type*} [Fintype n] [DecidableEq n] (ω : State n) :
    ∃ v : n → n → ℂ,
      ω.matrix = ∑ k, vecMulVec (v k) (star (v k)) ∧ ∑ k, ∑ i, ‖v k i‖ ^ 2 = 1 := by
  obtain ⟨Q, hpos, hsq⟩ : ∃ Q : CMatrix n, Q.PosSemidef ∧ Q * Q = ω.matrix :=
    ⟨psdSqrt ω.matrix, psdSqrt_pos _, psdSqrt_mul_self_of_posSemidef ω.pos⟩
  have hherm : Qᴴ = Q := hpos.isHermitian.eq
  refine ⟨fun k i => Q i k, ?_, ?_⟩
  · ext i i'
    have hQQ : Q * Qᴴ = ω.matrix := by rw [hherm, hsq]
    rw [← hQQ, Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  · have htr : (Qᴴ * Q).trace = 1 := by rw [hherm, hsq, ω.trace_eq_one]
    have hre : ((Qᴴ * Q).trace).re = ∑ k, ∑ i, ‖Q i k‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    show ∑ k, ∑ i, ‖Q i k‖ ^ 2 = 1
    rw [← hre, htr, Complex.one_re]

/-- **The projection lemma PL** (UB plan §1.3 and G10; paper, end of the proof of Theorem 5).
If `Φ` and `Ψ` have the Kraus families `K` and `S`, `e : α ≃ 𝒰 × β`, `Σ_u |λ_u|² = 1`, `δ ≥ 0`
and the projected operators `M_j = Σ_u conj(λ_u) K_{e⁻¹(u,j)}` satisfy
`Σ_j (M_j − S_j)ᴴ (M_j − S_j) ≤ δ² · 1`, then `Δ◇(Φ, Ψ) ≤ 2δ`.  Proof route:
`state_purification`, linearity, `traceNorm_sum_le_sum_traceNorm`, `pure_projection_bound`
(reference `R = a`) and `Channel.diamondTraceDistance_le_of_inputReferenceBound`. -/
theorem projection_bound {a b α β 𝒰 : Type*} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b] [Fintype α] [Fintype β] [Fintype 𝒰]
    (Φ Ψ : Channel a b) (K : α → Matrix b a ℂ) (S : β → Matrix b a ℂ)
    (hΦ : Φ.map = MatrixMap.ofKraus K) (hΨ : Ψ.map = MatrixMap.ofKraus S)
    (e : α ≃ 𝒰 × β) (lam : 𝒰 → ℂ) (hlam : ∑ u, ‖lam u‖ ^ 2 = 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∑ j, (projKraus K e lam j - S j)ᴴ * (projKraus K e lam j - S j) ≤
      ((δ ^ 2 : ℝ) : ℂ) • (1 : CMatrix a)) :
    Φ.diamondTraceDistance Ψ ≤ 2 * δ := by
  have hK := TC.kraus_complete_of_map hΦ
  have hS := TC.kraus_complete_of_map hΨ
  apply Channel.diamondTraceDistance_le_of_inputReferenceBound
  intro ω
  obtain ⟨v, hω, hv⟩ := state_purification ω
  show (1 / 2 : ℝ) * traceNorm ((Φ.prod (Channel.idChannel a)).map ω.matrix -
    (Ψ.prod (Channel.idChannel a)).map ω.matrix) ≤ 2 * δ
  rw [TC.prod_id_map_ofKraus a hΦ, TC.prod_id_map_ofKraus a hΨ, hω, map_sum, map_sum,
    ← Finset.sum_sub_distrib, show (2 : ℝ) * δ = 1 / 2 * (4 * δ) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (traceNorm_sum_le_sum_traceNorm _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ =>
    pure_projection_bound K S hK hS e lam hlam hδ h (v k)).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, hv, mul_one]

end

end Indefinite.UB
