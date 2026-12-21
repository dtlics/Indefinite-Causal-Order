import Indefinite.TCFunCalc
import Indefinite.UBProdOp
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Schur's lemma for `U(d)`, the vector `|Ω⟩` and type-diagonality (`UBSchurA`)

First part of the module `UBSchur` (consumers import `Indefinite.UBSchur`, which imports this
file and adds the partial expectations `ptExp` and their Schur form). Read the header of
`UBSchur` for the paper passages, the plan sections and the consumers.

Paper: Appendix G (`decoder.tex`): "By unitary invariance `T† √G T` is scalar" (proof of
Lemma 11), "By unitary covariance `E_B g(L)` is scalar" and "`σ_N` is in the permutation algebra
by Schur–Weyl duality" (§G.2; replaced by type-diagonality, UB FLAG-1 and deviation D-b).

Plan: Tier C outline Part 5.5, row `UBSchur` ("Schur's lemma for the twirl;
type-diagonality"), Part 6 X16, resolution R31; upper-bound outline Part 5.2, module 4 (the
statements `eq_scalar_of_unitary_conj`, `omegaVec`, `kronecker_conj_omega`), the generic tools G4
(Schur's lemma for the defining representation) and G5 (`(U ⊗ Ū)|Ω⟩ = |Ω⟩`) of Part 2.0, and
steps C2–C3 of B9a in Part 2.6. The type-diagonality section adapts the proof of
`HM.commute_tpow_of_unitary` in `HMSchurA` without importing that module.


## Conventions

* The target is `Fin d`; `Ū = U.map star` is the entrywise complex conjugate; `|Ω⟩ = ∑_i |i, i⟩`
  is unnormalised (UB 1.0); unitaries are elements of `unitary (Matrix n n ℂ)`.
* Tensor powers and word types are those of `UBProdOp`: `tpow N X = X^{⊗N}` on `Fin N → Fin d`,
  `typeCount a x = #{s | x s = a}`.

## Contents

* Schur's lemma (G4): `map_star_mem_unitary`, `eq_scalar_of_unitary_conj`;
* the maximally entangled vector: `omegaVec`, `kronecker_conj_omega`, `omegaOp` (`|Ω⟩⟨Ω|`),
  `omegaOp_apply`, `omegaOp_mul_self`, `kronecker_conj_omegaOp`;
* type-diagonality (B9a, C2–C3, without Schur–Weyl): `apply_eq_zero_of_commute_tpow_unitary`,
  `commute_tpow_diagonal_of_commute_tpow_unitary`, `commute_tpow_of_commute_tpow_unitary`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix

namespace Indefinite.UB

noncomputable section

/-! ### Schur's lemma for the defining representation (G4) -/

section Schur

/-- The entrywise conjugate `Ū = U.map star` of a unitary is unitary (the `Ū` of `U ⊗ Ū^{⊗k}`
and of `Ū ⊗ U^{⊗N}`). -/
theorem map_star_mem_unitary {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ unitary (Matrix n n ℂ)) : U.map star ∈ unitary (Matrix n n ℂ) :=
  Matrix.map_star_mem_unitaryGroup_iff.mpr hU

/-- A diagonal matrix with unimodular entries is unitary. -/
private theorem diagonal_mem_unitary {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℂ)
    (hv : ∀ i, ‖v i‖ = 1) : Matrix.diagonal v ∈ unitary (Matrix n n ℂ) := by
  refine Matrix.mem_unitaryGroup_iff.mpr ?_
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  show v i * (starRingEnd ℂ) (v i) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv i]
  norm_num

/-- Permutation matrices are unitary. -/
private theorem permMatrix_mem_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) : σ.permMatrix ℂ ∈ unitary (Matrix n n ℂ) := by
  have h1 : σ⁻¹.permMatrix ℂ * σ.permMatrix ℂ = 1 := by
    rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  have h2 : σ.permMatrix ℂ * σ⁻¹.permMatrix ℂ = 1 := by
    rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]
    exact h1
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]
    exact h2

/-- **G4 (Schur's lemma for the defining representation of `U(d)`).** An operator on `ℂ^d`
invariant under conjugation by every unitary is the scalar `Tr K / d` (for every `d`: when
`d = 0` both sides are the empty matrix). Route: the diagonal sign unitaries
`diag(1, …, −1, …, 1)` kill the off-diagonal entries, the transpositions equalize the diagonal
ones. Used for `γ` (Lemma 11 (i)), `μ = E_B L₀` and `E_B g(L)` (B9b). -/
theorem eq_scalar_of_unitary_conj {d : ℕ} {K : Matrix (Fin d) (Fin d) ℂ}
    (h : ∀ U ∈ unitary (Matrix (Fin d) (Fin d) ℂ), U * K * Uᴴ = K) :
    K = (K.trace / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  -- the sign unitaries `diag(1, …, -1, …, 1)` kill the off-diagonal entries
  have hoff : ∀ a b : Fin d, a ≠ b → K a b = 0 := by
    intro a b hab
    have hU := h _ (diagonal_mem_unitary (fun j => if j = a then (-1 : ℂ) else 1)
      (fun j => by by_cases hj : j = a <;> simp [hj]))
    have h1 := congrFun (congrFun hU a) b
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
    have hvb : (if b = a then (-1 : ℂ) else 1) = 1 := if_neg (Ne.symm hab)
    simp only [Pi.star_apply, hvb, star_one, if_true] at h1
    linear_combination (-1 / 2 : ℂ) * h1
  -- the transpositions equalize the diagonal entries
  have hdiag : ∀ a b : Fin d, K a a = K b b := by
    intro a b
    have hP := h _ (permMatrix_mem_unitary (Equiv.swap a b))
    rw [Matrix.conjTranspose_permMatrix, PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv] at hP
    have h3 := congrFun (congrFun hP a) a
    simp only [Matrix.submatrix_apply, id, Equiv.swap_inv, Equiv.symm_swap,
      Equiv.swap_apply_left] at h3
    exact h3.symm
  ext i j
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, mul_one]
    have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
    have htr : K.trace = (d : ℂ) * K i i := by
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [Finset.sum_congr rfl fun a _ => hdiag a i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [htr, mul_div_cancel_left₀ _ hd]
  · rw [if_neg hij, mul_zero]
    exact hoff i j hij

end Schur

/-! ### The maximally entangled vector `|Ω⟩` (G5) -/

section Omega

variable {d : ℕ}

/-- `|Ω⟩ = ∑_i |i, i⟩` on the target and one retained half (unnormalised, UB 1.0). -/
def omegaVec (d : ℕ) : Fin d × Fin d → ℂ := fun p => if p.1 = p.2 then 1 else 0

@[simp] theorem omegaVec_apply (p : Fin d × Fin d) :
    omegaVec d p = if p.1 = p.2 then 1 else 0 :=
  rfl

/-- **G5.** `(U ⊗ Ū)|Ω⟩ = |Ω⟩` for unitary `U` (entrywise, from `U Uᴴ = 1`). -/
theorem kronecker_conj_omega {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) :
    (U ⊗ₖ U.map star) *ᵥ omegaVec d = omegaVec d := by
  have hUU : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem hU
  funext p
  obtain ⟨i, j⟩ := p
  have h := congrFun (congrFun hUU i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.map_apply, omegaVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  exact h

/-- The operator `|Ω⟩⟨Ω|` (the paper's `|Ω⟩⟨Ω|_{target, I_s}`; the Bell Gram summand is
`G_s = (d/k) |Ω⟩⟨Ω|_{𝒯ℐ_s} ⊗ 1`, UB L7). -/
def omegaOp (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.vecMulVec (omegaVec d) (star (omegaVec d))

@[simp] theorem omegaOp_apply (p q : Fin d × Fin d) :
    omegaOp d p q = if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0 := by
  by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;>
    simp [omegaOp, Matrix.vecMulVec_apply, hp, hq]

/-- `⟨Ω|Ω⟩ = d`: `|Ω⟩⟨Ω| · |Ω⟩⟨Ω| = d |Ω⟩⟨Ω|` (UB L7 step 2, `G_s² = (d²/k) G_s`). -/
theorem omegaOp_mul_self : omegaOp d * omegaOp d = (d : ℂ) • omegaOp d := by
  have h : star (omegaVec d) ⬝ᵥ omegaVec d = (d : ℂ) := by
    have h1 : ∀ i j : Fin d, star (omegaVec d (i, j)) * omegaVec d (i, j) =
        if i = j then 1 else 0 := by
      intro i j
      by_cases hij : i = j <;> simp [hij]
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, h1, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [omegaOp, Matrix.vecMulVec_mul_vecMulVec, h, Matrix.vecMulVec_smul]

/-- **G5, operator form.** `(U ⊗ Ū) |Ω⟩⟨Ω| (U ⊗ Ū)ᴴ = |Ω⟩⟨Ω|` for unitary `U` (the slotwise
invariance of the Bell Gram operator under `U ⊗ Ū^{⊗k}`, UB 2.2 (i) step 2; combine with
`UBProdOp.kronecker_slotKron` and `tpow_split`). -/
theorem kronecker_conj_omegaOp {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) :
    (U ⊗ₖ U.map star) * omegaOp d * (U ⊗ₖ U.map star)ᴴ = omegaOp d := by
  rw [omegaOp, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
    kronecker_conj_omega hU]

end Omega

/-! ### Type-diagonality (UB B9a, C2–C3; replaces Schur–Weyl duality, FLAG-1)

An operator `M` on `N` registers that commutes with every `U^{⊗N}` only connects words of the same
type (C2), hence commutes with every diagonal tensor power (C3a), and then with every tensor power
`A^{⊗N}` (C3: conjugate a diagonal matrix by a unitary for Hermitian `A` (spectral theorem), then
write `A = H₁ + i H₂` and use that a polynomial identity in `t` holding for real `t` holds for
complex `t`). These are the generic forms of the plan's `sigma_entry_eq_zero`,
`sigma_commute_diag` and `sigma_commute_tpow_herm` (UB 5.2, module `UBTensorCommute`), whose
listed import (`UBMiddleProgram`) does not reach this file at present. -/

section TypeDiag

variable {d N : ℕ}

-- The proofs of this section adapt the argument of `HM.commute_tpow_of_unitary`
-- (`HMSchurA`, which this tier may not import) to `UBProdOp.tpow` and `typeCount`.

/-- A unimodular `ω` whose powers `ω^0, …, ω^n` are distinct (a primitive `(n+1)`-th root of
unity). -/
private theorem exists_root (n : ℕ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ i j : ℕ, i ≤ n → j ≤ n → ω ^ i = ω ^ j → i = j := by
  have h := Complex.isPrimitiveRoot_exp (n + 1) (Nat.succ_ne_zero n)
  exact ⟨_, h.norm'_eq_one (Nat.succ_ne_zero n),
    fun i j hi hj hij => h.pow_inj (Nat.lt_succ_of_le hi) (Nat.lt_succ_of_le hj) hij⟩

/-- Commuting with a diagonal matrix, entrywise. -/
private theorem commute_diagonal_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Z : Matrix κ κ ℂ) (w : κ → ℂ) :
    Commute Z (Matrix.diagonal w) ↔ ∀ a b, Z a b * (w b - w a) = 0 := by
  constructor
  · intro h a b
    have h' : Z * Matrix.diagonal w = Matrix.diagonal w * Z := h
    have h'' := congrFun (congrFun h' a) b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h''
    linear_combination h''
  · intro h
    show Z * Matrix.diagonal w = Matrix.diagonal w * Z
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    linear_combination h a b

/-- The diagonal entries of `diag(1, …, ω, …, 1)^{⊗N}` (`ω` at the letter `a`) are `ω^{n_a(x)}`. -/
private theorem prod_phase (ω : ℂ) (a : Fin d) (x : Fin N → Fin d) :
    ∏ s, (if x s = a then ω else 1) = ω ^ typeCount a x := by
  rw [typeCount, Finset.prod_ite]
  simp only [Finset.prod_const, one_pow, mul_one]

/-- **C2 (type-diagonality).** If `M` commutes with every `U^{⊗N}`, its entries between words of
different types vanish (diagonal unitaries `diag(1, …, ω, …, 1)` with `ω` a primitive
`(N+1)`-th root of unity). -/
theorem apply_eq_zero_of_commute_tpow_unitary {M : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
    (hM : ∀ U ∈ unitary (Matrix (Fin d) (Fin d) ℂ), Commute M (tpow N U))
    {x y : Fin N → Fin d} (hxy : ∃ a, typeCount a x ≠ typeCount a y) : M x y = 0 := by
  obtain ⟨a, ha⟩ := hxy
  obtain ⟨ω, hω1, hωinj⟩ := exists_root N
  have hc := hM _ (diagonal_mem_unitary (fun j => if j = a then ω else 1)
    (fun j => by by_cases hj : j = a <;> simp [hj, hω1]))
  rw [tpow_diagonal, commute_diagonal_iff] at hc
  have h1 := hc x y
  simp only [prod_phase] at h1
  by_contra hne
  have h2 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hne)
  exact ha (hωinj _ _ (typeCount_le a x) (typeCount_le a y) h2.symm)

/-- **C3a.** If `M` commutes with every `U^{⊗N}`, it commutes with every diagonal tensor power
`D^{⊗N}` (whose entries `∏_a D_a^{n_a(x)}` depend only on the type, C2 and
`prod_comp_eq_prod_pow_typeCount`). -/
theorem commute_tpow_diagonal_of_commute_tpow_unitary
    {M : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
    (hM : ∀ U ∈ unitary (Matrix (Fin d) (Fin d) ℂ), Commute M (tpow N U)) (D : Fin d → ℂ) :
    Commute M (tpow N (Matrix.diagonal D)) := by
  rw [tpow_diagonal, commute_diagonal_iff]
  intro x y
  show M x y * (∏ s, D (y s) - ∏ s, D (x s)) = 0
  by_cases hxy : M x y = 0
  · rw [hxy, zero_mul]
  · have htype : ∀ a, typeCount a x = typeCount a y := fun a => by
      by_contra hne
      exact hxy (apply_eq_zero_of_commute_tpow_unitary hM ⟨a, hne⟩)
    rw [prod_comp_eq_prod_pow_typeCount D x, prod_comp_eq_prod_pow_typeCount D y]
    simp only [htype, sub_self, mul_zero]

/-- Conjugating a diagonal tensor power by a unitary tensor power. -/
private theorem commute_tpow_conj {M : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
    (hM : ∀ U ∈ unitary (Matrix (Fin d) (Fin d) ℂ), Commute M (tpow N U))
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ))
    (v : Fin d → ℂ) : Commute M (tpow N (U * Matrix.diagonal v * star U)) := by
  rw [← tpow_mul, ← tpow_mul]
  exact ((hM U hU).mul_right (commute_tpow_diagonal_of_commute_tpow_unitary hM v)).mul_right
    (hM _ (Unitary.star_mem hU))

/-- Hermitian matrices, by the spectral theorem. -/
private theorem commute_tpow_herm {M : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
    (hM : ∀ U ∈ unitary (Matrix (Fin d) (Fin d) ℂ), Commute M (tpow N U))
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) : Commute M (tpow N H) := by
  rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  exact commute_tpow_conj hM hH.eigenvectorUnitary.2 _

/-- A polynomial identity in `t` that holds for all real `t` holds for all complex `t`. -/
private theorem commute_tpow_line (M : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
    (H K : Matrix (Fin d) (Fin d) ℂ) (h : ∀ t : ℝ, Commute M (tpow N (H + (t : ℂ) • K)))
    (z : ℂ) : Commute M (tpow N (H + z • K)) := by
  show M * tpow N (H + z • K) = tpow N (H + z • K) * M
  ext a b
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℂ, ∀ w : ℂ,
      p.eval w = (M * tpow N (H + w • K)) a b - (tpow N (H + w • K) * M) a b :=
    ⟨∑ c, Polynomial.C (M a c) * ∏ s, (Polynomial.C (H (c s) (b s)) +
        Polynomial.X * Polynomial.C (K (c s) (b s))) -
      ∑ c, (∏ s, (Polynomial.C (H (a s) (c s)) + Polynomial.X * Polynomial.C (K (a s) (c s)))) *
        Polynomial.C (M c b),
     fun w => by
       simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
         Polynomial.eval_prod, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
         Matrix.mul_apply, tpow_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]⟩
  have hp0 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective Complex.ofReal_injective)
    rintro _ ⟨t, rfl⟩
    show p.eval (t : ℂ) = 0
    rw [hp, (h t).eq, sub_self]
  have hz := hp z
  rw [hp0, Polynomial.eval_zero] at hz
  exact sub_eq_zero.mp hz.symm

/-- **C3 (commuting with all tensor powers).** If `M` commutes with every `U^{⊗N}`, `U` unitary,
it commutes with `A^{⊗N}` for every matrix `A` (in particular with `τ^{⊗N}` and
`(τ + εH)^{⊗N}`, UB B9a steps 3–4). -/
theorem commute_tpow_of_commute_tpow_unitary {M : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
    (hM : ∀ U ∈ unitary (Matrix (Fin d) (Fin d) ℂ), Commute M (tpow N U))
    (A : Matrix (Fin d) (Fin d) ℂ) : Commute M (tpow N A) := by
  have hdec : A = (2⁻¹ : ℂ) • (A + Aᴴ) + Complex.I • ((-(2⁻¹ * Complex.I)) • (A - Aᴴ)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination ((A i j - Aᴴ i j) / 2) * Complex.I_sq
  rw [hdec]
  apply commute_tpow_line M
  intro t
  apply commute_tpow_herm hM
  apply Matrix.IsHermitian.ext
  intro i j
  have h2 : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have ht : star (t : ℂ) = t := Complex.conj_ofReal t
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    smul_eq_mul, star_add, star_mul', star_sub, star_neg, star_star, h2, hI, ht]
  ring

end TypeDiag

end

end Indefinite.UB
