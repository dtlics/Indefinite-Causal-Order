import Indefinite.UBSchurA

/-!
# Schur's lemma for the twirl and partial expectations (`UBSchur`)

Paper: Appendix G (`decoder.tex`).
* §G.1 "Selecting one port coherently": `E_C Y = T_C† Y T_C` "is partial expectation against
  `σ_k`" (here `ptExp`).
* §G.2 "Preparing the middle ports": "By the `Ū ⊗ U^{⊗N}` symmetry of `G_B` and the `U^{⊗N}`
  symmetry of `σ_N` for every unitary `U`, `E_B L₀` is scalar"; "By unitary covariance `E_B g(L)`
  is scalar"; "`σ_N` is in the permutation algebra by Schur–Weyl duality" (replaced by
  type-diagonality, UB FLAG-1 and deviation D-b).
* §G.3, proof of Lemma 11 (`lem:upper-crossing`): "By unitary invariance `T† √G T` is scalar".
The paper uses Schur's lemma and the invariance of partial expectations without comment.

Plan: Tier C outline Part 5.5, row `UBSchur` ("Schur's lemma for the twirl;
type-diagonality"), Part 6 X16, resolution R31; upper-bound outline Part 5.2, module 4, with
the generic tools G2 (positivity), G4 (Schur's lemma for the defining representation) and G5
(invariance of partial expectations) of Part 2.0, Lemma 11 (i) steps 2–3 of Part 2.2, and steps
C2–C3 of B9a and B9b of Part 2.6. The module is split in two files to keep each one small once
proved: `UBSchurA` holds Schur's lemma `eq_scalar_of_unitary_conj`, the vector `|Ω⟩` (`omegaVec`,
`kronecker_conj_omega`, `omegaOp`) and type-diagonality (C2–C3); this file holds the partial
expectations. The project's `HMSchurA`/`HMSchurB` are not imported (forbidden imports of this
tier): the self-contained routes of the UB plan are used.

Consumers (import this file): `UBBellProgram` (`E_A √G = γ • 1`, Lemma 11 (i), through
`ptExp_eq_ofReal_smul_one_of_tpow`; the invariance of the Bell Gram operator under `U ⊗ Ū^{⊗k}`
through `kronecker_conj_omegaOp`; `ptExp_mono` for `1 − γ ≤ (d² − 1)/(2k)`), `UBMoments`
(`E_B g(L)` is the scalar `Tr((1 ⊗ σ_N) g(L))/d`, B9b, through `ptExp_scalar_of_tpow`), and
through them `UBCrossing` and `UBCentered` (`μ = E_B L₀` is a real scalar; monotonicity and
`E_B 1 = 1` through `ptExp_mono`, `ptExp_one`). The port modules relate their partial expectation
`expect P Y = T_C† (Y ⊗ 1) T_C` to `ptExp (rt * rt) Y` entrywise (UB A0, `ptExp_apply`).

## Conventions

* Operators on target ⊗ retained halves are matrices over `m × ι`, target first (as in
  `1 ⊗ₖ σ`); in the port programs `m = Fin d` and `ι = Fin k → Fin d`.
* `ptExp σ K = Tr_ι[(1 ⊗ σ) K]` (= `Tr_ι[K (1 ⊗ σ)]`), entrywise
  `ptExp σ K t t' = ∑ x, ∑ y, σ y x * K (t, x) (t', y)`. With `σ = σ_k = rt * rt` it is the
  partial expectation `E_C K = T_C† (K ⊗ 1) T_C` of UB D7 (identity A0). It is defined for
  rectangular target blocks (`K : Matrix (m × ι) (n × ι) ℂ`).
* `Ū = U.map star`; unitaries are elements of `unitary (Matrix n n ℂ)`; the Loewner order is
  `MatrixOrder`; tensor powers are `UBProdOp.tpow`.

## Contents

* partial expectations (G2, G5): `ptExp`, `ptExp_apply`, linearity (`ptExp_add`, `ptExp_sub`,
  `ptExp_smul`, `ptExp_smul_left`), `ptExp_conjTranspose`, `ptExp_kronecker`, `ptExp_one`,
  `ptExp_kronecker_one_mul_mul` (target operators come out), `ptExp_one_kronecker_mul_mul`
  (cyclicity on the traced factor), `trace_ptExp`, `ptExp_isHermitian`, `ptExp_posSemidef`,
  `ptExp_mono`, `ptExp_conj`;
* Schur for partial expectations: `ptExp_scalar`, and the forms used by the consumers,
  `ptExp_scalar_of_tpow`, `ptExp_eq_ofReal_smul_one_of_tpow`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix

namespace Indefinite.UB

noncomputable section

/-! ### Partial expectations `Tr_ι[(1 ⊗ σ) K]` (G2, G5) -/

section PtExp

variable {ι ι' m n m' n' : Type*} [Fintype ι]

/-- **The partial expectation** `ptExp σ K = Tr_ι[(1 ⊗ σ) K]` against a weight `σ` on the
retained halves `ι` (UB D7 and A0: `E_C K = ptExp σ_k K`). -/
def ptExp (σ : Matrix ι ι ℂ) (K : Matrix (m × ι) (n × ι) ℂ) : Matrix m n ℂ :=
  Matrix.of fun t t' => ∑ x, ∑ y, σ y x * K (t, x) (t', y)

@[simp] theorem ptExp_apply (σ : Matrix ι ι ℂ) (K : Matrix (m × ι) (n × ι) ℂ) (t : m) (t' : n) :
    ptExp σ K t t' = ∑ x, ∑ y, σ y x * K (t, x) (t', y) :=
  rfl

theorem ptExp_add (σ : Matrix ι ι ℂ) (K K' : Matrix (m × ι) (n × ι) ℂ) :
    ptExp σ (K + K') = ptExp σ K + ptExp σ K' := by
  ext t t'
  simp only [ptExp_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem ptExp_sub (σ : Matrix ι ι ℂ) (K K' : Matrix (m × ι) (n × ι) ℂ) :
    ptExp σ (K - K') = ptExp σ K - ptExp σ K' := by
  ext t t'
  simp only [ptExp_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem ptExp_smul (σ : Matrix ι ι ℂ) (c : ℂ) (K : Matrix (m × ι) (n × ι) ℂ) :
    ptExp σ (c • K) = c • ptExp σ K := by
  ext t t'
  simp only [ptExp_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- Linearity in the weight (for the Bell program `σ = d^{-k} • 1`). -/
theorem ptExp_smul_left (c : ℂ) (σ : Matrix ι ι ℂ) (K : Matrix (m × ι) (n × ι) ℂ) :
    ptExp (c • σ) K = c • ptExp σ K := by
  ext t t'
  simp only [ptExp_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- `(Tr_ι[(1 ⊗ σ) K])ᴴ = Tr_ι[(1 ⊗ σᴴ) Kᴴ]`. -/
theorem ptExp_conjTranspose (σ : Matrix ι ι ℂ) (K : Matrix (m × ι) (n × ι) ℂ) :
    (ptExp σ K)ᴴ = ptExp σᴴ Kᴴ := by
  ext t' t
  simp only [Matrix.conjTranspose_apply, ptExp_apply, star_sum, star_mul']
  exact Finset.sum_comm

/-! #### Entries of products with `A ⊗ 1` and `1 ⊗ A` -/

/-- `((A ⊗ 1) K) (t, x) q = ∑_u A t u K (u, x) q`. -/
private theorem kron_one_mul_apply [Fintype m] [DecidableEq ι] (A : Matrix m' m ℂ)
    (K : Matrix (m × ι) n ℂ) (t : m') (x : ι) (q : n) :
    ((A ⊗ₖ (1 : Matrix ι ι ℂ)) * K) (t, x) q = ∑ u, A t u * K (u, x) q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single x]
  · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
  · intro v _ hv
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hv), mul_zero, zero_mul]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- `(K (B ⊗ 1)) p (t', y) = ∑_u' K p (u', y) B u' t'`. -/
private theorem mul_kron_one_apply [Fintype n] [DecidableEq ι] (K : Matrix m (n × ι) ℂ)
    (B : Matrix n n' ℂ) (p : m) (t' : n') (y : ι) :
    (K * (B ⊗ₖ (1 : Matrix ι ι ℂ))) p (t', y) = ∑ u', K p (u', y) * B u' t' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [Finset.sum_eq_single y]
  · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
  · intro v _ hv
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne hv, mul_zero, mul_zero]
  · intro hy
    exact absurd (Finset.mem_univ y) hy

/-- `((1 ⊗ A) K) (t, x') q = ∑_x A x' x K (t, x) q`. -/
private theorem one_kron_mul_apply [Fintype m] [DecidableEq m] (A : Matrix ι' ι ℂ)
    (K : Matrix (m × ι) n ℂ) (t : m) (x' : ι') (q : n) :
    (((1 : Matrix m m ℂ) ⊗ₖ A) * K) (t, x') q = ∑ x, A x' x * K (t, x) q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single t]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul]
  · intro u _ hu
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hu), zero_mul, zero_mul]
  · intro ht
    exact absurd (Finset.mem_univ t) ht

/-- `(K (1 ⊗ B)) p (t', y') = ∑_y K p (t', y) B y y'`. -/
private theorem mul_one_kron_apply [Fintype n] [DecidableEq n] (K : Matrix m (n × ι) ℂ)
    (B : Matrix ι ι' ℂ) (p : m) (t' : n) (y' : ι') :
    (K * ((1 : Matrix n n ℂ) ⊗ₖ B)) p (t', y') = ∑ y, K p (t', y) * B y y' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single t']
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul]
  · intro u _ hu
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne hu, zero_mul, mul_zero]
  · intro ht
    exact absurd (Finset.mem_univ t') ht

/-- Operators on the target alone come out with the weight `Tr(σ B)`:
`Tr_ι[(1 ⊗ σ)(A ⊗ B)] = Tr(σ B) A`. -/
theorem ptExp_kronecker (σ : Matrix ι ι ℂ) (A : Matrix m n ℂ) (B : Matrix ι ι ℂ) :
    ptExp σ (A ⊗ₖ B) = (σ * B).trace • A := by
  ext t t'
  simp only [ptExp_apply, Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

/-- `E_C 1 = Tr σ · 1` (so `E_C 1 = 1` for a state `σ`). -/
theorem ptExp_one [DecidableEq m] [DecidableEq ι] (σ : Matrix ι ι ℂ) :
    ptExp σ (1 : Matrix (m × ι) (m × ι) ℂ) = σ.trace • (1 : Matrix m m ℂ) := by
  rw [← Matrix.one_kronecker_one, ptExp_kronecker, Matrix.mul_one]

/-- A target operator on the left comes out: `Tr_ι[(1 ⊗ σ)(A ⊗ 1) K] = A Tr_ι[(1 ⊗ σ) K]`. -/
private theorem ptExp_kron_one_mul [Fintype m] [DecidableEq ι] (σ : Matrix ι ι ℂ)
    (A : Matrix m' m ℂ) (K : Matrix (m × ι) (n × ι) ℂ) :
    ptExp σ ((A ⊗ₖ (1 : Matrix ι ι ℂ)) * K) = A * ptExp σ K := by
  ext t t'
  simp only [ptExp_apply, kron_one_mul_apply]
  rw [Matrix.mul_apply]
  simp only [ptExp_apply, Finset.mul_sum]
  calc ∑ x, ∑ y, ∑ u, σ y x * (A t u * K (u, x) (t', y))
      = ∑ x, ∑ u, ∑ y, σ y x * (A t u * K (u, x) (t', y)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ u, ∑ x, ∑ y, σ y x * (A t u * K (u, x) (t', y)) := Finset.sum_comm
    _ = ∑ u, ∑ x, ∑ y, A t u * (σ y x * K (u, x) (t', y)) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun y _ => by ring

/-- A target operator on the right comes out: `Tr_ι[(1 ⊗ σ) K (B ⊗ 1)] = Tr_ι[(1 ⊗ σ) K] B`. -/
private theorem ptExp_mul_kron_one [Fintype n] [DecidableEq ι] (σ : Matrix ι ι ℂ)
    (K : Matrix (m × ι) (n × ι) ℂ) (B : Matrix n n' ℂ) :
    ptExp σ (K * (B ⊗ₖ (1 : Matrix ι ι ℂ))) = ptExp σ K * B := by
  ext t t'
  simp only [ptExp_apply, mul_kron_one_apply]
  rw [Matrix.mul_apply]
  simp only [ptExp_apply, Finset.mul_sum, Finset.sum_mul]
  calc ∑ x, ∑ y, ∑ u', σ y x * (K (t, x) (u', y) * B u' t')
      = ∑ x, ∑ u', ∑ y, σ y x * (K (t, x) (u', y) * B u' t') :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ u', ∑ x, ∑ y, σ y x * (K (t, x) (u', y) * B u' t') := Finset.sum_comm
    _ = ∑ u', ∑ x, ∑ y, σ y x * K (t, x) (u', y) * B u' t' :=
        Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun y _ => by ring

/-- Operators on the target come out of the partial expectation:
`Tr_ι[(1 ⊗ σ)(A ⊗ 1) K (B ⊗ 1)] = A Tr_ι[(1 ⊗ σ) K] B`. -/
theorem ptExp_kronecker_one_mul_mul [Fintype m] [Fintype n] [DecidableEq ι]
    (σ : Matrix ι ι ℂ) (A : Matrix m' m ℂ) (K : Matrix (m × ι) (n × ι) ℂ) (B : Matrix n n' ℂ) :
    ptExp σ ((A ⊗ₖ (1 : Matrix ι ι ℂ)) * K * (B ⊗ₖ (1 : Matrix ι ι ℂ))) =
      A * ptExp σ K * B := by
  rw [ptExp_mul_kron_one, ptExp_kron_one_mul]

/-! #### The partial expectation with a rectangular weight (for cyclicity) -/

/-- `ptExp` with a rectangular weight `σ : κ₂ × κ₁` and a block operator `K : (m × κ₁) × (n × κ₂)`
(`ptExp σ K = ptExpR σ K` by definition when `κ₁ = κ₂`). -/
private def ptExpR {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] (σ : Matrix κ₂ κ₁ ℂ)
    (K : Matrix (m × κ₁) (n × κ₂) ℂ) : Matrix m n ℂ :=
  Matrix.of fun t t' => ∑ x, ∑ y, σ y x * K (t, x) (t', y)

private theorem ptExpR_apply {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] (σ : Matrix κ₂ κ₁ ℂ)
    (K : Matrix (m × κ₁) (n × κ₂) ℂ) (t : m) (t' : n) :
    ptExpR σ K t t' = ∑ x, ∑ y, σ y x * K (t, x) (t', y) :=
  rfl

private theorem ptExp_eq_ptExpR (σ : Matrix ι ι ℂ) (K : Matrix (m × ι) (n × ι) ℂ) :
    ptExp σ K = ptExpR σ K :=
  rfl

/-- `Tr[(1 ⊗ σ)(1 ⊗ A) K] = Tr[(1 ⊗ σ A) K]` (rectangular weights). -/
private theorem ptExpR_one_kron_mul {κ₁ κ₁' κ₂ : Type*} [Fintype κ₁] [Fintype κ₁']
    [Fintype κ₂] [Fintype m] [DecidableEq m] (σ : Matrix κ₂ κ₁' ℂ) (A : Matrix κ₁' κ₁ ℂ)
    (K : Matrix (m × κ₁) (n × κ₂) ℂ) :
    ptExpR σ (((1 : Matrix m m ℂ) ⊗ₖ A) * K) = ptExpR (σ * A) K := by
  ext t t'
  simp only [ptExpR_apply, one_kron_mul_apply]
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  calc ∑ x', ∑ y, ∑ x, σ y x' * (A x' x * K (t, x) (t', y))
      = ∑ x', ∑ x, ∑ y, σ y x' * (A x' x * K (t, x) (t', y)) :=
        Finset.sum_congr rfl fun x' _ => Finset.sum_comm
    _ = ∑ x, ∑ x', ∑ y, σ y x' * (A x' x * K (t, x) (t', y)) := Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ x', σ y x' * (A x' x * K (t, x) (t', y)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ x', σ y x' * A x' x * K (t, x) (t', y) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun x' _ => by ring

/-- `Tr[(1 ⊗ σ) K (1 ⊗ B)] = Tr[(1 ⊗ B σ) K]` (rectangular weights). -/
private theorem ptExpR_mul_one_kron {κ₁ κ₂ κ₂' : Type*} [Fintype κ₁] [Fintype κ₂]
    [Fintype κ₂'] [Fintype n] [DecidableEq n] (σ : Matrix κ₂' κ₁ ℂ)
    (K : Matrix (m × κ₁) (n × κ₂) ℂ) (B : Matrix κ₂ κ₂' ℂ) :
    ptExpR σ (K * ((1 : Matrix n n ℂ) ⊗ₖ B)) = ptExpR (B * σ) K := by
  ext t t'
  simp only [ptExpR_apply, mul_one_kron_apply]
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc ∑ y', ∑ y, σ y' x * (K (t, x) (t', y) * B y y')
      = ∑ y, ∑ y', σ y' x * (K (t, x) (t', y) * B y y') := Finset.sum_comm
    _ = ∑ y, ∑ y', B y y' * σ y' x * K (t, x) (t', y) :=
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring

/-- **Cyclicity on the traced factor**: `Tr_ι[(1 ⊗ σ)(1 ⊗ A) K (1 ⊗ B)] = Tr_ι[(1 ⊗ BσA) K]`
(UB G5). -/
theorem ptExp_one_kronecker_mul_mul [Fintype ι'] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (σ : Matrix ι' ι' ℂ) (A : Matrix ι' ι ℂ) (K : Matrix (m × ι) (n × ι) ℂ)
    (B : Matrix ι ι' ℂ) :
    ptExp σ (((1 : Matrix m m ℂ) ⊗ₖ A) * K * ((1 : Matrix n n ℂ) ⊗ₖ B)) =
      ptExp (B * σ * A) K := by
  rw [ptExp_eq_ptExpR, ptExp_eq_ptExpR, ptExpR_mul_one_kron, ptExpR_one_kron_mul]

/-- The trace of a partial expectation is the full trace against `1 ⊗ σ`
(`κ_g = Tr((1 ⊗ σ_N) g(L))/d`, UB B9b). -/
theorem trace_ptExp [Fintype m] [DecidableEq m] (σ : Matrix ι ι ℂ)
    (K : Matrix (m × ι) (m × ι) ℂ) :
    (ptExp σ K).trace = (((1 : Matrix m m ℂ) ⊗ₖ σ) * K).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, ptExp_apply]
  rw [Fintype.sum_prod_type]
  simp only [one_kron_mul_apply]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_comm

/-- Hermitian weights map Hermitian operators to Hermitian operators. -/
theorem ptExp_isHermitian {σ : Matrix ι ι ℂ} {K : Matrix (m × ι) (m × ι) ℂ}
    (hσ : σ.IsHermitian) (hK : K.IsHermitian) : (ptExp σ K).IsHermitian := by
  show (ptExp σ K)ᴴ = ptExp σ K
  rw [ptExp_conjTranspose, hσ.eq, hK.eq]

/-- With the weight `1` the partial expectation is the sum of the diagonal blocks. -/
private theorem ptExp_one_eq_sum [DecidableEq ι] (K : Matrix (m × ι) (n × ι) ℂ) :
    ptExp (1 : Matrix ι ι ℂ) K =
      ∑ x, K.submatrix (fun t => (t, x)) (fun t' => (t', x)) := by
  ext t t'
  simp only [ptExp_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Matrix.sum_apply, Matrix.submatrix_apply]

/-- With the weight `1`, positivity is preserved (a sum of principal blocks). -/
private theorem ptExp_one_posSemidef [Fintype m] [DecidableEq ι]
    {K : Matrix (m × ι) (m × ι) ℂ} (hK : K.PosSemidef) :
    (ptExp (1 : Matrix ι ι ℂ) K).PosSemidef := by
  rw [ptExp_one_eq_sum]
  exact Matrix.posSemidef_sum _ fun x _ => hK.submatrix _

/-- **G2 (positivity).** A positive semidefinite weight maps positive semidefinite operators to
positive semidefinite operators (`σ = R Rᴴ` writes `ptExp σ K` as a sum of congruences of `K`). -/
theorem ptExp_posSemidef [Fintype m] {σ : Matrix ι ι ℂ} {K : Matrix (m × ι) (m × ι) ℂ}
    (hσ : σ.PosSemidef) (hK : K.PosSemidef) : (ptExp σ K).PosSemidef := by
  classical
  -- `σ = R Rᴴ = R 1 Rᴴ`, so `ptExp σ K = ptExp 1 ((1 ⊗ R)ᴴ K (1 ⊗ R))` (cyclicity)
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hσ.nonneg
  have hσR : σ = R * (1 : Matrix ι ι ℂ) * Rᴴ := by
    rw [Matrix.mul_one, hR, Matrix.star_eq_conjTranspose]
  rw [hσR, ← ptExp_one_kronecker_mul_mul]
  apply ptExp_one_posSemidef
  have h := hK.conjTranspose_mul_mul_same ((1 : Matrix m m ℂ) ⊗ₖ R)
  rwa [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at h

/-- **G2 (monotonicity, the plan's `ptExp_mono`).** For a positive semidefinite weight,
`K ≤ K'` gives `ptExp σ K ≤ ptExp σ K'` (UB L7 step 5, L8, B4). -/
theorem ptExp_mono [Fintype m] {σ : Matrix ι ι ℂ} {K K' : Matrix (m × ι) (m × ι) ℂ}
    (hσ : σ.PosSemidef) (h : K ≤ K') : ptExp σ K ≤ ptExp σ K' := by
  rw [Matrix.le_iff] at h ⊢
  rw [← ptExp_sub]
  exact ptExp_posSemidef hσ h

/-- **G5 (invariance of partial expectations, the plan's `ptExp_conj`).** If `W` is unitary,
`W σ Wᴴ = σ` and `(U ⊗ W) K (U ⊗ W)ᴴ = K`, then `U (ptExp σ K) Uᴴ = ptExp σ K` (any `U`).
Route: `U ptExp σ K Uᴴ = ptExp σ ((U ⊗ 1) K (U ⊗ 1)ᴴ)`, `U ⊗ 1 = (1 ⊗ Wᴴ)(U ⊗ W)`, then
cyclicity (`ptExp_kronecker_one_mul_mul`, `ptExp_one_kronecker_mul_mul`). -/
theorem ptExp_conj [Fintype m] [DecidableEq m] [DecidableEq ι] {σ W : Matrix ι ι ℂ}
    {U : Matrix m m ℂ} {K : Matrix (m × ι) (m × ι) ℂ} (hWu : W ∈ unitary (Matrix ι ι ℂ))
    (hW : W * σ * Wᴴ = σ) (hK : (U ⊗ₖ W) * K * (U ⊗ₖ W)ᴴ = K) :
    U * ptExp σ K * Uᴴ = ptExp σ K := by
  have hWW : Wᴴ * W = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem hWu
  -- `U ⊗ 1 = (1 ⊗ Wᴴ)(U ⊗ W)` and `Uᴴ ⊗ 1 = (U ⊗ W)ᴴ (1 ⊗ W)`
  have h1 : U ⊗ₖ (1 : Matrix ι ι ℂ) = ((1 : Matrix m m ℂ) ⊗ₖ Wᴴ) * (U ⊗ₖ W) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hWW]
  have h2 : Uᴴ ⊗ₖ (1 : Matrix ι ι ℂ) = (U ⊗ₖ W)ᴴ * ((1 : Matrix m m ℂ) ⊗ₖ W) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hWW]
  calc U * ptExp σ K * Uᴴ
      = ptExp σ ((U ⊗ₖ (1 : Matrix ι ι ℂ)) * K * (Uᴴ ⊗ₖ (1 : Matrix ι ι ℂ))) :=
        (ptExp_kronecker_one_mul_mul σ U K Uᴴ).symm
    _ = ptExp σ (((1 : Matrix m m ℂ) ⊗ₖ Wᴴ) * ((U ⊗ₖ W) * K * (U ⊗ₖ W)ᴴ) *
          ((1 : Matrix m m ℂ) ⊗ₖ W)) := by
        rw [h1, h2]
        simp only [Matrix.mul_assoc]
    _ = ptExp σ (((1 : Matrix m m ℂ) ⊗ₖ Wᴴ) * K * ((1 : Matrix m m ℂ) ⊗ₖ W)) := by
        rw [hK]
    _ = ptExp (W * σ * Wᴴ) K := ptExp_one_kronecker_mul_mul σ Wᴴ K W
    _ = ptExp σ K := by rw [hW]

/-! ### Schur's lemma for partial expectations -/

/-- **Schur for partial expectations (the plan's `ptExp_scalar`).** If for every unitary `U` on
the target some unitary `W` on the halves fixes `σ` and `(U ⊗ W) K (U ⊗ W)ᴴ = K`, then
`ptExp σ K` is the scalar `Tr(ptExp σ K)/d` (G4 + G5). -/
theorem ptExp_scalar {d : ℕ} [DecidableEq ι] {σ : Matrix ι ι ℂ}
    {K : Matrix (Fin d × ι) (Fin d × ι) ℂ}
    (h : ∀ U ∈ unitary (Matrix (Fin d) (Fin d) ℂ), ∃ W ∈ unitary (Matrix ι ι ℂ),
      W * σ * Wᴴ = σ ∧ (U ⊗ₖ W) * K * (U ⊗ₖ W)ᴴ = K) :
    ptExp σ K = ((ptExp σ K).trace / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) :=
  eq_scalar_of_unitary_conj fun U hU => by
    obtain ⟨W, hWu, hW, hK⟩ := h U hU
    exact ptExp_conj hWu hW hK

/-- **The form used by the port programs** (UB 2.2 (i), B9b, 2.7 step 2): if `σ` commutes with
every `U^{⊗k}` and `K` is invariant under every `U ⊗ Ū^{⊗k}`, then `ptExp σ K` is the scalar
`Tr((1 ⊗ σ) K)/d`. (For the middle program, whose Gram operator is invariant under
`Ū ⊗ U^{⊗N}`, apply that invariance to `Ū`.) -/
theorem ptExp_scalar_of_tpow {d k : ℕ} {σ : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ}
    {K : Matrix (Fin d × (Fin k → Fin d)) (Fin d × (Fin k → Fin d)) ℂ}
    (hσ : ∀ U ∈ unitary (Matrix (Fin d) (Fin d) ℂ), Commute σ (tpow k U))
    (hK : ∀ U ∈ unitary (Matrix (Fin d) (Fin d) ℂ),
      (U ⊗ₖ tpow k (U.map star)) * K * (U ⊗ₖ tpow k (U.map star))ᴴ = K) :
    ptExp σ K =
      ((((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ σ) * K).trace / (d : ℂ)) •
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [← trace_ptExp]
  refine ptExp_scalar fun U hU => ?_
  have hU' := map_star_mem_unitary hU
  refine ⟨tpow k (U.map star), tpow_mem_unitary hU', ?_, hK U hU⟩
  have hWW : tpow k (U.map star) * (tpow k (U.map star))ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem (tpow_mem_unitary hU')
  rw [← (hσ _ hU').eq, Matrix.mul_assoc, hWW, Matrix.mul_one]

/-- **Real form** of `ptExp_scalar_of_tpow`: for Hermitian `σ` and `K` the scalar is the real
number `re Tr((1 ⊗ σ) K) / d` (`γ` of Lemma 11 (i), `μ = E_B L₀`, `κ_g` of B9b). -/
theorem ptExp_eq_ofReal_smul_one_of_tpow {d k : ℕ}
    {σ : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ}
    {K : Matrix (Fin d × (Fin k → Fin d)) (Fin d × (Fin k → Fin d)) ℂ}
    (hσh : σ.IsHermitian) (hKh : K.IsHermitian)
    (hσ : ∀ U ∈ unitary (Matrix (Fin d) (Fin d) ℂ), Commute σ (tpow k U))
    (hK : ∀ U ∈ unitary (Matrix (Fin d) (Fin d) ℂ),
      (U ⊗ₖ tpow k (U.map star)) * K * (U ⊗ₖ tpow k (U.map star))ᴴ = K) :
    ptExp σ K =
      (((((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ σ) * K).trace.re / d : ℝ) : ℂ) •
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hz : (((((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ σ) * K).trace.re : ℝ) : ℂ) =
      (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ σ) * K).trace := by
    rw [← trace_ptExp]
    apply Complex.conj_eq_iff_re.mp
    rw [starRingEnd_apply, ← Matrix.trace_conjTranspose, (ptExp_isHermitian hσh hKh).eq]
  rw [ptExp_scalar_of_tpow hσ hK, Complex.ofReal_div, hz, Complex.ofReal_natCast]

end PtExp

end

end Indefinite.UB
