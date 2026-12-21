import Indefinite.UBMiddleProgram
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# `[L, σ_N] = 0` without Schur–Weyl duality (`UBTensorCommute`)

Upper-bound track, wave 3.  The pinching–Jensen step of `UBMoments` (UB G6) needs the middle
operator `L = G_B − 1` (`Lop`, `UBMiddleProgram`) to commute with `ω = 1 ⊗ σ_N`, on the target and
the `N = N' + 1` retained halves.  The paper takes this from Schur–Weyl duality, whose bicommutant
direction Mathlib lacks; this file follows the elementary route B9a instead (UB FLAG-1, D-b):

* **C1.**  `σ_N` commutes with `U^{⊗N}` for every unitary `U` (`sigmaW_commute_tpow`, W4.5).
* **C2.**  `σ_N` only connects words of the same type (`sigma_entry_eq_zero`): diagonal unitaries
  `diag(1, …, ω, …, 1)` with `ω` a primitive `(N+1)`-th root of unity.
* **C3.**  `σ_N` commutes with every diagonal tensor power (`sigma_commute_diag`), then with
  `A^{⊗N}` for Hermitian `A` (spectral theorem, `sigma_commute_tpow_herm`), then for every complex
  `A` (`A = H₁ + i H₂` and a polynomial identity in `t`, `sigma_commute_tpow`).
* **C4.**  The derivative of `ε ↦ (τ + εH)^{⊗N}` at `0` is `∑_s H_s ⊗ τ^{⊗(N−1)}_ŝ`
  (`hasDerivAt_tpow_apply`), so `σ_N` commutes with it (`sigma_commute_deriv`) and, after the
  expectation over `τ`, with `∑_s K_s ⊗ σ_{N−1,ŝ}` (`sigma_commute_sum_slotKron_sigma`, and
  `sigma_commute_marginal_block` for `K = E_ij`).
* **C5.**  Every target block of `σ^{1/2} L σ^{1/2}` (B7.1, `rt_Lop_rt`) commutes with `σ_N`, so
  `[σ^{1/2} L σ^{1/2}, ω] = 0` (`rt_Lop_rt_commute_omega`); `σ^{±1/2} = 1 ⊗ σ_N^{±1/2}` commute
  with `ω`, hence `[L, ω] = 0` (`Lop_commute_omega`).

**Paper.**  Appendix G (`app:ports`, `sections/decoder.tex`), subsection "Preparing the middle
ports" (`sec:ub-ports`, l. 141–144): `L` commutes with `σ_N` "since `L` is permutation invariant
and `σ_N` is in the permutation algebra by Schur–Weyl duality", and scalar Jensen is applied on
each common eigenvector.

**Plan.**  Tier C outline: Part 5.5, row `UBTensorCommute` ("`[L, σ_N] = 0` without
Schur–Weyl (FLAG-1)", imports `UBMiddleProgram`); Part 6, X16; Part 7, P1; Part 4, R31.  Source
plan upper-bound outline: §5.2, module 17 (`sigma_entry_eq_zero`, `sigma_commute_diag`,
`sigma_commute_tpow_herm`, `sigma_commute_deriv`, `sigma_commute_marginal_block`,
`Lop_commute_omega`); §2.6, B9a steps 1–5; §2.0, G8 (uniqueness of derivatives); §2.14, FLAG-1;
Part 3, X4; Part 0, D-b.

## Conventions

* `σ_k = sigmaW d k` (`UBWishart`) and `N = N' + 1`.  Tensor powers `tpow N A = A^{⊗N}` (the
  plan's `prodOp fun _ => A`; `tpow` is reducible), slot insertions `slotKron s K M = K_s ⊗ M_ŝ`
  and word types `typeCount a x = #{s | x s = a}` (the plan's `count`) are those of `UBProdOp`.
* The plan's `∑_s slot s H ⊗ prodOp' (fun _ => τ)` is `∑ s, slotKron s H (tpow N' τ)`, and its
  `∑_s slot s (E i j) ⊗ σ_{N−1,ŝ}` is `∑ s, slotKron s (Matrix.single i j 1) (sigmaW d N')`, the
  form produced by `targetBlock_omegaSlot`.
* `ω = 1 ⊗ σ_N` and `σ^{±1/2} = 1 ⊗ (middleData d N').rt` / `irt` act on `target × ℐ`, target
  first, as in `PortData.gram`, `rt_Lop_rt` and `trace_omega_Phi`.
* Unitaries are elements of `unitary (Matrix (Fin d) (Fin d) ℂ)` (`= Matrix.unitaryGroup`).

## Edge cases

* `d = 0`: for `N ≥ 1` there is no word `Fin N → Fin 0`, so the statements about `σ_N` hold
  trivially; they carry no hypothesis on `d`.  The statements about `middleData` and `Lop` assume
  `[NeZero d]`, as in `UBMiddleProgram`.
* `N = 0`: `σ_0 = 1` (`sigmaW_zero`) commutes with everything, and `sigma_entry_eq_zero` is vacuous
  (every type count is `0`).
* `N' = 0` (one port): `σ_1` commutes with every `d × d` matrix (C3 with `N = 1`), as
  `sigma_commute_deriv` requires.

## Deviations from the plan's statements

* `sigma_commute_deriv` has no hypothesis `hτ : τ.IsHermitian`.  C3 holds for every complex
  matrix (`sigma_commute_tpow`), so `[σ_N, (τ + εH)^{⊗N}] = 0` for all `τ`, `H` and real `ε`, and
  the plan's reduction to Hermitian `H` (linearity in `H`) is not needed.  The plan's form is the
  special case.
* Added: `sigma_commute_tpow` (C3 for every complex `A`); `sigma_commute_sum_slotKron_sigma` (C4
  after the expectation, any `K`; `sigma_commute_marginal_block` is its case `K = E_ij`);
  `rt_Lop_rt_commute_omega` (step 5 before removing `σ^{1/2}`); the consumer forms
  `omega_commute_Lop`, `omega_commute_cfc_Lop` and `omega_commute_specProj_Lop`; the generic tools
  `UBTensorCommuteAux.commute_of_hasDerivAt` (G8, entrywise) and
  `UBTensorCommuteAux.commute_one_kronecker`.

## Proof notes

* C2–C3 are the generic statements `apply_eq_zero_of_commute_tpow_unitary`,
  `commute_tpow_diagonal_of_commute_tpow_unitary` and `commute_tpow_of_commute_tpow_unitary` of
  `UBSchurA` (section `TypeDiag`), for `M = sigmaW d N` and
  `hM U hU = sigmaW_commute_tpow N hU`.  `UBSchurA` is outside the import closure of
  `UBMiddleProgram` and this module imports no other Tier C module, so copy that section with its
  helpers (`exists_root`, `diagonal_mem_unitary`, `commute_diagonal_iff`, `prod_phase`,
  `commute_tpow_conj`, `commute_tpow_herm`, `commute_tpow_line`) as `private` declarations, and
  do not reuse its public names (`UBMoments` imports both `UBSchur` and this module).  The imports
  `Mathlib.RingTheory.RootsOfUnity.Complex` (`Complex.isPrimitiveRoot_exp`) and
  `Mathlib.Algebra.Polynomial.Roots` (`Polynomial.eq_zero_of_infinite_isRoot`) are for this.
  QIT's `unitaryInvariant_matrix_entry_eq_zero_of_typeProfile_ne`
  (`QIT/Symmetry/UnitaryTwirl.lean`) is C2 in another packaging.
* The `HM*` modules (`HMSchurA.commute_tpow_of_unitary`) are forbidden imports here (R31 does not
  apply).

## Contents

* Generic tools: `UBTensorCommuteAux.commute_of_hasDerivAt`,
  `UBTensorCommuteAux.commute_one_kronecker`.
* C2–C3: `sigma_entry_eq_zero`, `sigma_commute_diag`, `sigma_commute_tpow_herm`,
  `sigma_commute_tpow`.
* C4: `sigma_commute_deriv`, `sigma_commute_sum_slotKron_sigma`, `sigma_commute_marginal_block`.
* C5: `rt_Lop_rt_commute_omega`, `Lop_commute_omega`, `omega_commute_Lop`,
  `omega_commute_cfc_Lop`, `omega_commute_specProj_Lop`.

## Consumers

`UBMoments` (pinching–Jensen, G6): `Lop_commute_omega` / `omega_commute_Lop` for the common
eigenbasis of `L` and `ω` (with `TC.commute_specProj`, or `omega_commute_specProj_Lop`), and
`omega_commute_cfc_Lop`.
-/

open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Indefinite.UB

noncomputable section

/-! ### Generic tools -/

namespace UBTensorCommuteAux

/-- **G8 (uniqueness of derivatives), entrywise.**  If `M` commutes with `F ε` for every real `ε`
and `F` has the entrywise derivative `F'` at `0`, then `M` commutes with `F'`.

Proof sketch.  Fix `x y`.  `ε ↦ (M * F ε) x y = ∑ c, M x c * F ε c y` has derivative
`∑ c, M x c * F' c y = (M * F') x y` at `0` (`Matrix.mul_apply`, `HasDerivAt.fun_sum`,
`HasDerivAt.const_mul`), and `ε ↦ (F ε * M) x y` has derivative `(F' * M) x y`
(`HasDerivAt.mul_const`).  The two functions agree (`(hF ε).eq`), so `HasDerivAt.unique` gives
`(M * F') x y = (F' * M) x y`. -/
theorem commute_of_hasDerivAt {n : Type*} [Fintype n] {M F' : Matrix n n ℂ}
    {F : ℝ → Matrix n n ℂ} (hF : ∀ ε, Commute M (F ε))
    (hF' : ∀ x y, HasDerivAt (fun ε => F ε x y) (F' x y) 0) : Commute M F' := by
  show M * F' = F' * M
  ext x y
  have hL : HasDerivAt (fun ε => (M * F ε) x y) ((M * F') x y) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun c _ => (hF' c y).const_mul (M x c)
  have hR : HasDerivAt (fun ε => (F ε * M) x y) ((F' * M) x y) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun c _ => (hF' x c).mul_const (M c y)
  have heq : (fun ε => (M * F ε) x y) = (fun ε => (F ε * M) x y) :=
    funext fun ε => congrFun (congrFun (hF ε).eq x) y
  rw [heq] at hL
  exact hL.unique hR

/-- `1 ⊗ A` and `1 ⊗ B` commute when `A` and `B` do (`mul_kronecker_mul`). -/
theorem commute_one_kronecker {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {A B : Matrix ι ι ℂ} (h : Commute A B) :
    Commute ((1 : Matrix α α ℂ) ⊗ₖ A) ((1 : Matrix α α ℂ) ⊗ₖ B) := by
  change ((1 : Matrix α α ℂ) ⊗ₖ A) * ((1 : Matrix α α ℂ) ⊗ₖ B) =
    ((1 : Matrix α α ℂ) ⊗ₖ B) * ((1 : Matrix α α ℂ) ⊗ₖ A)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h.eq]

end UBTensorCommuteAux

/-! ### Type-diagonality of `σ_N` and tensor powers (B9a, C2–C3) -/

section TypeDiag

variable {d N : ℕ}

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

/-- **UB B9a, C2 (type-diagonality).**  `(σ_N)_{xy} = 0` unless `x` and `y` have the same type
(the same number `n_a` of letters `a`, for every `a`).

Proof sketch (`UBSchurA.apply_eq_zero_of_commute_tpow_unitary` for `M = σ_N`, with C1
`sigmaW_commute_tpow`).  For `U = diag(1, …, ω, …, 1)` (`ω` at the letter `a`, a primitive
`(N+1)`-th root of unity by `Complex.isPrimitiveRoot_exp`, unitary as `‖ω‖ = 1`),
`U^{⊗N} = diag(ω^{n_a(x)})` (`tpow_diagonal`, `Finset.prod_ite`), so commuting gives
`(σ_N)_{xy} (ω^{n_a(y)} − ω^{n_a(x)}) = 0`; as `n_a(x), n_a(y) ≤ N` (`typeCount_le`),
`n_a(x) ≠ n_a(y)` forces `ω^{n_a(x)} ≠ ω^{n_a(y)}` (`IsPrimitiveRoot.pow_inj`). -/
theorem sigma_entry_eq_zero {x y : Fin N → Fin d}
    (h : ∃ a : Fin d, typeCount a x ≠ typeCount a y) : sigmaW d N x y = 0 := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨ω, hω1, hωinj⟩ := exists_root N
  have hc := sigmaW_commute_tpow (d := d) N (diagonal_mem_unitary (fun j => if j = a then ω else 1)
    (fun j => by by_cases hj : j = a <;> simp [hj, hω1]))
  change Commute (sigmaW d N) (tpow N (Matrix.diagonal fun j => if j = a then ω else 1)) at hc
  rw [tpow_diagonal, commute_diagonal_iff] at hc
  have h1 := hc x y
  simp only [prod_phase] at h1
  by_contra hne
  have h2 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hne)
  exact ha (hωinj _ _ (typeCount_le a x) (typeCount_le a y) h2.symm)

/-- **UB B9a, C3a.**  `σ_N` commutes with every diagonal tensor power `D'^{⊗N}`, whose diagonal
entries `∏_a D'_a^{n_a(x)}` depend only on the type of `x`.

Proof sketch (`UBSchurA.commute_tpow_diagonal_of_commute_tpow_unitary`).  `tpow_diagonal` and the
entrywise criterion `Z * diagonal w = diagonal w * Z ↔ ∀ a b, Z a b * (w b − w a) = 0`
(`Matrix.mul_diagonal`, `Matrix.diagonal_mul`); if `(σ_N)_{xy} ≠ 0` the types of `x` and `y` agree
(`sigma_entry_eq_zero`) and `prod_comp_eq_prod_pow_typeCount` closes the goal. -/
theorem sigma_commute_diag (D' : Fin d → ℂ) :
    Commute (sigmaW d N) (tpow N (Matrix.diagonal D')) := by
  rw [tpow_diagonal, commute_diagonal_iff]
  intro x y
  show sigmaW d N x y * (∏ s, D' (y s) - ∏ s, D' (x s)) = 0
  by_cases hxy : sigmaW d N x y = 0
  · rw [hxy, zero_mul]
  · have htype : ∀ a, typeCount a x = typeCount a y := fun a => by
      by_contra hne
      exact hxy (sigma_entry_eq_zero ⟨a, hne⟩)
    rw [prod_comp_eq_prod_pow_typeCount D' x, prod_comp_eq_prod_pow_typeCount D' y]
    simp only [htype, sub_self, mul_zero]

/-- **UB B9a, C3.**  `σ_N` commutes with `τ^{⊗N}` for every Hermitian `τ`.

Proof sketch (`UBSchurA.commute_tpow_conj`, `commute_tpow_herm`).  Spectral theorem
`τ = W D' W†` (`hτ.spectral_theorem`, `Unitary.conjStarAlgAut_apply`, `W = eigenvectorUnitary`);
by `tpow_mul`, `τ^{⊗N} = W^{⊗N} D'^{⊗N} (W†)^{⊗N}`, and each factor commutes with `σ_N`
(`sigmaW_commute_tpow` for `W` and `W†` (`Unitary.star_mem`), `sigma_commute_diag`). -/
theorem sigma_commute_tpow_herm {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.IsHermitian) :
    Commute (sigmaW d N) (tpow N τ) := by
  rw [hτ.spectral_theorem, Unitary.conjStarAlgAut_apply, ← tpow_mul, ← tpow_mul]
  exact ((sigmaW_commute_tpow N hτ.eigenvectorUnitary.2).mul_right
    (sigma_commute_diag _)).mul_right
    (sigmaW_commute_tpow N (Unitary.star_mem hτ.eigenvectorUnitary.2))

/-- **UB B9a, C3 for every complex matrix.**  `σ_N` commutes with `A^{⊗N}` for every `A`.

Proof sketch (`UBSchurA.commute_tpow_line`, `commute_tpow_of_commute_tpow_unitary`).  Write
`A = H₁ + i H₂` with `H₁ = (A + A†)/2` and `H₂ = −(i/2)(A − A†)`.  For real `t`, `H₁ + t H₂` is
Hermitian, so `[σ_N, (H₁ + t H₂)^{⊗N}] = 0` (`sigma_commute_tpow_herm`).  Each entry of the
commutator `[σ_N, (H₁ + w H₂)^{⊗N}]` is a polynomial in `w ∈ ℂ` (`∑_c` of products of
`C _ + X * C _`); it vanishes on the infinite set `ℝ ⊆ ℂ`, so it is `0`
(`Polynomial.eq_zero_of_infinite_isRoot`), and `w = i` gives the claim. -/
theorem sigma_commute_tpow (A : Matrix (Fin d) (Fin d) ℂ) :
    Commute (sigmaW d N) (tpow N A) := by
  have hdec : A = (2⁻¹ : ℂ) • (A + Aᴴ) + Complex.I • ((-(2⁻¹ * Complex.I)) • (A - Aᴴ)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination ((A i j - Aᴴ i j) / 2) * Complex.I_sq
  rw [hdec]
  apply commute_tpow_line (sigmaW d N)
  intro t
  apply sigma_commute_tpow_herm
  apply Matrix.IsHermitian.ext
  intro i j
  have h2 : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have ht : star (t : ℂ) = t := Complex.conj_ofReal t
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    smul_eq_mul, star_add, star_mul', star_sub, star_neg, star_star, h2, hI, ht]
  ring

end TypeDiag

/-! ### The derivative and the expectation over `τ` (B9a, C4) -/

section Derivative

variable {d N' : ℕ}

/-- **UB B9a, C4.**  `σ_N` commutes with `∑_s H_s ⊗ τ^{⊗(N−1)}_ŝ`, the derivative of
`ε ↦ (τ + εH)^{⊗N}` at `ε = 0` (`hasDerivAt_tpow_apply`), for all `τ` and `H`: every
`(τ + εH)^{⊗N}` commutes with `σ_N` (`sigma_commute_tpow`).  The plan's hypothesis
`hτ : τ.IsHermitian` is not needed (module docstring, deviations). -/
theorem sigma_commute_deriv (τ H : Matrix (Fin d) (Fin d) ℂ) :
    Commute (sigmaW d (N' + 1)) (∑ s : Fin (N' + 1), slotKron s H (tpow N' τ)) := by
  refine UBTensorCommuteAux.commute_of_hasDerivAt
    (F := fun ε : ℝ => tpow (N' + 1) (τ + ε • H)) (fun _ => sigma_commute_tpow _)
    fun x y => ?_
  rw [Matrix.sum_apply]
  exact hasDerivAt_tpow_apply τ H x y

/-- **UB B9a, C4 after the expectation over `τ`.**  `σ_N` commutes with `∑_s K_s ⊗ σ_{N−1,ŝ}` for
every `K`: `σ_{N−1} = E τ^{⊗(N−1)}` (`sigmaW_eq_wexpM`), the slot factor and the sum come out of
the expectation (`slotKron_wexpM`, `wexpM_sum`, `WIntegrable.slotKron_left`,
`wIntegrable_tpow_tau`), and `commute_wexpM` applies `sigma_commute_deriv` at each `τ`. -/
theorem sigma_commute_sum_slotKron_sigma (K : Matrix (Fin d) (Fin d) ℂ) :
    Commute (sigmaW d (N' + 1)) (∑ s : Fin (N' + 1), slotKron s K (sigmaW d N')) := by
  have hF : ∀ s ∈ (Finset.univ : Finset (Fin (N' + 1))),
      WIntegrable fun z : HE d => slotKron s K (tpow N' (tau z)) :=
    fun s _ => (wIntegrable_tpow_tau N').slotKron_left s K
  rw [sigmaW_eq_wexpM d N']
  simp only [slotKron_wexpM]
  rw [← wexpM_sum _ hF]
  exact commute_wexpM (WIntegrable.sum _ hF) fun z _ => sigma_commute_deriv (tau z) K

/-- **UB B9a, C4, the plan's form.**  `[σ_N, ∑_s (E_ij)_s ⊗ σ_{N−1,ŝ}] = 0`.  The second matrix is
the `(i, j)` target block of `∑_s |Ω⟩⟨Ω|_{𝒯ℐ_s} ⊗ σ_{N−1,ŝ}` (`targetBlock_omegaSlot`). -/
theorem sigma_commute_marginal_block (i j : Fin d) :
    Commute (sigmaW d (N' + 1))
      (∑ s : Fin (N' + 1), slotKron s (Matrix.single i j 1) (sigmaW d N')) :=
  sigma_commute_sum_slotKron_sigma _

end Derivative

/-! ### `[L, ω] = 0` (B9a, step 5) -/

section Omega

variable {d N' : ℕ} [NeZero d]

/-- **UB B9a, step 5, before removing `σ^{1/2}`.**  `σ^{1/2} L σ^{1/2}` commutes with
`ω = 1 ⊗ σ_N`.  By B7.1 (`rt_Lop_rt`) it is `N⁻¹ ∑_s |Ω⟩⟨Ω|_{𝒯ℐ_s} ⊗ σ_{N−1,ŝ} − ω`; the
`(i, j)` target block of the first term is `N⁻¹ ∑_s (E_ij)_s ⊗ σ_{N−1,ŝ}`
(`targetBlock_omegaSlot`), which commutes with `σ_N` (`sigma_commute_marginal_block`), and
`commute_one_kronecker_of_targetBlock` assembles the blocks. -/
theorem rt_Lop_rt_commute_omega :
    Commute (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').rt) * Lop d N' *
        ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').rt))
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sigmaW d (N' + 1)) := by
  rw [rt_Lop_rt]
  refine Commute.sub_left (commute_one_kronecker_of_targetBlock fun i j => ?_) (Commute.refl _)
  rw [targetBlock_smul, targetBlock_sum]
  simp only [targetBlock_omegaSlot]
  exact (sigma_commute_marginal_block i j).symm.smul_left _

/-- **UB B9a, step 5 (`[L, ω] = 0`).**  `L` commutes with `ω = 1 ⊗ σ_N`:
`L = σ^{-1/2} (σ^{1/2} L σ^{1/2}) σ^{-1/2}` (`irt_rt`, `rt_irt`), and
`σ^{-1/2} = 1 ⊗ cfc invSqrtFn σ_N` commutes with `ω` (`TC.commute_cfc`). -/
theorem Lop_commute_omega :
    Commute (Lop d N') ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sigmaW d (N' + 1)) := by
  have hirt : Commute ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').irt)
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sigmaW d (N' + 1)) := by
    rw [middleData_irt]
    exact UBTensorCommuteAux.commute_one_kronecker
      (TC.commute_cfc (Commute.refl (sigmaW d (N' + 1))) TC.invSqrtFn).symm
  have h1 : ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').irt) *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').rt) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, (middleData d N').irt_rt,
      Matrix.one_kronecker_one]
  have h2 : ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').rt) *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').irt) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, (middleData d N').rt_irt,
      Matrix.one_kronecker_one]
  have hL : Lop d N' = ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').irt) *
      (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').rt) * Lop d N' *
        ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').rt)) *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (middleData d N').irt) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, h2,
      Matrix.mul_one]
  rw [hL]
  exact (hirt.mul_left rt_Lop_rt_commute_omega).mul_left hirt

/-- `[ω, L] = 0`, in the order of the hypothesis of `TC.commute_cfc` and `TC.commute_specProj`. -/
theorem omega_commute_Lop :
    Commute ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sigmaW d (N' + 1)) (Lop d N') :=
  (Lop_commute_omega (d := d) (N' := N')).symm

/-- `ω` commutes with every real function `g(L)` (UB G6). -/
theorem omega_commute_cfc_Lop (g : ℝ → ℝ) :
    Commute ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sigmaW d (N' + 1)) (cfc g (Lop d N')) :=
  TC.commute_cfc omega_commute_Lop g

/-- `ω` commutes with the spectral projections of `L` (the common eigenbasis of UB G6). -/
theorem omega_commute_specProj_Lop (ℓ : ℝ) :
    Commute ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sigmaW d (N' + 1)) (TC.specProj (Lop d N') ℓ) :=
  TC.commute_specProj omega_commute_Lop ℓ

end Omega

end

end Indefinite.UB
