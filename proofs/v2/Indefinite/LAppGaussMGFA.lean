import Indefinite.LAppGaussMoments
import Mathlib.LinearAlgebra.Lagrange

/-!
# Gamma moment generating functions of the Gaussian compression, part A: directions and frames

First part of the Tier C module `LAppGaussMGF` (sub-project X7, `[H12]`, flags FL14 and FL36):
the joint MGF in the product occupation basis, the directional count projections `P_K^{(z)}`,
the directional MGF `𝒯(e^{s z†Dz})` and the block diagonality of compressions of functions of
`z†Dz`. The second part (`LAppGaussMGF`: the trace MGF, the measures `ν_ξ`, their MGFs and the
gamma tails) imports this file. Consumers import only `LAppGaussMGF`. The
boundary between the modules occurs after
`countProj_commute_gaussTs`.

**Paper.** Appendix E (`sections/sampling.tex`), subsection `app:counts`, with the resolution of
Appendix D (`sections/weights.tex`, subsection `app:gaussian-moments`: `q(g) = g^{⊗k}/√(k!)`,
`𝒯(f) = ∫ f(g) ⊗ |q(g)⟩⟨q(g)| dμ(g)`, `h = n`) and `D = gg†`: the law of `z†Dz` is the count in
direction `z` followed by a unit-scale gamma variable of shape `n` plus that count (rotate `z` to
the first coordinate; in the occupation basis the squared moduli are independent gamma variables
of shapes `1 + k_{ij}`); the gamma draws are conditionally independent given the counts.

**Plan.** lower-bound appendix outline:
* §5.1, module `LAppGaussMGF` (`T_exp_direction`, `T_exp_joint`; `T_exp_trace` and the tails are
  in the second part);
* `[H12]` (Part 1.D) and its proof (Part 2.D), steps (2) rotate `z` to `e_1`
  (`q((V ⊗ W) g) = (V ⊗ W)^{⊗k} q(g)`, invariance of `μ`), (3) diagonality in the occupation
  basis (phase invariance per mode), entries `∏ⱼ (1 - s)^{-(1 + n_{zj})}`, hence
  `𝒯(e^{s z†Dz}) = ∑_K (1 - s)^{-(n + K)} P_K^{(z)}`, (4) the joint version (FL14);
* Appendix A, flag FL14 (joint MGF over the product occupation basis); Part 3, E5.

Tier C outline: Part 5.6 (row `LAppGaussMGF`: imports `LAppGaussMoments`; X7 with FL14,
FL36) and Part 6, row X7 ("gamma MGF ([H12])").

## Names (plan → Lean)

As in `LAppGaussRes` and `LAppGaussMoments`, the plan's `T` is `gaussTs` (scalar integrands).

| plan | here |
|---|---|
| `‖g‖ ^ 2` (Euclidean), `re ⟪z, (g * gᴴ) *ᵥ z⟫` | `gaussNormSq g`, `gaussDirVar z g` |
| `T_exp_joint` (with a frame) | `gaussTs_exp_joint` (frame `W`); `gaussTs_exp_joint_diag` (`W = 1`) |
| `occProj occ` | `occProj k W p` |
| `countProj z K` | `countProj k z K` (`dirCount k z` is the count operator `N_z`) |
| `T_exp_direction` | `gaussTs_exp_direction` |
| (step (3), block diagonality) | `countProj_commute_gaussTs` |

## Conventions

* Exponents are real powers, e.g. `(1 - s) ^ (-((h : ℝ) + K))`, as in the tail lemmas of
  `LAppChernoff` (`tail_of_mgf`, `gamma_binomial_tail`); the bases are positive (`s < 1`).
  Upstream `cgaussPi_exp_sum_monomial` uses integer powers (`Real.rpow_intCast`).
* `c` is the leg type, `h = Fintype.card c`, the Gaussian coordinates are `ι = c × c` (`(i, α)` is
  the entry `g_{iα}`, the first component is the first leg). A *unit* direction is `z : c → ℂ`
  with `star z ⬝ᵥ z = 1`; it forces `c` to be nonempty.
* `dirCount k z = dΓ(|z⟩⟨z| ⊗ 1)` (`symOneBody`) counts the particles whose first leg is in the
  state `z`; `countProj k z K` is the Lagrange polynomial `∏_{j ≤ k, j ≠ K} (N_z - j)/(K - j)` of
  it. This definition involves no choice of rotation and is transported by linear compressions
  that respect products (e.g. `LAppSymExt.symExtComp`). For a unit `z` it is the spectral
  projection of `N_z` on the eigenvalue `K` (`countProj_eq_conj`): orthogonal projections summing
  to `1` over `K = 0, …, k` and vanishing for `K > k`.
* A frame is a unitary `W` of `ℂ^ι`, the rotated coordinates are `W *ᵥ g`, and
  `occProj k W p = W_symᴴ |p⟩⟨p| W_sym`, `W_sym = ICO.MHSymmetric.occupationRotation W k`, as in
  `gaussTs_comp_unitary`. If `z` is the column `i₀` of a unitary `V`, the rotated coordinates are
  `(Vᴴ ⊗ 1) g` and the count in direction `z` is the row sum `rowCount i₀ p`.

## Consumers

* Part B (`LAppGaussMGF`): the MGFs of `ν_ξ`, the sector decomposition, the tails.
* `LAppCounts` (`gamma_mgf_counts`, `[H13]`), `LAppSignedL` (`[H22](3)`), `LAppGenerator`
  (`[H25]`): `gaussTs_exp_direction`, `countProj` and its algebra, `gaussTs_exp_joint` (FL14).

## Proof routes

* `gaussTs_exp_joint_diag`: entrywise; `gaussQ` is `∏ gₓ^{pₓ} / √(∏ pₓ!)`, then
  `cgaussPi_exp_sum_monomial` (`if a = b then ∏ (aₓ)! (1 - sₓ)^{-(aₓ+1)} else 0`), `Subtype.ext`.
* `gaussTs_exp_joint`: `gaussTs_comp_unitary` (integrability by `gaussTsIntegrable_of_norm_le`
  with `max 0 (max_x sₓ) < 1`), the diagonal as `∑ₚ dₚ • single p p 1`.
* `dirCount_eq_conj`: `symOneBody_conj_unitary` with `legUnitary V`,
  `(V ⊗ 1)(single i₀ i₀ 1 ⊗ 1)(V ⊗ 1)ᴴ = vecMulVec z (star z) ⊗ 1`,
  `single i₀ i₀ 1 ⊗ 1 = ∑_α single (i₀, α) (i₀, α) 1` and `symOneBody_single_self`.
* `countProj_eq_conj`: `Polynomial.aeval` commutes with conjugation by a unitary and acts
  entrywise on diagonal matrices; `Lagrange.eval_basis_self`, `Lagrange.eval_basis_of_ne`, and for
  `K > k` the factor `j = rowCount i₀ p` of the basis polynomial (`rowCount_le`).
* `gaussTs_exp_direction`: `exists_unitary_col`; `z†Dz = Σ_α |((Vᴴ ⊗ 1) g)_{(i₀,α)}|²`
  (`gaussDirVar_eq_sum`); `gaussTs_comp_unitary` with `star (legUnitary V)` and
  `occupationRotation_star`; `gaussTs_exp_joint_diag` with `sₓ = s·[x.1 = i₀]`;
  `countProj_eq_conj`.
* `countProj_commute_gaussTs`: the same rotation; a function of `Σ_α |g_{(i₀,α)}|²` has a diagonal
  compression (substitute `diagonal (e^{iθ})` in `integral_cgaussPi_comp_mulVec`: the entry
  `(p, p')` gets the factor `e^{iθ·(p - p')}`); diagonal matrices commute. Integrability is
  transported along the rotation (`gaussQ_mulVec_unitary`).
-/

namespace Indefinite.LApp

open MeasureTheory ComplexConjugate QIT
open scoped Nat Matrix ComplexOrder MatrixOrder Kronecker

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {c : Type*} [Fintype c] [DecidableEq c]

/-! ### Helpers on occupation rotations -/

namespace LAppGaussMGFAAux

/-- The occupation rotation is unitary (right inverse from ICO's `occupationRotation_gram`). -/
theorem occupationRotation_mul_conjTranspose (W : Matrix.unitaryGroup ι ℂ) (k : ℕ) :
    ICO.MHSymmetric.occupationRotation W k * (ICO.MHSymmetric.occupationRotation W k)ᴴ = 1 :=
  mul_eq_one_comm.mp (ICO.MHSymmetric.occupationRotation_gram W k)

/-- The occupation rotation of the inverse is the adjoint. -/
theorem occupationRotation_star (W : Matrix.unitaryGroup ι ℂ) (k : ℕ) :
    ICO.MHSymmetric.occupationRotation (star W) k =
      (ICO.MHSymmetric.occupationRotation W k)ᴴ := by
  rw [Unitary.star_eq_inv]
  simp only [ICO.MHSymmetric.occupationRotation, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, unitaryTensorPowerMatrix_conjTranspose, Matrix.mul_assoc]

/-! #### Conjugation algebra -/

theorem star_eq_conj (z : ℂ) : star z = conj z := rfl

theorem gaussQ_mul_conj_eq (k : ℕ) (g : ι → ℂ) (p p' : TensorPowerProfile ι k) :
    gaussQ k g p * conj (gaussQ k g p') =
      (∏ x, g x ^ p.1 x) * conj (∏ x, g x ^ p'.1 x) *
        ((Real.sqrt (∏ x, ((p.1 x)! : ℝ)) : ℂ)⁻¹ *
          (Real.sqrt (∏ x, ((p'.1 x)! : ℝ)) : ℂ)⁻¹) := by
  simp only [gaussQ, map_div₀, Complex.conj_ofReal]
  ring

theorem re_star_dotProduct_self {n : Type*} [Fintype n] (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, star_eq_conj, Complex.conj_mul']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem measurableEmbedding_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix.unitaryGroup n ℂ) :
    MeasurableEmbedding (fun g : n → ℂ => (W : Matrix n n ℂ) *ᵥ g) := by
  let e : (n → ℂ) ≃ᵐ (n → ℂ) :=
    { toFun := fun g => (W : Matrix n n ℂ) *ᵥ g
      invFun := fun g => star (W : Matrix n n ℂ) *ᵥ g
      left_inv := fun g => by
        show star (W : Matrix n n ℂ) *ᵥ ((W : Matrix n n ℂ) *ᵥ g) = g
        rw [Matrix.mulVec_mulVec, Unitary.star_mul_self_of_mem W.2, Matrix.one_mulVec]
      right_inv := fun g => by
        show (W : Matrix n n ℂ) *ᵥ (star (W : Matrix n n ℂ) *ᵥ g) = g
        rw [Matrix.mulVec_mulVec, Unitary.mul_star_self_of_mem W.2, Matrix.one_mulVec]
      measurable_toFun :=
        Continuous.measurable (show Continuous fun g : n → ℂ => (W : Matrix n n ℂ) *ᵥ g by
          fun_prop)
      measurable_invFun :=
        Continuous.measurable (show Continuous fun g : n → ℂ => star (W : Matrix n n ℂ) *ᵥ g by
          fun_prop) }
  exact e.measurableEmbedding

/-- `U A Uᴴ · U B Uᴴ = U (A B) Uᴴ` for an isometry `U`. -/
theorem conj_mul_conj {n : Type*} [Fintype n] [DecidableEq n] (U A B : Matrix n n ℂ)
    (hU : Uᴴ * U = 1) :
    U * A * Uᴴ * (U * B * Uᴴ) = U * (A * B) * Uᴴ := by
  calc U * A * Uᴴ * (U * B * Uᴴ) = U * A * (Uᴴ * U) * B * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (A * B) * Uᴴ := by
        rw [hU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

theorem conj_conj_cancel {n : Type*} [Fintype n] [DecidableEq n] (U T : Matrix n n ℂ)
    (hU : U * Uᴴ = 1) :
    U * (Uᴴ * T * U) * Uᴴ = T := by
  calc U * (Uᴴ * T * U) * Uᴴ = U * Uᴴ * T * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = T := by rw [hU, Matrix.one_mul, Matrix.mul_one]

/-- A conjugated diagonal matrix as a combination of conjugated matrix units. -/
theorem conj_diagonal_eq_sum {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (d : n → ℂ) :
    A * Matrix.diagonal d * B = ∑ p, d p • (A * Matrix.single p p (1 : ℂ) * B) := by
  rw [← Matrix.sum_single_eq_diagonal, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show Matrix.single p p (d p) = d p • Matrix.single p p (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], Matrix.mul_smul, Matrix.smul_mul]

/-- Powers of a unitary conjugate of a diagonal matrix. -/
theorem pow_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (d : n → ℂ) (m : ℕ) :
    (U * Matrix.diagonal d * Uᴴ) ^ m = U * Matrix.diagonal (fun x => d x ^ m) * Uᴴ := by
  induction m with
  | zero =>
    simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hU2]
  | succ m ih =>
    rw [pow_succ, ih, conj_mul_conj U _ _ hU1, Matrix.diagonal_mul_diagonal]
    simp only [pow_succ]

/-- Polynomials commute with unitary conjugation and act entrywise on diagonal matrices. -/
theorem aeval_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (d : n → ℂ) (P : Polynomial ℂ) :
    Polynomial.aeval (U * Matrix.diagonal d * Uᴴ) P =
      U * Matrix.diagonal (fun x => P.eval (d x)) * Uᴴ := by
  have hD : Matrix.diagonal (fun x => P.eval (d x)) =
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i • Matrix.diagonal (fun x => d x ^ i) := by
    ext x y
    rw [Matrix.sum_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
        Polynomial.eval_eq_sum_range]
    · simp [hxy]
  rw [Polynomial.aeval_eq_sum_range, hD, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_conj_diagonal U hU1 hU2, Matrix.mul_smul, Matrix.smul_mul]

/-- Products of diagonal indicator matrices of the level sets of `r`. -/
theorem diagonal_indicator_mul {n : Type*} [Fintype n] [DecidableEq n] (r : n → ℕ)
    (K K' : ℕ) :
    Matrix.diagonal (fun p => if r p = K then (1 : ℂ) else 0) *
        Matrix.diagonal (fun p => if r p = K' then (1 : ℂ) else 0) =
      if K = K' then Matrix.diagonal (fun p => if r p = K then (1 : ℂ) else 0) else 0 := by
  rw [Matrix.diagonal_mul_diagonal]
  split_ifs with hKK
  · subst hKK
    congr 1
    funext p
    split_ifs <;> simp
  · rw [← Matrix.diagonal_zero]
    congr 1
    funext p
    split_ifs with h1 h2 <;> simp_all

/-- A conjugated diagonal matrix that is a function of a bounded level `r` splits over the level
sets. -/
theorem conj_diagonal_sum_indicator {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (r : n → ℕ) (k : ℕ) (hr : ∀ p, r p ≤ k) (f : ℕ → ℂ) :
    U * Matrix.diagonal (fun p => f (r p)) * Uᴴ =
      ∑ K ∈ Finset.range (k + 1),
        f K • (U * Matrix.diagonal (fun p => if r p = K then (1 : ℂ) else 0) * Uᴴ) := by
  have hD : Matrix.diagonal (fun p => f (r p)) =
      ∑ K ∈ Finset.range (k + 1),
        f K • Matrix.diagonal (fun p => if r p = K then (1 : ℂ) else 0) := by
    ext p q
    rw [Matrix.sum_apply]
    by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (hr p)))]
    · simp [hpq]
  rw [hD, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Conjugates of diagonal matrices by the same isometry commute. -/
theorem conj_diagonal_commute {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : Uᴴ * U = 1) (d d' : n → ℂ) :
    U * Matrix.diagonal d * Uᴴ * (U * Matrix.diagonal d' * Uᴴ) =
      U * Matrix.diagonal d' * Uᴴ * (U * Matrix.diagonal d * Uᴴ) := by
  rw [conj_mul_conj U _ _ hU, conj_mul_conj U _ _ hU, (Matrix.commute_diagonal d d').eq]

omit [DecidableEq c] in
/-- The quadratic form of `D = gg†` as a sum of squares. -/
theorem star_dotProduct_gaussD_mulVec_eq_sum (z : c → ℂ) (g : c × c → ℂ) :
    star z ⬝ᵥ (gaussD g *ᵥ z) = ((∑ α, ‖∑ i, conj (z i) * g (i, α)‖ ^ 2 : ℝ) : ℂ) := by
  have h : ∀ α, (((‖∑ i, conj (z i) * g (i, α)‖ ^ 2 : ℝ)) : ℂ) =
      ∑ i, ∑ j, conj (z i) * g (i, α) * (z j * conj (g (j, α))) := by
    intro α
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    simp only [map_mul, Complex.conj_conj]
  rw [Complex.ofReal_sum]
  simp only [h]
  calc star z ⬝ᵥ (gaussD g *ᵥ z)
      = ∑ i, ∑ j, ∑ α, conj (z i) * g (i, α) * (z j * conj (g (j, α))) := by
        simp only [dotProduct, Matrix.mulVec, gaussD_apply, Pi.star_apply, Complex.star_def,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun α _ => by ring
    _ = ∑ i, ∑ α, ∑ j, conj (z i) * g (i, α) * (z j * conj (g (j, α))) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ α, ∑ i, ∑ j, conj (z i) * g (i, α) * (z j * conj (g (j, α))) := Finset.sum_comm

omit [DecidableEq c] in
/-- A unit vector forces a nonempty index type. -/
theorem nonempty_of_unit {z : c → ℂ} (hz : star z ⬝ᵥ z = 1) : Nonempty c := by
  rcases isEmpty_or_nonempty c with h | h
  · exfalso
    have h0 : star z ⬝ᵥ z = 0 := by simp [dotProduct, Finset.univ_eq_empty]
    rw [h0] at hz
    exact zero_ne_one hz
  · exact h

/-- The monomials of `q(Wg)` for a diagonal `W`. -/
theorem gaussQ_diagonal_mulVec (k : ℕ) (u g : ι → ℂ) (p : TensorPowerProfile ι k) :
    gaussQ k (Matrix.diagonal u *ᵥ g) p = (∏ x, u x ^ p.1 x) * gaussQ k g p := by
  simp only [gaussQ, Matrix.mulVec_diagonal, mul_pow, Finset.prod_mul_distrib, mul_div_assoc]

theorem norm_eq_one_of_mul_star {w : ℂ} (h : w * star w = 1) : ‖w‖ = 1 := by
  have h2 : ((‖w‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    exact h
  have h3 : ‖w‖ ^ 2 = 1 := by exact_mod_cast h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).mp h3

theorem exp_phase_mul_conj (θ : ℝ) (n n' : ℕ) :
    Complex.exp (θ * Complex.I) ^ n * conj (Complex.exp (θ * Complex.I) ^ n') =
      Complex.exp ((((n : ℝ) - n') * θ : ℝ) * Complex.I) := by
  rw [map_pow, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Phase invariance gives diagonality.** If `H` is invariant under the diagonal phase
unitaries, the off-diagonal entries of `𝒯(H)` vanish. -/
theorem gaussTs_apply_eq_zero_of_phase (k : ℕ) {H : (ι → ℂ) → ℂ}
    (hH : ∀ u : ι → ℂ, (∀ x, u x * star (u x) = 1) → ∀ g, H (Matrix.diagonal u *ᵥ g) = H g)
    {p p' : TensorPowerProfile ι k} (hpp : p ≠ p') : gaussTs k H p p' = 0 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, p.1 x₀ ≠ p'.1 x₀ := by
    by_contra h
    push Not at h
    exact hpp (Subtype.ext (funext h))
  have hm0 : ((p.1 x₀ : ℝ) - (p'.1 x₀ : ℝ)) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hx₀
  obtain ⟨θ, hθ⟩ : ∃ θ : ι → ℝ, ∀ x,
      θ x = if x = x₀ then Real.pi / ((p.1 x₀ : ℝ) - (p'.1 x₀ : ℝ)) else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu_def⟩ : ∃ u : ι → ℂ, ∀ x, u x = Complex.exp ((θ x : ℂ) * Complex.I) :=
    ⟨_, fun _ => rfl⟩
  have hu : ∀ x, u x * star (u x) = 1 := fun x => by
    rw [hu_def, star_eq_conj, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I,
      Complex.ofReal_one, one_pow]
  have hprod : ∀ n : ι → ℕ, ∏ x, u x ^ n x = u x₀ ^ n x₀ := by
    intro n
    rw [Finset.prod_eq_single x₀]
    · intro b _ hb
      rw [hu_def, hθ, if_neg hb, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_pow]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hphase : (∏ x, u x ^ p.1 x) * conj (∏ x, u x ^ p'.1 x) = -1 := by
    rw [hprod, hprod, hu_def, hθ, if_pos rfl, exp_phase_mul_conj, mul_div_cancel₀ _ hm0,
      Complex.exp_pi_mul_I]
  have key := integral_cgaussPi_comp_mulVec (QIT.diagonalPhaseUnitary u hu)
    (fun g => H g * (gaussQ k g p * conj (gaussQ k g p')))
  have hfac : ∀ g : ι → ℂ,
      H (((QIT.diagonalPhaseUnitary u hu : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) *ᵥ g) *
        (gaussQ k (((QIT.diagonalPhaseUnitary u hu : Matrix.unitaryGroup ι ℂ) :
            Matrix ι ι ℂ) *ᵥ g) p *
          conj (gaussQ k (((QIT.diagonalPhaseUnitary u hu : Matrix.unitaryGroup ι ℂ) :
            Matrix ι ι ℂ) *ᵥ g) p')) =
      -(H g * (gaussQ k g p * conj (gaussQ k g p'))) := by
    intro g
    have hW : ((QIT.diagonalPhaseUnitary u hu : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) =
        Matrix.diagonal u := rfl
    rw [hW, hH u hu g, gaussQ_diagonal_mulVec, gaussQ_diagonal_mulVec, map_mul]
    calc H g * ((∏ x, u x ^ p.1 x) * gaussQ k g p *
          (conj (∏ x, u x ^ p'.1 x) * conj (gaussQ k g p')))
        = ((∏ x, u x ^ p.1 x) * conj (∏ x, u x ^ p'.1 x)) *
            (H g * (gaussQ k g p * conj (gaussQ k g p'))) := by ring
      _ = -(H g * (gaussQ k g p * conj (gaussQ k g p'))) := by rw [hphase]; ring
  simp only [hfac, integral_neg] at key
  rw [gaussTs_apply]
  linear_combination (-1 / 2 : ℂ) * key

/-- The scalar compression of `exp (∑ₓ sₓ |gₓ|²)` is well defined. -/
theorem gaussTsIntegrable_exp_sum (k : ℕ) (s : ι → ℝ) (hs : ∀ x, s x < 1) :
    GaussTsIntegrable k (fun g : ι → ℂ => (Real.exp (∑ x, s x * ‖g x‖ ^ 2) : ℂ)) := by
  intro p p'
  refine ((integrable_cgaussPi_exp_sum_monomial s hs p.1 p'.1).mul_const
    ((Real.sqrt (∏ x, ((p.1 x)! : ℝ)) : ℂ)⁻¹ *
      (Real.sqrt (∏ x, ((p'.1 x)! : ℝ)) : ℂ)⁻¹)).congr (ae_of_all _ fun g => ?_)
  simp only [gaussQ_mul_conj_eq]
  ring

end LAppGaussMGFAAux

open LAppGaussMGFAAux

/-! ### The real variables `‖g‖²` and `z†Dz` -/

/-- The squared Euclidean norm `‖g‖² = ∑ₓ |gₓ|²` of the Gaussian vector (the norm of `ι → ℂ`
is the sup norm, so it is written out). -/
def gaussNormSq (g : ι → ℂ) : ℝ := ∑ x, ‖g x‖ ^ 2

omit [DecidableEq ι] in
theorem gaussNormSq_nonneg (g : ι → ℂ) : 0 ≤ gaussNormSq g :=
  Finset.sum_nonneg fun _ _ => by positivity

omit [DecidableEq ι] in
theorem continuous_gaussNormSq : Continuous (gaussNormSq : (ι → ℂ) → ℝ) := by
  show Continuous fun g : ι → ℂ => ∑ x, ‖g x‖ ^ 2
  exact continuous_finsetSum _ fun x _ => ((continuous_apply x).norm).pow 2

/-- The directional variable `z†Dz = ⟨z, gg† z⟩` (a real number). -/
def gaussDirVar (z : c → ℂ) (g : c × c → ℂ) : ℝ := (star z ⬝ᵥ (gaussD g *ᵥ z)).re

/-- `z†Dz = ∑_α |(z†g)_α|²`. -/
theorem gaussDirVar_eq_sum (z : c → ℂ) (g : c × c → ℂ) :
    gaussDirVar z g = ∑ α, ‖∑ i, conj (z i) * g (i, α)‖ ^ 2 := by
  rw [gaussDirVar, star_dotProduct_gaussD_mulVec_eq_sum, Complex.ofReal_re]

/-- The quadratic form `z†Dz` is real. -/
theorem ofReal_gaussDirVar (z : c → ℂ) (g : c × c → ℂ) :
    ((gaussDirVar z g : ℝ) : ℂ) = star z ⬝ᵥ (gaussD g *ᵥ z) := by
  rw [gaussDirVar_eq_sum, star_dotProduct_gaussD_mulVec_eq_sum]

theorem gaussDirVar_nonneg (z : c → ℂ) (g : c × c → ℂ) : 0 ≤ gaussDirVar z g := by
  rw [gaussDirVar_eq_sum]
  exact Finset.sum_nonneg fun _ _ => by positivity

/-- For a unit direction, `z†Dz ≤ Tr D = ‖g‖²` (Cauchy–Schwarz). -/
theorem gaussDirVar_le_gaussNormSq {z : c → ℂ} (hz : star z ⬝ᵥ z = 1) (g : c × c → ℂ) :
    gaussDirVar z g ≤ gaussNormSq g := by
  have hz1 : ∑ i, ‖z i‖ ^ 2 = 1 := by
    rw [← re_star_dotProduct_self, hz, Complex.one_re]
  rw [gaussDirVar_eq_sum, gaussNormSq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_le_sum fun α _ => ?_
  calc ‖∑ i, conj (z i) * g (i, α)‖ ^ 2
      ≤ (∑ i, ‖z i‖ * ‖g (i, α)‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_conj]
    _ ≤ (∑ i, ‖z i‖ ^ 2) * ∑ i, ‖g (i, α)‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = ∑ i, ‖g (i, α)‖ ^ 2 := by rw [hz1, one_mul]

theorem continuous_gaussDirVar (z : c → ℂ) : Continuous (gaussDirVar z) := by
  rw [show gaussDirVar z = fun g => ∑ α, ‖∑ i, conj (z i) * g (i, α)‖ ^ 2 from
    funext (gaussDirVar_eq_sum z)]
  exact continuous_finsetSum _ fun α _ =>
    ((continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply (i, α))).norm).pow 2

/-! ### Joint MGF in the product occupation basis (FL14) -/

/-- **Joint MGF, canonical frame.** The compression of `exp (∑ₓ sₓ |gₓ|²)` is diagonal in the
occupation basis with entries `∏ₓ (1 - sₓ)^{-(1 + pₓ)}`. -/
theorem gaussTs_exp_joint_diag (k : ℕ) (s : ι → ℝ) (hs : ∀ x, s x < 1) :
    gaussTs k (fun g : ι → ℂ => (Real.exp (∑ x, s x * ‖g x‖ ^ 2) : ℂ)) =
      Matrix.diagonal fun p : TensorPowerProfile ι k =>
        (((∏ x, (1 - s x) ^ (-((p.1 x : ℝ) + 1)) : ℝ)) : ℂ) := by
  ext p p'
  rw [gaussTs_apply, Matrix.diagonal_apply]
  have hrw : (fun g : ι → ℂ => (Real.exp (∑ x, s x * ‖g x‖ ^ 2) : ℂ) *
        (gaussQ k g p * conj (gaussQ k g p'))) =
      fun g => (Real.exp (∑ x, s x * ‖g x‖ ^ 2) : ℂ) *
          ((∏ x, g x ^ p.1 x) * conj (∏ x, g x ^ p'.1 x)) *
        ((Real.sqrt (∏ x, ((p.1 x)! : ℝ)) : ℂ)⁻¹ *
          (Real.sqrt (∏ x, ((p'.1 x)! : ℝ)) : ℂ)⁻¹) := by
    funext g
    rw [gaussQ_mul_conj_eq]
    ring
  rw [hrw, integral_mul_const, cgaussPi_exp_sum_monomial s hs p.1 p'.1]
  by_cases h : p = p'
  · subst h
    rw [if_pos rfl, if_pos rfl, Finset.prod_mul_distrib]
    have hP : (0 : ℝ) < ∏ x, ((p.1 x)! : ℝ) :=
      Finset.prod_pos fun x _ => by exact_mod_cast Nat.factorial_pos _
    have hsq : (Real.sqrt (∏ x, ((p.1 x)! : ℝ)) : ℂ) *
        (Real.sqrt (∏ x, ((p.1 x)! : ℝ)) : ℂ) = ∏ x, ((p.1 x)! : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hP.le]
      simp only [Complex.ofReal_prod, Complex.ofReal_natCast]
    have hne : (Real.sqrt (∏ x, ((p.1 x)! : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hP).ne'
    have hcancel : (∏ x, ((p.1 x)! : ℂ)) *
        ((Real.sqrt (∏ x, ((p.1 x)! : ℝ)) : ℂ)⁻¹ *
          (Real.sqrt (∏ x, ((p.1 x)! : ℝ)) : ℂ)⁻¹) = 1 := by
      rw [← hsq, mul_mul_mul_comm, mul_inv_cancel₀ hne, mul_one]
    have hfac : (∏ x, ((p.1 x)! : ℂ)) *
        (∏ x, (((1 - s x) ^ (-((p.1 x : ℤ) + 1)) : ℝ) : ℂ)) *
        ((Real.sqrt (∏ x, ((p.1 x)! : ℝ)) : ℂ)⁻¹ *
          (Real.sqrt (∏ x, ((p.1 x)! : ℝ)) : ℂ)⁻¹) =
        ∏ x, (((1 - s x) ^ (-((p.1 x : ℤ) + 1)) : ℝ) : ℂ) := by
      calc (∏ x, ((p.1 x)! : ℂ)) *
              (∏ x, (((1 - s x) ^ (-((p.1 x : ℤ) + 1)) : ℝ) : ℂ)) *
              ((Real.sqrt (∏ x, ((p.1 x)! : ℝ)) : ℂ)⁻¹ *
                (Real.sqrt (∏ x, ((p.1 x)! : ℝ)) : ℂ)⁻¹)
          = ((∏ x, ((p.1 x)! : ℂ)) *
              ((Real.sqrt (∏ x, ((p.1 x)! : ℝ)) : ℂ)⁻¹ *
                (Real.sqrt (∏ x, ((p.1 x)! : ℝ)) : ℂ)⁻¹)) *
              ∏ x, (((1 - s x) ^ (-((p.1 x : ℤ) + 1)) : ℝ) : ℂ) := by ring
        _ = ∏ x, (((1 - s x) ^ (-((p.1 x : ℤ) + 1)) : ℝ) : ℂ) := by rw [hcancel, one_mul]
    rw [hfac, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun x _ => ?_
    congr 1
    rw [← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  · rw [if_neg h, if_neg (fun h' => h (Subtype.ext h')), zero_mul]

/-- The projection on the occupation vector `p` in the frame `W`:
`W_symᴴ |p⟩⟨p| W_sym`, `W_sym = ICO.MHSymmetric.occupationRotation W k`. -/
def occProj (k : ℕ) (W : Matrix.unitaryGroup ι ℂ) (p : TensorPowerProfile ι k) :
    Matrix (TensorPowerProfile ι k) (TensorPowerProfile ι k) ℂ :=
  (ICO.MHSymmetric.occupationRotation W k)ᴴ * Matrix.single p p (1 : ℂ) *
    ICO.MHSymmetric.occupationRotation W k

theorem occProj_isHermitian (k : ℕ) (W : Matrix.unitaryGroup ι ℂ) (p : TensorPowerProfile ι k) :
    (occProj k W p).IsHermitian := by
  simp only [Matrix.IsHermitian, occProj, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_single, star_one, Matrix.mul_assoc]

theorem occProj_mul_occProj (k : ℕ) (W : Matrix.unitaryGroup ι ℂ)
    (p p' : TensorPowerProfile ι k) :
    occProj k W p * occProj k W p' = if p = p' then occProj k W p else 0 := by
  unfold occProj
  have hU : ((ICO.MHSymmetric.occupationRotation W k)ᴴ)ᴴ *
      (ICO.MHSymmetric.occupationRotation W k)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact occupationRotation_mul_conjTranspose W k
  have h := conj_mul_conj (ICO.MHSymmetric.occupationRotation W k)ᴴ
    (Matrix.single p p (1 : ℂ)) (Matrix.single p' p' (1 : ℂ)) hU
  rw [Matrix.conjTranspose_conjTranspose] at h
  rw [h]
  by_cases hpp : p = p'
  · subst hpp
    rw [if_pos rfl, Matrix.single_mul_single_same, mul_one]
  · rw [if_neg hpp, Matrix.single_mul_single_of_ne _ _ _ _ hpp, Matrix.mul_zero, Matrix.zero_mul]

theorem sum_occProj (k : ℕ) (W : Matrix.unitaryGroup ι ℂ) : ∑ p, occProj k W p = 1 := by
  simp only [occProj, ← Finset.sum_mul, ← Finset.mul_sum, Matrix.sum_single_one, Matrix.mul_one]
  exact ICO.MHSymmetric.occupationRotation_gram W k

/-- **Joint MGF (`T_exp_joint`, FL14).** In the frame `W` (rotated coordinates `W *ᵥ g`),
`𝒯(∏ₓ e^{sₓ |(Wg)ₓ|²}) = ∑_occ ∏ₓ (1 - sₓ)^{-(1 + occₓ)} P_occ`. -/
theorem gaussTs_exp_joint (k : ℕ) (W : Matrix.unitaryGroup ι ℂ) (s : ι → ℝ)
    (hs : ∀ x, s x < 1) :
    gaussTs k (fun g : ι → ℂ =>
        (Real.exp (∑ x, s x * ‖((W : Matrix ι ι ℂ) *ᵥ g) x‖ ^ 2) : ℂ)) =
      ∑ p : TensorPowerProfile ι k,
        (((∏ x, (1 - s x) ^ (-((p.1 x : ℝ) + 1)) : ℝ)) : ℂ) • occProj k W p := by
  rw [gaussTs_comp_unitary (gaussTsIntegrable_exp_sum k s hs) W, gaussTs_exp_joint_diag k s hs,
    conj_diagonal_eq_sum]
  rfl

/-! ### Directional counts -/

/-- The unitary `V ⊗ 1` of `ℂ^c ⊗ ℂ^c` (rotation of the first leg). -/
def legUnitary (V : Matrix.unitaryGroup c ℂ) : Matrix.unitaryGroup (c × c) ℂ :=
  ⟨(V : Matrix c c ℂ) ⊗ₖ (1 : Matrix c c ℂ), Matrix.kronecker_mem_unitary V.2 (one_mem _)⟩

theorem coe_legUnitary (V : Matrix.unitaryGroup c ℂ) :
    ((legUnitary V : Matrix.unitaryGroup (c × c) ℂ) : Matrix (c × c) (c × c) ℂ) =
      (V : Matrix c c ℂ) ⊗ₖ (1 : Matrix c c ℂ) :=
  rfl

/-- The occupation of the row `i` (first leg in the basis state `i`): `∑_α p (i, α)`. -/
def rowCount {k : ℕ} (i : c) (p : TensorPowerProfile (c × c) k) : ℕ := ∑ α, p.1 (i, α)

theorem rowCount_le {k : ℕ} (i : c) (p : TensorPowerProfile (c × c) k) : rowCount i p ≤ k := by
  have h := tensorPowerTypeProfile_sum_of_mem_profiles (a := c × c) k p.2
  rw [Fintype.sum_prod_type] at h
  exact (Finset.single_le_sum (f := fun i' => ∑ α, p.1 (i', α)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans_eq h

/-- The count operator in direction `z`: the second quantization `dΓ(|z⟩⟨z| ⊗ 1)` on
`Sym^k(ℂ^c ⊗ ℂ^c)` (occupation basis). -/
def dirCount (k : ℕ) (z : c → ℂ) :
    Matrix (TensorPowerProfile (c × c) k) (TensorPowerProfile (c × c) k) ℂ :=
  symOneBody k (Matrix.vecMulVec z (star z) ⊗ₖ (1 : Matrix c c ℂ))

/-- First moment, for comparison: `𝒯(z†Dz) = h ‖z‖² I + N_z` (`gaussTs_dir`). -/
theorem gaussTs_gaussDirVar (k : ℕ) (z : c → ℂ) :
    gaussTs k (fun g : c × c → ℂ => (gaussDirVar z g : ℂ)) =
      ((Fintype.card c : ℂ) * (star z ⬝ᵥ z)) • 1 + dirCount k z := by
  simp only [ofReal_gaussDirVar]
  exact gaussTs_dir k z

/-- The projection on count `K` in direction `z` (`P_K^{(z)}`): the Lagrange basis polynomial of
the nodes `0, …, k` at `K`, evaluated at the count operator. -/
def countProj (k : ℕ) (z : c → ℂ) (K : ℕ) :
    Matrix (TensorPowerProfile (c × c) k) (TensorPowerProfile (c × c) k) ℂ :=
  Polynomial.aeval (dirCount k z)
    (Lagrange.basis (Finset.range (k + 1)) (fun j : ℕ => (j : ℂ)) K)

/-- A unit vector is a column of a unitary matrix. -/
theorem exists_unitary_col {z : c → ℂ} (hz : star z ⬝ᵥ z = 1) (i₀ : c) :
    ∃ V : Matrix.unitaryGroup c ℂ, ∀ i, (V : Matrix c c ℂ) i i₀ = z i := by
  let v : EuclideanSpace ℂ c := WithLp.toLp 2 z
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hre := re_star_dotProduct_self z
      rw [hz, Complex.one_re] at hre
      exact hre.symm
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).mp hsq
  have horth : Orthonormal ℂ (({i₀} : Set c).restrict fun _ => v) := by
    rw [orthonormal_iff_ite]
    intro ⟨a, ha⟩ ⟨b, hb⟩
    have hab : a = b := by
      rw [Set.mem_singleton_iff] at ha hb
      exact ha.trans hb.symm
    have hsub : (⟨a, ha⟩ : ({i₀} : Set c)) = ⟨b, hb⟩ := Subtype.ext hab
    rw [if_pos hsub]
    change @inner ℂ (EuclideanSpace ℂ c) _ v v = 1
    rw [inner_self_eq_norm_sq_to_K, hv_norm]
    norm_num
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ c) = Fintype.card c := by
    simp [finrank_euclideanSpace]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  let M : Matrix c c ℂ := Matrix.of fun i j => b j i
  have hM : Mᴴ * M = 1 := by
    ext j j'
    have hinner : @inner ℂ (EuclideanSpace ℂ c) _ (b j) (b j') = if j = j' then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal j j'
    rw [Matrix.mul_apply, Matrix.one_apply, ← hinner, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Matrix.conjTranspose_apply, M, Matrix.of_apply, Pi.star_apply,
      mul_comm]
  have hmem : M ∈ Matrix.unitaryGroup c ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simpa only [Matrix.star_eq_conjTranspose] using hM
  refine ⟨⟨M, hmem⟩, fun i => ?_⟩
  show M i i₀ = z i
  simp only [M, Matrix.of_apply, hb i₀ (Set.mem_singleton i₀)]
  rfl

namespace LAppGaussMGFAAux

theorem conj_single_eq_vecMulVec (V : Matrix.unitaryGroup c ℂ) (i₀ : c) {z : c → ℂ}
    (hV : ∀ i, (V : Matrix c c ℂ) i i₀ = z i) :
    (V : Matrix c c ℂ) * Matrix.single i₀ i₀ (1 : ℂ) * (V : Matrix c c ℂ)ᴴ =
      Matrix.vecMulVec z (star z) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
    · simp only [Matrix.single_apply_same, mul_one, Matrix.conjTranspose_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, hV]
    · intro b _ hb
      simp [hb.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    have h0 : ((V : Matrix c c ℂ) * Matrix.single i₀ i₀ (1 : ℂ)) i a = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [ha.symm]
    rw [h0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem single_kronecker_one_eq_sum (i₀ : c) :
    Matrix.single i₀ i₀ (1 : ℂ) ⊗ₖ (1 : Matrix c c ℂ) =
      ∑ α : c, Matrix.single (i₀, α) (i₀, α) (1 : ℂ) := by
  ext ⟨i, α⟩ ⟨j, β⟩
  rw [Matrix.kronecker_apply, Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases hi : i₀ = i
  · subst hi
    by_cases hj : i₀ = j
    · subst hj
      by_cases hαβ : α = β
      · subst hαβ
        rw [Finset.sum_eq_single α]
        · simp
        · intro γ _ hγ
          simp [hγ]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · simp only [and_self, ↓reduceIte, hαβ, mul_zero]
        refine (Finset.sum_eq_zero fun γ _ => ?_).symm
        rw [Matrix.single_apply, if_neg]
        rintro ⟨h1, h2⟩
        exact hαβ ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).2)
    · simp only [true_and, hj, ↓reduceIte, zero_mul]
      refine (Finset.sum_eq_zero fun γ _ => ?_).symm
      rw [Matrix.single_apply, if_neg]
      rintro ⟨_, h2⟩
      exact hj (Prod.mk.inj h2).1
  · simp only [hi, false_and, ↓reduceIte, zero_mul]
    refine (Finset.sum_eq_zero fun γ _ => ?_).symm
    rw [Matrix.single_apply, if_neg]
    rintro ⟨h1, _⟩
    exact hi (Prod.mk.inj h1).1

theorem symOneBody_single_kronecker_one (k : ℕ) (i₀ : c) :
    symOneBody k (Matrix.single i₀ i₀ (1 : ℂ) ⊗ₖ (1 : Matrix c c ℂ)) =
      Matrix.diagonal (fun p : TensorPowerProfile (c × c) k => ((rowCount i₀ p : ℕ) : ℂ)) := by
  rw [single_kronecker_one_eq_sum, symOneBody_sum]
  simp_rw [symOneBody_single_self]
  ext p q
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.diagonal_apply_eq, rowCount, Nat.cast_sum, ↓reduceIte]
  · simp only [Matrix.diagonal_apply_ne _ hpq, hpq, ↓reduceIte, Finset.sum_const_zero]

theorem gaussDirVar_legUnitary_mulVec (V : Matrix.unitaryGroup c ℂ) (i₀ : c) {z : c → ℂ}
    (hV : ∀ i, (V : Matrix c c ℂ) i i₀ = z i) (g : c × c → ℂ) :
    gaussDirVar z ((legUnitary V : Matrix (c × c) (c × c) ℂ) *ᵥ g) = ∑ α, ‖g (i₀, α)‖ ^ 2 := by
  have hVz : (V : Matrix c c ℂ)ᴴ *ᵥ z = Pi.single i₀ 1 := by
    funext j
    have h1 : (V : Matrix c c ℂ)ᴴ * (V : Matrix c c ℂ) = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact V.2.1
    have h2 := congrFun (congrFun h1 j) i₀
    simp only [Matrix.mulVec, dotProduct, ← hV, Matrix.mul_apply, Matrix.one_apply,
      Pi.single_apply] at h2 ⊢
    exact h2
  have hD : star z ⬝ᵥ (gaussD ((legUnitary V : Matrix (c × c) (c × c) ℂ) *ᵥ g) *ᵥ z) =
      gaussD g i₀ i₀ := by
    have hDrot : gaussD ((legUnitary V : Matrix (c × c) (c × c) ℂ) *ᵥ g) =
        (V : Matrix c c ℂ) * gaussD g * (V : Matrix c c ℂ)ᴴ := by
      have h1 := gaussD_kronecker_mulVec (V : Matrix c c ℂ) (1 : Matrix.unitaryGroup c ℂ) g
      exact h1
    rw [hDrot]
    have h1 : ((V : Matrix c c ℂ) * gaussD g * (V : Matrix c c ℂ)ᴴ) *ᵥ z =
        (V : Matrix c c ℂ) *ᵥ (gaussD g *ᵥ ((V : Matrix c c ℂ)ᴴ *ᵥ z)) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h2 : star ((V : Matrix c c ℂ)ᴴ *ᵥ z) = star z ᵥ* (V : Matrix c c ℂ) := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [h1, Matrix.dotProduct_mulVec, ← h2, hVz]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.single_apply, apply_ite star,
      star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [gaussDirVar, hD, gaussD_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

end LAppGaussMGFAAux

/-- The count operator in the rotated frame: diagonal with the row sums `rowCount i₀`. -/
theorem dirCount_eq_conj (k : ℕ) (V : Matrix.unitaryGroup c ℂ) (i₀ : c) {z : c → ℂ}
    (hV : ∀ i, (V : Matrix c c ℂ) i i₀ = z i) :
    dirCount k z =
      ICO.MHSymmetric.occupationRotation (legUnitary V) k *
        Matrix.diagonal (fun p : TensorPowerProfile (c × c) k => ((rowCount i₀ p : ℕ) : ℂ)) *
        (ICO.MHSymmetric.occupationRotation (legUnitary V) k)ᴴ := by
  rw [← LAppGaussMGFAAux.symOneBody_single_kronecker_one k i₀, symOneBody_conj_unitary,
    coe_legUnitary, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    LAppGaussMGFAAux.conj_single_eq_vecMulVec V i₀ hV, dirCount]

/-- **Count projections in the rotated frame.** If `z` is the column `i₀` of a unitary `V`,
`P_K^{(z)}` is the conjugate of the projection on the occupations with row sum `K`. -/
theorem countProj_eq_conj (k : ℕ) (V : Matrix.unitaryGroup c ℂ) (i₀ : c) {z : c → ℂ}
    (hV : ∀ i, (V : Matrix c c ℂ) i i₀ = z i) (K : ℕ) :
    countProj k z K =
      ICO.MHSymmetric.occupationRotation (legUnitary V) k *
        Matrix.diagonal (fun p : TensorPowerProfile (c × c) k =>
          if rowCount i₀ p = K then (1 : ℂ) else 0) *
        (ICO.MHSymmetric.occupationRotation (legUnitary V) k)ᴴ := by
  unfold countProj
  rw [dirCount_eq_conj k V i₀ hV,
    aeval_conj_diagonal _ (ICO.MHSymmetric.occupationRotation_gram (legUnitary V) k)
      (occupationRotation_mul_conjTranspose (legUnitary V) k)]
  congr 2
  congr 1
  funext p
  have hr : rowCount i₀ p ∈ Finset.range (k + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (rowCount_le i₀ p))
  have hvs : Set.InjOn (fun j : ℕ => (j : ℂ)) (Finset.range (k + 1)) :=
    (Nat.cast_injective (R := ℂ)).injOn
  by_cases hrK : rowCount i₀ p = K
  · rw [if_pos hrK, ← hrK]
    exact Lagrange.eval_basis_self hvs hr
  · rw [if_neg hrK]
    exact Lagrange.eval_basis_of_ne (Ne.symm hrK) hr

theorem sum_countProj (k : ℕ) (z : c → ℂ) :
    ∑ K ∈ Finset.range (k + 1), countProj k z K = 1 := by
  simp only [countProj, ← map_sum]
  rw [Lagrange.sum_basis (Nat.cast_injective (R := ℂ)).injOn ⟨0, by simp⟩, map_one]

theorem countProj_isHermitian (k : ℕ) {z : c → ℂ} (hz : star z ⬝ᵥ z = 1) (K : ℕ) :
    (countProj k z K).IsHermitian := by
  obtain ⟨i₀⟩ := nonempty_of_unit hz
  obtain ⟨V, hV⟩ := exists_unitary_col hz i₀
  rw [countProj_eq_conj k V i₀ hV K]
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  congr 1
  funext p
  change star (if rowCount i₀ p = K then (1 : ℂ) else 0) = _
  split_ifs <;> simp

theorem countProj_mul_countProj (k : ℕ) {z : c → ℂ} (hz : star z ⬝ᵥ z = 1) (K K' : ℕ) :
    countProj k z K * countProj k z K' = if K = K' then countProj k z K else 0 := by
  obtain ⟨i₀⟩ := nonempty_of_unit hz
  obtain ⟨V, hV⟩ := exists_unitary_col hz i₀
  rw [countProj_eq_conj k V i₀ hV K, countProj_eq_conj k V i₀ hV K',
    conj_mul_conj _ _ _ (ICO.MHSymmetric.occupationRotation_gram (legUnitary V) k),
    diagonal_indicator_mul]
  split_ifs with hKK
  · rfl
  · rw [Matrix.mul_zero, Matrix.zero_mul]

theorem countProj_eq_zero (k : ℕ) {z : c → ℂ} (hz : star z ⬝ᵥ z = 1) {K : ℕ} (hK : k < K) :
    countProj k z K = 0 := by
  obtain ⟨i₀⟩ := nonempty_of_unit hz
  obtain ⟨V, hV⟩ := exists_unitary_col hz i₀
  rw [countProj_eq_conj k V i₀ hV K]
  have hd : (fun p : TensorPowerProfile (c × c) k =>
      if rowCount i₀ p = K then (1 : ℂ) else 0) = fun _ => 0 := by
    funext p
    have hle := rowCount_le i₀ p
    rw [if_neg (by omega)]
  rw [hd, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- Spectral decomposition of the count operator. -/
theorem dirCount_eq_sum (k : ℕ) {z : c → ℂ} (hz : star z ⬝ᵥ z = 1) :
    dirCount k z = ∑ K ∈ Finset.range (k + 1), (K : ℂ) • countProj k z K := by
  obtain ⟨i₀⟩ := nonempty_of_unit hz
  obtain ⟨V, hV⟩ := exists_unitary_col hz i₀
  rw [dirCount_eq_conj k V i₀ hV,
    conj_diagonal_sum_indicator _ (rowCount i₀) k (rowCount_le i₀) (fun K => (K : ℂ))]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [countProj_eq_conj k V i₀ hV K]

/-! ### The directional MGF (`T_exp_direction`, `[H12]`) -/

/-- **Directional MGF (`[H12]`).** For a unit direction `z` and `s < 1`,
`𝒯(e^{s z†Dz}) = ∑_{K ≤ k} (1 - s)^{-(h + K)} P_K^{(z)}`. -/
theorem gaussTs_exp_direction (k : ℕ) {z : c → ℂ} (hz : star z ⬝ᵥ z = 1) {s : ℝ}
    (hs : s < 1) :
    gaussTs k (fun g : c × c → ℂ => (Real.exp (s * gaussDirVar z g) : ℂ)) =
      ∑ K ∈ Finset.range (k + 1),
        (((1 - s) ^ (-((Fintype.card c : ℝ) + K)) : ℝ) : ℂ) • countProj k z K := by
  obtain ⟨i₀⟩ := nonempty_of_unit hz
  obtain ⟨V, hV⟩ := exists_unitary_col hz i₀
  let W : Matrix.unitaryGroup (c × c) ℂ := legUnitary V
  let t : c × c → ℝ := fun x => if x.1 = i₀ then s else 0
  have ht : ∀ x, t x < 1 := fun x => by
    dsimp [t]
    split_ifs
    · exact hs
    · exact zero_lt_one
  let G : (c × c → ℂ) → ℂ := fun g => (Real.exp (∑ x, t x * ‖g x‖ ^ 2) : ℂ)
  have hGint : GaussTsIntegrable k G := gaussTsIntegrable_exp_sum k t ht
  have hGF : (fun g : c × c → ℂ => (Real.exp (s * gaussDirVar z g) : ℂ)) =
      fun g => G ((star W : Matrix.unitaryGroup (c × c) ℂ) *ᵥ g) := by
    funext g
    have hcomp : ∀ g', G g' =
        (Real.exp (s * gaussDirVar z ((W : Matrix (c × c) (c × c) ℂ) *ᵥ g')) : ℂ) := by
      intro g'
      rw [LAppGaussMGFAAux.gaussDirVar_legUnitary_mulVec V i₀ hV g']
      dsimp [G, t]
      congr 2
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i₀]
      · simp [Finset.mul_sum]
      · intro i _ hi
        simp [hi]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hinv : (W : Matrix (c × c) (c × c) ℂ) *ᵥ
        (((star W : Matrix.unitaryGroup (c × c) ℂ) : Matrix (c × c) (c × c) ℂ) *ᵥ g) = g := by
      rw [Matrix.mulVec_mulVec]
      change ((W : Matrix (c × c) (c × c) ℂ) * star (W : Matrix (c × c) (c × c) ℂ)) *ᵥ g = g
      rw [Unitary.mul_star_self_of_mem W.2, Matrix.one_mulVec]
    have h2 := hcomp (((star W : Matrix.unitaryGroup (c × c) ℂ) : Matrix (c × c) (c × c) ℂ) *ᵥ g)
    rw [hinv] at h2
    exact h2.symm
  rw [hGF, gaussTs_comp_unitary hGint (star W), occupationRotation_star,
    Matrix.conjTranspose_conjTranspose, gaussTs_exp_joint_diag k t ht]
  have hdiag : (fun p : TensorPowerProfile (c × c) k =>
        (((∏ x, (1 - t x) ^ (-((p.1 x : ℝ) + 1)) : ℝ)) : ℂ)) =
      fun p => (((1 - s) ^ (-((Fintype.card c : ℝ) + (rowCount i₀ p : ℝ))) : ℝ) : ℂ) := by
    funext p
    congr 1
    rw [Fintype.prod_prod_type, Finset.prod_eq_single i₀]
    · simp only [t, ↓reduceIte]
      rw [← Real.rpow_sum_of_pos (sub_pos.mpr hs)]
      congr 1
      simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, rowCount, Nat.cast_sum]
      ring
    · intro i _ hi
      refine Finset.prod_eq_one fun α _ => ?_
      simp [t, hi]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hdiag, conj_diagonal_sum_indicator _ (rowCount i₀) k (rowCount_le i₀)
    (fun K => (((1 - s) ^ (-((Fintype.card c : ℝ) + K)) : ℝ) : ℂ))]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [countProj_eq_conj k V i₀ hV K]

/-- **Block diagonality.** The compression of any (integrable) function of `z†Dz` commutes with
the count projections in direction `z` (phase invariance per mode in the rotated frame). -/
theorem countProj_commute_gaussTs (k : ℕ) {z : c → ℂ} (hz : star z ⬝ᵥ z = 1) {F : ℝ → ℂ}
    (hF : GaussTsIntegrable k (fun g : c × c → ℂ => F (gaussDirVar z g))) (K : ℕ) :
    countProj k z K * gaussTs k (fun g : c × c → ℂ => F (gaussDirVar z g)) =
      gaussTs k (fun g : c × c → ℂ => F (gaussDirVar z g)) * countProj k z K := by
  obtain ⟨i₀⟩ := nonempty_of_unit hz
  obtain ⟨V, hV⟩ := exists_unitary_col hz i₀
  let W : Matrix.unitaryGroup (c × c) ℂ := legUnitary V
  let U := ICO.MHSymmetric.occupationRotation W k
  let G : (c × c → ℂ) → ℂ := fun g => F (∑ α, ‖g (i₀, α)‖ ^ 2)
  have hGeq : ∀ g, G g = F (gaussDirVar z ((W : Matrix (c × c) (c × c) ℂ) *ᵥ g)) := fun g => by
    rw [LAppGaussMGFAAux.gaussDirVar_legUnitary_mulVec V i₀ hV g]
  have hGint : GaussTsIntegrable k G := by
    intro p p'
    have hq : ∀ g : c × c → ℂ, gaussQ k g = Uᴴ *ᵥ gaussQ k ((W : Matrix (c × c) (c × c) ℂ) *ᵥ g) := by
      intro g
      rw [gaussQ_mulVec_unitary, Matrix.mulVec_mulVec, ICO.MHSymmetric.occupationRotation_gram,
        Matrix.one_mulVec]
    have hpt : ∀ g, G g * (gaussQ k g p * conj (gaussQ k g p')) =
        ∑ q, ∑ q', Uᴴ p q * conj (Uᴴ p' q') *
          (F (gaussDirVar z ((W : Matrix (c × c) (c × c) ℂ) *ᵥ g)) *
            (gaussQ k ((W : Matrix (c × c) (c × c) ℂ) *ᵥ g) q *
              conj (gaussQ k ((W : Matrix (c × c) (c × c) ℂ) *ᵥ g) q'))) := by
      intro g
      rw [hGeq g, hq g]
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q' _ => ?_
      ring
    rw [show (fun g => G g * (gaussQ k g p * conj (gaussQ k g p'))) = _ from funext hpt]
    refine integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun q' _ => ?_
    have hcomp := ((measurePreserving_cgaussPi_mulVec W).integrable_comp_emb
      (LAppGaussMGFAAux.measurableEmbedding_mulVec W)).mpr (hF q q')
    exact hcomp.const_mul _
  have hGF : (fun g : c × c → ℂ => F (gaussDirVar z g)) =
      fun g => G ((star W : Matrix.unitaryGroup (c × c) ℂ) *ᵥ g) := by
    funext g
    rw [hGeq]
    have hinv : (W : Matrix (c × c) (c × c) ℂ) *ᵥ
        (((star W : Matrix.unitaryGroup (c × c) ℂ) : Matrix (c × c) (c × c) ℂ) *ᵥ g) = g := by
      rw [Matrix.mulVec_mulVec]
      change ((W : Matrix (c × c) (c × c) ℂ) * star (W : Matrix (c × c) (c × c) ℂ)) *ᵥ g = g
      rw [Unitary.mul_star_self_of_mem W.2, Matrix.one_mulVec]
    rw [hinv]
  have hGdiag : gaussTs k G = Matrix.diagonal (fun p => gaussTs k G p p) := by
    ext p p'
    rw [Matrix.diagonal_apply]
    by_cases hpp : p = p'
    · subst hpp; simp
    · rw [if_neg hpp]
      refine gaussTs_apply_eq_zero_of_phase k (fun u hu g => ?_) hpp
      dsimp [G]
      congr 1
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Matrix.mulVec_diagonal, norm_mul, norm_eq_one_of_mul_star (hu (i₀, α)), one_mul]
  rw [hGF, gaussTs_comp_unitary hGint (star W), occupationRotation_star,
    Matrix.conjTranspose_conjTranspose, hGdiag, countProj_eq_conj k V i₀ hV K]
  exact conj_diagonal_commute U (ICO.MHSymmetric.occupationRotation_gram W k) _ _

end

end Indefinite.LApp
