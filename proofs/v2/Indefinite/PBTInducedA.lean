import Indefinite.PBTShapeProjections

/-!
# PBT track: the induced module and its operator `T` (module `PBTInduced`, part A)

First part of the module `PBTInduced`.  Consumers import `Indefinite.PBTInduced`, which imports
and re-exports this file; the module docstring there describes the whole module.

* **Plan.** Tier C outline, Part 5.11, row `PBTInduced` ("induced module from `S_{k−1}`;
  right multiplication by `X_k` is well defined; its eigenvalues on shape `α` are the contents of
  boxes addable to `α`"), for the external results X1 and X2 of Part 6 (the one- and two-sided
  port-based-teleportation spectrum).  It replaces the representation-theoretic half of
  `LAppOneHole` in the `LAppYoung*` track (lower-bound appendix outline, Part 3 item E1,
  requirement (R5), and §5.1).
* **Paper.** Appendix C (`sections/locations.tex`), subsection "How many Bell pairs can share a
  register?" (`app:port`), bound `eq:portbound`, citing Christandl et al. (CMP 2021,
  Lemmas 3.6–3.7): "an off-diagonal block of `V†V` relabels the hole with factor `1/h`.  Thus
  `h(V†V − I)` sums the transpositions that move the missing position.  This is the difference of
  the transposition sums on all sites and on the remaining sites."

## Contents of this part

* **Spectral bounds from an annihilating polynomial** (generic): if a symmetric operator `A` on a
  finite-dimensional complex inner product space kills `u` through `∏_{i ∈ s} (X − r_i)` with real
  `r_i`, then `re ⟪u, A u⟫` and `‖A u‖` are controlled by the `r_i`:
  `re_inner_map_le_of_aeval_prod_eq_zero`, `le_re_inner_map_of_aeval_prod_eq_zero`,
  `norm_map_le_of_aeval_prod_eq_zero`.
* **Hole decompositions** `IsHoleDecomp ρ P` of a representation `ρ` of `S_{k+1}`: a complete
  family of orthogonal projections `P i` (the vectors "with the hole at `i`") moved around by `ρ`
  (`ρ π P_i = P_{π i} ρ π`).  This is a transitive system of imprimitivity, so `(E, ρ)` is the
  module induced from the representation `restrictRep ρ` of `S_k` (the stabiliser of
  `Fin.last k`) on `range (P (Fin.last k))`; the vectors of that range are the cyclic vectors
  `1 ⊗ w`, and `ρ π (1 ⊗ w)` is `π ⊗ w`, with its hole at `π (Fin.last k)`.
* **The operator `T`** (`holeOp ρ P`, the paper's `h(V†V − I)`):
  `T = Σ_j Σ_{i ≠ j} ρ (i j) P_j`, the sum of the transpositions that move the hole.  It is the
  right multiplication `x ⊗ w ↦ x X_k ⊗ w` by the last Jucys–Murphy element:
  * it is well defined, i.e. it commutes with the action of `S_{k+1}`
    (`IsHoleDecomp.commute_holeOp`);
  * on the cyclic vectors it is `X_k = jmOp ρ (Fin.last k)` (`IsHoleDecomp.holeOp_mul_proj_last`,
    `holeOp_apply_of_proj_last`, `holeOp_rep_apply_of_proj_last`), the difference of the
    transposition sums on all sites and on the remaining sites
    (`holeOp_mul_proj_last_eq_sub`), also inside polynomials
    (`aeval_holeOp_apply_of_proj_last`);
  * these two properties characterise it (`IsHoleDecomp.eq_holeOp_of_commute`);
  * its block form `T = Σ_j Σ_{i ≠ j} P_i ρ (i j) P_j` (`IsHoleDecomp.holeOp_eq_sum`: the paper's
    off-diagonal blocks of `V†V`, which relabel the hole), and it is symmetric
    (`IsHoleDecomp.isSymmetric_holeOp`, for a unitary `ρ`).

## Conventions

* Indices are 0-based, as in `PBTGroupAlgebra`: the plan's `S_{k−1} ⊂ S_k` with `X_k` is
  `S_k ⊂ S_{k+1}` here, `S_k` sitting in `S_{k+1}` as the stabiliser of `Fin.last k`
  (`castPerm`, `restrictRep`), and the plan's `X_k` is `jmOp ρ (Fin.last k)` (`X_{k+1}` in
  1-based notation for `S_{k+1}`).  A representation of `S_{k+1}` has `k + 1` hole positions
  `i : Fin (k + 1)` and `k` remaining sites.
* The hole at `i` is carried to the last position by the transposition `Equiv.swap i (Fin.last k)`
  (`IsHoleDecomp.rep_swap_proj_apply`).
* Operators are linear endomorphisms (`Module.End ℂ E`), products are compositions, symmetry is
  `LinearMap.IsSymmetric`; real parts are `RCLike.re`.  Unitarity is the separate hypothesis
  `hρ : IsUnitaryRep ρ`, assumed only where needed.
-/

namespace Indefinite
namespace PBT

open scoped InnerProductSpace

noncomputable section

/-! ### Spectral bounds from an annihilating polynomial (generic) -/

section Spectral

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Module.End ℂ F} {ι : Type*}

private theorem inner_eigenvectorBasis_aeval (hA : A.IsSymmetric) (p : Polynomial ℂ) (u : F)
    (j : Fin (Module.finrank ℂ F)) :
    ⟪hA.eigenvectorBasis rfl j, Polynomial.aeval A p u⟫_ℂ =
      Polynomial.eval (hA.eigenvalues rfl j : ℂ) p * ⟪hA.eigenvectorBasis rfl j, u⟫_ℂ := by
  set b := hA.eigenvectorBasis (rfl : Module.finrank ℂ F = Module.finrank ℂ F)
  have hbj : ∀ l, A (b l) = (hA.eigenvalues rfl l : ℂ) • b l := hA.apply_eigenvectorBasis rfl
  conv_lhs => rw [← b.sum_repr' u]
  rw [map_sum, inner_sum, Finset.sum_eq_single j]
  · rw [map_smul, Module.End.aeval_apply_of_mem_apply_eq_smul (hbj j),
      smul_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]
    simp [mul_comm]
  · intro l _ hlj
    rw [map_smul, Module.End.aeval_apply_of_mem_apply_eq_smul (hbj l),
      smul_smul, inner_smul_right, b.orthonormal.2 hlj.symm, mul_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

private theorem inner_eigenvectorBasis_eq_zero_or_exists (hA : A.IsSymmetric) (s : Finset ι)
    (r : ι → ℝ) {u : F}
    (hu : Polynomial.aeval A (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i : ℂ))) u = 0)
    (j : Fin (Module.finrank ℂ F)) :
    ⟪hA.eigenvectorBasis rfl j, u⟫_ℂ = 0 ∨ ∃ i ∈ s, hA.eigenvalues rfl j = r i := by
  have h0 : Polynomial.eval (hA.eigenvalues rfl j : ℂ)
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i : ℂ))) *
      ⟪hA.eigenvectorBasis rfl j, u⟫_ℂ = 0 := by
    rw [← inner_eigenvectorBasis_aeval hA _ u j, hu, inner_zero_right]
  rcases mul_eq_zero.mp h0 with hp | hc
  · right
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hp
    obtain ⟨i, hi, hi0⟩ := hp
    refine ⟨i, hi, ?_⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi0
    exact Complex.ofReal_inj.mp hi0
  · exact Or.inl hc

private theorem inner_eigenvectorBasis_apply (hA : A.IsSymmetric) (u : F)
    (j : Fin (Module.finrank ℂ F)) :
    ⟪hA.eigenvectorBasis rfl j, A u⟫_ℂ =
      (hA.eigenvalues rfl j : ℂ) * ⟪hA.eigenvectorBasis rfl j, u⟫_ℂ := by
  rw [← hA (hA.eigenvectorBasis rfl j) u, hA.apply_eigenvectorBasis, inner_smul_left,
    RCLike.conj_ofReal]
  rfl

private theorem re_inner_eq_sum_eigenvalues (hA : A.IsSymmetric) (u : F) :
    RCLike.re ⟪u, A u⟫_ℂ =
      ∑ j, hA.eigenvalues rfl j * ‖⟪hA.eigenvectorBasis rfl j, u⟫_ℂ‖ ^ 2 := by
  rw [← (hA.eigenvectorBasis rfl).sum_inner_mul_inner u (A u), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_eigenvectorBasis_apply hA u j, ← inner_conj_symm (hA.eigenvectorBasis rfl j) u,
    mul_left_comm, RCLike.mul_conj, RCLike.norm_conj]
  have hcast :
      (hA.eigenvalues rfl j : ℂ) * (algebraMap ℝ ℂ ‖⟪u, hA.eigenvectorBasis rfl j⟫_ℂ‖) ^ 2 =
        ((hA.eigenvalues rfl j * ‖⟪u, hA.eigenvectorBasis rfl j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, RCLike.re_to_complex, Complex.ofReal_re]

/-- **Upper spectral bound from an annihilating polynomial.**  If a symmetric operator `A` kills
`u` through `∏_{i ∈ s} (X − r_i)` with real roots `r_i ≤ t`, then `re ⟪u, A u⟫ ≤ t ‖u‖²`: the
spectral measure of `u` lives on the roots.  (`s = ∅` forces `u = 0`.)

Proof route: let `b = hA.eigenvectorBasis rfl` with eigenvalues `λ_j = hA.eigenvalues rfl j`
(`hA.apply_eigenvectorBasis`) and `c_j = ⟪b j, u⟫` (`OrthonormalBasis.sum_repr'`).  Since
`aeval A p (b j) = p.eval λ_j • b j` (`Module.End.aeval_apply_of_mem_apply_eq_smul`) and
`aeval A p` is symmetric (a polynomial with real coefficients in `A`, or expand `u` in the basis),
`0 = ⟪b j, aeval A p u⟫ = p.eval λ_j * c_j`.  So `c_j = 0` or `p.eval λ_j = 0`, i.e.
`λ_j = r i` for some `i ∈ s` (`Polynomial.eval_prod`, `Finset.prod_eq_zero_iff`), hence
`λ_j ≤ t`.  Finally `re ⟪u, A u⟫ = Σ_j λ_j ‖c_j‖²` and `‖u‖² = Σ_j ‖c_j‖²`
(`OrthonormalBasis.sum_inner_mul_inner`, `OrthonormalBasis.sum_sq_norm_inner_right`). -/
theorem re_inner_map_le_of_aeval_prod_eq_zero (hA : A.IsSymmetric) (s : Finset ι) (r : ι → ℝ)
    {t : ℝ} (hr : ∀ i ∈ s, r i ≤ t) {u : F}
    (hu : Polynomial.aeval A (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i : ℂ))) u = 0) :
    RCLike.re ⟪u, A u⟫_ℂ ≤ t * ‖u‖ ^ 2 := by
  rw [re_inner_eq_sum_eigenvalues hA u, ← (hA.eigenvectorBasis rfl).sum_sq_norm_inner_right u,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases inner_eigenvectorBasis_eq_zero_or_exists hA s r hu j with hc | ⟨i, hi, heq⟩
  · simp [hc]
  · rw [heq]
    exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)

/-- **Lower spectral bound from an annihilating polynomial**: roots `r_i ≥ t` give
`t ‖u‖² ≤ re ⟪u, A u⟫`.

Proof route: as `re_inner_map_le_of_aeval_prod_eq_zero` (termwise `t ‖c_j‖² ≤ λ_j ‖c_j‖²`), or
apply it to `−A` with the roots `−r_i` (`aeval (−A) (∏ (X + r_i)) = (−1)^{|s|} aeval A (∏ (X − r_i))`,
`Polynomial.aeval_comp`, `inner_neg_right`). -/
theorem le_re_inner_map_of_aeval_prod_eq_zero (hA : A.IsSymmetric) (s : Finset ι) (r : ι → ℝ)
    {t : ℝ} (hr : ∀ i ∈ s, t ≤ r i) {u : F}
    (hu : Polynomial.aeval A (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i : ℂ))) u = 0) :
    t * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, A u⟫_ℂ := by
  rw [re_inner_eq_sum_eigenvalues hA u, ← (hA.eigenvectorBasis rfl).sum_sq_norm_inner_right u,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases inner_eigenvectorBasis_eq_zero_or_exists hA s r hu j with hc | ⟨i, hi, heq⟩
  · simp [hc]
  · rw [heq]
    exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)

/-- **Norm bound from an annihilating polynomial**: roots with `|r_i| ≤ t` give `‖A u‖ ≤ t ‖u‖`.
(If `t < 0` then `s = ∅` and `u = 0`.)

Proof route: in the eigenbasis of `re_inner_map_le_of_aeval_prod_eq_zero`,
`‖A u‖² = Σ_j λ_j² ‖c_j‖² ≤ t² Σ_j ‖c_j‖² = t² ‖u‖²` (`OrthonormalBasis.sum_sq_norm_inner_right`
applied to `A u`, with `⟪b j, A u⟫ = λ_j c_j` by symmetry); then take square roots
(`pow_le_pow_left₀`, `abs_le_abs`, `sq_le_sq'`), the case `s = ∅` giving `u = 0`. -/
theorem norm_map_le_of_aeval_prod_eq_zero (hA : A.IsSymmetric) (s : Finset ι) (r : ι → ℝ)
    {t : ℝ} (hr : ∀ i ∈ s, |r i| ≤ t) {u : F}
    (hu : Polynomial.aeval A (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i : ℂ))) u = 0) :
    ‖A u‖ ≤ t * ‖u‖ := by
  by_cases ht : 0 ≤ t
  · have hsq : ‖A u‖ ^ 2 ≤ (t * ‖u‖) ^ 2 := by
      rw [← (hA.eigenvectorBasis rfl).sum_sq_norm_inner_right (A u), mul_pow,
        ← (hA.eigenvectorBasis rfl).sum_sq_norm_inner_right u, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [inner_eigenvectorBasis_apply hA u j, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs]
      rcases inner_eigenvectorBasis_eq_zero_or_exists hA s r hu j with hc | ⟨i, hi, heq⟩
      · simp [hc]
      · rw [heq]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (hr i hi) 2) (sq_nonneg _)
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [norm_nonneg (A u), norm_nonneg u, mul_nonneg ht (norm_nonneg u)]
  · have hu0 : u = 0 := by
      rw [← (hA.eigenvectorBasis rfl).sum_repr' u]
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases inner_eigenvectorBasis_eq_zero_or_exists hA s r hu j with hc | ⟨i, hi, _⟩
      · rw [hc, zero_smul]
      · linarith [abs_nonneg (r i), hr i hi]
    rw [hu0, map_zero, norm_zero, mul_zero]

end Spectral

/-! ### Hole decompositions: the induced module -/

section HoleDecomp

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A **hole decomposition** of a representation `ρ` of `S_{k+1}` on `E`: a complete family of
orthogonal projections `P i` (`i : Fin (k + 1)`, the vectors "with the hole at `i`"), moved
around by `ρ`: `ρ π P_i = P_{π i} ρ π` (`ρ π` moves the hole from `i` to `π i`).

This is a transitive system of imprimitivity based on the hole positions, so `(E, ρ)` is the
**induced module** from `S_k` (the stabiliser of `Fin.last k`, `castPerm`) to `S_{k+1}` of the
representation `restrictRep ρ` on `range (P (Fin.last k))` (`IsHoleDecomp.commute_restrictRep_proj_last`):
the vectors of that range are the cyclic vectors `1 ⊗ w`, and `ρ π (1 ⊗ w) = π ⊗ w` has its
hole at `π (Fin.last k)`.  The one-hole space `⊕_i (ℂ^h)^{⊗([k+1] ∖ {i})}` of the paper, with the
permutations of the `k + 1` partner sites and the coordinate projections onto the hole
components, is the motivating example (`PBTOneHole`). -/
structure IsHoleDecomp (ρ : Representation ℂ (Equiv.Perm (Fin (k + 1))) E)
    (P : Fin (k + 1) → Module.End ℂ E) : Prop where
  /-- The hole projections form a complete family of orthogonal projections. -/
  isProjFamily : IsProjFamily Finset.univ P
  /-- Covariance: `ρ π` maps the vectors with the hole at `i` to those with the hole at `π i`. -/
  rep_mul_proj : ∀ (π : Equiv.Perm (Fin (k + 1))) (i : Fin (k + 1)), ρ π * P i = P (π i) * ρ π

variable {ρ : Representation ℂ (Equiv.Perm (Fin (k + 1))) E} {P : Fin (k + 1) → Module.End ℂ E}

namespace IsHoleDecomp

theorem isSymmetric_proj (hP : IsHoleDecomp ρ P) (i : Fin (k + 1)) : (P i).IsSymmetric :=
  hP.isProjFamily.isSymmetric i (Finset.mem_univ i)

theorem proj_mul_self (hP : IsHoleDecomp ρ P) (i : Fin (k + 1)) : P i * P i = P i :=
  hP.isProjFamily.mul_self (Finset.mem_univ i)

theorem proj_mul_proj_of_ne (hP : IsHoleDecomp ρ P) {i j : Fin (k + 1)} (h : i ≠ j) :
    P i * P j = 0 :=
  hP.isProjFamily.mul_eq_zero_of_ne i (Finset.mem_univ i) j (Finset.mem_univ j) h

theorem proj_apply_proj_apply (hP : IsHoleDecomp ρ P) (i : Fin (k + 1)) (v : E) :
    P i (P i v) = P i v := by
  rw [← Module.End.mul_apply, hP.proj_mul_self]

theorem proj_apply_proj_apply_of_ne (hP : IsHoleDecomp ρ P) {i j : Fin (k + 1)} (h : i ≠ j)
    (v : E) : P i (P j v) = 0 := by
  rw [← Module.End.mul_apply, hP.proj_mul_proj_of_ne h, LinearMap.zero_apply]

/-- Every vector is the sum of its hole components. -/
theorem sum_proj_apply (hP : IsHoleDecomp ρ P) (v : E) : ∑ i, P i v = v :=
  hP.isProjFamily.sum_apply v

/-- Covariance, pointwise. -/
theorem rep_proj_apply (hP : IsHoleDecomp ρ P) (π : Equiv.Perm (Fin (k + 1))) (i : Fin (k + 1))
    (v : E) : ρ π (P i v) = P (π i) (ρ π v) :=
  LinearMap.congr_fun (hP.rep_mul_proj π i) v

/-- The transposition `(i, last)` carries the hole at `i` to the last position. -/
theorem rep_swap_proj_apply (hP : IsHoleDecomp ρ P) (i : Fin (k + 1)) (v : E) :
    ρ (Equiv.swap i (Fin.last k)) (P i v) =
      P (Fin.last k) (ρ (Equiv.swap i (Fin.last k)) v) := by
  rw [hP.rep_proj_apply, Equiv.swap_apply_left]

/-- The vectors with the hole at the last position form a subrepresentation of `restrictRep ρ`
(the inducing representation): `P (Fin.last k)` commutes with `S_k`. -/
theorem commute_restrictRep_proj_last (hP : IsHoleDecomp ρ P) (σ : Equiv.Perm (Fin k)) :
    Commute (restrictRep ρ σ) (P (Fin.last k)) := by
  have h := hP.rep_mul_proj (castPerm σ) (Fin.last k)
  rw [castPerm_last] at h
  exact h

end IsHoleDecomp

/-! ### The operator `T`: right multiplication by the last Jucys–Murphy element -/

variable (ρ P) in
/-- **The operator `T = h(V†V − I)`**: `T = Σ_j Σ_{i ≠ j} ρ (i j) P_j`.  On a vector with the hole
at `j` it applies all transpositions moving the hole (the paper: "`h(V†V − I)` sums the
transpositions that move the missing position").  For a hole decomposition it is the right
multiplication by the last Jucys–Murphy element on the induced module
(`IsHoleDecomp.commute_holeOp`, `IsHoleDecomp.holeOp_mul_proj_last`,
`IsHoleDecomp.eq_holeOp_of_commute`). -/
def holeOp : Module.End ℂ E :=
  ∑ j, ∑ i ∈ Finset.univ.erase j, ρ (Equiv.swap i j) * P j

theorem holeOp_apply (v : E) :
    holeOp ρ P v = ∑ j, ∑ i ∈ Finset.univ.erase j, ρ (Equiv.swap i j) (P j v) := by
  simp only [holeOp, LinearMap.sum_apply, Module.End.mul_apply]

namespace IsHoleDecomp

/-- **Block form**: `T = Σ_j Σ_{i ≠ j} P_i ρ (i j) P_j`; the block from the hole at `j` to the
hole at `i` relabels the hole (the paper's off-diagonal blocks of `V†V`, times `h`). -/
theorem holeOp_eq_sum (hP : IsHoleDecomp ρ P) :
    holeOp ρ P = ∑ j, ∑ i ∈ Finset.univ.erase j, P i * ρ (Equiv.swap i j) * P j := by
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h1 : ρ (Equiv.swap i j) * P j = P i * ρ (Equiv.swap i j) := by
    rw [hP.rep_mul_proj, Equiv.swap_apply_right]
  rw [mul_assoc, h1, ← mul_assoc, hP.proj_mul_self]

/-- **Right multiplication by `X_k` is well defined**: `T` commutes with the action of `S_{k+1}`
(on `ℂ[S_{k+1}] ⊗_{ℂ[S_k]} W` this is the well-definedness of `x ⊗ w ↦ x X_k ⊗ w`, since `X_k`
commutes with `S_k`).

Proof route: `ρ π T = Σ_j Σ_{i ≠ j} ρ (π (i j)) P_j` (`Finset.mul_sum`, `← map_mul`), and
`π * swap i j = swap (π i) (π j) * π` (`Equiv.swap_apply_apply`), so with `rep_mul_proj`
`ρ π T = Σ_j Σ_{i ≠ j} ρ (π i, π j) P_{π j} ρ π`; reindex `j ↦ π j` (`Equiv.sum_comp`) and
`i ↦ π i` on `univ.erase j` (`Finset.sum_nbij'` or `Finset.sum_map` with
`(univ.erase j).map π.toEmbedding = univ.erase (π j)`), which gives `T ρ π`
(`Finset.sum_mul`, `mul_assoc`). -/
theorem commute_holeOp (hP : IsHoleDecomp ρ P) (π : Equiv.Perm (Fin (k + 1))) :
    Commute (holeOp ρ P) (ρ π) := by
  rw [Commute, SemiconjBy]
  symm
  simp only [holeOp, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv π _ _ fun j => ?_
  have hmap : (Finset.univ.erase j).map π.toEmbedding = Finset.univ.erase (π j) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨i, hij, rfl⟩
      exact π.injective.ne hij
    · intro hx
      have hπx : π (π⁻¹ x) = x := π.apply_symm_apply x
      refine ⟨π⁻¹ x, fun h => hx (by rw [← h, hπx]), hπx⟩
  rw [← hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hswap : π * Equiv.swap i j = Equiv.swap (π i) (π j) * π := by
    rw [Equiv.swap_apply_apply, inv_mul_cancel_right]
  calc ρ π * (ρ (Equiv.swap i j) * P j)
      = ρ (π * Equiv.swap i j) * P j := by rw [← mul_assoc, ← map_mul]
    _ = ρ (Equiv.swap (π i) (π j) * π) * P j := by rw [hswap]
    _ = ρ (Equiv.swap (π i) (π j)) * (ρ π * P j) := by rw [map_mul, mul_assoc]
    _ = ρ (Equiv.swap (π i) (π j)) * P (π j) * ρ π := by rw [hP.rep_mul_proj, ← mul_assoc]

/-- **`T` is symmetric** for a unitary representation.

Proof route: by `holeOp_eq_sum`, `⟪T x, y⟫ = Σ_j Σ_{i ≠ j} ⟪P_i ρ (i j) P_j x, y⟫
= Σ_j Σ_{i ≠ j} ⟪x, P_j ρ (i j) P_i y⟫` (`isSymmetric_proj`, `hρ.isSymmetric_swap`,
`LinearMap.IsSymmetric` of a product of symmetric maps moved one factor at a time), and the
double sum is invariant under `(i, j) ↦ (j, i)` (`Equiv.swap_comm`; `Finset.sum_comm'` with
`i ≠ j`, `Finset.mem_erase`). -/
theorem isSymmetric_holeOp (hρ : IsUnitaryRep ρ) (hP : IsHoleDecomp ρ P) :
    (holeOp ρ P).IsSymmetric := by
  intro x y
  rw [hP.holeOp_eq_sum]
  simp only [LinearMap.sum_apply, Module.End.mul_apply, sum_inner, inner_sum]
  calc ∑ j, ∑ i ∈ Finset.univ.erase j, ⟪P i (ρ (Equiv.swap i j) (P j x)), y⟫_ℂ
      = ∑ j, ∑ i ∈ Finset.univ.erase j, ⟪x, P j (ρ (Equiv.swap j i) (P i y))⟫_ℂ := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hP.isSymmetric_proj i, hρ.isSymmetric_swap i j, hP.isSymmetric_proj j, Equiv.swap_comm]
    _ = ∑ i, ∑ j ∈ Finset.univ.erase i, ⟪x, P j (ρ (Equiv.swap j i) (P i y))⟫_ℂ :=
        Finset.sum_comm' fun j i => by simp [ne_comm]

/-- **On the cyclic vectors `T` is `X_k`**: `T P_last = X_k P_last`, with
`X_k = jmOp ρ (Fin.last k) = Σ_{j < k} ρ (j, last)` (the right multiplication by `X_k` and the
left one agree on `1 ⊗ w`).

Proof route: `LinearMap.ext`, `holeOp_apply`; `P j (P last v) = 0` for `j ≠ last`
(`proj_apply_proj_apply_of_ne`), so only `j = last` remains (`Finset.sum_eq_single`), with
`P last (P last v) = P last v`; then `jmOp_last` and
`Σ_{i ∈ univ.erase last} f i = Σ_{j : Fin k} f j.castSucc` (`Fin.sum_univ_castSucc`,
`Finset.add_sum_erase`). -/
theorem holeOp_mul_proj_last (hP : IsHoleDecomp ρ P) :
    holeOp ρ P * P (Fin.last k) = jmOp ρ (Fin.last k) * P (Fin.last k) := by
  rw [holeOp, Finset.sum_mul, Finset.sum_eq_single (Fin.last k)]
  · rw [Finset.sum_mul, jmOp_last, Finset.sum_mul]
    simp_rw [mul_assoc, hP.proj_mul_self]
    have h1 := Finset.add_sum_erase Finset.univ
      (fun i : Fin (k + 1) => ρ (Equiv.swap i (Fin.last k)) * P (Fin.last k))
      (Finset.mem_univ (Fin.last k))
    rw [Fin.sum_univ_castSucc, add_comm] at h1
    exact add_right_cancel h1
  · intro j _ hj
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_assoc, hP.proj_mul_proj_of_ne hj, mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem holeOp_apply_of_proj_last (hP : IsHoleDecomp ρ P) {v : E} (hv : P (Fin.last k) v = v) :
    holeOp ρ P v = jmOp ρ (Fin.last k) v := by
  have h := LinearMap.congr_fun hP.holeOp_mul_proj_last v
  rw [Module.End.mul_apply, Module.End.mul_apply, hv] at h
  exact h

/-- **The difference of the transposition sums** on all sites and on the remaining sites: on the
vectors with the hole at the last position, `T = C_{k+1} − C_k` (`transpSumOp_succ`). -/
theorem holeOp_mul_proj_last_eq_sub (hP : IsHoleDecomp ρ P) :
    holeOp ρ P * P (Fin.last k) =
      (transpSumOp ρ - transpSumOp (restrictRep ρ)) * P (Fin.last k) := by
  rw [hP.holeOp_mul_proj_last, transpSumOp_succ ρ, add_sub_cancel_left]

/-- **`T` is the right multiplication by `X_k`**: `T (π ⊗ w) = π X_k ⊗ w`, i.e.
`T (ρ π w) = ρ π (X_k w)` for every cyclic vector `w` (hole at the last position). -/
theorem holeOp_rep_apply_of_proj_last (hP : IsHoleDecomp ρ P) (π : Equiv.Perm (Fin (k + 1)))
    {w : E} (hw : P (Fin.last k) w = w) :
    holeOp ρ P (ρ π w) = ρ π (jmOp ρ (Fin.last k) w) := by
  have h := LinearMap.congr_fun (hP.commute_holeOp π).eq w
  rw [Module.End.mul_apply, Module.End.mul_apply, hP.holeOp_apply_of_proj_last hw] at h
  exact h

/-- **Polynomials in `T` on the cyclic vectors**: `p(T) w = p(X_k) w` when the hole of `w` is at
the last position.

Proof route: `X_k` is a sum of `ρ (j, last)` (`jmOp_last`), so `T` commutes with it
(`commute_holeOp`, `Commute.sum_right`); hence `T^n w = X_k^n w` by induction
(`T^{n+1} w = T (X_k^n w) = X_k^n (T w) = X_k^{n+1} w`, `holeOp_apply_of_proj_last`,
`Commute.pow_right`), and then `Polynomial.induction_on` (sums, `C a * X^n`; `Polynomial.aeval_X_pow`,
`Polynomial.aeval_C`, `map_add`). -/
theorem aeval_holeOp_apply_of_proj_last (hP : IsHoleDecomp ρ P) (p : Polynomial ℂ) {w : E}
    (hw : P (Fin.last k) w = w) :
    Polynomial.aeval (holeOp ρ P) p w = Polynomial.aeval (jmOp ρ (Fin.last k)) p w := by
  have hcomm : Commute (holeOp ρ P) (jmOp ρ (Fin.last k)) := by
    rw [jmOp_last]
    exact Commute.sum_right _ _ _ fun j _ => hP.commute_holeOp _
  have hpow : ∀ n : ℕ, ((holeOp ρ P) ^ n) w = ((jmOp ρ (Fin.last k)) ^ n) w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, ← Module.End.mul_apply,
        (hcomm.pow_right n).eq, Module.End.mul_apply, hP.holeOp_apply_of_proj_last hw,
        ← Module.End.mul_apply, ← pow_succ]
  induction p using Polynomial.induction_on with
  | C a => simp only [Polynomial.aeval_C]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a _ =>
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Module.End.mul_apply, hpow]

/-- **`T` is determined by the two properties of the right multiplication by `X_k`**: an operator
commuting with the action of `S_{k+1}` and equal to `X_k` on the vectors with the hole at the last
position is `T`.  (`PBTOneHole` may use this to identify `h(V†V − I)` with `T`.)

Proof route: `LinearMap.ext`; `v = Σ_i P_i v` (`sum_proj_apply`) and, with `g_i = swap i last`
(an involution, `Equiv.swap_mul_self`), `P_i v = ρ g_i (P_last (ρ g_i v))`
(`rep_swap_proj_apply`); both `A` and `T` commute with `ρ g_i` (`hA`, `commute_holeOp`) and agree
on `P_last (ρ g_i v)` (`hlast`, `holeOp_mul_proj_last`). -/
theorem eq_holeOp_of_commute (hP : IsHoleDecomp ρ P) {A : Module.End ℂ E}
    (hA : ∀ π, Commute A (ρ π))
    (hlast : A * P (Fin.last k) = jmOp ρ (Fin.last k) * P (Fin.last k)) : A = holeOp ρ P := by
  apply LinearMap.ext
  intro v
  rw [← hP.sum_proj_apply v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  set g := Equiv.swap i (Fin.last k)
  have hPi : P i v = ρ g (P (Fin.last k) (ρ g v)) := by
    rw [← hP.rep_swap_proj_apply i v, rep_swap_swap_apply]
  rw [hPi]
  have h1 := LinearMap.congr_fun (hA g).eq (P (Fin.last k) (ρ g v))
  have h2 := LinearMap.congr_fun (hP.commute_holeOp g).eq (P (Fin.last k) (ρ g v))
  have h3 := LinearMap.congr_fun (hlast.trans hP.holeOp_mul_proj_last.symm) (ρ g v)
  simp only [Module.End.mul_apply] at h1 h2 h3
  rw [h1, h2, h3]

end IsHoleDecomp

end HoleDecomp

end

end PBT
end Indefinite
