import Indefinite.UBProjection
import Indefinite.UBCentered
import Indefinite.LCGadget
import Indefinite.TDMixedUnitary
import Indefinite.V2Interface
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# v2 Qualified Upper-Bound & Selector Lemmas (Lemmas 6, 11, and 18)

Leaf module resolving the three qualified upper-bound / selector statements from the v2
manuscript in `namespace Indefinite.V2`.

1. **v2 Lemma 6 (`orthogonal_discarded_remainder`)**: Generalizes `UBProjection`'s
   fixed-coordinate discarded-remainder inequality to an **arbitrary orthogonal projector**
   `P : CMatrix E` (`P.IsHermitian`, `P * P = P`) on the discarded register `E`. Diagonalizing
   `P` by its spectral unitary `hPh.eigenvectorUnitary` conjugates the discarded space into
   coordinate subspaces where `UB.traceNorm_split_le` applies directly. We also prove explicit
   unitary covariance/invariance (`orthogonal_discarded_remainder_unitary_covariant`) under
   arbitrary unitary rotations of the discarded register `E`, and the `QIT.State` trace-distance
   corollary (`orthogonal_discarded_remainder_state`).
2. **v2 Lemma 11 (`wishart_traceOne_moments_eq`, `wishart_unnormalized_moments_gamma_ratio`,
   `wishart_traceOne_clipped_moments`)**: Proves the exact radial-factorization identity
   `X = t • τ` (`t = Tr(X) > 0`, `τ = X / Tr(X)`) between the positive-cone weight
   `det(X)^{4d} e^{-Tr X}` of `UBWishartA` and the paper's trace-one distribution proportional
   to `det(τ)^{4d}` with respect to Hilbert–Schmidt volume on `{τ ⪰ 0, Tr τ = 1}` (accounting
   for the hyperplane volume constant `1 / √d`, boundary vanishing `det(τ)^{4d} = 0` on
   `{τ ⪰ 0, det τ = 0}`, the exact radial Jacobian exponent `(d² - 1) + 4d² = 5d² - 1`, and
   the Gamma ratio `Γ(5d² + N) / Γ(5d²)`). Consequently, the `N`-fold tensor moments
   `σ_N = E[τ^{⊗N}]` and all moment/clipped-moment bounds of `UBMoments` and `UBCentered`
   hold literally for the paper's trace-one `det(τ)^{4d}` ensemble, canonically independent of
   the orthonormal basis chosen on the traceless hyperplane.
3. **v2 Lemma 18 (`selector_unified_exact`, `selector_unified`, `selector_unified_channel`)**:
   Exhibits ONE concrete selector channel `E` — both in the exact `2d₀` dimension (`d = 2d₀`)
   and in general dimension `d ≥ 2d₀` where the unused `r = d - 2d₀` block is preserved as a
   single block identity without internal dephasing — and proves all three roles simultaneously
   for that exact same channel `E`:
   (a) one-query implementation (`selector_one_query_exact`, `selector_one_query_gen`),
   (b) preservation of mixed-unitary channels (`selector_isMixedUnitary_exact`,
       `selector_isMixedUnitary_gen`, with a random sign on the unused block),
   (c) exact encoded switch identity (`selector_switch_identity_exact`,
       `selector_switch_identity_gen`) and budget-preserving tree reduction
       (`selector_reduction_gen`).

Note: we intentionally do NOT `open Real` because `UB.rexp` would be shadowed by `Real.exp`.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open Matrix QIT MeasureTheory
open ICO.EmbeddingChannels (krausChannel)

local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite.V2

noncomputable section

/-! ===========================================================================
## Part 1: v2 Lemma 6 — Orthogonal discarded remainder for arbitrary projectors
=========================================================================== -/

section Lemma6

variable {m E : Type*} [Fintype m] [DecidableEq m] [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
private lemma one_kron_mul_apply (A : CMatrix E) (X : CMatrix (m × E))
    (i : m) (e : E) (q : m × E) :
    (((1 : CMatrix m) ⊗ₖ A) * X) (i, e) q = ∑ a : E, A e a * X (i, a) q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [Ne.symm hi']
  · intro h
    exact absurd (Finset.mem_univ i) h

omit [DecidableEq E] in
private lemma mul_one_kron_apply (Y : CMatrix (m × E)) (B : CMatrix E)
    (p : m × E) (i' : m) (e : E) :
    (Y * ((1 : CMatrix m) ⊗ₖ B)) p (i', e) = ∑ b : E, Y p (i', b) * B b e := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i']
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp
  · intro i'' _ hi''
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [hi'']
  · intro h
    exact absurd (Finset.mem_univ i') h

/-- Tracing out the discarded space `E` is invariant under arbitrary unitary conjugation
`1_m ⊗ W` on `E`. -/
theorem partialTraceB_conj_one_kron_unitary (W : Matrix.unitaryGroup E ℂ)
    (X : CMatrix (m × E)) :
    QIT.partialTraceB
        (((1 : CMatrix m) ⊗ₖ (W : CMatrix E)) * X * ((1 : CMatrix m) ⊗ₖ (W : CMatrix E))ᴴ) =
      QIT.partialTraceB X := by
  have hW : (W : CMatrix E)ᴴ * (W : CMatrix E) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem W.2
  ext i i'
  simp only [QIT.partialTraceB, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  calc
    ∑ e : E, (((1 : CMatrix m) ⊗ₖ (W : CMatrix E)) * X *
        ((1 : CMatrix m) ⊗ₖ (W : CMatrix E)ᴴ)) (i, e) (i', e)
      = ∑ e : E, ∑ b : E, (∑ a : E, (W : CMatrix E) e a * X (i, a) (i', b)) *
          (W : CMatrix E)ᴴ b e := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [mul_one_kron_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [one_kron_mul_apply]
    _ = ∑ e : E, ∑ b : E, ∑ a : E,
          ((W : CMatrix E)ᴴ b e * (W : CMatrix E) e a) * X (i, a) (i', b) := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a : E, ∑ b : E,
          (∑ e : E, (W : CMatrix E)ᴴ b e * (W : CMatrix E) e a) * X (i, a) (i', b) := by
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ a : E, ∑ b : E, (1 : CMatrix E) b a * X (i, a) (i', b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [← Matrix.mul_apply, hW]
    _ = ∑ a : E, X (i, a) (i', a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb
          simp [hb]
        · intro h
          exact absurd (Finset.mem_univ a) h

/-- Applying a unitary `1_m ⊗ W` on `E` preserves the reduced state `Tr_E |v⟩⟨v|`. -/
theorem partialTraceB_vecMulVec_one_kron_unitary (W : Matrix.unitaryGroup E ℂ)
    (v : m × E → ℂ) :
    QIT.partialTraceB
        (vecMulVec (((1 : CMatrix m) ⊗ₖ (W : CMatrix E)) *ᵥ v)
          (star (((1 : CMatrix m) ⊗ₖ (W : CMatrix E)) *ᵥ v))) =
      QIT.partialTraceB (vecMulVec v (star v)) := by
  have h : vecMulVec (((1 : CMatrix m) ⊗ₖ (W : CMatrix E)) *ᵥ v)
      (star (((1 : CMatrix m) ⊗ₖ (W : CMatrix E)) *ᵥ v)) =
      ((1 : CMatrix m) ⊗ₖ (W : CMatrix E)) * vecMulVec v (star v) *
        ((1 : CMatrix m) ⊗ₖ (W : CMatrix E))ᴴ := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
  rw [h, partialTraceB_conj_one_kron_unitary]

/-- `1_m ⊗ W` preserves squared Euclidean norms of vectors on `m × E`. -/
theorem sum_norm_sq_one_kron_unitary_mulVec (W : Matrix.unitaryGroup E ℂ) (v : m × E → ℂ) :
    ∑ p, ‖(((1 : CMatrix m) ⊗ₖ (W : CMatrix E)) *ᵥ v) p‖ ^ 2 = ∑ p, ‖v p‖ ^ 2 := by
  have hW : (W : CMatrix E)ᴴ * (W : CMatrix E) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem W.2
  have hU : ((1 : CMatrix m) ⊗ₖ (W : CMatrix E))ᴴ * ((1 : CMatrix m) ⊗ₖ (W : CMatrix E)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hW, Matrix.one_kronecker_one]
  rw [TC.sum_norm_sq_mulVec_eq, hU, Matrix.one_mulVec, UB.UBProjectionAux.re_star_dotProduct_self]

/-- `1_m ⊗ W` preserves the Euclidean norm of vectors on `m × E`. -/
theorem norm_toLp_one_kron_unitary_mulVec (W : Matrix.unitaryGroup E ℂ) (v : m × E → ℂ) :
    ‖(WithLp.toLp 2 (((1 : CMatrix m) ⊗ₖ (W : CMatrix E)) *ᵥ v) : EuclideanSpace ℂ (m × E))‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (m × E))‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact sum_norm_sq_one_kron_unitary_mulVec W v

/-- Every eigenvalue of an orthogonal projector (`P.IsHermitian`, `P * P = P`) is `0` or `1`. -/
private lemma eigenvalues_eq_zero_or_one_of_isProj {P : CMatrix E}
    (hPh : P.IsHermitian) (hPP : P * P = P) (j : E) :
    hPh.eigenvalues j = 0 ∨ hPh.eigenvalues j = 1 := by
  let U : CMatrix E := hPh.eigenvectorUnitary
  have hU1 : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem hPh.eigenvectorUnitary.2
  have hP : P = U * Matrix.diagonal (fun k => (hPh.eigenvalues k : ℂ)) * Uᴴ := by
    simpa only [U] using (TC.cfc_id_eq hPh).symm.trans (TC.cfc_eq_conj_diagonal hPh id)
  have hP2 : P * P = U * Matrix.diagonal (fun k => ((hPh.eigenvalues k * hPh.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
    have h1 : P * P = cfc (fun x : ℝ => x * x) P := by
      conv_lhs => rw [← TC.cfc_id_eq hPh]
      exact TC.cfc_mul_cfc id id P
    rw [h1]
    exact TC.cfc_eq_conj_diagonal hPh (fun x : ℝ => x * x)
  have hdiag : Matrix.diagonal (fun k => ((hPh.eigenvalues k * hPh.eigenvalues k : ℝ) : ℂ)) =
      Matrix.diagonal (fun k => (hPh.eigenvalues k : ℂ)) := by
    have hmul := congrArg (fun M => Uᴴ * M * U) (hP2.symm.trans (hPP.trans hP))
    dsimp only at hmul
    simp only [← Matrix.mul_assoc, hU1, Matrix.one_mul] at hmul
    simp only [Matrix.mul_assoc, hU1, Matrix.mul_one] at hmul
    exact hmul
  have hj := congrArg (fun M : CMatrix E => M j j) hdiag
  simp only [Matrix.diagonal_apply_eq] at hj
  have hreal : hPh.eigenvalues j * hPh.eigenvalues j = hPh.eigenvalues j :=
    Complex.ofReal_injective hj
  have hfac : hPh.eigenvalues j * (hPh.eigenvalues j - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

omit [Fintype m] [DecidableEq m] [DecidableEq E] in
private lemma partialTraceB_vecMulVec_eq_sum (w : m × E → ℂ) :
    QIT.partialTraceB (vecMulVec w (star w)) =
      ∑ e : E, vecMulVec (fun i => w (i, e)) (star (fun i => w (i, e))) := by
  ext i i'
  simp [QIT.partialTraceB, Matrix.sum_apply, Matrix.vecMulVec_apply]

private lemma one_kron_diagonal_mulVec (d : E → ℂ) (w : m × E → ℂ) (i : m) (e : E) :
    (((1 : CMatrix m) ⊗ₖ Matrix.diagonal d) *ᵥ w) (i, e) = d e * w (i, e) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ he'
      simp [Ne.symm he']
    · intro h
      exact absurd (Finset.mem_univ e) h
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun e' _ => ?_
    simp [Ne.symm hi']
  · intro h
    exact absurd (Finset.mem_univ i) h

private lemma sum_subtype_add_not {α A : Type*} [Fintype α] [AddCommMonoid A]
    (p : α → Prop) [DecidablePred p] (f : α → A) :
    ∑ x : { a : α // p a }, f x.1 + ∑ x : { a : α // ¬ p a }, f x.1 = ∑ x : α, f x := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p f]
  congr 1 <;>
  · refine Finset.sum_nbij (fun x => x.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x _; simp [x.2]
    · intro x _ y _ h; exact Subtype.ext h
    · intro a ha; exact ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩

/-- Homogeneous form of **v2 Lemma 6 (orthogonal discarded remainder)** for an arbitrary
orthogonal projector `P : CMatrix E` on the discarded space `E`, proved by conjugating `E`
with the spectral unitary of `P` and reducing directly to `UB.traceNorm_split_le`. -/
theorem orthogonal_discarded_remainder_homog (P : CMatrix E)
    (hPh : P.IsHermitian) (hPP : P * P = P)
    (u v : m × E → ℂ) {c δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∑ p, ‖u p‖ ^ 2 = c)
    (hv : ∑ p, ‖v p‖ ^ 2 = c)
    (hsupp : ((1 : CMatrix m) ⊗ₖ P) *ᵥ u = u)
    (hclose : ∑ p, ‖(((1 : CMatrix m) ⊗ₖ P) *ᵥ v - u) p‖ ^ 2 ≤ δ ^ 2 * c) :
    (1 / 2 : ℝ) * QIT.traceNorm
        (QIT.partialTraceB (vecMulVec v (star v)) - QIT.partialTraceB (vecMulVec u (star u))) ≤
      2 * δ * c := by
  classical
  let U : Matrix.unitaryGroup E ℂ := hPh.eigenvectorUnitary
  let W : Matrix.unitaryGroup E ℂ := star U
  have hW_coe : (W : CMatrix E) = (U : CMatrix E)ᴴ := rfl
  have hUU : (U : CMatrix E) * (U : CMatrix E)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem U.2
  have hUU' : (U : CMatrix E)ᴴ * (U : CMatrix E) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem U.2
  let D : CMatrix E := Matrix.diagonal (fun j => (hPh.eigenvalues j : ℂ))
  have hP_spec : P = (U : CMatrix E) * D * (U : CMatrix E)ᴴ := by
    simpa only [U, D] using (TC.cfc_id_eq hPh).symm.trans (TC.cfc_eq_conj_diagonal hPh id)
  have hWP : (W : CMatrix E) * P = D * (W : CMatrix E) := by
    rw [hW_coe, hP_spec]
    calc (U : CMatrix E)ᴴ * ((U : CMatrix E) * D * (U : CMatrix E)ᴴ)
        = ((U : CMatrix E)ᴴ * (U : CMatrix E)) * D * (U : CMatrix E)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = D * (U : CMatrix E)ᴴ := by rw [hUU', Matrix.one_mul]
  let u' : m × E → ℂ := ((1 : CMatrix m) ⊗ₖ (W : CMatrix E)) *ᵥ u
  let v' : m × E → ℂ := ((1 : CMatrix m) ⊗ₖ (W : CMatrix E)) *ᵥ v
  have hcomm : ∀ w : m × E → ℂ,
      ((1 : CMatrix m) ⊗ₖ (W : CMatrix E)) *ᵥ (((1 : CMatrix m) ⊗ₖ P) *ᵥ w) =
        ((1 : CMatrix m) ⊗ₖ D) *ᵥ (((1 : CMatrix m) ⊗ₖ (W : CMatrix E)) *ᵥ w) := by
    intro w
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hWP]
  have hu'_supp : ((1 : CMatrix m) ⊗ₖ D) *ᵥ u' = u' := by
    dsimp only [u']
    rw [← hcomm u, hsupp]
  have hu'_zero : ∀ (i : m) (e : E), hPh.eigenvalues e ≠ 1 → u' (i, e) = 0 := by
    intro i e he
    have he0 : hPh.eigenvalues e = 0 :=
      (eigenvalues_eq_zero_or_one_of_isProj hPh hPP e).resolve_right he
    have hpt := congrFun hu'_supp (i, e)
    rw [one_kron_diagonal_mulVec, he0, Complex.ofReal_zero, zero_mul] at hpt
    exact hpt.symm
  have hu'_norm : ∑ p, ‖u' p‖ ^ 2 = c :=
    (sum_norm_sq_one_kron_unitary_mulVec W u).trans hu
  have hv'_norm : ∑ p, ‖v' p‖ ^ 2 = c :=
    (sum_norm_sq_one_kron_unitary_mulVec W v).trans hv
  have hdiff' : ((1 : CMatrix m) ⊗ₖ D) *ᵥ v' - u' =
      ((1 : CMatrix m) ⊗ₖ (W : CMatrix E)) *ᵥ (((1 : CMatrix m) ⊗ₖ P) *ᵥ v - u) := by
    dsimp only [u', v']
    rw [Matrix.mulVec_sub, hcomm v]
  have hclose' : ∑ p, ‖(((1 : CMatrix m) ⊗ₖ D) *ᵥ v' - u') p‖ ^ 2 ≤ δ ^ 2 * c := by
    rw [hdiff', sum_norm_sq_one_kron_unitary_mulVec]
    exact hclose
  let β := { e : E // hPh.eigenvalues e = 1 }
  let γ := { e : E // hPh.eigenvalues e ≠ 1 }
  let x : β → m → ℂ := fun e i => v' (i, e.1)
  let z : β → m → ℂ := fun e i => u' (i, e.1)
  let y : γ → m → ℂ := fun e i => v' (i, e.1)
  have htr_v : QIT.partialTraceB (vecMulVec v (star v)) =
      ∑ j : β, vecMulVec (x j) (star (x j)) + ∑ p : γ, vecMulVec (y p) (star (y p)) := by
    rw [← partialTraceB_vecMulVec_one_kron_unitary W v, partialTraceB_vecMulVec_eq_sum]
    exact (sum_subtype_add_not (fun e : E => hPh.eigenvalues e = 1)
      (fun e : E => vecMulVec (fun i => v' (i, e)) (star (fun i => v' (i, e))))).symm
  have htr_u : QIT.partialTraceB (vecMulVec u (star u)) =
      ∑ j : β, vecMulVec (z j) (star (z j)) := by
    rw [← partialTraceB_vecMulVec_one_kron_unitary W u, partialTraceB_vecMulVec_eq_sum,
      ← sum_subtype_add_not (fun e : E => hPh.eigenvalues e = 1)
        (fun e : E => vecMulVec (fun i => u' (i, e)) (star (fun i => u' (i, e))))]
    have hzero_γ : ∑ e : γ, vecMulVec (fun i => u' (i, e.1)) (star (fun i => u' (i, e.1))) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      ext i i'
      simp [Matrix.vecMulVec_apply, hu'_zero i e.1 e.2]
    rw [hzero_γ, add_zero]
  have hz : ∑ j : β, ∑ i : m, ‖z j i‖ ^ 2 = c := by
    have h0 : ∑ e : γ, ∑ i : m, ‖u' (i, e.1)‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun i _ => ?_
      simp [hu'_zero i e.1 e.2]
    calc ∑ j : β, ∑ i : m, ‖z j i‖ ^ 2
        = ∑ j : β, ∑ i : m, ‖u' (i, j.1)‖ ^ 2 + ∑ e : γ, ∑ i : m, ‖u' (i, e.1)‖ ^ 2 := by
          rw [h0, add_zero]
      _ = ∑ e : E, ∑ i : m, ‖u' (i, e)‖ ^ 2 :=
          sum_subtype_add_not (fun e : E => hPh.eigenvalues e = 1) fun e => ∑ i : m, ‖u' (i, e)‖ ^ 2
      _ = ∑ p : m × E, ‖u' p‖ ^ 2 :=
          (Fintype.sum_prod_type_right (fun p : m × E => ‖u' p‖ ^ 2)).symm
      _ = c := hu'_norm
  have hxy : ∑ j : β, ∑ i : m, ‖x j i‖ ^ 2 + ∑ p : γ, ∑ i : m, ‖y p i‖ ^ 2 = c := by
    calc ∑ j : β, ∑ i : m, ‖x j i‖ ^ 2 + ∑ p : γ, ∑ i : m, ‖y p i‖ ^ 2
        = ∑ e : E, ∑ i : m, ‖v' (i, e)‖ ^ 2 :=
          sum_subtype_add_not (fun e : E => hPh.eigenvalues e = 1) fun e => ∑ i : m, ‖v' (i, e)‖ ^ 2
      _ = ∑ p : m × E, ‖v' p‖ ^ 2 :=
          (Fintype.sum_prod_type_right (fun p : m × E => ‖v' p‖ ^ 2)).symm
      _ = c := hv'_norm
  have hxz : ∑ j : β, ∑ i : m, ‖x j i - z j i‖ ^ 2 ≤ δ ^ 2 * c := by
    have hsub_β : ∀ (j : β) (i : m),
        x j i - z j i = (((1 : CMatrix m) ⊗ₖ D) *ᵥ v' - u') (i, j.1) := by
      intro j i
      simp only [x, z, D, Pi.sub_apply, one_kron_diagonal_mulVec, j.2, Complex.ofReal_one, one_mul]
    have hsub_γ : ∀ (e : γ) (i : m),
        (((1 : CMatrix m) ⊗ₖ D) *ᵥ v' - u') (i, e.1) = 0 := by
      intro e i
      have he0 : hPh.eigenvalues e.1 = 0 :=
        (eigenvalues_eq_zero_or_one_of_isProj hPh hPP e.1).resolve_right e.2
      simp only [D, Pi.sub_apply, one_kron_diagonal_mulVec, he0, Complex.ofReal_zero, zero_mul,
        hu'_zero i e.1 e.2, sub_self]
    have heq : ∑ j : β, ∑ i : m, ‖x j i - z j i‖ ^ 2 =
        ∑ p : m × E, ‖(((1 : CMatrix m) ⊗ₖ D) *ᵥ v' - u') p‖ ^ 2 := by
      have h0 : ∑ e : γ, ∑ i : m, ‖(((1 : CMatrix m) ⊗ₖ D) *ᵥ v' - u') (i, e.1)‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun i _ => ?_
        simp [hsub_γ e i]
      calc ∑ j : β, ∑ i : m, ‖x j i - z j i‖ ^ 2
          = ∑ j : β, ∑ i : m, ‖(((1 : CMatrix m) ⊗ₖ D) *ᵥ v' - u') (i, j.1)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            rw [hsub_β j i]
        _ = ∑ j : β, ∑ i : m, ‖(((1 : CMatrix m) ⊗ₖ D) *ᵥ v' - u') (i, j.1)‖ ^ 2 +
            ∑ e : γ, ∑ i : m, ‖(((1 : CMatrix m) ⊗ₖ D) *ᵥ v' - u') (i, e.1)‖ ^ 2 := by
            rw [h0, add_zero]
        _ = ∑ e : E, ∑ i : m, ‖(((1 : CMatrix m) ⊗ₖ D) *ᵥ v' - u') (i, e)‖ ^ 2 :=
            sum_subtype_add_not (fun e : E => hPh.eigenvalues e = 1)
              fun e => ∑ i : m, ‖(((1 : CMatrix m) ⊗ₖ D) *ᵥ v' - u') (i, e)‖ ^ 2
        _ = ∑ p : m × E, ‖(((1 : CMatrix m) ⊗ₖ D) *ᵥ v' - u') p‖ ^ 2 :=
            (Fintype.sum_prod_type_right
              (fun p : m × E => ‖(((1 : CMatrix m) ⊗ₖ D) *ᵥ v' - u') p‖ ^ 2)).symm
    rw [heq]
    exact hclose'
  have htn := UB.traceNorm_split_le x z y hδ hz hxy hxz
  rw [← htr_v, ← htr_u] at htn
  linarith

/-- **v2 Lemma 6 (Orthogonal remainder, `ports.tex` Lemma `lem:orth-rem`)**:
Let `u = |ψ_id⟩` and `v = |ψ_sim⟩` be unit vectors on `m × E` (`H_out ⊗ H_disc`), and let
`P : CMatrix E` be an arbitrary orthogonal projector (`P.IsHermitian`, `P * P = P`) on `E`
whose range contains the discarded support of `u` (`(I ⊗ P) u = u`). If
`‖(I ⊗ P) v - u‖ ≤ δ`, then
`½ ‖Tr_E(|v⟩⟨v| - |u⟩⟨u|)‖₁ ≤ 2 δ`. -/
theorem orthogonal_discarded_remainder (P : CMatrix E)
    (hPh : P.IsHermitian) (hPP : P * P = P)
    (u v : m × E → ℂ) {δ : ℝ}
    (hu : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (m × E))‖ = 1)
    (hv : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (m × E))‖ = 1)
    (hsupp : ((1 : CMatrix m) ⊗ₖ P) *ᵥ u = u)
    (hclose : ‖(WithLp.toLp 2 (((1 : CMatrix m) ⊗ₖ P) *ᵥ v - u) :
      EuclideanSpace ℂ (m × E))‖ ≤ δ) :
    (1 / 2 : ℝ) * QIT.traceNorm
        (QIT.partialTraceB (vecMulVec v (star v)) - QIT.partialTraceB (vecMulVec u (star u))) ≤
      2 * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hclose
  have hu' : ∑ p, ‖u p‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 u), hu, one_pow]
  have hv' : ∑ p, ‖v p‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v), hv, one_pow]
  have hclose' : ∑ p, ‖(((1 : CMatrix m) ⊗ₖ P) *ᵥ v - u) p‖ ^ 2 ≤ δ ^ 2 * 1 := by
    rw [mul_one, ← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (((1 : CMatrix m) ⊗ₖ P) *ᵥ v - u))]
    exact pow_le_pow_left₀ (norm_nonneg _) hclose 2
  simpa only [mul_one] using
    orthogonal_discarded_remainder_homog P hPh hPP u v hδ hu' hv' hsupp hclose'

/-- Reduced state of a unit vector on `m × E` after tracing out `E`. -/
def reducedStateOfUnitVec (w : m × E → ℂ)
    (hw : ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (m × E))‖ = 1) : QIT.State m where
  matrix := QIT.partialTraceB (vecMulVec w (star w))
  pos := by
    rw [partialTraceB_vecMulVec_eq_sum]
    exact Matrix.posSemidef_sum Finset.univ fun e _ => Matrix.posSemidef_vecMulVec_self_star _
  trace_eq_one := by
    rw [partialTraceB_vecMulVec_eq_sum, Matrix.trace_sum]
    have hsum : ∑ e : E, (vecMulVec (fun i => w (i, e)) (star (fun i => w (i, e)))).trace =
        ((∑ p : m × E, ‖w p‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Matrix.trace_vecMulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, ← starRingEnd_apply, Complex.mul_conj', Complex.ofReal_pow]
    rw [hsum, ← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 w), hw, one_pow, Complex.ofReal_one]

/-- **v2 Lemma 6 (`QIT.State` form)**: exact `State.normalizedTraceDistance` bound between the
reduced states `Tr_E |v⟩⟨v|` and `Tr_E |u⟩⟨u|`. -/
theorem orthogonal_discarded_remainder_state (P : CMatrix E)
    (hPh : P.IsHermitian) (hPP : P * P = P)
    (u v : m × E → ℂ) {δ : ℝ}
    (hu : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (m × E))‖ = 1)
    (hv : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (m × E))‖ = 1)
    (hsupp : ((1 : CMatrix m) ⊗ₖ P) *ᵥ u = u)
    (hclose : ‖(WithLp.toLp 2 (((1 : CMatrix m) ⊗ₖ P) *ᵥ v - u) :
      EuclideanSpace ℂ (m × E))‖ ≤ δ) :
    (reducedStateOfUnitVec v hv).normalizedTraceDistance (reducedStateOfUnitVec u hu) ≤ 2 * δ :=
  orthogonal_discarded_remainder P hPh hPP u v hu hv hsupp hclose

/-- **Unitary covariance / invariance of v2 Lemma 6** under an arbitrary unitary rotation
`W : Matrix.unitaryGroup E ℂ` of the discarded register `E`: conjugating `P ↦ W P Wᴴ` and
rotating `u ↦ (1 ⊗ W) u`, `v ↦ (1 ⊗ W) v` preserves the projector axioms, the support
premise, the norm of the projected difference, and both reduced states. -/
theorem orthogonal_discarded_remainder_unitary_covariant (W : Matrix.unitaryGroup E ℂ)
    (P : CMatrix E) (hPh : P.IsHermitian) (hPP : P * P = P) (u v : m × E → ℂ) :
    let P' : CMatrix E := (W : CMatrix E) * P * (W : CMatrix E)ᴴ
    let u' : m × E → ℂ := ((1 : CMatrix m) ⊗ₖ (W : CMatrix E)) *ᵥ u
    let v' : m × E → ℂ := ((1 : CMatrix m) ⊗ₖ (W : CMatrix E)) *ᵥ v
    (P'.IsHermitian ∧ P' * P' = P') ∧
      (((1 : CMatrix m) ⊗ₖ P') *ᵥ u' = u' ↔ ((1 : CMatrix m) ⊗ₖ P) *ᵥ u = u) ∧
      ‖(WithLp.toLp 2 (((1 : CMatrix m) ⊗ₖ P') *ᵥ v' - u') : EuclideanSpace ℂ (m × E))‖ =
        ‖(WithLp.toLp 2 (((1 : CMatrix m) ⊗ₖ P) *ᵥ v - u) : EuclideanSpace ℂ (m × E))‖ ∧
      QIT.partialTraceB (vecMulVec u' (star u')) = QIT.partialTraceB (vecMulVec u (star u)) ∧
      QIT.partialTraceB (vecMulVec v' (star v')) = QIT.partialTraceB (vecMulVec v (star v)) := by
  have hW1 : (W : CMatrix E)ᴴ * (W : CMatrix E) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem W.2
  have hW2 : (W : CMatrix E) * (W : CMatrix E)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem W.2
  dsimp only
  have hP'_herm : ((W : CMatrix E) * P * (W : CMatrix E)ᴴ).IsHermitian :=
    Matrix.isHermitian_mul_mul_conjTranspose (W : CMatrix E) hPh
  have hP'_idem :
      ((W : CMatrix E) * P * (W : CMatrix E)ᴴ) * ((W : CMatrix E) * P * (W : CMatrix E)ᴴ) =
        (W : CMatrix E) * P * (W : CMatrix E)ᴴ := by
    calc ((W : CMatrix E) * P * (W : CMatrix E)ᴴ) * ((W : CMatrix E) * P * (W : CMatrix E)ᴴ)
        = (W : CMatrix E) * P * ((W : CMatrix E)ᴴ * (W : CMatrix E)) * P * (W : CMatrix E)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (W : CMatrix E) * (P * P) * (W : CMatrix E)ᴴ := by
          rw [hW1, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (W : CMatrix E) * P * (W : CMatrix E)ᴴ := by rw [hPP]
  have hcomm : ∀ w : m × E → ℂ,
      ((1 : CMatrix m) ⊗ₖ ((W : CMatrix E) * P * (W : CMatrix E)ᴴ)) *ᵥ
          (((1 : CMatrix m) ⊗ₖ (W : CMatrix E)) *ᵥ w) =
        ((1 : CMatrix m) ⊗ₖ (W : CMatrix E)) *ᵥ (((1 : CMatrix m) ⊗ₖ P) *ᵥ w) := by
    intro w
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, hW1,
      Matrix.mul_one]
  refine ⟨⟨hP'_herm, hP'_idem⟩, ?_, ?_,
    partialTraceB_vecMulVec_one_kron_unitary W u,
    partialTraceB_vecMulVec_one_kron_unitary W v⟩
  · rw [hcomm u]
    constructor
    · intro h
      have h' := congrArg (fun x => ((1 : CMatrix m) ⊗ₖ (W : CMatrix E)ᴴ) *ᵥ x) h
      dsimp only at h'
      have hinv : ∀ x : m × E → ℂ,
          ((1 : CMatrix m) ⊗ₖ (W : CMatrix E)ᴴ) *ᵥ (((1 : CMatrix m) ⊗ₖ (W : CMatrix E)) *ᵥ x) = x := by
        intro x
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hW1,
          Matrix.one_kronecker_one, Matrix.one_mulVec]
      rwa [hinv, hinv] at h'
    · intro h
      rw [h]
  · rw [hcomm v, ← Matrix.mulVec_sub, norm_toLp_one_kron_unitary_mulVec]

end Lemma6

/-! ===========================================================================
## Part 2: v2 Lemma 11 — Radial factorization & trace-one Wishart distribution
=========================================================================== -/

section Lemma11

variable {d : ℕ}

/-- The traceless Hermitian subspace `H₀ = {y ∈ HE d | Tr(ψ y) = 0}` (tangent space of the
trace-one affine hyperplane, of real dimension `d² - 1`). -/
def tracelessSubspace (d : ℕ) : Submodule ℝ (UB.HE d) :=
  LinearMap.ker (UB.trRLin d)

/-- The unit vector `u₀ = (1 / √d) • ψ⁻¹(1)` normal to the trace-one hyperplane in `HE d`. -/
def unitTraceDir (d : ℕ) : UB.HE d :=
  (Real.sqrt (d : ℝ))⁻¹ • UB.hermCoordInv d 1

/-- The maximally mixed center `c₀ = (1 / d) • ψ⁻¹(1)` on the trace-one hyperplane (`ψ c₀ = I/d`). -/
def centerTraceOne (d : ℕ) : UB.HE d :=
  ((d : ℝ))⁻¹ • UB.hermCoordInv d 1

/-- Hilbert–Schmidt coordinate space `ℝ^{d² - 1}` for the trace-one hyperplane. -/
abbrev SliceCoord (d : ℕ) := EuclideanSpace ℝ (Fin (d * d - 1))

private lemma trR_hermCoordInv_one (d : ℕ) : UB.trR (UB.hermCoordInv d 1) = (d : ℝ) := by
  rw [UB.trR_hermCoordInv Matrix.isHermitian_one, Matrix.trace_one, Fintype.card_fin]
  simp

private lemma inner_hermCoordInv_one (x : UB.HE d) :
    inner ℝ (UB.hermCoordInv d 1) x = UB.trR x := by
  rw [← UB.re_trace_hermCoord_mul, UB.hermCoord_hermCoordInv Matrix.isHermitian_one, Matrix.one_mul]
  rfl

private lemma norm_hermCoordInv_one (d : ℕ) :
    ‖UB.hermCoordInv d 1‖ = Real.sqrt (d : ℝ) := by
  have hsq : ‖UB.hermCoordInv d 1‖ ^ 2 = (d : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_hermCoordInv_one, trR_hermCoordInv_one]
  rw [← Real.sqrt_sq (norm_nonneg (UB.hermCoordInv d 1)), hsq]

private lemma norm_unitTraceDir [NeZero d] : ‖unitTraceDir d‖ = 1 := by
  have hd : (0 : ℝ) < Real.sqrt (d : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d)))
  rw [unitTraceDir, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd, norm_hermCoordInv_one,
    inv_mul_cancel₀ hd.ne']

private lemma inner_unitTraceDir (x : UB.HE d) :
    inner ℝ (unitTraceDir d) x = (Real.sqrt (d : ℝ))⁻¹ * UB.trR x := by
  rw [unitTraceDir, inner_smul_left, RCLike.conj_to_real, inner_hermCoordInv_one]

private lemma trR_unitTraceDir [NeZero d] : UB.trR (unitTraceDir d) = Real.sqrt (d : ℝ) := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hsq : Real.sqrt (d : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d)))).ne'
  rw [unitTraceDir, ← UB.trRLin_apply, map_smul, smul_eq_mul, UB.trRLin_apply,
    trR_hermCoordInv_one]
  calc (Real.sqrt (d : ℝ))⁻¹ * (d : ℝ)
      = (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := by
        rw [Real.mul_self_sqrt hd0]
    _ = Real.sqrt (d : ℝ) := by rw [← mul_assoc, inv_mul_cancel₀ hsq, one_mul]

private lemma trR_centerTraceOne [NeZero d] : UB.trR (centerTraceOne d) = 1 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [centerTraceOne, ← UB.trRLin_apply, map_smul, smul_eq_mul, UB.trRLin_apply,
    trR_hermCoordInv_one, inv_mul_cancel₀ hd]

private lemma smul_unitTraceDir_eq_center [NeZero d] (t : ℝ) :
    ((Real.sqrt (d : ℝ))⁻¹ * t) • unitTraceDir d = t • centerTraceOne d := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  rw [unitTraceDir, centerTraceOne, smul_smul, smul_smul]
  congr 1
  calc (Real.sqrt (d : ℝ))⁻¹ * t * (Real.sqrt (d : ℝ))⁻¹
      = t * ((Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ))⁻¹) := by rw [mul_inv]; ring
    _ = t * ((d : ℝ))⁻¹ := by rw [Real.mul_self_sqrt hd0]

/-- The traceless Hermitian subspace has real dimension `d² - 1` for `d ≥ 1`. -/
theorem finrank_tracelessSubspace (d : ℕ) [NeZero d] :
    Module.finrank ℝ (tracelessSubspace d) = d * d - 1 := by
  have hsurj : LinearMap.range (UB.trRLin d) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    refine ⟨r • centerTraceOne d, ?_⟩
    rw [map_smul, smul_eq_mul, UB.trRLin_apply, trR_centerTraceOne, mul_one]
  have hrank := LinearMap.finrank_range_add_finrank_ker (UB.trRLin d)
  rw [hsurj, finrank_top, Module.finrank_self, UB.finrank_HE] at hrank
  change 1 + Module.finrank ℝ (tracelessSubspace d) = d * d at hrank
  omega

/-- Canonical orthonormal basis of the traceless Hermitian subspace `H₀` indexed by
`Fin (d² - 1)`. -/
def tracelessBasis (d : ℕ) [NeZero d] :
    OrthonormalBasis (Fin (d * d - 1)) ℝ (tracelessSubspace d) :=
  (stdOrthonormalBasis ℝ (tracelessSubspace d)).reindex (finCongr (finrank_tracelessSubspace d))

/-- Linear isometry `SliceCoord d →ₗᵢ[ℝ] HE d` identifying `ℝ^{d² - 1}` with the traceless
Hermitian subspace `H₀` in Hilbert–Schmidt norm. -/
def tracelessIso (d : ℕ) [NeZero d] : SliceCoord d →ₗᵢ[ℝ] UB.HE d :=
  (tracelessSubspace d).subtypeₗᵢ.comp (tracelessBasis d).repr.symm.toLinearIsometry

private lemma tracelessIso_mem (d : ℕ) [NeZero d] (z : SliceCoord d) :
    tracelessIso d z ∈ tracelessSubspace d :=
  ((tracelessBasis d).repr.symm z).2

private lemma trR_tracelessIso [NeZero d] (z : SliceCoord d) :
    UB.trR (tracelessIso d z) = 0 :=
  tracelessIso_mem d z

private lemma inner_unitTraceDir_tracelessIso [NeZero d] (z : SliceCoord d) :
    inner ℝ (unitTraceDir d) (tracelessIso d z) = 0 := by
  rw [inner_unitTraceDir, trR_tracelessIso, mul_zero]

/-- Affine Hilbert–Schmidt isometry `z ↦ c₀ + ι(z)` from `ℝ^{d² - 1}` onto the trace-one
Hermitian hyperplane `{x ∈ HE d | Tr(ψ x) = 1}`. -/
def sliceCoordMap (d : ℕ) [NeZero d] (z : SliceCoord d) : UB.HE d :=
  centerTraceOne d + tracelessIso d z

/-- The trace-one Hermitian `d × d` matrix associated with Hilbert–Schmidt slice coordinate `z`. -/
def sliceMat (d : ℕ) [NeZero d] (z : SliceCoord d) : Matrix (Fin d) (Fin d) ℂ :=
  UB.hermCoord d (sliceCoordMap d z)

theorem sliceMat_isHermitian [NeZero d] (z : SliceCoord d) : (sliceMat d z).IsHermitian :=
  UB.hermCoord_isHermitian _

theorem trR_sliceCoordMap [NeZero d] (z : SliceCoord d) : UB.trR (sliceCoordMap d z) = 1 := by
  rw [sliceCoordMap, ← UB.trRLin_apply, map_add, UB.trRLin_apply, UB.trRLin_apply,
    trR_centerTraceOne, trR_tracelessIso, add_zero]

theorem trace_sliceMat [NeZero d] (z : SliceCoord d) : (sliceMat d z).trace = 1 := by
  rw [sliceMat, UB.trace_hermCoord, trR_sliceCoordMap, Complex.ofReal_one]

theorem sliceCoordMap_isometry [NeZero d] (z₁ z₂ : SliceCoord d) :
    ‖sliceCoordMap d z₁ - sliceCoordMap d z₂‖ = ‖z₁ - z₂‖ := by
  rw [sliceCoordMap, sliceCoordMap, add_sub_add_left_eq_sub, ← map_sub,
    LinearIsometry.norm_map]

/-- The closed trace-one positive semidefinite slice `{τ ⪰ 0, Tr τ = 1}` in `SliceCoord d`. -/
def traceOnePSD (d : ℕ) [NeZero d] : Set (SliceCoord d) :=
  { z | (sliceMat d z).PosSemidef }

/-- The open trace-one positive definite slice `{τ ≻ 0, Tr τ = 1}` in `SliceCoord d`. -/
def traceOnePosDef (d : ℕ) [NeZero d] : Set (SliceCoord d) :=
  { z | (sliceMat d z).PosDef }

/-- The paper's unnormalized density `1_{τ ⪰ 0} det(τ)^{4d}` with respect to Hilbert–Schmidt
volume on the trace-one hyperplane (`decoder.tex` §G.2). -/
def traceOneWeight (d : ℕ) [NeZero d] (z : SliceCoord d) : ℝ :=
  (traceOnePSD d).indicator (fun w => UB.detR (sliceCoordMap d w) ^ UB.rexp d) z

/-- **Boundary vanishing**: on the boundary `{τ ⪰ 0, Tr τ = 1} \ {τ ≻ 0, Tr τ = 1}` the
determinant vanishes and `rexp d = 4d ≥ 4 > 0`, so `det(τ)^{4d} = 0`. Thus the paper's weight
on the closed PSD slice coincides pointwise with the indicator on the open PD slice. -/
theorem traceOneWeight_eq_posDef_indicator (d : ℕ) [NeZero d] (z : SliceCoord d) :
    traceOneWeight d z =
      (traceOnePosDef d).indicator (fun w => UB.detR (sliceCoordMap d w) ^ UB.rexp d) z := by
  by_cases hpd : z ∈ traceOnePosDef d
  · have hpsd : z ∈ traceOnePSD d := hpd.posSemidef
    rw [traceOneWeight, Set.indicator_of_mem hpsd, Set.indicator_of_mem hpd]
  · rw [Set.indicator_of_notMem hpd]
    by_cases hpsd : z ∈ traceOnePSD d
    · rw [traceOneWeight, Set.indicator_of_mem hpsd]
      have hdet0 : (sliceMat d z).det = 0 := by
        by_contra hne
        exact hpd (hpsd.posDef_iff_det_ne_zero.2 hne)
      have hdetR0 : UB.detR (sliceCoordMap d z) = 0 := by
        rw [UB.detR, ← sliceMat, hdet0, Complex.zero_re]
      have hr : UB.rexp d ≠ 0 := by
        rw [UB.rexp]
        have := NeZero.ne d
        omega
      rw [hdetR0, zero_pow hr]
    · rw [traceOneWeight, Set.indicator_of_notMem hpsd]

/-- Normalization constant `Z_slice(d) = ∫_{τ ⪰ 0, Tr τ = 1} det(τ)^{4d} d_HS τ`. -/
def Zslice (d : ℕ) [NeZero d] : ℝ :=
  ∫ z : SliceCoord d, traceOneWeight d z

/-- Expectation under the paper's trace-one distribution proportional to `det(τ)^{4d}`
with respect to Hilbert–Schmidt volume on `{τ ⪰ 0, Tr τ = 1}`. -/
def traceOneExp (d : ℕ) [NeZero d] (G : Matrix (Fin d) (Fin d) ℂ → ℂ) : ℂ :=
  (Zslice d)⁻¹ • ∫ z : SliceCoord d, traceOneWeight d z • G (sliceMat d z)

/-- The `k`-fold tensor moment matrix `E_slice[τ^{⊗k}]` under the paper's trace-one
`det(τ)^{4d}` law. -/
def traceOneSigma (d k : ℕ) [NeZero d] : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
  Matrix.of fun x y => traceOneExp d (fun M => UB.tpow k M x y)

/-- Orthogonal linear isometry equivalence `WithLp 2 (ℝ × SliceCoord d) ≃ₗᵢ[ℝ] HE d`
splitting `HE d` into the trace direction `u₀` and the traceless hyperplane `H₀`. -/
def splitIsoEquiv (d : ℕ) [NeZero d] : WithLp 2 (ℝ × SliceCoord d) ≃ₗᵢ[ℝ] UB.HE d where
  toLinearEquiv :=
    LinearEquiv.ofLinear
      { toFun := fun p => (WithLp.ofLp p).1 • unitTraceDir d + tracelessIso d (WithLp.ofLp p).2
        map_add' := fun p q => by
          simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, add_smul, map_add]
          abel
        map_smul' := fun r p => by
          simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add,
            smul_smul, map_smul, RingHom.id_apply] }
      { toFun := fun x =>
          WithLp.toLp 2
            (inner ℝ (unitTraceDir d) x,
              (tracelessBasis d).repr
                ⟨x - inner ℝ (unitTraceDir d) x • unitTraceDir d, by
                  show UB.trR (x - inner ℝ (unitTraceDir d) x • unitTraceDir d) = 0
                  rw [← UB.trRLin_apply, map_sub, map_smul, smul_eq_mul, UB.trRLin_apply,
                    UB.trRLin_apply, inner_unitTraceDir, trR_unitTraceDir]
                  have hsq : Real.sqrt (d : ℝ) ≠ 0 :=
                    (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d)))).ne'
                  field_simp [hsq]
                  ring⟩)
        map_add' := fun x y => by
          apply (WithLp.equiv 2 (ℝ × SliceCoord d)).injective
          refine Prod.ext (inner_add_right _ _ _) ?_
          change (tracelessBasis d).repr _ =
            (tracelessBasis d).repr _ + (tracelessBasis d).repr _
          rw [← map_add]
          congr 1
          ext1
          simp only [Submodule.coe_add, inner_add_right, add_smul]
          abel
        map_smul' := fun r x => by
          apply (WithLp.equiv 2 (ℝ × SliceCoord d)).injective
          refine Prod.ext (inner_smul_right _ _ _) ?_
          change (tracelessBasis d).repr _ = r • (tracelessBasis d).repr _
          rw [← map_smul (tracelessBasis d).repr r]
          congr 1
          ext1
          simp only [Submodule.coe_smul, inner_smul_right, smul_sub, smul_smul] }
      (by
        refine LinearMap.ext fun x => ?_
        dsimp only [LinearMap.comp_apply, LinearMap.id_apply, WithLp.ofLp_toLp]
        change inner ℝ (unitTraceDir d) x • unitTraceDir d +
            ((tracelessBasis d).repr.symm ((tracelessBasis d).repr _)).1 = x
        rw [LinearIsometryEquiv.symm_apply_apply]
        exact add_sub_cancel _ x)
      (by
        refine LinearMap.ext fun p => ?_
        rcases p with ⟨s, y⟩
        apply (WithLp.equiv 2 (ℝ × SliceCoord d)).injective
        have h1 : inner ℝ (unitTraceDir d) (s • unitTraceDir d + tracelessIso d y) = s := by
          rw [inner_add_right, inner_smul_right, inner_unitTraceDir_tracelessIso, add_zero,
            real_inner_self_eq_norm_sq, norm_unitTraceDir, one_pow, mul_one]
        have hsub : (s • unitTraceDir d + tracelessIso d y) -
            inner ℝ (unitTraceDir d) (s • unitTraceDir d + tracelessIso d y) •
              unitTraceDir d = ((tracelessBasis d).repr.symm y).1 := by
          rw [h1]
          exact add_sub_cancel_left (s • unitTraceDir d) ((tracelessBasis d).repr.symm y).1
        have h2 : (⟨(s • unitTraceDir d + tracelessIso d y) -
              inner ℝ (unitTraceDir d) (s • unitTraceDir d + tracelessIso d y) •
                unitTraceDir d, by
              rw [hsub]; exact ((tracelessBasis d).repr.symm y).2⟩ : tracelessSubspace d) =
            (tracelessBasis d).repr.symm y := Subtype.ext hsub
        exact Prod.ext h1
          ((congrArg (tracelessBasis d).repr h2).trans
            ((tracelessBasis d).repr.apply_symm_apply y)))
  norm_map' := by
    intro p
    rcases p with ⟨s, y⟩
    change ‖s • unitTraceDir d + tracelessIso d y‖ = ‖(WithLp.toLp 2 (s, y) : WithLp 2 (ℝ × SliceCoord d))‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, norm_unitTraceDir, mul_one, sq_abs,
      inner_smul_left, RCLike.conj_to_real, inner_unitTraceDir_tracelessIso, mul_zero, mul_zero,
      add_zero, LinearIsometry.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]

private lemma splitIsoEquiv_apply [NeZero d] (s : ℝ) (y : SliceCoord d) :
    splitIsoEquiv d (WithLp.toLp 2 (s, y)) = s • unitTraceDir d + tracelessIso d y :=
  rfl

private def splitMap (d : ℕ) [NeZero d] (p : ℝ × SliceCoord d) : UB.HE d :=
  p.1 • unitTraceDir d + tracelessIso d p.2

private lemma splitMap_measurePreserving (d : ℕ) [NeZero d] :
    MeasurePreserving (splitMap d) volume volume := by
  have hcomp : splitMap d = (splitIsoEquiv d : WithLp 2 (ℝ × SliceCoord d) → UB.HE d) ∘
      (WithLp.toLp 2) := rfl
  rw [hcomp]
  exact (splitIsoEquiv d).measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (SliceCoord d))

private lemma splitMap_measurableEmbedding (d : ℕ) [NeZero d] :
    MeasurableEmbedding (splitMap d) := by
  let hLp : (ℝ × SliceCoord d) ≃ₜ WithLp 2 (ℝ × SliceCoord d) :=
    { toEquiv := (WithLp.equiv 2 (ℝ × SliceCoord d)).symm
      continuous_toFun :=
        (WithLp.linearEquiv 2 ℝ (ℝ × SliceCoord d)).symm.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun :=
        (WithLp.linearEquiv 2 ℝ (ℝ × SliceCoord d)).toLinearMap.continuous_of_finiteDimensional }
  have hcomp : splitMap d = (splitIsoEquiv d : WithLp 2 (ℝ × SliceCoord d) → UB.HE d) ∘ hLp := rfl
  rw [hcomp]
  exact (splitIsoEquiv d).toHomeomorph.measurableEmbedding.comp hLp.measurableEmbedding

private lemma detR_smul (t : ℝ) (x : UB.HE d) : UB.detR (t • x) = t ^ d * UB.detR x := by
  have hsm : UB.hermCoord d (t • x) = (t : ℂ) • UB.hermCoord d x := by
    rw [map_smul]
    ext i j
    simp [Complex.real_smul]
  have h1 : (UB.hermCoord d (t • x)).det = ((t ^ d : ℝ) : ℂ) * (UB.hermCoord d x).det := by
    rw [hsm, Matrix.det_smul, Fintype.card_fin, Complex.ofReal_pow]
  rw [UB.detR, h1, UB.det_hermCoord, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma smul_mem_posCone_iff [NeZero d] {t : ℝ} (ht : 0 < t) (x : UB.HE d) :
    t • x ∈ UB.posCone d ↔ x ∈ UB.posCone d := by
  simp only [UB.mem_posCone, map_smul]
  constructor
  · intro h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (UB.hermCoord_isHermitian x) fun v hv => ?_
    have h1 := h.dotProduct_mulVec_pos hv
    rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] at h1
    have hinv : (0 : ℂ) < ((t⁻¹ : ℝ) : ℂ) := Complex.zero_lt_real.2 (inv_pos.2 ht)
    have h2 := mul_pos hinv h1
    rwa [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne', Complex.ofReal_one,
      one_mul] at h2
  · intro h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      ((UB.hermCoord_isHermitian x).smul (IsSelfAdjoint.all t)) fun v hv => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]
    exact mul_pos (Complex.zero_lt_real.2 ht) (h.dotProduct_mulVec_pos hv)

private lemma tau_smul_sliceCoordMap [NeZero d] {t : ℝ} (ht : 0 < t) (z : SliceCoord d) :
    UB.tau (t • sliceCoordMap d z) = sliceMat d z := by
  have htr : UB.trR (t • sliceCoordMap d z) = t := by
    rw [← UB.trRLin_apply, map_smul, smul_eq_mul, UB.trRLin_apply, trR_sliceCoordMap, mul_one]
  rw [UB.tau_def, htr, map_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, sliceMat]

/-- The exact radial Jacobian exponent identity:
`(d² - 1) + 4 d² = 5 d² - 1` (for `d ≥ 1`). -/
theorem radial_jacobian_exponent (d : ℕ) [NeZero d] :
    (d * d - 1) + d * UB.rexp d = 5 * d * d - 1 := by
  have hd : 1 ≤ d * d := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne d))
    (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1 : d * UB.rexp d = 4 * (d * d) := by rw [UB.rexp]; ring
  have h2 : 5 * d * d = 5 * (d * d) := by ring
  rw [h1, h2]
  omega

/-- The 1D radial Gamma integral:
`∫_{t > 0} t^{5d² - 1 + N} e^{-t} dt = Γ(5d² + N)`. -/
theorem radial_gamma_integral (d N : ℕ) [NeZero d] :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (5 * d * d - 1 + N) * Real.exp (-t) =
      Real.Gamma (5 * (d : ℝ) ^ 2 + (N : ℝ)) := by
  have hd1 : 1 ≤ d * d := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne d))
    (Nat.pos_of_ne_zero (NeZero.ne d))
  have hd5 : 1 ≤ 5 * d * d := by
    have h2 : 5 * d * d = 5 * (d * d) := by ring
    omega
  have hs : (0 : ℝ) < 5 * (d : ℝ) ^ 2 + (N : ℝ) := by
    have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
    positivity
  have hexp : 5 * (d : ℝ) ^ 2 + (N : ℝ) - 1 = ((5 * d * d - 1 + N : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hd5]
    push_cast
    ring
  rw [Real.Gamma_eq_integral hs]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [hexp, Real.rpow_natCast, mul_comm]

/-- **Master radial-factorization identity** for `X = t • τ` (`t = Tr X > 0`, `τ = X / Tr X`):
for any `N : ℕ` and any function `G : Matrix (Fin d) (Fin d) ℂ → V` such that
`x ↦ (weight x * (Tr x)^N) • G(τ(x))` is integrable on `HE d`,
`∫_{HE d} det(X)^{4d} e^{-Tr X} (Tr X)^N G(X / Tr X) dx`
`= (Γ(5d² + N) / √d) • ∫_{τ ⪰ 0, Tr τ = 1} det(τ)^{4d} G(τ) d_HS τ`. -/
theorem radial_factorization_integral [NeZero d] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (N : ℕ) {G : Matrix (Fin d) (Fin d) ℂ → V}
    (hInt : Integrable (fun x : UB.HE d => (UB.weight x * UB.trR x ^ N) • G (UB.tau x))) :
    ∫ x : UB.HE d, (UB.weight x * UB.trR x ^ N) • G (UB.tau x) =
      (Real.Gamma (5 * (d : ℝ) ^ 2 + (N : ℝ)) / Real.sqrt (d : ℝ)) •
        ∫ z : SliceCoord d, traceOneWeight d z • G (sliceMat d z) := by
  let f : UB.HE d → V := fun x => (UB.weight x * UB.trR x ^ N) • G (UB.tau x)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hd_pos
  have hf_comp : Integrable (fun p : ℝ × SliceCoord d => f (splitMap d p)) (volume.prod volume) :=
    ((splitMap_measurePreserving d).integrable_comp_emb (splitMap_measurableEmbedding d)).2 hInt
  -- Step 1–2: orthogonal splitting + Fubini
  have hstep12 : ∫ x : UB.HE d, f x =
      ∫ s : ℝ, ∫ y : SliceCoord d, f (s • unitTraceDir d + tracelessIso d y) := by
    rw [← (splitMap_measurePreserving d).integral_comp (splitMap_measurableEmbedding d) f]
    exact MeasureTheory.integral_prod (fun p : ℝ × SliceCoord d => f (splitMap d p)) hf_comp
  -- Step 3: 1D scaling s = t / √d
  have hstep3 :
      (∫ s : ℝ, ∫ y : SliceCoord d, f (s • unitTraceDir d + tracelessIso d y)) =
        (Real.sqrt (d : ℝ))⁻¹ •
          ∫ t : ℝ, ∫ y : SliceCoord d, f (t • centerTraceOne d + tracelessIso d y) := by
    let h1 : ℝ → V := fun s => ∫ y : SliceCoord d, f (s • unitTraceDir d + tracelessIso d y)
    have hsm := MeasureTheory.Measure.integral_comp_smul (volume : Measure ℝ) h1
      ((Real.sqrt (d : ℝ))⁻¹)
    rw [Module.finrank_self, pow_one, inv_inv, abs_of_pos hsqrt_pos] at hsm
    have hinv : ∫ s : ℝ, h1 s =
        (Real.sqrt (d : ℝ))⁻¹ • ∫ t : ℝ, h1 ((Real.sqrt (d : ℝ))⁻¹ • t) := by
      rw [hsm, smul_smul, inv_mul_cancel₀ hsqrt_pos.ne', one_smul]
    refine hinv.trans ?_
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [h1]
    simp only [smul_eq_mul, smul_unitTraceDir_eq_center]
  -- Step 4: restrict to t > 0 (integrand vanishes for t ≤ 0 since trR > 0 on posCone)
  have hstep4 :
      (∫ t : ℝ, ∫ y : SliceCoord d, f (t • centerTraceOne d + tracelessIso d y)) =
        ∫ t in Set.Ioi (0 : ℝ),
          ∫ y : SliceCoord d, f (t • centerTraceOne d + tracelessIso d y) := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have ht0 : t ≤ 0 := not_lt.1 ht
    have hzero : ∀ y : SliceCoord d, f (t • centerTraceOne d + tracelessIso d y) = 0 := by
      intro y
      have hnot : t • centerTraceOne d + tracelessIso d y ∉ UB.posCone d := by
        intro hmem
        have hpos := UB.trR_pos hmem
        rw [← UB.trRLin_apply, map_add, map_smul, smul_eq_mul, UB.trRLin_apply, UB.trRLin_apply,
          trR_centerTraceOne, mul_one, trR_tracelessIso, add_zero] at hpos
        linarith
      simp only [f, UB.weight_of_notMem hnot, zero_mul, zero_smul]
    simp only [hzero, integral_zero]
  -- Step 5: for every t > 0, scale y = t • z on SliceCoord d (dimension d² - 1)
  have hstep5 : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∫ y : SliceCoord d, f (t • centerTraceOne d + tracelessIso d y)) =
        (t ^ (5 * d * d - 1 + N) * Real.exp (-t)) •
          ∫ z : SliceCoord d, traceOneWeight d z • G (sliceMat d z) := by
    intro t ht
    have ht_pos : 0 < t := ht
    let g_t : SliceCoord d → V := fun y => f (t • centerTraceOne d + tracelessIso d y)
    have hscale := MeasureTheory.Measure.integral_comp_smul (volume : Measure (SliceCoord d)) g_t t
    rw [finrank_euclideanSpace, Fintype.card_fin, abs_inv, abs_of_pos (pow_pos ht_pos _)] at hscale
    have hinner : ∫ y : SliceCoord d, g_t y =
        (t ^ (d * d - 1)) • ∫ z : SliceCoord d, g_t (t • z) := by
      rw [hscale, smul_smul, mul_inv_cancel₀ (pow_pos ht_pos _).ne', one_smul]
    have hpt : ∀ z : SliceCoord d,
        g_t (t • z) =
          (t ^ (d * UB.rexp d + N) * Real.exp (-t)) • (traceOneWeight d z • G (sliceMat d z)) := by
      intro z
      have harg : t • centerTraceOne d + tracelessIso d (t • z) = t • sliceCoordMap d z := by
        rw [map_smul, sliceCoordMap, smul_add]
      change f (t • centerTraceOne d + tracelessIso d (t • z)) = _
      rw [harg]
      dsimp only [f]
      by_cases hpd : z ∈ traceOnePosDef d
      · have hx : sliceCoordMap d z ∈ UB.posCone d := hpd
        have htx : t • sliceCoordMap d z ∈ UB.posCone d := (smul_mem_posCone_iff ht_pos _).2 hx
        have htr : UB.trR (t • sliceCoordMap d z) = t := by
          rw [← UB.trRLin_apply, map_smul, smul_eq_mul, UB.trRLin_apply, trR_sliceCoordMap,
            mul_one]
        rw [UB.weight_of_mem htx, detR_smul, mul_pow, ← pow_mul, htr,
          tau_smul_sliceCoordMap ht_pos, traceOneWeight_eq_posDef_indicator,
          Set.indicator_of_mem hpd, smul_smul]
        congr 1
        rw [pow_add]
        ring
      · have hx : sliceCoordMap d z ∉ UB.posCone d := hpd
        have htx : t • sliceCoordMap d z ∉ UB.posCone d :=
          mt (smul_mem_posCone_iff ht_pos _).1 hx
        rw [UB.weight_of_notMem htx, traceOneWeight_eq_posDef_indicator,
          Set.indicator_of_notMem hpd, zero_mul, zero_smul, zero_smul, smul_zero]
    rw [show (∫ y : SliceCoord d, f (t • centerTraceOne d + tracelessIso d y)) =
        ∫ y : SliceCoord d, g_t y from rfl, hinner]
    simp_rw [hpt, integral_smul, smul_smul]
    congr 1
    rw [← mul_assoc, ← pow_add, ← add_assoc, radial_jacobian_exponent d]
  -- Step 6–7: pull out slice integral and evaluate Gamma
  rw [hstep12, hstep3, hstep4, setIntegral_congr_fun measurableSet_Ioi hstep5,
    integral_smul_const, radial_gamma_integral d N, smul_smul, div_eq_inv_mul]

/-- Exact relation between the positive-cone normalization `Zc d` and the trace-one
Hilbert–Schmidt normalization `Zslice d`:
`Zc d = (Γ(5d²) / √d) * Zslice d`. -/
theorem Zc_eq_gamma_div_sqrt_mul_Zslice (d : ℕ) [NeZero d] :
    UB.Zc d = (Real.Gamma (5 * (d : ℝ) ^ 2) / Real.sqrt (d : ℝ)) * Zslice d := by
  have h := radial_factorization_integral (d := d) (V := ℝ) 0 (G := fun _ => (1 : ℝ))
    (by simp [UB.integrable_weight])
  simpa [UB.Zc, Zslice] using h

theorem Zslice_pos (d : ℕ) [NeZero d] : 0 < Zslice d := by
  have hZc := UB.Zc_pos d
  have hGamma : 0 < Real.Gamma (5 * (d : ℝ) ^ 2) := by
    refine Real.Gamma_pos_of_pos ?_
    have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
    positivity
  have hsqrt : 0 < Real.sqrt (d : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d)))
  have hfac : 0 < Real.Gamma (5 * (d : ℝ) ^ 2) / Real.sqrt (d : ℝ) := div_pos hGamma hsqrt
  rw [Zc_eq_gamma_div_sqrt_mul_Zslice d] at hZc
  exact pos_of_mul_pos_right hZc hfac.le

/-- **Exact law identification**: for any function `G : Matrix (Fin d) (Fin d) ℂ → ℂ` with
`weight • (G ∘ tau)` integrable, the positive-cone expectation `UB.wexp (G ∘ tau)` equals
the paper's trace-one expectation `traceOneExp d G` (the radial factor `Γ(5d²) / √d` cancels
identically upon normalization). -/
theorem wexp_comp_tau_eq_traceOneExp [NeZero d] {G : Matrix (Fin d) (Fin d) ℂ → ℂ}
    (hInt : Integrable (fun x : UB.HE d => UB.weight x • G (UB.tau x))) :
    UB.wexp (fun x => G (UB.tau x)) = traceOneExp d G := by
  have hrad := radial_factorization_integral (d := d) (V := ℂ) 0 (G := G)
    (by simpa using hInt)
  simp only [pow_zero, mul_one, Nat.cast_zero, add_zero] at hrad
  have hGamma : Real.Gamma (5 * (d : ℝ) ^ 2) ≠ 0 := by
    refine (Real.Gamma_pos_of_pos ?_).ne'
    have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
    positivity
  have hsqrt : Real.sqrt (d : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d)))).ne'
  have hfac : Real.Gamma (5 * (d : ℝ) ^ 2) / Real.sqrt (d : ℝ) ≠ 0 := div_ne_zero hGamma hsqrt
  rw [UB.wexp_def, hrad, Zc_eq_gamma_div_sqrt_mul_Zslice d, traceOneExp, smul_smul, mul_inv,
    mul_assoc, mul_left_comm, inv_mul_cancel₀ hfac, mul_one]

/-- **Canonical basis independence**: the Hilbert–Schmidt trace-one expectation is invariant
under replacing `tracelessBasis d` by ANY linear isometry equivalence
`e : SliceCoord d ≃ₗᵢ[ℝ] tracelessSubspace d`. -/
theorem traceOneExp_indep_of_isometry [NeZero d]
    (e : SliceCoord d ≃ₗᵢ[ℝ] tracelessSubspace d) (G : Matrix (Fin d) (Fin d) ℂ → ℂ) :
    let m : SliceCoord d → UB.HE d := fun z => centerTraceOne d + (e z : UB.HE d)
    let w : SliceCoord d → ℝ :=
      ({ z | (UB.hermCoord d (m z)).PosSemidef }).indicator (fun z => UB.detR (m z) ^ UB.rexp d)
    (∫ z : SliceCoord d, w z)⁻¹ • ∫ z : SliceCoord d, w z • G (UB.hermCoord d (m z)) =
      traceOneExp d G := by
  let R : SliceCoord d ≃ₗᵢ[ℝ] SliceCoord d := e.trans (tracelessBasis d).repr
  have hm : ∀ z : SliceCoord d, centerTraceOne d + (e z : UB.HE d) = sliceCoordMap d (R z) := by
    intro z
    change centerTraceOne d + (e z : UB.HE d) =
      centerTraceOne d +
        (((tracelessBasis d).repr.symm ((tracelessBasis d).repr (e z)) : tracelessSubspace d) :
          UB.HE d)
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hmp : MeasurePreserving R volume volume := R.measurePreserving
  have hme : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  dsimp only
  have hw_pt : ∀ z : SliceCoord d,
      ({ z | (UB.hermCoord d (centerTraceOne d + (e z : UB.HE d))).PosSemidef }).indicator
        (fun z => UB.detR (centerTraceOne d + (e z : UB.HE d)) ^ UB.rexp d) z =
      traceOneWeight d (R z) := by
    intro z
    by_cases hz : R z ∈ traceOnePSD d
    · have hz' : z ∈ { z | (UB.hermCoord d (centerTraceOne d + (e z : UB.HE d))).PosSemidef } := by
        show (UB.hermCoord d (centerTraceOne d + (e z : UB.HE d))).PosSemidef
        rw [hm z]
        exact hz
      rw [Set.indicator_of_mem hz', traceOneWeight, Set.indicator_of_mem hz, hm z]
    · have hz' : z ∉ { z | (UB.hermCoord d (centerTraceOne d + (e z : UB.HE d))).PosSemidef } := by
        intro hmem
        apply hz
        show (UB.hermCoord d (sliceCoordMap d (R z))).PosSemidef
        rw [← hm z]
        exact hmem
      rw [Set.indicator_of_notMem hz', traceOneWeight, Set.indicator_of_notMem hz]
  have hZ : ∫ z : SliceCoord d,
      ({ z | (UB.hermCoord d (centerTraceOne d + (e z : UB.HE d))).PosSemidef }).indicator
        (fun z => UB.detR (centerTraceOne d + (e z : UB.HE d)) ^ UB.rexp d) z = Zslice d := by
    simp_rw [hw_pt]
    exact hmp.integral_comp hme (traceOneWeight d)
  have hnum : ∫ z : SliceCoord d,
      ({ z | (UB.hermCoord d (centerTraceOne d + (e z : UB.HE d))).PosSemidef }).indicator
        (fun z => UB.detR (centerTraceOne d + (e z : UB.HE d)) ^ UB.rexp d) z •
        G (UB.hermCoord d (centerTraceOne d + (e z : UB.HE d))) =
      ∫ z : SliceCoord d, traceOneWeight d z • G (sliceMat d z) := by
    have hfun : ∀ z : SliceCoord d,
        ({ z | (UB.hermCoord d (centerTraceOne d + (e z : UB.HE d))).PosSemidef }).indicator
          (fun z => UB.detR (centerTraceOne d + (e z : UB.HE d)) ^ UB.rexp d) z •
          G (UB.hermCoord d (centerTraceOne d + (e z : UB.HE d))) =
        traceOneWeight d (R z) • G (sliceMat d (R z)) := fun z => by
      rw [hw_pt z, hm z]
      rfl
    simp_rw [hfun]
    exact hmp.integral_comp hme (fun z => traceOneWeight d z • G (sliceMat d z))
  rw [hZ, hnum, traceOneExp]

/-- **v2 Lemma 11 (exact `N`-fold tensor moments equality)**: the middle state
`UB.sigmaW d N = E_cone[τ^{⊗N}]` defined in `UBWishart` from the positive-cone weight
`det(X)^{4d} e^{-Tr X}` equals the exact `N`-fold tensor moment `traceOneSigma d N` of the
paper's trace-one distribution proportional to `det(τ)^{4d}` on `{τ ⪰ 0, Tr τ = 1}`. -/
theorem wishart_traceOne_moments_eq (d N : ℕ) [NeZero d] :
    UB.sigmaW d N = traceOneSigma d N := by
  ext x y
  rw [UB.sigmaW_apply_tpow, traceOneSigma, Matrix.of_apply]
  exact wexp_comp_tau_eq_traceOneExp (G := fun M => UB.tpow N M x y)
    (UB.integrable_weight_mul_tpow x y)

/-- **v2 Lemma 11 (exact Gamma ratio for unnormalized cone moments `X^{⊗N}` vs `τ^{⊗N}`)**:
under the cone law `det(X)^{4d} e^{-Tr X}`, the `N`-fold tensor moment of `X = t • τ` equals
`Γ(5d² + N) / Γ(5d²)` times the trace-one tensor moment `E_slice[τ^{⊗N}]`. -/
theorem wishart_unnormalized_moments_gamma_ratio (d N : ℕ) [NeZero d] :
    UB.wexpM (fun x : UB.HE d => UB.tpow N (UB.hermCoord d x)) =
      ((Real.Gamma (5 * (d : ℝ) ^ 2 + (N : ℝ)) / Real.Gamma (5 * (d : ℝ) ^ 2) : ℝ) : ℂ) •
        traceOneSigma d N := by
  ext a b
  rw [UB.wexpM_apply, Matrix.smul_apply, smul_eq_mul, traceOneSigma, Matrix.of_apply]
  have hcongr : UB.wexp (fun x : UB.HE d => UB.tpow N (UB.hermCoord d x) a b) =
      UB.wexp (fun x : UB.HE d => (UB.trR x ^ N : ℝ) • UB.tpow N (UB.tau x) a b) := by
    refine UB.wexp_congr fun x hx => ?_
    rw [← UB.trR_smul_tau hx]
    simp only [UB.tpow_apply, Matrix.smul_apply, Complex.real_smul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_pow]
  rw [hcongr]
  have hint : Integrable (fun x : UB.HE d =>
      (UB.weight x * UB.trR x ^ N) • UB.tpow N (UB.tau x) a b) := by
    have h1 : Integrable (fun x : UB.HE d =>
        UB.weight x • ((UB.trR x ^ N : ℝ) • UB.tpow N (UB.tau x) a b)) := by
      refine UB.integrable_weight_mul (C := (d : ℝ) ^ N) (p := N) (K := 0) ?_ (Nat.zero_le _) ?_
      · intro x hx
        have htr0 : 0 ≤ UB.trR x := (norm_nonneg x).trans (UB.norm_le_trR hx)
        have htr : UB.trR x ≤ (d : ℝ) * (1 + ‖x‖) :=
          ((le_abs_self _).trans (UB.abs_trR_le x)).trans
            (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg x]) (Nat.cast_nonneg d))
        rw [pow_zero, div_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg htr0 N)]
        calc UB.trR x ^ N * ‖UB.tpow N (UB.tau x) a b‖
            ≤ UB.trR x ^ N * 1 :=
              mul_le_mul_of_nonneg_left (UB.norm_tpow_tau_apply_le hx a b) (pow_nonneg htr0 N)
          _ = UB.trR x ^ N := mul_one _
          _ ≤ ((d : ℝ) * (1 + ‖x‖)) ^ N := pow_le_pow_left₀ htr0 htr N
          _ = (d : ℝ) ^ N * (1 + ‖x‖) ^ N := mul_pow _ _ _
      · refine ContinuousOn.aestronglyMeasurable ?_ (UB.measurableSet_posCone d)
        refine (UB.continuous_trR.pow N).continuousOn.smul ?_
        show ContinuousOn (fun z : UB.HE d => ∏ s, UB.tau z (a s) (b s)) (UB.posCone d)
        exact continuousOn_finsetProd Finset.univ fun s _ =>
          (continuous_id.matrix_elem (a s) (b s)).comp_continuousOn (UB.continuousOn_tau d)
    refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [smul_smul]
  have hrad := radial_factorization_integral (d := d) (V := ℂ) N
    (G := fun M => UB.tpow N M a b) hint
  have hGamma0 : Real.Gamma (5 * (d : ℝ) ^ 2) ≠ 0 := by
    refine (Real.Gamma_pos_of_pos ?_).ne'
    have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
    positivity
  have hsqrt : Real.sqrt (d : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d)))).ne'
  rw [UB.wexp_def]
  have heq_int : (∫ x : UB.HE d, UB.weight x • (UB.trR x ^ N : ℝ) • UB.tpow N (UB.tau x) a b) =
      ∫ x : UB.HE d, (UB.weight x * UB.trR x ^ N) • UB.tpow N (UB.tau x) a b :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => smul_smul _ _ _)
  rw [heq_int, hrad, Zc_eq_gamma_div_sqrt_mul_Zslice d, traceOneExp, smul_smul,
    ← Complex.real_smul, smul_smul]
  congr 1
  field_simp [hGamma0, hsqrt]

/-- The middle `PortData` constructed directly from the paper's trace-one distribution
`traceOneSigma d (N' + 1)` and `traceOneSigma d N'`. -/
def traceOneMiddleData (d N' : ℕ) [NeZero d] : UB.PortData d N' where
  rt := cfc Real.sqrt (traceOneSigma d (N' + 1))
  irt := cfc TC.invSqrtFn (traceOneSigma d (N' + 1))
  rt' := cfc Real.sqrt (traceOneSigma d N')
  rt_herm := TC.cfc_isHermitian _ _
  irt_herm := TC.cfc_isHermitian _ _
  rt'_herm := TC.cfc_isHermitian _ _
  irt_rt := by
    rw [← wishart_traceOne_moments_eq]
    exact TC.cfc_invSqrtFn_mul_sqrt_of_posDef (UB.sigmaW_posDef d (N' + 1))
  rt_irt := by
    rw [← wishart_traceOne_moments_eq]
    exact TC.cfc_sqrt_mul_invSqrtFn_of_posDef (UB.sigmaW_posDef d (N' + 1))
  tr := by
    rw [← wishart_traceOne_moments_eq,
      TC.cfc_sqrt_mul_self (UB.sigmaW_posDef d (N' + 1)).posSemidef]
    exact UB.trace_sigmaW d (N' + 1)
  tr' := by
    rw [← wishart_traceOne_moments_eq,
      TC.cfc_sqrt_mul_self (UB.sigmaW_posDef d N').posSemidef]
    exact UB.trace_sigmaW d N'

/-- `traceOneMiddleData` equals `UB.middleData` identically. -/
theorem traceOneMiddleData_eq_middleData (d N' : ℕ) [NeZero d] :
    traceOneMiddleData d N' = UB.middleData d N' := by
  have h1 := (wishart_traceOne_moments_eq d (N' + 1)).symm
  have h2 := (wishart_traceOne_moments_eq d N').symm
  unfold traceOneMiddleData UB.middleData
  simp only [h1, h2]

/-- **v2 Lemma 11 (full clipped-moment package for the paper's trace-one `det(τ)^{4d}` law)**:
for `P = traceOneMiddleData d N'`, `L = P.gram - 1`, `L₀ = clip(L)`, `D = L₀ - E_B L₀`, and
`I + Z = p(L) p(D)`, all moment and clipped-moment bounds of Lemma 11 hold with explicit
constants in `a_B = d² / (N' + 1)`. -/
theorem wishart_traceOne_clipped_moments (d N' : ℕ) [NeZero d] :
    let P := traceOneMiddleData d N'
    let L := P.gram - 1
    let L₀ := cfc TC.clip L
    let D := L₀ - P.expect L₀ ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)
    let Z := cfc TC.pf L * cfc TC.pf D - 1
    let aB := UB.aB d N'
    P.expect D = 0 ∧
      Commute D L ∧
      ‖D‖ ≤ 1 / 4 ∧
      ‖P.expect (L ^ 2)‖ ≤ 25 / 3 * aB ^ 2 ∧
      ‖P.expect (cfc (fun x : ℝ => |x| ^ 3) L)‖ ≤ 1000 / 3 * aB ^ 3 ∧
      ‖P.expect (D ^ 2)‖ ≤ 25 / 3 * aB ^ 2 ∧
      ‖P.expect (Z ^ 2)‖ ≤ 25 / 3 * aB ^ 2 + 32000 / 9 * aB ^ 3 ∧
      ‖P.expect Z‖ ≤ 16000 / 9 * aB ^ 3 ∧
      ‖P.expect ((P.sqrtGram - cfc TC.pf D) ^ 2)‖ ≤ 32000 / 9 * aB ^ 3 ∧
      ‖1 - P.expect P.sqrtGram‖ ≤ 25 / 6 * aB ^ 2 := by
  dsimp only
  rw [traceOneMiddleData_eq_middleData d N']
  have hL : (UB.middleData d N').gram - 1 = UB.Lop d N' := rfl
  have hL0 : cfc TC.clip (UB.Lop d N') = UB.L0 d N' := rfl
  have hD : UB.L0 d N' - (UB.middleData d N').expect (UB.L0 d N') ⊗ₖ
      (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ) = UB.Dop d N' := by
    rw [UB.expect_L0_eq, Matrix.smul_kronecker, Matrix.one_kronecker_one, UB.Dop_eq_L0_sub]
  have hZ : cfc TC.pf (UB.Lop d N') * cfc TC.pf (UB.Dop d N') - 1 = UB.Zop d N' := by
    rw [← UB.sqrtGram_eq_cfc_pf, ← UB.one_add_Zop, add_sub_cancel_left]
  rw [hL, hL0, hD, hZ]
  exact ⟨UB.expect_Dop, UB.commute_Dop_Lop, UB.norm_Dop_le,
    UB.norm_expect_L_sq_le, UB.norm_expect_L_cube_le,
    UB.norm_expect_Dop_sq_le, UB.norm_expect_Zop_sq_le,
    UB.upper_centered_Z, UB.S1, UB.late_loss_middle⟩

end Lemma11

/-! ===========================================================================
## Part 3: v2 Lemma 18 — One selector channel serving all three roles
(exact `2d₀` case AND general `d ≥ 2d₀` preserving the unused block cleanly)
=========================================================================== -/

section Lemma18

/-! ### General `d ≥ 2 d₀` selector coordinates and sectors -/

/-- Equivalence `Fin d ≃ (Fin 2 × Fin d₀) ⊕ Fin (d - 2 * d₀)` splitting `Fin d` into the
`2d₀`-dimensional selector block and the `(d - 2d₀)`-dimensional unused block. -/
def selGenEquiv (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) :
    Fin d ≃ (Fin 2 × Fin d₀) ⊕ Fin (d - 2 * d₀) :=
  (finCongr (Nat.add_sub_of_le hd).symm).trans
    ((finSumFinEquiv (m := 2 * d₀) (n := d - 2 * d₀)).symm.trans
      (Equiv.sumCongr (finProdFinEquiv (m := 2) (n := d₀)).symm (Equiv.refl _)))

/-- `selGenEquiv` in the summand convention `Fin d ≃ (Fin d₀ ⊕ Fin d₀) ⊕ Fin (d - 2 * d₀)`. -/
def selGenSumEquiv (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) :
    Fin d ≃ (Fin d₀ ⊕ Fin d₀) ⊕ Fin (d - 2 * d₀) :=
  (selGenEquiv d₀ d hd).trans (Equiv.sumCongr (LC.sumEquiv d₀) (Equiv.refl _))

theorem selGenSumEquiv_apply (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) (a : Fin d) :
    selGenSumEquiv d₀ d hd a = Sum.map (LC.sumEquiv d₀) id (selGenEquiv d₀ d hd a) :=
  rfl

/-- Embedding `Fin 2 × Fin d₀ ↪ Fin d` of the selector block into `Fin d`. -/
def selGenEmb (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) : Fin 2 × Fin d₀ ↪ Fin d :=
  ⟨fun p => (selGenEquiv d₀ d hd).symm (Sum.inl p),
    fun _ _ h => Sum.inl_injective ((selGenEquiv d₀ d hd).symm.injective h)⟩

/-- Sector isometry `|x⟩ ↦ |e⁻¹(inl (c, x))⟩` from `Fin d₀` onto sector `c : Fin 2`. -/
def secGenIso (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) (c : Fin 2) : Matrix (Fin d) (Fin d₀) ℂ :=
  Matrix.of fun a x => if selGenEquiv d₀ d hd a = Sum.inl (c, x) then 1 else 0

theorem secGenIso_apply (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) (c : Fin 2) (a : Fin d) (x : Fin d₀) :
    secGenIso d₀ d hd c a x = if selGenEquiv d₀ d hd a = Sum.inl (c, x) then 1 else 0 :=
  rfl

theorem secGenIso_isometry (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) (c : Fin 2) :
    (secGenIso d₀ d hd c)ᴴ * secGenIso d₀ d hd c = 1 := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single ((selGenEquiv d₀ d hd).symm (Sum.inl (c, x)))]
  · simp [Matrix.conjTranspose_apply, secGenIso_apply, Matrix.one_apply]
  · intro a _ ha
    have h : selGenEquiv d₀ d hd a ≠ Sum.inl (c, x) :=
      fun h => ha (by rw [← h, Equiv.symm_apply_apply])
    simp [Matrix.conjTranspose_apply, secGenIso_apply, h]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem secGenIso_orth (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) {c c' : Fin 2} (h : c ≠ c') :
    (secGenIso d₀ d hd c)ᴴ * secGenIso d₀ d hd c' = 0 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.conjTranspose_apply, secGenIso_apply, secGenIso_apply]
  by_cases h1 : selGenEquiv d₀ d hd a = Sum.inl (c, x) <;> simp [h1, h]

/-- The SINGLE block projector onto ALL `d - 2 * d₀` unused levels (no internal dephasing!). -/
def unusedGenProj (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) : CMatrix (Fin d) :=
  Matrix.reindex (selGenSumEquiv d₀ d hd).symm (selGenSumEquiv d₀ d hd).symm
    (Matrix.fromBlocks 0 0 0 (1 : CMatrix (Fin (d - 2 * d₀))))

theorem unusedGenProj_conjTranspose (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) :
    (unusedGenProj d₀ d hd)ᴴ = unusedGenProj d₀ d hd := by
  ext a b
  obtain ⟨s, rfl⟩ := (selGenSumEquiv d₀ d hd).symm.surjective a
  obtain ⟨t, rfl⟩ := (selGenSumEquiv d₀ d hd).symm.surjective b
  rcases s with s | u <;> rcases t with t | v <;>
    simp [unusedGenProj, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

theorem unusedGenProj_mul_self (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) :
    unusedGenProj d₀ d hd * unusedGenProj d₀ d hd = unusedGenProj d₀ d hd := by
  unfold unusedGenProj
  simp only [Matrix.reindex_apply, Equiv.symm_symm]
  rw [Matrix.submatrix_mul_equiv]
  simp [Matrix.fromBlocks_multiply]

private lemma secGenIso_mul_conjTranspose_eq (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) (c : Fin 2) :
    secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ =
      ∑ x : Fin d₀, Matrix.single ((selGenEquiv d₀ d hd).symm (Sum.inl (c, x)))
        ((selGenEquiv d₀ d hd).symm (Sum.inl (c, x))) (1 : ℂ) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : ∀ z : Fin d,
      ((selGenEquiv d₀ d hd).symm (Sum.inl (c, x)) = z) ↔
        (selGenEquiv d₀ d hd z = Sum.inl (c, x)) :=
    fun z => by rw [Equiv.symm_apply_eq, eq_comm]
  simp only [Matrix.conjTranspose_apply, secGenIso_apply, Matrix.single_apply, h]
  by_cases ha : selGenEquiv d₀ d hd a = Sum.inl (c, x) <;>
    by_cases hb : selGenEquiv d₀ d hd b = Sum.inl (c, x) <;>
    simp [ha, hb]

private lemma unusedGenProj_eq_sum_single (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) :
    unusedGenProj d₀ d hd =
      ∑ u : Fin (d - 2 * d₀), Matrix.single ((selGenEquiv d₀ d hd).symm (Sum.inr u))
        ((selGenEquiv d₀ d hd).symm (Sum.inr u)) (1 : ℂ) := by
  ext a b
  obtain ⟨s, rfl⟩ := (selGenEquiv d₀ d hd).symm.surjective a
  obtain ⟨t, rfl⟩ := (selGenEquiv d₀ d hd).symm.surjective b
  rw [Matrix.sum_apply]
  simp only [unusedGenProj, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    selGenSumEquiv_apply, Equiv.apply_symm_apply, Matrix.single_apply, Equiv.apply_eq_iff_eq]
  rcases s with p | u <;> rcases t with q | v
  · simp
  · simp
  · simp
  · simp only [Sum.map_inr, id_eq, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Sum.inr.injEq]
    rw [Finset.sum_eq_single u]
    · by_cases h : u = v <;> simp [h]
    · intro w _ hw
      simp [hw]
    · intro h
      exact absurd (Finset.mem_univ u) h

theorem secGen_resolution (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) :
    ∑ c : Fin 2, secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ + unusedGenProj d₀ d hd = 1 := by
  have h := (selGenEquiv d₀ d hd).symm.sum_comp (fun a => Matrix.single a a (1 : ℂ))
  rw [Matrix.sum_single_one, Fintype.sum_sum_type, Fintype.sum_prod_type] at h
  simp only [secGenIso_mul_conjTranspose_eq, unusedGenProj_eq_sum_single]
  exact h

private lemma secGenIso_conjTranspose_mul_unusedGenProj (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) (c : Fin 2) :
    (secGenIso d₀ d hd c)ᴴ * unusedGenProj d₀ d hd = 0 := by
  ext x b
  obtain ⟨t, rfl⟩ := (selGenEquiv d₀ d hd).symm.surjective b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  obtain ⟨s, rfl⟩ := (selGenEquiv d₀ d hd).symm.surjective a
  simp only [Matrix.conjTranspose_apply, secGenIso_apply, unusedGenProj, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm, selGenSumEquiv_apply, Equiv.apply_symm_apply]
  rcases s with p | u <;> rcases t with q | v <;> simp

private lemma single_unused_mul_secGenIso (d₀ d : ℕ) (hd : 2 * d₀ ≤ d)
    (x₀ : Fin d₀) (u : Fin (d - 2 * d₀)) (c : Fin 2) :
    Matrix.single x₀ ((selGenEquiv d₀ d hd).symm (Sum.inr u)) (1 : ℂ) * secGenIso d₀ d hd c = 0 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.single_apply, secGenIso_apply]
  by_cases h1 : x₀ = x ∧ (selGenEquiv d₀ d hd).symm (Sum.inr u) = a
  · have h2 : selGenEquiv d₀ d hd a ≠ Sum.inl (c, y) := by
      rw [← h1.2, Equiv.apply_symm_apply]
      exact Sum.inr_ne_inl
    simp [h1, h2]
  · simp [h1]

/-! ### The unified general-dimension selector channel `selectorKrausGen` / `selectorChannelGen` -/

/-- **Unified selector Kraus family** on `Fin d` (`2 * d₀ ≤ d`):
- `inl (inl i)` ↦ `|1⟩⟨0| ⊗ A_i ⊕ 0_r`,
- `inl (inr j)` ↦ `|0⟩⟨1| ⊗ B_j ⊕ 0_r`,
- `inr ()`      ↦ `0_{2d₀} ⊕ 1_r` (the single block identity projector on ALL `r = d - 2d₀`
  unused levels, with NO internal dephasing!). -/
def selectorKrausGen (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) {I J : Type}
    (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀)) :
    (I ⊕ J) ⊕ Unit → CMatrix (Fin d) := fun k =>
  Matrix.reindex (selGenSumEquiv d₀ d hd).symm (selGenSumEquiv d₀ d hd).symm
    (LC.padKraus (selectorKraus A B) (fun _ : Unit => (1 : CMatrix (Fin (d - 2 * d₀)))) k)

theorem selectorKrausGen_complete (d₀ d : ℕ) (hd : 2 * d₀ ≤ d)
    {I J : Type} [Fintype I] [Fintype J]
    (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ∑ k, (selectorKrausGen d₀ d hd A B k)ᴴ * selectorKrausGen d₀ d hd A B k = 1 :=
  TC.kraus_complete_reindex (selGenSumEquiv d₀ d hd).symm (selGenSumEquiv d₀ d hd).symm
    (LC.padKraus_complete (selectorKraus A B)
      (fun _ : Unit => (1 : CMatrix (Fin (d - 2 * d₀))))
      (selectorKraus_complete A B hA hB) (by simp))

/-- The ONE concrete selector channel `E(A, B)` on `Fin d` (`2 * d₀ ≤ d`). -/
def selectorChannelGen (d₀ d : ℕ) (hd : 2 * d₀ ≤ d)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    Channel (Fin d) (Fin d) :=
  krausChannel (selectorKrausGen d₀ d hd A B) (selectorKrausGen_complete d₀ d hd A B hA hB)

private lemma selectorKrausGen_inl_inl (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) {I J : Type}
    (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀)) (i : I) :
    selectorKrausGen d₀ d hd A B (Sum.inl (Sum.inl i)) =
      secGenIso d₀ d hd 1 * A i * (secGenIso d₀ d hd 0)ᴴ := by
  ext a b
  obtain ⟨s, rfl⟩ := (selGenEquiv d₀ d hd).symm.surjective a
  obtain ⟨t, rfl⟩ := (selGenEquiv d₀ d hd).symm.surjective b
  simp only [selectorKrausGen, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    selGenSumEquiv_apply, Equiv.apply_symm_apply, LC.padKraus_inl]
  have hrow : ∀ (c : Fin 2) (M : CMatrix (Fin d₀)) (p : Fin 2 × Fin d₀) (y : Fin d₀),
      (secGenIso d₀ d hd c * M) ((selGenEquiv d₀ d hd).symm (Sum.inl p)) y =
        if p.1 = c then M p.2 y else 0 := by
    intro c M ⟨c₁, x₁⟩ y
    rw [Matrix.mul_apply]
    simp only [secGenIso_apply, Equiv.apply_symm_apply, Sum.inl.injEq, Prod.mk.injEq]
    by_cases hc : c₁ = c
    · subst hc; simp
    · simp [hc]
  have hrow_inr : ∀ (c : Fin 2) (M : CMatrix (Fin d₀)) (u : Fin (d - 2 * d₀)) (y : Fin d₀),
      (secGenIso d₀ d hd c * M) ((selGenEquiv d₀ d hd).symm (Sum.inr u)) y = 0 := by
    intro c M u y
    rw [Matrix.mul_apply]
    simp [secGenIso_apply]
  have hcol : ∀ (c' : Fin 2) (N : Matrix (Fin d) (Fin d₀) ℂ) (a' : Fin d) (q : Fin 2 × Fin d₀),
      (N * (secGenIso d₀ d hd c')ᴴ) a' ((selGenEquiv d₀ d hd).symm (Sum.inl q)) =
        if q.1 = c' then N a' q.2 else 0 := by
    intro c' N a' ⟨c₂, y₂⟩
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, secGenIso_apply, Equiv.apply_symm_apply, Sum.inl.injEq,
      Prod.mk.injEq]
    by_cases hc : c₂ = c'
    · subst hc; simp
    · simp [hc]
  have hcol_inr : ∀ (c' : Fin 2) (N : Matrix (Fin d) (Fin d₀) ℂ) (a' : Fin d)
      (v : Fin (d - 2 * d₀)),
      (N * (secGenIso d₀ d hd c')ᴴ) a' ((selGenEquiv d₀ d hd).symm (Sum.inr v)) = 0 := by
    intro c' N a' v
    rw [Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply, secGenIso_apply]
  rcases t with ⟨c₂, y⟩ | v
  · rw [hcol]
    rcases s with ⟨c₁, x⟩ | u
    · rw [hrow]
      fin_cases c₁ <;> fin_cases c₂ <;> simp [selectorKraus]
    · rw [hrow_inr]; simp
  · rw [hcol_inr]
    rcases s with p | u <;> simp

private lemma selectorKrausGen_inl_inr (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) {I J : Type}
    (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀)) (j : J) :
    selectorKrausGen d₀ d hd A B (Sum.inl (Sum.inr j)) =
      secGenIso d₀ d hd 0 * B j * (secGenIso d₀ d hd 1)ᴴ := by
  ext a b
  obtain ⟨s, rfl⟩ := (selGenEquiv d₀ d hd).symm.surjective a
  obtain ⟨t, rfl⟩ := (selGenEquiv d₀ d hd).symm.surjective b
  simp only [selectorKrausGen, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    selGenSumEquiv_apply, Equiv.apply_symm_apply, LC.padKraus_inl]
  have hrow : ∀ (c : Fin 2) (M : CMatrix (Fin d₀)) (p : Fin 2 × Fin d₀) (y : Fin d₀),
      (secGenIso d₀ d hd c * M) ((selGenEquiv d₀ d hd).symm (Sum.inl p)) y =
        if p.1 = c then M p.2 y else 0 := by
    intro c M ⟨c₁, x₁⟩ y
    rw [Matrix.mul_apply]
    simp only [secGenIso_apply, Equiv.apply_symm_apply, Sum.inl.injEq, Prod.mk.injEq]
    by_cases hc : c₁ = c
    · subst hc; simp
    · simp [hc]
  have hrow_inr : ∀ (c : Fin 2) (M : CMatrix (Fin d₀)) (u : Fin (d - 2 * d₀)) (y : Fin d₀),
      (secGenIso d₀ d hd c * M) ((selGenEquiv d₀ d hd).symm (Sum.inr u)) y = 0 := by
    intro c M u y
    rw [Matrix.mul_apply]
    simp [secGenIso_apply]
  have hcol : ∀ (c' : Fin 2) (N : Matrix (Fin d) (Fin d₀) ℂ) (a' : Fin d) (q : Fin 2 × Fin d₀),
      (N * (secGenIso d₀ d hd c')ᴴ) a' ((selGenEquiv d₀ d hd).symm (Sum.inl q)) =
        if q.1 = c' then N a' q.2 else 0 := by
    intro c' N a' ⟨c₂, y₂⟩
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, secGenIso_apply, Equiv.apply_symm_apply, Sum.inl.injEq,
      Prod.mk.injEq]
    by_cases hc : c₂ = c'
    · subst hc; simp
    · simp [hc]
  have hcol_inr : ∀ (c' : Fin 2) (N : Matrix (Fin d) (Fin d₀) ℂ) (a' : Fin d)
      (v : Fin (d - 2 * d₀)),
      (N * (secGenIso d₀ d hd c')ᴴ) a' ((selGenEquiv d₀ d hd).symm (Sum.inr v)) = 0 := by
    intro c' N a' v
    rw [Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply, secGenIso_apply]
  rcases t with ⟨c₂, y⟩ | v
  · rw [hcol]
    rcases s with ⟨c₁, x⟩ | u
    · rw [hrow]
      fin_cases c₁ <;> fin_cases c₂ <;> simp [selectorKraus]
    · rw [hrow_inr]; simp
  · rw [hcol_inr]
    rcases s with p | u <;> simp

private lemma selectorKrausGen_inr (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) {I J : Type}
    (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀)) :
    selectorKrausGen d₀ d hd A B (Sum.inr ()) = unusedGenProj d₀ d hd :=
  rfl

/-- Explicit block action of `selectorKrausGen` in `(Fin d₀ ⊕ Fin d₀) ⊕ Fin (d - 2d₀)`
coordinates: selector block maps `(P, Q, R, S) ↦ (B(S), 0, 0, A(P))`, cross-terms between
the selector block and the unused block vanish, and the entire unused block `X_un` is
preserved identically (`X_un ↦ X_un`) without internal dephasing. -/
theorem selectorKrausGen_map_blocks (d₀ d : ℕ) (hd : 2 * d₀ ≤ d)
    {I J : Type} [Fintype I] [Fintype J]
    (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀))
    (P Q R S : CMatrix (Fin d₀))
    (X₁₂ : Matrix (Fin d₀ ⊕ Fin d₀) (Fin (d - 2 * d₀)) ℂ)
    (X₂₁ : Matrix (Fin (d - 2 * d₀)) (Fin d₀ ⊕ Fin d₀) ℂ)
    (X_un : CMatrix (Fin (d - 2 * d₀))) :
    Matrix.reindex (selGenSumEquiv d₀ d hd) (selGenSumEquiv d₀ d hd)
        (MatrixMap.ofKraus (selectorKrausGen d₀ d hd A B)
          (Matrix.reindex (selGenSumEquiv d₀ d hd).symm (selGenSumEquiv d₀ d hd).symm
            (Matrix.fromBlocks (Matrix.fromBlocks P Q R S) X₁₂ X₂₁ X_un))) =
      Matrix.fromBlocks
        (Matrix.fromBlocks (MatrixMap.ofKraus B S) 0 0 (MatrixMap.ofKraus A P)) 0 0 X_un := by
  unfold selectorKrausGen
  rw [TC.ofKraus_reindex, ← Matrix.reindex_symm, Equiv.apply_symm_apply]
  rw [TC.ofKraus_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_unique]
  simp only [LC.padKraus_inl, LC.padKraus_inr, selectorKraus,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_one,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
  ext ((a | a) | u) ((b | b) | v) <;>
    simp [TC.ofKraus_apply, Matrix.sum_apply]

/-- Representative independence: `selectorChannelGen` depends only on the linear maps of `A`
and `B`, not on the chosen Kraus families. -/
theorem selectorChannelGen_congr (d₀ d : ℕ) (hd : 2 * d₀ ≤ d)
    {I J I' J' : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype I'] [Fintype J'] [DecidableEq I'] [DecidableEq J']
    (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀))
    (A' : I' → CMatrix (Fin d₀)) (B' : J' → CMatrix (Fin d₀))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1)
    (hA' : ∑ i, (A' i)ᴴ * A' i = 1) (hB' : ∑ j, (B' j)ᴴ * B' j = 1)
    (heqA : MatrixMap.ofKraus A = MatrixMap.ofKraus A')
    (heqB : MatrixMap.ofKraus B = MatrixMap.ofKraus B') :
    selectorChannelGen d₀ d hd A B hA hB = selectorChannelGen d₀ d hd A' B' hA' hB' := by
  refine TC.channel_ext (LinearMap.ext fun X => ?_)
  let Y := Matrix.reindex (selGenSumEquiv d₀ d hd) (selGenSumEquiv d₀ d hd) X
  have hX : X = Matrix.reindex (selGenSumEquiv d₀ d hd).symm (selGenSumEquiv d₀ d hd).symm Y := by
    simp [Y]
  obtain ⟨Y₁₁, Y₁₂, Y₂₁, Y₂₂, hY⟩ :
      ∃ Y₁₁ Y₁₂ Y₂₁ Y₂₂, Y = Matrix.fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂ :=
    ⟨_, _, _, _, (Matrix.fromBlocks_toBlocks Y).symm⟩
  obtain ⟨P, Q, R, S, hY₁₁⟩ :
      ∃ P Q R S, Y₁₁ = Matrix.fromBlocks P Q R S :=
    ⟨_, _, _, _, (Matrix.fromBlocks_toBlocks Y₁₁).symm⟩
  rw [hX, hY, hY₁₁]
  apply (Matrix.reindex (selGenSumEquiv d₀ d hd) (selGenSumEquiv d₀ d hd)).injective
  change Matrix.reindex (selGenSumEquiv d₀ d hd) (selGenSumEquiv d₀ d hd)
      (MatrixMap.ofKraus (selectorKrausGen d₀ d hd A B) _) =
    Matrix.reindex (selGenSumEquiv d₀ d hd) (selGenSumEquiv d₀ d hd)
      (MatrixMap.ofKraus (selectorKrausGen d₀ d hd A' B') _)
  rw [selectorKrausGen_map_blocks, selectorKrausGen_map_blocks, heqA, heqB]

/-! ### Role (a) for general `d ≥ 2d₀`: one-query implementation without unused-block dephasing -/

section GenGadget

variable (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) [NeZero d₀] (M : Type) [Fintype M] [DecidableEq M]

/-- Projective 3-outcome sector instrument on `Fin d × M`:
- `inl c` (`c : Fin 2`): project onto sector `c` (`P_c ⊗ 1_M`),
- `inr ()`: project onto the ENTIRE unused block (`P_unused ⊗ 1_M`, no internal dephasing). -/
def secGenProjOp : Fin 2 ⊕ Unit → CMatrix (Fin d × M)
  | Sum.inl c => (secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M)
  | Sum.inr () => unusedGenProj d₀ d hd ⊗ₖ (1 : CMatrix M)

omit [NeZero d₀] in
private lemma secGenProjOp_complete :
    ∑ σ, (secGenProjOp d₀ d hd M σ)ᴴ * secGenProjOp d₀ d hd M σ = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_unique]
  have h1 : ∀ c : Fin 2,
      (secGenProjOp d₀ d hd M (Sum.inl c))ᴴ * secGenProjOp d₀ d hd M (Sum.inl c) =
        (secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M) := by
    intro c
    simp only [secGenProjOp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
    congr 1
    calc secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ *
          (secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ)
        = secGenIso d₀ d hd c * ((secGenIso d₀ d hd c)ᴴ * secGenIso d₀ d hd c) *
          (secGenIso d₀ d hd c)ᴴ := by simp only [Matrix.mul_assoc]
      _ = secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ := by
          rw [secGenIso_isometry, Matrix.mul_one]
  have h2 : (secGenProjOp d₀ d hd M (Sum.inr ()))ᴴ * secGenProjOp d₀ d hd M (Sum.inr ()) =
      unusedGenProj d₀ d hd ⊗ₖ (1 : CMatrix M) := by
    simp only [secGenProjOp, Matrix.conjTranspose_kronecker, unusedGenProj_conjTranspose,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, unusedGenProj_mul_self, Matrix.mul_one]
  simp_rw [h1, h2]
  rw [← LC.LCGadgetAux.sum_kron_one, ← Matrix.add_kronecker, secGen_resolution,
    Matrix.one_kronecker_one]

/-- The 3-outcome projective sector instrument `Fin d × M → Fin d × M`. -/
def secGenProjInstr :
    ICO.InstrumentCompression.Instrument (Fin d × M) (Fin d × M) (Fin 2 ⊕ Unit) where
  op := secGenProjOp d₀ d hd M
  complete := secGenProjOp_complete d₀ d hd M

/-- Kraus operators reading either sector `c : Fin 2` into `Fin d₀ × M` (and parking unused
levels at `|0⟩`, which are annihilated whenever precomposed with `P_c ⊗ 1_M`). -/
def readSecGenKraus : Fin 2 ⊕ Fin (d - 2 * d₀) → Matrix (Fin d₀ × M) (Fin d × M) ℂ
  | Sum.inl c => (secGenIso d₀ d hd c)ᴴ ⊗ₖ (1 : CMatrix M)
  | Sum.inr u =>
      Matrix.single (0 : Fin d₀) ((selGenEquiv d₀ d hd).symm (Sum.inr u)) (1 : ℂ) ⊗ₖ
        (1 : CMatrix M)

private lemma readSecGenKraus_complete :
    ∑ σ, (readSecGenKraus d₀ d hd M σ)ᴴ * readSecGenKraus d₀ d hd M σ = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [readSecGenKraus, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_single, star_one, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.single_mul_single_same, mul_one]
  rw [← LC.LCGadgetAux.sum_kron_one, ← LC.LCGadgetAux.sum_kron_one, ← Matrix.add_kronecker,
    ← unusedGenProj_eq_sum_single, secGen_resolution, Matrix.one_kronecker_one]

/-- Channel extracting sector data from `Fin d × M` to `Fin d₀ × M`. -/
def readSecGenCh : Channel (Fin d × M) (Fin d₀ × M) :=
  krausChannel (readSecGenKraus d₀ d hd M) (readSecGenKraus_complete d₀ d hd M)

private lemma readSecGenCh_on_sector (c : Fin 2) (ρ : CMatrix (Fin d × M)) :
    (readSecGenCh d₀ d hd M).map
        (((secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M)) * ρ *
          ((secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M))ᴴ) =
      ((secGenIso d₀ d hd c)ᴴ ⊗ₖ (1 : CMatrix M)) * ρ *
        ((secGenIso d₀ d hd c)ᴴ ⊗ₖ (1 : CMatrix M))ᴴ := by
  rw [readSecGenCh, TC.krausChannel_map, TC.ofKraus_apply, Fintype.sum_sum_type]
  have h1 : ∀ c' : Fin 2,
      readSecGenKraus d₀ d hd M (Sum.inl c') *
        ((secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M)) =
      if c' = c then (secGenIso d₀ d hd c)ᴴ ⊗ₖ (1 : CMatrix M) else 0 := by
    intro c'
    rw [readSecGenKraus, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc]
    split_ifs with h
    · subst h
      rw [secGenIso_isometry, Matrix.one_mul]
    · rw [secGenIso_orth d₀ d hd h, Matrix.zero_mul, Matrix.zero_kronecker]
  have h2 : ∀ u : Fin (d - 2 * d₀),
      readSecGenKraus d₀ d hd M (Sum.inr u) *
        ((secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M)) = 0 := by
    intro u
    rw [readSecGenKraus, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc,
      single_unused_mul_secGenIso, Matrix.zero_mul, Matrix.zero_kronecker]
  have hsum1 : ∑ c' : Fin 2,
      readSecGenKraus d₀ d hd M (Sum.inl c') *
        (((secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M)) * ρ *
          ((secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M))ᴴ) *
        (readSecGenKraus d₀ d hd M (Sum.inl c'))ᴴ =
      ((secGenIso d₀ d hd c)ᴴ ⊗ₖ (1 : CMatrix M)) * ρ *
        ((secGenIso d₀ d hd c)ᴴ ⊗ₖ (1 : CMatrix M))ᴴ := by
    have hterm : ∀ c' : Fin 2,
        readSecGenKraus d₀ d hd M (Sum.inl c') *
          (((secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M)) * ρ *
            ((secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M))ᴴ) *
          (readSecGenKraus d₀ d hd M (Sum.inl c'))ᴴ =
        if c' = c then
          ((secGenIso d₀ d hd c)ᴴ ⊗ₖ (1 : CMatrix M)) * ρ *
            ((secGenIso d₀ d hd c)ᴴ ⊗ₖ (1 : CMatrix M))ᴴ
        else 0 := by
      intro c'
      have e : readSecGenKraus d₀ d hd M (Sum.inl c') *
          (((secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M)) * ρ *
            ((secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M))ᴴ) *
          (readSecGenKraus d₀ d hd M (Sum.inl c'))ᴴ =
          (readSecGenKraus d₀ d hd M (Sum.inl c') *
            ((secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M))) * ρ *
          (readSecGenKraus d₀ d hd M (Sum.inl c') *
            ((secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M)))ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [e, h1 c']
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun c' _ => hterm c', Finset.sum_ite_eq', if_pos (Finset.mem_univ c)]
  have hsum2 : ∑ u : Fin (d - 2 * d₀),
      readSecGenKraus d₀ d hd M (Sum.inr u) *
        (((secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M)) * ρ *
          ((secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M))ᴴ) *
        (readSecGenKraus d₀ d hd M (Sum.inr u))ᴴ = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    have e : readSecGenKraus d₀ d hd M (Sum.inr u) *
        (((secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M)) * ρ *
          ((secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M))ᴴ) *
        (readSecGenKraus d₀ d hd M (Sum.inr u))ᴴ =
        (readSecGenKraus d₀ d hd M (Sum.inr u) *
          ((secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M))) * ρ *
        (readSecGenKraus d₀ d hd M (Sum.inr u) *
          ((secGenIso d₀ d hd c * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M)))ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [e, h2 u]
    simp
  rw [hsum1, hsum2, add_zero]

/-- Isometry channel writing reduced data into sector `1 - c` (the selector flip). -/
def writeSecGenCh (c : Fin 2) : Channel (Fin d₀ × M) (Fin d × M) :=
  TC.isoChannel (secGenIso d₀ d hd (1 - c) ⊗ₖ (1 : CMatrix M))
    (TC.iso_kron_one (secGenIso_isometry d₀ d hd (1 - c)))

/-- Branches of the general one-query selector gadget:
- sector `0`: read sector `0`, query `A`, write to sector `1`,
- sector `1`: read sector `1`, query `B`, write to sector `0`,
- unused block: identity channel (0 queries, no internal dephasing!). -/
def selectorGadgetGenBranch :
    Fin 2 ⊕ Unit → QTree (Fin d₀ × M) (Fin d × M) 1 (Fin d × M)
  | Sum.inl c =>
      ICO.C6ChoiceCompiler.prepend (readSecGenCh d₀ d hd M)
        (.query (decide (c = 1)) (.stop (writeSecGenCh d₀ d hd M c)))
  | Sum.inr () => .stop (Channel.idChannel (Fin d × M))

/-- **One-query selector gadget** on `Fin d × M` (`2 * d₀ ≤ d`): uses budget `1` (at most one
call to `A` or `B`, zero calls on the unused block) and keeps the exact same memory `M`. -/
def selectorGadgetGen : QTree (Fin d₀ × M) (Fin d × M) 1 (Fin d × M) :=
  .node (secGenProjInstr d₀ d hd M) (selectorGadgetGenBranch d₀ d hd M)

/-- **v2 Lemma 18, role (a) (general `d ≥ 2d₀`)**: one query to `selectorChannelGen` is
implemented exactly by the fixed budget-1 gadget `selectorGadgetGen` making at most one query
to `A` or `B` (and zero queries on the unused block). -/
theorem selector_one_query_gen {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (selectorGadgetGen d₀ d hd M).channel
        (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
        (ICO.AllChannelDilation.oracleChannel (M := M) B hB) =
      ICO.AllChannelDilation.oracleChannel (M := M)
        (selectorKrausGen d₀ d hd A B) (selectorKrausGen_complete d₀ d hd A B hA hB) ∧
      TC.boxCalls false (selectorGadgetGen d₀ d hd M) ≤ 1 ∧
      TC.boxCalls true (selectorGadgetGen d₀ d hd M) ≤ 1 := by
  refine ⟨?_, TC.boxCalls_le_budget false _, TC.boxCalls_le_budget true _⟩
  refine TC.channel_ext (LinearMap.ext fun ρ => ?_)
  rw [selectorGadgetGen, TC.tree_node_channel]
  change ICO.InstrumentCompression.adaptiveMap (secGenProjInstr d₀ d hd M) _ ρ = _
  rw [ICO.InstrumentCompression.adaptiveMap_apply, Fintype.sum_sum_type]
  simp only [Fintype.sum_unique]
  rw [Fin.sum_univ_two]
  simp only [secGenProjInstr, selectorGadgetGenBranch, TC.tree_prepend_channel,
    TC.tree_query_channel, TC.tree_stop_channel, TC.channel_comp_map, LinearMap.comp_apply,
    TC.idChannel_map_apply, decide_eq_true_eq]
  rw [if_neg (show ¬ ((0 : Fin 2) = 1) by decide), ite_true]
  have h10 : (1 : Fin 2) - 0 = 1 := by decide
  have h11 : (1 : Fin 2) - 1 = 0 := by decide
  have hsec : ∀ (c : Fin 2) {K : Type} [Fintype K] [DecidableEq K]
      (X : K → CMatrix (Fin d₀)) (hX : ∑ k, (X k)ᴴ * X k = 1),
      (writeSecGenCh d₀ d hd M c).map
        ((ICO.AllChannelDilation.oracleChannel (M := M) X hX).map
          ((readSecGenCh d₀ d hd M).map
            (secGenProjOp d₀ d hd M (Sum.inl c) * ρ * (secGenProjOp d₀ d hd M (Sum.inl c))ᴴ))) =
      ∑ k, ((secGenIso d₀ d hd (1 - c) * X k * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M)) * ρ *
        ((secGenIso d₀ d hd (1 - c) * X k * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M))ᴴ := by
    intro c K _ _ X hX
    rw [secGenProjOp, readSecGenCh_on_sector, writeSecGenCh, TC.isoChannel_apply,
      TC.oracleChannel_map, TC.ofKraus_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmul : (secGenIso d₀ d hd (1 - c) ⊗ₖ (1 : CMatrix M)) * (X k ⊗ₖ (1 : CMatrix M)) *
        ((secGenIso d₀ d hd c)ᴴ ⊗ₖ (1 : CMatrix M)) =
        (secGenIso d₀ d hd (1 - c) * X k * (secGenIso d₀ d hd c)ᴴ) ⊗ₖ (1 : CMatrix M) := by
      simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [← hmul]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hsec 0 A hA, hsec 1 B hB, TC.oracleChannel_map, TC.ofKraus_apply,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_unique]
  have hunit : (default : Unit) = () := rfl
  simp only [hunit, selectorKrausGen_inl_inl, selectorKrausGen_inl_inr, selectorKrausGen_inr,
    secGenProjOp, h10, h11]

end GenGadget

/-! ### Role (b) for general `d ≥ 2d₀`: mixed-unitary preservation (random sign on unused block) -/

private lemma reindex_sum {α β γ : Type*} (e : α ≃ β) (s : Finset γ) (f : γ → CMatrix α) :
    Matrix.reindex e e (∑ k ∈ s, f k) = ∑ k ∈ s, Matrix.reindex e e (f k) := by
  ext i j
  simp [Matrix.sum_apply]

private lemma reindex_smul {α β : Type*} (e : α ≃ β) (c : ℂ) (M : CMatrix α) :
    Matrix.reindex e e (c • M) = c • Matrix.reindex e e M := by
  ext i j
  simp

private lemma fin2_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> simp

/-- Unitary on `Fin d` combining `TD.selectorUnitary U V s` on the selector block with a
random sign `±1` on the unused block (killing cross-terms without internal dephasing). -/
def selectorGenUnitary (d₀ d : ℕ) (hd : 2 * d₀ ≤ d)
    (U V : Matrix.unitaryGroup (Fin d₀) ℂ) (s t : Bool) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨Matrix.reindex (selGenSumEquiv d₀ d hd).symm (selGenSumEquiv d₀ d hd).symm
      (Matrix.fromBlocks (TD.selectorUnitary U V s : CMatrix (Fin d₀ ⊕ Fin d₀)) 0 0
        (if t then -(1 : CMatrix (Fin (d - 2 * d₀))) else 1)),
    by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.conjTranspose_submatrix]
      rw [Matrix.submatrix_mul_equiv]
      have hS : (TD.selectorUnitary U V s : CMatrix (Fin d₀ ⊕ Fin d₀)) *
          (TD.selectorUnitary U V s : CMatrix (Fin d₀ ⊕ Fin d₀))ᴴ = 1 := by
        rw [← Matrix.star_eq_conjTranspose]
        exact Unitary.mul_star_self_of_mem (TD.selectorUnitary U V s).2
      have hblk : Matrix.fromBlocks (TD.selectorUnitary U V s : CMatrix (Fin d₀ ⊕ Fin d₀)) 0 0
            (if t then -(1 : CMatrix (Fin (d - 2 * d₀))) else 1) *
          (Matrix.fromBlocks (TD.selectorUnitary U V s : CMatrix (Fin d₀ ⊕ Fin d₀)) 0 0
            (if t then -(1 : CMatrix (Fin (d - 2 * d₀))) else 1))ᴴ = 1 := by
        rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
        cases t <;> simp [hS]
      rw [hblk]
      ext a b
      simp [Matrix.one_apply]⟩

/-- Explicit unitary-mixture realization of `selectorKrausGen` when `A` and `B` are mixtures of
unitaries: uses `TD.selectorUnitary` on the selector block and a fair random sign `±1` on the
unused block (`force.tex` §B.4). -/
theorem selector_isUnitaryMixture_gen (d₀ d : ℕ) (hd : 2 * d₀ ≤ d)
    {I J κA κB : Type} [Fintype I] [Fintype J] [Fintype κA] [Fintype κB]
    (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀))
    {wA : κA → ℝ} {UA : κA → Matrix.unitaryGroup (Fin d₀) ℂ}
    {wB : κB → ℝ} {UB : κB → Matrix.unitaryGroup (Fin d₀) ℂ}
    (hA : TD.IsUnitaryMixture wA UA (MatrixMap.ofKraus A))
    (hB : TD.IsUnitaryMixture wB UB (MatrixMap.ofKraus B)) :
    TD.IsUnitaryMixture
      (fun k : κA × κB × Bool × Bool => wA k.1 * wB k.2.1 / 4)
      (fun k : κA × κB × Bool × Bool => selectorGenUnitary d₀ d hd (UA k.1) (UB k.2.1) k.2.2.1 k.2.2.2)
      (MatrixMap.ofKraus (selectorKrausGen d₀ d hd A B)) := by
  refine ⟨fun k => div_nonneg (mul_nonneg (hA.1 k.1) (hB.1 k.2.1)) (by norm_num), ?_, ?_⟩
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have h1 : ∀ a b,
        (wA a * wB b / 4 + wA a * wB b / 4) + (wA a * wB b / 4 + wA a * wB b / 4) =
          wA a * wB b := fun a b => by ring
    simp_rw [h1, ← Finset.mul_sum, hB.2.1, mul_one, hA.2.1]
  · refine LinearMap.ext fun X => ?_
    let e := selGenSumEquiv d₀ d hd
    let Y := Matrix.reindex e e X
    have hX : X = Matrix.reindex e.symm e.symm Y := by simp [Y]
    obtain ⟨Y₁₁, Y₁₂, Y₂₁, Y₂₂, hY⟩ :
        ∃ Y₁₁ Y₁₂ Y₂₁ Y₂₂, Y = Matrix.fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂ :=
      ⟨_, _, _, _, (Matrix.fromBlocks_toBlocks Y).symm⟩
    obtain ⟨P, Q, R, S, hY₁₁⟩ :
        ∃ P Q R S, Y₁₁ = Matrix.fromBlocks P Q R S :=
      ⟨_, _, _, _, (Matrix.fromBlocks_toBlocks Y₁₁).symm⟩
    rw [hX, hY, hY₁₁]
    apply (Matrix.reindex e e).injective
    rw [selectorKrausGen_map_blocks]
    have hsel := TD.selector_isUnitaryMixture A B hA hB
    have hsel_eq : (∑ k : κA × κB × Bool, ((wA k.1 * wB k.2.1 / 2 : ℝ) : ℂ) •
          TD.unitaryConj (TD.selectorUnitary (UA k.1) (UB k.2.1) k.2.2 : CMatrix (Fin d₀ ⊕ Fin d₀)))
          (Matrix.fromBlocks P Q R S) =
        Matrix.fromBlocks (MatrixMap.ofKraus B S) 0 0 (MatrixMap.ofKraus A P) := by
      have h1 := congrArg (fun Φ : MatrixMap (Fin d₀ ⊕ Fin d₀) (Fin d₀ ⊕ Fin d₀) =>
        Φ (Matrix.fromBlocks P Q R S)) hsel.2.2
      dsimp only at h1
      rw [← h1, TC.ofKraus_apply, Fintype.sum_sum_type]
      simp only [selectorKraus, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      ext (a | a) (b | b) <;> simp [TC.ofKraus_apply, Matrix.sum_apply]
    have hconj : ∀ (a : κA) (b : κB) (s t : Bool),
        Matrix.reindex e e
          (TD.unitaryConj (selectorGenUnitary d₀ d hd (UA a) (UB b) s t : CMatrix (Fin d))
            (Matrix.reindex e.symm e.symm
              (Matrix.fromBlocks (Matrix.fromBlocks P Q R S) Y₁₂ Y₂₁ Y₂₂))) =
        Matrix.fromBlocks
          (TD.unitaryConj (TD.selectorUnitary (UA a) (UB b) s : CMatrix (Fin d₀ ⊕ Fin d₀))
            (Matrix.fromBlocks P Q R S))
          (if t then -((TD.selectorUnitary (UA a) (UB b) s : CMatrix (Fin d₀ ⊕ Fin d₀)) * Y₁₂)
            else (TD.selectorUnitary (UA a) (UB b) s : CMatrix (Fin d₀ ⊕ Fin d₀)) * Y₁₂)
          (if t then -(Y₂₁ * (TD.selectorUnitary (UA a) (UB b) s : CMatrix (Fin d₀ ⊕ Fin d₀))ᴴ)
            else Y₂₁ * (TD.selectorUnitary (UA a) (UB b) s : CMatrix (Fin d₀ ⊕ Fin d₀))ᴴ)
          Y₂₂ := by
      intro a b s t
      rw [TD.unitaryConj_apply, TD.unitaryConj_apply]
      change Matrix.reindex e e
        (Matrix.reindex e.symm e.symm _ * Matrix.reindex e.symm e.symm _ *
          (Matrix.reindex e.symm e.symm _)ᴴ) = _
      simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
        ← Matrix.submatrix_mul_equiv _ _ _ e.symm, Matrix.submatrix_submatrix,
        Equiv.symm_comp_self, Matrix.submatrix_id_id]
      cases t <;> simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    have havg_t : ∀ (a : κA) (b : κB) (s : Bool),
        ∑ t : Bool, ((wA a * wB b / 4 : ℝ) : ℂ) •
          Matrix.reindex e e
            (TD.unitaryConj (selectorGenUnitary d₀ d hd (UA a) (UB b) s t : CMatrix (Fin d))
              (Matrix.reindex e.symm e.symm
                (Matrix.fromBlocks (Matrix.fromBlocks P Q R S) Y₁₂ Y₂₁ Y₂₂))) =
        Matrix.fromBlocks
          (((wA a * wB b / 2 : ℝ) : ℂ) •
            TD.unitaryConj (TD.selectorUnitary (UA a) (UB b) s : CMatrix (Fin d₀ ⊕ Fin d₀))
              (Matrix.fromBlocks P Q R S))
          0 0 (((wA a * wB b / 2 : ℝ) : ℂ) • Y₂₂) := by
      intro a b s
      rw [Fintype.sum_bool, hconj a b s true, hconj a b s false]
      simp only [↓reduceIte, Bool.false_eq_true, Matrix.fromBlocks_smul, Matrix.fromBlocks_add,
        smul_neg, neg_add_cancel]
      congr 1
      · rw [← add_smul]; congr 1; push_cast; ring
      · rw [← add_smul]; congr 1; push_cast; ring
    have hRHS_reindex :
        Matrix.reindex e e
          ((∑ k : κA × κB × Bool × Bool, ((wA k.1 * wB k.2.1 / 4 : ℝ) : ℂ) •
            TD.unitaryConj (selectorGenUnitary d₀ d hd (UA k.1) (UB k.2.1) k.2.2.1 k.2.2.2 :
              CMatrix (Fin d)))
            (Matrix.reindex e.symm e.symm
              (Matrix.fromBlocks (Matrix.fromBlocks P Q R S) Y₁₂ Y₂₁ Y₂₂))) =
        ∑ k : κA × κB × Bool,
          Matrix.fromBlocks
            (((wA k.1 * wB k.2.1 / 2 : ℝ) : ℂ) •
              TD.unitaryConj (TD.selectorUnitary (UA k.1) (UB k.2.1) k.2.2 :
                CMatrix (Fin d₀ ⊕ Fin d₀)) (Matrix.fromBlocks P Q R S))
            0 0 (((wA k.1 * wB k.2.1 / 2 : ℝ) : ℂ) • Y₂₂) := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, reindex_sum, reindex_smul,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun s _ => havg_t a b s
    rw [hRHS_reindex]
    have hweight_sum : ∑ k : κA × κB × Bool, ((wA k.1 * wB k.2.1 / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, hsel.2.1, Complex.ofReal_one]
    ext (a | u) (b | v)
    · rw [Matrix.fromBlocks_apply₁₁, ← hsel_eq, LinearMap.sum_apply, Matrix.sum_apply,
        Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [LinearMap.smul_apply]
    · simp [Matrix.sum_apply]
    · simp [Matrix.sum_apply]
    · simp only [Matrix.sum_apply, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul,
        ← Finset.sum_mul, hweight_sum, one_mul]

/-- **v2 Lemma 18, role (b) (general `d ≥ 2d₀`)**: if `A` and `B` are mixed unitary, then
`selectorKrausGen d₀ d hd A B` is mixed unitary. -/
theorem selector_isMixedUnitary_gen (d₀ d : ℕ) (hd : 2 * d₀ ≤ d)
    {I J : Type} [Fintype I] [Fintype J]
    (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀))
    (hA : TD.IsMixedUnitary (MatrixMap.ofKraus A))
    (hB : TD.IsMixedUnitary (MatrixMap.ofKraus B)) :
    TD.IsMixedUnitary (MatrixMap.ofKraus (selectorKrausGen d₀ d hd A B)) := by
  obtain ⟨κA, _, wA, UA, hA'⟩ := hA
  obtain ⟨κB, _, wB, UB, hB'⟩ := hB
  exact (selector_isUnitaryMixture_gen d₀ d hd A B hA' hB').isMixedUnitary

/-! ### Role (c) for general `d ≥ 2d₀`: exact encoded switch identity and tree reduction -/

/-- Encoder isometry `|c, x⟩ ↦ |e⁻¹(inl (c, x))⟩` storing the control in the selector. -/
def encIsoGen (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) : Matrix (Fin d) (Fin 2 × Fin d₀) ℂ :=
  Matrix.of fun a p => if selGenEquiv d₀ d hd a = Sum.inl p then 1 else 0

theorem encIsoGen_isometry (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) :
    (encIsoGen d₀ d hd)ᴴ * encIsoGen d₀ d hd = 1 := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single ((selGenEquiv d₀ d hd).symm (Sum.inl p))]
  · simp [Matrix.conjTranspose_apply, encIsoGen, Matrix.one_apply]
  · intro a _ ha
    have h : selGenEquiv d₀ d hd a ≠ Sum.inl p :=
      fun h => ha (by rw [← h, Equiv.symm_apply_apply])
    simp [Matrix.conjTranspose_apply, encIsoGen, h]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Encoder channel `Enc : Fin 2 × Fin d₀ → Fin d`. -/
def encChGen (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) : Channel (Fin 2 × Fin d₀) (Fin d) :=
  TC.isoChannel (encIsoGen d₀ d hd) (encIsoGen_isometry d₀ d hd)

private lemma encChGen_apply_reindex (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) (X : CMatrix (Fin 2 × Fin d₀)) :
    (encChGen d₀ d hd).map X =
      Matrix.reindex (selGenSumEquiv d₀ d hd).symm (selGenSumEquiv d₀ d hd).symm
        (Matrix.fromBlocks (Matrix.reindex (LC.sumEquiv d₀) (LC.sumEquiv d₀) X) 0 0
          (0 : CMatrix (Fin (d - 2 * d₀)))) := by
  rw [encChGen, TC.isoChannel_apply]
  ext a b
  obtain ⟨s, rfl⟩ := (selGenEquiv d₀ d hd).symm.surjective a
  obtain ⟨t, rfl⟩ := (selGenEquiv d₀ d hd).symm.surjective b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, selGenSumEquiv_apply,
    Equiv.apply_symm_apply]
  have h1 : ∀ (M : Matrix (Fin 2 × Fin d₀) (Fin 2 × Fin d₀) ℂ) (p : Fin 2 × Fin d₀)
      (q : Fin 2 × Fin d₀),
      (encIsoGen d₀ d hd * M) ((selGenEquiv d₀ d hd).symm (Sum.inl p)) q = M p q := by
    intro M p q
    rw [Matrix.mul_apply]
    simp [encIsoGen]
  have h2 : ∀ (M : Matrix (Fin 2 × Fin d₀) (Fin 2 × Fin d₀) ℂ) (u : Fin (d - 2 * d₀))
      (q : Fin 2 × Fin d₀),
      (encIsoGen d₀ d hd * M) ((selGenEquiv d₀ d hd).symm (Sum.inr u)) q = 0 := by
    intro M u q
    rw [Matrix.mul_apply]
    simp [encIsoGen]
  have h3 : ∀ (N : Matrix (Fin d) (Fin 2 × Fin d₀) ℂ) (a' : Fin d) (q : Fin 2 × Fin d₀),
      (N * (encIsoGen d₀ d hd)ᴴ) a' ((selGenEquiv d₀ d hd).symm (Sum.inl q)) = N a' q := by
    intro N a' q
    rw [Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply, encIsoGen]
  have h4 : ∀ (N : Matrix (Fin d) (Fin 2 × Fin d₀) ℂ) (a' : Fin d) (v : Fin (d - 2 * d₀)),
      (N * (encIsoGen d₀ d hd)ᴴ) a' ((selGenEquiv d₀ d hd).symm (Sum.inr v)) = 0 := by
    intro N a' v
    rw [Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply, encIsoGen]
  rcases t with q | v
  · rw [h3]
    rcases s with p | u
    · rw [h1]; simp
    · rw [h2]; simp
  · rw [h4]
    rcases s with p | u <;> simp

/-- Decoder Kraus operators `Fin 2 × Fin d → Fin 2 × Fin d₀` (XOR selector into physical
control and discard physical control on the selector block; map unused levels to `|p, 0⟩`). -/
def decKrausGen (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) [NeZero d₀] :
    Fin 2 ⊕ Fin (d - 2 * d₀) → Matrix (Fin 2 × Fin d₀) (Fin 2 × Fin d) ℂ
  | Sum.inl c => Matrix.of fun y z =>
      if selGenEquiv d₀ d hd z.2 = Sum.inl y ∧ z.1 = c + y.1 then 1 else 0
  | Sum.inr u => Matrix.of fun y z =>
      if selGenEquiv d₀ d hd z.2 = Sum.inr u ∧ z.1 = y.1 ∧ y.2 = 0 then 1 else 0

private def decGenFun (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) [NeZero d₀] (z : Fin 2 × Fin d) :
    (Fin 2 × Fin d₀) × (Fin 2 ⊕ Fin (d - 2 * d₀)) :=
  Sum.elim (fun y => (y, Sum.inl (z.1 - y.1))) (fun u => ((z.1, 0), Sum.inr u))
    (selGenEquiv d₀ d hd z.2)

private def decGenInv (d₀ d : ℕ) (hd : 2 * d₀ ≤ d)
    (w : (Fin 2 × Fin d₀) × (Fin 2 ⊕ Fin (d - 2 * d₀))) : Fin 2 × Fin d :=
  Sum.elim (fun c => (c + w.1.1, (selGenEquiv d₀ d hd).symm (Sum.inl w.1)))
    (fun u => (w.1.1, (selGenEquiv d₀ d hd).symm (Sum.inr u))) w.2

private lemma decGenInv_decGenFun (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) [NeZero d₀] (z : Fin 2 × Fin d) :
    decGenInv d₀ d hd (decGenFun d₀ d hd z) = z := by
  obtain ⟨p, a⟩ := z
  rcases h : selGenEquiv d₀ d hd a with y | u
  · simp only [decGenFun, decGenInv, h, Sum.elim_inl, sub_add_cancel]
    rw [← h, Equiv.symm_apply_apply]
  · simp only [decGenFun, decGenInv, h, Sum.elim_inr]
    rw [← h, Equiv.symm_apply_apply]

theorem decKrausGen_complete (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) [NeZero d₀] :
    ∑ k, (decKrausGen d₀ d hd k)ᴴ * decKrausGen d₀ d hd k = 1 := by
  rw [← TC.stine_isometry_iff]
  have hinj : Function.Injective (decGenFun d₀ d hd) :=
    Function.LeftInverse.injective (decGenInv_decGenFun d₀ d hd)
  have hind : ∀ w z, TC.stine (decKrausGen d₀ d hd) w z =
      if decGenFun d₀ d hd z = w then 1 else 0 := by
    rintro ⟨y, k⟩ ⟨p, a⟩
    simp only [TC.stine_apply]
    rcases h : selGenEquiv d₀ d hd a with y₀ | u₀ <;> rcases k with c | u
    · simp only [decKrausGen, Matrix.of_apply, decGenFun, h, Sum.elim_inl, Prod.mk.injEq,
        Sum.inl.injEq, sub_eq_iff_eq_add]
      by_cases hy : y₀ = y
      · subst hy; simp
      · simp [hy]
    · simp [decKrausGen, decGenFun, h]
    · simp [decKrausGen, decGenFun, h]
    · obtain ⟨y1, y2⟩ := y
      simp only [decKrausGen, Matrix.of_apply, decGenFun, h, Sum.elim_inr, Prod.mk.injEq,
        Sum.inr.injEq]
      rcases eq_or_ne u₀ u with rfl | h1
      · rcases eq_or_ne p y1 with rfl | h2
        · rcases eq_or_ne y2 0 with rfl | h3
          · simp
          · simp [h3, Ne.symm h3]
        · simp [h2]
      · simp [h1]
  ext z z'
  rw [Matrix.mul_apply, Finset.sum_eq_single (decGenFun d₀ d hd z)]
  · rw [Matrix.conjTranspose_apply, hind, hind, if_pos rfl, star_one, one_mul, Matrix.one_apply]
    by_cases h : z = z'
    · subst h; simp
    · rw [if_neg h, if_neg (fun h' => h (hinj h').symm)]
  · intro w _ hw
    rw [Matrix.conjTranspose_apply, hind, if_neg (Ne.symm hw), star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Decoder channel `Dec : Fin 2 × Fin d → Fin 2 × Fin d₀`. -/
def decChGen (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) [NeZero d₀] :
    Channel (Fin 2 × Fin d) (Fin 2 × Fin d₀) :=
  krausChannel (decKrausGen d₀ d hd) (decKrausGen_complete d₀ d hd)

private lemma decChGen_block (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) [NeZero d₀]
    (Z : Matrix ((Fin d₀ ⊕ Fin d₀) ⊕ (Fin d₀ ⊕ Fin d₀))
      ((Fin d₀ ⊕ Fin d₀) ⊕ (Fin d₀ ⊕ Fin d₀)) ℂ) :
    (decChGen d₀ d hd).map
        (Matrix.reindex (LC.sumEquiv d).symm (LC.sumEquiv d).symm
          (Matrix.reindex ((selGenSumEquiv d₀ d hd).symm.sumCongr (selGenSumEquiv d₀ d hd).symm)
            ((selGenSumEquiv d₀ d hd).symm.sumCongr (selGenSumEquiv d₀ d hd).symm)
            (LC.padSwitch Z))) =
      Matrix.reindex (LC.sumEquiv d₀).symm (LC.sumEquiv d₀).symm (selectorDecode Z) := by
  let Y : CMatrix (Fin 2 × Fin d) :=
    Matrix.reindex (LC.sumEquiv d).symm (LC.sumEquiv d).symm
      (Matrix.reindex ((selGenSumEquiv d₀ d hd).symm.sumCongr (selGenSumEquiv d₀ d hd).symm)
        ((selGenSumEquiv d₀ d hd).symm.sumCongr (selGenSumEquiv d₀ d hd).symm)
        (LC.padSwitch Z))
  have hYapply : ∀ z z' : Fin 2 × Fin d, Y z z' =
      LC.padSwitch Z (Sum.map (selGenSumEquiv d₀ d hd) (selGenSumEquiv d₀ d hd) (LC.sumEquiv d z))
        (Sum.map (selGenSumEquiv d₀ d hd) (selGenSumEquiv d₀ d hd) (LC.sumEquiv d z')) :=
    fun _ _ => rfl
  have hτ : ∀ p : Fin 2 × Fin d₀,
      selGenSumEquiv d₀ d hd ((selGenEquiv d₀ d hd).symm (Sum.inl p)) = Sum.inl (LC.sumEquiv d₀ p) :=
    fun p => by rw [selGenSumEquiv_apply, Equiv.apply_symm_apply, Sum.map_inl]
  have hK_inr : ∀ u : Fin (d - 2 * d₀), decKrausGen d₀ d hd (Sum.inr u) * Y = 0 := by
    intro u
    ext y z'
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun ⟨p, a⟩ _ => ?_
    rw [decKrausGen, Matrix.of_apply]
    split_ifs with h
    · have hτu : selGenSumEquiv d₀ d hd a = Sum.inr u := by
        rw [selGenSumEquiv_apply, h.1, Sum.map_inr, id_eq]
      have hYz : Y (p, a) z' = 0 := by
        rw [hYapply]
        rcases fin2_cases p with rfl | rfl
        · rw [LC.sumEquiv_zero, Sum.map_inl, hτu]
          rcases Sum.map (selGenSumEquiv d₀ d hd) (selGenSumEquiv d₀ d hd) (LC.sumEquiv d z') with
            (w | w) | (w | w) <;> rfl
        · rw [LC.sumEquiv_one, Sum.map_inr, hτu]
          rcases Sum.map (selGenSumEquiv d₀ d hd) (selGenSumEquiv d₀ d hd) (LC.sumEquiv d z') with
            (w | w) | (w | w) <;> rfl
      rw [hYz, mul_zero]
    · rw [zero_mul]
  have hK_inl : ∀ (c : Fin 2) (y y' : Fin 2 × Fin d₀),
      (decKrausGen d₀ d hd (Sum.inl c) * Y * (decKrausGen d₀ d hd (Sum.inl c))ᴴ) y y' =
        Y (c + y.1, (selGenEquiv d₀ d hd).symm (Sum.inl y))
          (c + y'.1, (selGenEquiv d₀ d hd).symm (Sum.inl y')) := by
    intro c y y'
    have heq : ∀ (w : Fin 2 × Fin d₀) (z : Fin 2 × Fin d),
        decKrausGen d₀ d hd (Sum.inl c) w z =
          if z = (c + w.1, (selGenEquiv d₀ d hd).symm (Sum.inl w)) then 1 else 0 := by
      intro w z
      rw [decKrausGen, Matrix.of_apply]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨h1, h2⟩
        exact Prod.ext h2 (by rw [← h1, Equiv.symm_apply_apply])
      · rintro rfl
        exact ⟨by simp, rfl⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, heq]
    have hst : ∀ p : Prop, [Decidable p] → star (if p then (1 : ℂ) else 0) = if p then 1 else 0 :=
      fun p _ => by split_ifs <;> simp
    simp only [hst, boole_mul, mul_boole, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change (decChGen d₀ d hd).map Y = _
  rw [decChGen, TC.krausChannel_map, TC.ofKraus_apply, Fintype.sum_sum_type]
  simp only [hK_inr, Matrix.zero_mul, Finset.sum_const_zero, add_zero]
  ext ⟨y1, y2⟩ ⟨y1', y2'⟩
  rw [Matrix.sum_apply, Fin.sum_univ_two, hK_inl, hK_inl, hYapply, hYapply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, selectorDecode,
    Matrix.of_apply, Fintype.sum_bool]
  have h11 : (1 : Fin 2) + 1 = 0 := rfl
  have hll : ∀ w w' : Fin d₀ ⊕ Fin d₀,
      LC.padSwitch (r := Fin (d - 2 * d₀)) Z (Sum.inl (Sum.inl w)) (Sum.inl (Sum.inl w')) =
        Z (Sum.inl w) (Sum.inl w') := fun _ _ => rfl
  have hlr : ∀ w w' : Fin d₀ ⊕ Fin d₀,
      LC.padSwitch (r := Fin (d - 2 * d₀)) Z (Sum.inl (Sum.inl w)) (Sum.inr (Sum.inl w')) =
        Z (Sum.inl w) (Sum.inr w') := fun _ _ => rfl
  have hrl : ∀ w w' : Fin d₀ ⊕ Fin d₀,
      LC.padSwitch (r := Fin (d - 2 * d₀)) Z (Sum.inr (Sum.inl w)) (Sum.inl (Sum.inl w')) =
        Z (Sum.inr w) (Sum.inl w') := fun _ _ => rfl
  have hrr : ∀ w w' : Fin d₀ ⊕ Fin d₀,
      LC.padSwitch (r := Fin (d - 2 * d₀)) Z (Sum.inr (Sum.inl w)) (Sum.inr (Sum.inl w')) =
        Z (Sum.inr w) (Sum.inr w') := fun _ _ => rfl
  rcases fin2_cases y1 with rfl | rfl <;> rcases fin2_cases y1' with rfl | rfl <;>
    simp [xorIndex, h11, hτ, hll, hlr, hrl, hrr] <;> ring

/-- **v2 Lemma 18, role (c) (general `d ≥ 2d₀`)**: exact encoded switch identity
`Dec ∘ SW₊[E, E] ∘ Enc = SW[A, B]` for the exact same channel `E = selectorKrausGen d₀ d hd A B`. -/
theorem selector_switch_identity_gen (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) [NeZero d₀]
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (decChGen d₀ d hd).comp
        ((plusSwitchChannel (selectorKrausGen d₀ d hd A B) (selectorKrausGen d₀ d hd A B)
            (selectorKrausGen_complete d₀ d hd A B hA hB)
            (selectorKrausGen_complete d₀ d hd A B hA hB)).comp
          (encChGen d₀ d hd)) =
      fullSwitchChannel A B hA hB := by
  refine TC.channel_ext (LinearMap.ext fun X => ?_)
  simp only [TC.channel_comp_map, LinearMap.comp_apply]
  have hplus :
      (plusSwitchChannel (selectorKrausGen d₀ d hd A B) (selectorKrausGen d₀ d hd A B)
          (selectorKrausGen_complete d₀ d hd A B hA hB)
          (selectorKrausGen_complete d₀ d hd A B hA hB)).map ((encChGen d₀ d hd).map X) =
        Matrix.reindex (LC.sumEquiv d).symm (LC.sumEquiv d).symm
          (Matrix.reindex ((selGenSumEquiv d₀ d hd).symm.sumCongr (selGenSumEquiv d₀ d hd).symm)
            ((selGenSumEquiv d₀ d hd).symm.sumCongr (selGenSumEquiv d₀ d hd).symm)
            (LC.padSwitch (fullSwitch (selectorKraus A B) (selectorKraus A B)
              (ICO.SwitchObservable.plusTarget
                (Matrix.reindex (LC.sumEquiv d₀) (LC.sumEquiv d₀) X))))) := by
    rw [encChGen_apply_reindex, LC.plusSwitch_reindex, LC.plusTarget_reindex_target,
      ← LC.fullSwitch_padKraus (selectorKraus A B)
        (fun _ : Unit => (1 : CMatrix (Fin (d - 2 * d₀)))),
      ← LC.fullSwitch_reindex_target]
    rfl
  rw [hplus, decChGen_block, selector_switch, LC.fullSwitch_reindex A B hA hB X]

/-- Reduced adaptive tree for general `d ≥ 2d₀` preserving the exact budget `q` and memory `M`. -/
def reduceTreeGen (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) [NeZero d₀]
    {M : Type} [Fintype M] [DecidableEq M] {q : ℕ}
    (T : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) :
    QTree (Fin d₀ × M) (Fin 2 × Fin d₀) q (Fin 2 × Fin d₀) :=
  ICO.C6ChoiceCompiler.prepend (encChGen d₀ d hd)
    (TC.mapOut (decChGen d₀ d hd)
      (TC.subst (selectorGadgetGen d₀ d hd M) (selectorGadgetGen d₀ d hd M) T))

/-- Pointwise error reduction for general `d ≥ 2d₀` using the unified selector channel `E`. -/
theorem selector_reduction_gen (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) [NeZero d₀] [NeZero d]
    {M : Type} [Fintype M] [DecidableEq M] {q : ℕ}
    (T : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    TC.simulationError (reduceTreeGen d₀ d hd T) A B hA hB ≤
      TC.plusError T (selectorKrausGen d₀ d hd A B)
        (selectorKrausGen_complete d₀ d hd A B hA hB) := by
  unfold TC.simulationError TC.plusError
  have hmap : (reduceTreeGen d₀ d hd T).channel
      (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
      (ICO.AllChannelDilation.oracleChannel (M := M) B hB) =
      (decChGen d₀ d hd).comp ((T.channel
        (ICO.AllChannelDilation.oracleChannel (M := M)
          (selectorKrausGen d₀ d hd A B) (selectorKrausGen_complete d₀ d hd A B hA hB))
        (ICO.AllChannelDilation.oracleChannel (M := M)
          (selectorKrausGen d₀ d hd A B) (selectorKrausGen_complete d₀ d hd A B hA hB))).comp
        (encChGen d₀ d hd)) := by
    rw [reduceTreeGen, TC.tree_prepend_channel, TC.mapOut_map, TC.subst_map,
      TC.channel_comp_assoc, (selector_one_query_gen d₀ d hd M A B hA hB).1]
  rw [hmap, ← selector_switch_identity_gen d₀ d hd A B hA hB]
  exact TC.diamond_sandwich_le (selGenEmb d₀ d hd) _ _ (encChGen d₀ d hd) (decChGen d₀ d hd)

/-- **v2 Lemma 18 (unified theorem, general `d ≥ 2d₀`)**: exhibits ONE concrete selector
channel `E` on `Fin d` (with fixed 1-query gadget, encoder, and decoder independent of `A, B`)
satisfying simultaneously:
- (a) exact 1-query implementation for every memory `M`,
- (b) preservation of mixed-unitary channels,
- (c) exact encoded switch identity `Dec ∘ SW₊[E, E] ∘ Enc = SW[A, B]`,
- (d) clean preservation of the entire `(d - 2d₀)`-dimensional unused block without internal
  dephasing, and
- (e) budget-preserving error reduction on adaptive query trees. -/
theorem selector_unified (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) [NeZero d₀] [NeZero d] :
    ∃ (enc : Channel (Fin 2 × Fin d₀) (Fin d))
      (dec : Channel (Fin 2 × Fin d) (Fin 2 × Fin d₀))
      (gadget : ∀ (M : Type) [Fintype M] [DecidableEq M],
        QTree (Fin d₀ × M) (Fin d × M) 1 (Fin d × M)),
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        let E := selectorKrausGen d₀ d hd A B
        let hE := selectorKrausGen_complete d₀ d hd A B hA hB
        -- (a) One-query implementation
        (∀ (M : Type) [Fintype M] [DecidableEq M],
          (gadget M).channel
              (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
              (ICO.AllChannelDilation.oracleChannel (M := M) B hB) =
            ICO.AllChannelDilation.oracleChannel (M := M) E hE ∧
          TC.boxCalls false (gadget M) ≤ 1 ∧ TC.boxCalls true (gadget M) ≤ 1) ∧
        -- (b) Mixed-unitary preservation
        (TD.IsMixedUnitary (MatrixMap.ofKraus A) →
          TD.IsMixedUnitary (MatrixMap.ofKraus B) →
          TD.IsMixedUnitary (MatrixMap.ofKraus E)) ∧
        -- (c) Exact encoded switch identity
        (dec.comp ((plusSwitchChannel E E hE hE).comp enc) = fullSwitchChannel A B hA hB) ∧
        -- (d) Unused block preserved without internal dephasing
        (∀ (P Q R S : CMatrix (Fin d₀))
          (X₁₂ : Matrix (Fin d₀ ⊕ Fin d₀) (Fin (d - 2 * d₀)) ℂ)
          (X₂₁ : Matrix (Fin (d - 2 * d₀)) (Fin d₀ ⊕ Fin d₀) ℂ)
          (X_un : CMatrix (Fin (d - 2 * d₀))),
          Matrix.reindex (selGenSumEquiv d₀ d hd) (selGenSumEquiv d₀ d hd)
            (MatrixMap.ofKraus E
              (Matrix.reindex (selGenSumEquiv d₀ d hd).symm (selGenSumEquiv d₀ d hd).symm
                (Matrix.fromBlocks (Matrix.fromBlocks P Q R S) X₁₂ X₂₁ X_un))) =
            Matrix.fromBlocks
              (Matrix.fromBlocks (MatrixMap.ofKraus B S) 0 0 (MatrixMap.ofKraus A P)) 0 0 X_un) := by
  refine ⟨encChGen d₀ d hd, decChGen d₀ d hd, fun M _ _ => selectorGadgetGen d₀ d hd M, ?_⟩
  intro I J _ _ _ _ A B hA hB
  exact ⟨fun M _ _ => selector_one_query_gen d₀ d hd M A B hA hB,
    selector_isMixedUnitary_gen d₀ d hd A B,
    selector_switch_identity_gen d₀ d hd A B hA hB,
    selectorKrausGen_map_blocks d₀ d hd A B⟩

/-! ### Exact `2d₀` selector (`Fin (2 * d₀)`, no unused levels, no `[NeZero d₀]` needed!) -/

/-- Exact equivalence `Fin (2 * d₀) ≃ Fin 2 × Fin d₀`. -/
def selExactEquiv (d₀ : ℕ) : Fin (2 * d₀) ≃ Fin 2 × Fin d₀ :=
  (finProdFinEquiv (m := 2) (n := d₀)).symm

/-- Exact equivalence `Fin (2 * d₀) ≃ Fin d₀ ⊕ Fin d₀`. -/
def selExactSumEquiv (d₀ : ℕ) : Fin (2 * d₀) ≃ Fin d₀ ⊕ Fin d₀ :=
  (selExactEquiv d₀).trans (LC.sumEquiv d₀)

/-- Sector isometry `Fin d₀ → Fin (2 * d₀)` in the exact `2d₀` case. -/
def secExactIso (d₀ : ℕ) (c : Fin 2) : Matrix (Fin (2 * d₀)) (Fin d₀) ℂ :=
  Matrix.of fun a x => if selExactEquiv d₀ a = (c, x) then 1 else 0

theorem secExactIso_isometry (d₀ : ℕ) (c : Fin 2) :
    (secExactIso d₀ c)ᴴ * secExactIso d₀ c = 1 := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single ((selExactEquiv d₀).symm (c, x))]
  · simp [Matrix.conjTranspose_apply, secExactIso, Matrix.one_apply]
  · intro a _ ha
    have h : selExactEquiv d₀ a ≠ (c, x) := fun h => ha (by rw [← h, Equiv.symm_apply_apply])
    simp [Matrix.conjTranspose_apply, secExactIso, h]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Exact `2d₀` selector Kraus family `I ⊕ J → CMatrix (Fin (2 * d₀))`:
`|1⟩⟨0| ⊗ A_i` and `|0⟩⟨1| ⊗ B_j`, transported from `Fin d₀ ⊕ Fin d₀` to `Fin (2 * d₀)`. -/
def selectorKrausExact (d₀ : ℕ) {I J : Type}
    (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀)) :
    I ⊕ J → CMatrix (Fin (2 * d₀)) := fun k =>
  Matrix.reindex (selExactSumEquiv d₀).symm (selExactSumEquiv d₀).symm (selectorKraus A B k)

theorem selectorKrausExact_complete (d₀ : ℕ) {I J : Type} [Fintype I] [Fintype J]
    (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ∑ k, (selectorKrausExact d₀ A B k)ᴴ * selectorKrausExact d₀ A B k = 1 :=
  TC.kraus_complete_reindex (selExactSumEquiv d₀).symm (selExactSumEquiv d₀).symm
    (selectorKraus_complete A B hA hB)

/-- The exact `2d₀` selector channel `E(A, B)` on `Fin (2 * d₀)`. -/
def selectorChannelExact (d₀ : ℕ) {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    Channel (Fin (2 * d₀)) (Fin (2 * d₀)) :=
  krausChannel (selectorKrausExact d₀ A B) (selectorKrausExact_complete d₀ A B hA hB)

private lemma selGenEquiv_two_mul_eq (d₀ : ℕ) (a : Fin (2 * d₀)) :
    selGenEquiv d₀ (2 * d₀) le_rfl a = Sum.inl (selExactEquiv d₀ a) := by
  have h1 : (finSumFinEquiv (m := 2 * d₀) (n := 2 * d₀ - 2 * d₀)).symm
      (finCongr (Nat.add_sub_of_le (le_refl (2 * d₀))).symm a) = Sum.inl a := by
    apply finSumFinEquiv.injective
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
    ext
    simp
  simp only [selGenEquiv, Equiv.trans_apply, h1, Equiv.sumCongr_apply, Sum.map_inl, selExactEquiv]

private lemma selGenSumEquiv_two_mul_eq (d₀ : ℕ) (a : Fin (2 * d₀)) :
    selGenSumEquiv d₀ (2 * d₀) le_rfl a = Sum.inl (selExactSumEquiv d₀ a) := by
  rw [selGenSumEquiv_apply, selGenEquiv_two_mul_eq, Sum.map_inl, selExactSumEquiv,
    Equiv.trans_apply]

/-- At `d = 2 * d₀`, the general selector channel `selectorChannelGen d₀ (2 * d₀) le_rfl` is
IDENTICAL to the exact `2d₀` selector channel `selectorChannelExact d₀`. -/
theorem selectorChannelGen_two_mul_eq_exact (d₀ : ℕ)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    selectorChannelGen d₀ (2 * d₀) le_rfl A B hA hB =
      selectorChannelExact d₀ A B hA hB := by
  refine TC.channel_ext (LinearMap.ext fun X => ?_)
  change MatrixMap.ofKraus (selectorKrausGen d₀ (2 * d₀) le_rfl A B) X =
    MatrixMap.ofKraus (selectorKrausExact d₀ A B) X
  rw [TC.ofKraus_apply, Fintype.sum_sum_type, TC.ofKraus_apply]
  simp only [Fintype.sum_unique]
  have hun : selectorKrausGen d₀ (2 * d₀) le_rfl A B (Sum.inr ()) = 0 := by
    ext a b
    simp [selectorKrausGen, selGenSumEquiv_two_mul_eq]
  have hinl : ∀ k : I ⊕ J,
      selectorKrausGen d₀ (2 * d₀) le_rfl A B (Sum.inl k) = selectorKrausExact d₀ A B k := by
    intro k
    ext a b
    simp [selectorKrausGen, selectorKrausExact, selGenSumEquiv_two_mul_eq]
  rw [hun, Matrix.zero_mul, Matrix.conjTranspose_zero, Matrix.mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hinl k]

/-- Exact `2d₀` sector-reading instrument `Fin (2 * d₀) × M → Fin d₀ × M` (outcome `c : Fin 2`). -/
def secExactInstr (d₀ : ℕ) (M : Type) [Fintype M] [DecidableEq M] :
    ICO.InstrumentCompression.Instrument (Fin (2 * d₀) × M) (Fin d₀ × M) (Fin 2) where
  op c := (secExactIso d₀ c)ᴴ ⊗ₖ (1 : CMatrix M)
  complete := by
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [← LC.LCGadgetAux.sum_kron_one]
    have hres : ∑ c : Fin 2, secExactIso d₀ c * (secExactIso d₀ c)ᴴ = 1 := by
      ext a b
      rw [Matrix.sum_apply, Matrix.one_apply]
      have hterm : ∀ c : Fin 2,
          (secExactIso d₀ c * (secExactIso d₀ c)ᴴ) a b =
            if (selExactEquiv d₀ a).1 = c ∧ selExactEquiv d₀ a = selExactEquiv d₀ b then 1 else 0 := by
        intro c
        rw [Matrix.mul_apply]
        rcases ha : selExactEquiv d₀ a with ⟨ca, xa⟩
        rcases hb : selExactEquiv d₀ b with ⟨cb, xb⟩
        simp only [secExactIso, Matrix.conjTranspose_apply, Matrix.of_apply, ha, hb, Prod.mk.injEq]
        by_cases hca : ca = c
        · subst hca
          rw [Finset.sum_eq_single xa]
          · rcases eq_or_ne cb ca with rfl | hcb <;> rcases eq_or_ne xb xa with rfl | hxb
            · simp
            · simp [hxb, Ne.symm hxb]
            · simp [hcb, Ne.symm hcb]
            · simp [hcb, hxb, Ne.symm hcb, Ne.symm hxb]
          · intro x _ hx
            simp [Ne.symm hx]
          · intro h
            exact absurd (Finset.mem_univ xa) h
        · simp [hca]
      simp_rw [hterm]
      by_cases hab : a = b
      · subst hab
        simp
      · have hne : selExactEquiv d₀ a ≠ selExactEquiv d₀ b := fun h => hab ((selExactEquiv d₀).injective h)
        simp [hab, hne]
    rw [hres, Matrix.one_kronecker_one]

/-- Exact `2d₀` one-query selector gadget (no unused branch, works for ALL `d₀ : ℕ`). -/
def selectorGadgetExact (d₀ : ℕ) (M : Type) [Fintype M] [DecidableEq M] :
    QTree (Fin d₀ × M) (Fin (2 * d₀) × M) 1 (Fin (2 * d₀) × M) :=
  .node (secExactInstr d₀ M) fun c =>
    .query (decide (c = 1))
      (.stop (TC.isoChannel (secExactIso d₀ (1 - c) ⊗ₖ (1 : CMatrix M))
        (TC.iso_kron_one (secExactIso_isometry d₀ (1 - c)))))

/-- **v2 Lemma 18, role (a) (exact `2d₀` case)**. -/
theorem selector_one_query_exact (d₀ : ℕ) (M : Type) [Fintype M] [DecidableEq M]
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (selectorGadgetExact d₀ M).channel
        (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
        (ICO.AllChannelDilation.oracleChannel (M := M) B hB) =
      ICO.AllChannelDilation.oracleChannel (M := M)
        (selectorKrausExact d₀ A B) (selectorKrausExact_complete d₀ A B hA hB) ∧
      TC.boxCalls false (selectorGadgetExact d₀ M) ≤ 1 ∧
      TC.boxCalls true (selectorGadgetExact d₀ M) ≤ 1 := by
  refine ⟨?_, TC.boxCalls_le_budget false _, TC.boxCalls_le_budget true _⟩
  refine TC.channel_ext (LinearMap.ext fun ρ => ?_)
  rw [selectorGadgetExact, TC.tree_node_channel]
  change ICO.InstrumentCompression.adaptiveMap (secExactInstr d₀ M) _ ρ = _
  rw [ICO.InstrumentCompression.adaptiveMap_apply, Fin.sum_univ_two]
  simp only [secExactInstr, TC.tree_query_channel, TC.tree_stop_channel, TC.channel_comp_map,
    LinearMap.comp_apply, TC.isoChannel_apply, decide_eq_true_eq]
  rw [if_neg (show ¬ ((0 : Fin 2) = 1) by decide), ite_true]
  simp only [TC.oracleChannel_map, TC.ofKraus_apply, Matrix.mul_sum, Matrix.sum_mul,
    Fintype.sum_sum_type]
  have h10 : (1 : Fin 2) - 0 = 1 := by decide
  have h11 : (1 : Fin 2) - 1 = 0 := by decide
  have hA_eq : ∀ i : I,
      secExactIso d₀ 1 * A i * (secExactIso d₀ 0)ᴴ = selectorKrausExact d₀ A B (Sum.inl i) := by
    intro i
    ext a b
    obtain ⟨⟨ca, xa⟩, rfl⟩ := (selExactEquiv d₀).symm.surjective a
    obtain ⟨⟨cb, xb⟩, rfl⟩ := (selExactEquiv d₀).symm.surjective b
    rw [selectorKrausExact, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    simp only [selExactSumEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
    have hmul : (secExactIso d₀ 1 * A i * (secExactIso d₀ 0)ᴴ)
        ((selExactEquiv d₀).symm (ca, xa)) ((selExactEquiv d₀).symm (cb, xb)) =
        if ca = 1 ∧ cb = 0 then A i xa xb else 0 := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, secExactIso, Matrix.of_apply,
        Equiv.apply_symm_apply, Prod.mk.injEq]
      fin_cases ca <;> fin_cases cb <;> simp
    rw [hmul]
    fin_cases ca <;> fin_cases cb <;> simp [selectorKraus]
  have hB_eq : ∀ j : J,
      secExactIso d₀ 0 * B j * (secExactIso d₀ 1)ᴴ = selectorKrausExact d₀ A B (Sum.inr j) := by
    intro j
    ext a b
    obtain ⟨⟨ca, xa⟩, rfl⟩ := (selExactEquiv d₀).symm.surjective a
    obtain ⟨⟨cb, xb⟩, rfl⟩ := (selExactEquiv d₀).symm.surjective b
    rw [selectorKrausExact, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    simp only [selExactSumEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
    have hmul : (secExactIso d₀ 0 * B j * (secExactIso d₀ 1)ᴴ)
        ((selExactEquiv d₀).symm (ca, xa)) ((selExactEquiv d₀).symm (cb, xb)) =
        if ca = 0 ∧ cb = 1 then B j xa xb else 0 := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, secExactIso, Matrix.of_apply,
        Equiv.apply_symm_apply, Prod.mk.injEq]
      fin_cases ca <;> fin_cases cb <;> simp
    rw [hmul]
    fin_cases ca <;> fin_cases cb <;> simp [selectorKraus]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [h10, ← hA_eq i]
    have hmul : (secExactIso d₀ 1 ⊗ₖ (1 : CMatrix M)) * (A i ⊗ₖ (1 : CMatrix M)) *
        ((secExactIso d₀ 0)ᴴ ⊗ₖ (1 : CMatrix M)) =
        (secExactIso d₀ 1 * A i * (secExactIso d₀ 0)ᴴ) ⊗ₖ (1 : CMatrix M) := by
      simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [← hmul]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [h11, ← hB_eq j]
    have hmul : (secExactIso d₀ 0 ⊗ₖ (1 : CMatrix M)) * (B j ⊗ₖ (1 : CMatrix M)) *
        ((secExactIso d₀ 1)ᴴ ⊗ₖ (1 : CMatrix M)) =
        (secExactIso d₀ 0 * B j * (secExactIso d₀ 1)ᴴ) ⊗ₖ (1 : CMatrix M) := by
      simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [← hmul]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- **v2 Lemma 18, role (b) (exact `2d₀` case)**: `selectorKrausExact` preserves
`TD.IsMixedUnitary`, directly transporting `TD.selector_isMixedUnitary` along
`selExactSumEquiv d₀`. -/
theorem selector_isMixedUnitary_exact (d₀ : ℕ) {I J : Type} [Fintype I] [Fintype J]
    (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀))
    (hA : TD.IsMixedUnitary (MatrixMap.ofKraus A))
    (hB : TD.IsMixedUnitary (MatrixMap.ofKraus B)) :
    TD.IsMixedUnitary (MatrixMap.ofKraus (selectorKrausExact d₀ A B)) := by
  obtain ⟨κ, _, w, U, hw0, hw1, hmap⟩ := TD.selector_isMixedUnitary A B hA hB
  let e := selExactSumEquiv d₀
  let U' : κ → Matrix.unitaryGroup (Fin (2 * d₀)) ℂ := fun k =>
    ⟨Matrix.reindex e.symm e.symm (U k : CMatrix (Fin d₀ ⊕ Fin d₀)), by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.conjTranspose_submatrix]
      rw [Matrix.submatrix_mul_equiv]
      have hUk : (U k : CMatrix (Fin d₀ ⊕ Fin d₀)) * (U k : CMatrix (Fin d₀ ⊕ Fin d₀))ᴴ = 1 := by
        rw [← Matrix.star_eq_conjTranspose]
        exact Unitary.mul_star_self_of_mem (U k).2
      rw [hUk]
      ext a b
      simp [Matrix.one_apply]⟩
  refine ⟨κ, inferInstance, w, U', hw0, hw1, LinearMap.ext fun X => ?_⟩
  have h1 : X = Matrix.reindex e.symm e.symm (Matrix.reindex e e X) := by simp
  conv_lhs => rw [h1]
  unfold selectorKrausExact
  rw [TC.ofKraus_reindex, hmap]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, reindex_sum, reindex_smul,
    TD.unitaryConj_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simp only [U', Matrix.reindex_apply, Equiv.symm_symm, Matrix.conjTranspose_submatrix]
  rw [← Matrix.submatrix_mul_equiv _ _ _ e, ← Matrix.submatrix_mul_equiv _ _ _ e]
  conv_rhs => rw [h1]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_submatrix,
    Equiv.symm_comp_self, Matrix.submatrix_id_id]
  rfl

/-- Exact `2d₀` encoder channel `Fin 2 × Fin d₀ → Fin (2 * d₀)` (unitary reindexing). -/
def encIsoExact (d₀ : ℕ) : Matrix (Fin (2 * d₀)) (Fin 2 × Fin d₀) ℂ :=
  Matrix.of fun a p => if selExactEquiv d₀ a = p then 1 else 0

theorem encIsoExact_isometry (d₀ : ℕ) : (encIsoExact d₀)ᴴ * encIsoExact d₀ = 1 := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single ((selExactEquiv d₀).symm p)]
  · simp [Matrix.conjTranspose_apply, encIsoExact, Matrix.one_apply]
  · intro a _ ha
    have h : selExactEquiv d₀ a ≠ p := fun h => ha (by rw [← h, Equiv.symm_apply_apply])
    simp [Matrix.conjTranspose_apply, encIsoExact, h]
  · intro h
    exact absurd (Finset.mem_univ _) h

def encChExact (d₀ : ℕ) : Channel (Fin 2 × Fin d₀) (Fin (2 * d₀)) :=
  TC.isoChannel (encIsoExact d₀) (encIsoExact_isometry d₀)

/-- Exact `2d₀` decoder Kraus operators `Fin 2 → Matrix (Fin 2 × Fin d₀) (Fin 2 × Fin (2 * d₀)) ℂ`
(no unused levels, no `[NeZero d₀]` required!). -/
def decKrausExact (d₀ : ℕ) (c : Fin 2) : Matrix (Fin 2 × Fin d₀) (Fin 2 × Fin (2 * d₀)) ℂ :=
  Matrix.of fun y z => if selExactEquiv d₀ z.2 = y ∧ z.1 = c + y.1 then 1 else 0

theorem decKrausExact_complete (d₀ : ℕ) :
    ∑ c : Fin 2, (decKrausExact d₀ c)ᴴ * decKrausExact d₀ c = 1 := by
  rw [← TC.stine_isometry_iff]
  let f : Fin 2 × Fin (2 * d₀) → (Fin 2 × Fin d₀) × Fin 2 :=
    fun z => (selExactEquiv d₀ z.2, z.1 - (selExactEquiv d₀ z.2).1)
  let g : (Fin 2 × Fin d₀) × Fin 2 → Fin 2 × Fin (2 * d₀) :=
    fun w => (w.2 + w.1.1, (selExactEquiv d₀).symm w.1)
  have hgf : Function.LeftInverse g f := fun ⟨p, a⟩ => by
    simp [f, g]
  have hinj : Function.Injective f := hgf.injective
  have hind : ∀ w z, TC.stine (decKrausExact d₀) w z = if f z = w then 1 else 0 := by
    rintro ⟨y, c⟩ ⟨p, a⟩
    simp only [TC.stine_apply, decKrausExact, Matrix.of_apply, f, Prod.mk.injEq, sub_eq_iff_eq_add]
    by_cases hy : selExactEquiv d₀ a = y
    · subst hy; simp
    · simp [hy]
  ext z z'
  rw [Matrix.mul_apply, Finset.sum_eq_single (f z)]
  · rw [Matrix.conjTranspose_apply, hind, hind, if_pos rfl, star_one, one_mul, Matrix.one_apply]
    by_cases h : z = z'
    · subst h; simp
    · rw [if_neg h, if_neg (fun h' => h (hinj h').symm)]
  · intro w _ hw
    rw [Matrix.conjTranspose_apply, hind, if_neg (Ne.symm hw), star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Exact `2d₀` decoder channel `Fin 2 × Fin (2 * d₀) → Fin 2 × Fin d₀`. -/
def decChExact (d₀ : ℕ) : Channel (Fin 2 × Fin (2 * d₀)) (Fin 2 × Fin d₀) :=
  krausChannel (decKrausExact d₀) (decKrausExact_complete d₀)

/-- **v2 Lemma 18, role (c) (exact `2d₀` case)**:
`decChExact d₀ ∘ SW₊[E, E] ∘ encChExact d₀ = SW[A, B]` for `E = selectorKrausExact d₀ A B`. -/
theorem selector_switch_identity_exact (d₀ : ℕ)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (decChExact d₀).comp
        ((plusSwitchChannel (selectorKrausExact d₀ A B) (selectorKrausExact d₀ A B)
            (selectorKrausExact_complete d₀ A B hA hB)
            (selectorKrausExact_complete d₀ A B hA hB)).comp
          (encChExact d₀)) =
      fullSwitchChannel A B hA hB := by
  refine TC.channel_ext (LinearMap.ext fun X => ?_)
  simp only [TC.channel_comp_map, LinearMap.comp_apply]
  have henc : (encChExact d₀).map X =
      Matrix.reindex (selExactSumEquiv d₀).symm (selExactSumEquiv d₀).symm
        (Matrix.reindex (LC.sumEquiv d₀) (LC.sumEquiv d₀) X) := by
    rw [encChExact, TC.isoChannel_apply]
    ext a b
    obtain ⟨p, rfl⟩ := (selExactEquiv d₀).symm.surjective a
    obtain ⟨q, rfl⟩ := (selExactEquiv d₀).symm.surjective b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, selExactSumEquiv,
      Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [Matrix.mul_apply]
    have hmul : ∀ r, (encIsoExact d₀ * X) ((selExactEquiv d₀).symm p) r = X p r := by
      intro r
      rw [Matrix.mul_apply]
      simp [encIsoExact]
    simp_rw [hmul]
    simp [Matrix.conjTranspose_apply, encIsoExact]
  have hplus :
      (plusSwitchChannel (selectorKrausExact d₀ A B) (selectorKrausExact d₀ A B)
          (selectorKrausExact_complete d₀ A B hA hB)
          (selectorKrausExact_complete d₀ A B hA hB)).map ((encChExact d₀).map X) =
        Matrix.reindex (LC.sumEquiv (2 * d₀)).symm (LC.sumEquiv (2 * d₀)).symm
          (Matrix.reindex ((selExactSumEquiv d₀).symm.sumCongr (selExactSumEquiv d₀).symm)
            ((selExactSumEquiv d₀).symm.sumCongr (selExactSumEquiv d₀).symm)
            (fullSwitch (selectorKraus A B) (selectorKraus A B)
              (ICO.SwitchObservable.plusTarget
                (Matrix.reindex (LC.sumEquiv d₀) (LC.sumEquiv d₀) X)))) := by
    rw [henc, LC.plusSwitch_reindex, LC.plusTarget_reindex_target, ← LC.fullSwitch_reindex_target]
    rfl
  have hdec : ∀ Z : Matrix ((Fin d₀ ⊕ Fin d₀) ⊕ (Fin d₀ ⊕ Fin d₀))
      ((Fin d₀ ⊕ Fin d₀) ⊕ (Fin d₀ ⊕ Fin d₀)) ℂ,
      (decChExact d₀).map
        (Matrix.reindex (LC.sumEquiv (2 * d₀)).symm (LC.sumEquiv (2 * d₀)).symm
          (Matrix.reindex ((selExactSumEquiv d₀).symm.sumCongr (selExactSumEquiv d₀).symm)
            ((selExactSumEquiv d₀).symm.sumCongr (selExactSumEquiv d₀).symm) Z)) =
        Matrix.reindex (LC.sumEquiv d₀).symm (LC.sumEquiv d₀).symm (selectorDecode Z) := by
    intro Z
    let Y : CMatrix (Fin 2 × Fin (2 * d₀)) :=
      Matrix.reindex (LC.sumEquiv (2 * d₀)).symm (LC.sumEquiv (2 * d₀)).symm
        (Matrix.reindex ((selExactSumEquiv d₀).symm.sumCongr (selExactSumEquiv d₀).symm)
          ((selExactSumEquiv d₀).symm.sumCongr (selExactSumEquiv d₀).symm) Z)
    have hK_inl : ∀ (c : Fin 2) (y y' : Fin 2 × Fin d₀),
        (decKrausExact d₀ c * Y * (decKrausExact d₀ c)ᴴ) y y' =
          Y (c + y.1, (selExactEquiv d₀).symm y) (c + y'.1, (selExactEquiv d₀).symm y') := by
      intro c y y'
      have heq : ∀ (w : Fin 2 × Fin d₀) (z : Fin 2 × Fin (2 * d₀)),
          decKrausExact d₀ c w z =
            if z = (c + w.1, (selExactEquiv d₀).symm w) then 1 else 0 := by
        intro w z
        rw [decKrausExact, Matrix.of_apply]
        refine if_congr ?_ rfl rfl
        constructor
        · rintro ⟨h1, h2⟩
          exact Prod.ext h2 (by rw [← h1, Equiv.symm_apply_apply])
        · rintro rfl
          exact ⟨by simp, rfl⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, heq]
      have hst : ∀ p : Prop, [Decidable p] → star (if p then (1 : ℂ) else 0) = if p then 1 else 0 :=
        fun p _ => by split_ifs <;> simp
      simp only [hst, boole_mul, mul_boole, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [decChExact, TC.krausChannel_map, TC.ofKraus_apply]
    ext ⟨y1, y2⟩ ⟨y1', y2'⟩
    rw [Matrix.sum_apply, Fin.sum_univ_two, hK_inl, hK_inl]
    have hYapply : ∀ z z' : Fin 2 × Fin (2 * d₀), Y z z' =
        Z (Sum.map (selExactSumEquiv d₀) (selExactSumEquiv d₀) (LC.sumEquiv (2 * d₀) z))
          (Sum.map (selExactSumEquiv d₀) (selExactSumEquiv d₀) (LC.sumEquiv (2 * d₀) z')) :=
      fun _ _ => rfl
    rw [hYapply, hYapply]
    have hτ : ∀ p : Fin 2 × Fin d₀,
        selExactSumEquiv d₀ ((selExactEquiv d₀).symm p) = LC.sumEquiv d₀ p :=
      fun p => by simp [selExactSumEquiv]
    have h11 : (1 : Fin 2) + 1 = 0 := rfl
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, selectorDecode,
      Matrix.of_apply, Fintype.sum_bool]
    fin_cases y1 <;> fin_cases y1' <;> simp [xorIndex, h11, hτ] <;> ring
  rw [hplus, hdec, selector_switch, LC.fullSwitch_reindex A B hA hB X]

/-- **v2 Lemma 18 (unified theorem, exact `2d₀` case)**:
exhibits ONE concrete selector channel `E = selectorKrausExact d₀ A B` on `Fin (2 * d₀)`
(with fixed `enc`, `dec`, and 1-query `gadget` independent of `A, B`) satisfying all three
roles simultaneously:
- (a) exact 1-query implementation for every memory `M`,
- (b) mixed-unitary preservation,
- (c) exact encoded switch identity `Dec ∘ SW₊[E, E] ∘ Enc = SW[A, B]`. -/
theorem selector_unified_exact (d₀ : ℕ) :
    ∃ (enc : Channel (Fin 2 × Fin d₀) (Fin (2 * d₀)))
      (dec : Channel (Fin 2 × Fin (2 * d₀)) (Fin 2 × Fin d₀))
      (gadget : ∀ (M : Type) [Fintype M] [DecidableEq M],
        QTree (Fin d₀ × M) (Fin (2 * d₀) × M) 1 (Fin (2 * d₀) × M)),
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : I → CMatrix (Fin d₀)) (B : J → CMatrix (Fin d₀))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        let E := selectorKrausExact d₀ A B
        let hE := selectorKrausExact_complete d₀ A B hA hB
        (∀ (M : Type) [Fintype M] [DecidableEq M],
          (gadget M).channel
              (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
              (ICO.AllChannelDilation.oracleChannel (M := M) B hB) =
            ICO.AllChannelDilation.oracleChannel (M := M) E hE ∧
          TC.boxCalls false (gadget M) ≤ 1 ∧ TC.boxCalls true (gadget M) ≤ 1) ∧
        (TD.IsMixedUnitary (MatrixMap.ofKraus A) →
          TD.IsMixedUnitary (MatrixMap.ofKraus B) →
          TD.IsMixedUnitary (MatrixMap.ofKraus E)) ∧
        (dec.comp ((plusSwitchChannel E E hE hE).comp enc) = fullSwitchChannel A B hA hB) := by
  refine ⟨encChExact d₀, decChExact d₀, fun M _ _ => selectorGadgetExact d₀ M, ?_⟩
  intro I J _ _ _ _ A B hA hB
  exact ⟨fun M _ _ => selector_one_query_exact d₀ M A B hA hB,
    selector_isMixedUnitary_exact d₀ A B,
    selector_switch_identity_exact d₀ A B hA hB⟩

/-- Channel-level selector `V2.Box d₀ → V2.Box d₀ → V2.Box d` (`2 * d₀ ≤ d`), built from
QIT's canonical Kraus representation and proven independent of Kraus representatives. -/
def selectorBoxGen (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) (A B : Box d₀) : Box d :=
  selectorChannelGen d₀ d hd A.kraus B.kraus
    (TC.kraus_complete_of_channel A) (TC.kraus_complete_of_channel B)

/-- **v2 Lemma 18 (channel-level `V2.Box` unified statement)**:
for ANY `A, B : Box d₀`, the single channel `E = selectorBoxGen d₀ d hd A B : Box d`
simultaneously satisfies:
- (a) `(selectorGadgetGen ...).channel (A ⊗ id_M) (B ⊗ id_M) = E ⊗ id_M` (budget 1),
- (b) `MixedPair A B → TD.IsMixedUnitary E.map`,
- (c) `dec ∘ plusSwitch(E, E) ∘ enc = channelSwitch A B`. -/
theorem selector_unified_channel (d₀ d : ℕ) (hd : 2 * d₀ ≤ d) [NeZero d₀]
    (A B : Box d₀) :
    let E : Box d := selectorBoxGen d₀ d hd A B
    (∀ (M : Type) [Fintype M] [DecidableEq M],
      (selectorGadgetGen d₀ d hd M).channel
          (A.prod (Channel.idChannel M)) (B.prod (Channel.idChannel M)) =
        E.prod (Channel.idChannel M) ∧
      TC.boxCalls false (selectorGadgetGen d₀ d hd M) ≤ 1 ∧
      TC.boxCalls true (selectorGadgetGen d₀ d hd M) ≤ 1) ∧
    (MixedPair A B → TD.IsMixedUnitary E.map) ∧
    ((decChGen d₀ d hd).comp
        ((plusSwitchChannel E.kraus E.kraus
            (TC.kraus_complete_of_channel E) (TC.kraus_complete_of_channel E)).comp
          (encChGen d₀ d hd)) =
      channelSwitch A B) := by
  dsimp only
  let hA := TC.kraus_complete_of_channel A
  let hB := TC.kraus_complete_of_channel B
  let E := selectorBoxGen d₀ d hd A B
  have hE_eq : E.map = MatrixMap.ofKraus (selectorKrausGen d₀ d hd A.kraus B.kraus) := rfl
  refine ⟨fun M _ _ => ?_, ?_, ?_⟩
  · have h1 := selector_one_query_gen d₀ d hd M A.kraus B.kraus hA hB
    have hAM : A.prod (Channel.idChannel M) =
        ICO.AllChannelDilation.oracleChannel (M := M) A.kraus hA :=
      TC.channel_ext (TC.prod_id_map_ofKraus M A.map_eq_ofKraus)
    have hBM : B.prod (Channel.idChannel M) =
        ICO.AllChannelDilation.oracleChannel (M := M) B.kraus hB :=
      TC.channel_ext (TC.prod_id_map_ofKraus M B.map_eq_ofKraus)
    have hEM : E.prod (Channel.idChannel M) =
        ICO.AllChannelDilation.oracleChannel (M := M)
          (selectorKrausGen d₀ d hd A.kraus B.kraus)
          (selectorKrausGen_complete d₀ d hd A.kraus B.kraus hA hB) :=
      TC.channel_ext (TC.prod_id_map_ofKraus M hE_eq)
    rw [hAM, hBM, hEM]
    exact h1
  · rintro ⟨hmA, hmB⟩
    rw [A.map_eq_ofKraus] at hmA
    rw [B.map_eq_ofKraus] at hmB
    rw [hE_eq]
    exact selector_isMixedUnitary_gen d₀ d hd A.kraus B.kraus hmA hmB
  · have hplus_eq :
        plusSwitchChannel E.kraus E.kraus
          (TC.kraus_complete_of_channel E) (TC.kraus_complete_of_channel E) =
        plusSwitchChannel (selectorKrausGen d₀ d hd A.kraus B.kraus)
          (selectorKrausGen d₀ d hd A.kraus B.kraus)
          (selectorKrausGen_complete d₀ d hd A.kraus B.kraus hA hB)
          (selectorKrausGen_complete d₀ d hd A.kraus B.kraus hA hB) := by
      refine TC.channel_ext (LinearMap.ext fun X => ?_)
      rw [LC.plusSwitch_reindex, LC.plusSwitch_reindex]
      have hmap_eq : MatrixMap.ofKraus E.kraus =
          MatrixMap.ofKraus (selectorKrausGen d₀ d hd A.kraus B.kraus) :=
        E.map_eq_ofKraus.symm.trans hE_eq
      rw [fullSwitch_congr E.kraus (selectorKrausGen d₀ d hd A.kraus B.kraus)
        E.kraus (selectorKrausGen d₀ d hd A.kraus B.kraus) hmap_eq hmap_eq]
    rw [hplus_eq]
    exact selector_switch_identity_gen d₀ d hd A.kraus B.kraus hA hB

end Lemma18

end
end Indefinite.V2
