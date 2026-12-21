import QIT.Symmetry.UnitaryTwirl
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Module

/-!
# Finite weighted complex projective 3-designs: existence and third moment

First part of the module `LAppDesign`. Consumers import `Indefinite.LAppDesign` only, which
imports this file.

**Paper.** Appendix E (`app:sampling`), Subsection `app:record`: on heads, "measure `u, v`
separately using the Haar POVM `n|g⟩⟨g| dg` and store the estimate `X_g = (n+1)|g⟩⟨g| - I`".
Subsection `app:counts` uses only the Haar second and third moments of this POVM.

**Plan.** lower-bound appendix outline:
* §5.1, module `LAppDesign`;
* §2.D, decision (D-a), and flag FL35;
* Part 3, external results E2 and E8.

Tier C outline: Part 5.6 (`LAppDesign`) and Part 6, rows X8 and X10.

**Decision (D-a).** The continuous Haar POVM is replaced by a finite weighted complex
projective 3-design `{wₖ, gₖ}`:
`∑ₖ wₖ (|gₖ⟩⟨gₖ|)^{⊗3} = ∫ (|g⟩⟨g|)^{⊗3} dg = Π_sym^{(3)} / C(n+2, 3)`, where `n = card ι`.
Every identity used later is a moment of degree at most three or a pointwise bound, so the
paper's arguments are unchanged. The sample records stay finite.

## Main declarations

* `Design.tpow P m`: the tensor power `P^{⊗m}` on QIT's recursive `TensorPower ι m`. The first
  factor is outermost, as in `QIT.unitaryTensorPowerMatrix` (`Design.tpow_unitary`).
* `Design ι`: a finite weighted 3-design on `ℂ^ι` (unit vectors `g k`, weights `w k ≥ 0`).
* `haar_tpow_proj`: the unitary twirl of `(|e⟩⟨e|)^{⊗m}` is `Π_sym^{(m)} / C(m+n-1, m)`
  (Harrow, Prop. 6).
* `exists_weighted_design` (FL35) and the instance `Nonempty (Design ι)`.
* `Design.moment3`: the third moment in trace form. Every moment identity of `LAppDesign`
  comes from it.

## Conventions

* Vectors are functions `ι → ℂ`.
* `|g⟩⟨g|` is `vecMulVec g (star g)`.
* `⟨g|A|g⟩` is `star g ⬝ᵥ (A *ᵥ g)`.
* `unitaryTwirl` is a Bochner integral for the scoped `Matrix.Norms.L2Operator` norm, which is
  open in this file.
-/

open scoped ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

section TensorPower

variable {ι : Type*} [DecidableEq ι]

/-- The tensor power `P^{⊗m}` on QIT's recursive tensor power. Here
`TensorPower ι (m + 1) = ι × TensorPower ι m` and `TensorPower ι 0 = PUnit`. The first factor
is outermost, the convention of `QIT.unitaryTensorPowerMatrix` (`Design.tpow_unitary`). -/
def Design.tpow (P : CMatrix ι) : (m : ℕ) → CMatrix (QIT.TensorPower ι m)
  | 0 => 1
  | m + 1 => Matrix.kronecker P (Design.tpow P m)

@[simp]
theorem Design.tpow_zero (P : CMatrix ι) : Design.tpow P 0 = 1 := rfl

theorem Design.tpow_succ (P : CMatrix ι) (m : ℕ) :
    Design.tpow P (m + 1) = Matrix.kronecker P (Design.tpow P m) := rfl

/-- QIT's tensor power of a unitary is `Design.tpow` of its matrix. -/
theorem Design.tpow_unitary [Fintype ι] (U : Matrix.unitaryGroup ι ℂ) :
    ∀ m : ℕ, (unitaryTensorPowerMatrix U m : CMatrix (QIT.TensorPower ι m)) =
      Design.tpow (U : CMatrix ι) m
  | 0 => rfl
  | m + 1 => by
    rw [Design.tpow_succ, ← Design.tpow_unitary U m]
    rfl

end TensorPower

/-- A **finite weighted complex projective 3-design** on `ℂ^ι` (decision (D-a), FL35; master
plan X10).

It consists of unit vectors `g k` and weights `w k ≥ 0`, `k : Fin K`, whose weighted third
moment equals the Haar third moment:
`∑ₖ wₖ (|gₖ⟩⟨gₖ|)^{⊗3} = ∫ (|g⟩⟨g|)^{⊗3} dg = Π_sym^{(3)} / C(n+2, 3)`, with `n = card ι`.

It replaces the Haar POVM `n|g⟩⟨g| dg` of the paper (Appendix E, `app:record`). The POVM
elements are `n wₖ |gₖ⟩⟨gₖ|` (`Design.povm` in `LAppDesign`). The moment identities used later
are `Design.moment3` (below) and its consequences in `LAppDesign`.

Every field is a fact about the family. Nothing requires `ι` to be nonempty. When `ι` is
nonempty, the weights sum to one (`Design.sum_w`). -/
structure Design (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The number of design points. -/
  K : ℕ
  /-- The weights `w k`. -/
  w : Fin K → ℝ
  /-- The design points `g k`. -/
  g : Fin K → ι → ℂ
  /-- The weights are nonnegative. -/
  w_nonneg : ∀ k, 0 ≤ w k
  /-- The design points are unit vectors. -/
  g_unit : ∀ k, star (g k) ⬝ᵥ g k = 1
  /-- The weighted third moment is `Π_sym^{(3)} / C(n+2, 3)` (FL35). -/
  third_moment : ∑ k, (w k : ℂ) • Design.tpow (vecMulVec (g k) (star (g k))) 3 =
    ((Nat.choose (Fintype.card ι + 2) 3 : ℂ))⁻¹ • symmetricProjectionMatrix (a := ι) 3

/-! ### Auxiliary lemmas (namespace `LAppDesignAux`) -/

namespace LAppDesignAux

section TPow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The tensor power vector `e^{⊗m}` on `TensorPower ι m`. -/
def vpow (e : ι → ℂ) (m : ℕ) (x : QIT.TensorPower ι m) : ℂ :=
  ∏ i : Fin m, e (tensorPowerEquiv m x i)

theorem vpow_zero (e : ι → ℂ) (x : QIT.TensorPower ι 0) : vpow e 0 x = 1 := by
  simp [vpow]

theorem vpow_succ (e : ι → ℂ) (m : ℕ) (a : ι) (xs : QIT.TensorPower ι m) :
    vpow e (m + 1) (a, xs) = e a * vpow e m xs := by
  simp only [vpow, Fin.prod_univ_succ, tensorPowerEquiv_succ_zero, tensorPowerEquiv_succ_succ]

theorem vpow_perm (e : ι → ℂ) (m : ℕ) (σ : Equiv.Perm (Fin m)) (x : QIT.TensorPower ι m) :
    vpow e m (permEquiv (a := ι) m σ x) = vpow e m x := by
  simp only [vpow, tensorPowerEquiv_permEquiv]
  exact Equiv.prod_comp σ⁻¹ (fun i => e (tensorPowerEquiv m x i))

theorem vpow_mem_symm (e : ι → ℂ) (m : ℕ) : vpow e m ∈ symmetricSubspace (a := ι) m := by
  show ∀ σ : Equiv.Perm (Fin m), vpow e m ∘ permEquiv (a := ι) m σ = vpow e m
  intro σ
  funext x
  exact vpow_perm e m σ x

theorem vpow_dot (e : ι → ℂ) : ∀ m : ℕ, star (vpow e m) ⬝ᵥ vpow e m = (star e ⬝ᵥ e) ^ m
  | 0 => by
    rw [pow_zero]
    simp [dotProduct, vpow_zero, QIT.tensorPower_card]
  | m + 1 => by
    show ∑ x : ι × QIT.TensorPower ι m, star (vpow e (m + 1) x) * vpow e (m + 1) x = _
    rw [Fintype.sum_prod_type, pow_succ', ← vpow_dot e m]
    simp only [vpow_succ, star_mul']
    rw [dotProduct, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xs _ => ?_
    simp only [Pi.star_apply]
    ring

theorem tpow_vecMulVec (e : ι → ℂ) : ∀ m : ℕ,
    Design.tpow (vecMulVec e (star e)) m = vecMulVec (vpow e m) (star (vpow e m))
  | 0 => by
    ext x y
    have hxy : x = y := Subsingleton.elim (α := PUnit) x y
    subst hxy
    simp [vpow_zero, Matrix.vecMulVec_apply]
  | m + 1 => by
    rw [Design.tpow_succ, tpow_vecMulVec e m]
    refine Matrix.ext fun (x : ι × QIT.TensorPower ι m) (y : ι × QIT.TensorPower ι m) => ?_
    obtain ⟨a, xs⟩ := x
    obtain ⟨b, ys⟩ := y
    simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, vpow_succ,
      Pi.star_apply, star_mul']
    ring

theorem tpow_mul (M N : CMatrix ι) :
    ∀ m : ℕ, Design.tpow M m * Design.tpow N m = Design.tpow (M * N) m
  | 0 => by simp
  | m + 1 => by
    show Matrix.kroneckerMap (· * ·) M (Design.tpow M m) *
        Matrix.kroneckerMap (· * ·) N (Design.tpow N m) =
      Matrix.kroneckerMap (· * ·) (M * N) (Design.tpow (M * N) m)
    rw [← tpow_mul M N m]
    exact (Matrix.mul_kronecker_mul M N (Design.tpow M m) (Design.tpow N m)).symm

theorem tpow_conjTranspose (M : CMatrix ι) :
    ∀ m : ℕ, (Design.tpow M m)ᴴ = Design.tpow Mᴴ m
  | 0 => by simp
  | m + 1 => by
    show (Matrix.kroneckerMap (· * ·) M (Design.tpow M m))ᴴ =
      Matrix.kroneckerMap (· * ·) Mᴴ (Design.tpow Mᴴ m)
    rw [← tpow_conjTranspose M m]
    exact Matrix.conjTranspose_kronecker M (Design.tpow M m)

theorem tpow_transpose (M : CMatrix ι) :
    ∀ m : ℕ, (Design.tpow M m)ᵀ = Design.tpow Mᵀ m
  | 0 => by simp
  | m + 1 => by
    show (Matrix.kroneckerMap (· * ·) M (Design.tpow M m))ᵀ =
      Matrix.kroneckerMap (· * ·) Mᵀ (Design.tpow Mᵀ m)
    rw [← tpow_transpose M m]
    exact (Matrix.kroneckerMap_transpose _ M (Design.tpow M m)).symm

/-- The twirl integrand of `(|e⟩⟨e|)^{⊗m}` at `U` is `(|Ue⟩⟨Ue|)^{⊗m}`. -/
theorem integrand_eq (U : Matrix.unitaryGroup ι ℂ) (e : ι → ℂ) (m : ℕ) :
    unitaryTwirlIntegrand m (Design.tpow (vecMulVec e (star e)) m) U =
      Design.tpow (vecMulVec ((U : CMatrix ι) *ᵥ e) (star ((U : CMatrix ι) *ᵥ e))) m := by
  rw [unitaryTwirlIntegrand, Design.tpow_unitary, Matrix.star_eq_conjTranspose,
    tpow_conjTranspose, tpow_mul, tpow_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.star_mulVec]

/-- A unitary maps unit vectors to unit vectors. -/
theorem unit_mulVec (U : Matrix.unitaryGroup ι ℂ) {e : ι → ℂ} (he : star e ⬝ᵥ e = 1) :
    star ((U : CMatrix ι) *ᵥ e) ⬝ᵥ ((U : CMatrix ι) *ᵥ e) = 1 := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.star_eq_conjTranspose, Matrix.UnitaryGroup.star_mul_self, Matrix.vecMul_one, he]

end TPow

section Compact

/-- Carathéodory with a uniform bound on the number of points. -/
theorem exists_fin_convex_comb {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {x : E} (hx : x ∈ convexHull ℝ S) :
    ∃ k, k ≤ Module.finrank ℝ E + 1 ∧ ∃ (w : Fin k → ℝ) (z : Fin k → E),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ S) ∧ ∑ i, w i • z i = x := by
  obtain ⟨ι', _, z, w, hzS, hai, hw0, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card ι' ≤ Module.finrank ℝ E + 1 :=
    (AffineIndependent.card_le_finrank_succ hai).trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  let e := Fintype.equivFin ι'
  refine ⟨Fintype.card ι', hcard, fun i => w (e.symm i), fun i => z (e.symm i),
    fun i => (hw0 _).le, ?_, fun i => hzS ⟨_, rfl⟩, ?_⟩
  · rw [← hw1]; exact Equiv.sum_comp e.symm w
  · rw [← hwz]; exact Equiv.sum_comp e.symm (fun j => w j • z j)

/-- In a finite-dimensional real normed space the convex hull of a compact set is compact. -/
theorem isCompact_convexHull_of_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  set D := Module.finrank ℝ E
  let F : (k : ℕ) → (Fin k → ℝ) × (Fin k → E) → E := fun k p => ∑ i, p.1 i • p.2 i
  have hF : ∀ k, Continuous (F k) := fun k =>
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  have hK : IsCompact (⋃ k ∈ Finset.range (D + 2),
      F k '' (stdSimplex ℝ (Fin k) ×ˢ Set.univ.pi (fun _ : Fin k => S))) :=
    (Finset.range (D + 2)).isCompact_biUnion fun k _ =>
      ((isCompact_stdSimplex ℝ (Fin k)).prod (isCompact_univ_pi fun _ => hS)).image (hF k)
  convert hK using 1
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨k, hk, w, z, hw0, hw1, hz, rfl⟩ := exists_fin_convex_comb hx
    simp only [Set.mem_iUnion]
    exact ⟨k, Finset.mem_range.2 (by omega), ⟨(w, z), ⟨⟨hw0, hw1⟩, fun i _ => hz i⟩, rfl⟩⟩
  · intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨k, _, ⟨w, z⟩, ⟨hw, hz⟩, rfl⟩ := hx
    exact (convex_convexHull ℝ S).sum_mem (fun i _ => hw.1 i) hw.2
      fun i _ => subset_convexHull ℝ S (hz i (Set.mem_univ i))

/-- The twirl of `A` lies in the convex hull of the values of its integrand. -/
theorem twirl_mem {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : CMatrix (QIT.TensorPower ι 3)) :
    unitaryTwirl 3 A ∈ convexHull ℝ (Set.range (unitaryTwirlIntegrand (a := ι) 3 A)) := by
  have hS : IsCompact (Set.range (unitaryTwirlIntegrand (a := ι) 3 A)) :=
    isCompact_range (unitaryTwirl_integrand_continuous 3 A)
  have hc := isCompact_convexHull_of_isCompact hS
  exact Convex.integral_mem (convex_convexHull ℝ _) hc.isClosed
    (MeasureTheory.ae_of_all _ fun U => subset_convexHull ℝ _ ⟨U, rfl⟩)
    (unitaryTwirl_integrand_integrable 3 A)

end Compact

section Proj

/-- A positive semidefinite `X` with `X P = c P` and `Tr X = c Tr P`, for an orthogonal
projection `P` and a real `c`, equals `c P`. -/
theorem eq_smul_of_mul_proj {n : Type*} [Fintype n] [DecidableEq n] {X P : CMatrix n} {c : ℂ}
    (hX : X.PosSemidef) (hPh : Pᴴ = P) (hPP : P * P = P) (hc : star c = c)
    (hXP : X * P = c • P) (htr : X.trace = c * P.trace) : X = c • P := by
  have hPX : P * X = c • P := by
    have h := congrArg Matrix.conjTranspose hXP
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hX.isHermitian.eq, hPh, hc] at h
  have hQh : (1 - P)ᴴ = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have hQXQ : (1 - P) * X * (1 - P) = X - c • P := by
    rw [Matrix.sub_mul, Matrix.one_mul, hPX, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hXP,
      Matrix.smul_mul, hPP, sub_self, sub_zero]
  have hpsd : (X - c • P).PosSemidef := by
    have h := hX.conjTranspose_mul_mul_same (1 - P)
    rwa [hQh, hQXQ] at h
  have htr0 : (X - c • P).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_smul, htr, smul_eq_mul, sub_self]
  exact sub_eq_zero.1 ((hpsd.trace_eq_zero_iff).1 htr0)

end Proj

section Moment3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_T3 {M : Type*} [AddCommMonoid M] (f : QIT.TensorPower ι 3 → M) :
    ∑ x, f x = ∑ a : ι, ∑ b : ι, ∑ c : ι, f (a, (b, (c, PUnit.unit))) := by
  show ∑ x : ι × (ι × (ι × PUnit)), f x = _
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  rfl

/-- `A ⊗ B ⊗ C` on `TensorPower ι 3`. -/
def K3 (A B C : CMatrix ι) : CMatrix (QIT.TensorPower ι 3) :=
  Matrix.kronecker A (Matrix.kronecker B (Matrix.kronecker C (1 : CMatrix (QIT.TensorPower ι 0))))

theorem K3_apply (A B C : CMatrix ι) (a b c a' b' c' : ι) :
    K3 A B C (a, (b, (c, PUnit.unit))) (a', (b', (c', PUnit.unit))) =
      A a a' * B b b' * C c c' := by
  show A a a' * (B b b' * (C c c' * (1 : Matrix PUnit PUnit ℂ) PUnit.unit PUnit.unit)) = _
  simp [mul_assoc]

theorem perm_one (a b c : ι) :
    permEquiv (a := ι) 3 1 (a, (b, (c, PUnit.unit))) = (a, (b, (c, PUnit.unit))) := rfl

theorem perm_s01 (a b c : ι) :
    permEquiv (a := ι) 3 (Equiv.swap 0 1) (a, (b, (c, PUnit.unit))) =
      (b, (a, (c, PUnit.unit))) := rfl

theorem perm_s02 (a b c : ι) :
    permEquiv (a := ι) 3 (Equiv.swap 0 2) (a, (b, (c, PUnit.unit))) =
      (c, (b, (a, PUnit.unit))) := rfl

theorem perm_s12 (a b c : ι) :
    permEquiv (a := ι) 3 (Equiv.swap 1 2) (a, (b, (c, PUnit.unit))) =
      (a, (c, (b, PUnit.unit))) := rfl

theorem perm_c1 (a b c : ι) :
    permEquiv (a := ι) 3 (Equiv.swap 0 1 * Equiv.swap 0 2) (a, (b, (c, PUnit.unit))) =
      (b, (c, (a, PUnit.unit))) := rfl

theorem perm_c2 (a b c : ι) :
    permEquiv (a := ι) 3 (Equiv.swap 0 2 * Equiv.swap 0 1) (a, (b, (c, PUnit.unit))) =
      (c, (a, (b, PUnit.unit))) := rfl

theorem sum_perm3 (F : Equiv.Perm (Fin 3) → ℂ) :
    ∑ σ, F σ = F 1 + F (Equiv.swap 0 1) + F (Equiv.swap 0 2) + F (Equiv.swap 1 2) +
      F (Equiv.swap 0 1 * Equiv.swap 0 2) + F (Equiv.swap 0 2 * Equiv.swap 0 1) := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1, Equiv.swap 0 2,
      Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 0 1} := by
    decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

theorem symProj_apply (n : ℕ) (x y : QIT.TensorPower ι n) :
    symmetricProjectionMatrix (a := ι) n x y =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℂ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), if permEquiv (a := ι) n σ x = y then 1 else 0 := by
  rfl

/-- `Π_sym` has real entries, so it is symmetric. -/
theorem symProj_transpose (n : ℕ) :
    (symmetricProjectionMatrix (a := ι) n)ᵀ = symmetricProjectionMatrix (a := ι) n := by
  ext x y
  have h := congrFun (congrFun (symmetricProjectionMatrix_conjTranspose (a := ι) n) x) y
  rw [Matrix.conjTranspose_apply] at h
  rw [Matrix.transpose_apply, ← h, symProj_apply]
  simp only [star_mul', star_inv₀, star_natCast, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> simp

theorem trace_symProj_mul (K : CMatrix (QIT.TensorPower ι 3)) :
    (symmetricProjectionMatrix (a := ι) 3 * K).trace =
      (6 : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin 3), ∑ x, K (permEquiv (a := ι) 3 σ x) x := by
  have hcard : ((Fintype.card (Equiv.Perm (Fin 3)) : ℕ) : ℂ) = 6 := by
    have h6 : Nat.factorial 3 = 6 := rfl
    rw [Fintype.card_perm, Fintype.card_fin, h6]
    norm_num
  have hrow : ∀ x : QIT.TensorPower ι 3,
      ∑ y, symmetricProjectionMatrix (a := ι) 3 x y * K y x =
        (6 : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin 3), K (permEquiv (a := ι) 3 σ x) x := by
    intro x
    calc ∑ y, symmetricProjectionMatrix (a := ι) 3 x y * K y x
        = ∑ y, (6 : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin 3),
            (if permEquiv (a := ι) 3 σ x = y then K y x else 0) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [symProj_apply, hcard, mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun σ _ => ?_
          split_ifs <;> simp
      _ = (6 : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin 3), ∑ y,
            (if permEquiv (a := ι) 3 σ x = y then K y x else 0) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (6 : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin 3), K (permEquiv (a := ι) 3 σ x) x := by
          congr 1
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp
  have h1 : (symmetricProjectionMatrix (a := ι) 3 * K).trace =
      ∑ x, ∑ y, symmetricProjectionMatrix (a := ι) 3 x y * K y x := rfl
  rw [h1]
  simp only [hrow]
  rw [← Finset.mul_sum, Finset.sum_comm]

/-- `⟨g|A|g⟩ = Tr(|g⟩⟨g| A)`. -/
theorem quad_eq_trace (g : ι → ℂ) (A : CMatrix ι) :
    star g ⬝ᵥ (A *ᵥ g) = (vecMulVec g (star g) * A).trace := by
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, Matrix.dotProduct_mulVec]
  exact dotProduct_comm _ _

theorem trace_tpow3_mul_K3 (P A B C : CMatrix ι) :
    (Design.tpow P 3 * K3 A B C).trace = (P * A).trace * (P * B).trace * (P * C).trace := by
  have e : (Design.tpow P 3 * K3 A B C).trace =
      (Matrix.kroneckerMap (· * ·) P (Matrix.kroneckerMap (· * ·) P
          (Matrix.kroneckerMap (· * ·) P (1 : CMatrix (QIT.TensorPower ι 0)))) *
        Matrix.kroneckerMap (· * ·) A (Matrix.kroneckerMap (· * ·) B
          (Matrix.kroneckerMap (· * ·) C (1 : CMatrix (QIT.TensorPower ι 0))))).trace := rfl
  rw [e, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.mul_one,
    Matrix.trace_one, QIT.tensorPower_card, pow_zero, Nat.cast_one, mul_one, mul_assoc]

theorem sum3_mul (f g h : ι → ℂ) :
    (∑ a, f a) * (∑ b, g b) * (∑ c, h c) = ∑ a, ∑ b, ∑ c, f a * g b * h c := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

theorem sum2_mul_sum (F : ι → ι → ℂ) (h : ι → ℂ) :
    (∑ a, ∑ b, F a b) * (∑ c, h c) = ∑ a, ∑ b, ∑ c, F a b * h c := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

theorem tr_mul3 (A B C : CMatrix ι) :
    (A * B * C).trace = ∑ a, ∑ b, ∑ c, A a b * B b c * C c a := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_comm

theorem sum_id (A B C : CMatrix ι) :
    ∑ a, ∑ b, ∑ c, A a a * B b b * C c c = A.trace * B.trace * C.trace :=
  (sum3_mul (fun a => A a a) (fun b => B b b) (fun c => C c c)).symm

theorem sum_s01 (A B C : CMatrix ι) :
    ∑ a, ∑ b, ∑ c, A b a * B a b * C c c = (A * B).trace * C.trace := by
  have e : (A * B).trace * C.trace = (∑ i, ∑ j, A i j * B j i) * ∑ k, C k k := rfl
  rw [e, sum2_mul_sum]
  exact Finset.sum_comm

theorem sum_s02 (A B C : CMatrix ι) :
    ∑ a, ∑ b, ∑ c, A c a * B b b * C a c = (A * C).trace * B.trace := by
  have e : (A * C).trace * B.trace = (∑ i, ∑ j, A i j * C j i) * ∑ k, B k k := rfl
  rw [e, sum2_mul_sum]
  calc ∑ a, ∑ b, ∑ c, A c a * B b b * C a c
      = ∑ a, ∑ c, ∑ b, A c a * B b b * C a c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, A c a * B b b * C a c := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, A c a * C a c * B b b := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => ?_
        ring

theorem sum_s12 (A B C : CMatrix ι) :
    ∑ a, ∑ b, ∑ c, A a a * B c b * C b c = (B * C).trace * A.trace := by
  have e : (B * C).trace * A.trace = (∑ i, ∑ j, B i j * C j i) * ∑ k, A k k := rfl
  rw [e, sum2_mul_sum]
  calc ∑ a, ∑ b, ∑ c, A a a * B c b * C b c
      = ∑ a, ∑ c, ∑ b, A a a * B c b * C b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, A a a * B c b * C b c := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, A a a * B c b * C b c :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, B c b * C b c * A a a := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun a _ => ?_
        ring

theorem sum_c1 (A B C : CMatrix ι) :
    ∑ a, ∑ b, ∑ c, A b a * B c b * C a c = (A * C * B).trace := by
  rw [tr_mul3]
  calc ∑ a, ∑ b, ∑ c, A b a * B c b * C a c
      = ∑ b, ∑ a, ∑ c, A b a * B c b * C a c := Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ c, A b a * C a c * B c b := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun c _ => ?_
        ring

theorem sum_c2 (A B C : CMatrix ι) :
    ∑ a, ∑ b, ∑ c, A c a * B a b * C b c = (A * B * C).trace := by
  rw [tr_mul3]
  calc ∑ a, ∑ b, ∑ c, A c a * B a b * C b c
      = ∑ a, ∑ c, ∑ b, A c a * B a b * C b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, A c a * B a b * C b c := Finset.sum_comm

theorem psum_one (A B C : CMatrix ι) :
    ∑ x, K3 A B C (permEquiv (a := ι) 3 1 x) x = A.trace * B.trace * C.trace := by
  rw [sum_T3, ← sum_id A B C]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [perm_one]
  exact K3_apply A B C a b c a b c

theorem psum_s01 (A B C : CMatrix ι) :
    ∑ x, K3 A B C (permEquiv (a := ι) 3 (Equiv.swap 0 1) x) x = (A * B).trace * C.trace := by
  rw [sum_T3, ← sum_s01 A B C]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [perm_s01]
  exact K3_apply A B C b a c a b c

theorem psum_s02 (A B C : CMatrix ι) :
    ∑ x, K3 A B C (permEquiv (a := ι) 3 (Equiv.swap 0 2) x) x = (A * C).trace * B.trace := by
  rw [sum_T3, ← sum_s02 A B C]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [perm_s02]
  exact K3_apply A B C c b a a b c

theorem psum_s12 (A B C : CMatrix ι) :
    ∑ x, K3 A B C (permEquiv (a := ι) 3 (Equiv.swap 1 2) x) x = (B * C).trace * A.trace := by
  rw [sum_T3, ← sum_s12 A B C]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [perm_s12]
  exact K3_apply A B C a c b a b c

theorem psum_c1 (A B C : CMatrix ι) :
    ∑ x, K3 A B C (permEquiv (a := ι) 3 (Equiv.swap 0 1 * Equiv.swap 0 2) x) x =
      (A * C * B).trace := by
  rw [sum_T3, ← sum_c1 A B C]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [perm_c1]
  exact K3_apply A B C b c a a b c

theorem psum_c2 (A B C : CMatrix ι) :
    ∑ x, K3 A B C (permEquiv (a := ι) 3 (Equiv.swap 0 2 * Equiv.swap 0 1) x) x =
      (A * B * C).trace := by
  rw [sum_T3, ← sum_c2 A B C]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [perm_c2]
  exact K3_apply A B C c a b a b c

theorem perm_sum (A B C : CMatrix ι) :
    ∑ σ : Equiv.Perm (Fin 3), ∑ x, K3 A B C (permEquiv (a := ι) 3 σ x) x =
      A.trace * B.trace * C.trace + (A * B).trace * C.trace + (A * C).trace * B.trace +
        (B * C).trace * A.trace + (A * B * C).trace + (A * C * B).trace := by
  rw [sum_perm3, psum_one, psum_s01, psum_s02, psum_s12, psum_c1, psum_c2]
  ring

theorem choose3_mul_six (n : ℕ) : Nat.choose (n + 2) 3 * 6 = n * (n + 1) * (n + 2) := by
  have h1 : (n + 2) * Nat.choose (n + 1) 2 = Nat.choose (n + 2) 3 * 3 :=
    Nat.add_one_mul_choose_eq (n + 1) 2
  have h2 : (n + 1) * n = Nat.choose (n + 1) 2 * 2 := by
    have := Nat.add_one_mul_choose_eq n 1
    rwa [Nat.choose_one_right] at this
  calc Nat.choose (n + 2) 3 * 6 = (Nat.choose (n + 2) 3 * 3) * 2 := by ring
    _ = (n + 2) * (Nat.choose (n + 1) 2 * 2) := by rw [← h1]; ring
    _ = n * (n + 1) * (n + 2) := by rw [← h2]; ring

end Moment3

end LAppDesignAux

section Existence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Symmetric-subspace resolution over the unit sphere** (Harrow, "The church of the
symmetric subspace", Prop. 6; plan E2, master plan X8):
for a unit vector `e`, `∫ (U|e⟩⟨e|U†)^{⊗m} dU = Π_sym^{(m)} / C(m+n-1, m)`.

Proof route (plan E2: "the Haar integral over unit vectors is the twirl of `(|0⟩⟨0|)^{⊗a}`; use
the QIT lemma directly"):
* `A := (|e⟩⟨e|)^{⊗m}` satisfies `A Π_sym = A`, because `e^{⊗m}` is symmetric;
* `U^{⊗m}` commutes with `Π_sym` (`unitaryTensorPowerMatrix_mul_symmetricProjectionMatrix`), so
  `unitaryTwirl m A = unitaryTwirl m A * Π_sym`;
* QIT `unitaryTwirl_mul_symmetricProjectionMatrix_eq_trace_smul_choose` then gives the claim,
  since `Tr(Π_sym A) = Tr A = 1`. -/
theorem haar_tpow_proj {e : ι → ℂ} (he : star e ⬝ᵥ e = 1) (m : ℕ) :
    unitaryTwirl m (Design.tpow (vecMulVec e (star e)) m) =
      ((Nat.choose (m + Fintype.card ι - 1) m : ℂ))⁻¹ • symmetricProjectionMatrix (a := ι) m := by
  have hCpos : 0 < Nat.choose (m + Fintype.card ι - 1) m := by
    have := Fintype.card_pos (α := ι)
    exact Nat.choose_pos (by omega)
  have hC : ((Nat.choose (m + Fintype.card ι - 1) m : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast hCpos.ne'
  have hvv : LAppDesignAux.vpow e m ⬝ᵥ star (LAppDesignAux.vpow e m) = 1 := by
    rw [dotProduct_comm, LAppDesignAux.vpow_dot, he, one_pow]
  have hPv : (symmetricProjectionMatrix (a := ι) m).mulVec (LAppDesignAux.vpow e m) =
      LAppDesignAux.vpow e m :=
    (mem_symmetric_iff_symmetricProjectionMatrix_mulVec_eq_self m
      (LAppDesignAux.vpow e m)).1 (LAppDesignAux.vpow_mem_symm e m)
  have hPA : (symmetricProjectionMatrix (a := ι) m *
      vecMulVec (LAppDesignAux.vpow e m) (star (LAppDesignAux.vpow e m))).trace = 1 := by
    rw [Matrix.mul_vecMulVec, hPv, Matrix.trace_vecMulVec, hvv]
  have hA : (vecMulVec (LAppDesignAux.vpow e m) (star (LAppDesignAux.vpow e m))).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star _
  have htrA : (vecMulVec (LAppDesignAux.vpow e m) (star (LAppDesignAux.vpow e m))).trace = 1 := by
    rw [Matrix.trace_vecMulVec, hvv]
  rw [LAppDesignAux.tpow_vecMulVec]
  refine LAppDesignAux.eq_smul_of_mul_proj (unitaryTwirl_posSemidef_of_posSemidef m hA)
    (symmetricProjectionMatrix_conjTranspose m) (symmetricProjectionMatrix_idempotent m)
    ?_ ?_ ?_
  · simp
  · rw [unitaryTwirl_mul_symmetricProjectionMatrix_eq_trace_smul_choose, hPA, one_div]
  · rw [unitaryTwirl_trace, htrA, symmetricProjectionMatrix_trace_eq_profile_card,
      tensorPowerProfile_card_eq_choose, inv_mul_cancel₀ hC]

variable (ι) in
/-- **Existence of a finite weighted 3-design** (FL35; plan E8, decision (D-a)).

Proof route:
* By `haar_tpow_proj` with `m = 3`, the Haar third moment `Π_sym^{(3)} / C(n+2, 3)` is the
  integral of `U ↦ (|Ue⟩⟨Ue|)^{⊗3}` against the Haar probability measure.
* This function takes values in the compact set `S = {(|g⟩⟨g|)^{⊗3} : g a unit vector}`.
* In the finite-dimensional real space `CMatrix (TensorPower ι 3)`, `convexHull ℝ S` is compact:
  by Carathéodory it is the image of `stdSimplex × S^{D+1}`. Mathlib has only the finite case
  `Set.Finite.isCompact_convexHull`, so this step needs its own proof.
* Hence `convexHull ℝ S` is closed, and `Convex.integral_mem` puts the integral in it.
* `eq_pos_convex_span_of_mem_convexHull` writes it as a finite convex combination. Reindex the
  combination by `Fin K`. -/
theorem exists_weighted_design :
    ∃ (K : ℕ) (w : Fin K → ℝ) (g : Fin K → ι → ℂ), (∀ k, 0 ≤ w k) ∧
      (∀ k, star (g k) ⬝ᵥ g k = 1) ∧
      ∑ k, (w k : ℂ) • Design.tpow (vecMulVec (g k) (star (g k))) 3 =
        ((Nat.choose (Fintype.card ι + 2) 3 : ℂ))⁻¹ • symmetricProjectionMatrix (a := ι) 3 := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have he : star (Pi.single i₀ (1 : ℂ)) ⬝ᵥ Pi.single i₀ (1 : ℂ) = 1 := by
    simp [dotProduct_single]
  obtain ⟨K, -, w, z, hw0, -, hz, hsum⟩ := LAppDesignAux.exists_fin_convex_comb
    (LAppDesignAux.twirl_mem
      (Design.tpow (vecMulVec (Pi.single i₀ (1 : ℂ)) (star (Pi.single i₀ (1 : ℂ)))) 3))
  have hz' : ∀ i, ∃ U, unitaryTwirlIntegrand 3
      (Design.tpow (vecMulVec (Pi.single i₀ (1 : ℂ)) (star (Pi.single i₀ (1 : ℂ)))) 3) U = z i :=
    hz
  choose U hU using hz'
  refine ⟨K, w, fun k => (U k : CMatrix ι) *ᵥ Pi.single i₀ (1 : ℂ), hw0,
    fun k => LAppDesignAux.unit_mulVec (U k) he, ?_⟩
  have h3 : 3 + Fintype.card ι - 1 = Fintype.card ι + 2 := by omega
  calc ∑ k, (w k : ℂ) • Design.tpow (vecMulVec ((U k : CMatrix ι) *ᵥ Pi.single i₀ (1 : ℂ))
          (star ((U k : CMatrix ι) *ᵥ Pi.single i₀ (1 : ℂ)))) 3
      = ∑ k, w k • z k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hU k, LAppDesignAux.integrand_eq]
        rfl
    _ = unitaryTwirl 3
          (Design.tpow (vecMulVec (Pi.single i₀ (1 : ℂ)) (star (Pi.single i₀ (1 : ℂ)))) 3) :=
        hsum
    _ = _ := by rw [haar_tpow_proj he 3, h3]

/-- A finite weighted 3-design exists on every nonempty `ι` (`exists_weighted_design`). -/
instance Design.instNonempty : Nonempty (Design ι) := by
  obtain ⟨K, w, g, hw, hg, h3⟩ := exists_weighted_design ι
  exact ⟨⟨K, w, g, hw, hg, h3⟩⟩

end Existence

section Moment

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Third moment of a 3-design, trace form.**

For all `A B C`,
`∑ₖ wₖ ⟨A⟩ₖ ⟨B⟩ₖ ⟨C⟩ₖ = (∑_{π ∈ S₃} Tr[(A ⊗ B ⊗ C) P_π]) / (n(n+1)(n+2))`,
with `⟨A⟩ₖ = ⟨gₖ|A|gₖ⟩` and `n = card ι`. The six permutation traces are
`Tr A Tr B Tr C`, `Tr(AB) Tr C`, `Tr(AC) Tr B`, `Tr(BC) Tr A`, `Tr(ABC)` and `Tr(ACB)`.

This is the identity behind plan [H8](3): `6 Π_sym^{(3)} = ∑_π P_π`, `C(n+2, 3) = n(n+1)(n+2)/6`.

Proof route:
* Pair `Design.third_moment` with `A ⊗ B ⊗ C` under the trace.
* On the left, use `Tr[(A ⊗ B ⊗ C)(P ⊗ P ⊗ P)] = Tr(AP) Tr(BP) Tr(CP)` and
  `Tr(A |g⟩⟨g|) = ⟨g|A|g⟩`.
* On the right, use `symmetricProjectionMatrix_eq_perm_average`, and evaluate the six
  permutation matrices of `Fin 3` on `TensorPower ι 3` as triple sums over `ι`.
* The identity holds for every `ι`: if `ι` is empty, both sides are `0`. -/
theorem Design.moment3 (D : Design ι) (A B C : CMatrix ι) :
    ∑ k, (D.w k : ℂ) * ((star (D.g k) ⬝ᵥ (A *ᵥ D.g k)) * (star (D.g k) ⬝ᵥ (B *ᵥ D.g k)) *
        (star (D.g k) ⬝ᵥ (C *ᵥ D.g k))) =
      (A.trace * B.trace * C.trace + (A * B).trace * C.trace + (A * C).trace * B.trace +
          (B * C).trace * A.trace + (A * B * C).trace + (A * C * B).trace) /
        ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) + 1) * ((Fintype.card ι : ℂ) + 2)) := by
  have hL : ∑ k, (D.w k : ℂ) * ((star (D.g k) ⬝ᵥ (A *ᵥ D.g k)) *
        (star (D.g k) ⬝ᵥ (B *ᵥ D.g k)) * (star (D.g k) ⬝ᵥ (C *ᵥ D.g k))) =
      ((∑ k, (D.w k : ℂ) • Design.tpow (vecMulVec (D.g k) (star (D.g k))) 3) *
        LAppDesignAux.K3 A B C).trace := by
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, LAppDesignAux.trace_tpow3_mul_K3, smul_eq_mul,
      LAppDesignAux.quad_eq_trace (D.g k) A, LAppDesignAux.quad_eq_trace (D.g k) B,
      LAppDesignAux.quad_eq_trace (D.g k) C]
  have hch : ((Nat.choose (Fintype.card ι + 2) 3 : ℕ) : ℂ) * 6 =
      (Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) + 1) * ((Fintype.card ι : ℂ) + 2) := by
    exact_mod_cast LAppDesignAux.choose3_mul_six (Fintype.card ι)
  rw [hL, D.third_moment, Matrix.smul_mul, Matrix.trace_smul, LAppDesignAux.trace_symProj_mul,
    LAppDesignAux.perm_sum, smul_eq_mul, div_eq_mul_inv, ← hch, mul_inv]
  ring

end Moment

end

end Indefinite.LApp
