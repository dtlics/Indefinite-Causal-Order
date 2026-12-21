import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proposition 13 blueprint: the final effect `min(Z, 1)` (spectral calculus)

The test ends by measuring the effect `E = f(Z)` with `f = otClamp`, `f(x) = min(max(x,0),1)`,
where `Z` is the number-of-collisions operator.  Everything here is generic: `Z` is a Hermitian
matrix, `σ` a positive semidefinite matrix, and `cfc` is Mathlib's continuous functional
calculus for Hermitian matrices (`Matrix.IsHermitian.cfc_eq`).

The key tool is `otSpectral_weights`: in the eigenbasis of `Z`, `Tr(f(Z) σ) = Σ_i f(λ_i) w_i`
with weights `w_i = (U* σ U)_ii ≥ 0`, `Σ w_i = Tr σ`.  The other statements are scalar
consequences.
-/

open scoped ComplexOrder MatrixOrder
open Matrix

namespace Indefinite
namespace OrdTest

noncomputable section

/-- `f(x) = min(max(x, 0), 1)`. -/
def otClamp (x : ℝ) : ℝ := min (max x 0) 1

/-- `√f`, the measurement operator of the outcome "collision". -/
def otSqrtClamp (x : ℝ) : ℝ := Real.sqrt (otClamp x)

/-- `√(1 - f)`, the measurement operator of the outcome "no collision". -/
def otSqrtCo (x : ℝ) : ℝ := Real.sqrt (1 - otClamp x)

/-- Scalar facts about `f`: values in `[0,1]`, `1`-Lipschitz, `f(x) ≤ x` and `f(x) = min(x,1)`
for `x ≥ 0`. -/
theorem otClamp_props :
    (∀ x, 0 ≤ otClamp x ∧ otClamp x ≤ 1) ∧ (∀ x y, |otClamp x - otClamp y| ≤ |x - y|) ∧
      (∀ x, 0 ≤ x → otClamp x ≤ x) ∧ (∀ x, 0 ≤ x → otClamp x = min x 1) := by
  refine ⟨fun x => ?_, fun x y => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · unfold otClamp
    exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  · unfold otClamp
    calc |min (max x 0) 1 - min (max y 0) 1| ≤ max |max x 0 - max y 0| |(1 : ℝ) - 1| :=
          abs_min_sub_min_le_max _ _ _ _
      _ = |max x 0 - max y 0| := by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
      _ ≤ |x - y| := abs_max_sub_max_le_abs _ _ _
  · unfold otClamp
    exact (min_le_left _ _).trans (max_eq_left hx).le
  · unfold otClamp
    rw [max_eq_left hx]

variable {m : Type} [Fintype m] [DecidableEq m]

/-- Weights of a positive semidefinite `σ` in the orthonormal basis given by the columns of a
unitary `U`: `w_i = (U* σ U)_ii`. -/
private lemma otWeights_aux (U σ : Matrix m m ℂ) (hU : U * star U = 1) (hσ : σ.PosSemidef) :
    ∃ w : m → ℝ, (∀ i, 0 ≤ w i) ∧ trace σ = ((∑ i, w i : ℝ) : ℂ) ∧
      ∀ d : m → ℝ, trace (U * diagonal (fun i => (d i : ℂ)) * star U * σ) =
        ((∑ i, d i * w i : ℝ) : ℂ) := by
  have hS : (star U * σ * U).PosSemidef := by
    have h := hσ.conjTranspose_mul_mul_same U
    simpa only [star_eq_conjTranspose] using h
  have hre : ∀ i, (star U * σ * U) i i = (((star U * σ * U) i i).re : ℂ) := by
    intro i
    have h := Complex.nonneg_iff.mp (hS.diag_nonneg (i := i))
    apply Complex.ext
    · simp only [Complex.ofReal_re]
    · simp only [Complex.ofReal_im]
      exact h.2.symm
  refine ⟨fun i => ((star U * σ * U) i i).re,
    fun i => (Complex.nonneg_iff.mp (hS.diag_nonneg (i := i))).1, ?_, fun d => ?_⟩
  · have h1 : trace σ = trace (star U * σ * U) := by
      rw [trace_mul_comm, ← mul_assoc, hU, one_mul]
    rw [h1, trace, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => hre i
  · have h1 : trace (U * diagonal (fun i => (d i : ℂ)) * star U * σ) =
        trace (star U * σ * U * diagonal (fun i => (d i : ℂ))) := by
      rw [mul_assoc (U * _) (star U) σ, trace_mul_comm, ← mul_assoc]
    rw [h1, trace, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply, mul_diagonal, Complex.ofReal_mul, ← hre i]
    ring

/-- Spectral weights: for `Z` Hermitian and `σ ≥ 0` there are `w_i ≥ 0` with `Tr σ = Σ w_i` and
`Tr(f(Z) σ) = Σ_i f(λ_i) w_i` for every `f`, where `λ_i = hZ.eigenvalues i`
(`w_i = (U* σ U)_ii` for the eigenvector unitary `U`). -/
theorem otSpectral_weights {Z σ : Matrix m m ℂ} (hZ : Z.IsHermitian) (hσ : σ.PosSemidef) :
    ∃ w : m → ℝ, (∀ i, 0 ≤ w i) ∧ trace σ = ((∑ i, w i : ℝ) : ℂ) ∧
      ∀ f : ℝ → ℝ, trace (cfc f Z * σ) = ((∑ i, f (hZ.eigenvalues i) * w i : ℝ) : ℂ) := by
  obtain ⟨w, hw0, htr, hd⟩ := otWeights_aux (hZ.eigenvectorUnitary : Matrix m m ℂ) σ
    (Unitary.coe_mul_star_self _) hσ
  refine ⟨w, hw0, htr, fun f => ?_⟩
  rw [hZ.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  exact hd (fun i => f (hZ.eigenvalues i))

/-- `0 ≤ Tr(f(Z) σ) ≤ Tr σ`, and `Tr(f(Z) σ)` is real. -/
theorem otClampTrace_bounds {Z σ : Matrix m m ℂ} (hZ : Z.IsHermitian) (hσ : σ.PosSemidef) :
    0 ≤ (trace (cfc otClamp Z * σ)).re ∧ (trace (cfc otClamp Z * σ)).re ≤ (trace σ).re ∧
      (trace (cfc otClamp Z * σ)).im = 0 := by
  obtain ⟨w, hw0, htr, hf⟩ := otSpectral_weights hZ hσ
  have h := hf otClamp
  refine ⟨?_, ?_, ?_⟩
  · rw [h, Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (otClamp_props.1 _).1 (hw0 i)
  · rw [h, htr, Complex.ofReal_re, Complex.ofReal_re]
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (hw0 i) (otClamp_props.1 _).2
  · rw [h, Complex.ofReal_im]

/-- `f(Z) ≤ Z` for `Z ≥ 0`, tested against `σ ≥ 0`. -/
theorem otClampTrace_le {Z σ : Matrix m m ℂ} (hZ : Z.PosSemidef) (hσ : σ.PosSemidef) :
    (trace (cfc otClamp Z * σ)).re ≤ (trace (Z * σ)).re := by
  obtain ⟨w, hw0, -, hf⟩ := otSpectral_weights hZ.isHermitian hσ
  have hZ' : IsSelfAdjoint Z := hZ.isHermitian
  have hid := hf (fun x => x)
  rw [cfc_id' ℝ Z hZ'] at hid
  rw [hf otClamp, hid, Complex.ofReal_re, Complex.ofReal_re]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (otClamp_props.2.2.1 _ (hZ.eigenvalues_nonneg i)) (hw0 i)

/-- For a state `σ` and any real `K`,
`|Tr(f(Z) σ) - f(K)| ≤ √(Tr((Z - K)² σ))` (`f` is `1`-Lipschitz, then Cauchy–Schwarz for the
probability weights `w_i`). -/
theorem otClampTrace_lipschitz {Z σ : Matrix m m ℂ} (hZ : Z.IsHermitian) (hσ : σ.PosSemidef)
    (htr : trace σ = 1) (K : ℝ) :
    |(trace (cfc otClamp Z * σ)).re - otClamp K| ≤
      Real.sqrt ((trace ((Z - (K : ℂ) • 1) * (Z - (K : ℂ) • 1) * σ)).re) := by
  obtain ⟨w, hw0, htrw, hf⟩ := otSpectral_weights hZ hσ
  have hw1 : ∑ i, w i = 1 := by
    have h := htrw.symm.trans htr
    exact_mod_cast h
  have hZ' : IsSelfAdjoint Z := hZ
  have hfin : (spectrum ℝ Z).Finite := Matrix.finite_real_spectrum
  have hsq : (Z - (K : ℂ) • 1) * (Z - (K : ℂ) • 1) = cfc (fun x => (x - K) * (x - K)) Z := by
    have h1 : cfc (fun x : ℝ => x - K) Z = Z - (K : ℂ) • 1 := by
      rw [cfc_sub (fun x : ℝ => x) (fun _ : ℝ => K) Z (hfin.continuousOn _)
        (hfin.continuousOn _), cfc_id' ℝ Z hZ', cfc_const K Z hZ']
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.algebraMap_matrix_apply]
      · simp [Matrix.algebraMap_matrix_apply, hij]
    rw [cfc_mul (fun x : ℝ => x - K) (fun x : ℝ => x - K) Z (hfin.continuousOn _)
      (hfin.continuousOn _), h1]
  have hq := hf (fun x => (x - K) * (x - K))
  rw [hsq, hf otClamp, hq, Complex.ofReal_re, Complex.ofReal_re]
  apply Real.abs_le_sqrt
  have hsum : ∑ i, otClamp (hZ.eigenvalues i) * w i - otClamp K =
      ∑ i, (otClamp (hZ.eigenvalues i) - otClamp K) * w i := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, mul_one]
  rw [hsum]
  calc (∑ i, (otClamp (hZ.eigenvalues i) - otClamp K) * w i) ^ 2
      ≤ (∑ i, w i) * ∑ i, (hZ.eigenvalues i - K) * (hZ.eigenvalues i - K) * w i := by
        refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun i _ => hw0 i)
          (fun i _ => mul_nonneg (mul_self_nonneg _) (hw0 i)) (fun i _ => ?_)
        have h2 : (otClamp (hZ.eigenvalues i) - otClamp K) ^ 2 ≤ (hZ.eigenvalues i - K) ^ 2 :=
          sq_le_sq.mpr (otClamp_props.2.1 (hZ.eigenvalues i) K)
        calc ((otClamp (hZ.eigenvalues i) - otClamp K) * w i) ^ 2
            = (otClamp (hZ.eigenvalues i) - otClamp K) ^ 2 * (w i * w i) := by ring
          _ ≤ (hZ.eigenvalues i - K) ^ 2 * (w i * w i) :=
              mul_le_mul_of_nonneg_right h2 (mul_self_nonneg _)
          _ = w i * ((hZ.eigenvalues i - K) * (hZ.eigenvalues i - K) * w i) := by ring
    _ = ∑ i, (hZ.eigenvalues i - K) * (hZ.eigenvalues i - K) * w i := by rw [hw1, one_mul]

/-- The two measurement operators square to `f(Z)` and `1 - f(Z)`. -/
theorem otMeas_roots {Z : Matrix m m ℂ} (hZ : Z.IsHermitian) :
    (cfc otSqrtClamp Z)ᴴ * cfc otSqrtClamp Z = cfc otClamp Z ∧
      (cfc otSqrtCo Z)ᴴ * cfc otSqrtCo Z = 1 - cfc otClamp Z := by
  have hZ' : IsSelfAdjoint Z := hZ
  have hfin : (spectrum ℝ Z).Finite := Matrix.finite_real_spectrum
  have hsa : ∀ g : ℝ → ℝ, (cfc g Z)ᴴ = cfc g Z := fun g => by
    have h : IsSelfAdjoint (cfc g Z) := cfc_predicate g Z
    exact h
  have hsq : ∀ g : ℝ → ℝ, (cfc g Z)ᴴ * cfc g Z = cfc (fun x => g x * g x) Z := fun g => by
    rw [hsa g, cfc_mul g g Z (hfin.continuousOn _) (hfin.continuousOn _)]
  refine ⟨?_, ?_⟩
  · rw [hsq]
    congr 1
    funext x
    exact Real.mul_self_sqrt (otClamp_props.1 x).1
  · rw [hsq]
    have h1 : cfc (fun x => otSqrtCo x * otSqrtCo x) Z = cfc (fun x => 1 - otClamp x) Z := by
      congr 1
      funext x
      exact Real.mul_self_sqrt (sub_nonneg.mpr (otClamp_props.1 x).2)
    rw [h1, cfc_sub (fun _ : ℝ => (1 : ℝ)) otClamp Z (hfin.continuousOn _)
      (hfin.continuousOn _), cfc_const_one ℝ Z hZ']

end

end OrdTest
end Indefinite
