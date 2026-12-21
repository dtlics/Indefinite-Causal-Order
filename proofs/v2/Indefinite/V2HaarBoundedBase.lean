import Indefinite.LAppCalibrationA

/-!
# Pointwise control of the sampled inverse filters

For deterministic estimates, a prescribed finite family of unit vectors can
be appended to a projective design with weight zero. The moments stay fixed.
The inverse and normalization bounds hold for every record of that extended
design, including the appended directions. This argument uses no estimates
on probabilities of individual records.
-/

set_option autoImplicit false
open scoped Matrix
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-- Any finite family of unit vectors occurs among the directions of a design.
The extra indices need not be assigned positive probability. -/
theorem Design.exists_contains {I ι : Type*} [Fintype I] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (x : I → ι → ℂ) (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) :
    ∃ D : Design ι, ∃ j : I → Fin D.K, ∀ i, D.g (j i) = x i := by
  classical
  let D := Design.std ι
  let e := Fintype.equivFin (Fin D.K ⊕ I)
  let w : Fin D.K ⊕ I → ℝ := Sum.elim D.w (fun _ => 0)
  let g : Fin D.K ⊕ I → ι → ℂ := Sum.elim D.g x
  have hw : ∀ i, 0 ≤ w i := by
    rintro (i | i)
    · exact D.w_nonneg i
    · exact le_rfl
  have hg : ∀ i, star (g i) ⬝ᵥ g i = 1 := by
    rintro (i | i)
    · exact D.g_unit i
    · exact hx i
  let D' : Design ι := {
    K := Fintype.card (Fin D.K ⊕ I)
    w := fun i => w (e.symm i)
    g := fun i => g (e.symm i)
    w_nonneg := fun i => hw (e.symm i)
    g_unit := fun i => hg (e.symm i)
    third_moment := by
      rw [← e.sum_comp, Fintype.sum_sum_type]
      simpa only [Equiv.symm_apply_apply, w, g, Sum.elim_inl, Sum.elim_inr,
        Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, add_zero] using D.third_moment }
  refine ⟨D', (fun i => e (.inr i)), ?_⟩
  intro i
  change g (e.symm (e (.inr i))) = x i
  rw [e.symm_apply_apply]
  rfl

namespace Haar

open scoped Matrix.Norms.L2Operator in
/-- Entry control by the operator norm, used to pass from spectral bounds to
the coordinate norm on the finite product of measured data. -/
theorem norm_entry_le_op {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : CMatrix ι) (i j : ι) : ‖M i j‖ ≤ ‖M‖ := by
  let e : ι → ℂ := Pi.single j 1
  have hij : (M *ᵥ e) i = M i j := by
    simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hsum : ‖M i j‖ ^ 2 ≤ ∑ l, ‖(M *ᵥ e) l‖ ^ 2 := by
    rw [← hij]
    exact Finset.single_le_sum (f := fun l => ‖(M *ᵥ e) l‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have he : ∑ l, ‖e l‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single j]
    · simp [e]
    · intro l _ h
      simp [e, Pi.single_eq_of_ne h]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  have h := TC.sum_norm_sq_mulVec_le M e
  rw [he, mul_one] at h
  exact le_of_sq_le_sq (hsum.trans h) (norm_nonneg _)

/-- Unit vectors have all coordinates of modulus at most one. -/
theorem unit_entry_le_one {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (hz : star z ⬝ᵥ z = 1) (i : ι) : ‖z i‖ ≤ 1 := by
  have h : ∑ l, ‖z l‖ ^ 2 = 1 := by
    have h' := congrArg Complex.re hz
    simpa only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
      mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      Complex.one_re] using h'
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow, ← h]
  exact Finset.single_le_sum (f := fun l => ‖z l‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- The high-range sample scale controls the entire list. -/
theorem a_mul_length_le {k L : ℕ} {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : L ≤ 2 * HP.m) : HP.a * (L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hL' : (L : ℝ) ≤ 2 * (HP.b * 4 ^ k) := by
    calc (L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
      _ = 2 * (HP.b * 4 ^ k) := by rw [HP.hm]
  have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  refine (mul_le_mul_of_nonneg_left hL' HP.a_pos.le).trans_eq ?_
  rw [TC.HighParams.a, TC.HighParams.T₀, h4]
  field_simp [HP.b_pos.ne', h2.ne']

end Haar

end

end Indefinite.LApp
