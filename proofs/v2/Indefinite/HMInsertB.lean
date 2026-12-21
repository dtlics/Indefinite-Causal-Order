import Indefinite.HMInsertA

/-!
# Lemma 7 blueprint: the insertion estimates, part B (after evaluation)

The third bound of (`noise-insertion`), `‖Γ_S (A - B)‖ ≤ 8/√d` (from `insertion_defect` and the
omission estimate `l2sq_sum_omit`), its consequences for `W = B G^{-1/2}`, and the single-block
polar parts `V_i = B_i (B_i† B_i)^{-1/2}`.
-/

open Matrix QIT MeasureTheory

/-! ## Helpers

General facts used below: linearity and adjoints of `mact`, projection matrices, the Hermitian
functional calculus on eigenvectors, the polar part of a near-isometry (`polar_main`), the
embedding of one return block into the direct sum (`embedBlk`), and elementary `L²` bounds.
-/

namespace Indefinite.HMInsertBAux

open Indefinite.HM

noncomputable section

/-! ### Matrix actions -/

section Generic

variable {l m n : Type} [Fintype l] [Fintype m] [Fintype n] [DecidableEq l] [DecidableEq m]
  [DecidableEq n]

omit [Fintype l] [DecidableEq l] [DecidableEq m] [DecidableEq n] in
theorem mact_mul (A : Matrix l m ℂ) (B : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    mact (A * B) x = mact A (mact B x) := by
  simp only [mact, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

omit [Fintype m] [DecidableEq m] in
theorem mact_eq (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    mact A v = Matrix.toEuclideanLin A v := rfl

omit [Fintype m] [DecidableEq m] in
theorem mact_sub (A : Matrix m n ℂ) (x y : EuclideanSpace ℂ n) :
    mact A (x - y) = mact A x - mact A y := by
  simp only [mact_eq, map_sub]

omit [Fintype m] [DecidableEq m] in
theorem mact_smul (A : Matrix m n ℂ) (c : ℂ) (x : EuclideanSpace ℂ n) :
    mact A (c • x) = c • mact A x := by
  simp only [mact_eq, map_smul]

omit [Fintype m] [DecidableEq m] in
theorem mact_sum {ι : Type} (s : Finset ι) (A : Matrix m n ℂ) (x : ι → EuclideanSpace ℂ n) :
    mact A (∑ i ∈ s, x i) = ∑ i ∈ s, mact A (x i) := by
  simp only [mact_eq, map_sum]

theorem inner_mact (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) (y : EuclideanSpace ℂ m) :
    inner ℂ (mact A x) y = inner ℂ x (mact Aᴴ y) := by
  rw [mact_eq, mact_eq, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]

theorem norm_mact_sq (B : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    ‖mact B x‖ ^ 2 = RCLike.re (inner ℂ x (mact (Bᴴ * B) x)) := by
  rw [mact_mul, ← inner_mact, inner_self_eq_norm_sq]

end Generic

/-! ### Orthogonal projections as matrices -/

section Proj

variable {n : Type} [Fintype n] [DecidableEq n]

theorem mact_projMat (K : Submodule ℂ (EuclideanSpace ℂ n)) (x : EuclideanSpace ℂ n) :
    mact (projMat K) x = K.starProjection x := by
  have h : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (projMat K) = K.starProjection := by
    simp [projMat]
  rw [← h]
  rfl

theorem projMat_conjTranspose (K : Submodule ℂ (EuclideanSpace ℂ n)) :
    (projMat K)ᴴ = projMat K := by
  have h : star (projMat K) = projMat K := by
    rw [projMat, ← map_star, (isSelfAdjoint_starProjection K).star_eq]
  exact h

theorem mact_projMat_mem (K : Submodule ℂ (EuclideanSpace ℂ n)) (x : EuclideanSpace ℂ n) :
    mact (projMat K) x ∈ K := by
  rw [mact_projMat]; exact K.starProjection_apply_mem x

theorem mact_projMat_of_mem (K : Submodule ℂ (EuclideanSpace ℂ n)) (x : EuclideanSpace ℂ n)
    (hx : x ∈ K) : mact (projMat K) x = x := by
  rw [mact_projMat]; exact (Submodule.starProjection_eq_self_iff).mpr hx

/-- Pythagoras for the projection: `‖x‖² = ‖P x‖² + ‖x - P x‖²`. -/
theorem norm_sq_projMat (K : Submodule ℂ (EuclideanSpace ℂ n)) (x : EuclideanSpace ℂ n) :
    ‖x‖ ^ 2 = ‖mact (projMat K) x‖ ^ 2 + ‖x - mact (projMat K) x‖ ^ 2 := by
  rw [mact_projMat, ← Submodule.starProjection_orthogonal_val]
  exact Submodule.norm_sq_eq_add_norm_sq_starProjection x K

end Proj

/-! ### The functional calculus on eigenvectors -/

section Eigen

variable {n : Type} [Fintype n] [DecidableEq n]

theorem mact_cfc_eigen {G : Matrix n n ℂ} (hG : G.IsHermitian) (f : ℝ → ℝ) (j : n) :
    mact (hG.cfc f) (hG.eigenvectorBasis j) =
      ((f (hG.eigenvalues j) : ℝ) : ℂ) • hG.eigenvectorBasis j := by
  have h1 : (star (hG.eigenvectorUnitary : Matrix n n ℂ)) *ᵥ ⇑(hG.eigenvectorBasis j) =
      Pi.single j 1 := hG.star_eigenvectorUnitary_mulVec j
  have h2 : (hG.eigenvectorUnitary : Matrix n n ℂ) *ᵥ Pi.single j 1 =
      ⇑(hG.eigenvectorBasis j) := hG.eigenvectorUnitary_mulVec j
  unfold mact
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  have h3 : (star (hG.eigenvectorUnitary : Matrix n n ℂ)) *ᵥ
      WithLp.ofLp (hG.eigenvectorBasis j) = Pi.single j 1 := h1
  rw [h3, Matrix.diagonal_mulVec_single, mul_one]
  have h4 : (Pi.single j ((RCLike.ofReal ∘ f ∘ hG.eigenvalues) j) : n → ℂ) =
      ((f (hG.eigenvalues j) : ℝ) : ℂ) • Pi.single j 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rfl
  rw [h4, Matrix.mulVec_smul, h2]
  rfl

theorem mact_eigen {G : Matrix n n ℂ} (hG : G.IsHermitian) (j : n) :
    mact G (hG.eigenvectorBasis j) = ((hG.eigenvalues j : ℝ) : ℂ) • hG.eigenvectorBasis j := by
  have h := hG.mulVec_eigenvectorBasis j
  unfold mact
  rw [show WithLp.ofLp (hG.eigenvectorBasis j) = ⇑(hG.eigenvectorBasis j) from rfl, h]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

end Eigen

/-! ### Polar parts of near-isometries -/

section Polar

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem invSqrtFn_sq_mul (lam : ℝ) (hl : 0 < lam) : invSqrtFn lam ^ 2 * lam = 1 := by
  rw [invSqrtFn, if_pos hl, inv_pow, Real.sq_sqrt hl.le, inv_mul_cancel₀ hl.ne']

theorem sqrt_aux (s ε : ℝ) (hs : 0 < s) (h : |s ^ 2 - 1| ≤ ε) :
    (s⁻¹ - 1) ^ 2 * s ^ 2 ≤ ε ^ 2 := by
  have hs0 : s ≠ 0 := hs.ne'
  have e1 : (s⁻¹ - 1) ^ 2 * s ^ 2 = (1 - s) ^ 2 := by
    field_simp
  rw [e1]
  have h1 : |1 - s| ≤ |s ^ 2 - 1| := by
    rw [show s ^ 2 - 1 = (s - 1) * (s + 1) by ring, abs_mul, abs_sub_comm 1 s]
    have h2 : 1 ≤ |s + 1| := by
      rw [abs_of_pos (by linarith)]; linarith
    nlinarith [abs_nonneg (s - 1)]
  have h2 : |1 - s| ≤ ε := h1.trans h
  calc (1 - s) ^ 2 = |1 - s| ^ 2 := (sq_abs _).symm
    _ ≤ ε ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2

theorem invSqrtFn_sub_one_sq (lam ε : ℝ) (hl : 0 < lam) (h : |lam - 1| ≤ ε) :
    (invSqrtFn lam - 1) ^ 2 * lam ≤ ε ^ 2 := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hl
  have hss : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hl.le
  rw [invSqrtFn, if_pos hl]
  have h' : |Real.sqrt lam ^ 2 - 1| ≤ ε := by rw [hss]; exact h
  have := sqrt_aux (Real.sqrt lam) ε hs h'
  rwa [hss] at this

/-- Under the near-isometry and range hypotheses, every eigenvector of `B†B` is orthogonal to
`u ∈ K` or has eigenvalue in `[1 - ε, 1 + ε]`. -/
theorem eigen_support (B : Matrix m n ℂ) (K : Submodule ℂ (EuclideanSpace ℂ n)) (ε : ℝ)
    (hε : ε < 1) (ha : ∀ x ∈ K, |‖mact B x‖ ^ 2 - ‖x‖ ^ 2| ≤ ε * ‖x‖ ^ 2)
    (hb : ∀ y, mact Bᴴ y ∈ K) (u : EuclideanSpace ℂ n) (hu : u ∈ K) (j : n) :
    inner ℂ ((isHermitian_conjTranspose_mul_self B).eigenvectorBasis j) u = 0 ∨
      (0 < (isHermitian_conjTranspose_mul_self B).eigenvalues j ∧
        |(isHermitian_conjTranspose_mul_self B).eigenvalues j - 1| ≤ ε) := by
  set hG := isHermitian_conjTranspose_mul_self B with hG_def
  set v := hG.eigenvectorBasis j with hv_def
  set lam := hG.eigenvalues j with hlam_def
  have hGv : mact (Bᴴ * B) v = (lam : ℂ) • v := mact_eigen hG j
  have hv1 : ‖v‖ = 1 := hG.eigenvectorBasis.orthonormal.1 j
  have hGK : ∀ y, mact (Bᴴ * B) y ∈ K := fun y => by rw [mact_mul]; exact hb _
  have hsq0 : ∀ x : EuclideanSpace ℂ m, ‖x‖ ^ 2 = 0 → x = 0 := fun x hx =>
    norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hx)
  by_cases hl : lam = 0
  · left
    have hBo : ∀ q ∈ Kᗮ, mact B q = 0 := by
      intro q hq
      apply hsq0
      rw [norm_mact_sq, Submodule.inner_left_of_mem_orthogonal (hGK q) hq]
      simp
    have hBv : mact B v = 0 := by
      apply hsq0
      rw [norm_mact_sq, hGv, hl]
      simp
    have hp : K.starProjection v ∈ K := K.starProjection_apply_mem v
    have hq : v - K.starProjection v ∈ Kᗮ := K.sub_starProjection_mem_orthogonal v
    have hBp : mact B (K.starProjection v) = 0 := by
      have e : mact B (K.starProjection v) = mact B v - mact B (v - K.starProjection v) := by
        rw [mact_sub]; abel
      rw [e, hBv, hBo _ hq, sub_zero]
    have hp0 : K.starProjection v = 0 := by
      have h1 := ha _ hp
      rw [hBp, norm_zero] at h1
      have h2 : ‖K.starProjection v‖ ^ 2 ≤ ε * ‖K.starProjection v‖ ^ 2 := by
        rw [zero_pow two_ne_zero, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)] at h1
        exact h1
      have h3 : ‖K.starProjection v‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖K.starProjection v‖]
      exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3)
    calc inner ℂ v u = inner ℂ v (K.starProjection u) := by
          rw [(Submodule.starProjection_eq_self_iff).mpr hu]
      _ = inner ℂ (K.starProjection v) u :=
          (Submodule.inner_starProjection_left_eq_right K v u).symm
      _ = 0 := by rw [hp0, inner_zero_left]
  · right
    have hvK : v ∈ K := by
      have e : v = ((lam : ℂ)⁻¹) • mact (Bᴴ * B) v := by
        rw [hGv, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hl), one_smul]
      rw [e]; exact K.smul_mem _ (hGK v)
    have h1 := ha v hvK
    have hBv2 : ‖mact B v‖ ^ 2 = lam := by
      rw [norm_mact_sq, hGv, inner_smul_right, inner_self_eq_norm_sq_to_K, hv1]
      simp
    rw [hBv2, hv1] at h1
    simp only [one_pow, mul_one] at h1
    refine ⟨?_, h1⟩
    have := (abs_le.mp h1).1
    linarith

/-- The polar part of a near-isometry `B` on `K` (with `B† (·) ∈ K`) is isometric on `K` and
`ε`-close to `B` there. -/
theorem polar_main (B : Matrix m n ℂ) (K : Submodule ℂ (EuclideanSpace ℂ n)) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (ha : ∀ x ∈ K, |‖mact B x‖ ^ 2 - ‖x‖ ^ 2| ≤ ε * ‖x‖ ^ 2)
    (hb : ∀ y, mact Bᴴ y ∈ K) (u : EuclideanSpace ℂ n) (hu : u ∈ K) :
    ‖mact (polarPart B) u‖ = ‖u‖ ∧ ‖mact (polarPart B) u - mact B u‖ ≤ ε * ‖u‖ := by
  have key := eigen_support B K ε hε ha hb u hu
  set hG := isHermitian_conjTranspose_mul_self B with hG_def
  set e := hG.eigenvectorBasis with he_def
  set lam := hG.eigenvalues with hlam_def
  set c : n → ℂ := fun j => inner ℂ (e j) u with hc_def
  have hu_exp : u = ∑ j, c j • e j := (e.sum_repr' u).symm
  have hnorm : ∀ a : n → ℂ, ‖∑ j, a j • e j‖ ^ 2 = ∑ j, ‖a j‖ ^ 2 := by
    intro a
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), e.orthonormal.inner_sum a a Finset.univ, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [RCLike.conj_mul]
    norm_cast
  have hBnorm : ∀ a : n → ℂ, ‖mact B (∑ j, a j • e j)‖ ^ 2 = ∑ j, ‖a j‖ ^ 2 * lam j := by
    intro a
    have hG2 : mact (Bᴴ * B) (∑ j, a j • e j) = ∑ j, (a j * (lam j : ℂ)) • e j := by
      rw [mact_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [mact_smul, mact_eigen hG j, smul_smul]
    rw [norm_mact_sq, hG2, e.orthonormal.inner_sum a _ Finset.univ, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul,
      RCLike.re_to_complex, Complex.ofReal_re]
  have hF : mact (hG.cfc invSqrtFn) u = ∑ j, (c j * (invSqrtFn (lam j) : ℂ)) • e j := by
    conv_lhs => rw [hu_exp]
    rw [mact_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mact_smul, mact_cfc_eigen hG, smul_smul]
  have hW : mact (polarPart B) u = mact B (∑ j, (c j * (invSqrtFn (lam j) : ℂ)) • e j) := by
    rw [polarPart, mact_mul, ← hF]
  have hu2 : ‖u‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
    conv_lhs => rw [hu_exp]
    exact hnorm c
  constructor
  · have h2 : ‖mact (polarPart B) u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [hW, hBnorm, hu2]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rcases key j with h0 | ⟨hpos, _⟩
      · have : c j = 0 := h0
        simp [this]
      · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_assoc,
          invSqrtFn_sq_mul _ hpos, mul_one]
    rw [← Real.sqrt_sq (norm_nonneg (mact (polarPart B) u)), h2, Real.sqrt_sq (norm_nonneg u)]
  · have hdiff : mact (polarPart B) u - mact B u =
        mact B (∑ j, (c j * ((invSqrtFn (lam j) : ℂ) - 1)) • e j) := by
      rw [hW]
      conv_lhs => rw [hu_exp]
      rw [← mact_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← sub_smul, mul_sub, mul_one]
    have h2 : ‖mact (polarPart B) u - mact B u‖ ^ 2 ≤ (ε * ‖u‖) ^ 2 := by
      rw [hdiff, hBnorm, mul_pow, hu2, Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      rcases key j with h0 | ⟨hpos, hle⟩
      · have : c j = 0 := h0
        simp [this]
      · have e1 : ‖((invSqrtFn (lam j) : ℂ) - 1)‖ = |invSqrtFn (lam j) - 1| := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [norm_mul, mul_pow, e1, sq_abs, mul_assoc]
        have := invSqrtFn_sub_one_sq (lam j) ε hpos hle
        nlinarith [sq_nonneg ‖c j‖]
    calc ‖mact (polarPart B) u - mact B u‖
        = Real.sqrt (‖mact (polarPart B) u - mact B u‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((ε * ‖u‖) ^ 2) := Real.sqrt_le_sqrt h2
      _ = ε * ‖u‖ := Real.sqrt_sq (mul_nonneg hε0 (norm_nonneg _))

end Polar

/-! ### Embedding one block into the direct sum -/

section Big

variable {d : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]

omit [NeZero d] in
theorem slice_apply (x : BigT d M) (j : Fin d) (z : Idx d M) : slice x j z = x (j, z) := by
  simp [slice, mact, sliceMat, Matrix.mulVec, dotProduct]

/-- The vector of the direct sum whose block `i` is `u` and whose other blocks vanish. -/
def embedBlk (i : Fin d) (u : Ten d M) : BigT d M :=
  WithLp.toLp 2 (fun p => if p.1 = i then u p.2 else 0)

omit [NeZero d] in
theorem slice_embedBlk (i j : Fin d) (u : Ten d M) :
    slice (embedBlk i u) j = if j = i then u else 0 := by
  ext z
  rw [slice_apply]
  by_cases h : j = i
  · simp [embedBlk, h]
  · simp [embedBlk, h]

omit [NeZero d] [DecidableEq M] in
theorem norm_embedBlk (i : Fin d) (u : Ten d M) : ‖embedBlk i u‖ = ‖u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [embedBlk]
  · intro b _ hb
    simp [embedBlk, hb]
  · simp

theorem embedBlk_mem (S : Finset (Fin d)) (i : Fin d) (hi : i ∈ S) (u : Ten d M)
    (hu : u ∈ retDom (M := M) S i) : embedBlk i u ∈ bigDom (M := M) S := by
  rw [bigDom, Submodule.mem_iInf]
  intro j
  rw [Submodule.mem_comap]
  change slice (embedBlk i u) j ∈ _
  rw [slice_embedBlk]
  by_cases h : j = i
  · subst h
    rw [if_pos rfl, if_pos hi]
    exact hu
  · rw [if_neg h]
    exact Submodule.zero_mem _

theorem bigA_embedBlk (S : Finset (Fin d)) (i : Fin d) (hi : i ∈ S) (u : Ten d M)
    (hu : u ∈ retDom (M := M) S i) : mact (bigA S) (embedBlk i u) = mact (insMat i) u := by
  have h1 : mact (bigA S) (embedBlk i u) =
      mact (insMat (M := M) i * projMat (retDom (M := M) S i)) u := by
    ext z
    simp only [mact, PiLp.toLp_apply, Matrix.mulVec, dotProduct, bigA, embedBlk]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp [hi]
    · intro b _ hb
      simp [hb]
    · simp
  rw [h1, mact_mul, mact_projMat_of_mem _ _ hu]

theorem bigB_embedBlk (S : Finset (Fin d)) (i : Fin d) (hi : i ∈ S) (u : Ten d M)
    (hu : u ∈ retDom (M := M) S i) :
    mact (bigB S) (embedBlk i u) = mact (tlMat S) (mact (insMat i) u) := by
  rw [bigB, mact_mul, bigA_embedBlk S i hi u hu]

theorem bigA_adj_mem (S : Finset (Fin d)) (y : Ten d M) :
    mact (bigA S)ᴴ y ∈ bigDom (M := M) S := by
  rw [bigDom, Submodule.mem_iInf]
  intro j
  rw [Submodule.mem_comap]
  change slice (mact (bigA S)ᴴ y) j ∈ _
  by_cases hj : j ∈ S
  · rw [if_pos hj]
    have e : slice (mact (bigA S)ᴴ y) j =
        mact (projMat (retDom (M := M) S j)) (mact (insMat (M := M) j)ᴴ y) := by
      rw [← mact_mul, ← projMat_conjTranspose, ← Matrix.conjTranspose_mul]
      ext z'
      rw [slice_apply]
      simp [mact, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, bigA, hj,
        -Matrix.conjTranspose_mul]
    rw [e]
    exact mact_projMat_mem _ _
  · rw [if_neg hj, Submodule.mem_bot]
    ext z'
    rw [slice_apply]
    simp [mact, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, bigA, hj]

theorem bigB_adj_mem (S : Finset (Fin d)) (y : Ten d M) :
    mact (bigB S)ᴴ y ∈ bigDom (M := M) S := by
  rw [bigB, Matrix.conjTranspose_mul, mact_mul]
  exact bigA_adj_mem S _

theorem tlMat_mem (S : Finset (Fin d)) (x : Ten d M) : IsTL S (mact (tlMat S) x) := by
  unfold IsTL
  rw [tlMat]
  exact mact_projMat_mem _ _

/-- The single block `B_i = H A_i P_i`. -/
abbrev blkB (S : Finset (Fin d)) (i : Fin d) : Matrix (Idx d M) (Idx d M) ℂ :=
  tlMat S * insMat i * projMat (retDom (M := M) S i)

theorem blkB_apply (S : Finset (Fin d)) (i : Fin d) (x : Ten d M)
    (hx : x ∈ retDom (M := M) S i) :
    mact (blkB S i) x = mact (tlMat S) (mact (insMat i) x) := by
  rw [blkB, mact_mul, mact_mul, mact_projMat_of_mem _ _ hx]

theorem blkB_adj_mem (S : Finset (Fin d)) (i : Fin d) (y : Ten d M) :
    mact (blkB (M := M) S i)ᴴ y ∈ retDom (M := M) S i := by
  rw [blkB, Matrix.conjTranspose_mul, mact_mul, projMat_conjTranspose]
  exact mact_projMat_mem _ _

theorem blkB_tl (S : Finset (Fin d)) (i : Fin d) (x : Ten d M) :
    IsTL S (mact (blkB (M := M) S i) x) := by
  rw [blkB, mact_mul, mact_mul]
  exact tlMat_mem S _

/-- `‖A_i u - B_i u‖ ≤ 2√k/d ‖u‖` on the return domain. -/
theorem ins_sub_blkB (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (i : Fin d) (hi : i ∈ S)
    (x : Ten d M) (hx : x ∈ retDom (M := M) S i) :
    ‖mact (insMat i) x - mact (blkB S i) x‖ ≤ 2 * Real.sqrt S.card / d * ‖x‖ := by
  have h := bigA_sub_bigB S hS (embedBlk i x) (embedBlk_mem S i hi x hx)
  rw [bigA_embedBlk S i hi x hx, bigB_embedBlk S i hi x hx, norm_embedBlk] at h
  rw [blkB_apply S i x hx]
  exact h

theorem blkB_gram (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (i : Fin d) (hi : i ∈ S)
    (x : Ten d M) (hx : x ∈ retDom (M := M) S i) :
    |‖mact (blkB S i) x‖ ^ 2 - ‖x‖ ^ 2| ≤ 4 * (S.card : ℝ) / (d : ℝ) ^ 2 * ‖x‖ ^ 2 := by
  have hA := (insMat_props S i x hx).1
  have hAB := ins_sub_blkB S hS i hi x hx
  have hP := norm_sq_projMat (tlSub (M := M) S) (mact (insMat i) x)
  have hB : mact (blkB S i) x = mact (projMat (tlSub (M := M) S)) (mact (insMat i) x) :=
    blkB_apply S i x hx
  rw [hB]
  rw [hB] at hAB
  rw [hA] at hP
  have hsq : ‖mact (projMat (tlSub (M := M) S)) (mact (insMat i) x)‖ ^ 2 - ‖x‖ ^ 2 =
      -‖mact (insMat i) x - mact (projMat (tlSub (M := M) S)) (mact (insMat i) x)‖ ^ 2 := by
    linarith
  rw [hsq, abs_neg, abs_of_nonneg (sq_nonneg _)]
  have hk : Real.sqrt (S.card : ℝ) ^ 2 = S.card := Real.sq_sqrt (Nat.cast_nonneg _)
  calc ‖mact (insMat i) x - mact (projMat (tlSub (M := M) S)) (mact (insMat i) x)‖ ^ 2
      ≤ (2 * Real.sqrt S.card / d * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAB 2
    _ = 4 * (S.card : ℝ) / (d : ℝ) ^ 2 * ‖x‖ ^ 2 := by
        rw [mul_pow, div_pow, mul_pow, hk]
        ring

end Big

/-! ### `L²` bounds after evaluation -/

section L2

variable {d : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]

theorem gam_sub (S : Finset (Fin d)) (x y : Ten d M) (U : UG d) :
    gam S (x - y) U = gam S x U - gam S y U := by
  have h := gam_add_smul S (-1) y x U
  rw [neg_one_smul, neg_one_smul, neg_add_eq_sub, neg_add_eq_sub] at h
  exact h

omit [DecidableEq M] in
theorem l2sq_smul (c : ℂ) (f : UG d → Vis d M) :
    l2sq (fun U => c • f U) = ‖c‖ ^ 2 * l2sq f := by
  unfold l2sq
  simp_rw [norm_smul, mul_pow]
  exact integral_const_mul _ _

omit [DecidableEq M] in
theorem l2sq_sub_le (f g : UG d → Vis d M) (hf : Continuous f) (hg : Continuous g) :
    l2sq (fun U => f U - g U) ≤ 2 * l2sq f + 2 * l2sq g := by
  unfold l2sq
  have hfi : Integrable (fun U => ‖f U‖ ^ 2) (haar d) :=
    ((hf.norm).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgi : Integrable (fun U => ‖g U‖ ^ 2) (haar d) :=
    ((hg.norm).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hfi.const_mul 2) (hgi.const_mul 2)]
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall (fun U => sq_nonneg _)
  · exact (hfi.const_mul 2).add (hgi.const_mul 2)
  · refine Filter.Eventually.of_forall (fun U => ?_)
    have h1 := norm_sub_le (f U) (g U)
    have h2 := mul_self_le_mul_self (norm_nonneg _) h1
    simp only
    nlinarith [sq_nonneg (‖f U‖ - ‖g U‖)]

theorem l2_le_of_l2sq_le {E : Type} [NormedAddCommGroup E] (f : UG d → E) (C : ℝ) (hC : 0 ≤ C)
    (h : l2sq f ≤ C ^ 2) : l2 f ≤ C := by
  unfold l2
  calc Real.sqrt (l2sq f) ≤ Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt h
    _ = C := Real.sqrt_sq hC

theorem dpos_real : (0 : ℝ) < d := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)

omit [NeZero d] in
theorem card_sq_le (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) :
    (400 : ℝ) * (S.card : ℝ) ^ 2 ≤ d := by
  exact_mod_cast hS

omit [NeZero d] in
theorem card_sq_le16 (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) : 16 * S.card ^ 2 ≤ d :=
  le_trans (Nat.mul_le_mul_right _ (by norm_num)) hS

/-- The squared `L²` cost of the projection defect: `‖Γ_S (A - B) u‖² ≤ 5/d ‖u‖²`. -/
theorem l2sq_gam_AB (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (u : BigT d M)
    (hu : u ∈ bigDom (M := M) S) :
    l2sq (fun U => gam S (mact (bigA S) u - mact (bigB S) u) U) ≤ 5 / d * ‖u‖ ^ 2 := by
  obtain ⟨z, hzTL, hzeq, hzsum⟩ := insertion_defect S hS u hu
  have homit := l2sq_sum_omit S (card_sq_le16 S hS) z hzTL
  have hfun : (fun U => gam S (mact (bigA S) u - mact (bigB S) u) U) =
      fun U => ((Real.sqrt (d : ℝ) : ℝ) : ℂ) • ∑ i ∈ S, gam (S.erase i) (z i) U := funext hzeq
  have hd : (0 : ℝ) < d := dpos_real
  have hk := card_sq_le S hS
  rw [hfun, l2sq_smul]
  have hnorm : ‖((Real.sqrt (d : ℝ) : ℝ) : ℂ)‖ ^ 2 = d := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hd.le]
  rw [hnorm]
  have hc : 0 ≤ 1 + 80 * (S.card : ℝ) ^ 2 / d := by positivity
  calc (d : ℝ) * l2sq (fun U => ∑ i ∈ S, gam (S.erase i) (z i) U)
      ≤ d * ((1 + 80 * (S.card : ℝ) ^ 2 / d) * ((2 / d) ^ 2 * ‖u‖ ^ 2)) := by
        gcongr
        exact homit.trans (mul_le_mul_of_nonneg_left hzsum hc)
    _ = (4 / d + 320 * (S.card : ℝ) ^ 2 / (d : ℝ) ^ 2) * ‖u‖ ^ 2 := by
        field_simp
        ring
    _ ≤ 5 / d * ‖u‖ ^ 2 := by
        gcongr
        have h1 : 320 * (S.card : ℝ) ^ 2 / (d : ℝ) ^ 2 ≤ 1 / d := by
          rw [div_le_div_iff₀ (by positivity) hd]
          nlinarith
        linarith [show (5 : ℝ) / d = 4 / d + 1 / d by ring]

end L2

end

end Indefinite.HMInsertBAux

namespace Indefinite.HM

open Indefinite.HMInsertBAux

noncomputable section

variable {d : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]

/-- The third bound in (`noise-insertion`): `‖Γ_S (A - B)‖ ≤ 8/√d`. -/
theorem gam_bigA_sub_bigB (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (u : BigT d M)
    (hu : u ∈ bigDom (M := M) S) :
    l2 (fun U => gam S (mact (bigA S) u - mact (bigB S) u) U) ≤ 8 / Real.sqrt d * ‖u‖ := by
  have hd : (0 : ℝ) < d := dpos_real
  apply l2_le_of_l2sq_le _ _ (by positivity)
  calc l2sq (fun U => gam S (mact (bigA S) u - mact (bigB S) u) U) ≤ 5 / d * ‖u‖ ^ 2 :=
        l2sq_gam_AB S hS u hu
    _ ≤ (8 / Real.sqrt d * ‖u‖) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hd.le]
        gcongr
        norm_num

/-- Replacing `Γ_S W v` by `Γ_S A v` costs `O(δ) ‖v‖`. -/
theorem gam_bigW_sub_bigA (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (u : BigT d M)
    (hu : u ∈ bigDom (M := M) S) :
    l2 (fun U => gam S (mact (bigW S) u - mact (bigA S) u) U) ≤ 16 / Real.sqrt d * ‖u‖ := by
  have hd : (0 : ℝ) < d := dpos_real
  have hk := card_sq_le S hS
  have hk0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hd1 : (1 : ℝ) ≤ d := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hε : 2 * (S.card : ℝ) / d < 1 := by
    rw [div_lt_one hd]
    nlinarith
  have hpol := polar_main (bigB S) (bigDom (M := M) S) (2 * (S.card : ℝ) / d) (by positivity) hε
    (fun x hx => bigB_gram S hS x hx) (bigB_adj_mem S) u hu
  have hWB : ‖mact (bigW S) u - mact (bigB S) u‖ ≤ 2 * (S.card : ℝ) / d * ‖u‖ := hpol.2
  have hTL : IsTL S (mact (bigW S) u - mact (bigB S) u) := by
    have h1 : IsTL S (mact (bigW S) u) := by
      show IsTL S (mact (polarPart (bigB S)) u)
      rw [polarPart, mact_mul, bigB, mact_mul]
      exact tlMat_mem S _
    have h2 : IsTL S (mact (bigB S) u) := by
      rw [bigB, mact_mul]
      exact tlMat_mem S _
    exact Submodule.sub_mem _ h1 h2
  have h1 : l2sq (gam S (mact (bigW S) u - mact (bigB S) u)) ≤
      2 * ‖mact (bigW S) u - mact (bigB S) u‖ ^ 2 := l2sq_gam_le S (card_sq_le16 S hS) _ hTL
  have h2 := l2sq_gam_AB S hS u hu
  have hsplit : (fun U => gam S (mact (bigW S) u - mact (bigA S) u) U) =
      fun U => gam S (mact (bigW S) u - mact (bigB S) u) U -
        gam S (mact (bigA S) u - mact (bigB S) u) U := by
    funext U
    rw [← gam_sub]
    congr 1
    abel
  apply l2_le_of_l2sq_le _ _ (by positivity)
  rw [hsplit]
  have hWB2 : ‖mact (bigW S) u - mact (bigB S) u‖ ^ 2 ≤ (2 * (S.card : ℝ) / d * ‖u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hWB 2
  calc l2sq (fun U => gam S (mact (bigW S) u - mact (bigB S) u) U -
        gam S (mact (bigA S) u - mact (bigB S) u) U)
      ≤ 2 * l2sq (gam S (mact (bigW S) u - mact (bigB S) u)) +
          2 * l2sq (gam S (mact (bigA S) u - mact (bigB S) u)) :=
        l2sq_sub_le _ _ (gam_continuous _ _) (gam_continuous _ _)
    _ ≤ 2 * (2 * (2 * (S.card : ℝ) / d * ‖u‖) ^ 2) + 2 * (5 / d * ‖u‖ ^ 2) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) (by norm_num)
        · exact mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = (16 * (S.card : ℝ) ^ 2 / (d : ℝ) ^ 2 + 10 / d) * ‖u‖ ^ 2 := by ring
    _ ≤ (16 / Real.sqrt d * ‖u‖) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hd.le]
        gcongr
        have h3 : 16 * (S.card : ℝ) ^ 2 / (d : ℝ) ^ 2 ≤ 1 / d := by
          rw [div_le_div_iff₀ (by positivity) hd]
          nlinarith
        have h4 : (16 : ℝ) ^ 2 / d = 1 / d + 255 / d := by ring
        have h5 : (10 : ℝ) / d ≤ 255 / d := by gcongr; norm_num
        rw [h4]
        exact add_le_add h3 h5

/-- Private core for the single block: the polar part is isometric and `4k/d²`-close to `B_i`. -/
private theorem blkV_core (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (i : Fin d)
    (hi : i ∈ S) (u : Ten d M) (hu : u ∈ retDom (M := M) S i) :
    ‖mact (blkV S i) u‖ = ‖u‖ ∧
      ‖mact (blkV S i) u - mact (blkB S i) u‖ ≤ 4 * (S.card : ℝ) / (d : ℝ) ^ 2 * ‖u‖ := by
  have hd : (0 : ℝ) < d := dpos_real
  have hk := card_sq_le S hS
  have hk1 : (1 : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
  have hd1 : (1 : ℝ) ≤ d := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hε : 4 * (S.card : ℝ) / (d : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    have h1 : (S.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by nlinarith
    have h2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    nlinarith
  exact polar_main (blkB S i) (retDom (M := M) S i) (4 * (S.card : ℝ) / (d : ℝ) ^ 2)
    (by positivity) hε (fun x hx => blkB_gram S hS i hi x hx) (blkB_adj_mem S i) u hu

/-- The single-block polar part `V_i` is isometric on the return domain with traceless output,
and `‖V_i - A_i‖ ≤ 4√k/d` there. -/
theorem blkV_props (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (i : Fin d) (hi : i ∈ S)
    (u : Ten d M) (hu : u ∈ retDom (M := M) S i) :
    ‖mact (blkV S i) u‖ = ‖u‖ ∧ IsTL S (mact (blkV S i) u) ∧
      ‖mact (blkV S i) u - mact (insMat i) u‖ ≤ 4 * Real.sqrt S.card / d * ‖u‖ := by
  have hd : (0 : ℝ) < d := dpos_real
  have hk := card_sq_le S hS
  have hk1 : (1 : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
  obtain ⟨hV1, hV2⟩ := blkV_core S hS i hi u hu
  refine ⟨hV1, ?_, ?_⟩
  · show IsTL S (mact (polarPart (blkB S i)) u)
    rw [polarPart, mact_mul]
    exact blkB_tl S i _
  · have hAB := ins_sub_blkB S hS i hi u hu
    set s := Real.sqrt (S.card : ℝ) with hs_def
    have hs2 : s ^ 2 = S.card := Real.sq_sqrt (Nat.cast_nonneg _)
    have hs1 : 1 ≤ s := by
      rw [hs_def]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt S.card := Real.sqrt_le_sqrt hk1
    calc ‖mact (blkV S i) u - mact (insMat i) u‖
        = ‖(mact (blkV S i) u - mact (blkB S i) u) -
            (mact (insMat i) u - mact (blkB S i) u)‖ := by
          congr 1
          abel
      _ ≤ ‖mact (blkV S i) u - mact (blkB S i) u‖ +
            ‖mact (insMat i) u - mact (blkB S i) u‖ := norm_sub_le _ _
      _ ≤ 4 * (S.card : ℝ) / (d : ℝ) ^ 2 * ‖u‖ + 2 * s / d * ‖u‖ := add_le_add hV2 hAB
      _ ≤ 4 * s / d * ‖u‖ := by
          have h3 : 4 * (S.card : ℝ) / (d : ℝ) ^ 2 ≤ 2 * s / d := by
            rw [div_le_div_iff₀ (by positivity) hd, ← hs2]
            have h4 : 2 * s ≤ d := by nlinarith
            have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * s * d)
            nlinarith
          have h5 : 4 * (S.card : ℝ) / (d : ℝ) ^ 2 + 2 * s / d ≤ 4 * s / d := by
            have : 4 * s / d = 2 * s / d + 2 * s / d := by ring
            linarith
          exact (add_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))

/-- Single-block version of the third bound: `‖Γ_S (V_i - A_i) u‖ ≤ 9/√d ‖u‖`. -/
theorem gam_blkV_sub_ins (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (i : Fin d)
    (hi : i ∈ S) (u : Ten d M) (hu : u ∈ retDom (M := M) S i) :
    l2 (fun U => gam S (mact (blkV S i) u - mact (insMat i) u) U) ≤ 9 / Real.sqrt d * ‖u‖ := by
  have hd : (0 : ℝ) < d := dpos_real
  have hk := card_sq_le S hS
  obtain ⟨_, hV2⟩ := blkV_core S hS i hi u hu
  have hTL : IsTL S (mact (blkV S i) u - mact (blkB S i) u) :=
    Submodule.sub_mem _ (blkV_props S hS i hi u hu).2.1 (blkB_tl S i u)
  have h1 : l2sq (gam S (mact (blkV S i) u - mact (blkB S i) u)) ≤
      2 * ‖mact (blkV S i) u - mact (blkB S i) u‖ ^ 2 := l2sq_gam_le S (card_sq_le16 S hS) _ hTL
  have h2 := l2sq_gam_AB S hS (embedBlk i u) (embedBlk_mem S i hi u hu)
  rw [bigA_embedBlk S i hi u hu, bigB_embedBlk S i hi u hu, norm_embedBlk,
    ← blkB_apply S i u hu] at h2
  have hsplit : (fun U => gam S (mact (blkV S i) u - mact (insMat i) u) U) =
      fun U => gam S (mact (blkV S i) u - mact (blkB S i) u) U -
        gam S (mact (insMat i) u - mact (blkB S i) u) U := by
    funext U
    rw [← gam_sub]
    congr 1
    abel
  apply l2_le_of_l2sq_le _ _ (by positivity)
  rw [hsplit]
  have hV3 : ‖mact (blkV S i) u - mact (blkB S i) u‖ ^ 2 ≤
      (4 * (S.card : ℝ) / (d : ℝ) ^ 2 * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hV2 2
  calc l2sq (fun U => gam S (mact (blkV S i) u - mact (blkB S i) u) U -
        gam S (mact (insMat i) u - mact (blkB S i) u) U)
      ≤ 2 * l2sq (gam S (mact (blkV S i) u - mact (blkB S i) u)) +
          2 * l2sq (gam S (mact (insMat i) u - mact (blkB S i) u)) :=
        l2sq_sub_le _ _ (gam_continuous _ _) (gam_continuous _ _)
    _ ≤ 2 * (2 * (4 * (S.card : ℝ) / (d : ℝ) ^ 2 * ‖u‖) ^ 2) + 2 * (5 / d * ‖u‖ ^ 2) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) (by norm_num)
        · exact mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = (64 * (S.card : ℝ) ^ 2 / (d : ℝ) ^ 4 + 10 / d) * ‖u‖ ^ 2 := by ring
    _ ≤ (9 / Real.sqrt d * ‖u‖) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hd.le]
        gcongr
        have hd1 : (1 : ℝ) ≤ d := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
        have h3 : 64 * (S.card : ℝ) ^ 2 / (d : ℝ) ^ 4 ≤ 1 / d := by
          rw [div_le_div_iff₀ (by positivity) hd]
          have : (d : ℝ) ≤ (d : ℝ) ^ 4 := by
            calc (d : ℝ) = d * 1 * 1 * 1 := by ring
              _ ≤ d * d * d * d := by gcongr
              _ = (d : ℝ) ^ 4 := by ring
          have h5 : 400 * (S.card : ℝ) ^ 2 * d ≤ d * d := mul_le_mul_of_nonneg_right hk hd.le
          have h6 : (d : ℝ) * d ≤ (d : ℝ) ^ 4 := by nlinarith
          nlinarith
        have h4 : (9 : ℝ) ^ 2 / d = 1 / d + 80 / d := by ring
        have h5 : (10 : ℝ) / d ≤ 80 / d := by gcongr; norm_num
        rw [h4]
        exact add_le_add h3 h5

end

end Indefinite.HM
