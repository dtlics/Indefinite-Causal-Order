import Indefinite.HMSchurA

/-!
# Lemma 7 blueprint, Haar engine 2: Schur–Weyl duality

The double commutant step.  View `(ℂ^d)^{⊗N}` as a module over the group algebra `ℂ[S_N]`
through `permOp`.  By Maschke's theorem it is semisimple, so the Jacobson density theorem
(`Module.Finite.toModuleEnd_moduleEnd_surjective` in Mathlib) shows that every operator commuting
with the commutant of the `P_σ` is the action of an element of `ℂ[S_N]`, i.e. lies in the span
of the `P_σ`.  Together with `HMSchurA` this is Schur–Weyl duality (`schur_weyl`).
-/

open Matrix QIT

/-!
## Auxiliary material: the double commutant theorem for a finite group of matrices

Instead of the Jacobson density theorem, the proof below uses the classical finite-dimensional
argument (Maschke averaging and amplification), written with matrices.

* `HMSchurBAux.amplify`: if a linear map `T` on matrices commutes with left multiplication by
  every `P c`, then it commutes with left multiplication by every `X` in the double commutant of
  the `P c`.  (The "column blocks" of `T` commute with all `P c`, hence with `X`.)
* `HMSchurBAux.mem_span_of_bicommutant`: for a finite group `G` represented by matrices `P g`,
  Maschke's averaging of a linear projection onto `span (range P)` gives a projection `T` that
  commutes with left multiplication by the `P g`; then `T X = |G| • X` lies in the span.
-/

namespace Indefinite.HMSchurBAux

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The vector `v` placed in column `k` of an otherwise zero matrix. -/
def colEmb (k : ι) : (ι → ℂ) →ₗ[ℂ] Matrix ι ι ℂ where
  toFun v := Matrix.of fun i l => if l = k then v i else 0
  map_add' v w := by
    ext i l
    by_cases h : l = k <;> simp [h]
  map_smul' c v := by
    ext i l
    by_cases h : l = k <;> simp [h]

/-- Column `j` of a matrix. -/
def colOf (j : ι) : Matrix ι ι ℂ →ₗ[ℂ] (ι → ℂ) where
  toFun M i := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem colEmb_apply (k : ι) (v : ι → ℂ) (i l : ι) :
    colEmb k v i l = if l = k then v i else 0 := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem colOf_apply (j : ι) (M : Matrix ι ι ℂ) (i : ι) : colOf j M i = M i j := rfl

theorem colEmb_mulVec (k : ι) (P : Matrix ι ι ℂ) (v : ι → ℂ) :
    colEmb k (P *ᵥ v) = P * colEmb k v := by
  ext i l
  rw [colEmb_apply, Matrix.mul_apply]
  by_cases h : l = k
  · simp [colEmb_apply, h, Matrix.mulVec, dotProduct]
  · simp [colEmb_apply, h]

omit [DecidableEq ι] in
theorem colOf_mul (j : ι) (P M : Matrix ι ι ℂ) : colOf j (P * M) = P *ᵥ colOf j M := by
  ext i
  simp [colOf_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem sum_colEmb (M : Matrix ι ι ℂ) : ∑ k, colEmb k (fun i => M i k) = M := by
  ext i l
  simp [Matrix.sum_apply, colEmb_apply]

/-- The `(j, k)` column block of a linear map on matrices. -/
def blk (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (j k : ι) : Matrix ι ι ℂ :=
  LinearMap.toMatrix' (colOf j ∘ₗ T ∘ₗ colEmb k)

theorem blk_mulVec (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (j k : ι) (v : ι → ℂ) :
    blk T j k *ᵥ v = colOf j (T (colEmb k v)) := by
  rw [blk, LinearMap.toMatrix'_mulVec]
  rfl

/-- Amplification: a linear map on matrices commuting with left multiplication by every `P c`
commutes with left multiplication by every element of the double commutant of the `P c`. -/
theorem amplify {κ : Type*} (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (P : κ → Matrix ι ι ℂ)
    (hT : ∀ c M, T (P c * M) = P c * T M) (X : Matrix ι ι ℂ)
    (hX : ∀ Y : Matrix ι ι ℂ, (∀ c, Commute Y (P c)) → Commute X Y) (M : Matrix ι ι ℂ) :
    T (X * M) = X * T M := by
  have hYP : ∀ j k c, Commute (blk T j k) (P c) := by
    intro j k c
    rw [commute_iff_eq, Matrix.ext_iff_mulVec]
    intro v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, blk_mulVec, blk_mulVec, colEmb_mulVec,
      hT, colOf_mul]
  have hXY : ∀ j k v, colOf j (T (colEmb k (X *ᵥ v))) = X *ᵥ colOf j (T (colEmb k v)) := by
    intro j k v
    rw [← blk_mulVec, ← blk_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      (hX _ (hYP j k)).eq]
  have key : ∀ j, colOf j (T (X * M)) = colOf j (X * T M) := by
    intro j
    rw [← sum_colEmb M, Finset.mul_sum, colOf_mul]
    simp only [map_sum]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← colEmb_mulVec, hXY]
  ext i j
  exact congrFun (key j) i

/-- The double commutant theorem for a finite group `G` acting through matrices `P g`. -/
theorem mem_span_of_bicommutant {G : Type*} [Group G] [Fintype G] (P : G → Matrix ι ι ℂ)
    (hPmul : ∀ g h, P g * P h = P (g * h)) (hPone : P 1 = 1) (X : Matrix ι ι ℂ)
    (hX : ∀ Y : Matrix ι ι ℂ, (∀ g, Commute Y (P g)) → Commute X Y) :
    X ∈ Submodule.span ℂ (Set.range P) := by
  set A := Submodule.span ℂ (Set.range P) with hA
  have hPA : ∀ g, P g ∈ A := fun g => Submodule.subset_span ⟨g, rfl⟩
  have hmulA : ∀ g, ∀ a ∈ A, P g * a ∈ A := by
    intro g a ha
    have hle : A ≤ A.comap (LinearMap.mulLeft ℂ (P g)) := by
      rw [hA, Submodule.span_le]
      rintro _ ⟨h, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, hPmul]
      exact Submodule.subset_span ⟨g * h, rfl⟩
    exact Submodule.mem_comap.mp (hle ha)
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective A.subtype (Submodule.ker_subtype A)
  have hπA : ∀ a (ha : a ∈ A), ((π a : A) : Matrix ι ι ℂ) = a := by
    intro a ha
    have h := LinearMap.congr_fun hπ ⟨a, ha⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at h
    rw [h]
  obtain ⟨T, hTapp⟩ : ∃ T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ,
      ∀ M, T M = ∑ g : G, P g * ((π (P g⁻¹ * M) : A) : Matrix ι ι ℂ) :=
    ⟨∑ g : G, LinearMap.mulLeft ℂ (P g) ∘ₗ A.subtype ∘ₗ π ∘ₗ LinearMap.mulLeft ℂ (P g⁻¹),
      fun M => by simp [LinearMap.sum_apply]⟩
  have hT : ∀ h M, T (P h * M) = P h * T M := by
    intro h M
    rw [hTapp, hTapp, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
    simp only [Equiv.coe_mulLeft]
    have e1 : P g⁻¹ * (P h * M) = P (h⁻¹ * g)⁻¹ * M := by
      rw [← mul_assoc, hPmul, _root_.mul_inv_rev, inv_inv]
    have e2 : P h * P (h⁻¹ * g) = P g := by
      rw [hPmul, mul_inv_cancel_left]
    rw [e1, ← mul_assoc (P h), e2]
  have hT1 : T 1 = (Fintype.card G : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [hTapp]
    have h1 : ∀ g : G, P g * ((π (P g⁻¹ * 1) : A) : Matrix ι ι ℂ) = 1 := by
      intro g
      rw [mul_one, hπA _ (hPA _), hPmul, mul_inv_cancel, hPone]
    simp only [h1, Finset.sum_const, Finset.card_univ]
    exact (Nat.cast_smul_eq_nsmul ℂ _ _).symm
  have hTX : T X = (Fintype.card G : ℂ) • X := by
    have h := amplify T P hT X hX 1
    rw [mul_one, hT1, Matrix.mul_smul, mul_one] at h
    exact h
  have hTA : T X ∈ A := by
    rw [hTapp]
    exact Submodule.sum_mem _ fun g _ => hmulA g _ (π _).2
  rw [hTX] at hTA
  haveI : Nonempty G := ⟨1⟩
  exact (Submodule.smul_mem_iff A (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mp hTA

end

end Indefinite.HMSchurBAux

namespace Indefinite.HM

noncomputable section

variable {d : ℕ}

/-- Double commutant of the permutation operators. -/
theorem mem_span_permOp_of_bicommutant (N : ℕ) (X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
    (hX : ∀ Y : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ,
      (∀ σ : Equiv.Perm (Fin N), Commute Y (permOp N σ)) → Commute X Y) :
    X ∈ Submodule.span ℂ (Set.range (permOp (d := d) N)) := by
  exact HMSchurBAux.mem_span_of_bicommutant (permOp (d := d) N) (permOp_mul N) (permOp_one N) X hX

/-- **Schur–Weyl duality.** An operator commuting with every `U^{⊗N}` is a linear combination of
permutation operators. -/
theorem schur_weyl (N : ℕ) (X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
    (hX : ∀ U : UG d, Commute X (tpow N (U : Matrix (Fin d) (Fin d) ℂ))) :
    X ∈ Submodule.span ℂ (Set.range (permOp (d := d) N)) := by
  exact mem_span_permOp_of_bicommutant N X fun Y hY =>
    commute_of_perm_invariant N X (commute_tpow_of_unitary N X hX) Y hY

end

end Indefinite.HM
