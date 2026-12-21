import Indefinite.V2RecordPathZeroPad

/-!
# Exact two-path Kraus operator

The first coin acts before the outward pad. The second acts before the
transposed return pad. The averaged live output includes both coherences.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.V2.PathZero

noncomputable section

variable {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (S : TC.Sectors k D)

/-- The exact low-regime two-block operator for one joint sample. -/
def lowK (p : ℝ) (L R : Bool → LC.U (TC.Dat k)) (U : LC.Pair (TC.Dat k))
    (s : LowSample k) : CMatrix (Fin D) :=
  S.coreOp (Matrix.single .one .zero 1) 1
    (keyPad s.2 * (L s.1.1 : CMatrix (TC.Dat k))) +
  (Real.sqrt p : ℂ) • ∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1)
    (Matrix.single h h 1) ((U.get h : CMatrix (TC.Dat k)) *
      ((keyPad s.2)ᵀ * (R s.1.2 : CMatrix (TC.Dat k))))

/-- The two independent conditional means at box A. At box B substitute
`Y` for `X` and `Zᵀ` for `Z`. -/
def LowCoins (η : ℝ) (X Z : LC.U (TC.Dat k ⊕ κ)) (L R : Bool → LC.U (TC.Dat k)) : Prop :=
  (1 / 2 : ℂ) • ∑ b : Bool, (L b : CMatrix (TC.Dat k)) = (η : ℂ) • (TC.block X)ᴴᵀ ∧
  (1 / 2 : ℂ) • ∑ b : Bool, (R b : CMatrix (TC.Dat k)) = (TC.block Z)ᴴ

/-- Uniform average over the two independent signs and the shared key. -/
def lowKAvg (p : ℝ) (L R : Bool → LC.U (TC.Dat k)) (U : LC.Pair (TC.Dat k))
    (ρ : CMatrix (Fin D)) : CMatrix (Fin D) :=
  (Fintype.card (LowSample k) : ℂ)⁻¹ •
    ∑ s : LowSample k, lowK S p L R U s * ρ * (lowK S p L R U s)ᴴ

private theorem sum_sum_sum_pull {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (f : α → β → γ → M) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  calc (∑ a, ∑ b, ∑ c, f a b c)
      = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

private theorem sum_single_eq_mat (A : CMatrix (TC.Dat k)) :
    ∑ u : TC.Dat k, ∑ a : TC.Dat k, A a u • Matrix.single a u (1 : ℂ) = A := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro a _ ha; simp [ha]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro u _ hu
    exact Finset.sum_eq_zero fun a _ => by simp [hu]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Exact identification of `E[K ρ Kᴴ]` with the live output of the
tagged purification, valid for the entire joint live block. -/
theorem lowKAvg_eq {p η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (Xh Zh : LC.U (TC.Dat k ⊕ κ)) (U : LC.Pair (TC.Dat k))
    (L R : Bool → LC.U (TC.Dat k)) (hCoins : LowCoins η Xh Zh L R)
    (ρ : CMatrix (Fin D)) :
    lowKAvg S p L R U (liveProj S * ρ * liveProj S) =
      liveProj S *
        MatrixMap.ofKraus (TC.krausOf (LC.box1 S p η 1 Xh Zh U).iso) (liveProj S * ρ * liveProj S) *
        liveProj S := by
  obtain ⟨hL, hR⟩ := hCoins
  let box := LC.box1 S p η 1 Xh Zh U
  -- Coefficients on live branches `(Dat × Dat) ⊕ (Dat × Dat)`
  let β := (TC.Dat k × TC.Dat k) ⊕ (TC.Dat k × TC.Dat k)
  let B : β → CMatrix (Fin D) := Sum.elim (fun p => box.B (.out p.1 p.2))
    (fun p => box.B (.ret p.1 p.2))
  let outCoef : TC.Dat k × TC.Dat k → LowSample k → ℂ := fun p s =>
    ((L s.1.1 : CMatrix (TC.Dat k))ᵀ * scaledPad s.2) p.1 p.2
  let retCoef : TC.Dat k × TC.Dat k → LowSample k → ℂ := fun p s =>
    (scaledPad s.2 * (R s.1.2 : CMatrix (TC.Dat k))) p.2 p.1
  let F : β → LowSample k → ℂ := Sum.elim outCoef retCoef
  have hK : ∀ s : LowSample k, lowK S p L R U s = ∑ b : β, F b s • B b := by
    intro s
    have hsqrt : (Real.sqrt (2 ^ k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hout_sum : ∑ p : TC.Dat k × TC.Dat k, outCoef p s • box.B (.out p.1 p.2) =
        S.coreOp (Matrix.single .one .zero 1) 1
          (keyPad s.2 * (L s.1.1 : CMatrix (TC.Dat k))) := by
      let Q := keyPad s.2 * (L s.1.1 : CMatrix (TC.Dat k))
      rw [Fintype.sum_prod_type]
      have ht : ∀ j v : TC.Dat k, outCoef (j, v) s • box.B (.out j v) =
          S.coreOp (Matrix.single .one .zero 1) 1 (Q v j • Matrix.single v j 1) := by
        intro j v
        have hoc : outCoef (j, v) s = (Real.sqrt (2 ^ k) : ℂ) * Q v j := by
          simp only [outCoef, scaledPad, Q, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
            ← Matrix.transpose_mul, Matrix.transpose_apply]
        rw [hoc]
        simp only [box, LC.box1, Real.sqrt_one, Complex.ofReal_one, one_mul,
          smul_smul, TC.Sectors.coreOp_smul_right]
        congr 1
        rw [mul_comm _ (Real.sqrt (2 ^ k) : ℂ)⁻¹, ← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]
      simp_rw [ht, ← LC.LCFamily1Aux.coreOp_sum_right]
      congr 1
      exact sum_single_eq_mat Q
    have hret_sum : ∑ p : TC.Dat k × TC.Dat k, retCoef p s • box.B (.ret p.1 p.2) =
        (Real.sqrt p : ℂ) • ∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1)
          (Matrix.single h h 1)
          ((U.get h : CMatrix (TC.Dat k)) *
            ((keyPad s.2)ᵀ *
              (R s.1.2 : CMatrix (TC.Dat k)))) := by
      let Q := (keyPad s.2)ᵀ * (R s.1.2 : CMatrix (TC.Dat k))
      rw [Fintype.sum_prod_type]
      have ht : ∀ u a : TC.Dat k, retCoef (u, a) s • box.B (.ret u a) =
          (Real.sqrt p : ℂ) • ∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1)
            (Matrix.single h h 1)
            ((U.get h : CMatrix (TC.Dat k)) * (Q a u • Matrix.single a u 1)) := by
        intro u a
        have hrc : retCoef (u, a) s = (Real.sqrt (2 ^ k) : ℂ) * Q a u := by
          simp only [retCoef, scaledPad, Q, Matrix.smul_mul, Matrix.smul_apply,
            smul_eq_mul]
        rw [hrc]
        simp only [box, LC.box1, Real.sqrt_one, Complex.ofReal_one, one_mul, smul_smul,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Matrix.mul_smul, TC.Sectors.coreOp_smul_right, smul_smul]
        congr 1
        have hmul : (Real.sqrt (2 ^ k) : ℂ) * Q a u *
            ((Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) = (Real.sqrt p : ℂ) * Q a u := by
          field_simp [hsqrt]
        exact hmul
      simp_rw [ht, ← Finset.smul_sum]
      congr 1
      rw [sum_sum_sum_pull]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp_rw [← LC.LCFamily1Aux.coreOp_sum_right, ← Finset.mul_sum]
      rw [sum_single_eq_mat Q]
    rw [Fintype.sum_sum_type]
    change lowK S p L R U s =
      (∑ p : TC.Dat k × TC.Dat k, outCoef p s • box.B (.out p.1 p.2)) +
      (∑ p : TC.Dat k × TC.Dat k, retCoef p s • box.B (.ret p.1 p.2))
    rw [hout_sum, hret_sum]
    rfl
  have hmeanL : ∀ a j : TC.Dat k,
      av (fun b : Bool => star ((L b : CMatrix (TC.Dat k)) a j)) = ((η : ℂ) • TC.block Xh) a j := by
    intro a j
    rw [av_star]
    have hav : av (fun b : Bool => (L b : CMatrix (TC.Dat k)) a j) =
        ((η : ℂ) • (TC.block Xh)ᴴᵀ) a j := by
      rw [← hL]
      simp [av]
    rw [hav]
    simp [Matrix.conjTranspose_apply]
  have hmeanR : ∀ v u : TC.Dat k,
      av (fun b : Bool => (R b : CMatrix (TC.Dat k)) v u) = (TC.block Zh)ᴴ v u := by
    intro v u
    rw [← hR]
    simp [av]
  have hmom_oo : ∀ p q : TC.Dat k × TC.Dat k,
      av (fun s : LowSample k => star (outCoef p s) * outCoef q s) =
        box.gram (.out p.1 p.2) (.out q.1 q.2) := by
    intro ⟨j, v⟩ ⟨j', v'⟩
    change av (fun s : LowSample k =>
      star (((L s.1.1 : CMatrix (TC.Dat k))ᵀ * scaledPad s.2) j v) *
        (((L s.1.1 : CMatrix (TC.Dat k))ᵀ * scaledPad s.2) j' v')) = _
    rw [av_prod]
    dsimp only
    simp_rw [moment_out scaledPad scaledPad_moment]
    rw [av_const]
    simp [box, LC.box1, LC.envP_orthonormal hη]
  have hmom_rr : ∀ p q : TC.Dat k × TC.Dat k,
      av (fun s : LowSample k => star (retCoef p s) * retCoef q s) =
        box.gram (.ret p.1 p.2) (.ret q.1 q.2) := by
    intro ⟨u, a⟩ ⟨u', a'⟩
    change av (fun s : LowSample k =>
      star ((scaledPad s.2 * (R s.1.2 : CMatrix (TC.Dat k))) a u) *
      (scaledPad s.2 * (R s.1.2 : CMatrix (TC.Dat k))) a' u') = _
    rw [av_prod]
    dsimp only
    simp_rw [moment_ret scaledPad scaledPad_moment]
    rw [av_const]
    simp only [and_comm]
    simp [box, LC.box1, LC.envC_orthonormal hη]
  have hmom_or : ∀ p q : TC.Dat k × TC.Dat k,
      av (fun s : LowSample k => star (outCoef p s) * retCoef q s) =
        box.gram (.out p.1 p.2) (.ret q.1 q.2) := by
    intro ⟨j, v⟩ ⟨u, a⟩
    change av (fun s : LowSample k =>
      star (((L s.1.1 : CMatrix (TC.Dat k))ᵀ * scaledPad s.2) j v) *
        (scaledPad s.2 * (R s.1.2 : CMatrix (TC.Dat k))) a u) = _
    rw [av_prod]
    dsimp only
    simp_rw [moment_cross scaledPad scaledPad_moment]
    rw [av_prod]
    dsimp only
    simp_rw [av_smul]
    rw [av_mul, hmeanL, hmeanR]
    simp [box, LC.box1, LC.inner_envP_envC hη.1, Matrix.conjTranspose_apply]
  have hmom_ro : ∀ p q : TC.Dat k × TC.Dat k,
      av (fun s : LowSample k => star (retCoef p s) * outCoef q s) =
        box.gram (.ret p.1 p.2) (.out q.1 q.2) := by
    intro p q
    rw [av_conj_sym, hmom_or]
    simp only [TC.EnvBox.gram_apply, dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hLHS : lowKAvg S p L R U (liveProj S * ρ * liveProj S) =
      ∑ b : β, ∑ c : β, av (fun s => star (F c s) * F b s) •
        (B b * (liveProj S * ρ * liveProj S) * (B c)ᴴ) :=
    av_sandwich_eq_gram (lowK S p L R U) B F hK _
  -- Evaluate RHS via TC.EnvBox.channel_eq_gram and Br1.sum_univ
  have hliveB : ∀ b : LC.Br1 k,
      liveProj S * box.B b = match b with
        | .out j v => box.B (.out j v)
        | .ret u a => box.B (.ret u a)
        | _ => 0 := by
    intro b
    cases b with
    | out j v =>
      simp only [box, LC.box1, Matrix.mul_smul, liveProj, TC.Sectors.pathProj, add_mul,
        TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .one by decide),
        TC.Sectors.coreOp_zero_left, mul_one, Matrix.one_mul, smul_zero, zero_add]
    | ret u a =>
      simp only [box, LC.box1, Matrix.mul_smul, Finset.mul_sum, liveProj, TC.Sectors.pathProj,
        add_mul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .zero by decide),
        TC.Sectors.coreOp_zero_left, mul_one, Matrix.one_mul, Finset.sum_const_zero, smul_zero,
        add_zero]
    | fail u =>
      simp only [box, LC.box1, Matrix.mul_smul, liveProj, TC.Sectors.pathProj, add_mul,
        TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .bot by decide),
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .bot by decide),
        TC.Sectors.coreOp_zero_left, add_zero, smul_zero]
    | idle => simp [box, LC.box1]
    | bot => simp [box, LC.box1, liveProj_mul_bot]
    | unused => simp [box, LC.box1, liveProj_mul_unused]
  have hRHS : liveProj S *
        MatrixMap.ofKraus (TC.krausOf box.iso) (liveProj S * ρ * liveProj S) * liveProj S =
      ∑ b : β, ∑ c : β, av (fun s => star (F c s) * F b s) •
        (B b * (liveProj S * ρ * liveProj S) * (B c)ᴴ) := by
    rw [TC.EnvBox.krausOf_iso, TC.EnvBox.channel_eq_gram, TC.gramMap_apply,
      Finset.mul_sum, Finset.sum_mul]
    have hpush : ∀ b : LC.Br1 k,
        liveProj S * (∑ c : LC.Br1 k, box.gram c b • (box.B b * (liveProj S * ρ * liveProj S) *
          (box.B c)ᴴ)) * liveProj S =
        ∑ c : LC.Br1 k, box.gram c b •
          ((liveProj S * box.B b) * (liveProj S * ρ * liveProj S) * (liveProj S * box.B c)ᴴ) := by
      intro b
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul, conjTranspose_liveProj]
      simp only [Matrix.mul_assoc]
    simp_rw [hpush]
    simp only [LC.Br1.sum_univ, hliveB, zero_mul, Matrix.conjTranspose_zero, mul_zero,
      smul_zero, Finset.sum_const_zero, add_zero]
    dsimp only [β]
    simp only [F, B, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
      hmom_oo, hmom_rr, hmom_or, hmom_ro]
  rw [hLHS, hRHS]

end

end Indefinite.V2.PathZero
