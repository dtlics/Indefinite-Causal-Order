import Indefinite.V2FiniteWords

/-!
# Lemma 13 with the environments of the actual B calls

The spectator register in the crossing lemma may contain the returned ports and
all private Kraus labels. We project onto the joint pure state after applying B
to every port. Compression recovers the partial expectation used in the moment
bound. This supplies a concrete instance of the finite-word estimates.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix

namespace Indefinite.UB

noncomputable section

/-- Retained halves, returned ports and one private record per call to B. -/
abbrev PostBReg (d N' : ℕ) (J : Type*) :=
  BReg d N' × (Fin (N' + 1) → J)

instance instDecidableEqPostBReg (d N' : ℕ) (J : Type*) [DecidableEq J] :
    DecidableEq (PostBReg d N' J) :=
  inferInstanceAs (DecidableEq (BReg d N' × (Fin (N' + 1) → J)))

/-- Group the three registers of the purified program together. -/
def postBAssoc (d N' : ℕ) (J : Type*) :
    AReg d N' J ≃ Fin d × PostBReg d N' J where
  toFun p := (p.1.1.1, ((p.1.1.2, p.1.2), p.2))
  invFun p := (((p.1, p.2.1.1), p.2.1.2), p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Orthogonal projection onto the complete post-call program vector. -/
def postBProj {d : ℕ} [NeZero d] (N' : ℕ) {J : Type*}
    (B : J → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (PostBReg d N' J) (PostBReg d N' J) ℂ :=
  Matrix.of fun p q =>
    progCalls (middleData d N').rt B p.1.1 p.1.2 p.2 *
    star (progCalls (middleData d N').rt B q.1.1 q.1.2 q.2)

/-- D acts on the target and retained halves only, in the original register order. -/
def postDRaw (d N' : ℕ) [NeZero d] (J : Type*) [DecidableEq J] :
    Matrix (AReg d N' J) (AReg d N' J) ℂ :=
  (Dop d N' ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) ⊗ₖ
    (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)

/-- D on the target and full program, with the identity on the outputs and environments. -/
def postD (d N' : ℕ) [NeZero d] (J : Type*) [DecidableEq J] :
    Matrix (Fin d × PostBReg d N' J) (Fin d × PostBReg d N' J) ℂ :=
  Matrix.reindex (postBAssoc d N' J) (postBAssoc d N' J) (postDRaw d N' J)

private theorem postReindexMul {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (K L : Matrix α α ℂ) :
    Matrix.reindex e e K * Matrix.reindex e e L = Matrix.reindex e e (K * L) := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

section Program

variable {d : ℕ} [NeZero d] (N' : ℕ) {J : Type*}
  {B : J → Matrix (Fin d) (Fin d) ℂ}

theorem postBProj_isHermitian : (postBProj N' B).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, postBProj, Matrix.of_apply, star_mul', star_star, mul_comm]

/-- The projection tensored with the identity on the target equals T_B T_B†
after reordering. The Kraus indices in T_B are retained in this equality. -/
theorem one_kronecker_postBProj :
    (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ postBProj N' B =
      Matrix.reindex (postBAssoc d N' J) (postBAssoc d N' J)
        ((middleData d N').progT B * ((middleData d N').progT B)ᴴ) := by
  ext ⟨a', p'⟩ ⟨a, p⟩
  change ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ postBProj N' B) (a', p') (a, p) =
    ((middleData d N').progT B * ((middleData d N').progT B)ᴴ)
      (((a', p'.1.1), p'.1.2), p'.2) (((a, p.1.1), p.1.2), p.2)
  rw [Matrix.mul_apply, Fintype.sum_eq_single a']
  · simp only [Matrix.conjTranspose_apply, PortData.progT_apply, if_true,
      Matrix.kronecker_apply, Matrix.one_apply, postBProj, Matrix.of_apply]
    by_cases h : a' = a
    · simp only [h, if_true, one_mul]
    · simp only [h, Ne.symm h, if_false, star_zero, mul_zero, zero_mul]
  · intro c hc
    simp only [PortData.progT_apply, if_neg (Ne.symm hc), zero_mul]

variable [Fintype J] [DecidableEq J]

theorem postBProj_mul_self (hB : ∑ j, (B j)ᴴ * B j = 1) :
    postBProj N' B * postBProj N' B = postBProj N' B := by
  have h : ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ postBProj N' B) *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ postBProj N' B) =
      (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ postBProj N' B := by
    rw [one_kronecker_postBProj, postReindexMul, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((middleData d N').progT B)ᴴ,
      (middleData d N').progT_isometry hB, Matrix.one_mul]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul] at h
  ext p q
  simpa only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul] using
    congrFun (congrFun h ((0 : Fin d), p)) ((0 : Fin d), q)

theorem postD_isHermitian : (postD d N' J).IsHermitian := by
  show (postD d N' J)ᴴ = postD d N' J
  rw [postD, postDRaw, Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_one,
    Dop_isHermitian.eq]

theorem norm_postD_le : ‖postD d N' J‖ ≤ 1 / 4 := by
  rw [postD, TC.norm_reindex, postDRaw]
  exact (TC.norm_kronecker_one_le _).trans ((TC.norm_kronecker_one_le _).trans norm_Dop_le)

/-- The zero-mean identity remains exact with all private registers present. -/
theorem postBProj_mul_postD_mul_postBProj (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ postBProj N' B) * postD d N' J *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ postBProj N' B) = 0 := by
  let T := (middleData d N').progT B
  have h : Tᴴ * postDRaw d N' J * T = 0 :=
    ((middleData d N').progT_expect hB (Dop d N')).trans expect_Dop
  have hz : T * Tᴴ * postDRaw d N' J * (T * Tᴴ) = 0 := by
    calc
      _ = T * (Tᴴ * postDRaw d N' J * T) * Tᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]
  rw [one_kronecker_postBProj, postD, postReindexMul, postReindexMul, hz]
  <;> rfl

/-- The small norm of D on the projected state follows from the second moment. -/
theorem norm_postD_mul_postBProj_le (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ‖postD d N' J * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ postBProj N' B)‖ ≤
      2.8868 * aB d N' := by
  rw [one_kronecker_postBProj, postD, postReindexMul, TC.norm_reindex,
    ← Matrix.mul_assoc, TC.norm_mul_proj ((middleData d N').progT_isometry hB)]
  exact norm_Dop_mul_progT_le hB

end Program

/-- The Bell crossing construction works for any spectator, centered operator
and projection with the displayed bounds. The concrete post-call instance below
discharges these hypotheses from the two Kraus completeness equations. -/
def twoProgWithSpectator (d m' N' : ℕ) [NeZero d] (hm : d ^ 2 ≤ m' + 1)
    {I 𝒳 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒳] [DecidableEq 𝒳]
    (A : I → Matrix (Fin d) (Fin d) ℂ) (hA : ∑ i, (A i)ᴴ * A i = 1)
    (F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) (R : Matrix 𝒳 𝒳 ℂ)
    (hF : F.IsHermitian) (hnF : ‖F‖ ≤ 1 / 4)
    (hR : R.IsHermitian) (hR2 : R * R = R)
    (h0 : ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ R) * F *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ R) = 0)
    (hsmall : ‖F * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ R)‖ ≤ 2.8868 * aB d N') :
    TwoProg (Fin d × 𝒳) (AReg d m' I × 𝒳) ((Fin d × I) × 𝒳) where
  T := crossT m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)
  J := crossJ m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)
  W := crossW m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)
  V := stine A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)
  X := crossX m' I F
  Pik := (1 : Matrix (AReg d m' I) (AReg d m' I) ℂ) ⊗ₖ R
  Pis := (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ R
  Pio := (1 : Matrix (Fin d × I) (Fin d × I) ℂ) ⊗ₖ R
  γ := bellGamma d m'
  s := Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1))
  b := aB d N'
  κ := 2.8868
  hT := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      crossT_isometry m' hA, Matrix.mul_one, Matrix.one_kronecker_one]
  hJ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      crossJ_isometry m' hA, Matrix.mul_one, Matrix.one_kronecker_one]
  hJT := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      lemma11_i m' hA, Matrix.mul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one]
  hγ := ⟨bellGamma_nonneg, bellGamma_le_one⟩
  hWJ := by rw [← Matrix.mul_kronecker_mul, crossW_mul_crossJ m' hA, Matrix.mul_one]
  hW := (TC.norm_kronecker_one_le _).trans (norm_crossW_le m' hA)
  hQT := by
    rw [crossJ_kronecker_mul_conjTranspose, UBTwoProgInstAux.one_sub_kronecker_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    exact (TC.norm_kronecker_one_le _).trans (norm_Q_crossT_le m' hA)
  hWQ := by
    rw [crossJ_kronecker_mul_conjTranspose, UBTwoProgInstAux.one_sub_kronecker_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    exact (TC.norm_kronecker_one_le _).trans (lemma11_iii m' hA)
  hs := ⟨Real.sqrt_nonneg _,
    Real.sqrt_le_one.2 ((div_le_one (by positivity)).2 (by exact_mod_cast hm))⟩
  hXh := crossX_isHermitian m' I hF
  hXn := (norm_crossX_le m' I _).trans hnF
  hXc := by
    rw [crossJ_kronecker_mul_conjTranspose]
    refine (norm_lie_crossX_le m' hA F).trans ?_
    exact (mul_le_mul_of_nonneg_left hnF (by positivity)).trans_eq (by ring)
  hPiXPi := by
    rw [one_kronecker_mul_crossX, crossX_mul_one_kronecker, h0, crossX_zero]
  hXPin := by
    rw [crossX_mul_one_kronecker]
    exact (norm_crossX_le m' I _).trans hsmall
  hXPic := by
    rw [crossJ_kronecker_mul_conjTranspose, crossX_mul_one_kronecker]
    refine (norm_lie_crossX_le m' hA
      (F * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ R))).trans ?_
    exact (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans_eq (by ring)
  hb := aB_pos d N'
  hκ := ⟨by norm_num, le_rfl⟩
  hPik := by
    show ((1 : Matrix (AReg d m' I) (AReg d m' I) ℂ) ⊗ₖ R)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hR.eq]
  hPik2 := by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hR2]
  hPis := by
    show ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ R)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hR.eq]
  hTPi := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  hJPi := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  hWPi := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]

section Concrete

variable {d : ℕ} [NeZero d] (m' N' : ℕ) (hm : d ^ 2 ≤ m' + 1)
  {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (A : I → Matrix (Fin d) (Fin d) ℂ) (B : J → Matrix (Fin d) (Fin d) ℂ)
  (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1)

/-- The B program in this instance has passed through N separate calls,
including their full joint environment. -/
def twoProgPostCalls :
    TwoProg (Fin d × PostBReg d N' J) (AReg d m' I × PostBReg d N' J)
      ((Fin d × I) × PostBReg d N' J) :=
  twoProgWithSpectator d m' N' hm A hA (postD d N' J) (postBProj N' B)
    (postD_isHermitian N') (norm_postD_le N') (postBProj_isHermitian N')
    (postBProj_mul_self N' hB) (postBProj_mul_postD_mul_postBProj N' hB)
    (norm_postD_mul_postBProj_le N' hB)

/-- The concrete P and Π act on disjoint registers. The inverse identity
and rescaling specify f and H on that same space. -/
theorem twoProgPostCalls_operators :
    let D := twoProgPostCalls m' N' hm A B hA hB
    D.P = crossP m' A ⊗ₖ (1 : Matrix (PostBReg d N' J) (PostBReg d N' J) ℂ) ∧
    D.Pik = (1 : Matrix (AReg d m' I) (AReg d m' I) ℂ) ⊗ₖ postBProj N' B ∧
    D.X = crossX m' I (postD d N' J) ∧
    D.pX = 1 + D.Yc ∧ D.fX * (1 + D.Yc) = 1 ∧
    D.Hc = (aB d N' : ℂ)⁻¹ • (D.Yc * D.Pik) := by
  intro D
  exact ⟨crossJ_kronecker_mul_conjTranspose m' A (PostBReg d N' J),
    rfl, rfl, D.pX_eq_one_add_Yc, D.fX_mul_one_add_Yc, rfl⟩

/-- Lemma 13 for the complete purified B program after the calls. The constants
depend only on word length. A singleton list gives each individual factor. -/
theorem postCalls_finite_word_bounds
    (w : List (Matrix (AReg d m' I × PostBReg d N' J) (AReg d m' I × PostBReg d N' J) ℂ)) :
    let D := twoProgPostCalls m' N' hm A B hA hB
    (∀ K ∈ w, K = D.fX ∨ K = D.Hc ∨ K = D.fXᴴ ∨ K = D.Hcᴴ) →
    ‖w.prod‖ ≤ 2 ^ w.length ∧
    ‖D.P * w.prod * D.Q‖ ≤
      2 * (w.length : ℝ) * 2 ^ w.length * Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) ∧
    ‖D.Q * w.prod * D.P‖ ≤
      2 * (w.length : ℝ) * 2 ^ w.length * Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) :=
  (twoProgPostCalls m' N' hm A B hA hB).finite_word_bounds w

end Concrete

end

end Indefinite.UB
