import Indefinite.UBTwoProgInst

/-!
# Finite products in Lemma 13 of the second manuscript

The two-program estimates give uniform bounds for the four possible factors.
Induction on an ordered list gives constants depending only on its length.
The concrete instance has `s = √(d²/m)`, where `m = m' + 1`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Indefinite.UB

namespace TwoProg

variable {𝒮 𝒦 𝒪 : Type*} [Fintype 𝒮] [DecidableEq 𝒮] [Fintype 𝒦] [DecidableEq 𝒦]
  [Fintype 𝒪] [DecidableEq 𝒪] (D : TwoProg 𝒮 𝒦 𝒪)

/-- Both the generator and its adjoint satisfy the same estimates. -/
theorem word_factor_bounds (K : Matrix 𝒦 𝒦 ℂ)
    (h : K = D.fX ∨ K = D.Hc ∨ K = D.fXᴴ ∨ K = D.Hcᴴ) :
    ‖K‖ ≤ 2 ∧ ‖⁅D.P, K⁆‖ ≤ 4 * D.s := by
  have hf : ‖D.fX‖ ≤ 2 ∧ ‖⁅D.P, D.fX⁆‖ ≤ 4 * D.s :=
    ⟨D.func_norms.2.1.trans (by norm_num),
      D.func_comms.2.1.trans (mul_le_mul_of_nonneg_right (by norm_num) D.hs.1)⟩
  have hH : ‖D.Hc‖ ≤ 2 ∧ ‖⁅D.P, D.Hc⁆‖ ≤ 4 * D.s :=
    ⟨D.H_bounds.1.trans (by norm_num),
      D.H_bounds.2.1.trans (mul_le_mul_of_nonneg_right (by norm_num) D.hs.1)⟩
  rcases h with rfl | rfl | rfl | rfl
  · exact hf
  · exact hH
  · rw [Matrix.l2_opNorm_conjTranspose, D.norm_lie_P_conjTranspose]
    exact hf
  · rw [Matrix.l2_opNorm_conjTranspose, D.norm_lie_P_conjTranspose]
    exact hH

/-- Product rule for ordered words, including the empty word. -/
theorem list_prod_commutator_bounds (w : List (Matrix 𝒦 𝒦 ℂ))
    (hw : ∀ K ∈ w, ‖K‖ ≤ 2 ∧ ‖⁅D.P, K⁆‖ ≤ 4 * D.s) :
    ‖w.prod‖ ≤ 2 ^ w.length ∧
    ‖⁅D.P, w.prod⁆‖ ≤ 2 * (w.length : ℝ) * 2 ^ w.length * D.s := by
  induction w with
  | nil =>
      simp only [List.prod_nil, List.length_nil, pow_zero, D.lie_P_one, norm_zero,
        Nat.cast_zero, mul_zero, zero_mul]
      exact ⟨TC.norm_one_le, le_rfl⟩
  | cons K w ih =>
      obtain ⟨hK, hcK⟩ := hw K List.mem_cons_self
      obtain ⟨hW, hcW⟩ := ih (fun L hL => hw L (List.mem_cons_of_mem K hL))
      simp only [List.prod_cons, List.length_cons, Nat.cast_succ, pow_succ]
      constructor
      · calc
          ‖K * w.prod‖ ≤ 2 * 2 ^ w.length := UBDeltaBoundAux.norm_mul2_le_of hK hW
          _ = 2 ^ w.length * 2 := mul_comm _ _
      · calc
          ‖⁅D.P, K * w.prod⁆‖ ≤ ‖⁅D.P, K⁆‖ * ‖w.prod‖ + ‖K‖ * ‖⁅D.P, w.prod⁆‖ :=
            TC.norm_lie_mul_le _ _ _
          _ ≤ 4 * D.s * 2 ^ w.length +
                2 * (2 * (w.length : ℝ) * 2 ^ w.length * D.s) :=
            add_le_add (mul_le_mul hcK hW (norm_nonneg _) ((norm_nonneg _).trans hcK))
              (mul_le_mul hK hcW (norm_nonneg _) (by norm_num))
          _ = 2 * ((w.length : ℝ) + 1) * (2 ^ w.length * 2) * D.s := by ring

/-- Lemma 13 with explicit upper bounds on the word and both off-diagonal blocks. -/
theorem finite_word_bounds (w : List (Matrix 𝒦 𝒦 ℂ))
    (hw : ∀ K ∈ w, K = D.fX ∨ K = D.Hc ∨ K = D.fXᴴ ∨ K = D.Hcᴴ) :
    ‖w.prod‖ ≤ 2 ^ w.length ∧
    ‖D.P * w.prod * D.Q‖ ≤ 2 * (w.length : ℝ) * 2 ^ w.length * D.s ∧
    ‖D.Q * w.prod * D.P‖ ≤ 2 * (w.length : ℝ) * 2 ^ w.length * D.s := by
  obtain ⟨hW, hcW⟩ := D.list_prod_commutator_bounds w
    (fun K hK => D.word_factor_bounds K (hw K hK))
  refine ⟨hW, ?_, (D.norm_Q_mul_mul_P_le w.prod).trans hcW⟩
  rw [D.P_mul_mul_Q w.prod]
  have h := UBDeltaBoundAux.norm_mul3_le_of D.norm_P_le hcW D.norm_Q_le
  rwa [one_mul, mul_one] at h

end TwoProg

/-- Lemma 13 for the actual registers and Kraus family of the two-program construction. -/
theorem twoProgOf_finite_word_bounds {d : ℕ} [NeZero d] (m' N' : ℕ)
    (hm : d ^ 2 ≤ m' + 1) {I : Type*} [Fintype I] [DecidableEq I]
    (A : I → Matrix (Fin d) (Fin d) ℂ) (hA : ∑ i, (A i)ᴴ * A i = 1)
    (w : List (Matrix (AReg d m' I × BReg d N') (AReg d m' I × BReg d N') ℂ)) :
    let D := twoProgOf d m' N' hm A hA
    (∀ K ∈ w, K = D.fX ∨ K = D.Hc ∨ K = D.fXᴴ ∨ K = D.Hcᴴ) →
    ‖w.prod‖ ≤ 2 ^ w.length ∧
    ‖D.P * w.prod * D.Q‖ ≤
      2 * (w.length : ℝ) * 2 ^ w.length * Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) ∧
    ‖D.Q * w.prod * D.P‖ ≤
      2 * (w.length : ℝ) * 2 ^ w.length * Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) :=
  (twoProgOf d m' N' hm A hA).finite_word_bounds w

end Indefinite.UB
