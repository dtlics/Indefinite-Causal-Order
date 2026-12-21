import Indefinite.V2MixedBounds
import Indefinite.V2IdenticalSelector

/-!
# From the signed, centered tests to the mixed-unitary query lower bound

This implication uses the error only on the selected physical family.
The input tree has an arbitrary finite ancilla. The signed test belongs
to an implementing protocol with at most the stated constant-factor padding.
The original dimension 6n suffices for the cubic inequality.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open Matrix QIT

local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite.V2

/-- The cubic inequality, valid on exactly six sectors as well as with padding. -/
theorem BackwardMixedTarget.cubic (h : BackwardMixedTarget) :
    ∃ (c_star : ℝ) (n₀ : ℕ), 0 < c_star ∧
      ∀ (k d : ℕ) [NeZero d], 6 * 2 ^ k ≤ d → n₀ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator d q M) (ε : ℝ),
          0 ≤ ε → AccurateOn T MixedPair ε →
          c_star ≤ (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε := by
  obtain ⟨n₀, c, κ, C, A, hc, hκ, hC, hA1, test⟩ := h
  have hA : 0 < A := zero_lt_one.trans_le hA1
  refine ⟨min c (κ ^ 2 / (4 * C ^ 2 * A ^ 3)), n₀, lt_min hc (by positivity), ?_⟩
  intro k d _ hd hn q M _ _ T ε hε hAcc
  let b := ((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k
  by_cases hs : b ^ 3 * ε ≤ c
  · obtain ⟨m, P, I, hm, hu, -, hI, hf, hmean, hnorm⟩ := test k d hd hn T ε hε hAcc hs
    have hErr : I.fam.ErrOn P ε :=
      family_error ((implements_on hI MixedPair ε).mp hAcc) I.fam hf
    have hm0 : 0 < m := (lt_of_lt_of_le (by positivity : 0 < 4 ^ k) (le_max_right _ _)).trans_le hm
    have hu' : (m : ℝ) / (4 : ℝ) ^ k ≤ A * b := by
      unfold b
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hu (by positivity)
    exact (min_le_right _ _).trans
      (LC.cube_mul_err_of_instance_of_error I hErr hκ.le hC hA (by positivity)
        hu' hmean hnorm)
  · exact (min_le_left _ _).trans (le_of_not_ge hs)

/-- The mixed-unitary lower bound in arbitrary large dimensions follows
by combining the cubic inequality and the fixed-error estimate. -/
theorem BackwardMixedTarget.mixed (test : BackwardMixedTarget) :
    ∀ δ : ℝ, 0 < δ → ∃ (d₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ (d : ℕ) [NeZero d], d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 - δ →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator d q M),
          AccurateOn T MixedPair ε →
          c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ (q : ℝ) := by
  intro δ hδ
  obtain ⟨c_star, n_small, hc_star, hsmall⟩ := test.cubic
  let μ : ℝ := min δ (1 / 4)
  have hμ : 0 < μ := lt_min hδ (by norm_num)
  obtain ⟨c_μ, n_μ, hc_μ, hfix⟩ := fixed_mixed_lower_bound_padded μ hμ
  let cP : ℝ := c_star ^ ((1 : ℝ) / 3) * min 1 c_μ
  have hcP : 0 < cP := mul_pos (Real.rpow_pos_of_pos hc_star _) (lt_min one_pos hc_μ)
  let n₀ : ℕ := max (max n_small n_μ) 1
  refine ⟨16 * n₀, cP / 256, div_pos hcP (by norm_num), ?_⟩
  intro d _ hd ε hε hεδ q M _ _ T hAcc
  have hd8 : 8 ≤ d := by
    have : 1 ≤ n₀ := le_max_right _ _
    omega
  let k : ℕ := chooseK8 d
  have h8 : 8 * 2 ^ k ≤ d := eight_mul_two_pow_chooseK8_le hd8
  have h6 : 6 * 2 ^ k ≤ d := six_mul_two_pow_chooseK8_le hd8
  have hnk : n₀ ≤ 2 ^ k := le_two_pow_chooseK8 hd
  have hn_small : n_small ≤ 2 ^ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hnk
  have hn_μ : n_μ ≤ 2 ^ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hnk
  have hbound4 : cP * (4 : ℝ) ^ k / ε ^ ((1 : ℝ) / 3) ≤ (q : ℝ) := by
    rcases lt_or_ge ε c_star with hlt | hge
    · have hcube := hsmall k d h6 hn_small T ε hε.le hAcc
      exact LC.LCPairsAux.small_case_le hc_star hε
        (LC.query_lower_of_goallb hc_star hε hlt hcube)
    · have hεμ : ε ≤ 1 / 2 - μ := hεδ.trans (by linarith [min_le_left δ (1 / 4)])
      have hAcc' : AccurateOn T MixedPair (1 / 2 - μ) := fun A B hAB => (hAcc A B hAB).trans hεμ
      have hq : c_μ * (4 : ℝ) ^ k < (q : ℝ) := hfix k d hn_μ h6 T hAcc'
      exact LC.LCPairsAux.large_case_le hc_star hc_μ hge hq
  have hd2_le : (d : ℝ) ^ 2 / 256 ≤ (4 : ℝ) ^ k := by
    have hlt : (d : ℝ) < 16 * (2 : ℝ) ^ k := by exact_mod_cast lt_sixteen_mul_two_pow_chooseK8 d
    have hsq : (d : ℝ) ^ 2 ≤ (16 * (2 : ℝ) ^ k) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg d) hlt.le 2
    have heq : (16 * (2 : ℝ) ^ k) ^ 2 = 256 * (4 : ℝ) ^ k := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    rw [heq] at hsq
    linarith
  have hstep : (cP / 256) * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤
      cP * (4 : ℝ) ^ k / ε ^ ((1 : ℝ) / 3) := by
    have hnum : (cP / 256) * (d : ℝ) ^ 2 ≤ cP * (4 : ℝ) ^ k := by
      calc (cP / 256) * (d : ℝ) ^ 2 = cP * ((d : ℝ) ^ 2 / 256) := by ring
        _ ≤ cP * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_left hd2_le hcP.le
    exact div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hε _).le
  exact hstep.trans hbound4

/-- **v2 Theorem 2 (uniform mixtures of unitaries, large dimension `d ≥ d₀`)**:
the same `c · d² / ε^{1/3} ≤ q` lower bound assuming accuracy only on pairs of uniform mixtures
of `K` unitaries (common list length `K ≥ 1`). -/
theorem BackwardMixedTarget.uniform (test : BackwardMixedTarget) :
    ∀ δ : ℝ, 0 < δ → ∃ (d₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ (d : ℕ) [NeZero d], d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 - δ →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator d q M),
          (∀ (K : ℕ) [NeZero K] (U V : Fin K → Matrix.unitaryGroup (Fin d) ℂ),
            TC.simulationError T (TD.uniformKraus U) (TD.uniformKraus V)
              (TD.uniformKraus_complete U) (TD.uniformKraus_complete V) ≤ ε) →
          c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ (q : ℝ) := by
  intro δ hδ
  obtain ⟨d₀, c, hc, hbound⟩ := test.mixed δ hδ
  exact ⟨d₀, c, hc, fun d _ hd ε hε hεδ q M _ _ T hunif =>
    hbound d hd ε hε hεδ T (accurateOn_mixedPair_of_uniform T hunif)⟩

/-- For every fixed margin below one half and every sufficiently large dimension,
including odd dimensions, the query lower bound holds with fixed `|+⟩` input
control and both boxes equal to the uniform mixture of a single list of unitaries. -/
theorem BackwardMixedTarget.identical (test : BackwardMixedTarget) :
    ∀ δ : ℝ, 0 < δ → ∃ (d₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ (d : ℕ) [NeZero d], d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 - δ →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin d)),
          (∀ (K : ℕ) [NeZero K] (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ),
            TC.plusError T (TD.uniformKraus U) (TD.uniformKraus_complete U) ≤ ε) →
          c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ (q : ℝ) :=
  simulation_lower_bound_plus_uniform_of_mixed test.mixed

end Indefinite.V2
