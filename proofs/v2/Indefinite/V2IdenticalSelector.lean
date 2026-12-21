import Indefinite.V2QualifiedUB

/-!
# From identical uniform mixtures on fixed control to mixed-unitary pairs

The padded selector in Lemma 18 uses the same channel for both boxes. Its unused
subspace accommodates the extra coordinate when the original dimension is odd.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite.V2

noncomputable section

/-- Uniform accuracy for a single list used twice, with control fixed to `|+⟩`,
implies accuracy of the reduced tree on all pairs of mixed-unitary channels. -/
theorem accurateOn_reduceTreeGen_of_uniform (n d : ℕ) (hd : 2 * n ≤ d) [NeZero n] [NeZero d]
    {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    (T : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) {ε : ℝ}
    (hunif : ∀ (K : ℕ) [NeZero K] (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ),
      TC.plusError T (TD.uniformKraus U) (TD.uniformKraus_complete U) ≤ ε) :
    AccurateOn (reduceTreeGen n d hd T) MixedPair ε := by
  intro A B hAB
  rw [error_eq_of_representatives (reduceTreeGen n d hd T) A B A.kraus B.kraus
    A.map_eq_ofKraus B.map_eq_ofKraus]
  refine (selector_reduction_gen n d hd T A.kraus B.kraus
    (TC.kraus_complete_of_map A.map_eq_ofKraus)
    (TC.kraus_complete_of_map B.map_eq_ofKraus)).trans ?_
  exact TD.plusError_le_of_uniform T hunif _ _
    (selector_isMixedUnitary_gen n d hd A.kraus B.kraus
      (A.map_eq_ofKraus ▸ hAB.1) (B.map_eq_ofKraus ▸ hAB.2))

/-- The transfer preserves query budget and error. For `d ≥ 2`, the reduced
dimension `⌊d/2⌋` is at least `d/3`, costing at most a factor of nine. -/
theorem simulation_lower_bound_plus_uniform_of_mixed
    (h : ∀ δ : ℝ, 0 < δ → ∃ (d₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ (d : ℕ) [NeZero d], d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 - δ →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator d q M),
          AccurateOn T MixedPair ε →
          c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ (q : ℝ)) :
    ∀ δ : ℝ, 0 < δ → ∃ (d₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ (d : ℕ) [NeZero d], d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 - δ →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin d)),
          (∀ (K : ℕ) [NeZero K] (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ),
            TC.plusError T (TD.uniformKraus U) (TD.uniformKraus_complete U) ≤ ε) →
          c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ (q : ℝ) := by
  intro δ hδ
  obtain ⟨d₀, c, hc, hbound⟩ := h δ hδ
  refine ⟨2 * d₀ + 2, c / 9, by positivity, ?_⟩
  intro d _ hd ε hε hε' q M _ _ T hunif
  have hhalf : d₀ ≤ d / 2 := by omega
  have he : 2 * (d / 2) ≤ d := by omega
  haveI : NeZero (d / 2) := ⟨by omega⟩
  have hq := hbound (d / 2) hhalf ε hε hε' (reduceTreeGen (d / 2) d he T)
    (accurateOn_reduceTreeGen_of_uniform (d / 2) d he T hunif)
  have hdim : (d : ℝ) ≤ 3 * ((d / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show d ≤ 3 * (d / 2) by omega)
  refine le_trans (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hε.le _)) hq
  calc
    c / 9 * (d : ℝ) ^ 2 ≤ c / 9 * (3 * ((d / 2 : ℕ) : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdim 2) (by positivity)
    _ = c * ((d / 2 : ℕ) : ℝ) ^ 2 := by ring

end

end Indefinite.V2
