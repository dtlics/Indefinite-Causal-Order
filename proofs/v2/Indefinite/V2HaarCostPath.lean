import Indefinite.V2HaarCostFromTests
import Indefinite.V2HaarPauliWitnessFullHigh

/-!
# The lower bound using the path-only tests

The implementing protocol and mixed-unitary family of Lemma 8 include
all nonidentity Pauli directions on both returned-control blocks.
Here the quantitative deduction consumes that witness directly.
-/

set_option autoImplicit false
open Matrix QIT
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite.V2

/-- A centered instance on the selected mixed-unitary family. -/
theorem backward_from_path_tests : BackwardMixedTarget :=
  backward_mixed_full_pauli.toBackwardMixedTarget

/-- The cubic lower bound on six sectors, including arbitrary padding. -/
theorem cubic_error_from_path_tests :
    ∃ (c_star : ℝ) (n₀ : ℕ), 0 < c_star ∧
      ∀ (k d : ℕ) [NeZero d], 6 * 2 ^ k ≤ d → n₀ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator d q M) (ε : ℝ),
          0 ≤ ε → AccurateOn T MixedPair ε →
          c_star ≤ (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε :=
  backward_from_path_tests.cubic

/-- The two-box mixed-unitary lower bound for all sufficiently large dimensions. -/
theorem mixed_from_path_tests :
    ∀ δ : ℝ, 0 < δ → ∃ (d₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ (d : ℕ) [NeZero d], d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 - δ →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator d q M),
          AccurateOn T MixedPair ε →
          c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ (q : ℝ) :=
  backward_from_path_tests.mixed

/-- Both boxes can be chosen as uniform mixtures with the same list length. -/
theorem uniform_from_path_tests :
    ∀ δ : ℝ, 0 < δ → ∃ (d₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ (d : ℕ) [NeZero d], d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 - δ →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator d q M),
          (∀ (K : ℕ) [NeZero K] (U V : Fin K → Matrix.unitaryGroup (Fin d) ℂ),
            TC.simulationError T (TD.uniformKraus U) (TD.uniformKraus V)
              (TD.uniformKraus_complete U) (TD.uniformKraus_complete V) ≤ ε) →
          c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ (q : ℝ) :=
  backward_from_path_tests.uniform

/-- The same lower bound with a fixed plus control and an identical pair. -/
theorem identical_from_path_tests :
    ∀ δ : ℝ, 0 < δ → ∃ (d₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ (d : ℕ) [NeZero d], d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 - δ →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin d)),
          (∀ (K : ℕ) [NeZero K] (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ),
            TC.plusError T (TD.uniformKraus U) (TD.uniformKraus_complete U) ≤ ε) →
          c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ (q : ℝ) :=
  backward_from_path_tests.identical

end Indefinite.V2
