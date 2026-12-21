import Indefinite.V2IdenticalSelector
import Indefinite.V2MixedBounds

set_option autoImplicit false

open Matrix QIT

local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite.V2

/-- For every fixed margin below one half and every sufficiently large dimension,
including odd dimensions, the query lower bound holds with fixed `|+⟩` input
control and both boxes equal to the uniform mixture of a single list of unitaries. -/
theorem simulation_lower_bound_plus_uniform :
    ∀ δ : ℝ, 0 < δ → ∃ (d₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ (d : ℕ) [NeZero d], d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 - δ →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin d)),
          (∀ (K : ℕ) [NeZero K] (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ),
            TC.plusError T (TD.uniformKraus U) (TD.uniformKraus_complete U) ≤ ε) →
          c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ (q : ℝ) :=
  simulation_lower_bound_plus_uniform_of_mixed simulation_lower_bound_mixed

end Indefinite.V2
