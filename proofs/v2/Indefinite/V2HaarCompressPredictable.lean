import Indefinite.V2HaarAlign
import Indefinite.V2HaarCompressCook

/-!
The maps at a slot depend only on active draws from strictly earlier slots.
For a fixed coin mask, the full branch of the measurement, with all seven
compressed coefficients, ignores the vectors attached to tails.
-/

set_option autoImplicit false
open Matrix QIT

namespace Indefinite.LApp.Haar

noncomputable section

variable {k L D : ℕ}

/-- The current coin and current directions have no influence on any
of the five weighted operators associated to this slot. For the middle
Bell pair, the other endpoint can be arbitrary. -/
theorem record_operators_past (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (a : ℝ) (b : Fin P.L → Bool) (x : Draws k P.L) (i : Fin P.L)
    {b' : Fin P.L → Bool} {x' : Draws k P.L}
    (hb : ∀ j : Fin P.L, j < i → b j = b' j)
    (hx : ∀ j : Fin P.L, j < i → b j = true → ∀ d, x (j, d) = x' (j, d)) :
    let z := weights b (inputs P.pattern a b x)
    let z' := weights b' (inputs P.pattern a b' x')
    Weights.opU z i = Weights.opU z' i ∧
    Weights.opD z i = Weights.opD z' i ∧
    Weights.jRef z i = Weights.jRef z' i ∧
    Weights.jOut P S z i = Weights.jOut P S z' i ∧
    Weights.ePair z i = Weights.ePair z' i := by
  obtain ⟨hu, hc, hr⟩ := weights_past P.pattern a b x i hb hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext Q
    simp only [Weights.opU, weights, inputs, hu, hc]
  · funext Q
    simp only [Weights.opD, weights, inputs, hr]
  · simp only [Weights.jRef, weights, inputs, hu, hc]
  · simp only [Weights.jOut, weights, inputs, hu, hc]
  · funext t
    simp only [Weights.ePair, weights, inputs, hr]

theorem rawEnv_eq_of_active (b : Fin L → Bool) (x x' : Draws k L)
    (h : ∀ j, b j = true → ∀ d, x (j, d) = x' (j, d)) :
    rawEnv b x = rawEnv b x' := by
  ext κ' κ
  simp only [rawEnv, Matrix.of_apply]
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases ht : b t = true
  · rw [h t ht false, h t ht true]
  · simp only [rawK, if_neg ht]

theorem weights_eq_of_active (pat : Fin L → Bool) (a : ℝ) (b : Fin L → Bool) (x x' : Draws k L)
    (h : ∀ j, b j = true → ∀ d, x (j, d) = x' (j, d)) :
    weights b (inputs pat a b x) = weights b (inputs pat a b x') := by
  have hp := fun i : Fin L =>
    weights_past pat a b x i (b' := b) (x' := x') (fun _ _ => rfl) (fun j _ => h j)
  have hu := funext fun i => (hp i).1
  have hc := funext fun i => (hp i).2.1
  have hr := funext fun i => (hp i).2.2
  simp only [weights, inputs, hu, hc, hr]

/-- Unused draws can be integrated out without changing any of the tests. -/
theorem cook_eq_of_active (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (a : ℝ) (b : Fin P.L → Bool) (x x' : Draws k P.L)
    (h : ∀ j, b j = true → ∀ d, x (j, d) = x' (j, d)) :
    cook P S b (inputs P.pattern a b x) = cook P S b (inputs P.pattern a b x') := by
  unfold cook
  rw [weights_eq_of_active P.pattern a b x x' h]
  simp only [rawOut, rawRef, inputs, rawEnv_eq_of_active b x x' h]

end

end Indefinite.LApp.Haar
