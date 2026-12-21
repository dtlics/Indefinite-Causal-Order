import Indefinite.V2HaarUnequalDefs
import Indefinite.V2HaarCook

/-!
# Continuity for fixed activation masks

The operator inverse on earlier unsampled wires is constant for a given mask.
Only the data from the long-list input and the pooled output vary with the record.
-/

set_option autoImplicit false
open Matrix QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Unequal

noncomputable section

variable {k L D : ℕ}

theorem continuous_weights (pat : Fin L → Bool) (θ : ℝ) (b : Fin L → Bool) :
    Continuous (weights (k := k) pat θ b) := by
  have h := Haar.continuous_weights (k := k) b
  unfold weights
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ h.snd.snd)
  · refine continuous_pi fun i => ?_
    split_ifs
    · exact (continuous_apply i).comp h.fst
    · exact continuous_const
  · refine continuous_pi fun i => ?_
    split_ifs
    · exact (continuous_apply i).comp h.snd.fst
    · exact continuous_const

theorem continuous_cook (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (θ : ℝ) (b : Fin P.L → Bool) :
    Continuous (cook P S θ b) := by
  unfold cook
  exact continuous_sandwich P S ((continuous_rawRef b).comp continuous_fst)
    ((continuous_rawOut P b).comp continuous_fst)
    ((continuous_rawTests P S).comp (continuous_weights P.pattern θ b))

end

end Indefinite.LApp.Haar.Unequal
