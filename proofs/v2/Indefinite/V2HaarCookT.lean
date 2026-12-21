import Indefinite.V2HaarCook
import Indefinite.V2HaarCompressTDefs

/-!
Continuity of the intermediate signed-overlap coefficient for a fixed mask.
The same branch Kraus operators and calibrated input matrices enter this test.
-/

set_option autoImplicit false

open Matrix QIT

namespace Indefinite.LApp.Haar

noncomputable section

variable {k L : ℕ}

theorem continuous_cookT (b : Fin L → Bool) : Continuous (cookT (k := k) b) := by
  unfold cookT rawT
  refine continuous_pi fun s => ?_
  have h : Continuous (fun y : Inputs k L => LC.envToRefEnv ((weights b y).2.2.2 s)) := by
    simp only [weights]
    exact continuous_const
  exact continuous_compress ((continuous_rawRef b).comp continuous_fst)
    (continuous_const.smul (h.mul ((continuous_jRef s).comp (continuous_weights b))))

end

end Indefinite.LApp.Haar
