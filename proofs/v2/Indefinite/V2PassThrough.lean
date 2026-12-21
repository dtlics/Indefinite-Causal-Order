import Indefinite.V2ActiveBoxes
import Indefinite.LCPhaseA

/-!
# The nondiverting high-family box in Lemma 15

The two live paths share an ordinary Kraus label. The flag and unused
subspaces each have a dedicated label. The live input includes the
off-diagonal blocks between the two paths. The other two diagonal blocks
pass through unchanged.
-/

set_option autoImplicit false

open Matrix QIT

namespace Indefinite.V2

variable {k D : ℕ} (S : TC.Sectors k D) (θ : LC.Theta2 k)

private theorem highOrd_mul_live (f : Fin 2) (u v : TC.Dat k) :
    LC.branchB2 S θ (.ord f u v) * liveProj S = LC.branchB2 S θ (.ord f u v) := by
  rw [LC.branchB2, Matrix.smul_mul, Matrix.add_mul]
  simp only [LC.branchB2, liveProj, Matrix.mul_add,
    LC.LCPhaseAAux.flipWire_mul_pathProj_self,
    LC.LCPhaseAAux.flipWire_mul_pathProj_of_ne S .zero .one .one (by decide),
    LC.LCPhaseAAux.flipWire_mul_pathProj_of_ne S .one .zero .zero (by decide),
    add_zero, zero_add]

/-- Exact action on every matrix, with no restriction to normalized inputs. -/
theorem highBoxB_sectors (ρ : CMatrix (Fin D)) :
    (highBoxB S θ).map ρ =
      (highBoxB S θ).map (liveProj S * ρ * liveProj S) +
      S.pathProj .bot * ρ * S.pathProj .bot + S.unusedProj * ρ * S.unusedProj := by
  have compress (K : CMatrix (Fin D)) :
      K * (liveProj S * ρ * liveProj S) * Kᴴ =
        (K * liveProj S) * ρ * (K * liveProj S)ᴴ := by
    rw [Matrix.conjTranspose_mul, conjTranspose_liveProj]
    simp only [Matrix.mul_assoc]
  have hmark (f : Fin 2) (u v : TC.Dat k) : LC.branchB2 S θ (.mark f u v) = 0 := rfl
  have hbot : LC.branchB2 S θ .bot = S.pathProj .bot := rfl
  have hunused : LC.branchB2 S θ .unused = S.unusedProj := rfl
  simp only [highBoxB_map, LC.krausOf_boxB2, TC.ofKraus_apply, LC.Lab2.sum_univ, compress]
  simp only [highOrd_mul_live, hmark, hbot, hunused, bot_mul_liveProj, unused_mul_liveProj,
    TC.Sectors.conjTranspose_pathProj, TC.Sectors.conjTranspose_unusedProj,
    Matrix.zero_mul, Finset.sum_const_zero, add_zero]

/-- The flag block passes unchanged, independently of every hidden gate. -/
theorem highBoxB_pass (ρ : CMatrix (Fin D)) :
    (highBoxB S θ).map (S.pathProj .bot * ρ * S.pathProj .bot) =
      S.pathProj .bot * ρ * S.pathProj .bot := by
  rw [highBoxB_sectors]
  simp only [← Matrix.mul_assoc, liveProj_mul_bot, TC.Sectors.unusedProj_mul_pathProj,
    TC.Sectors.pathProj_mul_pathProj_self, Matrix.zero_mul, map_zero, zero_add, add_zero]
  simp only [Matrix.mul_assoc, TC.Sectors.pathProj_mul_pathProj_self]

/-- The same mixed-unitary box satisfies the full active interface with pass-through. -/
theorem highBoxB_realizes :
    RealizesActive S .pass
      (fun ρ => MatrixMap.ofKraus (TC.krausOf (LC.boxB2 S θ)) ρ)
      (highBoxB S θ) := by
  refine ⟨highBoxB_isMixedUnitary S θ, fun ρ => ?_⟩
  simpa only [highBoxB_map, incoming, liveProj] using highBoxB_sectors S θ ρ

end Indefinite.V2
