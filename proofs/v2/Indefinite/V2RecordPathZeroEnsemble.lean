import Indefinite.V2RecordPathZeroK
import Indefinite.V2MixedBounds

/-!
# Exact low-regime oracle on every input

The active mixed-unitary box and the equality-budget wrapped family have
the averaged two-block action from the manuscript. The equations include
failed returns, incoming flags and any unused target levels.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.V2.PathZero

noncomputable section

variable {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem eta_block_isContraction {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (X : LC.U (TC.Dat k ⊕ κ)) : TD.IsContraction ((η : ℂ) • TC.block X) := by
  apply TC.TCDiamondOpsAux.conjTranspose_mul_self_le_one
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.1]
  exact mul_le_one₀ hη.2 (norm_nonneg _) (TC.norm_block_le X)

private theorem block_adj_isContraction (Z : LC.U (TC.Dat k ⊕ κ)) :
    TD.IsContraction (TC.block Z)ᴴ := by
  apply TC.TCDiamondOpsAux.conjTranspose_mul_self_le_one
  rw [Matrix.l2_opNorm_conjTranspose]
  exact TC.norm_block_le Z

/-- The two fair signs with exactly the means used in the low-regime table. -/
theorem lowCoins_exist {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (X Z : LC.U (TC.Dat k ⊕ κ)) : ∃ L R, LowCoins η X Z L R := by
  obtain ⟨L, hL⟩ := TD.contraction_eq_average_unitaries _ (eta_block_isContraction hη X)
  obtain ⟨R, hR⟩ := TD.contraction_eq_average_unitaries _ (block_adj_isContraction Z)
  refine ⟨fun b => Matrix.UnitaryGroup.transpose (star (L b)), R, ?_, hR⟩
  ext i j
  have he := congrArg (fun A : CMatrix (TC.Dat k) => star (A i j)) hL
  simpa [Matrix.UnitaryGroup.transpose_coe, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, star_mul'] using he

variable (S : TC.Sectors k D)

theorem lowK_live (p : ℝ) (L R : Bool → LC.U (TC.Dat k)) (U : LC.Pair (TC.Dat k))
    (s : LowSample k) :
    lowK S p L R U s * liveProj S = lowK S p L R U s := by
  simp only [lowK, liveProj, add_mul, Matrix.smul_mul, Finset.sum_mul, mul_add,
    TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .one by decide),
    Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .zero by decide),
    TC.Sectors.coreOp_zero_left, mul_one, Finset.sum_const_zero, smul_zero, add_zero, zero_add]

theorem lowKAvg_live (p : ℝ) (L R : Bool → LC.U (TC.Dat k)) (U : LC.Pair (TC.Dat k))
    (ρ : CMatrix (Fin D)) :
    lowKAvg S p L R U (liveProj S * ρ * liveProj S) = lowKAvg S p L R U ρ := by
  unfold lowKAvg
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have hh : liveProj S * (lowK S p L R U s)ᴴ = (lowK S p L R U s)ᴴ := by
    rw [← conjTranspose_liveProj S, ← Matrix.conjTranspose_mul, lowK_live]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, lowK_live, Matrix.mul_assoc _ (liveProj S), hh]

/-- The full action. The failed return transfers path one to the flag,
erases only the data and preserves the qubit, including its coherences. -/
def lowEnsemble (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (L R : Bool → LC.U (TC.Dat k))
    (U : LC.Pair (TC.Dat k)) (ρ : CMatrix (Fin D)) : CMatrix (Fin D) :=
  lowKAvg S p L R U ρ +
    flagDataErase S (((1 - p : ℝ) : ℂ) •
      (pathOp S (Matrix.single .bot .one 1) * ρ * pathOp S (Matrix.single .one .bot 1))) +
    incoming S (lowPolicy p hp) ρ + S.unusedProj * ρ * S.unusedProj

/-- Agreement is on all matrices. It needs no path restriction or
postprocessing. The distribution of the individual unitary gates need
only meet the two displayed mean identities. -/
theorem lowActiveBox_eq_ensemble {p η : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (U : LC.Pair (TC.Dat k))
    (L R : Bool → LC.U (TC.Dat k)) (hCoins : LowCoins η X Z L R)
    (ρ : CMatrix (Fin D)) :
    (lowActiveBox S p hp η hη X Z U).map ρ = lowEnsemble S p hp L R U ρ := by
  rw [(lowActiveBox_realizes S p hp η hη X Z U).2 ρ]
  unfold lowEnsemble
  rw [← lowKAvg_live, lowKAvg_eq S hη X Z U L R hCoins,
    lowFail_erase_eq S hp hη X Z U ρ]
  rfl

/-- A mixed-unitary implementation of the actual ensemble in the table. -/
theorem mixed_low_ensemble {p η : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (U : LC.Pair (TC.Dat k)) :
    ∃ (L R : Bool → LC.U (TC.Dat k)) (E : Box D), LowCoins η X Z L R ∧
      TD.IsMixedUnitary E.map ∧ ∀ ρ, E.map ρ = lowEnsemble S p hp L R U ρ := by
  obtain ⟨L, R, hCoins⟩ := lowCoins_exist hη X Z
  exact ⟨L, R, lowActiveBox S p hp η hη X Z U, hCoins,
    lowActiveBox_isMixedUnitary S p hp η hη X Z U,
    lowActiveBox_eq_ensemble S hp hη X Z U L R hCoins⟩

end

end Indefinite.V2.PathZero
