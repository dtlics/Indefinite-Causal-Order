import Indefinite.V2RecordPathZeroEnsemble

/-! # Both rows of the low-regime coin table on the actual family -/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.V2.PathZero

noncomputable section

variable {k D : ℕ} (S : TC.Sectors k D) {p η : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)

/-- Both conditional laws are uniform averages over independent coins
and the shared key within a call. The two boxes use the same `Z` with
opposite index conventions. -/
def ExactLowPair : Prop :=
  let G := lowCoherentGadget S p hp
  let F := CoherentGadget.wrapFamily G G (LC.fam1Eq S p η hp hη)
  ∀ ϕ : LC.Theta1 k (TC.Dat k),
    ∃ L₀ L₁ R₀ R₁ : Bool → LC.U (TC.Dat k),
      ((1 / 2 : ℂ) • ∑ b : Bool, (L₀ b : CMatrix (TC.Dat k))) = (η : ℂ) • (TC.block ϕ.Xh)ᴴᵀ ∧
      ((1 / 2 : ℂ) • ∑ b : Bool, (L₁ b : CMatrix (TC.Dat k))) = (TC.block ϕ.Zh)ᴴ ∧
      ((1 / 2 : ℂ) • ∑ b : Bool, (R₀ b : CMatrix (TC.Dat k))) = (η : ℂ) • (TC.block ϕ.Yh)ᴴᵀ ∧
      ((1 / 2 : ℂ) • ∑ b : Bool, (R₁ b : CMatrix (TC.Dat k))) = (TC.block ϕ.Zh)ᴴᵀ ∧
      (∀ ρ, MatrixMap.ofKraus (TC.krausOf (F.VA ϕ)) ρ = lowEnsemble S p hp L₀ L₁ ϕ.UA ρ) ∧
      (∀ ρ, MatrixMap.ofKraus (TC.krausOf (F.VB ϕ)) ρ = lowEnsemble S p hp R₀ R₁ ϕ.VB ρ)

/-- Both displayed ensembles agree on every matrix, even on inputs
with arbitrary control coherences, flags and unused levels. -/
theorem exact_low_pair : ExactLowPair S hp hη := by
  unfold ExactLowPair
  intro G F ϕ
  obtain ⟨L₀, L₁, hL⟩ := lowCoins_exist hη ϕ.Xh ϕ.Zh
  obtain ⟨R₀, R₁, hR⟩ := lowCoins_exist hη ϕ.Yh (Matrix.UnitaryGroup.transpose ϕ.Zh)
  refine ⟨L₀, L₁, R₀, R₁, hL.1, hL.2, hR.1, ?_, ?_, ?_⟩
  · rw [hR.2]
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.UnitaryGroup.transpose_coe,
      TC.block_apply]
  · intro ρ
    exact (LinearMap.congr_fun (lowCoherentGadget_wrapIso_map S hp hη ϕ.Xh ϕ.Zh ϕ.UA) ρ).trans
      (lowActiveBox_eq_ensemble S hp hη ϕ.Xh ϕ.Zh ϕ.UA L₀ L₁ hL ρ)
  · intro ρ
    exact (LinearMap.congr_fun (lowCoherentGadget_wrapIso_map S hp hη ϕ.Yh
      (Matrix.UnitaryGroup.transpose ϕ.Zh) ϕ.VB) ρ).trans
        (lowActiveBox_eq_ensemble S hp hη ϕ.Yh (Matrix.UnitaryGroup.transpose ϕ.Zh)
          ϕ.VB R₀ R₁ hR ρ)

end

end Indefinite.V2.PathZero
