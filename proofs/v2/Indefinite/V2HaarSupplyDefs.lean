import Indefinite.LAppDerivSupply
import Indefinite.V2HaarSampled

/-!
# U and V coefficients with a sampled filter on each input list
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled

noncomputable section

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

/-- Slot coefficient `B^U_{H t}` of the `U`-variation in order `second` with sampled weights at
`A` and sampled weights at `B` (matches `LC.WeightData.BU H t`). -/
def derivBU (des : Design (TC.Dat k)) (a θ_val : ℝ) (H : LC.PIdx k) (t : Fin P.L) :
    CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  let ℛ := uvRefEnvRegs P.L k
  if P.pattern t = true then
    ∑ r : SampleSeq P.L des,
      (devOutRef (LC.Ref k) P.L des r)ᴴ *
        (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
          (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
            (envRegOpRE s (if r s = none then ordProj k else 0) *
              envRegOpRE t (if r t = none then ordProj k else 0) *
              envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
              ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
              transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
              EstSample ℛ des P.pattern a s t r))) *
        devOutRef (LC.Ref k) P.L des r
  else 0

/-- Summed `U`-variation coefficient `B^U_H = ∑_t B^U_{H t}` (matches `LC.WeightData.BUsum H`). -/
def derivBUsum (des : Design (TC.Dat k)) (a θ_val : ℝ) (H : LC.PIdx k) :
    CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  ∑ t : Fin P.L, derivBU P des a θ_val H t

/-- Slot coefficient `B^V_{H t}` of the `V`-variation in order `first` with sampled weights at
`A` and sampled weights at `B` (matches `LC.WeightData.BV H t`). -/
def derivBV (des : Design (TC.Dat k)) (a θ_val : ℝ) (H : LC.PIdx k) (t : Fin P.L) :
    CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  let ℛ := uvRefEnvRegs P.L k
  if P.pattern t = true then
    ∑ r : SampleSeq P.L des,
      (devOutRef (LC.Ref k) P.L des r)ᴴ *
        (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
          (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
            (envRegOpRE s (if r s = none then ordProj k else 0) *
              envRegOpRE t (if r t = none then ordProj k else 0) *
              envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
              Ji ℛ des P.pattern a s r .ref *
              transURef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r
                (LC.pauli H)ᵀ *
              EstSample ℛ des P.pattern a s t r))) *
        devOutRef (LC.Ref k) P.L des r
  else 0

/-- Summed `V`-variation coefficient `B^V_H = ∑_t B^V_{H t}` (matches `LC.WeightData.BVsum H`). -/
def derivBVsum (des : Design (TC.Dat k)) (a θ_val : ℝ) (H : LC.PIdx k) :
    CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  ∑ t : Fin P.L, derivBV P des a θ_val H t

/-- Weighted `U`-derivative `𝒟_U v_second(θ) = ∑_{H ≠ I} B^U_H ∂_{U, H} v_second(θ)` (matches
`LC.WeightData.DU θ`). -/
def derivDU (des : Design (TC.Dat k)) (a θ_val p : ℝ) (θ : LC.Theta2 k) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
    LC.lift P (derivBUsum P des a θ_val H) *ᵥ derivDvU P S p H θ

/-- Weighted `V`-derivative `∑_{H ≠ I} B^V_H ∂_{V, H} v_first(θ)` (matches `LC.WeightData.DV θ`). -/
def derivDV (des : Design (TC.Dat k)) (a θ_val p : ℝ) (θ : LC.Theta2 k) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
    LC.lift P (derivBVsum P des a θ_val H) *ᵥ derivDvV P S p H θ

/-- Linear map sending `M : CMatrix (TC.Dat k)` to the `U`-variation operator
`𝒲ᴴ (∑_{t : B, r t = none} 2 y_t o_t J_t(R) L_t(M)) 𝒲` (matches `LAppOutputNorms.coeffSecond`
at `M = (4^k)⁻¹ • (LC.pauli H)ᵀ`). -/
def derivUMap (des : Design (TC.Dat k)) (a θ_val : ℝ) :
    CMatrix (TC.Dat k) →ₗ[ℂ] CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) where
  toFun M :=
    ∑ r : SampleSeq P.L des,
      (devOutRef (LC.Ref k) P.L des r)ᴴ *
        (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          (2 : ℂ) • (envRegOpRE t (ordSignOp k) *
            envRegOpRE t (ordPairOp true 1) *
            transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
            LtRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des a M t r)) *
        devOutRef (LC.Ref k) P.L des r
  map_add' M N := by
    have hLt : ∀ (t : Fin P.L) (r : SampleSeq P.L des),
        LtRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des a (M + N) t r =
          LtRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des a M t r +
          LtRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des a N t r := by
      intro t r
      dsimp only [LtRef, Ui, calibU]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_add, Matrix.add_mul, smul_add, TC.Regs.op1_add, Matrix.mul_add,
        Matrix.add_mul, smul_add]
    simp_rw [hLt, Matrix.mul_add, smul_add, Finset.sum_add_distrib, Matrix.mul_add,
      Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' z M := by
    have hLt : ∀ (t : Fin P.L) (r : SampleSeq P.L des),
        LtRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des a (z • M) t r =
          z • LtRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des a M t r := by
      intro t r
      dsimp only [LtRef, Ui, calibU]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm _ z, TC.Regs.op1_smul, Matrix.mul_smul,
        Matrix.smul_mul, smul_comm (2 : ℂ) z]
    dsimp only [RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, Finset.smul_sum]
    refine congrArg (fun K => (devOutRef (LC.Ref k) P.L des r)ᴴ * K *
      devOutRef (LC.Ref k) P.L des r) (Finset.sum_congr rfl fun t _ => ?_)
    rw [hLt t r, Matrix.mul_smul, smul_comm (2 : ℂ) z]


end

end Indefinite.LApp.Sampled
