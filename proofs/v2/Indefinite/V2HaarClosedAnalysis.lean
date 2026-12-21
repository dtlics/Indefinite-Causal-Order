import Indefinite.V2HaarClosedTests
import Indefinite.LCOrders
import Indefinite.LCPhaseA
import Indefinite.LCTableGA

/-!
Continuity in the hidden gates and linearity in the compressed observables.
The four derivative identities are pointwise, before averaging over the gates.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Haar.Coeff

noncomputable section

open Indefinite.LC

variable {k D : ℕ} {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
  (S : TC.Sectors k D) (p : ℝ)

theorem continuous_corrected (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (π : Bool) :
    Continuous (corrected S p P π) :=
  (continuous_outRefOp P (continuous_alignCorr S π)).matrix_conjTranspose.matrix_mulVec
    (TC.TCInterfacesAux.continuous_final_of_continuous P (continuous_boxA2 S p 0 0 0)
      (continuous_boxB2 S) (basisInput S π))

theorem continuous_DW (x : Coeff k P) : Continuous (x.DW S p) :=
  continuous_finsetSum _ fun L _ => continuous_const.matrix_mulVec
    (continuous_derivFinal P (continuous_boxA2 S p 0 0 0) (continuous_boxB2 S)
      (continuous_phase_dVA_w S p L) continuous_const (basisInput S false))

theorem continuous_DU (x : Coeff k P) : Continuous (x.DU S p) :=
  continuous_finsetSum _ fun H _ => continuous_const.matrix_mulVec
    (continuous_derivFinal P (continuous_boxA2 S p 0 0 0) (continuous_boxB2 S)
      (continuous_dVA_u S p H) continuous_const (basisInput S true))

theorem continuous_DV (x : Coeff k P) : Continuous (x.DV S p) :=
  continuous_finsetSum _ fun H _ => continuous_const.matrix_mulVec
    (continuous_derivFinal P (continuous_boxA2 S p 0 0 0) (continuous_boxB2 S)
      continuous_const (continuous_dVB_v S H) (basisInput S false))

theorem continuous_DG (x : Coeff k P) : Continuous (x.DG S p) :=
  continuous_finsetSum _ fun L _ => continuous_const.matrix_mulVec
    (continuous_derivFinal P (continuous_boxA2 S p 0 0 0) (continuous_boxB2 S)
      (continuous_dVA_g S p L) (continuous_dVB_g S L) (basisInput S false))

theorem continuous_DVG (x : Coeff k P) : Continuous (x.DVG S p) :=
  (continuous_DV S p x).add (continuous_DG S p x)

theorem lift_smul_real (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (a : ℝ) (M : CMatrix (RefEnv2 P.L k)) : lift P (a • M) = a • lift P M :=
  Matrix.kronecker_smul _ _ _

theorem DW_mix (x y : Coeff k P) (a b : ℝ) (θ : Theta2 k) :
    DW S p (a • x + b • y) θ = a • x.DW S p θ + b • y.DW S p θ := by
  simp only [DW, BL, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, lift_add, lift_smul_real, Matrix.add_mulVec, Matrix.smul_mulVec,
    Finset.sum_add_distrib, Finset.smul_sum]

theorem DU_mix (x y : Coeff k P) (a b : ℝ) (θ : Theta2 k) :
    DU S p (a • x + b • y) θ = a • x.DU S p θ + b • y.DU S p θ := by
  simp only [DU, BUsum, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, lift_add, lift_smul_real, Matrix.add_mulVec, Matrix.smul_mulVec,
    Finset.sum_add_distrib, Finset.smul_sum]

theorem DV_mix (x y : Coeff k P) (a b : ℝ) (θ : Theta2 k) :
    DV S p (a • x + b • y) θ = a • x.DV S p θ + b • y.DV S p θ := by
  simp only [DV, BVsum, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, lift_add, lift_smul_real, Matrix.add_mulVec, Matrix.smul_mulVec,
    Finset.sum_add_distrib, Finset.smul_sum]

theorem DG_mix (x y : Coeff k P) (a b : ℝ) (θ : Theta2 k) :
    DG S p (a • x + b • y) θ = a • x.DG S p θ + b • y.DG S p θ := by
  simp only [DG, BGsum, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, lift_add, lift_smul_real, Matrix.add_mulVec, Matrix.smul_mulVec,
    Finset.sum_add_distrib, Finset.smul_sum]

theorem DVG_mix (x y : Coeff k P) (a b : ℝ) (θ : Theta2 k) :
    DVG S p (a • x + b • y) θ = a • x.DVG S p θ + b • y.DVG S p θ := by
  simp only [DVG, DV_mix, DG_mix, smul_add]
  exact add_add_add_comm _ _ _ _

end

end Indefinite.LApp.Haar.Coeff
