import Indefinite.V2HaarCookT
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Individual observables in the compressed tuple

The three output coefficients use the final output space, each with its
own fixed control projector. The four variation coefficients act on the
reference and environment and have no output projector.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096

open Matrix QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar

noncomputable section

variable {k L D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

inductive OutputTest
  | mark | first | second

namespace OutputTest

variable (t : OutputTest)

/-- Select one of the three output tests. -/
noncomputable def select (k : ℕ) : Coeff k P →L[ℂ] CMatrix (LC.OmegaOut2 P k) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => match t with
      | .mark => z.1
      | .first => z.2.1
      | .second => z.2.2.1
    map_add' := fun _ _ => by cases t <;> rfl
    map_smul' := fun _ _ => by cases t <;> rfl }

noncomputable def control : CMatrix (LC.OmegaOut2 P k) :=
  LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (match t with
    | .mark => LC.wtCtrlBotProj S 0
    | .first => LC.wtCtrlPathProj S 0
    | .second => LC.wtCtrlPathProj S 1)

theorem select_sandwich (R : CMatrix (LC.RefEnv2 P.L k)) (O : CMatrix (LC.OmegaOut2 P k))
    (T : Coeff k P) :
    t.select P k (sandwich P S R O T) =
      t.control P S * (Oᴴ * t.select P k T * O) := by
  cases t <;> rfl

end OutputTest

inductive VariationTest
  | W | U | V | G

namespace VariationTest

variable (t : VariationTest)

/-- Select the coefficient of a specified Pauli in one variation. -/
noncomputable def select (H : LC.PIdx k) : Coeff k P →L[ℂ] CMatrix (LC.RefEnv2 P.L k) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => match t with
      | .W => z.2.2.2.1 H
      | .U => z.2.2.2.2.1 H
      | .V => z.2.2.2.2.2.1 H
      | .G => z.2.2.2.2.2.2 H
    map_add' := fun _ _ => by cases t <;> rfl
    map_smul' := fun _ _ => by cases t <;> rfl }

theorem select_sandwich (H : LC.PIdx k) (R : CMatrix (LC.RefEnv2 P.L k))
    (O : CMatrix (LC.OmegaOut2 P k)) (T : Coeff k P) :
    t.select P H (sandwich P S R O T) = Rᴴ * t.select P H T * R := by
  cases t <;> rfl

end VariationTest

/-- Select the intermediate overlap test at one slot. -/
noncomputable def inputSelect (k : ℕ) (s : Fin L) : TCoeff k L →L[ℂ] CMatrix (LC.RefEnv2 L k) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => z s
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem continuous_rawT (b : Fin L → Bool) (s : Fin L) :
    Continuous (fun y : Inputs k L => rawT (weights b y) s) := by
  unfold rawT
  have h : Continuous (fun y : Inputs k L => LC.envToRefEnv ((weights b y).2.2.2 s)) := by
    simp only [weights]
    exact continuous_const
  exact continuous_const.smul (h.mul ((continuous_jRef s).comp (continuous_weights b)))

end

end Indefinite.LApp.Haar
