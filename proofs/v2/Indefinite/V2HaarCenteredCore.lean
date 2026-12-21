import Indefinite.V2HaarResponseData
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Linear conditions on the slot coefficients of the U variation

Keep the slot decomposition together with the seven observables. The conditions
for a centered test, support, and recovery of the output and derivative define
a real subspace. They can therefore pass together to the Haar integral.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 3000000

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar
noncomputable section

open LC

variable {k D : ℕ} {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
  {S : TC.Sectors k D} {p : ℝ}

/-- The U coefficient before summing over the possible slots. -/
abbrev USlots (k L : ℕ) := PIdx k → Fin L → CMatrix (RefEnv2 L k)

/-- Concrete requirements on each slot and two reconstruction identities. -/
structure CenteredU (S : TC.Sectors k D) (p : ℝ) (x : Coeff k P) (B : USlots k P.L) : Prop where
  herm : ∀ H t, (B H t).IsHermitian
  supp : ∀ H t, SuppLE t.val (B H t)
  center : ∀ H t θ, CenteredTest P (boxA2 S p 0 0 0 θ) (boxB2 S θ) t (B H t)
  outOnly : ∀ H t, P.pattern t = false → B H t = 0
  commZ : ∀ H t, B H t * refEnvZh' P k (Lab2 k) (Lab2 k) =
    refEnvZh' P k (Lab2 k) (Lab2 k) * B H t
  commX : ∀ H t, B H t * refEnvXh' P k (Lab2 k) (Lab2 k) =
    refEnvXh' P k (Lab2 k) (Lab2 k) * B H t
  total : ∀ H, ∑ t, B H t = x.BUsum H
  output : (∑ H : {H : PIdx k // H ≠ 0},
    outRefOp P (Lab2 k) (Lab2 k) (alignGen S true H.1) * lift P (x.BUsum H.1)) = x.Msecond

namespace CenteredU

theorem finite (W : WeightData S p P) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    CenteredU S p (Coeff.ofWeight W) W.BU where
  herm := BU_isHermitian W
  supp := BU_suppLE W
  center := BU_centered W
  outOnly H t ht := by simp [WeightData.BU, ht]
  commZ H t := (BU_indepH' W H t).comm_refEnvZh' P
  commX H t := (BU_indepH' W H t).comm_refEnvXh' P
  total H := rfl
  output := LC.U_Mtest_eq W hp (Classical.choice inferInstance)

variable {x y : Coeff k P} {B C : USlots k P.L}

theorem add (h : CenteredU S p x B) (h' : CenteredU S p y C) :
    CenteredU S p (x + y) (B + C) where
  herm H t := (h.herm H t).add (h'.herm H t)
  supp H t := SuppLT.add (h.supp H t) (h'.supp H t)
  center H t θ := (h.center H t θ).add (h'.center H t θ)
  outOnly H t ht := by simp only [Pi.add_apply, h.outOnly H t ht, h'.outOnly H t ht, add_zero]
  commZ H t := by
    simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_add, h.commZ H t, h'.commZ H t]
  commX H t := by
    simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_add, h.commX H t, h'.commX H t]
  total H := by
    change (∑ t, (B H t + C H t)) = x.BUsum H + y.BUsum H
    rw [Finset.sum_add_distrib, h.total, h'.total]
  output := by
    simp only [Coeff.BUsum, Coeff.Msecond, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      lift_add, Matrix.mul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) h.output h'.output

private theorem complex_smul (a : ℝ) (M : CMatrix (RefEnv2 P.L k)) :
    a • M = (a : ℂ) • M := by
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

theorem smul (a : ℝ) (h : CenteredU S p x B) :
    CenteredU S p (a • x) (a • B) where
  herm H t := by
    change (a • B H t)ᴴ = a • B H t
    rw [Matrix.conjTranspose_smul, star_trivial, (h.herm H t).eq]
  supp H t := by
    change SuppLE t.val (a • B H t)
    rw [complex_smul (P := P)]
    exact SuppLT.smul (h.supp H t) _
  center H t θ := by
    change CenteredTest P _ _ t (a • B H t)
    rw [complex_smul (P := P)]
    exact (h.center H t θ).smul _
  outOnly H t ht := by simp only [Pi.smul_apply, h.outOnly H t ht, smul_zero]
  commZ H t := by simp only [Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, h.commZ H t]
  commX H t := by simp only [Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, h.commX H t]
  total H := by
    change (∑ t, a • B H t) = a • x.BUsum H
    rw [← Finset.smul_sum, h.total]
  output := by
    simp only [Coeff.BUsum, Coeff.Msecond, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      Coeff.lift_smul_real, Matrix.mul_smul, ← Finset.smul_sum]
    exact congrArg (a • ·) h.output

theorem zero : CenteredU S p (0 : Coeff k P) 0 where
  herm H t := by change (0 : CMatrix (RefEnv2 P.L k))ᴴ = 0; rw [Matrix.conjTranspose_zero]
  supp H t := suppLT_zero _
  center H t θ := centeredTest_zero t
  outOnly H t _ := rfl
  commZ H t := by simp
  commX H t := by simp
  total H := by simp [Coeff.BUsum]
  output := by
    have h : lift P (0 : CMatrix (RefEnv2 P.L k)) = 0 := by
      ext i j
      simp [lift, Matrix.kroneckerMap_apply]
    simp [Coeff.BUsum, Coeff.Msecond, h]

/-- The joint conditions are closed under real linear combinations. -/
def space (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) : Submodule ℝ (Coeff k P × USlots k P.L) where
  carrier := {v | CenteredU S p v.1 v.2}
  zero_mem' := zero
  add_mem' := fun h h' => add h h'
  smul_mem' := fun a _ h => smul a h

theorem closed (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) : IsClosed (space P S p : Set (Coeff k P × USlots k P.L)) :=
  (space P S p).closed_of_finiteDimensional

end CenteredU

end
end Indefinite.LApp.Haar
