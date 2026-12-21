import Indefinite.LAppLemma10

/-!
# Sampled input filters on the two lists

These weights use a common record. Each input uses the scalar-normalized filter computed
from earlier samples of its own box. The output filter pools both boxes.
-/

set_option autoImplicit false

open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled

noncomputable section

section ConcreteWeightData

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
  {cs : TC.HighConsts} (HP : TC.HighParams cs k) (des : Design (TC.Dat k))

/-- Lift the sampled input inverse to the input register at the current call. -/
def highCu (i : Fin P.L) (r : SampleSeq P.L des) : CMatrix (LC.Env2 P.L k) :=
  (LC.wtEnvRegs P.L k).op1 (.slotIn i) (Cu des P.pattern HP.a i r)

/-- The input normalizer is scalar at both boxes. -/
def highC (i : Fin P.L) (r : SampleSeq P.L des) : CMatrix (LC.Env2 P.L k) :=
  (ci des P.pattern HP.a i r : ℂ) • (1 : CMatrix (LC.Env2 P.L k))

theorem highWeightData_calib_u (_hk : 2 ≤ k) (_hlam8 : cs.lam ≤ 1 / 8)
    (_hc : P.CountLE HP.m HP.ℓ) (i : Fin P.L) (r : SampleSeq P.L des) :
    (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        LC.wtAvAt (LC.wtEnvRegs P.L k) (.slotIn i)
          (highC P HP des i r * highCu P HP des i r *
            (LC.wtEnvRegs P.L k).op1 (.slotIn i) (LC.pauli H)ᵀ * highCu P HP des i r *
            (LC.wtEnvRegs P.L k).op1 (.slotIn i) (LC.pauli H)ᵀ) =
      (1 - (4 ^ k : ℂ)⁻¹) • (LC.wtEnvRegs P.L k).op1 (.slotIn i) 1 := by
    have hterm : ∀ H : LC.PIdx k,
        LC.wtAvAt (LC.wtEnvRegs P.L k) (.slotIn i)
          (highC P HP des i r * highCu P HP des i r *
            (LC.wtEnvRegs P.L k).op1 (.slotIn i) (LC.pauli H)ᵀ * highCu P HP des i r *
            (LC.wtEnvRegs P.L k).op1 (.slotIn i) (LC.pauli H)ᵀ) =
        avg (calibU (Cu des P.pattern HP.a i r) (LC.pauli H)ᵀ * (LC.pauli H)ᵀ) •
          (LC.wtEnvRegs P.L k).op1 (.slotIn i) 1 := fun H => by
      simp only [highC, highCu, Matrix.smul_mul, Matrix.one_mul,
        ← (LC.wtEnvRegs P.L k).op1_mul, LC.wtAvAt_smul, LC.wtAvAt_op1, smul_smul, avg_bits_eq]
      congr 1
      simp only [calibU, ci, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
    simp_rw [hterm]
    rw [← Finset.sum_smul, smul_smul, calibU_calib (Cu_posDef des P.pattern HP.a i r)]

/-- Calibrated sample weights for the two-list protocol with a single step size. -/
def highWeightData (hk : 2 ≤ k) (hlam8 : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ) :
    LC.WeightData S HP.p P where
  Sm := SampleRec des
  tails := none
  sampK _ x := regKraus des x
  sampK_complete _ := regKraus_complete des
  sampK_tails _ := regKraus_none des
  sampK_ord_only _ _ hx := LAppLemma10Aux.regKraus_ord_only des hx
  Cu := highCu P HP des
  c := highC P HP des
  Cv s r := Cv des P.pattern HP.a s r
  Cu_past i r r' h := by
    unfold highCu
    rw [Cu_dependsBefore des P.pattern HP.a i r r' h]
  c_past i r r' h := by
    unfold highC
    rw [ci_dependsBefore des P.pattern HP.a i r r' h]
  Cv_past s r r' h := Cv_dependsBefore des P.pattern HP.a s r r' h
  Cu_isHermitian i r :=
    (LC.wtEnvRegs P.L k).op1_isHermitian (.slotIn i) (Cu_posDef des P.pattern HP.a i r).isHermitian
  c_isHermitian i r := by
    unfold highC
    show ((ci des P.pattern HP.a i r : ℂ) • (1 : CMatrix (LC.Env2 P.L k)))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal]
  Cv_isHermitian s r := (Cv_posDef des P.pattern HP.a s r).isHermitian
  Cu_uSupp i r := by
    unfold highCu
    exact LC.uSupp_op1_slotIn (by simp [LC.boxMask]) _
  c_uSupp i r := (LC.uSupp_one _).smul _
  c_comm_Cu i r := (Commute.one_left _).smul_left _
  c_comm_op1 i r A := (Commute.one_left _).smul_left _
  Cv_trace_ne_zero s r := LAppLemma10Aux.Cv_trace_ne_zero des P.pattern HP.a s r
  calib_u i r := highWeightData_calib_u P HP des hk hlam8 hc i r

end ConcreteWeightData

end

end Indefinite.LApp.Sampled
