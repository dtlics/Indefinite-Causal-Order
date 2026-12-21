import Indefinite.V2HaarCompressCook

/-!
Expand a finite measurement as a sum of complete records. This step
rearranges finite sums only, and uses no moment or regularity assumption.
-/

set_option autoImplicit false
open Matrix QIT

namespace Indefinite.LApp.Haar
open LC

noncomputable section

variable {k D : ℕ} {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
  {S : TC.Sectors k D} {p : ℝ}

def recordWeights (W : WeightData S p P) (r : Fin P.L → W.Sm) : Weights k P.L :=
  ((fun i => W.Cu i r), (fun i => W.c i r), (fun i => W.Rs i r), (fun i => W.oEnv i r))

private theorem compress_sum {ι ρ α : Type} [Fintype ι] [Fintype ρ] [Fintype α]
    (q : ι → Prop) [DecidablePred q] (R : ρ → CMatrix α) (f : ι → ρ → CMatrix α) :
    (∑ i, if q i then ∑ r, (R r)ᴴ * f i r * R r else 0) =
      ∑ r, (R r)ᴴ * (∑ i, if q i then f i r else 0) * R r := by
  symm
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : q i <;> simp [hi]

set_option maxHeartbeats 1200000 in
theorem ofWeight_eq_records (W : WeightData S p P) :
    Coeff.ofWeight W =
      ∑ r, sandwich P S (W.sampRefEnv r) (W.sampOut r) (rawTests P S (recordWeights W r)) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))))
  · simp only [Coeff.ofWeight, Prod.fst_sum, sandwich]
    rw [WeightData.MW, WeightData.compressOut, Finset.mul_sum]
    rfl
  · simp only [Coeff.ofWeight, Prod.snd_sum, Prod.fst_sum, sandwich]
    rw [WeightData.Mfirst, WeightData.compressOut, Finset.mul_sum]
    rfl
  · simp only [Coeff.ofWeight, Prod.snd_sum, Prod.fst_sum, sandwich]
    rw [WeightData.Msecond, WeightData.compressOut, Finset.mul_sum]
    rfl
  · funext H
    simp only [Coeff.ofWeight, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, sandwich]
    exact compress_sum (fun t => P.pattern t = false) W.sampRefEnv
      (fun t r => varW P (recordWeights W r) H t)
  · funext H
    simp only [Coeff.ofWeight, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, sandwich]
    exact compress_sum (fun t => P.pattern t = true) W.sampRefEnv
      (fun t r => varU P (recordWeights W r) H t)
  · funext H
    simp only [Coeff.ofWeight, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, sandwich]
    exact compress_sum (fun t => P.pattern t = true) W.sampRefEnv
      (fun t r => varV P (recordWeights W r) H t)
  · funext H
    simp only [Coeff.ofWeight, Prod.snd_sum, Finset.sum_apply, sandwich]
    exact compress_sum (fun t => P.pattern t = false) W.sampRefEnv
      (fun t r => varG P (recordWeights W r) H t)

theorem scale_pair {α : Type} [Fintype α] {u : ℝ} (hu : 0 ≤ u) (R X : CMatrix α) :
    ((Real.sqrt u : ℂ) • R)ᴴ * X * ((Real.sqrt u : ℂ) • R) = u • (Rᴴ * X * R) := by
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hu]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]

theorem sandwich_scale {u : ℝ} (hu : 0 ≤ u) (R : CMatrix (RefEnv2 P.L k))
    (O : CMatrix (OmegaOut2 P k)) (T : Coeff k P) :
    sandwich P S ((Real.sqrt u : ℂ) • R) ((Real.sqrt u : ℂ) • O) T =
      u • sandwich P S R O T := by
  simp only [sandwich, scale_pair hu, Matrix.mul_smul, Prod.smul_mk]
  rfl

end

end Indefinite.LApp.Haar
