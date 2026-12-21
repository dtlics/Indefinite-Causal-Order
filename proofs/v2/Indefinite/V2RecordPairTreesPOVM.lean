import Indefinite.V2RecordPairTrees
import Indefinite.V2RecordPairTreesMinimum

/-!
# Arbitrary finite POVMs on adaptive two-device switch trees

The final observation is a positive family summing to the identity.
Its outcomes may be unrelated to the output register's basis.
The induced law preserves every event at the tree's original call cap.
-/

set_option autoImplicit false
open scoped ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite.V2.PairSwitchTree
noncomputable section

variable {d q : ℕ} [NeZero d] {M N O : Type}
  [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N] [Fintype O]

private def readout (E : O → CMatrix N) : MatrixMap PUnit N →ₗ[ℂ] (O → ℂ) where
  toFun Φ := fun o => (Φ 1 * E o).trace
  map_add' Φ Ψ := by
    funext o
    simp only [LinearMap.add_apply, Pi.add_apply, Matrix.add_mul, Matrix.trace_add]
  map_smul' c Φ := by
    funext o
    simp only [LinearMap.smul_apply, Pi.smul_apply, Matrix.smul_mul, Matrix.trace_smul,
      RingHom.id_apply]

private theorem born_nonneg {X E : CMatrix N} (hX : X.PosSemidef) (hE : 0 ≤ E) :
    0 ≤ (X * E).trace := by
  have hpos : E.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hE
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  have htr : (X * E).trace = (B * E * Bᴴ).trace := by
    rw [hB, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [htr, Matrix.trace]
  exact Finset.sum_nonneg fun i _ => (hpos.mul_mul_conjTranspose_same B).diag_nonneg

variable (T : PairSwitchTree d M N q PUnit)
  (E : O → CMatrix N) (hE : ∀ o, 0 ≤ E o) (hsum : ∑ o, E o = 1)

/-- Every adaptive experiment with a fixed finite POVM is a normalized
multilinear pair law on exactly q physical call positions. -/
def povmLaw : PairLaw d q O where
  out := (readout E).compMultilinearMap T.multilinear
  nonneg A B o := by
    change 0 ≤ (T.multilinear (fun i => ((A i).map, (B i).map)) 1 * E o).trace
    rw [multilinear_channels]
    exact born_nonneg ((T.runSlots A B).mapsPositive 1 Matrix.PosSemidef.one) (hE o)
  total A B := by
    change ∑ o, (T.multilinear (fun i => ((A i).map, (B i).map)) 1 * E o).trace = 1
    rw [multilinear_channels, ← Matrix.trace_sum, ← Matrix.mul_sum, hsum, Matrix.mul_one]
    simpa [Matrix.trace] using (T.runSlots A B).tracePreserving (1 : CMatrix PUnit)

/-- Event probabilities agree for arbitrary slot-dependent pairs of channels. -/
theorem povmLaw_slots_event (A B : Fin q → Box d) (S : Finset O) :
    (∑ o ∈ S, ((T.povmLaw E hE hsum).out (fun i => ((A i).map, (B i).map)) o).re) =
      ((T.runSlots A B).map 1 * (∑ o ∈ S, E o)).trace.re := by
  change (∑ o ∈ S,
    (T.multilinear (fun i => ((A i).map, (B i).map)) 1 * E o).trace.re) = _
  rw [multilinear_channels, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]

/-- On the two fixed devices the pair law agrees with the ordinary Born
probability of the sum of all effects in the selected event. -/
theorem povmLaw_event (A B : Box d) (S : Finset O) :
    (∑ o ∈ S, ((T.povmLaw E hE hsum).out (fun _ => (A.map, B.map)) o).re) =
      ((T.channel A B).map 1 * (∑ o ∈ S, E o)).trace.re :=
  T.povmLaw_slots_event E hE hsum (fun _ => A) (fun _ => B) S

/-- Estimator accuracy on the abstract law is equivalent to the operational
success criterion on one fixed POVM, uniformly in both hidden bases. -/
theorem povmLaw_estimates_iff (z : MetricChoice) {p η : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (est : O → ℝ) :
    (T.povmLaw E hE hsum).estimates z p η est ↔
      ∀ U V : Basis d, 2 / 3 ≤
        ((T.channel (promiseDephasingChannel p hp U) (promiseDephasingChannel p hp V)).map 1 *
          (∑ o ∈ Finset.univ.filter (fun o => |est o - value z U V| ≤ η), E o)).trace.re := by
  unfold PairLaw.estimates
  apply forall_congr'
  intro U
  apply forall_congr'
  intro V
  rw [← promiseDephasingChannel_map p hp U, ← promiseDephasingChannel_map p hp V,
    T.povmLaw_event E hE hsum]

include hE hsum in
/-- Corollary 20 with a general finite POVM after a branch-dependent
sequence of queries and switches. Both MED and MED² use their strict domains. -/
theorem povm_lower_bound (z : MetricChoice) {η p : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hsep : separated z d η)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (est : O → ℝ)
    (hest : ∀ U V : Basis d, 2 / 3 ≤
      ((T.channel (promiseDephasingChannel p ⟨hp0.le, hp1⟩ U)
        (promiseDephasingChannel p ⟨hp0.le, hp1⟩ V)).map 1 *
        (∑ o ∈ Finset.univ.filter (fun o => |est o - value z U V| ≤ η), E o)).trace.re) :
    1 / (3 * p) ≤ (q : ℝ) := by
  exact pair_estimate_lower_bound z η hη0 hη1 d hsep p hp0 hp1
    (T.povmLaw E hE hsum) est ((T.povmLaw_estimates_iff E hE hsum z ⟨hp0.le, hp1⟩ est).2 hest)

end
end Indefinite.V2.PairSwitchTree
