import Indefinite.V2TwoDeviceEstimate

/-!
# Two-device processes with fixed slot assignments

For each physical slot a Boolean specifies which device it uses. The process
may combine the slots in any way allowed by `QueryProcess`, including a switch
of blocks. The finite POVM is fixed before either unknown basis. Reindexing
the slots preserves the count exactly. The lower bound also applies to any
more general model that provides a normalized multilinear `PairLaw`.
-/

set_option autoImplicit false
open scoped ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite.V2
noncomputable section

variable {d : ℕ} {N O ι : Type} [Fintype N] [DecidableEq N] [Fintype O] [Fintype ι]

private def processDevice (useB : Bool) :
    PairMap d →ₗ[ℂ] MatrixMap (Fin d) (Fin d) :=
  if useB then LinearMap.snd ℂ _ _ else LinearMap.fst ℂ _ _

private def processReadout (E : O → Matrix N N ℂ) : Matrix N N ℂ →ₗ[ℂ] (O → ℂ) where
  toFun X := fun o => (X * E o).trace
  map_add' X Y := by
    funext o
    simp only [Pi.add_apply, Matrix.add_mul, Matrix.trace_add]
  map_smul' c X := by
    funext o
    simp only [Pi.smul_apply, Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply]

private theorem processReadout_nonneg {X E : Matrix N N ℂ} (hX : X.PosSemidef) (hE : 0 ≤ E) :
    0 ≤ (X * E).trace := by
  have hpos : E.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hE
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  have htr : (X * E).trace = (B * E * Bᴴ).trace := by
    rw [hB, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [htr, Matrix.trace]
  exact Finset.sum_nonneg fun i _ => (hpos.mul_mul_conjTranspose_same B).diag_nonneg

private theorem processDevice_channels (useB : ι → Bool)
    (A B : Fin (Fintype.card ι) → Box d) :
    (fun k : ι => processDevice (useB k)
      ((A (Fintype.equivFin ι k)).map, (B (Fintype.equivFin ι k)).map)) =
    fun k => (if useB k then B (Fintype.equivFin ι k) else A (Fintype.equivFin ι k)).map := by
  funext k
  cases h : useB k <;> simp [processDevice, h]

/-- A fixed two-device assignment and a finite POVM turn any query process
into a pair law with exactly one paired argument per physical slot. -/
def queryProcess_to_pairLaw (Q : QueryProcess (Fin d) N ι) (useB : ι → Bool)
    (E : O → Matrix N N ℂ) (hE : ∀ o, 0 ≤ E o) (hsum : ∑ o, E o = 1) :
    PairLaw d (Fintype.card ι) O where
  out := (processReadout E).compMultilinearMap
    ((Q.out.compLinearMap (fun k => processDevice (d := d) (useB k))).domDomCongr
      (Fintype.equivFin ι))
  nonneg A B o := by
    change 0 ≤ ((Q.out fun k => processDevice (useB k)
      ((A (Fintype.equivFin ι k)).map, (B (Fintype.equivFin ι k)).map)) * E o).trace
    rw [processDevice_channels useB A B]
    exact processReadout_nonneg (Q.out_posSemidef
      (fun k => if useB k then B (Fintype.equivFin ι k) else A (Fintype.equivFin ι k))) (hE o)
  total A B := by
    change ∑ o, ((Q.out fun k => processDevice (useB k)
      ((A (Fintype.equivFin ι k)).map, (B (Fintype.equivFin ι k)).map)) * E o).trace = 1
    rw [processDevice_channels useB A B, ← Matrix.trace_sum, ← Matrix.mul_sum, hsum, Matrix.mul_one]
    exact Q.out_trace (fun k => if useB k then B (Fintype.equivFin ι k) else A (Fintype.equivFin ι k))

/-- All classical events have exactly the original Born probabilities. -/
theorem queryProcess_to_pairLaw_event (Q : QueryProcess (Fin d) N ι) (useB : ι → Bool)
    (E : O → Matrix N N ℂ) (hE : ∀ o, 0 ≤ E o) (hsum : ∑ o, E o = 1)
    (A B : MatrixMap (Fin d) (Fin d)) (S : Finset O) :
    (∑ o ∈ S, ((queryProcess_to_pairLaw Q useB E hE hsum).out (fun _ => (A, B)) o).re) =
      ((Q.out fun k => if useB k then B else A) * (∑ o ∈ S, E o)).trace.re := by
  change (∑ o ∈ S, ((Q.out fun k => processDevice (useB k) (A, B)) * E o).trace.re) = _
  have harg : (fun k => processDevice (useB k) (A, B)) =
      fun k => if useB k then B else A := by
    funext k
    cases h : useB k <;> simp [processDevice, h]
  rw [harg, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]

/-- Lower bound in the finite-slot, fixed-assignment model for both metrics.
The success hypothesis uses the very same POVM and estimator for every pair
of fixed bases. Each slot contributes one physical call to the budget. -/
theorem queryProcess_estimate_lower_bound (z : MetricChoice) {η p : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hsep : separated z d η)
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (Q : QueryProcess (Fin d) N ι) (useB : ι → Bool)
    (E : O → Matrix N N ℂ) (hE : ∀ o, 0 ≤ E o) (hsum : ∑ o, E o = 1)
    (est : O → ℝ)
    (hest : ∀ U V : Basis d,
      2 / 3 ≤ ((Q.out fun k => if useB k then promiseDephasing p (V : CMatrix (Fin d))
        else promiseDephasing p (U : CMatrix (Fin d))) *
          (∑ o ∈ Finset.univ.filter (fun o => |est o - value z U V| ≤ η), E o)).trace.re) :
    1 / (3 * p) ≤ (Fintype.card ι : ℝ) := by
  apply pair_estimate_lower_bound z η hη0 hη1 d hsep p hp0 hp1
    (queryProcess_to_pairLaw Q useB E hE hsum) est
  intro U V
  rw [queryProcess_to_pairLaw_event]
  exact hest U V

end
end Indefinite.V2
