import Indefinite.UBTheorems
import Indefinite.V2Interface

/-!
# Proposition 7, exact channel on the control-one branch

The control is retained. All port labels and all unused registers are
summed out. The same fixed circuit supplies this equality and the uniform
half-diamond estimate.
-/

set_option autoImplicit false

open Matrix QIT
open scoped Kronecker

namespace Indefinite.UB

noncomputable section

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem oneA_control_one (X : CMatrix (Fin d)) :
    (Matrix.single (1 : Fin 2) 1 (1 : ℂ)) ⊗ₖ X = ctrl 0 X := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases j <;> simp [ctrl]

/-- Tracing out every unused register gives exactly the map of A after B
on the entire control-one block, for every matrix on the target. -/
theorem oneA_exact_branch_map (n : ℕ) {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1)
    (X : CMatrix (Fin d)) :
    (oneACircuitChannel d n A B hA hB).map (ctrl 0 X) =
      ctrl 0 (((MatrixMap.ofKraus A).comp (MatrixMap.ofKraus B)) X) := by
  have hnorm : ∑ u : OneAU d n J, star (oneALam d n B u) * oneALam d n B u = 1 := by
    have h (u : OneAU d n J) :
        star (oneALam d n B u) * oneALam d n B u = ((‖oneALam d n B u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, ← starRingEnd_apply, Complex.conj_mul']
    simp_rw [h]
    rw [← Complex.ofReal_sum, oneALam_norm d n B hB, Complex.ofReal_one]
  have hbranch (u : OneAU d n J) (p : I × J) :
      oneAK1 d n A B ((oneAKbij d n I J).symm (u, p)) =
        oneALam d n B u • (A p.1 * B p.2) :=
    oneA_route_one_pt d n A B u p.1 p.2
  rw [oneA_map, ← TC.ofKraus_equiv (oneAKbij d n I J).symm (oneAKfull d n A B),
    TC.ofKraus_comp_ofKraus', TC.ofKraus_apply, TC.ofKraus_apply,
    Fintype.sum_prod_type_right]
  simp only [oneA_ctrl, ctrl_conjTranspose, ctrl_mul, Matrix.mul_zero, Matrix.zero_mul,
    hbranch, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [← ctrl_sum, Finset.sum_const_zero, ← Finset.sum_smul, hnorm, one_smul]

/-- The paper's literal control-one identity, for arbitrary channels A and B.
The same simulator using n+1 parallel B calls followed by one A call has
the stated half-diamond bound on arbitrary control and target inputs. -/
theorem oneA_exact_branch (n : ℕ) (A B : V2.Box d) :
    let C := oneACircuitChannel d n A.kraus B.kraus
      (TC.kraus_complete_of_channel A) (TC.kraus_complete_of_channel B)
    (∀ X : CMatrix (Fin d), C.map (Matrix.single (1 : Fin 2) 1 (1 : ℂ) ⊗ₖ X) =
      Matrix.single (1 : Fin 2) 1 (1 : ℂ) ⊗ₖ (A.comp B).map X) ∧
    C.diamondTraceDistance (V2.channelSwitch A B) ≤
      25 / 3 * ((d : ℝ) ^ 2 / ((n : ℝ) + 1)) ^ 2 := by
  intro C
  constructor
  · intro X
    rw [oneA_control_one, oneA_control_one, TC.channel_comp_map,
      A.map_eq_ofKraus, B.map_eq_ofKraus]
    exact oneA_exact_branch_map n A.kraus B.kraus _ _ X
  · exact oneA_error d n A.kraus B.kraus _ _

end
end Indefinite.UB
