import Indefinite.Visibility
import ICO.BudgetQueryTree
import ICO.AllChannelDilation
import ICO.EmbeddingSwitchChannels
import QIT.Channels.Diamond

/-!
# The two ends of Theorem 2: zero calls and error `1/2`

Circuits are the October trees `ICO.BudgetQueryTree.Tree (Fin d × M) O q B` (as in Theorem 1):
adaptive instruments, unrestricted memory `M`, at most `q` calls in total to the two boxes, each
call acting as `A ⊗ id_M` or `B ⊗ id_M` (`ICO.AllChannelDilation.oracleChannel`).  Errors are in
half the diamond norm (`QIT.Channel.diamondTraceDistance`).

* `fullSwitchChannel A B` : `SW[A,B]` on control ⊗ target (`Fin 2 × Fin d`, control first, Kraus
  operators `|0⟩⟨0| ⊗ B_j A_i + |1⟩⟨1| ⊗ A_i B_j`);
  `plusSwitchChannel A B` : the switch with control prepared in `|+⟩`, a channel from the target
  (its map is the October `switchMap`, used in Theorem 1); `fullSwitch_prepare_plus` relates them.
* `zero_call_error` : "Zero calls incur error at least `1/2` by comparing identical boxes `I` with
  identical boxes `U` satisfying `U²|0⟩ = |1⟩`" (end of Appendix B), even with control `|+⟩`.
* `measureControlTree` : measure the control, call the boxes in the indicated order and output the
  measured control; two calls.  `measureControl_map` : "measuring the control first amounts to
  applying `Z` to the output control with probability `1/2`", and `measureControl_error` : "at
  `1/2` two calls suffice" (after Theorem 2).
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite
noncomputable section

variable {d : ℕ}

/-- `Z` on the control (`Fin 2 × Fin d`, control first). -/
def controlZ (d : ℕ) : CMatrix (Fin 2 × Fin d) :=
  Matrix.diagonal fun x => if x.1 = 0 then 1 else -1

/-- The switch Kraus operator `|0⟩⟨0| ⊗ B A + |1⟩⟨1| ⊗ A B` on `Fin 2 × Fin d`. -/
def switchKrausFull (A B : CMatrix (Fin d)) : CMatrix (Fin 2 × Fin d) :=
  Matrix.of fun x y => if x.1 = y.1 then (if x.1 = 0 then (B * A) x.2 y.2 else (A * B) x.2 y.2)
    else 0

namespace SimulationEdgesAux

/-- Block-diagonal operator `|0⟩⟨0| ⊗ P + |1⟩⟨1| ⊗ Q` on control ⊗ target. -/
def ctrlBlock (P Q : CMatrix (Fin d)) : CMatrix (Fin 2 × Fin d) :=
  Matrix.of fun x y => if x.1 = y.1 then (if x.1 = 0 then P x.2 y.2 else Q x.2 y.2) else 0

theorem switchKrausFull_eq_ctrlBlock (A B : CMatrix (Fin d)) :
    switchKrausFull A B = ctrlBlock (B * A) (A * B) := rfl

theorem ctrlBlock_conjTranspose (P Q : CMatrix (Fin d)) :
    (ctrlBlock P Q)ᴴ = ctrlBlock Pᴴ Qᴴ := by
  ext ⟨a, s⟩ ⟨b, t⟩
  fin_cases a <;> fin_cases b <;> simp [ctrlBlock]

theorem ctrlBlock_mul (P Q P' Q' : CMatrix (Fin d)) :
    ctrlBlock P Q * ctrlBlock P' Q' = ctrlBlock (P * P') (Q * Q') := by
  ext ⟨a, s⟩ ⟨b, t⟩
  fin_cases a <;> fin_cases b <;>
    simp [ctrlBlock, Matrix.mul_apply, Fintype.sum_prod_type]

theorem ctrlBlock_sum {ι : Type} [Fintype ι] (P Q : ι → CMatrix (Fin d)) :
    ∑ i, ctrlBlock (P i) (Q i) = ctrlBlock (∑ i, P i) (∑ i, Q i) := by
  ext ⟨a, s⟩ ⟨b, t⟩
  fin_cases a <;> fin_cases b <;> simp [ctrlBlock, Matrix.sum_apply]

theorem ctrlBlock_one : ctrlBlock (1 : CMatrix (Fin d)) 1 = 1 := by
  ext ⟨a, s⟩ ⟨b, t⟩
  fin_cases a <;> fin_cases b <;> simp [ctrlBlock, Matrix.one_apply]

theorem sum_gram_BA {I J : Type} [Fintype I] [Fintype J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ∑ ij : I × J, (B ij.2 * A ij.1)ᴴ * (B ij.2 * A ij.1) = 1 := by
  rw [Fintype.sum_prod_type]
  calc ∑ i, ∑ j, (B j * A i)ᴴ * (B j * A i)
      = ∑ i, (A i)ᴴ * (∑ j, (B j)ᴴ * B j) * A i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hB]; simpa using hA

theorem sum_gram_AB {I J : Type} [Fintype I] [Fintype J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ∑ ij : I × J, (A ij.1 * B ij.2)ᴴ * (A ij.1 * B ij.2) = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc ∑ j, ∑ i, (A i * B j)ᴴ * (A i * B j)
      = ∑ j, (B j)ᴴ * (∑ i, (A i)ᴴ * A i) * B j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hA]; simpa using hB

theorem star_ite_aux {α : Type} [Star α] (p : Prop) [Decidable p] (a b : α) :
    star (if p then a else b) = if p then star a else star b := by
  split_ifs <;> rfl

end SimulationEdgesAux

theorem switchKrausFull_complete {I J : Type} [Fintype I] [Fintype J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ∑ ij : I × J, (switchKrausFull (A ij.1) (B ij.2))ᴴ * switchKrausFull (A ij.1) (B ij.2) = 1 := by
  simp only [SimulationEdgesAux.switchKrausFull_eq_ctrlBlock,
    SimulationEdgesAux.ctrlBlock_conjTranspose, SimulationEdgesAux.ctrlBlock_mul]
  rw [SimulationEdgesAux.ctrlBlock_sum, SimulationEdgesAux.sum_gram_BA A B hA hB,
    SimulationEdgesAux.sum_gram_AB A B hA hB, SimulationEdgesAux.ctrlBlock_one]

/-- `SW[A,B]`, the quantum switch of the channels with Kraus operators `A`, `B`. -/
def fullSwitchChannel {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    Channel (Fin 2 × Fin d) (Fin 2 × Fin d) :=
  ICO.EmbeddingChannels.krausChannel (fun ij : I × J => switchKrausFull (A ij.1) (B ij.2))
    (switchKrausFull_complete A B hA hB)

namespace SimulationEdgesAux

theorem orderedPair_gram (U V : CMatrix (Fin d)) :
    (ICO.EmbeddedSwitch.orderedPair U V)ᴴ * ICO.EmbeddedSwitch.orderedPair U V =
      (V * U)ᴴ * (V * U) + (U * V)ᴴ * (U * V) := by
  ext p q
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [ICO.EmbeddedSwitch.orderedPair]

theorem sqrt2_inv_sq :
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  norm_num

theorem star_sqrt2_inv :
    star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) :=
  Complex.conj_ofReal _

theorem switchKraus_gram (U V : CMatrix (Fin d)) :
    (ICO.EmbeddedSwitch.switchKraus U V)ᴴ * ICO.EmbeddedSwitch.switchKraus U V =
      (1 / 2 : ℂ) • ((V * U)ᴴ * (V * U) + (U * V)ᴴ * (U * V)) := by
  rw [ICO.EmbeddedSwitch.switchKraus, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, orderedPair_gram, star_sqrt2_inv, sqrt2_inv_sq]

end SimulationEdgesAux

theorem embeddedSwitchKraus_complete {I J : Type} [Fintype I] [Fintype J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ∑ ij : I × J, (ICO.EmbeddedSwitch.switchKraus (A ij.1) (B ij.2))ᴴ *
      ICO.EmbeddedSwitch.switchKraus (A ij.1) (B ij.2) = 1 := by
  simp only [SimulationEdgesAux.switchKraus_gram]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, SimulationEdgesAux.sum_gram_BA A B hA hB,
    SimulationEdgesAux.sum_gram_AB A B hA hB, smul_add, ← add_smul]
  norm_num

/-- The switch with control prepared in `|+⟩`, as a channel from the target. -/
def plusSwitchChannel {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    Channel (Fin d) (Fin 2 × Fin d) :=
  ICO.EmbeddingChannels.krausChannel
    (fun ij : I × J => ICO.EmbeddedSwitch.switchKraus (A ij.1) (B ij.2))
    (embeddedSwitchKraus_complete A B hA hB)

theorem plusSwitchChannel_map {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (plusSwitchChannel A B hA hB).map = ICO.EmbeddingSwitchChannels.switchMap A B := by
  rfl

/-- The isometry `|t⟩ ↦ |+⟩|t⟩`. -/
def plusEncode (d : ℕ) : Matrix (Fin 2 × Fin d) (Fin d) ℂ :=
  Matrix.of fun x t => if x.2 = t then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

namespace SimulationEdgesAux

theorem switchKrausFull_mul_plusEncode (A B : CMatrix (Fin d)) :
    switchKrausFull A B * plusEncode d = ICO.EmbeddedSwitch.switchKraus A B := by
  ext ⟨c, o⟩ p
  fin_cases c <;>
    simp [switchKrausFull, plusEncode, ICO.EmbeddedSwitch.switchKraus,
      ICO.EmbeddedSwitch.orderedPair, Matrix.mul_apply, Fintype.sum_prod_type, mul_comm]

end SimulationEdgesAux

/-- Preparing the control in `|+⟩` and applying `SW[A,B]` gives the October `switchMap`. -/
theorem fullSwitch_prepare_plus {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (fullSwitchChannel A B hA hB).map.comp (MatrixMap.ofKraus fun _ : Unit => plusEncode d) =
      ICO.EmbeddingSwitchChannels.switchMap A B := by
  show (MatrixMap.ofKraus (fun ij : I × J => switchKrausFull (A ij.1) (B ij.2))).comp
      (MatrixMap.ofKraus fun _ : Unit => plusEncode d) =
    MatrixMap.ofKraus (fun ij : I × J => ICO.EmbeddedSwitch.switchKraus (A ij.1) (B ij.2))
  rw [MatrixMap.ofKraus_comp_ofKraus]
  apply LinearMap.ext
  intro X
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type,
    Fintype.sum_unique, SimulationEdgesAux.switchKrausFull_mul_plusEncode]

theorem unitary_kraus_complete (U : Matrix.unitaryGroup (Fin d) ℂ) :
    ∑ _ : Unit, ((U : CMatrix (Fin d)))ᴴ * (U : CMatrix (Fin d)) = 1 := by
  rw [Fintype.sum_unique, ← Matrix.star_eq_conjTranspose]
  exact Matrix.UnitaryGroup.star_mul_self U

namespace SimulationEdgesAux

/-- A circuit without calls does not depend on the boxes. -/
theorem zeroBudget_map {H O B : Type} [Fintype H] [Fintype O] [Fintype B]
    [DecidableEq H] [DecidableEq O] [DecidableEq B] {q : ℕ}
    (tree : ICO.BudgetQueryTree.Tree H O q B) (hq : q = 0)
    (first second third fourth : Channel H H) :
    (tree.channel first second).map = (tree.channel third fourth).map := by
  induction tree with
  | stop after => rfl
  | query b after ih => omega
  | node instrument next ih =>
    change (∑ j, ((next j).channel first second).map.comp
      (ICO.InstrumentCompression.branchMap instrument j)) =
      ∑ j, ((next j).channel third fourth).map.comp
        (ICO.InstrumentCompression.branchMap instrument j)
    simp_rw [ih _ hq]

theorem state_dist_le_one {a : Type} [Fintype a] [DecidableEq a] (ρ σ : State a) :
    ρ.normalizedTraceDistance σ ≤ 1 := by
  rw [State.normalizedTraceDistance_eq_matrix, normalizedTraceDistance_eq,
    traceNormDistance_eq_traceNorm_sub]
  have h := traceNorm_add_le ρ.matrix (-σ.matrix)
  rw [traceNorm_neg, ← sub_eq_add_neg, traceNorm_posSemidef_eq_trace_re _ ρ.pos,
    traceNorm_posSemidef_eq_trace_re _ σ.pos, ρ.trace_re_eq_one, σ.trace_re_eq_one] at h
  linarith

theorem input_le_diamond {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b]
    [DecidableEq b] (Φ Ψ : Channel a b) (ω : State (a × a)) :
    ((Φ.prod (Channel.idChannel a)).applyState ω).normalizedTraceDistance
      ((Ψ.prod (Channel.idChannel a)).applyState ω) ≤ Φ.diamondTraceDistance Ψ := by
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro y ⟨ρ, rfl⟩
    exact state_dist_le_one _ _
  · exact ⟨ω, rfl⟩

theorem accept_gap {a : Type} [Fintype a] [DecidableEq a] (ρ σ : State a) (E : CMatrix a)
    (hE0 : E.PosSemidef) (hE1 : E ≤ 1) :
    ((ρ.matrix * E).trace).re - ((σ.matrix * E).trace).re ≤ ρ.normalizedTraceDistance σ := by
  rw [State.normalizedTraceDistance_eq_posPart_trace]
  have h := hermitian_trace_mul_effect_le_posPart_trace (ρ.matrix - σ.matrix) E
    (ρ.pos.isHermitian.sub σ.pos.isHermitian) hE0 hE1
  rwa [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at h

/-- The projector onto target level `i1` (identity on the control). -/
def effE0 (i1 : Fin d) : CMatrix (Fin 2 × Fin d) :=
  Matrix.diagonal fun x => if x.2 = i1 then 1 else 0

theorem effE_posSemidef (i1 : Fin d) :
    (effE0 i1 ⊗ₖ (1 : CMatrix (Fin d))).PosSemidef := by
  refine Matrix.PosSemidef.kronecker ?_ Matrix.PosSemidef.one
  rw [effE0, Matrix.posSemidef_diagonal_iff]
  intro x
  split_ifs <;> simp

theorem effE_le_one (i1 : Fin d) : effE0 i1 ⊗ₖ (1 : CMatrix (Fin d)) ≤ 1 := by
  rw [Matrix.le_iff]
  have h : (1 : CMatrix ((Fin 2 × Fin d) × Fin d)) - effE0 i1 ⊗ₖ (1 : CMatrix (Fin d)) =
      (1 - effE0 i1) ⊗ₖ (1 : CMatrix (Fin d)) := by
    rw [sub_eq_iff_eq_add, ← Matrix.add_kronecker, sub_add_cancel, Matrix.one_kronecker_one]
  rw [h]
  refine Matrix.PosSemidef.kronecker ?_ Matrix.PosSemidef.one
  rw [effE0, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
  intro x
  split_ifs <;> simp

theorem acc_prod (Φ : Channel (Fin d) (Fin 2 × Fin d)) (ρ : State (Fin d)) (i1 : Fin d) :
    (((Φ.prod (Channel.idChannel (Fin d))).applyState (ρ.prod ρ)).matrix *
      (effE0 i1 ⊗ₖ (1 : CMatrix (Fin d)))).trace = (Φ.map ρ.matrix * effE0 i1).trace := by
  rw [Channel.applyState_prod]
  show ((Φ.map ρ.matrix ⊗ₖ (Channel.idChannel (Fin d)).map ρ.matrix) *
      (effE0 i1 ⊗ₖ (1 : CMatrix (Fin d)))).trace = _
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.mul_one,
    (Channel.idChannel (Fin d)).tracePreserving ρ.matrix, ρ.trace_eq_one, mul_one]

/-- Acceptance probability of the effect `effE0 i1` on `Φ(|i0⟩⟨i0|)`. -/
def accVal (i0 i1 : Fin d) (Φ : Channel (Fin d) (Fin 2 × Fin d)) : ℝ :=
  ((Φ.map (Matrix.single i0 i0 1) * effE0 i1).trace).re

theorem accVal_sub_le_diamond [NeZero d] (i0 i1 : Fin d)
    (Φ Ψ : Channel (Fin d) (Fin 2 × Fin d)) :
    accVal i0 i1 Φ - accVal i0 i1 Ψ ≤ Φ.diamondTraceDistance Ψ := by
  have hg := accept_gap
    ((Φ.prod (Channel.idChannel (Fin d))).applyState
      ((QIT.Classical.basisState i0).prod (QIT.Classical.basisState i0)))
    ((Ψ.prod (Channel.idChannel (Fin d))).applyState
      ((QIT.Classical.basisState i0).prod (QIT.Classical.basisState i0)))
    _ (effE_posSemidef i1) (effE_le_one i1)
  rw [acc_prod, acc_prod] at hg
  exact hg.trans (input_le_diamond Φ Ψ _)

theorem accVal_sub_le_diamond' [NeZero d] (i0 i1 : Fin d)
    (Φ Ψ : Channel (Fin d) (Fin 2 × Fin d)) :
    accVal i0 i1 Ψ - accVal i0 i1 Φ ≤ Φ.diamondTraceDistance Ψ := by
  have hg := accept_gap
    ((Ψ.prod (Channel.idChannel (Fin d))).applyState
      ((QIT.Classical.basisState i0).prod (QIT.Classical.basisState i0)))
    ((Φ.prod (Channel.idChannel (Fin d))).applyState
      ((QIT.Classical.basisState i0).prod (QIT.Classical.basisState i0)))
    _ (effE_posSemidef i1) (effE_le_one i1)
  rw [acc_prod, acc_prod, State.normalizedTraceDistance_comm] at hg
  exact hg.trans (input_le_diamond Φ Ψ _)

theorem accVal_congr (i0 i1 : Fin d) {Φ Ψ : Channel (Fin d) (Fin 2 × Fin d)}
    (h : Φ.map = Ψ.map) : accVal i0 i1 Φ = accVal i0 i1 Ψ := by
  unfold accVal
  rw [h]

theorem mul_single_mul_conjTranspose_apply {m n : Type} [Fintype n] [DecidableEq n]
    (K : Matrix m n ℂ) (i0 : n) (x y : m) :
    (K * Matrix.single i0 i0 (1 : ℂ) * Kᴴ) x y = K x i0 * star (K y i0) := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul]

theorem trace_mul_diag_eq {α : Type} [Fintype α] [DecidableEq α] (M : CMatrix α)
    (f : α → ℂ) : (M * Matrix.diagonal f).trace = ∑ x, M x x * f x := by
  simp [Matrix.trace, Matrix.mul_diagonal]

theorem switchKraus_self_apply (U : CMatrix (Fin d)) (x : Fin 2 × Fin d) (p : Fin d) :
    ICO.EmbeddedSwitch.switchKraus U U x p = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (U * U) x.2 p := by
  simp only [ICO.EmbeddedSwitch.switchKraus, ICO.EmbeddedSwitch.orderedPair, Matrix.smul_apply,
    smul_eq_mul, ite_self]

theorem switch_acc_trace (U : CMatrix (Fin d)) (hU : ∑ _ : Unit, Uᴴ * U = 1) (i0 i1 : Fin d) :
    ((plusSwitchChannel (fun _ : Unit => U) (fun _ : Unit => U) hU hU).map
        (Matrix.single i0 i0 1) * effE0 i1).trace = (U * U) i1 i0 * star ((U * U) i1 i0) := by
  show (MatrixMap.ofKraus (fun _ : Unit × Unit => ICO.EmbeddedSwitch.switchKraus U U)
      (Matrix.single i0 i0 1) * effE0 i1).trace = _
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type,
    Fintype.sum_unique]
  rw [effE0, trace_mul_diag_eq]
  simp only [mul_single_mul_conjTranspose_apply, switchKraus_self_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.sum_univ_two]
  rw [star_mul', star_sqrt2_inv]
  linear_combination (2 * ((U * U) i1 i0 * star ((U * U) i1 i0))) * sqrt2_inv_sq

theorem accVal_switch (i0 i1 : Fin d) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    accVal i0 i1 (plusSwitchChannel (fun _ : Unit => (U : CMatrix (Fin d)))
      (fun _ : Unit => (U : CMatrix (Fin d))) (unitary_kraus_complete U)
      (unitary_kraus_complete U)) =
    (((U : CMatrix (Fin d)) * U) i1 i0 * star (((U : CMatrix (Fin d)) * U) i1 i0)).re := by
  unfold accVal
  rw [switch_acc_trace]

/-- The permutation matrix of the transposition of `i0` and `i1`. -/
def swapMat (i0 i1 : Fin d) : CMatrix (Fin d) :=
  Matrix.of fun a b => if Equiv.swap i0 i1 a = b then (1 : ℂ) else 0

theorem swapMat_mul_self (i0 i1 : Fin d) : swapMat i0 i1 * swapMat i0 i1 = 1 := by
  ext a b
  simp only [swapMat, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Equiv.swap_apply_self, Matrix.one_apply]

theorem swapMat_conjTranspose (i0 i1 : Fin d) : (swapMat i0 i1)ᴴ = swapMat i0 i1 := by
  ext a b
  simp only [swapMat, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : Equiv.swap i0 i1 a = b
  · have h' : Equiv.swap i0 i1 b = a := by rw [← h, Equiv.swap_apply_self]
    simp [h, h']
  · have h' : Equiv.swap i0 i1 b ≠ a := fun h' => h (by rw [← h', Equiv.swap_apply_self])
    simp [h, h']

/-- A square root of the transposition: `((1+i)/2) 1 + ((1-i)/2) P`. -/
def sqrtSwap (i0 i1 : Fin d) : CMatrix (Fin d) :=
  ((1 + Complex.I) / 2) • (1 : CMatrix (Fin d)) + ((1 - Complex.I) / 2) • swapMat i0 i1

theorem star_alpha : star ((1 + Complex.I) / 2 : ℂ) = (1 - Complex.I) / 2 := by
  rw [Complex.star_def, map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]
  ring

theorem star_beta : star ((1 - Complex.I) / 2 : ℂ) = (1 + Complex.I) / 2 := by
  rw [Complex.star_def, map_div₀, map_sub, map_one, Complex.conj_I, map_ofNat]
  ring

theorem coef_aa : (1 + Complex.I) / 2 * ((1 + Complex.I) / 2) = Complex.I / 2 := by
  linear_combination (1 / 4 : ℂ) * Complex.I_sq

theorem coef_bb : (1 - Complex.I) / 2 * ((1 - Complex.I) / 2) = -(Complex.I / 2) := by
  linear_combination (1 / 4 : ℂ) * Complex.I_sq

theorem coef_ab : (1 + Complex.I) / 2 * ((1 - Complex.I) / 2) = 1 / 2 := by
  linear_combination (-1 / 4 : ℂ) * Complex.I_sq

theorem coef_ba : (1 - Complex.I) / 2 * ((1 + Complex.I) / 2) = 1 / 2 := by
  linear_combination (-1 / 4 : ℂ) * Complex.I_sq

theorem sqrtSwap_unitary (i0 i1 : Fin d) : star (sqrtSwap i0 i1) * sqrtSwap i0 i1 = 1 := by
  rw [Matrix.star_eq_conjTranspose, sqrtSwap, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    swapMat_conjTranspose, star_alpha, star_beta]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    swapMat_mul_self, smul_smul, coef_aa, coef_bb, coef_ab, coef_ba]
  module

theorem sqrtSwap_sq (i0 i1 : Fin d) : sqrtSwap i0 i1 * sqrtSwap i0 i1 = swapMat i0 i1 := by
  rw [sqrtSwap]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    swapMat_mul_self, smul_smul, coef_aa, coef_bb, coef_ab, coef_ba]
  module

theorem zero_call_core [NeZero d] (hd : 2 ≤ d)
    (C : Matrix.unitaryGroup (Fin d) ℂ → Channel (Fin d) (Fin 2 × Fin d))
    (hC : ∀ U, (C U).map = (C 1).map) :
    ∃ U : Matrix.unitaryGroup (Fin d) ℂ,
      1 / 2 ≤ (C U).diamondTraceDistance
        (plusSwitchChannel (fun _ : Unit => (U : CMatrix (Fin d)))
          (fun _ : Unit => (U : CMatrix (Fin d))) (unitary_kraus_complete U)
          (unitary_kraus_complete U)) := by
  obtain ⟨i0, i1, h10⟩ : ∃ i0 i1 : Fin d, i1 ≠ i0 :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  by_cases hx : 1 / 2 ≤ accVal i0 i1 (C 1)
  · refine ⟨1, le_trans ?_ (accVal_sub_le_diamond i0 i1 _ _)⟩
    rw [accVal_switch]
    simpa [Matrix.one_apply_ne h10] using hx
  · let U₀ : Matrix.unitaryGroup (Fin d) ℂ :=
      ⟨sqrtSwap i0 i1, Matrix.mem_unitaryGroup_iff'.mpr (sqrtSwap_unitary i0 i1)⟩
    have hU₀ : (U₀ : CMatrix (Fin d)) = sqrtSwap i0 i1 := rfl
    refine ⟨U₀, le_trans ?_ (accVal_sub_le_diamond' i0 i1 _ _)⟩
    rw [accVal_switch, accVal_congr i0 i1 (hC U₀), hU₀, sqrtSwap_sq]
    have hP : swapMat i0 i1 i1 i0 = 1 := by simp [swapMat]
    rw [hP, star_one, mul_one, Complex.one_re]
    linarith [not_le.mp hx]

end SimulationEdgesAux

/-- **Zero calls incur error at least `1/2`** (Theorem 2), already for identical unitary boxes and
control `|+⟩`: a circuit without calls cannot tell `A = B = I` from `A = B = U` with
`U²|0⟩ = |1⟩`. -/
theorem zero_call_error {M : Type} [Fintype M] [DecidableEq M] [NeZero d] (hd : 2 ≤ d)
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) 0 (Fin d)) :
    ∃ U : Matrix.unitaryGroup (Fin d) ℂ,
      1 / 2 ≤ (tree.channel
          (ICO.AllChannelDilation.oracleChannel (M := M) (fun _ : Unit => (U : CMatrix (Fin d)))
            (unitary_kraus_complete U))
          (ICO.AllChannelDilation.oracleChannel (M := M) (fun _ : Unit => (U : CMatrix (Fin d)))
            (unitary_kraus_complete U))).diamondTraceDistance
        (plusSwitchChannel (fun _ : Unit => (U : CMatrix (Fin d)))
          (fun _ : Unit => (U : CMatrix (Fin d))) (unitary_kraus_complete U)
          (unitary_kraus_complete U)) := by
  exact SimulationEdgesAux.zero_call_core hd
    (fun U => tree.channel
      (ICO.AllChannelDilation.oracleChannel (M := M) (fun _ : Unit => (U : CMatrix (Fin d)))
        (unitary_kraus_complete U))
      (ICO.AllChannelDilation.oracleChannel (M := M) (fun _ : Unit => (U : CMatrix (Fin d)))
        (unitary_kraus_complete U)))
    (fun U => SimulationEdgesAux.zeroBudget_map tree rfl _ _ _ _)

/-- The control readout: `|c, t⟩ ↦ |t⟩|c⟩` with outcome `c`. -/
def controlReadout (d : ℕ) :
    ICO.InstrumentCompression.Instrument (Fin 2 × Fin d) (Fin d × Fin 2) (Fin 2) where
  op c := Matrix.of fun (y : Fin d × Fin 2) (x : Fin 2 × Fin d) =>
    if x.1 = c ∧ y.2 = c ∧ y.1 = x.2 then 1 else 0
  complete := by
    ext ⟨a, s⟩ ⟨b, t⟩
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.one_apply, SimulationEdgesAux.star_ite_aux] <;>
      (split_ifs <;> simp_all)

namespace SimulationEdgesAux

/-- The Kraus operator of `restoreControl`. -/
def restoreK (d : ℕ) : Matrix (Fin 2 × Fin d) (Fin d × Fin 2) ℂ :=
  Matrix.of fun (y : Fin 2 × Fin d) (x : Fin d × Fin 2) =>
    if y.1 = x.2 ∧ y.2 = x.1 then (1 : ℂ) else 0

theorem restoreK_complete (d : ℕ) : ∑ _ : Unit, (restoreK d)ᴴ * restoreK d = 1 := by
  rw [Fintype.sum_unique]
  ext ⟨t, m⟩ ⟨t', m'⟩
  fin_cases m <;> fin_cases m' <;>
    simp [restoreK, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
      star_ite_aux] <;>
    (split_ifs <;> simp_all)

end SimulationEdgesAux

/-- The output map `|t⟩|c⟩ ↦ |c, t⟩`. -/
def restoreControl (d : ℕ) : Channel (Fin d × Fin 2) (Fin 2 × Fin d) :=
  ICO.EmbeddingChannels.krausChannel
    (fun _ : Unit => Matrix.of fun (y : Fin 2 × Fin d) (x : Fin d × Fin 2) =>
      if y.1 = x.2 ∧ y.2 = x.1 then (1 : ℂ) else 0) (by
      exact SimulationEdgesAux.restoreK_complete d)

/-- Measure the control; on `0` call `A` then `B`, on `1` call `B` then `A`; output the measured
control with the target.  Two calls. -/
def measureControlTree (d : ℕ) :
    ICO.BudgetQueryTree.Tree (Fin d × Fin 2) (Fin 2 × Fin d) 2 (Fin 2 × Fin d) :=
  .node (controlReadout d) fun c =>
    if c = 0 then .query false (.query true (.stop (restoreControl d)))
    else .query true (.query false (.stop (restoreControl d)))

namespace SimulationEdgesAux

/-- The projector onto control value `c`. -/
def ctrlProj (d : ℕ) (c : Fin 2) : CMatrix (Fin 2 × Fin d) :=
  Matrix.diagonal fun x => if x.1 = c then 1 else 0

theorem tree_node_map {H O B C L : Type} [Fintype H] [Fintype O] [Fintype B] [Fintype C]
    [Fintype L] [DecidableEq H] [DecidableEq O] [DecidableEq B] [DecidableEq C] [DecidableEq L]
    {q : ℕ} (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → ICO.BudgetQueryTree.Tree H O q C) (first second : Channel H H) (X : CMatrix B) :
    ((ICO.BudgetQueryTree.Tree.node I next).channel first second).map X =
      ∑ l, ((next l).channel first second).map (I.op l * X * (I.op l)ᴴ) :=
  ICO.InstrumentCompression.adaptiveMap_apply I (fun l => (next l).channel first second) X

theorem measureTree_map (first second : Channel (Fin d × Fin 2) (Fin d × Fin 2))
    (X : CMatrix (Fin 2 × Fin d)) :
    ((measureControlTree d).channel first second).map X =
      (restoreControl d).map (second.map (first.map
        ((controlReadout d).op 0 * X * ((controlReadout d).op 0)ᴴ))) +
      (restoreControl d).map (first.map (second.map
        ((controlReadout d).op 1 * X * ((controlReadout d).op 1)ᴴ))) := by
  rw [measureControlTree, tree_node_map, Fin.sum_univ_two]
  simp only [ICO.BudgetQueryTree.Tree.query_map, ICO.BudgetQueryTree.Tree.stop_map,
    LinearMap.comp_apply, Fin.isValue, ↓reduceIte, Bool.false_eq_true, one_ne_zero]

theorem restoreK_mul_kron (M : CMatrix (Fin d)) :
    restoreK d * (M ⊗ₖ (1 : CMatrix (Fin 2))) = ((1 : CMatrix (Fin 2)) ⊗ₖ M) * restoreK d := by
  ext ⟨c, s⟩ ⟨t, m⟩
  fin_cases c <;> fin_cases m <;>
    simp [restoreK, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]

theorem restoreK_mul_op (c : Fin 2) :
    restoreK d * (controlReadout d).op c = ctrlProj d c := by
  ext ⟨a, s⟩ ⟨b, t⟩
  fin_cases c <;> fin_cases a <;> fin_cases b <;>
    simp [restoreK, controlReadout, ctrlProj, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.diagonal_apply]

theorem ctrlProj_zero_mul_switch (A B : CMatrix (Fin d)) :
    ctrlProj d 0 * switchKrausFull A B = ((1 : CMatrix (Fin 2)) ⊗ₖ (B * A)) * ctrlProj d 0 := by
  ext ⟨a, s⟩ ⟨b, t⟩
  fin_cases a <;> fin_cases b <;>
    simp [ctrlProj, switchKrausFull, Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem ctrlProj_one_mul_switch (A B : CMatrix (Fin d)) :
    ctrlProj d 1 * switchKrausFull A B = ((1 : CMatrix (Fin 2)) ⊗ₖ (A * B)) * ctrlProj d 1 := by
  ext ⟨a, s⟩ ⟨b, t⟩
  fin_cases a <;> fin_cases b <;>
    simp [ctrlProj, switchKrausFull, Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem kraus_branch0 (A B : CMatrix (Fin d)) :
    restoreK d * (B ⊗ₖ (1 : CMatrix (Fin 2))) * (A ⊗ₖ (1 : CMatrix (Fin 2))) *
      (controlReadout d).op 0 = ctrlProj d 0 * switchKrausFull A B := by
  rw [ctrlProj_zero_mul_switch, restoreK_mul_kron,
    Matrix.mul_assoc ((1 : CMatrix (Fin 2)) ⊗ₖ B), restoreK_mul_kron,
    ← Matrix.mul_assoc ((1 : CMatrix (Fin 2)) ⊗ₖ B), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_assoc, restoreK_mul_op]

theorem kraus_branch1 (A B : CMatrix (Fin d)) :
    restoreK d * (A ⊗ₖ (1 : CMatrix (Fin 2))) * (B ⊗ₖ (1 : CMatrix (Fin 2))) *
      (controlReadout d).op 1 = ctrlProj d 1 * switchKrausFull A B := by
  rw [ctrlProj_one_mul_switch, restoreK_mul_kron,
    Matrix.mul_assoc ((1 : CMatrix (Fin 2)) ⊗ₖ A), restoreK_mul_kron,
    ← Matrix.mul_assoc ((1 : CMatrix (Fin 2)) ⊗ₖ A), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_assoc, restoreK_mul_op]

theorem ofKraus_three_apply {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] {ι κ : Type} [Fintype ι] [Fintype κ]
    (R : Matrix c b ℂ) (K2 : κ → Matrix b b ℂ) (K1 : ι → Matrix b b ℂ) (W : Matrix b a ℂ)
    (X : CMatrix a) :
    MatrixMap.ofKraus (fun _ : Unit => R) (MatrixMap.ofKraus K2 (MatrixMap.ofKraus K1
      (W * X * Wᴴ))) =
      ∑ i, ∑ k, (R * K2 k * K1 i * W) * X * (R * K2 k * K1 i * W)ᴴ := by
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_unique,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  exact Finset.sum_comm

theorem branch0_eq {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) (X : CMatrix (Fin 2 × Fin d)) :
    (restoreControl d).map ((ICO.AllChannelDilation.oracleChannel (M := Fin 2) B hB).map
      ((ICO.AllChannelDilation.oracleChannel (M := Fin 2) A hA).map
        ((controlReadout d).op 0 * X * ((controlReadout d).op 0)ᴴ))) =
      ∑ i, ∑ j, (ctrlProj d 0 * switchKrausFull (A i) (B j)) * X *
        (ctrlProj d 0 * switchKrausFull (A i) (B j))ᴴ := by
  show MatrixMap.ofKraus (fun _ : Unit => restoreK d)
      (MatrixMap.ofKraus (fun j => B j ⊗ₖ (1 : CMatrix (Fin 2)))
        (MatrixMap.ofKraus (fun i => A i ⊗ₖ (1 : CMatrix (Fin 2)))
          ((controlReadout d).op 0 * X * ((controlReadout d).op 0)ᴴ))) = _
  rw [ofKraus_three_apply]
  simp only [kraus_branch0]

theorem branch1_eq {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) (X : CMatrix (Fin 2 × Fin d)) :
    (restoreControl d).map ((ICO.AllChannelDilation.oracleChannel (M := Fin 2) A hA).map
      ((ICO.AllChannelDilation.oracleChannel (M := Fin 2) B hB).map
        ((controlReadout d).op 1 * X * ((controlReadout d).op 1)ᴴ))) =
      ∑ i, ∑ j, (ctrlProj d 1 * switchKrausFull (A i) (B j)) * X *
        (ctrlProj d 1 * switchKrausFull (A i) (B j))ᴴ := by
  show MatrixMap.ofKraus (fun _ : Unit => restoreK d)
      (MatrixMap.ofKraus (fun i => A i ⊗ₖ (1 : CMatrix (Fin 2)))
        (MatrixMap.ofKraus (fun j => B j ⊗ₖ (1 : CMatrix (Fin 2)))
          ((controlReadout d).op 1 * X * ((controlReadout d).op 1)ᴴ))) = _
  rw [ofKraus_three_apply, Finset.sum_comm]
  simp only [kraus_branch1]

theorem half_Z (Y : CMatrix (Fin 2 × Fin d)) :
    (1 / 2 : ℂ) • (Y + controlZ d * Y * controlZ d) =
      ctrlProj d 0 * Y * ctrlProj d 0 + ctrlProj d 1 * Y * ctrlProj d 1 := by
  ext ⟨a, s⟩ ⟨b, t⟩
  fin_cases a <;> fin_cases b <;>
    simp [controlZ, ctrlProj, Matrix.diagonal_mul, Matrix.mul_diagonal] <;> ring

theorem ctrlProj_conjTranspose (c : Fin 2) : (ctrlProj d c)ᴴ = ctrlProj d c := by
  unfold ctrlProj
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  simp only [Pi.star_apply]
  split_ifs <;> simp

theorem proj_switch {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (P : CMatrix (Fin 2 × Fin d)) (hP : Pᴴ = P)
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) (X : CMatrix (Fin 2 × Fin d)) :
    P * (fullSwitchChannel A B hA hB).map X * P =
      ∑ ij : I × J, (P * switchKrausFull (A ij.1) (B ij.2)) * X *
        (P * switchKrausFull (A ij.1) (B ij.2))ᴴ := by
  show P * (∑ ij : I × J, switchKrausFull (A ij.1) (B ij.2) * X *
      (switchKrausFull (A ij.1) (B ij.2))ᴴ) * P = _
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [Matrix.conjTranspose_mul, hP]
  simp only [Matrix.mul_assoc]

end SimulationEdgesAux

/-- Measuring the control first amounts to applying `Z` to the output control with probability
`1/2`. -/
theorem measureControl_map {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) (X : CMatrix (Fin 2 × Fin d)) :
    ((measureControlTree d).channel (ICO.AllChannelDilation.oracleChannel (M := Fin 2) A hA)
        (ICO.AllChannelDilation.oracleChannel (M := Fin 2) B hB)).map X =
      (1 / 2 : ℂ) • ((fullSwitchChannel A B hA hB).map X +
        controlZ d * (fullSwitchChannel A B hA hB).map X * controlZ d) := by
  rw [SimulationEdgesAux.measureTree_map, SimulationEdgesAux.branch0_eq,
    SimulationEdgesAux.branch1_eq, SimulationEdgesAux.half_Z,
    SimulationEdgesAux.proj_switch _ (SimulationEdgesAux.ctrlProj_conjTranspose 0),
    SimulationEdgesAux.proj_switch _ (SimulationEdgesAux.ctrlProj_conjTranspose 1),
    Fintype.sum_prod_type, Fintype.sum_prod_type]

namespace SimulationEdgesAux

theorem controlZ_conjTranspose : (controlZ d)ᴴ = controlZ d := by
  unfold controlZ
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  simp only [Pi.star_apply]
  split_ifs <;> simp

theorem controlZ_mul_self : controlZ d * controlZ d = 1 := by
  unfold controlZ
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  split_ifs <;> simp

theorem controlZ_complete : ∑ _ : Unit, (controlZ d)ᴴ * controlZ d = 1 := by
  rw [Fintype.sum_unique, controlZ_conjTranspose, controlZ_mul_self]

theorem mapKron_add_left {a b r s : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    (Φ Ψ : MatrixMap a b) (Γ : MatrixMap r s) :
    MatrixMap.kron (Φ + Ψ) Γ = MatrixMap.kron Φ Γ + MatrixMap.kron Ψ Γ := by
  apply LinearMap.ext
  intro X
  ext br br'
  simp [MatrixMap.kron, add_mul, mul_add, Finset.sum_add_distrib]

theorem mapKron_smul_left {a b r s : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    (c : ℂ) (Φ : MatrixMap a b) (Γ : MatrixMap r s) :
    MatrixMap.kron (c • Φ) Γ = c • MatrixMap.kron Φ Γ := by
  apply LinearMap.ext
  intro X
  ext br br'
  simp [MatrixMap.kron, Finset.mul_sum, mul_assoc, mul_left_comm]

theorem half_mix_diamond_le {a : Type} [Fintype a] [DecidableEq a] [Nonempty a]
    (C Φ Ψ : Channel a a) (hC : C.map = (1 / 2 : ℂ) • (Φ.map + Ψ.map)) :
    C.diamondTraceDistance Φ ≤ 1 / 2 := by
  apply Channel.diamondTraceDistance_le_of_inputReferenceBound
  intro ω
  have hmat : ((C.prod (Channel.idChannel a)).applyState ω).matrix =
      (1 / 2 : ℂ) • (((Φ.prod (Channel.idChannel a)).applyState ω).matrix +
        ((Ψ.prod (Channel.idChannel a)).applyState ω).matrix) := by
    show MatrixMap.kron C.map (Channel.idChannel a).map ω.matrix =
      (1 / 2 : ℂ) • (MatrixMap.kron Φ.map (Channel.idChannel a).map ω.matrix +
        MatrixMap.kron Ψ.map (Channel.idChannel a).map ω.matrix)
    rw [hC, mapKron_smul_left, mapKron_add_left, LinearMap.smul_apply, LinearMap.add_apply]
  set Y := (Φ.prod (Channel.idChannel a)).applyState ω
  set Y' := (Ψ.prod (Channel.idChannel a)).applyState ω
  rw [State.normalizedTraceDistance_eq_matrix, hmat, normalizedTraceDistance_eq,
    traceNormDistance_eq_traceNorm_sub]
  have hsub : (1 / 2 : ℂ) • (Y.matrix + Y'.matrix) - Y.matrix =
      (((1 / 2 : ℝ)) : ℂ) • (Y'.matrix + -Y.matrix) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul]
    push_cast
    ring
  rw [hsub, traceNorm_real_smul_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have htri := traceNorm_add_le Y'.matrix (-Y.matrix)
  rw [traceNorm_neg, traceNorm_posSemidef_eq_trace_re _ Y'.pos,
    traceNorm_posSemidef_eq_trace_re _ Y.pos, Y'.trace_re_eq_one, Y.trace_re_eq_one] at htri
  linarith

end SimulationEdgesAux

/-- **At error `1/2` two calls suffice** for every pair of channels. -/
theorem measureControl_error [NeZero d] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ((measureControlTree d).channel (ICO.AllChannelDilation.oracleChannel (M := Fin 2) A hA)
        (ICO.AllChannelDilation.oracleChannel (M := Fin 2) B hB)).diamondTraceDistance
      (fullSwitchChannel A B hA hB) ≤ 1 / 2 := by
  let Zch : Channel (Fin 2 × Fin d) (Fin 2 × Fin d) :=
    ICO.EmbeddingChannels.krausChannel (fun _ : Unit => controlZ d)
      SimulationEdgesAux.controlZ_complete
  have hZ : ∀ X, ((Zch.comp (fullSwitchChannel A B hA hB)).map X) =
      controlZ d * (fullSwitchChannel A B hA hB).map X * controlZ d := by
    intro X
    show ∑ _ : Unit, controlZ d * (fullSwitchChannel A B hA hB).map X * (controlZ d)ᴴ = _
    rw [Fintype.sum_unique, SimulationEdgesAux.controlZ_conjTranspose]
  apply SimulationEdgesAux.half_mix_diamond_le _ _ (Zch.comp (fullSwitchChannel A B hA hB))
  apply LinearMap.ext
  intro X
  rw [measureControl_map, LinearMap.smul_apply, LinearMap.add_apply, hZ]

end
end Indefinite
