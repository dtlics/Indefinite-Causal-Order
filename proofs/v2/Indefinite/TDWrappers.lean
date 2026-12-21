import Indefinite.ExactSimulation
import Indefinite.LCMain
import Indefinite.OrdinaryLowerBound
import QIT.States.MaximallyEntangled

/-!
# Referee-polish wrappers (`TDWrappers`)

Two small corollaries closing the minor statement-form polish notes flagged during the main-text
audit (`#7`):

* **Theorem 1, control-as-input form (`Q₀(d) = ∞`, `intro.tex:75-79`)**:
  `ExactSimulation.exact_simulation` proves exact-simulation impossibility for circuits receiving
  only the target (control fixed in `|+⟩`).  `no_bounded_circuit_full` derives the control-as-input
  form (`tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)`): for every
  `d ≥ 2`, finite memory `M`, and budget `q`, there is a qubit basis `U` such that with identical
  boxes `A = B = mixKraus d U` (a uniform mixture of two unitaries, `mixKraus_mem_unitaryGroup`)
  the half diamond error `TC.simulationError` is strictly positive and the circuit channel differs
  from `fullSwitchChannel`.  `no_zero_error_full` records the resulting `Q₀(d) = ∞` negation of
  `sup_{A,B} ½‖QC[A,B] - SW[A,B]‖_◇ ≤ 0`.
* **Theorem 3, arbitrary-Kraus ordinary lower bound (`intro.tex:135-140`, `noise.tex`)**:
  `Indefinite.ordinary_lower_bound` is stated for the explicit Kraus families
  `promiseDephasingKraus` and `promiseDepolarizingKraus`.  Using channel independence
  (`OLB.circuitState_congr`), `ordinary_lower_bound_kraus` lifts the exact same `Ω(√d/p)` bound to
  arbitrary complete Kraus families realizing `promiseDephasing p U` and `promiseDepolarizing p`.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite.TD

noncomputable section

/-! ### Strict positivity of diamond distance for distinct channels -/

/-- Two channels on a nonempty input system with distinct underlying linear maps have strictly
positive half diamond distance (`Channel.diamondTraceDistance`), detected on the canonical
maximally entangled input `State.maximallyEntangled (Equiv.refl a)`. -/
theorem diamondTraceDistance_pos_of_map_ne {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b] {Φ Ψ : Channel a b} (hne : Φ.map ≠ Ψ.map) :
    0 < Φ.diamondTraceDistance Ψ := by
  refine lt_of_le_of_ne (TC.diamond_nonneg Φ Ψ) ?_
  intro hzero
  have hzero' : Φ.diamondTraceDistance Ψ = 0 := hzero.symm
  let ω : State (a × a) := State.maximallyEntangled (Equiv.refl a)
  have htd :
      ((Φ.prod (Channel.idChannel a)).applyState ω).normalizedTraceDistance
        ((Ψ.prod (Channel.idChannel a)).applyState ω) = 0 :=
    le_antisymm
      ((SimulationEdgesAux.input_le_diamond Φ Ψ ω).trans hzero'.le)
      (State.normalizedTraceDistance_nonneg _ _)
  have hmat :
      ((Φ.prod (Channel.idChannel a)).applyState ω).matrix =
        ((Ψ.prod (Channel.idChannel a)).applyState ω).matrix :=
    State.matrix_eq_of_normalizedTraceDistance_eq_zero htd
  have hcard_pos : (0 : ℝ) < (Fintype.card a : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hcoef :
      ((Real.sqrt (Fintype.card a : ℝ) : ℂ)⁻¹) * ((Real.sqrt (Fintype.card a : ℝ) : ℂ)⁻¹) =
        ((Fintype.card a : ℂ)⁻¹) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hcard_pos.le, Complex.ofReal_natCast]
  have hslice : ∀ j j' : a,
      (fun i i' => ω.matrix (i, j) (i', j')) =
        ((Fintype.card a : ℂ)⁻¹) • Matrix.single j j' (1 : ℂ) := by
    intro j j'
    ext i i'
    simp only [ω, State.maximallyEntangled_matrix, PureVector.maximallyEntangled_matrix,
      rankOneMatrix_apply, PureVector.maximallyEntangled_amp, Equiv.refl_apply,
      Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hi : i = j
    · subst hi
      by_cases hi' : i' = j'
      · subst hi'
        simp [hcoef]
      · simp [hi', Ne.symm hi']
    · simp [hi, Ne.symm hi]
  have hsingle : ∀ j j' : a, Φ.map (Matrix.single j j' 1) = Ψ.map (Matrix.single j j' 1) := by
    intro j j'
    ext b₁ b₂
    have hent := congrFun (congrFun hmat (b₁, j)) (b₂, j')
    change MatrixMap.kron Φ.map (Channel.idChannel a).map ω.matrix (b₁, j) (b₂, j') =
      MatrixMap.kron Ψ.map (Channel.idChannel a).map ω.matrix (b₁, j) (b₂, j') at hent
    rw [MatrixMap.kron_idChannel_apply_slice, MatrixMap.kron_idChannel_apply_slice,
      hslice j j', map_smul, map_smul, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul] at hent
    have hinv_ne : ((Fintype.card a : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
    exact mul_left_cancel₀ hinv_ne hent
  apply hne
  apply LinearMap.ext
  intro X
  rw [MatrixMap.map_eq_sum_single Φ.map X, MatrixMap.map_eq_sum_single Ψ.map X]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [hsingle j j']

/-! ### Theorem 1: control-as-input form (`Q₀(d) = ∞`, `intro.tex:75-79`) -/

/-- **Theorem 1, control-as-input form (`Q₀(d) = ∞`, `intro.tex:75-79`)**: for every `d ≥ 2`,
finite memory `M`, budget `q`, and control-as-input ordinary circuit `tree`, there exists a qubit
basis `U` such that on `A = B = mixKraus d U` (a uniform mixture of two unitaries,
`mixKraus_mem_unitaryGroup`), the half diamond simulation error `TC.simulationError` is strictly
positive and the circuit channel differs from `fullSwitchChannel`. -/
theorem no_bounded_circuit_full {M : Type} [Fintype M] [DecidableEq M]
    {d q : ℕ} [NeZero d] (hd : 2 ≤ d)
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)) :
    ∃ U : Matrix.unitaryGroup (Fin 2) ℂ,
      0 < TC.simulationError tree (mixKraus d U) (mixKraus d U)
            (mixKraus_complete hd U.2) (mixKraus_complete hd U.2) ∧
      tree.channel
        (ICO.AllChannelDilation.oracleChannel (M := M) (mixKraus d U)
          (mixKraus_complete hd U.2))
        (ICO.AllChannelDilation.oracleChannel (M := M) (mixKraus d U)
          (mixKraus_complete hd U.2)) ≠
        fullSwitchChannel (mixKraus d U) (mixKraus d U)
          (mixKraus_complete hd U.2) (mixKraus_complete hd U.2) := by
  obtain ⟨U, hU⟩ := exact_simulation hd (LC.plusTree tree)
  have hpos_plus : 0 < TC.plusError (LC.plusTree tree) (mixKraus d U) (mixKraus_complete hd U.2) :=
    diamondTraceDistance_pos_of_map_ne (show _ ≠ (plusSwitchChannel _ _ _ _).map from hU)
  have hpos :
      0 < TC.simulationError tree (mixKraus d U) (mixKraus d U)
            (mixKraus_complete hd U.2) (mixKraus_complete hd U.2) :=
    lt_of_lt_of_le hpos_plus
      (LC.plusError_plusTree_le tree (mixKraus d U) (mixKraus_complete hd U.2))
  refine ⟨U, hpos, fun heq => ?_⟩
  have hzero : TC.simulationError tree (mixKraus d U) (mixKraus d U)
      (mixKraus_complete hd U.2) (mixKraus_complete hd U.2) = 0 := by
    unfold TC.simulationError
    rw [heq]
    exact TC.diamond_self _
  linarith

/-- **`Q₀(d) = ∞` (all-channel negation, `intro.tex:75-79`)**: no finite control-as-input ordinary
circuit achieves `sup_{A,B} ½‖QC[A,B] - SW[A,B]‖_◇ ≤ 0`. -/
theorem no_zero_error_full {M : Type} [Fintype M] [DecidableEq M]
    {d q : ℕ} [NeZero d] (hd : 2 ≤ d)
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)) :
    ¬ (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        TC.simulationError tree A B hA hB ≤ 0) := by
  intro hall
  obtain ⟨U, hpos, -⟩ := no_bounded_circuit_full hd tree
  exact not_le_of_gt hpos (hall (mixKraus d U) (mixKraus d U)
    (mixKraus_complete hd U.2) (mixKraus_complete hd U.2))

/-! ### Theorem 3: arbitrary-Kraus ordinary lower bound -/

/-- Channel independence of `acceptProbability` (direct consequence of `OLB.circuitState_congr`). -/
theorem acceptProbability_congr {d q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) Bool q PUnit)
    {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J']
    {KA : I → CMatrix (Fin d)} {KB : J → CMatrix (Fin d)}
    {KA' : I' → CMatrix (Fin d)} {KB' : J' → CMatrix (Fin d)}
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1)
    (hKA' : ∑ i, (KA' i)ᴴ * KA' i = 1) (hKB' : ∑ j, (KB' j)ᴴ * KB' j = 1)
    (hA : MatrixMap.ofKraus KA = MatrixMap.ofKraus KA')
    (hB : MatrixMap.ofKraus KB = MatrixMap.ofKraus KB') :
    acceptProbability tree KA KB hKA hKB = acceptProbability tree KA' KB' hKA' hKB' := by
  unfold acceptProbability
  rw [OLB.circuitState_congr tree hKA hKB hKA' hKB' hA hB]

/-- **Theorem 3, ordinary lower bound for arbitrary Kraus representations**: for any complete Kraus
families `A U` whose channel equals `promiseDephasing p U` (for each basis `U`) and `B` whose
channel equals `promiseDepolarizing p`, an ordinary circuit accepting every `A U` with probability
at least `2/3` and `B` with probability at most `1/3` makes at least `c * √d / p` device calls. -/
theorem ordinary_lower_bound_kraus :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (p : ℝ), p ∈ Set.Icc (0 : ℝ) 1 → 0 < p →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) Bool q PUnit)
        {IA : Matrix.unitaryGroup (Fin d) ℂ → Type}
        [∀ U, Fintype (IA U)] [∀ U, DecidableEq (IA U)]
        (A : ∀ U, IA U → CMatrix (Fin d))
        (hA : ∀ U, ∑ i, (A U i)ᴴ * A U i = 1),
        (∀ U, MatrixMap.ofKraus (A U) = promiseDephasing p (U : CMatrix (Fin d))) →
        ∀ {IB : Type} [Fintype IB] [DecidableEq IB]
        (B : IB → CMatrix (Fin d))
        (hB : ∑ j, (B j)ᴴ * B j = 1),
        MatrixMap.ofKraus B = promiseDepolarizing p →
        (∀ U : Matrix.unitaryGroup (Fin d) ℂ,
          2 / 3 ≤ acceptProbability tree (A U) (A U) (hA U) (hA U)) →
        acceptProbability tree B B hB hB ≤ 1 / 3 →
        c * Real.sqrt d / p ≤ q := by
  obtain ⟨c, hc, hlb⟩ := ordinary_lower_bound
  refine ⟨c, hc, fun d _ hd p hp hp0 q M _ _ tree IA _ _ A hA hAE IB _ _ B hB hBM hyes hno => ?_⟩
  refine hlb d hd p hp hp0 tree (fun U => ?_) ?_
  · rw [← acceptProbability_congr tree (hA U) (hA U) (promiseDephasingKraus_complete hp U)
        (promiseDephasingKraus_complete hp U)
        ((hAE U).trans (ofKraus_promiseDephasingKraus hp _).symm)
        ((hAE U).trans (ofKraus_promiseDephasingKraus hp _).symm)]
    exact hyes U
  · rw [← acceptProbability_congr tree hB hB (promiseDepolarizingKraus_complete hp)
        (promiseDepolarizingKraus_complete hp)
        (hBM.trans (ofKraus_promiseDepolarizingKraus hp).symm)
        (hBM.trans (ofKraus_promiseDepolarizingKraus hp).symm)]
    exact hno

end

end Indefinite.TD
