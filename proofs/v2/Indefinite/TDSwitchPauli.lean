import Indefinite.TCBase
import Indefinite.TCDiamondOps
import Indefinite.LCPauli
import Indefinite.LCBell
import Indefinite.LCSwitchBridge

/-!
# Exact switch simulation for a Pauli channel in a known basis (`TDSwitchPauli`)

Tier D.  Coverage audit coverage review, section "Gaps", module `TDSwitchExamples`, gap ids
**TD-04**, **TD-05** and **TD-06**.  (TD-01 to TD-03, the `A, B, A` circuit and the value
`⟨X⟩ = 1/2` of the coin example, belong to `TDSwitchABA`, written in parallel and not imported.)

## Paper (`readypaper/sections`)

* `discussion.tex:3-8` (TD-05, priority 2): "A Pauli channel in a known basis can have full Kraus
  rank, yet one call to each box gives an exact simulation. A Bell measurement on its Choi state
  samples the Pauli distribution [chen2022pauli]. Given the label, we can apply that Pauli
  coherently before or after the other box. Averaging gives (eq:switch)."
* `discussion.tex:8-9` (TD-06): "In the coin example of the introduction this lets us use the
  same toss in both orders."
* `intro.tex:51` (TD-04): "A different circuit works exactly here (Section sec:discussion)."
  "Here" is the coin example of `intro.tex:46`: "Let `B` apply `X` and `A` choose `I` or `X`
  uniformly."  TD-04 and TD-06 are the same declaration, `coin_exact`.

## How the claims are read

* *A Pauli channel in a known basis.*  A `k`-qubit Pauli channel (`d = 2^k` levels; the Pauli
  channels of the cited `chen2022pauli` are `k`-qubit channels)
  `A(ρ) = ∑_P w_P P_V ρ P_V†` with Kraus operators `√(w_P) P_V` (`pauliChannelKraus k V w`).
  Here `P_V = V P V†` (`pauliInBasis k V P`) is the Pauli `P` of `LCPauli` (moved from the bit
  strings `LC.Bits k` to the levels `Fin (2^k)` by `LC.bitsEquiv k`) written in the basis formed by
  the columns of a unitary `V`; `V = 1` is the computational basis.  The basis `V` is *known*: the
  circuit may depend on `k` and `V`.  The weights `w` (any probability vector on the `4^k` labels)
  are *unknown*: the circuit is chosen before `w` and before `B`.  (With `w` known the circuit
  could sample the label itself and would not need to call `A`; the point of the Bell measurement
  is that it reads the label from the box.  With `V` unknown no finite circuit works already for
  `k = 1`: the device `D_U` of Theorem 1 is a qubit Pauli channel in the unknown basis `U`.)
* *One call to each box.*  `TC.boxCalls false tree ≤ 1` (box `A`, `query false`) and
  `TC.boxCalls true tree ≤ 1` (box `B`, `query true`), for a tree of total budget `2`.
* *An exact simulation.*  `TC.simulationError tree A B hA hB = 0`, that is
  `½‖QC[A,B] - SW[A,B]‖_◇ = 0`, with the control as an input of the circuit (the switch `SW[A,B]`
  of `eq:switch` for every control state, not only `|+⟩`), for every channel `B` on `ℂ^{2^k}`
  (a Kraus family over any finite index type) and every probability vector `w`.  Quantifier order:
  `∀ k V, ∃ circuit, ∀ w B, error = 0` (`pauli_switch_exact`).
* *Which box is the Pauli channel.*  The paper does not name the slot ("a Pauli channel", "the
  other box"), so both slots are stated: `pauli_switch_exact` has the Pauli channel as the first
  box `A` (the slot of the unitary `A` of `intro.tex:37` and of the coin box `A` of
  `intro.tex:46`) and `B` arbitrary; `pauli_switch_exact_second` has it as the second box `B`
  and `A` arbitrary (`∀ k V, ∃ circuit, ∀ A w, error = 0`).
* *Can have full Kraus rank.*  The Kraus rank of a channel is the rank of its Choi matrix
  (`MatrixMap.choi`), at most `d² = 4^k`.  Read as: whenever all `4^k` weights are positive, the
  Choi matrix of the Pauli channel has rank `4^k` (`pauliChannel_choi_rank`); its `4^k` Kraus
  operators are then linearly independent (`pauliChannelKraus_linearIndependent`).  The
  hypothesis is satisfiable (uniform weights `4^{-k}`), which witnesses "can have".
* *A Bell measurement on its Choi state samples the Pauli distribution.*  The Choi state is
  `(id ⊗ A)(Φ)`, `Φ = |Φ⟩⟨Φ|` (`LC.bellProj`, `|Φ⟩ = LC.bellVec`), reference first.  The Bell
  basis in the known basis is `|Φ_P⟩ = (1 ⊗ P_V)|Φ⟩` (`pauliBellVec`): an orthonormal basis
  (`pauliBellVec_orthonormal`, `pauliBellVec_complete`), so a complete projective measurement
  with outcomes the Pauli labels; outcome `P` has probability `w_P` (`pauliChannel_bell_prob`).
* *Given the label, we can apply that Pauli coherently before or after the other box.  Averaging
  gives (eq:switch).*  For the label `P` the circuit applies the switch `SW[P_V, B]` of the known
  unitary `P_V` with `B` (Kraus operators `|0⟩⟨0| ⊗ B_j P_V + |1⟩⟨1| ⊗ P_V B_j`: `P_V` before `B`
  on control `0`, after it on control `1`); the average of these maps with the weights `w_P` is
  `SW[A, B]`, whose Kraus operators are the `S_{P j}` of `eq:switch` (`pauli_switch_average`).
* *The coin example* (`intro.tex:41-51`).  `A` chooses `I` or `X` by a fair private coin toss on
  each call: Kraus operators `I/√2, X/√2` (`coinBoxA`); `B` applies `X` (`coinBoxB`); `X` is
  `LC.pauli1 1 0` (`pauli1_one_zero`).  A circuit that is allowed to know both boxes could output
  `SW[A,B]` without calling them, so "works exactly here" is read for the circuit of the
  Discussion, which is fixed before the boxes are revealed: `coin_exact` gives one tree with one
  call to each box that is exact for every qubit Pauli channel `A` in the computational basis and
  every qubit channel `B` (the statement of `pauli_switch_exact` at `k = 1`, `V = 1`), and in
  particular exact on the coin example.  The coin box is the qubit Pauli channel
  `ρ ↦ ½ρ + ½XρX` (`coinBoxA_eq_pauliChannel`), and the error depends on the boxes only through
  their channels (`simulationError_eq_of_ofKraus_eq`).  "The same toss in both orders": the Kraus
  operators of the circuit are the `S_{P j}` of `eq:switch`, with one label `P` (the toss) shared
  by both orders.  The coin family is defined here because `TDSwitchABA` is written in parallel;
  it is the same object as the coin family there.

## Main declarations

* `pauliInBasis`, `pauliChannelKraus` (with `pauliInBasis_unitary`, `pauliInBasis_complete`,
  `pauliChannelKraus_complete`);
* `pauli_switch_exact` (TD-05: one call to each box, exact, for every weight vector and every
  `B`), and `pauli_switch_exact_second` (the same with the Pauli channel as the second box);
* `pauliChannel_choi_rank`, `pauliChannelKraus_linearIndependent` (TD-05: full Kraus rank);
* `pauliBellVec`, `pauliBellVec_orthonormal`, `pauliBellVec_complete`, `pauliChannel_bell_prob`
  (TD-05: the Bell measurement on the Choi state);
* `pauli_switch_average` (TD-05: averaging the label-conditioned switches gives `eq:switch`);
* `coinBoxA`, `coinBoxB` (with `coinBoxA_complete`, `coinBoxB_complete`, `pauli1_one_zero`),
  `coinWeights` (with `coinWeights_nonneg`, `coinWeights_sum`), `coinBoxA_eq_pauliChannel` (the
  coin box is the qubit Pauli channel `ρ ↦ ½ρ + ½XρX`), `simulationError_eq_of_ofKraus_eq` (the
  error depends on the boxes only through their channels) and `coin_exact` (TD-06 and TD-04).

## Conventions

* `TC.simulationError` and `TC.boxCalls` are the mirrors of `TCBase`; they are definitionally
  equal to `Indefinite.simulationError` and `Indefinite.boxCalls` of `QueryCost`.
  The equalities hold by `rfl`.
* Circuits are `ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)`: input and
  output control ⊗ target (control first), memory `M`, at most `q` calls on every path;
  `query false` calls the first box `A` as `A ⊗ 1_M` on the `Fin d` factor, `query true` the
  second box `B`.  `switchKrausFull A B = |0⟩⟨0| ⊗ B A + |1⟩⟨1| ⊗ A B` (`eq:switch`: `A` first on
  control `0`), and `fullSwitchChannel A B` is `SW[A,B]`.
* `MatrixMap.choi Φ` has the input copy first: its entry `((i, j), (i', j'))` is
  `Φ(|i⟩⟨i'|)_{j j'}`, so `(id ⊗ Φ)(Φ) = d⁻¹ choi Φ`.
* Every statement holds for every `k`, including `k = 0` (the paper's standing `d ≥ 2` is not
  needed).

## Proof route

1. The circuit of `pauli_switch_exact` (`d = 2^k`, memory `M = Fin 2 × Fin d × Fin d`: control,
   target, Bell partner):
   `.node I₀ fun _ => .query false (.node I₁ fun P => .query true (.stop (F P)))`, where
   * `I₀ : Instrument (Fin 2 × Fin d) (Fin d × M) Unit` is the isometry
     `|c, t⟩ ↦ d^{-1/2} ∑_m |m⟩_box |c, t, m⟩`;
   * `I₁ : Instrument (Fin d × M) (Fin d × M) (LC.PIdx k)` has the operators
     `|b, (c, t, m)⟩ ↦ conj((P_V)_{b m}) d^{-1/2} · |t'⟩_box |c, 0, 0⟩` with `t' = P_V t` if
     `c = 0` and `t' = t` if `c = 1` (the projection on `(P_V ⊗ 1)|Φ⟩` of (box, partner), the
     Pauli before `B` on control `0`, and the target moved into the box register); completeness
     is the Bell completeness `∑_P |Φ_P⟩⟨Φ_P| = 1` (`pauliBellVec_complete` with the factors
     exchanged, or `LC.pauli_complete` entrywise) times the unitarity of the controlled Pauli;
   * `F P : Channel (Fin d × M) (Fin 2 × Fin d)`: `P_V` on the box register if the control is
     `1`, output `(control, box)`, the memory slots traced out (Kraus operators indexed by them).
   `TC.boxCalls`: `simp` with `TC.boxCalls_node`, `TC.boxCalls_query`, `TC.boxCalls_stop`
   (`Finset.sup` over the nonempty `LC.PIdx k`).
2. Kraus form (`SimulationEdgesAux.tree_node_map`, `ICO.BudgetQueryTree.Tree.query_map`,
   `Tree.stop_map`, `TC.oracleChannel_map`): the path `(a, P, j, junk)` has the Kraus operator
   `⟨Φ_P|(A_a ⊗ 1)|Φ⟩ · switchKrausFull (P_V) (B j)` on the junk value `0` and `0` otherwise, and
   `⟨Φ_P|(A_a ⊗ 1)|Φ⟩ = √(w_a) Tr(P_V† a_V)/d = √(w_P) [a = P]` (`LC.trace_pauli_mul`; Paulis are
   Hermitian, `pauliInBasis_unitary`).  So the circuit map is
   `MatrixMap.ofKraus fun Pj => switchKrausFull (pauliChannelKraus k V w Pj.1) (B Pj.2)` after
   dropping zero operators and reindexing (`TC.ofKraus_sum_elim_zero`, `TC.ofKraus_equiv`), which
   is `(fullSwitchChannel …).map` (`LC.fullSwitchChannel_map`).
3. Equal maps give equal channels (`TC.channel_ext`); then `TC.diamond_self`.
3'. `pauli_switch_exact_second` from `pauli_switch_exact`: take its tree `T`, exchange the boxes
   (`TC.swapTree`, `TC.swapTree_map`, `TC.boxCalls_swapTree` of the published `TCTreeOps`) and
   conjugate by `X_C` (a first node with the one-outcome instrument `controlX`, and every `stop`
   channel post-composed with `TC.controlXChannel`); then `TC.diamond_relabel` turns the error
   into `TC.simulationError T (pauliChannelKraus k V w) A = 0`.  (Or build the mirrored circuit
   directly: call `B` on half of the Bell pair, apply `P_V` on control `1` before the call to `A`
   and on control `0` after it.)
4. `simulationError_eq_of_ofKraus_eq`: equal Kraus maps give equal oracles as channels
   (`TC.channel_ext`, `TC.oracleChannel_map`, and `ofKraus (A i ⊗ 1) = ofKraus A ⊗ id`, e.g.
   `TC.prod_id_map_ofKraus` or `TC.kron_ofKraus`) and equal switches (`TC.channel_ext`,
   `LC.fullSwitch_reindex`, `Visibility.fullSwitch_congr`); rewrite.
   `coinBoxA_eq_pauliChannel`: the labels with `z ≠ 0` have weight `0`, so zero operators
   (`TC.ofKraus_sum_elim_zero`, `TC.ofKraus_equiv`); `pauliInBasis 1 1 (a, 0)` is `1` for `a = 0`
   and `LC.pauli1 1 0` for `a = 1` (entrywise, `LC.pauli_apply`, `LC.bitsEquiv` on one bit).
   `coin_exact`: the tree of `pauli_switch_exact 1 1` (`Fin (2^1)` is `Fin 2` by `rfl`); its third
   conjunct is that theorem, and the fourth follows from it at `coinWeights` (`coinWeights_nonneg`,
   `coinWeights_sum`) by `coinBoxA_eq_pauliChannel` and `simulationError_eq_of_ofKraus_eq`.
5. `pauliChannel_choi_rank` and `pauliChannelKraus_linearIndependent`: `QIT.MatrixMap.choi_ofKraus`
   writes the Choi matrix as `∑_P vecMulVec v_P (star v_P)` with `v_P (i, j) = √(w_P) (P_V)_{j i}`;
   these vectors are orthogonal with `‖v_P‖² = 2^k w_P` (`LC.trace_pauli_mul`), so the rank is
   the number of positive weights.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite.TD
noncomputable section

/-! ### The Pauli channel in a known basis -/

/-- The Pauli operator `P_V = V P V†` on `ℂ^{2^k}`: the `k`-qubit Pauli `LC.pauli P`
(`i^{|a∧z|} X^a Z^z` for `P = (a, z)`, Hermitian and unitary) on the bit strings `LC.Bits k`,
moved to the levels `Fin (2^k)` by `LC.bitsEquiv k` and written in the known basis formed by the
columns of the unitary `V` (`V = 1`: the computational basis).  Paper: `discussion.tex:3`,
"A Pauli channel in a known basis". -/
def pauliInBasis (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) (P : LC.PIdx k) :
    CMatrix (Fin (2 ^ k)) :=
  (V : CMatrix (Fin (2 ^ k))) * Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli P) *
    (V : CMatrix (Fin (2 ^ k)))ᴴ

/-- The Kraus operators `√(w_P) P_V` of the Pauli channel `ρ ↦ ∑_P w_P P_V ρ P_V†` with weights
`w` in the known basis `V` (`discussion.tex:3`, "A Pauli channel in a known basis").  For a
probability vector `w` it is complete (`pauliChannelKraus_complete`). -/
def pauliChannelKraus (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) (w : LC.PIdx k → ℝ)
    (P : LC.PIdx k) : CMatrix (Fin (2 ^ k)) :=
  ((Real.sqrt (w P) : ℝ) : ℂ) • pauliInBasis k V P

namespace TDSwitchPauliAux

/-- The Pauli `LC.pauli P`, moved to `Fin (2^k)`, is unitary. -/
theorem reindex_pauli_unitary (k : ℕ) (P : LC.PIdx k) :
    (Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli P))ᴴ *
      Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli P) = 1 := by
  rw [Matrix.conjTranspose_reindex, (LC.pauli_isHermitian P).eq]
  simp only [Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv, LC.pauli_mul_self, Matrix.submatrix_one_equiv]

end TDSwitchPauliAux

/-- `P_V` is unitary: `P_V† P_V = 1` (the Paulis of the Pauli channel of `discussion.tex:3` are
unitary, in every basis). -/
theorem pauliInBasis_unitary (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) (P : LC.PIdx k) :
    (pauliInBasis k V P)ᴴ * pauliInBasis k V P = 1 := by
  have hQ := TDSwitchPauliAux.reindex_pauli_unitary k P
  have hV : (V : CMatrix (Fin (2 ^ k)))ᴴ * (V : CMatrix (Fin (2 ^ k))) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.UnitaryGroup.star_mul_self V
  have hV' : (V : CMatrix (Fin (2 ^ k))) * (V : CMatrix (Fin (2 ^ k)))ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp V.2
  simp only [pauliInBasis, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc _ = (V : CMatrix (Fin (2 ^ k))) *
        ((Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli P))ᴴ *
          ((V : CMatrix (Fin (2 ^ k)))ᴴ * (V : CMatrix (Fin (2 ^ k)))) *
          Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli P)) *
        (V : CMatrix (Fin (2 ^ k)))ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hV, Matrix.mul_one, hQ, Matrix.mul_one, hV']

/-- The unitary `P_V` as a one-operator Kraus family (the channel `ρ ↦ P_V ρ P_V†` applied once
the label `P` is known, `discussion.tex:6-7`: "Given the label, we can apply that Pauli"). -/
theorem pauliInBasis_complete (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    (P : LC.PIdx k) : ∑ _ : Unit, (pauliInBasis k V P)ᴴ * pauliInBasis k V P = 1 := by
  rw [Fintype.sum_unique]
  exact pauliInBasis_unitary k V P

/-- The Pauli channel with a probability vector `w` of weights is a channel:
`∑_P (√(w_P) P_V)† (√(w_P) P_V) = ∑_P w_P · 1 = 1` (`discussion.tex:3`, "A Pauli channel"). -/
theorem pauliChannelKraus_complete (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    {w : LC.PIdx k → ℝ} (hw : ∀ P, 0 ≤ w P) (hw1 : ∑ P, w P = 1) :
    ∑ P, (pauliChannelKraus k V w P)ᴴ * pauliChannelKraus k V w P = 1 := by
  have h : ∀ P, (pauliChannelKraus k V w P)ᴴ * pauliChannelKraus k V w P =
      ((w P : ℝ) : ℂ) • (1 : CMatrix (Fin (2 ^ k))) := by
    intro P
    rw [pauliChannelKraus, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      pauliInBasis_unitary, ← starRingEnd_apply, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hw P)]
  rw [Finset.sum_congr rfl fun P _ => h P, ← Finset.sum_smul, ← Complex.ofReal_sum, hw1,
    Complex.ofReal_one, one_smul]

namespace TDSwitchPauliAux

theorem unitary_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix.unitaryGroup n ℂ) : (V : CMatrix n)ᴴ * (V : CMatrix n) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.UnitaryGroup.star_mul_self V

theorem unitary_mul_conjTranspose_self {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix.unitaryGroup n ℂ) : (V : CMatrix n) * (V : CMatrix n)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp V.2

theorem pauliInBasis_conjTranspose (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    (P : LC.PIdx k) : (pauliInBasis k V P)ᴴ = pauliInBasis k V P := by
  simp only [pauliInBasis, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_reindex, (LC.pauli_isHermitian P).eq, Matrix.mul_assoc]

theorem pauliInBasis_mul_self (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    (P : LC.PIdx k) : pauliInBasis k V P * pauliInBasis k V P = 1 := by
  have h := pauliInBasis_unitary k V P
  rwa [pauliInBasis_conjTranspose] at h

theorem trace_pauliInBasis_mul (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    (P Q : LC.PIdx k) :
    (pauliInBasis k V P * pauliInBasis k V Q).trace = if P = Q then (2 ^ k : ℂ) else 0 := by
  have hV := unitary_conjTranspose_mul_self V
  have hmul : pauliInBasis k V P * pauliInBasis k V Q =
      (V : CMatrix (Fin (2 ^ k))) *
        (Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli P) *
          Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli Q)) *
        (V : CMatrix (Fin (2 ^ k)))ᴴ := by
    simp only [pauliInBasis]
    calc (V : CMatrix (Fin (2 ^ k))) *
            Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli P) *
            (V : CMatrix (Fin (2 ^ k)))ᴴ *
            ((V : CMatrix (Fin (2 ^ k))) *
              Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli Q) *
              (V : CMatrix (Fin (2 ^ k)))ᴴ)
        = (V : CMatrix (Fin (2 ^ k))) *
            (Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli P) *
              (((V : CMatrix (Fin (2 ^ k)))ᴴ * (V : CMatrix (Fin (2 ^ k)))) *
                Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli Q))) *
            (V : CMatrix (Fin (2 ^ k)))ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.one_mul]
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have hre : Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli P) *
      Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli Q) =
      Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli P * LC.pauli Q) := by
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  rw [hre]
  have htr : (Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli P * LC.pauli Q)).trace =
      (LC.pauli P * LC.pauli Q).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv (LC.bitsEquiv k).symm _ _ fun _ => rfl
  rw [htr, LC.trace_pauli_mul]

theorem reindex_pauli_complete (k : ℕ) (x y x' y' : Fin (2 ^ k)) :
    ∑ P : LC.PIdx k,
        Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli P) x y *
          Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli P) x' y' =
      if x = y' ∧ y = x' then (2 ^ k : ℂ) else 0 := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [LC.pauli_complete]
  simp only [(LC.bitsEquiv k).symm.injective.eq_iff]

theorem pauliInBasis_complete_mul (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    (x y x' y' : Fin (2 ^ k)) :
    ∑ P : LC.PIdx k, pauliInBasis k V P x y * pauliInBasis k V P x' y' =
      if x = y' ∧ y = x' then (2 ^ k : ℂ) else 0 := by
  have hV' := unitary_mul_conjTranspose_self V
  have hVV : ∀ u v : Fin (2 ^ k),
      ∑ a, (V : CMatrix (Fin (2 ^ k))) u a * star ((V : CMatrix (Fin (2 ^ k))) v a) =
        if u = v then 1 else 0 := by
    intro u v
    have h := congrFun (congrFun hV' u) v
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have hexp : ∀ P : LC.PIdx k,
      pauliInBasis k V P x y * pauliInBasis k V P x' y' =
        ∑ b, ∑ a, ∑ b', ∑ a',
          ((V : CMatrix (Fin (2 ^ k))) x a * star ((V : CMatrix (Fin (2 ^ k))) y b) *
            (V : CMatrix (Fin (2 ^ k))) x' a' * star ((V : CMatrix (Fin (2 ^ k))) y' b')) *
          (Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli P) a b *
            Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli P) a' b') := by
    intro P
    have h1 : ∀ u v : Fin (2 ^ k), pauliInBasis k V P u v =
        ∑ b, ∑ a, (V : CMatrix (Fin (2 ^ k))) u a *
          Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli P) a b *
          star ((V : CMatrix (Fin (2 ^ k))) v b) := by
      intro u v
      simp only [pauliInBasis, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [h1 x y, h1 x' y', Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => by ring
  have hswap : ∀ F : LC.PIdx k → Fin (2 ^ k) → Fin (2 ^ k) → Fin (2 ^ k) → Fin (2 ^ k) → ℂ,
      ∑ P, ∑ b, ∑ a, ∑ b', ∑ a', F P b a b' a' =
        ∑ b, ∑ a, ∑ b', ∑ a', ∑ P, F P b a b' a' := by
    intro F
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_comm
  calc ∑ P : LC.PIdx k, pauliInBasis k V P x y * pauliInBasis k V P x' y'
      = ∑ b, ∑ a, ∑ b', ∑ a', ∑ P : LC.PIdx k,
          ((V : CMatrix (Fin (2 ^ k))) x a * star ((V : CMatrix (Fin (2 ^ k))) y b) *
            (V : CMatrix (Fin (2 ^ k))) x' a' * star ((V : CMatrix (Fin (2 ^ k))) y' b')) *
          (Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli P) a b *
            Matrix.reindex (LC.bitsEquiv k) (LC.bitsEquiv k) (LC.pauli P) a' b') := by
        simp_rw [hexp]
        exact hswap _
    _ = ∑ b, ∑ a, ∑ b', ∑ a',
          ((V : CMatrix (Fin (2 ^ k))) x a * star ((V : CMatrix (Fin (2 ^ k))) y b) *
            (V : CMatrix (Fin (2 ^ k))) x' a' * star ((V : CMatrix (Fin (2 ^ k))) y' b')) *
          (if a = b' ∧ b = a' then (2 ^ k : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a' _ => ?_
        rw [← Finset.mul_sum, reindex_pauli_complete]
    _ = ∑ b, ∑ a,
          ((V : CMatrix (Fin (2 ^ k))) x a * star ((V : CMatrix (Fin (2 ^ k))) y b) *
            (V : CMatrix (Fin (2 ^ k))) x' b * star ((V : CMatrix (Fin (2 ^ k))) y' a)) *
          (2 ^ k : ℂ) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro a' _ ha'; simp [ha'.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b' _ hb'
          exact Finset.sum_eq_zero fun a' _ => by simp [hb'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = (∑ b, (V : CMatrix (Fin (2 ^ k))) x' b * star ((V : CMatrix (Fin (2 ^ k))) y b)) *
          (∑ a, (V : CMatrix (Fin (2 ^ k))) x a * star ((V : CMatrix (Fin (2 ^ k))) y' a)) *
          (2 ^ k : ℂ) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = if x = y' ∧ y = x' then (2 ^ k : ℂ) else 0 := by
        rw [hVV x' y, hVV x y']
        by_cases h1 : x = y' <;> by_cases h2 : y = x' <;> simp [h1, h2, eq_comm]

theorem pauliInBasis_complete_star (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    (x y x' y' : Fin (2 ^ k)) :
    ∑ P : LC.PIdx k, pauliInBasis k V P x y * star (pauliInBasis k V P x' y') =
      if x = x' ∧ y = y' then (2 ^ k : ℂ) else 0 := by
  have hstar : ∀ P : LC.PIdx k, star (pauliInBasis k V P x' y') = pauliInBasis k V P y' x' := by
    intro P
    have h := congrFun (congrFun (pauliInBasis_conjTranspose k V P) y') x'
    simpa only [Matrix.conjTranspose_apply] using h
  simp_rw [hstar]
  exact pauliInBasis_complete_mul k V x y y' x'

theorem two_pow_ne_zero (k : ℕ) : (2 ^ k : ℂ) ≠ 0 :=
  pow_ne_zero k two_ne_zero

theorem sq_inv_sqrt_two_pow (k : ℕ) :
    (Real.sqrt (2 ^ k) : ℂ)⁻¹ * (Real.sqrt (2 ^ k) : ℂ)⁻¹ = (2 ^ k : ℂ)⁻¹ := by
  rw [LC.LCBellAAux.ofReal_inv_sqrt_mul_self (pow_nonneg zero_le_two k), Complex.ofReal_pow,
    Complex.ofReal_ofNat]

theorem star_inv_sqrt_two_pow (k : ℕ) :
    star ((Real.sqrt (2 ^ k) : ℂ)⁻¹) = (Real.sqrt (2 ^ k) : ℂ)⁻¹ := by
  rw [star_inv₀, ← starRingEnd_apply, Complex.conj_ofReal]

/-- Explicit coordinate form of `pauliBellVec k V P`: `(2^k)^{-1/2} (P_V)_{j i}` on `(i, j)`. -/
def bellVecInBasis (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) (P : LC.PIdx k) :
    Fin (2 ^ k) × Fin (2 ^ k) → ℂ :=
  fun x => (Real.sqrt (2 ^ k) : ℂ)⁻¹ * pauliInBasis k V P x.2 x.1

theorem bellVecInBasis_orthonormal (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    (P Q : LC.PIdx k) :
    star (bellVecInBasis k V P) ⬝ᵥ bellVecInBasis k V Q = if P = Q then 1 else 0 := by
  rw [dotProduct, Fintype.sum_prod_type]
  have hterm : ∀ i j : Fin (2 ^ k),
      star (bellVecInBasis k V P) (i, j) * bellVecInBasis k V Q (i, j) =
        (2 ^ k : ℂ)⁻¹ * ((pauliInBasis k V P)ᴴ i j * pauliInBasis k V Q j i) := by
    intro i j
    simp only [Pi.star_apply, bellVecInBasis, Matrix.conjTranspose_apply, star_mul,
      star_inv_sqrt_two_pow]
    rw [← sq_inv_sqrt_two_pow k]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have htr : ∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k),
      (pauliInBasis k V P)ᴴ i j * pauliInBasis k V Q j i =
      ((pauliInBasis k V P)ᴴ * pauliInBasis k V Q).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [htr, pauliInBasis_conjTranspose, trace_pauliInBasis_mul]
  by_cases h : P = Q
  · rw [if_pos h, if_pos h, inv_mul_cancel₀ (two_pow_ne_zero k)]
  · rw [if_neg h, if_neg h, mul_zero]

theorem bellVecInBasis_complete (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) :
    ∑ P : LC.PIdx k,
        Matrix.vecMulVec (bellVecInBasis k V P) (star (bellVecInBasis k V P)) = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  rw [Matrix.sum_apply, Matrix.one_apply]
  have hterm : ∀ P : LC.PIdx k,
      Matrix.vecMulVec (bellVecInBasis k V P) (star (bellVecInBasis k V P)) (i, j) (i', j') =
        (2 ^ k : ℂ)⁻¹ * (pauliInBasis k V P j i * star (pauliInBasis k V P j' i')) := by
    intro P
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, bellVecInBasis, star_mul,
      star_inv_sqrt_two_pow]
    rw [← sq_inv_sqrt_two_pow k]
    ring
  simp_rw [hterm, ← Finset.mul_sum, pauliInBasis_complete_star]
  by_cases h : (i, j) = (i', j')
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, inv_mul_cancel₀ (two_pow_ne_zero k)]
  · have h' : ¬ (j = j' ∧ i = i') := fun h' => h (Prod.ext h'.2 h'.1)
    rw [if_neg h', if_neg h, mul_zero]

theorem vecMulVec_mul_vecMulVec {α : Type*} [Fintype α] (v w : α → ℂ) :
    Matrix.vecMulVec v (star v) * Matrix.vecMulVec w (star w) =
      (star v ⬝ᵥ w) • Matrix.vecMulVec v (star w) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => by ring

theorem mul_vecMulVec_mul_conjTranspose {α : Type*} [Fintype α] (M : CMatrix α) (v : α → ℂ) :
    M * Matrix.vecMulVec v (star v) * Mᴴ = Matrix.vecMulVec (M *ᵥ v) (star (M *ᵥ v)) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, Pi.star_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul]
  calc ∑ b, (∑ a, M x a * (v a * star (v b))) * star (M y b)
      = ∑ b, ∑ a, M x a * (v a * star (v b)) * star (M y b) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_mul _ _ _
    _ = ∑ a, ∑ b, M x a * (v a * star (v b)) * star (M y b) := Finset.sum_comm
    _ = ∑ a, (M x a * v a) * ∑ b, star (v b) * star (M y b) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
    _ = (∑ a, M x a * v a) * ∑ b, star (v b) * star (M y b) := (Finset.sum_mul _ _ _).symm

theorem star_dotProduct_vecMulVec_mulVec {α : Type*} [Fintype α] (u v : α → ℂ) :
    star u ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ u) = (star u ⬝ᵥ v) * (star v ⬝ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

/-- Memory register `(control, target, Bell partner)` for the 1-call-each Pauli switch circuit. -/
abbrev PauliMem (k : ℕ) : Type := Fin 2 × Fin (2 ^ k) × Fin (2 ^ k)

/-- Default reset value `0 : Fin (2 ^ k)`. -/
def z0 (k : ℕ) : Fin (2 ^ k) := ⟨0, Nat.two_pow_pos k⟩

/-- Step 0 isometry: `|c, t⟩ ↦ (2^k)^{-1/2} ∑_m |m⟩_box |c, t, m⟩`. -/
def prepOp (k : ℕ) : Matrix (Fin (2 ^ k) × PauliMem k) (Fin 2 × Fin (2 ^ k)) ℂ :=
  Matrix.of fun y x =>
    if y.1 = y.2.2.2 ∧ y.2.1 = x.1 ∧ y.2.2.1 = x.2 then (Real.sqrt (2 ^ k) : ℂ)⁻¹ else 0

theorem prepOp_complete (k : ℕ) : ∑ _ : Unit, (prepOp k)ᴴ * prepOp k = 1 := by
  rw [Fintype.sum_unique]
  ext ⟨c1, t1⟩ ⟨c2, t2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Matrix.conjTranspose_apply, prepOp, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h : c1 = c2 ∧ t1 = t2
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩]
    have hterm : ∀ b : Fin (2 ^ k),
        ∑ c : Fin 2, ∑ t : Fin (2 ^ k), ∑ m : Fin (2 ^ k),
          star (if b = m ∧ c = c1 ∧ t = t1 then (Real.sqrt (2 ^ k) : ℂ)⁻¹ else 0) *
            (if b = m ∧ c = c1 ∧ t = t1 then (Real.sqrt (2 ^ k) : ℂ)⁻¹ else 0) =
          (2 ^ k : ℂ)⁻¹ := by
      intro b
      rw [Finset.sum_eq_single c1]
      · rw [Finset.sum_eq_single t1]
        · rw [Finset.sum_eq_single b]
          · rw [if_pos ⟨rfl, rfl, rfl⟩, star_inv_sqrt_two_pow, sq_inv_sqrt_two_pow]
          · intro m _ hm; simp [hm.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro t _ ht
          exact Finset.sum_eq_zero fun m _ => by simp [ht]
        · intro ht; exact absurd (Finset.mem_univ _) ht
      · intro c _ hc
        exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun m _ => by simp [hc]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (two_pow_ne_zero k)
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
      Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun m _ => ?_
    by_cases h1 : b = m ∧ c = c1 ∧ t = t1
    · have h2 : ¬ (b = m ∧ c = c2 ∧ t = t2) :=
        fun h2 => h ⟨h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2⟩
      rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, star_zero, zero_mul]

def prepInstr (k : ℕ) :
    ICO.InstrumentCompression.Instrument (Fin 2 × Fin (2 ^ k)) (Fin (2 ^ k) × PauliMem k) Unit where
  op _ := prepOp k
  complete := prepOp_complete k

/-- Pauli applied before the second box query when `c = c0`, else `1`. -/
def ctrlPre (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) (c0 : Fin 2) (P : LC.PIdx k)
    (c : Fin 2) : CMatrix (Fin (2 ^ k)) :=
  if c = c0 then pauliInBasis k V P else 1

theorem ctrlPre_unitary (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) (c0 : Fin 2)
    (P : LC.PIdx k) (c : Fin 2) :
    (ctrlPre k V c0 P c)ᴴ * ctrlPre k V c0 P c = 1 := by
  unfold ctrlPre
  split_ifs
  · exact pauliInBasis_unitary k V P
  · simp

/-- Pauli applied after the second box query when `c ≠ c0`, else `1`. -/
def ctrlPost (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) (c0 : Fin 2) (P : LC.PIdx k)
    (c : Fin 2) : CMatrix (Fin (2 ^ k)) :=
  if c = c0 then 1 else pauliInBasis k V P

theorem ctrlPost_unitary (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) (c0 : Fin 2)
    (P : LC.PIdx k) (c : Fin 2) :
    (ctrlPost k V c0 P c)ᴴ * ctrlPost k V c0 P c = 1 := by
  unfold ctrlPost
  split_ifs
  · simp
  · exact pauliInBasis_unitary k V P

/-- Step 2 instrument operator: Bell projection onto `(P_V ⊗ 1)|Φ⟩`, controlled `P_V` before
the second box, target moved to the box slot, and `(t, m)` reset to `(0, 0)`. -/
def bellOp (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) (c0 : Fin 2) (P : LC.PIdx k) :
    CMatrix (Fin (2 ^ k) × PauliMem k) :=
  Matrix.of fun y x =>
    if y.2.1 = x.2.1 ∧ y.2.2.1 = z0 k ∧ y.2.2.2 = z0 k then
      (Real.sqrt (2 ^ k) : ℂ)⁻¹ * star (pauliInBasis k V P x.1 x.2.2.2) *
        ctrlPre k V c0 P x.2.1 y.1 x.2.2.1
    else 0

theorem bellOp_complete (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) (c0 : Fin 2) :
    ∑ P : LC.PIdx k, (bellOp k V c0 P)ᴴ * bellOp k V c0 P = 1 := by
  ext ⟨b1, c1, t1, m1⟩ ⟨b2, c2, t2, m2⟩
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases hc : c1 = c2
  · subst hc
    have hP : ∀ P : LC.PIdx k,
        ((bellOp k V c0 P)ᴴ * bellOp k V c0 P) (b1, c1, t1, m1) (b2, c1, t2, m2) =
          (2 ^ k : ℂ)⁻¹ * (pauliInBasis k V P b1 m1 * star (pauliInBasis k V P b2 m2)) *
            (if t1 = t2 then 1 else 0) := by
      intro P
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, Matrix.conjTranspose_apply, bellOp, Matrix.of_apply]
      have hinner : ∀ by_ : Fin (2 ^ k),
          ∑ cy : Fin 2, ∑ ty : Fin (2 ^ k), ∑ my : Fin (2 ^ k),
            star (if cy = c1 ∧ ty = z0 k ∧ my = z0 k then
              (Real.sqrt (2 ^ k) : ℂ)⁻¹ * star (pauliInBasis k V P b1 m1) *
                ctrlPre k V c0 P c1 by_ t1 else 0) *
            (if cy = c1 ∧ ty = z0 k ∧ my = z0 k then
              (Real.sqrt (2 ^ k) : ℂ)⁻¹ * star (pauliInBasis k V P b2 m2) *
                ctrlPre k V c0 P c1 by_ t2 else 0) =
          ((2 ^ k : ℂ)⁻¹ * (pauliInBasis k V P b1 m1 * star (pauliInBasis k V P b2 m2))) *
            (star (ctrlPre k V c0 P c1 by_ t1) * ctrlPre k V c0 P c1 by_ t2) := by
        intro by_
        rw [Finset.sum_eq_single c1]
        · rw [Finset.sum_eq_single (z0 k)]
          · rw [Finset.sum_eq_single (z0 k)]
            · simp only [and_self, if_true, star_mul, star_star, star_inv_sqrt_two_pow]
              rw [← sq_inv_sqrt_two_pow k]
              ring
            · intro my _ hmy; simp [hmy]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro ty _ hty
            exact Finset.sum_eq_zero fun my _ => by simp [hty]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro cy _ hcy
          exact Finset.sum_eq_zero fun ty _ => Finset.sum_eq_zero fun my _ => by simp [hcy]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner, ← Finset.mul_sum]
      congr 1
      have hu := congrFun (congrFun (ctrlPre_unitary k V c0 P c1) t1) t2
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
    simp_rw [hP, ← Finset.sum_mul, ← Finset.mul_sum, pauliInBasis_complete_star]
    by_cases hbm : b1 = b2 ∧ m1 = m2
    · obtain ⟨rfl, rfl⟩ := hbm
      rw [if_pos ⟨rfl, rfl⟩, inv_mul_cancel₀ (two_pow_ne_zero k), one_mul]
      by_cases ht : t1 = t2 <;> simp [ht]
    · rw [if_neg hbm, mul_zero, zero_mul, if_neg]
      intro heq
      exact hbm ⟨(Prod.mk.inj heq).1, (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2⟩
  · rw [if_neg (fun heq => hc (Prod.mk.inj (Prod.mk.inj heq).2).1)]
    refine Finset.sum_eq_zero fun P _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Matrix.conjTranspose_apply, bellOp, Matrix.of_apply]
    refine Finset.sum_eq_zero fun by_ _ => Finset.sum_eq_zero fun cy _ =>
      Finset.sum_eq_zero fun ty _ => Finset.sum_eq_zero fun my _ => ?_
    by_cases h1 : cy = c1 ∧ ty = z0 k ∧ my = z0 k
    · have h2 : ¬ (cy = c2 ∧ ty = z0 k ∧ my = z0 k) := fun h2 => hc (h1.1.symm.trans h2.1)
      rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, star_zero, zero_mul]

def bellInstr (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) (c0 : Fin 2) :
    ICO.InstrumentCompression.Instrument (Fin (2 ^ k) × PauliMem k)
      (Fin (2 ^ k) × PauliMem k) (LC.PIdx k) where
  op := bellOp k V c0
  complete := bellOp_complete k V c0

/-- Final channel Kraus operators: apply controlled `P_V` after the second box, output `(c, b)`,
and trace out the reset memory slots `(t, m)`. -/
def postOp (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) (c0 : Fin 2) (P : LC.PIdx k)
    (junk : Fin (2 ^ k) × Fin (2 ^ k)) :
    Matrix (Fin 2 × Fin (2 ^ k)) (Fin (2 ^ k) × PauliMem k) ℂ :=
  Matrix.of fun y x =>
    if y.1 = x.2.1 ∧ x.2.2 = junk then ctrlPost k V c0 P x.2.1 y.2 x.1 else 0

theorem postOp_complete (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) (c0 : Fin 2)
    (P : LC.PIdx k) :
    ∑ junk : Fin (2 ^ k) × Fin (2 ^ k), (postOp k V c0 P junk)ᴴ * postOp k V c0 P junk = 1 := by
  ext ⟨b1, c1, t1, m1⟩ ⟨b2, c2, t2, m2⟩
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases htm : (t1, m1) = (t2, m2)
  · rcases Prod.mk.inj htm with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single (t1, m1)]
    · rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.conjTranspose_apply, postOp, Matrix.of_apply, and_true]
      by_cases hc : c1 = c2
      · subst hc
        rw [Finset.sum_eq_single c1]
        · simp only [if_true]
          have hu := congrFun (congrFun (ctrlPost_unitary k V c0 P c1) b1) b2
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hu
          rw [hu]
          by_cases hb : b1 = b2 <;> simp [hb]
        · intro cy _ hcy
          exact Finset.sum_eq_zero fun by_ _ => by simp [hcy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg (fun heq => hc (Prod.mk.inj (Prod.mk.inj heq).2).1)]
        refine Finset.sum_eq_zero fun cy _ => Finset.sum_eq_zero fun by_ _ => ?_
        by_cases h1 : cy = c1
        · have h2 : cy ≠ c2 := fun h2 => hc (h1.symm.trans h2)
          rw [if_pos h1, if_neg h2, mul_zero]
        · rw [if_neg h1, star_zero, zero_mul]
    · intro junk _ hjunk
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun cy _ => Finset.sum_eq_zero fun by_ _ => ?_
      simp [postOp, hjunk.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg (fun heq => htm (Prod.mk.inj (Prod.mk.inj heq).2).2)]
    refine Finset.sum_eq_zero fun junk _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun cy _ => Finset.sum_eq_zero fun by_ _ => ?_
    simp only [Matrix.conjTranspose_apply, postOp, Matrix.of_apply]
    by_cases h1 : cy = c1 ∧ (t1, m1) = junk
    · have h2 : ¬ (cy = c2 ∧ (t2, m2) = junk) := fun h2 => htm (h1.2.trans h2.2.symm)
      rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, star_zero, zero_mul]

def postChannel (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) (c0 : Fin 2) (P : LC.PIdx k) :
    Channel (Fin (2 ^ k) × PauliMem k) (Fin 2 × Fin (2 ^ k)) :=
  ICO.EmbeddingChannels.krausChannel (postOp k V c0 P) (postOp_complete k V c0 P)

/-- The 1-call-each Pauli switch tree: `firstBox = false` calls `A` on the Bell pair first
(`pauli_switch_exact`), `firstBox = true` calls `B` on the Bell pair first
(`pauli_switch_exact_second`). -/
def pauliTree (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) (firstBox : Bool) :
    ICO.BudgetQueryTree.Tree (Fin (2 ^ k) × PauliMem k) (Fin 2 × Fin (2 ^ k)) 2
      (Fin 2 × Fin (2 ^ k)) :=
  .node (prepInstr k) fun _ =>
    .query firstBox (.node (bellInstr k V (if firstBox then 1 else 0)) fun P =>
      .query (!firstBox) (.stop (postChannel k V (if firstBox then 1 else 0) P)))

theorem boxCalls_pauliTree (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) (firstBox b : Bool) :
    TC.boxCalls b (pauliTree k V firstBox) ≤ 1 := by
  simp only [pauliTree, TC.boxCalls_node, TC.boxCalls_query, TC.boxCalls_stop, add_zero]
  refine Finset.sup_le fun _ _ => ?_
  have hsup : (Finset.univ.sup fun _ : LC.PIdx k => if (!firstBox) = b then 1 else 0) ≤
      if (!firstBox) = b then 1 else 0 := Finset.sup_le fun _ _ => le_rfl
  cases firstBox <;> cases b <;> simp at hsup ⊢

theorem oracle_mul_prepOp (k : ℕ) (K : CMatrix (Fin (2 ^ k))) (b : Fin (2 ^ k)) (c : Fin 2)
    (t m : Fin (2 ^ k)) (c' : Fin 2) (t' : Fin (2 ^ k)) :
    ((K ⊗ₖ (1 : CMatrix (PauliMem k))) * prepOp k) (b, (c, t, m)) (c', t') =
      if c = c' ∧ t = t' then (Real.sqrt (2 ^ k) : ℂ)⁻¹ * K b m else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, prepOp,
    Matrix.of_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single t]
      · rw [Finset.sum_eq_single m]
        · by_cases h : c = c' ∧ t = t'
          · rw [if_pos ⟨rfl, rfl, rfl⟩, if_pos ⟨rfl, h.1, h.2⟩, if_pos h, mul_one, mul_comm]
          · rw [if_pos ⟨rfl, rfl, rfl⟩, if_neg (fun h' => h h'.2), if_neg h, mul_zero]
        · intro m' _ hm'; simp [hm'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro t'' _ ht''
        exact Finset.sum_eq_zero fun m' _ => by simp [ht''.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c'' _ hc''
      exact Finset.sum_eq_zero fun t'' _ => Finset.sum_eq_zero fun m' _ => by simp [hc''.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b' _ hb'
    exact Finset.sum_eq_zero fun c'' _ => Finset.sum_eq_zero fun t'' _ =>
      Finset.sum_eq_zero fun m' _ => by
        by_cases h1 : c = c'' ∧ t = t'' ∧ m = m'
        · rcases h1 with ⟨rfl, rfl, rfl⟩; simp [hb']
        · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem bellOp_mul_oracle_mul_prepOp (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    (c0 : Fin 2) (P : LC.PIdx k) (K : CMatrix (Fin (2 ^ k)))
    (by_ : Fin (2 ^ k)) (cy : Fin 2) (ty my : Fin (2 ^ k)) (c' : Fin 2) (t' : Fin (2 ^ k)) :
    (bellOp k V c0 P * ((K ⊗ₖ (1 : CMatrix (PauliMem k))) * prepOp k))
        (by_, (cy, ty, my)) (c', t') =
      if cy = c' ∧ ty = z0 k ∧ my = z0 k then
        (2 ^ k : ℂ)⁻¹ * ((pauliInBasis k V P)ᴴ * K).trace * ctrlPre k V c0 P c' by_ t'
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, oracle_mul_prepOp, bellOp, Matrix.of_apply]
  by_cases hy : cy = c' ∧ ty = z0 k ∧ my = z0 k
  · obtain ⟨rfl, rfl, rfl⟩ := hy
    rw [if_pos ⟨rfl, rfl, rfl⟩]
    have hstep :
        (∑ b : Fin (2 ^ k), ∑ c : Fin 2, ∑ t : Fin (2 ^ k), ∑ m : Fin (2 ^ k),
          (if cy = c ∧ z0 k = z0 k ∧ z0 k = z0 k then
            (Real.sqrt (2 ^ k) : ℂ)⁻¹ * star (pauliInBasis k V P b m) *
              ctrlPre k V c0 P c by_ t else 0) *
          (if c = cy ∧ t = t' then (Real.sqrt (2 ^ k) : ℂ)⁻¹ * K b m else 0)) =
        ∑ b : Fin (2 ^ k), ∑ m : Fin (2 ^ k),
          (2 ^ k : ℂ)⁻¹ * (star (pauliInBasis k V P b m) * K b m) *
            ctrlPre k V c0 P cy by_ t' := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single cy]
      · rw [Finset.sum_eq_single t']
        · refine Finset.sum_congr rfl fun m _ => ?_
          simp only [and_self, if_true]
          rw [← sq_inv_sqrt_two_pow k]
          ring
        · intro t _ ht
          exact Finset.sum_eq_zero fun m _ => by simp [ht]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc
        exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun m _ => by simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hstep]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    congr 2
    rw [Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · rw [if_neg hy]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
      Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun m _ => ?_
    by_cases h1 : cy = c ∧ ty = z0 k ∧ my = z0 k
    · have h2 : ¬ (c = c' ∧ t = t') := fun h2 => hy ⟨h1.1.trans h2.1, h1.2⟩
      rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

theorem inv_two_pow_mul_trace_pauliChannelKraus (k : ℕ)
    (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) (w : LC.PIdx k → ℝ) (P a : LC.PIdx k) :
    (2 ^ k : ℂ)⁻¹ * ((pauliInBasis k V P)ᴴ * pauliChannelKraus k V w a).trace =
      if a = P then ((Real.sqrt (w P) : ℝ) : ℂ) else 0 := by
  rw [pauliInBasis_conjTranspose, pauliChannelKraus, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, trace_pauliInBasis_mul]
  by_cases h : a = P
  · subst h
    rw [if_pos rfl, if_pos rfl, mul_left_comm, inv_mul_cancel₀ (two_pow_ne_zero k), mul_one]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero, mul_zero]

theorem postOp_mul_oracle_apply (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    (c0 : Fin 2) (P : LC.PIdx k) (junk : Fin (2 ^ k) × Fin (2 ^ k)) (L : CMatrix (Fin (2 ^ k)))
    (y : Fin 2 × Fin (2 ^ k)) (b : Fin (2 ^ k)) (c : Fin 2) (t m : Fin (2 ^ k)) :
    (postOp k V c0 P junk * (L ⊗ₖ (1 : CMatrix (PauliMem k)))) y (b, (c, t, m)) =
      if y.1 = c ∧ (t, m) = junk then (ctrlPost k V c0 P c * L) y.2 b else 0 := by
  rcases junk with ⟨jt, jm⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, postOp,
    Matrix.of_apply, Prod.mk.injEq]
  have hstep :
      (∑ by_ : Fin (2 ^ k), ∑ cy : Fin 2, ∑ ty : Fin (2 ^ k), ∑ my : Fin (2 ^ k),
        (if y.1 = cy ∧ ty = jt ∧ my = jm then ctrlPost k V c0 P cy y.2 by_ else 0) *
        (L by_ b * if cy = c ∧ ty = t ∧ my = m then 1 else 0)) =
      ∑ by_ : Fin (2 ^ k),
        if y.1 = c ∧ t = jt ∧ m = jm then ctrlPost k V c0 P c y.2 by_ * L by_ b else 0 := by
    refine Finset.sum_congr rfl fun by_ _ => ?_
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single t]
      · rw [Finset.sum_eq_single m]
        · by_cases h : y.1 = c ∧ t = jt ∧ m = jm
          · rw [if_pos h, if_pos ⟨rfl, rfl, rfl⟩, if_pos h, mul_one]
          · rw [if_neg h, if_neg h, zero_mul]
        · intro my _ hmy; simp [hmy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro ty _ hty
        exact Finset.sum_eq_zero fun my _ => by simp [hty]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro cy _ hcy
      exact Finset.sum_eq_zero fun ty _ => Finset.sum_eq_zero fun my _ => by simp [hcy]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hstep]
  by_cases h : y.1 = c ∧ t = jt ∧ m = jm
  · simp only [if_pos h, Matrix.mul_apply]
  · simp only [if_neg h, Finset.sum_const_zero]

theorem full_kraus_product (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    (c0 : Fin 2) (P a : LC.PIdx k) (w : LC.PIdx k → ℝ) (L : CMatrix (Fin (2 ^ k)))
    (junk : Fin (2 ^ k) × Fin (2 ^ k)) :
    postOp k V c0 P junk * (L ⊗ₖ (1 : CMatrix (PauliMem k))) *
        bellOp k V c0 P * (pauliChannelKraus k V w a ⊗ₖ (1 : CMatrix (PauliMem k))) * prepOp k =
      if junk = (z0 k, z0 k) ∧ a = P then
        Matrix.of fun (y x : Fin 2 × Fin (2 ^ k)) =>
          if y.1 = x.1 then
            ((Real.sqrt (w P) : ℝ) : ℂ) *
              (ctrlPost k V c0 P x.1 * L * ctrlPre k V c0 P x.1) y.2 x.2
          else 0
      else 0 := by
  have hassoc :
      postOp k V c0 P junk * (L ⊗ₖ (1 : CMatrix (PauliMem k))) *
          bellOp k V c0 P * (pauliChannelKraus k V w a ⊗ₖ (1 : CMatrix (PauliMem k))) * prepOp k =
        (postOp k V c0 P junk * (L ⊗ₖ (1 : CMatrix (PauliMem k)))) *
          (bellOp k V c0 P *
            ((pauliChannelKraus k V w a ⊗ₖ (1 : CMatrix (PauliMem k))) * prepOp k)) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc]
  by_cases hja : junk = (z0 k, z0 k) ∧ a = P
  · rw [if_pos hja]
    obtain ⟨rfl, rfl⟩ := hja
    ext ⟨co, bo⟩ ⟨ci, ti⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, postOp_mul_oracle_apply, bellOp_mul_oracle_mul_prepOp,
      inv_two_pow_mul_trace_pauliChannelKraus, Matrix.of_apply, if_true]
    by_cases hcc : co = ci
    · subst hcc
      rw [if_pos rfl]
      have hstep :
          (∑ b : Fin (2 ^ k), ∑ c : Fin 2, ∑ t : Fin (2 ^ k), ∑ m : Fin (2 ^ k),
            (if co = c ∧ (t, m) = (z0 k, z0 k) then (ctrlPost k V c0 a c * L) bo b else 0) *
            (if c = co ∧ t = z0 k ∧ m = z0 k then
              ((Real.sqrt (w a) : ℝ) : ℂ) * ctrlPre k V c0 a co b ti else 0)) =
          ∑ b : Fin (2 ^ k),
            ((Real.sqrt (w a) : ℝ) : ℂ) *
              ((ctrlPost k V c0 a co * L) bo b * ctrlPre k V c0 a co b ti) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single co]
        · rw [Finset.sum_eq_single (z0 k)]
          · rw [Finset.sum_eq_single (z0 k)]
            · simp only [and_self, if_true]
              ring
            · intro m _ hm; simp [hm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro t _ ht
            exact Finset.sum_eq_zero fun m _ => by simp [ht]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro c _ hc
          exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun m _ => by simp [hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hstep, ← Finset.mul_sum, ← Matrix.mul_apply]
    · rw [if_neg hcc]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
        Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun m _ => ?_
      by_cases h1 : co = c ∧ (t, m) = (z0 k, z0 k)
      · have h2 : ¬ (c = ci ∧ t = z0 k ∧ m = z0 k) := fun h2 => hcc (h1.1.trans h2.1)
        rw [if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  · rw [if_neg hja]
    ext ⟨co, bo⟩ ⟨ci, ti⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.zero_apply]
    simp only [Fintype.sum_prod_type, postOp_mul_oracle_apply, bellOp_mul_oracle_mul_prepOp,
      inv_two_pow_mul_trace_pauliChannelKraus]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
      Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun m _ => ?_
    by_cases h1 : co = c ∧ (t, m) = junk
    · by_cases h2 : c = ci ∧ t = z0 k ∧ m = z0 k
      · have hj : junk = (z0 k, z0 k) := h1.2.symm.trans (Prod.ext h2.2.1 h2.2.2)
        have ha : a ≠ P := fun ha => hja ⟨hj, ha⟩
        rw [if_pos h1, if_pos h2, if_neg ha, zero_mul, mul_zero]
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

theorem full_kraus_product_zero (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    (P a : LC.PIdx k) (w : LC.PIdx k → ℝ) (L : CMatrix (Fin (2 ^ k)))
    (junk : Fin (2 ^ k) × Fin (2 ^ k)) :
    postOp k V 0 P junk * (L ⊗ₖ (1 : CMatrix (PauliMem k))) *
        bellOp k V 0 P * (pauliChannelKraus k V w a ⊗ₖ (1 : CMatrix (PauliMem k))) * prepOp k =
      if junk = (z0 k, z0 k) ∧ a = P then
        switchKrausFull (pauliChannelKraus k V w P) L
      else 0 := by
  rw [full_kraus_product]
  split_ifs with h
  · ext ⟨co, bo⟩ ⟨ci, ti⟩
    simp only [Matrix.of_apply, switchKrausFull, ctrlPost, ctrlPre, pauliChannelKraus]
    fin_cases co <;> fin_cases ci <;> simp
  · rfl

theorem full_kraus_product_one (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    (P a : LC.PIdx k) (w : LC.PIdx k → ℝ) (L : CMatrix (Fin (2 ^ k)))
    (junk : Fin (2 ^ k) × Fin (2 ^ k)) :
    postOp k V 1 P junk * (L ⊗ₖ (1 : CMatrix (PauliMem k))) *
        bellOp k V 1 P * (pauliChannelKraus k V w a ⊗ₖ (1 : CMatrix (PauliMem k))) * prepOp k =
      if junk = (z0 k, z0 k) ∧ a = P then
        switchKrausFull L (pauliChannelKraus k V w P)
      else 0 := by
  rw [full_kraus_product]
  split_ifs with h
  · ext ⟨co, bo⟩ ⟨ci, ti⟩
    simp only [Matrix.of_apply, switchKrausFull, ctrlPost, ctrlPre, pauliChannelKraus]
    fin_cases co <;> fin_cases ci <;> simp
  · rfl

theorem ofKraus_five_apply {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (K₃ : ι₃ → Matrix c b ℂ) (K₂ : ι₂ → Matrix b b ℂ) (M : Matrix b b ℂ)
    (K₁ : ι₁ → Matrix b b ℂ) (P : Matrix b a ℂ) (X : CMatrix a) :
    MatrixMap.ofKraus K₃ (MatrixMap.ofKraus K₂
      (M * MatrixMap.ofKraus K₁ (P * X * Pᴴ) * Mᴴ)) =
      ∑ i₃, ∑ i₂, ∑ i₁,
        (K₃ i₃ * K₂ i₂ * M * K₁ i₁ * P) * X * (K₃ i₃ * K₂ i₂ * M * K₁ i₁ * P)ᴴ := by
  simp only [TC.ofKraus_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

theorem pauliTree_false_channel (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    (w : LC.PIdx k → ℝ) (hw : ∀ P, 0 ≤ w P) (hw1 : ∑ P, w P = 1)
    {J : Type} [Fintype J] [DecidableEq J] (B : J → CMatrix (Fin (2 ^ k)))
    (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (pauliTree k V false).channel
        (ICO.AllChannelDilation.oracleChannel (M := PauliMem k) (pauliChannelKraus k V w)
          (pauliChannelKraus_complete k V hw hw1))
        (ICO.AllChannelDilation.oracleChannel (M := PauliMem k) B hB) =
      fullSwitchChannel (pauliChannelKraus k V w) B (pauliChannelKraus_complete k V hw hw1) hB := by
  apply TC.channel_ext
  apply LinearMap.ext
  intro X
  rw [pauliTree, SimulationEdgesAux.tree_node_map, Fintype.sum_unique]
  simp only [ICO.BudgetQueryTree.Tree.query_map, ICO.BudgetQueryTree.Tree.stop_map,
    LinearMap.comp_apply, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
    SimulationEdgesAux.tree_node_map]
  simp only [prepInstr, bellInstr, postChannel, TC.krausChannel_map, TC.oracleChannel_map]
  conv_rhs => rw [LC.fullSwitchChannel_map, TC.ofKraus_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [ofKraus_five_apply]
  simp_rw [full_kraus_product_zero]
  rw [Finset.sum_eq_single (z0 k, z0 k)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single P]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro junk _ hjunk
    exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => by simp [hjunk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pauliTree_true_channel (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    {I : Type} [Fintype I] [DecidableEq I] (A : I → CMatrix (Fin (2 ^ k)))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (w : LC.PIdx k → ℝ) (hw : ∀ P, 0 ≤ w P)
    (hw1 : ∑ P, w P = 1) :
    (pauliTree k V true).channel
        (ICO.AllChannelDilation.oracleChannel (M := PauliMem k) A hA)
        (ICO.AllChannelDilation.oracleChannel (M := PauliMem k) (pauliChannelKraus k V w)
          (pauliChannelKraus_complete k V hw hw1)) =
      fullSwitchChannel A (pauliChannelKraus k V w) hA (pauliChannelKraus_complete k V hw hw1) := by
  apply TC.channel_ext
  apply LinearMap.ext
  intro X
  rw [pauliTree, SimulationEdgesAux.tree_node_map, Fintype.sum_unique]
  simp only [ICO.BudgetQueryTree.Tree.query_map, ICO.BudgetQueryTree.Tree.stop_map,
    LinearMap.comp_apply, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    SimulationEdgesAux.tree_node_map]
  simp only [prepInstr, bellInstr, postChannel, TC.krausChannel_map, TC.oracleChannel_map]
  conv_rhs => rw [LC.fullSwitchChannel_map, TC.ofKraus_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [ofKraus_five_apply]
  simp_rw [full_kraus_product_one]
  rw [Finset.sum_eq_single (z0 k, z0 k)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single P]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro junk _ hjunk
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => by simp [hjunk]
  · intro h; exact absurd (Finset.mem_univ _) h

end TDSwitchPauliAux

/-! ### TD-05: one call to each box simulates the switch exactly -/

/-- **A Pauli channel in a known basis is switched exactly with one call to each box** (TD-05).

Paper: `discussion.tex:3-5`, "A Pauli channel in a known basis can have full Kraus rank, yet one
call to each box gives an exact simulation."  (The full Kraus rank is `pauliChannel_choi_rank`.)

For every number of qubits `k` and every known basis `V` there is one ordinary circuit (memory
`M`, total budget `2`, at most one call to the box `A` and at most one call to the box `B`) whose
error `½‖QC[A,B] - SW[A,B]‖_◇` (`TC.simulationError`, the mirror of `Indefinite.simulationError`)
is `0` for every Pauli channel `A` in the basis `V`, whatever its weights `w` (in particular with
all `4^k` weights positive, full Kraus rank), and every channel `B` on `ℂ^{2^k}`.  The circuit is
chosen before `w` and `B`: it learns the label of `A` from its single call (Bell measurement on
the Choi state, `pauliChannel_bell_prob`) and applies that Pauli before or after `B`
(`pauli_switch_average`).  `TC.boxCalls` is the mirror of `Indefinite.boxCalls`.  Here the Pauli
channel is the first box `A` (as the unitary `A` of `intro.tex:37` and the coin box `A` of
`intro.tex:46`); the paper does not name the slot, and `pauli_switch_exact_second` is the second
slot.

The basis must be known, so `∀ V, ∃ tree` cannot be exchanged: on a qubit the device `D_U` of
Theorem 1 (`Indefinite.mixKraus 2 U`, Kraus operators `U X U†/√2` and `-i U Y U†/√2`) is the
Pauli channel with weights `½` on `X` and `Y` in the basis `U`, and for an unknown `U` no finite
circuit is exact (`Indefinite.exact_simulation`; `discussion.tex:9-10`, "With unknown unitaries
even two choices can defeat every finite circuit"). -/
theorem pauli_switch_exact (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) :
    ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M)
      (tree : ICO.BudgetQueryTree.Tree (Fin (2 ^ k) × M) (Fin 2 × Fin (2 ^ k)) 2
        (Fin 2 × Fin (2 ^ k))),
      TC.boxCalls false tree ≤ 1 ∧ TC.boxCalls true tree ≤ 1 ∧
      ∀ (w : LC.PIdx k → ℝ) (hw : ∀ P, 0 ≤ w P) (hw1 : ∑ P, w P = 1)
        {J : Type} [Fintype J] [DecidableEq J] (B : J → CMatrix (Fin (2 ^ k)))
        (hB : ∑ j, (B j)ᴴ * B j = 1),
        TC.simulationError tree (pauliChannelKraus k V w) B
          (pauliChannelKraus_complete k V hw hw1) hB = 0 := by
  refine ⟨TDSwitchPauliAux.PauliMem k, inferInstance, inferInstance,
    TDSwitchPauliAux.pauliTree k V false,
    TDSwitchPauliAux.boxCalls_pauliTree k V false false,
    TDSwitchPauliAux.boxCalls_pauliTree k V false true, ?_⟩
  intro w hw hw1 J _ _ B hB
  unfold TC.simulationError
  rw [TDSwitchPauliAux.pauliTree_false_channel k V w hw hw1 B hB]
  exact TC.diamond_self _

/-- **The same with the Pauli channel as the second box** (TD-05).

Paper: `discussion.tex:3-7`, "A Pauli channel in a known basis can have full Kraus rank, yet one
call to each box gives an exact simulation. ... Given the label, we can apply that Pauli
coherently before or after the other box."  The paper does not say which of the two boxes is the
Pauli channel; `pauli_switch_exact` has it in the first slot, this theorem in the second.

For every number of qubits `k` and every known basis `V` there is one ordinary circuit (memory
`M`, total budget `2`, at most one call to each box) whose error `½‖QC[A,B] - SW[A,B]‖_◇`
(`TC.simulationError`, the mirror of `Indefinite.simulationError`) is `0` for every channel `A`
on `ℂ^{2^k}` and every Pauli channel `B` in the basis `V`, whatever its weights `w`.  The circuit
is chosen before `A` and `w`.  The Kraus operators of `SW[A, B]` are
`|0⟩⟨0| ⊗ B_P A_i + |1⟩⟨1| ⊗ A_i B_P` with `B_P = √(w_P) P_V`: the label `P` read from the
single call to `B` is applied after `A` on control `0` and before `A` on control `1`.
`TC.boxCalls` is the mirror of `Indefinite.boxCalls`. -/
theorem pauli_switch_exact_second (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) :
    ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M)
      (tree : ICO.BudgetQueryTree.Tree (Fin (2 ^ k) × M) (Fin 2 × Fin (2 ^ k)) 2
        (Fin 2 × Fin (2 ^ k))),
      TC.boxCalls false tree ≤ 1 ∧ TC.boxCalls true tree ≤ 1 ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (A : I → CMatrix (Fin (2 ^ k)))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (w : LC.PIdx k → ℝ) (hw : ∀ P, 0 ≤ w P)
        (hw1 : ∑ P, w P = 1),
        TC.simulationError tree A (pauliChannelKraus k V w) hA
          (pauliChannelKraus_complete k V hw hw1) = 0 := by
  refine ⟨TDSwitchPauliAux.PauliMem k, inferInstance, inferInstance,
    TDSwitchPauliAux.pauliTree k V true,
    TDSwitchPauliAux.boxCalls_pauliTree k V true false,
    TDSwitchPauliAux.boxCalls_pauliTree k V true true, ?_⟩
  intro I _ _ A hA w hw hw1
  unfold TC.simulationError
  rw [TDSwitchPauliAux.pauliTree_true_channel k V A hA w hw hw1]
  exact TC.diamond_self _

/-! ### TD-05: full Kraus rank -/

/-- **The Kraus operators of a Pauli channel with positive weights are linearly independent**
(TD-05).

Paper: `discussion.tex:3-4`, "A Pauli channel in a known basis can have full Kraus rank".  The
`4^k = d²` operators `√(w_P) P_V` are Hilbert–Schmidt orthogonal (`Tr(P_V† Q_V) = 2^k [P = Q]`),
hence independent when no weight vanishes. -/
theorem pauliChannelKraus_linearIndependent (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    {w : LC.PIdx k → ℝ} (hw : ∀ P, 0 < w P) :
    LinearIndependent ℂ (pauliChannelKraus k V w) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc Q
  have h0 : ((pauliInBasis k V Q)ᴴ * ∑ P, c P • pauliChannelKraus k V w P).trace = 0 := by
    rw [hc, Matrix.mul_zero, Matrix.trace_zero]
  rw [Matrix.mul_sum, Matrix.trace_sum] at h0
  have hterm : ∀ P : LC.PIdx k,
      ((pauliInBasis k V Q)ᴴ * (c P • pauliChannelKraus k V w P)).trace =
        if Q = P then c Q * ((Real.sqrt (w Q) : ℝ) : ℂ) * (2 ^ k : ℂ) else 0 := by
    intro P
    rw [pauliChannelKraus, smul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      TDSwitchPauliAux.pauliInBasis_conjTranspose, TDSwitchPauliAux.trace_pauliInBasis_mul]
    by_cases h : Q = P
    · subst h; simp
    · simp [h]
  simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h0
  have hsqrt : ((Real.sqrt (w Q) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hw Q)).ne'
  have h2k : (2 ^ k : ℂ) ≠ 0 := TDSwitchPauliAux.two_pow_ne_zero k
  rcases mul_eq_zero.mp h0 with h1 | h2
  · rcases mul_eq_zero.mp h1 with hcQ | hs
    · exact hcQ
    · exact absurd hs hsqrt
  · exact absurd h2 h2k

/-- **A Pauli channel can have full Kraus rank** (TD-05).

Paper: `discussion.tex:3-4`, "A Pauli channel in a known basis can have full Kraus rank".  The
Kraus rank is the rank of the Choi matrix `MatrixMap.choi`, a `d² × d²` matrix with `d² = 4^k`.
When all `4^k` weights are positive (for instance the uniform weights `4^{-k}`), the rank is
`4^k`: full.  By `pauli_switch_exact` such a channel is still switched exactly with one call to
each box ("yet one call to each box gives an exact simulation"). -/
theorem pauliChannel_choi_rank (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    {w : LC.PIdx k → ℝ} (hw : ∀ P, 0 < w P) :
    (MatrixMap.choi (MatrixMap.ofKraus (pauliChannelKraus k V w))).rank = 4 ^ k := by
  let J := MatrixMap.choi (MatrixMap.ofKraus (pauliChannelKraus k V w))
  let u := TDSwitchPauliAux.bellVecInBasis k V
  let K : CMatrix (Fin (2 ^ k) × Fin (2 ^ k)) :=
    ∑ P : LC.PIdx k, ((2 ^ k : ℂ) * (w P : ℂ))⁻¹ • Matrix.vecMulVec (u P) (star (u P))
  have hJ : J = ∑ P : LC.PIdx k, ((2 ^ k : ℂ) * (w P : ℂ)) • Matrix.vecMulVec (u P) (star (u P)) := by
    show MatrixMap.choi (MatrixMap.ofKraus (pauliChannelKraus k V w)) = _
    rw [MatrixMap.choi_ofKraus]
    refine Finset.sum_congr rfl fun P _ => ?_
    ext x y
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, Pi.star_apply,
      pauliChannelKraus, u, TDSwitchPauliAux.bellVecInBasis, star_mul,
      TDSwitchPauliAux.star_inv_sqrt_two_pow]
    have hws : star (((Real.sqrt (w P) : ℝ) : ℂ)) = ((Real.sqrt (w P) : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    have hsqw : ((Real.sqrt (w P) : ℝ) : ℂ) * ((Real.sqrt (w P) : ℝ) : ℂ) = (w P : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw P).le]
    rw [hws]
    calc ((Real.sqrt (w P) : ℝ) : ℂ) * pauliInBasis k V P x.2 x.1 *
          (star (pauliInBasis k V P y.2 y.1) * ((Real.sqrt (w P) : ℝ) : ℂ))
        = (((Real.sqrt (w P) : ℝ) : ℂ) * ((Real.sqrt (w P) : ℝ) : ℂ)) *
          (pauliInBasis k V P x.2 x.1 * star (pauliInBasis k V P y.2 y.1)) := by ring
      _ = (w P : ℂ) * (pauliInBasis k V P x.2 x.1 * star (pauliInBasis k V P y.2 y.1)) := by
          rw [hsqw]
      _ = ((2 ^ k : ℂ) * (2 ^ k : ℂ)⁻¹) * (w P : ℂ) *
          (pauliInBasis k V P x.2 x.1 * star (pauliInBasis k V P y.2 y.1)) := by
          rw [mul_inv_cancel₀ (TDSwitchPauliAux.two_pow_ne_zero k), one_mul]
      _ = (2 ^ k : ℂ) * (w P : ℂ) *
          ((Real.sqrt (2 ^ k) : ℂ)⁻¹ * pauliInBasis k V P x.2 x.1 *
            (star (pauliInBasis k V P y.2 y.1) * (Real.sqrt (2 ^ k) : ℂ)⁻¹)) := by
          rw [← TDSwitchPauliAux.sq_inv_sqrt_two_pow k]
          ring
  have hJK : J * K = 1 := by
    rw [hJ, Matrix.sum_mul]
    calc ∑ P : LC.PIdx k,
          (((2 ^ k : ℂ) * (w P : ℂ)) • Matrix.vecMulVec (u P) (star (u P))) * K
        = ∑ P : LC.PIdx k, ∑ Q : LC.PIdx k,
            (((2 ^ k : ℂ) * (w P : ℂ)) * ((2 ^ k : ℂ) * (w Q : ℂ))⁻¹ *
              (if P = Q then (1 : ℂ) else 0)) •
              Matrix.vecMulVec (u P) (star (u Q)) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun Q _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, TDSwitchPauliAux.vecMulVec_mul_vecMulVec,
            TDSwitchPauliAux.bellVecInBasis_orthonormal, smul_smul]
      _ = ∑ P : LC.PIdx k, Matrix.vecMulVec (u P) (star (u P)) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [Finset.sum_eq_single P]
          · have hne : (2 ^ k : ℂ) * (w P : ℂ) ≠ 0 :=
              mul_ne_zero (TDSwitchPauliAux.two_pow_ne_zero k)
                (Complex.ofReal_ne_zero.mpr (hw P).ne')
            rw [if_pos rfl, mul_one, mul_inv_cancel₀ hne, one_smul]
          · intro Q _ hQ
            rw [if_neg hQ.symm, mul_zero, zero_smul]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = 1 := TDSwitchPauliAux.bellVecInBasis_complete k V
  have hrange : LinearMap.range J.mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro v _
    refine ⟨K *ᵥ v, ?_⟩
    show J *ᵥ (K *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hJK, Matrix.one_mulVec]
  change Module.finrank ℂ (LinearMap.range J.mulVecLin) = 4 ^ k
  rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, ← mul_pow]
  norm_num

/-! ### TD-05: the Bell measurement on the Choi state -/

/-- The Bell vector of the label `P` in the known basis `V`:
`|Φ_P⟩ = (1 ⊗ P_V)|Φ⟩ = 2^{-k/2} ∑_x |x⟩ ⊗ P_V|x⟩` on reference ⊗ output, where
`|Φ⟩ = 2^{-k/2} ∑_x |x x⟩` is `LC.bellVec`.  These `4^k` vectors are the Bell basis of
`discussion.tex:5`, "A Bell measurement on its Choi state". -/
def pauliBellVec (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) (P : LC.PIdx k) :
    Fin (2 ^ k) × Fin (2 ^ k) → ℂ :=
  ((1 : CMatrix (Fin (2 ^ k))) ⊗ₖ pauliInBasis k V P) *ᵥ LC.bellVec (Fin (2 ^ k))

namespace TDSwitchPauliAux

theorem pauliBellVec_eq_bellVecInBasis (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    (P : LC.PIdx k) : pauliBellVec k V P = bellVecInBasis k V P := by
  funext ⟨i, j⟩
  simp only [pauliBellVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, LC.bellVec_apply, bellVecInBasis,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ => by simp [hx.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

end TDSwitchPauliAux

/-- **The Bell vectors are orthonormal** (TD-05): `⟨Φ_P|Φ_Q⟩ = [P = Q]`.

Paper: `discussion.tex:5`, "A Bell measurement on its Choi state": the `4^k` vectors
`|Φ_P⟩` are an orthonormal basis of the `4^k`-dimensional space (with `pauliBellVec_complete`),
so measuring in it is a projective measurement with outcomes the Pauli labels. -/
theorem pauliBellVec_orthonormal (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    (P Q : LC.PIdx k) :
    star (pauliBellVec k V P) ⬝ᵥ pauliBellVec k V Q = if P = Q then 1 else 0 := by
  rw [TDSwitchPauliAux.pauliBellVec_eq_bellVecInBasis,
    TDSwitchPauliAux.pauliBellVec_eq_bellVecInBasis]
  exact TDSwitchPauliAux.bellVecInBasis_orthonormal k V P Q

/-- **The Bell projectors sum to the identity** (TD-05): `∑_P |Φ_P⟩⟨Φ_P| = 1`.

Paper: `discussion.tex:5`, "A Bell measurement on its Choi state": the measurement is complete,
so its outcome probabilities sum to one. -/
theorem pauliBellVec_complete (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) :
    ∑ P, Matrix.vecMulVec (pauliBellVec k V P) (star (pauliBellVec k V P)) = 1 := by
  simp_rw [TDSwitchPauliAux.pauliBellVec_eq_bellVecInBasis]
  exact TDSwitchPauliAux.bellVecInBasis_complete k V

/-- **A Bell measurement on the Choi state samples the Pauli distribution** (TD-05).

Paper: `discussion.tex:5-6`, "A Bell measurement on its Choi state samples the Pauli
distribution [chen2022pauli]."  The Choi state of the Pauli channel `A` is `(id ⊗ A)(Φ)`, the
output of `A` on half of the Bell pair `Φ = |Φ⟩⟨Φ|` (`LC.bellProj`; reference first); measuring
it in the Bell basis `|Φ_P⟩` (`pauliBellVec`) gives the label `P` with probability
`⟨Φ_P|(id ⊗ A)(Φ)|Φ_P⟩ = w_P`. -/
theorem pauliChannel_bell_prob (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    {w : LC.PIdx k → ℝ} (hw : ∀ P, 0 ≤ w P) (P : LC.PIdx k) :
    star (pauliBellVec k V P) ⬝ᵥ
        (MatrixMap.kron (LinearMap.id : MatrixMap (Fin (2 ^ k)) (Fin (2 ^ k)))
            (MatrixMap.ofKraus (pauliChannelKraus k V w)) (LC.bellProj (Fin (2 ^ k))) *ᵥ
          pauliBellVec k V P) =
      ((w P : ℝ) : ℂ) := by
  have hid : (LinearMap.id : MatrixMap (Fin (2 ^ k)) (Fin (2 ^ k))) =
      MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix (Fin (2 ^ k)))) := by
    apply LinearMap.ext
    intro X
    simp [TC.ofKraus_apply]
  have hchoi :
      MatrixMap.kron (LinearMap.id : MatrixMap (Fin (2 ^ k)) (Fin (2 ^ k)))
          (MatrixMap.ofKraus (pauliChannelKraus k V w)) (LC.bellProj (Fin (2 ^ k))) =
        ∑ Q : LC.PIdx k, ((w Q : ℝ) : ℂ) •
          Matrix.vecMulVec (pauliBellVec k V Q) (star (pauliBellVec k V Q)) := by
    rw [hid, TC.kron_ofKraus, TC.ofKraus_apply, Fintype.sum_prod_type, Fintype.sum_unique]
    refine Finset.sum_congr rfl fun Q _ => ?_
    dsimp only
    rw [pauliChannelKraus, Matrix.kronecker_smul, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← starRingEnd_apply, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (hw Q), ← LC.vecMulVec_bellVec,
      TDSwitchPauliAux.mul_vecMulVec_mul_conjTranspose]
    rfl
  rw [hchoi, Matrix.sum_mulVec, dotProduct_sum]
  have hterm : ∀ Q : LC.PIdx k,
      star (pauliBellVec k V P) ⬝ᵥ
          ((((w Q : ℝ) : ℂ) •
              Matrix.vecMulVec (pauliBellVec k V Q) (star (pauliBellVec k V Q))) *ᵥ
            pauliBellVec k V P) =
        if P = Q then ((w P : ℝ) : ℂ) else 0 := by
    intro Q
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      TDSwitchPauliAux.star_dotProduct_vecMulVec_mulVec, pauliBellVec_orthonormal,
      pauliBellVec_orthonormal]
    by_cases h : P = Q
    · subst h; simp
    · simp [h]
  simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-! ### TD-05: the label-conditioned switches average to `eq:switch` -/

/-- **Applying the sampled Pauli before or after `B` and averaging gives the switch** (TD-05).

Paper: `discussion.tex:6-8`, "Given the label, we can apply that Pauli coherently before or after
the other box. Averaging gives (eq:switch)."  Given the label `P`, the switch `SW[P_V, B]` of the
known unitary `P_V` with `B` has the Kraus operators `|0⟩⟨0| ⊗ B_j P_V + |1⟩⟨1| ⊗ P_V B_j`
(`P_V` before `B` on control `0`, after it on control `1`); it uses one call to `B` and none to
`A`.  The average `∑_P w_P SW[P_V, B]` is `SW[A, B]` for the Pauli channel `A` with weights `w`,
the switch with the Kraus operators `S_{P j} = |0⟩⟨0| ⊗ B_j A_P + |1⟩⟨1| ⊗ A_P B_j` of
`eq:switch`, `A_P = √(w_P) P_V`. -/
theorem pauli_switch_average (k : ℕ) (V : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    {w : LC.PIdx k → ℝ} (hw : ∀ P, 0 ≤ w P) (hw1 : ∑ P, w P = 1)
    {J : Type} [Fintype J] [DecidableEq J] (B : J → CMatrix (Fin (2 ^ k)))
    (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ∑ P, ((w P : ℝ) : ℂ) •
        (fullSwitchChannel (fun _ : Unit => pauliInBasis k V P) B
          (pauliInBasis_complete k V P) hB).map =
      (fullSwitchChannel (pauliChannelKraus k V w) B (pauliChannelKraus_complete k V hw hw1)
        hB).map := by
  apply LinearMap.ext
  intro X
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LC.fullSwitchChannel_map, TC.ofKraus_apply,
    Finset.smul_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  have hsmul : switchKrausFull (pauliChannelKraus k V w P) (B j) =
      ((Real.sqrt (w P) : ℝ) : ℂ) • switchKrausFull (pauliInBasis k V P) (B j) := by
    ext ⟨co, bo⟩ ⟨ci, ti⟩
    simp only [switchKrausFull, pauliChannelKraus, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases co <;> fin_cases ci <;> simp
  rw [hsmul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← starRingEnd_apply, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hw P)]

/-! ### TD-06 and TD-04: the coin example -/

/-- The qubit Pauli `X` of the coin example is `LC.pauli1 1 0`: `X = |0⟩⟨1| + |1⟩⟨0|`
(`intro.tex:46`, "Let `B` apply `X`"). -/
theorem pauli1_one_zero : LC.pauli1 1 0 = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp +decide [LC.pauli1]

namespace TDSwitchPauliAux

/-- `X† = X` for `X = LC.pauli1 1 0`. -/
theorem pauliX_conjTranspose : (LC.pauli1 1 0)ᴴ = LC.pauli1 1 0 := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp +decide [LC.pauli1, Matrix.conjTranspose_apply]

/-- `X X = 1` for `X = LC.pauli1 1 0`. -/
theorem pauliX_mul_self : LC.pauli1 1 0 * LC.pauli1 1 0 = 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp +decide [LC.pauli1, Matrix.mul_apply]

end TDSwitchPauliAux

/-- The box `A` of the coin example (`intro.tex:41-46`): "let `A` choose between two unitaries by
a private coin toss on each call", here "`A` choose `I` or `X` uniformly".  Kraus operators
`I/√2` and `X/√2`, with `X = LC.pauli1 1 0`. -/
def coinBoxA : Fin 2 → CMatrix (Fin 2) :=
  ![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 : CMatrix (Fin 2)),
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • LC.pauli1 1 0]

/-- The box `B` of the coin example (`intro.tex:46`, "Let `B` apply `X`"): the single Kraus
operator `X = LC.pauli1 1 0`. -/
def coinBoxB : Unit → CMatrix (Fin 2) :=
  fun _ => LC.pauli1 1 0

/-- The coin box `A` is a channel: `(I/√2)†(I/√2) + (X/√2)†(X/√2) = 1` (`intro.tex:46`). -/
theorem coinBoxA_complete : ∑ i, (coinBoxA i)ᴴ * coinBoxA i = 1 := by
  rw [Fin.sum_univ_two]
  simp only [coinBoxA, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, TDSwitchPauliAux.pauliX_conjTranspose,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
    TDSwitchPauliAux.pauliX_mul_self, SimulationEdgesAux.star_sqrt2_inv,
    SimulationEdgesAux.sqrt2_inv_sq, ← add_smul]
  norm_num

/-- The box `B = X` is a channel: `X†X = 1` (`intro.tex:46`). -/
theorem coinBoxB_complete : ∑ j, (coinBoxB j)ᴴ * coinBoxB j = 1 := by
  rw [Fintype.sum_unique]
  simp only [coinBoxB, TDSwitchPauliAux.pauliX_conjTranspose, TDSwitchPauliAux.pauliX_mul_self]

/-- The coin box as a qubit Pauli channel: weight `½` on the labels `(a, z)` with `z = 0`, that
is on `I = (0, 0)` and `X = (1, 0)`, and `0` on `Z = (0, 1)` and `Y = (1, 1)`. -/
def coinWeights : LC.PIdx 1 → ℝ :=
  fun P => if P.2 = 0 then 1 / 2 else 0

/-- The coin weights are nonnegative. -/
theorem coinWeights_nonneg : ∀ P, 0 ≤ coinWeights P := by
  intro P
  unfold coinWeights
  split_ifs <;> norm_num

/-- The coin weights sum to one (a fair coin over `I` and `X`). -/
theorem coinWeights_sum : ∑ P, coinWeights P = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [coinWeights, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  norm_num

namespace TDSwitchPauliAux

def bitsOneEquiv : Fin 2 ≃ LC.Bits 1 where
  toFun b _ := b
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := by
    funext i
    fin_cases i
    rfl

theorem pauliInBasis_one_zero :
    pauliInBasis 1 1 (0, 0) = 1 := by
  have h0 : ((0 : LC.Bits 1), (0 : LC.Bits 1)) = (0 : LC.PIdx 1) := rfl
  rw [pauliInBasis, h0, LC.pauli_zero]
  change (1 : CMatrix (Fin 2)) * Matrix.reindex (LC.bitsEquiv 1) (LC.bitsEquiv 1) 1 *
    (1 : CMatrix (Fin 2))ᴴ = 1
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.reindex_apply,
    Matrix.submatrix_one_equiv]

theorem pauliInBasis_one_X :
    pauliInBasis 1 1 (fun _ => 1, 0) = LC.pauli1 1 0 := by
  rw [pauliInBasis]
  change (1 : CMatrix (Fin 2)) *
      Matrix.reindex (LC.bitsEquiv 1) (LC.bitsEquiv 1) (LC.pauli (fun _ => 1, 0)) *
      (1 : CMatrix (Fin 2))ᴴ = LC.pauli1 1 0
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, LC.pauli_def, Fin.prod_univ_one,
    Pi.zero_apply]
  have hp : ∀ u v : Fin 2, LC.pauli1 1 0 u v = if u ≠ v then 1 else 0 := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp +decide [LC.pauli1]
  rw [hp, hp]
  have hiff : (LC.bitsEquiv 1).symm i 0 ≠ (LC.bitsEquiv 1).symm j 0 ↔ i ≠ j := by
    constructor
    · intro h heq
      subst heq
      exact h rfl
    · intro h heq
      apply h
      apply (LC.bitsEquiv 1).symm.injective
      funext q
      fin_cases q
      exact heq
  by_cases h : i ≠ j
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

theorem sqrt_half_eq : Real.sqrt (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
  rw [one_div, Real.sqrt_inv]

end TDSwitchPauliAux

/-- **The coin box is a Pauli channel** (the bridge from TD-06 to TD-05).

Paper: `discussion.tex:8-9`, "In the coin example of the introduction this lets us use the same
toss in both orders": the circuit of the Discussion applies because the box `A` of
`intro.tex:46`, "`A` choose `I` or `X` uniformly", is the qubit Pauli channel
`ρ ↦ ½ ρ + ½ X ρ X` in the computational basis (`V = 1`), with the weights `coinWeights`.  As
maps: `MatrixMap.ofKraus coinBoxA = MatrixMap.ofKraus (pauliChannelKraus 1 1 coinWeights)` (the
two Kraus families differ by two zero operators and a relabelling; `Fin (2^1)` is `Fin 2`). -/
theorem coinBoxA_eq_pauliChannel :
    MatrixMap.ofKraus coinBoxA = MatrixMap.ofKraus (pauliChannelKraus 1 1 coinWeights) := by
  apply LinearMap.ext
  intro X
  rw [TC.ofKraus_apply, TC.ofKraus_apply, Fin.sum_univ_two, Fintype.sum_prod_type]
  rw [← TDSwitchPauliAux.bitsOneEquiv.sum_comp]
  simp_rw [← TDSwitchPauliAux.bitsOneEquiv.sum_comp]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h10 : ((fun _ : Fin 1 => (1 : Fin 2)) : LC.Bits 1) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  have h00 : ((fun _ : Fin 1 => (0 : Fin 2)) : LC.Bits 1) = 0 := rfl
  simp only [TDSwitchPauliAux.bitsOneEquiv, Equiv.coe_fn_mk, pauliChannelKraus, coinWeights,
    h00, h10, ↓reduceIte, Real.sqrt_zero, Complex.ofReal_zero, zero_smul, Matrix.zero_mul,
    add_zero, TDSwitchPauliAux.sqrt_half_eq, TDSwitchPauliAux.pauliInBasis_one_zero,
    TDSwitchPauliAux.pauliInBasis_one_X, coinBoxA, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **The error depends on the boxes only through their channels.**

Model fact behind `coin_exact` (and behind reading `pauli_switch_exact` for any Kraus family of
the Pauli channel): a box is a channel, and both `QC[A,B]` (the oracles `A ⊗ id_M`, `B ⊗ id_M`)
and `SW[A,B]` depend only on the channels `ofKraus A`, `ofKraus B`; for the switch this is
`intro.tex:60-62`, "A change of Kraus operators mixes the `S_ij` unitarily after zero padding,
leaving the switch unchanged."  So `TC.simulationError` (the mirror of
`Indefinite.simulationError`) takes the same value on two Kraus families of the same channels. -/
theorem simulationError_eq_of_ofKraus_eq {d q : ℕ} [NeZero d] {M : Type} [Fintype M]
    [DecidableEq M]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d))
    {I I' J J' : Type} [Fintype I] [Fintype I'] [Fintype J] [Fintype J'] [DecidableEq I]
    [DecidableEq I'] [DecidableEq J] [DecidableEq J']
    (A : I → CMatrix (Fin d)) (A' : I' → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (B' : J' → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) (hA' : ∑ i, (A' i)ᴴ * A' i = 1)
    (hB : ∑ j, (B j)ᴴ * B j = 1) (hB' : ∑ j, (B' j)ᴴ * B' j = 1)
    (hAA' : MatrixMap.ofKraus A = MatrixMap.ofKraus A')
    (hBB' : MatrixMap.ofKraus B = MatrixMap.ofKraus B') :
    TC.simulationError tree A B hA hB = TC.simulationError tree A' B' hA' hB' := by
  have horacle : ∀ {K K' : Type} [Fintype K] [Fintype K'] [DecidableEq K] [DecidableEq K']
      (C : K → CMatrix (Fin d)) (C' : K' → CMatrix (Fin d))
      (hC : ∑ i, (C i)ᴴ * C i = 1) (hC' : ∑ i, (C' i)ᴴ * C' i = 1),
      MatrixMap.ofKraus C = MatrixMap.ofKraus C' →
      ICO.AllChannelDilation.oracleChannel (M := M) C hC =
        ICO.AllChannelDilation.oracleChannel (M := M) C' hC' := by
    intro K K' _ _ _ _ C C' hC hC' hCC'
    apply TC.channel_ext
    rw [TC.oracleChannel_map, TC.oracleChannel_map,
      ← TC.prod_id_map_ofKraus M (TC.krausChannel_map C hC),
      ← TC.prod_id_map_ofKraus M (TC.krausChannel_map C' hC'),
      TC.channel_ext (show (ICO.EmbeddingChannels.krausChannel C hC).map =
        (ICO.EmbeddingChannels.krausChannel C' hC').map from hCC')]
  have hsw : fullSwitchChannel A B hA hB = fullSwitchChannel A' B' hA' hB' := by
    apply TC.channel_ext
    apply LinearMap.ext
    intro X
    rw [LC.fullSwitch_reindex, LC.fullSwitch_reindex, fullSwitch_congr A A' B B' hAA' hBB']
  unfold TC.simulationError
  rw [horacle A A' hA hA' hAA', horacle B B' hB hB' hBB', hsw]

/-- **The Discussion's circuit simulates the coin example exactly** (TD-06, and TD-04).

Paper: `discussion.tex:8-9` (TD-06), "In the coin example of the introduction this lets us use
the same toss in both orders."; `intro.tex:51` (TD-04), "A different circuit works exactly here
(Section sec:discussion)."  The coin example (`intro.tex:46`): "Let `B` apply `X` and `A` choose
`I` or `X` uniformly" (`coinBoxB`, `coinBoxA`).

A circuit that knows both boxes could output `SW[A,B]` without calling them, so the statement is
made for the circuit of the Discussion, fixed before the boxes are revealed: one tree (total
budget `2`, at most one call to each box, hence different from the `A, B, A` circuit, which calls
`A` twice) that is exact (`TC.simulationError = 0`) for every qubit Pauli channel `A` in the
computational basis, whatever its weights, and every qubit channel `B` (this is
`pauli_switch_exact` at `k = 1`, `V = 1`), and that is in particular exact on the coin example.
Its Kraus operators are the `S_{P j}` of `eq:switch`: the toss `P` read from the single call to
`A` is used in both orders.  `TC.simulationError` and `TC.boxCalls` are the mirrors of
`Indefinite.simulationError` and `Indefinite.boxCalls`. -/
theorem coin_exact :
    ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M)
      (tree : ICO.BudgetQueryTree.Tree (Fin 2 × M) (Fin 2 × Fin 2) 2 (Fin 2 × Fin 2)),
      TC.boxCalls false tree ≤ 1 ∧ TC.boxCalls true tree ≤ 1 ∧
      (∀ (w : LC.PIdx 1 → ℝ) (hw : ∀ P, 0 ≤ w P) (hw1 : ∑ P, w P = 1)
        {J : Type} [Fintype J] [DecidableEq J] (B : J → CMatrix (Fin 2))
        (hB : ∑ j, (B j)ᴴ * B j = 1),
        TC.simulationError tree (pauliChannelKraus 1 1 w) B
          (pauliChannelKraus_complete 1 1 hw hw1) hB = 0) ∧
      TC.simulationError tree coinBoxA coinBoxB coinBoxA_complete coinBoxB_complete = 0 := by
  obtain ⟨M, hF, hD, tree, h0, h1, hexact⟩ := pauli_switch_exact 1 1
  refine ⟨M, hF, hD, tree, h0, h1, hexact, ?_⟩
  rw [simulationError_eq_of_ofKraus_eq tree coinBoxA (pauliChannelKraus 1 1 coinWeights)
    coinBoxB coinBoxB coinBoxA_complete
    (pauliChannelKraus_complete 1 1 coinWeights_nonneg coinWeights_sum)
    coinBoxB_complete coinBoxB_complete coinBoxA_eq_pauliChannel rfl]
  exact hexact coinWeights coinWeights_nonneg coinWeights_sum coinBoxB coinBoxB_complete

end
end Indefinite.TD
