import Indefinite.OrdinaryCircuit

/-!
# Tier D, gap TD-07 (auxiliary): the circuit of the known-basis test

Paper: `sections/discussion.tex:13-14` (Section 6, Discussion): "Knowing the dephasing basis would
also make testing easy. We could send a basis state repeatedly and check whether it ever changes."

This file builds that circuit as an October query tree in the circuit model of `OrdinaryCircuit`
(trivial input `PUnit`, workspace `Unit`, classical answer `Bool`, at most `q` calls on every
path, adaptive instruments between the calls).  The answer `true` means "dephasing": the basis
state never changed.  The basis is known: `U` is a unitary whose columns are the basis vectors
`|u_i⟩`, and `i₀` is the index of the basis state that is sent.

* `knownBasisPrep U i₀` : prepare `|u_{i₀}⟩` (an instrument with a single outcome);
* `knownBasisMeas U` : the Lüders measurement in the basis `U`, outcome `i` with Kraus operator
  `P_i ⊗ 1` where `P_i = |u_i⟩⟨u_i|` is `basisProjection U i`;
* `knownBasisOut b` : discard the register and answer `b`;
* `knownBasisLoop U i₀ k` : `k` rounds of "call the device (first box), measure in the basis
  `U`"; answer `false` at the first outcome `i ≠ i₀`, and `true` after the last round;
* `knownBasisTree U i₀ q` : `knownBasisPrep U i₀` followed by `knownBasisLoop U i₀ q`.

Design remark (not a claim of the paper): the measurement after every call matters.  With a single
measurement after `q` calls, the depolarizing device would still return `|u_{i₀}⟩` with
probability at least `1/d`, which is `1/2` for `d = 2`.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT ICO.SwitchObservable ICO.InstrumentCompression

namespace Indefinite
namespace TD

noncomputable section

variable {d : ℕ}

/-- The Kraus operator of the preparation of `|u_{i₀}⟩ ⊗ |()⟩` (the column `i₀` of `U`) from the
trivial system.  Paper: `discussion.tex:14`, "We could send a basis state repeatedly and check
whether it ever changes." -/
def knownBasisPrepOp (U : Matrix.unitaryGroup (Fin d) ℂ) (i₀ : Fin d) (_ : Unit) :
    Matrix (Fin d × Unit) PUnit.{1} ℂ :=
  fun x _ => (U : CMatrix (Fin d)) x.1 i₀

/-- Completeness of the preparation: a column of a unitary is a unit vector.  Paper:
`discussion.tex:14` ("send a basis state"). -/
theorem knownBasisPrep_complete (U : Matrix.unitaryGroup (Fin d) ℂ) (i₀ : Fin d) :
    ∑ l : Unit, (knownBasisPrepOp U i₀ l)ᴴ * knownBasisPrepOp U i₀ l = 1 := by
  have hU : (U : CMatrix (Fin d))ᴴ * (U : CMatrix (Fin d)) = 1 := U.2.1
  have h := congrFun (congrFun hU i₀) i₀
  rw [Matrix.one_apply_eq, Matrix.mul_apply] at h
  ext a c
  cases a
  cases c
  rw [Fintype.sum_unique, Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_prod_type, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_unique]
  rfl

/-- The preparation of the basis state `|u_{i₀}⟩` that the test sends through the device.  Paper:
`discussion.tex:14`, "We could send a basis state repeatedly and check whether it ever changes." -/
def knownBasisPrep (U : Matrix.unitaryGroup (Fin d) ℂ) (i₀ : Fin d) :
    Instrument PUnit.{1} (Fin d × Unit) Unit where
  op := knownBasisPrepOp U i₀
  complete := knownBasisPrep_complete U i₀

/-- The Lüders measurement in the known basis `U` on the device register (identity on the
workspace): outcome `i` has the Kraus operator `P_i ⊗ 1`, `P_i = |u_i⟩⟨u_i|`.  The outcome tells
whether the basis state changed.  Paper: `discussion.tex:14`, "check whether it ever changes". -/
def knownBasisMeas (U : Matrix.unitaryGroup (Fin d) ℂ) :
    Instrument (Fin d × Unit) (Fin d × Unit) (Fin d) where
  op i := Matrix.kronecker (basisProjection (U : CMatrix (Fin d)) i) (1 : CMatrix Unit)
  complete := ICO.EmbeddingChannels.tensor_complete (M := Unit) _
    (hidden_basis_kraus_complete _ U.2.1 U.2.2)

/-- The Kraus operators `|b⟩⟨x|` of the channel that discards the register and answers `b`.
Paper: `discussion.tex:13-14` (the answer of the test). -/
def knownBasisOutKraus (b : Bool) (x : Fin d × Unit) : Matrix Bool (Fin d × Unit) ℂ :=
  Matrix.single b x 1

/-- Completeness of `knownBasisOutKraus`.  Paper: `discussion.tex:13-14` (the answer of the
test). -/
theorem knownBasisOut_complete (b : Bool) :
    ∑ x : Fin d × Unit, (knownBasisOutKraus b x)ᴴ * knownBasisOutKraus b x = 1 := by
  simp only [knownBasisOutKraus, Matrix.conjTranspose_single, star_one,
    Matrix.single_mul_single_same, mul_one]
  exact sum_diagonal_matrix_units

/-- Discard the register and answer `b` (`true` = "dephasing", `false` = "depolarizing").  Paper:
`discussion.tex:13-14` (the answer of the test). -/
def knownBasisOut (b : Bool) : Channel (Fin d × Unit) Bool :=
  ICO.EmbeddingChannels.krausChannel (knownBasisOutKraus b) (knownBasisOut_complete b)

open ICO.BudgetQueryTree in
/-- `k` rounds of the known-basis test on the current register: call the device (the first box),
measure in the basis `U`; at an outcome `i ≠ i₀` stop and answer `false` ("the state changed");
after the last round answer `true`.  At most `k` calls on every path.  Paper:
`discussion.tex:14`, "We could send a basis state repeatedly and check whether it ever changes." -/
def knownBasisLoop (U : Matrix.unitaryGroup (Fin d) ℂ) (i₀ : Fin d) :
    (k : ℕ) → Tree (Fin d × Unit) Bool k (Fin d × Unit)
  | 0 => .stop (knownBasisOut true)
  | k + 1 => .query false (.node (knownBasisMeas U) fun i =>
      if i = i₀ then knownBasisLoop U i₀ k else .stop (knownBasisOut false))

open ICO.BudgetQueryTree in
/-- The known-basis test with `q` calls: prepare `|u_{i₀}⟩`, then `q` rounds of "call the device,
measure in the basis `U`", answering `false` at the first change and `true` if the state never
changed.  An ordinary circuit (trivial input, workspace `Unit`, at most `q` calls on every path)
that depends on the known basis `U`.  Paper: `discussion.tex:13-14`, "Knowing the dephasing basis
would also make testing easy. We could send a basis state repeatedly and check whether it ever
changes." -/
def knownBasisTree (U : Matrix.unitaryGroup (Fin d) ℂ) (i₀ : Fin d) (q : ℕ) :
    Tree (Fin d × Unit) Bool q PUnit.{1} :=
  .node (knownBasisPrep U i₀) fun _ => knownBasisLoop U i₀ q

/-! ### Unfolding the circuit

The semantics of the three kinds of nodes of a budget tree, and the two equations of
`knownBasisLoop`.  Paper: `discussion.tex:14`, "We could send a basis state repeatedly and check
whether it ever changes." -/

/-- The channel of an instrument node is the outcome-weighted sum of its continuations
(`adaptiveMap_apply`).  Paper: `discussion.tex:14` (the measurement after each call). -/
theorem kb_node_map {H O B C L : Type} [Fintype H] [Fintype O] [Fintype B] [Fintype C]
    [Fintype L] [DecidableEq H] [DecidableEq O] [DecidableEq B] [DecidableEq C] [DecidableEq L]
    {q : ℕ} (I : Instrument B C L) (next : L → ICO.BudgetQueryTree.Tree H O q C)
    (F G : Channel H H) (X : CMatrix B) :
    ((ICO.BudgetQueryTree.Tree.node I next).channel F G).map X =
      ∑ l, ((next l).channel F G).map (I.op l * X * (I.op l)ᴴ) :=
  adaptiveMap_apply I (fun l => (next l).channel F G) X

/-- A call to the first box applies it, then the rest of the tree.  Paper: `discussion.tex:14`
("send a basis state repeatedly"). -/
theorem kb_query_false_map {H O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]
    {q : ℕ} (after : ICO.BudgetQueryTree.Tree H O q H) (F G : Channel H H) (X : CMatrix H) :
    ((ICO.BudgetQueryTree.Tree.query false after).channel F G).map X =
      (after.channel F G).map (F.map X) :=
  rfl

/-- A terminal node applies its channel.  Paper: `discussion.tex:13-14` (the answer of the
test). -/
theorem kb_stop_map {H O B : Type} [Fintype H] [Fintype O] [Fintype B] [DecidableEq H]
    [DecidableEq O] [DecidableEq B] {q : ℕ} (after : Channel B O) (F G : Channel H H)
    (X : CMatrix B) :
    ((ICO.BudgetQueryTree.Tree.stop after : ICO.BudgetQueryTree.Tree H O q B).channel F G).map
        X = after.map X :=
  rfl

/-- With no round left, `knownBasisLoop` answers `true`.  Paper: `discussion.tex:14`. -/
theorem kb_loop_zero (U : Matrix.unitaryGroup (Fin d) ℂ) (i₀ : Fin d) :
    knownBasisLoop U i₀ 0 = ICO.BudgetQueryTree.Tree.stop (knownBasisOut true) :=
  rfl

/-- One round of `knownBasisLoop`: call the device, measure in the basis `U`, stop with the
answer `false` at an outcome `i ≠ i₀`.  Paper: `discussion.tex:14`. -/
theorem kb_loop_succ (U : Matrix.unitaryGroup (Fin d) ℂ) (i₀ : Fin d) (k : ℕ) :
    knownBasisLoop U i₀ (k + 1) = ICO.BudgetQueryTree.Tree.query false
      (ICO.BudgetQueryTree.Tree.node (knownBasisMeas U) fun i =>
        if i = i₀ then knownBasisLoop U i₀ k
        else ICO.BudgetQueryTree.Tree.stop (knownBasisOut false)) :=
  rfl

/-- `knownBasisTree` is the preparation followed by `knownBasisLoop`, as a map.  Paper:
`discussion.tex:14`. -/
theorem kb_tree_map (U : Matrix.unitaryGroup (Fin d) ℂ) (i₀ : Fin d) (q : ℕ)
    (F G : Channel (Fin d × Unit) (Fin d × Unit)) (X : CMatrix PUnit.{1}) :
    ((knownBasisTree U i₀ q).channel F G).map X =
      ((knownBasisLoop U i₀ q).channel F G).map
        ((knownBasisPrep U i₀).op () * X * ((knownBasisPrep U i₀).op ())ᴴ) := by
  change ((ICO.BudgetQueryTree.Tree.node (knownBasisPrep U i₀)
    fun _ => knownBasisLoop U i₀ q).channel F G).map X = _
  rw [kb_node_map]
  exact Fintype.sum_unique _

/-! ### The register `Fin d × Unit`

Every state met by the circuit has the form `A ⊗ 1_Unit`; the device, the measurement and the
output act on `A`.  Paper: `discussion.tex:14`. -/

/-- A basis projection has trace one.  Paper: `noise.tex:56` (the basis states `|u_i⟩`). -/
theorem kb_trace_basisProjection (W : CMatrix (Fin d)) (hW : Wᴴ * W = 1) (i : Fin d) :
    (basisProjection W i).trace = 1 := by
  rw [basisProjection, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul,
    Matrix.trace_single_eq_same]

/-- `Tr (A ⊗ 1_Unit) = Tr A`.  Paper: `discussion.tex:14`. -/
theorem kb_trace_kron (A : CMatrix (Fin d)) :
    (Matrix.kronecker A (1 : CMatrix Unit)).trace = A.trace := by
  have h := Matrix.trace_kronecker A (1 : CMatrix Unit)
  rw [Matrix.trace_one, Fintype.card_unit, Nat.cast_one, mul_one] at h
  exact h

/-- `(r A) ⊗ 1 = r (A ⊗ 1)`.  Paper: `discussion.tex:14`. -/
theorem kb_kron_smul (r : ℂ) (A : CMatrix (Fin d)) :
    Matrix.kronecker (r • A) (1 : CMatrix Unit) = r • Matrix.kronecker A (1 : CMatrix Unit) :=
  Matrix.smul_kronecker r A (1 : CMatrix Unit)

/-- A call of the device `K` (acting as `K ⊗ 1_Unit`) on `A ⊗ 1_Unit`.  Paper:
`discussion.tex:14` ("send a basis state"). -/
theorem kb_oracle_kron {I : Type} [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d))
    (hK : ∑ i, (K i)ᴴ * K i = 1) (A : CMatrix (Fin d)) :
    (ICO.AllChannelDilation.oracleChannel (M := Unit) K hK).map
        (Matrix.kronecker A (1 : CMatrix Unit)) =
      Matrix.kronecker (MatrixMap.ofKraus K A) (1 : CMatrix Unit) := by
  change ICO.AllChannelDilation.oracleMap (M := Unit) K (Matrix.kronecker A (1 : CMatrix Unit)) =
    _
  rw [ICO.OracleLift.oracleMap_lift]
  ext ⟨a, u⟩ ⟨b, v⟩
  cases u
  cases v
  have h : (fun a' b' => Matrix.kronecker A (1 : CMatrix Unit) (a', ()) (b', ())) = A := by
    funext a' b'
    simp [Matrix.kronecker]
  change MatrixMap.ofKraus K (fun a' b' => Matrix.kronecker A (1 : CMatrix Unit) (a', ()) (b', ()))
    a b = _
  rw [h]
  simp [Matrix.kronecker]

/-- The outcome `i` of the measurement in the basis `U` on `B ⊗ 1_Unit`.  Paper:
`discussion.tex:14` ("check whether it ever changes"). -/
theorem kb_meas_conj (U : Matrix.unitaryGroup (Fin d) ℂ) (i : Fin d) (B : CMatrix (Fin d)) :
    (knownBasisMeas U).op i * Matrix.kronecker B (1 : CMatrix Unit) *
        ((knownBasisMeas U).op i)ᴴ =
      Matrix.kronecker (basisProjection (U : CMatrix (Fin d)) i * B *
        basisProjection (U : CMatrix (Fin d)) i) (1 : CMatrix Unit) := by
  have hs : (Matrix.kronecker (basisProjection (U : CMatrix (Fin d)) i) (1 : CMatrix Unit))ᴴ =
      Matrix.kronecker (basisProjection (U : CMatrix (Fin d)) i) (1 : CMatrix Unit) := by
    have h := Matrix.conjTranspose_kronecker (basisProjection (U : CMatrix (Fin d)) i)
      (1 : CMatrix Unit)
    rw [Matrix.conjTranspose_one, basisProjection_hermitian] at h
    exact h
  change Matrix.kronecker (basisProjection (U : CMatrix (Fin d)) i) (1 : CMatrix Unit) *
      Matrix.kronecker B (1 : CMatrix Unit) *
      (Matrix.kronecker (basisProjection (U : CMatrix (Fin d)) i) (1 : CMatrix Unit))ᴴ = _
  rw [hs, ← ICO.EmbeddingChannels.tensor_mul, ← ICO.EmbeddingChannels.tensor_mul]

/-- The preparation produces `|u_{i₀}⟩⟨u_{i₀}| ⊗ 1_Unit`.  Paper: `discussion.tex:14` ("send a
basis state"). -/
theorem kb_prep_conj (U : Matrix.unitaryGroup (Fin d) ℂ) (i₀ : Fin d) (l : Unit) :
    (knownBasisPrep U i₀).op l * (1 : CMatrix PUnit.{1}) * ((knownBasisPrep U i₀).op l)ᴴ =
      Matrix.kronecker (basisProjection (U : CMatrix (Fin d)) i₀) (1 : CMatrix Unit) := by
  rw [Matrix.mul_one, ICO.LudersPromise.basisProjection_rankOne]
  ext ⟨a, u⟩ ⟨b, v⟩
  cases u
  cases v
  simp [knownBasisPrep, knownBasisPrepOp, Matrix.mul_apply, Matrix.conjTranspose_apply,
    rankOneMatrix_apply, Matrix.kronecker]

/-- The answer `true` has weight `Tr Y` after the last round.  Paper: `discussion.tex:13-14`. -/
theorem kb_out_true_entry (Y : CMatrix (Fin d × Unit)) :
    (knownBasisOut (d := d) true).map Y true true = Y.trace := by
  change (∑ x : Fin d × Unit, knownBasisOutKraus true x * Y * (knownBasisOutKraus true x)ᴴ)
    true true = Y.trace
  simp only [knownBasisOutKraus, Matrix.conjTranspose_single, star_one,
    Matrix.single_mul_mul_single, Matrix.sum_apply, Matrix.single_apply_same, one_mul, mul_one,
    Matrix.trace, Matrix.diag_apply]

/-- The answer `false` never contributes to the answer `true`.  Paper: `discussion.tex:13-14`. -/
theorem kb_out_false_entry (Y : CMatrix (Fin d × Unit)) :
    (knownBasisOut (d := d) false).map Y true true = 0 := by
  change (∑ x : Fin d × Unit, knownBasisOutKraus false x * Y * (knownBasisOutKraus false x)ᴴ)
    true true = 0
  simp only [knownBasisOutKraus, Matrix.conjTranspose_single, star_one,
    Matrix.single_mul_mul_single, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun x _ => Matrix.single_apply_of_row_ne Bool.false_ne_true _ _ _

/-! ### The acceptance probability

If one call of the device keeps `|u_{i₀}⟩` with amplitude factor `r`, in the sense
`P (Φ P) P = r P` for `P = |u_{i₀}⟩⟨u_{i₀}|`, then the circuit with `q` calls answers `true` with
weight `r^q`.  Paper: `discussion.tex:14`, "We could send a basis state repeatedly and check
whether it ever changes." -/

/-- `k` rounds of the loop started on `|u_{i₀}⟩⟨u_{i₀}| ⊗ 1` answer `true` with weight `r^k`.
Paper: `discussion.tex:14`. -/
theorem kb_loop_accept (U : Matrix.unitaryGroup (Fin d) ℂ) (i₀ : Fin d)
    {I : Type} [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d))
    (hK : ∑ i, (K i)ᴴ * K i = 1) (r : ℂ)
    (hr : basisProjection (U : CMatrix (Fin d)) i₀ *
        MatrixMap.ofKraus K (basisProjection (U : CMatrix (Fin d)) i₀) *
        basisProjection (U : CMatrix (Fin d)) i₀ = r • basisProjection (U : CMatrix (Fin d)) i₀)
    (k : ℕ) :
    ((knownBasisLoop U i₀ k).channel (ICO.AllChannelDilation.oracleChannel (M := Unit) K hK)
        (ICO.AllChannelDilation.oracleChannel (M := Unit) K hK)).map
        (Matrix.kronecker (basisProjection (U : CMatrix (Fin d)) i₀) (1 : CMatrix Unit))
        true true = r ^ k := by
  induction k with
  | zero =>
    rw [kb_loop_zero, kb_stop_map, kb_out_true_entry, kb_trace_kron,
      kb_trace_basisProjection (U : CMatrix (Fin d)) U.2.1 i₀, pow_zero]
  | succ k ih =>
    rw [kb_loop_succ, kb_query_false_map, kb_node_map, Matrix.sum_apply,
      Fintype.sum_eq_single i₀]
    · rw [if_pos rfl, kb_oracle_kron, kb_meas_conj, hr, kb_kron_smul, map_smul,
        Matrix.smul_apply, smul_eq_mul, ih, pow_succ']
    · intro i hi
      rw [if_neg hi, kb_stop_map]
      exact kb_out_false_entry _

/-- The circuit `knownBasisTree U i₀ q` answers `true` with weight `r^q`.  Paper:
`discussion.tex:14`. -/
theorem kb_tree_accept (U : Matrix.unitaryGroup (Fin d) ℂ) (i₀ : Fin d)
    {I : Type} [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d))
    (hK : ∑ i, (K i)ᴴ * K i = 1) (r : ℂ)
    (hr : basisProjection (U : CMatrix (Fin d)) i₀ *
        MatrixMap.ofKraus K (basisProjection (U : CMatrix (Fin d)) i₀) *
        basisProjection (U : CMatrix (Fin d)) i₀ = r • basisProjection (U : CMatrix (Fin d)) i₀)
    (q : ℕ) :
    circuitState (knownBasisTree U i₀ q) K K hK hK true true = r ^ q := by
  unfold circuitState
  rw [kb_tree_map, kb_prep_conj]
  exact kb_loop_accept U i₀ K hK r hr q

/-! ### One call of each device on the basis state -/

/-- `Ω(X) = I Tr(X)/d` (a copy of the private `NoiseModels` lemma).  Paper: `noise.tex:47`. -/
theorem kb_depolarizing_apply {n : Type} [Fintype n] [DecidableEq n] (X : CMatrix n) :
    depolarizing X = (((Fintype.card n : ℕ) : ℂ)⁻¹ * X.trace) • (1 : CMatrix n) := by
  rw [depolarizing, LinearMap.smul_apply, LinearMap.smulRight_apply,
    Matrix.traceLinearMap_apply, ← smul_assoc, Complex.real_smul]
  push_cast
  rfl

/-- `E_{p,U}` keeps `|u_{i₀}⟩`: `P E_{p,U}(P) P = P`.  Paper: `noise.tex:56`, "The first channel
preserves every `|u_i⟩`." -/
theorem kb_deph_sandwich (U : Matrix.unitaryGroup (Fin d) ℂ) (i₀ : Fin d) (p : ℝ) :
    basisProjection (U : CMatrix (Fin d)) i₀ *
        promiseDephasing p (U : CMatrix (Fin d)) (basisProjection (U : CMatrix (Fin d)) i₀) *
        basisProjection (U : CMatrix (Fin d)) i₀ =
      (1 : ℂ) • basisProjection (U : CMatrix (Fin d)) i₀ := by
  have hU : (U : CMatrix (Fin d))ᴴ * (U : CMatrix (Fin d)) = 1 := U.2.1
  have hPP := basisProjection_mul (U : CMatrix (Fin d)) hU i₀ i₀
  rw [if_pos rfl] at hPP
  rw [promiseDephasing_basis, hPP, hPP, one_smul]

/-- `M_p` keeps `|u_{i₀}⟩` with probability `1 - p(d-1)/(d+1)`:
`P M_p(P) P = (1 - p(d-1)/(d+1)) P`.  Paper: `noise.tex:56-57`, "The second replaces the input by
`I/d` with probability `pd/(d+1)`." -/
theorem kb_depol_sandwich (U : Matrix.unitaryGroup (Fin d) ℂ) (i₀ : Fin d) (p : ℝ) :
    basisProjection (U : CMatrix (Fin d)) i₀ *
        promiseDepolarizing p (basisProjection (U : CMatrix (Fin d)) i₀) *
        basisProjection (U : CMatrix (Fin d)) i₀ =
      (((1 - p * ((d : ℝ) - 1) / ((d : ℝ) + 1) : ℝ) : ℂ)) •
        basisProjection (U : CMatrix (Fin d)) i₀ := by
  have hU : (U : CMatrix (Fin d))ᴴ * (U : CMatrix (Fin d)) = 1 := U.2.1
  have hPP : basisProjection (U : CMatrix (Fin d)) i₀ * basisProjection (U : CMatrix (Fin d)) i₀ =
      basisProjection (U : CMatrix (Fin d)) i₀ := by
    have h := basisProjection_mul (U : CMatrix (Fin d)) hU i₀ i₀
    rwa [if_pos rfl] at h
  have htr := kb_trace_basisProjection (U : CMatrix (Fin d)) hU i₀
  have hdpos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) i₀.2
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  rw [promiseDepolarizing_eq, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, kb_depolarizing_apply, htr]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    hPP]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
    Fintype.card_fin]
  push_cast
  field_simp
  ring

end
end TD
end Indefinite
