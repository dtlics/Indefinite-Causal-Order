import Indefinite.V2QualifiedHM

/-!
# A block-switch tree realizing the repeated hidden-measurement test

Each trial starts with a new plus control and a maximally mixed target. A minus
outcome ends the run immediately. The cap counts both blocks of every trial.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder
open Matrix QIT ICO.SwitchObservable ICO.SwitchExperiment ICO.InstrumentCompression

namespace Indefinite.V2
noncomputable section

namespace SwitchTrial

variable {d q : ℕ} {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- Insert a deterministic channel as an instrument whose outcome is ignored. -/
def before (Φ : Channel B C) (T : BlockSwitchTree d PUnit Bool q C) :
    BlockSwitchTree d PUnit Bool q B :=
  .node (L := B × C) ⟨Φ.kraus, TC.kraus_complete_of_channel Φ⟩ (fun _ => T)

theorem before_apply (Φ : Channel B C) (T : BlockSwitchTree d PUnit Bool q C)
    (A : Channel (Fin d) (Fin d)) (X : CMatrix B) :
    ((before Φ T).channel A).map X = (T.channel A).map (Φ.map X) := by
  let I : Instrument B C (B × C) := ⟨Φ.kraus, TC.kraus_complete_of_channel Φ⟩
  change adaptiveMap I (fun _ => T.channel A) X = _
  rw [adaptiveMap_apply, ← map_sum]
  change (T.channel A).map (MatrixMap.ofKraus Φ.kraus X) = _
  rw [← Φ.map_eq_ofKraus]

/-- A deterministic terminal answer. -/
def answer (b : Bool) : Channel PUnit Bool :=
  Channel.prepare (fun _ : PUnit => (⟨Matrix.single b b 1, QIT.posSemidef_single b,
    by rw [QIT.trace_single_one, if_pos rfl]⟩ : QIT.State Bool))

theorem answer_apply (b : Bool) :
    (answer b).map 1 = Matrix.single b b 1 := by
  rw [answer, Channel.prepare_map]
  simp

/-- Read the classical control outcome and return the trivial register. -/
def readBit : Instrument Bool PUnit Bool where
  op b := Matrix.single PUnit.unit b 1
  complete := by
    ext i j
    cases i <;> cases j <;>
      simp [Fintype.sum_bool, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply]

theorem readBit_output (b : Bool) (X : CMatrix Bool) :
    readBit.op b * X * (readBit.op b)ᴴ = X b b • (1 : CMatrix PUnit) := by
  ext i j
  cases i
  cases j
  cases b <;> simp [readBit, Matrix.mul_apply, Fintype.sum_bool, Matrix.single_apply]

/-- Continue after a plus outcome and reject after a minus outcome. -/
def continuePlus (T : BlockSwitchTree d PUnit Bool q PUnit) :
    BlockSwitchTree d PUnit Bool q Bool :=
  .node readBit (fun b => cond b T (.stop (answer false)))

theorem continuePlus_accept (T : BlockSwitchTree d PUnit Bool q PUnit)
    (A : Channel (Fin d) (Fin d)) (X : CMatrix Bool) :
    ((continuePlus T).channel A).map X true true =
      X true true * (T.channel A).map 1 true true := by
  change adaptiveMap readBit (fun b => (cond b T (.stop (answer false))).channel A) X
    true true = _
  rw [adaptiveMap_apply, Fintype.sum_bool, readBit_output, readBit_output]
  change ((T.channel A).map (X true true • (1 : CMatrix PUnit)) +
    (answer false).map (X false false • (1 : CMatrix PUnit))) true true = _
  rw [map_smul, map_smul, answer_apply]
  simp [Matrix.single_apply]

def initial (d : ℕ) [NeZero d] : QIT.State ((Fin d ⊕ Fin d) × PUnit) :=
  (plusState (mixedState (n := Fin d))).prod (mixedState (n := PUnit))

def finish (T : BlockSwitchTree d PUnit Bool q PUnit) :
    BlockSwitchTree d PUnit Bool q ((Fin d ⊕ Fin d) × PUnit) :=
  before (Channel.traceOutRight (Fin d ⊕ Fin d) PUnit)
    (before (Channel.measure controlMeasurement) (continuePlus T))

def step [NeZero d] (m : ℕ) (T : BlockSwitchTree d PUnit Bool q PUnit) :
    BlockSwitchTree d PUnit Bool (q + (m + m)) PUnit :=
  before (Channel.prepare (fun _ : PUnit => initial d)) (.blockSwitch m m (finish T))

theorem finish_accept [NeZero d] (T : BlockSwitchTree d PUnit Bool q PUnit)
    (A : Channel (Fin d) (Fin d)) (F : Channel (Fin d ⊕ Fin d) (Fin d ⊕ Fin d)) :
    ((finish T).channel A).map
      ((F.prod (Channel.idChannel PUnit)).map (initial d).matrix) true true =
      (F.map (plusTarget (mixedState (n := Fin d)).matrix) * plusEffect).trace *
        (T.channel A).map 1 true true := by
  have htrace : (Channel.traceOutRight (Fin d ⊕ Fin d) PUnit).map
      ((F.prod (Channel.idChannel PUnit)).map (initial d).matrix) =
      F.map (plusTarget (mixedState (n := Fin d)).matrix) :=
    Channel.partialTraceB_applyState_prod F (Channel.idChannel PUnit)
      (plusState mixedState) mixedState
  rw [finish, before_apply, htrace, before_apply, continuePlus_accept, Channel.measure_map,
    Fintype.sum_bool]
  simp [controlMeasurement, Matrix.single_apply]

set_option maxHeartbeats 900000 in
theorem step_accept [NeZero d] (m : ℕ) (T : BlockSwitchTree d PUnit Bool q PUnit)
    (A : Channel (Fin d) (Fin d)) {ι : Type} [Fintype ι] (K : ι → CMatrix (Fin d))
    (hA : A.map = MatrixMap.ofKraus K) :
    ((step m T).channel A).map 1 true true =
      (switchOutput (blockKraus K m) (blockKraus K m) (mixedState (n := Fin d)).matrix * plusEffect).trace *
        (T.channel A).map 1 true true := by
  have hinit : (Channel.prepare (fun _ : PUnit => initial d)).map 1 = (initial d).matrix := by
    rw [Channel.prepare_map]
    simp
  rw [step, before_apply, hinit]
  let F := fullSwitchChannelSum (channelPow A m) (channelPow A m)
  change ((finish T).channel A).map
    ((F.prod (Channel.idChannel PUnit)).map (initial d).matrix) true true = _
  rw [finish_accept]
  have hswitch : F.map (plusTarget (mixedState (n := Fin d)).matrix) =
      switchOutput (blockKraus K m) (blockKraus K m) (mixedState (n := Fin d)).matrix := by
    unfold F
    rw [fullSwitchChannelSum_map, channelPow_map, hA]
    exact (ProcessBoundAux.blockOut_apply m (fun _ => MatrixMap.ofKraus K)).symm.trans
      (blockTrialProcess_out K m)
  rw [hswitch]

end SwitchTrial

/-- Sequential repeated test. The index is its worst-case number of physical calls. -/
def switchTrialTree (d m : ℕ) [NeZero d] :
    (r : ℕ) → BlockSwitchTree d PUnit Bool ((m + m) * r) PUnit
  | 0 => .stop (SwitchTrial.answer true)
  | r + 1 => SwitchTrial.step m (switchTrialTree d m r)

set_option maxHeartbeats 900000 in
theorem switchTrialTree_accept {d : ℕ} [NeZero d] (m r : ℕ)
    (A : Channel (Fin d) (Fin d)) {ι : Type} [Fintype ι]
    (K : ι → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (hA : A.map = MatrixMap.ofKraus K) :
    ((switchTrialTree d m r).channel A).map 1 true true =
      (allPlusProbability K hK m r : ℂ) := by
  unfold allPlusProbability
  rw [NoiseExtrasAux.allTrue_prob, Complex.ofReal_pow,
    NoiseExtrasAux.plus_prob_eq_trace]
  induction r with
  | zero =>
    rw [switchTrialTree, pow_zero]
    change (SwitchTrial.answer true).map 1 true true = 1
    rw [SwitchTrial.answer_apply]
    simp
  | succ r ih =>
    rw [switchTrialTree, SwitchTrial.step_accept m _ A K hA, ih, pow_succ']

set_option maxHeartbeats 1400000 in
/-- Theorem 4 upper witness in the same syntax as the block-switch lower bound.
The two negative cases use the depolarizing device and fresh Haar bases respectively. -/
theorem blockSwitchTree_switch_upper_bound {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ (q : ℕ) (T : BlockSwitchTree d PUnit Bool q PUnit),
      q = 12 * (2 * blockLength p) ∧ (q : ℝ) ≤ 48 / p ∧
      (∀ (A : Channel (Fin d) (Fin d)) {ι : Type} [Fintype ι]
          (K : ι → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1),
          A.map = MatrixMap.ofKraus K →
          ((T.channel A).map 1 true true).re = allPlusProbability K hK (blockLength p) 12) ∧
      (∀ U : Matrix.unitaryGroup (Fin d) ℂ, (((T.channel
        (ICO.EmbeddingChannels.krausChannel (promiseDephasingKraus p (U : CMatrix (Fin d)))
          (promiseDephasingKraus_complete ⟨hp0.le, hp1⟩ U))).map 1) true true).re = 1) ∧
      (((T.channel (ICO.EmbeddingChannels.krausChannel
        (promiseDepolarizingKraus (n := Fin d) p)
          (promiseDepolarizingKraus_complete ⟨hp0.le, hp1⟩))).map 1) true true).re < 1 / 3 ∧
      (freshOutput (blockSwitchTree_to_queryProcess T) p * trueEffect).trace.re < 1 / 3 := by
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1⟩
  let T := switchTrialTree d (blockLength p) 12
  let AM := ICO.EmbeddingChannels.krausChannel (promiseDepolarizingKraus (n := Fin d) p)
    (promiseDepolarizingKraus_complete hp)
  obtain ⟨hdeph, hdepol, hcount⟩ := switch_test (n := Fin d) hp0 hp1
  have hc : (blockLength p + blockLength p) * 12 = 12 * (2 * blockLength p) := by
    rw [two_mul, Nat.mul_comm]
  have heq (A : Channel (Fin d) (Fin d)) {ι : Type} [Fintype ι]
      (K : ι → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1)
      (hA : A.map = MatrixMap.ofKraus K) :
      ((T.channel A).map 1 true true).re = allPlusProbability K hK (blockLength p) 12 :=
    (congrArg Complex.re (switchTrialTree_accept (blockLength p) 12 A K hK hA)).trans
      (Complex.ofReal_re _)
  have hm : ((T.channel AM).map 1 true true).re < 1 / 3 := by
    rw [heq AM (promiseDepolarizingKraus p) (promiseDepolarizingKraus_complete hp) rfl]
    exact hdepol _ _ _ (ofKraus_promiseDepolarizingKraus hp)
  refine ⟨_, T, hc, ?_, heq, ?_, hm, ?_⟩
  · rw [hc]
    exact hcount
  · intro U
    rw [heq (ICO.EmbeddingChannels.krausChannel (promiseDephasingKraus p (U : CMatrix (Fin d)))
      (promiseDephasingKraus_complete hp U)) (promiseDephasingKraus p (U : CMatrix (Fin d)))
      (promiseDephasingKraus_complete hp U) rfl]
    exact hdeph U _ _ _ (ofKraus_promiseDephasingKraus hp (U : CMatrix (Fin d)))
  · have hf : freshOutput (blockSwitchTree_to_queryProcess T) p =
        (blockSwitchTree_to_queryProcess T).out (fun _ => promiseDepolarizing p) := by
      ext i j
      rw [freshOutput, Matrix.of_apply]
      exact process_fresh_basis _ p i j
    rw [hf, ← ofKraus_promiseDepolarizingKraus hp,
      ← TC.krausChannel_map _ (promiseDepolarizingKraus_complete hp)]
    change ((blockSwitchTree_to_queryProcess T).out (fun _ => AM.map) * trueEffect).trace.re < 1 / 3
    rw [blockSwitchTree_to_queryProcess_out, trace_mul_trueEffect_re]
    exact hm

/-- A common finite-memory tree must succeed for every fixed basis and on the
depolarizing channel. The index counts the worst-case physical calls. -/
def blockSwitchDistinguishes (d q : ℕ) [NeZero d] (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M) (T : BlockSwitchTree d M Bool q PUnit),
    (∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      2 / 3 ≤ (((T.channel (ICO.EmbeddingChannels.krausChannel
        (promiseDephasingKraus p (U : CMatrix (Fin d)))
        (promiseDephasingKraus_complete hp U))).map 1) true true).re) ∧
    (((T.channel (ICO.EmbeddingChannels.krausChannel
      (promiseDepolarizingKraus (n := Fin d) p)
      (promiseDepolarizingKraus_complete hp))).map 1) true true).re ≤ 1 / 3

set_option maxHeartbeats 800000 in
/-- Both sides of the order bound apply to the least feasible cap in this syntax. -/
theorem blockSwitchTree_min_call_bounds {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ q : ℕ, IsLeast {q | blockSwitchDistinguishes d q p ⟨hp0.le, hp1⟩} q ∧
      1 / (3 * p) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 48 / p := by
  classical
  obtain ⟨q, T, _, hcost, _, hdeph, hdep, _⟩ :=
    blockSwitchTree_switch_upper_bound hd hp0 hp1
  have hq : blockSwitchDistinguishes d q p ⟨hp0.le, hp1⟩ := by
    refine ⟨PUnit, inferInstance, inferInstance, T, ?_, hdep.le⟩
    intro U
    rw [hdeph U]
    norm_num
  have hex : ∃ k, blockSwitchDistinguishes d k p ⟨hp0.le, hp1⟩ := ⟨q, hq⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun _ hk => Nat.find_min' hex hk⟩, ?_, ?_⟩
  · obtain ⟨M, hM, hdec, tree, hU, hD⟩ := Nat.find_spec hex
    exact blockSwitchTree_switch_lower_bound hd tree hp0 hp1 1 (hU 1) hD
  · exact le_trans (Nat.cast_le.mpr (Nat.find_min' hex hq)) hcost

end
end Indefinite.V2
