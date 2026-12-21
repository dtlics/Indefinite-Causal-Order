import Indefinite.V2RecordPairTrees
import Indefinite.V2SwitchTree

/-!
# Realizing the full two-device outcome distribution

The circuit makes one switch of m calls to the first device and m to the
second, measures the control, records the bit and restarts with a fresh
target. Every output string has the exact law used in Corollary 20.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder
open Matrix QIT ICO.SwitchObservable ICO.SwitchExperiment ICO.InstrumentCompression

namespace Indefinite.V2
noncomputable section

namespace PairTrial

variable {d q : ℕ} {X Y O : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype O] [DecidableEq O]

/-- Insert a known channel before a continuation, ignoring its Kraus label. -/
def before (Φ : Channel X Y) (T : PairSwitchTree d PUnit O q Y) :
    PairSwitchTree d PUnit O q X :=
  .node (L := X × Y) ⟨Φ.kraus, TC.kraus_complete_of_channel Φ⟩ (fun _ => T)

theorem before_apply (Φ : Channel X Y) (T : PairSwitchTree d PUnit O q Y)
    (A B : Box d) (Z : CMatrix X) :
    ((before Φ T).channel A B).map Z = (T.channel A B).map (Φ.map Z) := by
  let I : Instrument X Y (X × Y) := ⟨Φ.kraus, TC.kraus_complete_of_channel Φ⟩
  change adaptiveMap I (fun _ => T.channel A B) Z = _
  rw [adaptiveMap_apply, ← map_sum]
  change (T.channel A B).map (MatrixMap.ofKraus Φ.kraus Z) = _
  rw [← Φ.map_eq_ofKraus]

def finish (T : Bool → PairSwitchTree d PUnit O q PUnit) :
    PairSwitchTree d PUnit O q ((Fin d ⊕ Fin d) × PUnit) :=
  before (Channel.traceOutRight (Fin d ⊕ Fin d) PUnit)
    (before (Channel.measure controlMeasurement) (.node SwitchTrial.readBit T))

/-- A switch of two homogeneous blocks followed by a classical choice of continuation. -/
def step [NeZero d] (m : ℕ) (T : Bool → PairSwitchTree d PUnit O q PUnit) :
    PairSwitchTree d PUnit O (q + (m + m)) PUnit :=
  before (Channel.prepare (fun _ : PUnit => SwitchTrial.initial d))
    (.blockSwitch m m (Sum.elim (fun _ => false) (fun _ => true)) (finish T))

def oneState [NeZero d] (m : ℕ) (A B : Box d) : CMatrix (Fin d ⊕ Fin d) :=
  (fullSwitchChannelSum (channelPow A m) (channelPow B m)).map
    (plusTarget (mixedState (n := Fin d)).matrix)

def bitWeight [NeZero d] (m : ℕ) (A B : Box d) (b : Bool) : ℂ :=
  (oneState m A B * (controlMeasurement (n := Fin d)).effects b).trace

private theorem node_apply (T : Bool → PairSwitchTree d PUnit O q PUnit)
    (A B : Box d) (Z : CMatrix Bool) (o : O) :
    ((PairSwitchTree.node SwitchTrial.readBit T).channel A B).map Z o o =
      ∑ b, Z b b * ((T b).channel A B).map 1 o o := by
  change adaptiveMap SwitchTrial.readBit (fun b => (T b).channel A B) Z o o = _
  rw [adaptiveMap_apply, Fintype.sum_bool, Fintype.sum_bool, SwitchTrial.readBit_output,
    SwitchTrial.readBit_output, map_smul, map_smul]
  rfl

private theorem block_channel (m : ℕ) (T : Bool → PairSwitchTree d PUnit O q PUnit)
    (A B : Box d) :
    ((PairSwitchTree.blockSwitch m m (Sum.elim (fun _ => false) (fun _ => true))
      (finish T)).channel A B) =
      ((finish T).channel A B).comp
        ((fullSwitchChannelSum (channelPow A m) (channelPow B m)).prod (Channel.idChannel PUnit)) := by
  have h : PairSwitchTree.route
      (Sum.elim (fun _ : Fin m => false) (fun _ : Fin m => true))
      (fun _ => A) (fun _ => B) =
      Sum.elim (fun _ : Fin m => A) (fun _ : Fin m => B) := by
    funext i
    cases i <;> rfl
  change ((finish T).channel A B).comp (PairSwitchTree.gate PUnit
      (PairSwitchTree.route (Sum.elim (fun _ : Fin m => false) (fun _ : Fin m => true))
        (fun _ => A) (fun _ => B))) = _
  rw [h, PairSwitchTree.gate_blocks]

theorem step_apply [NeZero d] (m : ℕ) (T : Bool → PairSwitchTree d PUnit O q PUnit)
    (A B : Box d) (o : O) :
    ((step m T).channel A B).map 1 o o =
      ∑ b, bitWeight m A B b * ((T b).channel A B).map 1 o o := by
  have hinit : (Channel.prepare (fun _ : PUnit => SwitchTrial.initial d)).map 1 =
      (SwitchTrial.initial d).matrix := by
    rw [Channel.prepare_map]
    simp
  let F := fullSwitchChannelSum (channelPow A m) (channelPow B m)
  have htrace : (Channel.traceOutRight (Fin d ⊕ Fin d) PUnit).map
      ((F.prod (Channel.idChannel PUnit)).map (SwitchTrial.initial d).matrix) =
      oneState m A B :=
    Channel.partialTraceB_applyState_prod F (Channel.idChannel PUnit)
      (plusState mixedState) mixedState
  rw [step, before_apply, hinit, block_channel]
  change ((finish T).channel A B).map
    ((F.prod (Channel.idChannel PUnit)).map (SwitchTrial.initial d).matrix) o o = _
  rw [finish, before_apply, htrace, before_apply, node_apply, Channel.measure_map]
  refine Finset.sum_congr rfl fun b _ => ?_
  cases b <;> simp [bitWeight, Fintype.sum_bool, Matrix.single_apply]

def answer (o : O) : Channel PUnit O :=
  Channel.prepare (fun _ : PUnit => (⟨Matrix.single o o 1, QIT.posSemidef_single o,
    by rw [QIT.trace_single_one, if_pos rfl]⟩ : QIT.State O))

theorem answer_apply (o : O) :
    (answer o).map 1 = Matrix.single o o 1 := by
  rw [answer, Channel.prepare_map]
  simp

/-- Store each outcome through classical control and return a fixed function
of the entire bit string. Every trial uses a newly prepared state. -/
def collect (d m : ℕ) [NeZero d] :
    (r : ℕ) → ((Fin r → Bool) → O) → PairSwitchTree d PUnit O ((m + m) * r) PUnit
  | 0, f => .stop (answer (f ![]))
  | r + 1, f => step m (fun b => collect d m r (fun ω => f (Fin.cons b ω)))

private theorem sum_cons {k : ℕ} (G : (Fin (k + 1) → Bool) → ℂ) :
    ∑ w, G w = ∑ b, ∑ t : Fin k → Bool, G (Fin.cons b t) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  rfl

theorem collect_apply [NeZero d] (m r : ℕ) (f : (Fin r → Bool) → O)
    (A B : Box d) (o : O) :
    ((collect d m r f).channel A B).map 1 o o =
      ∑ ω : Fin r → Bool, (∏ i, bitWeight m A B (ω i)) * (if f ω = o then 1 else 0) := by
  induction r with
  | zero =>
      have hz (G : (Fin 0 → Bool) → ℂ) : ∑ w, G w = G ![] := by
        rw [Fintype.sum_unique]
        congr 1
      rw [collect, hz]
      change (answer (f ![])).map 1 o o = _
      rw [answer_apply]
      simp [Matrix.single_apply, eq_comm]
  | succ r ih =>
      rw [collect, step_apply, sum_cons]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]

end PairTrial

/-- A sequential two-device tree with the complete string of readouts as output. -/
def pairTrialTree (d m r : ℕ) [NeZero d] :
    PairSwitchTree d PUnit (Fin r → Bool) ((m + m) * r) PUnit :=
  PairTrial.collect d m r id

theorem pairTrialTree_out {d : ℕ} [NeZero d] (m r : ℕ) (A B : Box d) (ω : Fin r → Bool) :
    ((pairTrialTree d m r).channel A B).map 1 ω ω =
      ∏ i, PairTrial.bitWeight m A B (ω i) := by
  rw [pairTrialTree, PairTrial.collect_apply]
  simp

end
end Indefinite.V2
