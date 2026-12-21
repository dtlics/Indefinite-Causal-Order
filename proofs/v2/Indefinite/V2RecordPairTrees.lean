import Indefinite.V2QualifiedHM
import Indefinite.V2TwoDeviceEstimate

/-!
# Adaptive switching of two device words

A word labels every call by one of two unknown channels. Each branch may
choose its own words, lengths and future circuit, including early stopping.
A switch of two words costs their combined length. The tree is interpreted
as a channel before any probability or accuracy requirement is imposed.
The embedding preserves the probabilities of every output event.
-/

set_option autoImplicit false
open scoped ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite.V2
noncomputable section

/-- Finite adaptive process with two unknown devices. On each branch,
`false` routes a call to A and `true` to B. The cap is per execution. -/
inductive PairSwitchTree (d : ℕ) (M O : Type) [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] :
    ℕ → (B : Type) → [Fintype B] → [DecidableEq B] → Type 1 where
  | stop {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
      (after : Channel B O) : PairSwitchTree d M O q B
  | query {q : ℕ} (useB : Bool)
      (after : PairSwitchTree d M O q (Fin d × M)) :
      PairSwitchTree d M O (q + 1) (Fin d × M)
  | blockSwitch {q : ℕ} (m₁ m₂ : ℕ) (useB : Fin m₁ ⊕ Fin m₂ → Bool)
      (after : PairSwitchTree d M O q ((Fin d ⊕ Fin d) × M)) :
      PairSwitchTree d M O (q + (m₁ + m₂)) ((Fin d ⊕ Fin d) × M)
  | node {q : ℕ} {B C L : Type} [Fintype B] [Fintype C] [Fintype L]
      [DecidableEq B] [DecidableEq C] [DecidableEq L]
      (I : ICO.InstrumentCompression.Instrument B C L)
      (next : L → PairSwitchTree d M O q C) :
      PairSwitchTree d M O q B


namespace PairSwitchTree

/-- The gates are listed in composition order, with index zero outermost. -/
def word {d m : ℕ} (C : Fin m → Box d) : Box d :=
  Classical.choose (ProcessBoundAux.exists_channel_ofFn_prod m C)

theorem word_map {d m : ℕ} (C : Fin m → Box d) :
    (word C).map = (List.ofFn fun i => (C i).map).prod :=
  Classical.choose_spec (ProcessBoundAux.exists_channel_ofFn_prod m C)

theorem word_const {d m : ℕ} (A : Box d) :
    word (fun _ : Fin m => A) = channelPow A m := by
  apply TC.channel_ext
  rw [word_map, channelPow_map]

/-- One switch of two words, with the private memory untouched. -/
def gate {d m₁ m₂ : ℕ} (M : Type) [Fintype M] [DecidableEq M]
    (C : Fin m₁ ⊕ Fin m₂ → Box d) :
    Channel ((Fin d ⊕ Fin d) × M) ((Fin d ⊕ Fin d) × M) :=
  (fullSwitchChannelSum (word (fun i => C (.inl i)))
    (word (fun j => C (.inr j)))).prod (Channel.idChannel M)

theorem gate_blocks {d m₁ m₂ : ℕ} (M : Type) [Fintype M] [DecidableEq M]
    (A B : Box d) :
    gate M (Sum.elim (fun _ : Fin m₁ => A) (fun _ : Fin m₂ => B)) =
      (fullSwitchChannelSum (channelPow A m₁) (channelPow B m₂)).prod
        (Channel.idChannel M) := by
  unfold gate
  simp only [Sum.elim_inl, Sum.elim_inr, word_const]

/-- Canonical equivalence splitting `Fin (q + (m₁ + m₂))` into `(Fin m₁ ⊕ Fin m₂) ⊕ Fin q`. -/
private def splitSlotsEquiv (q m₁ m₂ : ℕ) :
    Fin (q + (m₁ + m₂)) ≃ (Fin m₁ ⊕ Fin m₂) ⊕ Fin q :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin q) (Fin (m₁ + m₂))).trans
    (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin q))))

/-- Resolve the call-by-call assignment of a switch from two lists of devices. -/
def route {d m₁ m₂ : ℕ} (useB : Fin m₁ ⊕ Fin m₂ → Bool)
    (A B : Fin m₁ ⊕ Fin m₂ → Box d) (i : Fin m₁ ⊕ Fin m₂) : Box d :=
  if useB i then B i else A i

/-- The operational channel on a heterogeneous list of device pairs. -/
def runSlots {d q : ℕ} {M O X : Type} [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] [Fintype X] [DecidableEq X]
    (T : PairSwitchTree d M O q X) :
    (Fin q → Box d) → (Fin q → Box d) → Channel X O := by
  induction T with
  | stop after => exact fun _ _ => after
  | query b _ ih => exact fun A B =>
      (ih (Fin.tail A) (Fin.tail B)).comp ((if b then B 0 else A 0).prod (Channel.idChannel M))
  | @blockSwitch q' m₁ m₂ useB _ ih =>
      let e := splitSlotsEquiv q' m₁ m₂
      exact fun A B =>
        (ih (fun j => A (e.symm (.inr j))) (fun j => B (e.symm (.inr j)))).comp
          (gate M (route useB (fun i => A (e.symm (.inl i))) (fun i => B (e.symm (.inl i)))))
  | node I _ ih => exact fun A B =>
      ICO.InstrumentCompression.adaptiveChannel I (fun l => ih l A B)

/-- Actual experiment in which the two devices stay fixed across all calls. -/
def channel {d q : ℕ} {M O X : Type} [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] [Fintype X] [DecidableEq X]
    (T : PairSwitchTree d M O q X) (A B : Box d) : Channel X O :=
  T.runSlots (fun _ => A) (fun _ => B)

private def pick {d : ℕ} (useB : Bool) :
    PairMap d →ₗ[ℂ] MatrixMap (Fin d) (Fin d) :=
  if useB then LinearMap.snd ℂ _ _ else LinearMap.fst ℂ _ _

private theorem pick_map {d : ℕ} (useB : Bool) (A B : Box d) :
    pick useB (A.map, B.map) = (if useB then B else A).map := by
  cases useB <;> rfl

private def routedGate {d m₁ m₂ : ℕ} (M : Type) [Fintype M] [DecidableEq M]
    (useB : Fin m₁ ⊕ Fin m₂ → Bool) :
    MultilinearMap ℂ (fun _ : Fin m₁ ⊕ Fin m₂ => PairMap d)
      (MatrixMap ((Fin d ⊕ Fin d) × M) ((Fin d ⊕ Fin d) × M)) :=
  (blockSwitchGateMultiMap (d := d) (M := M) m₁ m₂).compLinearMap (fun i => pick (useB i))

private theorem blockSwitchGateMultiMap_apply {d : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    (m₁ m₂ : ℕ) (Φ : Fin m₁ ⊕ Fin m₂ → MatrixMap (Fin d) (Fin d)) :
    blockSwitchGateMultiMap (d := d) (M := M) m₁ m₂ Φ =
      kronRightIdLinear (M := M)
        (fullSwitchMap (List.ofFn fun i => Φ (Sum.inl i)).prod
          (List.ofFn fun j => Φ (Sum.inr j)).prod) := by
  unfold blockSwitchGateMultiMap
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
    MultilinearMap.domCoprod_apply, TensorProduct.lift.tmul,
    MultilinearMap.mkPiAlgebraFin_apply, MultilinearMap.mkPiAlgebraFin_apply]
  rfl

private theorem routedGate_map {d m₁ m₂ : ℕ} (M : Type) [Fintype M] [DecidableEq M]
    (useB : Fin m₁ ⊕ Fin m₂ → Bool) (A B : Fin m₁ ⊕ Fin m₂ → Box d) :
    routedGate M useB (fun i => ((A i).map, (B i).map)) =
      (gate M (route useB A B)).map := by
  have h : (fun i => pick (useB i) ((A i).map, (B i).map)) =
      fun i => (route useB A B i).map := funext fun i => pick_map (useB i) (A i) (B i)
  rw [routedGate, MultilinearMap.compLinearMap_apply]
  change blockSwitchGateMultiMap (d := d) (M := M) m₁ m₂
    (fun i => pick (useB i) ((A i).map, (B i).map)) = _
  rw [h, blockSwitchGateMultiMap_apply, ← word_map, ← word_map, ← fullSwitchChannelSum_map,
    kronRightIdLinear_channel]
  rfl

/- The composition combinators follow the switch-tree construction in
`V2QualifiedHM`, with one argument per device pair in every call position. -/

/-- Post-composition by a fixed linear map `Ψ` as a linear map on `MatrixMap`. -/
private def postCompLinear {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (Ψ : MatrixMap A B) : MatrixMap B C →ₗ[ℂ] MatrixMap A C where
  toFun Φ := Φ.comp Ψ
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

/-- Composition of two multilinear `MatrixMap`-valued functions on disjoint slot sets `ι₁ ⊕ ι₂`. -/
private def compMultilinear {V A B C ι₁ ι₂ : Type} [AddCommMonoid V] [Module ℂ V]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (tail : MultilinearMap ℂ (fun _ : ι₂ => V) (MatrixMap B C))
    (head : MultilinearMap ℂ (fun _ : ι₁ => V) (MatrixMap A B)) :
    MultilinearMap ℂ (fun _ : ι₁ ⊕ ι₂ => V) (MatrixMap A C) where
  toFun Φ := (tail (fun j => Φ (Sum.inr j))).comp (head (fun i => Φ (Sum.inl i)))
  map_update_add' := by
    intro _ Φ s x y
    rcases s with i₀ | j₀
    · have hinl : ∀ v : V, (fun i => Function.update Φ (Sum.inl i₀) v (Sum.inl i)) =
          Function.update (fun i => Φ (Sum.inl i)) i₀ v := fun v => by
        funext i
        by_cases h : i = i₀
        · subst h; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun h' => h (Sum.inl.inj h')), Function.update_of_ne h]
      have hinr : ∀ v : V, (fun j => Function.update Φ (Sum.inl i₀) v (Sum.inr j)) =
          fun j => Φ (Sum.inr j) := fun v => by
        funext j; exact Function.update_of_ne (by simp) _ _
      rw [hinl, hinl, hinl, hinr, hinr, hinr, head.map_update_add]
      apply LinearMap.ext; intro X; simp
    · have hinl : ∀ v : V, (fun i => Function.update Φ (Sum.inr j₀) v (Sum.inl i)) =
          fun i => Φ (Sum.inl i) := fun v => by
        funext i; exact Function.update_of_ne (by simp) _ _
      have hinr : ∀ v : V, (fun j => Function.update Φ (Sum.inr j₀) v (Sum.inr j)) =
          Function.update (fun j => Φ (Sum.inr j)) j₀ v := fun v => by
        funext j
        by_cases h : j = j₀
        · subst h; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun h' => h (Sum.inr.inj h')), Function.update_of_ne h]
      rw [hinl, hinl, hinl, hinr, hinr, hinr, tail.map_update_add]
      apply LinearMap.ext; intro X; simp
  map_update_smul' := by
    intro _ Φ s c x
    rcases s with i₀ | j₀
    · have hinl : ∀ v : V, (fun i => Function.update Φ (Sum.inl i₀) v (Sum.inl i)) =
          Function.update (fun i => Φ (Sum.inl i)) i₀ v := fun v => by
        funext i
        by_cases h : i = i₀
        · subst h; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun h' => h (Sum.inl.inj h')), Function.update_of_ne h]
      have hinr : ∀ v : V, (fun j => Function.update Φ (Sum.inl i₀) v (Sum.inr j)) =
          fun j => Φ (Sum.inr j) := fun v => by
        funext j; exact Function.update_of_ne (by simp) _ _
      rw [hinl, hinl, hinr, hinr, head.map_update_smul]
      apply LinearMap.ext; intro X; simp
    · have hinl : ∀ v : V, (fun i => Function.update Φ (Sum.inr j₀) v (Sum.inl i)) =
          fun i => Φ (Sum.inl i) := fun v => by
        funext i; exact Function.update_of_ne (by simp) _ _
      have hinr : ∀ v : V, (fun j => Function.update Φ (Sum.inr j₀) v (Sum.inr j)) =
          Function.update (fun j => Φ (Sum.inr j)) j₀ v := fun v => by
        funext j
        by_cases h : j = j₀
        · subst h; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun h' => h (Sum.inr.inj h')), Function.update_of_ne h]
      rw [hinl, hinl, hinr, hinr, tail.map_update_smul]
      apply LinearMap.ext; intro X; simp


/-- Prepend a single device-call slot `Fin 1` to `Fin q` (indexing `Fin (q + 1)`). -/
private def consMultilinear {d q : ℕ} {A B C : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (tail : MultilinearMap ℂ (fun _ : Fin q => PairMap d) (MatrixMap B C))
    (head : PairMap d →ₗ[ℂ] MatrixMap A B) :
    MultilinearMap ℂ (fun _ : Fin (q + 1) => PairMap d) (MatrixMap A C) where
  toFun Φ := (tail (Fin.tail Φ)).comp (head (Φ 0))
  map_update_add' := by
    intro _ Φ i x y
    refine Fin.cases ?_ ?_ i
    · have htail : ∀ v : PairMap d, Fin.tail (Function.update Φ 0 v) = Fin.tail Φ :=
        fun v => funext fun k => by
          change Function.update Φ 0 v k.succ = Φ k.succ
          exact Function.update_of_ne (Fin.succ_ne_zero k) v Φ
      rw [Function.update_self, Function.update_self, Function.update_self,
        htail (x + y), htail x, htail y, map_add]
      apply LinearMap.ext; intro X; simp
    · intro j
      have hhead : ∀ v : PairMap d, Function.update Φ j.succ v 0 = Φ 0 :=
        fun v => Function.update_of_ne (Fin.succ_ne_zero j).symm v Φ
      have htail : ∀ v : PairMap d,
          Fin.tail (Function.update Φ j.succ v) = Function.update (Fin.tail Φ) j v := fun v => by
        funext k
        change Function.update Φ j.succ v k.succ = Function.update (Fin.tail Φ) j v k
        by_cases hk : k = j
        · subst hk; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun h => hk (Fin.succ_inj.mp h)), Function.update_of_ne hk]
          rfl
      rw [hhead (x + y), hhead x, hhead y, htail (x + y), htail x, htail y, tail.map_update_add]
      apply LinearMap.ext; intro X; simp
  map_update_smul' := by
    intro _ Φ i c x
    refine Fin.cases ?_ ?_ i
    · have htail : ∀ v : PairMap d, Fin.tail (Function.update Φ 0 v) = Fin.tail Φ :=
        fun v => funext fun k => by
          change Function.update Φ 0 v k.succ = Φ k.succ
          exact Function.update_of_ne (Fin.succ_ne_zero k) v Φ
      rw [Function.update_self, Function.update_self, htail (c • x), htail x, map_smul]
      apply LinearMap.ext; intro X; simp
    · intro j
      have hhead : ∀ v : PairMap d, Function.update Φ j.succ v 0 = Φ 0 :=
        fun v => Function.update_of_ne (Fin.succ_ne_zero j).symm v Φ
      have htail : ∀ v : PairMap d,
          Fin.tail (Function.update Φ j.succ v) = Function.update (Fin.tail Φ) j v := fun v => by
        funext k
        change Function.update Φ j.succ v k.succ = Function.update (Fin.tail Φ) j v k
        by_cases hk : k = j
        · subst hk; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun h => hk (Fin.succ_inj.mp h)), Function.update_of_ne hk]
          rfl
      rw [hhead (c • x), hhead x, htail (c • x), htail x, tail.map_update_smul]
      apply LinearMap.ext; intro X; simp


/-- Reindex the domain of a multilinear map along an equivalence `e : ι' ≃ ι`. -/
private def reindexMultilinear {V W ι ι' : Type} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] [DecidableEq ι]
    (e : ι' ≃ ι) (f : MultilinearMap ℂ (fun _ : ι => V) W) :
    MultilinearMap ℂ (fun _ : ι' => V) W where
  toFun Φ := f (Φ ∘ e.symm)
  map_update_add' := by
    intro _ Φ i x y
    have hupd : ∀ v : V, (Function.update Φ i v) ∘ e.symm = Function.update (Φ ∘ e.symm) (e i) v := by
      intro v
      funext j
      simp only [Function.comp_apply]
      by_cases h : e.symm j = i
      · have hj : j = e i := by rw [← h, Equiv.apply_symm_apply]
        subst hj
        rw [Equiv.symm_apply_apply, Function.update_self, Function.update_self]
      · have hj : j ≠ e i := fun h' => h (by rw [h', Equiv.symm_apply_apply])
        rw [Function.update_of_ne h, Function.update_of_ne hj]
        rfl
    rw [hupd, hupd, hupd, f.map_update_add]
  map_update_smul' := by
    intro _ Φ i c x
    have hupd : ∀ v : V, (Function.update Φ i v) ∘ e.symm = Function.update (Φ ∘ e.symm) (e i) v := by
      intro v
      funext j
      simp only [Function.comp_apply]
      by_cases h : e.symm j = i
      · have hj : j = e i := by rw [← h, Equiv.apply_symm_apply]
        subst hj
        rw [Equiv.symm_apply_apply, Function.update_self, Function.update_self]
      · have hj : j ≠ e i := fun h' => h (by rw [h', Equiv.symm_apply_apply])
        rw [Function.update_of_ne h, Function.update_of_ne hj]
        rfl
    rw [hupd, hupd, f.map_update_smul]

/-- Extension to tuples of arbitrary linear maps, separately linear in each
physical query slot. Unused slots on a stopped branch have value one on channels. -/
def multilinear {d q : ℕ} [NeZero d] {M O X : Type} [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] [Fintype X] [DecidableEq X]
    (T : PairSwitchTree d M O q X) :
    MultilinearMap ℂ (fun _ : Fin q => PairMap d) (MatrixMap X O) := by
  induction T with
  | @stop q _ _ _ after =>
      exact (MultilinearMap.mkPiRing ℂ (Fin q) after.map).compLinearMap (fun _ => pairNorm)
  | query b _ ih =>
      exact consMultilinear ih ((kronRightIdLinear (a := Fin d) (M := M)).comp (pick b))
  | @blockSwitch q' m₁ m₂ useB _ ih =>
      exact reindexMultilinear (splitSlotsEquiv q' m₁ m₂)
        (compMultilinear ih (routedGate M useB))
  | node I _ ih =>
      exact ∑ l, (postCompLinear (ICO.InstrumentCompression.branchMap I l)).compMultilinearMap (ih l)

/-- On independently chosen channel pairs for every slot, the multilinear
extension agrees with the operational circuit, including all branches. -/
theorem multilinear_channels {d q : ℕ} [NeZero d] {M O X : Type} [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] [Fintype X] [DecidableEq X]
    (T : PairSwitchTree d M O q X) (A B : Fin q → Box d) :
    T.multilinear (fun i => ((A i).map, (B i).map)) = (T.runSlots A B).map := by
  induction T with
  | stop after =>
      change ((MultilinearMap.mkPiRing ℂ (Fin _) after.map).compLinearMap (fun _ => pairNorm))
        (fun i => ((A i).map, (B i).map)) = after.map
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply,
        pairNorm_channel, Finset.prod_const_one, one_smul]
  | query b after ih =>
      change (after.multilinear (fun i => (((Fin.tail A) i).map, ((Fin.tail B) i).map))).comp
        (kronRightIdLinear (M := M) (pick b ((A 0).map, (B 0).map))) = _
      rw [ih (Fin.tail A) (Fin.tail B), pick_map, kronRightIdLinear_channel]
      rfl
  | @blockSwitch q' m₁ m₂ useB after ih =>
      let e := splitSlotsEquiv q' m₁ m₂
      let a := fun j => A (e.symm (.inr j))
      let b := fun j => B (e.symm (.inr j))
      let x := fun i => A (e.symm (.inl i))
      let y := fun i => B (e.symm (.inl i))
      change (after.multilinear (fun j => ((a j).map, (b j).map))).comp
        (routedGate M useB (fun i => ((x i).map, (y i).map))) = _
      rw [ih a b, routedGate_map]
      rfl
  | node I next ih =>
      change (∑ l, (postCompLinear (ICO.InstrumentCompression.branchMap I l)).compMultilinearMap
        (multilinear (next l))) (fun i => ((A i).map, (B i).map)) =
        ∑ l, ((next l).runSlots A B).map.comp (ICO.InstrumentCompression.branchMap I l)
      rw [MultilinearMap.sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      change ((next l).multilinear (fun i => ((A i).map, (B i).map))).comp _ = _
      rw [ih l A B]

/-- Linear readout of the classical diagonal probabilities of a state-preparation map. -/
private def diagReadout {O : Type} [Fintype O] [DecidableEq O] :
    MatrixMap PUnit O →ₗ[ℂ] (O → ℂ) where
  toFun Φ := fun o => Φ (1 : CMatrix PUnit) o o
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Explicit embedding of any finite adaptive two-device block-switch tree into `V2.PairLaw`**, preserving the
exact query cap `q` and classical output probability distribution. -/
def toPairLaw {d q : ℕ} [NeZero d] {M O : Type}
    [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
    (T : PairSwitchTree d M O q PUnit) : PairLaw d q O where
  out := diagReadout.compMultilinearMap (multilinear T)
  nonneg A B o := by
    change 0 ≤ multilinear T (fun i => ((A i).map, (B i).map)) 1 o o
    rw [multilinear_channels]
    exact ((runSlots T A B).mapsPositive 1 Matrix.PosSemidef.one).diag_nonneg
  total A B := by
    change ∑ o : O, multilinear T (fun i => ((A i).map, (B i).map)) 1 o o = 1
    rw [multilinear_channels]
    have htr := (runSlots T A B).tracePreserving (1 : CMatrix PUnit)
    simpa [Matrix.trace] using htr

/-- Every output law, including each event used by an estimator, is unchanged. -/
theorem toPairLaw_out {d q : ℕ} [NeZero d] {M O : Type}
    [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
    (T : PairSwitchTree d M O q PUnit) (A B : Box d) (o : O) :
    T.toPairLaw.out (fun _ => (A.map, B.map)) o = (T.channel A B).map 1 o o := by
  change T.multilinear (fun _ => (A.map, B.map)) 1 o o = _
  rw [multilinear_channels T (fun _ => A) (fun _ => B)]
  rfl

/-- Both disturbance lower bounds allow an adaptive choice of every block,
including variable lengths, mixed words and early stopping. -/
theorem estimate_lower_bound {d q : ℕ} [NeZero d] {M O : Type} [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] (z : MetricChoice) {η p : ℝ}
    (hη : 0 < η) (hη' : η < 1 / 2) (hd : separated z d η)
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (T : PairSwitchTree d M O q PUnit) (est : O → ℝ)
    (h : ∀ U V : Basis d,
      2 / 3 ≤ ∑ o ∈ Finset.univ.filter (fun o => |est o - value z U V| ≤ η),
        ((T.channel (promiseDephasingChannel p ⟨hp0.le, hp1⟩ U)
          (promiseDephasingChannel p ⟨hp0.le, hp1⟩ V)).map 1 o o).re) :
    1 / (3 * p) ≤ (q : ℝ) := by
  apply pair_estimate_lower_bound z η hη hη' d hd p hp0 hp1 T.toPairLaw est
  intro U V
  let hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1⟩
  rw [← promiseDephasingChannel_map p hp U, ← promiseDephasingChannel_map p hp V]
  simp only [toPairLaw_out]
  exact h U V

end PairSwitchTree
end
end Indefinite.V2
