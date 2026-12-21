import Indefinite.TCFitTreeMap
import ICO.OraclePadding
import ICO.SequentialPureSemantics
import ICO.EmbeddingChannels

/-!
# Word-indexed sequential protocols (`TCCompileTagA`)

First part of the Tier C module `TCCompileTag` (wave 3), split off for size.  Consumers import
`TCCompileTag`, whose docstring describes the whole module (paper passages, plan sections,
deviations from the plans, use by `TCCompile`, proof route).  This part imports `TCFitTreeMap`
(the only Tier C import of the module) and ICO `OraclePadding` (`pad`, `discardChannel`),
`SequentialPureSemantics` (`erased_complete`) and `EmbeddingChannels` (`krausChannel`).

**Paper.**  Section 1 (`sections/intro.tex`, `sec:model`): for lower bounds the adaptive calls
are made in a fixed order and "we purify the circuit by saving all measurement outcomes", so a
circuit becomes a fixed sequence of isometries between calls to the boxes.  `SeqProtocol X In
Out σ` is such a circuit for the call word `σ`; its memory may change from slot to slot (the
saved outcomes of different parts of a tree have different types).

**Plan.**  Tier C outline Part 5.1, row `TCCompileTag`; lower-bound outline C14
steps 2–4 and §5.3 `LCScheduleFit`; lower-bound appendix outline §2.E [S1](5) and §5.2
`LAppEmbedTree`.

## Conventions

* Slot `t` calls box `σ.getD t false` (`false` = box `A`, the oracle of the Kraus family `U`;
  `true` = box `B`, the oracle of `V`) on the data register `X`: the channel `U ⊗ 1` on
  `X × P.Mem t`, ICO `AllChannelDilation.oracleChannel (M := P.Mem t)` (`slotOracle`), as in
  the trees of `TCFitTreeMap`.
* `P.channel U V hU hV = dil(post) ∘ iso(mid (L-1)) ∘ box_{σ(L-1)} ∘ ⋯ ∘ iso(mid 0) ∘
  box_{σ 0} ∘ iso(pre)` with `L = σ.length`; `Ψ.comp Φ` applies `Φ` first.  `iso(W)` is ICO
  `ClassicalDilation.isometryChannel W`; `dil(post)` applies `post` and discards `Junk`
  (`postChannel`, the Kraus family `ICO.SequentialIsometry.erasedKraus post`).
* `prefixChannel t` (`t : ℕ`) is the circuit up to and including `iso(mid (t-1))`; it ends on
  `X × P.Mem t`.  `Mem t` and `mid t` are given for every `t : ℕ`; those with `t ≥ σ.length`
  are never used.
* Every `…_channel` lemma is an equality of `Channel`s (prove it with `TC.channel_ext`).

## Contents

* `TCCompileTagAux.isometry_mul`.
* `SeqProtocol` with `slotOracle`, `prefixChannel`, `postChannel`, `channel` and their equations
  (`slotOracle_cons_zero`, `slotOracle_cons_succ`, `slotOracle_of_false`, `slotOracle_of_true`,
  `prefixChannel_zero`, `prefixChannel_succ`, `channel_def`, `postChannel_map`); `nonempty_mem`.
* `base w Φ`: a halted branch with final channel `Φ`; `base_channel` (empty word).
* `cons b P`: one call of box `b` in front of `P` (memories `consMem`, isometries `consMid`);
  `prefixChannel_cons`, `cons_channel`.
* `precompose P W`: an isometry `W` in front of `P`; `precompose_prefixChannel`,
  `precompose_channel`.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite.TC

noncomputable section

/-! ### Helpers -/

namespace TCCompileTagAux

/-- A product of isometries is an isometry. -/
theorem isometry_mul {a b c : Type} [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq b]
    {A : Matrix c b ℂ} {B : Matrix b a ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (A * B)ᴴ * (A * B) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A B, hA,
    Matrix.one_mul, hB]

/-- An isometry cannot map a nonempty space into an empty one. -/
theorem nonempty_of_isometry {a b : Type} [Fintype b] [DecidableEq a] [Nonempty a]
    {W : Matrix b a ℂ} (hW : Wᴴ * W = 1) : Nonempty b := by
  by_contra h
  haveI : IsEmpty b := not_nonempty_iff.mp h
  let x : a := Classical.arbitrary a
  have h1 := congrFun (congrFun hW x) x
  simp [Matrix.mul_apply] at h1

/-- The isometry channel of the identity matrix is the identity channel. -/
theorem isometryChannel_one {a : Type} [Fintype a] [DecidableEq a]
    (h : (1 : CMatrix a)ᴴ * (1 : CMatrix a) = 1) :
    ICO.ClassicalDilation.isometryChannel (1 : CMatrix a) h = Channel.idChannel a := by
  apply channel_ext
  refine LinearMap.ext fun ρ => ?_
  simp [ICO.ClassicalDilation.isometryChannel_apply, Channel.idChannel, MatrixMap.ofKraus]

/-- The rank-one projection onto a computational basis vector has trace `1`. -/
theorem trace_rankOne_basisVector {X : Type} [Fintype X] [DecidableEq X] (x₀ : X) :
    (rankOneMatrix (ICO.OraclePadding.basisVector x₀)).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, rankOneMatrix_apply, ICO.OraclePadding.basisVector]
  rw [Finset.sum_eq_single x₀]
  · simp
  · intro x _ hx
    simp [hx]
  · intro hx
    exact (hx (Finset.mem_univ _)).elim

end TCCompileTagAux

/-! ### Word-indexed sequential protocols -/

/-- A **word-indexed sequential protocol** for the call word `σ` (`false` = box `A`, `true` =
box `B`) on the data register `X` (the companion's Def S.1 and LC D4 before the memories are
made uniform): the isometry `pre` encodes the input into `X × Mem 0`; slot `t < σ.length` calls
box `σ t` on `X` while the memory `Mem t` waits, then the isometry `mid t` maps
`X × Mem t → X × Mem (t + 1)`; finally the isometry `post` decodes `X × Mem σ.length` to the
output and a register `Junk` that is discarded.  The memories change from slot to slot. -/
structure SeqProtocol (X In Out : Type) [Fintype X] [DecidableEq X] [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (σ : List Bool) where
  /-- The memory before slot `t`, kept next to the data register `X`. -/
  Mem : ℕ → Type
  [fintypeMem : ∀ t, Fintype (Mem t)]
  [decEqMem : ∀ t, DecidableEq (Mem t)]
  /-- The register discarded at the end. -/
  Junk : Type
  [fintypeJunk : Fintype Junk]
  [decEqJunk : DecidableEq Junk]
  /-- The encoding isometry `In → X × Mem 0`. -/
  pre : Matrix (X × Mem 0) In ℂ
  pre_iso : preᴴ * pre = 1
  /-- The isometry `X × Mem t → X × Mem (t + 1)` applied after the call of slot `t`. -/
  mid : ∀ t, Matrix (X × Mem (t + 1)) (X × Mem t) ℂ
  mid_iso : ∀ t, (mid t)ᴴ * mid t = 1
  /-- The decoding isometry `X × Mem σ.length → Out × Junk`; `Junk` is discarded. -/
  post : Matrix (Out × Junk) (X × Mem σ.length) ℂ
  post_iso : postᴴ * post = 1

attribute [instance] SeqProtocol.fintypeMem SeqProtocol.decEqMem SeqProtocol.fintypeJunk
  SeqProtocol.decEqJunk

namespace SeqProtocol

variable {X In Out : Type} [Fintype X] [DecidableEq X] [Fintype In] [DecidableEq In]
  [Fintype Out] [DecidableEq Out] {σ : List Bool}
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-! #### Semantics -/

/-- The box called at slot `t` of the word `w`, on the register `X × N`: the oracle `U ⊗ 1_N`
(box `A`) if the letter is `false` or missing, the oracle `V ⊗ 1_N` (box `B`) if it is
`true`. -/
def slotOracle (w : List Bool) (t : ℕ) (N : Type) [Fintype N] [DecidableEq N]
    (U : I → CMatrix X) (V : J → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1) : Channel (X × N) (X × N) :=
  if w.getD t false then ICO.AllChannelDilation.oracleChannel (M := N) V hV
  else ICO.AllChannelDilation.oracleChannel (M := N) U hU

theorem slotOracle_cons_zero (b : Bool) (w : List Bool) (N : Type) [Fintype N] [DecidableEq N]
    (U : I → CMatrix X) (V : J → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1) :
    slotOracle (b :: w) 0 N U V hU hV =
      if b then ICO.AllChannelDilation.oracleChannel (M := N) V hV
      else ICO.AllChannelDilation.oracleChannel (M := N) U hU := by
  simp [slotOracle]

theorem slotOracle_cons_succ (b : Bool) (w : List Bool) (t : ℕ) (N : Type) [Fintype N]
    [DecidableEq N] (U : I → CMatrix X) (V : J → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1) :
    slotOracle (b :: w) (t + 1) N U V hU hV = slotOracle w t N U V hU hV := by
  simp [slotOracle]

/-- A slot whose letter is `false` calls box `A`. -/
theorem slotOracle_of_false {w : List Bool} {t : ℕ} (ht : t < w.length) (h : w[t] = false)
    (N : Type) [Fintype N] [DecidableEq N] (U : I → CMatrix X) (V : J → CMatrix X)
    (hU : ∑ i, (U i)ᴴ * U i = 1) (hV : ∑ j, (V j)ᴴ * V j = 1) :
    slotOracle w t N U V hU hV = ICO.AllChannelDilation.oracleChannel (M := N) U hU := by
  simp [slotOracle, List.getElem?_eq_getElem ht, h]

/-- A slot whose letter is `true` calls box `B`. -/
theorem slotOracle_of_true {w : List Bool} {t : ℕ} (ht : t < w.length) (h : w[t] = true)
    (N : Type) [Fintype N] [DecidableEq N] (U : I → CMatrix X) (V : J → CMatrix X)
    (hU : ∑ i, (U i)ᴴ * U i = 1) (hV : ∑ j, (V j)ᴴ * V j = 1) :
    slotOracle w t N U V hU hV = ICO.AllChannelDilation.oracleChannel (M := N) V hV := by
  simp [slotOracle, List.getElem?_eq_getElem ht, h]

/-- The circuit before slot `t`: `iso(mid (t-1)) ∘ box_{σ(t-1)} ∘ ⋯ ∘ iso(mid 0) ∘ box_{σ 0} ∘
iso(pre)` (just `iso(pre)` for `t = 0`). -/
def prefixChannel (P : SeqProtocol X In Out σ) (U : I → CMatrix X) (V : J → CMatrix X)
    (hU : ∑ i, (U i)ᴴ * U i = 1) (hV : ∑ j, (V j)ᴴ * V j = 1) :
    (t : ℕ) → Channel In (X × P.Mem t)
  | 0 => ICO.ClassicalDilation.isometryChannel P.pre P.pre_iso
  | t + 1 => (ICO.ClassicalDilation.isometryChannel (P.mid t) (P.mid_iso t)).comp
      ((slotOracle σ t (P.Mem t) U V hU hV).comp (prefixChannel P U V hU hV t))

/-- The decoding: apply the isometry `post` and discard `Junk`. -/
def postChannel (P : SeqProtocol X In Out σ) : Channel (X × P.Mem σ.length) Out :=
  ICO.EmbeddingChannels.krausChannel (ICO.SequentialIsometry.erasedKraus P.post)
    (ICO.SequentialPureSemantics.erased_complete P.post P.post_iso)

/-- **The channel of a word-indexed protocol** with box `A` the oracle of `U` and box `B` the
oracle of `V`: `dil(post) ∘ prefixChannel σ.length`. -/
def channel (P : SeqProtocol X In Out σ) (U : I → CMatrix X) (V : J → CMatrix X)
    (hU : ∑ i, (U i)ᴴ * U i = 1) (hV : ∑ j, (V j)ᴴ * V j = 1) : Channel In Out :=
  P.postChannel.comp (P.prefixChannel U V hU hV σ.length)

section Equations

variable (P : SeqProtocol X In Out σ) (U : I → CMatrix X) (V : J → CMatrix X)
  (hU : ∑ i, (U i)ᴴ * U i = 1) (hV : ∑ j, (V j)ᴴ * V j = 1)

@[simp] theorem prefixChannel_zero :
    P.prefixChannel U V hU hV 0 = ICO.ClassicalDilation.isometryChannel P.pre P.pre_iso :=
  rfl

theorem prefixChannel_succ (t : ℕ) :
    P.prefixChannel U V hU hV (t + 1) =
      (ICO.ClassicalDilation.isometryChannel (P.mid t) (P.mid_iso t)).comp
        ((slotOracle σ t (P.Mem t) U V hU hV).comp (P.prefixChannel U V hU hV t)) :=
  rfl

theorem channel_def :
    P.channel U V hU hV = P.postChannel.comp (P.prefixChannel U V hU hV σ.length) :=
  rfl

theorem postChannel_map :
    P.postChannel.map = MatrixMap.ofKraus (ICO.SequentialIsometry.erasedKraus P.post) :=
  rfl

end Equations

/-- Every memory of a protocol with a nonempty input is nonempty: the isometries `pre` and
`mid t` cannot map a nonempty register into an empty one. -/
theorem nonempty_mem [Nonempty In] (P : SeqProtocol X In Out σ) (t : ℕ) :
    Nonempty (P.Mem t) := by
  have hprod : ∀ n, Nonempty (X × P.Mem n) := by
    intro n
    induction n with
    | zero => exact TCCompileTagAux.nonempty_of_isometry P.pre_iso
    | succ n ih =>
      haveI := ih
      exact TCCompileTagAux.nonempty_of_isometry (P.mid_iso n)
  exact (hprod t).elim fun p => ⟨p.2⟩

/-! #### A halted branch -/

/-- **A halted branch** with final channel `Φ`, for any word `w`: the input is kept as the
memory (`Mem t = B`), the data register is a dummy prepared in `|x₀⟩` (ICO `OraclePadding.pad`),
every `mid t` is the identity, and `post` is a Stinespring isometry of `Φ ∘ discard`, which
discards the dummy (ICO `channelIsometry`, `OraclePadding.discardChannel`).  Only the empty word
occurs in `compileTree` on word-following trees (`base_channel`). -/
def base [Nonempty X] (w : List Bool) {B : Type} [Fintype B] [DecidableEq B]
    (Φ : Channel B Out) : SeqProtocol X B Out w where
  Mem _ := B
  fintypeMem _ := inferInstanceAs (Fintype B)
  decEqMem _ := inferInstanceAs (DecidableEq B)
  Junk := (X × B) × Out
  pre := ICO.OraclePadding.pad (Classical.arbitrary X)
  pre_iso := ICO.OraclePadding.pad_isometry _
  mid _ := 1
  mid_iso _ := by simp
  post := ICO.ClassicalDilation.channelIsometry
    (Φ.comp (ICO.OraclePadding.discardChannel (A := X) (C := B)))
  post_iso := ICO.ClassicalDilation.channelIsometry_complete _

/-- A halted branch with no calls left has the channel `Φ`: preparing the dummy and discarding
it is the identity. -/
theorem base_channel [Nonempty X] {B : Type} [Fintype B] [DecidableEq B] (Φ : Channel B Out)
    (U : I → CMatrix X) (V : J → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1) :
    (base (X := X) [] Φ).channel U V hU hV = Φ := by
  apply channel_ext
  refine LinearMap.ext fun ρ => ?_
  rw [channel_def]
  change (base (X := X) [] Φ).postChannel.map
      (((base (X := X) [] Φ).prefixChannel U V hU hV 0).map ρ) = Φ.map ρ
  rw [postChannel_map, ICO.SequentialIsometry.erasedKraus_apply, prefixChannel_zero,
    ICO.ClassicalDilation.isometryChannel_apply]
  let Y : CMatrix (X × B) :=
    ICO.OraclePadding.pad (C := B) (Classical.arbitrary X) * ρ *
      (ICO.OraclePadding.pad (C := B) (Classical.arbitrary X))ᴴ
  change partialTraceB
      (ICO.ClassicalDilation.channelIsometry
          (Φ.comp (ICO.OraclePadding.discardChannel (A := X) (C := B))) * Y *
        (ICO.ClassicalDilation.channelIsometry
          (Φ.comp (ICO.OraclePadding.discardChannel (A := X) (C := B))))ᴴ) = Φ.map ρ
  rw [ICO.ClassicalDilation.channelIsometry_output]
  change Φ.map (MatrixMap.ofKraus (ICO.OraclePadding.discardKraus (A := X) (C := B))
      (ICO.OraclePadding.tensorVector (ICO.OraclePadding.basisVector (Classical.arbitrary X)) * ρ *
        (ICO.OraclePadding.tensorVector (ICO.OraclePadding.basisVector (Classical.arbitrary X)))ᴴ)) =
    Φ.map ρ
  rw [ICO.OraclePadding.discard_apply, ICO.OraclePadding.tensorVector_sandwich,
    partialTraceA_kronecker, TCCompileTagAux.trace_rankOne_basisVector]
  exact congrArg Φ.map (one_smul ℂ ρ)

/-! #### One call in front -/

/-- The memories of `cons b P`: `M` before slot `0`, then those of `P`, one slot later. -/
def consMem (M : Type) (F : ℕ → Type) : ℕ → Type
  | 0 => M
  | t + 1 => F t

/-- The `Fintype` instances of `consMem`. -/
@[reducible] def consMemFintype (M : Type) (F : ℕ → Type) [Fintype M] [∀ t, Fintype (F t)] :
    ∀ t, Fintype (consMem M F t)
  | 0 => inferInstanceAs (Fintype M)
  | t + 1 => inferInstanceAs (Fintype (F t))

/-- The `DecidableEq` instances of `consMem`. -/
@[reducible] def consMemDecEq (M : Type) (F : ℕ → Type) [DecidableEq M] [∀ t, DecidableEq (F t)] :
    ∀ t, DecidableEq (consMem M F t)
  | 0 => inferInstanceAs (DecidableEq M)
  | t + 1 => inferInstanceAs (DecidableEq (F t))

section Cons

variable {M : Type} [Fintype M] [DecidableEq M]

/-- The isometries of `cons b P`: `P.pre` after slot `0`, then the isometries of `P`. -/
def consMid {w : List Bool} (P : SeqProtocol X (X × M) Out w) :
    ∀ t, Matrix (X × consMem M P.Mem (t + 1)) (X × consMem M P.Mem t) ℂ
  | 0 => P.pre
  | t + 1 => P.mid t

/-- **One call of box `b` in front of `P`** (the compiled `Tree.query b`): on the register
`X × M`, slot `0` calls box `b` (with `pre = 1` and `Mem 0 = M`), then `P` runs, its `pre`
becoming `mid 0`. -/
def cons (b : Bool) {w : List Bool} (P : SeqProtocol X (X × M) Out w) :
    SeqProtocol X (X × M) Out (b :: w) where
  Mem := consMem M P.Mem
  fintypeMem := consMemFintype M P.Mem
  decEqMem := consMemDecEq M P.Mem
  Junk := P.Junk
  fintypeJunk := P.fintypeJunk
  decEqJunk := P.decEqJunk
  pre := (1 : CMatrix (X × M))
  pre_iso := (by simp : (1 : CMatrix (X × M))ᴴ * (1 : CMatrix (X × M)) = 1)
  mid := consMid P
  mid_iso t := by
    cases t with
    | zero => exact P.pre_iso
    | succ t => exact P.mid_iso t
  post := P.post
  post_iso := P.post_iso

/-- The circuit of `cons b P` before slot `t + 1` is that of `P` before slot `t`, after the call
of box `b`. -/
theorem prefixChannel_cons (b : Bool) {w : List Bool} (P : SeqProtocol X (X × M) Out w)
    (U : I → CMatrix X) (V : J → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1) (t : ℕ) :
    (cons b P).prefixChannel U V hU hV (t + 1) =
      (P.prefixChannel U V hU hV t).comp
        (if b then ICO.AllChannelDilation.oracleChannel (M := M) V hV
        else ICO.AllChannelDilation.oracleChannel (M := M) U hU) := by
  induction t with
  | zero =>
    rw [prefixChannel_succ, prefixChannel_zero]
    change (ICO.ClassicalDilation.isometryChannel P.pre P.pre_iso).comp
        ((slotOracle (b :: w) 0 M U V hU hV).comp
          (ICO.ClassicalDilation.isometryChannel (1 : CMatrix (X × M)) _)) = _
    rw [slotOracle_cons_zero, TCCompileTagAux.isometryChannel_one, TCFitTreeMapAux.comp_idChannel,
      prefixChannel_zero]
  | succ t ih =>
    rw [prefixChannel_succ (cons b P) U V hU hV (t + 1), ih]
    change (ICO.ClassicalDilation.isometryChannel (P.mid t) (P.mid_iso t)).comp
        ((slotOracle (b :: w) (t + 1) (P.Mem t) U V hU hV).comp
          ((P.prefixChannel U V hU hV t).comp _)) = _
    rw [slotOracle_cons_succ]
    rfl

/-- **The channel of `cons b P`** is the channel of `P` after the call of box `b` (the channel
of `Tree.query b`). -/
theorem cons_channel (b : Bool) {w : List Bool} (P : SeqProtocol X (X × M) Out w)
    (U : I → CMatrix X) (V : J → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1) :
    (cons b P).channel U V hU hV =
      (P.channel U V hU hV).comp
        (if b then ICO.AllChannelDilation.oracleChannel (M := M) V hV
        else ICO.AllChannelDilation.oracleChannel (M := M) U hU) := by
  rw [channel_def, channel_def]
  change P.postChannel.comp ((cons b P).prefixChannel U V hU hV (w.length + 1)) = _
  rw [prefixChannel_cons]
  rfl

end Cons

/-! #### An isometry in front -/

section Precompose

variable {In' : Type} [Fintype In'] [DecidableEq In']

/-- **An isometry `W : In' → In` in front of `P`**: `pre` becomes `P.pre * W`. -/
def precompose (P : SeqProtocol X In Out σ) (W : Matrix In In' ℂ) (hW : Wᴴ * W = 1) :
    SeqProtocol X In' Out σ where
  Mem := P.Mem
  fintypeMem := P.fintypeMem
  decEqMem := P.decEqMem
  Junk := P.Junk
  fintypeJunk := P.fintypeJunk
  decEqJunk := P.decEqJunk
  pre := P.pre * W
  pre_iso := TCCompileTagAux.isometry_mul P.pre_iso hW
  mid := P.mid
  mid_iso := P.mid_iso
  post := P.post
  post_iso := P.post_iso

theorem precompose_prefixChannel (P : SeqProtocol X In Out σ) (W : Matrix In In' ℂ)
    (hW : Wᴴ * W = 1) (U : I → CMatrix X) (V : J → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1) (t : ℕ) :
    (P.precompose W hW).prefixChannel U V hU hV t =
      (P.prefixChannel U V hU hV t).comp (ICO.ClassicalDilation.isometryChannel W hW) := by
  induction t with
  | zero =>
    apply channel_ext
    refine LinearMap.ext fun ρ => ?_
    change (ICO.ClassicalDilation.isometryChannel (P.pre * W)
        (TCCompileTagAux.isometry_mul P.pre_iso hW)).map ρ =
      (ICO.ClassicalDilation.isometryChannel P.pre P.pre_iso).map
        ((ICO.ClassicalDilation.isometryChannel W hW).map ρ)
    simp only [ICO.ClassicalDilation.isometryChannel_apply, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]
  | succ t ih =>
    rw [prefixChannel_succ, prefixChannel_succ, ih]
    rfl

/-- **The channel of `P.precompose W`** is the channel of `P` after the isometry `W`. -/
theorem precompose_channel (P : SeqProtocol X In Out σ) (W : Matrix In In' ℂ)
    (hW : Wᴴ * W = 1) (U : I → CMatrix X) (V : J → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1) :
    (P.precompose W hW).channel U V hU hV =
      (P.channel U V hU hV).comp (ICO.ClassicalDilation.isometryChannel W hW) := by
  rw [channel_def, channel_def, precompose_prefixChannel]
  rfl

end Precompose

end SeqProtocol

end

end Indefinite.TC
