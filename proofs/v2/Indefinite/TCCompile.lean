import Indefinite.TCCompileA
import Indefinite.TCCompileTag
import Indefinite.TCProtocol

/-!
# Compiling adaptive trees into fixed-schedule protocols (`TCCompile`)

Tier C shared module, wave 2 (master plan Tier C outline, Part 5.1, row `TCCompile`).
Tier C imports: `TCCompileTag` (the compiler `compileTree` of word-following trees into
word-indexed protocols `SeqProtocol`, its channel theorem `compile_tag`, and the fitted compiler
`compileFit`), `TCProtocol` (the carrier `Protocol` of master plan 3.3 with `channel`, `word`,
`CountLE`, `Alternating`, `ErrLE` and `relabel`) and `TCCompileA` (the first part of this row,
split off for length: `SeqProtocol.uniformize`, one memory and unitary steps, with
`uniformize_channel`).  Consumers: `TCInterfaces`, `LCPairs`, `LAppFixedScore`,
`LAppSeparateLarge`.

**Paper.**  Section 1 (`sections/intro.tex`, paragraph before the notation): for lower bounds,
`q` adaptive calls become `q` rounds of `A` then `B` (a dummy goes to the unused box, two
dummies after halting), and the circuit is purified by saving all measurement outcomes.
Section 3 (`sections/lower.tex`, before Lemma `lem:backward`): "Pad `q` calls to
`m = max(q,N)` per box"; Appendix B (`sections/force.tex`, end of the regime-2 proof): pad to
`n³` calls per box.  Appendix F (`sections/unequal.tex`): `m = 2M_A` blocks of one call to `A`
and `⌈M_B/M_A⌉` calls to `B`, every adaptive schedule fitted greedily with dummies in the gaps,
the lists padded to `βN` and `bN` calls, and the larger box renamed `A`.  This module turns
every adaptive tree into a protocol of that fixed-schedule model with the same channel, and the
tree hypothesis "error at most `ε` for every pair of channels" into `ErrLE ε` for the protocol.

**Plan.**  Master plan Part 3.3 (`TC.Protocol`), Part 3.5 and R21 (`ErrLE`), R3, R4 (one
compiler: `schedule_exists` for `(AB)^m`, `exists_protocol` for `pattern MA MB ++ pad`), Part
5.1 row `TCCompile` (`compile_of_follows`, `schedule_exists`, `exists_protocol`,
`errLE_of_tree`, `errLE_relabel`, unitary `mid`).  Source plans: lower-bound outline C14 and
§5.3 `LCScheduleFit` (`schedule_exists`, `errLE_of_tree`); lower-bound appendix outline §2.E
[S1](5), [S3], [S5] and §5.2 `LAppEmbedTree` (`compile_of_follows`, `exists_protocol`).

## Conventions

* `QTree H O q B` (local notation) is `ICO.BudgetQueryTree.Tree H O q B`; `query false` calls
  box `A`, `query true` box `B`; `T.channel F G` runs `T` with box `A = F` and box `B = G`;
  `Φ.comp Ψ` applies `Ψ` first.  The boxes of a tree on `Fin D × M` are the oracles
  `ICO.AllChannelDilation.oracleChannel (M := M) A hA` (`A ⊗ 1_M`) of complete Kraus families
  on finite index types `I J : Type`, as in `TC.simulationError`.
* **`P.Implements T`**: for all such families, `P.channel A B hA hB` is the channel of `T` with
  the boxes `A ⊗ 1_M` and `B ⊗ 1_M` (the conclusion of LC `schedule_exists` and LApp
  `compile_of_follows`).  It unfolds to the `∀` statement, so `hP A B hA hB` applies it.
* A schedule is a word `σ : List Bool` (`false` = `A`, `true` = `B`); a protocol has schedule
  `σ` when `P.word = σ` (`TCProtocol.word = List.ofFn P.pattern`).
* The compiled protocol of a tree is `(compileTree σ T).uniformize` (or `compileFit` for a
  tree that only fits `σ`): compile (`TCCompileTag`), then put the memories into one register
  and make the steps unitary (`TCCompileA`).

## Deviations from the plans

* **Unitary steps and `post`** are built in `TCCompileA` (an explicit block unitary instead of
  `LinearIsometry.extend`; `post` a Stinespring isometry); see its docstring.
* **No tags, no padding to `I ⊕ J`** (as in `TCCompileTag`): the compiled protocol calls box
  `σ t` at slot `t` by construction, so LC's `untag` step is not needed.  `TCProtocol` pads the
  boxes to `I ⊕ J` internally (`boxKraus`).
* **Schedules as words.**  LApp's `Protocol d L` has the length in its type and states
  `P.pattern = σ.get`; here `P.word = σ` (then `L_eq_of_word`), and `slots_of_word`,
  `alternating_of_word` (`TCProtocol`) give `CountLE` and `Alternating`.
* **No padding step** (LC C14 step 5): `schedule_exists` takes any `m ≥ q` directly, because
  `fitTreeOpt` fits `(AB)^m` for every `m ≥ q` (`TCFitTreeMap`).
* **Hypotheses.**  `[NeZero D]` (a dummy data level for halted branches, `compileTree`),
  `[Nonempty In]` (base points of `post`), `[Nonempty Out]` for fitted trees (as
  `fitTreeOpt`), and `1 ≤ MA ≤ MB` for the pattern (as `fitsWord_pattern`).  All hold for
  `In = Out = Fin 2 × Fin D`.  `exists_protocol` takes the tree explicitly (as
  `fitsWord_pattern`), LApp's version implicitly.
* **Exact lists** ([S3]: pad the lists to `βN` and `bN` calls) are `exists_protocol_counts`;
  the two-list interface `Prop`s use `CountLE` (master plan 3.3), for which
  `exists_protocol_countLE` and `CountLE.mono` suffice.
* **`errLE_relabel`** combines `TCProtocol`'s `CountLE.relabel` and `ErrLE.relabel`
  (`errLE_relabel_iff`); `exists_protocol_errLE_relabel` is the tree-level form (the larger box
  first, [S5]).

## Contents

* `Protocol.Implements` with `Implements.channel_eq`, `Implements.error_eq`,
  `Implements.errLE`, `Implements.simulationError_le`; `Protocol.L_eq_of_word`.
* `compileProtocol σ T` (word-following trees) and `fitProtocol σ T` (fitted trees, any
  memory), with their words and `Implements`.
* **`compile_of_follows`**, `compile_of_fits`, **`schedule_exists`** (`(AB)^m`, `q ≤ m`),
  **`exists_protocol`** (`pattern MA MB ++ pad`), `exists_protocol_counts`,
  `exists_protocol_countLE`.
* **`errLE_of_tree`**, **`errLE_relabel`**, `schedule_errLE`, `exists_protocol_errLE`,
  `exists_protocol_errLE_relabel`.

## Use by later modules

* `LCPairs` (LC C14, C47, C57): `schedule_errLE T m hq hT` with `m = max(q, N)` (or any larger
  `m`) turns the tree hypothesis of `PairsBoundStatement` into a protocol with `Alternating m`
  and `ErrLE ε` (example at the end of the file).
* `LAppFixedScore` ([X1]): `schedule_errLE T q le_rfl hT` (no padding), and
  `Implements.error_eq` when the error of a single pair of boxes is needed.
* `LAppSeparateLarge` ([S3]–[S6]): `exists_protocol_errLE` (`CountLE (2MA) (4MB)`, then
  `CountLE.mono` to `(βN, bN)`) for regime 1, and `exists_protocol_errLE_relabel`
  (`CountLE (4MB) (2MA)`, the marked box first) or `errLE_relabel` for regime 2;
  `exists_protocol_counts` for lists of exactly `βN` and `bN` calls.
* `TCInterfaces`: the carrier `Protocol` with `CountLE`, `Alternating` and `ErrLE` (re-exported
  through this import), and `errLE_of_tree` for tree forms of its statements.

## Dependencies

The proofs use `compile_tag` (and through
it `fitTreeOpt_channel`) of `TCCompileTag`/`TCFitTreeMap`, `SeqProtocol.nonempty_mem`, and
`uniformize_prefixChannel`, `blockUnitary_mem_unitaryGroup`,
`embIso_conjTranspose_mul_embIso` of `TCCompileA`.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree` (the root namespace
already has a `Tree`, so that namespace is not opened). -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite.TC

noncomputable section

/-! ### Protocols that implement a tree -/

namespace Protocol

section Implements

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]

/-- **`P.Implements T`**: for all complete Kraus families `A`, `B` on `Fin D` (finite index
types in `Type`), the protocol `P` has the channel of the tree `T` run with the boxes
`A ⊗ 1_M` and `B ⊗ 1_M` (the conclusion of LC `schedule_exists` and LApp
`compile_of_follows`). -/
def Implements (P : Protocol D In Out) {M : Type} [Fintype M] [DecidableEq M] {q : ℕ}
    (T : QTree (Fin D × M) Out q In) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1)
    (hB : ∑ j, (B j)ᴴ * B j = 1),
    P.channel A B hA hB =
      T.channel (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
        (ICO.AllChannelDilation.oracleChannel (M := M) B hB)

theorem Implements.channel_eq {P : Protocol D In Out} {M : Type} [Fintype M] [DecidableEq M]
    {q : ℕ} {T : QTree (Fin D × M) Out q In} (h : P.Implements T) {I J : Type} [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] (A : I → CMatrix (Fin D))
    (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    P.channel A B hA hB =
      T.channel (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
        (ICO.AllChannelDilation.oracleChannel (M := M) B hB) :=
  h A B hA hB

/-- A protocol with schedule `σ` has `σ.length` slots. -/
theorem L_eq_of_word {P : Protocol D In Out} {σ : List Bool} (h : P.word = σ) :
    P.L = σ.length := by
  rw [← h, length_word]

end Implements

section ImplementsError

variable {D : ℕ} [NeZero D] {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {M : Type}
  [Fintype M] [DecidableEq M] {q : ℕ} {T : QTree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)}

/-- A protocol that implements a tree has the tree's simulation error, pair by pair. -/
theorem Implements.error_eq (h : P.Implements T) {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    P.error A B hA hB = simulationError T A B hA hB := by
  rw [Protocol.error_eq, h.channel_eq A B hA hB]
  rfl

/-- The tree hypothesis "error at most `ε` for every pair of channels" gives `ErrLE ε`. -/
theorem Implements.errLE (h : P.Implements T) {ε : ℝ}
    (hT : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1)
      (hB : ∑ j, (B j)ᴴ * B j = 1), simulationError T A B hA hB ≤ ε) :
    P.ErrLE ε := by
  intro I J _ _ _ _ A B hA hB
  rw [h.error_eq A B hA hB]
  exact hT A B hA hB

/-- Conversely, `ErrLE ε` bounds the simulation error of the implemented tree. -/
theorem Implements.simulationError_le (h : P.Implements T) {ε : ℝ} (hP : P.ErrLE ε)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1)
    (hB : ∑ j, (B j)ᴴ * B j = 1) : simulationError T A B hA hB ≤ ε := by
  rw [← h.error_eq A B hA hB]
  exact hP.error_le A B hA hB

end ImplementsError

end Protocol

/-! ### Compiling trees -/

section Compile

variable {D : ℕ} [NeZero D] {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out]
  [DecidableEq Out] {M : Type} [Fintype M] [DecidableEq M]

/-- **The compiled protocol** of a tree for the word `σ`, without fitting: compile
(`compileTree`, module `TCCompileTag`), then make the memory uniform (`uniformize`, module
`TCCompileA`).  If every branch of `T` follows `σ`, it implements `T`
(`compileProtocol_implements`). -/
def compileProtocol [Nonempty In] (σ : List Bool) {q : ℕ} (T : QTree (Fin D × M) Out q In) :
    Protocol D In Out :=
  (compileTree σ T).uniformize

theorem compileProtocol_word [Nonempty In] (σ : List Bool) {q : ℕ}
    (T : QTree (Fin D × M) Out q In) : (compileProtocol σ T).word = σ :=
  SeqProtocol.uniformize_word (compileTree σ T)

theorem compileProtocol_implements [Nonempty In] {σ : List Bool} {q : ℕ}
    {T : QTree (Fin D × M) Out q In} (hT : FollowsWord σ T) :
    (compileProtocol σ T).Implements T := by
  intro I J _ _ _ _ A B hA hB
  exact (SeqProtocol.uniformize_channel (compileTree σ T) A B hA hB).trans
    (compile_tag hT A B hA hB)

/-- **A word-following tree is a fixed-schedule protocol** (LApp `compile_of_follows`, LC
`compile_tag` with C14 step 4): if every branch of `T` calls the boxes in the order of `σ`,
some protocol with schedule `σ` implements `T`. -/
theorem compile_of_follows [Nonempty In] {σ : List Bool} {q : ℕ}
    {T : QTree (Fin D × M) Out q In} (hT : FollowsWord σ T) :
    ∃ P : Protocol D In Out, P.word = σ ∧ P.Implements T :=
  ⟨compileProtocol σ T, compileProtocol_word σ T, compileProtocol_implements hT⟩

/-- **The compiled fitted protocol** of a tree on any memory for the schedule `σ`: fit
(`fitTreeOpt`, module `TCFitTreeMap`), compile (`compileTree`), make the memory uniform
(`uniformize`).  If `T` fits `σ`, it implements `T` (`fitProtocol_implements`). -/
def fitProtocol [Nonempty In] [Nonempty Out] (σ : List Bool) {q : ℕ}
    (T : QTree (Fin D × M) Out q In) : Protocol D In Out :=
  (compileFit σ T).uniformize

theorem fitProtocol_word [Nonempty In] [Nonempty Out] (σ : List Bool) {q : ℕ}
    (T : QTree (Fin D × M) Out q In) : (fitProtocol σ T).word = σ :=
  SeqProtocol.uniformize_word (compileFit σ T)

theorem fitProtocol_implements [Nonempty In] [Nonempty Out] {σ : List Bool} {q : ℕ}
    {T : QTree (Fin D × M) Out q In} (hT : FitsWord σ T) : (fitProtocol σ T).Implements T := by
  intro I J _ _ _ _ A B hA hB
  exact (SeqProtocol.uniformize_channel (compileFit σ T) A B hA hB).trans
    (compileFit_channel hT A B hA hB)

/-- **A tree that fits a schedule is a protocol with that schedule**: if every path word of `T`
is a sublist of `σ`, some protocol with schedule `σ` implements `T`. -/
theorem compile_of_fits [Nonempty In] [Nonempty Out] {σ : List Bool} {q : ℕ}
    {T : QTree (Fin D × M) Out q In} (hT : FitsWord σ T) :
    ∃ P : Protocol D In Out, P.word = σ ∧ P.Implements T :=
  ⟨fitProtocol σ T, fitProtocol_word σ T, fitProtocol_implements hT⟩

/-- **Theorem 2's schedule** (LC `schedule_exists`, C14; `intro.tex`: `q` adaptive calls become
`q` rounds of `A` then `B`): a tree of budget `q ≤ m` is implemented by an alternating protocol
`(AB)^m`. -/
theorem schedule_exists [Nonempty In] [Nonempty Out] {q : ℕ} (T : QTree (Fin D × M) Out q In)
    (m : ℕ) (hq : q ≤ m) : ∃ P : Protocol D In Out, P.Alternating m ∧ P.Implements T := by
  obtain ⟨P, hw, hP⟩ := compile_of_fits (fitsWord_alternatingWord T hq)
  exact ⟨P, P.alternating_of_word hw (alternatingWord_length m) (alternatingWord_getElem m), hP⟩

/-- **Theorem 6's schedule** (LApp `exists_protocol`, [S1]; `unequal.tex`): a tree with at
most `MA` calls to `A` and at most `MB` calls to `B` on each path (`1 ≤ MA ≤ MB`) is
implemented by a protocol with schedule `(A B^⌈MB/MA⌉)^{2MA}` followed by any padding word. -/
theorem exists_protocol [Nonempty In] [Nonempty Out] {q : ℕ} (T : QTree (Fin D × M) Out q In)
    {MA MB : ℕ} (hA : boxCalls false T ≤ MA) (hB : boxCalls true T ≤ MB) (h1 : 1 ≤ MA)
    (hle : MA ≤ MB) (pad : List Bool) :
    ∃ P : Protocol D In Out, P.word = pattern MA MB ++ pad ∧ P.Implements T :=
  compile_of_fits (fitsWord_pattern T hA hB h1 hle pad)

/-- **Lists of exactly `mA` and `mB` calls** ([S3]: the lists are padded to `βN` and `bN`
calls): under the hypotheses of `exists_protocol`, for `2MA ≤ mA` and `4MB ≤ mB` some protocol
with exactly `mA` slots of box `A` and `mB` slots of box `B` implements the tree. -/
theorem exists_protocol_counts [Nonempty In] [Nonempty Out] {q : ℕ}
    (T : QTree (Fin D × M) Out q In) {MA MB : ℕ} (hA : boxCalls false T ≤ MA)
    (hB : boxCalls true T ≤ MB) (h1 : 1 ≤ MA) (hle : MA ≤ MB) {mA mB : ℕ} (hmA : 2 * MA ≤ mA)
    (hmB : 4 * MB ≤ mB) :
    ∃ P : Protocol D In Out, P.countA = mA ∧ P.countB = mB ∧ P.Implements T := by
  have hk : (pattern MA MB).count true ≤ 4 * MB := pattern_count_true hle
  obtain ⟨P, hw, hP⟩ := exists_protocol T hA hB h1 hle
    (List.replicate (mA - 2 * MA) false ++
      List.replicate (mB - (pattern MA MB).count true) true)
  have e1 : (List.replicate (mB - (pattern MA MB).count true) true).count false = 0 := by
    simp [List.count_replicate]
  have e2 : (List.replicate (mA - 2 * MA) false).count true = 0 := by
    simp [List.count_replicate]
  refine ⟨P, ?_, ?_, hP⟩
  · show P.slots false = mA
    rw [P.slots_of_word hw false, List.count_append, List.count_append, pattern_count_false,
      List.count_replicate_self, e1]
    omega
  · show P.slots true = mB
    rw [P.slots_of_word hw true, List.count_append, List.count_append, e2,
      List.count_replicate_self]
    omega

/-- **Two lists** (master plan 3.3): under the hypotheses of `exists_protocol`, a protocol with
at most `2MA` slots of box `A` and at most `4MB` slots of box `B` implements the tree. -/
theorem exists_protocol_countLE [Nonempty In] [Nonempty Out] {q : ℕ}
    (T : QTree (Fin D × M) Out q In) {MA MB : ℕ} (hA : boxCalls false T ≤ MA)
    (hB : boxCalls true T ≤ MB) (h1 : 1 ≤ MA) (hle : MA ≤ MB) :
    ∃ P : Protocol D In Out, P.CountLE (2 * MA) (4 * MB) ∧ P.Implements T := by
  obtain ⟨P, hcA, hcB, hP⟩ := exists_protocol_counts T hA hB h1 hle le_rfl le_rfl
  exact ⟨P, ⟨hcA.le, hcB.le⟩, hP⟩

end Compile

/-! ### Errors: from trees to `ErrLE` -/

section Errors

variable {D : ℕ} [NeZero D] {M : Type} [Fintype M] [DecidableEq M] {q : ℕ}

/-- **The error hypothesis of a tree transfers to the protocol** (LC `errLE_of_tree`): if `T`
has simulation error at most `ε` for every pair of complete Kraus families (the hypothesis of
`FixedErrorStatement`, `PairsBoundStatement`) and `P` implements `T`, then `P.ErrLE ε`. -/
theorem errLE_of_tree {T : QTree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)} {ε : ℝ}
    (hT : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1)
      (hB : ∑ j, (B j)ᴴ * B j = 1), simulationError T A B hA hB ≤ ε)
    {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (hP : P.Implements T) : P.ErrLE ε :=
  hP.errLE hT

/-- **`errLE_relabel`** (master plan row `TCCompile`; LApp `simulationError_swapBoxes`, [S5]):
relabelling the boxes exchanges the two lists and keeps `ErrLE` (`CountLE.relabel` and
`ErrLE.relabel` of `TCProtocol`). -/
theorem errLE_relabel {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {mA mB : ℕ} {ε : ℝ}
    (hc : P.CountLE mA mB) (hε : P.ErrLE ε) : P.relabel.CountLE mB mA ∧ P.relabel.ErrLE ε :=
  ⟨hc.relabel, hε.relabel⟩

/-- **Theorem 2's protocols** (LC C14, C47, C57): a tree of budget `q ≤ m` with error at most
`ε` for every pair of channels gives an alternating protocol `(AB)^m` with `ErrLE ε`. -/
theorem schedule_errLE (T : QTree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)) (m : ℕ)
    (hq : q ≤ m) {ε : ℝ}
    (hT : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1)
      (hB : ∑ j, (B j)ᴴ * B j = 1), simulationError T A B hA hB ≤ ε) :
    ∃ P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D), P.Alternating m ∧ P.ErrLE ε := by
  obtain ⟨P, hP, hI⟩ := schedule_exists T m hq
  exact ⟨P, hP, errLE_of_tree hT hI⟩

/-- **Theorem 6's protocols** ([S3], [S4]): a tree with at most `MA` calls to `A` and `MB`
calls to `B` on each path (`1 ≤ MA ≤ MB`) and error at most `ε` for every pair of channels
gives a protocol with `CountLE (2MA) (4MB)` and `ErrLE ε`. -/
theorem exists_protocol_errLE (T : QTree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D))
    {MA MB : ℕ} (hA : boxCalls false T ≤ MA) (hB : boxCalls true T ≤ MB) (h1 : 1 ≤ MA)
    (hle : MA ≤ MB) {ε : ℝ}
    (hT : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1)
      (hB : ∑ j, (B j)ᴴ * B j = 1), simulationError T A B hA hB ≤ ε) :
    ∃ P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D), P.CountLE (2 * MA) (4 * MB) ∧
      P.ErrLE ε := by
  obtain ⟨P, hc, hI⟩ := exists_protocol_countLE T hA hB h1 hle
  exact ⟨P, hc, errLE_of_tree hT hI⟩

/-- **The larger box first** ([S5]: the larger box is renamed `A`; LApp
`simulationError_swapBoxes`): as `exists_protocol_errLE`, after relabelling the boxes
(`errLE_relabel`), so that box `A` of the protocol has the `4MB` slots. -/
theorem exists_protocol_errLE_relabel
    (T : QTree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)) {MA MB : ℕ}
    (hA : boxCalls false T ≤ MA) (hB : boxCalls true T ≤ MB) (h1 : 1 ≤ MA) (hle : MA ≤ MB)
    {ε : ℝ}
    (hT : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1)
      (hB : ∑ j, (B j)ᴴ * B j = 1), simulationError T A B hA hB ≤ ε) :
    ∃ P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D), P.CountLE (4 * MB) (2 * MA) ∧
      P.ErrLE ε := by
  obtain ⟨P, hc, hε⟩ := exists_protocol_errLE T hA hB h1 hle hT
  exact ⟨P.relabel, errLE_relabel hc hε⟩

end Errors

/-! ### Sanity checks -/

-- The use in `LCPairs`: the tree hypothesis of `PairsBoundStatement` gives an alternating
-- protocol with `ErrLE` (here `m = max q 1`).
example {D : ℕ} [NeZero D] {M : Type} [Fintype M] [DecidableEq M] {q : ℕ}
    (T : QTree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)) (ε : ℝ)
    (hT : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1)
      (hB : ∑ j, (B j)ᴴ * B j = 1), simulationError T A B hA hB ≤ ε) :
    ∃ P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D), P.Alternating (max q 1) ∧ P.ErrLE ε :=
  schedule_errLE T (max q 1) (le_max_left q 1) hT

-- The use in `LAppSeparateLarge`: both orientations of the two lists, then `CountLE.mono`.
example {d : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M] {q : ℕ}
    (T : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)) {MA MB mA mB : ℕ}
    (hA : boxCalls false T ≤ MA) (hB : boxCalls true T ≤ MB) (h1 : 1 ≤ MA) (hle : MA ≤ MB)
    (hmA : 2 * MA ≤ mA) (hmB : 4 * MB ≤ mB) (ε : ℝ)
    (hT : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1)
      (hB : ∑ j, (B j)ᴴ * B j = 1), simulationError T A B hA hB ≤ ε) :
    (∃ P : Protocol d (Fin 2 × Fin d) (Fin 2 × Fin d), P.CountLE mA mB ∧ P.ErrLE ε) ∧
      ∃ P : Protocol d (Fin 2 × Fin d) (Fin 2 × Fin d), P.CountLE mB mA ∧ P.ErrLE ε := by
  obtain ⟨P, hc, hε⟩ := exists_protocol_errLE T hA hB h1 hle hT
  obtain ⟨P', hc', hε'⟩ := exists_protocol_errLE_relabel T hA hB h1 hle hT
  exact ⟨⟨P, hc.mono hmA hmB, hε⟩, ⟨P', hc'.mono hmB hmA, hε'⟩⟩

-- A single pair of boxes: the protocol error is the simulation error of the tree.
example {D : ℕ} [NeZero D] {M : Type} [Fintype M] [DecidableEq M] {q : ℕ}
    (T : QTree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)) {I J : Type} [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] (A : I → CMatrix (Fin D))
    (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ∃ P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D), P.Alternating q ∧
      P.error A B hA hB = simulationError T A B hA hB := by
  obtain ⟨P, hP, hI⟩ := schedule_exists T q le_rfl
  exact ⟨P, hP, hI.error_eq A B hA hB⟩

end

end Indefinite.TC
