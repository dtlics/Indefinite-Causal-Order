import Indefinite.TCCompileTagA

/-!
# Compiling word-following trees into sequential protocols (`TCCompileTag`)

Tier C shared module, wave 3, split for size: the first part `TCCompileTagA` defines the target
`SeqProtocol` (word-indexed sequential isometric protocols) with the constructions `base`,
`cons` and `precompose`; this file adds `controlled`, the compiler `compileTree` and its channel
theorem `compile_tag`, and the fitted versions `compileFit`.  Tier C import: `TCFitTreeMap`
only (through `TCCompileTagA`); ICO: `OraclePadding`, `SequentialPureSemantics`,
`EmbeddingChannels` and, through `TCFitTreeMap`, `C6ChoiceCompiler` (`ControlledIsometry`,
`SequentialIsometry.permutation`, `InstrumentCompression`).  Consumer: `TCCompile`.

**Paper.**  Section 1 (`sections/intro.tex`, `sec:model`): for lower bounds "we can turn `q`
adaptive calls into `q` rounds of `A` then `B`", and "we purify the circuit by saving all
measurement outcomes"; Appendix F (`app:separate`, `sections/unequal.tex`) fits every adaptive
schedule to the blocks `A B^k`.  After the fit (`TCFitTree`, `TCFitTreeMap`) every branch of the
tree calls the boxes in the order of one word `σ`.  This module is the purification step: every
measurement (an instrument node of the tree) becomes an isometry that writes its outcome into
the memory, so the tree becomes a fixed sequence of isometries whose slot `t` calls box `σ t`.

**Plan.**  Tier C outline Part 5.1, row `TCCompileTag` ("`sequential` compile; on a
word-following tree the tag at slot `j` is `σ j`"), and resolution R4 (one compiler for both
schedules); source plans lower-bound outline C14 steps 2–3 and §5.3 `LCScheduleFit`
(`compile_tag`), and lower-bound appendix outline §2.E [S1](5) and §5.2 `LAppEmbedTree`.

## Conventions

* `QTree H O q B` (local notation) is `ICO.BudgetQueryTree.Tree H O q B`; `query false` calls
  box `A`, `query true` box `B`; `T.channel F G` runs `T` with box `A = F` and box `B = G`;
  `Φ.comp Ψ` applies `Ψ` first.
* The boxes are oracles of complete Kraus families on any finite index types,
  `ICO.AllChannelDilation.oracleChannel (M := N) U hU` (the channel `U ⊗ 1_N` on `X × N`), as in
  `TCFitTreeMap`.  A tree on the register `X × M` compiles into a `SeqProtocol X B O σ` with data
  register `X`; slot `t` calls the oracle of `U` (letter `false`) or of `V` (letter `true`) on
  `X × Mem t` (`SeqProtocol.slotOracle`).
* Every `…_channel` lemma is an equality of `Channel`s.

## Deviations from the plans

* **No tags.**  The plans compile with ICO `C6ChoiceCompiler.sequential` (two boxes become one
  tagged oracle on the padded index type `I ⊕ J`) and then prove that on a word-following tree
  the tag before call `j` is `σ j` (LC C14 step 3, `compile_tag`; LApp [S1](5): "a short lemma
  by induction on the fitted tree").  That lemma would have to re-derive the slot-by-slot
  semantics of `sequential`, which goes through `CoincidentBudgetLabels.exactQueries` (labels
  chosen by `Finset.Nonempty.choose`, well-founded padding), `FirstLabelledQuery` cuts and
  controlled re-encodings.  This module takes the plans' fallback instead (LApp [S1](5):
  "generalize `AdaptiveSequentialProtocol.compile` to slot-dependent oracle families"), in a
  direct form: a word-following tree is compiled by structural recursion (`compileTree`) into a
  protocol whose slot `t` calls box `σ t` by construction.  The plans' name `compile_tag` is
  kept for the channel theorem of this compiler: the compiled protocol calls box `σ t` at slot
  `t` and has the channel of the tree.
* **No padding to `I ⊕ J`.**  Slot-dependent boxes make a common index type unnecessary:
  `compile_tag` holds for any complete families `U : I → CMatrix X` and `V : J → CMatrix X`.
  `TCProtocol` pads internally, and its `stepChannel_of_false`/`_true` turn a padded slot back
  into the plain oracle, which is `slotOracle_of_false`/`_true` here.
* **Target type.**  `SeqProtocol X In Out σ` (word in the type, memories `Mem : ℕ → Type`
  indexed by slot, isometries `mid t : X × Mem t → X × Mem (t + 1)`) replaces ICO's
  `SequentialIsometry.Protocol`; `TCProtocol.Protocol` (uniform memory, unitary `mid`) cannot be
  imported here.  Making the memory uniform and the `mid`s unitary (LC C14 step 4,
  `LinearIsometry.extend`) is `TCCompile`'s part, as the master plan's `TCCompile` row says.
* **Base point.**  `compileTree` needs `[Nonempty X]`: a halted branch prepares the unused data
  register in a fixed `|x₀⟩` (`base`).  `TCCompile` has `X = Fin D` with `[NeZero D]`.
* **Junk branches.**  `compileTree` is total: a `query` against the empty word drops the query,
  and a `stop` against a nonempty word compiles to `base σ Φ`.  Nothing is claimed for them;
  under `FollowsWord σ T` they do not occur (`base_channel` is stated for the empty word).

## Contents

* (`TCCompileTagA`) `SeqProtocol`, `slotOracle`, `prefixChannel`, `postChannel`, `channel`;
  `base`, `cons`, `precompose` with `base_channel`, `cons_channel`, `precompose_channel`.
* `SeqProtocol.controlled P`: the protocols `P l` (`l : L`) run coherently on the blocks of
  `Σ l, C` (ICO `ControlledIsometry.controlled`); `controlled_prefixChannel_block`,
  `controlled_channel` (the channel is `ρ ↦ ∑ l, (P l).channel (ρ_{ll})`).
* `SeqProtocol.instStack`: the operators of an instrument stacked into one isometry
  `B → Σ l, C` (the purification of a measurement); `instStack_isometry`, `instStack_block`,
  `controlled_instStack_channel` (the compiled `Tree.node`).
* `compileQuery`, `compileTree` with the equations `compileTree_stop`, `compileTree_query`,
  `compileTree_node`, `compileQuery_nil`, `compileQuery_cons`.
* **`compile_tag`**: under `FollowsWord σ T`, the compiled protocol has the channel of `T`.
* `compileFit σ T := compileTree σ (fitTreeOpt σ T)` (any memory) with `compileFit_channel`
  (`FitsWord σ T`), `compileFit_channel_alternatingWord` (`q ≤ m`) and
  `compileFit_channel_pattern` (`pattern MA MB ++ pad`).

## Use by later modules

* `TCCompile`, `compile_of_follows`: `compileTree σ T` and `compile_tag hT`; then build a
  `Protocol D In Out` from `P : SeqProtocol (Fin D) In Out σ` (LC C14 step 4): `L = σ.length`,
  `pattern j = σ[j]`, `Mem' = Σ t : Fin (σ.length + 1), P.Mem t`; the embeddings
  `E_t = 1_{Fin D} ⊗ ι_t` (ICO `MemoryEmbedding.queryEmbedding`, which commutes with every
  oracle: `queryEmbedding_commutes`); `pre' = E_0 * P.pre`; `mid j` a unitary with
  `mid j * E_j = E_{j+1} * P.mid j` (`LinearIsometry.extend`, equal codimensions); `post'` an
  isometry with `dil(post') (E_L ρ E_Lᴴ) = P.postChannel ρ`, e.g. a Stinespring isometry of
  `P.postChannel` after a retraction of `E_L` (ICO `queryRetraction`, base points from
  `nonempty_mem`).  The channel equality follows by induction on `t` with `prefixChannel_succ`,
  `slotOracle_of_false`/`_true` and `TCProtocol`'s `prefixChannel_succ`,
  `stepChannel_of_false`/`_true`.
* `schedule_exists`: `compileFit (alternatingWord m) T`, `compileFit_channel_alternatingWord`,
  `alternatingWord_length`, `alternatingWord_getElem`.
* `exists_protocol`: `compileFit (pattern MA MB ++ pad) T`, `compileFit_channel_pattern`.

## Proof route

* `prefixChannel_cons`: induction on `t`; `t = 0`: `isometryChannel 1` is the identity
  (`isometryChannel_apply`, `conjTranspose_one`); step: `slotOracle_cons_succ`,
  `TCTreeOpsAux.comp_assoc`.  `cons_channel`: `channel_def`, `prefixChannel_cons`; the
  `postChannel` of `cons b P` is that of `P` (`rfl`).
* `precompose_prefixChannel`: induction on `t`, `isometryChannel_apply`,
  `Matrix.conjTranspose_mul`, `Matrix.mul_assoc`.
* `base_channel`: `channel_ext`; `postChannel_map` and ICO `SequentialIsometry.erasedKraus_apply`
  give `partialTraceB (post * ρ * postᴴ)`, then `ClassicalDilation.channelIsometry_output`,
  `OraclePadding.discard_apply`, `tensorVector_sandwich`, `partialTraceA_kronecker` and
  `trace (rankOneMatrix (basisVector x₀)) = 1`.
* `controlled_prefixChannel_block`: induction on `t`; `t = 0`: `isometryChannel_apply`,
  `ControlledIsometry.controlled_sandwich_block`; step: `Matrix.mul_assoc`,
  `SequentialIsometry.permutation_sandwich`, `controlled_sandwich_block`, and the block form of
  the oracle (`(oracleMap U Y)` restricted to the block `l` is `oracleMap U` of the restriction;
  ICO's `SequentialIsometry.controlled_oracle_block` is the same computation).
* `controlled_channel`: `channel_def`, `postChannel_map`, `erasedKraus_apply`,
  `permutation_sandwich`, `controlled_erasure`, `controlled_prefixChannel_block`.
* `instStack_isometry`, `instStack_block`: entrywise, `Fintype.sum_sigma`, `Instrument.complete`
  (as ICO `SequentialIsometry.instrumentStack_isometry`).
* `controlled_instStack_channel`: `channel_ext`, `precompose_channel`, `controlled_channel`,
  `instStack_block`, `InstrumentCompression.adaptiveMap_apply`.
* `compile_tag`: induction on `hT`.  `stop`: `compileTree_stop`, `base_channel`.  `query`:
  `compileTree_query`, `compileQuery_cons`, `cons_channel`, the induction hypothesis
  (`Tree.channel` of a query is `rfl`, `TCTreeOps.tree_query_channel`).  `node`:
  `compileTree_node`, `controlled_instStack_channel`, `tree_node_channel` and the induction
  hypotheses under `adaptiveChannel`.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder
open Matrix QIT

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree` (the root namespace
already has a `Tree`, so that namespace is not opened). -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite.TC

noncomputable section

namespace TCCompileTagAux

/-- Restricting an oracle map on a sigma-indexed memory to a single label `l` is the oracle map on
the `l`-th memory applied to that block. -/
theorem oracleMap_submatrix_sigma {X L K : Type} [Fintype X] [DecidableEq X]
    [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K]
    {Ms : L → Type} [∀ l, Fintype (Ms l)] [∀ l, DecidableEq (Ms l)]
    (U : K → CMatrix X) (Y : CMatrix (X × Σ l, Ms l)) (l : L) :
    (ICO.AllChannelDilation.oracleMap U Y).submatrix
        (fun p : X × Ms l => (p.1, Sigma.mk l p.2))
        (fun p : X × Ms l => (p.1, Sigma.mk l p.2)) =
      ICO.AllChannelDilation.oracleMap U
        (Y.submatrix (fun p : X × Ms l => (p.1, Sigma.mk l p.2))
          (fun p : X × Ms l => (p.1, Sigma.mk l p.2))) := by
  ext x y
  simp only [Matrix.submatrix_apply, ICO.OracleLift.oracleMap_lift, ICO.OracleLift.liftMap,
    LinearMap.coe_mk, AddHom.coe_mk]

/-- Restricting a slot oracle on a sigma-indexed memory to a single label `l` is the slot oracle on
the `l`-th memory applied to that block. -/
theorem slotOracle_submatrix_sigma {X L I J : Type} [Fintype X] [DecidableEq X]
    [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {Ms : L → Type} [∀ l, Fintype (Ms l)] [∀ l, DecidableEq (Ms l)]
    (w : List Bool) (t : ℕ) (U : I → CMatrix X) (V : J → CMatrix X)
    (hU : ∑ i, (U i)ᴴ * U i = 1) (hV : ∑ j, (V j)ᴴ * V j = 1)
    (Y : CMatrix (X × Σ l, Ms l)) (l : L) :
    ((SeqProtocol.slotOracle w t (Σ l, Ms l) U V hU hV).map Y).submatrix
        (fun p : X × Ms l => (p.1, Sigma.mk l p.2))
        (fun p : X × Ms l => (p.1, Sigma.mk l p.2)) =
      (SeqProtocol.slotOracle w t (Ms l) U V hU hV).map
        (Y.submatrix (fun p : X × Ms l => (p.1, Sigma.mk l p.2))
          (fun p : X × Ms l => (p.1, Sigma.mk l p.2))) := by
  unfold SeqProtocol.slotOracle
  split_ifs
  · exact oracleMap_submatrix_sigma V Y l
  · exact oracleMap_submatrix_sigma U Y l

/-- Conjugating by the distribution permutation `X × Σ l, Ms l ≃ Σ l, X × Ms l` and taking the
`l`-th sigma block extracts the `(x, ⟨l, m⟩)` submatrix. -/
theorem distrib_perm_submatrix {X L : Type} [Fintype X] [DecidableEq X]
    [Fintype L] [DecidableEq L] {Ms : L → Type} [∀ l, Fintype (Ms l)] [∀ l, DecidableEq (Ms l)]
    (Y : CMatrix (X × Σ l, Ms l)) (l : L) :
    (ICO.SequentialIsometry.permutation (ICO.ControlledIsometry.distrib X Ms) * Y *
        (ICO.SequentialIsometry.permutation (ICO.ControlledIsometry.distrib X Ms))ᴴ).submatrix
        (Sigma.mk l) (Sigma.mk l) =
      Y.submatrix (fun p : X × Ms l => (p.1, Sigma.mk l p.2))
        (fun p : X × Ms l => (p.1, Sigma.mk l p.2)) := by
  rw [ICO.SequentialIsometry.permutation_sandwich]
  ext p q
  rfl

/-- Sandwiching by a product of matrices splits into nested sandwiches. -/
theorem mul_sandwich {a b c : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Matrix c b ℂ) (B : Matrix b a ℂ) (Y : CMatrix a) :
    (A * B) * Y * (A * B)ᴴ = A * (B * Y * Bᴴ) * Aᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

end TCCompileTagAux

namespace SeqProtocol

variable {X Out : Type} [Fintype X] [DecidableEq X] [Fintype Out] [DecidableEq Out]
  {σ : List Bool} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-! ### Controlled protocols -/

section Controlled

variable {L C : Type} [Fintype L] [DecidableEq L] [Fintype C] [DecidableEq C]

/-- **The protocols `P l` run coherently on the blocks `l` of `Σ l, C`** (ICO
`SequentialIsometry.Protocol.controlled` for word-indexed protocols): the memory and the junk
keep the label, `Mem t = Σ l, (P l).Mem t`; `pre`, `mid t` and `post` are block diagonal
(`ControlledIsometry.controlled`), after the permutation `X × Σ l, _ ≃ Σ l, X × _`
(`ControlledIsometry.distrib`) for `mid t` and `post`.  Since the junk keeps the label, the
channel forgets the coherences between blocks (`controlled_channel`). -/
def controlled (P : L → SeqProtocol X C Out σ) : SeqProtocol X (Σ _ : L, C) Out σ where
  Mem t := Σ l, (P l).Mem t
  fintypeMem t := inferInstanceAs (Fintype (Σ l, (P l).Mem t))
  decEqMem t := inferInstanceAs (DecidableEq (Σ l, (P l).Mem t))
  Junk := Σ l, (P l).Junk
  fintypeJunk := inferInstanceAs (Fintype (Σ l, (P l).Junk))
  decEqJunk := inferInstanceAs (DecidableEq (Σ l, (P l).Junk))
  pre := ICO.ControlledIsometry.controlled (Q := X) (B := fun _ : L => C)
    (E := fun l => (P l).Mem 0) (fun l => (P l).pre)
  pre_iso := ICO.ControlledIsometry.controlled_isometry (fun l => (P l).pre)
    fun l => (P l).pre_iso
  mid t := ICO.ControlledIsometry.controlled (Q := X) (B := fun l => X × (P l).Mem t)
      (E := fun l => (P l).Mem (t + 1)) (fun l => (P l).mid t) *
    ICO.SequentialIsometry.permutation (ICO.ControlledIsometry.distrib X fun l => (P l).Mem t)
  mid_iso t := TCCompileTagAux.isometry_mul
    (ICO.ControlledIsometry.controlled_isometry (fun l => (P l).mid t) fun l => (P l).mid_iso t)
    (ICO.SequentialIsometry.permutation_isometry _)
  post := ICO.ControlledIsometry.controlled (Q := Out) (B := fun l => X × (P l).Mem σ.length)
      (E := fun l => (P l).Junk) (fun l => (P l).post) *
    ICO.SequentialIsometry.permutation
      (ICO.ControlledIsometry.distrib X fun l => (P l).Mem σ.length)
  post_iso := TCCompileTagAux.isometry_mul
    (ICO.ControlledIsometry.controlled_isometry (fun l => (P l).post) fun l => (P l).post_iso)
    (ICO.SequentialIsometry.permutation_isometry _)

/-- The block `l` of the circuit of `controlled P` before slot `t` is the circuit of `P l` on
the block `l` of the input. -/
theorem controlled_prefixChannel_block (P : L → SeqProtocol X C Out σ) (U : I → CMatrix X)
    (V : J → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1) (hV : ∑ j, (V j)ᴴ * V j = 1) (t : ℕ)
    (ρ : CMatrix (Σ _ : L, C)) (l : L) :
    Matrix.submatrix (((controlled P).prefixChannel U V hU hV t).map ρ)
        (fun p : X × (P l).Mem t => (p.1, Sigma.mk l p.2))
        (fun p : X × (P l).Mem t => (p.1, Sigma.mk l p.2)) =
      ((P l).prefixChannel U V hU hV t).map
        (ρ.submatrix (Sigma.mk (β := fun _ : L => C) l) (Sigma.mk (β := fun _ : L => C) l)) := by
  induction t with
  | zero =>
    ext x y
    rw [Matrix.submatrix_apply, prefixChannel_zero, prefixChannel_zero,
      ICO.ClassicalDilation.isometryChannel_apply, ICO.ClassicalDilation.isometryChannel_apply]
    exact ICO.ControlledIsometry.controlled_sandwich_block (fun l => (P l).pre) ρ l x.1 y.1 x.2 y.2
  | succ t ih =>
    ext x y
    rw [Matrix.submatrix_apply, prefixChannel_succ, prefixChannel_succ]
    change ((ICO.ClassicalDilation.isometryChannel ((controlled P).mid t)
        ((controlled P).mid_iso t)).map
        ((slotOracle σ t ((controlled P).Mem t) U V hU hV).map
          (((controlled P).prefixChannel U V hU hV t).map ρ))) (x.1, Sigma.mk l x.2)
        (y.1, Sigma.mk l y.2) =
      ((ICO.ClassicalDilation.isometryChannel ((P l).mid t) ((P l).mid_iso t)).map
        ((slotOracle σ t ((P l).Mem t) U V hU hV).map
          (((P l).prefixChannel U V hU hV t).map
            (ρ.submatrix (Sigma.mk (β := fun _ : L => C) l)
              (Sigma.mk (β := fun _ : L => C) l))))) x y
    rw [ICO.ClassicalDilation.isometryChannel_apply, ICO.ClassicalDilation.isometryChannel_apply]
    let Y : CMatrix (X × Σ l, (P l).Mem t) :=
      (slotOracle σ t (Σ l, (P l).Mem t) U V hU hV).map
        (((controlled P).prefixChannel U V hU hV t).map ρ)
    let W := ICO.ControlledIsometry.controlled (Q := X)
      (B := fun l => X × (P l).Mem t) (E := fun l => (P l).Mem (t + 1)) (fun l => (P l).mid t)
    let perm := ICO.SequentialIsometry.permutation
      (ICO.ControlledIsometry.distrib X fun l => (P l).Mem t)
    change ((W * perm) * Y * (W * perm)ᴴ) (x.1, Sigma.mk l x.2) (y.1, Sigma.mk l y.2) = _
    rw [TCCompileTagAux.mul_sandwich]
    dsimp only [W]
    rw [ICO.ControlledIsometry.controlled_sandwich_block]
    dsimp only [perm]
    rw [TCCompileTagAux.distrib_perm_submatrix]
    have hY : Y.submatrix (fun p : X × (P l).Mem t => (p.1, Sigma.mk l p.2))
          (fun p : X × (P l).Mem t => (p.1, Sigma.mk l p.2)) =
        (slotOracle σ t ((P l).Mem t) U V hU hV).map
          (((P l).prefixChannel U V hU hV t).map
            (ρ.submatrix (Sigma.mk (β := fun _ : L => C) l)
              (Sigma.mk (β := fun _ : L => C) l))) := by
      dsimp only [Y]
      rw [TCCompileTagAux.slotOracle_submatrix_sigma]
      exact congrArg (slotOracle σ t ((P l).Mem t) U V hU hV).map ih
    rw [hY]

/-- **The channel of `controlled P`**: each block `ρ_{ll}` of the input goes through `P l`, and
the outputs are added. -/
theorem controlled_channel (P : L → SeqProtocol X C Out σ) (U : I → CMatrix X)
    (V : J → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1) (hV : ∑ j, (V j)ᴴ * V j = 1)
    (ρ : CMatrix (Σ _ : L, C)) :
    ((controlled P).channel U V hU hV).map ρ =
      ∑ l, ((P l).channel U V hU hV).map
        (ρ.submatrix (Sigma.mk (β := fun _ : L => C) l) (Sigma.mk (β := fun _ : L => C) l)) := by
  rw [channel_def]
  change (controlled P).postChannel.map (((controlled P).prefixChannel U V hU hV σ.length).map ρ) = _
  rw [postChannel_map, ICO.SequentialIsometry.erasedKraus_apply]
  let Y : CMatrix (X × Σ l, (P l).Mem σ.length) :=
    ((controlled P).prefixChannel U V hU hV σ.length).map ρ
  let W := ICO.ControlledIsometry.controlled (Q := Out)
    (B := fun l => X × (P l).Mem σ.length) (E := fun l => (P l).Junk) (fun l => (P l).post)
  let perm := ICO.SequentialIsometry.permutation
    (ICO.ControlledIsometry.distrib X fun l => (P l).Mem σ.length)
  change partialTraceB ((W * perm) * Y * (W * perm)ᴴ) = _
  rw [TCCompileTagAux.mul_sandwich]
  dsimp only [W]
  rw [ICO.ControlledIsometry.controlled_erasure]
  apply Finset.sum_congr rfl
  intro l _
  dsimp only [perm]
  rw [TCCompileTagAux.distrib_perm_submatrix, channel_def]
  change partialTraceB ((P l).post * _ * ((P l).post)ᴴ) =
    (P l).postChannel.map (((P l).prefixChannel U V hU hV σ.length).map _)
  rw [postChannel_map, ICO.SequentialIsometry.erasedKraus_apply]
  exact congrArg (fun Z => partialTraceB ((P l).post * Z * ((P l).post)ᴴ))
    (controlled_prefixChannel_block P U V hU hV σ.length ρ l)

end Controlled

/-! ### Purified instruments -/

section Instrument

variable {B C L : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype L]
  [DecidableEq L]

/-- The operators of an instrument stacked into one isometry `B → Σ l, C` (the label is kept:
"saving the measurement outcome").  This is ICO `SequentialIsometry.instrumentStack` (whose
output is `A × Σ l, M` for an instrument with output `A × M`) for any output type `C`. -/
def instStack (Ins : ICO.InstrumentCompression.Instrument B C L) : Matrix (Σ _ : L, C) B ℂ :=
  Matrix.of fun p b => Ins.op p.1 p.2 b

theorem instStack_isometry (Ins : ICO.InstrumentCompression.Instrument B C L) :
    (instStack Ins)ᴴ * instStack Ins = 1 := by
  ext b₁ b₂
  have h := congrFun (congrFun Ins.complete b₁) b₂
  simpa only [instStack, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.sum_apply, Fintype.sum_sigma] using h

/-- The block `l` of the stacked instrument applied to `ρ` is the branch `l`. -/
theorem instStack_block (Ins : ICO.InstrumentCompression.Instrument B C L) (ρ : CMatrix B)
    (l : L) :
    (instStack Ins * ρ * (instStack Ins)ᴴ).submatrix (Sigma.mk l) (Sigma.mk l) =
      Ins.op l * ρ * (Ins.op l)ᴴ := by
  ext c₁ c₂
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, instStack,
    Matrix.of_apply]

/-- **The compiled instrument node**: the stacked instrument followed by the protocols `P l`
on the blocks is the adaptive channel of the instrument with the branches `(P l).channel`. -/
theorem controlled_instStack_channel (Ins : ICO.InstrumentCompression.Instrument B C L)
    (P : L → SeqProtocol X C Out σ) (U : I → CMatrix X) (V : J → CMatrix X)
    (hU : ∑ i, (U i)ᴴ * U i = 1) (hV : ∑ j, (V j)ᴴ * V j = 1) :
    ((controlled P).precompose (instStack Ins) (instStack_isometry Ins)).channel U V hU hV =
      ICO.InstrumentCompression.adaptiveChannel Ins (fun l => (P l).channel U V hU hV) := by
  rw [precompose_channel]
  apply channel_ext
  refine LinearMap.ext fun ρ => ?_
  change ((controlled P).channel U V hU hV).map
      ((ICO.ClassicalDilation.isometryChannel (instStack Ins) (instStack_isometry Ins)).map ρ) =
    ICO.InstrumentCompression.adaptiveMap Ins (fun l => (P l).channel U V hU hV) ρ
  rw [ICO.ClassicalDilation.isometryChannel_apply, controlled_channel,
    ICO.InstrumentCompression.adaptiveMap_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [instStack_block]

end Instrument

end SeqProtocol

/-! ### Compiling a tree -/

section Compile

variable {X M O : Type} [Fintype X] [DecidableEq X] [Fintype M] [DecidableEq M] [Fintype O]
  [DecidableEq O]

/-- The compiled `Tree.query`: `rest w` is the compiled rest of the tree for the word `w`.  A
query against the empty word is dropped (a junk branch). -/
def compileQuery (rest : (w : List Bool) → SeqProtocol X (X × M) O w) :
    (w : List Bool) → SeqProtocol X (X × M) O w
  | [] => rest []
  | c :: w => SeqProtocol.cons c (rest w)

/-- **The compiled tree** for the word `σ`: a `stop` becomes `base σ`, a `query` becomes one
call in front (`cons`, with the letter of `σ`), and an instrument node becomes the stacked
instrument followed by the compiled branches run coherently (`controlled`, `precompose`).  On a
tree that follows `σ` it has the channel of the tree (`compile_tag`). -/
def compileTree [Nonempty X] (σ : List Bool) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree (X × M) O q B) : SeqProtocol X B O σ := by
  induction T generalizing σ with
  | stop after => exact SeqProtocol.base σ after
  | query _ _ ih => exact compileQuery ih σ
  | node Ins _ ih =>
    exact (SeqProtocol.controlled fun l => ih l σ).precompose (SeqProtocol.instStack Ins)
      (SeqProtocol.instStack_isometry Ins)

section Equations

@[simp] theorem compileQuery_nil (rest : (w : List Bool) → SeqProtocol X (X × M) O w) :
    compileQuery rest [] = rest [] :=
  rfl

@[simp] theorem compileQuery_cons (rest : (w : List Bool) → SeqProtocol X (X × M) O w)
    (c : Bool) (w : List Bool) :
    compileQuery rest (c :: w) = SeqProtocol.cons c (rest w) :=
  rfl

variable [Nonempty X]

@[simp] theorem compileTree_stop (σ : List Bool) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (after : Channel B O) :
    compileTree σ (ICO.BudgetQueryTree.Tree.stop after : QTree (X × M) O q B) =
      SeqProtocol.base σ after :=
  rfl

@[simp] theorem compileTree_query (σ : List Bool) {q : ℕ} (b : Bool)
    (after : QTree (X × M) O q (X × M)) :
    compileTree σ (ICO.BudgetQueryTree.Tree.query b after) =
      compileQuery (fun w => compileTree w after) σ :=
  rfl

@[simp] theorem compileTree_node (σ : List Bool) {q : ℕ} {B C L : Type} [Fintype B] [Fintype C]
    [Fintype L] [DecidableEq B] [DecidableEq C] [DecidableEq L]
    (Ins : ICO.InstrumentCompression.Instrument B C L) (next : L → QTree (X × M) O q C) :
    compileTree σ (ICO.BudgetQueryTree.Tree.node Ins next) =
      (SeqProtocol.controlled fun l => compileTree σ (next l)).precompose
        (SeqProtocol.instStack Ins) (SeqProtocol.instStack_isometry Ins) :=
  rfl

end Equations

/-- **The compiled tree has the channel of the tree** (LC `compile_tag`, LApp
`compile_of_follows`, tag-free form): if every branch of `T` calls the boxes in the order of
`σ`, then `compileTree σ T`, whose slot `t` calls box `σ t`, has the channel of `T`, for all
complete Kraus families `U` (box `A`) and `V` (box `B`). -/
theorem compile_tag [Nonempty X] {σ : List Bool} {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    {T : QTree (X × M) O q B} (hT : FollowsWord σ T) {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (U : I → CMatrix X) (V : J → CMatrix X)
    (hU : ∑ i, (U i)ᴴ * U i = 1) (hV : ∑ j, (V j)ᴴ * V j = 1) :
    (compileTree σ T).channel U V hU hV =
      T.channel (ICO.AllChannelDilation.oracleChannel (M := M) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := M) V hV) := by
  induction hT with
  | stop after =>
    rw [compileTree_stop, SeqProtocol.base_channel, tree_stop_channel]
  | query b _ ih =>
    rw [compileTree_query, compileQuery_cons, SeqProtocol.cons_channel, ih, tree_query_channel]
  | node Ins _ ih =>
    rw [compileTree_node, SeqProtocol.controlled_instStack_channel, tree_node_channel]
    exact congrArg (ICO.InstrumentCompression.adaptiveChannel Ins) (funext ih)

/-! ### Compiling a fitted tree -/

/-- **The compiled fitted tree** of a tree on any memory `M`: fit `T` to the word `σ`
(`fitTreeOpt`, module `TCFitTreeMap`), then compile. -/
def compileFit [Nonempty X] [Nonempty O] (σ : List Bool) {q : ℕ} {B : Type} [Fintype B]
    [DecidableEq B] (T : QTree (X × M) O q B) : SeqProtocol X B O σ :=
  compileTree σ (fitTreeOpt σ T)

theorem compileFit_eq [Nonempty X] [Nonempty O] (σ : List Bool) {q : ℕ} {B : Type} [Fintype B]
    [DecidableEq B] (T : QTree (X × M) O q B) :
    compileFit σ T = compileTree σ (fitTreeOpt σ T) :=
  rfl

/-- **A tree that fits `σ` compiles to a protocol with word `σ` and the channel of the tree**:
`compile_tag` for the fitted tree (`fitTreeOpt_follows`), then `fitTreeOpt_channel`. -/
theorem compileFit_channel [Nonempty X] [Nonempty O] {σ : List Bool} {q : ℕ} {B : Type}
    [Fintype B] [DecidableEq B] {T : QTree (X × M) O q B} (hT : FitsWord σ T)
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (U : I → CMatrix X) (V : J → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1) :
    (compileFit σ T).channel U V hU hV =
      T.channel (ICO.AllChannelDilation.oracleChannel (M := M) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := M) V hV) :=
  (compile_tag (fitTreeOpt_follows σ T) U V hU hV).trans (fitTreeOpt_channel hT U V hU hV)

/-- **Theorem 2's schedule** (LC `schedule_exists`): a tree of budget `q ≤ m` compiles to a
protocol with word `(AB)^m` and the channel of the tree. -/
theorem compileFit_channel_alternatingWord [Nonempty X] [Nonempty O] {m q : ℕ} {B : Type}
    [Fintype B] [DecidableEq B] (T : QTree (X × M) O q B) (hq : q ≤ m)
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (U : I → CMatrix X) (V : J → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1) :
    (compileFit (alternatingWord m) T).channel U V hU hV =
      T.channel (ICO.AllChannelDilation.oracleChannel (M := M) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := M) V hV) :=
  compileFit_channel (fitsWord_alternatingWord T hq) U V hU hV

/-- **Theorem 6's schedule** (LApp `exists_protocol`): a tree with at most `MA` calls to `A`
and at most `MB` calls to `B` on each path compiles to a protocol with word
`(A B^⌈MB/MA⌉)^{2MA}` followed by any padding word, and the channel of the tree. -/
theorem compileFit_channel_pattern [Nonempty X] [Nonempty O] {MA MB q : ℕ} {B : Type}
    [Fintype B] [DecidableEq B] (T : QTree (X × M) O q B)
    (hA : boxCalls false T ≤ MA) (hB : boxCalls true T ≤ MB) (h1 : 1 ≤ MA) (hle : MA ≤ MB)
    (pad : List Bool) {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (U : I → CMatrix X) (V : J → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1) :
    (compileFit (pattern MA MB ++ pad) T).channel U V hU hV =
      T.channel (ICO.AllChannelDilation.oracleChannel (M := M) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := M) V hV) :=
  compileFit_channel (fitsWord_pattern T hA hB h1 hle pad) U V hU hV

end Compile

/-! ### Sanity checks -/

-- Theorem 2's schedule on `D` data levels (the use in `TCCompile.schedule_exists`).
example {D : ℕ} [NeZero D] {M : Type} [Fintype M] [DecidableEq M] {q : ℕ}
    (T : QTree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)) (m : ℕ) (hq : q ≤ m)
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (U : I → CMatrix (Fin D)) (V : J → CMatrix (Fin D)) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1) :
    (compileFit (alternatingWord m) T).channel U V hU hV =
      T.channel (ICO.AllChannelDilation.oracleChannel (M := M) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := M) V hV) :=
  compileFit_channel_alternatingWord T hq U V hU hV

-- The slots of a compiled protocol call the boxes of the word (here `(AB)^m`, slot `2i + 1`).
example {D : ℕ} [NeZero D] {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out]
    [DecidableEq Out] (m i : ℕ) (hi : i < m) (P : SeqProtocol (Fin D) In Out (alternatingWord m))
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (U : I → CMatrix (Fin D)) (V : J → CMatrix (Fin D)) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1) :
    SeqProtocol.slotOracle (alternatingWord m) (2 * i + 1) (P.Mem (2 * i + 1)) U V hU hV =
      ICO.AllChannelDilation.oracleChannel (M := P.Mem (2 * i + 1)) V hV := by
  have ht : 2 * i + 1 < (alternatingWord m).length := by
    rw [alternatingWord_length]; omega
  exact SeqProtocol.slotOracle_of_true ht
    (by rw [alternatingWord_getElem, decide_eq_true_iff]; omega) _ U V hU hV

end

end Indefinite.TC
