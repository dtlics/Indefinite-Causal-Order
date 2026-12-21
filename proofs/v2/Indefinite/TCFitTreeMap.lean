import Indefinite.TCFitTree

/-!
# The fitted tree has the channel of the original tree (`TCFitTreeMap`)

Tier C shared module, wave 2.  It imports `TCFitTree` only (through it `TCTreeOps`,
`TCTreeOpsA`, `TCWordFit`, `TCBase` and ICO `C6ChoiceCompiler`, `AllChannelPadding`,
`AllChannelDilation`, `MemoryEmbedding`).  Its consumer is `TCCompileTag`, then `TCCompile`.

**Paper.**  Section 1 (`sections/intro.tex`, paragraph before the notation): "for lower bounds
we can turn `q` adaptive calls into `q` rounds of `A` then `B` by sending a dummy to the unused
box, or two dummies after halting".  Appendix F (`app:separate`, `sections/unequal.tex`, second
paragraph): "fit every adaptive schedule greedily, filling gaps with dummies".  Both passages use
silently that the fitted circuit implements the same channel: a dummy call parks the data, calls
the box on a fresh `|x₀⟩`, discards the box output and unparks, and for a trace-preserving box
this is the identity (ICO `AllChannelPadding.discarded_oracle_identity`, used through
`TCFitTree.dummyGadget_map`).

**Plan.**  Tier C outline Part 5.1, row `TCFitTreeMap` (`fitTree_channel`: the fitted
tree has the same channel, `discarded_oracle_identity`), and resolution R4 (one tree fit for both
schedules); source plans lower-bound outline C14 steps 1 and 5 and §5.3 `LCFit` (`fit_map`),
and lower-bound appendix outline §2.E [S1](3) and §5.2 `LAppPatternTree` (`fitTree_channel`).  The
proof route is the one recorded in the docstring of `TCFitTree` ("Use by later modules").

## Conventions

As in `TCFitTree`: `QTree H O q B` (local notation) is `ICO.BudgetQueryTree.Tree H O q B`;
`query false` calls box `A` and `query true` box `B`; `T.channel F G` runs `T` with box `A = F`
and box `B = G`; `Φ.comp Ψ` applies `Ψ` first.  The boxes are oracles `U ⊗ id`,
`ICO.AllChannelDilation.oracleChannel (M := N) U hU` on `X × N`, for complete Kraus families
`U : I → CMatrix X` on any finite index type.  The fitted tree `fitTree σ T` runs on
`X × FitMem X M O`, the original tree `T` on `X × M`.  Every `…_channel` lemma is an equality of
`Channel`s, so `rw` with it also works inside `.map`.

## Deviations from the plans (all needed for true statements)

* **Oracle boxes.**  LApp's `fitTree_channel … (A B : Channel)` is false for arbitrary channels:
  a dummy call is the identity only because the box acts trivially on the memory that holds the
  parked data.  The equality is stated for oracle boxes of complete Kraus families on any index
  types, which is what `simulationError`, `ErrLE` and ICO's `sequential_map` (with the padded
  families `PadTwoOracleCircuit.leftFamily U`, `rightFamily V`) use.
* **Fit hypothesis.**  `FitsWord σ T` (`TCFitTree`) replaces LC's `q ≤ m` and LApp's
  `boxCalls ≤ (MA, MB)`; these two cases are `fitTree_channel_alternatingWord` (LC `fit_map`) and
  `fitTree_channel_pattern` (LApp, any padding word).
* **No padding step.**  LC C14 step 5 (append `m − q` pairs of dummy slots) is not needed: a
  branch of `fitTree σ T` that halts early makes one dummy call per remaining letter of `σ`
  (`dummyChain`), so `σ = alternatingWord m` is fitted directly for every `m ≥ q`.
* **Any memory.**  `fitTree` needs `[Nonempty M]` (`TCFitTree`, "Base points").  For a memory
  that may be empty, `fitTreeOpt σ T := fitTree σ (mapMemory Function.Embedding.some T)` first
  moves to `Option M` (`TCTreeOps.mapMemory`: same channel, same budget).  The fit hypothesis
  survives the move (`fitsWord_mapMemory`, from `PathWord.of_mapMemory`: every path word of
  `mapMemory ι T` is a path word of `T`).

## Contents

* Helpers (namespace `TCFitTreeMapAux`): `idChannel_map_apply`, `idChannel_comp`,
  `comp_idChannel`; inversion of path words under `liftOne`, `raise` and ICO `prepend`
  (`pathWord_of_liftOne`, `pathWord_of_raise`, `pathWord_of_prepend`); `graft_prepend` and
  `memGadget_eq_stop` (copies of `TCTreeOps` helpers missing from its published statement
  version).
* `PathWord.of_mapMemory` and `fitsWord_mapMemory`.
* `dummyChain_map`: the dummy calls after halting are the identity.
* `fitQuery_map`: the greedy fit at a pending query acts as that query.
* **`fitTree_channel`**: under `FitsWord σ T`, the trees `fitTree σ T` and `T` have the same
  channel, for all complete Kraus families at both boxes.
* The two schedules: `fitTree_channel_alternatingWord`, `fitTree_channel_pattern`; and
  `simulationError_fitTree`.
* `fitTreeOpt` (any memory) with `fitTreeOpt_eq`, `fitTreeOpt_follows`, `boxCalls_fitTreeOpt_le`,
  `fitTreeOpt_channel`, `fitTreeOpt_channel_alternatingWord`, `fitTreeOpt_channel_pattern` and
  `simulationError_fitTreeOpt`.

## Use by later modules

* `TCCompileTag`: the tree to compile is `fitTreeOpt σ T` (or `fitTree σ T` when `M` is
  nonempty), on the query register `X × FitMem X (Option M) O`.  Every branch follows `σ`
  (`fitTreeOpt_follows`), so ICO's `C6ChoiceCompiler.sequential` adds no padding and the tag at
  slot `j` is `σ j`.  Base points for `sequential`: `a₀ : X`, `m₀ := FitMem.ofOut o₀` (no element
  of `M` is needed) and `o₀ : O`.  The channel of the compiled tree is that of `T`, by ICO
  `sequential_map` and `fitTreeOpt_channel`; the latter holds for any complete families, in
  particular for the padded families on `I ⊕ J`.
* `TCCompile`: `schedule_exists` uses `σ = alternatingWord m` and
  `fitTreeOpt_channel_alternatingWord` (`q ≤ m`); `exists_protocol` uses
  `σ = pattern MA MB ++ pad` and `fitTreeOpt_channel_pattern`.  The protocol length is
  `σ.length` (`alternatingWord_length`, `pattern_length`).
-/

open scoped ComplexOrder MatrixOrder Kronecker List
open Matrix QIT

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree` (the root namespace
already has a `Tree`, so that namespace is not opened). -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite.TC
noncomputable section

/-! ### Helpers -/

namespace TCFitTreeMapAux

section Ident

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem idChannel_map_apply (ρ : CMatrix a) : (Channel.idChannel a).map ρ = ρ := by
  simp [Channel.idChannel, MatrixMap.ofKraus]

/-- The identity channel after `Φ`. -/
theorem idChannel_comp (Φ : Channel a b) : (Channel.idChannel b).comp Φ = Φ := by
  apply channel_ext
  refine LinearMap.ext fun ρ => ?_
  show (Channel.idChannel b).map (Φ.map ρ) = Φ.map ρ
  exact idChannel_map_apply (Φ.map ρ)

/-- The identity channel before `Φ`. -/
theorem comp_idChannel (Φ : Channel a b) : Φ.comp (Channel.idChannel a) = Φ := by
  apply channel_ext
  refine LinearMap.ext fun ρ => ?_
  show Φ.map ((Channel.idChannel a).map ρ) = Φ.map ρ
  rw [idChannel_map_apply]

end Ident

section Paths

variable {H O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]

/-- Raising the budget by one keeps the path words. -/
theorem pathWord_of_liftOne {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    {T : QTree H O q B} {u : List Bool} (h : PathWord (liftOne T) u) : PathWord T u := by
  induction T generalizing u with
  | stop after =>
    rw [liftOne_stop] at h
    cases h
    exact .nil _
  | query b after ih =>
    rw [liftOne_query] at h
    cases h with
    | nil => exact .nil _
    | query _ h' => exact .query b (ih h')
  | node I next ih =>
    rw [liftOne_node] at h
    cases h with
    | nil => exact .nil _
    | node _ l h' => exact .node I l (ih l h')

/-- Raising the budget keeps the path words. -/
theorem pathWord_of_raise (j : ℕ) {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    {T : QTree H O q B} {u : List Bool} (h : PathWord (raise j T) u) : PathWord T u := by
  induction j generalizing u with
  | zero => exact h
  | succ j ih =>
    rw [raise_succ] at h
    exact ih (pathWord_of_liftOne h)

/-- A known channel in front (ICO `prepend`, a node) keeps the path words. -/
theorem pathWord_of_prepend {B C : Type} [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C] {Φ : Channel B C} {q : ℕ} {T : QTree H O q C} {u : List Bool}
    (h : PathWord (ICO.C6ChoiceCompiler.prepend Φ T) u) : PathWord T u := by
  unfold ICO.C6ChoiceCompiler.prepend at h
  cases h with
  | nil => exact .nil _
  | node _ _ h' => exact h'

/-- A known channel in front of a tree, from an empty type, is a node without labels: its only
path word is `[]`.  (Stated for a variable input type `B`: inverting `PathWord` directly at a
node with input `A × M` inside a tree on `A × M'` fails, since `A × M = A × M'` cannot be
solved by dependent elimination.) -/
theorem eq_nil_of_pathWord_prepend {B C : Type} [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C] [IsEmpty B] {Φ : Channel B C} {q : ℕ} {T : QTree H O q C} {u : List Bool}
    (h : PathWord (ICO.C6ChoiceCompiler.prepend Φ T) u) : u = [] := by
  unfold ICO.C6ChoiceCompiler.prepend at h
  cases h with
  | nil => rfl
  | node _ l _ => exact isEmptyElim l.1

/-- `graft` commutes with a known channel in front, definitionally (a copy of the `TCTreeOps`
helper of the same name, which the published statement version of `TCTreeOps` lacks). -/
theorem graft_prepend {X : Type} [Fintype X] [DecidableEq X] {j : ℕ} {B C : Type} [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] (Φ : Channel B C) (t : QTree H X j C) {q : ℕ}
    (cont : QTree H O q X) :
    graft (ICO.C6ChoiceCompiler.prepend Φ t) cont =
      ICO.C6ChoiceCompiler.prepend Φ (graft t cont) :=
  rfl

end Paths

/-- If `A × M` is empty, the call gadget of `mapMemory` is the identity of the empty type (a
copy of the `TCTreeOps` helper of the same name, which the published statement version of
`TCTreeOps` lacks). -/
theorem memGadget_eq_stop {A M M' : Type} [Fintype A] [DecidableEq A] [Fintype M]
    [DecidableEq M] [Fintype M'] [DecidableEq M'] (ι : M ↪ M') (b : Bool)
    (h : ¬ Nonempty (A × M)) :
    memGadget (A := A) ι b = .stop (Channel.idChannel (A × M)) := by
  unfold memGadget
  exact dif_neg h

end TCFitTreeMapAux

/-! ### Path words under a change of memory -/

section Memory

variable {A M M' O : Type} [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M]
  [Fintype M'] [DecidableEq M'] [Fintype O] [DecidableEq O]

/-- **Every path word of `mapMemory ι T` is a path word of `T`.**  Each call of `T` becomes the
gadget `memGadget ι b` (embed, call box `b`, retract), whose path words are `[]` and `[b]`, and
`node`s and `stop`s are kept; a path of the new tree that stops inside a gadget gives a prefix of
a path word of `T`, which is again a path word (path words are prefix-closed).

Route: unfold `mapMemory` (a `subst`) and induct on `T` generalizing `u`.  `stop`: `subst_stop`.
`node`: `subst_node`, then invert `h` (`cases`) and use the induction hypothesis.  `query b after`:
`subst_query` (the gadget `if b then memGadget ι true else memGadget ι false` is
`memGadget ι b`, by `cases b <;> rfl`), then split on `Nonempty (A × M)`.  If nonempty,
`memGadget_eq`, `TCFitTreeMapAux.graft_prepend`, then `TCFitTreeMapAux.pathWord_of_prepend`,
`graft_query`, inversion at the query (`cases`), `graft_stop`,
`TCFitTreeMapAux.pathWord_of_raise` and `pathWord_of_prepend` reduce to the induction hypothesis
on `cont = subst … after`.  If empty, `TCFitTreeMapAux.memGadget_eq_stop` and `graft_stop` give
`raise 1 (prepend id cont)`, a node from the empty type `A × M`: after `pathWord_of_raise`,
`TCFitTreeMapAux.eq_nil_of_pathWord_prepend` (with `IsEmpty (A × M)` from
`not_nonempty_iff`) gives `u = []`.  Do not invert `PathWord` (`cases`) directly at that node:
the equation `A × M = A × M'` defeats dependent elimination.
-/
theorem PathWord.of_mapMemory {ι : M ↪ M'} {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    {T : QTree (A × M) O q B} {u : List Bool} (h : PathWord (mapMemory ι T) u) :
    PathWord T u := by
  unfold mapMemory at h
  induction T generalizing u with
  | stop after =>
    rw [subst_stop] at h
    cases h
    exact .nil _
  | query b after ih =>
    rw [subst_query] at h
    have hg : (if b = true then memGadget (A := A) ι true else memGadget ι false) =
        memGadget ι b := by
      cases b <;> rfl
    rw [hg] at h
    by_cases hne : Nonempty (A × M)
    · rw [memGadget_eq ι b hne, TCFitTreeMapAux.graft_prepend] at h
      have h1 := TCFitTreeMapAux.pathWord_of_prepend h
      rw [graft_query] at h1
      cases h1 with
      | nil => exact .nil _
      | query _ h2 =>
        rw [graft_stop] at h2
        exact .query b (ih (TCFitTreeMapAux.pathWord_of_prepend
          (TCFitTreeMapAux.pathWord_of_raise _ h2)))
    · rw [TCFitTreeMapAux.memGadget_eq_stop ι b hne, graft_stop] at h
      have h1 := TCFitTreeMapAux.pathWord_of_raise _ h
      haveI : IsEmpty (A × M) := not_nonempty_iff.mp hne
      rw [TCFitTreeMapAux.eq_nil_of_pathWord_prepend h1]
      exact .nil _
  | node Ins next ih =>
    rw [subst_node] at h
    cases h with
    | nil => exact .nil _
    | node _ l h' => exact .node Ins l (ih l h')

/-- The fit hypothesis survives a change of memory. -/
theorem fitsWord_mapMemory (ι : M ↪ M') {σ : List Bool} {q : ℕ} {B : Type} [Fintype B]
    [DecidableEq B] {T : QTree (A × M) O q B} (h : FitsWord σ T) :
    FitsWord σ (mapMemory ι T) :=
  fun u hu => h u (PathWord.of_mapMemory hu)

end Memory

/-! ### The fitted tree has the channel of the original tree -/

section Fit

variable {X M O : Type} [Fintype X] [DecidableEq X] [Fintype M] [DecidableEq M] [Fintype O]
  [DecidableEq O]

/-- **The dummy calls after halting are the identity** ("two dummies after halting"), for all
complete Kraus families at both boxes: `dummyChain_cons`, `graft_map` and `dummyGadget_map`. -/
theorem dummyChain_map [Nonempty X] [Nonempty O] (σ : List Bool) {I J : Type} [Fintype I]
    [DecidableEq I] [Fintype J] [DecidableEq J] (U : I → CMatrix X) (V : J → CMatrix X)
    (hU : ∑ i, (U i)ᴴ * U i = 1) (hV : ∑ j, (V j)ᴴ * V j = 1) :
    (dummyChain (X := X) (M := M) (O := O) σ).channel
        (ICO.AllChannelDilation.oracleChannel (M := FitMem X M O) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := FitMem X M O) V hV) =
      Channel.idChannel O := by
  induction σ with
  | nil => rfl
  | cons c σ ih =>
    rw [dummyChain_cons]
    refine (graft_map _ _ _ _).trans ?_
    rw [ih, dummyGadget_map, TCFitTreeMapAux.idChannel_comp]

/-- **The greedy fit at a pending query `b` acts as the query** (`app:separate`: "filling gaps
with dummies"): if every fitted rest `rest σ'` (with `FitsWord σ' after`) has the channel of
`after`, then `fitQuery b rest σ` has the channel of `query b after` (box `b`, then `after`),
whenever `FitsWord σ (query b after)`.

Route: induction on `σ` (generalizing `hσ`).  `[]`: excluded by `FitsWord.not_nil_query`.
`c :: σ` with `c = b`: `fitQuery_cons_self`, `graft_map`, `memGadget_map` (the real call is box
`b` on the original memory), `hrest σ hσ.query_self` and `tree_query_channel`.  `c ≠ b`:
`fitQuery_cons_of_ne`, `graft_map`, `dummyCall_map` (the dummy call is the identity), the
induction hypothesis with `hσ.query_of_ne`, and `TCFitTreeMapAux.comp_idChannel`.  The budget
`(c :: σ).length` agrees with the budget `σ.length + 1` of a `graft` only after unfolding
`List.length`, so use `refine (graft_map _ _ _ _).trans ?_` (elaborated at default
transparency) in place of `rw [graft_map]`, as in `dummyChain_map`.
-/
theorem fitQuery_map [Nonempty X] [Nonempty M] [Nonempty O] (b : Bool) {q : ℕ}
    {after : QTree (X × M) O q (X × M)}
    {rest : (σ : List Bool) → QTree (X × FitMem X M O) O σ.length (X × M)}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (U : I → CMatrix X) (V : J → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1)
    (hrest : ∀ σ', FitsWord σ' after →
      (rest σ').channel (ICO.AllChannelDilation.oracleChannel (M := FitMem X M O) U hU)
          (ICO.AllChannelDilation.oracleChannel (M := FitMem X M O) V hV) =
        after.channel (ICO.AllChannelDilation.oracleChannel (M := M) U hU)
          (ICO.AllChannelDilation.oracleChannel (M := M) V hV))
    {σ : List Bool} (hσ : FitsWord σ (ICO.BudgetQueryTree.Tree.query b after)) :
    (fitQuery b rest σ).channel (ICO.AllChannelDilation.oracleChannel (M := FitMem X M O) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := FitMem X M O) V hV) =
      (ICO.BudgetQueryTree.Tree.query b after).channel
        (ICO.AllChannelDilation.oracleChannel (M := M) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := M) V hV) := by
  induction σ with
  | nil => exact absurd hσ FitsWord.not_nil_query
  | cons c σ ih =>
    by_cases hcb : c = b
    · subst hcb
      rw [fitQuery_cons_self]
      refine (graft_map _ _ _ _).trans ?_
      rw [hrest σ hσ.query_self, memGadget_map, tree_query_channel]
    · rw [fitQuery_cons_of_ne hcb]
      refine (graft_map _ _ _ _).trans ?_
      rw [ih (hσ.query_of_ne hcb), dummyCall_map, TCFitTreeMapAux.comp_idChannel]

/-- **The fitted tree has the channel of the original tree** (LC C14 step 1, LApp [S1](3)): if
every path word of `T` is a sublist of the schedule `σ`, then `fitTree σ T` (memory
`FitMem X M O`, budget `σ.length`, every branch following `σ`) and `T` (memory `M`) have the same
channel, for all complete Kraus families `U`, `V` at the two boxes.

Route (the `TCFitTree` docstring): induction on `T` generalizing `σ`.  `stop after`:
`fitTree_stop`, `tree_prepend_channel`, `dummyChain_map`, `TCFitTreeMapAux.idChannel_comp` and
`tree_stop_channel` (no fit hypothesis is needed).  `query b after`: `fitTree_query` (by `rfl`)
and `fitQuery_map` with `rest := fun σ' => fitTree σ' after`, whose hypothesis `hrest` is the
induction hypothesis.  `node I next`: `fitTree_node`, `tree_node_channel_congr` and the
induction hypothesis with `hT.node l`.
-/
theorem fitTree_channel [Nonempty X] [Nonempty M] [Nonempty O] {σ : List Bool} {q : ℕ}
    {B : Type} [Fintype B] [DecidableEq B] {T : QTree (X × M) O q B} (hT : FitsWord σ T)
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (U : I → CMatrix X) (V : J → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1) :
    (fitTree σ T).channel (ICO.AllChannelDilation.oracleChannel (M := FitMem X M O) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := FitMem X M O) V hV) =
      T.channel (ICO.AllChannelDilation.oracleChannel (M := M) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := M) V hV) := by
  induction T generalizing σ with
  | stop after =>
    rw [fitTree_stop, tree_prepend_channel, dummyChain_map, TCFitTreeMapAux.idChannel_comp,
      tree_stop_channel]
  | query b after ih =>
    rw [fitTree_query]
    exact fitQuery_map b U V hU hV (fun σ' h => ih h) hT
  | node Ins next ih =>
    rw [fitTree_node]
    exact tree_node_channel_congr Ins fun l => ih l (hT.node l)

/-- **Theorem 2's schedule** (`intro.tex`; LC `fit_map`): a tree of budget `q ≤ m`, fitted to
`(AB)^m`, keeps its channel. -/
theorem fitTree_channel_alternatingWord [Nonempty X] [Nonempty M] [Nonempty O] {m q : ℕ}
    {B : Type} [Fintype B] [DecidableEq B] (T : QTree (X × M) O q B) (hq : q ≤ m)
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (U : I → CMatrix X) (V : J → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1) :
    (fitTree (alternatingWord m) T).channel
        (ICO.AllChannelDilation.oracleChannel (M := FitMem X M O) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := FitMem X M O) V hV) =
      T.channel (ICO.AllChannelDilation.oracleChannel (M := M) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := M) V hV) :=
  fitTree_channel (fitsWord_alternatingWord T hq) U V hU hV

/-- **Theorem 6's schedule** (`app:separate`; LApp `fitTree_channel`, [S1](3)): a tree with at
most `MA` calls to `A` and at most `MB` calls to `B` on each path, fitted to
`(A B^⌈MB/MA⌉)^{2MA}` followed by any padding word, keeps its channel. -/
theorem fitTree_channel_pattern [Nonempty X] [Nonempty M] [Nonempty O] {MA MB q : ℕ}
    {B : Type} [Fintype B] [DecidableEq B] (T : QTree (X × M) O q B)
    (hA : boxCalls false T ≤ MA) (hB : boxCalls true T ≤ MB) (h1 : 1 ≤ MA) (hle : MA ≤ MB)
    (pad : List Bool) {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (U : I → CMatrix X) (V : J → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1) :
    (fitTree (pattern MA MB ++ pad) T).channel
        (ICO.AllChannelDilation.oracleChannel (M := FitMem X M O) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := FitMem X M O) V hV) =
      T.channel (ICO.AllChannelDilation.oracleChannel (M := M) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := M) V hV) :=
  fitTree_channel (fitsWord_pattern T hA hB h1 hle pad) U V hU hV

end Fit

/-- Fitting does not change the simulation error. -/
theorem simulationError_fitTree {d q : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]
    [Nonempty M] {σ : List Bool}
    {T : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)} (hT : FitsWord σ T)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    simulationError (fitTree σ T) A B hA hB = simulationError T A B hA hB := by
  unfold simulationError
  rw [fitTree_channel hT]

/-! ### Fitting a tree on any memory -/

section Opt

variable {X M O : Type} [Fintype X] [DecidableEq X] [Fintype M] [DecidableEq M] [Fintype O]
  [DecidableEq O]

/-- **The fitted tree of a tree on any memory `M`** (possibly empty): move to the memory
`Option M` (`mapMemory`, which keeps the channel and the budget), then fit.  The memory of the
result is `FitMem X (Option M) O`; it needs no element of `M`. -/
def fitTreeOpt [Nonempty X] [Nonempty O] (σ : List Bool) {q : ℕ} {B : Type} [Fintype B]
    [DecidableEq B] (T : QTree (X × M) O q B) :
    QTree (X × FitMem X (Option M) O) O σ.length B :=
  fitTree σ (mapMemory Function.Embedding.some T)

theorem fitTreeOpt_eq [Nonempty X] [Nonempty O] (σ : List Bool) {q : ℕ} {B : Type}
    [Fintype B] [DecidableEq B] (T : QTree (X × M) O q B) :
    fitTreeOpt σ T = fitTree σ (mapMemory Function.Embedding.some T) :=
  rfl

/-- Every branch of `fitTreeOpt σ T` makes exactly the calls of `σ`, in order. -/
theorem fitTreeOpt_follows [Nonempty X] [Nonempty O] (σ : List Bool) {q : ℕ} {B : Type}
    [Fintype B] [DecidableEq B] (T : QTree (X × M) O q B) :
    FollowsWord σ (fitTreeOpt σ T) :=
  fitTree_follows σ (mapMemory Function.Embedding.some T)

theorem boxCalls_fitTreeOpt_le [Nonempty X] [Nonempty O] (b : Bool) (σ : List Bool) {q : ℕ}
    {B : Type} [Fintype B] [DecidableEq B] (T : QTree (X × M) O q B) :
    boxCalls b (fitTreeOpt σ T) ≤ σ.count b :=
  boxCalls_fitTree_le b σ (mapMemory Function.Embedding.some T)

/-- **The fitted tree has the channel of the original tree, for any memory**: `fitTree_channel`
after `mapMemory_map` and `fitsWord_mapMemory`. -/
theorem fitTreeOpt_channel [Nonempty X] [Nonempty O] {σ : List Bool} {q : ℕ} {B : Type}
    [Fintype B] [DecidableEq B] {T : QTree (X × M) O q B} (hT : FitsWord σ T)
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (U : I → CMatrix X) (V : J → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1) :
    (fitTreeOpt σ T).channel
        (ICO.AllChannelDilation.oracleChannel (M := FitMem X (Option M) O) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := FitMem X (Option M) O) V hV) =
      T.channel (ICO.AllChannelDilation.oracleChannel (M := M) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := M) V hV) :=
  (fitTree_channel (fitsWord_mapMemory Function.Embedding.some hT) U V hU hV).trans
    (mapMemory_map Function.Embedding.some T U V hU hV)

/-- Theorem 2's schedule `(AB)^m` (`q ≤ m`), for any memory. -/
theorem fitTreeOpt_channel_alternatingWord [Nonempty X] [Nonempty O] {m q : ℕ} {B : Type}
    [Fintype B] [DecidableEq B] (T : QTree (X × M) O q B) (hq : q ≤ m)
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (U : I → CMatrix X) (V : J → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1) :
    (fitTreeOpt (alternatingWord m) T).channel
        (ICO.AllChannelDilation.oracleChannel (M := FitMem X (Option M) O) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := FitMem X (Option M) O) V hV) =
      T.channel (ICO.AllChannelDilation.oracleChannel (M := M) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := M) V hV) :=
  fitTreeOpt_channel (fitsWord_alternatingWord T hq) U V hU hV

/-- Theorem 6's schedule `(A B^⌈MB/MA⌉)^{2MA}` followed by any padding word, for any memory. -/
theorem fitTreeOpt_channel_pattern [Nonempty X] [Nonempty O] {MA MB q : ℕ} {B : Type}
    [Fintype B] [DecidableEq B] (T : QTree (X × M) O q B)
    (hA : boxCalls false T ≤ MA) (hB : boxCalls true T ≤ MB) (h1 : 1 ≤ MA) (hle : MA ≤ MB)
    (pad : List Bool) {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (U : I → CMatrix X) (V : J → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1) :
    (fitTreeOpt (pattern MA MB ++ pad) T).channel
        (ICO.AllChannelDilation.oracleChannel (M := FitMem X (Option M) O) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := FitMem X (Option M) O) V hV) =
      T.channel (ICO.AllChannelDilation.oracleChannel (M := M) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := M) V hV) :=
  fitTreeOpt_channel (fitsWord_pattern T hA hB h1 hle pad) U V hU hV

end Opt

/-- Fitting a tree on any memory does not change the simulation error. -/
theorem simulationError_fitTreeOpt {d q : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]
    {σ : List Bool} {T : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)}
    (hT : FitsWord σ T) {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    simulationError (fitTreeOpt σ T) A B hA hB = simulationError T A B hA hB := by
  unfold simulationError
  rw [fitTreeOpt_channel hT]

/-! ### Sanity checks -/

-- Theorem 2's schedule for a tree on any memory (the use in `TCCompile.schedule_exists`).
example {M : Type} [Fintype M] [DecidableEq M] {q : ℕ}
    (T : QTree (Fin 3 × M) (Fin 2 × Fin 3) q (Fin 2 × Fin 3)) (m : ℕ) (hq : q ≤ m)
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (U : I → CMatrix (Fin 3)) (V : J → CMatrix (Fin 3)) (hU : ∑ i, (U i)ᴴ * U i = 1)
    (hV : ∑ j, (V j)ᴴ * V j = 1) :
    FollowsWord (alternatingWord m) (fitTreeOpt (alternatingWord m) T) ∧
      simulationError (fitTreeOpt (alternatingWord m) T) U V hU hV =
        simulationError T U V hU hV :=
  ⟨fitTreeOpt_follows _ T, simulationError_fitTreeOpt (fitsWord_alternatingWord T hq) U V hU hV⟩

-- Theorem 6's schedule with a padding word, on a nonempty memory.
example {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {q : ℕ}
    (T : QTree (Fin 3 × M) (Fin 2 × Fin 3) q (Fin 2 × Fin 3)) (MA MB : ℕ)
    (hA : boxCalls false T ≤ MA) (hB : boxCalls true T ≤ MB) (h1 : 1 ≤ MA) (hle : MA ≤ MB)
    {I : Type} [Fintype I] [DecidableEq I] (U : I → CMatrix (Fin 3))
    (hU : ∑ i, (U i)ᴴ * U i = 1) :
    (fitTree (pattern MA MB ++ [true]) T).channel
        (ICO.AllChannelDilation.oracleChannel (M := FitMem (Fin 3) M (Fin 2 × Fin 3)) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := FitMem (Fin 3) M (Fin 2 × Fin 3)) U hU) =
      T.channel (ICO.AllChannelDilation.oracleChannel (M := M) U hU)
        (ICO.AllChannelDilation.oracleChannel (M := M) U hU) :=
  fitTree_channel_pattern T hA hB h1 hle [true] U U hU hU

end
end Indefinite.TC
