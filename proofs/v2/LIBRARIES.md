# Quantum library definitions

These are exact source excerpts from the bundled quantum libraries. The linked files contain the surrounding namespaces, parameters, type class instances and proofs. A separate [model review](ALIGNMENT.md) identifies how the formalization uses them. The module inventory in [dependencies.json](vendor/dependencies.json) pins every included source by digest.

## States and channels

### Density operator

[`QIT.State`](vendor/Lean-QIT/QIT/Core/State.lean#L34) · [Statement 6](THEOREMS.md#entry-6)

Positivity and trace one are fields of the state.

```lean
structure State (a : Type u) [Fintype a] [DecidableEq a] where
  matrix : CMatrix a
  pos : matrix.PosSemidef
  trace_eq_one : matrix.trace = 1
```

### Physical box

[`QIT.Channel`](vendor/Lean-QIT/QIT/Core/Channel.lean#L35) · [Statement 1](THEOREMS.md#entry-1)

A finite matrix map comes with complete positivity and preservation of trace.

```lean
structure Channel (a : Type u) (b : Type v) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] where
  map : MatrixMap a b
  completelyPositive : MatrixMap.IsCompletelyPositive map
  tracePreserving : MatrixMap.IsTracePreserving map
  mapsPositive : forall X : CMatrix a, X.PosSemidef -> (map X).PosSemidef
```

### Kraus family

[`QIT.Channel.kraus`](vendor/Lean-QIT/QIT/Channels/Diamond.lean#L1676) · [Statement 2](THEOREMS.md#entry-2)

The library selects a finite family. The error and the switch are independent of that choice.

```lean
def kraus (Φ : Channel a b) : (Prod a b) → Matrix b a ℂ :=
  Classical.choose (MatrixMap.exists_kraus_of_choi_psd Φ.map Φ.completelyPositive)

theorem map_eq_ofKraus (Φ : Channel a b) :
    Φ.map = MatrixMap.ofKraus (Φ.kraus) :=
  Classical.choose_spec (MatrixMap.exists_kraus_of_choi_psd Φ.map Φ.completelyPositive)
```

### Workspace action

[`QIT.Channel.prod`](vendor/Lean-QIT/QIT/Core/Channel.lean#L301) · [Statement 2](THEOREMS.md#entry-2)

The product with an identity channel preserves the memory register during a query.

```lean
def prod (Phi : Channel a b) (Psi : Channel c d) : Channel (Prod a c) (Prod b d) where
  map := MatrixMap.kron Phi.map Psi.map
  completelyPositive :=
    MatrixMap.isCompletelyPositive_kron Phi.map Psi.map
      Phi.completelyPositive Psi.completelyPositive
  tracePreserving :=
    MatrixMap.isTracePreserving_kron Phi.map Psi.map
      Phi.tracePreserving Psi.tracePreserving
  mapsPositive :=
    MatrixMap.isCompletelyPositive_mapsPositive (MatrixMap.kron Phi.map Psi.map)
      (MatrixMap.isCompletelyPositive_kron Phi.map Psi.map
        Phi.completelyPositive Psi.completelyPositive)
```

## Distance and randomness

### Half the trace norm

[`QIT.normalizedTraceDistance`](vendor/Lean-QIT/QIT/States/TraceNorm/Distance.lean#L90) · [Statement 6](THEOREMS.md#entry-6)

The normalization applies to the difference of the two matrices.

```lean
def traceNormDistance (M N : CMatrix a) : ℝ :=
  traceNorm (M - N)

/-- Normalized trace distance, using the QIT convention `1 / 2 * ‖M - N‖₁`. -/
def normalizedTraceDistance (M N : CMatrix a) : ℝ :=
  (1 / 2 : ℝ) * traceNormDistance M N
```

### State distance

[`QIT.State.normalizedTraceDistance`](vendor/Lean-QIT/QIT/States/TraceNorm/Distance.lean#L167) · [Statement 10](THEOREMS.md#entry-10)

The state operation delegates to the normalized matrix distance.

```lean
def traceNormDistance (rho sigma : State a) : ℝ :=
  QIT.traceNormDistance rho.matrix sigma.matrix

/-- Normalized trace distance between density states. -/
def normalizedTraceDistance (rho sigma : State a) : ℝ :=
  QIT.normalizedTraceDistance rho.matrix sigma.matrix
```

### Channel distance

[`QIT.Channel.diamondTraceDistance`](vendor/Lean-QIT/QIT/Channels/Diamond.lean#L2011) · [Statement 2](THEOREMS.md#entry-2)

The supremum uses a reference as large as the input. The project proves equivalence to all finite reference systems.

```lean
def diamondTraceDistance [Nonempty a] (Φ Ψ : Channel a b) : ℝ :=
  sSup (Set.range fun ω : State (Prod a a) =>
    ((Φ.prod (idChannel a)).applyState ω).normalizedTraceDistance
      ((Ψ.prod (idChannel a)).applyState ω))
```

### Haar measure

[`QIT.unitaryHaarMeasure`](vendor/Lean-QIT/QIT/Symmetry/UnitaryTwirl.lean#L137) · [Statement 17](THEOREMS.md#entry-17)

The base measure is normalized on the unitary group. The physical observation law additionally contains a Born density.

```lean
def unitaryHaarMeasure [Nonempty a] : Measure (Matrix.unitaryGroup a ℂ) :=
  MeasureTheory.Measure.haarMeasure
    (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup a ℂ))
```

## Adaptive circuits and order

### Ordinary query tree

[`ICO.BudgetQueryTree.Tree`](vendor/October/ICO/BudgetQueryTree.lean#L14) · [Statement 3](THEOREMS.md#entry-3)

A query increases the cap by one. A measurement node preserves it and can choose a different continuation for each outcome.

```lean
inductive Tree (H O : Type u) [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O] :
    ℕ → (B : Type u) → [Fintype B] → [DecidableEq B] → Type (u + 1) where
  | stop {q : ℕ} {B : Type u} [Fintype B] [DecidableEq B]
      (after : Channel B O) : Tree H O q B
  | query {q : ℕ} (second : Bool) (after : Tree H O q H) : Tree H O (q + 1) H
  | node {q : ℕ} {B C L : Type u} [Fintype B] [Fintype C] [Fintype L]
      [DecidableEq B] [DecidableEq C] [DecidableEq L]
      (I : Instrument B C L) (next : L → Tree H O q C) : Tree H O q B
```

### Evaluation of a tree

[`ICO.BudgetQueryTree.Tree.channel`](vendor/October/ICO/BudgetQueryTree.lean#L26) · [Statement 3](THEOREMS.md#entry-3)

False selects the first box. True selects the second. Stopping and adaptive choices are explicit.

```lean
def Tree.channel {q : ℕ} (tree : Tree H O q B) (first second : Channel H H) : Channel B O := by
  induction tree with
  | stop after => exact after
  | query b after ih => exact ih.comp (if b then second else first)
  | node I next ih => exact adaptiveChannel I ih
```

### Finite instrument

[`ICO.InstrumentCompression.Instrument`](vendor/October/ICO/InstrumentCompression.lean#L26) · [Statement 4](THEOREMS.md#entry-4)

The refined operators satisfy completeness. Each individual branch is unnormalized.

```lean
structure Instrument (A B L : Type u) [Fintype A] [Fintype B] [Fintype L]
    [DecidableEq A] [DecidableEq B] where
  op : L → Matrix B A ℂ
  complete : ∑ l : L, (op l).conjTranspose * op l = 1

def branchMap (I : Instrument A B L) (l : L) : MatrixMap A B :=
  MatrixMap.ofKraus (fun (_ : Unit) => I.op l)
```

### Conditioned continuations

[`ICO.InstrumentCompression.adaptiveMap`](vendor/October/ICO/InstrumentCompression.lean#L38) · [Statement 20](THEOREMS.md#entry-20)

The output sums the branch maps after their chosen continuations, retaining event probabilities.

```lean
def adaptiveMap (I : Instrument A B L) (next : L → Channel B C) : MatrixMap A C :=
  ∑ l : L, (next l).map.comp (branchMap I l)

theorem adaptiveMap_apply (I : Instrument A B L) (next : L → Channel B C) (X : CMatrix A) :
    adaptiveMap I next X = ∑ l : L, (next l).map (I.op l * X * (I.op l).conjTranspose) := by
  simp [adaptiveMap, branchMap_apply]
```

### A call on the target

[`ICO.AllChannelDilation.oracleMap`](vendor/October/ICO/AllChannelDilation.lean#L92) · [Statement 5](THEOREMS.md#entry-5)

Each Kraus operator is tensored with the identity on memory.

```lean
def oracleMap (U : I → CMatrix A) : MatrixMap (A × M) (A × M) :=
  MatrixMap.ofKraus (fun i => Matrix.kronecker (U i) (1 : CMatrix M))
```

### The two orders

[`ICO.EmbeddedSwitch.orderedPair`](vendor/October/ICO/EmbeddedSwitch.lean#L10) · [Statement 18](THEOREMS.md#entry-18)

On control zero the first box acts first, giving VU. Control one gives UV.

```lean
def orderedPair {d : Nat} (U V : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin 2 × Fin d) (Fin d) ℂ :=
  fun o p => if o.1=0 then (V*U) o.2 p else (U*V) o.2 p
```
