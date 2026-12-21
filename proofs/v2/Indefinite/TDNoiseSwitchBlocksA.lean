import Indefinite.TCKraus

/-!
# Why switch blocks? Definitions (`TDNoiseSwitchBlocksA`)

Auxiliary file of `Indefinite.TDNoiseSwitchBlocks` (Tier D gaps **TD-29** and **TD-30** of
coverage review, paper `sections/noise.tex:112-119`, the paragraph "Why switch blocks?" of
Section 5.2, `sec:noise-lower`).  It defines the circuits of that paragraph: ordinary circuits
that may also call the switch of two individual uses of the device `𝒩`.  The main file states
the results.

## The circuit model

The paper's "ordinary circuit [that] can also call the switch of two individual uses of `𝒩`"
is an October query tree `ICO.BudgetQueryTree.Tree ((Fin 2 × Fin d) × M) O nb PUnit` (trivial
input, output `O`, workspace `M`, adaptive instruments between the calls) on the register
control ⊗ target ⊗ workspace, whose two boxes are

* box `false`: one use of the device, `id_C ⊗ 𝒩` on control ⊗ target (Kraus family
  `ctrlId K`); the control qubit is idle, so it is just two more levels of workspace;
* box `true`: the switch of two uses of the device, `SW[𝒩,𝒩]` on control ⊗ target with the
  control as an input (Kraus family `switchUses K`, the family of
  `Indefinite.fullSwitchChannel K K`; `krausChannel_switchUses`);

each acting as `(·) ⊗ id_M` (`ICO.AllChannelDilation.oracleChannel`).  The circuit prepares the
control itself and may read it, entangle it or reuse it.  A call to box `false` uses the device
once and a call to box `true` uses it twice; `deviceCalls T` is the largest number of device uses
on a path (the paper's "`q` device calls").  The budget `nb` of the tree only bounds the number of
box calls on every path.

* `ctrlId K`: the Kraus family `1 ⊗ K i` of `id_C ⊗ K` (`ctrlId_complete`; `ctrlId_map`:
  its channel is `id_C ⊗ K`);
* `twoUses K`: the Kraus family `K j * K i` of two consecutive uses `K ∘ K`
  (`twoUses_complete`; `twoUses_map`: its channel is `K ∘ K`);
* `switchUses K`: the Kraus family `switchKrausFull (K i) (K j)` of `SW[K,K]`
  (`switchUses_complete`, `krausChannel_switchUses`);
* `ctrlCircuitState T KA KB`: the final state of `T` with boxes `KA ⊗ id_M` and `KB ⊗ id_M`;
* `switchState T K`: the final state with switches of individual uses (boxes `id_C ⊗ K` and
  `SW[K,K]`); `replacedState T K`: the same circuit with every switch replaced by `id_C ⊗ K²`
  (boxes `id_C ⊗ K` and `id_C ⊗ (K ∘ K)`); `switchAccept T K`: the probability of the answer
  `true` of `switchState`;
* `deviceCalls T` with its equations `deviceCalls_stop`, `deviceCalls_query`,
  `deviceCalls_node`; `two_mul_boxCalls_true_le_deviceCalls`: a path with `s` switch calls uses
  the device at least `2 s` times (`TC.boxCalls` is the Tier C mirror of `Indefinite.boxCalls`,
  definitionally equal to it, checked by `rfl` in the Tier C bridge).
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT
open ICO.EmbeddingChannels (krausChannel)

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree`. -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite.TD
noncomputable section

variable {d : ℕ}

/-! ### Kraus families on control ⊗ target -/

/-- The Kraus family `1 ⊗ K i` of `id_C ⊗ K` on control ⊗ target (`Fin 2 × Fin d`, control
first): one use of the device next to an idle control qubit. -/
def ctrlId {I : Type} (K : I → CMatrix (Fin d)) : I → CMatrix (Fin 2 × Fin d) :=
  fun i => (1 : CMatrix (Fin 2)) ⊗ₖ K i

/-- Auxiliary: the Kraus family `ctrlId K` of one use of the device next to the idle control is
complete.  These are the individual calls of `noise.tex:112-113`, "Suppose an ordinary circuit
can also call the switch of two individual uses of $\mathcal N$": besides the switches, the
circuit still calls `𝒩` itself. -/
theorem ctrlId_complete {I : Type} [Fintype I] (K : I → CMatrix (Fin d))
    (hK : ∑ i, (K i)ᴴ * K i = 1) : ∑ i, (ctrlId K i)ᴴ * ctrlId K i = 1 := by
  have h1 : ∀ i, (ctrlId K i)ᴴ * ctrlId K i = (1 : CMatrix (Fin 2)) ⊗ₖ ((K i)ᴴ * K i) := by
    intro i
    dsimp only [ctrlId]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  have h2 : ∑ i, (1 : CMatrix (Fin 2)) ⊗ₖ ((K i)ᴴ * K i) =
      (1 : CMatrix (Fin 2)) ⊗ₖ (∑ i, (K i)ᴴ * K i) := by
    ext ⟨a, s⟩ ⟨b, t⟩
    simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.mul_sum]
  simp only [h1]
  rw [h2, hK, Matrix.one_kronecker_one]

/-- The Kraus family `K j * K i` (index `(i, j)`) of two consecutive uses of the channel with
Kraus family `K`: first `K i`, then `K j`. -/
def twoUses {I : Type} (K : I → CMatrix (Fin d)) : I × I → CMatrix (Fin d) :=
  fun ij => K ij.2 * K ij.1

/-- Auxiliary: the Kraus family `twoUses K` of `𝒩²` (`noise.tex:113-114`, "Replace each such
switch by $\id_C\otimes\mathcal N^2$") is complete. -/
theorem twoUses_complete {I : Type} [Fintype I] (K : I → CMatrix (Fin d))
    (hK : ∑ i, (K i)ᴴ * K i = 1) : ∑ ij, (twoUses K ij)ᴴ * twoUses K ij = 1 :=
  SimulationEdgesAux.sum_gram_BA K K hK hK

/-- The Kraus family `switchKrausFull (K i) (K j) = |0⟩⟨0| ⊗ K j K i + |1⟩⟨1| ⊗ K i K j` of the
switch `SW[K,K]` of two uses of the channel with Kraus family `K` (control first, the control is
an input). -/
def switchUses {I : Type} (K : I → CMatrix (Fin d)) : I × I → CMatrix (Fin 2 × Fin d) :=
  fun ij => switchKrausFull (K ij.1) (K ij.2)

/-- Auxiliary: the Kraus family `switchUses K` of the switch of two uses (`noise.tex:112-113`,
"the switch of two individual uses of $\mathcal N$") is complete. -/
theorem switchUses_complete {I : Type} [Fintype I] (K : I → CMatrix (Fin d))
    (hK : ∑ i, (K i)ᴴ * K i = 1) : ∑ ij, (switchUses K ij)ᴴ * switchUses K ij = 1 :=
  switchKrausFull_complete K K hK hK

/-- The channel of `switchUses K` is the project's switch `SW[K,K]` (`fullSwitchChannel`):
box `true` is "the switch of two individual uses of $\mathcal N$" (`noise.tex:112-113`). -/
theorem krausChannel_switchUses {I : Type} [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d))
    (hK : ∑ i, (K i)ᴴ * K i = 1) :
    krausChannel (switchUses K) (switchUses_complete K hK) = fullSwitchChannel K K hK hK :=
  rfl

/-- The channel of `ctrlId K` is `id_C ⊗ K` (the `id_C` of "$\id_C\otimes\mathcal N^2$",
`noise.tex:113-114`). -/
theorem ctrlId_map {I : Type} [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d))
    (hK : ∑ i, (K i)ᴴ * K i = 1) :
    (krausChannel (ctrlId K) (ctrlId_complete K hK)).map =
      ((Channel.idChannel (Fin 2)).prod (krausChannel K hK)).map :=
  (TC.id_prod_map_ofKraus (Fin 2) (Φ := krausChannel K hK) (K := K) rfl).symm

/-- The channel of `twoUses K` is `K ∘ K` (the `𝒩²` of "$\id_C\otimes\mathcal N^2$",
`noise.tex:113-114`). -/
theorem twoUses_map {I : Type} [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d))
    (hK : ∑ i, (K i)ᴴ * K i = 1) :
    (krausChannel (twoUses K) (twoUses_complete K hK)).map =
      ((krausChannel K hK).comp (krausChannel K hK)).map :=
  (TC.comp_map_ofKraus (Φ := krausChannel K hK) (Ψ := krausChannel K hK) (K := K) (L := K)
    rfl rfl).symm

/-- Auxiliary: the identity channel as a Kraus family with one operator (a call that "acts as the
identity", `noise.tex:114-115`). -/
theorem one_kraus_complete : ∑ _ : Unit, (1 : CMatrix (Fin d))ᴴ * (1 : CMatrix (Fin d)) = 1 := by
  simp

/-! ### Circuits that may call the switch of two uses -/

/-- The final state of a circuit with trivial input on control ⊗ target ⊗ workspace whose box
`false` acts as `KA ⊗ id_M` and whose box `true` acts as `KB ⊗ id_M` (`KA`, `KB` Kraus families
on control ⊗ target). -/
def ctrlCircuitState {nb : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O]
    [DecidableEq O] (T : QTree ((Fin 2 × Fin d) × M) O nb PUnit)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (KA : I → CMatrix (Fin 2 × Fin d)) (KB : J → CMatrix (Fin 2 × Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) : CMatrix O :=
  (T.channel (ICO.AllChannelDilation.oracleChannel (M := M) KA hKA)
    (ICO.AllChannelDilation.oracleChannel (M := M) KB hKB)).map 1

/-- **With switches of individual uses** (`noise.tex:112-113`, "Suppose an ordinary circuit can
also call the switch of two individual uses of $\mathcal N$").  The final state of the circuit
`T` when the device has Kraus family `K`: box `false` is one use of the device (`id_C ⊗ K`), box
`true` is the switch of two uses of the device, `SW[K,K]`, with the control as an input. -/
def switchState {nb : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
    (T : QTree ((Fin 2 × Fin d) × M) O nb PUnit) {I : Type} [Fintype I] [DecidableEq I]
    (K : I → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1) : CMatrix O :=
  ctrlCircuitState T (ctrlId K) (switchUses K) (ctrlId_complete K hK) (switchUses_complete K hK)

/-- **Every switch replaced by `id_C ⊗ K²`** (`noise.tex:113-114`, "Replace each such switch by
$\id_C\otimes\mathcal N^2$").  The final state of the same circuit `T` when each call to the
switch `SW[K,K]` is replaced by two consecutive uses of the device next to the idle control,
`id_C ⊗ (K ∘ K)` (`ctrlId_map`, `twoUses_map`). -/
def replacedState {nb : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
    (T : QTree ((Fin 2 × Fin d) × M) O nb PUnit) {I : Type} [Fintype I] [DecidableEq I]
    (K : I → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1) : CMatrix O :=
  ctrlCircuitState T (ctrlId K) (ctrlId (twoUses K)) (ctrlId_complete K hK)
    (ctrlId_complete (twoUses K) (twoUses_complete K hK))

/-- The probability that a circuit with switches of individual uses outputs `true` (the
acceptance probability behind "the distinguishing gap", `noise.tex:117-118`). -/
def switchAccept {nb : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    (T : QTree ((Fin 2 × Fin d) × M) Bool nb PUnit) {I : Type} [Fintype I] [DecidableEq I]
    (K : I → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1) : ℝ :=
  (switchState T K hK true true).re

/-! ### Counting device uses -/

section DeviceCalls

variable {H O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]

/-- The largest number of device uses on a path of the tree: one for each call to box `false`
(one use of the device) and two for each call to box `true` (the switch of two uses).  This is
the paper's "$q$ device calls" (`noise.tex:117`).  As for the budget and `TC.boxCalls`, the
maximum runs over all branches of every instrument, including branches of probability zero. -/
def deviceCalls {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (tree : QTree H O q B) : ℕ := by
  induction tree with
  | stop _ => exact 0
  | query b _ ih => exact (if b then 2 else 1) + ih
  | node _ _ ih => exact Finset.univ.sup ih

/-- Equation of `deviceCalls` (`noise.tex:117`, "$q$ device calls"): a leaf uses no call. -/
@[simp] theorem deviceCalls_stop {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (after : Channel B O) :
    deviceCalls (ICO.BudgetQueryTree.Tree.stop after : QTree H O q B) = 0 :=
  rfl

/-- Equation of `deviceCalls` (`noise.tex:112-117`, "the switch of two individual uses of
$\mathcal N$", "$q$ device calls"): a call to the switch uses the device twice, a call to box
`false` once. -/
@[simp] theorem deviceCalls_query (b : Bool) {q : ℕ} (after : QTree H O q H) :
    deviceCalls (ICO.BudgetQueryTree.Tree.query b after) =
      (if b then 2 else 1) + deviceCalls after :=
  rfl

/-- Equation of `deviceCalls` (`noise.tex:117`, "$q$ device calls", counted on every path): the
largest count over the branches. -/
@[simp] theorem deviceCalls_node {q : ℕ} {B C L : Type} [Fintype B] [Fintype C] [Fintype L]
    [DecidableEq B] [DecidableEq C] [DecidableEq L]
    (I : ICO.InstrumentCompression.Instrument B C L) (next : L → QTree H O q C) :
    deviceCalls (ICO.BudgetQueryTree.Tree.node I next) =
      Finset.univ.sup fun l => deviceCalls (next l) :=
  rfl

/-- A path with `s` calls to the switch uses the device at least `2 s` times: each switch is "two
individual uses of $\mathcal N$" (`noise.tex:112-113`).  `TC.boxCalls` is the Tier C mirror of
`Indefinite.boxCalls` (definitionally equal). -/
theorem two_mul_boxCalls_true_le_deviceCalls {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (tree : QTree H O q B) : 2 * TC.boxCalls true tree ≤ deviceCalls tree := by
  induction tree with
  | stop _ => simp
  | query b _ ih =>
    rw [TC.boxCalls_query, deviceCalls_query]
    split_ifs <;> omega
  | node _ next ih =>
    rw [TC.boxCalls_node, deviceCalls_node, mul_comm, ← Nat.le_div_iff_mul_le two_pos]
    refine Finset.sup_le fun l _ => ?_
    rw [Nat.le_div_iff_mul_le two_pos, mul_comm]
    exact (ih l).trans (Finset.le_sup (f := fun l => deviceCalls (next l)) (Finset.mem_univ l))

end DeviceCalls

end
end Indefinite.TD
