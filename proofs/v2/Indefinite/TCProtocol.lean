import Indefinite.TCKraus
import Indefinite.TCDiamondOps

/-!
# Tier C shared carrier: fixed-schedule protocols (`TCProtocol`)

Master plan Tier C outline: Part 3.3 (`TC.Protocol D In Out` with `countA`, `countB`,
`CountLE`, `Alternating`, `channel`, `channel_kraus`, `relabel`, `channel_relabel`, `ErrLE`),
Part 3.5 and R21 (the interface `Prop`s use `ErrLE`), R3 (LC's structure with `CountLE` and the
box relabelling; LApp's `amp`/`slotKraus` become `channel_kraus`), Part 5.1 (row `TCProtocol`).
Source plans: lower-bound outline D4 (fixed-schedule protocol), D8 (`ErrLE`), C14 and §5.3 entry
`LCProtocol`; lower-bound appendix outline §5.2 entry `LAppProtocol` (`slotKraus`, `amp_complete`,
`swapBoxes`, `map_swapBoxes`) and [S5].  LApp's Kraus-with-flags protocol is dropped (3.3).

**Paper.**  Section 1 (`intro.tex`, `sec:model`): for lower bounds the `q` adaptive calls become
`q` rounds of `A` then `B` (dummies go to the unused box) and the circuit is purified by saving
all measurement outcomes, so a circuit is a fixed sequence of isometries between calls to the
boxes in a fixed order; this file is that model.  Appendix F (`unequal.tex`) uses the schedule
`(A B^k)^{2M_A}` (two lists of calls: `CountLE mA mB`) and renames the larger box `A`; Lemma
`lem:backward` and `force.tex` also exchange the boxes.  The renaming is `relabel`, since
`SW[B,A] = X_C ∘ SW[A,B] ∘ X_C` (`TCDiamondOps.fullSwitch_relabel`).

## Conventions

* Slot `j` calls box `A` if `P.pattern j = false` and box `B` if `true` (as `Tree.query false`
  calls box `A`).  The register is `Fin D × P.Mem` (data first); a box acts as `K ⊗ₖ 1_Mem`, as
  the oracle `ICO.AllChannelDilation.oracleChannel (M := P.Mem)` of the trees does.
* `channel = dil(post) ∘ step_{L-1} ∘ ⋯ ∘ step_0 ∘ iso(pre)` with `step_j = mid j ∘ box_{σ j}`
  (`Ψ.comp Φ` applies `Φ` first; slot `0` acts first); the register `Junk` of the isometry
  `post` is discarded, so that the compiled protocols of LC C14 fit.
* **Labels.**  Both boxes are padded to `I ⊕ J` by zero operators: `boxKraus A B false =
  Sum.elim A 0` and `boxKraus A B true = Sum.elim 0 B` (ICO's `leftFamily A`, `rightFamily B`).
  A path is a label string `e : Fin P.L → I ⊕ J`; paths against the pattern have zero operators.
* **Kraus operators.**  Index `(Fin P.L → I ⊕ J) × P.Junk` (path first, as in `TCKraus`),
  `kraus A B (e, z) = krausOf post z * pathOp A B e * pre`, `pathOp A B e = prefixOp A B e P.L =
  stepOp (L-1) (e (L-1)) * ⋯ * stepOp 0 (e 0)`, `stepOp j k = mid j * (slotKraus A B j k ⊗ₖ 1)`.
  The prefix products `prefixOp A B e t` recurse on `t : ℕ` (`prefixOp_succ`), as the history
  `v(t+1) = (mid t ⊗ 1) S_t v(t)` of `LCPurified` does.
* **Errors** (`In = Out = Fin 2 × Fin D`, control first, `[NeZero D]`):
  `P.error A B hA hB = ◇(P.channel A B, SW[A,B])` (QIT's half diamond distance, as
  `TC.simulationError`); `P.ErrLE ε` bounds it for all complete Kraus families over finite
  `I J : Type` (the binders of `TC.simulationError`).
* **Counts.**  `slots b = #{j | pattern j = b}`, `countA = slots false`, `countB = slots true`;
  `Alternating m` is `(AB)^m`: `L = 2m` and `pattern j = decide (j % 2 = 1)`, the letters of
  `TCWordFit.alternatingWord m`; `word = List.ofFn pattern` (`TCWordFit` conventions).

## Deviations from the plans

* `channel` is LC D4's composition and `channel_kraus` is a theorem; LC's sketch omits `post` and
  the junk, which the index `(path, junk)` here includes.  `kraus_complete` follows from it.
* `swapBoxes` (R3) only negates the pattern; `channel_swapBoxes` is LApp's `map_swapBoxes`.
  `relabel` (3.3) also conjugates by `X_C`: `pre ↦ pre * X_C`, `post ↦ (X_C ⊗ₖ 1_Junk) * post`;
  `error_relabel` is LApp's `simulationError_swapBoxes`, which needs this conjugation.  The
  `errLE_relabel` of the `TCCompile` row is stated here as `errLE_relabel_iff` and
  `ErrLE.relabel`.
* Added for `TCCompile`: `word`, `slots_of_word`, `alternating_of_word` (no casts between
  `Fin P.L` and `Fin σ.length`) and `stepChannel_of_false`/`_true` (a slot is `mid j` after the
  tree oracle).  `error` and `ErrLE` need `[NeZero D]` (the diamond distance needs a nonempty
  input).

## Use by later modules

* `TCCompile` proves `P.channel A B hA hB = T.channel (oracleChannel A hA) (oracleChannel B hB)`
  and `P.word = σ` for the compiled protocol, step by step (`channel_def`, `prefixChannel_succ`,
  `stepChannel_of_false`/`_true`) or through `channel_kraus`; then `slots_of_word`,
  `alternating_of_word` and `error_eq` give `CountLE`, `Alternating` and `ErrLE`.
* `LCPurified`: `history` follows `prefixOp_succ`, `final_norm` uses `pre_iso`, `mid_isometry`,
  `post_iso`, and `purification` compares with `channel_prod_id_kraus`.
* Lower-bound modules use `ErrLE.error_le`, `CountLE`, `Alternating.countLE`, `CountLE.relabel`,
  `ErrLE.relabel`.

## Proof route

* `channel_kraus`: show `(prefixChannel t).map = ofKraus (Q t)` for `t ≤ P.L` with
  `Q t : (Fin t → I ⊕ J) → _`, `Q (t+1) e = stepOp t (e (Fin.last t)) * Q t (Fin.init e)`
  (`prefixChannel_succ`, `comp_map_ofKraus`, `ofKraus_equiv` along `Fin.snocEquiv`), relate `Q t`
  to `prefixOp` by `prefixOp_congr`, then `comp_isoChannel_map`, `dilChannel_map`,
  `comp_map_ofKraus` and `ofKraus_equiv` (`Equiv.prodComm`).
* `stepChannel_of_false`/`_true`: `channel_ext`, `isoChannel_comp_map`, `oracleChannel_map`,
  `ofKraus_sum_elim`, `ofKraus_zero_family`.
* `kraus_relabel`: `krausOf_kron_one_mul`; induction on `t` for
  `P.relabel.prefixOp B A e t = P.prefixOp A B (Sum.swap ∘ e) t` (`boxKraus_swap`).
* `channel_swapBoxes`: `channel_ext`, `channel_kraus`, the path identity of `kraus_relabel` and
  `ofKraus_equiv` along `Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) (Equiv.sumComm _ _))
  (Equiv.refl _)`.
* `channel_relabel`: `channel_ext`, `channel_kraus`, `comp_isoChannel_map`,
  `isoChannel_comp_map`, `kraus_relabel`, `ofKraus_equiv` along
  `Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) (Equiv.sumComm I J)) (Equiv.refl _)`.
* `Alternating.countA_eq`/`countB_eq`: the even (odd) `j < 2m` are `2i` (`2i+1`), `i < m`.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT
open ICO.EmbeddingChannels (krausChannel)

namespace Indefinite.TC

noncomputable section

/-! ### Protocols -/

/-- A **fixed-schedule protocol** on `D` data levels (LC D4, companion Def S.1): `L` slots, slot
`j` calls box `pattern j` (`false` = `A`, `true` = `B`) on the data register `Fin D` while the
memory `Mem` waits; the isometry `pre` encodes the input, the unitary `mid j` acts after slot
`j`, and the isometry `post` decodes to the output and a register `Junk` that is discarded.
The channel is `ρ ↦ Tr_Junk (post (mid_{L-1} ∘ box_{σ(L-1)} ∘ ⋯ ∘ mid_0 ∘ box_{σ 0})(pre ρ preᴴ)
postᴴ)` (`Protocol.channel`). -/
structure Protocol (D : ℕ) (In Out : Type) [Fintype In] [DecidableEq In] [Fintype Out]
    [DecidableEq Out] where
  /-- The number of slots. -/
  L : ℕ
  /-- The box called at slot `j`: `false` is box `A`, `true` is box `B`. -/
  pattern : Fin L → Bool
  /-- The memory, kept next to the data register `Fin D`. -/
  Mem : Type
  /-- The register discarded at the end. -/
  Junk : Type
  [fintypeMem : Fintype Mem]
  [decEqMem : DecidableEq Mem]
  [fintypeJunk : Fintype Junk]
  [decEqJunk : DecidableEq Junk]
  /-- The encoding isometry `In → Fin D × Mem`. -/
  pre : Matrix (Fin D × Mem) In ℂ
  pre_iso : preᴴ * pre = 1
  /-- The unitary applied after the call of slot `j`. -/
  mid : Fin L → CMatrix (Fin D × Mem)
  mid_unitary : ∀ j, mid j ∈ Matrix.unitaryGroup (Fin D × Mem) ℂ
  /-- The decoding isometry `Fin D × Mem → Out × Junk`; `Junk` is discarded. -/
  post : Matrix (Out × Junk) (Fin D × Mem) ℂ
  post_iso : postᴴ * post = 1

attribute [instance] Protocol.fintypeMem Protocol.decEqMem Protocol.fintypeJunk
  Protocol.decEqJunk

namespace Protocol

/-! ### Boxes padded to a common label type -/

section Boxes

variable {D : ℕ} {I J : Type}

/-- The Kraus family of box `b`, padded to the common label type `I ⊕ J` by zero operators: box
`A` (`false`) is `Sum.elim A 0` and box `B` (`true`) is `Sum.elim 0 B`.  These are ICO's
`PadTwoOracleCircuit.leftFamily A` and `rightFamily B` (LApp's `slotKraus`). -/
def boxKraus (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) :
    Bool → I ⊕ J → CMatrix (Fin D)
  | false => Sum.elim A fun _ => 0
  | true => Sum.elim (fun _ => 0) B

@[simp] theorem boxKraus_false_inl (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (i : I) :
    boxKraus A B false (Sum.inl i) = A i :=
  rfl

@[simp] theorem boxKraus_false_inr (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (j : J) :
    boxKraus A B false (Sum.inr j) = 0 :=
  rfl

@[simp] theorem boxKraus_true_inl (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (i : I) :
    boxKraus A B true (Sum.inl i) = 0 :=
  rfl

@[simp] theorem boxKraus_true_inr (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (j : J) :
    boxKraus A B true (Sum.inr j) = B j :=
  rfl

/-- The padded families are complete. -/
theorem boxKraus_complete [Fintype I] [Fintype J] (A : I → CMatrix (Fin D))
    (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1)
    (b : Bool) : ∑ k, (boxKraus A B b k)ᴴ * boxKraus A B b k = 1 := by
  cases b
  · rw [Fintype.sum_sum_type]
    simpa using hA
  · rw [Fintype.sum_sum_type]
    simpa using hB

/-- Exchanging the boxes and their roles: box `!b` of `(B, A)` on the label `k` is box `b` of
`(A, B)` on the swapped label. -/
theorem boxKraus_swap (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (b : Bool)
    (k : J ⊕ I) : boxKraus B A (!b) k = boxKraus A B b k.swap := by
  cases b <;> cases k <;> rfl

end Boxes

/-! ### Slots, paths and Kraus operators -/

section Paths

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : Protocol D In Out) {I J : Type}

/-- The unitary `mid j` is an isometry. -/
theorem mid_isometry (j : Fin P.L) : (P.mid j)ᴴ * P.mid j = 1 :=
  isometry_of_mem_unitaryGroup (P.mid_unitary j)

/-- The unitary `mid j` is a co-isometry. -/
theorem mid_mul_conjTranspose (j : Fin P.L) : P.mid j * (P.mid j)ᴴ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp (P.mid_unitary j)
  rwa [Matrix.star_eq_conjTranspose] at h

/-- The Kraus family of slot `j` on the label type `I ⊕ J` (LApp's `slotKraus`). -/
def slotKraus (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (j : Fin P.L) :
    I ⊕ J → CMatrix (Fin D) :=
  boxKraus A B (P.pattern j)

/-- The step of slot `j` with label `k`: the box Kraus operator on the data register, then
`mid j`. -/
def stepOp (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (j : Fin P.L) (k : I ⊕ J) :
    CMatrix (Fin D × P.Mem) :=
  P.mid j * (P.slotKraus A B j k ⊗ₖ (1 : CMatrix P.Mem))

/-- The steps of a slot form a complete family. -/
theorem stepOp_complete [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1)
    (hB : ∑ j, (B j)ᴴ * B j = 1) (j : Fin P.L) :
    ∑ k, (P.stepOp A B j k)ᴴ * P.stepOp A B j k = 1 :=
  iso_mul_kraus_complete (P.mid_isometry j)
    (ICO.EmbeddingChannels.tensor_complete (M := P.Mem) (P.slotKraus A B j)
      (boxKraus_complete A B hA hB (P.pattern j)))

/-- The product of the first `t` steps along the path `e`:
`prefixOp A B e t = stepOp (t-1) (e (t-1)) * ⋯ * stepOp 0 (e 0)` for `t ≤ P.L` (slot `0` acts
first), and `prefixOp A B e t = pathOp A B e` for `t ≥ P.L`. -/
def prefixOp (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (e : Fin P.L → I ⊕ J) :
    ℕ → CMatrix (Fin D × P.Mem)
  | 0 => 1
  | t + 1 =>
    if h : t < P.L then P.stepOp A B ⟨t, h⟩ (e ⟨t, h⟩) * prefixOp A B e t
    else prefixOp A B e t

/-- The path operator `stepOp (L-1) (e (L-1)) * ⋯ * stepOp 0 (e 0)` of the label string `e`
(LC's `pathOp`). -/
def pathOp (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (e : Fin P.L → I ⊕ J) :
    CMatrix (Fin D × P.Mem) :=
  P.prefixOp A B e P.L

/-- The Kraus operators of the protocol: path `e` (applied first) and junk `z`,
`krausOf post z * pathOp A B e * pre`. -/
def kraus (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (p : (Fin P.L → I ⊕ J) × P.Junk) : Matrix Out In ℂ :=
  krausOf P.post p.2 * P.pathOp A B p.1 * P.pre

variable (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))

@[simp] theorem prefixOp_zero (e : Fin P.L → I ⊕ J) : P.prefixOp A B e 0 = 1 :=
  rfl

theorem prefixOp_succ (e : Fin P.L → I ⊕ J) {t : ℕ} (ht : t < P.L) :
    P.prefixOp A B e (t + 1) = P.stepOp A B ⟨t, ht⟩ (e ⟨t, ht⟩) * P.prefixOp A B e t := by
  simp only [prefixOp, dif_pos ht]

theorem prefixOp_succ_of_le (e : Fin P.L → I ⊕ J) {t : ℕ} (ht : P.L ≤ t) :
    P.prefixOp A B e (t + 1) = P.prefixOp A B e t := by
  simp only [prefixOp, dif_neg (not_lt.mpr ht)]

/-- The prefix of length `t` depends only on the labels of the slots `j < t`. -/
theorem prefixOp_congr {e e' : Fin P.L → I ⊕ J} {t : ℕ}
    (h : ∀ j : Fin P.L, j.val < t → e j = e' j) : P.prefixOp A B e t = P.prefixOp A B e' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    by_cases ht : t < P.L
    · rw [P.prefixOp_succ A B e ht, P.prefixOp_succ A B e' ht, h ⟨t, ht⟩ (Nat.lt_succ_self t),
        ih']
    · have ht' : P.L ≤ t := not_lt.mp ht
      rw [P.prefixOp_succ_of_le A B e ht', P.prefixOp_succ_of_le A B e' ht', ih']

theorem prefixOp_of_le (e : Fin P.L → I ⊕ J) {t : ℕ} (ht : P.L ≤ t) :
    P.prefixOp A B e t = P.pathOp A B e := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => rw [P.prefixOp_succ_of_le A B e ht, ih]

theorem kraus_apply (e : Fin P.L → I ⊕ J) (z : P.Junk) :
    P.kraus A B (e, z) = krausOf P.post z * P.pathOp A B e * P.pre :=
  rfl

end Paths

/-! ### Prefix products indexed by the labels of the first slots (private helpers)

The Kraus family of the first `t` slots is indexed by `Fin t → I ⊕ J` (`prefixOpFin`); on the
restriction of a label string `e : Fin P.L → I ⊕ J` it is `prefixOp A B e t`
(`prefixOpFin_restrict`), and for `t = P.L` it is `pathOp` (`prefixOpFin_full`). -/

section PrefixFin

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  {I J : Type}

/-- The step at the natural-number position `t` (the identity past the last slot). -/
private def stepAt (P : Protocol D In Out) (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (t : ℕ) (k : I ⊕ J) : CMatrix (Fin D × P.Mem) :=
  if h : t < P.L then P.stepOp A B ⟨t, h⟩ k else 1

/-- The product of the first `t` steps, indexed by the labels of these slots only. -/
private def prefixOpFin (P : Protocol D In Out) (A : I → CMatrix (Fin D))
    (B : J → CMatrix (Fin D)) : (t : ℕ) → (Fin t → I ⊕ J) → CMatrix (Fin D × P.Mem)
  | 0, _ => 1
  | t + 1, e => stepAt P A B t (e (Fin.last t)) * prefixOpFin P A B t (Fin.init e)

private theorem prefixOpFin_succ (P : Protocol D In Out) (A : I → CMatrix (Fin D))
    (B : J → CMatrix (Fin D)) {t : ℕ} (ht : t < P.L) (e : Fin (t + 1) → I ⊕ J) :
    prefixOpFin P A B (t + 1) e =
      P.stepOp A B ⟨t, ht⟩ (e (Fin.last t)) * prefixOpFin P A B t (Fin.init e) := by
  show stepAt P A B t (e (Fin.last t)) * prefixOpFin P A B t (Fin.init e) = _
  rw [stepAt, dif_pos ht]

/-- On the restriction of a label string, `prefixOpFin` is `prefixOp`. -/
private theorem prefixOpFin_restrict (P : Protocol D In Out) (A : I → CMatrix (Fin D))
    (B : J → CMatrix (Fin D)) (e : Fin P.L → I ⊕ J) (t : ℕ) :
    ∀ ht : t ≤ P.L, prefixOpFin P A B t (fun i => e (Fin.castLE ht i)) = P.prefixOp A B e t := by
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have ht' : t < P.L := Nat.lt_of_lt_of_le (Nat.lt_succ_self t) ht
    rw [prefixOpFin_succ P A B ht', P.prefixOp_succ A B e ht', ← ih ht'.le]
    all_goals rfl

private theorem prefixOpFin_full (P : Protocol D In Out) (A : I → CMatrix (Fin D))
    (B : J → CMatrix (Fin D)) (e : Fin P.L → I ⊕ J) :
    prefixOpFin P A B P.L e = P.pathOp A B e :=
  prefixOpFin_restrict P A B e P.L le_rfl

/-- Appending the label of the last slot: `(Fin t → X) × X ≃ (Fin (t + 1) → X)`. -/
private def snocLabels (t : ℕ) (X : Type) : (Fin t → X) × X ≃ (Fin (t + 1) → X) where
  toFun p := Fin.snoc (α := fun _ => X) p.1 p.2
  invFun e := (Fin.init e, e (Fin.last t))
  left_inv p := by simp [Fin.init_snoc, Fin.snoc_last]
  right_inv e := by simp [Fin.snoc_init_self]

private theorem snocLabels_apply (t : ℕ) (X : Type) (p : (Fin t → X) × X) :
    snocLabels t X p = Fin.snoc (α := fun _ => X) p.1 p.2 :=
  rfl

end PrefixFin

/-! ### The channel of a protocol -/

section Channels

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : Protocol D In Out) {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1)
  (hB : ∑ j, (B j)ᴴ * B j = 1)

/-- Slot `j` as a channel: the box `σ j` on the data register, then `mid j`. -/
def stepChannel (j : Fin P.L) : Channel (Fin D × P.Mem) (Fin D × P.Mem) :=
  krausChannel (P.stepOp A B j) (P.stepOp_complete A B hA hB j)

/-- The first `t` slots as a channel, `step_{t-1} ∘ ⋯ ∘ step_0` (constant for `t ≥ P.L`). -/
def prefixChannel : ℕ → Channel (Fin D × P.Mem) (Fin D × P.Mem)
  | 0 => Channel.idChannel (Fin D × P.Mem)
  | t + 1 =>
    if h : t < P.L then (P.stepChannel A B hA hB ⟨t, h⟩).comp (prefixChannel t)
    else prefixChannel t

/-- **The channel of a protocol** with boxes `A` and `B` (LC D4):
`dil(post) ∘ step_{L-1} ∘ ⋯ ∘ step_0 ∘ iso(pre)`, where the junk of `post` is discarded. -/
def channel : Channel In Out :=
  (dilChannel P.post P.post_iso).comp
    ((P.prefixChannel A B hA hB P.L).comp (isoChannel P.pre P.pre_iso))

theorem channel_def :
    P.channel A B hA hB = (dilChannel P.post P.post_iso).comp
      ((P.prefixChannel A B hA hB P.L).comp (isoChannel P.pre P.pre_iso)) :=
  rfl

theorem stepChannel_map (j : Fin P.L) :
    (P.stepChannel A B hA hB j).map = MatrixMap.ofKraus (P.stepOp A B j) :=
  rfl

/-- A slot of box `A` is the tree oracle `A ⊗ 1_Mem` followed by `mid j`. -/
theorem stepChannel_of_false (j : Fin P.L) (hj : P.pattern j = false) :
    P.stepChannel A B hA hB j = (isoChannel (P.mid j) (P.mid_isometry j)).comp
      (ICO.AllChannelDilation.oracleChannel (M := P.Mem) A hA) := by
  apply channel_ext
  rw [stepChannel_map, isoChannel_comp_map (oracleChannel_map (M := P.Mem) A hA) (P.mid j)
    (P.mid_isometry j)]
  have h : P.stepOp A B j =
      Sum.elim (fun i => P.mid j * (A i ⊗ₖ (1 : CMatrix P.Mem))) (fun _ => 0) := by
    funext k
    cases k with
    | inl i => simp only [stepOp, slotKraus, hj, boxKraus_false_inl, Sum.elim_inl]
    | inr i =>
      simp only [stepOp, slotKraus, hj, boxKraus_false_inr, Sum.elim_inr, Matrix.zero_kronecker,
        Matrix.mul_zero]
  rw [h, ofKraus_sum_elim_zero]

/-- A slot of box `B` is the tree oracle `B ⊗ 1_Mem` followed by `mid j`. -/
theorem stepChannel_of_true (j : Fin P.L) (hj : P.pattern j = true) :
    P.stepChannel A B hA hB j = (isoChannel (P.mid j) (P.mid_isometry j)).comp
      (ICO.AllChannelDilation.oracleChannel (M := P.Mem) B hB) := by
  apply channel_ext
  rw [stepChannel_map, isoChannel_comp_map (oracleChannel_map (M := P.Mem) B hB) (P.mid j)
    (P.mid_isometry j)]
  have h : P.stepOp A B j =
      Sum.elim (fun _ => 0) (fun i => P.mid j * (B i ⊗ₖ (1 : CMatrix P.Mem))) := by
    funext k
    cases k with
    | inl i =>
      simp only [stepOp, slotKraus, hj, boxKraus_true_inl, Sum.elim_inl, Matrix.zero_kronecker,
        Matrix.mul_zero]
    | inr i => simp only [stepOp, slotKraus, hj, boxKraus_true_inr, Sum.elim_inr]
  rw [h, ofKraus_zero_sum_elim]

@[simp] theorem prefixChannel_zero :
    P.prefixChannel A B hA hB 0 = Channel.idChannel (Fin D × P.Mem) :=
  rfl

theorem prefixChannel_succ {t : ℕ} (ht : t < P.L) :
    P.prefixChannel A B hA hB (t + 1) =
      (P.stepChannel A B hA hB ⟨t, ht⟩).comp (P.prefixChannel A B hA hB t) := by
  simp only [prefixChannel, dif_pos ht]

theorem prefixChannel_succ_of_le {t : ℕ} (ht : P.L ≤ t) :
    P.prefixChannel A B hA hB (t + 1) = P.prefixChannel A B hA hB t := by
  simp only [prefixChannel, dif_neg (not_lt.mpr ht)]

/-- The first `t ≤ P.L` slots have the Kraus family `prefixOpFin P A B t`, indexed by the labels
of these slots. -/
private theorem prefixChannel_map_fin :
    ∀ t : ℕ, t ≤ P.L →
      (P.prefixChannel A B hA hB t).map = MatrixMap.ofKraus (prefixOpFin P A B t) := by
  intro t
  induction t with
  | zero =>
    intro _
    -- `idChannel` has the single Kraus operator `1`, and `Fin 0 → I ⊕ J` has one element
    exact (ofKraus_equiv (Equiv.ofUnique (Fin 0 → I ⊕ J) Unit)
      (fun _ : Unit => (1 : CMatrix (Fin D × P.Mem)))).symm
  | succ t ih =>
    intro ht
    have ht' : t < P.L := Nat.lt_of_lt_of_le (Nat.lt_succ_self t) ht
    rw [P.prefixChannel_succ A B hA hB ht',
      comp_map_ofKraus (ih ht'.le) (P.stepChannel_map A B hA hB ⟨t, ht'⟩)]
    have hK : (fun p : (Fin t → I ⊕ J) × (I ⊕ J) =>
        P.stepOp A B ⟨t, ht'⟩ p.2 * prefixOpFin P A B t p.1) =
        fun p => prefixOpFin P A B (t + 1) (snocLabels t (I ⊕ J) p) := by
      funext p
      rw [prefixOpFin_succ P A B ht', snocLabels_apply, Fin.snoc_last, Fin.init_snoc]
    rw [hK]
    exact ofKraus_equiv (snocLabels t (I ⊕ J)) (prefixOpFin P A B (t + 1))

/-- **Path expansion** (LC `channel_kraus`; LApp `Protocol.map`): the channel of a protocol is
the Kraus map of `kraus A B (e, z) = krausOf post z * pathOp A B e * pre` over all label strings
`e : Fin P.L → I ⊕ J` and junk values `z`.  Strings that do not respect the pattern have zero
operators. -/
theorem channel_kraus : (P.channel A B hA hB).map = MatrixMap.ofKraus (P.kraus A B) := by
  have h2 := comp_isoChannel_map (prefixChannel_map_fin P A B hA hB P.L le_rfl) P.pre P.pre_iso
  rw [channel_def, comp_map_ofKraus h2 (dilChannel_map P.post P.post_iso)]
  congr 1
  funext p
  rw [prefixOpFin_full P A B p.1]
  exact (Matrix.mul_assoc _ _ _).symm

include hA hB in
/-- The Kraus operators of a protocol form a complete family (LApp `amp_complete`). -/
theorem kraus_complete : ∑ p, (P.kraus A B p)ᴴ * P.kraus A B p = 1 :=
  kraus_complete_of_map (P.channel_kraus A B hA hB)

theorem channel_eq_krausChannel :
    P.channel A B hA hB = krausChannel (P.kraus A B) (P.kraus_complete A B hA hB) :=
  channel_ext (P.channel_kraus A B hA hB)

theorem channel_apply (X : CMatrix In) :
    (P.channel A B hA hB).map X = ∑ p, P.kraus A B p * X * (P.kraus A B p)ᴴ := by
  rw [P.channel_kraus A B hA hB, ofKraus_apply]

/-- The path expansion with a reference `R` (for `LCPurified.purification`). -/
theorem channel_prod_id_kraus (R : Type) [Fintype R] [DecidableEq R] :
    ((P.channel A B hA hB).prod (Channel.idChannel R)).map =
      MatrixMap.ofKraus (fun p => P.kraus A B p ⊗ₖ (1 : CMatrix R)) :=
  prod_id_map_ofKraus R (P.channel_kraus A B hA hB)

end Channels

/-! ### Slot counts and schedules -/

section Counts

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : Protocol D In Out)

/-- The number of slots of box `b` (LC's `P.slots b = #{j | σ j = b}`). -/
def slots (b : Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin P.L => P.pattern j = b).card

/-- The number of slots of box `A`. -/
abbrev countA : ℕ :=
  P.slots false

/-- The number of slots of box `B`. -/
abbrev countB : ℕ :=
  P.slots true

/-- **Two lists**: at most `mA` slots of box `A` and at most `mB` slots of box `B`. -/
def CountLE (mA mB : ℕ) : Prop :=
  P.countA ≤ mA ∧ P.countB ≤ mB

/-- The alternating schedule `(AB)^m` (LC D4): `2m` slots, box `A` at the even slots and box `B`
at the odd ones. -/
def Alternating (m : ℕ) : Prop :=
  P.L = 2 * m ∧ ∀ j : Fin P.L, P.pattern j = decide (j.val % 2 = 1)

/-- The schedule as a word (`false` = `A`, `true` = `B`, as in `TCWordFit`). -/
def word : List Bool :=
  List.ofFn P.pattern

theorem countA_add_countB : P.countA + P.countB = P.L := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin P.L)))
    (fun j => P.pattern j = false)
  have h2 : (Finset.univ.filter fun j : Fin P.L => ¬ P.pattern j = false) =
      Finset.univ.filter fun j : Fin P.L => P.pattern j = true :=
    Finset.filter_congr fun j _ => by simp
  rw [h2, Finset.card_univ, Fintype.card_fin] at h
  exact h

@[simp] theorem length_word : P.word.length = P.L :=
  List.length_ofFn

/-- The slot counts are the letter counts of the word. -/
theorem slots_eq_count_word (b : Bool) : P.slots b = P.word.count b := by
  show (Finset.univ.filter fun j : Fin P.L => P.pattern j = b).card =
    (List.ofFn P.pattern).count b
  -- both sides count the multiset `univ.val.map pattern`
  rw [← Multiset.coe_count, ← Fin.univ_val_map, Multiset.count_map, Finset.card_def,
    Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun x _ => eq_comm)

theorem slots_of_word {σ : List Bool} (h : P.word = σ) (b : Bool) : P.slots b = σ.count b := by
  rw [P.slots_eq_count_word b, h]

/-- A protocol whose word has the letters of `(AB)^m` is alternating (for `TCCompile`, with
`TCWordFit.alternatingWord_length` and `alternatingWord_getElem`). -/
theorem alternating_of_word {m : ℕ} {σ : List Bool} (h : P.word = σ) (hlen : σ.length = 2 * m)
    (hget : ∀ (j : ℕ) (hj : j < σ.length), σ[j] = decide (j % 2 = 1)) : P.Alternating m := by
  have hL : P.L = σ.length := by rw [← h, length_word]
  refine ⟨hL.trans hlen, fun j => ?_⟩
  have hj : j.val < P.word.length := by rw [length_word]; exact j.2
  have h1 : P.word[j.val]'hj = P.pattern j := by simp [word]
  rw [← h1, List.getElem_of_eq h hj, hget]

variable {P}

theorem CountLE.countA_le {mA mB : ℕ} (h : P.CountLE mA mB) : P.countA ≤ mA :=
  h.1

theorem CountLE.countB_le {mA mB : ℕ} (h : P.CountLE mA mB) : P.countB ≤ mB :=
  h.2

theorem CountLE.mono {mA mB mA' mB' : ℕ} (h : P.CountLE mA mB) (hA : mA ≤ mA') (hB : mB ≤ mB') :
    P.CountLE mA' mB' :=
  ⟨h.1.trans hA, h.2.trans hB⟩

theorem Alternating.L_eq {m : ℕ} (h : P.Alternating m) : P.L = 2 * m :=
  h.1

theorem Alternating.pattern_eq {m : ℕ} (h : P.Alternating m) (j : Fin P.L) :
    P.pattern j = decide (j.val % 2 = 1) :=
  h.2 j

/-- An alternating protocol `(AB)^m` has `m` slots of box `A`. -/
theorem Alternating.countA_eq {m : ℕ} (h : P.Alternating m) : P.countA = m := by
  -- the even numbers below `2n` are `n` many
  have key : ∀ n : ℕ, ∑ k ∈ Finset.range (2 * n), (if k % 2 = 1 then 0 else 1 : ℕ) = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      split_ifs <;> omega
  have hsum : P.countA = ∑ j : Fin P.L, (if (j : ℕ) % 2 = 1 then 0 else 1 : ℕ) := by
    show (Finset.univ.filter fun j : Fin P.L => P.pattern j = false).card = _
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : (j : ℕ) % 2 = 1
    · have hp : P.pattern j = true := (h.2 j).trans (decide_eq_true hj)
      have hp' : ¬ P.pattern j = false := by rw [hp]; decide
      rw [if_pos hj, if_neg hp']
    · have hp : P.pattern j = false := (h.2 j).trans (decide_eq_false hj)
      rw [if_neg hj, if_pos hp]
  calc P.countA = ∑ j : Fin P.L, (fun k : ℕ => if k % 2 = 1 then 0 else 1) (j : ℕ) := hsum
    _ = ∑ k ∈ Finset.range P.L, (fun k : ℕ => if k % 2 = 1 then 0 else 1) k :=
        Fin.sum_univ_eq_sum_range (fun k : ℕ => if k % 2 = 1 then 0 else 1) P.L
    _ = ∑ k ∈ Finset.range (2 * m), (if k % 2 = 1 then 0 else 1 : ℕ) := by rw [h.1]
    _ = m := key m

/-- An alternating protocol `(AB)^m` has `m` slots of box `B`. -/
theorem Alternating.countB_eq {m : ℕ} (h : P.Alternating m) : P.countB = m := by
  have h1 := P.countA_add_countB
  have h2 := h.countA_eq
  have h3 := h.L_eq
  omega

/-- `Alternating m → CountLE m m` (master plan 3.3). -/
theorem Alternating.countLE {m : ℕ} (h : P.Alternating m) : P.CountLE m m :=
  ⟨h.countA_eq.le, h.countB_eq.le⟩

end Counts

/-! ### Errors -/

section Errors

variable {D : ℕ} [NeZero D] (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1)
  (hB : ∑ j, (B j)ᴴ * B j = 1)

/-- The error `½‖P[A,B] - SW[A,B]‖_◇` of a protocol (LC D4 `P.error`; the protocol form of
`TC.simulationError`). -/
def error : ℝ :=
  (P.channel A B hA hB).diamondTraceDistance (fullSwitchChannel A B hA hB)

theorem error_eq :
    P.error A B hA hB =
      (P.channel A B hA hB).diamondTraceDistance (fullSwitchChannel A B hA hB) :=
  rfl

theorem error_nonneg : 0 ≤ P.error A B hA hB :=
  diamond_nonneg _ _

theorem error_le_one : P.error A B hA hB ≤ 1 :=
  diamond_le_one _ _

/-- **`ErrLE P ε`**: the error of `P` is at most `ε` for **every** pair of complete Kraus
families on `Fin D` (LC D8; master plan 3.5, R21).  It gives `P.error A_θ B_θ ≤ ε` for every
member of every family. -/
def ErrLE (ε : ℝ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1)
    (hB : ∑ j, (B j)ᴴ * B j = 1), P.error A B hA hB ≤ ε

/-- Every protocol has error at most `1`. -/
theorem errLE_one : P.ErrLE 1 := by
  intro I J _ _ _ _ A B hA hB
  exact P.error_le_one A B hA hB

variable {P}

theorem ErrLE.error_le {ε : ℝ} (h : P.ErrLE ε) : P.error A B hA hB ≤ ε :=
  h A B hA hB

theorem ErrLE.mono {ε ε' : ℝ} (h : P.ErrLE ε) (hε : ε ≤ ε') : P.ErrLE ε' := by
  intro I J _ _ _ _ A B hA hB
  exact (h A B hA hB).trans hε

theorem ErrLE.nonneg {ε : ℝ} (h : P.ErrLE ε) : 0 ≤ ε := by
  have hU : ∑ _i : Unit, ((fun _ : Unit => (1 : CMatrix (Fin D))) _i)ᴴ *
      (fun _ : Unit => (1 : CMatrix (Fin D))) _i = 1 := by simp
  exact (P.error_nonneg _ _ hU hU).trans (h _ _ hU hU)

end Errors

/-! ### Exchanging the roles of the boxes -/

/-- Exchanging the two label types along a path, keeping the junk (the reindexing of the Kraus
operators of `swapBoxes` and `relabel`). -/
private def swapLabels (n : ℕ) (I J Z : Type) : (Fin n → J ⊕ I) × Z ≃ (Fin n → I ⊕ J) × Z where
  toFun p := (fun j => (p.1 j).swap, p.2)
  invFun p := (fun j => (p.1 j).swap, p.2)
  left_inv p := by simp
  right_inv p := by simp

section SwapBoxes

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : Protocol D In Out)

/-- LApp's `swapBoxes` (R3): the roles of the boxes are exchanged in the schedule and nothing
else changes, so `P.swapBoxes` with the boxes `(B, A)` is `P` with `(A, B)`
(`channel_swapBoxes`).  `relabel` also flips the control. -/
def swapBoxes : Protocol D In Out :=
  { P with pattern := fun j => !P.pattern j }

@[simp] theorem swapBoxes_pattern (j : Fin P.L) : P.swapBoxes.pattern j = !P.pattern j :=
  rfl

theorem slots_swapBoxes (b : Bool) : P.swapBoxes.slots b = P.slots (!b) := by
  show (Finset.univ.filter fun j : Fin P.L => (!P.pattern j) = b).card =
    (Finset.univ.filter fun j : Fin P.L => P.pattern j = !b).card
  congr 1
  refine Finset.filter_congr fun j _ => ?_
  cases P.pattern j <;> cases b <;> decide

theorem CountLE.swapBoxes {P : Protocol D In Out} {mA mB : ℕ} (h : P.CountLE mA mB) :
    P.swapBoxes.CountLE mB mA :=
  ⟨(P.slots_swapBoxes false).trans_le h.2, (P.slots_swapBoxes true).trans_le h.1⟩

private theorem swapBoxes_stepOp {I J : Type} (A : I → CMatrix (Fin D))
    (B : J → CMatrix (Fin D)) (j : Fin P.L) (k : J ⊕ I) :
    P.swapBoxes.stepOp B A j k = P.stepOp A B j k.swap := by
  show P.mid j * (boxKraus B A (!P.pattern j) k ⊗ₖ (1 : CMatrix P.Mem)) =
    P.mid j * (boxKraus A B (P.pattern j) k.swap ⊗ₖ (1 : CMatrix P.Mem))
  rw [boxKraus_swap]

private theorem swapBoxes_prefixOp {I J : Type} (A : I → CMatrix (Fin D))
    (B : J → CMatrix (Fin D)) (e : Fin P.L → J ⊕ I) (t : ℕ) :
    P.swapBoxes.prefixOp B A e t = P.prefixOp A B (fun j => (e j).swap) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases ht : t < P.L
    · rw [P.swapBoxes.prefixOp_succ B A e ht, P.prefixOp_succ A B _ ht, ih]
      exact congrArg (· * P.prefixOp A B (fun j => (e j).swap) t)
        (swapBoxes_stepOp P A B ⟨t, ht⟩ (e ⟨t, ht⟩))
    · rw [P.swapBoxes.prefixOp_succ_of_le B A e (not_lt.mp ht),
        P.prefixOp_succ_of_le A B _ (not_lt.mp ht), ih]

private theorem swapBoxes_kraus {I J : Type} (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (e : Fin P.L → J ⊕ I) (z : P.Junk) :
    P.swapBoxes.kraus B A (e, z) = P.kraus A B (fun j => (e j).swap, z) := by
  have h1 : P.swapBoxes.kraus B A (e, z) =
      krausOf P.swapBoxes.post z * P.swapBoxes.prefixOp B A e P.L * P.swapBoxes.pre :=
    rfl
  rw [h1, swapBoxes_prefixOp P A B e P.L]
  all_goals rfl

/-- With the boxes exchanged, `P.swapBoxes` is `P` (LApp `map_swapBoxes`). -/
theorem channel_swapBoxes {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1)
    (hB : ∑ j, (B j)ᴴ * B j = 1) : P.swapBoxes.channel B A hB hA = P.channel A B hA hB := by
  apply channel_ext
  rw [P.swapBoxes.channel_kraus B A hB hA, P.channel_kraus A B hA hB]
  have hk : P.swapBoxes.kraus B A = fun p => P.kraus A B (swapLabels P.L I J P.Junk p) := by
    funext p
    obtain ⟨e, z⟩ := p
    exact swapBoxes_kraus P A B e z
  rw [hk]
  exact ofKraus_equiv (swapLabels P.L I J P.Junk) (P.kraus A B)

end SwapBoxes

/-! ### Relabelling the boxes -/

section Relabel

variable {D : ℕ} (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

/-- **Box relabelling** ([S5]; "after possibly exchanging the boxes"): `swapBoxes` (the roles of
the boxes are exchanged in the schedule), and the control is flipped before `pre` and after
`post`.  With the boxes exchanged as well, the channel is conjugated by `X_C`
(`channel_relabel`), so the error is unchanged (`error_relabel`). -/
def relabel : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D) where
  L := P.L
  pattern j := !P.pattern j
  Mem := P.Mem
  Junk := P.Junk
  pre := P.pre * controlX D
  pre_iso := iso_mul P.pre_iso (controlX_isometry D)
  mid := P.mid
  mid_unitary := P.mid_unitary
  post := (controlX D ⊗ₖ (1 : CMatrix P.Junk)) * P.post
  post_iso := iso_mul (iso_kron_one (controlX_isometry D)) P.post_iso

theorem relabel_L : P.relabel.L = P.L :=
  rfl

@[simp] theorem relabel_pattern (j : Fin P.L) : P.relabel.pattern j = !P.pattern j :=
  rfl

theorem relabel_pre : P.relabel.pre = P.pre * controlX D :=
  rfl

theorem relabel_mid (j : Fin P.L) : P.relabel.mid j = P.mid j :=
  rfl

theorem relabel_post : P.relabel.post = (controlX D ⊗ₖ (1 : CMatrix P.Junk)) * P.post :=
  rfl

theorem slots_relabel (b : Bool) : P.relabel.slots b = P.slots (!b) := by
  show (Finset.univ.filter fun j : Fin P.L => (!P.pattern j) = b).card =
    (Finset.univ.filter fun j : Fin P.L => P.pattern j = !b).card
  congr 1
  refine Finset.filter_congr fun j _ => ?_
  cases P.pattern j <;> cases b <;> decide

theorem countA_relabel : P.relabel.countA = P.countB :=
  P.slots_relabel false

theorem countB_relabel : P.relabel.countB = P.countA :=
  P.slots_relabel true

/-- After relabelling, the two lists are exchanged. -/
theorem CountLE.relabel {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {mA mB : ℕ}
    (h : P.CountLE mA mB) : P.relabel.CountLE mB mA :=
  ⟨P.countA_relabel.trans_le h.2, P.countB_relabel.trans_le h.1⟩

variable {I J : Type}

private theorem relabel_stepOp (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (j : Fin P.L) (k : J ⊕ I) : P.relabel.stepOp B A j k = P.stepOp A B j k.swap := by
  show P.mid j * (boxKraus B A (!P.pattern j) k ⊗ₖ (1 : CMatrix P.Mem)) =
    P.mid j * (boxKraus A B (P.pattern j) k.swap ⊗ₖ (1 : CMatrix P.Mem))
  rw [boxKraus_swap]

private theorem relabel_prefixOp (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (e : Fin P.L → J ⊕ I) (t : ℕ) :
    P.relabel.prefixOp B A e t = P.prefixOp A B (fun j => (e j).swap) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases ht : t < P.L
    · rw [P.relabel.prefixOp_succ B A e ht, P.prefixOp_succ A B _ ht, ih]
      exact congrArg (· * P.prefixOp A B (fun j => (e j).swap) t)
        (relabel_stepOp P A B ⟨t, ht⟩ (e ⟨t, ht⟩))
    · rw [P.relabel.prefixOp_succ_of_le B A e (not_lt.mp ht),
        P.prefixOp_succ_of_le A B _ (not_lt.mp ht), ih]

/-- The Kraus operators of the relabelled protocol with the boxes exchanged: the labels are
swapped and the control is conjugated by `X_C`. -/
theorem kraus_relabel (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (e : Fin P.L → J ⊕ I) (z : P.Junk) :
    P.relabel.kraus B A (e, z) =
      controlX D * P.kraus A B (fun j => (e j).swap, z) * controlX D := by
  have h1 : P.relabel.kraus B A (e, z) =
      krausOf P.relabel.post z * P.relabel.prefixOp B A e P.L * P.relabel.pre :=
    rfl
  have h2 : P.relabel.prefixOp B A e P.L = P.prefixOp A B (fun j => (e j).swap) P.L :=
    relabel_prefixOp P A B e P.L
  have h3 : krausOf P.relabel.post z = controlX D * krausOf P.post z :=
    krausOf_kron_one_mul (controlX D) P.post z
  rw [h1, h2, h3]
  show controlX D * krausOf P.post z * P.prefixOp A B (fun j => (e j).swap) P.L *
      (P.pre * controlX D) =
    controlX D * (krausOf P.post z * P.prefixOp A B (fun j => (e j).swap) P.L * P.pre) *
      controlX D
  simp only [Matrix.mul_assoc]

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- **The channel of the relabelled protocol** with the boxes exchanged is the channel of `P`
conjugated by `X_C` (LApp `map_swapBoxes`; compare `TCDiamondOps.fullSwitch_relabel`,
`SW[B,A] = X_C ∘ SW[A,B] ∘ X_C`). -/
theorem channel_relabel (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    P.relabel.channel B A hB hA =
      (controlXChannel D).comp ((P.channel A B hA hB).comp (controlXChannel D)) := by
  apply channel_ext
  have h1 : ((P.channel A B hA hB).comp (controlXChannel D)).map =
      MatrixMap.ofKraus (fun p => P.kraus A B p * controlX D) :=
    comp_isoChannel_map (P.channel_kraus A B hA hB) (controlX D) (controlX_isometry D)
  have h2 : ((controlXChannel D).comp ((P.channel A B hA hB).comp (controlXChannel D))).map =
      MatrixMap.ofKraus (fun p => controlX D * (P.kraus A B p * controlX D)) :=
    isoChannel_comp_map h1 (controlX D) (controlX_isometry D)
  rw [h2, P.relabel.channel_kraus B A hB hA]
  have hk : P.relabel.kraus B A = fun p =>
      controlX D * (P.kraus A B (swapLabels P.L I J P.Junk p) * controlX D) := by
    funext p
    obtain ⟨e, z⟩ := p
    exact (P.kraus_relabel A B e z).trans (Matrix.mul_assoc _ _ _)
  rw [hk]
  exact ofKraus_equiv (swapLabels P.L I J P.Junk)
    (fun q => controlX D * (P.kraus A B q * controlX D))

variable [NeZero D]

/-- **Relabelling keeps the error** (LApp `simulationError_swapBoxes`): the relabelled protocol
against `(A, B)` errs as much as `P` against `(B, A)`. -/
theorem error_relabel (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    P.relabel.error A B hA hB = P.error B A hB hA := by
  rw [error_eq, error_eq, P.channel_relabel B A hB hA]
  exact diamond_relabel _ A B hA hB

theorem errLE_relabel_iff {ε : ℝ} : P.relabel.ErrLE ε ↔ P.ErrLE ε := by
  constructor
  · intro h I J _ _ _ _ A B hA hB
    rw [← P.error_relabel B A hB hA]
    exact h B A hB hA
  · intro h I J _ _ _ _ A B hA hB
    rw [P.error_relabel A B hA hB]
    exact h B A hB hA

/-- Relabelling keeps `ErrLE` (the `errLE_relabel` of the `TCCompile` row). -/
theorem ErrLE.relabel {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε : ℝ}
    (h : P.ErrLE ε) : P.relabel.ErrLE ε :=
  P.errLE_relabel_iff.2 h

end Relabel

end Protocol

end

end Indefinite.TC
