import Indefinite.LCSelector
import Indefinite.TCTreeOps
import Indefinite.TCDiamondOps

/-!
# LC glue: the selector gadget and the reduction of trees (`LCGadget`)

**Paper.**  Appendix B (`force.tex`, `sec:completion`, the paragraph "Finally we can store the
choice of box in the input to a single channel"): the channel `E` with Kraus operators
`|1⟩⟨0| ⊗ A_i` and `|0⟩⟨1| ⊗ B_j` is realised by measuring the selector qubit, calling the
indicated box and flipping the selector; so every ordinary query to `E` costs one call to the
selected box, and the encoding and the final decoding cannot increase the diamond distance.
Section 3 (`lower.tex`, the paragraph on identical boxes: store the desired control in a
selector, let one channel measure it, apply `A` on `0` or `B` on `1`, then flip it).  Theorem 2
(`intro.tex`, `thm:simulation-summary`): the lower bound holds even when `A = B` and the control
starts in `|+⟩`.  The paper does not spell out the tree-level construction; here the dimension
is halved directly, with at most one unused level (`LCSelectorA`; FL-12, FL-30, gaps P48–P49).

**Plan.**  Tier C outline Part 5.4 (row `LCGadget`: `gadget`, `reduceTree`,
`selector_reduction`) and requirement X20; lower-bound outline D15, claim C52 with its proof
(step 1 is `TCTreeOps`: `subst`, `mapOut` and ICO `prepend`; steps 2–3 are the gadget and its
identity; step 4 is the reduction; steps 5–6 are `TC.diamond_sandwich_le` of `TCDiamondOps`),
flags FL-12, FL-30 and §5.5 (`LCGadget`).  Imports `LCSelector` (`selE`, `selE_complete`,
`encCh`, `decCh`, `selector_channel` and, through `LCSelectorA`, the sector isometries `secIso`,
`selUnusedProj`, `selEmb`), `TCTreeOps` and `TCDiamondOps`.  Consumer: `LCMain` (C58 step 3, for
`d ≥ d₀`, through `reduceTree_errLE`).

## Conventions

* `d` is the physical dimension, `D' = d / 2` the dimension of the reduced problem,
  `r = d % 2 ≤ 1` the number of unused levels, `e = selEquiv d` (`LCSelectorA`).  Sector `c` is
  the range of `secIso d c : |x⟩ ↦ |e⁻¹(inl (c, x))⟩`; the unused level `u` is
  `e⁻¹(inr u)`, with projector `selUnusedProj d u`.
* `[NeZero (d / 2)]` (that is, `2 ≤ d`; `neZero_half_of_two_le`) is assumed wherever a channel
  into `Fin (d / 2) × M` is built: the gadget parks the unused level at `|0⟩` of `Fin (d / 2)`,
  and the decoder `decCh d` needs it as well.  The plus error on `Fin d` needs `[NeZero d]`
  (`Nonempty (Fin d)` for the diamond distance); both instances are binders, as in `LCMain`.
* `QTree H O q B` (local notation) is `ICO.BudgetQueryTree.Tree H O q B`; `T.channel F G` runs
  `T` with box `A = F` (`query false`) and box `B = G` (`query true`); `Φ.comp Ψ` applies `Ψ`
  first.  The oracles are `oracleChannel (M := M) A hA = A ⊗ id_M`.
* Errors are the `TC` mirrors: `TC.simulationError` (full trees, against `SW[A,B]`) and
  `TC.plusError` (plus trees, against `plusSwitchChannel A A`), which is definitionally the
  inline hypothesis of the frozen `simulation_lower_bound_plus`.

## The gadget (C52 step 2, in a simplified form)

The plan measures the sector projectively on `Fin d × M` and then maps sector `c` to the reduced
register by a channel `toH c` (with measure-and-prepare terms outside sector `c`).  Here the two
steps are merged: the instrument `secInstr d M : Fin d × M → Fin (d / 2) × M` with outcomes
`Fin 2 ⊕ Fin (d % 2)` has the operators (`secOp`)
* `inl c`: `(secIso d c)ᴴ ⊗ 1_M` (read the data of sector `c`),
* `inr u`: `|0⟩⟨e⁻¹(inr u)| ⊗ 1_M` (the unused level, parked at `|0⟩`),

which resolve the identity by `sector_resolution` (`secOp_complete`).  The branches
(`gadgetBranch`), all of budget `1`, are
* `inl c`: call box `A` if `c = 0` and box `B` if `c = 1` (`query (decide (c = 1))`), then
  `fromH d M c` writes the data into sector `1 - c` (the selector flip): the plan's `fromH c`;
* `inr u`: no call; `unusedCh d M u` (Kraus operators `|e⁻¹(inr u)⟩⟨x| ⊗ 1_M`, `x : Fin D'`)
  moves the parked state back to the unused level.

So the branch `inl 0` has the Kraus operators `(secIso d 1 · A_i · (secIso d 0)ᴴ) ⊗ 1 =
selE d A B (inl (inl i)) ⊗ 1`, the branch `inl 1` has `selE d A B (inl (inr j)) ⊗ 1`, and the
branch `inr u` has the single operator `selUnusedProj d u ⊗ 1 = selE d A B (inr u) ⊗ 1` (the
other parked terms vanish): this is `gadget_map`.  The memory `M` is not enlarged.

## Main statements

* Pieces: `secWrite` (with `secWrite_isometry`), `fromH` (`fromH_apply`), `unusedKraus`
  (`unusedKraus_complete`), `unusedCh` (`unusedCh_map`), `secOp` (`secOp_inl`, `secOp_inr`,
  `secOp_complete`), `secInstr`, `gadgetBranch`, `gadget`.
* `gadget_channel_apply`: the channel of the gadget for arbitrary boxes `F`, `G`, branch by
  branch.  Kraus products: `secWrite_mul_kron_mul_secOp` (sector branches) and
  `unusedKraus_mul_secOp` (unused branch: only `x = 0` survives).
* `gadget_map` (**C52 step 3**): `(gadget d M).channel (oracle A) (oracle B) =
  oracle (selE d A B)`.
* `reduceTree T = prepend (encCh d) (mapOut (decCh d) (subst g g T))` with `g = gadget d M`
  (**C52 step 4**): a plus tree of budget `q` on `Fin d` becomes a full tree of budget `q` on
  `Fin (d / 2)` with the same memory.  `reduceTree_channel` (any boxes) and `reduceTree_map`
  (`Dec ∘ T(oracle E, oracle E) ∘ Enc`, `E = selE d A B`).
* `selector_reduction` (**C52**): `simulationError (reduceTree T) A B ≤ plusError T E`.
* `reduceTree_errLE` (C52, "in particular"): plus error at most `ε` for every channel on
  `Fin d` gives error at most `ε` for every pair on `Fin (d / 2)`, in the binder form of
  `TC.PairsBoundStatement`.
* Helper (namespace `LCGadgetAux`): `sum_kron_one` (`(∑ X_k) ⊗ 1 = ∑ (X_k ⊗ 1)`; Mathlib has no
  `sum_kronecker`).

How `LCMain` uses this (lower-core §5.5, proof of `lower_bound_plus_of`, case `d ≥ d₀`):
`haveI : NeZero (d / 2) := neZero_half_of_two_le hd`, then `reduceTree_errLE tree hplus` (the
frozen plus hypothesis `hplus` is accepted as it is) is the error hypothesis of
`PairsBoundStatement` at `D := d / 2`, for the tree `reduceTree tree` of the same budget `q`.

## Proof route

Everything here is proved (`secOp_complete` uses `sector_resolution` of `LCSelectorA`).
Route for `gadget_map`: `TC.channel_ext`, `LinearMap.ext`, `gadget_channel_apply`,
`Fin.sum_univ_two` on the left (the box choice
`if (0 : Fin 2) = 1 then G else F` reduces by `if_neg`/`if_pos`), `TC.oracleChannel_map`,
`TC.ofKraus_apply` and `Fintype.sum_sum_type` (twice) on the right.  Sector terms (private
helper `sector_branch_map`): `fromH_apply`, `TC.oracleChannel_map`, `TC.ofKraus_apply`,
`Matrix.mul_sum`, `Matrix.sum_mul`; regroup each term as `(W K S) ρ (W K S)ᴴ`
(`Matrix.mul_assoc`, `Matrix.conjTranspose_mul`) through `secWrite_mul_kron_mul_secOp`, then
`selE_inl_inl`, `selE_inl_inr` (`1 - 0 = 1` and `1 - 1 = 0` in `Fin 2`, by `decide`).  Unused
terms (private helper `unused_branch_map`): `unusedCh_map`, `TC.ofKraus_apply`, regroup,
`unusedKraus_mul_secOp`, `Finset.sum_ite_eq'`, then `selE_inr`.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT
open ICO.EmbeddingChannels (krausChannel)

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree` (the root namespace
already has a `Tree`, so that namespace is not opened). -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite.LC
noncomputable section

/-! ### A helper on Kronecker products -/

namespace LCGadgetAux

/-- `(∑ₖ X k) ⊗ 1 = ∑ₖ (X k ⊗ 1)`. -/
theorem sum_kron_one {ι n m R : Type*} [DecidableEq R] (s : Finset ι) (X : ι → Matrix n m ℂ) :
    (∑ k ∈ s, X k) ⊗ₖ (1 : Matrix R R ℂ) = ∑ k ∈ s, X k ⊗ₖ (1 : Matrix R R ℂ) := by
  ext a b
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

end LCGadgetAux

/-! ### Writing into a sector, and returning to the unused level -/

section Pieces

variable (d : ℕ) (M : Type) [Fintype M] [DecidableEq M]

/-- The isometry `|x, m⟩ ↦ |e⁻¹(inl (c, x)), m⟩` of `Fin (d / 2) × M` onto sector `c` (with the
memory untouched). -/
def secWrite (c : Fin 2) : Matrix (Fin d × M) (Fin (d / 2) × M) ℂ :=
  secIso d c ⊗ₖ (1 : CMatrix M)

theorem secWrite_isometry (c : Fin 2) : (secWrite d M c)ᴴ * secWrite d M c = 1 := by
  unfold secWrite
  exact TC.iso_kron_one (secIso_isometry d c)

/-- The plan's `fromH c` (C52 step 2): after the call of the branch for sector `c`, write the
data into sector `1 - c` (the selector flip). -/
def fromH (c : Fin 2) : Channel (Fin (d / 2) × M) (Fin d × M) :=
  TC.isoChannel (secWrite d M (1 - c)) (secWrite_isometry d M (1 - c))

theorem fromH_apply (c : Fin 2) (X : CMatrix (Fin (d / 2) × M)) :
    (fromH d M c).map X = secWrite d M (1 - c) * X * (secWrite d M (1 - c))ᴴ :=
  TC.isoChannel_apply _ _ X

/-- The Kraus operators `|e⁻¹(inr u)⟩⟨x| ⊗ 1_M` (`x : Fin (d / 2)`) of `unusedCh d M u`: discard
the reduced data and prepare the unused level `u`. -/
def unusedKraus (u : Fin (d % 2)) (x : Fin (d / 2)) : Matrix (Fin d × M) (Fin (d / 2) × M) ℂ :=
  Matrix.single ((selEquiv d).symm (Sum.inr u)) x (1 : ℂ) ⊗ₖ (1 : CMatrix M)

theorem unusedKraus_complete (u : Fin (d % 2)) :
    ∑ x, (unusedKraus d M u x)ᴴ * unusedKraus d M u x = 1 := by
  simp only [unusedKraus, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_single, star_one,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.single_mul_single_same,
    mul_one]
  rw [← LCGadgetAux.sum_kron_one, Matrix.sum_single_one, Matrix.one_kronecker_one]

/-- The unused branch of the gadget: return the parked state to the unused level `u`
(the channel `ρ ↦ |e⁻¹(inr u)⟩⟨e⁻¹(inr u)| ⊗ Tr_{Fin (d / 2)} ρ`). -/
def unusedCh (u : Fin (d % 2)) : Channel (Fin (d / 2) × M) (Fin d × M) :=
  krausChannel (unusedKraus d M u) (unusedKraus_complete d M u)

theorem unusedCh_map (u : Fin (d % 2)) :
    (unusedCh d M u).map = MatrixMap.ofKraus (unusedKraus d M u) :=
  rfl

end Pieces

/-! ### The gadget (C52 steps 2–3) -/

section Gadget

variable (d : ℕ) [NeZero (d / 2)] (M : Type) [Fintype M] [DecidableEq M]

/-- The operators of the sector instrument: on outcome `inl c` read the data of sector `c`
(`(secIso d c)ᴴ ⊗ 1_M`); on outcome `inr u` park the unused level `u` at `|0⟩`
(`|0⟩⟨e⁻¹(inr u)| ⊗ 1_M`). -/
def secOp : Fin 2 ⊕ Fin (d % 2) → Matrix (Fin (d / 2) × M) (Fin d × M) ℂ
  | Sum.inl c => (secIso d c)ᴴ ⊗ₖ (1 : CMatrix M)
  | Sum.inr u =>
      Matrix.single (0 : Fin (d / 2)) ((selEquiv d).symm (Sum.inr u)) (1 : ℂ) ⊗ₖ (1 : CMatrix M)

omit [Fintype M] in
@[simp] theorem secOp_inl (c : Fin 2) :
    secOp d M (Sum.inl c) = (secIso d c)ᴴ ⊗ₖ (1 : CMatrix M) :=
  rfl

omit [Fintype M] in
@[simp] theorem secOp_inr (u : Fin (d % 2)) :
    secOp d M (Sum.inr u) =
      Matrix.single (0 : Fin (d / 2)) ((selEquiv d).symm (Sum.inr u)) (1 : ℂ) ⊗ₖ
        (1 : CMatrix M) :=
  rfl

/-- The sector operators resolve the identity (`sector_resolution`). -/
theorem secOp_complete : ∑ σ, (secOp d M σ)ᴴ * secOp d M σ = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [secOp_inl, secOp_inr, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_single, star_one,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.single_mul_single_same, mul_one]
  rw [← LCGadgetAux.sum_kron_one, ← LCGadgetAux.sum_kron_one, ← Matrix.add_kronecker]
  have h := sector_resolution d
  unfold selUnusedProj at h
  rw [h, Matrix.one_kronecker_one]

/-- The sector instrument of the gadget (C52 step 2, merged with the plan's `toH`): measure the
sector (`inl c` for sector `c`, `inr u` for the unused level) and read the data into the reduced
register `Fin (d / 2) × M`. -/
def secInstr :
    ICO.InstrumentCompression.Instrument (Fin d × M) (Fin (d / 2) × M) (Fin 2 ⊕ Fin (d % 2)) where
  op := secOp d M
  complete := secOp_complete d M

theorem secInstr_op : (secInstr d M).op = secOp d M :=
  rfl

/-- The branches of the gadget, each of budget `1`: for sector `c` call box `A` (`c = 0`) or box
`B` (`c = 1`) and write the result into sector `1 - c`; for the unused level make no call and
return the state to the unused level. -/
def gadgetBranch :
    Fin 2 ⊕ Fin (d % 2) → QTree (Fin (d / 2) × M) (Fin d × M) 1 (Fin (d / 2) × M)
  | Sum.inl c => .query (decide (c = 1)) (.stop (fromH d M c))
  | Sum.inr u => .stop (unusedCh d M u)

omit [NeZero (d / 2)] in
@[simp] theorem gadgetBranch_inl (c : Fin 2) :
    gadgetBranch d M (Sum.inl c) = .query (decide (c = 1)) (.stop (fromH d M c)) :=
  rfl

omit [NeZero (d / 2)] in
@[simp] theorem gadgetBranch_inr (u : Fin (d % 2)) :
    gadgetBranch d M (Sum.inr u) = .stop (unusedCh d M u) :=
  rfl

/-- **The selector gadget** (C52 step 2): one query to the selector channel `E(A,B)` of
`LCSelector`, realised with at most one call to `A` or `B`.  Its query register is the reduced
register `Fin (d / 2) × M`; its input and output are `Fin d × M`, the query register of the
plus tree. -/
def gadget : QTree (Fin (d / 2) × M) (Fin d × M) 1 (Fin d × M) :=
  .node (secInstr d M) (gadgetBranch d M)

/-- The channel of the gadget for arbitrary boxes `F` (box `A`) and `G` (box `B`), branch by
branch. -/
theorem gadget_channel_apply (F G : Channel (Fin (d / 2) × M) (Fin (d / 2) × M))
    (ρ : CMatrix (Fin d × M)) :
    ((gadget d M).channel F G).map ρ =
      ∑ c : Fin 2, (fromH d M c).map ((if c = 1 then G else F).map
          (secOp d M (Sum.inl c) * ρ * (secOp d M (Sum.inl c))ᴴ)) +
        ∑ u : Fin (d % 2), (unusedCh d M u).map
          (secOp d M (Sum.inr u) * ρ * (secOp d M (Sum.inr u))ᴴ) := by
  rw [gadget, TC.tree_node_channel]
  change ICO.InstrumentCompression.adaptiveMap (secInstr d M) _ ρ = _
  rw [ICO.InstrumentCompression.adaptiveMap_apply, Fintype.sum_sum_type]
  simp only [secInstr_op, gadgetBranch_inl, gadgetBranch_inr, TC.tree_query_channel,
    TC.tree_stop_channel, TC.channel_comp_map, LinearMap.comp_apply, decide_eq_true_eq]

/-- The Kraus operators of a sector branch: read sector `c`, apply `X` (with the memory
untouched), write into sector `1 - c`. -/
theorem secWrite_mul_kron_mul_secOp (c : Fin 2) (X : CMatrix (Fin (d / 2))) :
    secWrite d M (1 - c) * (X ⊗ₖ (1 : CMatrix M)) * secOp d M (Sum.inl c) =
      (secIso d (1 - c) * X * (secIso d c)ᴴ) ⊗ₖ (1 : CMatrix M) := by
  simp only [secOp_inl, secWrite, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- The Kraus operators of the unused branch: of the parked terms only `x = 0` survives, and it
is the projector on the unused level. -/
theorem unusedKraus_mul_secOp (u : Fin (d % 2)) (x : Fin (d / 2)) :
    unusedKraus d M u x * secOp d M (Sum.inr u) =
      if x = 0 then selUnusedProj d u ⊗ₖ (1 : CMatrix M) else 0 := by
  rw [secOp_inr, unusedKraus, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  split_ifs with hx
  · subst hx
    rw [Matrix.single_mul_single_same, mul_one]
    rfl
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ hx, Matrix.zero_kronecker]

/-- A sector branch of the gadget with the box `oracle X`: read sector `c`, apply `X` (memory
untouched), write into sector `1 - c`.  Its Kraus operators are
`(secIso d (1 - c) * X k * (secIso d c)ᴴ) ⊗ 1` (`secWrite_mul_kron_mul_secOp`). -/
private theorem sector_branch_map (c : Fin 2) {K : Type} [Fintype K] [DecidableEq K]
    (X : K → CMatrix (Fin (d / 2))) (hX : ∑ k, (X k)ᴴ * X k = 1) (ρ : CMatrix (Fin d × M)) :
    (fromH d M c).map ((ICO.AllChannelDilation.oracleChannel (M := M) X hX).map
        (secOp d M (Sum.inl c) * ρ * (secOp d M (Sum.inl c))ᴴ)) =
      ∑ k, ((secIso d (1 - c) * X k * (secIso d c)ᴴ) ⊗ₖ (1 : CMatrix M)) * ρ *
        ((secIso d (1 - c) * X k * (secIso d c)ᴴ) ⊗ₖ (1 : CMatrix M))ᴴ := by
  rw [fromH_apply, TC.oracleChannel_map, TC.ofKraus_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← secWrite_mul_kron_mul_secOp d M c (X k)]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The unused branch of the gadget: of the parked terms only `x = 0` survives
(`unusedKraus_mul_secOp`), and the branch is conjugation by `selUnusedProj d u ⊗ 1`. -/
private theorem unused_branch_map (u : Fin (d % 2)) (ρ : CMatrix (Fin d × M)) :
    (unusedCh d M u).map (secOp d M (Sum.inr u) * ρ * (secOp d M (Sum.inr u))ᴴ) =
      (selUnusedProj d u ⊗ₖ (1 : CMatrix M)) * ρ *
        (selUnusedProj d u ⊗ₖ (1 : CMatrix M))ᴴ := by
  rw [unusedCh_map, TC.ofKraus_apply]
  have h : ∀ x : Fin (d / 2),
      unusedKraus d M u x * (secOp d M (Sum.inr u) * ρ * (secOp d M (Sum.inr u))ᴴ) *
          (unusedKraus d M u x)ᴴ =
        if x = 0 then
          (selUnusedProj d u ⊗ₖ (1 : CMatrix M)) * ρ * (selUnusedProj d u ⊗ₖ (1 : CMatrix M))ᴴ
        else 0 := by
    intro x
    have e : unusedKraus d M u x * (secOp d M (Sum.inr u) * ρ * (secOp d M (Sum.inr u))ᴴ) *
          (unusedKraus d M u x)ᴴ =
        (unusedKraus d M u x * secOp d M (Sum.inr u)) * ρ *
          (unusedKraus d M u x * secOp d M (Sum.inr u))ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [e, unusedKraus_mul_secOp]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

/-- **C52 step 3 (gadget identity).**  With the boxes `A ⊗ id_M` and `B ⊗ id_M` on the reduced
register, the gadget is one query to the selector channel `E(A,B) = selE d A B` on `Fin d`:
`(gadget d M).channel (oracle A) (oracle B) = oracle (selE d A B)`. -/
theorem gadget_map {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin (d / 2))) (B : J → CMatrix (Fin (d / 2)))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (gadget d M).channel (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
        (ICO.AllChannelDilation.oracleChannel (M := M) B hB) =
      ICO.AllChannelDilation.oracleChannel (M := M) (selE d A B) (selE_complete d A B hA hB) := by
  refine TC.channel_ext (LinearMap.ext fun ρ => ?_)
  have h10 : (1 : Fin 2) - 0 = 1 := by decide
  have h11 : (1 : Fin 2) - 1 = 0 := by decide
  rw [gadget_channel_apply, Fin.sum_univ_two, if_neg (show ¬ ((0 : Fin 2) = 1) by decide),
    if_pos (rfl : (1 : Fin 2) = 1), sector_branch_map d M 0 A hA ρ,
    sector_branch_map d M 1 B hB ρ, TC.oracleChannel_map, TC.ofKraus_apply,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [unused_branch_map, selE_inl_inl, selE_inl_inr, selE_inr, h10, h11]

end Gadget

/-! ### The reduction of trees (C52) -/

section Reduce

variable {d : ℕ} [NeZero (d / 2)] {M : Type} [Fintype M] [DecidableEq M] {q : ℕ}

/-- **The reduced circuit** (C52 step 4).  A plus tree `T` on `Fin d` (input the target, output
control ⊗ target, both boxes the selector channel) becomes a full tree on `Fin (d / 2)` with the
same memory and the same budget `q`: encode the control into the selector (`encCh d`), run `T`
with every query replaced by the gadget (`TC.subst`), decode at every leaf (`TC.mapOut`,
`decCh d`). -/
def reduceTree (T : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) :
    QTree (Fin (d / 2) × M) (Fin 2 × Fin (d / 2)) q (Fin 2 × Fin (d / 2)) :=
  ICO.C6ChoiceCompiler.prepend (encCh d)
    (TC.mapOut (decCh d) (TC.subst (gadget d M) (gadget d M) T))

/-- The channel of the reduced circuit for arbitrary boxes: `Dec ∘ T(g, g) ∘ Enc`, where `g` is
the channel of the gadget. -/
theorem reduceTree_channel (T : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    (F G : Channel (Fin (d / 2) × M) (Fin (d / 2) × M)) :
    (reduceTree T).channel F G =
      (decCh d).comp ((T.channel ((gadget d M).channel F G) ((gadget d M).channel F G)).comp
        (encCh d)) := by
  rw [reduceTree, TC.tree_prepend_channel, TC.mapOut_map, TC.subst_map, TC.channel_comp_assoc]

/-- **C52 step 4**: with the boxes `A`, `B` on `Fin (d / 2)` the reduced circuit is
`Dec ∘ T(oracle E, oracle E) ∘ Enc` with `E = selE d A B`. -/
theorem reduceTree_map (T : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin (d / 2))) (B : J → CMatrix (Fin (d / 2)))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (reduceTree T).channel (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
        (ICO.AllChannelDilation.oracleChannel (M := M) B hB) =
      (decCh d).comp ((T.channel
          (ICO.AllChannelDilation.oracleChannel (M := M) (selE d A B) (selE_complete d A B hA hB))
          (ICO.AllChannelDilation.oracleChannel (M := M) (selE d A B)
            (selE_complete d A B hA hB))).comp (encCh d)) := by
  rw [reduceTree_channel, gadget_map d M A B hA hB]

/-- **C52 (selector reduction).**  The error of the reduced circuit against `SW[A,B]` is at most
the plus error of `T` at the selector channel `E = selE d A B`: by `selector_channel`
(`SW[A,B] = Dec ∘ plusSwitch(E, E) ∘ Enc`) and `TC.diamond_sandwich_le` (the encoding along
`selEmb d` and the decoding cannot increase the diamond distance). -/
theorem selector_reduction [NeZero d] (T : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin (d / 2))) (B : J → CMatrix (Fin (d / 2)))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    TC.simulationError (reduceTree T) A B hA hB ≤
      TC.plusError T (selE d A B) (selE_complete d A B hA hB) := by
  unfold TC.simulationError TC.plusError
  rw [reduceTree_map, ← selector_channel d A B hA hB]
  exact TC.diamond_sandwich_le (selEmb d) _ _ (encCh d) (decCh d)

/-- **C52, "in particular"** (the form used by `LCMain`): if the plus tree `T` has plus error at
most `ε` for every channel on `Fin d`, then the reduced circuit, of the same budget `q`, has error
at most `ε` for every pair of channels on `Fin (d / 2)`.  The conclusion is the error hypothesis
of `TC.PairsBoundStatement` at `D = d / 2`. -/
theorem reduceTree_errLE [NeZero d] (T : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) {ε : ℝ}
    (h : ∀ {I : Type} [Fintype I] [DecidableEq I] (A : I → CMatrix (Fin d))
      (hA : ∑ i, (A i)ᴴ * A i = 1), TC.plusError T A hA ≤ ε) :
    ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (A : I → CMatrix (Fin (d / 2))) (B : J → CMatrix (Fin (d / 2)))
      (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
      TC.simulationError (reduceTree T) A B hA hB ≤ ε := by
  intro I J _ _ _ _ A B hA hB
  exact (selector_reduction T A B hA hB).trans (h (selE d A B) (selE_complete d A B hA hB))

end Reduce

end
end Indefinite.LC
