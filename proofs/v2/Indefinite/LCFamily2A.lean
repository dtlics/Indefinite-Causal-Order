import Indefinite.LCErrorTests
import Indefinite.LCHaar
import Indefinite.TCGramBox
import Mathlib.Tactic.Module

/-!
# Regime-2 family, part A: labels, hidden parameters, flows and the bias (`LCFamily2A`)

First part of `LCFamily2`, split off for length.  Consumers import `LCFamily2`, which imports
this file and builds the boxes `boxA2`, `boxB2` from the objects defined here.

**Paper.**  Appendix B, `sec:follow`: eq. `(rotations)` ("For independent hidden Haar pairs
`G_h, U_h, V_h` ..."; "On ordinary paths each box flips `h` by its own fresh fair bit.  Denote
the signs of these flips by `x` at `A` and `y` at `B`"), the marks (`A` stops on `⊥`; the data
are returned "rotated by `W_{h̃}` for a new hidden Haar pair") and the bias ("To implement the
bias it suffices to act on the two environment registers with `√(I + τ x_s H_{u_s} Y_{v_s}ᵀ)`
before tracing it out").  Appendix B, `app:variation`, eq. `(family)`: "The two paths occur in
the same operator", the key and the coins are fresh on each call.  Section 3, eq. `(private)`:
the two environment registers `u, v` of a call.

**Plan.**  Tier C outline Part 5.2 (row `LCFamily2`: LC D13, C34, C36(a)(b), LApp
[H1]), 3.3 (`TC.EnvBox`; the registers `HasData` of `TCRegisters`) and R15, R29;
lower-bound outline D9 (variations), D13 (the regime-2 family), D14 (sign registers; the
registers `u_i, v_i`), C36 and 5.4 (`LCFamily2`: `Theta2`, `Lab2`, `biasCoeffs`, `bias_sq`);
lower-bound appendix outline Def D.1, D.2 and [H1](1)-(2).

## Contents

* `Lab2 k`, the environment labels of both regime-2 boxes: `ord f u v` (an ordinary call on
  either path: the flip bit `f` and the private-wire registers `u, v`), `mark f u v` (a mark),
  `bot`, `unused`; `Lab2.sum_univ`, the predicates `isMark`, `isOrd`, the sign
  `Lab2.sign = (-1)^f`, the data fields `Lab2.uField`, `Lab2.vField` (lawful, independent)
  and the instance `TC.HasData (Lab2 k) k` (`slotIn s` is `u_s`, `slotOut s` is `v_s`).
* `Theta2 k = (Pair × Pair) × (Pair × Pair)` with accessors `θ.G, θ.U, θ.V, θ.W`, the matrices
  `gate2 P h` of the members of a pair, and the law `haar2 k` (four independent Haar pairs).
* The four variations of D9 on `Theta2 k`: `uFlow2 L`, `vFlow2 L`, `wFlow2 L` (right
  multiplication, `P_h ↦ P_h e^{iz(-1)^h L}`) and `gFlow2 L` (`G_h ↦ e^{iz(-1)^h Lᵀ} G_h`), with
  `_apply`, `_mp` (measure preserving), `_zero`, `_add` and continuity.
* The bias: `biasCoeffs τ = (α, β)` with `α, β = (√(1+τ) ± √(1-τ))/2`, `bias_sq` (D13:
  `(α + βX)² = 1 + τX` for an involution `X`); the mark projector `markProj k`, the mark
  observable `markX H Y` (`x̂ H_u Y_vᵀ` on the mark labels, `0` elsewhere) and the bias operator
  `biasOp τ H Y = (1 - Π^mark) + Π^mark (α + β X)` (C38.1's `Q_s`), with
  `biasOp_mul_self : Q_τ² = 1 + τ markX` and `biasOp_markProj_biasOp : Q_τ Π^mark Q_τ =
  Π^mark + τ markX` for `τ ∈ [-1, 1]`.

## Conventions

* Labels.  The ordinary outward and return branches of a box share the label `ord f u v`, as
  in the private wire `LCBell.wireKraus` (D3: "labels `(u,v)` shared by both paths"): outward,
  `u` holds the input and `v` is Bell-paired with the output; on the return, `v` holds the
  input and `u` is Bell-paired with the output.  The flip bit `f : Fin 2` (sign
  `flowSign f = (-1)^f`) maps the qubit `h` to `h + f` (addition in `Fin 2` is XOR).  A mark
  stores the input in `u` and Bell-pairs `v` with its output, as an ordinary outward call does.
* `TC.HasData (Lab2 k) k`: the input field is `u` and the output field is `v` on the ordinary
  and the mark labels (absent on `bot`, `unused`).  So `TCRegisters`' `slotIn s` is the register
  `u_s` and `slotOut s` the register `v_s`, the names used by the regime-2 tests (`J_s(R)` on
  `u_s`, `E_{st}` on `v_s v_t`).  On a return the box stores its input in `v_s`.
* `markX H Y (mark f u v) (mark f' u' v') = [f = f'] (-1)^f H_{u u'} (Yᵀ)_{v v'}`, `0` on all
  other pairs of labels; `markProj k` is the diagonal projector on the mark labels.
* Scalars are complex: `((biasCoeffs τ).1 : ℂ) • …`, `(τ : ℂ) • …`.

## Proof route

* `Lab2.sum_univ`: through `LCFamily2AAux.lab2Equiv` (as `WireLab.sum_univ` in `LCBell`).
* Lenses: `cases l` and `rfl` or `simp_all [Lab2.uField]`.
* Flows: `rightFlow_mp`, `leftFlow_mp` with `mp_prod_left`, `mp_prod_right` (`LCHaar`);
  `rightFlow_zero`, `rightFlow_add`, `Prod.map_comp_map`; `continuous_rightFlow` composed with
  the projections.
* `biasCoeffs_sq_add`, `biasCoeffs_two_mul`: `Real.sq_sqrt` for `1 ± τ ≥ 0`, then
  `linear_combination`.  `bias_sq`: expand (`add_mul`, `mul_add`, `Matrix.smul_mul`,
  `Matrix.mul_smul`, `smul_smul`), `module`, then the two scalar identities.
* `markX_isHermitian`, `markX_mul_self`, `markProj_mul_markX`: entrywise, `Lab2.sum_univ` and
  `cases` on the labels; `pauli_isHermitian` (`IsHermitian.apply`), `pauli_mul_self` and
  `pauli_transpose_mul_self` (`LCPauli`) for the sums over `u''`, `v''`.
* `biasOp_mul_self`, `biasOp_markProj_biasOp`: with `P := markProj k`, `X := markX H Y`:
  `P² = P`, `PX = XP = X`, `X² = P`; expand and use `α² + β² = 1`, `2αβ = τ`.

Private helpers go in the namespace `Indefinite.LC.LCFamily2AAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LC

noncomputable section

/-! ### Environment labels -/

/-- The environment labels of the regime-2 boxes (LC D13, LApp [H1]).  Both boxes use this
type; box `B` never marks, so its mark branches are zero. -/
inductive Lab2 (k : ℕ) : Type
  /-- An ordinary call, on either path: the flip bit `f` (sign `(-1)^f`) and the private-wire
  registers `(u, v)`.  Outward, `u` stores the input and `v` is Bell-paired with the output;
  on the return, `v` stores the input and `u` is Bell-paired with the output. -/
  | ord (f : Fin 2) (u v : TC.Dat k)
  /-- A mark (box `A`, outward path, output on `⊥`): the flip bit `f`, the stored input `u`
  and the register `v` Bell-paired with the output. -/
  | mark (f : Fin 2) (u v : TC.Dat k)
  /-- The label of inputs already on path `⊥`. -/
  | bot
  /-- The label of inputs on the unused levels. -/
  | unused
  deriving DecidableEq, Fintype

namespace LCFamily2AAux

/-- `Lab2 k ≃ (Fin 2 × Dat k × Dat k) ⊕ ((Fin 2 × Dat k × Dat k) ⊕ (Unit ⊕ Unit))`. -/
def lab2Equiv (k : ℕ) :
    Lab2 k ≃ (Fin 2 × TC.Dat k × TC.Dat k) ⊕ ((Fin 2 × TC.Dat k × TC.Dat k) ⊕ (Unit ⊕ Unit)) where
  toFun l := match l with
    | .ord f u v => Sum.inl (f, u, v)
    | .mark f u v => Sum.inr (Sum.inl (f, u, v))
    | .bot => Sum.inr (Sum.inr (Sum.inl ()))
    | .unused => Sum.inr (Sum.inr (Sum.inr ()))
  invFun s := match s with
    | Sum.inl q => .ord q.1 q.2.1 q.2.2
    | Sum.inr (Sum.inl q) => .mark q.1 q.2.1 q.2.2
    | Sum.inr (Sum.inr (Sum.inl _)) => .bot
    | Sum.inr (Sum.inr (Sum.inr _)) => .unused
  left_inv l := by cases l <;> rfl
  right_inv s := by rcases s with q | q | x | x <;> rfl

/-- The two flip signs cancel: `∑_f (-1)^f = 0` (the fair sign behind C36(a)). -/
theorem sum_flowSign : ∑ f : Fin 2, (flowSign f : ℂ) = 0 := by
  simp [Fin.sum_univ_two]

end LCFamily2AAux

namespace Lab2

variable {k : ℕ}

/-- Sums over the labels. -/
theorem sum_univ {M : Type*} [AddCommMonoid M] (g : Lab2 k → M) :
    ∑ l, g l = (∑ f, ∑ u, ∑ v, g (.ord f u v)) + (∑ f, ∑ u, ∑ v, g (.mark f u v)) + g .bot +
      g .unused := by
  rw [← (LCFamily2AAux.lab2Equiv k).symm.sum_comp g]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique, add_assoc]
  rfl

/-- `true` exactly on the mark labels. -/
def isMark : Lab2 k → Bool
  | .mark _ _ _ => true
  | _ => false

/-- `true` exactly on the ordinary labels. -/
def isOrd : Lab2 k → Bool
  | .ord _ _ _ => true
  | _ => false

/-- The sign `(-1)^f` of the flip recorded in an ordinary or a mark label (`x_s` at `A`, `y_t`
at `B`); `0` on `bot` and `unused`. -/
def sign : Lab2 k → ℂ
  | .ord f _ _ => (flowSign f : ℂ)
  | .mark f _ _ => (flowSign f : ℂ)
  | _ => 0

/-- The register `u` of an ordinary or a mark label (absent on `bot` and `unused`). -/
def uField : TC.Lens (Lab2 k) (TC.Dat k) where
  get l := match l with
    | .ord _ u _ => some u
    | .mark _ u _ => some u
    | .bot => none
    | .unused => none
  set l w := match l with
    | .ord f _ v => .ord f w v
    | .mark f _ v => .mark f w v
    | .bot => .bot
    | .unused => .unused

/-- The register `v` of an ordinary or a mark label (absent on `bot` and `unused`). -/
def vField : TC.Lens (Lab2 k) (TC.Dat k) where
  get l := match l with
    | .ord _ _ v => some v
    | .mark _ _ v => some v
    | .bot => none
    | .unused => none
  set l w := match l with
    | .ord f u _ => .ord f u w
    | .mark f u _ => .mark f u w
    | .bot => .bot
    | .unused => .unused

theorem uField_lawful : (uField (k := k)).Lawful where
  get_set l w := by cases l <;> rfl
  set_set l w w' := by cases l <;> rfl
  set_get l w hl := by cases l <;> simp_all [uField]
  set_of_get_eq_none l w hl := by cases l <;> simp_all [uField]

theorem vField_lawful : (vField (k := k)).Lawful where
  get_set l w := by cases l <;> rfl
  set_set l w w' := by cases l <;> rfl
  set_get l w hl := by cases l <;> simp_all [vField]
  set_of_get_eq_none l w hl := by cases l <;> simp_all [vField]

theorem uField_indep_vField : (uField (k := k)).Indep vField where
  get_left_set_right l w := by cases l <;> rfl
  get_right_set_left l w := by cases l <;> rfl
  set_comm l w w' := by cases l <;> rfl

/-- The data fields of the regime-2 labels (`TCRegisters`): input field `u`, output field `v`.
Thus `slotIn s` is the register `u_s` and `slotOut s` the register `v_s` of slot `s` (on a
return the box stores its input in `v_s`). -/
instance instHasData (k : ℕ) : TC.HasData (Lab2 k) k where
  inField := uField
  outField := vField
  inField_lawful := uField_lawful
  outField_lawful := vField_lawful
  indep := uField_indep_vField

end Lab2

/-! ### Hidden parameters -/

/-- The hidden parameters of the regime-2 family (LC D13): four independent Haar pairs of
unitaries on the data, stored as `((G, U), (V, W))`.  `G` is used by both boxes (`G_{h̃}†` on
`A`'s outward output, `G_h` on `B`'s return input), `U` by `A`'s return, `V` by `B`'s return
and `W` by the marks. -/
abbrev Theta2 (k : ℕ) : Type :=
  (Pair (Bits k) × Pair (Bits k)) × (Pair (Bits k) × Pair (Bits k))

/-- The pair `G` of `θ`. -/
abbrev Theta2.G {k : ℕ} (θ : Theta2 k) : Pair (Bits k) := θ.1.1

/-- The pair `U` of `θ` (box `A`, return). -/
abbrev Theta2.U {k : ℕ} (θ : Theta2 k) : Pair (Bits k) := θ.1.2

/-- The pair `V` of `θ` (box `B`, return). -/
abbrev Theta2.V {k : ℕ} (θ : Theta2 k) : Pair (Bits k) := θ.2.1

/-- The pair `W` of `θ` (the marks). -/
abbrev Theta2.W {k : ℕ} (θ : Theta2 k) : Pair (Bits k) := θ.2.2

/-- The matrix of the member `P_h` of a pair. -/
def gate2 {k : ℕ} (P : Pair (Bits k)) (h : Fin 2) : CMatrix (TC.Dat k) :=
  ((P.get h : U (Bits k)) : Matrix (Bits k) (Bits k) ℂ)

theorem conjTranspose_gate2_mul {k : ℕ} (P : Pair (Bits k)) (h : Fin 2) :
    (gate2 P h)ᴴ * gate2 P h = 1 := by
  have hu := Matrix.mem_unitaryGroup_iff'.mp (P.get h).2
  rwa [Matrix.star_eq_conjTranspose] at hu

theorem gate2_mul_conjTranspose {k : ℕ} (P : Pair (Bits k)) (h : Fin 2) :
    gate2 P h * (gate2 P h)ᴴ = 1 := by
  have hu := Matrix.mem_unitaryGroup_iff.mp (P.get h).2
  rwa [Matrix.star_eq_conjTranspose] at hu

/-- The law of the hidden parameters: four independent Haar pairs (R29). -/
abbrev haar2 (k : ℕ) : Measure (Theta2 k) :=
  ((haarPair (Bits k)).prod (haarPair (Bits k))).prod
    ((haarPair (Bits k)).prod (haarPair (Bits k)))

example (k : ℕ) : IsProbabilityMeasure (haar2 k) := inferInstance
example (k : ℕ) : CompactSpace (Theta2 k) := inferInstance
example (k : ℕ) : BorelSpace (Theta2 k) := inferInstance

/-! ### The variations (LC D9) -/

section Flows

variable {k : ℕ}

/-- The `U`-variation along `L`: `U_h ↦ U_h e^{iz(-1)^h L}`. -/
def uFlow2 (L : PIdx k) (z : ℝ) : Theta2 k → Theta2 k :=
  Prod.map (Prod.map id (pauliRightFlow L z)) id

/-- The `V`-variation along `L`: `V_h ↦ V_h e^{iz(-1)^h L}`. -/
def vFlow2 (L : PIdx k) (z : ℝ) : Theta2 k → Theta2 k :=
  Prod.map id (Prod.map (pauliRightFlow L z) id)

/-- The `W`-variation along `L`: `W_h ↦ W_h e^{iz(-1)^h L}`. -/
def wFlow2 (L : PIdx k) (z : ℝ) : Theta2 k → Theta2 k :=
  Prod.map id (Prod.map id (pauliRightFlow L z))

/-- The `G`-variation along `L`: `G_h ↦ e^{iz(-1)^h Lᵀ} G_h`. -/
def gFlow2 (L : PIdx k) (z : ℝ) : Theta2 k → Theta2 k :=
  Prod.map (Prod.map (pauliLeftFlow L z) id) id

@[simp] theorem uFlow2_apply (L : PIdx k) (z : ℝ) (θ : Theta2 k) :
    uFlow2 L z θ = ((θ.G, pauliRightFlow L z θ.U), (θ.V, θ.W)) :=
  rfl

@[simp] theorem vFlow2_apply (L : PIdx k) (z : ℝ) (θ : Theta2 k) :
    vFlow2 L z θ = ((θ.G, θ.U), (pauliRightFlow L z θ.V, θ.W)) :=
  rfl

@[simp] theorem wFlow2_apply (L : PIdx k) (z : ℝ) (θ : Theta2 k) :
    wFlow2 L z θ = ((θ.G, θ.U), (θ.V, pauliRightFlow L z θ.W)) :=
  rfl

@[simp] theorem gFlow2_apply (L : PIdx k) (z : ℝ) (θ : Theta2 k) :
    gFlow2 L z θ = ((pauliLeftFlow L z θ.G, θ.U), (θ.V, θ.W)) :=
  rfl

theorem uFlow2_mp (L : PIdx k) (z : ℝ) : MeasurePreserving (uFlow2 L z) (haar2 k) (haar2 k) :=
  mp_prod_left (mp_prod_right (rightFlow_mp _ _ _ z))

theorem vFlow2_mp (L : PIdx k) (z : ℝ) : MeasurePreserving (vFlow2 L z) (haar2 k) (haar2 k) :=
  mp_prod_right (mp_prod_left (rightFlow_mp _ _ _ z))

theorem wFlow2_mp (L : PIdx k) (z : ℝ) : MeasurePreserving (wFlow2 L z) (haar2 k) (haar2 k) :=
  mp_prod_right (mp_prod_right (rightFlow_mp _ _ _ z))

theorem gFlow2_mp (L : PIdx k) (z : ℝ) : MeasurePreserving (gFlow2 L z) (haar2 k) (haar2 k) :=
  mp_prod_left (mp_prod_left (leftFlow_mp _ _ _ z))

@[simp] theorem uFlow2_zero (L : PIdx k) : uFlow2 L 0 = id := by
  simp [uFlow2]

@[simp] theorem vFlow2_zero (L : PIdx k) : vFlow2 L 0 = id := by
  simp [vFlow2]

@[simp] theorem wFlow2_zero (L : PIdx k) : wFlow2 L 0 = id := by
  simp [wFlow2]

@[simp] theorem gFlow2_zero (L : PIdx k) : gFlow2 L 0 = id := by
  simp [gFlow2]

theorem uFlow2_add (L : PIdx k) (z t : ℝ) : uFlow2 L (z + t) = uFlow2 L z ∘ uFlow2 L t := by
  simp only [uFlow2, pauliRightFlow, rightFlow_add, Prod.map_comp_map, Function.id_comp]

theorem vFlow2_add (L : PIdx k) (z t : ℝ) : vFlow2 L (z + t) = vFlow2 L z ∘ vFlow2 L t := by
  simp only [vFlow2, pauliRightFlow, rightFlow_add, Prod.map_comp_map, Function.id_comp]

theorem wFlow2_add (L : PIdx k) (z t : ℝ) : wFlow2 L (z + t) = wFlow2 L z ∘ wFlow2 L t := by
  simp only [wFlow2, pauliRightFlow, rightFlow_add, Prod.map_comp_map, Function.id_comp]

theorem gFlow2_add (L : PIdx k) (z t : ℝ) : gFlow2 L (z + t) = gFlow2 L z ∘ gFlow2 L t := by
  simp only [gFlow2, pauliLeftFlow, leftFlow_add, Prod.map_comp_map, Function.id_comp]

theorem continuous_uFlow2 (L : PIdx k) :
    Continuous fun q : ℝ × Theta2 k => uFlow2 L q.1 q.2 := by
  have hc := continuous_rightFlow (pauli L) (pauli_isHermitian L) (pauli_mul_self L)
  show Continuous fun q : ℝ × Theta2 k =>
    ((q.2.1.1, rightFlow (pauli L) (pauli_isHermitian L) (pauli_mul_self L) q.1 q.2.1.2), q.2.2)
  exact (continuous_snd.fst.fst.prodMk
    (hc.comp (continuous_fst.prodMk continuous_snd.fst.snd))).prodMk continuous_snd.snd

theorem continuous_vFlow2 (L : PIdx k) :
    Continuous fun q : ℝ × Theta2 k => vFlow2 L q.1 q.2 := by
  have hc := continuous_rightFlow (pauli L) (pauli_isHermitian L) (pauli_mul_self L)
  show Continuous fun q : ℝ × Theta2 k =>
    (q.2.1, (rightFlow (pauli L) (pauli_isHermitian L) (pauli_mul_self L) q.1 q.2.2.1, q.2.2.2))
  exact continuous_snd.fst.prodMk
    ((hc.comp (continuous_fst.prodMk continuous_snd.snd.fst)).prodMk continuous_snd.snd.snd)

theorem continuous_wFlow2 (L : PIdx k) :
    Continuous fun q : ℝ × Theta2 k => wFlow2 L q.1 q.2 := by
  have h2 : Continuous fun q : ℝ × Theta2 k => (q.1, q.2.2.2) :=
    continuous_fst.prodMk continuous_snd.snd.snd
  have hc := (continuous_rightFlow (pauli L) (pauli_isHermitian L) (pauli_mul_self L)).comp h2
  have h3 := continuous_snd.snd.fst.prodMk hc
  show Continuous fun q : ℝ × Theta2 k =>
    (q.2.1, (q.2.2.1, rightFlow (pauli L) (pauli_isHermitian L) (pauli_mul_self L) q.1 q.2.2.2))
  exact continuous_snd.fst.prodMk h3

theorem continuous_gFlow2 (L : PIdx k) :
    Continuous fun q : ℝ × Theta2 k => gFlow2 L q.1 q.2 := by
  have hc := continuous_leftFlow (pauli L)ᵀ (pauli_transpose_isHermitian L)
    (pauli_transpose_mul_self L)
  show Continuous fun q : ℝ × Theta2 k =>
    ((leftFlow (pauli L)ᵀ (pauli_transpose_isHermitian L) (pauli_transpose_mul_self L) q.1
      q.2.1.1, q.2.1.2), q.2.2)
  exact ((hc.comp (continuous_fst.prodMk continuous_snd.fst.fst)).prodMk
    continuous_snd.fst.snd).prodMk continuous_snd.snd

end Flows

/-! ### The bias of the marks -/

/-- The coefficients `(α, β) = ((√(1+τ) + √(1-τ))/2, (√(1+τ) - √(1-τ))/2)` of
`√(I + τX) = αI + βX` for an involution `X` (LC D13). -/
def biasCoeffs (τ : ℝ) : ℝ × ℝ :=
  ((Real.sqrt (1 + τ) + Real.sqrt (1 - τ)) / 2, (Real.sqrt (1 + τ) - Real.sqrt (1 - τ)) / 2)

theorem biasCoeffs_zero : biasCoeffs 0 = (1, 0) := by
  norm_num [biasCoeffs]

/-- `α² + β² = 1` for `τ ∈ [-1, 1]`. -/
theorem biasCoeffs_sq_add {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) :
    (biasCoeffs τ).1 ^ 2 + (biasCoeffs τ).2 ^ 2 = 1 := by
  have h1 : Real.sqrt (1 + τ) ^ 2 = 1 + τ := Real.sq_sqrt (by linarith [hτ.1])
  have h2 : Real.sqrt (1 - τ) ^ 2 = 1 - τ := Real.sq_sqrt (by linarith [hτ.2])
  simp only [biasCoeffs]
  linear_combination (h1 + h2) / 2

/-- `2αβ = τ` for `τ ∈ [-1, 1]`. -/
theorem biasCoeffs_two_mul {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) :
    2 * (biasCoeffs τ).1 * (biasCoeffs τ).2 = τ := by
  have h1 : Real.sqrt (1 + τ) ^ 2 = 1 + τ := Real.sq_sqrt (by linarith [hτ.1])
  have h2 : Real.sqrt (1 - τ) ^ 2 = 1 - τ := Real.sq_sqrt (by linarith [hτ.2])
  simp only [biasCoeffs]
  linear_combination (h1 - h2) / 2

/-- **`bias_sq`** (LC D13, C36.1): `(αI + βX)² = I + τX` for an involution `X` and
`τ ∈ [-1, 1]`. -/
theorem bias_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ℝ}
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (X : Matrix ι ι ℂ) (hX : X * X = 1) :
    (((biasCoeffs τ).1 : ℂ) • (1 : Matrix ι ι ℂ) + ((biasCoeffs τ).2 : ℂ) • X) *
        (((biasCoeffs τ).1 : ℂ) • (1 : Matrix ι ι ℂ) + ((biasCoeffs τ).2 : ℂ) • X) =
      1 + (τ : ℂ) • X := by
  have e1 : ((biasCoeffs τ).1 : ℂ) ^ 2 + ((biasCoeffs τ).2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast biasCoeffs_sq_add hτ
  have e2 : 2 * ((biasCoeffs τ).1 : ℂ) * ((biasCoeffs τ).2 : ℂ) = τ := by
    exact_mod_cast biasCoeffs_two_mul hτ
  calc _ = (((biasCoeffs τ).1 : ℂ) ^ 2 + ((biasCoeffs τ).2 : ℂ) ^ 2) • (1 : Matrix ι ι ℂ) +
        (2 * ((biasCoeffs τ).1 : ℂ) * ((biasCoeffs τ).2 : ℂ)) • X := by
        simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, hX]
        module
    _ = 1 + (τ : ℂ) • X := by rw [e1, e2, one_smul]

variable {k : ℕ}

/-- The projector `Π^mark` onto the mark labels. -/
def markProj (k : ℕ) : CMatrix (Lab2 k) :=
  Matrix.diagonal fun l => if l.isMark then 1 else 0

/-- The mark observable `X = x̂ H_u Y_vᵀ` (LC D13, C36) on the mark labels:
`X (mark f u v) (mark f' u' v') = [f = f'] (-1)^f H_{u u'} (Yᵀ)_{v v'}`; `0` on every other
pair of labels. -/
def markX (H Y : PIdx k) : CMatrix (Lab2 k) :=
  Matrix.of fun l l' =>
    match l, l' with
    | .mark f u v, .mark f' u' v' =>
        if f = f' then (flowSign f : ℂ) * (pauli H u u' * (pauli Y)ᵀ v v') else 0
    | _, _ => 0

/-- The bias operator `Q_τ = (1 - Π^mark) + Π^mark (αI + βX)` on the label register (LC C38.1;
D13: `√(I + τ x̂ H_u Y_vᵀ)` on the marks, the identity on the other labels). -/
def biasOp (τ : ℝ) (H Y : PIdx k) : CMatrix (Lab2 k) :=
  (1 - markProj k) + ((biasCoeffs τ).1 : ℂ) • markProj k + ((biasCoeffs τ).2 : ℂ) • markX H Y

theorem markProj_mul_self (k : ℕ) : markProj k * markProj k = markProj k := by
  rw [markProj, Matrix.diagonal_mul_diagonal]
  congr 1
  funext l
  split_ifs <;> simp

theorem markProj_isHermitian (k : ℕ) : (markProj k).IsHermitian := by
  show (markProj k)ᴴ = markProj k
  rw [markProj, Matrix.diagonal_conjTranspose]
  congr 1
  funext l
  simp only [Pi.star_apply]
  split_ifs <;> simp

theorem markX_isHermitian (H Y : PIdx k) : (markX H Y).IsHermitian := by
  ext l l'
  simp only [Matrix.conjTranspose_apply, markX, Matrix.of_apply]
  cases l with
  | mark f u v =>
    cases l' with
    | mark f' u' v' =>
      by_cases hf : f = f'
      · subst hf
        have hH : star (pauli H u' u) = pauli H u u' := by
          simpa [Matrix.conjTranspose_apply] using
            congr_fun (congr_fun (pauli_isHermitian H).eq u) u'
        have hY : star ((pauli Y)ᵀ v' v) = (pauli Y)ᵀ v v' := by
          simpa [Matrix.conjTranspose_apply] using
            congr_fun (congr_fun (pauli_transpose_isHermitian Y).eq v) v'
        have hfS : star (flowSign f : ℂ) = (flowSign f : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        simp only [↓reduceIte, star_mul', hfS, hH, hY]
      · have hf' : f' ≠ f := Ne.symm hf
        simp [hf, hf']
    | ord _ _ _ => simp
    | bot => simp
    | unused => simp
  | ord _ _ _ => cases l' <;> simp
  | bot => cases l' <;> simp
  | unused => cases l' <;> simp

/-- `X² = Π^mark`: `X` is an involution on the mark labels. -/
theorem markX_mul_self (H Y : PIdx k) : markX H Y * markX H Y = markProj k := by
  ext l l'
  rw [Matrix.mul_apply, Lab2.sum_univ]
  cases l with
  | mark f u v =>
    cases l' with
    | mark f' u' v' =>
      simp only [markX, Matrix.of_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
        markProj, Matrix.diagonal_apply, Lab2.isMark, ↓reduceIte]
      by_cases hf : f = f'
      · subst hf
        have hfs : (flowSign f : ℂ) * (flowSign f : ℂ) = 1 := by
          exact_mod_cast flowSign_mul_self f
        have hH : ∑ u'', pauli H u u'' * pauli H u'' u' = if u = u' then 1 else 0 := by
          have := congr_fun (congr_fun (pauli_mul_self H) u) u'
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        have hY : ∑ v'', (pauli Y)ᵀ v v'' * (pauli Y)ᵀ v'' v' = if v = v' then 1 else 0 := by
          have := congr_fun (congr_fun (pauli_transpose_mul_self Y) v) v'
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        have hsum :
            (∑ f'' : Fin 2, ∑ u'', ∑ v'',
              (if f = f'' then (flowSign f : ℂ) * (pauli H u u'' * (pauli Y)ᵀ v v'') else 0) *
              (if f'' = f then (flowSign f'' : ℂ) * (pauli H u'' u' * (pauli Y)ᵀ v'' v') else 0)) =
            ((flowSign f : ℂ) * (flowSign f : ℂ)) *
              ((∑ u'', pauli H u u'' * pauli H u'' u') *
                (∑ v'', (pauli Y)ᵀ v v'' * (pauli Y)ᵀ v'' v')) := by
          rw [Finset.sum_eq_single f]
          · simp only [↓reduceIte]
            calc ∑ u'', ∑ v'',
                  (flowSign f : ℂ) * (pauli H u u'' * (pauli Y)ᵀ v v'') *
                    ((flowSign f : ℂ) * (pauli H u'' u' * (pauli Y)ᵀ v'' v'))
                = ∑ u'', ∑ v'',
                    ((flowSign f : ℂ) * (flowSign f : ℂ)) *
                      ((pauli H u u'' * pauli H u'' u') * ((pauli Y)ᵀ v v'' * (pauli Y)ᵀ v'' v')) :=
                  Finset.sum_congr rfl fun u'' _ => Finset.sum_congr rfl fun v'' _ => by ring
              _ = ((flowSign f : ℂ) * (flowSign f : ℂ)) *
                    ∑ u'', (pauli H u u'' * pauli H u'' u') *
                      ∑ v'', (pauli Y)ᵀ v v'' * (pauli Y)ᵀ v'' v' := by
                  simp_rw [← Finset.mul_sum]
              _ = ((flowSign f : ℂ) * (flowSign f : ℂ)) *
                    ((∑ u'', pauli H u u'' * pauli H u'' u') *
                      (∑ v'', (pauli Y)ᵀ v v'' * (pauli Y)ᵀ v'' v')) := by
                  rw [Finset.sum_mul]
          · intro f'' _ hf''
            simp [hf'']
          · intro h
            exact (h (Finset.mem_univ f)).elim
        rw [hsum, hfs, one_mul, hH, hY]
        simp only [Lab2.mark.injEq, true_and]
        by_cases hu : u = u' <;> by_cases hv : v = v' <;> simp [hu, hv]
      · simp only [Lab2.mark.injEq, hf, false_and, ↓reduceIte]
        apply Finset.sum_eq_zero; intro f'' _
        apply Finset.sum_eq_zero; intro u'' _
        apply Finset.sum_eq_zero; intro v'' _
        by_cases h1 : f = f''
        · subst h1; simp [hf]
        · simp [h1]
    | ord _ _ _ => simp [markX, markProj, Lab2.isMark]
    | bot => simp [markX, markProj, Lab2.isMark]
    | unused => simp [markX, markProj, Lab2.isMark]
  | ord _ _ _ => cases l' <;> simp [markX, markProj, Matrix.diagonal_apply, Lab2.isMark]
  | bot => cases l' <;> simp [markX, markProj, Lab2.isMark]
  | unused => cases l' <;> simp [markX, markProj, Lab2.isMark]

theorem markProj_mul_markX (H Y : PIdx k) : markProj k * markX H Y = markX H Y := by
  ext l l'
  rw [markProj, Matrix.diagonal_mul]
  cases l <;> cases l' <;> simp [markX, Lab2.isMark]

theorem markX_mul_markProj (H Y : PIdx k) : markX H Y * markProj k = markX H Y := by
  ext l l'
  rw [markProj, Matrix.mul_diagonal]
  cases l <;> cases l' <;> simp [markX, Lab2.isMark]

/-- At zero bias the bias operator is the identity. -/
theorem biasOp_zero (H Y : PIdx k) : biasOp 0 H Y = 1 := by
  simp [biasOp, biasCoeffs_zero]

theorem biasOp_isHermitian (τ : ℝ) (H Y : PIdx k) : (biasOp τ H Y).IsHermitian := by
  show (biasOp τ H Y)ᴴ = biasOp τ H Y
  simp only [biasOp, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, (markProj_isHermitian k).eq, (markX_isHermitian H Y).eq,
    Complex.star_def, Complex.conj_ofReal]

/-- `Q_τ² = 1 + τ X` for `τ ∈ [-1, 1]` (D13, C36(a)). -/
theorem biasOp_mul_self {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : PIdx k) :
    biasOp τ H Y * biasOp τ H Y = 1 + (τ : ℂ) • markX H Y := by
  have e1 : ((biasCoeffs τ).1 : ℂ) ^ 2 + ((biasCoeffs τ).2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast biasCoeffs_sq_add hτ
  have e2 : 2 * ((biasCoeffs τ).1 : ℂ) * ((biasCoeffs τ).2 : ℂ) = τ := by
    exact_mod_cast biasCoeffs_two_mul hτ
  have hP := markProj_mul_self k
  have hPX := markProj_mul_markX H Y
  have hXP := markX_mul_markProj H Y
  have hXX := markX_mul_self H Y
  calc biasOp τ H Y * biasOp τ H Y
      = (1 - markProj k) + (((biasCoeffs τ).1 : ℂ) ^ 2 + ((biasCoeffs τ).2 : ℂ) ^ 2) • markProj k
          + (2 * ((biasCoeffs τ).1 : ℂ) * ((biasCoeffs τ).2 : ℂ)) • markX H Y := by
        simp only [biasOp, sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, hP, hPX, hXP, hXX]
        module
    _ = 1 + (τ : ℂ) • markX H Y := by rw [e1, e2, one_smul, sub_add_cancel]

/-- `Q_τᴴ Q_τ = 1 + τ X` for `τ ∈ [-1, 1]`: the Gram matrix of the biased box. -/
theorem conjTranspose_biasOp_mul_self {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : PIdx k) :
    (biasOp τ H Y)ᴴ * biasOp τ H Y = 1 + (τ : ℂ) • markX H Y := by
  rw [(biasOp_isHermitian τ H Y).eq, biasOp_mul_self hτ H Y]

/-- `Q_τ Π^mark Q_τ = Π^mark + τ X` for `τ ∈ [-1, 1]` (the mark count, C37.2). -/
theorem biasOp_markProj_biasOp {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : PIdx k) :
    biasOp τ H Y * markProj k * biasOp τ H Y = markProj k + (τ : ℂ) • markX H Y := by
  have e1 : ((biasCoeffs τ).1 : ℂ) ^ 2 + ((biasCoeffs τ).2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast biasCoeffs_sq_add hτ
  have e2 : 2 * ((biasCoeffs τ).1 : ℂ) * ((biasCoeffs τ).2 : ℂ) = τ := by
    exact_mod_cast biasCoeffs_two_mul hτ
  have hP := markProj_mul_self k
  have hPX := markProj_mul_markX H Y
  have hXP := markX_mul_markProj H Y
  have hXX := markX_mul_self H Y
  calc biasOp τ H Y * markProj k * biasOp τ H Y
      = (((biasCoeffs τ).1 : ℂ) ^ 2 + ((biasCoeffs τ).2 : ℂ) ^ 2) • markProj k
          + (2 * ((biasCoeffs τ).1 : ℂ) * ((biasCoeffs τ).2 : ℂ)) • markX H Y := by
        simp only [biasOp, sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, hP, hPX, hXP, hXX]
        module
    _ = markProj k + (τ : ℂ) • markX H Y := by rw [e1, e2, one_smul]

end

end Indefinite.LC
