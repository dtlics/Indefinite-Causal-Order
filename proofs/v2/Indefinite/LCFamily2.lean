import Indefinite.LCFamily2A
import Indefinite.LCPauli
import Indefinite.LCBell
import Indefinite.LCErrorTests
import Indefinite.LCHaar
import Indefinite.TCGramBox
import Indefinite.TCParams

/-!
# The regime-2 family: rotations, marks and the bias (`LCFamily2`)

The hidden-parameter family of the high range `b ≥ n` (Lemma 10): box `A` with the marks and
the bias `τ`, box `B`, their isometries for every hidden parameter and every `τ ∈ [-1, 1]`, the
affine dependence on `τ`, the mark count at one slot, the box `A'` and the mixture
`(A + pA')/(1+p)`, the family `fam2 : Family D`, and the derivative insertions of the four
variations.  The labels, the hidden parameters, the flows and the bias operator are in
`LCFamily2A` (imported here; consumers import this file).

**Paper.**  Appendix B, `sec:follow`: eq. `(rotations)`,

  `A`: outward `√(1-p) G_{h̃}† D`, return `U_{h̃} Dᵀ`;  `B`: outward `D`, return `V_{h̃} Dᵀ G_h`,

with a fresh fair flip of `h` on every ordinary branch ("Denote the signs of these flips by `x`
at `A` and `y` at `B`, and the outgoing bit by `h̃`"); the marks ("Occasionally `A` stops on
path `⊥` and `B` does nothing", "Return the post-measurement data rotated by `W_{h̃}`", "Box `B`
passes `⊥` unchanged"); and the bias ("act on the two environment registers with
`√(I + τ x_s H_{u_s} Y_{v_s}ᵀ)` before tracing it out.  Thus the slope inserts
`x_s H_{u_s} Y_{v_s}ᵀ`").  Appendix B, `app:variation`, eq. `(family)` ("The two paths occur in
the same operator"; inputs already on `⊥` get an orthogonal label and an action independent of
the hidden gates).  Appendix E, `app:mark`: "Let `A'` use the same mark with probability one on
path 0 ... both `A'` and `(A + pA')/(1+p)` are mixtures of unitaries".

**Plan.**  Tier C outline Part 5.2, row `LCFamily2` ("`boxA2` (marks, bias `τ`),
`boxB2`; channels for every hidden parameter and `τ ∈ [−1,1]` ([H1]); the mixture
`(A + pA')/(1+p)` ([H16](1))"), 3.3 (`TC.EnvBox`: all lower-bound families are `EnvBox`es; the
two-list rule), R15 (`VA θ = (box θ).iso`) and R29.  lower-bound outline D3, D9, D13, C34
(isometry), C36(a)(b), C37.2, C38.1 and 5.4 (`LCFamily2`: `boxA2`, `boxB2`, `boxA2_iso`,
`boxB2_iso`, `boxA2_affine`, `fam2`, `flow_forms`).  lower-bound appendix outline Def D.1, D.2,
[H1] and 5.4 (`LAppFamilyHigh`: `markBoxA'`, `mixBox_complete`).

## Contents

* Branches.  `amp2 k = (2n)^{-1/2}`; `flipWire S x y f R G a b = ∑_h |y, h+f⟩⟨x, h| ⊗
  R_{h+f} |a⟩⟨b| G_h` (a private-wire piece with a flip and gates); `branchA2 S p θ`,
  `branchB2 S θ : Lab2 k → CMatrix (Fin D)` (LC D13 in private-wire form).
* Boxes.  `boxA2Env S p τ H Y θ = EnvBox.ofFactor (branchA2 S p θ) (biasOp τ H Y)` (environment
  vector of branch `b`: column `b` of `Q_τ`), `boxB2Env S θ = EnvBox.ofFactor (branchB2 S θ) 1`,
  and the isometries `boxA2 = (boxA2Env …).iso`, `boxB2 = (boxB2Env …).iso`.
* Kraus operators: `krausOf_boxA2`, `krausOf_boxA2_of_isMark_eq_false`, `krausOf_boxA2_mark`,
  `krausOf_boxB2`; `boxA2_tau_zero` (at `τ = 0` the box records the branch label; it does not
  depend on `H, Y`) and `boxA2_bias` (C38.1: `V_A(τ) = (1 ⊗ Q_τ) V_A(0)`).
* C34, C36(a), [H1](1)-(4): `boxA2_iso`, `boxB2_iso`, `boxA2_complete`, `boxB2_complete`.
* C36(b), [H1](6): `markTerm` and `boxA2_affine` (the channel of `A` is affine in `τ`),
  `markTerm_apply` (the partial-trace form `ρ ↦ Tr_env((1 ⊗ X) V₀ ρ V₀ᴴ)`).
* C37.2: `boxA2_markProj` (`V_Aᴴ (1 ⊗ Π^mark) V_A = p Π_0`, for every `τ ∈ [-1, 1]`) and
  `boxB2_markProj` (`B` never marks).
* [H1](5), [H16](1): `markBoxA'` (`A'` = `boxA2` at `p = 1`), `mixBoxA`, `mixA2`,
  `mixBox_complete`, `mixA2_iso`, `channel_mixA2`.
* `continuous_boxA2`, `continuous_boxB2`; the family `fam2 S p τ H Y hp hτ : Family D` on
  `(Theta2 k, haar2 k)`, and `fam2High` for the two-list parameters (`p = P.p = δ/(βb)`).
* `flow_forms`: `rotGen` (the generator `i(-1)^h R_h K R_h†` on one path) and the derivative
  insertions `hasDerivAt_boxA2_uFlow2`, `hasDerivAt_boxB2_vFlow2`, `hasDerivAt_boxA2_wFlow2`,
  `hasDerivAt_boxA2_gFlow2`, `hasDerivAt_boxB2_gFlow2` (at every `z`), and the invariances
  `boxA2_vFlow2`, `boxB2_uFlow2`, `boxB2_wFlow2`.

## Conventions

* `S : TC.Sectors k D`, `n = 2^k`.  `S.coreOp P Q A = P ⊗ Q ⊗ A` on (path, qubit `h`, data).
  The flip `h ↦ h + f` acts on the qubit (`Matrix.single (h + f) h 1`), and the sign of a flip
  is `flowSign f = (-1)^f`.
* Branches (LC D13; the input is stored, a fresh Bell pair is created, private-wire form):
  * `A`, `ord f u v`: `√(1-p)` times the outward piece `|1, h+f⟩⟨0, h| ⊗ G_{h+f}† |v⟩⟨u|` plus
    the return piece `|0, h+f⟩⟨1, h| ⊗ U_{h+f} |u⟩⟨v|`, both times `(2n)^{-1/2}`, summed over
    `h`;
  * `A`, `mark f u v`: `√p (2n)^{-1/2} ∑_h |⊥, h+f⟩⟨0, h| ⊗ W_{h+f} |v⟩⟨u|` (this is `√p T_0`);
  * `B`, `ord f u v`: `(2n)^{-1/2} ∑_h (|1, h+f⟩⟨0, h| ⊗ |v⟩⟨u| + |0, h+f⟩⟨1, h| ⊗
    V_{h+f} |u⟩⟨v| G_h)`; `B`, `mark`: `0`;
  * `bot`: `Π_⊥`; `unused`: `P_unused` (both boxes; independent of every hidden parameter).
* The bias acts on the label register: the Kraus operator of label `l` is
  `K_l = ∑_b Q_τ(l, b) B_b` with `Q_τ = biasOp τ H Y`; it differs from `B_l` only on the marks.
  So `boxA2 S p τ H Y θ = (1 ⊗ Q_τ) (boxA2 S p 0 H Y θ)`, and the Gram matrix of the
  environment vectors is `Q_τᴴ Q_τ = 1 + τ markX H Y`.
* Variations (D9): `uFlow2 L`, `vFlow2 L`, `wFlow2 L` (`P_h ↦ P_h e^{iz(-1)^h L}`) and
  `gFlow2 L` (`G_h ↦ e^{iz(-1)^h Lᵀ} G_h`).  Their derivatives insert the generator
  `rotGen S x R K = ∑_h i(-1)^h |x, h⟩⟨x, h| ⊗ R_h K R_hᴴ` (zero off path `x`): on the output
  for `U` (path 0 at `A`), `V` (path 0 at `B`), `W` (path `⊥` at `A`, on the mark labels only)
  and `G` at `A` (path 1, with `R_h = G_h†`, `K = Lᵀ` and a minus sign); on the input for `G` at
  `B` (path 1, right multiplication).

## Deviations from the plans

* `Lab2` has no `ret` constructor: the ordinary outward and return branches share the label
  `ord f u v` (the private wire of D3 and `LCBell`; eq. `(family)`: "The two paths occur in the
  same operator").  Labels recording the direction would record the order of the two calls and
  destroy the coherence between the orders that the alignment C35 (`[H2]`) measures.
* The flip bit is `f : Fin 2` (not `Bool`); `Theta2 k` is the product
  `(Pair × Pair) × (Pair × Pair)` with accessors `θ.G, θ.U, θ.V, θ.W` (so that the topology,
  compactness, the Borel structure and the measure come from the product instances).
* `fam2` takes the hypotheses `hp : p ∈ [0, 1]` and `hτ : τ ∈ [-1, 1]` (a `Family` carries the
  isometry proofs).  `boxA2_iso` needs both; `boxA2_affine` only `hτ`; `boxA2_markProj` needs
  `0 ≤ p` and `hτ`.  `H = I` is allowed (the boxes are isometries for every `H, Y`).
* `boxA2_affine` is stated with `MatrixMap.ofKraus` (the plan's `krausMap`) and the mark term in
  Gram form, `markTerm = gramMap (branchA2 S p θ) (markX H Y)`; `markTerm_apply` is C36(b)'s
  partial-trace form.
* The plan's `flow_forms` is the list of `hasDerivAt_*` lemmas, stated entrywise (there is no
  global norm on matrices) and at every `z`, with the generator evaluated at the flowed
  parameter.
* LApp [H1](6) (`expect_poly_tau`) is not stated here: `LCSlope` obtains the polynomial
  dependence on `τ` from `boxA2_bias` (C38.1).  [H16](1)'s decomposition
  `(A + pA')/(1+p) = (A_ord + 2A_mark)/(1+p)` is left to `LAppMarkCount`; this file gives the
  mixture box (`mixBoxA`, branches `Lab2 k ⊕ Lab2 k`) with `channel_mixA2` and `mixA2_iso`.
* The bias is implemented as in D13 and C38.1, by `Q_τ = √(I + τX)` on the label register
  (the paper's sentence), not through LApp [H1](2)'s Kraus operators indexed by `(σ, y_*, x)`;
  the two give the same channel.
* LApp names: `highBoxA`, `highBoxB` are `boxA2`, `boxB2`; `highBoxA_complete`,
  `highBoxB_complete` are `boxA2_complete`, `boxB2_complete`.
* Added: `gram_boxA2Env`, `gram_boxB2Env`, `boxA2_tau_zero`, `boxA2_bias`, `boxA2_markProj`,
  `boxB2_markProj`, the Kraus formulas, `fam2High`, `highP_mem_Icc`.

## Proof route

* Products of branches: `flipWire` pieces multiply by `TC.Sectors.coreOp_mul_coreOp`,
  `TC.Sectors.conjTranspose_coreOp`, `Matrix.single_mul_single_same`,
  `Matrix.single_mul_single_of_ne`; `gate2` is unitary (`conjTranspose_gate2_mul`,
  `gate2_mul_conjTranspose`); `star (amp2 k) * amp2 k = (2 * 2^k)⁻¹`
  (as `LCBellAAux.ofReal_inv_sqrt_mul_self`); sums over the labels by `Lab2.sum_univ`, over the
  data by `∑_u Matrix.single u u 1 = 1` and `TC.card_dat`.  Pieces with different input paths
  have `Bᴴ B' = 0` (`Matrix.single_mul_single_of_ne` on the path factor).
* `boxB2_iso`: `TC.EnvBox.iso_isometry_of` with `TC.EnvBox.gram_ofFactor` (`1ᴴ * 1 = 1`), so
  the condition is `∑_l (B_l)ᴴ B_l = 1`: the outward pieces give `Π_0`, the return pieces `Π_1`,
  and `Π_⊥ + P_unused`; close with `TC.Sectors.pathProj_three_add_unusedProj`.
* `boxA2_iso`: the same with `gram = Q_τᴴ Q_τ = 1 + τ markX` (`conjTranspose_biasOp_mul_self`):
  `∑ (B_l)ᴴ B_l = (1-p) Π_0 + Π_1 + p Π_0 + Π_⊥ + P_unused` (`Real.mul_self_sqrt` for `p` and
  `1 - p`), and the `τ`-term `∑_{b,b'} markX b b' (B_b)ᴴ B_{b'}` vanishes because
  `(B_{mark f u v})ᴴ B_{mark f' u' v'}` does not depend on the sign `f` once `f = f'`, while
  `markX` carries `(-1)^f` (`LCFamily2AAux.sum_flowSign`; C36.1, L1).
* `boxA2_affine`: `TC.krausOf_iso`, `TC.EnvBox.channel_eq_gram`, `TC.EnvBox.gram_ofFactor`,
  `conjTranspose_biasOp_mul_self`, `TC.gramMap_add`, `TC.gramMap_smul`, and at `τ = 0`
  `biasOp_zero`.  `markTerm_apply`: `boxA2_tau_zero` and `TC.EnvBox.gram_insertion_partialTrace`
  for `EnvBox.ofFactor (branchA2 S p θ) 1` (whose `gramWith Q` is `Q`).
* `boxA2_bias`: entrywise, `TC.stine_apply`, `kronecker_apply`, `Matrix.one_apply`,
  `Fintype.sum_prod_type`, `Finset.sum_ite_eq`; `boxA2_tau_zero` for the right side.
* `boxA2_markProj`: `TC.EnvBox.gram_insertion` with `O = 1`, `Q = markProj k`, the Gram matrix
  `Q_τᴴ Π^mark Q_τ = Π^mark + τ markX` (`biasOp_markProj_biasOp`, `biasOp_isHermitian`), then
  the computation of `boxA2_iso` restricted to the marks.  `boxB2_markProj`: the mark branches
  of `B` are `0`.
* Continuity: `TC.EnvBox.continuous_iso`; the environment vectors are constant and the branches
  are finite sums of `coreOp`s of products of `gate2`s (`continuous_pair_get`, continuity of
  `Subtype.val`, of `conjTranspose` and of matrix products; `coreOp` is linear in its data
  argument, entrywise by `TC.Sectors.sum_eq`/`lvl_or_unusedLvl` and `coreOp_apply_lvl_lvl`).
* Derivatives: `uFlow2_apply` etc.; `boxA2 = stine (krausOf …)`, so the entries are finite sums
  `∑_b Q_τ(l, b) B_b x y`; the varied gate enters each branch linearly, with
  `hasDerivAt_rightFlow_get` / `hasDerivAt_leftFlow_get` (`LCHaar`) for its entries
  (`HasDerivAt.sum`, `HasDerivAt.const_mul`, `HasDerivAt.mul`), and the derivative is the
  generator times the branch (`coreOp_mul_coreOp`; the generator vanishes on the other paths;
  for `W` the bot branch is not varied, hence `markProj` on the label).  `star` of the left
  flow: `G(t)ᴴ = G_hᴴ e^{-it(-1)^h Lᵀ}` (`star_pexp`).
* Invariances: `rfl`.

Private helpers go in the namespace `Indefinite.LC.LCFamily2Aux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LC

noncomputable section

/-! ### Branch operators -/

section Branches

variable {k D : ℕ}

/-- `(2n)^{-1/2}`: the amplitude of a fresh fair flip together with a fresh Bell pair. -/
def amp2 (k : ℕ) : ℂ := ((Real.sqrt (2 * 2 ^ k) : ℝ) : ℂ)⁻¹

/-- A private-wire piece with a flip and gates: `∑_h |y, h+f⟩⟨x, h| ⊗ R_{h+f} |a⟩⟨b| G_h`
(input path `x`, output path `y`, flip bit `f`, output rotation `R` controlled by the outgoing
bit, input gate `G` controlled by the incoming bit; `a` is the register Bell-paired with the
output, `b` the register that stores the input). -/
def flipWire (S : TC.Sectors k D) (x y : TC.Path) (f : Fin 2)
    (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) : CMatrix (Fin D) :=
  ∑ h : Fin 2, S.coreOp (Matrix.single y x 1) (Matrix.single (h + f) h 1)
    (R (h + f) * Matrix.single a b 1 * G h)

/-- The branch operators of box `A` (LC D13 at `τ = 0`; eq. `(rotations)` and the marks).
Ordinary label: `√(1-p)` times the outward piece with `G_{h̃}†` on the output, plus the return
piece with `U_{h̃}` on the output.  Mark: `√p` times the outward piece to `⊥` with `W_{h̃}` on
the output.  `bot`, `unused`: the identity on `⊥`, resp. on the unused levels. -/
def branchA2 (S : TC.Sectors k D) (p : ℝ) (θ : Theta2 k) : Lab2 k → CMatrix (Fin D)
  | .ord f u v => amp2 k • ((Real.sqrt (1 - p) : ℂ) •
      flipWire S .zero .one f (fun h => (gate2 θ.G h)ᴴ) 1 v u +
      flipWire S .one .zero f (gate2 θ.U) 1 u v)
  | .mark f u v => amp2 k • ((Real.sqrt p : ℂ) • flipWire S .zero .bot f (gate2 θ.W) 1 v u)
  | .bot => S.pathProj .bot
  | .unused => S.unusedProj

/-- The branch operators of box `B` (LC D13): outward, no gate; return, `G_h` on the input and
`V_{h̃}` on the output; no marks; the identity on `⊥` and on the unused levels. -/
def branchB2 (S : TC.Sectors k D) (θ : Theta2 k) : Lab2 k → CMatrix (Fin D)
  | .ord f u v => amp2 k • (flipWire S .zero .one f 1 1 v u +
      flipWire S .one .zero f (gate2 θ.V) (gate2 θ.G) u v)
  | .mark _ _ _ => 0
  | .bot => S.pathProj .bot
  | .unused => S.unusedProj

end Branches

/-! ### Private helpers -/

namespace LCFamily2Aux

variable {k D : ℕ}

private theorem star_amp2 (k : ℕ) : star (amp2 k) = amp2 k := by
  simp [amp2]

private theorem amp2_mul_self (k : ℕ) : amp2 k * amp2 k = (2 * (2 ^ k : ℂ))⁻¹ := by
  have hnn : (0 : ℝ) ≤ 2 * 2 ^ k := by positivity
  rw [amp2, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
  push_cast
  rfl

private theorem star_amp2_mul_amp2 (k : ℕ) : star (amp2 k) * amp2 k = (2 * (2 ^ k : ℂ))⁻¹ := by
  rw [star_amp2, amp2_mul_self]

private theorem star_ofReal_sqrt_mul_self {r : ℝ} (hr : 0 ≤ r) :
    star (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr]

private theorem sum_single_diag {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∑ i : ι, (Matrix.single i i (1 : ℂ) : Matrix ι ι ℂ) = 1 := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · simp [Matrix.single_apply, Matrix.one_apply]
  · intro i _ hi
    simp [hi]
  · intro h
    exact (h (Finset.mem_univ a)).elim

private theorem fin2_add_cancel_right (h h' f : Fin 2) : h + f = h' + f ↔ h = h' := by
  fin_cases h <;> fin_cases h' <;> fin_cases f <;> decide

private theorem biasOp_apply_of_isMark_eq_false (τ : ℝ) (H Y : PIdx k) {l : Lab2 k}
    (hl : l.isMark = false) (b : Lab2 k) :
    biasOp τ H Y l b = if l = b then 1 else 0 := by
  cases l <;> cases b <;> simp_all [biasOp, markProj, markX, Lab2.isMark, Matrix.one_apply,
    Matrix.diagonal_apply]

private theorem markProj_mul_biasOp (τ : ℝ) (H Y : PIdx k) :
    markProj k * biasOp τ H Y = biasOp τ H Y * markProj k := by
  have hP := markProj_mul_self k
  have hPX := markProj_mul_markX H Y
  have hXP := markX_mul_markProj H Y
  simp only [biasOp, mul_sub, sub_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, hP, hPX, hXP]

private theorem markProj_mul_biasOp_apply (τ : ℝ) (H Y : PIdx k) (l b : Lab2 k) :
    (markProj k * biasOp τ H Y) l b = if b.isMark then biasOp τ H Y l b else 0 := by
  rw [markProj_mul_biasOp, markProj, Matrix.mul_diagonal]
  by_cases hb : b.isMark <;> simp [hb]

private theorem conjTranspose_flipWire (S : TC.Sectors k D) (x y : TC.Path) (f : Fin 2)
    (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    (flipWire S x y f R G a b)ᴴ =
      ∑ h : Fin 2, S.coreOp (Matrix.single x y 1) (Matrix.single h (h + f) 1)
        ((G h)ᴴ * Matrix.single b a 1 * (R (h + f))ᴴ) := by
  simp only [flipWire, Matrix.conjTranspose_sum, TC.Sectors.conjTranspose_coreOp,
    Matrix.conjTranspose_single, star_one, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem flipWire_adj_mul_flipWire_of_ne (S : TC.Sectors k D) (x y x' y' : TC.Path)
    (hy : y ≠ y') (f f' : Fin 2) (R G R' G' : Fin 2 → CMatrix (TC.Dat k)) (a b a' b' : TC.Dat k) :
    (flipWire S x y f R G a b)ᴴ * flipWire S x' y' f' R' G' a' b' = 0 := by
  rw [conjTranspose_flipWire, flipWire, Finset.sum_mul]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun h' _ => ?_
  rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hy,
    TC.Sectors.coreOp_zero_left]

private theorem flipWire_adj_mul_flipWire_same_flip (S : TC.Sectors k D) (x y x' : TC.Path)
    (f : Fin 2) (R G R' G' : Fin 2 → CMatrix (TC.Dat k)) (a b a' b' : TC.Dat k) :
    (flipWire S x y f R G a b)ᴴ * flipWire S x' y f R' G' a' b' =
      ∑ h : Fin 2, S.coreOp (Matrix.single x x' 1) (Matrix.single h h 1)
        ((G h)ᴴ * Matrix.single b a 1 * ((R (h + f))ᴴ * R' (h + f)) *
          Matrix.single a' b' 1 * G' h) := by
  rw [conjTranspose_flipWire, flipWire, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single h]
  · rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
      Matrix.single_mul_single_same]
    simp only [mul_one, Matrix.mul_assoc]
  · intro h' _ hh'
    have hne : h + f ≠ h' + f := mt (fin2_add_cancel_right h h' f).mp (Ne.symm hh')
    rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hne,
      TC.Sectors.coreOp_zero_mid]
  · intro hh
    exact (hh (Finset.mem_univ h)).elim

private theorem flipWire_adj_mul_flipWire_unitary (S : TC.Sectors k D) (x y : TC.Path)
    (f : Fin 2) (R G : Fin 2 → CMatrix (TC.Dat k)) (hR : ∀ h, (R h)ᴴ * R h = 1)
    (a b a' b' : TC.Dat k) :
    (flipWire S x y f R G a b)ᴴ * flipWire S x y f R G a' b' =
      if a = a' then
        ∑ h : Fin 2, S.coreOp (Matrix.single x x 1) (Matrix.single h h 1)
          ((G h)ᴴ * Matrix.single b b' 1 * G h)
      else 0 := by
  rw [flipWire_adj_mul_flipWire_same_flip]
  by_cases ha : a = a'
  · subst ha
    simp only [↓reduceIte, hR, Matrix.mul_one]
    refine Finset.sum_congr rfl fun h _ => ?_
    congr 1
    rw [Matrix.mul_assoc (G h)ᴴ, Matrix.single_mul_single_same, mul_one]
  · simp only [ha, ↓reduceIte]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [hR, Matrix.mul_one, Matrix.mul_assoc (G h)ᴴ,
      Matrix.single_mul_single_of_ne _ _ _ _ ha, Matrix.mul_zero, Matrix.zero_mul,
      TC.Sectors.coreOp_zero_right]

private theorem sum_flipWire_adj_mul_self (S : TC.Sectors k D) (x y : TC.Path)
    (R G : Fin 2 → CMatrix (TC.Dat k)) (hR : ∀ h, (R h)ᴴ * R h = 1)
    (hG : ∀ h, (G h)ᴴ * G h = 1) :
    ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
      (amp2 k • flipWire S x y f R G v u)ᴴ * (amp2 k • flipWire S x y f R G v u) =
        S.pathProj x := by
  have hterm : ∀ (f : Fin 2) (u v : TC.Dat k),
      (amp2 k • flipWire S x y f R G v u)ᴴ * (amp2 k • flipWire S x y f R G v u) =
        (2 * (2 ^ k : ℂ))⁻¹ • ∑ h : Fin 2, S.coreOp (Matrix.single x x 1) (Matrix.single h h 1)
          ((G h)ᴴ * Matrix.single u u 1 * G h) := by
    intro f u v
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_amp2_mul_amp2,
      flipWire_adj_mul_flipWire_unitary S x y f R G hR v u v u]
    simp
  simp_rw [hterm]
  have hsum_v : ∀ u : TC.Dat k,
      ∑ _v : TC.Dat k, ∑ h : Fin 2, S.coreOp (Matrix.single x x 1) (Matrix.single h h 1)
        ((G h)ᴴ * Matrix.single u u 1 * G h) =
      (2 ^ k : ℂ) • ∑ h : Fin 2, S.coreOp (Matrix.single x x 1) (Matrix.single h h 1)
        ((G h)ᴴ * Matrix.single u u 1 * G h) := by
    intro u
    rw [Finset.sum_const, Finset.card_univ, TC.card_dat, ← Nat.cast_smul_eq_nsmul ℂ]
    simp [Nat.cast_pow]
  have hsum_u :
      ∑ u : TC.Dat k, ∑ h : Fin 2, S.coreOp (Matrix.single x x 1) (Matrix.single h h 1)
        ((G h)ᴴ * Matrix.single u u 1 * G h) = S.pathProj x := by
    rw [Finset.sum_comm]
    have hinner : ∀ h : Fin 2,
        ∑ u : TC.Dat k, S.coreOp (Matrix.single x x 1) (Matrix.single h h 1)
          ((G h)ᴴ * Matrix.single u u 1 * G h) =
        S.coreOp (Matrix.single x x 1) (Matrix.single h h 1) 1 := by
      intro h
      have hlin : ∀ (s : Finset (TC.Dat k)) (F : TC.Dat k → CMatrix (TC.Dat k)),
          ∑ u ∈ s, S.coreOp (Matrix.single x x 1) (Matrix.single h h 1) (F u) =
            S.coreOp (Matrix.single x x 1) (Matrix.single h h 1) (∑ u ∈ s, F u) := by
        intro s F
        induction s using Finset.cons_induction with
        | empty => simp [TC.Sectors.coreOp_zero_right]
        | cons a s ha ih =>
          simp only [Finset.sum_cons, ih, TC.Sectors.coreOp_add_right]
      rw [hlin, ← Finset.sum_mul, ← Finset.mul_sum, sum_single_diag, Matrix.mul_one, hG h]
    simp_rw [hinner]
    have hlin2 : ∀ (s : Finset (Fin 2)) (F : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
        ∑ h ∈ s, S.coreOp (Matrix.single x x 1) (F h) 1 =
          S.coreOp (Matrix.single x x 1) (∑ h ∈ s, F h) 1 := by
      intro s F
      induction s using Finset.cons_induction with
      | empty => simp [TC.Sectors.coreOp_zero_mid]
      | cons a s ha ih =>
        simp only [Finset.sum_cons, ih, TC.Sectors.coreOp_add_mid]
    rw [hlin2, sum_single_diag, TC.Sectors.pathProj]
  have h2ne : (2 * (2 ^ k : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero k two_ne_zero)
  simp_rw [← Finset.smul_sum, hsum_v, ← Finset.smul_sum, hsum_u]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, smul_smul]
  have hc : (2 * (2 ^ k : ℂ))⁻¹ * (2 ^ k : ℂ) * (2 : ℕ) = 1 := by
    push_cast
    field_simp [h2ne]
  rw [hc, one_smul]

private theorem sum_flipWire_adj_mul_self_swap (S : TC.Sectors k D) (x y : TC.Path)
    (R G : Fin 2 → CMatrix (TC.Dat k)) (hR : ∀ h, (R h)ᴴ * R h = 1)
    (hG : ∀ h, (G h)ᴴ * G h = 1) :
    ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
      (amp2 k • flipWire S x y f R G u v)ᴴ * (amp2 k • flipWire S x y f R G u v) =
        S.pathProj x := by
  conv_lhs => arg 2; ext f; rw [Finset.sum_comm]
  exact sum_flipWire_adj_mul_self S x y R G hR hG

private theorem sum_markX_branchA2_adj_mul (S : TC.Sectors k D) (p : ℝ) (H Y : PIdx k)
    (θ : Theta2 k) :
    ∑ b, ∑ b', markX H Y b b' • ((branchA2 S p θ b)ᴴ * branchA2 S p θ b') = 0 := by
  have houter : ∀ b, ∑ b', markX H Y b b' • ((branchA2 S p θ b)ᴴ * branchA2 S p θ b') =
      match b with
      | .mark f u v =>
        ∑ f', ∑ u', ∑ v', markX H Y (.mark f u v) (.mark f' u' v') •
          ((branchA2 S p θ (.mark f u v))ᴴ * branchA2 S p θ (.mark f' u' v'))
      | _ => 0 := by
    intro b
    cases b with
    | mark f u v =>
      rw [Lab2.sum_univ]
      simp [markX]
    | ord _ _ _ => simp [markX]
    | bot => simp [markX]
    | unused => simp [markX]
  simp_rw [houter]
  rw [Lab2.sum_univ]
  simp only [add_zero, Finset.sum_const_zero, zero_add]
  have hinner : ∀ (f : Fin 2) (u v : TC.Dat k),
      ∑ f', ∑ u', ∑ v', markX H Y (.mark f u v) (.mark f' u' v') •
        ((branchA2 S p θ (.mark f u v))ᴴ * branchA2 S p θ (.mark f' u' v')) =
      (flowSign f : ℂ) • ∑ u', ∑ v',
        (pauli H u u' * (pauli Y)ᵀ v v') •
          ((star (amp2 k) * amp2 k) • (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) •
            (if v = v' then
              ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                (Matrix.single u u' 1)
            else 0)) := by
    intro f u v
    rw [Finset.sum_eq_single f]
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun v' _ => ?_
      simp only [markX, Matrix.of_apply, ↓reduceIte, branchA2, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hfw := flipWire_adj_mul_flipWire_unitary S .zero .bot f (gate2 θ.W) 1
        (conjTranspose_gate2_mul θ.W) v u v' u'
      simp only [Pi.one_apply, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hfw
      rw [hfw]
      congr 1
      rw [star_mul']
      ring
    · intro f' _ hf'
      refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun v' _ => ?_
      simp [markX, Ne.symm hf']
    · intro h
      exact (h (Finset.mem_univ f)).elim
  simp_rw [hinner, ← Finset.smul_sum]
  rw [← Finset.sum_smul, LCFamily2AAux.sum_flowSign, zero_smul]

private theorem sum_mark_branchA2_adj_mul (S : TC.Sectors k D) {p : ℝ} (hp : 0 ≤ p)
    (θ : Theta2 k) :
    ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
      (branchA2 S p θ (.mark f u v))ᴴ * branchA2 S p θ (.mark f u v) =
        (p : ℂ) • S.pathProj .zero := by
  have hterm : ∀ (f : Fin 2) (u v : TC.Dat k),
      (branchA2 S p θ (.mark f u v))ᴴ * branchA2 S p θ (.mark f u v) =
        (p : ℂ) • ((amp2 k • flipWire S .zero .bot f (gate2 θ.W) 1 v u)ᴴ *
          (amp2 k • flipWire S .zero .bot f (gate2 θ.W) 1 v u)) := by
    intro f u v
    simp only [branchA2, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    calc amp2 k * (Real.sqrt p : ℂ) * star (amp2 k * (Real.sqrt p : ℂ))
        = (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) * (amp2 k * star (amp2 k)) := by
            rw [star_mul']; ring
      _ = (p : ℂ) * (amp2 k * star (amp2 k)) := by rw [star_ofReal_sqrt_mul_self hp]
  simp_rw [hterm, ← Finset.smul_sum]
  rw [sum_flipWire_adj_mul_self S .zero .bot (gate2 θ.W) 1 (conjTranspose_gate2_mul θ.W)
    (fun _ => by simp)]

private theorem pathProj_adj_mul_self (S : TC.Sectors k D) (x : TC.Path) :
    (S.pathProj x)ᴴ * S.pathProj x = S.pathProj x := by
  simp [TC.Sectors.pathProj, TC.Sectors.conjTranspose_coreOp, TC.Sectors.coreOp_mul_coreOp,
    Matrix.conjTranspose_single, Matrix.single_mul_single_same]

private theorem unusedProj_adj_mul_self (S : TC.Sectors k D) :
    (S.unusedProj)ᴴ * S.unusedProj = S.unusedProj := by
  simp [TC.Sectors.unusedProj, TC.Sectors.conjTranspose_blockOp, TC.Sectors.blockOp_mul]

private theorem continuous_coreOp {Θ : Type*} [TopologicalSpace Θ] (S : TC.Sectors k D)
    (P : Matrix TC.Path TC.Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    {A : Θ → CMatrix (TC.Dat k)} (hA : Continuous A) :
    Continuous fun θ => S.coreOp P Q (A θ) := by
  refine continuous_matrix fun i j => ?_
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨r, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl j with ⟨x', h', u', rfl⟩ | ⟨r', rfl⟩
  · simp only [TC.Sectors.coreOp_apply_lvl_lvl]
    exact continuous_const.mul (continuous_const.mul (hA.matrix_elem u u'))
  · simp only [TC.Sectors.coreOp_apply_unusedLvl_right]
    exact continuous_const
  · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]
    exact continuous_const
  · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]
    exact continuous_const

private theorem continuous_mat_conjTranspose {Θ ι : Type*} [TopologicalSpace Θ]
    {A : Θ → CMatrix ι} (hA : Continuous A) : Continuous fun θ => (A θ)ᴴ := by
  refine continuous_matrix fun i j => ?_
  simpa [Matrix.conjTranspose_apply] using continuous_star.comp (hA.matrix_elem j i)

private theorem continuous_flipWire {Θ : Type*} [TopologicalSpace Θ] (S : TC.Sectors k D)
    (x y : TC.Path) (f : Fin 2) {R G : Θ → Fin 2 → CMatrix (TC.Dat k)}
    (hR : ∀ h, Continuous fun θ => R θ h) (hG : ∀ h, Continuous fun θ => G θ h)
    (a b : TC.Dat k) :
    Continuous fun θ => flipWire S x y f (R θ) (G θ) a b := by
  refine continuous_finsetSum _ fun h _ => ?_
  exact continuous_coreOp S _ _ (((hR (h + f)).mul continuous_const).mul (hG h))

private theorem continuous_gate2_proj {Θ : Type*} [TopologicalSpace Θ]
    {P : Θ → Pair (Bits k)} (hP : Continuous P) (h : Fin 2) :
    Continuous fun θ => gate2 (P θ) h :=
  continuous_subtype_val.comp ((continuous_pair_get h).comp hP)

private theorem hasDerivAt_coreOp_apply (S : TC.Sectors k D)
    (P : Matrix TC.Path TC.Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    {A : ℝ → CMatrix (TC.Dat k)} {A' : CMatrix (TC.Dat k)} {z : ℝ}
    (hA : ∀ u u', HasDerivAt (fun t => A t u u') (A' u u') z) (i j : Fin D) :
    HasDerivAt (fun t => S.coreOp P Q (A t) i j) (S.coreOp P Q A' i j) z := by
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨r, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl j with ⟨x', h', u', rfl⟩ | ⟨r', rfl⟩
  · simp only [TC.Sectors.coreOp_apply_lvl_lvl]
    exact ((hA u u').const_mul (Q h h')).const_mul (P x x')
  · simp only [TC.Sectors.coreOp_apply_unusedLvl_right]
    exact hasDerivAt_const z 0
  · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]
    exact hasDerivAt_const z 0
  · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]
    exact hasDerivAt_const z 0

private theorem hasDerivAt_flipWire_left (S : TC.Sectors k D) (x y : TC.Path) (f : Fin 2)
    (R : ℝ → Fin 2 → CMatrix (TC.Dat k)) (R' : Fin 2 → CMatrix (TC.Dat k))
    (G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) (z : ℝ)
    (hR : ∀ h u u', HasDerivAt (fun t => R t h u u') (R' h u u') z) (i j : Fin D) :
    HasDerivAt (fun t => flipWire S x y f (R t) G a b i j)
      ((∑ h : Fin 2, S.coreOp (Matrix.single y x 1) (Matrix.single (h + f) h 1)
        (R' (h + f) * Matrix.single a b 1 * G h)) i j) z := by
  simp only [flipWire, Matrix.sum_apply]
  refine HasDerivAt.fun_sum fun h _ => ?_
  refine hasDerivAt_coreOp_apply S _ _ (fun u u' => ?_) i j
  simp only [Matrix.mul_apply]
  refine HasDerivAt.fun_sum fun m _ => ?_
  refine HasDerivAt.mul_const ?_ _
  refine HasDerivAt.fun_sum fun n _ => ?_
  exact (hR (h + f) u n).mul_const _

private theorem hasDerivAt_flipWire_right (S : TC.Sectors k D) (x y : TC.Path) (f : Fin 2)
    (R : Fin 2 → CMatrix (TC.Dat k))
    (G : ℝ → Fin 2 → CMatrix (TC.Dat k)) (G' : Fin 2 → CMatrix (TC.Dat k))
    (a b : TC.Dat k) (z : ℝ)
    (hG : ∀ h u u', HasDerivAt (fun t => G t h u u') (G' h u u') z) (i j : Fin D) :
    HasDerivAt (fun t => flipWire S x y f R (G t) a b i j)
      ((∑ h : Fin 2, S.coreOp (Matrix.single y x 1) (Matrix.single (h + f) h 1)
        (R (h + f) * Matrix.single a b 1 * G' h)) i j) z := by
  simp only [flipWire, Matrix.sum_apply]
  refine HasDerivAt.fun_sum fun h _ => ?_
  refine hasDerivAt_coreOp_apply S _ _ (fun u u' => ?_) i j
  simp only [Matrix.mul_apply]
  refine HasDerivAt.fun_sum fun m _ => ?_
  exact (hG h m u').const_mul _

private theorem hasDerivAt_pauliRightFlow_gate2 (L : PIdx k) (P : Pair (Bits k)) (h : Fin 2)
    (z : ℝ) (u u' : TC.Dat k) :
    HasDerivAt (fun t => gate2 (pauliRightFlow L t P) h u u')
      (((Complex.I * (flowSign h : ℂ)) •
        ((gate2 (pauliRightFlow L z P) h * pauli L * (gate2 (pauliRightFlow L z P) h)ᴴ) *
          gate2 (pauliRightFlow L z P) h)) u u') z := by
  have hd := hasDerivAt_rightFlow_get (pauli L) (pauli_isHermitian L) (pauli_mul_self L) P h z u u'
  refine hd.congr_deriv ?_
  have hR : gate2 (pauliRightFlow L z P) h =
      (P.get h : Matrix (Bits k) (Bits k) ℂ) * pexp (pauli L) (flowSign h * z) := by
    simp [gate2, pauliRightFlow, rightFlow_get, coe_pexpU]
  have hunit : (gate2 (pauliRightFlow L z P) h)ᴴ * gate2 (pauliRightFlow L z P) h = 1 :=
    conjTranspose_gate2_mul _ h
  have heq :
      (P.get h : Matrix (Bits k) (Bits k) ℂ) *
        ((Complex.I * (flowSign h : ℂ)) • (pauli L * pexp (pauli L) (flowSign h * z))) =
      (Complex.I * (flowSign h : ℂ)) •
        ((gate2 (pauliRightFlow L z P) h * pauli L * (gate2 (pauliRightFlow L z P) h)ᴴ) *
          gate2 (pauliRightFlow L z P) h) := by
    rw [Matrix.mul_smul, pexp_comm, ← Matrix.mul_assoc, ← hR]
    simp only [Matrix.mul_assoc, hunit, Matrix.mul_one]
  rw [heq]

private theorem hasDerivAt_pauliLeftFlow_gate2 (L : PIdx k) (P : Pair (Bits k)) (h : Fin 2)
    (z : ℝ) (u u' : TC.Dat k) :
    HasDerivAt (fun t => gate2 (pauliLeftFlow L t P) h u u')
      (((Complex.I * (flowSign h : ℂ)) •
        ((pauli L)ᵀ * gate2 (pauliLeftFlow L z P) h)) u u') z := by
  have hd := hasDerivAt_leftFlow_get (pauli L)ᵀ (pauli_transpose_isHermitian L)
    (pauli_transpose_mul_self L) P h z u u'
  refine hd.congr_deriv ?_
  have hR : gate2 (pauliLeftFlow L z P) h =
      pexp (pauli L)ᵀ (flowSign h * z) * (P.get h : Matrix (Bits k) (Bits k) ℂ) := by
    simp [gate2, pauliLeftFlow, leftFlow_get, coe_pexpU]
  have heq :
      ((Complex.I * (flowSign h : ℂ)) •
        ((pauli L)ᵀ * pexp (pauli L)ᵀ (flowSign h * z))) *
          (P.get h : Matrix (Bits k) (Bits k) ℂ) =
      (Complex.I * (flowSign h : ℂ)) • ((pauli L)ᵀ * gate2 (pauliLeftFlow L z P) h) := by
    rw [Matrix.smul_mul, Matrix.mul_assoc, ← hR]
  rw [heq]

private theorem hasDerivAt_pauliLeftFlow_gate2_adj (L : PIdx k) (P : Pair (Bits k)) (h : Fin 2)
    (z : ℝ) (u u' : TC.Dat k) :
    HasDerivAt (fun t => (gate2 (pauliLeftFlow L t P) h)ᴴ u u')
      ((-((Complex.I * (flowSign h : ℂ)) •
        (((gate2 (pauliLeftFlow L z P) h)ᴴ * (pauli L)ᵀ * gate2 (pauliLeftFlow L z P) h) *
          (gate2 (pauliLeftFlow L z P) h)ᴴ))) u u') z := by
  have key := (hasDerivAt_mul_pexp_mul_apply (pauli_transpose_mul_self L)
    (gate2 P h)ᴴ (1 : Matrix (Bits k) (Bits k) ℂ) (-(flowSign h * z)) u u').scomp z
    (((hasDerivAt_id' z).const_mul (flowSign h)).neg)
  have hfun : (fun t => (gate2 (pauliLeftFlow L t P) h)ᴴ u u') =
      (fun t => ((gate2 P h)ᴴ * pexp (pauli L)ᵀ t * (1 : Matrix (Bits k) (Bits k) ℂ)) u u') ∘
        (fun t => -(flowSign h * t)) := by
    funext t
    have hG : gate2 (pauliLeftFlow L t P) h = pexp (pauli L)ᵀ (flowSign h * t) * gate2 P h := by
      simp [gate2, pauliLeftFlow, leftFlow_get, coe_pexpU]
    simp only [Function.comp_apply, Matrix.mul_one]
    rw [hG, Matrix.conjTranspose_mul,
      show (pexp (pauli L)ᵀ (flowSign h * t))ᴴ = star (pexp (pauli L)ᵀ (flowSign h * t)) from rfl,
      star_pexp (pauli_transpose_isHermitian L)]
  rw [hfun]
  refine key.congr_deriv ?_
  have hRz : (gate2 (pauliLeftFlow L z P) h)ᴴ =
      (gate2 P h)ᴴ * pexp (pauli L)ᵀ (-(flowSign h * z)) := by
    have hG : gate2 (pauliLeftFlow L z P) h = pexp (pauli L)ᵀ (flowSign h * z) * gate2 P h := by
      simp [gate2, pauliLeftFlow, leftFlow_get, coe_pexpU]
    rw [hG, Matrix.conjTranspose_mul,
      show (pexp (pauli L)ᵀ (flowSign h * z))ᴴ = star (pexp (pauli L)ᵀ (flowSign h * z)) from rfl,
      star_pexp (pauli_transpose_isHermitian L)]
  have hunit : gate2 (pauliLeftFlow L z P) h * (gate2 (pauliLeftFlow L z P) h)ᴴ = 1 :=
    gate2_mul_conjTranspose _ h
  have hmat :
      ((gate2 P h)ᴴ * (Complex.I • ((pauli L)ᵀ * pexp (pauli L)ᵀ (-(flowSign h * z)))) * 1) =
        Complex.I • ((gate2 (pauliLeftFlow L z P) h)ᴴ * (pauli L)ᵀ) := by
    rw [Matrix.mul_one, Matrix.mul_smul, pexp_comm, ← Matrix.mul_assoc, ← hRz]
  rw [hmat]
  simp only [Matrix.mul_assoc, hunit, Matrix.smul_apply, Matrix.neg_apply,
    smul_eq_mul, Complex.real_smul, mul_one, Complex.ofReal_neg]
  ring

end LCFamily2Aux

/-! ### The boxes -/

section Boxes

variable {k D : ℕ} (S : TC.Sectors k D)

/-- Box `A` in Gram form (`TC.EnvBox`, R15): branches `branchA2 S p θ`, environment vector of
branch `b` the column `b` of the bias operator `Q_τ = biasOp τ H Y`. -/
def boxA2Env (p τ : ℝ) (H Y : PIdx k) (θ : Theta2 k) : TC.EnvBox (Fin D) (Lab2 k) (Lab2 k) :=
  TC.EnvBox.ofFactor (branchA2 S p θ) (biasOp τ H Y)

/-- Box `B` in Gram form: branches `branchB2 S θ`, the environment records the branch label. -/
def boxB2Env (θ : Theta2 k) : TC.EnvBox (Fin D) (Lab2 k) (Lab2 k) :=
  TC.EnvBox.ofFactor (branchB2 S θ) 1

/-- **Box `A`** of the regime-2 family (LC D13): its Stinespring isometry, label second. -/
def boxA2 (p τ : ℝ) (H Y : PIdx k) (θ : Theta2 k) : Matrix (Fin D × Lab2 k) (Fin D) ℂ :=
  (boxA2Env S p τ H Y θ).iso

/-- **Box `B`** of the regime-2 family (LC D13): its Stinespring isometry, label second. -/
def boxB2 (θ : Theta2 k) : Matrix (Fin D × Lab2 k) (Fin D) ℂ :=
  (boxB2Env S θ).iso

/-- The Gram matrix of `A`'s environment vectors: `Q_τᴴ Q_τ = 1 + τ X` (C36(a)). -/
theorem gram_boxA2Env {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (p : ℝ) (H Y : PIdx k)
    (θ : Theta2 k) : (boxA2Env S p τ H Y θ).gram = 1 + (τ : ℂ) • markX H Y := by
  rw [boxA2Env, TC.EnvBox.gram_ofFactor, conjTranspose_biasOp_mul_self hτ]

/-- The Gram matrix of `B`'s environment vectors is the identity. -/
theorem gram_boxB2Env (θ : Theta2 k) : (boxB2Env S θ).gram = 1 := by
  rw [boxB2Env, TC.EnvBox.gram_ofFactor, Matrix.conjTranspose_one, Matrix.one_mul]

/-! #### Kraus operators -/

/-- The Kraus operators of `A`: `K_l = ∑_b Q_τ(l, b) B_b`. -/
theorem krausOf_boxA2 (p τ : ℝ) (H Y : PIdx k) (θ : Theta2 k) (l : Lab2 k) :
    TC.krausOf (boxA2 S p τ H Y θ) l = ∑ b, biasOp τ H Y l b • branchA2 S p θ b :=
  rfl

/-- Off the marks the bias does nothing: `K_l = B_l` for the ordinary labels, `bot` and
`unused`. -/
theorem krausOf_boxA2_of_isMark_eq_false (p τ : ℝ) (H Y : PIdx k) (θ : Theta2 k) {l : Lab2 k}
    (hl : l.isMark = false) : TC.krausOf (boxA2 S p τ H Y θ) l = branchA2 S p θ l := by
  rw [krausOf_boxA2]
  simp only [LCFamily2Aux.biasOp_apply_of_isMark_eq_false τ H Y hl, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The Kraus operator of a mark label: `α B_l + β ∑_{u', v'} (-1)^f H_{u u'} (Yᵀ)_{v v'}
B_{mark f u' v'}`. -/
theorem krausOf_boxA2_mark (p τ : ℝ) (H Y : PIdx k) (θ : Theta2 k) (f : Fin 2)
    (u v : TC.Dat k) :
    TC.krausOf (boxA2 S p τ H Y θ) (.mark f u v) =
      ((biasCoeffs τ).1 : ℂ) • branchA2 S p θ (.mark f u v) +
        ((biasCoeffs τ).2 : ℂ) • ∑ u', ∑ v',
          ((flowSign f : ℂ) * (pauli H u u' * (pauli Y)ᵀ v v')) • branchA2 S p θ (.mark f u' v') := by
  rw [krausOf_boxA2, Lab2.sum_univ]
  have hord : ∀ f' u' v', biasOp τ H Y (.mark f u v) (.ord f' u' v') = 0 := by
    intro f' u' v'; simp [biasOp, markProj, markX, Lab2.isMark]
  have hbot : biasOp τ H Y (.mark f u v) .bot = 0 := by
    simp [biasOp, markProj, markX, Lab2.isMark]
  have hun : biasOp τ H Y (.mark f u v) .unused = 0 := by
    simp [biasOp, markProj, markX, Lab2.isMark]
  simp only [hord, hbot, hun, zero_smul, Finset.sum_const_zero, zero_add, add_zero]
  have hmark : ∀ f' u' v', biasOp τ H Y (.mark f u v) (.mark f' u' v') =
      (if (Lab2.mark f u v : Lab2 k) = .mark f' u' v' then ((biasCoeffs τ).1 : ℂ) else 0) +
      (if f = f' then ((biasCoeffs τ).2 : ℂ) *
        ((flowSign f : ℂ) * (pauli H u u' * (pauli Y)ᵀ v v')) else 0) := by
    intro f' u' v'
    simp only [biasOp, markProj, markX, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Lab2.isMark,
      ↓reduceIte, mul_one, mul_ite, mul_zero, sub_self, zero_add]
  simp_rw [hmark, add_smul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single f]
    · rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro v' _ hv'; simp [hv'.symm]
        · intro h; exact (h (Finset.mem_univ v)).elim
      · intro u' _ hu'; exact Finset.sum_eq_zero fun v' _ => by simp [hu'.symm]
      · intro h; exact (h (Finset.mem_univ u)).elim
    · intro f' _ hf'; exact Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun v' _ => by
        simp [hf'.symm]
    · intro h; exact (h (Finset.mem_univ f)).elim
  · rw [Finset.sum_eq_single f]
    · simp only [↓reduceIte, Finset.smul_sum, smul_smul]
    · intro f' _ hf'; exact Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun v' _ => by
        simp [hf'.symm]
    · intro h; exact (h (Finset.mem_univ f)).elim

/-- The Kraus operators of `B` are its branches. -/
theorem krausOf_boxB2 (θ : Theta2 k) : TC.krausOf (boxB2 S θ) = branchB2 S θ := by
  funext l
  simp [boxB2, boxB2Env, TC.EnvBox.kraus, TC.EnvBox.ofFactor, Matrix.one_apply, ite_smul]

/-- At zero bias, `A` records the branch label (and does not depend on `H`, `Y`; C39). -/
theorem boxA2_tau_zero (p : ℝ) (H Y : PIdx k) (θ : Theta2 k) :
    boxA2 S p 0 H Y θ = TC.stine (branchA2 S p θ) := by
  have hk : (boxA2Env S p 0 H Y θ).kraus = branchA2 S p θ := by
    funext l
    simp [boxA2Env, TC.EnvBox.kraus, TC.EnvBox.ofFactor, biasOp_zero, Matrix.one_apply,
      ite_smul]
  simp only [boxA2, TC.EnvBox.iso, hk]

/-- **The bias commutes out** (LC C38.1): `V_A(τ) = (1 ⊗ Q_τ) V_A(0)`, with `Q_τ = biasOp τ H Y`
on the label register. -/
theorem boxA2_bias (p τ : ℝ) (H Y : PIdx k) (θ : Theta2 k) :
    boxA2 S p τ H Y θ = ((1 : CMatrix (Fin D)) ⊗ₖ biasOp τ H Y) * boxA2 S p 0 H Y θ := by
  ext ⟨x, l⟩ y
  rw [boxA2_tau_zero, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, TC.stine_apply,
      ← TC.krausOf_apply (boxA2 S p τ H Y θ), krausOf_boxA2, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun l' _ => by
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hx')]
  · intro hx
    exact (hx (Finset.mem_univ x)).elim

/-! #### Isometries (C34, C36(a), [H1]) -/

/-- **`A` is an isometry** (LC C34, C36(a); LApp [H1](1)-(4)) for every hidden parameter, every
`p ∈ [0, 1]`, `τ ∈ [-1, 1]` and all `H, Y`. -/
theorem boxA2_iso {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : PIdx k) (θ : Theta2 k) : (boxA2 S p τ H Y θ)ᴴ * boxA2 S p τ H Y θ = 1 := by
  refine TC.EnvBox.iso_isometry_of ?_
  rw [gram_boxA2Env S hτ]
  have hsplit : ∑ b, ∑ b', (1 + (τ : ℂ) • markX H Y) b b' •
      ((branchA2 S p θ b)ᴴ * branchA2 S p θ b') =
      (∑ b, (branchA2 S p θ b)ᴴ * branchA2 S p θ b) +
        (τ : ℂ) • ∑ b, ∑ b', markX H Y b b' • ((branchA2 S p θ b)ᴴ * branchA2 S p θ b') := by
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, add_smul,
      Finset.sum_add_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Finset.smul_sum, smul_smul]
  rw [show (boxA2Env S p τ H Y θ).B = branchA2 S p θ from rfl, hsplit,
    LCFamily2Aux.sum_markX_branchA2_adj_mul, smul_zero, add_zero, Lab2.sum_univ]
  have hord : ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
      (branchA2 S p θ (.ord f u v))ᴴ * branchA2 S p θ (.ord f u v) =
      ((1 - p : ℝ) : ℂ) • S.pathProj .zero + S.pathProj .one := by
    have hterm : ∀ (f : Fin 2) (u v : TC.Dat k),
        (branchA2 S p θ (.ord f u v))ᴴ * branchA2 S p θ (.ord f u v) =
        ((1 - p : ℝ) : ℂ) • ((amp2 k • flipWire S .zero .one f (fun h => (gate2 θ.G h)ᴴ) 1 v u)ᴴ *
          (amp2 k • flipWire S .zero .one f (fun h => (gate2 θ.G h)ᴴ) 1 v u)) +
        (amp2 k • flipWire S .one .zero f (gate2 θ.U) 1 u v)ᴴ *
          (amp2 k • flipWire S .one .zero f (gate2 θ.U) 1 u v) := by
      intro f u v
      have hc1 : (flipWire S .zero .one f (fun h => (gate2 θ.G h)ᴴ) 1 v u)ᴴ *
          flipWire S .one .zero f (gate2 θ.U) 1 u v = 0 :=
        LCFamily2Aux.flipWire_adj_mul_flipWire_of_ne S _ _ _ _ (by decide) _ _ _ _ _ _ _ _ _ _
      have hc2 : (flipWire S .one .zero f (gate2 θ.U) 1 u v)ᴴ *
          flipWire S .zero .one f (fun h => (gate2 θ.G h)ᴴ) 1 v u = 0 :=
        LCFamily2Aux.flipWire_adj_mul_flipWire_of_ne S _ _ _ _ (by decide) _ _ _ _ _ _ _ _ _ _
      have hsq : star (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) :=
        LCFamily2Aux.star_ofReal_sqrt_mul_self (sub_nonneg.mpr hp.2)
      simp only [branchA2, smul_add, Matrix.conjTranspose_add, add_mul, mul_add,
        Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc1, hc2,
        smul_zero, add_zero, zero_add]
      congr 1
      rw [show amp2 k * (Real.sqrt (1 - p) : ℂ) * star (amp2 k * (Real.sqrt (1 - p) : ℂ)) =
          (star (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) * (amp2 k * star (amp2 k)) by
          rw [star_mul']; ring, hsq]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [LCFamily2Aux.sum_flipWire_adj_mul_self S .zero .one (fun h => (gate2 θ.G h)ᴴ) 1
          (fun h => by simpa using gate2_mul_conjTranspose θ.G h) (fun _ => by simp),
        LCFamily2Aux.sum_flipWire_adj_mul_self_swap S .one .zero (gate2 θ.U) 1
          (conjTranspose_gate2_mul θ.U) (fun _ => by simp)]
  rw [hord, LCFamily2Aux.sum_mark_branchA2_adj_mul S hp.1 θ,
    show branchA2 S p θ .bot = S.pathProj .bot from rfl,
    show branchA2 S p θ .unused = S.unusedProj from rfl,
    LCFamily2Aux.pathProj_adj_mul_self, LCFamily2Aux.unusedProj_adj_mul_self]
  have hcombine : ((1 - p : ℝ) : ℂ) • S.pathProj .zero + S.pathProj .one +
      (p : ℂ) • S.pathProj .zero = S.pathProj .zero + S.pathProj .one := by
    calc ((1 - p : ℝ) : ℂ) • S.pathProj .zero + S.pathProj .one + (p : ℂ) • S.pathProj .zero
        = (((1 - p : ℝ) : ℂ) + (p : ℂ)) • S.pathProj .zero + S.pathProj .one := by
            rw [add_smul]; abel
      _ = S.pathProj .zero + S.pathProj .one := by
            rw [← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_smul]
  rw [hcombine]
  exact S.pathProj_three_add_unusedProj

/-- **`B` is an isometry** (LC C34; LApp [H1](1),(3),(4)) for every hidden parameter. -/
theorem boxB2_iso (θ : Theta2 k) : (boxB2 S θ)ᴴ * boxB2 S θ = 1 := by
  refine TC.EnvBox.iso_isometry_of ?_
  rw [gram_boxB2Env S]
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, show (boxB2Env S θ).B = branchB2 S θ from rfl, Lab2.sum_univ]
  have hord : ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
      (branchB2 S θ (.ord f u v))ᴴ * branchB2 S θ (.ord f u v) =
      S.pathProj .zero + S.pathProj .one := by
    have hterm : ∀ (f : Fin 2) (u v : TC.Dat k),
        (branchB2 S θ (.ord f u v))ᴴ * branchB2 S θ (.ord f u v) =
        (amp2 k • flipWire S .zero .one f 1 1 v u)ᴴ *
          (amp2 k • flipWire S .zero .one f 1 1 v u) +
        (amp2 k • flipWire S .one .zero f (gate2 θ.V) (gate2 θ.G) u v)ᴴ *
          (amp2 k • flipWire S .one .zero f (gate2 θ.V) (gate2 θ.G) u v) := by
      intro f u v
      have hc1 : (flipWire S .zero .one f 1 1 v u)ᴴ *
          flipWire S .one .zero f (gate2 θ.V) (gate2 θ.G) u v = 0 :=
        LCFamily2Aux.flipWire_adj_mul_flipWire_of_ne S _ _ _ _ (by decide) _ _ _ _ _ _ _ _ _ _
      have hc2 : (flipWire S .one .zero f (gate2 θ.V) (gate2 θ.G) u v)ᴴ *
          flipWire S .zero .one f 1 1 v u = 0 :=
        LCFamily2Aux.flipWire_adj_mul_flipWire_of_ne S _ _ _ _ (by decide) _ _ _ _ _ _ _ _ _ _
      simp only [branchB2, smul_add, Matrix.conjTranspose_add, add_mul, mul_add,
        Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc1, hc2,
        smul_zero, add_zero, zero_add]
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [LCFamily2Aux.sum_flipWire_adj_mul_self S .zero .one 1 1 (fun _ => by simp)
          (fun _ => by simp),
        LCFamily2Aux.sum_flipWire_adj_mul_self_swap S .one .zero (gate2 θ.V) (gate2 θ.G)
          (conjTranspose_gate2_mul θ.V) (conjTranspose_gate2_mul θ.G)]
  rw [hord]
  simp only [branchB2, Matrix.conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero, add_zero,
    LCFamily2Aux.pathProj_adj_mul_self, LCFamily2Aux.unusedProj_adj_mul_self]
  exact S.pathProj_three_add_unusedProj

/-- The Kraus family of `A` is complete (a channel). -/
theorem boxA2_complete {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : PIdx k) (θ : Theta2 k) :
    ∑ l, (TC.krausOf (boxA2 S p τ H Y θ) l)ᴴ * TC.krausOf (boxA2 S p τ H Y θ) l = 1 :=
  TC.krausOf_complete (boxA2_iso S hp hτ H Y θ)

/-- The Kraus family of `B` is complete (a channel). -/
theorem boxB2_complete (θ : Theta2 k) :
    ∑ l, (TC.krausOf (boxB2 S θ) l)ᴴ * TC.krausOf (boxB2 S θ) l = 1 :=
  TC.krausOf_complete (boxB2_iso S θ)

/-! #### The channel is affine in `τ` (C36(b)) -/

/-- The mark term of C36(b): `ρ ↦ ∑_{b,b'} X(b', b) B_b ρ B_{b'}ᴴ` with `X = markX H Y`, that
is `ρ ↦ Tr_env(X T_0 ρ T_0ᴴ)` (`markTerm_apply`). -/
def markTerm (p : ℝ) (H Y : PIdx k) (θ : Theta2 k) : MatrixMap (Fin D) (Fin D) :=
  TC.gramMap (branchA2 S p θ) (markX H Y)

/-- **The channel of `A` is affine in `τ`** (LC C36(b); LApp [H1](6)). -/
theorem boxA2_affine {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (p : ℝ) (H Y : PIdx k)
    (θ : Theta2 k) :
    MatrixMap.ofKraus (TC.krausOf (boxA2 S p τ H Y θ)) =
      MatrixMap.ofKraus (TC.krausOf (boxA2 S p 0 H Y θ)) + (τ : ℂ) • markTerm S p H Y θ := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hL : MatrixMap.ofKraus (TC.krausOf (boxA2 S p τ H Y θ)) =
      TC.gramMap (branchA2 S p θ) (1 + (τ : ℂ) • markX H Y) := by
    change MatrixMap.ofKraus (boxA2Env S p τ H Y θ).kraus = _
    rw [TC.EnvBox.channel_eq_gram, gram_boxA2Env S hτ]
    rfl
  have hR : MatrixMap.ofKraus (TC.krausOf (boxA2 S p 0 H Y θ)) =
      TC.gramMap (branchA2 S p θ) 1 := by
    change MatrixMap.ofKraus (boxA2Env S p 0 H Y θ).kraus = _
    rw [TC.EnvBox.channel_eq_gram, gram_boxA2Env S h0]
    simp only [Complex.ofReal_zero, zero_smul, add_zero]
    rfl
  rw [hL, hR, TC.gramMap_add, TC.gramMap_smul, markTerm]

/-- The mark term as a partial trace (C36(b)): `Tr_env((1 ⊗ X) V₀ ρ V₀ᴴ)`, `V₀` the box at
`τ = 0`. -/
theorem markTerm_apply (p : ℝ) (H Y : PIdx k) (θ : Theta2 k) (ρ : CMatrix (Fin D)) :
    markTerm S p H Y θ ρ = QIT.partialTraceB (((1 : CMatrix (Fin D)) ⊗ₖ markX H Y) *
      (boxA2 S p 0 H Y θ * ρ * (boxA2 S p 0 H Y θ)ᴴ)) := by
  let X₀ : TC.EnvBox (Fin D) (Lab2 k) (Lab2 k) := TC.EnvBox.ofFactor (branchA2 S p θ) 1
  have hX₀ : X₀.iso = boxA2 S p 0 H Y θ := by
    have hk : X₀.kraus = branchA2 S p θ := by
      funext l
      simp [X₀, TC.EnvBox.kraus, TC.EnvBox.ofFactor, Matrix.one_apply, ite_smul]
    rw [boxA2_tau_zero]
    simp only [TC.EnvBox.iso, hk]
  have hG : X₀.gramWith (markX H Y) = markX H Y := by
    ext b b'
    simp [X₀, TC.EnvBox.gramWith, TC.EnvBox.ofFactor, dotProduct, Matrix.mulVec, Matrix.one_apply]
  rw [← hX₀, TC.EnvBox.gram_insertion_partialTrace X₀ (markX H Y) ρ, hG, markTerm]
  rfl

/-! #### One slot of the mark count (C37.2) -/

/-- **A mark has probability `p` on path 0, whatever the bias** (LC C37.2):
`V_Aᴴ (1 ⊗ Π^mark) V_A = p Π_0` for `τ ∈ [-1, 1]`. -/
theorem boxA2_markProj {p τ : ℝ} (hp : 0 ≤ p) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : PIdx k)
    (θ : Theta2 k) :
    (boxA2 S p τ H Y θ)ᴴ * ((1 : CMatrix (Fin D)) ⊗ₖ markProj k) * boxA2 S p τ H Y θ =
      (p : ℂ) • S.pathProj .zero := by
  rw [boxA2, TC.EnvBox.gram_insertion]
  have hG : (boxA2Env S p τ H Y θ).gramWith (markProj k) = markProj k + (τ : ℂ) • markX H Y := by
    have heq : (boxA2Env S p τ H Y θ).gramWith (markProj k) =
        (biasOp τ H Y)ᴴ * markProj k * biasOp τ H Y := by
      ext b b'
      simp only [boxA2Env, TC.EnvBox.gramWith, TC.EnvBox.ofFactor, dotProduct, Matrix.mulVec,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.star_apply, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring
    rw [heq, (biasOp_isHermitian τ H Y).eq, biasOp_markProj_biasOp hτ H Y]
  rw [hG, show (boxA2Env S p τ H Y θ).B = branchA2 S p θ from rfl]
  simp only [Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul,
    Finset.sum_add_distrib, mul_smul]
  simp_rw [← Finset.smul_sum]
  rw [LCFamily2Aux.sum_markX_branchA2_adj_mul, smul_zero, add_zero, Lab2.sum_univ]
  have hord : ∀ f u v b', markProj k (.ord f u v) b' = 0 := fun _ _ _ b' => by
    rw [markProj, Matrix.diagonal_apply]; split_ifs with h <;> simp_all [Lab2.isMark]
  have hbot : ∀ b', markProj k .bot b' = 0 := fun b' => by
    rw [markProj, Matrix.diagonal_apply]; split_ifs with h <;> simp_all [Lab2.isMark]
  have hun : ∀ b', markProj k .unused b' = 0 := fun b' => by
    rw [markProj, Matrix.diagonal_apply]; split_ifs with h <;> simp_all [Lab2.isMark]
  simp only [hord, hbot, hun, zero_smul, Finset.sum_const_zero, zero_add, add_zero]
  have hmark : ∀ f u v,
      ∑ b', markProj k (.mark f u v) b' • ((branchA2 S p θ (.mark f u v))ᴴ * branchA2 S p θ b') =
      (branchA2 S p θ (.mark f u v))ᴴ * branchA2 S p θ (.mark f u v) := by
    intro f u v
    rw [Finset.sum_eq_single (.mark f u v)]
    · simp [markProj, Lab2.isMark]
    · intro b' _ hb'; simp [markProj, hb'.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hmark]
  exact LCFamily2Aux.sum_mark_branchA2_adj_mul S hp θ

/-- `B` never marks. -/
theorem boxB2_markProj (θ : Theta2 k) :
    (boxB2 S θ)ᴴ * ((1 : CMatrix (Fin D)) ⊗ₖ markProj k) * boxB2 S θ = 0 := by
  rw [boxB2, TC.EnvBox.gram_insertion]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun b' _ => ?_
  cases b with
  | mark f u v => simp [boxB2Env, TC.EnvBox.ofFactor, branchB2]
  | ord f u v =>
    have h0 : (boxB2Env S θ).gramWith (markProj k) (.ord f u v) b' = 0 := by
      cases b' <;> simp [boxB2Env, TC.EnvBox.gramWith, TC.EnvBox.ofFactor, markProj, dotProduct,
        Matrix.mulVec, Matrix.diagonal_apply, Matrix.one_apply, Lab2.isMark]
    rw [h0, zero_smul]
  | bot =>
    have h0 : (boxB2Env S θ).gramWith (markProj k) .bot b' = 0 := by
      cases b' <;> simp [boxB2Env, TC.EnvBox.gramWith, TC.EnvBox.ofFactor, markProj, dotProduct,
        Matrix.mulVec, Matrix.diagonal_apply, Matrix.one_apply, Lab2.isMark]
    rw [h0, zero_smul]
  | unused =>
    have h0 : (boxB2Env S θ).gramWith (markProj k) .unused b' = 0 := by
      cases b' <;> simp [boxB2Env, TC.EnvBox.gramWith, TC.EnvBox.ofFactor, markProj, dotProduct,
        Matrix.mulVec, Matrix.diagonal_apply, Matrix.one_apply, Lab2.isMark]
    rw [h0, zero_smul]

/-! #### `A'` and the mixture `(A + pA')/(1+p)` ([H1](5), [H16](1)) -/

/-- **`A'`** (Appendix E): the same mark with probability one on path 0, i.e. `boxA2` at
`p = 1`. -/
def markBoxA' (τ : ℝ) (H Y : PIdx k) (θ : Theta2 k) : Matrix (Fin D × Lab2 k) (Fin D) ℂ :=
  boxA2 S 1 τ H Y θ

/-- The mixture `(A + pA')/(1+p)` in Gram form: Kraus family
`√(1/(1+p)) K_A ⊕ √(p/(1+p)) K_{A'}` (`TC.EnvBox.mix`). -/
def mixBoxA (p τ : ℝ) (H Y : PIdx k) (θ : Theta2 k) :
    TC.EnvBox (Fin D) (Lab2 k ⊕ Lab2 k) (Lab2 k ⊕ Lab2 k) :=
  TC.EnvBox.mix (1 / (1 + p)) (p / (1 + p)) (boxA2Env S p τ H Y θ) (boxA2Env S 1 τ H Y θ)

/-- The isometry of the mixture `(A + pA')/(1+p)`. -/
def mixA2 (p τ : ℝ) (H Y : PIdx k) (θ : Theta2 k) :
    Matrix (Fin D × (Lab2 k ⊕ Lab2 k)) (Fin D) ℂ :=
  (mixBoxA S p τ H Y θ).iso

/-- **`(A + pA')/(1+p)` is a channel** (LApp [H1](5), `mixBox_complete`). -/
theorem mixBox_complete {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : PIdx k) (θ : Theta2 k) :
    ∑ l, ((mixBoxA S p τ H Y θ).kraus l)ᴴ * (mixBoxA S p τ H Y θ).kraus l = 1 := by
  have h1 : (0 : ℝ) < 1 + p := by linarith [hp.1]
  exact TC.EnvBox.mix_complete (div_nonneg zero_le_one h1.le) (div_nonneg hp.1 h1.le)
    (by rw [← add_div, div_self h1.ne']) (boxA2_complete S hp hτ H Y θ)
    (boxA2_complete S ⟨zero_le_one, le_rfl⟩ hτ H Y θ)

theorem mixA2_iso {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : PIdx k) (θ : Theta2 k) : (mixA2 S p τ H Y θ)ᴴ * mixA2 S p τ H Y θ = 1 :=
  TC.stine_isometry (mixBox_complete S hp hτ H Y θ)

/-- The channel of the mixture is `(1/(1+p)) A + (p/(1+p)) A'`. -/
theorem channel_mixA2 {p : ℝ} (hp : 0 ≤ p) (τ : ℝ) (H Y : PIdx k) (θ : Theta2 k) :
    MatrixMap.ofKraus (TC.krausOf (mixA2 S p τ H Y θ)) =
      ((1 / (1 + p) : ℝ) : ℂ) • MatrixMap.ofKraus (TC.krausOf (boxA2 S p τ H Y θ)) +
        ((p / (1 + p) : ℝ) : ℂ) • MatrixMap.ofKraus (TC.krausOf (markBoxA' S τ H Y θ)) :=
  TC.EnvBox.channel_mix (div_nonneg zero_le_one (by linarith)) (div_nonneg hp (by linarith)) _ _

/-! #### Continuity and the family -/

theorem continuous_boxA2 (p τ : ℝ) (H Y : PIdx k) : Continuous (boxA2 S p τ H Y) := by
  refine TC.EnvBox.continuous_iso (boxA2Env S p τ H Y) (fun b => ?_) (fun _ _ => continuous_const)
  have hG : ∀ h, Continuous fun θ : Theta2 k => (gate2 θ.G h)ᴴ := fun h =>
    LCFamily2Aux.continuous_mat_conjTranspose
      (LCFamily2Aux.continuous_gate2_proj (continuous_fst.comp continuous_fst) h)
  have hU : ∀ h, Continuous fun θ : Theta2 k => gate2 θ.U h := fun h =>
    LCFamily2Aux.continuous_gate2_proj (continuous_snd.comp continuous_fst) h
  have hW : ∀ h, Continuous fun θ : Theta2 k => gate2 θ.W h := fun h =>
    LCFamily2Aux.continuous_gate2_proj (continuous_snd.comp continuous_snd) h
  cases b with
  | ord f u v =>
    refine continuous_const.smul ((continuous_const.smul ?_).add ?_)
    · exact LCFamily2Aux.continuous_flipWire S .zero .one f hG (fun _ => continuous_const) v u
    · exact LCFamily2Aux.continuous_flipWire S .one .zero f hU (fun _ => continuous_const) u v
  | mark f u v =>
    exact continuous_const.smul (continuous_const.smul
      (LCFamily2Aux.continuous_flipWire S .zero .bot f hW (fun _ => continuous_const) v u))
  | bot => exact continuous_const
  | unused => exact continuous_const

theorem continuous_boxB2 : Continuous (boxB2 S) := by
  refine TC.EnvBox.continuous_iso (boxB2Env S) (fun b => ?_) (fun _ _ => continuous_const)
  have hG : ∀ h, Continuous fun θ : Theta2 k => gate2 θ.G h := fun h =>
    LCFamily2Aux.continuous_gate2_proj (continuous_fst.comp continuous_fst) h
  have hV : ∀ h, Continuous fun θ : Theta2 k => gate2 θ.V h := fun h =>
    LCFamily2Aux.continuous_gate2_proj (continuous_fst.comp continuous_snd) h
  cases b with
  | ord f u v =>
    refine continuous_const.smul (continuous_const.add ?_)
    exact LCFamily2Aux.continuous_flipWire S .one .zero f hV hG u v
  | mark _ _ _ => exact continuous_const
  | bot => exact continuous_const
  | unused => exact continuous_const

/-- **The regime-2 family** (LC D13, D8): hidden parameters `Theta2 k` with four independent
Haar pairs, boxes `boxA2 S p τ H Y`, `boxB2 S`, for `p ∈ [0, 1]`, `τ ∈ [-1, 1]` and Paulis
`H, Y` (the paper takes `H ≠ I`). -/
def fam2 (p τ : ℝ) (H Y : PIdx k) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) : Family D where
  Θ := Theta2 k
  μ := haar2 k
  prob := inferInstance
  LA := Lab2 k
  LB := Lab2 k
  VA := boxA2 S p τ H Y
  VB := boxB2 S
  isoA := boxA2_iso S hp hτ H Y
  isoB := boxB2_iso S
  contA := continuous_boxA2 S p τ H Y
  contB := continuous_boxB2 S

theorem fam2_VA (p τ : ℝ) (H Y : PIdx k) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) : (fam2 S p τ H Y hp hτ).VA = boxA2 S p τ H Y :=
  rfl

theorem fam2_VB (p τ : ℝ) (H Y : PIdx k) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) : (fam2 S p τ H Y hp hτ).VB = boxB2 S :=
  rfl

/-- The mark probability `p = δ/(βb)` of the two-list parameters lies in `[0, 1]`. -/
theorem highP_mem_Icc {cs : TC.HighConsts} (P : TC.HighParams cs k) : P.p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨P.p_pos.le, P.p_le_half.trans (by norm_num)⟩

/-- The regime-2 family for the two-list parameters (`p = δ/(βb)`, master plan 3.3). -/
def fam2High {cs : TC.HighConsts} (P : TC.HighParams cs k) (τ : ℝ) (H Y : PIdx k)
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) : Family D :=
  fam2 S P.p τ H Y (highP_mem_Icc P) hτ

/-! #### The variations: generators, invariances and derivative insertions (`flow_forms`) -/

/-- The generator `∑_h i(-1)^h |x, h⟩⟨x, h| ⊗ R_h K R_hᴴ` on path `x` (zero on the other paths
and on the unused levels). -/
def rotGen (x : TC.Path) (R : Fin 2 → CMatrix (TC.Dat k)) (K : CMatrix (TC.Dat k)) :
    CMatrix (Fin D) :=
  ∑ h : Fin 2, (Complex.I * (flowSign h : ℂ)) •
    S.coreOp (Matrix.single x x 1) (Matrix.single h h 1) (R h * K * (R h)ᴴ)

private theorem LCFamily2Aux.rotGen_mul_flipWire_of_ne (x' x y : TC.Path) (hxy : x' ≠ y)
    (f : Fin 2) (R' R G : Fin 2 → CMatrix (TC.Dat k)) (K : CMatrix (TC.Dat k))
    (a b : TC.Dat k) :
    rotGen S x' R' K * flipWire S x y f R G a b = 0 := by
  rw [rotGen, flipWire, Finset.sum_mul]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun h' _ => ?_
  rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hxy,
    TC.Sectors.coreOp_zero_left, smul_zero]

private theorem LCFamily2Aux.rotGen_mul_flipWire_eq (x y : TC.Path) (f : Fin 2)
    (R G : Fin 2 → CMatrix (TC.Dat k)) (K : CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    rotGen S y R K * flipWire S x y f R G a b =
      ∑ h : Fin 2, S.coreOp (Matrix.single y x 1) (Matrix.single (h + f) h 1)
        (((Complex.I * (flowSign (h + f) : ℂ)) • ((R (h + f) * K * (R (h + f))ᴴ) * R (h + f))) *
          Matrix.single a b 1 * G h) := by
  rw [rotGen, flipWire, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single (h + f)]
  · rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
      Matrix.single_mul_single_same, mul_one]
    simp only [Matrix.smul_mul, TC.Sectors.coreOp_smul_right, Matrix.mul_assoc]
  · intro h' _ hh'
    rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ hh', TC.Sectors.coreOp_zero_mid, smul_zero]
  · intro hmem
    exact (hmem (Finset.mem_univ (h + f))).elim

private theorem LCFamily2Aux.flipWire_mul_rotGen_of_ne (x y x' : TC.Path) (hxy : x ≠ x')
    (f : Fin 2) (R G R' : Fin 2 → CMatrix (TC.Dat k)) (K : CMatrix (TC.Dat k))
    (a b : TC.Dat k) :
    flipWire S x y f R G a b * rotGen S x' R' K = 0 := by
  rw [flipWire, rotGen, Finset.sum_mul]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun h' _ => ?_
  rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hxy,
    TC.Sectors.coreOp_zero_left, smul_zero]

private theorem LCFamily2Aux.flipWire_mul_rotGen_eq (x y : TC.Path) (f : Fin 2)
    (R G : Fin 2 → CMatrix (TC.Dat k)) (hG : ∀ h, G h * (G h)ᴴ = 1) (K : CMatrix (TC.Dat k))
    (a b : TC.Dat k) :
    flipWire S x y f R G a b * rotGen S x (fun h => (G h)ᴴ) K =
      ∑ h : Fin 2, S.coreOp (Matrix.single y x 1) (Matrix.single (h + f) h 1)
        (R (h + f) * Matrix.single a b 1 * ((Complex.I * (flowSign h : ℂ)) • (K * G h))) := by
  rw [flipWire, rotGen, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single h]
  · rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
      Matrix.single_mul_single_same, mul_one, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_smul, TC.Sectors.coreOp_smul_right]
    have hmul : R (h + f) * Matrix.single a b 1 * G h * ((G h)ᴴ * K * G h) =
        R (h + f) * Matrix.single a b 1 * (K * G h) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (G h) (G h)ᴴ, hG h, Matrix.one_mul]
    rw [hmul]
  · intro h' _ hh'
    rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hh'), TC.Sectors.coreOp_zero_mid, smul_zero]
  · intro hmem
    exact (hmem (Finset.mem_univ h)).elim

private theorem LCFamily2Aux.rotGen_mul_pathProj_of_ne (x y : TC.Path) (hxy : x ≠ y)
    (R : Fin 2 → CMatrix (TC.Dat k)) (K : CMatrix (TC.Dat k)) :
    rotGen S x R K * S.pathProj y = 0 := by
  rw [rotGen, TC.Sectors.pathProj, Finset.sum_mul]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hxy,
    TC.Sectors.coreOp_zero_left, smul_zero]

private theorem LCFamily2Aux.pathProj_mul_rotGen_of_ne (x y : TC.Path) (hxy : x ≠ y)
    (R : Fin 2 → CMatrix (TC.Dat k)) (K : CMatrix (TC.Dat k)) :
    S.pathProj x * rotGen S y R K = 0 := by
  rw [TC.Sectors.pathProj, rotGen, Finset.mul_sum]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hxy,
    TC.Sectors.coreOp_zero_left, smul_zero]

private theorem LCFamily2Aux.rotGen_mul_unusedProj (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) (K : CMatrix (TC.Dat k)) :
    rotGen S x R K * S.unusedProj = 0 := by
  rw [rotGen, TC.Sectors.unusedProj, Finset.sum_mul]
  refine Finset.sum_eq_zero fun h _ => ?_
  simp [TC.Sectors.coreOp]

private theorem LCFamily2Aux.unusedProj_mul_rotGen (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) (K : CMatrix (TC.Dat k)) :
    S.unusedProj * rotGen S x R K = 0 := by
  rw [TC.Sectors.unusedProj, rotGen, Finset.mul_sum]
  refine Finset.sum_eq_zero fun h _ => ?_
  simp [TC.Sectors.coreOp]

private theorem LCFamily2Aux.kron_one_mul_boxA2_apply (p τ : ℝ) (H Y : PIdx k)
    (θ : Theta2 k) (M : CMatrix (Fin D)) (x : Fin D × Lab2 k) (y : Fin D) :
    ((M ⊗ₖ (1 : CMatrix (Lab2 k))) * boxA2 S p τ H Y θ) x y =
      ∑ b, biasOp τ H Y x.2 b * (M * branchA2 S p θ b) x.1 y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  calc ∑ x' : Fin D, ∑ l' : Lab2 k,
        (M ⊗ₖ (1 : CMatrix (Lab2 k))) x (x', l') * boxA2 S p τ H Y θ (x', l') y
      = ∑ x' : Fin D, ∑ b : Lab2 k, M x.1 x' * (biasOp τ H Y x.2 b * branchA2 S p θ b x' y) := by
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.sum_eq_single x.2]
          · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, boxA2, boxA2Env,
              TC.EnvBox.iso_apply, TC.EnvBox.kraus_apply, TC.EnvBox.ofFactor, Matrix.sum_apply,
              Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          · intro l' _ hl'
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hl')]
          · intro h
            exact (h (Finset.mem_univ x.2)).elim
    _ = ∑ b : Lab2 k, biasOp τ H Y x.2 b * (M * branchA2 S p θ b) x.1 y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x' _ => by ring

private theorem LCFamily2Aux.kron_markProj_mul_boxA2_apply (p τ : ℝ) (H Y : PIdx k)
    (θ : Theta2 k) (M : CMatrix (Fin D)) (x : Fin D × Lab2 k) (y : Fin D) :
    ((M ⊗ₖ markProj k) * boxA2 S p τ H Y θ) x y =
      ∑ b, (if b.isMark then biasOp τ H Y x.2 b else 0) * (M * branchA2 S p θ b) x.1 y := by
  have h1 : ∀ (x' : Fin D) (l' : Lab2 k),
      (M ⊗ₖ markProj k) x (x', l') = M x.1 x' * markProj k x.2 l' := fun _ _ => rfl
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [h1, boxA2, boxA2Env, TC.EnvBox.iso_apply, TC.EnvBox.kraus_apply, TC.EnvBox.ofFactor,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  calc ∑ x' : Fin D, ∑ l' : Lab2 k, ∑ b : Lab2 k,
        M x.1 x' * markProj k x.2 l' * (biasOp τ H Y l' b * branchA2 S p θ b x' y)
      = ∑ b : Lab2 k, ∑ x' : Fin D,
          (∑ l' : Lab2 k, markProj k x.2 l' * biasOp τ H Y l' b) *
            (M x.1 x' * branchA2 S p θ b x' y) := by
          trans ∑ l', ∑ x', ∑ b, M x.1 x' * markProj k x.2 l' *
              (biasOp τ H Y l' b * branchA2 S p θ b x' y)
          · exact Finset.sum_comm
          trans ∑ l', ∑ b, ∑ x', M x.1 x' * markProj k x.2 l' *
              (biasOp τ H Y l' b * branchA2 S p θ b x' y)
          · exact Finset.sum_congr rfl fun l' _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l' _ => by ring
    _ = ∑ b : Lab2 k, (if b.isMark then biasOp τ H Y x.2 b else 0) *
          (M * branchA2 S p θ b) x.1 y := by
          refine Finset.sum_congr rfl fun b _ => ?_
          have hmb : ∑ l' : Lab2 k, markProj k x.2 l' * biasOp τ H Y l' b =
              if b.isMark then biasOp τ H Y x.2 b else 0 := by
            simpa [Matrix.mul_apply] using LCFamily2Aux.markProj_mul_biasOp_apply τ H Y x.2 b
          rw [hmb, ← Finset.mul_sum, Matrix.mul_apply]

private theorem LCFamily2Aux.kron_one_mul_boxB2_apply (θ : Theta2 k)
    (M : CMatrix (Fin D)) (x : Fin D × Lab2 k) (y : Fin D) :
    ((M ⊗ₖ (1 : CMatrix (Lab2 k))) * boxB2 S θ) x y = (M * branchB2 S θ x.2) x.1 y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← TC.krausOf_apply (boxB2 S θ), krausOf_boxB2, Matrix.mul_apply]

private theorem LCFamily2Aux.boxB2_mul_apply (θ : Theta2 k)
    (M : CMatrix (Fin D)) (x : Fin D × Lab2 k) (y : Fin D) :
    (boxB2 S θ * M) x y = (branchB2 S θ x.2 * M) x.1 y := by
  simp only [Matrix.mul_apply, ← TC.krausOf_apply (boxB2 S θ), krausOf_boxB2]

private theorem LCFamily2Aux.hasDerivAt_boxA2_of_branches (p τ : ℝ) (H Y : PIdx k)
    (f : ℝ → Theta2 k) (z : ℝ) (D' : Lab2 k → CMatrix (Fin D)) (x : Fin D × Lab2 k) (y : Fin D)
    (hd : ∀ b, HasDerivAt (fun t => branchA2 S p (f t) b x.1 y) (D' b x.1 y) z) :
    HasDerivAt (fun t => boxA2 S p τ H Y (f t) x y)
      (∑ b, biasOp τ H Y x.2 b * D' b x.1 y) z := by
  have heq : (fun t => boxA2 S p τ H Y (f t) x y) =
      fun t => ∑ b, biasOp τ H Y x.2 b * branchA2 S p (f t) b x.1 y := by
    funext t
    change (boxA2Env S p τ H Y (f t)).iso (x.1, x.2) y = _
    rw [TC.EnvBox.iso_apply, TC.EnvBox.kraus_apply]
    simp only [boxA2Env, TC.EnvBox.ofFactor, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact HasDerivAt.fun_sum fun b _ => (hd b).const_mul _

variable (p τ : ℝ) (H Y L : PIdx k)

/-- `A` does not depend on `V`. -/
theorem boxA2_vFlow2 (z : ℝ) (θ : Theta2 k) :
    boxA2 S p τ H Y (vFlow2 L z θ) = boxA2 S p τ H Y θ :=
  rfl

/-- `B` does not depend on `U`. -/
theorem boxB2_uFlow2 (z : ℝ) (θ : Theta2 k) : boxB2 S (uFlow2 L z θ) = boxB2 S θ :=
  rfl

/-- `B` does not depend on `W`. -/
theorem boxB2_wFlow2 (z : ℝ) (θ : Theta2 k) : boxB2 S (wFlow2 L z θ) = boxB2 S θ :=
  rfl

/-- **`U`-variation at `A`**: `∂ V_A = (Γ_U ⊗ 1) V_A` with `Γ_U = rotGen S 0 U L` on the
path-0 outputs (the returns of `A`). -/
theorem hasDerivAt_boxA2_uFlow2 (θ : Theta2 k) (z : ℝ) (x : Fin D × Lab2 k) (y : Fin D) :
    HasDerivAt (fun t : ℝ => boxA2 S p τ H Y (uFlow2 L t θ) x y)
      ((((rotGen S .zero (gate2 (uFlow2 L z θ).U) (pauli L)) ⊗ₖ (1 : CMatrix (Lab2 k))) *
        boxA2 S p τ H Y (uFlow2 L z θ)) x y) z := by
  let Γ := rotGen S .zero (gate2 (uFlow2 L z θ).U) (pauli L)
  rw [LCFamily2Aux.kron_one_mul_boxA2_apply]
  refine LCFamily2Aux.hasDerivAt_boxA2_of_branches S p τ H Y (fun t => uFlow2 L t θ) z
    (fun b => Γ * branchA2 S p (uFlow2 L z θ) b) x y fun b => ?_
  cases b with
  | ord f u v =>
    dsimp only
    have hmul : Γ * branchA2 S p (uFlow2 L z θ) (.ord f u v) =
        amp2 k • (∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
          (((Complex.I * (flowSign (h + f) : ℂ)) •
            ((gate2 (uFlow2 L z θ).U (h + f) * pauli L * (gate2 (uFlow2 L z θ).U (h + f))ᴴ) *
              gate2 (uFlow2 L z θ).U (h + f))) * Matrix.single u v 1 * 1)) := by
      simp only [branchA2, Matrix.mul_smul, Matrix.mul_add, Γ,
        LCFamily2Aux.rotGen_mul_flipWire_of_ne S .zero .zero .one (by decide), smul_zero, zero_add,
        LCFamily2Aux.rotGen_mul_flipWire_eq, Pi.one_apply]
    rw [hmul]
    simp only [branchA2, uFlow2_apply, Theta2.G, Theta2.U, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul]
    apply HasDerivAt.const_mul
    apply HasDerivAt.const_add
    exact LCFamily2Aux.hasDerivAt_flipWire_left S .one .zero f
      (fun t h => gate2 (pauliRightFlow L t θ.U) h) _ 1 u v z
      (fun h a b => LCFamily2Aux.hasDerivAt_pauliRightFlow_gate2 L θ.U h z a b) x.1 y
  | mark f u v =>
    dsimp only
    have hmul : Γ * branchA2 S p (uFlow2 L z θ) (.mark f u v) = 0 := by
      simp [branchA2, Γ, LCFamily2Aux.rotGen_mul_flipWire_of_ne S .zero .zero .bot (by decide)]
    rw [hmul, Matrix.zero_apply]
    exact hasDerivAt_const z (branchA2 S p θ (.mark f u v) x.1 y)
  | bot =>
    dsimp only
    have hmul : Γ * branchA2 S p (uFlow2 L z θ) .bot = 0 :=
      LCFamily2Aux.rotGen_mul_pathProj_of_ne S .zero .bot (by decide) _ _
    rw [hmul, Matrix.zero_apply]
    exact hasDerivAt_const z (branchA2 S p θ .bot x.1 y)
  | unused =>
    dsimp only
    have hmul : Γ * branchA2 S p (uFlow2 L z θ) .unused = 0 :=
      LCFamily2Aux.rotGen_mul_unusedProj S .zero _ _
    rw [hmul, Matrix.zero_apply]
    exact hasDerivAt_const z (branchA2 S p θ .unused x.1 y)

/-- **`V`-variation at `B`**: `∂ V_B = (Γ_V ⊗ 1) V_B` with `Γ_V = rotGen S 0 V L` on the
path-0 outputs (the returns of `B`). -/
theorem hasDerivAt_boxB2_vFlow2 (θ : Theta2 k) (z : ℝ) (x : Fin D × Lab2 k) (y : Fin D) :
    HasDerivAt (fun t : ℝ => boxB2 S (vFlow2 L t θ) x y)
      ((((rotGen S .zero (gate2 (vFlow2 L z θ).V) (pauli L)) ⊗ₖ (1 : CMatrix (Lab2 k))) *
        boxB2 S (vFlow2 L z θ)) x y) z := by
  let Γ := rotGen S .zero (gate2 (vFlow2 L z θ).V) (pauli L)
  rw [LCFamily2Aux.kron_one_mul_boxB2_apply]
  have heq : (fun t : ℝ => boxB2 S (vFlow2 L t θ) x y) =
      fun t => branchB2 S (vFlow2 L t θ) x.2 x.1 y := by
    funext t; rw [← TC.krausOf_apply (boxB2 S (vFlow2 L t θ)), krausOf_boxB2]
  rw [heq]
  cases x.2 with
  | ord f u v =>
    have hmul : Γ * branchB2 S (vFlow2 L z θ) (.ord f u v) =
        amp2 k • (∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
          (((Complex.I * (flowSign (h + f) : ℂ)) •
            ((gate2 (vFlow2 L z θ).V (h + f) * pauli L * (gate2 (vFlow2 L z θ).V (h + f))ᴴ) *
              gate2 (vFlow2 L z θ).V (h + f))) * Matrix.single u v 1 * gate2 θ.G h)) := by
      simp only [branchB2, Matrix.mul_smul, Matrix.mul_add, Γ,
        LCFamily2Aux.rotGen_mul_flipWire_of_ne S .zero .zero .one (by decide), zero_add,
        LCFamily2Aux.rotGen_mul_flipWire_eq]
      rfl
    rw [hmul]
    simp only [branchB2, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    refine (HasDerivAt.const_add _ ?_).const_mul (amp2 k)
    exact LCFamily2Aux.hasDerivAt_flipWire_left S .one .zero f
      (fun t h => gate2 (pauliRightFlow L t θ.V) h) _ (gate2 θ.G) u v z
      (fun h a b => LCFamily2Aux.hasDerivAt_pauliRightFlow_gate2 L θ.V h z a b) x.1 y
  | mark f u v =>
    simp [branchB2]
    exact hasDerivAt_const z 0
  | bot =>
    have hmul : Γ * branchB2 S (vFlow2 L z θ) .bot = 0 :=
      LCFamily2Aux.rotGen_mul_pathProj_of_ne S .zero .bot (by decide) _ _
    rw [hmul]
    exact hasDerivAt_const z _
  | unused =>
    have hmul : Γ * branchB2 S (vFlow2 L z θ) .unused = 0 :=
      LCFamily2Aux.rotGen_mul_unusedProj S .zero _ _
    rw [hmul]
    exact hasDerivAt_const z _

/-- **`W`-variation at `A`**: `∂ V_A = (Γ_W ⊗ Π^mark) V_A` with `Γ_W = rotGen S ⊥ W L` (the
marks; the `bot` branch is not varied). -/
theorem hasDerivAt_boxA2_wFlow2 (θ : Theta2 k) (z : ℝ) (x : Fin D × Lab2 k) (y : Fin D) :
    HasDerivAt (fun t : ℝ => boxA2 S p τ H Y (wFlow2 L t θ) x y)
      ((((rotGen S .bot (gate2 (wFlow2 L z θ).W) (pauli L)) ⊗ₖ markProj k) *
        boxA2 S p τ H Y (wFlow2 L z θ)) x y) z := by
  let Γ := rotGen S .bot (gate2 (wFlow2 L z θ).W) (pauli L)
  rw [LCFamily2Aux.kron_markProj_mul_boxA2_apply]
  have heq : (fun t => boxA2 S p τ H Y (wFlow2 L t θ) x y) =
      fun t => ∑ b, biasOp τ H Y x.2 b * branchA2 S p (wFlow2 L t θ) b x.1 y := by
    funext t
    change (boxA2Env S p τ H Y (wFlow2 L t θ)).iso (x.1, x.2) y = _
    rw [TC.EnvBox.iso_apply, TC.EnvBox.kraus_apply]
    simp only [boxA2Env, TC.EnvBox.ofFactor, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  refine HasDerivAt.fun_sum fun b _ => ?_
  cases b with
  | ord f u v =>
    simp only [Lab2.isMark, Bool.false_eq_true, ↓reduceIte, zero_mul]
    exact hasDerivAt_const z (biasOp τ H Y x.2 (.ord f u v) * branchA2 S p θ (.ord f u v) x.1 y)
  | mark f u v =>
    simp only [Lab2.isMark, ↓reduceIte]
    refine HasDerivAt.const_mul _ ?_
    have hmul : Γ * branchA2 S p (wFlow2 L z θ) (.mark f u v) =
        amp2 k • ((Real.sqrt p : ℂ) •
          ∑ h : Fin 2, S.coreOp (Matrix.single .bot .zero 1) (Matrix.single (h + f) h 1)
            (((Complex.I * (flowSign (h + f) : ℂ)) •
              ((gate2 (wFlow2 L z θ).W (h + f) * pauli L * (gate2 (wFlow2 L z θ).W (h + f))ᴴ) *
                gate2 (wFlow2 L z θ).W (h + f))) * Matrix.single v u 1 * 1)) := by
      simp only [branchA2, Matrix.mul_smul, Γ, LCFamily2Aux.rotGen_mul_flipWire_eq, Pi.one_apply]
    rw [hmul]
    simp only [branchA2, Matrix.smul_apply, smul_eq_mul]
    refine (HasDerivAt.const_mul (Real.sqrt p : ℂ) ?_).const_mul (amp2 k)
    exact LCFamily2Aux.hasDerivAt_flipWire_left S .zero .bot f
      (fun t h => gate2 (pauliRightFlow L t θ.W) h) _ 1 v u z
      (fun h a b => LCFamily2Aux.hasDerivAt_pauliRightFlow_gate2 L θ.W h z a b) x.1 y
  | bot =>
    simp only [Lab2.isMark, Bool.false_eq_true, ↓reduceIte, zero_mul]
    exact hasDerivAt_const z (biasOp τ H Y x.2 .bot * branchA2 S p θ .bot x.1 y)
  | unused =>
    simp only [Lab2.isMark, Bool.false_eq_true, ↓reduceIte, zero_mul]
    exact hasDerivAt_const z (biasOp τ H Y x.2 .unused * branchA2 S p θ .unused x.1 y)

/-- **`G`-variation at `A`**: `∂ V_A = -(Γ_G ⊗ 1) V_A` with `Γ_G = rotGen S 1 G† Lᵀ` on the
path-1 outputs (the outward calls of `A`, where `G_{h̃}†` acts). -/
theorem hasDerivAt_boxA2_gFlow2 (θ : Theta2 k) (z : ℝ) (x : Fin D × Lab2 k) (y : Fin D) :
    HasDerivAt (fun t : ℝ => boxA2 S p τ H Y (gFlow2 L t θ) x y)
      ((-((rotGen S .one (fun h => (gate2 (gFlow2 L z θ).G h)ᴴ) (pauli L)ᵀ) ⊗ₖ
        (1 : CMatrix (Lab2 k))) * boxA2 S p τ H Y (gFlow2 L z θ)) x y) z := by
  let Γ := rotGen S .one (fun h => (gate2 (gFlow2 L z θ).G h)ᴴ) (pauli L)ᵀ
  have hneg : ((-Γ) ⊗ₖ (1 : CMatrix (Lab2 k))) = -(Γ ⊗ₖ (1 : CMatrix (Lab2 k))) := by
    ext ⟨a, l⟩ ⟨a', l'⟩
    simp [Matrix.kroneckerMap_apply]
  rw [show (-(Γ ⊗ₖ (1 : CMatrix (Lab2 k))) * boxA2 S p τ H Y (gFlow2 L z θ)) x y =
      (((-Γ) ⊗ₖ (1 : CMatrix (Lab2 k))) * boxA2 S p τ H Y (gFlow2 L z θ)) x y by
      rw [hneg],
    LCFamily2Aux.kron_one_mul_boxA2_apply]
  refine LCFamily2Aux.hasDerivAt_boxA2_of_branches S p τ H Y (fun t => gFlow2 L t θ) z
    (fun b => (-Γ) * branchA2 S p (gFlow2 L z θ) b) x y fun b => ?_
  cases b with
  | ord f u v =>
    dsimp only
    have hmul : (-Γ) * branchA2 S p (gFlow2 L z θ) (.ord f u v) =
        amp2 k • ((Real.sqrt (1 - p) : ℂ) •
          ∑ h : Fin 2, S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
            ((-((Complex.I * (flowSign (h + f) : ℂ)) •
              (((gate2 (gFlow2 L z θ).G (h + f))ᴴ * (pauli L)ᵀ * gate2 (gFlow2 L z θ).G (h + f)) *
                (gate2 (gFlow2 L z θ).G (h + f))ᴴ))) * Matrix.single v u 1 * 1)) := by
      have hneg_core : ∀ (P : Matrix TC.Path TC.Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
          (A : CMatrix (TC.Dat k)), S.coreOp P Q (-A) = -S.coreOp P Q A := fun P Q A => by
        simpa using S.coreOp_smul_right (-1 : ℂ) P Q A
      simp only [Matrix.neg_mul, branchA2, Matrix.mul_smul, Matrix.mul_add, Γ,
        LCFamily2Aux.rotGen_mul_flipWire_of_ne S .one .one .zero (by decide),
        LCFamily2Aux.rotGen_mul_flipWire_eq, Matrix.conjTranspose_conjTranspose, Pi.one_apply,
        hneg_core, Finset.sum_neg_distrib, smul_neg, neg_zero, add_zero]
    rw [hmul]
    simp only [branchA2, gFlow2_apply, Theta2.G, Theta2.U, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul]
    apply HasDerivAt.const_mul
    apply HasDerivAt.add_const
    apply HasDerivAt.const_mul
    exact LCFamily2Aux.hasDerivAt_flipWire_left S .zero .one f
      (fun t h => (gate2 (pauliLeftFlow L t θ.G) h)ᴴ) _ 1 v u z
      (fun h a b => LCFamily2Aux.hasDerivAt_pauliLeftFlow_gate2_adj L θ.G h z a b) x.1 y
  | mark f u v =>
    dsimp only
    have hmul : (-Γ) * branchA2 S p (gFlow2 L z θ) (.mark f u v) = 0 := by
      rw [Matrix.neg_mul]
      simp [branchA2, Γ, LCFamily2Aux.rotGen_mul_flipWire_of_ne S .one .zero .bot (by decide)]
    rw [hmul, Matrix.zero_apply]
    exact hasDerivAt_const z (branchA2 S p θ (.mark f u v) x.1 y)
  | bot =>
    dsimp only
    have hmul : (-Γ) * branchA2 S p (gFlow2 L z θ) .bot = 0 := by
      rw [Matrix.neg_mul,
        show branchA2 S p (gFlow2 L z θ) .bot = S.pathProj .bot from rfl,
        LCFamily2Aux.rotGen_mul_pathProj_of_ne S .one .bot (by decide), neg_zero]
    rw [hmul, Matrix.zero_apply]
    exact hasDerivAt_const z (branchA2 S p θ .bot x.1 y)
  | unused =>
    dsimp only
    have hmul : (-Γ) * branchA2 S p (gFlow2 L z θ) .unused = 0 := by
      rw [Matrix.neg_mul,
        show branchA2 S p (gFlow2 L z θ) .unused = S.unusedProj from rfl,
        LCFamily2Aux.rotGen_mul_unusedProj S .one, neg_zero]
    rw [hmul, Matrix.zero_apply]
    exact hasDerivAt_const z (branchA2 S p θ .unused x.1 y)

/-- **`G`-variation at `B`**: `∂ V_B = V_B Γ_G` with `Γ_G = rotGen S 1 G† Lᵀ` on the path-1
inputs (the returns of `B`, where `G_h` acts on the input). -/
theorem hasDerivAt_boxB2_gFlow2 (θ : Theta2 k) (z : ℝ) (x : Fin D × Lab2 k) (y : Fin D) :
    HasDerivAt (fun t : ℝ => boxB2 S (gFlow2 L t θ) x y)
      ((boxB2 S (gFlow2 L z θ) *
        rotGen S .one (fun h => (gate2 (gFlow2 L z θ).G h)ᴴ) (pauli L)ᵀ) x y) z := by
  let Γ := rotGen S .one (fun h => (gate2 (gFlow2 L z θ).G h)ᴴ) (pauli L)ᵀ
  rw [LCFamily2Aux.boxB2_mul_apply]
  have heq : (fun t : ℝ => boxB2 S (gFlow2 L t θ) x y) =
      fun t => branchB2 S (gFlow2 L t θ) x.2 x.1 y := by
    funext t; rw [← TC.krausOf_apply (boxB2 S (gFlow2 L t θ)), krausOf_boxB2]
  rw [heq]
  cases x.2 with
  | ord f u v =>
    have hmul : branchB2 S (gFlow2 L z θ) (.ord f u v) * Γ =
        amp2 k • (∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
          (gate2 θ.V (h + f) * Matrix.single u v 1 *
            ((Complex.I * (flowSign h : ℂ)) • ((pauli L)ᵀ * gate2 (gFlow2 L z θ).G h)))) := by
      simp only [branchB2, Matrix.smul_mul, Matrix.add_mul, Γ,
        LCFamily2Aux.flipWire_mul_rotGen_of_ne S .zero .one .one (by decide), zero_add]
      congr 1
      exact LCFamily2Aux.flipWire_mul_rotGen_eq S .one .zero f (gate2 θ.V)
        (gate2 (gFlow2 L z θ).G) (gate2_mul_conjTranspose _) (pauli L)ᵀ u v
    rw [hmul]
    simp only [branchB2, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    refine (HasDerivAt.const_add _ ?_).const_mul (amp2 k)
    exact LCFamily2Aux.hasDerivAt_flipWire_right S .one .zero f (gate2 θ.V)
      (fun t h => gate2 (pauliLeftFlow L t θ.G) h) _ u v z
      (fun h a b => LCFamily2Aux.hasDerivAt_pauliLeftFlow_gate2 L θ.G h z a b) x.1 y
  | mark f u v =>
    simp [branchB2]
    exact hasDerivAt_const z 0
  | bot =>
    have hmul : branchB2 S (gFlow2 L z θ) .bot * Γ = 0 :=
      LCFamily2Aux.pathProj_mul_rotGen_of_ne S .bot .one (by decide) _ _
    rw [hmul]
    exact hasDerivAt_const z _
  | unused =>
    have hmul : branchB2 S (gFlow2 L z θ) .unused * Γ = 0 :=
      LCFamily2Aux.unusedProj_mul_rotGen S .one _ _
    rw [hmul]
    exact hasDerivAt_const z _

end Boxes

end

end Indefinite.LC
