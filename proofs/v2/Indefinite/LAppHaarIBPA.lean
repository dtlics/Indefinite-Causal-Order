import Indefinite.LCHaar
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Matrix.Basis

/-!
# Haar integration by parts, part A: Haar charts and the infinitesimal translations

First part of the Tier C module `LAppHaarIBP`.  Consumers import `Indefinite.LAppHaarIBP`, which
imports this file and states the integration by parts `(eq:haaribp)` ([L3]) and its row
averages.

**Paper.** Appendix C (`app:locations`, `sections/locations.tex`), subsection "From a matrix
entry to a pair of calls" (`app:extract`), proof of eq. `(eq:haaribp)`: "the infinitesimal left
translations for `E_{ak} - E_{ka}` and `i(E_{ak} + E_{ka})` each integrate to zero by Haar
invariance.  Their complex linear combination acts by `E_{ak}` on entries and `-E_{ka}` on
conjugates."  The hidden unitaries `M̂` (size `n + r`) are those of Def B.1 (`sec:both`).

**Plan.** lower-bound appendix outline §5.1 `LAppHaarIBP` (`derivAlong`, `avoidsRow`,
`rowOnlyLeading`) and claim [L3] (proof sketch §2.B: `g` is an `MvPolynomial (Idx ⊕ Idx) ℂ`
evaluated at `(M̂, conj M̂)`, `∂ = MvPolynomial.pderiv`, and the chain rule along the curve gives
the derivation); Tier C outline Part 5.6 (row `LAppHaarIBP`), Part 6 X12 (Haar calculus
on `U(n)`).

## Haar charts

The consumer (`LAppExtract`) integrates over a larger parameter space (the hidden unitaries
`X̂, Ŷ, Ẑ`, terminal rotations, ...), and its polynomials have variables for several matrices.
So the plan's integral `∫ U` over `U(ι)` is generalized to a **Haar chart**
`C : HaarChart Θ μ ι σ`:
* a parameter space `Θ` (compact and Borel in the theorems) with a finite measure `μ`;
* a unitary coordinate `C.coord : Θ → U(ι)` (as a matrix: `C.mat θ`) and a left action `C.act g`
  of `U(ι)` on `Θ` with `coord (act g θ) = g * coord θ`, preserving `μ`, jointly continuous;
* polynomial variables `σ`, containing the entries `C.ent x y` and the conjugate entries
  `C.cnj x y` of `M̂` (an embedding `C.var : EntryIdx ι ↪ σ`), with continuous values
  `C.val θ : σ → ℂ`; the action moves no other variable (`val_act`).  The other variables may
  stand for the entries of the other matrices, or for any continuous function of `θ` that the
  action does not change (a coefficient of the integrand).
`C.eval F θ` evaluates `F : MvPolynomial σ ℂ` at `C.val θ`.  `HaarChart.self ι` is the plan's
literal setting: `Θ = U(ι)` with its Haar measure and the variables
`EntryIdx ι = (ι × ι) ⊕ (ι × ι)` (the plan's `Idx ⊕ Idx`).  On the consumer's space a chart is
built field by field: `act` translates the `X̂` component only, `mp_act` comes from
`LC.haar_mp_mul_left` and `LC.mp_prod_left` / `LC.mp_prod_right` (or `MeasurePreserving.prod`),
and `val` lists the entries (and conjugates) of all matrices.

## Main definitions

* `C.derivAlong G F` : the complexified infinitesimal left translation
  `∑_{x,y} (G M̂)_{xy} ∂_{ent x y} F - conj((Gᴴ M̂)_{xy}) ∂_{cnj x y} F`.  It is complex linear in
  `G` (`derivAlong_add_left`, `derivAlong_smul_left`), satisfies the Leibniz rule
  (`derivAlong_mul`), is the derivative of `F` along `t ↦ e^{tG} · θ` for anti-Hermitian `G`
  (`hasDerivAt_eval_act`), and for `G = E_{ak}` (`Matrix.single a k 1`) acts by `E_{ak}` on
  entries and by `-E_{ka}` on conjugates (`derivAlong_single`), as in the paper.
* `C.AvoidsRow k g` : no conjugate entry of row `k` occurs in `g` (`∀ y, ∂_{cnj k y} g = 0`):
  "the row `k` is still unused".  Entries of row `k` themselves may occur.
* `C.RowOnlyLeading a g` (for `M̂` indexed by `ι ⊕ κ`, visible `ι`, hidden `κ`): the visible
  row `a` occurs unconjugated only in visible columns (`∀ c, ∂_{ent (inl a) (inr c)} g = 0`);
  conjugates of row `a` are unrestricted.
Both predicates are stated with `MvPolynomial.pderiv` (over `ℂ` this is non-occurrence in
`vars`: `avoidsRow_of_vars`, `rowOnlyLeading_of_vars`).  They are closed under constants,
variables, `+`, `*` and partial derivatives, which is what iterating `(eq:haaribp)` needs: the
new integrand `conj(M̂_{kj}) M̂_{kl} ∂_{al} g` avoids every row `k' ≠ k` that `g` avoids
(`cnj_inj`).

## Conventions

* The plan's predicate names `avoidsRow`, `rowOnlyLeading` become `AvoidsRow`, `RowOnlyLeading`
  (`Prop`-valued definitions are UpperCamelCase).
* For `M̂` indexed by `ι ⊕ κ`, `C.mat θ (Sum.inl a) (Sum.inl j) = TC.block (C.coord θ) a j` and
  `C.mat θ (Sum.inr k) (Sum.inl j) = TC.hiddenRows (C.coord θ) k j` hold by `rfl`
  (`TCHaarBlocks`).

## Proof routes

* `LAppHaarIBPAux.pderiv_comm` : the commutator of the two derivations is a derivation that
  vanishes on the variables (`MvPolynomial.derivation_ext`), or `MvPolynomial.induction_on`.
* `LAppHaarIBPAux.hasDerivAt_eval` : `MvPolynomial.induction_on` (constants, sums, `p * X s`),
  `HasDerivAt.mul`, `MvPolynomial.pderiv_mul`, `MvPolynomial.pderiv_X`.
* `LAppHaarIBPAux.exists_unitary_curve` : `γ t = exp (t • G)` (`NormedSpace.exp`, with the local
  normed algebra instances `Matrix.linftyOpNormedRing`, `Matrix.linftyOpNormedAlgebra` as in
  `Mathlib.Analysis.Normed.Algebra.MatrixExponential`); unitary by `Matrix.exp_conjTranspose`,
  `hG`, `Matrix.exp_neg`, `Matrix.isUnit_exp`; derivative `hasDerivAt_exp_smul_const'` composed
  with the continuous linear entry maps.
* `derivAlong_*` : unfold, `Matrix.add_mul`, `Matrix.smul_mul`, `Matrix.conjTranspose_add`,
  `Matrix.conjTranspose_smul`, `Matrix.single_mul_apply_same`, `Matrix.single_mul_apply_of_ne`,
  `Matrix.conjTranspose_single`, `Finset.sum_add_distrib`, `Finset.mul_sum`.
* `continuous_derivAlong` : `continuous_mat`, `continuous_eval`, `Continuous.matrix_mul`,
  `Continuous.matrix_elem`, `continuous_finset_sum`.
* `hasDerivAt_eval_act` : `hasDerivAt_eval` with `S` the image of `C.var`; along the curve the
  value of `C.var e` is an entry of `γ u * coord θ` (`mat_act`) or its conjugate
  (`HasDerivAt.star`), the other variables are constant (`val_act`); `hG` turns the conjugate
  term into `- conj((Gᴴ M̂)_{xy})`.

Private helpers go in the namespace `Indefinite.LApp.LAppHaarIBPAux`.
-/

open MeasureTheory
open scoped Matrix

namespace Indefinite.LApp

noncomputable section

/-! ### Entry variables -/

/-- The variables of a polynomial in the entries of a square matrix indexed by `ι` and in their
complex conjugates: `Sum.inl (x, y)` stands for `M_{xy}` and `Sum.inr (x, y)` for `conj M_{xy}`
(the plan's `Idx ⊕ Idx` with `Idx = ι × ι`). -/
abbrev EntryIdx (ι : Type*) : Type _ :=
  (ι × ι) ⊕ (ι × ι)

/-- The values of the entry variables at a matrix `M`: `M_{xy}` and `conj M_{xy}`. -/
def entryVal {ι : Type*} (M : Matrix ι ι ℂ) : EntryIdx ι → ℂ :=
  Sum.elim (fun e => M e.1 e.2) fun e => star (M e.1 e.2)

@[simp]
theorem entryVal_inl {ι : Type*} (M : Matrix ι ι ℂ) (x y : ι) :
    entryVal M (Sum.inl (x, y)) = M x y :=
  rfl

@[simp]
theorem entryVal_inr {ι : Type*} (M : Matrix ι ι ℂ) (x y : ι) :
    entryVal M (Sum.inr (x, y)) = star (M x y) :=
  rfl

/-! ### Auxiliary calculus -/

namespace LAppHaarIBPAux

/-- Partial derivatives of polynomials commute. -/
theorem pderiv_comm {σ : Type*} (i j : σ) (f : MvPolynomial σ ℂ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
  have hX : ∀ a b n : σ, MvPolynomial.pderiv a
      (MvPolynomial.pderiv b (MvPolynomial.X n : MvPolynomial σ ℂ)) = 0 := by
    intro a b n
    by_cases h : n = b
    · subst h
      rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_one]
    · rw [MvPolynomial.pderiv_X_of_ne h, map_zero]
  induction f using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [MvPolynomial.pderiv_mul, map_add, hX, hp, mul_zero, add_zero]
    ring

/-- The chain rule for a polynomial along a differentiable curve of values `v u : σ → ℂ` of
which only the coordinates in a finite set `S` move. -/
theorem hasDerivAt_eval {σ : Type*} (F : MvPolynomial σ ℂ) {v : ℝ → σ → ℂ} {v' : σ → ℂ}
    {t : ℝ} (S : Finset σ) (hS : ∀ s ∉ S, v' s = 0)
    (hv : ∀ s, HasDerivAt (fun u => v u s) (v' s) t) :
    HasDerivAt (fun u => MvPolynomial.eval (v u) F)
      (∑ s ∈ S, v' s * MvPolynomial.eval (v t) (MvPolynomial.pderiv s F)) t := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, mul_zero,
      Finset.sum_const_zero]
    exact hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact hp.fun_add hq
  | mul_X p n hp =>
    have hX : ∑ s ∈ S, v' s * (MvPolynomial.eval (v t) p *
        MvPolynomial.eval (v t) (MvPolynomial.pderiv s (MvPolynomial.X n))) =
        MvPolynomial.eval (v t) p * v' n := by
      rw [Finset.sum_eq_single n]
      · rw [MvPolynomial.pderiv_X_self, map_one, mul_one, mul_comm]
      · intro b _ hb
        rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hb), map_zero, mul_zero, mul_zero]
      · intro hn
        rw [hS n hn, zero_mul]
    have h := hp.fun_mul (hv n)
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_mul, map_add, mul_add,
      Finset.sum_add_distrib, hX]
    refine h.congr_deriv ?_
    rw [Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring

/-- The entries of `t ↦ e^{tG}` have derivative `(G e^{tG})_{xy}` (computed with the
`L^∞` operator norm on matrices; the statement does not depend on the norm). -/
private theorem hasDerivAt_exp_entry {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ)
    (t : ℝ) (x y : ι) :
    HasDerivAt (fun u : ℝ => (NormedSpace.exp (u • G) : Matrix ι ι ℂ) x y)
      ((G * NormedSpace.exp (t • G)) x y) t := by
  letI : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) G t
  let L : Matrix ι ι ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ x y)
  exact L.hasFDerivAt.comp_hasDerivAt t h

/-- The one-parameter group `t ↦ e^{tG}` of an anti-Hermitian `G`: a continuous curve of
unitaries through `1` whose entries have derivative `(G e^{tG})_{xy}`. -/
theorem exists_unitary_curve {ι : Type} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ}
    (hG : Gᴴ = -G) :
    ∃ γ : ℝ → LC.U ι, γ 0 = 1 ∧ Continuous γ ∧
      ∀ t x y, HasDerivAt (fun u => (γ u : Matrix ι ι ℂ) x y)
        ((G * (γ t : Matrix ι ι ℂ)) x y) t := by
  have hmem : ∀ t : ℝ, NormedSpace.exp (t • G) ∈ Matrix.unitaryGroup ι ℂ := by
    intro t
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
      Matrix.conjTranspose_smul, star_trivial, hG, smul_neg, Matrix.exp_neg]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))
  have hcont : Continuous fun t : ℝ => (NormedSpace.exp (t • G) : Matrix ι ι ℂ) :=
    continuous_matrix fun x y => continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_exp_entry G t x y).continuousAt
  refine ⟨fun t => ⟨NormedSpace.exp (t • G), hmem t⟩, ?_, hcont.subtype_mk hmem, ?_⟩
  · apply Subtype.ext
    rw [Matrix.UnitaryGroup.one_val]
    show NormedSpace.exp ((0 : ℝ) • G) = 1
    rw [zero_smul, NormedSpace.exp_zero]
  · intro t x y
    exact hasDerivAt_exp_entry G t x y

end LAppHaarIBPAux

/-! ### Haar charts -/

/-- A **Haar chart** of a unitary `M̂ ∈ U(ι)` on a parameter space `(Θ, μ)` with polynomial
variables `σ`: the unitary coordinate `coord`, a left action `act` of `U(ι)` on `Θ` that
multiplies `M̂` on the left and preserves `μ`, the variables `var` of the entries of `M̂`
(`Sum.inl`) and of their conjugates (`Sum.inr`), and the values `val` of all variables, which
the action changes only on the entry variables.  The Haar integration by parts holds for every
such chart (`haar_ibp_antiHermitian` in `LAppHaarIBP`); `HaarChart.self` is the chart of `U(ι)`
itself. -/
structure HaarChart (Θ : Type*) [TopologicalSpace Θ] [MeasurableSpace Θ] (μ : Measure Θ)
    (ι : Type) [Fintype ι] [DecidableEq ι] (σ : Type*) where
  /-- The unitary `M̂(θ)`. -/
  coord : Θ → LC.U ι
  /-- The left translation `θ ↦ g · θ`. -/
  act : LC.U ι → Θ → Θ
  /-- The variables of the entries `M̂_{xy}` (`Sum.inl (x, y)`) and of the conjugates
  `conj M̂_{xy}` (`Sum.inr (x, y)`). -/
  var : EntryIdx ι ↪ σ
  /-- The values of all variables at `θ`. -/
  val : Θ → σ → ℂ
  /-- The action multiplies `M̂` on the left. -/
  coord_act : ∀ g θ, coord (act g θ) = g * coord θ
  /-- The action preserves `μ` (Haar invariance). -/
  mp_act : ∀ g, MeasurePreserving (act g) μ μ
  continuous_act : Continuous fun p : LC.U ι × Θ => act p.1 p.2
  continuous_val : Continuous val
  /-- The entry variables take the values `M̂_{xy}` and `conj M̂_{xy}`. -/
  val_var : ∀ θ e, val θ (var e) = entryVal (coord θ : Matrix ι ι ℂ) e
  /-- The action does not change the other variables. -/
  val_act : ∀ g θ s, s ∉ Set.range var → val (act g θ) s = val θ s

namespace HaarChart

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] {μ : Measure Θ} {σ : Type*}

section Basic

variable {ι : Type} [Fintype ι] [DecidableEq ι] (C : HaarChart Θ μ ι σ)

/-- The unitary `M̂(θ)` as a matrix. -/
def mat (θ : Θ) : Matrix ι ι ℂ :=
  (C.coord θ : Matrix ι ι ℂ)

/-- The variable of the entry `M̂_{xy}`. -/
def ent (x y : ι) : σ :=
  C.var (Sum.inl (x, y))

/-- The variable of the conjugate entry `conj M̂_{xy}`. -/
def cnj (x y : ι) : σ :=
  C.var (Sum.inr (x, y))

/-- The value at `θ` of a polynomial in the variables `σ`. -/
def eval (F : MvPolynomial σ ℂ) (θ : Θ) : ℂ :=
  MvPolynomial.eval (C.val θ) F

@[simp]
theorem val_ent (θ : Θ) (x y : ι) : C.val θ (C.ent x y) = C.mat θ x y :=
  C.val_var θ (Sum.inl (x, y))

@[simp]
theorem val_cnj (θ : Θ) (x y : ι) : C.val θ (C.cnj x y) = star (C.mat θ x y) :=
  C.val_var θ (Sum.inr (x, y))

theorem mat_act (g : LC.U ι) (θ : Θ) :
    C.mat (C.act g θ) = (g : Matrix ι ι ℂ) * C.mat θ := by
  simp only [mat, C.coord_act, Matrix.UnitaryGroup.mul_val]

theorem ent_ne_cnj (x y x' y' : ι) : C.ent x y ≠ C.cnj x' y' := fun h =>
  Sum.inl_ne_inr (C.var.injective h)

theorem ent_inj {x y x' y' : ι} : C.ent x y = C.ent x' y' ↔ x = x' ∧ y = y' := by
  simp only [ent, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Prod.mk.injEq]

theorem cnj_inj {x y x' y' : ι} : C.cnj x y = C.cnj x' y' ↔ x = x' ∧ y = y' := by
  simp only [cnj, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq, Prod.mk.injEq]

@[simp]
theorem eval_C (c : ℂ) (θ : Θ) : C.eval (MvPolynomial.C c) θ = c :=
  MvPolynomial.eval_C (f := C.val θ) c

@[simp]
theorem eval_X (s : σ) (θ : Θ) : C.eval (MvPolynomial.X s) θ = C.val θ s :=
  MvPolynomial.eval_X (f := C.val θ) s

@[simp]
theorem eval_add (F₁ F₂ : MvPolynomial σ ℂ) (θ : Θ) :
    C.eval (F₁ + F₂) θ = C.eval F₁ θ + C.eval F₂ θ :=
  map_add (MvPolynomial.eval (C.val θ)) F₁ F₂

@[simp]
theorem eval_mul (F₁ F₂ : MvPolynomial σ ℂ) (θ : Θ) :
    C.eval (F₁ * F₂) θ = C.eval F₁ θ * C.eval F₂ θ :=
  map_mul (MvPolynomial.eval (C.val θ)) F₁ F₂

theorem continuous_mat : Continuous C.mat := by
  refine continuous_matrix fun x y => ?_
  have h := (continuous_apply (C.ent x y)).comp C.continuous_val
  simp only [Function.comp_def, val_ent] at h
  exact h

theorem continuous_eval (F : MvPolynomial σ ℂ) : Continuous (C.eval F) := by
  have h := (MvPolynomial.continuous_eval F).comp C.continuous_val
  exact h

theorem integrable_eval [CompactSpace Θ] [OpensMeasurableSpace Θ] [IsFiniteMeasure μ]
    (F : MvPolynomial σ ℂ) : Integrable (C.eval F) μ :=
  LC.integrable_compact_of_continuous μ (C.continuous_eval F)

/-! ### The complexified infinitesimal translation -/

/-- The complexified infinitesimal left translation along `G ∈ Mat(ι, ℂ)`:
`D_G F = ∑_{x,y} (G M̂)_{xy} ∂_{M̂_{xy}} F - conj((Gᴴ M̂)_{xy}) ∂_{conj M̂_{xy}} F`.
For anti-Hermitian `G` it is the derivative of `F` along `t ↦ e^{tG} · θ`
(`hasDerivAt_eval_act`); it is complex linear in `G`; for `G = E_{ak}` it acts by `E_{ak}` on
entries and by `-E_{ka}` on conjugates (`derivAlong_single`). -/
def derivAlong (G : Matrix ι ι ℂ) (F : MvPolynomial σ ℂ) (θ : Θ) : ℂ :=
  ∑ x, ∑ y, ((G * C.mat θ) x y * C.eval (MvPolynomial.pderiv (C.ent x y) F) θ -
    star ((Gᴴ * C.mat θ) x y) * C.eval (MvPolynomial.pderiv (C.cnj x y) F) θ)

theorem derivAlong_add_left (G₁ G₂ : Matrix ι ι ℂ) (F : MvPolynomial σ ℂ) (θ : Θ) :
    C.derivAlong (G₁ + G₂) F θ = C.derivAlong G₁ F θ + C.derivAlong G₂ F θ := by
  simp only [derivAlong, Matrix.add_mul, Matrix.conjTranspose_add, Matrix.add_apply, star_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem derivAlong_smul_left (c : ℂ) (G : Matrix ι ι ℂ) (F : MvPolynomial σ ℂ) (θ : Θ) :
    C.derivAlong (c • G) F θ = c * C.derivAlong G F θ := by
  simp only [derivAlong, Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.smul_apply,
    smul_eq_mul, star_mul', star_star, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The Leibniz rule. -/
theorem derivAlong_mul (G : Matrix ι ι ℂ) (F₁ F₂ : MvPolynomial σ ℂ) (θ : Θ) :
    C.derivAlong G (F₁ * F₂) θ =
      C.derivAlong G F₁ θ * C.eval F₂ θ + C.eval F₁ θ * C.derivAlong G F₂ θ := by
  simp only [derivAlong, MvPolynomial.pderiv_mul, eval_add, eval_mul, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- `D_{E_{ak}}` acts by `E_{ak}` on entries (`M̂_{ay} ↦ M̂_{ky}`) and by `-E_{ka}` on
conjugates (`conj M̂_{ky} ↦ - conj M̂_{ay}`), as in the proof of `(eq:haaribp)`. -/
theorem derivAlong_single (a k : ι) (F : MvPolynomial σ ℂ) (θ : Θ) :
    C.derivAlong (Matrix.single a k 1) F θ =
      ∑ y, (C.mat θ k y * C.eval (MvPolynomial.pderiv (C.ent a y) F) θ -
        star (C.mat θ a y) * C.eval (MvPolynomial.pderiv (C.cnj k y) F) θ) := by
  have hT : (Matrix.single a k (1 : ℂ))ᴴ = Matrix.single k a 1 := by
    rw [Matrix.conjTranspose_single, star_one]
  unfold derivAlong
  rw [hT]
  simp only [Finset.sum_sub_distrib]
  congr 1
  · rw [Fintype.sum_eq_single a]
    · simp only [Matrix.single_mul_apply_same, one_mul]
    · intro x hx
      exact Finset.sum_eq_zero fun y _ => by
        rw [Matrix.single_mul_apply_of_ne (h := hx), zero_mul]
  · rw [Fintype.sum_eq_single k]
    · simp only [Matrix.single_mul_apply_same, one_mul]
    · intro x hx
      exact Finset.sum_eq_zero fun y _ => by
        rw [Matrix.single_mul_apply_of_ne (h := hx), star_zero, zero_mul]

theorem continuous_derivAlong (G : Matrix ι ι ℂ) (F : MvPolynomial σ ℂ) :
    Continuous (C.derivAlong G F) := by
  have hM := C.continuous_mat
  have h1 : ∀ (A : Matrix ι ι ℂ) (x y : ι), Continuous fun θ => (A * C.mat θ) x y :=
    fun A x y => (continuous_const.matrix_mul hM).matrix_elem x y
  have hfun : C.derivAlong G F = fun θ => ∑ x, ∑ y, ((G * C.mat θ) x y *
      C.eval (MvPolynomial.pderiv (C.ent x y) F) θ -
      star ((Gᴴ * C.mat θ) x y) * C.eval (MvPolynomial.pderiv (C.cnj x y) F) θ) := rfl
  rw [hfun]
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_
  exact ((h1 G x y).mul (C.continuous_eval _)).sub
    ((h1 Gᴴ x y).star.mul (C.continuous_eval _))

/-- The entries of `M̂(γ u · θ) = γ u M̂(θ)` have derivative `(G M̂(γ t · θ))_{xy}` at `t` if
`γ' = G γ` entrywise at `t`. -/
private theorem hasDerivAt_mat_act {G : Matrix ι ι ℂ} {γ : ℝ → LC.U ι} {t : ℝ}
    (hγ : ∀ x y, HasDerivAt (fun u => (γ u : Matrix ι ι ℂ) x y)
      ((G * (γ t : Matrix ι ι ℂ)) x y) t) (θ : Θ) (x y : ι) :
    HasDerivAt (fun u => C.mat (C.act (γ u) θ) x y) ((G * C.mat (C.act (γ t) θ)) x y) t := by
  have hf : (fun u => C.mat (C.act (γ u) θ) x y) =
      fun u => ∑ z, (γ u : Matrix ι ι ℂ) x z * C.mat θ z y := by
    funext u
    rw [C.mat_act, Matrix.mul_apply]
  rw [hf, C.mat_act, ← Matrix.mul_assoc, Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun z _ => (hγ x z).mul_const (C.mat θ z y)

/-- The chain rule along a curve of left translations: if `γ' = G γ` entrywise at `t` with
`G` anti-Hermitian, then `u ↦ F(γ u · θ)` has derivative `D_G F (γ t · θ)` at `t`. -/
theorem hasDerivAt_eval_act (F : MvPolynomial σ ℂ) {G : Matrix ι ι ℂ} (hG : Gᴴ = -G)
    {γ : ℝ → LC.U ι} {t : ℝ}
    (hγ : ∀ x y, HasDerivAt (fun u => (γ u : Matrix ι ι ℂ) x y)
      ((G * (γ t : Matrix ι ι ℂ)) x y) t) (θ : Θ) :
    HasDerivAt (fun u => C.eval F (C.act (γ u) θ)) (C.derivAlong G F (C.act (γ t) θ)) t := by
  classical
  let w : EntryIdx ι → ℂ := Sum.elim (fun p => (G * C.mat (C.act (γ t) θ)) p.1 p.2)
    (fun p => star ((G * C.mat (C.act (γ t) θ)) p.1 p.2))
  let v' : σ → ℂ := Function.extend C.var w 0
  have hv'var : ∀ e, v' (C.var e) = w e := fun e => C.var.injective.extend_apply w 0 e
  have hv'out : ∀ s, s ∉ Set.range C.var → v' s = 0 := fun s hs =>
    Function.extend_apply' w (0 : σ → ℂ) s fun ⟨e, he⟩ => hs ⟨e, he⟩
  have hS : ∀ s ∉ Finset.univ.map C.var, v' s = 0 := by
    intro s hs
    refine hv'out s ?_
    rintro ⟨e, rfl⟩
    exact hs (Finset.mem_map_of_mem _ (Finset.mem_univ e))
  have hv : ∀ s, HasDerivAt (fun u => C.val (C.act (γ u) θ) s) (v' s) t := by
    intro s
    by_cases hs : s ∈ Set.range C.var
    · obtain ⟨e, rfl⟩ := hs
      rw [hv'var]
      rcases e with ⟨x, y⟩ | ⟨x, y⟩
      · have hf : (fun u => C.val (C.act (γ u) θ) (C.var (Sum.inl (x, y)))) =
            fun u => C.mat (C.act (γ u) θ) x y := funext fun u => C.val_var _ _
        rw [hf]
        exact hasDerivAt_mat_act C hγ θ x y
      · have hf : (fun u => C.val (C.act (γ u) θ) (C.var (Sum.inr (x, y)))) =
            fun u => star (C.mat (C.act (γ u) θ) x y) := funext fun u => C.val_var _ _
        rw [hf]
        exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_mat_act C hγ θ x y)
    · rw [hv'out s hs]
      have hf : (fun u => C.val (C.act (γ u) θ) s) = fun _ => C.val θ s :=
        funext fun u => C.val_act _ _ s hs
      rw [hf]
      exact hasDerivAt_const t _
  have key := LAppHaarIBPAux.hasDerivAt_eval (v := fun u => C.val (C.act (γ u) θ)) F
    (Finset.univ.map C.var) hS hv
  refine key.congr_deriv ?_
  rw [Finset.sum_map, Fintype.sum_sum_type]
  simp only [hv'var, w, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
  simp only [derivAlong, hG, Matrix.neg_apply, star_neg, neg_mul,
    sub_neg_eq_add, Finset.sum_add_distrib, HaarChart.eval, HaarChart.ent, HaarChart.cnj]

end Basic

/-! ### Hypotheses on the polynomial -/

section AvoidsRow

variable {ι : Type} [Fintype ι] [DecidableEq ι] (C : HaarChart Θ μ ι σ)

/-- `g` contains no conjugate entry `conj M̂_{ky}` of the row `k` (the row `k` is unused; the
plan's `avoidsRow`). -/
def AvoidsRow (k : ι) (g : MvPolynomial σ ℂ) : Prop :=
  ∀ y, MvPolynomial.pderiv (C.cnj k y) g = 0

theorem avoidsRow_of_vars {k : ι} {g : MvPolynomial σ ℂ} (h : ∀ y, C.cnj k y ∉ g.vars) :
    C.AvoidsRow k g := fun y =>
  MvPolynomial.pderiv_eq_zero_of_notMem_vars (h y)

theorem avoidsRow_C (k : ι) (c : ℂ) : C.AvoidsRow k (MvPolynomial.C c) := fun _ =>
  MvPolynomial.pderiv_C

theorem avoidsRow_X {k : ι} {s : σ} (h : ∀ y, s ≠ C.cnj k y) :
    C.AvoidsRow k (MvPolynomial.X s) := fun y =>
  MvPolynomial.pderiv_X_of_ne (h y)

variable {C}

theorem AvoidsRow.add {k : ι} {f g : MvPolynomial σ ℂ} (hf : C.AvoidsRow k f)
    (hg : C.AvoidsRow k g) : C.AvoidsRow k (f + g) := fun y => by
  rw [map_add, hf y, hg y, add_zero]

theorem AvoidsRow.mul {k : ι} {f g : MvPolynomial σ ℂ} (hf : C.AvoidsRow k f)
    (hg : C.AvoidsRow k g) : C.AvoidsRow k (f * g) := fun y => by
  rw [MvPolynomial.pderiv_mul, hf y, hg y, zero_mul, mul_zero, add_zero]

theorem AvoidsRow.pderiv {k : ι} {g : MvPolynomial σ ℂ} (hg : C.AvoidsRow k g) (s : σ) :
    C.AvoidsRow k (MvPolynomial.pderiv s g) := fun y => by
  rw [LAppHaarIBPAux.pderiv_comm, hg y, map_zero]

end AvoidsRow

section RowOnlyLeading

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (C : HaarChart Θ μ (ι ⊕ κ) σ)

/-- For `M̂` indexed by `ι ⊕ κ` (visible `ι`, hidden `κ`): the visible row `a` occurs in `g`
(unconjugated) only through visible columns (the plan's `rowOnlyLeading`). -/
def RowOnlyLeading (a : ι) (g : MvPolynomial σ ℂ) : Prop :=
  ∀ c : κ, MvPolynomial.pderiv (C.ent (Sum.inl a) (Sum.inr c)) g = 0

theorem rowOnlyLeading_of_vars {a : ι} {g : MvPolynomial σ ℂ}
    (h : ∀ c : κ, C.ent (Sum.inl a) (Sum.inr c) ∉ g.vars) : C.RowOnlyLeading a g := fun c =>
  MvPolynomial.pderiv_eq_zero_of_notMem_vars (h c)

theorem rowOnlyLeading_C (a : ι) (c : ℂ) : C.RowOnlyLeading a (MvPolynomial.C c) := fun _ =>
  MvPolynomial.pderiv_C

theorem rowOnlyLeading_X {a : ι} {s : σ} (h : ∀ c : κ, s ≠ C.ent (Sum.inl a) (Sum.inr c)) :
    C.RowOnlyLeading a (MvPolynomial.X s) := fun c =>
  MvPolynomial.pderiv_X_of_ne (h c)

variable {C}

theorem RowOnlyLeading.add {a : ι} {f g : MvPolynomial σ ℂ} (hf : C.RowOnlyLeading a f)
    (hg : C.RowOnlyLeading a g) : C.RowOnlyLeading a (f + g) := fun c => by
  rw [map_add, hf c, hg c, add_zero]

theorem RowOnlyLeading.mul {a : ι} {f g : MvPolynomial σ ℂ} (hf : C.RowOnlyLeading a f)
    (hg : C.RowOnlyLeading a g) : C.RowOnlyLeading a (f * g) := fun c => by
  rw [MvPolynomial.pderiv_mul, hf c, hg c, zero_mul, mul_zero, add_zero]

theorem RowOnlyLeading.pderiv {a : ι} {g : MvPolynomial σ ℂ} (hg : C.RowOnlyLeading a g)
    (s : σ) : C.RowOnlyLeading a (MvPolynomial.pderiv s g) := fun c => by
  rw [LAppHaarIBPAux.pderiv_comm, hg c, map_zero]

end RowOnlyLeading

/-! ### The chart of `U(ι)` itself -/

/-- The tautological chart: `Θ = U(ι)` with its Haar measure, `M̂ = U`, left multiplication,
and only the entry variables `EntryIdx ι` (the plan's `MvPolynomial (Idx ⊕ Idx) ℂ`). -/
def self (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    HaarChart (LC.U ι) (LC.haar ι) ι (EntryIdx ι) where
  coord := id
  act g u := g * u
  var := Function.Embedding.refl _
  val u := entryVal (u : Matrix ι ι ℂ)
  coord_act _ _ := rfl
  mp_act g := LC.haar_mp_mul_left g
  continuous_act := continuous_mul
  continuous_val := by
    refine continuous_pi fun s => ?_
    have h : Continuous fun u : LC.U ι => (u : Matrix ι ι ℂ) := continuous_subtype_val
    rcases s with ⟨x, y⟩ | ⟨x, y⟩
    · exact h.matrix_elem x y
    · exact (h.matrix_elem x y).star
  val_var _ _ := rfl
  val_act _ _ s hs := (hs ⟨s, rfl⟩).elim

end HaarChart

end

end Indefinite.LApp
