import Indefinite.LCPauli
import QIT.Symmetry.UnitaryTwirl
import ICO.MHHaarInverseTransport
import ICO.HaarFamily
import ICO.HaarSecondMoment
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Haar calculus on unitary groups: flows, invariance, differentiation under the integral
(`LCHaar`)

**Paper.**
* Section 3 (`sec:causal`): the terminal rotations `U_0, U_1` are "independent Haar unitaries
  fixed across all calls"; the `U`-variation `U_h ↦ U_h e^{iz(-1)^h H}`; "Haar invariance lets us
  move that derivative onto `w_+` by integration by parts", which gives eq. `(response)`.
* Appendix B (`app:force`): eq. `(response)` "for any Haar derivatives with Hermitian
  coefficients"; `sec:both`: `X, Y, Z` are the leading `n × n` blocks of independent Haar
  unitaries of size `2n`; `sec:follow`: independent hidden Haar pairs `G_h, U_h, V_h, W_h`
  (eq. `(rotations)`), with the `G`-variation `G_h ↦ e^{iz(-1)^h Lᵀ} G_h`.
* Appendix C (`app:locations`): `E‖M‖²_HS = n²/(n+r)` (below eq. `(score)`), and eq. `(haaribp)`,
  proved by "the infinitesimal left translations ... each integrate to zero by Haar invariance".

**Plan.** Tier C outline 5.2 (row `LCHaar`) and Part 6 X12 (Haar calculus; this module
is its generic layer, used by `TCHaarBlocks`, `LCResponse`, `LCFamily1`, `LCFamily2` and
`LAppHaarIBP`); lower-bound outline Part 3 E1–E3, 1.A D9 (variations), 2.B (the flows listed
after C8–C11) and 5.2 (`LCHaar`).

## Conventions

* **Type-indexed unitary groups.**  `U ι = Matrix.unitaryGroup ι ℂ` for a finite type
  `ι : Type` (the plan's pseudocode wrote `U h` on `Fin h`).  The data register of the families
  is `Dat k = Bits k = Fin k → Fin 2` (master plan 3.3, `TCSectors`, `LCPauli`), so terminal
  rotations are `U (Bits k)` and multiply the Paulis `pauli H` directly; unitaries of size `n + r`
  with hidden rows (`TCHaarBlocks`) are `U (ι ⊕ κ)`.  `haar ι` needs `[Nonempty ι]` (QIT), which
  holds for `Bits k` and for every `ι ⊕ κ` with `ι` nonempty.
* `haar ι` is QIT's `unitaryHaarMeasure`, an `abbrev`, so the library instances apply to it
  directly: `IsProbabilityMeasure` and `IsMulLeftInvariant` (QIT), `IsMulRightInvariant` and
  `IsInvInvariant` (ICO `MHHaarInverseTransport`).  With `instSecondCountableTopologyU` (below),
  every finite product of unitary groups is a compact Borel space (`Prod.borelSpace`), as
  `LCResponse` and the families (`LC.Family`) require of the hidden-parameter space `Θ`.
* `Pair ι = U ι × U ι` with `haarPair ι = (haar ι).prod (haar ι)`; `Pair.get P h` is `U_h` for the
  qubit value `h : Fin 2` (`TCSectors` writes the qubit `h` as `Fin 2`) and `flowSign h = (-1)^h`.
* **Flows** (D9).  For a Hermitian involution `H` (`H * H = 1`), `pexpU H … z = e^{izH}` (from
  `LCPauli`) and
  * `rightFlow H … z : (U₀, U₁) ↦ (U₀ e^{izH}, U₁ e^{-izH})`: the `U`-, `V`- and `W`-variations
    (right multiplication; `pauliRightFlow H` for a Pauli label `H`);
  * `leftFlow K … z : (G₀, G₁) ↦ (e^{izK} G₀, e^{-izK} G₁)`: the `G`-variation, with `K = Lᵀ`
    (left multiplication; `pauliLeftFlow L`).

  Every flow is measure preserving for `haarPair ι`, is a one-parameter group (`_zero`, `_add`),
  is jointly continuous, and has entrywise derivatives (`hasDerivAt_rightFlow_get`,
  `hasDerivAt_leftFlow_get`).  A flow on one factor of a product of independent factors stays
  measure preserving (`mp_prod_left`, `mp_prod_right`).
* **Integrals.**  The calculus lemmas are stated for functions `Θ → E` on a compact space `Θ`
  with a finite measure (`E` a real normed space; in practice `E = ℂ`, for matrix entries and
  inner products), so no matrix norm and no matrix-valued Bochner integral is needed.

## Main statements

* `haar_mp_mul_left`, `haar_mp_mul_right`: translations preserve `haar ι` (E1);
* `integral_comp_flow`: `∫ f ∘ φ = ∫ f` for a measure-preserving `φ`;
* `hasDerivAt_integral_compact` (E3): differentiation under the integral on a compact parameter
  space, from a jointly continuous `z`-derivative on `[-1, 1] × Θ`;
* `integral_deriv_flow_eq_zero` (E1 + E3, the integration by parts behind claim C10 and LApp
  [L3](1)): along a measure-preserving flow the derivative of `F (φ_z θ)` at `z = 0` integrates
  to zero;
* `haar_entry_normSq` (E2): `∫ ‖u i j‖² d(haar ι) = 1 / card ι`; with `sum_normSq_col_unitary`,
  `sum_normSq_row_unitary` (rows and columns of a unitary are unit vectors);
* `integrable_compact_of_continuous`, and `mp_prod_left`, `mp_prod_right` (a flow on one
  independent factor of a product);
* the flows `rightFlow`, `leftFlow` (and `rightRot`, `leftRot` on one factor; `pauliRightFlow`,
  `pauliLeftFlow` for Pauli labels), with `rightFlow_mp`, `leftFlow_mp`, `rightFlow_zero`,
  `rightFlow_add`, `continuous_rightFlow`, `rightFlow_get` (and the `left` versions) and the
  entrywise derivatives `hasDerivAt_rightFlow_get`, `hasDerivAt_leftFlow_get` (at every `z`; the
  `_zero` forms give the derivative insertions `∂U_h = i(-1)^h U_h H`, `∂G_h = i(-1)^h K G_h`).

## Proof routes

* `haar_entry_normSq`.  If `Fintype.card ι = 1`, every entry of a unitary has norm `1`
  (`sum_normSq_col_unitary` has a single term), so the integrand is `1 = 1 / 1`.  Otherwise `ι` is
  `Nontrivial` and ICO `HaarSecondMoment.secondMoment_delta i j i j` gives
  `∫ u i j * star (u i j) = 1 / card ι`; take real parts (`Complex.reCLM.integral_comp_comm`,
  integrability from `HaarSecondMoment.entry_continuous` and
  `integrable_compact_of_continuous`), using `z * star z = ‖z‖²` (`Complex.mul_conj'`).
  (Alternative route, plan E2: invariance under permutation matrices equalizes the integrals
  over `i`, and `sum_normSq_col_unitary` sums them to `1`.)
* `hasDerivAt_integral_compact`.  A bound `C` for `‖g'‖` on `Icc (-1) 1 ×ˢ univ` comes from
  `(isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hcont`; apply
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le` with `s = Set.Ioo (-1) 1` (`Ioo_mem_nhds`)
  and `bound = fun _ => C` (`integrable_const`).  `g' 0` is continuous
  (`hcont.comp_continuous` along `θ ↦ (0, θ)`), hence `AEStronglyMeasurable`
  (`ContinuousOn.aestronglyMeasurable_of_isCompact` on `univ`, then `Measure.restrict_univ`).
* `integral_deriv_flow_eq_zero`.  Apply `hasDerivAt_integral_compact` to `g z θ = F (φ z θ)`
  (measurability: `hF.aestronglyMeasurable.comp_measurePreserving (hφ z)`; integrability:
  `(hφ 0).integrable_comp_of_integrable hF`).  By `integral_comp_flow` the function
  `z ↦ ∫ F (φ z θ)` is constant, so `HasDerivAt.unique` against `hasDerivAt_const` gives `0`.
* The flow derivatives: rewrite with `rightFlow_get` / `leftFlow_get`, push the coercion
  (`Matrix.UnitaryGroup.mul_val`, `coe_pexpU`), and use `hasDerivAt_mul_pexp_mul_apply`
  (`LCPauli`, with `B = 1`, resp. `A = 1`) composed with `t ↦ flowSign h * t`
  (`HasDerivAt.comp`, `(hasDerivAt_id z).const_mul`).

Private helpers, if any, go in the namespace `Indefinite.LC.LCHaarAux`.
-/

open MeasureTheory Matrix

namespace Indefinite.LC

noncomputable section

/-! ### Unitary groups, pairs and their Haar measures -/

section Groups

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- The unitary group `U(ι)` of `ℂ^ι`. -/
abbrev U : Type := Matrix.unitaryGroup ι ℂ

/-- A pair `(U₀, U₁)` of unitaries; `Pair.get P h` is `U_h` for the qubit value `h : Fin 2`. -/
abbrev Pair : Type := U ι × U ι

/-- The normalized Haar measure on `U(ι)`: QIT's `unitaryHaarMeasure`.  It is a probability
measure, left invariant (QIT) and right and inversion invariant (ICO `MHHaarInverseTransport`);
these instances apply to `haar ι` directly. -/
abbrev haar [Nonempty ι] : Measure (U ι) :=
  QIT.unitaryHaarMeasure (a := ι)

/-- The Haar measure of an independent pair `(U₀, U₁)`. -/
abbrev haarPair [Nonempty ι] : Measure (Pair ι) :=
  (haar ι).prod (haar ι)

end Groups

section Basic

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `U(ι)` is second countable (a subspace of the finite-dimensional space `Matrix ι ι ℂ`).
Hence finite products of unitary groups are Borel spaces (`Prod.borelSpace`). -/
instance instSecondCountableTopologyU : SecondCountableTopology (U ι) := by
  haveI : SecondCountableTopology (Matrix ι ι ℂ) := by
    change SecondCountableTopology (ι → ι → ℂ)
    infer_instance
  change SecondCountableTopology {x // x ∈ (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ))}
  infer_instance

/-- Left translations preserve the Haar measure (E1; QIT's left invariance). -/
theorem haar_mp_mul_left [Nonempty ι] (g : U ι) :
    MeasurePreserving (g * ·) (haar ι) (haar ι) :=
  measurePreserving_mul_left (haar ι) g

/-- Right translations preserve the Haar measure (E1; ICO's right invariance). -/
theorem haar_mp_mul_right [Nonempty ι] (g : U ι) :
    MeasurePreserving (· * g) (haar ι) (haar ι) :=
  measurePreserving_mul_right (haar ι) g

/-- The member `U_h` of a pair, for the qubit value `h : Fin 2` (`U_0 = P.1`, `U_1 = P.2`). -/
def Pair.get (P : Pair ι) (h : Fin 2) : U ι :=
  if h = 0 then P.1 else P.2

@[simp]
theorem Pair.get_zero (P : Pair ι) : P.get 0 = P.1 := by
  simp [Pair.get]

@[simp]
theorem Pair.get_one (P : Pair ι) : P.get 1 = P.2 := by
  simp [Pair.get]

theorem continuous_pair_get (h : Fin 2) : Continuous fun P : Pair ι => P.get h := by
  by_cases hh : h = 0
  · simpa [Pair.get, hh] using (continuous_fst : Continuous fun P : Pair ι => P.1)
  · simpa [Pair.get, hh] using (continuous_snd : Continuous fun P : Pair ι => P.2)

/-- The sign `(-1)^h` of the pair flows (`U_h ↦ U_h e^{iz(-1)^h H}`), for `h : Fin 2`. -/
def flowSign (h : Fin 2) : ℝ :=
  if h = 0 then 1 else -1

@[simp]
theorem flowSign_zero : flowSign 0 = 1 := by
  simp [flowSign]

@[simp]
theorem flowSign_one : flowSign 1 = -1 := by
  simp [flowSign]

theorem flowSign_mul_self (h : Fin 2) : flowSign h * flowSign h = 1 := by
  by_cases hh : h = 0 <;> simp [flowSign, hh]

/-- Every column of a unitary is a unit vector: `∑_i |u_{ij}|² = 1`. -/
theorem sum_normSq_col_unitary (u : U ι) (j : ι) : ∑ i, ‖(u : Matrix ι ι ℂ) i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp u.2) j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simp only [Matrix.star_apply, Complex.star_def, Complex.conj_mul'] at h
  exact_mod_cast h

/-- Every row of a unitary is a unit vector: `∑_j |u_{ij}|² = 1`. -/
theorem sum_normSq_row_unitary (u : U ι) (i : ι) : ∑ j, ‖(u : Matrix ι ι ℂ) i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp u.2) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simp only [Matrix.star_apply, Complex.star_def, Complex.mul_conj'] at h
  exact_mod_cast h

/-- E2, second moments of Haar entries: `E |U_{ij}|² = 1 / card ι` (`1/h` on `U(h)`).  For
`ι = κ ⊕ ρ` and `i, j` in the leading `κ`-block, summing gives `E ‖block‖²_HS = n²/(n+r)`
(`TCHaarBlocks`, claim C26, eq. `(score)`). -/
theorem haar_entry_normSq [Nonempty ι] (i j : ι) :
    ∫ u, ‖(u : Matrix ι ι ℂ) i j‖ ^ 2 ∂haar ι = 1 / (Fintype.card ι : ℝ) := by
  by_cases h1 : Fintype.card ι = 1
  · -- a single level: every entry of a unitary has modulus one
    have hall : ∀ a b : ι, a = b := Fintype.card_le_one_iff.mp h1.le
    have hone : ∀ u : U ι, ‖(u : Matrix ι ι ℂ) i j‖ ^ 2 = 1 := by
      intro u
      have hs := sum_normSq_col_unitary u j
      rwa [Finset.sum_eq_single i (fun b _ hb => absurd (hall b i) hb)
        (fun hi => absurd (Finset.mem_univ i) hi)] at hs
    simp only [hone]
    rw [integral_const, h1]
    simp
  · -- at least two levels: ICO's second Haar moment
    haveI : Nontrivial ι := by
      rw [← Fintype.one_lt_card_iff_nontrivial]
      have := Fintype.card_pos (α := ι)
      omega
    have hsm := ICO.HaarSecondMoment.secondMoment_delta (A := ι) i j i j
    have h2 : ∫ u, ((‖(u : Matrix ι ι ℂ) i j‖ ^ 2 : ℝ) : ℂ) ∂haar ι =
        ICO.HaarSecondMoment.secondMoment i j i j := by
      unfold ICO.HaarSecondMoment.secondMoment
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      show ((‖(u : Matrix ι ι ℂ) i j‖ ^ 2 : ℝ) : ℂ) =
        (u : Matrix ι ι ℂ) i j * star ((u : Matrix ι ι ℂ) i j)
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have h3 := h2.trans hsm
    rw [integral_complex_ofReal] at h3
    have hval : ICO.HaarMoments.delta i i * ICO.HaarMoments.delta j j / (Fintype.card ι : ℂ) =
        ((1 / (Fintype.card ι : ℝ) : ℝ) : ℂ) := by
      simp [ICO.HaarMoments.delta]
    rw [hval] at h3
    exact Complex.ofReal_injective h3

end Basic

/-! ### Integrals on a compact parameter space -/

section Integration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A continuous function on a compact space is integrable for every finite measure (all the
integrands of the lower bound are polynomials in matrix entries, hence continuous). -/
theorem integrable_compact_of_continuous {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] (μ : Measure Θ) [IsFiniteMeasure μ]
    {f : Θ → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Flow invariance of integrals (`MeasurePreserving.integral_comp` without the embedding
hypothesis): `∫ f (φ θ) dμ = ∫ f dμ` for a measure-preserving `φ`.  For a flow, apply it to
`φ = flow z` for each `z`. -/
theorem integral_comp_flow {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} {φ : Θ → Θ}
    (hφ : MeasurePreserving φ μ μ) {f : Θ → E} (hf : AEStronglyMeasurable f μ) :
    ∫ θ, f (φ θ) ∂μ = ∫ θ, f θ ∂μ := by
  have hf' : AEStronglyMeasurable f (Measure.map φ μ) := by
    rwa [hφ.map_eq]
  rw [← integral_map hφ.measurable.aemeasurable hf', hφ.map_eq]

/-- E3, differentiation under the integral on a compact parameter space.  If `g z` is
measurable for `z ∈ (-1, 1)`, `g 0` is integrable, `z ↦ g z θ` has derivative `g' z θ` on
`(-1, 1)` for every `θ`, and `(z, θ) ↦ g' z θ` is continuous on `[-1, 1] × Θ`, then
`z ↦ ∫ g z θ dμ` has derivative `∫ g' 0 θ dμ` at `0`. -/
theorem hasDerivAt_integral_compact {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] (μ : Measure Θ) [IsFiniteMeasure μ]
    (g g' : ℝ → Θ → E) (hg : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, AEStronglyMeasurable (g z) μ)
    (hg0 : Integrable (g 0) μ)
    (hderiv : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ θ, HasDerivAt (fun t => g t θ) (g' z θ) z)
    (hcont : ContinuousOn (Function.uncurry g') (Set.Icc (-1 : ℝ) 1 ×ˢ Set.univ)) :
    HasDerivAt (fun z => ∫ θ, g z θ ∂μ) (∫ θ, g' 0 θ ∂μ) 0 := by
  have hK : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set Θ)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  have hs : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hg'0 : Continuous (g' 0) :=
    hcont.comp_continuous (f := fun θ : Θ => ((0 : ℝ), θ))
      (continuous_const.prodMk continuous_id)
      (fun θ => Set.mk_mem_prod (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩) (Set.mem_univ θ))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := g) (F' := g')
    (x₀ := 0) (bound := fun _ => C) hs (Filter.eventually_of_mem hs hg) hg0
    hg'0.aestronglyMeasurable_of_compactSpace
    (Filter.Eventually.of_forall fun θ z hz =>
      hC (z, θ) (Set.mk_mem_prod (Set.Ioo_subset_Icc_self hz) (Set.mem_univ θ)))
    (integrable_const C)
    (Filter.Eventually.of_forall fun θ z hz => hderiv z hz θ)).2

/-- Integration by parts along a flow (E1 + E3; the step behind claim C10, `ibp` in
`LCResponse`, and LApp [L3](1)): if every `φ z` preserves `μ`, then
`z ↦ ∫ F (φ z θ) dμ` is constant, so the derivative of `F (φ z θ)` at `z = 0` integrates to `0`.
The derivative `F'` must be jointly continuous on `[-1, 1] × Θ`. -/
theorem integral_deriv_flow_eq_zero {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] (μ : Measure Θ) [IsFiniteMeasure μ]
    (φ : ℝ → Θ → Θ) (hφ : ∀ z, MeasurePreserving (φ z) μ μ) (F : Θ → E)
    (hF : Integrable F μ) (F' : ℝ → Θ → E)
    (hderiv : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ θ, HasDerivAt (fun t => F (φ t θ)) (F' z θ) z)
    (hcont : ContinuousOn (Function.uncurry F') (Set.Icc (-1 : ℝ) 1 ×ˢ Set.univ)) :
    ∫ θ, F' 0 θ ∂μ = 0 := by
  have hmeas : ∀ z, AEStronglyMeasurable (fun θ => F (φ z θ)) μ := fun z =>
    hF.aestronglyMeasurable.comp_measurePreserving (hφ z)
  have hint0 : Integrable (fun θ => F (φ 0 θ)) μ := (hφ 0).integrable_comp_of_integrable hF
  have hd : HasDerivAt (fun z => ∫ θ, F (φ z θ) ∂μ) (∫ θ, F' 0 θ ∂μ) 0 :=
    hasDerivAt_integral_compact μ (fun z θ => F (φ z θ)) F' (fun z _ => hmeas z) hint0 hderiv
      hcont
  have hconst : (fun z => ∫ θ, F (φ z θ) ∂μ) = fun _ => ∫ θ, F θ ∂μ := by
    funext z
    exact integral_comp_flow (hφ z) hF.aestronglyMeasurable
  rw [hconst] at hd
  exact hd.unique (hasDerivAt_const _ _)

/-- A measure-preserving map of the first factor preserves a product measure (independent
factors). -/
theorem mp_prod_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [SFinite μ] [SFinite ν] {f : α → α} (hf : MeasurePreserving f μ μ) :
    MeasurePreserving (Prod.map f id) (μ.prod ν) (μ.prod ν) :=
  hf.prod (MeasurePreserving.id ν)

/-- A measure-preserving map of the second factor preserves a product measure (independent
factors). -/
theorem mp_prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [SFinite μ] [SFinite ν] {g : β → β} (hg : MeasurePreserving g ν ν) :
    MeasurePreserving (Prod.map id g) (μ.prod ν) (μ.prod ν) :=
  (MeasurePreserving.id μ).prod hg

end Integration

/-! ### Rotations and the pair flows -/

section Flows

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem continuous_pexpU (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (h2 : H * H = 1) :
    Continuous (pexpU H hH h2) :=
  (continuous_pexp H).subtype_mk _

/-- Right multiplication by `e^{izH}`: `u ↦ u e^{izH}` (one factor of `rightFlow`). -/
def rightRot (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (h2 : H * H = 1) (z : ℝ) : U ι → U ι :=
  fun u => u * pexpU H hH h2 z

/-- Left multiplication by `e^{izK}`: `u ↦ e^{izK} u` (one factor of `leftFlow`). -/
def leftRot (K : Matrix ι ι ℂ) (hK : K.IsHermitian) (hK2 : K * K = 1) (z : ℝ) : U ι → U ι :=
  fun u => pexpU K hK hK2 z * u

/-- The right flow on a pair (D9, the `U`-variation along `H`; also the `V`- and
`W`-variations): `(U₀, U₁) ↦ (U₀ e^{izH}, U₁ e^{-izH})`, i.e. `U_h ↦ U_h e^{iz(-1)^h H}`. -/
def rightFlow (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (h2 : H * H = 1) (z : ℝ) :
    Pair ι → Pair ι :=
  Prod.map (rightRot H hH h2 z) (rightRot H hH h2 (-z))

/-- The left flow on a pair (D9, the `G`-variation, with `K = Lᵀ`):
`(G₀, G₁) ↦ (e^{izK} G₀, e^{-izK} G₁)`, i.e. `G_h ↦ e^{iz(-1)^h K} G_h`. -/
def leftFlow (K : Matrix ι ι ℂ) (hK : K.IsHermitian) (hK2 : K * K = 1) (z : ℝ) :
    Pair ι → Pair ι :=
  Prod.map (leftRot K hK hK2 z) (leftRot K hK hK2 (-z))

/-- The `U`-, `V`- and `W`-variations along a Pauli label `H`: `U_h ↦ U_h e^{iz(-1)^h H}`. -/
abbrev pauliRightFlow {k : ℕ} (H : PIdx k) (z : ℝ) : Pair (Bits k) → Pair (Bits k) :=
  rightFlow (pauli H) (pauli_isHermitian H) (pauli_mul_self H) z

/-- The `G`-variation along a Pauli label `L`: `G_h ↦ e^{iz(-1)^h Lᵀ} G_h`. -/
abbrev pauliLeftFlow {k : ℕ} (L : PIdx k) (z : ℝ) : Pair (Bits k) → Pair (Bits k) :=
  leftFlow (pauli L)ᵀ (pauli_transpose_isHermitian L) (pauli_transpose_mul_self L) z

section Right

variable (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (h2 : H * H = 1)

@[simp]
theorem coe_rightRot (z : ℝ) (u : U ι) :
    ((rightRot H hH h2 z u : U ι) : Matrix ι ι ℂ) = (u : Matrix ι ι ℂ) * pexp H z :=
  rfl

@[simp]
theorem rightRot_zero : rightRot H hH h2 0 = id := by
  funext u
  simp [rightRot, pexpU_zero]

theorem rightRot_add (z w : ℝ) :
    rightRot H hH h2 (z + w) = rightRot H hH h2 z ∘ rightRot H hH h2 w := by
  funext u
  show u * pexpU H hH h2 (z + w) = u * pexpU H hH h2 w * pexpU H hH h2 z
  rw [mul_assoc, ← pexpU_add, add_comm w z]

theorem rightRot_mp [Nonempty ι] (z : ℝ) :
    MeasurePreserving (rightRot H hH h2 z) (haar ι) (haar ι) :=
  haar_mp_mul_right (pexpU H hH h2 z)

@[simp]
theorem rightFlow_fst (z : ℝ) (P : Pair ι) :
    (rightFlow H hH h2 z P).1 = rightRot H hH h2 z P.1 :=
  rfl

@[simp]
theorem rightFlow_snd (z : ℝ) (P : Pair ι) :
    (rightFlow H hH h2 z P).2 = rightRot H hH h2 (-z) P.2 :=
  rfl

/-- The flow starts at the identity (`flow_zero` of `LCResponse`). -/
@[simp]
theorem rightFlow_zero : rightFlow H hH h2 0 = id := by
  simp [rightFlow]

/-- The group law of the flow. -/
theorem rightFlow_add (z w : ℝ) :
    rightFlow H hH h2 (z + w) = rightFlow H hH h2 z ∘ rightFlow H hH h2 w := by
  simp only [rightFlow, Prod.map_comp_map, neg_add, rightRot_add]

/-- The right flow preserves the Haar measure of the pair (E1, `integral_mul_right_eq_self`
factorwise). -/
theorem rightFlow_mp [Nonempty ι] (z : ℝ) :
    MeasurePreserving (rightFlow H hH h2 z) (haarPair ι) (haarPair ι) :=
  (rightRot_mp H hH h2 z).prod (rightRot_mp H hH h2 (-z))

theorem continuous_rightFlow :
    Continuous fun p : ℝ × Pair ι => rightFlow H hH h2 p.1 p.2 := by
  have hc := continuous_pexpU H hH h2
  show Continuous fun p : ℝ × Pair ι =>
    (p.2.1 * pexpU H hH h2 p.1, p.2.2 * pexpU H hH h2 (-p.1))
  exact ((continuous_fst.comp continuous_snd).mul (hc.comp continuous_fst)).prodMk
    ((continuous_snd.comp continuous_snd).mul (hc.comp continuous_fst.neg))

/-- The flow on the member `U_h`: `U_h ↦ U_h e^{iz(-1)^h H}`. -/
theorem rightFlow_get (z : ℝ) (P : Pair ι) (h : Fin 2) :
    (rightFlow H hH h2 z P).get h = P.get h * pexpU H hH h2 (flowSign h * z) := by
  by_cases hh : h = 0
  · simp [Pair.get, flowSign, hh, rightRot]
  · simp [Pair.get, flowSign, hh, rightRot]

/-- The derivative of the flow, entrywise (the derivative insertion of the `U`-variation,
`∂ U_h = i (-1)^h U_h H` at `z = 0`):
`d/dt (U_h e^{it(-1)^h H}) = U_h (i (-1)^h H e^{it(-1)^h H})`. -/
theorem hasDerivAt_rightFlow_get (P : Pair ι) (h : Fin 2) (z : ℝ) (i j : ι) :
    HasDerivAt (fun t : ℝ => ((rightFlow H hH h2 t P).get h : Matrix ι ι ℂ) i j)
      (((P.get h : Matrix ι ι ℂ) *
        ((Complex.I * (flowSign h : ℂ)) • (H * pexp H (flowSign h * z)))) i j) z := by
  have key := (hasDerivAt_mul_pexp_mul_apply h2 (P.get h : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)
    (flowSign h * z) i j).scomp z ((hasDerivAt_id' z).const_mul (flowSign h))
  have hfun : (fun t : ℝ => ((rightFlow H hH h2 t P).get h : Matrix ι ι ℂ) i j) =
      (fun t : ℝ => ((P.get h : Matrix ι ι ℂ) * pexp H t * (1 : Matrix ι ι ℂ)) i j) ∘
        (fun t : ℝ => flowSign h * t) := by
    funext t
    simp only [Function.comp_apply, rightFlow_get, Matrix.UnitaryGroup.mul_val, coe_pexpU,
      Matrix.mul_one]
  rw [hfun]
  refine key.congr_deriv ?_
  simp only [mul_one, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  ring

/-- `hasDerivAt_rightFlow_get` at `z = 0`: the derivative insertion `∂ U_h = i (-1)^h U_h H`. -/
theorem hasDerivAt_rightFlow_get_zero (P : Pair ι) (h : Fin 2) (i j : ι) :
    HasDerivAt (fun t : ℝ => ((rightFlow H hH h2 t P).get h : Matrix ι ι ℂ) i j)
      (((P.get h : Matrix ι ι ℂ) * ((Complex.I * (flowSign h : ℂ)) • H)) i j) 0 := by
  have h0 := hasDerivAt_rightFlow_get H hH h2 P h 0 i j
  rwa [mul_zero, pexp_zero, Matrix.mul_one] at h0

end Right

section Left

variable (K : Matrix ι ι ℂ) (hK : K.IsHermitian) (hK2 : K * K = 1)

@[simp]
theorem coe_leftRot (z : ℝ) (u : U ι) :
    ((leftRot K hK hK2 z u : U ι) : Matrix ι ι ℂ) = pexp K z * (u : Matrix ι ι ℂ) :=
  rfl

@[simp]
theorem leftRot_zero : leftRot K hK hK2 0 = id := by
  funext u
  simp [leftRot, pexpU_zero]

theorem leftRot_add (z w : ℝ) :
    leftRot K hK hK2 (z + w) = leftRot K hK hK2 z ∘ leftRot K hK hK2 w := by
  funext u
  show pexpU K hK hK2 (z + w) * u = pexpU K hK hK2 z * (pexpU K hK hK2 w * u)
  rw [← mul_assoc, ← pexpU_add]

theorem leftRot_mp [Nonempty ι] (z : ℝ) :
    MeasurePreserving (leftRot K hK hK2 z) (haar ι) (haar ι) :=
  haar_mp_mul_left (pexpU K hK hK2 z)

@[simp]
theorem leftFlow_fst (z : ℝ) (P : Pair ι) :
    (leftFlow K hK hK2 z P).1 = leftRot K hK hK2 z P.1 :=
  rfl

@[simp]
theorem leftFlow_snd (z : ℝ) (P : Pair ι) :
    (leftFlow K hK hK2 z P).2 = leftRot K hK hK2 (-z) P.2 :=
  rfl

/-- The flow starts at the identity (`flow_zero` of `LCResponse`). -/
@[simp]
theorem leftFlow_zero : leftFlow K hK hK2 0 = id := by
  simp [leftFlow]

/-- The group law of the flow. -/
theorem leftFlow_add (z w : ℝ) :
    leftFlow K hK hK2 (z + w) = leftFlow K hK hK2 z ∘ leftFlow K hK hK2 w := by
  simp only [leftFlow, Prod.map_comp_map, neg_add, leftRot_add]

/-- The left flow preserves the Haar measure of the pair (E1, `integral_mul_left_eq_self`
factorwise). -/
theorem leftFlow_mp [Nonempty ι] (z : ℝ) :
    MeasurePreserving (leftFlow K hK hK2 z) (haarPair ι) (haarPair ι) :=
  (leftRot_mp K hK hK2 z).prod (leftRot_mp K hK hK2 (-z))

theorem continuous_leftFlow :
    Continuous fun p : ℝ × Pair ι => leftFlow K hK hK2 p.1 p.2 := by
  have hc := continuous_pexpU K hK hK2
  show Continuous fun p : ℝ × Pair ι =>
    (pexpU K hK hK2 p.1 * p.2.1, pexpU K hK hK2 (-p.1) * p.2.2)
  exact ((hc.comp continuous_fst).mul (continuous_fst.comp continuous_snd)).prodMk
    ((hc.comp continuous_fst.neg).mul (continuous_snd.comp continuous_snd))

/-- The flow on the member `G_h`: `G_h ↦ e^{iz(-1)^h K} G_h`. -/
theorem leftFlow_get (z : ℝ) (P : Pair ι) (h : Fin 2) :
    (leftFlow K hK hK2 z P).get h = pexpU K hK hK2 (flowSign h * z) * P.get h := by
  by_cases hh : h = 0
  · simp [Pair.get, flowSign, hh, leftRot]
  · simp [Pair.get, flowSign, hh, leftRot]

/-- The derivative of the flow, entrywise (the derivative insertion of the `G`-variation,
`∂ G_h = i (-1)^h K G_h` at `z = 0`):
`d/dt (e^{it(-1)^h K} G_h) = (i (-1)^h K e^{it(-1)^h K}) G_h`. -/
theorem hasDerivAt_leftFlow_get (P : Pair ι) (h : Fin 2) (z : ℝ) (i j : ι) :
    HasDerivAt (fun t : ℝ => ((leftFlow K hK hK2 t P).get h : Matrix ι ι ℂ) i j)
      ((((Complex.I * (flowSign h : ℂ)) • (K * pexp K (flowSign h * z))) *
        (P.get h : Matrix ι ι ℂ)) i j) z := by
  have key := (hasDerivAt_mul_pexp_mul_apply hK2 (1 : Matrix ι ι ℂ) (P.get h : Matrix ι ι ℂ)
    (flowSign h * z) i j).scomp z ((hasDerivAt_id' z).const_mul (flowSign h))
  have hfun : (fun t : ℝ => ((leftFlow K hK hK2 t P).get h : Matrix ι ι ℂ) i j) =
      (fun t : ℝ => ((1 : Matrix ι ι ℂ) * pexp K t * (P.get h : Matrix ι ι ℂ)) i j) ∘
        (fun t : ℝ => flowSign h * t) := by
    funext t
    simp only [Function.comp_apply, leftFlow_get, Matrix.UnitaryGroup.mul_val, coe_pexpU,
      Matrix.one_mul]
  rw [hfun]
  refine key.congr_deriv ?_
  simp only [Matrix.one_mul, mul_one, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    Complex.real_smul]
  ring

/-- `hasDerivAt_leftFlow_get` at `z = 0`: the derivative insertion `∂ G_h = i (-1)^h K G_h`. -/
theorem hasDerivAt_leftFlow_get_zero (P : Pair ι) (h : Fin 2) (i j : ι) :
    HasDerivAt (fun t : ℝ => ((leftFlow K hK hK2 t P).get h : Matrix ι ι ℂ) i j)
      ((((Complex.I * (flowSign h : ℂ)) • K) * (P.get h : Matrix ι ι ℂ)) i j) 0 := by
  have h0 := hasDerivAt_leftFlow_get K hK hK2 P h 0 i j
  rwa [mul_zero, pexp_zero, Matrix.mul_one] at h0

end Left

end Flows



/-! ### Instance checks

The hidden-parameter spaces of the families are finite products of unitary groups and pairs;
`LCResponse` and `LC.Family` need them to be compact Borel probability spaces, and the flows to
lift through the products. -/

section InstanceChecks

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

example : IsProbabilityMeasure (haar ι) := inferInstance
example : (haar ι).IsMulLeftInvariant := inferInstance
example : (haar ι).IsMulRightInvariant := inferInstance
example : IsProbabilityMeasure (haarPair ι) := inferInstance
example : BorelSpace ((Pair ι × U ι) × Pair ι) := inferInstance
example : CompactSpace ((Pair ι × U ι) × Pair ι) := inferInstance
example (k r : ℕ) : Nonempty (Bits k ⊕ Fin r) := inferInstance

example (k : ℕ) (L : PIdx k) (z : ℝ) :
    MeasurePreserving (Prod.map id (pauliLeftFlow L z))
      ((haar (Bits k)).prod (haarPair (Bits k))) ((haar (Bits k)).prod (haarPair (Bits k))) :=
  mp_prod_right (leftFlow_mp _ _ _ z)

end InstanceChecks

end

end Indefinite.LC
