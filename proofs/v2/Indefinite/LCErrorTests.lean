import Indefinite.LCPurified
import Indefinite.TCDiamondOps
import Indefinite.LCBell
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Error tests of the purified circuit (`LCErrorTests`)

The protocol-level error interface of the lower bound.  An error bound `P.ErrLE ε` (error at most
`ε` against every pair of boxes) controls every test of the purified circuit output (`LCPurified`)
against the ideal quantum switch: trace distance, projector tests, bounded observables, the
`-1` part of a parity, and the two-sided control test that compares the two orders inside a single
circuit.  The module also carries the family carrier `Family` (LC D8) and the LC inputs on the
reference `Ref k = (c, R, h')` (LC D6).

**Paper.** Appendix `app:force` (`sections/force.tex`), the paragraph after `eq:family`: start on
path 0 with the data, `h` and the control in Bell pairs with references `R, h'` and `c`; the two
orders give `(|0⟩_c v_first + |1⟩_c v_second)/√2`; "a test of one order can use a basis control
and incurs error at most `ε`", and the control Bell pair makes the purifications of the two orders
come from a single circuit.  Section `sec:causal` (`sections/lower.tex`), before `eq:response`:
the ideal probability of observing `-1` for `X_h X_{h'}` is zero, so `‖w_-‖ ≤ √ε`.

**Plan.** Tier C outline: Part 5.2, row `LCErrorTests` (`Family` (D8); `Ref`,
`bellInput`; protocol-level [F0] (`td_le_of_errLE`, `projector_test`, `observable_test`);
`minus_part_le` (C7)), Part 3.3 (`LC.Family D`), R10 (the channel-level [F0] is in
`TCDiamondOps`; the protocol-level versions and `Family` are here), R21 (`ErrLE`), 5.13
(`ErrorInterface`, `SwitchIdeal`).  lower-bound outline: D6 (reference, inputs, two-sided
control test), D8 (`ErrLE`, families), C7, C21 (statements in 1.C, proofs in 2.B), §5.3 entry
`LCErrorTests`, §5.4 preamble (`Family`).  lower-bound appendix outline: [F0] and §5.2 entry
`LAppErrorInterface` (`expect_close`, `proj_mass_le`).  Consumers: `LCBackward` (C7 for the
response bound `LCResponse.response_bound`), `LCFamily1`, `LCFamily2` (`Family`, ideal outputs),
`LCScore` (two-sided test, C27), `LCAlignment` (projector test on the Bell input, C35), `LCMarks`
(observable test, C36(d)), `LAppMarkCount` (projector test with a nonzero ideal value).

## Conventions

* Protocols are `P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)` (control first), the boxes
  are given by Stinespring isometries `VA : Matrix (Fin D × LA) (Fin D) ℂ` (environment second),
  with Kraus families `TC.krausOf VA` (complete by `TC.krausOf_complete hA`).
* `final P VA VB ψ` is the purified output (LC D5, `LCPurified`) on
  `OmegaOut P R LA LB = ((Out × Junk) × R × Env)`; observables `O` on output ⊗ reference act as
  `outRefOp P LA LB O` (identity on the junk and the environment registers).
* `idealOut hA hB ψ = (SW[A,B] ⊗ id_R)(|ψ⟩⟨ψ|)` is the ideal output (`fullSwitchChannel`:
  control `0` applies `A` first).  `idealBranch VA VB ψ (a, b) = (K_{ab} ⊗ 1) ψ` are its branches
  for the Kraus operators `K_{ab} = switchKrausFull (A a) (B b)` (the labels `(a, b)` are shared by
  the two orders, LC C26.1).
* Generic tests take any reference `R` with an embedding `ι : R ↪ Fin 2 × Fin D` (this is what
  makes the diamond distance control `Φ ⊗ id_R`) and a unit input `∑ x, ‖ψ x‖ ^ 2 = 1`.
  Norms of matrices are L2 operator norms (`Matrix.Norms.L2Operator`, as in `TCDiamondOps`).
* The LC reference is `Ref k = Fin 2 × Dat k × Fin 2`, read `(c, R, h')`: the control reference
  `c`, the data reference `R` and the qubit reference `h'`; `refEmb S` embeds it into
  `Fin 2 × Fin D` along path-0 levels (`4n ≤ 2D`).  The order `π : Bool` is `false` = *first*
  (`A` first, control `0`) and `true` = *second* (control `1`), `orderCtrl π`.
* Inputs (D6): `targetVec S = |path 0⟩ ⊗ |Φ⟩_{(data, h), (R, h')}` on `Fin D × (Dat k × Fin 2)`;
  `basisInput S π = |π⟩_C ⊗ targetVec S ⊗ |0⟩_c`; `bellInput S = |Φ_2⟩_{C c} ⊗ targetVec S`.
* Operators on output ⊗ reference: `parityX S = X_h X_{h'}`, `parityZ S = Z_h Z_{h'}`
  (`P_- = (1 - X_h X_{h'})/2`, LCResponse `Pminus`); `ctrlCrossOp Y = |0⟩⟨1|_C ⊗ 1_c ⊗ Y` and the
  two-sided control test `twoSidedOp Y = |0⟩⟨1|_c ⊗ |0⟩⟨1|_C ⊗ Y + h.c.` for `Y` on the rest
  `Fin D × (Dat k × Fin 2)` (target, `R`, `h'`).

## Main statements

* `LCErrorTestsAux`: the instances `instDecidableEqOmegaOut`, `instDecidableEqOmega` (the
  structural search for `DecidableEq (OmegaOut P R LA LB)` exceeds `synthInstance.maxSize` when
  `Out = Fin 2 × Fin D`, so `1 : CMatrix (OmegaOut …)` failed without them); `outRefOp_one`,
  `outRefOp_add`, `outRefOp_sub`, `outRefOp_smul`, `outRefOp_mem_unitaryGroup` (to build
  `LCResponse.ResponseSetting` from operators on output ⊗ reference); `final_apply_congr_ref`
  (the run acts trivially on the reference);
* `Family`, `Family.error_le`, `Family.continuous_final` (D8);
* `idealOut_eq_sum`, `ideal_expect`: the ideal output in Kraus form;
* [F0] at protocol level (C21): `td_le_of_errLE`, `observable_close`, `observable_test`,
  `projector_mass_le`, `projector_norm_le`, `projector_test`, `projector_test_norm`;
* C7: `minus_part_le_gen` (any Hermitian involution and correction) and `minus_part_le`
  (`X_h X_{h'}` on the basis input), in the form `∑ ‖(P_- C† v)(ω)‖² ≤ ε` used by
  `LCResponse.response_bound` (`S.Pminus *ᵥ S.w θ` with `S.XX = outRefOp P LA LB (parityX S)` and
  `S.C θ = outRefOp P LA LB (C θ)`);
* D6 / C21.1: `final_basisInput_of_ne`, `bellInput_split` (one circuit, two orders), `twoSided`
  (`⟨O(Y)⟩ = Re ⟨v_first^{C=0}| Y |v_second^{C=1}⟩`), `ideal_twoSided` (the same for the ideal,
  branch by branch), `norm_twoSidedOp` (`‖O(Y)‖ = ‖Y‖`), `twoSided_close` (C21.3 for `O(Y)`).

## Deviations

* [F3] (the records of the private wire under the switch, `⟨X_C⟩ = 1/n`, `⟨X_C ⊗ Swap_RF⟩ = 1`) is
  not stated: its block form is `LCBell.wire_cross`, and the records are a sanity check that is not
  on the critical path (LApp [F3]: "not on the critical path"; LC C3: not formalized as stated).
* The generic tests are stated for any reference `R ↪ Fin 2 × Fin D` and any unit input; the LC
  instances use `refEmb S` with `basisInput_norm`, `bellInput_norm`.

## Proof route

* `td_le_of_errLE`: `TC.td_le_diamond_of_embedding` and `hP` (done).
* The vector tests: turn `ψ` into the pure state `QIT.PureVector.state` (trace one by `hψ`), so
  that `(Φ ⊗ id).map (vecMulVec ψ (star ψ)) = ((Φ ⊗ id).applyState ω).matrix`; `expect_final`
  (`LCPurified`) turns `⟨v, (O ⊗ 1) v⟩` into `Tr (O ρ_circ)`; then `TC.expect_close`,
  `TC.proj_mass_le` with `hε := hP _ _ _ _`.  For projectors, `outRefOp` of a Hermitian idempotent
  is a Hermitian idempotent (`outRefOp_conjTranspose`, `outRefOp_mul`), so `⟨v, Q' v⟩ = ‖Q' v‖²`.
* `minus_part_le_gen`: `Q := C ((1 - XX)/2) Cᴴ` is a projector (`Cᴴ C = 1`, `XX² = 1`); its ideal
  value is `0` by `hid`; `⟨v, outRefOp Q v⟩ = ‖P_- (outRefOp C)ᴴ v‖²` by `outRefOp_mul`,
  `outRefOp_conjTranspose` and the `LCErrorTestsAux` linearity lemmas.
* `final_basisInput_of_ne`, `bellInput_split`: `LCErrorTestsAux.final_apply_congr_ref` (the run
  acts trivially on the reference) and linearity (`finalLin`); `bellInput (x, (orderCtrl π, r)) =
  2^{-1/2} basisInput π (x, (0, r))`.
* `twoSided`: expand `outRefOp`, keep the two blocks `(c, C) = (0, 0) ← (1, 1)` and its adjoint,
  rewrite with `bellInput_split`; the two terms are `X/2` and `conj X / 2`.  `ideal_twoSided` is
  the same computation on `idealBranch` after `ideal_expect`.
* `twoSided_close`: `twoSided`, `observable_close` on `bellInput` with `norm_twoSidedOp`, and
  `Complex.abs_re_le_norm`.
-/

set_option autoImplicit false

open scoped Kronecker Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.LC

noncomputable section

/-! ### Helpers on `outRefOp` and on the reference -/

namespace LCErrorTestsAux

/-- `DecidableEq` of the output configurations in one step.  The structural search through the
nested products exceeds `synthInstance.maxSize` once `Out = Fin 2 × Fin D` (for example for
`1 : CMatrix (OmegaOut P R LA LB)`); this instance (and `instDecidableEqOmega`) is available to
every module importing `LCErrorTests`. -/
instance instDecidableEqOmegaOut {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R LA LB : Type) [DecidableEq R]
    [DecidableEq LA] [DecidableEq LB] : DecidableEq (OmegaOut P R LA LB) :=
  inferInstanceAs (DecidableEq ((Out × P.Junk) × R × TC.Env P.L (LA ⊕ LB)))

/-- `DecidableEq` of the run configurations in one step (see `instDecidableEqOmegaOut`). -/
instance instDecidableEqOmega {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R LA LB : Type) [DecidableEq R]
    [DecidableEq LA] [DecidableEq LB] : DecidableEq (Omega P R LA LB) :=
  inferInstanceAs (DecidableEq ((Fin D × P.Mem) × R × TC.Env P.L (LA ⊕ LB)))

section OutRef

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]

theorem outRefOp_one : outRefOp P LA LB (1 : CMatrix (Out × R)) = 1 := by
  ext ⟨⟨o, z⟩, r, κ⟩ ⟨⟨o', z'⟩, r', κ'⟩
  simp only [outRefOp_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem outRefOp_add (O O' : CMatrix (Out × R)) :
    outRefOp P LA LB (O + O') = outRefOp P LA LB O + outRefOp P LA LB O' := by
  ext ω ω'
  simp only [outRefOp_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem outRefOp_sub (O O' : CMatrix (Out × R)) :
    outRefOp P LA LB (O - O') = outRefOp P LA LB O - outRefOp P LA LB O' := by
  ext ω ω'
  simp only [outRefOp_apply, Matrix.sub_apply]
  split_ifs <;> simp

theorem outRefOp_smul (z : ℂ) (O : CMatrix (Out × R)) :
    outRefOp P LA LB (z • O) = z • outRefOp P LA LB O := by
  ext ω ω'
  simp only [outRefOp_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `U ⊗ 1` is unitary on `OmegaOut` when `U` is unitary on output ⊗ reference (for
`ResponseSetting.C_unitary` with `C θ = outRefOp P LA LB (corr θ)`). -/
theorem outRefOp_mem_unitaryGroup {U : CMatrix (Out × R)}
    (hU : U ∈ Matrix.unitaryGroup (Out × R) ℂ) :
    outRefOp P LA LB U ∈ Matrix.unitaryGroup (OmegaOut P R LA LB) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, outRefOp_conjTranspose,
    outRefOp_mul]
  have hU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [hU', outRefOp_one]

private theorem history_apply_congr_ref (VA : Matrix (Fin D × LA) (Fin D) ℂ)
    (VB : Matrix (Fin D × LB) (Fin D) ℂ) {R' : Type} [Fintype R'] [DecidableEq R']
    {ψ : In × R → ℂ} {φ : In × R' → ℂ} {r : R} {r' : R'} (h : ∀ x, ψ (x, r) = φ (x, r'))
    (t : ℕ) (x : Fin D × P.Mem) (κ : TC.Env P.L (LA ⊕ LB)) :
    history P VA VB ψ t (x, r, κ) = history P VA VB φ t (x, r', κ) := by
  induction t generalizing x κ with
  | zero =>
    simp only [history_zero, initVec]
    split_ifs
    · exact Finset.sum_congr rfl fun i _ => by rw [h i]
    · rfl
  | succ t ih =>
    by_cases ht : t < P.L
    · rw [history_succ P VA VB ψ ht, history_succ P VA VB φ ht, midOp_mulVec_apply,
        midOp_mulVec_apply]
      refine Finset.sum_congr rfl fun ⟨y₁, y₂⟩ _ => ?_
      rw [slotOp_mulVec_apply, slotOp_mulVec_apply]
      cases κ ⟨t, ht⟩ with
      | none => rfl
      | some l =>
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [ih (z, y₂) (Function.update κ ⟨t, ht⟩ none)]
    · have ht' : P.L ≤ t := not_lt.mp ht
      rw [history_succ_of_le P VA VB ψ ht', history_succ_of_le P VA VB φ ht', ih x κ]

/-- **The run acts trivially on the reference**: the output at the reference value `r` depends
only on the slice `ψ (·, r)` of the input (the slot operators, `mid` and `post` are the identity
on the reference).  The two references may even be different types. -/
theorem final_apply_congr_ref (VA : Matrix (Fin D × LA) (Fin D) ℂ)
    (VB : Matrix (Fin D × LB) (Fin D) ℂ) {R' : Type} [Fintype R'] [DecidableEq R']
    {ψ : In × R → ℂ} {φ : In × R' → ℂ} {r : R} {r' : R'} (h : ∀ x, ψ (x, r) = φ (x, r'))
    (o : Out × P.Junk) (κ : TC.Env P.L (LA ⊕ LB)) :
    final P VA VB ψ (o, r, κ) = final P VA VB φ (o, r', κ) := by
  rw [final_def, final_def, postOp_mulVec_apply, postOp_mulVec_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [history_apply_congr_ref P VA VB h P.L y κ]

end OutRef

end LCErrorTestsAux

/-! ### Families of boxes (D8) -/

/-- **A family of boxes** (LC D8, lower-bound outline §5.4 preamble): a compact parameter space
`Θ` with a Borel probability measure `μ` (the law of the hidden gates), environment label types
`LA`, `LB` and Stinespring isometries `VA θ`, `VB θ` (environment second) that are continuous in
`θ`.  `ErrLE P ε` gives the error bound for every member (`Family.error_le`); the boxes are the
Kraus families `TC.krausOf (VA θ)`, `TC.krausOf (VB θ)`, complete by `isoA θ`, `isoB θ`. -/
structure Family (D : ℕ) where
  /-- The hidden parameters. -/
  Θ : Type
  [top : TopologicalSpace Θ]
  [cpt : CompactSpace Θ]
  [ms : MeasurableSpace Θ]
  [bor : BorelSpace Θ]
  /-- The law of the hidden parameters. -/
  μ : MeasureTheory.Measure Θ
  prob : MeasureTheory.IsProbabilityMeasure μ
  /-- The environment labels of box `A`. -/
  LA : Type
  /-- The environment labels of box `B`. -/
  LB : Type
  [fA : Fintype LA]
  [dA : DecidableEq LA]
  [fB : Fintype LB]
  [dB : DecidableEq LB]
  /-- The Stinespring isometry of box `A` (environment second). -/
  VA : Θ → Matrix (Fin D × LA) (Fin D) ℂ
  /-- The Stinespring isometry of box `B` (environment second). -/
  VB : Θ → Matrix (Fin D × LB) (Fin D) ℂ
  isoA : ∀ θ, (VA θ)ᴴ * VA θ = 1
  isoB : ∀ θ, (VB θ)ᴴ * VB θ = 1
  contA : Continuous VA
  contB : Continuous VB

attribute [instance] Family.top Family.cpt Family.ms Family.bor Family.prob Family.fA Family.dA
  Family.fB Family.dB

namespace Family

variable {D : ℕ} (fam : Family D)

/-- `ErrLE P ε` bounds the error of every member of every family (D8). -/
theorem error_le [NeZero D] {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε : ℝ}
    (hP : P.ErrLE ε) (θ : fam.Θ) :
    P.error (TC.krausOf (fam.VA θ)) (TC.krausOf (fam.VB θ)) (TC.krausOf_complete (fam.isoA θ))
      (TC.krausOf_complete (fam.isoB θ)) ≤ ε :=
  hP _ _ _ _

/-- Every box family has a nonempty parameter space (from `IsProbabilityMeasure fam.μ`). -/
theorem nonempty_param : Nonempty fam.Θ := by
  by_contra h
  haveI : IsEmpty fam.Θ := not_nonempty_iff.mp h
  have h1 : fam.μ Set.univ = 1 := MeasureTheory.measure_univ
  have h0 : (Set.univ : Set fam.Θ) = ∅ := Set.eq_empty_of_isEmpty _
  rw [h0, MeasureTheory.measure_empty] at h1
  exact zero_ne_one h1

/-- Family-local error bound: protocol `P` has error at most `ε` on every member of `fam`. -/
def ErrOn [NeZero D] (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (ε : ℝ) : Prop :=
  ∀ θ : fam.Θ,
    P.error (TC.krausOf (fam.VA θ)) (TC.krausOf (fam.VB θ)) (TC.krausOf_complete (fam.isoA θ))
      (TC.krausOf_complete (fam.isoB θ)) ≤ ε

theorem ErrOn.of_errLE [NeZero D] {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε : ℝ}
    (hP : P.ErrLE ε) : fam.ErrOn P ε :=
  fun θ => fam.error_le hP θ

theorem ErrOn.mono [NeZero D] {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε ε' : ℝ}
    {fam : Family D} (hP : fam.ErrOn P ε) (hε : ε ≤ ε') : fam.ErrOn P ε' :=
  fun θ => (hP θ).trans hε

theorem ErrOn.nonneg [NeZero D] {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε : ℝ}
    {fam : Family D} (hP : fam.ErrOn P ε) : 0 ≤ ε := by
  obtain ⟨θ⟩ := fam.nonempty_param
  exact (P.error_nonneg _ _ _ _).trans (hP θ)

private theorem continuous_slotKraus {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out]
    [DecidableEq Out] (P : TC.Protocol D In Out) (j : Fin P.L) (l : fam.LA ⊕ fam.LB)
    (x y : Fin D) :
    Continuous fun θ => P.slotKraus (TC.krausOf (fam.VA θ)) (TC.krausOf (fam.VB θ)) j l x y := by
  unfold TC.Protocol.slotKraus TC.Protocol.boxKraus
  cases P.pattern j <;> cases l with
  | inl a =>
    first
    | exact continuous_const
    | simpa [TC.krausOf_apply] using
        (continuous_apply y).comp ((continuous_apply (x, a)).comp fam.contA)
  | inr b =>
    first
    | exact continuous_const
    | simpa [TC.krausOf_apply] using
        (continuous_apply y).comp ((continuous_apply (x, b)).comp fam.contB)

private theorem continuous_history {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out]
    [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (ψ : In × R → ℂ) (t : ℕ) :
    Continuous fun θ => history P (fam.VA θ) (fam.VB θ) ψ t := by
  induction t with
  | zero =>
    simpa only [history_zero] using continuous_const
  | succ t ih =>
    by_cases ht : t < P.L
    · refine continuous_pi fun ⟨⟨x, m⟩, r, κ⟩ => ?_
      simp only [history_succ P _ _ ψ ht, midOp_mulVec_apply]
      refine continuous_finsetSum _ fun ⟨y₁, y₂⟩ _ => continuous_const.mul ?_
      simp only [slotOp_mulVec_apply]
      cases κ ⟨t, ht⟩ with
      | none => exact continuous_const
      | some l =>
        refine continuous_finsetSum _ fun z _ => ?_
        exact (fam.continuous_slotKraus P ⟨t, ht⟩ l y₁ z).mul
          ((continuous_apply ((z, y₂), r, Function.update κ ⟨t, ht⟩ none)).comp ih)
    · have ht' : P.L ≤ t := not_lt.mp ht
      simpa only [history_succ_of_le P _ _ ψ ht'] using ih

/-- The purified output is continuous in the hidden parameters (its entries are polynomials in
the entries of `VA θ` and `VB θ`). -/
theorem continuous_final {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out]
    [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (ψ : In × R → ℂ) : Continuous fun θ => final P (fam.VA θ) (fam.VB θ) ψ := by
  refine continuous_pi fun ⟨o, r, κ⟩ => ?_
  simp only [final_def, postOp_mulVec_apply]
  refine continuous_finsetSum _ fun y _ => continuous_const.mul ?_
  exact (continuous_apply (y, r, κ)).comp (fam.continuous_history P ψ P.L)

end Family

/-! ### The ideal output -/

section Ideal

variable {D : ℕ} {R : Type} [Fintype R] [DecidableEq R]
  {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]

/-- **The ideal output** `(SW[A, B] ⊗ id_R)(|ψ⟩⟨ψ|)` of the input `ψ` on control ⊗ target ⊗
reference, for the boxes `A = krausOf VA`, `B = krausOf VB` (control `0`: `A` first). -/
def idealOut {VA : Matrix (Fin D × LA) (Fin D) ℂ} {VB : Matrix (Fin D × LB) (Fin D) ℂ}
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : (Fin 2 × Fin D) × R → ℂ) :
    CMatrix ((Fin 2 × Fin D) × R) :=
  ((fullSwitchChannel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
      (TC.krausOf_complete hB)).prod (Channel.idChannel R)).map (vecMulVec ψ (star ψ))

/-- The branch `(K_{ab} ⊗ 1_R) ψ` of the ideal output for the switch Kraus operator
`K_{ab} = switchKrausFull (A a) (B b)` (labels shared by the two orders, LC C26.1). -/
def idealBranch (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    (ψ : (Fin 2 × Fin D) × R → ℂ) (ab : LA × LB) : (Fin 2 × Fin D) × R → ℂ :=
  (switchKrausFull (TC.krausOf VA ab.1) (TC.krausOf VB ab.2) ⊗ₖ (1 : CMatrix R)) *ᵥ ψ

private theorem mul_vecMulVec_conjTranspose {α β : Type*} [Fintype α] [Fintype β]
    (K : Matrix β α ℂ) (ψ : α → ℂ) :
    K * vecMulVec ψ (star ψ) * Kᴴ = vecMulVec (K *ᵥ ψ) (star (K *ᵥ ψ)) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem trace_mul_vecMulVec {α : Type*} [Fintype α] (O : CMatrix α) (v : α → ℂ) :
    (O * vecMulVec v (star v)).trace = star v ⬝ᵥ (O *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The ideal output in Kraus form: `ρ_id = ∑_{ab} |K_{ab} ψ⟩⟨K_{ab} ψ|`. -/
theorem idealOut_eq_sum {VA : Matrix (Fin D × LA) (Fin D) ℂ}
    {VB : Matrix (Fin D × LB) (Fin D) ℂ} (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : (Fin 2 × Fin D) × R → ℂ) :
    idealOut hA hB ψ =
      ∑ ab : LA × LB, vecMulVec (idealBranch VA VB ψ ab) (star (idealBranch VA VB ψ ab)) := by
  unfold idealOut fullSwitchChannel
  rw [TC.krausChannel_prod_id, TC.krausChannel_map, TC.ofKraus_apply]
  refine Finset.sum_congr rfl fun ab _ => ?_
  exact mul_vecMulVec_conjTranspose _ ψ

/-- Ideal expectations, branch by branch: `Tr (O ρ_id) = ∑_{ab} ⟨K_{ab} ψ, O K_{ab} ψ⟩`. -/
theorem ideal_expect {VA : Matrix (Fin D × LA) (Fin D) ℂ} {VB : Matrix (Fin D × LB) (Fin D) ℂ}
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : (Fin 2 × Fin D) × R → ℂ)
    (O : CMatrix ((Fin 2 × Fin D) × R)) :
    (O * idealOut hA hB ψ).trace =
      ∑ ab : LA × LB, star (idealBranch VA VB ψ ab) ⬝ᵥ (O *ᵥ idealBranch VA VB ψ ab) := by
  rw [idealOut_eq_sum, Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun ab _ => trace_mul_vecMulVec O (idealBranch VA VB ψ ab)

end Ideal

/-! ### [F0] at protocol level (C21) -/

section Tests

variable {D : ℕ} [NeZero D] {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε : ℝ}
  {R : Type} [Fintype R] [DecidableEq R]

/-- **C21.1, trace distance**: with a reference embedded in the input space, the outputs of the
protocol and of the switch on any input state are `ε`-close in trace distance. -/
theorem td_le_of_errLE (hP : P.ErrLE ε) (ι : R ↪ Fin 2 × Fin D) {I J : Type} [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] (A : I → CMatrix (Fin D))
    (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1)
    (ω : State ((Fin 2 × Fin D) × R)) :
    (((P.channel A B hA hB).prod (Channel.idChannel R)).applyState ω).normalizedTraceDistance
        (((fullSwitchChannel A B hA hB).prod (Channel.idChannel R)).applyState ω) ≤ ε :=
  (TC.td_le_diamond_of_embedding ι (P.channel A B hA hB) (fullSwitchChannel A B hA hB) ω).trans
    (hP A B hA hB)

/-- A single-pair error bound `P.error A B hA hB ≤ ε` already implies `0 ≤ ε`. -/
theorem nonneg_of_error_le {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : I → CMatrix (Fin D)} {B : J → CMatrix (Fin D)}
    {hA : ∑ i, (A i)ᴴ * A i = 1} {hB : ∑ j, (B j)ᴴ * B j = 1}
    (hP : P.error A B hA hB ≤ ε) : 0 ≤ ε :=
  (P.error_nonneg A B hA hB).trans hP

/-- **C21.1, trace distance (pointwise)**: same as `td_le_of_errLE` from the single-pair bound
`P.error A B hA hB ≤ ε`. -/
theorem td_le_of_error (ι : R ↪ Fin 2 × Fin D) {I J : Type} [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] (A : I → CMatrix (Fin D))
    (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1)
    (hP : P.error A B hA hB ≤ ε) (ω : State ((Fin 2 × Fin D) × R)) :
    (((P.channel A B hA hB).prod (Channel.idChannel R)).applyState ω).normalizedTraceDistance
        (((fullSwitchChannel A B hA hB).prod (Channel.idChannel R)).applyState ω) ≤ ε :=
  (TC.td_le_diamond_of_embedding ι (P.channel A B hA hB) (fullSwitchChannel A B hA hB) ω).trans hP

variable {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
  {VA : Matrix (Fin D × LA) (Fin D) ℂ} {VB : Matrix (Fin D × LB) (Fin D) ℂ}

private def pureVecOfNorm {α : Type*} [Fintype α] [DecidableEq α] {ψ : α → ℂ}
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : PureVector α where
  amp := ψ
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace]
    have h : ψ ⬝ᵥ (fun i => star (ψ i)) = star ψ ⬝ᵥ ψ := by
      simp only [dotProduct, Pi.star_apply, mul_comm]
    rw [h, LCPurifiedAux.star_dotProduct_self, hψ, Complex.ofReal_one]

private theorem pureVecOfNorm_state_matrix {α : Type*} [Fintype α] [DecidableEq α] {ψ : α → ℂ}
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    (pureVecOfNorm hψ).state.matrix = vecMulVec ψ (star ψ) :=
  rfl

/-- **[F0], observables** (C21.3, LApp `expect_close`): the expectation of `O ⊗ 1` in the purified
output is within `2 ‖O‖ ε` of the ideal value. -/
theorem observable_close (hP : P.ErrLE ε) (ι : R ↪ Fin 2 × Fin D) (hA : VAᴴ * VA = 1)
    (hB : VBᴴ * VB = 1) {ψ : (Fin 2 × Fin D) × R → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (O : CMatrix ((Fin 2 × Fin D) × R)) :
    ‖star (final P VA VB ψ) ⬝ᵥ (outRefOp P LA LB O *ᵥ final P VA VB ψ) -
        (O * idealOut hA hB ψ).trace‖ ≤ 2 * ‖O‖ * ε := by
  rw [expect_final P VA VB hA hB O ψ, ← pureVecOfNorm_state_matrix hψ]
  exact TC.expect_close ι
    (P.channel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA) (TC.krausOf_complete hB))
    (fullSwitchChannel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
      (TC.krausOf_complete hB))
    (pureVecOfNorm hψ).state (hP _ _ _ _) O

/-- **C21.3** (plan form): `|Re ⟨v, (O ⊗ 1) v⟩ - Re Tr (O ρ_id)| ≤ 2 ‖O‖ ε`. -/
theorem observable_test (hP : P.ErrLE ε) (ι : R ↪ Fin 2 × Fin D) (hA : VAᴴ * VA = 1)
    (hB : VBᴴ * VB = 1) {ψ : (Fin 2 × Fin D) × R → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (O : CMatrix ((Fin 2 × Fin D) × R)) :
    |(star (final P VA VB ψ) ⬝ᵥ (outRefOp P LA LB O *ᵥ final P VA VB ψ)).re -
        (O * idealOut hA hB ψ).trace.re| ≤ 2 * ‖O‖ * ε := by
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (observable_close hP ι hA hB hψ O)

/-- **[F0], projectors** (LApp `proj_mass_le`): for an orthogonal projector `Q` on output ⊗
reference, `Re ⟨v, (Q ⊗ 1) v⟩ ≤ ε + Re Tr (Q ρ_id)`. -/
theorem projector_mass_le (hP : P.ErrLE ε) (ι : R ↪ Fin 2 × Fin D) (hA : VAᴴ * VA = 1)
    (hB : VBᴴ * VB = 1) {ψ : (Fin 2 × Fin D) × R → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (Q : CMatrix ((Fin 2 × Fin D) × R)) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    (star (final P VA VB ψ) ⬝ᵥ (outRefOp P LA LB Q *ᵥ final P VA VB ψ)).re ≤
      ε + (Q * idealOut hA hB ψ).trace.re := by
  rw [expect_final P VA VB hA hB Q ψ, ← pureVecOfNorm_state_matrix hψ]
  exact TC.proj_mass_le ι
    (P.channel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA) (TC.krausOf_complete hB))
    (fullSwitchChannel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
      (TC.krausOf_complete hB))
    (pureVecOfNorm hψ).state (hP _ _ _ _) Q hQ hQQ

/-- **[F0], projectors, norm form**: `‖(Q ⊗ 1) v‖² ≤ ε + Re Tr (Q ρ_id)`. -/
theorem projector_norm_le (hP : P.ErrLE ε) (ι : R ↪ Fin 2 × Fin D) (hA : VAᴴ * VA = 1)
    (hB : VBᴴ * VB = 1) {ψ : (Fin 2 × Fin D) × R → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (Q : CMatrix ((Fin 2 × Fin D) × R)) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    ∑ ω, ‖(outRefOp P LA LB Q *ᵥ final P VA VB ψ) ω‖ ^ 2 ≤
      ε + (Q * idealOut hA hB ψ).trace.re := by
  set Q' := outRefOp P LA LB Q
  set v := final P VA VB ψ
  have hQ' : Q'ᴴ = Q' := by rw [outRefOp_conjTranspose, hQ.eq]
  have hQ'Q' : Q' * Q' = Q' := by rw [outRefOp_mul, hQQ]
  have hnorm : (star v ⬝ᵥ (Q' *ᵥ v)).re = ∑ ω, ‖(Q' *ᵥ v) ω‖ ^ 2 := by
    have h1 : star (Q' *ᵥ v) ⬝ᵥ (Q' *ᵥ v) = star v ⬝ᵥ (Q' *ᵥ v) :=
      calc star (Q' *ᵥ v) ⬝ᵥ (Q' *ᵥ v)
          = (star v ᵥ* Q'ᴴ) ⬝ᵥ (Q' *ᵥ v) := by rw [Matrix.star_mulVec]
        _ = star v ⬝ᵥ (Q'ᴴ *ᵥ (Q' *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star v ⬝ᵥ ((Q'ᴴ * Q') *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = star v ⬝ᵥ (Q' *ᵥ v) := by rw [hQ', hQ'Q']
    rw [← h1, LCPurifiedAux.star_dotProduct_self, Complex.ofReal_re]
  rw [← hnorm]
  exact projector_mass_le hP ι hA hB hψ Q hQ hQQ

/-- **C21.2, projector test**: a projector test whose ideal value is `0` has circuit value at most
`ε`. -/
theorem projector_test (hP : P.ErrLE ε) (ι : R ↪ Fin 2 × Fin D) (hA : VAᴴ * VA = 1)
    (hB : VBᴴ * VB = 1) {ψ : (Fin 2 × Fin D) × R → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (Q : CMatrix ((Fin 2 × Fin D) × R)) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (hid : (Q * idealOut hA hB ψ).trace = 0) :
    (star (final P VA VB ψ) ⬝ᵥ (outRefOp P LA LB Q *ᵥ final P VA VB ψ)).re ≤ ε := by
  have h := projector_mass_le hP ι hA hB hψ Q hQ hQQ
  rwa [hid, Complex.zero_re, add_zero] at h

/-- **C21.2, norm form**: `‖(Q ⊗ 1) v‖² ≤ ε` when the ideal value of `Q` is `0`. -/
theorem projector_test_norm (hP : P.ErrLE ε) (ι : R ↪ Fin 2 × Fin D) (hA : VAᴴ * VA = 1)
    (hB : VBᴴ * VB = 1) {ψ : (Fin 2 × Fin D) × R → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (Q : CMatrix ((Fin 2 × Fin D) × R)) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (hid : (Q * idealOut hA hB ψ).trace = 0) :
    ∑ ω, ‖(outRefOp P LA LB Q *ᵥ final P VA VB ψ) ω‖ ^ 2 ≤ ε := by
  have h := projector_norm_le hP ι hA hB hψ Q hQ hQQ
  rwa [hid, Complex.zero_re, add_zero] at h

/-- **C7, general form**: let `C` be a unitary correction and `XX` a Hermitian involution on
output ⊗ reference such that the ideal corrected output has no `-1` component of `XX`, i.e. the
projector `C ((1 - XX)/2) Cᴴ` has ideal value `0`.  Then the `-1` part of the corrected purified
output `w = (C ⊗ 1)ᴴ v` has squared norm at most `ε`.  The conclusion is `S.Pminus *ᵥ S.w θ` of
`LCResponse.ResponseSetting` for `S.XX = outRefOp P LA LB XX`, `S.C θ = outRefOp P LA LB C`. -/
theorem minus_part_le_gen (hP : P.ErrLE ε) (ι : R ↪ Fin 2 × Fin D) (hA : VAᴴ * VA = 1)
    (hB : VBᴴ * VB = 1) {ψ : (Fin 2 × Fin D) × R → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (C XX : CMatrix ((Fin 2 × Fin D) × R)) (hC : C ∈ Matrix.unitaryGroup ((Fin 2 × Fin D) × R) ℂ)
    (hXX : XX.IsHermitian) (hXX2 : XX * XX = 1)
    (hid : (C * ((2⁻¹ : ℂ) • (1 - XX)) * Cᴴ * idealOut hA hB ψ).trace = 0) :
    ∑ ω, ‖(((2⁻¹ : ℂ) • (1 - outRefOp P LA LB XX)) *ᵥ
        ((outRefOp P LA LB C)ᴴ *ᵥ final P VA VB ψ)) ω‖ ^ 2 ≤ ε := by
  set Pm : CMatrix ((Fin 2 × Fin D) × R) := (2⁻¹ : ℂ) • (1 - XX)
  set Q : CMatrix ((Fin 2 × Fin D) × R) := C * Pm * Cᴴ
  have hPm_herm : Pm.IsHermitian := by
    change Pmᴴ = Pm
    simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hXX.eq]
    have hstar : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
    rw [hstar]
  have hPm_idem : Pm * Pm = Pm := by
    simp only [Pm, smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hXX2]
    have h1 : (1 : CMatrix ((Fin 2 × Fin D) × R)) - XX - (XX - 1) = (2 : ℂ) • (1 - XX) := by
      rw [two_smul]
      abel
    rw [h1, smul_smul]
    norm_num
  have hC_mul : Cᴴ * C = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hC
  have hQ_herm : Q.IsHermitian := by
    change Qᴴ = Q
    simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPm_herm.eq,
      Matrix.mul_assoc]
  have hQ_idem : Q * Q = Q := by
    calc Q * Q = C * Pm * (Cᴴ * C) * Pm * Cᴴ := by simp only [Q, Matrix.mul_assoc]
      _ = C * (Pm * Pm) * Cᴴ := by rw [hC_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q := by rw [hPm_idem]
  have hbound := projector_test_norm hP ι hA hB hψ Q hQ_herm hQ_idem hid
  have hC'_mem := LCErrorTestsAux.outRefOp_mem_unitaryGroup (LA := LA) (LB := LB) P hC
  have hC'_mul : (outRefOp P LA LB C)ᴴ * outRefOp P LA LB C = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hC'_mem
  have hP'_eq : outRefOp P LA LB Pm = (2⁻¹ : ℂ) • (1 - outRefOp P LA LB XX) := by
    simp only [Pm, LCErrorTestsAux.outRefOp_smul, LCErrorTestsAux.outRefOp_sub,
      LCErrorTestsAux.outRefOp_one]
  set u := ((2⁻¹ : ℂ) • (1 - outRefOp P LA LB XX)) *ᵥ
      ((outRefOp P LA LB C)ᴴ *ᵥ final P VA VB ψ)
  have hQ'_mul : outRefOp P LA LB Q *ᵥ final P VA VB ψ = outRefOp P LA LB C *ᵥ u := by
    change outRefOp P LA LB (C * Pm * Cᴴ) *ᵥ final P VA VB ψ = _
    rw [← outRefOp_mul, ← outRefOp_mul, ← outRefOp_conjTranspose, hP'_eq, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hnorm : ∑ ω, ‖(outRefOp P LA LB C *ᵥ u) ω‖ ^ 2 = ∑ ω, ‖u ω‖ ^ 2 := by
    have h1 : star (outRefOp P LA LB C *ᵥ u) ⬝ᵥ (outRefOp P LA LB C *ᵥ u) = star u ⬝ᵥ u :=
      calc star (outRefOp P LA LB C *ᵥ u) ⬝ᵥ (outRefOp P LA LB C *ᵥ u)
          = (star u ᵥ* (outRefOp P LA LB C)ᴴ) ⬝ᵥ (outRefOp P LA LB C *ᵥ u) := by
            rw [Matrix.star_mulVec]
        _ = star u ⬝ᵥ ((outRefOp P LA LB C)ᴴ *ᵥ (outRefOp P LA LB C *ᵥ u)) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star u ⬝ᵥ (((outRefOp P LA LB C)ᴴ * outRefOp P LA LB C) *ᵥ u) := by
            rw [Matrix.mulVec_mulVec]
        _ = star u ⬝ᵥ u := by rw [hC'_mul, Matrix.one_mulVec]
    rw [LCPurifiedAux.star_dotProduct_self, LCPurifiedAux.star_dotProduct_self] at h1
    exact_mod_cast h1
  rwa [hQ'_mul, hnorm] at hbound

/-- A single-pair Stinespring error bound implies `0 ≤ ε`. -/
theorem nonneg_of_iso_error_le {hA : VAᴴ * VA = 1} {hB : VBᴴ * VB = 1}
    (hP : P.error (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
      (TC.krausOf_complete hB) ≤ ε) : 0 ≤ ε :=
  nonneg_of_error_le hP

/-- **[F0], observables (pointwise)**: same as `observable_close` from the single-pair bound
`P.error (krausOf VA) (krausOf VB) ≤ ε`. -/
theorem observable_close_of_error (ι : R ↪ Fin 2 × Fin D) (hA : VAᴴ * VA = 1)
    (hB : VBᴴ * VB = 1)
    (hP : P.error (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
      (TC.krausOf_complete hB) ≤ ε)
    {ψ : (Fin 2 × Fin D) × R → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (O : CMatrix ((Fin 2 × Fin D) × R)) :
    ‖star (final P VA VB ψ) ⬝ᵥ (outRefOp P LA LB O *ᵥ final P VA VB ψ) -
        (O * idealOut hA hB ψ).trace‖ ≤ 2 * ‖O‖ * ε := by
  rw [expect_final P VA VB hA hB O ψ, ← pureVecOfNorm_state_matrix hψ]
  exact TC.expect_close ι
    (P.channel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA) (TC.krausOf_complete hB))
    (fullSwitchChannel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
      (TC.krausOf_complete hB))
    (pureVecOfNorm hψ).state hP O

/-- **C21.3 (pointwise)**: same as `observable_test` from the single-pair error bound. -/
theorem observable_test_of_error (ι : R ↪ Fin 2 × Fin D) (hA : VAᴴ * VA = 1)
    (hB : VBᴴ * VB = 1)
    (hP : P.error (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
      (TC.krausOf_complete hB) ≤ ε)
    {ψ : (Fin 2 × Fin D) × R → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (O : CMatrix ((Fin 2 × Fin D) × R)) :
    |(star (final P VA VB ψ) ⬝ᵥ (outRefOp P LA LB O *ᵥ final P VA VB ψ)).re -
        (O * idealOut hA hB ψ).trace.re| ≤ 2 * ‖O‖ * ε := by
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (observable_close_of_error ι hA hB hP hψ O)

/-- **[F0], projectors (pointwise)**: same as `projector_mass_le` from the single-pair error bound. -/
theorem projector_mass_le_of_error (ι : R ↪ Fin 2 × Fin D) (hA : VAᴴ * VA = 1)
    (hB : VBᴴ * VB = 1)
    (hP : P.error (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
      (TC.krausOf_complete hB) ≤ ε)
    {ψ : (Fin 2 × Fin D) × R → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (Q : CMatrix ((Fin 2 × Fin D) × R)) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    (star (final P VA VB ψ) ⬝ᵥ (outRefOp P LA LB Q *ᵥ final P VA VB ψ)).re ≤
      ε + (Q * idealOut hA hB ψ).trace.re := by
  rw [expect_final P VA VB hA hB Q ψ, ← pureVecOfNorm_state_matrix hψ]
  exact TC.proj_mass_le ι
    (P.channel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA) (TC.krausOf_complete hB))
    (fullSwitchChannel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
      (TC.krausOf_complete hB))
    (pureVecOfNorm hψ).state hP Q hQ hQQ

/-- **[F0], projectors, norm form (pointwise)**: same as `projector_norm_le` from the single-pair
error bound. -/
theorem projector_norm_le_of_error (ι : R ↪ Fin 2 × Fin D) (hA : VAᴴ * VA = 1)
    (hB : VBᴴ * VB = 1)
    (hP : P.error (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
      (TC.krausOf_complete hB) ≤ ε)
    {ψ : (Fin 2 × Fin D) × R → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (Q : CMatrix ((Fin 2 × Fin D) × R)) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    ∑ ω, ‖(outRefOp P LA LB Q *ᵥ final P VA VB ψ) ω‖ ^ 2 ≤
      ε + (Q * idealOut hA hB ψ).trace.re := by
  set Q' := outRefOp P LA LB Q
  set v := final P VA VB ψ
  have hQ' : Q'ᴴ = Q' := by rw [outRefOp_conjTranspose, hQ.eq]
  have hQ'Q' : Q' * Q' = Q' := by rw [outRefOp_mul, hQQ]
  have hnorm : (star v ⬝ᵥ (Q' *ᵥ v)).re = ∑ ω, ‖(Q' *ᵥ v) ω‖ ^ 2 := by
    have h1 : star (Q' *ᵥ v) ⬝ᵥ (Q' *ᵥ v) = star v ⬝ᵥ (Q' *ᵥ v) :=
      calc star (Q' *ᵥ v) ⬝ᵥ (Q' *ᵥ v)
          = (star v ᵥ* Q'ᴴ) ⬝ᵥ (Q' *ᵥ v) := by rw [Matrix.star_mulVec]
        _ = star v ⬝ᵥ (Q'ᴴ *ᵥ (Q' *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star v ⬝ᵥ ((Q'ᴴ * Q') *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = star v ⬝ᵥ (Q' *ᵥ v) := by rw [hQ', hQ'Q']
    rw [← h1, LCPurifiedAux.star_dotProduct_self, Complex.ofReal_re]
  rw [← hnorm]
  exact projector_mass_le_of_error ι hA hB hP hψ Q hQ hQQ

/-- **C21.2, projector test (pointwise)**: same as `projector_test` from the single-pair error
bound. -/
theorem projector_test_of_error (ι : R ↪ Fin 2 × Fin D) (hA : VAᴴ * VA = 1)
    (hB : VBᴴ * VB = 1)
    (hP : P.error (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
      (TC.krausOf_complete hB) ≤ ε)
    {ψ : (Fin 2 × Fin D) × R → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (Q : CMatrix ((Fin 2 × Fin D) × R)) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (hid : (Q * idealOut hA hB ψ).trace = 0) :
    (star (final P VA VB ψ) ⬝ᵥ (outRefOp P LA LB Q *ᵥ final P VA VB ψ)).re ≤ ε := by
  have h := projector_mass_le_of_error ι hA hB hP hψ Q hQ hQQ
  rwa [hid, Complex.zero_re, add_zero] at h

/-- **C21.2, norm form (pointwise)**: same as `projector_test_norm` from the single-pair error
bound. -/
theorem projector_test_norm_of_error (ι : R ↪ Fin 2 × Fin D) (hA : VAᴴ * VA = 1)
    (hB : VBᴴ * VB = 1)
    (hP : P.error (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
      (TC.krausOf_complete hB) ≤ ε)
    {ψ : (Fin 2 × Fin D) × R → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (Q : CMatrix ((Fin 2 × Fin D) × R)) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (hid : (Q * idealOut hA hB ψ).trace = 0) :
    ∑ ω, ‖(outRefOp P LA LB Q *ᵥ final P VA VB ψ) ω‖ ^ 2 ≤ ε := by
  have h := projector_norm_le_of_error ι hA hB hP hψ Q hQ hQQ
  rwa [hid, Complex.zero_re, add_zero] at h

/-- **C7, general form (pointwise)**: same as `minus_part_le_gen` from the single-pair error
bound. -/
theorem minus_part_le_gen_of_error (ι : R ↪ Fin 2 × Fin D) (hA : VAᴴ * VA = 1)
    (hB : VBᴴ * VB = 1)
    (hP : P.error (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
      (TC.krausOf_complete hB) ≤ ε)
    {ψ : (Fin 2 × Fin D) × R → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (C XX : CMatrix ((Fin 2 × Fin D) × R)) (hC : C ∈ Matrix.unitaryGroup ((Fin 2 × Fin D) × R) ℂ)
    (hXX : XX.IsHermitian) (hXX2 : XX * XX = 1)
    (hid : (C * ((2⁻¹ : ℂ) • (1 - XX)) * Cᴴ * idealOut hA hB ψ).trace = 0) :
    ∑ ω, ‖(((2⁻¹ : ℂ) • (1 - outRefOp P LA LB XX)) *ᵥ
        ((outRefOp P LA LB C)ᴴ *ᵥ final P VA VB ψ)) ω‖ ^ 2 ≤ ε := by
  set Pm : CMatrix ((Fin 2 × Fin D) × R) := (2⁻¹ : ℂ) • (1 - XX)
  set Q : CMatrix ((Fin 2 × Fin D) × R) := C * Pm * Cᴴ
  have hPm_herm : Pm.IsHermitian := by
    change Pmᴴ = Pm
    simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hXX.eq]
    have hstar : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
    rw [hstar]
  have hPm_idem : Pm * Pm = Pm := by
    simp only [Pm, smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hXX2]
    have h1 : (1 : CMatrix ((Fin 2 × Fin D) × R)) - XX - (XX - 1) = (2 : ℂ) • (1 - XX) := by
      rw [two_smul]
      abel
    rw [h1, smul_smul]
    norm_num
  have hC_mul : Cᴴ * C = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hC
  have hQ_herm : Q.IsHermitian := by
    change Qᴴ = Q
    simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPm_herm.eq,
      Matrix.mul_assoc]
  have hQ_idem : Q * Q = Q := by
    calc Q * Q = C * Pm * (Cᴴ * C) * Pm * Cᴴ := by simp only [Q, Matrix.mul_assoc]
      _ = C * (Pm * Pm) * Cᴴ := by rw [hC_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q := by rw [hPm_idem]
  have hbound := projector_test_norm_of_error ι hA hB hP hψ Q hQ_herm hQ_idem hid
  have hC'_mem := LCErrorTestsAux.outRefOp_mem_unitaryGroup (LA := LA) (LB := LB) P hC
  have hC'_mul : (outRefOp P LA LB C)ᴴ * outRefOp P LA LB C = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hC'_mem
  have hP'_eq : outRefOp P LA LB Pm = (2⁻¹ : ℂ) • (1 - outRefOp P LA LB XX) := by
    simp only [Pm, LCErrorTestsAux.outRefOp_smul, LCErrorTestsAux.outRefOp_sub,
      LCErrorTestsAux.outRefOp_one]
  set u := ((2⁻¹ : ℂ) • (1 - outRefOp P LA LB XX)) *ᵥ
      ((outRefOp P LA LB C)ᴴ *ᵥ final P VA VB ψ)
  have hQ'_mul : outRefOp P LA LB Q *ᵥ final P VA VB ψ = outRefOp P LA LB C *ᵥ u := by
    change outRefOp P LA LB (C * Pm * Cᴴ) *ᵥ final P VA VB ψ = _
    rw [← outRefOp_mul, ← outRefOp_mul, ← outRefOp_conjTranspose, hP'_eq, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hnorm : ∑ ω, ‖(outRefOp P LA LB C *ᵥ u) ω‖ ^ 2 = ∑ ω, ‖u ω‖ ^ 2 := by
    have h1 : star (outRefOp P LA LB C *ᵥ u) ⬝ᵥ (outRefOp P LA LB C *ᵥ u) = star u ⬝ᵥ u :=
      calc star (outRefOp P LA LB C *ᵥ u) ⬝ᵥ (outRefOp P LA LB C *ᵥ u)
          = (star u ᵥ* (outRefOp P LA LB C)ᴴ) ⬝ᵥ (outRefOp P LA LB C *ᵥ u) := by
            rw [Matrix.star_mulVec]
        _ = star u ⬝ᵥ ((outRefOp P LA LB C)ᴴ *ᵥ (outRefOp P LA LB C *ᵥ u)) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star u ⬝ᵥ (((outRefOp P LA LB C)ᴴ * outRefOp P LA LB C) *ᵥ u) := by
            rw [Matrix.mulVec_mulVec]
        _ = star u ⬝ᵥ u := by rw [hC'_mul, Matrix.one_mulVec]
    rw [LCPurifiedAux.star_dotProduct_self, LCPurifiedAux.star_dotProduct_self] at h1
    exact_mod_cast h1
  rwa [hQ'_mul, hnorm] at hbound

omit [NeZero D] in
/-- State-level observable closeness from a trace-distance bound on a single pure input state
`ω = |ψ⟩⟨ψ|` (useful for path-0 restricted accuracy without a full diamond-distance bound). -/
theorem observable_close_of_td (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    {ψ : (Fin 2 × Fin D) × R → ℂ} (ω : State ((Fin 2 × Fin D) × R))
    (hω : ω.matrix = vecMulVec ψ (star ψ))
    (htd : (((P.channel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
        (TC.krausOf_complete hB)).prod (Channel.idChannel R)).applyState ω).normalizedTraceDistance
      (((fullSwitchChannel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
        (TC.krausOf_complete hB)).prod (Channel.idChannel R)).applyState ω) ≤ ε)
    (O : CMatrix ((Fin 2 × Fin D) × R)) :
    ‖star (final P VA VB ψ) ⬝ᵥ (outRefOp P LA LB O *ᵥ final P VA VB ψ) -
        (O * idealOut hA hB ψ).trace‖ ≤ 2 * ‖O‖ * ε := by
  rw [expect_final P VA VB hA hB O ψ, idealOut, ← hω]
  exact (TC.norm_trace_sub_le_td
      (((P.channel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
        (TC.krausOf_complete hB)).prod (Channel.idChannel R)).applyState ω)
      (((fullSwitchChannel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
        (TC.krausOf_complete hB)).prod (Channel.idChannel R)).applyState ω) O).trans
    (mul_le_mul_of_nonneg_left htd (by positivity))

omit [NeZero D] in
/-- State-level projector bound from a trace-distance bound on a single pure input state
`ω = |ψ⟩⟨ψ|`. -/
theorem projector_mass_le_of_td (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    {ψ : (Fin 2 × Fin D) × R → ℂ} (ω : State ((Fin 2 × Fin D) × R))
    (hω : ω.matrix = vecMulVec ψ (star ψ))
    (htd : (((P.channel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
        (TC.krausOf_complete hB)).prod (Channel.idChannel R)).applyState ω).normalizedTraceDistance
      (((fullSwitchChannel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
        (TC.krausOf_complete hB)).prod (Channel.idChannel R)).applyState ω) ≤ ε)
    (Q : CMatrix ((Fin 2 × Fin D) × R)) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    (star (final P VA VB ψ) ⬝ᵥ (outRefOp P LA LB Q *ᵥ final P VA VB ψ)).re ≤
      ε + (Q * idealOut hA hB ψ).trace.re := by
  rw [expect_final P VA VB hA hB Q ψ, idealOut, ← hω]
  have h := (TC.effect_gap_le_td
      (((P.channel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
        (TC.krausOf_complete hB)).prod (Channel.idChannel R)).applyState ω)
      (((fullSwitchChannel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
        (TC.krausOf_complete hB)).prod (Channel.idChannel R)).applyState ω)
      Q (TC.TCDiamondOpsAux.proj_nonneg hQ hQQ)
      (TC.TCDiamondOpsAux.proj_le_one hQ hQQ)).trans htd
  change (Q * (((P.channel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
      (TC.krausOf_complete hB)).prod (Channel.idChannel R)).applyState ω).matrix).trace.re ≤
    ε + (Q * (((fullSwitchChannel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
      (TC.krausOf_complete hB)).prod (Channel.idChannel R)).applyState ω).matrix).trace.re
  linarith

omit [NeZero D] in
/-- State-level projector norm bound from a trace-distance bound on a single pure input state
`ω = |ψ⟩⟨ψ|`. -/
theorem projector_norm_le_of_td (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    {ψ : (Fin 2 × Fin D) × R → ℂ} (ω : State ((Fin 2 × Fin D) × R))
    (hω : ω.matrix = vecMulVec ψ (star ψ))
    (htd : (((P.channel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
        (TC.krausOf_complete hB)).prod (Channel.idChannel R)).applyState ω).normalizedTraceDistance
      (((fullSwitchChannel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
        (TC.krausOf_complete hB)).prod (Channel.idChannel R)).applyState ω) ≤ ε)
    (Q : CMatrix ((Fin 2 × Fin D) × R)) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    ∑ x, ‖(outRefOp P LA LB Q *ᵥ final P VA VB ψ) x‖ ^ 2 ≤
      ε + (Q * idealOut hA hB ψ).trace.re := by
  set Q' := outRefOp P LA LB Q
  set v := final P VA VB ψ
  have hQ' : Q'ᴴ = Q' := by rw [outRefOp_conjTranspose, hQ.eq]
  have hQ'Q' : Q' * Q' = Q' := by rw [outRefOp_mul, hQQ]
  have hnorm : (star v ⬝ᵥ (Q' *ᵥ v)).re = ∑ x, ‖(Q' *ᵥ v) x‖ ^ 2 := by
    have h1 : star (Q' *ᵥ v) ⬝ᵥ (Q' *ᵥ v) = star v ⬝ᵥ (Q' *ᵥ v) :=
      calc star (Q' *ᵥ v) ⬝ᵥ (Q' *ᵥ v)
          = (star v ᵥ* Q'ᴴ) ⬝ᵥ (Q' *ᵥ v) := by rw [Matrix.star_mulVec]
        _ = star v ⬝ᵥ (Q'ᴴ *ᵥ (Q' *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star v ⬝ᵥ ((Q'ᴴ * Q') *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = star v ⬝ᵥ (Q' *ᵥ v) := by rw [hQ', hQ'Q']
    rw [← h1, LCPurifiedAux.star_dotProduct_self, Complex.ofReal_re]
  rw [← hnorm]
  exact projector_mass_le_of_td hA hB ω hω htd Q hQ hQQ

end Tests

/-! ### The LC reference and inputs (D6) -/

section Inputs

variable {k D : ℕ}

/-- **The reference of the LC tests** (D6): `(c, R, h')`, the control reference `c`, the data
reference `R` (`n = 2^k` levels) and the qubit reference `h'`. -/
abbrev Ref (k : ℕ) : Type := Fin 2 × TC.Dat k × Fin 2

/-- The embedding `Ref k ↪ Fin 2 × Fin D`, `(c, u, h') ↦ (c, |path 0, h', u⟩)` (D6: `4n ≤ 2D`). -/
def refEmb (S : TC.Sectors k D) : Ref k ↪ Fin 2 × Fin D :=
  ⟨fun r => (r.1, S.lvl TC.Path.zero r.2.2 r.2.1), by
    rintro ⟨c, u, h⟩ ⟨c', u', h'⟩ hcu
    simp only [Prod.mk.injEq] at hcu
    obtain ⟨rfl, hl⟩ := hcu
    obtain ⟨-, rfl, rfl⟩ := S.lvl_inj.1 hl
    rfl⟩

/-- The control value of the order `π`: `false` (order *first*, `A` first) is control `0`,
`true` (order *second*) is control `1` (`switchKrausFull`: control `0` applies `B A`). -/
def orderCtrl (π : Bool) : Fin 2 := if π then 1 else 0

/-- The isometric embedding `|u, h⟩ ↦ |path 0, h, u⟩` of data and qubit into `Fin D`. -/
def path0Emb (S : TC.Sectors k D) : Matrix (Fin D) (TC.Dat k × Fin 2) ℂ :=
  Matrix.of fun i y => if i = S.lvl TC.Path.zero y.2 y.1 then 1 else 0

/-- **The target input** `τ₀ = |path 0⟩ ⊗ |Φ_n⟩_{data, R} ⊗ |Φ_2⟩_{h, h'}` on
`Fin D × (Dat k × Fin 2)` (target, then `(R, h')`): `(J ⊗ 1) |Φ⟩` with `J = path0Emb S`. -/
def targetVec (S : TC.Sectors k D) : Fin D × (TC.Dat k × Fin 2) → ℂ :=
  (path0Emb S ⊗ₖ (1 : CMatrix (TC.Dat k × Fin 2))) *ᵥ bellVec (TC.Dat k × Fin 2)

/-- **The basis-control input** `ψ_π = |π⟩_C ⊗ τ₀ ⊗ |0⟩_c` (D6), on control ⊗ target ⊗ `Ref k`. -/
def basisInput (S : TC.Sectors k D) (π : Bool) : (Fin 2 × Fin D) × Ref k → ℂ :=
  fun x => if x.1.1 = orderCtrl π ∧ x.2.1 = 0 then targetVec S (x.1.2, x.2.2) else 0

/-- **The control-Bell input** `ψ_Bell = |Φ_2⟩_{C c} ⊗ τ₀` (D6). -/
def bellInput (S : TC.Sectors k D) : (Fin 2 × Fin D) × Ref k → ℂ :=
  fun x => if x.1.1 = x.2.1 then (Real.sqrt 2 : ℂ)⁻¹ * targetVec S (x.1.2, x.2.2) else 0

private def ctrlIdxEquiv (k D : ℕ) :
    (Fin 2 × Fin D) × Ref k ≃ Fin 2 × Fin 2 × (Fin D × (TC.Dat k × Fin 2)) where
  toFun x := (x.1.1, x.2.1, (x.1.2, x.2.2))
  invFun t := ((t.1, t.2.2.1), (t.2.1, t.2.2.2))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨_, _, ⟨_, _⟩⟩ => rfl

theorem targetVec_apply (S : TC.Sectors k D) (i : Fin D) (r : TC.Dat k × Fin 2) :
    targetVec S (i, r) =
      if i = S.lvl TC.Path.zero r.2 r.1 then
        (Real.sqrt (Fintype.card (TC.Dat k × Fin 2)) : ℂ)⁻¹ else 0 := by
  unfold targetVec
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, path0Emb, Matrix.of_apply, Matrix.one_apply,
    bellVec_apply, mul_ite, mul_zero, mul_one, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

theorem basisInput_apply (S : TC.Sectors k D) (π : Bool) (C : Fin 2) (i : Fin D) (c : Fin 2)
    (r : TC.Dat k × Fin 2) :
    basisInput S π ((C, i), (c, r)) =
      if C = orderCtrl π ∧ c = 0 then targetVec S (i, r) else 0 :=
  rfl

theorem bellInput_apply (S : TC.Sectors k D) (C : Fin 2) (i : Fin D) (c : Fin 2)
    (r : TC.Dat k × Fin 2) :
    bellInput S ((C, i), (c, r)) =
      if C = c then (Real.sqrt 2 : ℂ)⁻¹ * targetVec S (i, r) else 0 :=
  rfl

theorem targetVec_norm (S : TC.Sectors k D) : ∑ x, ‖targetVec S x‖ ^ 2 = 1 := by
  rw [Fintype.sum_prod_type_right]
  have hterm : ∀ r : TC.Dat k × Fin 2, ∑ i : Fin D, ‖targetVec S (i, r)‖ ^ 2 =
      (Fintype.card (TC.Dat k × Fin 2) : ℝ)⁻¹ := by
    intro r
    simp only [targetVec_apply]
    rw [Finset.sum_eq_single (S.lvl TC.Path.zero r.2 r.1)]
    · rw [if_pos rfl, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    · intro i _ hi
      rw [if_neg hi, norm_zero, zero_pow two_ne_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : 0 < Fintype.card (TC.Dat k × Fin 2) := Fintype.card_pos_iff.mpr
    ⟨(fun _ => 0, 0)⟩
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')

theorem basisInput_norm (S : TC.Sectors k D) (π : Bool) : ∑ x, ‖basisInput S π x‖ ^ 2 = 1 := by
  rw [← (ctrlIdxEquiv k D).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, ctrlIdxEquiv, Equiv.coe_fn_symm_mk, basisInput_apply,
    Fin.sum_univ_two]
  cases π <;> simp [orderCtrl, ← targetVec_norm S, Fintype.sum_prod_type]

theorem bellInput_norm (S : TC.Sectors k D) : ∑ x, ‖bellInput S x‖ ^ 2 = 1 := by
  have hsq : ‖(Real.sqrt 2 : ℂ)⁻¹‖ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← (ctrlIdxEquiv k D).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := Fin D × (TC.Dat k × Fin 2))]
  simp only [ctrlIdxEquiv, Equiv.coe_fn_symm_mk, Fin.sum_univ_two, bellInput_apply,
    if_true, if_false, zero_ne_one, one_ne_zero, norm_zero, zero_pow two_ne_zero,
    Finset.sum_const_zero, add_zero, zero_add, norm_mul, mul_pow, hsq, ← Finset.mul_sum]
  rw [← targetVec_norm S]
  ring

end Inputs

/-! ### Operators on output ⊗ reference -/

section Operators

variable {k D : ℕ}

/-- A qubit operator `Q` on the reference qubit `h'` (the identity on `c` and on `R`). -/
def refQubitOp (k : ℕ) (Q : Matrix (Fin 2) (Fin 2) ℂ) : CMatrix (Ref k) :=
  (1 : CMatrix (Fin 2)) ⊗ₖ ((1 : CMatrix (TC.Dat k)) ⊗ₖ Q)

/-- `X_h X_{h'}` on output ⊗ reference (`S.Xh` on the target, `X` on `h'`); its `-1` part is
`P_- = (1 - X_h X_{h'})/2` (LApp Def A.3, LCResponse `Pminus`). -/
def parityX (S : TC.Sectors k D) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  ((1 : CMatrix (Fin 2)) ⊗ₖ S.Xh) ⊗ₖ refQubitOp k !![0, 1; 1, 0]

/-- `Σ = Z_h Z_{h'}` on output ⊗ reference (`S.Zh` on the target, `Z` on `h'`). -/
def parityZ (S : TC.Sectors k D) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  ((1 : CMatrix (Fin 2)) ⊗ₖ S.Zh) ⊗ₖ refQubitOp k !![1, 0; 0, -1]

private theorem pauliX_conjTranspose :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem pauliX_mul_self :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem pauliZ_conjTranspose :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem pauliZ_mul_self :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, -1] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem parityX_isHermitian (S : TC.Sectors k D) : (parityX S).IsHermitian := by
  change (parityX S)ᴴ = parityX S
  simp only [parityX, refQubitOp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    TC.Sectors.conjTranspose_Xh, pauliX_conjTranspose]

theorem parityX_mul_self (S : TC.Sectors k D) : parityX S * parityX S = 1 := by
  simp only [parityX, refQubitOp, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    TC.Sectors.Xh_mul_Xh, pauliX_mul_self, Matrix.one_kronecker_one]

theorem parityZ_isHermitian (S : TC.Sectors k D) : (parityZ S).IsHermitian := by
  change (parityZ S)ᴴ = parityZ S
  simp only [parityZ, refQubitOp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    TC.Sectors.conjTranspose_Zh, pauliZ_conjTranspose]

theorem parityZ_mul_self (S : TC.Sectors k D) : parityZ S * parityZ S = 1 := by
  simp only [parityZ, refQubitOp, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    TC.Sectors.Zh_mul_Zh, pauliZ_mul_self, Matrix.one_kronecker_one]

/-- `|0⟩⟨1|_C ⊗ 1_c ⊗ Y` on output ⊗ reference, for `Y` on the rest `Fin D × (Dat k × Fin 2)`
(target, `R`, `h'`): `⟨v_first, (ctrlCrossOp Y ⊗ 1) v_second⟩` is
`⟨v_first^{C=0}| Y |v_second^{C=1}⟩`. -/
def ctrlCrossOp (Y : CMatrix (Fin D × (TC.Dat k × Fin 2))) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  Matrix.of fun x y =>
    if x.1.1 = 0 ∧ y.1.1 = 1 ∧ x.2.1 = y.2.1 then Y (x.1.2, x.2.2) (y.1.2, y.2.2) else 0

/-- **The two-sided control test** (D6) `O(Y) = |0⟩⟨1|_c ⊗ |0⟩⟨1|_C ⊗ Y + h.c.` on output ⊗
reference, for `Y` on the rest `Fin D × (Dat k × Fin 2)`. -/
def twoSidedOp (Y : CMatrix (Fin D × (TC.Dat k × Fin 2))) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  Matrix.of fun x y =>
    if x.1.1 = 0 ∧ y.1.1 = 1 ∧ x.2.1 = 0 ∧ y.2.1 = 1 then Y (x.1.2, x.2.2) (y.1.2, y.2.2)
    else if x.1.1 = 1 ∧ y.1.1 = 0 ∧ x.2.1 = 1 ∧ y.2.1 = 0 then
      star (Y (y.1.2, y.2.2) (x.1.2, x.2.2))
    else 0

theorem twoSidedOp_isHermitian (Y : CMatrix (Fin D × (TC.Dat k × Fin 2))) :
    (twoSidedOp Y).IsHermitian := by
  ext ⟨⟨C, i⟩, ⟨c, r⟩⟩ ⟨⟨C', i'⟩, ⟨c', r'⟩⟩
  simp only [Matrix.conjTranspose_apply, twoSidedOp, Matrix.of_apply]
  fin_cases C <;> fin_cases C' <;> fin_cases c <;> fin_cases c' <;> simp

private theorem twoSidedOp_mulVec_apply (Y : CMatrix (Fin D × (TC.Dat k × Fin 2)))
    (v : (Fin 2 × Fin D) × Ref k → ℂ) (C : Fin 2) (i : Fin D) (c : Fin 2)
    (r : TC.Dat k × Fin 2) :
    (twoSidedOp Y *ᵥ v) ((C, i), (c, r)) =
      if C = 0 ∧ c = 0 then
        (Y *ᵥ fun p => v ((1, p.1), (1, p.2))) (i, r)
      else if C = 1 ∧ c = 1 then
        (Yᴴ *ᵥ fun p => v ((0, p.1), (0, p.2))) (i, r)
      else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, twoSidedOp, Matrix.of_apply]
  fin_cases C <;> fin_cases c <;>
    simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.conjTranspose_apply]

/-- `‖O(Y)‖ = ‖Y‖` (D6): `O(Y)` is block anti-diagonal with blocks `Y` and `Yᴴ`. -/
theorem norm_twoSidedOp (Y : CMatrix (Fin D × (TC.Dat k × Fin 2))) :
    ‖twoSidedOp Y‖ = ‖Y‖ := by
  have hsq_eq : ∀ {α : Type} [Fintype α] (x : EuclideanSpace ℂ α),
      ‖x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := fun x => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hnorm_le : ∀ {α : Type} [Fintype α] [DecidableEq α] (A : CMatrix α) (x : α → ℂ),
      ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ‖x i‖ ^ 2 := fun A x => by
    let xe : EuclideanSpace ℂ _ := (EuclideanSpace.equiv _ ℂ).symm x
    have h := Matrix.l2_opNorm_mulVec A xe
    have h2 : ‖(EuclideanSpace.equiv _ ℂ).symm (A *ᵥ xe)‖ ^ 2 ≤ (‖A‖ * ‖xe‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow, hsq_eq, hsq_eq] at h2
    exact h2
  have hsum_idx : ∀ (f : (Fin 2 × Fin D) × Ref k → ℝ),
      ∑ x, f x =
        (∑ p : Fin D × (TC.Dat k × Fin 2), f ((0, p.1), (0, p.2))) +
        (∑ p : Fin D × (TC.Dat k × Fin 2), f ((0, p.1), (1, p.2))) +
        (∑ p : Fin D × (TC.Dat k × Fin 2), f ((1, p.1), (0, p.2))) +
        (∑ p : Fin D × (TC.Dat k × Fin 2), f ((1, p.1), (1, p.2))) := fun f => by
    rw [← (ctrlIdxEquiv k D).symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := Fin D × (TC.Dat k × Fin 2))]
    simp only [Fin.sum_univ_two, ctrlIdxEquiv, Equiv.coe_fn_symm_mk]
    ring
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Y) fun v => ?_
    change ‖(EuclideanSpace.equiv _ ℂ).symm (twoSidedOp Y *ᵥ v)‖ ≤ ‖Y‖ * ‖v‖
    let v0 : Fin D × (TC.Dat k × Fin 2) → ℂ := fun p => v ((0, p.1), (0, p.2))
    let v1 : Fin D × (TC.Dat k × Fin 2) → ℂ := fun p => v ((1, p.1), (1, p.2))
    have hsum_out : ∑ x, ‖(twoSidedOp Y *ᵥ v) x‖ ^ 2 =
        (∑ p, ‖(Y *ᵥ v1) p‖ ^ 2) + ∑ p, ‖(Yᴴ *ᵥ v0) p‖ ^ 2 := by
      rw [hsum_idx]
      simp [twoSidedOp_mulVec_apply, v0, v1]
    have hsum_in : (∑ p, ‖v1 p‖ ^ 2) + ∑ p, ‖v0 p‖ ^ 2 ≤ ∑ x, ‖v x‖ ^ 2 := by
      rw [hsum_idx]
      have h0 : 0 ≤ ∑ p : Fin D × (TC.Dat k × Fin 2), ‖v ((0, p.1), (1, p.2))‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 : 0 ≤ ∑ p : Fin D × (TC.Dat k × Fin 2), ‖v ((1, p.1), (0, p.2))‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hb : ∑ x, ‖(twoSidedOp Y *ᵥ v) x‖ ^ 2 ≤ ‖Y‖ ^ 2 * ∑ x, ‖v x‖ ^ 2 := by
      have hb1 := hnorm_le Y v1
      have hb0 := hnorm_le Yᴴ v0
      rw [Matrix.l2_opNorm_conjTranspose] at hb0
      nlinarith [sq_nonneg ‖Y‖]
    have hsq : ‖(EuclideanSpace.equiv _ ℂ).symm (twoSidedOp Y *ᵥ v)‖ ^ 2 ≤
        (‖Y‖ * ‖v‖) ^ 2 := by
      rw [mul_pow, hsq_eq, hsq_eq]
      exact hb
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (norm_nonneg Y) (norm_nonneg v))
      (by simpa only [sq] using hsq)
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (twoSidedOp Y)) fun w => ?_
    change ‖(EuclideanSpace.equiv _ ℂ).symm (Y *ᵥ w)‖ ≤ ‖twoSidedOp Y‖ * ‖w‖
    let v : (Fin 2 × Fin D) × Ref k → ℂ := fun x =>
      if x.1.1 = 1 ∧ x.2.1 = 1 then w (x.1.2, x.2.2) else 0
    have hnorm_v : ∑ x, ‖v x‖ ^ 2 = ∑ p, ‖w p‖ ^ 2 := by
      rw [hsum_idx]
      simp [v]
    have hnorm_out : ∑ p, ‖(Y *ᵥ w) p‖ ^ 2 ≤ ∑ x, ‖(twoSidedOp Y *ᵥ v) x‖ ^ 2 := by
      rw [hsum_idx]
      have h00 : ∑ p : Fin D × (TC.Dat k × Fin 2), ‖(twoSidedOp Y *ᵥ v) ((0, p.1), (0, p.2))‖ ^ 2 =
          ∑ p, ‖(Y *ᵥ w) p‖ ^ 2 := by
        refine Finset.sum_congr rfl fun ⟨i, r⟩ _ => ?_
        have heq : (fun p : Fin D × (TC.Dat k × Fin 2) => v ((1, p.1), (1, p.2))) = w := by
          funext ⟨a, b⟩; simp [v]
        simp [twoSidedOp_mulVec_apply, heq]
      have hnn01 : 0 ≤ ∑ p : Fin D × (TC.Dat k × Fin 2),
          ‖(twoSidedOp Y *ᵥ v) ((0, p.1), (1, p.2))‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn10 : 0 ≤ ∑ p : Fin D × (TC.Dat k × Fin 2),
          ‖(twoSidedOp Y *ᵥ v) ((1, p.1), (0, p.2))‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn11 : 0 ≤ ∑ p : Fin D × (TC.Dat k × Fin 2),
          ‖(twoSidedOp Y *ᵥ v) ((1, p.1), (1, p.2))‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hb := hnorm_le (twoSidedOp Y) v
    have hsq : ‖(EuclideanSpace.equiv _ ℂ).symm (Y *ᵥ w)‖ ^ 2 ≤
        (‖twoSidedOp Y‖ * ‖w‖) ^ 2 := by
      rw [mul_pow, hsq_eq, hsq_eq]
      calc ∑ p, ‖(Y *ᵥ w) p‖ ^ 2
          ≤ ∑ x, ‖(twoSidedOp Y *ᵥ v) x‖ ^ 2 := hnorm_out
        _ ≤ ‖twoSidedOp Y‖ ^ 2 * ∑ x, ‖v x‖ ^ 2 := hb
        _ = ‖twoSidedOp Y‖ ^ 2 * ∑ p, ‖w p‖ ^ 2 := by rw [hnorm_v]
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (norm_nonneg (twoSidedOp Y)) (norm_nonneg w))
      (by simpa only [sq] using hsq)

end Operators

/-! ### The LC tests: one circuit, two orders (D6, C7, C21) -/

section LCTests

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
  (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
  (S : TC.Sectors k D)

/-- The purified output of a basis-control input lives on the reference value `c = 0`. -/
theorem final_basisInput_of_ne (π : Bool) {c : Fin 2} (hc : c ≠ 0)
    (o : (Fin 2 × Fin D) × P.Junk) (r : TC.Dat k × Fin 2) (κ : TC.Env P.L (LA ⊕ LB)) :
    final P VA VB (basisInput S π) (o, (c, r), κ) = 0 := by
  have h := LCErrorTestsAux.final_apply_congr_ref P VA VB
    (ψ := basisInput S π) (φ := (0 : (Fin 2 × Fin D) × Ref k → ℂ))
    (r := (c, r)) (r' := (c, r)) (fun x => by simp [basisInput, hc]) o κ
  rw [h, final_eq_finalWith, ← finalLin_apply, map_zero, Pi.zero_apply]

/-- **C21.1, one circuit, two orders** (D6): on the control-Bell input the purified output is
`2^{-1/2} ∑_c |c⟩_c ⊗ v_c`, where `v_c` is the output for the basis control `|c⟩`:
the block `c = orderCtrl π` of `final (bellInput S)` is `2^{-1/2} final (basisInput S π)`. -/
theorem bellInput_split (π : Bool) (o : (Fin 2 × Fin D) × P.Junk) (r : TC.Dat k × Fin 2)
    (κ : TC.Env P.L (LA ⊕ LB)) :
    final P VA VB (bellInput S) (o, (orderCtrl π, r), κ) =
      (Real.sqrt 2 : ℂ)⁻¹ * final P VA VB (basisInput S π) (o, (0, r), κ) := by
  have h := LCErrorTestsAux.final_apply_congr_ref P VA VB
    (ψ := bellInput S) (φ := (Real.sqrt 2 : ℂ)⁻¹ • basisInput S π)
    (r := (orderCtrl π, r)) (r' := (0, r))
    (fun ⟨C, i⟩ => by simp [bellInput, basisInput]) o κ
  rw [h, final_eq_finalWith, finalWith_smul, Pi.smul_apply, smul_eq_mul, ← final_eq_finalWith]

private theorem twoSided_vec_eq {α : Type*} [Fintype α] [DecidableEq α]
    (vB vf vs : ((Fin 2 × Fin D) × Ref k) × α → ℂ)
    (h0 : ∀ (p : Fin D × (TC.Dat k × Fin 2)) (a : α),
      vB (((0, p.1), (0, p.2)), a) = (Real.sqrt 2 : ℂ)⁻¹ * vf (((0, p.1), (0, p.2)), a))
    (h1 : ∀ (p : Fin D × (TC.Dat k × Fin 2)) (a : α),
      vB (((1, p.1), (1, p.2)), a) = (Real.sqrt 2 : ℂ)⁻¹ * vs (((1, p.1), (0, p.2)), a))
    (hf_ne : ∀ (p : Fin D × (TC.Dat k × Fin 2)) (a : α), vf (((0, p.1), (1, p.2)), a) = 0)
    (hs_ne : ∀ (p : Fin D × (TC.Dat k × Fin 2)) (a : α), vs (((1, p.1), (1, p.2)), a) = 0)
    (Y : CMatrix (Fin D × (TC.Dat k × Fin 2))) :
    (∑ ω : ((Fin 2 × Fin D) × Ref k) × α, ∑ ω' : ((Fin 2 × Fin D) × Ref k) × α,
        star (vB ω) * ((if ω.2 = ω'.2 then twoSidedOp Y ω.1 ω'.1 else 0) * vB ω')) =
      ((∑ ω : ((Fin 2 × Fin D) × Ref k) × α, ∑ ω' : ((Fin 2 × Fin D) × Ref k) × α,
        star (vf ω) * ((if ω.2 = ω'.2 then ctrlCrossOp Y ω.1 ω'.1 else 0) * vs ω')).re : ℂ) := by
  have hsq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Complex.ofReal_ofNat]
  have hst : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  let idx := Fin D × (TC.Dat k × Fin 2)
  let e : ((Fin 2 × Fin D) × Ref k) × α ≃ α × Fin 2 × Fin 2 × idx :=
    { toFun := fun ω => (ω.2, ω.1.1.1, ω.1.2.1, (ω.1.1.2, ω.1.2.2))
      invFun := fun t => (((t.2.1, t.2.2.2.1), (t.2.2.1, t.2.2.2.2)), t.1)
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _, ⟨_, _⟩⟩ => rfl }
  set A : ℂ := ∑ a : α, ∑ p : idx, ∑ q : idx,
      star (vf (((0, p.1), (0, p.2)), a)) * (Y p q * vs (((1, q.1), (0, q.2)), a))
  have hlhs : (∑ ω, ∑ ω',
        star (vB ω) * ((if ω.2 = ω'.2 then twoSidedOp Y ω.1 ω'.1 else 0) * vB ω')) =
      (2 : ℂ)⁻¹ * (A + star A) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ a : α,
        (∑ x : Fin 2 × Fin 2 × idx, ∑ ω',
          star (vB (e.symm (a, x))) *
            ((if a = ω'.2 then twoSidedOp Y (e.symm (a, x)).1 ω'.1 else 0) * vB ω')) =
        (2 : ℂ)⁻¹ *
          ((∑ p : idx, ∑ q : idx,
              star (vf (((0, p.1), (0, p.2)), a)) * (Y p q * vs (((1, q.1), (0, q.2)), a))) +
           star (∑ p : idx, ∑ q : idx,
              star (vf (((0, p.1), (0, p.2)), a)) * (Y p q * vs (((1, q.1), (0, q.2)), a)))) := by
      intro a
      trans (∑ x : Fin 2 × Fin 2 × idx, ∑ y : Fin 2 × Fin 2 × idx,
          star (vB (e.symm (a, x))) *
            (twoSidedOp Y (e.symm (a, x)).1 (e.symm (a, y)).1 * vB (e.symm (a, y))))
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [← e.symm.sum_comp, Fintype.sum_prod_type]
        simp only [e, Equiv.coe_fn_symm_mk, ite_mul, zero_mul, mul_ite, mul_zero]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := Fin 2 × idx)]
      simp_rw [Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := idx)]
      simp only [Fin.sum_univ_two, e, Equiv.coe_fn_symm_mk,
        twoSidedOp, Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte, zero_ne_one, one_ne_zero,
        and_false, false_and, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
      have ht1 : ∑ p : idx, ∑ q : idx,
          star (vB (((0, p.1), (0, p.2)), a)) * (Y p q * vB (((1, q.1), (1, q.2)), a)) =
          (2 : ℂ)⁻¹ * ∑ p : idx, ∑ q : idx,
            star (vf (((0, p.1), (0, p.2)), a)) * (Y p q * vs (((1, q.1), (0, q.2)), a)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [h0 p a, h1 q a, star_mul, hst, ← hsq]
        ring
      have ht2 : ∑ p : idx, ∑ q : idx,
          star (vB (((1, p.1), (1, p.2)), a)) *
            (star (Y q p) * vB (((0, q.1), (0, q.2)), a)) =
          (2 : ℂ)⁻¹ * star (∑ p : idx, ∑ q : idx,
            star (vf (((0, p.1), (0, p.2)), a)) * (Y p q * vs (((1, q.1), (0, q.2)), a))) := by
        rw [star_sum]
        simp_rw [star_sum]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [h1 p a, h0 q a, star_mul, star_mul, star_mul, star_star, hst, ← hsq]
        ring
      rw [ht1, ht2, ← mul_add]
    have hstep : ∀ a : α, (∑ x : Fin 2 × Fin 2 × idx, ∑ ω',
        star (vB (e.symm (a, x))) *
          ((if (e.symm (a, x)).2 = ω'.2 then twoSidedOp Y (e.symm (a, x)).1 ω'.1 else 0) *
            vB ω')) =
      ∑ x : Fin 2 × Fin 2 × idx, ∑ ω',
        star (vB (e.symm (a, x))) *
          ((if a = ω'.2 then twoSidedOp Y (e.symm (a, x)).1 ω'.1 else 0) * vB ω') := fun _ => rfl
    simp_rw [hstep, hinner]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← star_sum]
  have hrhs : (∑ ω, ∑ ω',
        star (vf ω) * ((if ω.2 = ω'.2 then ctrlCrossOp Y ω.1 ω'.1 else 0) * vs ω')) = A := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    trans (∑ x : Fin 2 × Fin 2 × idx, ∑ y : Fin 2 × Fin 2 × idx,
        star (vf (e.symm (a, x))) *
          (ctrlCrossOp Y (e.symm (a, x)).1 (e.symm (a, y)).1 * vs (e.symm (a, y))))
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      simp only [e, Equiv.coe_fn_symm_mk, ite_mul, zero_mul, mul_ite, mul_zero]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := Fin 2 × idx)]
    simp_rw [Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := idx)]
    simp only [Fin.sum_univ_two, e, Equiv.coe_fn_symm_mk,
      ctrlCrossOp, Matrix.of_apply, Fin.isValue, and_self, true_and, ↓reduceIte, zero_ne_one,
      one_ne_zero, and_false, false_and, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
      zero_add, hs_ne]
    rfl
  rw [hlhs, hrhs]
  have hadd : A + star A = (2 : ℂ) * (A.re : ℂ) := by
    simpa [Complex.star_def, two_mul] using Complex.add_conj A
  rw [hadd, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]

/-- **The two-sided control test** (D6): on the control-Bell input,
`⟨O(Y)⟩ = Re ⟨v_first^{C=0}| Y |v_second^{C=1}⟩` (for any boxes). -/
theorem twoSided (Y : CMatrix (Fin D × (TC.Dat k × Fin 2))) :
    star (final P VA VB (bellInput S)) ⬝ᵥ
        (outRefOp P LA LB (twoSidedOp Y) *ᵥ final P VA VB (bellInput S)) =
      ((star (final P VA VB (basisInput S false)) ⬝ᵥ
        (outRefOp P LA LB (ctrlCrossOp Y) *ᵥ final P VA VB (basisInput S true))).re : ℂ) := by
  let e : OmegaOut P (Ref k) LA LB ≃
      ((Fin 2 × Fin D) × Ref k) × (P.Junk × TC.Env P.L (LA ⊕ LB)) :=
    { toFun := fun ⟨⟨o, z⟩, r, κ⟩ => ((o, r), (z, κ))
      invFun := fun ⟨⟨o, r⟩, ⟨z, κ⟩⟩ => ((o, z), r, κ)
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hrew : ∀ (u w : OmegaOut P (Ref k) LA LB → ℂ) (O : CMatrix ((Fin 2 × Fin D) × Ref k)),
      star u ⬝ᵥ (outRefOp P LA LB O *ᵥ w) =
        ∑ ω, ∑ ω', star (u (e.symm ω)) *
          ((if ω.2 = ω'.2 then O ω.1 ω'.1 else 0) * w (e.symm ω')) := by
    intro u w O
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun ⟨⟨o, r⟩, ⟨z, κ⟩⟩ _ => ?_
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun ⟨⟨o', r'⟩, ⟨z', κ'⟩⟩ _ => ?_
    simp [e, outRefOp_apply]
  rw [hrew, hrew]
  exact twoSided_vec_eq
    (fun ω => final P VA VB (bellInput S) (e.symm ω))
    (fun ω => final P VA VB (basisInput S false) (e.symm ω))
    (fun ω => final P VA VB (basisInput S true) (e.symm ω))
    (fun ⟨i, r⟩ ⟨z, κ⟩ => bellInput_split P VA VB S false ((0, i), z) r κ)
    (fun ⟨i, r⟩ ⟨z, κ⟩ => bellInput_split P VA VB S true ((1, i), z) r κ)
    (fun ⟨i, r⟩ ⟨z, κ⟩ => final_basisInput_of_ne P VA VB S false (by decide) ((0, i), z) r κ)
    (fun ⟨i, r⟩ ⟨z, κ⟩ => final_basisInput_of_ne P VA VB S true (by decide) ((1, i), z) r κ)
    Y

variable {P VA VB}

omit [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB] in
private theorem idealBranch_apply_congr_ref {R R' : Type} [Fintype R] [DecidableEq R]
    [Fintype R'] [DecidableEq R'] {ψ : (Fin 2 × Fin D) × R → ℂ}
    {φ : (Fin 2 × Fin D) × R' → ℂ} {r : R} {r' : R'} (h : ∀ x, ψ (x, r) = φ (x, r'))
    (ab : LA × LB) (x : Fin 2 × Fin D) :
    idealBranch VA VB ψ ab (x, r) = idealBranch VA VB φ ab (x, r') := by
  simp only [idealBranch, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by rw [h (c, i)]

/-- The two-sided control test on the ideal output, branch by branch (LC C26, C27):
`Tr (O(Y) ρ_id(ψ_Bell)) = Re ∑_{ab} ⟨K_{ab} ψ_first, (|0⟩⟨1|_C ⊗ Y) K_{ab} ψ_second⟩`. -/
theorem ideal_twoSided (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (Y : CMatrix (Fin D × (TC.Dat k × Fin 2))) :
    (twoSidedOp Y * idealOut hA hB (bellInput S)).trace =
      ((∑ ab : LA × LB, star (idealBranch VA VB (basisInput S false) ab) ⬝ᵥ
        (ctrlCrossOp Y *ᵥ idealBranch VA VB (basisInput S true) ab)).re : ℂ) := by
  rw [ideal_expect hA hB (bellInput S) (twoSidedOp Y), Complex.re_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ab _ => ?_
  have hrew : ∀ (u w : (Fin 2 × Fin D) × Ref k → ℂ) (O : CMatrix ((Fin 2 × Fin D) × Ref k)),
      star u ⬝ᵥ (O *ᵥ w) =
        ∑ ω : ((Fin 2 × Fin D) × Ref k) × Unit, ∑ ω' : ((Fin 2 × Fin D) × Ref k) × Unit,
          star (u ω.1) * ((if ω.2 = ω'.2 then O ω.1 ω'.1 else 0) * w ω'.1) := by
    intro u w O
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [← (Equiv.prodUnique _ Unit).symm.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← (Equiv.prodUnique _ Unit).symm.sum_comp]
    exact Finset.sum_congr rfl fun y _ => by simp [Equiv.prodUnique]
  rw [hrew, hrew]
  refine twoSided_vec_eq
    (fun ω => idealBranch VA VB (bellInput S) ab ω.1)
    (fun ω => idealBranch VA VB (basisInput S false) ab ω.1)
    (fun ω => idealBranch VA VB (basisInput S true) ab ω.1)
    ?_ ?_ ?_ ?_ Y
  · intro ⟨i, r⟩ _
    have h := idealBranch_apply_congr_ref (VA := VA) (VB := VB)
      (ψ := bellInput S) (φ := (Real.sqrt 2 : ℂ)⁻¹ • basisInput S false)
      (r := (0, r)) (r' := (0, r))
      (fun ⟨C, j⟩ => by simp [bellInput, basisInput, orderCtrl]) ab (0, i)
    simpa [idealBranch, Matrix.mulVec_smul] using h
  · intro ⟨i, r⟩ _
    have h := idealBranch_apply_congr_ref (VA := VA) (VB := VB)
      (ψ := bellInput S) (φ := (Real.sqrt 2 : ℂ)⁻¹ • basisInput S true)
      (r := (1, r)) (r' := (0, r))
      (fun ⟨C, j⟩ => by simp [bellInput, basisInput, orderCtrl]) ab (1, i)
    simpa [idealBranch, Matrix.mulVec_smul] using h
  · intro ⟨i, r⟩ _
    have h := idealBranch_apply_congr_ref (VA := VA) (VB := VB)
      (ψ := basisInput S false) (φ := (0 : (Fin 2 × Fin D) × Ref k → ℂ))
      (r := (1, r)) (r' := (1, r))
      (fun x => by simp [basisInput]) ab (0, i)
    simpa [idealBranch] using h
  · intro ⟨i, r⟩ _
    have h := idealBranch_apply_congr_ref (VA := VA) (VB := VB)
      (ψ := basisInput S true) (φ := (0 : (Fin 2 × Fin D) × Ref k → ℂ))
      (r := (1, r)) (r' := (1, r))
      (fun x => by simp [basisInput]) ab (1, i)
    simpa [idealBranch] using h

/-- **C21.3 for the two-sided test** (C27): the circuit value
`Re ⟨v_first^{C=0}| Y |v_second^{C=1}⟩` is within `2 ‖Y‖ ε` of the ideal value. -/
theorem twoSided_close [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) (hA : VAᴴ * VA = 1)
    (hB : VBᴴ * VB = 1) (Y : CMatrix (Fin D × (TC.Dat k × Fin 2))) :
    |(star (final P VA VB (basisInput S false)) ⬝ᵥ
          (outRefOp P LA LB (ctrlCrossOp Y) *ᵥ final P VA VB (basisInput S true))).re -
        (twoSidedOp Y * idealOut hA hB (bellInput S)).trace.re| ≤ 2 * ‖Y‖ * ε := by
  have h := observable_test hP (refEmb S) hA hB (bellInput_norm S) (twoSidedOp Y)
  have hts := congr_arg Complex.re (twoSided P VA VB S Y)
  rw [Complex.ofReal_re] at hts
  rw [← hts, ← norm_twoSidedOp Y]
  exact h

/-- **C7** (`sec:causal`: "the ideal probability of observing `-1` is zero, so `‖w_-‖ ≤ √ε`"): for
the order `π`, a unitary correction `C` on output ⊗ reference whose corrected ideal output has no
`-1` component of `X_h X_{h'}`, the `-1` part `P_- w` of the corrected purified output
`w = (C ⊗ 1)ᴴ v_π` satisfies `‖P_- w‖² ≤ ε`. -/
theorem minus_part_le [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) (π : Bool) (hA : VAᴴ * VA = 1)
    (hB : VBᴴ * VB = 1) (C : CMatrix ((Fin 2 × Fin D) × Ref k))
    (hC : C ∈ Matrix.unitaryGroup ((Fin 2 × Fin D) × Ref k) ℂ)
    (hid : (C * ((2⁻¹ : ℂ) • (1 - parityX S)) * Cᴴ * idealOut hA hB (basisInput S π)).trace = 0) :
    ∑ ω, ‖(((2⁻¹ : ℂ) • (1 - outRefOp P LA LB (parityX S))) *ᵥ
        ((outRefOp P LA LB C)ᴴ *ᵥ final P VA VB (basisInput S π))) ω‖ ^ 2 ≤ ε :=
  minus_part_le_gen hP (refEmb S) hA hB (basisInput_norm S π) C (parityX S) hC
    (parityX_isHermitian S) (parityX_mul_self S) hid

/-- **C21.3 for the two-sided test (pointwise)**: same as `twoSided_close` from the single-pair
error bound `P.error (krausOf VA) (krausOf VB) ≤ ε`. -/
theorem twoSided_close_of_error [NeZero D] {ε : ℝ} (hA : VAᴴ * VA = 1)
    (hB : VBᴴ * VB = 1)
    (hP : P.error (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
      (TC.krausOf_complete hB) ≤ ε)
    (Y : CMatrix (Fin D × (TC.Dat k × Fin 2))) :
    |(star (final P VA VB (basisInput S false)) ⬝ᵥ
          (outRefOp P LA LB (ctrlCrossOp Y) *ᵥ final P VA VB (basisInput S true))).re -
        (twoSidedOp Y * idealOut hA hB (bellInput S)).trace.re| ≤ 2 * ‖Y‖ * ε := by
  have h := observable_test_of_error (refEmb S) hA hB hP (bellInput_norm S) (twoSidedOp Y)
  have hts := congr_arg Complex.re (twoSided P VA VB S Y)
  rw [Complex.ofReal_re] at hts
  rw [← hts, ← norm_twoSidedOp Y]
  exact h

/-- **C7 (pointwise)**: same as `minus_part_le` from the single-pair error bound
`P.error (krausOf VA) (krausOf VB) ≤ ε`. -/
theorem minus_part_le_of_error [NeZero D] {ε : ℝ} (π : Bool) (hA : VAᴴ * VA = 1)
    (hB : VBᴴ * VB = 1)
    (hP : P.error (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
      (TC.krausOf_complete hB) ≤ ε)
    (C : CMatrix ((Fin 2 × Fin D) × Ref k))
    (hC : C ∈ Matrix.unitaryGroup ((Fin 2 × Fin D) × Ref k) ℂ)
    (hid : (C * ((2⁻¹ : ℂ) • (1 - parityX S)) * Cᴴ * idealOut hA hB (basisInput S π)).trace = 0) :
    ∑ ω, ‖(((2⁻¹ : ℂ) • (1 - outRefOp P LA LB (parityX S))) *ᵥ
        ((outRefOp P LA LB C)ᴴ *ᵥ final P VA VB (basisInput S π))) ω‖ ^ 2 ≤ ε :=
  minus_part_le_gen_of_error (refEmb S) hA hB hP (basisInput_norm S π) C (parityX S) hC
    (parityX_isHermitian S) (parityX_mul_self S) hid

end LCTests

end

end Indefinite.LC
