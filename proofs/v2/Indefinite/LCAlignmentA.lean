import Indefinite.LCFamily2

/-!
# Corrections, `Swap_FR` and the alignment projector test (`LCAlignmentA`)

First part of `LCAlignment` (LC C34, C35; LApp `[H2]`), split off by the size rule of
Tier C outline 3.2.  It contains the corrections `C_π` of the regime-2 family (LC D7),
the operators on output ⊗ reference used by the alignment (`Π`, `Π^C_c Π`, the control shift
`|0⟩⟨1|_C`, `S = Swap_{FR}`), the record states of Figure `records`, and the projector test with
`χ` (FL-16) in a generic form: for any pair of boxes and any unitary corrections whose ideal
branches align, the circuit outputs align up to `2(2-p)ε` (`alignment_sq_gen`).  `LCAlignment`
imports this file and adds the ideal records of the regime-2 family (C34) and the alignment
bound `eq:alignment` (C35).

**Paper.**  Appendix B (`sections/force.tex`), `sec:follow`, after eq. `(rotations)`: "Undo `V_h`
or `U_h` on return", and for `S = Swap_{FR}` the wiring of Figure `records` gives
`eq:alignment`; the proof uses a control Bell input, the control reference `c` makes the
corrections and applies `S` in order second, and on path 0 the ideal state of `c` is
proportional to `√(1-p)|0⟩ + |1⟩`, so projecting `c` on the orthogonal direction has ideal
probability zero.  Figure `records` (`sections/lower.tex`, `figures/records`): the Bell pairs left
by the two orders.

**Plan.**  Tier C outline Part 5.3, row `LCAlignment` ("projector test with `χ`
(FL-16)"), 3.2 (split rule).  lower-bound outline: D6 (control-Bell input, reference
`(c, R, h')`), D7 (corrections `C_π`, `w_π = C_πᴴ v_π`), D9 (the flow formula
`C_π(φ_z θ) = C_π(θ)(Π^C_π Π e^{iz Z_h K_F} + 1 - Π^C_π Π)`), C34, C35 (statements in 1.G,
proofs in 2.D), FL-16, FL-18, §5.4 entry `LCAlignment`.  lower-bound appendix outline `[H2]`.
Consumer: `LCOrders` (C43: `swapFR`, the alignment; C45: `alignCorr_uFlow2`,
`hasDerivAt_alignCorr_uFlow2` for the `U`-test in order second).

## Conventions

* Output ⊗ reference is `(Fin 2 × Fin D) × Ref k`: the control `C`, the target level, then the
  reference `(c, R, h')` of `LCErrorTests`.  The order `π : Bool` is `false` = first (control `0`)
  and `true` = second (control `1`), `orderCtrl π`.
* Corrections (D7, FL-18): `alignRot S x R = ∑_h |x, h⟩⟨x, h| ⊗ R_h` (path `x`, controlled by
  `h`); `alignCorrTarget S false θ` undoes `V` on path 0 and `W` on path `⊥`,
  `alignCorrTarget S true θ` undoes `U` on path 0 (the identity elsewhere);
  `alignAtCtrl c T = |c⟩⟨c|_C ⊗ T + (1 - |c⟩⟨c|_C) ⊗ 1`; `alignCorrOut S π θ` is the correction
  on control ⊗ target and `alignCorr S π θ = alignCorrOut S π θ ⊗ 1_{Ref}`.  The corrected
  output is `(outRefOp P LA LB (alignCorr S π θ))ᴴ *ᵥ v_π` (`LCAlignment.alignW`; it is
  `ResponseSetting.w` for `C θ = outRefOp P LA LB (alignCorr S π θ)`).
* `swapFR S` is the permutation matrix of the involution `swapFRFun S`,
  `((C, i), (c, R, h')) ↦ ((C, i[data := R]), (c, data i, h'))` (the identity on the unused
  levels): it exchanges the data `F` of the target with the data reference `R`, on every path.
  `swapFR S *ᵥ v = v ∘ swapFRFun S` (`swapFR_mulVec`).
* `alignFirst S = Π^C_0 Π` and `alignSecond S = |0⟩⟨1|_C · S · Π` (`Π = Π_0` on the target):
  the plan's `Π w_first` and `Π S w_second` "at the correct control with the control dropped"
  (C35).
* Records (Figure `records`): `alignRecord S C e F r = |C⟩_C ⊗ 2^{-1/2} ∑_{h'} |0, h' + e, F⟩ ⊗
  |0⟩_c |r⟩_R |h'⟩`, a unit vector; `alignRecAmp k = (2n)^{-1} n^{-1/2}` is the amplitude of a
  record in an ideal branch (`n = 2^k`).

## Main statements

* `alignCorrTarget_mem_unitaryGroup`, `alignCorrOut_mem_unitaryGroup`,
  `alignCorr_mem_unitaryGroup`, `continuous_alignCorr`; `alignZh_isHermitian`, `alignZh_mul_self`,
  `alignZh_mul_refOp`, `alignGen_mul_refOp`, `alignZh_mul_refZh'`; the invariances
  `alignCorr_true_vFlow2`, `alignCorr_true_wFlow2`, `alignCorr_false_uFlow2`,
  `alignCorr_gFlow2`; the flow formula `alignCorr_uFlow2` and the derivative
  `hasDerivAt_alignCorr_uFlow2` (D9: `∂_U C_second = C_second (i Z_h K)` with
  `K = alignGen S true L = Π^C_1 Π_0 ⊗ L_F`, the form of `ResponseSetting.hasDerivAt_C`).
* `swapFR` and the alignment partial isometries: `swapFRFun_involutive`, `swapFR_mulVec`,
  `swapFR_mul_self`, `swapFR_isHermitian`, `swapFR_mem_unitaryGroup`, `swapFR_mul_parityX`,
  `swapFR_mul_parityZ`, `swapFR_mul_alignPathProj` (C43.1: `S` commutes with `Σ` and `Π`,
  `S² = 1`), `alignCtrlPathProj_isHermitian`, `alignCtrlPathProj_mul_self`,
  `alignCtrlPathProj_mul_parityZ`, `alignSecond_mul_alignCtrlPathProj`,
  `alignFirst_mul_alignSecond`, `alignSecond_mul_conjTranspose`,
  `conjTranspose_alignSecond_mul`, `alignSecond_mul_parityZ`.
* Records: `alignRecord_norm`, `alignCtrlPathProj_mulVec_alignRecord`,
  `swapFR_mulVec_alignRecord`, `alignSecond_mulVec_alignRecord`,
  `parityX_mulVec_alignRecord` (C34(b): `X_h X_{h'} = +1`), `parityZ_mulVec_alignRecord`
  (C34(b): `Σ = (-1)^e`, i.e. `Σ = xy` for `e = f_A + f_B`).
* `LCAlignmentAux`: `χ` (`chiVec`), the projector `Q = R_corrᴴ (Π^C_0 Π ⊗ |χ⟩⟨χ|_c) R_corr`
  (`alignProj`) and its properties (C35 proof, steps 1-4).
* **`alignment_sq_gen`** (C35, generic): `∑ ‖Π^C_0 Π w_first - √(1-p) |0⟩⟨1|_C S Π w_second‖² ≤
  2(2-p)ε` for corrections `T_π ⊗ 1` whose ideal branches satisfy the alignment identity.

## Deviations

* No upstream module defines the regime-2 corrections, `Π` or `Swap_{FR}`, so they are defined
  here, with the prefix `align` (to avoid clashes in `LCOrders`, which also imports
  `LCWeights`); `swapFR` keeps the plan's name.  If `LCWeights` defines its own corrections,
  `LCOrders` relates them to `alignCorr` (both are `T ⊗ 1` on output ⊗ reference).
* "Taken at the correct control with the control dropped" (C35) is the operator
  `alignCtrlShift = |0⟩⟨1|_C` in `alignSecond`, so both sides live in the same space.
* The flow formula and the derivative of the correction are stated for the `U`-variation in
  order second only (the one consumer, C45); `alignCorr` does not depend on `G`, `alignCorr S
  true` not on `V, W`, `alignCorr S false` not on `U` (`rfl`).
* The projector test is stated generically (`alignment_sq_gen`, any isometries `VA`, `VB`);
  its ideal input is the per-branch identity `hid` (proved for the regime-2 family in
  `LCAlignment.ideal_align`).

## Proof route

* Operators: entrywise, with `TC.Sectors.lvl_or_unusedLvl`, `TC.Sectors.coreOp_apply_lvl_lvl`,
  `TC.Sectors.pathProj_apply`, `Matrix.kroneckerMap_apply`, `Matrix.single_apply`; products of
  `alignRot` by `TC.Sectors.coreOp_mul_coreOp` and `Matrix.single_mul_single_same` /
  `Matrix.single_mul_single_of_ne`; `alignRot S x R * S.pathProj x = alignRot S x R`.
  Unitarity: `alignCorrTarget` is block diagonal (path 0, path `⊥`, the rest) with unitary
  blocks (`conjTranspose_gate2_mul`, `gate2_mul_conjTranspose`,
  `TC.Sectors.pathProj_three_add_unusedProj`); `alignAtCtrl c T` is unitary for unitary `T`;
  `alignCorr` by `Matrix.mul_kronecker_mul`, `Matrix.conjTranspose_kronecker`.
* Flows: `uFlow2_apply`, `rightFlow_get` (`gate2 (rightFlow … z P) h = gate2 P h *
  pexp (pauli L) (flowSign h * z)`), `alignRot` is multiplicative in `R`, and
  `alignAtCtrl c T * alignAtCtrl c T' = alignAtCtrl c (T * T')`.  Derivative: entrywise from
  `alignCorr_uFlow2`, `hasDerivAt_pexp_apply_zero` (chain rule with `t ↦ flowSign h * t`), and
  `S.Zh * S.coreOp (single 0 0 1) (single h h 1) A = flowSign h • …`
  (`TC.Sectors.qubitOp_mul_coreOp`); `continuous_alignCorr` by `continuous_pair_get`.
* `swapFR`: everything through `swapFR_mulVec` and `swapFRFun_involutive`; `swapFRFun`
  preserves `C`, `c`, `h'`, the path and the qubit (`TC.Sectors.path_setData`,
  `TC.Sectors.qubit_setData`), which gives the commutations.
* Records: `alignRecord` has the two nonzero entries `h' ∈ {0, 1}`; `swapFR_mulVec` with
  `TC.Sectors.setData_lvl`, `TC.Sectors.data_lvl`; `parityX`, `parityZ` act on `h` and `h'`
  (`refQubitOp`); `flowSign (h' + e) * flowSign h' = flowSign e`.
* `LCAlignmentAux`, C35 steps 1-4.  `R_corr = (T₁ ⊗ 1)ᴴ Π_{c=0} + X_C S (T₂ ⊗ 1)ᴴ Π_{c=1}`
  is unitary (each block preserves the reference `c`); `Q = R_corrᴴ (Π^C_0 Π ⊗ |χ⟩⟨χ|_c) R_corr`
  is a projector because `‖χ‖ = 1` for `p ≤ 1`.  Ideal value (`ideal_alignProj`):
  `ideal_expect`; the block `c` of `(K_{ab} ⊗ 1) ψ_Bell` is `2^{-1/2} (K_{ab} ⊗ 1) ψ_π` at
  `c = 0` (as `bellInput_split`); `alignFirst * X_C * S = alignSecond`
  (`alignFirst_mul_ctrlFlip_mul_swapFR`), so `Q`'s vector is `χ_0 a + χ_1 b` with
  `a = √(1-p) b` by `hid`, and `χ_0 √(1-p) + χ_1 = 0`.  Circuit (`norm_alignProj_final`):
  `outRefOp_mul`, `outRefOp_conjTranspose`, `R_corr` unitary, `bellInput_split`,
  `final_basisInput_of_ne` (the outputs live on `c = 0`), `∑_c |χ_c|² = 1`,
  `|χ_0|² = (2-p)⁻¹`.
* `alignment_sq_gen`: `projector_test_norm` with `refEmb S`, `bellInput_norm` and the lemmas
  above (done).

Private helpers go in the namespace `Indefinite.LC.LCAlignmentAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LC

noncomputable section

/-! ### The corrections `C_π` (D7) -/

section Corrections

variable {k D : ℕ}

/-- The rotation `∑_h |x, h⟩⟨x, h| ⊗ R_h` on path `x`, controlled by the qubit `h` (zero on the
other paths and on the unused levels). -/
def alignRot (S : TC.Sectors k D) (x : TC.Path) (R : Fin 2 → CMatrix (TC.Dat k)) :
    CMatrix (Fin D) :=
  ∑ h : Fin 2, S.coreOp (Matrix.single x x 1) (Matrix.single h h 1) (R h)

/-- The target part of the correction `C_π` (D7, FL-18): in order first (`false`) it undoes `V`
on path 0 and `W` on path `⊥`, in order second (`true`) it undoes `U` on path 0; it is the
identity on the other paths and on the unused levels.  (`C_π` acts as `C_πᴴ` on the output, so
`C_π` itself applies the rotation: `w = C_πᴴ v`.) -/
def alignCorrTarget (S : TC.Sectors k D) (π : Bool) (θ : Theta2 k) : CMatrix (Fin D) :=
  match π with
  | false => alignRot S .zero (gate2 θ.V) + alignRot S .bot (gate2 θ.W) +
      (1 - S.pathProj .zero - S.pathProj .bot)
  | true => alignRot S .zero (gate2 θ.U) + (1 - S.pathProj .zero)

/-- `T` on the control value `c`, the identity on the other control value:
`|c⟩⟨c|_C ⊗ T + (1 - |c⟩⟨c|_C) ⊗ 1`. -/
def alignAtCtrl (c : Fin 2) (T : CMatrix (Fin D)) : CMatrix (Fin 2 × Fin D) :=
  (Matrix.single c c 1 : CMatrix (Fin 2)) ⊗ₖ T +
    (1 - Matrix.single c c 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))

/-- The correction `C_π` on control ⊗ target (D7): `Π^C_π ⊗ T_π + (1 - Π^C_π) ⊗ 1` with the
target part `T_π = alignCorrTarget S π θ`. -/
def alignCorrOut (S : TC.Sectors k D) (π : Bool) (θ : Theta2 k) : CMatrix (Fin 2 × Fin D) :=
  alignAtCtrl (orderCtrl π) (alignCorrTarget S π θ)

/-- **The correction `C_π`** (D7) on output ⊗ reference: `alignCorrOut S π θ ⊗ 1_{Ref}`.
It is unitary (`alignCorr_mem_unitaryGroup`). -/
def alignCorr (S : TC.Sectors k D) (π : Bool) (θ : Theta2 k) :
    CMatrix ((Fin 2 × Fin D) × Ref k) :=
  alignCorrOut S π θ ⊗ₖ (1 : CMatrix (Ref k))

/-- `Z_h` on output ⊗ reference (`S.Zh` on the target). -/
def alignZh (S : TC.Sectors k D) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  ((1 : CMatrix (Fin 2)) ⊗ₖ S.Zh) ⊗ₖ (1 : CMatrix (Ref k))

/-- The generator `K = Π^C_π Π_0 ⊗ L_F` of the correction `C_π` along the variation of its path-0
rotation by the Pauli `L` (D9): `∂ C_π = C_π (i Z_h K)`. -/
def alignGen (S : TC.Sectors k D) (π : Bool) (L : PIdx k) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  ((Matrix.single (orderCtrl π) (orderCtrl π) 1 : CMatrix (Fin 2)) ⊗ₖ
    alignRot S .zero (fun _ => pauli L)) ⊗ₖ (1 : CMatrix (Ref k))

namespace LCAlignmentAux

private theorem alignRot_mul_alignRot {k D : ℕ} (S : TC.Sectors k D) (x : TC.Path)
    (R R' : Fin 2 → CMatrix (TC.Dat k)) :
    alignRot S x R * alignRot S x R' = alignRot S x (fun h => R h * R' h) := by
  simp only [alignRot, Fin.sum_univ_two, add_mul, mul_add, TC.Sectors.coreOp_mul_coreOp,
    Matrix.single_mul_single_same, mul_one]
  rw [Matrix.single_mul_single_of_ne (1 : ℂ) (0 : Fin 2) 0 1 (by decide),
    Matrix.single_mul_single_of_ne (1 : ℂ) (1 : Fin 2) 1 0 (by decide)]
  simp only [TC.Sectors.coreOp_zero_mid, add_zero, zero_add]

private theorem alignRot_mul_alignRot_of_ne {k D : ℕ} (S : TC.Sectors k D) {x y : TC.Path}
    (hxy : x ≠ y) (R R' : Fin 2 → CMatrix (TC.Dat k)) :
    alignRot S x R * alignRot S y R' = 0 := by
  simp only [alignRot, Finset.sum_mul, Finset.mul_sum, TC.Sectors.coreOp_mul_coreOp]
  refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun h' _ => ?_
  rw [Matrix.single_mul_single_of_ne (1 : ℂ) x x y hxy, TC.Sectors.coreOp_zero_left]

private theorem conjTranspose_alignRot {k D : ℕ} (S : TC.Sectors k D) (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) :
    (alignRot S x R)ᴴ = alignRot S x (fun h => (R h)ᴴ) := by
  simp only [alignRot, Matrix.conjTranspose_sum, TC.Sectors.conjTranspose_coreOp,
    Matrix.conjTranspose_single, star_one]

private theorem single_zero_add_single_one :
    (Matrix.single (0 : Fin 2) 0 (1 : ℂ) : CMatrix (Fin 2)) + Matrix.single 1 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem alignRot_one {k D : ℕ} (S : TC.Sectors k D) (x : TC.Path) :
    alignRot S x (fun _ => 1) = S.pathProj x := by
  simp only [alignRot, Fin.sum_univ_two, ← TC.Sectors.coreOp_add_mid, single_zero_add_single_one,
    TC.Sectors.pathProj]

private theorem alignRot_mul_pathProj_self {k D : ℕ} (S : TC.Sectors k D) (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) : alignRot S x R * S.pathProj x = alignRot S x R := by
  rw [← alignRot_one S x, alignRot_mul_alignRot]
  simp only [Matrix.mul_one]

private theorem pathProj_mul_alignRot_self {k D : ℕ} (S : TC.Sectors k D) (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) : S.pathProj x * alignRot S x R = alignRot S x R := by
  rw [← alignRot_one S x, alignRot_mul_alignRot]
  simp only [Matrix.one_mul]

private theorem alignRot_mul_pathProj_of_ne {k D : ℕ} (S : TC.Sectors k D) {x y : TC.Path}
    (hxy : x ≠ y) (R : Fin 2 → CMatrix (TC.Dat k)) : alignRot S x R * S.pathProj y = 0 := by
  rw [← alignRot_one S y]
  exact alignRot_mul_alignRot_of_ne S hxy R _

private theorem pathProj_mul_alignRot_of_ne {k D : ℕ} (S : TC.Sectors k D) {x y : TC.Path}
    (hxy : x ≠ y) (R : Fin 2 → CMatrix (TC.Dat k)) : S.pathProj x * alignRot S y R = 0 := by
  rw [← alignRot_one S x]
  exact alignRot_mul_alignRot_of_ne S hxy _ R

private theorem alignRot_mul_unusedProj {k D : ℕ} (S : TC.Sectors k D) (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) : alignRot S x R * S.unusedProj = 0 := by
  simp only [alignRot, Finset.sum_mul, TC.Sectors.coreOp_mul_unusedProj, Finset.sum_const_zero]

private theorem unusedProj_mul_alignRot {k D : ℕ} (S : TC.Sectors k D) (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) : S.unusedProj * alignRot S x R = 0 := by
  simp only [alignRot, Finset.mul_sum, TC.Sectors.unusedProj_mul_coreOp, Finset.sum_const_zero]

private theorem single_mul_pauliZ_comm (h : Fin 2) :
    Matrix.single h h (1 : ℂ) * !![1, 0; 0, -1] = !![1, 0; 0, -1] * Matrix.single h h (1 : ℂ) := by
  ext i j
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.single_apply]

private theorem pauliZ_mul_single (h : Fin 2) :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single h h (1 : ℂ) =
      (flowSign h : ℂ) • Matrix.single h h (1 : ℂ) := by
  ext i j
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.single_apply, flowSign]

private theorem alignRot_mul_Zh {k D : ℕ} (S : TC.Sectors k D) (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) : alignRot S x R * S.Zh = S.Zh * alignRot S x R := by
  simp only [alignRot, TC.Sectors.Zh, Finset.sum_mul, Finset.mul_sum,
    TC.Sectors.coreOp_mul_qubitOp, TC.Sectors.qubitOp_mul_coreOp, single_mul_pauliZ_comm]

private theorem Zh_mul_alignRot {k D : ℕ} (S : TC.Sectors k D) (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) :
    S.Zh * alignRot S x R = alignRot S x (fun h => (flowSign h : ℂ) • R h) := by
  simp only [alignRot, TC.Sectors.Zh, Finset.mul_sum, TC.Sectors.qubitOp_mul_coreOp,
    pauliZ_mul_single, TC.Sectors.coreOp_smul_mid, TC.Sectors.coreOp_smul_right]

private theorem single_self_conjTranspose (c : Fin 2) :
    (Matrix.single c c (1 : ℂ))ᴴ = Matrix.single c c 1 := by
  rw [Matrix.conjTranspose_single, star_one]

private theorem alignAtCtrl_conjTranspose {D : ℕ} (c : Fin 2) (T : CMatrix (Fin D)) :
    (alignAtCtrl c T)ᴴ = alignAtCtrl c Tᴴ := by
  simp only [alignAtCtrl, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, single_self_conjTranspose]

private theorem alignAtCtrl_mul {D : ℕ} (c : Fin 2) (T T' : CMatrix (Fin D)) :
    alignAtCtrl c T * alignAtCtrl c T' = alignAtCtrl c (T * T') := by
  have h1 : (Matrix.single c c (1 : ℂ)) * (1 - Matrix.single c c 1) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.single_mul_single_same, mul_one, sub_self]
  have h2 : (1 - Matrix.single c c (1 : ℂ)) * Matrix.single c c 1 = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.single_mul_single_same, mul_one, sub_self]
  have h3 : (1 - Matrix.single c c (1 : ℂ)) * (1 - Matrix.single c c 1) =
      1 - Matrix.single c c 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, h1, sub_zero]
  simp only [alignAtCtrl, add_mul, mul_add, ← Matrix.mul_kronecker_mul,
    Matrix.single_mul_single_same, mul_one, Matrix.one_mul, h1, h2, h3, Matrix.zero_kronecker,
    add_zero, zero_add]

private theorem alignAtCtrl_one {D : ℕ} (c : Fin 2) :
    alignAtCtrl c (1 : CMatrix (Fin D)) = 1 := by
  rw [alignAtCtrl, ← Matrix.add_kronecker, add_sub_cancel, Matrix.one_kronecker_one]

private theorem hasDerivAt_matrix_mul_const_left {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℂ) (B : ℝ → Matrix β γ ℂ) (B' : Matrix β γ ℂ) (t : ℝ)
    (hB : ∀ j l, HasDerivAt (fun s => B s j l) (B' j l) t) (i : α) (l : γ) :
    HasDerivAt (fun s => (A * B s) i l) ((A * B') i l) t := by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun j _ => (hB j l).const_mul (A i j)

private theorem hasDerivAt_kronecker_const_right {α β : Type*} [DecidableEq β]
    (A : ℝ → Matrix α α ℂ) (A' : Matrix α α ℂ) (B : Matrix β β ℂ) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t) (i j : α × β) :
    HasDerivAt (fun s => (A s ⊗ₖ B) i j) ((A' ⊗ₖ B) i j) t := by
  simp only [Matrix.kroneckerMap_apply]
  exact (hA i.1 j.1).mul_const (B i.2 j.2)

private theorem hasDerivAt_coreOp_right {k D : ℕ} (S : TC.Sectors k D)
    (P : Matrix TC.Path TC.Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (A : ℝ → CMatrix (TC.Dat k)) (A' : CMatrix (TC.Dat k)) (t : ℝ)
    (hA : ∀ u v, HasDerivAt (fun s => A s u v) (A' u v) t) (i j : Fin D) :
    HasDerivAt (fun s => S.coreOp P Q (A s) i j) (S.coreOp P Q A' i j) t := by
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl j with ⟨x', h', u', rfl⟩ | ⟨b, rfl⟩
  · simp only [TC.Sectors.coreOp_apply_lvl_lvl]
    exact ((hA u u').const_mul (Q h h')).const_mul (P x x')
  all_goals
    simp only [TC.Sectors.coreOp_apply_unusedLvl_right, TC.Sectors.coreOp_apply_unusedLvl_left]
    exact hasDerivAt_const t 0

end LCAlignmentAux

theorem alignCorrTarget_mem_unitaryGroup (S : TC.Sectors k D) (π : Bool) (θ : Theta2 k) :
    alignCorrTarget S π θ ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  cases π with
  | false =>
    have hrest : (1 : CMatrix (Fin D)) - S.pathProj .zero - S.pathProj .bot =
        S.pathProj .one + S.unusedProj := by
      have hc := S.pathProj_three_add_unusedProj
      rw [← hc]
      abel
    have hT : alignCorrTarget S false θ =
        alignRot S .zero (gate2 θ.V) + alignRot S .bot (gate2 θ.W) +
          S.pathProj .one + S.unusedProj := by
      simp only [alignCorrTarget, hrest, add_assoc]
    rw [hT]
    simp only [Matrix.conjTranspose_add, LCAlignmentAux.conjTranspose_alignRot,
      TC.Sectors.conjTranspose_pathProj, TC.Sectors.conjTranspose_unusedProj,
      add_mul, mul_add, LCAlignmentAux.alignRot_mul_alignRot,
      LCAlignmentAux.alignRot_mul_alignRot_of_ne S (show TC.Path.zero ≠ .bot by decide),
      LCAlignmentAux.alignRot_mul_alignRot_of_ne S (show TC.Path.bot ≠ .zero by decide),
      LCAlignmentAux.alignRot_mul_pathProj_of_ne S (show TC.Path.zero ≠ .one by decide),
      LCAlignmentAux.alignRot_mul_pathProj_of_ne S (show TC.Path.bot ≠ .one by decide),
      LCAlignmentAux.pathProj_mul_alignRot_of_ne S (show TC.Path.one ≠ .zero by decide),
      LCAlignmentAux.pathProj_mul_alignRot_of_ne S (show TC.Path.one ≠ .bot by decide),
      LCAlignmentAux.alignRot_mul_unusedProj, LCAlignmentAux.unusedProj_mul_alignRot,
      TC.Sectors.pathProj_mul_pathProj_self, TC.Sectors.pathProj_mul_unusedProj,
      TC.Sectors.unusedProj_mul_pathProj, TC.Sectors.unusedProj_mul_unusedProj,
      conjTranspose_gate2_mul, LCAlignmentAux.alignRot_one, add_zero, zero_add]
    have hc := S.pathProj_three_add_unusedProj
    rw [← hc]
    abel
  | true =>
    have hrest : (1 : CMatrix (Fin D)) - S.pathProj .zero =
        S.pathProj .one + S.pathProj .bot + S.unusedProj := by
      have hc := S.pathProj_three_add_unusedProj
      rw [← hc]
      abel
    have hT : alignCorrTarget S true θ =
        alignRot S .zero (gate2 θ.U) + (S.pathProj .one + S.pathProj .bot + S.unusedProj) := by
      simp only [alignCorrTarget, hrest]
    rw [hT]
    have hsub : (S.pathProj .one + S.pathProj .bot + S.unusedProj) *
        (S.pathProj .one + S.pathProj .bot + S.unusedProj) =
        S.pathProj .one + S.pathProj .bot + S.unusedProj := by
      simp only [add_mul, mul_add, TC.Sectors.pathProj_mul_pathProj_self,
        TC.Sectors.pathProj_mul_pathProj_of_ne S (show TC.Path.one ≠ .bot by decide),
        TC.Sectors.pathProj_mul_pathProj_of_ne S (show TC.Path.bot ≠ .one by decide),
        TC.Sectors.pathProj_mul_unusedProj, TC.Sectors.unusedProj_mul_pathProj,
        TC.Sectors.unusedProj_mul_unusedProj, add_zero, zero_add]
    have hzr : alignRot S .zero (fun h => (gate2 θ.U h)ᴴ) *
        (S.pathProj .one + S.pathProj .bot + S.unusedProj) = 0 := by
      simp only [mul_add,
        LCAlignmentAux.alignRot_mul_pathProj_of_ne S (show TC.Path.zero ≠ .one by decide),
        LCAlignmentAux.alignRot_mul_pathProj_of_ne S (show TC.Path.zero ≠ .bot by decide),
        LCAlignmentAux.alignRot_mul_unusedProj, add_zero]
    have hrz : (S.pathProj .one + S.pathProj .bot + S.unusedProj) *
        alignRot S .zero (gate2 θ.U) = 0 := by
      simp only [add_mul,
        LCAlignmentAux.pathProj_mul_alignRot_of_ne S (show TC.Path.one ≠ .zero by decide),
        LCAlignmentAux.pathProj_mul_alignRot_of_ne S (show TC.Path.bot ≠ .zero by decide),
        LCAlignmentAux.unusedProj_mul_alignRot, add_zero]
    have hrH : (S.pathProj .one + S.pathProj .bot + S.unusedProj)ᴴ =
        S.pathProj .one + S.pathProj .bot + S.unusedProj := by
      simp only [Matrix.conjTranspose_add, TC.Sectors.conjTranspose_pathProj,
        TC.Sectors.conjTranspose_unusedProj]
    set Rest : CMatrix (Fin D) := S.pathProj .one + S.pathProj .bot + S.unusedProj
    calc (alignRot S .zero (gate2 θ.U) + Rest)ᴴ * (alignRot S .zero (gate2 θ.U) + Rest)
        = (alignRot S .zero (fun h => (gate2 θ.U h)ᴴ) * alignRot S .zero (gate2 θ.U)) +
            (alignRot S .zero (fun h => (gate2 θ.U h)ᴴ) * Rest) +
            (Rest * alignRot S .zero (gate2 θ.U)) + Rest * Rest := by
          rw [Matrix.conjTranspose_add, LCAlignmentAux.conjTranspose_alignRot, hrH]
          noncomm_ring
      _ = S.pathProj .zero + Rest := by
          rw [LCAlignmentAux.alignRot_mul_alignRot]
          simp only [conjTranspose_gate2_mul]
          rw [LCAlignmentAux.alignRot_one, hzr, hrz, hsub, add_zero, add_zero]
      _ = 1 := by rw [← hrest, add_sub_cancel]

theorem alignCorrOut_mem_unitaryGroup (S : TC.Sectors k D) (π : Bool) (θ : Theta2 k) :
    alignCorrOut S π θ ∈ Matrix.unitaryGroup (Fin 2 × Fin D) ℂ := by
  have h1 := Matrix.mem_unitaryGroup_iff'.mp (alignCorrTarget_mem_unitaryGroup S π θ)
  rw [Matrix.star_eq_conjTranspose] at h1
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, alignCorrOut,
    LCAlignmentAux.alignAtCtrl_conjTranspose, LCAlignmentAux.alignAtCtrl_mul, h1,
    LCAlignmentAux.alignAtCtrl_one]

/-- `C_π` is unitary (D7). -/
theorem alignCorr_mem_unitaryGroup (S : TC.Sectors k D) (π : Bool) (θ : Theta2 k) :
    alignCorr S π θ ∈ Matrix.unitaryGroup ((Fin 2 × Fin D) × Ref k) ℂ := by
  have h1 := Matrix.mem_unitaryGroup_iff'.mp (alignCorrOut_mem_unitaryGroup S π θ)
  rw [Matrix.star_eq_conjTranspose] at h1
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, alignCorr,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, h1,
    Matrix.one_mul, Matrix.one_kronecker_one]

theorem continuous_alignCorr (S : TC.Sectors k D) (π : Bool) : Continuous (alignCorr S π) := by
  have hgate : ∀ (f : Theta2 k → Pair (Bits k)) (h : Fin 2), Continuous f →
      Continuous (fun θ => gate2 (f θ) h) := fun f h hf =>
    continuous_subtype_val.comp ((continuous_pair_get h).comp hf)
  have hcore : ∀ (P : Matrix TC.Path TC.Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
      (A : Theta2 k → CMatrix (TC.Dat k)), Continuous A →
      Continuous (fun θ => S.coreOp P Q (A θ)) := fun P Q A hA =>
    continuous_pi fun i => continuous_pi fun j => by
      rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases S.lvl_or_unusedLvl j with ⟨x', h', u', rfl⟩ | ⟨b, rfl⟩
      · simp only [TC.Sectors.coreOp_apply_lvl_lvl]
        exact continuous_const.mul (continuous_const.mul
          ((continuous_apply u').comp ((continuous_apply u).comp hA)))
      all_goals
        simp only [TC.Sectors.coreOp_apply_unusedLvl_right, TC.Sectors.coreOp_apply_unusedLvl_left]
        exact continuous_const
  have hrot : ∀ (x : TC.Path) (f : Theta2 k → Pair (Bits k)), Continuous f →
      Continuous (fun θ => alignRot S x (gate2 (f θ))) := fun x f hf => by
    unfold alignRot
    exact continuous_finsetSum _ fun h _ => hcore _ _ _ (hgate f h hf)
  have htarget : Continuous (alignCorrTarget S π) := by
    cases π with
    | false =>
      exact ((hrot .zero (fun θ => θ.V) (continuous_fst.comp continuous_snd)).add
        (hrot .bot (fun θ => θ.W) (continuous_snd.comp continuous_snd))).add continuous_const
    | true =>
      exact (hrot .zero (fun θ => θ.U) (continuous_snd.comp continuous_fst)).add continuous_const
  have hkron : ∀ {α β : Type} (F : Theta2 k → Matrix α α ℂ) (B : Matrix β β ℂ),
      Continuous F → Continuous (fun θ => F θ ⊗ₖ B) := fun F B hF =>
    continuous_pi fun i => continuous_pi fun j => by
      simp only [Matrix.kroneckerMap_apply]
      exact ((continuous_apply j.1).comp ((continuous_apply i.1).comp hF)).mul continuous_const
  have hout : Continuous (alignCorrOut S π) :=
    (continuous_pi fun i => continuous_pi fun j => by
      simp only [Matrix.kroneckerMap_apply]
      exact continuous_const.mul ((continuous_apply j.2).comp ((continuous_apply i.2).comp htarget))).add
      continuous_const
  exact hkron _ _ hout

/-- `C_π` acts trivially on the reference: it commutes with every `1 ⊗ X` (for the fields
`Zh'_comm_C` and `B_comm_C` of `LCResponse.ResponseSetting`). -/
theorem alignCorr_mul_refOp (S : TC.Sectors k D) (π : Bool) (θ : Theta2 k)
    (X : CMatrix (Ref k)) :
    alignCorr S π θ * ((1 : CMatrix (Fin 2 × Fin D)) ⊗ₖ X) =
      ((1 : CMatrix (Fin 2 × Fin D)) ⊗ₖ X) * alignCorr S π θ := by
  simp only [alignCorr, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- `Z_h` on output ⊗ reference is Hermitian (`ResponseSetting.Zh_isHermitian`). -/
theorem alignZh_isHermitian (S : TC.Sectors k D) : (alignZh S).IsHermitian := by
  show (alignZh S)ᴴ = alignZh S
  simp [alignZh, Matrix.conjTranspose_kronecker]

/-- `Z_h² = 1` (`ResponseSetting.Zh_mul_self`). -/
theorem alignZh_mul_self (S : TC.Sectors k D) : alignZh S * alignZh S = 1 := by
  simp [alignZh, ← Matrix.mul_kronecker_mul]

/-- `Z_h` commutes with every operator acting only on the reference. -/
theorem alignZh_mul_refOp (S : TC.Sectors k D) (X : CMatrix (Ref k)) :
    alignZh S * ((1 : CMatrix (Fin 2 × Fin D)) ⊗ₖ X) =
      ((1 : CMatrix (Fin 2 × Fin D)) ⊗ₖ X) * alignZh S := by
  simp only [alignZh, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- `Z_h * Z_{h'} = Σ` (`ResponseSetting.Sig`). -/
theorem alignZh_mul_refZh' (S : TC.Sectors k D) :
    alignZh S * ((1 : CMatrix (Fin 2 × Fin D)) ⊗ₖ refQubitOp k !![1, 0; 0, -1]) = parityZ S := by
  simp only [alignZh, parityZ, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- The generator is Hermitian (`ResponseSetting.K_isHermitian`). -/
theorem alignGen_isHermitian (S : TC.Sectors k D) (π : Bool) (L : PIdx k) :
    (alignGen S π L).IsHermitian := by
  show (alignGen S π L)ᴴ = alignGen S π L
  simp only [alignGen, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    LCAlignmentAux.single_self_conjTranspose, LCAlignmentAux.conjTranspose_alignRot,
    (pauli_isHermitian L).eq]

/-- The generator commutes with every operator acting only on the reference
(`ResponseSetting.B_comm_K`). -/
theorem alignGen_mul_refOp (S : TC.Sectors k D) (π : Bool) (L : PIdx k) (X : CMatrix (Ref k)) :
    alignGen S π L * ((1 : CMatrix (Fin 2 × Fin D)) ⊗ₖ X) =
      ((1 : CMatrix (Fin 2 × Fin D)) ⊗ₖ X) * alignGen S π L := by
  simp only [alignGen, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- The generator commutes with `Z_h` (`ResponseSetting.K_comm_Zh`). -/
theorem alignGen_mul_alignZh (S : TC.Sectors k D) (π : Bool) (L : PIdx k) :
    alignGen S π L * alignZh S = alignZh S * alignGen S π L := by
  simp only [alignGen, alignZh, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    LCAlignmentAux.alignRot_mul_Zh]

/-- `C_second` does not depend on `V`. -/
theorem alignCorr_true_vFlow2 (S : TC.Sectors k D) (L : PIdx k) (z : ℝ) (θ : Theta2 k) :
    alignCorr S true (vFlow2 L z θ) = alignCorr S true θ :=
  rfl

/-- `C_second` does not depend on `W`. -/
theorem alignCorr_true_wFlow2 (S : TC.Sectors k D) (L : PIdx k) (z : ℝ) (θ : Theta2 k) :
    alignCorr S true (wFlow2 L z θ) = alignCorr S true θ :=
  rfl

/-- `C_first` does not depend on `U`. -/
theorem alignCorr_false_uFlow2 (S : TC.Sectors k D) (L : PIdx k) (z : ℝ) (θ : Theta2 k) :
    alignCorr S false (uFlow2 L z θ) = alignCorr S false θ :=
  rfl

/-- No correction depends on `G`. -/
theorem alignCorr_gFlow2 (S : TC.Sectors k D) (π : Bool) (L : PIdx k) (z : ℝ) (θ : Theta2 k) :
    alignCorr S π (gFlow2 L z θ) = alignCorr S π θ := by
  cases π <;> rfl

/-- **The flow formula** (D9) for the `U`-variation in order second:
`C_second(U e^{iz(-1)^h L}) = C_second(U) (Π^C_1 (Π_0 ∑_h |h⟩⟨h| ⊗ e^{iz(-1)^h L} + 1 - Π_0) +
(1 - Π^C_1))`. -/
theorem alignCorr_uFlow2 (S : TC.Sectors k D) (L : PIdx k) (z : ℝ) (θ : Theta2 k) :
    alignCorr S true (uFlow2 L z θ) =
      alignCorr S true θ *
        (alignAtCtrl (orderCtrl true)
            (alignRot S .zero (fun h => pexp (pauli L) (flowSign h * z)) +
              (1 - S.pathProj .zero)) ⊗ₖ (1 : CMatrix (Ref k))) := by
  simp only [alignCorr, ← Matrix.mul_kronecker_mul, Matrix.mul_one, alignCorrOut,
    LCAlignmentAux.alignAtCtrl_mul]
  congr 2
  have hU : gate2 (uFlow2 L z θ).U = fun h => gate2 θ.U h * pexp (pauli L) (flowSign h * z) := by
    funext h
    simp only [uFlow2_apply, Theta2.U, gate2, pauliRightFlow, rightFlow_get,
      Matrix.UnitaryGroup.mul_val, coe_pexpU]
  have h1 : alignRot S .zero (gate2 θ.U) * (1 - S.pathProj .zero) = 0 := by
    rw [mul_sub, Matrix.mul_one, LCAlignmentAux.alignRot_mul_pathProj_self, sub_self]
  have h2 : (1 - S.pathProj .zero) *
      alignRot S .zero (fun h => pexp (pauli L) (flowSign h * z)) = 0 := by
    rw [sub_mul, Matrix.one_mul, LCAlignmentAux.pathProj_mul_alignRot_self, sub_self]
  have h3 : (1 - S.pathProj .zero) * (1 - S.pathProj .zero) = 1 - S.pathProj .zero := by
    calc (1 - S.pathProj .zero) * (1 - S.pathProj .zero)
        = 1 - S.pathProj .zero - S.pathProj .zero + S.pathProj .zero * S.pathProj .zero := by
          noncomm_ring
      _ = 1 - S.pathProj .zero := by rw [TC.Sectors.pathProj_mul_pathProj_self]; abel
  simp only [alignCorrTarget, add_mul, mul_add, LCAlignmentAux.alignRot_mul_alignRot, h1, h2, h3,
    add_zero, zero_add, hU]

/-- **The derivative of the correction** (D9; the field `hasDerivAt_C` of
`LCResponse.ResponseSetting`, before `outRefOp`): along the `U`-variation,
`∂ C_second = C_second (i Z_h K)` with `K = alignGen S true L = Π^C_1 Π_0 ⊗ L_F`. -/
theorem hasDerivAt_alignCorr_uFlow2 (S : TC.Sectors k D) (L : PIdx k) (θ : Theta2 k)
    (i j : (Fin 2 × Fin D) × Ref k) :
    HasDerivAt (fun t : ℝ => alignCorr S true (uFlow2 L t θ) i j)
      ((alignCorr S true θ * (Complex.I • (alignZh S * alignGen S true L))) i j) 0 := by
  have heq : (fun t : ℝ => alignCorr S true (uFlow2 L t θ) i j) =
      fun t : ℝ => (alignCorr S true θ *
        ((alignAtCtrl (orderCtrl true)
            (alignRot S .zero (fun h => pexp (pauli L) (flowSign h * t)) +
              (1 - S.pathProj .zero)) : CMatrix (Fin 2 × Fin D)) ⊗ₖ
          (1 : CMatrix (Ref k)))) i j := by
    funext t
    rw [alignCorr_uFlow2 S L t θ]
  have hgen : Complex.I • (alignZh S * alignGen S true L) =
      (((Matrix.single (orderCtrl true) (orderCtrl true) (1 : ℂ)) ⊗ₖ
        alignRot S .zero (fun h => (Complex.I * (flowSign h : ℂ)) • pauli L)) ⊗ₖ
        (1 : CMatrix (Ref k))) := by
    simp only [alignZh, alignGen, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      LCAlignmentAux.Zh_mul_alignRot]
    rw [← Matrix.smul_kronecker, ← Matrix.kronecker_smul]
    congr 2
    simp only [alignRot, Finset.smul_sum, TC.Sectors.coreOp_smul_right, smul_smul]
  rw [heq, hgen]
  have hrot_d : ∀ a b : Fin D,
      HasDerivAt
        (fun t : ℝ => (alignRot S .zero (fun h => pexp (pauli L) (flowSign h * t)) +
          (1 - S.pathProj .zero)) a b)
        (alignRot S .zero (fun h => (Complex.I * (flowSign h : ℂ)) • pauli L) a b) 0 := by
    intro a b
    simp only [Matrix.add_apply, alignRot, Matrix.sum_apply]
    refine (HasDerivAt.fun_sum fun h _ => ?_).add_const _
    refine LCAlignmentAux.hasDerivAt_coreOp_right S _ _
      (fun t => pexp (pauli L) (flowSign h * t))
      ((Complex.I * (flowSign h : ℂ)) • pauli L) 0 (fun u v => ?_) a b
    have h0 : HasDerivAt (fun t : ℝ => pexp (pauli L) t u v)
        ((Complex.I • pauli L) u v) (flowSign h * 0) := by
      simpa only [mul_zero] using hasDerivAt_pexp_apply_zero (pauli L) u v
    have hd := h0.scomp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_mul (flowSign h))
    refine hd.congr_deriv ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  have hctrl_d : ∀ a b : Fin 2 × Fin D,
      HasDerivAt
        (fun t : ℝ => alignAtCtrl (orderCtrl true)
          (alignRot S .zero (fun h => pexp (pauli L) (flowSign h * t)) +
            (1 - S.pathProj .zero)) a b)
        (((Matrix.single (orderCtrl true) (orderCtrl true) (1 : ℂ)) ⊗ₖ
          alignRot S .zero (fun h => (Complex.I * (flowSign h : ℂ)) • pauli L)) a b) 0 := by
    intro a b
    simp only [alignAtCtrl, Matrix.add_apply, Matrix.kroneckerMap_apply]
    exact (((hrot_d a.2 b.2).const_mul _).add_const _).congr_deriv (by simp)
  exact LCAlignmentAux.hasDerivAt_matrix_mul_const_left (alignCorr S true θ) _ _ 0
    (LCAlignmentAux.hasDerivAt_kronecker_const_right _ _ _ 0 hctrl_d) i j

end Corrections

/-! ### Operators on output ⊗ reference: `Π`, the control, `Swap_FR` -/

section Shift

/-- `|0⟩⟨1|_C` on output ⊗ reference: it keeps the control value `1` and relabels it `0` (C35:
`w_second` "taken at the correct control with the control dropped"). -/
def alignCtrlShift (k D : ℕ) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  ((Matrix.single 0 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ (1 : CMatrix (Ref k))

end Shift

section Operators

variable {k D : ℕ}

/-- `Π_x` on output ⊗ reference (path `x` of the target). -/
def alignPathProj (S : TC.Sectors k D) (x : TC.Path) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj x) ⊗ₖ (1 : CMatrix (Ref k))

/-- `Π^C_c Π` on output ⊗ reference: control value `c`, target on path 0. -/
def alignCtrlPathProj (S : TC.Sectors k D) (c : Fin 2) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  ((Matrix.single c c 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) ⊗ₖ (1 : CMatrix (Ref k))

/-- The involution behind `Swap_{FR}`: exchange the data of the target level with the data
reference `R`, `((C, i), (c, R, h')) ↦ ((C, i[data := R]), (c, data i, h'))`; the unused levels
(no data) are fixed. -/
def swapFRFun (S : TC.Sectors k D) (x : (Fin 2 × Fin D) × Ref k) : (Fin 2 × Fin D) × Ref k :=
  ((x.1.1, S.setData x.1.2 x.2.2.1), (x.2.1, ((S.data x.1.2).getD x.2.2.1, x.2.2.2)))

/-- **`S = Swap_{FR}`** on output ⊗ reference: the permutation matrix of `swapFRFun S`,
`(S v)(x) = v (swapFRFun S x)`. -/
def swapFR (S : TC.Sectors k D) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  Matrix.of fun x y => if y = swapFRFun S x then (1 : ℂ) else 0

/-- The first side of the alignment, `Π^C_0 Π` (order first: correct control `0`). -/
def alignFirst (S : TC.Sectors k D) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  alignCtrlPathProj S 0

/-- The second side of the alignment, `|0⟩⟨1|_C S Π`: order second at its correct control `1`,
the control dropped (relabelled `0`), swapped by `S = Swap_{FR}`, on path 0. -/
def alignSecond (S : TC.Sectors k D) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  alignCtrlShift k D * swapFR S * alignPathProj S .zero

theorem swapFRFun_involutive (S : TC.Sectors k D) : Function.Involutive (swapFRFun S) := by
  rintro ⟨⟨C, i⟩, c, r, h'⟩
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨j, rfl⟩ <;> simp [swapFRFun]

theorem swapFR_mulVec (S : TC.Sectors k D) (v : (Fin 2 × Fin D) × Ref k → ℂ) :
    swapFR S *ᵥ v = fun x => v (swapFRFun S x) := by
  funext x
  simp [swapFR, Matrix.mulVec, dotProduct]

/-- `S² = 1` (C43.1). -/
theorem swapFR_mul_self (S : TC.Sectors k D) : swapFR S * swapFR S = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [swapFR, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, swapFRFun_involutive S x]
  by_cases h : x = y <;> simp [h, eq_comm]

theorem swapFR_isHermitian (S : TC.Sectors k D) : (swapFR S).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, swapFR, Matrix.of_apply]
  have h : (x = swapFRFun S y) ↔ (y = swapFRFun S x) :=
    ⟨fun h => by rw [h, swapFRFun_involutive S y],
     fun h => by rw [h, swapFRFun_involutive S x]⟩
  by_cases hx : x = swapFRFun S y
  · rw [if_pos hx, if_pos (h.1 hx), star_one]
  · rw [if_neg hx, if_neg (mt h.2 hx), star_zero]

theorem swapFR_mem_unitaryGroup (S : TC.Sectors k D) :
    swapFR S ∈ Matrix.unitaryGroup ((Fin 2 × Fin D) × Ref k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    (swapFR_isHermitian S).eq, swapFR_mul_self]

namespace LCAlignmentAux

private theorem swapFR_mul_apply {k D : ℕ} (S : TC.Sectors k D)
    (A : CMatrix ((Fin 2 × Fin D) × Ref k)) (x y : (Fin 2 × Fin D) × Ref k) :
    (swapFR S * A) x y = A (swapFRFun S x) y := by
  simp [swapFR, Matrix.mul_apply]

private theorem mul_swapFR_apply {k D : ℕ} (S : TC.Sectors k D)
    (A : CMatrix ((Fin 2 × Fin D) × Ref k)) (x y : (Fin 2 × Fin D) × Ref k) :
    (A * swapFR S) x y = A x (swapFRFun S y) := by
  simp only [swapFR, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (swapFRFun S y)]
  · rw [if_pos (swapFRFun_involutive S y).symm]
  · intro z _ hne
    rw [if_neg fun h => hne (by rw [h, swapFRFun_involutive S z])]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem swapFR_comm_of_conj {k D : ℕ} (S : TC.Sectors k D)
    (A : CMatrix ((Fin 2 × Fin D) × Ref k))
    (h : ∀ x y, A (swapFRFun S x) (swapFRFun S y) = A x y) :
    swapFR S * A = A * swapFR S := by
  ext x y
  rw [swapFR_mul_apply, mul_swapFR_apply]
  simpa only [swapFRFun_involutive S y] using h x (swapFRFun S y)

private theorem setData_eq_setData_and_data_eq {k D : ℕ} (S : TC.Sectors k D)
    (i i' : Fin D) (r r' : TC.Dat k) :
    (S.setData i r = S.setData i' r' ∧ (S.data i).getD r = (S.data i').getD r') ↔
      (i = i' ∧ r = r') := by
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl i' with ⟨x', h', u', rfl⟩ | ⟨j', rfl⟩ <;>
    simp [and_comm, and_left_comm, and_assoc]

private theorem swapFR_mul_ctrlOp {k D : ℕ} (S : TC.Sectors k D) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    swapFR S * ((M ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ (1 : CMatrix (Ref k))) =
      ((M ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ (1 : CMatrix (Ref k))) * swapFR S := by
  refine swapFR_comm_of_conj S _ fun ⟨⟨C, i⟩, ⟨c, r, h'⟩⟩ ⟨⟨C', i'⟩, ⟨c', r', h''⟩⟩ => ?_
  simp only [swapFRFun, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl i' with ⟨x', h', u', rfl⟩ | ⟨j', rfl⟩ <;>
    (simp [and_comm]; try (split_ifs <;> simp_all))

private theorem swapFR_mul_qubitOp_ref {k D : ℕ} (S : TC.Sectors k D)
    (Q Q' : Matrix (Fin 2) (Fin 2) ℂ) :
    swapFR S * (((1 : CMatrix (Fin 2)) ⊗ₖ S.qubitOp Q) ⊗ₖ refQubitOp k Q') =
      (((1 : CMatrix (Fin 2)) ⊗ₖ S.qubitOp Q) ⊗ₖ refQubitOp k Q') * swapFR S := by
  refine swapFR_comm_of_conj S _ fun ⟨⟨C, i⟩, ⟨c, r, h'⟩⟩ ⟨⟨C', i'⟩, ⟨c', r', h''⟩⟩ => ?_
  simp only [swapFRFun, refQubitOp, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl i' with ⟨x', h', u', rfl⟩ | ⟨j', rfl⟩ <;>
    simp only [TC.Sectors.setData_lvl, TC.Sectors.setData_unusedLvl, TC.Sectors.data_lvl,
      TC.Sectors.data_unusedLvl, Option.getD_some, Option.getD_none,
      TC.Sectors.qubitOp_apply_lvl_lvl, TC.Sectors.qubitOp_apply_unusedLvl_unusedLvl]
  · by_cases hx : x = x' <;> by_cases hr : r = r' <;> by_cases hu : u = u' <;>
      simp [hx, hr, hu]
  · simp [TC.Sectors.qubitOp]
  · simp [TC.Sectors.qubitOp]

private theorem alignCtrlShift_mul_alignPathProj (k D : ℕ) (S : TC.Sectors k D) (x : TC.Path) :
    alignCtrlShift k D * alignPathProj S x = alignPathProj S x * alignCtrlShift k D := by
  simp only [alignCtrlShift, alignPathProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul]

private theorem alignCtrlShift_mul_conjTranspose (k D : ℕ) :
    alignCtrlShift k D * (alignCtrlShift k D)ᴴ =
      ((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ (1 : CMatrix (Ref k)) := by
  simp only [alignCtrlShift, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_single, star_one, ← Matrix.mul_kronecker_mul,
    Matrix.single_mul_single_same, mul_one]

private theorem conjTranspose_alignCtrlShift_mul (k D : ℕ) :
    (alignCtrlShift k D)ᴴ * alignCtrlShift k D =
      ((Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ (1 : CMatrix (Ref k)) := by
  simp only [alignCtrlShift, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_single, star_one, ← Matrix.mul_kronecker_mul,
    Matrix.single_mul_single_same, mul_one]

end LCAlignmentAux

/-- `S` commutes with `X_h X_{h'}`. -/
theorem swapFR_mul_parityX (S : TC.Sectors k D) : swapFR S * parityX S = parityX S * swapFR S :=
  LCAlignmentAux.swapFR_mul_qubitOp_ref S _ _

/-- `S` commutes with `Σ = Z_h Z_{h'}` (C43.1). -/
theorem swapFR_mul_parityZ (S : TC.Sectors k D) : swapFR S * parityZ S = parityZ S * swapFR S :=
  LCAlignmentAux.swapFR_mul_qubitOp_ref S _ _

/-- `S` commutes with the path projectors. -/
theorem swapFR_mul_alignPathProj (S : TC.Sectors k D) (x : TC.Path) :
    swapFR S * alignPathProj S x = alignPathProj S x * swapFR S := by
  refine LCAlignmentAux.swapFR_comm_of_conj S _ fun ⟨⟨C, i⟩, ⟨c, r, h'⟩⟩ ⟨⟨C', i'⟩, ⟨c', r', h''⟩⟩ => ?_
  simp only [swapFRFun, alignPathProj, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq,
    TC.Sectors.pathProj_apply, TC.Sectors.path_setData]
  rcases S.lvl_or_unusedLvl i with ⟨y, h, u, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl i' with ⟨y', h', u', rfl⟩ | ⟨j', rfl⟩ <;>
    simp only [TC.Sectors.setData_lvl, TC.Sectors.setData_unusedLvl, TC.Sectors.data_lvl,
      TC.Sectors.data_unusedLvl, Option.getD_some, Option.getD_none, TC.Sectors.lvl_inj,
      TC.Sectors.unusedLvl_inj, TC.Sectors.lvl_ne_unusedLvl, TC.Sectors.unusedLvl_ne_lvl,
      TC.Sectors.path_lvl, TC.Sectors.path_unusedLvl, Option.some.injEq, reduceCtorEq]
  · by_cases hy : y = y' <;> by_cases hh : h = h' <;> by_cases hr : r = r' <;>
      by_cases hu : u = u' <;> by_cases hx : y = x <;> simp [hy, hh, hr, hu, hx]
  · simp
  · simp

theorem alignCtrlPathProj_isHermitian (S : TC.Sectors k D) (c : Fin 2) :
    (alignCtrlPathProj S c).IsHermitian := by
  show (alignCtrlPathProj S c)ᴴ = alignCtrlPathProj S c
  simp [alignCtrlPathProj, Matrix.conjTranspose_kronecker]

theorem alignCtrlPathProj_mul_self (S : TC.Sectors k D) (c : Fin 2) :
    alignCtrlPathProj S c * alignCtrlPathProj S c = alignCtrlPathProj S c := by
  simp [alignCtrlPathProj, ← Matrix.mul_kronecker_mul]

/-- `Π^C_c Π` commutes with `Σ = Z_h Z_{h'}` (C43). -/
theorem alignCtrlPathProj_mul_parityZ (S : TC.Sectors k D) (c : Fin 2) :
    alignCtrlPathProj S c * parityZ S = parityZ S * alignCtrlPathProj S c := by
  simp only [alignCtrlPathProj, parityZ, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, (S.commute_Zh_pathProj .zero).eq]

/-- `alignSecond` only sees the correct control `1` of order second, on path 0. -/
theorem alignSecond_mul_alignCtrlPathProj (S : TC.Sectors k D) :
    alignSecond S * alignCtrlPathProj S 1 = alignSecond S := by
  have h1 : alignCtrlPathProj S 1 =
      (((Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
        (1 : CMatrix (Ref k))) * alignPathProj S .zero := by
    simp only [alignCtrlPathProj, alignPathProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul]
  have h2 : alignCtrlShift k D *
      (((Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
        (1 : CMatrix (Ref k))) = alignCtrlShift k D := by
    simp only [alignCtrlShift, ← Matrix.mul_kronecker_mul, Matrix.single_mul_single_same, mul_one]
  have h3 : alignPathProj S .zero * alignPathProj S .zero = alignPathProj S .zero := by
    simp only [alignPathProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      TC.Sectors.pathProj_mul_pathProj_self]
  calc alignSecond S * alignCtrlPathProj S 1
      = alignCtrlShift k D * swapFR S * alignPathProj S .zero *
          ((((Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
            (1 : CMatrix (Ref k))) * alignPathProj S .zero) := by rw [alignSecond, h1]
    _ = alignCtrlShift k D *
          (swapFR S * (((Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
            (1 : CMatrix (Ref k)))) *
          (alignPathProj S .zero * alignPathProj S .zero) := by
        have hc : alignPathProj S .zero *
            (((Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
              (1 : CMatrix (Ref k))) =
            (((Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
              (1 : CMatrix (Ref k))) * alignPathProj S .zero := by
          simp only [alignPathProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (alignPathProj S .zero), hc]
        simp only [Matrix.mul_assoc]
    _ = (alignCtrlShift k D *
          (((Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
            (1 : CMatrix (Ref k)))) * swapFR S * alignPathProj S .zero := by
        rw [LCAlignmentAux.swapFR_mul_ctrlOp, h3]
        simp only [Matrix.mul_assoc]
    _ = alignSecond S := by rw [h2, alignSecond]

/-- `alignFirst` absorbs `alignSecond` on the left (`Π^C_0 Π |0⟩⟨1|_C S Π = |0⟩⟨1|_C S Π`,
C43). -/
theorem alignFirst_mul_alignSecond (S : TC.Sectors k D) :
    alignFirst S * alignSecond S = alignSecond S := by
  have h1 : alignFirst S =
      alignPathProj S .zero *
        (((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
          (1 : CMatrix (Ref k))) := by
    simp only [alignFirst, alignCtrlPathProj, alignPathProj, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul]
  have h2 : (((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
        (1 : CMatrix (Ref k))) * alignCtrlShift k D = alignCtrlShift k D := by
    simp only [alignCtrlShift, ← Matrix.mul_kronecker_mul, Matrix.single_mul_single_same, mul_one]
  have h3 : alignPathProj S .zero * alignPathProj S .zero = alignPathProj S .zero := by
    simp only [alignPathProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      TC.Sectors.pathProj_mul_pathProj_self]
  calc alignFirst S * alignSecond S
      = alignPathProj S .zero *
          ((((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
            (1 : CMatrix (Ref k))) * alignCtrlShift k D) * swapFR S * alignPathProj S .zero := by
        rw [h1, alignSecond]; simp only [Matrix.mul_assoc]
    _ = alignCtrlShift k D * (alignPathProj S .zero * swapFR S) * alignPathProj S .zero := by
        rw [h2, ← LCAlignmentAux.alignCtrlShift_mul_alignPathProj]
        simp only [Matrix.mul_assoc]
    _ = alignCtrlShift k D * swapFR S * (alignPathProj S .zero * alignPathProj S .zero) := by
        rw [← swapFR_mul_alignPathProj]; simp only [Matrix.mul_assoc]
    _ = alignSecond S := by rw [h3, alignSecond]

/-- `alignSecond` is a partial isometry from `Π^C_1 Π` to `Π^C_0 Π` (C43):
`(|0⟩⟨1|_C S Π) (|0⟩⟨1|_C S Π)ᴴ = Π^C_0 Π`. -/
theorem alignSecond_mul_conjTranspose (S : TC.Sectors k D) :
    alignSecond S * (alignSecond S)ᴴ = alignFirst S := by
  have hp : (alignPathProj S .zero)ᴴ = alignPathProj S .zero := by
    simp only [alignPathProj, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      TC.Sectors.conjTranspose_pathProj]
  have hpp : alignPathProj S .zero * alignPathProj S .zero = alignPathProj S .zero := by
    simp only [alignPathProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      TC.Sectors.pathProj_mul_pathProj_self]
  have hc : alignPathProj S .zero * (alignCtrlShift k D)ᴴ =
      (alignCtrlShift k D)ᴴ * alignPathProj S .zero := by
    simp only [alignPathProj, alignCtrlShift, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  calc alignSecond S * (alignSecond S)ᴴ
      = alignCtrlShift k D * (swapFR S * (alignPathProj S .zero * alignPathProj S .zero)) *
          swapFR S * (alignCtrlShift k D)ᴴ := by
        simp only [alignSecond, Matrix.conjTranspose_mul, hp, (swapFR_isHermitian S).eq,
          Matrix.mul_assoc]
    _ = alignCtrlShift k D * alignPathProj S .zero * (swapFR S * swapFR S) *
          (alignCtrlShift k D)ᴴ := by
        rw [hpp, swapFR_mul_alignPathProj]; simp only [Matrix.mul_assoc]
    _ = (alignCtrlShift k D * (alignCtrlShift k D)ᴴ) * alignPathProj S .zero := by
        rw [swapFR_mul_self, Matrix.mul_one, Matrix.mul_assoc, hc, ← Matrix.mul_assoc]
    _ = alignFirst S := by
        rw [LCAlignmentAux.alignCtrlShift_mul_conjTranspose]
        simp only [alignFirst, alignCtrlPathProj, alignPathProj, ← Matrix.mul_kronecker_mul,
          Matrix.mul_one, Matrix.one_mul]

/-- `alignSecond` is a partial isometry from `Π^C_1 Π` to `Π^C_0 Π` (C43):
`(|0⟩⟨1|_C S Π)ᴴ (|0⟩⟨1|_C S Π) = Π^C_1 Π`. -/
theorem conjTranspose_alignSecond_mul (S : TC.Sectors k D) :
    (alignSecond S)ᴴ * alignSecond S = alignCtrlPathProj S 1 := by
  have hp : (alignPathProj S .zero)ᴴ = alignPathProj S .zero := by
    simp only [alignPathProj, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      TC.Sectors.conjTranspose_pathProj]
  have hpp : alignPathProj S .zero * alignPathProj S .zero = alignPathProj S .zero := by
    simp only [alignPathProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      TC.Sectors.pathProj_mul_pathProj_self]
  calc (alignSecond S)ᴴ * alignSecond S
      = alignPathProj S .zero *
          (swapFR S * (((Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
            (1 : CMatrix (Ref k)))) *
          swapFR S * alignPathProj S .zero := by
        simp only [alignSecond, Matrix.conjTranspose_mul, hp, (swapFR_isHermitian S).eq,
          Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (alignCtrlShift k D)ᴴ,
          LCAlignmentAux.conjTranspose_alignCtrlShift_mul]
    _ = alignPathProj S .zero *
          (((Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
            (1 : CMatrix (Ref k))) *
          (swapFR S * swapFR S) * alignPathProj S .zero := by
        rw [LCAlignmentAux.swapFR_mul_ctrlOp]
        simp only [Matrix.mul_assoc]
    _ = (((Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
            (1 : CMatrix (Ref k))) * (alignPathProj S .zero * alignPathProj S .zero) := by
        rw [swapFR_mul_self, Matrix.mul_one]
        have hc : alignPathProj S .zero *
            (((Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
              (1 : CMatrix (Ref k))) =
            (((Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
              (1 : CMatrix (Ref k))) * alignPathProj S .zero := by
          simp only [alignPathProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
        rw [hc]; simp only [Matrix.mul_assoc]
    _ = alignCtrlPathProj S 1 := by
        rw [hpp]
        simp only [alignCtrlPathProj, alignPathProj, ← Matrix.mul_kronecker_mul,
          Matrix.mul_one, Matrix.one_mul]

/-- `alignSecond` commutes with `Σ = Z_h Z_{h'}` (C43). -/
theorem alignSecond_mul_parityZ (S : TC.Sectors k D) :
    alignSecond S * parityZ S = parityZ S * alignSecond S := by
  have h1 : alignPathProj S .zero * parityZ S = parityZ S * alignPathProj S .zero := by
    simp only [alignPathProj, parityZ, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, (S.commute_Zh_pathProj .zero).eq]
  have h2 : alignCtrlShift k D * parityZ S = parityZ S * alignCtrlShift k D := by
    simp only [alignCtrlShift, parityZ, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul]
  calc alignSecond S * parityZ S
      = alignCtrlShift k D * swapFR S * (alignPathProj S .zero * parityZ S) := by
        simp only [alignSecond, Matrix.mul_assoc]
    _ = alignCtrlShift k D * (swapFR S * parityZ S) * alignPathProj S .zero := by
        rw [h1]; simp only [Matrix.mul_assoc]
    _ = (alignCtrlShift k D * parityZ S) * swapFR S * alignPathProj S .zero := by
        rw [swapFR_mul_parityZ]; simp only [Matrix.mul_assoc]
    _ = parityZ S * alignSecond S := by
        rw [h2]; simp only [alignSecond, Matrix.mul_assoc]

end Operators

/-! ### Record states (Figure `records`) -/

section Records

variable {k D : ℕ}

/-- The amplitude `(2n)^{-1} n^{-1/2}` of a record in an ideal branch of the regime-2 family
(`n = 2^k`; two branch amplitudes `amp2 k` and the input amplitude, against the unit record). -/
def alignRecAmp (k : ℕ) : ℂ :=
  amp2 k * amp2 k * ((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹

/-- **The record state** `|C⟩_C ⊗ 2^{-1/2} ∑_{h'} |0, h' + e, F⟩ ⊗ |0⟩_c |r⟩_R |h'⟩_{h'}`
(Figure `records`): target on path 0 with data `F`, qubit `h = h' + e` (the flips, `e = f_A +
f_B`) Bell-paired with `h'`, data reference `r`, control `C`, control reference `0`. -/
def alignRecord (S : TC.Sectors k D) (C e : Fin 2) (F r : TC.Dat k) :
    (Fin 2 × Fin D) × Ref k → ℂ :=
  fun x => if x.1.1 = C ∧ x.1.2 = S.lvl TC.Path.zero (x.2.2.2 + e) F ∧ x.2.1 = 0 ∧
      x.2.2.1 = r then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0

theorem alignRecord_norm (S : TC.Sectors k D) (C e : Fin 2) (F r : TC.Dat k) :
    ∑ x, ‖alignRecord S C e F r x‖ ^ 2 = 1 := by
  let equiv : (Fin 2 × Fin D) × Ref k ≃ Fin 2 × Fin 2 × TC.Dat k × Fin 2 × Fin D :=
    { toFun := fun ⟨⟨C', i⟩, ⟨c, r', h'⟩⟩ => (h', C', r', c, i)
      invFun := fun ⟨h', C', r', c, i⟩ => ((C', i), (c, r', h'))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
  have hsq : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← equiv.symm.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ h' : Fin 2,
      ∑ t : Fin 2 × TC.Dat k × Fin 2 × Fin D, ‖alignRecord S C e F r (equiv.symm (h', t))‖ ^ 2 =
        (2 : ℝ)⁻¹ := by
    intro h'
    rw [Finset.sum_eq_single (C, r, (0 : Fin 2), S.lvl TC.Path.zero (h' + e) F)]
    · simp only [equiv, Equiv.coe_fn_symm_mk, alignRecord, and_self, if_true, hsq]
    · intro ⟨C', r', c, i⟩ _ hne
      have hf : ¬ (C' = C ∧ i = S.lvl TC.Path.zero (h' + e) F ∧ c = 0 ∧ r' = r) := by
        rintro ⟨rfl, rfl, rfl, rfl⟩
        exact hne rfl
      simp only [equiv, Equiv.coe_fn_symm_mk, alignRecord, if_neg hf, norm_zero,
        zero_pow two_ne_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [hterm, Fin.sum_univ_two]
  norm_num

theorem alignCtrlPathProj_mulVec_alignRecord (S : TC.Sectors k D) (C e : Fin 2)
    (F r : TC.Dat k) : alignCtrlPathProj S C *ᵥ alignRecord S C e F r = alignRecord S C e F r := by
  funext ⟨⟨C', i⟩, ⟨c, r', h'⟩⟩
  rw [Matrix.mulVec, dotProduct]
  simp only [alignCtrlPathProj, Matrix.kroneckerMap_apply, Matrix.single_apply,
    TC.Sectors.pathProj_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ((C', i), (c, r', h'))]
  · by_cases hC : C' = C
    · subst hC
      by_cases hi : i = S.lvl TC.Path.zero (h' + e) F
      · subst hi
        simp [TC.Sectors.path_lvl]
      · simp [alignRecord, hi]
    · simp [alignRecord, hC]
  · intro ⟨⟨C'', i''⟩, ⟨c'', r'', h''⟩⟩ _ hne
    by_cases h1 : (c, r', h') = (c'', r'', h'')
    · rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
      rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
      by_cases h2 : i = i''
      · subst h2
        have h3 : C' ≠ C'' := fun h3 => hne (by subst h3; rfl)
        simp only [if_true]
        split_ifs with hp hc
        · exact absurd (hc.1.symm.trans hc.2) h3
        · rfl
        · rfl
      · simp [h2]
    · simp [h1]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `S = Swap_{FR}` exchanges the data `F` and the data reference `r` of a record. -/
theorem swapFR_mulVec_alignRecord (S : TC.Sectors k D) (C e : Fin 2) (F r : TC.Dat k) :
    swapFR S *ᵥ alignRecord S C e F r = alignRecord S C e r F := by
  rw [swapFR_mulVec]
  funext ⟨⟨C', i⟩, ⟨c, r', h'⟩⟩
  simp only [alignRecord, swapFRFun]
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨j, rfl⟩ <;> simp [and_comm, and_left_comm, and_assoc]

/-- The second side of the alignment on a record of order second. -/
theorem alignSecond_mulVec_alignRecord (S : TC.Sectors k D) (e : Fin 2) (F r : TC.Dat k) :
    alignSecond S *ᵥ alignRecord S 1 e F r = alignRecord S 0 e r F := by
  have hp : alignPathProj S .zero *ᵥ alignRecord S 1 e F r = alignRecord S 1 e F r := by
    funext ⟨⟨C', i⟩, ⟨c, r', h'⟩⟩
    rw [Matrix.mulVec, dotProduct]
    simp only [alignPathProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
      TC.Sectors.pathProj_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ((C', i), (c, r', h'))]
    · simp only [if_true, true_and]
      by_cases hi : i = S.lvl TC.Path.zero (h' + e) F
      · subst hi; simp [TC.Sectors.path_lvl]
      · simp [alignRecord, hi]
    · intro ⟨⟨C'', i''⟩, ⟨c'', r'', h''⟩⟩ _ hne
      by_cases h1 : (c, r', h') = (c'', r'', h'')
      · rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
        rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
        by_cases h2 : i = i''
        · subst h2
          have h3 : C' ≠ C'' := fun h3 => hne (by subst h3; rfl)
          simp [h3]
        · simp [h2]
      · simp [h1]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [alignSecond, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hp, swapFR_mulVec_alignRecord]
  funext ⟨⟨C', i⟩, ⟨c, r', h'⟩⟩
  rw [Matrix.mulVec, dotProduct]
  simp only [alignCtrlShift, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (((1 : Fin 2), i), (c, r', h'))]
  · simp only [if_true]
    by_cases hC : C' = 0
    · subst hC; simp [alignRecord]
    · simp [alignRecord, hC, eq_comm]
  · intro ⟨⟨C'', i''⟩, ⟨c'', r'', h''⟩⟩ _ hne
    by_cases h1 : (c, r', h') = (c'', r'', h'')
    · rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
      rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
      by_cases h2 : i = i''
      · subst h2
        have h3 : (1 : Fin 2) ≠ C'' := fun h3 => hne (by subst h3; rfl)
        simp [h3]
      · simp [h2]
    · simp [h1]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- C34(b): `X_h X_{h'} = +1` on the records. -/
theorem parityX_mulVec_alignRecord (S : TC.Sectors k D) (C e : Fin 2) (F r : TC.Dat k) :
    parityX S *ᵥ alignRecord S C e F r = alignRecord S C e F r := by
  funext ⟨⟨C', i⟩, ⟨c, r', h'⟩⟩
  rw [Matrix.mulVec, dotProduct]
  simp only [parityX, refQubitOp, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨j, rfl⟩
  · rw [Finset.sum_eq_single ((C', S.lvl x (h + 1) u), (c, r', h' + 1))]
    · have hX : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) h (h + 1) = 1 := by
        fin_cases h <;> simp
      have hX' : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) h' (h' + 1) = 1 := by
        fin_cases h' <;> simp
      have hadd : (h + 1 = h' + 1 + e) ↔ (h = h' + e) := by
        fin_cases h <;> fin_cases h' <;> fin_cases e <;> decide
      simp only [TC.Sectors.Xh, TC.Sectors.qubitOp_apply_lvl_lvl, and_self, if_true, hX, hX',
        one_mul, alignRecord, TC.Sectors.lvl_inj, hadd]
    · intro ⟨⟨C'', i''⟩, ⟨c'', r'', h''⟩⟩ _ hne
      rcases S.lvl_or_unusedLvl i'' with ⟨x'', h0, u'', rfl⟩ | ⟨j'', rfl⟩
      · simp only [TC.Sectors.Xh, TC.Sectors.qubitOp_apply_lvl_lvl]
        by_cases h1 : c = c'' ∧ r' = r''
        · rcases h1 with ⟨rfl, rfl⟩
          by_cases h2 : C' = C''
          · subst h2
            by_cases h3 : x = x'' ∧ u = u''
            · rcases h3 with ⟨rfl, rfl⟩
              by_cases hh : h0 = h + 1
              · subst hh
                have hh' : h'' ≠ h' + 1 := fun hh' => hne (by subst hh'; rfl)
                have hzero : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) h' h'' = 0 := by
                  fin_cases h' <;> fin_cases h'' <;> simp_all
                simp [hzero]
              · have hzero : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) h h0 = 0 := by
                  fin_cases h <;> fin_cases h0 <;> simp_all
                simp [hzero]
            · simp [h3]
          · simp [h2]
        · by_cases hc : c = c''
          · have hr : r' ≠ r'' := fun hr => h1 ⟨hc, hr⟩
            simp [hr]
          · simp [hc]
      · simp [TC.Sectors.Xh, TC.Sectors.qubitOp]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · simp [alignRecord]
    · intro ⟨⟨C'', i''⟩, ⟨c'', r'', h''⟩⟩ _
      rcases S.lvl_or_unusedLvl i'' with ⟨x'', h0, u'', rfl⟩ | ⟨j'', rfl⟩
      · simp [TC.Sectors.Xh, TC.Sectors.qubitOp]
      · simp [alignRecord]

/-- C34(b): `Σ = Z_h Z_{h'} = (-1)^e` on the records (`Σ = xy` for `e = f_A + f_B`). -/
theorem parityZ_mulVec_alignRecord (S : TC.Sectors k D) (C e : Fin 2) (F r : TC.Dat k) :
    parityZ S *ᵥ alignRecord S C e F r = (flowSign e : ℂ) • alignRecord S C e F r := by
  funext ⟨⟨C', i⟩, ⟨c, r', h'⟩⟩
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  simp only [parityZ, refQubitOp, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨j, rfl⟩
  · rw [Finset.sum_eq_single ((C', S.lvl x h u), (c, r', h'))]
    · have hZ : ∀ a : Fin 2, (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) a a = (flowSign a : ℂ) := by
        intro a; fin_cases a <;> simp [flowSign]
      have hmul : (flowSign (h' + e) : ℂ) * (flowSign h' : ℂ) = (flowSign e : ℂ) := by
        fin_cases h' <;> fin_cases e <;> simp [flowSign]
      simp only [TC.Sectors.Zh, TC.Sectors.qubitOp_apply_lvl_lvl, and_self, if_true, hZ,
        alignRecord, TC.Sectors.lvl_inj]
      by_cases cond : C' = C ∧ (x = TC.Path.zero ∧ h = h' + e ∧ u = F) ∧ c = 0 ∧ r' = r
      · rw [if_pos cond, cond.2.1.2.1, hmul]
      · rw [if_neg cond, mul_zero, mul_zero]
    · intro ⟨⟨C'', i''⟩, ⟨c'', r'', h''⟩⟩ _ hne
      rcases S.lvl_or_unusedLvl i'' with ⟨x'', h0, u'', rfl⟩ | ⟨j'', rfl⟩
      · simp only [TC.Sectors.Zh, TC.Sectors.qubitOp_apply_lvl_lvl]
        by_cases h1 : c = c'' ∧ r' = r''
        · rcases h1 with ⟨rfl, rfl⟩
          by_cases h2 : C' = C''
          · subst h2
            by_cases h3 : x = x'' ∧ u = u''
            · rcases h3 with ⟨rfl, rfl⟩
              by_cases hh : h0 = h
              · subst hh
                have hh' : h'' ≠ h' := fun hh' => hne (by subst hh'; rfl)
                have hzero : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) h' h'' = 0 := by
                  fin_cases h' <;> fin_cases h'' <;> simp_all
                simp [hzero]
              · have hzero : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) h h0 = 0 := by
                  fin_cases h <;> fin_cases h0 <;> simp_all
                simp [hzero]
            · simp [h3]
          · simp [h2]
        · by_cases hc : c = c''
          · have hr : r' ≠ r'' := fun hr => h1 ⟨hc, hr⟩
            simp [hr]
          · simp [hc]
      · simp [TC.Sectors.Zh, TC.Sectors.qubitOp]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · simp [alignRecord]
    · intro ⟨⟨C'', i''⟩, ⟨c'', r'', h''⟩⟩ _
      rcases S.lvl_or_unusedLvl i'' with ⟨x'', h0, u'', rfl⟩ | ⟨j'', rfl⟩
      · simp [TC.Sectors.Zh, TC.Sectors.qubitOp]
      · simp [alignRecord]

end Records

/-! ### The projector test with `χ` (C35, FL-16) -/

namespace LCAlignmentAux

/-- `χ = (|0⟩ - √(1-p)|1⟩)/√(2-p)` on the control reference `c` (FL-16). -/
def chiVec (p : ℝ) : Fin 2 → ℂ :=
  ![((Real.sqrt (2 - p) : ℝ) : ℂ)⁻¹,
    -(((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (2 - p) : ℝ) : ℂ)⁻¹)]

/-- `|χ⟩⟨χ|_c` on output ⊗ reference. -/
def chiLift (k D : ℕ) (p : ℝ) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  (1 : CMatrix (Fin 2 × Fin D)) ⊗ₖ
    (vecMulVec (chiVec p) (star (chiVec p)) ⊗ₖ (1 : CMatrix (TC.Dat k × Fin 2)))

/-- The projector `|c⟩⟨c|_c` on the control reference. -/
def refCtrlProj (k D : ℕ) (c : Fin 2) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  (1 : CMatrix (Fin 2 × Fin D)) ⊗ₖ
    ((Matrix.single c c 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (TC.Dat k × Fin 2)))

/-- `X_C`, the flip of the control `C`. -/
def ctrlFlip (k D : ℕ) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  ((!![0, 1; 1, 0] : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ (1 : CMatrix (Ref k))

variable {k D : ℕ}

/-- `R_corr` (C35 step 1): on the block `c = 0` the correction `(T₁ ⊗ 1)ᴴ` of order first, on
the block `c = 1` the correction `(T₂ ⊗ 1)ᴴ` of order second, then `S`, then the flip of `C`. -/
def refCorr (S : TC.Sectors k D) (T₁ T₂ : CMatrix (Fin 2 × Fin D)) :
    CMatrix ((Fin 2 × Fin D) × Ref k) :=
  (T₁ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ * refCtrlProj k D 0 +
    ctrlFlip k D * swapFR S * (T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ * refCtrlProj k D 1

/-- The alignment projector `Q = R_corrᴴ (Π^C_0 Π ⊗ |χ⟩⟨χ|_c) R_corr` (C35 step 3). -/
def alignProj (S : TC.Sectors k D) (p : ℝ) (T₁ T₂ : CMatrix (Fin 2 × Fin D)) :
    CMatrix ((Fin 2 × Fin D) × Ref k) :=
  (refCorr S T₁ T₂)ᴴ * (alignFirst S * chiLift k D p) * refCorr S T₁ T₂

private theorem chiVec_star_dot_self {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    star (chiVec p) ⬝ᵥ chiVec p = 1 := by
  have h1 : (0 : ℝ) ≤ 1 - p := by linarith [hp.2]
  have h2 : (0 : ℝ) < 2 - p := by linarith [hp.2]
  have hs1 : Real.sqrt (1 - p) * Real.sqrt (1 - p) = 1 - p := Real.mul_self_sqrt h1
  have hs2 : Real.sqrt (2 - p) * Real.sqrt (2 - p) = 2 - p := Real.mul_self_sqrt h2.le
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, chiVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.star_def]
  have hcalc : (Real.sqrt (2 - p) : ℝ)⁻¹ * (Real.sqrt (2 - p))⁻¹ +
      (Real.sqrt (1 - p) * (Real.sqrt (2 - p))⁻¹) * (Real.sqrt (1 - p) * (Real.sqrt (2 - p))⁻¹) =
      1 := by
    have hn : Real.sqrt (2 - p) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
    field_simp [hn]
    nlinarith [hs1, hs2]
  simp only [map_neg, map_mul, map_inv₀, Complex.conj_ofReal, neg_mul_neg]
  exact_mod_cast hcalc

private theorem chiVec_normSq_sum {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∑ c : Fin 2, ‖chiVec p c‖ ^ 2 = 1 := by
  have h := chiVec_star_dot_self hp
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul'] at h
  exact_mod_cast h

private theorem chiVec_orth (p : ℝ) :
    star (chiVec p 0) * (Real.sqrt (1 - p) : ℂ) + star (chiVec p 1) = 0 := by
  simp only [chiVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    star_neg, star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  ring

private theorem chiLift_isHermitian (k D : ℕ) (p : ℝ) : (chiLift k D p).IsHermitian := by
  show (chiLift k D p)ᴴ = chiLift k D p
  have hv : (vecMulVec (chiVec p) (star (chiVec p)))ᴴ =
      vecMulVec (chiVec p) (star (chiVec p)) := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  simp only [chiLift, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hv]

private theorem chiLift_mul_self (k D : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    chiLift k D p * chiLift k D p = chiLift k D p := by
  have hv : vecMulVec (chiVec p) (star (chiVec p)) * vecMulVec (chiVec p) (star (chiVec p)) =
      vecMulVec (chiVec p) (star (chiVec p)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc ∑ l, chiVec p i * star (chiVec p l) * (chiVec p l * star (chiVec p j))
        = chiVec p i * (star (chiVec p) ⬝ᵥ chiVec p) * star (chiVec p j) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = chiVec p i * star (chiVec p j) := by rw [chiVec_star_dot_self hp, mul_one]
  simp only [chiLift, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hv]

private theorem alignFirst_mul_chiLift (S : TC.Sectors k D) (p : ℝ) :
    alignFirst S * chiLift k D p = chiLift k D p * alignFirst S := by
  simp only [alignFirst, alignCtrlPathProj, chiLift, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]

private theorem ctrlFlip_isHermitian (k D : ℕ) : (ctrlFlip k D).IsHermitian := by
  show (ctrlFlip k D)ᴴ = ctrlFlip k D
  have hX : (!![0, 1; 1, 0] : CMatrix (Fin 2))ᴴ = !![0, 1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  simp only [ctrlFlip, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hX]

private theorem ctrlFlip_mul_self (k D : ℕ) : ctrlFlip k D * ctrlFlip k D = 1 := by
  have hX : (!![0, 1; 1, 0] : CMatrix (Fin 2)) * !![0, 1; 1, 0] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [ctrlFlip, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hX, Matrix.one_kronecker_one]

private theorem refCtrlProj_isHermitian (k D : ℕ) (c : Fin 2) :
    (refCtrlProj k D c).IsHermitian := by
  show (refCtrlProj k D c)ᴴ = refCtrlProj k D c
  simp only [refCtrlProj, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    single_self_conjTranspose]

private theorem refCtrlProj_mul_self (k D : ℕ) (c : Fin 2) :
    refCtrlProj k D c * refCtrlProj k D c = refCtrlProj k D c := by
  simp only [refCtrlProj, ← Matrix.mul_kronecker_mul, Matrix.single_mul_single_same, mul_one]

private theorem refCtrlProj_mul_of_ne (k D : ℕ) {c c' : Fin 2} (h : c ≠ c') :
    refCtrlProj k D c * refCtrlProj k D c' = 0 := by
  simp only [refCtrlProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [Matrix.single_mul_single_of_ne (1 : ℂ) c c c' h, Matrix.zero_kronecker,
    Matrix.kronecker_zero]

private theorem refCtrlProj_add (k D : ℕ) :
    refCtrlProj k D 0 + refCtrlProj k D 1 = 1 := by
  simp only [refCtrlProj, ← Matrix.kronecker_add, ← Matrix.add_kronecker,
    single_zero_add_single_one, Matrix.one_kronecker_one]

private theorem out_kron_one_mul_refCtrlProj (k D : ℕ) (T : CMatrix (Fin 2 × Fin D)) (c : Fin 2) :
    (T ⊗ₖ (1 : CMatrix (Ref k))) * refCtrlProj k D c =
      refCtrlProj k D c * (T ⊗ₖ (1 : CMatrix (Ref k))) := by
  simp only [refCtrlProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

private theorem swapFR_mul_refCtrlProj (S : TC.Sectors k D) (c : Fin 2) :
    swapFR S * refCtrlProj k D c = refCtrlProj k D c * swapFR S := by
  refine swapFR_comm_of_conj S _ fun ⟨⟨C, i⟩, ⟨c0, r, h'⟩⟩ ⟨⟨C', i'⟩, ⟨c0', r', h''⟩⟩ => ?_
  simp only [swapFRFun, refCtrlProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.single_apply]
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl i' with ⟨x', h', u', rfl⟩ | ⟨j', rfl⟩ <;>
    (simp [and_comm, and_left_comm]; try (split_ifs <;> simp_all))

private theorem out_kron_one_mul_refCtrlProj_apply (T : CMatrix (Fin 2 × Fin D))
    (v : (Fin 2 × Fin D) × Ref k → ℂ) (o : Fin 2 × Fin D) (c' : Fin 2)
    (r : TC.Dat k × Fin 2) :
    ((T ⊗ₖ (1 : CMatrix (Ref k))) *ᵥ v) (o, (c', r)) =
      ∑ o' : Fin 2 × Fin D, T o o' * v (o', (c', r)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem refCtrlProj_mulVec_apply (c : Fin 2) (v : (Fin 2 × Fin D) × Ref k → ℂ)
    (o : Fin 2 × Fin D) (c' : Fin 2) (r : TC.Dat k × Fin 2) :
    (refCtrlProj k D c *ᵥ v) (o, (c', r)) = if c' = c then v (o, (c', r)) else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [refCtrlProj, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single o]
  · rw [Finset.sum_eq_single (c', r)]
    · by_cases hc : c' = c
      · subst hc; simp
      · simp [hc, Ne.symm hc]
    · intro ⟨c'', r''⟩ _ hne
      by_cases hr : r = r''
      · subst hr
        have hc : c' ≠ c'' := fun hc => hne (by subst hc; rfl)
        have hf : ¬ (c = c' ∧ c = c'') := fun h => hc (h.1.symm.trans h.2)
        simp [hf]
      · simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro o' _ ho'
    exact Finset.sum_eq_zero fun _ _ => by simp [ho'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem chiLift_mulVec_apply (p : ℝ) (v : (Fin 2 × Fin D) × Ref k → ℂ)
    (o : Fin 2 × Fin D) (c : Fin 2) (r : TC.Dat k × Fin 2) :
    (chiLift k D p *ᵥ v) (o, (c, r)) =
      chiVec p c * (star (chiVec p 0) * v (o, (0, r)) + star (chiVec p 1) * v (o, (1, r))) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [chiLift, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    Pi.star_apply]
  rw [Finset.sum_eq_single o]
  · simp only [if_true, one_mul, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, Fin.sum_univ_two]
    ring
  · intro o' _ ho'
    exact Finset.sum_eq_zero fun _ _ => by simp [ho'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem alignFirst_mul_ctrlFlip_mul_swapFR (S : TC.Sectors k D) :
    alignFirst S * ctrlFlip k D * swapFR S = alignSecond S := by
  have hX : (Matrix.single (0 : Fin 2) 0 (1 : ℂ)) * !![0, 1; 1, 0] = Matrix.single 0 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single_apply]
  have h1 : alignFirst S * ctrlFlip k D = alignCtrlShift k D * alignPathProj S .zero := by
    simp only [alignFirst, alignCtrlPathProj, ctrlFlip, alignCtrlShift, alignPathProj,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hX]
  rw [h1, Matrix.mul_assoc, ← swapFR_mul_alignPathProj, ← Matrix.mul_assoc, alignSecond]

private theorem alignFirst_mulVec_refCorr (S : TC.Sectors k D)
    (T₁ T₂ : CMatrix (Fin 2 × Fin D)) (v : (Fin 2 × Fin D) × Ref k → ℂ)
    (o : Fin 2 × Fin D) (c : Fin 2) (r : TC.Dat k × Fin 2) :
    (alignFirst S *ᵥ (refCorr S T₁ T₂ *ᵥ v)) (o, (c, r)) =
      if c = 0 then
        (alignFirst S *ᵥ ((T₁ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ v)) (o, (0, r))
      else
        (alignSecond S *ᵥ ((T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ v)) (o, (1, r)) := by
  have hmat : alignFirst S * refCorr S T₁ T₂ =
      (alignFirst S * (T₁ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ) * refCtrlProj k D 0 +
        (alignSecond S * (T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ) * refCtrlProj k D 1 := by
    simp only [refCorr, mul_add, ← Matrix.mul_assoc, alignFirst_mul_ctrlFlip_mul_swapFR]
  rw [Matrix.mulVec_mulVec, hmat, Matrix.add_mulVec, Pi.add_apply]
  have hblock : ∀ (M : CMatrix (Fin 2 × Fin D)) (c0 : Fin 2)
      (w : (Fin 2 × Fin D) × Ref k → ℂ),
      ((M ⊗ₖ (1 : CMatrix (Ref k))) *ᵥ (refCtrlProj k D c0 *ᵥ w)) (o, (c, r)) =
        if c = c0 then ((M ⊗ₖ (1 : CMatrix (Ref k))) *ᵥ w) (o, (c, r)) else 0 := by
    intro M c0 w
    rw [out_kron_one_mul_refCtrlProj_apply, out_kron_one_mul_refCtrlProj_apply]
    simp only [refCtrlProj_mulVec_apply]
    split_ifs <;> simp
  have hM₁ : alignFirst S * (T₁ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ =
      (((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) * T₁ᴴ) ⊗ₖ
        (1 : CMatrix (Ref k)) := by
    simp only [alignFirst, alignCtrlPathProj, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hswap : ∀ (c0 : Fin 2) (w : (Fin 2 × Fin D) × Ref k → ℂ),
      ((alignSecond S * (T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ * refCtrlProj k D c0) *ᵥ w) (o, (c, r)) =
      if c = c0 then
        (alignSecond S *ᵥ ((T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ w)) (o, (c, r))
      else 0 := by
    intro c0 w
    have hcomm : alignSecond S * (T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ * refCtrlProj k D c0 =
        refCtrlProj k D c0 * (alignSecond S * (T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ) := by
      have hs : alignSecond S * refCtrlProj k D c0 = refCtrlProj k D c0 * alignSecond S := by
        simp only [alignSecond, Matrix.mul_assoc]
        have hp : alignPathProj S .zero * refCtrlProj k D c0 =
            refCtrlProj k D c0 * alignPathProj S .zero := by
          simp only [alignPathProj, refCtrlProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
            Matrix.one_mul]
        have hc : alignCtrlShift k D * refCtrlProj k D c0 =
            refCtrlProj k D c0 * alignCtrlShift k D := by
          simp only [alignCtrlShift, refCtrlProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
            Matrix.one_mul]
        rw [hp, ← Matrix.mul_assoc (swapFR S), swapFR_mul_refCtrlProj, Matrix.mul_assoc,
          ← Matrix.mul_assoc (alignCtrlShift k D), hc]
        simp only [Matrix.mul_assoc]
      have ht : (T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ * refCtrlProj k D c0 =
          refCtrlProj k D c0 * (T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          out_kron_one_mul_refCtrlProj]
      rw [Matrix.mul_assoc, ht, ← Matrix.mul_assoc, hs, Matrix.mul_assoc]
    rw [hcomm, ← Matrix.mulVec_mulVec, refCtrlProj_mulVec_apply, ← Matrix.mulVec_mulVec]
  rw [← Matrix.mulVec_mulVec v, hM₁, hblock _ 0 v, ← hM₁, hswap 1 v]
  fin_cases c <;> simp [Matrix.mulVec_mulVec]

theorem refCorr_mem_unitaryGroup (S : TC.Sectors k D) {T₁ T₂ : CMatrix (Fin 2 × Fin D)}
    (hT₁ : T₁ ∈ Matrix.unitaryGroup (Fin 2 × Fin D) ℂ)
    (hT₂ : T₂ ∈ Matrix.unitaryGroup (Fin 2 × Fin D) ℂ) :
    refCorr S T₁ T₂ ∈ Matrix.unitaryGroup ((Fin 2 × Fin D) × Ref k) ℂ := by
  have hT₁' : T₁ * T₁ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hT₁
  have hT₂' : T₂ * T₂ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hT₂
  have hU₁ : (T₁ ⊗ₖ (1 : CMatrix (Ref k))) * (T₁ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hT₁', Matrix.mul_one, Matrix.one_kronecker_one]
  have hU₂ : (T₂ ⊗ₖ (1 : CMatrix (Ref k))) * (T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hT₂', Matrix.mul_one, Matrix.one_kronecker_one]
  have hcomm1 : (T₁ ⊗ₖ (1 : CMatrix (Ref k))) * refCtrlProj k D 0 =
      refCtrlProj k D 0 * (T₁ ⊗ₖ (1 : CMatrix (Ref k))) :=
    out_kron_one_mul_refCtrlProj k D T₁ 0
  have hcomm2 : (T₂ ⊗ₖ (1 : CMatrix (Ref k))) * refCtrlProj k D 1 =
      refCtrlProj k D 1 * (T₂ ⊗ₖ (1 : CMatrix (Ref k))) :=
    out_kron_one_mul_refCtrlProj k D T₂ 1
  have hcomm2' : (T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ * refCtrlProj k D 1 =
      refCtrlProj k D 1 * (T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      out_kron_one_mul_refCtrlProj]
  have hcf : ctrlFlip k D * refCtrlProj k D 1 = refCtrlProj k D 1 * ctrlFlip k D := by
    simp only [ctrlFlip, refCtrlProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  simp only [refCorr, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (refCtrlProj_isHermitian k D 0).eq,
    (refCtrlProj_isHermitian k D 1).eq, (swapFR_isHermitian S).eq,
    (ctrlFlip_isHermitian k D).eq, add_mul, mul_add]
  have ht00 : refCtrlProj k D 0 * (T₁ ⊗ₖ (1 : CMatrix (Ref k))) *
      ((T₁ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ * refCtrlProj k D 0) = refCtrlProj k D 0 := by
    calc _ = refCtrlProj k D 0 * ((T₁ ⊗ₖ (1 : CMatrix (Ref k))) *
            (T₁ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ) * refCtrlProj k D 0 := by
          simp only [Matrix.mul_assoc]
      _ = refCtrlProj k D 0 := by rw [hU₁, Matrix.mul_one, refCtrlProj_mul_self]
  have ht01 : refCtrlProj k D 0 * (T₁ ⊗ₖ (1 : CMatrix (Ref k))) *
      (ctrlFlip k D * swapFR S * (T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ * refCtrlProj k D 1) = 0 := by
    calc _ = (T₁ ⊗ₖ (1 : CMatrix (Ref k))) *
            (refCtrlProj k D 0 * refCtrlProj k D 1) *
            (ctrlFlip k D * swapFR S * (T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ) := by
          rw [← hcomm1]
          simp only [Matrix.mul_assoc]
          rw [hcomm2', ← Matrix.mul_assoc (swapFR S), swapFR_mul_refCtrlProj, Matrix.mul_assoc,
            ← Matrix.mul_assoc (ctrlFlip k D), hcf]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [refCtrlProj_mul_of_ne k D (by decide), Matrix.mul_zero, Matrix.zero_mul]
  have ht10 : refCtrlProj k D 1 * (T₂ ⊗ₖ (1 : CMatrix (Ref k))) * swapFR S * ctrlFlip k D *
      ((T₁ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ * refCtrlProj k D 0) = 0 := by
    calc _ = (T₂ ⊗ₖ (1 : CMatrix (Ref k))) * swapFR S * ctrlFlip k D *
            (T₁ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *
            (refCtrlProj k D 1 * refCtrlProj k D 0) := by
          rw [← hcomm2]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (refCtrlProj k D 1), ← swapFR_mul_refCtrlProj,
            Matrix.mul_assoc (swapFR S), ← Matrix.mul_assoc (refCtrlProj k D 1), ← hcf]
          have hc1 : (T₁ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ * refCtrlProj k D 1 =
              refCtrlProj k D 1 * (T₁ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ := by
            rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
              out_kron_one_mul_refCtrlProj]
          rw [Matrix.mul_assoc (ctrlFlip k D), ← Matrix.mul_assoc (refCtrlProj k D 1), ← hc1]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [refCtrlProj_mul_of_ne k D (by decide), Matrix.mul_zero]
  have ht11 : refCtrlProj k D 1 * (T₂ ⊗ₖ (1 : CMatrix (Ref k))) * swapFR S * ctrlFlip k D *
      (ctrlFlip k D * swapFR S * (T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ * refCtrlProj k D 1) =
      refCtrlProj k D 1 := by
    calc _ = refCtrlProj k D 1 * (T₂ ⊗ₖ (1 : CMatrix (Ref k))) * swapFR S *
            (ctrlFlip k D * ctrlFlip k D) * swapFR S *
            (T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ * refCtrlProj k D 1 := by
          simp only [Matrix.mul_assoc]
      _ = refCtrlProj k D 1 * (T₂ ⊗ₖ (1 : CMatrix (Ref k))) *
            (swapFR S * swapFR S) * (T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ * refCtrlProj k D 1 := by
          rw [ctrlFlip_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = refCtrlProj k D 1 * ((T₂ ⊗ₖ (1 : CMatrix (Ref k))) *
            (T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ) * refCtrlProj k D 1 := by
          rw [swapFR_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = refCtrlProj k D 1 := by rw [hU₂, Matrix.mul_one, refCtrlProj_mul_self]
  simp only [Matrix.mul_assoc] at ht00 ht01 ht10 ht11 ⊢
  rw [ht00, ht01, ht10, ht11, add_zero, zero_add, refCtrlProj_add]

theorem alignProj_isHermitian (S : TC.Sectors k D) (p : ℝ) (T₁ T₂ : CMatrix (Fin 2 × Fin D)) :
    (alignProj S p T₁ T₂).IsHermitian := by
  show (alignProj S p T₁ T₂)ᴴ = alignProj S p T₁ T₂
  have h1 : (alignFirst S)ᴴ = alignFirst S := (alignCtrlPathProj_isHermitian S 0).eq
  simp only [alignProj, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (chiLift_isHermitian k D p).eq, h1, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (chiLift k D p), ← alignFirst_mul_chiLift S p, Matrix.mul_assoc]

theorem alignProj_mul_self (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {T₁ T₂ : CMatrix (Fin 2 × Fin D)} (hT₁ : T₁ ∈ Matrix.unitaryGroup (Fin 2 × Fin D) ℂ)
    (hT₂ : T₂ ∈ Matrix.unitaryGroup (Fin 2 × Fin D) ℂ) :
    alignProj S p T₁ T₂ * alignProj S p T₁ T₂ = alignProj S p T₁ T₂ := by
  have hRR : refCorr S T₁ T₂ * (refCorr S T₁ T₂)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (refCorr_mem_unitaryGroup S hT₁ hT₂)
  have hP2 : (alignFirst S * chiLift k D p) * (alignFirst S * chiLift k D p) =
      alignFirst S * chiLift k D p := by
    calc _ = (alignFirst S * alignFirst S) * (chiLift k D p * chiLift k D p) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (chiLift k D p), ← alignFirst_mul_chiLift]
          simp only [Matrix.mul_assoc]
      _ = alignFirst S * chiLift k D p := by
          rw [alignFirst, alignCtrlPathProj_mul_self, chiLift_mul_self k D hp]
  calc alignProj S p T₁ T₂ * alignProj S p T₁ T₂
      = (refCorr S T₁ T₂)ᴴ * (alignFirst S * chiLift k D p) *
          (refCorr S T₁ T₂ * (refCorr S T₁ T₂)ᴴ) * (alignFirst S * chiLift k D p) *
          refCorr S T₁ T₂ := by simp only [alignProj, Matrix.mul_assoc]
    _ = (refCorr S T₁ T₂)ᴴ *
          ((alignFirst S * chiLift k D p) * (alignFirst S * chiLift k D p)) *
          refCorr S T₁ T₂ := by rw [hRR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = alignProj S p T₁ T₂ := by rw [hP2, alignProj]

private theorem idealBranch_apply_congr_ref_align {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] (VA : Matrix (Fin D × LA) (Fin D) ℂ)
    (VB : Matrix (Fin D × LB) (Fin D) ℂ) {ψ φ : (Fin 2 × Fin D) × Ref k → ℂ} {r r' : Ref k}
    (h : ∀ x, ψ (x, r) = φ (x, r')) (ab : LA × LB) (x : Fin 2 × Fin D) :
    idealBranch VA VB ψ ab (x, r) = idealBranch VA VB φ ab (x, r') := by
  simp only [idealBranch, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by rw [h (c, i)]

private theorem alignFirst_mulVec_congr_c (S : TC.Sectors k D) (T : CMatrix (Fin 2 × Fin D))
    {w w' : (Fin 2 × Fin D) × Ref k → ℂ} {c c' : Fin 2} {a : ℂ}
    (h : ∀ o r, w (o, (c, r)) = a * w' (o, (c', r)))
    (o : Fin 2 × Fin D) (r : TC.Dat k × Fin 2) :
    (alignFirst S *ᵥ ((T ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ w)) (o, (c, r)) =
      a * (alignFirst S *ᵥ ((T ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ w')) (o, (c', r)) := by
  have hM : alignFirst S * (T ⊗ₖ (1 : CMatrix (Ref k)))ᴴ =
      (((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) * Tᴴ) ⊗ₖ
        (1 : CMatrix (Ref k)) := by
    simp only [alignFirst, alignCtrlPathProj, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM, out_kron_one_mul_refCtrlProj_apply,
    out_kron_one_mul_refCtrlProj_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun o' _ => by rw [h o' r]; ring

private theorem alignSecond_mulVec_congr_c' (S : TC.Sectors k D) (T : CMatrix (Fin 2 × Fin D))
    {w w' : (Fin 2 × Fin D) × Ref k → ℂ} {c c' : Fin 2} {a : ℂ}
    (h : ∀ o r, w (o, (c, r)) = a * w' (o, (c', r)))
    (o : Fin 2 × Fin D) (r : TC.Dat k × Fin 2) :
    (alignSecond S *ᵥ ((T ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ w)) (o, (c, r)) =
      a * (alignSecond S *ᵥ ((T ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ w')) (o, (c', r)) := by
  have h1 : ∀ (u : (Fin 2 × Fin D) × Ref k → ℂ) (o0 : Fin 2 × Fin D) (c0 : Fin 2)
      (r0 : TC.Dat k × Fin 2),
      (alignSecond S *ᵥ u) (o0, (c0, r0)) =
        (alignCtrlShift k D *ᵥ (swapFR S *ᵥ (alignPathProj S .zero *ᵥ u))) (o0, (c0, r0)) := by
    intro u o0 c0 r0
    rw [alignSecond, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hT : ∀ o0 r0,
      ((T ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ w) (o0, (c, r0)) =
        a * ((T ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ w') (o0, (c', r0)) := by
    intro o0 r0
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      out_kron_one_mul_refCtrlProj_apply, out_kron_one_mul_refCtrlProj_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun o' _ => by rw [h o' r0]; ring
  have hP : ∀ o0 r0,
      (alignPathProj S .zero *ᵥ ((T ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ w)) (o0, (c, r0)) =
        a * (alignPathProj S .zero *ᵥ ((T ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ w')) (o0, (c', r0)) := by
    intro o0 r0
    have heq : alignPathProj S .zero =
        ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) ⊗ₖ (1 : CMatrix (Ref k)) := rfl
    rw [heq, out_kron_one_mul_refCtrlProj_apply, out_kron_one_mul_refCtrlProj_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun o' _ => by rw [hT o' r0]; ring
  have hS : ∀ o0 r0,
      (swapFR S *ᵥ (alignPathProj S .zero *ᵥ ((T ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ w))) (o0, (c, r0)) =
        a * (swapFR S *ᵥ (alignPathProj S .zero *ᵥ ((T ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ w'))) (o0, (c', r0)) := by
    intro o0 r0
    rw [swapFR_mulVec, swapFR_mulVec]
    exact hP (o0.1, S.setData o0.2 r0.1) ((S.data o0.2).getD r0.1, r0.2)
  rw [h1, h1]
  have heqC : alignCtrlShift k D =
      ((Matrix.single 0 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ (1 : CMatrix (Ref k)) := rfl
  rw [heqC, out_kron_one_mul_refCtrlProj_apply, out_kron_one_mul_refCtrlProj_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun o' _ => by rw [hS o' r]; ring

/-- **The ideal value of `Q` is zero** (C35 steps 2-3): on path 0 with control `0` the ideal
control reference of every branch is proportional to `√(1-p)|0⟩ + |1⟩`, orthogonal to `χ`. -/
theorem ideal_alignProj (S : TC.Sectors k D) {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] {VA : Matrix (Fin D × LA) (Fin D) ℂ}
    {VB : Matrix (Fin D × LB) (Fin D) ℂ} (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (p : ℝ)
    (T₁ T₂ : CMatrix (Fin 2 × Fin D))
    (hid : ∀ ab : LA × LB,
      alignFirst S *ᵥ ((T₁ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ
          idealBranch VA VB (basisInput S false) ab) =
        (Real.sqrt (1 - p) : ℂ) • (alignSecond S *ᵥ ((T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ
          idealBranch VA VB (basisInput S true) ab))) :
    (alignProj S p T₁ T₂ * idealOut hA hB (bellInput S)).trace = 0 := by
  rw [ideal_expect hA hB (bellInput S) (alignProj S p T₁ T₂)]
  refine Finset.sum_eq_zero fun ab _ => ?_
  set w := idealBranch VA VB (bellInput S) ab
  set v := alignFirst S *ᵥ (refCorr S T₁ T₂ *ᵥ w)
  have heq : star w ⬝ᵥ (alignProj S p T₁ T₂ *ᵥ w) = star v ⬝ᵥ (chiLift k D p *ᵥ v) := by
    calc star w ⬝ᵥ (alignProj S p T₁ T₂ *ᵥ w)
        = star w ⬝ᵥ ((refCorr S T₁ T₂)ᴴ *ᵥ (alignFirst S *ᵥ (chiLift k D p *ᵥ
            (alignFirst S *ᵥ (refCorr S T₁ T₂ *ᵥ w))))) := by
          have hp2 : alignFirst S * chiLift k D p =
              alignFirst S * chiLift k D p * alignFirst S := by
            rw [Matrix.mul_assoc, ← alignFirst_mul_chiLift, ← Matrix.mul_assoc,
              alignFirst, alignCtrlPathProj_mul_self]
          unfold alignProj
          rw [hp2]
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = star v ⬝ᵥ (chiLift k D p *ᵥ v) := by
          have h1 : star w ᵥ* (refCorr S T₁ T₂)ᴴ = star (refCorr S T₁ T₂ *ᵥ w) :=
            (Matrix.star_mulVec _ _).symm
          have h2 : star (refCorr S T₁ T₂ *ᵥ w) ᵥ* alignFirst S = star v := by
            have hh : (alignFirst S)ᴴ = alignFirst S := (alignCtrlPathProj_isHermitian S 0).eq
            calc star (refCorr S T₁ T₂ *ᵥ w) ᵥ* alignFirst S
                = star (refCorr S T₁ T₂ *ᵥ w) ᵥ* (alignFirst S)ᴴ := by rw [hh]
              _ = star v := (Matrix.star_mulVec _ _).symm
          rw [Matrix.dotProduct_mulVec, h1, Matrix.dotProduct_mulVec, h2]
  rw [heq]
  have hv0 : ∀ o r, v (o, (0, r)) = (Real.sqrt 2 : ℂ)⁻¹ *
      (alignFirst S *ᵥ ((T₁ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ
        idealBranch VA VB (basisInput S false) ab)) (o, (0, r)) := by
    intro o r
    dsimp only [v]
    rw [alignFirst_mulVec_refCorr, if_pos rfl]
    refine alignFirst_mulVec_congr_c S T₁ (fun o' r' => ?_) o r
    have h := idealBranch_apply_congr_ref_align VA VB
      (ψ := bellInput S) (φ := (Real.sqrt 2 : ℂ)⁻¹ • basisInput S false)
      (r := (0, r')) (r' := (0, r'))
      (fun ⟨C, j⟩ => by simp [bellInput, basisInput, orderCtrl]) ab o'
    simpa [idealBranch, Matrix.mulVec_smul] using h
  have hv1 : ∀ o r, v (o, (1, r)) = (Real.sqrt 2 : ℂ)⁻¹ *
      (alignSecond S *ᵥ ((T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ
        idealBranch VA VB (basisInput S true) ab)) (o, (0, r)) := by
    intro o r
    dsimp only [v]
    rw [alignFirst_mulVec_refCorr, if_neg (by decide)]
    refine alignSecond_mulVec_congr_c' S T₂ (fun o' r' => ?_) o r
    have h := idealBranch_apply_congr_ref_align VA VB
      (ψ := bellInput S) (φ := (Real.sqrt 2 : ℂ)⁻¹ • basisInput S true)
      (r := (1, r')) (r' := (0, r'))
      (fun ⟨C, j⟩ => by simp [bellInput, basisInput, orderCtrl]) ab o'
    simpa [idealBranch, Matrix.mulVec_smul] using h
  have hrel : ∀ o r, v (o, (0, r)) = (Real.sqrt (1 - p) : ℂ) * v (o, (1, r)) := by
    intro o r
    rw [hv0, hv1, hid ab, Pi.smul_apply, smul_eq_mul]
    ring
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun o _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun r _ => ?_
  simp only [Pi.star_apply, chiLift_mulVec_apply]
  have hz : star (chiVec p 0) * v (o, (0, r)) + star (chiVec p 1) * v (o, (1, r)) = 0 := by
    rw [hrel o r, ← mul_assoc, ← add_mul, chiVec_orth, zero_mul]
  rw [hz, mul_zero, mul_zero]

private theorem norm_sq_mulVec_of_unitary {α : Type*} [Fintype α] [DecidableEq α]
    {U : CMatrix α} (hU : U ∈ Matrix.unitaryGroup α ℂ) (v : α → ℂ) :
    ∑ i, ‖(U *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have h1 : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hd : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v :=
    calc star (U *ᵥ v) ⬝ᵥ (U *ᵥ v)
        = (star v ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ v) := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = star v ⬝ᵥ ((Uᴴ * U) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = star v ⬝ᵥ v := by rw [h1, Matrix.one_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul'] at hd
  exact_mod_cast hd

private theorem norm_alignProj_vec (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {T₁ T₂ : CMatrix (Fin 2 × Fin D)} (hT₁ : T₁ ∈ Matrix.unitaryGroup (Fin 2 × Fin D) ℂ)
    (hT₂ : T₂ ∈ Matrix.unitaryGroup (Fin 2 × Fin D) ℂ)
    (vB vf vs : (Fin 2 × Fin D) × Ref k → ℂ)
    (h0 : ∀ o r, vB (o, (0, r)) = (Real.sqrt 2 : ℂ)⁻¹ * vf (o, (0, r)))
    (h1 : ∀ o r, vB (o, (1, r)) = (Real.sqrt 2 : ℂ)⁻¹ * vs (o, (0, r)))
    (hf1 : ∀ o r, vf (o, (1, r)) = 0) (hs1 : ∀ o r, vs (o, (1, r)) = 0) :
    ∑ x, ‖(alignProj S p T₁ T₂ *ᵥ vB) x‖ ^ 2 =
      (2 * (2 - p))⁻¹ * ∑ x, ‖(alignFirst S *ᵥ ((T₁ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ vf) -
        (Real.sqrt (1 - p) : ℂ) •
          (alignSecond S *ᵥ ((T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ vs))) x‖ ^ 2 := by
  have hRh : (refCorr S T₁ T₂)ᴴ ∈ Matrix.unitaryGroup ((Fin 2 × Fin D) × Ref k) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (refCorr_mem_unitaryGroup S hT₁ hT₂)
  set v := alignFirst S *ᵥ (refCorr S T₁ T₂ *ᵥ vB)
  have hproj_eq : alignProj S p T₁ T₂ *ᵥ vB = (refCorr S T₁ T₂)ᴴ *ᵥ (chiLift k D p *ᵥ v) := by
    have hp2 : alignFirst S * chiLift k D p = chiLift k D p * alignFirst S :=
      alignFirst_mul_chiLift S p
    simp only [alignProj, hp2, Matrix.mulVec_mulVec, Matrix.mul_assoc, v]
  rw [hproj_eq, norm_sq_mulVec_of_unitary hRh]
  set w1 := alignFirst S *ᵥ ((T₁ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ vf)
  set w2 := alignSecond S *ᵥ ((T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ vs)
  have hv0 : ∀ o r, v (o, (0, r)) = (Real.sqrt 2 : ℂ)⁻¹ * w1 (o, (0, r)) := fun o r => by
    dsimp only [v]
    rw [alignFirst_mulVec_refCorr, if_pos rfl]
    exact alignFirst_mulVec_congr_c S T₁ h0 o r
  have hv1 : ∀ o r, v (o, (1, r)) = (Real.sqrt 2 : ℂ)⁻¹ * w2 (o, (0, r)) := fun o r => by
    dsimp only [v]
    rw [alignFirst_mulVec_refCorr, if_neg (by decide)]
    exact alignSecond_mulVec_congr_c' S T₂ h1 o r
  have hw1_1 : ∀ o r, w1 (o, (1, r)) = 0 := fun o r => by
    have h := alignFirst_mulVec_congr_c S T₁ (a := 0) (w := vf) (w' := vf) (c := 1) (c' := 1)
      (fun o' r' => by simp [hf1 o' r']) o r
    simpa only [zero_mul] using h
  have hw2_1 : ∀ o r, w2 (o, (1, r)) = 0 := fun o r => by
    have h := alignSecond_mulVec_congr_c' S T₂ (a := 0) (w := vs) (w' := vs) (c := 1) (c' := 1)
      (fun o' r' => by simp [hs1 o' r']) o r
    simpa only [zero_mul] using h
  have hnorm_sc : ‖((Real.sqrt (2 - p) : ℝ) : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹‖ ^ 2 =
      (2 * (2 - p))⁻¹ := by
    rw [norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by linarith [hp.2] : (0 : ℝ) ≤ 2 - p),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← mul_inv, mul_comm (2 - p) 2]
  have hchi_sum : ∀ o r,
      ∑ c : Fin 2, ‖(chiLift k D p *ᵥ v) (o, (c, r))‖ ^ 2 =
        (2 * (2 - p))⁻¹ * ‖(w1 - (Real.sqrt (1 - p) : ℂ) • w2) (o, (0, r))‖ ^ 2 := by
    intro o r
    have hval : ∀ c : Fin 2, (chiLift k D p *ᵥ v) (o, (c, r)) =
        chiVec p c * ((((Real.sqrt (2 - p) : ℝ) : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
          (w1 - (Real.sqrt (1 - p) : ℂ) • w2) (o, (0, r))) := fun c => by
      rw [chiLift_mulVec_apply, hv0 o r, hv1 o r]
      simp only [chiVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        star_neg, star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [hval, norm_mul, mul_pow]
    rw [← Finset.sum_mul, chiVec_normSq_sum hp, one_mul, ← mul_pow, ← norm_mul, hnorm_sc]
  have hlhs : ∑ x, ‖(chiLift k D p *ᵥ v) x‖ ^ 2 =
      (2 * (2 - p))⁻¹ * ∑ o : Fin 2 × Fin D, ∑ r : TC.Dat k × Fin 2,
        ‖(w1 - (Real.sqrt (1 - p) : ℂ) • w2) (o, (0, r))‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := TC.Dat k × Fin 2)]
    calc ∑ o : Fin 2 × Fin D, ∑ c : Fin 2, ∑ r : TC.Dat k × Fin 2,
            ‖(chiLift k D p *ᵥ v) (o, (c, r))‖ ^ 2
        = ∑ o : Fin 2 × Fin D, ∑ r : TC.Dat k × Fin 2, ∑ c : Fin 2,
            ‖(chiLift k D p *ᵥ v) (o, (c, r))‖ ^ 2 :=
          Finset.sum_congr rfl fun o _ => Finset.sum_comm
      _ = ∑ o : Fin 2 × Fin D, ∑ r : TC.Dat k × Fin 2,
            (2 * (2 - p))⁻¹ * ‖(w1 - (Real.sqrt (1 - p) : ℂ) • w2) (o, (0, r))‖ ^ 2 := by
          simp_rw [hchi_sum]
      _ = (2 * (2 - p))⁻¹ * ∑ o : Fin 2 × Fin D, ∑ r : TC.Dat k × Fin 2,
            ‖(w1 - (Real.sqrt (1 - p) : ℂ) • w2) (o, (0, r))‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]
  have hrhs : ∑ x, ‖(w1 - (Real.sqrt (1 - p) : ℂ) • w2) x‖ ^ 2 =
      ∑ o : Fin 2 × Fin D, ∑ r : TC.Dat k × Fin 2,
        ‖(w1 - (Real.sqrt (1 - p) : ℂ) • w2) (o, (0, r))‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := TC.Dat k × Fin 2), Fin.sum_univ_two]
    simp [Pi.sub_apply, Pi.smul_apply, hw1_1, hw2_1]
  rw [hlhs, hrhs]

/-- **The circuit value of `Q`** (C35 step 4): `‖(Q ⊗ 1) v_Bell‖² =
(2(2-p))⁻¹ ‖Π^C_0 Π w_first - √(1-p) |0⟩⟨1|_C S Π w_second‖²`. -/
theorem norm_alignProj_final (S : TC.Sectors k D)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {LA LB : Type} [Fintype LA]
    [DecidableEq LA] [Fintype LB] [DecidableEq LB] (VA : Matrix (Fin D × LA) (Fin D) ℂ)
    (VB : Matrix (Fin D × LB) (Fin D) ℂ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {T₁ T₂ : CMatrix (Fin 2 × Fin D)} (hT₁ : T₁ ∈ Matrix.unitaryGroup (Fin 2 × Fin D) ℂ)
    (hT₂ : T₂ ∈ Matrix.unitaryGroup (Fin 2 × Fin D) ℂ) :
    ∑ ω, ‖(outRefOp P LA LB (alignProj S p T₁ T₂) *ᵥ final P VA VB (bellInput S)) ω‖ ^ 2 =
      (2 * (2 - p))⁻¹ * ∑ ω, ‖(outRefOp P LA LB (alignFirst S) *ᵥ
          ((outRefOp P LA LB (T₁ ⊗ₖ (1 : CMatrix (Ref k))))ᴴ *ᵥ
            final P VA VB (basisInput S false)) -
        (Real.sqrt (1 - p) : ℂ) • (outRefOp P LA LB (alignSecond S) *ᵥ
          ((outRefOp P LA LB (T₂ ⊗ₖ (1 : CMatrix (Ref k))))ᴴ *ᵥ
            final P VA VB (basisInput S true)))) ω‖ ^ 2 := by
  let e : OmegaOut P (Ref k) LA LB ≃
      ((Fin 2 × Fin D) × Ref k) × (P.Junk × TC.Env P.L (LA ⊕ LB)) :=
    { toFun := fun ⟨⟨o, z⟩, r, κ⟩ => ((o, r), (z, κ))
      invFun := fun ⟨⟨o, r⟩, ⟨z, κ⟩⟩ => ((o, z), r, κ)
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hout_mulVec : ∀ (M : CMatrix ((Fin 2 × Fin D) × Ref k))
      (u : OmegaOut P (Ref k) LA LB → ℂ) (x : (Fin 2 × Fin D) × Ref k)
      (a : P.Junk × TC.Env P.L (LA ⊕ LB)),
      (outRefOp P LA LB M *ᵥ u) (e.symm (x, a)) = (M *ᵥ fun y => u (e.symm (y, a))) x := by
    intro M u ⟨o, r⟩ ⟨z, κ⟩
    simp only [Matrix.mulVec, dotProduct]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right, Finset.sum_eq_single (z, κ)]
    · refine Finset.sum_congr rfl fun ⟨o', r'⟩ _ => by simp [e, outRefOp_apply]
    · intro ⟨z', κ'⟩ _ hne
      exact Finset.sum_eq_zero fun ⟨o', r'⟩ _ => by
        have hf : ¬ (z = z' ∧ κ = κ') := fun h => hne (by rw [h.1, h.2])
        simp [e, outRefOp_apply, hf]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← e.symm.sum_comp, ← e.symm.sum_comp]
  rw [Fintype.sum_prod_type_right (α₁ := (Fin 2 × Fin D) × Ref k)
        (α₂ := P.Junk × TC.Env P.L (LA ⊕ LB))]
  rw [Fintype.sum_prod_type_right (α₁ := (Fin 2 × Fin D) × Ref k)
        (α₂ := P.Junk × TC.Env P.L (LA ⊕ LB))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨z, κ⟩ _ => ?_
  have h1 : ∀ x, (outRefOp P LA LB (alignProj S p T₁ T₂) *ᵥ final P VA VB (bellInput S))
      (e.symm (x, (z, κ))) =
      (alignProj S p T₁ T₂ *ᵥ fun y => final P VA VB (bellInput S) (e.symm (y, (z, κ)))) x :=
    fun x => hout_mulVec _ _ x (z, κ)
  have h2 : ∀ x, (outRefOp P LA LB (alignFirst S) *ᵥ
        ((outRefOp P LA LB (T₁ ⊗ₖ (1 : CMatrix (Ref k))))ᴴ *ᵥ
          final P VA VB (basisInput S false)) -
      (Real.sqrt (1 - p) : ℂ) • (outRefOp P LA LB (alignSecond S) *ᵥ
        ((outRefOp P LA LB (T₂ ⊗ₖ (1 : CMatrix (Ref k))))ᴴ *ᵥ
          final P VA VB (basisInput S true)))) (e.symm (x, (z, κ))) =
      (alignFirst S *ᵥ ((T₁ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ
          fun y => final P VA VB (basisInput S false) (e.symm (y, (z, κ)))) -
        (Real.sqrt (1 - p) : ℂ) • (alignSecond S *ᵥ ((T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ
          fun y => final P VA VB (basisInput S true) (e.symm (y, (z, κ)))))) x := by
    intro x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, outRefOp_conjTranspose,
      Matrix.mulVec_mulVec, outRefOp_mul, hout_mulVec]
  simp_rw [h1, h2]
  exact norm_alignProj_vec S hp hT₁ hT₂
    (fun y => final P VA VB (bellInput S) (e.symm (y, (z, κ))))
    (fun y => final P VA VB (basisInput S false) (e.symm (y, (z, κ))))
    (fun y => final P VA VB (basisInput S true) (e.symm (y, (z, κ))))
    (fun o r => bellInput_split P VA VB S false (o, z) r κ)
    (fun o r => bellInput_split P VA VB S true (o, z) r κ)
    (fun o r => final_basisInput_of_ne P VA VB S false (by decide) (o, z) r κ)
    (fun o r => final_basisInput_of_ne P VA VB S true (by decide) (o, z) r κ)

end LCAlignmentAux

section Generic

variable {k D : ℕ}

/-- **C35, generic form** (`eq:alignment`, LApp `[H2]`; FL-16): let `T₁`, `T₂` be unitary
corrections on control ⊗ target (acting as `T_π ⊗ 1` on output ⊗ reference) such that every
ideal branch aligns, `Π^C_0 Π T₁ᴴ K_{ab} ψ_first = √(1-p) |0⟩⟨1|_C S Π T₂ᴴ K_{ab} ψ_second`.
Then the corrected purified outputs `w_π = (T_π ⊗ 1)ᴴ v_π` align:
`∑ ‖Π^C_0 Π w_first - √(1-p) |0⟩⟨1|_C S Π w_second‖² ≤ 2(2-p) ε`. -/
theorem alignment_sq_gen [NeZero D] {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε : ℝ}
    (hP : P.ErrLE ε) (S : TC.Sectors k D) {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] {VA : Matrix (Fin D × LA) (Fin D) ℂ}
    {VB : Matrix (Fin D × LB) (Fin D) ℂ} (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {T₁ T₂ : CMatrix (Fin 2 × Fin D)}
    (hT₁ : T₁ ∈ Matrix.unitaryGroup (Fin 2 × Fin D) ℂ)
    (hT₂ : T₂ ∈ Matrix.unitaryGroup (Fin 2 × Fin D) ℂ)
    (hid : ∀ ab : LA × LB,
      alignFirst S *ᵥ ((T₁ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ
          idealBranch VA VB (basisInput S false) ab) =
        (Real.sqrt (1 - p) : ℂ) • (alignSecond S *ᵥ ((T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ
          idealBranch VA VB (basisInput S true) ab))) :
    ∑ ω, ‖(outRefOp P LA LB (alignFirst S) *ᵥ
          ((outRefOp P LA LB (T₁ ⊗ₖ (1 : CMatrix (Ref k))))ᴴ *ᵥ
            final P VA VB (basisInput S false)) -
        (Real.sqrt (1 - p) : ℂ) • (outRefOp P LA LB (alignSecond S) *ᵥ
          ((outRefOp P LA LB (T₂ ⊗ₖ (1 : CMatrix (Ref k))))ᴴ *ᵥ
            final P VA VB (basisInput S true)))) ω‖ ^ 2 ≤ 2 * (2 - p) * ε := by
  have h := projector_test_norm hP (refEmb S) hA hB (bellInput_norm S)
    (LCAlignmentAux.alignProj S p T₁ T₂) (LCAlignmentAux.alignProj_isHermitian S p T₁ T₂)
    (LCAlignmentAux.alignProj_mul_self S hp hT₁ hT₂)
    (LCAlignmentAux.ideal_alignProj S hA hB p T₁ T₂ hid)
  have h2 : (0 : ℝ) < 2 * (2 - p) := by linarith [hp.2]
  rw [LCAlignmentAux.norm_alignProj_final S P VA VB hp hT₁ hT₂, inv_mul_le_iff₀ h2] at h
  exact h

/-- **C35, generic form (pointwise)**: same as `alignment_sq_gen` from the single-pair error bound
`P.error (TC.krausOf VA) (TC.krausOf VB) ≤ ε`. -/
theorem alignment_sq_gen_of_error [NeZero D] {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    {ε : ℝ} (S : TC.Sectors k D) {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] {VA : Matrix (Fin D × LA) (Fin D) ℂ}
    {VB : Matrix (Fin D × LB) (Fin D) ℂ} (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (hP : P.error (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
      (TC.krausOf_complete hB) ≤ ε) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {T₁ T₂ : CMatrix (Fin 2 × Fin D)}
    (hT₁ : T₁ ∈ Matrix.unitaryGroup (Fin 2 × Fin D) ℂ)
    (hT₂ : T₂ ∈ Matrix.unitaryGroup (Fin 2 × Fin D) ℂ)
    (hid : ∀ ab : LA × LB,
      alignFirst S *ᵥ ((T₁ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ
          idealBranch VA VB (basisInput S false) ab) =
        (Real.sqrt (1 - p) : ℂ) • (alignSecond S *ᵥ ((T₂ ⊗ₖ (1 : CMatrix (Ref k)))ᴴ *ᵥ
          idealBranch VA VB (basisInput S true) ab))) :
    ∑ ω, ‖(outRefOp P LA LB (alignFirst S) *ᵥ
          ((outRefOp P LA LB (T₁ ⊗ₖ (1 : CMatrix (Ref k))))ᴴ *ᵥ
            final P VA VB (basisInput S false)) -
        (Real.sqrt (1 - p) : ℂ) • (outRefOp P LA LB (alignSecond S) *ᵥ
          ((outRefOp P LA LB (T₂ ⊗ₖ (1 : CMatrix (Ref k))))ᴴ *ᵥ
            final P VA VB (basisInput S true)))) ω‖ ^ 2 ≤ 2 * (2 - p) * ε := by
  have h := projector_test_norm_of_error (refEmb S) hA hB hP (bellInput_norm S)
    (LCAlignmentAux.alignProj S p T₁ T₂) (LCAlignmentAux.alignProj_isHermitian S p T₁ T₂)
    (LCAlignmentAux.alignProj_mul_self S hp hT₁ hT₂)
    (LCAlignmentAux.ideal_alignProj S hA hB p T₁ T₂ hid)
  have h2 : (0 : ℝ) < 2 * (2 - p) := by linarith [hp.2]
  rw [LCAlignmentAux.norm_alignProj_final S P VA VB hp hT₁ hT₂, inv_mul_le_iff₀ h2] at h
  exact h

end Generic

end

end Indefinite.LC
