import Indefinite.LCFamily1A
import Indefinite.LCErrorTests
import Indefinite.TCParams

/-!
# The regime-1 family (`LCFamily1`)

The lower-bound family of regime 1 (LC D11, LApp Def B.2) with two lists: box `A` with return
probability `p_A` and overlap `η_A`, box `B` with `p_B`, `η_B` and activation probability `r`,
built from the generic box `box1` of `LCFamily1A` (re-exported).  This file adds the data fields
of the labels (`TC.HasData`), the hidden parameters `Theta1` with their Haar law, the boxes
`boxA1`, `boxB1`, the family `fam1` (`LC.Family`, D8) and its instances `famLow` (from
`TC.LowParams`) and `fam1Eq` (equal budgets), and the variations of the terminal pairs (D9) with
the derivative insertion form of the flowed boxes.

**Paper.** Appendix B, `sec:both` (`force.tex`): the boxes, with independent Haar pairs
`U_0, U_1` at the boxes and `X, Y, Z` the leading `n × n` blocks of independent Haar unitaries of
size `2n` (`n + r_h` in `app:locations`); `app:separate` (`unequal.tex`): two lists, `p_x = δ/x`,
`η_x = γ x^{-1/2} (βc)^{-1/4}`, and the second box active with probability `r = c/b` at each
call, the identity otherwise; `app:variation` (`eq:family`): inputs on `⊥` are independent of all
hidden gates.

**Plan.** Tier C outline 5.3, row `LCFamily1` ("separate `(p_A, η_A)` and `(p_B, η_B)`;
activation flag at `B` ([S4]); boxes as `EnvBox`; `⊥` and unused levels independent of `θ`
(FL-5)"), 3.3 (`VA θ = (box θ).iso`; `HasData`), 5.9 (the fixed-error family reuses the
environment vectors); lower-bound outline D9, D11, C25, C28 and §5.4 (`LCFamily1`: `Theta1`,
`Lab1`, `boxA1`, `boxB1`, `boxA1_iso`, `boxB1_iso`, `fam1`, `uFlow_box`); lower-bound appendix outline
Def B.2, [L1] (`cross_inner_A`, `cross_inner_B`), [S4] and FL-18, FL-22, FL-39.

## Conventions

* **Labels and data.** Both boxes have the labels `Lab1 k κ`.  Following `TCRegisters`, the input
  field of `tagP j v` is `j` and its output field `v`; for `tagC u a` they are `u` and `a`; no other
  label carries data.  So `op1 (slotIn s) 1` is the projector onto the tagged calls at slot `s`
  (C28: "tagged slot events are the projectors `|tagP⟩⟨tagP|` and `|tagC⟩⟨tagC|`").
* **Hidden parameters.** `Theta1 k κ = TC.HiddenTriple (Dat k) κ × (Pair (Dat k) × Pair (Dat k))`
  (the `TCHaarBlocks` convention `HiddenTriple × Ω`): `θ.Xh = X̂`, `θ.Yh = Ŷ`, `θ.Zh = Ẑ`,
  `θ.UA = U` (terminal pair of `A`), `θ.VB = V` (terminal pair of `B`); `θ.X`, `θ.Y`, `θ.Z` are
  the visible blocks.  The law `mu1 k κ` is the product of the Haar measures.  `κ = Dat k`
  (`r_h = n`) in `sec:both`; `κ` is a parameter for the fixed-error family.
* **Boxes.** `boxA1 S p η θ = box1 S p η 1 X̂ Ẑ U` and
  `boxB1 S p η r θ = box1 S p η r Ŷ Ẑᵀ V` (D11: the same `Ẑ`, through its columns at `B`).
  The family's isometries are `VA θ = (boxA1 S p_A η_A θ).iso` and
  `VB θ = (boxB1 S p_B η_B r θ).iso` (master plan R15).
* **Two lists.** `famLow S P` takes `p_A = p_β`, `η_A = η_β`, `p_B = p_c`, `η_B = η_c` and the
  activation `r` of `P : TC.LowParams cs k`, with `κ = Dat k`.  The equal-budget family of
  Lemma 9 is `fam1Eq S p η = fam1 (Dat k) S p η p η 1` (`p = δ/b`, `η = γ/b`).
* **Variations** (D9, FL-18). `uFlow H z` multiplies `U_h` by `e^{iz(-1)^h H}` on the right
  (`pauliRightFlow`), `vFlow H z` does the same to `V_h`; they preserve `mu1`.  On the box they act
  by the output rotation `outRot S T G = ∑_h Π_0 ⊗ |h⟩⟨h| ⊗ T_h G_h T_hᴴ + (1 - Π_0)` on the
  labels of active calls (`activeProj = 1 - idleProj`); an inactive call is unchanged.  The
  generator is `outGen S T H = ∑_h Π_0 ⊗ |h⟩⟨h| ⊗ (-1)^h T_h H T_hᴴ`.  `uFlowOf π` (the flow of
  the returning box: `U` at `A` when `A` returns, `V` at `B` when `B` returns) is left to
  `TCInterfaces`.

## Main statements

* `Lab1.inLens_lawful`, `Lab1.outLens_lawful`, `Lab1.inLens_indep_outLens`, `instHasDataLab1`;
* `boxA1_iso`, `boxB1_iso` (C25), `continuous_boxA1_iso`, `continuous_boxB1_iso`;
* `gram_boxA1_out_ret`, `gram_boxB1_out_ret` (LApp `cross_inner_A`, `cross_inner_B`):
  `η_A X_{aj} conj(Z_{uv})` and `η_B Y_{gi} conj(Z_{uv})`;
* `fam1`, `fam1Eq`, `famLow` (D8 families), `fam1_VA`, `fam1_VB`, `fam1_μ`;
* `iso_box1_rightFlow` (exact flow formula, all `z`), `hasDerivAt_iso_box1_rightFlow` (the
  derivative insertion `(i K ⊗ P_act) V`), `box1_centered` (`Vᴴ (K ⊗ P_act) V = 0` for a traceless
  `H`: the derivative of the returning box is a centered insertion);
* `uFlow_mp`, `vFlow_mp`, `uFlow_zero`, `vFlow_zero`, `uFlow_add`, `vFlow_add`,
  `continuous_uFlow`, `continuous_vFlow` (the `ResponseSetting` fields of the flows);
  `uFlow_box`, `vFlow_box` (plan's `uFlow_box`), `boxA1_vFlow`, `boxB1_uFlow` (each flow fixes the
  other box).

## Proof route

* Continuity: `continuous_box1_iso` with the projections of the product (`continuous_fst`,
  `continuous_snd`) and, for `Ẑᵀ`, `Continuous.subtype_mk` of `continuous_subtype_val`
  composed with `Continuous.matrix_transpose`.
* `iso_box1_rightFlow`: entrywise over `TC.EnvBox.iso_apply`, `TC.EnvBox.kraus_apply`; every
  vector `e_b` with `b ≠ idle` has no `idle` component and `e_idle = |idle⟩`, so the right side is
  `∑_{b ≠ idle} (R B_b) ⊗ e_b + B_idle ⊗ e_idle`; then `R B_b = B_b` for `b = out, fail, bot,
  unused` (their ranges avoid path 0: `coreOp_mul_coreOp`, `coreOp_mul_unusedProj`) and
  `R B_{ret u a}` is the flowed branch (`rightFlow_get`, `coe_pexpU`, `T_hᴴ T_h = 1`).
* `hasDerivAt_iso_box1_rightFlow`: from `iso_box1_rightFlow` and `hasDerivAt_pexp_apply_zero`
  composed with `z ↦ flowSign h * z` (as in `LCHaar.hasDerivAt_rightFlow_get`), linearity of
  `coreOp` and of the Kronecker product.
* `box1_centered`: `TC.EnvBox.conjTranspose_iso_mul_iso`-style expansion; only `ret`-`ret` terms
  survive (`activeProj` kills `idle`; `K` lives on path 0); with `envC_orthonormal` (any `η`
  gives a multiple of `δ δ`) the sum is `∝ ∑_h (-1)^h Tr H · Π_{1,h} = 0`.
* Flows: `mp_prod_left`, `mp_prod_right`, `rightFlow_mp`, `rightFlow_zero`, `rightFlow_add`,
  `continuous_rightFlow`.

Private helpers go in the namespace `Indefinite.LC.LCFamily1Aux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory

namespace Indefinite.LC
noncomputable section

/-! ### Data fields of the labels -/

namespace Lab1

variable {k : ℕ} {κ : Type}

/-- The input field of a label (`TCRegisters` convention): `j` on `tagP j v` and `u` on
`tagC u a`; the other labels carry no data. -/
def inLens : TC.Lens (Lab1 k κ) (TC.Dat k) where
  get l := match l with
    | .tagP j _ => some j
    | .tagC u _ => some u
    | _ => none
  set l w := match l with
    | .tagP _ v => .tagP w v
    | .tagC _ a => .tagC w a
    | l' => l'

/-- The output field of a label: `v` on `tagP j v` and `a` on `tagC u a`; the other labels
carry no data. -/
def outLens : TC.Lens (Lab1 k κ) (TC.Dat k) where
  get l := match l with
    | .tagP _ v => some v
    | .tagC _ a => some a
    | _ => none
  set l w := match l with
    | .tagP j _ => .tagP j w
    | .tagC u _ => .tagC u w
    | l' => l'

theorem inLens_lawful : (inLens : TC.Lens (Lab1 k κ) (TC.Dat k)).Lawful where
  get_set l w := by cases l <;> rfl
  set_set l w w' := by cases l <;> rfl
  set_get l w h := by cases l <;> cases h <;> rfl
  set_of_get_eq_none l w h := by cases l <;> first | rfl | cases h

theorem outLens_lawful : (outLens : TC.Lens (Lab1 k κ) (TC.Dat k)).Lawful where
  get_set l w := by cases l <;> rfl
  set_set l w w' := by cases l <;> rfl
  set_get l w h := by cases l <;> cases h <;> rfl
  set_of_get_eq_none l w h := by cases l <;> first | rfl | cases h

theorem inLens_indep_outLens :
    (inLens : TC.Lens (Lab1 k κ) (TC.Dat k)).Indep outLens where
  get_left_set_right l w := by cases l <;> rfl
  get_right_set_left l w := by cases l <;> rfl
  set_comm l w w' := by cases l <;> rfl

end Lab1

/-- The data fields of the labels (`TCRegisters.HasData`): only the tagged labels carry data. -/
instance instHasDataLab1 {k : ℕ} {κ : Type} : TC.HasData (Lab1 k κ) k where
  inField := Lab1.inLens
  outField := Lab1.outLens
  inField_lawful := Lab1.inLens_lawful
  outField_lawful := Lab1.outLens_lawful
  indep := Lab1.inLens_indep_outLens

/-! ### Hidden parameters -/

section Theta

variable {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

variable (k κ) in
/-- The hidden parameters of the regime-1 family (D11): the hidden unitaries `(X̂, Ŷ, Ẑ)` of size
`n + r_h` and the terminal pairs `U` of `A` and `V` of `B`. -/
abbrev Theta1 : Type :=
  TC.HiddenTriple (TC.Dat k) κ × (Pair (TC.Dat k) × Pair (TC.Dat k))

namespace Theta1

/-- The hidden unitary `X̂` (box `A`). -/
abbrev Xh (θ : Theta1 k κ) : U (TC.Dat k ⊕ κ) := θ.1.1

/-- The hidden unitary `Ŷ` (box `B`). -/
abbrev Yh (θ : Theta1 k κ) : U (TC.Dat k ⊕ κ) := θ.1.2.1

/-- The shared hidden unitary `Ẑ` (rows at `A`, columns at `B`). -/
abbrev Zh (θ : Theta1 k κ) : U (TC.Dat k ⊕ κ) := θ.1.2.2

/-- The terminal pair `U = (U_0, U_1)` of box `A`. -/
abbrev UA (θ : Theta1 k κ) : Pair (TC.Dat k) := θ.2.1

/-- The terminal pair `V = (V_0, V_1)` of box `B`. -/
abbrev VB (θ : Theta1 k κ) : Pair (TC.Dat k) := θ.2.2

/-- The visible block `X` of `X̂`. -/
abbrev X (θ : Theta1 k κ) : Matrix (TC.Dat k) (TC.Dat k) ℂ := TC.block θ.Xh

/-- The visible block `Y` of `Ŷ`. -/
abbrev Y (θ : Theta1 k κ) : Matrix (TC.Dat k) (TC.Dat k) ℂ := TC.block θ.Yh

/-- The visible block `Z` of `Ẑ`. -/
abbrev Z (θ : Theta1 k κ) : Matrix (TC.Dat k) (TC.Dat k) ℂ := TC.block θ.Zh

end Theta1

variable (k κ) in
/-- The law of the hidden parameters: `X̂, Ŷ, Ẑ, U, V` independent and Haar distributed. -/
abbrev mu1 : Measure (Theta1 k κ) :=
  (TC.haarTriple (TC.Dat k) κ).prod ((haarPair (TC.Dat k)).prod (haarPair (TC.Dat k)))

end Theta

/-! ### The two boxes and the family -/

section Family

variable {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ}

/-- Box `A` (D11): return probability `p`, overlap `η`, always active, hidden unitaries `X̂, Ẑ`
(rows), terminal pair `U`. -/
def boxA1 (S : TC.Sectors k D) (p η : ℝ) (θ : Theta1 k κ) :
    TC.EnvBox (Fin D) (Br1 k) (Lab1 k κ) :=
  box1 S p η 1 θ.Xh θ.Zh θ.UA

/-- Box `B` (D11 with `Ŷ` for `X̂`, `V` for `U` and the same `Ẑ` through its columns), active
with probability `r` at each call ([S4]). -/
def boxB1 (S : TC.Sectors k D) (p η r : ℝ) (θ : Theta1 k κ) :
    TC.EnvBox (Fin D) (Br1 k) (Lab1 k κ) :=
  box1 S p η r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB

/-- **C25** for box `A`. -/
theorem boxA1_iso (S : TC.Sectors k D) {p η : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) (θ : Theta1 k κ) :
    (boxA1 S p η θ).isoᴴ * (boxA1 S p η θ).iso = 1 :=
  box1_iso S (r := 1) hp hη ⟨zero_le_one, le_rfl⟩ θ.Xh θ.Zh θ.UA

/-- **C25** for box `B`. -/
theorem boxB1_iso (S : TC.Sectors k D) {p η r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : Theta1 k κ) :
    (boxB1 S p η r θ).isoᴴ * (boxB1 S p η r θ).iso = 1 :=
  box1_iso S hp hη hr θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB

theorem continuous_boxA1_iso (S : TC.Sectors k D) (p η : ℝ) :
    Continuous fun θ : Theta1 k κ => (boxA1 S p η θ).iso :=
  continuous_box1_iso S p η 1
    continuous_fst.fst continuous_fst.snd.snd continuous_snd.fst

theorem continuous_boxB1_iso (S : TC.Sectors k D) (p η r : ℝ) :
    Continuous fun θ : Theta1 k κ => (boxB1 S p η r θ).iso := by
  have hZt : Continuous fun θ : Theta1 k κ => Matrix.UnitaryGroup.transpose θ.Zh :=
    ((continuous_subtype_val.comp continuous_fst.snd.snd).matrix_transpose).subtype_mk _
  exact continuous_box1_iso S p η r continuous_fst.snd.fst hZt continuous_snd.snd

/-- The cross Gram entry of box `A` (LApp `cross_inner_A`):
`⟨e_P(j, v) | e_C(u, a)⟩ = η X_{aj} conj(Z_{uv})`. -/
theorem gram_boxA1_out_ret (S : TC.Sectors k D) (p : ℝ) {η : ℝ} (hη : 0 ≤ η) (θ : Theta1 k κ)
    (j v u a : TC.Dat k) :
    (boxA1 S p η θ).gram (.out j v) (.ret u a) = (η : ℂ) * θ.X a j * star (θ.Z u v) := by
  rw [TC.EnvBox.gram_apply]
  exact inner_envP_envC hη θ.Xh θ.Zh j v u a

/-- The cross Gram entry of box `B` (LApp `cross_inner_B`):
`⟨e^B_P(i, u) | e^B_C(v, g)⟩ = η Y_{gi} conj(Z_{uv})`. -/
theorem gram_boxB1_out_ret (S : TC.Sectors k D) (p r : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (θ : Theta1 k κ) (i u v g : TC.Dat k) :
    (boxB1 S p η r θ).gram (.out i u) (.ret v g) = (η : ℂ) * θ.Y g i * star (θ.Z u v) := by
  rw [TC.EnvBox.gram_apply]
  exact inner_envP_envC_transpose hη θ.Yh θ.Zh i u v g

variable (κ) in
/-- **The regime-1 family** (D11 with two lists, D8): hidden parameters `Theta1 k κ` with the Haar
law `mu1 k κ`, box `A` with `(p_A, η_A)`, box `B` with `(p_B, η_B)` and activation probability
`r`. -/
def fam1 (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hηA : ηA ∈ Set.Icc (0 : ℝ) 1) (hpB : pB ∈ Set.Icc (0 : ℝ) 1)
    (hηB : ηB ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) : Family D where
  Θ := Theta1 k κ
  μ := mu1 k κ
  prob := inferInstance
  LA := Lab1 k κ
  LB := Lab1 k κ
  VA θ := (boxA1 S pA ηA θ).iso
  VB θ := (boxB1 S pB ηB r θ).iso
  isoA θ := boxA1_iso S hpA hηA θ
  isoB θ := boxB1_iso S hpB hηB hr θ
  contA := continuous_boxA1_iso S pA ηA
  contB := continuous_boxB1_iso S pB ηB r

/-- The equal-budget family of Lemma 9 (LC D11, `fam1 S p η` of the plan): both boxes with
`(p, η)`, `B` always active, `r_h = n`. -/
def fam1Eq (S : TC.Sectors k D) (p η : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) : Family D :=
  fam1 (TC.Dat k) S p η p η 1 hp hη hp hη ⟨zero_le_one, le_rfl⟩

/-- The two-list family of the low range (LApp `FamilyLow`, `app:separate`): `p_A = p_β`,
`η_A = η_β`, `p_B = p_c`, `η_B = η_c`, activation `r = c/b`, `r_h = n`. -/
def famLow (S : TC.Sectors k D) {cs : TC.LowConsts} (P : TC.LowParams cs k) : Family D :=
  fam1 (TC.Dat k) S (P.p P.β) (P.η P.β) (P.p P.c) (P.η P.c) P.r
    ⟨(P.p_pos P.β_pos).le, P.p_le_one P.one_le_β⟩ ⟨(P.η_pos P.β_pos).le, P.η_le_one P.one_le_β⟩
    ⟨(P.p_pos P.c_pos).le, P.p_le_one P.one_le_c⟩ ⟨(P.η_pos P.c_pos).le, P.η_le_one P.one_le_c⟩
    ⟨P.r_pos.le, P.r_le⟩

section Fields

variable (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
  (hηA : ηA ∈ Set.Icc (0 : ℝ) 1) (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
  (hr : r ∈ Set.Icc (0 : ℝ) 1)

@[simp] theorem fam1_VA (θ : Theta1 k κ) :
    (fam1 κ S pA ηA pB ηB r hpA hηA hpB hηB hr).VA θ = (boxA1 S pA ηA θ).iso :=
  rfl

@[simp] theorem fam1_VB (θ : Theta1 k κ) :
    (fam1 κ S pA ηA pB ηB r hpA hηA hpB hηB hr).VB θ = (boxB1 S pB ηB r θ).iso :=
  rfl

theorem fam1_μ : (fam1 κ S pA ηA pB ηB r hpA hηA hpB hηB hr).μ = mu1 k κ :=
  rfl

end Fields

end Family

/-! ### Variations of the terminal pairs (D9) -/

section Flows

variable {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ}

/-- The projector onto the label `idle` (the record of an inactive call). -/
def idleProj : Matrix (Lab1 k κ) (Lab1 k κ) ℂ := Matrix.single .idle .idle 1

/-- The projector onto the labels of active calls (every label but `idle`). -/
def activeProj : Matrix (Lab1 k κ) (Lab1 k κ) ℂ := 1 - idleProj

/-- The rotation of the path-0 output by `T_h G_h T_hᴴ` on the qubit sector `h`:
`R = ∑_h Π_0 ⊗ |h⟩⟨h| ⊗ T_h G_h T_hᴴ + (1 - Π_0)`. -/
def outRot (S : TC.Sectors k D) (T : Pair (TC.Dat k))
    (G : Fin 2 → Matrix (TC.Dat k) (TC.Dat k) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  (∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
      ((T.get h : Matrix (TC.Dat k) (TC.Dat k) ℂ) * G h *
        (T.get h : Matrix (TC.Dat k) (TC.Dat k) ℂ)ᴴ)) +
    (1 - S.pathProj .zero)

/-- The generator of the right flow on the output: `K = ∑_h Π_0 ⊗ |h⟩⟨h| ⊗ (-1)^h T_h H T_hᴴ`
(the derivative insertion `∂ T_h = i (-1)^h T_h H`, moved to the output). -/
def outGen (S : TC.Sectors k D) (T : Pair (TC.Dat k)) (H : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    Matrix (Fin D) (Fin D) ℂ :=
  ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
    ((flowSign h : ℂ) • ((T.get h : Matrix (TC.Dat k) (TC.Dat k) ℂ) * H *
      (T.get h : Matrix (TC.Dat k) (TC.Dat k) ℂ)ᴴ))

namespace LCFamily1Aux

/-- Entrywise derivative of `S.coreOp P Q (A z)` from that of `A`. -/
theorem hasDerivAt_coreOp_apply {k D : ℕ} (S : TC.Sectors k D)
    (P : Matrix TC.Path TC.Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (A : ℝ → Matrix (TC.Dat k) (TC.Dat k) ℂ) (A' : Matrix (TC.Dat k) (TC.Dat k) ℂ)
    (hA : ∀ u u', HasDerivAt (fun z => A z u u') (A' u u') 0) (x y : Fin D) :
    HasDerivAt (fun z => S.coreOp P Q (A z) x y) (S.coreOp P Q A' x y) 0 := by
  rcases S.lvl_or_unusedLvl x with ⟨px, hx, ux, rfl⟩ | ⟨a, rfl⟩
  · rcases S.lvl_or_unusedLvl y with ⟨py, hy, uy, rfl⟩ | ⟨b, rfl⟩
    · simp only [TC.Sectors.coreOp_apply_lvl_lvl]
      exact ((hA ux uy).const_mul (Q hx hy)).const_mul (P px py)
    · simp only [TC.Sectors.coreOp_apply_unusedLvl_right]
      exact hasDerivAt_const 0 0
  · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]
    exact hasDerivAt_const 0 0

/-- `outRot` fixes any `coreOp` whose output path is not `zero`. -/
theorem outRot_mul_coreOp_of_ne_zero {k D : ℕ} (S : TC.Sectors k D) (T : Pair (TC.Dat k))
    (G : Fin 2 → Matrix (TC.Dat k) (TC.Dat k) ℂ) {p₁ p₂ : TC.Path} (hp : p₁ ≠ .zero)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    outRot S T G * S.coreOp (Matrix.single p₁ p₂ 1) Q A =
      S.coreOp (Matrix.single p₁ p₂ 1) Q A := by
  have hkill : ∀ h : Fin 2,
      S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
          ((T.get h : Matrix _ _ ℂ) * G h * (T.get h : Matrix _ _ ℂ)ᴴ) *
        S.coreOp (Matrix.single p₁ p₂ 1) Q A = 0 := by
    intro h
    rw [TC.Sectors.coreOp_mul_coreOp, LCFamily1Aux.single_mul_single_path, if_neg hp.symm,
      TC.Sectors.coreOp_zero_left]
  have hp0 : S.pathProj .zero * S.coreOp (Matrix.single p₁ p₂ 1) Q A = 0 := by
    rw [TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp, LCFamily1Aux.single_mul_single_path,
      if_neg hp.symm, TC.Sectors.coreOp_zero_left]
  simp only [outRot, add_mul, Finset.sum_mul, hkill, Finset.sum_const_zero, zero_add,
    sub_mul, Matrix.one_mul, hp0, sub_zero]

/-- `outRot` fixes `unusedProj`. -/
theorem outRot_mul_unusedProj {k D : ℕ} (S : TC.Sectors k D) (T : Pair (TC.Dat k))
    (G : Fin 2 → Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    outRot S T G * S.unusedProj = S.unusedProj := by
  simp [outRot, add_mul, sub_mul]

/-- `outGen` annihilates any `coreOp` whose output path is not `zero`. -/
theorem outGen_mul_coreOp_of_ne_zero {k D : ℕ} (S : TC.Sectors k D) (T : Pair (TC.Dat k))
    (H : Matrix (TC.Dat k) (TC.Dat k) ℂ) {p₁ p₂ : TC.Path} (hp : p₁ ≠ .zero)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    outGen S T H * S.coreOp (Matrix.single p₁ p₂ 1) Q A = 0 := by
  simp only [outGen, Finset.sum_mul, TC.Sectors.coreOp_mul_coreOp,
    LCFamily1Aux.single_mul_single_path, if_neg hp.symm, TC.Sectors.coreOp_zero_left,
    Finset.sum_const_zero]

/-- `outGen` is Hermitian-structured: `(coreOp |x⟩⟨0| ...) * outGen = 0` for `x ≠ 0` — wait,
here `((coreOp |p₁⟩⟨p₂| ...)ᴴ) * outGen = 0` whenever `p₁ ≠ .zero`. -/
theorem conjTranspose_coreOp_mul_outGen_of_ne_zero {k D : ℕ} (S : TC.Sectors k D)
    (T : Pair (TC.Dat k)) (H : Matrix (TC.Dat k) (TC.Dat k) ℂ) {p₁ p₂ : TC.Path}
    (hp : p₁ ≠ .zero) (Q : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    (S.coreOp (Matrix.single p₁ p₂ 1) Q A)ᴴ * outGen S T H = 0 := by
  simp only [outGen, Finset.mul_sum, TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single,
    star_one, TC.Sectors.coreOp_mul_coreOp, LCFamily1Aux.single_mul_single_path, if_neg hp,
    TC.Sectors.coreOp_zero_left, Finset.sum_const_zero]

/-- Action of `outRot ⊗ activeProj + 1 ⊗ idleProj` on a Stinespring isometry. -/
theorem rotBlock_mul_iso_apply {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (R : Matrix (Fin D) (Fin D) ℂ) (X : TC.EnvBox (Fin D) (Br1 k) (Lab1 k κ))
    (x : Fin D) (l : Lab1 k κ) (y : Fin D) :
    ((R ⊗ₖ (activeProj : Matrix (Lab1 k κ) (Lab1 k κ) ℂ) +
        (1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ (idleProj : Matrix (Lab1 k κ) (Lab1 k κ) ℂ)) *
        X.iso) (x, l) y =
      if l = .idle then X.kraus .idle x y else (R * X.kraus l) x y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
  by_cases hl : l = .idle
  · subst hl
    simp only [if_true, Matrix.add_apply, Matrix.kroneckerMap_apply, activeProj, idleProj,
      Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply, sub_self,
      mul_zero, zero_add, TC.EnvBox.iso_apply, true_and]
    rw [Finset.sum_eq_single Lab1.idle]
    · simp only [if_true, mul_one]
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'; simp [hx'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro l' _ hl'
      exact Finset.sum_eq_zero fun x' _ => by simp [Ne.symm hl']
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [if_neg hl, Matrix.add_apply, Matrix.kroneckerMap_apply, activeProj, idleProj,
      Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply,
      show ¬(Lab1.idle = l) from fun h => hl h.symm, false_and, if_false, sub_zero,
      mul_zero, add_zero, TC.EnvBox.iso_apply]
    rw [Finset.sum_eq_single l]
    · simp only [if_true, mul_one, Matrix.mul_apply]
    · intro l' _ hl'
      exact Finset.sum_eq_zero fun x' _ => by simp [hl'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

end LCFamily1Aux

/-- **The flow formula** (plan's `uFlow_box`, generic form): flowing the terminal pair by
`T_h ↦ T_h e^{iz(-1)^h H}` rotates the path-0 output of the active calls,
`V(z) = (R(z) ⊗ P_act + 1 ⊗ P_idle) V`. -/
theorem iso_box1_rightFlow (S : TC.Sectors k D) (p η r : ℝ) (X Z : U (TC.Dat k ⊕ κ))
    (T : Pair (TC.Dat k)) (H : Matrix (TC.Dat k) (TC.Dat k) ℂ) (hH : H.IsHermitian)
    (h2 : H * H = 1) (z : ℝ) :
    (box1 S p η r X Z (rightFlow H hH h2 z T)).iso =
      (outRot S T (fun h => pexp H (flowSign h * z)) ⊗ₖ
          (activeProj : Matrix (Lab1 k κ) (Lab1 k κ) ℂ) +
        (1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ (idleProj : Matrix (Lab1 k κ) (Lab1 k κ) ℂ)) *
        (box1 S p η r X Z T).iso := by
  let R := outRot S T (fun h => pexp H (flowSign h * z))
  let T' := rightFlow H hH h2 z T
  have hB : ∀ b : Br1 k, b ≠ .idle →
      (box1 S p η r X Z T').B b = R * (box1 S p η r X Z T).B b := by
    intro b hb
    cases b with
    | idle => exact absurd rfl hb
    | out j v =>
      simp only [box1, Matrix.mul_smul]
      rw [LCFamily1Aux.outRot_mul_coreOp_of_ne_zero S T _ (by decide)]
    | fail u =>
      simp only [box1, Matrix.mul_smul]
      rw [LCFamily1Aux.outRot_mul_coreOp_of_ne_zero S T _ (by decide)]
    | bot =>
      simp only [box1, Matrix.mul_smul, TC.Sectors.pathProj]
      rw [LCFamily1Aux.outRot_mul_coreOp_of_ne_zero S T _ (by decide)]
    | unused =>
      simp only [box1, Matrix.mul_smul]
      rw [LCFamily1Aux.outRot_mul_unusedProj]
    | ret u a =>
      simp only [box1, Matrix.mul_smul]
      congr 1
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun h' _ => ?_
      have hp0 : S.pathProj .zero *
          S.coreOp (Matrix.single .zero .one 1) (Matrix.single h' h' 1)
            ((T.get h' : Matrix _ _ ℂ) * Matrix.single a u 1) =
          S.coreOp (Matrix.single .zero .one 1) (Matrix.single h' h' 1)
            ((T.get h' : Matrix _ _ ℂ) * Matrix.single a u 1) := by
        simp [TC.Sectors.pathProj]
      simp only [R, outRot, add_mul, sub_mul, Matrix.one_mul, hp0, sub_self, add_zero,
        Finset.sum_mul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one,
        LCFamily1Aux.single_mul_single_fin2]
      rw [Finset.sum_eq_single h']
      · simp only [if_true]
        have hu : (T.get h' : Matrix (TC.Dat k) (TC.Dat k) ℂ)ᴴ *
            (T.get h' : Matrix (TC.Dat k) (TC.Dat k) ℂ) = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (T.get h').2
        congr 1
        simp only [T', rightFlow_get, Matrix.UnitaryGroup.mul_val, coe_pexpU]
        calc (T.get h' : Matrix _ _ ℂ) * pexp H (flowSign h' * z) * Matrix.single a u 1
            = (T.get h' : Matrix _ _ ℂ) * pexp H (flowSign h' * z) *
                ((T.get h' : Matrix _ _ ℂ)ᴴ * (T.get h' : Matrix _ _ ℂ)) *
                Matrix.single a u 1 := by rw [hu, Matrix.mul_one]
          _ = (T.get h' : Matrix _ _ ℂ) * pexp H (flowSign h' * z) *
                (T.get h' : Matrix _ _ ℂ)ᴴ * ((T.get h' : Matrix _ _ ℂ) *
                Matrix.single a u 1) := by simp only [Matrix.mul_assoc]
      · intro h _ hh; simp [hh]
      · intro h0; exact absurd (Finset.mem_univ _) h0
  ext ⟨x, l⟩ y
  rw [TC.EnvBox.iso_apply, LCFamily1Aux.rotBlock_mul_iso_apply]
  by_cases hl : l = .idle
  · subst hl
    simp [kraus_box1_idle]
  · simp only [if_neg hl]
    have hK : (box1 S p η r X Z T').kraus l = R * (box1 S p η r X Z T).kraus l := by
      rw [TC.EnvBox.kraus_apply, TC.EnvBox.kraus_apply, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_smul]
      by_cases hb : b = .idle
      · subst hb
        simp [box1, show ¬(l = .idle) from hl]
      · rw [hB b hb]
        rfl
    rw [hK]

/-- **The derivative insertion** (D9, H7): `d/dz V(z)|_{z=0} = (i K ⊗ P_act) V`, entrywise. -/
theorem hasDerivAt_iso_box1_rightFlow (S : TC.Sectors k D) (p η r : ℝ)
    (X Z : U (TC.Dat k ⊕ κ)) (T : Pair (TC.Dat k)) (H : Matrix (TC.Dat k) (TC.Dat k) ℂ)
    (hH : H.IsHermitian) (h2 : H * H = 1) (q : Fin D × Lab1 k κ) (y : Fin D) :
    HasDerivAt (fun z : ℝ => (box1 S p η r X Z (rightFlow H hH h2 z T)).iso q y)
      ((((Complex.I • outGen S T H) ⊗ₖ (activeProj : Matrix (Lab1 k κ) (Lab1 k κ) ℂ)) *
        (box1 S p η r X Z T).iso) q y) 0 := by
  let V := (box1 S p η r X Z T).iso
  have hrot : ∀ x x' : Fin D,
      HasDerivAt (fun z : ℝ => outRot S T (fun h => pexp H (flowSign h * z)) x x')
        ((Complex.I • outGen S T H) x x') 0 := by
    intro x x'
    have hterm : ∀ h : Fin 2,
        HasDerivAt (fun z : ℝ =>
          S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
            ((T.get h : Matrix _ _ ℂ) * pexp H (flowSign h * z) * (T.get h : Matrix _ _ ℂ)ᴴ) x x')
          ((Complex.I • S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
            ((flowSign h : ℂ) • ((T.get h : Matrix _ _ ℂ) * H * (T.get h : Matrix _ _ ℂ)ᴴ))) x x')
          0 := by
      intro h
      rw [← TC.Sectors.coreOp_smul_right]
      refine LCFamily1Aux.hasDerivAt_coreOp_apply S _ _ _ _ (fun u u' => ?_) x x'
      have hd := (hasDerivAt_mul_pexp_mul_apply h2 (T.get h : Matrix _ _ ℂ)
        (T.get h : Matrix _ _ ℂ)ᴴ (flowSign h * 0) u u').scomp 0
        ((hasDerivAt_id' (0 : ℝ)).const_mul (flowSign h))
      refine hd.congr_deriv ?_
      simp only [mul_zero, pexp_zero, Matrix.mul_one, Complex.real_smul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      ring
    have hsum : HasDerivAt (fun z : ℝ =>
        (∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
          ((T.get h : Matrix _ _ ℂ) * pexp H (flowSign h * z) *
            (T.get h : Matrix _ _ ℂ)ᴴ)) x x')
        ((Complex.I • outGen S T H) x x') 0 := by
      simp only [Matrix.sum_apply, outGen]
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Finset.mul_sum]
      exact HasDerivAt.fun_sum fun h _ => by
        simpa only [Matrix.smul_apply, smul_eq_mul] using hterm h
    have hEq : (fun z : ℝ => outRot S T (fun h => pexp H (flowSign h * z)) x x') =
        fun z : ℝ => (∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
          ((T.get h : Matrix _ _ ℂ) * pexp H (flowSign h * z) * (T.get h : Matrix _ _ ℂ)ᴴ)) x x' +
          (1 - S.pathProj .zero) x x' := by
      funext z; simp [outRot]
    rw [hEq]
    simpa only [add_zero] using hsum.add (hasDerivAt_const 0 _)
  have hfn : (fun z : ℝ => (box1 S p η r X Z (rightFlow H hH h2 z T)).iso q y) =
      fun z : ℝ =>
        (∑ p' : Fin D × Lab1 k κ,
          outRot S T (fun h => pexp H (flowSign h * z)) q.1 p'.1 *
            ((activeProj : Matrix (Lab1 k κ) (Lab1 k κ) ℂ) q.2 p'.2 * V p' y)) +
        (((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ (idleProj : Matrix (Lab1 k κ) (Lab1 k κ) ℂ)) * V) q y := by
    funext z
    rw [iso_box1_rightFlow S p η r X Z T H hH h2 z, Matrix.add_mul, Matrix.add_apply]
    congr 1
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, mul_assoc]
    rfl
  rw [hfn]
  have hd_sum : HasDerivAt (fun z : ℝ =>
      ∑ p' : Fin D × Lab1 k κ,
        outRot S T (fun h => pexp H (flowSign h * z)) q.1 p'.1 *
          ((activeProj : Matrix (Lab1 k κ) (Lab1 k κ) ℂ) q.2 p'.2 * V p' y))
      ((((Complex.I • outGen S T H) ⊗ₖ (activeProj : Matrix (Lab1 k κ) (Lab1 k κ) ℂ)) * V) q y)
      0 := by
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, mul_assoc]
    exact HasDerivAt.fun_sum fun p' _ => (hrot q.1 p'.1).mul_const _
  simpa only [add_zero] using hd_sum.add (hasDerivAt_const 0 _)

/-- **Centering** (D10, `deriv_centered`): for a traceless `H` the derivative insertion of the
returning box is centered, `Vᴴ (K ⊗ P_act) V = 0`. -/
theorem box1_centered (S : TC.Sectors k D) (p η r : ℝ) (X Z : U (TC.Dat k ⊕ κ))
    (T : Pair (TC.Dat k)) (H : Matrix (TC.Dat k) (TC.Dat k) ℂ) (hH : H.trace = 0) :
    (box1 S p η r X Z T).isoᴴ *
        ((outGen S T H ⊗ₖ (activeProj : Matrix (Lab1 k κ) (Lab1 k κ) ℂ)) *
          (box1 S p η r X Z T).iso) = 0 := by
  let Xb := box1 S p η r X Z T
  let K := outGen S T H
  rw [← Matrix.mul_assoc, TC.EnvBox.gram_insertion]
  have hact_idle : (activeProj : Matrix (Lab1 k κ) (Lab1 k κ) ℂ) *ᵥ
      Pi.single Lab1.idle (1 : ℂ) = 0 := by
    ext l
    by_cases hl : l = .idle
    · subst hl; simp [activeProj, idleProj]
    · simp [activeProj, idleProj, hl, eq_comm]
  have hact_ne : ∀ b : Br1 k, b ≠ .idle →
      (activeProj : Matrix (Lab1 k κ) (Lab1 k κ) ℂ) *ᵥ Xb.e b = Xb.e b := by
    intro b hb
    ext l
    have h0 : Xb.e b .idle = 0 := by
      cases b with
      | idle => exact absurd rfl hb
      | out j v => simp [Xb, box1, envP, coreVec]
      | ret u a => simp [Xb, box1, envC, coreVec]
      | fail u => simp [Xb, box1]
      | bot => simp [Xb, box1]
      | unused => simp [Xb, box1]
    rw [activeProj, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      show (idleProj *ᵥ Xb.e b) l = 0 by
        simp only [idleProj, Matrix.mulVec, dotProduct, Matrix.single_apply, ite_mul, one_mul,
          zero_mul]
        exact Finset.sum_eq_zero fun l' _ => by
          by_cases h1 : Lab1.idle = l'
          · subst h1; simp [h0]
          · simp [h1],
      sub_zero]
  have hterm_zero : ∀ b b' : Br1 k,
      (∀ u a, b ≠ .ret u a) ∨ (∀ u a, b' ≠ .ret u a) →
      Xb.gramWith activeProj b b' • ((Xb.B b)ᴴ * K * Xb.B b') = 0 := by
    intro b b' hnb
    rcases hnb with h | h
    · cases b with
      | ret u a => exact absurd rfl (h u a)
      | idle =>
        have hg : Xb.gramWith activeProj .idle b' = 0 := by
          rw [TC.EnvBox.gramWith_apply]
          by_cases hb' : b' = .idle
          · subst hb'; simp [Xb, box1, hact_idle]
          · rw [hact_ne b' hb']
            change star (Pi.single Lab1.idle (1 : ℂ)) ⬝ᵥ Xb.e b' = 0
            cases b' with
            | idle => exact absurd rfl hb'
            | out j v => simp [Xb, box1, envP, coreVec]
            | ret u a => simp [Xb, box1, envC, coreVec]
            | fail u => simp [Xb, box1]
            | bot => simp [Xb, box1]
            | unused => simp [Xb, box1]
        rw [hg, zero_smul]
      | out j v =>
        simp only [Xb, box1, Matrix.conjTranspose_smul, Matrix.smul_mul]
        rw [LCFamily1Aux.conjTranspose_coreOp_mul_outGen_of_ne_zero S T H (by decide),
          Matrix.zero_mul, smul_zero, smul_zero]
      | fail u =>
        simp only [Xb, box1, Matrix.conjTranspose_smul, Matrix.smul_mul]
        rw [LCFamily1Aux.conjTranspose_coreOp_mul_outGen_of_ne_zero S T H (by decide),
          Matrix.zero_mul, smul_zero, smul_zero]
      | bot =>
        simp only [Xb, box1, TC.Sectors.pathProj, Matrix.conjTranspose_smul, Matrix.smul_mul]
        rw [LCFamily1Aux.conjTranspose_coreOp_mul_outGen_of_ne_zero S T H (by decide),
          Matrix.zero_mul, smul_zero, smul_zero]
      | unused =>
        simp [Xb, box1, K, outGen, mul_add, TC.Sectors.unusedProj_mul_coreOp]
    · cases b' with
      | ret u a => exact absurd rfl (h u a)
      | idle =>
        have hg : Xb.gramWith activeProj b .idle = 0 := by
          rw [TC.EnvBox.gramWith_apply]
          change star (Xb.e b) ⬝ᵥ (activeProj *ᵥ Pi.single Lab1.idle (1 : ℂ)) = 0
          rw [hact_idle, dotProduct_zero]
        rw [hg, zero_smul]
      | out j v =>
        simp only [Xb, box1, Matrix.mul_smul, Matrix.mul_assoc]
        rw [LCFamily1Aux.outGen_mul_coreOp_of_ne_zero S T H (by decide),
          Matrix.mul_zero, smul_zero, smul_zero]
      | fail u =>
        simp only [Xb, box1, Matrix.mul_smul, Matrix.mul_assoc]
        rw [LCFamily1Aux.outGen_mul_coreOp_of_ne_zero S T H (by decide),
          Matrix.mul_zero, smul_zero, smul_zero]
      | bot =>
        simp only [Xb, box1, TC.Sectors.pathProj, Matrix.mul_smul, Matrix.mul_assoc]
        rw [LCFamily1Aux.outGen_mul_coreOp_of_ne_zero S T H (by decide),
          Matrix.mul_zero, smul_zero, smul_zero]
      | unused =>
        simp [Xb, box1, K, outGen, Matrix.mul_assoc, add_mul, TC.Sectors.coreOp_mul_unusedProj]
  rw [Br1.sum_univ]
  have hkill_row : ∀ b : Br1 k, (∀ u a, b ≠ .ret u a) →
      ∑ b', Xb.gramWith activeProj b b' • ((Xb.B b)ᴴ * K * Xb.B b') = 0 := fun b hb =>
    Finset.sum_eq_zero fun b' _ => hterm_zero b b' (Or.inl hb)
  rw [show (∑ j : TC.Dat k, ∑ v : TC.Dat k, ∑ b',
        Xb.gramWith activeProj (.out j v) b' • ((Xb.B (.out j v))ᴴ * K * Xb.B b')) = 0 from
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun v _ => hkill_row _ (by simp),
    show (∑ u : TC.Dat k, ∑ b',
        Xb.gramWith activeProj (.fail u) b' • ((Xb.B (.fail u))ᴴ * K * Xb.B b')) = 0 from
      Finset.sum_eq_zero fun u _ => hkill_row _ (by simp),
    hkill_row .idle (by simp), hkill_row .bot (by simp), hkill_row .unused (by simp)]
  simp only [zero_add, add_zero]
  let cη : ℂ := star (Real.sqrt (1 - η) : ℂ) * (Real.sqrt (1 - η) : ℂ) +
    star (Real.sqrt η : ℂ) * (Real.sqrt η : ℂ)
  let cs : ℂ := (Real.sqrt r : ℂ) * (Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹
  have hret_sum : ∀ u a : TC.Dat k,
      ∑ b', Xb.gramWith activeProj (.ret u a) b' • ((Xb.B (.ret u a))ᴴ * K * Xb.B b') =
        cη • ((Xb.B (.ret u a))ᴴ * K * Xb.B (.ret u a)) := by
    intro u a
    rw [Br1.sum_univ]
    have hkill_col : ∀ b' : Br1 k, (∀ u' a', b' ≠ .ret u' a') →
        Xb.gramWith activeProj (.ret u a) b' • ((Xb.B (.ret u a))ᴴ * K * Xb.B b') = 0 :=
      fun b' hb' => hterm_zero (.ret u a) b' (Or.inr hb')
    rw [show (∑ j : TC.Dat k, ∑ v : TC.Dat k,
          Xb.gramWith activeProj (.ret u a) (.out j v) •
            ((Xb.B (.ret u a))ᴴ * K * Xb.B (.out j v))) = 0 from
        Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun v _ => hkill_col _ (by simp),
      show (∑ u' : TC.Dat k,
          Xb.gramWith activeProj (.ret u a) (.fail u') •
            ((Xb.B (.ret u a))ᴴ * K * Xb.B (.fail u'))) = 0 from
        Finset.sum_eq_zero fun u' _ => hkill_col _ (by simp),
      hkill_col .idle (by simp), hkill_col .bot (by simp), hkill_col .unused (by simp)]
    simp only [zero_add, add_zero]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single a]
      · rw [TC.EnvBox.gramWith_apply, hact_ne (.ret u a) (by simp)]
        have hi := LCFamily1Aux.envC_inner_any η X Z u a u a
        simp only [and_self, if_true, mul_one] at hi
        rw [show Xb.e (.ret u a) = envC η X Z u a from rfl, hi]
      · intro a' _ ha'
        rw [TC.EnvBox.gramWith_apply, hact_ne (.ret u a') (by simp)]
        have hi := LCFamily1Aux.envC_inner_any η X Z u a u a'
        simp only [ha'.symm, and_false, if_false, mul_zero] at hi
        rw [show Xb.e (.ret u a) = envC η X Z u a from rfl,
          show Xb.e (.ret u a') = envC η X Z u a' from rfl, hi, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u' _ hu'
      refine Finset.sum_eq_zero fun a' _ => ?_
      rw [TC.EnvBox.gramWith_apply, hact_ne (.ret u' a') (by simp)]
      have hi := LCFamily1Aux.envC_inner_any η X Z u a u' a'
      simp only [hu'.symm, false_and, if_false, mul_zero] at hi
      rw [show Xb.e (.ret u a) = envC η X Z u a from rfl,
        show Xb.e (.ret u' a') = envC η X Z u' a' from rfl, hi, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hBret : ∀ u a : TC.Dat k,
      (Xb.B (.ret u a))ᴴ * K * Xb.B (.ret u a) =
        (star cs * cs) • ∑ h : Fin 2,
          S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
            (((flowSign h : ℂ) * H a a) • Matrix.single u u 1) := by
    intro u a
    have hsplit : Xb.B (.ret u a) = cs • ∑ h : Fin 2,
        S.coreOp (Matrix.single .zero .one 1) (Matrix.single h h 1)
          ((T.get h : Matrix (TC.Dat k) (TC.Dat k) ℂ) * Matrix.single a u 1) := rfl
    rw [hsplit, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    congr 1
    simp only [K, outGen, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum,
      TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, star_one,
      TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one,
      LCFamily1Aux.single_mul_single_fin2]
    calc ∑ h' : Fin 2, ∑ h₂ : Fin 2, ∑ h₁ : Fin 2,
          S.coreOp (Matrix.single .one .one 1)
            ((if h₁ = h₂ then Matrix.single h₁ h₂ 1 else 0) * Matrix.single h' h' 1)
            (((T.get h₁ : Matrix _ _ ℂ) * Matrix.single a u 1)ᴴ *
              ((flowSign h₂ : ℂ) • ((T.get h₂ : Matrix _ _ ℂ) * H * (T.get h₂ : Matrix _ _ ℂ)ᴴ)) *
              ((T.get h' : Matrix _ _ ℂ) * Matrix.single a u 1))
        = ∑ h : Fin 2,
          S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
            (((flowSign h : ℂ) * H a a) • Matrix.single u u 1) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_eq_single h]
          · rw [Finset.sum_eq_single h]
            · simp only [if_true, Matrix.single_mul_single_same, mul_one]
              have hu : (T.get h : Matrix (TC.Dat k) (TC.Dat k) ℂ)ᴴ *
                  (T.get h : Matrix (TC.Dat k) (TC.Dat k) ℂ) = 1 := by
                simpa [Matrix.star_eq_conjTranspose] using
                  Matrix.mem_unitaryGroup_iff'.mp (T.get h).2
              congr 1
              have hmat : ((T.get h : Matrix _ _ ℂ) * Matrix.single a u 1)ᴴ *
                  ((flowSign h : ℂ) • ((T.get h : Matrix _ _ ℂ) * H *
                    (T.get h : Matrix _ _ ℂ)ᴴ)) *
                  ((T.get h : Matrix _ _ ℂ) * Matrix.single a u 1) =
                  (flowSign h : ℂ) • (Matrix.single u a (1 : ℂ) * H * Matrix.single a u 1) := by
                rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one,
                  Matrix.mul_smul, Matrix.smul_mul]
                congr 1
                calc Matrix.single u a (1 : ℂ) * (T.get h : Matrix _ _ ℂ)ᴴ *
                      ((T.get h : Matrix _ _ ℂ) * H * (T.get h : Matrix _ _ ℂ)ᴴ) *
                      ((T.get h : Matrix _ _ ℂ) * Matrix.single a u 1)
                    = Matrix.single u a (1 : ℂ) *
                      ((T.get h : Matrix _ _ ℂ)ᴴ * (T.get h : Matrix _ _ ℂ)) * H *
                      ((T.get h : Matrix _ _ ℂ)ᴴ * (T.get h : Matrix _ _ ℂ)) *
                      Matrix.single a u 1 := by simp only [Matrix.mul_assoc]
                  _ = Matrix.single u a (1 : ℂ) * H * Matrix.single a u 1 := by
                      rw [hu, Matrix.mul_one, Matrix.mul_one]
              rw [hmat, Matrix.single_mul_mul_single, one_mul, mul_one, Matrix.smul_single,
                smul_eq_mul, Matrix.smul_single, smul_eq_mul, mul_one]
            · intro h₁ _ hh₁; simp [hh₁]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · intro h₂ _ hh₂
            exact Finset.sum_eq_zero fun h₁ _ => by
              by_cases h12 : h₁ = h₂
              · subst h12; simp [hh₂]
              · simp [h12]
          · intro h0; exact absurd (Finset.mem_univ _) h0
      _ = _ := rfl
  have hcollapse : (∑ u : TC.Dat k, ∑ a : TC.Dat k, ∑ b' : Br1 k,
        Xb.gramWith activeProj (.ret u a) b' • ((Xb.B (.ret u a))ᴴ * K * Xb.B b')) =
      (cη * (star cs * cs)) • ∑ u : TC.Dat k, ∑ a : TC.Dat k, ∑ h : Fin 2,
        S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
          (((flowSign h : ℂ) * H a a) • Matrix.single u u 1) := by
    calc (∑ u : TC.Dat k, ∑ a : TC.Dat k, ∑ b' : Br1 k,
          Xb.gramWith activeProj (.ret u a) b' • ((Xb.B (.ret u a))ᴴ * K * Xb.B b'))
        = ∑ u : TC.Dat k, ∑ a : TC.Dat k,
          (cη * (star cs * cs)) • ∑ h : Fin 2,
            S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
              (((flowSign h : ℂ) * H a a) • Matrix.single u u 1) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
          rw [hret_sum u a, hBret u a, smul_smul]
      _ = _ := by simp_rw [← Finset.smul_sum]
  rw [hcollapse]
  suffices hzero : ∑ u : TC.Dat k, ∑ a : TC.Dat k, ∑ h : Fin 2,
      S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
        (((flowSign h : ℂ) * H a a) • Matrix.single u u 1) = 0 by
    rw [hzero, smul_zero]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [← LCFamily1Aux.coreOp_sum_right]
  have ha : ∑ a : TC.Dat k, ((flowSign h : ℂ) * H a a) • Matrix.single u u (1 : ℂ) = 0 := by
    rw [← Finset.sum_smul, ← Finset.mul_sum]
    change ((flowSign h : ℂ) * H.trace) • Matrix.single u u (1 : ℂ) = 0
    rw [hH, mul_zero, zero_smul]
  rw [ha, TC.Sectors.coreOp_zero_right]

/-- The `U`-variation at `A` along the Pauli label `H` (D9: `U_h ↦ U_h e^{iz(-1)^h H}`). -/
def uFlow (H : PIdx k) (z : ℝ) : Theta1 k κ → Theta1 k κ :=
  Prod.map id (Prod.map (pauliRightFlow H z) id)

/-- The `V`-variation at `B` along the Pauli label `H` (D9: `V_h ↦ V_h e^{iz(-1)^h H}`). -/
def vFlow (H : PIdx k) (z : ℝ) : Theta1 k κ → Theta1 k κ :=
  Prod.map id (Prod.map id (pauliRightFlow H z))

theorem uFlow_mp (H : PIdx k) (z : ℝ) :
    MeasurePreserving (uFlow (κ := κ) H z) (mu1 k κ) (mu1 k κ) :=
  mp_prod_right (mp_prod_left (rightFlow_mp _ _ _ z))

theorem vFlow_mp (H : PIdx k) (z : ℝ) :
    MeasurePreserving (vFlow (κ := κ) H z) (mu1 k κ) (mu1 k κ) :=
  mp_prod_right (mp_prod_right (rightFlow_mp _ _ _ z))

theorem uFlow_zero (H : PIdx k) : uFlow (κ := κ) H 0 = id := by
  funext θ
  simp [uFlow, pauliRightFlow]

theorem vFlow_zero (H : PIdx k) : vFlow (κ := κ) H 0 = id := by
  funext θ
  simp [vFlow, pauliRightFlow]

theorem uFlow_add (H : PIdx k) (z w : ℝ) :
    uFlow (κ := κ) H (z + w) = uFlow H z ∘ uFlow H w := by
  funext θ
  simp only [uFlow, pauliRightFlow, rightFlow_add]
  rfl

theorem vFlow_add (H : PIdx k) (z w : ℝ) :
    vFlow (κ := κ) H (z + w) = vFlow H z ∘ vFlow H w := by
  funext θ
  simp only [vFlow, pauliRightFlow, rightFlow_add]
  rfl

theorem continuous_uFlow (H : PIdx k) :
    Continuous fun q : ℝ × Theta1 k κ => uFlow H q.1 q.2 := by
  have hc := continuous_rightFlow (pauli H) (pauli_isHermitian H) (pauli_mul_self H)
  exact continuous_snd.fst.prodMk
    ((hc.comp (continuous_fst.prodMk continuous_snd.snd.fst)).prodMk continuous_snd.snd.snd)

theorem continuous_vFlow (H : PIdx k) :
    Continuous fun q : ℝ × Theta1 k κ => vFlow H q.1 q.2 := by
  have hsw : Continuous (Prod.map (id : TC.HiddenTriple (TC.Dat k) κ → _)
      (Prod.swap : Pair (TC.Dat k) × Pair (TC.Dat k) → _)) :=
    continuous_id.prodMap continuous_swap
  exact hsw.comp ((continuous_uFlow H).comp (continuous_id.prodMap hsw))

/-- **`uFlow_box`** (lower-core §5.4): the `U`-variation rotates the path-0 output of box `A`. -/
theorem uFlow_box (S : TC.Sectors k D) (p η : ℝ) (H : PIdx k) (z : ℝ) (θ : Theta1 k κ) :
    (boxA1 S p η (uFlow H z θ)).iso =
      (outRot S θ.UA (fun h => pexp (pauli H) (flowSign h * z)) ⊗ₖ
          (activeProj : Matrix (Lab1 k κ) (Lab1 k κ) ℂ) +
        (1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ (idleProj : Matrix (Lab1 k κ) (Lab1 k κ) ℂ)) *
        (boxA1 S p η θ).iso :=
  iso_box1_rightFlow S p η 1 θ.Xh θ.Zh θ.UA (pauli H) (pauli_isHermitian H) (pauli_mul_self H) z

/-- The `V`-variation rotates the path-0 output of the active calls of box `B`. -/
theorem vFlow_box (S : TC.Sectors k D) (p η r : ℝ) (H : PIdx k) (z : ℝ) (θ : Theta1 k κ) :
    (boxB1 S p η r (vFlow H z θ)).iso =
      (outRot S θ.VB (fun h => pexp (pauli H) (flowSign h * z)) ⊗ₖ
          (activeProj : Matrix (Lab1 k κ) (Lab1 k κ) ℂ) +
        (1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ (idleProj : Matrix (Lab1 k κ) (Lab1 k κ) ℂ)) *
        (boxB1 S p η r θ).iso :=
  iso_box1_rightFlow S p η r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB (pauli H)
    (pauli_isHermitian H) (pauli_mul_self H) z

/-- The `V`-variation does not change box `A`. -/
@[simp] theorem boxA1_vFlow (S : TC.Sectors k D) (p η : ℝ) (H : PIdx k) (z : ℝ)
    (θ : Theta1 k κ) : boxA1 S p η (vFlow H z θ) = boxA1 S p η θ :=
  rfl

/-- The `U`-variation does not change box `B`. -/
@[simp] theorem boxB1_uFlow (S : TC.Sectors k D) (p η r : ℝ) (H : PIdx k) (z : ℝ)
    (θ : Theta1 k κ) : boxB1 S p η r (uFlow H z θ) = boxB1 S p η r θ :=
  rfl

end Flows

end

end Indefinite.LC
