import Indefinite.TCKraus
import Indefinite.UBPortDecoder

/-!
# Upper bound: register layout, placement and control (`UBRegisters`)

Master plan Tier C outline, Part 5.5, row `UBRegisters` ("placement API (`place`,
`ctrl`)").  Detailed specification: upper-bound outline, Part 5.2, module 23, together with the
register layouts of §2.9 (three-batch circuit; D-f, FLAG-8, FLAG-9), §2.10 (one-`A` circuit) and
the paragraph "Implementation strategy for (R1)/(R2)" that closes §2.9.  Consumers: `UBOneA` and
`UBThreeBatchCircuit`.

Paper: Section 4 (`ports.tex`, `sec:simulation`, Theorem 5 `thm:ub-three-batch`, Figure
`batches`) and Appendix G (`decoder.tex`, `app:ports`).  The circuit of Theorem 5 is described by
boxes: "Both routes call the same boxes at the same times. Only known operations are
controlled."  Formally every known stage is block diagonal in the control (`ctrl`, `ctrlVia`) and
is assembled from operators on a few registers (`place`).  In the proof the environments are
permuted "by the saved index, a single operation on discarded registers common to both routes"
(Appendix G), and the projected maps are compared "with selected environments ordered identically
on both routes".  For this the junk must sit in the same registers on both routes, although the
`B` decoder runs in `mid₂` on control 1 and in `dec` on control 0 (FLAG-9).  The layout below
keeps two slots (`rawslot` for the raw `B` program, `Zslot` for the decoded `B` junk) and two
filler junk registers (`β`, `γ`), filled with the constants `z0` and `blank` on the route where
they are unused.  Then every stage is an isometry on all inputs, and the junk-dependent Kraus
bijection (§2.9 (K), `TC.junkEquiv`) is the same on both routes (FLAG-8).

## Conventions

* `m = m' + 1`, `N = N' + 1`; `𝒫 = Fin (m'+1) → Fin d` (an `A` program register),
  `𝒬 = Fin (N'+1) → Fin d` (a `B` program register), `Z_A = ZC d m'`, `Z_B = ZC d N'` (decoded
  junk, `UBPortDecoderA`).
* Registers are nested products in the order of the plan.  The batch slot of a stage is not part
  of the workspace: the stages act on `(Fin k → Fin d) × W` (`TC.ThreeBatchData`, `OneAData`).
* Operators are `Matrix out in ℂ`.  `ctrl` has the control first; `ctrlFirst` moves the control
  out of a workspace `Fin 2 × W'` placed after a batch slot, and `ctrlVia` transports `ctrl`
  along such relabellings (as `place` transports `K ⊗ₖ 1`).

## Contents

* Three-batch layout: `W1`, `W2`, `W3`, `Junk`; one-`A` layout: `OneW1`, `OneW2`, `OneJunk`;
  the constants `z0`, `blank`.
* Placement: `place`, `place_apply`, `place_refl`, `reindex_place`, `place_mul`,
  `place_conjTranspose`, `place_one`, `place_isometry`, `norm_place`.
* Control: `ctrl`, `ctrl_apply` and the four block lemmas, `ctrl_eq_ctrlBlock`,
  `switchKrausFull_eq_ctrl`, `ctrl_conjTranspose`, `ctrl_mul`, `ctrl_one`, `ctrl_isometry`,
  `ctrl_zero`, `ctrl_add`, `ctrl_sub`, `ctrl_smul`, `ctrl_sum`, `ctrl_self`, `ctrl_smul_one`,
  `ctrl_posSemidef`, `ctrl_le_ctrl`.
* Control inside a workspace: `ctrlFirst`, `ctrlVia`, `ctrlVia_apply`, `ctrlVia_refl`,
  `ctrlVia_mul`, `ctrlVia_conjTranspose`, `ctrlVia_one`, `ctrlVia_isometry`,
  `kronecker_one_eq_ctrlVia` (a batch of calls acts alike on both branches) and `krausOf_ctrlVia`
  (slices of a controlled Stinespring matrix).
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix

namespace Indefinite.UB

noncomputable section

/-! ### Register layout of the three-batch circuit (UB plan §2.9) -/

/-- `W₁ := Fin 2 × Fin d × 𝒫`: control `c`, target `t`, the retained halves `ℐ¹` of the first
`A` program.  Batch slot (outside the workspace): the outgoing halves `O¹`. -/
abbrev W1 (d m' : ℕ) : Type :=
  Fin 2 × Fin d × (Fin (m' + 1) → Fin d)

/-- `W₂ := Fin 2 × Fin d × 𝒫 × 𝒫 × 𝒬`: `c, t, ℐ¹, O¹, ℐ^B`.  Batch slot: `O^B`. -/
abbrev W2 (d m' N' : ℕ) : Type :=
  Fin 2 × Fin d × (Fin (m' + 1) → Fin d) × (Fin (m' + 1) → Fin d) × (Fin (N' + 1) → Fin d)

/-- `W₃ := Fin 2 × Fin d × 𝒫 × 𝒫 × 𝒫 × (𝒬 × 𝒬) × Z_B`: `c, t, ℐ¹, O¹, ℐ², rawslot, Zslot`.
Batch slot: `O²`.  On route 0 `rawslot` holds the raw `B` program `(ℐ^B, O^B)` and
`Zslot = z0`; on route 1 `rawslot = blank` and `Zslot` holds the decoded `B` junk. -/
abbrev W3 (d m' N' : ℕ) : Type :=
  Fin 2 × Fin d × (Fin (m' + 1) → Fin d) × (Fin (m' + 1) → Fin d) × (Fin (m' + 1) → Fin d) ×
    ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) × ZC d N'

/-- `Junk := Z_A × Z_B × Z_B × (𝒬 × 𝒬) × 𝒫 × 𝒫`: the registers `Z_A, α, β, γ, ℐ¹, O¹` traced
out by `dec`.  Route 0: `α := a` (decoded at the end), `β := Zslot = z0`, `γ := blank`; route 1:
`α := Zslot`, `β := z0`, `γ := rawslot = blank`. -/
abbrev Junk (d m' N' : ℕ) : Type :=
  ZC d m' × ZC d N' × ZC d N' × ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) ×
    (Fin (m' + 1) → Fin d) × (Fin (m' + 1) → Fin d)

/-- The constant `z₀ : Z_B` (UB plan §2.9): `Zslot := z₀` on route 0 (`mid₂`, `c = 0`) and the
filler `β := z₀` on route 1 (`dec`, `c = 1`).  It is the failure label with zero registers; any
fixed element would do, since the projection vector only tests `[β = z₀]`.  (`[NeZero d]` is
needed: `ZC 0 N'` is empty for `N' ≥ 1`.) -/
def z0 (d N' : ℕ) [NeZero d] : ZC d N' :=
  Sum.inr (fun _ => 0, fun _ => 0)

/-- The constant `blank : 𝒬 × 𝒬` (UB plan §2.9): `rawslot := blank` on route 1 (`mid₂`, `c = 1`)
and the filler `γ := blank` on route 0 (`dec`, `c = 0`). -/
def blank (d N' : ℕ) [NeZero d] : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d) :=
  (fun _ => 0, fun _ => 0)

/-! ### Register layout of the one-`A` circuit (UB plan §2.10) -/

/-- One-`A` circuit, `W₁ := Fin 2 × Fin d × 𝒬`: `c, t, ℐ^B`.  Batch slot: `O^B`. -/
abbrev OneW1 (d N' : ℕ) : Type :=
  Fin 2 × Fin d × (Fin (N' + 1) → Fin d)

/-- One-`A` circuit, `W₂ := Fin 2 × (𝒬 × 𝒬) × Z_B`: `c, rawslot, Zslot`.  Batch slot: the
target (`Fin 1 → Fin d`). -/
abbrev OneW2 (d N' : ℕ) : Type :=
  Fin 2 × ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) × ZC d N'

/-- One-`A` circuit, the junk `α, β, γ` traced out by `dec`.  Route 0: `α := a`,
`β := Zslot = z0`, `γ := blank`; route 1: `α := Zslot`, `β := z0`, `γ := rawslot = blank`. -/
abbrev OneJunk (d N' : ℕ) : Type :=
  ZC d N' × ZC d N' × ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d))

/-! ### Placement of an operator on some registers -/

section Place

variable {α α' α'' β β' β'' γ : Type*}

/-- **Placement** (UB plan §2.9, implementation strategy).  The operator `K : β → β'` acting on
the registers `β` of `α ≃ β × γ` and as the identity on the others (`γ`), with output registers
`α' ≃ β' × γ`: `place e e' K = e'⁻¹ ∘ (K ⊗ 1_γ) ∘ e`. -/
def place [DecidableEq γ] (e : α ≃ β × γ) (e' : α' ≃ β' × γ) (K : Matrix β' β ℂ) :
    Matrix α' α ℂ :=
  Matrix.reindex e'.symm e.symm (K ⊗ₖ (1 : Matrix γ γ ℂ))

variable [DecidableEq γ]

theorem place_apply (e : α ≃ β × γ) (e' : α' ≃ β' × γ) (K : Matrix β' β ℂ) (a' : α') (a : α) :
    place e e' K a' a = if (e' a').2 = (e a).2 then K (e' a').1 (e a).1 else 0 := by
  rw [show place e e' K a' a = K (e' a').1 (e a).1 * (1 : Matrix γ γ ℂ) (e' a').2 (e a).2 from
    rfl, Matrix.one_apply, mul_ite, mul_one, mul_zero]

@[simp] theorem place_refl (K : Matrix β' β ℂ) :
    place (Equiv.refl (β × γ)) (Equiv.refl (β' × γ)) K = K ⊗ₖ (1 : Matrix γ γ ℂ) := by
  simp only [place, Equiv.refl_symm, Matrix.reindex_refl_refl]

/-- Relabelling the registers of a placed operator is a placement along the composite
equivalences. -/
theorem reindex_place {δ δ' : Type*} (e : α ≃ β × γ) (e' : α' ≃ β' × γ) (f : α' ≃ δ')
    (g : α ≃ δ) (K : Matrix β' β ℂ) :
    Matrix.reindex f g (place e e' K) = place (g.symm.trans e) (f.symm.trans e') K :=
  rfl

/-- **`place_mul`.** Placements along a common middle splitting compose. -/
theorem place_mul [Fintype α'] [Fintype β'] [Fintype γ] (e : α ≃ β × γ) (e' : α' ≃ β' × γ)
    (e'' : α'' ≃ β'' × γ) (K' : Matrix β'' β' ℂ) (K : Matrix β' β ℂ) :
    place e' e'' K' * place e e' K = place e e'' (K' * K) := by
  simp only [place, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_mul_equiv]
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **`place_conjTranspose`.** -/
theorem place_conjTranspose (e : α ≃ β × γ) (e' : α' ≃ β' × γ) (K : Matrix β' β ℂ) :
    (place e e' K)ᴴ = place e' e Kᴴ := by
  simp only [place, Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

/-- **`place_one`.** -/
theorem place_one [DecidableEq α] [DecidableEq β] (e : α ≃ β × γ) :
    place e e (1 : Matrix β β ℂ) = 1 := by
  simp only [place, Matrix.one_kronecker_one, Matrix.reindex_apply, Equiv.symm_symm,
    Matrix.submatrix_one_equiv]

/-- A placed isometry is an isometry. -/
theorem place_isometry [DecidableEq α] [Fintype α'] [DecidableEq β] [Fintype β'] [Fintype γ]
    (e : α ≃ β × γ) (e' : α' ≃ β' × γ) {K : Matrix β' β ℂ} (hK : Kᴴ * K = 1) :
    (place e e' K)ᴴ * place e e' K = 1 := by
  rw [place_conjTranspose, place_mul, hK, place_one]

/-- **`norm_place`** (`‖place K‖ = ‖K‖`).  `[Nonempty γ]` is needed: for empty `γ` the placed
operator is the empty matrix. -/
theorem norm_place [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α'] [Fintype β]
    [DecidableEq β] [Fintype β'] [DecidableEq β'] [Fintype γ] [Nonempty γ]
    (e : α ≃ β × γ) (e' : α' ≃ β' × γ) (K : Matrix β' β ℂ) : ‖place e e' K‖ = ‖K‖ := by
  rw [place, TC.norm_reindex]
  refine le_antisymm (TC.norm_kronecker_one_le K) ?_
  obtain ⟨g⟩ := ‹Nonempty γ›
  have hK : (K ⊗ₖ (1 : Matrix γ γ ℂ)).submatrix (fun b : β' => (b, g)) (fun b : β => (b, g)) =
      K := by
    ext x y
    simp
  calc ‖K‖ = ‖(K ⊗ₖ (1 : Matrix γ γ ℂ)).submatrix (fun b : β' => (b, g))
        (fun b : β => (b, g))‖ := by rw [hK]
    _ ≤ ‖K ⊗ₖ (1 : Matrix γ γ ℂ)‖ :=
        TC.norm_submatrix_le _ (fun _ _ h => congrArg Prod.fst h)
          (fun _ _ h => congrArg Prod.fst h)

end Place

/-! ### Controlled operators -/

section Ctrl

variable {α β γ : Type*}

/-- **Control.** `ctrl K₀ K₁ = |0⟩⟨0| ⊗ K₀ + |1⟩⟨1| ⊗ K₁`, control first, for operators between
arbitrary registers.  It generalizes `SimulationEdgesAux.ctrlBlock` (the case `α = β = Fin d`,
`ctrl_eq_ctrlBlock`). -/
def ctrl (K₀ K₁ : Matrix β α ℂ) : Matrix (Fin 2 × β) (Fin 2 × α) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then (if p.1 = 0 then K₀ p.2 q.2 else K₁ p.2 q.2) else 0

theorem ctrl_apply (K₀ K₁ : Matrix β α ℂ) (p : Fin 2 × β) (q : Fin 2 × α) :
    ctrl K₀ K₁ p q = if p.1 = q.1 then (if p.1 = 0 then K₀ p.2 q.2 else K₁ p.2 q.2) else 0 :=
  rfl

@[simp] theorem ctrl_apply_zero_zero (K₀ K₁ : Matrix β α ℂ) (b : β) (a : α) :
    ctrl K₀ K₁ (0, b) (0, a) = K₀ b a := by
  simp [ctrl]

@[simp] theorem ctrl_apply_one_one (K₀ K₁ : Matrix β α ℂ) (b : β) (a : α) :
    ctrl K₀ K₁ (1, b) (1, a) = K₁ b a := by
  simp [ctrl]

@[simp] theorem ctrl_apply_zero_one (K₀ K₁ : Matrix β α ℂ) (b : β) (a : α) :
    ctrl K₀ K₁ (0, b) (1, a) = 0 := by
  simp [ctrl]

@[simp] theorem ctrl_apply_one_zero (K₀ K₁ : Matrix β α ℂ) (b : β) (a : α) :
    ctrl K₀ K₁ (1, b) (0, a) = 0 := by
  simp [ctrl]

theorem ctrl_eq_ctrlBlock {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℂ) :
    ctrl P Q = SimulationEdgesAux.ctrlBlock P Q :=
  rfl

/-- The switch Kraus operator is controlled: `S_ij = ctrl (B_j A_i) (A_i B_j)`. -/
theorem switchKrausFull_eq_ctrl {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    switchKrausFull A B = ctrl (B * A) (A * B) :=
  rfl

/-- **`ctrl_conjTranspose`.** -/
theorem ctrl_conjTranspose (K₀ K₁ : Matrix β α ℂ) : (ctrl K₀ K₁)ᴴ = ctrl K₀ᴴ K₁ᴴ := by
  ext ⟨a, x⟩ ⟨b, y⟩
  fin_cases a <;> fin_cases b <;> simp [ctrl]

/-- **`ctrl_mul`.** -/
theorem ctrl_mul [Fintype β] (K₀ K₁ : Matrix γ β ℂ) (L₀ L₁ : Matrix β α ℂ) :
    ctrl K₀ K₁ * ctrl L₀ L₁ = ctrl (K₀ * L₀) (K₁ * L₁) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  fin_cases a <;> fin_cases b <;>
    simp [ctrl, Matrix.mul_apply, Fintype.sum_prod_type]

theorem ctrl_one [DecidableEq α] : ctrl (1 : Matrix α α ℂ) 1 = 1 := by
  ext ⟨a, x⟩ ⟨b, y⟩
  fin_cases a <;> fin_cases b <;> simp [ctrl, Matrix.one_apply]

/-- **`ctrl_isometry`.** A controlled pair of isometries is an isometry. -/
theorem ctrl_isometry [Fintype β] [DecidableEq α] {K₀ K₁ : Matrix β α ℂ} (h₀ : K₀ᴴ * K₀ = 1)
    (h₁ : K₁ᴴ * K₁ = 1) : (ctrl K₀ K₁)ᴴ * ctrl K₀ K₁ = 1 := by
  rw [ctrl_conjTranspose, ctrl_mul, h₀, h₁, ctrl_one]

theorem ctrl_zero : ctrl (0 : Matrix β α ℂ) 0 = 0 := by
  ext ⟨a, x⟩ ⟨b, y⟩
  fin_cases a <;> fin_cases b <;> simp [ctrl]

theorem ctrl_add (K₀ K₁ L₀ L₁ : Matrix β α ℂ) :
    ctrl (K₀ + L₀) (K₁ + L₁) = ctrl K₀ K₁ + ctrl L₀ L₁ := by
  ext ⟨a, x⟩ ⟨b, y⟩
  fin_cases a <;> fin_cases b <;> simp [ctrl]

theorem ctrl_sub (K₀ K₁ L₀ L₁ : Matrix β α ℂ) :
    ctrl (K₀ - L₀) (K₁ - L₁) = ctrl K₀ K₁ - ctrl L₀ L₁ := by
  ext ⟨a, x⟩ ⟨b, y⟩
  fin_cases a <;> fin_cases b <;> simp [ctrl]

theorem ctrl_smul (c : ℂ) (K₀ K₁ : Matrix β α ℂ) : ctrl (c • K₀) (c • K₁) = c • ctrl K₀ K₁ := by
  ext ⟨a, x⟩ ⟨b, y⟩
  fin_cases a <;> fin_cases b <;> simp [ctrl]

theorem ctrl_sum {ι : Type*} (s : Finset ι) (K₀ K₁ : ι → Matrix β α ℂ) :
    ctrl (∑ i ∈ s, K₀ i) (∑ i ∈ s, K₁ i) = ∑ i ∈ s, ctrl (K₀ i) (K₁ i) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  fin_cases a <;> fin_cases b <;> simp [ctrl, Matrix.sum_apply]

/-- The same operator on both branches. -/
theorem ctrl_self (K : Matrix β α ℂ) : ctrl K K = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ K := by
  ext ⟨a, x⟩ ⟨b, y⟩
  fin_cases a <;> fin_cases b <;> simp [ctrl]

theorem ctrl_smul_one [DecidableEq α] (c : ℂ) :
    ctrl (c • (1 : Matrix α α ℂ)) (c • 1) = c • (1 : Matrix (Fin 2 × α) (Fin 2 × α) ℂ) := by
  rw [ctrl_smul, ctrl_one]

/-- Block diagonal operators with positive semidefinite blocks are positive semidefinite. -/
theorem ctrl_posSemidef [Fintype α] [DecidableEq α] {X Y : Matrix α α ℂ} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) : (ctrl X Y).PosSemidef := by
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
  convert Matrix.posSemidef_conjTranspose_mul_self (ctrl A B) using 1
  rw [ctrl_conjTranspose, ctrl_mul]
  rfl

/-- Loewner monotonicity of `ctrl` (for the Gram bound of the projection lemma, which is block
diagonal in the control). -/
theorem ctrl_le_ctrl [Fintype α] [DecidableEq α] {X X' Y Y' : Matrix α α ℂ} (hX : X ≤ X')
    (hY : Y ≤ Y') : ctrl X Y ≤ ctrl X' Y' := by
  rw [Matrix.le_iff] at hX hY ⊢
  rw [← ctrl_sub]
  exact ctrl_posSemidef hX hY

end Ctrl

/-! ### Control inside a workspace -/

section CtrlVia

variable {α α' α'' α₀ α₀' α₀'' : Type*}

/-- Move the control to the front: `X × (Fin 2 × W) ≃ Fin 2 × (X × W)`.  In the circuits the
control is the first register of each workspace, which comes after the batch slot `X`. -/
def ctrlFirst (X W : Type*) : X × (Fin 2 × W) ≃ Fin 2 × (X × W) where
  toFun p := (p.2.1, (p.1, p.2.2))
  invFun p := (p.2.1, (p.1, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem ctrlFirst_apply (X W : Type*) (p : X × (Fin 2 × W)) :
    ctrlFirst X W p = (p.2.1, (p.1, p.2.2)) :=
  rfl

@[simp] theorem ctrlFirst_symm_apply (X W : Type*) (p : Fin 2 × (X × W)) :
    (ctrlFirst X W).symm p = (p.2.1, (p.1, p.2.2)) :=
  rfl

/-- **Control at a position.** `ctrl K₀ K₁` transported along `e : α ≃ Fin 2 × α₀` (input) and
`e' : α' ≃ Fin 2 × α₀'` (output), which locate the control.  A stage of a circuit that is block
diagonal in the control is `ctrlVia (ctrlFirst X W) (ctrlFirst X' W') K₀ K₁`; the encoder uses
`Equiv.refl (Fin 2 × Fin d)` on the input side, the decoder `Equiv.prodAssoc` on the output
side (`krausOf_ctrlVia`). -/
def ctrlVia (e : α ≃ Fin 2 × α₀) (e' : α' ≃ Fin 2 × α₀') (K₀ K₁ : Matrix α₀' α₀ ℂ) :
    Matrix α' α ℂ :=
  Matrix.reindex e'.symm e.symm (ctrl K₀ K₁)

theorem ctrlVia_apply (e : α ≃ Fin 2 × α₀) (e' : α' ≃ Fin 2 × α₀') (K₀ K₁ : Matrix α₀' α₀ ℂ)
    (a' : α') (a : α) : ctrlVia e e' K₀ K₁ a' a = ctrl K₀ K₁ (e' a') (e a) :=
  rfl

@[simp] theorem ctrlVia_refl (K₀ K₁ : Matrix α₀' α₀ ℂ) :
    ctrlVia (Equiv.refl _) (Equiv.refl _) K₀ K₁ = ctrl K₀ K₁ := by
  simp only [ctrlVia, Equiv.refl_symm, Matrix.reindex_refl_refl]

theorem ctrlVia_mul [Fintype α'] [Fintype α₀'] (e : α ≃ Fin 2 × α₀) (e' : α' ≃ Fin 2 × α₀')
    (e'' : α'' ≃ Fin 2 × α₀'') (K₀ K₁ : Matrix α₀'' α₀' ℂ) (L₀ L₁ : Matrix α₀' α₀ ℂ) :
    ctrlVia e' e'' K₀ K₁ * ctrlVia e e' L₀ L₁ = ctrlVia e e'' (K₀ * L₀) (K₁ * L₁) := by
  simp only [ctrlVia, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_mul_equiv,
    ctrl_mul]

theorem ctrlVia_conjTranspose (e : α ≃ Fin 2 × α₀) (e' : α' ≃ Fin 2 × α₀')
    (K₀ K₁ : Matrix α₀' α₀ ℂ) : (ctrlVia e e' K₀ K₁)ᴴ = ctrlVia e' e K₀ᴴ K₁ᴴ := by
  simp only [ctrlVia, Matrix.conjTranspose_reindex, ctrl_conjTranspose]

theorem ctrlVia_one [DecidableEq α] [DecidableEq α₀] (e : α ≃ Fin 2 × α₀) :
    ctrlVia e e (1 : Matrix α₀ α₀ ℂ) 1 = 1 := by
  simp only [ctrlVia, ctrl_one, Matrix.reindex_apply, Equiv.symm_symm,
    Matrix.submatrix_one_equiv]

theorem ctrlVia_isometry [DecidableEq α] [DecidableEq α₀] [Fintype α'] [Fintype α₀']
    (e : α ≃ Fin 2 × α₀) (e' : α' ≃ Fin 2 × α₀') {K₀ K₁ : Matrix α₀' α₀ ℂ}
    (h₀ : K₀ᴴ * K₀ = 1) (h₁ : K₁ᴴ * K₁ = 1) :
    (ctrlVia e e' K₀ K₁)ᴴ * ctrlVia e e' K₀ K₁ = 1 := by
  rw [ctrlVia_conjTranspose, ctrlVia_mul, h₀, h₁, ctrlVia_one]

/-- A batch of calls on the slot `X` acts in the same way on both branches ("both routes call
the same boxes at the same times"). -/
theorem kronecker_one_eq_ctrlVia {X X' W : Type*} [DecidableEq W] (K : Matrix X' X ℂ) :
    K ⊗ₖ (1 : Matrix (Fin 2 × W) (Fin 2 × W) ℂ) =
      ctrlVia (ctrlFirst X W) (ctrlFirst X' W) (K ⊗ₖ (1 : Matrix W W ℂ))
        (K ⊗ₖ (1 : Matrix W W ℂ)) := by
  ext ⟨x', c', w'⟩ ⟨x, c, w⟩
  fin_cases c' <;> fin_cases c <;> simp [ctrlVia, ctrl, Matrix.one_apply]

/-- Slices of a controlled Stinespring matrix whose environment `E` comes last (the decoder
stage, followed by the partial trace over the junk): the slice at `z` is controlled, with the
slices of the two branches. -/
theorem krausOf_ctrlVia {β E : Type*} (e : α ≃ Fin 2 × α₀) (K₀ K₁ : Matrix (β × E) α₀ ℂ)
    (z : E) :
    TC.krausOf (ctrlVia e (Equiv.prodAssoc (Fin 2) β E) K₀ K₁) z =
      ctrlVia e (Equiv.refl (Fin 2 × β)) (TC.krausOf K₀ z) (TC.krausOf K₁ z) :=
  rfl

end CtrlVia

end

end Indefinite.UB
