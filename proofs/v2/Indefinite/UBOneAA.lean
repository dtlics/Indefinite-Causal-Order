import Indefinite.UBRegisters
import Indefinite.UBMoments

/-!
# The one-`A` circuit, part A: register wrappers, stages and Kraus family (`UBOneAA`)

Upper-bound track, wave 3.  First part of the module `UBOneA`; consumers (`UBTheorems`) import
`Indefinite.UBOneA` only, which imports this file and adds the Kraus bijection, both routes, the
Gram defect and the error bound `oneA_error`.

**Paper.**  Section 4.1 (`sections/ports.tex`, `sec:late-input`) and Section 4.4
(`sec:budgets`, Theorem 6 `thm:separate`): a circuit making `N = N' + 1` parallel calls to `B`
followed by one call to `A`, using the exact port decoder for `B` on `|1⟩` and the late decoder
on `|0⟩`.

**Plan.**  Tier C outline, Part 5.5, row `UBOneA`, and resolution R27 (`OneAData` lives
in `UBBatchSlots`).  Source plan upper-bound outline, §2.10 ("The one-`A` circuit") and §5.2,
module 28.

## Register wrappers

`UBRegisters` defines `OneW2 d N' = Fin 2 × ((𝒬 × 𝒬) × ZC d N')` and
`OneJunk d N' = ZC d N' × ZC d N' × (𝒬 × 𝒬)` as `abbrev`s, with `6` and `10` copies of
`Fin _ → Fin d`, so synthesizing `DecidableEq` on their raw expansions exceeds Lean's default
`synthInstance.maxSize`.  As in `UBTree` (`ThreeBatchMem`, `OneAMem`), `OneARawZ` (for
`(𝒬 × 𝒬) × ZC d N'`) and `OneAJunk` (for `OneJunk d N'`) are plain `def`s with their own
`Fintype` and `DecidableEq` instances; they are definitionally equal to the `UBRegisters` types,
and `OneAWork2 d N' := Fin 2 × OneARawZ d N'` is definitionally equal to `OneW2 d N'`.

## Contents

* `OneARawZ`, `OneAWork2`, `OneAJunk` with `Fintype`/`DecidableEq` instances and accessors;
* `UBOneAAux`: basis-injection matrices `injMat`, register equivalences and stage embeddings;
* Stage branch matrices (`oneAEnc0/1`, `oneAMid0/1`, `oneADec0/1`), controlled stage isometries
  (`oneAEncIso`, `oneAMidIso`, `oneADecIso`), their isometry proofs and entry formulas;
* Known channels `oneAEnc`, `oneAMid`, `oneADec` and the composed channel `oneACircuitChannel`;
* Kraus family `oneAKfull`, branch families `oneAK0`, `oneAK1`, with `oneA_map` and `oneA_ctrl`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix QIT

namespace Indefinite.UB

noncomputable section

/-! ### Register wrappers with compact `Fintype` / `DecidableEq` instances -/

/-- `(rawslot, Zslot) : (𝒬 × 𝒬) × Z_B`, wrapped as a `def` so `Fintype`/`DecidableEq` stay
compact during instance synthesis (cf. `UBTree.OneAMem`). -/
def OneARawZ (d N' : ℕ) : Type :=
  ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) × ZC d N'

instance OneARawZ.instFintype (d N' : ℕ) : Fintype (OneARawZ d N') :=
  letI : Fintype ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) := inferInstance
  letI : Fintype (ZC d N') := inferInstance
  @instFintypeProd _ _ ‹_› ‹_›

instance OneARawZ.instDecidableEq (d N' : ℕ) : DecidableEq (OneARawZ d N') :=
  letI : DecidableEq ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) := inferInstance
  letI : DecidableEq (ZC d N') := inferInstance
  @instDecidableEqProd _ _ ‹_› ‹_›

namespace OneARawZ

def mk {d N' : ℕ} (raw : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) (z : ZC d N') :
    OneARawZ d N' :=
  (raw, z)

def raw {d N' : ℕ} (p : OneARawZ d N') : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d) :=
  Prod.fst p

def zslot {d N' : ℕ} (p : OneARawZ d N') : ZC d N' :=
  Prod.snd p

@[simp] theorem raw_mk {d N' : ℕ} (r : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d))
    (z : ZC d N') : (mk r z).raw = r :=
  rfl

@[simp] theorem zslot_mk {d N' : ℕ} (r : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d))
    (z : ZC d N') : (mk r z).zslot = z :=
  rfl

theorem ext {d N' : ℕ} {p q : OneARawZ d N'} (h1 : p.raw = q.raw) (h2 : p.zslot = q.zslot) :
    p = q :=
  Prod.ext h1 h2

@[simp] theorem mk_eta {d N' : ℕ} (p : OneARawZ d N') : mk p.raw p.zslot = p :=
  rfl

end OneARawZ

/-- Second workspace `Fin 2 × OneARawZ d N'` of the one-`A` circuit, definitionally equal to
`OneW2 d N'`, with fast `Fintype` and `DecidableEq` synthesis. -/
abbrev OneAWork2 (d N' : ℕ) : Type :=
  Fin 2 × OneARawZ d N'

/-- Discarded junk `(α, β, γ)` of the one-`A` circuit, definitionally equal to `OneJunk d N'`,
wrapped as a `def` so `Fintype` and `DecidableEq` stay compact. -/
def OneAJunk (d N' : ℕ) : Type :=
  OneJunk d N'

instance OneAJunk.instFintype (d N' : ℕ) : Fintype (OneAJunk d N') :=
  letI : Fintype (ZC d N') := inferInstance
  letI : Fintype ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) := inferInstance
  @instFintypeProd _ _ ‹_› (@instFintypeProd _ _ ‹_› ‹_›)

instance OneAJunk.instDecidableEq (d N' : ℕ) : DecidableEq (OneAJunk d N') :=
  letI : DecidableEq (ZC d N') := inferInstance
  letI : DecidableEq ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) := inferInstance
  @instDecidableEqProd _ _ ‹_› (@instDecidableEqProd _ _ ‹_› ‹_›)

namespace OneAJunk

def mk {d N' : ℕ} (α β : ZC d N') (γ : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) :
    OneAJunk d N' :=
  (α, β, γ)

def alpha {d N' : ℕ} (ξ : OneAJunk d N') : ZC d N' :=
  Prod.fst ξ

def beta {d N' : ℕ} (ξ : OneAJunk d N') : ZC d N' :=
  Prod.fst (Prod.snd ξ)

def gamma {d N' : ℕ} (ξ : OneAJunk d N') : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d) :=
  Prod.snd (Prod.snd ξ)

@[simp] theorem alpha_mk {d N' : ℕ} (α β : ZC d N')
    (γ : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) : (mk α β γ).alpha = α :=
  rfl

@[simp] theorem beta_mk {d N' : ℕ} (α β : ZC d N')
    (γ : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) : (mk α β γ).beta = β :=
  rfl

@[simp] theorem gamma_mk {d N' : ℕ} (α β : ZC d N')
    (γ : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) : (mk α β γ).gamma = γ :=
  rfl

theorem ext {d N' : ℕ} {ξ η : OneAJunk d N'} (h1 : ξ.alpha = η.alpha) (h2 : ξ.beta = η.beta)
    (h3 : ξ.gamma = η.gamma) : ξ = η :=
  Prod.ext h1 (Prod.ext h2 h3)

@[simp] theorem mk_eta {d N' : ℕ} (ξ : OneAJunk d N') : mk ξ.alpha ξ.beta ξ.gamma = ξ :=
  rfl

/-- Splitting a sum over `OneAJunk d N'` into its three coordinates `(α, β, γ)`. -/
theorem sum_eq {d N' : ℕ} {M : Type*} [AddCommMonoid M] (f : OneAJunk d N' → M) :
    ∑ ξ : OneAJunk d N', f ξ =
      ∑ α : ZC d N', ∑ β : ZC d N',
        ∑ γ : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d), f (mk α β γ) := by
  let e : OneAJunk d N' ≃
      ZC d N' × (ZC d N' × ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d))) :=
    Equiv.refl _
  rw [Fintype.sum_equiv e f (fun p => f (mk p.1 p.2.1 p.2.2)) (fun _ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Fintype.sum_prod_type]

end OneAJunk

/-! ### Register equivalences and basis-injection helpers -/

namespace UBOneAAux

/-- Branch register space after `enc` (control removed): `O^B × (t, ℐ^B)`. -/
abbrev OneB1 (d N' : ℕ) : Type :=
  (Fin (N' + 1) → Fin d) × (Fin d × (Fin (N' + 1) → Fin d))

/-- Branch register space after `mid` (control removed): `(Fin 1 → Fin d) × (rawslot, Zslot)`. -/
abbrev OneB2 (d N' : ℕ) : Type :=
  (Fin 1 → Fin d) × OneARawZ d N'

/-- Swap `((t, ℐ^B), O^B)` (port-program layout) with `O^B × (t, ℐ^B)` (`OneB1` layout). -/
def progToB1 (d N' : ℕ) :
    ((Fin d × (Fin (N' + 1) → Fin d)) × (Fin (N' + 1) → Fin d)) ≃ OneB1 d N' :=
  Equiv.prodComm _ _

/-- Group the `A` batch slot and `rawslot` of `OneB2` into the decoder input `((t, ℐ^B), O^B)`,
leaving `Zslot` as the untouched factor for `place`. -/
def dec0InEquiv (d N' : ℕ) :
    OneB2 d N' ≃ ((Fin d × (Fin (N' + 1) → Fin d)) × (Fin (N' + 1) → Fin d)) × ZC d N' where
  toFun p := (((p.1 0, p.2.raw.1), p.2.raw.2), p.2.zslot)
  invFun q := (fun _ => q.1.1.1, OneARawZ.mk (q.1.1.2, q.1.2) q.2)
  left_inv p := by
    rcases p with ⟨f, r⟩
    exact Prod.ext (funext fun s => by rw [Fin.eq_zero s]) (OneARawZ.ext rfl rfl)
  right_inv _ := rfl

/-- The matrix of a basis map `f : α → β`: entry `(b, a)` is `1` if `b = f a` and `0` otherwise.
When `f` is injective it is an isometry (`injMat_isometry`). -/
def injMat {α β : Type*} [DecidableEq β] (f : α → β) : Matrix β α ℂ :=
  Matrix.of fun b a => if b = f a then 1 else 0

@[simp] theorem injMat_apply {α β : Type*} [DecidableEq β] (f : α → β) (b : β) (a : α) :
    injMat f b a = if b = f a then 1 else 0 :=
  rfl

/-- An injective basis map gives an isometry. -/
theorem injMat_isometry {α β : Type*} [DecidableEq α] [Fintype β] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) : (injMat f)ᴴ * injMat f = 1 := by
  ext a₁ a₂
  rw [Matrix.mul_apply, Fintype.sum_eq_single (f a₁)]
  · simp [injMat, Matrix.one_apply, hf.eq_iff]
  · intro b hb
    simp [injMat, hb]

/-- Row `f a` of `injMat f * M` is row `a` of `M` when `f` is injective. -/
theorem injMat_mul_apply {α β γ : Type*} [Fintype α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (M : Matrix α γ ℂ) (a : α) (c : γ) :
    (injMat f * M) (f a) c = M a c := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single a]
  · simp [injMat]
  · intro a' ha'
    simp [injMat, hf.ne ha'.symm]

/-- Rows outside the range of `f` vanish in `injMat f * M`. -/
theorem injMat_mul_apply_of_not_mem {α β γ : Type*} [Fintype α] [DecidableEq β] (f : α → β)
    (M : Matrix α γ ℂ) (b : β) (c : γ) (hb : ∀ a, b ≠ f a) :
    (injMat f * M) b c = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp [injMat, hb a]

/-- Route 0 of `mid`: route target to the `A` batch slot, `(ℐ^B, O^B)` to `rawslot`,
`Zslot := z0`. -/
def mid0Embed (d N' : ℕ) [NeZero d] (q : OneB1 d N') : OneB2 d N' :=
  (fun _ : Fin 1 => q.2.1, OneARawZ.mk (q.2.2, q.1) (z0 d N'))

theorem mid0Embed_injective (d N' : ℕ) [NeZero d] : Function.Injective (mid0Embed d N') := by
  rintro ⟨o₁, t₁, x₁⟩ ⟨o₂, t₂, x₂⟩ h
  simp only [mid0Embed, Prod.mk.injEq] at h
  have ht : t₁ = t₂ := congrFun h.1 0
  have hraw : (x₁, o₁) = (x₂, o₂) := congrArg OneARawZ.raw h.2
  exact Prod.ext (Prod.mk.inj hraw).2 (Prod.ext ht (Prod.mk.inj hraw).1)

/-- Route 1 of `mid`, post-decoder embedding: `(t', z) ↦ (t' in A slot, rawslot := blank, z)`. -/
def mid1Embed (d N' : ℕ) [NeZero d] (p : Fin d × ZC d N') : OneB2 d N' :=
  (fun _ : Fin 1 => p.1, OneARawZ.mk (blank d N') p.2)

theorem mid1Embed_injective (d N' : ℕ) [NeZero d] : Function.Injective (mid1Embed d N') := by
  rintro ⟨t₁, z₁⟩ ⟨t₂, z₂⟩ h
  simp only [mid1Embed, Prod.mk.injEq] at h
  exact Prod.ext (congrFun h.1 0) (congrArg OneARawZ.zslot h.2)

/-- Route 0 of `dec`, post-decoder embedding: `((t'', α), β) ↦ (t'', (α, β, γ := blank))`. -/
def dec0Embed (d N' : ℕ) [NeZero d] (p : (Fin d × ZC d N') × ZC d N') : Fin d × OneAJunk d N' :=
  (p.1.1, OneAJunk.mk p.1.2 p.2 (blank d N'))

theorem dec0Embed_injective (d N' : ℕ) [NeZero d] : Function.Injective (dec0Embed d N') := by
  rintro ⟨⟨t₁, a₁⟩, b₁⟩ ⟨⟨t₂, a₂⟩, b₂⟩ h
  simp only [dec0Embed, Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext h.1 (congrArg OneAJunk.alpha h.2)) (congrArg OneAJunk.beta h.2)

/-- Route 1 of `dec`: `(f_t, (raw, zslot)) ↦ (f_t 0, (α := zslot, β := z0, γ := raw))`. -/
def dec1Embed (d N' : ℕ) [NeZero d] (p : OneB2 d N') : Fin d × OneAJunk d N' :=
  (p.1 0, OneAJunk.mk p.2.zslot (z0 d N') p.2.raw)

theorem dec1Embed_injective (d N' : ℕ) [NeZero d] : Function.Injective (dec1Embed d N') := by
  rintro ⟨f₁, r₁⟩ ⟨f₂, r₂⟩ h
  simp only [dec1Embed, Prod.mk.injEq] at h
  refine Prod.ext (funext fun s => by rw [Fin.eq_zero s]; exact h.1) ?_
  exact OneARawZ.ext (congrArg OneAJunk.gamma h.2) (congrArg OneAJunk.alpha h.2)

end UBOneAAux

/-! ### Known stages of the one-`A` circuit (UB plan §2.10) -/

section Stages

variable (d N' : ℕ) [NeZero d]

/-- `enc`, branch `c = 0`: prepare the middle program `T̂_B`. -/
def oneAEnc0 : Matrix (UBOneAAux.OneB1 d N') (Fin d) ℂ :=
  Matrix.reindex (UBOneAAux.progToB1 d N') (Equiv.refl (Fin d)) (middleData d N').progHat

/-- `enc`, branch `c = 1`: prepare `√G_B T̂_B` for exact retrieval of `B`. -/
def oneAEnc1 : Matrix (UBOneAAux.OneB1 d N') (Fin d) ℂ :=
  Matrix.reindex (UBOneAAux.progToB1 d N') (Equiv.refl (Fin d))
    (((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) *
      (middleData d N').progHat)

/-- Controlled `enc` isometry from `Fin 2 × Fin d` to `(Fin (N' + 1) → Fin d) × OneW1 d N'`. -/
def oneAEncIso : Matrix ((Fin (N' + 1) → Fin d) × OneW1 d N') (Fin 2 × Fin d) ℂ :=
  ctrlVia (Equiv.refl (Fin 2 × Fin d))
    (ctrlFirst (Fin (N' + 1) → Fin d) (Fin d × (Fin (N' + 1) → Fin d)))
    (oneAEnc0 d N') (oneAEnc1 d N')

theorem oneAEnc0_isometry : (oneAEnc0 d N')ᴴ * oneAEnc0 d N' = 1 := by
  simp only [oneAEnc0, Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Equiv.refl_symm,
    Matrix.submatrix_mul_equiv, (middleData d N').progHat_isometry, Matrix.submatrix_one_equiv]

theorem oneAEnc1_isometry : (oneAEnc1 d N')ᴴ * oneAEnc1 d N' = 1 := by
  have hS : ((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d)))ᴴ *
      ((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) =
      (middleData d N').gram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d)) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (middleData d N').sqrtGram_isHermitian.eq, ← Matrix.mul_kronecker_mul,
      (middleData d N').sqrtGram_mul_self, Matrix.mul_one]
  have h1 : (((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) *
      (middleData d N').progHat)ᴴ *
      (((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) *
      (middleData d N').progHat) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ (middleData d N').progHat, hS, ← Matrix.mul_assoc,
      (middleData d N').progHat_gram]
  simp only [oneAEnc1, Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Equiv.refl_symm,
    Matrix.submatrix_mul_equiv, h1, Matrix.submatrix_one_equiv]

theorem oneAEncIso_isometry : (oneAEncIso d N')ᴴ * oneAEncIso d N' = 1 :=
  ctrlVia_isometry _ _ (oneAEnc0_isometry d N') (oneAEnc1_isometry d N')

/-- `mid`, branch `c = 0`: target → `A` slot, `(ℐ^B, O^B)` → `rawslot`, `Zslot := z0`. -/
def oneAMid0 : Matrix (UBOneAAux.OneB2 d N') (UBOneAAux.OneB1 d N') ℂ :=
  UBOneAAux.injMat (UBOneAAux.mid0Embed d N')

/-- `mid`, branch `c = 1`: apply `U_B` on `(t, ℐ^B, O^B)`, route decoded target to the `A` slot,
`rawslot := blank`, `Zslot := z`. -/
def oneAMid1 : Matrix (UBOneAAux.OneB2 d N') (UBOneAAux.OneB1 d N') ℂ :=
  UBOneAAux.injMat (UBOneAAux.mid1Embed d N') *
    Matrix.reindex (Equiv.refl (Fin d × ZC d N')) (UBOneAAux.progToB1 d N')
      (middleData d N').decoder

/-- Controlled `mid` isometry from `(Fin (N' + 1) → Fin d) × OneW1 d N'` to
`(Fin 1 → Fin d) × OneAWork2 d N'`. -/
def oneAMidIso :
    Matrix ((Fin 1 → Fin d) × OneAWork2 d N') ((Fin (N' + 1) → Fin d) × OneW1 d N') ℂ :=
  ctrlVia (ctrlFirst (Fin (N' + 1) → Fin d) (Fin d × (Fin (N' + 1) → Fin d)))
    (ctrlFirst (Fin 1 → Fin d) (OneARawZ d N'))
    (oneAMid0 d N') (oneAMid1 d N')

theorem oneAMid0_isometry : (oneAMid0 d N')ᴴ * oneAMid0 d N' = 1 :=
  UBOneAAux.injMat_isometry (UBOneAAux.mid0Embed_injective d N')

theorem oneAMid1_isometry : (oneAMid1 d N')ᴴ * oneAMid1 d N' = 1 := by
  letI : DecidableEq (ZC d N') := inferInstance
  letI : DecidableEq (Fin d × ZC d N') := @instDecidableEqProd _ _ inferInstance ‹_›
  have hdec : (Matrix.reindex (Equiv.refl (Fin d × ZC d N')) (UBOneAAux.progToB1 d N')
      (middleData d N').decoder)ᴴ *
      Matrix.reindex (Equiv.refl (Fin d × ZC d N')) (UBOneAAux.progToB1 d N')
        (middleData d N').decoder = 1 := by
    simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Equiv.refl_symm,
      Matrix.submatrix_mul_equiv, (middleData d N').decoder_isometry, Matrix.submatrix_one_equiv]
  exact TC.iso_mul (UBOneAAux.injMat_isometry (UBOneAAux.mid1Embed_injective d N')) hdec

theorem oneAMidIso_isometry : (oneAMidIso d N')ᴴ * oneAMidIso d N' = 1 :=
  ctrlVia_isometry _ _ (oneAMid0_isometry d N') (oneAMid1_isometry d N')

/-- `dec`, branch `c = 0`: apply `U_B` on `(A slot, rawslot)`, output `(t'', (α, Zslot, blank))`. -/
def oneADec0 : Matrix (Fin d × OneAJunk d N') (UBOneAAux.OneB2 d N') ℂ :=
  UBOneAAux.injMat (UBOneAAux.dec0Embed d N') *
    place (UBOneAAux.dec0InEquiv d N') (Equiv.refl ((Fin d × ZC d N') × ZC d N'))
      (middleData d N').decoder

/-- `dec`, branch `c = 1`: keep target, output `(t, (Zslot, z0, rawslot))`. -/
def oneADec1 : Matrix (Fin d × OneAJunk d N') (UBOneAAux.OneB2 d N') ℂ :=
  UBOneAAux.injMat (UBOneAAux.dec1Embed d N')

/-- Controlled `dec` isometry from `(Fin 1 → Fin d) × OneAWork2 d N'` to
`(Fin 2 × Fin d) × OneAJunk d N'` (followed by tracing out `OneAJunk d N'`). -/
def oneADecIso :
    Matrix ((Fin 2 × Fin d) × OneAJunk d N') ((Fin 1 → Fin d) × OneAWork2 d N') ℂ :=
  ctrlVia (ctrlFirst (Fin 1 → Fin d) (OneARawZ d N'))
    (Equiv.prodAssoc (Fin 2) (Fin d) (OneAJunk d N'))
    (oneADec0 d N') (oneADec1 d N')

theorem oneADec0_isometry : (oneADec0 d N')ᴴ * oneADec0 d N' = 1 := by
  letI : DecidableEq (ZC d N') := inferInstance
  letI : DecidableEq (Fin d × ZC d N') := @instDecidableEqProd _ _ inferInstance ‹_›
  letI : DecidableEq ((Fin d × ZC d N') × ZC d N') := @instDecidableEqProd _ _ ‹_› ‹_›
  exact TC.iso_mul (UBOneAAux.injMat_isometry (UBOneAAux.dec0Embed_injective d N'))
    (place_isometry _ _ (middleData d N').decoder_isometry)

theorem oneADec1_isometry : (oneADec1 d N')ᴴ * oneADec1 d N' = 1 :=
  UBOneAAux.injMat_isometry (UBOneAAux.dec1Embed_injective d N')

theorem oneADecIso_isometry : (oneADecIso d N')ᴴ * oneADecIso d N' = 1 :=
  ctrlVia_isometry _ _ (oneADec0_isometry d N') (oneADec1_isometry d N')

/-! #### Entry formulas for the branch matrices -/

theorem oneAEnc0_apply (o : Fin (N' + 1) → Fin d) (t' : Fin d) (x : Fin (N' + 1) → Fin d)
    (t : Fin d) :
    oneAEnc0 d N' (o, (t', x)) t = (middleData d N').progHat ((t', x), o) t :=
  rfl

theorem oneAEnc1_apply (o : Fin (N' + 1) → Fin d) (t' : Fin d) (x : Fin (N' + 1) → Fin d)
    (t : Fin d) :
    oneAEnc1 d N' (o, (t', x)) t =
      (((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) *
        (middleData d N').progHat) ((t', x), o) t :=
  rfl

theorem oneAMid0_apply (f : Fin 1 → Fin d) (p : OneARawZ d N') (o : Fin (N' + 1) → Fin d)
    (t : Fin d) (x : Fin (N' + 1) → Fin d) :
    oneAMid0 d N' (f, p) (o, (t, x)) =
      if f 0 = t ∧ p.raw = (x, o) ∧ p.zslot = z0 d N' then 1 else 0 := by
  have heq : ((f, p) : UBOneAAux.OneB2 d N') = UBOneAAux.mid0Embed d N' (o, (t, x)) ↔
      f 0 = t ∧ p.raw = (x, o) ∧ p.zslot = z0 d N' := by
    constructor
    · intro h
      have h1 := congrFun (congrArg Prod.fst h) 0
      have h2 := congrArg (fun q : UBOneAAux.OneB2 d N' => q.2.raw) h
      have h3 := congrArg (fun q : UBOneAAux.OneB2 d N' => q.2.zslot) h
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact Prod.ext (funext fun s => by rw [Fin.eq_zero s]; exact h1) (OneARawZ.ext h2 h3)
  simp only [oneAMid0, UBOneAAux.injMat_apply, heq]

theorem oneAMid1_apply (f : Fin 1 → Fin d) (p : OneARawZ d N') (o : Fin (N' + 1) → Fin d)
    (t : Fin d) (x : Fin (N' + 1) → Fin d) :
    oneAMid1 d N' (f, p) (o, (t, x)) =
      if p.raw = blank d N' then (middleData d N').decoder (f 0, p.zslot) ((t, x), o) else 0 := by
  by_cases hraw : p.raw = blank d N'
  · rw [if_pos hraw, oneAMid1]
    have hp : (f, p) = UBOneAAux.mid1Embed d N' (f 0, p.zslot) :=
      Prod.ext (funext fun s => by rw [Fin.eq_zero s]; rfl) (OneARawZ.ext hraw rfl)
    rw [hp, UBOneAAux.injMat_mul_apply (UBOneAAux.mid1Embed_injective d N')]
    rfl
  · rw [if_neg hraw, oneAMid1]
    exact UBOneAAux.injMat_mul_apply_of_not_mem _ _ _ _ fun a h =>
      hraw (congrArg (fun q : UBOneAAux.OneB2 d N' => q.2.raw) h)

theorem oneADec0_apply (t'' : Fin d) (ξ : OneAJunk d N') (f : Fin 1 → Fin d) (p : OneARawZ d N') :
    oneADec0 d N' (t'', ξ) (f, p) =
      if ξ.beta = p.zslot ∧ ξ.gamma = blank d N' then
        (middleData d N').decoder (t'', ξ.alpha) ((f 0, p.raw.1), p.raw.2)
      else 0 := by
  by_cases hγ : ξ.gamma = blank d N'
  · rw [oneADec0]
    have hξ : (t'', ξ) = UBOneAAux.dec0Embed d N' ((t'', ξ.alpha), ξ.beta) :=
      Prod.ext rfl (OneAJunk.ext rfl rfl hγ)
    rw [hξ, UBOneAAux.injMat_mul_apply (UBOneAAux.dec0Embed_injective d N'), place_apply]
    simp [UBOneAAux.dec0InEquiv, hγ]
  · rw [if_neg (fun h => hγ h.2), oneADec0]
    exact UBOneAAux.injMat_mul_apply_of_not_mem _ _ _ _ fun a h =>
      hγ (congrArg (fun q : Fin d × OneAJunk d N' => q.2.gamma) h)

theorem oneADec1_apply (t'' : Fin d) (ξ : OneAJunk d N') (f : Fin 1 → Fin d) (p : OneARawZ d N') :
    oneADec1 d N' (t'', ξ) (f, p) =
      if t'' = f 0 ∧ ξ.alpha = p.zslot ∧ ξ.beta = z0 d N' ∧ ξ.gamma = p.raw then 1 else 0 := by
  have heq : ((t'', ξ) : Fin d × OneAJunk d N') = UBOneAAux.dec1Embed d N' (f, p) ↔
      t'' = f 0 ∧ ξ.alpha = p.zslot ∧ ξ.beta = z0 d N' ∧ ξ.gamma = p.raw := by
    constructor
    · intro h
      exact ⟨congrArg Prod.fst h, congrArg (fun q => q.2.alpha) h,
        congrArg (fun q => q.2.beta) h, congrArg (fun q => q.2.gamma) h⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact Prod.ext h1 (OneAJunk.ext h2 h3 h4)
  simp only [oneADec1, UBOneAAux.injMat_apply, heq]

/-! #### The three known channels and the composed circuit channel -/

/-- The known encoding channel `enc` of the one-`A` circuit (UB plan §2.10). -/
def oneAEnc : Channel (Fin 2 × Fin d) ((Fin (N' + 1) → Fin d) × OneW1 d N') :=
  TC.isoChannel (oneAEncIso d N') (oneAEncIso_isometry d N')

/-- The known middle channel `mid` of the one-`A` circuit (UB plan §2.10). -/
def oneAMid : Channel ((Fin (N' + 1) → Fin d) × OneW1 d N') ((Fin 1 → Fin d) × OneAWork2 d N') :=
  TC.isoChannel (oneAMidIso d N') (oneAMidIso_isometry d N')

/-- The known decoding channel `dec` of the one-`A` circuit (UB plan §2.10). -/
def oneADec : Channel ((Fin 1 → Fin d) × OneAWork2 d N') (Fin 2 × Fin d) :=
  TC.dilChannel (oneADecIso d N') (oneADecIso_isometry d N')

/-- The channel `dec ∘ A^{⊗1} ∘ mid ∘ B^{⊗(N'+1)} ∘ enc` of the one-`A` circuit.
This is definitionally equal (`rfl`) to `oneAChannel` (`UBBatchSlots`) on the `OneAData` formed
from `OneW1 d N'`, `OneAWork2 d N'`, `oneAEnc d N'`, `oneAMid d N'`, `oneADec d N'`. -/
def oneACircuitChannel {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    Channel (Fin 2 × Fin d) (Fin 2 × Fin d) :=
  (oneADec d N').comp ((TC.batch 1 (OneAWork2 d N') A hA).comp ((oneAMid d N').comp
    ((TC.batch (N' + 1) (OneW1 d N') B hB).comp (oneAEnc d N'))))

end Stages

/-! ### Kraus family and block-diagonal structure in the control -/

section KrausFamily

variable (d N' : ℕ) [NeZero d]

/-- Full Kraus operators of the one-`A` circuit, indexed by `(i, j, ξ)` (`A` environment `i`,
`N' + 1` `B` environments `j`, discarded junk `ξ : OneAJunk d N'`). -/
def oneAKfull {I J : Type} (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (q : I × (Fin (N' + 1) → J) × OneAJunk d N') : CMatrix (Fin 2 × Fin d) :=
  TC.krausOf (oneADecIso d N') q.2.2 *
    (TC.piKraus A (fun _ : Fin 1 => q.1) ⊗ₖ (1 : CMatrix (OneAWork2 d N'))) *
    oneAMidIso d N' *
    (TC.piKraus B q.2.1 ⊗ₖ (1 : CMatrix (OneW1 d N'))) *
    oneAEncIso d N'

/-- Branch `c = 0` (late `B` decoder, `A` then `B`) of `oneAKfull`. -/
def oneAK0 {I J : Type} (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (q : I × (Fin (N' + 1) → J) × OneAJunk d N') : CMatrix (Fin d) :=
  TC.krausOf (oneADec0 d N') q.2.2 *
    (TC.piKraus A (fun _ : Fin 1 => q.1) ⊗ₖ (1 : CMatrix (OneARawZ d N'))) *
    oneAMid0 d N' *
    (TC.piKraus B q.2.1 ⊗ₖ (1 : CMatrix (Fin d × (Fin (N' + 1) → Fin d)))) *
    oneAEnc0 d N'

/-- Branch `c = 1` (exact `B` decoder, `B` then `A`) of `oneAKfull`. -/
def oneAK1 {I J : Type} (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (q : I × (Fin (N' + 1) → J) × OneAJunk d N') : CMatrix (Fin d) :=
  TC.krausOf (oneADec1 d N') q.2.2 *
    (TC.piKraus A (fun _ : Fin 1 => q.1) ⊗ₖ (1 : CMatrix (OneARawZ d N'))) *
    oneAMid1 d N' *
    (TC.piKraus B q.2.1 ⊗ₖ (1 : CMatrix (Fin d × (Fin (N' + 1) → Fin d)))) *
    oneAEnc1 d N'

/-- **Kraus map of the one-`A` circuit** (UB plan module 28: `oneA_map`).

Proof sketch.  Unfold `oneACircuitChannel`, `oneAEnc`, `oneAMid`, `oneADec` and compose the five
Kraus maps from the inside out with `TC.comp_isoChannel_map`, `TC.isoChannel_comp_map`,
`TC.comp_map_ofKraus`, `TC.batch_map` and `TC.dilChannel_map`.  Then reindex
`((Fin (N' + 1) → J) × (Fin 1 → I)) × OneAJunk d N'` to `I × (Fin (N' + 1) → J) × OneAJunk d N'`
by `((j, f), ξ) ↦ (f 0, j, ξ)` (`TC.ofKraus_equiv`; `f = fun _ => f 0` by `Fin.eq_zero`) and
reassociate matrix products with `Matrix.mul_assoc`. -/
theorem oneA_map {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (oneACircuitChannel d N' A B hA hB).map = MatrixMap.ofKraus (oneAKfull d N' A B) := by
  apply LinearMap.ext
  intro X
  rw [oneACircuitChannel, TC.channel_comp_map, TC.channel_comp_map, TC.channel_comp_map,
    TC.channel_comp_map]
  simp only [LinearMap.comp_apply, oneAEnc, oneAMid, oneADec, TC.isoChannel_apply,
    TC.dilChannel_map, TC.batch_map, TC.ofKraus_apply, oneAKfull,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [Finset.sum_comm]
  trans ∑ f : Fin 1 → I, ∑ j : Fin (N' + 1) → J, ∑ ξ : OneAJunk d N',
      TC.krausOf (oneADecIso d N') ξ *
        ((TC.piKraus A f ⊗ₖ (1 : CMatrix (OneAWork2 d N'))) *
          (oneAMidIso d N' *
            ((TC.piKraus B j ⊗ₖ (1 : CMatrix (OneW1 d N'))) *
              (oneAEncIso d N' *
                (X *
                  ((oneAEncIso d N')ᴴ *
                    ((TC.piKraus B j ⊗ₖ (1 : CMatrix (OneW1 d N')))ᴴ *
                      ((oneAMidIso d N')ᴴ *
                        ((TC.piKraus A f ⊗ₖ (1 : CMatrix (OneAWork2 d N')))ᴴ *
                          (TC.krausOf (oneADecIso d N') ξ)ᴴ)))))))))
  · refine Finset.sum_congr rfl fun f _ => Finset.sum_comm
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) I) _ _ fun f => ?_
  rw [Fintype.sum_prod_type]
  have hf : f = fun _ : Fin 1 => Equiv.funUnique (Fin 1) I f :=
    funext fun s => congrArg f (Subsingleton.elim s default)
  conv_lhs => rw [hf]

/-- **Block diagonality in the control** (UB plan module 28: `oneA_ctrl`): every Kraus operator
of the one-`A` circuit is `ctrl (oneAK0 …) (oneAK1 …)`. -/
theorem oneA_ctrl {I J : Type} (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (q : I × (Fin (N' + 1) → J) × OneAJunk d N') :
    oneAKfull d N' A B q = ctrl (oneAK0 d N' A B q) (oneAK1 d N' A B q) := by
  unfold oneAKfull oneAK0 oneAK1 oneADecIso oneAMidIso oneAEncIso
  rw [krausOf_ctrlVia, kronecker_one_eq_ctrlVia, kronecker_one_eq_ctrlVia,
    ctrlVia_mul, ctrlVia_mul, ctrlVia_mul, ctrlVia_mul, ctrlVia_refl]

end KrausFamily

end

end Indefinite.UB
