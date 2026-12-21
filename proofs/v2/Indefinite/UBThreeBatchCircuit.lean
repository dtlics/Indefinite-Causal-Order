import Indefinite.UBThreeBatchCircuitA

/-!
# The three-batch circuit (`UBThreeBatchCircuit`)

Upper-bound track, wave 3.  Register wrappers (`TBW2Tail`, `TBWork2`, `TBW3Tail`, `TBWork3`,
`TBJunk`, `TBB1`, `TBB2`, `TBB3`), the accessible correction operators (`Xacc`, `pXacc`, `fXacc`,
`progMatB`, `dec0Core`, with S4 and S6) and the auxiliary register equivalences/embeddings live in
`UBThreeBatchCircuitA`, imported here; consumers (`UBRouteOne`, `UBRouteZeroLift`, and through them
`UBRouteZero` and `UBThreeBatchTheorem`) import this file only.

**Paper.**  Section 4.2 (`sections/ports.tex`, `sec:simulation`, Theorem 5 `thm:ub-three-batch`,
Figure `batches`) and Appendix G.3 (`sections/decoder.tex`, `app:two-programs`): the concrete
three-batch circuit with schedule `A^{⊗m} → B^{⊗N} → A^{⊗m}`, using Bell-pair port programs on both
`A` batches (`m = m' + 1`) and the correlated middle program on the `B` batch (`N = N' + 1`).
Upper row (`c = 0`): `T | p(X₁) T_B | J | U_B p(D) U_A f(X₂)`.  Lower row (`c = 1`):
`T | U_B √G_B T_B | J | U_A`.  Both routes call the same boxes at the same times, only known
operations are controlled, and no stage touches an environment (S7).

**Plan.**  Tier C outline, Part 5.5, row `UBThreeBatchCircuit` ("`circuit d m' N' :
TC.ThreeBatchData`; Stinespring operator `Kfull`; two-slot layout (FLAG-8, FLAG-9)") and
resolution R2 (`TC.ThreeBatchData`, `TC.threeBatchChannel` live in `TCBase`).  Source plan
upper-bound outline: §1.1 D14, §1.2 S3–S7, §2.9 ("Register layout", "Stages", "Kraus family",
D-f, FLAG-8, FLAG-9) and §5.2 module 24 (`encIso`, `mid1Iso`, `mid2Iso`, `decIso`, their isometry
lemmas, `circuit`, `Kfull`, `K0`, `K1`, `circuit_map`, `Kfull_ctrl`).

## Two-slot layout (D-f, FLAG-8, FLAG-9)

The `B` decoder `U_B` runs in `mid₂` on control `1` and in `dec` on control `0`.  To align the
discarded junk registers on both routes so that a single junk-dependent Kraus bijection `kbij`
(`UBRouteOne`, `UBRouteZeroLift`) compares them, `W₃` carries both `rawslot : 𝒬 × 𝒬` and
`Zslot : Z_B`, and `TBJunk` carries `(Z_A, α, β, γ, ℐ¹, O¹)`:
* route `0`: `mid₂` moves `(ℐ^B, O^B) → rawslot` and sets `Zslot := z0`; `dec` runs `U_B` on
  `(t', rawslot)` giving `α`, sets `β := Zslot` and `γ := blank`;
* route `1`: `mid₂` runs `U_B` giving `Zslot` and sets `rawslot := blank`; `dec` sets
  `α := Zslot`, `β := z0` and `γ := rawslot`.

Every stage is an isometry on all inputs (`encIso_isometry`, `mid1Iso_isometry`,
`mid2Iso_isometry`, `decIso_isometry`), block diagonal in the control (`ctrlVia`), and holds for
all `d ≥ 1` (`[NeZero d]`) and all `m', N' : ℕ` (no `2 ≤ d` or `d² ≤ m ≤ N` hypothesis is needed
to construct the circuit).

## Contents

* Stage branch matrices (`encBranch`, `mid1_0`, `mid1_1`, `mid2_0`, `mid2_1`, `dec0`, `dec1`),
  controlled stage isometries (`encIso`, `mid1Iso`, `mid2Iso`, `decIso`) and their isometry proofs;
* Entry formulas (`encBranch_apply`, `mid1_0_apply`, `mid1_0_apply_eq`, `mid1_1_apply`,
  `mid2_0_apply`, `mid2_1_apply`, `dec0_apply`, `dec1_apply`) and batch-stage interactions
  (`batchA1_mul_encBranch_apply`, `batchB_mul_mid1_0_apply` (S4), `batchB_mul_mid1_1_apply`,
  `batchA2_mul_mid2_0_apply` (S5), `batchA2_mul_mid2_1_apply`);
* **`circuit`** `d m' N' : TC.ThreeBatchData d (m' + 1) (N' + 1)`, Kraus family `Kfull` and branch
  families `K0`, `K1`, with **`circuit_map`** and **`Kfull_ctrl`**.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix QIT

namespace Indefinite.UB

noncomputable section

/-! ### The four known stages and their isometries (UB plan §2.9, module 24) -/

section Stages

variable (d m' N' : ℕ) [NeZero d]

/-- Branch matrix of `enc` (identical on `c = 0` and `c = 1`): prepare `m' + 1` Bell pairs `T̂_A`
on `(ℐ¹, O¹)`. -/
def encBranch : Matrix (TBB1 d m') (Fin d) ℂ :=
  Matrix.reindex (UBThreeBatchCircuitAux.b1ToA0 d m').symm (Equiv.refl (Fin d))
    (bellData d m').progHat

/-- **Stage 1 (`encIso`, UB module 24)**: controlled `enc` isometry from `Fin 2 × Fin d` to
`(Fin (m' + 1) → Fin d) × W1 d m'`. -/
def encIso : Matrix ((Fin (m' + 1) → Fin d) × W1 d m') (Fin 2 × Fin d) ℂ :=
  ctrlVia (Equiv.refl (Fin 2 × Fin d))
    (ctrlFirst (Fin (m' + 1) → Fin d) (Fin d × (Fin (m' + 1) → Fin d)))
    (encBranch d m') (encBranch d m')

theorem encBranch_isometry : (encBranch d m')ᴴ * encBranch d m' = 1 := by
  simp only [encBranch, Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Equiv.refl_symm,
    Matrix.submatrix_mul_equiv, (bellData d m').progHat_isometry, Matrix.submatrix_one_equiv]

theorem encIso_isometry : (encIso d m')ᴴ * encIso d m' = 1 :=
  ctrlVia_isometry _ _ (encBranch_isometry d m') (encBranch_isometry d m')

/-- `mid₁`, branch `c = 0`: append `|prog_N⟩` on `(ℐ^B, O^B)` and apply `p(X₁)` on
`(t, ℐ¹, O¹, ℐ^B)` (S4). -/
def mid1_0 : Matrix (TBB2 d m' N') (TBB1 d m') ℂ :=
  Matrix.reindex (UBThreeBatchCircuitAux.b2ToA0B d m' N').symm
    (UBThreeBatchCircuitAux.b1ToA0 d m').symm
    ((pXacc d m' N' ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) * progMatB d m' N')

/-- `mid₁`, branch `c = 1`: leave `(ℐ¹, O¹)` untouched and prepare `√G_B T̂_B` on `(t, ℐ^B, O^B)`. -/
def mid1_1 : Matrix (TBB2 d m' N') (TBB1 d m') ℂ :=
  place (UBThreeBatchCircuitAux.b1ToTFirst d m') (UBThreeBatchCircuitAux.b2ToBTFirst d m' N')
    (((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) *
      (middleData d N').progHat)

/-- **Stage 2 (`mid1Iso`, UB module 24)**: controlled `mid₁` isometry from
`(Fin (m' + 1) → Fin d) × W1 d m'` to `(Fin (N' + 1) → Fin d) × TBWork2 d m' N'`. -/
def mid1Iso :
    Matrix ((Fin (N' + 1) → Fin d) × TBWork2 d m' N') ((Fin (m' + 1) → Fin d) × W1 d m') ℂ :=
  ctrlVia (ctrlFirst (Fin (m' + 1) → Fin d) (Fin d × (Fin (m' + 1) → Fin d)))
    (ctrlFirst (Fin (N' + 1) → Fin d) (TBW2Tail d m' N'))
    (mid1_0 d m' N') (mid1_1 d m' N')

theorem mid1_0_isometry : (mid1_0 d m' N')ᴴ * mid1_0 d m' N' = 1 := by
  simp only [mid1_0, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, pXacc_progMatB_isometry d m' N', Matrix.submatrix_one_equiv]

theorem mid1_1_isometry : (mid1_1 d m' N')ᴴ * mid1_1 d m' N' = 1 := by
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
  exact place_isometry _ _ h1

theorem mid1Iso_isometry : (mid1Iso d m' N')ᴴ * mid1Iso d m' N' = 1 :=
  ctrlVia_isometry _ _ (mid1_0_isometry d m' N') (mid1_1_isometry d m' N')

/-- `mid₂`, branch `c = 0`: apply `Ĵ₂ = √G_A T̂_A` to the target, move `(ℐ^B, O^B) → rawslot`,
set `Zslot := z0`, and keep `(ℐ¹, O¹)` untouched (S5). -/
def mid2_0 : Matrix (TBB3 d m' N') (TBB2 d m' N') ℂ :=
  UBThreeBatchCircuitAux.injMat (UBThreeBatchCircuitAux.mid2_0Embed d m' N') *
    place (UBThreeBatchCircuitAux.b2ToMid2_0In d m' N') (Equiv.refl _) (crossJhat d m')

/-- `mid₂`, branch `c = 1`: apply `U_B` to `(t, ℐ^B, O^B)` giving `(t', Zslot)`, apply `Ĵ₂` to
`t'`, set `rawslot := blank`, and keep `(ℐ¹, O¹)` untouched. -/
def mid2_1 : Matrix (TBB3 d m' N') (TBB2 d m' N') ℂ :=
  UBThreeBatchCircuitAux.injMat (UBThreeBatchCircuitAux.mid2_1Embed d m' N') *
    place (UBThreeBatchCircuitAux.mid2_1MidEquiv d m' N') (Equiv.refl _) (crossJhat d m') *
    place (UBThreeBatchCircuitAux.b2ToBTFirst d m' N') (Equiv.refl _) (middleData d N').decoder

/-- **Stage 3 (`mid2Iso`, UB module 24)**: controlled `mid₂` isometry from
`(Fin (N' + 1) → Fin d) × TBWork2 d m' N'` to `(Fin (m' + 1) → Fin d) × TBWork3 d m' N'`. -/
def mid2Iso :
    Matrix ((Fin (m' + 1) → Fin d) × TBWork3 d m' N')
      ((Fin (N' + 1) → Fin d) × TBWork2 d m' N') ℂ :=
  ctrlVia (ctrlFirst (Fin (N' + 1) → Fin d) (TBW2Tail d m' N'))
    (ctrlFirst (Fin (m' + 1) → Fin d) (TBW3Tail d m' N'))
    (mid2_0 d m' N') (mid2_1 d m' N')

theorem mid2_0_isometry : (mid2_0 d m' N')ᴴ * mid2_0 d m' N' = 1 :=
  TC.iso_mul (UBThreeBatchCircuitAux.injMat_isometry
      (UBThreeBatchCircuitAux.mid2_0Embed_injective d m' N'))
    (place_isometry _ _ (crossJhat_isometry d m'))

theorem mid2_1_isometry : (mid2_1 d m' N')ᴴ * mid2_1 d m' N' = 1 :=
  TC.iso_mul
    (TC.iso_mul
      (UBThreeBatchCircuitAux.injMat_isometry
        (UBThreeBatchCircuitAux.mid2_1Embed_injective d m' N'))
      (place_isometry _ _ (crossJhat_isometry d m')))
    (place_isometry _ _ (middleData d N').decoder_isometry)

theorem mid2Iso_isometry : (mid2Iso d m' N')ᴴ * mid2Iso d m' N' = 1 :=
  ctrlVia_isometry _ _ (mid2_0_isometry d m' N') (mid2_1_isometry d m' N')

/-- `dec`, branch `c = 0`: apply `dec0Core = p(D) U_A f(X₂)` on `(t, ℐ², O², ℐ^B)`, then `U_B`
on `(t', rawslot)` giving `(t'', α)`, and output junk `(z_A, α, β := Zslot, γ := blank, ℐ¹, O¹)`
(S6). -/
def dec0 : Matrix (Fin d × TBJunk d m' N') (TBB3 d m' N') ℂ :=
  UBThreeBatchCircuitAux.injMat (UBThreeBatchCircuitAux.dec0Embed d m' N') *
    place (UBThreeBatchCircuitAux.dec0MidEquiv d m' N') (Equiv.refl _) (middleData d N').decoder *
    place (UBThreeBatchCircuitAux.b3ToDec0In d m' N') (Equiv.refl _) (dec0Core d m' N')

/-- `dec`, branch `c = 1`: apply `U_A` on `(t, ℐ², O²)` giving `(t', z_A)`, and output junk
`(z_A, α := Zslot, β := z0, γ := rawslot, ℐ¹, O¹)`. -/
def dec1 : Matrix (Fin d × TBJunk d m' N') (TBB3 d m' N') ℂ :=
  UBThreeBatchCircuitAux.injMat (UBThreeBatchCircuitAux.dec1Embed d m' N') *
    place (UBThreeBatchCircuitAux.b3ToDec1In d m' N') (Equiv.refl _) (bellData d m').decoder

/-- **Stage 4 (`decIso`, UB module 24)**: controlled `dec` isometry from
`(Fin (m' + 1) → Fin d) × TBWork3 d m' N'` to `(Fin 2 × Fin d) × TBJunk d m' N'` (followed by
tracing out `TBJunk d m' N'`). -/
def decIso :
    Matrix ((Fin 2 × Fin d) × TBJunk d m' N') ((Fin (m' + 1) → Fin d) × TBWork3 d m' N') ℂ :=
  ctrlVia (ctrlFirst (Fin (m' + 1) → Fin d) (TBW3Tail d m' N'))
    (Equiv.prodAssoc (Fin 2) (Fin d) (TBJunk d m' N'))
    (dec0 d m' N') (dec1 d m' N')

theorem dec0_isometry : (dec0 d m' N')ᴴ * dec0 d m' N' = 1 :=
  TC.iso_mul
    (TC.iso_mul
      (UBThreeBatchCircuitAux.injMat_isometry
        (UBThreeBatchCircuitAux.dec0Embed_injective d m' N'))
      (place_isometry _ _ (middleData d N').decoder_isometry))
    (place_isometry _ _ (dec0Core_isometry d m' N'))

theorem dec1_isometry : (dec1 d m' N')ᴴ * dec1 d m' N' = 1 :=
  TC.iso_mul
    (UBThreeBatchCircuitAux.injMat_isometry
      (UBThreeBatchCircuitAux.dec1Embed_injective d m' N'))
    (place_isometry _ _ (bellData d m').decoder_isometry)

theorem decIso_isometry : (decIso d m' N')ᴴ * decIso d m' N' = 1 :=
  ctrlVia_isometry _ _ (dec0_isometry d m' N') (dec1_isometry d m' N')

/-! #### Entry formulas for the branch matrices -/

theorem encBranch_apply (o₁ : Fin (m' + 1) → Fin d) (t' : Fin d) (x₁ : Fin (m' + 1) → Fin d)
    (t : Fin d) :
    encBranch d m' (o₁, (t', x₁)) t = (bellData d m').progHat ((t', x₁), o₁) t :=
  rfl

theorem mid1_0_apply (oB : Fin (N' + 1) → Fin d) (w2 : TBW2Tail d m' N')
    (o₁ : Fin (m' + 1) → Fin d) (t : Fin d) (x₁ : Fin (m' + 1) → Fin d) :
    mid1_0 d m' N' (oB, w2) (o₁, (t, x₁)) =
      ((pXacc d m' N' ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) * progMatB d m' N')
        ((((w2.t, w2.i1), w2.o1), w2.iB), oB) ((t, x₁), o₁) :=
  rfl

/-- Expanded entry formula for `mid1_0`: `p(X₁)` applied to `(t, ℐ¹, O¹, ℐ^B)` after appending
`|prog_N⟩` on `(ℐ^B, O^B)`.

Proof sketch.  Unfold `mid1_0_apply` and expand the matrix product with `Fintype.sum_prod_type`;
`1_{O^B}` collapses the sum over `oB'` to `oB`, and `progMatB_apply` collapses the `AReg0` sum to
`((t, x₁), o₁)`. -/
private theorem sum_kron_one_mul' {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix m n ℂ) (i : m) (k : p) (f : n × p → ℂ) :
    ∑ b : n × p, (A ⊗ₖ (1 : Matrix p p ℂ)) (i, k) b * f b = ∑ a, A i a * f (a, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single k]
  · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
  · intro b hb
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hb), mul_zero, zero_mul]

private theorem sum_one_kron_mul' {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix m n ℂ) (k : p) (i : m) (f : p × n → ℂ) :
    ∑ b : p × n, ((1 : Matrix p p ℂ) ⊗ₖ A) (k, i) b * f b = ∑ a, A i a * f (k, a) := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single k]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul]
  · intro b hb
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hb), zero_mul, zero_mul]

theorem mid1_0_apply_eq (oB : Fin (N' + 1) → Fin d) (w2 : TBW2Tail d m' N')
    (o₁ : Fin (m' + 1) → Fin d) (t : Fin d) (x₁ : Fin (m' + 1) → Fin d) :
    mid1_0 d m' N' (oB, w2) (o₁, (t, x₁)) =
      ∑ xB : Fin (N' + 1) → Fin d,
        pXacc d m' N' (((w2.t, w2.i1), w2.o1), w2.iB) (((t, x₁), o₁), xB) *
          (middleData d N').rt xB oB := by
  rw [mid1_0_apply, Matrix.mul_apply, sum_kron_one_mul', Fintype.sum_prod_type,
    Fintype.sum_eq_single ((t, x₁), o₁)]
  · simp only [progMatB_apply, if_true]
  · intro a ha
    simp only [progMatB_apply, if_neg ha, mul_zero, Finset.sum_const_zero]

theorem mid1_1_apply (oB : Fin (N' + 1) → Fin d) (w2 : TBW2Tail d m' N')
    (o₁ : Fin (m' + 1) → Fin d) (t : Fin d) (x₁ : Fin (m' + 1) → Fin d) :
    mid1_1 d m' N' (oB, w2) (o₁, (t, x₁)) =
      if w2.i1 = x₁ ∧ w2.o1 = o₁ then
        (((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) *
          (middleData d N').progHat) ((w2.t, w2.iB), oB) t
      else 0 := by
  rw [mid1_1, place_apply]
  simp [UBThreeBatchCircuitAux.b1ToTFirst, UBThreeBatchCircuitAux.b2ToBTFirst]

/-- Entry formula for `mid2_0`.

Proof sketch.  Case-split on `w3.zslot = z0 d N'`.  If false, `(o₂, w3)` is outside the range of
`mid2_0Embed` (`injMat_mul_apply_of_not_mem`); if true, apply `injMat_mul_apply` with
`mid2_0Embed_injective` and simplify `place_apply`. -/
theorem mid2_0_apply (o₂ : Fin (m' + 1) → Fin d) (w3 : TBW3Tail d m' N')
    (oB : Fin (N' + 1) → Fin d) (w2 : TBW2Tail d m' N') :
    mid2_0 d m' N' (o₂, w3) (oB, w2) =
      if w3.i1 = w2.i1 ∧ w3.o1 = w2.o1 ∧ w3.raw = (w2.iB, oB) ∧ w3.zslot = z0 d N' then
        crossJhat d m' ((w3.t, w3.i2), o₂) w2.t
      else 0 := by
  rw [mid2_0]
  by_cases hz : w3.zslot = z0 d N'
  · have hq : (o₂, w3) = UBThreeBatchCircuitAux.mid2_0Embed d m' N'
        (((w3.t, w3.i2), o₂), ((w3.i1, w3.o1), w3.raw)) :=
      Prod.ext rfl (TBW3Tail.ext rfl rfl rfl rfl rfl hz)
    conv_lhs => rw [hq]
    rw [UBThreeBatchCircuitAux.injMat_mul_apply (UBThreeBatchCircuitAux.mid2_0Embed_injective d m' N'),
      place_apply]
    simp [UBThreeBatchCircuitAux.b2ToMid2_0In, hz, and_assoc]
  · rw [UBThreeBatchCircuitAux.injMat_mul_apply_of_not_mem]
    · simp [hz]
    · intro a ha
      exact hz (congrArg (fun p : TBB3 d m' N' => p.2.zslot) ha)

/-- Entry formula for `mid2_1`.

Proof sketch.  Case-split on `w3.raw = blank d N'`: outside the range of `mid2_1Embed` the entry
vanishes (`injMat_mul_apply_of_not_mem`); inside the range, `injMat_mul_apply` leaves the product
of the two `place` matrices, whose intermediate sum over `(Fin d × Z_B) × (𝒫 × 𝒫)` collapses
`Z_B` to `w3.zslot` and `(𝒫 × 𝒫)` to `(w3.i1, w3.o1) = (w2.i1, w2.o1)`, leaving the sum over
`t' : Fin d`. -/
theorem mid2_1_apply (o₂ : Fin (m' + 1) → Fin d) (w3 : TBW3Tail d m' N')
    (oB : Fin (N' + 1) → Fin d) (w2 : TBW2Tail d m' N') :
    mid2_1 d m' N' (o₂, w3) (oB, w2) =
      if w3.i1 = w2.i1 ∧ w3.o1 = w2.o1 ∧ w3.raw = blank d N' then
        ∑ t' : Fin d,
          crossJhat d m' ((w3.t, w3.i2), o₂) t' *
            (middleData d N').decoder (t', w3.zslot) ((w2.t, w2.iB), oB)
      else 0 := by
  rw [mid2_1, Matrix.mul_assoc]
  by_cases hr : w3.raw = blank d N'
  · have hq : (o₂, w3) = UBThreeBatchCircuitAux.mid2_1Embed d m' N'
        (((w3.t, w3.i2), o₂), UBThreeBatchCircuitAux.Mid2_1Rest.mk w3.zslot w3.i1 w3.o1) :=
      Prod.ext rfl (TBW3Tail.ext rfl rfl rfl rfl hr rfl)
    conv_lhs => rw [hq]
    rw [UBThreeBatchCircuitAux.injMat_mul_apply (UBThreeBatchCircuitAux.mid2_1Embed_injective d m' N'),
      Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [place_apply, Equiv.refl_apply, UBThreeBatchCircuitAux.mid2_1MidEquiv,
      UBThreeBatchCircuitAux.b2ToBTFirst, Equiv.coe_fn_mk,
      UBThreeBatchCircuitAux.Mid2_1Rest.mk, UBThreeBatchCircuitAux.Mid2_1Rest.zslot,
      UBThreeBatchCircuitAux.Mid2_1Rest.i1, UBThreeBatchCircuitAux.Mid2_1Rest.o1,
      hr, and_true]
    rw [Fintype.sum_prod_type]
    by_cases h1 : w3.i1 = w2.i1 ∧ w3.o1 = w2.o1
    · rw [if_pos h1]
      refine Finset.sum_congr rfl fun t' _ => ?_
      rw [Fintype.sum_eq_single w3.zslot]
      · rw [Fintype.sum_eq_single (w2.i1, w2.o1)]
        · simp [h1]
        · intro q hq'
          simp [hq']
      · intro z hz
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [if_neg, zero_mul]
        intro hc
        exact hz (congrArg UBThreeBatchCircuitAux.Mid2_1Rest.zslot hc).symm
    · rw [if_neg h1]
      refine Finset.sum_eq_zero fun t' _ => Finset.sum_eq_zero fun z _ => ?_
      rw [Fintype.sum_eq_single (w2.i1, w2.o1)]
      · simp only [if_true]
        rw [if_neg, zero_mul]
        intro hc
        exact h1 ⟨congrArg UBThreeBatchCircuitAux.Mid2_1Rest.i1 hc,
          congrArg UBThreeBatchCircuitAux.Mid2_1Rest.o1 hc⟩
      · intro q hq'
        simp [hq']
  · rw [UBThreeBatchCircuitAux.injMat_mul_apply_of_not_mem]
    · simp [hr]
    · intro a ha
      exact hr (congrArg (fun p : TBB3 d m' N' => p.2.raw) ha)

/-- Entry formula for `dec0`.

Proof sketch.  Case-split on `ξ.gamma = blank d N'`: outside the range of `dec0Embed` the entry
vanishes (`injMat_mul_apply_of_not_mem`); inside the range, `injMat_mul_apply` leaves the product
of the `U_B` and `dec0Core` placements, whose intermediate sum collapses `zA` to `ξ.zA` and
`Dec0Rest1` to `(w3.raw.2, w3.zslot, w3.i1, w3.o1)` while enforcing
`ξ.beta = w3.zslot ∧ ξ.i1 = w3.i1 ∧ ξ.o1 = w3.o1`. -/
theorem dec0_apply (t'' : Fin d) (ξ : TBJunk d m' N') (o₂ : Fin (m' + 1) → Fin d)
    (w3 : TBW3Tail d m' N') :
    dec0 d m' N' (t'', ξ) (o₂, w3) =
      if ξ.beta = w3.zslot ∧ ξ.gamma = blank d N' ∧ ξ.i1 = w3.i1 ∧ ξ.o1 = w3.o1 then
        ∑ t' : Fin d, ∑ xB' : Fin (N' + 1) → Fin d,
          (middleData d N').decoder (t'', ξ.alpha) ((t', xB'), w3.raw.2) *
            dec0Core d m' N' ((t', ξ.zA), xB') (((w3.t, w3.i2), o₂), w3.raw.1)
      else 0 := by
  rw [dec0, Matrix.mul_assoc]
  by_cases hg : ξ.gamma = blank d N'
  · have hq : (t'', ξ) = UBThreeBatchCircuitAux.dec0Embed d m' N'
        ((t'', ξ.alpha), UBThreeBatchCircuitAux.Dec0Rest2.mk ξ.zA ξ.beta ξ.i1 ξ.o1) :=
      Prod.ext rfl (TBJunk.ext rfl rfl rfl hg rfl rfl)
    conv_lhs => rw [hq]
    rw [UBThreeBatchCircuitAux.injMat_mul_apply (UBThreeBatchCircuitAux.dec0Embed_injective d m' N'),
      Matrix.mul_apply, Fintype.sum_prod_type]
    have hstep : ∑ a : (Fin d × ZC d m') × (Fin (N' + 1) → Fin d),
        ∑ r1 : UBThreeBatchCircuitAux.Dec0Rest1 d m' N',
          place (UBThreeBatchCircuitAux.dec0MidEquiv d m' N') (Equiv.refl _)
            (middleData d N').decoder
            ((t'', ξ.alpha), UBThreeBatchCircuitAux.Dec0Rest2.mk ξ.zA ξ.beta ξ.i1 ξ.o1) (a, r1) *
          place (UBThreeBatchCircuitAux.b3ToDec0In d m' N') (Equiv.refl _)
            (dec0Core d m' N') (a, r1) (o₂, w3) =
        ∑ a : (Fin d × ZC d m') × (Fin (N' + 1) → Fin d),
          (if ξ.zA = a.1.2 ∧ ξ.beta = w3.zslot ∧ ξ.i1 = w3.i1 ∧ ξ.o1 = w3.o1 then
            (middleData d N').decoder (t'', ξ.alpha) ((a.1.1, a.2), w3.raw.2) *
              dec0Core d m' N' a (((w3.t, w3.i2), o₂), w3.raw.1)
          else 0) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_eq_single
        (UBThreeBatchCircuitAux.Dec0Rest1.mk w3.raw.2 w3.zslot w3.i1 w3.o1)]
      · simp only [place_apply, Equiv.refl_apply, UBThreeBatchCircuitAux.dec0MidEquiv,
          UBThreeBatchCircuitAux.b3ToDec0In, Equiv.coe_fn_mk,
          UBThreeBatchCircuitAux.Dec0Rest1.mk, UBThreeBatchCircuitAux.Dec0Rest1.oB,
          UBThreeBatchCircuitAux.Dec0Rest1.zslot, UBThreeBatchCircuitAux.Dec0Rest1.i1,
          UBThreeBatchCircuitAux.Dec0Rest1.o1,
          UBThreeBatchCircuitAux.Dec0Rest2.mk, UBThreeBatchCircuitAux.Dec0Rest2.zA,
          UBThreeBatchCircuitAux.Dec0Rest2.zslot, UBThreeBatchCircuitAux.Dec0Rest2.i1,
          UBThreeBatchCircuitAux.Dec0Rest2.o1, if_true]
        rw [ite_mul, zero_mul]
        refine if_congr ?_ rfl rfl
        exact ⟨fun h => ⟨congrArg UBThreeBatchCircuitAux.Dec0Rest2.zA h,
            congrArg UBThreeBatchCircuitAux.Dec0Rest2.zslot h,
            congrArg UBThreeBatchCircuitAux.Dec0Rest2.i1 h,
            congrArg UBThreeBatchCircuitAux.Dec0Rest2.o1 h⟩,
          fun ⟨h1, h2, h3, h4⟩ => UBThreeBatchCircuitAux.Dec0Rest2.ext h1 h2 h3 h4⟩
      · intro r1 hr1
        simp only [place_apply, Equiv.refl_apply, UBThreeBatchCircuitAux.b3ToDec0In,
          Equiv.coe_fn_mk]
        rw [if_neg hr1, mul_zero]
    rw [hstep, Fintype.sum_prod_type, Fintype.sum_prod_type]
    by_cases h : ξ.beta = w3.zslot ∧ ξ.i1 = w3.i1 ∧ ξ.o1 = w3.o1
    · rw [if_pos ⟨h.1, hg, h.2.1, h.2.2⟩]
      refine Finset.sum_congr rfl fun t' _ => ?_
      rw [Fintype.sum_eq_single ξ.zA]
      · refine Finset.sum_congr rfl fun xB' _ => ?_
        rw [if_pos ⟨rfl, h⟩]
      · intro zA hzA
        exact Finset.sum_eq_zero fun xB' _ => by rw [if_neg (fun hc => hzA hc.1.symm)]
    · rw [if_neg (fun hc => h ⟨hc.1, hc.2.2.1, hc.2.2.2⟩)]
      exact Finset.sum_eq_zero fun t' _ => Finset.sum_eq_zero fun zA _ =>
        Finset.sum_eq_zero fun xB' _ => by rw [if_neg (fun hc => h hc.2)]
  · rw [UBThreeBatchCircuitAux.injMat_mul_apply_of_not_mem]
    · simp [hg]
    · intro a ha
      exact hg (congrArg (fun p : Fin d × TBJunk d m' N' => p.2.gamma) ha)

/-- Entry formula for `dec1`.

Proof sketch.  Case-split on `ξ.beta = z0 d N'`: outside the range of `dec1Embed` the entry
vanishes; inside, `injMat_mul_apply` and `place_apply` match `Dec1Rest` entries. -/
theorem dec1_apply (t' : Fin d) (ξ : TBJunk d m' N') (o₂ : Fin (m' + 1) → Fin d)
    (w3 : TBW3Tail d m' N') :
    dec1 d m' N' (t', ξ) (o₂, w3) =
      if ξ.alpha = w3.zslot ∧ ξ.beta = z0 d N' ∧ ξ.gamma = w3.raw ∧
          ξ.i1 = w3.i1 ∧ ξ.o1 = w3.o1 then
        (bellData d m').decoder (t', ξ.zA) ((w3.t, w3.i2), o₂)
      else 0 := by
  rw [dec1]
  by_cases hb : ξ.beta = z0 d N'
  · have hq : (t', ξ) = UBThreeBatchCircuitAux.dec1Embed d m' N'
        ((t', ξ.zA), UBThreeBatchCircuitAux.Dec1Rest.mk ξ.i1 ξ.o1 ξ.gamma ξ.alpha) :=
      Prod.ext rfl (TBJunk.ext rfl rfl hb rfl rfl rfl)
    conv_lhs => rw [hq]
    rw [UBThreeBatchCircuitAux.injMat_mul_apply (UBThreeBatchCircuitAux.dec1Embed_injective d m' N'),
      place_apply]
    simp only [Equiv.refl_apply, UBThreeBatchCircuitAux.b3ToDec1In, Equiv.coe_fn_mk,
      UBThreeBatchCircuitAux.Dec1Rest.mk, UBThreeBatchCircuitAux.Dec1Rest.i1,
      UBThreeBatchCircuitAux.Dec1Rest.o1, UBThreeBatchCircuitAux.Dec1Rest.raw,
      UBThreeBatchCircuitAux.Dec1Rest.zslot, hb, true_and]
    refine if_congr ?_ rfl rfl
    exact ⟨fun h => ⟨congrArg UBThreeBatchCircuitAux.Dec1Rest.zslot h,
        congrArg UBThreeBatchCircuitAux.Dec1Rest.raw h,
        congrArg UBThreeBatchCircuitAux.Dec1Rest.i1 h,
        congrArg UBThreeBatchCircuitAux.Dec1Rest.o1 h⟩,
      fun ⟨h1, h2, h3, h4⟩ => UBThreeBatchCircuitAux.Dec1Rest.ext h3 h4 h2 h1⟩
  · rw [UBThreeBatchCircuitAux.injMat_mul_apply_of_not_mem]
    · simp [hb]
    · intro a ha
      exact hb (congrArg (fun p : Fin d × TBJunk d m' N' => p.2.beta) ha)

/-! #### Batch-stage interactions (S4, S5; for `UBRouteOne` and `UBRouteZeroLift`) -/

/-- First `A` batch after `enc`: `(A^{⊗m} ⊗ 1) T̂_A = T_A` (`crossT`).

Proof sketch.  Expand the matrix product; `1` collapses `(t', x₁)` and `TC.piKraus A i₁` agrees
definitionally with `prodOp (fun s => A (i₁ s))`, matching `(bellData d m').progT_apply_env`. -/
theorem batchA1_mul_encBranch_apply {I : Type} (A : I → CMatrix (Fin d)) (i₁ : Fin (m' + 1) → I)
    (o₁ : Fin (m' + 1) → Fin d) (t' : Fin d) (x₁ : Fin (m' + 1) → Fin d) (t : Fin d) :
    ((TC.piKraus A i₁ ⊗ₖ (1 : CMatrix (Fin d × (Fin (m' + 1) → Fin d)))) *
        encBranch d m') (o₁, (t', x₁)) t =
      crossT m' A (((t', x₁), o₁), i₁) t := by
  rw [Matrix.mul_apply, sum_kron_one_mul']
  change ∑ o₁', prodOp (fun s => A (i₁ s)) o₁ o₁' * (bellData d m').progHat ((t', x₁), o₁') t =
    (bellData d m').progT A (((t', x₁), o₁), i₁) t
  rw [(bellData d m').progT_apply_env A ((t', x₁), o₁) i₁ t, Matrix.mul_apply,
    sum_one_kron_mul']

/-- **S4 (`p(X₁) T_B = V_B^{⊗N} p(X₁) T̂_B`)**: the `B` batch acts only on `O^B` and commutes past
`p(X₁)`, turning `rt` in `mid1_0` into `progCalls rt B`.

Proof sketch.  Expand the matrix product using `mid1_0_apply_eq`, swap the sums over `oB'` and
`xB`, and recognize `∑ oB', prodOp (fun s => B (j s)) oB oB' * (middleData d N').rt xB oB'` as
`progCalls (middleData d N').rt B xB oB j`. -/
theorem batchB_mul_mid1_0_apply {J : Type} (B : J → CMatrix (Fin d)) (j : Fin (N' + 1) → J)
    (oB : Fin (N' + 1) → Fin d) (w2 : TBW2Tail d m' N')
    (o₁ : Fin (m' + 1) → Fin d) (t : Fin d) (x₁ : Fin (m' + 1) → Fin d) :
    ((TC.piKraus B j ⊗ₖ (1 : CMatrix (TBW2Tail d m' N'))) *
        mid1_0 d m' N') (oB, w2) (o₁, (t, x₁)) =
      ∑ xB : Fin (N' + 1) → Fin d,
        pXacc d m' N' (((w2.t, w2.i1), w2.o1), w2.iB) (((t, x₁), o₁), xB) *
          progCalls (middleData d N').rt B xB oB j := by
  rw [Matrix.mul_apply, sum_kron_one_mul']
  simp only [mid1_0_apply_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun xB _ => ?_
  rw [progCalls, Finset.mul_sum]
  refine Finset.sum_congr rfl fun oB' _ => ?_
  change prodOp (fun s => B (j s)) oB oB' * _ = _
  ring

/-- `B` batch after `mid1_1`: the `B` calls commute past `√G_B` and turn `T̂_B` into `T_B`
(`PortData.progT_apply_env`).

Proof sketch.  Expand the matrix product with `mid1_1_apply`; when `w2.i1 = x₁ ∧ w2.o1 = o₁`,
`prodOp (fun s => B (j s))` on `O^B` commutes with `(middleData d N').sqrtGram ⊗ₖ 1` and acts on
`progHat` to give `progT B` (`progT_apply_env`, cf. `crossJ_apply_env`). -/
theorem batchB_mul_mid1_1_apply {J : Type} [Fintype J] [DecidableEq J]
    (B : J → CMatrix (Fin d)) (j : Fin (N' + 1) → J)
    (oB : Fin (N' + 1) → Fin d) (w2 : TBW2Tail d m' N')
    (o₁ : Fin (m' + 1) → Fin d) (t : Fin d) (x₁ : Fin (m' + 1) → Fin d) :
    ((TC.piKraus B j ⊗ₖ (1 : CMatrix (TBW2Tail d m' N'))) *
        mid1_1 d m' N') (oB, w2) (o₁, (t, x₁)) =
      if w2.i1 = x₁ ∧ w2.o1 = o₁ then
        ((((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
          (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
          (middleData d N').progT B) (((w2.t, w2.iB), oB), j) t
      else 0 := by
  rw [Matrix.mul_apply, sum_kron_one_mul']
  simp only [mid1_1_apply]
  by_cases h : w2.i1 = x₁ ∧ w2.o1 = o₁
  · rw [if_pos h]
    simp only [if_pos h]
    have hcomm : ((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) *
        ((1 : CMatrix (Fin d × (Fin (N' + 1) → Fin d))) ⊗ₖ prodOp fun s => B (j s)) =
        ((1 : CMatrix (Fin d × (Fin (N' + 1) → Fin d))) ⊗ₖ prodOp fun s => B (j s)) *
        ((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_apply, sum_kron_one_mul']
    calc ∑ oB', TC.piKraus B j oB oB' *
            (((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) *
              (middleData d N').progHat) ((w2.t, w2.iB), oB') t
        = (((1 : CMatrix (Fin d × (Fin (N' + 1) → Fin d))) ⊗ₖ prodOp fun s => B (j s)) *
            (((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) *
              (middleData d N').progHat)) ((w2.t, w2.iB), oB) t := by
          rw [Matrix.mul_apply, sum_one_kron_mul']
          rfl
      _ = ((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d)) *
            (((1 : CMatrix (Fin d × (Fin (N' + 1) → Fin d))) ⊗ₖ prodOp fun s => B (j s)) *
              (middleData d N').progHat)) ((w2.t, w2.iB), oB) t := by
          rw [← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc]
      _ = ∑ a, ((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d)))
            ((w2.t, w2.iB), oB) a * (middleData d N').progT B (a, j) t := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun a _ => by rw [(middleData d N').progT_apply_env B a j t]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun oB' _ => by rw [if_neg h, mul_zero]

/-- **S5 (`J = V_A^{⊗m} Ĵ`)**, route `0`: the second `A` batch acts on `O²` and turns `crossJhat`
in `mid2_0` into `crossJ` (`crossJ_apply_env`).

Proof sketch.  Expand the matrix product with `mid2_0_apply`; the side condition is independent of
`o₂'`, and `∑ o₂', prodOp (fun s => A (i₂ s)) o₂ o₂' * crossJhat d m' ((w3.t, w3.i2), o₂') w2.t`
equals `crossJ m' A (((w3.t, w3.i2), o₂), i₂) w2.t` by `crossJ_apply_env`. -/
theorem batchA2_mul_mid2_0_apply {I : Type} [Fintype I] [DecidableEq I]
    (A : I → CMatrix (Fin d)) (i₂ : Fin (m' + 1) → I)
    (o₂ : Fin (m' + 1) → Fin d) (w3 : TBW3Tail d m' N')
    (oB : Fin (N' + 1) → Fin d) (w2 : TBW2Tail d m' N') :
    ((TC.piKraus A i₂ ⊗ₖ (1 : CMatrix (TBW3Tail d m' N'))) *
        mid2_0 d m' N') (o₂, w3) (oB, w2) =
      if w3.i1 = w2.i1 ∧ w3.o1 = w2.o1 ∧ w3.raw = (w2.iB, oB) ∧ w3.zslot = z0 d N' then
        crossJ m' A (((w3.t, w3.i2), o₂), i₂) w2.t
      else 0 := by
  rw [Matrix.mul_apply, sum_kron_one_mul']
  simp only [mid2_0_apply]
  by_cases h : w3.i1 = w2.i1 ∧ w3.o1 = w2.o1 ∧ w3.raw = (w2.iB, oB) ∧ w3.zslot = z0 d N'
  · rw [if_pos h]
    simp only [if_pos h]
    rw [crossJ_apply_env, Matrix.mul_apply, sum_one_kron_mul']
    rfl
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun o₂' _ => by rw [if_neg h, mul_zero]

/-- **S5**, route `1`: the second `A` batch turns `crossJhat` in `mid2_1` into `crossJ`
(`crossJ_apply_env`).

Proof sketch.  Expand the matrix product with `mid2_1_apply`, swap the sums over `o₂'` and `t'`,
and apply `crossJ_apply_env`. -/
theorem batchA2_mul_mid2_1_apply {I : Type} [Fintype I] [DecidableEq I]
    (A : I → CMatrix (Fin d)) (i₂ : Fin (m' + 1) → I)
    (o₂ : Fin (m' + 1) → Fin d) (w3 : TBW3Tail d m' N')
    (oB : Fin (N' + 1) → Fin d) (w2 : TBW2Tail d m' N') :
    ((TC.piKraus A i₂ ⊗ₖ (1 : CMatrix (TBW3Tail d m' N'))) *
        mid2_1 d m' N') (o₂, w3) (oB, w2) =
      if w3.i1 = w2.i1 ∧ w3.o1 = w2.o1 ∧ w3.raw = blank d N' then
        ∑ t' : Fin d,
          crossJ m' A (((w3.t, w3.i2), o₂), i₂) t' *
            (middleData d N').decoder (t', w3.zslot) ((w2.t, w2.iB), oB)
      else 0 := by
  rw [Matrix.mul_apply, sum_kron_one_mul']
  simp only [mid2_1_apply]
  by_cases h : w3.i1 = w2.i1 ∧ w3.o1 = w2.o1 ∧ w3.raw = blank d N'
  · rw [if_pos h]
    simp only [if_pos h, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [crossJ_apply_env, Matrix.mul_apply, sum_one_kron_mul', Finset.sum_mul]
    refine Finset.sum_congr rfl fun o₂' _ => ?_
    change prodOp (fun s => A (i₂ s)) o₂ o₂' * _ = _
    ring
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun o₂' _ => by rw [if_neg h, mul_zero]

end Stages

/-! ### The three-batch circuit, its Kraus family and control decomposition (UB module 24) -/

section Circuit

variable (d m' N' : ℕ) [NeZero d]

/-- **The three-batch circuit** (Theorem 5, Figure `batches`, UB plan §2.9 and module 24):
a `TC.ThreeBatchData d (m' + 1) (N' + 1)` independent of `A` and `B` (S7). -/
def circuit : TC.ThreeBatchData d (m' + 1) (N' + 1) where
  W₁ := W1 d m'
  W₂ := TBWork2 d m' N'
  W₃ := TBWork3 d m' N'
  enc := TC.isoChannel (encIso d m') (encIso_isometry d m')
  mid₁ := TC.isoChannel (mid1Iso d m' N') (mid1Iso_isometry d m' N')
  mid₂ := TC.isoChannel (mid2Iso d m' N') (mid2Iso_isometry d m' N')
  dec := TC.dilChannel (decIso d m' N') (decIso_isometry d m' N')

/-- Full Kraus operators of `circuit d m' N'`, indexed by `(i₁, j, i₂, ξ)`: the first `A`-batch
environments `i₁`, the `B`-batch environments `j`, the second `A`-batch environments `i₂`, and the
discarded junk `ξ : TBJunk d m' N'`. -/
def Kfull {I J : Type} (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (q : (Fin (m' + 1) → I) × (Fin (N' + 1) → J) × (Fin (m' + 1) → I) × TBJunk d m' N') :
    CMatrix (Fin 2 × Fin d) :=
  TC.krausOf (decIso d m' N') q.2.2.2 *
    (TC.piKraus A q.2.2.1 ⊗ₖ (1 : CMatrix (TBWork3 d m' N'))) *
    mid2Iso d m' N' *
    (TC.piKraus B q.2.1 ⊗ₖ (1 : CMatrix (TBWork2 d m' N'))) *
    mid1Iso d m' N' *
    (TC.piKraus A q.1 ⊗ₖ (1 : CMatrix (W1 d m'))) *
    encIso d m'

/-- Branch `c = 0` (`A` then `B`, with the split correction `p(X₁)`, `p(D) U_A f(X₂)`) of
`Kfull`. -/
def K0 {I J : Type} (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (q : (Fin (m' + 1) → I) × (Fin (N' + 1) → J) × (Fin (m' + 1) → I) × TBJunk d m' N') :
    CMatrix (Fin d) :=
  TC.krausOf (dec0 d m' N') q.2.2.2 *
    (TC.piKraus A q.2.2.1 ⊗ₖ (1 : CMatrix (TBW3Tail d m' N'))) *
    mid2_0 d m' N' *
    (TC.piKraus B q.2.1 ⊗ₖ (1 : CMatrix (TBW2Tail d m' N'))) *
    mid1_0 d m' N' *
    (TC.piKraus A q.1 ⊗ₖ (1 : CMatrix (Fin d × (Fin (m' + 1) → Fin d)))) *
    encBranch d m'

/-- Branch `c = 1` (`B` then `A`, exact decoders `U_B √G_B` and `U_A J`) of `Kfull`. -/
def K1 {I J : Type} (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (q : (Fin (m' + 1) → I) × (Fin (N' + 1) → J) × (Fin (m' + 1) → I) × TBJunk d m' N') :
    CMatrix (Fin d) :=
  TC.krausOf (dec1 d m' N') q.2.2.2 *
    (TC.piKraus A q.2.2.1 ⊗ₖ (1 : CMatrix (TBW3Tail d m' N'))) *
    mid2_1 d m' N' *
    (TC.piKraus B q.2.1 ⊗ₖ (1 : CMatrix (TBW2Tail d m' N'))) *
    mid1_1 d m' N' *
    (TC.piKraus A q.1 ⊗ₖ (1 : CMatrix (Fin d × (Fin (m' + 1) → Fin d)))) *
    encBranch d m'

/-- **Kraus map of the three-batch circuit** (UB plan §2.9, module 24 `circuit_map`).

Proof sketch.  Unfold `TC.threeBatchChannel` and `circuit` and compose the seven Kraus maps from
the inside out with `TC.comp_isoChannel_map`, `TC.isoChannel_comp_map`, `TC.comp_map_ofKraus`,
`TC.batch_map` and `TC.dilChannel_map`.  Then reindex
`(((Fin (m' + 1) → I) × (Fin (N' + 1) → J)) × (Fin (m' + 1) → I)) × TBJunk d m' N'` to
`(Fin (m' + 1) → I) × (Fin (N' + 1) → J) × (Fin (m' + 1) → I) × TBJunk d m' N'` via
`TC.ofKraus_equiv` and reassociate matrix products with `Matrix.mul_assoc`. -/
theorem circuit_map {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (TC.threeBatchChannel (circuit d m' N') A B hA hB).map =
      MatrixMap.ofKraus (Kfull d m' N' A B) := by
  have h1 := TC.comp_isoChannel_map (TC.batch_map (m' + 1) (W1 d m') A hA)
    (encIso d m') (encIso_isometry d m')
  have h2 := TC.isoChannel_comp_map h1 (mid1Iso d m' N') (mid1Iso_isometry d m' N')
  have h3 := TC.comp_map_ofKraus h2 (TC.batch_map (N' + 1) (TBWork2 d m' N') B hB)
  have h4 := TC.isoChannel_comp_map h3 (mid2Iso d m' N') (mid2Iso_isometry d m' N')
  have h5 := TC.comp_map_ofKraus h4 (TC.batch_map (m' + 1) (TBWork3 d m' N') A hA)
  have h6 := TC.comp_map_ofKraus h5 (TC.dilChannel_map (decIso d m' N') (decIso_isometry d m' N'))
  have hmap : (TC.threeBatchChannel (circuit d m' N') A B hA hB).map =
      MatrixMap.ofKraus fun p :
          (((Fin (m' + 1) → I) × (Fin (N' + 1) → J)) × (Fin (m' + 1) → I)) × TBJunk d m' N' =>
        TC.krausOf (decIso d m' N') p.2 *
          ((TC.piKraus A p.1.2 ⊗ₖ (1 : CMatrix (TBWork3 d m' N'))) *
            (mid2Iso d m' N' *
              ((TC.piKraus B p.1.1.2 ⊗ₖ (1 : CMatrix (TBWork2 d m' N'))) *
                (mid1Iso d m' N' *
                  ((TC.piKraus A p.1.1.1 ⊗ₖ (1 : CMatrix (W1 d m'))) * encIso d m'))))) := h6
  let e : (((Fin (m' + 1) → I) × (Fin (N' + 1) → J)) × (Fin (m' + 1) → I)) × TBJunk d m' N' ≃
      (Fin (m' + 1) → I) × (Fin (N' + 1) → J) × (Fin (m' + 1) → I) × TBJunk d m' N' :=
    { toFun := fun p => (p.1.1.1, p.1.1.2, p.1.2, p.2)
      invFun := fun q => (((q.1, q.2.1), q.2.2.1), q.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [hmap, ← TC.ofKraus_equiv e (Kfull d m' N' A B)]
  congr 1
  funext p
  simp only [Kfull, e, Equiv.coe_fn_mk, Matrix.mul_assoc]

/-- **Block diagonality in the control** (UB plan §2.9, module 24 `Kfull_ctrl`): every Kraus
operator of `circuit d m' N'` is `ctrl (K0 …) (K1 …)`. -/
theorem Kfull_ctrl {I J : Type} (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (q : (Fin (m' + 1) → I) × (Fin (N' + 1) → J) × (Fin (m' + 1) → I) × TBJunk d m' N') :
    Kfull d m' N' A B q = ctrl (K0 d m' N' A B q) (K1 d m' N' A B q) := by
  unfold Kfull K0 K1 decIso mid2Iso mid1Iso encIso
  rw [krausOf_ctrlVia, kronecker_one_eq_ctrlVia, kronecker_one_eq_ctrlVia,
    kronecker_one_eq_ctrlVia, ctrlVia_mul, ctrlVia_mul, ctrlVia_mul, ctrlVia_mul,
    ctrlVia_mul, ctrlVia_mul, ctrlVia_refl]

end Circuit

end

end Indefinite.UB
