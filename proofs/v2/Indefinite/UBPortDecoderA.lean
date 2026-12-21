import Indefinite.UBPortProgram

/-!
# The polar port decoder (`UBPortDecoderA`)

Upper-bound track, wave 2.  First part of the module `UBPortDecoder`; consumers import
`Indefinite.UBPortDecoder`, which imports this file and adds the environment-permuted decoder
`U_C^ℰ`, the junk map `Λ_C`, the Stinespring isometry `V_C` of one call, eq. `upper-port` and
eq. `port-projection` (UB A2.4, A2.5, A3).  This file has the decoded labels `Z_C`, the square
root `√G_C`, the polar decoder `U_C` (UB A2.1–A2.3) and the late-input loss (UB L6).

**Plan.**  Tier C outline, Part 5.5, row `UBPortDecoder` ("polar decoder
`U_C = inl∘R(G⁺)^{1/2} + inr∘Π_ker`; isometry; port projection (FLAG-20, FLAG-23)"; imports
`UBPortProgram`).  Source plan upper-bound outline, §5.2, module 8 (`ZC`, `decoder`,
`decoder_isometry`, `decoder_mul_sqrtGram`, `late_loss`), with D6 of §1.1 and A2, L6, L7.5 of
§2.1.  The master plan's optional route through `HMBell.polarPart` (R31) is not available here
(no `HM*` import); the self-contained `TC.polarDecoder` of `TCFunCalc` is used instead.

**Paper.**  Section 4.1 (`sections/ports.tex`, "What is lost when the input arrives late?"):
"The polar decomposition `R_C = U_C √G_C` separates out the factor that changes norms.  Here
`G_C = R_C† R_C` and we extend `U_C` to an isometry", and the late-input loss
`I − E_C √G_C = ½ E_C (√G_C − I)²` (from `E_C G_C = I`), bounded through
`(√G_C − I)² ⪯ (G_C − I)²`.  Appendix G.1 (`sections/decoder.tex`, "Selecting one port
coherently"): "Take the polar decomposition `R_C = U_C √G_C` on accessible registers first.  On
the kernel, let `U_C` store the accessible input in a fresh register with a distinct flag and a
fixed port index."

## Conventions

* `ZC d k' = PortJunk d k' ⊕ (ℐ × 𝒪)` with `ℐ = 𝒪 = Fin (k' + 1) → Fin d`: the success labels
  `z = (s, x', o')` of `R_C` (UB D6) and the kernel branch, which stores the retained halves and
  the ports of the input (its target stays in the target register).  The saved port index is
  `zcSlot`: `s (inl (s, …)) = s` and `s (inr _) = 0` (FLAG-23: the "fixed port index" of the
  kernel branch matters only in the analysis permutation of `UBPortDecoder`).
* `U_C = P.decoder` is `TC.polarDecoder R_C = fromRows (R_C (R_C† R_C)^{+1/2}) Π_ker(R_C† R_C)`
  with the rows `(target × PortJunk) ⊕ ((target × ℐ) × 𝒪)` renamed to `target × Z_C` by
  `zcEquiv`.  Since `R_C† R_C = G_C ⊗ 1_𝒪` (`retrieval_gram`), this is the plan's
  `inl ∘ R_C (G_C⁺)^{1/2} + inr ∘ Π_ker(G_C)` with the identity on `𝒪` (`decoder_eq`).
* `√G_C = P.sqrtGram := cfc Real.sqrt G_C`.  The plan's `inl ∘ R_C` is `successEmb d k' * R_C`,
  with the isometric embedding `successEmb : (t', z) ↦ (t', inl z)`.
* The decoder input is `(Fin d × ℐ) × 𝒪`, the output of `T̂_C` (as in `UBPortProgram`).

## Contents

* `ZC`, `zcSlot`, `zcEquiv`; the register helpers `UBPortDecoderAux.reindex_rows_mul`,
  `UBPortDecoderAux.reindex_rows_conjTranspose_mul`;
* `successEmb` (`inl`) with `successEmb_isometry`, `successEmb_mul_apply_inl`,
  `successEmb_mul_apply_inr`;
* `PortData.sqrtGram` (`√G_C`) with `sqrtGram_posSemidef`, `sqrtGram_isHermitian`,
  `sqrtGram_mul_self`, `cfc_sqrt_retrieval_gram` (`√(R_C† R_C) = √G_C ⊗ 1_𝒪`);
* `PortData.decoder` (`U_C`) with `decoder_apply_inl`, `decoder_apply_inr`, `decoder_eq`;
* **A2** `decoder_isometry`, `decoder_mul_sqrtGram` (`U_C (√G_C ⊗ 1) = inl ∘ R_C`),
  `successEmb_adj_decoder`, `retrieval_adj_decoder` (`(inl ∘ R_C)† U_C = √G_C ⊗ 1`);
* **L6** `late_loss`, with `expect_sqrtGram_posSemidef`, `expect_sqrtGram_le_one` and
  `late_loss_le` (`I − E_C √G_C ⪯ ½ E_C (G_C − I)²`, Section 4.1 and UB L7.5).
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix

namespace Indefinite.UB

noncomputable section

variable {d k' : ℕ}

/-! ### Register bookkeeping -/

namespace UBPortDecoderAux

/-- Renaming the rows by an equivalence does not change `A† B`. -/
theorem reindex_rows_conjTranspose_mul {l m n o : Type*} [Fintype l] [Fintype m] (e : m ≃ l)
    (A : Matrix m n ℂ) (B : Matrix m o ℂ) :
    (Matrix.reindex e (Equiv.refl n) A)ᴴ * Matrix.reindex e (Equiv.refl o) B = Aᴴ * B := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

/-- Renaming the rows commutes with multiplication on the right. -/
theorem reindex_rows_mul {l m n o : Type*} [Fintype n] (e : m ≃ l) (A : Matrix m n ℂ)
    (M : Matrix n o ℂ) :
    Matrix.reindex e (Equiv.refl n) A * M = Matrix.reindex e (Equiv.refl o) (A * M) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
    Equiv.refl_apply]

end UBPortDecoderAux

/-! ### The decoded labels `Z_C` (UB D6) -/

/-- **UB D6, the decoded labels** `Z_C`: the success labels `inl (s, x', o')` of `R_C`
(`PortJunk`: selected port `s`, unused retained halves `x'`, unused ports `o'`) and the kernel
branch `inr (x, o)`, where the decoder stores the retained halves and the ports of an input in
the kernel of `G_C` ("a fresh register with a distinct flag", Appendix G.1). -/
abbrev ZC (d k' : ℕ) : Type :=
  PortJunk d k' ⊕ ((Fin (k' + 1) → Fin d) × (Fin (k' + 1) → Fin d))

/-- **The saved port index** `s(z)` (FLAG-8, FLAG-23): `s (inl (s, x', o')) = s`, and the "fixed
port index" `s (inr _) = 0` of the kernel branch.  Only the analysis permutation of the
environments uses it (`envPerm` in `UBPortDecoder`). -/
def zcSlot : ZC d k' → Fin (k' + 1)
  | Sum.inl z => z.1
  | Sum.inr _ => 0

@[simp] theorem zcSlot_inl (z : PortJunk d k') : zcSlot (Sum.inl z : ZC d k') = z.1 :=
  rfl

@[simp] theorem zcSlot_inr (w : (Fin (k' + 1) → Fin d) × (Fin (k' + 1) → Fin d)) :
    zcSlot (Sum.inr w : ZC d k') = 0 :=
  rfl

/-- The rows of `TC.polarDecoder R_C`, `(target × PortJunk) ⊕ ((target × ℐ) × 𝒪)`, as
`target × Z_C`: `inl (t', z) ↦ (t', inl z)` and `inr ((t, x), o) ↦ (t, inr (x, o))` (the kernel
branch keeps its target in the target register). -/
def zcEquiv (d k' : ℕ) :
    (Fin d × PortJunk d k') ⊕ ((Fin d × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → Fin d)) ≃
      Fin d × ZC d k' where
  toFun := Sum.elim (fun p => (p.1, Sum.inl p.2)) fun q => (q.1.1, Sum.inr (q.1.2, q.2))
  invFun p := Sum.elim (fun z => Sum.inl (p.1, z)) (fun w => Sum.inr ((p.1, w.1), w.2)) p.2
  left_inv := by rintro (⟨_, _⟩ | ⟨⟨_, _⟩, _⟩) <;> rfl
  right_inv := by rintro ⟨_, _ | ⟨_, _⟩⟩ <;> rfl

@[simp] theorem zcEquiv_symm_apply_inl (t' : Fin d) (z : PortJunk d k') :
    (zcEquiv d k').symm (t', Sum.inl z) = Sum.inl (t', z) :=
  rfl

@[simp] theorem zcEquiv_symm_apply_inr (t : Fin d) (x o : Fin (k' + 1) → Fin d) :
    (zcEquiv d k').symm (t, Sum.inr (x, o)) = Sum.inr ((t, x), o) :=
  rfl

/-! ### The success embedding `inl` -/

/-- **The success embedding** `inl : target × PortJunk → target × Z_C`, `(t', z) ↦ (t', inl z)`.
The plan's `inl ∘ R_C` is `successEmb d k' * R_C`. -/
def successEmb (d k' : ℕ) : Matrix (Fin d × ZC d k') (Fin d × PortJunk d k') ℂ :=
  Matrix.reindex (zcEquiv d k') (Equiv.refl (Fin d × PortJunk d k'))
    (Matrix.fromRows (1 : Matrix (Fin d × PortJunk d k') (Fin d × PortJunk d k') ℂ) 0)

/-- `inl` is an isometry. -/
theorem successEmb_isometry : (successEmb d k')ᴴ * successEmb d k' = 1 := by
  rw [successEmb, UBPortDecoderAux.reindex_rows_conjTranspose_mul,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, conjTranspose_one,
    conjTranspose_zero, Matrix.mul_one, Matrix.zero_mul, add_zero]

/-- The rows of `inl ∘ M` on the success branch are the rows of `M`. -/
theorem successEmb_mul_apply_inl {n : Type*} (M : Matrix (Fin d × PortJunk d k') n ℂ)
    (t' : Fin d) (z : PortJunk d k') (j : n) :
    (successEmb d k' * M) (t', Sum.inl z) j = M (t', z) j := by
  rw [successEmb, UBPortDecoderAux.reindex_rows_mul, fromRows_mul, Matrix.one_mul]
  rfl

/-- The rows of `inl ∘ M` on the kernel branch vanish. -/
theorem successEmb_mul_apply_inr {n : Type*} (M : Matrix (Fin d × PortJunk d k') n ℂ)
    (t : Fin d) (w : (Fin (k' + 1) → Fin d) × (Fin (k' + 1) → Fin d)) (j : n) :
    (successEmb d k' * M) (t, Sum.inr w) j = 0 := by
  rw [successEmb, UBPortDecoderAux.reindex_rows_mul, fromRows_mul, Matrix.zero_mul]
  rfl

namespace PortData

variable (P : PortData d k')

/-! ### The square root `√G_C` -/

/-- **The square root `√G_C`** of the Gram operator (on the target and the retained halves),
`cfc Real.sqrt G_C`. -/
def sqrtGram : Matrix (Fin d × (Fin (k' + 1) → Fin d)) (Fin d × (Fin (k' + 1) → Fin d)) ℂ :=
  cfc Real.sqrt P.gram

theorem sqrtGram_eq : P.sqrtGram = cfc Real.sqrt P.gram :=
  rfl

theorem sqrtGram_posSemidef : P.sqrtGram.PosSemidef :=
  TC.cfc_sqrt_posSemidef P.gram

theorem sqrtGram_isHermitian : P.sqrtGram.IsHermitian :=
  P.sqrtGram_posSemidef.isHermitian

/-- `√G_C √G_C = G_C`. -/
theorem sqrtGram_mul_self : P.sqrtGram * P.sqrtGram = P.gram :=
  TC.cfc_sqrt_mul_self P.gram_posSemidef

/-- `√(R_C† R_C) = √G_C ⊗ 1_𝒪` (`retrieval_gram`, `TC.cfc_kronecker_one`). -/
theorem cfc_sqrt_retrieval_gram :
    cfc Real.sqrt (P.retrievalᴴ * P.retrieval) =
      P.sqrtGram ⊗ₖ (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ) := by
  rw [P.sqrtGram_eq, P.retrieval_gram, TC.cfc_kronecker_one]

/-! ### The polar decoder `U_C` (UB D6, A2) -/

/-- **UB D6, A2, the polar decoder** `U_C = inl ∘ R_C (G_C⁺)^{1/2} + inr ∘ Π_ker(G_C)`, from the
decoder input `(target × ℐ) × 𝒪` to `target × Z_C`: `TC.polarDecoder R_C` with its rows renamed
by `zcEquiv` (`decoder_eq` is the plan's formula).  It is an isometry on the whole input space
(`decoder_isometry`); on the kernel of `G_C` it stores the input in the `inr` branch. -/
def decoder :
    Matrix (Fin d × ZC d k') ((Fin d × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → Fin d)) ℂ :=
  Matrix.reindex (zcEquiv d k') (Equiv.refl _) (TC.polarDecoder P.retrieval)

/-- The success rows of `U_C` are the polar part `R_C (R_C† R_C)^{+1/2}`. -/
theorem decoder_apply_inl (t' : Fin d) (z : PortJunk d k')
    (q : (Fin d × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → Fin d)) :
    P.decoder (t', Sum.inl z) q = TC.polarPart P.retrieval (t', z) q :=
  rfl

/-- The kernel rows of `U_C` are the kernel projection of `R_C† R_C`. -/
theorem decoder_apply_inr (t : Fin d) (x o : Fin (k' + 1) → Fin d)
    (q : (Fin d × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → Fin d)) :
    P.decoder (t, Sum.inr (x, o)) q = TC.kerProj (P.retrievalᴴ * P.retrieval) ((t, x), o) q :=
  rfl

/-- **The plan's formula** (UB A2): `U_C = inl ∘ R_C ((G_C⁺)^{1/2} ⊗ 1_𝒪) + inr ∘ (Π_ker(G_C) ⊗ 1_𝒪)`
with `(G_C⁺)^{1/2} = cfc TC.invSqrtFn G_C`. -/
theorem decoder_eq :
    P.decoder = Matrix.reindex (zcEquiv d k') (Equiv.refl _)
      (Matrix.fromRows
        (P.retrieval * (cfc TC.invSqrtFn P.gram ⊗ₖ
          (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)))
        (TC.kerProj P.gram ⊗ₖ (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ))) := by
  simp only [decoder, TC.polarDecoder, TC.polarPart, P.retrieval_gram, TC.cfc_kronecker_one,
    TC.kerProj, TC.specProj]

/-- **UB A2.1**: `U_C† U_C = 1` (`TC.polarDecoder_isometry`: `Π_supp + Π_ker = 1`). -/
theorem decoder_isometry : P.decoderᴴ * P.decoder = 1 := by
  rw [decoder, UBPortDecoderAux.reindex_rows_conjTranspose_mul, TC.polarDecoder_isometry]

/-- **UB A2.2** (plan: `decoder P * (√G ⊗ 1) = inl ∘ retrieval P`): `U_C (√G_C ⊗ 1_𝒪) = inl ∘ R_C`,
since `R_C Π_ker = 0` (`TC.polarDecoder_mul_sqrt`). -/
theorem decoder_mul_sqrtGram :
    P.decoder * (P.sqrtGram ⊗ₖ (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) =
      successEmb d k' * P.retrieval := by
  rw [decoder, successEmb, UBPortDecoderAux.reindex_rows_mul, UBPortDecoderAux.reindex_rows_mul,
    ← P.cfc_sqrt_retrieval_gram, TC.polarDecoder_mul_sqrt, fromRows_mul, Matrix.one_mul,
    Matrix.zero_mul]

/-- Projecting `U_C` onto the success branch gives the polar part: `inl† U_C = R_C (R_C† R_C)^{+1/2}`. -/
theorem successEmb_adj_decoder : (successEmb d k')ᴴ * P.decoder = TC.polarPart P.retrieval := by
  rw [successEmb, decoder, UBPortDecoderAux.reindex_rows_conjTranspose_mul, TC.polarDecoder,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, conjTranspose_one,
    conjTranspose_zero, Matrix.one_mul, Matrix.zero_mul, add_zero]

/-- **UB A2.3**: `(inl ∘ R_C)† U_C = √G_C ⊗ 1_𝒪` (`(G⁺)^{1/2} G = √G`; Appendix G.1:
`T_C† R_C† U_C = T_C† √G_C`). -/
theorem retrieval_adj_decoder :
    (successEmb d k' * P.retrieval)ᴴ * P.decoder =
      P.sqrtGram ⊗ₖ (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ) := by
  rw [conjTranspose_mul, Matrix.mul_assoc, P.successEmb_adj_decoder,
    TC.conjTranspose_mul_polarPart, P.cfc_sqrt_retrieval_gram]

/-! ### The late-input loss (UB L6) -/

/-- **UB L6, the late-input loss** (Section 4.1): `I − E_C √G_C = ½ E_C (√G_C − I)²`, since
`E_C (√G − 1)² = E_C G − 2 E_C √G + E_C 1 = 2 (1 − E_C √G)` (`expect_gram`, `expect_one`). -/
theorem late_loss :
    1 - P.expect P.sqrtGram = (1 / 2 : ℂ) • P.expect ((P.sqrtGram - 1) ^ 2) := by
  have h : P.expect ((P.sqrtGram - 1) ^ 2) = (2 : ℂ) • (1 - P.expect P.sqrtGram) := by
    simp only [sq, Matrix.sub_mul, Matrix.mul_sub, P.sqrtGram_mul_self, Matrix.mul_one,
      Matrix.one_mul, P.expect_sub, P.expect_gram, P.expect_one]
    rw [smul_sub, two_smul, two_smul]
    abel
  rw [h, smul_smul]
  norm_num

/-- `E_C √G_C ⪰ 0` (UB G2; for `UBBellProgram`, `γ ≥ 0`). -/
theorem expect_sqrtGram_posSemidef : (P.expect P.sqrtGram).PosSemidef :=
  P.expect_posSemidef P.sqrtGram_posSemidef

/-- `E_C √G_C ⪯ I`: by L6 the difference is `½ E_C (√G_C − I)² ⪰ 0` (for `UBBellProgram`,
`γ ≤ 1`). -/
theorem expect_sqrtGram_le_one : P.expect P.sqrtGram ≤ 1 := by
  have hH : (P.sqrtGram - 1).IsHermitian := P.sqrtGram_isHermitian.sub isHermitian_one
  have hsq : (P.sqrtGram - 1) ^ 2 = (P.sqrtGram - 1)ᴴ * (P.sqrtGram - 1) := by
    rw [sq, hH.eq]
  have h12 : (0 : ℂ) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    exact Complex.zero_le_real.2 (by norm_num)
  rw [Matrix.le_iff, P.late_loss, hsq]
  exact (P.expect_posSemidef (posSemidef_conjTranspose_mul_self _)).smul h12

/-- **UB L7.5 with L6** (Section 4.1, "which bounds the loss since `(√G_C − I)² ⪯ (G_C − I)²`"):
`I − E_C √G_C ⪯ ½ E_C (G_C − I)²`.  Pointwise `(√x − 1)² ≤ (x − 1)²` for `x ≥ 0`, lifted with
`TC.cfc_le_cfc_of_le` on the spectrum of `G_C ⪰ 0`, then `expect_mono`. -/
theorem late_loss_le :
    1 - P.expect P.sqrtGram ≤ (1 / 2 : ℂ) • P.expect ((P.gram - 1) ^ 2) := by
  have hone : (1 : Matrix (Fin d × (Fin (k' + 1) → Fin d))
      (Fin d × (Fin (k' + 1) → Fin d)) ℂ) = cfc (fun _ : ℝ => (1 : ℝ)) P.gram := by
    rw [TC.cfc_const_eq P.gram_isHermitian 1, Complex.ofReal_one, one_smul]
  have hsq_sqrt : (P.sqrtGram - 1) ^ 2 =
      cfc (fun x : ℝ => (Real.sqrt x - 1) * (Real.sqrt x - 1)) P.gram := by
    rw [P.sqrtGram_eq, hone, TC.cfc_sub_cfc, sq, TC.cfc_mul_cfc]
  have hsq_gram : (P.gram - 1) ^ 2 = cfc (fun x : ℝ => (x - 1) * (x - 1)) P.gram := by
    have hsub : P.gram - 1 = cfc (fun x : ℝ => x - 1) P.gram := by
      rw [← TC.cfc_sub_cfc (fun x : ℝ => x) (fun _ : ℝ => (1 : ℝ)) P.gram,
        TC.cfc_id_eq P.gram_isHermitian, ← hone]
    rw [hsub, sq, TC.cfc_mul_cfc]
  have hle : (P.sqrtGram - 1) ^ 2 ≤ (P.gram - 1) ^ 2 := by
    rw [hsq_sqrt, hsq_gram]
    refine TC.cfc_le_cfc_of_le fun x hx => ?_
    have hx0 : 0 ≤ x := TC.spectrum_nonneg_of_posSemidef P.gram_posSemidef x hx
    have hy : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
    have hdiff : (x - 1) * (x - 1) - (Real.sqrt x - 1) * (Real.sqrt x - 1) =
        (Real.sqrt x - 1) ^ 2 * (Real.sqrt x * (Real.sqrt x + 2)) := by
      calc (x - 1) * (x - 1) - (Real.sqrt x - 1) * (Real.sqrt x - 1)
          = (Real.sqrt x * Real.sqrt x - 1) * (Real.sqrt x * Real.sqrt x - 1) -
              (Real.sqrt x - 1) * (Real.sqrt x - 1) := by rw [hy]
        _ = (Real.sqrt x - 1) ^ 2 * (Real.sqrt x * (Real.sqrt x + 2)) := by ring
    have hnn : 0 ≤ (Real.sqrt x - 1) ^ 2 * (Real.sqrt x * (Real.sqrt x + 2)) := by
      positivity
    linarith
  have h12 : (0 : ℂ) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    exact Complex.zero_le_real.2 (by norm_num)
  rw [P.late_loss, Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.1 (P.expect_mono hle)).smul h12

end PortData

end

end Indefinite.UB
