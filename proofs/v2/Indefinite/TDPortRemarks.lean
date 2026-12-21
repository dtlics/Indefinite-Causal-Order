import Indefinite.TCFunCalc
import Indefinite.TDPortRemarksA

/-!
# Section 4.2 remark: the known-`V` factorisation (`TDPortRemarks`)

Statement module for the coverage-audit gap **TD-28** (coverage review, section "## Gaps",
"### Module `TDPortRemarks`"; inventory row `ports.tex:110`, heuristic, priority 3). The other gap
listed under the same audit module, TD-27 (`ports.tex:31`, "Independent Bell pairs give `O(a_B)`
error"), needs Tier C (the planned `UBRegisters`, `UBProjection`, `UBMoments`) and is not in the
scope of this file.

## The paper passage

`sections/ports.tex:93-120`, Section 4.2 "Splitting the correction across the calls to `B`". On
the route `|0⟩` the ports of `B` are prepared, and `B` is called, before the input of `B` exists;
the decoder has to restore `√G_B` on the output of `A` (l.95). As a thought experiment the paper
first assumes the call to `A` known ("first imagine we know `V=V_A`", l.99-100). It replaces
`√G_B` by `p(D)` with `p(x) = √(1+x)`, where `D` is `G_B − I` clipped to `[−1/8, 1/8]` and
centred under `E_B`, so that "`E_B D=0`, `‖D‖≤1/4`" (l.102-106). Then it states (l.110-120):

  "The desired decoder `U_B p(D)V` has Gram operator `I+K` with `K=V^†DV`. Dividing on the right
  by `p(K)` makes it an isometry. We can supply exactly the missing factor in the preparation.
  Writing `f=1/p`, we get `U_B p(D)V T_B = (U_B p(D)V f(K)) (p(K)T_B)`."
  (The first factor is labelled "decode", the second "prepare and call `B`".)
  "Since `E_B K=0`, the preparation is isometric. Both steps require the unknown `V`."

The objects (`ports.tex:51-55`, l.71): `U_B` is the polar decoder of the ports of `B` ("we extend
`U_C` to an isometry"); `T_B` appends "the `k` ports and retained halves, including the
environments", so it is an isometry; `V = V_A` is "the isometry of one call" to `A`;
"`E_C Y=T_C^† Y T_C`".

## Main declarations

* Abstract layer. Finite types: `τ` the target; `𝒮` the target with the registers of `B`, on
  which `V` acts; `𝒪` the space after the call to `A`, on which `D` and `U_B` act; `𝒳` the output
  of the decoder. Definitions `knownVK` (`K = V†DV`), `knownVDecoder` (`U_B p(D)V`),
  `knownVDecode` (`U_B p(D)V f(K)`), `knownVPrepare` (`p(K)T_B`). Claims `knownV_gram`,
  `knownV_fK_mul_pK`, `knownV_inv_pK`, `knownV_div_pK_isometry`, `knownV_decode_isometry`,
  `knownV_factor`, `knownV_prepare_isometry`, bundled in the structure `KnownVConclusions` by
  **`knownV_factorisation`**. Auxiliary: `knownVK_isHermitian`, `norm_knownVK_le`.
* Register layer, the paper's layout: target `τ`, registers `ρ` of `B` (ports, retained halves and
  environments of the calls to `B`), environment `ε` of the call to `A`. Definitions
  `knownVAppend` (`T_B = 1 ⊗ |β⟩`), `knownVExpect` (`E_B`), `knownVSwap`, `knownVLiftV`
  (`V = V_A ⊗ 1`), `knownVLiftD` (`D = D₀ ⊗ 1_ε`). Claims `knownV_expect_K`
  (`E_B K = V_A†((E_B D₀) ⊗ 1)V_A`, the step the paper writes for `X₁` at l.139),
  `knownV_expect_K_eq_zero` and **`knownV_factorisation_registers`**: the whole paragraph from the
  paper's hypotheses `E_B D₀ = 0`, `‖D₀‖ ≤ 1/4` alone, with `E_B K = 0` derived. Auxiliary:
  `knownVAppend_isometry`, `knownVLiftV_isometry`, `knownVLiftD_isHermitian`,
  `norm_knownVLiftD_le`.
* Proof auxiliaries: the generic functional-calculus facts `p(A)² = I + A`, `f(A)p(A) = I`
  are in `TDPortRemarksA` (namespace `TDPortRemarksAux`); the entry formulas
  `knownVAppend_apply`, `mul_knownVAppend_apply`, `knownVAppend_conjTranspose_mul_apply`,
  `knownVAppend_mul_apply`, `knownVLiftV_apply`, `knownVLiftD_apply` and the register identities
  `knownVLiftV_mul_knownVAppend` (`V T_B = (T_B ⊗ 1_ε) V_A`) and `knownVExpect_knownVLiftD`
  (`E_B (D₀ ⊗ 1_ε) = (E_B D₀) ⊗ 1_ε`) are in this file.

## Reading of the paper

* The paragraph is a thought experiment (`V` is not known in the real circuit), but its claims
  are exact operator identities. They are stated as such, for all operators satisfying the
  hypotheses.
* `p = TC.pf` and `f = TC.ff = 1/p` (module `TCFunCalc`), applied to Hermitian matrices by
  Mathlib's continuous functional calculus `cfc`. `‖·‖` is the L2 operator norm (scope
  `Matrix.Norms.L2Operator`) and `Aᴴ` the adjoint.
* The Gram operator of `R` is `Rᴴ R`; "isometry" means `Rᴴ R = 1`; "dividing on the right by
  `p(K)`" is multiplying by `p(K)⁻¹` (Mathlib's matrix inverse), which equals `f(K)`
  (`knownV_inv_pK`).
* Standing assumptions, all from the paper: `U_B`, `V` and `T_B` are isometries; `D` is Hermitian
  (a real function of the Hermitian `G_B` minus its mean, `decoder.tex:76-82`) with
  `‖D‖ ≤ 1/4`; for the preparation, `E_B K = 0`, which the paper asserts and the register layer
  derives from `E_B D = 0`. The proofs only need `‖D‖ < 1`.
* "Both steps require the unknown `V`" (l.119-120) is a remark on implementability; it is not
  formalized.
* The claims are stated for every isometry `U_B`, `V`, `T_B` (every unit vector `β` in the
  register layer) and every Hermitian `D` with the stated bounds, so they cover the paper's
  concrete objects. The Tier C port program of `UBPortProgramA` (`PortData.progT`, which appends
  the unit vector `progCalls rt C` to the target, and `PortData.expect`, the paper's `E_C`) is the
  special case `knownVAppend`, `knownVExpect` up to the order of the registers. It is not
  imported: the statements do not need it.
* The hypotheses are satisfiable, also non-trivially: for a nonempty target `τ`, `ρ = Fin 2`,
  `β = |0⟩` and `D₀ = (1/4) (1_τ ⊗ (|0⟩⟨1| + |1⟩⟨0|))` give a Hermitian `D₀ ≠ 0` with
  `‖D₀‖ = 1/4` and `E_B D₀ = 0`.

## Deviations from the audit sketch

* The sketch's conclusion lacked the factorisation itself. It is `knownV_factor` (for every `U_B`
  and every `T_B`), together with `f(K)p(K) = I` (`knownV_fK_mul_pK`, the sketch's third
  conjunct) and `p(K)⁻¹ = f(K)` (`knownV_inv_pK`).
* The sketch left out "Since `E_B K=0`, the preparation is isometric" (l.119). It is
  `knownV_prepare_isometry` (hypothesis `T_B† K T_B = 0`), and the register layer derives
  `E_B K = 0` from `E_B D = 0` as the paper does for `X₁` at l.139.
* `p` and `f` are the project's `TC.pf` and `TC.ff` instead of local lambdas
  (`TC.ff x = 1 / TC.pf x`, which is the sketch's `(p x)⁻¹`).
* Named definitions and a `Prop` structure replace the sketch's `let` bindings, and the types are
  named `τ, 𝒮, 𝒪, 𝒳` instead of `X, Y, Z`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Indefinite.TD

noncomputable section

/-! ### The abstract layer -/

section Abstract

variable {𝒮 𝒪 : Type*} [Fintype 𝒮] [DecidableEq 𝒮] [Fintype 𝒪] [DecidableEq 𝒪]

/-- **`K = V†DV`** (`ports.tex:110-111`: "The desired decoder `U_B p(D)V` has Gram operator
`I+K` with `K=V^†DV`."). `V : 𝒮 → 𝒪` is the isometry of the call to `A` (acting trivially on the
registers of `B`) and `D` acts on the space `𝒪` after the call. -/
def knownVK (V : Matrix 𝒪 𝒮 ℂ) (D : Matrix 𝒪 𝒪 ℂ) : Matrix 𝒮 𝒮 ℂ :=
  Vᴴ * D * V

/-- **The desired decoder `U_B p(D) V`** (`ports.tex:110`), with `p(x) = √(1+x)` (`TC.pf`;
`ports.tex:102-104`: "we replace `√G_B` by an invertible approximation `p(D)`, where
`p(x)=√(1+x)`") applied to `D` by the functional calculus. It maps `𝒮` (target and registers of
`B`, before the call to `A`) to the output `𝒳` of the decoder `U_B`. -/
def knownVDecoder {𝒳 : Type*} (UB : Matrix 𝒳 𝒪 ℂ) (D : Matrix 𝒪 𝒪 ℂ) (V : Matrix 𝒪 𝒮 ℂ) :
    Matrix 𝒳 𝒮 ℂ :=
  UB * cfc TC.pf D * V

/-- **The decoding factor `U_B p(D) V f(K)`** (`ports.tex:115-116`, the factor labelled "decode"),
with `f = 1/p` (`TC.ff`; `ports.tex:113`: "Writing `f=1/p`"). -/
def knownVDecode {𝒳 : Type*} (UB : Matrix 𝒳 𝒪 ℂ) (D : Matrix 𝒪 𝒪 ℂ) (V : Matrix 𝒪 𝒮 ℂ) :
    Matrix 𝒳 𝒮 ℂ :=
  knownVDecoder UB D V * cfc TC.ff (knownVK V D)

/-- **The preparation factor `p(K) T_B`** (`ports.tex:117`, the factor labelled "prepare and
call `B`"). `T_B : τ → 𝒮` appends the ports, retained halves and environments of the calls to
`B` to the target `τ` (`ports.tex:53-54`). -/
def knownVPrepare {τ : Type*} (V : Matrix 𝒪 𝒮 ℂ) (D : Matrix 𝒪 𝒪 ℂ) (TB : Matrix 𝒮 τ ℂ) :
    Matrix 𝒮 τ ℂ :=
  cfc TC.pf (knownVK V D) * TB

omit [Fintype 𝒮] [DecidableEq 𝒮] [DecidableEq 𝒪] in
/-- `K = V†DV` is Hermitian when `D` is (auxiliary: the functional calculus of `K` in
`ports.tex:111-117`, "Dividing on the right by `p(K)`", needs a Hermitian `K`). -/
theorem knownVK_isHermitian (V : Matrix 𝒪 𝒮 ℂ) {D : Matrix 𝒪 𝒪 ℂ} (hD : D.IsHermitian) :
    (knownVK V D).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_mul V hD

/-- `‖K‖ ≤ ‖D‖` for an isometry `V` (auxiliary). With "`‖D‖≤1/4`" (`ports.tex:105`) it confines
the spectrum of `K = V^†DV` to `[−1/4, 1/4]`, where `p > 0`, so that "dividing on the right by
`p(K)`" (`ports.tex:111`) makes sense. -/
theorem norm_knownVK_le {V : Matrix 𝒪 𝒮 ℂ} (hV : Vᴴ * V = 1) (D : Matrix 𝒪 𝒪 ℂ) :
    ‖knownVK V D‖ ≤ ‖D‖ := by
  have hVn : ‖V‖ ≤ 1 := TC.norm_le_one_of_isometry hV
  have hV0 : 0 ≤ ‖V‖ := norm_nonneg V
  have hD0 : 0 ≤ ‖D‖ := norm_nonneg D
  calc ‖knownVK V D‖ = ‖Vᴴ * D * V‖ := rfl
    _ ≤ ‖Vᴴ * D‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖Vᴴ‖ * ‖D‖ * ‖V‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) hV0
    _ = ‖V‖ * ‖D‖ * ‖V‖ := by rw [Matrix.l2_opNorm_conjTranspose]
    _ ≤ 1 * ‖D‖ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hVn hD0) hVn hV0 (by rw [one_mul]; exact hD0)
    _ = ‖D‖ := by ring

/-- **TD-28, the Gram operator** (`ports.tex:110-111`): "The desired decoder `U_B p(D)V` has Gram
operator `I+K` with `K=V^†DV`."

Hypotheses, the paper's standing assumptions: `U_B` is an isometry ("we extend `U_C` to an
isometry", `ports.tex:52-53`); `V` is an isometry ("`V_C` is the isometry of one call",
`ports.tex:54`, and "`V=V_A`", l.100); `D` is Hermitian with `‖D‖ ≤ 1/4` (`ports.tex:104-106`:
"Clip `G_B−I` to `[−1/8,1/8]` and subtract the mean under `E_B` to obtain `D`. Then `E_B D=0`,
`‖D‖≤1/4`"). The proof uses `p(D)² = I + D`. -/
theorem knownV_gram {𝒳 : Type*} [Fintype 𝒳] {UB : Matrix 𝒳 𝒪 ℂ} (hUB : UBᴴ * UB = 1)
    {V : Matrix 𝒪 𝒮 ℂ} (hV : Vᴴ * V = 1) {D : Matrix 𝒪 𝒪 ℂ} (hD : D.IsHermitian)
    (hDn : ‖D‖ ≤ 1 / 4) :
    (knownVDecoder UB D V)ᴴ * knownVDecoder UB D V = 1 + knownVK V D := by
  have hpp : cfc TC.pf D * cfc TC.pf D = 1 + D :=
    TDPortRemarksAux.cfc_pf_mul_self hD
      (TDPortRemarksAux.neg_one_lt_of_norm_lt hD (by linarith))
  calc (knownVDecoder UB D V)ᴴ * knownVDecoder UB D V
      = Vᴴ * (cfc TC.pf D * ((UBᴴ * UB) * (cfc TC.pf D * V))) := by
        simp only [knownVDecoder, Matrix.conjTranspose_mul, TC.cfc_conjTranspose,
          Matrix.mul_assoc]
    _ = Vᴴ * ((cfc TC.pf D * cfc TC.pf D) * V) := by
        rw [hUB, Matrix.one_mul, Matrix.mul_assoc]
    _ = Vᴴ * ((1 + D) * V) := by rw [hpp]
    _ = 1 + knownVK V D := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, hV, knownVK, Matrix.mul_assoc]

/-- **TD-28, `f(K) p(K) = I`** (`ports.tex:111-113`: "Dividing on the right by `p(K)` makes it an
isometry. We can supply exactly the missing factor in the preparation. Writing `f=1/p`, ..."):
the factor `f(K)` of the decoder cancels the factor `p(K)` of the preparation. It needs
`spec K ⊆ (−1, ∞)`, which `‖K‖ ≤ ‖D‖ ≤ 1/4` gives. -/
theorem knownV_fK_mul_pK {V : Matrix 𝒪 𝒮 ℂ} (hV : Vᴴ * V = 1) {D : Matrix 𝒪 𝒪 ℂ}
    (hD : D.IsHermitian) (hDn : ‖D‖ ≤ 1 / 4) :
    cfc TC.ff (knownVK V D) * cfc TC.pf (knownVK V D) = 1 :=
  TDPortRemarksAux.cfc_ff_mul_cfc_pf (knownVK_isHermitian V hD)
    (TDPortRemarksAux.neg_one_lt_of_norm_lt (knownVK_isHermitian V hD)
      (by linarith [norm_knownVK_le hV D]))

/-- **TD-28, dividing by `p(K)` is multiplying by `f(K)`** (`ports.tex:111-113`: "Dividing on the
right by `p(K)` makes it an isometry. ... Writing `f=1/p`"): `p(K)⁻¹ = f(K)`, with Mathlib's matrix
inverse. Hypotheses as in `knownV_fK_mul_pK`. -/
theorem knownV_inv_pK {V : Matrix 𝒪 𝒮 ℂ} (hV : Vᴴ * V = 1) {D : Matrix 𝒪 𝒪 ℂ}
    (hD : D.IsHermitian) (hDn : ‖D‖ ≤ 1 / 4) :
    (cfc TC.pf (knownVK V D))⁻¹ = cfc TC.ff (knownVK V D) :=
  Matrix.inv_eq_left_inv (knownV_fK_mul_pK hV hD hDn)

/-- **TD-28, the decoding factor is an isometry** (`ports.tex:111-112`): "Dividing on the right by
`p(K)` makes it an isometry." Stated for `U_B p(D)V f(K)`, the factor "decode" of the displayed
factorisation (l.115-116); by `knownV_inv_pK` it equals `U_B p(D)V p(K)⁻¹`. The proof is
`f(K)(I+K)f(K) = I` after `knownV_gram`. Hypotheses as in `knownV_gram`. -/
theorem knownV_decode_isometry {𝒳 : Type*} [Fintype 𝒳] {UB : Matrix 𝒳 𝒪 ℂ}
    (hUB : UBᴴ * UB = 1) {V : Matrix 𝒪 𝒮 ℂ} (hV : Vᴴ * V = 1) {D : Matrix 𝒪 𝒪 ℂ}
    (hD : D.IsHermitian) (hDn : ‖D‖ ≤ 1 / 4) :
    (knownVDecode UB D V)ᴴ * knownVDecode UB D V = 1 := by
  have hKh := knownVK_isHermitian V hD
  have hspec : ∀ x ∈ spectrum ℝ (knownVK V D), -1 < x :=
    TDPortRemarksAux.neg_one_lt_of_norm_lt hKh (by linarith [norm_knownVK_le hV D])
  calc (knownVDecode UB D V)ᴴ * knownVDecode UB D V
      = cfc TC.ff (knownVK V D) * ((knownVDecoder UB D V)ᴴ * knownVDecoder UB D V) *
          cfc TC.ff (knownVK V D) := by
        simp only [knownVDecode, Matrix.conjTranspose_mul, TC.cfc_conjTranspose,
          Matrix.mul_assoc]
    _ = cfc TC.ff (knownVK V D) * (cfc TC.pf (knownVK V D) * cfc TC.pf (knownVK V D)) *
          cfc TC.ff (knownVK V D) := by
        rw [knownV_gram hUB hV hD hDn, TDPortRemarksAux.cfc_pf_mul_self hKh hspec]
    _ = (cfc TC.ff (knownVK V D) * cfc TC.pf (knownVK V D)) *
          (cfc TC.pf (knownVK V D) * cfc TC.ff (knownVK V D)) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [TDPortRemarksAux.cfc_ff_mul_cfc_pf hKh hspec,
          TDPortRemarksAux.cfc_pf_mul_cfc_ff hKh hspec, Matrix.one_mul]

/-- **TD-28, dividing on the right by `p(K)`** (`ports.tex:111-112`), read literally: "Dividing on
the right by `p(K)` makes it an isometry", that is `U_B p(D)V p(K)⁻¹` is an isometry (Mathlib's
matrix inverse). It follows from `knownV_inv_pK` and `knownV_decode_isometry`. -/
theorem knownV_div_pK_isometry {𝒳 : Type*} [Fintype 𝒳] {UB : Matrix 𝒳 𝒪 ℂ}
    (hUB : UBᴴ * UB = 1) {V : Matrix 𝒪 𝒮 ℂ} (hV : Vᴴ * V = 1) {D : Matrix 𝒪 𝒪 ℂ}
    (hD : D.IsHermitian) (hDn : ‖D‖ ≤ 1 / 4) :
    (knownVDecoder UB D V * (cfc TC.pf (knownVK V D))⁻¹)ᴴ *
      (knownVDecoder UB D V * (cfc TC.pf (knownVK V D))⁻¹) = 1 := by
  rw [knownV_inv_pK hV hD hDn]
  exact knownV_decode_isometry hUB hV hD hDn

/-- **TD-28, the factorisation** (`ports.tex:112-118`): "We can supply exactly the missing factor
in the preparation. Writing `f=1/p`, we get `U_B p(D)V T_B = (U_B p(D)V f(K)) (p(K)T_B)`", the
first factor labelled "decode" and the second "prepare and call `B`". The identity holds for every
`U_B` and every `T_B`; it only uses `f(K)p(K) = I` (`knownV_fK_mul_pK`), hence the hypotheses on
`V` and `D`. -/
theorem knownV_factor {𝒳 τ : Type*} (UB : Matrix 𝒳 𝒪 ℂ) {V : Matrix 𝒪 𝒮 ℂ} (hV : Vᴴ * V = 1)
    {D : Matrix 𝒪 𝒪 ℂ} (hD : D.IsHermitian) (hDn : ‖D‖ ≤ 1 / 4) (TB : Matrix 𝒮 τ ℂ) :
    knownVDecoder UB D V * TB = knownVDecode UB D V * knownVPrepare V D TB := by
  rw [knownVDecode, knownVPrepare, Matrix.mul_assoc,
    ← Matrix.mul_assoc (cfc TC.ff (knownVK V D)), knownV_fK_mul_pK hV hD hDn, Matrix.one_mul]

/-- **TD-28, the preparation is isometric** (`ports.tex:119`): "Since `E_B K=0`, the preparation
is isometric." With "`E_C Y=T_C^† Y T_C`" (`ports.tex:71`) the hypothesis `hK` is `E_B K = 0`.
`T_B` is an isometry because it appends a unit vector (`ports.tex:53-54`). In the paper's register
layout `E_B K = 0` follows from `E_B D = 0` (`knownV_expect_K_eq_zero`). The proof is
`T_B†(I+K)T_B = I + E_B K`. -/
theorem knownV_prepare_isometry {τ : Type*} [DecidableEq τ] {V : Matrix 𝒪 𝒮 ℂ}
    (hV : Vᴴ * V = 1) {D : Matrix 𝒪 𝒪 ℂ} (hD : D.IsHermitian) (hDn : ‖D‖ ≤ 1 / 4)
    {TB : Matrix 𝒮 τ ℂ} (hTB : TBᴴ * TB = 1) (hK : TBᴴ * knownVK V D * TB = 0) :
    (knownVPrepare V D TB)ᴴ * knownVPrepare V D TB = 1 := by
  have hKh := knownVK_isHermitian V hD
  have hspec : ∀ x ∈ spectrum ℝ (knownVK V D), -1 < x :=
    TDPortRemarksAux.neg_one_lt_of_norm_lt hKh (by linarith [norm_knownVK_le hV D])
  calc (knownVPrepare V D TB)ᴴ * knownVPrepare V D TB
      = TBᴴ * (cfc TC.pf (knownVK V D) * cfc TC.pf (knownVK V D)) * TB := by
        simp only [knownVPrepare, Matrix.conjTranspose_mul, TC.cfc_conjTranspose,
          Matrix.mul_assoc]
    _ = TBᴴ * TB + TBᴴ * knownVK V D * TB := by
        rw [TDPortRemarksAux.cfc_pf_mul_self hKh hspec, Matrix.mul_add, Matrix.mul_one,
          Matrix.add_mul]
    _ = 1 := by rw [hTB, hK, add_zero]

/-- **The claims of the known-`V` paragraph** (`ports.tex:110-119`) for given operators `U_B`,
`V`, `D`, `T_B`, with `K = V†DV`, `p = TC.pf` and `f = TC.ff`:
* `gram`: the Gram operator of the desired decoder `U_B p(D)V` is `I + K`;
* `fK_mul_pK`: `f(K) p(K) = I`, the missing factor supplied by the preparation;
* `inv_pK`: dividing on the right by `p(K)` is multiplying by `f(K)`;
* `div_pK_isometry`: `U_B p(D)V p(K)⁻¹` is an isometry;
* `decode_isometry`: the decoding factor `U_B p(D)V f(K)` is an isometry;
* `factor`: `U_B p(D)V T_B = (U_B p(D)V f(K)) (p(K)T_B)`;
* `prepare_isometry`: the preparation `p(K)T_B` is an isometry. -/
structure KnownVConclusions {𝒳 τ : Type*} [Fintype 𝒳] [DecidableEq τ] (UB : Matrix 𝒳 𝒪 ℂ)
    (V : Matrix 𝒪 𝒮 ℂ) (D : Matrix 𝒪 𝒪 ℂ) (TB : Matrix 𝒮 τ ℂ) : Prop where
  /-- `(U_B p(D)V)† (U_B p(D)V) = I + K`. -/
  gram : (knownVDecoder UB D V)ᴴ * knownVDecoder UB D V = 1 + knownVK V D
  /-- `f(K) p(K) = I`. -/
  fK_mul_pK : cfc TC.ff (knownVK V D) * cfc TC.pf (knownVK V D) = 1
  /-- `p(K)⁻¹ = f(K)`. -/
  inv_pK : (cfc TC.pf (knownVK V D))⁻¹ = cfc TC.ff (knownVK V D)
  /-- `U_B p(D)V p(K)⁻¹` is an isometry. -/
  div_pK_isometry : (knownVDecoder UB D V * (cfc TC.pf (knownVK V D))⁻¹)ᴴ *
      (knownVDecoder UB D V * (cfc TC.pf (knownVK V D))⁻¹) = 1
  /-- `U_B p(D)V f(K)` is an isometry. -/
  decode_isometry : (knownVDecode UB D V)ᴴ * knownVDecode UB D V = 1
  /-- `U_B p(D)V T_B = (U_B p(D)V f(K)) (p(K)T_B)`. -/
  factor : knownVDecoder UB D V * TB = knownVDecode UB D V * knownVPrepare V D TB
  /-- `p(K)T_B` is an isometry. -/
  prepare_isometry : (knownVPrepare V D TB)ᴴ * knownVPrepare V D TB = 1

/-- **TD-28, the known-`V` factorisation** (`ports.tex:110-119`), all claims of the paragraph:
"The desired decoder `U_B p(D)V` has Gram operator `I+K` with `K=V^†DV`. Dividing on the right by
`p(K)` makes it an isometry. We can supply exactly the missing factor in the preparation. Writing
`f=1/p`, we get `U_B p(D)V T_B = (U_B p(D)V f(K)) (p(K)T_B)`. Since `E_B K=0`, the preparation is
isometric."

Standing assumptions of the paper's setting (`ports.tex:51-55`, l.71, l.100-106): `U_B`, `V = V_A`
and `T_B` are isometries; `D` is Hermitian with `‖D‖ ≤ 1/4` (operator norm); `E_B K = 0` with
`E_B Y = T_B† Y T_B`, as the paper states it at l.119 (`knownV_factorisation_registers` derives
it from `E_B D = 0`). -/
theorem knownV_factorisation {𝒳 τ : Type*} [Fintype 𝒳] [DecidableEq τ] {UB : Matrix 𝒳 𝒪 ℂ}
    (hUB : UBᴴ * UB = 1) {V : Matrix 𝒪 𝒮 ℂ} (hV : Vᴴ * V = 1) {D : Matrix 𝒪 𝒪 ℂ}
    (hD : D.IsHermitian) (hDn : ‖D‖ ≤ 1 / 4) {TB : Matrix 𝒮 τ ℂ} (hTB : TBᴴ * TB = 1)
    (hK : TBᴴ * knownVK V D * TB = 0) :
    KnownVConclusions UB V D TB :=
  ⟨knownV_gram hUB hV hD hDn, knownV_fK_mul_pK hV hD hDn, knownV_inv_pK hV hD hDn,
    knownV_div_pK_isometry hUB hV hD hDn, knownV_decode_isometry hUB hV hD hDn,
    knownV_factor UB hV hD hDn TB, knownV_prepare_isometry hV hD hDn hTB hK⟩

end Abstract

/-! ### The register layer -/

section Registers

/-- **`T_B = 1_τ ⊗ |β⟩`** (`ports.tex:53-54`: "Let `T_C` append the `k` ports and retained halves,
including the environments in the analysis"): appends the state `β` of the registers `ρ` of `B`
(the ports after the calls to `B`, the retained halves and the environments of the calls) to the
target `τ`. Entrywise `⟨(t', r)| T_B |t⟩ = δ_{t' t} β_r`. -/
def knownVAppend (τ : Type*) {ρ : Type*} [DecidableEq τ] (β : ρ → ℂ) : Matrix (τ × ρ) τ ℂ :=
  Matrix.of fun p t => if p.1 = t then β p.2 else 0

/-- **`E_B Y = T_B† Y T_B`** (`ports.tex:71`, and `decoder.tex:46`: "Write `E_C Y=T_C^† Y T_C`"),
the partial expectation in the state `β` of an operator `Y` on the target and the registers of
`B`. -/
def knownVExpect {τ ρ : Type*} [Fintype τ] [DecidableEq τ] [Fintype ρ] (β : ρ → ℂ)
    (Y : Matrix (τ × ρ) (τ × ρ) ℂ) : Matrix τ τ ℂ :=
  (knownVAppend τ β)ᴴ * Y * knownVAppend τ β

/-- The reordering `(τ × ρ) × ε ≃ (τ × ε) × ρ` of the target, the registers of `B` and the
environment of `A` (register bookkeeping for `knownVLiftD`). -/
def knownVSwap (τ ρ ε : Type*) : (τ × ρ) × ε ≃ (τ × ε) × ρ where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun y := ((y.1.1, y.2), y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **`V = V_A ⊗ 1_ρ`**: the Stinespring isometry `V_A : τ → τ × ε` of the call to `A`
(`ports.tex:54-55`, "If `V_C` is the isometry of one call"; l.100, "`V=V_A`") acts on the target
and leaves the registers `ρ` of `B` alone. -/
def knownVLiftV (ρ : Type*) [DecidableEq ρ] {τ ε : Type*} (VA : Matrix (τ × ε) τ ℂ) :
    Matrix ((τ × ε) × ρ) (τ × ρ) ℂ :=
  VA ⊗ₖ (1 : Matrix ρ ρ ℂ)

/-- **`D` on the space after the call to `A`**: `D₀` acts on the target and the registers of `B`
(in the paper `D` is built from `G_B`, which "acts only on the target and retained halves",
`ports.tex:61-62`) and trivially on the environment `ε` of `A`. So `D = D₀ ⊗ 1_ε`, with the
registers reordered by `knownVSwap`. -/
def knownVLiftD (ε : Type*) [DecidableEq ε] {τ ρ : Type*} (D0 : Matrix (τ × ρ) (τ × ρ) ℂ) :
    Matrix ((τ × ε) × ρ) ((τ × ε) × ρ) ℂ :=
  Matrix.reindex (knownVSwap τ ρ ε) (knownVSwap τ ρ ε) (D0 ⊗ₖ (1 : Matrix ε ε ℂ))

/-- `⟨(s, r)| T_B |t⟩ = δ_{s t} β_r` (auxiliary: the entries of `knownVAppend`). -/
theorem knownVAppend_apply {τ ρ : Type*} [DecidableEq τ] (β : ρ → ℂ) (s t : τ) (r : ρ) :
    knownVAppend τ β (s, r) t = if s = t then β r else 0 :=
  rfl

/-- `(M T_B)_{x t} = ∑_r M_{x (t, r)} β_r` (auxiliary). -/
theorem mul_knownVAppend_apply {τ ρ κ : Type*} [Fintype τ] [DecidableEq τ] [Fintype ρ]
    (β : ρ → ℂ) (M : Matrix κ (τ × ρ) ℂ) (x : κ) (t : τ) :
    (M * knownVAppend τ β) x t = ∑ r, M x (t, r) * β r := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single t]
  · simp [knownVAppend_apply]
  · intro s _ hs
    simp [knownVAppend_apply, hs]
  · intro h
    exact absurd (Finset.mem_univ t) h

/-- `(T_B† N)_{t y} = ∑_r conj(β_r) N_{(t, r) y}` (auxiliary). -/
theorem knownVAppend_conjTranspose_mul_apply {τ ρ κ : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype ρ] (β : ρ → ℂ) (N : Matrix (τ × ρ) κ ℂ) (t : τ) (y : κ) :
    ((knownVAppend τ β)ᴴ * N) t y = ∑ r, star (β r) * N (t, r) y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single t]
  · simp [Matrix.conjTranspose_apply, knownVAppend_apply]
  · intro s _ hs
    simp [Matrix.conjTranspose_apply, knownVAppend_apply, hs]
  · intro h
    exact absurd (Finset.mem_univ t) h

/-- `(T_B M)_{(s, r) x} = β_r M_{s x}` (auxiliary). -/
theorem knownVAppend_mul_apply {τ ρ κ : Type*} [Fintype τ] [DecidableEq τ] (β : ρ → ℂ)
    (M : Matrix τ κ ℂ) (s : τ) (r : ρ) (x : κ) :
    (knownVAppend τ β * M) (s, r) x = β r * M s x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single s]
  · simp [knownVAppend_apply]
  · intro u _ hu
    simp [knownVAppend_apply, Ne.symm hu]
  · intro h
    exact absurd (Finset.mem_univ s) h

/-- `⟨((t', e), r)| V_A ⊗ 1 |(t, r')⟩ = ⟨(t', e)| V_A |t⟩ δ_{r r'}` (auxiliary). -/
theorem knownVLiftV_apply {τ ρ ε : Type*} [DecidableEq ρ] (VA : Matrix (τ × ε) τ ℂ)
    (t' t : τ) (e : ε) (r r' : ρ) :
    knownVLiftV ρ VA ((t', e), r) (t, r') = VA (t', e) t * (1 : Matrix ρ ρ ℂ) r r' :=
  rfl

/-- `⟨((t₁, e₁), r₁)| D₀ ⊗ 1_ε |((t₂, e₂), r₂)⟩ = ⟨(t₁, r₁)| D₀ |(t₂, r₂)⟩ δ_{e₁ e₂}`
(auxiliary). -/
theorem knownVLiftD_apply {τ ρ ε : Type*} [DecidableEq ε] (D0 : Matrix (τ × ρ) (τ × ρ) ℂ)
    (t₁ t₂ : τ) (e₁ e₂ : ε) (r₁ r₂ : ρ) :
    knownVLiftD ε D0 ((t₁, e₁), r₁) ((t₂, e₂), r₂) =
      D0 (t₁, r₁) (t₂, r₂) * (1 : Matrix ε ε ℂ) e₁ e₂ :=
  rfl

/-- **`V T_B = (T_B ⊗ 1_ε) V_A`** (auxiliary; the first step of `knownV_expect_K`, as in
`ports.tex:139`, "`E_B X_1=U^†(E_B D)U`"): `V = V_A ⊗ 1` acts on the target only and `T_B` only
appends the registers of `B`, so the two commute. Here `knownVAppend (τ × ε) β` is `T_B` on the
target and the environment of `A`. -/
theorem knownVLiftV_mul_knownVAppend {τ ρ ε : Type*} [Fintype τ] [DecidableEq τ] [Fintype ρ]
    [DecidableEq ρ] [Fintype ε] [DecidableEq ε] (β : ρ → ℂ) (VA : Matrix (τ × ε) τ ℂ) :
    knownVLiftV ρ VA * knownVAppend τ β = knownVAppend (τ × ε) β * VA := by
  ext ⟨⟨t', e⟩, r⟩ t
  rw [mul_knownVAppend_apply, knownVAppend_mul_apply]
  simp only [knownVLiftV_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Fintype.sum_ite_eq]
  ring

/-- **`E_B (D₀ ⊗ 1_ε) = (E_B D₀) ⊗ 1_ε`** (auxiliary): the expectation over the registers of `B`
does not touch the environment of `A`. -/
theorem knownVExpect_knownVLiftD {τ ρ ε : Type*} [Fintype τ] [DecidableEq τ] [Fintype ρ]
    [Fintype ε] [DecidableEq ε] (β : ρ → ℂ) (D0 : Matrix (τ × ρ) (τ × ρ) ℂ) :
    knownVExpect β (knownVLiftD ε D0) = knownVExpect β D0 ⊗ₖ (1 : Matrix ε ε ℂ) := by
  ext ⟨t₁, e₁⟩ ⟨t₂, e₂⟩
  simp only [knownVExpect, mul_knownVAppend_apply, knownVAppend_conjTranspose_mul_apply,
    knownVLiftD_apply, Matrix.kronecker_apply]
  by_cases h : e₁ = e₂
  · subst h
    simp
  · simp [h]

/-- `T_B` is an isometry when `β` is a unit vector (auxiliary): `T_C` "append[s] the `k` ports and
retained halves, including the environments in the analysis" (`ports.tex:53-54`), a unit vector,
and "the preparation is isometric" (`ports.tex:119`) needs `T_B† T_B = I`. -/
theorem knownVAppend_isometry {τ ρ : Type*} [Fintype τ] [DecidableEq τ] [Fintype ρ]
    {β : ρ → ℂ} (hβ : ∑ r, ‖β r‖ ^ 2 = 1) :
    (knownVAppend τ β)ᴴ * knownVAppend τ β = 1 := by
  have hβ' : ∑ r, star (β r) * β r = 1 := by
    have h2 : ((∑ r, ‖β r‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hβ, Complex.ofReal_one]
    rw [← h2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← starRingEnd_apply, Complex.conj_mul', Complex.ofReal_pow]
  ext t t'
  rw [knownVAppend_conjTranspose_mul_apply, Matrix.one_apply]
  by_cases h : t = t'
  · subst h
    simpa [knownVAppend_apply] using hβ'
  · simp [knownVAppend_apply, h]

/-- `V_A ⊗ 1` is an isometry when `V_A` is (auxiliary; `ports.tex:54`, "`V_C` is the isometry of
one call"). -/
theorem knownVLiftV_isometry {τ ρ ε : Type*} [Fintype τ] [DecidableEq τ] [Fintype ρ]
    [DecidableEq ρ] [Fintype ε] {VA : Matrix (τ × ε) τ ℂ} (hVA : VAᴴ * VA = 1) :
    (knownVLiftV ρ VA)ᴴ * knownVLiftV ρ VA = 1 := by
  rw [knownVLiftV, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, hVA, Matrix.mul_one, Matrix.one_kronecker_one]

/-- `D₀ ⊗ 1_ε` is Hermitian when `D₀` is (auxiliary; `D` is Hermitian, `ports.tex:104-105`). -/
theorem knownVLiftD_isHermitian {τ ρ ε : Type*} [DecidableEq ε]
    {D0 : Matrix (τ × ρ) (τ × ρ) ℂ} (hD0 : D0.IsHermitian) :
    (knownVLiftD ε D0).IsHermitian := by
  have h : (D0 ⊗ₖ (1 : Matrix ε ε ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hD0.eq, Matrix.conjTranspose_one]
  exact h.reindex (knownVSwap τ ρ ε)

/-- `‖D₀ ⊗ 1_ε‖ ≤ ‖D₀‖` (auxiliary; it carries "`‖D‖≤1/4`", `ports.tex:105`, to the space after
the call to `A`). -/
theorem norm_knownVLiftD_le {τ ρ ε : Type*} [Fintype τ] [DecidableEq τ] [Fintype ρ]
    [DecidableEq ρ] [Fintype ε] [DecidableEq ε] (D0 : Matrix (τ × ρ) (τ × ρ) ℂ) :
    ‖knownVLiftD ε D0‖ ≤ ‖D0‖ := by
  rw [knownVLiftD, TC.norm_reindex]
  exact TC.norm_kronecker_one_le D0

/-- **`E_B K = V_A†((E_B D₀) ⊗ 1)V_A`**: the computation behind `ports.tex:119`, "Since `E_B K=0`".
The paper writes the same step for the known decoder at `ports.tex:139`:
"`E_B X_1=U^†(E_B D)U=0`". Because `V = V_A ⊗ 1` acts on the target only and `T_B` only appends
the registers of `B`, `V T_B = (T_B ⊗ 1_ε) V_A`, so `E_B` passes through the conjugation by `V`.
No normalisation of `β` is needed. -/
theorem knownV_expect_K {τ ρ ε : Type*} [Fintype τ] [DecidableEq τ] [Fintype ρ] [DecidableEq ρ]
    [Fintype ε] [DecidableEq ε] (β : ρ → ℂ) (VA : Matrix (τ × ε) τ ℂ)
    (D0 : Matrix (τ × ρ) (τ × ρ) ℂ) :
    knownVExpect β (knownVK (knownVLiftV ρ VA) (knownVLiftD ε D0)) =
      VAᴴ * (knownVExpect β D0 ⊗ₖ (1 : Matrix ε ε ℂ)) * VA := by
  calc knownVExpect β (knownVK (knownVLiftV ρ VA) (knownVLiftD ε D0))
      = (knownVLiftV ρ VA * knownVAppend τ β)ᴴ * knownVLiftD ε D0 *
          (knownVLiftV ρ VA * knownVAppend τ β) := by
        simp only [knownVExpect, knownVK, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (knownVAppend (τ × ε) β * VA)ᴴ * knownVLiftD ε D0 * (knownVAppend (τ × ε) β * VA) := by
        rw [knownVLiftV_mul_knownVAppend]
    _ = VAᴴ * knownVExpect β (knownVLiftD ε D0) * VA := by
        simp only [knownVExpect, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = VAᴴ * (knownVExpect β D0 ⊗ₖ (1 : Matrix ε ε ℂ)) * VA := by
        rw [knownVExpect_knownVLiftD]

/-- **`E_B D = 0` gives `E_B K = 0`** (`ports.tex:105`, "Then `E_B D=0`", and `ports.tex:119`,
"Since `E_B K=0`, the preparation is isometric"). -/
theorem knownV_expect_K_eq_zero {τ ρ ε : Type*} [Fintype τ] [DecidableEq τ] [Fintype ρ]
    [DecidableEq ρ] [Fintype ε] [DecidableEq ε] {β : ρ → ℂ} (VA : Matrix (τ × ε) τ ℂ)
    {D0 : Matrix (τ × ρ) (τ × ρ) ℂ} (hED0 : knownVExpect β D0 = 0) :
    knownVExpect β (knownVK (knownVLiftV ρ VA) (knownVLiftD ε D0)) = 0 := by
  rw [knownV_expect_K, hED0, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]

/-- **TD-28 in the paper's register layout** (`ports.tex:99-119`): "first imagine we know `V=V_A`.
... Then `E_B D=0`, `‖D‖≤1/4` ... The desired decoder `U_B p(D)V` has Gram operator `I+K` with
`K=V^†DV`. Dividing on the right by `p(K)` makes it an isometry. We can supply exactly the missing
factor in the preparation. Writing `f=1/p`, we get `U_B p(D)V T_B = (U_B p(D)V f(K)) (p(K)T_B)`.
Since `E_B K=0`, the preparation is isometric."

Layout: target `τ`, registers `ρ` of `B` in the state `β` appended by `T_B = 1 ⊗ |β⟩`
(`knownVAppend`), environment `ε` of the call to `A`, `V = V_A ⊗ 1_ρ` (`knownVLiftV`),
`D = D₀ ⊗ 1_ε` (`knownVLiftD`) and any decoder `U_B` on the space after the call to `A`.
Hypotheses, all from the paper: `β` is a unit vector, `V_A` and `U_B` are isometries, `D₀` is
Hermitian with `‖D₀‖ ≤ 1/4` and `E_B D₀ = 0`. Conclusion: `E_B K = 0` and every claim of
`KnownVConclusions`. -/
theorem knownV_factorisation_registers {τ ρ ε 𝒳 : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype ρ] [DecidableEq ρ] [Fintype ε] [DecidableEq ε] [Fintype 𝒳] {β : ρ → ℂ}
    (hβ : ∑ r, ‖β r‖ ^ 2 = 1) {VA : Matrix (τ × ε) τ ℂ} (hVA : VAᴴ * VA = 1)
    {D0 : Matrix (τ × ρ) (τ × ρ) ℂ} (hD0 : D0.IsHermitian) (hD0n : ‖D0‖ ≤ 1 / 4)
    (hED0 : knownVExpect β D0 = 0) {UB : Matrix 𝒳 ((τ × ε) × ρ) ℂ} (hUB : UBᴴ * UB = 1) :
    knownVExpect β (knownVK (knownVLiftV ρ VA) (knownVLiftD ε D0)) = 0 ∧
      KnownVConclusions UB (knownVLiftV ρ VA) (knownVLiftD ε D0) (knownVAppend τ β) :=
  ⟨knownV_expect_K_eq_zero VA hED0,
    knownV_factorisation hUB (knownVLiftV_isometry (ρ := ρ) hVA)
      (knownVLiftD_isHermitian (ε := ε) hD0) ((norm_knownVLiftD_le (ε := ε) D0).trans hD0n)
      (knownVAppend_isometry hβ) (knownV_expect_K_eq_zero VA hED0)⟩

end Registers

end

end Indefinite.TD
