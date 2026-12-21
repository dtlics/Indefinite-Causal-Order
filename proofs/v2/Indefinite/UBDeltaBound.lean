import Indefinite.UBTwoProgram

/-!
# The norm calculus of the two-program algebra and `δ = ‖M − V‖` (`UBDeltaBound`)

Paper: Section 4 (`sections/ports.tex`, proof of Theorem 5, `thm:ub-three-batch`).
* §"Why the errors multiply": `f, H` "and any fixed product of them and their adjoints are
  bounded, with off-diagonal blocks of norm `O(√a_A)`"; for two such operators `L, K`,
  `S = γP + SQ` gives `‖[S,K]‖ = O(√a_A)` and `‖P[S,K]P‖ = ‖PSQKP‖ = O(a_A)`; "in `WL[S,K]T`,
  all other blocks get the second factor `√a_A` from `WLQ` or `QT`", so `eq:finite` gives
  `‖ΔT_B‖ = ‖ΔΠ‖ = O(a_A a_B)` and `‖E_BΔ‖ = ‖ΠΔΠ‖ = O(a_A a_B²)`; with `eq:upper-centered`
  (`‖E_B Z‖ = O(a_B³)`, `‖Z T_B‖ = O(a_B)`) and `a_B ≤ a_A`,
  `‖M − V‖ ≤ ‖E_B Z‖ + ‖E_B Δ‖ + ‖Z T_B‖ ‖Δ T_B‖ = O(a_A a_B²)` (UB E9–E14), where
  `M = E_B[(I + Z) W f(X) S p(X) T]` (`eq:upper-M`).

Appendix G (`sections/decoder.tex`), §"The two operators in the commutator bound"
(`app:crossing-final`): the condition `‖[P, K]‖ = O(√a_A)` passes to adjoints, to products and
to bounded inverses (`[P, K⁻¹] = −K⁻¹[P, K]K⁻¹`); `‖Y‖ < 1/4` and
`(2 − 2‖Y‖)‖[P, Y]‖ ≤ ‖[P, X]‖`; `f = (I + Y)⁻¹` and `H = (2I + Y)⁻¹XΠ/a_B` (UB F1–F4).

Plan: Tier C outline Part 5.5, row `UBDeltaBound` ("`δ = ‖M − V‖ ≤ 3770·a_A·a_B²`");
upper-bound outline Part 5.2, module 21, Part 2.8 ("Norm calculus (E9–E11, F1–F4)", steps
1–8, and "E13/E14") and the constants table of Part 1.4. Renames: the UB plan's `UBOpNorm` is
`TCOpNorm` and `UBFunCalc` is `TCFunCalc`. Upstream: `UBTwoProgram` (the structure `TwoProg` and
the identities S10, E1–E8). Consumer: `UBTwoProgInst` (`Mop_sub_stine`).

## Setting

`D : TwoProg 𝒮 𝒦 𝒪` with the derived operators of `UBTwoProgram`: `P = J Jᴴ`, `Q = 1 − P`,
`S = J Tᴴ`, `fX = f(X)`, `Yc = p(X) − 1` (the paper's `Y`), `R2 = (2 + Y)⁻¹`, `Hc = YΠ/b` (the
paper's `H`) and `delta = W f(X) S p(X) T − V` (the paper's `Δ`). The plan's `c K` (the size of
the off-diagonal blocks of `K` relative to `P + Q`) is written out as `‖⁅D.P, K⁆‖`. In the
instance `s = √a_A` (so `s² = a_A`), `b = a_B` and `κ = 2.8868`.

## Constants (UB Part 1.4 and §2.8, step 4)

| quantity | bound | lemma |
|---|---|---|
| `‖Y‖`, `‖f‖`, `‖R₂‖` | `0.134`, `1.1548`, `0.536` | `func_norms` |
| `‖[P,Y]‖`, `‖[P,f]‖`, `‖[P,R₂]‖` | `0.2887 s`, `0.3851 s`, `0.083 s` | `func_comms` |
| `‖H‖`, `‖[P,H]‖` | `1.5474`, `3.3343 s` | `H_bounds` |
| `‖Hᴴf‖`, `‖[P,Hᴴf]‖` | `1.787`, `4.4464 s` | `H_bounds` |
| `‖HᴴH‖`, `‖[P,HᴴH]‖` | `2.3945`, `10.319 s` | `H_bounds` |
| `‖ΔΠ‖` | `31.1 s² b` (the route gives `31.08`) | `norm_delta_Pi` |
| `‖ΠΔΠ‖` | `125.6 s² b²` (the route gives `97.6 + 27.83`) | `norm_Pi_delta_Pi` |
| `‖M − V‖` | `3770 s² b²` (`1778 + 125.6 + 60 · 31.1 = 3769.6`) | `norm_M_sub_V_le` |

Every numerical step is a rational inequality (`norm_num`). The bounds `‖Y‖ ≤ 1 − √3/2`,
`‖f‖ ≤ 2/√3` and `‖R₂‖ ≤ 1/(1 + √3/2)` enter only through `0.866 ≤ √(1 + x) ≤ 1.134` on the
spectrum of `X` (`⊆ [−1/4, 1/4]`, `TwoProg.spectrum_X_subset`), i.e. `0.866² ≤ 3/4` and
`5/4 ≤ 1.134²`.

## Contents

* Helpers: `norm_V_le` (`‖V‖ = ‖WJ‖ ≤ 1`), `lie_P_one`, `norm_lie_P_conjTranspose`
  (`c Kᴴ = c K`), `norm_Q_mul_mul_P_le` (`‖QKP‖ ≤ c K`) and `norm_W_mul_mul_Q_le`
  (`‖WLQ‖ ≤ c L + s‖L‖`, §2.8 step 6).
* Functions of `X` (E9, F3, F1): `func_norms`, `func_comms`.
* The operator `H` (F4, E9): `H_bounds`.
* The change of batches (E10, E11): `norm_lie_S`, `norm_P_lie_S_P`, `four_block` and its
  numerical form `four_block_le` (with `c K ≤ k' s`, `c L ≤ l' s`, §2.8 step 7).
* `Δ` (E12): `norm_delta_Pi`, `norm_Pi_delta_Pi`.
* `‖M − V‖` (E13, E14): `M_sub_V_abstract`; the conversions `‖ΔT_B‖ = ‖ΔΠ‖`, `‖E_BΔ‖ = ‖ΠΔΠ‖`
  (`norm_delta_mul_Bs_le`, `norm_Bo_delta_Bs_le`, for `Πs = Bs Bsᴴ`, `Πo = Bo Boᴴ`); the
  assembled bounds `norm_M_sub_V_le_of` (any bounds `zE`, `zT` on `‖Boᴴ Z Bo‖`, `‖Z Bo‖`) and
  `norm_M_sub_V_le` (`zE = 1778 b³`, `zT = 60 b`, `b ≤ s²`: `δ ≤ 3770 s² b²`).
* In `UBDeltaBoundAux` (generic): `norm_mul_isometry_eq` (`‖K B‖ = ‖K (B Bᴴ)‖`) and
  `norm_compress_eq` (`‖Boᴴ K Bs‖ = ‖(Bo Boᴴ) K (Bs Bsᴴ)‖`) for isometries; the proof helpers
  `norm_mul2_le_of`, `norm_mul3_le_of` (submultiplicativity with bounds on the factors),
  `lie_smul_eq` (`[A, c K] = c [A, K]`) and `pf_bounds` (`0.866 ≤ p(x) ≤ 1.134` on
  `[−1/4, 1/4]`). The private `TwoProg.four_split` is the block decomposition
  `W L C T = W L (P C P) T + W (L P C) (Q T) + (W L Q) (C T)` behind `four_block`.

## Use (`UBTwoProgInst`)

`D = twoProgOf …` with `s = √a_A`, `b = a_B`; `Bs = 1 ⊗ |β⟩ : Matrix 𝒮 (Fin d) ℂ` and
`Bo = 1 ⊗ |β⟩ : Matrix 𝒪 (Fin d × I) ℂ` (`β = prog_N`, the prepared `B` program on the
registers `ℬ = ℐ_B × 𝒪_B`, UB D10; the calls commute with the whole algebra), so `Πs = Bs Bsᴴ`,
`Πo = Bo Boᴴ` and `E_B Y = Boᴴ Y Bs`; `V₀ = V_A` (`Bo V₀ = V Bs`); `Z` the placed truncation
`p(L)p(D) − 1` (Hermitian). `UBCentered` gives `‖Boᴴ Z Bo‖ = ‖E_B Z‖ ≤ (16000/9) a_B³ ≤ 1778 b³`
and `‖Z Bo‖ = ‖Z T_B‖ ≤ 60 a_B`; `m ≤ N` gives `b = a_B ≤ a_A = s²`. Then `norm_M_sub_V_le`
is `‖Mop − V_A‖ ≤ 3770 a_A a_B²`.

## Deviations from the plan's pseudocode (none changes a statement's content)

* `c K` is written `‖⁅D.P, K⁆‖`, `Δ` is `D.delta`, `Πs`/`Πo` are `D.Pis`/`D.Pio`.
* `M_sub_V_abstract` takes the hypotheses of §2.8 E13 explicitly: `Bs`, `Bo` isometries,
  `Bo V₀ = V Bs` and `Z` Hermitian (`‖V₀‖ ≤ 1` follows: `V₀ = Boᴴ V Bs` and `‖V‖ = ‖WJ‖ ≤ 1`).
* `four_block_le` adds `0 ≤ l'`, `0 ≤ k'` (harmless: the constants used are positive).
* Added beyond the plan's list: the helpers above, `norm_delta_mul_Bs_le`,
  `norm_Bo_delta_Bs_le`, `norm_M_sub_V_le_of` and `norm_M_sub_V_le` (the module's headline
  `δ ≤ 3770 a_A a_B²`), stated for `M` in the form of `eq:upper-M`,
  `Boᴴ (1 + Z) (W f(X) S p(X) T) Bs` (`TwoProg.V_add_delta` links it with `V + Δ`).
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Indefinite.UB

noncomputable section

namespace UBDeltaBoundAux

variable {m n m₀ n₀ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype m₀] [DecidableEq m₀] [Fintype n₀] [DecidableEq n₀]

/-- `‖K Bs‖ = ‖K (Bs Bsᴴ)‖` for an isometry `Bs` (`‖Δ T_B‖ = ‖Δ Π‖`). -/
theorem norm_mul_isometry_eq {Bs : Matrix n n₀ ℂ} (hBs : Bsᴴ * Bs = 1) (K : Matrix m n ℂ) :
    ‖K * Bs‖ = ‖K * (Bs * Bsᴴ)‖ := by
  rw [← Matrix.mul_assoc, TC.norm_mul_proj hBs]

/-- `‖Boᴴ K Bs‖ = ‖(Bo Boᴴ) K (Bs Bsᴴ)‖` for isometries `Bo`, `Bs` (`‖E_B Δ‖ = ‖Π Δ Π‖`). -/
theorem norm_compress_eq {Bo : Matrix m m₀ ℂ} {Bs : Matrix n n₀ ℂ} (hBo : Boᴴ * Bo = 1)
    (hBs : Bsᴴ * Bs = 1) (K : Matrix m n ℂ) :
    ‖Boᴴ * K * Bs‖ = ‖Bo * Boᴴ * K * (Bs * Bsᴴ)‖ := by
  have e : Bo * Boᴴ * K * (Bs * Bsᴴ) = Bo * (Boᴴ * K * Bs) * Bsᴴ := by
    simp only [Matrix.mul_assoc]
  rw [e, TC.norm_mul_conjTranspose_isometry hBs, TC.norm_isometry_mul hBo]

/-- Submultiplicativity with bounds on the factors (rectangular matrices). -/
theorem norm_mul2_le_of {a b c : Type*} [Fintype a] [Fintype b] [DecidableEq b] [Fintype c]
    [DecidableEq c] {A : Matrix a b ℂ} {B : Matrix b c ℂ} {x y : ℝ} (hA : ‖A‖ ≤ x)
    (hB : ‖B‖ ≤ y) : ‖A * B‖ ≤ x * y :=
  (Matrix.l2_opNorm_mul A B).trans (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA))

/-- Submultiplicativity for three factors with bounds on the factors. -/
theorem norm_mul3_le_of {a b c d : Type*} [Fintype a] [Fintype b] [DecidableEq b] [Fintype c]
    [DecidableEq c] [Fintype d] [DecidableEq d] {A : Matrix a b ℂ} {B : Matrix b c ℂ}
    {C : Matrix c d ℂ} {x y z : ℝ} (hA : ‖A‖ ≤ x) (hB : ‖B‖ ≤ y) (hC : ‖C‖ ≤ z) :
    ‖A * B * C‖ ≤ x * y * z :=
  norm_mul2_le_of (norm_mul2_le_of hA hB) hC

/-- The bracket is linear in its second argument: `[A, c K] = c [A, K]`. -/
theorem lie_smul_eq {n : Type*} [Fintype n] [DecidableEq n] (A K : Matrix n n ℂ) (c : ℂ) :
    ⁅A, c • K⁆ = c • ⁅A, K⁆ := by
  simp only [Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- `0.866 ≤ p(x) ≤ 1.134` on `[−1/4, 1/4]` (`0.866² ≤ 3/4` and `5/4 ≤ 1.134²`). -/
theorem pf_bounds {x : ℝ} (h1 : -(1 / 4) ≤ x) (h2 : x ≤ 1 / 4) :
    0.866 ≤ TC.pf x ∧ TC.pf x ≤ 1.134 := by
  have hp : TC.pf x * TC.pf x = 1 + x := TC.pf_mul_self (by linarith)
  have hp0 : 0 < TC.pf x := TC.pf_pos (by linarith)
  constructor
  · nlinarith
  · nlinarith

end UBDeltaBoundAux

namespace TwoProg

variable {𝒮 𝒦 𝒪 : Type*} [Fintype 𝒮] [DecidableEq 𝒮] [Fintype 𝒦] [DecidableEq 𝒦]
  [Fintype 𝒪] [DecidableEq 𝒪] (D : TwoProg 𝒮 𝒦 𝒪)

/-! ### Helpers -/

/-- `‖V‖ ≤ 1` (`V = W J`, `‖W‖ ≤ 1`, `J` an isometry). -/
theorem norm_V_le : ‖D.V‖ ≤ 1 := by
  rw [← D.hWJ]
  calc ‖D.W * D.J‖ ≤ ‖D.W‖ * ‖D.J‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * 1 := mul_le_mul D.hW D.norm_J_le (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `[P, 1] = 0` (the case `L = 1` of the four-block bound). -/
theorem lie_P_one : ⁅D.P, (1 : Matrix 𝒦 𝒦 ℂ)⁆ = 0 := by
  rw [Ring.lie_def, Matrix.mul_one, Matrix.one_mul, sub_self]

/-- **F1** (adjoints): `‖[P, Kᴴ]‖ = ‖[P, K]‖`. -/
theorem norm_lie_P_conjTranspose (K : Matrix 𝒦 𝒦 ℂ) : ‖⁅D.P, Kᴴ⁆‖ = ‖⁅D.P, K⁆‖ :=
  TC.norm_lie_conjTranspose D.P_isHermitian K

/-- Off-diagonal blocks: `‖Q K P‖ ≤ ‖[P, K]‖` (`Q K P = −Q [P, K] P`). -/
theorem norm_Q_mul_mul_P_le (K : Matrix 𝒦 𝒦 ℂ) : ‖D.Q * K * D.P‖ ≤ ‖⁅D.P, K⁆‖ := by
  rw [D.Q_mul_mul_P, norm_neg]
  calc ‖D.Q * ⁅D.P, K⁆ * D.P‖ ≤ ‖D.Q‖ * ‖⁅D.P, K⁆‖ * ‖D.P‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖⁅D.P, K⁆‖ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right D.norm_Q_le (norm_nonneg _)) D.norm_P_le
          (norm_nonneg _) (by positivity)
    _ = ‖⁅D.P, K⁆‖ := by ring

/-- **§2.8, step 6**: `‖W L Q‖ ≤ ‖W P L Q‖ + ‖W Q L Q‖ ≤ ‖[P, L]‖ + s ‖L‖`
(`P L Q = P [P, L] Q`, `‖W Q‖ ≤ s`). -/
theorem norm_W_mul_mul_Q_le (L : Matrix 𝒦 𝒦 ℂ) :
    ‖D.W * L * D.Q‖ ≤ ‖⁅D.P, L⁆‖ + D.s * ‖L‖ := by
  have e1 : L * D.Q = D.P * ⁅D.P, L⁆ * D.Q + D.Q * (L * D.Q) := by
    rw [← D.P_mul_mul_Q L]
    calc L * D.Q = (D.P + D.Q) * (L * D.Q) := by rw [D.P_add_Q, Matrix.one_mul]
      _ = D.P * L * D.Q + D.Q * (L * D.Q) := by rw [Matrix.add_mul, Matrix.mul_assoc]
  have e : D.W * L * D.Q = D.W * (D.P * ⁅D.P, L⁆ * D.Q) + D.W * D.Q * (L * D.Q) := by
    calc D.W * L * D.Q = D.W * (L * D.Q) := Matrix.mul_assoc _ _ _
      _ = D.W * (D.P * ⁅D.P, L⁆ * D.Q + D.Q * (L * D.Q)) := congrArg (D.W * ·) e1
      _ = D.W * (D.P * ⁅D.P, L⁆ * D.Q) + D.W * D.Q * (L * D.Q) := by
          rw [Matrix.mul_add, Matrix.mul_assoc D.W D.Q]
  have h1 : ‖D.W * (D.P * ⁅D.P, L⁆ * D.Q)‖ ≤ 1 * (1 * ‖⁅D.P, L⁆‖ * 1) :=
    UBDeltaBoundAux.norm_mul2_le_of D.hW
      (UBDeltaBoundAux.norm_mul3_le_of D.norm_P_le le_rfl D.norm_Q_le)
  have h2 : ‖D.W * D.Q * (L * D.Q)‖ ≤ D.s * (‖L‖ * 1) :=
    UBDeltaBoundAux.norm_mul2_le_of D.norm_W_mul_Q_le
      (UBDeltaBoundAux.norm_mul2_le_of le_rfl D.norm_Q_le)
  have h3 : ‖D.W * (D.P * ⁅D.P, L⁆ * D.Q) + D.W * D.Q * (L * D.Q)‖ ≤
      ‖D.W * (D.P * ⁅D.P, L⁆ * D.Q)‖ + ‖D.W * D.Q * (L * D.Q)‖ := norm_add_le _ _
  rw [e]
  linarith

/-! ### Functions of `X` (E9, F3, F1) -/

/-- **E9 / F3 / F4 (norms).** On `spec X ⊆ [−1/4, 1/4]`: `‖Y‖ ≤ 1 − √3/2 < 0.134`,
`‖f(X)‖ ≤ 2/√3 < 1.1548` and `‖R₂‖ = ‖(2 + Y)⁻¹‖ ≤ 1/(1 + √3/2) < 0.536`
(paper: "`‖Y‖ < 1/4` since `‖X‖ ≤ 1/4`"). -/
theorem func_norms : ‖D.Yc‖ ≤ 0.134 ∧ ‖D.fX‖ ≤ 1.1548 ∧ ‖D.R2‖ ≤ 0.536 := by
  have hb : ∀ x ∈ spectrum ℝ D.X, 0.866 ≤ TC.pf x ∧ TC.pf x ≤ 1.134 := fun x hx =>
    UBDeltaBoundAux.pf_bounds (D.spectrum_X_subset hx).1 (D.spectrum_X_subset hx).2
  refine ⟨?_, ?_, ?_⟩
  · show ‖cfc (fun x => TC.pf x - 1) D.X‖ ≤ 0.134
    refine TC.norm_cfc_le (fun x hx => ?_) (by norm_num)
    obtain ⟨h1, h2⟩ := hb x hx
    show |TC.pf x - 1| ≤ 0.134
    rw [abs_le]
    constructor <;> linarith
  · show ‖cfc TC.ff D.X‖ ≤ 1.1548
    refine TC.norm_cfc_le (fun x hx => ?_) (by norm_num)
    obtain ⟨h1, h2⟩ := hb x hx
    have hpos : 0 < TC.pf x := by linarith
    show |1 / TC.pf x| ≤ 1.1548
    rw [abs_of_pos (one_div_pos.2 hpos), div_le_iff₀ hpos]
    linarith
  · show ‖cfc (fun x => 1 / (1 + TC.pf x)) D.X‖ ≤ 0.536
    refine TC.norm_cfc_le (fun x hx => ?_) (by norm_num)
    obtain ⟨h1, h2⟩ := hb x hx
    have hpos : 0 < 1 + TC.pf x := by linarith
    show |1 / (1 + TC.pf x)| ≤ 0.536
    rw [abs_of_pos (one_div_pos.2 hpos), div_le_iff₀ hpos]
    linarith

/-- **F3, F1 (commutators).** `(2 − 2‖Y‖) ‖[P, Y]‖ ≤ ‖[P, X]‖ ≤ s/2` gives
`‖[P, Y]‖ ≤ 0.2887 s`; then `[P, f] = −f [P, Y] f` and `[P, R₂] = −R₂ [P, Y] R₂` give
`‖[P, f]‖ ≤ ‖f‖² ‖[P, Y]‖ ≤ 0.3851 s` and `‖[P, R₂]‖ ≤ ‖R₂‖² ‖[P, Y]‖ ≤ 0.083 s`. -/
theorem func_comms :
    ‖⁅D.P, D.Yc⁆‖ ≤ 0.2887 * D.s ∧ ‖⁅D.P, D.fX⁆‖ ≤ 0.3851 * D.s ∧
      ‖⁅D.P, D.R2⁆‖ ≤ 0.083 * D.s := by
  obtain ⟨hY, hf, hR⟩ := D.func_norms
  have hs : 0 ≤ D.s := D.hs.1
  have hcY : ‖⁅D.P, D.Yc⁆‖ ≤ 0.2887 * D.s := by
    have h1 : (2 - 2 * ‖D.Yc‖) * ‖⁅D.P, D.Yc⁆‖ ≤ ‖⁅D.P, D.X⁆‖ :=
      TC.norm_lie_le_of_sq_eq D.P D.one_add_Yc_sq
    have h2 : ‖⁅D.P, D.X⁆‖ ≤ D.s / 2 := D.norm_lie_P_X_le
    have h3 : ‖D.Yc‖ * ‖⁅D.P, D.Yc⁆‖ ≤ 0.134 * ‖⁅D.P, D.Yc⁆‖ :=
      mul_le_mul_of_nonneg_right hY (norm_nonneg _)
    have h4 : 0 ≤ ‖⁅D.P, D.Yc⁆‖ := norm_nonneg _
    linarith
  have hsq : ∀ (F : Matrix 𝒦 𝒦 ℂ) (c : ℝ), ‖F‖ ≤ c →
      ‖F * ⁅D.P, D.Yc⁆ * F‖ ≤ c ^ 2 * (0.2887 * D.s) := by
    intro F c hF
    have hc : 0 ≤ c := (norm_nonneg _).trans hF
    calc ‖F * ⁅D.P, D.Yc⁆ * F‖ ≤ ‖F‖ * ‖⁅D.P, D.Yc⁆‖ * ‖F‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ c * (0.2887 * D.s) * c :=
          mul_le_mul (mul_le_mul hF hcY (norm_nonneg _) hc) hF (norm_nonneg _)
            (mul_nonneg hc (mul_nonneg (by norm_num) hs))
      _ = c ^ 2 * (0.2887 * D.s) := by ring
  refine ⟨hcY, ?_, ?_⟩
  · have h : ‖D.fX * ⁅D.P, D.Yc⁆ * D.fX‖ ≤ 1.1548 ^ 2 * (0.2887 * D.s) := hsq D.fX 1.1548 hf
    rw [D.lie_fX, norm_neg]
    linarith
  · have h : ‖D.R2 * ⁅D.P, D.Yc⁆ * D.R2‖ ≤ 0.536 ^ 2 * (0.2887 * D.s) := hsq D.R2 0.536 hR
    rw [D.lie_R2, norm_neg]
    linarith

/-! ### The operator `H` (F4, E9) -/

/-- **F4, E9.** With `H = R₂ (XΠ)/b` (`Hc_eq_R2`), `‖XΠ‖ ≤ κ b`, `‖[P, XΠ]‖ ≤ 2 s κ b` and
`κ ≤ 2.8868`: `‖H‖ ≤ 0.536 · 2.8868 < 1.5474`,
`‖[P, H]‖ ≤ 0.083 s · 2.8868 + 0.536 · 5.7736 s < 3.3343 s`, and by the product rule
`‖Hᴴ f‖ < 1.787`, `‖[P, Hᴴ f]‖ < 4.4464 s`, `‖Hᴴ H‖ < 2.3945`, `‖[P, Hᴴ H]‖ < 10.319 s`. -/
theorem H_bounds :
    ‖D.Hc‖ ≤ 1.5474 ∧ ‖⁅D.P, D.Hc⁆‖ ≤ 3.3343 * D.s ∧
      ‖D.Hcᴴ * D.fX‖ ≤ 1.787 ∧ ‖⁅D.P, D.Hcᴴ * D.fX⁆‖ ≤ 4.4464 * D.s ∧
      ‖D.Hcᴴ * D.Hc‖ ≤ 2.3945 ∧ ‖⁅D.P, D.Hcᴴ * D.Hc⁆‖ ≤ 10.319 * D.s := by
  obtain ⟨-, hf, hR⟩ := D.func_norms
  obtain ⟨-, hcf, hcR⟩ := D.func_comms
  have hs : 0 ≤ D.s := D.hs.1
  have hb : 0 < D.b := D.hb
  have hκ : D.κ ≤ 2.8868 := D.hκ.2
  have hXP : ‖D.X * D.Pik‖ ≤ D.κ * D.b := D.hXPin
  have hcXP : ‖⁅D.P, D.X * D.Pik⁆‖ ≤ 2 * D.s * D.κ * D.b := D.norm_lie_P_X_mul_Pik_le
  have hbinv : ‖((D.b : ℂ)⁻¹)‖ = D.b⁻¹ := by
    rw [norm_inv, Complex.norm_of_nonneg hb.le]
  have hbb : D.b⁻¹ * D.b = 1 := inv_mul_cancel₀ hb.ne'
  have hbi : 0 ≤ D.b⁻¹ := inv_nonneg.2 hb.le
  -- `‖H‖`
  have hH : ‖D.Hc‖ ≤ 1.5474 := by
    rw [D.Hc_eq_R2, norm_smul, hbinv]
    have h1 : ‖D.R2 * (D.X * D.Pik)‖ ≤ 0.536 * (D.κ * D.b) :=
      (norm_mul_le _ _).trans (mul_le_mul hR hXP (norm_nonneg _) (by norm_num))
    have h2 : D.b⁻¹ * ‖D.R2 * (D.X * D.Pik)‖ ≤ D.b⁻¹ * (0.536 * (D.κ * D.b)) :=
      mul_le_mul_of_nonneg_left h1 hbi
    have h3 : D.b⁻¹ * (0.536 * (D.κ * D.b)) = 0.536 * D.κ := by
      calc D.b⁻¹ * (0.536 * (D.κ * D.b)) = 0.536 * D.κ * (D.b⁻¹ * D.b) := by ring
        _ = 0.536 * D.κ := by rw [hbb, mul_one]
    linarith
  -- `‖[P, H]‖`
  have hcH : ‖⁅D.P, D.Hc⁆‖ ≤ 3.3343 * D.s := by
    rw [D.Hc_eq_R2, UBDeltaBoundAux.lie_smul_eq, norm_smul, hbinv]
    have h1 : ‖⁅D.P, D.R2 * (D.X * D.Pik)⁆‖ ≤
        0.083 * D.s * (D.κ * D.b) + 0.536 * (2 * D.s * D.κ * D.b) := by
      calc ‖⁅D.P, D.R2 * (D.X * D.Pik)⁆‖
          ≤ ‖⁅D.P, D.R2⁆‖ * ‖D.X * D.Pik‖ + ‖D.R2‖ * ‖⁅D.P, D.X * D.Pik⁆‖ :=
            TC.norm_lie_mul_le _ _ _
        _ ≤ 0.083 * D.s * (D.κ * D.b) + 0.536 * (2 * D.s * D.κ * D.b) :=
            add_le_add (mul_le_mul hcR hXP (norm_nonneg _) (mul_nonneg (by norm_num) hs))
              (mul_le_mul hR hcXP (norm_nonneg _) (by norm_num))
    have h2 : D.b⁻¹ * ‖⁅D.P, D.R2 * (D.X * D.Pik)⁆‖ ≤
        D.b⁻¹ * (0.083 * D.s * (D.κ * D.b) + 0.536 * (2 * D.s * D.κ * D.b)) :=
      mul_le_mul_of_nonneg_left h1 hbi
    have h3 : D.b⁻¹ * (0.083 * D.s * (D.κ * D.b) + 0.536 * (2 * D.s * D.κ * D.b)) =
        (0.083 + 0.536 * 2) * (D.κ * D.s) := by
      calc D.b⁻¹ * (0.083 * D.s * (D.κ * D.b) + 0.536 * (2 * D.s * D.κ * D.b)) =
            (0.083 + 0.536 * 2) * (D.κ * D.s) * (D.b⁻¹ * D.b) := by ring
        _ = (0.083 + 0.536 * 2) * (D.κ * D.s) := by rw [hbb, mul_one]
    have h4 : D.κ * D.s ≤ 2.8868 * D.s := mul_le_mul_of_nonneg_right hκ hs
    linarith
  -- `‖Hᴴ f‖`, `‖[P, Hᴴ f]‖`
  have hHf : ‖D.Hcᴴ * D.fX‖ ≤ 1.787 := by
    have h1 : ‖D.Hcᴴ * D.fX‖ ≤ ‖D.Hc‖ * ‖D.fX‖ := by
      calc ‖D.Hcᴴ * D.fX‖ ≤ ‖D.Hcᴴ‖ * ‖D.fX‖ := norm_mul_le _ _
        _ = ‖D.Hc‖ * ‖D.fX‖ := by rw [Matrix.l2_opNorm_conjTranspose]
    have h2 : ‖D.Hc‖ * ‖D.fX‖ ≤ 1.5474 * 1.1548 :=
      mul_le_mul hH hf (norm_nonneg _) (by norm_num)
    linarith
  have hcHf : ‖⁅D.P, D.Hcᴴ * D.fX⁆‖ ≤ 4.4464 * D.s := by
    have h1 : ‖⁅D.P, D.Hcᴴ * D.fX⁆‖ ≤ ‖⁅D.P, D.Hc⁆‖ * ‖D.fX‖ + ‖D.Hc‖ * ‖⁅D.P, D.fX⁆‖ := by
      calc ‖⁅D.P, D.Hcᴴ * D.fX⁆‖ ≤ ‖⁅D.P, D.Hcᴴ⁆‖ * ‖D.fX‖ + ‖D.Hcᴴ‖ * ‖⁅D.P, D.fX⁆‖ :=
            TC.norm_lie_mul_le _ _ _
        _ = ‖⁅D.P, D.Hc⁆‖ * ‖D.fX‖ + ‖D.Hc‖ * ‖⁅D.P, D.fX⁆‖ := by
            rw [D.norm_lie_P_conjTranspose, Matrix.l2_opNorm_conjTranspose]
    have h2 : ‖⁅D.P, D.Hc⁆‖ * ‖D.fX‖ ≤ 3.3343 * D.s * 1.1548 :=
      mul_le_mul hcH hf (norm_nonneg _) (mul_nonneg (by norm_num) hs)
    have h3 : ‖D.Hc‖ * ‖⁅D.P, D.fX⁆‖ ≤ 1.5474 * (0.3851 * D.s) :=
      mul_le_mul hH hcf (norm_nonneg _) (by norm_num)
    linarith
  -- `‖Hᴴ H‖`, `‖[P, Hᴴ H]‖`
  have hHH : ‖D.Hcᴴ * D.Hc‖ ≤ 2.3945 := by
    have h1 : ‖D.Hcᴴ * D.Hc‖ = ‖D.Hc‖ * ‖D.Hc‖ := Matrix.l2_opNorm_conjTranspose_mul_self _
    have h2 : ‖D.Hc‖ * ‖D.Hc‖ ≤ 1.5474 * 1.5474 :=
      mul_le_mul hH hH (norm_nonneg _) (by norm_num)
    linarith
  have hcHH : ‖⁅D.P, D.Hcᴴ * D.Hc⁆‖ ≤ 10.319 * D.s := by
    have h1 : ‖⁅D.P, D.Hcᴴ * D.Hc⁆‖ ≤ ‖⁅D.P, D.Hc⁆‖ * ‖D.Hc‖ + ‖D.Hc‖ * ‖⁅D.P, D.Hc⁆‖ := by
      calc ‖⁅D.P, D.Hcᴴ * D.Hc⁆‖ ≤ ‖⁅D.P, D.Hcᴴ⁆‖ * ‖D.Hc‖ + ‖D.Hcᴴ‖ * ‖⁅D.P, D.Hc⁆‖ :=
            TC.norm_lie_mul_le _ _ _
        _ = ‖⁅D.P, D.Hc⁆‖ * ‖D.Hc‖ + ‖D.Hc‖ * ‖⁅D.P, D.Hc⁆‖ := by
            rw [D.norm_lie_P_conjTranspose, Matrix.l2_opNorm_conjTranspose]
    have h2 : ‖⁅D.P, D.Hc⁆‖ * ‖D.Hc‖ ≤ 3.3343 * D.s * 1.5474 :=
      mul_le_mul hcH hH (norm_nonneg _) (mul_nonneg (by norm_num) hs)
    have h3 : ‖D.Hc‖ * ‖⁅D.P, D.Hc⁆‖ ≤ 1.5474 * (3.3343 * D.s) :=
      mul_le_mul hH hcH (norm_nonneg _) (by norm_num)
    linarith
  exact ⟨hH, hcH, hHf, hcHf, hHH, hcHH⟩

/-! ### The change of batches (E10, E11) -/

/-- **E10**, first bound (paper: "use `S = γP + SQ` to get `‖[S,K]‖ = O(√a_A)`"):
`[S, K] = γ [P, K] + S Q K − K S Q`, so `‖[S, K]‖ ≤ ‖[P, K]‖ + 2 s ‖K‖`. -/
theorem norm_lie_S (K : Matrix 𝒦 𝒦 ℂ) : ‖⁅D.S, K⁆‖ ≤ ‖⁅D.P, K⁆‖ + 2 * D.s * ‖K‖ := by
  have hγ : ‖(D.γ : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_of_nonneg D.hγ.1]
    exact D.hγ.2
  have h1 : ‖(D.γ : ℂ) • ⁅D.P, K⁆‖ ≤ ‖⁅D.P, K⁆‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hγ
  have h2 : ‖D.S * D.Q * K‖ ≤ D.s * ‖K‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right D.norm_S_mul_Q_le (norm_nonneg _))
  have h3 : ‖K * (D.S * D.Q)‖ ≤ ‖K‖ * D.s :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left D.norm_S_mul_Q_le (norm_nonneg _))
  have h4 : ‖(D.γ : ℂ) • ⁅D.P, K⁆ + (D.S * D.Q * K - K * (D.S * D.Q))‖ ≤
      ‖(D.γ : ℂ) • ⁅D.P, K⁆‖ + ‖D.S * D.Q * K - K * (D.S * D.Q)‖ := norm_add_le _ _
  have h5 : ‖D.S * D.Q * K - K * (D.S * D.Q)‖ ≤ ‖D.S * D.Q * K‖ + ‖K * (D.S * D.Q)‖ :=
    norm_sub_le _ _
  rw [D.lie_S_eq]
  linarith

/-- **E10**, second bound (paper: "`‖P[S,K]P‖ = ‖PSQKP‖ = O(a_A)`"):
`P [S, K] P = S Q (Q K P)`, so `‖P [S, K] P‖ ≤ s ‖[P, K]‖`. -/
theorem norm_P_lie_S_P (K : Matrix 𝒦 𝒦 ℂ) : ‖D.P * ⁅D.S, K⁆ * D.P‖ ≤ D.s * ‖⁅D.P, K⁆‖ := by
  rw [D.P_mul_lie_S_mul_P]
  calc ‖D.S * D.Q * (D.Q * K * D.P)‖ ≤ ‖D.S * D.Q‖ * ‖D.Q * K * D.P‖ := norm_mul_le _ _
    _ ≤ D.s * ‖⁅D.P, K⁆‖ :=
        mul_le_mul D.norm_S_mul_Q_le (D.norm_Q_mul_mul_P_le K) (norm_nonneg _) D.hs.1

/-- The block decomposition behind the four-block bound: inserting `1 = P + Q` on both sides of
`C`, `W L C T = W L (P C P) T + W (L P C) (Q T) + (W L Q) (C T)`. -/
private theorem four_split (L C : Matrix 𝒦 𝒦 ℂ) :
    D.W * L * C * D.T = D.W * (L * (D.P * C * D.P)) * D.T +
      D.W * (L * D.P * C) * (D.Q * D.T) + D.W * L * D.Q * (C * D.T) := by
  have e0 : L * C = L * (D.P * C * D.P) + L * D.P * C * D.Q + L * D.Q * C := by
    rw [Q]
    noncomm_ring
  calc D.W * L * C * D.T = D.W * (L * C) * D.T := by rw [Matrix.mul_assoc D.W L C]
    _ = D.W * (L * (D.P * C * D.P) + L * D.P * C * D.Q + L * D.Q * C) * D.T := by rw [e0]
    _ = _ := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- **E11, the four-block bound** (paper: "in `WL[S,K]T`, all other blocks get the second factor
`√a_A` from `WLQ` or `QT`"). Insert `1 = P + Q` on both sides of `[S, K]`: the `PP` block is
bounded by `norm_P_lie_S_P`, the `PQ` block by `‖Q T‖ ≤ s`, the `QP` and `QQ` blocks by
`‖W L Q‖ ≤ ‖[P, L]‖ + s ‖L‖` (the `QQ` block also by `‖Q T‖ ≤ s ≤ 1`). -/
theorem four_block (L K : Matrix 𝒦 𝒦 ℂ) :
    ‖D.W * L * ⁅D.S, K⁆ * D.T‖ ≤
      ‖L‖ * D.s * ‖⁅D.P, K⁆‖ + ‖L‖ * (‖⁅D.P, K⁆‖ + 2 * D.s * ‖K‖) * D.s +
        2 * (D.s * ‖L‖ + ‖⁅D.P, L⁆‖) * (‖⁅D.P, K⁆‖ + 2 * D.s * ‖K‖) := by
  have hs : 0 ≤ D.s := D.hs.1
  have hCn : ‖⁅D.S, K⁆‖ ≤ ‖⁅D.P, K⁆‖ + 2 * D.s * ‖K‖ := D.norm_lie_S K
  have hPCP : ‖D.P * ⁅D.S, K⁆ * D.P‖ ≤ D.s * ‖⁅D.P, K⁆‖ := D.norm_P_lie_S_P K
  have hWLQ : ‖D.W * L * D.Q‖ ≤ ‖⁅D.P, L⁆‖ + D.s * ‖L‖ := D.norm_W_mul_mul_Q_le L
  have n1 : ‖D.W * (L * (D.P * ⁅D.S, K⁆ * D.P)) * D.T‖ ≤
      1 * (‖L‖ * (D.s * ‖⁅D.P, K⁆‖)) * 1 :=
    UBDeltaBoundAux.norm_mul3_le_of D.hW (UBDeltaBoundAux.norm_mul2_le_of le_rfl hPCP)
      D.norm_T_le
  have n2 : ‖D.W * (L * D.P * ⁅D.S, K⁆) * (D.Q * D.T)‖ ≤
      1 * (‖L‖ * 1 * (‖⁅D.P, K⁆‖ + 2 * D.s * ‖K‖)) * D.s :=
    UBDeltaBoundAux.norm_mul3_le_of D.hW (UBDeltaBoundAux.norm_mul3_le_of le_rfl D.norm_P_le hCn)
      D.norm_Q_mul_T_le
  have n3 : ‖D.W * L * D.Q * (⁅D.S, K⁆ * D.T)‖ ≤
      (‖⁅D.P, L⁆‖ + D.s * ‖L‖) * ((‖⁅D.P, K⁆‖ + 2 * D.s * ‖K‖) * 1) :=
    UBDeltaBoundAux.norm_mul2_le_of hWLQ (UBDeltaBoundAux.norm_mul2_le_of hCn D.norm_T_le)
  have h0 : 0 ≤ (D.s * ‖L‖ + ‖⁅D.P, L⁆‖) * (‖⁅D.P, K⁆‖ + 2 * D.s * ‖K‖) :=
    mul_nonneg (add_nonneg (mul_nonneg hs (norm_nonneg _)) (norm_nonneg _))
      (add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hs) (norm_nonneg _)))
  have t1 : ‖D.W * (L * (D.P * ⁅D.S, K⁆ * D.P)) * D.T +
        D.W * (L * D.P * ⁅D.S, K⁆) * (D.Q * D.T) + D.W * L * D.Q * (⁅D.S, K⁆ * D.T)‖ ≤
      ‖D.W * (L * (D.P * ⁅D.S, K⁆ * D.P)) * D.T + D.W * (L * D.P * ⁅D.S, K⁆) * (D.Q * D.T)‖ +
        ‖D.W * L * D.Q * (⁅D.S, K⁆ * D.T)‖ := norm_add_le _ _
  have t2 : ‖D.W * (L * (D.P * ⁅D.S, K⁆ * D.P)) * D.T +
        D.W * (L * D.P * ⁅D.S, K⁆) * (D.Q * D.T)‖ ≤
      ‖D.W * (L * (D.P * ⁅D.S, K⁆ * D.P)) * D.T‖ +
        ‖D.W * (L * D.P * ⁅D.S, K⁆) * (D.Q * D.T)‖ := norm_add_le _ _
  rw [four_split D L ⁅D.S, K⁆]
  linarith

/-- **E11, numerical form** (§2.8, step 7): if `‖L‖ ≤ l`, `‖[P, L]‖ ≤ l' s`, `‖K‖ ≤ k` and
`‖[P, K]‖ ≤ k' s`, then `‖W L [S, K] T‖ ≤ s² (l k' + l (k' + 2k) + 2 (l + l')(k' + 2k))`. -/
theorem four_block_le (L K : Matrix 𝒦 𝒦 ℂ) {l l' k k' : ℝ} (hL : ‖L‖ ≤ l)
    (hcL : ‖⁅D.P, L⁆‖ ≤ l' * D.s) (hK : ‖K‖ ≤ k) (hcK : ‖⁅D.P, K⁆‖ ≤ k' * D.s)
    (hl' : 0 ≤ l') (hk' : 0 ≤ k') :
    ‖D.W * L * ⁅D.S, K⁆ * D.T‖ ≤
      (l * k' + l * (k' + 2 * k) + 2 * (l + l') * (k' + 2 * k)) * D.s ^ 2 := by
  have hs : 0 ≤ D.s := D.hs.1
  have hl : 0 ≤ l := (norm_nonneg _).trans hL
  have hcK0 : 0 ≤ ‖⁅D.P, K⁆‖ := norm_nonneg _
  have e1 : ‖⁅D.P, K⁆‖ + 2 * D.s * ‖K‖ ≤ (k' + 2 * k) * D.s := by
    have : D.s * ‖K‖ ≤ D.s * k := mul_le_mul_of_nonneg_left hK hs
    linarith
  have e2 : D.s * ‖L‖ + ‖⁅D.P, L⁆‖ ≤ (l + l') * D.s := by
    have : D.s * ‖L‖ ≤ D.s * l := mul_le_mul_of_nonneg_left hL hs
    linarith
  have e1' : 0 ≤ ‖⁅D.P, K⁆‖ + 2 * D.s * ‖K‖ :=
    add_nonneg hcK0 (mul_nonneg (mul_nonneg zero_le_two hs) (norm_nonneg _))
  have t1 : ‖L‖ * D.s * ‖⁅D.P, K⁆‖ ≤ l * D.s * (k' * D.s) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hL hs) hcK hcK0 (mul_nonneg hl hs)
  have t2 : ‖L‖ * (‖⁅D.P, K⁆‖ + 2 * D.s * ‖K‖) * D.s ≤ l * ((k' + 2 * k) * D.s) * D.s :=
    mul_le_mul_of_nonneg_right (mul_le_mul hL e1 e1' hl) hs
  have t3 : 2 * (D.s * ‖L‖ + ‖⁅D.P, L⁆‖) * (‖⁅D.P, K⁆‖ + 2 * D.s * ‖K‖) ≤
      2 * ((l + l') * D.s) * ((k' + 2 * k) * D.s) :=
    mul_le_mul (mul_le_mul_of_nonneg_left e2 zero_le_two) e1 e1'
      (mul_nonneg zero_le_two (mul_nonneg (add_nonneg hl hl') hs))
  calc ‖D.W * L * ⁅D.S, K⁆ * D.T‖
      ≤ ‖L‖ * D.s * ‖⁅D.P, K⁆‖ + ‖L‖ * (‖⁅D.P, K⁆‖ + 2 * D.s * ‖K‖) * D.s +
        2 * (D.s * ‖L‖ + ‖⁅D.P, L⁆‖) * (‖⁅D.P, K⁆‖ + 2 * D.s * ‖K‖) := D.four_block L K
    _ ≤ l * D.s * (k' * D.s) + l * ((k' + 2 * k) * D.s) * D.s +
        2 * ((l + l') * D.s) * ((k' + 2 * k) * D.s) := add_le_add (add_le_add t1 t2) t3
    _ = (l * k' + l * (k' + 2 * k) + 2 * (l + l') * (k' + 2 * k)) * D.s ^ 2 := by ring

/-! ### The defect `Δ` (E12) -/

/-- **E12**, first bound (paper: "`‖ΔT_B‖ = ‖ΔΠ‖ = O(a_A a_B)`"): `Δ Π = b · W f [S, H] T`
(`delta_mul_Pis`) and the four-block bound with `L = f`, `K = H` give
`‖Δ Π‖ ≤ 31.08 s² b ≤ 31.1 s² b`. -/
theorem norm_delta_Pi : ‖D.delta * D.Pis‖ ≤ 31.1 * D.s ^ 2 * D.b := by
  obtain ⟨-, hf, -⟩ := D.func_norms
  obtain ⟨-, hcf, -⟩ := D.func_comms
  obtain ⟨hH, hcH, -⟩ := D.H_bounds
  have h : ‖D.W * D.fX * ⁅D.S, D.Hc⁆ * D.T‖ ≤
      (1.1548 * 3.3343 + 1.1548 * (3.3343 + 2 * 1.5474) +
        2 * (1.1548 + 0.3851) * (3.3343 + 2 * 1.5474)) * D.s ^ 2 :=
    D.four_block_le D.fX D.Hc hf hcf hH hcH (by norm_num) (by norm_num)
  have hb : 0 ≤ D.b := D.hb.le
  rw [D.delta_mul_Pis, norm_smul, Complex.norm_of_nonneg hb]
  have k1 : D.b * ‖D.W * D.fX * ⁅D.S, D.Hc⁆ * D.T‖ ≤
      D.b * ((1.1548 * 3.3343 + 1.1548 * (3.3343 + 2 * 1.5474) +
        2 * (1.1548 + 0.3851) * (3.3343 + 2 * 1.5474)) * D.s ^ 2) :=
    mul_le_mul_of_nonneg_left h hb
  have k2 : 0 ≤ D.b * D.s ^ 2 := mul_nonneg hb (sq_nonneg _)
  linarith

/-- **E12**, second bound (paper: "`‖E_BΔ‖ = ‖ΠΔΠ‖ = O(a_A a_B²)`"):
`Π Δ Π = −b² (W (Hᴴ f) [S, H] T + ½ W [S, Hᴴ H] T)` (`Pio_mul_delta_mul_Pis`) and the
four-block bound with `(L, K) = (Hᴴ f, H)` and `(1, Hᴴ H)` give
`‖Π Δ Π‖ ≤ b² s² (97.6 + 27.83) ≤ 125.6 s² b²`. -/
theorem norm_Pi_delta_Pi : ‖D.Pio * D.delta * D.Pis‖ ≤ 125.6 * D.s ^ 2 * D.b ^ 2 := by
  obtain ⟨hH, hcH, hHf, hcHf, hHH, hcHH⟩ := D.H_bounds
  have h1 : ‖D.W * (D.Hcᴴ * D.fX) * ⁅D.S, D.Hc⁆ * D.T‖ ≤
      (1.787 * 3.3343 + 1.787 * (3.3343 + 2 * 1.5474) +
        2 * (1.787 + 4.4464) * (3.3343 + 2 * 1.5474)) * D.s ^ 2 :=
    D.four_block_le (D.Hcᴴ * D.fX) D.Hc hHf hcHf hH hcH (by norm_num) (by norm_num)
  have h2 : ‖D.W * ⁅D.S, D.Hcᴴ * D.Hc⁆ * D.T‖ ≤
      (1 * 10.319 + 1 * (10.319 + 2 * 2.3945) + 2 * (1 + 0) * (10.319 + 2 * 2.3945)) *
        D.s ^ 2 := by
    have h := D.four_block_le 1 (D.Hcᴴ * D.Hc) (l := 1) (l' := 0) TC.norm_one_le
      (le_of_eq (by rw [D.lie_P_one, norm_zero, zero_mul])) hHH hcHH le_rfl (by norm_num)
    rwa [Matrix.mul_one] at h
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, norm_one, Complex.norm_two]
  have hb2 : 0 ≤ D.b ^ 2 := sq_nonneg _
  have hsum : ‖D.W * (D.Hcᴴ * D.fX) * ⁅D.S, D.Hc⁆ * D.T +
        (1 / 2 : ℂ) • (D.W * ⁅D.S, D.Hcᴴ * D.Hc⁆ * D.T)‖ ≤
      ‖D.W * (D.Hcᴴ * D.fX) * ⁅D.S, D.Hc⁆ * D.T‖ +
        1 / 2 * ‖D.W * ⁅D.S, D.Hcᴴ * D.Hc⁆ * D.T‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hhalf]
  rw [D.Pio_mul_delta_mul_Pis, norm_smul, norm_neg, Complex.norm_of_nonneg hb2]
  have k1 : D.b ^ 2 * ‖D.W * (D.Hcᴴ * D.fX) * ⁅D.S, D.Hc⁆ * D.T +
        (1 / 2 : ℂ) • (D.W * ⁅D.S, D.Hcᴴ * D.Hc⁆ * D.T)‖ ≤
      D.b ^ 2 * (‖D.W * (D.Hcᴴ * D.fX) * ⁅D.S, D.Hc⁆ * D.T‖ +
        1 / 2 * ‖D.W * ⁅D.S, D.Hcᴴ * D.Hc⁆ * D.T‖) :=
    mul_le_mul_of_nonneg_left hsum hb2
  have k2 : D.b ^ 2 * ‖D.W * (D.Hcᴴ * D.fX) * ⁅D.S, D.Hc⁆ * D.T‖ ≤
      D.b ^ 2 * ((1.787 * 3.3343 + 1.787 * (3.3343 + 2 * 1.5474) +
        2 * (1.787 + 4.4464) * (3.3343 + 2 * 1.5474)) * D.s ^ 2) :=
    mul_le_mul_of_nonneg_left h1 hb2
  have k3 : D.b ^ 2 * ‖D.W * ⁅D.S, D.Hcᴴ * D.Hc⁆ * D.T‖ ≤
      D.b ^ 2 * ((1 * 10.319 + 1 * (10.319 + 2 * 2.3945) + 2 * (1 + 0) *
        (10.319 + 2 * 2.3945)) * D.s ^ 2) :=
    mul_le_mul_of_nonneg_left h2 hb2
  have k4 : 0 ≤ D.b ^ 2 * D.s ^ 2 := mul_nonneg hb2 (sq_nonneg _)
  linarith

/-! ### `δ = ‖M − V‖` (E13, E14) -/

/-- **E13** (paper: "`‖M − V‖ ≤ ‖E_B Z‖ + ‖E_B Δ‖ + ‖Z T_B‖ ‖Δ T_B‖`"), abstractly: for
isometries `Bs`, `Bo` (the prepared `B` program on the input and output sides), `V₀` with
`Bo V₀ = V Bs` and a Hermitian `Z`,
`‖Boᴴ (1 + Z)(V + Δ) Bs − V₀‖ ≤ ‖Boᴴ Z Bo‖ + ‖Boᴴ Δ Bs‖ + ‖Z Bo‖ ‖Δ Bs‖`.
Proof: `Boᴴ V Bs = V₀`, `Boᴴ Z V Bs = (Boᴴ Z Bo) V₀` with `‖V₀‖ ≤ 1`, and
`‖Boᴴ Z‖ = ‖Z Bo‖`. -/
theorem M_sub_V_abstract {𝒮₀ 𝒪₀ : Type*} [Fintype 𝒮₀] [DecidableEq 𝒮₀] [Fintype 𝒪₀]
    [DecidableEq 𝒪₀] (Bs : Matrix 𝒮 𝒮₀ ℂ) (Bo : Matrix 𝒪 𝒪₀ ℂ) (V₀ : Matrix 𝒪₀ 𝒮₀ ℂ)
    (Z : Matrix 𝒪 𝒪 ℂ) (hBs : Bsᴴ * Bs = 1) (hBo : Boᴴ * Bo = 1) (hV₀ : Bo * V₀ = D.V * Bs)
    (hZ : Z.IsHermitian) :
    ‖Boᴴ * (1 + Z) * (D.V + D.delta) * Bs - V₀‖ ≤
      ‖Boᴴ * Z * Bo‖ + ‖Boᴴ * D.delta * Bs‖ + ‖Z * Bo‖ * ‖D.delta * Bs‖ := by
  have hV : Boᴴ * D.V * Bs = V₀ := by
    rw [Matrix.mul_assoc, ← hV₀, ← Matrix.mul_assoc, hBo, Matrix.one_mul]
  have hZV : Boᴴ * Z * (D.V * Bs) = Boᴴ * Z * Bo * V₀ := by
    rw [← hV₀, Matrix.mul_assoc (Boᴴ * Z)]
  have hV₀n : ‖V₀‖ ≤ 1 := by
    rw [← TC.norm_isometry_mul hBo V₀, hV₀]
    calc ‖D.V * Bs‖ ≤ ‖D.V‖ * ‖Bs‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * 1 :=
          mul_le_mul D.norm_V_le (TC.norm_le_one_of_isometry hBs) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hBZ : ‖Boᴴ * Z‖ = ‖Z * Bo‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose (Boᴴ * Z), Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hZ.eq]
  have e1 : Boᴴ * (1 + Z) * (D.V + D.delta) * Bs =
      Boᴴ * D.V * Bs + Boᴴ * Z * (D.V * Bs) +
        (Boᴴ * D.delta * Bs + Boᴴ * Z * (D.delta * Bs)) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
    try abel
  have e2 : V₀ + Boᴴ * Z * Bo * V₀ + (Boᴴ * D.delta * Bs + Boᴴ * Z * (D.delta * Bs)) - V₀ =
      Boᴴ * Z * Bo * V₀ + Boᴴ * D.delta * Bs + Boᴴ * Z * (D.delta * Bs) := by
    abel
  rw [e1, hV, hZV, e2]
  have n1 : ‖Boᴴ * Z * Bo * V₀‖ ≤ ‖Boᴴ * Z * Bo‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hV₀n)
  have n3 : ‖Boᴴ * Z * (D.delta * Bs)‖ ≤ ‖Z * Bo‖ * ‖D.delta * Bs‖ := by
    rw [← hBZ]
    exact Matrix.l2_opNorm_mul _ _
  have t1 : ‖Boᴴ * Z * Bo * V₀ + Boᴴ * D.delta * Bs + Boᴴ * Z * (D.delta * Bs)‖ ≤
      ‖Boᴴ * Z * Bo * V₀ + Boᴴ * D.delta * Bs‖ + ‖Boᴴ * Z * (D.delta * Bs)‖ :=
    norm_add_le _ _
  have t2 : ‖Boᴴ * Z * Bo * V₀ + Boᴴ * D.delta * Bs‖ ≤
      ‖Boᴴ * Z * Bo * V₀‖ + ‖Boᴴ * D.delta * Bs‖ := norm_add_le _ _
  linarith

/-- **E12** for the program state (paper: "`‖ΔT_B‖ = ‖ΔΠ‖`"): `‖Δ Bs‖ ≤ 31.1 s² b` when
`Πs = Bs Bsᴴ` for an isometry `Bs`. -/
theorem norm_delta_mul_Bs_le {𝒮₀ : Type*} [Fintype 𝒮₀] [DecidableEq 𝒮₀]
    (Bs : Matrix 𝒮 𝒮₀ ℂ) (hBs : Bsᴴ * Bs = 1) (hPis : D.Pis = Bs * Bsᴴ) :
    ‖D.delta * Bs‖ ≤ 31.1 * D.s ^ 2 * D.b := by
  rw [UBDeltaBoundAux.norm_mul_isometry_eq hBs, ← hPis]
  exact D.norm_delta_Pi

/-- **E12** for the program state (paper: "`‖E_BΔ‖ = ‖ΠΔΠ‖`"): `‖Boᴴ Δ Bs‖ ≤ 125.6 s² b²` when
`Πs = Bs Bsᴴ` and `Πo = Bo Boᴴ` for isometries `Bs`, `Bo`. -/
theorem norm_Bo_delta_Bs_le {𝒮₀ 𝒪₀ : Type*} [Fintype 𝒮₀] [DecidableEq 𝒮₀] [Fintype 𝒪₀]
    [DecidableEq 𝒪₀] (Bs : Matrix 𝒮 𝒮₀ ℂ) (Bo : Matrix 𝒪 𝒪₀ ℂ) (hBs : Bsᴴ * Bs = 1)
    (hBo : Boᴴ * Bo = 1) (hPis : D.Pis = Bs * Bsᴴ) (hPio : D.Pio = Bo * Boᴴ) :
    ‖Boᴴ * D.delta * Bs‖ ≤ 125.6 * D.s ^ 2 * D.b ^ 2 := by
  rw [UBDeltaBoundAux.norm_compress_eq hBo hBs, ← hPio, ← hPis]
  exact D.norm_Pi_delta_Pi

/-- **E14** with general truncation bounds: if `‖Boᴴ Z Bo‖ ≤ zE` (`‖E_B Z‖`) and
`‖Z Bo‖ ≤ zT` (`‖Z T_B‖`), then for `M = Boᴴ (1 + Z) (W f(X) S p(X) T) Bs` (`eq:upper-M`),
`‖M − V₀‖ ≤ zE + 125.6 s² b² + zT · 31.1 s² b`. -/
theorem norm_M_sub_V_le_of {𝒮₀ 𝒪₀ : Type*} [Fintype 𝒮₀] [DecidableEq 𝒮₀] [Fintype 𝒪₀]
    [DecidableEq 𝒪₀] (Bs : Matrix 𝒮 𝒮₀ ℂ) (Bo : Matrix 𝒪 𝒪₀ ℂ) (V₀ : Matrix 𝒪₀ 𝒮₀ ℂ)
    (Z : Matrix 𝒪 𝒪 ℂ) (hBs : Bsᴴ * Bs = 1) (hBo : Boᴴ * Bo = 1) (hPis : D.Pis = Bs * Bsᴴ)
    (hPio : D.Pio = Bo * Boᴴ) (hV₀ : Bo * V₀ = D.V * Bs) (hZ : Z.IsHermitian) {zE zT : ℝ}
    (hZE : ‖Boᴴ * Z * Bo‖ ≤ zE) (hZT : ‖Z * Bo‖ ≤ zT) :
    ‖Boᴴ * (1 + Z) * (D.W * D.fX * D.S * D.pX * D.T) * Bs - V₀‖ ≤
      zE + 125.6 * D.s ^ 2 * D.b ^ 2 + zT * (31.1 * D.s ^ 2 * D.b) := by
  rw [← D.V_add_delta]
  have h0 := D.M_sub_V_abstract Bs Bo V₀ Z hBs hBo hV₀ hZ
  have h1 := D.norm_Bo_delta_Bs_le Bs Bo hBs hBo hPis hPio
  have h2 := D.norm_delta_mul_Bs_le Bs hBs hPis
  have h3 : ‖Z * Bo‖ * ‖D.delta * Bs‖ ≤ zT * (31.1 * D.s ^ 2 * D.b) :=
    mul_le_mul hZT h2 (norm_nonneg _) ((norm_nonneg _).trans hZT)
  linarith

/-- **E14, the headline bound** `δ = ‖M − V‖ ≤ 3770 a_A a_B²` (paper: "Since `a_B ≤ a_A`,
`‖M − V‖ ≤ ‖E_B Z‖ + ‖E_B Δ‖ + ‖Z T_B‖ ‖Δ T_B‖ = O(a_A a_B²)`"): with `‖E_B Z‖ ≤ 1778 b³`,
`‖Z T_B‖ ≤ 60 b` (`UBCentered`) and `b ≤ s²`,
`δ ≤ 1778 b³ + 125.6 s² b² + 60 · 31.1 s² b² ≤ 3769.6 s² b² ≤ 3770 s² b²`. -/
theorem norm_M_sub_V_le {𝒮₀ 𝒪₀ : Type*} [Fintype 𝒮₀] [DecidableEq 𝒮₀] [Fintype 𝒪₀]
    [DecidableEq 𝒪₀] (Bs : Matrix 𝒮 𝒮₀ ℂ) (Bo : Matrix 𝒪 𝒪₀ ℂ) (V₀ : Matrix 𝒪₀ 𝒮₀ ℂ)
    (Z : Matrix 𝒪 𝒪 ℂ) (hBs : Bsᴴ * Bs = 1) (hBo : Boᴴ * Bo = 1) (hPis : D.Pis = Bs * Bsᴴ)
    (hPio : D.Pio = Bo * Boᴴ) (hV₀ : Bo * V₀ = D.V * Bs) (hZ : Z.IsHermitian)
    (hZE : ‖Boᴴ * Z * Bo‖ ≤ 1778 * D.b ^ 3) (hZT : ‖Z * Bo‖ ≤ 60 * D.b)
    (hbs : D.b ≤ D.s ^ 2) :
    ‖Boᴴ * (1 + Z) * (D.W * D.fX * D.S * D.pX * D.T) * Bs - V₀‖ ≤
      3770 * D.s ^ 2 * D.b ^ 2 := by
  refine (D.norm_M_sub_V_le_of Bs Bo V₀ Z hBs hBo hPis hPio hV₀ hZ hZE hZT).trans ?_
  have h3 : D.b ^ 3 ≤ D.s ^ 2 * D.b ^ 2 := by
    calc D.b ^ 3 = D.b * D.b ^ 2 := by ring
      _ ≤ D.s ^ 2 * D.b ^ 2 := mul_le_mul_of_nonneg_right hbs (sq_nonneg _)
  have h4 : 0 ≤ D.s ^ 2 * D.b ^ 2 := by positivity
  nlinarith [h3, h4]

end TwoProg

end

end Indefinite.UB
