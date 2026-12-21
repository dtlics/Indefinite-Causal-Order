import Indefinite.TCOpNorm
import Indefinite.TCFunCalc

/-!
# The two-program algebra of the three-batch circuit (`UBTwoProgram`)

Paper: Section 4 (`ports.tex`, proof of Theorem 5).
* §"Splitting the correction across the calls to `B`": the known decoder `U = U_A` replaces `V`
  and `K` becomes `X = U†DU`; the first `A` batch `T` leaves the target free, the last one encodes
  it by `J = √G_A T`; `S = JT†`, `W = Λ_A†U`; "if `S` commuted with `p(X)`, the corrections would
  cancel and `W f(X)p(X)ST = WJ = V`", so with `Y = p(X) − I`,
  `Δ := W f(X) S p(X) T − V = W f(X) [S, Y] T` (S10).
* §"Why the errors multiply": `Π` commutes with the `A` maps `W, S, T`; `ΠXΠ = 0`; compressing
  `2Y + Y² = X` gives `ΠYΠ = −½ΠY²Π`; with `H = YΠ/a_B`, `ΠH = −a_B H†H/2`,
  `Π(f − I) = −a_B H†f` and `Πf[S,H] = [S,ΠH] + Π(f − I)[S,H]`, which give `eq:finite`:
  `ΔΠ = a_B W f[S,H]T` and `ΠΔΠ = −a_B² W(H†f[S,H] + [S,H†H]/2)T` (E1–E5). "By symmetry
  `J†T = γI`, so `PSP = γP`", and `S = γP + SQ` (E6, E10).

Appendix G (`decoder.tex`): §"Comparing the two programs" (`app:two-programs`: the product
`S = J₂T₁†` in the projected inner product) and §"The two operators in the commutator bound"
(`app:crossing-final`: `ΠXΠ = 0`, `XΠ = U†(DΠ)U`, `f = (I + Y)⁻¹`, `H = (2I + Y)⁻¹XΠ/a_B`,
`(2 − 2‖Y‖)‖[P,Y]‖ ≤ ‖[P,X]‖` from `X = 2Y + Y²`).

Plan: Tier C outline Part 5.5, row `UBTwoProgram` ("two-program algebra");
upper-bound outline Part 5.2, module 20, and Part 2.8 (S10, E1–E8 and the algebra behind
E10, F1, F3). Consumer: `UBDeltaBound` (the norm calculus E9–E12, F1–F4 and `‖M − V‖`,
E13–E14); through it `UBTwoProgInst` builds the concrete instance (`twoProgOf`).

## The abstract layer

No register layout appears here, only operator identities. There are three finite types:
`𝒮` (the input space: target ⊗ `B` registers), `𝒦` (target ⊗ `A` program ⊗ `B` registers) and
`𝒪` (target ⊗ selected `A` environment ⊗ `B` registers). A `TwoProg 𝒮 𝒦 𝒪` bundles the
operators `T, J, W, V, X`, the projections `Π` onto the prepared `B` program on the three spaces
(`Pik`, `Pis`, `Pio`) and the scalars `γ, s, b, κ`, with exactly the facts that Lemma 11
(`UBCrossing`) and the centring estimates (`UBCentered`) provide; in the instance `s = √a_A`,
`b = a_B` and `κ = 2.8868 ≥ 5/√3`.

## Conventions

* Norms are the L2 operator norms of `TCOpNorm`; `⁅A, B⁆ = A * B - B * A` (`Ring.lie_def`).
* Derived operators (all functions of `X` through `cfc`, with `p = TC.pf`, `f = TC.ff`):
  `P = J Jᴴ`, `Q = 1 − P`, `S = J Tᴴ`, `pX = p(X)`, `fX = f(X)`, `Yc = p(X) − 1` (the paper's
  `Y`), `R2 = 1/(1 + p(X)) = (2 + Y)⁻¹`, `Hc = b⁻¹ • (Y Π)` (the paper's `H`) and
  `delta = W f(X) S p(X) T − V` (the paper's `Δ`).
* Deviations from the plan's pseudocode (none changes a statement's content):
  - `Π` cannot start a Lean identifier, so `Πk, Πs, Πo` are `Pik, Pis, Pio`, and the fields
    `hΠXΠ, hXΠn, hXΠc` are `hPiXPi, hXPin, hXPic`;
  - `hb : 0 < b` instead of `0 ≤ b` (in the instance `b = d²/N > 0`), so that `b • Hc = Y Π`;
  - added fields: `hκ : 0 ≤ κ ∧ κ ≤ 2.8868` (the "safe rational bound" of §2.8, step 4, used by
    the numerical bounds of `UBDeltaBound`) and `hPis` (`Πs` Hermitian, needed for
    `Tᴴ Πk = Πs Tᴴ`, hence `S Π = Π S`, E1);
  - `hXc` uses the bracket: `‖⁅J Jᴴ, X⁆‖ ≤ s / 2`;
  - `delta_eq` is stated for `delta` (by definition the plan's `W * fX * S * pX * T - V`);
    `delta_Pi` and `Pi_delta_Pi` are verbatim, and `delta_mul_Pis`, `Pio_mul_delta_mul_Pis`
    restate them with `delta` and with the right side of E5b distributed into the two
    four-block terms `W L ⁅S, K⁆ T` (the forms `UBDeltaBound` uses).

## Contents

* `TwoProg`; the derived operators `P`, `Q`, `S`, `pX`, `fX`, `Yc`, `R2`, `Hc`, `delta`;
* projections and isometries: `P_isHermitian`, `P_mul_J`, `P_mul_P`, `Q_isHermitian`, `P_add_Q`,
  `P_mul_Q`, `Q_mul_P`, `Q_mul_Q`, `norm_P_le`, `norm_Q_le`, `norm_T_le`, `norm_J_le`, and the
  fields in the derived notation `norm_Q_mul_T_le`, `norm_W_mul_Q_le`, `norm_lie_P_X_le`,
  `norm_lie_P_X_mul_Pik_le`;
* the change of batches (E1, E6, E7, E10): `P_mul_S`, `conjTranspose_T_mul_J`, `S_split`,
  `norm_S_le`, `norm_S_mul_Q`, `norm_S_mul_Q_le`, `conjTranspose_T_mul_Pik`, `S_mul_Pik`,
  `lie_S_eq`, `P_mul_lie_S_mul_P`, `P_mul_mul_Q`, `Q_mul_mul_P`;
* functions of `X` (E2, E8, F1, F3): `spectrum_X_subset`, `pX_isHermitian`, `fX_isHermitian`,
  `Yc_isHermitian`, `R2_isHermitian`, `commute_Yc_fX`, `pX_eq_one_add_Yc`, `fX_mul_pX`,
  `fX_mul_one_add_Yc`, `R2_mul_one_add_pX`, `fX_sub_one`, `lie_fX`, `lie_R2`, `one_add_Yc_sq`,
  `X_eq_Yc`, `Yc_eq_R2_X`, `Pi_Yc_Pi`;
* the operator `H` (E4, E5, E8): `b_smul_Hc`, `Hc_eq_R2`, `conjTranspose_Yc_mul_Pik`,
  `lie_S_Yc_mul_Pik`, `Pik_mul_Hc`, `Pik_mul_fX_sub_one`, `Pik_mul_fX_mul_lie`;
* `Δ` (S10, E5): `V_add_delta`, `delta_eq`, `delta_Pi`, `Pi_delta_Pi`, `delta_mul_Pis`,
  `Pio_mul_delta_mul_Pis`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Indefinite.UB

noncomputable section

/-- **The two-program data** (upper-bound outline §2.8; paper Section 4 and Appendix G).
`𝒮` is the input space (target ⊗ `B` registers), `𝒦` the space of the `A` program (target ⊗
`A` program ⊗ `B` registers), `𝒪` the output space (target ⊗ selected `A` environment ⊗ `B`
registers). The fields are the facts that Lemma 11 (i)–(iv) and the centring estimates give in
the instance (`UBTwoProgInst`): `s = √a_A`, `b = a_B`, `κ = 2.8868`. -/
structure TwoProg (𝒮 𝒦 𝒪 : Type*) [Fintype 𝒮] [DecidableEq 𝒮] [Fintype 𝒦] [DecidableEq 𝒦]
    [Fintype 𝒪] [DecidableEq 𝒪] where
  /-- The first `A` program with its calls, `T = T_A ⊗ 1_B : 𝒮 → 𝒦`. -/
  T : Matrix 𝒦 𝒮 ℂ
  /-- The encoding second `A` program, `J = √G_A T_A ⊗ 1_B : 𝒮 → 𝒦`. -/
  J : Matrix 𝒦 𝒮 ℂ
  /-- `W = Λ_Aᴴ U_A^ℰ ⊗ 1_B : 𝒦 → 𝒪`. -/
  W : Matrix 𝒪 𝒦 ℂ
  /-- The Stinespring isometry `V = V_A ⊗ 1_B : 𝒮 → 𝒪`. -/
  V : Matrix 𝒪 𝒮 ℂ
  /-- The middle correction `X = U_A^ℰᴴ (D ⊗ 1) U_A^ℰ` on `𝒦`. -/
  X : Matrix 𝒦 𝒦 ℂ
  /-- `Π` on `𝒦`: the projection onto the prepared `B` program (`1 ⊗ |β⟩⟨β|`). -/
  Pik : Matrix 𝒦 𝒦 ℂ
  /-- `Π` on `𝒮`. -/
  Pis : Matrix 𝒮 𝒮 ℂ
  /-- `Π` on `𝒪`. -/
  Pio : Matrix 𝒪 𝒪 ℂ
  /-- The overlap of the two programs: `Jᴴ T = γ · 1` (Lemma 11 (i)). -/
  γ : ℝ
  /-- The crossing scale (`√a_A` in the instance). -/
  s : ℝ
  /-- The `B` scale (`a_B` in the instance). -/
  b : ℝ
  /-- The constant in `‖X Π‖ ≤ κ b` (`κ = 2.8868 ≥ 5/√3` in the instance, UB §2.7.12). -/
  κ : ℝ
  /-- `T` is an isometry. -/
  hT : Tᴴ * T = 1
  /-- `J` is an isometry. -/
  hJ : Jᴴ * J = 1
  /-- Lemma 11 (i): `Jᴴ T = γ · 1`. -/
  hJT : Jᴴ * T = (γ : ℂ) • 1
  /-- Lemma 11 (i): `0 ≤ γ ≤ 1`. -/
  hγ : 0 ≤ γ ∧ γ ≤ 1
  /-- The lower route is exact: `W J = Λᴴ U J = Λᴴ Λ V = V`. -/
  hWJ : W * J = V
  /-- `W` is a contraction. -/
  hW : ‖W‖ ≤ 1
  /-- Lemma 11 (ii): `‖Q T‖ ≤ s`. -/
  hQT : ‖(1 - J * Jᴴ) * T‖ ≤ s
  /-- Lemma 11 (iii): `‖W Q‖ ≤ s`. -/
  hWQ : ‖W * (1 - J * Jᴴ)‖ ≤ s
  /-- `0 ≤ s ≤ 1` (`a_A ≤ 1` since `m ≥ d²`). -/
  hs : 0 ≤ s ∧ s ≤ 1
  /-- `X` is Hermitian. -/
  hXh : X.IsHermitian
  /-- `‖X‖ ≤ ‖D‖ ≤ 1/4`. -/
  hXn : ‖X‖ ≤ 1 / 4
  /-- Lemma 11 (iv) for `F = D`: `‖[P, X]‖ ≤ 2 · s · (1/4)`. -/
  hXc : ‖⁅J * Jᴴ, X⁆‖ ≤ s / 2
  /-- `Π X Π = 0` (`E_B D = 0`). -/
  hPiXPi : Pik * X * Pik = 0
  /-- `‖X Π‖ = ‖D Π‖ = ‖D T_B‖ ≤ κ b`. -/
  hXPin : ‖X * Pik‖ ≤ κ * b
  /-- Lemma 11 (iv) for `F = D Π`: `‖[P, X Π]‖ ≤ 2 s κ b`. -/
  hXPic : ‖⁅J * Jᴴ, X * Pik⁆‖ ≤ 2 * s * κ * b
  /-- `b > 0`. -/
  hb : 0 < b
  /-- `0 ≤ κ ≤ 2.8868`. -/
  hκ : 0 ≤ κ ∧ κ ≤ 2.8868
  /-- `Πk` is Hermitian. -/
  hPik : Pik.IsHermitian
  /-- `Πk` is idempotent. -/
  hPik2 : Pik * Pik = Pik
  /-- `Πs` is Hermitian. -/
  hPis : Pis.IsHermitian
  /-- `Π` commutes with the `A` maps: `T Πs = Πk T`. -/
  hTPi : T * Pis = Pik * T
  /-- `J Πs = Πk J`. -/
  hJPi : J * Pis = Pik * J
  /-- `W Πk = Πo W`. -/
  hWPi : W * Pik = Pio * W

namespace UBTwoProgramAux

/-- Halving in a complex vector space: `A + A + B = 0` gives `A = −½ B`. -/
theorem half_aux {M : Type*} [AddCommGroup M] [Module ℂ M] (A B : M) (h : A + A + B = 0) :
    A = -(1 / 2 : ℂ) • B := by
  have hB : B = -(A + A) := eq_neg_of_add_eq_zero_right h
  rw [hB, smul_neg, neg_smul, neg_neg, ← two_smul ℂ A, smul_smul,
    show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]

/-- The scalar bookkeeping of E5b: `b (−(b/2) A − b B) = −b² (B + ½ A)`. -/
theorem comb_aux {M : Type*} [AddCommGroup M] [Module ℂ M] (b : ℝ) (A B : M) :
    (b : ℂ) • (-((b / 2 : ℝ) : ℂ) • A + -((b : ℂ) • B)) =
      -((b ^ 2 : ℝ) : ℂ) • (B + (1 / 2 : ℂ) • A) := by
  simp only [smul_add, smul_neg, smul_smul]
  have c1 : (b : ℂ) * -((b / 2 : ℝ) : ℂ) = -((b ^ 2 : ℝ) : ℂ) * (1 / 2 : ℂ) := by
    push_cast
    ring
  have c2 : (b : ℂ) * (b : ℂ) = ((b ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [c1, c2, neg_smul ((b ^ 2 : ℝ) : ℂ) B, add_comm]

/-- The bracket is linear in its second argument: `[A, c K] = c [A, K]`. -/
theorem lie_smul_aux {n : Type*} [Fintype n] [DecidableEq n] (A K : Matrix n n ℂ) (c : ℂ) :
    ⁅A, c • K⁆ = c • ⁅A, K⁆ := by
  simp only [Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

end UBTwoProgramAux

namespace TwoProg

variable {𝒮 𝒦 𝒪 : Type*} [Fintype 𝒮] [DecidableEq 𝒮] [Fintype 𝒦] [DecidableEq 𝒦]
  [Fintype 𝒪] [DecidableEq 𝒪] (D : TwoProg 𝒮 𝒦 𝒪)

/-! ### Derived operators -/

/-- `P = J Jᴴ`, the projection onto the encoded inputs. -/
def P : Matrix 𝒦 𝒦 ℂ := D.J * D.Jᴴ

/-- `Q = 1 − P`. -/
def Q : Matrix 𝒦 𝒦 ℂ := 1 - D.P

/-- `S = J Tᴴ`, the change of batches. -/
def S : Matrix 𝒦 𝒦 ℂ := D.J * D.Tᴴ

/-- `p(X) = √(1 + X)`. -/
def pX : Matrix 𝒦 𝒦 ℂ := cfc TC.pf D.X

/-- `f(X) = 1 / p(X)`. -/
def fX : Matrix 𝒦 𝒦 ℂ := cfc TC.ff D.X

/-- `Y = p(X) − 1` (the paper's `Y`). -/
def Yc : Matrix 𝒦 𝒦 ℂ := cfc (fun x => TC.pf x - 1) D.X

/-- `R₂ = 1 / (1 + p(X)) = (2 + Y)⁻¹`. -/
def R2 : Matrix 𝒦 𝒦 ℂ := cfc (fun x => 1 / (1 + TC.pf x)) D.X

/-- `H = Y Π / b` (the paper's `H = YΠ/a_B`). -/
def Hc : Matrix 𝒦 𝒦 ℂ := (D.b : ℂ)⁻¹ • (D.Yc * D.Pik)

/-- `Δ = W f(X) S p(X) T − V`. -/
def delta : Matrix 𝒪 𝒮 ℂ := D.W * D.fX * D.S * D.pX * D.T - D.V

/-! ### The projections `P`, `Q` and the isometries -/

theorem P_isHermitian : D.P.IsHermitian :=
  Matrix.isHermitian_mul_conjTranspose_self D.J

theorem P_mul_J : D.P * D.J = D.J := by
  rw [P, Matrix.mul_assoc, D.hJ, Matrix.mul_one]

theorem P_mul_P : D.P * D.P = D.P := by
  rw [P, Matrix.mul_assoc, ← Matrix.mul_assoc D.Jᴴ, D.hJ, Matrix.one_mul]

theorem Q_isHermitian : D.Q.IsHermitian :=
  Matrix.isHermitian_one.sub D.P_isHermitian

theorem P_add_Q : D.P + D.Q = 1 :=
  add_sub_cancel D.P 1

theorem P_mul_Q : D.P * D.Q = 0 := by
  rw [Q, Matrix.mul_sub, Matrix.mul_one, D.P_mul_P, sub_self]

theorem Q_mul_P : D.Q * D.P = 0 := by
  rw [Q, Matrix.sub_mul, Matrix.one_mul, D.P_mul_P, sub_self]

theorem Q_mul_Q : D.Q * D.Q = D.Q := by
  rw [Q, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, D.P_mul_P,
    sub_self D.P, sub_zero]

theorem norm_P_le : ‖D.P‖ ≤ 1 :=
  TC.norm_le_one_of_isProj D.P_isHermitian D.P_mul_P

theorem norm_Q_le : ‖D.Q‖ ≤ 1 :=
  TC.norm_le_one_of_isProj D.Q_isHermitian D.Q_mul_Q

theorem norm_T_le : ‖D.T‖ ≤ 1 :=
  TC.norm_le_one_of_isometry D.hT

theorem norm_J_le : ‖D.J‖ ≤ 1 :=
  TC.norm_le_one_of_isometry D.hJ

/-- Lemma 11 (ii) in the derived notation. -/
theorem norm_Q_mul_T_le : ‖D.Q * D.T‖ ≤ D.s :=
  D.hQT

/-- Lemma 11 (iii) in the derived notation. -/
theorem norm_W_mul_Q_le : ‖D.W * D.Q‖ ≤ D.s :=
  D.hWQ

/-- Lemma 11 (iv) for `D`, in the derived notation. -/
theorem norm_lie_P_X_le : ‖⁅D.P, D.X⁆‖ ≤ D.s / 2 :=
  D.hXc

/-- Lemma 11 (iv) for `D Π`, in the derived notation. -/
theorem norm_lie_P_X_mul_Pik_le : ‖⁅D.P, D.X * D.Pik⁆‖ ≤ 2 * D.s * D.κ * D.b :=
  D.hXPic

/-! ### The change of batches (E1, E6, E7, E10) -/

/-- `P S = S`. -/
theorem P_mul_S : D.P * D.S = D.S := by
  rw [S, ← Matrix.mul_assoc, D.P_mul_J]

/-- `Tᴴ J = γ · 1` (adjoint of Lemma 11 (i); `γ` is real). -/
theorem conjTranspose_T_mul_J : D.Tᴴ * D.J = (D.γ : ℂ) • 1 := by
  have hγ : star (D.γ : ℂ) = D.γ := Complex.conj_ofReal D.γ
  have h := congrArg Matrix.conjTranspose D.hJT
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hγ] at h
  exact h

/-- **E6** (paper: "by symmetry `J†T = γI`, so `PSP = γP`"): `S P = γ P` and `S = γ P + S Q`. -/
theorem S_split : D.S * D.P = (D.γ : ℂ) • D.P ∧ D.S = (D.γ : ℂ) • D.P + D.S * D.Q := by
  have h1 : D.S * D.P = (D.γ : ℂ) • D.P := by
    rw [S, P, Matrix.mul_assoc, ← Matrix.mul_assoc D.Tᴴ, D.conjTranspose_T_mul_J,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  refine ⟨h1, ?_⟩
  rw [← h1, ← Matrix.mul_add, D.P_add_Q, Matrix.mul_one]

/-- `‖S‖ ≤ 1`. -/
theorem norm_S_le : ‖D.S‖ ≤ 1 := by
  rw [S, TC.norm_isometry_mul D.hJ, Matrix.l2_opNorm_conjTranspose]
  exact D.norm_T_le

/-- **E7**: `‖S Q‖ = ‖Q T‖`. -/
theorem norm_S_mul_Q : ‖D.S * D.Q‖ = ‖D.Q * D.T‖ := by
  rw [S, Matrix.mul_assoc, TC.norm_isometry_mul D.hJ, ← Matrix.l2_opNorm_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, D.Q_isHermitian.eq]

/-- **E7**: `‖S Q‖ ≤ s`. -/
theorem norm_S_mul_Q_le : ‖D.S * D.Q‖ ≤ D.s := by
  rw [D.norm_S_mul_Q]
  exact D.hQT

/-- `Tᴴ Πk = Πs Tᴴ` (the adjoint of `T Πs = Πk T`). -/
theorem conjTranspose_T_mul_Pik : D.Tᴴ * D.Pik = D.Pis * D.Tᴴ := by
  have h := congrArg Matrix.conjTranspose D.hTPi
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, D.hPis.eq, D.hPik.eq] at h
  exact h.symm

/-- **E1**: `S Π = Π S`. -/
theorem S_mul_Pik : D.S * D.Pik = D.Pik * D.S := by
  rw [S, Matrix.mul_assoc, D.conjTranspose_T_mul_Pik, ← Matrix.mul_assoc, D.hJPi,
    Matrix.mul_assoc]

/-- **E10**, first part: `[S, K] = γ [P, K] + (S Q K − K S Q)`. -/
theorem lie_S_eq (K : Matrix 𝒦 𝒦 ℂ) :
    ⁅D.S, K⁆ = (D.γ : ℂ) • ⁅D.P, K⁆ + (D.S * D.Q * K - K * (D.S * D.Q)) := by
  have h := D.S_split.2
  simp only [Ring.lie_def]
  conv_lhs => rw [h]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  abel

/-- **E10**, second part: `P [S, K] P = S Q (Q K P)` (paper: `‖P[S,K]P‖ = ‖PSQKP‖`). -/
theorem P_mul_lie_S_mul_P (K : Matrix 𝒦 𝒦 ℂ) :
    D.P * ⁅D.S, K⁆ * D.P = D.S * D.Q * (D.Q * K * D.P) := by
  calc D.P * ⁅D.S, K⁆ * D.P = D.P * D.S * K * D.P - D.P * K * (D.S * D.P) := by
        rw [Ring.lie_def]; noncomm_ring
    _ = D.S * K * D.P - (D.γ : ℂ) • (D.P * K * D.P) := by
        rw [D.P_mul_S, D.S_split.1, Matrix.mul_smul]
    _ = D.S * K * D.P - D.S * D.P * K * D.P := by
        rw [D.S_split.1, Matrix.smul_mul, Matrix.smul_mul]
    _ = D.S * (D.Q * D.Q) * K * D.P := by
        rw [D.Q_mul_Q, Q]; noncomm_ring
    _ = D.S * D.Q * (D.Q * K * D.P) := by
        noncomm_ring

/-- Off-diagonal blocks through the commutator: `P L Q = P [P, L] Q`. -/
theorem P_mul_mul_Q (L : Matrix 𝒦 𝒦 ℂ) : D.P * L * D.Q = D.P * ⁅D.P, L⁆ * D.Q := by
  calc D.P * L * D.Q = D.P * D.P * L * D.Q - D.P * L * (D.P * D.Q) := by
        rw [D.P_mul_P, D.P_mul_Q]; simp
    _ = D.P * ⁅D.P, L⁆ * D.Q := by
        rw [Ring.lie_def]; noncomm_ring

/-- Off-diagonal blocks through the commutator: `Q K P = −Q [P, K] P`. -/
theorem Q_mul_mul_P (K : Matrix 𝒦 𝒦 ℂ) : D.Q * K * D.P = -(D.Q * ⁅D.P, K⁆ * D.P) := by
  calc D.Q * K * D.P = D.Q * K * (D.P * D.P) - D.Q * D.P * K * D.P := by
        rw [D.Q_mul_P, D.P_mul_P]; simp
    _ = -(D.Q * ⁅D.P, K⁆ * D.P) := by
        rw [Ring.lie_def]; noncomm_ring

/-! ### Functions of `X` (E2, E8, F1, F3) -/

/-- `spec X ⊆ [−1/4, 1/4]` (from `‖X‖ ≤ 1/4`). -/
theorem spectrum_X_subset : spectrum ℝ D.X ⊆ Set.Icc (-(1 / 4)) (1 / 4) :=
  TC.spectrum_subset_Icc D.hXh D.hXn

theorem pX_isHermitian : D.pX.IsHermitian :=
  TC.cfc_isHermitian _ _

theorem fX_isHermitian : D.fX.IsHermitian :=
  TC.cfc_isHermitian _ _

theorem Yc_isHermitian : D.Yc.IsHermitian :=
  TC.cfc_isHermitian _ _

theorem R2_isHermitian : D.R2.IsHermitian :=
  TC.cfc_isHermitian _ _

theorem commute_Yc_fX : Commute D.Yc D.fX :=
  cfc_commute_cfc _ _ D.X

/-- `p(X) = 1 + Y`. -/
theorem pX_eq_one_add_Yc : D.pX = 1 + D.Yc := by
  have h : cfc TC.pf D.X - cfc (fun _ : ℝ => (1 : ℝ)) D.X = cfc (fun x => TC.pf x - 1) D.X :=
    TC.cfc_sub_cfc TC.pf (fun _ : ℝ => (1 : ℝ)) D.X
  rw [pX, Yc, ← h, TC.cfc_const_eq D.hXh, Complex.ofReal_one, one_smul, add_sub_cancel]

/-- `f(X) p(X) = 1` (`spec X ⊆ [−1/4, 1/4]` keeps `p > 0`). -/
theorem fX_mul_pX : D.fX * D.pX = 1 := by
  have h : cfc (fun x => TC.ff x * TC.pf x) D.X = cfc (fun _ : ℝ => (1 : ℝ)) D.X :=
    cfc_congr fun x hx => TC.ff_mul_pf (by linarith [(D.spectrum_X_subset hx).1])
  rw [fX, pX, TC.cfc_mul_cfc, h, TC.cfc_const_eq D.hXh, Complex.ofReal_one, one_smul]

/-- **F4**: `f (1 + Y) = 1`, i.e. `f = (1 + Y)⁻¹`. -/
theorem fX_mul_one_add_Yc : D.fX * (1 + D.Yc) = 1 := by
  rw [← D.pX_eq_one_add_Yc]
  exact D.fX_mul_pX

/-- **F4**: `R₂ (1 + p(X)) = 1`, i.e. `R₂ = (2 + Y)⁻¹`. -/
theorem R2_mul_one_add_pX : D.R2 * (1 + D.pX) = 1 := by
  have h0 : (1 : Matrix 𝒦 𝒦 ℂ) = cfc (fun _ : ℝ => (1 : ℝ)) D.X := by
    rw [TC.cfc_const_eq D.hXh, Complex.ofReal_one, one_smul]
  have h1 : cfc (fun _ : ℝ => (1 : ℝ)) D.X + cfc TC.pf D.X = cfc (fun x => 1 + TC.pf x) D.X :=
    TC.cfc_add_cfc _ _ D.X
  have h2 : cfc (fun x => 1 / (1 + TC.pf x)) D.X * cfc (fun x => 1 + TC.pf x) D.X =
      cfc (fun _ : ℝ => (1 : ℝ)) D.X := by
    rw [TC.cfc_mul_cfc]
    exact cfc_congr fun x _ =>
      one_div_mul_cancel (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg (1 + x))).ne'
  rw [R2, pX, h0, h1, h2]

/-- **E4**, step 3: `f − 1 = −Y f`. -/
theorem fX_sub_one : D.fX - 1 = -(D.Yc * D.fX) := by
  have h : D.fX + D.fX * D.Yc = 1 := by
    rw [← D.fX_mul_one_add_Yc, Matrix.mul_add, Matrix.mul_one]
  rw [D.commute_Yc_fX.eq, ← h]
  abel

/-- **F1**: `[K, f] = −f [K, Y] f` (so `‖[P, f]‖ ≤ ‖f‖² ‖[P, Y]‖`). -/
theorem lie_fX (K : Matrix 𝒦 𝒦 ℂ) : ⁅K, D.fX⁆ = -(D.fX * ⁅K, D.Yc⁆ * D.fX) := by
  have hl : ⁅K, 1 + D.Yc⁆ = ⁅K, D.Yc⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [TC.lie_eq_of_mul_eq_one K D.fX_mul_one_add_Yc, hl]

/-- **F1**: `[K, R₂] = −R₂ [K, Y] R₂` (so `‖[P, R₂]‖ ≤ ‖R₂‖² ‖[P, Y]‖`). -/
theorem lie_R2 (K : Matrix 𝒦 𝒦 ℂ) : ⁅K, D.R2⁆ = -(D.R2 * ⁅K, D.Yc⁆ * D.R2) := by
  have hl : ⁅K, 1 + D.pX⁆ = ⁅K, D.Yc⁆ := by
    rw [D.pX_eq_one_add_Yc]
    simp only [Ring.lie_def]
    noncomm_ring
  rw [TC.lie_eq_of_mul_eq_one K D.R2_mul_one_add_pX, hl]

/-- **E2**: `(1 + Y)² = 1 + X` (`p(x)² = 1 + x` on `spec X ⊆ [−1/4, 1/4]`). With
`TC.norm_lie_le_of_sq_eq` this gives F3: `(2 − 2‖Y‖) ‖[P, Y]‖ ≤ ‖[P, X]‖`. -/
theorem one_add_Yc_sq : (1 + D.Yc) ^ 2 = 1 + D.X := by
  have h1 : cfc (fun x => TC.pf x * TC.pf x) D.X = cfc (fun x : ℝ => 1 + x) D.X :=
    cfc_congr fun x hx => TC.pf_mul_self (by linarith [(D.spectrum_X_subset hx).1])
  have h2 : cfc (fun x : ℝ => 1 + x) D.X = 1 + D.X := by
    rw [← TC.cfc_add_cfc, TC.cfc_const_eq D.hXh, TC.cfc_id_eq D.hXh, Complex.ofReal_one,
      one_smul]
  rw [← D.pX_eq_one_add_Yc, sq, pX, TC.cfc_mul_cfc]
  exact h1.trans h2

/-- **E2**: `X = 2Y + Y²`. -/
theorem X_eq_Yc : D.X = D.Yc + D.Yc + D.Yc * D.Yc := by
  have h := D.one_add_Yc_sq
  have e : (1 + D.Yc) ^ 2 = 1 + (D.Yc + D.Yc + D.Yc * D.Yc) := by noncomm_ring
  rw [e] at h
  exact (add_left_cancel h).symm

/-- **E8**: `Y = R₂ X` (`p(x) − 1 = x / (1 + p(x))`). -/
theorem Yc_eq_R2_X : D.Yc = D.R2 * D.X := by
  have key : ∀ x ∈ spectrum ℝ D.X, TC.pf x - 1 = 1 / (1 + TC.pf x) * x := by
    intro x hx
    have hx1 : -1 ≤ x := by linarith [(D.spectrum_X_subset hx).1]
    have hp := TC.pf_mul_self hx1
    have hpos : 0 < 1 + TC.pf x := add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)
    have e : (1 + TC.pf x) * (TC.pf x - 1) = x := by linear_combination hp
    calc TC.pf x - 1 = 1 / (1 + TC.pf x) * ((1 + TC.pf x) * (TC.pf x - 1)) := by
          rw [← mul_assoc, one_div_mul_cancel hpos.ne', one_mul]
      _ = 1 / (1 + TC.pf x) * x := by rw [e]
  calc D.Yc = cfc (fun x => 1 / (1 + TC.pf x) * x) D.X := by
        rw [Yc]
        exact cfc_congr key
    _ = D.R2 * cfc (fun x : ℝ => x) D.X := by rw [R2, TC.cfc_mul_cfc]
    _ = D.R2 * D.X := by rw [TC.cfc_id_eq D.hXh]

/-- **E2** (paper: "compress `2Y + Y² = X` to the prepared state"): `Π Y Π = −½ (YΠ)ᴴ (YΠ)`. -/
theorem Pi_Yc_Pi :
    D.Pik * D.Yc * D.Pik = -(1 / 2 : ℂ) • ((D.Yc * D.Pik)ᴴ * (D.Yc * D.Pik)) := by
  have hadj : (D.Yc * D.Pik)ᴴ = D.Pik * D.Yc := by
    rw [Matrix.conjTranspose_mul, D.hPik.eq, D.Yc_isHermitian.eq]
  have h0 : D.Pik * D.Yc * D.Pik + D.Pik * D.Yc * D.Pik + D.Pik * D.Yc * (D.Yc * D.Pik) = 0 := by
    have h := D.hPiXPi
    rw [D.X_eq_Yc] at h
    rw [← h]
    noncomm_ring
  rw [hadj]
  exact UBTwoProgramAux.half_aux _ _ h0

/-! ### The operator `H` (E4, E5, E8) -/

/-- `b H = Y Π`. -/
theorem b_smul_Hc : (D.b : ℂ) • D.Hc = D.Yc * D.Pik := by
  rw [Hc, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 D.hb.ne'), one_smul]

/-- **E8**: `H = R₂ (X Π) / b` (paper: `H = (2I + Y)⁻¹ X Π / a_B`). -/
theorem Hc_eq_R2 : D.Hc = (D.b : ℂ)⁻¹ • (D.R2 * (D.X * D.Pik)) := by
  rw [Hc, D.Yc_eq_R2_X, Matrix.mul_assoc]

/-- `(Y Π)ᴴ = Π Y`. -/
theorem conjTranspose_Yc_mul_Pik : (D.Yc * D.Pik)ᴴ = D.Pik * D.Yc := by
  rw [Matrix.conjTranspose_mul, D.hPik.eq, D.Yc_isHermitian.eq]

/-- **E5**, step 1: `[S, Y] Π = b [S, H]` (since `S` commutes with `Π`). -/
theorem lie_S_Yc_mul_Pik : ⁅D.S, D.Yc⁆ * D.Pik = (D.b : ℂ) • ⁅D.S, D.Hc⁆ := by
  have h1 : (D.b : ℂ) • ⁅D.S, D.Hc⁆ = D.S * ((D.b : ℂ) • D.Hc) - ((D.b : ℂ) • D.Hc) * D.S := by
    rw [Ring.lie_def, smul_sub, Matrix.mul_smul, Matrix.smul_mul]
  rw [h1, D.b_smul_Hc, Ring.lie_def, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc D.Yc,
    D.S_mul_Pik, ← Matrix.mul_assoc D.Yc]

/-- **E4** (paper: `ΠH = −a_B H†H/2`): `Π H = −(b/2) Hᴴ H`. -/
theorem Pik_mul_Hc : D.Pik * D.Hc = -((D.b / 2 : ℝ) : ℂ) • (D.Hcᴴ * D.Hc) := by
  have hb : (D.b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 D.hb.ne'
  have hs : star ((D.b : ℂ)⁻¹) = (D.b : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact Complex.conj_ofReal _
  have hHc : D.Hcᴴ = (D.b : ℂ)⁻¹ • (D.Yc * D.Pik)ᴴ := by
    rw [Hc, Matrix.conjTranspose_smul, hs]
  have hL : D.Pik * D.Hc =
      (D.b : ℂ)⁻¹ • (-(1 / 2 : ℂ) • ((D.Yc * D.Pik)ᴴ * (D.Yc * D.Pik))) := by
    rw [Hc, Matrix.mul_smul, ← Matrix.mul_assoc D.Pik, D.Pi_Yc_Pi]
  have hR : D.Hcᴴ * D.Hc =
      ((D.b : ℂ)⁻¹ * (D.b : ℂ)⁻¹) • ((D.Yc * D.Pik)ᴴ * (D.Yc * D.Pik)) := by
    rw [hHc, Hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have e : (D.b : ℂ)⁻¹ * -(1 / 2) = -((D.b / 2 : ℝ) : ℂ) * ((D.b : ℂ)⁻¹ * (D.b : ℂ)⁻¹) := by
    have h1 : (D.b : ℂ) * (D.b : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hb
    push_cast
    linear_combination ((1 / 2 : ℂ) * (D.b : ℂ)⁻¹) * h1
  rw [hL, hR, smul_smul, smul_smul, e]

/-- **E4** (paper: `Π(f − I) = −a_B H†f`): `Π (f − 1) = −b Hᴴ f`. -/
theorem Pik_mul_fX_sub_one : D.Pik * (D.fX - 1) = -((D.b : ℂ) • (D.Hcᴴ * D.fX)) := by
  have hs : star (D.b : ℂ) = D.b := Complex.conj_ofReal D.b
  have h1 : (D.b : ℂ) • D.Hcᴴ = D.Pik * D.Yc := by
    rw [← D.conjTranspose_Yc_mul_Pik, ← D.b_smul_Hc, Matrix.conjTranspose_smul (D.b : ℂ) D.Hc, hs]
  rw [D.fX_sub_one, ← Matrix.smul_mul, h1, Matrix.mul_neg, Matrix.mul_assoc]

/-- **E4** (paper: `Πf[S,H] = [S,ΠH] + Π(f − I)[S,H]`). -/
theorem Pik_mul_fX_mul_lie :
    D.Pik * D.fX * ⁅D.S, D.Hc⁆ = ⁅D.S, D.Pik * D.Hc⁆ + D.Pik * (D.fX - 1) * ⁅D.S, D.Hc⁆ := by
  calc D.Pik * D.fX * ⁅D.S, D.Hc⁆
      = D.S * (D.Pik * D.Hc) - D.Pik * D.Hc * D.S + D.Pik * (D.fX - 1) * ⁅D.S, D.Hc⁆ +
          (D.Pik * D.S - D.S * D.Pik) * D.Hc := by
        rw [Ring.lie_def]; noncomm_ring
    _ = ⁅D.S, D.Pik * D.Hc⁆ + D.Pik * (D.fX - 1) * ⁅D.S, D.Hc⁆ := by
        rw [D.S_mul_Pik, sub_self (D.Pik * D.S), Matrix.zero_mul, add_zero, ← Ring.lie_def]

/-! ### The defect `Δ` (S10, E5) -/

/-- `V + Δ = W f(X) S p(X) T` (the upper route before the `B` average, `eq:upper-M`). -/
theorem V_add_delta : D.V + D.delta = D.W * D.fX * D.S * D.pX * D.T := by
  rw [delta, add_sub_cancel]

/-- **S10** (paper: "`Δ := W f(X)S p(X)T − V = W f(X)[S,Y]T`"). `delta` is by definition the
plan's left side `W * fX * S * pX * T - V`. -/
theorem delta_eq : D.delta = D.W * D.fX * ⁅D.S, D.Yc⁆ * D.T := by
  have hV : D.V = D.W * D.fX * ((1 + D.Yc) * D.S) * D.T := by
    rw [Matrix.mul_assoc D.W D.fX, ← Matrix.mul_assoc D.fX, D.fX_mul_one_add_Yc, Matrix.one_mul,
      S, Matrix.mul_assoc D.W, Matrix.mul_assoc D.J, D.hT, Matrix.mul_one, D.hWJ]
  have hlie : ⁅D.S, D.Yc⁆ = D.S * (1 + D.Yc) - (1 + D.Yc) * D.S := by
    rw [Ring.lie_def]; noncomm_ring
  rw [delta, hV, hlie, D.pX_eq_one_add_Yc, Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

/-- **E5a** (`eq:finite`, first line): `(W f [S, Y] T) Π = b · W f [S, H] T`, i.e.
`ΔΠ = a_B W f[S,H]T`. -/
theorem delta_Pi :
    D.W * D.fX * ⁅D.S, D.Yc⁆ * D.T * D.Pis = (D.b : ℂ) • (D.W * D.fX * ⁅D.S, D.Hc⁆ * D.T) := by
  rw [Matrix.mul_assoc _ D.T, D.hTPi, ← Matrix.mul_assoc _ D.Pik, Matrix.mul_assoc _ _ D.Pik,
    D.lie_S_Yc_mul_Pik, Matrix.mul_smul, Matrix.smul_mul]

/-- **E5b** (`eq:finite`, second line):
`Π (W f [S, Y] T) Π = −b² · W (Hᴴ f [S, H] + ½ [S, Hᴴ H]) T`, i.e.
`ΠΔΠ = −a_B² W(H†f[S,H] + [S,H†H]/2)T`. -/
theorem Pi_delta_Pi :
    D.Pio * (D.W * D.fX * ⁅D.S, D.Yc⁆ * D.T) * D.Pis =
      -((D.b ^ 2 : ℝ) : ℂ) •
        (D.W * (D.Hcᴴ * D.fX * ⁅D.S, D.Hc⁆ + (1 / 2 : ℂ) • ⁅D.S, D.Hcᴴ * D.Hc⁆) * D.T) := by
  have h1 : D.Pio * (D.W * D.fX * ⁅D.S, D.Yc⁆ * D.T) * D.Pis =
      (D.b : ℂ) • (D.W * (D.Pik * D.fX * ⁅D.S, D.Hc⁆) * D.T) := by
    rw [Matrix.mul_assoc D.Pio, D.delta_Pi, Matrix.mul_smul]
    congr 1
    simp only [← Matrix.mul_assoc]
    rw [D.hWPi]
  have h2 : D.Pik * D.fX * ⁅D.S, D.Hc⁆ =
      -((D.b / 2 : ℝ) : ℂ) • ⁅D.S, D.Hcᴴ * D.Hc⁆ +
        -((D.b : ℂ) • (D.Hcᴴ * D.fX)) * ⁅D.S, D.Hc⁆ := by
    rw [D.Pik_mul_fX_mul_lie, D.Pik_mul_Hc, D.Pik_mul_fX_sub_one, UBTwoProgramAux.lie_smul_aux]
  have eL : D.W * (-((D.b / 2 : ℝ) : ℂ) • ⁅D.S, D.Hcᴴ * D.Hc⁆ +
        -((D.b : ℂ) • (D.Hcᴴ * D.fX)) * ⁅D.S, D.Hc⁆) * D.T =
      -((D.b / 2 : ℝ) : ℂ) • (D.W * ⁅D.S, D.Hcᴴ * D.Hc⁆ * D.T) +
        -((D.b : ℂ) • (D.W * (D.Hcᴴ * D.fX * ⁅D.S, D.Hc⁆) * D.T)) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
  have eR : D.W * (D.Hcᴴ * D.fX * ⁅D.S, D.Hc⁆ + (1 / 2 : ℂ) • ⁅D.S, D.Hcᴴ * D.Hc⁆) * D.T =
      D.W * (D.Hcᴴ * D.fX * ⁅D.S, D.Hc⁆) * D.T +
        (1 / 2 : ℂ) • (D.W * ⁅D.S, D.Hcᴴ * D.Hc⁆ * D.T) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [h1, h2, eL, eR]
  exact UBTwoProgramAux.comb_aux D.b _ _

/-- **E5a** for `Δ`: `Δ Πs = b · W f [S, H] T`. -/
theorem delta_mul_Pis : D.delta * D.Pis = (D.b : ℂ) • (D.W * D.fX * ⁅D.S, D.Hc⁆ * D.T) := by
  rw [D.delta_eq]
  exact D.delta_Pi

/-- **E5b** for `Δ`, distributed into the two four-block terms `W L [S, K] T` (with
`L = Hᴴ f, K = H` and `L = 1, K = Hᴴ H`). -/
theorem Pio_mul_delta_mul_Pis :
    D.Pio * D.delta * D.Pis =
      -((D.b ^ 2 : ℝ) : ℂ) • (D.W * (D.Hcᴴ * D.fX) * ⁅D.S, D.Hc⁆ * D.T +
        (1 / 2 : ℂ) • (D.W * ⁅D.S, D.Hcᴴ * D.Hc⁆ * D.T)) := by
  rw [D.delta_eq, D.Pi_delta_Pi]
  congr 1
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

end TwoProg

end

end Indefinite.UB
