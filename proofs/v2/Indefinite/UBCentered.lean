import Indefinite.UBMoments

/-!
# Centered and clipped estimates for the middle program (`UBCentered`)

Upper-bound track, wave 3.

**Paper.**
* Appendix G (`sections/decoder.tex`), §G.2 "Preparing the middle ports" (`sec:ub-ports`,
  `eq:upper-centered`): clip `L = G_B − I` to `[−1/8, 1/8]` to get `L₀`, and put
  `D = L₀ − E_B L₀` and `I + Z = p(L) p(D)` with `p(x) = √(1 + x)`.  By `Ū ⊗ U^{⊗N}` symmetry
  (`UBMoments.expect_cfc_eq`, FLAG-7), `E_B L₀ = μ · I` is scalar, so `D` commutes with `L`, has
  mean zero and `‖D‖ ≤ 1/4`.  From `eq:upper-moment`,
  `−2 E_B Z = E_B (p(L) − p(D))² ⪯ (4/3) E_B (L − D)² ⪯ (4/3) E_B (L − L₀)² ⪯ (32/3) E_B |L|³`,
  `E_B D² ⪯ E_B L²` and `E_B Z² = E_B(LD) − 2 E_B Z` (`2LD ⪯ L² + D²`), giving
  `‖E_B D²‖ + ‖E_B Z²‖ = O(a_B²)` and `‖E_B Z‖ = O(a_B³)`.
* Section 4.2 (`sections/ports.tex`, S1): `E_B D = 0`, `‖D‖ ≤ 1/4`,
  `‖E_B[(√G_B − p(D))²]‖ = O(a_B³)`.  Section 4.3 (E13): `‖E_B Z‖ = O(a_B³)`, `‖Z T_B‖ = O(a_B)`.
  Appendix G.4 (`app:crossing-final`, F2): `‖D Π‖ = ‖D T_B‖ = O(a_B)`.

**Plan.**  Tier C outline Part 5.5, row `UBCentered` (`‖E_B Z‖ < 1778 a_B³`,
`‖Z T_B‖ ≤ 60 a_B`; imports `UBMoments` only; no Part 4 resolution changes this module; X17, P6).
Source plan upper-bound outline: Part 5.2 module 19 (`L0`, `mu`, `Dop`, `Zop`, `expect_L0`,
`Dop_props`, `expect_D_sq`, `upper_centered_Z`, `upper_centered_Z_sq`, `one_add_Zop`, `S1`),
§1.1 D11–D12, §1.2 B3–B4 and S1, Table 1.4, and §2.7 steps 1–13 (FLAG-7).

## Notation and edge cases

`N = N' + 1` ports; `L = Lop d N'`, `E_B = (middleData d N').expect`,
`√G_B = (middleData d N').sqrtGram`, `T̂_B = (middleData d N').progHat`,
`T_B = (middleData d N').progT B`, `a_B = aB d N' = d²/N`, `p = TC.pf`, `clip = TC.clip`.

* `[NeZero d]` excludes `d = 0` (needed by `middleData`, `Lop`, `kappa`).  `d = 1` and `N' = 0`
  (`a_B = d²`) are allowed everywhere.
* **No `a_B ≤ 1` hypothesis is needed for `‖Z T_B‖ ≤ 60 a_B`.**  For `a_B ≤ 1`,
  `25/3 · a_B² + 32000/9 · a_B³ ≤ 3600 a_B²` (§2.7 step 11); for `a_B ≥ 1`, the uniform bound
  `Z² ≤ (5/4)(1 + L) + 1` gives `E_B Z² ⪯ (9/4) · 1` (`expect_Zop_sq_le_const`), and
  `9/4 ≤ 3600 ≤ (60 a_B)²`.  Thus `expect_Zop_sq_le_sq`, `norm_Zop_mul_progHat_le` and
  `upper_centered_Z_sq` hold unconditionally.

## Deviations from the UB plan (module 19) and consumers

* `Dop` and `Zop` act on `Fin d × ℐ_B`, so `Dop * T_B` and `Zop * T_B` carry explicit identity
  Kronecker factors on `𝒪_B` (and `ℰ_B`).  Both the `progHat` forms (`norm_Dop_mul_progHat_le`,
  `norm_Dop_mul_progHat_proj_le`, `norm_Zop_mul_progHat_le`, independent of `B`) and the `progT B`
  forms (`expect_D_sq`, `upper_centered_Z_sq`) are provided, along with the Loewner bounds,
  `norm_expect_Zop_le` (`≤ 1778 a_B³`), `cfc_pf_Dop_mul_self` and `progHat_expect_Dop`.
* `UBTwoProgInst` uses `Dop`, `Dop_isHermitian`, `norm_Dop_le`, `expect_Dop`, `progHat_expect_Dop`,
  `norm_Dop_mul_progHat_le`, `norm_Dop_mul_progHat_proj_le`, `Zop`, `Zop_isHermitian`,
  `one_add_Zop`, `norm_expect_Zop_le` and `norm_Zop_mul_progHat_le`.
* `UBThreeBatchCircuit` uses `Dop`, `Dop_isHermitian`, `norm_Dop_le`, `expect_Dop`,
  `cfc_pf_Dop_isHermitian`, `cfc_pf_Dop_mul_self` (S6), and (via `UBRouteZero`) `Zop`,
  `one_add_Zop`.
-/

open Matrix
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Indefinite.UB

noncomputable section

/-! ### Auxiliary scalar and norm helpers -/

namespace UBCenteredAux

/-- **UB §2.7, step 5**: `clip(x)² ≤ x²` (case split on `x ≤ −1/8`, `−1/8 ≤ x ≤ 1/8`, `1/8 ≤ x`). -/
theorem clip_sq_le (x : ℝ) : TC.clip x ^ 2 ≤ x ^ 2 := by
  unfold TC.clip
  by_cases h1 : x ≤ -(1 / 8)
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    nlinarith
  · push Not at h1
    by_cases h2 : x ≤ 1 / 8
    · rw [min_eq_right h2, max_eq_right (by linarith)]
    · push Not at h2
      rw [min_eq_left h2.le, max_eq_right (by norm_num)]
      nlinarith

/-- **UB §2.7, step 9**: `(x − clip x)² ≤ 8 |x|³` (zero for `|x| ≤ 1/8`; else `≤ x² < 8 |x|³`). -/
theorem sub_clip_sq_le (x : ℝ) : (x - TC.clip x) ^ 2 ≤ 8 * |x| ^ 3 := by
  unfold TC.clip
  by_cases h1 : x ≤ -(1 / 8)
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_neg (by linarith)]
    calc (x - (-1 / 8)) ^ 2 ≤ x ^ 2 := by nlinarith
      _ ≤ 8 * (-x) ^ 3 := by nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ -8 * x - 1)]
  · push Not at h1
    by_cases h2 : x ≤ 1 / 8
    · rw [min_eq_right h2, max_eq_right (by linarith), sub_self, zero_pow two_ne_zero]
      positivity
    · push Not at h2
      rw [min_eq_left h2.le, max_eq_right (by norm_num), abs_of_pos (by linarith)]
      calc (x - 1 / 8) ^ 2 ≤ x ^ 2 := by nlinarith
        _ ≤ 8 * x ^ 3 := by nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 8 * x - 1)]

/-- **UB §2.7, step 7**: `(p(x) − p(y))² ≤ (4/3)(x − y)²` for `x ≥ −1`, `y ≥ −1/4`.
Proof sketch: `(p(x) + p(y))² ≥ p(y)² = 1 + y ≥ 3/4` and `(p(x) − p(y))(p(x) + p(y)) = x − y`. -/
theorem pf_sub_pf_sq_le {x y : ℝ} (hx : -1 ≤ x) (hy : -(1 / 4) ≤ y) :
    (TC.pf x - TC.pf y) ^ 2 ≤ 4 / 3 * (x - y) ^ 2 := by
  have hpx : 0 ≤ TC.pf x := Real.sqrt_nonneg _
  have hpy : 0 ≤ TC.pf y := Real.sqrt_nonneg _
  have hpx2 : TC.pf x * TC.pf x = 1 + x := TC.pf_mul_self hx
  have hpy2 : TC.pf y * TC.pf y = 1 + y := TC.pf_mul_self (by linarith)
  have hsum_sq : 3 / 4 ≤ (TC.pf x + TC.pf y) ^ 2 := by nlinarith [mul_nonneg hpx hpy]
  have hdiff : (TC.pf x - TC.pf y) * (TC.pf x + TC.pf y) = x - y := by
    linear_combination hpx2 - hpy2
  have hsq : (TC.pf x - TC.pf y) ^ 2 * (TC.pf x + TC.pf y) ^ 2 = (x - y) ^ 2 := by
    rw [← mul_pow, hdiff]
  nlinarith [mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg (TC.pf x - TC.pf y))]

/-- **UB §2.7, step 6 (scalar)**: `(p(x) − p(y))² = x + y − 2(p(x)p(y) − 1)` for `x, y ≥ −1`. -/
theorem pf_sub_pf_sq_eq {x y : ℝ} (hx : -1 ≤ x) (hy : -1 ≤ y) :
    (TC.pf x - TC.pf y) ^ 2 = x + y - 2 * (TC.pf x * TC.pf y - 1) := by
  have h1 : TC.pf x * TC.pf x = 1 + x := TC.pf_mul_self hx
  have h2 : TC.pf y * TC.pf y = 1 + y := TC.pf_mul_self hy
  linear_combination h1 + h2

/-- **UB §2.7, step 11 (scalar)**: `(p(x)p(y) − 1)² = x + y + xy − 2(p(x)p(y) − 1)`. -/
theorem z_sq_eq {x y : ℝ} (hx : -1 ≤ x) (hy : -1 ≤ y) :
    (TC.pf x * TC.pf y - 1) ^ 2 = x + y + x * y - 2 * (TC.pf x * TC.pf y - 1) := by
  have h1 : TC.pf x * TC.pf x = 1 + x := TC.pf_mul_self hx
  have h2 : TC.pf y * TC.pf y = 1 + y := TC.pf_mul_self hy
  linear_combination (1 + y) * h1 + (TC.pf x * TC.pf x) * h2

/-- Uniform linear majorant for `Z²` (`a_B ≥ 1`): `(p(x)p(y) − 1)² ≤ (5/4)(1 + x) + 1`.
Proof sketch: `−2 p(x) p(y) ≤ 0` and `(1 + x)(1 + y) ≤ (5/4)(1 + x)`. -/
theorem z_sq_le_linear {x y : ℝ} (hx : -1 ≤ x) (hy1 : -1 ≤ y) (hy2 : y ≤ 1 / 4) :
    (TC.pf x * TC.pf y - 1) ^ 2 ≤ 5 / 4 * (1 + x) + 1 := by
  have h1 : TC.pf x * TC.pf x = 1 + x := TC.pf_mul_self hx
  have h2 : TC.pf y * TC.pf y = 1 + y := TC.pf_mul_self hy1
  have hprod : 0 ≤ TC.pf x * TC.pf y := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hexp : (TC.pf x * TC.pf y - 1) ^ 2 = (1 + x) * (1 + y) - 2 * (TC.pf x * TC.pf y) + 1 := by
    linear_combination (1 + y) * h1 + TC.pf x * TC.pf x * h2
  rw [hexp]
  nlinarith

/-- `cfc (x ↦ f x ^ 2) A = (cfc f A) ^ 2`. -/
theorem cfc_sq_eq {n : Type*} [Fintype n] [DecidableEq n] (f : ℝ → ℝ) (A : Matrix n n ℂ) :
    cfc f A ^ 2 = cfc (fun x : ℝ => f x ^ 2) A := by
  rw [sq, TC.cfc_mul_cfc]
  exact cfc_congr fun x _ => (sq _).symm

/-- `cfc (x ↦ c * f x) A = (c : ℂ) • cfc f A` for Hermitian `A`. -/
theorem cfc_const_mul_eq {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    cfc (fun x : ℝ => c * f x) A = ((c : ℝ) : ℂ) • cfc f A := by
  rw [← TC.cfc_mul_cfc, TC.cfc_const_eq hA c, Matrix.smul_mul, Matrix.one_mul]

/-- Scaling both sides of a Loewner inequality by a nonnegative real scalar. -/
theorem ofReal_smul_le_smul {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ} {A B : Matrix n n ℂ}
    (hc : 0 ≤ c) (h : A ≤ B) :
    ((c : ℝ) : ℂ) • A ≤ ((c : ℝ) : ℂ) • B := by
  rw [Matrix.le_iff] at h ⊢
  rw [← smul_sub]
  exact h.smul (Complex.zero_le_real.2 hc)

/-- Variance reduction for `PortData.expect`: if `E A = c · 1`, then `E((A − c · 1)²) ⪯ E(A²)`. -/
theorem expect_sub_smul_one_sq_le {d N' : ℕ} (P : PortData d N')
    (A : Matrix (Fin d × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ)
    (c : ℝ) (hA : P.expect A = ((c : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    P.expect ((A - ((c : ℝ) : ℂ) • 1) ^ 2) ≤ P.expect (A ^ 2) := by
  have hsq : (A - ((c : ℝ) : ℂ) • 1) ^ 2 =
      A ^ 2 - (2 * ((c : ℝ) : ℂ)) • A + ((c ^ 2 : ℝ) : ℂ) • 1 := by
    rw [sq, sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_pow]
    ring
  rw [hsq, PortData.expect_add, PortData.expect_sub, PortData.expect_smul,
    PortData.expect_smul, PortData.expect_one, hA, smul_smul, Matrix.le_iff]
  have hdiff : P.expect (A ^ 2) -
      (P.expect (A ^ 2) - (2 * ((c : ℝ) : ℂ) * ((c : ℝ) : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) +
        ((c ^ 2 : ℝ) : ℂ) • 1) =
      ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_pow]
    ring
  rw [hdiff]
  exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (Complex.zero_le_real.2 (sq_nonneg c))

/-- Real scalar matrices are ordered like their scalars. -/
theorem ofReal_smul_one_le {n : Type*} [DecidableEq n] {a b : ℝ} (h : a ≤ b) :
    ((a : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ ((b : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (Complex.zero_le_real.2 (sub_nonneg.2 h))

/-- A positive semidefinite matrix below `c · 1` (`c ≥ 0`) has operator norm at most `c`. -/
theorem norm_le_of_posSemidef_le {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    {c : ℝ} (hc : 0 ≤ c) (hA : A.PosSemidef) (h : A ≤ ((c : ℝ) : ℂ) • (1 : Matrix n n ℂ)) :
    ‖A‖ ≤ c := by
  refine (TC.norm_le_norm_of_nonneg_of_le (Matrix.nonneg_iff_posSemidef.2 hA) h).trans ?_
  refine (TC.norm_smul_one_le _).trans ?_
  rw [Complex.norm_of_nonneg hc]

/-- Gram norm on `T̂_B`: for Hermitian `A`, `E_B(A²) ⪯ c² · 1` gives `‖(A ⊗ 1_𝒪) T̂_B‖ ≤ c`. -/
theorem norm_mul_progHat_le_of_expect_sq {d N' : ℕ} (P : PortData d N')
    {A : Matrix (Fin d × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ}
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (h : P.expect (A ^ 2) ≤ ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    ‖(A ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) * P.progHat‖ ≤ c := by
  refine TC.norm_le_of_gram hc ?_
  have hG :
      ((A ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) * P.progHat)ᴴ *
          ((A ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) * P.progHat) =
        P.expect (A ^ 2) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hA.eq,
      Matrix.conjTranspose_one, Matrix.mul_assoc,
      ← Matrix.mul_assoc (A ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← sq, ← Matrix.mul_assoc, P.progHat_expect]
  rwa [hG]

/-- Gram norm on `T_B`: for Hermitian `A` and complete `B`, `E_B(A²) ⪯ c² · 1` gives
`‖((A ⊗ 1_𝒪) ⊗ 1_ℰ) T_B‖ ≤ c`. -/
theorem norm_mul_progT_le_of_expect_sq {d N' : ℕ} (P : PortData d N')
    {J : Type*} [Fintype J] [DecidableEq J] {B : J → Matrix (Fin d) (Fin d) ℂ}
    (hB : ∑ j, (B j)ᴴ * B j = 1)
    {A : Matrix (Fin d × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ}
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (h : P.expect (A ^ 2) ≤ ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    ‖((A ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) ⊗ₖ
        (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) * P.progT B‖ ≤ c := by
  refine TC.norm_le_of_gram hc ?_
  have hG :
      (((A ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) ⊗ₖ
            (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) * P.progT B)ᴴ *
          (((A ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) ⊗ₖ
              (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) * P.progT B) =
        P.expect (A ^ 2) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      hA.eq, Matrix.conjTranspose_one, Matrix.conjTranspose_one, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((A ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) ⊗ₖ
        (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)),
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
      ← sq, ← Matrix.mul_assoc, P.progT_expect hB]
  rwa [hG]

end UBCenteredAux

/-! ### Definitions: `L₀`, `μ`, `D` and `Z` (UB D12) -/

/-- **UB D12, `L₀`.**  Clipped deviation `L₀ = clip(L)` (`TC.clip`). -/
def L0 (d N' : ℕ) [NeZero d] :
    Matrix (Fin d × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ :=
  cfc TC.clip (Lop d N')

/-- **UB D12, `μ`.**  The scalar mean of `L₀` under `E_B`: `μ = κ_{clip}` (`expect_L0`). -/
def mu (d N' : ℕ) [NeZero d] : ℝ :=
  kappa d N' TC.clip

/-- **UB D12, `D`.**  Centered clipped deviation `D = L₀ − μ · 1 = cfc (clip − μ) L`. -/
def Dop (d N' : ℕ) [NeZero d] :
    Matrix (Fin d × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ :=
  cfc (fun x : ℝ => TC.clip x - mu d N') (Lop d N')

/-- **UB D12, `Z`.**  Truncation remainder `Z = p(L) p(D) − 1`, so `1 + Z = √G_B p(D)`. -/
def Zop (d N' : ℕ) [NeZero d] :
    Matrix (Fin d × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ :=
  cfc (fun x : ℝ => TC.pf x * TC.pf (TC.clip x - mu d N') - 1) (Lop d N')

section Centered

variable {d N' : ℕ} [NeZero d]

/-! ### Clipping and mean (B3, §2.7 steps 1–2) -/

theorem L0_isHermitian : (L0 d N').IsHermitian :=
  TC.cfc_isHermitian TC.clip (Lop d N')

/-- **UB §2.7, step 1**: `‖L₀‖ ≤ 1/8`. -/
theorem norm_L0_le : ‖L0 d N'‖ ≤ 1 / 8 :=
  TC.norm_cfc_le (fun x _ => TC.abs_clip_le x) (by norm_num)

/-- **UB §2.7, step 2 (FLAG-7)**: `E_B L₀ = μ · 1`. -/
theorem expect_L0_eq :
    (middleData d N').expect (L0 d N') =
      ((mu d N' : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) :=
  expect_cfc_eq TC.clip

/-- **UB §2.7, step 2**: `|μ| ≤ 1/8`. -/
theorem abs_mu_le : |mu d N'| ≤ 1 / 8 := by
  rw [abs_le]
  constructor
  · calc -(1 / 8 : ℝ) = kappa d N' (fun _ => -(1 / 8)) := (kappa_const _).symm
      _ ≤ kappa d N' TC.clip := kappa_mono fun x _ => (abs_le.1 (TC.abs_clip_le x)).1
  · calc kappa d N' TC.clip ≤ kappa d N' (fun _ => 1 / 8) :=
          kappa_mono fun x _ => (abs_le.1 (TC.abs_clip_le x)).2
      _ = 1 / 8 := kappa_const _

/-- **UB module 19, `expect_L0`** (B3, FLAG-7): `E_B L₀ = μ · 1` and `|μ| ≤ 1/8`. -/
theorem expect_L0 :
    (middleData d N').expect (L0 d N') =
        ((mu d N' : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
      |mu d N'| ≤ 1 / 8 :=
  ⟨expect_L0_eq, abs_mu_le⟩

/-! ### The centered operator `D` (B3, §2.7 step 3, S4, S6) -/

theorem Dop_isHermitian : (Dop d N').IsHermitian :=
  TC.cfc_isHermitian _ _

/-- **UB §2.7, step 3**: `D = L₀ − μ · 1`. -/
theorem Dop_eq_L0_sub :
    Dop d N' =
      L0 d N' -
        ((mu d N' : ℝ) : ℂ) •
          (1 : Matrix (Fin d × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ) := by
  rw [Dop, ← TC.cfc_const_eq (Lop_isHermitian (d := d) (N' := N')) (mu d N'), L0, TC.cfc_sub_cfc]

/-- **Appendix G.2**: `D` commutes with `L`. -/
theorem commute_Dop_Lop : Commute (Dop d N') (Lop d N') :=
  (TC.commute_cfc (Commute.refl (Lop d N')) _).symm

/-- **UB §2.7, step 3**: `‖D‖ ≤ 1/4`. -/
theorem norm_Dop_le : ‖Dop d N'‖ ≤ 1 / 4 := by
  refine TC.norm_cfc_le (fun x _ => ?_) (by norm_num)
  have h1 := abs_le.1 (TC.abs_clip_le x)
  have h2 := abs_le.1 (abs_mu_le (d := d) (N' := N'))
  rw [abs_le]
  constructor <;> linarith

/-- `spec D ⊆ [−1/4, 1/4]`. -/
theorem spectrum_Dop_subset : spectrum ℝ (Dop d N') ⊆ Set.Icc (-(1 / 4)) (1 / 4) :=
  TC.spectrum_subset_Icc Dop_isHermitian norm_Dop_le

/-- **UB §2.7, step 3 / S1**: `E_B D = 0`. -/
theorem expect_Dop : (middleData d N').expect (Dop d N') = 0 := by
  rw [Dop_eq_L0_sub, PortData.expect_sub, PortData.expect_smul, PortData.expect_one,
    expect_L0_eq, sub_self]

/-- **UB module 19, `Dop_props`** (B3, S1): `D` is Hermitian, `‖D‖ ≤ 1/4` and `E_B D = 0`. -/
theorem Dop_props :
    (Dop d N').IsHermitian ∧ ‖Dop d N'‖ ≤ 1 / 4 ∧ (middleData d N').expect (Dop d N') = 0 :=
  ⟨Dop_isHermitian, norm_Dop_le, expect_Dop⟩

/-- `T̂_B† (D ⊗ 1_𝒪) T̂_B = 0` (gives `Π X Π = 0` in `UBTwoProgInst` and S4 in
`UBThreeBatchCircuit`). -/
theorem progHat_expect_Dop :
    (middleData d N').progHatᴴ *
        (Dop d N' ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) *
        (middleData d N').progHat = 0 := by
  rw [PortData.progHat_expect, expect_Dop]

theorem cfc_pf_Dop_isHermitian : (cfc TC.pf (Dop d N')).IsHermitian :=
  TC.cfc_isHermitian _ _

/-- `p(D) = cfc (x ↦ p(clip x − μ)) L`. -/
theorem cfc_pf_Dop_eq :
    cfc TC.pf (Dop d N') = cfc (fun x : ℝ => TC.pf (TC.clip x - mu d N')) (Lop d N') :=
  TC.cfc_cfc Lop_isHermitian _ _

/-- **S6 helper (`UBThreeBatchCircuit`)**: `p(D) p(D) = 1 + D`. -/
theorem cfc_pf_Dop_mul_self :
    cfc TC.pf (Dop d N') * cfc TC.pf (Dop d N') = 1 + Dop d N' := by
  have h1 : cfc (fun y => TC.pf y * TC.pf y) (Dop d N') = cfc (fun y : ℝ => 1 + y) (Dop d N') :=
    cfc_congr fun y hy => TC.pf_mul_self (by linarith [(spectrum_Dop_subset hy).1])
  have h2 : cfc (fun y : ℝ => 1 + y) (Dop d N') = 1 + Dop d N' := by
    rw [← TC.cfc_add_cfc, TC.cfc_const_eq Dop_isHermitian, TC.cfc_id_eq Dop_isHermitian,
      Complex.ofReal_one, one_smul]
  rw [TC.cfc_mul_cfc, h1, h2]

/-- `p(D)² = 1 + D`. -/
theorem cfc_pf_Dop_sq : cfc TC.pf (Dop d N') ^ 2 = 1 + Dop d N' := by
  rw [sq, cfc_pf_Dop_mul_self]

/-! ### The truncation remainder `Z` (D12, §2.7 step 4) -/

theorem Zop_isHermitian : (Zop d N').IsHermitian :=
  TC.cfc_isHermitian _ _

/-- **UB module 19, `one_add_Zop`** (D12, §2.7 step 4; `UBTwoProgInst`, `UBRouteZero`):
`1 + Z = √G_B p(D)`. -/
theorem one_add_Zop :
    1 + Zop d N' = (middleData d N').sqrtGram * cfc TC.pf (Dop d N') := by
  have h1 : (1 : Matrix (Fin d × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ) =
      cfc (fun _ : ℝ => (1 : ℝ)) (Lop d N') := by
    rw [TC.cfc_const_eq Lop_isHermitian, Complex.ofReal_one, one_smul]
  rw [sqrtGram_eq_cfc_pf, cfc_pf_Dop_eq, TC.cfc_mul_cfc, h1, Zop, TC.cfc_add_cfc]
  exact cfc_congr fun x _ => by ring

/-- `√G_B` and `p(D)` commute. -/
theorem commute_sqrtGram_cfc_pf_Dop :
    Commute (middleData d N').sqrtGram (cfc TC.pf (Dop d N')) := by
  rw [sqrtGram_eq_cfc_pf, cfc_pf_Dop_eq]
  exact cfc_commute_cfc _ _ _

/-! ### Second moment of `D` (B4, §2.7 steps 5 & 12) -/

/-- **UB §2.7, step 5**: `E_B D² ⪯ (25/3) a_B² · 1`.

Proof sketch.  From `Dop_eq_L0_sub`, `E_B D² = E_B L₀² − μ² · 1 ⪯ E_B L₀²`.  By `TC.cfc_mul_cfc`,
`UBCenteredAux.clip_sq_le` and `TC.cfc_le_cfc_of_le`, `L₀² ⪯ L²` (`Lop_sq_eq_cfc`), so
`E_B L₀² ⪯ E_B L² ⪯ (25/3) a_B² · 1` (`PortData.expect_mono`, `expect_L_sq_le`). -/
theorem expect_Dop_sq_le :
    (middleData d N').expect (Dop d N' ^ 2) ≤
      ((25 / 3 * aB d N' ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hle1 : (middleData d N').expect (Dop d N' ^ 2) ≤ (middleData d N').expect (L0 d N' ^ 2) := by
    rw [Dop_eq_L0_sub]
    exact UBCenteredAux.expect_sub_smul_one_sq_le (middleData d N') (L0 d N') (mu d N')
      expect_L0_eq
  have hle2 : L0 d N' ^ 2 ≤ Lop d N' ^ 2 := by
    rw [L0, UBCenteredAux.cfc_sq_eq, Lop_sq_eq_cfc]
    exact TC.cfc_le_cfc_of_le fun x _ => UBCenteredAux.clip_sq_le x
  exact hle1.trans (((middleData d N').expect_mono hle2).trans expect_L_sq_le)

/-- **UB §2.7, step 12**: `‖E_B D²‖ ≤ (25/3) a_B²`. -/
theorem norm_expect_Dop_sq_le :
    ‖(middleData d N').expect (Dop d N' ^ 2)‖ ≤ 25 / 3 * aB d N' ^ 2 := by
  have hsq : Dop d N' ^ 2 = (Dop d N')ᴴ * Dop d N' := by rw [sq, Dop_isHermitian.eq]
  refine UBCenteredAux.norm_le_of_posSemidef_le (by positivity) ?_ expect_Dop_sq_le
  rw [hsq]
  exact (middleData d N').expect_posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)

/-- **UB §2.7, step 12 (`T̂_B` form, for `UBTwoProgInst`)**: `‖(D ⊗ 1_𝒪) T̂_B‖ ≤ 2.8868 a_B`. -/
theorem norm_Dop_mul_progHat_le :
    ‖(Dop d N' ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) *
        (middleData d N').progHat‖ ≤ 2.8868 * aB d N' := by
  have ha : 0 ≤ aB d N' := aB_nonneg d N'
  refine UBCenteredAux.norm_mul_progHat_le_of_expect_sq (middleData d N') Dop_isHermitian
    (by positivity) (expect_Dop_sq_le.trans (UBCenteredAux.ofReal_smul_one_le ?_))
  nlinarith [sq_nonneg (aB d N')]

/-- **UB §2.7, step 12 / F2 (`D Π` form, for `UBTwoProgInst`)**:
`‖(D ⊗ 1_𝒪) (T̂_B T̂_B†)‖ ≤ 2.8868 a_B`. -/
theorem norm_Dop_mul_progHat_proj_le :
    ‖(Dop d N' ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) *
        ((middleData d N').progHat * (middleData d N').progHatᴴ)‖ ≤ 2.8868 * aB d N' := by
  rw [← Matrix.mul_assoc, TC.norm_mul_proj (middleData d N').progHat_isometry]
  exact norm_Dop_mul_progHat_le

/-- **UB §2.7, step 12 (`T_B` form)**: `‖((D ⊗ 1_𝒪) ⊗ 1_ℰ) T_B‖ ≤ 2.8868 a_B`. -/
theorem norm_Dop_mul_progT_le {J : Type*} [Fintype J] [DecidableEq J]
    {B : J → Matrix (Fin d) (Fin d) ℂ} (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ‖((Dop d N' ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) ⊗ₖ
        (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
        (middleData d N').progT B‖ ≤ 2.8868 * aB d N' := by
  have ha : 0 ≤ aB d N' := aB_nonneg d N'
  refine UBCenteredAux.norm_mul_progT_le_of_expect_sq (middleData d N') hB Dop_isHermitian
    (by positivity) (expect_Dop_sq_le.trans (UBCenteredAux.ofReal_smul_one_le ?_))
  nlinarith [sq_nonneg (aB d N')]

/-- **UB module 19, `expect_D_sq`** (B4, §2.7 step 12): `‖E_B D²‖ ≤ (25/3) a_B²` and
`‖D T_B‖ ≤ 2.8868 a_B`. -/
theorem expect_D_sq {J : Type*} [Fintype J] [DecidableEq J]
    {B : J → Matrix (Fin d) (Fin d) ℂ} (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ‖(middleData d N').expect (Dop d N' ^ 2)‖ ≤ 25 / 3 * aB d N' ^ 2 ∧
      ‖((Dop d N' ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) ⊗ₖ
          (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
          (middleData d N').progT B‖ ≤ 2.8868 * aB d N' :=
  ⟨norm_expect_Dop_sq_le, norm_Dop_mul_progT_le hB⟩

/-! ### First moment of `Z` and S1 (B4, S1, §2.7 steps 6–10 & 13) -/

/-- **UB §2.7, step 6**: `E_B((√G_B − p(D))²) = −2 E_B Z`.

Proof sketch.  Expand `(√G_B − p(D))² = L + D − 2Z` using `sqrtGram_mul_self`,
`cfc_pf_Dop_mul_self`, `one_add_Zop` and `commute_sqrtGram_cfc_pf_Dop`; apply `E_B` with
`expect_Lop = 0` and `expect_Dop = 0`. -/
theorem expect_sqrtGram_sub_cfc_pf_Dop_sq :
    (middleData d N').expect (((middleData d N').sqrtGram - cfc TC.pf (Dop d N')) ^ 2) =
      (-2 : ℂ) • (middleData d N').expect (Zop d N') := by
  have hsg_sq : (middleData d N').sqrtGram * (middleData d N').sqrtGram = 1 + Lop d N' := by
    rw [sqrtGram_eq_cfc_pf, TC.cfc_mul_cfc]
    have h1 : cfc (fun x => TC.pf x * TC.pf x) (Lop d N') = cfc (fun x : ℝ => 1 + x) (Lop d N') :=
      cfc_congr fun x hx => TC.pf_mul_self (spectrum_Lop_ge hx)
    rw [h1, ← TC.cfc_add_cfc, TC.cfc_const_eq Lop_isHermitian, TC.cfc_id_eq Lop_isHermitian,
      Complex.ofReal_one, one_smul]
  have hcomm : cfc TC.pf (Dop d N') * (middleData d N').sqrtGram =
      (middleData d N').sqrtGram * cfc TC.pf (Dop d N') :=
    (commute_sqrtGram_cfc_pf_Dop (d := d) (N' := N')).eq.symm
  have hexp : ((middleData d N').sqrtGram - cfc TC.pf (Dop d N')) ^ 2 =
      Lop d N' + Dop d N' + (-2 : ℂ) • Zop d N' := by
    rw [sq, sub_mul, mul_sub, mul_sub, hsg_sq, hcomm, cfc_pf_Dop_mul_self, ← one_add_Zop]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexp, PortData.expect_add, PortData.expect_add, PortData.expect_smul,
    expect_Lop, expect_Dop, zero_add, zero_add]

/-- **UB §2.7, steps 7–10**: `−2 E_B Z ⪯ (32000/9) a_B³ · 1`.

Proof sketch.  On `spectrum ℝ L`, `x ≥ −1` (`spectrum_Lop_ge`) and `clip x − μ ∈ [−1/4, 1/4]`, so
`UBCenteredAux.pf_sub_pf_sq_le` and `TC.cfc_le_cfc_of_le` give
`−2 E_B Z = E_B((√G_B − p(D))²) ⪯ (4/3) E_B((L − D)²)`.  Writing `L − D = (L − L₀) + μ · 1`
gives `E_B((L − D)²) = E_B((L − L₀)²) − μ² · 1 ⪯ E_B((L − L₀)²)` (step 8).  Finally
`(L − L₀)² ⪯ 8 |L|³` (`UBCenteredAux.sub_clip_sq_le`, step 9) and `expect_L_cube_le` give
`−2 E_B Z ⪯ (32/3) E_B |L|³ ⪯ (32000/9) a_B³ · 1` (step 10). -/
theorem neg_two_expect_Zop_le :
    (-2 : ℂ) • (middleData d N').expect (Zop d N') ≤
      ((32000 / 9 * aB d N' ^ 3 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hL_cfc : Lop d N' = cfc (fun x : ℝ => x) (Lop d N') := (TC.cfc_id_eq Lop_isHermitian).symm
  have hsub1 : (middleData d N').sqrtGram - cfc TC.pf (Dop d N') =
      cfc (fun x : ℝ => TC.pf x - TC.pf (TC.clip x - mu d N')) (Lop d N') := by
    rw [sqrtGram_eq_cfc_pf, cfc_pf_Dop_eq, TC.cfc_sub_cfc]
  have hsub2 : Lop d N' - Dop d N' =
      cfc (fun x : ℝ => x - (TC.clip x - mu d N')) (Lop d N') := by
    conv_lhs => rw [hL_cfc, Dop]
    rw [TC.cfc_sub_cfc]
  have hstep7_op : ((middleData d N').sqrtGram - cfc TC.pf (Dop d N')) ^ 2 ≤
      ((4 / 3 : ℝ) : ℂ) • (Lop d N' - Dop d N') ^ 2 := by
    rw [hsub1, hsub2, UBCenteredAux.cfc_sq_eq, UBCenteredAux.cfc_sq_eq,
      ← UBCenteredAux.cfc_const_mul_eq Lop_isHermitian]
    refine TC.cfc_le_cfc_of_le fun x hx => ?_
    have h1 := abs_le.1 (TC.abs_clip_le x)
    have h2 := abs_le.1 (abs_mu_le (d := d) (N' := N'))
    exact UBCenteredAux.pf_sub_pf_sq_le (spectrum_Lop_ge hx) (by linarith)
  have hstep7 : (-2 : ℂ) • (middleData d N').expect (Zop d N') ≤
      ((4 / 3 : ℝ) : ℂ) • (middleData d N').expect ((Lop d N' - Dop d N') ^ 2) := by
    rw [← expect_sqrtGram_sub_cfc_pf_Dop_sq, ← PortData.expect_smul]
    exact (middleData d N').expect_mono hstep7_op
  have hLD : Lop d N' - Dop d N' =
      (Lop d N' - L0 d N') - ((-mu d N' : ℝ) : ℂ) • 1 := by
    rw [Dop_eq_L0_sub, Complex.ofReal_neg, neg_smul, sub_neg_eq_add]
    abel
  have hEL : (middleData d N').expect (Lop d N' - L0 d N') =
      ((-mu d N' : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [PortData.expect_sub, expect_Lop, expect_L0_eq, zero_sub, Complex.ofReal_neg, neg_smul]
  have hstep8 : (middleData d N').expect ((Lop d N' - Dop d N') ^ 2) ≤
      (middleData d N').expect ((Lop d N' - L0 d N') ^ 2) := by
    rw [hLD]
    exact UBCenteredAux.expect_sub_smul_one_sq_le (middleData d N') (Lop d N' - L0 d N')
      (-mu d N') hEL
  have hstep9_op : (Lop d N' - L0 d N') ^ 2 ≤
      ((8 : ℝ) : ℂ) • cfc (fun x : ℝ => |x| ^ 3) (Lop d N') := by
    have hsub3 : Lop d N' - L0 d N' = cfc (fun x : ℝ => x - TC.clip x) (Lop d N') := by
      conv_lhs => rw [hL_cfc, L0]
      rw [TC.cfc_sub_cfc]
    rw [hsub3, UBCenteredAux.cfc_sq_eq, ← UBCenteredAux.cfc_const_mul_eq Lop_isHermitian]
    exact TC.cfc_le_cfc_of_le fun x _ => UBCenteredAux.sub_clip_sq_le x
  have hstep9 : (middleData d N').expect ((Lop d N' - L0 d N') ^ 2) ≤
      ((8 : ℝ) : ℂ) • ((1000 / 3 * aB d N' ^ 3 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    refine ((middleData d N').expect_mono hstep9_op).trans ?_
    rw [PortData.expect_smul]
    exact UBCenteredAux.ofReal_smul_le_smul (by norm_num) expect_L_cube_le
  refine hstep7.trans ((UBCenteredAux.ofReal_smul_le_smul (by norm_num) (hstep8.trans hstep9)).trans_eq ?_)
  rw [smul_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- `−2 E_B Z ⪰ 0`. -/
theorem neg_two_expect_Zop_posSemidef :
    ((-2 : ℂ) • (middleData d N').expect (Zop d N')).PosSemidef := by
  have hH : ((middleData d N').sqrtGram - cfc TC.pf (Dop d N')).IsHermitian :=
    (middleData d N').sqrtGram_isHermitian.sub cfc_pf_Dop_isHermitian
  have hsq : ((middleData d N').sqrtGram - cfc TC.pf (Dop d N')) ^ 2 =
      ((middleData d N').sqrtGram - cfc TC.pf (Dop d N'))ᴴ *
        ((middleData d N').sqrtGram - cfc TC.pf (Dop d N')) := by
    rw [sq, hH.eq]
  rw [← expect_sqrtGram_sub_cfc_pf_Dop_sq, hsq]
  exact (middleData d N').expect_posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)

/-- **UB module 19, `S1`** (Section 4.2, §2.7 step 13):
`‖E_B((√G_B − p(D))²)‖ ≤ (32000/9) a_B³`. -/
theorem S1 :
    ‖(middleData d N').expect (((middleData d N').sqrtGram - cfc TC.pf (Dop d N')) ^ 2)‖ ≤
      32000 / 9 * aB d N' ^ 3 := by
  have ha : 0 ≤ aB d N' := aB_nonneg d N'
  rw [expect_sqrtGram_sub_cfc_pf_Dop_sq]
  exact UBCenteredAux.norm_le_of_posSemidef_le (by positivity) neg_two_expect_Zop_posSemidef
    neg_two_expect_Zop_le

/-- **UB module 19, `upper_centered_Z`** (B4, §2.7 step 10): `‖E_B Z‖ ≤ (16000/9) a_B³`. -/
theorem upper_centered_Z :
    ‖(middleData d N').expect (Zop d N')‖ ≤ 16000 / 9 * aB d N' ^ 3 := by
  have ha : 0 ≤ aB d N' := aB_nonneg d N'
  have h := UBCenteredAux.norm_le_of_posSemidef_le (by positivity)
    (neg_two_expect_Zop_posSemidef (d := d) (N' := N')) neg_two_expect_Zop_le
  rw [norm_smul, norm_neg, Complex.norm_two] at h
  linarith

/-- Rounded form for `UBDeltaBound.TwoProg.norm_M_sub_V_le`: `‖E_B Z‖ ≤ 1778 a_B³`. -/
theorem norm_expect_Zop_le :
    ‖(middleData d N').expect (Zop d N')‖ ≤ 1778 * aB d N' ^ 3 := by
  have h := upper_centered_Z (d := d) (N' := N')
  have ha : 0 ≤ aB d N' ^ 3 := pow_nonneg (aB_nonneg d N') 3
  linarith

/-- Strict form of the master plan row: `‖E_B Z‖ < 1778 a_B³`. -/
theorem norm_expect_Zop_lt :
    ‖(middleData d N').expect (Zop d N')‖ < 1778 * aB d N' ^ 3 := by
  have h := upper_centered_Z (d := d) (N' := N')
  have ha : 0 < aB d N' ^ 3 := pow_pos (aB_pos d N') 3
  linarith

/-! ### Second moment of `Z` (B4, §2.7 step 11) -/

/-- **UB §2.7, step 11 (Table 1.4)**: `E_B Z² ⪯ ((25/3) a_B² + (32000/9) a_B³) · 1`.

Proof sketch.  On `spectrum ℝ L`, `UBCenteredAux.z_sq_eq` and `2xy ≤ x² + y²` give
`Z² ⪯ L + D + ½ L² + ½ D² − 2Z` (`TC.cfc_le_cfc_of_le`).  Apply `PortData.expect_mono` with
`expect_Lop = 0`, `expect_Dop = 0`, `expect_L_sq_le`, `expect_Dop_sq_le` and
`neg_two_expect_Zop_le`. -/
theorem expect_Zop_sq_le :
    (middleData d N').expect (Zop d N' ^ 2) ≤
      ((25 / 3 * aB d N' ^ 2 + 32000 / 9 * aB d N' ^ 3 : ℝ) : ℂ) •
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hRHS :
      cfc (fun x : ℝ =>
        x + (TC.clip x - mu d N') + (1 / 2) * x ^ 2 + (1 / 2) * (TC.clip x - mu d N') ^ 2 +
          (-2) * (TC.pf x * TC.pf (TC.clip x - mu d N') - 1)) (Lop d N') =
      Lop d N' + Dop d N' + ((1 / 2 : ℝ) : ℂ) • (Lop d N' ^ 2) +
        ((1 / 2 : ℝ) : ℂ) • (Dop d N' ^ 2) + (-2 : ℂ) • Zop d N' := by
    rw [← TC.cfc_add_cfc, ← TC.cfc_add_cfc, ← TC.cfc_add_cfc, ← TC.cfc_add_cfc,
      TC.cfc_id_eq Lop_isHermitian,
      UBCenteredAux.cfc_const_mul_eq Lop_isHermitian,
      UBCenteredAux.cfc_const_mul_eq Lop_isHermitian,
      UBCenteredAux.cfc_const_mul_eq Lop_isHermitian,
      ← Lop_sq_eq_cfc, ← UBCenteredAux.cfc_sq_eq]
    simp only [Dop, Zop, Complex.ofReal_neg, Complex.ofReal_ofNat]
  have hop : Zop d N' ^ 2 ≤
      Lop d N' + Dop d N' + ((1 / 2 : ℝ) : ℂ) • (Lop d N' ^ 2) +
        ((1 / 2 : ℝ) : ℂ) • (Dop d N' ^ 2) + (-2 : ℂ) • Zop d N' := by
    rw [← hRHS, Zop, UBCenteredAux.cfc_sq_eq]
    refine TC.cfc_le_cfc_of_le fun x hx => ?_
    have h1 := abs_le.1 (TC.abs_clip_le x)
    have h2 := abs_le.1 (abs_mu_le (d := d) (N' := N'))
    have hz := UBCenteredAux.z_sq_eq (spectrum_Lop_ge hx) (by linarith : -1 ≤ TC.clip x - mu d N')
    nlinarith [sq_nonneg (x - (TC.clip x - mu d N'))]
  have hE := (middleData d N').expect_mono hop
  rw [PortData.expect_add, PortData.expect_add, PortData.expect_add, PortData.expect_add,
    PortData.expect_smul, PortData.expect_smul, PortData.expect_smul,
    expect_Lop, expect_Dop, zero_add, zero_add] at hE
  have hbL := UBCenteredAux.ofReal_smul_le_smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (expect_L_sq_le (d := d) (N' := N'))
  have hbD := UBCenteredAux.ofReal_smul_le_smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (expect_Dop_sq_le (d := d) (N' := N'))
  have hbZ := neg_two_expect_Zop_le (d := d) (N' := N')
  have hsum :
      ((1 / 2 : ℝ) : ℂ) • (middleData d N').expect (Lop d N' ^ 2) +
        ((1 / 2 : ℝ) : ℂ) • (middleData d N').expect (Dop d N' ^ 2) +
        (-2 : ℂ) • (middleData d N').expect (Zop d N') ≤
      ((1 / 2 : ℝ) : ℂ) • (((25 / 3 * aB d N' ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) +
        ((1 / 2 : ℝ) : ℂ) • (((25 / 3 * aB d N' ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) +
        ((32000 / 9 * aB d N' ^ 3 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) :=
    add_le_add (add_le_add hbL hbD) hbZ
  refine (hE.trans hsum).trans_eq ?_
  rw [smul_smul, ← add_smul, ← add_smul]
  congr 1
  push_cast
  ring

/-- Uniform bound for the `a_B ≥ 1` edge case: `E_B Z² ⪯ (9/4) · 1`.

Proof sketch.  Lift `UBCenteredAux.z_sq_le_linear` via `TC.cfc_le_cfc_of_le` on `spectrum ℝ L`
(`spectrum_Lop_ge`, `TC.abs_clip_le`, `abs_mu_le`) to `Z² ⪯ (5/4)(1 + L) + 1`, then apply
`PortData.expect_mono` with `expect_Lop = 0` and `expect_one = 1`. -/
theorem expect_Zop_sq_le_const :
    (middleData d N').expect (Zop d N' ^ 2) ≤
      ((9 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hRHS :
      cfc (fun x : ℝ => 9 / 4 + 5 / 4 * x) (Lop d N') =
        ((9 / 4 : ℝ) : ℂ) •
            (1 : Matrix (Fin d × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ) +
          ((5 / 4 : ℝ) : ℂ) • Lop d N' := by
    rw [← TC.cfc_add_cfc, TC.cfc_const_eq Lop_isHermitian,
      UBCenteredAux.cfc_const_mul_eq Lop_isHermitian, TC.cfc_id_eq Lop_isHermitian]
  have hop : Zop d N' ^ 2 ≤
      ((9 / 4 : ℝ) : ℂ) •
          (1 : Matrix (Fin d × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ) +
        ((5 / 4 : ℝ) : ℂ) • Lop d N' := by
    rw [← hRHS, Zop, UBCenteredAux.cfc_sq_eq]
    refine TC.cfc_le_cfc_of_le fun x hx => ?_
    have h1 := abs_le.1 (TC.abs_clip_le x)
    have h2 := abs_le.1 (abs_mu_le (d := d) (N' := N'))
    have hz := UBCenteredAux.z_sq_le_linear (spectrum_Lop_ge hx)
      (by linarith : -1 ≤ TC.clip x - mu d N') (by linarith : TC.clip x - mu d N' ≤ 1 / 4)
    linarith
  have hE := (middleData d N').expect_mono hop
  rw [PortData.expect_add, PortData.expect_smul, PortData.expect_smul,
    PortData.expect_one, expect_Lop, smul_zero, add_zero] at hE
  exact hE

/-- Unconditional quadratic bound `E_B Z² ⪯ (60 a_B)² · 1` (combining `expect_Zop_sq_le` for
`a_B ≤ 1` with `expect_Zop_sq_le_const` for `1 ≤ a_B`). -/
theorem expect_Zop_sq_le_sq :
    (middleData d N').expect (Zop d N' ^ 2) ≤
      (((60 * aB d N') ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have ha : 0 ≤ aB d N' := aB_nonneg d N'
  rcases le_total (aB d N') 1 with hle | hge
  · refine expect_Zop_sq_le.trans (UBCenteredAux.ofReal_smul_one_le ?_)
    have h3 : aB d N' ^ 3 ≤ aB d N' ^ 2 := by nlinarith [sq_nonneg (aB d N')]
    nlinarith [sq_nonneg (aB d N')]
  · refine expect_Zop_sq_le_const.trans (UBCenteredAux.ofReal_smul_one_le ?_)
    nlinarith

/-- **Table 1.4**: `‖E_B Z²‖ ≤ (25/3) a_B² + (32000/9) a_B³`. -/
theorem norm_expect_Zop_sq_le :
    ‖(middleData d N').expect (Zop d N' ^ 2)‖ ≤
      25 / 3 * aB d N' ^ 2 + 32000 / 9 * aB d N' ^ 3 := by
  have ha : 0 ≤ aB d N' := aB_nonneg d N'
  have hsq : Zop d N' ^ 2 = (Zop d N')ᴴ * Zop d N' := by rw [sq, Zop_isHermitian.eq]
  refine UBCenteredAux.norm_le_of_posSemidef_le (by positivity) ?_ expect_Zop_sq_le
  rw [hsq]
  exact (middleData d N').expect_posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)

/-- **UB §2.7, step 11 (`T̂_B` form, for `UBTwoProgInst`)**: `‖(Z ⊗ 1_𝒪) T̂_B‖ ≤ 60 a_B`. -/
theorem norm_Zop_mul_progHat_le :
    ‖(Zop d N' ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) *
        (middleData d N').progHat‖ ≤ 60 * aB d N' :=
  UBCenteredAux.norm_mul_progHat_le_of_expect_sq (middleData d N') Zop_isHermitian
    (mul_nonneg (by norm_num) (aB_nonneg d N')) expect_Zop_sq_le_sq

/-- **UB module 19, `upper_centered_Z_sq`** (B4, E13, §2.7 step 11):
`‖((Z ⊗ 1_𝒪) ⊗ 1_ℰ) T_B‖ ≤ 60 a_B`. -/
theorem upper_centered_Z_sq {J : Type*} [Fintype J] [DecidableEq J]
    {B : J → Matrix (Fin d) (Fin d) ℂ} (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ‖((Zop d N' ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) ⊗ₖ
        (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
        (middleData d N').progT B‖ ≤ 60 * aB d N' :=
  UBCenteredAux.norm_mul_progT_le_of_expect_sq (middleData d N') hB Zop_isHermitian
    (mul_nonneg (by norm_num) (aB_nonneg d N')) expect_Zop_sq_le_sq

end Centered

end

end Indefinite.UB
