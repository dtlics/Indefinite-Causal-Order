import Indefinite.UBMomentsA

/-!
# Moments of the middle program (`UBMoments`)

Upper-bound track, wave 3.

**Paper.**  Appendix G (`sections/decoder.tex`), Section G.2 "Preparing the middle ports"
(`sec:ub-ports`): for `L = G_B − I` the moment bound `eq:upper-moment`,
`‖E_B |L|^j‖ = O(a_B^j)` for `j = 2, 3`.  The paper proves it with three facts. By unitary
covariance "`E_B g(L)` is scalar". `L` commutes with `σ_N`. Scalar Jensen on the common
eigenvectors, traced against `I/d ⊗ σ_N`, gives "`E_B g(L) ⪯ (I/d) E Tr g((cI − rY)/N)`".
The inverse moments `u_j = E Tr Y^j` then finish the proof ("Taking `g(x) = |x|^j`, `j = 2, 3`,
proves `eq:upper-moment`").  Also Section 4.1 (`sections/ports.tex`, `sec:late-input`) for
`C = B`: the late-input loss `I − E_C √G_C = ½ E_C (√G_C − I)²`.  Appendix G puts it as "The
second moment bounds the loss without correction, since `(√(I+L) − I)² ⪯ L²`".

**Plan.**  Tier C outline, Part 5.5, row `UBMoments` ("`‖E_B L²‖ ≤ (25/3)a_B²`,
`‖E_B|L|³‖ ≤ (1000/3)a_B³`; pinching–Jensen, Chebyshev (FLAG-4 to FLAG-7)").  Also gap X17
and P4–P6 of the master plan.  No Part 4 resolution changes this module (R31 does not apply).
Source plan upper-bound outline, as follows.
* Part 5.2, module 18: the statement list.
* §2.0 G6 (pinching–Jensen with explicit supporting lines), G4 and G5.
* §2.6 B9b (`E_B g(L) = κ_g · 1`), B9c and B11 (the constants).
* §2.1 L8: the late loss of the middle program.
* Table 1.4: `c = 5d² − 1`, `r = 4d`, `a_B = d²/N`.

## Notation

`N = N' + 1` ports; `σ_N = sigmaW d (N' + 1)`; `ω = 1 ⊗ σ_N`; `L = Lop d N' = G_B − 1`;
`E_B = (middleData d N').expect` (it is `ptExp (middleData d N').sigma` by `rfl`);
`√G_B = (middleData d N').sqrtGram`; `Λ_τ = middleLam d N' z = (c·1 − r·Yᵀ)/N` at a point `z` of
the cone; `c = cW d`, `r = rexp d`; `a_B = aB d N' = d²/N`.

## Contents

* `aB`, with `aB_def`, `aB_nonneg` and `aB_pos`.
* `kappa d N' g = re Tr(ω g(L)) / d`: the scalar `κ_g` of B9b.
* Facts about `L`:
  * `one_kronecker_sigmaW_posSemidef`: `ω ⪰ 0`.
  * `neg_one_le_Lop` and `spectrum_Lop_ge`: `L ⪰ −1`, because `G_B ⪰ 0`.
  * `sqrtGram_eq_cfc_pf`: `√G_B = p(L)` with `p(x) = √(1+x)`.
  * `Lop_sq_eq_cfc`: `L² = cfc (x ↦ x²) L`.
* **B9b.**
  * `expect_cfc_eq`: `E_B g(L) = κ_g · 1`.
  * `expect_cfc_scalar`: the plan's complex form, `E_B g(L) = ((1/d) Tr(ω g(L))) · 1`.
  * `kappa_mono`, `kappa_nonneg` and `kappa_const`.
* **G6, pinching–Jensen.**
  * `pinching_jensen_le`: if an integrable `K` lies above every supporting line
    `g(l) + g'(l)(Λ_τ − l)` on the cone, then `re Tr(ω g(L)) ≤ re E Tr K_τ`.
  * `pinching_jensen`: the plan's form `re Tr(ω g(L)) ≤ re E Tr g(Λ_τ)`, for an integrable
    `g(Λ_τ)` and a function `g` with supporting lines.
* **B11.**
  * `kappa_sq_le`: `κ_{x²} ≤ c²/(3N²)`.
  * `kappa_abs_cube_le`: `κ_{|x|³} ≤ (8/3)c³/N³`.
  * `expect_L_sq_le`, `norm_expect_L_sq_le`: `E_B L² ⪯ (25/3)a_B² · 1`.
  * `expect_L_cube_le`, `norm_expect_L_cube_le`: `E_B |L|³ ⪯ (1000/3)a_B³ · 1`.
* **L8.**
  * `late_loss_middle_le`: `1 − E_B √G_B ⪯ (25/6)a_B² · 1`.
  * `late_loss_middle`: `‖1 − E_B √G_B‖ ≤ (25/6)a_B²`.
  * `expect_sqrtGram_middle`: `E_B √G_B = γ · 1` with `γ = kappa d N' TC.pf`.
  * `kappa_pf_nonneg`, `kappa_pf_le_one` and `one_sub_kappa_pf_le`: `0 ≤ γ ≤ 1` and
    `1 − γ ≤ (25/6)a_B²`.
* The proof helpers are in `UBMomentsA` (split off for length), namespace `UBMomentsAAux`:
  the supporting lines, the constants of B11, real scalar matrices, the abstract pinching
  step `trace_mul_cfc_le_of_supp`, and the moments of `Λ_τ` with the polynomial majorant
  `cubeMaj` of `|Λ_τ|³` (FLAG-6).

## Conventions

* Loewner bounds use complex scalars `((t : ℝ) : ℂ) • 1`, with `open scoped MatrixOrder`.
  Norms are the L2 operator norm (`Matrix.Norms.L2Operator`).
* `cfc f A` is the real functional calculus of `TCFunCalc`. It is `0` if `A` is not Hermitian.
* `wexp` is the Bochner expectation: a non-integrable integrand has expectation `0`.  For this
  reason pinching–Jensen takes integrability hypotheses (`WIntegrable`).

## Edge cases

* `d = 0` is excluded by `[NeZero d]`. It is needed for `L`, for `Tr σ_N = 1` and for `c > 0`.
* `N' = 0` (one port, `a_B = d²`) and `d = 1` (`c = r = 4`) are allowed.
* The abstract helpers hold for every finite index type, including the empty one.

## Deviations from the UB plan (module 18)

1. `pinching_jensen` takes the slope `g'` of the supporting lines as an explicit argument.  It
   also takes the integrability hypothesis `hint`: with the Bochner convention the plan's
   statement is false for a non-integrable `g(Λ_τ)`.
2. Added the majorant form `pinching_jensen_le`.  The cube bound uses it with the polynomial
   majorant `cubeMaj`, `|x|³ ≤ x²(2c/N − x)` for `x ≤ c/N` (FLAG-6).  So no integrability of
   `cfc |·|³ Λ_τ` is needed.
3. Added the real form `kappa`/`expect_cfc_eq` next to the plan's complex form
   `expect_cfc_scalar`.
4. Names: `aB d N'` for `d²/N`, `sigmaW d (N' + 1)` for `σ_N`, `middleLam d N'` for `Λ` and
   `(middleData d N').expect` for `E_B`.
5. Added the constant bounds `kappa_sq_le` and `kappa_abs_cube_le` (B11 before rounding), the
   norm forms of the master row, the Loewner form `late_loss_middle_le` of L8, and the facts the
   consumers need (below).
6. The module is split for length: the helpers are in `UBMomentsA`.  Consumers import
   `UBMoments` only.

## Consumers

* `UBCentered` uses the following.
  * `expect_cfc_eq` with `μ = kappa d N' TC.clip`.
  * `kappa_mono` and `kappa_const`: `|μ| ≤ 1/8` and the comparisons `E_B g(L) ⪯ E_B h(L)`.
  * `expect_L_sq_le` and `expect_L_cube_le`.
  * `spectrum_Lop_ge` and `sqrtGram_eq_cfc_pf`.
  * `aB`.
* `UBOneA` uses `late_loss_middle` (`δ₁ ≤ (25/6)a_B²`) and `expect_sqrtGram_middle` with
  `kappa_pf_nonneg`, `kappa_pf_le_one` and `one_sub_kappa_pf_le`.
-/

open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Indefinite.UB

noncomputable section

/-! ### The scale `a_B` and the scalar `κ_g` -/

/-- `a_B = d²/N` with `N = N' + 1` ports (UB table 1.4). -/
def aB (d N' : ℕ) : ℝ :=
  (d : ℝ) ^ 2 / ((N' : ℝ) + 1)

theorem aB_def (d N' : ℕ) : aB d N' = (d : ℝ) ^ 2 / ((N' : ℝ) + 1) :=
  rfl

theorem aB_nonneg (d N' : ℕ) : 0 ≤ aB d N' := by
  unfold aB
  positivity

theorem aB_pos (d N' : ℕ) [NeZero d] : 0 < aB d N' := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  unfold aB
  exact div_pos (pow_pos hd 2) (by positivity)

/-- **B9b.**  The scalar `κ_g = re Tr((1 ⊗ σ_N) g(L)) / d`.  By `expect_cfc_eq`,
`E_B g(L) = κ_g · 1`. -/
def kappa (d N' : ℕ) [NeZero d] (g : ℝ → ℝ) : ℝ :=
  (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sigmaW d (N' + 1)) * cfc g (Lop d N')).trace.re / (d : ℝ)

/-! ### Facts about `L` -/

section Moments

variable {d N' : ℕ} [NeZero d]

omit [NeZero d] in
/-- `ω = 1 ⊗ σ_N ⪰ 0` (`sigmaW_posDef`). -/
theorem one_kronecker_sigmaW_posSemidef :
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sigmaW d (N' + 1)).PosSemidef :=
  Matrix.PosSemidef.kronecker Matrix.PosSemidef.one (sigmaW_posDef d (N' + 1)).posSemidef

/-- `L = G_B − 1 ⪰ −1`, because `G_B ⪰ 0`. -/
theorem neg_one_le_Lop :
    -(1 : Matrix (Fin d × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ) ≤
      Lop d N' := by
  rw [Matrix.le_iff, Lop, sub_neg_eq_add, sub_add_cancel]
  exact (middleData d N').gram_posSemidef

/-- The eigenvalues of `L` are at least `−1` (the domain of `p(x) = √(1+x)`). -/
theorem spectrum_Lop_ge {x : ℝ} (hx : x ∈ spectrum ℝ (Lop d N')) : -1 ≤ x := by
  have h : ((-1 : ℝ) : ℂ) • (1 : Matrix (Fin d × (Fin (N' + 1) → Fin d))
      (Fin d × (Fin (N' + 1) → Fin d)) ℂ) ≤ Lop d N' := by
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul]
    exact neg_one_le_Lop
  exact (TC.smul_one_le_iff (Lop_isHermitian (d := d) (N' := N')) (-1)).1 h x hx

/-- `√G_B = p(L)` with `p(x) = √(1+x)` (`G_B = 1 + L`, `TC.cfc_one_add`). -/
theorem sqrtGram_eq_cfc_pf : (middleData d N').sqrtGram = cfc TC.pf (Lop d N') := by
  have h : (middleData d N').gram = 1 + Lop d N' := by
    rw [Lop]
    abel
  have h2 : cfc TC.pf (Lop d N') = cfc (fun x : ℝ => Real.sqrt (1 + x)) (Lop d N') := rfl
  rw [h2, (middleData d N').sqrtGram_eq, h,
    TC.cfc_one_add (Lop_isHermitian (d := d) (N' := N'))]

/-- `L² = cfc (x ↦ x²) L`. -/
theorem Lop_sq_eq_cfc : Lop d N' ^ 2 = cfc (fun x : ℝ => x ^ 2) (Lop d N') :=
  (UBMomentsAAux.cfc_sq_eq Lop_isHermitian).symm

/-! ### B9b: `E_B g(L)` is scalar -/

/-- **B9b.**  `E_B g(L) = κ_g · 1`.  This is `ptExp_eq_ofReal_smul_one_of_tpow`, with the
covariance of `σ_N` (`middleData_sigma_commute_tpow`) and of `g(L)` (`cfc_Lop_invariant'`). -/
theorem expect_cfc_eq (g : ℝ → ℝ) :
    (middleData d N').expect (cfc g (Lop d N')) =
      ((kappa d N' g : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have h : (middleData d N').expect (cfc g (Lop d N')) =
      ptExp (middleData d N').sigma (cfc g (Lop d N')) := rfl
  rw [h, ptExp_eq_ofReal_smul_one_of_tpow (middleData d N').sigma_isHermitian
    (TC.cfc_isHermitian g (Lop d N')) (fun U hU => middleData_sigma_commute_tpow hU)
    (fun U hU => cfc_Lop_invariant' g hU), middleData_sigma]
  rfl

/-- **B9b, the plan's form** `E_B g(L) = ((1/d) Tr((1 ⊗ σ_N) g(L))) · 1`
(`ptExp_scalar_of_tpow`). -/
theorem expect_cfc_scalar (g : ℝ → ℝ) :
    (middleData d N').expect (cfc g (Lop d N')) =
      ((1 / (d : ℂ)) * (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sigmaW d (N' + 1)) *
        cfc g (Lop d N')).trace) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have h : (middleData d N').expect (cfc g (Lop d N')) =
      ptExp (middleData d N').sigma (cfc g (Lop d N')) := rfl
  rw [h, ptExp_scalar_of_tpow (σ := (middleData d N').sigma) (K := cfc g (Lop d N'))
    (fun U hU => middleData_sigma_commute_tpow hU) (fun U hU => cfc_Lop_invariant' g hU),
    middleData_sigma, one_div_mul_eq_div]

/-- `κ` is monotone on the spectrum of `L` (`TC.cfc_le_cfc_of_le`, `TC.re_trace_mul_le`). -/
theorem kappa_mono {g h : ℝ → ℝ} (hgh : ∀ x ∈ spectrum ℝ (Lop d N'), g x ≤ h x) :
    kappa d N' g ≤ kappa d N' h := by
  unfold kappa
  exact div_le_div_of_nonneg_right
    (TC.re_trace_mul_le one_kronecker_sigmaW_posSemidef (TC.cfc_le_cfc_of_le hgh))
    (Nat.cast_nonneg _)

/-- `κ_g ≥ 0` when `g ≥ 0` on the spectrum of `L`. -/
theorem kappa_nonneg {g : ℝ → ℝ} (hg : ∀ x ∈ spectrum ℝ (Lop d N'), 0 ≤ g x) :
    0 ≤ kappa d N' g := by
  have h := TC.re_trace_mul_le (one_kronecker_sigmaW_posSemidef (d := d) (N' := N'))
    (Matrix.nonneg_iff_posSemidef.2 (TC.cfc_posSemidef hg))
  rw [mul_zero, Matrix.trace_zero, Complex.zero_re] at h
  unfold kappa
  exact div_nonneg h (Nat.cast_nonneg _)

/-- `κ` of a constant is that constant.

Proof sketch.  `cfc (fun _ => t) L = t · 1` (`TC.cfc_const_eq Lop_isHermitian`).  Then
`Tr(1 ⊗ σ_N) = d · Tr σ_N = d` (`Matrix.trace_kronecker`, `Matrix.trace_one`,
`Fintype.card_fin`, `trace_sigmaW`), so `κ = re(t d)/d = t` (`d ≠ 0`). -/
theorem kappa_const (t : ℝ) : kappa d N' (fun _ => t) = t := by
  unfold kappa
  rw [TC.cfc_const_eq (Lop_isHermitian (d := d) (N' := N')) t, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin, trace_sigmaW,
    mul_one, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_div_cancel_right₀ t (Nat.cast_ne_zero.2 (NeZero.ne d))

/-! ### G6: pinching–Jensen -/

/-- **G6, majorant form.**  Let `K` be an integrable family of `d × d` matrices that lies above
every supporting line `g(l) + g'(l)(Λ_τ − l)` on the cone.  Then
`re Tr((1 ⊗ σ_N) g(L)) ≤ re E Tr K_τ`.

Proof sketch.  Put `ω = 1 ⊗ σ_N` (`one_kronecker_sigmaW_posSemidef`, `omega_commute_Lop`) and
`M = Φ(K)`.
1. For every `l`, `Φ` maps the affine family `g(l) + g'(l)(Λ_τ − l)` to `g(l) + g'(l)(L − l)`
   (`Phi_add`, `Phi_smul`, `Phi_sub`, `Phi_const`, `Lop_eq_Phi`).  It is integrable by
   `wIntegrable_middleLam` and `WIntegrable.const`.
2. `Phi_mono` then gives `g(l) + g'(l)(L − l) ⪯ Φ(K)`.
3. `UBMomentsAAux.trace_mul_cfc_le_of_supp` gives `re Tr(ω g(L)) ≤ re Tr(ω Φ(K))`.
4. `trace_omega_Phi hK` gives `Tr(ω Φ(K)) = E Tr K_τ`. -/
theorem pinching_jensen_le (g g' : ℝ → ℝ) {K : HE d → Matrix (Fin d) (Fin d) ℂ}
    (hK : WIntegrable K)
    (hKsupp : ∀ z ∈ posCone d, ∀ l : ℝ,
      (g l : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
          (g' l : ℂ) • (middleLam d N' z - (l : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) ≤ K z) :
    (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sigmaW d (N' + 1)) * cfc g (Lop d N')).trace.re ≤
      (wexp fun z : HE d => (K z).trace).re := by
  have hM : ∀ l ∈ spectrum ℝ (Lop d N'),
      (g l : ℂ) • (1 : Matrix (Fin d × (Fin (N' + 1) → Fin d))
          (Fin d × (Fin (N' + 1) → Fin d)) ℂ) +
        (g' l : ℂ) • (Lop d N' - (l : ℂ) • (1 : Matrix (Fin d × (Fin (N' + 1) → Fin d))
          (Fin d × (Fin (N' + 1) → Fin d)) ℂ)) ≤ Phi d N' K := by
    intro l _
    have hsub_int : WIntegrable fun z : HE d =>
        middleLam d N' z - (l : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) :=
      wIntegrable_middleLam.sub (WIntegrable.const _)
    have hA_int : WIntegrable fun z : HE d =>
        (g l : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
          (g' l : ℂ) • (middleLam d N' z - (l : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :=
      (WIntegrable.const _).add (hsub_int.const_smul _)
    have hPhiA : Phi d N' (fun z : HE d =>
        (g l : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
          (g' l : ℂ) • (middleLam d N' z - (l : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))) =
        (g l : ℂ) • (1 : Matrix (Fin d × (Fin (N' + 1) → Fin d))
            (Fin d × (Fin (N' + 1) → Fin d)) ℂ) +
          (g' l : ℂ) • (Lop d N' - (l : ℂ) • (1 : Matrix (Fin d × (Fin (N' + 1) → Fin d))
            (Fin d × (Fin (N' + 1) → Fin d)) ℂ)) := by
      rw [Phi_add (WIntegrable.const _) (hsub_int.const_smul _), Phi_smul, Phi_smul,
        Phi_sub wIntegrable_middleLam (WIntegrable.const _), Phi_smul, Phi_one, ← Lop_eq_Phi]
    rw [← hPhiA]
    exact Phi_mono hA_int hK fun z hz => hKsupp z hz l
  have hle := UBMomentsAAux.trace_mul_cfc_le_of_supp Lop_isHermitian
    one_kronecker_sigmaW_posSemidef omega_commute_Lop g g' hM
  rwa [trace_omega_Phi hK] at hle

/-- **G6, the plan's form.**  Let `g` have the supporting lines `g(l) + g'(l)(x − l) ≤ g(x)`,
and let `g(Λ_τ)` be integrable.  Then `re Tr((1 ⊗ σ_N) g(L)) ≤ re E Tr g(Λ_τ)`.  This is
`pinching_jensen_le` with `K = g(Λ_τ)` and `UBMomentsAAux.affine_le_cfc`. -/
theorem pinching_jensen (g g' : ℝ → ℝ) (hsupp : ∀ l x : ℝ, g l + g' l * (x - l) ≤ g x)
    (hint : WIntegrable fun z : HE d => cfc g (middleLam d N' z)) :
    (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ sigmaW d (N' + 1)) * cfc g (Lop d N')).trace.re ≤
      (wexp fun z : HE d => (cfc g (middleLam d N' z)).trace).re :=
  pinching_jensen_le g g' hint fun z _ l =>
    UBMomentsAAux.affine_le_cfc (middleLam_isHermitian z) l fun x _ => hsupp l x

/-! ### B11: the second and third moments of `L` -/

/-- **B11, second moment.**  `κ_{x²} ≤ c²/(3N²)`.

Proof sketch.  Apply `pinching_jensen_le` with `g(x) = x²`, `g'(l) = 2l`, `K = Λ_τ²`:
* integrability is `UBMomentsAAux.wIntegrable_middleLam_sq`;
* the supporting lines come from `UBMomentsAAux.affine_le_cfc`, `UBMomentsAAux.sq_supp` and
  `UBMomentsAAux.cfc_sq_eq (middleLam_isHermitian z)`.

Then `UBMomentsAAux.re_wexp_trace_middleLam_sq_le`, and divide by `d > 0` (`div_le_iff₀`). -/
theorem kappa_sq_le :
    kappa d N' (fun x : ℝ => x ^ 2) ≤ cW d ^ 2 / (3 * ((N' : ℝ) + 1) ^ 2) := by
  have h1 := pinching_jensen_le (d := d) (N' := N') (fun x : ℝ => x ^ 2) (fun l : ℝ => 2 * l)
    UBMomentsAAux.wIntegrable_middleLam_sq fun z _ l => by
      have h := UBMomentsAAux.affine_le_cfc (middleLam_isHermitian (d := d) (N' := N') z)
        (g := fun x : ℝ => x ^ 2) (g' := fun l : ℝ => 2 * l) l
        (fun x _ => UBMomentsAAux.sq_supp l x)
      rwa [UBMomentsAAux.cfc_sq_eq (middleLam_isHermitian z)] at h
  have h2 := h1.trans (UBMomentsAAux.re_wexp_trace_middleLam_sq_le (d := d) (N' := N'))
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  unfold kappa
  rw [div_le_iff₀ hd]
  refine h2.trans_eq ?_
  ring

/-- **B11, third moment.**  `κ_{|x|³} ≤ (8/3) c³/N³`.

Proof sketch.  Apply `pinching_jensen_le` with `g(x) = |x|³`, `g'(l) = 3 l |l|` and the
polynomial majorant `K = UBMomentsAAux.cubeMaj d N'`:
* integrability is `UBMomentsAAux.wIntegrable_cubeMaj`;
* on the cone, `UBMomentsAAux.affine_le_cfc` with `UBMomentsAAux.abs_cube_supp` gives the
  supporting line below `|Λ_τ|³`, and `UBMomentsAAux.cfc_abs_cube_le_cubeMaj` gives
  `|Λ_τ|³ ⪯ K`.

Then `UBMomentsAAux.re_wexp_trace_cubeMaj_le`, and divide by `d > 0`. -/
theorem kappa_abs_cube_le :
    kappa d N' (fun x : ℝ => |x| ^ 3) ≤ 8 / 3 * cW d ^ 3 / ((N' : ℝ) + 1) ^ 3 := by
  have h1 := pinching_jensen_le (d := d) (N' := N') (fun x : ℝ => |x| ^ 3)
    (fun l : ℝ => 3 * (l * |l|)) UBMomentsAAux.wIntegrable_cubeMaj fun z hz l =>
      (UBMomentsAAux.affine_le_cfc (middleLam_isHermitian (d := d) (N' := N') z)
        (g := fun x : ℝ => |x| ^ 3) (g' := fun l : ℝ => 3 * (l * |l|)) l
        (fun x _ => UBMomentsAAux.abs_cube_supp l x)).trans
        (UBMomentsAAux.cfc_abs_cube_le_cubeMaj hz)
  have h2 := h1.trans (UBMomentsAAux.re_wexp_trace_cubeMaj_le (d := d) (N' := N'))
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  unfold kappa
  rw [div_le_iff₀ hd]
  refine h2.trans_eq ?_
  ring

/-- **B11 / `eq:upper-moment`, `j = 2`.**  `E_B L² ⪯ (25/3) a_B² · 1`. -/
theorem expect_L_sq_le :
    (middleData d N').expect (Lop d N' ^ 2) ≤
      ((25 / 3 * aB d N' ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [Lop_sq_eq_cfc, expect_cfc_eq]
  exact UBMomentsAAux.ofReal_smul_one_le
    (kappa_sq_le.trans (UBMomentsAAux.sq_scale_le (by positivity) (UBMomentsAAux.cW_sq_le d)))

/-- **B11 / `eq:upper-moment`, `j = 3`.**  `E_B |L|³ ⪯ (1000/3) a_B³ · 1`. -/
theorem expect_L_cube_le :
    (middleData d N').expect (cfc (fun x : ℝ => |x| ^ 3) (Lop d N')) ≤
      ((1000 / 3 * aB d N' ^ 3 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [expect_cfc_eq]
  exact UBMomentsAAux.ofReal_smul_one_le
    (kappa_abs_cube_le.trans
      (UBMomentsAAux.cube_scale_le (by positivity) (UBMomentsAAux.cW_cube_le d)))

/-- The master plan's norm form of `expect_L_sq_le`: `‖E_B L²‖ ≤ (25/3) a_B²`. -/
theorem norm_expect_L_sq_le :
    ‖(middleData d N').expect (Lop d N' ^ 2)‖ ≤ 25 / 3 * aB d N' ^ 2 := by
  rw [Lop_sq_eq_cfc, expect_cfc_eq]
  exact UBMomentsAAux.norm_ofReal_smul_one_le (kappa_nonneg fun x _ => sq_nonneg x)
    (kappa_sq_le.trans (UBMomentsAAux.sq_scale_le (by positivity) (UBMomentsAAux.cW_sq_le d)))

/-- The master plan's norm form of `expect_L_cube_le`: `‖E_B |L|³‖ ≤ (1000/3) a_B³`. -/
theorem norm_expect_L_cube_le :
    ‖(middleData d N').expect (cfc (fun x : ℝ => |x| ^ 3) (Lop d N'))‖ ≤
      1000 / 3 * aB d N' ^ 3 := by
  rw [expect_cfc_eq]
  exact UBMomentsAAux.norm_ofReal_smul_one_le
    (kappa_nonneg fun x _ => pow_nonneg (abs_nonneg x) 3)
    (kappa_abs_cube_le.trans
      (UBMomentsAAux.cube_scale_le (by positivity) (UBMomentsAAux.cW_cube_le d)))

/-! ### L8: the late loss of the middle program -/

/-- **L8, Loewner form.**  `1 − E_B √G_B ⪯ (25/6) a_B² · 1`.  `PortData.late_loss_le` gives
`1 − E_B √G_B ⪯ ½ E_B (G_B − 1)²`, where `G_B − 1 = L` by definition; then
`expect_L_sq_le`. -/
theorem late_loss_middle_le :
    1 - (middleData d N').expect (middleData d N').sqrtGram ≤
      ((25 / 6 * aB d N' ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have h1 := (middleData d N').late_loss_le
  have h2 : (middleData d N').gram - 1 = Lop d N' := rfl
  have h3 : kappa d N' (fun x : ℝ => x ^ 2) ≤ 25 / 3 * aB d N' ^ 2 :=
    kappa_sq_le.trans (UBMomentsAAux.sq_scale_le (by positivity) (UBMomentsAAux.cW_sq_le d))
  have h4 : (1 / 2 : ℂ) * ((kappa d N' (fun x : ℝ => x ^ 2) : ℝ) : ℂ) =
      ((kappa d N' (fun x : ℝ => x ^ 2) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h2, Lop_sq_eq_cfc, expect_cfc_eq, smul_smul, h4] at h1
  exact h1.trans (UBMomentsAAux.ofReal_smul_one_le (by linarith))

/-- `E_B √G_B = γ · 1` with `γ = κ_p = kappa d N' TC.pf` (`sqrtGram_eq_cfc_pf`,
`expect_cfc_eq`). -/
theorem expect_sqrtGram_middle :
    (middleData d N').expect (middleData d N').sqrtGram =
      ((kappa d N' TC.pf : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [sqrtGram_eq_cfc_pf]
  exact expect_cfc_eq TC.pf

/-- `γ ≥ 0`, since `p ≥ 0`. -/
theorem kappa_pf_nonneg : 0 ≤ kappa d N' TC.pf :=
  kappa_nonneg fun _ _ => Real.sqrt_nonneg _

/-- `γ ≤ 1` (`PortData.expect_sqrtGram_le_one`). -/
theorem kappa_pf_le_one : kappa d N' TC.pf ≤ 1 := by
  have h := (middleData d N').expect_sqrtGram_le_one
  rw [expect_sqrtGram_middle] at h
  refine UBMomentsAAux.le_of_ofReal_smul_one_le
    (⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ : Fin d) ?_
  rw [Complex.ofReal_one, one_smul]
  exact h

/-- `1 − γ ≤ (25/6) a_B²` (`late_loss_middle_le`). -/
theorem one_sub_kappa_pf_le : 1 - kappa d N' TC.pf ≤ 25 / 6 * aB d N' ^ 2 := by
  have h := late_loss_middle_le (d := d) (N' := N')
  rw [expect_sqrtGram_middle] at h
  refine UBMomentsAAux.le_of_ofReal_smul_one_le
    (⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ : Fin d) ?_
  rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  exact h

/-- **L8** (UB §2.1, plan module 18 `late_loss_middle`).  `‖1 − E_B √G_B‖ ≤ (25/6) a_B²`.  It
is `δ₁` of the one-`A` circuit (UB §2.10, `UBOneA`). -/
theorem late_loss_middle :
    ‖1 - (middleData d N').expect (middleData d N').sqrtGram‖ ≤ 25 / 6 * aB d N' ^ 2 := by
  have h : (1 : Matrix (Fin d) (Fin d) ℂ) - ((kappa d N' TC.pf : ℝ) : ℂ) • 1 =
      ((1 - kappa d N' TC.pf : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  rw [expect_sqrtGram_middle, h]
  exact UBMomentsAAux.norm_ofReal_smul_one_le (sub_nonneg.2 kappa_pf_le_one) one_sub_kappa_pf_le

end Moments

end

end Indefinite.UB
