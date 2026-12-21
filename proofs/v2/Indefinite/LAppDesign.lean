import Indefinite.LAppDesignA

/-!
# The classical-shadow estimator on a finite 3-design ([H8])

**Paper.** Appendix E (`app:sampling`).

Subsection `app:record`:
* "At each ordinary call toss a fair coin. On heads, measure `u, v` separately using the Haar
  POVM `n|g⟩⟨g| dg` and store the estimate `X_g = (n+1)|g⟩⟨g| - I`."
* The estimates at `B` are conjugated ("a common `v` list, conjugating the estimates at `B`").
* "Each estimate has trace one."

Subsection `app:counts`:
* "the scalar `z†X_i z` (zero unless sampled) has magnitude at most `n`, conditional mean half
  the corresponding subnormalized probability in direction `z`, and conditional second moment
  `O(1)`";
* this uses `∫ n⟨ρ⟩_g |⟨z|g⟩|⁴ dg = (2 Tr ρ + 4⟨ρ⟩_z)/((n+1)(n+2))`;
* the telescoping step uses `X_i² ⪯ (n-1)X_i + nI`.

**Plan.** lower-bound appendix outline:
* §5.1, module `LAppDesign`;
* claim [H8], proved in §2.D;
* decision (D-a) and flag FL35.

Tier C outline: Part 5.6 and Part 6, row X10.

Consumers:
* `LAppRecord`: the sample isometry of Def D.4 (`Design.measIso`, `Design.kraus`);
* `LAppGoodSamples`: [H9];
* `LAppTelescoping`: [H10], via `shadow_mul_self`;
* `LAppSampleChange`: [H28], the 1-design identities `Design.povm_sum` and
  `Design.moment1_mat` for `D` and `D.conj`.

## Setting

Decision (D-a) replaces the Haar POVM by the finite POVM `{n wₖ |gₖ⟩⟨gₖ|}` of a weighted
3-design `D : Design ι` (from `LAppDesignA`). The statements hold for every design, and
`Design.std ι` is a fixed one.

Conventions:
* vectors are functions `ι → ℂ`;
* `|g⟩⟨g|` is `vecMulVec g (star g)`;
* `⟨g|A|g⟩` is `star g ⬝ᵥ (A *ᵥ g)`;
* `n = Fintype.card ι`.

The weight of outcome `k` on a (subnormalized) state `ρ` is `n wₖ ⟨gₖ|ρ|gₖ⟩ = Tr(Eₖ ρ)`
(`Design.trace_povm_mul`).

## Main declarations

* `shadow g`: the estimator `X_g = (n+1)|g⟩⟨g| - I`. Its properties:
  * `trace_shadow`, `shadow_isHermitian`, `shadow_quad`;
  * `shadow_star`: `X_ḡ = X_gᵀ`;
  * `shadow_mul_self`: `X² = (n-1)X + nI`;
  * `neg_one_le_shadow`, `shadow_le`: `-I ⪯ X_g ⪯ nI` in the Loewner order;
  * `abs_shadow_le`: `|y†X_g y| ≤ n‖y‖²`.
* Moments of a design: `Design.moment1`, `Design.moment2` and their matrix forms
  `Design.moment1_mat`, `Design.moment2_mat`; `Design.sum_w`, `Design.sum_prob`,
  `Design.quartic_moment`.
* The measurement: the POVM `Design.povm`, the Lüders Kraus operators `Design.kraus`, and the
  measurement isometry `Design.measIso : ℂ^ι → ℂ^ι ⊗ ℂ^K`, which records the outcome in a new
  register.
* [H8]:
  * `Design.shadow_mean`: `∑ₖ n wₖ ⟨ρ⟩_{gₖ} X_{gₖ} = ρ`, with the real form
    `Design.shadow_mean_re`;
  * `Design.shadow_second`: `≤ 3‖y‖⁴ Tr ρ`, with the exact value `Design.shadow_second_eq`.
* The conjugate design `Design.conj` and `Design.shadow_mean_conj`, for the conjugated
  estimates `X_ḡ` recorded at `B`.
-/

open scoped ComplexOrder MatrixOrder Matrix
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### The estimator `X_g` -/

section Shadow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The classical-shadow estimator `X_g = (n + 1)|g⟩⟨g| - I`, with `n = card ι` (paper,
`app:record`; plan §5.1 `def shadow`). -/
def shadow (g : ι → ℂ) : CMatrix ι :=
  ((Fintype.card ι : ℂ) + 1) • vecMulVec g (star g) - 1

/-- The quadratic form of the estimator:
`y†X_g y = (n+1) ⟨y|g⟩⟨g|y⟩ - ⟨y|y⟩ = (n+1)|⟨g|y⟩|² - ‖y‖²`. -/
theorem shadow_quad (g y : ι → ℂ) :
    star y ⬝ᵥ (shadow g *ᵥ y) =
      ((Fintype.card ι : ℂ) + 1) * ((star y ⬝ᵥ g) * (star g ⬝ᵥ y)) - star y ⬝ᵥ y := by
  simp only [shadow, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

/-- The estimator is Hermitian, so `y†X_g y` is real. -/
theorem shadow_isHermitian (g : ι → ℂ) : (shadow g).IsHermitian := by
  show (shadow g)ᴴ = shadow g
  rw [shadow, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_vecMulVec,
    Matrix.conjTranspose_one, star_star]
  congr 2
  simp

/-- "Each estimate has trace one" (`app:record`; plan §5.1 `trace_shadow`). -/
theorem trace_shadow {g : ι → ℂ} (hg : star g ⬝ᵥ g = 1) : (shadow g).trace = 1 := by
  rw [shadow, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_vecMulVec, Matrix.trace_one,
    dotProduct_comm, hg, smul_eq_mul, mul_one]
  ring

/-- The estimator of the conjugate vector is the transpose: `X_ḡ = X_gᵀ` (the conjugated
estimates of the common `v` list at `B`, `app:record`). -/
theorem shadow_star (g : ι → ℂ) : shadow (star g) = (shadow g)ᵀ := by
  simp only [shadow, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_vecMulVec, star_star]

/-! ### Auxiliary lemmas (namespace `LAppDesignAux`) -/

theorem LAppDesignAux.vecMulVec_self_mul_self {g : ι → ℂ} (hg : star g ⬝ᵥ g = 1) :
    vecMulVec g (star g) * vecMulVec g (star g) = vecMulVec g (star g) := by
  rw [Matrix.vecMulVec_mul_vecMulVec, hg, one_smul]

theorem LAppDesignAux.vecMulVec_self_conjTranspose (g : ι → ℂ) :
    (vecMulVec g (star g))ᴴ = vecMulVec g (star g) := by
  rw [Matrix.conjTranspose_vecMulVec, star_star]

theorem LAppDesignAux.projQ_posSemidef {g : ι → ℂ} (hg : star g ⬝ᵥ g = 1) :
    ((1 : CMatrix ι) - vecMulVec g (star g)).PosSemidef := by
  have hQQ : ((1 : CMatrix ι) - vecMulVec g (star g))ᴴ *
      ((1 : CMatrix ι) - vecMulVec g (star g)) = (1 : CMatrix ι) - vecMulVec g (star g) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      LAppDesignAux.vecMulVec_self_conjTranspose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, LAppDesignAux.vecMulVec_self_mul_self hg, sub_self, sub_zero]
  have h := Matrix.posSemidef_conjTranspose_mul_self ((1 : CMatrix ι) - vecMulVec g (star g))
  rwa [hQQ] at h

theorem LAppDesignAux.quad_vecMulVec (g y : ι → ℂ) :
    star y ⬝ᵥ (vecMulVec g (star g) *ᵥ y) = (star y ⬝ᵥ g) * (star g ⬝ᵥ y) := by
  simp only [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
  ring

theorem LAppDesignAux.quad_proj (g y : ι → ℂ) :
    star g ⬝ᵥ (vecMulVec y (star y) *ᵥ g) = (star y ⬝ᵥ g) * (star g ⬝ᵥ y) := by
  rw [LAppDesignAux.quad_vecMulVec]
  ring

theorem LAppDesignAux.quad_P_nonneg (g y : ι → ℂ) : 0 ≤ (star y ⬝ᵥ g) * (star g ⬝ᵥ y) := by
  have h := (Matrix.posSemidef_vecMulVec_self_star g).dotProduct_mulVec_nonneg y
  rwa [LAppDesignAux.quad_vecMulVec] at h

theorem LAppDesignAux.quad_Q_nonneg {g : ι → ℂ} (hg : star g ⬝ᵥ g = 1) (y : ι → ℂ) :
    0 ≤ star y ⬝ᵥ y - (star y ⬝ᵥ g) * (star g ⬝ᵥ y) := by
  have h := (LAppDesignAux.projQ_posSemidef hg).dotProduct_mulVec_nonneg y
  rwa [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, LAppDesignAux.quad_vecMulVec] at h

theorem LAppDesignAux.card_pos_of_unit {g : ι → ℂ} (hg : star g ⬝ᵥ g = 1) :
    0 < Fintype.card ι := by
  have h : ∑ i, star g i * g i ≠ 0 := by
    change star g ⬝ᵥ g ≠ 0
    rw [hg]
    exact one_ne_zero
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact Fintype.card_pos_iff.2 ⟨i⟩

theorem LAppDesignAux.re_natCast_add_one_mul (n : ℕ) (z : ℂ) :
    (((n : ℂ) + 1) * z).re = ((n : ℝ) + 1) * z.re := by
  simp [Complex.mul_re]

theorem LAppDesignAux.natCast_add_one_nonneg (n : ℕ) : (0 : ℂ) ≤ (n : ℂ) + 1 := by
  have h : (((n : ℝ) + 1 : ℝ) : ℂ) = (n : ℂ) + 1 := by simp
  rw [← h]
  exact Complex.zero_le_real.2 (by positivity)

theorem LAppDesignAux.quad_shadow_im (g y : ι → ℂ) : (star y ⬝ᵥ (shadow g *ᵥ y)).im = 0 := by
  exact (shadow_isHermitian g).im_star_dotProduct_mulVec_self y

theorem LAppDesignAux.re_cast_mul_cast_mul (n : ℕ) (w : ℝ) (q : ℂ) :
    ((n : ℂ) * (w : ℂ) * q).re = (n : ℝ) * w * q.re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem LAppDesignAux.re_mul_sq_of_im_eq_zero (c z : ℂ) (hz : z.im = 0) :
    (c * z ^ 2).re = c.re * z.re ^ 2 := by
  simp only [sq, Complex.mul_re, Complex.mul_im, hz]
  ring

theorem LAppDesignAux.quad_single (g : ι → ℂ) (i j : ι) :
    star g ⬝ᵥ (Matrix.single j i (1 : ℂ) *ᵥ g) = g i * star (g j) := by
  rw [LAppDesignAux.quad_eq_trace, Matrix.trace_mul_single, Matrix.vecMulVec_apply]
  simp

theorem LAppDesignAux.trace_vecMulVec_self (y : ι → ℂ) :
    (vecMulVec y (star y)).trace = star y ⬝ᵥ y := by
  rw [Matrix.trace_vecMulVec, dotProduct_comm]

theorem LAppDesignAux.trace_mul_vecMulVec_self (ρ : CMatrix ι) (y : ι → ℂ) :
    (ρ * vecMulVec y (star y)).trace = star y ⬝ᵥ (ρ *ᵥ y) := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

/-- `‖y‖² ⟨y|ρ|y⟩ ≤ ‖y‖⁴ Tr ρ` for `ρ ⪰ 0`, in the form `0 ≤ s (s Tr ρ - ⟨y|ρ|y⟩)`. -/
theorem LAppDesignAux.key_ineq {ρ : CMatrix ι} (hρ : ρ.PosSemidef) (y : ι → ℂ) :
    0 ≤ (star y ⬝ᵥ y) * ((star y ⬝ᵥ y) * ρ.trace - star y ⬝ᵥ (ρ *ᵥ y)) := by
  have hs : star (star y ⬝ᵥ y) = star y ⬝ᵥ y := (star_dotProduct y y).symm
  have hYY : vecMulVec y (star y) * vecMulVec y (star y) =
      (star y ⬝ᵥ y) • vecMulVec y (star y) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  have hMh : ((star y ⬝ᵥ y) • (1 : CMatrix ι) - vecMulVec y (star y))ᴴ =
      (star y ⬝ᵥ y) • (1 : CMatrix ι) - vecMulVec y (star y) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hs,
      LAppDesignAux.vecMulVec_self_conjTranspose]
  have hMM : ((star y ⬝ᵥ y) • (1 : CMatrix ι) - vecMulVec y (star y)) *
      ((star y ⬝ᵥ y) • (1 : CMatrix ι) - vecMulVec y (star y)) =
      (star y ⬝ᵥ y) • ((star y ⬝ᵥ y) • (1 : CMatrix ι) - vecMulVec y (star y)) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hYY]
    module
  have hT : (((star y ⬝ᵥ y) • (1 : CMatrix ι) - vecMulVec y (star y)) * ρ *
      ((star y ⬝ᵥ y) • (1 : CMatrix ι) - vecMulVec y (star y))).trace =
      (star y ⬝ᵥ y) * ((star y ⬝ᵥ y) * ρ.trace - star y ⬝ᵥ (ρ *ᵥ y)) := by
    rw [Matrix.trace_mul_cycle, hMM, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      ← LAppDesignAux.quad_eq_trace y ρ, smul_eq_mul, smul_eq_mul]
  have hpsd := hρ.conjTranspose_mul_mul_same
    ((star y ⬝ᵥ y) • (1 : CMatrix ι) - vecMulVec y (star y))
  rw [hMh] at hpsd
  rw [← hT]
  exact hpsd.trace_nonneg

/-- The real inequality behind `Design.shadow_second`. -/
theorem LAppDesignAux.final_ineq (n : ℕ) (s T r : ℝ) (hs : 0 ≤ s) (hT : 0 ≤ T)
    (hkey : 0 ≤ s * (s * T - r)) :
    ((n : ℂ) * ((s : ℂ) ^ 2 * (T : ℂ) + 2 * (s : ℂ) * (r : ℂ)) / ((n : ℂ) + 2)).re ≤
      3 * s ^ 2 * T := by
  have e : (n : ℂ) * ((s : ℂ) ^ 2 * (T : ℂ) + 2 * (s : ℂ) * (r : ℂ)) / ((n : ℂ) + 2) =
      (((n : ℝ) * (s ^ 2 * T + 2 * s * r) / ((n : ℝ) + 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, Complex.ofReal_re, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hkey, mul_nonneg (mul_nonneg hs hs) hT]


/-- `X_g² = (n-1) X_g + n I` for a unit vector `g` (plan [H10](2); the telescoping step of
`app:counts`). -/
theorem shadow_mul_self {g : ι → ℂ} (hg : star g ⬝ᵥ g = 1) :
    shadow g * shadow g = ((Fintype.card ι : ℂ) - 1) • shadow g + (Fintype.card ι : ℂ) • 1 := by
  have hPP := LAppDesignAux.vecMulVec_self_mul_self hg
  simp only [shadow, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hPP,
    Matrix.one_mul, Matrix.mul_one]
  module

/-- `X_g ⪰ -I` in the Loewner order, because `X_g + I = (n+1)|g⟩⟨g| ⪰ 0`. No hypothesis on `g`
is needed. -/
theorem neg_one_le_shadow (g : ι → ℂ) : -(1 : CMatrix ι) ≤ shadow g := by
  rw [Matrix.le_iff]
  have h : shadow g - -(1 : CMatrix ι) =
      ((Fintype.card ι : ℂ) + 1) • vecMulVec g (star g) := by
    rw [shadow, sub_neg_eq_add, sub_add_cancel]
  rw [h]
  exact (Matrix.posSemidef_vecMulVec_self_star g).smul
    (LAppDesignAux.natCast_add_one_nonneg _)

/-- `X_g ⪯ n I` in the Loewner order for a unit vector `g`, because
`n I - X_g = (n+1)(I - |g⟩⟨g|) ⪰ 0`. -/
theorem shadow_le {g : ι → ℂ} (hg : star g ⬝ᵥ g = 1) :
    shadow g ≤ (Fintype.card ι : ℂ) • (1 : CMatrix ι) := by
  rw [Matrix.le_iff]
  have h : (Fintype.card ι : ℂ) • (1 : CMatrix ι) - shadow g =
      ((Fintype.card ι : ℂ) + 1) • ((1 : CMatrix ι) - vecMulVec g (star g)) := by
    rw [shadow]
    module
  rw [h]
  exact (LAppDesignAux.projQ_posSemidef hg).smul (LAppDesignAux.natCast_add_one_nonneg _)

/-- **Pointwise bound** (plan [H8](5); §5.1 `abs_shadow_le`). For a unit vector `g` and any
vector `y`, `|y†X_g y| ≤ n ‖y‖²`, since `y†X_g y = (n+1)|⟨g|y⟩|² - ‖y‖² ∈ [-‖y‖², n‖y‖²]`
(here `n ≥ 1`, because a unit vector exists). For a unit `z` this is the paper's
`|z†X_g z| ≤ n`. -/
theorem abs_shadow_le {g : ι → ℂ} (hg : star g ⬝ᵥ g = 1) (y : ι → ℂ) :
    |(star y ⬝ᵥ (shadow g *ᵥ y)).re| ≤ (Fintype.card ι : ℝ) * (star y ⬝ᵥ y).re := by
  have hn : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (LAppDesignAux.card_pos_of_unit hg)
  have hq := Complex.nonneg_iff.1 (LAppDesignAux.quad_P_nonneg g y)
  have hQ := Complex.nonneg_iff.1 (LAppDesignAux.quad_Q_nonneg hg y)
  rw [Complex.sub_re] at hQ
  rw [shadow_quad, Complex.sub_re, LAppDesignAux.re_natCast_add_one_mul, abs_le]
  constructor <;>
    nlinarith [mul_nonneg (sub_nonneg.2 hn) hq.1, mul_nonneg (sub_nonneg.2 hn) hQ.1, hQ.1, hq.1]

end Shadow

/-! ### The measurement defined by a design -/

namespace Design

section Defs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Design ι)

omit [DecidableEq ι] in
/-- `⟨ḡ|B|ḡ⟩ = ⟨g|Bᵀ|g⟩`: moments of the conjugate vectors are moments of transposes. -/
theorem quad_star (g : ι → ℂ) (B : CMatrix ι) :
    star (star g) ⬝ᵥ (B *ᵥ star g) = star g ⬝ᵥ (Bᵀ *ᵥ g) := by
  rw [star_star]
  conv_rhs => rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-- The conjugate family `{wₖ, ḡₖ}` satisfies the third-moment identity too, because
`Π_sym^{(3)}` has real entries and `(|ḡ⟩⟨ḡ|)^{⊗3}` is the entrywise conjugate of
`(|g⟩⟨g|)^{⊗3}`. -/
theorem third_moment_conj :
    ∑ k, (D.w k : ℂ) • Design.tpow (vecMulVec (star (D.g k)) (star (star (D.g k)))) 3 =
      ((Nat.choose (Fintype.card ι + 2) 3 : ℂ))⁻¹ • symmetricProjectionMatrix (a := ι) 3 := by
  have h : ∀ k, Design.tpow (vecMulVec (star (D.g k)) (star (star (D.g k)))) 3 =
      (Design.tpow (vecMulVec (D.g k) (star (D.g k))) 3)ᵀ := by
    intro k
    rw [LAppDesignAux.tpow_transpose, Matrix.transpose_vecMulVec, star_star]
  simp_rw [h]
  calc ∑ k, (D.w k : ℂ) • (Design.tpow (vecMulVec (D.g k) (star (D.g k))) 3)ᵀ
      = (∑ k, (D.w k : ℂ) • Design.tpow (vecMulVec (D.g k) (star (D.g k))) 3)ᵀ := by
        rw [Matrix.transpose_sum]
        simp only [Matrix.transpose_smul]
    _ = _ := by
        rw [D.third_moment, Matrix.transpose_smul, LAppDesignAux.symProj_transpose]

/-- The **conjugate design** `{wₖ, ḡₖ}`. Its estimators are the conjugated estimates
`X_ḡ = X_gᵀ` recorded at `B` (`app:record`: "conjugating the estimates at `B` because the
middle Bell test pairs conjugate directions"). -/
def conj : Design ι where
  K := D.K
  w := D.w
  g := fun k => star (D.g k)
  w_nonneg := D.w_nonneg
  g_unit := fun k => by
    show star (star (D.g k)) ⬝ᵥ star (D.g k) = 1
    rw [star_star, dotProduct_comm]
    exact D.g_unit k
  third_moment := D.third_moment_conj

@[simp]
theorem conj_K : D.conj.K = D.K := rfl

@[simp]
theorem conj_w (k : Fin D.K) : D.conj.w k = D.w k := rfl

@[simp]
theorem conj_g (k : Fin D.K) : D.conj.g k = star (D.g k) := rfl

/-- The POVM element `Eₖ = n wₖ |gₖ⟩⟨gₖ|`, the finite version of the paper's Haar POVM
`n|g⟩⟨g| dg`. -/
def povm (k : Fin D.K) : CMatrix ι :=
  ((Fintype.card ι : ℂ) * D.w k) • vecMulVec (D.g k) (star (D.g k))

/-- The Lüders Kraus operator `√(n wₖ) |gₖ⟩⟨gₖ|` of the sample measurement. -/
def kraus (k : Fin D.K) : CMatrix ι :=
  (Real.sqrt ((Fintype.card ι : ℝ) * D.w k) : ℂ) • vecMulVec (D.g k) (star (D.g k))

/-- The **measurement isometry** `ℂ^ι → ℂ^ι ⊗ ℂ^K`, `x ↦ ∑ₖ (Kₖ x) ⊗ |k⟩`. It keeps the measured
register and records the outcome `k` in a new register. This is the shape required by plan
§2.D (D-b), "isometries `Env_i → Env_i ⊗ Rec_i`". Its isometry property is
`Design.measIso_isometry`. -/
def measIso : Matrix (ι × Fin D.K) ι ℂ :=
  Matrix.of fun p y => D.kraus p.2 p.1 y

/-- The outcome weight: `Tr(Eₖ ρ) = n wₖ ⟨gₖ|ρ|gₖ⟩`. -/
theorem trace_povm_mul (ρ : CMatrix ι) (k : Fin D.K) :
    (D.povm k * ρ).trace = (Fintype.card ι : ℂ) * D.w k * (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k)) := by
  rw [povm, Matrix.smul_mul, Matrix.trace_smul, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec,
    dotProduct_comm, ← Matrix.dotProduct_mulVec, smul_eq_mul]

/-- The POVM elements are positive semidefinite. -/
theorem povm_posSemidef (k : Fin D.K) : (D.povm k).PosSemidef := by
  have h : (0 : ℂ) ≤ (Fintype.card ι : ℂ) * (D.w k : ℂ) := by
    have h0 := Complex.zero_le_real.2
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) (D.w_nonneg k))
    simpa using h0
  rw [povm]
  exact (Matrix.posSemidef_vecMulVec_self_star (D.g k)).smul h

/-- `Kₖ† Kₖ = Eₖ`, because `|gₖ⟩⟨gₖ|` is a projection and `wₖ ≥ 0`. -/
theorem kraus_conjTranspose_mul (k : Fin D.K) : (D.kraus k)ᴴ * D.kraus k = D.povm k := by
  have hx : 0 ≤ (Fintype.card ι : ℝ) * D.w k := mul_nonneg (Nat.cast_nonneg _) (D.w_nonneg k)
  have hst : star ((Real.sqrt ((Fintype.card ι : ℝ) * D.w k) : ℝ) : ℂ) =
      ((Real.sqrt ((Fintype.card ι : ℝ) * D.w k) : ℝ) : ℂ) := by
    exact Complex.conj_ofReal _
  have hs : ((Real.sqrt ((Fintype.card ι : ℝ) * D.w k) : ℝ) : ℂ) *
      ((Real.sqrt ((Fintype.card ι : ℝ) * D.w k) : ℝ) : ℂ) = (Fintype.card ι : ℂ) * D.w k := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hPh := LAppDesignAux.vecMulVec_self_conjTranspose (D.g k)
  have hPP := LAppDesignAux.vecMulVec_self_mul_self (D.g_unit k)
  rw [kraus, povm, Matrix.conjTranspose_smul, hPh, hst, Matrix.smul_mul, Matrix.mul_smul, hPP,
    smul_smul, hs]

end Defs

/-- A fixed finite weighted 3-design on `ℂ^ι`, chosen by `Classical.choice` from
`exists_weighted_design`. Consumers may use it or any `D : Design ι`. -/
def std (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] : Design ι :=
  Classical.choice inferInstance

/-! ### Moments ([H8]) -/

section Moments

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (D : Design ι)

/-- **Second moment** (2-design property), from `Design.moment3` with `C = 1`:
`∑ₖ wₖ ⟨A⟩ₖ ⟨B⟩ₖ = (Tr A Tr B + Tr(AB)) / (n(n+1))`. -/
theorem moment2 (A B : CMatrix ι) :
    ∑ k, (D.w k : ℂ) * ((star (D.g k) ⬝ᵥ (A *ᵥ D.g k)) * (star (D.g k) ⬝ᵥ (B *ᵥ D.g k))) =
      (A.trace * B.trace + (A * B).trace) /
        ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) + 1)) := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hn1 : (Fintype.card ι : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  have hn2 : (Fintype.card ι : ℂ) + 2 ≠ 0 := by
    exact_mod_cast (show Fintype.card ι + 2 ≠ 0 by omega)
  have h := D.moment3 A B 1
  simp only [Matrix.one_mulVec, D.g_unit, mul_one, Matrix.trace_one] at h
  refine h.trans ?_
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hn hn1) hn2) (mul_ne_zero hn hn1)]
  ring

/-- **First moment** (1-design property): `∑ₖ wₖ ⟨A⟩ₖ = Tr A / n`. -/
theorem moment1 (A : CMatrix ι) :
    ∑ k, (D.w k : ℂ) * (star (D.g k) ⬝ᵥ (A *ᵥ D.g k)) = A.trace / (Fintype.card ι : ℂ) := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hn1 : (Fintype.card ι : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  have h := D.moment2 A 1
  simp only [Matrix.one_mulVec, D.g_unit, mul_one, Matrix.trace_one] at h
  refine h.trans ?_
  rw [div_eq_div_iff (mul_ne_zero hn hn1) hn]
  ring

/-- The weights form a probability vector: `∑ₖ wₖ = 1`. -/
theorem sum_w : ∑ k, D.w k = 1 := by
  have h := D.moment1 1
  simp only [Matrix.one_mulVec, D.g_unit, mul_one, Matrix.trace_one] at h
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [div_self hn] at h
  exact_mod_cast h

/-- A design has at least one point. -/
theorem K_pos : 0 < D.K := by
  rcases Nat.eq_zero_or_pos D.K with h | h
  · have hs := D.sum_w
    have : IsEmpty (Fin D.K) := by rw [h]; infer_instance
    simp at hs
  · exact h

/-- First moment, matrix form: `∑ₖ wₖ |gₖ⟩⟨gₖ| = I/n`. For `D.conj` this is plan [H28](3),
`∫ |ḡ⟩⟨ḡ| = I/n`. -/
theorem moment1_mat :
    ∑ k, (D.w k : ℂ) • vecMulVec (D.g k) (star (D.g k)) =
      ((Fintype.card ι : ℂ))⁻¹ • (1 : CMatrix ι) := by
  ext i j
  have h := D.moment1 (Matrix.single j i 1)
  simp only [LAppDesignAux.quad_single] at h
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  rw [h]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.trace_single_eq_same, Matrix.one_apply_eq]
    ring
  · rw [Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm hij), Matrix.one_apply_ne hij]
    ring

/-- Second moment, matrix form:
`∑ₖ wₖ ⟨A⟩ₖ |gₖ⟩⟨gₖ| = (Tr A · I + A) / (n(n+1))`, i.e. `Tr₁[(A ⊗ I)(I + SWAP)] / (n(n+1))`
(plan [H8](2)). -/
theorem moment2_mat (A : CMatrix ι) :
    ∑ k, ((D.w k : ℂ) * (star (D.g k) ⬝ᵥ (A *ᵥ D.g k))) • vecMulVec (D.g k) (star (D.g k)) =
      ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) + 1))⁻¹ • (A.trace • (1 : CMatrix ι) + A) := by
  ext i j
  have h := D.moment2 A (Matrix.single j i 1)
  simp only [LAppDesignAux.quad_single] at h
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    smul_eq_mul, mul_assoc]
  rw [h, Matrix.trace_mul_single]
  simp only [MulOpposite.op_one, one_smul]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.trace_single_eq_same, Matrix.one_apply_eq]
    ring
  · rw [Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm hij), Matrix.one_apply_ne hij]
    ring

/-- The outcome weights `n wₖ ⟨gₖ|ρ|gₖ⟩` sum to `Tr ρ`. -/
theorem sum_prob (ρ : CMatrix ι) :
    ∑ k, (Fintype.card ι : ℂ) * D.w k * (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k)) = ρ.trace := by
  have h := D.moment1 ρ
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, h]
  field_simp

/-- **POVM completeness** (plan [H8](1)): `∑ₖ n wₖ |gₖ⟩⟨gₖ| = I`. -/
theorem povm_sum : ∑ k, D.povm k = 1 := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [povm, mul_smul]
  rw [← Finset.smul_sum, D.moment1_mat, smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- The Lüders Kraus operators are complete: `∑ₖ Kₖ† Kₖ = I`. -/
theorem kraus_sum : ∑ k, (D.kraus k)ᴴ * D.kraus k = 1 := by
  simp_rw [kraus_conjTranspose_mul]
  exact D.povm_sum

/-- The measurement map `x ↦ ∑ₖ (Kₖ x) ⊗ |k⟩` is an isometry. -/
theorem measIso_isometry : D.measIsoᴴ * D.measIso = 1 := by
  rw [← D.kraus_sum]
  ext y y'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, measIso, Matrix.of_apply,
    Matrix.sum_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- **Shadow mean** (plan [H8](2); §5.1 `shadow_mean`):
`∑ₖ n wₖ ⟨gₖ|ρ|gₖ⟩ X_{gₖ} = Tr₁[(ρ ⊗ I)(I + SWAP)] - Tr ρ · I = ρ`.

The identity holds for every matrix `ρ`, because both sides are complex-linear in `ρ`. For a
(subnormalized) state it says that the conditional mean of the recorded estimate is the
measured state. In direction `y` it gives `∑ₖ (…) y†X_{gₖ}y = y†ρy`; for `y = C_i z` this is
the identity behind plan [H11](2). -/
theorem shadow_mean (ρ : CMatrix ι) :
    ∑ k, ((Fintype.card ι : ℂ) * D.w k * (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k))) • shadow (D.g k) = ρ := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hn1 : (Fintype.card ι : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  have h1 : ∀ k, ((Fintype.card ι : ℂ) * D.w k * (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k))) •
      shadow (D.g k) =
      ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) + 1)) •
        (((D.w k : ℂ) * (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k))) • vecMulVec (D.g k) (star (D.g k))) -
      ((Fintype.card ι : ℂ) * D.w k * (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k))) • (1 : CMatrix ι) := by
    intro k
    rw [shadow]
    module
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_sub_distrib, ← Finset.smul_sum,
    ← Finset.sum_smul, D.moment2_mat, D.sum_prob, smul_smul, mul_inv_cancel₀ (mul_ne_zero hn hn1),
    one_smul]
  abel

/-- Real form of the shadow mean in a direction `y`, for real-valued martingale arguments
(plan [H9], [H11]). It holds for every `ρ`, since `y†X_g y` is real. -/
theorem shadow_mean_re (ρ : CMatrix ι) (y : ι → ℂ) :
    ∑ k, ((Fintype.card ι : ℝ) * D.w k * (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k)).re) *
        (star y ⬝ᵥ (shadow (D.g k) *ᵥ y)).re = (star y ⬝ᵥ (ρ *ᵥ y)).re := by
  have h := congrArg (fun M => star y ⬝ᵥ (M *ᵥ y)) (D.shadow_mean ρ)
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
    smul_eq_mul] at h
  rw [← h, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.mul_re, LAppDesignAux.quad_shadow_im, mul_zero, sub_zero,
    LAppDesignAux.re_cast_mul_cast_mul]

/-- **Shadow mean for the conjugated estimates** recorded at `B` (`app:record`):
`∑ₖ n wₖ ⟨gₖ|ρ|gₖ⟩ X_{ḡₖ} = ρᵀ`. -/
theorem shadow_mean_conj (ρ : CMatrix ι) :
    ∑ k, ((Fintype.card ι : ℂ) * D.w k * (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k))) •
        shadow (star (D.g k)) = ρᵀ := by
  conv_rhs => rw [← D.shadow_mean ρ, Matrix.transpose_sum]
  simp_rw [Matrix.transpose_smul, shadow_star]

/-- **The quartic moment** (`app:counts`; plan [H8]). For every `ρ` and every vector `y`,
`∑ₖ n wₖ ⟨gₖ|ρ|gₖ⟩ |⟨y|gₖ⟩|⁴ = (2‖y‖⁴ Tr ρ + 4‖y‖² ⟨y|ρ|y⟩) / ((n+1)(n+2))`.
For a unit `y = z` this is the paper's `(2 Tr ρ + 4⟨ρ⟩_z)/((n+1)(n+2))`. It is
`Design.moment3` with `A = ρ` and `B = C = |y⟩⟨y|`. -/
theorem quartic_moment (ρ : CMatrix ι) (y : ι → ℂ) :
    ∑ k, ((Fintype.card ι : ℂ) * D.w k * (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k))) *
        ((star y ⬝ᵥ D.g k) * (star (D.g k) ⬝ᵥ y)) ^ 2 =
      (2 * (star y ⬝ᵥ y) ^ 2 * ρ.trace + 4 * (star y ⬝ᵥ y) * (star y ⬝ᵥ (ρ *ᵥ y))) /
        (((Fintype.card ι : ℂ) + 1) * ((Fintype.card ι : ℂ) + 2)) := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hn1 : (Fintype.card ι : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  have hn2 : (Fintype.card ι : ℂ) + 2 ≠ 0 := by
    exact_mod_cast (show Fintype.card ι + 2 ≠ 0 by omega)
  have hYY : vecMulVec y (star y) * vecMulVec y (star y) =
      (star y ⬝ᵥ y) • vecMulVec y (star y) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  have hYYtr : (vecMulVec y (star y) * vecMulVec y (star y)).trace =
      (star y ⬝ᵥ y) * (star y ⬝ᵥ y) := by
    rw [hYY, Matrix.trace_smul, LAppDesignAux.trace_vecMulVec_self, smul_eq_mul]
  have hρYY : (ρ * vecMulVec y (star y) * vecMulVec y (star y)).trace =
      (star y ⬝ᵥ y) * (star y ⬝ᵥ (ρ *ᵥ y)) := by
    rw [Matrix.mul_assoc, hYY, Matrix.mul_smul, Matrix.trace_smul,
      LAppDesignAux.trace_mul_vecMulVec_self, smul_eq_mul]
  have h := D.moment3 ρ (vecMulVec y (star y)) (vecMulVec y (star y))
  simp only [LAppDesignAux.quad_proj] at h
  rw [hYYtr, hρYY, LAppDesignAux.trace_mul_vecMulVec_self,
    LAppDesignAux.trace_vecMulVec_self] at h
  calc ∑ k, ((Fintype.card ι : ℂ) * D.w k * (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k))) *
        ((star y ⬝ᵥ D.g k) * (star (D.g k) ⬝ᵥ y)) ^ 2
      = (Fintype.card ι : ℂ) * ∑ k, (D.w k : ℂ) * ((star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k)) *
          ((star y ⬝ᵥ D.g k) * (star (D.g k) ⬝ᵥ y)) *
          ((star y ⬝ᵥ D.g k) * (star (D.g k) ⬝ᵥ y))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = _ := by
        rw [h, mul_div_assoc', div_eq_div_iff (mul_ne_zero (mul_ne_zero hn hn1) hn2)
          (mul_ne_zero hn1 hn2)]
        ring

/-- **Second moment of the shadow, exact value** (plan [H8](4)). With `s = ‖y‖²`:
`∑ₖ n wₖ ⟨gₖ|ρ|gₖ⟩ (y†X_{gₖ}y)² = n (s² Tr ρ + 2 s ⟨y|ρ|y⟩) / (n + 2)`.
Expand `(y†X_g y)² = (n+1)²|⟨y|g⟩|⁴ - 2(n+1)s|⟨y|g⟩|² + s²`, then use `quartic_moment`,
`moment2` and `moment1`. -/
theorem shadow_second_eq (ρ : CMatrix ι) (y : ι → ℂ) :
    ∑ k, ((Fintype.card ι : ℂ) * D.w k * (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k))) *
        (star y ⬝ᵥ (shadow (D.g k) *ᵥ y)) ^ 2 =
      (Fintype.card ι : ℂ) * ((star y ⬝ᵥ y) ^ 2 * ρ.trace +
          2 * (star y ⬝ᵥ y) * (star y ⬝ᵥ (ρ *ᵥ y))) / ((Fintype.card ι : ℂ) + 2) := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hn1 : (Fintype.card ι : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  have hn2 : (Fintype.card ι : ℂ) + 2 ≠ 0 := by
    exact_mod_cast (show Fintype.card ι + 2 ≠ 0 by omega)
  have h4 := D.quartic_moment ρ y
  have h1 := D.sum_prob ρ
  have h2 : ∑ k, (Fintype.card ι : ℂ) * D.w k * (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k)) *
      ((star y ⬝ᵥ D.g k) * (star (D.g k) ⬝ᵥ y)) =
      (ρ.trace * (star y ⬝ᵥ y) + star y ⬝ᵥ (ρ *ᵥ y)) / ((Fintype.card ι : ℂ) + 1) := by
    have h := D.moment2 ρ (vecMulVec y (star y))
    simp only [LAppDesignAux.quad_proj] at h
    rw [LAppDesignAux.trace_vecMulVec_self, LAppDesignAux.trace_mul_vecMulVec_self] at h
    calc ∑ k, (Fintype.card ι : ℂ) * D.w k * (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k)) *
          ((star y ⬝ᵥ D.g k) * (star (D.g k) ⬝ᵥ y))
        = (Fintype.card ι : ℂ) * ∑ k, (D.w k : ℂ) * ((star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k)) *
            ((star y ⬝ᵥ D.g k) * (star (D.g k) ⬝ᵥ y))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ = _ := by
          rw [h, mul_div_assoc', div_eq_div_iff (mul_ne_zero hn hn1) hn1]
          ring
  calc ∑ k, ((Fintype.card ι : ℂ) * D.w k * (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k))) *
        (star y ⬝ᵥ (shadow (D.g k) *ᵥ y)) ^ 2
      = ((Fintype.card ι : ℂ) + 1) ^ 2 * ∑ k, ((Fintype.card ι : ℂ) * D.w k *
            (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k))) * ((star y ⬝ᵥ D.g k) * (star (D.g k) ⬝ᵥ y)) ^ 2 -
          2 * ((Fintype.card ι : ℂ) + 1) * (star y ⬝ᵥ y) * ∑ k, (Fintype.card ι : ℂ) * D.w k *
            (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k)) * ((star y ⬝ᵥ D.g k) * (star (D.g k) ⬝ᵥ y)) +
          (star y ⬝ᵥ y) ^ 2 * ∑ k, (Fintype.card ι : ℂ) * D.w k *
            (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [shadow_quad]
        ring
    _ = _ := by
        rw [h4, h2, h1]
        field_simp
        ring

/-- **Second moment of the shadow** (plan [H8](4); §5.1 `shadow_second`). For `ρ ⪰ 0` and any
vector `y`: `∑ₖ n wₖ ⟨gₖ|ρ|gₖ⟩ (y†X_{gₖ}y)² ≤ 3 ‖y‖⁴ Tr ρ`.

This follows from `shadow_second_eq`, because `0 ≤ ⟨y|ρ|y⟩ ≤ ‖y‖² Tr ρ` and `n/(n+2) ≤ 1`. For a
unit `y = z` it is the paper's "conditional second moment `O(1)`" (`≤ 3 Tr ρ`). For `y = C_i z`
with `‖C_i‖ ≤ 2` it gives the variance bound of plan [H11](3). -/
theorem shadow_second {ρ : CMatrix ι} (hρ : ρ.PosSemidef) (y : ι → ℂ) :
    ∑ k, ((Fintype.card ι : ℝ) * D.w k * (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k)).re) *
        (star y ⬝ᵥ (shadow (D.g k) *ᵥ y)).re ^ 2 ≤
      3 * (star y ⬝ᵥ y).re ^ 2 * ρ.trace.re := by
  have h := congrArg Complex.re (D.shadow_second_eq ρ y)
  rw [Complex.re_sum] at h
  have hL : ∀ k, (((Fintype.card ι : ℂ) * D.w k * (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k))) *
      (star y ⬝ᵥ (shadow (D.g k) *ᵥ y)) ^ 2).re =
      ((Fintype.card ι : ℝ) * D.w k * (star (D.g k) ⬝ᵥ (ρ *ᵥ D.g k)).re) *
        (star y ⬝ᵥ (shadow (D.g k) *ᵥ y)).re ^ 2 := fun k => by
    rw [LAppDesignAux.re_mul_sq_of_im_eq_zero _ _ (LAppDesignAux.quad_shadow_im _ y),
      LAppDesignAux.re_cast_mul_cast_mul]
  rw [Finset.sum_congr rfl fun k _ => hL k] at h
  rw [h]
  have hs0 := Complex.nonneg_iff.1 (dotProduct_star_self_nonneg y)
  have hT0 := Complex.nonneg_iff.1 hρ.trace_nonneg
  have hr0 := Complex.nonneg_iff.1 (hρ.dotProduct_mulVec_nonneg y)
  have hs' : (((star y ⬝ᵥ y).re : ℝ) : ℂ) = star y ⬝ᵥ y :=
    Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hs0.2)
  have hT' : ((ρ.trace.re : ℝ) : ℂ) = ρ.trace :=
    Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hT0.2)
  have hr' : (((star y ⬝ᵥ (ρ *ᵥ y)).re : ℝ) : ℂ) = star y ⬝ᵥ (ρ *ᵥ y) :=
    Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hr0.2)
  have hk' : 0 ≤ (star y ⬝ᵥ y).re *
      ((star y ⬝ᵥ y).re * ρ.trace.re - (star y ⬝ᵥ (ρ *ᵥ y)).re) := by
    have hk := (Complex.nonneg_iff.1 (LAppDesignAux.key_ineq hρ y)).1
    simp only [Complex.mul_re, Complex.sub_re, Complex.mul_im, Complex.sub_im, ← hs0.2,
      ← hT0.2, ← hr0.2, mul_zero, zero_mul, sub_zero] at hk
    linarith [hk]
  have key := LAppDesignAux.final_ineq (Fintype.card ι) (star y ⬝ᵥ y).re ρ.trace.re
    (star y ⬝ᵥ (ρ *ᵥ y)).re hs0.1 hT0.1 hk'
  rw [hs', hT', hr'] at key
  exact key

end Moments

end Design

end

end Indefinite.LApp
