import Indefinite.LCFamily1
import Indefinite.LCScore
import Indefinite.TCHaarBlocks
import Indefinite.TCCompile

/-!
# The fixed-error family, score lower bound and tree compilation (`LAppFixedScore`)

First module of the fixed-error track (Tier C outline Part 5.9, row `LAppFixedScore`;
lower-bound appendix outline §1.C, §2.C, §5.6, claim `[X1]`).  Sets up the fixed-error parameters
and family (`p = 1`, `η < 1` near `1`, `r_h = ⌈ρ n⌉` hidden rows, no terminal rotations), states
the score lower bound `[X1]` (`3/4 · Δ ≤ fixedScore` for `n = 2^k` large enough), and packages
the unpadded tree-to-protocol compilation (`m = q`) from `TCCompile`.

**Paper.**
* Appendix B (`sections/force.tex`, `sec:completion`, first paragraph): for margin `μ ∈ (0, 1/2)`
  and `ε ≤ 1/2 - μ`, keep `m = q`, take `p = 1`, omit the output rotations, and draw hidden blocks
  from `U(n + r)` with `η < 1` and `r/n` small so `η² [n/(n+r)]³ > 1 - 2μ`.
* Appendix C (`sections/locations.tex`, `app:locations`, second setting, eq. `(score)`): with
  `r = ⌈ρ n⌉`, `Re 𝔼 ∑ X̄_{aj} Y_{gi} f_{ai,gj} ≥ η² (n/(n+r))³ - 2ε`.
* Constants (fixed-error estimates): with `Δ = η²/(1+ρ)³ - (1 - 2μ) > 0`, the
  score is at least `3Δ/4` for large `n` including the rounding of `r`, and a shortest-sequence
  bound `≥ Δ/2` gives bare overlap `≥ Δ ρ³ / (2 h₀²)`.

**Plan.**  Tier C outline Part 3.5 (`FixedErrorStatement`), Part 5.9 (`LAppFixedScore`;
imports `LCFamily1`, `LCScore`, `TCHaarBlocks`, `TCCompile`; consumer `LAppFixedMiddle`,
transitively `LAppFixedWeights`, `LAppFixedBound`), R20, R21, P45, P46, TD-35;
lower-bound appendix outline §1.C, §2.C, §5.6, FL25.

## Conventions and consumers

* `FixedParams` bundles `(μ, η, ρ)` with `0 < μ < 1/2`, `0 < η < 1`, `0 < ρ` and
  `1 - 2μ < η² / (1 + ρ)³`, with `Δ`, `h0 = η/(1 - η)`, `hiddenRows k = ⌈ρ · 2^k⌉₊`,
  `Rows k = Fin (hiddenRows k)` and `nScore = ⌈12 / Δ⌉₊`.  `FixedParams.ofMargin` builds an
  explicit tuple (`η = 1 - μ/4`, `ρ = μ/8`) for any `μ ∈ (0, 1/2)`.
* `FixedHidden fp k := TC.HiddenTriple (TC.Dat k) (fp.Rows k)`, `fixedMeasure := TC.haarTriple`,
  `FixedLab := LC.Lab1 k (fp.Rows k)`.  The boxes `fixedBoxA := LC.boxA1 S 1 fp.η (t, (1, 1))`
  and `fixedBoxB := LC.boxB1 S 1 fp.η 1 (t, (1, 1))` match `LCScore.circuit_score_fixed` and
  `LAppTestsLow.wLow`/`psiCross`/`ψ_one` definitionally (`U = V = 1`, so `LC.corr1 = 1`).
* `Matrix.Norms.L2Operator` is not opened, keeping the default product topology on matrices for
  `Continuous` statements.
* `LAppFixedMiddle` (`[X2]`): uses `FixedParams`, `fp.h0`, `fp.n_div_hiddenRows_sub_le`,
  `fixedBoxA`/`fixedBoxB`, `fixedFinal`, `fixedPath0_mass_le`, `fixedScore_eq_re_integral`,
  `fixedScorePt_eq_sum`.
* `LAppFixedWeights` (`[X2b]`, `[X3]`): combines `fixed_score_ge` (`≥ 3Δ/4`) with
  `bare_overlap_ge_of_shortest` (`≥ Δ ρ³ / (2 h₀²)`) and `fixedFinal_norm`/`fixedPath0_mass_le`.
* `LAppFixedBound` (`[X4]`): takes `FixedParams.ofMargin hμ0 hμ1` and compiles the tree via
  `fixed_compile_score_std` (no padding: `P.Alternating q`, `P.CountLE q q`).

## Proof routes

* `FixedParams.ofMargin_gap_pos`: with `ρ = μ / 8 ∈ (0, 1/16)`, `3 ρ² + ρ³ < ρ`, so
  `(1 + ρ)³ < 1 + 4 ρ = 1 + μ/2`, hence `(1 - 2μ)(1 + ρ)³ < 1 - 3μ/2 - μ² < (1 - μ/4)²`;
  divide by `(1 + ρ)³ > 0` (`lt_div_iff₀`).
* `FixedParams.n_div_hiddenRows_sub_le`: `2 j ≤ r_h` gives `r_h / 2 ≤ r_h - j`, and
  `fp.ρ * 2^k ≤ r_h` (`rho_mul_le_hiddenRows`) gives `(fp.ρ / 2) * 2^k ≤ r_h - j`; `div_le_div_iff₀`.
* `FixedParams.three_div_le_quarter_Δ`: `fp.nScore ≤ 2^k` implies `12 / fp.Δ ≤ (2^k : ℝ)`
  (`Nat.le_ceil`), then `div_le_div_iff₀` and `linarith`.
* `bare_overlap_ge_of_shortest`: divide `h` by `fp.h0 ^ 2 * ((2^k : ℝ) / r_h) ^ 3 > 0` (so
  `0 < ov`) and apply `fp.rho_cube_le_hiddenRows_div_cube`.
* `fixedPath0_mass_le`: let `Q := LC.outRefOp P _ _ (LC.ctrlPath0Proj S (LC.orderCtrl π))` and
  `v := fixedFinal fp P S π t`.  `Q` and `1 - Q` are Hermitian idempotents
  (`LC.ctrlPath0Proj_isHermitian`, `LC.ctrlPath0Proj_mul_self`, `LC.outRefOp_conjTranspose`,
  `LC.outRefOp_mul`, `LC.LCErrorTestsAux.outRefOp_one`, `outRefOp_sub`), so
  `‖Q *ᵥ v‖² + ‖(1 - Q) *ᵥ v‖² = ‖v‖² = 1` (`LC.LCPurifiedAux.star_dotProduct_self`,
  `fixedFinal_norm`); drop the nonnegative second term.
* `fixedIdealScore_eq_integral`: `simp_rw [LC.idealScore_eq S zero_le_one fp.η_pos.le zero_le_one
  fp.η_pos.le zero_le_one, Complex.ofReal_re]`, `rw [MeasureTheory.integral_const_mul,
  TC.integral_blockScore]`, simplify `Real.sqrt (1 * 1) = 1`, `TC.card_dat`, `Fintype.card_fin`.
* `fixedIdealScore_ge`: apply `TC.blockRatio_cube_ge (n := 2 ^ k) (r := fp.hiddenRows k)` with
  `Nat.one_le_two_pow`, `fp.ρ_pos.le` and `fp.hiddenRows_le k`; multiply by `0 ≤ fp.η ^ 2`.

Private helpers go in the namespace `Indefinite.LApp.LAppFixedScoreAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LApp
noncomputable section

/-! ### Fixed-error parameters (`[X1]`, fixed-error estimates) -/

/-- **Fixed-error parameters** (`locations.tex` `app:locations` second setting; `force.tex`
`sec:completion`; LApp §1.C): margin `μ ∈ (0, 1/2)`, overlap `η ∈ (0, 1)` and hidden-row ratio
`ρ > 0` with `Δ := η² / (1 + ρ)³ - (1 - 2μ) > 0`. -/
structure FixedParams where
  μ : ℝ
  η : ℝ
  ρ : ℝ
  μ_pos : 0 < μ
  μ_lt_half : μ < 1 / 2
  η_pos : 0 < η
  η_lt_one : η < 1
  ρ_pos : 0 < ρ
  gap_pos : 1 - 2 * μ < η ^ 2 / (1 + ρ) ^ 3

namespace FixedParams

variable (fp : FixedParams)

/-- The positive score gap `Δ = η² / (1 + ρ)³ - (1 - 2μ)` (fixed-error estimates). -/
def Δ : ℝ := fp.η ^ 2 / (1 + fp.ρ) ^ 3 - (1 - 2 * fp.μ)

/-- The change-operator factor `h₀ = η / (1 - η)` (`locations.tex`, `eq:shortest`). -/
def h0 : ℝ := fp.η / (1 - fp.η)

/-- The number of hidden rows `r_h = ⌈ρ · 2^k⌉₊` for `n = 2^k`. -/
def hiddenRows (k : ℕ) : ℕ := ⌈fp.ρ * (2 ^ k : ℝ)⌉₊

/-- The hidden-row index type `κ = Fin ⌈ρ · 2^k⌉₊`. -/
abbrev Rows (k : ℕ) : Type := Fin (fp.hiddenRows k)

/-- Size threshold `nScore = ⌈12 / Δ⌉₊`: for `nScore ≤ 2^k`, `3 / n ≤ Δ / 4`. -/
def nScore : ℕ := ⌈12 / fp.Δ⌉₊

lemma Δ_pos : 0 < fp.Δ := by unfold Δ; linarith [fp.gap_pos]

lemma Δ_lt_one : fp.Δ < 1 := by
  unfold Δ
  have h1 : fp.η ^ 2 < 1 := by nlinarith [fp.η_pos, fp.η_lt_one]
  have h2 : (1 : ℝ) < (1 + fp.ρ) ^ 3 := by nlinarith [fp.ρ_pos, sq_nonneg fp.ρ]
  have h3 : fp.η ^ 2 / (1 + fp.ρ) ^ 3 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith [fp.μ_lt_half]

lemma one_sub_η_pos : 0 < 1 - fp.η := by linarith [fp.η_lt_one]

lemma η_mem_Icc : fp.η ∈ Set.Icc (0 : ℝ) 1 := ⟨fp.η_pos.le, fp.η_lt_one.le⟩

lemma h0_pos : 0 < fp.h0 := div_pos fp.η_pos fp.one_sub_η_pos

lemma η_eq_h0_mul : fp.η = fp.h0 * (1 - fp.η) :=
  (div_mul_cancel₀ fp.η fp.one_sub_η_pos.ne').symm

lemma hiddenRows_pos (k : ℕ) : 0 < fp.hiddenRows k :=
  Nat.ceil_pos.mpr (mul_pos fp.ρ_pos (by positivity))

lemma one_le_hiddenRows (k : ℕ) : 1 ≤ fp.hiddenRows k := fp.hiddenRows_pos k

instance instNeZeroHiddenRows (fp : FixedParams) (k : ℕ) : NeZero (fp.hiddenRows k) :=
  ⟨(fp.hiddenRows_pos k).ne'⟩

@[simp] lemma card_rows (k : ℕ) : Fintype.card (fp.Rows k) = fp.hiddenRows k := Fintype.card_fin _

lemma rho_mul_le_hiddenRows (k : ℕ) : fp.ρ * (2 ^ k : ℝ) ≤ fp.hiddenRows k := Nat.le_ceil _

lemma hiddenRows_lt (k : ℕ) : (fp.hiddenRows k : ℝ) < fp.ρ * (2 ^ k : ℝ) + 1 :=
  Nat.ceil_lt_add_one (mul_nonneg fp.ρ_pos.le (by positivity))

lemma hiddenRows_le (k : ℕ) : (fp.hiddenRows k : ℝ) ≤ fp.ρ * (2 ^ k : ℝ) + 1 :=
  (fp.hiddenRows_lt k).le

lemma rho_le_hiddenRows_div (k : ℕ) : fp.ρ ≤ (fp.hiddenRows k : ℝ) / (2 ^ k : ℝ) :=
  (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).mpr (fp.rho_mul_le_hiddenRows k)

lemma n_div_hiddenRows_le (k : ℕ) : (2 ^ k : ℝ) / (fp.hiddenRows k : ℝ) ≤ 1 / fp.ρ := by
  have hr : (0 : ℝ) < fp.hiddenRows k := by exact_mod_cast fp.hiddenRows_pos k
  rw [div_le_div_iff₀ hr fp.ρ_pos, one_mul, mul_comm]
  exact fp.rho_mul_le_hiddenRows k

lemma rho_cube_le_hiddenRows_div_cube (k : ℕ) :
    fp.ρ ^ 3 ≤ ((fp.hiddenRows k : ℝ) / (2 ^ k : ℝ)) ^ 3 :=
  pow_le_pow_left₀ fp.ρ_pos.le (fp.rho_le_hiddenRows_div k) 3

/-- When at most half the hidden rows are used (`2 j ≤ r_h`), `n / (r_h - j) ≤ 2 / ρ`
(`LAppFixedMiddle`). -/
theorem n_div_hiddenRows_sub_le (k j : ℕ) (hj : 2 * j ≤ fp.hiddenRows k) :
    (2 ^ k : ℝ) / ((fp.hiddenRows k : ℝ) - j) ≤ 2 / fp.ρ := by
  have hj' : 2 * (j : ℝ) ≤ (fp.hiddenRows k : ℝ) := by exact_mod_cast hj
  have hr : (0 : ℝ) < (fp.hiddenRows k : ℝ) := by exact_mod_cast fp.hiddenRows_pos k
  have hsub : (0 : ℝ) < (fp.hiddenRows k : ℝ) - j := by linarith
  have hρ := fp.rho_mul_le_hiddenRows k
  rw [div_le_div_iff₀ hsub fp.ρ_pos]
  linarith

/-- For `nScore ≤ 2^k`, the rounding loss `3 / n` is at most `Δ / 4` (fixed-error estimates). -/
theorem three_div_le_quarter_Δ {k : ℕ} (hk : fp.nScore ≤ 2 ^ k) :
    3 / (2 ^ k : ℝ) ≤ fp.Δ / 4 := by
  have h1 : 12 / fp.Δ ≤ (2 ^ k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have h2 : 12 ≤ (2 ^ k : ℝ) * fp.Δ := (div_le_iff₀ fp.Δ_pos).mp h1
  rw [div_le_div_iff₀ h2k (by norm_num : (0 : ℝ) < 4)]
  linarith

/-- Parameter witness for any margin `μ ∈ (0, 1/2)`: `η = 1 - μ/4` and `ρ = μ/8` satisfy
`1 - 2μ < η² / (1 + ρ)³`. -/
theorem ofMargin_gap_pos {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) :
    1 - 2 * μ < (1 - μ / 4) ^ 2 / (1 + μ / 8) ^ 3 := by
  have hd : 0 < (1 + μ / 8) ^ 3 := by positivity
  rw [lt_div_iff₀ hd]
  have h1 : (1 + μ / 8) ^ 3 < 1 + μ / 2 := by
    have hsq : μ ^ 2 < μ / 2 := by nlinarith
    have hcube : μ ^ 3 < μ / 4 := by nlinarith
    have hexp : (1 + μ / 8) ^ 3 = 1 + 3 / 8 * μ + 3 / 64 * μ ^ 2 + 1 / 512 * μ ^ 3 := by ring
    linarith
  have h2 : (1 - 2 * μ) * (1 + μ / 8) ^ 3 < (1 - 2 * μ) * (1 + μ / 2) :=
    mul_lt_mul_of_pos_left h1 (by linarith)
  nlinarith [sq_nonneg μ]

/-- Explicit fixed-error parameters for any margin `μ ∈ (0, 1/2)` (`η = 1 - μ/4`, `ρ = μ/8`). -/
def ofMargin {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) : FixedParams where
  μ := μ
  η := 1 - μ / 4
  ρ := μ / 8
  μ_pos := hμ0
  μ_lt_half := hμ1
  η_pos := by linarith
  η_lt_one := by linarith
  ρ_pos := by linarith
  gap_pos := ofMargin_gap_pos hμ0 hμ1

@[simp] theorem ofMargin_μ {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) :
    (ofMargin hμ0 hμ1).μ = μ := rfl

end FixedParams

/-- Arithmetic step from the shortest-sequence bound (`≥ Δ/2`) to the bare overlap of `[X2b]`
(fixed-error estimates): `h₀² (n / r_h)³ · ov ≥ Δ / 2` implies `ov ≥ Δ ρ³ / (2 h₀²)`. -/
theorem bare_overlap_ge_of_shortest (fp : FixedParams) (k : ℕ) {ov : ℝ}
    (h : fp.Δ / 2 ≤ fp.h0 ^ 2 * ((2 ^ k : ℝ) / fp.hiddenRows k) ^ 3 * ov) :
    fp.Δ * fp.ρ ^ 3 / (2 * fp.h0 ^ 2) ≤ ov := by
  have hr : (0 : ℝ) < fp.hiddenRows k := by exact_mod_cast fp.hiddenRows_pos k
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hh0 : 0 < fp.h0 ^ 2 := sq_pos_of_pos fp.h0_pos
  have hfac : 0 < fp.h0 ^ 2 * ((2 ^ k : ℝ) / fp.hiddenRows k) ^ 3 := by positivity
  have h1 : fp.Δ / 2 / (fp.h0 ^ 2 * ((2 ^ k : ℝ) / fp.hiddenRows k) ^ 3) ≤ ov :=
    (div_le_iff₀ hfac).mpr (by linarith)
  have h2 : fp.Δ / 2 / (fp.h0 ^ 2 * ((2 ^ k : ℝ) / fp.hiddenRows k) ^ 3) =
      fp.Δ * ((fp.hiddenRows k : ℝ) / (2 ^ k : ℝ)) ^ 3 / (2 * fp.h0 ^ 2) := by
    field_simp
  have h3 : fp.Δ * fp.ρ ^ 3 / (2 * fp.h0 ^ 2) ≤
      fp.Δ * ((fp.hiddenRows k : ℝ) / (2 ^ k : ℝ)) ^ 3 / (2 * fp.h0 ^ 2) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (fp.rho_cube_le_hiddenRows_div_cube k) fp.Δ_pos.le)
      (by positivity)
  linarith

/-! ### Fixed-error hidden space, boxes and family -/

section Family

variable (fp : FixedParams)

/-- The fixed-error hidden triple `(X̂, Ŷ, Ẑ)` of unitaries of size `n + ⌈ρ n⌉` (no terminal
rotations). -/
abbrev FixedHidden (k : ℕ) : Type := TC.HiddenTriple (TC.Dat k) (fp.Rows k)

/-- The Haar law on the fixed-error hidden triple `(X̂, Ŷ, Ẑ)`. -/
abbrev fixedMeasure (k : ℕ) : Measure (FixedHidden fp k) := TC.haarTriple (TC.Dat k) (fp.Rows k)

/-- The environment labels of the fixed-error boxes (`LC.Lab1` with `κ = fp.Rows k`). -/
abbrev FixedLab (k : ℕ) : Type := LC.Lab1 k (fp.Rows k)

/-- Embed a fixed-error hidden triple into `LC.Theta1` with trivial terminal rotations `(1, 1)`. -/
abbrev fixedTheta {k : ℕ} (t : FixedHidden fp k) : LC.Theta1 k (fp.Rows k) := (t, (1, 1))

variable {k D : ℕ}

/-- Fixed-error box `A` (`p = 1`, `η = fp.η`, `r = 1`, no terminal rotation). -/
def fixedBoxA (S : TC.Sectors k D) (t : FixedHidden fp k) :
    TC.EnvBox (Fin D) (LC.Br1 k) (FixedLab fp k) :=
  LC.boxA1 S 1 fp.η (fixedTheta fp t)

/-- Fixed-error box `B` (`p = 1`, `η = fp.η`, `r = 1`, no terminal rotation). -/
def fixedBoxB (S : TC.Sectors k D) (t : FixedHidden fp k) :
    TC.EnvBox (Fin D) (LC.Br1 k) (FixedLab fp k) :=
  LC.boxB1 S 1 fp.η 1 (fixedTheta fp t)

@[simp] theorem fixedBoxA_eq (S : TC.Sectors k D) (t : FixedHidden fp k) :
    fixedBoxA fp S t = LC.boxA1 S 1 fp.η (t, (1, 1)) := rfl

@[simp] theorem fixedBoxB_eq (S : TC.Sectors k D) (t : FixedHidden fp k) :
    fixedBoxB fp S t = LC.boxB1 S 1 fp.η 1 (t, (1, 1)) := rfl

theorem fixedBoxA_iso (S : TC.Sectors k D) (t : FixedHidden fp k) :
    (fixedBoxA fp S t).isoᴴ * (fixedBoxA fp S t).iso = 1 :=
  LC.boxA1_iso S ⟨zero_le_one, le_rfl⟩ fp.η_mem_Icc (t, (1, 1))

theorem fixedBoxB_iso (S : TC.Sectors k D) (t : FixedHidden fp k) :
    (fixedBoxB fp S t).isoᴴ * (fixedBoxB fp S t).iso = 1 :=
  LC.boxB1_iso S ⟨zero_le_one, le_rfl⟩ fp.η_mem_Icc ⟨zero_le_one, le_rfl⟩ (t, (1, 1))

theorem continuous_fixedBoxA_iso (S : TC.Sectors k D) :
    Continuous fun t : FixedHidden fp k => (fixedBoxA fp S t).iso :=
  (LC.continuous_boxA1_iso (κ := fp.Rows k) S 1 fp.η).comp
    (continuous_id.prodMk continuous_const)

theorem continuous_fixedBoxB_iso (S : TC.Sectors k D) :
    Continuous fun t : FixedHidden fp k => (fixedBoxB fp S t).iso :=
  (LC.continuous_boxB1_iso (κ := fp.Rows k) S 1 fp.η 1).comp
    (continuous_id.prodMk continuous_const)

theorem gram_fixedBoxA_out_ret (S : TC.Sectors k D) (t : FixedHidden fp k) (j v u a : TC.Dat k) :
    (fixedBoxA fp S t).gram (.out j v) (.ret u a) =
      (fp.η : ℂ) * TC.block t.1 a j * star (TC.block t.2.2 u v) :=
  LC.gram_boxA1_out_ret S 1 fp.η_pos.le (t, (1, 1)) j v u a

theorem gram_fixedBoxB_out_ret (S : TC.Sectors k D) (t : FixedHidden fp k) (i u v g : TC.Dat k) :
    (fixedBoxB fp S t).gram (.out i u) (.ret v g) =
      (fp.η : ℂ) * TC.block t.2.1 g i * star (TC.block t.2.2 u v) :=
  LC.gram_boxB1_out_ret S 1 1 fp.η_pos.le (t, (1, 1)) i u v g

theorem kraus_fixedBoxA_fail (S : TC.Sectors k D) (t : FixedHidden fp k) (u : TC.Dat k) :
    (fixedBoxA fp S t).kraus (.fail u) = 0 := by
  rw [fixedBoxA_eq, LC.boxA1, LC.kraus_box1_fail]; simp [LC.box1]

theorem kraus_fixedBoxA_idle (S : TC.Sectors k D) (t : FixedHidden fp k) :
    (fixedBoxA fp S t).kraus .idle = 0 := by
  rw [fixedBoxA_eq, LC.boxA1, LC.kraus_box1_idle]; simp

theorem kraus_fixedBoxB_fail (S : TC.Sectors k D) (t : FixedHidden fp k) (u : TC.Dat k) :
    (fixedBoxB fp S t).kraus (.fail u) = 0 := by
  rw [fixedBoxB_eq, LC.boxB1, LC.kraus_box1_fail]; simp [LC.box1]

theorem kraus_fixedBoxB_idle (S : TC.Sectors k D) (t : FixedHidden fp k) :
    (fixedBoxB fp S t).kraus .idle = 0 := by
  rw [fixedBoxB_eq, LC.boxB1, LC.kraus_box1_idle]; simp

/-- **The fixed-error family** as an `LC.Family D` (`p = 1`, `r = 1`, no terminal rotations). -/
def fixedFam (S : TC.Sectors k D) : LC.Family D where
  Θ := FixedHidden fp k
  μ := fixedMeasure fp k
  prob := inferInstance
  LA := FixedLab fp k
  LB := FixedLab fp k
  VA t := (fixedBoxA fp S t).iso
  VB t := (fixedBoxB fp S t).iso
  isoA t := fixedBoxA_iso fp S t
  isoB t := fixedBoxB_iso fp S t
  contA := continuous_fixedBoxA_iso fp S
  contB := continuous_fixedBoxB_iso fp S

@[simp] theorem fixedFam_VA (S : TC.Sectors k D) (t : FixedHidden fp k) :
    (fixedFam fp S).VA t = (fixedBoxA fp S t).iso := rfl

@[simp] theorem fixedFam_VB (S : TC.Sectors k D) (t : FixedHidden fp k) :
    (fixedFam fp S).VB t = (fixedBoxB fp S t).iso := rfl

theorem fixedFam_μ (S : TC.Sectors k D) : (fixedFam fp S).μ = fixedMeasure fp k := rfl

end Family

/-! ### Purified outputs, cross block, score and path-0 mass -/

section ScoreDefs

variable {k D : ℕ} (fp : FixedParams) (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D)

/-- The purified output `v_π` of `P` on the fixed-error boxes in order `π` (equals `LC.corr1W`,
`corr1W_fixed`). -/
def fixedFinal (π : Bool) (t : FixedHidden fp k) :
    LC.OmegaOut P (LC.Ref k) (FixedLab fp k) (FixedLab fp k) → ℂ :=
  LC.final P (fixedBoxA fp S t).iso (fixedBoxB fp S t).iso (LC.basisInput S π)

theorem corr1W_fixed (π : Bool) (t : FixedHidden fp k) :
    LC.corr1W P S 1 fp.η 1 fp.η 1 π (t, (1, 1)) = fixedFinal fp P S π t :=
  LC.corr1W_one P S 1 fp.η 1 fp.η 1 π t

/-- Each fixed-error purified output is a unit vector (`‖v_π‖² = 1`). -/
theorem fixedFinal_norm (π : Bool) (t : FixedHidden fp k) :
    ∑ ω, ‖fixedFinal fp P S π t ω‖ ^ 2 = 1 := by
  rw [fixedFinal, LC.final_norm P _ _ (fixedBoxA_iso fp S t) (fixedBoxB_iso fp S t),
    LC.basisInput_norm]

/-- Pointwise path-0 mass bound (`‖Π^C_π Π_0 v_π‖² ≤ 1`), valid with no error hypothesis. -/
theorem fixedPath0_mass_le (π : Bool) (t : FixedHidden fp k) :
    ∑ ω, ‖(LC.outRefOp P (FixedLab fp k) (FixedLab fp k)
        (LC.ctrlPath0Proj S (LC.orderCtrl π)) *ᵥ fixedFinal fp P S π t) ω‖ ^ 2 ≤ 1 := by
  set Q' := LC.outRefOp P (FixedLab fp k) (FixedLab fp k) (LC.ctrlPath0Proj S (LC.orderCtrl π))
  set v := fixedFinal fp P S π t
  have hQ'h : Q'ᴴ = Q' := by
    rw [LC.outRefOp_conjTranspose, (LC.ctrlPath0Proj_isHermitian S (LC.orderCtrl π)).eq]
  have hQ'i : Q' * Q' = Q' := by
    rw [LC.outRefOp_mul, LC.ctrlPath0Proj_mul_self]
  have h1 : star (Q' *ᵥ v) ⬝ᵥ (Q' *ᵥ v) = star v ⬝ᵥ (Q' *ᵥ v) := by
    rw [Matrix.star_mulVec, hQ'h, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQ'i]
  have h2 : star ((1 - Q') *ᵥ v) ⬝ᵥ ((1 - Q') *ᵥ v) = star v ⬝ᵥ ((1 - Q') *ᵥ v) := by
    have h1h : (1 - Q')ᴴ = 1 - Q' := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ'h]
    have h1i : (1 - Q') * (1 - Q') = 1 - Q' := by
      rw [mul_sub, mul_one, sub_mul, one_mul, hQ'i]
      abel
    rw [Matrix.star_mulVec, h1h, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h1i]
  have hsumC : star (Q' *ᵥ v) ⬝ᵥ (Q' *ᵥ v) + star ((1 - Q') *ᵥ v) ⬝ᵥ ((1 - Q') *ᵥ v) =
      star v ⬝ᵥ v := by
    rw [h1, h2, ← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
  simp only [LC.LCPurifiedAux.star_dotProduct_self] at hsumC
  have hsumR : ∑ ω, ‖(Q' *ᵥ v) ω‖ ^ 2 + ∑ ω, ‖((1 - Q') *ᵥ v) ω‖ ^ 2 = ∑ ω, ‖v ω‖ ^ 2 := by
    exact_mod_cast hsumC
  have hnn : 0 ≤ ∑ ω, ‖((1 - Q') *ᵥ v) ω‖ ^ 2 :=
    Finset.sum_nonneg fun ω _ => sq_nonneg _
  rw [fixedFinal_norm fp P S π t] at hsumR
  linarith

/-- The fixed-error circuit cross block `f = Tr_rest |ψ_second⟩⟨ψ_first|` (definitionally
`LC.circuitCross` and `LAppTestsLow.psiCross` at `p = r = 1`, `U = V = 1`). -/
def fixedCross (t : FixedHidden fp k) : CMatrix (TC.Dat k × TC.Dat k) :=
  LC.circuitCross P S 1 fp.η 1 fp.η 1 (t, (1, 1))

theorem fixedCross_apply (t : FixedHidden fp k) (a i g j : TC.Dat k) :
    fixedCross fp P S t (a, i) (g, j) =
      ∑ z : P.Junk, ∑ c : Fin 2, ∑ h : Fin 2, ∑ h' : Fin 2,
        ∑ env : TC.Env P.L (FixedLab fp k ⊕ FixedLab fp k),
          fixedFinal fp P S true t (((1, S.lvl .zero h a), z), (c, i, h'), env) *
            star (fixedFinal fp P S false t (((0, S.lvl .zero h g), z), (c, j, h'), env)) := by
  simp only [fixedCross, LC.circuitCross, Matrix.of_apply, corr1W_fixed]

theorem fixedCross_apply_c0 (t : FixedHidden fp k) (a i g j : TC.Dat k) :
    fixedCross fp P S t (a, i) (g, j) =
      ∑ z : P.Junk, ∑ h : Fin 2, ∑ h' : Fin 2,
        ∑ env : TC.Env P.L (FixedLab fp k ⊕ FixedLab fp k),
          fixedFinal fp P S true t (((1, S.lvl .zero h a), z), (0, i, h'), env) *
            star (fixedFinal fp P S false t (((0, S.lvl .zero h g), z), (0, j, h'), env)) := by
  rw [fixedCross, LC.circuitCross_apply_c0]
  simp only [corr1W_fixed]

/-- Pointwise fixed-error circuit score `Tr (scoreOp (t, (1, 1)) * f)`. -/
def fixedScorePt (t : FixedHidden fp k) : ℂ :=
  LC.circuitScore P S 1 fp.η 1 fp.η 1 (t, (1, 1))

/-- Explicit index sum form of the fixed-error score (`eq:score`). -/
theorem fixedScorePt_eq_sum (t : FixedHidden fp k) :
    fixedScorePt fp P S t =
      ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
        star (TC.block t.1 a j) * TC.block t.2.1 g i * fixedCross fp P S t (a, i) (g, j) :=
  LC.circuitScore_eq_sum P S 1 fp.η 1 fp.η 1 (t, (1, 1))

theorem continuous_fixedScorePt : Continuous fun t : FixedHidden fp k => fixedScorePt fp P S t :=
  (LC.continuous_circuitScore (κ := fp.Rows k) P S 1 fp.η 1 fp.η 1).comp
    (continuous_id.prodMk continuous_const)

theorem integrable_fixedScorePt :
    Integrable (fun t : FixedHidden fp k => fixedScorePt fp P S t) (fixedMeasure fp k) :=
  LC.integrable_compact_of_continuous (fixedMeasure fp k) (continuous_fixedScorePt fp P S)

theorem integrable_fixedScorePt_re :
    Integrable (fun t : FixedHidden fp k => (fixedScorePt fp P S t).re) (fixedMeasure fp k) :=
  LC.integrable_compact_of_continuous (fixedMeasure fp k)
    (Complex.continuous_re.comp (continuous_fixedScorePt fp P S))

/-- **The fixed-error circuit score** `𝔼 Re (fixedScorePt)` (`eq:score`, second setting). -/
def fixedScore : ℝ := ∫ t, (fixedScorePt fp P S t).re ∂fixedMeasure fp k

theorem fixedScore_eq_re_integral :
    fixedScore fp P S = (∫ t, fixedScorePt fp P S t ∂fixedMeasure fp k).re :=
  Complex.reCLM.integral_comp_comm (integrable_fixedScorePt fp P S)

variable {P}

theorem fixedScorePt_close_of_error [NeZero D] {ε : ℝ} (t : FixedHidden fp k)
    (hε : P.error (TC.krausOf (fixedBoxA fp S t).iso) (TC.krausOf (fixedBoxB fp S t).iso)
      (TC.krausOf_complete (fixedBoxA_iso fp S t))
      (TC.krausOf_complete (fixedBoxB_iso fp S t)) ≤ ε) :
    |(fixedScorePt fp P S t).re - fp.η ^ 2 * TC.blockScore t| ≤ 2 * ε := by
  have h := LC.circuitScore_close_of_error S ⟨zero_le_one, le_rfl⟩ fp.η_mem_Icc
    ⟨zero_le_one, le_rfl⟩ fp.η_mem_Icc ⟨zero_le_one, le_rfl⟩ (t, (1, 1)) hε
  have h1 : (1 : ℝ) * Real.sqrt (1 * 1) * fp.η * fp.η * TC.blockScore t =
      fp.η ^ 2 * TC.blockScore t := by rw [mul_one, Real.sqrt_one]; ring
  rwa [h1] at h

theorem fixedScorePt_close [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) (t : FixedHidden fp k) :
    |(fixedScorePt fp P S t).re - fp.η ^ 2 * TC.blockScore t| ≤ 2 * ε :=
  fixedScorePt_close_of_error fp S t (hP _ _ _ _)

end ScoreDefs

/-! ### `[X1]` Ideal mean and circuit score lower bounds -/

section Bounds

/-- Expected ideal score at fixed error: `η² (n / (n + r_h))³` (`eq:score`). -/
def fixedIdealScore (fp : FixedParams) (k : ℕ) : ℝ :=
  fp.η ^ 2 * ((2 ^ k : ℝ) / ((2 ^ k : ℝ) + fp.hiddenRows k)) ^ 3

theorem fixedIdealScore_eq_integral (fp : FixedParams) {k D : ℕ} (S : TC.Sectors k D) :
    ∫ t, (LC.idealScore (κ := fp.Rows k) S 1 fp.η 1 fp.η 1 (t, (1, 1))).re ∂fixedMeasure fp k =
      fixedIdealScore fp k := by
  simp_rw [LC.idealScore_eq S zero_le_one fp.η_pos.le zero_le_one fp.η_pos.le zero_le_one,
    Complex.ofReal_re]
  rw [MeasureTheory.integral_const_mul, TC.integral_blockScore]
  simp only [fixedIdealScore, mul_one, one_mul, Real.sqrt_one, TC.card_dat, fp.card_rows,
    Nat.cast_pow, Nat.cast_ofNat, sq]

/-- **`[X1]` rounding step** (`TCHaarBlocks.blockRatio_cube_ge` for `r_h = ⌈ρ n⌉`):
`η² / (1 + ρ)³ - 3 η² / n ≤ η² (n / (n + r_h))³`. -/
theorem fixedIdealScore_ge (fp : FixedParams) (k : ℕ) :
    fp.η ^ 2 / (1 + fp.ρ) ^ 3 - 3 * fp.η ^ 2 / (2 ^ k : ℝ) ≤ fixedIdealScore fp k := by
  have h := TC.blockRatio_cube_ge (n := 2 ^ k) (r := fp.hiddenRows k)
    Nat.one_le_two_pow fp.ρ_pos.le
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using fp.hiddenRows_le k)
  have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg fp.η)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hmul
  have hlhs : fp.η ^ 2 * ((1 / (1 + fp.ρ)) ^ 3 - 3 / (2 ^ k : ℝ)) =
      fp.η ^ 2 / (1 + fp.ρ) ^ 3 - 3 * fp.η ^ 2 / (2 ^ k : ℝ) := by
    rw [_root_.one_div_pow]
    ring
  rw [hlhs] at hmul
  exact hmul

theorem fixedIdealScore_ge' (fp : FixedParams) (k : ℕ) :
    fp.η ^ 2 / (1 + fp.ρ) ^ 3 - 3 / (2 ^ k : ℝ) ≤ fixedIdealScore fp k := by
  have h1 := fixedIdealScore_ge fp k
  have hη : fp.η ^ 2 ≤ 1 := by nlinarith [fp.η_pos, fp.η_lt_one]
  have h2 : 3 * fp.η ^ 2 / (2 ^ k : ℝ) ≤ 3 / (2 ^ k : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

variable {k D : ℕ} [NeZero D] {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε : ℝ}

/-- **`[X1]`, exact `n` (family-member error hypothesis, R21)**:
`η² (n / (n + r_h))³ - 2ε ≤ fixedScore fp P S`. -/
theorem fixed_score_of_error (fp : FixedParams) (S : TC.Sectors k D)
    (hε : ∀ t : FixedHidden fp k,
      P.error (TC.krausOf (fixedBoxA fp S t).iso) (TC.krausOf (fixedBoxB fp S t).iso)
        (TC.krausOf_complete (fixedBoxA_iso fp S t))
        (TC.krausOf_complete (fixedBoxB_iso fp S t)) ≤ ε) :
    fixedIdealScore fp k - 2 * ε ≤ fixedScore fp P S := by
  simpa only [fixedIdealScore, fixedScore, fixedScorePt, fp.card_rows] using
    LC.circuit_score_fixed_of_error (κ := fp.Rows k) S fp.η_mem_Icc hε

theorem fixed_score_ge_ideal (fp : FixedParams) (hP : P.ErrLE ε) (S : TC.Sectors k D) :
    fixedIdealScore fp k - 2 * ε ≤ fixedScore fp P S :=
  fixed_score_of_error fp S fun _ => hP _ _ _ _

/-- **`[X1]` with rounding loss `3 / n` (family-member error hypothesis)**: for `ε ≤ 1/2 - μ`,
`Δ - 3 / n ≤ fixedScore fp P S`. -/
theorem fixed_score_ge_delta_sub_of_error (fp : FixedParams) (S : TC.Sectors k D)
    (hεm : ε ≤ 1 / 2 - fp.μ)
    (hε : ∀ t : FixedHidden fp k,
      P.error (TC.krausOf (fixedBoxA fp S t).iso) (TC.krausOf (fixedBoxB fp S t).iso)
        (TC.krausOf_complete (fixedBoxA_iso fp S t))
        (TC.krausOf_complete (fixedBoxB_iso fp S t)) ≤ ε) :
    fp.Δ - 3 / (2 ^ k : ℝ) ≤ fixedScore fp P S := by
  have h1 := fixed_score_of_error fp S hε
  have h2 := fixedIdealScore_ge' fp k
  unfold FixedParams.Δ
  linarith

theorem fixed_score_ge_delta_sub (fp : FixedParams) (hP : P.ErrLE ε) (S : TC.Sectors k D)
    (hεm : ε ≤ 1 / 2 - fp.μ) :
    fp.Δ - 3 / (2 ^ k : ℝ) ≤ fixedScore fp P S :=
  fixed_score_ge_delta_sub_of_error fp S hεm fun _ => hP _ _ _ _

/-- **`[X1]` main bound (family-member error hypothesis, fixed-error estimates)**: for
`ε ≤ 1/2 - μ` and `nScore ≤ 2^k`, `3Δ / 4 ≤ fixedScore fp P S`. -/
theorem fixed_score_ge_of_error (fp : FixedParams) (S : TC.Sectors k D)
    (hk : fp.nScore ≤ 2 ^ k) (hεm : ε ≤ 1 / 2 - fp.μ)
    (hε : ∀ t : FixedHidden fp k,
      P.error (TC.krausOf (fixedBoxA fp S t).iso) (TC.krausOf (fixedBoxB fp S t).iso)
        (TC.krausOf_complete (fixedBoxA_iso fp S t))
        (TC.krausOf_complete (fixedBoxB_iso fp S t)) ≤ ε) :
    3 / 4 * fp.Δ ≤ fixedScore fp P S := by
  have h1 := fixed_score_ge_delta_sub_of_error fp S hεm hε
  have h2 := fp.three_div_le_quarter_Δ hk
  linarith

/-- **`[X1]` main bound (from `P.ErrLE ε`, fixed-error estimates)**: for `ε ≤ 1/2 - μ` and
`nScore ≤ 2^k`, `3Δ / 4 ≤ fixedScore fp P S`. -/
theorem fixed_score_ge (fp : FixedParams) (hP : P.ErrLE ε) (S : TC.Sectors k D)
    (hk : fp.nScore ≤ 2 ^ k) (hεm : ε ≤ 1 / 2 - fp.μ) :
    3 / 4 * fp.Δ ≤ fixedScore fp P S :=
  fixed_score_ge_of_error fp S hk hεm fun _ => hP _ _ _ _

end Bounds

/-! ### Compiling an adaptive tree without padding (`TCCompile`) -/

section Compile

/-- Compile an adaptive query tree of budget `q` (no padding: `m = q`) into an alternating
protocol `(AB)^q` implementing the tree and preserving the error bound (`TCCompile`). -/
theorem fixed_compile_tree {D : ℕ} [NeZero D] {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)) {ε : ℝ}
    (hT : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1)
      (hB : ∑ j, (B j)ᴴ * B j = 1), TC.simulationError T A B hA hB ≤ ε) :
    ∃ P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D),
      P.Alternating q ∧ P.Implements T ∧ P.ErrLE ε := by
  obtain ⟨P, hA, hI⟩ := TC.schedule_exists T q le_rfl
  exact ⟨P, hA, hI, TC.errLE_of_tree hT hI⟩

/-- Compile an adaptive tree of budget `q` with error at most `ε ≤ 1/2 - μ` into an unpadded
protocol `(AB)^q` (`CountLE q q`, `ErrLE ε`) whose fixed-error score is at least `3Δ / 4`. -/
theorem fixed_compile_score (fp : FixedParams) {k D : ℕ} [NeZero D] (S : TC.Sectors k D)
    (hk : fp.nScore ≤ 2 ^ k) {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)) {ε : ℝ}
    (hε : ε ≤ 1 / 2 - fp.μ)
    (hT : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1)
      (hB : ∑ j, (B j)ᴴ * B j = 1), TC.simulationError T A B hA hB ≤ ε) :
    ∃ P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D),
      P.Alternating q ∧ P.CountLE q q ∧ P.ErrLE ε ∧ 3 / 4 * fp.Δ ≤ fixedScore fp P S := by
  obtain ⟨P, hA, _, hP⟩ := fixed_compile_tree T hT
  exact ⟨P, hA, hA.countLE, hP, fixed_score_ge fp hP S hk hε⟩

/-- Standard-sectors form of `fixed_compile_score`, matching `TC.FixedErrorStatement`. -/
theorem fixed_compile_score_std (fp : FixedParams) {k D : ℕ} [NeZero D]
    (hk : fp.nScore ≤ 2 ^ k) (hD : 6 * 2 ^ k ≤ D) {q : ℕ} {M : Type} [Fintype M]
    [DecidableEq M]
    (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)) {ε : ℝ}
    (hε : ε ≤ 1 / 2 - fp.μ)
    (hT : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1)
      (hB : ∑ j, (B j)ᴴ * B j = 1), TC.simulationError T A B hA hB ≤ ε) :
    ∃ P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D),
      P.Alternating q ∧ P.CountLE q q ∧ P.ErrLE ε ∧
        3 / 4 * fp.Δ ≤ fixedScore fp P (TC.Sectors.std hD) :=
  fixed_compile_score fp (TC.Sectors.std hD) hk T hε hT

end Compile

end
end Indefinite.LApp
