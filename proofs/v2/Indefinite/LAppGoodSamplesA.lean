import Indefinite.LAppCalibration
import Indefinite.LAppDesign

/-!
# Good samples for Lemma 10, part A: event definition and deterministic consequences (`LAppGoodSamplesA`)

First, self-contained part of `LAppGoodSamples` (`[H9]`): the split of the shared `v` list into
its `A`- and `B`-parts (`SiVPart`), the good-sample event `Good` (`𝒢_K`), and all deterministic
matrix and calibration consequences on `Good` (`on_good`, `on_good_high`, `Ci_le_four_thirds_on_good`,
`abs_ci_sub_one_le_on_good`, `one_add_Si_update_none_ge_on_good`).  The probabilistic Freedman +
`1/4`-net bounds (`freedman_maskedEst_vec`, `bad_mass_le`, `bad_mass_le_exp`; `[H9]` (1)–(3)) are
in `Indefinite.LAppGoodSamples`, which imports and re-exports this file; consumers import
`Indefinite.LAppGoodSamples` only.

**Paper.**
* Appendix E (`sections/sampling.tex`), `app:counts`: "Since `b ≥ n`, except on negligible mass
  every `S_i` and each part of the shared list are bounded below by `-K T₀ I` at every position,
  after increasing `K` by a constant factor.  On these good samples `I + a S_i ⪰ 3I/4` for small
  `λ`, `‖C_i‖ ≤ 1 + O(λ)` and `av((I - C_i)²) = O(λ)` by the trace bound."
* `app:counts` (`eq:uncorrected`): "The other contribution is bounded below by `-O(T₀) I`" (uses
  the `A`-part of the shared `v` list, `SiVPart des pat false`).
* `app:mark`: "On good samples the diagonal Gram blocks are now `O(λ)` by `eq:maps` and the
  normalized trace estimate" (`abs_ci_sub_one_le_on_good`, paired with
  `LAppCalibrationA.avg_one_sub_sqrt_calibScalar_mul_sq_le`).
* `app:remaining`: "Work first on samples with `I + a S_s^{v,(-t)} ⪰ 3I/4`"
  (`one_add_Si_update_none_ge_on_good`, obtained directly from `Good` since omitting one trial
  shifts `a S_s` by at most `a n = λ / b ≤ λ`).

**Plan.**  Tier C outline Part 5.8 (row `LAppGoodSamples`: imports `LAppCalibration`,
`LAppFreedman`, `LAppNet`, `LAppDesign`; consumer `LAppTelescoping`); lower-bound appendix outline
claim `[H9]` (steps (4)–(5)) and §5.4 entry `LAppGoodSamples` (`Good`, `on_good`).

## Design note on `Good`

The plan's pseudocode wrote `{ω | ∀ list i, ∀ z ∈ 𝒩, -(K * T₀) ≤ re ⟪z, Si i ω z⟫}`.  A
one-sided bound on the net alone does not imply a Loewner lower bound `-(C K T₀) • 1 ≤ S_i`,
because `S_i` can have large positive eigenvalues (`‖S_i‖` can reach `2 m n`).  In both the paper
(`sampling.tex`: "Use a `1/4`-net of size `9^{2n}` on the centered matrices, then add back the
positive conditional means") and lower-bound appendix outline (`[H9]` (3)), the net is applied to the
*centered* matrix `S_i - P_i`, and adding back `P_i ⪰ 0` (`LAppNet.neg_le_of_net_sub`) yields the
full Loewner lower bound `-(K T₀) • 1 ≤ S_i`.  Defining `Good` directly by this Loewner lower
bound (for every `SampleList` and both parts of the shared `v` list, at every time `t : ℕ`) makes
`Good` a pure event on `SampleSeq L des`, independent of the boxes, input state, and record law:
* `LAppTelescoping` (`[H10]`) is purely deterministic on `r ∈ Good` (using `Ci_eq_inv_on_good` and
  `Ci_le_four_thirds_on_good` at both `t = i` and `t = i + 1`);
* `LAppCoherent` (`[H15]`) can share one `Good` set across polynomially many modified histories.

Note on constants in `on_good`: on `Good des pat T₀ K`, `a S_i ⪰ -(K λ) I`, so for `K λ ≤ 1/4`
we have the sharp explicit bounds `‖C_i‖ ≤ 1 + (4/3) K λ` and `av((1 - C_i)²) ≤ 2 (1 + K) λ`
(holding for every `k : ℕ`, including `k = 0`).  The factor `K` is necessary when `K` is a free
parameter (equality at `a S_i = -(K λ) I`); once `K` is fixed as an absolute constant (`K ≥ 40`
absorbs the net in `LAppGoodSamples.bad_mass_le_exp`), these are `1 + O(λ)` and `O(λ)`.

## Consumers

* `LAppGoodSamples`: proves `bad_mass_le`, `bad_mass_le_exp` for `Good`.
* `LAppTelescoping` (`[H10]`): `Good`, `one_add_Si_ge_on_good`, `Ci_eq_inv_on_good`,
  `Ci_le_four_thirds_on_good`, `on_good`, `on_good_high`.
* `LAppUncorrected` (`[H14]`): `SiVPart`, `Si_v_eq_add_SiVPart`, `Good.SiVPart_ge`.
* `LAppMarkScore` (`[H17]`): `avg_one_sub_Ci_sq_le_on_good`, `abs_ci_sub_one_le_on_good`.
* `LAppDerivG` (`[H28]`–`[H29]`): `one_add_Si_update_none_ge_on_good`,
  `one_add_Si_update_none_ge_on_good_high`.

## Proof routes

* `one_sub_inv_sq_le_add`: from `hX`, `X` is Hermitian (`(Matrix.le_iff.1 hX).isHermitian` +
  `(-α) • 1`) and every `x ∈ spectrum ℝ X` satisfies `-α ≤ x` (`TC.smul_one_le_iff`).  Write
  `(1 + X)⁻¹ = cfc (fun x => (1 + x)⁻¹) X` (`TC.inv_eq_cfc`, `TC.cfc_one_add`,
  `posDef_of_scalar_le`), hence `(1 - (1 + X)⁻¹)² = cfc (fun x => (1 - (1 + x)⁻¹)²) X`
  (`TC.cfc_const_eq`, `TC.cfc_sub_cfc`, `TC.cfc_mul_cfc`), and `X + (2α) • 1 = cfc (· + 2α) X`.
  Apply `TC.cfc_le_cfc_of_le` using the scalar inequality `(1 - (1 + x)⁻¹)² ≤ x + 2α` for `x ≥ -α`
  and `0 ≤ α ≤ 1/4`: for `x ≥ 0`, `x - (x/(1+x))² = x(1 + x + x²)/(1+x)² ≥ 0`; for `-α ≤ x < 0`,
  put `u = -x ∈ (0, α] ⊆ (0, 1/4]`: `(2α - u)(1 - u)² - u² ≥ u(9/16) - u(1/4) ≥ 0`.
* `avg_one_sub_Ci_sq_le_on_good`: rewrite `Ci` by `Ci_eq_inv_on_good`, apply
  `one_sub_inv_sq_le_add` with `X = (a : ℂ) • Si` and `α = K * lam`, take `re_avg_mono`, use
  `avg_add`, `avg_smul`, `avg_one`, `avg_Si_le` and `hbd`.
* `abs_ci_sub_one_le_on_good`: set `C := Cu des pat a i r`.  From `avg_Ci_ge`,
  `(1 + 2 lam)⁻¹ ≤ (avg C).re` (`≥ 4/5`), and `C ≤ (1 + (4/3) K lam) • 1` gives
  `(avg C).re ≤ 1 + (4/3) K lam ≤ 4/3`, so `|1 - (avg C).re| ≤ 2 (1 + K) lam` and
  `|1 - (avg C).re ^ 2| ≤ (14/3) (1 + K) lam`.  Expand `(avg ((1 - C)²)).re = 1 - 2 (avg C).re +
  (avg (C²)).re` to get `|(avg (C²)).re - 1| ≤ 6 (1 + K) lam` via `avg_one_sub_Ci_sq_le_on_good`.
  Divide `calibScalar_sub_one_eq hk (Cu_posDef …)` by `calibDenom C ≥ (1 - 2⁻¹) (4/5)² = 8/25`
  (`calibDenom_ge`), using `4^k ≥ 4`: `(14/3 + 6/4) / (8/25) = 925/48 ≤ 20`.
* `one_add_Si_update_none_ge_on_good`: `Si_update` and `est_none` give
  `Si … (update r t none) = Si … r - (if t < s then est … t (r t) else 0)`.  Each estimate
  satisfies `est des pat ℓ t (r t) ≤ (2^k : ℂ) • 1` (`LAppDesign.shadow_le` with `des.g_unit` /
  `des.conj.g_unit`, `LC.card_bits`), hence `Si … r - (2^k : ℂ) • 1 ≤ Si … (update r t none)`.
  Combine with `hr.Si_ge ℓ s`, scale by `a ≥ 0` (`QIT.cMatrix_ofReal_smul_le_smul`), and add `1`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

namespace LAppGoodSamplesAux

/-- Scalar monotonicity in the Loewner order: `a ≤ b → (a : ℂ) • 1 ≤ (b : ℂ) • 1`. -/
theorem smul_one_le_smul_one {ι : Type*} [DecidableEq ι] {a b : ℝ} (h : a ≤ b) :
    (a : ℂ) • (1 : Matrix ι ι ℂ) ≤ (b : ℂ) • (1 : Matrix ι ι ℂ) := by
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (sub_nonneg.2 h))

end LAppGoodSamplesAux

/-! ### Split of the shared `v` list into its `A`- and `B`-parts (`app:counts`, `[H14]`) -/

section VParts

variable {k L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool)

/-- The estimate contributed by slot `j` to the `b`-part (`false` = box `A`, `true` = box `B`) of
the common `v` list: `estV des b x` when `pat j = b`, and `0` otherwise. -/
def estVPart (b : Bool) (j : Fin L) (x : SampleRec des) : CMatrix (TC.Dat k) :=
  if pat j = b then estV des b x else 0

/-- **Partial sum of one part of the shared `v` list** (`sampling.tex` `app:counts`: "each part of
the shared list"; `[H14]` `eq:uncorrected`): sums `estV` over the slots `j < t` of box `b`. -/
def SiVPart (b : Bool) (t : ℕ) (r : SampleSeq L des) : CMatrix (TC.Dat k) :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin L => (j : ℕ) < t), estVPart des pat b j (r j)

@[simp] theorem estVPart_none (b : Bool) (j : Fin L) :
    estVPart des pat b j none = 0 := by
  unfold estVPart
  split_ifs <;> simp [estV]

theorem estVPart_isHermitian (b : Bool) (j : Fin L) (x : SampleRec des) :
    (estVPart des pat b j x).IsHermitian := by
  unfold estVPart
  split_ifs
  · exact estV_isHermitian des b x
  · exact Matrix.isHermitian_zero

theorem SiVPart_zero (b : Bool) (r : SampleSeq L des) :
    SiVPart des pat b 0 r = 0 := by
  simp [SiVPart]

theorem SiVPart_isHermitian (b : Bool) (t : ℕ) (r : SampleSeq L des) :
    (SiVPart des pat b t r).IsHermitian := by
  show (SiVPart des pat b t r)ᴴ = SiVPart des pat b t r
  rw [SiVPart, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ => (estVPart_isHermitian des pat b j (r j)).eq

theorem SiVPart_dependsBefore (b : Bool) (i : Fin L) :
    Records.DependsBefore (Rec := fun _ : Fin L => SampleRec des) i (SiVPart des pat b i) := by
  intro r r' h
  unfold SiVPart
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Finset.mem_filter.mp hj).2]

/-- The shared `v` list partial sum splits as its `A`-part plus its `B`-part
(`sampling.tex` `eq:uncorrected`, `[H14]`). -/
theorem Si_v_eq_add_SiVPart (t : ℕ) (r : SampleSeq L des) :
    Si des pat .v t r = SiVPart des pat false t r + SiVPart des pat true t r := by
  unfold Si SiVPart
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases h : pat j <;> simp [est, estVPart, h]

end VParts

/-! ### The good-sample event `𝒢_K` (`[H9]`) -/

section GoodDef

variable {k L : ℕ}

/-- **The good-sample event `𝒢_K`** (`sampling.tex` `app:counts`; plan `[H9]` `Good`):
every partial sum `S_t` of every list (`uA`, `uB`, `v`), and both the `A`-part and `B`-part of
the shared `v` list, are bounded below in the Loewner order by `-K T₀ I` at every time `t`. -/
def Good (des : Design (TC.Dat k)) (pat : Fin L → Bool) (T₀ K : ℝ) : Set (SampleSeq L des) :=
  {r | (∀ (ℓ : SampleList) (t : ℕ),
          ((-(K * T₀) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ Si des pat ℓ t r) ∧
       (∀ (b : Bool) (t : ℕ),
          ((-(K * T₀) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ SiVPart des pat b t r)}

theorem Good.Si_ge {des : Design (TC.Dat k)} {pat : Fin L → Bool} {T₀ K : ℝ}
    {r : SampleSeq L des} (hr : r ∈ Good des pat T₀ K) (ℓ : SampleList) (t : ℕ) :
    ((-(K * T₀) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ Si des pat ℓ t r :=
  hr.1 ℓ t

theorem Good.SiVPart_ge {des : Design (TC.Dat k)} {pat : Fin L → Bool} {T₀ K : ℝ}
    {r : SampleSeq L des} (hr : r ∈ Good des pat T₀ K) (b : Bool) (t : ℕ) :
    ((-(K * T₀) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ SiVPart des pat b t r :=
  hr.2 b t

/-- Monotonicity of `Good` in `K` (for `0 ≤ T₀`). -/
theorem Good.mono {des : Design (TC.Dat k)} {pat : Fin L → Bool} {T₀ K K' : ℝ}
    (hT₀ : 0 ≤ T₀) (hKK' : K ≤ K') :
    Good des pat T₀ K ⊆ Good des pat T₀ K' := by
  intro r hr
  have hle : -(K' * T₀) ≤ -(K * T₀) := by
    have := mul_le_mul_of_nonneg_right hKK' hT₀
    linarith
  have hmat := LAppGoodSamplesAux.smul_one_le_smul_one (ι := TC.Dat k) hle
  exact ⟨fun ℓ t => hmat.trans (hr.1 ℓ t), fun b t => hmat.trans (hr.2 b t)⟩

end GoodDef

/-! ### Matrix-level bounds for `(1 + X)⁻¹` when `X ⪰ -α I` -/

section MatrixBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Shifting a Loewner lower bound by `1`: `-α • 1 ≤ X` implies `(1 - α) • 1 ≤ 1 + X`. -/
theorem scalar_le_one_add_of_neg_le {X : Matrix ι ι ℂ} {α : ℝ}
    (hX : ((-α : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) ≤ X) :
    ((1 - α : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) ≤ 1 + X := by
  rw [Matrix.le_iff] at hX ⊢
  convert hX using 1
  push_cast
  rw [sub_smul, one_smul, neg_smul]
  abel

/-- Operator-norm bound for `(1 + X)⁻¹` when `-α • 1 ≤ X` and `0 ≤ α ≤ 1/4`:
`‖(1 + X)⁻¹‖ ≤ (1 - α)⁻¹ ≤ 1 + (4/3) α`. -/
theorem norm_inv_one_add_le {X : Matrix ι ι ℂ} {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 4)
    (hX : ((-α : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) ≤ X) :
    ‖(1 + X)⁻¹‖ ≤ 1 + (4 / 3 : ℝ) * α := by
  have hpos : (0 : ℝ) < 1 - α := by linarith
  have h1 := norm_inv_le_of_scalar_le hpos (scalar_le_one_add_of_neg_le hX)
  refine h1.trans ?_
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  nlinarith

/-- **Loewner trace-error bound (`[H9]` (5))**: for `-α • 1 ≤ X` with `0 ≤ α ≤ 1/4`,
`(1 - (1 + X)⁻¹)² ⪯ X + (2 α) • 1`.  Taking `avg` turns the trace bound `av X ≤ 2 λ` into
`av((1 - C_i)²) ≤ 2 (1 + K) λ`. -/
theorem one_sub_inv_sq_le_add {X : Matrix ι ι ℂ} {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 4)
    (hX : ((-α : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) ≤ X) :
    (1 - (1 + X)⁻¹) ^ 2 ≤ X + ((2 * α : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  have hXh : X.IsHermitian := by
    have hdiff : (X - ((-α : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian :=
      (Matrix.le_iff.1 hX).isHermitian
    have hs : (((-α : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
      show (((-α : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))ᴴ = ((-α : ℝ) : ℂ) • 1
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
        Complex.conj_ofReal]
    have hsum := hdiff.add hs
    rwa [sub_add_cancel] at hsum
  have hspec : ∀ x ∈ spectrum ℝ X, -α ≤ x := (TC.smul_one_le_iff hXh (-α)).1 hX
  have h1X_h : (1 + X).IsHermitian := Matrix.isHermitian_one.add hXh
  have h1X_pd : (1 + X).PosDef :=
    posDef_of_scalar_le (by linarith : (0 : ℝ) < 1 - α) (scalar_le_one_add_of_neg_le hX)
  have hinv : (1 + X)⁻¹ = cfc (fun x : ℝ => (1 + x)⁻¹) X := by
    rw [TC.inv_eq_cfc h1X_h h1X_pd.isUnit, TC.cfc_one_add hXh (fun x : ℝ => x⁻¹)]
  have hsub_cfc : 1 - (1 + X)⁻¹ = cfc (fun x : ℝ => 1 - (1 + x)⁻¹) X := by
    have h1 : (1 : Matrix ι ι ℂ) = cfc (fun _ : ℝ => (1 : ℝ)) X := by
      simpa using (TC.cfc_const_eq hXh 1).symm
    rw [hinv]
    nth_rw 1 [h1]
    rw [TC.cfc_sub_cfc]
  have hlhs : (1 - (1 + X)⁻¹) ^ 2 = cfc (fun x : ℝ => (1 - (1 + x)⁻¹) * (1 - (1 + x)⁻¹)) X := by
    rw [sq, hsub_cfc, TC.cfc_mul_cfc]
  have hrhs : X + ((2 * α : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) = cfc (fun x : ℝ => x + 2 * α) X := by
    rw [← TC.cfc_add_cfc, TC.cfc_id_eq hXh, TC.cfc_const_eq hXh (2 * α)]
  rw [hlhs, hrhs]
  refine TC.cfc_le_cfc_of_le fun x hx => ?_
  have hxa : -α ≤ x := hspec x hx
  have hpos : 0 < 1 + x := by linarith
  have hsub : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [hpos.ne']; ring
  rw [hsub, ← sq, div_pow, div_le_iff₀ (pow_pos hpos 2)]
  rcases le_or_gt 0 x with hx0 | hx0
  · have h1 : 0 ≤ x * (1 + x + x ^ 2) := mul_nonneg hx0 (by nlinarith)
    have h2 : 0 ≤ 2 * α * (1 + x) ^ 2 := by positivity
    nlinarith
  · have hu0 : 0 < -x := by linarith
    have huα : -x ≤ α := by linarith
    have hu4 : -x ≤ 1 / 4 := by linarith
    have h1 : -x ≤ x + 2 * α := by linarith
    have h2 : (9 / 16 : ℝ) ≤ (1 + x) ^ 2 := by nlinarith
    have h3 : (-x) ^ 2 ≤ (-x) * (9 / 16) := by nlinarith
    have h4 : (-x) * (9 / 16) ≤ (x + 2 * α) * (1 + x) ^ 2 :=
      mul_le_mul h1 h2 (by norm_num) (by linarith)
    nlinarith

end MatrixBounds

/-! ### Deterministic consequences on `Good` (`[H9]` (4)–(5)) -/

section OnGood

variable {k L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool)

/-- On `Good`, `1 + a S_t ⪰ (3/4) I` at every list `ℓ` and every time `t`
whenever `0 ≤ a` and `a (K T₀) ≤ 1/4`. -/
theorem one_add_Si_ge_on_good {T₀ K a : ℝ} (ha : 0 ≤ a) (hα : a * (K * T₀) ≤ 1 / 4)
    {r : SampleSeq L des} (hr : r ∈ Good des pat T₀ K) (ℓ : SampleList) (t : ℕ) :
    ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + (a : ℂ) • Si des pat ℓ t r := by
  have h1 : ((-(a * (K * T₀)) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
      (a : ℂ) • Si des pat ℓ t r := by
    have hsmul := QIT.cMatrix_ofReal_smul_le_smul ha (Good.Si_ge hr ℓ t)
    simpa [smul_smul, ← Complex.ofReal_mul, mul_neg] using hsmul
  exact (LAppGoodSamplesAux.smul_one_le_smul_one (by linarith : (3 / 4 : ℝ) ≤ 1 - a * (K * T₀))).trans
    (scalar_le_one_add_of_neg_le h1)

/-- On `Good`, no reset occurs: `C_t = (1 + a S_t)⁻¹` at every list `ℓ` and every time `t`. -/
theorem Ci_eq_inv_on_good {T₀ K a : ℝ} (ha : 0 ≤ a) (hα : a * (K * T₀) ≤ 1 / 4)
    {r : SampleSeq L des} (hr : r ∈ Good des pat T₀ K) (ℓ : SampleList) (t : ℕ) :
    Ci des pat a ℓ t r = (1 + (a : ℂ) • Si des pat ℓ t r)⁻¹ := by
  refine Ci_of_le des pat a ℓ t r ?_
  have h12 : (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ ((3 / 4 : ℝ) : ℂ) • 1 := by
    simpa [Complex.ofReal_inv, Complex.ofReal_ofNat] using
      LAppGoodSamplesAux.smul_one_le_smul_one (ι := TC.Dat k) (by norm_num : (2⁻¹ : ℝ) ≤ 3 / 4)
  exact h12.trans (one_add_Si_ge_on_good des pat ha hα hr ℓ t)

/-- On `Good`, `C_t ⪯ (4/3) I` at every list `ℓ` and every time `t` (the bound `C_{i+1} ⪯ (4/3) I`
used by `LAppTelescoping` `[H10]` (3)). -/
theorem Ci_le_four_thirds_on_good {T₀ K a : ℝ} (ha : 0 ≤ a) (hα : a * (K * T₀) ≤ 1 / 4)
    {r : SampleSeq L des} (hr : r ∈ Good des pat T₀ K) (ℓ : SampleList) (t : ℕ) :
    Ci des pat a ℓ t r ≤ ((4 / 3 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
  rw [Ci_eq_inv_on_good des pat ha hα hr ℓ t]
  have h := LC.inv_le_of_scalar_le (by norm_num : (0 : ℝ) < 3 / 4)
    (one_add_Si_ge_on_good des pat ha hα hr ℓ t)
  simpa [show ((3 / 4 : ℝ)⁻¹ : ℝ) = 4 / 3 by norm_num] using h

/-- On `Good`, `‖C_t‖ ≤ 1 + (4/3) a K T₀` (which is `1 + (4/3) K λ` when `a T₀ = λ`). -/
theorem norm_Ci_le_on_good {T₀ K a : ℝ} (ha : 0 ≤ a) (hKT : 0 ≤ K * T₀)
    (hα : a * (K * T₀) ≤ 1 / 4) {r : SampleSeq L des} (hr : r ∈ Good des pat T₀ K)
    (ℓ : SampleList) (t : ℕ) :
    ‖Ci des pat a ℓ t r‖ ≤ 1 + (4 / 3 : ℝ) * (a * (K * T₀)) := by
  rw [Ci_eq_inv_on_good des pat ha hα hr ℓ t]
  have h1 : ((-(a * (K * T₀)) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
      (a : ℂ) • Si des pat ℓ t r := by
    have hsmul := QIT.cMatrix_ofReal_smul_le_smul ha (Good.Si_ge hr ℓ t)
    simpa [smul_smul, ← Complex.ofReal_mul, mul_neg] using hsmul
  exact norm_inv_one_add_le (mul_nonneg ha hKT) hα h1

/-- On `Good`, the normalized squared deviation from the identity satisfies
`av((1 - C_t)²) ≤ 2 (1 + K) λ` (`[H9]` (5)). -/
theorem avg_one_sub_Ci_sq_le_on_good {T₀ K a lam : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hT₀ : 0 < T₀)
    (hlam_eq : a * T₀ = lam) (hKlam : K * lam ≤ 1 / 4)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {r : SampleSeq L des} (hr : r ∈ Good des pat T₀ K) (ℓ : SampleList) (t : ℕ) :
    (avg ((1 - Ci des pat a ℓ t r) ^ 2)).re ≤ 2 * (1 + K) * lam := by
  have hα_eq : a * (K * T₀) = K * lam := by rw [← hlam_eq]; ring
  have hα0 : 0 ≤ K * lam := by rw [← hα_eq]; exact mul_nonneg ha (mul_nonneg hK hT₀.le)
  have hα' : a * (K * T₀) ≤ 1 / 4 := by linarith
  rw [Ci_eq_inv_on_good des pat ha hα' hr ℓ t]
  have hX : ((-(K * lam) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
      (a : ℂ) • Si des pat ℓ t r := by
    have hsmul := QIT.cMatrix_ofReal_smul_le_smul ha (Good.Si_ge hr ℓ t)
    rw [smul_smul, ← Complex.ofReal_mul, show a * -(K * T₀) = -(a * (K * T₀)) by ring, hα_eq] at hsmul
    exact hsmul
  have hmono := re_avg_mono (one_sub_inv_sq_le_add hα0 hKlam hX)
  rw [avg_add, avg_smul, avg_smul_one, Complex.add_re, Complex.re_ofReal_mul,
    Complex.ofReal_re] at hmono
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hSi : a * (avg (Si des pat ℓ t r)).re ≤ 2 * lam := by
    calc a * (avg (Si des pat ℓ t r)).re
        ≤ a * ((L : ℝ) / (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (avg_Si_le des pat ℓ t r) ha
      _ = (a * (L : ℝ)) / (2 : ℝ) ^ k := by ring
      _ ≤ (2 * lam * (2 : ℝ) ^ k) / (2 : ℝ) ^ k :=
          div_le_div_of_nonneg_right hbd h2pos.le
      _ = 2 * lam := mul_div_cancel_right₀ (2 * lam) h2pos.ne'
  linarith

/-- **`on_good`** (plan §5.4, `[H9]` (4)–(5)): on `Good des pat T₀ K`, for `a T₀ = λ`, `K λ ≤ 1/4`,
and `a L ≤ 2 λ n`:
1. `(3/4) • 1 ≤ 1 + a S_t`;
2. no reset occurs (`C_t = (1 + a S_t)⁻¹`);
3. `‖C_t‖ ≤ 1 + (4/3) K λ`;
4. `av((1 - C_t)²) ≤ 2 (1 + K) λ`. -/
theorem on_good {T₀ K a lam : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hT₀ : 0 < T₀)
    (hlam_eq : a * T₀ = lam) (hKlam : K * lam ≤ 1 / 4)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {r : SampleSeq L des} (hr : r ∈ Good des pat T₀ K) (ℓ : SampleList) (t : ℕ) :
    ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + (a : ℂ) • Si des pat ℓ t r ∧
      Ci des pat a ℓ t r = (1 + (a : ℂ) • Si des pat ℓ t r)⁻¹ ∧
      ‖Ci des pat a ℓ t r‖ ≤ 1 + (4 / 3 : ℝ) * K * lam ∧
      (avg ((1 - Ci des pat a ℓ t r) ^ 2)).re ≤ 2 * (1 + K) * lam := by
  have hα : a * (K * T₀) = K * lam := by rw [← hlam_eq]; ring
  have hα' : a * (K * T₀) ≤ 1 / 4 := by linarith
  have hnorm := norm_Ci_le_on_good des pat ha (mul_nonneg hK hT₀.le) hα' hr ℓ t
  rw [hα, ← mul_assoc] at hnorm
  exact ⟨one_add_Si_ge_on_good des pat ha hα' hr ℓ t,
    Ci_eq_inv_on_good des pat ha hα' hr ℓ t, hnorm,
    avg_one_sub_Ci_sq_le_on_good des pat ha hK hT₀ hlam_eq hKlam hbd hr ℓ t⟩

/-- `on_good` specialized to `TC.HighParams` (`a = λ / T₀`, `L ≤ 2 m = 2 b N`). -/
theorem on_good_high {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hL : L ≤ 2 * HP.m)
    {K : ℝ} (hK : 0 ≤ K) (hKlam : K * cs.lam ≤ 1 / 4)
    {r : SampleSeq L des} (hr : r ∈ Good des pat HP.T₀ K) (ℓ : SampleList) (t : ℕ) :
    ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + (HP.a : ℂ) • Si des pat ℓ t r ∧
      Ci des pat HP.a ℓ t r = (1 + (HP.a : ℂ) • Si des pat ℓ t r)⁻¹ ∧
      ‖Ci des pat HP.a ℓ t r‖ ≤ 1 + (4 / 3 : ℝ) * K * cs.lam ∧
      (avg ((1 - Ci des pat HP.a ℓ t r) ^ 2)).re ≤ 2 * (1 + K) * cs.lam := by
  have hlam_eq : HP.a * HP.T₀ = cs.lam := div_mul_cancel₀ cs.lam HP.T₀_pos.ne'
  have hbd : HP.a * (L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hL' : (L : ℝ) ≤ 2 * (HP.b * 4 ^ k) := by
      calc (L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
        _ = 2 * (HP.b * 4 ^ k) := by rw [HP.hm]
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    refine (mul_le_mul_of_nonneg_left hL' HP.a_pos.le).trans_eq ?_
    rw [TC.HighParams.a, TC.HighParams.T₀, h4]
    field_simp [HP.b_pos.ne', h2.ne']
  exact on_good des pat HP.a_pos.le hK HP.T₀_pos hlam_eq hKlam hbd hr ℓ t

/-- **Deviation of the calibration scalar `c_i` on `Good`** (for `LAppMarkScore`, `[H17]` (2)):
for `k ≥ 1`, `λ ≤ 1/8`, `K λ ≤ 1/4`, `a T₀ = λ`, `a L ≤ 2 λ n`, `|c_i - 1| ≤ 20 (1 + K) λ`.
(Requires `1 ≤ k`: at `k = 0`, `c_i = 0`.) -/
theorem abs_ci_sub_one_le_on_good (hk : 1 ≤ k) {T₀ K a lam : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hT₀ : 0 < T₀) (hlam_eq : a * T₀ = lam) (hlam8 : lam ≤ 1 / 8) (hKlam : K * lam ≤ 1 / 4)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {r : SampleSeq L des} (hr : r ∈ Good des pat T₀ K) (i : Fin L) :
    |ci des pat a i r - 1| ≤ 20 * (1 + K) * lam := by
  have hlam0 : 0 ≤ lam := by rw [← hlam_eq]; exact mul_nonneg ha hT₀.le
  have hα_eq : a * (K * T₀) = K * lam := by rw [← hlam_eq]; ring
  have hα' : a * (K * T₀) ≤ 1 / 4 := by linarith
  let C : CMatrix (TC.Dat k) := Cu des pat a i r
  have hC_pd : C.PosDef := Cu_posDef des pat a i r
  have hC_h : C.IsHermitian := hC_pd.isHermitian
  have havg_lo : (1 + 2 * lam)⁻¹ ≤ (avg C).re :=
    avg_Ci_ge des pat a ha hlam0 hbd (uList (pat i)) i r
  have h45 : (4 / 5 : ℝ) ≤ (avg C).re := by
    refine le_trans ?_ havg_lo
    rw [le_inv_comm₀ (by norm_num) (by linarith)]
    linarith
  have hnorm_C : ‖C‖ ≤ 1 + (4 / 3 : ℝ) * K * lam :=
    (norm_Ci_le_on_good des pat ha (mul_nonneg hK hT₀.le) hα' hr (uList (pat i)) i).trans_eq
      (by rw [hα_eq]; ring)
  have hC_le : C ≤ ((1 + (4 / 3 : ℝ) * K * lam : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) :=
    (TC.le_smul_one_iff hC_h _).2 fun x hx =>
      (TC.spectrum_subset_Icc hC_h hnorm_C hx).2
  have havg_hi : (avg C).re ≤ 1 + (4 / 3 : ℝ) * K * lam := by
    have hm := re_avg_mono hC_le
    rwa [avg_smul_one, Complex.ofReal_re] at hm
  have hdiff_lo : -(2 * (1 + K) * lam) ≤ (avg C).re - 1 := by
    have h1 : 1 - (1 + 2 * lam)⁻¹ ≤ 2 * lam := by
      have hp : 0 < 1 + 2 * lam := by linarith
      rw [inv_eq_one_div]
      have : 1 - 1 / (1 + 2 * lam) = 2 * lam / (1 + 2 * lam) := by field_simp [hp.ne']; ring
      have h2 : 2 * lam / (1 + 2 * lam) ≤ 2 * lam := div_le_self (by linarith) (by linarith)
      linarith
    have hKlam0 : 0 ≤ K * lam := mul_nonneg hK hlam0
    linarith
  have hdiff_hi : (avg C).re - 1 ≤ 2 * (1 + K) * lam := by
    have hKlam0 : 0 ≤ K * lam := mul_nonneg hK hlam0
    linarith
  have habs_diff : |1 - (avg C).re| ≤ 2 * (1 + K) * lam := by
    rw [abs_le]
    constructor <;> linarith
  have havg_sum_le : |1 + (avg C).re| ≤ 7 / 3 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have h1_sub_sq : |1 - (avg C).re ^ 2| ≤ (14 / 3 : ℝ) * (1 + K) * lam := by
    rw [show 1 - (avg C).re ^ 2 = (1 - (avg C).re) * (1 + (avg C).re) by ring, abs_mul]
    calc |1 - (avg C).re| * |1 + (avg C).re|
        ≤ (2 * (1 + K) * lam) * (7 / 3) :=
          mul_le_mul habs_diff havg_sum_le (abs_nonneg _) (by nlinarith)
      _ = (14 / 3 : ℝ) * (1 + K) * lam := by ring
  have hsq_exp : (avg ((1 - C) ^ 2)).re = 1 - 2 * (avg C).re + (avg (C ^ 2)).re := by
    have heq : (1 - C) ^ 2 = (1 : CMatrix (TC.Dat k)) - (2 : ℂ) • C + C ^ 2 := by
      simp only [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, two_smul]
      abel
    rw [heq, avg_add, avg_sub, avg_one, avg_smul, Complex.add_re, Complex.sub_re,
      Complex.one_re, Complex.mul_re]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  have hsq_nn : 0 ≤ (avg ((1 - C) ^ 2)).re := by
    refine re_avg_nonneg ?_
    have h1Ch : (1 - C)ᴴ = 1 - C := (Matrix.isHermitian_one.sub hC_h).eq
    rw [sq]
    nth_rw 1 [← h1Ch]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - C)
  have hsq_le : (avg ((1 - C) ^ 2)).re ≤ 2 * (1 + K) * lam :=
    avg_one_sub_Ci_sq_le_on_good des pat ha hK hT₀ hlam_eq hKlam hbd hr (uList (pat i)) i
  have hC2_sub : |(avg (C ^ 2)).re - 1| ≤ 6 * (1 + K) * lam := by
    have hid : (avg (C ^ 2)).re - 1 = (avg ((1 - C) ^ 2)).re - 2 * (1 - (avg C).re) := by
      linarith
    rw [hid]
    calc |(avg ((1 - C) ^ 2)).re - 2 * (1 - (avg C).re)|
        ≤ |(avg ((1 - C) ^ 2)).re| + |2 * (1 - (avg C).re)| := abs_sub _ _
      _ = (avg ((1 - C) ^ 2)).re + 2 * |1 - (avg C).re| := by
          rw [abs_of_nonneg hsq_nn, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * (1 + K) * lam + 2 * (2 * (1 + K) * lam) := by linarith
      _ = 6 * (1 + K) * lam := by ring
  have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have h4k : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
    calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
      _ ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hden_ge : (8 / 25 : ℝ) ≤ calibDenom C := by
    refine le_trans ?_ (calibDenom_ge hC_pd.posSemidef)
    have h1 : (1 / 2 : ℝ) ≤ 1 - ((2 : ℝ) ^ k)⁻¹ := by
      have : ((2 : ℝ) ^ k)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2k
      linarith
    have h2 : (16 / 25 : ℝ) ≤ (avg C).re ^ 2 := by nlinarith
    have h3 : (1 / 2 : ℝ) * (16 / 25) ≤ (1 - ((2 : ℝ) ^ k)⁻¹) * (avg C).re ^ 2 :=
      mul_le_mul h1 h2 (by norm_num) (by linarith)
    linarith
  have hden_pos : 0 < calibDenom C := lt_of_lt_of_le (by norm_num) hden_ge
  rw [ci, calibScalar_sub_one_eq hk hC_pd, abs_div, abs_of_pos hden_pos]
  have hnum : |1 - (avg C).re ^ 2 + ((avg (C ^ 2)).re - 1) / (4 : ℝ) ^ k| ≤
      ((14 / 3 : ℝ) + 6 / 4) * (1 + K) * lam := by
    calc |1 - (avg C).re ^ 2 + ((avg (C ^ 2)).re - 1) / (4 : ℝ) ^ k|
        ≤ |1 - (avg C).re ^ 2| + |((avg (C ^ 2)).re - 1) / (4 : ℝ) ^ k| := abs_add_le _ _
      _ = |1 - (avg C).re ^ 2| + |(avg (C ^ 2)).re - 1| / (4 : ℝ) ^ k := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ k)]
      _ ≤ (14 / 3 : ℝ) * (1 + K) * lam + (6 * (1 + K) * lam) / 4 := by
          refine add_le_add h1_sub_sq ?_
          exact (div_le_div_of_nonneg_right hC2_sub (by positivity)).trans
            (div_le_div_of_nonneg_left (by nlinarith) (by norm_num) h4k)
      _ = ((14 / 3 : ℝ) + 6 / 4) * (1 + K) * lam := by ring
  calc |1 - (avg C).re ^ 2 + ((avg (C ^ 2)).re - 1) / (4 : ℝ) ^ k| / calibDenom C
      ≤ (((14 / 3 : ℝ) + 6 / 4) * (1 + K) * lam) / (8 / 25) :=
        (div_le_div_of_nonneg_right hnum hden_pos.le).trans
          (div_le_div_of_nonneg_left (by nlinarith) (by norm_num) hden_ge)
    _ = (925 / 48 : ℝ) * (1 + K) * lam := by ring
    _ ≤ 20 * (1 + K) * lam := by nlinarith

/-- **Omitted-trial lower bound on `Good`** (for `LAppSampleChange` / `LAppDerivG`, `[H28]`):
omitting one slot `t` shifts `S_s` downward by at most `n I`, so on `Good` with
`a K T₀ + a n ≤ 1/4` we still have `1 + a S_s^{(-t)} ⪰ (3/4) I` for every `ℓ`, `s`, `t`,
without any extra union bound. -/
theorem one_add_Si_update_none_ge_on_good {T₀ K a : ℝ} (ha : 0 ≤ a)
    (hα : a * (K * T₀) + a * (2 : ℝ) ^ k ≤ 1 / 4)
    {r : SampleSeq L des} (hr : r ∈ Good des pat T₀ K) (ℓ : SampleList) (s : ℕ) (t : Fin L) :
    ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
      1 + (a : ℂ) • Si des pat ℓ s (Function.update r t none) := by
  have hcard : ((Fintype.card (TC.Dat k) : ℂ)) = (((2 : ℝ) ^ k : ℝ) : ℂ) := by
    rw [LC.card_bits]
    push_cast
    rfl
  have hest_le : est des pat ℓ t (r t) ≤ (((2 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
    have h0 : (0 : CMatrix (TC.Dat k)) ≤ (((2 : ℝ) ^ k : ℝ) : ℂ) • 1 :=
      (Matrix.PosSemidef.one.smul
        (Complex.zero_le_real.2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k))).nonneg
    cases ℓ with
    | uA =>
      dsimp only [est]
      split_ifs
      · exact h0
      · cases hrt : r t with
        | none => exact h0
        | some p => simpa [estU, hcard] using shadow_le (des.g_unit p.1)
    | uB =>
      dsimp only [est]
      split_ifs
      · cases hrt : r t with
        | none => exact h0
        | some p => simpa [estU, hcard] using shadow_le (des.g_unit p.1)
      · exact h0
    | v =>
      dsimp only [est]
      cases hrt : r t with
      | none => exact h0
      | some p =>
        cases hpat : pat t
        · simpa [estV, hpat, hcard] using shadow_le (des.g_unit p.2)
        · simpa [estV, hpat, hcard, Design.conj_g] using shadow_le (des.conj.g_unit p.2)
  have hshift : Si des pat ℓ s r - (((2 : ℝ) ^ k : ℝ) : ℂ) • 1 ≤
      Si des pat ℓ s (Function.update r t none) := by
    rw [Si_update, est_none, zero_sub]
    split_ifs
    · rw [Matrix.le_iff] at hest_le ⊢
      convert hest_le using 1
      abel
    · rw [add_zero, Matrix.le_iff, sub_sub_cancel]
      exact Matrix.PosSemidef.one.smul
        (Complex.zero_le_real.2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k))
  have hSi_lo : ((-(K * T₀ + (2 : ℝ) ^ k) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
      Si des pat ℓ s (Function.update r t none) := by
    refine le_trans ?_ hshift
    have hge := Good.Si_ge hr ℓ s
    rw [Matrix.le_iff] at hge ⊢
    convert hge using 1
    push_cast
    rw [neg_add, add_smul, neg_smul, neg_smul]
    abel
  have hsmul : ((-(a * (K * T₀) + a * (2 : ℝ) ^ k) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
      (a : ℂ) • Si des pat ℓ s (Function.update r t none) := by
    have h := QIT.cMatrix_ofReal_smul_le_smul ha hSi_lo
    rw [smul_smul, ← Complex.ofReal_mul,
      show a * -(K * T₀ + (2 : ℝ) ^ k) = -(a * (K * T₀) + a * (2 : ℝ) ^ k) by ring] at h
    exact h
  exact (LAppGoodSamplesAux.smul_one_le_smul_one
    (by linarith : (3 / 4 : ℝ) ≤ 1 - (a * (K * T₀) + a * (2 : ℝ) ^ k))).trans
    (scalar_le_one_add_of_neg_le hsmul)

/-- `one_add_Si_update_none_ge_on_good` specialized to `TC.HighParams`: `(K + 1) λ ≤ 1/4` suffices
because `a n = λ / b ≤ λ`. -/
theorem one_add_Si_update_none_ge_on_good_high {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    {K : ℝ} (hKlam : (K + 1) * cs.lam ≤ 1 / 4)
    {r : SampleSeq L des} (hr : r ∈ Good des pat HP.T₀ K) (ℓ : SampleList) (s : ℕ) (t : Fin L) :
    ((3 / 4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
      1 + (HP.a : ℂ) • Si des pat ℓ s (Function.update r t none) := by
  refine one_add_Si_update_none_ge_on_good des pat HP.a_pos.le ?_ hr ℓ s t
  have h1 : HP.a * (K * HP.T₀) = K * cs.lam := by
    have hlam : HP.a * HP.T₀ = cs.lam := div_mul_cancel₀ cs.lam HP.T₀_pos.ne'
    calc HP.a * (K * HP.T₀) = K * (HP.a * HP.T₀) := by ring
      _ = K * cs.lam := by rw [hlam]
  have h2 : HP.a * (2 : ℝ) ^ k ≤ cs.lam := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have heq : HP.a * (2 : ℝ) ^ k = cs.lam / HP.b := by
      rw [TC.HighParams.a, TC.HighParams.T₀]
      field_simp [HP.b_pos.ne', h2pos.ne']
    rw [heq]
    exact div_le_self cs.lam_pos.le HP.one_le_b
  linarith

end OnGood

end

end Indefinite.LApp
