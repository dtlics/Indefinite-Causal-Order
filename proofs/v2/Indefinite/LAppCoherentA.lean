import Indefinite.LAppCounts
import Indefinite.LAppLoewner

/-!
# Coherent sums of modified histories, part A: `rowsign`, Gaussian tails, count slack, and Halmos dilations (`LAppCoherentA`, `[H15]`)

First, self-contained part of the Tier C module `LAppCoherent` (claim `[H15]`), recreated to supply
all foundational coherent-sum machinery imported and re-exported by `Indefinite.LAppCoherent`.
Consumers (`LAppSumChi`, `LAppSignedL`, `LAppDerivG`) import only `Indefinite.LAppCoherent`.

**Paper.**  Appendix E (`sections/sampling.tex`):
* Lines 198–224 (end of `app:counts`): coherent sums of polynomially many histories with `O(1)`
  bounded local insertions each; Halmos dilations performing local contractions at their own slots
  with failure outcomes; `O(1)` count slack at changed sites; common exceptional set; `eq:rowsign`.
* Lines 305–358 (`app:signed`, `eq:costtwo`, `eq:signed`): coherent Gaussian tails.

**Plan.**  Tier C outline Part 5.8 (row `LAppCoherent`: imports `LAppCounts`,
`LAppLoewner`; consumers `LAppSumChi`, `LAppSignedL`, `LAppDerivG`); lower-bound appendix outline
claim `[H15]` (Part 1.D, Part 2.D steps (1)–(4), flag FL18) and §5.4 entry `LAppCoherent`.

## Contents

1. **Summed and coherent `eq:rowsign` (`[H15]` (3)–(4)):**
   * `rowsign_sum`: summed version of `LAppLoewner.rowsign` over an outer finset `t`;
   * `coherent_rowsign`: `N ≤ L B + √(ε B)` from `∑ r ∈ t, ∑ i ∈ s r, ⟨A r i⟩_{w r} ≤ L N + ε`
     (`0 ≤ L`, `0 ≤ ε`);
   * `coherent_rowsign_of_one_le`: `N ≤ 2 L B + ε` when `1 ≤ L`.
2. **Gaussian coherent-sum bounds (`[H15]` (1), for `LAppSignedL`):**
   * `gaussNu_sum_le`: `(gaussNu k (∑ a ∈ I, ξ a)).real E ≤ |I| ∑ a ∈ I, (gaussNu k (ξ a)).real E`;
   * `coherent_gauss_bound`: bounded observable `0 ≤ f ≤ M_all`, `f ≤ M` off `E`;
   * `coherent_gauss_bound_sq`: unbounded observable with `f²` integrable under each `gaussNu k (ξ a)`,
     via Cauchy–Schwarz on `E`.
3. **Coherent abstract Bell-sum bounds (`[H15]` (1)):**
   * `coherent_bellSum_of_count_tails`: wraps `LAppCounts.bellSum_of_count_tails` for a coherent sum
     `w ω = ∑ a ∈ I, ξ a ω` with per-summand tail bounds `ε_dir a`, `ε_bad a`;
   * `coherent_bellSum_sub_of_count_tails`: wraps `LAppCounts.bellSum_sub_of_count_tails` similarly.
4. **FL18 `O(1)` count-slack bounds:**
   * `sum_regCountProj_gt_union_le`: drops a disjoint register set `B` of card `≤ q` with slack `q`
     in the one-sided upper count tail `K₁ + q < c`;
   * `sum_regCountProj_abs_sub_union_le`: drops `B` with slack `q` in the two-sided tail
     `d + q < |c - r|`.
5. **Halmos unitary dilation, `SameSched`, and `junkMap` (`[H15]` (2)):**
   * `junkMap`, `junkMap_one`, `junkMap_mul`, `junkMap_mul_envRegOp`, `junkMap_mulVec_normSq_le`;
   * `flagProjZero`, `norm_flagProjZero_le`;
   * `halmosUnitary`, `halmosUnitary_mem_unitaryGroup`;
   * `SameSched`, `SameSched.toProtocol`, `SameSched.refl`, `SameSched.dilatePre`,
     `SameSched.dilatePost`;
   * `preInsSlotOps`, `postInsSlotOps`, `junkMap_flagProjZero_recFinal_dilatePre`,
     `junkMap_flagProjZero_recFinal_dilatePost`.

## Conventions

* All statements hold at edge cases `I = ∅`, `t = ∅`, `s r = ∅`, `B = ∅`, `q = 0`, `k = 0`, `L = 0`,
  `P.L = 0`, and empty index types.
* `junkMap` keeps `{Out R Lab : Type}` and `{L : ℕ}` implicit-named so callers can write
  `junkMap (Out := Out) (R := R) (Lab := Lab) (L := L) E`.
* `SameSched P` shares `P.L` and `P.pattern` definitionally with `P`, so `Q.toProtocol.L = P.L`
  and `Q.toProtocol.pattern = P.pattern` hold by `rfl`.
* Private helpers live in `Indefinite.LApp.LAppCoherentAAux`.

## Proof routes

* `rowsign_sum`: apply `rowsign` for each `r ∈ t`, take square roots, sum over `r ∈ t`, apply
  `Real.sum_mul_le_sqrt_mul_sqrt`, and square both nonnegative sides.
* `coherent_rowsign`: from `rowsign_sum`, `N ^ 2 ≤ (L * N + ε) * B`; if `L * B + √(ε * B) < N`
  then `N - L * B > √(ε * B) ≥ 0`, giving `N * (N - L * B) > ε * B`, contradiction.
  `coherent_rowsign_of_one_le`: `√(ε * B) ≤ L * B + ε` since `(L * B + ε) ^ 2 ≥ 2 * L * B * ε ≥ ε * B`.
* `gaussNu_sum_le`: rewrite `measureReal_def` and `withDensity_apply _ hE`, apply coordinatewise
  Cauchy–Schwarz to `gaussBra k g *ᵥ ∑ a ∈ I, ξ a = ∑ a ∈ I, gaussBra k g *ᵥ ξ a`, and pull the
  finite sum out of the `lintegral`.
* `coherent_gauss_bound`, `coherent_gauss_bound_sq`: split `∫ f ∂ν_w = ∫_{Eᶜ} f + ∫_E f`; bound the
  first by `M * ν_w(univ) = M * ∑ ‖w‖²` (`gaussNu_real_univ`); on `E`, bound the density `ρ_w(g)`
  by `|I| ∑_{a ∈ I} ρ_a(g)` pointwise, yielding `|I| ∑_{a ∈ I} ∫_E f ∂ν_{ξ a}`, and finish by
  `M_all * ν_{ξ a}(E)` or Cauchy–Schwarz (`integral_mul_le_Lp_mul_Lq` / `Real.sqrt`) on `f` and
  `E.indicator 1`.
* `coherent_bellSum_of_count_tails`, `coherent_bellSum_sub_of_count_tails`: apply
  `bellSum_of_count_tails` / `bellSum_sub_of_count_tails` with `ε_dir' = |I| * ∑ a ∈ I, ε_dir a`
  and `ε_bad' = |I| * ∑ a ∈ I, ε_bad a`, checking `hdir` via `regCountProj_sum_le` (with unit vector
  `star_ofLp_dotProduct_ofLp_eq_one` + `norm_of_mem_sphereNet`, and `star_star_dotProduct_star_eq_one`
  in the centered case) and `hbad` via coordinatewise Cauchy–Schwarz.
* `sum_regCountProj_gt_union_le`, `sum_regCountProj_abs_sub_union_le`: for `Disjoint S B`, split
  `A ⊆ S ∪ B` into `A₁ = A ∩ S` and `A₂ = A ∩ B` (`regDirWord (S ∪ B) (A₁ ∪ A₂) = regDirWord S A₁ *
  regDirWord B A₂`), relax the cardinality condition using `|A₂| ≤ |B| ≤ q` (each `regDirWord` is
  positive semidefinite), sum `regDirWord B A₂` over all `A₂ ⊆ B` to `regPresProj ℛ B`, and drop
  `regPresProj ℛ B ≤ 1` (commuting with `regCountProj ℛ S`).
* `halmosUnitary_mem_unitaryGroup`: `1 - Cᴴ * C` and `1 - C * Cᴴ` are PSD from `‖C‖ ≤ 1`;
  Lagrange interpolation on the union of their spectra gives `C * √(1 - Cᴴ * C) = √(1 - C * Cᴴ) * C`
  and its adjoint; direct block multiplication gives `Uᴴ * U = 1`, hence `U * Uᴴ = 1`.
* `junkMap_flagProjZero_recFinal_dilatePre`, `junkMap_flagProjZero_recFinal_dilatePost`: rewrite
  `recFinal` via `devFinal_eq`, commute `devOut` past `junkMap (flagProjZero Q.Junk)` using
  `junkMap_mul_envRegOp`, and track by induction on `t : ℕ` that `history` of the dilated protocol
  at time `t` carries the pre- or post-inserted history on `flag = false` (and stays independent of
  `flag = true` after slot `s`, because `slotOp`, `midOp`, and `postOp` act as identity on `Bool`).
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix QIT MeasureTheory

namespace Indefinite.LApp

noncomputable section

namespace LAppCoherentAAux

/-- Coordinatewise Cauchy–Schwarz: `‖∑ a ∈ I, c a‖² ≤ |I| · ∑ a ∈ I, ‖c a‖²`. -/
private theorem norm_sum_sq_le {κ : Type*} (I : Finset κ) (c : κ → ℂ) :
    ‖∑ a ∈ I, c a‖ ^ 2 ≤ (I.card : ℝ) * ∑ a ∈ I, ‖c a‖ ^ 2 := by
  calc ‖∑ a ∈ I, c a‖ ^ 2
      ≤ (∑ a ∈ I, ‖c a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ a ∈ I, (1 : ℝ) * ‖c a‖) ^ 2 := by simp
    _ ≤ (∑ _a ∈ I, (1 : ℝ) ^ 2) * ∑ a ∈ I, ‖c a‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (I.card : ℝ) * ∑ a ∈ I, ‖c a‖ ^ 2 := by simp

/-- Vector-sum Cauchy–Schwarz: `∑ ω, ‖(∑ a ∈ I, v a) ω‖² ≤ |I| · ∑ a ∈ I, ∑ ω, ‖v a ω‖²`. -/
theorem sum_norm_sq_sum_le {α κ : Type*} [Fintype α] (I : Finset κ) (v : κ → α → ℂ) :
    ∑ ω, ‖(∑ a ∈ I, v a) ω‖ ^ 2 ≤ (I.card : ℝ) * ∑ a ∈ I, ∑ ω, ‖v a ω‖ ^ 2 := by
  calc ∑ ω, ‖(∑ a ∈ I, v a) ω‖ ^ 2
      = ∑ ω, ‖∑ a ∈ I, v a ω‖ ^ 2 := by simp [Finset.sum_apply]
    _ ≤ ∑ ω, (I.card : ℝ) * ∑ a ∈ I, ‖v a ω‖ ^ 2 :=
        Finset.sum_le_sum fun ω _ => norm_sum_sq_le I (fun a => v a ω)
    _ = (I.card : ℝ) * ∑ a ∈ I, ∑ ω, ‖v a ω‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]

/-- `Re ⟨w, P w⟩ = ∑ ω, ‖(P w) ω‖²` for a Hermitian idempotent matrix `P`. -/
private theorem re_quad_eq_sum_norm_sq_of_proj {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℂ} (hH : P.IsHermitian) (hsq : P * P = P) (w : α → ℂ) :
    (star w ⬝ᵥ (P *ᵥ w)).re = ∑ ω, ‖(P *ᵥ w) ω‖ ^ 2 := by
  rw [TC.sum_norm_sq_mulVec_eq, hH.eq, hsq]

end LAppCoherentAAux

/-! ### Summed and coherent `eq:rowsign` (`[H15]` (3)–(4)) -/

section CoherentRowsign

variable {Ω ι κ : Type*} [Fintype Ω]

/-- **Summed `eq:rowsign`** (`[H15]` (3)): summing `LAppLoewner.rowsign` over an outer finset `t`
via Cauchy–Schwarz gives `(∑_{r ∈ t} ‖w r‖²)² ≤ (∑_{r ∈ t} ∑_{i ∈ s r} ⟨A r i⟩_{w r}) ·
(∑_{r ∈ t} ∑_{i ∈ s r} ⟨A r i⟩_{z r i})`. -/
theorem rowsign_sum (t : Finset ι) (s : ι → Finset κ) {A J : ι → κ → Matrix Ω Ω ℂ}
    (hJ : ∀ r ∈ t, ∀ i ∈ s r, -A r i ≤ J r i ∧ J r i ≤ A r i)
    (z : ι → κ → Ω → ℂ) {w : ι → Ω → ℂ}
    (hw : ∀ r ∈ t, w r = ∑ i ∈ s r, J r i *ᵥ z r i) :
    (∑ r ∈ t, ∑ ω, ‖w r ω‖ ^ 2) ^ 2 ≤
      (∑ r ∈ t, ∑ i ∈ s r, (star (w r) ⬝ᵥ (A r i *ᵥ w r)).re) *
        (∑ r ∈ t, ∑ i ∈ s r, (star (z r i) ⬝ᵥ (A r i *ᵥ z r i)).re) := by
  have hX : ∀ r ∈ t, 0 ≤ ∑ i ∈ s r, (star (w r) ⬝ᵥ (A r i *ᵥ w r)).re := fun r hr =>
    Finset.sum_nonneg fun i hi =>
      (Complex.nonneg_iff.1 ((posSemidef_of_pm (hJ r hr i hi)).dotProduct_mulVec_nonneg _)).1
  have hY : ∀ r ∈ t, 0 ≤ ∑ i ∈ s r, (star (z r i) ⬝ᵥ (A r i *ᵥ z r i)).re := fun r hr =>
    Finset.sum_nonneg fun i hi =>
      (Complex.nonneg_iff.1 ((posSemidef_of_pm (hJ r hr i hi)).dotProduct_mulVec_nonneg _)).1
  have hsum : ∑ r ∈ t, ∑ ω, ‖w r ω‖ ^ 2 ≤
      Real.sqrt (∑ r ∈ t, ∑ i ∈ s r, (star (w r) ⬝ᵥ (A r i *ᵥ w r)).re) *
        Real.sqrt (∑ r ∈ t, ∑ i ∈ s r, (star (z r i) ⬝ᵥ (A r i *ᵥ z r i)).re) := by
    calc ∑ r ∈ t, ∑ ω, ‖w r ω‖ ^ 2
        ≤ ∑ r ∈ t, Real.sqrt (∑ i ∈ s r, (star (w r) ⬝ᵥ (A r i *ᵥ w r)).re) *
            Real.sqrt (∑ i ∈ s r, (star (z r i) ⬝ᵥ (A r i *ᵥ z r i)).re) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have h := rowsign (s r) (hJ r hr) (z r) (hw r hr)
          rw [← Real.sqrt_mul (hX r hr)]
          exact Real.le_sqrt_of_sq_le h
      _ ≤ Real.sqrt (∑ r ∈ t, Real.sqrt (∑ i ∈ s r, (star (w r) ⬝ᵥ (A r i *ᵥ w r)).re) ^ 2) *
            Real.sqrt (∑ r ∈ t, Real.sqrt (∑ i ∈ s r, (star (z r i) ⬝ᵥ (A r i *ᵥ z r i)).re) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt t _ _
      _ = _ := by
          rw [Finset.sum_congr rfl fun r hr => Real.sq_sqrt (hX r hr),
            Finset.sum_congr rfl fun r hr => Real.sq_sqrt (hY r hr)]
  calc (∑ r ∈ t, ∑ ω, ‖w r ω‖ ^ 2) ^ 2
      ≤ (Real.sqrt (∑ r ∈ t, ∑ i ∈ s r, (star (w r) ⬝ᵥ (A r i *ᵥ w r)).re) *
          Real.sqrt (∑ r ∈ t, ∑ i ∈ s r, (star (z r i) ⬝ᵥ (A r i *ᵥ z r i)).re)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          hsum 2
    _ = _ := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg hX), Real.sq_sqrt (Finset.sum_nonneg hY)]

/-- **Coherent `eq:rowsign`** (`[H15]` (3)–(4), plan §5.4): if `±J r i ⪯ A r i`,
`w r = ∑_{i ∈ s r} J r i *ᵥ z r i`, and `∑_r ∑_i ⟨A r i⟩_{w r} ≤ L ∑_r ‖w r‖² + ε` with
`0 ≤ L`, `0 ≤ ε`, then `∑_r ‖w r‖² ≤ L B + √(ε B)` where `B = ∑_r ∑_i ⟨A r i⟩_{z r i}`. -/
theorem coherent_rowsign (t : Finset ι) (s : ι → Finset κ) {A J : ι → κ → Matrix Ω Ω ℂ}
    (hJ : ∀ r ∈ t, ∀ i ∈ s r, -A r i ≤ J r i ∧ J r i ≤ A r i)
    (z : ι → κ → Ω → ℂ) {w : ι → Ω → ℂ}
    (hw : ∀ r ∈ t, w r = ∑ i ∈ s r, J r i *ᵥ z r i)
    {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hA : ∑ r ∈ t, ∑ i ∈ s r, (star (w r) ⬝ᵥ (A r i *ᵥ w r)).re ≤
      L * (∑ r ∈ t, ∑ ω, ‖w r ω‖ ^ 2) + ε) :
    let B : ℝ := ∑ r ∈ t, ∑ i ∈ s r, (star (z r i) ⬝ᵥ (A r i *ᵥ z r i)).re
    ∑ r ∈ t, ∑ ω, ‖w r ω‖ ^ 2 ≤ L * B + Real.sqrt (ε * B) := by
  intro B
  set N : ℝ := ∑ r ∈ t, ∑ ω, ‖w r ω‖ ^ 2
  have hB : 0 ≤ B := Finset.sum_nonneg fun r hr => Finset.sum_nonneg fun i hi =>
    (Complex.nonneg_iff.1 ((posSemidef_of_pm (hJ r hr i hi)).dotProduct_mulVec_nonneg _)).1
  have hsq : N ^ 2 ≤ (L * N + ε) * B :=
    (rowsign_sum t s hJ z hw).trans (mul_le_mul_of_nonneg_right hA hB)
  by_contra hlt
  push Not at hlt
  have hsub : Real.sqrt (ε * B) < N - L * B := by linarith
  have hsub0 : 0 < N - L * B := lt_of_le_of_lt (Real.sqrt_nonneg _) hsub
  have hLB : 0 ≤ L * B := mul_nonneg hL hB
  have hsq_gt : ε * B < (N - L * B) ^ 2 := by
    have := pow_lt_pow_left₀ hsub (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (mul_nonneg hε hB)] at this
  have : (N - L * B) ^ 2 ≤ N * (N - L * B) := by nlinarith
  nlinarith

/-- Linearized form of `coherent_rowsign` when `1 ≤ L`: `∑_r ‖w r‖² ≤ 2 L B + ε`. -/
theorem coherent_rowsign_of_one_le (t : Finset ι) (s : ι → Finset κ) {A J : ι → κ → Matrix Ω Ω ℂ}
    (hJ : ∀ r ∈ t, ∀ i ∈ s r, -A r i ≤ J r i ∧ J r i ≤ A r i)
    (z : ι → κ → Ω → ℂ) {w : ι → Ω → ℂ}
    (hw : ∀ r ∈ t, w r = ∑ i ∈ s r, J r i *ᵥ z r i)
    {L ε : ℝ} (hL : 1 ≤ L) (hε : 0 ≤ ε)
    (hA : ∑ r ∈ t, ∑ i ∈ s r, (star (w r) ⬝ᵥ (A r i *ᵥ w r)).re ≤
      L * (∑ r ∈ t, ∑ ω, ‖w r ω‖ ^ 2) + ε) :
    ∑ r ∈ t, ∑ ω, ‖w r ω‖ ^ 2 ≤
      2 * L * (∑ r ∈ t, ∑ i ∈ s r, (star (z r i) ⬝ᵥ (A r i *ᵥ z r i)).re) + ε := by
  have h := coherent_rowsign t s hJ z hw (by linarith) hε hA
  set B : ℝ := ∑ r ∈ t, ∑ i ∈ s r, (star (z r i) ⬝ᵥ (A r i *ᵥ z r i)).re
  have hB : 0 ≤ B := Finset.sum_nonneg fun r hr => Finset.sum_nonneg fun i hi =>
    (Complex.nonneg_iff.1 ((posSemidef_of_pm (hJ r hr i hi)).dotProduct_mulVec_nonneg _)).1
  have hrt : Real.sqrt (ε * B) ≤ L * B + ε :=
    Real.sqrt_le_iff.2 ⟨by nlinarith, by nlinarith [sq_nonneg (L * B - ε)]⟩
  linarith

end CoherentRowsign

/-! ### Gaussian coherent-sum bounds (`[H15]` (1)) -/

section CoherentGauss

variable {Z ι κ : Type*} [Fintype Z] [DecidableEq Z] [Fintype ι] [DecidableEq ι]

private theorem gaussDensity_sum_le (k : ℕ) (I : Finset κ)
    (ξ : κ → Z × TensorPowerProfile ι k → ℂ) (g : ι → ℂ) :
    ∑ j : Z, ‖(gaussBra k g *ᵥ ∑ a ∈ I, ξ a) j‖ ^ 2 ≤
      (I.card : ℝ) * ∑ a ∈ I, ∑ j : Z, ‖(gaussBra k g *ᵥ ξ a) j‖ ^ 2 := by
  rw [Matrix.mulVec_sum]
  exact LAppCoherentAAux.sum_norm_sq_sum_le I (fun a => gaussBra k g *ᵥ ξ a)

private theorem measurable_gaussDensity (k : ℕ) (ξ : Z × TensorPowerProfile ι k → ℂ) :
    Measurable fun g : ι → ℂ => ENNReal.ofReal (∑ j, ‖(gaussBra k g *ᵥ ξ) j‖ ^ 2) := by
  simp_rw [gaussBra_mulVec_apply]
  exact Measurable.ennreal_ofReal (Finset.measurable_sum _ fun j _ =>
    ((continuous_gaussAmp k (fun p => ξ (j, p))).measurable.norm).pow_const 2)

private theorem continuous_gaussDensity (k : ℕ) (ξ : Z × TensorPowerProfile ι k → ℂ) :
    Continuous fun g : ι → ℂ => ∑ j : Z, ‖(gaussBra k g *ᵥ ξ) j‖ ^ 2 := by
  simp_rw [gaussBra_mulVec_apply]
  exact continuous_finsetSum _ fun j _ => (continuous_gaussAmp k (fun p => ξ (j, p))).norm.pow 2

/-- **Coherent-sum inequality for `gaussNu`** (`[H15]` (1)): on any measurable set `E`, the measure
of `E` under `ν_{∑_{a ∈ I} ξ a}` is at most `|I| ∑_{a ∈ I} ν_{ξ a}(E)`. -/
theorem gaussNu_sum_le (k : ℕ) (I : Finset κ) (ξ : κ → Z × TensorPowerProfile ι k → ℂ)
    {E : Set (ι → ℂ)} (hE : MeasurableSet E) :
    (gaussNu k (∑ a ∈ I, ξ a)).real E ≤
      (I.card : ℝ) * ∑ a ∈ I, (gaussNu k (ξ a)).real E := by
  have hle : (gaussNu k (∑ a ∈ I, ξ a)) E ≤
      ENNReal.ofReal (I.card : ℝ) * ∑ a ∈ I, (gaussNu k (ξ a)) E := by
    simp only [gaussNu, withDensity_apply _ hE]
    calc ∫⁻ g in E, ENNReal.ofReal (∑ j, ‖(gaussBra k g *ᵥ ∑ a ∈ I, ξ a) j‖ ^ 2) ∂cgaussPi ι
        ≤ ∫⁻ g in E, ENNReal.ofReal
            ((I.card : ℝ) * ∑ a ∈ I, ∑ j, ‖(gaussBra k g *ᵥ ξ a) j‖ ^ 2) ∂cgaussPi ι :=
          lintegral_mono fun g => ENNReal.ofReal_le_ofReal (gaussDensity_sum_le k I ξ g)
      _ = ∫⁻ g in E, ENNReal.ofReal (I.card : ℝ) *
            ∑ a ∈ I, ENNReal.ofReal (∑ j, ‖(gaussBra k g *ᵥ ξ a) j‖ ^ 2) ∂cgaussPi ι := by
          refine lintegral_congr fun g => ?_
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
      _ = ENNReal.ofReal (I.card : ℝ) *
            ∑ a ∈ I, ∫⁻ g in E, ENNReal.ofReal (∑ j, ‖(gaussBra k g *ᵥ ξ a) j‖ ^ 2) ∂cgaussPi ι := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun a _ => measurable_gaussDensity k _),
            lintegral_finsetSum _ fun a _ => measurable_gaussDensity k _]
  have hfin : ∑ a ∈ I, (gaussNu k (ξ a)) E ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun a _ => measure_lt_top _ _).ne
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _),
    ENNReal.toReal_sum fun a _ => (measure_lt_top _ _).ne] at htr
  simpa only [measureReal_def] using htr

/-- **Coherent Gaussian expectation bound for bounded observables** (`[H15]` (1)): for
`0 ≤ f ≤ M_all` with `f ≤ M` off `E`, no factor `|I|` is paid on the good part `Eᶜ`. -/
theorem coherent_gauss_bound (k : ℕ) (I : Finset κ) (ξ : κ → Z × TensorPowerProfile ι k → ℂ)
    {E : Set (ι → ℂ)} (hE : MeasurableSet E)
    {f : (ι → ℂ) → ℝ} (hf_nonneg : ∀ g, 0 ≤ f g)
    (hf_int : Integrable f (gaussNu k (∑ a ∈ I, ξ a)))
    {M M_all : ℝ} (hM0 : 0 ≤ M) (hM : ∀ g ∉ E, f g ≤ M)
    (hMall0 : 0 ≤ M_all) (hMall : ∀ g, f g ≤ M_all) :
    ∫ g, f g ∂gaussNu k (∑ a ∈ I, ξ a) ≤
      M * (∑ i, ‖(∑ a ∈ I, ξ a) i‖ ^ 2) +
        M_all * (I.card : ℝ) * ∑ a ∈ I, (gaussNu k (ξ a)).real E := by
  have hsplit := integral_add_compl hE hf_int
  have hgood : ∫ g in Eᶜ, f g ∂gaussNu k (∑ a ∈ I, ξ a) ≤ M * (∑ i, ‖(∑ a ∈ I, ξ a) i‖ ^ 2) := by
    calc ∫ g in Eᶜ, f g ∂gaussNu k (∑ a ∈ I, ξ a)
        ≤ ∫ _g in Eᶜ, M ∂gaussNu k (∑ a ∈ I, ξ a) :=
          setIntegral_mono_on hf_int.integrableOn (integrable_const M) hE.compl fun g hg => hM g hg
      _ = M * (gaussNu k (∑ a ∈ I, ξ a)).real Eᶜ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ M * (gaussNu k (∑ a ∈ I, ξ a)).real Set.univ :=
          mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) hM0
      _ = M * ∑ i, ‖(∑ a ∈ I, ξ a) i‖ ^ 2 := by rw [gaussNu_real_univ]
  have hbad : ∫ g in E, f g ∂gaussNu k (∑ a ∈ I, ξ a) ≤
      M_all * (I.card : ℝ) * ∑ a ∈ I, (gaussNu k (ξ a)).real E := by
    let _ := hf_nonneg
    calc ∫ g in E, f g ∂gaussNu k (∑ a ∈ I, ξ a)
        ≤ ∫ _g in E, M_all ∂gaussNu k (∑ a ∈ I, ξ a) :=
          setIntegral_mono_on hf_int.integrableOn (integrable_const M_all) hE fun g _ => hMall g
      _ = M_all * (gaussNu k (∑ a ∈ I, ξ a)).real E := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ M_all * ((I.card : ℝ) * ∑ a ∈ I, (gaussNu k (ξ a)).real E) :=
          mul_le_mul_of_nonneg_left (gaussNu_sum_le k I ξ hE) hMall0
      _ = M_all * (I.card : ℝ) * ∑ a ∈ I, (gaussNu k (ξ a)).real E := by ring
  linarith

/-- **Coherent Gaussian expectation bound via Cauchy–Schwarz** (`[H15]` (1), for unbounded
observables with finite second moment under each summand `ν_{ξ a}`). -/
theorem coherent_gauss_bound_sq (k : ℕ) (I : Finset κ) (ξ : κ → Z × TensorPowerProfile ι k → ℂ)
    {E : Set (ι → ℂ)} (hE : MeasurableSet E)
    {f : (ι → ℂ) → ℝ} (hf_nonneg : ∀ g, 0 ≤ f g)
    (hf_meas : AEStronglyMeasurable f (cgaussPi ι))
    (hf_int : Integrable f (gaussNu k (∑ a ∈ I, ξ a)))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ g ∉ E, f g ≤ M)
    (hf_sq : ∀ a ∈ I, Integrable (fun g => f g ^ 2) (gaussNu k (ξ a))) :
    ∫ g, f g ∂gaussNu k (∑ a ∈ I, ξ a) ≤
      M * (∑ i, ‖(∑ a ∈ I, ξ a) i‖ ^ 2) +
        (I.card : ℝ) * ∑ a ∈ I,
          Real.sqrt (∫ g, f g ^ 2 ∂gaussNu k (ξ a)) *
            Real.sqrt ((gaussNu k (ξ a)).real E) := by
  have hsplit := integral_add_compl hE hf_int
  have hgood : ∫ g in Eᶜ, f g ∂gaussNu k (∑ a ∈ I, ξ a) ≤ M * (∑ i, ‖(∑ a ∈ I, ξ a) i‖ ^ 2) := by
    calc ∫ g in Eᶜ, f g ∂gaussNu k (∑ a ∈ I, ξ a)
        ≤ ∫ _g in Eᶜ, M ∂gaussNu k (∑ a ∈ I, ξ a) :=
          setIntegral_mono_on hf_int.integrableOn (integrable_const M) hE.compl fun g hg => hM g hg
      _ = M * (gaussNu k (∑ a ∈ I, ξ a)).real Eᶜ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ M * (gaussNu k (∑ a ∈ I, ξ a)).real Set.univ :=
          mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) hM0
      _ = M * ∑ i, ‖(∑ a ∈ I, ξ a) i‖ ^ 2 := by rw [gaussNu_real_univ]
  have hint_a : ∀ a ∈ I, Integrable (E.indicator f) (gaussNu k (ξ a)) := by
    intro a ha
    have hfm : AEStronglyMeasurable f (gaussNu k (ξ a)) :=
      hf_meas.mono_ac (withDensity_absolutelyContinuous _ _)
    have hfa : Integrable f (gaussNu k (ξ a)) := by
      refine Integrable.mono' ((hf_sq a ha).add (integrable_const (1 : ℝ))) hfm ?_
      filter_upwards with g
      rw [Real.norm_of_nonneg (hf_nonneg g)]
      change f g ≤ f g ^ 2 + 1
      nlinarith [sq_nonneg (f g - 1)]
    exact hfa.indicator hE
  have hint_term : ∀ a ∈ I,
      Integrable (fun g => (∑ j, ‖(gaussBra k g *ᵥ ξ a) j‖ ^ 2) * E.indicator f g) (cgaussPi ι) := by
    intro a ha
    have h := (integrable_withDensity_iff_integrable_smul' (measurable_gaussDensity k (ξ a))
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).1 (hint_a a ha)
    exact h.congr (ae_of_all _ fun g => by
      simp only [smul_eq_mul, ENNReal.toReal_ofReal
        (show (0 : ℝ) ≤ ∑ j, ‖(gaussBra k g *ᵥ ξ a) j‖ ^ 2 by positivity)])
  have hcs_a : ∀ a ∈ I, ∫ g in E, f g ∂gaussNu k (ξ a) ≤
      Real.sqrt (∫ g, f g ^ 2 ∂gaussNu k (ξ a)) * Real.sqrt ((gaussNu k (ξ a)).real E) := by
    intro a ha
    let μa := gaussNu k (ξ a)
    set A : ℝ := ∫ g, f g ^ 2 ∂μa
    set B : ℝ := μa.real E
    have hA0 : 0 ≤ A := integral_nonneg fun g => sq_nonneg (f g)
    have hB0 : 0 ≤ B := measureReal_nonneg
    rcases hB0.eq_or_lt with hB | hB
    · have h0 : μa E = 0 := by
        have hB' : μa.real E = 0 := hB.symm
        rw [measureReal_def] at hB'
        exact (ENNReal.toReal_eq_zero_iff _).1 hB' |>.resolve_right (measure_lt_top _ _).ne
      rw [setIntegral_measure_zero f h0, ← hB, Real.sqrt_zero, mul_zero]
    · rcases hA0.eq_or_lt with hA | hA
      · have hfz : (fun g => f g ^ 2) =ᵐ[μa] (fun _ => (0 : ℝ)) :=
          (integral_eq_zero_iff_of_nonneg (fun g => sq_nonneg (f g)) (hf_sq a ha)).1 hA.symm
        have hf0 : E.indicator f =ᵐ[μa] (fun _ => (0 : ℝ)) := by
          filter_upwards [hfz] with g hg
          have : f g = 0 := sq_eq_zero_iff.1 hg
          simp [this]
        rw [← integral_indicator hE, integral_congr_ae hf0, integral_zero, ← hA,
          Real.sqrt_zero, zero_mul]
      · set t : ℝ := Real.sqrt (B / A)
        have ht0 : 0 < t := Real.sqrt_pos.2 (div_pos hB hA)
        have hstep : ∀ g, E.indicator f g ≤
            (t / 2) * f g ^ 2 + (1 / (2 * t)) * E.indicator (fun _ => (1 : ℝ)) g := by
          intro g
          by_cases hg : g ∈ E
          · simp only [Set.indicator_of_mem hg]
            have : 0 ≤ (t * f g - 1) ^ 2 := sq_nonneg _
            have hmul : 2 * t * f g ≤ t ^ 2 * f g ^ 2 + 1 := by linarith
            have := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * t)
            have hlhs : 2 * t * f g / (2 * t) = f g := by field_simp
            have hrhs : (t ^ 2 * f g ^ 2 + 1) / (2 * t) = (t / 2) * f g ^ 2 + 1 / (2 * t) * 1 := by
              field_simp
            linarith
          · simp only [Set.indicator_of_notMem hg, mul_zero, add_zero]
            positivity
        have hIntL : Integrable (E.indicator f) μa := hint_a a ha
        have hInt1 : Integrable (fun g => (t / 2) * f g ^ 2) μa := (hf_sq a ha).const_mul (t / 2)
        have hInt2 : Integrable (fun g => (1 / (2 * t)) * E.indicator (fun _ => (1 : ℝ)) g) μa :=
          ((integrable_const (1 : ℝ)).indicator hE).const_mul (1 / (2 * t))
        have hIntR : Integrable (fun g =>
            (t / 2) * f g ^ 2 + (1 / (2 * t)) * E.indicator (fun _ => (1 : ℝ)) g) μa :=
          hInt1.add hInt2
        have hmono : ∫ g, E.indicator f g ∂μa ≤
            ∫ g, ((t / 2) * f g ^ 2 + (1 / (2 * t)) * E.indicator (fun _ => (1 : ℝ)) g) ∂μa :=
          integral_mono hIntL hIntR hstep
        have heval : ∫ g, ((t / 2) * f g ^ 2 + (1 / (2 * t)) * E.indicator (fun _ => (1 : ℝ)) g) ∂μa =
            (t / 2) * A + (1 / (2 * t)) * B := by
          rw [integral_add hInt1 hInt2, integral_const_mul, integral_const_mul,
            integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
        have hsqrt : (t / 2) * A + (1 / (2 * t)) * B = Real.sqrt A * Real.sqrt B := by
          have htA : t * A = Real.sqrt A * Real.sqrt B := by
            dsimp only [t]
            rw [Real.sqrt_div hB0, div_mul_eq_mul_div,
              show Real.sqrt B * A = Real.sqrt B * (Real.sqrt A * Real.sqrt A) by
                rw [Real.mul_self_sqrt hA0]]
            have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.2 hA).ne'
            field_simp
          have hBt : B / t = Real.sqrt A * Real.sqrt B := by
            dsimp only [t]
            rw [Real.sqrt_div hB0, div_div_eq_mul_div,
              show B * Real.sqrt A = Real.sqrt B * Real.sqrt B * Real.sqrt A by
                rw [Real.mul_self_sqrt hB0]]
            have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.2 hB).ne'
            field_simp
          calc (t / 2) * A + (1 / (2 * t)) * B = (t * A) / 2 + (B / t) / 2 := by ring
            _ = Real.sqrt A * Real.sqrt B := by rw [htA, hBt]; ring
        rw [← integral_indicator hE]
        exact hmono.trans_eq (heval.trans hsqrt)
  have hbad_int_w : Integrable (fun g => (∑ j, ‖(gaussBra k g *ᵥ ∑ a ∈ I, ξ a) j‖ ^ 2) *
      E.indicator f g) (cgaussPi ι) := by
    have h := (integrable_withDensity_iff_integrable_smul'
      (measurable_gaussDensity k (∑ a ∈ I, ξ a))
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).1 (hf_int.indicator hE)
    exact h.congr (ae_of_all _ fun g => by
      simp only [smul_eq_mul, ENNReal.toReal_ofReal
        (show (0 : ℝ) ≤ ∑ j, ‖(gaussBra k g *ᵥ ∑ a ∈ I, ξ a) j‖ ^ 2 by positivity)])
  have hbad : ∫ g in E, f g ∂gaussNu k (∑ a ∈ I, ξ a) ≤
      (I.card : ℝ) * ∑ a ∈ I,
        Real.sqrt (∫ g, f g ^ 2 ∂gaussNu k (ξ a)) * Real.sqrt ((gaussNu k (ξ a)).real E) := by
    calc ∫ g in E, f g ∂gaussNu k (∑ a ∈ I, ξ a)
        = ∫ g, E.indicator f g ∂gaussNu k (∑ a ∈ I, ξ a) := (integral_indicator hE).symm
      _ = ∫ g, (∑ j, ‖(gaussBra k g *ᵥ ∑ a ∈ I, ξ a) j‖ ^ 2) * E.indicator f g ∂cgaussPi ι :=
          integral_gaussNu k _ _
      _ ≤ ∫ g, (I.card : ℝ) * ∑ a ∈ I,
            (∑ j, ‖(gaussBra k g *ᵥ ξ a) j‖ ^ 2) * E.indicator f g ∂cgaussPi ι := by
          refine integral_mono hbad_int_w
            ((integrable_finsetSum I hint_term).const_mul (I.card : ℝ)) fun g => ?_
          have hfi : 0 ≤ E.indicator f g := Set.indicator_nonneg (fun g _ => hf_nonneg g) g
          have := mul_le_mul_of_nonneg_right (gaussDensity_sum_le k I ξ g) hfi
          simpa only [mul_assoc, Finset.sum_mul] using this
      _ = (I.card : ℝ) * ∑ a ∈ I, ∫ g in E, f g ∂gaussNu k (ξ a) := by
          rw [integral_const_mul, integral_finsetSum I hint_term]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← integral_gaussNu k (ξ a) (E.indicator f), integral_indicator hE]
      _ ≤ (I.card : ℝ) * ∑ a ∈ I,
            Real.sqrt (∫ g, f g ^ 2 ∂gaussNu k (ξ a)) * Real.sqrt ((gaussNu k (ξ a)).real E) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcs_a) (Nat.cast_nonneg _)
  linarith

end CoherentGauss

/-! ### Coherent abstract Bell-sum bounds (`[H15]` (1)) -/

section CoherentAbstractBell

variable {Ω ι κ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι] {L k : ℕ}

/-- **Coherent-sum one-sided Bell-sum bound from per-summand count tails** (`[H15]` (1)):
wraps `LAppCounts.bellSum_of_count_tails` so the factor `|I|` enters only through the error terms
`|I| ∑_{a ∈ I} ε_dir a` and `|I| ∑_{a ∈ I} ε_bad a`. -/
theorem coherent_bellSum_of_count_tails
    (ℛ : TC.Regs Ω L k) (Y : TC.Addr L) (S : ι → Finset (TC.Addr L))
    (hY : ∀ ω, Y ∉ S ω) {mMax : ℕ} (hmMax : ∀ ω, (S ω).card ≤ mMax)
    (I : Finset κ) (ξ : κ → ι → Ω → ℂ) (G : Finset ι)
    (hsupp : ∀ a ∈ I, ∀ ω ∈ G, regPresProj ℛ (S ω) *ᵥ ξ a ω = ξ a ω)
    (K₀ : ℕ) {u α : ℝ} (hu : 0 ≤ u) (hα : 0 < α)
    (ε_dir ε_bad : κ → ℝ)
    (hdir : ∀ a ∈ I, ∀ z ∈ sphereNet (TC.Dat k),
      ∑ ω ∈ G,
        ∑ K ∈ (Finset.range ((S ω).card + 1)).filter (fun K => K₀ < K),
          (star (ξ a ω) ⬝ᵥ (regCountProj ℛ (S ω) (WithLp.ofLp z) K *ᵥ ξ a ω)).re ≤ ε_dir a)
    (hbad : ∀ a ∈ I, ∑ ω ∈ Gᶜ, ∑ x, ‖ξ a ω x‖ ^ 2 ≤ ε_bad a) :
    let n : ℝ := (2 : ℝ) ^ k
    let w (ω : ι) := ∑ a ∈ I, ξ a ω
    ∑ ω, ∑ a ∈ S ω, (star (w ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ w ω)).re ≤
      (2 * (n + K₀ + u) / n +
        α / (2 * n) * (n ^ 2 + mMax) * (n ^ 2 + mMax + 1) +
        ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) *
          Real.exp (-(u ^ 2 / (2 * (n + K₀ + u))))) * (∑ ω, ∑ x, ‖w ω x‖ ^ 2) +
      ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) * ((I.card : ℝ) * ∑ a ∈ I, ε_dir a) +
      (mMax : ℝ) * ((I.card : ℝ) * ∑ a ∈ I, ε_bad a) := by
  refine bellSum_of_count_tails ℛ Y S hY hmMax (fun ω => ∑ a ∈ I, ξ a ω) G ?_ K₀ hu hα ?_ ?_
  · intro ω hω
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun a ha => hsupp a ha ω hω
  · intro z hz
    have hz1 : star (WithLp.ofLp z) ⬝ᵥ WithLp.ofLp z = 1 :=
      LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz)
    calc ∑ ω ∈ G, ∑ K ∈ (Finset.range ((S ω).card + 1)).filter (fun K => K₀ < K),
            (star (∑ a ∈ I, ξ a ω) ⬝ᵥ
              (regCountProj ℛ (S ω) (WithLp.ofLp z) K *ᵥ ∑ a ∈ I, ξ a ω)).re
        ≤ ∑ ω ∈ G, ∑ K ∈ (Finset.range ((S ω).card + 1)).filter (fun K => K₀ < K),
            (I.card : ℝ) * ∑ a ∈ I,
              (star (ξ a ω) ⬝ᵥ (regCountProj ℛ (S ω) (WithLp.ofLp z) K *ᵥ ξ a ω)).re :=
          Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun K _ =>
            regCountProj_sum_le ℛ (S ω) hz1 K I (fun a => ξ a ω)
      _ = (I.card : ℝ) * ∑ a ∈ I, ∑ ω ∈ G,
            ∑ K ∈ (Finset.range ((S ω).card + 1)).filter (fun K => K₀ < K),
              (star (ξ a ω) ⬝ᵥ (regCountProj ℛ (S ω) (WithLp.ofLp z) K *ᵥ ξ a ω)).re := by
          simp_rw [← Finset.mul_sum]
          congr 1
          conv_lhs =>
            arg 2; ext ω; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ ≤ (I.card : ℝ) * ∑ a ∈ I, ε_dir a :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => hdir a ha z hz)
            (Nat.cast_nonneg _)
  · calc ∑ ω ∈ Gᶜ, ∑ x, ‖(∑ a ∈ I, ξ a ω) x‖ ^ 2
        ≤ ∑ ω ∈ Gᶜ, (I.card : ℝ) * ∑ a ∈ I, ∑ x, ‖ξ a ω x‖ ^ 2 :=
          Finset.sum_le_sum fun ω _ => LAppCoherentAAux.sum_norm_sq_sum_le I (fun a => ξ a ω)
      _ = (I.card : ℝ) * ∑ a ∈ I, ∑ ω ∈ Gᶜ, ∑ x, ‖ξ a ω x‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (I.card : ℝ) * ∑ a ∈ I, ε_bad a :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => hbad a ha) (Nat.cast_nonneg _)

open Classical in
/-- **Coherent-sum centered Bell-sum bound from per-summand two-sided count tails**
(`[H14]`, `[H15]` (1), for `LAppDerivG`): wraps `LAppCounts.bellSum_sub_of_count_tails` with no
factor `|I|` on the good part. -/
theorem coherent_bellSum_sub_of_count_tails
    (ℛ : TC.Regs Ω L k) (Y : TC.Addr L) (S : ι → Finset (TC.Addr L))
    (hY : ∀ ω, Y ∉ S ω) {mMax : ℕ} (hmMax : ∀ ω, (S ω).card ≤ mMax)
    (M : ι → CMatrix (TC.Dat k)) (hM : ∀ ω, (M ω).IsHermitian)
    {M_norm : ℝ} (hM_norm0 : 0 ≤ M_norm) (hM_norm : ∀ ω, ‖M ω‖ ≤ M_norm)
    (I : Finset κ) (ξ : κ → ι → Ω → ℂ) (G : Finset ι)
    (hsupp : ∀ a ∈ I, ∀ ω ∈ G, regPresProj ℛ (S ω) *ᵥ ξ a ω = ξ a ω)
    {d u α : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) (hα : 0 < α)
    (ε_dir ε_bad : κ → ℝ)
    (hdir : ∀ a ∈ I, ∀ z ∈ sphereNet (TC.Dat k),
      ∑ ω ∈ G,
        ∑ K ∈ (Finset.range ((S ω).card + 1)).filter (fun K : ℕ => d < |(K : ℝ) - reQuad (M ω) z|),
          (star (ξ a ω) ⬝ᵥ
            (regCountProj ℛ (S ω) (star (WithLp.ofLp z)) K *ᵥ ξ a ω)).re ≤ ε_dir a)
    (hbad : ∀ a ∈ I, ∑ ω ∈ Gᶜ, ∑ x, ‖ξ a ω x‖ ^ 2 ≤ ε_bad a) :
    let n : ℝ := (2 : ℝ) ^ k
    let w (ω : ι) := ∑ a ∈ I, ξ a ω
    ∑ ω, (∑ a ∈ S ω, (star (w ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ w ω)).re -
        n⁻¹ * (star (w ω) ⬝ᵥ (ℛ.op1 Y (M ω) *ᵥ w ω)).re) ≤
      (2 * (d + u) / n +
        α / n * ((n ^ 2 + mMax) * (n ^ 2 + mMax + 1) + (n + M_norm) ^ 2) +
        ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
          Real.exp (-(u ^ 2 / (2 * (n + mMax + u))))) * (∑ ω, ∑ x, ‖w ω x‖ ^ 2) +
      ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) * ((I.card : ℝ) * ∑ a ∈ I, ε_dir a) +
      ((mMax : ℝ) + M_norm / n) * ((I.card : ℝ) * ∑ a ∈ I, ε_bad a) := by
  refine bellSum_sub_of_count_tails ℛ Y S hY hmMax M hM hM_norm0 hM_norm
    (fun ω => ∑ a ∈ I, ξ a ω) G ?_ hd hu hα ?_ ?_
  · intro ω hω
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun a ha => hsupp a ha ω hω
  · intro z hz
    have hz1 : star (star (WithLp.ofLp z)) ⬝ᵥ star (WithLp.ofLp z) = 1 :=
      LAppCountsAAux.star_star_dotProduct_star_eq_one
        (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz))
    calc ∑ ω ∈ G, ∑ K ∈ (Finset.range ((S ω).card + 1)).filter
            (fun K : ℕ => d < |(K : ℝ) - reQuad (M ω) z|),
            (star (∑ a ∈ I, ξ a ω) ⬝ᵥ
              (regCountProj ℛ (S ω) (star (WithLp.ofLp z)) K *ᵥ ∑ a ∈ I, ξ a ω)).re
        ≤ ∑ ω ∈ G, ∑ K ∈ (Finset.range ((S ω).card + 1)).filter
            (fun K : ℕ => d < |(K : ℝ) - reQuad (M ω) z|),
            (I.card : ℝ) * ∑ a ∈ I,
              (star (ξ a ω) ⬝ᵥ (regCountProj ℛ (S ω) (star (WithLp.ofLp z)) K *ᵥ ξ a ω)).re :=
          Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun K _ =>
            regCountProj_sum_le ℛ (S ω) hz1 K I (fun a => ξ a ω)
      _ = (I.card : ℝ) * ∑ a ∈ I, ∑ ω ∈ G,
            ∑ K ∈ (Finset.range ((S ω).card + 1)).filter
              (fun K : ℕ => d < |(K : ℝ) - reQuad (M ω) z|),
              (star (ξ a ω) ⬝ᵥ (regCountProj ℛ (S ω) (star (WithLp.ofLp z)) K *ᵥ ξ a ω)).re := by
          simp_rw [← Finset.mul_sum]
          congr 1
          conv_lhs =>
            arg 2; ext ω; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ ≤ (I.card : ℝ) * ∑ a ∈ I, ε_dir a :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => hdir a ha z hz)
            (Nat.cast_nonneg _)
  · calc ∑ ω ∈ Gᶜ, ∑ x, ‖(∑ a ∈ I, ξ a ω) x‖ ^ 2
        ≤ ∑ ω ∈ Gᶜ, (I.card : ℝ) * ∑ a ∈ I, ∑ x, ‖ξ a ω x‖ ^ 2 :=
          Finset.sum_le_sum fun ω _ => LAppCoherentAAux.sum_norm_sq_sum_le I (fun a => ξ a ω)
      _ = (I.card : ℝ) * ∑ a ∈ I, ∑ ω ∈ Gᶜ, ∑ x, ‖ξ a ω x‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (I.card : ℝ) * ∑ a ∈ I, ε_bad a :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => hbad a ha) (Nat.cast_nonneg _)

end CoherentAbstractBell

/-! ### FL18: `O(1)` count slack on disjoint changed sites -/

section CountSlack

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}

private theorem regDirWord_union (ℛ : TC.Regs Ω L k) {S B : Finset (TC.Addr L)}
    (hdisj : Disjoint S B) {A₁ A₂ : Finset (TC.Addr L)} (hA₁ : A₁ ⊆ S) (hA₂ : A₂ ⊆ B)
    (z : TC.Dat k → ℂ) :
    regDirWord ℛ (S ∪ B) (A₁ ∪ A₂) z = regDirWord ℛ S A₁ z * regDirWord ℛ B A₂ z := by
  unfold regDirWord
  rw [Finset.noncommProd_union_of_disjoint hdisj]
  congr 1
  · refine Finset.noncommProd_congr rfl (fun a ha => ?_) _
    have hnot : a ∉ A₂ := fun h => Finset.disjoint_left.1 hdisj ha (hA₂ h)
    simp [hnot]
  · refine Finset.noncommProd_congr rfl (fun a ha => ?_) _
    have hnot : a ∉ A₁ := fun h => Finset.disjoint_right.1 hdisj ha (hA₁ h)
    simp [hnot]

private theorem regDirWord_isHermitian_and_idem (ℛ : TC.Regs Ω L k) (S A : Finset (TC.Addr L))
    {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1) :
    (regDirWord ℛ S A z).IsHermitian ∧
      regDirWord ℛ S A z * regDirWord ℛ S A z = regDirWord ℛ S A z := by
  have hP_h : (Matrix.vecMulVec z (star z)).IsHermitian :=
    (Matrix.posSemidef_vecMulVec_self_star z).isHermitian
  have hP_sq : Matrix.vecMulVec z (star z) * Matrix.vecMulVec z (star z) =
      Matrix.vecMulVec z (star z) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hz, one_smul]
  have hQ_h : ((1 : CMatrix (TC.Dat k)) - Matrix.vecMulVec z (star z)).IsHermitian :=
    Matrix.isHermitian_one.sub hP_h
  have hQ_sq : ((1 : CMatrix (TC.Dat k)) - Matrix.vecMulVec z (star z)) *
      ((1 : CMatrix (TC.Dat k)) - Matrix.vecMulVec z (star z)) =
      (1 : CMatrix (TC.Dat k)) - Matrix.vecMulVec z (star z) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP_sq]
    abel
  unfold regDirWord
  induction S using Finset.induction_on with
  | empty => exact ⟨Matrix.isHermitian_one, Matrix.one_mul 1⟩
  | @insert a S ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    have hfh : (ℛ.op1 a (if a ∈ A then Matrix.vecMulVec z (star z)
        else 1 - Matrix.vecMulVec z (star z))).IsHermitian := by
      split_ifs
      · exact ℛ.op1_isHermitian a hP_h
      · exact ℛ.op1_isHermitian a hQ_h
    have hfsq : ℛ.op1 a (if a ∈ A then Matrix.vecMulVec z (star z)
          else 1 - Matrix.vecMulVec z (star z)) *
        ℛ.op1 a (if a ∈ A then Matrix.vecMulVec z (star z)
          else 1 - Matrix.vecMulVec z (star z)) =
        ℛ.op1 a (if a ∈ A then Matrix.vecMulVec z (star z)
          else 1 - Matrix.vecMulVec z (star z)) := by
      rw [← ℛ.op1_mul]
      split_ifs
      · rw [hP_sq]
      · rw [hQ_sq]
    have hcomm : Commute (ℛ.op1 a (if a ∈ A then Matrix.vecMulVec z (star z)
          else 1 - Matrix.vecMulVec z (star z)))
        (S.noncommProd (fun b => ℛ.op1 b (if b ∈ A then Matrix.vecMulVec z (star z)
          else 1 - Matrix.vecMulVec z (star z))) (fun _ _ _ _ h => ℛ.op1_commute h _ _)) :=
      Finset.noncommProd_commute _ _ _ _ fun b hb =>
        ℛ.op1_commute (fun h => ha (by subst h; exact hb)) _ _
    refine ⟨?_, ?_⟩
    · show (_ * _)ᴴ = _ * _
      rw [Matrix.conjTranspose_mul, ih.1.eq, hfh.eq, hcomm.symm.eq]
    · calc (ℛ.op1 a _ * S.noncommProd _ _) * (ℛ.op1 a _ * S.noncommProd _ _)
          = (ℛ.op1 a _ * ℛ.op1 a _) * (S.noncommProd _ _ * S.noncommProd _ _) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc (S.noncommProd _ _), hcomm.symm.eq,
              Matrix.mul_assoc, Matrix.mul_assoc]
        _ = ℛ.op1 a _ * S.noncommProd _ _ := by rw [hfsq, ih.2]

private theorem regDirWord_posSemidef (ℛ : TC.Regs Ω L k) (S A : Finset (TC.Addr L))
    {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1) : (regDirWord ℛ S A z).PosSemidef := by
  obtain ⟨hH, hsq⟩ := regDirWord_isHermitian_and_idem ℛ S A hz
  rw [← hsq]
  nth_rw 1 [← hH.eq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem regDirWord_commute_regPresProj (ℛ : TC.Regs Ω L k) {S B : Finset (TC.Addr L)}
    (hdisj : Disjoint S B) (A : Finset (TC.Addr L)) (z : TC.Dat k → ℂ) :
    Commute (regDirWord ℛ S A z) (regPresProj ℛ B) := by
  unfold regDirWord regPresProj
  refine Finset.noncommProd_commute _ _ _ _ fun a ha => ?_
  refine (Finset.noncommProd_commute _ _ _ _ fun b hb => ?_).symm
  exact ℛ.op1_commute (fun h => Finset.disjoint_left.1 hdisj (by subst h; exact hb) ha) _ _

private theorem sum_powerset_regDirWord_eq_regPresProj (ℛ : TC.Regs Ω L k) (B : Finset (TC.Addr L))
    (z : TC.Dat k → ℂ) :
    ∑ A ∈ B.powerset, regDirWord ℛ B A z = regPresProj ℛ B := by
  rw [← sum_regCountProj ℛ B z]
  unfold regCountProj
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := B.powerset) (t := Finset.range (B.card + 1)) (g := Finset.card)
    (fun A hA => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.1 hA))))]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  ext A
  simp [Finset.mem_powersetCard, Finset.mem_powerset]

private theorem sum_regCountProj_filter_union_le (ℛ : TC.Regs Ω L k) {S B : Finset (TC.Addr L)}
    (hdisj : Disjoint S B) {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1)
    (p₁ p₂ : ℕ → Prop) [DecidablePred p₁] [DecidablePred p₂]
    (himp : ∀ a₁ a₂ : ℕ, a₂ ≤ B.card → p₂ (a₁ + a₂) → p₁ a₁) (v : Ω → ℂ) :
    ∑ c ∈ (Finset.range ((S ∪ B).card + 1)).filter p₂,
        (star v ⬝ᵥ (regCountProj ℛ (S ∪ B) z c *ᵥ v)).re ≤
      ∑ c ∈ (Finset.range (S.card + 1)).filter p₁,
        (star v ⬝ᵥ (regCountProj ℛ S z c *ᵥ v)).re := by
  have hLHS : ∑ c ∈ (Finset.range ((S ∪ B).card + 1)).filter p₂,
        regCountProj ℛ (S ∪ B) z c =
      ∑ A ∈ (S ∪ B).powerset.filter (fun A => p₂ A.card), regDirWord ℛ (S ∪ B) A z := by
    unfold regCountProj
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
    · rintro ⟨c, A⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
        Finset.mem_powersetCard, Finset.mem_powerset] at hx ⊢
      exact ⟨hx.2.1, hx.2.2 ▸ hx.1.2⟩
    · rintro ⟨c₁, A₁⟩ hx₁ ⟨c₂, A₂⟩ hx₂ h
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hx₁ hx₂
      dsimp only at h
      subst h
      exact Sigma.ext (hx₁.2.2.symm.trans hx₂.2.2) (heq_of_eq rfl)
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powerset] at hA
      exact ⟨⟨A.card, A⟩, by
        simp [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_powersetCard,
          hA.1, hA.2, Nat.lt_succ_of_le (Finset.card_le_card hA.1)], rfl⟩
    · intro _ _; rfl
  have hRHS : ∑ c ∈ (Finset.range (S.card + 1)).filter p₁,
        regCountProj ℛ S z c =
      ∑ A₁ ∈ S.powerset.filter (fun A₁ => p₁ A₁.card), regDirWord ℛ S A₁ z := by
    unfold regCountProj
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
    · rintro ⟨c, A⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
        Finset.mem_powersetCard, Finset.mem_powerset] at hx ⊢
      exact ⟨hx.2.1, hx.2.2 ▸ hx.1.2⟩
    · rintro ⟨c₁, A₁⟩ hx₁ ⟨c₂, A₂⟩ hx₂ h
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hx₁ hx₂
      dsimp only at h
      subst h
      exact Sigma.ext (hx₁.2.2.symm.trans hx₂.2.2) (heq_of_eq rfl)
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powerset] at hA
      exact ⟨⟨A.card, A⟩, by
        simp [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_powersetCard,
          hA.1, hA.2, Nat.lt_succ_of_le (Finset.card_le_card hA.1)], rfl⟩
    · intro _ _; rfl
  have hsplit : ∑ A ∈ (S ∪ B).powerset.filter (fun A => p₂ A.card), regDirWord ℛ (S ∪ B) A z =
      ∑ p ∈ (S.powerset ×ˢ B.powerset).filter (fun p => p₂ (p.1.card + p.2.card)),
        regDirWord ℛ S p.1 z * regDirWord ℛ B p.2 z := by
    refine Finset.sum_bij (fun A _ => (A ∩ S, A ∩ B)) ?_ ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_product] at hA ⊢
      have hun : (A ∩ S) ∪ (A ∩ B) = A := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hA.1]
      have hd : Disjoint (A ∩ S) (A ∩ B) :=
        hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
      exact ⟨⟨Finset.inter_subset_right, Finset.inter_subset_right⟩,
        by rw [← Finset.card_union_of_disjoint hd, hun]; exact hA.2⟩
    · intro A₁ hA₁ A₂ hA₂ h
      simp only [Finset.mem_filter, Finset.mem_powerset] at hA₁ hA₂
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      calc A₁ = A₁ ∩ (S ∪ B) := (Finset.inter_eq_left.2 hA₁.1).symm
        _ = (A₁ ∩ S) ∪ (A₁ ∩ B) := Finset.inter_union_distrib_left _ _ _
        _ = (A₂ ∩ S) ∪ (A₂ ∩ B) := by rw [h1, h2]
        _ = A₂ ∩ (S ∪ B) := (Finset.inter_union_distrib_left _ _ _).symm
        _ = A₂ := Finset.inter_eq_left.2 hA₂.1
    · rintro ⟨A₁, A₂⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
      have hsub : A₁ ∪ A₂ ⊆ S ∪ B := Finset.union_subset_union hp.1.1 hp.1.2
      have hd : Disjoint A₁ A₂ := hdisj.mono hp.1.1 hp.1.2
      refine ⟨A₁ ∪ A₂, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨hsub, by rw [Finset.card_union_of_disjoint hd]; exact hp.2⟩
      · ext a
        · simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨ha₁ | ha₂, haS⟩
            · exact ha₁
            · exact absurd haS (Finset.disjoint_right.1 hdisj (hp.1.2 ha₂))
          · intro ha₁; exact ⟨Or.inl ha₁, hp.1.1 ha₁⟩
        · simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨ha₁ | ha₂, haB⟩
            · exact absurd haB (Finset.disjoint_left.1 hdisj (hp.1.1 ha₁))
            · exact ha₂
          · intro ha₂; exact ⟨Or.inr ha₂, hp.1.2 ha₂⟩
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powerset] at hA
      have hun : (A ∩ S) ∪ (A ∩ B) = A := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hA.1]
      conv_lhs => rw [← hun]
      exact regDirWord_union ℛ hdisj Finset.inter_subset_right Finset.inter_subset_right z
  have hmat : ∑ c ∈ (Finset.range ((S ∪ B).card + 1)).filter p₂, regCountProj ℛ (S ∪ B) z c ≤
      ∑ c ∈ (Finset.range (S.card + 1)).filter p₁, regCountProj ℛ S z c := by
    rw [hLHS, hRHS, hsplit]
    let P := ∑ A₁ ∈ S.powerset.filter (fun A₁ => p₁ A₁.card), regDirWord ℛ S A₁ z
    have hsub_set : (S.powerset ×ˢ B.powerset).filter (fun p => p₂ (p.1.card + p.2.card)) ⊆
        (S.powerset.filter (fun A₁ => p₁ A₁.card)) ×ˢ B.powerset := by
      rintro ⟨A₁, A₂⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp ⊢
      exact ⟨⟨hp.1.1, himp A₁.card A₂.card (Finset.card_le_card hp.1.2) hp.2⟩, hp.1.2⟩
    have hterm_psd : ∀ p ∈ (S.powerset.filter (fun A₁ => p₁ A₁.card)) ×ˢ B.powerset,
        (regDirWord ℛ S p.1 z * regDirWord ℛ B p.2 z).PosSemidef := by
      rintro ⟨A₁, A₂⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp
      have hcomm : Commute (regDirWord ℛ S A₁ z) (regDirWord ℛ B A₂ z) := by
        unfold regDirWord
        refine Finset.noncommProd_commute _ _ _ _ fun a ha => ?_
        refine (Finset.noncommProd_commute _ _ _ _ fun b hb => ?_).symm
        exact ℛ.op1_commute (fun h => Finset.disjoint_left.1 hdisj (by subst h; exact hb) ha) _ _
      exact (Commute.mul_nonneg (regDirWord_posSemidef ℛ S A₁ hz).nonneg
        (regDirWord_posSemidef ℛ B A₂ hz).nonneg hcomm).posSemidef
    have h1 : ∑ p ∈ (S.powerset ×ˢ B.powerset).filter (fun p => p₂ (p.1.card + p.2.card)),
          regDirWord ℛ S p.1 z * regDirWord ℛ B p.2 z ≤
        ∑ p ∈ (S.powerset.filter (fun A₁ => p₁ A₁.card)) ×ˢ B.powerset,
          regDirWord ℛ S p.1 z * regDirWord ℛ B p.2 z := by
      rw [Matrix.le_iff, ← Finset.sum_sdiff hsub_set, add_sub_cancel_right]
      exact Matrix.posSemidef_sum _ fun p hp => hterm_psd p (Finset.mem_sdiff.1 hp).1
    have h2 : ∑ p ∈ (S.powerset.filter (fun A₁ => p₁ A₁.card)) ×ˢ B.powerset,
          regDirWord ℛ S p.1 z * regDirWord ℛ B p.2 z = P * regPresProj ℛ B := by
      rw [Finset.sum_product, ← sum_powerset_regDirWord_eq_regPresProj ℛ B z, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun A₁ _ => ?_
      rw [Matrix.mul_sum]
    have hP_psd : P.PosSemidef :=
      Matrix.posSemidef_sum _ fun A₁ _ => regDirWord_posSemidef ℛ S A₁ hz
    have hPB_comm : Commute P (regPresProj ℛ B) :=
      Commute.sum_left _ _ _ fun A₁ _ => regDirWord_commute_regPresProj ℛ hdisj A₁ z
    have h3 : P * regPresProj ℛ B ≤ P := by
      rw [Matrix.le_iff, show P - P * regPresProj ℛ B = P * (1 - regPresProj ℛ B) by
        rw [Matrix.mul_sub, Matrix.mul_one]]
      exact (Commute.mul_nonneg hP_psd.nonneg (sub_nonneg.2 (regPresProj_le_one ℛ B))
        ((Commute.one_right P).sub_right hPB_comm)).posSemidef
    exact h1.trans (h2.le.trans h3)
  have hq := (Complex.nonneg_iff.1 ((Matrix.le_iff.1 hmat).dotProduct_mulVec_nonneg v)).1
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.sum_mulVec,
    dotProduct_sum, Complex.re_sum] at hq
  linarith

/-- **One-sided `O(1)` count-slack lemma** (FL18): adding a disjoint register set `B` with
`B.card ≤ q` shifts the upper count tail threshold by at most `q`. -/
theorem sum_regCountProj_gt_union_le (ℛ : TC.Regs Ω L k) {S B : Finset (TC.Addr L)}
    (hdisj : Disjoint S B) {q : ℕ} (hB : B.card ≤ q) {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1)
    (K₁ : ℕ) (v : Ω → ℂ) :
    ∑ c ∈ (Finset.range ((S ∪ B).card + 1)).filter (fun c => K₁ + q < c),
        (star v ⬝ᵥ (regCountProj ℛ (S ∪ B) z c *ᵥ v)).re ≤
      ∑ c ∈ (Finset.range (S.card + 1)).filter (fun c => K₁ < c),
        (star v ⬝ᵥ (regCountProj ℛ S z c *ᵥ v)).re :=
  sum_regCountProj_filter_union_le ℛ hdisj hz (fun c => K₁ < c) (fun c => K₁ + q < c)
    (fun _ _ ha₂ h => by omega) v

open Classical in
/-- **Two-sided `O(1)` count-slack lemma** (FL18, for `LAppDerivG`): adding a disjoint register set
`B` with `B.card ≤ q` shifts the deviation threshold `|c - r| > d` by at most `q`. -/
theorem sum_regCountProj_abs_sub_union_le (ℛ : TC.Regs Ω L k) {S B : Finset (TC.Addr L)}
    (hdisj : Disjoint S B) {q : ℕ} (hB : B.card ≤ q) {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1)
    (r d : ℝ) (v : Ω → ℂ) :
    ∑ c ∈ (Finset.range ((S ∪ B).card + 1)).filter (fun c : ℕ => d + (q : ℝ) < |(c : ℝ) - r|),
        (star v ⬝ᵥ (regCountProj ℛ (S ∪ B) z c *ᵥ v)).re ≤
      ∑ c ∈ (Finset.range (S.card + 1)).filter (fun c : ℕ => d < |(c : ℝ) - r|),
        (star v ⬝ᵥ (regCountProj ℛ S z c *ᵥ v)).re :=
  sum_regCountProj_filter_union_le ℛ hdisj hz
    (fun c : ℕ => d < |(c : ℝ) - r|) (fun c : ℕ => d + (q : ℝ) < |(c : ℝ) - r|)
    (fun a₁ a₂ ha₂ h => by
      have ha₂' : (a₂ : ℝ) ≤ (q : ℝ) := by exact_mod_cast ha₂.trans hB
      have htri : |((a₁ + a₂ : ℕ) : ℝ) - r| ≤ |(a₁ : ℝ) - r| + (a₂ : ℝ) := by
        calc |((a₁ + a₂ : ℕ) : ℝ) - r|
            = |((a₁ : ℝ) - r) + (a₂ : ℝ)| := by push_cast; ring_nf
          _ ≤ |(a₁ : ℝ) - r| + |(a₂ : ℝ)| := abs_add_le _ _
          _ = |(a₁ : ℝ) - r| + (a₂ : ℝ) := by rw [abs_of_nonneg (a := (a₂ : ℝ)) (Nat.cast_nonneg a₂)]
      linarith) v

end CountSlack

/-! ### `junkMap`, `flagProjZero`, Halmos unitary dilation, and `SameSched` (`[H15]` (2)) -/

section JunkAndHalmos

/-- Lift an operator `E : Matrix J₁ J₂ ℂ` on the discarded junk register to
`TC.Cfg (Out × J₂) R L Lab → TC.Cfg (Out × J₁) R L Lab` (identity on `Out`, `R`, and `Env`). -/
def junkMap {Out R Lab J₁ J₂ : Type} [DecidableEq Out] [DecidableEq R] [DecidableEq Lab]
    {L : ℕ} (E : Matrix J₁ J₂ ℂ) :
    Matrix (TC.Cfg (Out × J₁) R L Lab) (TC.Cfg (Out × J₂) R L Lab) ℂ :=
  ((1 : CMatrix Out) ⊗ₖ E) ⊗ₖ (1 : CMatrix (R × TC.Env L Lab))

@[simp] theorem junkMap_one {Out R Lab J : Type} [DecidableEq Out] [DecidableEq R]
    [DecidableEq Lab] [DecidableEq J] {L : ℕ} :
    junkMap (Out := Out) (R := R) (Lab := Lab) (L := L) (1 : Matrix J J ℂ) = 1 := by
  simp [junkMap]

theorem junkMap_mul {Out R Lab J₁ J₂ J₃ : Type}
    [Fintype Out] [DecidableEq Out] [Fintype R] [DecidableEq R]
    [Fintype Lab] [DecidableEq Lab] [Fintype J₂] {L : ℕ}
    (E₁ : Matrix J₁ J₂ ℂ) (E₂ : Matrix J₂ J₃ ℂ) :
    junkMap (Out := Out) (R := R) (Lab := Lab) (L := L) (E₁ * E₂) =
      junkMap (Out := Out) (R := R) (Lab := Lab) (L := L) E₁ *
        junkMap (Out := Out) (R := R) (Lab := Lab) (L := L) E₂ := by
  simp [junkMap, ← Matrix.mul_kronecker_mul]

theorem junkMap_mul_envRegOp {Out R Lab J₁ J₂ : Type}
    [Fintype Out] [DecidableEq Out] [Fintype R] [DecidableEq R]
    [Fintype Lab] [DecidableEq Lab] [Fintype J₁] [DecidableEq J₁]
    [Fintype J₂] [DecidableEq J₂] {L : ℕ}
    (E : Matrix J₁ J₂ ℂ) (j : Fin L) (M : CMatrix (Option Lab)) :
    junkMap (Out := Out) (R := R) (Lab := Lab) (L := L) E *
        envRegOp (X := Out × J₂) (R := R) j M =
      envRegOp (X := Out × J₁) (R := R) j M *
        junkMap (Out := Out) (R := R) (Lab := Lab) (L := L) E := by
  simpa [junkMap] using
    kron_one_mul_envRegOp (X := Out × J₂) (X' := Out × J₁) (R := R) ((1 : CMatrix Out) ⊗ₖ E) j M

/-- A contractive `E` (`‖E‖ ≤ 1`) induces a contractive `junkMap E` on squared Euclidean norms. -/
theorem junkMap_mulVec_normSq_le {Out R Lab J₁ J₂ : Type}
    [Fintype Out] [DecidableEq Out] [Fintype R] [DecidableEq R]
    [Fintype Lab] [DecidableEq Lab] [Fintype J₁] [DecidableEq J₁]
    [Fintype J₂] [DecidableEq J₂] {L : ℕ}
    {E : Matrix J₁ J₂ ℂ} (hE : ‖E‖ ≤ 1)
    (v : TC.Cfg (Out × J₂) R L Lab → ℂ) :
    ∑ ω, ‖(junkMap (Out := Out) (R := R) (Lab := Lab) (L := L) E *ᵥ v) ω‖ ^ 2 ≤
      ∑ ω, ‖v ω‖ ^ 2 := by
  have hnorm : ∀ (o : Out) (j₁ : J₁) (r : R) (e : TC.Env L Lab),
      (junkMap (Out := Out) (R := R) (Lab := Lab) (L := L) E *ᵥ v) ((o, j₁), r, e) =
        (E *ᵥ fun j₂ => v ((o, j₂), r, e)) j₁ := by
    intro o j₁ r e
    simp only [junkMap, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single o]
    · simp only [↓reduceIte, one_mul]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single e]
        · simp
        · intro e' _ he'; simp [Ne.symm he']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r' _ hr'; simp [Ne.symm hr']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro o' _ ho'; simp [Ne.symm ho']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hE2 : ‖E‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg E]
  simp_rw [Fintype.sum_prod_type, hnorm]
  refine Finset.sum_le_sum fun o _ => ?_
  calc ∑ j₁ : J₁, ∑ r : R, ∑ e : TC.Env L Lab, ‖(E *ᵥ fun j₂ => v ((o, j₂), r, e)) j₁‖ ^ 2
      = ∑ r : R, ∑ e : TC.Env L Lab, ∑ j₁ : J₁, ‖(E *ᵥ fun j₂ => v ((o, j₂), r, e)) j₁‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ r : R, ∑ e : TC.Env L Lab, ‖E‖ ^ 2 * ∑ j₂ : J₂, ‖v ((o, j₂), r, e)‖ ^ 2 :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun e _ =>
          TC.sum_norm_sq_mulVec_le E _
    _ ≤ ∑ r : R, ∑ e : TC.Env L Lab, 1 * ∑ j₂ : J₂, ‖v ((o, j₂), r, e)‖ ^ 2 :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_right hE2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = ∑ j₂ : J₂, ∑ r : R, ∑ e : TC.Env L Lab, ‖v ((o, j₂), r, e)‖ ^ 2 := by
        simp_rw [one_mul]
        conv_lhs =>
          arg 2; ext r; rw [Finset.sum_comm]
        rw [Finset.sum_comm]

/-- Project a junk-plus-flag register `J × Bool` onto flag `false` and discard the flag bit. -/
def flagProjZero (J : Type) [DecidableEq J] : Matrix J (J × Bool) ℂ :=
  Matrix.of fun j jb => if jb.1 = j ∧ jb.2 = false then 1 else 0

theorem norm_flagProjZero_le (J : Type) [Fintype J] [DecidableEq J] :
    ‖flagProjZero J‖ ≤ 1 := by
  refine TC.norm_le_of_sum_norm_sq_le zero_le_one fun v => ?_
  have hv : ∀ j : J, (flagProjZero J *ᵥ v) j = v (j, false) := by
    intro j
    simp only [flagProjZero, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hv, one_pow, one_mul, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Fintype.sum_bool]
  linarith [sq_nonneg ‖v (j, true)‖]

/-- **Halmos unitary dilation** of a contraction `C : CMatrix α` on `α × Bool`:
`[[C, √(1 - C Cᴴ)], [√(1 - Cᴴ C), -Cᴴ]]` (`false` = success branch, `true` = failure branch). -/
def halmosUnitary {α : Type*} [Fintype α] [DecidableEq α] (C : CMatrix α) :
    CMatrix (α × Bool) :=
  Matrix.of fun p q =>
    match p.2, q.2 with
    | false, false => C p.1 q.1
    | true,  false => cfc Real.sqrt (1 - Cᴴ * C) p.1 q.1
    | false, true  => cfc Real.sqrt (1 - C * Cᴴ) p.1 q.1
    | true,  true  => -Cᴴ p.1 q.1

private theorem conjTranspose_mul_self_le_one_of_norm_le {α : Type*} [Fintype α] [DecidableEq α]
    {C : CMatrix α} (hC : ‖C‖ ≤ 1) : Cᴴ * C ≤ 1 := by
  rw [Matrix.le_iff]
  have hH : ((1 : CMatrix α) - Cᴴ * C).IsHermitian :=
    Matrix.isHermitian_one.sub (Matrix.isHermitian_conjTranspose_mul_self C)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  refine Complex.nonneg_iff.2 ⟨?_, ?_⟩
  · have hC2 : ‖C‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg C]
    have h1 := TC.sum_norm_sq_mulVec_le C x
    have h2 : ∑ i, ‖(C *ᵥ x) i‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 :=
      h1.trans (by nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖x i‖])
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.one_mulVec,
      ← TC.sum_norm_sq_mulVec_eq,
      show (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 from by
        simpa [Matrix.one_mulVec] using (TC.sum_norm_sq_mulVec_eq (1 : CMatrix α) x).symm]
    linarith
  · have h := hH.im_star_dotProduct_mulVec_self x
    rw [RCLike.im_to_complex] at h
    exact h.symm

private theorem cfc_poly_eval_eq_aeval {α : Type*} [Fintype α] [DecidableEq α]
    {A : CMatrix α} (hA : A.IsHermitian) (p : Polynomial ℝ) :
    cfc (fun x : ℝ => p.eval x) A = Polynomial.aeval A (p.map (algebraMap ℝ ℂ)) := by
  induction p using Polynomial.induction_on with
  | C r =>
    simp only [Polynomial.eval_C, Polynomial.map_C, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one]
    rw [TC.cfc_eq_sum_specProj hA, ← Finset.smul_sum]
    have hsum : ∑ ℓ ∈ TC.specVals A, TC.specProj A ℓ = 1 := by
      have h1 := TC.cfc_eq_sum_specProj hA (fun _ : ℝ => (1 : ℝ))
      simp only [Complex.ofReal_one, one_smul] at h1
      rw [← h1]
      exact cfc_const_one ℝ A
    rw [hsum]
    ext i j
    simp [Matrix.one_apply, Complex.real_smul]
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add, Polynomial.map_add, map_add, ← ihp, ← ihq]
    exact cfc_add (a := A) (fun x : ℝ => p.eval x) (fun x : ℝ => q.eval x)
      p.continuous.continuousOn q.continuous.continuousOn
  | monomial n r ih =>
    have hpow : (fun x : ℝ => (Polynomial.C r * Polynomial.X ^ (n + 1)).eval x) =
        fun x : ℝ => (Polynomial.C r * Polynomial.X ^ n).eval x * x := by
      funext x; simp [pow_succ, mul_assoc]
    rw [hpow, ← TC.cfc_mul_cfc, ih, TC.cfc_id_eq hA]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      map_mul, map_pow, Polynomial.aeval_X, pow_succ, mul_assoc]

private theorem mul_cfc_eq_cfc_mul {α : Type*} [Fintype α] [DecidableEq α]
    {C D₁ D₂ : CMatrix α} (hD₁ : D₁.IsHermitian) (hD₂ : D₂.IsHermitian)
    (hCD : C * D₁ = D₂ * C) (f : ℝ → ℝ) :
    C * cfc f D₁ = cfc f D₂ * C := by
  classical
  let T : Finset ℝ := TC.specVals D₁ ∪ TC.specVals D₂
  let p : Polynomial ℝ := Lagrange.interpolate T id f
  have h1 : cfc f D₁ = cfc (fun x => p.eval x) D₁ :=
    cfc_congr fun x hx =>
      (Lagrange.eval_interpolate_at_node f Function.injective_id.injOn
        (Finset.mem_union_left _ (TC.mem_specVals.2 hx))).symm
  have h2 : cfc f D₂ = cfc (fun x => p.eval x) D₂ :=
    cfc_congr fun x hx =>
      (Lagrange.eval_interpolate_at_node f Function.injective_id.injOn
        (Finset.mem_union_right _ (TC.mem_specVals.2 hx))).symm
  rw [h1, h2, cfc_poly_eval_eq_aeval hD₁ p, cfc_poly_eval_eq_aeval hD₂ p]
  generalize p.map (algebraMap ℝ ℂ) = q
  induction q using Polynomial.induction_on with
  | C c =>
    simp [Algebra.algebraMap_eq_smul_one]
  | add q₁ q₂ ih₁ ih₂ =>
    simp only [map_add, Matrix.mul_add, Matrix.add_mul, ih₁, ih₂]
  | monomial n c ih =>
    calc C * Polynomial.aeval D₁ (Polynomial.C c * Polynomial.X ^ (n + 1))
        = (C * Polynomial.aeval D₁ (Polynomial.C c * Polynomial.X ^ n)) * D₁ := by
          simp only [pow_succ, map_mul, Polynomial.aeval_X, Matrix.mul_assoc]
      _ = (Polynomial.aeval D₂ (Polynomial.C c * Polynomial.X ^ n) * C) * D₁ := by rw [ih]
      _ = Polynomial.aeval D₂ (Polynomial.C c * Polynomial.X ^ n) * (D₂ * C) := by
          rw [Matrix.mul_assoc, hCD]
      _ = Polynomial.aeval D₂ (Polynomial.C c * Polynomial.X ^ (n + 1)) * C := by
          simp only [pow_succ, map_mul, Polynomial.aeval_X, Matrix.mul_assoc]

theorem halmosUnitary_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {C : CMatrix α} (hC : ‖C‖ ≤ 1) :
    halmosUnitary C ∈ Matrix.unitaryGroup (α × Bool) ℂ := by
  have hD₁ : ((1 : CMatrix α) - Cᴴ * C).PosSemidef :=
    Matrix.le_iff.1 (conjTranspose_mul_self_le_one_of_norm_le hC)
  have hC' : ‖Cᴴ‖ ≤ 1 := by simpa [Matrix.l2_opNorm_conjTranspose] using hC
  have hD₂ : ((1 : CMatrix α) - C * Cᴴ).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using
      Matrix.le_iff.1 (conjTranspose_mul_self_le_one_of_norm_le hC')
  set S₁ : CMatrix α := cfc Real.sqrt ((1 : CMatrix α) - Cᴴ * C)
  set S₂ : CMatrix α := cfc Real.sqrt ((1 : CMatrix α) - C * Cᴴ)
  have hS₁h : S₁ᴴ = S₁ := (TC.cfc_sqrt_posSemidef _).isHermitian.eq
  have hS₂h : S₂ᴴ = S₂ := (TC.cfc_sqrt_posSemidef _).isHermitian.eq
  have hS₁sq : S₁ * S₁ = 1 - Cᴴ * C := TC.cfc_sqrt_mul_self hD₁
  have hS₂sq : S₂ * S₂ = 1 - C * Cᴴ := TC.cfc_sqrt_mul_self hD₂
  have hCD : C * (1 - Cᴴ * C) = (1 - C * Cᴴ) * C := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  have hCS : C * S₁ = S₂ * C := mul_cfc_eq_cfc_mul hD₁.isHermitian hD₂.isHermitian hCD Real.sqrt
  have hSC : S₁ * Cᴴ = Cᴴ * S₂ := by
    have := congrArg Matrix.conjTranspose hCS
    simpa only [Matrix.conjTranspose_mul, hS₁h, hS₂h] using this
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨a, b₁⟩ ⟨c, b₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, halmosUnitary, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
  cases b₁ <;> cases b₂
  · simp_rw [Fintype.sum_bool]
    have hsum : (∑ x : α, (star (S₁ x a) * S₁ x c + star (C x a) * C x c)) =
        (S₁ᴴ * S₁ + Cᴴ * C) a c := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Finset.sum_add_distrib]
    have heq : S₁ᴴ * S₁ + Cᴴ * C = 1 := by rw [hS₁h, hS₁sq, sub_add_cancel]
    simpa only [heq, Matrix.one_apply, and_true] using hsum
  · simp_rw [Fintype.sum_bool]
    have hsum : (∑ x : α, (star (S₁ x a) * (-Cᴴ) x c + star (C x a) * S₂ x c)) =
        (S₁ᴴ * (-Cᴴ) + Cᴴ * S₂) a c := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Finset.sum_add_distrib]
    have heq : S₁ᴴ * (-Cᴴ) + Cᴴ * S₂ = 0 := by
      rw [hS₁h, Matrix.mul_neg, hSC, neg_add_cancel]
    have h0 : (S₁ᴴ * (-Cᴴ) + Cᴴ * S₂) a c = 0 := by rw [heq]; rfl
    simp only [Bool.false_eq_true, and_false, ↓reduceIte]
    have hres := hsum.trans h0
    simp only [Matrix.neg_apply, Matrix.conjTranspose_apply] at hres ⊢
    exact hres
  · simp_rw [Fintype.sum_bool]
    have hsum : (∑ x : α, (star ((-Cᴴ) x a) * S₁ x c + star (S₂ x a) * C x c)) =
        ((-Cᴴ)ᴴ * S₁ + S₂ᴴ * C) a c := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Finset.sum_add_distrib]
    have heq : (-Cᴴ)ᴴ * S₁ + S₂ᴴ * C = 0 := by
      rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, Matrix.neg_mul, hS₂h,
        hCS, neg_add_cancel]
    have h0 : ((-Cᴴ)ᴴ * S₁ + S₂ᴴ * C) a c = 0 := by rw [heq]; rfl
    simp only [Bool.true_eq_false, and_false, ↓reduceIte]
    have hres := hsum.trans h0
    simp only [Matrix.neg_apply, Matrix.conjTranspose_apply] at hres ⊢
    exact hres
  · simp_rw [Fintype.sum_bool]
    have hsum : (∑ x : α, (star ((-Cᴴ) x a) * (-Cᴴ) x c + star (S₂ x a) * S₂ x c)) =
        ((-Cᴴ)ᴴ * (-Cᴴ) + S₂ᴴ * S₂) a c := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Finset.sum_add_distrib]
    have heq : (-Cᴴ)ᴴ * (-Cᴴ) + S₂ᴴ * S₂ = 1 := by
      rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, Matrix.neg_mul,
        Matrix.mul_neg, neg_neg, hS₂h, hS₂sq, add_sub_cancel]
    have h1 : ((-Cᴴ)ᴴ * (-Cᴴ) + S₂ᴴ * S₂) a c = (1 : CMatrix α) a c := by rw [heq]
    simp only [and_true]
    have hres := hsum.trans h1
    simp only [Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hres ⊢
    exact hres

namespace LAppCoherentAAux

/-- Reassociate an operator on `(Fin D × M) × Bool` to `Fin D × (M × Bool)`. -/
def reassocFlag {D : ℕ} {M : Type} (U : CMatrix ((Fin D × M) × Bool)) :
    CMatrix (Fin D × (M × Bool)) :=
  U.reindex (Equiv.prodAssoc (Fin D) M Bool) (Equiv.prodAssoc (Fin D) M Bool)

theorem reassocFlag_mem_unitaryGroup {D : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    {U : CMatrix ((Fin D × M) × Bool)} (hU : U ∈ Matrix.unitaryGroup ((Fin D × M) × Bool) ℂ) :
    reassocFlag U ∈ Matrix.unitaryGroup (Fin D × (M × Bool)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hU ⊢
  change (reassocFlag U)ᴴ * reassocFlag U = 1
  change Uᴴ * U = 1 at hU
  rw [reassocFlag, Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, hU, Matrix.submatrix_one_equiv]

/-- Tensor an encoding isometry with the ancilla state `|false⟩`. -/
def embedFlagZero {D : ℕ} {M In : Type} (A : Matrix (Fin D × M) In ℂ) :
    Matrix (Fin D × (M × Bool)) In ℂ :=
  Matrix.of fun p i => if p.2.2 = false then A (p.1, p.2.1) i else 0

theorem embedFlagZero_iso {D : ℕ} {M In : Type} [Fintype M] [DecidableEq M]
    [Fintype In] [DecidableEq In] {A : Matrix (Fin D × M) In ℂ} (hA : Aᴴ * A = 1) :
    (embedFlagZero A)ᴴ * embedFlagZero A = 1 := by
  ext i j
  rw [Matrix.mul_apply, ← congrFun (congrFun hA i) j, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, embedFlagZero, Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => ?_
  simp

/-- Tensor a memory unitary with the identity on the ancilla flag `Bool`. -/
def idFlag {D : ℕ} {M : Type} [DecidableEq M] (A : CMatrix (Fin D × M)) :
    CMatrix (Fin D × (M × Bool)) :=
  reassocFlag (A ⊗ₖ (1 : CMatrix Bool))

theorem idFlag_mem_unitaryGroup {D : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    {A : CMatrix (Fin D × M)} (hA : A ∈ Matrix.unitaryGroup (Fin D × M) ℂ) :
    idFlag A ∈ Matrix.unitaryGroup (Fin D × (M × Bool)) ℂ := by
  refine reassocFlag_mem_unitaryGroup ?_
  rw [Matrix.mem_unitaryGroup_iff'] at hA ⊢
  change (A ⊗ₖ (1 : CMatrix Bool))ᴴ * (A ⊗ₖ (1 : CMatrix Bool)) = 1
  change Aᴴ * A = 1 at hA
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    hA, Matrix.mul_one, Matrix.one_kronecker_one]

/-- Tensor a decoding isometry with the identity on the ancilla flag `Bool`. -/
def postFlag {D : ℕ} {M Out J : Type} (A : Matrix (Out × J) (Fin D × M) ℂ) :
    Matrix (Out × (J × Bool)) (Fin D × (M × Bool)) ℂ :=
  (A ⊗ₖ (1 : CMatrix Bool)).reindex (Equiv.prodAssoc Out J Bool) (Equiv.prodAssoc (Fin D) M Bool)

theorem postFlag_iso {D : ℕ} {M Out J : Type} [Fintype M] [DecidableEq M]
    [Fintype Out] [DecidableEq Out] [Fintype J] [DecidableEq J]
    {A : Matrix (Out × J) (Fin D × M) ℂ} (hA : Aᴴ * A = 1) :
    (postFlag A)ᴴ * postFlag A = 1 := by
  have hk : (A ⊗ₖ (1 : CMatrix Bool))ᴴ * (A ⊗ₖ (1 : CMatrix Bool)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hA, Matrix.mul_one, Matrix.one_kronecker_one]
  rw [postFlag, Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, hk, Matrix.submatrix_one_equiv]

theorem mul_mem_unitaryGroup_of_iso {α : Type*} [Fintype α] [DecidableEq α]
    {U V : CMatrix α} (hU : U ∈ Matrix.unitaryGroup α ℂ) (hV : V ∈ Matrix.unitaryGroup α ℂ) :
    U * V ∈ Matrix.unitaryGroup α ℂ :=
  Submonoid.mul_mem _ hU hV

theorem mul_iso_of_unitary {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {U : CMatrix α} {A : Matrix α β ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) (hA : Aᴴ * A = 1) :
    (U * A)ᴴ * (U * A) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A,
    TC.isometry_of_mem_unitaryGroup hU, Matrix.one_mul, hA]

end LAppCoherentAAux

/-- A protocol sharing `P.L` and `P.pattern` definitionally with `P` (with possibly enlarged
memory and junk registers, e.g., ancilla flags from Halmos dilations). -/
structure SameSched {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) where
  Mem : Type
  Junk : Type
  [fintypeMem : Fintype Mem]
  [decEqMem : DecidableEq Mem]
  [fintypeJunk : Fintype Junk]
  [decEqJunk : DecidableEq Junk]
  pre : Matrix (Fin D × Mem) In ℂ
  pre_iso : preᴴ * pre = 1
  mid : Fin P.L → CMatrix (Fin D × Mem)
  mid_unitary : ∀ j, mid j ∈ Matrix.unitaryGroup (Fin D × Mem) ℂ
  post : Matrix (Out × Junk) (Fin D × Mem) ℂ
  post_iso : postᴴ * post = 1

attribute [instance] SameSched.fintypeMem SameSched.decEqMem SameSched.fintypeJunk
  SameSched.decEqJunk

namespace SameSched

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  {P : TC.Protocol D In Out}

/-- Forget `SameSched P` to `TC.Protocol D In Out` (preserving `L` and `pattern` definitionally). -/
abbrev toProtocol (Q : SameSched P) : TC.Protocol D In Out where
  L := P.L
  pattern := P.pattern
  Mem := Q.Mem
  Junk := Q.Junk
  pre := Q.pre
  pre_iso := Q.pre_iso
  mid := Q.mid
  mid_unitary := Q.mid_unitary
  post := Q.post
  post_iso := Q.post_iso

/-- The trivial `SameSched P` wrapping `P` itself. -/
abbrev refl (P : TC.Protocol D In Out) : SameSched P where
  Mem := P.Mem
  Junk := P.Junk
  pre := P.pre
  pre_iso := P.pre_iso
  mid := P.mid
  mid_unitary := P.mid_unitary
  post := P.post
  post_iso := P.post_iso

/-- Dilate a contraction `C` (`‖C‖ ≤ 1`) immediately **before** slot `s` using `halmosUnitary C`
and a fresh ancilla flag bit `Bool` appended to `Mem` and `Junk`. -/
def dilatePre (Q : SameSched P) (s : Fin P.L) (C : CMatrix (Fin D × Q.Mem)) (hC : ‖C‖ ≤ 1) :
    SameSched P where
  Mem := Q.Mem × Bool
  Junk := Q.Junk × Bool
  pre :=
    if s.val = 0 then
      LAppCoherentAAux.reassocFlag (halmosUnitary C) * LAppCoherentAAux.embedFlagZero Q.pre
    else
      LAppCoherentAAux.embedFlagZero Q.pre
  pre_iso := by
    split_ifs
    · exact LAppCoherentAAux.mul_iso_of_unitary
        (LAppCoherentAAux.reassocFlag_mem_unitaryGroup (halmosUnitary_mem_unitaryGroup hC))
        (LAppCoherentAAux.embedFlagZero_iso Q.pre_iso)
    · exact LAppCoherentAAux.embedFlagZero_iso Q.pre_iso
  mid j :=
    if j.val + 1 = s.val then
      LAppCoherentAAux.reassocFlag (halmosUnitary C) * LAppCoherentAAux.idFlag (Q.mid j)
    else
      LAppCoherentAAux.idFlag (Q.mid j)
  mid_unitary j := by
    split_ifs
    · exact LAppCoherentAAux.mul_mem_unitaryGroup_of_iso
        (LAppCoherentAAux.reassocFlag_mem_unitaryGroup (halmosUnitary_mem_unitaryGroup hC))
        (LAppCoherentAAux.idFlag_mem_unitaryGroup (Q.mid_unitary j))
    · exact LAppCoherentAAux.idFlag_mem_unitaryGroup (Q.mid_unitary j)
  post := LAppCoherentAAux.postFlag Q.post
  post_iso := LAppCoherentAAux.postFlag_iso Q.post_iso

/-- Dilate a contraction `C` (`‖C‖ ≤ 1`) immediately **after** slot `s` using `halmosUnitary C`
and a fresh ancilla flag bit `Bool` appended to `Mem` and `Junk`. -/
def dilatePost (Q : SameSched P) (s : Fin P.L) (C : CMatrix (Fin D × Q.Mem)) (hC : ‖C‖ ≤ 1) :
    SameSched P where
  Mem := Q.Mem × Bool
  Junk := Q.Junk × Bool
  pre := LAppCoherentAAux.embedFlagZero Q.pre
  pre_iso := LAppCoherentAAux.embedFlagZero_iso Q.pre_iso
  mid j :=
    if j = s then
      LAppCoherentAAux.idFlag (Q.mid j) * LAppCoherentAAux.reassocFlag (halmosUnitary C)
    else
      LAppCoherentAAux.idFlag (Q.mid j)
  mid_unitary j := by
    split_ifs
    · exact LAppCoherentAAux.mul_mem_unitaryGroup_of_iso
        (LAppCoherentAAux.idFlag_mem_unitaryGroup (Q.mid_unitary j))
        (LAppCoherentAAux.reassocFlag_mem_unitaryGroup (halmosUnitary_mem_unitaryGroup hC))
    · exact LAppCoherentAAux.idFlag_mem_unitaryGroup (Q.mid_unitary j)
  post := LAppCoherentAAux.postFlag Q.post
  post_iso := LAppCoherentAAux.postFlag_iso Q.post_iso

end SameSched

/-- Slot operators with `C` inserted immediately **before** slot `s`. -/
def preInsSlotOps {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    (s : Fin P.L) (C : CMatrix (Fin D × P.Mem)) (j : Fin P.L) :
    CMatrix (LC.Omega P R LA LB) :=
  if j = s then
    LC.slotOp P R VA VB j * (C ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB))))
  else LC.slotOp P R VA VB j

/-- Slot operators with `C` inserted immediately **after** slot `s`. -/
def postInsSlotOps {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    (s : Fin P.L) (C : CMatrix (Fin D × P.Mem)) (j : Fin P.L) :
    CMatrix (LC.Omega P R LA LB) :=
  if j = s then
    (C ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) * LC.slotOp P R VA VB j
  else LC.slotOp P R VA VB j

namespace LAppCoherentAAux

/-- Extract the `flag = b` slice of a vector on `TC.Cfg (X × (M × Bool)) R L Lab`. -/
private def flagSlice {X M R Lab : Type} {L : ℕ} (b : Bool)
    (v : TC.Cfg (X × (M × Bool)) R L Lab → ℂ) : TC.Cfg (X × M) R L Lab → ℂ :=
  fun ω => v ((ω.1.1, (ω.1.2, b)), ω.2.1, ω.2.2)

private theorem junkMap_flagProjZero_mulVec_apply {Out J R Lab : Type}
    [Fintype Out] [DecidableEq Out] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] [Fintype Lab] [DecidableEq Lab] {L : ℕ}
    (v : TC.Cfg (Out × (J × Bool)) R L Lab → ℂ) (ω : TC.Cfg (Out × J) R L Lab) :
    (junkMap (Out := Out) (R := R) (Lab := Lab) (L := L) (flagProjZero J) *ᵥ v) ω =
      v ((ω.1.1, (ω.1.2, false)), ω.2.1, ω.2.2) := by
  rcases ω with ⟨⟨o, j⟩, r, e⟩
  simp only [junkMap, flagProjZero, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single o]
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, one_mul, true_and, Fintype.sum_bool, Bool.true_eq_false,
        zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single e]
        · simp
        · intro e' _ he'; simp [Ne.symm he']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r' _ hr'
        exact Finset.sum_eq_zero fun e' _ => by simp [Ne.symm hr']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j' _ hj'; simp [hj']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro o' _ ho'; simp [Ne.symm ho']
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem junkMap_mul_devOut {k D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (Q₁ Q₂ : SameSched P) (des : Design (TC.Dat k))
    (E : Matrix Q₁.Junk Q₂.Junk ℂ) (r : SampleSeq P.L des) :
    junkMap (Out := Out) (R := R) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (L := P.L) E *
        devOut Q₂.toProtocol R (sampleDevice P.L des) r =
      devOut Q₁.toProtocol R (sampleDevice P.L des) r *
        junkMap (Out := Out) (R := R) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (L := P.L) E := by
  ext ⟨⟨o', j₁⟩, r', e'⟩ ⟨⟨o, j₂⟩, r₀, e₀⟩
  simp only [Matrix.mul_apply, junkMap, devOut, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, Fintype.sum_prod_type]
  have hL : (∑ x : Out, ∑ x_1 : Q₂.Junk, ∑ x_2 : R, ∑ x_3 : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
      ((if o' = x then (1 : ℂ) else 0) * E j₁ x_1 * if (r', e') = (x_2, x_3) then 1 else 0) *
        if (x, x_1) = (o, j₂) ∧ x_2 = r₀ then
          ∏ j, (sampleDevice P.L des).kraus j r (r j) (x_3 j) (e₀ j) else 0) =
      if o' = o ∧ r' = r₀ then
        E j₁ j₂ * ∏ j, (sampleDevice P.L des).kraus j r (r j) (e' j) (e₀ j) else 0 := by
    rw [Finset.sum_eq_single o']
    · rw [Finset.sum_eq_single j₂]
      · rw [Finset.sum_eq_single r']
        · rw [Finset.sum_eq_single e']
          · simp
          · intro e₁ _ he₁; simp [Ne.symm he₁]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r₁ _ hr₁; simp [Ne.symm hr₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j₁' _ hj₁'
        refine Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun e₁ _ => ?_
        simp [hj₁']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro o₁ _ ho₁; simp [Ne.symm ho₁]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (∑ x : Out, ∑ x_1 : Q₁.Junk, ∑ x_2 : R, ∑ x_3 : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
      (if (o', j₁) = (x, x_1) ∧ r' = x_2 then
        ∏ j, (sampleDevice P.L des).kraus j r (r j) (e' j) (x_3 j) else 0) *
      ((if x = o then (1 : ℂ) else 0) * E x_1 j₂ * if (x_2, x_3) = (r₀, e₀) then 1 else 0)) =
      if o' = o ∧ r' = r₀ then
        E j₁ j₂ * ∏ j, (sampleDevice P.L des).kraus j r (r j) (e' j) (e₀ j) else 0 := by
    rw [Finset.sum_eq_single o']
    · rw [Finset.sum_eq_single j₁]
      · rw [Finset.sum_eq_single r']
        · rw [Finset.sum_eq_single e₀]
          · by_cases h1 : o' = o <;> by_cases h2 : r' = r₀ <;> simp [h1, h2, mul_comm]
          · intro e₁ _ he₁; simp [he₁]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r₁ _ hr₁; simp [Ne.symm hr₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j₁' _ hj₁'; simp [Ne.symm hj₁']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro o₁ _ ho₁; simp [Ne.symm ho₁]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact hL.trans hR.symm

private theorem flagSlice_idFlag_mulVec {D : ℕ} {M R Lab : Type}
    [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]
    [Fintype Lab] [DecidableEq Lab] {L : ℕ}
    (U : CMatrix (Fin D × M)) (b : Bool)
    (v : TC.Cfg (Fin D × (M × Bool)) R L Lab → ℂ)
    (ω : TC.Cfg (Fin D × M) R L Lab) :
    ((idFlag U ⊗ₖ (1 : CMatrix (R × TC.Env L Lab))) *ᵥ v)
        ((ω.1.1, (ω.1.2, b)), ω.2.1, ω.2.2) =
      ((U ⊗ₖ (1 : CMatrix (R × TC.Env L Lab))) *ᵥ flagSlice b v) ω := by
  rcases ω with ⟨⟨x, m⟩, r, e⟩
  simp only [idFlag, reassocFlag, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.one_apply,
    flagSlice, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun m' _ => ?_
  rw [Fintype.sum_bool]
  cases b <;> simp

private theorem flagSlice_reassoc_halmos_false {D : ℕ} {M R Lab : Type}
    [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]
    [Fintype Lab] [DecidableEq Lab] {L : ℕ}
    (C : CMatrix (Fin D × M))
    (v : TC.Cfg (Fin D × (M × Bool)) R L Lab → ℂ)
    (hfalse : ∀ x m r e, v ((x, (m, true)), r, e) = 0)
    (ω : TC.Cfg (Fin D × M) R L Lab) :
    ((reassocFlag (halmosUnitary C) ⊗ₖ (1 : CMatrix (R × TC.Env L Lab))) *ᵥ v)
        ((ω.1.1, (ω.1.2, false)), ω.2.1, ω.2.2) =
      ((C ⊗ₖ (1 : CMatrix (R × TC.Env L Lab))) *ᵥ flagSlice false v) ω := by
  rcases ω with ⟨⟨x, m⟩, r, e⟩
  simp only [reassocFlag, halmosUnitary, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.one_apply,
    Matrix.of_apply, flagSlice, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun m' _ => ?_
  rw [Fintype.sum_bool]
  simp [hfalse]

private theorem flagSlice_postFlag_mulVec {D : ℕ} {M Out J R Lab : Type}
    [Fintype M] [DecidableEq M] [Fintype Out] [DecidableEq Out] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] [Fintype Lab] [DecidableEq Lab] {L : ℕ}
    (A : Matrix (Out × J) (Fin D × M) ℂ) (b : Bool)
    (v : TC.Cfg (Fin D × (M × Bool)) R L Lab → ℂ)
    (ω : TC.Cfg (Out × J) R L Lab) :
    ((postFlag A ⊗ₖ (1 : CMatrix (R × TC.Env L Lab))) *ᵥ v)
        ((ω.1.1, (ω.1.2, b)), ω.2.1, ω.2.2) =
      ((A ⊗ₖ (1 : CMatrix (R × TC.Env L Lab))) *ᵥ flagSlice b v) ω := by
  rcases ω with ⟨⟨o, j⟩, r, e⟩
  simp only [postFlag, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.one_apply,
    flagSlice, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun m' _ => ?_
  rw [Fintype.sum_bool]
  cases b <;> simp

private theorem flagSlice_embedFlagZero_initVec {D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (Q : SameSched P) {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (ψ : In × R → ℂ) (b : Bool) (ω : LC.Omega Q.toProtocol R LA LB) :
    (if ω.2.2 = TC.Env.blank then ∑ i, embedFlagZero Q.pre (ω.1.1, (ω.1.2, b)) i * ψ (i, ω.2.1)
      else 0) =
    if b = false then LC.initVec Q.toProtocol LA LB ψ ω else 0 := by
  cases b <;> simp [embedFlagZero, LC.initVec]

private theorem initVec_kron_mul {D : ℕ} {In M R Lab : Type}
    [Fintype In] [DecidableEq In] [Fintype M] [DecidableEq M]
    [Fintype R] [DecidableEq R] [Fintype Lab] [DecidableEq Lab] {L : ℕ}
    (U : CMatrix (Fin D × M)) (A : Matrix (Fin D × M) In ℂ) (ψ : In × R → ℂ)
    (ω : TC.Cfg (Fin D × M) R L Lab) :
    (if ω.2.2 = TC.Env.blank then ∑ i, (U * A) ω.1 i * ψ (i, ω.2.1) else 0) =
      ((U ⊗ₖ (1 : CMatrix (R × TC.Env L Lab))) *ᵥ
        fun p => if p.2.2 = TC.Env.blank then ∑ i, A p.1 i * ψ (i, p.2.1) else 0) ω := by
  rcases ω with ⟨p, r, e⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  by_cases he : e = TC.Env.blank
  · simp only [he, ↓reduceIte, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single TC.Env.blank]
      · simp only [↓reduceIte]
        rw [← Finset.mul_sum]
        ring
      · intro e' _ he'; simp [Ne.symm he']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r' _ hr'; simp [Ne.symm hr']
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [he, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun p' _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun e' _ => ?_
    by_cases he' : e' = TC.Env.blank
    · subst he'; simp [he]
    · simp [he']

private theorem mul_kron_one_mulVec_apply {D : ℕ} {M R Lab : Type}
    [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]
    [Fintype Lab] [DecidableEq Lab] {L : ℕ}
    (A B : CMatrix (Fin D × M))
    (v : TC.Cfg (Fin D × M) R L Lab → ℂ) (ω : TC.Cfg (Fin D × M) R L Lab) :
    (((A * B) ⊗ₖ (1 : CMatrix (R × TC.Env L Lab))) *ᵥ v) ω =
    ((A ⊗ₖ (1 : CMatrix (R × TC.Env L Lab))) *ᵥ
      ((B ⊗ₖ (1 : CMatrix (R × TC.Env L Lab))) *ᵥ v)) ω := by
  rw [show (A * B) ⊗ₖ (1 : CMatrix (R × TC.Env L Lab)) =
      (A ⊗ₖ 1) * (B ⊗ₖ 1) by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

private theorem junkMap_mul_devOut_mulVec {k D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (Q₁ Q₂ : SameSched P) (des : Design (TC.Dat k))
    (E : Matrix Q₁.Junk Q₂.Junk ℂ) (r : SampleSeq P.L des)
    (v : LC.OmegaOut Q₂.toProtocol R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    junkMap (Out := Out) (R := R) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (L := P.L) E *ᵥ
      (devOut Q₂.toProtocol R (sampleDevice P.L des) r *ᵥ v) =
    devOut Q₁.toProtocol R (sampleDevice P.L des) r *ᵥ
      (junkMap (Out := Out) (R := R) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (L := P.L) E *ᵥ v) := by
  have h := junkMap_mul_devOut P R Q₁ Q₂ des E r
  funext ω
  calc (junkMap (Out := Out) (R := R) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (L := P.L) E *ᵥ
          (devOut Q₂.toProtocol R (sampleDevice P.L des) r *ᵥ v)) ω
      = ((junkMap (Out := Out) (R := R) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (L := P.L) E *
          devOut Q₂.toProtocol R (sampleDevice P.L des) r) *ᵥ v) ω := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
          mul_assoc]
        exact Finset.sum_comm
    _ = ((devOut Q₁.toProtocol R (sampleDevice P.L des) r *
          junkMap (Out := Out) (R := R) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (L := P.L) E) *ᵥ v) ω := by
        rw [h]
    _ = (devOut Q₁.toProtocol R (sampleDevice P.L des) r *ᵥ
          (junkMap (Out := Out) (R := R) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (L := P.L) E *ᵥ v)) ω := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
          mul_assoc]
        exact Finset.sum_comm

private theorem flagSlice_dilatePre_history {D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (Q : SameSched P) (s : Fin P.L) (C : CMatrix (Fin D × Q.Mem)) (hC : ‖C‖ ≤ 1)
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    (ψ : In × R → ℂ) (t : ℕ) :
    (flagSlice false (LC.history (Q.dilatePre s C hC).toProtocol VA VB ψ t) =
      if t = s.val then
        (C ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ LC.history Q.toProtocol VA VB ψ t
      else
        LC.historyWith Q.toProtocol (preInsSlotOps Q.toProtocol R VA VB s C) ψ t) ∧
    (t < s.val → flagSlice true (LC.history (Q.dilatePre s C hC).toProtocol VA VB ψ t) = 0) := by
  let Q' := Q.dilatePre s C hC
  let h_orig := LC.history Q.toProtocol VA VB ψ
  let h_pre := LC.historyWith Q.toProtocol (preInsSlotOps Q.toProtocol R VA VB s C) ψ
  have hpre_eq_orig : ∀ {u : ℕ}, u ≤ s.val → h_pre u = h_orig u := fun {u} hu =>
    LC.historyWith_congr Q.toProtocol ψ fun j hj => by
      have hne : j ≠ s := fun h => by subst h; omega
      simp [preInsSlotOps, hne]
  induction t with
  | zero =>
    constructor
    · by_cases hs0 : s.val = 0
      · simp only [hs0, ↓reduceIte]
        funext ω
        have hpre_eq : Q'.pre = reassocFlag (halmosUnitary C) * embedFlagZero Q.pre := by
          simp [Q', SameSched.dilatePre, hs0]
        let v0 : LC.Omega Q'.toProtocol R LA LB → ℂ := fun p =>
          if p.2.2 = TC.Env.blank then ∑ i, embedFlagZero Q.pre p.1 i * ψ (i, p.2.1) else 0
        have hinit : LC.history Q'.toProtocol VA VB ψ 0 =
            (reassocFlag (halmosUnitary C) ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ v0 := by
          funext ω'
          rw [LC.history_zero, LC.initVec]
          convert initVec_kron_mul (reassocFlag (halmosUnitary C)) (embedFlagZero Q.pre) ψ ω'
        change flagSlice false (LC.history Q'.toProtocol VA VB ψ 0) ω = _
        rw [hinit]
        have h1 := flagSlice_reassoc_halmos_false C v0
          (fun x m r e => by
            simpa [v0] using flagSlice_embedFlagZero_initVec P R Q ψ true ((x, m), r, e))
          ω
        have hslice_eq : flagSlice false v0 = h_orig 0 :=
          funext fun ω' => by
            simpa [flagSlice, v0, h_orig] using flagSlice_embedFlagZero_initVec P R Q ψ false ω'
        rw [hslice_eq] at h1
        exact h1
      · simp only [if_neg (Ne.symm hs0), LC.history_zero, LC.historyWith_zero]
        funext ω
        have hpre_eq : Q'.pre = embedFlagZero Q.pre := by simp [Q', SameSched.dilatePre, hs0]
        change (if ω.2.2 = TC.Env.blank then
          ∑ i, Q'.pre (ω.1.1, (ω.1.2, false)) i * ψ (i, ω.2.1) else 0) = _
        rw [hpre_eq]
        simpa [LC.initVec] using flagSlice_embedFlagZero_initVec P R Q ψ false ω
    · intro hlt
      have hs0 : s.val ≠ 0 := by omega
      funext ω
      have hpre_eq : Q'.pre = embedFlagZero Q.pre := by simp [Q', SameSched.dilatePre, hs0]
      change (if ω.2.2 = TC.Env.blank then
        ∑ i, Q'.pre (ω.1.1, (ω.1.2, true)) i * ψ (i, ω.2.1) else 0) = 0
      rw [hpre_eq]
      simpa [LC.initVec] using flagSlice_embedFlagZero_initVec P R Q ψ true ω
  | succ t ih =>
    by_cases ht : t < P.L
    · have hslot_f : flagSlice false
          (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ LC.history Q'.toProtocol VA VB ψ t) =
          LC.slotOp Q.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
            flagSlice false (LC.history Q'.toProtocol VA VB ψ t) := by
        funext ⟨⟨x, m⟩, r, e⟩
        change (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
          LC.history Q'.toProtocol VA VB ψ t) ((x, (m, false)), r, e) = _
        rw [LC.slotOp_mulVec_apply, LC.slotOp_mulVec_apply]
        cases e ⟨t, ht⟩ <;> rfl
      have hslot_t : flagSlice true
          (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ LC.history Q'.toProtocol VA VB ψ t) =
          LC.slotOp Q.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
            flagSlice true (LC.history Q'.toProtocol VA VB ψ t) := by
        funext ⟨⟨x, m⟩, r, e⟩
        change (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
          LC.history Q'.toProtocol VA VB ψ t) ((x, (m, true)), r, e) = _
        rw [LC.slotOp_mulVec_apply, LC.slotOp_mulVec_apply]
        cases e ⟨t, ht⟩ <;> rfl
      constructor
      · funext ω
        rw [LC.history_succ Q'.toProtocol VA VB ψ ht]
        by_cases h1 : t + 1 = s.val
        · rw [if_pos h1]
          have hmid : Q'.mid ⟨t, ht⟩ = reassocFlag (halmosUnitary C) * idFlag (Q.mid ⟨t, ht⟩) := by
            simp [Q', SameSched.dilatePre, h1]
          have hmv : (LC.midOp Q'.toProtocol R LA LB ⟨t, ht⟩ *ᵥ
                  (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                    LC.history Q'.toProtocol VA VB ψ t)) ((ω.1.1, (ω.1.2, false)), ω.2.1, ω.2.2) =
              ((reassocFlag (halmosUnitary C) ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ
                ((idFlag (Q.mid ⟨t, ht⟩) ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ
                  (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                    LC.history Q'.toProtocol VA VB ψ t))) ((ω.1.1, (ω.1.2, false)), ω.2.1, ω.2.2) := by
            rw [LC.midOp, show Q'.toProtocol.mid ⟨t, ht⟩ = Q'.mid ⟨t, ht⟩ from rfl, hmid]
            dsimp only [LC.Omega, TC.Cfg]
            convert mul_kron_one_mulVec_apply (M := Q.Mem × Bool) (R := R) (Lab := LA ⊕ LB) (L := P.L)
              (reassocFlag (halmosUnitary C)) (idFlag (Q.mid ⟨t, ht⟩))
              (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ LC.history Q'.toProtocol VA VB ψ t)
              ((ω.1.1, (ω.1.2, false)), ω.2.1, ω.2.2)
          exact hmv.trans (by
            have htrue0 : ∀ x m r e,
                ((idFlag (Q.mid ⟨t, ht⟩) ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ
                  (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                    LC.history Q'.toProtocol VA VB ψ t)) ((x, (m, true)), r, e) = 0 := by
              intro x m r e
              have h1t : ((idFlag (Q.mid ⟨t, ht⟩) ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ
                    (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                      LC.history Q'.toProtocol VA VB ψ t)) ((x, (m, true)), r, e) =
                  ((Q.mid ⟨t, ht⟩ ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ
                    flagSlice true (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                      LC.history Q'.toProtocol VA VB ψ t)) ((x, m), r, e) := by
                dsimp only [LC.Omega, TC.Cfg]
                convert flagSlice_idFlag_mulVec (Q.mid ⟨t, ht⟩) true
                  (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ LC.history Q'.toProtocol VA VB ψ t)
                  ((x, m), r, e)
              exact h1t.trans (by
                rw [hslot_t, ih.2 (by omega), Matrix.mulVec_zero, Matrix.mulVec_zero]
                rfl)
            rw [flagSlice_reassoc_halmos_false C _ htrue0]
            congr 1
            have hslice : flagSlice false
                ((idFlag (Q.mid ⟨t, ht⟩) ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ
                  (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                    LC.history Q'.toProtocol VA VB ψ t)) =
                h_orig (t + 1) := by
              funext ω'
              have h1' : flagSlice false
                  ((idFlag (Q.mid ⟨t, ht⟩) ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ
                    (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                      LC.history Q'.toProtocol VA VB ψ t)) ω' =
                  ((Q.mid ⟨t, ht⟩ ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ
                    flagSlice false (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                      LC.history Q'.toProtocol VA VB ψ t)) ω' := by
                dsimp only [flagSlice, LC.Omega, TC.Cfg]
                convert flagSlice_idFlag_mulVec (Q.mid ⟨t, ht⟩) false _ ω'
              exact h1'.trans (by
                rw [hslot_f, ih.1, if_neg (by omega),
                  show LC.historyWith Q.toProtocol (preInsSlotOps Q.toProtocol R VA VB s C) ψ t =
                    h_orig t from hpre_eq_orig (u := t) (by omega),
                  show h_orig (t + 1) = LC.midOp Q.toProtocol R LA LB ⟨t, ht⟩ *ᵥ
                    (LC.slotOp Q.toProtocol R VA VB ⟨t, ht⟩ *ᵥ h_orig t) from
                    LC.history_succ Q.toProtocol VA VB ψ ht]
                rfl)
            rw [hslice])
        · rw [if_neg h1]
          have hmid : Q'.mid ⟨t, ht⟩ = idFlag (Q.mid ⟨t, ht⟩) := by
            simp [Q', SameSched.dilatePre, h1]
          rw [flagSlice, LC.midOp, show Q'.toProtocol.mid ⟨t, ht⟩ = Q'.mid ⟨t, ht⟩ from rfl, hmid]
          have hid : ((idFlag (Q.mid ⟨t, ht⟩) ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ
                (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                  LC.history Q'.toProtocol VA VB ψ t)) ((ω.1.1, (ω.1.2, false)), ω.2.1, ω.2.2) =
              ((Q.mid ⟨t, ht⟩ ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ
                flagSlice false (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                  LC.history Q'.toProtocol VA VB ψ t)) ω := by
            convert flagSlice_idFlag_mulVec (Q.mid ⟨t, ht⟩) false _ ω
          exact hid.trans (by
            rw [hslot_f, ih.1, LC.historyWith_succ Q.toProtocol _ ψ ht]
            by_cases h0 : t = s.val
            · rw [if_pos h0]
              have hjs : (⟨t, ht⟩ : Fin P.L) = s := Fin.ext h0
              have hpe : LC.historyWith Q.toProtocol (preInsSlotOps Q.toProtocol R VA VB s C) ψ t =
                  h_orig t := hpre_eq_orig (u := t) h0.le
              rw [hpe]
              simp only [preInsSlotOps, hjs, ↓reduceIte]
              refine congrArg (fun v => (LC.midOp Q.toProtocol R LA LB s *ᵥ v) ω) ?_
              exact Matrix.mulVec_mulVec (h_orig t)
                (LC.slotOp Q.toProtocol R VA VB s)
                (C ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB))))
            · rw [if_neg h0]
              have hjs : (⟨t, ht⟩ : Fin P.L) ≠ s := fun h => h0 (congrArg Fin.val h)
              simp only [preInsSlotOps, hjs, ↓reduceIte]
              rfl)
      · intro hlt
        have h1 : t + 1 ≠ s.val := by omega
        have hmid : Q'.mid ⟨t, ht⟩ = idFlag (Q.mid ⟨t, ht⟩) := by
          simp [Q', SameSched.dilatePre, h1]
        funext ω
        rw [flagSlice, LC.history_succ Q'.toProtocol VA VB ψ ht, LC.midOp,
          show Q'.toProtocol.mid ⟨t, ht⟩ = Q'.mid ⟨t, ht⟩ from rfl, hmid]
        have hid : ((idFlag (Q.mid ⟨t, ht⟩) ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ
              (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                LC.history Q'.toProtocol VA VB ψ t)) ((ω.1.1, (ω.1.2, true)), ω.2.1, ω.2.2) =
            ((Q.mid ⟨t, ht⟩ ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ
              flagSlice true (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                LC.history Q'.toProtocol VA VB ψ t)) ω := by
          convert flagSlice_idFlag_mulVec (Q.mid ⟨t, ht⟩) true _ ω
        exact hid.trans (by
          rw [hslot_t, ih.2 (by omega), Matrix.mulVec_zero,
            Matrix.mulVec_zero, Pi.zero_apply])
    · have ht' : P.L ≤ t := not_lt.mp ht
      have hne1 : t + 1 ≠ s.val := by have := s.isLt; omega
      have hne0 : t ≠ s.val := by have := s.isLt; omega
      constructor
      · rw [LC.history_succ_of_le Q'.toProtocol VA VB ψ ht',
          if_neg hne1, LC.historyWith_succ_of_le Q.toProtocol _ ψ ht', ih.1, if_neg hne0]
      · intro hlt; exact absurd hlt (by have := s.isLt; omega)

private theorem flagSlice_dilatePost_history {D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (Q : SameSched P) (s : Fin P.L) (C : CMatrix (Fin D × Q.Mem)) (hC : ‖C‖ ≤ 1)
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    (ψ : In × R → ℂ) (t : ℕ) :
    flagSlice false (LC.history (Q.dilatePost s C hC).toProtocol VA VB ψ t) =
      LC.historyWith Q.toProtocol (postInsSlotOps Q.toProtocol R VA VB s C) ψ t ∧
    (t ≤ s.val → flagSlice true (LC.history (Q.dilatePost s C hC).toProtocol VA VB ψ t) = 0) := by
  let Q' := Q.dilatePost s C hC
  induction t with
  | zero =>
    constructor
    · funext ω
      simpa [flagSlice, LC.history_zero, LC.historyWith_zero, LC.initVec, Q',
        SameSched.dilatePost] using flagSlice_embedFlagZero_initVec P R Q ψ false ω
    · intro _
      funext ω
      simpa [flagSlice, LC.history_zero, LC.initVec, Q', SameSched.dilatePost] using
        flagSlice_embedFlagZero_initVec P R Q ψ true ω
  | succ t ih =>
    by_cases ht : t < P.L
    · have hslot_f : flagSlice false
          (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ LC.history Q'.toProtocol VA VB ψ t) =
          LC.slotOp Q.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
            flagSlice false (LC.history Q'.toProtocol VA VB ψ t) := by
        funext ⟨⟨x, m⟩, r, e⟩
        change (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
          LC.history Q'.toProtocol VA VB ψ t) ((x, (m, false)), r, e) = _
        rw [LC.slotOp_mulVec_apply, LC.slotOp_mulVec_apply]
        cases e ⟨t, ht⟩ <;> rfl
      have hslot_t : flagSlice true
          (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ LC.history Q'.toProtocol VA VB ψ t) =
          LC.slotOp Q.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
            flagSlice true (LC.history Q'.toProtocol VA VB ψ t) := by
        funext ⟨⟨x, m⟩, r, e⟩
        change (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
          LC.history Q'.toProtocol VA VB ψ t) ((x, (m, true)), r, e) = _
        rw [LC.slotOp_mulVec_apply, LC.slotOp_mulVec_apply]
        cases e ⟨t, ht⟩ <;> rfl
      constructor
      · funext ω
        rw [flagSlice, LC.history_succ Q'.toProtocol VA VB ψ ht,
          LC.historyWith_succ Q.toProtocol _ ψ ht]
        by_cases hjs : (⟨t, ht⟩ : Fin P.L) = s
        · have hmid : Q'.mid ⟨t, ht⟩ = idFlag (Q.mid ⟨t, ht⟩) * reassocFlag (halmosUnitary C) := by
            simp [Q', SameSched.dilatePost, hjs]
          have hmv : (LC.midOp Q'.toProtocol R LA LB ⟨t, ht⟩ *ᵥ
                  (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                    LC.history Q'.toProtocol VA VB ψ t)) ((ω.1.1, (ω.1.2, false)), ω.2.1, ω.2.2) =
              ((idFlag (Q.mid ⟨t, ht⟩) ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ
                ((reassocFlag (halmosUnitary C) ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ
                  (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                    LC.history Q'.toProtocol VA VB ψ t))) ((ω.1.1, (ω.1.2, false)), ω.2.1, ω.2.2) := by
            rw [LC.midOp, show Q'.toProtocol.mid ⟨t, ht⟩ = Q'.mid ⟨t, ht⟩ from rfl, hmid]
            dsimp only [LC.Omega, TC.Cfg]
            convert mul_kron_one_mulVec_apply (M := Q.Mem × Bool) (R := R) (Lab := LA ⊕ LB) (L := P.L)
              (idFlag (Q.mid ⟨t, ht⟩)) (reassocFlag (halmosUnitary C))
              (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ LC.history Q'.toProtocol VA VB ψ t)
              ((ω.1.1, (ω.1.2, false)), ω.2.1, ω.2.2)
          exact hmv.trans (by
            have hid0 := flagSlice_idFlag_mulVec (Q.mid ⟨t, ht⟩) false
              ((reassocFlag (halmosUnitary C) ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ
                (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                  LC.history Q'.toProtocol VA VB ψ t)) ω
            refine (by convert hid0 : _ = _).trans ?_
            have hslice : flagSlice false
                ((reassocFlag (halmosUnitary C) ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ
                  (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                    LC.history Q'.toProtocol VA VB ψ t)) =
                (C ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ
                  (LC.slotOp Q.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                    LC.historyWith Q.toProtocol (postInsSlotOps Q.toProtocol R VA VB s C) ψ t) := by
              funext ω'
              have htrue0 : ∀ x m r e,
                  (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                    LC.history Q'.toProtocol VA VB ψ t) ((x, (m, true)), r, e) = 0 := by
                intro x m r e
                have hts : t ≤ s.val := by have := congrArg Fin.val hjs; dsimp only at this; omega
                have hs := congrFun hslot_t ((x, m), r, e)
                rw [ih.2 hts, Matrix.mulVec_zero, Pi.zero_apply] at hs
                exact hs
              exact (flagSlice_reassoc_halmos_false C _ htrue0 ω').trans
                (congrArg (fun f =>
                  ((C ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ f) ω')
                  (hslot_f.trans (congrArg (LC.slotOp Q.toProtocol R VA VB ⟨t, ht⟩ *ᵥ ·) ih.1)))
            rw [hslice]
            simp only [postInsSlotOps, hjs, ↓reduceIte, ← Matrix.mulVec_mulVec]
            rfl)
        · have hmid : Q'.mid ⟨t, ht⟩ = idFlag (Q.mid ⟨t, ht⟩) := by
            simp [Q', SameSched.dilatePost, hjs]
          rw [LC.midOp, show Q'.toProtocol.mid ⟨t, ht⟩ = Q'.mid ⟨t, ht⟩ from rfl, hmid]
          have hid : ((idFlag (Q.mid ⟨t, ht⟩) ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ
                (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                  LC.history Q'.toProtocol VA VB ψ t)) ((ω.1.1, (ω.1.2, false)), ω.2.1, ω.2.2) =
              ((Q.mid ⟨t, ht⟩ ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ
                flagSlice false (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                  LC.history Q'.toProtocol VA VB ψ t)) ω := by
            convert flagSlice_idFlag_mulVec (Q.mid ⟨t, ht⟩) false _ ω
          exact hid.trans (by
            rw [hslot_f, ih.1]
            simp only [postInsSlotOps, hjs, ↓reduceIte]
            rfl)
      · intro hle
        have hjs : (⟨t, ht⟩ : Fin P.L) ≠ s := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have hmid : Q'.mid ⟨t, ht⟩ = idFlag (Q.mid ⟨t, ht⟩) := by
          simp [Q', SameSched.dilatePost, hjs]
        funext ω
        rw [flagSlice, LC.history_succ Q'.toProtocol VA VB ψ ht, LC.midOp,
          show Q'.toProtocol.mid ⟨t, ht⟩ = Q'.mid ⟨t, ht⟩ from rfl, hmid]
        have hid : ((idFlag (Q.mid ⟨t, ht⟩) ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ
              (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                LC.history Q'.toProtocol VA VB ψ t)) ((ω.1.1, (ω.1.2, true)), ω.2.1, ω.2.2) =
            ((Q.mid ⟨t, ht⟩ ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))) *ᵥ
              flagSlice true (LC.slotOp Q'.toProtocol R VA VB ⟨t, ht⟩ *ᵥ
                LC.history Q'.toProtocol VA VB ψ t)) ω := by
          convert flagSlice_idFlag_mulVec (Q.mid ⟨t, ht⟩) true _ ω
        exact hid.trans (by
          rw [hslot_t, ih.2 (by omega), Matrix.mulVec_zero,
            Matrix.mulVec_zero, Pi.zero_apply])
    · have ht' : P.L ≤ t := not_lt.mp ht
      constructor
      · rw [LC.history_succ_of_le Q'.toProtocol VA VB ψ ht',
          LC.historyWith_succ_of_le Q.toProtocol _ ψ ht', ih.1]
      · intro hle; exact absurd hle (by have := s.isLt; omega)

end LAppCoherentAAux

/-- Projecting the ancilla flag of `Q.dilatePre s C hC` onto `false` recovers the sample-projected
run with `C` inserted immediately before slot `s`. -/
theorem junkMap_flagProjZero_recFinal_dilatePre {k D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (Q : SameSched P) (des : Design (TC.Dat k)) (s : Fin P.L)
    (C : CMatrix (Fin D × Q.Mem)) (hC : ‖C‖ ≤ 1)
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (ψ : In × R → ℂ)
    (r : SampleSeq P.L des) :
    junkMap (Out := Out) (R := R) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (L := P.L)
        (flagProjZero Q.Junk) *ᵥ
      recFinal (Q.dilatePre s C hC).toProtocol des VA VB ψ r =
      devOut Q.toProtocol R (sampleDevice P.L des) r *ᵥ
        LC.finalWith Q.toProtocol (preInsSlotOps Q.toProtocol R VA VB s C) ψ := by
  rw [recFinal, devFinal_eq]
  change (junkMap (Out := Out) (R := R) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (L := P.L)
      (flagProjZero Q.Junk : Matrix Q.Junk (Q.dilatePre s C hC).Junk ℂ) *ᵥ
    (devOut (Q.dilatePre s C hC).toProtocol R (sampleDevice P.L des) r *ᵥ
      LC.final (Q.dilatePre s C hC).toProtocol VA VB ψ)) = _
  refine Eq.trans (by
    convert LAppCoherentAAux.junkMap_mul_devOut_mulVec P R Q (Q.dilatePre s C hC) des
      (flagProjZero Q.Junk : Matrix Q.Junk (Q.dilatePre s C hC).Junk ℂ) r
      (LC.final (Q.dilatePre s C hC).toProtocol VA VB ψ)) ?_
  congr 1
  funext ω
  refine Eq.trans (by
    convert LAppCoherentAAux.junkMap_flagProjZero_mulVec_apply
      (LC.final (Q.dilatePre s C hC).toProtocol VA VB ψ) ω) ?_
  rw [LC.final_def, LC.finalWith_def,
    LC.postOp, show (Q.dilatePre s C hC).toProtocol.post =
      LAppCoherentAAux.postFlag Q.post from rfl]
  have hp : ((LAppCoherentAAux.postFlag Q.post ⊗ₖ
        (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *ᵥ
      LC.history (Q.dilatePre s C hC).toProtocol VA VB ψ P.L)
        ((ω.1.1, (ω.1.2, false)), ω.2.1, ω.2.2) =
      ((Q.post ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *ᵥ
        LAppCoherentAAux.flagSlice false
          (LC.history (Q.dilatePre s C hC).toProtocol VA VB ψ P.L)) ω := by
    convert LAppCoherentAAux.flagSlice_postFlag_mulVec Q.post false _ ω
  exact hp.trans (by
    rw [(LAppCoherentAAux.flagSlice_dilatePre_history P R Q s C hC VA VB ψ P.L).1,
      if_neg s.isLt.ne']
    rfl)

/-- Projecting the ancilla flag of `Q.dilatePost s C hC` onto `false` recovers the sample-projected
run with `C` inserted immediately after slot `s`. -/
theorem junkMap_flagProjZero_recFinal_dilatePost {k D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (Q : SameSched P) (des : Design (TC.Dat k)) (s : Fin P.L)
    (C : CMatrix (Fin D × Q.Mem)) (hC : ‖C‖ ≤ 1)
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (ψ : In × R → ℂ)
    (r : SampleSeq P.L des) :
    junkMap (Out := Out) (R := R) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (L := P.L)
        (flagProjZero Q.Junk) *ᵥ
      recFinal (Q.dilatePost s C hC).toProtocol des VA VB ψ r =
      devOut Q.toProtocol R (sampleDevice P.L des) r *ᵥ
        LC.finalWith Q.toProtocol (postInsSlotOps Q.toProtocol R VA VB s C) ψ := by
  rw [recFinal, devFinal_eq]
  change (junkMap (Out := Out) (R := R) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (L := P.L)
      (flagProjZero Q.Junk : Matrix Q.Junk (Q.dilatePost s C hC).Junk ℂ) *ᵥ
    (devOut (Q.dilatePost s C hC).toProtocol R (sampleDevice P.L des) r *ᵥ
      LC.final (Q.dilatePost s C hC).toProtocol VA VB ψ)) = _
  refine Eq.trans (by
    convert LAppCoherentAAux.junkMap_mul_devOut_mulVec P R Q (Q.dilatePost s C hC) des
      (flagProjZero Q.Junk : Matrix Q.Junk (Q.dilatePost s C hC).Junk ℂ) r
      (LC.final (Q.dilatePost s C hC).toProtocol VA VB ψ)) ?_
  congr 1
  funext ω
  refine Eq.trans (by
    convert LAppCoherentAAux.junkMap_flagProjZero_mulVec_apply
      (LC.final (Q.dilatePost s C hC).toProtocol VA VB ψ) ω) ?_
  rw [LC.final_def, LC.finalWith_def,
    LC.postOp, show (Q.dilatePost s C hC).toProtocol.post =
      LAppCoherentAAux.postFlag Q.post from rfl]
  have hp : ((LAppCoherentAAux.postFlag Q.post ⊗ₖ
        (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *ᵥ
      LC.history (Q.dilatePost s C hC).toProtocol VA VB ψ P.L)
        ((ω.1.1, (ω.1.2, false)), ω.2.1, ω.2.2) =
      ((Q.post ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *ᵥ
        LAppCoherentAAux.flagSlice false
          (LC.history (Q.dilatePost s C hC).toProtocol VA VB ψ P.L)) ω := by
    convert LAppCoherentAAux.flagSlice_postFlag_mulVec Q.post false _ ω
  exact hp.trans (by
    rw [(LAppCoherentAAux.flagSlice_dilatePost_history P R Q s C hC VA VB ψ P.L).1]
    rfl)

end JunkAndHalmos

end

end Indefinite.LApp
