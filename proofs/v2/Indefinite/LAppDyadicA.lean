import Indefinite.LAppWeightsDef
import Indefinite.LAppLeg
import Indefinite.LAppInvCompression
import Indefinite.LAppExceptional

/-!
# Dyadic decomposition of `I - K_t`, part A: combinatorics, `Δ_J` and `dyadic_sum` (`LAppDyadicA`)

First, self-contained part of the Tier C module `LAppDyadic` (row `LAppDyadic` of
Tier C outline Part 5.7, Lemma 9 chain), split at a lemma boundary following
Tier C outline 3.2.  Consumers (`LAppRetained`) import `Indefinite.LAppDyadic`, which
imports and re-exports this file.

**Paper.**  Appendix D (`sections/weights.tex`), subsection `app:lost` (lines 160–210, `eq:dyadic`):
* Split the outward list repeatedly in half (padded to a power of two `2^p`, absent padding slots
  contributing zero, FL11).  For a position `t` in the list, its prefix is the disjoint union of the
  left siblings `J` on its path down this binary tree, so `I - K_t = ∑_J Δ_J`, where `Δ_J` is the
  decrease of the inverse through `J`.
* `Δ_J ⪯ θ K_old (∑_{j ∈ J} L_j) K_old`, where `K_old` is the inverse just before `J`, and each
  term between the inverses has weighted normalized center trace at most `(1 + θ)² / N` by
  `eq:transfer`.
* `d_ℓ = λ ℓ / m + min {ℓ / N, θ + (a_ℓ + 1) / N}`, with `m = y N`, `θ = λ / y`, and
  `a_ℓ = jointRow n ℓ`.
* `∑_{ℓ dyadic} √d_ℓ ≤ C_d (√λ + √(λ / y) log (2 y² / λ) + (y / n)^{1/4} + n^{-1/2} log n)`.

**Plan.**  Tier C outline Part 5.7 (row `LAppDyadic`: imports `LAppWeightsDef`,
`LAppLeg`, `LAppInvCompression`, `LAppExceptional`; consumer `LAppRetained`), Part 3.2 (split
rule), P28 (FL11), P29 (FL24); lower-bound appendix outline `[L19]` (Parts 1.B and 2.B) and §5.3 entry
`LAppDyadic` (`dyadicPieces`, `one_sub_Kt_eq`, `Δ_le`, `dyadic_sum`).

## Contents

* **Constants, `d_ℓ` and `dyadic_sum`:** `Cd` (`= 24`), `CdSum` (`= 64`), `dyadicD lam y k ℓ`
  (plan `dℓ`), `dyadicD_nonneg`, `dyadicD_mono_ℓ`, and **`dyadic_sum`** (`[L19]`(6)).
* **Dyadic intervals on a sorted `Finset (Fin L)`:** `dyadicSlotSet`, `dyadicLeft`, `dyadicRight`,
  `dyadicPrefix`, `dyadicLeftIntervals`, **`dyadicPieces`**, with subset, cardinality,
  disjointness, ordering and union lemmas.
* **Subset resolvents and decreases on `MidCfg`:** `KsetMid`, `ΔMid`, **`Δ`**,
  `KsetMid_filter_lt_eq_weightK`, `KsetMid_slotSet_eq_KtMid`, `diag_mul_KtMid_eq_weightK` (for
  activation slices in `LAppRetained`), `KsetMid_posDef`, `KsetMid_le_one`, `ΔMid_nonneg`,
  `ΔMid_le`, **`Δ_le`**, **`one_sub_Kt_eq`**, `one_sub_weightK_eq_sum_dyadic`, `sum_ΔMid_scale_le`,
  commutations, `avAt_ref_ΔMid_le` (`[L19]`(2)), and `norm_ptAt_ref_ΔMid_le` (`[L19]`(3)).
* **Right-sibling insertion and one-hole sector projection:** `braPairVec` (on `RestCfg × R`),
  `restJointHoleProj` (block diagonal `sectorProj false a (R.erase t)`),
  `braPairVec_mul_midJointSectorProj`, and `normSq_braPairVec_mulVec`.

## Conventions

* All statements work for an arbitrary finite set of slots `S : Finset (Fin P.L)` (in
  `LAppRetained`, `S = slotsA P` for `π = false` and `S = act ⊆ slotsB P` for `π = true`), with
  outward normalized length `y ≥ 1` and strength `θ = lam / y` (`0 < lam ≤ 1 / 4`).
* Padding beyond `S.card` up to `2^p` produces smaller or empty `Finset`s (`dyadicSlotSet S a b`),
  requiring no extra dummy slot indices (FL11).
* `restJointHoleProj` places `R` as the second factor (`RestCfg P k κ × R`) so it is directly
  `Matrix.blockDiagonal`.

## Proof routes

* `dyadic_sum`: split `√(u + v) ≤ √u + √v` and `min a (b + c) ≤ min a b + c`.
  1. `∑_{j < p} √(lam · 2^j / (y N)) ≤ (√2 + 1) √(lam · 2^p / (y N)) ≤ 2(√2 + 1) √lam ≤ 5 √lam`
     (geometric series with ratio `√2`, `1 / (√2 - 1) = √2 + 1`).
  2. Split `∑_{j < p} min (√(2^j / N)) (√(lam / y))` at `2^j ≤ (lam / y) N`: the low geometric
     sum is `≤ (√2 + 1) √(lam / y) ≤ 3 √lam`; the high terms satisfy `2^{j_max - j_min} < 2 y² / lam`,
     giving at most `1 + log (2 y² / lam) / log 2 ≤ 3 log (2 y² / lam)` terms (since `2 y² / lam ≥ 2`).
  3. From `jointRow_lt` (`Cj = 32`), `jointRow n ℓ + 1 ≤ 32 √(n ℓ) + 34 n`, so
     `√((a_ℓ + 1) / N) ≤ √32 (ℓ / n³)^{1/4} + √34 n^{-1/2}`.  The first geometric sum has ratio
     `2^{1/4} > 9/8` (`(9/8)^4 < 2`), giving `≤ 8 √32 (2^p / n³)^{1/4} ≤ 8 √32 √2 (y / n)^{1/4}
     = 64 (y / n)^{1/4}`.  The second has `p` terms with `2^p ≤ 2 n³`, so for `k ≥ 1`,
     `p ≤ 1 + 3 log n / log 2 ≤ 6 log n`, giving `√34 · p ≤ 36 log n ≤ 64 log n`.
* Dyadic intervals: `S.sort (· ≤ ·)` is strictly increasing (`Pairwise (· < ·)`) of length `S.card`
  (`Finset.length_sort`).  Use `List.idxOf` injectivity on `S` and `Nat.div_add_mod` for
  `mem_dyadicRight_iff`.
* `one_sub_Kt_eq`, `one_sub_weightK_eq_sum_dyadic`: telescope `ΔMid` along `dyadicLeftIntervals`
  (head starts at `0`, consecutive intervals share endpoint, last ends at `(S.filter (· < t)).card`).
* `sum_ΔMid_scale_le`: `KsetMid (A_{r} ∪ J_{r}) ≥ KsetMid A_{r+1}` (monotonicity via
  `LC.resolvent_step_nonneg`), so `∑_r ΔMid A_r J_r ≤ KsetMid ∅ - KsetMid (dyadicSlotSet S 0 (2^p))
  ≤ 1`.
* `avAt_ref_ΔMid_le`: apply `ΔMid_le`, monotonicity of `avAt .ref`, then for each `j ∈ J` swap
  `tagP`/`tagC` in `midTagProjData` and use `tagBlockProj_mul_bellResolventAt`,
  `bell_weight_transfer` and `avOut_weightEAt_le` (`LAppWeightsDefA`) with `outAddr = .ref`,
  `cAddr = Ireg j`, `pTag = 1`, `E₀ = 1`.
* `norm_ptAt_ref_ΔMid_le`: `ΔMid = K_old - K_new`; apply `weightRAt_bounds` (with swapped
  `midTagProjData`) to both `ptAt .ref K_old` and `ptAt .ref K_new`, obtaining
  `-(1 + θ) • 1 ≤ ptAt .ref ΔMid ≤ (1 + θ) • 1`, and conclude via `TC.norm_le_of_le_le`.
* `braPairVec_mul_midJointSectorProj`: for each `t ∈ R` and `T ⊆ R.erase t`, `symProjAt T`
  commutes with `braPair t` (since `t ∉ T`), so `braPair t * midJointSectorProj a R` lands in
  `ker (Nsym false (a + 1) (R.erase t))`.

Private helpers go in the namespace `Indefinite.LApp.LAppDyadicAux`.
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Constants, `d_ℓ` and `dyadic_sum` (`[L19]`(6)) -/

section DyadicSum

/-- Absolute constant `C_d` of `eq:dyadic` (`[L19]`). -/
def Cd : ℝ := 24

theorem Cd_eq : Cd = 24 := rfl

theorem Cd_pos : (0 : ℝ) < Cd := by rw [Cd_eq]; norm_num

/-- Absolute constant for `dyadic_sum` (`[L19]`(6)). -/
def CdSum : ℝ := 64

theorem CdSum_eq : CdSum = 64 := rfl

theorem CdSum_pos : (0 : ℝ) < CdSum := by rw [CdSum_eq]; norm_num

/-- **Plan `dℓ`** (`eq:dyadic`):
`d_ℓ = λ ℓ / (y N) + min {ℓ / N, λ / y + (a_ℓ + 1) / N}`, with `N = 4^k`, `n = 2^k` and
`a_ℓ = jointRow n ℓ`. -/
def dyadicD (lam y : ℝ) (k ℓ : ℕ) : ℝ :=
  lam * (ℓ : ℝ) / (y * (4 : ℝ) ^ k) +
    min ((ℓ : ℝ) / (4 : ℝ) ^ k) (lam / y + ((jointRow (2 ^ k) ℓ : ℝ) + 1) / (4 : ℝ) ^ k)

theorem dyadicD_nonneg {lam y : ℝ} (hlam : 0 ≤ lam) (hy : 0 < y) (k ℓ : ℕ) :
    0 ≤ dyadicD lam y k ℓ := by
  unfold dyadicD
  refine add_nonneg (by positivity) (le_min (by positivity) (by positivity))

theorem dyadicD_mono_ℓ {lam y : ℝ} (hlam : 0 ≤ lam) (hy : 0 < y) (k : ℕ) {ℓ₁ ℓ₂ : ℕ}
    (h : ℓ₁ ≤ ℓ₂) : dyadicD lam y k ℓ₁ ≤ dyadicD lam y k ℓ₂ := by
  have hcast : (ℓ₁ : ℝ) ≤ (ℓ₂ : ℝ) := by exact_mod_cast h
  have hjr : (jointRow (2 ^ k) ℓ₁ : ℝ) ≤ (jointRow (2 ^ k) ℓ₂ : ℝ) := by
    exact_mod_cast Nat.ceil_mono (by
      have hsq : Real.sqrt (((2 ^ k : ℕ) : ℝ) * (ℓ₁ : ℝ)) ≤
          Real.sqrt (((2 ^ k : ℕ) : ℝ) * (ℓ₂ : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcast (Nat.cast_nonneg _))
      have hCj : (0 : ℝ) ≤ (Cj : ℝ) := Nat.cast_nonneg _
      nlinarith)
  unfold dyadicD
  refine add_le_add ?_ (min_le_min ?_ ?_)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcast hlam) (by positivity)
  · exact div_le_div_of_nonneg_right hcast (by positivity)
  · exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) (by positivity))

namespace LAppDyadicAux

private theorem sqrt_pow_nat {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih, pow_succ]

private theorem two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  have he1 : Real.exp 1 < 2.75 := by
    have hb := Real.exp_bound (x := (1 : ℝ)) (n := 4) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, div_one, Nat.cast_one, Nat.cast_ofNat,
      one_pow, abs_one, abs_le] at hb
    norm_num at hb
    linarith
  have he2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
    have hmul : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [hmul]
    nlinarith [Real.exp_pos 1]
  have hlog : Real.log (Real.exp 2) < Real.log ((2 : ℝ) ^ 3) :=
    Real.log_lt_log (Real.exp_pos 2) he2
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private theorem geom_sum_le_of_one_lt {r : ℝ} (hr : 1 < r) (p : ℕ) :
    ∑ j ∈ Finset.range p, r ^ j ≤ r ^ p / (r - 1) := by
  rw [geom_sum_eq hr.ne']
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

private theorem sqrt_two_lt_three_halves : Real.sqrt 2 < 3 / 2 := by
  rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private theorem nine_eighths_lt_two_rpow_quarter : (9 / 8 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := by
  have h1 : (9 / 8 : ℝ) ^ (4 : ℝ) < ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact (Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 9 / 8)
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (by norm_num : (0 : ℝ) < 4)).mp h1

private theorem dyadic_sum_term_le {k : ℕ} (hk : 1 ≤ k) {lam y : ℝ} (hlam0 : 0 < lam)
    (hy : 0 < y) (j : ℕ) :
    Real.sqrt (dyadicD lam y k (2 ^ j)) ≤
      Real.sqrt (lam / (y * (4 : ℝ) ^ k)) * Real.sqrt 2 ^ j +
        min (Real.sqrt ((2 : ℝ) ^ j / (4 : ℝ) ^ k)) (Real.sqrt (lam / y)) +
        Real.sqrt 32 * ((2 : ℝ) ^ j / ((2 : ℝ) ^ k) ^ 3) ^ (1 / 4 : ℝ) +
        Real.sqrt 33 * ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) := by
  set n : ℝ := (2 : ℝ) ^ k
  set N : ℝ := (4 : ℝ) ^ k
  have hn_pos : 0 < n := by positivity
  have hN_pos : 0 < N := by positivity
  have hN_eq : N = n ^ 2 := by
    simp only [N, n]
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have hn2 : (2 : ℝ) ≤ n := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hsqrt_add : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    intro a b ha hb
    have hsq : (Real.sqrt (a + b)) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
      rw [Real.sq_sqrt (add_nonneg ha hb), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
      nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
    exact le_of_sq_le_sq hsq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))
  have h2j_cast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl
  have hpiece1 : Real.sqrt (lam * ((2 ^ j : ℕ) : ℝ) / (y * N)) =
      Real.sqrt (lam / (y * N)) * Real.sqrt 2 ^ j := by
    rw [h2j_cast, show lam * (2 : ℝ) ^ j / (y * N) = (lam / (y * N)) * (2 : ℝ) ^ j by ring,
      Real.sqrt_mul (by positivity), sqrt_pow_nat (by norm_num)]
  have hmin_split : min (((2 ^ j : ℕ) : ℝ) / N)
        (lam / y + ((jointRow (2 ^ k) (2 ^ j) : ℝ) + 1) / N) ≤
      min (((2 ^ j : ℕ) : ℝ) / N) (lam / y) +
        ((jointRow (2 ^ k) (2 ^ j) : ℝ) + 1) / N := by
    have hnn : 0 ≤ ((jointRow (2 ^ k) (2 ^ j) : ℝ) + 1) / N := by positivity
    rcases le_total (((2 ^ j : ℕ) : ℝ) / N) (lam / y) with h | h
    · rw [min_eq_left h, min_eq_left (h.trans (le_add_of_nonneg_right hnn))]
      linarith
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans le_rfl
  have hpiece2 : Real.sqrt (min (((2 ^ j : ℕ) : ℝ) / N) (lam / y)) =
      min (Real.sqrt ((2 : ℝ) ^ j / N)) (Real.sqrt (lam / y)) := by
    rw [h2j_cast]
    rcases le_total ((2 : ℝ) ^ j / N) (lam / y) with h | h
    · rw [min_eq_left h, min_eq_left (Real.sqrt_le_sqrt h)]
    · rw [min_eq_right h, min_eq_right (Real.sqrt_le_sqrt h)]
  have hpiece3 : Real.sqrt (((jointRow (2 ^ k) (2 ^ j) : ℝ) + 1) / N) ≤
      Real.sqrt 32 * ((2 : ℝ) ^ j / n ^ 3) ^ (1 / 4 : ℝ) +
        Real.sqrt 33 * n ^ (-(1 / 2 : ℝ)) := by
    have hjr := jointRow_lt (2 ^ k) (2 ^ j)
    rw [Cj_eq] at hjr
    have hcast_n : ((2 ^ k : ℕ) : ℝ) = n := by push_cast; rfl
    rw [hcast_n, h2j_cast] at hjr
    have hnum : (jointRow (2 ^ k) (2 ^ j) : ℝ) + 1 ≤
        32 * Real.sqrt (n * (2 : ℝ) ^ j) + 33 * n := by
      have h1 : (jointRow (2 ^ k) (2 ^ j) : ℝ) + 1 < 32 * (Real.sqrt (n * (2 : ℝ) ^ j) + n) + 2 := by
        push_cast at hjr ⊢; linarith
      linarith
    have hdiv : ((jointRow (2 ^ k) (2 ^ j) : ℝ) + 1) / N ≤
        32 * Real.sqrt ((2 : ℝ) ^ j / n ^ 3) + 33 * n⁻¹ := by
      have h1 : ((jointRow (2 ^ k) (2 ^ j) : ℝ) + 1) / N ≤
          (32 * Real.sqrt (n * (2 : ℝ) ^ j) + 33 * n) / N :=
        div_le_div_of_nonneg_right hnum hN_pos.le
      refine h1.trans_eq ?_
      have hsq : Real.sqrt (n * (2 : ℝ) ^ j) / N = Real.sqrt ((2 : ℝ) ^ j / n ^ 3) := by
        rw [hN_eq, show n ^ 2 = Real.sqrt (n ^ 4) by
          rw [show n ^ 4 = (n ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)],
          ← Real.sqrt_div (by positivity)]
        congr 1; field_simp [hn_pos.ne']
      calc (32 * Real.sqrt (n * (2 : ℝ) ^ j) + 33 * n) / N
          = 32 * (Real.sqrt (n * (2 : ℝ) ^ j) / N) + 33 * (n / N) := by ring
        _ = 32 * Real.sqrt ((2 : ℝ) ^ j / n ^ 3) + 33 * n⁻¹ := by
            rw [hsq, hN_eq]; field_simp [hn_pos.ne']
    have h32 : Real.sqrt (32 * Real.sqrt ((2 : ℝ) ^ j / n ^ 3)) =
        Real.sqrt 32 * ((2 : ℝ) ^ j / n ^ 3) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
      congr 1
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      norm_num
    have h33 : Real.sqrt (33 * n⁻¹) = Real.sqrt 33 * n ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num)]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one n, ← Real.rpow_mul hn_pos.le]
      norm_num
    exact (Real.sqrt_le_sqrt hdiv).trans
      ((hsqrt_add (by positivity) (by positivity)).trans_eq (by rw [h32, h33]))
  unfold dyadicD
  have h1 := hsqrt_add
    (a := lam * ((2 ^ j : ℕ) : ℝ) / (y * N))
    (b := min (((2 ^ j : ℕ) : ℝ) / N) (lam / y + ((jointRow (2 ^ k) (2 ^ j) : ℝ) + 1) / N))
    (by positivity) (le_min (by positivity) (by positivity))
  have h2 := (Real.sqrt_le_sqrt hmin_split).trans
    (hsqrt_add
      (a := min (((2 ^ j : ℕ) : ℝ) / N) (lam / y))
      (b := ((jointRow (2 ^ k) (2 ^ j) : ℝ) + 1) / N)
      (le_min (by positivity) (by positivity)) (by positivity))
  linarith [h1, h2, hpiece1, hpiece2, hpiece3]

end LAppDyadicAux

/-- **Plan `dyadic_sum`** (`[L19]`(6), `weights.tex` lines 206–209):
summing `√(d_{2^j})` over the dyadic scales `j < p` of a padded list of length `2^p` satisfying
`2^p ≤ 4 y N` and `2^p ≤ 2 n³` (`n = 2^k ≥ 2`, `N = 4^k`, `0 < λ ≤ 1`, `1 ≤ y`). -/
theorem dyadic_sum {k p : ℕ} (hk : 1 ≤ k) {lam y : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hy : 1 ≤ y) (hpy : ((2 ^ p : ℕ) : ℝ) ≤ 4 * y * (4 : ℝ) ^ k) (hpM : 2 ^ p ≤ 2 * (2 ^ k) ^ 3) :
    ∑ j ∈ Finset.range p, Real.sqrt (dyadicD lam y k (2 ^ j)) ≤
      CdSum * (Real.sqrt lam + Real.sqrt (lam / y) * Real.log (2 * y ^ 2 / lam) +
        (y / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ) +
        ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) * Real.log ((2 : ℝ) ^ k)) := by
  set n : ℝ := (2 : ℝ) ^ k
  set N : ℝ := (4 : ℝ) ^ k
  have hn_pos : 0 < n := by positivity
  have hN_pos : 0 < N := by positivity
  have hy_pos : 0 < y := lt_of_lt_of_le one_pos hy
  have hN_eq : N = n ^ 2 := by
    simp only [N, n]
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have hpy' : (2 : ℝ) ^ p ≤ 4 * y * N := by simpa using hpy
  have hsum_split : ∑ j ∈ Finset.range p, Real.sqrt (dyadicD lam y k (2 ^ j)) ≤
      (∑ j ∈ Finset.range p, Real.sqrt (lam / (y * N)) * Real.sqrt 2 ^ j) +
        (∑ j ∈ Finset.range p, min (Real.sqrt ((2 : ℝ) ^ j / N)) (Real.sqrt (lam / y))) +
        (∑ j ∈ Finset.range p, Real.sqrt 32 * ((2 : ℝ) ^ j / n ^ 3) ^ (1 / 4 : ℝ)) +
        (∑ _j ∈ Finset.range p, Real.sqrt 33 * n ^ (-(1 / 2 : ℝ))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => LAppDyadicAux.dyadic_sum_term_le hk hlam0 hy_pos j
  have hsqrt2_inv : (Real.sqrt 2 - 1)⁻¹ = Real.sqrt 2 + 1 := by
    have hpos : 0 < Real.sqrt 2 - 1 := by
      have : (1 : ℝ) < Real.sqrt 2 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    field_simp [hpos.ne']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_lt := LAppDyadicAux.sqrt_two_lt_three_halves
  have hS1 : ∑ j ∈ Finset.range p, Real.sqrt (lam / (y * N)) * Real.sqrt 2 ^ j ≤
      5 * Real.sqrt lam := by
    rw [← Finset.mul_sum]
    have hg := LAppDyadicAux.geom_sum_le_of_one_lt hsqrt2_gt p
    calc Real.sqrt (lam / (y * N)) * ∑ j ∈ Finset.range p, Real.sqrt 2 ^ j
        ≤ Real.sqrt (lam / (y * N)) * (Real.sqrt 2 ^ p / (Real.sqrt 2 - 1)) :=
          mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)
      _ = (Real.sqrt 2 + 1) * Real.sqrt (lam * (2 : ℝ) ^ p / (y * N)) := by
          rw [div_eq_mul_inv (Real.sqrt 2 ^ p), hsqrt2_inv, ← LAppDyadicAux.sqrt_pow_nat (by norm_num)]
          rw [show Real.sqrt (lam / (y * N)) * (Real.sqrt ((2 : ℝ) ^ p) * (Real.sqrt 2 + 1)) =
            (Real.sqrt 2 + 1) * (Real.sqrt (lam / (y * N)) * Real.sqrt ((2 : ℝ) ^ p)) by ring,
            ← Real.sqrt_mul (by positivity)]
          congr 2; ring
      _ ≤ (Real.sqrt 2 + 1) * Real.sqrt (lam * (4 * y * N) / (y * N)) := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpy' hlam0.le) (by positivity)
      _ = 2 * (Real.sqrt 2 + 1) * Real.sqrt lam := by
          have : lam * (4 * y * N) / (y * N) = 4 * lam := by field_simp [hy_pos.ne', hN_pos.ne']
          rw [this, Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 by norm_num]
          ring
      _ ≤ 5 * Real.sqrt lam := by nlinarith [Real.sqrt_nonneg lam]
  have hlog_ge : Real.log 2 ≤ Real.log (2 * y ^ 2 / lam) := by
    refine Real.log_le_log (by norm_num) ?_
    have hy2 : 1 ≤ y ^ 2 := by nlinarith
    rw [le_div_iff₀ hlam0]
    nlinarith
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := LAppDyadicAux.two_thirds_lt_log_two
  have hS2 : ∑ j ∈ Finset.range p, min (Real.sqrt ((2 : ℝ) ^ j / N)) (Real.sqrt (lam / y)) ≤
      4 * Real.sqrt lam + 3 * Real.sqrt (lam / y) * Real.log (2 * y ^ 2 / lam) := by
    let low := (Finset.range p).filter fun j => (2 : ℝ) ^ j ≤ (lam / y) * N
    let high := (Finset.range p).filter fun j => ¬ (2 : ℝ) ^ j ≤ (lam / y) * N
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range p)
      (fun j => (2 : ℝ) ^ j ≤ (lam / y) * N)]
    have hlow : ∑ j ∈ low, min (Real.sqrt ((2 : ℝ) ^ j / N)) (Real.sqrt (lam / y)) ≤
        4 * Real.sqrt lam := by
      by_cases hne : low.Nonempty
      · let j₀ := low.max' hne
        have hj₀_mem : j₀ ∈ low := Finset.max'_mem low hne
        have hj₀_le : (2 : ℝ) ^ j₀ ≤ (lam / y) * N := (Finset.mem_filter.mp hj₀_mem).2
        have hsub : low ⊆ Finset.range (j₀ + 1) := fun j hj =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' low j hj))
        calc ∑ j ∈ low, min (Real.sqrt ((2 : ℝ) ^ j / N)) (Real.sqrt (lam / y))
            ≤ ∑ j ∈ low, Real.sqrt ((2 : ℝ) ^ j / N) :=
              Finset.sum_le_sum fun j _ => min_le_left _ _
          _ ≤ ∑ j ∈ Finset.range (j₀ + 1), Real.sqrt ((2 : ℝ) ^ j / N) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.sqrt_nonneg _
          _ = Real.sqrt N⁻¹ * ∑ j ∈ Finset.range (j₀ + 1), Real.sqrt 2 ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [div_eq_mul_inv, mul_comm, Real.sqrt_mul (by positivity),
                LAppDyadicAux.sqrt_pow_nat (by norm_num)]
          _ ≤ Real.sqrt N⁻¹ * (Real.sqrt 2 ^ (j₀ + 1) / (Real.sqrt 2 - 1)) :=
              mul_le_mul_of_nonneg_left
                (LAppDyadicAux.geom_sum_le_of_one_lt hsqrt2_gt (j₀ + 1)) (Real.sqrt_nonneg _)
          _ = Real.sqrt 2 * (Real.sqrt 2 + 1) * Real.sqrt ((2 : ℝ) ^ j₀ / N) := by
              rw [div_eq_mul_inv (Real.sqrt 2 ^ (j₀ + 1)), hsqrt2_inv, pow_succ,
                ← LAppDyadicAux.sqrt_pow_nat (by norm_num)]
              rw [show Real.sqrt N⁻¹ * (Real.sqrt ((2 : ℝ) ^ j₀) * Real.sqrt 2 *
                    (Real.sqrt 2 + 1)) =
                  Real.sqrt 2 * (Real.sqrt 2 + 1) *
                    (Real.sqrt ((2 : ℝ) ^ j₀) * Real.sqrt N⁻¹) by ring,
                ← Real.sqrt_mul (by positivity), div_eq_mul_inv]
          _ ≤ Real.sqrt 2 * (Real.sqrt 2 + 1) * Real.sqrt (lam / y) := by
              refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
              exact (div_le_iff₀ hN_pos).mpr hj₀_le
          _ ≤ Real.sqrt 2 * (Real.sqrt 2 + 1) * Real.sqrt lam := by
              refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
              exact div_le_self hlam0.le hy
          _ ≤ 4 * Real.sqrt lam := by
              have hfac : Real.sqrt 2 * (Real.sqrt 2 + 1) ≤ 4 := by
                nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
              nlinarith [Real.sqrt_nonneg lam]
      · simp [low, Finset.not_nonempty_iff_eq_empty.mp hne]
    have hhigh : ∑ j ∈ high, min (Real.sqrt ((2 : ℝ) ^ j / N)) (Real.sqrt (lam / y)) ≤
        3 * Real.sqrt (lam / y) * Real.log (2 * y ^ 2 / lam) := by
      by_cases hne : high.Nonempty
      · let j₁ := high.min' hne
        let j₂ := high.max' hne
        have hj₁_mem : j₁ ∈ high := Finset.min'_mem high hne
        have hj₂_mem : j₂ ∈ high := Finset.max'_mem high hne
        have hj₁_le_j₂ : j₁ ≤ j₂ := Finset.min'_le high j₂ hj₂_mem
        have hj₁_gt : (lam / y) * N < (2 : ℝ) ^ j₁ := not_le.mp (Finset.mem_filter.mp hj₁_mem).2
        have hj₂_lt_p : j₂ + 1 ≤ p := Finset.mem_range.mp (Finset.mem_filter.mp hj₂_mem).1
        have hj₂_le : (2 : ℝ) ^ j₂ ≤ 2 * y * N := by
          have h1 : (2 : ℝ) ^ (j₂ + 1) ≤ (2 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) hj₂_lt_p
          rw [pow_succ] at h1
          linarith
        have hratio : (2 : ℝ) ^ (j₂ - j₁) < 2 * y ^ 2 / lam := by
          have hmul : (2 : ℝ) ^ (j₂ - j₁) * (2 : ℝ) ^ j₁ = (2 : ℝ) ^ j₂ := by
            rw [← pow_add, Nat.sub_add_cancel hj₁_le_j₂]
          have h1 : (2 : ℝ) ^ (j₂ - j₁) * ((lam / y) * N) < 2 * y * N := by
            calc (2 : ℝ) ^ (j₂ - j₁) * ((lam / y) * N)
                < (2 : ℝ) ^ (j₂ - j₁) * (2 : ℝ) ^ j₁ :=
                  mul_lt_mul_of_pos_left hj₁_gt (by positivity)
              _ = (2 : ℝ) ^ j₂ := hmul
              _ ≤ 2 * y * N := hj₂_le
          have hpos : 0 < (lam / y) * N := by positivity
          calc (2 : ℝ) ^ (j₂ - j₁)
              < (2 * y * N) / ((lam / y) * N) := (lt_div_iff₀ hpos).mpr h1
            _ = 2 * y ^ 2 / lam := by field_simp [hy_pos.ne', hN_pos.ne', hlam0.ne']
        have hlog_diff : ((j₂ - j₁ : ℕ) : ℝ) * Real.log 2 ≤ Real.log (2 * y ^ 2 / lam) := by
          have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j₂ - j₁)) hratio.le
          rwa [Real.log_pow] at h
        have hcard_le : high.card ≤ j₂ - j₁ + 1 := by
          have hsub : high ⊆ Finset.Icc j₁ j₂ := fun j hj =>
            Finset.mem_Icc.mpr ⟨Finset.min'_le high j hj, Finset.le_max' high j hj⟩
          exact (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
        have hcard_real : (high.card : ℝ) ≤ 3 * Real.log (2 * y ^ 2 / lam) := by
          have h1 : (high.card : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
          nlinarith
        calc ∑ j ∈ high, min (Real.sqrt ((2 : ℝ) ^ j / N)) (Real.sqrt (lam / y))
            ≤ ∑ _j ∈ high, Real.sqrt (lam / y) := Finset.sum_le_sum fun _ _ => min_le_right _ _
          _ = (high.card : ℝ) * Real.sqrt (lam / y) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (3 * Real.log (2 * y ^ 2 / lam)) * Real.sqrt (lam / y) :=
              mul_le_mul_of_nonneg_right hcard_real (Real.sqrt_nonneg _)
          _ = 3 * Real.sqrt (lam / y) * Real.log (2 * y ^ 2 / lam) := by ring
      · simp only [high, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (le_trans (by linarith) hlog_ge)
    exact add_le_add hlow hhigh
  have hS3 : ∑ j ∈ Finset.range p, Real.sqrt 32 * ((2 : ℝ) ^ j / n ^ 3) ^ (1 / 4 : ℝ) ≤
      64 * (y / n) ^ (1 / 4 : ℝ) := by
    rw [show ∑ j ∈ Finset.range p, Real.sqrt 32 * ((2 : ℝ) ^ j / n ^ 3) ^ (1 / 4 : ℝ) =
        Real.sqrt 32 * (n ^ 3) ^ (-(1 / 4 : ℝ)) *
          ∑ j ∈ Finset.range p, ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ j by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) j,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm (1 / 4 : ℝ) (j : ℝ), ← Real.rpow_neg_one (n ^ 3),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n ^ 3)]
      ring_nf]
    have hr := LAppDyadicAux.nine_eighths_lt_two_rpow_quarter
    have hr1 : 1 < (2 : ℝ) ^ (1 / 4 : ℝ) := by linarith
    have hg := LAppDyadicAux.geom_sum_le_of_one_lt hr1 p
    have hinv_le : ((2 : ℝ) ^ (1 / 4 : ℝ) - 1)⁻¹ ≤ 8 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hpow_eq : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ p = ((2 : ℝ) ^ p) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) p,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast (2 : ℝ) p,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    have hprod_le : (n ^ 3) ^ (-(1 / 4 : ℝ)) * ((2 : ℝ) ^ p) ^ (1 / 4 : ℝ) ≤
        Real.sqrt 2 * (y / n) ^ (1 / 4 : ℝ) := by
      have hl : (n ^ 3) ^ (-(1 / 4 : ℝ)) * ((2 : ℝ) ^ p) ^ (1 / 4 : ℝ) =
          ((2 : ℝ) ^ p / n ^ 3) ^ (1 / 4 : ℝ) := by
        conv_rhs => rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), mul_comm]
        congr 1
        rw [← Real.rpow_neg_one (n ^ 3), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n ^ 3)]
        ring_nf
      rw [hl]
      have hratio : (2 : ℝ) ^ p / n ^ 3 ≤ 4 * (y / n) := by
        calc (2 : ℝ) ^ p / n ^ 3 ≤ 4 * y * N / n ^ 3 :=
              div_le_div_of_nonneg_right hpy' (by positivity)
          _ = 4 * (y / n) := by rw [hN_eq]; field_simp [hn_pos.ne']
      refine (Real.rpow_le_rpow (by positivity) hratio (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      congr 1
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow]
      norm_num
    calc Real.sqrt 32 * (n ^ 3) ^ (-(1 / 4 : ℝ)) *
            ∑ j ∈ Finset.range p, ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ j
        ≤ Real.sqrt 32 * (n ^ 3) ^ (-(1 / 4 : ℝ)) *
            (((2 : ℝ) ^ (1 / 4 : ℝ)) ^ p / ((2 : ℝ) ^ (1 / 4 : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = ((2 : ℝ) ^ (1 / 4 : ℝ) - 1)⁻¹ *
            (Real.sqrt 32 * ((n ^ 3) ^ (-(1 / 4 : ℝ)) * ((2 : ℝ) ^ p) ^ (1 / 4 : ℝ))) := by
          rw [hpow_eq]; ring
      _ ≤ 8 * (Real.sqrt 32 * (Real.sqrt 2 * (y / n) ^ (1 / 4 : ℝ))) := by
          refine mul_le_mul hinv_le (mul_le_mul_of_nonneg_left hprod_le (Real.sqrt_nonneg _))
            (by positivity) (by norm_num)
      _ = 64 * (y / n) ^ (1 / 4 : ℝ) := by
          have h322 : Real.sqrt 32 * Real.sqrt 2 = 8 := by
            rw [← Real.sqrt_mul (by norm_num)]; norm_num
          rw [← mul_assoc (Real.sqrt 32), h322]; ring
  have hS4 : ∑ _j ∈ Finset.range p, Real.sqrt 33 * n ^ (-(1 / 2 : ℝ)) ≤
      64 * (n ^ (-(1 / 2 : ℝ)) * Real.log n) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hp_real : (2 : ℝ) ^ p ≤ 2 * n ^ 3 := by dsimp only [n]; exact_mod_cast hpM
    have hplog : (p : ℝ) * Real.log 2 ≤ Real.log 2 + 3 * Real.log n := by
      have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ p) hp_real
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
      push_cast at this; linarith
    have hlogn_ge : Real.log 2 ≤ Real.log n := by
      refine Real.log_le_log (by norm_num) ?_
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    have hp_le : (p : ℝ) ≤ 6 * Real.log n := by nlinarith
    have hsqrt33 : Real.sqrt 33 ≤ 6 := by
      rw [show (6 : ℝ) = Real.sqrt 36 by norm_num]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hlogn_nn : 0 ≤ Real.log n := le_trans (by linarith) hlogn_ge
    have hrpow_nn : 0 ≤ n ^ (-(1 / 2 : ℝ)) := by positivity
    calc (p : ℝ) * (Real.sqrt 33 * n ^ (-(1 / 2 : ℝ)))
        = ((p : ℝ) * Real.sqrt 33) * n ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ ((6 * Real.log n) * 6) * n ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hp_le hsqrt33 (Real.sqrt_nonneg _) (by positivity))
            hrpow_nn
      _ = 36 * (n ^ (-(1 / 2 : ℝ)) * Real.log n) := by ring
      _ ≤ 64 * (n ^ (-(1 / 2 : ℝ)) * Real.log n) := by
          have : 0 ≤ n ^ (-(1 / 2 : ℝ)) * Real.log n := mul_nonneg hrpow_nn hlogn_nn
          linarith
  rw [CdSum_eq]
  have hl1 : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg _
  have hl2 : 0 ≤ Real.sqrt (lam / y) * Real.log (2 * y ^ 2 / lam) :=
    mul_nonneg (Real.sqrt_nonneg _) (le_trans (by linarith) hlog_ge)
  linarith [hsum_split, hS1, hS2, hS3, hS4]

end DyadicSum

/-! ### Dyadic intervals on a sorted `Finset (Fin L)` -/

section DyadicIntervals

/-- The subset of `S` whose sorted positions lie in `[a, b)`. -/
def dyadicSlotSet {L : ℕ} (S : Finset (Fin L)) (a b : ℕ) : Finset (Fin L) :=
  S.filter fun s => a ≤ (S.sort (· ≤ ·)).idxOf s ∧ (S.sort (· ≤ ·)).idxOf s < b

/-- The `r`-th left sibling of length `2^j` in the binary tree on `S`. -/
def dyadicLeft {L : ℕ} (S : Finset (Fin L)) (j r : ℕ) : Finset (Fin L) :=
  dyadicSlotSet S (2 * r * 2 ^ j) ((2 * r + 1) * 2 ^ j)

/-- The `r`-th right sibling of length `2^j` in the binary tree on `S`. -/
def dyadicRight {L : ℕ} (S : Finset (Fin L)) (j r : ℕ) : Finset (Fin L) :=
  dyadicSlotSet S ((2 * r + 1) * 2 ^ j) ((2 * r + 2) * 2 ^ j)

/-- The elements of `S` strictly preceding every element of `J` (the prefix `A` before a
nonempty left sibling `J`). -/
def dyadicPrefix {L : ℕ} (S J : Finset (Fin L)) : Finset (Fin L) :=
  S.filter fun s => ∀ x ∈ J, s < x

/-- The left-sibling index intervals `[a, b)` on the root-to-leaf path of `i < 2^p`, ordered from
largest scale (`j = p - 1`) to smallest (`j = 0`). -/
def dyadicLeftIntervals (p i : ℕ) : List (ℕ × ℕ) :=
  (List.range p).reverse.filterMap fun j =>
    if (i / 2 ^ j) % 2 = 1 then
      let r := i / 2 ^ (j + 1)
      some (2 * r * 2 ^ j, (2 * r + 1) * 2 ^ j)
    else none

/-- **Plan `dyadicPieces`**: the left siblings `J` on the path of `t` down the dyadic tree on `S`
padded to length `2^p`. -/
def dyadicPieces {L : ℕ} (S : Finset (Fin L)) (p : ℕ) (t : Fin L) : List (Finset (Fin L)) :=
  (dyadicLeftIntervals p (S.filter (· < t)).card).map fun ab => dyadicSlotSet S ab.1 ab.2

theorem dyadicSlotSet_subset {L : ℕ} (S : Finset (Fin L)) (a b : ℕ) :
    dyadicSlotSet S a b ⊆ S :=
  Finset.filter_subset _ _

namespace LAppDyadicAux

private theorem sort_strict {L : ℕ} (S : Finset (Fin L)) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  (S.sortedLT_sort).pairwise

private theorem idxOf_lt_length_sort {L : ℕ} (S : Finset (Fin L)) {x : Fin L} (hx : x ∈ S) :
    (S.sort (· ≤ ·)).idxOf x < S.card := by
  have hmem : x ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hx
  simpa [Finset.length_sort] using List.idxOf_lt_length_iff.mpr hmem

private theorem idxOf_injective_on {L : ℕ} (S : Finset (Fin L)) {x y : Fin L}
    (hx : x ∈ S) (hy : y ∈ S) (h : (S.sort (· ≤ ·)).idxOf x = (S.sort (· ≤ ·)).idxOf y) :
    x = y := by
  have hxm : x ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hx
  have hym : y ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hy
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hxm)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hym)
  rw [← h1, ← h2]
  simp only [h]

private theorem lt_iff_idxOf_lt {L : ℕ} (S : Finset (Fin L)) {x y : Fin L}
    (hx : x ∈ S) (hy : y ∈ S) :
    x < y ↔ (S.sort (· ≤ ·)).idxOf x < (S.sort (· ≤ ·)).idxOf y := by
  have hxm : x ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hx
  have hym : y ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hy
  have hix := List.idxOf_lt_length_iff.mpr hxm
  have hiy := List.idxOf_lt_length_iff.mpr hym
  have hgx := List.getElem_idxOf hix
  have hgy := List.getElem_idxOf hiy
  have hpw := List.pairwise_iff_getElem.mp (sort_strict S)
  constructor
  · intro hlt
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · have hxy : x = y := by
        rw [← hgx, ← hgy]
        have := congrArg (fun m => if hm : m < (S.sort (· ≤ ·)).length then (S.sort (· ≤ ·))[m]'hm else x) heq
        simp only [hix, hiy, ↓reduceDIte] at this
        exact this.symm
      subst hxy; exact lt_irrefl _ hlt
    · have := hpw _ _ hiy hix hgt
      rw [hgy, hgx] at this
      exact lt_asymm hlt this
  · intro hlt
    have := hpw _ _ hix hiy hlt
    rwa [hgx, hgy] at this

private theorem idxOf_eq_card_filter_lt {L : ℕ} (S : Finset (Fin L)) {t : Fin L} (ht : t ∈ S) :
    (S.sort (· ≤ ·)).idxOf t = (S.filter (· < t)).card := by
  let f : Fin L → ℕ := (S.sort (· ≤ ·)).idxOf
  have himg : (S.filter (· < t)).image f = Finset.range (f t) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨x, ⟨hxS, hxt⟩, rfl⟩
      exact (lt_iff_idxOf_lt S hxS ht).mp hxt
    · intro hm
      have hlen : m < (S.sort (· ≤ ·)).length := by
        rw [Finset.length_sort]; exact hm.trans (idxOf_lt_length_sort S ht)
      let x := (S.sort (· ≤ ·))[m]'hlen
      have hx_mem : x ∈ S.sort (· ≤ ·) := List.getElem_mem hlen
      have hxS : x ∈ S := (Finset.mem_sort (· ≤ ·)).mp hx_mem
      have hfx : f x = m := by
        have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
        exact hnd.idxOf_getElem m hlen
      exact ⟨x, ⟨hxS, (lt_iff_idxOf_lt S hxS ht).mpr (by change f x < f t; rw [hfx]; exact hm)⟩, hfx⟩
  have hcard := congrArg Finset.card himg
  rw [Finset.card_image_of_injOn (fun x hx y hy h =>
        idxOf_injective_on S (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h),
    Finset.card_range] at hcard
  exact hcard.symm

end LAppDyadicAux

theorem dyadicSlotSet_card_le {L : ℕ} (S : Finset (Fin L)) (a b : ℕ) :
    (dyadicSlotSet S a b).card ≤ b - a := by
  have hinj : Set.InjOn (S.sort (· ≤ ·)).idxOf (dyadicSlotSet S a b : Set (Fin L)) :=
    fun x hx y hy h =>
      LAppDyadicAux.idxOf_injective_on S (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h
  have hsub : (dyadicSlotSet S a b).image (S.sort (· ≤ ·)).idxOf ⊆ Finset.Ico a b := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2
  calc (dyadicSlotSet S a b).card
      = ((dyadicSlotSet S a b).image (S.sort (· ≤ ·)).idxOf).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Ico a b).card := Finset.card_le_card hsub
    _ = b - a := Nat.card_Ico a b

theorem dyadicSlotSet_disjoint {L : ℕ} (S : Finset (Fin L)) {a₁ b₁ a₂ b₂ : ℕ} (h : b₁ ≤ a₂) :
    Disjoint (dyadicSlotSet S a₁ b₁) (dyadicSlotSet S a₂ b₂) := by
  refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
  have h1' := (Finset.mem_filter.mp h1).2
  have h2' := (Finset.mem_filter.mp h2).2
  omega

theorem dyadicSlotSet_lt {L : ℕ} (S : Finset (Fin L)) {a₁ b₁ a₂ b₂ : ℕ} (h : b₁ ≤ a₂)
    {x y : Fin L} (hx : x ∈ dyadicSlotSet S a₁ b₁) (hy : y ∈ dyadicSlotSet S a₂ b₂) : x < y := by
  obtain ⟨hxS, _, hxb⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyS, hya, _⟩ := Finset.mem_filter.mp hy
  exact (LAppDyadicAux.lt_iff_idxOf_lt S hxS hyS).mpr (by omega)

theorem dyadicSlotSet_union {L : ℕ} (S : Finset (Fin L)) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    dyadicSlotSet S a b ∪ dyadicSlotSet S b c = dyadicSlotSet S a c := by
  ext x
  simp only [dyadicSlotSet, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩) <;> exact ⟨hx, by omega, by omega⟩
  · rintro ⟨hx, h1, h2⟩
    by_cases hxb : (S.sort (· ≤ ·)).idxOf x < b
    · exact Or.inl ⟨hx, h1, hxb⟩
    · exact Or.inr ⟨hx, by omega, h2⟩

theorem dyadicSlotSet_zero_eq_filter_lt {L : ℕ} (S : Finset (Fin L)) (t : Fin L) :
    dyadicSlotSet S 0 (S.filter (· < t)).card = S.filter (· < t) := by
  ext s
  simp only [dyadicSlotSet, Finset.mem_filter, Nat.zero_le, true_and]
  refine and_congr_right fun hsS => ?_
  by_cases ht : t ∈ S
  · rw [← LAppDyadicAux.idxOf_eq_card_filter_lt S ht]
    exact (LAppDyadicAux.lt_iff_idxOf_lt S hsS ht).symm
  · constructor
    · intro hlt
      by_contra hns
      have hge : t < s := lt_of_le_of_ne (not_lt.mp hns) (fun heq => ht (heq ▸ hsS))
      have hsub : S.filter (· < t) ⊆ S.filter (· < s) := fun x hx => by
        obtain ⟨hxS, hxt⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxS, hxt.trans hge⟩
      have hle := Finset.card_le_card hsub
      rw [← LAppDyadicAux.idxOf_eq_card_filter_lt S hsS] at hle
      omega
    · intro hst
      rw [LAppDyadicAux.idxOf_eq_card_filter_lt S hsS]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, ?_⟩)
      · obtain ⟨hxS, hxs⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxS, hxs.trans hst⟩
      · intro heq
        have hmem : s ∈ S.filter (· < t) := Finset.mem_filter.mpr ⟨hsS, hst⟩
        rw [← heq] at hmem
        exact lt_irrefl s (Finset.mem_filter.mp hmem).2

theorem dyadicSlotSet_zero_full {L : ℕ} (S : Finset (Fin L)) {m : ℕ} (hm : S.card ≤ m) :
    dyadicSlotSet S 0 m = S := by
  ext s
  simp only [dyadicSlotSet, Finset.mem_filter, Nat.zero_le, true_and, and_iff_left_iff_imp]
  intro hs
  exact (LAppDyadicAux.idxOf_lt_length_sort S hs).trans_le hm

theorem dyadicLeft_card_le {L : ℕ} (S : Finset (Fin L)) (j r : ℕ) :
    (dyadicLeft S j r).card ≤ 2 ^ j := by
  have h := dyadicSlotSet_card_le S (2 * r * 2 ^ j) ((2 * r + 1) * 2 ^ j)
  have heq : (2 * r + 1) * 2 ^ j - 2 * r * 2 ^ j = 2 ^ j := by
    rw [add_mul, one_mul, Nat.add_sub_cancel_left]
  exact h.trans_eq heq

theorem dyadicRight_card_le {L : ℕ} (S : Finset (Fin L)) (j r : ℕ) :
    (dyadicRight S j r).card ≤ 2 ^ j := by
  have h := dyadicSlotSet_card_le S ((2 * r + 1) * 2 ^ j) ((2 * r + 2) * 2 ^ j)
  have heq : (2 * r + 2) * 2 ^ j - (2 * r + 1) * 2 ^ j = 2 ^ j := by
    rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, add_mul, one_mul, Nat.add_sub_cancel_left]
  exact h.trans_eq heq

theorem dyadicPrefix_disjoint_self {L : ℕ} (S J : Finset (Fin L)) :
    Disjoint (dyadicPrefix S J) J :=
  Finset.disjoint_left.mpr fun x hx1 hx2 =>
    lt_irrefl x ((Finset.mem_filter.mp hx1).2 x hx2)

theorem dyadicPrefix_eq_dyadicSlotSet {L : ℕ} (S : Finset (Fin L)) {a b : ℕ} (hab : a < b)
    (ha : a < S.card) : dyadicPrefix S (dyadicSlotSet S a b) = dyadicSlotSet S 0 a := by
  have hlen : a < (S.sort (· ≤ ·)).length := by rwa [Finset.length_sort]
  let x₀ := (S.sort (· ≤ ·))[a]'hlen
  have hx₀S : x₀ ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlen)
  have hidx₀ : (S.sort (· ≤ ·)).idxOf x₀ = a := (S.sort_nodup (· ≤ ·)).idxOf_getElem a hlen
  have hx₀_mem : x₀ ∈ dyadicSlotSet S a b :=
    Finset.mem_filter.mpr ⟨hx₀S, by omega, by omega⟩
  ext s
  simp only [dyadicPrefix, dyadicSlotSet, Finset.mem_filter, Nat.zero_le, true_and]
  refine and_congr_right fun hsS => ?_
  constructor
  · intro hall
    have hlt := hall x₀ (by simpa only [dyadicSlotSet, Finset.mem_filter] using hx₀_mem)
    have := (LAppDyadicAux.lt_iff_idxOf_lt S hsS hx₀S).mp hlt
    omega
  · intro hlt x hx
    have hx' : x ∈ S ∧ a ≤ (S.sort (· ≤ ·)).idxOf x ∧ (S.sort (· ≤ ·)).idxOf x < b := by
      simpa only [dyadicSlotSet, Finset.mem_filter] using hx
    exact (LAppDyadicAux.lt_iff_idxOf_lt S hsS hx'.1).mpr (by omega)

theorem dyadicRight_pairwise_disjoint {L : ℕ} (S : Finset (Fin L)) (j : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (fun r => dyadicRight S j r) := by
  intro r₁ _ r₂ _ hne
  rcases lt_or_gt_of_ne hne with h | h
  · refine dyadicSlotSet_disjoint S ?_
    have : 2 * r₁ + 2 ≤ 2 * r₂ + 1 := by omega
    exact Nat.mul_le_mul_right (2 ^ j) this
  · refine (dyadicSlotSet_disjoint S ?_).symm
    have : 2 * r₂ + 2 ≤ 2 * r₁ + 1 := by omega
    exact Nat.mul_le_mul_right (2 ^ j) this

theorem mem_dyadicRight_iff {L : ℕ} (S : Finset (Fin L)) {t : Fin L} (ht : t ∈ S) (j r : ℕ) :
    t ∈ dyadicRight S j r ↔
      ((S.filter (· < t)).card / 2 ^ j) % 2 = 1 ∧ (S.filter (· < t)).card / 2 ^ (j + 1) = r := by
  simp only [dyadicRight, dyadicSlotSet, Finset.mem_filter, ht, true_and,
    LAppDyadicAux.idxOf_eq_card_filter_lt S ht]
  set i := (S.filter (· < t)).card
  have hp : 0 < 2 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hdiv : i / 2 ^ (j + 1) = (i / 2 ^ j) / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [hdiv]
  have hmod := Nat.div_add_mod i (2 ^ j)
  have hlt := Nat.mod_lt i hp
  constructor
  · rintro ⟨h1, h2⟩
    have hmod' : i / 2 ^ j * 2 ^ j + i % 2 ^ j = i := by rw [mul_comm]; exact hmod
    have hq1 : 2 * r + 1 ≤ i / 2 ^ j := by
      have : (2 * r + 1) * 2 ^ j < (i / 2 ^ j + 1) * 2 ^ j := by nlinarith
      have : 2 * r + 1 < i / 2 ^ j + 1 := Nat.lt_of_mul_lt_mul_right this
      omega
    have hq2 : i / 2 ^ j < 2 * r + 2 := by
      have : i / 2 ^ j * 2 ^ j < (2 * r + 2) * 2 ^ j := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hq : i / 2 ^ j = 2 * r + 1 := by omega
    omega
  · rintro ⟨h1, h2⟩
    have hmod' : i / 2 ^ j * 2 ^ j + i % 2 ^ j = i := by rw [mul_comm]; exact hmod
    have hq : i / 2 ^ j = 2 * r + 1 := by omega
    have hlo : (2 * r + 1) * 2 ^ j ≤ i := by
      calc (2 * r + 1) * 2 ^ j = i / 2 ^ j * 2 ^ j := by rw [hq]
        _ ≤ i := Nat.div_mul_le_self i (2 ^ j)
    have hhi : i < (2 * r + 2) * 2 ^ j := by
      calc i = i / 2 ^ j * 2 ^ j + i % 2 ^ j := hmod'.symm
        _ = (2 * r + 1) * 2 ^ j + i % 2 ^ j := by rw [hq]
        _ < (2 * r + 1) * 2 ^ j + 2 ^ j := Nat.add_lt_add_left hlt _
        _ = (2 * r + 2) * 2 ^ j := by ring
    exact ⟨hlo, hhi⟩

end DyadicIntervals

/-! ### Subset resolvents `KsetMid`, decreases `ΔMid`, `Δ`, and `one_sub_Kt_eq` -/

section Decreases

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

variable (k κ) in
/-- Resolvent on `MidCfg` for an arbitrary subset `A` of `P`-tagged outward slots:
`K(A) = (1 + θ ∑_{j ∈ A} L_j)⁻¹`. -/
def KsetMid (A : Finset (Fin P.L)) (θ : ℝ) : CMatrix (MidCfg P k κ) :=
  (1 + (θ : ℂ) • ∑ j ∈ A, LtMid P k κ j)⁻¹

variable (k κ) in
/-- Decrease of the inverse across `J` after prefix `A`:
`ΔMid A J θ = K(A) - K(A ∪ J)`. -/
def ΔMid (A J : Finset (Fin P.L)) (θ : ℝ) : CMatrix (MidCfg P k κ) :=
  KsetMid P k κ A θ - KsetMid P k κ (A ∪ J) θ

variable (k κ) in
/-- **Plan `Δ`** for a left sibling `J` within an outward slot set `S`:
`Δ_J = K(prefix(S, J)) - K(prefix(S, J) ∪ J)`. -/
def Δ (S J : Finset (Fin P.L)) (θ : ℝ) : CMatrix (MidCfg P k κ) :=
  ΔMid P k κ (dyadicPrefix S J) J θ

@[simp] theorem KsetMid_empty (θ : ℝ) : KsetMid P k κ ∅ θ = 1 := by
  simp [KsetMid]

theorem KsetMid_filter_lt_eq_weightK (S : Finset (Fin P.L)) (θ : ℝ) (t : Fin P.L) :
    KsetMid P k κ (S.filter (· < t)) θ =
      weightK (midRegs P k κ) (tagPProjMid P k κ) S θ t :=
  rfl

theorem KsetMid_slotSet_eq_KtMid (π : Bool) (θ : ℝ) (t : Fin P.L) :
    KsetMid P k κ ((slotSet P π).filter (· < t)) θ = KtMid P k κ π θ t :=
  rfl

/-- On configurations where no slot of `slotSet P π \ S` is `P`-tagged (e.g. an activation slice
`S = act ⊆ slotsB P`), `KtMid` agrees with `weightK` on `S`. -/
theorem diag_mul_KtMid_eq_weightK {π : Bool} {S : Finset (Fin P.L)} (hS : S ⊆ slotSet P π)
    {θ : ℝ} (hθ : 0 ≤ θ) (t : Fin P.L) :
    (Matrix.diagonal fun ω' : MidCfg P k κ =>
        if ∀ j ∈ slotSet P π, j ∉ S → isSlotTagP P j (ω'.2.2 j) = false then (1 : ℂ) else 0) *
      KtMid P k κ π θ t =
    (Matrix.diagonal fun ω' : MidCfg P k κ =>
        if ∀ j ∈ slotSet P π, j ∉ S → isSlotTagP P j (ω'.2.2 j) = false then (1 : ℂ) else 0) *
      weightK (midRegs P k κ) (tagPProjMid P k κ) S θ t := by
  set Dp : CMatrix (MidCfg P k κ) := Matrix.diagonal fun ω' : MidCfg P k κ =>
    if ∀ j ∈ slotSet P π, j ∉ S → isSlotTagP P j (ω'.2.2 j) = false then (1 : ℂ) else 0
  set A := 1 + (θ : ℂ) • ∑ j ∈ (slotSet P π).filter (· < t), LtMid P k κ j
  set B := 1 + (θ : ℂ) • ∑ j ∈ S.filter (· < t), LtMid P k κ j
  have hzero : ∀ j ∈ slotSet P π, j ∉ S → Dp * tagPProjMid P k κ j = 0 := by
    intro j hj hjS
    have htag_eq : tagPProjMid P k κ j =
        Matrix.diagonal fun ω' : MidCfg P k κ => if isSlotTagP P j (ω'.2.2 j) then (1 : ℂ) else 0 := by
      ext u₁ u₂; by_cases h : u₁ = u₂
      · subst h; simp [tagPProjMid, tagPProjEnv]
      · by_cases h1 : u₁.1 = u₂.1
        · simp [tagPProjMid, tagPProjEnv, h, show u₁.2 ≠ u₂.2 from fun h2 => h (Prod.ext h1 h2)]
        · simp [tagPProjMid, tagPProjEnv, h, h1]
    rw [htag_eq, Matrix.diagonal_mul_diagonal]
    ext ω₁ ω₂; rw [Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases h : ω₁ = ω₂
    · subst h; rw [if_pos rfl]
      by_cases hp : ∀ j' ∈ slotSet P π, j' ∉ S → isSlotTagP P j' (ω₁.2.2 j') = false
      · rw [if_pos hp, hp j hj hjS]; simp
      · rw [if_neg hp, zero_mul]
    · simp [h]
  have hAB : Dp * A = Dp * B := by
    simp only [A, B, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_sum]
    congr 2
    have hsub : S.filter (· < t) ⊆ (slotSet P π).filter (· < t) :=
      Finset.filter_subset_filter _ hS
    refine (Finset.sum_subset hsub fun j hj hjS => ?_).symm
    have hjS' : j ∉ S := fun hm => hjS (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp hj).2⟩)
    rw [LtMid, weightL, ← Matrix.mul_assoc, hzero j (Finset.mem_filter.mp hj).1 hjS',
      Matrix.zero_mul]
  have hsum_psd : ∀ (T : Finset (Fin P.L)), (∑ j ∈ T, LtMid P k κ j).PosSemidef := fun T =>
    Matrix.posSemidef_sum T fun j _ =>
      weightL_posSemidef (midRegs P k κ) (tagPProjMid P k κ)
        (midTagProjData P k κ).tagP_isHermitian (midTagProjData P k κ).tagP_mul_self
        (midTagProjData P k κ).tagP_commute_op1 j
  have hA_unit : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (LC.posDef_one_add_smul (hsum_psd _) hθ).isUnit
  have hB_unit : IsUnit B.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (LC.posDef_one_add_smul (hsum_psd _) hθ).isUnit
  have htag_pres : ∀ (j : Fin P.L) (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) (v : TC.Dat k),
      isSlotTagP P j ((TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.set o v) =
        isSlotTagP P j o := by
    intro j o v
    cases o with
    | none => rfl
    | some x =>
      cases hpat : P.pattern j <;> cases x with
      | inl l => cases l <;> simp [isSlotTagP, isTagPLab, hpat, TC.HasData.inField,
          TC.Lens.option, TC.Lens.sum, LC.Lab1.inLens]
      | inr l => cases l <;> simp [isSlotTagP, isTagPLab, hpat, TC.HasData.inField,
          TC.Lens.option, TC.Lens.sum, LC.Lab1.inLens]
  have hcomm_B : Commute Dp B :=
    (Commute.one_right Dp).add_right ((Commute.sum_right _ _ _ fun j _ => by
      have hc1 : Commute Dp (tagPProjMid P k κ j) := by
        have htag_eq : tagPProjMid P k κ j =
            Matrix.diagonal fun ω' : MidCfg P k κ => if isSlotTagP P j (ω'.2.2 j) then (1 : ℂ) else 0 := by
          ext u₁ u₂; by_cases h : u₁ = u₂
          · subst h; simp [tagPProjMid, tagPProjEnv]
          · by_cases h1 : u₁.1 = u₂.1
            · simp [tagPProjMid, tagPProjEnv, h, show u₁.2 ≠ u₂.2 from fun h2 => h (Prod.ext h1 h2)]
            · simp [tagPProjMid, tagPProjEnv, h, h1]
        rw [htag_eq]; change _ * _ = _ * _
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; funext u; ring
      have hc2 : Commute Dp ((midRegs P k κ).bellAt .ref (Ireg j)) := by
        change _ * _ = _ * _
        ext u₁ u₂; rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases h0 : (midRegs P k κ).bellAt .ref (Ireg j) u₁ u₂ = 0
        · simp [h0]
        · have hpres : ∀ j' : Fin P.L, isSlotTagP P j' (u₁.2.2 j') = isSlotTagP P j' (u₂.2.2 j') := by
            intro j'
            rw [TC.Regs.bellAt, TC.Regs.op2_apply] at h0
            cases hlk : (((midRegs P k κ).lens .ref).pair ((midRegs P k κ).lens (Ireg j))).link u₁ u₂ with
            | none => simp [hlk] at h0
            | some p =>
              have hset := ((TC.Lens.link_eq_some_iff
                ((midRegs P k κ).pair_lawful (by intro h; cases h))).mp hlk).2
              rw [← hset]
              simp only [TC.Lens.pair]
              split_ifs
              · by_cases hjj' : j' = j
                · subst hjj'
                  change isSlotTagP P j' (u₁.2.2 j') =
                    isSlotTagP P j' (Function.update u₁.2.2 j'
                      ((TC.HasData.inField (k := k)).option.set (u₁.2.2 j') p.2.2) j')
                  rw [Function.update_self, htag_pres]
                · change isSlotTagP P j' (u₁.2.2 j') =
                    isSlotTagP P j' (Function.update u₁.2.2 j
                      ((TC.HasData.inField (k := k)).option.set (u₁.2.2 j) p.2.2) j')
                  rw [Function.update_of_ne hjj']
              · rfl
          have hiff : (∀ j' ∈ slotSet P π, j' ∉ S → isSlotTagP P j' (u₁.2.2 j') = false) ↔
              (∀ j' ∈ slotSet P π, j' ∉ S → isSlotTagP P j' (u₂.2.2 j') = false) :=
            forall_congr' fun j' => imp_congr_right fun _ => imp_congr_right fun _ => by
              rw [hpres j']
          rw [if_congr hiff rfl rfl, mul_comm]
      exact hc1.mul_right hc2).smul_right _)
  calc Dp * A⁻¹
      = (B⁻¹ * B) * Dp * A⁻¹ := by rw [Matrix.nonsing_inv_mul B hB_unit, Matrix.one_mul]
    _ = B⁻¹ * (Dp * B) * A⁻¹ := by rw [Matrix.mul_assoc B⁻¹, ← hcomm_B.eq]
    _ = B⁻¹ * (Dp * A) * A⁻¹ := by rw [hAB]
    _ = B⁻¹ * Dp := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA_unit, Matrix.mul_one]
    _ = Dp * B⁻¹ := (commute_nonsing_inv hcomm_B).symm.eq

theorem KsetMid_posDef (A : Finset (Fin P.L)) {θ : ℝ} (hθ : 0 ≤ θ) :
    (KsetMid P k κ A θ).PosDef := by
  refine (LC.posDef_one_add_smul ?_ hθ).inv
  exact Matrix.posSemidef_sum A fun j _ =>
    weightL_posSemidef (midRegs P k κ) (tagPProjMid P k κ)
      (midTagProjData P k κ).tagP_isHermitian (midTagProjData P k κ).tagP_mul_self
      (midTagProjData P k κ).tagP_commute_op1 j

theorem KsetMid_le_one (A : Finset (Fin P.L)) {θ : ℝ} (hθ : 0 ≤ θ) :
    KsetMid P k κ A θ ≤ 1 := by
  have h1 : ((1 : ℝ) : ℂ) • (1 : CMatrix (MidCfg P k κ)) ≤
      1 + (θ : ℂ) • ∑ j ∈ A, LtMid P k κ j := by
    rw [Complex.ofReal_one, one_smul]
    refine le_add_of_nonneg_right ?_
    have hS : (∑ j ∈ A, LtMid P k κ j).PosSemidef :=
      Matrix.posSemidef_sum A fun j _ =>
        weightL_posSemidef (midRegs P k κ) (tagPProjMid P k κ)
          (midTagProjData P k κ).tagP_isHermitian (midTagProjData P k κ).tagP_mul_self
          (midTagProjData P k κ).tagP_commute_op1 j
    exact (hS.smul (Complex.zero_le_real.mpr hθ)).nonneg
  have h := LC.inv_le_of_scalar_le one_pos h1
  rwa [inv_one, Complex.ofReal_one, one_smul] at h

@[simp] theorem ΔMid_empty (A : Finset (Fin P.L)) (θ : ℝ) : ΔMid P k κ A ∅ θ = 0 := by
  simp [ΔMid]

@[simp] theorem Δ_empty (S : Finset (Fin P.L)) (θ : ℝ) : Δ P k κ S ∅ θ = 0 := by
  simp [Δ]

namespace LAppDyadicAux

private theorem inv_KsetMid_add_eq {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    {A B : Finset (Fin P.L)} (hAB : Disjoint A B) {θ : ℝ} (hθ : 0 ≤ θ) :
    (KsetMid P k κ A θ)⁻¹ + (θ : ℂ) • ∑ j ∈ B, LtMid P k κ j =
      1 + (θ : ℂ) • ∑ j ∈ A ∪ B, LtMid P k κ j := by
  have hApd : (1 + (θ : ℂ) • ∑ j ∈ A, LtMid P k κ j).PosDef :=
    LC.posDef_one_add_smul (Matrix.posSemidef_sum A fun j _ =>
      weightL_posSemidef (midRegs P k κ) (tagPProjMid P k κ)
        (midTagProjData P k κ).tagP_isHermitian (midTagProjData P k κ).tagP_mul_self
        (midTagProjData P k κ).tagP_commute_op1 j) hθ
  have hdet : IsUnit (1 + (θ : ℂ) • ∑ j ∈ A, LtMid P k κ j).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hApd.isUnit
  rw [KsetMid, Matrix.nonsing_inv_nonsing_inv _ hdet, add_assoc, ← smul_add,
    ← Finset.sum_union hAB]

private theorem sum_LtMid_posSemidef {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (B : Finset (Fin P.L)) :
    (∑ j ∈ B, LtMid P k κ j).PosSemidef :=
  Matrix.posSemidef_sum B fun j _ =>
    weightL_posSemidef (midRegs P k κ) (tagPProjMid P k κ)
      (midTagProjData P k κ).tagP_isHermitian (midTagProjData P k κ).tagP_mul_self
      (midTagProjData P k κ).tagP_commute_op1 j

end LAppDyadicAux

theorem ΔMid_nonneg {A J : Finset (Fin P.L)} (hAJ : Disjoint A J) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ ΔMid P k κ A J θ := by
  have hstep := LC.resolvent_step_nonneg
    (KsetMid_posDef P (k := k) (κ := κ) A hθ)
    (LAppDyadicAux.sum_LtMid_posSemidef P (k := k) (κ := κ) J) hθ
  rw [LAppDyadicAux.inv_KsetMid_add_eq P hAJ hθ] at hstep
  exact hstep

theorem ΔMid_isHermitian {A J : Finset (Fin P.L)} (hAJ : Disjoint A J) {θ : ℝ} (hθ : 0 ≤ θ) :
    (ΔMid P k κ A J θ).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (ΔMid_nonneg P hAJ hθ)).isHermitian

theorem ΔMid_le_one {A J : Finset (Fin P.L)} (hAJ : Disjoint A J) {θ : ℝ} (hθ : 0 ≤ θ) :
    ΔMid P k κ A J θ ≤ 1 := by
  have hK1 := KsetMid_le_one P (k := k) (κ := κ) A hθ
  have hK2 : (KsetMid P k κ (A ∪ J) θ).PosSemidef :=
    (KsetMid_posDef P (k := k) (κ := κ) (A ∪ J) hθ).posSemidef
  rw [ΔMid, Matrix.le_iff, sub_sub_eq_add_sub, add_sub_right_comm]
  exact (Matrix.le_iff.mp hK1).add hK2

theorem ΔMid_le_of_subset {A J B : Finset (Fin P.L)} (hsub : A ∪ J ⊆ B) {θ : ℝ} (hθ : 0 ≤ θ) :
    ΔMid P k κ A J θ ≤ KsetMid P k κ A θ - KsetMid P k κ B θ := by
  have hdisj : Disjoint (A ∪ J) (B \ (A ∪ J)) := disjoint_sdiff_self_right
  have hnn := ΔMid_nonneg P (k := k) (κ := κ) hdisj hθ
  rw [ΔMid, Finset.union_sdiff_of_subset hsub] at hnn
  rw [ΔMid, Matrix.le_iff]
  have heq : (KsetMid P k κ A θ - KsetMid P k κ B θ) -
        (KsetMid P k κ A θ - KsetMid P k κ (A ∪ J) θ) =
      KsetMid P k κ (A ∪ J) θ - KsetMid P k κ B θ := by abel
  rw [heq]
  exact Matrix.nonneg_iff_posSemidef.mp hnn

/-- **`Δ_le` for arbitrary disjoint `(A, J)`** (`[L19]`(1)):
`K(A) - K(A ∪ J) ⪯ θ • K(A) (∑_{j ∈ J} L_j) K(A)`. -/
theorem ΔMid_le {A J : Finset (Fin P.L)} (hAJ : Disjoint A J) {θ : ℝ} (hθ : 0 ≤ θ) :
    ΔMid P k κ A J θ ≤
      (θ : ℂ) • (KsetMid P k κ A θ * (∑ j ∈ J, LtMid P k κ j) * KsetMid P k κ A θ) := by
  have hstep := LC.resolvent_step_le
    (KsetMid_posDef P (k := k) (κ := κ) A hθ)
    (LAppDyadicAux.sum_LtMid_posSemidef P (k := k) (κ := κ) J) hθ
  rw [LAppDyadicAux.inv_KsetMid_add_eq P hAJ hθ] at hstep
  exact hstep

/-- **Plan `Δ_le`** (`[L19]`(1), `weights.tex` line 176):
`Δ_J ⪯ θ • K_old (∑_{j ∈ J} L_j) K_old`. -/
theorem Δ_le (S J : Finset (Fin P.L)) {θ : ℝ} (hθ : 0 ≤ θ) :
    Δ P k κ S J θ ≤
      (θ : ℂ) • (KsetMid P k κ (dyadicPrefix S J) θ * (∑ j ∈ J, LtMid P k κ j) *
        KsetMid P k κ (dyadicPrefix S J) θ) :=
  ΔMid_le P (dyadicPrefix_disjoint_self S J) hθ

namespace LAppDyadicAux

private theorem dyadicLeftIntervals_succ_of_lt (p i : ℕ) (hi : i < 2 ^ p) :
    dyadicLeftIntervals (p + 1) i = dyadicLeftIntervals p i := by
  simp only [dyadicLeftIntervals, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.filterMap_cons]
  have hdiv : i / 2 ^ p = 0 := Nat.div_eq_of_lt hi
  simp [hdiv]

private theorem dyadicLeftIntervals_succ_of_ge (p i' : ℕ) (hi' : i' < 2 ^ p) :
    dyadicLeftIntervals (p + 1) (2 ^ p + i') =
      (0, 2 ^ p) :: (dyadicLeftIntervals p i').map (fun ab => (2 ^ p + ab.1, 2 ^ p + ab.2)) := by
  simp only [dyadicLeftIntervals, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.filterMap_cons]
  have hp_pos : 0 < 2 ^ p := Nat.pos_of_ne_zero (by positivity)
  have hdiv1 : (2 ^ p + i') / 2 ^ p = 1 := by
    rw [Nat.add_div_left i' hp_pos, Nat.div_eq_of_lt hi', zero_add]
  have hdiv2 : (2 ^ p + i') / 2 ^ (p + 1) = 0 :=
    Nat.div_eq_of_lt (by rw [pow_succ]; omega)
  have hone_mod : (1 : ℕ) % 2 = 1 := by decide
  simp only [hdiv1, hone_mod, ↓reduceIte, hdiv2, mul_zero, zero_mul, zero_add, one_mul]
  congr 1
  rw [List.map_filterMap]
  refine List.filterMap_congr fun j hj => ?_
  have hjp : j < p := List.mem_range.mp (List.mem_reverse.mp hj)
  have h2j_pos : 0 < 2 ^ j := Nat.pos_of_ne_zero (by positivity)
  have h2j1_pos : 0 < 2 ^ (j + 1) := Nat.pos_of_ne_zero (by positivity)
  have hpow1 : 2 ^ p = 2 ^ j * 2 ^ (p - j) := by rw [← pow_add, Nat.add_sub_cancel' hjp.le]
  have hpow2 : 2 ^ p = 2 ^ (j + 1) * 2 ^ (p - 1 - j) := by
    rw [← pow_add, show j + 1 + (p - 1 - j) = p by omega]
  have hd1 : (2 ^ p + i') / 2 ^ j = 2 ^ (p - j) + i' / 2 ^ j := by
    rw [hpow1, Nat.mul_add_div h2j_pos]
  have hd2 : (2 ^ p + i') / 2 ^ (j + 1) = 2 ^ (p - 1 - j) + i' / 2 ^ (j + 1) := by
    rw [hpow2, Nat.mul_add_div h2j1_pos]
  have heven : 2 ^ (p - j) % 2 = 0 := by
    have : 2 ^ (p - j) = 2 * 2 ^ (p - j - 1) := by
      conv_lhs => rw [show p - j = (p - j - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  have hmod : ((2 ^ p + i') / 2 ^ j) % 2 = (i' / 2 ^ j) % 2 := by
    rw [hd1, Nat.add_mod, heven, zero_add, Nat.mod_mod]
  rw [hmod]
  by_cases hb : (i' / 2 ^ j) % 2 = 1
  · simp only [hb, ↓reduceIte, Option.map_some, Option.some.injEq, hd2, Prod.mk.injEq]
    constructor
    · calc 2 * (2 ^ (p - 1 - j) + i' / 2 ^ (j + 1)) * 2 ^ j
          = 2 ^ (j + 1) * 2 ^ (p - 1 - j) + 2 * (i' / 2 ^ (j + 1)) * 2 ^ j := by
            rw [pow_succ]; ring
        _ = 2 ^ p + 2 * (i' / 2 ^ (j + 1)) * 2 ^ j := by rw [← hpow2]
    · calc (2 * (2 ^ (p - 1 - j) + i' / 2 ^ (j + 1)) + 1) * 2 ^ j
          = 2 ^ (j + 1) * 2 ^ (p - 1 - j) + (2 * (i' / 2 ^ (j + 1)) + 1) * 2 ^ j := by
            rw [pow_succ]; ring
        _ = 2 ^ p + (2 * (i' / 2 ^ (j + 1)) + 1) * 2 ^ j := by rw [← hpow2]
  · simp [hb]

private theorem dyadicLeftIntervals_bounds (p i : ℕ) (hi : i < 2 ^ p)
    {ab : ℕ × ℕ} (hab : ab ∈ dyadicLeftIntervals p i) : ab.1 < ab.2 ∧ ab.2 ≤ i := by
  induction p generalizing i ab with
  | zero => simp [dyadicLeftIntervals] at hab
  | succ p ih =>
    by_cases hlt : i < 2 ^ p
    · rw [dyadicLeftIntervals_succ_of_lt p i hlt] at hab
      exact ih i hlt hab
    · have hi' : i - 2 ^ p < 2 ^ p := by rw [pow_succ] at hi; omega
      have heq : 2 ^ p + (i - 2 ^ p) = i := by omega
      rw [← heq, dyadicLeftIntervals_succ_of_ge p (i - 2 ^ p) hi'] at hab
      rcases List.mem_cons.mp hab with rfl | hmem
      · exact ⟨Nat.pos_of_ne_zero (by positivity), by omega⟩
      · obtain ⟨cd, hcd, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨h1, h2⟩ := ih (i - 2 ^ p) hi' hcd
        exact ⟨by omega, by omega⟩

private theorem dyadicLeftIntervals_telescope {M : Type*} [AddCommGroup M]
    (p i c : ℕ) (hi : i < 2 ^ p) (K : ℕ → M) :
    ((dyadicLeftIntervals p i).map fun ab => K (c + ab.1) - K (c + ab.2)).sum =
      K c - K (c + i) := by
  induction p generalizing i c with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [dyadicLeftIntervals]
  | succ p ih =>
    by_cases hlt : i < 2 ^ p
    · rw [dyadicLeftIntervals_succ_of_lt p i hlt]
      exact ih i c hlt
    · have hi' : i - 2 ^ p < 2 ^ p := by rw [pow_succ] at hi; omega
      have heq : 2 ^ p + (i - 2 ^ p) = i := by omega
      conv_lhs => rw [← heq]
      rw [dyadicLeftIntervals_succ_of_ge p (i - 2 ^ p) hi', List.map_cons, List.sum_cons,
        List.map_map]
      have htail : ((dyadicLeftIntervals p (i - 2 ^ p)).map
            ((fun ab : ℕ × ℕ => K (c + ab.1) - K (c + ab.2)) ∘
              fun ab : ℕ × ℕ => (2 ^ p + ab.1, 2 ^ p + ab.2))).sum =
          K (c + 2 ^ p) - K (c + 2 ^ p + (i - 2 ^ p)) := by
        simpa [Function.comp_def, add_assoc] using ih (i - 2 ^ p) (c + 2 ^ p) hi'
      rw [htail, add_zero, add_assoc, heq]
      abel

end LAppDyadicAux

/-- **Plan `one_sub_Kt_eq`** (`weights.tex` line 164): for `t ∈ S` and `|S| ≤ 2^p`,
`1 - K_t = ∑_{J ∈ dyadicPieces S p t} Δ_J`. -/
theorem one_sub_Kt_eq (S : Finset (Fin P.L)) {p : ℕ} (hSp : S.card ≤ 2 ^ p) {t : Fin P.L}
    (ht : t ∈ S) (θ : ℝ) :
    1 - weightK (midRegs P k κ) (tagPProjMid P k κ) S θ t =
      ((dyadicPieces S p t).map fun J => Δ P k κ S J θ).sum := by
  set i := (S.filter (· < t)).card
  have hi_lt_S : i < S.card := by
    dsimp only [i]
    rw [← LAppDyadicAux.idxOf_eq_card_filter_lt S ht]
    exact LAppDyadicAux.idxOf_lt_length_sort S ht
  have hi : i < 2 ^ p := hi_lt_S.trans_le hSp
  let K : ℕ → CMatrix (MidCfg P k κ) := fun m => KsetMid P k κ (dyadicSlotSet S 0 m) θ
  have htel := LAppDyadicAux.dyadicLeftIntervals_telescope p i 0 hi K
  simp only [zero_add] at htel
  have hK0 : K 0 = 1 := by
    have he : dyadicSlotSet S 0 0 = ∅ := by ext x; simp [dyadicSlotSet]
    simp [K, he]
  have hKi : K i = weightK (midRegs P k κ) (tagPProjMid P k κ) S θ t := by
    simp only [K, i, dyadicSlotSet_zero_eq_filter_lt, KsetMid_filter_lt_eq_weightK]
  rw [← hK0, ← hKi, ← htel, dyadicPieces, List.map_map]
  congr 1
  refine List.map_congr_left fun ab hab => ?_
  obtain ⟨h1, h2⟩ := LAppDyadicAux.dyadicLeftIntervals_bounds p i hi hab
  have ha : ab.1 < S.card := h1.trans (h2.trans_lt hi_lt_S)
  simp only [Function.comp_apply, Δ, ΔMid, K, dyadicPrefix_eq_dyadicSlotSet S h1 ha,
    dyadicSlotSet_union S (Nat.zero_le ab.1) h1.le]

/-- Scale-indexed form of `one_sub_Kt_eq`, used to group the decreases by depth in `[L19]`(5). -/
theorem one_sub_weightK_eq_sum_dyadic (S : Finset (Fin P.L)) {p : ℕ} (hSp : S.card ≤ 2 ^ p)
    {t : Fin P.L} (ht : t ∈ S) (θ : ℝ) :
    1 - weightK (midRegs P k κ) (tagPProjMid P k κ) S θ t =
      ∑ j ∈ Finset.range p, ∑ r ∈ Finset.range (2 ^ (p - 1 - j)),
        if t ∈ dyadicRight S j r then
          ΔMid P k κ (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicLeft S j r) θ
        else 0 := by
  set i := (S.filter (· < t)).card
  have hi_lt_S : i < S.card := by
    dsimp only [i]
    rw [← LAppDyadicAux.idxOf_eq_card_filter_lt S ht]
    exact LAppDyadicAux.idxOf_lt_length_sort S ht
  have hi : i < 2 ^ p := hi_lt_S.trans_le hSp
  let K : ℕ → CMatrix (MidCfg P k κ) := fun m => KsetMid P k κ (dyadicSlotSet S 0 m) θ
  have htel := LAppDyadicAux.dyadicLeftIntervals_telescope p i 0 hi K
  simp only [zero_add] at htel
  have hK0 : K 0 = 1 := by
    have he : dyadicSlotSet S 0 0 = ∅ := by ext x; simp [dyadicSlotSet]
    simp [K, he]
  have hKi : K i = weightK (midRegs P k κ) (tagPProjMid P k κ) S θ t := by
    simp only [K, i, dyadicSlotSet_zero_eq_filter_lt, KsetMid_filter_lt_eq_weightK]
  rw [← hK0, ← hKi, ← htel, dyadicLeftIntervals]
  have hlist_eq : (((List.range p).reverse.filterMap fun j =>
        if (i / 2 ^ j) % 2 = 1 then
          let r := i / 2 ^ (j + 1)
          some (2 * r * 2 ^ j, (2 * r + 1) * 2 ^ j)
        else none).map fun ab => K ab.1 - K ab.2).sum =
      ((List.range p).reverse.map fun j =>
        if (i / 2 ^ j) % 2 = 1 then
          K (2 * (i / 2 ^ (j + 1)) * 2 ^ j) - K ((2 * (i / 2 ^ (j + 1)) + 1) * 2 ^ j)
        else 0).sum := by
    induction (List.range p).reverse with
    | nil => simp
    | cons j tl ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      by_cases h : (i / 2 ^ j) % 2 = 1
      · simp [h, ih]
      · simp [h, ih]
  have hsum_range_list : ∀ (n : ℕ) (f : ℕ → CMatrix (MidCfg P k κ)),
      ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := fun n f => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih, Finset.sum_range_succ]
  rw [hlist_eq, List.map_reverse, List.sum_reverse, hsum_range_list]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjp : j < p := Finset.mem_range.mp hj
  have hterm : ∀ r, ΔMid P k κ (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicLeft S j r) θ =
      K (2 * r * 2 ^ j) - K ((2 * r + 1) * 2 ^ j) := fun r => by
    have hle : 2 * r * 2 ^ j ≤ (2 * r + 1) * 2 ^ j :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [ΔMid, dyadicLeft, K, dyadicSlotSet_union S (Nat.zero_le _) hle]
  simp_rw [hterm, mem_dyadicRight_iff S ht j]
  by_cases hodd : (i / 2 ^ j) % 2 = 1
  · rw [if_pos hodd]
    have hr_lt : i / 2 ^ (j + 1) < 2 ^ (p - 1 - j) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (by positivity)), ← pow_add,
        show p - 1 - j + (j + 1) = p by omega]
      exact hi
    rw [Finset.sum_eq_single (i / 2 ^ (j + 1))]
    · rw [if_pos ⟨hodd, rfl⟩]
    · intro r _ hr
      rw [if_neg (fun ⟨_, h2⟩ => hr h2.symm)]
    · intro hmem; exact absurd (Finset.mem_range.mpr hr_lt) hmem
  · rw [if_neg hodd]
    symm
    exact Finset.sum_eq_zero fun r _ => if_neg (fun ⟨h1, _⟩ => hodd h1)

/-- At a fixed dyadic scale `j < p`, the disjoint left-sibling decreases sum to at most `1`
(`weights.tex` line 202–203). -/
theorem sum_ΔMid_scale_le (S : Finset (Fin P.L)) {p j : ℕ} (_hj : j < p) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∑ r ∈ Finset.range (2 ^ (p - 1 - j)),
        ΔMid P k κ (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicLeft S j r) θ ≤ 1 := by
  have htel : ∀ m : ℕ,
      ∑ r ∈ Finset.range m,
          ΔMid P k κ (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicLeft S j r) θ ≤
        KsetMid P k κ ∅ θ - KsetMid P k κ (dyadicSlotSet S 0 (2 * m * 2 ^ j)) θ := by
    intro m
    induction m with
    | zero =>
      have he : dyadicSlotSet S 0 0 = ∅ := by ext x; simp [dyadicSlotSet]
      simp [he]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hle1 : 2 * m * 2 ^ j ≤ (2 * m + 1) * 2 ^ j := Nat.mul_le_mul_right _ (by omega)
      have hle2 : (2 * m + 1) * 2 ^ j ≤ 2 * (m + 1) * 2 ^ j := Nat.mul_le_mul_right _ (by omega)
      have hunion : dyadicSlotSet S 0 (2 * m * 2 ^ j) ∪ dyadicLeft S j m =
          dyadicSlotSet S 0 ((2 * m + 1) * 2 ^ j) :=
        dyadicSlotSet_union S (Nat.zero_le _) hle1
      have hsub : dyadicSlotSet S 0 (2 * m * 2 ^ j) ∪ dyadicLeft S j m ⊆
          dyadicSlotSet S 0 (2 * (m + 1) * 2 ^ j) := by
        rw [hunion]
        intro x hx
        obtain ⟨hxS, h1, h2⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxS, h1, h2.trans_le hle2⟩
      have hstep := ΔMid_le_of_subset P (k := k) (κ := κ) hsub hθ
      calc (∑ r ∈ Finset.range m,
              ΔMid P k κ (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicLeft S j r) θ) +
            ΔMid P k κ (dyadicSlotSet S 0 (2 * m * 2 ^ j)) (dyadicLeft S j m) θ
          ≤ (KsetMid P k κ ∅ θ - KsetMid P k κ (dyadicSlotSet S 0 (2 * m * 2 ^ j)) θ) +
            (KsetMid P k κ (dyadicSlotSet S 0 (2 * m * 2 ^ j)) θ -
              KsetMid P k κ (dyadicSlotSet S 0 (2 * (m + 1) * 2 ^ j)) θ) :=
            add_le_add ih hstep
        _ = KsetMid P k κ ∅ θ - KsetMid P k κ (dyadicSlotSet S 0 (2 * (m + 1) * 2 ^ j)) θ := by
            abel
  refine (htel (2 ^ (p - 1 - j))).trans ?_
  rw [KsetMid_empty, Matrix.le_iff, sub_sub_cancel]
  exact (KsetMid_posDef P (k := k) (κ := κ) _ hθ).posSemidef

namespace LAppDyadicAux

private theorem nullProj_mul_eq_of_mul_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : CMatrix α} {B : CMatrix β}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {R : Matrix α β ℂ} (hR : A * R = R * B) :
    nullProj A * R = R * nullProj B := by
  have hvec : ∀ i : β, (nullProj A * R) *ᵥ (hB.eigenvectorBasis i).ofLp =
      (R * nullProj B) *ᵥ (hB.eigenvectorBasis i).ofLp := by
    intro i
    set v : β → ℂ := (hB.eigenvectorBasis i).ofLp
    set μ : ℝ := hB.eigenvalues i
    have hBv : B *ᵥ v = (μ : ℂ) • v := hB.mulVec_eigenvectorBasis i
    have hARv : A *ᵥ (R *ᵥ v) = (μ : ℂ) • (R *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, hR, ← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_smul]
    by_cases hμ : μ = 0
    · have hB0 : B *ᵥ v = 0 := by simpa [hμ] using hBv
      have hA0 : A *ᵥ (R *ᵥ v) = 0 := by simpa [hμ] using hARv
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        (nullProj_mulVec_eq_self_iff hA _).mpr hA0,
        (nullProj_mulVec_eq_self_iff hB _).mpr hB0]
    · have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
      have hQBv : nullProj B *ᵥ v = 0 := by
        have : (μ : ℂ) • (nullProj B *ᵥ v) = 0 := by
          rw [← Matrix.mulVec_smul, ← hBv, Matrix.mulVec_mulVec, nullProj_mul, Matrix.zero_mulVec]
        exact (smul_eq_zero.mp this).resolve_left hμc
      have hQARv : nullProj A *ᵥ (R *ᵥ v) = 0 := by
        have : (μ : ℂ) • (nullProj A *ᵥ (R *ᵥ v)) = 0 := by
          rw [← Matrix.mulVec_smul, ← hARv, Matrix.mulVec_mulVec, nullProj_mul, Matrix.zero_mulVec]
        exact (smul_eq_zero.mp this).resolve_left hμc
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQARv, hQBv, Matrix.mulVec_zero]
  apply Matrix.ext_of_mulVec_single
  intro j
  let x : EuclideanSpace ℂ β := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have hx : Pi.single j (1 : ℂ) = ∑ i : β, (hB.eigenvectorBasis.repr x i) •
      (hB.eigenvectorBasis i).ofLp := by
    have := hB.eigenvectorBasis.sum_repr x
    simpa [x] using congrArg WithLp.ofLp this.symm
  rw [hx, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hvec i]

private theorem commute_op2_of_commute_op1_pair {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {X : CMatrix Ω} {a b : TC.Addr L} (hab : a ≠ b)
    (ha : ∀ A, Commute X (ℛ.op1 a A)) (hb : ∀ A, Commute X (ℛ.op1 b A))
    (B : CMatrix (TC.Dat k × TC.Dat k)) : Commute X (ℛ.op2 a b B) := by
  have hB : B = ∑ p : TC.Dat k × TC.Dat k, ∑ q : TC.Dat k × TC.Dat k,
      B p q • (Matrix.single p.1 q.1 (1 : ℂ) ⊗ₖ Matrix.single p.2 q.2 (1 : ℂ)) := by
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single (x₁, x₂)]
    · rw [Finset.sum_eq_single (y₁, y₂)]
      · simp
      · rintro ⟨q₁, q₂⟩ _ hq
        have : ¬ (q₁ = y₁ ∧ q₂ = y₂) := fun ⟨h1, h2⟩ => hq (Prod.ext h1 h2)
        by_cases h1 : q₁ = y₁
        · simp [show q₂ ≠ y₂ from fun h2 => this ⟨h1, h2⟩]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rintro ⟨p₁, p₂⟩ _ hp
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases h1 : p₁ = x₁
      · simp [show p₂ ≠ x₂ from fun h2 => hp (Prod.ext h1 h2)]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hB, ℛ.op2_sum]
  refine Commute.sum_right _ _ _ fun p _ => ?_
  rw [ℛ.op2_sum]
  refine Commute.sum_right _ _ _ fun q _ => ?_
  rw [ℛ.op2_smul, ← ℛ.op1_mul_op1 hab]
  exact ((ha _).mul_right (hb _)).smul_right _

private theorem envJointSites_Nsym_pres {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type} [Fintype κ]
    [DecidableEq κ] {R : Finset (Fin P.L)} {j : Fin P.L} (hjR : j ∉ R) (a : ℕ)
    (e₁ e₂ : LowEnv P k κ) (hn : (envJointSites P k κ).Nsym false (a + 1) R e₁ e₂ ≠ 0) :
    e₁ j = e₂ j := by
  rw [SiteFamily.Nsym_def, Matrix.sum_apply] at hn
  obtain ⟨T, hT, hTne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hjT : j ∉ T := fun h => hjR ((Finset.mem_powersetCard.mp hT).1 h)
  change ((envJointSites P k κ).lensOn T).op (SiteFamily.symMat false) e₁ e₂ ≠ 0 at hTne
  rw [TC.Lens.op_apply] at hTne
  cases hlk : ((envJointSites P k κ).lensOn T).link e₁ e₂ with
  | none => simp [hlk] at hTne
  | some p =>
    have hset := ((TC.Lens.link_eq_some_iff
      ((envJointSites P k κ).lensOn_lawful T)).mp hlk).2
    rw [← hset]
    simp only [SiteFamily.lensOn, SiteFamily.writeOn]
    split_ifs
    · have hfold : ∀ (l : List T) (e : LowEnv P k κ) (g : T → TC.Dat k × TC.Dat k),
          (l.foldr (fun (i : T) e' => ((envJointSites P k κ).lens i).set e' (g i)) e) j = e j := by
        intro l e g
        induction l with
        | nil => rfl
        | cons i tl ih =>
          simp only [List.foldr_cons]
          have hij : j ≠ i.1 := fun he => hjT (he ▸ i.2)
          have hset_i : ∀ (e₀ : LowEnv P k κ) (v : TC.Dat k × TC.Dat k),
              ((envJointSites P k κ).lens i.1).set e₀ v =
                Function.update e₀ i.1 ((slotTagLens P tagPJointLens i.1).option.set (e₀ i.1) v) :=
            fun _ _ => rfl
          rw [hset_i, Function.update_of_ne hij, ih]
      exact (hfold T.attach.toList e₁ p.2).symm
    · rfl

private theorem KsetMid_commute_of_commute {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type} [Fintype κ]
    [DecidableEq κ] (A : Finset (Fin P.L)) (θ : ℝ) {X : CMatrix (MidCfg P k κ)}
    (hX : ∀ j ∈ A, Commute (LtMid P k κ j) X) :
    Commute (KsetMid P k κ A θ) X := by
  have hM : Commute (1 + (θ : ℂ) • ∑ j ∈ A, LtMid P k κ j) X :=
    (Commute.one_left X).add_left ((Commute.sum_left _ _ _ hX).smul_left _)
  exact commute_nonsing_inv hM.symm |>.symm

end LAppDyadicAux

set_option maxHeartbeats 800000 in
theorem ΔMid_commute_tagPProjMid (A J : Finset (Fin P.L)) (θ : ℝ) (j : Fin P.L) :
    Commute (ΔMid P k κ A J θ) (tagPProjMid P k κ j) := by
  have hL : ∀ i, Commute (LtMid P k κ i) (tagPProjMid P k κ j) := fun i =>
    ((midTagProjData P k κ).tagP_commute_tagP i j).mul_left
      (commute_bellAt_of_commute_op1 (midRegs P k κ)
        (fun a M => ((midTagProjData P k κ).tagP_commute_op1 j a M))
        (by intro h; cases h)).symm
  exact (LAppDyadicAux.KsetMid_commute_of_commute P A θ fun i _ => hL i).sub_left
    (LAppDyadicAux.KsetMid_commute_of_commute P (A ∪ J) θ fun i _ => hL i)

set_option maxHeartbeats 800000 in
theorem ΔMid_commute_op1 (A J : Finset (Fin P.L)) (θ : ℝ) {a : TC.Addr P.L}
    (hr : a ≠ .ref) (hi : ∀ j ∈ A ∪ J, a ≠ Ireg j) (M : CMatrix (TC.Dat k)) :
    Commute (ΔMid P k κ A J θ) ((midRegs P k κ).op1 a M) := by
  have hL : ∀ j ∈ A ∪ J, Commute (LtMid P k κ j) ((midRegs P k κ).op1 a M) := fun j hj =>
    ((midTagProjData P k κ).tagP_commute_op1 j a M).mul_left
      ((midRegs P k κ).op1_op2_commute (a := .ref) (b := Ireg j) (c := a)
        (by intro h; cases h) hr (hi j hj) M _).symm
  exact (LAppDyadicAux.KsetMid_commute_of_commute P A θ fun j hj =>
      hL j (Finset.mem_union_left J hj)).sub_left
    (LAppDyadicAux.KsetMid_commute_of_commute P (A ∪ J) θ hL)

theorem ΔMid_commute_midJointSectorProj {A J R : Finset (Fin P.L)}
    (hAR : Disjoint A R) (hJR : Disjoint J R) (θ : ℝ) (a : ℕ) :
    Commute (ΔMid P k κ A J θ) (midJointSectorProj P k κ a R) := by
  have hcomm_K : ∀ (B : Finset (Fin P.L)), Disjoint B R →
      Commute (KsetMid P k κ B θ) (midJointSectorProj P k κ a R) := by
    intro B hBR
    refine LAppDyadicAux.KsetMid_commute_of_commute P B θ fun j hjB => ?_
    have hjR : j ∉ R := Finset.disjoint_left.mp hBR hjB
    have htag : Commute (tagPProjMid P k κ j) (midJointSectorProj P k κ a R) := by
      let diagJ : CMatrix (LowEnv P k κ) :=
        Matrix.diagonal fun e => if isSlotTagP P j (e j) then (1 : ℂ) else 0
      have hN_comm : Commute ((envJointSites P k κ).Nsym false (a + 1) R) diagJ := by
        change _ * _ = _ * _
        ext e₁ e₂
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
        by_cases h0 : (envJointSites P k κ).Nsym false (a + 1) R e₁ e₂ = 0
        · simp [h0]
        · rw [LAppDyadicAux.envJointSites_Nsym_pres P hjR a e₁ e₂ h0, mul_comm]
      have hsec_comm : Commute diagJ ((envJointSites P k κ).sectorProj false a R) := by
        rw [SiteFamily.sectorProj_def]
        have hnull := (envJointSites P k κ).Nsym_isHermitian false (a + 1) R
        exact (LAppDyadicAux.nullProj_mul_eq_of_mul_eq hnull hnull hN_comm.eq).symm
      have htag_eq : tagPProjMid P k κ j =
          (1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ ((1 : CMatrix (LC.Ref k)) ⊗ₖ diagJ) := by
        ext u₁ u₂; by_cases h : u₁ = u₂
        · subst h; simp [tagPProjMid, tagPProjEnv, diagJ]
        · by_cases h1 : u₁.1 = u₂.1
          · by_cases h2 : u₁.2.1 = u₂.2.1
            · have h3 : u₁.2.2 ≠ u₂.2.2 := fun h3 => h (Prod.ext h1 (Prod.ext h2 h3))
              have hu2 : u₁.2 ≠ u₂.2 := fun hc => h3 (congrArg Prod.snd hc)
              simp only [tagPProjMid, tagPProjEnv, diagJ, Matrix.kroneckerMap_apply,
                Matrix.one_apply, Matrix.diagonal_apply, if_pos h1, if_pos h2, if_neg h3,
                if_neg hu2, mul_zero]
            · have hu2 : u₁.2 ≠ u₂.2 := fun hc => h2 (congrArg Prod.fst hc)
              simp only [tagPProjMid, tagPProjEnv, diagJ, Matrix.kroneckerMap_apply,
                Matrix.one_apply, Matrix.diagonal_apply, if_pos h1, if_neg h2, if_neg hu2,
                mul_zero, zero_mul]
          · simp [tagPProjMid, tagPProjEnv, diagJ, h1]
      change tagPProjMid P k κ j * midJointSectorProj P k κ a R =
        midJointSectorProj P k κ a R * tagPProjMid P k κ j
      rw [htag_eq, midJointSectorProj]
      simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, hsec_comm.eq]
    have hbell : Commute ((midRegs P k κ).bellAt .ref (Ireg j)) (midJointSectorProj P k κ a R) := by
      have hcomm_op1_ref : ∀ M,
          Commute (midJointSectorProj P k κ a R) ((midRegs P k κ).op1 .ref M) := by
        intro M
        change midJointSectorProj P k κ a R * (midRegs P k κ).op1 .ref M = _
        rw [midRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h),
          TC.Regs.refEnv_op1_ref, midJointSectorProj]
        simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      have hcomm_op1_j : ∀ M,
          Commute (midJointSectorProj P k κ a R) ((midRegs P k κ).op1 (Ireg j) M) := by
        intro M
        have hN_comm : Commute ((envJointSites P k κ).Nsym false (a + 1) R)
            ((TC.Lens.pi j (TC.HasData.inField (k := k)).option).op M) := by
          rw [SiteFamily.Nsym_def]
          refine Commute.sum_left _ _ _ fun T hT => ?_
          have hjT : j ∉ T := fun h => hjR ((Finset.mem_powersetCard.mp hT).1 h)
          have h1 : ∀ i ∈ T, ((envJointSites P k κ).lens i).Indep
              (TC.Lens.pi j (TC.HasData.inField (k := k)).option) := fun i hi =>
            TC.Lens.indep_pi_of_ne (show i ≠ j from fun he => hjT (by rw [← he]; exact hi)) _ _
          have hfold_indep : ((envJointSites P k κ).lensOn T).Indep
              (TC.Lens.pi j (TC.HasData.inField (k := k)).option) := by
            have hget_set : ∀ (e : LowEnv P k κ) (v : TC.Dat k),
                ((envJointSites P k κ).lensOn T).get
                  ((TC.Lens.pi j (TC.HasData.inField (k := k)).option).set e v) =
                ((envJointSites P k κ).lensOn T).get e := fun e v => by
              have hcomp : ∀ i : T, ((envJointSites P k κ).lens i.1).get
                    ((TC.Lens.pi j (TC.HasData.inField (k := k)).option).set e v) =
                  ((envJointSites P k κ).lens i.1).get e := fun i =>
                (h1 i.1 i.2).get_left_set_right e v
              simp only [SiteFamily.lensOn]
              have hiff : (∀ i : T, (((envJointSites P k κ).lens i.1).get
                    ((TC.Lens.pi j (TC.HasData.inField (k := k)).option).set e v)).isSome) ↔
                  (∀ i : T, (((envJointSites P k κ).lens i.1).get e).isSome) :=
                forall_congr' fun i => by rw [hcomp i]
              by_cases hc : ∀ i : T, (((envJointSites P k κ).lens i.1).get e).isSome
              · rw [dif_pos (hiff.mpr hc), dif_pos hc]
                congr 1; funext i; simp only [hcomp i]
              · rw [dif_neg (mt hiff.mp hc), dif_neg hc]
            have hset_get : ∀ (e : LowEnv P k κ) (g : T → TC.Dat k × TC.Dat k),
                (TC.Lens.pi j (TC.HasData.inField (k := k)).option).get
                  (((envJointSites P k κ).lensOn T).set e g) =
                (TC.Lens.pi j (TC.HasData.inField (k := k)).option).get e := fun e g => by
              simp only [SiteFamily.lensOn, SiteFamily.writeOn]
              split_ifs
              · have hf : ∀ (l : List T) (e' : LowEnv P k κ),
                    (TC.Lens.pi j (TC.HasData.inField (k := k)).option).get
                      (l.foldr (fun (i : T) e'' => ((envJointSites P k κ).lens i).set e'' (g i)) e') =
                    (TC.Lens.pi j (TC.HasData.inField (k := k)).option).get e' := by
                  intro l e'
                  induction l with
                  | nil => rfl
                  | cons i tl ih =>
                    simp only [List.foldr_cons]
                    exact ((h1 i.1 i.2).get_right_set_left _ _).trans ih
                exact hf T.attach.toList e
              · rfl
            have hset_set : ∀ (e : LowEnv P k κ) (g : T → TC.Dat k × TC.Dat k) (v : TC.Dat k),
                ((envJointSites P k κ).lensOn T).set
                  ((TC.Lens.pi j (TC.HasData.inField (k := k)).option).set e v) g =
                (TC.Lens.pi j (TC.HasData.inField (k := k)).option).set
                  (((envJointSites P k κ).lensOn T).set e g) v := fun e g v => by
              simp only [SiteFamily.lensOn, SiteFamily.writeOn]
              have hcond : (∀ i : T, (((envJointSites P k κ).lens i).get
                    ((TC.Lens.pi j (TC.HasData.inField (k := k)).option).set e v)).isSome = true) ↔
                  (∀ i : T, (((envJointSites P k κ).lens i).get e).isSome = true) :=
                forall_congr' fun i => by rw [(h1 i.1 i.2).get_left_set_right e v]
              by_cases hc : ∀ i : T, (((envJointSites P k κ).lens i).get e).isSome = true
              · rw [if_pos (hcond.mpr hc), if_pos hc]
                have hf : ∀ (l : List T) (e' : LowEnv P k κ),
                    l.foldr (fun (i : T) e'' => ((envJointSites P k κ).lens i).set e'' (g i))
                      ((TC.Lens.pi j (TC.HasData.inField (k := k)).option).set e' v) =
                    (TC.Lens.pi j (TC.HasData.inField (k := k)).option).set
                      (l.foldr (fun (i : T) e'' => ((envJointSites P k κ).lens i).set e'' (g i)) e') v := by
                  intro l e'
                  induction l with
                  | nil => rfl
                  | cons i tl ih =>
                    simp only [List.foldr_cons, ih, (h1 i.1 i.2).set_comm]
                exact hf T.attach.toList e
              · rw [if_neg (mt hcond.mp hc), if_neg hc]
            exact ⟨hget_set, hset_get, hset_set⟩
          exact TC.Lens.op_commute ((envJointSites P k κ).lensOn_lawful T)
            ((TC.HasData.inField_lawful (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.pi j)
            hfold_indep _ _
        have hsec_comm : Commute ((envJointSites P k κ).sectorProj false a R)
            ((TC.Lens.pi j (TC.HasData.inField (k := k)).option).op M) := by
          rw [SiteFamily.sectorProj_def]
          have hnull := (envJointSites P k κ).Nsym_isHermitian false (a + 1) R
          exact LAppDyadicAux.nullProj_mul_eq_of_mul_eq hnull hnull hN_comm.eq
        change midJointSectorProj P k κ a R * (midRegs P k κ).op1 (Ireg j) M = _
        rw [midRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h), midJointSectorProj]
        have hop : (TC.Regs.refEnv (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (refDataLens k)
            (refDataLens_lawful k)).op1 (Ireg j) M =
            (1 : CMatrix (LC.Ref k)) ⊗ₖ (TC.Lens.pi j (TC.HasData.inField (k := k)).option).op M :=
          TC.Lens.op_snd _ _
        rw [hop]
        simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, hsec_comm.eq]
      exact (LAppDyadicAux.commute_op2_of_commute_op1_pair (midRegs P k κ)
        (by intro h; cases h) hcomm_op1_ref hcomm_op1_j (LC.bellProj (TC.Dat k))).symm
    exact htag.mul_left hbell
  exact (hcomm_K A hAR).sub_left (hcomm_K (A ∪ J) (Finset.disjoint_union_left.mpr ⟨hAR, hJR⟩))

/-- `midTagProjData` with `tagP` and `tagC` swapped, so the `weightRAt`/`weightEAt` lemmas of
`LAppWeightsDefA` apply directly to `P`-tagged outward resolvents on `.ref`. -/
def midTagProjDataSwap (k : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] :
    TagProjData (midRegs P k κ) where
  tagP := (midTagProjData P k κ).tagC
  tagC := (midTagProjData P k κ).tagP
  tagP_isHermitian := (midTagProjData P k κ).tagC_isHermitian
  tagC_isHermitian := (midTagProjData P k κ).tagP_isHermitian
  tagP_mul_self := (midTagProjData P k κ).tagC_mul_self
  tagC_mul_self := (midTagProjData P k κ).tagP_mul_self
  tagP_commute_tagP := (midTagProjData P k κ).tagC_commute_tagC
  tagC_commute_tagC := (midTagProjData P k κ).tagP_commute_tagP
  tagP_commute_tagC s t := ((midTagProjData P k κ).tagP_commute_tagC t s).symm
  tagP_commute_op1 := (midTagProjData P k κ).tagC_commute_op1
  tagC_commute_op1 := (midTagProjData P k κ).tagP_commute_op1
  tagP_mul_slotIn_one := (midTagProjData P k κ).tagC_mul_slotIn_one
  tagP_mul_slotOut_one := (midTagProjData P k κ).tagC_mul_slotOut_one
  tagC_mul_slotIn_one := (midTagProjData P k κ).tagP_mul_slotIn_one
  tagC_mul_slotOut_one := (midTagProjData P k κ).tagP_mul_slotOut_one

namespace LAppDyadicAux

private theorem proj_mul_le_of_commute {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {Q X : CMatrix Ω} (hQH : Q.IsHermitian) (hQI : Q * Q = Q) (hX : X.PosSemidef)
    (hcomm : Commute Q X) : Q * X ≤ X := by
  have h1 : Q * X = Qᴴ * X * Q := by
    rw [hQH.eq, Matrix.mul_assoc, hcomm.symm.eq, ← Matrix.mul_assoc, hQI]
  have h2 : (1 - Q) * X = (1 - Q)ᴴ * X * (1 - Q) := by
    have h1Q_H : (1 - Q).IsHermitian := Matrix.isHermitian_one.sub hQH
    have h1Q_I : (1 - Q) * (1 - Q) = 1 - Q := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, hQI]
      abel
    have hc : Commute (1 - Q) X := (Commute.one_left X).sub_left hcomm
    rw [h1Q_H.eq, Matrix.mul_assoc, hc.symm.eq, ← Matrix.mul_assoc, h1Q_I]
  rw [Matrix.le_iff]
  have heq : X - Q * X = (1 - Q) * X := by rw [Matrix.sub_mul, Matrix.one_mul]
  rw [heq, h2]
  exact hX.conjTranspose_mul_mul_same (1 - Q)

private theorem tagBlockProj_commute_bellAt' {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) (hT : TagProjData ℛ) (A U : Finset (Fin L))
    {a b : TC.Addr L} (hab : a ≠ b) :
    Commute (tagBlockProj hT.tagC hT.tagC_commute_tagC A U) (ℛ.bellAt a b) :=
  (tagBlockProj_commute hT.tagC hT.tagC_commute_tagC A U fun i _ =>
    (commute_bellAt_of_commute_op1 ℛ (hT.tagC_commute_op1 i) hab).symm).symm

private theorem commute_ptAt_of_commute' {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {X : CMatrix Ω} {a : TC.Addr L} {K : CMatrix Ω}
    (hX : ∀ M, Commute X (ℛ.op1 a M)) (hXK : Commute X K) :
    Commute X (ℛ.ptAt a K) := by
  rw [ℛ.ptAt_apply]
  have hQ : Commute X (1 - ℛ.op1 a 1) := (Commute.one_right X).sub_right (hX 1)
  exact (Commute.sum_right _ _ _ fun v _ => Commute.sum_right _ _ _ fun w _ =>
    ((hX _).mul_right hXK).mul_right (hX _)).add_right
    ((hQ.mul_right hXK).mul_right hQ)

private theorem proj_mul_triple {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P X Y Z : CMatrix Ω} (hPI : P * P = P) (hPX : Commute P X) (hPY : Commute P Y) :
    P * (X * Y * Z) = (P * X) * (P * Y) * (P * Z) := by
  have h1 : P * X * (P * Y) = P * X * Y := by
    rw [Matrix.mul_assoc P X, ← Matrix.mul_assoc X P, hPX.symm.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc P P, hPI]
  symm
  rw [h1, Matrix.mul_assoc (P * X) Y, ← Matrix.mul_assoc Y P, hPY.symm.eq,
    Matrix.mul_assoc P Y, ← Matrix.mul_assoc (P * X) P,
    Matrix.mul_assoc P X P, hPX.symm.eq, ← Matrix.mul_assoc P P X, hPI]
  simp only [Matrix.mul_assoc]

private theorem mul_inv_eq_mul_inv_of_commute {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P A B : CMatrix Ω} (hA : IsUnit A.det) (hB : IsUnit B.det)
    (hPB : Commute P B) (hAB : P * A = P * B) : P * A⁻¹ = P * B⁻¹ := by
  calc P * A⁻¹
      = (B⁻¹ * B) * P * A⁻¹ := by rw [Matrix.nonsing_inv_mul B hB, Matrix.one_mul]
    _ = B⁻¹ * (P * B) * A⁻¹ := by rw [Matrix.mul_assoc B⁻¹, ← hPB.eq]
    _ = B⁻¹ * (P * A) * A⁻¹ := by rw [hAB]
    _ = B⁻¹ * P := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
    _ = P * B⁻¹ := (commute_nonsing_inv hPB).symm.eq

private theorem tagBlockProj_mul_KsetMid_abs {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) (tag : Fin L → CMatrix Ω)
    (htagH : ∀ i, (tag i).IsHermitian) (htagI : ∀ i, tag i * tag i = tag i)
    (htagC : ∀ i j, Commute (tag i) (tag j))
    (htagO : ∀ i a M, Commute (tag i) (ℛ.op1 a M))
    (A U : Finset (Fin L)) (hU : U ⊆ A) {θ : ℝ} (hθ : 0 ≤ θ) :
    tagBlockProj tag htagC A U * (1 + (θ : ℂ) • ∑ j ∈ A, weightL ℛ tag j)⁻¹ =
      tagBlockProj tag htagC A U * bellResolvent ℛ .ref (U.image .slotIn) θ := by
  set P_U := tagBlockProj tag htagC A U
  set M₁ := 1 + (θ : ℂ) • ∑ j ∈ A, weightL ℛ tag j
  set M₂ := 1 + (θ : ℂ) • Ssum ℛ .ref (U.image .slotIn)
  have hrefU : (.ref : TC.Addr L) ∉ U.image .slotIn := by
    intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm; cases hi
  have hM₁_det : IsUnit M₁.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (LC.posDef_one_add_smul
        (Matrix.posSemidef_sum A fun j _ => weightL_posSemidef ℛ tag htagH htagI htagO j) hθ).isUnit
  have hM₂_det : IsUnit M₂.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (LC.posDef_one_add_smul (Ssum_posSemidef ℛ hrefU) hθ).isUnit
  have hPM₂ : Commute P_U M₂ :=
    (Commute.one_right P_U).add_right
      ((Commute.sum_right _ _ _ fun a ha => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        exact (tagBlockProj_commute tag htagC A U fun j _ =>
          (commute_bellAt_of_commute_op1 ℛ (htagO j) (by intro h; cases h)).symm).symm).smul_right _)
  have hsum : P_U * ∑ j ∈ A, weightL ℛ tag j = P_U * Ssum ℛ .ref (U.image .slotIn) := by
    have hS_eq : Ssum ℛ .ref (U.image .slotIn) = ∑ j ∈ U, ℛ.bellAt .ref (.slotIn j) := by
      rw [Ssum, Finset.sum_image (fun x _ y _ h => by cases h; rfl)]
    rw [Matrix.mul_sum, hS_eq, Matrix.mul_sum]
    have hsplit : ∑ j ∈ A, P_U * weightL ℛ tag j =
        ∑ j ∈ U, P_U * weightL ℛ tag j + ∑ j ∈ A \ U, P_U * weightL ℛ tag j := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hU]
    rw [hsplit]
    have hzero : ∑ j ∈ A \ U, P_U * weightL ℛ tag j = 0 :=
      Finset.sum_eq_zero fun j hj => by
        obtain ⟨hjA, hjU⟩ := Finset.mem_sdiff.mp hj
        rw [weightL, ← Matrix.mul_assoc,
          tagBlockProj_mul_tag_of_notMem tag htagI htagC hjA hjU, Matrix.zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j hjU => ?_
    rw [weightL, ← Matrix.mul_assoc, tagBlockProj_mul_tag_of_mem tag htagI htagC (hU hjU) hjU]
  have hAB : P_U * M₁ = P_U * M₂ := by
    simp only [M₁, M₂, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hsum]
  exact mul_inv_eq_mul_inv_of_commute hM₁_det hM₂_det hPM₂ hAB

private theorem tagBlockProj_mul_KsetMid {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type} [Fintype κ]
    [DecidableEq κ] (A : Finset (Fin P.L)) {U : Finset (Fin P.L)} (hU : U ⊆ A)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    let hT := midTagProjDataSwap P k κ
    tagBlockProj hT.tagC hT.tagC_commute_tagC A U * KsetMid P k κ A θ =
      tagBlockProj hT.tagC hT.tagC_commute_tagC A U *
        bellResolvent (midRegs P k κ) .ref (U.image .slotIn) θ :=
  tagBlockProj_mul_KsetMid_abs (midRegs P k κ) (tagPProjMid P k κ)
    (midTagProjData P k κ).tagP_isHermitian (midTagProjData P k κ).tagP_mul_self
    (midTagProjData P k κ).tagP_commute_tagP (midTagProjData P k κ).tagP_commute_op1 A U hU hθ

set_option maxHeartbeats 800000 in
private theorem ptAt_ref_KsetMid_bounds {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type} [Fintype κ]
    [DecidableEq κ] (A : Finset (Fin P.L)) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ (midRegs P k κ).ptAt .ref (KsetMid P k κ A θ) ∧
      (midRegs P k κ).ptAt .ref (KsetMid P k κ A θ) ≤
        ((1 + θ : ℝ) : ℂ) • (1 : CMatrix (MidCfg P k κ)) := by
  set ℛ := midRegs P k κ
  set hT := midTagProjDataSwap P k κ
  have heq : ℛ.ptAt .ref (KsetMid P k κ A θ) =
      ∑ U ∈ A.powerset,
        tagBlockProj hT.tagC hT.tagC_commute_tagC A U *
          transferWeight ℛ .ref (U.image .slotIn) θ := by
    calc ℛ.ptAt .ref (KsetMid P k κ A θ)
        = (∑ U ∈ A.powerset, tagBlockProj hT.tagC hT.tagC_commute_tagC A U) *
            ℛ.ptAt .ref (KsetMid P k κ A θ) := by rw [sum_tagBlockProj, Matrix.one_mul]
      _ = ∑ U ∈ A.powerset, tagBlockProj hT.tagC hT.tagC_commute_tagC A U *
            ℛ.ptAt .ref (KsetMid P k κ A θ) := Matrix.sum_mul _ _ _
      _ = _ := Finset.sum_congr rfl fun U hU => by
          have hM : ∀ M, Commute (tagBlockProj hT.tagC hT.tagC_commute_tagC A U) (ℛ.op1 .ref M) :=
            fun M => (tagBlockProj_commute hT.tagC hT.tagC_commute_tagC A U fun i _ =>
              (hT.tagC_commute_op1 i .ref M).symm).symm
          rw [← ℛ.ptAt_mul_left hM, tagBlockProj_mul_KsetMid P A (Finset.mem_powerset.mp hU) hθ,
            ℛ.ptAt_mul_left hM]
          rfl
  rw [heq]
  have hterm : ∀ U ∈ A.powerset,
      0 ≤ tagBlockProj hT.tagC hT.tagC_commute_tagC A U *
            transferWeight ℛ .ref (U.image .slotIn) θ ∧
      tagBlockProj hT.tagC hT.tagC_commute_tagC A U *
            transferWeight ℛ .ref (U.image .slotIn) θ ≤
        ((1 + θ : ℝ) : ℂ) • tagBlockProj hT.tagC hT.tagC_commute_tagC A U := by
    intro U _
    set P_U := tagBlockProj hT.tagC hT.tagC_commute_tagC A U
    set T := transferWeight ℛ .ref (U.image .slotIn) θ
    have hrefU : (.ref : TC.Addr P.L) ∉ U.image .slotIn := by
      intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm; cases hi
    have hPH : P_U.IsHermitian :=
      tagBlockProj_isHermitian hT.tagC hT.tagC_isHermitian hT.tagC_commute_tagC A U
    have hPI : P_U * P_U = P_U :=
      tagBlockProj_mul_self hT.tagC hT.tagC_mul_self hT.tagC_commute_tagC A U
    have hPT : Commute P_U T := by
      have hM : ∀ M, Commute P_U (ℛ.op1 .ref M) := fun M =>
        (tagBlockProj_commute hT.tagC hT.tagC_commute_tagC A U fun i _ =>
          (hT.tagC_commute_op1 i .ref M).symm).symm
      have hK : Commute P_U (bellResolvent ℛ .ref (U.image .slotIn) θ) :=
        commute_nonsing_inv ((Commute.one_right P_U).add_right
          ((Commute.sum_right _ _ _ fun a ha => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
            exact tagBlockProj_commute_bellAt' ℛ hT A U (by intro h; cases h)).smul_right _))
      change P_U * ℛ.ptAt .ref _ = ℛ.ptAt .ref _ * P_U
      rw [← ℛ.ptAt_mul_left hM, ← ℛ.ptAt_mul_right hM, hK.eq]
    have hb := transfer_bounds ℛ hθ hrefU
    have hPT_eq : P_U * T = P_Uᴴ * T * P_U := by
      rw [hPH.eq, Matrix.mul_assoc, hPT.symm.eq, ← Matrix.mul_assoc, hPI]
    refine ⟨?_, ?_⟩
    · rw [hPT_eq, Matrix.nonneg_iff_posSemidef]
      exact (Matrix.nonneg_iff_posSemidef.mp hb.1).conjTranspose_mul_mul_same P_U
    · have h := TC.conjTranspose_mul_mul_le hb.2 P_U
      rwa [← hPT_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPH.eq, hPI] at h
  constructor
  · exact Finset.sum_nonneg fun U hU => (hterm U hU).1
  · calc ∑ U ∈ A.powerset, tagBlockProj hT.tagC hT.tagC_commute_tagC A U *
            transferWeight ℛ .ref (U.image .slotIn) θ
        ≤ ∑ U ∈ A.powerset, ((1 + θ : ℝ) : ℂ) • tagBlockProj hT.tagC hT.tagC_commute_tagC A U :=
          Finset.sum_le_sum fun U hU => (hterm U hU).2
      _ = ((1 + θ : ℝ) : ℂ) • (1 : CMatrix (MidCfg P k κ)) := by
          rw [← Finset.smul_sum, sum_tagBlockProj]

set_option maxHeartbeats 800000 in
private theorem avAt_ref_K_L_K_le {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type} [Fintype κ]
    [DecidableEq κ] (A : Finset (Fin P.L)) {j : Fin P.L} (hjA : j ∉ A) {θ : ℝ} (hθ : 0 ≤ θ) :
    (midRegs P k κ).avAt .ref (KsetMid P k κ A θ * LtMid P k κ j * KsetMid P k κ A θ) ≤
      (((1 + θ) ^ 2 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (MidCfg P k κ)) := by
  set ℛ := midRegs P k κ
  set hT := midTagProjDataSwap P k κ
  have hterm : ∀ U ∈ A.powerset,
      ℛ.avAt .ref (tagBlockProj hT.tagC hT.tagC_commute_tagC A U *
          (KsetMid P k κ A θ * LtMid P k κ j * KsetMid P k κ A θ)) ≤
        (((1 + θ) ^ 2 / (4 : ℝ) ^ k : ℝ) : ℂ) • tagBlockProj hT.tagC hT.tagC_commute_tagC A U := by
    intro U hU
    have hUS : U ⊆ A := Finset.mem_powerset.mp hU
    set P_U := tagBlockProj hT.tagC hT.tagC_commute_tagC A U
    set K_U := bellResolvent ℛ .ref (U.image .slotIn) θ
    set R_U := transferWeight ℛ (Ireg j) (U.image .slotIn) θ
    have hrefU : (.ref : TC.Addr P.L) ∉ U.image .slotIn := by
      intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm; cases hi
    have hjU : Ireg j ∉ U.image .slotIn := by
      intro hm; obtain ⟨i, hiU, hi⟩ := Finset.mem_image.mp hm
      exact hjA (hUS (by cases hi; exact hiU))
    have hPΦ_all : ∀ i : Fin P.L, Commute P_U (ℛ.bellAt .ref (Ireg i)) := fun i =>
      tagBlockProj_commute_bellAt' ℛ hT A U (a := .ref) (b := Ireg i) (by intro h; cases h)
    have hPK : Commute P_U (KsetMid P k κ A θ) :=
      (KsetMid_commute_of_commute P A θ fun i _ =>
        ((tagBlockProj_commute hT.tagC hT.tagC_commute_tagC A U
          (fun l _ => hT.tagC_commute_tagC i l)).symm.mul_right (hPΦ_all i)).symm).symm
    have hPKu : Commute P_U K_U :=
      commute_nonsing_inv ((Commute.one_right P_U).add_right
        ((Commute.sum_right _ _ _ fun a ha => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
          exact hPΦ_all i).smul_right _))
    have hPtag : Commute P_U (tagPProjMid P k κ j) :=
      tagBlockProj_commute hT.tagC hT.tagC_commute_tagC A U (fun i _ => hT.tagC_commute_tagC j i) |>.symm
    have hPΦ : Commute P_U (ℛ.bellAt .ref (Ireg j)) := hPΦ_all j
    have hPI : P_U * P_U = P_U :=
      tagBlockProj_mul_self hT.tagC hT.tagC_mul_self hT.tagC_commute_tagC A U
    have hPH : P_U.IsHermitian :=
      tagBlockProj_isHermitian hT.tagC hT.tagC_isHermitian hT.tagC_commute_tagC A U
    have hPref : ∀ M, Commute P_U (ℛ.op1 .ref M) := fun M =>
      (tagBlockProj_commute hT.tagC hT.tagC_commute_tagC A U fun i _ =>
        (hT.tagC_commute_op1 i .ref M).symm).symm
    have hPj : ∀ M, Commute P_U (ℛ.op1 (Ireg j) M) := fun M =>
      (tagBlockProj_commute hT.tagC hT.tagC_commute_tagC A U fun i _ =>
        (hT.tagC_commute_op1 i (Ireg j) M).symm).symm
    have htagK : Commute (tagPProjMid P k κ j) K_U :=
      commute_nonsing_inv ((Commute.one_right _).add_right
        ((Commute.sum_right _ _ _ fun a ha => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
          exact commute_bellAt_of_commute_op1 ℛ (hT.tagC_commute_op1 j) (by intro h; cases h)).smul_right _))
    have htagR : Commute (tagPProjMid P k κ j) R_U :=
      commute_ptAt_of_commute' ℛ (fun M => hT.tagC_commute_op1 j (Ireg j) M)
        (commute_nonsing_inv ((Commute.one_right _).add_right
          ((Commute.sum_right _ _ _ fun a ha => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
            exact commute_bellAt_of_commute_op1 ℛ (hT.tagC_commute_op1 j)
              (show Ireg j ≠ .slotIn i from fun h => hjA (hUS (by cases h; assumption)))).smul_right _)))
    have hPR : Commute P_U R_U :=
      commute_ptAt_of_commute' ℛ hPj
        (commute_nonsing_inv ((Commute.one_right P_U).add_right
          ((Commute.sum_right _ _ _ fun a ha => by
            obtain ⟨i, hiU, rfl⟩ := Finset.mem_image.mp ha
            exact tagBlockProj_commute_bellAt' ℛ hT A U
              (a := Ireg j) (b := .slotIn i)
              (fun h => hjA (hUS (by cases h; exact hiU)))).smul_right _)))
    have hRref : ∀ M, Commute R_U (ℛ.op1 .ref M) := fun M =>
      (commute_ptAt_of_commute' ℛ (fun A' => ℛ.op1_commute (by intro h; cases h) M A')
        (commute_nonsing_inv ((Commute.one_right _).add_right
          ((Commute.sum_right _ _ _ fun a ha => by
            obtain ⟨i, hiU, rfl⟩ := Finset.mem_image.mp ha
            exact ℛ.op1_op2_commute (a := Ireg j) (b := .slotIn i) (c := .ref)
              (fun h => hjA (hUS (by cases h; exact hiU)))
              (by intro h; cases h) (by intro h; cases h) M _).smul_right _)))).symm
    have hblock : P_U * (KsetMid P k κ A θ * LtMid P k κ j * KsetMid P k κ A θ) =
        (P_U * tagPProjMid P k κ j * R_U) * ℛ.bellAt .ref (Ireg j) * R_U := by
      have hK_eq := tagBlockProj_mul_KsetMid (k := k) (κ := κ) P A hUS hθ
      have hPL : Commute P_U (LtMid P k κ j) := hPtag.mul_right hPΦ
      calc P_U * (KsetMid P k κ A θ * LtMid P k κ j * KsetMid P k κ A θ)
          = (P_U * KsetMid P k κ A θ) * (P_U * LtMid P k κ j) *
              (P_U * KsetMid P k κ A θ) := proj_mul_triple hPI hPK hPL
        _ = (P_U * K_U) * (P_U * LtMid P k κ j) * (P_U * K_U) := by rw [hK_eq]
        _ = P_U * (K_U * LtMid P k κ j * K_U) := (proj_mul_triple hPI hPKu hPL).symm
        _ = P_U * (K_U * (tagPProjMid P k κ j * ℛ.bellAt .ref (Ireg j)) * K_U) := rfl
        _ = P_U * tagPProjMid P k κ j * (K_U * ℛ.bellAt .ref (Ireg j) * K_U) := by
            rw [← Matrix.mul_assoc K_U, htagK.symm.eq]; simp only [Matrix.mul_assoc]
        _ = (P_U * tagPProjMid P k κ j * R_U) * ℛ.bellAt .ref (Ireg j) * R_U := by
            rw [bell_weight_transfer ℛ hθ hrefU hjU (by intro h; cases h)]
            simp only [R_U, Matrix.mul_assoc]
    have hLref : ∀ M, Commute (P_U * tagPProjMid P k κ j * R_U) (ℛ.op1 .ref M) := fun M =>
      ((hPref M).mul_left (hT.tagC_commute_op1 j .ref M)).mul_left (hRref M)
    rw [hblock, ℛ.avAt_mul_right hRref, ℛ.avAt_mul_left hLref,
      ℛ.avAt_bell (by intro h; cases h), ℛ.op2_one (by intro h; cases h),
      (ℛ.op1_commute (by intro h; cases h) 1 1).eq,
      Matrix.mul_smul, Matrix.smul_mul]
    have h4 : (0 : ℂ) ≤ (4 ^ k : ℂ)⁻¹ := by
      rw [show (4 ^ k : ℂ)⁻¹ = (((4 : ℝ) ^ k)⁻¹ : ℝ) by push_cast; rfl]
      exact Complex.zero_le_real.mpr (by positivity)
    have hb := transfer_bounds ℛ hθ hjU
    have hR2 : R_U * R_U ≤ (((1 + θ) ^ 2 : ℝ) : ℂ) • (1 : CMatrix (MidCfg P k κ)) := by
      have h := mul_le_smul_one_of_commute (by linarith) hb.2 hb.1 hb.2 (Commute.refl _)
      rwa [← sq (1 + θ)] at h
    have hmid : P_U * tagPProjMid P k κ j * R_U * (ℛ.op1 (Ireg j) 1 * ℛ.op1 .ref 1) * R_U ≤
        (((1 + θ) ^ 2 : ℝ) : ℂ) • P_U := by
      have hO1_le : ℛ.op1 (Ireg j) (1 : CMatrix (TC.Dat k)) * ℛ.op1 .ref 1 ≤ 1 := by
        have hH1 : (ℛ.op1 (Ireg j) (1 : CMatrix (TC.Dat k))).IsHermitian :=
          ℛ.op1_isHermitian (Ireg j) Matrix.isHermitian_one
        have hI1 : ℛ.op1 (Ireg j) (1 : CMatrix (TC.Dat k)) * ℛ.op1 (Ireg j) 1 = ℛ.op1 (Ireg j) 1 := by
          rw [← ℛ.op1_mul, Matrix.mul_one]
        have hH2 : (ℛ.op1 .ref (1 : CMatrix (TC.Dat k))).IsHermitian :=
          ℛ.op1_isHermitian .ref Matrix.isHermitian_one
        have hI2 : ℛ.op1 .ref (1 : CMatrix (TC.Dat k)) * ℛ.op1 .ref 1 = ℛ.op1 .ref 1 := by
          rw [← ℛ.op1_mul, Matrix.mul_one]
        have hc : Commute (ℛ.op1 (Ireg j) (1 : CMatrix (TC.Dat k))) (ℛ.op1 .ref 1) :=
          ℛ.op1_commute (by intro h; cases h) 1 1
        refine TC.isProj_le_one ?_ ?_
        · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hH2.eq, hH1.eq, hc.eq]
        · calc ℛ.op1 (Ireg j) 1 * ℛ.op1 .ref 1 * (ℛ.op1 (Ireg j) 1 * ℛ.op1 .ref 1)
              = (ℛ.op1 (Ireg j) 1 * ℛ.op1 (Ireg j) 1) * (ℛ.op1 .ref 1 * ℛ.op1 .ref 1) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc (ℛ.op1 .ref 1), hc.symm.eq, Matrix.mul_assoc]
            _ = ℛ.op1 (Ireg j) 1 * ℛ.op1 .ref 1 := by rw [hI1, hI2]
      have hRH : R_U.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hb.1).isHermitian
      have hinner : R_U * (ℛ.op1 (Ireg j) 1 * ℛ.op1 .ref 1) * R_U ≤
          (((1 + θ) ^ 2 : ℝ) : ℂ) • (1 : CMatrix (MidCfg P k κ)) := by
        have h1 := TC.conjTranspose_mul_mul_le hO1_le R_U
        rw [hRH.eq, Matrix.mul_one] at h1
        exact h1.trans hR2
      have htagH : (tagPProjMid P k κ j).IsHermitian := (midTagProjData P k κ).tagP_isHermitian j
      have htagI : tagPProjMid P k κ j * tagPProjMid P k κ j = tagPProjMid P k κ j :=
        (midTagProjData P k κ).tagP_mul_self j
      have hQ_H : (P_U * tagPProjMid P k κ j).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, htagH.eq, hPH.eq, hPtag.eq]
      have hQ_I : (P_U * tagPProjMid P k κ j) * (P_U * tagPProjMid P k κ j) =
          P_U * tagPProjMid P k κ j := by
        calc (P_U * tagPProjMid P k κ j) * (P_U * tagPProjMid P k κ j)
            = (P_U * P_U) * (tagPProjMid P k κ j * tagPProjMid P k κ j) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (tagPProjMid P k κ j), hPtag.symm.eq, Matrix.mul_assoc]
          _ = P_U * tagPProjMid P k κ j := by rw [hPI, htagI]
      have hQ_comm : Commute (P_U * tagPProjMid P k κ j)
          (R_U * (ℛ.op1 (Ireg j) 1 * ℛ.op1 .ref 1) * R_U) :=
        ((hPR.mul_left htagR).mul_right
          (((hPj 1).mul_left (hT.tagC_commute_op1 j (Ireg j) 1)).mul_right
            ((hPref 1).mul_left (hT.tagC_commute_op1 j .ref 1)))).mul_right
          (hPR.mul_left htagR)
      have hconj := TC.conjTranspose_mul_mul_le hinner (P_U * tagPProjMid P k κ j)
      rw [hQ_H.eq, Matrix.mul_assoc (P_U * tagPProjMid P k κ j), hQ_comm.symm.eq,
        ← Matrix.mul_assoc (P_U * tagPProjMid P k κ j), hQ_I,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQ_I] at hconj
      have hconj' : P_U * tagPProjMid P k κ j * R_U * (ℛ.op1 (Ireg j) 1 * ℛ.op1 .ref 1) * R_U ≤
          (((1 + θ) ^ 2 : ℝ) : ℂ) • (P_U * tagPProjMid P k κ j) := by
        simpa only [Matrix.mul_assoc] using hconj
      refine hconj'.trans ?_
      have hle : P_U * tagPProjMid P k κ j ≤ P_U := by
        have := proj_mul_le_of_commute htagH htagI (TC.posSemidef_of_isProj hPH hPI) hPtag.symm
        rwa [hPtag.symm.eq] at this
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hle).smul (Complex.zero_le_real.mpr (by positivity))
    have hsm := (Matrix.le_iff.mp hmid).smul h4
    rw [Matrix.le_iff]
    convert hsm using 1
    rw [smul_sub, smul_smul]
    congr 2
    push_cast; ring
  have hsum : ℛ.avAt .ref (KsetMid P k κ A θ * LtMid P k κ j * KsetMid P k κ A θ) =
      ∑ U ∈ A.powerset,
        ℛ.avAt .ref (tagBlockProj hT.tagC hT.tagC_commute_tagC A U *
          (KsetMid P k κ A θ * LtMid P k κ j * KsetMid P k κ A θ)) := by
    have hlin : ∀ (s : Finset (Finset (Fin P.L))) (f : Finset (Fin P.L) → CMatrix (MidCfg P k κ)),
        ℛ.avAt .ref (∑ U ∈ s, f U) = ∑ U ∈ s, ℛ.avAt .ref (f U) := fun s f => map_sum _ _ _
    rw [← hlin, ← Finset.sum_mul, sum_tagBlockProj, Matrix.one_mul]
  rw [hsum]
  calc ∑ U ∈ A.powerset, ℛ.avAt .ref (tagBlockProj hT.tagC hT.tagC_commute_tagC A U *
          (KsetMid P k κ A θ * LtMid P k κ j * KsetMid P k κ A θ))
      ≤ ∑ U ∈ A.powerset,
          (((1 + θ) ^ 2 / (4 : ℝ) ^ k : ℝ) : ℂ) • tagBlockProj hT.tagC hT.tagC_commute_tagC A U :=
        Finset.sum_le_sum hterm
    _ = (((1 + θ) ^ 2 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (MidCfg P k κ)) := by
        rw [← Finset.smul_sum, sum_tagBlockProj]

end LAppDyadicAux

/-- **`[L19]`(2), diagonal normalized center trace:**
`0 ⪯ av_R ΔMid(A, J, θ) ⪯ (θ (1 + θ)² |J| / N) • 1`. -/
theorem avAt_ref_ΔMid_le {A J : Finset (Fin P.L)} (hAJ : Disjoint A J) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ (midRegs P k κ).avAt .ref (ΔMid P k κ A J θ) ∧
      (midRegs P k κ).avAt .ref (ΔMid P k κ A J θ) ≤
        ((θ * (1 + θ) ^ 2 * (J.card : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) •
          (1 : CMatrix (MidCfg P k κ)) := by
  set ℛ := midRegs P k κ
  have hmono : ∀ {X Y : CMatrix (MidCfg P k κ)}, X ≤ Y → ℛ.avAt .ref X ≤ ℛ.avAt .ref Y := by
    intro X Y hXY
    rw [Matrix.le_iff, ← map_sub]
    exact ℛ.avAt_posSemidef .ref (Matrix.le_iff.mp hXY)
  constructor
  · rw [← map_zero (ℛ.avAt .ref)]
    exact hmono (ΔMid_nonneg P hAJ hθ)
  · calc ℛ.avAt .ref (ΔMid P k κ A J θ)
        ≤ ℛ.avAt .ref ((θ : ℂ) •
            (KsetMid P k κ A θ * (∑ j ∈ J, LtMid P k κ j) * KsetMid P k κ A θ)) :=
          hmono (ΔMid_le P hAJ hθ)
      _ = (θ : ℂ) • ∑ j ∈ J,
            ℛ.avAt .ref (KsetMid P k κ A θ * LtMid P k κ j * KsetMid P k κ A θ) := by
          rw [map_smul, Matrix.mul_sum, Matrix.sum_mul, map_sum]
      _ ≤ (θ : ℂ) • ∑ _j ∈ J,
            (((1 + θ) ^ 2 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (MidCfg P k κ)) := by
          rw [Matrix.le_iff, ← smul_sub]
          refine (Matrix.le_iff.mp (Finset.sum_le_sum fun j hj => ?_)).smul
            (Complex.zero_le_real.mpr hθ)
          exact LAppDyadicAux.avAt_ref_K_L_K_le P A (Finset.disjoint_right.mp hAJ hj) hθ
      _ = ((θ * (1 + θ) ^ 2 * (J.card : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) •
            (1 : CMatrix (MidCfg P k κ)) := by
          rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
          congr 1; push_cast; ring

/-- **`[L19]`(3), partial transpose of `Δ_J` on `R`:**
`‖ΔMid(A, J, θ)^{T_R}‖ ≤ 1 + θ` (from `transfer_bounds` applied to `K(A)` and `K(A ∪ J)`). -/
theorem norm_ptAt_ref_ΔMid_le (A J : Finset (Fin P.L)) {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖(midRegs P k κ).ptAt .ref (ΔMid P k κ A J θ)‖ ≤ 1 + θ := by
  set ℛ := midRegs P k κ
  have h1 := LAppDyadicAux.ptAt_ref_KsetMid_bounds P (k := k) (κ := κ) A hθ
  have h2 := LAppDyadicAux.ptAt_ref_KsetMid_bounds P (k := k) (κ := κ) (A ∪ J) hθ
  have hsub : ℛ.ptAt .ref (ΔMid P k κ A J θ) =
      ℛ.ptAt .ref (KsetMid P k κ A θ) - ℛ.ptAt .ref (KsetMid P k κ (A ∪ J) θ) := by
    rw [ΔMid, map_sub]
  have hH : (ℛ.ptAt .ref (ΔMid P k κ A J θ)).IsHermitian := by
    rw [hsub]
    exact (Matrix.nonneg_iff_posSemidef.mp h1.1).isHermitian.sub
      (Matrix.nonneg_iff_posSemidef.mp h2.1).isHermitian
  have hhi : ℛ.ptAt .ref (ΔMid P k κ A J θ) ≤
      ((1 + θ : ℝ) : ℂ) • (1 : CMatrix (MidCfg P k κ)) := by
    rw [hsub, Matrix.le_iff]
    have heq : ((1 + θ : ℝ) : ℂ) • 1 - (ℛ.ptAt .ref (KsetMid P k κ A θ) -
          ℛ.ptAt .ref (KsetMid P k κ (A ∪ J) θ)) =
        (((1 + θ : ℝ) : ℂ) • 1 - ℛ.ptAt .ref (KsetMid P k κ A θ)) +
          ℛ.ptAt .ref (KsetMid P k κ (A ∪ J) θ) := by abel
    rw [heq]
    exact (Matrix.le_iff.mp h1.2).add (Matrix.nonneg_iff_posSemidef.mp h2.1)
  have hlo : -(((1 + θ : ℝ) : ℂ) • (1 : CMatrix (MidCfg P k κ))) ≤
      ℛ.ptAt .ref (ΔMid P k κ A J θ) := by
    rw [hsub, Matrix.le_iff]
    have heq : (ℛ.ptAt .ref (KsetMid P k κ A θ) - ℛ.ptAt .ref (KsetMid P k κ (A ∪ J) θ)) -
          -(((1 + θ : ℝ) : ℂ) • 1) =
        ℛ.ptAt .ref (KsetMid P k κ A θ) +
          (((1 + θ : ℝ) : ℂ) • 1 - ℛ.ptAt .ref (KsetMid P k κ (A ∪ J) θ)) := by abel
    rw [heq]
    exact (Matrix.nonneg_iff_posSemidef.mp h1.1).add (Matrix.le_iff.mp h2.2)
  exact TC.norm_le_of_le_le hH (by linarith) hlo hhi

end Decreases

/-! ### Right-sibling insertion matrix `braPairVec` and one-hole sector projection -/

section RightSibling

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

variable (k κ) in
/-- Stacked Bell-bra map `(braPair t)_{t ∈ R}` from `MidCfg` to `RestCfg × R` (the adjoint `V†`
of the right-sibling Bell insertion `V` in `eq:dyadic`). -/
def braPairVec (R : Finset (Fin P.L)) : Matrix (RestCfg P k κ × R) (MidCfg P k κ) ℂ :=
  Matrix.of fun p ω' => braPair P k κ p.2.1 p.1 ω'

variable (k κ) in
/-- The one-hole joint-outward sector projection `G` on `RestCfg × R` (block diagonal over
`t : R`, projecting the remaining sites `R.erase t` onto first row `≤ a`). -/
def restJointHoleProj (R : Finset (Fin P.L)) (a : ℕ) : CMatrix (RestCfg P k κ × R) :=
  Matrix.blockDiagonal fun t : R =>
    (1 : CMatrix (Fin 2 × P.Junk)) ⊗ₖ
      ((1 : CMatrix (Fin 2 × Fin 2)) ⊗ₖ
        (envJointSites P k κ).sectorProj false a (R.erase t.1))

theorem restJointHoleProj_isHermitian (R : Finset (Fin P.L)) (a : ℕ) :
    (restJointHoleProj P k κ R a).IsHermitian := by
  ext ⟨ω₁, t₁⟩ ⟨ω₂, t₂⟩
  simp only [Matrix.conjTranspose_apply, restJointHoleProj, Matrix.blockDiagonal_apply]
  by_cases ht : t₂ = t₁
  · subst ht
    simp only [↓reduceIte]
    have hH : ((1 : CMatrix (Fin 2 × P.Junk)) ⊗ₖ
        ((1 : CMatrix (Fin 2 × Fin 2)) ⊗ₖ
          (envJointSites P k κ).sectorProj false a (R.erase t₂.1))).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, Matrix.conjTranspose_one,
        ((envJointSites P k κ).sectorProj_isHermitian false a (R.erase t₂.1)).eq]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq ω₁) ω₂
  · have ht' : t₁ ≠ t₂ := Ne.symm ht
    simp [ht, ht']

theorem restJointHoleProj_mul_self (R : Finset (Fin P.L)) (a : ℕ) :
    restJointHoleProj P k κ R a * restJointHoleProj P k κ R a = restJointHoleProj P k κ R a := by
  rw [restJointHoleProj, ← Matrix.blockDiagonal_mul]
  congr 1; funext t
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, SiteFamily.sectorProj_mul_self]

theorem norm_restJointHoleProj_le (R : Finset (Fin P.L)) (a : ℕ) :
    ‖restJointHoleProj P k κ R a‖ ≤ 1 := by
  have hH := restJointHoleProj_isHermitian P (k := k) (κ := κ) R a
  have hI := restJointHoleProj_mul_self P (k := k) (κ := κ) R a
  exact (TC.norm_le_norm_of_nonneg_of_le (TC.posSemidef_of_isProj hH hI).nonneg
    (TC.isProj_le_one hH hI)).trans TC.norm_one_le

/-- Deletion keeps sectors (`weights.tex` line 195): `V† G_full = G V† G_full`. -/
theorem braPairVec_mul_midJointSectorProj (R : Finset (Fin P.L)) (a : ℕ) :
    braPairVec P k κ R * midJointSectorProj P k κ a R =
      restJointHoleProj P k κ R a * braPairVec P k κ R * midJointSectorProj P k κ a R := by
  have hbra_comm : ∀ (t : Fin P.L),
      braPair P k κ t * midJointSectorProj P k κ a (R.erase t) =
        ((1 : CMatrix (Fin 2 × P.Junk)) ⊗ₖ
          ((1 : CMatrix (Fin 2 × Fin 2)) ⊗ₖ (envJointSites P k κ).sectorProj false a (R.erase t))) *
        braPair P k κ t := by
    intro t
    have ht_not : t ∉ R.erase t := Finset.notMem_erase t R
    have hN_inter : ∀ (T : Finset (Fin P.L)), t ∉ T →
        braPair P k κ t *
          ((1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ
            ((1 : CMatrix (LC.Ref k)) ⊗ₖ (envJointSites P k κ).symProjAt false T)) =
        ((1 : CMatrix (Fin 2 × P.Junk)) ⊗ₖ
          ((1 : CMatrix (Fin 2 × Fin 2)) ⊗ₖ (envJointSites P k κ).symProjAt false T)) *
        braPair P k κ t := by
      intro T htT
      ext ω'' ω'
      set L := (envJointSites P k κ).lensOn T
      have hget_eq : ∀ (e e' : LowEnv P k κ), Function.update e t none = e' →
          L.get e' = L.get e := fun e e' hupd => by
        have hcomp : ∀ i : T, ((envJointSites P k κ).lens i.1).get e' =
            ((envJointSites P k κ).lens i.1).get e := fun i => by
          have hi : i.1 ≠ t := fun h => htT (h ▸ i.2)
          change (slotTagLens P tagPJointLens i.1).option.get (e' i.1) =
            (slotTagLens P tagPJointLens i.1).option.get (e i.1)
          rw [← hupd, Function.update_of_ne hi]
        simp only [L, SiteFamily.lensOn]
        have hiff : (∀ i : T, (((envJointSites P k κ).lens i.1).get e').isSome) ↔
            (∀ i : T, (((envJointSites P k κ).lens i.1).get e).isSome) :=
          forall_congr' fun i => by rw [hcomp i]
        by_cases hc : ∀ i : T, (((envJointSites P k κ).lens i.1).get e).isSome
        · rw [dif_pos (hiff.mpr hc), dif_pos hc]
          congr 1; funext i; simp only [hcomp i]
        · rw [dif_neg (mt hiff.mp hc), dif_neg hc]
      have hset_eq : ∀ (e e' : LowEnv P k κ) (g : T → TC.Dat k × TC.Dat k),
          Function.update e t none = e' → e' t = none →
          Function.update (L.set e g) t none = L.set e' g ∧ (L.set e g) t = e t := by
        intro e e' g hupd ht0
        have hcond : (∀ i : T, (((envJointSites P k κ).lens i.1).get e).isSome = true) ↔
            (∀ i : T, (((envJointSites P k κ).lens i.1).get e').isSome = true) :=
          forall_congr' fun i => by
            have hi : i.1 ≠ t := fun h => htT (h ▸ i.2)
            have hcomp : ((envJointSites P k κ).lens i.1).get e' =
                ((envJointSites P k κ).lens i.1).get e := by
              change (slotTagLens P tagPJointLens i.1).option.get (e' i.1) =
                (slotTagLens P tagPJointLens i.1).option.get (e i.1)
              rw [← hupd, Function.update_of_ne hi]
            rw [hcomp]
        simp only [L, SiteFamily.lensOn, SiteFamily.writeOn]
        by_cases hc : ∀ i : T, (((envJointSites P k κ).lens i.1).get e).isSome = true
        · rw [if_pos hc, if_pos (hcond.mp hc)]
          have hf : ∀ (l : List T) (a b : LowEnv P k κ),
              Function.update a t none = b → b t = none →
              Function.update (l.foldr (fun (i : T) e₀ => ((envJointSites P k κ).lens i.1).set e₀ (g i)) a)
                  t none =
                l.foldr (fun (i : T) e₀ => ((envJointSites P k κ).lens i.1).set e₀ (g i)) b ∧
              (l.foldr (fun (i : T) e₀ => ((envJointSites P k κ).lens i.1).set e₀ (g i)) a) t = a t := by
            intro l a b hab hbt
            induction l with
            | nil => exact ⟨hab, rfl⟩
            | cons i tl ih =>
              have hi : i.1 ≠ t := fun h => htT (h ▸ i.2)
              have hset_i : ∀ (e₀ : LowEnv P k κ),
                  ((envJointSites P k κ).lens i.1).set e₀ (g i) =
                    Function.update e₀ i.1 ((slotTagLens P tagPJointLens i.1).option.set (e₀ i.1) (g i)) :=
                fun _ => rfl
              simp only [List.foldr_cons, hset_i]
              constructor
              · funext s
                by_cases hst : s = t
                · rw [hst, Function.update_self, Function.update_of_ne hi.symm]
                  have := congrFun ih.1 t
                  simpa using this
                · rw [Function.update_of_ne hst]
                  by_cases hsi : s = i.1
                  · rw [hsi, Function.update_self, Function.update_self]
                    have := congrFun ih.1 i.1
                    rw [Function.update_of_ne hi] at this
                    rw [this]
                  · rw [Function.update_of_ne hsi, Function.update_of_ne hsi]
                    have := congrFun ih.1 s
                    rwa [Function.update_of_ne hst] at this
              · rw [Function.update_of_ne hi.symm, ih.2]
          exact hf T.attach.toList e e' hupd ht0
        · rw [if_neg hc, if_neg (mt hcond.mpr hc)]
          exact ⟨hupd, rfl⟩
      have hupd_none_self : ∀ {e : LowEnv P k κ}, e t = none → Function.update e t none = e := by
        intro e he; funext s
        by_cases h : s = t
        · rw [h, Function.update_self, he]
        · rw [Function.update_of_ne h]
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hL_eval : ∑ ω₁ : MidCfg P k κ, braPair P k κ t ω'' ω₁ *
            ((1 : CMatrix _) ⊗ₖ ((1 : CMatrix _) ⊗ₖ (envJointSites P k κ).symProjAt false T)) ω₁ ω' =
          if ω''.1 = ω'.1.2 ∧ ω''.2.1 = (ω'.2.1.1, ω'.2.1.2.2) ∧ ω''.2.2 t = none then
            ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 2 *
              (envJointSites P k κ).symProjAt false T
                (Function.update ω''.2.2 t (some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1)))) ω'.2.2
          else 0 := by
        set ω₁₀ : MidCfg P k κ :=
          ((ω'.1.1, ω''.1), ((ω''.2.1.1, (ω'.2.1.2.1, ω''.2.1.2)),
            Function.update ω''.2.2 t (some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1)))))
        rw [Finset.sum_eq_single ω₁₀]
        · simp only [braPair, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ω₁₀]
          by_cases hcond : ω''.1 = ω'.1.2 ∧ ω''.2.1 = (ω'.2.1.1, ω'.2.1.2.2) ∧ ω''.2.2 t = none
          · obtain ⟨h1, h2, h3⟩ := hcond
            have hupd : Function.update (Function.update ω''.2.2 t
                (some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1)))) t none = ω''.2.2 := by
              rw [Function.update_idem, hupd_none_self h3]
            have h11 : (ω'.1.1, ω''.1) = ω'.1 := Prod.ext rfl h1
            have h2' : ω''.2.1.1 = ω'.2.1.1 ∧ ω''.2.1.2 = ω'.2.1.2.2 := by
              rw [h2]; exact ⟨rfl, rfl⟩
            have h21 : (ω''.2.1.1, (ω'.2.1.2.1, ω''.2.1.2)) = ω'.2.1 :=
              Prod.ext h2'.1 (Prod.ext rfl h2'.2)
            simp [h1, h2, h3, hupd]
          · rw [if_neg hcond]
            by_cases h1 : ω''.1 = ω'.1.2
            · by_cases h2 : ω''.2.1 = (ω'.2.1.1, ω'.2.1.2.2)
              · have h3 : ω''.2.2 t ≠ none := fun h3 => hcond ⟨h1, h2, h3⟩
                simp [h3]
              · have h2' : (ω''.2.1.1, (ω'.2.1.2.1, ω''.2.1.2)) ≠ ω'.2.1 := fun he =>
                  h2 (by
                    have ha := congrArg Prod.fst he
                    have hb := congrArg (fun p => p.2.2) he
                    exact Prod.ext ha hb)
                simp [h2']
            · have h1' : (ω'.1.1, ω''.1) ≠ ω'.1 := fun he => h1 (congrArg Prod.snd he)
              simp [h1']
        · intro ω₁ _ hne
          by_cases hb : braPair P k κ t ω'' ω₁ = 0
          · simp [hb]
          · by_cases h1 : ω₁.1 = ω'.1
            · by_cases h2 : ω₁.2.1 = ω'.2.1
              · exfalso; apply hne
                simp only [braPair, Matrix.of_apply, ite_eq_right_iff] at hb
                have hcond : ω''.1 = ω₁.1.2 ∧ ω''.2.1 = (ω₁.2.1.1, ω₁.2.1.2.2) ∧ ω''.2.2 t = none ∧
                    Function.update ω₁.2.2 t none = ω''.2.2 ∧
                    ω₁.2.2 t = some (slotLab P t (.tagP ω₁.2.1.2.1 ω₁.1.1)) := by
                  by_contra hc; exact hb (by simp [hc])
                obtain ⟨h1', h2', _, hupd, hlab⟩ := hcond
                have hf1 : ω₁.1 = (ω'.1.1, ω''.1) := by
                  rw [h1', h1]
                have hf2 : ω₁.2.1 = (ω''.2.1.1, (ω'.2.1.2.1, ω''.2.1.2)) := by
                  rw [h2', ← h2]
                have henv : ω₁.2.2 = Function.update ω''.2.2 t
                    (some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1))) := by
                  funext s
                  by_cases hst : s = t
                  · rw [hst, hlab, h1, h2, Function.update_self]
                  · rw [Function.update_of_ne hst, ← hupd, Function.update_of_ne hst]
                exact Prod.ext hf1 (Prod.ext hf2 henv)
              · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h2]
            · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hR_eval : ∑ ω₁'' : RestCfg P k κ,
            ((1 : CMatrix _) ⊗ₖ ((1 : CMatrix _) ⊗ₖ (envJointSites P k κ).symProjAt false T)) ω'' ω₁'' *
              braPair P k κ t ω₁'' ω' =
          if ω''.1 = ω'.1.2 ∧ ω''.2.1 = (ω'.2.1.1, ω'.2.1.2.2) ∧
              ω'.2.2 t = some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1)) then
            ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 2 *
              (envJointSites P k κ).symProjAt false T ω''.2.2 (Function.update ω'.2.2 t none)
          else 0 := by
        set ω₁''₀ : RestCfg P k κ := (ω''.1, (ω''.2.1, Function.update ω'.2.2 t none))
        rw [Finset.sum_eq_single ω₁''₀]
        · simp only [braPair, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ω₁''₀]
          by_cases hcond : ω''.1 = ω'.1.2 ∧ ω''.2.1 = (ω'.2.1.1, ω'.2.1.2.2) ∧
              ω'.2.2 t = some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1))
          · simp [hcond]; ring
          · rw [if_neg hcond]
            by_cases h1 : ω''.1 = ω'.1.2
            · by_cases h2 : ω''.2.1 = (ω'.2.1.1, ω'.2.1.2.2)
              · have h3 : ω'.2.2 t ≠ some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1)) :=
                  fun h3 => hcond ⟨h1, h2, h3⟩
                simp [h3]
              · simp [h2]
            · simp [h1]
        · intro ω₁'' _ hne
          by_cases h1 : ω''.1 = ω₁''.1
          · by_cases h2 : ω''.2.1 = ω₁''.2.1
            · have hb : braPair P k κ t ω₁'' ω' = 0 := by
                have hnc : ¬ (ω₁''.1 = ω'.1.2 ∧ ω₁''.2.1 = (ω'.2.1.1, ω'.2.1.2.2) ∧
                    ω₁''.2.2 t = none ∧ Function.update ω'.2.2 t none = ω₁''.2.2 ∧
                    ω'.2.2 t = some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1))) := fun hc =>
                  hne (Prod.ext h1.symm (Prod.ext h2.symm hc.2.2.2.1.symm))
                simp only [braPair, Matrix.of_apply, if_neg hnc]
              simp [hb]
            · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h2]
          · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hL_eval, hR_eval]
      by_cases h12 : ω''.1 = ω'.1.2 ∧ ω''.2.1 = (ω'.2.1.1, ω'.2.1.2.2)
      · simp only [h12, true_and]
        have hsym_eq : ∀ (e₁ e₂ : LowEnv P k κ),
            e₁ t = none → e₂ t = some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1)) →
            (envJointSites P k κ).symProjAt false T
              (Function.update e₁ t (some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1)))) e₂ =
            (envJointSites P k κ).symProjAt false T e₁ (Function.update e₂ t none) := by
          intro e₁ e₂ ht1 ht2
          change L.op _ _ _ = L.op _ _ _
          rw [TC.Lens.op_apply, TC.Lens.op_apply]
          have hupd1 : Function.update (Function.update e₁ t
              (some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1)))) t none = e₁ := by
            rw [Function.update_idem, hupd_none_self ht1]
          have hg1 := hget_eq _ e₁ hupd1
          have hg2 := hget_eq e₂ _ rfl
          have hlink : L.link (Function.update e₁ t (some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1)))) e₂ =
              L.link e₁ (Function.update e₂ t none) := by
            simp only [TC.Lens.link, ← hg1, ← hg2]
            cases h1 : L.get e₁ with
            | none => rfl
            | some p₁ =>
              cases h2 : L.get (Function.update e₂ t none) with
              | none => rfl
              | some p₂ =>
                have hs1 := hset_eq _ e₁ p₂ hupd1 ht1
                have hs2 := hset_eq e₂ _ p₂ rfl (by simp)
                show (if L.set (Function.update e₁ t (some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1)))) p₂ = e₂
                  then some (p₁, p₂) else none) =
                  (if L.set e₁ p₂ = Function.update e₂ t none then some (p₁, p₂) else none)
                refine if_congr ?_ rfl rfl
                constructor
                · intro h
                  have := congrArg (fun e => Function.update e t none) h
                  change Function.update
                      (L.set (Function.update e₁ t (some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1)))) p₂) t none =
                    Function.update e₂ t none at this
                  rw [hs1.1] at this; exact this
                · intro h
                  funext s
                  by_cases hst : s = t
                  · subst hst; rw [hs1.2, Function.update_self, ht2]
                  · have := congrFun h s
                    rw [Function.update_of_ne hst, ← hs1.1, Function.update_of_ne hst] at this
                    exact this
          rw [hlink]
        by_cases ht1 : ω''.2.2 t = none
        · by_cases ht2 : ω'.2.2 t = some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1))
          · rw [if_pos ht1, if_pos ht2, hsym_eq _ _ ht1 ht2]
          · rw [if_pos ht1, if_neg ht2]
            have h0 : (envJointSites P k κ).symProjAt false T
                (Function.update ω''.2.2 t (some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1)))) ω'.2.2 = 0 := by
              change L.op _ _ _ = 0
              rw [TC.Lens.op_apply]
              cases hlk : L.link (Function.update ω''.2.2 t
                  (some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1)))) ω'.2.2 with
              | none => rfl
              | some p =>
                exfalso; apply ht2
                have hset := ((TC.Lens.link_eq_some_iff
                  ((envJointSites P k κ).lensOn_lawful T)).mp hlk).2
                have hupd1 : Function.update (Function.update ω''.2.2 t
                    (some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1)))) t none = ω''.2.2 := by
                  rw [Function.update_idem, hupd_none_self ht1]
                have := (hset_eq _ ω''.2.2 p.2 hupd1 ht1).2
                rw [hset, Function.update_self] at this
                exact this
            rw [h0, mul_zero]
        · rw [if_neg ht1]
          by_cases ht2 : ω'.2.2 t = some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1))
          · rw [if_pos ht2]
            have h0 : (envJointSites P k κ).symProjAt false T ω''.2.2 (Function.update ω'.2.2 t none) = 0 := by
              change L.op _ _ _ = 0
              rw [TC.Lens.op_apply]
              cases hlk : L.link ω''.2.2 (Function.update ω'.2.2 t none) with
              | none => rfl
              | some p =>
                exfalso; apply ht1
                have hset := ((TC.Lens.link_eq_some_iff
                  ((envJointSites P k κ).lensOn_lawful T)).mp hlk).2
                have hset_t : (L.set ω''.2.2 p.2) t = ω''.2.2 t := by
                  simp only [L, SiteFamily.lensOn, SiteFamily.writeOn]
                  split_ifs
                  · have hf : ∀ (l : List T) (e₀ : LowEnv P k κ),
                        (l.foldr (fun (i : T) e' => ((envJointSites P k κ).lens i).set e' (p.2 i)) e₀) t =
                          e₀ t := by
                      intro l e₀
                      induction l with
                      | nil => rfl
                      | cons i tl ih =>
                        have hi : i.1 ≠ t := fun h => htT (h ▸ i.2)
                        have hset_i : ∀ (e₀ : LowEnv P k κ),
                            ((envJointSites P k κ).lens i.1).set e₀ (p.2 i) =
                              Function.update e₀ i.1
                                ((slotTagLens P tagPJointLens i.1).option.set (e₀ i.1) (p.2 i)) :=
                          fun _ => rfl
                        simp only [List.foldr_cons, hset_i]
                        rw [Function.update_of_ne hi.symm, ih]
                    exact hf T.attach.toList ω''.2.2
                  · rfl
                rw [hset, Function.update_self] at hset_t
                exact hset_t.symm
            rw [h0, mul_zero]
          · rw [if_neg ht2]
      · rw [if_neg (fun h => h12 ⟨h.1, h.2.1⟩), if_neg (fun h => h12 ⟨h.1, h.2.1⟩)]
    have hN_inter : braPair P k κ t *
        ((1 : CMatrix _) ⊗ₖ ((1 : CMatrix _) ⊗ₖ (envJointSites P k κ).Nsym false (a + 1) (R.erase t))) =
      ((1 : CMatrix _) ⊗ₖ ((1 : CMatrix _) ⊗ₖ (envJointSites P k κ).Nsym false (a + 1) (R.erase t))) *
        braPair P k κ t := by
      have hk_sum : ∀ {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
          (s : Finset γ) (f : γ → CMatrix β),
          (1 : CMatrix α) ⊗ₖ (∑ x ∈ s, f x) = ∑ x ∈ s, (1 : CMatrix α) ⊗ₖ f x := fun s f => by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
      rw [SiteFamily.Nsym_def]
      simp_rw [hk_sum]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun T hT =>
        hN_inter T (fun h => ht_not ((Finset.mem_powersetCard.mp hT).1 h))
    have hnull_one_kron : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
        {A : CMatrix β}, A.IsHermitian →
        nullProj ((1 : CMatrix α) ⊗ₖ A) = (1 : CMatrix α) ⊗ₖ nullProj A := by
      intro α β _ _ _ _ A hA
      have h1H : ((1 : CMatrix α) ⊗ₖ A).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hA.eq]
      have hQH : ((1 : CMatrix α) ⊗ₖ nullProj A).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          (nullProj_isHermitian A).eq]
      have hQI : ((1 : CMatrix α) ⊗ₖ nullProj A) * ((1 : CMatrix α) ⊗ₖ nullProj A) =
          (1 : CMatrix α) ⊗ₖ nullProj A := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, nullProj_mul_self]
      have hslice : ∀ (M : CMatrix β) (v : α × β → ℂ) (x : α) (y : β),
          (((1 : CMatrix α) ⊗ₖ M) *ᵥ v) (x, y) = (M *ᵥ fun y' => v (x, y')) y := fun M v x y => by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single x]
        · simp [Matrix.kroneckerMap_apply, Matrix.mulVec, dotProduct]
        · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by
            simp [Matrix.kroneckerMap_apply, hx'.symm]
        · intro hm; exact absurd (Finset.mem_univ x) hm
      have hiff : ∀ v : α × β → ℂ,
          ((1 : CMatrix α) ⊗ₖ nullProj A) *ᵥ v = v ↔ ((1 : CMatrix α) ⊗ₖ A) *ᵥ v = 0 := fun v => by
        constructor
        · intro hv; funext ⟨x, y⟩
          have hx : nullProj A *ᵥ (fun y' => v (x, y')) = fun y' => v (x, y') := funext fun y' => by
            have := congrFun hv (x, y'); rwa [hslice] at this
          rw [hslice, (nullProj_mulVec_eq_self_iff hA _).mp hx]; rfl
        · intro hv; funext ⟨x, y⟩
          have hx : A *ᵥ (fun y' => v (x, y')) = 0 := funext fun y' => by
            have := congrFun hv (x, y'); rwa [hslice] at this
          rw [hslice, (nullProj_mulVec_eq_self_iff hA _).mpr hx]
      have hPQ : ((1 : CMatrix α) ⊗ₖ nullProj A) * nullProj ((1 : CMatrix α) ⊗ₖ A) =
          nullProj ((1 : CMatrix α) ⊗ₖ A) :=
        Matrix.ext_of_mulVec_single fun i => by
          change (((1 : CMatrix α) ⊗ₖ nullProj A) * nullProj ((1 : CMatrix α) ⊗ₖ A)) *ᵥ Pi.single i 1 =
            nullProj ((1 : CMatrix α) ⊗ₖ A) *ᵥ Pi.single i 1
          rw [← Matrix.mulVec_mulVec]
          exact (hiff _).mpr (by rw [Matrix.mulVec_mulVec, mul_nullProj, Matrix.zero_mulVec])
      have hQP : nullProj ((1 : CMatrix α) ⊗ₖ A) * ((1 : CMatrix α) ⊗ₖ nullProj A) =
          (1 : CMatrix α) ⊗ₖ nullProj A :=
        Matrix.ext_of_mulVec_single fun i => by
          change (nullProj ((1 : CMatrix α) ⊗ₖ A) * ((1 : CMatrix α) ⊗ₖ nullProj A)) *ᵥ Pi.single i 1 =
            ((1 : CMatrix α) ⊗ₖ nullProj A) *ᵥ Pi.single i 1
          rw [← Matrix.mulVec_mulVec]
          exact (nullProj_mulVec_eq_self_iff h1H _).mpr
            ((hiff _).mp (by rw [Matrix.mulVec_mulVec, hQI]))
      have hPQ' := congrArg Matrix.conjTranspose hPQ
      rw [Matrix.conjTranspose_mul, (nullProj_isHermitian _).eq, hQH.eq] at hPQ'
      exact hPQ'.symm.trans hQP
    have hNH := (envJointSites P k κ).Nsym_isHermitian false (a + 1) (R.erase t)
    have hNA : ((1 : CMatrix (Fin 2 × P.Junk)) ⊗ₖ
        ((1 : CMatrix (Fin 2 × Fin 2)) ⊗ₖ (envJointSites P k κ).Nsym false (a + 1) (R.erase t))).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, Matrix.conjTranspose_one, hNH.eq]
    have hNB : ((1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ
        ((1 : CMatrix (LC.Ref k)) ⊗ₖ (envJointSites P k κ).Nsym false (a + 1) (R.erase t))).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, Matrix.conjTranspose_one, hNH.eq]
    have hnp := LAppDyadicAux.nullProj_mul_eq_of_mul_eq hNA hNB hN_inter.symm
    have hN1 : (1 : CMatrix (LC.Ref k)) ⊗ₖ (envJointSites P k κ).Nsym false (a + 1) (R.erase t) |>.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hNH.eq]
    have hN2 : (1 : CMatrix (Fin 2 × Fin 2)) ⊗ₖ (envJointSites P k κ).Nsym false (a + 1) (R.erase t) |>.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hNH.eq]
    have h1 := @hnull_one_kron (Fin 2 × P.Junk) _ _ _ _ _ _ hN2
    have h2 := @hnull_one_kron (Fin 2 × Fin 2) _ _ _ _ _ _ hNH
    have h3 := @hnull_one_kron (TC.Dat k × Fin 2 × P.Junk) _ _ _ _ _ _ hN1
    have h4 := @hnull_one_kron (LC.Ref k) _ _ _ _ _ _ hNH
    rw [h1, h2, h3, h4] at hnp
    simpa only [midJointSectorProj, SiteFamily.sectorProj_def] using hnp.symm
  have hmono : ∀ (t : Fin P.L), t ∈ R →
      midJointSectorProj P k κ a (R.erase t) * midJointSectorProj P k κ a R =
        midJointSectorProj P k κ a R := by
    intro t _
    simp only [midJointSectorProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 2
    have hsub := Finset.erase_subset t R
    have hN1 := (envJointSites P k κ).Nsym_isHermitian false (a + 1) (R.erase t)
    have hN2 := (envJointSites P k κ).Nsym_isHermitian false (a + 1) R
    have hNle : (envJointSites P k κ).Nsym false (a + 1) (R.erase t) ≤
        (envJointSites P k κ).Nsym false (a + 1) R := by
      rw [Matrix.le_iff, SiteFamily.Nsym_def, SiteFamily.Nsym_def]
      have hpow : (R.erase t).powersetCard (a + 1) ⊆ R.powersetCard (a + 1) :=
        Finset.powersetCard_mono hsub
      rw [← Finset.sum_sdiff hpow, add_sub_cancel_right]
      exact Matrix.posSemidef_sum _ fun T _ => (envJointSites P k κ).symProjAt_posSemidef false T
    have hN1_psd : ((envJointSites P k κ).Nsym false (a + 1) (R.erase t)).PosSemidef := by
      rw [SiteFamily.Nsym_def]
      exact Matrix.posSemidef_sum _ fun T _ => (envJointSites P k κ).symProjAt_posSemidef false T
    rw [SiteFamily.sectorProj_def, SiteFamily.sectorProj_def]
    refine Matrix.ext_of_mulVec_single fun i => ?_
    set v := nullProj ((envJointSites P k κ).Nsym false (a + 1) R) *ᵥ Pi.single i 1
    rw [← Matrix.mulVec_mulVec]
    refine (nullProj_mulVec_eq_self_iff hN1 v).mpr ?_
    have hv0 : (envJointSites P k κ).Nsym false (a + 1) R *ᵥ v = 0 := by
      dsimp only [v]; rw [Matrix.mulVec_mulVec, mul_nullProj, Matrix.zero_mulVec]
    have hdot0 : star v ⬝ᵥ ((envJointSites P k κ).Nsym false (a + 1) (R.erase t) *ᵥ v) = 0 := by
      have hle := (Matrix.le_iff.mp hNle).dotProduct_mulVec_nonneg v
      have hge := hN1_psd.dotProduct_mulVec_nonneg v
      rw [Matrix.sub_mulVec, dotProduct_sub, hv0, dotProduct_zero, zero_sub, neg_nonneg] at hle
      exact le_antisymm hle hge
    exact (hN1_psd.dotProduct_mulVec_zero_iff v).mp hdot0
  ext ⟨ω'', t⟩ ω'
  simp only [restJointHoleProj, Matrix.mul_apply, Matrix.blockDiagonal_apply, braPairVec,
    Matrix.of_apply]
  have h1 : braPair P k κ t.1 * midJointSectorProj P k κ a R =
      ((1 : CMatrix (Fin 2 × P.Junk)) ⊗ₖ
        ((1 : CMatrix (Fin 2 × Fin 2)) ⊗ₖ (envJointSites P k κ).sectorProj false a (R.erase t.1))) *
      braPair P k κ t.1 * midJointSectorProj P k κ a R := by
    calc braPair P k κ t.1 * midJointSectorProj P k κ a R
        = braPair P k κ t.1 * (midJointSectorProj P k κ a (R.erase t.1) *
            midJointSectorProj P k κ a R) := by rw [hmono t.1 t.2]
      _ = (braPair P k κ t.1 * midJointSectorProj P k κ a (R.erase t.1)) *
            midJointSectorProj P k κ a R := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [hbra_comm t.1]
  change (braPair P k κ t.1 * midJointSectorProj P k κ a R) ω'' ω' = _
  rw [h1, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ω₁ _ => ?_
  congr 1
  rw [Matrix.mul_apply]
  conv_rhs => rw [Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single t]
  · refine Finset.sum_congr rfl fun ω₁'' _ => by simp
  · intro t' _ ht'
    exact Finset.sum_eq_zero fun ω₁'' _ => by simp [ht'.symm]
  · intro h; exact absurd (Finset.mem_univ t) h

theorem normSq_braPairVec_mulVec (R : Finset (Fin P.L)) (x : MidCfg P k κ → ℂ) :
    ∑ p : RestCfg P k κ × R, ‖(braPairVec P k κ R *ᵥ x) p‖ ^ 2 =
      ∑ t ∈ R, ∑ ω'' : RestCfg P k κ, ‖(braPair P k κ t *ᵥ x) ω''‖ ^ 2 := by
  rw [Fintype.sum_prod_type_right, ← Finset.sum_coe_sort R]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun ω'' _ => rfl

end RightSibling

end

end Indefinite.LApp
