import Indefinite.LAppFreedmanA
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Freedman's inequality for finite record processes

Paper: Appendix E (`app:sampling`, `sections/sampling.tex`): the tail bound `eq:freedman` of
`app:counts` (Tropp 2011, Thm. 1.1, scalar case), and its uses for the counts of `app:counts`, the
signed sums (`app:signed`, `eq:signed`) and the reserve (`app:reserve`).
Plan: lower-bound appendix outline E4 and §5.1 (`LAppFreedman`); Tier C outline X3 and the
Part 5.6 row.  The probability layer (record processes, `condExp`, the tower property, Markov) is
the first part `Indefinite.LAppFreedmanA`, imported here; consumers import this module only.

## Setting

`P : Records L Rec` is a law on finite record sequences `r : (i : Fin L) → Rec i`, filtered by
the steps.  A martingale difference sequence is `Δ : Fin L → (records → ℝ)` with `Δ i` adapted at
`i` (`DependsUpTo i (Δ i)`) and `P.condExp i (Δ i) = 0` (conditional mean zero given the records
before `i`).  Its partial sums and predictable quadratic variation are
`S_j = ∑_{i ≤ j} Δ i` and `W_j = ∑_{i ≤ j} E[Δ_i² | before i]`.

## Main statements

* `freedman_exp_bound`: for `Δ i ≤ R` (`R > 0`) and every `θ ≥ 0`,
  `P(∃ j, t ≤ S_j ∧ W_j ≤ σ²) ≤ exp(-θ t + ψ_R(θ) σ²)`, with Bennett's
  `ψ_R(θ) = (e^{θR} - θR - 1)/R²` (`freedmanPsi`);
* `freedman_upper` (one-sided increments) and `freedman_maximal` (`|Δ i| ≤ R`, E4):
  `P(∃ j, t ≤ S_j ∧ W_j ≤ σ²) ≤ exp(-t² / (2(σ² + R t / 3)))`;
* `freedman_two_sided`: the same for `t ≤ |S_j|`, with a factor `2`;
* `freedman_two_sided_of_le`: the variance condition through any proxy `V i ≥ E[Δ_i² | before i]`
  (the "stopped" form: stop when the predictable sum of `V` exceeds the budget `σ²`; used for
  [H9], [H22], [H26]); `freedman_final_of_le`: the same at the final time;
* `freedman_centered`, `freedman_centered_final`: the same for the centred sums of a bounded
  adapted process `f i - E[f i | before i]` with `|f i| ≤ M` (increments `≤ 2M`; [H9], [H11](3));
* `count_le_of_predictable_budget` ([H11](4), FL15): for `[0,1]`-valued adapted `X i`,
  `P(B + t ≤ ∑ X_i ∧ ∑ E[X_i | before i] ≤ B) ≤ exp(-t² / (2(B + t/3)))`.

The section "Prefix formulas" (`prefixMass_eq_sum_update`, `prefixMass_eq_of_marginal`,
`condExp_eq_sum_update`, `condProb_next_eq`) belongs to the record layer of the first part; it is
placed here only to balance the sizes of the two files.

## Proof route (E4)

`FreedmanAux.exp_mul_le_quad` (`e^{θx} ≤ 1 + θx + ψ_R(θ)x²` for `x ≤ R`) gives the one-step bound
`condExp_exp_le`; with the tower property (`expect_mul_condExp`) the process
`exp(θ S_j - ψ_R(θ) W_j)`, stopped at the first `j` of the event, has expectation `≤ 1`; Markov
gives `freedman_exp_bound`; `FreedmanAux.exists_theta` optimises `θ`.
-/

namespace Indefinite.LApp

/-- Bennett's function `ψ_R(θ) = (e^{θR} - θR - 1)/R²`. -/
noncomputable def freedmanPsi (R θ : ℝ) : ℝ :=
  (Real.exp (θ * R) - θ * R - 1) / R ^ 2

theorem freedmanPsi_nonneg (R θ : ℝ) : 0 ≤ freedmanPsi R θ :=
  div_nonneg (by linarith [Real.add_one_le_exp (θ * R)]) (sq_nonneg R)

namespace FreedmanAux

/-- The exponential series without its first two terms. -/
private theorem hasSum_exp_tail (y : ℝ) :
    HasSum (fun n : ℕ => y ^ (n + 2) / ((n + 2).factorial : ℝ)) (Real.exp y - 1 - y) := by
  have h : HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have hs : ∑ i ∈ Finset.range 2, y ^ i / (i.factorial : ℝ) = 1 + y := by
    simp [Finset.sum_range_succ]
  have e : Real.exp y - 1 - y =
      Real.exp y - ∑ i ∈ Finset.range 2, y ^ i / (i.factorial : ℝ) := by
    rw [hs]
    ring
  rw [e]
  exact (hasSum_nat_add_iff' 2).2 h

/-- `e^{su} - 1 - su ≤ s² (e^u - 1 - u)` for `0 ≤ s ≤ 1` and `u ≥ 0` (termwise on the series). -/
private theorem exp_tail_scale {s u : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hu : 0 ≤ u) :
    Real.exp (s * u) - 1 - s * u ≤ s ^ 2 * (Real.exp u - 1 - u) := by
  refine hasSum_le (fun n => ?_) (hasSum_exp_tail (s * u)) ((hasSum_exp_tail u).mul_left (s ^ 2))
  have hf : (0 : ℝ) ≤ u ^ (n + 2) / ((n + 2).factorial : ℝ) :=
    div_nonneg (pow_nonneg hu _) (Nat.cast_nonneg _)
  have h1 : s ^ n ≤ 1 := pow_le_one₀ hs0 hs1
  calc (s * u) ^ (n + 2) / ((n + 2).factorial : ℝ)
      = s ^ n * (s ^ 2 * (u ^ (n + 2) / ((n + 2).factorial : ℝ))) := by ring
    _ ≤ 1 * (s ^ 2 * (u ^ (n + 2) / ((n + 2).factorial : ℝ))) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg s) hf)
    _ = s ^ 2 * (u ^ (n + 2) / ((n + 2).factorial : ℝ)) := one_mul _

/-- `e^y ≤ 1 + y + y²/2` for `y ≤ 0`. -/
private theorem exp_le_quad_of_nonpos {y : ℝ} (hy : y ≤ 0) : Real.exp y ≤ 1 + y + y ^ 2 / 2 := by
  have hd : ∀ z : ℝ, HasDerivAt (fun z : ℝ => 1 + z + z ^ 2 / 2 - Real.exp z)
      (1 + z - Real.exp z) z := by
    intro z
    have h1 := (((hasDerivAt_id' (x := z)).const_add 1).add
      ((hasDerivAt_pow 2 z).div_const 2)).sub (Real.hasDerivAt_exp z)
    convert h1 using 1
    norm_num
  have hanti : Antitone (fun z : ℝ => 1 + z + z ^ 2 / 2 - Real.exp z) :=
    antitone_of_deriv_nonpos (fun z => (hd z).differentiableAt) fun z => by
      rw [(hd z).deriv]
      linarith [Real.add_one_le_exp z]
  have h := hanti hy
  norm_num at h
  linarith

/-- `2 · 3ⁿ ≤ (n + 2)!`. -/
private theorem two_mul_three_pow_le_factorial (n : ℕ) : 2 * 3 ^ n ≤ (n + 2).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, Nat.factorial_succ, pow_succ]
    calc 2 * (3 ^ n * 3) = 3 * (2 * 3 ^ n) := by ring
      _ ≤ (n + 2 + 1) * (n + 2).factorial := Nat.mul_le_mul (by omega) ih

/-- `e^y - 1 - y ≤ (y²/2) (1 - y/3)⁻¹` for `0 ≤ y < 3` (compare with a geometric series). -/
private theorem exp_tail_le_geom {y : ℝ} (hy0 : 0 ≤ y) (hy3 : y < 3) :
    Real.exp y - 1 - y ≤ y ^ 2 / 2 * (1 - y / 3)⁻¹ := by
  have hg := (hasSum_geometric_of_lt_one (div_nonneg hy0 (by norm_num : (0 : ℝ) ≤ 3))
    (by linarith : y / 3 < 1)).mul_left (y ^ 2 / 2)
  refine hasSum_le (fun n => ?_) (hasSum_exp_tail y) hg
  have hf : (2 * 3 ^ n : ℝ) ≤ ((n + 2).factorial : ℝ) := by
    exact_mod_cast two_mul_three_pow_le_factorial n
  have hpos : (0 : ℝ) < 2 * 3 ^ n := by positivity
  calc y ^ (n + 2) / ((n + 2).factorial : ℝ) ≤ y ^ (n + 2) / (2 * 3 ^ n) :=
        div_le_div_of_nonneg_left (pow_nonneg hy0 _) hpos hf
    _ = y ^ 2 / 2 * (y / 3) ^ n := by
        rw [div_pow]
        ring

/-- Bennett's quadratic bound for the exponential: for `θ ≥ 0` and `x ≤ R`,
`e^{θx} ≤ 1 + θx + ψ_R(θ) x²` (the function `y ↦ (e^y - 1 - y)/y²` is nondecreasing). -/
theorem exp_mul_le_quad {R θ x : ℝ} (hR : 0 < R) (hθ : 0 ≤ θ) (hx : x ≤ R) :
    Real.exp (θ * x) ≤ 1 + θ * x + freedmanPsi R θ * x ^ 2 := by
  have hR' : R ≠ 0 := hR.ne'
  rcases le_or_gt x 0 with hx0 | hx0
  · have h1 := exp_le_quad_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hθ hx0)
    have h2 : θ ^ 2 / 2 ≤ freedmanPsi R θ := by
      have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg hθ hR.le)
      unfold freedmanPsi
      rw [le_div_iff₀ (pow_pos hR 2)]
      have e : (θ * R) ^ 2 = θ ^ 2 * R ^ 2 := by ring
      linarith
    have h3 : θ ^ 2 / 2 * x ^ 2 ≤ freedmanPsi R θ * x ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (sq_nonneg x)
    have e : (θ * x) ^ 2 / 2 = θ ^ 2 / 2 * x ^ 2 := by ring
    linarith
  · have hs0 : 0 ≤ x / R := div_nonneg hx0.le hR.le
    have hs1 : x / R ≤ 1 := (div_le_one hR).2 hx
    have h := exp_tail_scale hs0 hs1 (mul_nonneg hθ hR.le)
    have e1 : x / R * (θ * R) = θ * x := by
      calc x / R * (θ * R) = θ * x * (R / R) := by ring
        _ = θ * x := by rw [div_self hR', mul_one]
    have e2 : (x / R) ^ 2 * (Real.exp (θ * R) - 1 - θ * R) = freedmanPsi R θ * x ^ 2 := by
      unfold freedmanPsi
      ring
    rw [e1, e2] at h
    linarith

/-- The choice of `θ` in Freedman's inequality: the Bennett exponent `-θt + ψ_R(θ)σ²` can be
made at most the Bernstein exponent `-t²/(2(σ² + Rt/3))`. -/
theorem exists_theta {R t σ2 : ℝ} (hR : 0 < R) (ht : 0 ≤ t) (hσ : 0 ≤ σ2) :
    ∃ θ, 0 ≤ θ ∧ -(θ * t) + freedmanPsi R θ * σ2 ≤ -(t ^ 2) / (2 * (σ2 + R * t / 3)) := by
  rcases ht.eq_or_lt with rfl | htpos
  · exact ⟨0, le_rfl, by simp [freedmanPsi]⟩
  obtain ⟨D, hD⟩ : ∃ D, D = σ2 + R * t / 3 := ⟨_, rfl⟩
  rw [← hD]
  have hRt : 0 < R * t := mul_pos hR htpos
  have hDpos : 0 < D := by rw [hD]; linarith
  have hDne : D ≠ 0 := hDpos.ne'
  have hRne : R ≠ 0 := hR.ne'
  refine ⟨t / D, div_nonneg ht hDpos.le, ?_⟩
  have hsq : t / D * t = t ^ 2 / D := by ring
  have hneg : -(t ^ 2) / (2 * D) = -(t ^ 2 / (2 * D)) := neg_div _ _
  rcases hσ.eq_or_lt with rfl | hσpos
  · rw [mul_zero, add_zero, hsq, hneg, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) hDpos (by linarith)
  · have hσne : σ2 ≠ 0 := hσpos.ne'
    have hy : t / D * R / 3 = 1 - σ2 / D := by
      have e : t / D * R / 3 = (R * t / 3) / D := by ring
      have hD' : R * t / 3 + σ2 = D := by
        rw [hD]
        ring
      rw [e, eq_sub_iff_add_eq, ← add_div, hD', div_self hDne]
    have h13 : 1 - t / D * R / 3 = σ2 / D := by rw [hy]; ring
    have hy3 : t / D * R < 3 := by
      have : 0 < σ2 / D := div_pos hσpos hDpos
      linarith
    have hb := exp_tail_le_geom (mul_nonneg (div_nonneg ht hDpos.le) hR.le) hy3
    rw [h13, inv_div] at hb
    have hψ : freedmanPsi R (t / D) * σ2 ≤ t ^ 2 / (2 * D) := by
      calc freedmanPsi R (t / D) * σ2
          = (Real.exp (t / D * R) - t / D * R - 1) / R ^ 2 * σ2 := rfl
        _ ≤ (t / D * R) ^ 2 / 2 * (D / σ2) / R ^ 2 * σ2 := by
          refine mul_le_mul_of_nonneg_right ?_ hσpos.le
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg R)
          linarith
        _ = t ^ 2 / (2 * D) := by
          have e : (t / D * R) ^ 2 / 2 * (D / σ2) / R ^ 2 * σ2 =
              t ^ 2 / (2 * D) * ((R / R) ^ 2 * (σ2 / σ2) * (D / D)) := by ring
          rw [e, div_self hRne, div_self hσne, div_self hDne]
          ring
    have e : t / D * t = 2 * (t ^ 2 / (2 * D)) := by ring
    rw [hneg]
    linarith

end FreedmanAux

namespace Records

variable {L : ℕ} {Rec : Fin L → Type*} [∀ i, Fintype (Rec i)] (P : Records L Rec)

/-! ### Prefix formulas

Conditional probabilities computed from prefix states: the record laws of Appendix E are
`P(r) = ‖Π_r 𝒲 v‖²`, and the probability of a prefix is the squared norm of the prefix state
("cancel backwards"; used by `LAppRecord` for `recordLaw_cond`). -/

omit [(i : Fin L) → Fintype (Rec i)] in
/-- A sequence agrees with `update r i x` before step `i + 1` iff it agrees with `r` before
step `i` and its record at step `i` is `x`. -/
private theorem mem_prefixSet_succ_update {i : Fin L} {r r' : (j : Fin L) → Rec j} {x : Rec i} :
    r' ∈ prefixSet ((i : ℕ) + 1) (Function.update r i x) ↔
      r' ∈ prefixSet (i : ℕ) r ∧ r' i = x := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · have hji : j ≠ i := fun e => by rw [e] at hj; exact lt_irrefl _ hj
      rw [h j (by omega), Function.update_of_ne hji]
    · rw [h i (by omega), Function.update_self]
  · rintro ⟨h, hx⟩ j hj
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      exact hx
    · rw [Function.update_of_ne hji]
      have hne : (j : ℕ) ≠ (i : ℕ) := fun e => hji (Fin.ext e)
      exact h j (by omega)

/-- The past of `r` before step `i` is partitioned by the record at step `i`. -/
private theorem sum_indicator_prefixSet_succ_update (i : Fin L) (r r' : (j : Fin L) → Rec j)
    (F : ((j : Fin L) → Rec j) → ℝ) :
    ∑ x : Rec i, (prefixSet ((i : ℕ) + 1) (Function.update r i x)).indicator F r' =
      (prefixSet (i : ℕ) r).indicator F r' := by
  by_cases h : r' ∈ prefixSet (i : ℕ) r
  · rw [Set.indicator_of_mem h, Finset.sum_eq_single (r' i)]
    · exact Set.indicator_of_mem (mem_prefixSet_succ_update.2 ⟨h, rfl⟩) F
    · intro x _ hx
      exact Set.indicator_of_notMem (fun hm => hx (mem_prefixSet_succ_update.1 hm).2.symm) F
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · rw [Set.indicator_of_notMem h]
    exact Finset.sum_eq_zero fun x _ =>
      Set.indicator_of_notMem (fun hm => h (mem_prefixSet_succ_update.1 hm).1) F

/-- Splitting the past of `r` before step `i` by the record at step `i`. -/
theorem prefixMass_eq_sum_update (i : Fin L) (r : (j : Fin L) → Rec j) :
    P.prefixMass i r = ∑ x : Rec i, P.prefixMass ((i : ℕ) + 1) (Function.update r i x) := by
  simp only [prefixMass]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r' _ => (sum_indicator_prefixSet_succ_update i r r' P.mass).symm

/-- Prefix masses are determined by backward marginalisation: if `w L = mass` and summing
`w (i + 1)` over the record of step `i` gives `w i`, then `w k` is the probability of the first
`k` records ("cancel backwards"). -/
theorem prefixMass_eq_of_marginal (w : ℕ → ((j : Fin L) → Rec j) → ℝ)
    (hL : ∀ r, w L r = P.mass r)
    (hstep : ∀ (i : Fin L) (r : (j : Fin L) → Rec j),
      ∑ x : Rec i, w ((i : ℕ) + 1) (Function.update r i x) = w i r)
    {k : ℕ} (hk : k ≤ L) (r : (j : Fin L) → Rec j) : P.prefixMass k r = w k r := by
  have main : ∀ n k, k + n = L → ∀ r, P.prefixMass k r = w k r := by
    intro n
    induction n with
    | zero =>
      intro k hkn r
      have hkL : k = L := by omega
      rw [P.prefixMass_of_le hkL.ge r, ← hL r, hkL]
    | succ n ih =>
      intro k hkn r
      have hkL : k < L := by omega
      have e1 : P.prefixMass k r =
          ∑ x : Rec ⟨k, hkL⟩, P.prefixMass (k + 1) (Function.update r ⟨k, hkL⟩ x) :=
        P.prefixMass_eq_sum_update ⟨k, hkL⟩ r
      have e2 : ∑ x : Rec ⟨k, hkL⟩, w (k + 1) (Function.update r ⟨k, hkL⟩ x) = w k r :=
        hstep ⟨k, hkL⟩ r
      rw [e1, ← e2]
      exact Finset.sum_congr rfl fun x _ => ih (k + 1) (by omega) _
  exact main (L - k) k (by omega) r

/-- For `f` adapted at `i`, the conditional expectation is an average over the record of step `i`
with the prefix masses of length `i + 1` as weights. -/
theorem condExp_eq_sum_update {i : Fin L} {f : ((j : Fin L) → Rec j) → ℝ}
    (hf : DependsUpTo i f) (r : (j : Fin L) → Rec j) :
    P.condExp i f r = (∑ x : Rec i, P.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
      f (Function.update r i x)) / P.prefixMass i r := by
  unfold condExp
  congr 1
  calc ∑ r', (prefixSet (i : ℕ) r).indicator (fun r'' => P.mass r'' * f r'') r'
      = ∑ r', ∑ x : Rec i, (prefixSet ((i : ℕ) + 1) (Function.update r i x)).indicator
          (fun r'' => P.mass r'' * f r'') r' :=
        Finset.sum_congr rfl fun r' _ => (sum_indicator_prefixSet_succ_update i r r' _).symm
    _ = ∑ x : Rec i, ∑ r', (prefixSet ((i : ℕ) + 1) (Function.update r i x)).indicator
          (fun r'' => P.mass r'' * f r'') r' := Finset.sum_comm
    _ = ∑ x : Rec i, P.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
          f (Function.update r i x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [prefixMass, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r' _ => ?_
        by_cases hm : r' ∈ prefixSet ((i : ℕ) + 1) (Function.update r i x)
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm,
            hf r' (Function.update r i x) fun j hj => hm j (by
              have := Fin.le_def.1 hj
              omega)]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_mul]

omit [(i : Fin L) → Fintype (Rec i)] in
/-- The indicator of `{r' | r' i = x}` is adapted at `i`. -/
private theorem dependsUpTo_indicator_eq (i : Fin L) (x : Rec i) :
    DependsUpTo i (({r' | r' i = x} : Set ((j : Fin L) → Rec j)).indicator
      fun _ => (1 : ℝ)) := by
  intro r1 r2 h
  have h1 : r1 i = r2 i := h i le_rfl
  by_cases hx : r1 i = x
  · rw [Set.indicator_of_mem (show r1 ∈ {r' : (j : Fin L) → Rec j | r' i = x} from hx),
      Set.indicator_of_mem
        (show r2 ∈ {r' : (j : Fin L) → Rec j | r' i = x} from h1.symm.trans hx)]
  · rw [Set.indicator_of_notMem (show r1 ∉ {r' : (j : Fin L) → Rec j | r' i = x} from hx),
      Set.indicator_of_notMem (show r2 ∉ {r' : (j : Fin L) → Rec j | r' i = x} from
        fun (h2 : r2 i = x) => hx (h1.trans h2))]

/-- The conditional law of the next record: the ratio of the prefix masses. -/
theorem condProb_next_eq (i : Fin L) (x : Rec i) (r : (j : Fin L) → Rec j) :
    P.condProb i {r' | r' i = x} r =
      P.prefixMass ((i : ℕ) + 1) (Function.update r i x) / P.prefixMass i r := by
  unfold condProb
  rw [P.condExp_eq_sum_update (dependsUpTo_indicator_eq i x) r]
  congr 1
  rw [Finset.sum_eq_single x]
  · rw [Set.indicator_of_mem (show Function.update r i x ∈ {r' : (j : Fin L) → Rec j | r' i = x}
      from Function.update_self i x r), mul_one]
  · intro y _ hy
    rw [Set.indicator_of_notMem (show Function.update r i y ∉
        {r' : (j : Fin L) → Rec j | r' i = x} from
      fun (h : Function.update r i y i = x) => hy ((Function.update_self i y r).symm.trans h)),
      mul_zero]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-! ### Freedman's inequality -/

/-- One step of the exponential supermartingale: for a conditionally centred `Δ ≤ R` and
`θ ≥ 0`, `E[e^{θΔ} | before i] ≤ exp(ψ_R(θ) E[Δ² | before i])`. -/
theorem condExp_exp_le {i : Fin L} {Δ : ((j : Fin L) → Rec j) → ℝ} {R : ℝ} (θ : ℝ)
    {r : (j : Fin L) → Rec j} (hmart : P.condExp i Δ r = 0) (hbd : ∀ r', Δ r' ≤ R)
    (hR : 0 < R) (hθ : 0 ≤ θ) :
    P.condExp i (fun r' => Real.exp (θ * Δ r')) r ≤
      Real.exp (freedmanPsi R θ * P.condExp i (fun r' => Δ r' ^ 2) r) := by
  by_cases h0 : P.prefixMass i r = 0
  · rw [P.condExp_of_prefixMass_eq_zero h0 (fun r' => Real.exp (θ * Δ r'))]
    exact (Real.exp_pos _).le
  have h1 : P.condExp i (fun r' => Real.exp (θ * Δ r')) r ≤
      P.condExp i (fun r' => 1 + θ * Δ r' + freedmanPsi R θ * Δ r' ^ 2) r :=
    P.condExp_mono (fun r' => FreedmanAux.exp_mul_le_quad hR hθ (hbd r')) r
  have e1 : P.condExp i (fun r' => 1 + θ * Δ r' + freedmanPsi R θ * Δ r' ^ 2) r =
      P.condExp i (fun r' => 1 + θ * Δ r') r +
        P.condExp i (fun r' => freedmanPsi R θ * Δ r' ^ 2) r :=
    P.condExp_add i (fun r' => 1 + θ * Δ r') (fun r' => freedmanPsi R θ * Δ r' ^ 2) r
  have e2 : P.condExp i (fun r' => 1 + θ * Δ r') r =
      P.condExp i (fun _ => (1 : ℝ)) r + P.condExp i (fun r' => θ * Δ r') r :=
    P.condExp_add i (fun _ => (1 : ℝ)) (fun r' => θ * Δ r') r
  have e3 : P.condExp i (fun r' => θ * Δ r') r = θ * P.condExp i Δ r :=
    P.condExp_const_mul i θ Δ r
  have e4 : P.condExp i (fun r' => freedmanPsi R θ * Δ r' ^ 2) r =
      freedmanPsi R θ * P.condExp i (fun r' => Δ r' ^ 2) r :=
    P.condExp_const_mul i (freedmanPsi R θ) (fun r' => Δ r' ^ 2) r
  rw [e1, e2, e3, e4, P.condExp_const_of_ne h0 1, hmart, mul_zero, add_zero] at h1
  linarith [Real.add_one_le_exp (freedmanPsi R θ * P.condExp i (fun r' => Δ r' ^ 2) r)]

/-- One step of the stopped exponential supermartingale: if `a ∈ {0, 1}` is known before step
`i`, the factor `exp(a (θΔ - ψ_R(θ) E[Δ² | before i]))` has conditional expectation at most `1`. -/
private theorem condExp_stop_le_one {i : Fin L} {Δ a : ((j : Fin L) → Rec j) → ℝ} {R θ : ℝ}
    (ha : DependsBefore i a) (ha01 : ∀ r, a r = 0 ∨ a r = 1)
    (hmart : ∀ r, P.condExp i Δ r = 0) (hbd : ∀ r, Δ r ≤ R) (hR : 0 < R) (hθ : 0 ≤ θ)
    (r : (j : Fin L) → Rec j) :
    P.condExp i (fun r' => Real.exp (a r' * (θ * Δ r' -
      freedmanPsi R θ * P.condExp i (fun r'' => Δ r'' ^ 2) r'))) r ≤ 1 := by
  have hV : DependsBefore i (P.condExp i (fun r'' => Δ r'' ^ 2)) := P.dependsBefore_condExp i _
  rcases ha01 r with h | h
  · have e : P.condExp i (fun r' => Real.exp (a r' * (θ * Δ r' -
        freedmanPsi R θ * P.condExp i (fun r'' => Δ r'' ^ 2) r'))) r =
        P.condExp i (fun _ => (1 : ℝ)) r :=
      P.condExp_congr fun r' hr' => by
        rw [ha r' r fun j hj => hr' j hj, h, zero_mul, Real.exp_zero]
    rw [e]
    exact P.condExp_le_const zero_le_one (fun _ => le_rfl) r
  · have e : P.condExp i (fun r' => Real.exp (a r' * (θ * Δ r' -
        freedmanPsi R θ * P.condExp i (fun r'' => Δ r'' ^ 2) r'))) r =
        P.condExp i (fun r' => Real.exp (-(freedmanPsi R θ *
          P.condExp i (fun r'' => Δ r'' ^ 2) r)) * Real.exp (θ * Δ r')) r :=
      P.condExp_congr fun r' hr' => by
        rw [ha r' r fun j hj => hr' j hj, h, one_mul, hV r' r fun j hj => hr' j hj,
          ← Real.exp_add]
        congr 1
        ring
    rw [e, P.condExp_const_mul i _ (fun r' => Real.exp (θ * Δ r')) r]
    calc Real.exp (-(freedmanPsi R θ * P.condExp i (fun r'' => Δ r'' ^ 2) r)) *
          P.condExp i (fun r' => Real.exp (θ * Δ r')) r
        ≤ Real.exp (-(freedmanPsi R θ * P.condExp i (fun r'' => Δ r'' ^ 2) r)) *
          Real.exp (freedmanPsi R θ * P.condExp i (fun r'' => Δ r'' ^ 2) r) :=
          mul_le_mul_of_nonneg_left (P.condExp_exp_le θ (hmart r) hbd hR hθ)
            (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- A product of nonnegative adapted factors whose conditional expectations are at most `1` has
expectation at most `1` (tower property, step by step). -/
private theorem expect_prod_le_one {G : Fin L → ((j : Fin L) → Rec j) → ℝ}
    (hG0 : ∀ i r, 0 ≤ G i r) (hGa : ∀ i, DependsUpTo i (G i))
    (hG1 : ∀ i r, P.condExp i (G i) r ≤ 1) :
    P.expect (fun r => ∏ i, G i r) ≤ 1 := by
  have key : ∀ k : ℕ,
      P.expect (fun r => ∏ i : Fin L, if (i : ℕ) < k then G i r else 1) ≤ 1 := by
    intro k
    induction k with
    | zero =>
      calc P.expect (fun r => ∏ i : Fin L, if (i : ℕ) < 0 then G i r else 1)
          = P.expect (fun _ => (1 : ℝ)) := by
            congr 1
            funext r
            exact Finset.prod_eq_one fun i _ => if_neg (Nat.not_lt_zero _)
        _ = 1 := P.expect_const 1
        _ ≤ 1 := le_rfl
    | succ k ih =>
      by_cases hk : k < L
      · obtain ⟨i0, hi0⟩ : ∃ i0 : Fin L, (i0 : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
        have hsplit : ∀ r, (∏ i : Fin L, if (i : ℕ) < k + 1 then G i r else 1) =
            (∏ i : Fin L, if (i : ℕ) < k then G i r else 1) * G i0 r := by
          intro r
          have h1 : ∀ i : Fin L, (if (i : ℕ) < k + 1 then G i r else 1) =
              (if (i : ℕ) < k then G i r else 1) * (if i = i0 then G i r else 1) := by
            intro i
            by_cases hik : (i : ℕ) < k
            · have hik1 : (i : ℕ) < k + 1 := by omega
              have hne : i ≠ i0 := fun e => by rw [e] at hik; omega
              rw [if_pos hik1, if_pos hik, if_neg hne, mul_one]
            · by_cases hie : i = i0
              · have hik1 : (i : ℕ) < k + 1 := by rw [hie]; omega
                rw [if_pos hik1, if_neg hik, if_pos hie, one_mul]
              · have hik1 : ¬ (i : ℕ) < k + 1 := fun h => hie (Fin.ext (by omega))
                rw [if_neg hik1, if_neg hik, if_neg hie, one_mul]
          calc (∏ i : Fin L, if (i : ℕ) < k + 1 then G i r else 1)
              = ∏ i : Fin L, ((if (i : ℕ) < k then G i r else 1) *
                  (if i = i0 then G i r else 1)) := Finset.prod_congr rfl fun i _ => h1 i
            _ = (∏ i : Fin L, if (i : ℕ) < k then G i r else 1) *
                  ∏ i : Fin L, (if i = i0 then G i r else 1) := Finset.prod_mul_distrib
            _ = (∏ i : Fin L, if (i : ℕ) < k then G i r else 1) * G i0 r := by
                rw [Fintype.prod_ite_eq']
        have hH : DependsBefore i0
            (fun r => ∏ i : Fin L, if (i : ℕ) < k then G i r else 1) := by
          intro r r' h
          show (∏ i : Fin L, if (i : ℕ) < k then G i r else 1) =
            ∏ i : Fin L, if (i : ℕ) < k then G i r' else 1
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hik : (i : ℕ) < k
          · rw [if_pos hik, if_pos hik]
            exact hGa i r r' fun j hj =>
              h j (lt_of_le_of_lt hj (Fin.lt_def.2 (by omega)))
          · rw [if_neg hik, if_neg hik]
        have hHnn : ∀ r, 0 ≤ ∏ i : Fin L, (if (i : ℕ) < k then G i r else 1) := fun r =>
          Finset.prod_nonneg fun i _ => by
            by_cases hik : (i : ℕ) < k
            · rw [if_pos hik]
              exact hG0 i r
            · rw [if_neg hik]
              exact zero_le_one
        calc P.expect (fun r => ∏ i : Fin L, if (i : ℕ) < k + 1 then G i r else 1)
            = P.expect (fun r => (∏ i : Fin L, if (i : ℕ) < k then G i r else 1) * G i0 r) := by
              congr 1
              funext r
              exact hsplit r
          _ = P.expect (fun r => (∏ i : Fin L, if (i : ℕ) < k then G i r else 1) *
                P.condExp i0 (G i0) r) := (P.expect_mul_condExp hH (G i0)).symm
          _ ≤ P.expect (fun r => (∏ i : Fin L, if (i : ℕ) < k then G i r else 1) * 1) :=
              P.expect_mono fun r => mul_le_mul_of_nonneg_left (hG1 i0 r) (hHnn r)
          _ = P.expect (fun r => ∏ i : Fin L, if (i : ℕ) < k then G i r else 1) := by
              congr 1
              funext r
              exact mul_one _
          _ ≤ 1 := ih
      · calc P.expect (fun r => ∏ i : Fin L, if (i : ℕ) < k + 1 then G i r else 1)
            = P.expect (fun r => ∏ i : Fin L, if (i : ℕ) < k then G i r else 1) := by
              congr 1
              funext r
              refine Finset.prod_congr rfl fun i _ => ?_
              have h1 : (i : ℕ) < k := by
                have := i.isLt
                omega
              have h2 : (i : ℕ) < k + 1 := by omega
              rw [if_pos h1, if_pos h2]
          _ ≤ 1 := ih
  calc P.expect (fun r => ∏ i, G i r)
      = P.expect (fun r => ∏ i : Fin L, if (i : ℕ) < L then G i r else 1) := by
        congr 1
        funext r
        exact Finset.prod_congr rfl fun i _ => (if_pos i.isLt).symm
    _ ≤ 1 := key L

omit [(i : Fin L) → Fintype (Rec i)] in
/-- On the event, the stopped sum `∑ a_i X_i` (with `a_i = 1` exactly before the first time `τ`
of the event) is the sum up to `τ`. -/
private theorem sum_alive_mul {ev : Fin L → ((j : Fin L) → Rec j) → Prop}
    {a : Fin L → ((j : Fin L) → Rec j) → ℝ}
    (ha1 : ∀ i r, (∀ j, j < i → ¬ ev j r) → a i r = 1)
    (ha0 : ∀ i r j, j < i → ev j r → a i r = 0)
    {r : (j : Fin L) → Rec j} {τ : Fin L} (hτ : ev τ r) (hmin : ∀ j, j < τ → ¬ ev j r)
    (X : Fin L → ℝ) :
    ∑ i, a i r * X i = ∑ i ∈ Finset.Iic τ, X i := by
  calc ∑ i, a i r * X i = ∑ i ∈ Finset.Iic τ, a i r * X i :=
        Eq.symm (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
          rw [ha0 i r τ (not_le.1 fun h => hi (Finset.mem_Iic.2 h)) hτ, zero_mul])
    _ = ∑ i ∈ Finset.Iic τ, X i := Finset.sum_congr rfl fun i hi => by
        rw [ha1 i r (fun j hj => hmin j (lt_of_lt_of_le hj (Finset.mem_Iic.1 hi))), one_mul]

/-- For `L > 0` the last step `jL` has `Iic jL = univ`. -/
private theorem exists_Iic_eq_univ (hL : 0 < L) :
    ∃ jL : Fin L, Finset.Iic jL = Finset.univ := by
  obtain ⟨jL, hjL⟩ : ∃ jL : Fin L, (jL : ℕ) = L - 1 := ⟨⟨L - 1, by omega⟩, rfl⟩
  refine ⟨jL, ?_⟩
  ext i
  simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
  exact Fin.le_iff_val_le_val.2 (by have := i.isLt; omega)

/-- Centring preserves adaptedness. -/
private theorem dependsUpTo_centered {i : Fin L} {f : ((j : Fin L) → Rec j) → ℝ}
    (hf : DependsUpTo i f) : DependsUpTo i (fun r => f r - P.condExp i f r) := fun r r' h => by
  show f r - P.condExp i f r = f r' - P.condExp i f r'
  rw [hf r r' h, (P.dependsBefore_condExp i f).dependsUpTo r r' h]

/-- Centring a function bounded by `M` gives a function bounded by `2M`. -/
private theorem abs_centered_le {i : Fin L} {f : ((j : Fin L) → Rec j) → ℝ} {M : ℝ}
    (hf : ∀ r, |f r| ≤ M) (r : (j : Fin L) → Rec j) : |f r - P.condExp i f r| ≤ 2 * M := by
  have h1 := abs_le.1 (hf r)
  have h2 := abs_le.1 (P.abs_condExp_le (i := i) hf r)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Freedman's inequality, Bennett form: for every `θ ≥ 0`,
`P(∃ j, t ≤ S_j ∧ W_j ≤ σ²) ≤ exp(-θ t + ψ_R(θ) σ²)`. -/
theorem freedman_exp_bound {Δ : Fin L → ((j : Fin L) → Rec j) → ℝ} {R : ℝ} (θ t σ2 : ℝ)
    (hadapt : ∀ i, DependsUpTo i (Δ i)) (hmart : ∀ i r, P.condExp i (Δ i) r = 0)
    (hbd : ∀ i r, Δ i r ≤ R) (hR : 0 < R) (hθ : 0 ≤ θ) :
    P.law.toOuterMeasure {r | ∃ j : Fin L, (t ≤ ∑ i ∈ Finset.Iic j, Δ i r) ∧
        (∑ i ∈ Finset.Iic j, P.condExp i (fun r' => Δ i r' ^ 2) r) ≤ σ2} ≤
      ENNReal.ofReal (Real.exp (-(θ * t) + freedmanPsi R θ * σ2)) := by
  -- the event at time `j`
  obtain ⟨ev, hev⟩ : ∃ ev : Fin L → ((j : Fin L) → Rec j) → Prop, ∀ j r, ev j r ↔
      ((t ≤ ∑ i ∈ Finset.Iic j, Δ i r) ∧
        (∑ i ∈ Finset.Iic j, P.condExp i (fun r' => Δ i r' ^ 2) r) ≤ σ2) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hevA : ∀ j r r', (∀ j', j' ≤ j → r j' = r' j') → (ev j r ↔ ev j r') := by
    intro j r r' h
    have hS : ∑ i ∈ Finset.Iic j, Δ i r = ∑ i ∈ Finset.Iic j, Δ i r' :=
      Finset.sum_congr rfl fun i hi =>
        hadapt i r r' fun j' hj' => h j' (hj'.trans (Finset.mem_Iic.1 hi))
    have hW : ∑ i ∈ Finset.Iic j, P.condExp i (fun r'' => Δ i r'' ^ 2) r =
        ∑ i ∈ Finset.Iic j, P.condExp i (fun r'' => Δ i r'' ^ 2) r' :=
      Finset.sum_congr rfl fun i hi =>
        P.dependsBefore_condExp i _ r r' fun j' hj' => h j' (hj'.le.trans (Finset.mem_Iic.1 hi))
    rw [hev, hev, hS, hW]
  -- the indicator that the event has not occurred before step `i`
  obtain ⟨a, ha⟩ : ∃ a : Fin L → ((j : Fin L) → Rec j) → ℝ, ∀ i r,
      a i r = ({r' | ∀ j, j < i → ¬ ev j r'} : Set ((j : Fin L) → Rec j)).indicator
        (fun _ => 1) r :=
    ⟨_, fun _ _ => rfl⟩
  have ha1 : ∀ i r, (∀ j, j < i → ¬ ev j r) → a i r = 1 := fun i r h => by
    rw [ha, Set.indicator_of_mem
      (show r ∈ ({r' | ∀ j, j < i → ¬ ev j r'} : Set ((j : Fin L) → Rec j)) from h)]
  have ha0 : ∀ i r j, j < i → ev j r → a i r = 0 := fun i r j hj h => by
    rw [ha, Set.indicator_of_notMem
      (show r ∉ ({r' | ∀ j, j < i → ¬ ev j r'} : Set ((j : Fin L) → Rec j)) from
        fun (h' : ∀ j', j' < i → ¬ ev j' r) => h' j hj h)]
  have ha0' : ∀ i r, ¬ (∀ j, j < i → ¬ ev j r) → a i r = 0 := by
    intro i r h
    by_contra hne
    exact h fun j hj hevj => hne (ha0 i r j hj hevj)
  have ha01 : ∀ i r, a i r = 0 ∨ a i r = 1 := by
    intro i r
    by_cases h : ∀ j, j < i → ¬ ev j r
    · exact Or.inr (ha1 i r h)
    · exact Or.inl (ha0' i r h)
  have haA : ∀ i, DependsBefore i (a i) := by
    intro i r r' h
    have hiff : (∀ j, j < i → ¬ ev j r) ↔ (∀ j, j < i → ¬ ev j r') :=
      forall_congr' fun j => imp_congr_right fun hj =>
        not_congr (hevA j r r' fun j' hj' => h j' (lt_of_le_of_lt hj' hj))
    by_cases hc : ∀ j, j < i → ¬ ev j r
    · rw [ha1 i r hc, ha1 i r' (hiff.1 hc)]
    · rw [ha0' i r hc, ha0' i r' fun h' => hc (hiff.2 h')]
  -- the stopped exponential factors
  obtain ⟨G, hG⟩ : ∃ G : Fin L → ((j : Fin L) → Rec j) → ℝ, ∀ i r, G i r =
      Real.exp (a i r * (θ * Δ i r - freedmanPsi R θ * P.condExp i (fun r' => Δ i r' ^ 2) r)) :=
    ⟨_, fun _ _ => rfl⟩
  have hG0 : ∀ i r, 0 ≤ G i r := fun i r => by
    rw [hG]
    exact (Real.exp_pos _).le
  have hGa : ∀ i, DependsUpTo i (G i) := by
    intro i r r' h
    rw [hG, hG, (haA i).dependsUpTo r r' h, hadapt i r r' h,
      (P.dependsBefore_condExp i (fun r'' => Δ i r'' ^ 2)).dependsUpTo r r' h]
  have hG1 : ∀ i r, P.condExp i (G i) r ≤ 1 := by
    intro i r
    have e : P.condExp i (G i) r = P.condExp i (fun r' => Real.exp (a i r' *
        (θ * Δ i r' - freedmanPsi R θ * P.condExp i (fun r'' => Δ i r'' ^ 2) r'))) r :=
      P.condExp_congr fun r' _ => hG i r'
    rw [e]
    exact condExp_stop_le_one P (haA i) (ha01 i) (hmart i) (hbd i) hR hθ r
  have hE : P.expect (fun r => ∏ i, G i r) ≤ 1 := expect_prod_le_one P hG0 hGa hG1
  -- on the event, the stopped product is at least `exp(θ t - ψ σ²)`
  have hsub : {r | ∃ j : Fin L, (t ≤ ∑ i ∈ Finset.Iic j, Δ i r) ∧
      (∑ i ∈ Finset.Iic j, P.condExp i (fun r' => Δ i r' ^ 2) r) ≤ σ2} ⊆
      {r | Real.exp (θ * t - freedmanPsi R θ * σ2) ≤ ∏ i, G i r} := by
    rintro r ⟨j, hj⟩
    obtain ⟨τ, hτ, hmin⟩ := (wellFounded_lt (α := Fin L)).has_min {j | ev j r}
      ⟨j, (hev j r).2 hj⟩
    have hmin' : ∀ j, j < τ → ¬ ev j r := fun j hj hevj => hmin j hevj hj
    have hτ' := (hev τ r).1 hτ
    show Real.exp (θ * t - freedmanPsi R θ * σ2) ≤ ∏ i, G i r
    have hprod : ∏ i, G i r = Real.exp (∑ i ∈ Finset.Iic τ,
        (θ * Δ i r - freedmanPsi R θ * P.condExp i (fun r' => Δ i r' ^ 2) r)) := by
      calc ∏ i, G i r = ∏ i, Real.exp (a i r * (θ * Δ i r -
            freedmanPsi R θ * P.condExp i (fun r' => Δ i r' ^ 2) r)) :=
            Finset.prod_congr rfl fun i _ => hG i r
        _ = Real.exp (∑ i, a i r * (θ * Δ i r -
            freedmanPsi R θ * P.condExp i (fun r' => Δ i r' ^ 2) r)) :=
            Eq.symm (Real.exp_sum _ _)
        _ = Real.exp (∑ i ∈ Finset.Iic τ,
            (θ * Δ i r - freedmanPsi R θ * P.condExp i (fun r' => Δ i r' ^ 2) r)) := by
            rw [sum_alive_mul ha1 ha0 hτ hmin' (fun i => θ * Δ i r -
              freedmanPsi R θ * P.condExp i (fun r' => Δ i r' ^ 2) r)]
    rw [hprod, Real.exp_le_exp, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : θ * t ≤ θ * ∑ i ∈ Finset.Iic τ, Δ i r := mul_le_mul_of_nonneg_left hτ'.1 hθ
    have h2 : freedmanPsi R θ * ∑ i ∈ Finset.Iic τ, P.condExp i (fun r' => Δ i r' ^ 2) r ≤
        freedmanPsi R θ * σ2 := mul_le_mul_of_nonneg_left hτ'.2 (freedmanPsi_nonneg R θ)
    linarith
  have hprod_nn : ∀ r, 0 ≤ ∏ i, G i r := fun r => Finset.prod_nonneg fun i _ => hG0 i r
  refine (MeasureTheory.measure_mono hsub).trans ?_
  refine (P.toOuterMeasure_le_ofReal_expect_div hprod_nn
    (Real.exp_pos (θ * t - freedmanPsi R θ * σ2))).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show -(θ * t) + freedmanPsi R θ * σ2 = -(θ * t - freedmanPsi R θ * σ2) by ring,
    Real.exp_neg, ← one_div]
  exact div_le_div_of_nonneg_right hE (Real.exp_pos _).le

/-- Freedman's inequality with one-sided increments `Δ i ≤ R`. -/
theorem freedman_upper {Δ : Fin L → ((j : Fin L) → Rec j) → ℝ} {R : ℝ} (t σ2 : ℝ)
    (hadapt : ∀ i, DependsUpTo i (Δ i)) (hmart : ∀ i r, P.condExp i (Δ i) r = 0)
    (hbd : ∀ i r, Δ i r ≤ R) (hR : 0 < R) (ht : 0 ≤ t) :
    P.law.toOuterMeasure {r | ∃ j : Fin L, (t ≤ ∑ i ∈ Finset.Iic j, Δ i r) ∧
        (∑ i ∈ Finset.Iic j, P.condExp i (fun r' => Δ i r' ^ 2) r) ≤ σ2} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / (2 * (σ2 + R * t / 3)))) := by
  rcases le_or_gt 0 σ2 with hσ | hσ
  · obtain ⟨θ, hθ, hb⟩ := FreedmanAux.exists_theta hR ht hσ
    exact (P.freedman_exp_bound θ t σ2 hadapt hmart hbd hR hθ).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hb))
  · have hempty : {r | ∃ j : Fin L, (t ≤ ∑ i ∈ Finset.Iic j, Δ i r) ∧
        (∑ i ∈ Finset.Iic j, P.condExp i (fun r' => Δ i r' ^ 2) r) ≤ σ2} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun r hr => ?_
      obtain ⟨j, -, hj⟩ := hr
      have : 0 ≤ ∑ i ∈ Finset.Iic j, P.condExp i (fun r' => Δ i r' ^ 2) r :=
        Finset.sum_nonneg fun i _ => P.condExp_nonneg (fun r' => sq_nonneg (Δ i r')) r
      linarith
    rw [hempty, MeasureTheory.measure_empty]
    exact zero_le

/-- **Freedman's inequality** (E4; Tropp 2011, Thm. 1.1, scalar case): for martingale differences
with `|Δ i| ≤ R`, the partial sums reach `t` while the predictable quadratic variation is at most
`σ²` with probability at most `exp(-t² / (2(σ² + R t / 3)))`. -/
theorem freedman_maximal {Δ : Fin L → ((j : Fin L) → Rec j) → ℝ} {R : ℝ} (t σ2 : ℝ)
    (hadapt : ∀ i, DependsUpTo i (Δ i)) (hmart : ∀ i r, P.condExp i (Δ i) r = 0)
    (hbd : ∀ i r, |Δ i r| ≤ R) (ht : 0 ≤ t) :
    P.law.toOuterMeasure {r | ∃ j : Fin L, (t ≤ ∑ i ∈ Finset.Iic j, Δ i r) ∧
        (∑ i ∈ Finset.Iic j, P.condExp i (fun r' => Δ i r' ^ 2) r) ≤ σ2} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / (2 * (σ2 + R * t / 3)))) := by
  rcases ht.eq_or_lt with rfl | htpos
  · refine (P.toOuterMeasure_le_one _).trans (le_of_eq ?_)
    rw [show -((0 : ℝ) ^ 2) / (2 * (σ2 + R * 0 / 3)) = 0 by ring, Real.exp_zero,
      ENNReal.ofReal_one]
  rcases le_or_gt R 0 with hR | hR
  · have hΔ : ∀ i r, Δ i r = 0 := fun i r => abs_nonpos_iff.1 ((hbd i r).trans hR)
    have hempty : {r | ∃ j : Fin L, (t ≤ ∑ i ∈ Finset.Iic j, Δ i r) ∧
        (∑ i ∈ Finset.Iic j, P.condExp i (fun r' => Δ i r' ^ 2) r) ≤ σ2} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun r hr => ?_
      obtain ⟨j, hj, -⟩ := hr
      rw [Finset.sum_eq_zero fun i _ => hΔ i r] at hj
      linarith
    rw [hempty, MeasureTheory.measure_empty]
    exact zero_le
  · exact P.freedman_upper t σ2 hadapt hmart (fun i r => (le_abs_self _).trans (hbd i r)) hR ht

/-- Two-sided maximal Freedman inequality. -/
theorem freedman_two_sided {Δ : Fin L → ((j : Fin L) → Rec j) → ℝ} {R : ℝ} (t σ2 : ℝ)
    (hadapt : ∀ i, DependsUpTo i (Δ i)) (hmart : ∀ i r, P.condExp i (Δ i) r = 0)
    (hbd : ∀ i r, |Δ i r| ≤ R) (ht : 0 ≤ t) :
    P.law.toOuterMeasure {r | ∃ j : Fin L, (t ≤ |∑ i ∈ Finset.Iic j, Δ i r|) ∧
        (∑ i ∈ Finset.Iic j, P.condExp i (fun r' => Δ i r' ^ 2) r) ≤ σ2} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * (σ2 + R * t / 3)))) := by
  have hpos := P.freedman_maximal t σ2 hadapt hmart hbd ht
  have hneg : P.law.toOuterMeasure {r | ∃ j : Fin L, (t ≤ ∑ i ∈ Finset.Iic j, -Δ i r) ∧
      (∑ i ∈ Finset.Iic j, P.condExp i (fun r' => (-Δ i r') ^ 2) r) ≤ σ2} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / (2 * (σ2 + R * t / 3)))) :=
    P.freedman_maximal (Δ := fun i r => -Δ i r) t σ2
      (fun i r r' h => congrArg Neg.neg (hadapt i r r' h))
      (fun i r => by
        show P.condExp i (fun r' => -Δ i r') r = 0
        rw [P.condExp_neg, hmart, neg_zero])
      (fun i r => (abs_neg (Δ i r)).trans_le (hbd i r)) ht
  have hsub : {r | ∃ j : Fin L, (t ≤ |∑ i ∈ Finset.Iic j, Δ i r|) ∧
      (∑ i ∈ Finset.Iic j, P.condExp i (fun r' => Δ i r' ^ 2) r) ≤ σ2} ⊆
      {r | ∃ j : Fin L, (t ≤ ∑ i ∈ Finset.Iic j, Δ i r) ∧
        (∑ i ∈ Finset.Iic j, P.condExp i (fun r' => Δ i r' ^ 2) r) ≤ σ2} ∪
      {r | ∃ j : Fin L, (t ≤ ∑ i ∈ Finset.Iic j, -Δ i r) ∧
        (∑ i ∈ Finset.Iic j, P.condExp i (fun r' => (-Δ i r') ^ 2) r) ≤ σ2} := by
    rintro r ⟨j, hj1, hj2⟩
    rcases le_abs.1 hj1 with h | h
    · exact Or.inl ⟨j, h, hj2⟩
    · refine Or.inr ⟨j, ?_, ?_⟩
      · rw [Finset.sum_neg_distrib]
        exact h
      · simp only [neg_sq]
        exact hj2
  have hb0 : 0 ≤ Real.exp (-(t ^ 2) / (2 * (σ2 + R * t / 3))) := (Real.exp_pos _).le
  refine (MeasureTheory.measure_mono hsub).trans
    ((MeasureTheory.measure_union_le _ _).trans ((add_le_add hpos hneg).trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_add hb0 hb0]
  congr 1
  ring

/-- Two-sided maximal Freedman inequality with a variance proxy `V i` (any function bounding the
conditional variance): stopping when the predictable sum of `V` exceeds the budget `σ²`. -/
theorem freedman_two_sided_of_le {Δ V : Fin L → ((j : Fin L) → Rec j) → ℝ} {R : ℝ} (t σ2 : ℝ)
    (hadapt : ∀ i, DependsUpTo i (Δ i)) (hmart : ∀ i r, P.condExp i (Δ i) r = 0)
    (hbd : ∀ i r, |Δ i r| ≤ R) (hV : ∀ i r, P.condExp i (fun r' => Δ i r' ^ 2) r ≤ V i r)
    (ht : 0 ≤ t) :
    P.law.toOuterMeasure {r | ∃ j : Fin L, (t ≤ |∑ i ∈ Finset.Iic j, Δ i r|) ∧
        (∑ i ∈ Finset.Iic j, V i r) ≤ σ2} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * (σ2 + R * t / 3)))) := by
  refine (MeasureTheory.measure_mono ?_).trans (P.freedman_two_sided t σ2 hadapt hmart hbd ht)
  rintro r ⟨j, hj1, hj2⟩
  exact ⟨j, hj1, (Finset.sum_le_sum fun i _ => hV i r).trans hj2⟩

/-- Freedman's inequality at the final time, with a variance proxy. -/
theorem freedman_final_of_le {Δ V : Fin L → ((j : Fin L) → Rec j) → ℝ} {R : ℝ} (t σ2 : ℝ)
    (hadapt : ∀ i, DependsUpTo i (Δ i)) (hmart : ∀ i r, P.condExp i (Δ i) r = 0)
    (hbd : ∀ i r, |Δ i r| ≤ R) (hV : ∀ i r, P.condExp i (fun r' => Δ i r' ^ 2) r ≤ V i r)
    (ht : 0 ≤ t) :
    P.law.toOuterMeasure {r | (t ≤ |∑ i, Δ i r|) ∧ (∑ i, V i r) ≤ σ2} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * (σ2 + R * t / 3)))) := by
  rcases ht.eq_or_lt with rfl | htpos
  · refine (P.toOuterMeasure_le_one _).trans ?_
    rw [show -((0 : ℝ) ^ 2) / (2 * (σ2 + R * 0 / 3)) = 0 by ring, Real.exp_zero, mul_one]
    calc (1 : ENNReal) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by norm_num)
  rcases Nat.eq_zero_or_pos L with hL | hL
  · have hempty : {r | (t ≤ |∑ i, Δ i r|) ∧ (∑ i, V i r) ≤ σ2} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun r hr => ?_
      obtain ⟨h1, -⟩ := hr
      have hs : ∑ i, Δ i r = 0 := Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
      rw [hs, abs_zero] at h1
      linarith
    rw [hempty, MeasureTheory.measure_empty]
    exact zero_le
  · obtain ⟨jL, hjL⟩ := exists_Iic_eq_univ hL
    refine (MeasureTheory.measure_mono ?_).trans
      (P.freedman_two_sided_of_le t σ2 hadapt hmart hbd hV ht)
    rintro r ⟨h1, h2⟩
    refine ⟨jL, ?_, ?_⟩
    · rw [hjL]
      exact h1
    · rw [hjL]
      exact h2

/-- Freedman's inequality for the centred partial sums of a bounded adapted process (the form used
in [H9] and [H11](3)): if `|f i| ≤ M` and `E[f_i² | before i] ≤ V i`, the partial sums of
`f i - E[f i | before i]` reach `t` in absolute value while `∑ V ≤ σ²` with probability at most
`2 exp(-t² / (2(σ² + 2M t / 3)))`. -/
theorem freedman_centered {f V : Fin L → ((j : Fin L) → Rec j) → ℝ} {M : ℝ} (t σ2 : ℝ)
    (hadapt : ∀ i, DependsUpTo i (f i)) (hbd : ∀ i r, |f i r| ≤ M)
    (hV : ∀ i r, P.condExp i (fun r' => f i r' ^ 2) r ≤ V i r) (ht : 0 ≤ t) :
    P.law.toOuterMeasure {r | ∃ j : Fin L,
        (t ≤ |∑ i ∈ Finset.Iic j, (f i r - P.condExp i (f i) r)|) ∧
        (∑ i ∈ Finset.Iic j, V i r) ≤ σ2} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * M * t / 3)))) :=
  P.freedman_two_sided_of_le (Δ := fun i r => f i r - P.condExp i (f i) r) (R := 2 * M) t σ2
    (fun i => dependsUpTo_centered P (hadapt i))
    (fun i r => P.condExp_centered i (f i) r)
    (fun i r => abs_centered_le P (i := i) (hbd i) r)
    (fun i r => (P.condExp_sq_centered_le i (f i) r).trans (hV i r)) ht

/-- `freedman_centered` at the final time. -/
theorem freedman_centered_final {f V : Fin L → ((j : Fin L) → Rec j) → ℝ} {M : ℝ} (t σ2 : ℝ)
    (hadapt : ∀ i, DependsUpTo i (f i)) (hbd : ∀ i r, |f i r| ≤ M)
    (hV : ∀ i r, P.condExp i (fun r' => f i r' ^ 2) r ≤ V i r) (ht : 0 ≤ t) :
    P.law.toOuterMeasure {r | (t ≤ |∑ i, (f i r - P.condExp i (f i) r)|) ∧ (∑ i, V i r) ≤ σ2} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * M * t / 3)))) :=
  P.freedman_final_of_le (Δ := fun i r => f i r - P.condExp i (f i) r) (R := 2 * M) t σ2
    (fun i => dependsUpTo_centered P (hadapt i))
    (fun i r => P.condExp_centered i (f i) r)
    (fun i r => abs_centered_le P (i := i) (hbd i) r)
    (fun i r => (P.condExp_sq_centered_le i (f i) r).trans (hV i r)) ht

/-- Counts beyond their predictable budget ([H11](4), FL15): for adapted `X i ∈ [0,1]` (e.g.
indicators of hits), the count exceeds `B + t` while the sum of the conditional means is at most
`B` with probability at most `exp(-t² / (2(B + t/3)))`. -/
theorem count_le_of_predictable_budget {X : Fin L → ((j : Fin L) → Rec j) → ℝ} (B t : ℝ)
    (hadapt : ∀ i, DependsUpTo i (X i)) (h0 : ∀ i r, 0 ≤ X i r) (h1 : ∀ i r, X i r ≤ 1)
    (ht : 0 ≤ t) :
    P.law.toOuterMeasure {r | (B + t ≤ ∑ i, X i r) ∧ (∑ i, P.condExp i (X i) r) ≤ B} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / (2 * (B + t / 3)))) := by
  rcases ht.eq_or_lt with rfl | htpos
  · refine (P.toOuterMeasure_le_one _).trans (le_of_eq ?_)
    rw [show -((0 : ℝ) ^ 2) / (2 * (B + 0 / 3)) = 0 by ring, Real.exp_zero, ENNReal.ofReal_one]
  have hbd' : ∀ i r, |X i r - P.condExp i (X i) r| ≤ 1 := fun i r => by
    have hc0 := P.condExp_nonneg (i := i) (h0 i) r
    have hc1 := P.condExp_le_const (i := i) zero_le_one (h1 i) r
    have hx0 := h0 i r
    have hx1 := h1 i r
    rw [abs_le]
    constructor <;> linarith
  have hvar : ∀ i r, P.condExp i (fun r' => (X i r' - P.condExp i (X i) r') ^ 2) r ≤
      P.condExp i (X i) r := fun i r =>
    (P.condExp_sq_centered_le i (X i) r).trans (P.condExp_mono (fun r' => by
      show X i r' ^ 2 ≤ X i r'
      nlinarith [mul_nonneg (h0 i r') (sub_nonneg.2 (h1 i r'))]) r)
  have hmax := P.freedman_maximal (Δ := fun i r => X i r - P.condExp i (X i) r) (R := 1) t B
    (fun i => dependsUpTo_centered P (hadapt i)) (fun i r => P.condExp_centered i (X i) r)
    hbd' ht
  rw [one_mul] at hmax
  refine (MeasureTheory.measure_mono ?_).trans hmax
  rintro r ⟨hr1, hr2⟩
  rcases Nat.eq_zero_or_pos L with hL | hL
  · exfalso
    have hs1 : ∑ i, X i r = 0 := Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
    have hs2 : ∑ i, P.condExp i (X i) r = 0 :=
      Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
    rw [hs1] at hr1
    rw [hs2] at hr2
    linarith
  · obtain ⟨jL, hjL⟩ := exists_Iic_eq_univ hL
    refine ⟨jL, ?_, ?_⟩
    · show t ≤ ∑ i ∈ Finset.Iic jL, (X i r - P.condExp i (X i) r)
      rw [hjL, Finset.sum_sub_distrib]
      linarith
    · show ∑ i ∈ Finset.Iic jL, P.condExp i (fun r' => (X i r' - P.condExp i (X i) r') ^ 2) r ≤ B
      rw [hjL]
      exact (Finset.sum_le_sum fun i _ => hvar i r).trans hr2

end Records

end Indefinite.LApp
