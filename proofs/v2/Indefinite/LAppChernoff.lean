import Indefinite.LAppFreedman
import Indefinite.LAppChernoffA
import Mathlib.Probability.Moments.Basic

/-!
# Adaptive Chernoff bounds and gamma-type MGF tails (sub-project X4)

Tier C module `LAppChernoff`.  Plans: Tier C outline Part 5.6 (row `LAppChernoff`) and
Part 6 (row X4: "adaptive Chernoff and MGF bounds for counts with conditional success `≤ p`, and
gamma tails from MGF bounds"); spec lower-bound appendix outline §5.1 (`LAppChernoff`:
`adaptive_bernoulli_mgf`, `count_tail`, `tail_of_mgf`) and the external result E5 of Part 3.
The scalar part (elementary inequalities, independent coins, Jensen, binomial coefficients) is the
first part `Indefinite.LAppChernoffA`, imported here; consumers import this module only.
Consumers: `TCRegimeLow`, `LAppExceptional`, `LAppCountsDir`, `LAppMarkCount`, `LAppGenerator`.

## Paper passages

* Appendix B (`sec:follow`, `sections/force.tex`, [H4]): the number of marks "is dominated by a
  binomial of mean `mp`"; each `A`-outward call marks with conditional probability `p`, so
  `E e^{sK} ≤ (1 - p + p e^s)^m` (`adaptive_bernoulli_mgf`) and `count_tail`.
* Appendix C (`app:port`, `sections/locations.tex`, [L8](5)): "the number of `C` successes is at
  most `2δN` with the same qualification by binomial domination": `count_mul_tail` with `η = 1`
  gives mass `≤ exp(-δN/3)` for `T.card * p_x ≤ δN` (consumer `LAppExceptional`, `successes_le`).
* Appendix E (`app:counts`, `sections/sampling.tex`, [H11](4)): "the actual count obeys the same
  bound by stopping at the conditional budget": the budget forms `count_tail_budget_exp`,
  `count_tail_budget`, `count_mul_tail_budget` (consumer `LAppCountsDir`; the Bernstein form is
  `Records.count_le_of_predictable_budget` of `LAppFreedman`).
* Appendix E (`app:counts`, [H12], [H13], [H22]): "the law of `z†Dz` is obtained by drawing the
  count in direction `z` and then a unit-scale gamma variable of shape `n` plus that count";
  the gamma tail from the MGF `(1-s)^{-h}`: `tail_of_mgf`.
* Appendix E (`app:supply`, `eq:gen`, [H25]): "every directional quadratic form in `D_l` has gamma
  shape `n + Bin(l, 1/n)` ... binomial and gamma concentration": `gamma_binomial_tail`, from the
  MGF `(1-s)^{-h} (1 - q + q (1-s)⁻¹)^l` (consumer `LAppGenerator`).
* Both tails are instances of the sub-gamma (Bernstein-type) tail `subgamma_tail`.

## Setting of the adaptive bounds

`P : Records L Rec` (`LAppFreedman`) is a law on finite record sequences filtered by the steps.
An adaptive count is `K = ∑ i, X i` for `[0,1]`-valued `X i` adapted at `i`
(`DependsUpTo i (X i)`); its predictable budget is `W = ∑ i, E[X i | before i]`.  For events
`S i` take `X i = (S i).indicator fun _ => 1`; then `P.condProb i (S i) = P.condExp i (X i)` by
definition.  "Success at step `i` has conditional probability `≤ p`" is
`∀ r, P.condExp i (X i) r ≤ p`; steps off the slot set `T` never succeed (`X i = 0`).
Probabilities are `P.law.toOuterMeasure`, as in `LAppFreedman`.

## Main statements

* `expect_exp_sum_sub_le_one`: the exponential supermartingale: for `Y i` adapted, `Z i`
  predictable and `E[e^{Y i} | before i] ≤ e^{Z i}`, `E exp(∑ (Y i - Z i)) ≤ 1`;
* `condExp_exp_mul_le_one_add`, `condExp_exp_mul_le`: for `X ∈ [0,1]`,
  `E[e^{sX} | before i] ≤ 1 + (e^s - 1) E[X | before i] ≤ exp((e^s - 1) E[X | before i])`;
* `expect_exp_count_sub_le_one`: `E exp(sK - (e^s - 1) W) ≤ 1` (every real `s`);
* `expect_exp_count_le_prod`, `adaptive_bernoulli_mgf`: `E e^{sK} ≤ ∏ (1 - p_i + p_i e^s)`,
  resp. `≤ (1 - p + p e^s)^{|T|}`, for `s ≥ 0`;
* `count_tail_budget_exp`, `count_tail_budget`, `count_mul_tail_budget`:
  `P(t ≤ K ∧ W ≤ B) ≤ exp(-st + (e^s - 1)B)`, `≤ (eB/t)^t`, and
  `P((1+η)B ≤ K ∧ W ≤ B) ≤ exp(-η²B/(2+η))`;
* `sum_condExp_le_card_mul`, `count_tail`, `count_mul_tail`: the same with the deterministic
  budget `μ ≥ |T| p`: `P(t ≤ K) ≤ (eμ/t)^t` and `P((1+η)μ ≤ K) ≤ exp(-η²μ/(2+η))`;
* `subgamma_tail`: if `mgf X μ s ≤ M exp(s a + v s²/(2(1 - c|s|)))` for `c|s| < 1`, then
  `μ{|X - a| ≥ t} ≤ 2M exp(-t²/(2(v + ct)))` (finite measures, `M` absorbs the total mass);
* `tail_of_mgf`: if `mgf X μ s ≤ M (1-s)^{-h}` for `|s| < 1`, then
  `μ{|X - h| ≥ u} ≤ 2M exp(-min(u²/h, u)/4)`;
* `gamma_binomial_tail`: if `mgf X μ s ≤ M (1-s)^{-h} (1 - q + q (1-s)⁻¹)^l` for `|s| < 1`, then
  `μ{|X - (h + lq)| ≥ u} ≤ 2M exp(-u²/(2(h + 2lq + u)))`.

## Proof routes

`expect_exp_sum_sub_le_one`: the partial products `M_j = exp(∑_{i<j} (Y i - Z i))` (sum over
`Finset.univ.filter (fun i : Fin L => (i : ℕ) < j)`); `M_j e^{-Z j}` is predictable at `j`, so the
tower property `expect_mul_condExp` and `expect_mono` give `E M_{j+1} ≤ E M_j`; induction up to
`j = L`, with `M_0 = 1`.  `condExp_exp_mul_le_one_add`: `LAppChernoffAAux.exp_mul_le_one_add_mul`,
`condExp_mono` and linearity (`condExp_add`, `condExp_const_mul`, `condExp_const_of_ne`); on a past
of probability zero both sides are handled by `condExp_of_prefixMass_eq_zero`.  The product form:
`Y i = s X i`, `Z i = log(1 - p_i + p_i e^s)` and `condExp_exp_mul_le_one_add`, where `p_i ≥ 0`
follows from `hp` at any record sequence (the law is a `PMF`, so its support is nonempty).  The
tails: Markov
(`toOuterMeasure_le_ofReal_expect_div`) for `exp(sK - (e^s - 1)W)`; `count_tail_budget` at
`s = log(t/B)` for `0 < B ≤ t` (`LAppChernoffAAux.poisson_tail_exponent_le`), trivially for `t < B`
(`toOuterMeasure_le_one`), and for `B = 0` by letting `s → ∞`; `count_mul_tail_budget` at
`s = log(1+η)` (`LAppChernoffAAux.mul_tail_exponent_le`).  `subgamma_tail`:
`ProbabilityTheory.measure_ge_le_exp_mul_mgf` and `measure_le_le_exp_mul_mgf` at `±θ` from
`LAppChernoffAAux.subgamma_exponent`, then `measureReal_union_le`; `M ≥ μ.real univ ≥ 0` is
`hmgf` at `s = 0` (`ProbabilityTheory.mgf_zero'`).  `tail_of_mgf`: for `h ≤ 0` the bound is at
least `2M ≥ μ.real univ`; for `h > 0` `subgamma_tail` with `(a, v, c) = (h, h, 1)` by
`one_sub_rpow_neg_le_exp`, then `LAppChernoffAAux.min_div_four_le`.  `gamma_binomial_tail`:
`one_sub_rpow_neg_le_exp`, `one_sub_add_mul_pow_le_exp` at `y = (1-s)⁻¹` and
`(1-s)⁻¹ - 1 = s/(1-s) ≤ s + s²/(1-|s|)`, then `subgamma_tail` with
`(a, v, c) = (h + lq, h + 2lq, 1)`.
-/

namespace Indefinite.LApp

namespace Records

variable {L : ℕ} {Rec : Fin L → Type*} [∀ i, Fintype (Rec i)] (P : Records L Rec)

/-! ### The exponential supermartingale -/

/-- A product of nonnegative adapted factors whose conditional expectations are at most `1` has
expectation at most `1` (tower property, step by step).  The same argument as the private
`expect_prod_le_one` of `LAppFreedman`, repeated here because that lemma is private. -/
private theorem expect_prod_le_one_aux {G : Fin L → ((j : Fin L) → Rec j) → ℝ}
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

/-- **Exponential supermartingale.**  If `Y i` is adapted at `i`, `Z i` is predictable at `i`
and `E[e^{Y i} | before i] ≤ e^{Z i}` everywhere, then `E exp(∑ i, (Y i - Z i)) ≤ 1`. -/
theorem expect_exp_sum_sub_le_one {Y Z : Fin L → ((j : Fin L) → Rec j) → ℝ}
    (hY : ∀ i, DependsUpTo i (Y i)) (hZ : ∀ i, DependsBefore i (Z i))
    (h : ∀ i r, P.condExp i (fun r' => Real.exp (Y i r')) r ≤ Real.exp (Z i r)) :
    P.expect (fun r => Real.exp (∑ i, (Y i r - Z i r))) ≤ 1 := by
  have hG := P.expect_prod_le_one_aux (G := fun i r => Real.exp (Y i r - Z i r))
    (fun i r => (Real.exp_pos _).le)
    (fun i => (hY i).comp₂ (hZ i).dependsUpTo (fun y z => Real.exp (y - z)))
    (fun i r => by
      have hg : DependsBefore i (fun r' => Real.exp (-Z i r')) :=
        (hZ i).comp fun z => Real.exp (-z)
      have e : P.condExp i (fun r' => Real.exp (Y i r' - Z i r')) r =
          P.condExp i (fun r' => Real.exp (-Z i r') * Real.exp (Y i r')) r :=
        P.condExp_congr fun r' _ => by rw [← Real.exp_add]; congr 1; ring
      rw [e, P.condExp_mul_of_dependsBefore hg]
      calc Real.exp (-Z i r) * P.condExp i (fun r' => Real.exp (Y i r')) r
          ≤ Real.exp (-Z i r) * Real.exp (Z i r) :=
            mul_le_mul_of_nonneg_left (h i r) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
  calc P.expect (fun r => Real.exp (∑ i, (Y i r - Z i r)))
      = P.expect (fun r => ∏ i, Real.exp (Y i r - Z i r)) := by
        congr 1
        funext r
        exact Real.exp_sum _ _
    _ ≤ 1 := hG

/-- One step for a `[0,1]`-valued variable (any real `s`), linear form:
`E[e^{sX} | before i] ≤ 1 + (e^s - 1) E[X | before i]` (on a past of probability zero the left
side is `0` and the right side `1`). -/
theorem condExp_exp_mul_le_one_add (i : Fin L) {X : ((j : Fin L) → Rec j) → ℝ} (s : ℝ)
    (h0 : ∀ r, 0 ≤ X r) (h1 : ∀ r, X r ≤ 1) (r : (j : Fin L) → Rec j) :
    P.condExp i (fun r' => Real.exp (s * X r')) r ≤ 1 + (Real.exp s - 1) * P.condExp i X r := by
  by_cases hP : P.prefixMass i r = 0
  · rw [P.condExp_of_prefixMass_eq_zero hP, P.condExp_of_prefixMass_eq_zero hP]
    norm_num
  · calc P.condExp i (fun r' => Real.exp (s * X r')) r
        ≤ P.condExp i (fun r' => 1 + (Real.exp s - 1) * X r') r :=
          P.condExp_mono (fun r' => LAppChernoffAAux.exp_mul_le_one_add_mul (h0 r') (h1 r')) r
      _ = P.condExp i (fun _ => 1) r + P.condExp i (fun r' => (Real.exp s - 1) * X r') r :=
          P.condExp_add i (fun _ => 1) (fun r' => (Real.exp s - 1) * X r') r
      _ = 1 + (Real.exp s - 1) * P.condExp i X r := by
          rw [P.condExp_const_of_ne hP, P.condExp_const_mul]

/-- One step for a `[0,1]`-valued variable (any real `s`):
`E[e^{sX} | before i] ≤ exp((e^s - 1) E[X | before i])`. -/
theorem condExp_exp_mul_le (i : Fin L) {X : ((j : Fin L) → Rec j) → ℝ} (s : ℝ)
    (h0 : ∀ r, 0 ≤ X r) (h1 : ∀ r, X r ≤ 1) (r : (j : Fin L) → Rec j) :
    P.condExp i (fun r' => Real.exp (s * X r')) r ≤
      Real.exp ((Real.exp s - 1) * P.condExp i X r) :=
  (P.condExp_exp_mul_le_one_add i s h0 h1 r).trans
    (by linarith [Real.add_one_le_exp ((Real.exp s - 1) * P.condExp i X r)])

/-- The count supermartingale with its predictable budget: for `[0,1]`-valued adapted `X i`,
`K = ∑ X i`, `W = ∑ E[X i | before i]` and every real `s`, `E exp(sK - (e^s - 1)W) ≤ 1`. -/
theorem expect_exp_count_sub_le_one {X : Fin L → ((j : Fin L) → Rec j) → ℝ}
    (hadapt : ∀ i, DependsUpTo i (X i)) (h0 : ∀ i r, 0 ≤ X i r) (h1 : ∀ i r, X i r ≤ 1)
    (s : ℝ) :
    P.expect (fun r => Real.exp (s * ∑ i, X i r -
      (Real.exp s - 1) * ∑ i, P.condExp i (X i) r)) ≤ 1 := by
  have h := P.expect_exp_sum_sub_le_one (Y := fun i r => s * X i r)
    (Z := fun i r => (Real.exp s - 1) * P.condExp i (X i) r)
    (fun i => (hadapt i).comp fun x => s * x)
    (fun i => (P.dependsBefore_condExp i (X i)).comp fun x => (Real.exp s - 1) * x)
    (fun i r => P.condExp_exp_mul_le i s (h0 i) (h1 i) r)
  simpa only [Finset.sum_sub_distrib, Finset.mul_sum] using h

/-! ### Adaptive Bernoulli MGF -/

/-- Adaptive Bernoulli MGF, product form: if the success of step `i` has conditional probability
`≤ p i` (whatever the past), then `E e^{sK} ≤ ∏ i, (1 - p i + p i e^s)` for `s ≥ 0`. -/
theorem expect_exp_count_le_prod {X : Fin L → ((j : Fin L) → Rec j) → ℝ} {p : Fin L → ℝ}
    {s : ℝ} (hadapt : ∀ i, DependsUpTo i (X i)) (h0 : ∀ i r, 0 ≤ X i r)
    (h1 : ∀ i r, X i r ≤ 1) (hp : ∀ i r, P.condExp i (X i) r ≤ p i) (hs : 0 ≤ s) :
    P.expect (fun r => Real.exp (s * ∑ i, X i r)) ≤ ∏ i, (1 - p i + p i * Real.exp s) := by
  obtain ⟨r₀, -⟩ := P.law.support_nonempty
  have hes : 0 ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
  have hp0 : ∀ i, 0 ≤ p i := fun i => (P.condExp_nonneg (h0 i) r₀).trans (hp i r₀)
  have hpos : ∀ i, 0 < 1 - p i + p i * Real.exp s := fun i => by
    nlinarith [mul_nonneg (hp0 i) hes]
  -- the supermartingale with `Y i = s X i` and `Z i = log(1 - p i + p i e^s)`
  have h := P.expect_exp_sum_sub_le_one (Y := fun i r => s * X i r)
    (Z := fun i _ => Real.log (1 - p i + p i * Real.exp s))
    (fun i => (hadapt i).comp fun x => s * x)
    (fun i => dependsBefore_const i _)
    (fun i r => by
      rw [Real.exp_log (hpos i)]
      calc P.condExp i (fun r' => Real.exp (s * X i r')) r
          ≤ 1 + (Real.exp s - 1) * P.condExp i (X i) r :=
            P.condExp_exp_mul_le_one_add i s (h0 i) (h1 i) r
        _ ≤ 1 + (Real.exp s - 1) * p i := by
            have := mul_le_mul_of_nonneg_left (hp i r) hes
            linarith
        _ = 1 - p i + p i * Real.exp s := by ring)
  have hprod : 0 < ∏ i, (1 - p i + p i * Real.exp s) := Finset.prod_pos fun i _ => hpos i
  have e : P.expect (fun r => Real.exp (∑ i, (s * X i r - Real.log (1 - p i + p i * Real.exp s)))) =
      (∏ i, (1 - p i + p i * Real.exp s))⁻¹ * P.expect (fun r => Real.exp (s * ∑ i, X i r)) := by
    rw [← P.expect_const_mul]
    congr 1
    funext r
    rw [Finset.sum_sub_distrib, Real.exp_sub, ← Finset.mul_sum, Real.exp_sum,
      Finset.prod_congr rfl fun i _ => Real.exp_log (hpos i), div_eq_inv_mul]
  rw [e, inv_mul_le_iff₀ hprod, mul_one] at h
  exact h

/-- **Adaptive Bernoulli MGF** ([H4], [L8](5)): only the `m = T.card` steps of `T` can succeed,
each with conditional probability `≤ p`; then `E e^{sK} ≤ (1 - p + p e^s)^m` for `s ≥ 0`. -/
theorem adaptive_bernoulli_mgf {X : Fin L → ((j : Fin L) → Rec j) → ℝ} {T : Finset (Fin L)}
    {p s : ℝ} (hadapt : ∀ i, DependsUpTo i (X i)) (h0 : ∀ i r, 0 ≤ X i r)
    (h1 : ∀ i r, X i r ≤ 1) (hT : ∀ i, i ∉ T → ∀ r, X i r = 0)
    (hp : ∀ i, i ∈ T → ∀ r, P.condExp i (X i) r ≤ p) (hs : 0 ≤ s) :
    P.expect (fun r => Real.exp (s * ∑ i, X i r)) ≤ (1 - p + p * Real.exp s) ^ T.card := by
  have hp' : ∀ i r, P.condExp i (X i) r ≤ if i ∈ T then p else 0 := fun i r => by
    split_ifs with hi
    · exact hp i hi r
    · exact P.condExp_le_const le_rfl (fun r' => (hT i hi r').le) r
  refine (P.expect_exp_count_le_prod (p := fun i => if i ∈ T then p else 0) hadapt h0 h1 hp'
    hs).trans (le_of_eq ?_)
  calc ∏ i, (1 - (if i ∈ T then p else 0) + (if i ∈ T then p else 0) * Real.exp s)
      = ∏ i, (if i ∈ T then 1 - p + p * Real.exp s else 1) :=
        Finset.prod_congr rfl fun i _ => by split_ifs <;> ring
    _ = (1 - p + p * Real.exp s) ^ T.card := by
        rw [Fintype.prod_ite_mem, Finset.prod_const]

/-! ### Tails with a predictable budget -/

/-- Chernoff bound for a count with a predictable budget, at any `s ≥ 0`:
`P(t ≤ K ∧ W ≤ B) ≤ exp(-st + (e^s - 1)B)`. -/
theorem count_tail_budget_exp {X : Fin L → ((j : Fin L) → Rec j) → ℝ}
    (hadapt : ∀ i, DependsUpTo i (X i)) (h0 : ∀ i r, 0 ≤ X i r) (h1 : ∀ i r, X i r ≤ 1)
    {B t s : ℝ} (hs : 0 ≤ s) :
    P.law.toOuterMeasure {r | t ≤ ∑ i, X i r ∧ ∑ i, P.condExp i (X i) r ≤ B} ≤
      ENNReal.ofReal (Real.exp (-(s * t) + (Real.exp s - 1) * B)) := by
  have hes : 0 ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
  have ha : 0 < Real.exp (s * t - (Real.exp s - 1) * B) := Real.exp_pos _
  have hM := P.toOuterMeasure_le_ofReal_expect_div
    (f := fun r => Real.exp (s * ∑ i, X i r - (Real.exp s - 1) * ∑ i, P.condExp i (X i) r))
    (fun r => (Real.exp_pos _).le) ha
  refine le_trans (MeasureTheory.measure_mono fun r hr => ?_)
    (hM.trans (ENNReal.ofReal_le_ofReal ?_))
  · simp only [Set.mem_setOf_eq] at hr ⊢
    rw [Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hr.1 hs, mul_le_mul_of_nonneg_left hr.2 hes]
  · rw [div_le_iff₀ ha, ← Real.exp_add]
    have e : -(s * t) + (Real.exp s - 1) * B + (s * t - (Real.exp s - 1) * B) = 0 := by ring
    rw [e, Real.exp_zero]
    exact P.expect_exp_count_sub_le_one hadapt h0 h1 s

/-- Poisson-form tail with a predictable budget: `P(t ≤ K ∧ W ≤ B) ≤ (eB/t)^t` for `B, t ≥ 0`
(`(eB/t)^t` is a real power; it is `1` at `t = 0` and `0` for `B = 0 < t`). -/
theorem count_tail_budget {X : Fin L → ((j : Fin L) → Rec j) → ℝ}
    (hadapt : ∀ i, DependsUpTo i (X i)) (h0 : ∀ i r, 0 ≤ X i r) (h1 : ∀ i r, X i r ≤ 1)
    {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t) :
    P.law.toOuterMeasure {r | t ≤ ∑ i, X i r ∧ ∑ i, P.condExp i (X i) r ≤ B} ≤
      ENNReal.ofReal ((Real.exp 1 * B / t) ^ t) := by
  rcases ht.eq_or_lt with rfl | htpos
  · rw [Real.rpow_zero, ENNReal.ofReal_one]
    exact P.toOuterMeasure_le_one _
  rcases hB.eq_or_lt with rfl | hBpos
  · -- `B = 0 < t`: the bound `exp(-st)` of `count_tail_budget_exp` tends to `0` as `s → ∞`
    rw [mul_zero, zero_div, Real.zero_rpow htpos.ne', ENNReal.ofReal_zero]
    have hlim : Filter.Tendsto
        (fun s : ℝ => ENNReal.ofReal (Real.exp (-(s * t) + (Real.exp s - 1) * 0)))
        Filter.atTop (nhds 0) := by
      have h2 : Filter.Tendsto (fun s : ℝ => Real.exp (-(s * t))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.atTop_mul_const htpos)
      have h3 := ENNReal.tendsto_ofReal h2
      rw [ENNReal.ofReal_zero] at h3
      simpa only [mul_zero, add_zero] using h3
    exact ge_of_tendsto hlim
      (Filter.eventually_atTop.2 ⟨0, fun s hs => P.count_tail_budget_exp hadapt h0 h1 hs⟩)
  rcases lt_or_ge t B with htB | hBt
  · -- `0 < t < B`: the bound is at least `1`
    have h1' : 1 ≤ Real.exp 1 * B / t := by
      rw [le_div_iff₀ htpos, one_mul]
      have := Real.add_one_le_exp 1
      nlinarith
    calc P.law.toOuterMeasure {r | t ≤ ∑ i, X i r ∧ ∑ i, P.condExp i (X i) r ≤ B} ≤ 1 :=
          P.toOuterMeasure_le_one _
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal ((Real.exp 1 * B / t) ^ t) :=
          ENNReal.ofReal_le_ofReal (Real.one_le_rpow h1' ht)
  · -- `0 < B ≤ t`: `s = log(t/B)`
    have hs : 0 ≤ Real.log (t / B) :=
      Real.log_nonneg (by rw [le_div_iff₀ hBpos, one_mul]; exact hBt)
    refine (P.count_tail_budget_exp hadapt h0 h1 hs).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.exp_log (div_pos htpos hBpos)]
    exact LAppChernoffAAux.poisson_tail_exponent_le hBpos hBt

/-- Multiplicative Chernoff bound with a predictable budget:
`P((1+η)B ≤ K ∧ W ≤ B) ≤ exp(-η²B/(2+η))` for `B, η ≥ 0` (`η = 1`: `exp(-B/3)`). -/
theorem count_mul_tail_budget {X : Fin L → ((j : Fin L) → Rec j) → ℝ}
    (hadapt : ∀ i, DependsUpTo i (X i)) (h0 : ∀ i r, 0 ≤ X i r) (h1 : ∀ i r, X i r ≤ 1)
    {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) :
    P.law.toOuterMeasure {r | (1 + η) * B ≤ ∑ i, X i r ∧ ∑ i, P.condExp i (X i) r ≤ B} ≤
      ENNReal.ofReal (Real.exp (-(η ^ 2 * B / (2 + η)))) := by
  have hs : 0 ≤ Real.log (1 + η) := Real.log_nonneg (by linarith)
  refine (P.count_tail_budget_exp hadapt h0 h1 hs).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.exp_le_exp, Real.exp_log (by linarith)]
  have := LAppChernoffAAux.mul_tail_exponent_le hη hB
  linarith

/-! ### Tails with a deterministic budget -/

/-- With success only on the slots of `T`, each of conditional probability `≤ p`, the predictable
budget is at most `|T| p` at every record sequence. -/
theorem sum_condExp_le_card_mul {X : Fin L → ((j : Fin L) → Rec j) → ℝ} {T : Finset (Fin L)}
    {p : ℝ} (hT : ∀ i, i ∉ T → ∀ r, X i r = 0)
    (hp : ∀ i, i ∈ T → ∀ r, P.condExp i (X i) r ≤ p) (r : (j : Fin L) → Rec j) :
    ∑ i, P.condExp i (X i) r ≤ T.card * p := by
  calc ∑ i, P.condExp i (X i) r ≤ ∑ i, if i ∈ T then p else 0 :=
        Finset.sum_le_sum fun i _ => by
          split_ifs with hi
          · exact hp i hi r
          · exact P.condExp_le_const le_rfl (fun r' => (hT i hi r').le) r
    _ = T.card * p := by
        rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]

/-- **Count tail** (`count_tail` of the plan): only the slots of `T` can succeed, each with
conditional probability `≤ p`, and `|T| p ≤ μ`; then `P(t ≤ K) ≤ (eμ/t)^t` for `t ≥ 0`. -/
theorem count_tail {X : Fin L → ((j : Fin L) → Rec j) → ℝ} {T : Finset (Fin L)} {p : ℝ}
    (hadapt : ∀ i, DependsUpTo i (X i)) (h0 : ∀ i r, 0 ≤ X i r) (h1 : ∀ i r, X i r ≤ 1)
    (hT : ∀ i, i ∉ T → ∀ r, X i r = 0) (hp : ∀ i, i ∈ T → ∀ r, P.condExp i (X i) r ≤ p)
    {μ t : ℝ} (hμ : T.card * p ≤ μ) (ht : 0 ≤ t) :
    P.law.toOuterMeasure {r | t ≤ ∑ i, X i r} ≤ ENNReal.ofReal ((Real.exp 1 * μ / t) ^ t) := by
  obtain ⟨r₀, -⟩ := P.law.support_nonempty
  have hW := P.sum_condExp_le_card_mul hT hp
  have hμ0 : 0 ≤ μ :=
    ((Finset.sum_nonneg fun i _ => P.condExp_nonneg (h0 i) r₀).trans (hW r₀)).trans hμ
  refine le_trans (MeasureTheory.measure_mono fun r hr => ?_)
    (P.count_tail_budget hadapt h0 h1 hμ0 ht)
  simp only [Set.mem_setOf_eq] at hr ⊢
  exact ⟨hr, (hW r).trans hμ⟩

/-- **Multiplicative count tail** ([L8](5)): under the hypotheses of `count_tail`,
`P((1+η)μ ≤ K) ≤ exp(-η²μ/(2+η))` for `η ≥ 0`; with `η = 1` and `μ = δN` the number of
successful returns is `≤ 2δN` except on mass `exp(-δN/3)`. -/
theorem count_mul_tail {X : Fin L → ((j : Fin L) → Rec j) → ℝ} {T : Finset (Fin L)} {p : ℝ}
    (hadapt : ∀ i, DependsUpTo i (X i)) (h0 : ∀ i r, 0 ≤ X i r) (h1 : ∀ i r, X i r ≤ 1)
    (hT : ∀ i, i ∉ T → ∀ r, X i r = 0) (hp : ∀ i, i ∈ T → ∀ r, P.condExp i (X i) r ≤ p)
    {μ η : ℝ} (hμ : T.card * p ≤ μ) (hη : 0 ≤ η) :
    P.law.toOuterMeasure {r | (1 + η) * μ ≤ ∑ i, X i r} ≤
      ENNReal.ofReal (Real.exp (-(η ^ 2 * μ / (2 + η)))) := by
  obtain ⟨r₀, -⟩ := P.law.support_nonempty
  have hW := P.sum_condExp_le_card_mul hT hp
  have hμ0 : 0 ≤ μ :=
    ((Finset.sum_nonneg fun i _ => P.condExp_nonneg (h0 i) r₀).trans (hW r₀)).trans hμ
  refine le_trans (MeasureTheory.measure_mono fun r hr => ?_)
    (P.count_mul_tail_budget hadapt h0 h1 hμ0 hη)
  simp only [Set.mem_setOf_eq] at hr ⊢
  exact ⟨hr, (hW r).trans hμ⟩

end Records

/-! ### Tails from moment generating functions -/

section MGFTails

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}

/-- **Sub-gamma (Bernstein-type) tail.**  If, for `c|s| < 1`, `e^{sX}` is integrable and
`mgf X μ s ≤ M exp(s a + v s²/(2(1 - c|s|)))`, then
`μ{t ≤ |X - a|} ≤ 2M exp(-t²/(2(v + ct)))` for `t ≥ 0`.  `μ` is any finite measure (for example
`ν_ψ` of a subnormalised `ψ`); `M` absorbs its total mass. -/
theorem subgamma_tail {a v c M : ℝ} (hv : 0 ≤ v) (hc : 0 ≤ c)
    (hint : ∀ s : ℝ, c * |s| < 1 → Integrable (fun ω => Real.exp (s * X ω)) μ)
    (hmgf : ∀ s : ℝ, c * |s| < 1 →
      mgf X μ s ≤ M * Real.exp (s * a + v * s ^ 2 / (2 * (1 - c * |s|))))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |X ω - a|} ≤ 2 * M * Real.exp (-(t ^ 2) / (2 * (v + c * t))) := by
  have hM : 0 ≤ M := by
    have h0 := mgf_nonneg.trans (hmgf 0 (by rw [abs_zero, mul_zero]; exact zero_lt_one))
    exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 h0
  obtain ⟨θ, hθ0, hcθ, hθ⟩ := LAppChernoffAAux.subgamma_exponent hv hc ht
  have hcθ' : c * |θ| < 1 := by rwa [abs_of_nonneg hθ0]
  have hcθ'' : c * |-θ| < 1 := by rwa [abs_neg, abs_of_nonneg hθ0]
  -- upper tail: Chernoff at `θ`
  have hup : μ.real {ω | a + t ≤ X ω} ≤ M * Real.exp (-(t ^ 2) / (2 * (v + c * t))) := by
    refine (measure_ge_le_exp_mul_mgf (a + t) hθ0 (hint θ hcθ')).trans ?_
    refine (mul_le_mul_of_nonneg_left (hmgf θ hcθ') (Real.exp_pos _).le).trans ?_
    rw [abs_of_nonneg hθ0, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_trans (le_of_eq ?_) hθ)) hM
    ring
  -- lower tail: Chernoff at `-θ`
  have hlow : μ.real {ω | X ω ≤ a - t} ≤ M * Real.exp (-(t ^ 2) / (2 * (v + c * t))) := by
    refine (measure_le_le_exp_mul_mgf (a - t) (neg_nonpos.2 hθ0) (hint (-θ) hcθ'')).trans ?_
    refine (mul_le_mul_of_nonneg_left (hmgf (-θ) hcθ'') (Real.exp_pos _).le).trans ?_
    rw [abs_neg, abs_of_nonneg hθ0, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_trans (le_of_eq ?_) hθ)) hM
    ring
  have hsub : {ω | t ≤ |X ω - a|} ⊆ {ω | a + t ≤ X ω} ∪ {ω | X ω ≤ a - t} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
    rcases le_or_gt 0 (X ω - a) with h | h
    · rw [abs_of_nonneg h] at hω
      left
      linarith
    · rw [abs_of_neg h] at hω
      right
      linarith
  calc μ.real {ω | t ≤ |X ω - a|} ≤ μ.real ({ω | a + t ≤ X ω} ∪ {ω | X ω ≤ a - t}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | a + t ≤ X ω} + μ.real {ω | X ω ≤ a - t} := measureReal_union_le _ _
    _ ≤ M * Real.exp (-(t ^ 2) / (2 * (v + c * t))) +
          M * Real.exp (-(t ^ 2) / (2 * (v + c * t))) := add_le_add hup hlow
    _ = 2 * M * Real.exp (-(t ^ 2) / (2 * (v + c * t))) := by ring

/-- **Gamma tail from the MGF** (`tail_of_mgf` of the plan; [H12], [H13], [H22]): if
`mgf X μ s ≤ M (1 - s)^{-h}` for `|s| < 1` (a unit-scale gamma variable of shape `h`, possibly
subnormalised), then `μ{u ≤ |X - h|} ≤ 2M exp(-min(u²/h, u)/4)` for `u ≥ 0`. -/
theorem tail_of_mgf {h M : ℝ}
    (hint : ∀ s : ℝ, |s| < 1 → Integrable (fun ω => Real.exp (s * X ω)) μ)
    (hmgf : ∀ s : ℝ, |s| < 1 → mgf X μ s ≤ M * (1 - s) ^ (-h))
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | u ≤ |X ω - h|} ≤ 2 * M * Real.exp (-(min (u ^ 2 / h) u / 4)) := by
  have h00 : |(0 : ℝ)| < 1 := by rw [abs_zero]; exact zero_lt_one
  have huniv : μ.real Set.univ ≤ M := by
    have := hmgf 0 h00
    rwa [mgf_zero', sub_zero, Real.one_rpow, mul_one] at this
  have hM : 0 ≤ M := measureReal_nonneg.trans huniv
  rcases le_or_gt h 0 with hh | hh
  · -- `h ≤ 0`: the bound is at least `2M ≥ μ(univ)`
    have hexp : 1 ≤ Real.exp (-(min (u ^ 2 / h) u / 4)) := by
      apply Real.one_le_exp
      have h1 : u ^ 2 / h ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg u) hh
      have h2 : min (u ^ 2 / h) u ≤ 0 := (min_le_left _ _).trans h1
      linarith
    calc μ.real {ω | u ≤ |X ω - h|} ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ ≤ M := huniv
      _ ≤ 2 * M * 1 := by linarith
      _ ≤ 2 * M * Real.exp (-(min (u ^ 2 / h) u / 4)) :=
          mul_le_mul_of_nonneg_left hexp (by linarith)
  · -- `h > 0`: `subgamma_tail` with `(a, v, c) = (h, h, 1)`
    have hsub := subgamma_tail (μ := μ) (X := X) (a := h) (v := h) (c := 1) (M := M) hh.le
      zero_le_one (fun s hs => hint s (by rwa [one_mul] at hs))
      (fun s hs => by
        have hs' : |s| < 1 := by rwa [one_mul] at hs
        rw [one_mul]
        exact (hmgf s hs').trans
          (mul_le_mul_of_nonneg_left (one_sub_rpow_neg_le_exp hh.le hs') hM))
      hu
    refine hsub.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith))
    rw [one_mul, neg_div]
    exact neg_le_neg (LAppChernoffAAux.min_div_four_le hh hu)

/-- **Gamma shape plus a binomial count** (`eq:gen`, [H25]): if
`mgf X μ s ≤ M (1 - s)^{-h} (1 - q + q (1 - s)⁻¹)^l` for `|s| < 1` (shape `h + Bin(l, q)`; in
`eq:gen` `h = n`, `q = 1/n`), then `μ{u ≤ |X - (h + lq)|} ≤ 2M exp(-u²/(2(h + 2lq + u)))`. -/
theorem gamma_binomial_tail {h q M : ℝ} {l : ℕ} (hh : 0 ≤ h) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hint : ∀ s : ℝ, |s| < 1 → Integrable (fun ω => Real.exp (s * X ω)) μ)
    (hmgf : ∀ s : ℝ, |s| < 1 →
      mgf X μ s ≤ M * (1 - s) ^ (-h) * (1 - q + q * (1 - s)⁻¹) ^ l)
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | u ≤ |X ω - (h + l * q)|} ≤
      2 * M * Real.exp (-(u ^ 2) / (2 * (h + 2 * l * q + u))) := by
  have hlq : 0 ≤ (l : ℝ) * q := mul_nonneg (Nat.cast_nonneg l) hq0
  have h00 : |(0 : ℝ)| < 1 := by rw [abs_zero]; exact zero_lt_one
  have hM : 0 ≤ M := by
    have := hmgf 0 h00
    rw [mgf_zero', sub_zero, Real.one_rpow, mul_one, inv_one, mul_one, sub_add_cancel, one_pow,
      mul_one] at this
    exact measureReal_nonneg.trans this
  -- the MGF is sub-gamma with `(a, v, c) = (h + l q, h + 2 l q, 1)`
  have key : ∀ s : ℝ, 1 * |s| < 1 → mgf X μ s ≤
      M * Real.exp (s * (h + l * q) + (h + 2 * l * q) * s ^ 2 / (2 * (1 - 1 * |s|))) := by
    intro s hs
    rw [one_mul] at hs ⊢
    have h1s : 0 < 1 - s := by linarith [le_abs_self s]
    have h1s' : 1 - s ≠ 0 := h1s.ne'
    have hD : 0 < 1 - |s| := by linarith
    have hy : 0 ≤ (1 - s)⁻¹ := (inv_pos.2 h1s).le
    have hA := one_sub_rpow_neg_le_exp hh hs
    have hB := one_sub_add_mul_pow_le_exp hq0 hq1 hy l
    -- `(1 - s)⁻¹ - 1 = s + s²/(1 - s) ≤ s + s²/(1 - |s|)`
    have hC : (l : ℝ) * q * ((1 - s)⁻¹ - 1) ≤ l * q * (s + 2 * s ^ 2 / (2 * (1 - |s|))) := by
      refine mul_le_mul_of_nonneg_left ?_ hlq
      have e : (1 - s)⁻¹ - 1 = s + s ^ 2 / (1 - s) := by
        field_simp
        ring
      have h2s : 2 * s ^ 2 / (2 * (1 - |s|)) = s ^ 2 / (1 - |s|) :=
        mul_div_mul_left _ _ two_ne_zero
      rw [e, h2s]
      have : s ^ 2 / (1 - s) ≤ s ^ 2 / (1 - |s|) :=
        div_le_div_of_nonneg_left (sq_nonneg s) hD (by linarith [le_abs_self s])
      linarith
    have hpos2 : 0 ≤ (1 - q + q * (1 - s)⁻¹) ^ l :=
      pow_nonneg (by nlinarith [mul_nonneg hq0 hy]) l
    calc mgf X μ s ≤ M * (1 - s) ^ (-h) * (1 - q + q * (1 - s)⁻¹) ^ l := hmgf s hs
      _ ≤ M * Real.exp (s * h + h * s ^ 2 / (2 * (1 - |s|))) *
            Real.exp (l * q * ((1 - s)⁻¹ - 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA hM) hB hpos2
            (mul_nonneg hM (Real.exp_pos _).le)
      _ ≤ M * Real.exp (s * h + h * s ^ 2 / (2 * (1 - |s|))) *
            Real.exp (l * q * (s + 2 * s ^ 2 / (2 * (1 - |s|)))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hC) (mul_nonneg hM (Real.exp_pos _).le)
      _ = M * Real.exp (s * (h + l * q) + (h + 2 * l * q) * s ^ 2 / (2 * (1 - |s|))) := by
          rw [mul_assoc M, ← Real.exp_add]
          congr 2
          ring
  have hres := subgamma_tail (μ := μ) (X := X) (a := h + l * q) (v := h + 2 * l * q) (c := 1)
    (M := M) (by positivity) zero_le_one (fun s hs => hint s (by rwa [one_mul] at hs)) key hu
  rwa [one_mul] at hres

end MGFTails

end Indefinite.LApp
