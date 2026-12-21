import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Algebra.BigOperators.Field

/-!
# Finite record processes: conditional expectations given the past

First part of the module `LAppFreedman` (Freedman's inequality): the probability layer.
Plan: lower-bound appendix outline §5.1 (`LAppFreedman`) and E4; Tier C outline Part 5.6
and sub-project X3.  Consumers import `Indefinite.LAppFreedman`, which re-exports this file.

Paper: Appendix E (`app:sampling`, `sections/sampling.tex`).  All proof devices of that appendix
(sample coins, design outcomes, survivor filters, binary POVMs, extra coins) are recorded
classically, one finite record per slot, and the joint law of the records is a finite probability
`P(r) = ‖Π_r 𝒲 v‖²` filtered by the slots (decision (D-b) of the LApp plan).  Freedman's
inequality (`eq:freedman`, Tropp 2011, Thm. 1.1) is applied to martingales on this filtration.

## Contents

* `Records L Rec`: a law (`PMF`) on record sequences `r : (i : Fin L) → Rec i`; every `Rec i` is
  finite.  `Records.ofMass` builds one from real weights.
* `DependsUpTo i f` / `DependsBefore i f`: `f` is a function of the records at the steps `≤ i`
  ("adapted at `i`") / at the steps `< i` ("predictable at `i`").
* `prefixSet k r`, `prefixMass k r`: the sequences that agree with `r` at the first `k` steps, and
  their probability (`prefixMass 0 r = 1`, `prefixMass L r = mass r`).
* `mass`, `expect`, `condExp i f` and `condProb i S`: conditional expectation (probability) given
  the records at the steps `< i`, a ratio of finite sums.  On a past of probability zero
  `condExp i f r = 0`, so all identities below hold at every `r`, without "almost surely".

Main facts: linearity, positivity and bounds for `condExp`; factors known before step `i` pull out
(`condExp_mul_of_dependsBefore`); centering (`condExp_centered`) and the conditional variance bound
(`condExp_sq_centered_le`), which turn any adapted bounded process into martingale differences;
the tower property (`expect_mul_condExp`); Markov's inequality
(`toOuterMeasure_le_ofReal_expect_div`).  The prefix formulas that compute conditional
probabilities from prefix states (`prefixMass_eq_of_marginal`, `condExp_eq_sum_update`,
`condProb_next_eq`) are in `LAppFreedman` (the split only balances the file sizes).

Probabilities of events are written `P.law.toOuterMeasure S` (no measurable structure is needed;
the union bounds of `MeasureTheory` apply).  With a measurable space with measurable singletons,
`PMF.toMeasure_apply_eq_toOuterMeasure` converts to `P.law.toMeasure S`.
-/

namespace Indefinite.LApp

/-- A finite record process with `L` steps: a law on the record sequences
`r : (i : Fin L) → Rec i`.  The record of step `i` takes values in `Rec i` (finite in all uses). -/
structure Records (L : ℕ) (Rec : Fin L → Type*) where
  /-- The joint law of the records. -/
  law : PMF ((i : Fin L) → Rec i)

namespace Records

variable {L : ℕ} {Rec : Fin L → Type*}

/-! ### Functions of the past -/

section Depends

variable {β γ δ : Type*}

/-- `f` is a function of the records at the steps `j ≤ i` (adapted at `i`). -/
def DependsUpTo (i : Fin L) (f : ((j : Fin L) → Rec j) → β) : Prop :=
  ∀ r r' : (j : Fin L) → Rec j, (∀ j, j ≤ i → r j = r' j) → f r = f r'

/-- `f` is a function of the records at the steps `j < i` (predictable at `i`: it is known before
the record of step `i` is drawn). -/
def DependsBefore (i : Fin L) (f : ((j : Fin L) → Rec j) → β) : Prop :=
  ∀ r r' : (j : Fin L) → Rec j, (∀ j, j < i → r j = r' j) → f r = f r'

theorem DependsBefore.dependsUpTo {i : Fin L} {f : ((j : Fin L) → Rec j) → β}
    (h : DependsBefore i f) : DependsUpTo i f :=
  fun r r' hr => h r r' fun j hj => hr j hj.le

theorem DependsUpTo.mono {i i' : Fin L} {f : ((j : Fin L) → Rec j) → β}
    (h : DependsUpTo i f) (hii' : i ≤ i') : DependsUpTo i' f :=
  fun r r' hr => h r r' fun j hj => hr j (hj.trans hii')

theorem DependsBefore.mono {i i' : Fin L} {f : ((j : Fin L) → Rec j) → β}
    (h : DependsBefore i f) (hii' : i ≤ i') : DependsBefore i' f :=
  fun r r' hr => h r r' fun j hj => hr j (hj.trans_le hii')

/-- A function adapted at `i` is predictable at every later step. -/
theorem DependsUpTo.dependsBefore {i i' : Fin L} {f : ((j : Fin L) → Rec j) → β}
    (h : DependsUpTo i f) (hii' : i < i') : DependsBefore i' f :=
  fun r r' hr => h r r' fun j hj => hr j (hj.trans_lt hii')

theorem dependsUpTo_const (i : Fin L) (b : β) :
    DependsUpTo i (fun _ : (j : Fin L) → Rec j => b) :=
  fun _ _ _ => rfl

theorem dependsBefore_const (i : Fin L) (b : β) :
    DependsBefore i (fun _ : (j : Fin L) → Rec j => b) :=
  fun _ _ _ => rfl

/-- The record of step `i` itself is adapted at `i`. -/
theorem dependsUpTo_apply (i : Fin L) : DependsUpTo i (fun r : (j : Fin L) → Rec j => r i) :=
  fun _ _ hr => hr i le_rfl

theorem DependsUpTo.comp {i : Fin L} {f : ((j : Fin L) → Rec j) → β} (h : DependsUpTo i f)
    (F : β → γ) : DependsUpTo i (fun r => F (f r)) :=
  fun r r' hr => congrArg F (h r r' hr)

theorem DependsBefore.comp {i : Fin L} {f : ((j : Fin L) → Rec j) → β} (h : DependsBefore i f)
    (F : β → γ) : DependsBefore i (fun r => F (f r)) :=
  fun r r' hr => congrArg F (h r r' hr)

theorem DependsUpTo.comp₂ {i : Fin L} {f : ((j : Fin L) → Rec j) → β}
    {g : ((j : Fin L) → Rec j) → γ} (hf : DependsUpTo i f) (hg : DependsUpTo i g)
    (F : β → γ → δ) : DependsUpTo i (fun r => F (f r) (g r)) :=
  fun r r' hr => congrArg₂ F (hf r r' hr) (hg r r' hr)

theorem DependsBefore.comp₂ {i : Fin L} {f : ((j : Fin L) → Rec j) → β}
    {g : ((j : Fin L) → Rec j) → γ} (hf : DependsBefore i f) (hg : DependsBefore i g)
    (F : β → γ → δ) : DependsBefore i (fun r => F (f r) (g r)) :=
  fun r r' hr => congrArg₂ F (hf r r' hr) (hg r r' hr)

theorem DependsUpTo.finset_sum {ι : Type*} {i : Fin L} (s : Finset ι)
    {f : ι → ((j : Fin L) → Rec j) → ℝ} (h : ∀ k ∈ s, DependsUpTo i (f k)) :
    DependsUpTo i (fun r => ∑ k ∈ s, f k r) :=
  fun r r' hr => Finset.sum_congr rfl fun k hk => h k hk r r' hr

theorem DependsBefore.finset_sum {ι : Type*} {i : Fin L} (s : Finset ι)
    {f : ι → ((j : Fin L) → Rec j) → ℝ} (h : ∀ k ∈ s, DependsBefore i (f k)) :
    DependsBefore i (fun r => ∑ k ∈ s, f k r) :=
  fun r r' hr => Finset.sum_congr rfl fun k hk => h k hk r r' hr

end Depends

/-! ### Prefixes -/

/-- The record sequences that agree with `r` at the first `k` steps (the steps `j` with `j < k`).
`prefixSet i r` (for `i : Fin L`) is the past of `r` before step `i`. -/
def prefixSet (k : ℕ) (r : (j : Fin L) → Rec j) : Set ((j : Fin L) → Rec j) :=
  {r' | ∀ j : Fin L, (j : ℕ) < k → r' j = r j}

theorem mem_prefixSet_self (k : ℕ) (r : (j : Fin L) → Rec j) : r ∈ prefixSet k r :=
  fun _ _ => rfl

theorem prefixSet_congr {k : ℕ} {r r' : (j : Fin L) → Rec j}
    (h : ∀ j : Fin L, (j : ℕ) < k → r j = r' j) : prefixSet k r = prefixSet k r' := by
  ext r''
  exact ⟨fun h' j hj => (h' j hj).trans (h j hj), fun h' j hj => (h' j hj).trans (h j hj).symm⟩

theorem prefixSet_zero (r : (j : Fin L) → Rec j) : prefixSet 0 r = Set.univ :=
  Set.eq_univ_of_forall fun _ _ hj => absurd hj (Nat.not_lt_zero _)

theorem prefixSet_of_le {k : ℕ} (hk : L ≤ k) (r : (j : Fin L) → Rec j) :
    prefixSet k r = {r} := by
  ext r'
  simp only [Set.mem_singleton_iff]
  exact ⟨fun h => funext fun j => h j (lt_of_lt_of_le j.isLt hk), fun h j _ => congrFun h j⟩

/-! ### Masses, expectations and conditional expectations -/

variable (P : Records L Rec)

/-- The probability of the record sequence `r`, as a real number. -/
noncomputable def mass (r : (j : Fin L) → Rec j) : ℝ :=
  (P.law r).toReal

theorem mass_nonneg (r : (j : Fin L) → Rec j) : 0 ≤ P.mass r :=
  ENNReal.toReal_nonneg

theorem ofReal_mass (r : (j : Fin L) → Rec j) : ENNReal.ofReal (P.mass r) = P.law r :=
  ENNReal.ofReal_toReal (P.law.apply_ne_top r)

theorem mass_pos_iff (r : (j : Fin L) → Rec j) : 0 < P.mass r ↔ P.law r ≠ 0 := by
  rw [mass, ENNReal.toReal_pos_iff]
  exact ⟨fun h => h.1.ne', fun h => ⟨pos_iff_ne_zero.2 h, P.law.apply_lt_top r⟩⟩

theorem toOuterMeasure_le_one (S : Set ((j : Fin L) → Rec j)) : P.law.toOuterMeasure S ≤ 1 :=
  (MeasureTheory.measure_mono (Set.subset_univ S)).trans
    (le_of_eq ((P.law.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)))

variable [∀ i, Fintype (Rec i)]

/-- A record process from real weights `w ≥ 0` with `∑ w = 1` (for instance the squared norms
`‖Π_r 𝒲 v‖²` of decision (D-b)). -/
noncomputable def ofMass (w : ((j : Fin L) → Rec j) → ℝ) (hw : ∀ r, 0 ≤ w r)
    (hsum : ∑ r, w r = 1) : Records L Rec where
  law := PMF.ofFintype (fun r => ENNReal.ofReal (w r)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => hw r), hsum, ENNReal.ofReal_one])

theorem mass_ofMass (w : ((j : Fin L) → Rec j) → ℝ) (hw : ∀ r, 0 ≤ w r)
    (hsum : ∑ r, w r = 1) (r : (j : Fin L) → Rec j) : (ofMass w hw hsum).mass r = w r := by
  simp only [mass, ofMass, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw r)]

theorem sum_mass : ∑ r, P.mass r = 1 := by
  have h1 : ∑ r, P.law r = 1 := by
    have h := P.law.toOuterMeasure_apply_finset Finset.univ
    rw [Finset.coe_univ, (P.law.toOuterMeasure_apply_eq_one_iff Set.univ).2
      (Set.subset_univ _)] at h
    exact h.symm
  simp only [mass]
  rw [← ENNReal.toReal_sum (fun r _ => P.law.apply_ne_top r), h1, ENNReal.toReal_one]

/-- The expectation of a real function of the records. -/
noncomputable def expect (f : ((j : Fin L) → Rec j) → ℝ) : ℝ :=
  ∑ r, P.mass r * f r

/-- The probability that the first `k` records agree with those of `r`. -/
noncomputable def prefixMass (k : ℕ) (r : (j : Fin L) → Rec j) : ℝ :=
  ∑ r', (prefixSet k r).indicator P.mass r'

/-- The conditional expectation of `f` given the records at the steps `< i`, evaluated at `r`:
the average of `f` over the sequences with the same past as `r`.  It is `0` when that past has
probability zero. -/
noncomputable def condExp (i : Fin L) (f : ((j : Fin L) → Rec j) → ℝ)
    (r : (j : Fin L) → Rec j) : ℝ :=
  (∑ r', (prefixSet i r).indicator (fun r'' => P.mass r'' * f r'') r') / P.prefixMass i r

/-- The conditional probability of the event `S` given the records at the steps `< i`. -/
noncomputable def condProb (i : Fin L) (S : Set ((j : Fin L) → Rec j))
    (r : (j : Fin L) → Rec j) : ℝ :=
  P.condExp i (S.indicator fun _ => 1) r

/-! ### Probabilities of events -/

/-- The probability of an event is the expectation of its indicator. -/
theorem toOuterMeasure_eq_ofReal_expect (S : Set ((j : Fin L) → Rec j)) :
    P.law.toOuterMeasure S = ENNReal.ofReal (P.expect (S.indicator fun _ => 1)) := by
  have hnn : ∀ r ∈ (Finset.univ : Finset ((j : Fin L) → Rec j)),
      0 ≤ P.mass r * S.indicator (fun _ => (1 : ℝ)) r := fun r _ =>
    mul_nonneg (P.mass_nonneg r) (Set.indicator_nonneg (fun _ _ => zero_le_one) r)
  rw [PMF.toOuterMeasure_apply_fintype, expect, ENNReal.ofReal_sum_of_nonneg hnn]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r ∈ S
  · simp only [Set.indicator_of_mem hr, mul_one, P.ofReal_mass]
  · simp only [Set.indicator_of_notMem hr, mul_zero, ENNReal.ofReal_zero]

/-- Markov's inequality. -/
theorem toOuterMeasure_le_ofReal_expect_div {f : ((j : Fin L) → Rec j) → ℝ} {a : ℝ}
    (hf : ∀ r, 0 ≤ f r) (ha : 0 < a) :
    P.law.toOuterMeasure {r | a ≤ f r} ≤ ENNReal.ofReal (P.expect f / a) := by
  rw [P.toOuterMeasure_eq_ofReal_expect]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [expect, expect, Finset.sum_div]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (P.mass_nonneg r)
  by_cases hr : a ≤ f r
  · rw [Set.indicator_of_mem (show r ∈ {r | a ≤ f r} from hr), le_div_iff₀ ha, one_mul]
    exact hr
  · rw [Set.indicator_of_notMem (show r ∉ {r | a ≤ f r} from hr)]
    exact div_nonneg (hf r) ha.le

/-! ### Prefix masses -/

theorem prefixMass_nonneg (k : ℕ) (r : (j : Fin L) → Rec j) : 0 ≤ P.prefixMass k r :=
  Finset.sum_nonneg fun r' _ => Set.indicator_nonneg (fun r'' _ => P.mass_nonneg r'') r'

theorem prefixMass_congr {k : ℕ} {r r' : (j : Fin L) → Rec j}
    (h : ∀ j : Fin L, (j : ℕ) < k → r j = r' j) : P.prefixMass k r = P.prefixMass k r' := by
  simp only [prefixMass, prefixSet_congr h]

theorem mass_le_prefixMass (k : ℕ) (r : (j : Fin L) → Rec j) : P.mass r ≤ P.prefixMass k r := by
  unfold prefixMass
  calc P.mass r = (prefixSet k r).indicator P.mass r :=
        (Set.indicator_of_mem (mem_prefixSet_self k r) _).symm
    _ ≤ ∑ r', (prefixSet k r).indicator P.mass r' :=
        Finset.single_le_sum (f := fun r' => (prefixSet k r).indicator P.mass r')
          (fun r' _ => Set.indicator_nonneg (fun r'' _ => P.mass_nonneg r'') r')
          (Finset.mem_univ r)

theorem prefixMass_pos {r : (j : Fin L) → Rec j} (hr : P.law r ≠ 0) (k : ℕ) :
    0 < P.prefixMass k r :=
  lt_of_lt_of_le ((P.mass_pos_iff r).2 hr) (P.mass_le_prefixMass k r)

theorem prefixMass_zero (r : (j : Fin L) → Rec j) : P.prefixMass 0 r = 1 := by
  simp only [prefixMass, prefixSet_zero, Set.indicator_univ, P.sum_mass]

theorem prefixMass_of_le {k : ℕ} (hk : L ≤ k) (r : (j : Fin L) → Rec j) :
    P.prefixMass k r = P.mass r := by
  rw [prefixMass, prefixSet_of_le hk, Finset.sum_eq_single r]
  · exact Set.indicator_of_mem (Set.mem_singleton r) _
  · intro b _ hb
    exact Set.indicator_of_notMem (fun h => hb (Set.mem_singleton_iff.1 h)) _
  · intro h
    exact absurd (Finset.mem_univ r) h

/-- `condExp` as a weighted average: the weights are the masses on the past of `r`. -/
private theorem condExp_eq_sum (i : Fin L) (f : ((j : Fin L) → Rec j) → ℝ)
    (r : (j : Fin L) → Rec j) :
    P.condExp i f r =
      (∑ r', (prefixSet (i : ℕ) r).indicator P.mass r' * f r') / P.prefixMass i r := by
  unfold condExp
  congr 1
  exact Finset.sum_congr rfl fun r' _ => Set.indicator_mul_left _ _ _

/-! ### Conditional expectations -/

theorem condExp_of_prefixMass_eq_zero {i : Fin L} {r : (j : Fin L) → Rec j}
    (h : P.prefixMass i r = 0) (f : ((j : Fin L) → Rec j) → ℝ) : P.condExp i f r = 0 := by
  rw [condExp, h, div_zero]

/-- `condExp i f` is known before step `i`. -/
theorem dependsBefore_condExp (i : Fin L) (f : ((j : Fin L) → Rec j) → ℝ) :
    DependsBefore i (P.condExp i f) := by
  intro r r' h
  have hs : prefixSet (i : ℕ) r = prefixSet (i : ℕ) r' := prefixSet_congr fun j hj => h j hj
  simp only [condExp, prefixMass, hs]

/-- `condExp` only sees the values of `f` on the past of `r`. -/
theorem condExp_congr {i : Fin L} {r : (j : Fin L) → Rec j} {f g : ((j : Fin L) → Rec j) → ℝ}
    (h : ∀ r' ∈ prefixSet i r, f r' = g r') : P.condExp i f r = P.condExp i g r := by
  rw [condExp_eq_sum, condExp_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun r' _ => ?_
  by_cases hr : r' ∈ prefixSet (i : ℕ) r
  · rw [h r' hr]
  · rw [Set.indicator_of_notMem hr, zero_mul, zero_mul]

theorem condExp_add (i : Fin L) (f g : ((j : Fin L) → Rec j) → ℝ) (r : (j : Fin L) → Rec j) :
    P.condExp i (fun r' => f r' + g r') r = P.condExp i f r + P.condExp i g r := by
  rw [condExp_eq_sum, condExp_eq_sum, condExp_eq_sum, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun r' _ => mul_add _ _ _

theorem condExp_const_mul (i : Fin L) (c : ℝ) (f : ((j : Fin L) → Rec j) → ℝ)
    (r : (j : Fin L) → Rec j) : P.condExp i (fun r' => c * f r') r = c * P.condExp i f r := by
  rw [condExp_eq_sum, condExp_eq_sum, mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun r' _ => by ring

theorem condExp_neg (i : Fin L) (f : ((j : Fin L) → Rec j) → ℝ) (r : (j : Fin L) → Rec j) :
    P.condExp i (fun r' => -f r') r = -P.condExp i f r := by
  simpa using P.condExp_const_mul i (-1) f r

theorem condExp_sub (i : Fin L) (f g : ((j : Fin L) → Rec j) → ℝ) (r : (j : Fin L) → Rec j) :
    P.condExp i (fun r' => f r' - g r') r = P.condExp i f r - P.condExp i g r := by
  have h := P.condExp_add i f (fun r' => -g r') r
  rw [P.condExp_neg i g r] at h
  simpa [sub_eq_add_neg] using h

theorem condExp_sum {ι : Type*} (s : Finset ι) (i : Fin L)
    (f : ι → ((j : Fin L) → Rec j) → ℝ) (r : (j : Fin L) → Rec j) :
    P.condExp i (fun r' => ∑ k ∈ s, f k r') r = ∑ k ∈ s, P.condExp i (f k) r := by
  simp only [condExp_eq_sum]
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r' _ => Finset.mul_sum _ _ _

/-- A factor known before step `i` pulls out of the conditional expectation. -/
theorem condExp_mul_of_dependsBefore {i : Fin L} {g : ((j : Fin L) → Rec j) → ℝ}
    (hg : DependsBefore i g) (f : ((j : Fin L) → Rec j) → ℝ) (r : (j : Fin L) → Rec j) :
    P.condExp i (fun r' => g r' * f r') r = g r * P.condExp i f r := by
  rw [← P.condExp_const_mul i (g r) f r]
  exact P.condExp_congr fun r' hr' => by rw [hg r' r fun j hj => hr' j hj]

/-- On a past of positive probability, constants are their own conditional expectation. -/
theorem condExp_const_of_ne {i : Fin L} {r : (j : Fin L) → Rec j} (h : P.prefixMass i r ≠ 0)
    (c : ℝ) : P.condExp i (fun _ => c) r = c := by
  rw [condExp_eq_sum, ← Finset.sum_mul]
  exact mul_div_cancel_left₀ c h

theorem condExp_mono {i : Fin L} {f g : ((j : Fin L) → Rec j) → ℝ} (h : ∀ r, f r ≤ g r)
    (r : (j : Fin L) → Rec j) : P.condExp i f r ≤ P.condExp i g r := by
  rw [condExp_eq_sum, condExp_eq_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun r' _ => mul_le_mul_of_nonneg_left (h r')
    (Set.indicator_nonneg (fun r'' _ => P.mass_nonneg r'') r')) (P.prefixMass_nonneg _ _)

theorem condExp_nonneg {i : Fin L} {f : ((j : Fin L) → Rec j) → ℝ} (h : ∀ r, 0 ≤ f r)
    (r : (j : Fin L) → Rec j) : 0 ≤ P.condExp i f r := by
  rw [condExp_eq_sum]
  exact div_nonneg (Finset.sum_nonneg fun r' _ => mul_nonneg
    (Set.indicator_nonneg (fun r'' _ => P.mass_nonneg r'') r') (h r')) (P.prefixMass_nonneg _ _)

theorem condExp_le_const {i : Fin L} {f : ((j : Fin L) → Rec j) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ r, f r ≤ c) (r : (j : Fin L) → Rec j) : P.condExp i f r ≤ c := by
  by_cases h0 : P.prefixMass i r = 0
  · rw [P.condExp_of_prefixMass_eq_zero h0]
    exact hc
  · calc P.condExp i f r ≤ P.condExp i (fun _ => c) r := P.condExp_mono h r
      _ = c := P.condExp_const_of_ne h0 c

theorem abs_condExp_le {i : Fin L} {f : ((j : Fin L) → Rec j) → ℝ} {R : ℝ}
    (h : ∀ r, |f r| ≤ R) (r : (j : Fin L) → Rec j) : |P.condExp i f r| ≤ R := by
  have hR : 0 ≤ R := (abs_nonneg _).trans (h r)
  rw [abs_le]
  refine ⟨?_, P.condExp_le_const hR (fun r' => (le_abs_self _).trans (h r')) r⟩
  have h1 : P.condExp i (fun r' => -f r') r ≤ R :=
    P.condExp_le_const hR (fun r' => (neg_le_abs (f r')).trans (h r')) r
  rw [P.condExp_neg] at h1
  linarith

/-- Centering: `f - E[f | before i]` has conditional mean zero (at every `r`). -/
theorem condExp_centered (i : Fin L) (f : ((j : Fin L) → Rec j) → ℝ)
    (r : (j : Fin L) → Rec j) : P.condExp i (fun r' => f r' - P.condExp i f r') r = 0 := by
  by_cases h0 : P.prefixMass i r = 0
  · exact P.condExp_of_prefixMass_eq_zero h0 _
  have e : P.condExp i (fun r' => f r' - P.condExp i f r') r =
      P.condExp i (fun r' => f r' - P.condExp i f r) r :=
    P.condExp_congr fun r' hr' => by
      rw [P.dependsBefore_condExp i f r' r fun j hj => hr' j hj]
  rw [e, P.condExp_sub i f (fun _ => P.condExp i f r) r, P.condExp_const_of_ne h0, sub_self]

/-- The conditional variance is at most the conditional second moment. -/
theorem condExp_sq_centered_le (i : Fin L) (f : ((j : Fin L) → Rec j) → ℝ)
    (r : (j : Fin L) → Rec j) :
    P.condExp i (fun r' => (f r' - P.condExp i f r') ^ 2) r ≤ P.condExp i (fun r' => f r' ^ 2) r := by
  by_cases h0 : P.prefixMass i r = 0
  · rw [P.condExp_of_prefixMass_eq_zero h0, P.condExp_of_prefixMass_eq_zero h0]
  have e1 : P.condExp i (fun r' => (f r' - P.condExp i f r') ^ 2) r =
      P.condExp i (fun r' => f r' ^ 2 +
        ((-2 * P.condExp i f r) * f r' + P.condExp i f r ^ 2)) r :=
    P.condExp_congr fun r' hr' => by
      rw [P.dependsBefore_condExp i f r' r fun j hj => hr' j hj]
      ring
  have e2 : P.condExp i (fun r' => f r' ^ 2 +
        ((-2 * P.condExp i f r) * f r' + P.condExp i f r ^ 2)) r =
      P.condExp i (fun r' => f r' ^ 2) r +
        P.condExp i (fun r' => (-2 * P.condExp i f r) * f r' + P.condExp i f r ^ 2) r :=
    P.condExp_add i _ _ r
  have e3 : P.condExp i (fun r' => (-2 * P.condExp i f r) * f r' + P.condExp i f r ^ 2) r =
      P.condExp i (fun r' => (-2 * P.condExp i f r) * f r') r +
        P.condExp i (fun _ => P.condExp i f r ^ 2) r :=
    P.condExp_add i _ _ r
  rw [e1, e2, e3, P.condExp_const_mul, P.condExp_const_of_ne h0]
  nlinarith [sq_nonneg (P.condExp i f r)]

theorem condProb_nonneg (i : Fin L) (S : Set ((j : Fin L) → Rec j)) (r : (j : Fin L) → Rec j) :
    0 ≤ P.condProb i S r :=
  P.condExp_nonneg (fun r' => Set.indicator_nonneg (fun _ _ => zero_le_one) r') r

theorem condProb_le_one (i : Fin L) (S : Set ((j : Fin L) → Rec j)) (r : (j : Fin L) → Rec j) :
    P.condProb i S r ≤ 1 := by
  unfold condProb
  refine P.condExp_le_const zero_le_one (fun r' => ?_) r
  exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)

/-! ### Expectations and the tower property -/

theorem expect_add (f g : ((j : Fin L) → Rec j) → ℝ) :
    P.expect (fun r => f r + g r) = P.expect f + P.expect g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

theorem expect_const_mul (c : ℝ) (f : ((j : Fin L) → Rec j) → ℝ) :
    P.expect (fun r => c * f r) = c * P.expect f := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem expect_const (c : ℝ) : P.expect (fun _ => c) = c := by
  simp only [expect, ← Finset.sum_mul, sum_mass, one_mul]

theorem expect_mono {f g : ((j : Fin L) → Rec j) → ℝ} (h : ∀ r, f r ≤ g r) :
    P.expect f ≤ P.expect g :=
  Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h r) (P.mass_nonneg r)

theorem expect_nonneg {f : ((j : Fin L) → Rec j) → ℝ} (h : ∀ r, 0 ≤ f r) : 0 ≤ P.expect f :=
  Finset.sum_nonneg fun r _ => mul_nonneg (P.mass_nonneg r) (h r)

/-- Tower property: against a factor known before step `i`, `f` and `E[f | before i]` have the
same expectation. -/
theorem expect_mul_condExp {i : Fin L} {g : ((j : Fin L) → Rec j) → ℝ} (hg : DependsBefore i g)
    (f : ((j : Fin L) → Rec j) → ℝ) :
    P.expect (fun r => g r * P.condExp i f r) = P.expect (fun r => g r * f r) := by
  have key : ∀ r r' : (j : Fin L) → Rec j,
      P.mass r * g r / P.prefixMass i r * ((prefixSet (i : ℕ) r).indicator P.mass r' * f r') =
        (prefixSet (i : ℕ) r').indicator P.mass r *
          (g r' / P.prefixMass i r' * (P.mass r' * f r')) := by
    intro r r'
    by_cases h : r' ∈ prefixSet (i : ℕ) r
    · have h' : r ∈ prefixSet (i : ℕ) r' := fun j hj => (h j hj).symm
      have hgr : g r = g r' := hg r r' fun j hj => (h j hj).symm
      have hpm : P.prefixMass i r = P.prefixMass i r' :=
        P.prefixMass_congr fun j hj => (h j hj).symm
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h', hgr, hpm]
      ring
    · have h' : r ∉ prefixSet (i : ℕ) r' := fun h' => h fun j hj => (h' j hj).symm
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
      ring
  unfold expect
  calc ∑ r, P.mass r * (g r * P.condExp i f r)
      = ∑ r, ∑ r', P.mass r * g r / P.prefixMass i r *
          ((prefixSet (i : ℕ) r).indicator P.mass r' * f r') := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [condExp_eq_sum, ← Finset.mul_sum]
        ring
    _ = ∑ r', ∑ r, (prefixSet (i : ℕ) r').indicator P.mass r *
          (g r' / P.prefixMass i r' * (P.mass r' * f r')) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun r _ => key r r'
    _ = ∑ r', P.prefixMass i r' * (g r' / P.prefixMass i r' * (P.mass r' * f r')) :=
        Finset.sum_congr rfl fun r' _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ r', P.mass r' * (g r' * f r') := by
        refine Finset.sum_congr rfl fun r' _ => ?_
        by_cases h0 : P.prefixMass i r' = 0
        · have hm : P.mass r' = 0 :=
            le_antisymm ((P.mass_le_prefixMass i r').trans h0.le) (P.mass_nonneg r')
          rw [h0, hm]
          ring
        · calc P.prefixMass i r' * (g r' / P.prefixMass i r' * (P.mass r' * f r'))
              = P.mass r' * (g r' * f r') * (P.prefixMass i r' / P.prefixMass i r') := by ring
            _ = P.mass r' * (g r' * f r') := by rw [div_self h0, mul_one]

theorem expect_condExp (i : Fin L) (f : ((j : Fin L) → Rec j) → ℝ) :
    P.expect (P.condExp i f) = P.expect f := by
  simpa using P.expect_mul_condExp (dependsBefore_const i (1 : ℝ)) f

end Records

end Indefinite.LApp
