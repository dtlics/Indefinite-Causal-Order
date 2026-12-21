import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Choose

/-!
# Independent rotated copies of a finite design

A list of samples from a uniform mixture of K rotated copies of one design
chooses a copy label independently in each slot. Distinct labels let us use
independence of the rotations. Labels may repeat, so we bound the complete
contribution of all lists with a repeated label. This argument only needs
boundedness of the resulting observable, even for a discontinuous filter.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Indefinite.LApp.Haar

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A set of assignments with collisions has relative size at most |ι|²/K.
For a colliding assignment, record a witnessing pair of positions and
replace the repeated label in the first position by an arbitrary new one.
The overwritten label is recovered from the second position. -/
theorem collision_card_le {K : ℕ} (s : Finset (ι → Fin K))
    (hs : ∀ i ∈ s, ¬ Function.Injective i) :
    s.card * K ≤ Fintype.card ι ^ 2 * Fintype.card (ι → Fin K) := by
  classical
  have h : ∀ t : ↥s, ∃ a b, a ≠ b ∧ t.val a = t.val b := by
    intro t
    by_contra hbad
    apply hs t.val t.property
    intro a b hab
    exact Classical.byContradiction fun hne => hbad ⟨a, b, hne, hab⟩
  choose a b hne heq using h
  let enc : (↥s × Fin K) → (ι × ι) × (ι → Fin K) :=
    fun p => ((a p.1, b p.1), Function.update p.1.val (a p.1) p.2)
  have hi : Function.Injective enc := by
    rintro ⟨t, v⟩ ⟨u, w⟩ he
    simp only [enc, Prod.mk.injEq] at he
    obtain ⟨⟨ha, hb⟩, hup⟩ := he
    rw [← ha] at hup
    have hvw : v = w := by simpa using congrFun hup (a t)
    have htu : t.val = u.val := by
      funext j
      by_cases hj : j = a t
      · rw [hj, heq t, ha, heq u, ← hb]
        simpa only [Function.update_of_ne (hne t).symm] using congrFun hup (b t)
      · simpa only [Function.update_of_ne hj] using congrFun hup j
    exact Prod.ext (Subtype.ext htu) hvw
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, pow_two] using
    Fintype.card_le_of_injective enc hi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A quantitative bound for the mean over all assignments when injective
ones have a common value. No assumption is made about the other values
except for the uniform bound. -/
theorem collision_mean_le {K : ℕ} [NeZero K] (F : (ι → Fin K) → E) (x : E) (B : ℝ)
    (hb : ∀ i, ‖F i‖ ≤ B) (hx : ∀ i, Function.Injective i → F i = x) :
    ‖(Fintype.card (ι → Fin K) : ℝ)⁻¹ • (∑ i, F i) - x‖ ≤
      (Fintype.card ι : ℝ) ^ 2 / K * (B + ‖x‖) := by
  classical
  let s := Finset.univ.filter (fun i : ι → Fin K => ¬ Function.Injective i)
  have hk : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have ht : (0 : ℝ) < Fintype.card (ι → Fin K) := by exact_mod_cast Fintype.card_pos
  have hc : (Fintype.card (ι → Fin K) : ℝ)⁻¹ * s.card ≤ (Fintype.card ι : ℝ) ^ 2 / K := by
    rw [← div_eq_inv_mul, div_le_div_iff₀ ht hk]
    exact_mod_cast collision_card_le s (fun i hi => (Finset.mem_filter.mp hi).2)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb (fun _ => 0))
  have hsum : (∑ i ∈ s, (F i - x)) = ∑ i, (F i - x) := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i hi h
    exact sub_eq_zero.mpr (hx i (Classical.byContradiction fun hn =>
      h (Finset.mem_filter.mpr ⟨hi, hn⟩)))
  have havg : (Fintype.card (ι → Fin K) : ℝ)⁻¹ • (∑ i ∈ s, (F i - x)) =
      (Fintype.card (ι → Fin K) : ℝ)⁻¹ • (∑ i, F i) - x := by
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, inv_smul_smul₀ ht.ne']
  have hn : ‖∑ i ∈ s, (F i - x)‖ ≤ ∑ _i ∈ s, (B + ‖x‖) := by
    exact norm_sum_le_of_le _ fun i _ => (norm_sub_le _ _).trans (add_le_add_left (hb i) _)
  rw [Finset.sum_const, nsmul_eq_mul] at hn
  rw [← havg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  refine (mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr ht.le)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (add_nonneg hB (norm_nonneg x))

/-- The uniformly averaged values converge to the common value on
assignments with distinct labels as the number of copies tends to infinity. -/
theorem collision_mean_tendsto (F : ∀ K : ℕ, (ι → Fin (K + 1)) → E) (x : E) (B : ℝ)
    (hb : ∀ K i, ‖F K i‖ ≤ B) (hx : ∀ K i, Function.Injective i → F K i = x) :
    Tendsto (fun K => (Fintype.card (ι → Fin (K + 1)) : ℝ)⁻¹ • (∑ i, F K i))
      atTop (𝓝 x) := by
  have h : Tendsto (fun K : ℕ => (Fintype.card ι : ℝ) ^ 2 / ↑(K + 1) * (B + ‖x‖))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      ((tendsto_const_div_atTop_nhds_zero_nat ((Fintype.card ι : ℝ) ^ 2)).comp
        (tendsto_add_atTop_nat 1)).mul_const (B + ‖x‖)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => norm_nonneg _) (fun K => collision_mean_le (F K) x B (hb K) (hx K))

end Indefinite.LApp.Haar
