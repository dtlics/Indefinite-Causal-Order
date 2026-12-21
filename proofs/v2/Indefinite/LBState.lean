import Indefinite.LBOracle

/-!
# Ordinary lower bounds (blueprint), part 4: circuit states

* `circuitState_posSemidef`, `circuitState_trace`, `circuitState_apply_re_mem_Icc`,
  `acceptProbability_mem_Icc` : the final state is a density matrix (a channel applied to the
  trivial state `1 : CMatrix PUnit`; use the fields `mapsPositive` / `tracePreserving` of
  `QIT.Channel`);
* `circuitState_expand_first`, `circuitState_expand_coin` : the expansions of `LBExpand` at the
  level of states (`oracleMap_affine` / `oracleMap_mix` and `channel_map_expand_first` /
  `channel_map_expand_coin`, then apply the linear maps to `1`).

Difficulty: easy.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree`. -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite
namespace OLB
noncomputable section

variable {d q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
  {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [DecidableEq I]
  [DecidableEq J] [DecidableEq I'] [DecidableEq J']

theorem circuitState_posSemidef (tree : QTree (Fin d × M) O q PUnit)
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) :
    (circuitState tree KA KB hKA hKB).PosSemidef := by
  unfold circuitState
  exact (tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) KA hKA)
    (ICO.AllChannelDilation.oracleChannel (M := M) KB hKB)).mapsPositive 1
    Matrix.PosSemidef.one

theorem circuitState_trace (tree : QTree (Fin d × M) O q PUnit)
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) :
    (circuitState tree KA KB hKA hKB).trace = 1 := by
  have h := (tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) KA hKA)
    (ICO.AllChannelDilation.oracleChannel (M := M) KB hKB)).tracePreserving 1
  unfold circuitState
  rw [h, Matrix.trace_one]
  simp

/-- Diagonal entries of the final state are probabilities. -/
theorem circuitState_apply_re_mem_Icc (tree : QTree (Fin d × M) O q PUnit)
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) (o : O) :
    (circuitState tree KA KB hKA hKB o o).re ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos := circuitState_posSemidef tree KA KB hKA hKB
  have htr := circuitState_trace tree KA KB hKA hKB
  have hnn : ∀ o', 0 ≤ (circuitState tree KA KB hKA hKB o' o').re := fun o' =>
    (Complex.nonneg_iff.mp (hpos.diag_nonneg (i := o'))).1
  refine ⟨hnn o, ?_⟩
  have hsum : ∑ o', (circuitState tree KA KB hKA hKB o' o').re = 1 := by
    have h1 := congrArg Complex.re htr
    rw [Matrix.trace, Complex.re_sum] at h1
    simpa using h1
  rw [← hsum]
  exact Finset.single_le_sum (fun o' _ => hnn o') (Finset.mem_univ o)

theorem acceptProbability_mem_Icc (tree : QTree (Fin d × M) Bool q PUnit)
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) :
    acceptProbability tree KA KB hKA hKB ∈ Set.Icc (0 : ℝ) 1 := by
  exact circuitState_apply_re_mem_Icc tree KA KB hKA hKB true

/-- **Measurement patterns, state level.**  If the first box is `(1-p) id + p Φ_LA`, the state is
the `patternWeight`-mixture of the pruned circuits with first box `LA`. -/
theorem circuitState_expand_first {p : ℝ} (tree : QTree (Fin d × M) O q PUnit)
    {KA : I → CMatrix (Fin d)} {LA : I' → CMatrix (Fin d)} {KB : J → CMatrix (Fin d)}
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hLA : ∑ i, (LA i)ᴴ * LA i = 1)
    (hKB : ∑ j, (KB j)ᴴ * KB j = 1)
    (h : MatrixMap.ofKraus KA = (1 - p) • LinearMap.id + p • MatrixMap.ofKraus LA) :
    circuitState tree KA KB hKA hKB =
      ∑ s ∈ (Finset.range q).powerset,
        patternWeight p q s • circuitState (pruneTree (keepFirst s) tree) LA KB hLA hKB := by
  have hF : (ICO.AllChannelDilation.oracleChannel (M := M) KA hKA).map =
      (1 - p) • LinearMap.id + p • (ICO.AllChannelDilation.oracleChannel (M := M) LA hLA).map :=
    oracleMap_affine (M := M) h
  have hE := channel_map_expand_first hF
    (G := ICO.AllChannelDilation.oracleChannel (M := M) KB hKB) tree
  unfold circuitState
  rw [hE, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact LinearMap.smul_apply _ _ _

/-- **Coin patterns, state level.**  If the box used in both slots is `(1-r) Φ_LA + r Φ_LB`, the
state is the `patternWeight r q`-mixture over `c ⊆ [0,q)` of the circuits `coinTree c tree` with
first box `LA` and second box `LB`. -/
theorem circuitState_expand_coin {r : ℝ} (tree : QTree (Fin d × M) O q PUnit)
    {K : I → CMatrix (Fin d)} {LA : I' → CMatrix (Fin d)} {LB : J' → CMatrix (Fin d)}
    (hK : ∑ i, (K i)ᴴ * K i = 1) (hLA : ∑ i, (LA i)ᴴ * LA i = 1)
    (hLB : ∑ j, (LB j)ᴴ * LB j = 1)
    (h : MatrixMap.ofKraus K = (1 - r) • MatrixMap.ofKraus LA + r • MatrixMap.ofKraus LB) :
    circuitState tree K K hK hK =
      ∑ c ∈ (Finset.range q).powerset,
        patternWeight r q c • circuitState (coinTree c tree) LA LB hLA hLB := by
  have hF : (ICO.AllChannelDilation.oracleChannel (M := M) K hK).map =
      (1 - r) • (ICO.AllChannelDilation.oracleChannel (M := M) LA hLA).map +
        r • (ICO.AllChannelDilation.oracleChannel (M := M) LB hLB).map :=
    oracleMap_mix (M := M) h
  have hE := channel_map_expand_coin hF tree
  unfold circuitState
  rw [hE, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact LinearMap.smul_apply _ _ _

end
end OLB
end Indefinite
