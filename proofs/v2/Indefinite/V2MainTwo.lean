import Indefinite.V2RecordMinimum
import Indefinite.V2HaarCostPath

/-!
# Theorem 2 with the same constants and the path-only tests

The channel input to the fixed-control simulator is a target only.
The two slots contain the same unknown channel, acting identically on memory.
The proof uses the mixed-unitary path tests above the size threshold and
the rank-two obstruction on the remaining dimensions.
-/

set_option autoImplicit false

open Matrix QIT
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite.V2
noncomputable section

section FixedControl
variable {d q : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]

/-- Error for one unknown box in both slots with the control fixed to plus. -/
def identicalPlusError (T : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) (A : Box d) : ℝ :=
  let oracle := A.prod (Channel.idChannel M)
  (T.channel oracle oracle).diamondTraceDistance ((channelSwitch A A).comp (LC.encPlus d))

/-- The target-only error is invariant under a change of Kraus family. -/
theorem identicalPlusError_eq (T : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) (A : Box d)
    {I : Type} [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d))
    (hK : A.map = MatrixMap.ofKraus K) :
    identicalPlusError T A = TC.plusError T K (TC.kraus_complete_of_map hK) := by
  have hA : A.prod (Channel.idChannel M) =
      ICO.AllChannelDilation.oracleChannel (M := M) K (TC.kraus_complete_of_map hK) :=
    TC.channel_ext (TC.prod_id_map_ofKraus M hK)
  unfold identicalPlusError TC.plusError
  rw [hA, switch_eq_of_representatives A A K K hK hK, LC.plusSwitch_eq_comp]

/-- The simulator is chosen before the channel in either formulation. -/
theorem identicalPlusError_le_iff (T : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) (ε : ℝ) :
    (∀ A : Box d, identicalPlusError T A ≤ ε) ↔
      ∀ {I : Type} [Fintype I] [DecidableEq I]
        (K : I → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1), TC.plusError T K hK ≤ ε := by
  constructor
  · intro h I _ _ K hK
    have hA := h (ICO.EmbeddingChannels.krausChannel K hK)
    rw [identicalPlusError_eq T _ K (TC.krausChannel_map K hK)] at hA
    exact hA
  · intro h A
    rw [identicalPlusError_eq T A A.kraus A.map_eq_ofKraus]
    apply h

/-- Fixing the input and restricting to identical channels cannot increase the error. -/
theorem identicalPlusError_le (T : Simulator d q M) (A : Box d) :
    identicalPlusError (LC.plusTree T) A ≤ channelError T A A := by
  rw [identicalPlusError_eq _ A A.kraus A.map_eq_ofKraus,
    error_eq_of_representatives T A A A.kraus A.kraus A.map_eq_ofKraus A.map_eq_ofKraus]
  exact LC.plusError_plusTree_le T _ _

end FixedControl

/-- One constant works on every dimension and the entire requested error interval. -/
theorem identical_all_from_paths (ε₀ : ℝ) (h₁ : ε₀ < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (T : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin d)),
        (∀ A : Box d, identicalPlusError T A ≤ ε) →
        c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ (q : ℝ) := by
  obtain ⟨d₀, cL, hcL, hlarge⟩ := identical_from_path_tests (1 / 2 - ε₀) (sub_pos.mpr h₁)
  obtain ⟨cS, hcS, hsmall⟩ := LC.small_dim_lower_bound d₀
  refine ⟨min cS cL, lt_min hcS hcL, ?_⟩
  intro d _ hd ε he hle q M _ _ T hT
  have h : ∀ {I : Type} [Fintype I] [DecidableEq I], ∀ (K : I → CMatrix (Fin d))
      (hK : ∑ i, (K i)ᴴ * K i = 1), TC.plusError T K hK ≤ ε := by
    intro I _ _ K hK
    exact (identicalPlusError_le_iff T ε).mp hT K hK
  rcases le_or_gt d d₀ with hs | hl
  · refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (Real.rpow_pos_of_pos he _).le) ?_
    exact hsmall d hd hs ε he (hle.trans_lt h₁) T h
  · refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
      (Real.rpow_pos_of_pos he _).le) ?_
    exact hlarge d hl.le ε he (by linarith) T
      (fun K _ U => h (TD.uniformKraus U) (TD.uniformKraus_complete U))

/-- One fixed three-batch strategy and an ordinary tree realizing it.
The unknown channels and their Kraus representatives come after the circuit. -/
def ThreeBatchAt (d : ℕ) [NeZero d] (m : ℕ) (ε : ℝ) : Prop :=
  ∃ (C : ThreeBatch d m m) (M : Type) (_ : Fintype M) (_ : DecidableEq M)
    (T : Simulator d (2 * m + m) M),
    boxCalls false T ≤ 2 * m ∧ boxCalls true T ≤ m ∧
    (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
      (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
      T.channel (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
        (ICO.AllChannelDilation.oracleChannel (M := M) B hB) = C.channel A B hA hB) ∧
    ∀ A B : Box d, channelError T A B ≤ ε

/-- The very tree obtained from the parallel batches is eligible for the minimum. -/
theorem ThreeBatchAt.feasible {d m : ℕ} [NeZero d] {ε : ℝ} (h : ThreeBatchAt d m ε) :
    simulationFeasible d ε (2 * m + m) := by
  obtain ⟨_, M, _, _, T, _, _, _, hT⟩ := h
  exact ⟨M, inferInstance, inferInstance, T, hT⟩

/-- The balanced ceiling choice realizes the requested accuracy with absolute constant 70. -/
theorem threeBatchAt_explicit (d : ℕ) [NeZero d] {ε : ℝ} (he : 0 < ε) (hlt : ε < 1 / 2) :
    let m := UB.UBTheoremsAux.equalBatchN d ε
    d ^ 2 ≤ m ∧ ThreeBatchAt d m ε ∧
      ((2 * m + m : ℕ) : ℝ) ≤ 70 * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) := by
  intro m
  obtain ⟨hm, herr, hq⟩ := UB.UBTheoremsAux.equal_batch_param d he hlt
  obtain ⟨x, hx⟩ := UB.three_batch_exists d m m hm le_rfl
  let C : ThreeBatch d m m := ⟨x.W₁, x.W₂, x.W₃, x.enc, x.mid₁, x.mid₂, x.dec⟩
  obtain ⟨M, _, _, T, hA, hB, ht⟩ := C.exists_tree
  refine ⟨hm, ⟨C, M, inferInstance, inferInstance, T, hA, hB, ht,
    (simulation_all_channels_iff T ε).mpr ?_⟩, hq⟩
  intro I J _ _ _ _ A B hK hL
  unfold TC.simulationError
  rw [ht A B hK hL]
  exact (hx A B hK hL).trans herr

/-- **Theorem 2.** One lower constant applies to the attained minimum and also to
every identical-box simulator on a target input with plus control. The upper
bound witnesses the same feasible circuit by a fixed-order sequence of three
parallel batches, and only its dimension and tolerance enter the batch size. -/
theorem theorem2_from_paths (ε₀ : ℝ) (_h₀ : 0 < ε₀) (h₁ : ε₀ < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let m := UB.UBTheoremsAux.equalBatchN d ε
      (∃ q : ℕ, simulationQueryCost d ε = ↑q ∧ IsLeast {k | simulationFeasible d ε k} q ∧
        c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ (q : ℝ) ∧ q ≤ 2 * m + m ∧
        (q : ℝ) ≤ 70 * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3)) ∧
      d ^ 2 ≤ m ∧ ThreeBatchAt d m ε ∧
      ((2 * m + m : ℕ) : ℝ) ≤ 70 * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ∧
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (T : QTree (Fin d × M) (Fin 2 × Fin d) q (Fin d)),
        (∀ A : Box d, identicalPlusError T A ≤ ε) →
        c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ (q : ℝ) := by
  obtain ⟨c, hc, hlow⟩ := identical_all_from_paths ε₀ h₁
  refine ⟨c, hc, ?_⟩
  intro d _ hd ε he hle m
  obtain ⟨hm, hbatch, hcap⟩ := threeBatchAt_explicit d he (hle.trans_lt h₁)
  have ht : simulationFeasible d ε (2 * m + m) := hbatch.feasible
  obtain ⟨q, hq, hmin⟩ := simulationQueryCost_minimum (d := d) (ε := ε) ⟨_, ht⟩
  have hqm := hmin.2 ht
  refine ⟨⟨q, hq, hmin, ?_, hqm, (Nat.cast_le.mpr hqm).trans hcap⟩,
    hm, hbatch, hcap, hlow d hd ε he hle⟩
  obtain ⟨M, _, _, T, hT⟩ := hmin.1
  exact hlow d hd ε he hle (LC.plusTree T)
    (fun A => (identicalPlusError_le T A).trans (hT A A))

end
end Indefinite.V2
