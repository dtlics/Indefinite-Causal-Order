import Indefinite.V2HaarRegime
import Indefinite.V2Interface
import Indefinite.V2ActiveBoxes
import Indefinite.V2FixedMixed
import Indefinite.V2Reduction
import Indefinite.V2MixedBoundsA
import Indefinite.TDMixedUnitary
import Indefinite.LAppLemma9
import Indefinite.LAppLemma10
import Indefinite.LCLemma4
import Indefinite.LCPairs
import Indefinite.LAppSeparateLarge
import Indefinite.PBTPortBound
import Indefinite.PBTTwoSided

/-!
# v2 Mixed-Unitary and Uniform-Mixture Bounds (`V2MixedBounds`)

Priority 2 final assembly module combining the v2 active-box realizations (`V2ActiveBoxes`),
the fixed-error mixed-unitary lower bound (`V2FixedMixed`), the 1-call adaptive-tree reductions
(`V2Reduction`), the uniform-mixture transfer theorems (`TDMixedUnitary`), and the family-local
lower-bound chains (`LAppLemma9`, `LAppLemma10`, `TCRegimeLow`, `TCRegimeHigh`, `LCLemma4`,
`LCPairs`, `LAppSeparateLarge`).

Main theorems (all in `namespace Indefinite.V2`):
1. `simulation_lower_bound_mixed`: v2 Theorem 2 for mixed-unitary pairs (`d ≥ d₀`).
2. `simulation_lower_bound_uniform`: v2 Theorem 2 for uniform mixtures of `K` unitaries (`d ≥ d₀`).
3. `separate_budgets_lower_mixed`: v2 Theorem 3 (separate budgets) for mixed-unitary pairs (`d ≥ d₀`).
4. `separate_budgets_lower_uniform`: v2 Theorem 3 (separate budgets) for uniform mixtures (`d ≥ d₀`).
5. `backward_mixed_target`: v2 Lemma 8 (`V2.BackwardMixedTarget`) at exact `6 · 2^k ≤ D`.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT
open ICO.EmbeddingChannels (krausChannel)

local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite.V2

noncomputable section

/-! ## Section 1: Dimension helper (`8 · 2^k ≤ d < 16 · 2^k`) and tree box-swap -/

section Helpers

/-- Maximal exponent `k` with `8 · 2^k ≤ d` (for `d ≥ 8`). -/
def chooseK8 (d : ℕ) : ℕ :=
  Nat.log 2 (d / 8)

theorem eight_mul_two_pow_chooseK8_le {d : ℕ} (hd : 8 ≤ d) :
    8 * 2 ^ chooseK8 d ≤ d := by
  have h1 : 1 ≤ d / 8 := by omega
  have hlog : 2 ^ Nat.log 2 (d / 8) ≤ d / 8 :=
    Nat.pow_log_le_self 2 (by omega)
  change 8 * 2 ^ Nat.log 2 (d / 8) ≤ d
  omega

theorem lt_sixteen_mul_two_pow_chooseK8 (d : ℕ) :
    d < 16 * 2 ^ chooseK8 d := by
  have hlt : d / 8 < 2 ^ (Nat.log 2 (d / 8) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (d / 8)
  have hpow : 2 ^ (Nat.log 2 (d / 8) + 1) = 2 * 2 ^ Nat.log 2 (d / 8) := by
    rw [pow_succ, mul_comm]
  change d < 16 * 2 ^ Nat.log 2 (d / 8)
  omega

theorem le_two_pow_chooseK8 {d n₀ : ℕ} (hd : 16 * n₀ ≤ d) :
    n₀ ≤ 2 ^ chooseK8 d := by
  have hlt := lt_sixteen_mul_two_pow_chooseK8 d
  omega

theorem six_mul_two_pow_chooseK8_le {d : ℕ} (hd : 8 ≤ d) :
    6 * 2 ^ chooseK8 d ≤ d := by
  have h8 := eight_mul_two_pow_chooseK8_le hd
  omega

theorem channelSwitch_swap {d : ℕ} (A B : Box d) :
    (TC.controlXChannel d).comp ((channelSwitch B A).comp (TC.controlXChannel d)) =
      channelSwitch A B :=
  (TC.fullSwitch_relabel B.kraus A.kraus
    (TC.kraus_complete_of_channel B) (TC.kraus_complete_of_channel A)).symm

/-- Swap the two oracle boxes in a simulator `T` (and conjugate the control qubit by `X`). -/
def swapSimTree {d q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator d q M) :
    Simulator d q M :=
  ICO.C6ChoiceCompiler.prepend (TC.controlXChannel d)
    (TC.mapOut (TC.controlXChannel d) (TC.swapTree T))

theorem boxCalls_swapSimTree_le {d q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    (T : Simulator d q M) (b : Bool) :
    TC.boxCalls b (swapSimTree T) ≤ TC.boxCalls (!b) T := by
  unfold swapSimTree
  refine (TC.boxCalls_prepend_le b _ _).trans ?_
  rw [TC.boxCalls_mapOut, TC.boxCalls_swapTree]

theorem channelError_swapSimTree_le {d q : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]
    (T : Simulator d q M) (A B : Box d) :
    channelError (swapSimTree T) A B ≤ channelError T B A := by
  unfold channelError
  have hch : (swapSimTree T).channel (A.prod (Channel.idChannel M)) (B.prod (Channel.idChannel M)) =
      (TC.controlXChannel d).comp
        ((T.channel (B.prod (Channel.idChannel M)) (A.prod (Channel.idChannel M))).comp
          (TC.controlXChannel d)) := by
    unfold swapSimTree
    rw [TC.tree_prepend_channel, TC.mapOut_map, TC.swapTree_map]
    exact TC.channel_ext (LinearMap.comp_assoc _ _ _)
  rw [hch, ← channelSwitch_swap A B]
  exact diamond_sandwich_le_any _ _ (TC.controlXChannel d) (TC.controlXChannel d)

/-- Helper: `AccurateOn T MixedPair ε` follows from uniform-mixture accuracy via
`TD.simulationError_le_of_uniform`. -/
theorem accurateOn_mixedPair_of_uniform {d q : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]
    (T : Simulator d q M) {ε : ℝ}
    (hunif : ∀ (K : ℕ) [NeZero K] (U V : Fin K → Matrix.unitaryGroup (Fin d) ℂ),
      TC.simulationError T (TD.uniformKraus U) (TD.uniformKraus V)
        (TD.uniformKraus_complete U) (TD.uniformKraus_complete V) ≤ ε) :
    AccurateOn T MixedPair ε := by
  intro A B hAB
  rw [error_eq_of_representatives T A B A.kraus B.kraus A.map_eq_ofKraus B.map_eq_ofKraus]
  exact TD.simulationError_le_of_uniform T hunif A.kraus B.kraus
    (TC.kraus_complete_of_map A.map_eq_ofKraus) (TC.kraus_complete_of_map B.map_eq_ofKraus)
    (A.map_eq_ofKraus ▸ hAB.1) (B.map_eq_ofKraus ▸ hAB.2)

/-- Helper: `ErrLEOnFam2` for any protocol implementing `highReduceTreeAdapt S T` at `p > 0`. -/
theorem errLEOnFam2_of_highReduceTreeAdapt {k D q : ℕ} [NeZero D]
    {M : Type} [Fintype M] [DecidableEq M] (S : TC.Sectors k D) (T : Simulator D q M)
    {ε : ℝ} (hAcc : AccurateOn T MixedPair ε)
    {P : Protocol D} (hImpl : P.Implements (highReduceTreeAdapt S T))
    {p : ℝ} (hp0 : 0 < p) :
    TC.ErrLEOnFam2 P S p ε := by
  refine ⟨fun hp τ hτ H Y θ => ?_, fun hp θ => ?_⟩
  · rw [hImpl.error_eq]
    have hch := channelError_highReduceTreeAdapt_boxA2_v2 S hp hp0.ne' hτ H Y θ T
    rw [error_eq_of_representatives _ (oldHighA S hp hτ H Y θ) (oldHighB S θ)
      (TC.krausOf (LC.boxA2 S p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausChannel_map _ _) (TC.krausChannel_map _ _)] at hch
    refine hch.trans (hAcc _ _ ⟨highActiveBoxA_isMixedUnitary S p hp τ hτ H Y θ, ?_⟩)
    change TD.IsMixedUnitary (krausChannel (TC.krausOf (LC.boxB2 S θ)) _).map
    rw [TC.krausChannel_map]
    exact boxB2_isMixedUnitary S θ
  · rw [hImpl.error_eq]
    have hτ0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hch := channelError_highReduceTreeAdapt_mixA2_v2 S hp hp0.ne' hτ0 0 0 θ T
    rw [error_eq_of_representatives _ (oldMixHighA S hp hτ0 0 0 θ) (oldHighB S θ)
      (TC.krausOf (LC.mixA2 S p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausChannel_map _ _) (TC.krausChannel_map _ _)] at hch
    refine hch.trans (hAcc _ _ ⟨?_, ?_⟩)
    · exact mixTwoBoxes_isMixedUnitary _ _
        (highActiveBoxA_isMixedUnitary S p hp 0 hτ0 0 0 θ)
        (highActiveBoxA_isMixedUnitary S 1 ⟨zero_le_one, le_rfl⟩ 0 hτ0 0 0 θ)
    · change TD.IsMixedUnitary (krausChannel (TC.krausOf (LC.boxB2 S θ)) _).map
      rw [TC.krausChannel_map]
      exact boxB2_isMixedUnitary S θ

end Helpers

/-! ## Section 2: v2 Mixed-Unitary & Uniform-Mixture Theorem 2 (large dimension `d ≥ d₀`) -/

section Theorem2

/-- Small-error cubic lower bound on mixed-unitary pairs for `8 · 2^k ≤ d`. -/
theorem small_error_mixed_8n :
    ∃ (c_star : ℝ) (n₀ : ℕ), 0 < c_star ∧
      ∀ (k d : ℕ) [NeZero d], 8 * 2 ^ k ≤ d → n₀ ≤ 2 ^ k →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator d q M) (ε : ℝ),
          AccurateOn T MixedPair ε →
          c_star ≤ (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε := by
  obtain ⟨δ₁, γ₁, c₁, α, n₁, hδ₁, hδ₁1, hγ₁, hγ₁1, hc₁, hα, hα1, hreg1⟩ :=
    TC.regime1_of_twoListOn (LApp.lemma9TwoListOn_of_portBound PBT.portBound)
  obtain ⟨δ₂, c₂, n₂, hδ₂, hδ₂half, hc₂, hreg2⟩ :=
    LApp.Haar.regime2
  have hα3_pos : 0 < α ^ 3 := pow_pos hα 3
  have hα3_le_one : α ^ 3 ≤ 1 := pow_le_one₀ hα.le hα1
  refine ⟨min c₁ (α ^ 3 * c₂), max n₁ n₂, lt_min hc₁ (mul_pos hα3_pos hc₂), ?_⟩
  intro k d _ h8 hn q M _ _ T ε hAcc
  have hn1 : n₁ ≤ 2 ^ k := (le_max_left _ _).trans hn
  have hn2 : n₂ ≤ 2 ^ k := (le_max_right _ _).trans hn
  let m : ℕ := max q (4 ^ k)
  let b : ℝ := (m : ℝ) / (4 : ℝ) ^ k
  have hm_eq : (m : ℝ) = b * (4 : ℝ) ^ k := LC.LCLemma4Aux.paddedCalls_eq_mul q k
  have hb1 : (1 : ℝ) ≤ b := LC.LCLemma4Aux.paddedRatio_ge_one q k
  have hbpos : 0 < b := lt_of_lt_of_le one_pos hb1
  have h6d : 6 * 2 ^ k ≤ d := by omega
  by_cases hlow : b ≤ α * (2 : ℝ) ^ k
  · have hp : δ₁ / b ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hδ₁.le hbpos.le, div_le_one_of_le₀ (hδ₁1.trans hb1) hbpos.le⟩
    have hη : γ₁ / b ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hγ₁.le hbpos.le, div_le_one_of_le₀ (hγ₁1.trans hb1) hbpos.le⟩
    have hr : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have h6 : 6 * 2 ^ k ≤ d - 2 * 2 ^ k := by omega
    haveI : NeZero (d - 2 * 2 ^ k) := ⟨by have : 0 < 2 ^ k := pow_pos (by norm_num) k; omega⟩
    obtain ⟨newA, newB, hmix, hred⟩ :=
      low_full_reduction_v2_of_eight_mul_le (κ := TC.Dat k) h8 hp hη hp hη hr
    obtain ⟨M', _, _, T', _, herrT'⟩ := hred T
    obtain ⟨P, hAlt, hImpl⟩ := TC.schedule_exists T' m (le_max_left q (4 ^ k))
    have hP : TC.ErrLEOnFam1 (TC.Dat k) P (TC.Sectors.std h6)
        (δ₁ / b) (γ₁ / b) (δ₁ / b) (γ₁ / b) 1 ε := by
      intro _ _ _ _ _ θ
      rw [hImpl.error_eq]
      have h1 := herrT' θ
      rw [error_eq_of_representatives T' (oldLowA (TC.Sectors.std h6) hp hη θ)
        (oldLowB (TC.Sectors.std h6) hp hη hr θ)
        (TC.krausOf (LC.boxA1 (TC.Sectors.std h6) (δ₁ / b) (γ₁ / b) θ).iso)
        (TC.krausOf (LC.boxB1 (TC.Sectors.std h6) (δ₁ / b) (γ₁ / b) 1 θ).iso)
        (TC.krausChannel_map _ _) (TC.krausChannel_map _ _)] at h1
      exact h1.trans (hAcc _ _ (hmix θ))
    exact (min_le_left _ _).trans (hreg1 k (d - 2 * 2 ^ k) h6 hn1 b m hb1 hlow hm_eq P hAlt ε hP)
  · push Not at hlow
    let S := TC.Sectors.std h6d
    let T' := highReduceTreeAdapt S T
    by_cases hhigh : (2 : ℝ) ^ k ≤ b
    · obtain ⟨P, hAlt, hImpl⟩ := TC.schedule_exists T' m (le_max_left q (4 ^ k))
      have hP : TC.ErrLEOnFam2 P S (δ₂ / b ^ 2) ε :=
        errLEOnFam2_of_highReduceTreeAdapt S T hAcc hImpl (div_pos hδ₂ (pow_pos hbpos 2))
      have hge := hreg2 k d h6d hn2 b m hhigh hm_eq P hAlt ε hP
      exact (min_le_right _ _).trans
        ((mul_le_of_le_one_left hc₂.le hα3_le_one).trans hge)
    · push Not at hhigh
      let m' : ℕ := 2 ^ k * 4 ^ k
      obtain ⟨hm', _⟩ := LC.LCLemma4Aux.middle_pad_le hα hlow hhigh
      obtain ⟨P, hAlt, hImpl⟩ := TC.schedule_exists T' m' ((le_max_left q (4 ^ k)).trans hm')
      have hP : TC.ErrLEOnFam2 P S (δ₂ / ((2 : ℝ) ^ k) ^ 2) ε :=
        errLEOnFam2_of_highReduceTreeAdapt S T hAcc hImpl
          (div_pos hδ₂ (pow_pos (by positivity) 2))
      have h2k1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hp2 : δ₂ / ((2 : ℝ) ^ k) ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hδ₂.le (sq_nonneg _),
          ((div_le_self hδ₂.le (one_le_pow₀ h2k1)).trans hδ₂half).trans (by norm_num)⟩
      have hm'_eq : (m' : ℝ) = (2 : ℝ) ^ k * (4 : ℝ) ^ k := by
        simp only [m']; push_cast; rfl
      have hge := hreg2 k d h6d hn2 ((2 : ℝ) ^ k) m' le_rfl hm'_eq P hAlt ε hP
      exact (min_le_right _ _).trans
        (LC.LCLemma4Aux.middle_pad_cube_mul_ge hα (by positivity) (hP.nonneg hp2) hlow hge)

/-- **v2 Theorem 2 (mixed-unitary pairs, large dimension `d ≥ d₀`)**:
for every margin `δ > 0`, there exist `d₀` and `c > 0` such that for all `d ≥ d₀` and
`0 < ε ≤ 1/2 - δ`, any simulator accurate to error `ε` on all mixed-unitary pairs requires
`c · d² / ε^{1/3} ≤ q` queries. -/
theorem simulation_lower_bound_mixed :
    ∀ δ : ℝ, 0 < δ → ∃ (d₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ (d : ℕ) [NeZero d], d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 - δ →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator d q M),
          AccurateOn T MixedPair ε →
          c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ (q : ℝ) := by
  intro δ hδ
  obtain ⟨c_star, n_small, hc_star, hsmall⟩ := small_error_mixed_8n
  let μ : ℝ := min δ (1 / 4)
  have hμ : 0 < μ := lt_min hδ (by norm_num)
  obtain ⟨c_μ, n_μ, hc_μ, hfix⟩ := fixed_mixed_lower_bound_padded μ hμ
  let cP : ℝ := c_star ^ ((1 : ℝ) / 3) * min 1 c_μ
  have hcP : 0 < cP := mul_pos (Real.rpow_pos_of_pos hc_star _) (lt_min one_pos hc_μ)
  let n₀ : ℕ := max (max n_small n_μ) 1
  refine ⟨16 * n₀, cP / 256, div_pos hcP (by norm_num), ?_⟩
  intro d _ hd ε hε hεδ q M _ _ T hAcc
  have hd8 : 8 ≤ d := by
    have : 1 ≤ n₀ := le_max_right _ _
    omega
  let k : ℕ := chooseK8 d
  have h8 : 8 * 2 ^ k ≤ d := eight_mul_two_pow_chooseK8_le hd8
  have h6 : 6 * 2 ^ k ≤ d := six_mul_two_pow_chooseK8_le hd8
  have hnk : n₀ ≤ 2 ^ k := le_two_pow_chooseK8 hd
  have hn_small : n_small ≤ 2 ^ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hnk
  have hn_μ : n_μ ≤ 2 ^ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hnk
  have hbound4 : cP * (4 : ℝ) ^ k / ε ^ ((1 : ℝ) / 3) ≤ (q : ℝ) := by
    rcases lt_or_ge ε c_star with hlt | hge
    · have hcube := hsmall k d h8 hn_small T ε hAcc
      exact LC.LCPairsAux.small_case_le hc_star hε
        (LC.query_lower_of_goallb hc_star hε hlt hcube)
    · have hεμ : ε ≤ 1 / 2 - μ := hεδ.trans (by linarith [min_le_left δ (1 / 4)])
      have hAcc' : AccurateOn T MixedPair (1 / 2 - μ) := fun A B hAB => (hAcc A B hAB).trans hεμ
      have hq : c_μ * (4 : ℝ) ^ k < (q : ℝ) := hfix k d hn_μ h6 T hAcc'
      exact LC.LCPairsAux.large_case_le hc_star hc_μ hge hq
  have hd2_le : (d : ℝ) ^ 2 / 256 ≤ (4 : ℝ) ^ k := by
    have hlt : (d : ℝ) < 16 * (2 : ℝ) ^ k := by exact_mod_cast lt_sixteen_mul_two_pow_chooseK8 d
    have hsq : (d : ℝ) ^ 2 ≤ (16 * (2 : ℝ) ^ k) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg d) hlt.le 2
    have heq : (16 * (2 : ℝ) ^ k) ^ 2 = 256 * (4 : ℝ) ^ k := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    rw [heq] at hsq
    linarith
  have hstep : (cP / 256) * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤
      cP * (4 : ℝ) ^ k / ε ^ ((1 : ℝ) / 3) := by
    have hnum : (cP / 256) * (d : ℝ) ^ 2 ≤ cP * (4 : ℝ) ^ k := by
      calc (cP / 256) * (d : ℝ) ^ 2 = cP * ((d : ℝ) ^ 2 / 256) := by ring
        _ ≤ cP * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_left hd2_le hcP.le
    exact div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hε _).le
  exact hstep.trans hbound4

/-- **v2 Theorem 2 (uniform mixtures of unitaries, large dimension `d ≥ d₀`)**:
the same `c · d² / ε^{1/3} ≤ q` lower bound assuming accuracy only on pairs of uniform mixtures
of `K` unitaries (common list length `K ≥ 1`). -/
theorem simulation_lower_bound_uniform :
    ∀ δ : ℝ, 0 < δ → ∃ (d₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ (d : ℕ) [NeZero d], d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 - δ →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator d q M),
          (∀ (K : ℕ) [NeZero K] (U V : Fin K → Matrix.unitaryGroup (Fin d) ℂ),
            TC.simulationError T (TD.uniformKraus U) (TD.uniformKraus V)
              (TD.uniformKraus_complete U) (TD.uniformKraus_complete V) ≤ ε) →
          c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ (q : ℝ) := by
  intro δ hδ
  obtain ⟨d₀, c, hc, hbound⟩ := simulation_lower_bound_mixed δ hδ
  exact ⟨d₀, c, hc, fun d _ hd ε hε hεδ q M _ _ T hunif =>
    hbound d hd ε hε hεδ T (accurateOn_mixedPair_of_uniform T hunif)⟩

end Theorem2

/-! ## Section 3: v2 Theorem 3 / Separate Budgets (large dimension `d ≥ d₀`) -/

section Theorem3

private theorem sep_rate_le_of_le_sixteen {d k MA MB : ℕ} (hd : d ≤ 16 * 2 ^ k)
    (hMA : 1 ≤ MA) (hMB : 1 ≤ MB) :
    min 1 ((d : ℝ) ^ 2 / (MA : ℝ)) * (min 1 ((d : ℝ) ^ 2 / (MB : ℝ))) ^ 2 ≤
      (512 * 1024 ^ 2 : ℝ) / (LApp.Sep.β k MA * LApp.Sep.b k MB ^ 2) := by
  have hN : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hMA0 : (0 : ℝ) < (MA : ℝ) := Nat.cast_pos.mpr hMA
  have hMB0 : (0 : ℝ) < (MB : ℝ) := Nat.cast_pos.mpr hMB
  have hd2 : (d : ℝ) ^ 2 ≤ 256 * (4 : ℝ) ^ k := by
    have h1 : (d : ℝ) ≤ 16 * (2 : ℝ) ^ k := by exact_mod_cast hd
    have h2 : (d : ℝ) ^ 2 ≤ (16 * (2 : ℝ) ^ k) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg d) h1 2
    have heq : (16 * (2 : ℝ) ^ k) ^ 2 = 256 * (4 : ℝ) ^ k := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    linarith
  have hβ_pos : 0 < LApp.Sep.β k MA := LApp.Sep.β_pos k MA
  have hb_pos : 0 < LApp.Sep.b k MB := LApp.Sep.b_pos k MB
  have hA : min 1 ((d : ℝ) ^ 2 / (MA : ℝ)) ≤ 512 / LApp.Sep.β k MA := by
    rw [le_div_iff₀ hβ_pos]
    unfold LApp.Sep.β
    rcases le_total (1 : ℝ) (2 * (MA : ℝ) / (4 : ℝ) ^ k) with hle | hge
    · rw [max_eq_right hle]
      calc min 1 ((d : ℝ) ^ 2 / (MA : ℝ)) * (2 * (MA : ℝ) / (4 : ℝ) ^ k)
          ≤ ((d : ℝ) ^ 2 / (MA : ℝ)) * (2 * (MA : ℝ) / (4 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = 2 * (d : ℝ) ^ 2 / (4 : ℝ) ^ k := by field_simp [hMA0.ne', hN.ne']
        _ ≤ 2 * (256 * (4 : ℝ) ^ k) / (4 : ℝ) ^ k := by
            gcongr
        _ = 512 := by field_simp [hN.ne']; ring
    · rw [max_eq_left hge, mul_one]
      exact (min_le_left _ _).trans (by norm_num)
  have hB : min 1 ((d : ℝ) ^ 2 / (MB : ℝ)) ≤ 1024 / LApp.Sep.b k MB := by
    rw [le_div_iff₀ hb_pos]
    unfold LApp.Sep.b
    rcases le_total (1 : ℝ) (4 * (MB : ℝ) / (4 : ℝ) ^ k) with hle | hge
    · rw [max_eq_right hle]
      calc min 1 ((d : ℝ) ^ 2 / (MB : ℝ)) * (4 * (MB : ℝ) / (4 : ℝ) ^ k)
          ≤ ((d : ℝ) ^ 2 / (MB : ℝ)) * (4 * (MB : ℝ) / (4 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = 4 * (d : ℝ) ^ 2 / (4 : ℝ) ^ k := by field_simp [hMB0.ne', hN.ne']
        _ ≤ 4 * (256 * (4 : ℝ) ^ k) / (4 : ℝ) ^ k := by
            gcongr
        _ = 1024 := by field_simp [hN.ne']; ring
    · rw [max_eq_left hge, mul_one]
      exact (min_le_left _ _).trans (by norm_num)
  have hA0 : 0 ≤ min 1 ((d : ℝ) ^ 2 / (MA : ℝ)) := le_min zero_le_one (by positivity)
  have hB0 : 0 ≤ min 1 ((d : ℝ) ^ 2 / (MB : ℝ)) := le_min zero_le_one (by positivity)
  have hBsq : (min 1 ((d : ℝ) ^ 2 / (MB : ℝ))) ^ 2 ≤ (1024 / LApp.Sep.b k MB) ^ 2 :=
    pow_le_pow_left₀ hB0 hB 2
  calc min 1 ((d : ℝ) ^ 2 / (MA : ℝ)) * (min 1 ((d : ℝ) ^ 2 / (MB : ℝ))) ^ 2
      ≤ (512 / LApp.Sep.β k MA) * (1024 / LApp.Sep.b k MB) ^ 2 :=
        mul_le_mul hA hBsq (sq_nonneg _) (by positivity)
    _ = (512 * 1024 ^ 2 : ℝ) / (LApp.Sep.β k MA * LApp.Sep.b k MB ^ 2) := by ring

/-- Separate-budget error lower bound on mixed-unitary pairs in `c_r / (β b²)` form. -/
theorem separate_budgets_errLE_mixed :
    ∃ (c_r : ℝ) (d₀ : ℕ), 0 < c_r ∧ 16 ≤ d₀ ∧
      ∀ (d MA MB : ℕ) [NeZero d], d₀ ≤ d → 1 ≤ MA → MA ≤ MB →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator d q M),
          TC.boxCalls false T ≤ MA → TC.boxCalls true T ≤ MB →
          ∀ ε : ℝ, AccurateOn T MixedPair ε →
            c_r / (LApp.Sep.β (chooseK8 d) MA * LApp.Sep.b (chooseK8 d) MB ^ 2) ≤ ε := by
  obtain ⟨csL, c_low, n_low, hcL, hL⟩ :=
    LApp.regime_low_sep_of_error (LApp.lemma9TwoListOn_of_portBound PBT.portBound)
  obtain ⟨csH, c_high, n_high, hcH, hH⟩ :=
    LApp.Haar.regime_high
  let c_r : ℝ := min c_low (c_high * (csL.α / 2) ^ 3)
  let n₀ : ℕ := max (max n_low n_high) 1
  have hα : 0 < csL.α := csL.α_pos
  have hc_r : 0 < c_r := lt_min hcL (mul_pos hcH (pow_pos (half_pos hα) 3))
  refine ⟨c_r, 16 * n₀, hc_r, by have : 1 ≤ n₀ := le_max_right _ _; omega, ?_⟩
  intro d MA MB _ hd h1 hMAB q M _ _ T hA hB ε hAcc
  have hd8 : 8 ≤ d := by
    have : 1 ≤ n₀ := le_max_right _ _
    omega
  let k : ℕ := chooseK8 d
  have h8 : 8 * 2 ^ k ≤ d := eight_mul_two_pow_chooseK8_le hd8
  have h6d : 6 * 2 ^ k ≤ d := six_mul_two_pow_chooseK8_le hd8
  have hnk : n₀ ≤ 2 ^ k := le_two_pow_chooseK8 hd
  have hnL : n_low ≤ 2 ^ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hnk
  have hnH : n_high ≤ 2 ^ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hnk
  have hden : 0 ≤ LApp.Sep.β k MA * LApp.Sep.b k MB ^ 2 := (LApp.Sep.β_mul_b_sq_pos k MA MB).le
  rcases LApp.Sep.regime_split csL.α k MA MB with hreg1 | hreg2
  · let LP := LApp.Sep.lowParams csL k hMAB hreg1
    have hpA : LP.p LP.β ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
    have hηA : LP.η LP.β ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
    have hpB : LP.p LP.c ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
    have hηB : LP.η LP.c ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
    have hr : LP.r ∈ Set.Icc (0 : ℝ) 1 := ⟨LP.r_pos.le, LP.r_le⟩
    have h6 : 6 * 2 ^ k ≤ d - 2 * 2 ^ k := by omega
    haveI : NeZero (d - 2 * 2 ^ k) := ⟨by have : 0 < 2 ^ k := pow_pos (by norm_num) k; omega⟩
    obtain ⟨newA, newB, hmix, hred⟩ :=
      low_full_reduction_v2_of_eight_mul_le (κ := TC.Dat k) h8 hpA hηA hpB hηB hr
    obtain ⟨M', _, _, T', hcallsT', herrT'⟩ := hred T
    obtain ⟨P, _, hcA, hcB, hImpl⟩ :=
      LApp.LAppSeparateLargeAux.exists_protocol_padded (k := k) T'
        ((hcallsT' false).trans hA) ((hcallsT' true).trans hB) h1 hMAB
    have hP : TC.ErrLEOnFamLow P (TC.Sectors.std h6) LP ε := by
      intro _ _ _ _ _ θ
      rw [hImpl.error_eq]
      have herr := herrT' θ
      rw [error_eq_of_representatives T' (oldLowA (TC.Sectors.std h6) hpA hηA θ)
        (oldLowB (TC.Sectors.std h6) hpB hηB hr θ)
        (TC.krausOf (LC.boxA1 (TC.Sectors.std h6) (LP.p LP.β) (LP.η LP.β) θ).iso)
        (TC.krausOf (LC.boxB1 (TC.Sectors.std h6) (LP.p LP.c) (LP.η LP.c) LP.r θ).iso)
        (TC.krausChannel_map _ _) (TC.krausChannel_map _ _)] at herr
      exact herr.trans (hAcc _ _ (hmix θ))
    exact (div_le_div_of_nonneg_right (min_le_left _ _) hden).trans
      (hL k (d - 2 * 2 ^ k) MA MB h6 hnL hMAB hreg1 P ⟨hcA.le, hcB.le⟩ ε hP)
  · let S := TC.Sectors.std h6d
    let Tswap := swapSimTree T
    have hAccSwap : AccurateOn Tswap MixedPair ε := fun A B hAB =>
      (channelError_swapSimTree_le T A B).trans (hAcc B A ⟨hAB.2, hAB.1⟩)
    let T' := highReduceTreeAdapt S Tswap
    have hT'A : TC.boxCalls false T' ≤ MB :=
      (boxCalls_highReduceTreeAdapt_le S Tswap false).trans
        ((boxCalls_swapSimTree_le T false).trans hB)
    have hT'B : TC.boxCalls true T' ≤ MA :=
      (boxCalls_highReduceTreeAdapt_le S Tswap true).trans
        ((boxCalls_swapSimTree_le T true).trans hA)
    let T'back := swapSimTree T'
    have hT'backA : TC.boxCalls false T'back ≤ MA :=
      (boxCalls_swapSimTree_le T' false).trans hT'B
    have hT'backB : TC.boxCalls true T'back ≤ MB :=
      (boxCalls_swapSimTree_le T' true).trans hT'A
    obtain ⟨P0, _, hcA, hcB, hImpl0⟩ :=
      LApp.LAppSeparateLargeAux.exists_protocol_padded (k := k) T'back
        hT'backA hT'backB h1 hMAB
    let HP := LApp.Sep.highParams csH csL.α_le_one k hMAB hreg2
    have hcount' : P0.relabel.CountLE HP.m HP.ℓ :=
      (TC.Protocol.CountLE.relabel ⟨hcA.le, hcB.le⟩).mono
        (LApp.Sep.slotsB_le_highParams_m csH csL.α_le_one k hMAB hreg2)
        (LApp.Sep.slotsA_le_highParams_ℓ csH csL.α_le_one k hMAB hreg2)
    have hP0 : TC.ErrLEOnFam2 P0.relabel S HP.p ε := by
      have hp0 : 0 < HP.p := HP.p_pos
      have hbase : TC.ErrLEOnFam2 P0.relabel S HP.p ε := by
        refine ⟨fun hp τ hτ H Y θ => ?_, fun hp θ => ?_⟩
        · rw [TC.Protocol.error_relabel, hImpl0.error_eq]
          have hsw := channelError_swapSimTree_le T' (oldHighB S θ) (oldHighA S hp hτ H Y θ)
          have hch := channelError_highReduceTreeAdapt_boxA2_v2 S hp hp0.ne' hτ H Y θ Tswap
          rw [error_eq_of_representatives T'back (oldHighB S θ) (oldHighA S hp hτ H Y θ)
            (TC.krausOf (LC.boxB2 S θ)) (TC.krausOf (LC.boxA2 S HP.p τ H Y θ))
            (TC.krausChannel_map _ _) (TC.krausChannel_map _ _)] at hsw
          refine hsw.trans (hch.trans (hAccSwap _ _ ⟨highActiveBoxA_isMixedUnitary S HP.p hp τ hτ H Y θ, ?_⟩))
          change TD.IsMixedUnitary (krausChannel (TC.krausOf (LC.boxB2 S θ)) _).map
          rw [TC.krausChannel_map]
          exact boxB2_isMixedUnitary S θ
        · rw [TC.Protocol.error_relabel, hImpl0.error_eq]
          have hτ0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
          have hsw := channelError_swapSimTree_le T' (oldHighB S θ) (oldMixHighA S hp hτ0 0 0 θ)
          have hch := channelError_highReduceTreeAdapt_mixA2_v2 S hp hp0.ne' hτ0 0 0 θ Tswap
          rw [error_eq_of_representatives T'back (oldHighB S θ) (oldMixHighA S hp hτ0 0 0 θ)
            (TC.krausOf (LC.boxB2 S θ)) (TC.krausOf (LC.mixA2 S HP.p 0 0 0 θ))
            (TC.krausChannel_map _ _) (TC.krausChannel_map _ _)] at hsw
          refine hsw.trans (hch.trans (hAccSwap _ _ ⟨?_, ?_⟩))
          · exact mixTwoBoxes_isMixedUnitary _ _
              (highActiveBoxA_isMixedUnitary S HP.p hp 0 hτ0 0 0 θ)
              (highActiveBoxA_isMixedUnitary S 1 ⟨zero_le_one, le_rfl⟩ 0 hτ0 0 0 θ)
          · change TD.IsMixedUnitary (krausChannel (TC.krausOf (LC.boxB2 S θ)) _).map
            rw [TC.krausChannel_map]
            exact boxB2_isMixedUnitary S θ
      exact hbase
    have hhi := LApp.Sep.le_of_highParams csH csL.α_le_one k hMAB hreg2 hα hcH.le
      (hH k d h6d hnH HP P0.relabel hcount' ε hP0)
    exact (div_le_div_of_nonneg_right (min_le_right _ _) hden).trans hhi

/-- **v2 Theorem 3 / Separate Budgets (mixed-unitary pairs, large dimension `d ≥ d₀`)**:
there exist `d₀` and `c > 0` such that for all `d ≥ d₀`, `1 ≤ MA ≤ MB`, and any simulator with
`boxCalls false T ≤ MA` and `boxCalls true T ≤ MB`, there exists a mixed-unitary pair `(A, B)`
with `c · min(1, d²/MA) · (min(1, d²/MB))² ≤ channelError T A B`. -/
theorem separate_budgets_lower_mixed :
    ∃ (d₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ (d MA MB : ℕ) [NeZero d], d₀ ≤ d → 1 ≤ MA → MA ≤ MB →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator d q M),
          TC.boxCalls false T ≤ MA → TC.boxCalls true T ≤ MB →
          ∃ A B : Box d, MixedPair A B ∧
            c * min 1 ((d : ℝ) ^ 2 / (MA : ℝ)) * (min 1 ((d : ℝ) ^ 2 / (MB : ℝ))) ^ 2 ≤
              channelError T A B := by
  obtain ⟨c_r, d₀, hc_r, hd₀, hbound⟩ := separate_budgets_errLE_mixed
  let C_sep : ℝ := 512 * 1024 ^ 2
  have hC_sep : 0 < C_sep := by norm_num [C_sep]
  let c : ℝ := c_r / (2 * C_sep)
  have hc : 0 < c := div_pos hc_r (mul_pos two_pos hC_sep)
  refine ⟨d₀, c, hc, fun d MA MB _ hd h1 hMAB q M _ _ T hA hB => ?_⟩
  by_contra hnot
  set ε : ℝ := c * min 1 ((d : ℝ) ^ 2 / (MA : ℝ)) * (min 1 ((d : ℝ) ^ 2 / (MB : ℝ))) ^ 2
  have hAcc : AccurateOn T MixedPair ε := fun A B hAB =>
    le_of_not_ge fun hge => hnot ⟨A, B, hAB, hge⟩
  have hle := hbound d MA MB hd h1 hMAB T hA hB ε hAcc
  have hrate := sep_rate_le_of_le_sixteen (lt_sixteen_mul_two_pow_chooseK8 d).le h1 (h1.trans hMAB)
  have hpos := LApp.Sep.β_mul_b_sq_pos (chooseK8 d) MA MB
  have h1' : ε ≤ c * C_sep / (LApp.Sep.β (chooseK8 d) MA * LApp.Sep.b (chooseK8 d) MB ^ 2) := by
    dsimp only [ε]
    rw [mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hrate hc.le
  have h2' : c_r ≤ c * C_sep := (div_le_div_iff_of_pos_right hpos).mp (hle.trans h1')
  have hlt : c * C_sep = c_r / 2 := by
    dsimp only [c]
    field_simp [hC_sep.ne']
  linarith

/-- **v2 Theorem 3 / Separate Budgets (uniform mixtures of unitaries, large dimension `d ≥ d₀`)**:
produces a uniform-mixture witness pair `(TD.uniformKraus U, TD.uniformKraus V)` with common
length `K ≥ 1`. -/
theorem separate_budgets_lower_uniform :
    ∃ (d₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ (d MA MB : ℕ) [NeZero d], d₀ ≤ d → 1 ≤ MA → MA ≤ MB →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator d q M),
          TC.boxCalls false T ≤ MA → TC.boxCalls true T ≤ MB →
          ∃ (K : ℕ) (_ : NeZero K) (U V : Fin K → Matrix.unitaryGroup (Fin d) ℂ),
            c * min 1 ((d : ℝ) ^ 2 / (MA : ℝ)) * (min 1 ((d : ℝ) ^ 2 / (MB : ℝ))) ^ 2 ≤
              TC.simulationError T (TD.uniformKraus U) (TD.uniformKraus V)
                (TD.uniformKraus_complete U) (TD.uniformKraus_complete V) := by
  obtain ⟨d₀, c, hc, hbound⟩ := separate_budgets_lower_mixed
  refine ⟨max d₀ 1, c / 2, half_pos hc, fun d MA MB _ hd h1 hMAB q M _ _ T hA hB => ?_⟩
  obtain ⟨A, B, hAB, herr⟩ := hbound d MA MB ((le_max_left _ _).trans hd) h1 hMAB T hA hB
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_right _ _).trans hd))
  have hMA_pos : (0 : ℝ) < (MA : ℝ) := Nat.cast_pos.mpr h1
  have hMB_pos : (0 : ℝ) < (MB : ℝ) := Nat.cast_pos.mpr (h1.trans hMAB)
  have hrate_pos : 0 < min 1 ((d : ℝ) ^ 2 / (MA : ℝ)) * (min 1 ((d : ℝ) ^ 2 / (MB : ℝ))) ^ 2 :=
    mul_pos (lt_min one_pos (by positivity)) (pow_pos (lt_min one_pos (by positivity)) 2)
  have hstrict : (c / 2) * min 1 ((d : ℝ) ^ 2 / (MA : ℝ)) *
      (min 1 ((d : ℝ) ^ 2 / (MB : ℝ))) ^ 2 <
      TC.simulationError T A.kraus B.kraus
        (TC.kraus_complete_of_map A.map_eq_ofKraus)
        (TC.kraus_complete_of_map B.map_eq_ofKraus) := by
    rw [← error_eq_of_representatives T A B A.kraus B.kraus A.map_eq_ofKraus B.map_eq_ofKraus]
    have hlt : (c / 2) * min 1 ((d : ℝ) ^ 2 / (MA : ℝ)) * (min 1 ((d : ℝ) ^ 2 / (MB : ℝ))) ^ 2 <
        c * min 1 ((d : ℝ) ^ 2 / (MA : ℝ)) * (min 1 ((d : ℝ) ^ 2 / (MB : ℝ))) ^ 2 := by
      have : c / 2 < c := by linarith
      nlinarith
    exact hlt.trans_le herr
  obtain ⟨K, hK, U, V, hgt⟩ := TD.exists_uniform_simulationError_gt T A.kraus B.kraus
    (TC.kraus_complete_of_map A.map_eq_ofKraus) (TC.kraus_complete_of_map B.map_eq_ofKraus)
    (A.map_eq_ofKraus ▸ hAB.1) (B.map_eq_ofKraus ▸ hAB.2) hstrict
  exact ⟨K, hK, U, V, hgt.le⟩

end Theorem3

/-! ## Section 4: v2 Lemma 8 (`BackwardMixedTarget`) via Stinespring Protocol Pullback -/

section BackwardMixed

/-! ### 4.1: General pullback of `CenteredTestInstance` along an output isometry -/

/-- Any isometry `W` (`Wᴴ * W = 1`) has adjoint `Wᴴ` contracting the Euclidean norm:
`‖Wᴴ u‖₂² ≤ ‖u‖₂²`. -/
theorem sum_normSq_adj_mulVec_le_of_isometry {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (W : Matrix β α ℂ) (hW : Wᴴ * W = 1) (u : β → ℂ) :
    ∑ a : α, ‖(Wᴴ *ᵥ u) a‖ ^ 2 ≤ ∑ b : β, ‖u b‖ ^ 2 := by
  let v : β → ℂ := u - W *ᵥ (Wᴴ *ᵥ u)
  have hnonneg : (0 : ℝ) ≤ ∑ b : β, ‖v b‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hre : ((∑ b : β, ‖v b‖ ^ 2 : ℝ) : ℂ) =
      ((∑ b : β, ‖u b‖ ^ 2 : ℝ) : ℂ) - ((∑ a : α, ‖(Wᴴ *ᵥ u) a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← LC.LCPurifiedAux.star_dotProduct_self v, ← LC.LCPurifiedAux.star_dotProduct_self u,
      ← LC.LCPurifiedAux.star_dotProduct_self (Wᴴ *ᵥ u)]
    have hdot1 : star (W *ᵥ (Wᴴ *ᵥ u)) ⬝ᵥ u = star (Wᴴ *ᵥ u) ⬝ᵥ (Wᴴ *ᵥ u) := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
    have hdot2 : star u ⬝ᵥ (W *ᵥ (Wᴴ *ᵥ u)) = star (Wᴴ *ᵥ u) ⬝ᵥ (Wᴴ *ᵥ u) := by
      rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    have hdot3 : star (W *ᵥ (Wᴴ *ᵥ u)) ⬝ᵥ (W *ᵥ (Wᴴ *ᵥ u)) = star (Wᴴ *ᵥ u) ⬝ᵥ (Wᴴ *ᵥ u) := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hW, Matrix.vecMul_one]
    simp only [v, star_sub, sub_dotProduct, dotProduct_sub, hdot1, hdot2, hdot3]
    ring
  have hre' : ∑ b : β, ‖v b‖ ^ 2 = (∑ b : β, ‖u b‖ ^ 2) - (∑ a : α, ‖(Wᴴ *ᵥ u) a‖ ^ 2) := by
    have := congrArg Complex.re hre
    simpa only [Complex.ofReal_re, Complex.sub_re] using this
  linarith

/-- Memory-free core predicate equivalent to `LC.CenteredTest` (independent of `P.Mem`). -/
def CenteredTestCore {D L : ℕ} {R LA LB : Type} [Fintype R] [DecidableEq R]
    [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (b : Bool) (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    (j : Fin L) (X : CMatrix (R × TC.Env L (LA ⊕ LB))) : Prop :=
  ∀ (x₁ x₂ : Fin D) (r₁ r₂ : R) (κ₁ κ₂ : TC.Env L (LA ⊕ LB)),
    κ₁ j = none → κ₂ j = none →
    ∑ y : Fin D, ∑ l₁ : LA ⊕ LB, ∑ l₂ : LA ⊕ LB,
      star (TC.Protocol.boxKraus (TC.krausOf VA) (TC.krausOf VB) b l₁ y x₁) *
      X (r₁, Function.update κ₁ j (some l₁)) (r₂, Function.update κ₂ j (some l₂)) *
      TC.Protocol.boxKraus (TC.krausOf VA) (TC.krausOf VB) b l₂ y x₂ = 0

/-- Helper: sum over environments `κ'` with `Function.update κ' j none = κ` (when `κ j = none`)
splits as `κ` plus `Function.update κ j (some l)`. -/
private theorem sum_env_of_update_eq {L : ℕ} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    (j : Fin L) {κ : TC.Env L Lab} (hκ : κ j = none) (g : TC.Env L Lab → ℂ)
    (h0 : g κ = 0) :
    ∑ κ' : TC.Env L Lab, (if Function.update κ' j none = κ then g κ' else 0) =
      ∑ l : Lab, g (Function.update κ j (some l)) := by
  have hfilt : ∑ κ' : TC.Env L Lab, (if Function.update κ' j none = κ then g κ' else 0) =
      ∑ κ' ∈ Finset.univ.filter (fun κ' : TC.Env L Lab =>
        Function.update κ' j none = κ ∧ κ' j ≠ none), g κ' := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun κ' _ => ?_
    by_cases h1 : Function.update κ' j none = κ
    · by_cases h2 : κ' j = none
      · have hκ' : κ' = κ := by
          funext s
          by_cases hs : s = j
          · subst hs; rw [h2, hκ]
          · have := congrFun h1 s; simpa [Function.update_of_ne hs] using this
        subst hκ'
        simp [h1, h2, h0]
      · simp [h1, h2]
    · simp [h1]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun l _ => Function.update κ j (some l)) ?_ ?_ ?_ ?_
  · intro l _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_idem,
      Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true, and_true]
    exact Function.update_eq_self_iff.mpr hκ.symm
  · intro l₁ _ l₂ _ heq
    have := congrFun heq j
    simpa [Function.update_self] using this
  · intro κ' hκ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ'
    rcases Option.ne_none_iff_exists'.mp hκ'.2 with ⟨l, hl⟩
    refine ⟨l, Finset.mem_univ l, ?_⟩
    funext s
    by_cases hs : s = j
    · subst hs; simp [Function.update_self, hl]
    · dsimp only
      rw [Function.update_of_ne hs, ← hκ'.1, Function.update_of_ne hs]
  · intro _ _; rfl

theorem centeredTest_imp_core {D : ℕ} (P : Protocol D) [Nonempty P.Mem]
    {R LA LB : Type} [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    {VA : Matrix (Fin D × LA) (Fin D) ℂ} {VB : Matrix (Fin D × LB) (Fin D) ℂ}
    {j : Fin P.L} {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (h : LC.CenteredTest P VA VB j X) :
    CenteredTestCore (P.pattern j) VA VB j X := by
  intro x₁ x₂ r₁ r₂ κ₁ κ₂ hκ₁ hκ₂
  let m₀ : P.Mem := Classical.arbitrary P.Mem
  have hpt := congrFun (congrFun h ((x₁, m₀), r₁, κ₁)) ((x₂, m₀), r₂, κ₂)
  simp only [Matrix.zero_apply] at hpt
  rw [← hpt]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hL : ∀ (ym : Fin D × P.Mem) (q : R × TC.Env P.L (LA ⊕ LB)),
      ((LC.slotOp P R VA VB j)ᴴ * LC.liftRun P X) ((x₁, m₀), r₁, κ₁) (ym, q) =
        if ym.2 = m₀ then
          ∑ l₁ : LA ⊕ LB,
            star (TC.Protocol.boxKraus (TC.krausOf VA) (TC.krausOf VB) (P.pattern j) l₁ ym.1 x₁) *
            X (r₁, Function.update κ₁ j (some l₁)) q
        else 0 := by
    intro ⟨y, m⟩ ⟨r', κ'⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (y, m)]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
      · simp only [Matrix.conjTranspose_apply, LC.slotOp_apply, LC.liftRun_apply,
          ↓reduceIte, TC.Protocol.slotKraus]
        by_cases hm : m = m₀
        · subst hm
          simp only [↓reduceIte, true_and]
          simp_rw [apply_ite star, star_zero, ite_mul, zero_mul]
          rw [sum_env_of_update_eq j hκ₁
            (fun κ'' => star ((κ'' j).elim 0 fun l =>
              TC.Protocol.boxKraus (TC.krausOf VA) (TC.krausOf VB) (P.pattern j) l y x₁) *
              X (r₁, κ'') (r', κ'))
            (by simp [hκ₁])]
          simp_rw [Function.update_self, Option.elim_some]
        · simp [hm]
      · intro r'' _ hr''; exact Finset.sum_eq_zero fun _ _ => by
          simp [Matrix.conjTranspose_apply, LC.slotOp_apply, hr'']
      · intro hm; exact absurd (Finset.mem_univ r₁) hm
    · intro zm _ hzm; exact Finset.sum_eq_zero fun _ _ => by
        simp [LC.liftRun_apply, hzm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hL, LC.slotOp_apply, TC.Protocol.slotKraus]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single m₀]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single r₂]
    · simp only [↓reduceIte, true_and]
      simp_rw [mul_ite, mul_zero]
      rw [sum_env_of_update_eq j hκ₂
        (fun κ' => (∑ l₁ : LA ⊕ LB,
          star (TC.Protocol.boxKraus (TC.krausOf VA) (TC.krausOf VB) (P.pattern j) l₁ y x₁) *
          X (r₁, Function.update κ₁ j (some l₁)) (r₂, κ')) *
          (κ' j).elim 0 fun l₂ =>
            TC.Protocol.boxKraus (TC.krausOf VA) (TC.krausOf VB) (P.pattern j) l₂ y x₂)
        (by simp [hκ₂])]
      simp_rw [Function.update_self, Option.elim_some, Finset.sum_mul]
      exact Finset.sum_comm
    · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [hr']
    · intro hm; exact absurd (Finset.mem_univ r₂) hm
  · intro m _ hm; exact Finset.sum_eq_zero fun _ _ => by simp [hm]
  · intro hm; exact absurd (Finset.mem_univ m₀) hm

theorem core_imp_centeredTest {D : ℕ} (P : Protocol D)
    {R LA LB : Type} [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    {VA : Matrix (Fin D × LA) (Fin D) ℂ} {VB : Matrix (Fin D × LB) (Fin D) ℂ}
    {j : Fin P.L} {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (h : CenteredTestCore (P.pattern j) VA VB j X) :
    LC.CenteredTest P VA VB j X := by
  ext ⟨⟨x₁, m₁⟩, r₁, κ₁⟩ ⟨⟨x₂, m₂⟩, r₂, κ₂⟩
  simp only [Matrix.zero_apply]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hcond : m₁ = m₂ ∧ κ₁ j = none ∧ κ₂ j = none
  · rcases hcond with ⟨rfl, hκ₁, hκ₂⟩
    have hL : ∀ (ym : Fin D × P.Mem) (q : R × TC.Env P.L (LA ⊕ LB)),
        ((LC.slotOp P R VA VB j)ᴴ * LC.liftRun P X) ((x₁, m₁), r₁, κ₁) (ym, q) =
          if ym.2 = m₁ then
            ∑ l₁ : LA ⊕ LB,
              star (TC.Protocol.boxKraus (TC.krausOf VA) (TC.krausOf VB) (P.pattern j) l₁ ym.1 x₁) *
              X (r₁, Function.update κ₁ j (some l₁)) q
          else 0 := by
      intro ⟨y, m⟩ ⟨r', κ'⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (y, m)]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
        · simp only [Matrix.conjTranspose_apply, LC.slotOp_apply, LC.liftRun_apply,
            ↓reduceIte, TC.Protocol.slotKraus]
          by_cases hm : m = m₁
          · subst hm
            simp only [↓reduceIte, true_and]
            simp_rw [apply_ite star, star_zero, ite_mul, zero_mul]
            rw [sum_env_of_update_eq j hκ₁
              (fun κ'' => star ((κ'' j).elim 0 fun l =>
                TC.Protocol.boxKraus (TC.krausOf VA) (TC.krausOf VB) (P.pattern j) l y x₁) *
                X (r₁, κ'') (r', κ'))
              (by simp [hκ₁])]
            simp_rw [Function.update_self, Option.elim_some]
          · simp [hm]
        · intro r'' _ hr''; exact Finset.sum_eq_zero fun _ _ => by
            simp [Matrix.conjTranspose_apply, LC.slotOp_apply, hr'']
        · intro hm; exact absurd (Finset.mem_univ r₁) hm
      · intro zm _ hzm; exact Finset.sum_eq_zero fun _ _ => by
          simp [LC.liftRun_apply, hzm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hL, LC.slotOp_apply, TC.Protocol.slotKraus]
    rw [Fintype.sum_prod_type]
    trans ∑ y : Fin D, ∑ l₁ : LA ⊕ LB, ∑ l₂ : LA ⊕ LB,
        star (TC.Protocol.boxKraus (TC.krausOf VA) (TC.krausOf VB) (P.pattern j) l₁ y x₁) *
        X (r₁, Function.update κ₁ j (some l₁)) (r₂, Function.update κ₂ j (some l₂)) *
        TC.Protocol.boxKraus (TC.krausOf VA) (TC.krausOf VB) (P.pattern j) l₂ y x₂
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single m₁]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single r₂]
        · simp only [↓reduceIte, true_and]
          simp_rw [mul_ite, mul_zero]
          rw [sum_env_of_update_eq j hκ₂
            (fun κ' => (∑ l₁ : LA ⊕ LB,
              star (TC.Protocol.boxKraus (TC.krausOf VA) (TC.krausOf VB) (P.pattern j) l₁ y x₁) *
              X (r₁, Function.update κ₁ j (some l₁)) (r₂, κ')) *
              (κ' j).elim 0 fun l₂ =>
                TC.Protocol.boxKraus (TC.krausOf VA) (TC.krausOf VB) (P.pattern j) l₂ y x₂)
            (by simp [hκ₂])]
          simp_rw [Function.update_self, Option.elim_some, Finset.sum_mul]
          exact Finset.sum_comm
        · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [hr']
        · intro hm; exact absurd (Finset.mem_univ r₂) hm
      · intro m _ hm; exact Finset.sum_eq_zero fun _ _ => by simp [hm]
      · intro hm; exact absurd (Finset.mem_univ m₁) hm
    · exact h x₁ x₂ r₁ r₂ κ₁ κ₂ hκ₁ hκ₂
  · refine Finset.sum_eq_zero fun ym _ => Finset.sum_eq_zero fun q _ => ?_
    by_cases hκ₂ : κ₂ j = none
    · by_cases hm : ym.2 = m₂
      · have hleft : ((LC.slotOp P R VA VB j)ᴴ * LC.liftRun P X) ((x₁, m₁), r₁, κ₁) (ym, q) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun zm _ => Finset.sum_eq_zero fun q' _ => ?_
          by_cases hzm : zm = ym
          · subst hzm
            by_cases hm12 : m₁ = m₂
            · have hκ₁ : κ₁ j ≠ none := fun h1 => hcond ⟨hm12, h1, hκ₂⟩
              have hne : Function.update q'.2 j none ≠ κ₁ := fun heq => by
                have := congrFun heq j
                simp [Function.update_self] at this
                exact hκ₁ this.symm
              simp [Matrix.conjTranspose_apply, LC.slotOp_apply, hne]
            · simp [Matrix.conjTranspose_apply, LC.slotOp_apply, hm, Ne.symm hm12]
          · simp [LC.liftRun_apply, hzm]
        rw [hleft, zero_mul]
      · simp [LC.slotOp_apply, hm]
    · have hne : Function.update q.2 j none ≠ κ₂ := fun heq => by
        have := congrFun heq j
        simp [Function.update_self] at this
        exact hκ₂ this.symm
      simp [LC.slotOp_apply, hne]

/-- Helper: single-box contraction for `CenteredTestCore.pullback`. -/
private theorem wrapKraus_centered_sum {D : ℕ} (G : CoherentGadget D)
    {L : Type} [Fintype L] [DecidableEq L]
    (V : Matrix (Fin D × L) (Fin D) ℂ) (x₁ x₂ : Fin D) (W : L → L → ℂ)
    (h0 : ∀ z₁ z₂ : Fin D,
      ∑ y : Fin D, ∑ l₁ : L, ∑ l₂ : L,
        star (TC.krausOf V l₁ y z₁) * W l₁ l₂ * TC.krausOf V l₂ y z₂ = 0) :
    ∑ y : Fin D, ∑ l₁ : L, ∑ l₂ : L, ∑ a : G.Anc,
      star (G.wrapKraus (TC.krausOf V) (l₁, a) y x₁) * W l₁ l₂ *
        G.wrapKraus (TC.krausOf V) (l₂, a) y x₂ = 0 := by
  have hcontract : ∀ (l₁ l₂ : L),
      ∑ y : Fin D, ∑ a : G.Anc,
        star (G.wrapKraus (TC.krausOf V) (l₁, a) y x₁) *
        G.wrapKraus (TC.krausOf V) (l₂, a) y x₂ =
      ∑ z₁ : Fin D, ∑ z₂ : Fin D, ∑ t : G.Tag,
        star (G.E (z₁, t) x₁) * G.E (z₂, t) x₂ *
          ∑ y : Fin D, star (TC.krausOf V l₁ y z₁) * TC.krausOf V l₂ y z₂ := by
    intro l₁ l₂
    have hmat : ∑ a : G.Anc,
        (G.wrapKraus (TC.krausOf V) (l₁, a))ᴴ * G.wrapKraus (TC.krausOf V) (l₂, a) =
      G.Eᴴ * (((TC.krausOf V l₁)ᴴ * TC.krausOf V l₂) ⊗ₖ (1 : CMatrix G.Tag)) * G.E := by
      have hterm : ∀ a : G.Anc,
          (G.wrapKraus (TC.krausOf V) (l₁, a))ᴴ * G.wrapKraus (TC.krausOf V) (l₂, a) =
            G.Eᴴ * (TC.krausOf V l₁ ⊗ₖ (1 : CMatrix G.Tag))ᴴ *
              ((G.D_op a)ᴴ * G.D_op a) *
              (TC.krausOf V l₂ ⊗ₖ (1 : CMatrix G.Tag)) * G.E := by
        intro a
        simp only [CoherentGadget.wrapKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      simp_rw [hterm]
      rw [← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum, G.D_complete, Matrix.mul_one,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.mul_assoc G.Eᴴ, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hpt := congrFun (congrFun hmat x₁) x₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type] at hpt
    rw [Finset.sum_comm, hpt]
    trans ∑ z₂ : Fin D, ∑ t : G.Tag, ∑ z₁ : Fin D,
        star (G.E (z₁, t) x₁) * ((TC.krausOf V l₁)ᴴ * TC.krausOf V l₂) z₁ z₂ * G.E (z₂, t) x₂
    · refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_eq_single t]
      · simp [Matrix.kroneckerMap_apply]
      · intro t' _ ht'; simp [Matrix.kroneckerMap_apply, ht']
      · intro hm; exact absurd (Finset.mem_univ t) hm
    · trans ∑ z₁ : Fin D, ∑ z₂ : Fin D, ∑ t : G.Tag,
          star (G.E (z₁, t) x₁) * ((TC.krausOf V l₁)ᴴ * TC.krausOf V l₂) z₁ z₂ * G.E (z₂, t) x₂
      · rw [Finset.sum_comm]
        trans ∑ t : G.Tag, ∑ z₁ : Fin D, ∑ z₂ : Fin D,
            star (G.E (z₁, t) x₁) * ((TC.krausOf V l₁)ᴴ * TC.krausOf V l₂) z₁ z₂ * G.E (z₂, t) x₂
        · refine Finset.sum_congr rfl fun t _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ =>
          Finset.sum_congr rfl fun t _ => ?_
        rw [Matrix.mul_apply]
        simp only [Matrix.conjTranspose_apply]
        ring
  trans ∑ l₁ : L, ∑ l₂ : L, W l₁ l₂ *
      (∑ y : Fin D, ∑ a : G.Anc,
        star (G.wrapKraus (TC.krausOf V) (l₁, a) y x₁) * G.wrapKraus (TC.krausOf V) (l₂, a) y x₂)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  · simp_rw [hcontract, Finset.mul_sum]
    -- Reorder `∑ l₁, ∑ l₂, ∑ z₁, ∑ z₂, ∑ t, ∑ y` to `∑ z₁, ∑ z₂, ∑ t, ... * ∑ y, ∑ l₁, ∑ l₂`
    have hpull_l2 : ∀ l₁ : L,
        ∑ l₂ : L, ∑ z₁ : Fin D, ∑ z₂ : Fin D, ∑ t : G.Tag, ∑ y : Fin D,
          W l₁ l₂ * (star (G.E (z₁, t) x₁) * G.E (z₂, t) x₂ *
            (star (TC.krausOf V l₁ y z₁) * TC.krausOf V l₂ y z₂)) =
        ∑ z₁ : Fin D, ∑ z₂ : Fin D, ∑ t : G.Tag, ∑ y : Fin D, ∑ l₂ : L,
          star (G.E (z₁, t) x₁) * G.E (z₂, t) x₂ *
            (star (TC.krausOf V l₁ y z₁) * W l₁ l₂ * TC.krausOf V l₂ y z₂) := by
      intro l₁
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun l₂ _ => by ring
    simp_rw [hpull_l2]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun z₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun z₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [Finset.sum_comm]
    trans star (G.E (z₁, t) x₁) * G.E (z₂, t) x₂ *
        (∑ y : Fin D, ∑ l₁ : L, ∑ l₂ : L,
          star (TC.krausOf V l₁ y z₁) * W l₁ l₂ * TC.krausOf V l₂ y z₂)
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [Finset.mul_sum]
    · rw [h0 z₁ z₂, mul_zero]

/-- Pulling back a `CenteredTestCore` along coherent slot gadgets `GA, GB`. -/
theorem CenteredTestCore.pullback {D L : ℕ} {R LA LB : Type} [Fintype R] [DecidableEq R]
    [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (GA GB : CoherentGadget D) {b : Bool}
    {VA : Matrix (Fin D × LA) (Fin D) ℂ} {VB : Matrix (Fin D × LB) (Fin D) ℂ}
    {j : Fin L} {X : CMatrix (R × TC.Env L (LA ⊕ LB))}
    (h : CenteredTestCore b VA VB j X) :
    CenteredTestCore b (GA.wrapIso VA) (GB.wrapIso VB) j
      (pullbackTest (AncA := GA.Anc) (AncB := GB.Anc) X) := by
  intro x₁ x₂ r₁ r₂ κ₁ κ₂ hκ₁ hκ₂
  have hproj_none₁ : projEnv κ₁ j = none := by simp [projEnv, hκ₁]
  have hproj_none₂ : projEnv κ₂ j = none := by simp [projEnv, hκ₂]
  cases b
  · -- Box A (`b = false`)
    have hsum : ∀ y : Fin D,
        ∑ l₁ : (LA × GA.Anc) ⊕ (LB × GB.Anc), ∑ l₂ : (LA × GA.Anc) ⊕ (LB × GB.Anc),
          star (TC.Protocol.boxKraus (TC.krausOf (GA.wrapIso VA))
            (TC.krausOf (GB.wrapIso VB)) false l₁ y x₁) *
          pullbackTest (AncA := GA.Anc) (AncB := GB.Anc) X
            (r₁, Function.update κ₁ j (some l₁))
            (r₂, Function.update κ₂ j (some l₂)) *
          TC.Protocol.boxKraus (TC.krausOf (GA.wrapIso VA))
            (TC.krausOf (GB.wrapIso VB)) false l₂ y x₂ =
        if ancEnv κ₁ = ancEnv κ₂ then
          ∑ i₁ : LA, ∑ i₂ : LA, ∑ a : GA.Anc,
            star (GA.wrapKraus (TC.krausOf VA) (i₁, a) y x₁) *
            X (r₁, Function.update (projEnv κ₁) j (some (Sum.inl i₁)))
              (r₂, Function.update (projEnv κ₂) j (some (Sum.inl i₂))) *
            GA.wrapKraus (TC.krausOf VA) (i₂, a) y x₂
        else 0 := by
      intro y
      rw [Fintype.sum_sum_type]
      simp_rw [Fintype.sum_sum_type, TC.Protocol.boxKraus_false_inl,
        TC.Protocol.boxKraus_false_inr, GA.krausOf_wrapIso]
      simp only [Matrix.zero_apply, star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      by_cases hanc : ancEnv κ₁ = ancEnv κ₂
      · simp only [hanc, ↓reduceIte]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_eq_single a₁]
        · have hanc_upd :
              ancEnv (Function.update κ₁ j (some (Sum.inl (i₁, a₁)))) =
                ancEnv (Function.update κ₂ j (some (Sum.inl (i₂, a₁)))) := by
            funext s
            by_cases hs : s = j
            · subst hs; simp [ancEnv, ancLab]
            · simp only [ancEnv, Function.update_of_ne hs]
              exact congrFun hanc s
          have hproj_upd₁ :
              projEnv (Function.update κ₁ j (some (Sum.inl (i₁, a₁)))) =
                Function.update (projEnv κ₁) j (some (Sum.inl i₁)) := by
            funext s
            by_cases hs : s = j
            · subst hs; simp [projEnv, projLab]
            · simp [projEnv, Function.update_of_ne hs]
          have hproj_upd₂ :
              projEnv (Function.update κ₂ j (some (Sum.inl (i₂, a₁)))) =
                Function.update (projEnv κ₂) j (some (Sum.inl i₂)) := by
            funext s
            by_cases hs : s = j
            · subst hs; simp [projEnv, projLab]
            · simp [projEnv, Function.update_of_ne hs]
          simp [pullbackTest, hanc_upd, hproj_upd₁, hproj_upd₂]
        · intro a₂ _ ha₂
          have hne : ancEnv (Function.update κ₁ j (some (Sum.inl (i₁, a₁)))) ≠
              ancEnv (Function.update κ₂ j (some (Sum.inl (i₂, a₂)))) := fun heq => by
            have := congrFun heq j
            simp [ancEnv, ancLab] at this
            exact ha₂ this.symm
          simp [pullbackTest, hne]
        · intro hm; exact absurd (Finset.mem_univ a₁) hm
      · simp only [hanc, ↓reduceIte]
        refine Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun a₁ _ =>
          Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun a₂ _ => ?_
        have hne : ancEnv (Function.update κ₁ j (some (Sum.inl (i₁, a₁)))) ≠
            ancEnv (Function.update κ₂ j (some (Sum.inl (i₂, a₂)))) := fun heq => by
          apply hanc
          funext s
          by_cases hs : s = j
          · subst hs; simp [ancEnv, hκ₁, hκ₂]
          · have := congrFun heq s
            simpa [ancEnv, Function.update_of_ne hs] using this
        simp [pullbackTest, hne]
    simp_rw [hsum]
    by_cases hanc : ancEnv κ₁ = ancEnv κ₂
    · simp only [hanc, ↓reduceIte]
      refine wrapKraus_centered_sum GA VA x₁ x₂
        (fun i₁ i₂ => X (r₁, Function.update (projEnv κ₁) j (some (Sum.inl i₁)))
          (r₂, Function.update (projEnv κ₂) j (some (Sum.inl i₂)))) ?_
      intro z₁ z₂
      have hz := h z₁ z₂ r₁ r₂ (projEnv κ₁) (projEnv κ₂) hproj_none₁ hproj_none₂
      simpa [Fintype.sum_sum_type, TC.Protocol.boxKraus] using hz
    · simp [hanc]
  · -- Box B (`b = true`)
    have hsum : ∀ y : Fin D,
        ∑ l₁ : (LA × GA.Anc) ⊕ (LB × GB.Anc), ∑ l₂ : (LA × GA.Anc) ⊕ (LB × GB.Anc),
          star (TC.Protocol.boxKraus (TC.krausOf (GA.wrapIso VA))
            (TC.krausOf (GB.wrapIso VB)) true l₁ y x₁) *
          pullbackTest (AncA := GA.Anc) (AncB := GB.Anc) X
            (r₁, Function.update κ₁ j (some l₁))
            (r₂, Function.update κ₂ j (some l₂)) *
          TC.Protocol.boxKraus (TC.krausOf (GA.wrapIso VA))
            (TC.krausOf (GB.wrapIso VB)) true l₂ y x₂ =
        if ancEnv κ₁ = ancEnv κ₂ then
          ∑ j₁ : LB, ∑ j₂ : LB, ∑ a : GB.Anc,
            star (GB.wrapKraus (TC.krausOf VB) (j₁, a) y x₁) *
            X (r₁, Function.update (projEnv κ₁) j (some (Sum.inr j₁)))
              (r₂, Function.update (projEnv κ₂) j (some (Sum.inr j₂))) *
            GB.wrapKraus (TC.krausOf VB) (j₂, a) y x₂
        else 0 := by
      intro y
      rw [Fintype.sum_sum_type]
      simp_rw [Fintype.sum_sum_type, TC.Protocol.boxKraus_true_inl,
        TC.Protocol.boxKraus_true_inr, GB.krausOf_wrapIso]
      simp only [Matrix.zero_apply, star_zero, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      by_cases hanc : ancEnv κ₁ = ancEnv κ₂
      · simp only [hanc, ↓reduceIte]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_eq_single a₁]
        · have hanc_upd :
              ancEnv (Function.update κ₁ j (some (Sum.inr (j₁, a₁)))) =
                ancEnv (Function.update κ₂ j (some (Sum.inr (j₂, a₁)))) := by
            funext s
            by_cases hs : s = j
            · subst hs; simp [ancEnv, ancLab]
            · simp only [ancEnv, Function.update_of_ne hs]
              exact congrFun hanc s
          have hproj_upd₁ :
              projEnv (Function.update κ₁ j (some (Sum.inr (j₁, a₁)))) =
                Function.update (projEnv κ₁) j (some (Sum.inr j₁)) := by
            funext s
            by_cases hs : s = j
            · subst hs; simp [projEnv, projLab]
            · simp [projEnv, Function.update_of_ne hs]
          have hproj_upd₂ :
              projEnv (Function.update κ₂ j (some (Sum.inr (j₂, a₁)))) =
                Function.update (projEnv κ₂) j (some (Sum.inr j₂)) := by
            funext s
            by_cases hs : s = j
            · subst hs; simp [projEnv, projLab]
            · simp [projEnv, Function.update_of_ne hs]
          simp [pullbackTest, hanc_upd, hproj_upd₁, hproj_upd₂]
        · intro a₂ _ ha₂
          have hne : ancEnv (Function.update κ₁ j (some (Sum.inr (j₁, a₁)))) ≠
              ancEnv (Function.update κ₂ j (some (Sum.inr (j₂, a₂)))) := fun heq => by
            have := congrFun heq j
            simp [ancEnv, ancLab] at this
            exact ha₂ this.symm
          simp [pullbackTest, hne]
        · intro hm; exact absurd (Finset.mem_univ a₁) hm
      · simp only [hanc, ↓reduceIte]
        refine Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun a₁ _ =>
          Finset.sum_eq_zero fun j₂ _ => Finset.sum_eq_zero fun a₂ _ => ?_
        have hne : ancEnv (Function.update κ₁ j (some (Sum.inr (j₁, a₁)))) ≠
            ancEnv (Function.update κ₂ j (some (Sum.inr (j₂, a₂)))) := fun heq => by
          apply hanc
          funext s
          by_cases hs : s = j
          · subst hs; simp [ancEnv, hκ₁, hκ₂]
          · have := congrFun heq s
            simpa [ancEnv, Function.update_of_ne hs] using this
        simp [pullbackTest, hne]
    simp_rw [hsum]
    by_cases hanc : ancEnv κ₁ = ancEnv κ₂
    · simp only [hanc, ↓reduceIte]
      refine wrapKraus_centered_sum GB VB x₁ x₂
        (fun j₁ j₂ => X (r₁, Function.update (projEnv κ₁) j (some (Sum.inr j₁)))
          (r₂, Function.update (projEnv κ₂) j (some (Sum.inr j₂)))) ?_
      intro z₁ z₂
      have hz := h z₁ z₂ r₁ r₂ (projEnv κ₁) (projEnv κ₂) hproj_none₁ hproj_none₂
      simpa [Fintype.sum_sum_type, TC.Protocol.boxKraus] using hz
    · simp [hanc]

/-- Extracting `VAᴴ * dVA = 0` or `VBᴴ * dVB = 0` from `CenteredIns` on a slot `j`. -/
theorem slotOp_adj_mul_slotOp_eq_zero_iff {D : ℕ} (P : Protocol D) [Nonempty P.Mem]
    {R LA LB : Type} [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    {VA dVA : Matrix (Fin D × LA) (Fin D) ℂ} {VB dVB : Matrix (Fin D × LB) (Fin D) ℂ}
    {j : Fin P.L}
    (h : LC.CenteredIns P VA VB j (LC.slotOp P R dVA dVB j)) :
    (P.pattern j = false → VAᴴ * dVA = 0) ∧ (P.pattern j = true → VBᴴ * dVB = 0) := by
  have hentry : ∀ x₁ x₂ : Fin D,
      ∑ y : Fin D, ∑ l : LA ⊕ LB,
        star (TC.Protocol.boxKraus (TC.krausOf VA) (TC.krausOf VB) (P.pattern j) l y x₁) *
          TC.Protocol.boxKraus (TC.krausOf dVA) (TC.krausOf dVB) (P.pattern j) l y x₂ = 0 := by
    intro x₁ x₂
    let m₀ : P.Mem := Classical.arbitrary P.Mem
    let r₀ : R := Classical.arbitrary R
    let κ₀ : TC.Env P.L (LA ⊕ LB) := TC.Env.blank
    have hpt := congrFun (congrFun h ((x₁, m₀), r₀, κ₀)) ((x₂, m₀), r₀, κ₀)
    simp only [Matrix.zero_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, LC.slotOp_apply, TC.Protocol.slotKraus] at hpt
    rw [← hpt]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single m₀]
    · rw [Finset.sum_eq_single r₀]
      · simp only [true_and]
        have hite : ∀ κ' : TC.Env P.L (LA ⊕ LB),
            star (if Function.update κ' j none = κ₀ then
                (κ' j).elim 0 fun l =>
                  TC.Protocol.boxKraus (TC.krausOf VA) (TC.krausOf VB) (P.pattern j) l y x₁
              else 0) *
            (if Function.update κ' j none = κ₀ then
                (κ' j).elim 0 fun l =>
                  TC.Protocol.boxKraus (TC.krausOf dVA) (TC.krausOf dVB) (P.pattern j) l y x₂
              else 0) =
            if Function.update κ' j none = κ₀ then
              star ((κ' j).elim 0 fun l =>
                  TC.Protocol.boxKraus (TC.krausOf VA) (TC.krausOf VB) (P.pattern j) l y x₁) *
                ((κ' j).elim 0 fun l =>
                  TC.Protocol.boxKraus (TC.krausOf dVA) (TC.krausOf dVB) (P.pattern j) l y x₂)
            else 0 := fun κ' => by split_ifs <;> simp
        simp_rw [hite]
        have hκ₀ : κ₀ j = none := rfl
        rw [sum_env_of_update_eq j hκ₀
          (fun κ' => star ((κ' j).elim 0 fun l =>
              TC.Protocol.boxKraus (TC.krausOf VA) (TC.krausOf VB) (P.pattern j) l y x₁) *
            ((κ' j).elim 0 fun l =>
              TC.Protocol.boxKraus (TC.krausOf dVA) (TC.krausOf dVB) (P.pattern j) l y x₂))
          (by simp [hκ₀])]
        simp_rw [Function.update_self, Option.elim_some]
      · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [hr']
      · intro hm; exact absurd (Finset.mem_univ r₀) hm
    · intro m' _ hm'; exact Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [hm']
    · intro hm; exact absurd (Finset.mem_univ m₀) hm
  constructor
  · intro hp
    ext x₁ x₂
    have h0 := hentry x₁ x₂
    rw [hp] at h0
    simp_rw [Fintype.sum_sum_type, TC.Protocol.boxKraus_false_inl, TC.Protocol.boxKraus_false_inr,
      Matrix.zero_apply, star_zero, zero_mul, Finset.sum_const_zero, add_zero] at h0
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simpa [Matrix.conjTranspose_apply, TC.krausOf_apply] using h0
  · intro hp
    ext x₁ x₂
    have h0 := hentry x₁ x₂
    rw [hp] at h0
    simp_rw [Fintype.sum_sum_type, TC.Protocol.boxKraus_true_inl, TC.Protocol.boxKraus_true_inr,
      Matrix.zero_apply, star_zero, zero_mul, Finset.sum_const_zero, zero_add] at h0
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simpa [Matrix.conjTranspose_apply, TC.krausOf_apply] using h0

/-- Building `CenteredIns` on `P` from `VAᴴ * dVA = 0` / `VBᴴ * dVB = 0`. -/
theorem centeredIns_of_adj_mul_eq_zero {D : ℕ} (P : Protocol D)
    {R LA LB : Type} [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    {VA dVA : Matrix (Fin D × LA) (Fin D) ℂ} {VB dVB : Matrix (Fin D × LB) (Fin D) ℂ}
    {j : Fin P.L}
    (hA : P.pattern j = false → VAᴴ * dVA = 0)
    (hB : P.pattern j = true → VBᴴ * dVB = 0) :
    LC.CenteredIns P VA VB j (LC.slotOp P R dVA dVB j) := by
  ext ⟨⟨x₁, m₁⟩, r₁, κ₁⟩ ⟨⟨x₂, m₂⟩, r₂, κ₂⟩
  simp only [Matrix.zero_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, LC.slotOp_apply, TC.Protocol.slotKraus]
  by_cases hcond : m₁ = m₂ ∧ r₁ = r₂ ∧ κ₁ = κ₂ ∧ κ₁ j = none
  · rcases hcond with ⟨rfl, rfl, rfl, hκ₁⟩
    have hsum_y : ∀ y : Fin D,
        ∑ m' : P.Mem, ∑ r' : R, ∑ κ' : TC.Env P.L (LA ⊕ LB),
          star (if m' = m₁ ∧ r' = r₁ ∧ Function.update κ' j none = κ₁ then
              (κ' j).elim 0 fun l =>
                TC.Protocol.boxKraus (TC.krausOf VA) (TC.krausOf VB) (P.pattern j) l y x₁
            else 0) *
          (if m' = m₁ ∧ r' = r₁ ∧ Function.update κ' j none = κ₁ then
              (κ' j).elim 0 fun l =>
                TC.Protocol.boxKraus (TC.krausOf dVA) (TC.krausOf dVB) (P.pattern j) l y x₂
            else 0) =
        ∑ l : LA ⊕ LB,
          star (TC.Protocol.boxKraus (TC.krausOf VA) (TC.krausOf VB) (P.pattern j) l y x₁) *
            TC.Protocol.boxKraus (TC.krausOf dVA) (TC.krausOf dVB) (P.pattern j) l y x₂ := by
      intro y
      rw [Finset.sum_eq_single m₁]
      · rw [Finset.sum_eq_single r₁]
        · simp only [true_and]
          have hite : ∀ κ' : TC.Env P.L (LA ⊕ LB),
              star (if Function.update κ' j none = κ₁ then
                  (κ' j).elim 0 fun l =>
                    TC.Protocol.boxKraus (TC.krausOf VA) (TC.krausOf VB) (P.pattern j) l y x₁
                else 0) *
              (if Function.update κ' j none = κ₁ then
                  (κ' j).elim 0 fun l =>
                    TC.Protocol.boxKraus (TC.krausOf dVA) (TC.krausOf dVB) (P.pattern j) l y x₂
                else 0) =
              if Function.update κ' j none = κ₁ then
                star ((κ' j).elim 0 fun l =>
                    TC.Protocol.boxKraus (TC.krausOf VA) (TC.krausOf VB) (P.pattern j) l y x₁) *
                  ((κ' j).elim 0 fun l =>
                    TC.Protocol.boxKraus (TC.krausOf dVA) (TC.krausOf dVB) (P.pattern j) l y x₂)
              else 0 := fun κ' => by split_ifs <;> simp
          simp_rw [hite]
          rw [sum_env_of_update_eq j hκ₁
            (fun κ' => star ((κ' j).elim 0 fun l =>
                TC.Protocol.boxKraus (TC.krausOf VA) (TC.krausOf VB) (P.pattern j) l y x₁) *
              ((κ' j).elim 0 fun l =>
                TC.Protocol.boxKraus (TC.krausOf dVA) (TC.krausOf dVB) (P.pattern j) l y x₂))
            (by simp [hκ₁])]
          simp_rw [Function.update_self, Option.elim_some]
        · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [hr']
        · intro hm; exact absurd (Finset.mem_univ r₁) hm
      · intro m' _ hm'; exact Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [hm']
      · intro hm; exact absurd (Finset.mem_univ m₁) hm
    simp_rw [hsum_y]
    cases hp : P.pattern j
    · simp_rw [Fintype.sum_sum_type, TC.Protocol.boxKraus_false_inl, TC.Protocol.boxKraus_false_inr,
        Matrix.zero_apply, star_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have h0 := congrFun (congrFun (hA hp) x₁) x₂
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h0
      simpa [Matrix.conjTranspose_apply, TC.krausOf_apply] using h0
    · simp_rw [Fintype.sum_sum_type, TC.Protocol.boxKraus_true_inl, TC.Protocol.boxKraus_true_inr,
        Matrix.zero_apply, star_zero, zero_mul, Finset.sum_const_zero, zero_add]
      have h0 := congrFun (congrFun (hB hp) x₁) x₂
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h0
      simpa [Matrix.conjTranspose_apply, TC.krausOf_apply] using h0
  · refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun m' _ =>
      Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun κ' _ => ?_
    split_ifs with h1 h2
    · exfalso
      apply hcond
      rcases h1 with ⟨rfl, rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl, hκeq⟩
      exact ⟨rfl, rfl, hκeq, Function.update_self j none κ'⟩
    all_goals simp

/-- Extracting `dVA = 0` or `dVB = 0` from `slotOp ... dVA dVB j = 0`. -/
theorem slotOp_eq_zero_imp_box_eq_zero {D : ℕ} (P : Protocol D) [Nonempty P.Mem]
    {R LA LB : Type} [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    {dVA : Matrix (Fin D × LA) (Fin D) ℂ} {dVB : Matrix (Fin D × LB) (Fin D) ℂ}
    {j : Fin P.L} (h : LC.slotOp P R dVA dVB j = 0) :
    (P.pattern j = false → dVA = 0) ∧ (P.pattern j = true → dVB = 0) := by
  let m₀ : P.Mem := Classical.arbitrary P.Mem
  let r₀ : R := Classical.arbitrary R
  let κ₀ : TC.Env P.L (LA ⊕ LB) := TC.Env.blank
  constructor
  · intro hp
    ext ⟨y, i⟩ x
    have hpt := congrFun (congrFun h ((y, m₀), r₀, Function.update κ₀ j (some (Sum.inl i))))
      ((x, m₀), r₀, κ₀)
    have hupd : Function.update (Function.update κ₀ j (some (Sum.inl i))) j none = κ₀ := by
      rw [Function.update_idem]
      exact Function.update_eq_self_iff.mpr rfl
    simpa [LC.slotOp_apply, hupd, Function.update_self, TC.Protocol.slotKraus, hp,
      TC.Protocol.boxKraus, TC.krausOf_apply] using hpt
  · intro hp
    ext ⟨y, i⟩ x
    have hpt := congrFun (congrFun h ((y, m₀), r₀, Function.update κ₀ j (some (Sum.inr i))))
      ((x, m₀), r₀, κ₀)
    have hupd : Function.update (Function.update κ₀ j (some (Sum.inr i))) j none = κ₀ := by
      rw [Function.update_idem]
      exact Function.update_eq_self_iff.mpr rfl
    simpa [LC.slotOp_apply, hupd, Function.update_self, TC.Protocol.slotKraus, hp,
      TC.Protocol.boxKraus, TC.krausOf_apply] using hpt

/-- Linearity of `CoherentGadget.wrapIso` on `VA + c • dVA` and `0`. -/
theorem CoherentGadget.wrapIso_zero {D : ℕ} (G : CoherentGadget D) {L : Type} :
    G.wrapIso (0 : Matrix (Fin D × L) (Fin D) ℂ) = 0 := by
  ext ⟨y, l, a⟩ x
  have hk0 : TC.krausOf (0 : Matrix (Fin D × L) (Fin D) ℂ) l = 0 := by
    ext i j; simp [TC.krausOf_apply]
  simp [CoherentGadget.wrapIso, TC.stine_apply, CoherentGadget.wrapKraus, hk0]

theorem CoherentGadget.wrapIso_add_smul {D : ℕ} (G : CoherentGadget D) {L : Type}
    (V dV : Matrix (Fin D × L) (Fin D) ℂ) (c : ℂ) :
    G.wrapIso (V + c • dV) = G.wrapIso V + c • G.wrapIso dV := by
  ext ⟨y, l, a⟩ x
  have hk : TC.krausOf (V + c • dV) l = TC.krausOf V l + c • TC.krausOf dV l := by
    ext i j; simp [TC.krausOf_apply]
  have hwk : G.wrapKraus (TC.krausOf (V + c • dV)) (l, a) =
      G.wrapKraus (TC.krausOf V) (l, a) + c • G.wrapKraus (TC.krausOf dV) (l, a) := by
    simp only [CoherentGadget.wrapKraus, hk, Matrix.add_kronecker, Matrix.smul_kronecker,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp [CoherentGadget.wrapIso, TC.stine_apply, hwk]

/-- Generic derivative-intertwining lemma: if a constant matrix `W` intertwines `LC.final` for
all box pairs `(VA, VB)` under linear maps `fA, fB`, then `W` automatically intertwines
`LC.derivFinal`! -/
theorem derivFinal_intertwine_of_final {D : ℕ} {R LA₁ LB₁ LA₂ LB₂ : Type}
    [Fintype R] [DecidableEq R]
    [Fintype LA₁] [DecidableEq LA₁] [Fintype LB₁] [DecidableEq LB₁]
    [Fintype LA₂] [DecidableEq LA₂] [Fintype LB₂] [DecidableEq LB₂]
    (P₁ P₂ : Protocol D)
    (W : Matrix (LC.OmegaOut P₂ R LA₂ LB₂) (LC.OmegaOut P₁ R LA₁ LB₁) ℂ)
    (fA : Matrix (Fin D × LA₂) (Fin D) ℂ → Matrix (Fin D × LA₁) (Fin D) ℂ)
    (fB : Matrix (Fin D × LB₂) (Fin D) ℂ → Matrix (Fin D × LB₁) (Fin D) ℂ)
    (hfA : ∀ V dV (c : ℂ), fA (V + c • dV) = fA V + c • fA dV)
    (hfB : ∀ V dV (c : ℂ), fB (V + c • dV) = fB V + c • fB dV)
    (ψ : ControlTarget D × R → ℂ)
    (hfinal : ∀ VA VB, W *ᵥ LC.final P₁ (fA VA) (fB VB) ψ = LC.final P₂ VA VB ψ)
    (VA dVA : Matrix (Fin D × LA₂) (Fin D) ℂ) (VB dVB : Matrix (Fin D × LB₂) (Fin D) ℂ) :
    W *ᵥ LC.derivFinal P₁ (fA VA) (fB VB) (fA dVA) (fB dVB) ψ =
      LC.derivFinal P₂ VA VB dVA dVB ψ := by
  have hlin : ∀ (a b : ℂ), HasDerivAt (fun t : ℝ => a + (t : ℂ) * b) b 0 := fun a b => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * b) (1 * b) 0 := h1.mul_const b
    have h3 : HasDerivAt (fun t : ℝ => a + (t : ℂ) * b) (0 + 1 * b) 0 :=
      (hasDerivAt_const (0 : ℝ) a).fun_add h2
    simpa only [zero_add, one_mul] using h3
  let VA_t : ℝ → Matrix (Fin D × LA₂) (Fin D) ℂ := fun t => VA + (t : ℂ) • dVA
  let VB_t : ℝ → Matrix (Fin D × LB₂) (Fin D) ℂ := fun t => VB + (t : ℂ) • dVB
  have hVA2 : ∀ p y, HasDerivAt (fun t : ℝ => VA_t t p y) (dVA p y) 0 := fun p y => by
    simpa [VA_t] using hlin (VA p y) (dVA p y)
  have hVB2 : ∀ p y, HasDerivAt (fun t : ℝ => VB_t t p y) (dVB p y) 0 := fun p y => by
    simpa [VB_t] using hlin (VB p y) (dVB p y)
  have hVA1 : ∀ p y, HasDerivAt (fun t : ℝ => fA (VA_t t) p y) (fA dVA p y) 0 := fun p y => by
    have heq : (fun t : ℝ => fA (VA_t t) p y) = fun t : ℝ => fA VA p y + (t : ℂ) * fA dVA p y := by
      funext t
      have h := hfA VA dVA (t : ℂ)
      change fA (VA + (t : ℂ) • dVA) p y = _
      rw [h]; simp
    rw [heq]; exact hlin _ _
  have hVB1 : ∀ p y, HasDerivAt (fun t : ℝ => fB (VB_t t) p y) (fB dVB p y) 0 := fun p y => by
    have heq : (fun t : ℝ => fB (VB_t t) p y) = fun t : ℝ => fB VB p y + (t : ℂ) * fB dVB p y := by
      funext t
      have h := hfB VB dVB (t : ℂ)
      change fB (VB + (t : ℂ) • dVB) p y = _
      rw [h]; simp
    rw [heq]; exact hlin _ _
  have hVA0 : VA_t 0 = VA := by simp [VA_t]
  have hVB0 : VB_t 0 = VB := by simp [VB_t]
  funext ω'
  have hd2 : HasDerivAt (fun t : ℝ => LC.final P₂ (VA_t t) (VB_t t) ψ ω')
      (LC.derivFinal P₂ VA VB dVA dVB ψ ω') 0 := by
    have h := LC.hasDerivAt_final P₂ hVA2 hVB2 ψ ω'
    simpa [hVA0, hVB0] using h
  have hd1 : HasDerivAt (fun t : ℝ => (W *ᵥ LC.final P₁ (fA (VA_t t)) (fB (VB_t t)) ψ) ω')
      ((W *ᵥ LC.derivFinal P₁ (fA VA) (fB VB) (fA dVA) (fB dVB) ψ) ω') 0 := by
    have hcomp : ∀ ω, HasDerivAt (fun t : ℝ => LC.final P₁ (fA (VA_t t)) (fB (VB_t t)) ψ ω)
        (LC.derivFinal P₁ (fA VA) (fB VB) (fA dVA) (fB dVB) ψ ω) 0 := fun ω => by
      have h := LC.hasDerivAt_final P₁ hVA1 hVB1 ψ ω
      simpa [hVA0, hVB0] using h
    have hsum := HasDerivAt.fun_sum (u := Finset.univ)
      fun ω _ => (hcomp ω).const_mul (W ω' ω)
    simpa only [Matrix.mulVec, dotProduct] using hsum
  have heq_fn : (fun t : ℝ => (W *ᵥ LC.final P₁ (fA (VA_t t)) (fB (VB_t t)) ψ) ω') =
      fun t : ℝ => LC.final P₂ (VA_t t) (VB_t t) ψ ω' :=
    funext fun t => congrFun (hfinal (VA_t t) (VB_t t)) ω'
  rw [heq_fn] at hd1
  exact hd1.unique hd2

private theorem lift_sum {D : ℕ} (P : Protocol D) {R LA LB : Type} {ι : Type*}
    [DecidableEq R] [DecidableEq LA] [DecidableEq LB]
    (s : Finset ι) (f : ι → CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    LC.lift P (∑ i ∈ s, f i) = ∑ i ∈ s, LC.lift P (f i) := by
  ext ω₁ ω₂
  simp only [LC.lift_apply, Matrix.sum_apply]
  split_ifs <;> simp

private theorem L2_le_of_sum_normSq_le {Θ : Type*} [MeasurableSpace Θ]
    {μ : MeasureTheory.Measure Θ} {α β : Type*} [Fintype α] [Fintype β]
    {f : Θ → α → ℂ} {g : Θ → β → ℂ}
    (hg : MeasureTheory.Integrable (fun θ => ∑ b : β, ‖g θ b‖ ^ 2) μ)
    (hle : ∀ θ, ∑ a : α, ‖f θ a‖ ^ 2 ≤ ∑ b : β, ‖g θ b‖ ^ 2) :
    LC.L2 μ f ≤ LC.L2 μ g :=
  Real.sqrt_le_sqrt (MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hg
    (Filter.Eventually.of_forall hle))

/-- **Master Stinespring Pullback Theorem**: given `Ckt, P' : Protocol D` with identical `L` and
`pattern`, coherent gadgets `GA, GB`, a centered test instance `I'` on `P'`, and an isometry `W`
intertwining `final`, `derivFinal`, `lift`, and `outRefOp` (on `corr`, `gen`, `parityZ`), builds a
pulled-back `I : TC.CenteredTestInstance S Ckt` on `wrapFamily GA GB I'.fam` with:
- `I.mean = I'.mean`
- `I.normD ≤ I'.normD`
- `I.normM ≤ I'.normM`. -/
theorem pullback_centeredTestInstance_of_isometry {k D : ℕ} {S : TC.Sectors k D}
    (GA GB : CoherentGadget D) (Ckt P' : Protocol D) [Nonempty P'.Mem]
    (hL : P'.L = Ckt.L) (hpat : ∀ i : Fin Ckt.L, P'.pattern ⟨i.1, hL.symm ▸ i.2⟩ = Ckt.pattern i)
    (I' : TC.CenteredTestInstance S P')
    (W : Matrix (LC.OmegaOut P' (LC.Ref k) I'.fam.LA I'.fam.LB)
      (LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc)) ℂ)
    (hW_iso : Wᴴ * W = 1)
    (hW_final : ∀ θ,
      W *ᵥ LC.final Ckt (GA.wrapIso (I'.fam.VA θ)) (GB.wrapIso (I'.fam.VB θ))
        (LC.basisInput S I'.π) =
      LC.final P' (I'.fam.VA θ) (I'.fam.VB θ) (LC.basisInput S I'.π))
    (hW_deriv : ∀ α θ,
      W *ᵥ LC.derivFinal Ckt (GA.wrapIso (I'.fam.VA θ)) (GB.wrapIso (I'.fam.VB θ))
        (GA.wrapIso (I'.back.dVA α θ)) (GB.wrapIso (I'.back.dVB α θ)) (LC.basisInput S I'.π) =
      LC.derivFinal P' (I'.fam.VA θ) (I'.fam.VB θ)
        (I'.back.dVA α θ) (I'.back.dVB α θ) (LC.basisInput S I'.π))
    (hW_lift : ∀ α (t : Fin Ckt.L) θ,
      Wᴴ * LC.lift P' (I'.back.coeff α ⟨t.1, hL.symm ▸ t.2⟩ θ) * W =
      LC.lift Ckt (pullbackTest (AncA := GA.Anc) (AncB := GB.Anc)
        (hL ▸ I'.back.coeff α ⟨t.1, hL.symm ▸ t.2⟩ θ)))
    (hW_corr : ∀ θ,
      LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.corr θ) * W =
      W * LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.corr θ))
    (hW_gen : ∀ α,
      LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.gen α) * W =
      W * LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.gen α))
    (hW_parityZ :
      LC.outRefOp P' I'.fam.LA I'.fam.LB (LC.parityZ S) * W =
      W * LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (LC.parityZ S))
    (hideal : ∀ θ,
      (I'.back.corr θ * ((2⁻¹ : ℂ) • (1 - LC.parityX S)) * (I'.back.corr θ)ᴴ *
        LC.idealOut (GA.wrapIso_isometry (I'.fam.VA θ) (I'.fam.isoA θ))
          (GB.wrapIso_isometry (I'.fam.VB θ) (I'.fam.isoB θ))
          (LC.basisInput S I'.π)).trace = 0) :
    ∃ I : TC.CenteredTestInstance S Ckt,
      I.fam = CoherentGadget.wrapFamily GA GB I'.fam ∧
      I.mean = I'.mean ∧ I.normD ≤ I'.normD ∧ I.normM ≤ I'.normM := by
  letI : Nonempty (LC.Ref k) := ⟨(0, 0, 0)⟩
  let castCoeff (α : I'.𝒜) (t : Fin Ckt.L) (θ : I'.fam.Θ) :
      CMatrix (LC.Ref k × TC.Env Ckt.L (I'.fam.LA ⊕ I'.fam.LB)) :=
    hL ▸ I'.back.coeff α ⟨t.1, hL.symm ▸ t.2⟩ θ
  have hcast_herm : ∀ α t θ, (castCoeff α t θ).IsHermitian := fun α t θ => by
    cases Ckt; cases P'; dsimp only at hL; subst hL; exact I'.back.herm α t θ
  have hcast_supp : ∀ α (t : Fin Ckt.L) θ, LC.SuppLE (t : ℕ) (castCoeff α t θ) := fun α t θ => by
    cases Ckt; cases P'; dsimp only at hL; subst hL; exact I'.back.suppLE α t θ
  have hcast_core : ∀ α t θ,
      CenteredTestCore (Ckt.pattern t) (I'.fam.VA θ) (I'.fam.VB θ) t (castCoeff α t θ) := by
    intro α t θ
    have hpat' := hpat t
    cases Ckt; cases P'; dsimp only at hL hpat'; subst hL
    have hc := centeredTest_imp_core _ (I'.back.centered α t θ)
    dsimp only [castCoeff] at hc ⊢
    rw [Fin.eta] at hpat'
    rwa [hpat'] at hc
  have hcast_cont : ∀ α t, Continuous (castCoeff α t) := fun α t => by
    cases Ckt; cases P'; dsimp only at hL; subst hL; exact I'.back.continuous_coeff α t
  have hcast_refZ : ∀ α t θ,
      castCoeff α t θ * LC.refEnvZh' Ckt k I'.fam.LA I'.fam.LB =
        LC.refEnvZh' Ckt k I'.fam.LA I'.fam.LB * castCoeff α t θ := fun α t θ => by
    cases Ckt; cases P'; dsimp only at hL; subst hL; exact I'.back.comm_refZ α t θ
  have hcast_refX : ∀ α t θ,
      castCoeff α t θ * LC.refEnvXh' Ckt k I'.fam.LA I'.fam.LB =
        LC.refEnvXh' Ckt k I'.fam.LA I'.fam.LB * castCoeff α t θ := fun α t θ => by
    cases Ckt; cases P'; dsimp only at hL; subst hL; exact I'.back.comm_refX α t θ
  have hcast_outOnly : ∀ α t θ, Ckt.pattern t = LC.retBox I'.π → castCoeff α t θ = 0 := by
    intro α t θ ht
    have hpat' := hpat t
    cases Ckt; cases P'; dsimp only at hL; subst hL
    exact I'.back.outOnly α t θ (hpat'.trans ht)
  have hcast_inv : ∀ α t z θ, castCoeff α t (I'.back.flow α z θ) = castCoeff α t θ := by
    intro α t z θ
    cases Ckt; cases P'; dsimp only at hL; subst hL; exact I'.back.invariant α t z θ
  let backCkt : LC.BackwardData S Ckt I'.π (CoherentGadget.wrapFamily GA GB I'.fam) I'.𝒜 := {
    flow := I'.back.flow
    flow_mp := I'.back.flow_mp
    flow_zero := I'.back.flow_zero
    flow_add := I'.back.flow_add
    continuous_flow := I'.back.continuous_flow
    dVA := fun α θ => GA.wrapIso (I'.back.dVA α θ)
    dVB := fun α θ => GB.wrapIso (I'.back.dVB α θ)
    hasDerivAt_VA := fun α θ => GA.wrapIso_hasDerivAt (I'.back.hasDerivAt_VA α θ)
    hasDerivAt_VB := fun α θ => GB.wrapIso_hasDerivAt (I'.back.hasDerivAt_VB α θ)
    continuous_dVA := fun α => GA.continuous_wrapIso (I'.back.continuous_dVA α)
    continuous_dVB := fun α => GB.continuous_wrapIso (I'.back.continuous_dVB α)
    deriv_retOnly := fun α i θ hi => by
      have hi' : P'.pattern ⟨i.1, hL.symm ▸ i.2⟩ ≠ LC.retBox I'.π := (hpat i).symm ▸ hi
      have h0 := slotOp_eq_zero_imp_box_eq_zero P' (I'.back.deriv_retOnly α ⟨i.1, hL.symm ▸ i.2⟩ θ hi')
      ext ω' ω
      simp only [LC.slotOp_apply, Matrix.zero_apply, TC.Protocol.slotKraus]
      split_ifs
      · cases hω : ω'.2.2 i with
        | none => rfl
        | some l =>
          simp only [Option.elim_some]
          cases hp : Ckt.pattern i
          · have hdA : I'.back.dVA α θ = 0 := h0.1 ((hpat i).trans hp)
            cases l with
            | inl la => simp [TC.Protocol.boxKraus, hdA, GA.wrapIso_zero, TC.krausOf_apply]; rfl
            | inr lb => simp [TC.Protocol.boxKraus]
          · have hdB : I'.back.dVB α θ = 0 := h0.2 ((hpat i).trans hp)
            cases l with
            | inl la => simp [TC.Protocol.boxKraus]
            | inr lb => simp [TC.Protocol.boxKraus, hdB, GB.wrapIso_zero, TC.krausOf_apply]; rfl
      · rfl
    deriv_centered := fun α i θ hi => by
      have hi' : P'.pattern ⟨i.1, hL.symm ▸ i.2⟩ = LC.retBox I'.π := (hpat i).trans hi
      have h0 := slotOp_adj_mul_slotOp_eq_zero_iff P'
        (I'.back.deriv_centered α ⟨i.1, hL.symm ▸ i.2⟩ θ hi')
      exact centeredIns_of_adj_mul_eq_zero Ckt
        (fun hp => GA.wrapIso_conjTranspose_mul_eq_zero (I'.fam.VA θ) (I'.back.dVA α θ)
          (h0.1 ((hpat i).trans hp)))
        (fun hp => GB.wrapIso_conjTranspose_mul_eq_zero (I'.fam.VB θ) (I'.back.dVB α θ)
          (h0.2 ((hpat i).trans hp)))
    corr := I'.back.corr
    corr_unitary := I'.back.corr_unitary
    continuous_corr := I'.back.continuous_corr
    corr_outOnly := I'.back.corr_outOnly
    gen := I'.back.gen
    gen_isHermitian := I'.back.gen_isHermitian
    gen_comm_Zh := I'.back.gen_comm_Zh
    gen_outOnly := I'.back.gen_outOnly
    hasDerivAt_corr := I'.back.hasDerivAt_corr
    ideal_parity := hideal
    coeff := fun α t θ => pullbackTest (AncA := GA.Anc) (AncB := GB.Anc) (castCoeff α t θ)
    herm := fun α t θ => pullbackTest_isHermitian (hcast_herm α t θ)
    suppLE := fun α t θ => pullbackTest_suppLE (hcast_supp α t θ)
    centered := fun α t θ => core_imp_centeredTest Ckt ((hcast_core α t θ).pullback GA GB)
    outOnly := fun α t θ ht => by rw [hcast_outOnly α t θ ht]; exact pullbackTest_zero
    invariant := fun α t z θ => by rw [hcast_inv α t z θ]
    continuous_coeff := fun α t => continuous_pullbackTest (hcast_cont α t)
    comm_refZ := fun α t θ => pullbackTest_comm_refEnvZh' Ckt (hcast_refZ α t θ)
    comm_refX := fun α t θ => pullbackTest_comm_refEnvXh' Ckt (hcast_refX α t θ)
  }
  let I : TC.CenteredTestInstance S Ckt := {
    π := I'.π
    fam := CoherentGadget.wrapFamily GA GB I'.fam
    𝒜 := I'.𝒜
    back := backCkt
  }
  have hBcoeff_lift : ∀ α θ,
      Wᴴ * LC.lift P' (I'.back.Bcoeff α θ) * W =
        (LC.lift Ckt (backCkt.Bcoeff α θ) :
          CMatrix (LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc))) := by
    intro α θ
    have hsum_cast : LC.lift P' (I'.back.Bcoeff α θ) =
        ∑ t : Fin Ckt.L, LC.lift P' (I'.back.coeff α ⟨t.1, hL.symm ▸ t.2⟩ θ) := by
      unfold LC.BackwardData.Bcoeff
      have hfin : ∑ t : Fin P'.L, I'.back.coeff α t θ =
          ∑ t : Fin Ckt.L, I'.back.coeff α ⟨t.1, hL.symm ▸ t.2⟩ θ := by
        cases Ckt; cases P'; dsimp only at hL; subst hL; rfl
      rw [hfin, lift_sum]
    rw [hsum_cast, Matrix.mul_sum, Matrix.sum_mul]
    simp_rw [hW_lift]
    change ∑ t : Fin Ckt.L, LC.lift Ckt (backCkt.coeff α t θ) = _
    rw [← lift_sum]
    rfl
  have hW_w : ∀ θ,
      W *ᵥ (backCkt.w θ : LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) → ℂ) =
        I'.back.w θ := by
    intro θ
    have hC_unit_P' := LC.LCErrorTestsAux.outRefOp_mem_unitaryGroup P'
      (LA := I'.fam.LA) (LB := I'.fam.LB) (I'.back.corr_unitary θ)
    have hC_unit_Ckt := LC.LCErrorTestsAux.outRefOp_mem_unitaryGroup Ckt
      (LA := I'.fam.LA × GA.Anc) (LB := I'.fam.LB × GB.Anc) (I'.back.corr_unitary θ)
    have hC_P' : (LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.corr θ))ᴴ *
        LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.corr θ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hC_unit_P'
    have hC_Ckt : LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.corr θ) *
        (LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.corr θ))ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hC_unit_Ckt
    have hcorr_adj :
        (LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.corr θ))ᴴ * W =
        W * (LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.corr θ))ᴴ := by
      calc (LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.corr θ))ᴴ * W
          = (LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.corr θ))ᴴ * W * 1 := (Matrix.mul_one _).symm
        _ = (LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.corr θ))ᴴ *
              (W * LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.corr θ)) *
              (LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.corr θ))ᴴ := by
            rw [← hC_Ckt]; simp only [Matrix.mul_assoc]
        _ = ((LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.corr θ))ᴴ *
              LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.corr θ)) * W *
              (LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.corr θ))ᴴ := by
            rw [← hW_corr θ]; simp only [Matrix.mul_assoc]
        _ = W * (LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.corr θ))ᴴ := by
            rw [hC_P', Matrix.one_mul]
    change W *ᵥ ((LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.corr θ))ᴴ *ᵥ
      LC.final Ckt (GA.wrapIso (I'.fam.VA θ)) (GB.wrapIso (I'.fam.VB θ)) (LC.basisInput S I'.π)) = _
    rw [Matrix.mulVec_mulVec, ← hcorr_adj, ← Matrix.mulVec_mulVec, hW_final θ]
    rfl
  have hW_Dv : ∀ θ,
      (backCkt.Dv θ : LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) → ℂ) =
        Wᴴ *ᵥ I'.back.Dv θ := by
    intro θ
    change ∑ α, (LC.lift Ckt (backCkt.Bcoeff α θ) :
          CMatrix (LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc))) *ᵥ
        LC.derivFinal Ckt (GA.wrapIso (I'.fam.VA θ)) (GB.wrapIso (I'.fam.VB θ))
          (GA.wrapIso (I'.back.dVA α θ)) (GB.wrapIso (I'.back.dVB α θ)) (LC.basisInput S I'.π) =
      Wᴴ *ᵥ ∑ α, LC.lift P' (I'.back.Bcoeff α θ) *ᵥ
        LC.derivFinal P' (I'.fam.VA θ) (I'.fam.VB θ)
          (I'.back.dVA α θ) (I'.back.dVB α θ) (LC.basisInput S I'.π)
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← hBcoeff_lift α θ]
    calc (Wᴴ * LC.lift P' (I'.back.Bcoeff α θ) * W) *ᵥ _
        = (Wᴴ * LC.lift P' (I'.back.Bcoeff α θ)) *ᵥ (W *ᵥ _) :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = (Wᴴ * LC.lift P' (I'.back.Bcoeff α θ)) *ᵥ _ := by rw [hW_deriv α θ]
      _ = Wᴴ *ᵥ (LC.lift P' (I'.back.Bcoeff α θ) *ᵥ _) :=
            (Matrix.mulVec_mulVec _ _ _).symm
  have hW_Mtest : ∀ θ,
      (backCkt.Mtest θ :
        CMatrix (LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc))) =
        Wᴴ * I'.back.Mtest θ * W := by
    intro θ
    change ∑ α, LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.gen α) *
        (LC.lift Ckt (backCkt.Bcoeff α θ) :
          CMatrix (LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc))) =
      Wᴴ * (∑ α, LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.gen α) *
        LC.lift P' (I'.back.Bcoeff α θ)) * W
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hgen_adj :
        Wᴴ * LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.gen α) =
        LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.gen α) * Wᴴ := by
      have h := congrArg Matrix.conjTranspose (hW_gen α)
      simp only [Matrix.conjTranspose_mul, LC.outRefOp_conjTranspose,
        (I'.back.gen_isHermitian α).eq] at h
      exact h
    rw [← hBcoeff_lift α θ]
    calc LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.gen α) *
            (Wᴴ * LC.lift P' (I'.back.Bcoeff α θ) * W)
        = (LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (I'.back.gen α) * Wᴴ) *
            LC.lift P' (I'.back.Bcoeff α θ) * W := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * (LC.outRefOp P' I'.fam.LA I'.fam.LB (I'.back.gen α) *
            LC.lift P' (I'.back.Bcoeff α θ)) * W := by
          rw [← hgen_adj]; simp only [Matrix.mul_assoc]
  have hW_Mw : ∀ θ,
      (backCkt.Mtest θ :
          CMatrix (LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc))) *ᵥ
        (backCkt.w θ :
          LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) → ℂ) =
      Wᴴ *ᵥ (I'.back.Mtest θ *ᵥ I'.back.w θ) := by
    intro θ
    rw [hW_Mtest θ]
    calc (Wᴴ * I'.back.Mtest θ * W) *ᵥ (backCkt.w θ : _)
        = (Wᴴ * I'.back.Mtest θ) *ᵥ (W *ᵥ (backCkt.w θ : _)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (Wᴴ * I'.back.Mtest θ) *ᵥ I'.back.w θ := by rw [hW_w θ]
      _ = Wᴴ *ᵥ (I'.back.Mtest θ *ᵥ I'.back.w θ) := (Matrix.mulVec_mulVec _ _ _).symm
  refine ⟨I, rfl, ?_, ?_, ?_⟩
  · -- `I.mean = I'.mean`
    unfold TC.CenteredTestInstance.mean
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    have hpar_adj :
        Wᴴ * LC.outRefOp P' I'.fam.LA I'.fam.LB (LC.parityZ S) =
        LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (LC.parityZ S) * Wᴴ := by
      have h := congrArg Matrix.conjTranspose hW_parityZ
      simp only [Matrix.conjTranspose_mul, LC.outRefOp_conjTranspose,
        (LC.parityZ_isHermitian S).eq] at h
      exact h
    let wC : LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) → ℂ := backCkt.w θ
    let MC : CMatrix (LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc)) :=
      backCkt.Mtest θ
    have hMCw : MC *ᵥ wC = Wᴴ *ᵥ (I'.back.Mtest θ *ᵥ I'.back.w θ) := hW_Mw θ
    have hWw : W *ᵥ wC = I'.back.w θ := hW_w θ
    have hdot :
        star wC ⬝ᵥ
          ((LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (LC.parityZ S) * MC) *ᵥ wC) =
        star (I'.back.w θ) ⬝ᵥ
          ((LC.outRefOp P' I'.fam.LA I'.fam.LB (LC.parityZ S) *
            I'.back.Mtest θ) *ᵥ I'.back.w θ) := by
      calc star wC ⬝ᵥ
              ((LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (LC.parityZ S) * MC) *ᵥ wC)
          = star wC ⬝ᵥ
              (LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (LC.parityZ S) *ᵥ
                (MC *ᵥ wC)) := by
              rw [← Matrix.mulVec_mulVec]
        _ = star wC ⬝ᵥ
              (LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (LC.parityZ S) *ᵥ
                (Wᴴ *ᵥ (I'.back.Mtest θ *ᵥ I'.back.w θ))) := by
              rw [hMCw]
        _ = star wC ⬝ᵥ
              ((LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) (LC.parityZ S) * Wᴴ) *ᵥ
                (I'.back.Mtest θ *ᵥ I'.back.w θ)) := by
              rw [Matrix.mulVec_mulVec]
        _ = star wC ⬝ᵥ
              ((Wᴴ * LC.outRefOp P' I'.fam.LA I'.fam.LB (LC.parityZ S)) *ᵥ
                (I'.back.Mtest θ *ᵥ I'.back.w θ)) := by
              rw [← hpar_adj]
        _ = star wC ⬝ᵥ
              (Wᴴ *ᵥ (LC.outRefOp P' I'.fam.LA I'.fam.LB (LC.parityZ S) *ᵥ
                (I'.back.Mtest θ *ᵥ I'.back.w θ))) := by
              rw [← Matrix.mulVec_mulVec]
        _ = star (W *ᵥ wC) ⬝ᵥ
              ((LC.outRefOp P' I'.fam.LA I'.fam.LB (LC.parityZ S) * I'.back.Mtest θ) *ᵥ
                I'.back.w θ) := by
              rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = star (I'.back.w θ) ⬝ᵥ
              ((LC.outRefOp P' I'.fam.LA I'.fam.LB (LC.parityZ S) * I'.back.Mtest θ) *ᵥ
                I'.back.w θ) := by rw [hWw]
    exact congrArg Complex.re hdot
  · -- `I.normD ≤ I'.normD`
    unfold TC.CenteredTestInstance.normD
    refine L2_le_of_sum_normSq_le ?_ (fun θ => ?_)
    · have hc : Continuous fun θ => ∑ ω', ‖(I'.back.Dv θ) ω'‖ ^ 2 :=
        continuous_finsetSum _ fun ω' _ =>
          ((continuous_apply ω').comp I'.back.toResponseSetting.continuous_Dv).norm.pow 2
      exact LC.integrable_compact_of_continuous I'.fam.μ hc
    · change ∑ ω : LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc),
          ‖(backCkt.Dv θ : _) ω‖ ^ 2 ≤ ∑ ω', ‖(I'.back.Dv θ) ω'‖ ^ 2
      rw [hW_Dv θ]
      exact sum_normSq_adj_mulVec_le_of_isometry W hW_iso (I'.back.Dv θ)
  · -- `I.normM ≤ I'.normM`
    unfold TC.CenteredTestInstance.normM
    refine L2_le_of_sum_normSq_le ?_ (fun θ => ?_)
    · have hc : Continuous fun θ => ∑ ω', ‖(I'.back.Mtest θ *ᵥ I'.back.w θ) ω'‖ ^ 2 :=
        continuous_finsetSum _ fun ω' _ =>
          ((continuous_apply ω').comp
            (I'.back.toResponseSetting.continuous_Mtest.matrix_mulVec
              I'.back.toResponseSetting.continuous_w)).norm.pow 2
      exact LC.integrable_compact_of_continuous I'.fam.μ hc
    · change ∑ ω : LC.OmegaOut Ckt (LC.Ref k) (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc),
          ‖((backCkt.Mtest θ : _) *ᵥ (backCkt.w θ : _)) ω‖ ^ 2 ≤
          ∑ ω', ‖(I'.back.Mtest θ *ᵥ I'.back.w θ) ω'‖ ^ 2
      rw [hW_Mw θ]
      exact sum_normSq_adj_mulVec_le_of_isometry W hW_iso (I'.back.Mtest θ *ᵥ I'.back.w θ)

/-! ### 4.2: Concrete output isometries `wrapIsoMat`, `bypassIsoMat`, `recoverIsoMat` -/

/-- Coordinate embedding `OmegaOut Ckt (LA × GA.Anc) (LB × GB.Anc) ↪ OmegaOut (wrapProtocol GA GB Ckt) LA LB`. -/
def wrapOutMap {D : ℕ} (GA GB : CoherentGadget D) (Ckt : Protocol D)
    {R LA LB : Type}
    (ω : LC.OmegaOut Ckt R (LA × GA.Anc) (LB × GB.Anc)) :
    LC.OmegaOut (wrapProtocol GA GB Ckt) R LA LB :=
  ((ω.1.1, (ω.1.2, (⟨Ckt.L, Nat.lt_succ_self Ckt.L⟩, none,
    fun s => (ancEnv ω.2.2 s).map Sum.inl))),
   ω.2.1, projEnv ω.2.2)

theorem wrapOutMap_injective {D : ℕ} (GA GB : CoherentGadget D) (Ckt : Protocol D)
    {R LA LB : Type} :
    Function.Injective (wrapOutMap GA GB Ckt (R := R) (LA := LA) (LB := LB)) := by
  intro ⟨⟨o₁, j₁⟩, r₁, κ₁⟩ ⟨⟨o₂, j₂⟩, r₂, κ₂⟩ h
  have ho : o₁ = o₂ := congrArg (fun x => x.1.1) h
  have hj : j₁ = j₂ := congrArg (fun x => x.1.2.1) h
  have hanc : (fun s => (ancEnv κ₁ s).map (Sum.inl : GA.Anc ⊕ GB.Anc → WrapAnc GA GB)) =
      (fun s => (ancEnv κ₂ s).map (Sum.inl : GA.Anc ⊕ GB.Anc → WrapAnc GA GB)) :=
    congrArg (fun x => x.1.2.2.2.2) h
  have hr : r₁ = r₂ := congrArg (fun x => x.2.1) h
  have hproj : projEnv κ₁ = projEnv κ₂ := congrArg (fun x => x.2.2) h
  subst ho; subst hj; subst hr
  congr 1
  congr 1
  funext s
  have hp := congrFun hproj s
  have ha := congrFun hanc s
  cases h₁ : κ₁ s with
  | none =>
    cases h₂ : κ₂ s with
    | none => rfl
    | some l₂ => simp [projEnv, h₁, h₂] at hp
  | some l₁ =>
    cases h₂ : κ₂ s with
    | none => simp [projEnv, h₁, h₂] at hp
    | some l₂ =>
      cases l₁ with
      | inl ia₁ =>
        cases l₂ with
        | inl ia₂ =>
          simp [projEnv, projLab, h₁, h₂] at hp
          simp [ancEnv, ancLab, h₁, h₂] at ha
          exact congrArg (some ∘ Sum.inl) (Prod.ext hp ha)
        | inr jb₂ => simp [projEnv, projLab, h₁, h₂] at hp
      | inr jb₁ =>
        cases l₂ with
        | inl ia₂ => simp [projEnv, projLab, h₁, h₂] at hp
        | inr jb₂ =>
          simp [projEnv, projLab, h₁, h₂] at hp
          simp [ancEnv, ancLab, h₁, h₂] at ha
          exact congrArg (some ∘ Sum.inr) (Prod.ext hp ha)

/-- The output isometry `W_wrap` intertwining `Ckt` (with wrapped boxes) and `wrapProtocol GA GB Ckt`. -/
def wrapIsoMat {D : ℕ} (GA GB : CoherentGadget D) (Ckt : Protocol D)
    {R LA LB : Type} [DecidableEq R] [DecidableEq LA] [DecidableEq LB] :
    Matrix (LC.OmegaOut (wrapProtocol GA GB Ckt) R LA LB)
      (LC.OmegaOut Ckt R (LA × GA.Anc) (LB × GB.Anc)) ℂ :=
  letI : DecidableEq (LC.OmegaOut (wrapProtocol GA GB Ckt) R LA LB) := Classical.decEq _
  Matrix.of fun ω' ω => if ω' = wrapOutMap GA GB Ckt ω then 1 else 0

theorem wrapIsoMat_iso {D : ℕ} (GA GB : CoherentGadget D) (Ckt : Protocol D)
    {R LA LB : Type} [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] :
    (wrapIsoMat GA GB Ckt (R := R) (LA := LA) (LB := LB))ᴴ *
      wrapIsoMat GA GB Ckt (R := R) (LA := LA) (LB := LB) = 1 := by
  ext ω₁ ω₂
  rw [Matrix.mul_apply, Finset.sum_eq_single (wrapOutMap GA GB Ckt ω₁)]
  · simp only [wrapIsoMat, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      ↓reduceIte, star_one, one_mul]
    by_cases h : ω₁ = ω₂
    · subst h; simp
    · have hne : wrapOutMap GA GB Ckt ω₁ ≠ wrapOutMap GA GB Ckt ω₂ :=
        fun heq => h (wrapOutMap_injective GA GB Ckt heq)
      simp [h, hne]
  · intro ω' _ hω'
    simp [wrapIsoMat, hω']
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem wrapIsoMat_final {D : ℕ} (GA GB : CoherentGadget D) (Ckt : Protocol D)
    {R LA LB : Type} [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    (ψ : ControlTarget D × R → ℂ) :
    wrapIsoMat GA GB Ckt *ᵥ LC.final Ckt (GA.wrapIso VA) (GB.wrapIso VB) ψ =
      LC.final (wrapProtocol GA GB Ckt) VA VB ψ := by
  letI : DecidableEq (LC.OmegaOut (wrapProtocol GA GB Ckt) R LA LB) := Classical.decEq _
  funext ⟨⟨o, j, c, st, ab⟩, r, κ⟩
  by_cases hfill : ∀ s : Fin Ckt.L, (κ s).isSome
  · let e : Fin Ckt.L → LA ⊕ LB := fun s => (κ s).get (hfill s)
    have hκ : κ = fun s => some (e s) := by
      funext s; exact (Option.some_get (hfill s)).symm
    rw [hκ]
    refine Eq.trans ?_ (LC.final_apply_some (wrapProtocol GA GB Ckt) VA VB ψ e o (j, (c, st, ab)) r).symm
    rw [wrapProtocol_kraus GA GB Ckt (TC.krausOf VA) (TC.krausOf VB) e j c st ab]
    simp only [Matrix.mulVec, dotProduct, wrapIsoMat, Matrix.of_apply]
    by_cases hc : c = ⟨Ckt.L, Nat.lt_succ_self Ckt.L⟩
    · subst hc
      by_cases hst : st = none
      · subst hst
        simp only [↓reduceIte]
        by_cases hprev : ∃ prev : Fin Ckt.L → WrapAnc GA GB,
            ab = prefixAnc GA GB Ckt.L Ckt.L prev
        · rcases hprev with ⟨prev, rfl⟩
          have hsum_prev :
              (∑ prev' : Fin Ckt.L → WrapAnc GA GB,
                if prefixAnc GA GB Ckt.L Ckt.L prev = prefixAnc GA GB Ckt.L Ckt.L prev' then
                  TC.krausOf Ckt.post j * wrapHistOp GA GB Ckt (TC.krausOf VA) (TC.krausOf VB) e Ckt.L prev'
                else 0) =
              TC.krausOf Ckt.post j * wrapHistOp GA GB Ckt (TC.krausOf VA) (TC.krausOf VB) e Ckt.L prev := by
            rw [Finset.sum_eq_single prev]
            · simp
            · intro prev' _ hne
              have : prefixAnc GA GB Ckt.L Ckt.L prev ≠ prefixAnc GA GB Ckt.L Ckt.L prev' :=
                fun heq => hne ((prefixAnc_injective GA GB le_rfl heq).symm)
              simp [this]
            · intro hm; exact absurd (Finset.mem_univ prev) hm
          rw [hsum_prev]
          -- Check whether `(e, prev)` is valid (matches `Ckt.pattern`)
          by_cases hmatch : ∀ s : Fin Ckt.L,
              (Ckt.pattern s = false ∧ (∃ i, e s = Sum.inl i) ∧ (∃ aA, prev s = Sum.inl (Sum.inl aA))) ∨
              (Ckt.pattern s = true ∧ (∃ j', e s = Sum.inr j') ∧ (∃ aB, prev s = Sum.inl (Sum.inr aB)))
          · have hex : ∀ s : Fin Ckt.L, ∃ x : (LA × GA.Anc) ⊕ (LB × GB.Anc),
                Sum.map Prod.fst Prod.fst x = e s ∧
                (match x with | Sum.inl (_, aA) => Sum.inl (Sum.inl aA)
                              | Sum.inr (_, aB) => Sum.inl (Sum.inr aB)) = prev s := by
              intro s
              rcases hmatch s with ⟨_, ⟨i, hi⟩, ⟨aA, haA⟩⟩ | ⟨_, ⟨j', hj'⟩, ⟨aB, haB⟩⟩
              · exact ⟨Sum.inl (i, aA), hi.symm, haA.symm⟩
              · exact ⟨Sum.inr (j', aB), hj'.symm, haB.symm⟩
            let e' : Fin Ckt.L → (LA × GA.Anc) ⊕ (LB × GB.Anc) := fun s => Classical.choose (hex s)
            have he'_proj : projWrapEnv GA GB e' = e :=
              funext fun s => (Classical.choose_spec (hex s)).1
            have he'_anc : ancWrapEnv GA GB e' = prev :=
              funext fun s => (Classical.choose_spec (hex s)).2
            have hω_map : wrapOutMap GA GB Ckt (((o, j), r, fun s => some (e' s)) :
                LC.OmegaOut Ckt R (LA × GA.Anc) (LB × GB.Anc)) =
                ((o, j, ⟨Ckt.L, Nat.lt_succ_self Ckt.L⟩, none,
                  prefixAnc GA GB Ckt.L Ckt.L prev), r, fun s => some (e s)) := by
              refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))))
                (Prod.ext rfl ?_)
              · funext s
                simp only [wrapOutMap, prefixAnc, s.2, ↓reduceDIte, ← he'_anc, ancWrapEnv, ancEnv]
                cases e' s <;> rfl
              · funext s
                simp only [wrapOutMap, projEnv, ← he'_proj, projWrapEnv]
                cases e' s <;> rfl
            rw [Finset.sum_eq_single (((o, j), r, fun s => some (e' s)) :
                LC.OmegaOut Ckt R (LA × GA.Anc) (LB × GB.Anc))]
            · split_ifs with h
              swap
              · exact absurd hω_map.symm h
              rw [one_mul, LC.final_apply_some Ckt (GA.wrapIso VA) (GB.wrapIso VB) ψ e' o j r]
              have hhist := wrapHistOp_eq_prefixOp GA GB Ckt (TC.krausOf VA) (TC.krausOf VB) e' Ckt.L le_rfl
              have hfun : (fun s : Fin Ckt.L => ancWrapEnv GA GB e' ⟨s.1, lt_of_lt_of_le s.2 le_rfl⟩) =
                  prev := by
                funext s; exact congrFun he'_anc s
              rw [he'_proj, hfun] at hhist
              refine Finset.sum_congr rfl fun inp _ => ?_
              congr 1
              have hkraus : Ckt.kraus (TC.krausOf (GA.wrapIso VA)) (TC.krausOf (GB.wrapIso VB)) (e', j) =
                  TC.krausOf Ckt.post j * wrapHistOp GA GB Ckt (TC.krausOf VA) (TC.krausOf VB) e Ckt.L prev := by
                have hA : TC.krausOf (GA.wrapIso VA) = GA.wrapKraus (TC.krausOf VA) := GA.krausOf_wrapIso VA
                have hB : TC.krausOf (GB.wrapIso VB) = GB.wrapKraus (TC.krausOf VB) := GB.krausOf_wrapIso VB
                rw [hA, hB, hhist, TC.Protocol.kraus, TC.Protocol.pathOp, Matrix.mul_assoc]
              rw [hkraus]
            · intro ω _ hω
              split_ifs with heq
              · exact absurd (wrapOutMap_injective GA GB Ckt (heq.symm.trans hω_map.symm)) hω
              · exact zero_mul _
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · -- Unmatched `(e, prev)`: both sides are `0`!
            have hhist0 : wrapHistOp GA GB Ckt (TC.krausOf VA) (TC.krausOf VB) e Ckt.L prev = 0 := by
              push Not at hmatch
              rcases hmatch with ⟨s, hs1, hs2⟩
              have hstep0 : wrapStepMatch GA GB (TC.krausOf VA) (TC.krausOf VB)
                  (Ckt.pattern s) (e s) (prev s) = 0 := by
                cases hp : Ckt.pattern s <;> cases he : e s <;> cases ha : prev s
                · rename_i aAB; cases aAB with
                  | inl aA => exfalso; exact hs1 hp ⟨_, he⟩ aA ha
                  | inr aB => rfl
                · rfl
                · rfl
                · rfl
                · rfl
                · rfl
                · rename_i aAB; cases aAB with
                  | inl aA => rfl
                  | inr aB => exfalso; exact hs2 hp ⟨_, he⟩ aB ha
                · rfl
              have hgen : ∀ (t : ℕ) (ht : t ≤ Ckt.L), s.1 < t →
                  wrapHistOp GA GB Ckt (TC.krausOf VA) (TC.krausOf VB) e t
                    (fun u : Fin t => prev ⟨u.1, lt_of_lt_of_le u.2 ht⟩) = 0 := by
                intro t
                induction t with
                | zero => intro _ hlt; omega
                | succ t ih =>
                  intro ht hlt
                  have htL : t < Ckt.L := Nat.lt_of_succ_le ht
                  simp only [wrapHistOp, dif_pos htL]
                  by_cases heq : s.1 = t
                  · have hs_eq : s = ⟨t, htL⟩ := Fin.ext heq
                    subst hs_eq; simp [hstep0]
                  · have hinit : Fin.init (fun u : Fin (t + 1) => prev ⟨u.1, lt_of_lt_of_le u.2 ht⟩) =
                        fun u : Fin t => prev ⟨u.1, lt_of_lt_of_le u.2 htL.le⟩ := funext fun _ => rfl
                    rw [hinit, ih htL.le (by omega), Matrix.mul_zero]
              have hfull := hgen Ckt.L le_rfl s.2
              have hfun : (fun u : Fin Ckt.L => prev ⟨u.1, lt_of_lt_of_le u.2 le_rfl⟩) = prev :=
                funext fun _ => rfl
              rwa [hfun] at hfull
            simp only [hhist0, Matrix.mul_zero, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
            refine Finset.sum_eq_zero fun ω _ => ?_
            split_ifs with heq
            · -- `ω` maps to `(e, prev)`, so `ω.2.2` is filled by `e'` with `projWrapEnv e' = e`, `ancWrapEnv e' = prev`, contradicting `hmatch` (so `Ckt.kraus = 0`)
              rcases ω with ⟨⟨o', j'⟩, r', κ'⟩
              have ho : o = o' := congrArg (fun x => x.1.1) heq
              have hj : j = j' := congrArg (fun x => x.1.2.1) heq
              have hanc : prefixAnc GA GB Ckt.L Ckt.L prev =
                  (fun s => (ancEnv κ' s).map (Sum.inl : GA.Anc ⊕ GB.Anc → WrapAnc GA GB)) :=
                congrArg (fun x => x.1.2.2.2.2) heq
              have hr : r = r' := congrArg (fun x => x.2.1) heq
              have hproj : (fun s => some (e s)) = projEnv κ' := congrArg (fun x => x.2.2) heq
              subst ho; subst hj; subst hr
              have hfill' : ∀ s : Fin Ckt.L, (κ' s).isSome := fun s => by
                have := congrFun hproj s
                cases hκ' : κ' s <;> simp [projEnv, hκ'] at this ⊢
              let e' : Fin Ckt.L → (LA × GA.Anc) ⊕ (LB × GB.Anc) := fun s => (κ' s).get (hfill' s)
              have hκ'_eq : κ' = fun s => some (e' s) := funext fun s => (Option.some_get (hfill' s)).symm
              rw [hκ'_eq, one_mul, LC.final_apply_some Ckt (GA.wrapIso VA) (GB.wrapIso VB) ψ e' o j r]
              have hA : TC.krausOf (GA.wrapIso VA) = GA.wrapKraus (TC.krausOf VA) := GA.krausOf_wrapIso VA
              have hB : TC.krausOf (GB.wrapIso VB) = GB.wrapKraus (TC.krausOf VB) := GB.krausOf_wrapIso VB
              have hproj' : projWrapEnv GA GB e' = e := funext fun s => by
                have := congrFun hproj s
                rw [hκ'_eq] at this
                cases he' : e' s <;> simp [projEnv, projLab, projWrapEnv, he'] at this ⊢ <;> exact this.symm
              have hanc' : ancWrapEnv GA GB e' = prev := funext fun s => by
                have := congrFun hanc s
                rw [hκ'_eq] at this
                simp only [prefixAnc, s.2, ↓reduceDIte] at this
                cases he' : e' s <;> simp [ancEnv, ancLab, ancWrapEnv, he'] at this ⊢ <;> exact this.symm
              have hhist := wrapHistOp_eq_prefixOp GA GB Ckt (TC.krausOf VA) (TC.krausOf VB) e' Ckt.L le_rfl
              have hfun : (fun s : Fin Ckt.L => ancWrapEnv GA GB e' ⟨s.1, lt_of_lt_of_le s.2 le_rfl⟩) =
                  prev := funext fun s => congrFun hanc' s
              rw [hproj', hfun, hhist0] at hhist
              have hkr0 : Ckt.kraus (TC.krausOf (GA.wrapIso VA)) (TC.krausOf (GB.wrapIso VB)) (e', j) = 0 := by
                rw [hA, hB, TC.Protocol.kraus, TC.Protocol.pathOp, Matrix.mul_assoc, ← hhist,
                  Matrix.mul_zero]
              simp [hkr0]
            · simp
        · -- `ab` is not of form `prefixAnc prev`: both sides `0`
          push Not at hprev
          have hsum0 : (∑ prev' : Fin Ckt.L → WrapAnc GA GB,
              if ab = prefixAnc GA GB Ckt.L Ckt.L prev' then
                TC.krausOf Ckt.post j * wrapHistOp GA GB Ckt (TC.krausOf VA) (TC.krausOf VB) e Ckt.L prev'
              else 0) = 0 := Finset.sum_eq_zero fun prev' _ => if_neg (hprev prev')
          simp only [hsum0, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
          refine Finset.sum_eq_zero fun ω _ => ?_
          split_ifs with heq
          · exfalso
            rcases ω with ⟨⟨o', j'⟩, r', κ'⟩
            have hanc : ab = (fun s => (ancEnv κ' s).map (Sum.inl : GA.Anc ⊕ GB.Anc → WrapAnc GA GB)) :=
              congrArg (fun x => x.1.2.2.2.2) heq
            have hproj : (fun s => some (e s)) = projEnv κ' := congrArg (fun x => x.2.2) heq
            have hfill' : ∀ s : Fin Ckt.L, (κ' s).isSome := fun s => by
              have := congrFun hproj s
              cases hκ' : κ' s <;> simp [projEnv, hκ'] at this ⊢
            let e' : Fin Ckt.L → (LA × GA.Anc) ⊕ (LB × GB.Anc) := fun s => (κ' s).get (hfill' s)
            apply hprev (ancWrapEnv GA GB e')
            funext s
            rw [congrFun hanc s]
            have hκ's : κ' s = some (e' s) := (Option.some_get (hfill' s)).symm
            simp only [prefixAnc, s.2, ↓reduceDIte, ancEnv, hκ's, ancWrapEnv]
            cases e' s <;> rfl
          · simp
      · -- `st ≠ none`: both sides `0`
        simp only [hst, ↓reduceIte, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with heq
        · exact absurd (congrArg (fun x => x.1.2.2.2.1) heq) hst
        · exact zero_mul _
    · -- `c ≠ ⟨Ckt.L, _⟩`: both sides `0`
      simp only [hc, ↓reduceIte, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
      refine Finset.sum_eq_zero fun ω _ => ?_
      split_ifs with heq
      · exact absurd (congrArg (fun x => x.1.2.2.1) heq) hc
      · exact zero_mul _
  · -- `κ` has a blank slot: both sides `0`
    push Not at hfill
    rcases hfill with ⟨s₀, hs₀⟩
    have hnone : κ s₀ = none := Option.not_isSome_iff_eq_none.mp hs₀
    refine Eq.trans ?_ (LC.final_apply_of_eq_none (wrapProtocol GA GB Ckt) VA VB ψ (j := s₀) hnone).symm
    simp only [Matrix.mulVec, dotProduct, wrapIsoMat, Matrix.of_apply]
    refine Finset.sum_eq_zero fun ω _ => ?_
    split_ifs with heq
    · rcases ω with ⟨⟨o', j'⟩, r', κ'⟩
      simp only [wrapOutMap, Prod.mk.injEq] at heq
      have hnone' : κ' s₀ = none := by
        have := congrFun heq.2.2 s₀
        rw [hnone] at this
        cases hκ' : κ' s₀ <;> simp [projEnv, hκ'] at this ⊢
      rw [LC.final_apply_of_eq_none Ckt (GA.wrapIso VA) (GB.wrapIso VB) ψ (j := s₀) hnone',
        mul_zero]
    · simp

theorem wrapIsoMat_derivFinal {D : ℕ} (GA GB : CoherentGadget D) (Ckt : Protocol D)
    {R LA LB : Type} [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    (VA dVA : Matrix (Fin D × LA) (Fin D) ℂ) (VB dVB : Matrix (Fin D × LB) (Fin D) ℂ)
    (ψ : ControlTarget D × R → ℂ) :
    wrapIsoMat GA GB Ckt *ᵥ
        LC.derivFinal Ckt (GA.wrapIso VA) (GB.wrapIso VB) (GA.wrapIso dVA) (GB.wrapIso dVB) ψ =
      LC.derivFinal (wrapProtocol GA GB Ckt) VA VB dVA dVB ψ :=
  derivFinal_intertwine_of_final Ckt (wrapProtocol GA GB Ckt) (wrapIsoMat GA GB Ckt)
    GA.wrapIso GB.wrapIso GA.wrapIso_add_smul GB.wrapIso_add_smul ψ
    (fun A B => wrapIsoMat_final GA GB Ckt A B ψ) VA dVA VB dVB

theorem wrapIsoMat_lift {D : ℕ} (GA GB : CoherentGadget D) (Ckt : Protocol D)
    {R LA LB : Type} [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    (X : CMatrix (R × TC.Env Ckt.L (LA ⊕ LB))) :
    (wrapIsoMat GA GB Ckt)ᴴ * LC.lift (wrapProtocol GA GB Ckt) X * wrapIsoMat GA GB Ckt =
      LC.lift Ckt (pullbackTest (AncA := GA.Anc) (AncB := GB.Anc) X) := by
  letI : DecidableEq (LC.OmegaOut (wrapProtocol GA GB Ckt) R LA LB) := Classical.decEq _
  ext ⟨⟨o₁, j₁⟩, r₁, κ₁⟩ ⟨⟨o₂, j₂⟩, r₂, κ₂⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (wrapOutMap GA GB Ckt ((o₂, j₂), r₂, κ₂))]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (wrapOutMap GA GB Ckt ((o₁, j₁), r₁, κ₁))]
    · simp only [wrapIsoMat, Matrix.conjTranspose_apply, Matrix.of_apply, ↓reduceIte,
        star_one, one_mul, mul_one, LC.lift_apply, wrapOutMap, Prod.mk.injEq, pullbackTest]
      by_cases hoj : o₁ = o₂ ∧ j₁ = j₂
      · rcases hoj with ⟨rfl, rfl⟩
        have hanc_iff :
            (fun s => (ancEnv κ₁ s).map (Sum.inl : GA.Anc ⊕ GB.Anc → WrapAnc GA GB)) =
            (fun s => (ancEnv κ₂ s).map (Sum.inl : GA.Anc ⊕ GB.Anc → WrapAnc GA GB)) ↔
            ancEnv κ₁ = ancEnv κ₂ := by
          constructor
          · intro heq; funext s
            have := congrFun heq s
            cases h₁ : ancEnv κ₁ s <;> cases h₂ : ancEnv κ₂ s <;>
              simp [h₁, h₂] at this ⊢
            exact this
          · intro heq; rw [heq]
        by_cases hanc : ancEnv κ₁ = ancEnv κ₂
        · rw [if_pos (by rw [hanc]), if_pos ⟨rfl, rfl⟩, if_pos hanc]; rfl
        · have hne :
              (fun s => (ancEnv κ₁ s).map (Sum.inl : GA.Anc ⊕ GB.Anc → WrapAnc GA GB)) ≠
              (fun s => (ancEnv κ₂ s).map (Sum.inl : GA.Anc ⊕ GB.Anc → WrapAnc GA GB)) :=
            fun heq => hanc (hanc_iff.mp heq)
          refine (if_neg (fun heq =>
            hne (congrArg (fun p : ControlTarget D × (wrapProtocol GA GB Ckt).Junk => p.2.2.2.2) heq))).trans ?_
          rw [if_pos ⟨rfl, rfl⟩, if_neg hanc]
      · simp only [hoj, ↓reduceIte]
        split_ifs with h
        · exact absurd ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).1⟩ hoj
        · rfl
    · intro ω' _ hω'; simp [wrapIsoMat, hω']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro ω' _ hω'; simp [wrapIsoMat, hω']
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem wrapIsoMat_outRefOp {D : ℕ} (GA GB : CoherentGadget D) (Ckt : Protocol D)
    {R LA LB : Type} [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] (O : CMatrix (ControlTarget D × R)) :
    LC.outRefOp (wrapProtocol GA GB Ckt) LA LB O * wrapIsoMat GA GB Ckt =
      wrapIsoMat GA GB Ckt * LC.outRefOp Ckt (LA × GA.Anc) (LB × GB.Anc) O := by
  classical
  ext ⟨⟨o₁, j', c, st, ab⟩, r₁, κ₁⟩ ⟨⟨o₂, j₂⟩, r₂, κ₂⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (wrapOutMap GA GB Ckt ((o₂, j₂), r₂, κ₂))]
  · simp only [wrapIsoMat, Matrix.of_apply, ↓reduceIte, mul_one, LC.outRefOp, wrapOutMap]
    by_cases hrest : j' = j₂ ∧ c = ⟨Ckt.L, Nat.lt_succ_self Ckt.L⟩ ∧ st = none ∧
        ab = (fun s => (ancEnv κ₂ s).map (Sum.inl : GA.Anc ⊕ GB.Anc → WrapAnc GA GB)) ∧
        κ₁ = projEnv κ₂
    · rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩]
      rw [Finset.sum_eq_single (((o₁, j'), r₁, κ₂) : LC.OmegaOut Ckt R (LA × GA.Anc) (LB × GB.Anc))]
      · dsimp only
        split_ifs with h1 h2
        · exact (one_mul _).symm
        · exact absurd ⟨rfl, rfl⟩ h2
        · exact absurd rfl h1
        · exact absurd rfl h1
      · intro ω _ hω
        split_ifs with heq
        · exact absurd (wrapOutMap_injective GA GB Ckt (R := R) (LA := LA) (LB := LB)
            (a₁ := ((o₁, j'), r₁, κ₂)) (a₂ := ω) heq).symm hω
        all_goals simp
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [if_neg (fun h => hrest ?_)]
      swap
      · rcases h with ⟨h1, h2⟩
        rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
        rcases Prod.mk.inj h1' with ⟨rfl, h1''⟩
        rcases Prod.mk.inj h1'' with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl, h2⟩
      symm
      refine Finset.sum_eq_zero fun ω _ => ?_
      split_ifs with heq h2
      · exfalso; apply hrest
        rcases ω with ⟨⟨o', j''⟩, r', κ'⟩
        rcases h2 with ⟨rfl, rfl⟩
        exact ⟨congrArg (fun x => x.1.2.1) heq,
               congrArg (fun x => x.1.2.2.1) heq,
               congrArg (fun x => x.1.2.2.2.1) heq,
               congrArg (fun x => x.1.2.2.2.2) heq,
               congrArg (fun x => x.2.2) heq⟩
      all_goals simp
  · intro ω' _ hω'; simp [wrapIsoMat, hω']
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- The output isometry `W_bypass` embedding `P` into `bypassProtocol S P` via `Sum.inl` on `Junk`. -/
def bypassIsoMat {k D : ℕ} (S : TC.Sectors k D) (P : Protocol D)
    {R LA LB : Type} [DecidableEq R] [DecidableEq LA] [DecidableEq LB] :
    Matrix (LC.OmegaOut (bypassProtocol S P) R LA LB) (LC.OmegaOut P R LA LB) ℂ :=
  Matrix.of fun ω' ω =>
    if ω'.1.1 = ω.1.1 ∧ ω'.1.2 = Sum.inl ω.1.2 ∧ ω'.2 = ω.2 then 1 else 0

theorem bypassIsoMat_iso {k D : ℕ} (S : TC.Sectors k D) (P : Protocol D)
    {R LA LB : Type} [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] :
    (bypassIsoMat S P (R := R) (LA := LA) (LB := LB))ᴴ *
      bypassIsoMat S P (R := R) (LA := LA) (LB := LB) = 1 := by
  ext ⟨⟨o₁, j₁⟩, r₁, κ₁⟩ ⟨⟨o₂, j₂⟩, r₂, κ₂⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single
    (((o₁, Sum.inl j₁), r₁, κ₁) : LC.OmegaOut (bypassProtocol S P) R LA LB)]
  · simp only [bypassIsoMat, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Prod.mk.injEq]
    rw [if_pos ⟨trivial, trivial, rfl⟩]
    by_cases hcond : o₁ = o₂ ∧ j₁ = j₂ ∧ (r₁, κ₁) = (r₂, κ₂)
    · rcases hcond with ⟨rfl, rfl, hq⟩
      rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl, rfl⟩, if_pos ⟨⟨rfl, rfl⟩, rfl, rfl⟩]
      simp
    · rw [if_neg (fun h => hcond ⟨h.1, Sum.inl.inj h.2.1, h.2.2⟩),
        if_neg (fun h => hcond ⟨h.1.1, h.1.2, Prod.ext h.2.1 h.2.2⟩)]
      simp
  · intro ω' _ hω'
    simp only [bypassIsoMat, Matrix.conjTranspose_apply, Matrix.of_apply]
    split_ifs with h
    · exfalso; apply hω'
      rcases ω' with ⟨⟨o', j'⟩, r', κ'⟩
      rcases h with ⟨rfl, rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      rfl
    all_goals simp
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem bypassIsoMat_final_of_live {k D : ℕ} (S : TC.Sectors k D) (P : Protocol D)
    {R LA LB : Type} [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    (ψ : ControlTarget D × R → ℂ)
    (hψ : ∀ (i : ControlTarget D) (r : R),
      ¬ (S.path i.2 = some .zero ∨ S.path i.2 = some .one) → ψ (i, r) = 0) :
    bypassIsoMat S P *ᵥ LC.final P VA VB ψ = LC.final (bypassProtocol S P) VA VB ψ := by
  funext ⟨⟨o, j'⟩, r, κ⟩
  by_cases hfill : ∀ s : Fin P.L, (κ s).isSome
  · let e : Fin P.L → LA ⊕ LB := fun s => (κ s).get (hfill s)
    have hκ : κ = fun s => some (e s) := funext fun s => (Option.some_get (hfill s)).symm
    rw [hκ]
    refine Eq.trans ?_ (LC.final_apply_some (bypassProtocol S P) VA VB ψ e o j' r).symm
    cases j' with
    | inl j =>
      simp only [Matrix.mulVec, dotProduct, bypassIsoMat, Matrix.of_apply]
      rw [Finset.sum_eq_single ((o, j), r, fun s => some (e s))]
      · rw [if_pos ⟨rfl, rfl, rfl⟩, one_mul]
        rw [LC.final_apply_some P VA VB ψ e o j r]
        refine Finset.sum_congr rfl fun inp _ => ?_
        rw [bypassProtocol_kraus_inl]
        by_cases hlive : S.path inp.2 = some .zero ∨ S.path inp.2 = some .one
        · have hmul : (P.kraus (TC.krausOf VA) (TC.krausOf VB) (e, j) *
              ((1 : CMatrix (Fin 2)) ⊗ₖ liveProj S)) o inp =
              P.kraus (TC.krausOf VA) (TC.krausOf VB) (e, j) o inp := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single inp.1]
            · rw [Finset.sum_eq_single inp.2]
              · simp [Matrix.kroneckerMap_apply, liveProj_apply, hlive]
              · intro z _ hz; simp [Matrix.kroneckerMap_apply, liveProj_apply, hz]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro c _ hc; exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.kroneckerMap_apply, hc]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [hmul]
        · simp [hψ inp r hlive]
      · intro ω _ hω
        split_ifs with h
        · exfalso; apply hω
          rcases ω with ⟨⟨o', j''⟩, r', κ'⟩
          rcases h with ⟨rfl, h1, h2⟩
          rcases Sum.inl.inj h1 with rfl
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          rfl
        · simp
      · intro hm; exact absurd (Finset.mem_univ _) hm
    | inr bd =>
      rcases bd with ⟨b, d⟩
      have hlhs : (bypassIsoMat S P *ᵥ LC.final P VA VB ψ) ((o, Sum.inr (b, d)), r, fun s => some (e s)) = 0 := by
        simp [Matrix.mulVec, dotProduct, bypassIsoMat]
      refine hlhs.trans (Eq.symm ?_)
      refine Finset.sum_eq_zero fun inp _ => ?_
      rw [bypassProtocol_kraus_inr]
      by_cases hlive : S.path inp.2 = some .zero ∨ S.path inp.2 = some .one
      · have h0 : ((if b then S.unusedProj else S.pathProj .bot) o.2 inp.2) = 0 := by
          cases b
          · rw [if_neg (by decide), TC.Sectors.pathProj_apply]
            split_ifs with h
            · rcases h with ⟨heq, hbot⟩
              rw [heq] at hbot
              rcases hlive with h0 | h1
              · simp [hbot] at h0
              · simp [hbot] at h1
            · rfl
          · rw [if_pos rfl, TC.Sectors.unusedProj_apply]
            split_ifs with h
            · rcases h with ⟨heq, hnone⟩
              rw [heq] at hnone
              rcases hlive with h0 | h1
              · simp [hnone] at h0
              · simp [hnone] at h1
            · rfl
        simp [Matrix.smul_apply, Matrix.kroneckerMap_apply, h0]
      · simp [hψ inp r hlive]
  · push Not at hfill
    rcases hfill with ⟨s₀, hs₀⟩
    have hnone : κ s₀ = none := Option.not_isSome_iff_eq_none.mp hs₀
    refine Eq.trans ?_ (LC.final_apply_of_eq_none (bypassProtocol S P) VA VB ψ (j := s₀) hnone).symm
    simp only [Matrix.mulVec, dotProduct, bypassIsoMat, Matrix.of_apply]
    refine Finset.sum_eq_zero fun ω _ => ?_
    split_ifs with h
    · rcases ω with ⟨⟨o', j''⟩, r', κ'⟩
      rcases h with ⟨_, _, h2⟩
      rcases Prod.mk.inj h2 with ⟨_, rfl⟩
      rw [LC.final_apply_of_eq_none P VA VB ψ (j := s₀) hnone, mul_zero]
    · simp

theorem bypassIsoMat_derivFinal_of_live {k D : ℕ} (S : TC.Sectors k D) (P : Protocol D)
    {R LA LB : Type} [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    (VA dVA : Matrix (Fin D × LA) (Fin D) ℂ) (VB dVB : Matrix (Fin D × LB) (Fin D) ℂ)
    (ψ : ControlTarget D × R → ℂ)
    (hψ : ∀ (i : ControlTarget D) (r : R),
      ¬ (S.path i.2 = some .zero ∨ S.path i.2 = some .one) → ψ (i, r) = 0) :
    bypassIsoMat S P *ᵥ LC.derivFinal P VA VB dVA dVB ψ =
      LC.derivFinal (bypassProtocol S P) VA VB dVA dVB ψ :=
  derivFinal_intertwine_of_final P (bypassProtocol S P) (bypassIsoMat S P) id id
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) ψ
    (fun A B => bypassIsoMat_final_of_live S P A B ψ hψ) VA dVA VB dVB

theorem bypassIsoMat_lift {k D : ℕ} (S : TC.Sectors k D) (P : Protocol D)
    {R LA LB : Type} [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    (bypassIsoMat S P)ᴴ * LC.lift (bypassProtocol S P) X * bypassIsoMat S P = LC.lift P X := by
  ext ⟨⟨o₁, j₁⟩, r₁, κ₁⟩ ⟨⟨o₂, j₂⟩, r₂, κ₂⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single
    (((o₂, Sum.inl j₂), r₂, κ₂) : LC.OmegaOut (bypassProtocol S P) R LA LB)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single
      (((o₁, Sum.inl j₁), r₁, κ₁) : LC.OmegaOut (bypassProtocol S P) R LA LB)]
    · simp only [bypassIsoMat, Matrix.conjTranspose_apply, Matrix.of_apply, LC.lift_apply]
      have h1 : (if True ∧ True ∧ ((r₁, κ₁) : R × TC.Env (bypassProtocol S P).L (LA ⊕ LB)) = (r₁, κ₁)
          then (1 : ℂ) else 0) = 1 := if_pos ⟨trivial, trivial, rfl⟩
      have h2 : (if True ∧ True ∧ ((r₂, κ₂) : R × TC.Env (bypassProtocol S P).L (LA ⊕ LB)) = (r₂, κ₂)
          then (1 : ℂ) else 0) = 1 := if_pos ⟨trivial, trivial, rfl⟩
      rw [h1, h2, star_one, one_mul, mul_one]
      by_cases hoj : o₁ = o₂ ∧ j₁ = j₂
      · rcases hoj with ⟨rfl, rfl⟩; simp; rfl
      · have hL : (if ((o₁, Sum.inl j₁) : ControlTarget D × (bypassProtocol S P).Junk) =
            (o₂, Sum.inl j₂) then X (r₁, κ₁) (r₂, κ₂) else 0) = 0 :=
          if_neg (fun h => hoj ⟨(Prod.mk.inj h).1, Sum.inl.inj (Prod.mk.inj h).2⟩)
        have hR : (if ((o₁, j₁) : ControlTarget D × P.Junk) =
            (o₂, j₂) then X (r₁, κ₁) (r₂, κ₂) else 0) = 0 :=
          if_neg (fun h => hoj (Prod.mk.inj h))
        exact hL.trans hR.symm
    · intro ω' _ hω'
      simp only [bypassIsoMat, Matrix.conjTranspose_apply, Matrix.of_apply]
      split_ifs with h
      · exfalso; apply hω'
        rcases ω' with ⟨⟨o', j'⟩, r', κ'⟩
        rcases h with ⟨rfl, rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        rfl
      all_goals simp
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro ω' _ hω'
    simp only [bypassIsoMat, Matrix.of_apply]
    split_ifs with h
    · exfalso; apply hω'
      rcases ω' with ⟨⟨o', j'⟩, r', κ'⟩
      rcases h with ⟨rfl, rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      rfl
    all_goals simp
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem bypassIsoMat_outRefOp {k D : ℕ} (S : TC.Sectors k D) (P : Protocol D)
    {R LA LB : Type} [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] (O : CMatrix (ControlTarget D × R)) :
    LC.outRefOp (bypassProtocol S P) LA LB O * bypassIsoMat S P =
      bypassIsoMat S P * LC.outRefOp P LA LB O := by
  ext ⟨⟨o₁, j'⟩, r₁, κ₁⟩ ⟨⟨o₂, j₂⟩, r₂, κ₂⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single
    (((o₂, Sum.inl j₂), r₂, κ₂) : LC.OmegaOut (bypassProtocol S P) R LA LB)]
  · simp only [bypassIsoMat, Matrix.of_apply, LC.outRefOp]
    by_cases hcond : j' = Sum.inl j₂ ∧ κ₁ = κ₂
    · rcases hcond with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨trivial, trivial, rfl⟩, mul_one]
      rw [Finset.sum_eq_single (((o₁, j₂), r₁, κ₁) : LC.OmegaOut P R LA LB)]
      · rw [if_pos ⟨rfl, rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, one_mul]
      · intro ω _ hω
        split_ifs with h
        · exfalso; apply hω
          rcases ω with ⟨⟨o', j''⟩, r', κ'⟩
          rcases h with ⟨rfl, h1, h2⟩
          rcases Sum.inl.inj h1 with rfl
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          rfl
        all_goals simp
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [if_neg hcond, zero_mul]
      symm
      refine Finset.sum_eq_zero fun ω _ => ?_
      split_ifs with h1 h2
      · exfalso; apply hcond
        rcases ω with ⟨⟨o', j''⟩, r', κ'⟩
        rcases h1 with ⟨_, rfl, h1'⟩
        rcases Prod.mk.inj h1' with ⟨_, rfl⟩
        rcases h2 with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      all_goals simp
  · intro ω' _ hω'
    simp only [bypassIsoMat, Matrix.of_apply]
    split_ifs with h
    · exfalso; apply hω'
      rcases ω' with ⟨⟨o', j''⟩, r', κ'⟩
      rcases h with ⟨rfl, rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      rfl
    all_goals simp
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- The output isometry `W_post` for `postComposeProtocol P K hK`. -/
def postIsoMat {D : ℕ} (P : Protocol D) {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (K : Aux → CMatrix (ControlTarget D)) (hK : ∑ a, (K a)ᴴ * K a = 1)
    {R LA LB : Type} [DecidableEq R] [DecidableEq LA] [DecidableEq LB] :
    Matrix (LC.OmegaOut (postComposeProtocol P K hK) R LA LB) (LC.OmegaOut P R LA LB) ℂ :=
  Matrix.of fun ω' ω =>
    if ω'.1.2.1 = ω.1.2 ∧ ω'.2 = ω.2 then K ω'.1.2.2 ω'.1.1 ω.1.1 else 0

theorem postIsoMat_iso {D : ℕ} (P : Protocol D) {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (K : Aux → CMatrix (ControlTarget D)) (hK : ∑ a, (K a)ᴴ * K a = 1)
    {R LA LB : Type} [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] :
    (postIsoMat P K hK (R := R) (LA := LA) (LB := LB))ᴴ *
      postIsoMat P K hK (R := R) (LA := LA) (LB := LB) = 1 := by
  ext ⟨⟨o₁, j₁⟩, r₁, κ₁⟩ ⟨⟨o₂, j₂⟩, r₂, κ₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 : ∀ o : ControlTarget D,
      ∑ p : P.Junk × Aux, ∑ q : R × TC.Env P.L (LA ⊕ LB),
        (postIsoMat P K hK)ᴴ ((o₁, j₁), r₁, κ₁) ((o, p), q) *
          postIsoMat P K hK ((o, p), q) ((o₂, j₂), r₂, κ₂) =
      if j₁ = j₂ ∧ (r₁, κ₁) = (r₂, κ₂) then
        ∑ a : Aux, star (K a o o₁) * K a o o₂
      else 0 := by
    intro o
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j₁]
    · rw [Finset.sum_comm, Finset.sum_eq_single ((r₁, κ₁) : R × TC.Env P.L (LA ⊕ LB))]
      · simp only [postIsoMat, Matrix.conjTranspose_apply, Matrix.of_apply]
        by_cases hcond : j₁ = j₂ ∧ (r₁, κ₁) = (r₂, κ₂)
        · rw [if_pos hcond]
          rcases hcond with ⟨rfl, hq⟩
          rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [if_pos ⟨trivial, trivial⟩, if_pos ⟨rfl, rfl⟩]
        · rw [if_neg hcond]
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [if_pos ⟨trivial, trivial⟩, if_neg (fun h => hcond ⟨h.1, h.2⟩), mul_zero]
      · intro q _ hq
        exact Finset.sum_eq_zero fun _ _ => by
          simp only [postIsoMat, Matrix.conjTranspose_apply, Matrix.of_apply]
          rw [if_neg (fun h => hq h.2), star_zero, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro j _ hj
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp only [postIsoMat, Matrix.conjTranspose_apply, Matrix.of_apply]
        rw [if_neg (fun h => hj h.1), star_zero, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [Fintype.sum_prod_type]
  change ∑ o : ControlTarget D, ∑ p : P.Junk × Aux, ∑ q : R × TC.Env P.L (LA ⊕ LB), _ = _
  simp_rw [h1]
  by_cases hcond : j₁ = j₂ ∧ (r₁, κ₁) = (r₂, κ₂)
  · rcases hcond with ⟨rfl, hq⟩
    rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
    simp only [↓reduceIte, and_self, Matrix.one_apply, Prod.mk.injEq, and_true]
    rw [Finset.sum_comm]
    have hpt := congrFun (congrFun hK o₁) o₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hpt
    exact hpt
  · rw [Finset.sum_eq_zero (fun _ _ => if_neg hcond)]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    rw [if_neg (fun h => hcond ⟨h.1.2, Prod.ext h.2.1 h.2.2⟩)]

theorem postIsoMat_final {D : ℕ} (P : Protocol D) {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (K : Aux → CMatrix (ControlTarget D)) (hK : ∑ a, (K a)ᴴ * K a = 1)
    {R LA LB : Type} [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    (ψ : ControlTarget D × R → ℂ) :
    postIsoMat P K hK *ᵥ LC.final P VA VB ψ = LC.final (postComposeProtocol P K hK) VA VB ψ := by
  funext ⟨⟨o', j, a⟩, r, κ⟩
  by_cases hfill : ∀ s : Fin P.L, (κ s).isSome
  · let e : Fin P.L → LA ⊕ LB := fun s => (κ s).get (hfill s)
    have hκ : κ = fun s => some (e s) := funext fun s => (Option.some_get (hfill s)).symm
    rw [hκ]
    refine Eq.trans ?_ (LC.final_apply_some (postComposeProtocol P K hK) VA VB ψ e o' (j, a) r).symm
    simp_rw [postComposeProtocol_kraus]
    simp only [Matrix.mulVec, dotProduct, postIsoMat, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ o : ControlTarget D,
        ∑ p : P.Junk, ∑ q : R × TC.Env P.L (LA ⊕ LB),
          (if j = p ∧ (r, fun s => some (e s)) = q then K a o' o else 0) *
            LC.final P VA VB ψ ((o, p), q) =
        K a o' o * LC.final P VA VB ψ ((o, j), r, fun s => some (e s)) := by
      intro o
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single ((r, fun s => some (e s)) : R × TC.Env P.L (LA ⊕ LB))]
        · simp
        · intro q _ hq; simp [hq.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro p _ hp; exact Finset.sum_eq_zero fun _ _ => by simp [hp.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Fintype.sum_prod_type]
    change ∑ o : ControlTarget D, ∑ p : P.Junk, ∑ q : R × TC.Env P.L (LA ⊕ LB),
        (if j = p ∧ (r, fun s => some (e s)) = q then K a o' o else 0) *
          LC.final P VA VB ψ ((o, p), q) = _
    simp_rw [h1, LC.final_apply_some P VA VB ψ e _ j r, Matrix.mul_apply, Finset.mul_sum,
      Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · push Not at hfill
    rcases hfill with ⟨s₀, hs₀⟩
    have hnone : κ s₀ = none := Option.not_isSome_iff_eq_none.mp hs₀
    refine Eq.trans ?_ (LC.final_apply_of_eq_none (postComposeProtocol P K hK) VA VB ψ (j := s₀) hnone).symm
    simp only [Matrix.mulVec, dotProduct, postIsoMat, Matrix.of_apply]
    refine Finset.sum_eq_zero fun ω _ => ?_
    split_ifs with h
    · rcases ω with ⟨⟨o, j'⟩, r', κ'⟩
      rcases Prod.mk.inj h.2 with ⟨_, rfl⟩
      rw [LC.final_apply_of_eq_none P VA VB ψ (j := s₀) hnone, mul_zero]
    · simp

theorem postIsoMat_derivFinal {D : ℕ} (P : Protocol D) {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (K : Aux → CMatrix (ControlTarget D)) (hK : ∑ a, (K a)ᴴ * K a = 1)
    {R LA LB : Type} [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    (VA dVA : Matrix (Fin D × LA) (Fin D) ℂ) (VB dVB : Matrix (Fin D × LB) (Fin D) ℂ)
    (ψ : ControlTarget D × R → ℂ) :
    postIsoMat P K hK *ᵥ LC.derivFinal P VA VB dVA dVB ψ =
      LC.derivFinal (postComposeProtocol P K hK) VA VB dVA dVB ψ :=
  derivFinal_intertwine_of_final P (postComposeProtocol P K hK) (postIsoMat P K hK) id id
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) ψ
    (fun A B => postIsoMat_final P K hK A B ψ) VA dVA VB dVB

theorem postIsoMat_lift {D : ℕ} (P : Protocol D) {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (K : Aux → CMatrix (ControlTarget D)) (hK : ∑ a, (K a)ᴴ * K a = 1)
    {R LA LB : Type} [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    (postIsoMat P K hK)ᴴ * LC.lift (postComposeProtocol P K hK) X * postIsoMat P K hK =
      LC.lift P X := by
  have hcomm : LC.lift (postComposeProtocol P K hK) X * postIsoMat P K hK =
      postIsoMat P K hK * LC.lift P X := by
    ext ⟨⟨o', j', a⟩, r₁, κ₁⟩ ⟨⟨o, j⟩, r₂, κ₂⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single
      (((o', j', a), r₂, κ₂) : LC.OmegaOut (postComposeProtocol P K hK) R LA LB)]
    · rw [Finset.sum_eq_single (((o, j), r₁, κ₁) : LC.OmegaOut P R LA LB)]
      · simp only [LC.lift_apply, postIsoMat, Matrix.of_apply]
        rw [if_pos trivial, if_pos trivial]
        by_cases hj : j' = j
        · subst hj
          rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, mul_comm]; rfl
        · rw [if_neg (fun h => hj h.1), if_neg (fun h => hj h.1), mul_zero, zero_mul]
      · intro ω _ hω
        simp only [LC.lift_apply, postIsoMat, Matrix.of_apply]
        split_ifs with h1 h2
        · exfalso; apply hω
          rcases ω with ⟨⟨o'', j''⟩, r', κ'⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          rcases Prod.mk.inj h1.2 with ⟨rfl, rfl⟩
          rfl
        all_goals simp
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro ω' _ hω'
      simp only [LC.lift_apply, postIsoMat, Matrix.of_apply]
      split_ifs with h1 h2
      · exfalso; apply hω'
        rcases ω' with ⟨⟨o'', j'', a''⟩, r', κ'⟩
        rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
        rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2.2 with ⟨rfl, rfl⟩
        rfl
      all_goals simp
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, postIsoMat_iso, Matrix.one_mul]

theorem postIsoMat_outRefOp_of_comm {D : ℕ} (P : Protocol D) {Aux : Type} [Fintype Aux]
    [DecidableEq Aux] (K : Aux → CMatrix (ControlTarget D)) (hK : ∑ a, (K a)ᴴ * K a = 1)
    {R LA LB : Type} [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    (T : CMatrix (ControlTarget D)) (Q : CMatrix R)
    (hcomm : ∀ a, T * K a = K a * T) :
    LC.outRefOp (postComposeProtocol P K hK) LA LB (T ⊗ₖ Q) * postIsoMat P K hK =
      postIsoMat P K hK * LC.outRefOp P LA LB (T ⊗ₖ Q) := by
  ext ⟨⟨o₁, j₁, a⟩, r₁, κ₁⟩ ⟨⟨o₂, j₂⟩, r₂, κ₂⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hcond : j₁ = j₂ ∧ κ₁ = κ₂
  · rcases hcond with ⟨rfl, rfl⟩
    have hlhs :
        ∑ ω' : LC.OmegaOut (postComposeProtocol P K hK) R LA LB,
          LC.outRefOp (postComposeProtocol P K hK) LA LB (T ⊗ₖ Q) ((o₁, j₁, a), r₁, κ₁) ω' *
            postIsoMat P K hK ω' ((o₂, j₁), r₂, κ₁) =
        (T * K a) o₁ o₂ * Q r₁ r₂ := by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ o : ControlTarget D,
          ∑ ja : P.Junk × Aux, ∑ q : R × TC.Env P.L (LA ⊕ LB),
            LC.outRefOp (postComposeProtocol P K hK) LA LB (T ⊗ₖ Q) ((o₁, j₁, a), r₁, κ₁) ((o, ja), q) *
              postIsoMat P K hK ((o, ja), q) ((o₂, j₁), r₂, κ₁) =
          T o₁ o * K a o o₂ * Q r₁ r₂ := by
        intro o
        rw [Finset.sum_eq_single (j₁, a)]
        · rw [Finset.sum_eq_single ((r₂, κ₁) : R × TC.Env P.L (LA ⊕ LB))]
          · simp only [LC.outRefOp, postIsoMat, Matrix.of_apply, Matrix.kroneckerMap_apply]
            rw [if_pos ⟨trivial, trivial⟩, if_pos ⟨trivial, trivial⟩]
            ring
          · intro q _ hq
            simp only [postIsoMat, Matrix.of_apply]
            rw [if_neg (fun h => hq h.2), mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro ja _ hja
          exact Finset.sum_eq_zero fun _ _ => by
            simp only [LC.outRefOp, Matrix.of_apply]
            rw [if_neg (fun h => hja h.1.symm), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [Fintype.sum_prod_type]
      change ∑ o : ControlTarget D, ∑ ja : P.Junk × Aux, ∑ q : R × TC.Env P.L (LA ⊕ LB), _ = _
      simp_rw [h1, Matrix.mul_apply, Finset.sum_mul]
    have hrhs :
        ∑ ω : LC.OmegaOut P R LA LB,
          postIsoMat P K hK ((o₁, j₁, a), r₁, κ₁) ω *
            LC.outRefOp P LA LB (T ⊗ₖ Q) ω ((o₂, j₁), r₂, κ₁) =
        (K a * T) o₁ o₂ * Q r₁ r₂ := by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ o : ControlTarget D,
          ∑ j : P.Junk, ∑ q : R × TC.Env P.L (LA ⊕ LB),
            postIsoMat P K hK ((o₁, j₁, a), r₁, κ₁) ((o, j), q) *
              LC.outRefOp P LA LB (T ⊗ₖ Q) ((o, j), q) ((o₂, j₁), r₂, κ₁) =
          K a o₁ o * T o o₂ * Q r₁ r₂ := by
        intro o
        rw [Finset.sum_eq_single j₁]
        · rw [Finset.sum_eq_single ((r₁, κ₁) : R × TC.Env P.L (LA ⊕ LB))]
          · simp only [LC.outRefOp, postIsoMat, Matrix.of_apply, Matrix.kroneckerMap_apply]
            rw [if_pos ⟨trivial, rfl⟩, if_pos ⟨trivial, trivial⟩]
            ring
          · intro q _ hq
            simp only [postIsoMat, Matrix.of_apply]
            rw [if_neg (fun h => hq h.2.symm), zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro j _ hj
          exact Finset.sum_eq_zero fun _ _ => by
            simp only [postIsoMat, Matrix.of_apply]
            rw [if_neg (fun h => hj h.1.symm), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [Fintype.sum_prod_type]
      change ∑ o : ControlTarget D, ∑ j : P.Junk, ∑ q : R × TC.Env P.L (LA ⊕ LB), _ = _
      simp_rw [h1, Matrix.mul_apply, Finset.sum_mul]
    rw [hlhs, hrhs, hcomm a]
  · have hlhs :
        ∑ ω' : LC.OmegaOut (postComposeProtocol P K hK) R LA LB,
          LC.outRefOp (postComposeProtocol P K hK) LA LB (T ⊗ₖ Q) ((o₁, j₁, a), r₁, κ₁) ω' *
            postIsoMat P K hK ω' ((o₂, j₂), r₂, κ₂) = 0 := by
      refine Finset.sum_eq_zero fun ω' _ => ?_
      simp only [LC.outRefOp, postIsoMat, Matrix.of_apply]
      split_ifs with h1 h2
      · exfalso; apply hcond
        rcases h1 with ⟨h1a, h1b⟩
        have hj : j₁ = ω'.1.2.1 := congrArg Prod.fst h1a
        exact ⟨hj.trans h2.1, h1b.trans (congrArg Prod.snd h2.2)⟩
      all_goals simp
    have hrhs :
        ∑ ω : LC.OmegaOut P R LA LB,
          postIsoMat P K hK ((o₁, j₁, a), r₁, κ₁) ω *
            LC.outRefOp P LA LB (T ⊗ₖ Q) ω ((o₂, j₂), r₂, κ₂) = 0 := by
      refine Finset.sum_eq_zero fun ω _ => ?_
      simp only [LC.outRefOp, postIsoMat, Matrix.of_apply]
      split_ifs with h1 h2
      · exfalso; apply hcond
        exact ⟨h1.1.trans h2.1, (congrArg Prod.snd h1.2).trans h2.2⟩
      all_goals simp
    rw [hlhs, hrhs]

/-! ### 4.3: Low and High Stinespring pullback instantiations -/

/-- Any `Protocol D` on a nonempty dimension `D` has nonempty memory register `P.Mem`. -/
theorem nonempty_mem_of_protocol {D : ℕ} [NeZero D] (P : Protocol D) : Nonempty P.Mem := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hpt := congrFun (congrFun P.pre_iso (0, 0)) (0, 0)
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Finset.univ_eq_empty, Finset.sum_empty] at hpt
  exact zero_ne_one hpt

/-- `CoherentGadget.id D` leaves the channel of any Stinespring isometry unchanged. -/
theorem id_wrapIso_map {D : ℕ} {L : Type} [Fintype L] (V : Matrix (Fin D × L) (Fin D) ℂ) :
    MatrixMap.ofKraus (TC.krausOf ((CoherentGadget.id D).wrapIso V)) =
      MatrixMap.ofKraus (TC.krausOf V) := by
  refine LinearMap.ext fun ρ => ?_
  rw [CoherentGadget.krausOf_wrapIso, TC.ofKraus_apply, TC.ofKraus_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  change ∑ a : Unit, _ = _
  rw [Fintype.sum_unique]
  have hK : (CoherentGadget.id D).wrapKraus (TC.krausOf V) (l, ()) = TC.krausOf V l := by
    ext x y
    change (Matrix.of (fun y (p : Fin D × Unit) => if y = p.1 then (1 : ℂ) else 0) *
      (TC.krausOf V l ⊗ₖ (1 : CMatrix Unit)) *
      Matrix.of (fun (p : Fin D × Unit) x => if p.1 = x then (1 : ℂ) else 0)) x y = _
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hz; simp [hz.symm]
      · intro h; exact absurd (Finset.mem_univ x) h
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ y) h
  rw [hK]

/-- `mixTwoBoxes 1` is the first box. -/
theorem mixTwoBoxes_one {D : ℕ} (A B : Box D) :
    mixTwoBoxes 1 ⟨zero_le_one, le_rfl⟩ A B = A := by
  refine TC.channel_ext (LinearMap.ext fun X => ?_)
  rw [mixTwoBoxes_map]
  simp

/-- `LC.basisInput S π` vanishes outside path `.zero`. -/
theorem basisInput_eq_zero_of_ne_path_zero {k D : ℕ} (S : TC.Sectors k D) (π : Bool)
    (i : ControlTarget D) (r : LC.Ref k) (hi : S.path i.2 ≠ some .zero) :
    LC.basisInput S π (i, r) = 0 := by
  rcases i with ⟨C, x⟩
  rcases r with ⟨c, u, h⟩
  rw [LC.basisInput_apply]
  split_ifs
  · rw [LC.targetVec_apply, if_neg]
    intro heq
    exact hi (by rw [heq, S.path_lvl])
  · rfl

/-- `vecMulVec (LC.basisInput S π) (star (LC.basisInput S π))` is invariant under
`((1_2 ⊗ S.pathProj .zero) ⊗ 1_Ref)`. -/
theorem basisInput_path0_proj {k D : ℕ} (S : TC.Sectors k D) (π : Bool) :
    (((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) ⊗ₖ (1 : CMatrix (LC.Ref k))) *
      vecMulVec (LC.basisInput S π) (star (LC.basisInput S π)) *
      (((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) ⊗ₖ (1 : CMatrix (LC.Ref k))) =
    vecMulVec (LC.basisInput S π) (star (LC.basisInput S π)) := by
  have hP_apply : ∀ (p q : ControlTarget D × LC.Ref k),
      (((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) ⊗ₖ (1 : CMatrix (LC.Ref k))) p q =
        if p = q ∧ S.path p.1.2 = some .zero then 1 else 0 := by
    rintro ⟨⟨a₁, y₁⟩, s₁⟩ ⟨⟨a₂, y₂⟩, s₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, S.pathProj_apply]
    by_cases h1 : a₁ = a₂ <;> by_cases h2 : y₁ = y₂ <;> by_cases h3 : s₁ = s₂ <;>
      by_cases h4 : S.path y₁ = some .zero <;> simp [h1, h2, h3, h4]
  ext p q
  simp only [Matrix.mul_apply, hP_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single p]
    · by_cases hp : S.path p.1.2 = some .zero <;> by_cases hq : S.path q.1.2 = some .zero
      · simp [hp, hq]
      · simp [hq, basisInput_eq_zero_of_ne_path_zero S π q.1 q.2 hq]
      · simp [hp, basisInput_eq_zero_of_ne_path_zero S π p.1 p.2 hp]
      · simp [hp, basisInput_eq_zero_of_ne_path_zero S π p.1 p.2 hp]
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ p) h
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ q) h

/-- Kraus family for `recoverCh S = id_2 ⊗ recover S` on `ControlTarget D = Fin 2 × Fin D`. -/
def recoverChKraus {k D : ℕ} (S : TC.Sectors k D) (a : Option (TC.Dat k)) :
    CMatrix (ControlTarget D) :=
  (1 : CMatrix (Fin 2)) ⊗ₖ recoverKraus S a

theorem recoverChKraus_complete {k D : ℕ} (S : TC.Sectors k D) :
    ∑ a : Option (TC.Dat k), (recoverChKraus S a)ᴴ * recoverChKraus S a = 1 := by
  have hterm : ∀ a : Option (TC.Dat k),
      (recoverChKraus S a)ᴴ * recoverChKraus S a =
        (1 : CMatrix (Fin 2)) ⊗ₖ ((recoverKraus S a)ᴴ * recoverKraus S a) := fun a => by
    simp only [recoverChKraus, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simp_rw [hterm]
  ext ⟨c₁, x₁⟩ ⟨c₂, x₂⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
  have hrc := congrFun (congrFun (recoverKraus_complete S) x₁) x₂
  simp only [Matrix.sum_apply] at hrc
  rw [hrc]
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : c₁ = c₂ <;> by_cases h2 : x₁ = x₂ <;> simp [h1, h2]

private theorem kron_apply_kron {a b c d : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : MatrixMap a c) (Ψ : MatrixMap b d) (X : CMatrix a) (Y : CMatrix b) :
    (Φ.kron Ψ) (X ⊗ₖ Y) = Φ X ⊗ₖ Ψ Y :=
  MatrixMap.kron_apply_kronecker Φ Ψ X Y

theorem krausChannel_recoverChKraus_eq_recoverCh {k D : ℕ} (S : TC.Sectors k D) :
    krausChannel (recoverChKraus S) (recoverChKraus_complete S) = recoverCh S := by
  refine TC.channel_ext (LinearMap.ext fun W => ?_)
  have hdec : W = ∑ c₁ : Fin 2, ∑ c₂ : Fin 2,
      Matrix.single c₁ c₂ (1 : ℂ) ⊗ₖ (Matrix.of fun x y => W (c₁, x) (c₂, y)) := by
    ext ⟨c₁, x⟩ ⟨c₂, y⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single c₁]
    · rw [Finset.sum_eq_single c₂]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ c₂) h
    · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [ha]
    · intro h; exact absurd (Finset.mem_univ c₁) h
  conv_lhs => rw [hdec]
  conv_rhs => rw [hdec]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
  change MatrixMap.ofKraus (recoverChKraus S) _ =
    ((Channel.idChannel (Fin 2)).map.kron (recover S).map) _
  rw [kron_apply_kron, TC.idChannel_map_apply, TC.ofKraus_apply]
  change ∑ a : Option (TC.Dat k),
      ((1 : CMatrix (Fin 2)) ⊗ₖ recoverKraus S a) *
        (Matrix.single c₁ c₂ (1 : ℂ) ⊗ₖ (Matrix.of fun x y => W (c₁, x) (c₂, y))) *
        ((1 : CMatrix (Fin 2)) ⊗ₖ recoverKraus S a)ᴴ =
      Matrix.single c₁ c₂ (1 : ℂ) ⊗ₖ MatrixMap.ofKraus (recoverKraus S)
        (Matrix.of fun x y => W (c₁, x) (c₂, y))
  rw [TC.ofKraus_apply]
  have hterm : ∀ a : Option (TC.Dat k),
      ((1 : CMatrix (Fin 2)) ⊗ₖ recoverKraus S a) *
        (Matrix.single c₁ c₂ (1 : ℂ) ⊗ₖ (Matrix.of fun x y => W (c₁, x) (c₂, y))) *
        ((1 : CMatrix (Fin 2)) ⊗ₖ recoverKraus S a)ᴴ =
      Matrix.single c₁ c₂ (1 : ℂ) ⊗ₖ
        (recoverKraus S a * (Matrix.of fun x y => W (c₁, x) (c₂, y)) * (recoverKraus S a)ᴴ) := by
    intro a
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  simp_rw [hterm]
  ext ⟨a₁, x⟩ ⟨a₂, y⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

theorem recoverKraus_none_eq_one_sub_bot {k D : ℕ} (S : TC.Sectors k D) :
    recoverKraus S none = 1 - S.pathProj .bot := by
  have h := liveProj_add_bot_add_unused S
  change liveProj S + S.unusedProj = 1 - S.pathProj .bot
  calc liveProj S + S.unusedProj
      = (liveProj S + S.pathProj .bot + S.unusedProj) - S.pathProj .bot := by abel
    _ = 1 - S.pathProj .bot := by rw [h]

theorem recoverKraus_comm_coreOp_zero {k D : ℕ} (S : TC.Sectors k D)
    (Q : CMatrix (Fin 2)) (M : CMatrix (TC.Dat k)) (a : Option (TC.Dat k)) :
    S.coreOp (Matrix.single .zero .zero 1) Q M * recoverKraus S a =
      recoverKraus S a * S.coreOp (Matrix.single .zero .zero 1) Q M := by
  cases a with
  | none =>
    rw [recoverKraus_none_eq_one_sub_bot, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, TC.Sectors.pathProj, S.coreOp_mul_coreOp, S.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide : (TC.Path.zero : TC.Path) ≠ .bot),
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide : (TC.Path.bot : TC.Path) ≠ .zero),
      S.coreOp_zero_left, S.coreOp_zero_left]
  | some v =>
    simp only [recoverKraus, S.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide : (TC.Path.zero : TC.Path) ≠ .bot),
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide : (TC.Path.bot : TC.Path) ≠ .zero),
      S.coreOp_zero_left]

theorem recoverKraus_comm_lowPath0Rot {k D : ℕ} (S : TC.Sectors k D) (T : LC.Pair (TC.Dat k))
    (a : Option (TC.Dat k)) :
    TC.lowPath0Rot S T * recoverKraus S a = recoverKraus S a * TC.lowPath0Rot S T := by
  unfold TC.lowPath0Rot
  simp only [Matrix.add_mul, Matrix.mul_add, Finset.sum_mul, Finset.mul_sum, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  congr 1
  · refine Finset.sum_congr rfl fun h _ => recoverKraus_comm_coreOp_zero S _ _ a
  · congr 1
    exact recoverKraus_comm_coreOp_zero S 1 1 a

theorem recoverKraus_comm_qubitOp {k D : ℕ} (S : TC.Sectors k D) (Q : CMatrix (Fin 2))
    (a : Option (TC.Dat k)) :
    S.qubitOp Q * recoverKraus S a = recoverKraus S a * S.qubitOp Q := by
  cases a with
  | none =>
    rw [recoverKraus_none_eq_one_sub_bot, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, TC.Sectors.pathProj, S.qubitOp_mul_coreOp, S.coreOp_mul_qubitOp,
      Matrix.mul_one, Matrix.one_mul]
  | some v =>
    simp only [recoverKraus, S.qubitOp_mul_coreOp, S.coreOp_mul_qubitOp, Matrix.mul_one,
      Matrix.one_mul]

theorem recoverChKraus_comm_lowCorrOut {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) (π : Bool) (θ : LC.Theta1 k κ) (a : Option (TC.Dat k)) :
    TC.lowCorrOut S π θ * recoverChKraus S a = recoverChKraus S a * TC.lowCorrOut S π θ := by
  simp only [TC.lowCorrOut, recoverChKraus, Matrix.add_mul, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, recoverKraus_comm_lowPath0Rot]

theorem recoverChKraus_comm_lowGenOut {k D : ℕ} (S : TC.Sectors k D) (π : Bool)
    (H : LC.PIdx k) (a : Option (TC.Dat k)) :
    ((Matrix.single (LC.orderCtrl π) (LC.orderCtrl π) 1 : CMatrix (Fin 2)) ⊗ₖ
        S.coreOp (Matrix.single .zero .zero 1) 1 (LC.pauli H)) * recoverChKraus S a =
      recoverChKraus S a *
        ((Matrix.single (LC.orderCtrl π) (LC.orderCtrl π) 1 : CMatrix (Fin 2)) ⊗ₖ
          S.coreOp (Matrix.single .zero .zero 1) 1 (LC.pauli H)) := by
  simp only [recoverChKraus, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    recoverKraus_comm_coreOp_zero]

theorem recoverChKraus_comm_outZh {k D : ℕ} (S : TC.Sectors k D) (a : Option (TC.Dat k)) :
    ((1 : CMatrix (Fin 2)) ⊗ₖ S.Zh) * recoverChKraus S a =
      recoverChKraus S a * ((1 : CMatrix (Fin 2)) ⊗ₖ S.Zh) := by
  simp only [recoverChKraus, TC.Sectors.Zh, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    recoverKraus_comm_qubitOp]

theorem recoverChKraus_comm_outXh {k D : ℕ} (S : TC.Sectors k D) (a : Option (TC.Dat k)) :
    ((1 : CMatrix (Fin 2)) ⊗ₖ S.Xh) * recoverChKraus S a =
      recoverChKraus S a * ((1 : CMatrix (Fin 2)) ⊗ₖ S.Xh) := by
  simp only [recoverChKraus, TC.Sectors.Xh, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    recoverKraus_comm_qubitOp]

/-- If `O` commutes with every Kraus operator of `recoverCh S ⊗ id_Ref`, then applying
`recoverCh S ⊗ id_Ref` preserves `Tr(O · ρ)`. -/
theorem trace_mul_recoverCh_prod_id {k D : ℕ} (S : TC.Sectors k D)
    (O ρ : CMatrix (ControlTarget D × LC.Ref k))
    (hcomm : ∀ a : Option (TC.Dat k),
      O * (recoverChKraus S a ⊗ₖ (1 : CMatrix (LC.Ref k))) =
        (recoverChKraus S a ⊗ₖ (1 : CMatrix (LC.Ref k))) * O) :
    (O * ((recoverCh S).prod (Channel.idChannel (LC.Ref k))).map ρ).trace = (O * ρ).trace := by
  have hmap : ((recoverCh S).prod (Channel.idChannel (LC.Ref k))).map =
      MatrixMap.ofKraus (fun a : Option (TC.Dat k) =>
        recoverChKraus S a ⊗ₖ (1 : CMatrix (LC.Ref k))) := by
    rw [← krausChannel_recoverChKraus_eq_recoverCh S]
    exact TC.prod_id_map_ofKraus (LC.Ref k) (TC.krausChannel_map _ _)
  rw [hmap, TC.ofKraus_apply, Matrix.mul_sum, Matrix.trace_sum]
  have hterm : ∀ a : Option (TC.Dat k),
      (O * ((recoverChKraus S a ⊗ₖ (1 : CMatrix (LC.Ref k))) * ρ *
        (recoverChKraus S a ⊗ₖ (1 : CMatrix (LC.Ref k)))ᴴ)).trace =
      (((recoverChKraus S a ⊗ₖ (1 : CMatrix (LC.Ref k)))ᴴ *
        (recoverChKraus S a ⊗ₖ (1 : CMatrix (LC.Ref k)))) * (O * ρ)).trace := by
    intro a
    set Ka := recoverChKraus S a ⊗ₖ (1 : CMatrix (LC.Ref k))
    calc (O * (Ka * ρ * Kaᴴ)).trace
        = ((O * Ka) * (ρ * Kaᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Ka * O) * (ρ * Kaᴴ)).trace := by rw [hcomm a]
      _ = ((Ka * (O * ρ)) * Kaᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Kaᴴ * (Ka * (O * ρ))).trace := Matrix.trace_mul_comm _ _
      _ = ((Kaᴴ * Ka) * (O * ρ)).trace := by simp only [Matrix.mul_assoc]
  simp_rw [hterm, ← Matrix.trace_sum, ← Matrix.sum_mul]
  have hcomp : ∑ a : Option (TC.Dat k),
      (recoverChKraus S a ⊗ₖ (1 : CMatrix (LC.Ref k)))ᴴ *
        (recoverChKraus S a ⊗ₖ (1 : CMatrix (LC.Ref k))) = 1 := by
    have h1 : ∀ a : Option (TC.Dat k),
        (recoverChKraus S a ⊗ₖ (1 : CMatrix (LC.Ref k)))ᴴ *
          (recoverChKraus S a ⊗ₖ (1 : CMatrix (LC.Ref k))) =
        ((recoverChKraus S a)ᴴ * recoverChKraus S a) ⊗ₖ (1 : CMatrix (LC.Ref k)) := fun a => by
      simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    simp_rw [h1]
    ext ⟨o₁, r₁⟩ ⟨o₂, r₂⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.sum_mul]
    have hc := congrFun (congrFun (recoverChKraus_complete S) o₁) o₂
    simp only [Matrix.sum_apply] at hc
    rw [hc]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : o₁ = o₂ <;> by_cases h2 : r₁ = r₂ <;> simp [h1, h2]
  rw [hcomp, Matrix.one_mul]

/-- Ideal `-1` parity vanishing for the wrapped low family (`fam1Eq`). -/
theorem idealOut_wrap_fam1Eq_parity {k D : ℕ} (S : TC.Sectors k D)
    {p η : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (π : Bool) (θ : LC.Theta1 k (TC.Dat k)) :
    (TC.lowCorr S π θ * ((2⁻¹ : ℂ) • (1 - LC.parityX S)) * (TC.lowCorr S π θ)ᴴ *
      LC.idealOut
        ((lowCoherentGadget S p hp).wrapIso_isometry _ (LC.boxA1_iso S hp hη θ))
        ((lowCoherentGadget S p hp).wrapIso_isometry _
          (LC.boxB1_iso S hp hη ⟨zero_le_one, le_rfl⟩ θ))
        (LC.basisInput S π)).trace = 0 := by
  let O : CMatrix (ControlTarget D × LC.Ref k) :=
    TC.lowCorr S π θ * ((2⁻¹ : ℂ) • (1 - LC.parityX S)) * (TC.lowCorr S π θ)ᴴ
  have hO_comm : ∀ a : Option (TC.Dat k),
      O * (recoverChKraus S a ⊗ₖ (1 : CMatrix (LC.Ref k))) =
        (recoverChKraus S a ⊗ₖ (1 : CMatrix (LC.Ref k))) * O := by
    intro a
    set Ka := recoverChKraus S a ⊗ₖ (1 : CMatrix (LC.Ref k))
    have hC : TC.lowCorr S π θ * Ka = Ka * TC.lowCorr S π θ := by
      simp only [TC.lowCorr, Ka, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        recoverChKraus_comm_lowCorrOut]
    have hCh : (TC.lowCorr S π θ)ᴴ * Ka = Ka * (TC.lowCorr S π θ)ᴴ := by
      have hu := TC.lowCorr_mem_unitaryGroup S π θ
      have h1 : (TC.lowCorr S π θ)ᴴ * TC.lowCorr S π θ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hu
      have h2 : TC.lowCorr S π θ * (TC.lowCorr S π θ)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hu
      calc (TC.lowCorr S π θ)ᴴ * Ka
          = (TC.lowCorr S π θ)ᴴ * Ka * 1 := (Matrix.mul_one _).symm
        _ = (TC.lowCorr S π θ)ᴴ * (Ka * TC.lowCorr S π θ) * (TC.lowCorr S π θ)ᴴ := by
            rw [← h2]; simp only [Matrix.mul_assoc]
        _ = ((TC.lowCorr S π θ)ᴴ * TC.lowCorr S π θ) * Ka * (TC.lowCorr S π θ)ᴴ := by
            rw [← hC]; simp only [Matrix.mul_assoc]
        _ = Ka * (TC.lowCorr S π θ)ᴴ := by rw [h1, Matrix.one_mul]
    have hX : LC.parityX S * Ka = Ka * LC.parityX S := by
      simp only [LC.parityX, Ka, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        recoverChKraus_comm_outXh]
    have hPm : ((2⁻¹ : ℂ) • (1 - LC.parityX S)) * Ka =
        Ka * ((2⁻¹ : ℂ) • (1 - LC.parityX S)) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, hX]
    calc O * Ka
        = TC.lowCorr S π θ * ((2⁻¹ : ℂ) • (1 - LC.parityX S)) * ((TC.lowCorr S π θ)ᴴ * Ka) := by
            simp only [O, Matrix.mul_assoc]
      _ = TC.lowCorr S π θ * (((2⁻¹ : ℂ) • (1 - LC.parityX S)) * Ka) * (TC.lowCorr S π θ)ᴴ := by
            rw [hCh]; simp only [Matrix.mul_assoc]
      _ = (TC.lowCorr S π θ * Ka) * ((2⁻¹ : ℂ) • (1 - LC.parityX S)) * (TC.lowCorr S π θ)ᴴ := by
            rw [hPm]; simp only [Matrix.mul_assoc]
      _ = Ka * O := by rw [hC]; simp only [O, Matrix.mul_assoc]
  rw [← trace_mul_recoverCh_prod_id S O _ hO_comm]
  -- Show `((recoverCh S).prod id).map (idealOut new) = idealOut old`
  let EA := lowActiveBox S p hp η hη θ.Xh θ.Zh θ.UA
  let EB := lowActiveBox S p hp η hη θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB
  have hr1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsw_new : fullSwitchChannel
      (TC.krausOf ((lowCoherentGadget S p hp).wrapIso (LC.boxA1 S p η θ).iso))
      (TC.krausOf ((lowCoherentGadget S p hp).wrapIso (LC.boxB1 S p η 1 θ).iso))
      (TC.krausOf_complete ((lowCoherentGadget S p hp).wrapIso_isometry _ (LC.boxA1_iso S hp hη θ)))
      (TC.krausOf_complete ((lowCoherentGadget S p hp).wrapIso_isometry _ (LC.boxB1_iso S hp hη hr1 θ))) =
      channelSwitch EA (mixTwoBoxes 1 hr1 EB (Channel.idChannel (Fin D))) := by
    rw [mixTwoBoxes_one]
    exact (switch_eq_of_representatives EA EB _ _
      (lowCoherentGadget_wrapIso_map S hp hη θ.Xh θ.Zh θ.UA).symm
      (lowCoherentGadget_wrapIso_map S hp hη θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).symm).symm
  have hsw_old : fullSwitchChannel
      (TC.krausOf (LC.boxA1 S p η θ).iso)
      (TC.krausOf (LC.boxB1 S p η 1 θ).iso)
      (TC.krausOf_complete (LC.boxA1_iso S hp hη θ))
      (TC.krausOf_complete (LC.boxB1_iso S hp hη hr1 θ)) =
      channelSwitch (oldLowA S hp hη θ) (oldLowB S hp hη hr1 θ) :=
    (switch_eq_of_representatives (oldLowA S hp hη θ) (oldLowB S hp hη hr1 θ) _ _
      (TC.krausChannel_map _ _) (TC.krausChannel_map _ _)).symm
  have hid_eq : ((recoverCh S).prod (Channel.idChannel (LC.Ref k))).map
      (LC.idealOut
        ((lowCoherentGadget S p hp).wrapIso_isometry _ (LC.boxA1_iso S hp hη θ))
        ((lowCoherentGadget S p hp).wrapIso_isometry _ (LC.boxB1_iso S hp hη hr1 θ))
        (LC.basisInput S π)) =
      LC.idealOut (LC.boxA1_iso S hp hη θ) (LC.boxB1_iso S hp hη hr1 θ) (LC.basisInput S π) := by
    unfold LC.idealOut
    rw [hsw_new, hsw_old]
    have hcomp : (((recoverCh S).prod (Channel.idChannel (LC.Ref k))).comp
        ((channelSwitch EA (mixTwoBoxes 1 hr1 EB (Channel.idChannel (Fin D)))).prod
          (Channel.idChannel (LC.Ref k)))) =
        ((recoverCh S).comp (channelSwitch EA (mixTwoBoxes 1 hr1 EB (Channel.idChannel (Fin D))))).prod
          (Channel.idChannel (LC.Ref k)) :=
      (TC.prod_comp_id (LC.Ref k) (recoverCh S) _).symm
    change (((recoverCh S).prod (Channel.idChannel (LC.Ref k))).comp
      ((channelSwitch EA (mixTwoBoxes 1 hr1 EB (Channel.idChannel (Fin D)))).prod
        (Channel.idChannel (LC.Ref k)))).map _ = _
    rw [hcomp]
    have hidR : (Channel.idChannel (LC.Ref k)).map = (LinearMap.id : MatrixMap (LC.Ref k) (LC.Ref k)) :=
      LinearMap.ext TC.idChannel_map_apply
    change MatrixMap.kron
      ((recoverCh S).comp (channelSwitch EA (mixTwoBoxes 1 hr1 EB (Channel.idChannel (Fin D))))).map
      (Channel.idChannel (LC.Ref k)).map _ =
      MatrixMap.kron (channelSwitch (oldLowA S hp hη θ) (oldLowB S hp hη hr1 θ)).map
        (Channel.idChannel (LC.Ref k)).map _
    rw [hidR]
    exact kron_id_eq_of_proj_eq _ _ ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero)
      (fun X => recoverCh_comp_channelSwitch_pathZero S hp hη hp hη hr1 θ EA EB
        (lowActiveBox_realizes S p hp η hη θ.Xh θ.Zh θ.UA)
        (lowActiveBox_realizes S p hp η hη θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB) X)
      (vecMulVec (LC.basisInput S π) (star (LC.basisInput S π)))
      (basisInput_path0_proj S π)
  rw [hid_eq]
  exact TC.lowCorr_ideal_parity S hp hη hp hη hr1 π θ

private theorem flipWire_mul_pathProj_of_ne {k D : ℕ} (S : TC.Sectors k D) {x y z : TC.Path}
    (hxz : x ≠ z) (f : Fin 2) (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    LC.flipWire S x y f R G a b * S.pathProj z = 0 := by
  rw [LC.flipWire, TC.Sectors.pathProj, Finset.sum_mul]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hxz,
    TC.Sectors.coreOp_zero_left]

private theorem pathProj_mul_flipWire_of_ne' {k D : ℕ} (S : TC.Sectors k D) {z x y : TC.Path}
    (hzy : z ≠ y) (f : Fin 2) (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    S.pathProj z * LC.flipWire S x y f R G a b = 0 := by
  rw [LC.flipWire, TC.Sectors.pathProj, Finset.mul_sum]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hzy,
    TC.Sectors.coreOp_zero_left]

private theorem flipWire_mul_unusedProj {k D : ℕ} (S : TC.Sectors k D) (x y : TC.Path) (f : Fin 2)
    (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    LC.flipWire S x y f R G a b * S.unusedProj = 0 := by
  rw [LC.flipWire, Finset.sum_mul]
  refine Finset.sum_eq_zero fun h _ => by simp

private theorem unusedProj_mul_flipWire {k D : ℕ} (S : TC.Sectors k D) (x y : TC.Path) (f : Fin 2)
    (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    S.unusedProj * LC.flipWire S x y f R G a b = 0 := by
  rw [LC.flipWire, Finset.mul_sum]
  refine Finset.sum_eq_zero fun h _ => by simp

private theorem branchA2_mul_pathProj_bot {k D : ℕ} (S : TC.Sectors k D) (p : ℝ) (θ : LC.Theta2 k)
    (b : LC.Lab2 k) :
    LC.branchA2 S p θ b * S.pathProj .bot = if b = .bot then S.pathProj .bot else 0 := by
  cases b with
  | ord f u v =>
    simp [LC.branchA2, Matrix.add_mul,
      flipWire_mul_pathProj_of_ne S (by decide : TC.Path.zero ≠ .bot),
      flipWire_mul_pathProj_of_ne S (by decide : TC.Path.one ≠ .bot)]
  | mark f u v =>
    simp [LC.branchA2, flipWire_mul_pathProj_of_ne S (by decide : TC.Path.zero ≠ .bot)]
  | bot => simp [LC.branchA2]
  | unused => simp [LC.branchA2]

private theorem branchA2_mul_unusedProj {k D : ℕ} (S : TC.Sectors k D) (p : ℝ) (θ : LC.Theta2 k)
    (b : LC.Lab2 k) :
    LC.branchA2 S p θ b * S.unusedProj = if b = .unused then S.unusedProj else 0 := by
  cases b with
  | ord f u v =>
    simp [LC.branchA2, Matrix.add_mul, flipWire_mul_unusedProj]
  | mark f u v =>
    simp [LC.branchA2, flipWire_mul_unusedProj]
  | bot => simp [LC.branchA2]
  | unused => simp [LC.branchA2]

private theorem krausOf_boxA2_mul_pathProj_bot {k D : ℕ} (S : TC.Sectors k D) (p τ : ℝ)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k) (l : LC.Lab2 k) :
    TC.krausOf (LC.boxA2 S p τ H Y θ) l * S.pathProj .bot =
      (if l = .bot then (1 : ℂ) else 0) • S.pathProj .bot := by
  cases l with
  | mark f u v =>
    rw [LC.krausOf_boxA2_mark, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Finset.sum_mul]
    simp_rw [Finset.sum_mul, Matrix.smul_mul, branchA2_mul_pathProj_bot]
    simp
  | ord f u v =>
    rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl, branchA2_mul_pathProj_bot]
    simp
  | bot =>
    rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl, branchA2_mul_pathProj_bot]
    simp
  | unused =>
    rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl, branchA2_mul_pathProj_bot]
    simp

private theorem krausOf_boxA2_mul_unusedProj {k D : ℕ} (S : TC.Sectors k D) (p τ : ℝ)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k) (l : LC.Lab2 k) :
    TC.krausOf (LC.boxA2 S p τ H Y θ) l * S.unusedProj =
      (if l = .unused then (1 : ℂ) else 0) • S.unusedProj := by
  cases l with
  | mark f u v =>
    rw [LC.krausOf_boxA2_mark, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Finset.sum_mul]
    simp_rw [Finset.sum_mul, Matrix.smul_mul, branchA2_mul_unusedProj]
    simp
  | ord f u v =>
    rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl, branchA2_mul_unusedProj]
    simp
  | bot =>
    rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl, branchA2_mul_unusedProj]
    simp
  | unused =>
    rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl, branchA2_mul_unusedProj]
    simp

private theorem krausOf_boxB2_mul_pathProj_bot {k D : ℕ} (S : TC.Sectors k D) (θ : LC.Theta2 k)
    (l : LC.Lab2 k) :
    TC.krausOf (LC.boxB2 S θ) l * S.pathProj .bot =
      (if l = .bot then (1 : ℂ) else 0) • S.pathProj .bot := by
  rw [LC.krausOf_boxB2]
  cases l with
  | ord f u v =>
    simp [LC.branchB2, Matrix.add_mul,
      flipWire_mul_pathProj_of_ne S (by decide : TC.Path.zero ≠ .bot),
      flipWire_mul_pathProj_of_ne S (by decide : TC.Path.one ≠ .bot)]
  | mark _ _ _ => simp [LC.branchB2]
  | bot => simp [LC.branchB2]
  | unused => simp [LC.branchB2]

private theorem krausOf_boxB2_mul_unusedProj {k D : ℕ} (S : TC.Sectors k D) (θ : LC.Theta2 k)
    (l : LC.Lab2 k) :
    TC.krausOf (LC.boxB2 S θ) l * S.unusedProj =
      (if l = .unused then (1 : ℂ) else 0) • S.unusedProj := by
  rw [LC.krausOf_boxB2]
  cases l with
  | ord f u v =>
    simp [LC.branchB2, Matrix.add_mul, flipWire_mul_unusedProj]
  | mark _ _ _ => simp [LC.branchB2]
  | bot => simp [LC.branchB2]
  | unused => simp [LC.branchB2]

private theorem krausOf_boxB2_comm_liveProj {k D : ℕ} (S : TC.Sectors k D) (θ : LC.Theta2 k)
    (l : LC.Lab2 k) :
    TC.krausOf (LC.boxB2 S θ) l * liveProj S = liveProj S * TC.krausOf (LC.boxB2 S θ) l := by
  rw [LC.krausOf_boxB2]
  cases l with
  | ord f u v =>
    have hL : liveProj S = 1 - S.pathProj .bot - S.unusedProj := by
      have h := liveProj_add_bot_add_unused S
      calc liveProj S = liveProj S + S.pathProj .bot + S.unusedProj - S.pathProj .bot -
              S.unusedProj := by abel
        _ = 1 - S.pathProj .bot - S.unusedProj := by rw [h]
    rw [hL, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul]
    have h1 : LC.branchB2 S θ (.ord f u v) * S.pathProj .bot = 0 := by
      simpa [LC.krausOf_boxB2] using krausOf_boxB2_mul_pathProj_bot S θ (.ord f u v)
    have h2 : LC.branchB2 S θ (.ord f u v) * S.unusedProj = 0 := by
      simpa [LC.krausOf_boxB2] using krausOf_boxB2_mul_unusedProj S θ (.ord f u v)
    have h3 : S.pathProj .bot * LC.branchB2 S θ (.ord f u v) = 0 := by
      simp [LC.branchB2, Matrix.mul_add,
        pathProj_mul_flipWire_of_ne' S (by decide : TC.Path.bot ≠ .one),
        pathProj_mul_flipWire_of_ne' S (by decide : TC.Path.bot ≠ .zero)]
    have h4 : S.unusedProj * LC.branchB2 S θ (.ord f u v) = 0 := by
      simp [LC.branchB2, Matrix.mul_add, unusedProj_mul_flipWire]
    rw [h1, h2, h3, h4]
  | mark _ _ _ => simp [LC.branchB2]
  | bot => simp [LC.branchB2]
  | unused => simp [LC.branchB2]

/-- Ideal output equality for the wrapped high family (`fam2`, `p ≠ 0`). -/
theorem idealOut_wrap_fam2_eq {k D : ℕ} (S : TC.Sectors k D)
    {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp0 : p ≠ 0) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (π : Bool) (θ : LC.Theta2 k) :
    LC.idealOut
      ((highCoherentGadget S).wrapIso_isometry _ (LC.boxA2_iso S hp hτ H Y θ))
      ((CoherentGadget.id D).wrapIso_isometry _ (LC.boxB2_iso S θ))
      (LC.basisInput S π) =
    LC.idealOut (LC.boxA2_iso S hp hτ H Y θ) (LC.boxB2_iso S θ) (LC.basisInput S π) := by
  let EA := highActiveBoxA S p hp τ hτ H Y θ
  have hpol : highPolicy p hp = .fromZero p hp := if_neg hp0
  have hE_eq : ∀ X, EA.map X = (oldHighA S hp hτ H Y θ).map (liveProj S * X * liveProj S) +
      incoming S (.fromZero p hp) X + S.unusedProj * X * S.unusedProj := fun X => by
    have := (highActiveBoxA_realizes S p hp τ hτ H Y θ).2 X
    rwa [hpol] at this
  have hsw_split : channelSwitch (oldHighA S hp hτ H Y θ) (oldHighB S θ) =
      ICO.InstrumentCompression.adaptiveChannel (sectorSplitInstr S)
        ![channelSwitch EA (oldHighB S θ), Channel.idChannel _, Channel.idChannel _] := by
    refine channelSwitch_high_split S (oldHighA S hp hτ H Y θ) EA (oldHighB S θ)
      (TC.krausOf (LC.boxA2 S p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
      rfl rfl (.fromZero p hp) hE_eq
      (fun l => if l = .bot then 1 else 0) (fun l => if l = .unused then 1 else 0)
      (fun l => if l = .bot then 1 else 0) (fun l => if l = .unused then 1 else 0)
      (krausOf_boxA2_mul_pathProj_bot S p τ H Y θ)
      (krausOf_boxA2_mul_unusedProj S p τ H Y θ)
      (by simp) (by simp)
      (fun l hl => by
        have hlb : l = .bot := by by_contra h; exact hl (if_neg h)
        subst hlb; rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl]; simp [LC.branchA2])
      (fun l hl => by
        have hlu : l = .unused := by by_contra h; exact hl (if_neg h)
        subst hlu; rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl]; simp [LC.branchA2])
      (krausOf_boxB2_mul_pathProj_bot S θ)
      (krausOf_boxB2_mul_unusedProj S θ)
      (by simp) (by simp)
      (fun l => by cases l <;> simp)
      (krausOf_boxB2_comm_liveProj S θ)
      (fun l hl => by
        have hlb : l = .bot := by by_contra h; exact hl (if_neg h)
        subst hlb; rw [LC.krausOf_boxB2]; simp [LC.branchB2])
      (fun l hl => by
        have hlu : l = .unused := by by_contra h; exact hl (if_neg h)
        subst hlu; rw [LC.krausOf_boxB2]; simp [LC.branchB2])
  have hsw_new : fullSwitchChannel
      (TC.krausOf ((highCoherentGadget S).wrapIso (LC.boxA2 S p τ H Y θ)))
      (TC.krausOf ((CoherentGadget.id D).wrapIso (LC.boxB2 S θ)))
      (TC.krausOf_complete ((highCoherentGadget S).wrapIso_isometry _ (LC.boxA2_iso S hp hτ H Y θ)))
      (TC.krausOf_complete ((CoherentGadget.id D).wrapIso_isometry _ (LC.boxB2_iso S θ))) =
      channelSwitch EA (oldHighB S θ) :=
    (switch_eq_of_representatives EA (oldHighB S θ) _ _
      (highCoherentGadget_wrapIso_map S hp hp0 hτ H Y θ).symm
      ((TC.krausChannel_map _ _).trans (id_wrapIso_map (LC.boxB2 S θ)).symm)).symm
  have hsw_old : fullSwitchChannel
      (TC.krausOf (LC.boxA2 S p τ H Y θ))
      (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.boxA2_iso S hp hτ H Y θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) =
      channelSwitch (oldHighA S hp hτ H Y θ) (oldHighB S θ) :=
    (switch_eq_of_representatives (oldHighA S hp hτ H Y θ) (oldHighB S θ) _ _
      (TC.krausChannel_map _ _) (TC.krausChannel_map _ _)).symm
  unfold LC.idealOut
  rw [hsw_new, hsw_old]
  have hidR : (Channel.idChannel (LC.Ref k)).map = (LinearMap.id : MatrixMap (LC.Ref k) (LC.Ref k)) :=
    LinearMap.ext TC.idChannel_map_apply
  change MatrixMap.kron (channelSwitch EA (oldHighB S θ)).map (Channel.idChannel (LC.Ref k)).map _ =
    MatrixMap.kron (channelSwitch (oldHighA S hp hτ H Y θ) (oldHighB S θ)).map
      (Channel.idChannel (LC.Ref k)).map _
  rw [hidR]
  refine kron_id_eq_of_proj_eq _ _ ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) (fun X => ?_)
    (vecMulVec (LC.basisInput S π) (star (LC.basisInput S π))) (basisInput_path0_proj S π)
  rw [hsw_split]
  symm
  change ICO.InstrumentCompression.adaptiveMap (sectorSplitInstr S)
      ![channelSwitch EA (oldHighB S θ), Channel.idChannel _, Channel.idChannel _]
      (((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) * X * ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero)) = _
  rw [ICO.InstrumentCompression.adaptiveMap_apply, Fin.sum_univ_three]
  simp only [sectorSplitInstr, sectorProj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, TC.idChannel_map_apply,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, conjTranspose_liveProj,
    TC.Sectors.conjTranspose_pathProj, TC.Sectors.conjTranspose_unusedProj]
  have hlive0 : ((1 : CMatrix (Fin 2)) ⊗ₖ liveProj S) * ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) =
      (1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, liveProj, Matrix.add_mul,
      S.pathProj_mul_pathProj_self, S.pathProj_mul_pathProj_of_ne (by decide), add_zero]
  have h0live : ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) * ((1 : CMatrix (Fin 2)) ⊗ₖ liveProj S) =
      (1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, liveProj, Matrix.mul_add,
      S.pathProj_mul_pathProj_self, S.pathProj_mul_pathProj_of_ne (by decide), add_zero]
  have hbot0 : ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .bot) * ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) = 0 := by
    rw [← Matrix.mul_kronecker_mul, S.pathProj_mul_pathProj_of_ne (by decide), Matrix.kronecker_zero]
  have hun0 : ((1 : CMatrix (Fin 2)) ⊗ₖ S.unusedProj) * ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) = 0 := by
    rw [← Matrix.mul_kronecker_mul, S.unusedProj_mul_pathProj, Matrix.kronecker_zero]
  simp only [← Matrix.mul_assoc, hlive0, hbot0, hun0, Matrix.zero_mul, add_zero]
  simp only [Matrix.mul_assoc, h0live]

theorem idealOut_wrap_fam2_eq_of_fam_eq {k D : ℕ} (S : TC.Sectors k D)
    {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp0 : p ≠ 0) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (π : Bool)
    (F : LC.Family D) (hF : F = LC.fam2 S p τ H Y hp hτ) (θ : F.Θ) :
    LC.idealOut
      ((highCoherentGadget S).wrapIso_isometry (F.VA θ) (F.isoA θ))
      ((CoherentGadget.id D).wrapIso_isometry (F.VB θ) (F.isoB θ))
      (LC.basisInput S π) =
    LC.idealOut (F.isoA θ) (F.isoB θ) (LC.basisInput S π) := by
  subst hF
  exact idealOut_wrap_fam2_eq S hp hp0 hτ H Y π θ

/-- Channel-level path-0 error for `P'_low = postComposeProtocol (wrapProtocol ...) (recoverChKraus S)`. -/
theorem pathZeroErrOnFam1_lowWrap {k D q : ℕ} [NeZero D]
    {M : Type} [Fintype M] [DecidableEq M] (S : TC.Sectors k D)
    {p η ε : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    {T : Simulator D q M} {Ckt : Protocol D}
    (hImpl : Ckt.Implements T) (hAcc : AccurateOn T MixedPair ε) :
    TC.PathZeroErrOnFam1 (TC.Dat k)
      (postComposeProtocol
        (wrapProtocol (lowCoherentGadget S p hp) (lowCoherentGadget S p hp) Ckt)
        (recoverChKraus S) (recoverChKraus_complete S))
      S p η p η 1 ε := by
  intro _ _ _ _ hr1 θ R _ _ ω hω
  let GA := lowCoherentGadget S p hp
  let P_wrap := wrapProtocol GA GA Ckt
  let P'_low := postComposeProtocol P_wrap (recoverChKraus S) (recoverChKraus_complete S)
  let EA := lowActiveBox S p hp η hη θ.Xh θ.Zh θ.UA
  let EB := lowActiveBox S p hp η hη θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB
  have hEA_map : EA.map = MatrixMap.ofKraus (GA.wrapKraus (TC.krausOf (LC.boxA1 S p η θ).iso)) := by
    rw [← lowCoherentGadget_wrapIso_map S hp hη θ.Xh θ.Zh θ.UA]
    exact congrArg MatrixMap.ofKraus (GA.krausOf_wrapIso _)
  have hEB_map : EB.map = MatrixMap.ofKraus (GA.wrapKraus (TC.krausOf (LC.boxB1 S p η 1 θ).iso)) := by
    rw [← lowCoherentGadget_wrapIso_map S hp hη θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB]
    exact congrArg MatrixMap.ofKraus (GA.krausOf_wrapIso _)
  have hch_P' : P'_low.channel
      (TC.krausOf (LC.boxA1 S p η θ).iso) (TC.krausOf (LC.boxB1 S p η 1 θ).iso)
      (TC.krausOf_complete (LC.boxA1_iso S hp hη θ))
      (TC.krausOf_complete (LC.boxB1_iso S hp hη hr1 θ)) =
      (recoverCh S).comp (T.channel (EA.prod (Channel.idChannel M)) (EB.prod (Channel.idChannel M))) := by
    rw [postComposeProtocol_channel, krausChannel_recoverChKraus_eq_recoverCh,
      wrapProtocol_channel, hImpl.channel_eq]
    congr 1
    have hA : ICO.AllChannelDilation.oracleChannel (M := M)
        (GA.wrapKraus (TC.krausOf (LC.boxA1 S p η θ).iso))
        (GA.wrapKraus_complete _ (TC.krausOf_complete (LC.boxA1_iso S hp hη θ))) =
        EA.prod (Channel.idChannel M) :=
      (TC.channel_ext (TC.prod_id_map_ofKraus M hEA_map)).symm
    have hB : ICO.AllChannelDilation.oracleChannel (M := M)
        (GA.wrapKraus (TC.krausOf (LC.boxB1 S p η 1 θ).iso))
        (GA.wrapKraus_complete _ (TC.krausOf_complete (LC.boxB1_iso S hp hη hr1 θ))) =
        EB.prod (Channel.idChannel M) :=
      (TC.channel_ext (TC.prod_id_map_ofKraus M hEB_map)).symm
    rw [hA, hB]
  have hch_tree : (lowPathReduceTree S p hp p hp T).channel
      ((oldLowA S hp hη θ).prod (Channel.idChannel (Tag6 D × M)))
      ((oldLowB S hp hη hr1 θ).prod (Channel.idChannel (Tag6 D × M))) =
      (recoverCh S).comp (T.channel (EA.prod (Channel.idChannel M)) (EB.prod (Channel.idChannel M))) := by
    have hgA : (liftTagGadget (M := M) (enc6 S) (dec6 S p hp) false).channel
        ((oldLowA S hp hη θ).prod (Channel.idChannel (Tag6 D × M)))
        ((oldLowB S hp hη hr1 θ).prod (Channel.idChannel (Tag6 D × M))) =
        EA.prod (Channel.idChannel M) := by
      rw [liftTagGadget_channel]
      change (((dec6 S p hp).comp (((oldLowBox S hp hη hr1 θ.Xh θ.Zh θ.UA).prod
        (Channel.idChannel (Tag6 D))).comp (enc6 S))).prod (Channel.idChannel M)) =
        EA.prod (Channel.idChannel M)
      rw [dec6_comp_oldLowBox_one_comp_enc6 S hp hη θ.Xh θ.Zh θ.UA EA
        (lowActiveBox_realizes S p hp η hη θ.Xh θ.Zh θ.UA)]
    have hgB : (liftTagGadget (M := M) (enc6 S) (dec6 S p hp) true).channel
        ((oldLowA S hp hη θ).prod (Channel.idChannel (Tag6 D × M)))
        ((oldLowB S hp hη hr1 θ).prod (Channel.idChannel (Tag6 D × M))) =
        EB.prod (Channel.idChannel M) := by
      rw [liftTagGadget_channel]
      change (((dec6 S p hp).comp (((oldLowBox S hp hη hr1 θ.Yh
        (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).prod
        (Channel.idChannel (Tag6 D))).comp (enc6 S))).prod (Channel.idChannel M)) =
        EB.prod (Channel.idChannel M)
      rw [dec6_comp_oldLowBox_comp_enc6 S hp hη hr1 θ.Yh
        (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB EB
        (lowActiveBox_realizes S p hp η hη θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB),
        mixTwoBoxes_one]
    rw [lowPathReduceTree, TC.mapOut_map, TC.subst_map, hgA, hgB]
  have hsw : fullSwitchChannel
      (TC.krausOf (LC.boxA1 S p η θ).iso) (TC.krausOf (LC.boxB1 S p η 1 θ).iso)
      (TC.krausOf_complete (LC.boxA1_iso S hp hη θ))
      (TC.krausOf_complete (LC.boxB1_iso S hp hη hr1 θ)) =
      channelSwitch (oldLowA S hp hη θ) (oldLowB S hp hη hr1 θ) :=
    (switch_eq_of_representatives (oldLowA S hp hη θ) (oldLowB S hp hη hr1 θ) _ _
      (TC.krausChannel_map _ _) (TC.krausChannel_map _ _)).symm
  change (((P'_low.channel _ _ _ _).prod (Channel.idChannel R)).applyState ω).normalizedTraceDistance
    (((fullSwitchChannel _ _ _ _).prod (Channel.idChannel R)).applyState ω) ≤ ε
  rw [hch_P', ← hch_tree, hsw]
  have hpath := pathZeroAccurate_lowPathReduceTree S hp hη hp hη hr1 θ EA EB
    (lowActiveBox_realizes S p hp η hη θ.Xh θ.Zh θ.UA)
    (lowActiveBox_realizes S p hp η hη θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB) T R ω hω
  rw [mixTwoBoxes_one] at hpath
  exact hpath.trans (hAcc EA EB
    ⟨lowActiveBox_isMixedUnitary S p hp η hη θ.Xh θ.Zh θ.UA,
     lowActiveBox_isMixedUnitary S p hp η hη θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB⟩)

/-- Wrapping `LC.mixA2 S p τ H Y θ` with `highCoherentGadget S` realizes the convex mixture
`mixTwoBoxes (1 / (1 + p)) _ (highActiveBoxA p) (highActiveBoxA 1)`. -/
theorem highCoherentGadget_wrapIso_mixA2_map {k D : ℕ} (S : TC.Sectors k D)
    {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp0 : p ≠ 0) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k) :
    have hw : 1 / (1 + p) ∈ Set.Icc (0 : ℝ) 1 := by
      have h1p : 0 < 1 + p := by linarith [hp.1]
      exact ⟨div_nonneg zero_le_one h1p.le, (div_le_one h1p).mpr (by linarith [hp.1])⟩
    MatrixMap.ofKraus (TC.krausOf
        ((highCoherentGadget S).wrapIso (LC.mixA2 S p τ H Y θ))) =
      (mixTwoBoxes (1 / (1 + p)) hw
        (highActiveBoxA S p hp τ hτ H Y θ)
        (highActiveBoxA S 1 ⟨zero_le_one, le_rfl⟩ τ hτ H Y θ)).map := by
  intro hw
  have h1p : (0 : ℝ) < 1 + p := by linarith [hp.1]
  have hw_sub : 1 - 1 / (1 + p) = p / (1 + p) := by field_simp [h1p.ne']; ring
  let G := highCoherentGadget S
  refine LinearMap.ext fun ρ => ?_
  rw [G.wrapIso_map, mixTwoBoxes_map, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, hw_sub,
    ← highCoherentGadget_wrapIso_map S hp hp0 hτ H Y θ,
    ← highCoherentGadget_wrapIso_map S ⟨zero_le_one, le_rfl⟩ one_ne_zero hτ H Y θ,
    G.wrapIso_map, G.wrapIso_map]
  set W : CMatrix (Fin D × G.Tag) := G.E * ρ * G.Eᴴ
  have hdec : W = ∑ t₁ : G.Tag, ∑ t₂ : G.Tag,
      (Matrix.of fun x y => W (x, t₁) (y, t₂)) ⊗ₖ Matrix.single t₁ t₂ (1 : ℂ) := by
    ext ⟨x, t₁⟩ ⟨y, t₂⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single t₁]
    · rw [Finset.sum_eq_single t₂]
      · simp
      · intro s₂ _ hs2; simp [hs2]
      · intro h; exact absurd (Finset.mem_univ t₂) h
    · intro s₁ _ hs1; exact Finset.sum_eq_zero fun _ _ => by simp [hs1]
    · intro h; exact absurd (Finset.mem_univ t₁) h
  have hkron : (MatrixMap.ofKraus (TC.krausOf (LC.mixA2 S p τ H Y θ))).kron
      (LinearMap.id : MatrixMap G.Tag G.Tag) W =
      ((1 / (1 + p) : ℝ) : ℂ) • (MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S p τ H Y θ))).kron
        (LinearMap.id : MatrixMap G.Tag G.Tag) W +
      ((p / (1 + p) : ℝ) : ℂ) • (MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S 1 τ H Y θ))).kron
        (LinearMap.id : MatrixMap G.Tag G.Tag) W := by
    conv_lhs => rw [hdec]
    conv_rhs => rw [hdec]
    simp only [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
    rw [kron_apply_kron, kron_apply_kron, kron_apply_kron, LinearMap.id_apply,
      LC.channel_mixA2 S hp.1 τ H Y θ]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [LC.markBoxA', LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    ring
  have hidTag : (Channel.idChannel G.Tag).map = (LinearMap.id : MatrixMap G.Tag G.Tag) :=
    LinearMap.ext TC.idChannel_map_apply
  rw [hidTag, hkron, map_add, map_smul, map_smul]

/-- Channel-level `ErrLEOnFam2` for `P'_high = bypassProtocol S (wrapProtocol ...)`. -/
theorem errLEOnFam2_highWrap {k D q : ℕ} [NeZero D]
    {M : Type} [Fintype M] [DecidableEq M] (S : TC.Sectors k D)
    {p ε : ℝ} (hp0 : 0 < p) {T : Simulator D q M} {Ckt : Protocol D}
    (hImpl : Ckt.Implements T) (hAcc : AccurateOn T MixedPair ε) :
    TC.ErrLEOnFam2
      (bypassProtocol S (wrapProtocol (highCoherentGadget S) (CoherentGadget.id D) Ckt))
      S p ε := by
  let GA := highCoherentGadget S
  let GB := CoherentGadget.id D
  let P_wrap := wrapProtocol GA GB Ckt
  let P'_high := bypassProtocol S P_wrap
  have hB_map : ∀ θ : LC.Theta2 k,
      (oldHighB S θ).map = MatrixMap.ofKraus (GB.wrapKraus (TC.krausOf (LC.boxB2 S θ))) := fun θ => by
    have h1 := id_wrapIso_map (LC.boxB2 S θ)
    change MatrixMap.ofKraus (TC.krausOf (LC.boxB2 S θ)) = _
    rw [← h1]
    exact congrArg MatrixMap.ofKraus (GB.krausOf_wrapIso _)
  have hB_mix : ∀ θ : LC.Theta2 k, TD.IsMixedUnitary (oldHighB S θ).map := fun θ => by
    change TD.IsMixedUnitary (krausChannel (TC.krausOf (LC.boxB2 S θ)) _).map
    rw [TC.krausChannel_map]
    exact boxB2_isMixedUnitary S θ
  refine ⟨fun hp τ hτ H Y θ => ?_, fun hp θ => ?_⟩
  · -- Part 1: `boxA2`
    let EA := highActiveBoxA S p hp τ hτ H Y θ
    have hEA_map : EA.map = MatrixMap.ofKraus (GA.wrapKraus (TC.krausOf (LC.boxA2 S p τ H Y θ))) := by
      rw [← highCoherentGadget_wrapIso_map S hp hp0.ne' hτ H Y θ]
      exact congrArg MatrixMap.ofKraus (GA.krausOf_wrapIso _)
    have hch_P' : P'_high.channel
        (TC.krausOf (LC.boxA2 S p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
        (TC.krausOf_complete (LC.boxA2_iso S hp hτ H Y θ))
        (TC.krausOf_complete (LC.boxB2_iso S θ)) =
        ICO.InstrumentCompression.adaptiveChannel (sectorSplitInstr S)
          ![T.channel (EA.prod (Channel.idChannel M)) ((oldHighB S θ).prod (Channel.idChannel M)),
            Channel.idChannel _, Channel.idChannel _] := by
      rw [bypassProtocol_channel, wrapProtocol_channel, hImpl.channel_eq]
      congr 1; funext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        have hA : ICO.AllChannelDilation.oracleChannel (M := M)
            (GA.wrapKraus (TC.krausOf (LC.boxA2 S p τ H Y θ)))
            (GA.wrapKraus_complete _ (TC.krausOf_complete (LC.boxA2_iso S hp hτ H Y θ))) =
            EA.prod (Channel.idChannel M) :=
          (TC.channel_ext (TC.prod_id_map_ofKraus M hEA_map)).symm
        have hB : ICO.AllChannelDilation.oracleChannel (M := M)
            (GB.wrapKraus (TC.krausOf (LC.boxB2 S θ)))
            (GB.wrapKraus_complete _ (TC.krausOf_complete (LC.boxB2_iso S θ))) =
            (oldHighB S θ).prod (Channel.idChannel M) :=
          (TC.channel_ext (TC.prod_id_map_ofKraus M (hB_map θ))).symm
        rw [hA, hB]
      · rfl
      · rfl
    have hch_tree : (highReduceTreeAdapt S T).channel
        ((oldHighA S hp hτ H Y θ).prod (Channel.idChannel M))
        ((oldHighB S θ).prod (Channel.idChannel M)) =
        ICO.InstrumentCompression.adaptiveChannel (sectorSplitInstr S)
          ![T.channel (EA.prod (Channel.idChannel M)) ((oldHighB S θ).prod (Channel.idChannel M)),
            Channel.idChannel _, Channel.idChannel _] := by
      have hpol : highPolicy p hp = .fromZero p hp := if_neg hp0.ne'
      have hE_eq : ∀ X, EA.map X = (oldHighA S hp hτ H Y θ).map (liveProj S * X * liveProj S) +
          incoming S (.fromZero p hp) X + S.unusedProj * X * S.unusedProj := fun X => by
        have := (highActiveBoxA_realizes S p hp τ hτ H Y θ).2 X
        rwa [hpol] at this
      have hgA := highGadgetA_adapt_channel S M (oldHighA S hp hτ H Y θ) (oldHighB S θ) hp
        (trace_bot_oldHighA_single S hp hτ H Y θ) EA hE_eq
      have hgB : (idGadgetB D M).channel
          ((oldHighA S hp hτ H Y θ).prod (Channel.idChannel M))
          ((oldHighB S θ).prod (Channel.idChannel M)) =
          (oldHighB S θ).prod (Channel.idChannel M) := by
        rw [idGadgetB, TC.tree_query_channel, TC.tree_stop_channel, TC.idChannel_comp]; rfl
      rw [highReduceTreeAdapt, TC.tree_node_channel]
      congr 1; funext i; fin_cases i
      · change (TC.subst (highGadgetA_adapt S M) (idGadgetB D M) T).channel _ _ = _
        rw [TC.subst_map, hgA, hgB]; rfl
      · rfl
      · rfl
    have hsw : fullSwitchChannel
        (TC.krausOf (LC.boxA2 S p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
        (TC.krausOf_complete (LC.boxA2_iso S hp hτ H Y θ))
        (TC.krausOf_complete (LC.boxB2_iso S θ)) =
        channelSwitch (oldHighA S hp hτ H Y θ) (oldHighB S θ) :=
      (switch_eq_of_representatives (oldHighA S hp hτ H Y θ) (oldHighB S θ) _ _
        (TC.krausChannel_map _ _) (TC.krausChannel_map _ _)).symm
    change (P'_high.channel _ _ _ _).diamondTraceDistance (fullSwitchChannel _ _ _ _) ≤ ε
    rw [hch_P', ← hch_tree, hsw]
    exact (channelError_highReduceTreeAdapt_boxA2_v2 S hp hp0.ne' hτ H Y θ T).trans
      (hAcc EA (oldHighB S θ) ⟨highActiveBoxA_isMixedUnitary S p hp τ hτ H Y θ, hB_mix θ⟩)
  · -- Part 2: `mixA2` at `τ = 0, H = 0, Y = 0`
    have hτ0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h1p : (0 : ℝ) < 1 + p := by linarith [hp.1]
    have hw : 1 / (1 + p) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg zero_le_one h1p.le, (div_le_one h1p).mpr (by linarith [hp.1])⟩
    let Ep := highActiveBoxA S p hp 0 hτ0 0 0 θ
    let E1 := highActiveBoxA S 1 ⟨zero_le_one, le_rfl⟩ 0 hτ0 0 0 θ
    let Emix := mixTwoBoxes (1 / (1 + p)) hw Ep E1
    have hEmix_map : Emix.map =
        MatrixMap.ofKraus (GA.wrapKraus (TC.krausOf (LC.mixA2 S p 0 0 0 θ))) := by
      rw [← highCoherentGadget_wrapIso_mixA2_map S hp hp0.ne' hτ0 0 0 θ]
      exact congrArg MatrixMap.ofKraus (GA.krausOf_wrapIso _)
    have hch_P' : P'_high.channel
        (TC.krausOf (LC.mixA2 S p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ))
        (TC.krausOf_complete (LC.mixA2_iso S hp hτ0 0 0 θ))
        (TC.krausOf_complete (LC.boxB2_iso S θ)) =
        ICO.InstrumentCompression.adaptiveChannel (sectorSplitInstr S)
          ![T.channel (Emix.prod (Channel.idChannel M)) ((oldHighB S θ).prod (Channel.idChannel M)),
            Channel.idChannel _, Channel.idChannel _] := by
      rw [bypassProtocol_channel, wrapProtocol_channel, hImpl.channel_eq]
      congr 1; funext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        have hA : ICO.AllChannelDilation.oracleChannel (M := M)
            (GA.wrapKraus (TC.krausOf (LC.mixA2 S p 0 0 0 θ)))
            (GA.wrapKraus_complete _ (TC.krausOf_complete (LC.mixA2_iso S hp hτ0 0 0 θ))) =
            Emix.prod (Channel.idChannel M) :=
          (TC.channel_ext (TC.prod_id_map_ofKraus M hEmix_map)).symm
        have hB : ICO.AllChannelDilation.oracleChannel (M := M)
            (GB.wrapKraus (TC.krausOf (LC.boxB2 S θ)))
            (GB.wrapKraus_complete _ (TC.krausOf_complete (LC.boxB2_iso S θ))) =
            (oldHighB S θ).prod (Channel.idChannel M) :=
          (TC.channel_ext (TC.prod_id_map_ofKraus M (hB_map θ))).symm
        rw [hA, hB]
      · rfl
      · rfl
    have hch_tree : (highReduceTreeAdapt S T).channel
        ((oldMixHighA S hp hτ0 0 0 θ).prod (Channel.idChannel M))
        ((oldHighB S θ).prod (Channel.idChannel M)) =
        ICO.InstrumentCompression.adaptiveChannel (sectorSplitInstr S)
          ![T.channel (Emix.prod (Channel.idChannel M)) ((oldHighB S θ).prod (Channel.idChannel M)),
            Channel.idChannel _, Channel.idChannel _] := by
      let qm : ℝ := 2 * p / (1 + p)
      have hqm : qm ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (by linarith [hp.1]) h1p.le, ?_⟩
        rw [div_le_one h1p]; linarith [hp.2]
      have hw_sub : 1 - 1 / (1 + p) = p / (1 + p) := by field_simp [h1p.ne']; ring
      have hEmix_eq : ∀ X, Emix.map X = (oldMixHighA S hp hτ0 0 0 θ).map (liveProj S * X * liveProj S) +
          incoming S (.fromZero qm hqm) X + S.unusedProj * X * S.unusedProj := by
        intro X
        have h1 := (highActiveBoxA_realizes S p hp 0 hτ0 0 0 θ).2 X
        have h2 := (highActiveBoxA_realizes S 1 ⟨zero_le_one, le_rfl⟩ 0 hτ0 0 0 θ).2 X
        rw [highPolicy, if_neg hp0.ne'] at h1
        rw [highPolicy, if_neg one_ne_zero] at h2
        have hmix_old : (oldMixHighA S hp hτ0 0 0 θ).map (liveProj S * X * liveProj S) =
            ((1 / (1 + p) : ℝ) : ℂ) •
              MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S p 0 0 0 θ)) (liveProj S * X * liveProj S) +
            ((p / (1 + p) : ℝ) : ℂ) •
              MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S 1 0 0 0 θ)) (liveProj S * X * liveProj S) := by
          change MatrixMap.ofKraus (TC.krausOf (LC.mixA2 S p 0 0 0 θ)) _ = _
          rw [LC.channel_mixA2 S hp.1 0 0 0 θ]; rfl
        have hinc_mix :
            ((1 / (1 + p) : ℝ) : ℂ) • incoming S (.fromZero p hp) X +
              ((p / (1 + p) : ℝ) : ℂ) • incoming S (.fromZero 1 ⟨zero_le_one, le_rfl⟩) X =
            incoming S (.fromZero qm hqm) X := by
          simp only [incoming]
          rw [smul_comm ((1 / (1 + p) : ℝ) : ℂ), smul_comm ((p / (1 + p) : ℝ) : ℂ), ← smul_add]
          congr 1
          rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
          have h1c : ((1 / (1 + p) : ℝ) : ℂ) * (p : ℂ) +
              ((p / (1 + p) : ℝ) : ℂ) * ((1 : ℝ) : ℂ) = (qm : ℂ) := by
            exact_mod_cast (show (1 / (1 + p)) * p + (p / (1 + p)) * 1 = qm by
              simp only [qm]; field_simp [h1p.ne']; ring)
          have h2c : ((1 / (1 + p) : ℝ) : ℂ) * ((1 - p : ℝ) : ℂ) +
              ((p / (1 + p) : ℝ) : ℂ) * ((1 - 1 : ℝ) : ℂ) = ((1 - qm : ℝ) : ℂ) := by
            exact_mod_cast (show (1 / (1 + p)) * (1 - p) + (p / (1 + p)) * (1 - 1) = 1 - qm by
              simp only [qm]; field_simp [h1p.ne']; ring)
          rw [show (((1 / (1 + p) : ℝ) : ℂ) * (p : ℂ)) • S.pathProj .one +
              (((1 / (1 + p) : ℝ) : ℂ) * ((1 - p : ℝ) : ℂ)) • S.pathProj .bot +
              ((((p / (1 + p) : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) • S.pathProj .one +
                (((p / (1 + p) : ℝ) : ℂ) * ((1 - 1 : ℝ) : ℂ)) • S.pathProj .bot) =
              (((1 / (1 + p) : ℝ) : ℂ) * (p : ℂ) + ((p / (1 + p) : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) •
                S.pathProj .one +
              (((1 / (1 + p) : ℝ) : ℂ) * ((1 - p : ℝ) : ℂ) +
                ((p / (1 + p) : ℝ) : ℂ) * ((1 - 1 : ℝ) : ℂ)) • S.pathProj .bot by
                rw [add_smul, add_smul]; abel]
          rw [h1c, h2c]
        have hun_mix :
            ((1 / (1 + p) : ℝ) : ℂ) • (S.unusedProj * X * S.unusedProj) +
              ((p / (1 + p) : ℝ) : ℂ) • (S.unusedProj * X * S.unusedProj) =
            S.unusedProj * X * S.unusedProj := by
          rw [← add_smul, ← Complex.ofReal_add]
          have hs : 1 / (1 + p) + p / (1 + p) = 1 := by rw [← add_div, div_self h1p.ne']
          rw [hs, Complex.ofReal_one, one_smul]
        change (mixTwoBoxes (1 / (1 + p)) hw Ep E1).map X = _
        rw [mixTwoBoxes_map, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          hw_sub, h1, h2, hmix_old, smul_add, smul_add, smul_add, smul_add]
        calc _ = (((1 / (1 + p) : ℝ) : ℂ) •
                MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S p 0 0 0 θ)) (liveProj S * X * liveProj S) +
              ((p / (1 + p) : ℝ) : ℂ) •
                MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S 1 0 0 0 θ)) (liveProj S * X * liveProj S)) +
              (((1 / (1 + p) : ℝ) : ℂ) • incoming S (.fromZero p hp) X +
               ((p / (1 + p) : ℝ) : ℂ) • incoming S (.fromZero 1 ⟨zero_le_one, le_rfl⟩) X) +
              (((1 / (1 + p) : ℝ) : ℂ) • (S.unusedProj * X * S.unusedProj) +
               ((p / (1 + p) : ℝ) : ℂ) • (S.unusedProj * X * S.unusedProj)) := by
                dsimp only [liveProj]; abel
          _ = _ := by rw [hinc_mix, hun_mix]
      have hprob : (S.pathProj .bot *
          (oldMixHighA S hp hτ0 0 0 θ).map
            (Matrix.single (S.lvl .zero 0 0) (S.lvl .zero 0 0) 1)).trace = (qm : ℂ) := by
        have hmix_map : (oldMixHighA S hp hτ0 0 0 θ).map
            (Matrix.single (S.lvl .zero 0 0) (S.lvl .zero 0 0) 1) =
            ((1 / (1 + p) : ℝ) : ℂ) •
              (oldHighA S hp hτ0 0 0 θ).map (Matrix.single (S.lvl .zero 0 0) (S.lvl .zero 0 0) 1) +
            ((p / (1 + p) : ℝ) : ℂ) •
              (oldHighA S ⟨zero_le_one, le_rfl⟩ hτ0 0 0 θ).map
                (Matrix.single (S.lvl .zero 0 0) (S.lvl .zero 0 0) 1) := by
          change MatrixMap.ofKraus (TC.krausOf (LC.mixA2 S p 0 0 0 θ)) _ = _
          rw [LC.channel_mixA2 S hp.1 0 0 0 θ]; rfl
        rw [hmix_map, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
          Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
          trace_bot_oldHighA_single S hp hτ0 0 0 θ,
          trace_bot_oldHighA_single S ⟨zero_le_one, le_rfl⟩ hτ0 0 0 θ]
        norm_cast; simp only [qm]; field_simp [h1p.ne']; ring
      have hgA := highGadgetA_adapt_channel S M (oldMixHighA S hp hτ0 0 0 θ) (oldHighB S θ) hqm
        hprob Emix hEmix_eq
      have hgB : (idGadgetB D M).channel
          ((oldMixHighA S hp hτ0 0 0 θ).prod (Channel.idChannel M))
          ((oldHighB S θ).prod (Channel.idChannel M)) =
          (oldHighB S θ).prod (Channel.idChannel M) := by
        rw [idGadgetB, TC.tree_query_channel, TC.tree_stop_channel, TC.idChannel_comp]; rfl
      rw [highReduceTreeAdapt, TC.tree_node_channel]
      congr 1; funext i; fin_cases i
      · change (TC.subst (highGadgetA_adapt S M) (idGadgetB D M) T).channel _ _ = _
        rw [TC.subst_map, hgA, hgB]; rfl
      · rfl
      · rfl
    have hsw : fullSwitchChannel
        (TC.krausOf (LC.mixA2 S p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ))
        (TC.krausOf_complete (LC.mixA2_iso S hp hτ0 0 0 θ))
        (TC.krausOf_complete (LC.boxB2_iso S θ)) =
        channelSwitch (oldMixHighA S hp hτ0 0 0 θ) (oldHighB S θ) :=
      (switch_eq_of_representatives (oldMixHighA S hp hτ0 0 0 θ) (oldHighB S θ) _ _
        (TC.krausChannel_map _ _) (TC.krausChannel_map _ _)).symm
    change (P'_high.channel _ _ _ _).diamondTraceDistance (fullSwitchChannel _ _ _ _) ≤ ε
    rw [hch_P', ← hch_tree, hsw]
    exact (channelError_highReduceTreeAdapt_mixA2_v2 S hp hp0.ne' hτ0 0 0 θ T).trans
      (hAcc Emix (oldHighB S θ)
        ⟨mixTwoBoxes_isMixedUnitary _ _
          (highActiveBoxA_isMixedUnitary S p hp 0 hτ0 0 0 θ)
          (highActiveBoxA_isMixedUnitary S 1 ⟨zero_le_one, le_rfl⟩ 0 hτ0 0 0 θ),
         hB_mix θ⟩)

/-- Pull back a Low scaled `LowTest` instance from `P'_low` to `Ckt`. -/
theorem pullback_low_instance {k D : ℕ} [NeZero D] (S : TC.Sectors k D)
    {p η : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (Ckt : Protocol D) (π : Bool)
    (T_low : TC.LowTest S p η
      (postComposeProtocol
        (wrapProtocol (lowCoherentGadget S p hp) (lowCoherentGadget S p hp) Ckt)
        (recoverChKraus S) (recoverChKraus_complete S)) π)
    (c : ℝ) :
    let GA := lowCoherentGadget S p hp
    let P_wrap := wrapProtocol GA GA Ckt
    let P'_low := postComposeProtocol P_wrap (recoverChKraus S) (recoverChKraus_complete S)
    let I' : TC.CenteredTestInstance S P'_low :=
      (T_low.toCenteredTestInstance hp hη hp hη ⟨zero_le_one, le_rfl⟩).smul c
    ∃ I : TC.CenteredTestInstance S Ckt,
      I.fam = CoherentGadget.wrapFamily GA GA (LC.fam1Eq S p η hp hη) ∧
      I.mean = I'.mean ∧ I.normD ≤ I'.normD ∧ I.normM ≤ I'.normM := by
  intro GA P_wrap P'_low I'
  haveI : Nonempty P'_low.Mem := nonempty_mem_of_protocol P'_low
  let W_post := postIsoMat P_wrap (recoverChKraus S) (recoverChKraus_complete S)
    (R := LC.Ref k) (LA := I'.fam.LA) (LB := I'.fam.LB)
  let W_wrap := wrapIsoMat GA GA Ckt
    (R := LC.Ref k) (LA := I'.fam.LA) (LB := I'.fam.LB)
  let W := W_post * W_wrap
  have hW_iso : Wᴴ * W = 1 := by
    calc (W_post * W_wrap)ᴴ * (W_post * W_wrap)
        = W_wrapᴴ * (W_postᴴ * W_post) * W_wrap := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = W_wrapᴴ * W_wrap := by rw [postIsoMat_iso, Matrix.mul_one]
      _ = 1 := wrapIsoMat_iso GA GA Ckt
  have hW_out : ∀ (T : CMatrix (ControlTarget D)) (Q : CMatrix (LC.Ref k)),
      (∀ a, T * recoverChKraus S a = recoverChKraus S a * T) →
      LC.outRefOp P'_low I'.fam.LA I'.fam.LB (T ⊗ₖ Q) * W =
      W * LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GA.Anc) (T ⊗ₖ Q) := by
    intro T Q hcomm
    calc LC.outRefOp P'_low I'.fam.LA I'.fam.LB (T ⊗ₖ Q) * (W_post * W_wrap)
        = (LC.outRefOp P'_low I'.fam.LA I'.fam.LB (T ⊗ₖ Q) * W_post) * W_wrap :=
            (Matrix.mul_assoc _ _ _).symm
      _ = W_post * (LC.outRefOp P_wrap I'.fam.LA I'.fam.LB (T ⊗ₖ Q) * W_wrap) := by
          rw [postIsoMat_outRefOp_of_comm P_wrap (recoverChKraus S) (recoverChKraus_complete S)
            T Q hcomm, Matrix.mul_assoc]
      _ = (W_post * W_wrap) * LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GA.Anc) (T ⊗ₖ Q) := by
          rw [wrapIsoMat_outRefOp GA GA Ckt, Matrix.mul_assoc]
  exact pullback_centeredTestInstance_of_isometry GA GA Ckt P'_low rfl (fun _ => rfl) I' W
    hW_iso
    (fun θ => by
      change (W_post * W_wrap) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, wrapIsoMat_final GA GA Ckt, postIsoMat_final])
    (fun α θ => by
      change (W_post * W_wrap) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, wrapIsoMat_derivFinal GA GA Ckt, postIsoMat_derivFinal])
    (fun α t θ => by
      calc (W_post * W_wrap)ᴴ * LC.lift P'_low (I'.back.coeff α t θ) * (W_post * W_wrap)
          = W_wrapᴴ * (W_postᴴ * LC.lift P'_low (I'.back.coeff α t θ) * W_post) * W_wrap := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = W_wrapᴴ * LC.lift P_wrap (I'.back.coeff α t θ) * W_wrap := by rw [postIsoMat_lift]
        _ = LC.lift Ckt (pullbackTest (AncA := GA.Anc) (AncB := GA.Anc) (I'.back.coeff α t θ)) :=
              wrapIsoMat_lift GA GA Ckt _)
    (fun θ => hW_out (TC.lowCorrOut S π θ) 1 (recoverChKraus_comm_lowCorrOut S π θ))
    (fun H => hW_out _ 1 (recoverChKraus_comm_lowGenOut S π H.1))
    (hW_out ((1 : CMatrix (Fin 2)) ⊗ₖ S.Zh) (LC.refQubitOp k !![1, 0; 0, -1])
      (recoverChKraus_comm_outZh S))
    (fun θ => idealOut_wrap_fam1Eq_parity S hp hη π θ)

/-- Pull back a High `CenteredTestInstance` from `P'_high` to `Ckt`. -/
theorem pullback_high_instance {k D : ℕ} [NeZero D] (S : TC.Sectors k D)
    {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp0 : p ≠ 0) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (Ckt : Protocol D)
    (I' : TC.CenteredTestInstance S
      (bypassProtocol S (wrapProtocol (highCoherentGadget S) (CoherentGadget.id D) Ckt)))
    (hIfam : I'.fam = LC.fam2 S p τ H Y hp hτ) :
    ∃ I : TC.CenteredTestInstance S Ckt,
      I.fam = CoherentGadget.wrapFamily (highCoherentGadget S) (CoherentGadget.id D)
        (LC.fam2 S p τ H Y hp hτ) ∧
      I.mean = I'.mean ∧ I.normD ≤ I'.normD ∧ I.normM ≤ I'.normM := by
  let GA := highCoherentGadget S
  let GB := CoherentGadget.id D
  let P_wrap := wrapProtocol GA GB Ckt
  let P'_high := bypassProtocol S P_wrap
  haveI : Nonempty P'_high.Mem := nonempty_mem_of_protocol P'_high
  let W_byp := bypassIsoMat S P_wrap (R := LC.Ref k) (LA := I'.fam.LA) (LB := I'.fam.LB)
  let W_wrap := wrapIsoMat GA GB Ckt (R := LC.Ref k) (LA := I'.fam.LA) (LB := I'.fam.LB)
  let W := W_byp * W_wrap
  have hW_iso : Wᴴ * W = 1 := by
    calc (W_byp * W_wrap)ᴴ * (W_byp * W_wrap)
        = W_wrapᴴ * (W_bypᴴ * W_byp) * W_wrap := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = W_wrapᴴ * W_wrap := by rw [bypassIsoMat_iso, Matrix.mul_one]
      _ = 1 := wrapIsoMat_iso GA GB Ckt
  have hlive_ψ : ∀ (i : ControlTarget D) (r : LC.Ref k),
      ¬ (S.path i.2 = some .zero ∨ S.path i.2 = some .one) →
      LC.basisInput S I'.π (i, r) = 0 := fun i r h =>
    basisInput_eq_zero_of_ne_path_zero S I'.π i r (fun h0 => h (Or.inl h0))
  have hW_out : ∀ O : CMatrix (ControlTarget D × LC.Ref k),
      LC.outRefOp P'_high I'.fam.LA I'.fam.LB O * W =
      W * LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) O := fun O => by
    calc LC.outRefOp P'_high I'.fam.LA I'.fam.LB O * (W_byp * W_wrap)
        = (LC.outRefOp P'_high I'.fam.LA I'.fam.LB O * W_byp) * W_wrap :=
            (Matrix.mul_assoc _ _ _).symm
      _ = W_byp * (LC.outRefOp P_wrap I'.fam.LA I'.fam.LB O * W_wrap) := by
          rw [bypassIsoMat_outRefOp S P_wrap O, Matrix.mul_assoc]
      _ = (W_byp * W_wrap) * LC.outRefOp Ckt (I'.fam.LA × GA.Anc) (I'.fam.LB × GB.Anc) O := by
          rw [wrapIsoMat_outRefOp GA GB Ckt O, Matrix.mul_assoc]
  obtain ⟨I, hfam, hmean, hD, hM⟩ := pullback_centeredTestInstance_of_isometry GA GB Ckt P'_high
    rfl (fun _ => rfl) I' W hW_iso
    (fun θ => by
      change (W_byp * W_wrap) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, wrapIsoMat_final GA GB Ckt,
        bypassIsoMat_final_of_live S P_wrap _ _ _ hlive_ψ])
    (fun α θ => by
      change (W_byp * W_wrap) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, wrapIsoMat_derivFinal GA GB Ckt,
        bypassIsoMat_derivFinal_of_live S P_wrap _ _ _ _ _ hlive_ψ])
    (fun α t θ => by
      calc (W_byp * W_wrap)ᴴ * LC.lift P'_high (I'.back.coeff α t θ) * (W_byp * W_wrap)
          = W_wrapᴴ * (W_bypᴴ * LC.lift P'_high (I'.back.coeff α t θ) * W_byp) * W_wrap := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = W_wrapᴴ * LC.lift P_wrap (I'.back.coeff α t θ) * W_wrap := by rw [bypassIsoMat_lift]
        _ = LC.lift Ckt (pullbackTest (AncA := GA.Anc) (AncB := GB.Anc) (I'.back.coeff α t θ)) :=
              wrapIsoMat_lift GA GB Ckt _)
    (fun θ => hW_out (I'.back.corr θ))
    (fun α => hW_out (I'.back.gen α))
    (hW_out (LC.parityZ S))
    (fun θ => by
      rw [idealOut_wrap_fam2_eq_of_fam_eq S hp hp0 hτ H Y I'.π I'.fam hIfam θ]
      exact I'.back.ideal_parity θ)
  exact ⟨I, hfam.trans (congrArg (CoherentGadget.wrapFamily GA GB) hIfam), hmean, hD, hM⟩

/-! ### 4.4: Final assembly of v2 Lemma 8 (`backward_mixed_target : BackwardMixedTarget`) -/

/-- **v2 Lemma 8 (`BackwardMixedTarget`)**: exact `6 · 2^k ≤ D` mixed-unitary backward
centered-test construction for any simulator `T` accurate on `MixedPair`! -/
theorem backward_mixed_target : BackwardMixedTarget := by
  obtain ⟨δ₁, γ₁, α₁, c₀₁, κ₁, C₁, n₉, hδ₁, hδ₁1, hγ₁, hγ₁1, hα₁, hα₁1, hc₀₁, hκ₁, hC₁, h9main⟩ :=
    LApp.lemma9StatementOn_of_pathZero PBT.portBound
  obtain ⟨δ₂, c₂, C₂, n₂, hδ₂, hδ₂half, hc₂, hC₂, hreg2⟩ :=
    LApp.Haar.regime2_instance
  let c₁ : ℝ := min (c₀₁ * δ₁ * γ₁ ^ 2) ((κ₁ * δ₁ / (4 * C₁)) ^ 2)
  have hc₁ : 0 < c₁ := lt_min (by positivity) (by positivity)
  let κ₁' : ℝ := κ₁ / 2
  have hκ₁' : 0 < κ₁' := half_pos hκ₁
  let C₁' : ℝ := C₁ / δ₁
  have hC₁' : 0 < C₁' := div_pos hC₁ hδ₁
  have hα₁3_pos : 0 < α₁ ^ 3 := pow_pos hα₁ 3
  have hα₁3_le_one : α₁ ^ 3 ≤ 1 := pow_le_one₀ hα₁.le hα₁1
  have hA : 1 ≤ 1 / α₁ := (one_le_div hα₁).mpr hα₁1
  refine ⟨max n₉ n₂, min c₁ (α₁ ^ 3 * c₂), min κ₁' ((3 : ℝ) / 64), max C₁' C₂, 1 / α₁,
    lt_min hc₁ (mul_pos hα₁3_pos hc₂), lt_min hκ₁' (by norm_num),
    lt_of_lt_of_le hC₁' (le_max_left _ _), hA, ?_⟩
  intro k D _ hD hn q M _ _ T ε hε hAcc hsmall
  have hn₉ : n₉ ≤ 2 ^ k := (le_max_left _ _).trans hn
  have hn₂ : n₂ ≤ 2 ^ k := (le_max_right _ _).trans hn
  let S := TC.Sectors.std hD
  let m₀ : ℕ := max q (4 ^ k)
  let b : ℝ := (m₀ : ℝ) / (4 : ℝ) ^ k
  have hm₀_eq : (m₀ : ℝ) = b * (4 : ℝ) ^ k := LC.LCLemma4Aux.paddedCalls_eq_mul q k
  have hb1 : (1 : ℝ) ≤ b := LC.LCLemma4Aux.paddedRatio_ge_one q k
  have hbpos : 0 < b := lt_of_lt_of_le one_pos hb1
  have hm₀_nonneg : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀
  have hb32_nonneg : 0 ≤ b ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hbpos.le _
  -- Shared helper for High and Middle regimes
  have hHighStep : ∀ (b' : ℝ) (m' : ℕ),
      (2 : ℝ) ^ k ≤ b' → (m' : ℝ) = b' * (4 : ℝ) ^ k →
      q ≤ m' → b' ^ 3 * ε ≤ c₂ →
      ∃ (Ckt : Protocol D) (I : TC.CenteredTestInstance S Ckt),
        Ckt.Alternating m' ∧ Ckt.Implements T ∧ FamilyIn I.fam MixedPair ∧
        (3 : ℝ) / 64 ≤ I.mean ∧ I.normD + I.normM ≤ C₂ * b' ^ ((3 : ℝ) / 2) := by
    intro b' m' hb' hm' hqm' hsmall'
    have hb'pos : 0 < b' := lt_of_lt_of_le (by positivity) hb'
    have hb'1 : (1 : ℝ) ≤ b' := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hb'
    have hp0 : 0 < δ₂ / b' ^ 2 := div_pos hδ₂ (pow_pos hb'pos 2)
    have hpIcc : δ₂ / b' ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hp0.le, ((div_le_self hδ₂.le (one_le_pow₀ hb'1)).trans hδ₂half).trans (by norm_num)⟩
    have hτ0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨Ckt, hAlt, hImpl⟩ := TC.schedule_exists T m' hqm'
    let P'_high := bypassProtocol S (wrapProtocol (highCoherentGadget S) (CoherentGadget.id D) Ckt)
    have hAlt' : P'_high.Alternating m' := hAlt
    have hP' : TC.ErrLEOnFam2 P'_high S (δ₂ / b' ^ 2) ε :=
      errLEOnFam2_highWrap S hp0 hImpl hAcc
    obtain ⟨I', -, hIfam, hmean', hnorm'⟩ :=
      hreg2 k D hD hn₂ b' m' hb' hm' P'_high hAlt' ε hP' hsmall'
    obtain ⟨I, hfam, hmean, hDle, hMle⟩ :=
      pullback_high_instance S hpIcc hp0.ne' hτ0 0 0 Ckt I' (hIfam hpIcc)
    refine ⟨Ckt, I, hAlt, hImpl, ?_, hmean'.trans_eq hmean.symm, (add_le_add hDle hMle).trans hnorm'⟩
    rw [hfam]
    exact wrapFamily_fam2_in_mixedPair S hpIcc hp0.ne' hτ0 0 0
  by_cases hlow : b ≤ α₁ * (2 : ℝ) ^ k
  · -- Case 1: Low range (`1 ≤ b ≤ α₁ · 2^k`)
    obtain ⟨Ckt, hAlt, hImpl⟩ := TC.schedule_exists T m₀ (le_max_left q (4 ^ k))
    have hp : δ₁ / b ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hδ₁.le hbpos.le, div_le_one_of_le₀ (hδ₁1.trans hb1) hbpos.le⟩
    have hη : γ₁ / b ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hγ₁.le hbpos.le, div_le_one_of_le₀ (hγ₁1.trans hb1) hbpos.le⟩
    have hr1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    let GA := lowCoherentGadget S (δ₁ / b) hp
    let P'_low := postComposeProtocol (wrapProtocol GA GA Ckt)
      (recoverChKraus S) (recoverChKraus_complete S)
    have hAlt' : P'_low.Alternating m₀ := hAlt
    have hP' : TC.PathZeroErrOnFam1 (TC.Dat k) P'_low S (δ₁ / b) (γ₁ / b) (δ₁ / b) (γ₁ / b) 1 ε :=
      pathZeroErrOnFam1_lowWrap S hp hη hImpl hAcc
    have hsmall1 : b ^ 3 * ε ≤ c₁ := hsmall.trans (min_le_left _ _)
    have hε_le : ε ≤ c₀₁ * δ₁ * γ₁ ^ 2 / b ^ 3 := by
      rw [le_div_iff₀ (pow_pos hbpos 3), mul_comm]
      exact hsmall1.trans (min_le_left _ _)
    obtain ⟨π, T_low, hmean, hnorm⟩ :=
      h9main k D hD hn₉ b m₀ hb1 hlow hm₀_eq P'_low hAlt' ε hε hP' hε_le
    have hsmall_inst : 2 * Real.sqrt ε * (C₁ * Real.sqrt b) ≤ (κ₁ / 2) * (δ₁ / b) := by
      have hsq_b : b ^ 3 * ε ≤ (κ₁ * δ₁ / (4 * C₁)) ^ 2 := hsmall1.trans (min_le_right _ _)
      have hsq : (2 * Real.sqrt ε * (C₁ * Real.sqrt b)) ^ 2 ≤ ((κ₁ / 2) * (δ₁ / b)) ^ 2 := by
        have hl : (2 * Real.sqrt ε * (C₁ * Real.sqrt b)) ^ 2 =
            4 * C₁ ^ 2 / b ^ 2 * (b ^ 3 * ε) := by
          rw [show (2 * Real.sqrt ε * (C₁ * Real.sqrt b)) ^ 2 =
              4 * C₁ ^ 2 * (Real.sqrt ε ^ 2 * Real.sqrt b ^ 2) by ring,
            Real.sq_sqrt hε, Real.sq_sqrt hbpos.le]
          field_simp [hbpos.ne']
        have hr' : 4 * C₁ ^ 2 / b ^ 2 * (κ₁ * δ₁ / (4 * C₁)) ^ 2 = ((κ₁ / 2) * (δ₁ / b)) ^ 2 := by
          field_simp [hC₁.ne', hbpos.ne']; ring
        rw [hl, ← hr']
        exact mul_le_mul_of_nonneg_left hsq_b (by positivity)
      exact le_of_sq_le_sq hsq (by positivity)
    have hsc := TC.scaled_instance_of_lowTest2_of_pathZero hp hη hp hη hr1 T_low hP'
      (div_pos hδ₁ hbpos) hmean hnorm hsmall_inst
    have hsc_norm :
        ((T_low.toCenteredTestInstance hp hη hp hη hr1).smul (δ₁ / b)⁻¹).normD +
        ((T_low.toCenteredTestInstance hp hη hp hη hr1).smul (δ₁ / b)⁻¹).normM ≤
        C₁' * b ^ ((3 : ℝ) / 2) := by
      refine hsc.2.trans (le_of_eq ?_)
      rw [← TC.TCParamsAux.mul_sqrt_self_eq_rpow hbpos.le]
      change C₁ * Real.sqrt b / (δ₁ / b) = (C₁ / δ₁) * (b * Real.sqrt b)
      field_simp [hδ₁.ne', hbpos.ne']
    obtain ⟨I, hfam, hImean, hID, hIM⟩ :=
      pullback_low_instance S hp hη Ckt π T_low (δ₁ / b)⁻¹
    refine ⟨m₀, Ckt, I, le_rfl, le_mul_of_one_le_left hm₀_nonneg hA, hAlt, hImpl, ?_,
      (min_le_left _ _).trans (hsc.1.trans_eq hImean.symm), ?_⟩
    · rw [hfam]
      exact wrapFamily_fam1Eq_in_mixedPair S hp hη
    · exact ((add_le_add hID hIM).trans hsc_norm).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hb32_nonneg)
  · push Not at hlow
    by_cases hhigh : (2 : ℝ) ^ k ≤ b
    · -- Case 2: High range (`2^k ≤ b`)
      have hsmall2 : b ^ 3 * ε ≤ c₂ :=
        (hsmall.trans (min_le_right _ _)).trans (mul_le_of_le_one_left hc₂.le hα₁3_le_one)
      obtain ⟨Ckt, I, hAlt, hImpl, hmix, hmean, hnorm⟩ :=
        hHighStep b m₀ hhigh hm₀_eq (le_max_left q (4 ^ k)) hsmall2
      refine ⟨m₀, Ckt, I, le_rfl, le_mul_of_one_le_left hm₀_nonneg hA, hAlt, hImpl, hmix,
        (min_le_right _ _).trans hmean, ?_⟩
      exact hnorm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hb32_nonneg)
    · -- Case 3: Middle range (`α₁ · 2^k < b < 2^k`), padded to `m' = 2^k · 4^k`
      push Not at hhigh
      let m' : ℕ := 2 ^ k * 4 ^ k
      obtain ⟨hm', hm'A⟩ := LC.LCLemma4Aux.middle_pad_le hα₁ hlow hhigh
      have hsmall' : ((2 : ℝ) ^ k) ^ 3 * ε ≤ c₂ :=
        LC.LCLemma4Aux.middle_pad_cube_mul_le hα₁ (by positivity) hε hlow
          (hsmall.trans (min_le_right _ _))
      have hm'_eq : (m' : ℝ) = (2 : ℝ) ^ k * (4 : ℝ) ^ k := by
        simp only [m']; push_cast; rfl
      have hratio : (m' : ℝ) / (4 : ℝ) ^ k = (2 : ℝ) ^ k := by
        rw [hm'_eq, mul_div_cancel_right₀ _ (by positivity)]
      obtain ⟨Ckt, I, hAlt, hImpl, hmix, hmean, hnorm⟩ :=
        hHighStep ((2 : ℝ) ^ k) m' le_rfl hm'_eq ((le_max_left q (4 ^ k)).trans hm') hsmall'
      refine ⟨m', Ckt, I, hm', hm'A, hAlt, hImpl, hmix, (min_le_right _ _).trans hmean, ?_⟩
      rw [hratio]
      exact hnorm.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))

end BackwardMixed

end

end Indefinite.V2
