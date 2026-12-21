import Indefinite.LAppSeparateLarge
import Indefinite.LAppSeparate
import Indefinite.V2RecordMinimumSeparate
import Indefinite.V2SepLow
import Indefinite.V2SepHigh

/-!
# From path-only tests to the minimax value at separate query budgets

A single padding and relabelling scheme covers both budget regimes. The
large-dimension reduction takes their protocol estimates directly. The
bounded-dimensional argument and the upper construction remain unchanged.
-/

set_option autoImplicit false

open Matrix QIT

namespace Indefinite.V2
noncomputable section

namespace PathSeparate

open LApp

/-- Low-budget protocol estimate, including the choice of the cutoff. -/
abbrev Low : Prop :=
  ∃ (cs : TC.LowConsts) (c_low : ℝ) (n_low : ℕ), 0 < c_low ∧
    ∀ (k d MA MB : ℕ) [NeZero d], 6 * 2 ^ k ≤ d → n_low ≤ 2 ^ k → MA ≤ MB →
      Sep.β k MA ≤ cs.α * 2 ^ k / 2 ∧ Sep.β k MA * Sep.b k MB ≤ 4 ^ k →
      ∀ (P : TC.Protocol d (Fin 2 × Fin d) (Fin 2 × Fin d)),
        P.CountLE (Sep.slotsA k MA) (Sep.slotsB k MB) →
        ∀ ε : ℝ, P.ErrLE ε →
        c_low / (Sep.β k MA * Sep.b k MB ^ 2) ≤ ε

/-- High-budget protocol estimate uniform in the low-budget cutoff. -/
abbrev High : Prop :=
  ∃ (c_high : ℝ) (n_high : ℕ), 0 < c_high ∧
    ∀ {α : ℝ}, 0 < α → α ≤ 1 →
      ∀ (k d MA MB : ℕ) [NeZero d], 6 * 2 ^ k ≤ d → n_high ≤ 2 ^ k → MA ≤ MB →
        ((4 : ℝ) ^ k < Sep.β k MA * Sep.b k MB ∨ α * 2 ^ k / 2 < Sep.β k MA) →
        ∀ (P : TC.Protocol d (Fin 2 × Fin d) (Fin 2 × Fin d)),
          P.CountLE (Sep.slotsA k MA) (Sep.slotsB k MB) →
          ∀ ε : ℝ, P.ErrLE ε →
          c_high * (α / 2) ^ 3 / (Sep.β k MA * Sep.b k MB ^ 2) ≤ ε

/-- Choose one constant and threshold before the dimension, the two path caps
and the adaptive strategy. The resulting witness can depend on that strategy. -/
theorem large (low : Low) (high : High) : TC.SeparateLargeStatement := by
  obtain ⟨cs, cL, nL, hcL, hL⟩ := low
  obtain ⟨cH, nH, hcH, hH⟩ := high
  let cR : ℝ := min cL (cH * (cs.α / 2) ^ 3)
  let n₀ : ℕ := max (max nL nH) 1
  have hn₀ : 1 ≤ n₀ := le_max_right _ _
  have hcR : 0 < cR := lt_min hcL (mul_pos hcH (pow_pos (half_pos cs.α_pos) 3))
  let c : ℝ := cR / (2 * Sep.C_f)
  have hc : 0 < c := div_pos hcR (mul_pos two_pos Sep.C_f_pos)
  have hlt : c * Sep.C_f < cR := by
    have : c * Sep.C_f = cR / 2 := by
      dsimp only [c]
      field_simp [Sep.C_f_pos.ne']
    linarith
  refine ⟨c, 12 * n₀, hc, ?_⟩
  intro d MA MB _ hd h1 hAB q M _ _ tree hA hB
  let k := TC.chooseK d
  obtain ⟨hfit, hd', hn⟩ := Sep.dims (d := d) (n₀ := n₀) hd (by omega)
  refine LAppSeparateLargeAux.exists_pair_of_forall_errLE (k := k) tree hc.le hlt hd'.le ?_
  intro ε hT
  obtain ⟨P, hcount, hε⟩ :=
    LAppSeparateLargeAux.exists_protocol_padded_errLE (k := k) tree hA hB h1 hAB hT
  have hnL : nL ≤ 2 ^ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hnH : nH ≤ 2 ^ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hden : 0 ≤ Sep.β k MA * Sep.b k MB ^ 2 := (Sep.β_mul_b_sq_pos k MA MB).le
  rcases Sep.regime_split cs.α k MA MB with hlow | hhigh
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) hden).trans
      (hL k d MA MB hfit hnL hAB hlow P hcount ε hε)
  · exact (div_le_div_of_nonneg_right (min_le_right _ _) hden).trans
      (hH cs.α_pos cs.α_le_one k d MA MB hfit hnH hAB hhigh P hcount ε hε)

/-- Quantifying over all dimensions after adjoining the bounded-dimensional case. -/
abbrev Lower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (d MA MB : ℕ) [NeZero d], 2 ≤ d → 1 ≤ MA → MA ≤ MB →
    ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
      (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
      TC.boxCalls false tree ≤ MA → TC.boxCalls true tree ≤ MB →
      ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : DecidableEq J)
        (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 ≤
          TC.simulationError tree A B hA hB

/-- The same adversarial witness, expressed directly as an ordered pair
of channels and evaluated using half the diamond norm. -/
abbrev ChannelLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (d MA MB : ℕ) [NeZero d], 2 ≤ d → 1 ≤ MA → MA ≤ MB →
    ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator d q M),
      TC.boxCalls false T ≤ MA → TC.boxCalls true T ≤ MB →
      ∃ A B : Box d, c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 ≤
        channelError T A B

theorem channels (h : Lower) : ChannelLower := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, ?_⟩
  intro d MA MB _ hd hMA hAB q M _ _ T hA hB
  obtain ⟨I, J, _, _, _, _, K, L, hK, hL, hbad⟩ := h d MA MB hd hMA hAB T hA hB
  refine ⟨ICO.EmbeddingChannels.krausChannel K hK, ICO.EmbeddingChannels.krausChannel L hL, ?_⟩
  rw [error_eq_of_representatives T _ _ K L (TC.krausChannel_map K hK) (TC.krausChannel_map L hL)]
  exact hbad

/-- A strategy-specific witness lower-bounds the infimum of the worst-case
errors. No optimizer or attainment of the supremum is required. -/
theorem minimax (h : ChannelLower) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (d MA MB : ℕ) [NeZero d], 2 ≤ d → 1 ≤ MA → MA ≤ MB →
        c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 ≤
          simulationMinimaxError d MA MB ∧
        simulationMinimaxError d MA MB ≤
          C * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 := by
  obtain ⟨c, hc, hlower⟩ := h
  obtain ⟨C, hupper⟩ := TC.separate_budgets_upper'
  refine ⟨c, max C 1, hc, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro d MA MB _ hd hMA hAB
  constructor
  · apply (le_simulationMinimaxError_iff _).mpr
    intro k N _ _ T hA hB
    obtain ⟨A, B, hbad⟩ := hlower d MA MB hd hMA hAB T hA hB
    exact hbad.trans (channelError_le_worstCase T A B)
  · obtain ⟨k, N, _, _, T, hA, hB, hT⟩ := hupper d MA MB hd hMA hAB
    refine (simulationMinimaxError_le T hA hB).trans ?_
    have hW := (simulationWorstCaseError_le_iff T _).mpr ((simulation_all_channels_iff T _).mpr hT)
    refine hW.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact mul_le_mul_of_nonneg_right (le_max_left C 1) (le_min zero_le_one (by positivity))

end PathSeparate

/-- Large dimensions, supplied by the two path-only test families. -/
theorem separateLarge_from_paths : TC.SeparateLargeStatement :=
  PathSeparate.large regime_low_sep_from_paths regime_high_sep_from_paths

/-- The all-dimensional witness lower bound with both path caps. -/
theorem separate_budgets_lower_from_paths :
    ∃ c : ℝ, 0 < c ∧ ∀ (d MA MB : ℕ) [NeZero d], 2 ≤ d → 1 ≤ MA → MA ≤ MB →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
        TC.boxCalls false tree ≤ MA → TC.boxCalls true tree ≤ MB →
        ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : DecidableEq J)
          (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 ≤
            TC.simulationError tree A B hA hB :=
  LApp.separate_budgets_lower_of separateLarge_from_paths

/-- The path-budget witness as an actual channel pair for the given simulator. -/
theorem separate_channels_lower_from_paths :
    ∃ c : ℝ, 0 < c ∧ ∀ (d MA MB : ℕ) [NeZero d], 2 ≤ d → 1 ≤ MA → MA ≤ MB →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator d q M),
        TC.boxCalls false T ≤ MA → TC.boxCalls true T ≤ MB →
        ∃ A B : Box d, c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 ≤
          channelError T A B :=
  PathSeparate.channels separate_budgets_lower_from_paths

/-- Theorem 3 with the lower bound derived from the path-only tests. -/
theorem simulationMinimaxError_bounds_from_paths :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (d MA MB : ℕ) [NeZero d], 2 ≤ d → 1 ≤ MA → MA ≤ MB →
        c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 ≤
          simulationMinimaxError d MA MB ∧
        simulationMinimaxError d MA MB ≤
          C * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 :=
  PathSeparate.minimax separate_channels_lower_from_paths

end
end Indefinite.V2
