import Indefinite.V2HaarFullUnequalTransfer
import Indefinite.V2HaarFullUnequalFinite
import Indefinite.V2HaarFullClosed
import Indefinite.V2HaarFullScoreBoth
import Indefinite.V2HaarFullMarkBase

/-!
# Weighted tests for unequal budgets with path-only projectors

The long list and the pooled output share the classical record. The short list
uses the transferred input inverse. Both values of the returned control enter
the output projections and the order-specific corrections. The score and all
three norm bounds refer to one integral of these seven compressed coefficients.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Full.Unequal

noncomputable section

attribute [local instance] coeffContinuousENorm

/-- The norm estimates do not require a protocol accuracy hypothesis. -/
theorem haar_norm_bounds {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hc : P.CountLE HP.m HP.ℓ)
    (S : TC.Sectors k D) (i₀ : TC.Dat k) (hk : 2 ≤ k) :
    let x := tests P S HP i₀
    Full.normW S HP.p x ≤ lemma10C * Real.sqrt (HP.p * HP.b) ∧
      Full.normSecond S HP.p x ≤ lemma10C * (HP.b * Real.sqrt HP.β) ∧
      Full.normFirst S HP.p x ≤ lemma10C * (HP.b * Real.sqrt HP.β) := by
  have h := Full.norm_set (P := P) S HP.p (lemma10C * Real.sqrt (HP.p * HP.b))
    (lemma10C * (HP.b * Real.sqrt HP.β))
  exact tests_mem_closed P S HP hk lemma10Consts_lam_le_8 hc i₀ h.2
    (fun des => norm_bounds_finite HP P hc S des hk)

/-- The score lower bound uses both returned control values. -/
theorem score_ge :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (_ : P.CountLE HP.m HP.ℓ)
      (S : TC.Sectors k D) {ε : ℝ} (_ : TC.ErrLEOnFam2 P S HP.p ε)
      (_ : ε ≤ lemma10C0 / (HP.β * HP.b ^ 2)),
      n₀ ≤ 2 ^ k → ∀ i₀ : TC.Dat k, HP.p / 2 ≤ Full.aStar S HP.p (tests P S HP i₀) := by
  obtain ⟨n₀, h⟩ := Full.weightedScoreBoth_ge
  refine ⟨max n₀ 4, ?_⟩
  intro k D _ HP P hc S ε hP he hn i₀
  have h4 : 4 ≤ 2 ^ k := (le_max_right _ _).trans hn
  have hk : 2 ≤ k := by
    by_contra! hlt
    interval_cases k <;> norm_num at h4
  have hn' : (n₀ : ℝ) ≤ (2 : ℝ) ^ k := by
    have hh : n₀ ≤ 2 ^ k := (le_max_left _ _).trans hn
    exact_mod_cast hh
  refine tests_mem_closed P S HP hk lemma10Consts_lam_le_8 hc i₀
    (Full.score_set (P := P) S HP.p (HP.p / 2)).2 ?_
  intro des
  change HP.p / 2 ≤ Full.aStar S HP.p
    (Full.ofWeight (LApp.highWeightData P S HP des hk lemma10Consts_lam_le_8 hc))
  rw [Full.aStar_eq_unequal HP P hc S des hk]
  exact h HP P hc S hP he hn' des

/-- The same Bochner integral is integrable and satisfies all four estimates. -/
theorem weighted_tests_integrable :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (_ : P.CountLE HP.m HP.ℓ)
      (S : TC.Sectors k D) {ε : ℝ} (_ : TC.ErrLEOnFam2 P S HP.p ε)
      (_ : ε ≤ lemma10C0 / (HP.β * HP.b ^ 2)), n₀ ≤ 2 ^ k → ∀ i₀ : TC.Dat k,
      Integrable (kernel P S (lemma10Consts.lam / HP.β) HP.a)
          (Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)) ∧
        Full.Good S HP.p (lemma10C * Real.sqrt (HP.p * HP.b))
          (lemma10C * (HP.b * Real.sqrt HP.β)) (tests P S HP i₀) := by
  obtain ⟨n₀, hs⟩ := score_ge
  refine ⟨max n₀ 4, ?_⟩
  intro k D _ HP P hc S ε hP he hn i₀
  have h4 : 4 ≤ 2 ^ k := (le_max_right _ _).trans hn
  have hk : 2 ≤ k := by
    by_contra! hlt
    interval_cases k <;> norm_num at h4
  exact ⟨integrable_kernel P S HP hc lemma10Consts_lam_le_8 i₀,
    hs HP P hc S hP he ((le_max_left _ _).trans hn) i₀, haar_norm_bounds HP P hc S i₀ hk⟩

/-- The calibrated score and all three variation estimates for one common Haar record. -/
theorem weighted_tests :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (_ : P.CountLE HP.m HP.ℓ)
      (S : TC.Sectors k D) {ε : ℝ} (_ : 0 ≤ ε) (_ : TC.ErrLEOnFam2 P S HP.p ε)
      (_ : ε ≤ lemma10C0 / (HP.β * HP.b ^ 2)),
      (n₀ : ℝ) ≤ (2 : ℝ) ^ k → ∀ i₀ : TC.Dat k,
      Full.Good S HP.p (lemma10C * Real.sqrt (HP.p * HP.b))
        (lemma10C * (HP.b * Real.sqrt HP.β)) (tests P S HP i₀) := by
  obtain ⟨n₀, h⟩ := weighted_tests_integrable
  refine ⟨n₀, ?_⟩
  intro k D _ HP P hc S ε _ hP he hn i₀
  exact (h HP P hc S hP he (by exact_mod_cast hn) i₀).2

/-- The four estimates with the manuscript parameters exposed. Here m = b n²,
ℓ = β n², n = 2^k, and the shared mark probability is δ/(βb). -/
theorem weighted_tests_explicit :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (β b : ℝ) (m ℓ : ℕ),
      (2 : ℝ) ^ k ≤ b → (4 : ℝ) ^ k ≤ β * b → 1 ≤ β → β ≤ b →
      (m : ℝ) = b * 4 ^ k → (ℓ : ℝ) = β * 4 ^ k →
      ∀ (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.CountLE m ℓ →
      ∀ (S : TC.Sectors k D) (ε : ℝ), 0 ≤ ε →
      TC.ErrLEOnFam2 P S (lemma10Consts.δ / (β * b)) ε →
      ε ≤ lemma10C0 / (β * b ^ 2) → n₀ ≤ 2 ^ k → ∀ i₀ : TC.Dat k,
      let p := lemma10Consts.δ / (β * b)
      let x := ∫ u, kernel P S (lemma10Consts.lam / β) (lemma10Consts.lam / (b * 2 ^ k)) u
        ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)
      p / 2 ≤ Full.aStar S p x ∧
        Full.normW S p x ≤ lemma10C * Real.sqrt (p * b) ∧
        Full.normSecond S p x ≤ lemma10C * (b * Real.sqrt β) ∧
        Full.normFirst S p x ≤ lemma10C * (b * Real.sqrt β) := by
  obtain ⟨n₀, hn⟩ := weighted_tests
  refine ⟨n₀, ?_⟩
  intro k D _ β b m ℓ hb hN hβ hβb hm hℓ P hc S ε hε hP hεb hn₀ i₀
  let HP : TC.HighParams lemma10Consts k := ⟨β, b, m, ℓ, hb, hN, hβ, hβb, hm, hℓ⟩
  exact hn HP P hc S hε hP hεb (by exact_mod_cast hn₀) i₀

end

end Indefinite.LApp.Haar.Full.Unequal
