import Indefinite.V2HaarUnequalTransfer
import Indefinite.V2HaarUnequalNorms
import Indefinite.V2HaarNormSet

/-!
# Haar tests when only the longer input list supports sampling

Here A denotes the longer, marked list after exchanging box names as in the
unequal-budget appendix. Both boxes still contribute to one pooled output list.
On the shorter input list the operator-valued inverse uses past unsampled wires.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Unequal

noncomputable section

/-- For every protocol and sector, all three variation bounds hold without
any protocol accuracy requirement. -/
theorem haar_norm_bounds {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hc : P.CountLE HP.m HP.ℓ)
    (S : TC.Sectors k D) (i₀ : TC.Dat k) (hk : 2 ≤ k) :
    let x := tests P S HP i₀
    x.normW S HP.p ≤ lemma10C * Real.sqrt (HP.p * HP.b) ∧
      x.normSecond S HP.p ≤ lemma10C * (HP.b * Real.sqrt HP.β) ∧
      x.normFirst S HP.p ≤ lemma10C * (HP.b * Real.sqrt HP.β) := by
  obtain ⟨hcv, hcl⟩ := Coeff.norm_set (P := P) S HP.p
    (lemma10C * Real.sqrt (HP.p * HP.b)) (lemma10C * (HP.b * Real.sqrt HP.β))
  exact tests_mem P S HP hk lemma10Consts_lam_le_8 hc i₀ hcv hcl
    (fun des => norm_bounds HP P hc S des hk)

/-- The calibrated score and all three variation estimates for one common Haar record. -/
theorem weighted_tests :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (_ : P.CountLE HP.m HP.ℓ)
      (S : TC.Sectors k D) {ε : ℝ} (_ : 0 ≤ ε) (_ : TC.ErrLEOnFam2 P S HP.p ε)
      (_ : ε ≤ lemma10C0 / (HP.β * HP.b ^ 2)),
      (n₀ : ℝ) ≤ (2 : ℝ) ^ k →
      ∀ i₀ : TC.Dat k,
      Coeff.Good S HP.p (lemma10C * Real.sqrt (HP.p * HP.b))
        (lemma10C * (HP.b * Real.sqrt HP.β)) (tests P S HP i₀) := by
  obtain ⟨n₀, hn⟩ := LApp.lemma10_concrete_design
  refine ⟨n₀, ?_⟩
  intro k D _ HP P hc S ε hε hP hεb hn₀ i₀
  have h := hn HP P hc S hε hP hεb hn₀
  obtain ⟨hk, _⟩ := h (Design.std (TC.Dat k))
  refine tests_mem P S HP hk lemma10Consts_lam_le_8 hc i₀
    (Coeff.convex_good (P := P) S HP.p (lemma10C * Real.sqrt (HP.p * HP.b))
      (lemma10C * (HP.b * Real.sqrt HP.β)))
    (Coeff.isClosed_good (P := P) S HP.p (lemma10C * Real.sqrt (HP.p * HP.b))
      (lemma10C * (HP.b * Real.sqrt HP.β))) ?_
  intro des
  obtain ⟨_, W, rfl, _, _, _, _, _, hscore, hw, hu, hvg⟩ := h des
  exact ⟨hscore, hw, hu, hvg⟩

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
      p / 2 ≤ x.aStar S p ∧
        x.normW S p ≤ lemma10C * Real.sqrt (p * b) ∧
        x.normSecond S p ≤ lemma10C * (b * Real.sqrt β) ∧
        x.normFirst S p ≤ lemma10C * (b * Real.sqrt β) := by
  obtain ⟨n₀, hn⟩ := weighted_tests
  refine ⟨n₀, ?_⟩
  intro k D _ β b m ℓ hb hN hβ hβb hm hℓ P hc S ε hε hP hεb hn₀ i₀
  let HP : TC.HighParams lemma10Consts k := ⟨β, b, m, ℓ, hb, hN, hβ, hβb, hm, hℓ⟩
  exact hn HP P hc S hε hP hεb (by exact_mod_cast hn₀) i₀

end

end Indefinite.LApp.Haar.Unequal
