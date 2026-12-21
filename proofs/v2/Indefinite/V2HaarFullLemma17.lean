import Indefinite.V2HaarFullTransfer
import Indefinite.V2HaarFullClosed
import Indefinite.V2HaarFullFinite
import Indefinite.V2HaarFullScoreBoth
import Indefinite.V2HaarFullMark

/-!
# The path-only weighted tests of Lemma 17

This version uses the identity on the entire returned control. The order
requested at the input determines the correction on both output blocks.
The marked observable, both ordered-pair observables, and all the derivative
coefficients are compressed against one joint record. Only the score requires
an accuracy hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Full
noncomputable section

attribute [local instance] coeffContinuousENorm

variable {k D : ℕ} [NeZero D]

/-- All three norm estimates are independent of the protocol's accuracy. -/
theorem norm_bounds (HP : TC.HighParams lemma10Consts k) (he : HP.β = HP.b)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hc : P.CountLE HP.m HP.ℓ)
    (S : TC.Sectors k D) (hk : 2 ≤ k) (i₀ : TC.Dat k) :
    let x := tests P S HP.a i₀
    normW S HP.p x ≤ lemma10C * Real.sqrt (HP.p * HP.b) ∧
    normSecond S HP.p x ≤ lemma10C * (HP.b * Real.sqrt HP.β) ∧
    normFirst S HP.p x ≤ lemma10C * (HP.b * Real.sqrt HP.β) := by
  let w := lemma10C * Real.sqrt (HP.p * HP.b)
  let u := lemma10C * (HP.b * Real.sqrt HP.β)
  have ht := norm_set (P := P) S HP.p w u
  exact tests_mem_closed P S HP hk lemma10Consts_lam_le_8 hc i₀ ht.2
    (fun des => norm_bounds_finite HP he P hc S des hk)

/-- Score estimate for every alternating or adaptive protocol obeying the
two budgets. Both returned-control sectors are retained. -/
theorem score_ge :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (_ : P.CountLE HP.m HP.ℓ)
      (S : TC.Sectors k D) {ε : ℝ} (_ : TC.ErrLEOnFam2 P S HP.p ε)
      (_ : ε ≤ lemma10C0 / (HP.β * HP.b ^ 2)),
      n₀ ≤ 2 ^ k → ∀ i₀ : TC.Dat k, HP.p / 2 ≤ aStar S HP.p (tests P S HP.a i₀) := by
  obtain ⟨n₀, h⟩ := weightedScoreBoth_ge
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
    (score_set (P := P) S HP.p (HP.p / 2)).2 ?_
  intro des
  change HP.p / 2 ≤ aStar S HP.p
    (ofWeight (Sampled.highWeightData P S HP des hk lemma10Consts_lam_le_8 hc))
  rw [aStar_eq HP P hc S des hk]
  exact h HP P hc S hP he hn' des

/-- **Weighted tests, Lemma 17.** The score and the three sums of norms use
one explicit Haar integral. Its integrability is part of the conclusion.
The bounds are uniform in the protocol, hidden dimension and reference column. -/
theorem lemma17 :
    ∃ n₀ : ℕ, ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₀ ≤ 2 ^ k →
    ∀ (b : ℝ) (m : ℕ), (2 : ℝ) ^ k ≤ b → (m : ℝ) = b * 4 ^ k →
    ∀ (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
    ∀ ε : ℝ, 0 ≤ ε → TC.ErrLEOnFam2 P (TC.Sectors.std hD) (lemma10Consts.δ / b ^ 2) ε →
      ε ≤ lemma10C0 / b ^ 3 →
    ∀ i₀ : TC.Dat k,
      let S := TC.Sectors.std hD
      let p := lemma10Consts.δ / b ^ 2
      let a := lemma10Consts.lam / (b * 2 ^ k)
      let x := tests P S a i₀
      Integrable (kernel P S a) (Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)) ∧
      p / 2 ≤ aStar S p x ∧
      normW S p x ≤ lemma10C * Real.sqrt (p * b) ∧
      normSecond S p x ≤ lemma10C * b ^ ((3 : ℝ) / 2) ∧
      normFirst S p x ≤ lemma10C * b ^ ((3 : ℝ) / 2) := by
  obtain ⟨n₀, hn₀⟩ := score_ge
  refine ⟨max n₀ 4, ?_⟩
  intro k D _ hD hn b m hb hm P hAlt ε _ hP he i₀ S p a x
  have hn' : n₀ ≤ 2 ^ k := (le_max_left _ _).trans hn
  have h4 : 4 ≤ 2 ^ k := (le_max_right _ _).trans hn
  have hk : 2 ≤ k := by
    by_contra! hlt
    interval_cases k <;> norm_num at h4
  let HP := TC.HighParams.equal lemma10Consts k b m hb hm
  have he' : ε ≤ lemma10C0 / (HP.β * HP.b ^ 2) := by
    rw [show HP.β * HP.b ^ 2 = b ^ 3 from TC.HighParams.equal_βb2]
    exact he
  have hp : HP.p = p := TC.HighParams.equal_p
  have hP' : TC.ErrLEOnFam2 P S HP.p ε := by rw [hp]; exact hP
  have hscore := hn₀ HP P hAlt.countLE S hP' he' hn' i₀
  have hnrm := norm_bounds HP rfl P hAlt.countLE S hk i₀
  have hb0 : (0 : ℝ) ≤ b := (by positivity : (0 : ℝ) ≤ 2 ^ k).trans hb
  have h32 : HP.b * Real.sqrt HP.β = b ^ ((3 : ℝ) / 2) :=
    TC.TCParamsAux.mul_sqrt_self_eq_rpow hb0
  rw [hp] at hscore
  dsimp only at hnrm
  rw [hp, h32] at hnrm
  exact ⟨tests_integrable P S HP lemma10Consts_lam_le_8 hAlt.countLE i₀,
    hscore, hnrm⟩

end
end Indefinite.LApp.Haar.Full
