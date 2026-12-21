import Indefinite.V2HaarDeterministicTests
import Indefinite.V2HaarNormSet
import Indefinite.V2HaarFinite

/-!
# Lemma 17 of the second manuscript, with the continuous measurement

Here `n = 2^k` and `N = 4^k`. Each box is used `m = bN` times in alternating
order, with `b ≥ n`. The common branch mask chooses which ordinary calls
are measured. Each active input and output wire is measured in an independent
Haar direction. The entire joint test is compressed in `tests`.

The norm estimates also hold for arbitrary protocols within the two budgets
without any simulation accuracy assumption. Only the score uses that assumption.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar
noncomputable section

attribute [local instance] coeffContinuousENorm

variable {k D : ℕ} [NeZero D]

/-- All three norm estimates are independent of the protocol's accuracy. -/
theorem norm_bounds (HP : TC.HighParams lemma10Consts k) (he : HP.β = HP.b)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hc : P.CountLE HP.m HP.ℓ)
    (S : TC.Sectors k D) (hk : 2 ≤ k) (i₀ : TC.Dat k) :
    let x := tests P S HP.a i₀
    x.normW S HP.p ≤ lemma10C * Real.sqrt (HP.p * HP.b) ∧
    x.normSecond S HP.p ≤ lemma10C * (HP.b * Real.sqrt HP.β) ∧
    x.normFirst S HP.p ≤ lemma10C * (HP.b * Real.sqrt HP.β) := by
  let w := lemma10C * Real.sqrt (HP.p * HP.b)
  let u := lemma10C * (HP.b * Real.sqrt HP.β)
  have ht := Coeff.norm_set (P := P) S HP.p w u
  exact tests_mem P S HP hk lemma10Consts_lam_le_8 hc i₀ ht.1 ht.2
    (fun des => Sampled.norm_bounds HP he P hc S des hk)

/-- The explicit universal constants. -/
theorem constants :
    lemma10Consts.δ = 1 / (10 : ℝ) ^ 7 ∧ lemma10Consts.lam = 1 / (10 : ℝ) ^ 11 ∧
    lemma10C0 = lemma10Consts.δ / 3000 ∧
    lemma10C = 2 * (10 : ℝ) ^ 16 / lemma10Consts.lam ^ 2 ∧
    0 < lemma10Consts.δ ∧ lemma10Consts.δ ≤ 1 / 2 ∧ 0 < lemma10Consts.lam ∧
    0 < lemma10C0 ∧ 0 < lemma10C :=
  ⟨rfl, rfl, rfl, rfl, lemma10Consts.δ_pos, lemma10Consts.δ_le_half,
    lemma10Consts.lam_pos, lemma10C0_pos, lemma10C_pos⟩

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
      p / 2 ≤ x.aStar S p ∧
      x.normW S p ≤ lemma10C * Real.sqrt (p * b) ∧
      x.normSecond S p ≤ lemma10C * b ^ ((3 : ℝ) / 2) ∧
      x.normFirst S p ≤ lemma10C * b ^ ((3 : ℝ) / 2) := by
  obtain ⟨n₀, hn₀⟩ := Sampled.weighted_tests_equal_design
  refine ⟨n₀, ?_⟩
  intro k D _ hD hn b m hb hm P hAlt ε hε hP he i₀ S p a x
  let HP := TC.HighParams.equal lemma10Consts k b m hb hm
  obtain ⟨hk, hd⟩ := hn₀ k D hD hn b m hb hm P hAlt ε hε hP he
  have hp : HP.p = p := TC.HighParams.equal_p
  have hpb : p * b = lemma10Consts.δ / b := by
    rw [← hp]
    exact TC.HighParams.equal_pb
  refine ⟨tests_integrable P S HP lemma10Consts_lam_le_8 hAlt.countLE i₀, ?_⟩
  rw [hpb]
  let w := lemma10C * Real.sqrt (lemma10Consts.δ / b)
  let u := lemma10C * b ^ ((3 : ℝ) / 2)
  change Coeff.Good S p w u (tests P S HP.a i₀)
  rw [← hp]
  refine tests_mem_closed P S HP hk lemma10Consts_lam_le_8 hAlt.countLE i₀
    (Coeff.isClosed_good (P := P) S HP.p w u) ?_
  intro des
  apply (Coeff.good_ofWeight_iff S HP.p w u _).mpr
  exact ⟨by rw (occs := .pos [1]) [hp]; exact (hd des).1, (hd des).2⟩

end
end Indefinite.LApp.Haar
