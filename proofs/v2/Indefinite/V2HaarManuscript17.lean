import Indefinite.V2HaarFullPhysical17
import Indefinite.V2HaarFullJointLaw
import Indefinite.V2HaarFullXorBell

/-!
# The measured-record formulation of the weighted tests

The record contains either an inactive slot or an observed pair of directions.
The reference measure has counting measure on masks. The amplitude already
contains the coin and measurement factors, so it contributes the Born density
to the outcome law. The compressed test uses the reference measure exactly
once. Each of its seven components is calculated on the same record.

The implementing protocol, its physical oracle law, the record measurement
and the three norm bounds are supplied before assuming any accuracy.
-/

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192

open MeasureTheory QIT Indefinite.V2
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Full

noncomputable section

attribute [local instance] coeffContinuousENorm

/-- **Lemma 17, on the actual observed record.** Both returned-control values
participate in the output rotation and path projection. The same test works
at every requested error for this simulator. -/
theorem lemma17_records :
    ∃ n₀ : ℕ, ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₀ ≤ 2 ^ k →
    ∀ (b : ℝ) (m : ℕ), (2 : ℝ) ^ k ≤ b → (m : ℝ) = b * 4 ^ k →
    ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator D q M), q ≤ m →
      let S := TC.Sectors.std hD
      let p := lemma10Consts.δ / b ^ 2
      let a := lemma10Consts.lam / (b * 2 ^ k)
      ∃ P : V2.Protocol D,
        let Q := recordProtocol17 S P
        P.Alternating m ∧ P.Implements T ∧ Q.Alternating m ∧
        p ∈ Set.Ioc (0 : ℝ) 1 ∧ PhysicalOracleLaw17 S P T p ∧
        ∀ i₀ : TC.Dat k,
          Integrable (observedTest Q S i₀ a) (recordBase i₀) ∧
          (∀ u : LC.OmegaOut2 Q k → ℂ, (∑ ω, ‖u ω‖ ^ 2) = 1 →
            IsProbabilityMeasure (observedLaw Q i₀ u) ∧
            observedLaw Q i₀ u =
              (recordBase i₀).withDensity (fun r => ENNReal.ofReal (recordDensity Q i₀ u r))) ∧
          let x := ∫ r, observedTest Q S i₀ a r ∂recordBase i₀
          x = tests Q S a i₀ ∧
          xorNormW S p x ≤ lemma10C * Real.sqrt (p * b) ∧
          xorNormSecond S p x ≤ lemma10C * b ^ ((3 : ℝ) / 2) ∧
          xorNormFirst S p x ≤ lemma10C * b ^ ((3 : ℝ) / 2) ∧
          ∀ ε : ℝ, AccurateOn T MixedPair ε → ε ≤ lemma10C0 / b ^ 3 → p / 2 ≤ xorAStar S p x := by
  obtain ⟨n₀, main⟩ := lemma17_physical_xor
  refine ⟨max n₀ 4, ?_⟩
  intro k D _ hD hn b m hb hm q M _ _ T hqm S p a
  have hn' : n₀ ≤ 2 ^ k := (le_max_left _ _).trans hn
  have h4 : 4 ≤ 2 ^ k := (le_max_right _ _).trans hn
  have hk : 2 ≤ k := by
    by_contra! hlt
    interval_cases k <;> norm_num at h4
  obtain ⟨P, hAlt, hImpl, hQ, hp, hLaw, h⟩ := main k D hD hn' b m hb hm T hqm
  let Q := recordProtocol17 S P
  let HP := TC.HighParams.equal lemma10Consts k b m hb hm
  refine ⟨P, hAlt, hImpl, hQ, hp, hLaw, ?_⟩
  intro i₀
  obtain ⟨hInt, hx⟩ := tests_on_records Q S i₀ HP (length_bound Q HP hQ.countLE)
    lemma10Consts_lam_le_8
  refine ⟨hInt, fun u hu => ⟨observedLaw_isProbabilityMeasure Q i₀ u hu,
    observedLaw_eq_withDensity Q i₀ u⟩, ?_⟩
  intro x
  have hx' : x = tests Q S a i₀ := hx.symm
  rw [hx']
  have hnrm := norm_bounds HP rfl Q hQ.countLE S hk i₀
  have hb0 : (0 : ℝ) ≤ b := (by positivity : (0 : ℝ) ≤ 2 ^ k).trans hb
  have h32 : HP.b * Real.sqrt HP.β = b ^ ((3 : ℝ) / 2) :=
    TC.TCParamsAux.mul_sqrt_self_eq_rpow hb0
  have hpp : HP.p = p := TC.HighParams.equal_p
  dsimp only at hnrm
  rw [hpp, h32] at hnrm
  rw [xorNormW_eq, xorNormFirst_eq,
    xorNormSecond_eq S p _ (controlXor_commute_tests Q S true a i₀)]
  exact ⟨rfl, hnrm.1, hnrm.2.1, hnrm.2.2, fun ε hAcc he => ((h ε hAcc).2 he i₀).2.1⟩

end
end Indefinite.LApp.Haar.Full
