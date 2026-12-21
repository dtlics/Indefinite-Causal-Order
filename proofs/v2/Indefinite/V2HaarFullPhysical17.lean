import Indefinite.V2HaarFullLemma17
import Indefinite.V2RecordPhysical17
import Indefinite.V2HaarFullXorTests

/-!
# Path-only Lemma 17 under the physical mixed-unitary promise

The physical channel identity includes incoming flags on later queries.
The estimates keep both values of the returned control.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix QIT MeasureTheory
open Indefinite.V2
open scoped ComplexOrder MatrixOrder Kronecker

namespace Indefinite.LApp.Haar.Full

noncomputable section

variable {k D q : ℕ} [NeZero D] {M : Type} [Fintype M] [DecidableEq M]

open scoped Matrix.Norms.Elementwise
attribute [local instance] coeffContinuousENorm

/-- **Lemma 17 with the physical mixed-unitary promise.** For an adaptive
tree of at most m calls, choose a single alternating implementation with m
slots per box. Its record protocol follows the very same schedule and has
the physical channel law above. The common Haar test is evaluated on that
record protocol. The combined conclusion assumes sufficiently small error. -/
theorem lemma17_physical :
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
        ∀ ε : ℝ, AccurateOn T MixedPair ε →
          TC.ErrLEOnFam2 Q S p ε ∧
          (ε ≤ lemma10C0 / b ^ 3 →
            ∀ i₀ : TC.Dat k,
              let x := tests Q S a i₀
              Integrable (kernel Q S a) (Measure.pi (fun _ : Fin Q.L × Bool => unitLaw i₀)) ∧
              p / 2 ≤ aStar S p x ∧
              normW S p x ≤ lemma10C * Real.sqrt (p * b) ∧
              normSecond S p x ≤ lemma10C * b ^ ((3 : ℝ) / 2) ∧
              normFirst S p x ≤ lemma10C * b ^ ((3 : ℝ) / 2)) := by
  obtain ⟨n₀, hmain⟩ := lemma17
  refine ⟨n₀, ?_⟩
  intro k D _ hD hn b m hb hm q M _ _ T hqm S p a
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hb1 : 1 ≤ b := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hb
  have hp0 : 0 < p := div_pos lemma10Consts.δ_pos (pow_pos hb0 2)
  have hp1 : p ≤ 1 :=
    ((div_le_self lemma10Consts.δ_pos.le (one_le_pow₀ hb1)).trans
      lemma10Consts.δ_le_half).trans (by norm_num)
  obtain ⟨P, hAlt, hImpl⟩ := TC.schedule_exists T m hqm
  obtain ⟨hAlt', hLaw, htransfer⟩ := physical17_protocol S hp0 hp1 hAlt hImpl
  refine ⟨P, hAlt, hImpl, hAlt', ⟨hp0, hp1⟩, hLaw, ?_⟩
  intro ε hAcc
  have hErr := htransfer ε hAcc
  exact ⟨hErr, hmain k D hD hn b m hb hm (recordProtocol17 S P) hAlt' ε
    (hErr.nonneg ⟨hp0.le, hp1⟩) hErr⟩


/-- The same physical assertion with the returned control explicitly XORed
by the input-order bit. No term discards the incorrect control value. -/
theorem lemma17_physical_xor :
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
        ∀ ε : ℝ, AccurateOn T MixedPair ε →
          TC.ErrLEOnFam2 Q S p ε ∧
          (ε ≤ lemma10C0 / b ^ 3 →
            ∀ i₀ : TC.Dat k,
              let x := tests Q S a i₀
              Integrable (kernel Q S a) (Measure.pi (fun _ : Fin Q.L × Bool => unitLaw i₀)) ∧
              p / 2 ≤ xorAStar S p x ∧
              xorNormW S p x ≤ lemma10C * Real.sqrt (p * b) ∧
              xorNormSecond S p x ≤ lemma10C * b ^ ((3 : ℝ) / 2) ∧
              xorNormFirst S p x ≤ lemma10C * b ^ ((3 : ℝ) / 2)) := by
  obtain ⟨n₀, hmain⟩ := lemma17_physical
  refine ⟨n₀, ?_⟩
  intro k D _ hD hn b m hb hm q M _ _ T hqm S p a
  obtain ⟨P, hAlt, hImpl, hQ, hp, hLaw, h⟩ := hmain k D hD hn b m hb hm T hqm
  refine ⟨P, hAlt, hImpl, hQ, hp, hLaw, ?_⟩
  intro ε hAcc
  obtain ⟨hErr, hf⟩ := h ε hAcc
  refine ⟨hErr, ?_⟩
  intro he i₀
  let Q := recordProtocol17 S P
  let w := lemma10C * Real.sqrt (p * b)
  let u := lemma10C * b ^ ((3 : ℝ) / 2)
  exact ⟨(hf he i₀).1, (xorGood_tests_iff Q S p w u a i₀).mpr (hf he i₀).2⟩

end
end Indefinite.LApp.Haar.Full
