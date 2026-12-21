import Indefinite.V2HaarPauliWitnessFull
import Indefinite.V2HaarPauliWitnessRegimes
import Indefinite.V2HaarLowFullPairs
import Indefinite.V2HaarLowFullSigned

/-!
# The full-control backward bound across all query ranges

The low range starts with the unconditional tagged-pair estimate. It
uses the parity insertion estimate on that same test, with the same
coefficients, to obtain the signed mean. Both high and intermediate
budgets use the same high-regime construction after padding.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT MeasureTheory

namespace Indefinite.V2

noncomputable section


/-- High-family input to the query-range argument. The test and the sign
estimate here retain both returned control sectors. -/
def FullPauliHighTarget : Prop :=
  ∃ (δ c₂ C₂ : ℝ) (n₂ : ℕ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < c₂ ∧ 0 < C₂ ∧
    ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₂ ≤ 2 ^ k →
      ∀ (b : ℝ) (m : ℕ), (2 : ℝ) ^ k ≤ b → (m : ℝ) = b * 4 ^ k →
        ∀ (P : Protocol D), P.Alternating m →
          ∀ ε : ℝ, 0 ≤ ε → TC.ErrLEOnFam2 P (TC.Sectors.std hD) (δ / b ^ 2) ε →
          b ^ 3 * ε ≤ c₂ →
          ∃ I : TC.CenteredTestInstance (TC.Sectors.std hD) P,
            FullPauliWitness I ∧
            (∀ (hp : δ / b ^ 2 ∈ Set.Icc (0 : ℝ) 1),
              I.fam = LC.fam2 (TC.Sectors.std hD) (δ / b ^ 2) 0 0 0 hp ⟨by norm_num, by norm_num⟩) ∧
            (3 : ℝ) / 128 ≤ I.mean ∧ I.normD + I.normM ≤ C₂ * b ^ ((3 : ℝ) / 2)

/-- Lemma 8 with the Pauli directions, Haar gates and coefficient independence
carried as properties of the selected test. -/
def BackwardMixedFullPauliTarget : Prop :=
  ∃ (n₀ : ℕ) (c κ C A : ℝ), 0 < c ∧ 0 < κ ∧ 0 < C ∧ 1 ≤ A ∧
    ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₀ ≤ 2 ^ k →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator D q M)
        (ε : ℝ), 0 ≤ ε → AccurateOn T MixedPair ε →
        (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε ≤ c →
          ∃ (m : ℕ) (Ckt : Protocol D)
            (I : TC.CenteredTestInstance (TC.Sectors.std hD) Ckt),
            max q (4 ^ k) ≤ m ∧ (m : ℝ) ≤ A * ((max q (4 ^ k) : ℕ) : ℝ) ∧
            Ckt.Alternating m ∧ Ckt.Implements T ∧ FamilyIn I.fam MixedPair ∧ FullPauliWitness I ∧
            κ ≤ I.mean ∧ I.normD + I.normM ≤ C * ((m : ℝ) / (4 : ℝ) ^ k) ^ ((3 : ℝ) / 2)

/-- Construct the test under the mixed-unitary accuracy hypothesis. -/
theorem backward_mixed_full_of_high (hhighRule : FullPauliHighTarget) : BackwardMixedFullPauliTarget := by
  let δ₁ := LApp.lowConsts9.δ
  let γ₁ := LApp.lowConsts9.γ
  let α₁ := LApp.lowConsts9.α / 2
  let c₀₁ := LApp.LowFull.c0Full
  let κ₁ := LApp.κLemma9 / 2
  let C₁ := 2 * LApp.CLemma9
  let n₉ := LApp.n9Lemma9
  have hδ₁ : 0 < δ₁ := LApp.lowConsts9.δ_pos
  have hδ₁1 : δ₁ ≤ 1 := LApp.lowConsts9.δ_le_one
  have hγ₁ : 0 < γ₁ := LApp.lowConsts9.γ_pos
  have hγ₁1 : γ₁ ≤ 1 := LApp.lowConsts9.γ_le_one
  have hα₁ : 0 < α₁ := half_pos LApp.lowConsts9.α_pos
  have hα₁1 : α₁ ≤ 1 := (half_le_self LApp.lowConsts9.α_pos.le).trans LApp.lowConsts9.α_le_one
  have hc₀₁ : 0 < c₀₁ := LApp.LowFull.c0Full_pos
  have hκ₁ : 0 < κ₁ := half_pos LApp.κLemma9_pos
  have hC₁ : 0 < C₁ := mul_pos (by norm_num) LApp.CLemma9_pos
  obtain ⟨δ₂, c₂, C₂, n₂, hδ₂, hδ₂half, hc₂, hC₂, hreg2⟩ :=
    hhighRule
  let c₁ : ℝ := min (c₀₁ * δ₁ * γ₁ ^ 2) ((κ₁ * δ₁ / (4 * C₁)) ^ 2)
  have hc₁ : 0 < c₁ := lt_min (by positivity) (by positivity)
  let κ₁' : ℝ := κ₁ / 2
  have hκ₁' : 0 < κ₁' := half_pos hκ₁
  let C₁' : ℝ := C₁ / δ₁
  have hC₁' : 0 < C₁' := div_pos hC₁ hδ₁
  have hα₁3_pos : 0 < α₁ ^ 3 := pow_pos hα₁ 3
  have hα₁3_le_one : α₁ ^ 3 ≤ 1 := pow_le_one₀ hα₁.le hα₁1
  have hA : 1 ≤ 1 / α₁ := (one_le_div hα₁).mpr hα₁1
  refine ⟨max n₉ n₂, min c₁ (α₁ ^ 3 * c₂), min κ₁' ((3 : ℝ) / 128), max C₁' C₂, 1 / α₁,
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
        Ckt.Alternating m' ∧ Ckt.Implements T ∧ FamilyIn I.fam MixedPair ∧ FullPauliWitness I ∧
        (3 : ℝ) / 128 ≤ I.mean ∧ I.normD + I.normM ≤ C₂ * b' ^ ((3 : ℝ) / 2) := by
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
    obtain ⟨I', hI', hIfam, hmean', hnorm'⟩ :=
      hreg2 k D hD hn₂ b' m' hb' hm' P'_high hAlt' ε hε hP' hsmall'
    obtain ⟨I, hfam, hpauli, hmean, hDle, hMle⟩ :=
      pullback_high_pauli S (rot := fun _ => fullReturnRotation S)
        (gen := fun _ => fullReturnGenerator S) hpIcc hp0.ne' hτ0 0 0 Ckt I' hI' (hIfam hpIcc)
    refine ⟨Ckt, I, hAlt, hImpl, ?_, hpauli, hmean'.trans_eq hmean.symm, (add_le_add hDle hMle).trans hnorm'⟩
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
    have hbα : b ≤ LApp.lowConsts9.α * 2 ^ k / 2 := by
      refine hlow.trans (le_of_eq ?_)
      dsimp only [α₁]
      ring
    have heq : ε ≤ LApp.LowFull.c0Full * (δ₁ / b) * (γ₁ / b) ^ 2 := by
      refine hε_le.trans (le_of_eq ?_)
      dsimp only [c₀₁]
      ring
    obtain ⟨π, D_op, E_op, T_low, hDE, hcoeff, hmean₀, hnorm⟩ :=
      LApp.LowFull.tagged_pairs_of_path_zero S hn₉ b m₀ hb1 hbα hm₀_eq P'_low hAlt' hP' heq
    have hmean : κ₁ * (δ₁ / b) ≤ LApp.LowFull.mean T_low := by
      refine le_trans (le_of_eq ?_) hmean₀
      dsimp only [κ₁, δ₁]
      ring
    have hc : ∀ H t (θ θ' : LC.Theta1 k (TC.Dat k)), θ.1 = θ'.1 →
        T_low.coeff H t θ = T_low.coeff H t θ' := by
      intro H t θ θ' hθ
      rw [hcoeff, hcoeff]
      rcases hDE with ⟨-, hDop, hEop⟩ | ⟨-, hDop, hEop⟩ <;>
        rw [hDop, hEop] <;> simp only [LC.Theta1.Yh, LC.Theta1.Xh, LC.Theta1.Zh, hθ]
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
    have hsc := LApp.LowFull.scaled_instance_of_lowTest2_of_pathZero hp hη hp hη hr1 T_low hP'
      (div_pos hδ₁ hbpos) hmean hnorm hsmall_inst
    have hsc_norm :
        ((LApp.LowFull.toCenteredTestInstance T_low hp hη hp hη hr1).smul (δ₁ / b)⁻¹).normD +
        ((LApp.LowFull.toCenteredTestInstance T_low hp hη hp hη hr1).smul (δ₁ / b)⁻¹).normM ≤
        C₁' * b ^ ((3 : ℝ) / 2) := by
      refine hsc.2.trans (le_of_eq ?_)
      rw [← TC.TCParamsAux.mul_sqrt_self_eq_rpow hbpos.le]
      change C₁ * Real.sqrt b / (δ₁ / b) = (C₁ / δ₁) * (b * Real.sqrt b)
      field_simp [hδ₁.ne', hbpos.ne']
    obtain ⟨I, hfam, hpauli, hImean, hID, hIM⟩ :=
      pullback_low_pauli_full S hp hη Ckt π T_low hc (δ₁ / b)⁻¹
    refine ⟨m₀, Ckt, I, le_rfl, le_mul_of_one_le_left hm₀_nonneg hA, hAlt, hImpl, ?_, hpauli,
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
      obtain ⟨Ckt, I, hAlt, hImpl, hmix, hpauli, hmean, hnorm⟩ :=
        hHighStep b m₀ hhigh hm₀_eq (le_max_left q (4 ^ k)) hsmall2
      refine ⟨m₀, Ckt, I, le_rfl, le_mul_of_one_le_left hm₀_nonneg hA, hAlt, hImpl, hmix, hpauli,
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
      obtain ⟨Ckt, I, hAlt, hImpl, hmix, hpauli, hmean, hnorm⟩ :=
        hHighStep ((2 : ℝ) ^ k) m' le_rfl hm'_eq ((le_max_left q (4 ^ k)).trans hm') hsmall'
      refine ⟨m', Ckt, I, hm', hm'A, hAlt, hImpl, hmix, hpauli, (min_le_right _ _).trans hmean, ?_⟩
      rw [hratio]
      exact hnorm.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))

/-- Forgetting the explicit coordinates gives the original mixed-unitary
test, with its constants and protocol unchanged. -/
theorem BackwardMixedFullPauliTarget.toBackwardMixedTarget
    (h : BackwardMixedFullPauliTarget) : BackwardMixedTarget := by
  obtain ⟨n₀, c, κ, C, A, hc, hκ, hC, hA, hmain⟩ := h
  refine ⟨n₀, c, κ, C, A, hc, hκ, hC, hA, ?_⟩
  intro k D _ hD hn q M _ _ T ε hε hT hsmall
  obtain ⟨m, P, I, hlo, hup, hAlt, hImpl, hFam, -, hmean, hnorm⟩ :=
    hmain k D hD hn T ε hε hT hsmall
  exact ⟨m, P, I, hlo, hup, hAlt, hImpl, hFam, hmean, hnorm⟩

end

end Indefinite.V2
