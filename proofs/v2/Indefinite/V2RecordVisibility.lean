import Indefinite.OrdinaryTest

/-!
# The mean disturbance and the two instances of Proposition 21

The independent basis draws describe the underlying unread measurements.
The tree receives the two noisy channels. Its memory and query cap are
chosen before either basis law or any Kraus representation.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory

namespace Indefinite.V2
noncomputable section

/-- The paper's D_AB for independent draws from the two measurement laws. -/
def meanDisturbance {d : ℕ} (μ ν : Measure (Matrix.unitaryGroup (Fin d) ℂ)) : ℝ :=
  ∫ U, ∫ V, med2 (U : Matrix (Fin d) (Fin d) ℂ) (V : Matrix (Fin d) (Fin d) ℂ) ∂ν ∂μ

theorem meanDisturbance_eq_visibility {d : ℕ} [NeZero d]
    {μ ν : Measure (Matrix.unitaryGroup (Fin d) ℂ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A B : MatrixMap (Fin d) (Fin d)} (hA : OrdTest.OTMix μ A) (hB : OrdTest.OTMix ν B) :
    meanDisturbance μ ν = visibility A B :=
  (OrdTest.otMix_visibility hA hB).symm

/-- Two copies of a fixed basis have zero disturbance. -/
theorem fixed_basis_visibility {d : ℕ} [NeZero d] (U : Matrix.unitaryGroup (Fin d) ℂ) :
    visibility (dephasing (U : CMatrix (Fin d))) (dephasing (U : CMatrix (Fin d))) = 0 ∧
    meanDisturbance (Measure.dirac U) (Measure.dirac U) = 0 := by
  rw [meanDisturbance_eq_visibility (OrdTest.otMix_dirac U) (OrdTest.otMix_dirac U),
    visibility_dephasing_dephasing, OrdTest.otMed2_self]
  exact ⟨rfl, rfl⟩

/-- The Haar basis law with its nonempty dimension derived from the paper's domain. -/
def freshBasisLaw {d : ℕ} (hd : 2 ≤ d) : Measure (Matrix.unitaryGroup (Fin d) ℂ) := by
  haveI : NeZero d := ⟨by omega⟩
  exact unitaryHaarMeasure

/-- The explicit upper instance of Proposition 21, including the sharp
minimum at d = 2. -/
theorem fresh_basis_visibility {d : ℕ} (hd : 2 ≤ d) :
    visibility (twirledDephasing (n := Fin d)) twirledDephasing =
      ((d : ℝ) - 1) / (d + 1) ∧
    meanDisturbance (freshBasisLaw hd) (freshBasisLaw hd) =
      ((d : ℝ) - 1) / (d + 1) ∧
    (1 : ℝ) / 3 ≤ ((d : ℝ) - 1) / (d + 1) := by
  haveI : NeZero d := ⟨by omega⟩
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have heq : visibility (twirledDephasing (n := Fin d)) twirledDephasing =
      ((d : ℝ) - 1) / (d + 1) := by
    rw [visibility_twirledDephasing, Fintype.card_fin]
  refine ⟨heq, (meanDisturbance_eq_visibility OrdTest.otMix_haar OrdTest.otMix_haar).trans heq, ?_⟩
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- One tree achieves the promised gap test for all mixtures and, on two
copies of the same device, distinguishes a fixed basis from fresh Haar bases. -/
theorem proposition21 :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (hd : 2 ≤ d) (p : ℝ), 0 < p → p ≤ 1 →
      ∃ (q : ℕ) (M : Type) (_ : Fintype M) (_ : DecidableEq M)
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) Bool q PUnit),
        (q : ℝ) ≤ C * Real.sqrt d * Real.log d / p ∧
        (∀ (μ ν : Measure (Matrix.unitaryGroup (Fin d) ℂ))
            [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
            (A B : MatrixMap (Fin d) (Fin d)), OrdTest.OTMix μ A → OrdTest.OTMix ν B →
          ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
            (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1),
            MatrixMap.ofKraus KA = (1 - p) • LinearMap.id + p • A →
            MatrixMap.ofKraus KB = (1 - p) • LinearMap.id + p • B →
              (meanDisturbance μ ν = 0 → 2 / 3 ≤ acceptProbability tree KA KB hKA hKB) ∧
              (1 / 4 ≤ meanDisturbance μ ν → acceptProbability tree KA KB hKA hKB ≤ 1 / 3)) ∧
        (∀ (U : Matrix.unitaryGroup (Fin d) ℂ),
          meanDisturbance (Measure.dirac U) (Measure.dirac U) = 0 ∧
          ∀ {I : Type} [Fintype I] [DecidableEq I]
            (K : I → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1),
            MatrixMap.ofKraus K = promiseDephasing p (U : CMatrix (Fin d)) →
              2 / 3 ≤ acceptProbability tree K K hK hK) ∧
        meanDisturbance (freshBasisLaw hd) (freshBasisLaw hd) =
          ((d : ℝ) - 1) / (d + 1) ∧
        (1 : ℝ) / 3 ≤ ((d : ℝ) - 1) / (d + 1) ∧
        (∀ {I : Type} [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d))
            (hK : ∑ i, (K i)ᴴ * K i = 1),
            MatrixMap.ofKraus K = promiseDepolarizing p →
              acceptProbability tree K K hK hK ≤ 1 / 3) := by
  obtain ⟨C, hC, h⟩ := ordinary_test
  refine ⟨C, hC, ?_⟩
  intro d hd p hp0 hp1
  haveI : NeZero d := ⟨by omega⟩
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨q, M, hM, hMd, tree, hq, htest⟩ := h d hd p hp0 hp1
  obtain ⟨hvis, hmean, hthird⟩ := fresh_basis_visibility hd
  refine ⟨q, M, hM, hMd, tree, hq, ?_, ?_, hmean, hthird, ?_⟩
  · intro μ ν hμ hν A B hA hB I J _ _ _ _ KA KB hKA hKB hNA hNB
    rw [meanDisturbance_eq_visibility hA hB]
    exact htest A B ⟨μ, hμ, hA⟩ ⟨ν, hν, hB⟩ KA KB hKA hKB hNA hNB
  · intro U
    obtain ⟨hfixed, hzero⟩ := fixed_basis_visibility U
    refine ⟨hzero, ?_⟩
    intro I _ _ K hK hKU
    have hmix := isMeasurementMixture_dephasing U
    exact (htest _ _ hmix hmix K K hK hK hKU hKU).1 hfixed
  · intro I _ _ K hK hKΛ
    have hmix := isMeasurementMixture_twirledDephasing (n := Fin d)
    refine (htest _ _ hmix hmix K K hK hK hKΛ hKΛ).2 ?_
    exact (by norm_num : (1 : ℝ) / 4 ≤ 1 / 3).trans (hthird.trans_eq hvis.symm)

end
end Indefinite.V2
