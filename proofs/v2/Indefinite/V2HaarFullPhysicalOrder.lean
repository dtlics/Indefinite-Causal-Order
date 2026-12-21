import Indefinite.V2HaarFullUnequalAgreement
import Indefinite.V2HaarFullUnequal
import Indefinite.V2HaarUnequalPhysical

/-!
# Unequal budgets in the original order of the boxes

The appendix applies the weighted tests to the ordered pair (B,A).
The physical B slots form the long marked list. Only the physical A slots
use the transferred filter, restricted on supported columns to earlier,
unsampled, ordinary A calls. The observable keeps both returned controls.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Full.Unequal

open LC

noncomputable section

attribute [local instance] coeffContinuousENorm

section Slots

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

/-- The order test uses a physical B call followed by a physical A call. -/
theorem order_slots_relabel :
    slotsA P.relabel = slotsB P ∧ slotsB P.relabel = slotsA P := by
  constructor
  · change (Finset.univ.filter fun j : Fin P.L => P.relabel.pattern j = false) =
      (Finset.univ.filter fun j : Fin P.L => P.pattern j = true)
    exact Finset.filter_congr fun _ _ => by simp
  · change (Finset.univ.filter fun j : Fin P.L => P.relabel.pattern j = true) =
      (Finset.univ.filter fun j : Fin P.L => P.pattern j = false)
    exact Finset.filter_congr fun _ _ => by simp

/-- The marked list still uses the same sampled input and scalar normalizer. -/
theorem marked_factors_relabel (θ a : ℝ) (b : Fin P.L → Bool) (x : Draws k P.L)
    {s : Fin P.L} (hs : P.pattern s = true) :
    let pat := P.relabel.pattern
    let z := Haar.Unequal.weights pat θ b (inputs pat a b x)
    z.1 s = (wtEnvRegs P.L k).op1 (.slotIn s) (uFilt pat a b x s) ∧
    z.2.1 s = (normU pat a b x s : ℂ) • (1 : CMatrix (Env2 P.L k)) :=
  Haar.Unequal.long_factors P.relabel.pattern θ a b x (i := s) (by simp [hs])

/-- The short-list inverse on any supported record uses precisely the earlier
ordinary A inputs whose coin did not request a measurement. -/
theorem ordinary_factors_relabel (S : TC.Sectors k D) (HP : TC.HighParams lemma10Consts k)
    (hc : P.CountLE HP.ℓ HP.m) (hk : 2 ≤ k)
    (B : Matrix (Fin D × Lab2 k) (Fin D) ℂ) (U : Theta2 k)
    (ψ : (Fin 2 × Fin D) × Ref k → ℂ)
    (b : Fin P.L → Bool) (x : Draws k P.L) (ω : OmegaOut2 P.relabel k)
    (h : (rawOut P.relabel b x *ᵥ final P.relabel B (boxB2 S U) ψ) ω ≠ 0)
    (t : Fin P.L) (ht : P.pattern t = false) (κ' : Env2 P.L k) :
    let θ := lemma10Consts.lam / HP.β
    let pat := P.relabel.pattern
    let z := Haar.Unequal.weights pat θ b (inputs pat HP.a b x)
    let T := priorRegs (Finset.univ.filter fun j : Fin P.L =>
      P.pattern j = false ∧ b j = false ∧ (wtOrdPart (ω.2.2 j)).isSome = true)
      TC.Addr.slotIn t
    let ℛ := wtEnvRegs P.L k
    z.1 t κ' ω.2.2 = transferWeight ℛ (.slotIn t) T θ κ' ω.2.2 ∧
    z.2.1 t κ' ω.2.2 = transNormalizer ℛ (.slotIn t) T θ κ' ω.2.2 := by
  have h' := Haar.Unequal.short_ordinary_factors P.relabel S B U ψ b x HP hc.relabel
    lemma10Consts_lam_le_8 hk ω h t (by simp [ht]) κ'
  have hpat (j : Fin P.L) : P.relabel.pattern j = true ↔ P.pattern j = false := by simp
  simpa only [Haar.Unequal.priorOrdinary, hpat] using h'

end Slots

/-- With physical budgets (ℓ,m), the path-only integral has all four bounds.
Its score, mark variation, and G derivative are unchanged by transferring
the A input filter. -/
theorem weighted_tests_relabel :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (β b : ℝ) (m ℓ : ℕ),
      (2 : ℝ) ^ k ≤ b → (4 : ℝ) ^ k ≤ β * b → 1 ≤ β → β ≤ b →
      (m : ℝ) = b * 4 ^ k → (ℓ : ℝ) = β * 4 ^ k →
      ∀ (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.CountLE ℓ m →
      ∀ (S : TC.Sectors k D) {ε : ℝ},
      TC.ErrLEOnFam2Swap P S (lemma10Consts.δ / (β * b)) ε →
      ε ≤ lemma10C0 / (β * b ^ 2) → n₀ ≤ 2 ^ k → ∀ i₀ : TC.Dat k,
      let p := lemma10Consts.δ / (β * b)
      let a := lemma10Consts.lam / (b * 2 ^ k)
      let f := kernel P.relabel S (lemma10Consts.lam / β) a
      let μ := Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)
      let X := ∫ u, f u ∂μ
      let Y := Full.tests P.relabel S a i₀
      Integrable f μ ∧
      p / 2 ≤ Full.aStar S p X ∧
      Full.normW S p X ≤ lemma10C * Real.sqrt (p * b) ∧
      Full.normSecond S p X ≤ lemma10C * (b * Real.sqrt β) ∧
      Full.normFirst S p X ≤ lemma10C * (b * Real.sqrt β) ∧
      Full.aStar S p X = Full.aStar S p Y ∧
      Full.normW S p X = Full.normW S p Y ∧ X.DG S p = Y.DG S p := by
  obtain ⟨n₀, hn⟩ := weighted_tests_integrable
  refine ⟨n₀, ?_⟩
  intro k D _ β b m ℓ hb hN hβ hβb hm hℓ P hc S ε hP he hn₀ i₀
  let HP : TC.HighParams lemma10Consts k := ⟨β, b, m, ℓ, hb, hN, hβ, hβb, hm, hℓ⟩
  obtain ⟨hi, hs, hw, hu, hv⟩ := hn HP P.relabel hc.relabel S hP.relabel he hn₀ i₀
  exact ⟨hi, hs, hw, hu, hv, mark_agreement P.relabel S HP lemma10Consts_lam_le_8 hc.relabel i₀ HP.p⟩

end

end Indefinite.LApp.Haar.Full.Unequal
