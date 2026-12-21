import Indefinite.V2HaarPOVM

/-!
# The coin and the conditional two-register instrument

This specializes the slot decomposition of LAppRecord to a continuous
reference law. On ordinary calls the two measurements preserve the box
and sign. A mark passes through with total weight one.
-/

set_option autoImplicit false
open MeasureTheory Matrix QIT

namespace Indefinite.LApp.Haar

noncomputable section

variable {k : ℕ}

private theorem coin_ordPart_iff (c : Option (LC.Lab2 k ⊕ LC.Lab2 k))
    (s : Bool) (f : Fin 2) (u v : TC.Dat k) :
    ordPart c = some (s, f, u, v) ↔ c = some (sideLab s (.ord f u v)) := by
  cases c with
  | none => cases s <;> simp [ordPart, sideLab]
  | some l =>
    cases l with
    | inl l => cases l <;> cases s <;> simp [ordPart, sideLab]
    | inr l => cases l <;> cases s <;> simp [ordPart, sideLab]

private theorem coin_amplitude_sq :
    star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The joint density on heads. It contains the probability one half,
preserves the box and sign, and vanishes off ordinary labels. -/
theorem rawK_heads_effect {g h : TC.Dat k → ℂ}
    (hg : star g ⬝ᵥ g = 1) (hh : star h ⬝ᵥ h = 1)
    (c₁ c₂ : Option (LC.Lab2 k ⊕ LC.Lab2 k)) :
    ((rawK true g h)ᴴ * rawK true g h) c₁ c₂ =
      match ordPart c₁, ordPart c₂ with
      | some (s₁, f₁, u₁, v₁), some (s₂, f₂, u₂, v₂) =>
          if s₁ = s₂ ∧ f₁ = f₂ then
            (2 : ℂ)⁻¹ * effect g u₁ u₂ * effect h v₁ v₂
          else 0
      | _, _ => 0 := by
  rw [Matrix.mul_apply]
  cases h1 : ordPart c₁ with
  | none =>
    refine Finset.sum_eq_zero fun c' _ => ?_
    simp [Matrix.conjTranspose_apply, rawK, h1]
  | some p₁ =>
    rcases p₁ with ⟨s₁, f₁, u₁, v₁⟩
    cases h2 : ordPart c₂ with
    | none =>
      refine Finset.sum_eq_zero fun c' _ => ?_
      simp [Matrix.conjTranspose_apply, rawK, h2]
    | some p₂ =>
      rcases p₂ with ⟨s₂, f₂, u₂, v₂⟩
      by_cases hsf : s₁ = s₂ ∧ f₁ = f₂
      · obtain ⟨rfl, rfl⟩ := hsf
        simp only [and_self, ↓reduceIte]
        have hinj : Function.Injective (fun p : TC.Dat k × TC.Dat k =>
            some (sideLab s₁ (.ord f₁ p.1 p.2))) := by
          intro p q hpq
          cases s₁ <;> simp only [sideLab, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq,
            LC.Lab2.ord.injEq, true_and] at hpq
          · exact Prod.ext hpq.1 hpq.2
          · exact Prod.ext hpq.1 hpq.2
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.image fun p : TC.Dat k × TC.Dat k => some (sideLab s₁ (.ord f₁ p.1 p.2))))]
        · rw [Finset.sum_image fun _ _ _ _ h => hinj h, Fintype.sum_prod_type]
          rw [show ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
              (rawK true g h)ᴴ c₁ (some (sideLab s₁ (.ord f₁ u' v'))) *
                rawK true g h (some (sideLab s₁ (.ord f₁ u' v'))) c₂ =
            ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
              (2 : ℂ)⁻¹ * (star (dirK g u' u₁) * dirK g u' u₂) *
                (star (dirK h v' v₁) * dirK h v' v₂) from by
            refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
            simp only [Matrix.conjTranspose_apply, rawK, Matrix.of_apply,
              ordPart_sideLab, h1, h2, and_self, ↓reduceIte, star_mul']
            rw [← coin_amplitude_sq]; ring]
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul]
          have hku := congrFun (congrFun (dirK_adjoint_mul hg) u₁) u₂
          have hkv := congrFun (congrFun (dirK_adjoint_mul hh) v₁) v₂
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hku hkv
          rw [← Finset.mul_sum, hku, hkv, mul_assoc]
        · intro c' _ hnot
          cases hc' : ordPart c' with
          | none => simp [Matrix.conjTranspose_apply, rawK, hc', h1]
          | some p' =>
            rcases p' with ⟨s', f', u', v'⟩
            by_cases hsf' : s' = s₁ ∧ f' = f₁
            · obtain ⟨rfl, rfl⟩ := hsf'
              exfalso; apply hnot
              exact Finset.mem_image.mpr ⟨(u', v'), Finset.mem_univ _,
                ((coin_ordPart_iff c' s' f' u' v').mp hc').symm⟩
            · simp [Matrix.conjTranspose_apply, rawK, hc', h1, hsf']
      · dsimp only
        rw [if_neg hsf]
        refine Finset.sum_eq_zero fun c' _ => ?_
        cases hc' : ordPart c' with
        | none => simp [Matrix.conjTranspose_apply, rawK, hc', h1]
        | some p' =>
          rcases p' with ⟨s', f', u', v'⟩
          by_cases hsf' : s' = s₁ ∧ f' = f₁
          · obtain ⟨rfl, rfl⟩ := hsf'
            simp [Matrix.conjTranspose_apply, rawK, hc', h2, hsf]
          · simp [Matrix.conjTranspose_apply, rawK, hc', h1, hsf']

/-- The tails effect gives weight one half to each ordinary label and
weight one to every other label. -/
theorem rawK_tails_effect (g h : TC.Dat k → ℂ) (c₁ c₂ : Option (LC.Lab2 k ⊕ LC.Lab2 k)) :
    ((rawK false g h)ᴴ * rawK false g h) c₁ c₂ =
      if c₁ = c₂ then if (ordPart c₁).isSome then (2 : ℂ)⁻¹ else 1 else 0 := by
  simp only [rawK, Bool.false_eq_true, ↓reduceIte, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases heq : c₁ = c₂
  · subst heq
    rw [if_pos rfl, if_pos rfl]
    by_cases hs : (ordPart c₁).isSome = true
    · simp only [Pi.star_apply, if_pos hs, coin_amplitude_sq]
    · simp only [Pi.star_apply, if_neg hs, star_one, mul_one]
  · rw [if_neg heq, if_neg heq]

/-- A mark is not sampled, even when the ordinary coin would be heads. -/
theorem rawK_mark (g h : TC.Dat k → ℂ) (s : Bool) (f : Fin 2) (u v : TC.Dat k)
    (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) :
    let m := some (sideLab s (.mark f u v))
    rawK true g h c m = 0 ∧ rawK false g h c m = if c = m then 1 else 0 := by
  let m := some (sideLab s (.mark f u v))
  have hm : ordPart m = none := by cases s <;> rfl
  constructor
  · change rawK true g h c m = 0
    simp [rawK, hm]
  · change rawK false g h c m = if c = m then 1 else 0
    by_cases hc : c = m
    · subst c
      simp [rawK, hm]
    · simp [rawK, hc]

private theorem integral_effect_entry (i u v : TC.Dat k) :
    (∫ g, effect g u v ∂unitLaw i) = (1 : CMatrix (TC.Dat k)) u v := by
  have hc : Continuous (fun g : TC.Dat k → ℂ => effect g) :=
    (continuous_id.matrix_vecMulVec continuous_id.star).const_smul _
  refine integral_unitLaw_eq_of_design i (hc.matrix_elem u v) ?_
  intro des
  have h := congrFun (congrFun des.povm_sum u) v
  rw [Matrix.sum_apply] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [effect, Design.povm, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  ring

/-- The independent Haar integrations give exactly a half-identity on
each ordinary box and sign block, including off-diagonal wire entries. -/
theorem rawK_heads_ordinary (i : TC.Dat k) (s : Bool) (f : Fin 2)
    (u₁ v₁ u₂ v₂ : TC.Dat k) :
    (∫ g, ∫ h, ((rawK true g h)ᴴ * rawK true g h)
        (some (sideLab s (.ord f u₁ v₁))) (some (sideLab s (.ord f u₂ v₂)))
        ∂unitLaw i ∂unitLaw i) =
      (2 : ℂ)⁻¹ * (1 : CMatrix (TC.Dat k)) u₁ u₂ * (1 : CMatrix (TC.Dat k)) v₁ v₂ := by
  calc
    _ = ∫ g, ∫ h, (2 : ℂ)⁻¹ * effect g u₁ u₂ * effect h v₁ v₂ ∂unitLaw i ∂unitLaw i := by
      refine integral_congr_ae ((ae_unitLaw i).mono fun g hg => ?_)
      refine integral_congr_ae ((ae_unitLaw i).mono fun h hh => ?_)
      simp [rawK_heads_effect hg hh, ordPart_sideLab]
    _ = _ := by
      simp_rw [integral_const_mul, integral_effect_entry, integral_mul_const, integral_const_mul,
        integral_effect_entry]

/-- Total heads mass on the entire register, including blank and mark states. -/
theorem rawK_heads_integrated (i : TC.Dat k) (c₁ c₂ : Option (LC.Lab2 k ⊕ LC.Lab2 k)) :
    (∫ g, ∫ h, ((rawK true g h)ᴴ * rawK true g h) c₁ c₂ ∂unitLaw i ∂unitLaw i) =
      if c₁ = c₂ then if (ordPart c₁).isSome then (2 : ℂ)⁻¹ else 0 else 0 := by
  cases h1 : ordPart c₁ with
  | none =>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, rawK, h1]
  | some p₁ =>
    rcases p₁ with ⟨s₁, f₁, u₁, v₁⟩
    cases h2 : ordPart c₂ with
    | none =>
      have hn : c₁ ≠ c₂ := by
        intro e
        rw [e, h2] at h1
        contradiction
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, rawK, h2, hn]
    | some p₂ =>
      rcases p₂ with ⟨s₂, f₂, u₂, v₂⟩
      by_cases hs : s₁ = s₂ ∧ f₁ = f₂
      · obtain ⟨rfl, rfl⟩ := hs
        rw [(coin_ordPart_iff _ _ _ _ _).mp h1, (coin_ordPart_iff _ _ _ _ _).mp h2,
          rawK_heads_ordinary]
        cases s₁ <;> by_cases hu : u₁ = u₂ <;> by_cases hv : v₁ = v₂ <;>
          simp [sideLab, Matrix.one_apply, hu, hv]
      · have hn : c₁ ≠ c₂ := by
          intro e
          rw [e, h2] at h1
          cases h1
          exact hs ⟨rfl, rfl⟩
        rw [if_neg hn]
        calc
          _ = ∫ _ : TC.Dat k → ℂ, ∫ _ : TC.Dat k → ℂ, (0 : ℂ) ∂unitLaw i ∂unitLaw i := by
            refine integral_congr_ae ((ae_unitLaw i).mono fun g hg => ?_)
            refine integral_congr_ae ((ae_unitLaw i).mono fun h hh => ?_)
            simp [rawK_heads_effect hg hh, h1, h2, hs]
          _ = _ := by simp

/-- The two possible coin branches preserve the identity before any
other processing or compression. -/
theorem rawK_slot_complete (i : TC.Dat k) (g₀ h₀ : TC.Dat k → ℂ)
    (c₁ c₂ : Option (LC.Lab2 k ⊕ LC.Lab2 k)) :
    ((rawK false g₀ h₀)ᴴ * rawK false g₀ h₀) c₁ c₂ +
      (∫ g, ∫ h, ((rawK true g h)ᴴ * rawK true g h) c₁ c₂ ∂unitLaw i ∂unitLaw i) =
      (1 : CMatrix _) c₁ c₂ := by
  rw [rawK_tails_effect, rawK_heads_integrated, Matrix.one_apply]
  split_ifs <;> norm_num

end

end Indefinite.LApp.Haar
