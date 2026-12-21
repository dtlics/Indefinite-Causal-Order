import Indefinite.V2HaarUnequalAbsent
import Indefinite.V2HaarUnequalAlign

/-!
# Ordinary short-list inputs on supported records

The environment type allows a mark label on either side. Only the long box
can produce such a label. This verifies that the short-list mask used in
the operator definitions agrees on supported columns with the prescription
that keeps precisely the earlier unsampled ordinary calls.
-/

set_option autoImplicit false
open scoped Matrix Kronecker
open Matrix QIT

namespace Indefinite.LApp.Haar.Unequal

open LC

noncomputable section

variable {k L D : ℕ}

/-- Restrict the mask to ordinary inputs of the given environment column. -/
def priorOrdinary (pat b : Fin L → Bool) (κ : Env2 L k) (t : Fin L) :
    Finset (TC.Addr L) :=
  priorRegs (Finset.univ.filter fun j : Fin L =>
    pat j = true ∧ b j = false ∧ (wtOrdPart (κ j)).isSome = true) TC.Addr.slotIn t

theorem priorOrdinary_subset (pat b : Fin L → Bool) (κ : Env2 L k) (t : Fin L) :
    priorOrdinary pat b κ t ⊆ priorInputs pat b t := by
  intro q h
  rw [priorOrdinary, mem_priorRegs] at h
  obtain ⟨j, hj, hlt, rfl⟩ := h
  obtain ⟨hp, hb, _⟩ := (Finset.mem_filter.mp hj).2
  exact (slotIn_mem_priorInputs pat b t j).mpr ⟨⟨hp, hb⟩, hlt⟩

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

private theorem path_zero {A B : Lab2 k → CMatrix (Fin D)}
    (e : Fin P.L → Lab2 k ⊕ Lab2 k) (j : Fin P.L) (hj : P.slotKraus A B j (e j) = 0) :
    P.pathOp A B e = 0 := by
  have aux : ∀ t : ℕ, (j : ℕ) < t → P.prefixOp A B e t = 0 := by
    intro t
    induction t with
    | zero => exact fun h => (Nat.not_lt_zero _ h).elim
    | succ t ih =>
      intro h
      by_cases ht : t < P.L
      · rw [P.prefixOp_succ A B e ht]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | he
        · rw [ih hlt, Matrix.mul_zero]
        · have he' : (⟨t, ht⟩ : Fin P.L) = j := Fin.ext he.symm
          rw [he', TC.Protocol.stepOp, hj, Matrix.zero_kronecker, Matrix.mul_zero,
            Matrix.zero_mul]
      · rw [P.prefixOp_succ_of_le A B e (not_lt.mp ht)]
        exact ih (lt_of_lt_of_le j.isLt (not_lt.mp ht))
  exact aux P.L j.isLt

variable (A : Matrix (Fin D × Lab2 k) (Fin D) ℂ) (U : Theta2 k)
  (ψ : (Fin 2 × Fin D) × Ref k → ℂ)

private theorem short_final (ω : OmegaOut2 P k)
    (h : final P A (boxB2 S U) ψ ω ≠ 0)
    (j : Fin P.L) (hj : P.pattern j = true) :
    (wtOrdPart (ω.2.2 j)).isSome = true ∨
    (TC.HasData.inField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.get (ω.2.2 j) = none := by
  have hfilled : ∀ i : Fin P.L, ∃ l, ω.2.2 i = some l := by
    intro i
    cases hi : ω.2.2 i with
    | none => exact (h (final_apply_of_eq_none P A (boxB2 S U) ψ hi)).elim
    | some l => exact ⟨l, rfl⟩
  choose e he using hfilled
  have hn : P.slotKraus (TC.krausOf A) (TC.krausOf (boxB2 S U)) j (e j) ≠ 0 := by
    intro hz
    apply h
    have hω : ω = ((ω.1.1, ω.1.2), ω.2.1, fun i => some (e i)) :=
      Prod.ext rfl (Prod.ext rfl (funext he))
    rw [hω, final_apply_some]
    simp only [TC.Protocol.kraus_apply, path_zero P e j hz, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
  rw [he j]
  rw [TC.Protocol.slotKraus, hj, krausOf_boxB2] at hn
  cases heq : e j with
  | inl l =>
    exfalso
    rw [heq] at hn
    exact hn rfl
  | inr l =>
    rw [heq] at hn
    cases l with
    | ord f u v => exact Or.inl rfl
    | mark f u v => exact (hn rfl).elim
    | bot => exact Or.inr rfl
    | unused => exact Or.inr rfl

variable (b : Fin P.L → Bool) (x : Draws k P.L)

theorem short_measurement_support (ω : OmegaOut2 P k)
    (h : (rawOut P b x *ᵥ final P A (boxB2 S U) ψ) ω ≠ 0)
    (j : Fin P.L) (hj : P.pattern j = true) (hb : b j = false) :
    (wtOrdPart (ω.2.2 j)).isSome = true ∨
      ((wtEnvRegs P.L k).lens (.slotIn j)).get ω.2.2 = none := by
  change (wtOrdPart (ω.2.2 j)).isSome = true ∨
    (TC.HasData.inField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.get (ω.2.2 j) = none
  by_contra hh
  apply h
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hv : final P A (boxB2 S U) ψ v = 0
  · rw [hv, mul_zero]
  have hne : ω.2.2 j ≠ v.2.2 j := by
    intro he
    exact hh (he.symm ▸ short_final P S A U ψ v hv j hj)
  have hz : rawEnv b x ω.2.2 v.2.2 = 0 := by
    simp only [rawEnv, Matrix.of_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp only [rawK, hb, Bool.false_eq_true, ↓reduceIte, Matrix.diagonal_apply_ne _ hne]
  simp only [rawOut, rawRef, lift, envToRefEnv, Matrix.kroneckerMap_apply, hz, mul_zero,
    zero_mul]

/-- On every supported measurement branch, the transferred input and its
operator normalizer are unchanged when the earlier unsampled slots are
explicitly restricted to ordinary calls. -/
theorem short_ordinary_factors {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 8) (hk : 2 ≤ k)
    (ω : OmegaOut2 P k) (h : (rawOut P b x *ᵥ final P A (boxB2 S U) ψ) ω ≠ 0)
    (i : Fin P.L) (hi : P.pattern i = true) (κ' : Env2 P.L k) :
    let z := weights P.pattern (cs.lam / HP.β) b (inputs P.pattern HP.a b x)
    let T := priorOrdinary P.pattern b ω.2.2 i
    let ℛ := wtEnvRegs P.L k
    z.1 i κ' ω.2.2 = transferWeight ℛ (.slotIn i) T (cs.lam / HP.β) κ' ω.2.2 ∧
    z.2.1 i κ' ω.2.2 = transNormalizer ℛ (.slotIn i) T (cs.lam / HP.β) κ' ω.2.2 := by
  obtain ⟨h0, h1, hQ⟩ := short_scale P HP b hc hlam i
  simp only [weights, hi, Bool.true_eq_false, ↓reduceIte]
  refine (remove_missing (wtEnvRegs P.L k) h0 h1 hk (slotIn_notMem_priorInputs P.pattern b i)
    hQ (priorOrdinary_subset P.pattern b ω.2.2 i) κ' ω.2.2 ?_).2
  intro q hq hnot
  obtain ⟨j, ⟨hj, hb⟩, hlt, rfl⟩ := (mem_priorInputs P.pattern b i q).mp hq
  rcases short_measurement_support P S A U ψ b x ω h j hj hb with hord | hnone
  · apply False.elim
    apply hnot
    rw [priorOrdinary, mem_priorRegs]
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hb, hord⟩, hlt, rfl⟩
  · exact hnone

end

end Indefinite.LApp.Haar.Unequal
