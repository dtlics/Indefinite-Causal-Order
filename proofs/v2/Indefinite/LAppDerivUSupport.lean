import Indefinite.LAppDerivSupply

/-! # A-side history support, normalization and sign orthogonality -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT

namespace Indefinite.LApp

noncomputable section


/-! ### `supA_bad_mass_le_exp_of_le`: `Good`-sample tail bound for the `A`-supply run -/

namespace LAppDerivUVAAux

section SupAGood

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
  (des : Design (TC.Dat k)) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k) (m : ℕ)

abbrev supA_slots := supSlotMatrix P S p false h₀ θ m

abbrev supA_recHist (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (r : SampleSeq P.L des) (t : ℕ) :
    LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  LC.historyWith P (fun j =>
    envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j (regKraus des (r j)) *
      supA_slots P S p h₀ θ m j) ψ t

theorem re_star_dot_self_supA {α : Type*} [Fintype α] (v : α → ℂ) :
    (star v ⬝ᵥ v).re = ∑ a, ‖v a‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem supA_midOp_isometry' (j : Fin P.L) :
    (LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j)ᴴ *
      LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j = 1 := by
  have hu := Matrix.mem_unitaryGroup_iff'.mp (P.mid_unitary j)
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  by_cases h2 : a.2 = b.2
  · rw [Finset.sum_comm, Finset.sum_eq_single a.2]
    · simp only [Matrix.conjTranspose_apply, LC.midOp, Matrix.kroneckerMap_apply,
        Matrix.one_apply, h2, if_true, mul_one]
      have h := congrFun (congrFun hu a.1) b.1
      simp only [Matrix.mul_apply, Matrix.one_apply] at h
      simpa [Matrix.star_apply, Prod.ext_iff, h2] using h
    · intro y _ hy
      exact Finset.sum_eq_zero fun x _ => by
        simp [Matrix.conjTranspose_apply, LC.midOp, Matrix.kroneckerMap_apply,
          Matrix.one_apply, hy]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  · rw [if_neg (fun h => h2 (congrArg Prod.snd h))]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    simp only [Matrix.conjTranspose_apply, LC.midOp, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h1 : y = a.2
    · subst h1; simp [h2]
    · simp [h1]

theorem supA_envRegOp_counter (j : Fin P.L) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
    (ω' ω : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k))
    (hne : envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j M ω' ω ≠ 0) :
    ω'.2.1.2 = ω.2.1.2 ∧ ω'.2.1.1 = ω.2.1.1 ∧ ω'.1 = ω.1 ∧
      Function.update ω'.2.2 j none = Function.update ω.2.2 j none := by
  simp only [envRegOp_apply] at hne
  have hc : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
      Function.update ω'.2.2 j none = Function.update ω.2.2 j none := by
    by_contra h; exact hne (if_neg h)
  exact ⟨congrArg Prod.snd hc.2.1, congrArg Prod.fst hc.2.1, hc.1, hc.2.2⟩

theorem supA_recHist_inv (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0)
    (r : SampleSeq P.L des) (t : ℕ)
    (ω : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k))
    (hne : supA_recHist P S des p h₀ θ m ψ r t ω ≠ 0) :
    (ω.2.1.2.1 : ℕ) ≤ countSideBefore P false t ∧
      ∀ j : Fin P.L, t ≤ j.1 → ω.2.2 j = none := by
  induction t generalizing ω with
  | zero =>
    rw [supA_recHist, LC.historyWith_zero, LC.initVec] at hne
    split_ifs at hne with hκ
    · obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hw := right_ne_zero_of_mul hi
      rcases hψ_sup (i, ω.2.1) with h0 | h0
      · exact ⟨by rw [h0]; simp [countSideBefore], fun j _ => by rw [hκ]; rfl⟩
      · exact absurd h0 hw
    · exact absurd rfl hne
  | succ t ih =>
    by_cases ht : t < P.L
    · rw [supA_recHist, LC.historyWith_succ P _ _ ht] at hne
      obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
        simpa [Matrix.mulVec, dotProduct] using hne)
      have hm := left_ne_zero_of_mul h1
      have hmid_eq : ω.2 = ω₁.2 := by
        simp only [LC.midOp, Matrix.kroneckerMap_apply, Matrix.one_apply] at hm
        by_contra h; rw [if_neg h, mul_zero] at hm; exact hm rfl
      have hr1 : ((envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) ⟨t, ht⟩ (regKraus des (r ⟨t, ht⟩)) *
            supA_slots P S p h₀ θ m ⟨t, ht⟩) *ᵥ
            LC.historyWith P (fun j => envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j (regKraus des (r j)) *
              supA_slots P S p h₀ θ m j) ψ t) ω₁ ≠ 0 := right_ne_zero_of_mul h1
      rw [← Matrix.mulVec_mulVec] at hr1
      obtain ⟨ω₂, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
        simpa [Matrix.mulVec, dotProduct] using hr1)
      have henv := supA_envRegOp_counter P m ⟨t, ht⟩ _ ω₁ ω₂ (left_ne_zero_of_mul h2)
      obtain ⟨ω₃, _, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
        simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h2)
      have hslot_ne := left_ne_zero_of_mul h3
      have hstep := supSlotMatrix_counter_le P S p false h₀ θ m ⟨t, ht⟩ ω₂ ω₃ hslot_ne
      have hprev := ih ω₃ (right_ne_zero_of_mul h3)
      have hupd_slot : Function.update ω₂.2.2 ⟨t, ht⟩ none = Function.update ω₃.2.2 ⟨t, ht⟩ none := by
        simp only [supA_slots, supSlotMatrix, Matrix.of_apply] at hslot_ne
        by_contra h; exact hslot_ne (if_neg fun hc => h hc.2.2.2)
      have hcnt : countSideBefore P false (t + 1) =
          countSideBefore P false t + if P.pattern ⟨t, ht⟩ = false then 1 else 0 := by
        unfold countSideBefore
        have hfilt : Finset.univ.filter (fun j : Fin P.L => P.pattern j = false ∧ (j : ℕ) < t + 1) =
            (Finset.univ.filter fun j : Fin P.L => P.pattern j = false ∧ (j : ℕ) < t) ∪
            (if P.pattern ⟨t, ht⟩ = false then {⟨t, ht⟩} else ∅) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          split_ifs with hpt
          · simp only [Finset.mem_singleton]
            constructor
            · rintro ⟨hp, hj⟩; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | h
              · exact Or.inl ⟨hp, h⟩
              · exact Or.inr (Fin.ext h)
            · rintro (⟨hp, hj⟩ | rfl)
              · exact ⟨hp, Nat.lt_succ_of_lt hj⟩
              · exact ⟨hpt, Nat.lt_succ_self t⟩
          · simp only [Finset.notMem_empty, or_false]
            constructor
            · rintro ⟨hp, hj⟩; refine ⟨hp, ?_⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | h
              · exact h
              · exact absurd ((Fin.ext h : j = ⟨t, ht⟩) ▸ hp) hpt
            · rintro ⟨hp, hj⟩; exact ⟨hp, Nat.lt_succ_of_lt hj⟩
        rw [hfilt, Finset.card_union_of_disjoint]
        · split_ifs <;> simp
        · split_ifs <;> simp [Finset.disjoint_singleton_right]
      refine ⟨?_, fun j hj => ?_⟩
      · have hsr : ω.2.1.2 = ω₂.2.1.2 := by rw [congrArg (fun q => q.1.2) hmid_eq, henv.1]
        rw [hsr, hcnt]; omega
      · have hjt : j ≠ ⟨t, ht⟩ := fun h => by subst h; dsimp at hj; omega
        have he1 : ω.2.2 j = ω₁.2.2 j := congrFun (congrArg Prod.snd hmid_eq) j
        have he2 : ω₁.2.2 j = ω₂.2.2 j := by simpa [hjt] using congrFun henv.2.2.2 j
        have he3 : ω₂.2.2 j = ω₃.2.2 j := by simpa [hjt] using congrFun hupd_slot j
        rw [he1, he2, he3]; exact hprev.2 j (by omega)
    · rw [supA_recHist, LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)] at hne
      have hprev := ih ω hne
      have hcnt : countSideBefore P false (t + 1) = countSideBefore P false t := by
        unfold countSideBefore; congr 1; ext j
        have := j.2; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr_right fun _ => by omega
      exact ⟨hcnt ▸ hprev.1, fun j hj => hprev.2 j (by omega)⟩

theorem supA_norm_slot_eq (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0)
    (r : SampleSeq P.L des) (i : Fin P.L) :
    ∑ ω, ‖(supA_slots P S p h₀ θ m i *ᵥ supA_recHist P S des p h₀ θ m ψ r i) ω‖ ^ 2 =
      ∑ ω, ‖supA_recHist P S des p h₀ θ m ψ r i ω‖ ^ 2 := by
  set v := supA_recHist P S des p h₀ θ m ψ r i
  have hC : ((∑ ω, ‖(supA_slots P S p h₀ θ m i *ᵥ v) ω‖ ^ 2 : ℝ) : ℂ) =
      ((∑ ω, ‖v ω‖ ^ 2 : ℝ) : ℂ) := by
    have hre_eq : ∀ u : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ,
        ((∑ ω, ‖u ω‖ ^ 2 : ℝ) : ℂ) = star u ⬝ᵥ u := fun u => by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hre_eq, hre_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec]
    calc ∑ ω₁, star (v ω₁) * ∑ ω₂, ((supA_slots P S p h₀ θ m i)ᴴ * supA_slots P S p h₀ θ m i) ω₁ ω₂ * v ω₂
        = ∑ ω₁, ∑ ω₂, star (v ω₁) *
            (((supA_slots P S p h₀ θ m i)ᴴ * supA_slots P S p h₀ θ m i) ω₁ ω₂ * v ω₂) :=
          Finset.sum_congr rfl fun ω₁ _ => Finset.mul_sum _ _ _
      _ = ∑ ω₁, ∑ ω₂, star (v ω₁) * (if ω₁ = ω₂ then v ω₂ else 0) := by
          refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
          by_cases hv1 : v ω₁ = 0
          · simp [hv1]
          · by_cases hv2 : v ω₂ = 0
            · simp [hv2]
            · have h1 := supA_recHist_inv P S des p h₀ θ m ψ hψ_sup r i ω₁ hv1
              have h2 := supA_recHist_inv P S des p h₀ θ m ψ hψ_sup r i ω₂ hv2
              rw [supSlotMatrix_iso_of_lt P S hp false h₀ θ m i ω₁ ω₂
                (fun hpi => lt_of_le_of_lt h1.1 ((countSideBefore_lt_countSide P false i.2 hpi).trans_le hm))
                (fun hpi => lt_of_le_of_lt h2.1 ((countSideBefore_lt_countSide P false i.2 hpi).trans_le hm))]
              by_cases he : ω₁ = ω₂
              · subst he; simp [LC.blankProj, Matrix.diagonal_apply, h1.2 i le_rfl]
              · simp [LC.blankProj, Matrix.diagonal_apply, he]
      _ = ∑ ω₁, star (v ω₁) * v ω₁ := by
          refine Finset.sum_congr rfl fun ω₁ _ => by simp
  exact_mod_cast hC

theorem supA_sum_norm_succ (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0)
    (i : Fin P.L) (r : SampleSeq P.L des) :
    ∑ x : SampleRec des, ∑ ω,
        ‖supA_recHist P S des p h₀ θ m ψ (Function.update r i x) ((i : ℕ) + 1) ω‖ ^ 2 =
      ∑ ω, ‖supA_recHist P S des p h₀ θ m ψ r i ω‖ ^ 2 := by
  have hmid_norm : ∀ u : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ,
      ∑ ω, ‖(LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ u) ω‖ ^ 2 =
        ∑ ω, ‖u ω‖ ^ 2 := fun u => by
    have hC : ((∑ ω, ‖(LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ u) ω‖ ^ 2 : ℝ) : ℂ) =
        ((∑ ω, ‖u ω‖ ^ 2 : ℝ) : ℂ) := by
      have hre_eq : ∀ v : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ,
          ((∑ ω, ‖v ω‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := fun v => by
        simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hre_eq, hre_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        supA_midOp_isometry' P m i, Matrix.one_mulVec]
    exact_mod_cast hC
  have hcongr : ∀ (t : ℕ) (r₁ r₂ : SampleSeq P.L des), (∀ j : Fin P.L, j.1 < t → r₁ j = r₂ j) →
      supA_recHist P S des p h₀ θ m ψ r₁ t = supA_recHist P S des p h₀ θ m ψ r₂ t := fun t r₁ r₂ h => by
    induction t with
    | zero => simp [supA_recHist, LC.historyWith_zero]
    | succ t ih =>
      by_cases ht : t < P.L
      · simp only [supA_recHist, LC.historyWith_succ P _ _ ht]
        rw [h ⟨t, ht⟩ (Nat.lt_succ_self t)]
        have hiht : LC.historyWith P (fun j => envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j (regKraus des (r₁ j)) *
            supA_slots P S p h₀ θ m j) ψ t =
          LC.historyWith P (fun j => envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j (regKraus des (r₂ j)) *
            supA_slots P S p h₀ θ m j) ψ t := ih (fun j hj => h j (by omega))
        rw [hiht]
      · simp only [supA_recHist, LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)]
        exact ih (fun j hj => h j (by omega))
  have hterm : ∀ x : SampleRec des,
      ∑ ω, ‖supA_recHist P S des p h₀ θ m ψ (Function.update r i x) ((i : ℕ) + 1) ω‖ ^ 2 =
        ((regKraus des x)ᴴ * regKraus des x *
          regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i
            (supA_slots P S p h₀ θ m i *ᵥ supA_recHist P S des p h₀ θ m ψ r i)).trace.re := fun x => by
    rw [supA_recHist, LC.historyWith_succ P _ _ i.2, hmid_norm, Function.update_self,
      ← Matrix.mulVec_mulVec]
    have hprev : LC.historyWith P (fun j => envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j
          (regKraus des (Function.update r i x j)) * supA_slots P S p h₀ θ m j) ψ i.1 =
        supA_recHist P S des p h₀ θ m ψ r i.1 :=
      hcongr i.1 (Function.update r i x) r (fun j hj =>
        Function.update_of_ne (show j ≠ i from fun h => by have := congrArg Fin.val h; omega) x r)
    rw [hprev]
    exact norm_envRegOp_mulVec i (regKraus des x) _
  simp_rw [hterm, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul,
    regKraus_complete des, Matrix.one_mul]
  rw [trace_regState, supA_norm_slot_eq P S des p h₀ θ m hp hm ψ hψ_sup r i, Complex.ofReal_re]

theorem supA_postOp_normSq (u : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ ω, ‖(LC.postOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ u) ω‖ ^ 2 =
      ∑ ω, ‖u ω‖ ^ 2 := by
  rw [← re_star_dot_self_supA, ← re_star_dot_self_supA]
  exact congrArg Complex.re (by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      LC.postOp_isometry, Matrix.one_mulVec])

theorem supA_recHist_congr (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (t : ℕ) {r₁ r₂ : SampleSeq P.L des} (h : ∀ j : Fin P.L, j.1 < t → r₁ j = r₂ j) :
    supA_recHist P S des p h₀ θ m ψ r₁ t = supA_recHist P S des p h₀ θ m ψ r₂ t := by
  induction t with
  | zero => simp [supA_recHist, LC.historyWith_zero]
  | succ t ih =>
    by_cases ht : t < P.L
    · simp only [supA_recHist, LC.historyWith_succ P _ _ ht]
      rw [h ⟨t, ht⟩ (Nat.lt_succ_self t),
        show LC.historyWith P (fun j => envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j (regKraus des (r₁ j)) *
            supA_slots P S p h₀ θ m j) ψ t =
          LC.historyWith P (fun j => envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j (regKraus des (r₂ j)) *
            supA_slots P S p h₀ θ m j) ψ t from ih (fun j hj => h j (by omega))]
    · simp only [supA_recHist, LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)]
      exact ih (fun j hj => h j (by omega))

theorem supA_mass_sum_of_le (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    ∑ r : SampleSeq P.L des, ∑ ω,
        ‖LC.finalWith P (fun j =>
          envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j (regKraus des (r j)) *
            supA_slots P S p h₀ θ m j) ψ ω‖ ^ 2 = 1 := by
  have hprefix : ∀ t : ℕ, t ≤ P.L →
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, t ≤ j.1 → r j = none),
        ∑ ω, ‖supA_recHist P S des p h₀ θ m ψ r t ω‖ ^ 2 = 1 := by
    intro t ht; induction t with
    | zero =>
      have hsing : Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, 0 ≤ j.1 → r j = none) =
          {fun _ => none} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => funext fun j => h j (Nat.zero_le _), fun h j _ => congrFun h j⟩
      rw [hsing, Finset.sum_singleton]
      have hC : ((∑ ω, ‖supA_recHist P S des p h₀ θ m ψ (fun _ => none) 0 ω‖ ^ 2 : ℝ) : ℂ) =
          ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
        have hre_eq : ∀ {α : Type} [Fintype α] (v : α → ℂ),
            ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := fun v => by
          simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hre_eq (supA_recHist P S des p h₀ θ m ψ (fun _ => none) 0), hre_eq ψ,
          supA_recHist, LC.historyWith_zero]
        have hinit : ∀ ω : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k),
            LC.initVec P (LC.Lab2 k) (LC.Lab2 k) ψ ω =
              if ω.2.2 = fun _ => none then ∑ i, P.pre ω.1 i * ψ (i, ω.2.1) else 0 := fun _ => rfl
        simp only [dotProduct, Pi.star_apply, hinit]
        rw [Fintype.sum_prod_type_right]
        have hsum_k : ∑ q : (LC.Ref k × SupRem k m) × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              ∑ x : Fin D × P.Mem, star (if q.2 = fun _ => none then ∑ i, P.pre x i * ψ (i, q.1) else 0) *
                (if q.2 = fun _ => none then ∑ i, P.pre x i * ψ (i, q.1) else 0) =
            ∑ r : LC.Ref k × SupRem k m, ∑ x : Fin D × P.Mem,
              star (∑ i, P.pre x i * ψ (i, r)) * (∑ i, P.pre x i * ψ (i, r)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single (fun _ => none)]
          · simp
          · intro κ _ hκ; simp [hκ]
          · intro hm'; exact absurd (Finset.mem_univ _) hm'
        rw [hsum_k]
        rw [Fintype.sum_prod_type_right (f := fun a : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) =>
          star (ψ a) * ψ a)]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hpre_iso : P.preᴴ * P.pre = 1 := P.pre_iso
        let vr : Fin 2 × Fin D → ℂ := fun i => ψ (i, r)
        have hdot := congrArg (fun M : Matrix (Fin 2 × Fin D) (Fin 2 × Fin D) ℂ => star vr ⬝ᵥ (M *ᵥ vr)) hpre_iso
        dsimp only at hdot
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, Matrix.one_mulVec] at hdot
        have hl : star (P.pre *ᵥ vr) ⬝ᵥ (P.pre *ᵥ vr) =
            ∑ x : Fin D × P.Mem, star (∑ i : Fin 2 × Fin D, P.pre x i * ψ (i, r)) *
              (∑ i : Fin 2 × Fin D, P.pre x i * ψ (i, r)) := rfl
        have hr : star vr ⬝ᵥ vr = ∑ i : Fin 2 × Fin D, star (ψ (i, r)) * ψ (i, r) := rfl
        exact hl.symm.trans (hdot.trans hr)
      have hreal : ∑ ω, ‖supA_recHist P S des p h₀ θ m ψ (fun _ => none) 0 ω‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
        exact_mod_cast hC
      exact hreal.trans hψ
    | succ t ih =>
      let j : Fin P.L := ⟨t, by omega⟩
      have hbij : ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ q : Fin P.L, t + 1 ≤ q.1 → r q = none),
            ∑ ω, ‖supA_recHist P S des p h₀ θ m ψ r (t + 1) ω‖ ^ 2 =
          ∑ r₀ ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ q : Fin P.L, t ≤ q.1 → r q = none),
            ∑ x : SampleRec des, ∑ ω,
              ‖supA_recHist P S des p h₀ θ m ψ (Function.update r₀ j x) (t + 1) ω‖ ^ 2 := by
        rw [show (∑ r₀ ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ q : Fin P.L, t ≤ q.1 → r q = none),
              ∑ x : SampleRec des, ∑ ω,
                ‖supA_recHist P S des p h₀ θ m ψ (Function.update r₀ j x) (t + 1) ω‖ ^ 2) =
            ∑ pr ∈ (Finset.univ.filter (fun r : SampleSeq P.L des => ∀ q : Fin P.L, t ≤ q.1 → r q = none)).product Finset.univ,
              ∑ ω, ‖supA_recHist P S des p h₀ θ m ψ (Function.update pr.1 j pr.2) (t + 1) ω‖ ^ 2 from
          (Finset.sum_product' _ _ _).symm]
        refine Finset.sum_bij (fun (r : SampleSeq P.L des) _ => (Function.update r j none, r j)) ?_ ?_ ?_ ?_
        · intro r hr; dsimp only
          refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun q hq => ?_⟩, Finset.mem_univ _⟩
          by_cases hqj : q = j
          · subst hqj; simp
          · dsimp only; rw [Function.update_of_ne hqj]
            exact (Finset.mem_filter.mp hr).2 q (by have : q.1 ≠ t := fun h => hqj (Fin.ext h); omega)
        · intro r₁ _ r₂ _ h; dsimp only at h; funext q
          by_cases hqj : q = j
          · subst hqj; exact congrArg Prod.snd h
          · simpa [hqj] using congrFun (congrArg Prod.fst h) q
        · intro ⟨r₀, x⟩ hpr; have hr₀ := (Finset.mem_filter.mp (Finset.mem_product.mp hpr).1).2
          refine ⟨Function.update r₀ j x, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun q hq => by
            have hqj : q ≠ j := fun h => by have := congrArg Fin.val h; dsimp [j] at this; omega
            rw [Function.update_of_ne hqj]; exact hr₀ q (by omega)⟩, ?_⟩
          dsimp only
          refine Prod.ext ?_ (by simp)
          rw [Function.update_idem]; exact funext fun q => by
            by_cases hqj : q = j
            · subst hqj; simpa using (hr₀ j (le_refl t)).symm
            · simp [hqj]
        · intro r _; simp [Function.update_eq_self]
      rw [hbij]
      simp_rw [show ∀ r₀, ∑ x : SampleRec des, ∑ ω,
            ‖supA_recHist P S des p h₀ θ m ψ (Function.update r₀ j x) (t + 1) ω‖ ^ 2 =
          ∑ ω, ‖supA_recHist P S des p h₀ θ m ψ r₀ t ω‖ ^ 2 from fun r₀ =>
        supA_sum_norm_succ P S des p h₀ θ m hp hm ψ hψ_sup j r₀]
      exact ih (by omega)
  have hfilt : Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, P.L ≤ j.1 → r j = none) =
      Finset.univ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro j hj; omega
  have hfinal : ∀ r, ∑ ω, ‖LC.finalWith P (fun j =>
      envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j (regKraus des (r j)) *
        supA_slots P S p h₀ θ m j) ψ ω‖ ^ 2 =
      ∑ ω, ‖supA_recHist P S des p h₀ θ m ψ r P.L ω‖ ^ 2 := fun r => by
    rw [LC.finalWith_def]; exact supA_postOp_normSq P m _
  simp_rw [hfinal]
  rw [← hfilt]; exact hprefix P.L le_rfl

def supA_law (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : Records P.L (fun _ => SampleRec des) :=
  Records.ofMass
    (fun r => ∑ ω, ‖LC.finalWith P (fun j =>
      envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j (regKraus des (r j)) *
        supA_slots P S p h₀ θ m j) ψ ω‖ ^ 2)
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (supA_mass_sum_of_le P S des p h₀ θ m hp hm ψ hψ_sup hψ)

theorem supA_law_prefixMass (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (t : ℕ) (r : SampleSeq P.L des) :
    (supA_law P S des p h₀ θ m hp hm ψ hψ_sup hψ).prefixMass t r =
      ∑ ω, ‖supA_recHist P S des p h₀ θ m ψ r t ω‖ ^ 2 := by
  have hL : ∀ r', ∑ ω, ‖supA_recHist P S des p h₀ θ m ψ r' P.L ω‖ ^ 2 =
      (supA_law P S des p h₀ θ m hp hm ψ hψ_sup hψ).mass r' := fun r' => by
    rw [supA_law, Records.mass_ofMass, LC.finalWith_def, supA_postOp_normSq P m]
  by_cases ht : t ≤ P.L
  · exact (supA_law P S des p h₀ θ m hp hm ψ hψ_sup hψ).prefixMass_eq_of_marginal
      (fun s r' => ∑ ω, ‖supA_recHist P S des p h₀ θ m ψ r' s ω‖ ^ 2)
      hL (fun i r' => supA_sum_norm_succ P S des p h₀ θ m hp hm ψ hψ_sup i r') ht r
  · have hge : P.L ≤ t := (not_le.mp ht).le
    rw [(supA_law P S des p h₀ θ m hp hm ψ hψ_sup hψ).prefixMass_of_le hge r,
      supA_recHist, LC.historyWith_of_le P _ ψ hge, ← supA_recHist]
    exact (hL r).symm

theorem supA_trace_kron_one_right (E : CMatrix (TC.Dat k)) (M : CMatrix (TC.Dat k × TC.Dat k)) :
    ((E ⊗ₖ (1 : CMatrix (TC.Dat k))) * M).trace = (E * QIT.partialTraceB M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  trans (∑ v : TC.Dat k, ∑ u' : TC.Dat k, E u u' * M (u', v) (u, v))
  · refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_eq_single v]
    · simp
    · intro v' _ hv'; simp [Ne.symm hv']
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u' _ => by rw [← Finset.mul_sum]; rfl

theorem supA_trace_kron_one_left (E : CMatrix (TC.Dat k)) (M : CMatrix (TC.Dat k × TC.Dat k)) :
    (((1 : CMatrix (TC.Dat k)) ⊗ₖ E) * M).trace = (E * QIT.partialTraceA M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
  trans (∑ u : TC.Dat k, ∑ v' : TC.Dat k, E v v' * M (u, v') (u, v))
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hu'; simp [Ne.symm hu']
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v' _ => by rw [← Finset.mul_sum]; rfl

theorem supA_slot_side (i : Fin P.L) (v : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (ω : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k))
    (hω : ∀ l : LC.Lab2 k, ω.2.2 i ≠ some (sideLab (P.pattern i) l)) :
    (supA_slots P S p h₀ θ m i *ᵥ v) ω = 0 := by
  rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun ω' _ => ?_
  have hs0 : supA_slots P S p h₀ θ m i ω ω' = 0 := by
    simp only [supA_slots, supSlotMatrix, Matrix.of_apply]
    split_ifs with ha hb hc hd he hf
    · rw [LC.slotOp_apply]; split_ifs
      · cases hl : ω.2.2 i with
        | none => rfl
        | some lab => cases lab with
          | inl a => cases hpat : P.pattern i with
            | false => exact absurd (by simp [sideLab, hpat, hl]) (hω a)
            | true => simp [TC.Protocol.slotKraus, hpat]
          | inr b => cases hpat : P.pattern i with
            | false => simp [TC.Protocol.slotKraus, hpat]
            | true => exact absurd (by simp [sideLab, hpat, hl]) (hω b)
      · rfl
    · rfl
    · cases hl : ω.2.2 i with
      | none => rfl
      | some lab => cases lab with
        | inl a => cases hpat : P.pattern i with
          | false => exact absurd (by simp [sideLab, hpat, hl]) (hω a)
          | true => rw [hpat] at hb; simp at hb
        | inr b => cases hpat : P.pattern i with
          | false => exact hf.elim
          | true => exact absurd (by simp [sideLab, hpat, hl]) (hω b)
    · cases hl : ω.2.2 i with
      | none => simp
      | some lab => cases lab with
        | inl a => cases a with
          | ord f u v' => cases hpat : P.pattern i with
            | false => exact absurd (by simp [sideLab, hpat, hl]) (hω (.ord f u v'))
            | true => rw [hpat] at hb; simp at hb
          | mark f u v' =>
            exact absurd (by simp [sideLab, show P.pattern i = false by simpa using hb, hl]) (hω (.mark f u v'))
          | bot =>
            exact absurd (by simp [sideLab, show P.pattern i = false by simpa using hb, hl]) (hω .bot)
          | unused =>
            exact absurd (by simp [sideLab, show P.pattern i = false by simpa using hb, hl]) (hω .unused)
        | inr b => cases b with
          | ord f u v' => simp
          | _ => simp
    · cases hl : ω.2.2 i with
      | none => rfl
      | some lab => cases lab with
        | inl a => cases a with
          | ord f u v' => exact absurd (by simp [sideLab, show P.pattern i = false by simpa using hb, hl]) (hω (.ord f u v'))
          | _ => rfl
        | inr b => cases b with
          | ord f u v' => rfl
          | _ => rfl
    · rfl
    · have hpat : P.pattern i = false := by simpa using hb
      rw [LC.slotOp_apply]
      split_ifs
      · cases hl : ω.2.2 i with
        | none => rfl
        | some lab => cases lab with
          | inl a => exact absurd (by simp [sideLab, hpat, hl]) (hω a)
          | inr b => simp [TC.Protocol.slotKraus, hpat]
      · rfl
    · rfl
    · rfl
  rw [hs0, zero_mul]

set_option maxHeartbeats 800000 in
theorem supA_prefixMass_some (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (i : Fin P.L) (r : SampleSeq P.L des) (ku kv : Fin des.K) :
    (supA_law P S des p h₀ θ m hp hm ψ hψ_sup hψ).prefixMass ((i : ℕ) + 1)
        (Function.update r i (some (ku, kv))) =
      2⁻¹ * ((des.povm ku ⊗ₖ des.povm kv) *
        envPairState P i (supA_slots P S p h₀ θ m i *ᵥ supA_recHist P S des p h₀ θ m ψ r i)).trace.re := by
  have hmid_norm : ∀ u : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ,
      ∑ ω, ‖(LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ u) ω‖ ^ 2 =
        ∑ ω, ‖u ω‖ ^ 2 := fun u => by
    rw [← re_star_dot_self_supA, ← re_star_dot_self_supA]
    exact congrArg Complex.re (by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        supA_midOp_isometry' P m i, Matrix.one_mulVec])
  rw [supA_law_prefixMass, supA_recHist, LC.historyWith_succ P _ _ i.2, hmid_norm,
    Function.update_self, ← Matrix.mulVec_mulVec]
  rw [show LC.historyWith P (fun j => envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j
        (regKraus des (Function.update r i (some (ku, kv)) j)) * supA_slots P S p h₀ θ m j) ψ i.1 =
      supA_recHist P S des p h₀ θ m ψ (Function.update r i (some (ku, kv))) i.1 from rfl,
    supA_recHist_congr P S des p h₀ θ m ψ i.1 (r₁ := Function.update r i (some (ku, kv))) (r₂ := r)
      (fun j hj => Function.update_of_ne (show j ≠ i from fun h => by have := congrArg Fin.val h; omega) (some (ku, kv)) r),
    norm_envRegOp_mulVec]
  set v := supA_slots P S p h₀ θ m i *ᵥ supA_recHist P S des p h₀ θ m ψ r i
  have hord_iff : ∀ (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) s f u v', ordPart c = some (s, f, u, v') ↔ c = some (sideLab s (.ord f u v')) := by
    intro c s f u v'; cases c with
    | none => cases s <;> simp [ordPart, sideLab]
    | some l => cases l with
      | inl l => cases l <;> cases s <;> simp [ordPart, sideLab]
      | inr l => cases l <;> cases s <;> simp [ordPart, sideLab]
  have hreg_of_ord : ∀ (c₁ c₂ : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (s : Bool) (f : Fin 2)
      (u₀ v₀ : TC.Dat k), ordPart c₁ = some (s, f, u₀, v₀) → s ≠ P.pattern i →
      regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i v c₁ c₂ = 0 := by
    intro c₁ c₂ s f u₀ v₀ hc hs; simp only [regState, Matrix.of_apply]
    refine Finset.sum_eq_zero fun ω _ => ?_
    split_ifs
    · have hv0 : v (ω.1, ω.2.1, Function.update ω.2.2 i c₁) = 0 := by
        dsimp only [v]
        refine supA_slot_side P S p h₀ θ m i (supA_recHist P S des p h₀ θ m ψ r i)
          (ω.1, ω.2.1, Function.update ω.2.2 i c₁) fun l hl => ?_
        dsimp only at hl
        rw [Function.update_self, (hord_iff c₁ s f u₀ v₀).mp hc] at hl
        have := Option.some.inj hl; cases s <;> cases hb : P.pattern i <;> simp_all [sideLab]
      rw [hv0, zero_mul]
    · rfl
  let emb : Bool × Fin 2 × TC.Dat k × TC.Dat k → Option (LC.Lab2 k ⊕ LC.Lab2 k) :=
    fun q => some (sideLab q.1 (.ord q.2.1 q.2.2.1 q.2.2.2))
  have hinj : Function.Injective emb := by
    intro a b hab; cases ha : a.1 <;> cases hb : b.1 <;> simp [emb, ha, hb, sideLab] at hab
    · exact Prod.ext (ha.trans hb.symm) (Prod.ext hab.1 (Prod.ext hab.2.1 hab.2.2))
    · exact Prod.ext (ha.trans hb.symm) (Prod.ext hab.1 (Prod.ext hab.2.1 hab.2.2))
  have hsum_emb : ∀ g : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ,
      (∀ c, ordPart c = none → g c = 0) →
      ∑ c, g c = ∑ s : Bool, ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v' : TC.Dat k, g (emb (s, f, u, v')) := by
    intro g hg; rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image fun _ _ _ _ h => hinj h]; simp only [Fintype.sum_prod_type]
    · intro c _ hnot; apply hg; cases hc : ordPart c with
      | none => rfl
      | some q => exfalso; apply hnot; rcases q with ⟨s, f, u, v'⟩
                  exact Finset.mem_image.2 ⟨(s, f, u, v'), Finset.mem_univ _, ((hord_iff c s f u v').mp hc).symm⟩
  have hC : ((regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv)) *
        regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i v).trace =
      (2 : ℂ)⁻¹ * ((des.povm ku ⊗ₖ des.povm kv) * envPairState P i v).trace := by
    rw [Matrix.trace]; simp_rw [Matrix.diag_apply,
      Matrix.mul_apply (M := (regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv))),
      regKraus_some_conjTranspose_mul]
    rw [hsum_emb _ (fun c₁ hc₁ => Finset.sum_eq_zero fun c₂ _ => by simp [hc₁])]
    have hinner : ∀ (s : Bool) (f : Fin 2) (u₁ v₁ : TC.Dat k),
        ∑ c₂, (match ordPart (emb (s, f, u₁, v₁)), ordPart c₂ with
          | some (s₁, f₁, u₁', v₁'), some (s₂, f₂, u₂, v₂) =>
              if s₁ = s₂ ∧ f₁ = f₂ then (2 : ℂ)⁻¹ * des.povm ku u₁' u₂ * des.povm kv v₁' v₂ else 0
          | _, _ => 0) * regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i v c₂ (emb (s, f, u₁, v₁)) =
        ∑ u₂ : TC.Dat k, ∑ v₂ : TC.Dat k,
          ((2 : ℂ)⁻¹ * des.povm ku u₁ u₂ * des.povm kv v₁ v₂) *
            regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i v (emb (s, f, u₂, v₂)) (emb (s, f, u₁, v₁)) := by
      intro s f u₁ v₁; rw [hsum_emb _ (fun c₂ hc₂ => by simp [ordPart_sideLab, emb, hc₂])]
      simp only [emb, ordPart_sideLab]
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single f]; · simp
        · intro f₂ _ hf₂; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hf₂]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      · intro s₂ _ hs₂; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hs₂]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    trans (∑ s : Bool, ∑ f : Fin 2, ∑ u₁ : TC.Dat k, ∑ v₁ : TC.Dat k,
          ∑ u₂ : TC.Dat k, ∑ v₂ : TC.Dat k,
            ((2 : ℂ)⁻¹ * des.povm ku u₁ u₂ * des.povm kv v₁ v₂) *
              regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i v (emb (s, f, u₂, v₂)) (emb (s, f, u₁, v₁)))
    · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun f _ =>
        Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun v₁ _ => hinner s f u₁ v₁
    rw [Finset.sum_eq_single (P.pattern i)]
    · rw [envPairState, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
        Fintype.sum_prod_type, pairState, Matrix.of_apply, emb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun v₁ _ =>
        Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun v₂ _ => by ring
    · intro s _ hs; exact Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun u₁ _ =>
        Finset.sum_eq_zero fun v₁ _ => Finset.sum_eq_zero fun u₂ _ => Finset.sum_eq_zero fun v₂ _ => by
          rw [hreg_of_ord _ _ s f u₂ v₂ (ordPart_sideLab s f u₂ v₂) hs, mul_zero]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  rw [hC, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]

theorem supA_sum_u (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (i : Fin P.L) (r : SampleSeq P.L des) (ku : Fin des.K) :
    ∑ kv, (supA_law P S des p h₀ θ m hp hm ψ hψ_sup hψ).prefixMass ((i : ℕ) + 1)
        (Function.update r i (some (ku, kv))) =
      2⁻¹ * (des.povm ku * QIT.partialTraceB
        (envPairState P i (supA_slots P S p h₀ θ m i *ᵥ supA_recHist P S des p h₀ θ m ψ r i))).trace.re := by
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  simp_rw [supA_prefixMass_some]
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum]; congr 2
  rw [← Matrix.sum_mul, ← supA_trace_kron_one_right]; congr 2
  ext ⟨u, v⟩ ⟨u', v'⟩; simp only [Matrix.sum_apply, Matrix.kronecker_apply, ← Finset.mul_sum]
  have h := congrFun (congrFun des.povm_sum v) v'; rw [Matrix.sum_apply] at h; rw [h]

theorem supA_sum_v (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (i : Fin P.L) (r : SampleSeq P.L des) (kv : Fin des.K) :
    ∑ ku, (supA_law P S des p h₀ θ m hp hm ψ hψ_sup hψ).prefixMass ((i : ℕ) + 1)
        (Function.update r i (some (ku, kv))) =
      2⁻¹ * (des.povm kv * QIT.partialTraceA
        (envPairState P i (supA_slots P S p h₀ θ m i *ᵥ supA_recHist P S des p h₀ θ m ψ r i))).trace.re := by
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  simp_rw [supA_prefixMass_some]
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum]; congr 2
  rw [← Matrix.sum_mul, ← supA_trace_kron_one_left]; congr 2
  ext ⟨u, v⟩ ⟨u', v'⟩; simp only [Matrix.sum_apply, Matrix.kronecker_apply, ← Finset.sum_mul]
  have h := congrFun (congrFun des.povm_sum u) u'; rw [Matrix.sum_apply] at h; rw [h]

theorem supA_trace_povm_mul_im (k₀ : Fin des.K) {ρ : CMatrix (TC.Dat k)} (hρ : ρ.IsHermitian) :
    (des.povm k₀ * ρ).trace.im = 0 := by
  have hE : (des.povm k₀).IsHermitian := (des.povm_posSemidef k₀).isHermitian
  have hstar : star (des.povm k₀ * ρ).trace = (des.povm k₀ * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq, hE.eq, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hstar)

theorem supA_condMeanMat_posSemidef (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (isV : Bool) (mask : Fin P.L → Bool) (i : Fin P.L)
    (r : SampleSeq P.L des) :
    (if mask i then
      let pair := envPairState P i (supA_slots P S p h₀ θ m i *ᵥ supA_recHist P S des p h₀ θ m ψ r i)
      let M := if isV then (if P.pattern i then (QIT.partialTraceA pair)ᵀ else QIT.partialTraceA pair)
        else QIT.partialTraceB pair
      (((2 * (supA_law P S des p h₀ θ m hp hm ψ hψ_sup hψ).prefixMass i r)⁻¹ : ℝ) : ℂ) • M
    else 0).PosSemidef := by
  split_ifs with hmask hv hpat
  · have hQ := QIT.partialTraceA_posSemidef (envPairState_posSemidef P i
      (supA_slots P S p h₀ θ m i *ᵥ supA_recHist P S des p h₀ θ m ψ r i))
    have hQt : (QIT.partialTraceA (envPairState P i
        (supA_slots P S p h₀ θ m i *ᵥ supA_recHist P S des p h₀ θ m ψ r i)))ᵀ.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hQ.isHermitian.transpose fun y => ?_
      rw [← Design.quad_star y]; exact hQ.dotProduct_mulVec_nonneg (star y)
    exact hQt.smul (Complex.zero_le_real.2 (inv_nonneg.2 (mul_nonneg (by norm_num) (Records.prefixMass_nonneg _ _ _))))
  · exact (QIT.partialTraceA_posSemidef (envPairState_posSemidef P i _)).smul
      (Complex.zero_le_real.2 (inv_nonneg.2 (mul_nonneg (by norm_num) (Records.prefixMass_nonneg _ _ _))))
  · exact (QIT.partialTraceB_posSemidef (envPairState_posSemidef P i _)).smul
      (Complex.zero_le_real.2 (inv_nonneg.2 (mul_nonneg (by norm_num) (Records.prefixMass_nonneg _ _ _))))
  · exact Matrix.PosSemidef.zero

theorem supA_maskedSi_bad_le (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (isV : Bool) (mask : Fin P.L → Bool) {t σ2 : ℝ} (ht : 0 ≤ t)
    (hσ : (3 / 2 : ℝ) * ((Finset.univ.filter fun i : Fin P.L => mask i = true).card : ℝ) ≤ σ2) :
    (supA_law P S des p h₀ θ m hp hm ψ hψ_sup hψ).law.toOuterMeasure
        {r | ∃ s : ℕ, ¬ (((-(2 * t) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
          maskedSi des P.pattern isV mask s r)} ≤
      ENNReal.ofReal (2 * ((sphereNet (TC.Dat k)).card : ℝ) *
        Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * t / 3)))) := by
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  let law := supA_law P S des p h₀ θ m hp hm ψ hψ_sup hψ
  let cMean (i : Fin P.L) (r : SampleSeq P.L des) : CMatrix (TC.Dat k) :=
    if mask i then
      let pair := envPairState P i (supA_slots P S p h₀ θ m i *ᵥ supA_recHist P S des p h₀ θ m ψ r i)
      let M := if isV then (if P.pattern i then (QIT.partialTraceA pair)ᵀ else QIT.partialTraceA pair)
        else QIT.partialTraceB pair
      (((2 * law.prefixMass i r)⁻¹ : ℝ) : ℂ) • M
    else 0
  have hmean_estU : ∀ (i : Fin P.L) (r : SampleSeq P.L des),
      ∑ x, (law.prefixMass ((i : ℕ) + 1) (Function.update r i x) : ℂ) • estU des x =
        (2⁻¹ : ℂ) • QIT.partialTraceB
          (envPairState P i (supA_slots P S p h₀ θ m i *ᵥ supA_recHist P S des p h₀ θ m ψ r i)) := fun i r => by
    set ρu := QIT.partialTraceB (envPairState P i (supA_slots P S p h₀ θ m i *ᵥ supA_recHist P S des p h₀ θ m ψ r i))
    have hρu : ρu.IsHermitian := (QIT.partialTraceB_posSemidef (envPairState_posSemidef P i _)).isHermitian
    rw [Fintype.sum_option, estU, smul_zero, zero_add, Fintype.sum_prod_type]
    calc ∑ ku : Fin des.K, ∑ kv : Fin des.K,
            (law.prefixMass ((i : ℕ) + 1) (Function.update r i (some (ku, kv))) : ℂ) • estU des (some (ku, kv))
        = ∑ ku : Fin des.K,
            ((2⁻¹ : ℂ) * ((Fintype.card (TC.Dat k) : ℂ) * des.w ku * (star (des.g ku) ⬝ᵥ (ρu *ᵥ des.g ku)))) •
              shadow (des.g ku) := by
          refine Finset.sum_congr rfl fun ku _ => ?_
          simp only [estU]
          rw [← Finset.sum_smul, ← Complex.ofReal_sum, supA_sum_u, ← des.trace_povm_mul ρu ku]
          congr 1
          rw [Complex.ofReal_mul, show ((2⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) by norm_num]; congr 1
          exact Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (supA_trace_povm_mul_im des ku hρu).symm)
      _ = (2⁻¹ : ℂ) • ρu := by
          rw [show (∑ ku : Fin des.K,
                ((2⁻¹ : ℂ) * ((Fintype.card (TC.Dat k) : ℂ) * des.w ku * (star (des.g ku) ⬝ᵥ (ρu *ᵥ des.g ku)))) •
                  shadow (des.g ku)) =
              (2⁻¹ : ℂ) • ∑ ku : Fin des.K,
                ((Fintype.card (TC.Dat k) : ℂ) * des.w ku * (star (des.g ku) ⬝ᵥ (ρu *ᵥ des.g ku))) •
                  shadow (des.g ku) by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun ku _ => by rw [mul_smul]]
          exact congrArg ((2⁻¹ : ℂ) • ·) (des.shadow_mean ρu)
  have hmean_estV : ∀ (i : Fin P.L) (r : SampleSeq P.L des),
      ∑ x, (law.prefixMass ((i : ℕ) + 1) (Function.update r i x) : ℂ) • estV des (P.pattern i) x =
        (2⁻¹ : ℂ) • (if P.pattern i then
            (QIT.partialTraceA (envPairState P i (supA_slots P S p h₀ θ m i *ᵥ supA_recHist P S des p h₀ θ m ψ r i)))ᵀ
          else QIT.partialTraceA (envPairState P i (supA_slots P S p h₀ θ m i *ᵥ supA_recHist P S des p h₀ θ m ψ r i))) := fun i r => by
    set ρv := QIT.partialTraceA (envPairState P i (supA_slots P S p h₀ θ m i *ᵥ supA_recHist P S des p h₀ θ m ψ r i))
    have hρv : ρv.IsHermitian := (QIT.partialTraceA_posSemidef (envPairState_posSemidef P i _)).isHermitian
    rw [Fintype.sum_option, estV, smul_zero, zero_add, Fintype.sum_prod_type, Finset.sum_comm]
    have hcoef : ∀ kv : Fin des.K,
        ((2⁻¹ * (des.povm kv * ρv).trace.re : ℝ) : ℂ) =
          (2⁻¹ : ℂ) * ((Fintype.card (TC.Dat k) : ℂ) * des.w kv * (star (des.g kv) ⬝ᵥ (ρv *ᵥ des.g kv))) := fun kv => by
      rw [← des.trace_povm_mul ρv kv, Complex.ofReal_mul, show ((2⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) by norm_num]; congr 1
      exact Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (supA_trace_povm_mul_im des kv hρv).symm)
    calc ∑ kv : Fin des.K, ∑ ku : Fin des.K,
            (law.prefixMass ((i : ℕ) + 1) (Function.update r i (some (ku, kv))) : ℂ) • estV des (P.pattern i) (some (ku, kv))
        = ∑ kv : Fin des.K,
            (2⁻¹ : ℂ) • (((Fintype.card (TC.Dat k) : ℂ) * des.w kv * (star (des.g kv) ⬝ᵥ (ρv *ᵥ des.g kv))) •
              estV des (P.pattern i) (some (kv, kv))) := by
          refine Finset.sum_congr rfl fun kv _ => ?_
          have hconst : ∀ ku : Fin des.K, estV des (P.pattern i) (some (ku, kv)) = estV des (P.pattern i) (some (kv, kv)) :=
            fun _ => rfl
          simp_rw [hconst]
          rw [← Finset.sum_smul, ← Complex.ofReal_sum, supA_sum_v, hcoef kv, mul_smul]
      _ = (2⁻¹ : ℂ) • (if P.pattern i then ρvᵀ else ρv) := by
          rw [← Finset.smul_sum]; congr 1
          cases P.pattern i
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact des.shadow_mean ρv
          · simp only [↓reduceIte]; exact des.shadow_mean_conj ρv
  have hce_vec : ∀ (i : Fin P.L) (z : TC.Dat k → ℂ) (r : SampleSeq P.L des),
      law.condExp i (fun r' => (star z ⬝ᵥ (maskedEst des P.pattern isV mask i (r' i) *ᵥ z)).re) r =
        (star z ⬝ᵥ (cMean i r *ᵥ z)).re := fun i z r => by
    by_cases hmask : mask i = true
    · by_cases hpm : law.prefixMass i r = 0
      · rw [law.condExp_of_prefixMass_eq_zero hpm]; simp [cMean, hmask, hpm]
      · have hf_adapt : Records.DependsUpTo (Rec := fun _ : Fin P.L => SampleRec des) i
            (fun r' => (star z ⬝ᵥ (maskedEst des P.pattern isV mask i (r' i) *ᵥ z)).re) :=
          fun r₁ r₂ h => by dsimp only; rw [h i le_rfl]
        rw [law.condExp_eq_sum_update hf_adapt r]
        have hsum_eq : ∑ x : SampleRec des, law.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
              (star z ⬝ᵥ (maskedEst des P.pattern isV mask i (Function.update r i x i) *ᵥ z)).re =
            (star z ⬝ᵥ ((∑ x : SampleRec des,
              (law.prefixMass ((i : ℕ) + 1) (Function.update r i x) : ℂ) •
                maskedEst des P.pattern isV mask i x) *ᵥ z)).re := by
          rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun x _ => by
            rw [Function.update_self, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
        rw [hsum_eq]
        cases isV
        · simp_rw [show ∀ x, maskedEst des P.pattern false mask i x = estU des x from fun x => by simp [maskedEst, hmask]]
          rw [hmean_estU]; simp only [cMean, hmask, if_true, Bool.false_eq_true, if_false,
            Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
            show (2⁻¹ : ℂ) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, mul_inv]; ring
        · simp_rw [show ∀ x, maskedEst des P.pattern true mask i x = estV des (P.pattern i) x from fun x => by simp [maskedEst, hmask]]
          rw [hmean_estV]; simp only [cMean, hmask, if_true,
            Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
            show (2⁻¹ : ℂ) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, mul_inv]; ring
    · simp only [maskedEst, hmask, cMean, Bool.false_eq_true, if_false, Matrix.zero_mulVec,
        dotProduct_zero, Complex.zero_re]
      rw [law.condExp_eq_sum_update (Records.dependsUpTo_const i 0) r]; simp
  have hce_sq : ∀ (i : Fin P.L) (z : TC.Dat k → ℂ), ∑ a, ‖z a‖ ^ 2 ≤ 1 → ∀ r : SampleSeq P.L des,
      law.condExp i (fun r' => (star z ⬝ᵥ (maskedEst des P.pattern isV mask i (r' i) *ᵥ z)).re ^ 2) r ≤
        if mask i then (3 / 2 : ℝ) else 0 := fun i z hz r => by
    by_cases hmask : mask i = true
    · rw [if_pos hmask]
      by_cases hpm : law.prefixMass i r = 0
      · rw [law.condExp_of_prefixMass_eq_zero hpm]; positivity
      · have hpm_pos : 0 < law.prefixMass i r := lt_of_le_of_ne (law.prefixMass_nonneg i r) (Ne.symm hpm)
        have hf_adapt : Records.DependsUpTo (Rec := fun _ : Fin P.L => SampleRec des) i
            (fun r' => (star z ⬝ᵥ (maskedEst des P.pattern isV mask i (r' i) *ᵥ z)).re ^ 2) :=
          fun r₁ r₂ h => by dsimp only; rw [h i le_rfl]
        rw [law.condExp_eq_sum_update hf_adapt r]
        let pair := envPairState P i (supA_slots P S p h₀ θ m i *ᵥ supA_recHist P S des p h₀ θ m ψ r i)
        have hpair_psd : pair.PosSemidef := envPairState_posSemidef P i _
        have hz_re : (star z ⬝ᵥ z).re ≤ 1 := by rwa [re_star_dot_self_supA]
        have hz_nn : 0 ≤ (star z ⬝ᵥ z).re := by rw [re_star_dot_self_supA]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hpair_tr : pair.trace.re ≤ law.prefixMass i r :=
          (trace_envPairState_le P i _).trans_eq (by
            rw [supA_norm_slot_eq P S des p h₀ θ m hp hm ψ hψ_sup r i, ← supA_law_prefixMass])
        have hpair_tr_nn : 0 ≤ pair.trace.re := (Complex.nonneg_iff.1 hpair_psd.trace_nonneg).1
        have hsum_le : ∑ x : SampleRec des, law.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
              (star z ⬝ᵥ (maskedEst des P.pattern isV mask i (Function.update r i x i) *ᵥ z)).re ^ 2 ≤
            2⁻¹ * (3 * (star z ⬝ᵥ z).re ^ 2 * pair.trace.re) := by
          simp_rw [Function.update_self]
          rw [Fintype.sum_option, maskedEst_none, Matrix.zero_mulVec, dotProduct_zero,
            Complex.zero_re, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add, Fintype.sum_prod_type]
          cases isV
          · let ρ := QIT.partialTraceB pair
            have hρ := QIT.partialTraceB_posSemidef hpair_psd
            have htr : ρ.trace.re = pair.trace.re := by rw [QIT.partialTraceB_trace]
            calc ∑ ku, ∑ kv, law.prefixMass ((i : ℕ) + 1) (Function.update r i (some (ku, kv))) *
                    (star z ⬝ᵥ (maskedEst des P.pattern false mask i (some (ku, kv)) *ᵥ z)).re ^ 2
                = ∑ ku, (∑ kv, law.prefixMass ((i : ℕ) + 1) (Function.update r i (some (ku, kv)))) *
                    (star z ⬝ᵥ (shadow (des.g ku) *ᵥ z)).re ^ 2 :=
                  Finset.sum_congr rfl fun ku _ => by
                    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun kv _ => by simp [maskedEst, hmask, estU]
              _ = 2⁻¹ * ∑ ku, ((Fintype.card (TC.Dat k) : ℝ) * des.w ku * (star (des.g ku) ⬝ᵥ (ρ *ᵥ des.g ku)).re) *
                    (star z ⬝ᵥ (shadow (des.g ku) *ᵥ z)).re ^ 2 := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ku _ => by
                    rw [supA_sum_u, des.trace_povm_mul]
                    have : (((Fintype.card (TC.Dat k) : ℂ) * (des.w ku : ℂ) *
                        (star (des.g ku) ⬝ᵥ (ρ *ᵥ des.g ku))).re) =
                        (Fintype.card (TC.Dat k) : ℝ) * des.w ku * (star (des.g ku) ⬝ᵥ (ρ *ᵥ des.g ku)).re := by
                      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
                    rw [this]; ring
              _ ≤ 2⁻¹ * (3 * (star z ⬝ᵥ z).re ^ 2 * ρ.trace.re) := mul_le_mul_of_nonneg_left (des.shadow_second hρ z) (by norm_num)
              _ = 2⁻¹ * (3 * (star z ⬝ᵥ z).re ^ 2 * pair.trace.re) := by rw [htr]
          · let ρ := QIT.partialTraceA pair
            have hρ := QIT.partialTraceA_posSemidef hpair_psd
            have htr : ρ.trace.re = pair.trace.re := by rw [QIT.partialTraceA_trace]
            rw [Finset.sum_comm]
            cases hpat : P.pattern i
            · calc ∑ kv, ∑ ku, law.prefixMass ((i : ℕ) + 1) (Function.update r i (some (ku, kv))) *
                      (star z ⬝ᵥ (maskedEst des P.pattern true mask i (some (ku, kv)) *ᵥ z)).re ^ 2
                  = ∑ kv, (∑ ku, law.prefixMass ((i : ℕ) + 1) (Function.update r i (some (ku, kv)))) *
                      (star z ⬝ᵥ (shadow (des.g kv) *ᵥ z)).re ^ 2 :=
                    Finset.sum_congr rfl fun kv _ => by
                      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ku _ => by simp [maskedEst, hmask, estV, hpat]
                _ = 2⁻¹ * ∑ kv, ((Fintype.card (TC.Dat k) : ℝ) * des.w kv * (star (des.g kv) ⬝ᵥ (ρ *ᵥ des.g kv)).re) *
                      (star z ⬝ᵥ (shadow (des.g kv) *ᵥ z)).re ^ 2 := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun kv _ => by
                      rw [supA_sum_v, des.trace_povm_mul]
                      have : (((Fintype.card (TC.Dat k) : ℂ) * (des.w kv : ℂ) *
                          (star (des.g kv) ⬝ᵥ (ρ *ᵥ des.g kv))).re) =
                          (Fintype.card (TC.Dat k) : ℝ) * des.w kv * (star (des.g kv) ⬝ᵥ (ρ *ᵥ des.g kv)).re := by
                        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
                      rw [this]; ring
                _ ≤ 2⁻¹ * (3 * (star z ⬝ᵥ z).re ^ 2 * ρ.trace.re) := mul_le_mul_of_nonneg_left (des.shadow_second hρ z) (by norm_num)
                _ = 2⁻¹ * (3 * (star z ⬝ᵥ z).re ^ 2 * pair.trace.re) := by rw [htr]
            · have hstar_eq : (star (star z) ⬝ᵥ star z).re = (star z ⬝ᵥ z).re := by rw [star_star, dotProduct_comm]
              calc ∑ kv, ∑ ku, law.prefixMass ((i : ℕ) + 1) (Function.update r i (some (ku, kv))) *
                      (star z ⬝ᵥ (maskedEst des P.pattern true mask i (some (ku, kv)) *ᵥ z)).re ^ 2
                  = ∑ kv, (∑ ku, law.prefixMass ((i : ℕ) + 1) (Function.update r i (some (ku, kv)))) *
                      (star (star z) ⬝ᵥ (shadow (des.g kv) *ᵥ star z)).re ^ 2 :=
                    Finset.sum_congr rfl fun kv _ => by
                      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ku _ => by
                        simp only [maskedEst, hmask, if_true, estV, hpat, shadow_star]
                        rw [Design.quad_star z (shadow (des.g kv))]
                _ = 2⁻¹ * ∑ kv, ((Fintype.card (TC.Dat k) : ℝ) * des.w kv * (star (des.g kv) ⬝ᵥ (ρ *ᵥ des.g kv)).re) *
                      (star (star z) ⬝ᵥ (shadow (des.g kv) *ᵥ star z)).re ^ 2 := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun kv _ => by
                      rw [supA_sum_v, des.trace_povm_mul]
                      have : (((Fintype.card (TC.Dat k) : ℂ) * (des.w kv : ℂ) *
                          (star (des.g kv) ⬝ᵥ (ρ *ᵥ des.g kv))).re) =
                          (Fintype.card (TC.Dat k) : ℝ) * des.w kv * (star (des.g kv) ⬝ᵥ (ρ *ᵥ des.g kv)).re := by
                        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
                      rw [this]; ring
                _ ≤ 2⁻¹ * (3 * (star (star z) ⬝ᵥ star z).re ^ 2 * ρ.trace.re) := mul_le_mul_of_nonneg_left (des.shadow_second hρ (star z)) (by norm_num)
                _ = 2⁻¹ * (3 * (star z ⬝ᵥ z).re ^ 2 * pair.trace.re) := by rw [hstar_eq, htr]
        calc _ ≤ (2⁻¹ * (3 * (star z ⬝ᵥ z).re ^ 2 * pair.trace.re)) / law.prefixMass i r :=
              div_le_div_of_nonneg_right hsum_le hpm_pos.le
          _ ≤ (2⁻¹ * (3 * 1 ^ 2 * law.prefixMass i r)) / law.prefixMass i r :=
              div_le_div_of_nonneg_right (by
                have hsq : (star z ⬝ᵥ z).re ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hz_nn hz_re 2
                nlinarith) hpm_pos.le
          _ = 3 / 2 := by field_simp [hpm_pos.ne']
    · rw [if_neg hmask]
      simp only [maskedEst, hmask, Bool.false_eq_true, if_false, Matrix.zero_mulVec,
        dotProduct_zero, Complex.zero_re, zero_pow (by norm_num : 2 ≠ 0)]
      rw [law.condExp_eq_sum_update (Records.dependsUpTo_const i 0) r]; simp
  let ev (z : EuclideanSpace ℂ (TC.Dat k)) : Set (SampleSeq P.L des) :=
    {r | ∃ j : Fin P.L,
      t ≤ |∑ i ∈ Finset.Iic j,
        ((star (WithLp.ofLp z) ⬝ᵥ (maskedEst des P.pattern isV mask i (r i) *ᵥ WithLp.ofLp z)).re -
          law.condExp i (fun r' => (star (WithLp.ofLp z) ⬝ᵥ
            (maskedEst des P.pattern isV mask i (r' i) *ᵥ WithLp.ofLp z)).re) r)|}
  have hsub : {r | ∃ s : ℕ, ¬ (((-(2 * t) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
        maskedSi des P.pattern isV mask s r)} ⊆ ⋃ z ∈ sphereNet (TC.Dat k), ev z := by
    rintro r ⟨s, hs⟩
    have hneg_le_zero : ((-(2 * t) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 0 := by
      rw [Matrix.le_iff, zero_sub, ← neg_smul, ← Complex.ofReal_neg, neg_neg]
      exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by linarith))
    have hs_pos : 0 < s := by
      rcases Nat.eq_zero_or_pos s with rfl | h
      · exact absurd (by rw [maskedSi_zero]; exact hneg_le_zero) hs
      · exact h
    have hL_pos : 0 < P.L := by
      rcases Nat.eq_zero_or_pos P.L with hL | h
      · exfalso; apply hs
        rw [show maskedSi des P.pattern isV mask s r = 0 from
          Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)]
        exact hneg_le_zero
      · exact h
    let j : Fin P.L := ⟨min s P.L - 1, by omega⟩
    have hfilt : Finset.univ.filter (fun i : Fin P.L => (i : ℕ) < s) = Finset.Iic j := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_iff_val_le_val, j]
      have := i.isLt; omega
    let Q := ∑ i ∈ Finset.Iic j, cMean i r
    have hQ_psd : Q.PosSemidef := Matrix.posSemidef_sum _ fun i _ => supA_condMeanMat_posSemidef P S des p h₀ θ m hp hm ψ hψ_sup hψ isV mask i r
    have hnet : ∃ z ∈ sphereNet (TC.Dat k),
        t < |(star (WithLp.ofLp z) ⬝ᵥ ((maskedSi des P.pattern isV mask s r - Q) *ᵥ WithLp.ofLp z)).re| := by
      by_contra hcon; push Not at hcon
      have hlo := neg_le_of_net_sub (maskedSi_isHermitian des P.pattern isV mask s r) hQ_psd ht hcon
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hlo; exact hs hlo
    obtain ⟨z, hz, hlt⟩ := hnet
    refine Set.mem_iUnion₂.2 ⟨z, hz, j, hlt.le.trans_eq ?_⟩
    congr 1; rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, maskedSi, hfilt]
    dsimp only [Q]
    simp_rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hce_vec]
  have hterm : ∀ z ∈ sphereNet (TC.Dat k),
      law.law.toOuterMeasure (ev z) ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * t / 3)))) := fun z hz => by
    have hz_norm : ∑ a, ‖WithLp.ofLp z a‖ ^ 2 ≤ 1 := by
      have hn : ‖z‖ = 1 := norm_of_mem_sphereNet hz
      have := congrArg (· ^ 2) hn; dsimp only at this
      rw [one_pow, EuclideanSpace.norm_sq_eq] at this; linarith
    let f (i : Fin P.L) (r : SampleSeq P.L des) : ℝ :=
      (star (WithLp.ofLp z) ⬝ᵥ (maskedEst des P.pattern isV mask i (r i) *ᵥ WithLp.ofLp z)).re
    let V (i : Fin P.L) (_ : SampleSeq P.L des) : ℝ := if mask i then (3 / 2 : ℝ) else 0
    have hsum_V : ∀ j r, ∑ i ∈ Finset.Iic j, V i r ≤ σ2 := fun j _ =>
      (Finset.sum_le_univ_sum_of_nonneg fun i => by dsimp [V]; split_ifs <;> positivity).trans (by
        simp only [V, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; linarith)
    exact (MeasureTheory.measure_mono (s := ev z) fun r hr => by
      obtain ⟨j, hj⟩ := hr; exact ⟨j, hj, hsum_V j r⟩).trans
      (law.freedman_centered (f := f) (V := V) (M := (2 : ℝ) ^ k) t σ2
        (fun i r₁ r₂ h => by dsimp [f]; rw [h i le_rfl])
        (fun i r => (abs_re_quad_maskedEst_le des P.pattern isV mask i (r i) _).trans
          (mul_le_of_le_one_right (by positivity) hz_norm))
        (fun i r => hce_sq i _ hz_norm r) ht)
  calc law.law.toOuterMeasure _
      ≤ law.law.toOuterMeasure (⋃ z ∈ sphereNet (TC.Dat k), ev z) := MeasureTheory.measure_mono hsub
    _ ≤ ∑ z ∈ sphereNet (TC.Dat k), law.law.toOuterMeasure (ev z) := MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _z ∈ sphereNet (TC.Dat k), ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * t / 3)))) :=
        Finset.sum_le_sum hterm
    _ = ((sphereNet (TC.Dat k)).card : ℝ≥0∞) *
          ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * t / 3)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (2 * ((sphereNet (TC.Dat k)).card : ℝ) *
          Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * t / 3)))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; ring

end SupAGood

section SupABOrth

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
  (des : Design (TC.Dat k)) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k) (m : ℕ)

theorem supA_dot_slot_eq (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m) (i : Fin P.L)
    {u v : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hu : ∀ ω, u ω ≠ 0 → (ω.2.1.2.1 : ℕ) ≤ countSideBefore P false i.1 ∧ ω.2.2 i = none)
    (hv : ∀ ω, v ω ≠ 0 → (ω.2.1.2.1 : ℕ) ≤ countSideBefore P false i.1 ∧ ω.2.2 i = none) :
    star (supA_slots P S p h₀ θ m i *ᵥ u) ⬝ᵥ (supA_slots P S p h₀ θ m i *ᵥ v) =
      star u ⬝ᵥ v := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec]
  calc ∑ ω₁, star (u ω₁) * ∑ ω₂, ((supA_slots P S p h₀ θ m i)ᴴ * supA_slots P S p h₀ θ m i) ω₁ ω₂ * v ω₂
      = ∑ ω₁, ∑ ω₂, star (u ω₁) *
          (((supA_slots P S p h₀ θ m i)ᴴ * supA_slots P S p h₀ θ m i) ω₁ ω₂ * v ω₂) :=
        Finset.sum_congr rfl fun ω₁ _ => Finset.mul_sum _ _ _
    _ = ∑ ω₁, ∑ ω₂, star (u ω₁) * (if ω₁ = ω₂ then v ω₂ else 0) := by
        refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
        by_cases hu1 : u ω₁ = 0
        · simp [hu1]
        · by_cases hv2 : v ω₂ = 0
          · simp [hv2]
          · have h1 := hu ω₁ hu1
            have h2 := hv ω₂ hv2
            rw [supSlotMatrix_iso_of_lt P S hp false h₀ θ m i ω₁ ω₂
              (fun hpi => lt_of_le_of_lt h1.1 ((countSideBefore_lt_countSide P false i.2 hpi).trans_le hm))
              (fun hpi => lt_of_le_of_lt h2.1 ((countSideBefore_lt_countSide P false i.2 hpi).trans_le hm))]
            by_cases he : ω₁ = ω₂
            · subst he; simp [LC.blankProj, Matrix.diagonal_apply, h1.2]
            · simp [LC.blankProj, Matrix.diagonal_apply, he]
    _ = ∑ ω₁, star (u ω₁) * v ω₁ := Finset.sum_congr rfl fun ω₁ _ => by simp

theorem supA_liftRunRE_commute_midOp (Z : CMatrix ((LC.Ref k × SupRem k m) × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    (j : Fin P.L) :
    Commute (liftRunRE P Z) (LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j) := by
  show _ * _ = _ * _
  simp only [liftRunRE, LC.midOp, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem supA_liftRE_mul_postOp (Z : CMatrix ((LC.Ref k × SupRem k m) × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) :
    liftRE P Z * LC.postOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) =
      LC.postOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) * liftRunRE P Z := by
  simp only [liftRE, liftRunRE, LC.postOp, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem supA_slot_eq_B (j : Fin P.L) (hj : P.pattern j = true) :
    supA_slots P S p h₀ θ m j =
      LC.slotOp P (LC.Ref k × SupRem k m) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) j := by
  ext ω' ω
  simp only [supA_slots, supSlotMatrix, Matrix.of_apply, hj, Bool.true_eq_false, ne_eq,
    not_false_eq_true, if_true, LC.slotOp_apply]
  by_cases h1 : ω'.1.2 = ω.1.2 ∧ ω'.2.1.1 = ω.2.1.1 ∧ ω.2.2 j = none ∧
      Function.update ω'.2.2 j none = Function.update ω.2.2 j none
  · rw [if_pos h1]
    have hupd : Function.update ω'.2.2 j none = ω.2.2 := by
      rw [h1.2.2.2]; funext q; by_cases hq : q = j; subst hq; simp [h1.2.2.1]; simp [hq]
    by_cases h2 : ω'.2.1.2 = ω.2.1.2
    · rw [if_pos h2, if_pos ⟨h1.1, h1.2.1, hupd⟩, if_pos ⟨h1.1, Prod.ext h1.2.1 h2, hupd⟩]
    · rw [if_neg h2, if_neg (fun h => h2 (congrArg Prod.snd h.2.1))]
  · rw [if_neg h1, if_neg fun h => h1 ⟨h.1, congrArg Prod.fst h.2.1,
      by rw [← h.2.2]; simp, by rw [h.2.2]; funext q; by_cases hq : q = j; subst hq; simp [← h.2.2]; simp [hq]⟩]

theorem sum_inner_post_tail_sup (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0)
    (t : ℕ) (r₀ : SampleSeq P.L des)
    (Z₁ Z₂ : CMatrix ((LC.Ref k × SupRem k m) × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    (hZ₁_env : ∀ j : Fin P.L, t ≤ (j : ℕ) → ∀ M, Commute (liftRunRE P Z₁) (envRegOp j M))
    (hZ₂_env : ∀ j : Fin P.L, t ≤ (j : ℕ) → ∀ M, Commute (liftRunRE P Z₂) (envRegOp j M))
    (hZ₁_slot : ∀ j : Fin P.L, t ≤ (j : ℕ) → Commute (liftRunRE P Z₁) (supA_slots P S p h₀ θ m j))
    (hZ₂_slot : ∀ j : Fin P.L, t ≤ (j : ℕ) → Commute (liftRunRE P Z₂) (supA_slots P S p h₀ θ m j))
    (hZ₁_inv : ∀ j : Fin P.L, t ≤ (j : ℕ) → ∀ ω' ω, liftRunRE P Z₁ ω' ω ≠ 0 →
      (ω'.2.1.2.1 : ℕ) ≤ (ω.2.1.2.1 : ℕ) ∧ (ω.2.2 j = none → ω'.2.2 j = none))
    (hZ₂_inv : ∀ j : Fin P.L, t ≤ (j : ℕ) → ∀ ω' ω, liftRunRE P Z₂ ω' ω ≠ 0 →
      (ω'.2.1.2.1 : ℕ) ≤ (ω.2.1.2.1 : ℕ) ∧ (ω.2.2 j = none → ω'.2.2 j = none)) :
    let rf (r : SampleSeq P.L des) :=
      LC.postOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
        supA_recHist P S des p h₀ θ m ψ r P.L
    ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, (j : ℕ) < t → r j = r₀ j),
      star (liftRE P Z₁ *ᵥ rf r) ⬝ᵥ (liftRE P Z₂ *ᵥ rf r) =
      star (liftRunRE P Z₁ *ᵥ supA_recHist P S des p h₀ θ m ψ r₀ t) ⬝ᵥ
        (liftRunRE P Z₂ *ᵥ supA_recHist P S des p h₀ θ m ψ r₀ t) := by
  intro rf
  have hstep : ∀ d : ℕ, ∀ t : ℕ, P.L - t = d → ∀ r₀ : SampleSeq P.L des,
      (∀ j : Fin P.L, t ≤ (j : ℕ) → ∀ M, Commute (liftRunRE P Z₁) (envRegOp j M)) →
      (∀ j : Fin P.L, t ≤ (j : ℕ) → ∀ M, Commute (liftRunRE P Z₂) (envRegOp j M)) →
      (∀ j : Fin P.L, t ≤ (j : ℕ) → Commute (liftRunRE P Z₁) (supA_slots P S p h₀ θ m j)) →
      (∀ j : Fin P.L, t ≤ (j : ℕ) → Commute (liftRunRE P Z₂) (supA_slots P S p h₀ θ m j)) →
      (∀ j : Fin P.L, t ≤ (j : ℕ) → ∀ ω' ω, liftRunRE P Z₁ ω' ω ≠ 0 →
        (ω'.2.1.2.1 : ℕ) ≤ (ω.2.1.2.1 : ℕ) ∧ (ω.2.2 j = none → ω'.2.2 j = none)) →
      (∀ j : Fin P.L, t ≤ (j : ℕ) → ∀ ω' ω, liftRunRE P Z₂ ω' ω ≠ 0 →
        (ω'.2.1.2.1 : ℕ) ≤ (ω.2.1.2.1 : ℕ) ∧ (ω.2.2 j = none → ω'.2.2 j = none)) →
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, (j : ℕ) < t → r j = r₀ j),
        star (liftRE P Z₁ *ᵥ rf r) ⬝ᵥ (liftRE P Z₂ *ᵥ rf r) =
        star (liftRunRE P Z₁ *ᵥ supA_recHist P S des p h₀ θ m ψ r₀ t) ⬝ᵥ
          (liftRunRE P Z₂ *ᵥ supA_recHist P S des p h₀ θ m ψ r₀ t) := by
    intro d; induction d with
    | zero =>
      intro t ht r₀ _ _ _ _ _ _
      have hge : P.L ≤ t := Nat.le_of_sub_eq_zero ht
      have hfilt : Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, (j : ℕ) < t → r j = r₀ j) = {r₀} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => funext fun j => h j (lt_of_lt_of_le j.2 hge), fun h _ _ => by rw [h]⟩
      rw [hfilt, Finset.sum_singleton]
      have hhist : supA_recHist P S des p h₀ θ m ψ r₀ t = supA_recHist P S des p h₀ θ m ψ r₀ P.L := by
        rw [supA_recHist, LC.historyWith_of_le P _ ψ hge, ← supA_recHist]
      rw [hhist]
      dsimp only [rf]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        supA_liftRE_mul_postOp P m Z₁, supA_liftRE_mul_postOp P m Z₂,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        LC.postOp_isometry, Matrix.vecMul_one]
    | succ d ih =>
      intro t ht r₀ he₁ he₂ hs₁ hs₂ hi₁ hi₂
      have hlt : t < P.L := by omega
      let j₀ : Fin P.L := ⟨t, hlt⟩
      have hsplit : Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, (j : ℕ) < t → r j = r₀ j) =
          Finset.univ.biUnion fun x : SampleRec des =>
            Finset.univ.filter (fun r : SampleSeq P.L des =>
              ∀ j : Fin P.L, (j : ℕ) < t + 1 → r j = Function.update r₀ j₀ x j) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro h; refine ⟨r j₀, fun j hj => ?_⟩
          by_cases hjj : j = j₀; · subst hjj; simp
          · rw [Function.update_of_ne hjj]; exact h j (lt_of_le_of_ne (Nat.lt_succ_iff.1 hj) fun he => hjj (Fin.ext he))
        · rintro ⟨x, h⟩ j hj
          have hjj : j ≠ j₀ := fun he => by have := congrArg Fin.val he; dsimp only [j₀] at this; omega
          simpa [Function.update_of_ne hjj] using h j (Nat.lt_succ_of_lt hj)
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (SampleRec des)) fun x =>
          Finset.univ.filter (fun r : SampleSeq P.L des =>
            ∀ j : Fin P.L, (j : ℕ) < t + 1 → r j = Function.update r₀ j₀ x j) := by
        intro x _ y _ hxy; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro r hx hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact hxy (by simpa using (hx j₀ (Nat.lt_succ_self _)).symm.trans (hy j₀ (Nat.lt_succ_self _)))
      rw [hsplit, Finset.sum_biUnion hdisj]
      have heach : ∀ x : SampleRec des,
          ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
              ∀ j : Fin P.L, (j : ℕ) < t + 1 → r j = Function.update r₀ j₀ x j),
            star (liftRE P Z₁ *ᵥ rf r) ⬝ᵥ (liftRE P Z₂ *ᵥ rf r) =
          star (envRegOp j₀ (regKraus des x) *ᵥ (supA_slots P S p h₀ θ m j₀ *ᵥ (liftRunRE P Z₁ *ᵥ supA_recHist P S des p h₀ θ m ψ r₀ t))) ⬝ᵥ
            (envRegOp j₀ (regKraus des x) *ᵥ (supA_slots P S p h₀ θ m j₀ *ᵥ (liftRunRE P Z₂ *ᵥ supA_recHist P S des p h₀ θ m ψ r₀ t))) := fun x => by
        rw [ih (t + 1) (by omega) (Function.update r₀ j₀ x)
          (fun j hj => he₁ j (by omega)) (fun j hj => he₂ j (by omega))
          (fun j hj => hs₁ j (by omega)) (fun j hj => hs₂ j (by omega))
          (fun j hj => hi₁ j (by omega)) (fun j hj => hi₂ j (by omega))]
        rw [supA_recHist, LC.historyWith_succ P _ _ hlt, Function.update_self, ← Matrix.mulVec_mulVec]
        have hprev : LC.historyWith P (fun j => envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j
              (regKraus des (Function.update r₀ j₀ x j)) * supA_slots P S p h₀ θ m j) ψ t =
            supA_recHist P S des p h₀ θ m ψ r₀ t :=
          supA_recHist_congr P S des p h₀ θ m ψ t (fun j hj =>
            Function.update_of_ne (show j ≠ j₀ from fun h => by have := congrArg Fin.val h; dsimp only [j₀] at this; omega) x r₀)
        rw [hprev]
        have hpull : ∀ (Z : CMatrix ((LC.Ref k × SupRem k m) × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
            Commute (liftRunRE P Z) (envRegOp j₀ (regKraus des x)) →
            Commute (liftRunRE P Z) (supA_slots P S p h₀ θ m j₀) →
            liftRunRE P Z *ᵥ (LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j₀ *ᵥ
              (envRegOp j₀ (regKraus des x) *ᵥ (supA_slots P S p h₀ θ m j₀ *ᵥ supA_recHist P S des p h₀ θ m ψ r₀ t))) =
            LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j₀ *ᵥ
              (envRegOp j₀ (regKraus des x) *ᵥ (supA_slots P S p h₀ θ m j₀ *ᵥ
                (liftRunRE P Z *ᵥ supA_recHist P S des p h₀ θ m ψ r₀ t))) := fun Z hce hcs => by
          simp only [Matrix.mulVec_mulVec]
          congr 1
          calc liftRunRE P Z *
                (LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j₀ *
                  (envRegOp j₀ (regKraus des x) * supA_slots P S p h₀ θ m j₀))
              = (liftRunRE P Z * LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j₀) *
                  (envRegOp j₀ (regKraus des x) * supA_slots P S p h₀ θ m j₀) := by simp only [Matrix.mul_assoc]
            _ = (LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j₀ * liftRunRE P Z) *
                  (envRegOp j₀ (regKraus des x) * supA_slots P S p h₀ θ m j₀) := by
                rw [(supA_liftRunRE_commute_midOp P m Z j₀).eq]
            _ = LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j₀ *
                  ((liftRunRE P Z * envRegOp j₀ (regKraus des x)) * supA_slots P S p h₀ θ m j₀) := by
                simp only [Matrix.mul_assoc]
            _ = LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j₀ *
                  ((envRegOp j₀ (regKraus des x) * liftRunRE P Z) * supA_slots P S p h₀ θ m j₀) := by
                rw [hce.eq]
            _ = LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j₀ *
                  (envRegOp j₀ (regKraus des x) * (liftRunRE P Z * supA_slots P S p h₀ θ m j₀)) := by
                simp only [Matrix.mul_assoc]
            _ = LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j₀ *
                  (envRegOp j₀ (regKraus des x) * (supA_slots P S p h₀ θ m j₀ * liftRunRE P Z)) := by
                rw [hcs.eq]
        rw [hpull Z₁ (he₁ j₀ le_rfl _) (hs₁ j₀ le_rfl), hpull Z₂ (he₂ j₀ le_rfl _) (hs₂ j₀ le_rfl),
          Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          supA_midOp_isometry' P m j₀, Matrix.vecMul_one]
      rw [Finset.sum_congr rfl fun x _ => heach x]
      set u := supA_slots P S p h₀ θ m j₀ *ᵥ (liftRunRE P Z₁ *ᵥ supA_recHist P S des p h₀ θ m ψ r₀ t)
      set v := supA_slots P S p h₀ θ m j₀ *ᵥ (liftRunRE P Z₂ *ᵥ supA_recHist P S des p h₀ θ m ψ r₀ t)
      have hsum_k : ∑ x : SampleRec des, star (envRegOp j₀ (regKraus des x) *ᵥ u) ⬝ᵥ (envRegOp j₀ (regKraus des x) *ᵥ v) =
          star u ⬝ᵥ v := by
        have hstep1 : ∀ x : SampleRec des,
            star (envRegOp j₀ (regKraus des x) *ᵥ u) ⬝ᵥ (envRegOp j₀ (regKraus des x) *ᵥ v) =
            star u ⬝ᵥ (envRegOp j₀ ((regKraus des x)ᴴ * regKraus des x) *ᵥ v) := fun x => by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            envRegOp_conjTranspose, ← envRegOp_mul]
        simp_rw [hstep1, ← dotProduct_sum, ← Matrix.sum_mulVec]
        have hcomp : ∑ x : SampleRec des,
            envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j₀ ((regKraus des x)ᴴ * regKraus des x) = 1 := by
          have : ∑ x : SampleRec des,
              envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j₀ ((regKraus des x)ᴴ * regKraus des x) =
              envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j₀ (∑ x, (regKraus des x)ᴴ * regKraus des x) := by
            ext a b; simp [envRegOp_apply, Matrix.sum_apply]
          rw [this, regKraus_complete des, envRegOp_one]
        rw [hcomp, Matrix.one_mulVec]
      rw [hsum_k]
      have hinv_mv : ∀ (Z : CMatrix ((LC.Ref k × SupRem k m) × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
          (∀ ω' ω, liftRunRE P Z ω' ω ≠ 0 → (ω'.2.1.2.1 : ℕ) ≤ (ω.2.1.2.1 : ℕ) ∧ (ω.2.2 j₀ = none → ω'.2.2 j₀ = none)) →
          ∀ ω, (liftRunRE P Z *ᵥ supA_recHist P S des p h₀ θ m ψ r₀ t) ω ≠ 0 →
            (ω.2.1.2.1 : ℕ) ≤ countSideBefore P false j₀.1 ∧ ω.2.2 j₀ = none := fun Z hZ ω hω => by
        obtain ⟨ω', _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hω)
        have hz := hZ ω ω' (left_ne_zero_of_mul h1)
        have hh := supA_recHist_inv P S des p h₀ θ m ψ hψ_sup r₀ t ω' (right_ne_zero_of_mul h1)
        exact ⟨hz.1.trans hh.1, hz.2 (hh.2 j₀ le_rfl)⟩
      exact supA_dot_slot_eq P S p h₀ θ m hp hm j₀ (hinv_mv Z₁ (hi₁ j₀ le_rfl)) (hinv_mv Z₂ (hi₂ j₀ le_rfl))
  exact hstep (P.L - t) t rfl r₀ hZ₁_env hZ₂_env hZ₁_slot hZ₂_slot hZ₁_inv hZ₂_inv

set_option maxHeartbeats 800000 in
theorem sum_normSq_B_orth_eq_sup_of_le (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0)
    (A₀ : Fin P.L → SampleSeq P.L des →
      CMatrix ((LC.Ref k × SupRem k m) × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    (hdep : ∀ t, P.pattern t = true → Records.DependsBefore t (A₀ t))
    (hsupp : ∀ t r, P.pattern t = true → SuppLERE (t : ℕ) (A₀ t r))
    (hcnt : ∀ t r, P.pattern t = true → ∀ ω' ω, liftRunRE P (A₀ t r) ω' ω ≠ 0 →
      (ω'.2.1.2.1 : ℕ) ≤ (ω.2.1.2.1 : ℕ))
    (hslot_comm : ∀ t r, P.pattern t = true → ∀ j : Fin P.L, t.1 < j.1 →
      Commute (liftRunRE P (A₀ t r)) (supA_slots P S p h₀ θ m j))
    (hflip : ∀ t r, P.pattern t = true →
      Commute (flipOrdBOpCfg (k := k) (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) t)
        (liftRunRE P (A₀ t r)))
    (hsign : ∀ t r, P.pattern t = true →
      Commute (slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) t)
        (liftRunRE P (A₀ t r)))
    (hord : ∀ t r, P.pattern t = true →
      Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) t (ordPairOp true 1))
        (liftRunRE P (A₀ t r))) :
    let slots := supSlotMatrix P S p false h₀ θ m
    let rf (r : SampleSeq P.L des) :=
      LC.finalWith P (fun j => envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j
        (regKraus des (r j)) * slots j) ψ
    ∑ r : SampleSeq P.L des, ∑ ω,
        ‖(∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          (2 : ℂ) • ((slotSignOp P (LC.Ref k × SupRem k m) t *
              ordSideOp P (LC.Ref k × SupRem k m) k t * liftRE P (A₀ t r)) *ᵥ rf r)) ω‖ ^ 2 =
      4 * ∑ r : SampleSeq P.L des,
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(liftRE P (A₀ t r) *ᵥ
            (ordSideOp P (LC.Ref k × SupRem k m) k t *ᵥ rf r)) ω‖ ^ 2 := by
  dsimp only
  let R := LC.Ref k × SupRem k m
  let rf (r : SampleSeq P.L des) :=
    LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ supA_recHist P S des p h₀ θ m ψ r P.L
  let B₀ (t : Fin P.L) (r : SampleSeq P.L des) : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    envRegOpRE t (ordSignOp k) * envRegOpRE t (ordPairOp true 1) * A₀ t r
  let W (t : Fin P.L) (r : SampleSeq P.L des) :=
    slotSignOp P R t * ordSideOp P R k t * liftRE P (A₀ t r)
  have hlift_env : ∀ (t : Fin P.L) (A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
      liftRE P (envRegOpRE (R := R) t A) = envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := R) t A := fun t A => by
    ext ⟨x₁, r₁, e₁⟩ ⟨x₂, r₂, e₂⟩
    simp only [liftRE, envRegOpRE, envRegOp_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq]
    by_cases h1 : x₁ = x₂ <;> by_cases h2 : r₁ = r₂ <;>
      by_cases h3 : Function.update e₁ t none = Function.update e₂ t none <;> simp [h1, h2, h3]
  have hliftRun_env : ∀ (t : Fin P.L) (A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
      liftRunRE P (envRegOpRE (R := R) t A) = envRegOp (X := Fin D × P.Mem) (R := R) t A := fun t A => by
    ext ⟨x₁, r₁, e₁⟩ ⟨x₂, r₂, e₂⟩
    simp only [liftRunRE, envRegOpRE, envRegOp_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq]
    by_cases h1 : x₁ = x₂ <;> by_cases h2 : r₁ = r₂ <;>
      by_cases h3 : Function.update e₁ t none = Function.update e₂ t none <;> simp [h1, h2, h3]
  have hliftRE_mul : ∀ (A B : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      liftRE P (A * B) = liftRE P A * liftRE P B := fun A B => by
    simp only [liftRE, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hliftRun_mul : ∀ (A B : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      liftRunRE P (A * B) = liftRunRE P A * liftRunRE P B := fun A B => by
    simp only [liftRunRE, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hW_eq : ∀ t r, P.pattern t = true → W t r = liftRE P (B₀ t r) := fun t r ht => by
    simp only [W, B₀, slotSignOp, slotSignOpCfg, ordSideOp, ht, hliftRE_mul, hlift_env]
  have hB_supp : ∀ t r, P.pattern t = true → SuppLERE (t : ℕ) (B₀ t r) := fun t r ht => by
    have hEnv : ∀ (s : Fin P.L) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
        SuppLERE (s : ℕ) (envRegOpRE (R := R) s M) := fun s M r₁ r₂ κ₁ κ₂ => by
      simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
      by_cases hgt : ∀ j : Fin P.L, s.1 + 1 ≤ j.1 → κ₁ j = κ₂ j
      · rw [if_pos hgt, if_pos (Nat.lt_succ_self _), if_pos (Nat.lt_succ_self _)]; congr 1
        refine if_congr (by
          simp only [funext_iff]; constructor <;> intro hall j
          · by_cases hjt : j = s; · subst hjt; simp
            · by_cases hlt : j.1 < s.1 + 1
              · rw [Function.update_of_ne hjt, Function.update_of_ne hjt, if_pos hlt, if_pos hlt]
                simpa [Function.update_of_ne hjt] using hall j
              · rw [Function.update_of_ne hjt, Function.update_of_ne hjt, if_neg hlt, if_neg hlt]
          · by_cases hjt : j = s; · subst hjt; simp
            · by_cases hlt : j.1 < s.1 + 1
              · have hj := hall j
                rw [Function.update_of_ne hjt, Function.update_of_ne hjt, if_pos hlt, if_pos hlt] at hj
                simpa [Function.update_of_ne hjt] using hj
              · simpa [Function.update_of_ne hjt] using hgt j (Nat.le_of_not_lt hlt)) rfl rfl
      · rw [if_neg hgt]
        by_cases hrr : r₁ = r₂
        · subst hrr; simp only [if_true, one_mul]
          exact if_neg fun hall => hgt fun j hj => by
            have hjt : j ≠ s := fun he => by subst he; omega
            simpa [Function.update_of_ne hjt] using congrFun hall j
        · simp [hrr]
    have hmul : ∀ {t₀ : ℕ} {X Y : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))},
        SuppLERE t₀ X → SuppLERE t₀ Y → SuppLERE t₀ (X * Y) := fun {t₀ X Y} hX hY r₁ r₂ κ₁ κ₂ => by
      let split : (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) ≃
          (R × ({j : Fin P.L // j.1 < t₀ + 1} → Option (LC.Lab2 k ⊕ LC.Lab2 k))) ×
            ({j : Fin P.L // t₀ + 1 ≤ j.1} → Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
        { toFun := fun p => ((p.1, fun j => p.2 j.1), fun j => p.2 j.1)
          invFun := fun q => (q.1.1, fun j => if h : j.1 < t₀ + 1 then q.1.2 ⟨j, h⟩ else q.2 ⟨j, Nat.le_of_not_lt h⟩)
          left_inv := fun ⟨_, f⟩ => Prod.ext rfl (funext fun j => by by_cases h : j.1 < t₀ + 1 <;> simp [h])
          right_inv := fun ⟨⟨_, _⟩, _⟩ => Prod.ext (Prod.ext rfl (funext fun ⟨_, hj⟩ => by simp [hj]))
            (funext fun ⟨_, hj⟩ => by simp [Nat.not_lt_of_ge hj]) }
      have hmat : ∀ M : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)), SuppLERE t₀ M →
          ∃ M₀ : CMatrix (R × ({j : Fin P.L // j.1 < t₀ + 1} → Option (LC.Lab2 k ⊕ LC.Lab2 k))),
            ∀ a b, M a b = if (split a).2 = (split b).2 then M₀ (split a).1 (split b).1 else 0 := fun M hM => by
        refine ⟨Matrix.of fun (p q : R × ({j : Fin P.L // j.1 < t₀ + 1} → Option (LC.Lab2 k ⊕ LC.Lab2 k))) =>
          M (p.1, fun j => if h : j.1 < t₀ + 1 then p.2 ⟨j, h⟩ else none)
            (q.1, fun j => if h : j.1 < t₀ + 1 then q.2 ⟨j, h⟩ else none), fun ⟨a, f⟩ ⟨b, g⟩ => ?_⟩
        rw [hM a b f g]
        exact if_congr (by simp [split, funext_iff, Subtype.forall])
          (by congr 1 <;> refine Prod.ext rfl (funext fun j => by split_ifs <;> rfl)) rfl
      obtain ⟨X₀, hX₀⟩ := hmat X hX
      obtain ⟨Y₀, hY₀⟩ := hmat Y hY
      have hXY : ∀ a b, (X * Y) a b = if (split a).2 = (split b).2 then (X₀ * Y₀) (split a).1 (split b).1 else 0 :=
        fun a b => by
          simp only [Matrix.mul_apply]; rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type]
          simp_rw [hX₀, hY₀, Equiv.apply_symm_apply]
          by_cases he : (split a).2 = (split b).2
          · rw [if_pos he]; refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_eq_single (split a).2]
            · simp [he]
            · intro v _ hne; simp [hne.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [if_neg he]; refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
            by_cases h1 : (split a).2 = v
            · simp [h1, show v ≠ (split b).2 from fun hv => he (h1.trans hv)]
            · simp [h1]
      rw [hXY (r₁, κ₁) (r₂, κ₂)]
      have hiff : (∀ j : Fin P.L, t₀ + 1 ≤ j.1 → κ₁ j = κ₂ j) ↔ (split (r₁, κ₁)).2 = (split (r₂, κ₂)).2 := by
        simp [split, funext_iff, Subtype.forall]
      by_cases hgt : ∀ j : Fin P.L, t₀ + 1 ≤ j.1 → κ₁ j = κ₂ j
      · rw [if_pos hgt, if_pos (hiff.1 hgt), hXY, if_pos (by
          funext ⟨j, hj⟩; simp [split, Nat.not_lt_of_ge hj, show ¬ j.1 ≤ t₀ by omega])]
        exact congrArg₂ (X₀ * Y₀) (Prod.ext rfl (funext fun ⟨j, hj⟩ => by simp [split, hj, Nat.lt_succ_iff.1 hj]))
          (Prod.ext rfl (funext fun ⟨j, hj⟩ => by simp [split, hj, Nat.lt_succ_iff.1 hj]))
      · rw [if_neg hgt, if_neg (mt hiff.2 hgt)]
    exact hmul (hmul (hEnv t _) (hEnv t _)) (hsupp t r ht)
  have hB_inv : ∀ t r, P.pattern t = true → ∀ j : Fin P.L, t.1 < j.1 → ∀ ω' ω,
      liftRunRE P (B₀ t r) ω' ω ≠ 0 → (ω'.2.1.2.1 : ℕ) ≤ (ω.2.1.2.1 : ℕ) ∧ (ω.2.2 j = none → ω'.2.2 j = none) :=
    fun t r ht j htj ω' ω hne => by
      have hB_eq : liftRunRE P (B₀ t r) =
          envRegOp t (ordSignOp k * ordPairOp true 1) * liftRunRE P (A₀ t r) := by
        simp only [B₀, hliftRun_mul, hliftRun_env, ← envRegOp_mul]
      rw [hB_eq, Matrix.mul_apply] at hne
      obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hl := left_ne_zero_of_mul h1
      simp only [envRegOp_apply] at hl
      by_cases hc : ω'.1 = ω₁.1 ∧ ω'.2.1 = ω₁.2.1 ∧ Function.update ω'.2.2 t none = Function.update ω₁.2.2 t none
      · have hjt : j ≠ t := fun h => by subst h; exact lt_irrefl _ htj
        have heq_j : ω'.2.2 j = ω₁.2.2 j := by simpa [hjt] using congrFun hc.2.2 j
        have hsr : ω'.2.1.2.1 = ω₁.2.1.2.1 := congrArg (fun p => p.2.1) hc.2.1
        have hA_ne := right_ne_zero_of_mul h1
        have hs := hsupp t r ht ω₁.2.1 ω.2.1 ω₁.2.2 ω.2.2
        have hA_entry : liftRunRE P (A₀ t r) ω₁ ω =
            if ω₁.1 = ω.1 then A₀ t r (ω₁.2.1, ω₁.2.2) (ω.2.1, ω.2.2) else 0 := by
          simp only [liftRunRE, Matrix.kroneckerMap_apply, Matrix.one_apply]; split_ifs <;> simp
        rw [hA_entry] at hA_ne
        have heq_Aj : ω₁.2.2 j = ω.2.2 j := by
          split_ifs at hA_ne with hx
          · rw [hs] at hA_ne; split_ifs at hA_ne with hgt; exact hgt j htj; exact absurd rfl hA_ne
          · exact absurd rfl hA_ne
        exact ⟨hsr ▸ hcnt t r ht ω₁ ω (right_ne_zero_of_mul h1), fun h => by rw [heq_j, heq_Aj, h]⟩
      · rw [if_neg hc] at hl; exact absurd rfl hl
  have hB_env : ∀ t r, P.pattern t = true → ∀ j : Fin P.L, t.1 < j.1 → ∀ M,
      Commute (liftRunRE P (B₀ t r)) (envRegOp j M) := fun t r ht j htj M => by
    have hX := hB_supp t r ht
    show liftRunRE P (B₀ t r) * envRegOp j M = envRegOp j M * liftRunRE P (B₀ t r)
    ext ⟨x', r', e'⟩ ⟨x, r₁, e⟩
    simp only [Matrix.mul_apply, liftRunRE, Matrix.kroneckerMap_apply, Matrix.one_apply, envRegOp_apply]
    have hnotlt : ¬ j.1 < t.1 + 1 := by omega
    have hL : ∑ ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
        ((if x' = ω.1 then 1 else 0) * B₀ t r (r', e') ω.2) *
        (if ω.1 = x ∧ ω.2.1 = r₁ ∧ Function.update ω.2.2 j none = Function.update e j none
         then M (ω.2.2 j) (e j) else 0) =
        if x' = x then B₀ t r (r', e') (r₁, Function.update e j (e' j)) * M (e' j) (e j) else 0 := by
      by_cases hx : x' = x
      · subst hx; rw [if_pos rfl, Finset.sum_eq_single (x', r₁, Function.update e j (e' j))]
        · simp [Function.update_idem]
        · intro ⟨x1, r2, e1⟩ _ hne
          by_cases h1 : x' = x1
          · subst h1
            by_cases h2 : r2 = r₁ ∧ Function.update e1 j none = Function.update e j none
            · rcases h2 with ⟨hr, hupd⟩; subst hr
              have hne_j : e' j ≠ e1 j := fun hej => hne (Prod.ext rfl (Prod.ext rfl (funext fun i => by
                by_cases hij : i = j
                · subst hij; simpa using hej.symm
                · simpa [Function.update_of_ne hij] using congrFun hupd i)))
              dsimp only
              rw [if_pos rfl, one_mul, if_pos ⟨rfl, rfl, hupd⟩, hX r' r2 e' e1,
                if_neg (show ¬ ∀ i : Fin P.L, t.1 + 1 ≤ i.1 → e' i = e1 i from fun hall => hne_j (hall j htj)), zero_mul]
            · simp [h2]
          · simp [h1]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [if_neg hx]; refine Finset.sum_eq_zero fun ω _ => ?_
        by_cases h1 : x' = ω.1
        · have h2 : ω.1 ≠ x := fun h2 => hx (h1.trans h2); simp [h1, h2]
        · simp [h1]
    have hR : ∑ ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
        (if x' = ω.1 ∧ r' = ω.2.1 ∧ Function.update e' j none = Function.update ω.2.2 j none
         then M (e' j) (ω.2.2 j) else 0) * ((if ω.1 = x then 1 else 0) * B₀ t r ω.2 (r₁, e)) =
        if x' = x then M (e' j) (e j) * B₀ t r (r', Function.update e' j (e j)) (r₁, e) else 0 := by
      by_cases hx : x' = x
      · subst hx; rw [if_pos rfl, Finset.sum_eq_single (x', r', Function.update e' j (e j))]
        · simp [Function.update_idem]
        · intro ⟨x1, r2, e1⟩ _ hne
          by_cases h1 : x1 = x'
          · subst h1
            by_cases h2 : r' = r2 ∧ Function.update e' j none = Function.update e1 j none
            · rcases h2 with ⟨hr, hupd⟩; subst hr
              have hne_j : e1 j ≠ e j := fun hej => hne (Prod.ext rfl (Prod.ext rfl (funext fun i => by
                by_cases hij : i = j
                · subst hij; simpa using hej
                · simpa [Function.update_of_ne hij] using (congrFun hupd i).symm)))
              dsimp only
              rw [if_pos ⟨rfl, rfl, hupd⟩, if_pos rfl, one_mul, hX r' r₁ e1 e,
                if_neg (show ¬ ∀ i : Fin P.L, t.1 + 1 ≤ i.1 → e1 i = e i from fun hall => hne_j (hall j htj)), mul_zero]
            · simp [h2]
          · simp [h1]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [if_neg hx]; refine Finset.sum_eq_zero fun ω _ => ?_
        by_cases h1 : x' = ω.1
        · have h2 : ω.1 ≠ x := fun h2 => hx (h1.trans h2); simp [h1, h2]
        · simp [h1]
    rw [hL, hR]
    by_cases hx : x' = x
    · rw [if_pos hx, if_pos hx, mul_comm]; congr 1
      rw [hX r' r₁ e' (Function.update e j (e' j)), hX r' r₁ (Function.update e' j (e j)) e]
      refine if_congr (forall_congr' fun i => imp_congr_right fun _ => by
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]) ?_ rfl
      congr 1 <;> refine Prod.ext rfl (funext fun i => by
        by_cases hij : i = j
        · subst hij; simp [show ¬ i.1 ≤ t.1 by omega]
        · simp [hij])
    · rw [if_neg hx, if_neg hx]
  have hB_slot : ∀ t r, P.pattern t = true → ∀ j : Fin P.L, t.1 < j.1 →
      Commute (liftRunRE P (B₀ t r)) (supA_slots P S p h₀ θ m j) := fun t r ht j htj => by
    have hjt : j ≠ t := fun h => by subst h; exact lt_irrefl _ htj
    have hc_env : ∀ (A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
        Commute (envRegOp (X := Fin D × P.Mem) (R := R) t A) (supA_slots P S p h₀ θ m j) := fun A => by
      show _ * _ = _ * _; ext ω' ω; rw [Matrix.mul_apply, Matrix.mul_apply]
      have hL : ∑ x, envRegOp (X := Fin D × P.Mem) (R := R) t A ω' x * supA_slots P S p h₀ θ m j x ω =
          ∑ l : Option (LC.Lab2 k ⊕ LC.Lab2 k), A (ω'.2.2 t) l *
            supA_slots P S p h₀ θ m j (ω'.1, ω'.2.1, Function.update ω'.2.2 t l) ω := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun l => (ω'.1, ω'.2.1, Function.update ω'.2.2 t l)))]
        · rw [Finset.sum_image (fun l₁ _ l₂ _ h => by simpa using congrFun (congrArg (fun p => p.2.2) h) t)]
          exact Finset.sum_congr rfl fun l _ => by simp [envRegOp_apply]
        · intro x _ hnot; simp only [envRegOp_apply]; split_ifs with hc
          · exact absurd (Finset.mem_image.2 ⟨x.2.2 t, Finset.mem_univ _,
              Prod.ext hc.1 (Prod.ext hc.2.1 (funext fun q => by
                by_cases hq : q = t; subst hq; simp; simpa [hq] using congrFun hc.2.2 q))⟩) hnot
          · exact zero_mul _
      have hR : ∑ x, supA_slots P S p h₀ θ m j ω' x * envRegOp (X := Fin D × P.Mem) (R := R) t A x ω =
          ∑ l : Option (LC.Lab2 k ⊕ LC.Lab2 k),
            supA_slots P S p h₀ θ m j ω' (ω.1, ω.2.1, Function.update ω.2.2 t l) * A l (ω.2.2 t) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun l => (ω.1, ω.2.1, Function.update ω.2.2 t l)))]
        · rw [Finset.sum_image (fun l₁ _ l₂ _ h => by simpa using congrFun (congrArg (fun p => p.2.2) h) t)]
          exact Finset.sum_congr rfl fun l _ => by simp [envRegOp_apply]
        · intro x _ hnot; simp only [envRegOp_apply]; split_ifs with hc
          · exact absurd (Finset.mem_image.2 ⟨x.2.2 t, Finset.mem_univ _,
              Prod.ext hc.1.symm (Prod.ext hc.2.1.symm (funext fun q => by
                by_cases hq : q = t; subst hq; simp; simpa [hq] using (congrFun hc.2.2 q).symm))⟩) hnot
          · exact mul_zero _
      rw [hL, hR]
      by_cases heq : ω'.2.2 t = ω.2.2 t
      · rw [Finset.sum_eq_single (ω'.2.2 t) (fun l _ hl => by
              rw [show supA_slots P S p h₀ θ m j (ω'.1, ω'.2.1, Function.update ω'.2.2 t l) ω = 0 by
                simp only [supA_slots, supSlotMatrix, Matrix.of_apply]
                exact if_neg fun hc => hl (by have := congrFun hc.2.2.2 t; simp [hjt.symm, heq] at this; exact this.trans heq.symm), mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single (ω.2.2 t) (fun l _ hl => by
              rw [show supA_slots P S p h₀ θ m j ω' (ω.1, ω.2.1, Function.update ω.2.2 t l) = 0 by
                simp only [supA_slots, supSlotMatrix, Matrix.of_apply]
                exact if_neg fun hc => hl (by have := congrFun hc.2.2.2 t; simp [hjt.symm, heq] at this; exact this.symm), zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
        rw [Function.update_eq_self, heq, Function.update_eq_self, mul_comm]
      · rw [Finset.sum_eq_single (ω.2.2 t) (fun l _ hl => by
              rw [show supA_slots P S p h₀ θ m j (ω'.1, ω'.2.1, Function.update ω'.2.2 t l) ω = 0 by
                simp only [supA_slots, supSlotMatrix, Matrix.of_apply]
                exact if_neg fun hc => hl (by have := congrFun hc.2.2.2 t; simp [hjt.symm] at this; exact this), mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single (ω'.2.2 t) (fun l _ hl => by
              rw [show supA_slots P S p h₀ θ m j ω' (ω.1, ω.2.1, Function.update ω.2.2 t l) = 0 by
                simp only [supA_slots, supSlotMatrix, Matrix.of_apply]
                exact if_neg fun hc => hl (by have := congrFun hc.2.2.2 t; simp [hjt.symm] at this; exact this.symm), zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
        rw [mul_comm]; congr 1
        simp only [supA_slots, supSlotMatrix, Matrix.of_apply, Function.update_of_ne hjt]
        have hiff : Function.update (Function.update ω'.2.2 t (ω.2.2 t)) j none = Function.update ω.2.2 j none ↔
            Function.update ω'.2.2 j none = Function.update (Function.update ω.2.2 t (ω'.2.2 t)) j none := by
          constructor <;> intro h <;> funext q <;> by_cases hqj : q = j <;> by_cases hqt : q = t
          · subst hqj; simp
          · subst hqj; simp
          · subst hqt; simp [hjt.symm]
          · simpa [hqj, hqt] using congrFun h q
          · subst hqj; simp
          · subst hqj; simp
          · subst hqt; simp [hjt.symm]
          · simpa [hqj, hqt] using congrFun h q
        by_cases hc : ω'.1.2 = ω.1.2 ∧ ω'.2.1.1 = ω.2.1.1 ∧ ω.2.2 j = none ∧
            Function.update ω'.2.2 j none = Function.update (Function.update ω.2.2 t (ω'.2.2 t)) j none
        · rw [if_pos ⟨hc.1, hc.2.1, hc.2.2.1, hiff.mpr hc.2.2.2⟩, if_pos hc]
          have hupd1 : Function.update (Function.update ω'.2.2 t (ω.2.2 t)) j none = Function.update ω.2.2 j none :=
            hiff.mpr hc.2.2.2
          have hupd2 : Function.update ω'.2.2 j none = Function.update (Function.update ω.2.2 t (ω'.2.2 t)) j none :=
            hc.2.2.2
          simp only [LC.slotOp_apply, Function.update_of_ne hjt, hc.1, hc.2.1, true_and]
          have hs1 : Function.update (Function.update ω'.2.2 t (ω.2.2 t)) j none = ω.2.2 := by
            rw [hupd1]; funext q; by_cases hq : q = j; subst hq; simp [hc.2.2.1]; simp [hq]
          have hs2 : Function.update ω'.2.2 j none = Function.update ω.2.2 t (ω'.2.2 t) := by
            rw [hupd2]; funext q; by_cases hq : q = j; subst hq; simp [hjt, hc.2.2.1]; simp [hq]
          by_cases hpj : P.pattern j = false
          · simp [hpj, hs1, hs2]
          · simp [hpj, hs1, hs2]
        · rw [if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1, hiff.mp h.2.2.2⟩), if_neg hc]
    simp only [B₀, hliftRun_mul, hliftRun_env]
    exact ((hc_env _).mul_left (hc_env _)).mul_left (hslot_comm t r ht j htj)
  have hcross : ∀ t₁ t₂ : Fin P.L, P.pattern t₁ = true → P.pattern t₂ = true → t₁ < t₂ →
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t₁ = none ∧ r t₂ = none),
        star (W t₁ r *ᵥ rf r) ⬝ᵥ (W t₂ r *ᵥ rf r) = 0 := by
    intro t₁ t₂ ht₁ ht₂ hlt
    let Pset := Finset.univ.filter (fun r₀ : SampleSeq P.L des =>
      r₀ t₁ = none ∧ r₀ t₂ = none ∧ ∀ j : Fin P.L, t₂ < j → r₀ j = none)
    have hpart : Finset.univ.filter (fun r : SampleSeq P.L des => r t₁ = none ∧ r t₂ = none) =
        Pset.biUnion fun r₀ => Finset.univ.filter (fun r : SampleSeq P.L des =>
          ∀ j : Fin P.L, (j : ℕ) < (t₂ : ℕ) + 1 → r j = r₀ j) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Pset]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨fun j => if (j : ℕ) < (t₂ : ℕ) + 1 then r j else none,
          ⟨by simp [Nat.lt_succ_of_lt hlt, h1], by simp [h2], fun j hj => by dsimp only; rw [if_neg (by omega)]⟩,
          fun j hj => by simp [hj]⟩
      · rintro ⟨r₀, ⟨h1, h2, _⟩, h⟩; exact ⟨(h t₁ (Nat.lt_succ_of_lt hlt)).trans h1, (h t₂ (Nat.lt_succ_self _)).trans h2⟩
    have hdisj : Set.PairwiseDisjoint (Pset : Set (SampleSeq P.L des)) fun r₀ =>
        Finset.univ.filter (fun r : SampleSeq P.L des =>
          ∀ j : Fin P.L, (j : ℕ) < (t₂ : ℕ) + 1 → r j = r₀ j) := by
      intro r₁ hr₁ r₂ hr₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro r hr1 hr2; simp only [Finset.mem_coe, Pset, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂ hr1 hr2
      apply hne; funext j; by_cases hj : (j : ℕ) < (t₂ : ℕ) + 1
      · exact (hr1 j hj).symm.trans (hr2 j hj)
      · exact (hr₁.2.2 j (by omega)).trans (hr₂.2.2 j (by omega)).symm
    rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_eq_zero fun r₀ hr₀ => ?_
    simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and] at hr₀
    have hcongr_sum : ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
          ∀ j : Fin P.L, (j : ℕ) < (t₂ : ℕ) + 1 → r j = r₀ j),
        star (W t₁ r *ᵥ rf r) ⬝ᵥ (W t₂ r *ᵥ rf r) =
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
          ∀ j : Fin P.L, (j : ℕ) < (t₂ : ℕ) + 1 → r j = r₀ j),
        star (liftRE P (B₀ t₁ r₀) *ᵥ rf r) ⬝ᵥ (liftRE P (B₀ t₂ r₀) *ᵥ rf r) :=
      Finset.sum_congr rfl fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rw [hW_eq t₁ r ht₁, hW_eq t₂ r ht₂]
        simp only [B₀, hdep t₁ ht₁ r r₀ fun j hj => hr j (by omega),
          hdep t₂ ht₂ r r₀ fun j hj => hr j (by omega)]
    rw [hcongr_sum, sum_inner_post_tail_sup P S des p h₀ θ m hp hm ψ hψ_sup ((t₂ : ℕ) + 1) r₀ (B₀ t₁ r₀) (B₀ t₂ r₀)
      (fun j hj M => hB_env t₁ r₀ ht₁ j (by omega) M)
      (fun j hj M => hB_env t₂ r₀ ht₂ j (by omega) M)
      (fun j hj => hB_slot t₁ r₀ ht₁ j (by omega))
      (fun j hj => hB_slot t₂ r₀ ht₂ j (by omega))
      (fun j hj => hB_inv t₁ r₀ ht₁ j (by omega))
      (fun j hj => hB_inv t₂ r₀ ht₂ j (by omega))]
    have hhist_step : supA_recHist P S des p h₀ θ m ψ r₀ ((t₂ : ℕ) + 1) =
        LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) t₂ *ᵥ
          (envRegOp t₂ (regKraus des none) *ᵥ
            (LC.slotOp P R (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) t₂ *ᵥ
              supA_recHist P S des p h₀ θ m ψ r₀ t₂)) := by
      rw [supA_recHist, LC.historyWith_succ P _ _ t₂.2, hr₀.2.1, ← Matrix.mulVec_mulVec,
        supA_slot_eq_B P S p h₀ θ m t₂ ht₂]
    rw [hhist_step]
    have hpull_mid : ∀ Z : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
        liftRunRE P Z *ᵥ (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) t₂ *ᵥ
          (envRegOp t₂ (regKraus des none) *ᵥ
            (LC.slotOp P R (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) t₂ *ᵥ supA_recHist P S des p h₀ θ m ψ r₀ t₂))) =
        LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) t₂ *ᵥ
          (liftRunRE P Z *ᵥ (envRegOp t₂ (regKraus des none) *ᵥ
            (LC.slotOp P R (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) t₂ *ᵥ supA_recHist P S des p h₀ θ m ψ r₀ t₂))) := fun Z => by
      rw [Matrix.mulVec_mulVec, (supA_liftRunRE_commute_midOp P m Z t₂).eq, ← Matrix.mulVec_mulVec]
    rw [hpull_mid, hpull_mid, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      supA_midOp_isometry' P m t₂, Matrix.vecMul_one]
    have hpull_1 : liftRunRE P (B₀ t₁ r₀) *ᵥ (envRegOp t₂ (regKraus des none) *ᵥ
          (LC.slotOp P R (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) t₂ *ᵥ supA_recHist P S des p h₀ θ m ψ r₀ t₂)) =
        envRegOp t₂ (regKraus des none) *ᵥ (LC.slotOp P R (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) t₂ *ᵥ
          (liftRunRE P (B₀ t₁ r₀) *ᵥ supA_recHist P S des p h₀ θ m ψ r₀ t₂)) := by
      simp only [Matrix.mulVec_mulVec]; congr 1
      calc liftRunRE P (B₀ t₁ r₀) *
            (envRegOp t₂ (regKraus des none) * LC.slotOp P R (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) t₂)
          = (liftRunRE P (B₀ t₁ r₀) * envRegOp t₂ (regKraus des none)) *
              LC.slotOp P R (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) t₂ := by simp only [Matrix.mul_assoc]
        _ = (envRegOp t₂ (regKraus des none) * liftRunRE P (B₀ t₁ r₀)) *
              LC.slotOp P R (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) t₂ := by
            rw [(hB_env t₁ r₀ ht₁ t₂ hlt _).eq]
        _ = envRegOp t₂ (regKraus des none) *
              (liftRunRE P (B₀ t₁ r₀) * supA_slots P S p h₀ θ m t₂) := by
            rw [← supA_slot_eq_B P S p h₀ θ m t₂ ht₂]; simp only [Matrix.mul_assoc]
        _ = envRegOp t₂ (regKraus des none) *
              (LC.slotOp P R (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) t₂ * liftRunRE P (B₀ t₁ r₀)) := by
            rw [(hB_slot t₁ r₀ ht₁ t₂ hlt).eq, supA_slot_eq_B P S p h₀ θ m t₂ ht₂]
    rw [hpull_1]
    have hh1 : ∀ ω, ω.2.2 t₂ ≠ none → (liftRunRE P (B₀ t₁ r₀) *ᵥ supA_recHist P S des p h₀ θ m ψ r₀ t₂) ω = 0 := by
      intro ω hne; by_contra hnz
      obtain ⟨ω', _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hnz)
      exact hne ((hB_inv t₁ r₀ ht₁ t₂ hlt ω ω' (left_ne_zero_of_mul h1)).2
        ((supA_recHist_inv P S des p h₀ θ m ψ hψ_sup r₀ t₂ ω' (right_ne_zero_of_mul h1)).2 t₂ le_rfl))
    have hh2 : ∀ ω, ω.2.2 t₂ ≠ none → supA_recHist P S des p h₀ θ m ψ r₀ t₂ ω = 0 := fun ω hne => by
      by_contra hnz
      exact hne ((supA_recHist_inv P S des p h₀ θ m ψ hψ_sup r₀ t₂ ω hnz).2 t₂ le_rfl)
    have hB2_eq : liftRunRE P (B₀ t₂ r₀) =
        slotSignOpCfg t₂ * envRegOp t₂ (ordPairOp true 1) * liftRunRE P (A₀ t₂ r₀) := by
      simp only [B₀, slotSignOpCfg, hliftRun_mul, hliftRun_env]
    rw [hB2_eq]
    exact B_sign_cancel_slot P S des (LC.boxA2 S p 0 0 0 θ) θ ht₂ (A₀ t₂ r₀) (hflip t₂ r₀ ht₂) (hsign t₂ r₀ ht₂) hh1 hh2
  by_cases hne_run : Nonempty (Fin D × P.Mem)
  swap
  · have hrf0 : ∀ r : SampleSeq P.L des, LC.finalWith P (fun j => envRegOp (X := Fin D × P.Mem) (R := R) j
        (regKraus des (r j)) * supSlotMatrix P S p false h₀ θ m j) ψ = 0 := fun r => by
      funext ω; simp only [LC.finalWith_def, Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun ω' _ => (hne_run ⟨ω'.1⟩).elim
    simp [hrf0]
  have hdiag : ∀ r t, P.pattern t = true →
      ∑ ω, ‖(W t r *ᵥ rf r) ω‖ ^ 2 =
        ∑ ω, ‖(liftRE P (A₀ t r) *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 := fun r t ht => by
    have hsq : ∀ v : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ, ∑ ω, ‖v ω‖ ^ 2 = (star v ⬝ᵥ v).re := fun v => by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun ω _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsq, hsq]; congr 1
    have hord_re : Commute (ordSideOp P R k t) (liftRE P (A₀ t r)) := by
      have h := hord t r ht
      show envRegOp t (ordPairOp (P.pattern t) 1) * liftRE P (A₀ t r) =
        liftRE P (A₀ t r) * envRegOp t (ordPairOp (P.pattern t) 1)
      rw [ht, ← hlift_env, ← hliftRE_mul, ← hliftRE_mul]; congr 1
      have h' : liftRunRE P (envRegOpRE t (ordPairOp true 1) * A₀ t r) =
          liftRunRE P (A₀ t r * envRegOpRE t (ordPairOp true 1)) := by
        rw [hliftRun_mul, hliftRun_mul, hliftRun_env, h.eq]
      obtain ⟨x₀⟩ := hne_run
      ext a b; simpa [liftRunRE, Matrix.kroneckerMap_apply] using congrFun (congrFun h' (x₀, a)) (x₀, b)
    rw [show W t r *ᵥ rf r = (slotSignOp P R t * ordSideOp P R k t) *ᵥ (liftRE P (A₀ t r) *ᵥ rf r) by
        simp only [W, Matrix.mulVec_mulVec, Matrix.mul_assoc],
      Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    have hproj : (slotSignOp P R t * ordSideOp P R k t)ᴴ * (slotSignOp P R t * ordSideOp P R k t) =
        ordSideOp P R k t := by
      simp only [slotSignOp, slotSignOpCfg, ordSideOp, ht, ← envRegOp_mul, envRegOp_conjTranspose]
      congr 1
      rw [Matrix.conjTranspose_mul, (ordPairOp_one_isHermitian true).eq, (ordSignOp_isHermitian k).eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc (ordSignOp k), ordSignOp_mul_self]
      have habs : ordPairOp (k := k) true 1 * ordProj k = ordPairOp true 1 := by
        ext c₁ c₂
        simp only [Matrix.mul_apply, ordProj, Matrix.diagonal_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ordPairOp_apply]
        cases ordPart c₁ <;> cases ordPart c₂ <;> simp
      rw [← Matrix.mul_assoc, habs, ordPairOp_one_mul]
    rw [hproj, ← ordSideOp_mul_self P R k t, ← Matrix.dotProduct_mulVec]
    calc star (liftRE P (A₀ t r) *ᵥ rf r) ⬝ᵥ ((ordSideOp P R k t * ordSideOp P R k t) *ᵥ (liftRE P (A₀ t r) *ᵥ rf r))
        = star (liftRE P (A₀ t r) *ᵥ rf r) ⬝ᵥ ((ordSideOp P R k t)ᴴ *ᵥ (ordSideOp P R k t *ᵥ (liftRE P (A₀ t r) *ᵥ rf r))) := by
            rw [(ordSideOp_isHermitian P R k t).eq, ← Matrix.mulVec_mulVec]
      _ = star (ordSideOp P R k t *ᵥ (liftRE P (A₀ t r) *ᵥ rf r)) ⬝ᵥ (ordSideOp P R k t *ᵥ (liftRE P (A₀ t r) *ᵥ rf r)) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      _ = _ := by
            rw [show ordSideOp P R k t *ᵥ (liftRE P (A₀ t r) *ᵥ rf r) =
              liftRE P (A₀ t r) *ᵥ (ordSideOp P R k t *ᵥ rf r) by
                simp only [Matrix.mulVec_mulVec, hord_re.eq]]
            rw [ordSideOp_mul_self]
  have hexp : ∀ r : SampleSeq P.L des,
      ∑ ω, ‖(∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          (2 : ℂ) • (W t r *ᵥ rf r)) ω‖ ^ 2 =
      4 * (∑ t₁ ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ t₂ ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
              star (W t₁ r *ᵥ rf r) ⬝ᵥ (W t₂ r *ᵥ rf r)).re := fun r => by
    have hsq : ∀ v : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ, ∑ ω, ‖v ω‖ ^ 2 = (star v ⬝ᵥ v).re := fun v => by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun ω _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsq]
    set s := Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none)
    have h1 : star (∑ t ∈ s, (2 : ℂ) • (W t r *ᵥ rf r)) ⬝ᵥ (∑ t ∈ s, (2 : ℂ) • (W t r *ᵥ rf r)) =
        (4 : ℂ) * ∑ t₁ ∈ s, ∑ t₂ ∈ s, star (W t₁ r *ᵥ rf r) ⬝ᵥ (W t₂ r *ᵥ rf r) := by
      simp only [star_sum, star_smul, Complex.star_def, map_ofNat, sum_dotProduct,
        dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  change ∑ r : SampleSeq P.L des,
      ∑ ω, ‖(∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        (2 : ℂ) • (W t r *ᵥ rf r)) ω‖ ^ 2 = _
  rw [Finset.sum_congr rfl fun r _ => hexp r, ← Finset.mul_sum, ← Complex.re_sum]; congr 1
  have hswap : ∑ r : SampleSeq P.L des,
      ∑ t₁ ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ t₂ ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          star (W t₁ r *ᵥ rf r) ⬝ᵥ (W t₂ r *ᵥ rf r) =
      ∑ t₁ ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
        ∑ t₂ ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
          ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t₁ = none ∧ r t₂ = none),
            star (W t₁ r *ᵥ rf r) ⬝ᵥ (W t₂ r *ᵥ rf r) := by
    let g (t₁ t₂ : Fin P.L) (r : SampleSeq P.L des) : ℂ := star (W t₁ r *ᵥ rf r) ⬝ᵥ (W t₂ r *ᵥ rf r)
    change ∑ r, ∑ t₁ ∈ Finset.univ.filter (fun t => P.pattern t = true ∧ r t = none),
        ∑ t₂ ∈ Finset.univ.filter (fun t => P.pattern t = true ∧ r t = none), g t₁ t₂ r =
      ∑ t₁ ∈ Finset.univ.filter (fun t => P.pattern t = true),
        ∑ t₂ ∈ Finset.univ.filter (fun t => P.pattern t = true),
          ∑ r ∈ Finset.univ.filter (fun r => r t₁ = none ∧ r t₂ = none), g t₁ t₂ r
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    trans (∑ r, ∑ t₂ : Fin P.L, if P.pattern t₁ = true ∧ P.pattern t₂ = true ∧ r t₁ = none ∧ r t₂ = none then g t₁ t₂ r else 0)
    · refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h1 : P.pattern t₁ = true ∧ r t₁ = none
      · simp [h1.1, h1.2]
      · simp only [if_neg h1]
        symm; exact Finset.sum_eq_zero fun t₂ _ => if_neg fun h => h1 ⟨h.1, h.2.2.1⟩
    · rw [Finset.sum_comm]
      by_cases hp1 : P.pattern t₁ = true
      · simp only [hp1, true_and, if_true]
        refine Finset.sum_congr rfl fun t₂ _ => ?_
        by_cases hp2 : P.pattern t₂ = true
        · simp only [hp2, true_and, if_true]
        · simp only [hp2, Bool.false_eq_true, false_and, if_false, Finset.sum_const_zero]
      · simp only [hp1, Bool.false_eq_true, false_and, if_false, Finset.sum_const_zero]
  rw [hswap]
  have hkill : ∀ t₁ t₂ : Fin P.L, P.pattern t₁ = true → P.pattern t₂ = true →
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t₁ = none ∧ r t₂ = none),
        star (W t₁ r *ᵥ rf r) ⬝ᵥ (W t₂ r *ᵥ rf r) =
      if t₁ = t₂ then ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t₁ = none),
        star (W t₁ r *ᵥ rf r) ⬝ᵥ (W t₁ r *ᵥ rf r) else 0 := fun t₁ t₂ ht₁ ht₂ => by
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · rw [if_neg (ne_of_lt hlt)]; exact hcross t₁ t₂ ht₁ ht₂ hlt
    · simp only [if_true, and_self]
    · rw [if_neg (ne_of_gt hgt)]
      have h0 := hcross t₂ t₁ ht₂ ht₁ hgt
      have hdot_star : ∀ (u v : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ),
          star (star u ⬝ᵥ v) = star v ⬝ᵥ u := fun u v => by
        simp only [dotProduct, star_sum, star_mul', star_star, mul_comm, Pi.star_apply]
      have hconj : star (∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t₂ = none ∧ r t₁ = none),
          star (W t₂ r *ᵥ rf r) ⬝ᵥ (W t₁ r *ᵥ rf r)) =
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t₁ = none ∧ r t₂ = none),
          star (W t₁ r *ᵥ rf r) ⬝ᵥ (W t₂ r *ᵥ rf r) := by
        rw [star_sum, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h1 : r t₁ = none <;> by_cases h2 : r t₂ = none
        · rw [if_pos ⟨h2, h1⟩, if_pos ⟨h1, h2⟩]; exact hdot_star _ _
        · rw [if_neg (fun h => h2 h.1), if_neg (fun h => h2 h.2)]
        · rw [if_neg (fun h => h1 h.2), if_neg (fun h => h1 h.1)]
        · rw [if_neg (fun h => h1 h.2), if_neg (fun h => h1 h.1)]
      rw [← hconj, h0, star_zero]
  have hsum_eq : (∑ t₁ ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
        ∑ t₂ ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
          ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t₁ = none ∧ r t₂ = none),
            star (W t₁ r *ᵥ rf r) ⬝ᵥ (W t₂ r *ᵥ rf r)).re =
      ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t = none),
          ∑ ω, ‖(W t r *ᵥ rf r) ω‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun t₁ h1 => Finset.sum_congr rfl fun t₂ h2 =>
      hkill t₁ t₂ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2]
    simp_rw [Finset.sum_ite_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [if_pos ht, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun ω _ => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hsum_eq]
  have hswap2 : ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t = none),
          ∑ ω, ‖(W t r *ᵥ rf r) ω‖ ^ 2 =
      ∑ r : SampleSeq P.L des,
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(W t r *ᵥ rf r) ω‖ ^ 2 := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h1 : P.pattern t = true
    · simp [h1]
    · simp [h1]
  rw [hswap2]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t ht =>
    hdiag r t (Finset.mem_filter.mp ht).2.1

theorem supA_bad_mass_le_exp_of_le (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hc : P.CountLE HP.m HP.ℓ)
    (w : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * HP.m) → ℂ)
    (hw : ∑ x, ‖w x‖ ^ 2 = 1) {K : ℝ} (hK : 40 ≤ K) :
    let slots := supSlotMatrix P S p false h₀ θ HP.m
    let ψ := supInitVec HP.m (LC.basisInput S true) w
    let mass (r : SampleSeq P.L des) : ℝ :=
      ∑ ω, ‖LC.finalWith P (fun j =>
        envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) j (regKraus des (r j)) *
          slots j) ψ ω‖ ^ 2
    ∃ hsum : ∑ r, mass r = 1,
    (Records.ofMass mass (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hsum).law.toOuterMeasure
        (Good des P.pattern HP.T₀ K)ᶜ ≤
      ENNReal.ofReal (10 * Real.exp (-(1 / 16 : ℝ) * K * HP.b)) := by
  intro slots ψ mass
  have hψ_sup : ∀ x : (Fin 2 × Fin D) × (LC.Ref k × SupRem k HP.m),
      x.2.2.1 = ⟨0, Nat.succ_pos HP.m⟩ ∨ ψ x = 0 := fun x => by
    dsimp only [ψ, supInitVec]
    by_cases hx : x.2.2.1 = ⟨0, Nat.succ_pos HP.m⟩
    · exact Or.inl hx
    · exact Or.inr (dif_neg hx)
  have hψ_norm : ∑ x : (Fin 2 × Fin D) × (LC.Ref k × SupRem k HP.m), ‖ψ x‖ ^ 2 = 1 := by
    have hbij : ∑ x : (Fin 2 × Fin D) × (LC.Ref k × SupRem k HP.m), ‖ψ x‖ ^ 2 =
        (∑ y : (Fin 2 × Fin D) × LC.Ref k, ‖LC.basisInput S true y‖ ^ 2) *
          (∑ z : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * HP.m), ‖w z‖ ^ 2) := by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      let emb (p : ((Fin 2 × Fin D) × LC.Ref k) × QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * HP.m)) :
          (Fin 2 × Fin D) × (LC.Ref k × SupRem k HP.m) :=
        (p.1.1, (p.1.2, ⟨⟨0, Nat.succ_pos HP.m⟩, (by simp : 2 * HP.m = 2 * HP.m - 0) ▸ p.2⟩))
      have hinj : Function.Injective emb := by
        rintro ⟨⟨i1, r1⟩, z1⟩ ⟨⟨i2, r2⟩, z2⟩ h
        have hi : i1 = i2 := congrArg Prod.fst h
        have hr : r1 = r2 := congrArg (fun q => q.2.1) h
        have hz : z1 = z2 := by
          have hσ := congrArg (fun q => q.2.2) h
          dsimp only [emb] at hσ
          have h2 : HEq (cast (congrArg (QIT.TensorPower (TC.Dat k × TC.Dat k)) (tsub_zero (2 * HP.m)).symm) z1)
              (cast (congrArg (QIT.TensorPower (TC.Dat k × TC.Dat k)) (tsub_zero (2 * HP.m)).symm) z2) := by
            simpa only [eqRec_eq_cast] using (Sigma.mk.inj hσ).2
          exact eq_of_heq ((cast_heq _ z1).symm.trans (h2.trans (cast_heq _ z2)))
        subst hi hr hz; rfl
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
      · rw [Finset.sum_image (fun _ _ _ _ h => hinj h), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by
          simp [emb, ψ, supInitVec, mul_pow]
      · intro x _ hnot
        have hx0 : x.2.2.1 ≠ ⟨0, Nat.succ_pos HP.m⟩ := fun h0 => hnot (Finset.mem_image.2
          ⟨((x.1, x.2.1), (by rw [h0]; simp : 2 * HP.m - (x.2.2.1 : ℕ) = 2 * HP.m) ▸ x.2.2.2),
            Finset.mem_univ _, by rcases x with ⟨i, r, ⟨c, rem⟩⟩; dsimp only at h0; subst h0; rfl⟩)
        have hx0' : x.2.2.1 ≠ 0 := fun h => hx0 (Fin.ext (by simpa using congrArg Fin.val h))
        simp [ψ, supInitVec, hx0']
    rw [hbij, hw, mul_one]
    haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
    have hcard : (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k := by rw [LC.card_bits, Nat.cast_pow, Nat.cast_ofNat]
    have h1 : ∀ (d : TC.Dat k) (h : Fin 2),
        ∑ x : Fin D, ‖if x = S.lvl .zero h d then ((Real.sqrt (2 * Fintype.card (TC.Dat k)) : ℝ) : ℂ)⁻¹ else 0‖ ^ 2 =
          (2 * (2 : ℝ) ^ k)⁻¹ := fun d h => by
      rw [Finset.sum_eq_single (S.lvl .zero h d)]
      · rw [if_pos rfl, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Fintype.card (TC.Dat k)), hcard]
      · intro x _ hx; simp [hx]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    have h2 : ∑ p : Fin D, ∑ r : LC.Ref k, ‖LC.basisInput S true ((1, p), r)‖ ^ 2 = 1 := by
      rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin 2)]
      · rw [Fintype.sum_prod_type]
        calc ∑ d : TC.Dat k, ∑ h : Fin 2, ∑ p : Fin D, ‖LC.basisInput S true ((1, p), (0, d, h))‖ ^ 2
            = ∑ d : TC.Dat k, ∑ h : Fin 2, (2 * (2 : ℝ) ^ k)⁻¹ :=
              Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun h _ =>
                (Finset.sum_congr rfl fun p _ => by simp [LC.basisInput_apply, LC.orderCtrl, LC.targetVec_apply, mul_comm]).trans (h1 d h)
          _ = 1 := by simp [Finset.sum_const, nsmul_eq_mul, LC.card_bits]; field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
      · intro c _ hc; exact Finset.sum_eq_zero fun p _ => by simp [LC.basisInput_apply, hc]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    have h0 : ∑ p : Fin D, ∑ r : LC.Ref k, ‖LC.basisInput S true ((0, p), r)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun r _ => by simp [LC.basisInput, LC.orderCtrl]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two, h0, h2, zero_add]
  refine ⟨supA_mass_sum_of_le P S des p h₀ θ HP.m hp hc.countA_le ψ hψ_sup hψ_norm, ?_⟩
  let law := supA_law P S des p h₀ θ HP.m hp hc.countA_le ψ hψ_sup hψ_norm
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le; omega
  let t : ℝ := K * HP.T₀ / 2
  let σ2 : ℝ := 3 * (HP.b * (4 : ℝ) ^ k)
  have ht : 0 ≤ t := by dsimp [t]; have := HP.T₀_pos; positivity
  have hσ_tot : (3 / 2 : ℝ) * (P.L : ℝ) ≤ σ2 := by
    have hL' : (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
    rw [HP.hm] at hL'; dsimp [σ2]; linarith
  let B (isV : Bool) (mask : Fin P.L → Bool) : Set (SampleSeq P.L des) :=
    {r | ∃ s : ℕ, ¬ (((-(2 * t) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ maskedSi des P.pattern isV mask s r)}
  have hB_le : ∀ isV mask, law.law.toOuterMeasure (B isV mask) ≤
      ENNReal.ofReal (2 * ((sphereNet (TC.Dat k)).card : ℝ) *
        Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * t / 3)))) := fun isV mask => by
    have hcard : ((Finset.univ.filter fun i : Fin P.L => mask i = true).card : ℝ) ≤ (P.L : ℝ) := by
      exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin P.L)) _).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin])
    exact supA_maskedSi_bad_le P S des p h₀ θ HP.m hp hc.countA_le ψ hψ_sup hψ_norm isV mask ht (by linarith)
  have hsub : (Good des P.pattern HP.T₀ K)ᶜ ⊆
      B false (inList P.pattern .uA) ∪ B false (inList P.pattern .uB) ∪ B true (inList P.pattern .v) ∪
        B true (fun j => decide (P.pattern j = false)) ∪ B true (fun j => decide (P.pattern j = true)) := by
    intro r hr; by_contra hnot; simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hnot
    apply hr; refine ⟨fun ℓ s => ?_, fun b s => ?_⟩
    · rw [Si_eq_maskedSi, show -(K * HP.T₀) = -(2 * t) by dsimp [t]; ring]
      cases ℓ
      · exact not_not.1 fun h => h1 ⟨s, h⟩
      · exact not_not.1 fun h => h2 ⟨s, h⟩
      · exact not_not.1 fun h => h3 ⟨s, h⟩
    · rw [SiVPart_eq_maskedSi, show -(K * HP.T₀) = -(2 * t) by dsimp [t]; ring]
      cases b
      · exact not_not.1 fun h => h4 ⟨s, h⟩
      · exact not_not.1 fun h => h5 ⟨s, h⟩
  let q : ℝ := 2 * ((sphereNet (TC.Dat k)).card : ℝ) *
    Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * t / 3)))
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hfreed : law.law.toOuterMeasure (Good des P.pattern HP.T₀ K)ᶜ ≤
      ENNReal.ofReal (10 * ((sphereNet (TC.Dat k)).card : ℝ) *
        Real.exp (-((K * HP.T₀ / 2) ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * (K * HP.T₀ / 2) / 3)))) := by
    calc law.law.toOuterMeasure (Good des P.pattern HP.T₀ K)ᶜ
        ≤ law.law.toOuterMeasure _ := MeasureTheory.measure_mono hsub
      _ ≤ ((((law.law.toOuterMeasure (B false (inList P.pattern .uA)) +
              law.law.toOuterMeasure (B false (inList P.pattern .uB))) +
              law.law.toOuterMeasure (B true (inList P.pattern .v))) +
              law.law.toOuterMeasure (B true (fun j => decide (P.pattern j = false)))) +
              law.law.toOuterMeasure (B true (fun j => decide (P.pattern j = true)))) := by
            refine (MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ le_rfl)
            refine (MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ le_rfl)
            refine (MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ le_rfl)
            exact MeasureTheory.measure_union_le _ _
      _ ≤ ENNReal.ofReal q + ENNReal.ofReal q + ENNReal.ofReal q + ENNReal.ofReal q + ENNReal.ofReal q :=
          add_le_add (add_le_add (add_le_add (add_le_add (hB_le _ _) (hB_le _ _)) (hB_le _ _)) (hB_le _ _)) (hB_le _ _)
      _ = _ := by
          rw [← ENNReal.ofReal_add hq0 hq0, ← ENNReal.ofReal_add (by linarith) hq0,
            ← ENNReal.ofReal_add (by linarith) hq0, ← ENNReal.ofReal_add (by linarith) hq0]
          congr 1; dsimp [q, t]; ring
  refine hfreed.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcard : ((sphereNet (TC.Dat k)).card : ℝ) ≤ Real.exp (5 * (2 : ℝ) ^ k) := by
    simpa [LC.card_bits] using card_sphereNet_le_exp (TC.Dat k)
  have hexp : Real.exp (-((K * HP.T₀ / 2) ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * (K * HP.T₀ / 2) / 3))) ≤
      Real.exp (-(3 / 16 : ℝ) * K * HP.b) :=
    Real.exp_le_exp.2 (LAppGoodSamplesAux.freedman_exp_good_le_nine HP.b_pos (by linarith))
  have hcomb : ((sphereNet (TC.Dat k)).card : ℝ) *
      Real.exp (-((K * HP.T₀ / 2) ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * (K * HP.T₀ / 2) / 3))) ≤
      Real.exp (-(1 / 16 : ℝ) * K * HP.b) :=
    (mul_le_mul hcard hexp (Real.exp_pos _).le (Real.exp_pos _).le).trans
      ((Real.exp_add _ _).symm.le.trans (Real.exp_le_exp.2 (by have := HP.n_le_b; have := HP.b_pos; nlinarith)))
  linarith

end SupABOrth

end LAppDerivUVAAux

section DerivU

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

/- The recorded histories start at counter zero. On the support of the A
histories, P.countA ≤ m ensures enough pairs remain. The operators used in
the sign estimate preserve this support and commute with subsequent slots.
See the three *_of_le lemmas immediately above and their applications below. -/

namespace LAppDerivUVAAux

section DerivUHSqLe

variable {k D : ℕ}

/-- Replace `θ.U` member `h₀` and integrate over Haar: Fubini on `LC.haar2 k`. -/
theorem integral_haar2_setThetaU (k : ℕ) (h₀ : Fin 2)
    (F : LC.Theta2 k → ℝ) (hF : Continuous F) :
    ∫ θ, F θ ∂(LC.haar2 k) =
      ∫ θ, (∫ U, F (setThetaU θ h₀ U) ∂QIT.unitaryHaarMeasure (a := LC.Bits k)) ∂(LC.haar2 k) := by
  let μU : Measure (LC.U (LC.Bits k)) := QIT.unitaryHaarMeasure (a := LC.Bits k)
  let μP : Measure (LC.Pair (LC.Bits k)) := μU.prod μU
  let μ2 : Measure (LC.Pair (LC.Bits k) × LC.Pair (LC.Bits k)) := μP.prod μP
  have hFi : Integrable F (LC.haar2 k) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcont_inner : Continuous (fun θ : LC.Theta2 k => ∫ U, F (setThetaU θ h₀ U) ∂μU) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    refine continuous_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
    · intro θ
      refine (hF.comp ?_).aestronglyMeasurable
      change Continuous (fun U : LC.U (LC.Bits k) => ((θ.1.1, if h₀ = 0 then (U, θ.1.2.2) else (θ.1.2.1, U)), θ.2))
      split_ifs <;> fun_prop
    · intro θ; exact Filter.Eventually.of_forall fun U => hC _ (Set.mem_univ _)
    · exact Filter.Eventually.of_forall fun U => hF.comp (by
        change Continuous (fun θ : LC.Theta2 k => ((θ.1.1, if h₀ = 0 then (U, θ.1.2.2) else (θ.1.2.1, U)), θ.2))
        split_ifs <;> fun_prop)
  have hGi : Integrable (fun θ : LC.Theta2 k => ∫ U, F (setThetaU θ h₀ U) ∂μU) (LC.haar2 k) :=
    hcont_inner.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hL : ∫ θ, F θ ∂(LC.haar2 k) = ∫ gu, ∫ vw, F (gu, vw) ∂μ2 ∂μ2 := integral_prod F hFi
  have hR : ∫ θ, (∫ U, F (setThetaU θ h₀ U) ∂μU) ∂(LC.haar2 k) =
      ∫ gu, ∫ vw, (∫ U, F (setThetaU (gu, vw) h₀ U) ∂μU) ∂μ2 ∂μ2 := integral_prod _ hGi
  rw [hL, hR]
  have hgu_int : Integrable (fun gu => ∫ vw, F (gu, vw) ∂μ2) μ2 :=
    (hFi.integral_prod_left)
  have hGgu_int : Integrable (fun gu => ∫ vw, (∫ U, F (setThetaU (gu, vw) h₀ U) ∂μU) ∂μ2) μ2 :=
    (hGi.integral_prod_left)
  have hFi_p : Integrable (Function.uncurry fun gu vw => F (gu, vw)) (μ2.prod μ2) := hFi
  have hGi_p : Integrable (Function.uncurry fun gu vw => ∫ U, F (setThetaU (gu, vw) h₀ U) ∂μU) (μ2.prod μ2) := hGi
  rw [integral_integral_swap hFi_p, integral_integral_swap hGi_p]
  refine integral_congr_ae (Filter.Eventually.of_forall fun vw => ?_)
  dsimp only
  have hslice_int : Integrable (fun gu => F (gu, vw)) (μP.prod μP) :=
    (hF.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hGslice_int : Integrable (fun gu => ∫ U, F (setThetaU (gu, vw) h₀ U) ∂μU) (μP.prod μP) :=
    (hcont_inner.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change ∫ gu, F (gu, vw) ∂(μP.prod μP) = ∫ gu, (∫ U, F (setThetaU (gu, vw) h₀ U) ∂μU) ∂(μP.prod μP)
  rw [integral_prod _ hslice_int, integral_prod _ hGslice_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  dsimp only
  have hu_int : Integrable (fun u => F ((g, u), vw)) μP :=
    (hF.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hGu_int : Integrable (fun u => ∫ U, F (setThetaU ((g, u), vw) h₀ U) ∂μU) μP :=
    (hcont_inner.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hu_int, integral_prod _ hGu_int]
  fin_cases h₀
  · rw [integral_integral_swap (by simpa [Function.uncurry, μP] using hu_int)]
    have hRHS : ∫ u0 : LC.U (LC.Bits k), ∫ u1 : LC.U (LC.Bits k),
          ∫ U : LC.U (LC.Bits k), F (setThetaU ((g, (u0, u1)), vw) 0 U) ∂μU ∂μU ∂μU =
        ∫ u1 : LC.U (LC.Bits k), ∫ U : LC.U (LC.Bits k), F ((g, (U, u1)), vw) ∂μU ∂μU := by
      have hconst : ∀ u0 : LC.U (LC.Bits k),
          (∫ u1 : LC.U (LC.Bits k),
            ∫ U : LC.U (LC.Bits k), F (setThetaU ((g, (u0, u1)), vw) 0 U) ∂μU ∂μU) =
          ∫ u1 : LC.U (LC.Bits k),
            ∫ U : LC.U (LC.Bits k), F ((g, (U, u1)), vw) ∂μU ∂μU := fun _ => rfl
      simp_rw [hconst]; rw [integral_const, probReal_univ, one_smul]
    exact hRHS.symm
  · refine integral_congr_ae (Filter.Eventually.of_forall fun u0 => ?_)
    change ∫ y : LC.U (LC.Bits k), F ((g, u0, y), vw) ∂μU =
      ∫ y : LC.U (LC.Bits k), ∫ U : LC.U (LC.Bits k), F (setThetaU ((g, u0, y), vw) 1 U) ∂μU ∂μU
    have hconst : (fun u1 : LC.U (LC.Bits k) => ∫ U : LC.U (LC.Bits k), F (setThetaU ((g, u0, u1), vw) 1 U) ∂μU) =
        fun _ => ∫ U : LC.U (LC.Bits k), F ((g, u0, U), vw) ∂μU := rfl
    rw [hconst, integral_const, probReal_univ, one_smul]

/-- Non-identity Paulis on `TC.Dat k` form a complete traceless family for `LAppSupply.eq_deriv_pauli`. -/
theorem pauli_nonzero_comp_uva (k : ℕ) (Z : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    ∑ a : {H : LC.PIdx k // H ≠ 0}, ((LC.pauli a.1)ᵀ * Z).trace • (LC.pauli a.1)ᵀ =
      (Fintype.card (TC.Dat k) : ℂ) • Z - Z.trace • (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) := by
  have hall : ∑ H : LC.PIdx k, ((LC.pauli H)ᵀ * Z).trace • (LC.pauli H)ᵀ =
      (Fintype.card (TC.Dat k) : ℂ) • Z := by
    have hcard : (Fintype.card (TC.Dat k) : ℂ) = (2 ^ k : ℂ) := by simp [TC.Dat]
    have h := congrArg (fun M => (2 ^ k : ℂ) • M) (LC.pauli_expand Z)
    dsimp only at h
    rw [smul_smul, mul_inv_cancel₀ (by positivity : (2 ^ k : ℂ) ≠ 0), one_smul] at h
    rw [hcard, h]
    exact Finset.sum_congr rfl fun H _ => LC.trace_transpose_smul_transpose H Z
  have hsplit : ∑ H : LC.PIdx k, ((LC.pauli H)ᵀ * Z).trace • (LC.pauli H)ᵀ =
      Z.trace • (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) +
        ∑ a : {H : LC.PIdx k // H ≠ 0}, ((LC.pauli a.1)ᵀ * Z).trace • (LC.pauli a.1)ᵀ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : LC.PIdx k))]
    congr 1
    · simp [LC.pauli_zero]
    · refine Finset.sum_bij (fun H hH => ⟨H, (Finset.mem_erase.mp hH).1⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro ⟨H, hH⟩ _; exact ⟨H, Finset.mem_erase.2 ⟨hH, Finset.mem_univ _⟩, rfl⟩
      · intro _ _; rfl
  rw [hsplit] at hall
  exact eq_sub_of_add_eq' hall

/-- Lift an operator on `LC.Ref k × Env` to `LC.Omega P (LC.Ref k × SupRem k m)` (acting as
identity on `X` and `SupRem`). -/
def supA_liftSupRE {m : ℕ} {X : Type} [DecidableEq X]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) :
    CMatrix (X × (LC.Ref k × SupRem k m) × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  Matrix.of fun ω₁ ω₂ =>
    if ω₁.1 = ω₂.1 ∧ ω₁.2.1.2 = ω₂.2.1.2 then M (ω₁.2.1.1, ω₁.2.2) (ω₂.2.1.1, ω₂.2.2) else 0

theorem norm_le_iff_mulVec_normSq_uva {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix α β ℂ) {C : ℝ} (hC : 0 ≤ C) :
    ‖M‖ ≤ C ↔ ∀ v : β → ℂ, ∑ i, ‖(M *ᵥ v) i‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  constructor
  · intro hM v
    have h := (Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 v)).trans
      (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    simpa only [mul_pow, EuclideanSpace.norm_sq_eq] using hsq
  · intro h
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
    have hv := h v.ofLp
    have hsq : ‖M.toEuclideanLin v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact hv
    exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg _))

theorem op2_eq_sum_op1_uva {Ω : Type} [Fintype Ω] [DecidableEq Ω] {L : ℕ}
    (ℛ : TC.Regs Ω L k) {a b : TC.Addr L} (hab : a ≠ b) (A : CMatrix (TC.Dat k × TC.Dat k)) :
    ℛ.op2 a b A = ∑ p : (TC.Dat k × TC.Dat k) × (TC.Dat k × TC.Dat k),
      A p.1 p.2 • (ℛ.op1 a (Matrix.single p.1.1 p.2.1 1) * ℛ.op1 b (Matrix.single p.1.2 p.2.2 1)) := by
  have h1 : A = ∑ p : (TC.Dat k × TC.Dat k) × (TC.Dat k × TC.Dat k),
      A p.1 p.2 • (Matrix.single p.1.1 p.2.1 (1 : ℂ) ⊗ₖ Matrix.single p.1.2 p.2.2 (1 : ℂ)) := by
    ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single ((u₁, v₁), (u₂, v₂))]
    · simp
    · intro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ _ hne
      by_cases h1 : a₁ = u₁ ∧ a₂ = u₂
      · by_cases h2 : b₁ = v₁ ∧ b₂ = v₂
        · exact absurd (by rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rfl) hne
        · simp [h1, h2]
      · simp [h1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  conv_lhs => rw [h1]
  have hop2_sum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → CMatrix (TC.Dat k × TC.Dat k)),
      ℛ.op2 a b (∑ i ∈ s, f i) = ∑ i ∈ s, ℛ.op2 a b (f i) := fun s f => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.sum_insert hx, ℛ.op2_add, ih, Finset.sum_insert hx]
  rw [hop2_sum]
  exact Finset.sum_congr rfl fun p _ => by
    rw [ℛ.op2_smul, ← ℛ.op1_mul_op1 hab]

theorem supA_liftSupRE_one {m : ℕ} {X : Type} [DecidableEq X]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) :
    supA_liftSupRE (m := m) (X := X) P (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) =
      letI := Classical.decEq (X × (LC.Ref k × SupRem k m) × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))
      1 := by
  classical
  ext ⟨x₁, ⟨r₁, s₁⟩, e₁⟩ ⟨x₂, ⟨r₂, s₂⟩, e₂⟩
  simp only [supA_liftSupRE, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : x₁ = x₂ <;> by_cases h2 : s₁ = s₂ <;> by_cases h3 : r₁ = r₂ <;> by_cases h4 : e₁ = e₂ <;>
    simp [h1, h2, h3, h4]

theorem supA_liftSupRE_mul {m : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (M₁ M₂ : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) :
    supA_liftSupRE (m := m) (X := X) P (M₁ * M₂) =
      supA_liftSupRE (m := m) (X := X) P M₁ * supA_liftSupRE (m := m) (X := X) P M₂ := by
  classical
  ext ⟨x₁, ⟨r₁, s₁⟩, e₁⟩ ⟨x₂, ⟨r₂, s₂⟩, e₂⟩
  simp only [supA_liftSupRE, Matrix.of_apply, Matrix.mul_apply]
  by_cases hx : x₁ = x₂ ∧ s₁ = s₂
  · rcases hx with ⟨rfl, rfl⟩
    simp only [and_self, if_true]
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image fun q : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => (x₁, (q.1, s₁), q.2)))]
    · rw [Finset.sum_image (fun q₁ _ q₂ _ he => Prod.ext (congrArg (fun z => z.2.1.1) he)
        (congrArg (fun z => z.2.2) he))]
      exact Finset.sum_congr rfl fun _ _ => by simp
    · intro ⟨x', ⟨r', s'⟩, e'⟩ _ hnot
      by_cases hxs : x₁ = x' ∧ s₁ = s'
      · rcases hxs with ⟨rfl, rfl⟩
        exact absurd (Finset.mem_image.2 ⟨(r', e'), Finset.mem_univ _, rfl⟩) hnot
      · simp [hxs]
  · rw [if_neg hx]
    symm; refine Finset.sum_eq_zero fun ⟨x', ⟨r', s'⟩, e'⟩ _ => ?_
    by_cases h1 : x₁ = x' ∧ s₁ = s'
    · rcases h1 with ⟨rfl, rfl⟩; simp [hx]
    · simp [h1]

theorem supA_liftSupRE_conjTranspose {m : ℕ} {X : Type} [DecidableEq X]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) :
    (supA_liftSupRE (m := m) (X := X) P M)ᴴ = supA_liftSupRE (m := m) (X := X) P Mᴴ := by
  ext ⟨x₁, ⟨r₁, s₁⟩, e₁⟩ ⟨x₂, ⟨r₂, s₂⟩, e₂⟩
  simp only [supA_liftSupRE, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : x₁ = x₂ ∧ s₁ = s₂
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬ (x₂ = x₁ ∧ s₂ = s₁) := fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
    simp [h, h']

theorem supA_liftSupRE_smul {m : ℕ} {X : Type} [DecidableEq X]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (c : ℂ)
    (M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) :
    supA_liftSupRE (m := m) (X := X) P (c • M) = c • supA_liftSupRE (m := m) (X := X) P M := by
  ext ω₁ ω₂; simp only [supA_liftSupRE, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem supA_liftSupRE_sum {ι : Type} {m : ℕ} {X : Type} [DecidableEq X]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (s : Finset ι)
    (f : ι → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) :
    supA_liftSupRE (m := m) (X := X) P (∑ i ∈ s, f i) =
      ∑ i ∈ s, supA_liftSupRE (m := m) (X := X) P (f i) := by
  ext ω₁ ω₂; simp only [supA_liftSupRE, Matrix.of_apply, Matrix.sum_apply]
  split_ifs <;> simp

theorem supA_liftSupRE_envRegOpRE {m : ℕ} {X : Type} [DecidableEq X]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (j : Fin P.L)
    (A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    supA_liftSupRE (m := m) (X := X) P (envRegOpRE (R := LC.Ref k) j A) =
      envRegOp (X := X) (R := LC.Ref k × SupRem k m) j A := by
  ext ⟨x₁, ⟨r₁, s₁⟩, e₁⟩ ⟨x₂, ⟨r₂, s₂⟩, e₂⟩
  simp only [supA_liftSupRE, envRegOpRE, envRegOp_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases hx : x₁ = x₂ <;> by_cases hs : s₁ = s₂ <;> by_cases hr : r₁ = r₂ <;>
    simp [hx, hs, hr]

theorem supA_liftSupRE_eq_liftRE {m : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) :
    supA_liftSupRE (m := m) (X := (Fin 2 × Fin D) × P.Junk) P M =
      liftRE P (Matrix.of fun p q : (LC.Ref k × SupRem k m) × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) =>
        if p.1.2 = q.1.2 then M (p.1.1, p.2) (q.1.1, q.2) else 0) := by
  ext ⟨x₁, ⟨r₁, s₁⟩, e₁⟩ ⟨x₂, ⟨r₂, s₂⟩, e₂⟩
  simp only [supA_liftSupRE, liftRE, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hx : x₁ = x₂ <;> by_cases hs : s₁ = s₂ <;> simp [hx, hs]

open Classical in
theorem norm_supA_liftSupRE_le {m : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) :
    ‖supA_liftSupRE (m := m) (X := X) P M‖ ≤ ‖M‖ := by
  convert (norm_le_iff_mulVec_normSq_uva (supA_liftSupRE (m := m) (X := X) P M) (norm_nonneg M)).2 ?_
  intro v
  rw [Fintype.sum_prod_type]
  calc ∑ x : X, ∑ rs : (LC.Ref k × SupRem k m) × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          ‖(supA_liftSupRE (m := m) (X := X) P M *ᵥ v) (x, rs)‖ ^ 2
      = ∑ x : X, ∑ s : SupRem k m, ∑ re : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          ‖(M *ᵥ fun q => v (x, (q.1, s), q.2)) re‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        let e : (SupRem k m × (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) ≃
            (LC.Ref k × SupRem k m) × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) :=
          ⟨fun p => ((p.2.1, p.1), p.2.2), fun q => (q.1.2, (q.1.1, q.2)),
            fun ⟨_, ⟨_, _⟩⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun re _ => ?_
        congr 2
        simp only [e, Equiv.coe_fn_mk, Matrix.mulVec, dotProduct, supA_liftSupRE, Matrix.of_apply]
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.image fun q : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => (x, (q.1, s), q.2)))]
        · rw [Finset.sum_image (fun q₁ _ q₂ _ he => Prod.ext (congrArg (fun z => z.2.1.1) he)
            (congrArg (fun z => z.2.2) he))]
          exact Finset.sum_congr rfl fun _ _ => by simp
        · intro ⟨x', ⟨r', s'⟩, e'⟩ _ hnot
          by_cases hxs : x = x' ∧ s = s'
          · rcases hxs with ⟨rfl, rfl⟩
            exact absurd (Finset.mem_image.2 ⟨(r', e'), Finset.mem_univ _, rfl⟩) hnot
          · simp [hxs]
    _ ≤ ∑ x : X, ∑ s : SupRem k m,
          ‖M‖ ^ 2 * ∑ re : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k), ‖v (x, (re.1, s), re.2)‖ ^ 2 := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun s _ => ?_
        have h := (norm_le_iff_mulVec_normSq_uva M (norm_nonneg M)).1 le_rfl
        exact h (fun q => v (x, (q.1, s), q.2))
    _ = ‖M‖ ^ 2 * ∑ ω, ‖v ω‖ ^ 2 := by
        simp_rw [← Finset.mul_sum]; congr 1
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        let e : (SupRem k m × (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) ≃
            (LC.Ref k × SupRem k m) × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) :=
          ⟨fun p => ((p.2.1, p.1), p.2.2), fun q => (q.1.2, (q.1.1, q.2)),
            fun ⟨_, ⟨_, _⟩⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        rfl

open Classical in
theorem mulVec_normSq_supA_liftSupRE_le {m : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) {C : ℝ} (hC : 0 ≤ C)
    (hM : ‖M‖ ≤ C)
    (v : X × (LC.Ref k × SupRem k m) × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ) :
    ∑ ω, ‖(supA_liftSupRE (m := m) (X := X) P M *ᵥ v) ω‖ ^ 2 ≤ C ^ 2 * ∑ ω, ‖v ω‖ ^ 2 := by
  letI : DecidableEq (X × (LC.Ref k × SupRem k m) × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) := Classical.decEq _
  exact (norm_le_iff_mulVec_normSq_uva (supA_liftSupRE (m := m) (X := X) P M) hC).1
    ((norm_supA_liftSupRE_le (m := m) (X := X) P M).trans hM) v

open Classical in
theorem supA_liftSupRE_op1 {m : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (q : TC.Addr P.L) (hq : q ≠ .out)
    (A : CMatrix (TC.Dat k)) :
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    let ℛ := uvRefEnvRegs P.L k
    let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      (TC.Lens.empty (α := X) (V := TC.Dat k)) (rL.fst (β := SupRem k m)) TC.Lens.Lawful.empty hrL.fst
    supA_liftSupRE (m := m) (X := X) P (ℛ.op1 q A) = ℛ_s.op1 q A := by
  intro rL hrL ℛ ℛ_s
  ext ⟨x₁, ⟨r₁, s₁⟩, e₁⟩ ⟨x₂, ⟨r₂, s₂⟩, e₂⟩
  simp only [supA_liftSupRE, Matrix.of_apply, TC.Regs.op1_apply]
  cases q with
  | out => exact absurd rfl hq
  | ref =>
    simp only [ℛ, ℛ_s, uvRefEnvRegs, TC.Regs.refEnv, TC.Regs.cfg, TC.cfgLens,
      TC.refEnvLens, TC.Lens.snd, TC.Lens.fst, TC.Lens.link, Prod.mk.injEq]
    cases hg1 : rL.get r₁ <;> cases hg2 : rL.get r₂ <;> simp <;>
      by_cases hx : x₁ = x₂ <;> by_cases hs : s₁ = s₂ <;> simp [hx, hs] <;>
      split_ifs <;> simp_all
  | slotIn j =>
    simp only [ℛ, ℛ_s, uvRefEnvRegs, TC.Regs.refEnv, TC.Regs.cfg, TC.cfgLens,
      TC.refEnvLens, TC.Lens.snd, TC.Lens.pi, TC.slotInLens, TC.Lens.link, Prod.mk.injEq]
    cases hg1 : (TC.Lens.option (TC.HasData.inField (k := k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k))).get (e₁ j) <;>
    cases hg2 : (TC.Lens.option (TC.HasData.inField (k := k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k))).get (e₂ j) <;>
      simp only [Option.elim_none, Option.elim_some]
    all_goals (by_cases hx : x₁ = x₂ <;> by_cases hs : s₁ = s₂ <;> simp [hx, hs] <;> split_ifs <;> simp_all)
  | slotOut j =>
    simp only [ℛ, ℛ_s, uvRefEnvRegs, TC.Regs.refEnv, TC.Regs.cfg, TC.cfgLens,
      TC.refEnvLens, TC.Lens.snd, TC.Lens.pi, TC.slotOutLens, TC.Lens.link, Prod.mk.injEq]
    cases hg1 : (TC.Lens.option (TC.HasData.outField (k := k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k))).get (e₁ j) <;>
    cases hg2 : (TC.Lens.option (TC.HasData.outField (k := k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k))).get (e₂ j) <;>
      simp only [Option.elim_none, Option.elim_some]
    all_goals (by_cases hx : x₁ = x₂ <;> by_cases hs : s₁ = s₂ <;> simp [hx, hs] <;> split_ifs <;> simp_all)

open Classical in
theorem supA_liftSupRE_op2 {m : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {a b : TC.Addr P.L}
    (ha : a ≠ .out) (hb : b ≠ .out) (hab : a ≠ b) (A : CMatrix (TC.Dat k × TC.Dat k)) :
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    let ℛ := uvRefEnvRegs P.L k
    let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      (TC.Lens.empty (α := X) (V := TC.Dat k)) (rL.fst (β := SupRem k m)) TC.Lens.Lawful.empty hrL.fst
    supA_liftSupRE (m := m) (X := X) P (ℛ.op2 a b A) = ℛ_s.op2 a b A := by
  intro rL hrL ℛ ℛ_s
  rw [op2_eq_sum_op1_uva ℛ hab A, op2_eq_sum_op1_uva ℛ_s hab A, supA_liftSupRE_sum]
  exact Finset.sum_congr rfl fun p _ => by
    rw [supA_liftSupRE_smul, supA_liftSupRE_mul, supA_liftSupRE_op1 P a ha, supA_liftSupRE_op1 P b hb]

open Classical in
theorem supA_liftSupRE_transJRef {m : ℕ} {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (des : Design (TC.Dat k))
    (θ_val : ℝ) (t : Fin P.L) (r : SampleSeq P.L des) :
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      (TC.Lens.empty (α := X) (V := TC.Dat k)) (rL.fst (β := SupRem k m)) TC.Lens.Lawful.empty hrL.fst
    supA_liftSupRE (m := m) (X := X) P (transJRef P rL hrL des θ_val t r) =
      transJ ℛ_s .ref (.slotIn t) (priorRegsB P des r t) θ_val * ℛ_s.op2 .ref (.slotIn t) 1 := by
  intro rL hrL ℛ_s
  let ℛ := uvRefEnvRegs P.L k
  have hsub : ∀ (A B : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      supA_liftSupRE (m := m) (X := X) P (A - B) =
      supA_liftSupRE (m := m) (X := X) P A - supA_liftSupRE (m := m) (X := X) P B := fun A B => by
    ext ω₁ ω₂; simp only [supA_liftSupRE, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp
  have hadd : ∀ (A B : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      supA_liftSupRE (m := m) (X := X) P (A + B) =
      supA_liftSupRE (m := m) (X := X) P A + supA_liftSupRE (m := m) (X := X) P B := fun A B => by
    ext ω₁ ω₂; simp only [supA_liftSupRE, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  have hinv : ∀ A : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
      supA_liftSupRE (m := m) (X := X) P A⁻¹ = (supA_liftSupRE (m := m) (X := X) P A)⁻¹ := fun A => by
    by_cases h : IsUnit A.det
    · have h1 : supA_liftSupRE (m := m) (X := X) P A * supA_liftSupRE (m := m) (X := X) P A⁻¹ = 1 := by
        rw [← supA_liftSupRE_mul, Matrix.mul_nonsing_inv A h]; convert supA_liftSupRE_one (m := m) (X := X) P
      have h1L : supA_liftSupRE (m := m) (X := X) P A⁻¹ * supA_liftSupRE (m := m) (X := X) P A = 1 := by
        rw [← supA_liftSupRE_mul, Matrix.nonsing_inv_mul A h]; convert supA_liftSupRE_one (m := m) (X := X) P
      have hmul : IsUnit (supA_liftSupRE (m := m) (X := X) P A) :=
        ⟨⟨supA_liftSupRE (m := m) (X := X) P A, supA_liftSupRE (m := m) (X := X) P A⁻¹,
          by ext a b; have := congrFun (congrFun h1 a) b; simp only [Matrix.one_apply] at this ⊢; by_cases hab : a = b <;> simp [hab] at this ⊢ <;> exact this,
          by ext a b; have := congrFun (congrFun h1L a) b; simp only [Matrix.one_apply] at this ⊢; by_cases hab : a = b <;> simp [hab] at this ⊢ <;> exact this⟩, rfl⟩
      have h2 : IsUnit (supA_liftSupRE (m := m) (X := X) P A).det := by
        rw [← Matrix.isUnit_iff_isUnit_det]; convert hmul
      have h4 := congrArg ((supA_liftSupRE (m := m) (X := X) P A)⁻¹ * ·) h1
      dsimp only at h4
      rw [← Matrix.mul_assoc] at h4
      have hinvL : (supA_liftSupRE (m := m) (X := X) P A)⁻¹ * supA_liftSupRE (m := m) (X := X) P A = 1 := by
        convert Matrix.nonsing_inv_mul (supA_liftSupRE (m := m) (X := X) P A) h2
      rw [hinvL, Matrix.one_mul, Matrix.mul_one] at h4
      exact h4
    · have hnu : ¬ IsUnit (supA_liftSupRE (m := m) (X := X) P A).det := by
        intro hu
        let x₀ : X := Classical.arbitrary X
        let s₀ : SupRem k m := ⟨⟨0, Nat.succ_pos m⟩, (QIT.tensorPowerEquiv (2 * m)).symm (fun _ => (fun _ => 0, fun _ => 0))⟩
        let B : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
          Matrix.of fun q₁ q₂ => (supA_liftSupRE (m := m) (X := X) P A)⁻¹ (x₀, (q₁.1, s₀), q₁.2) (x₀, (q₂.1, s₀), q₂.2)
        have hAB : A * B = 1 := by
          ext q₁ q₂
          have he := congrFun (congrFun (Matrix.mul_nonsing_inv _ hu) (x₀, (q₁.1, s₀), q₁.2)) (x₀, (q₂.1, s₀), q₂.2)
          simp only [Matrix.mul_apply, Matrix.one_apply, Prod.mk.injEq, true_and, and_true] at he ⊢
          rw [show (if q₁ = q₂ then (1 : ℂ) else 0) = if q₁.1 = q₂.1 ∧ q₁.2 = q₂.2 then 1 else 0 by
            simp [Prod.ext_iff], ← he]
          rw [← Finset.sum_subset (Finset.subset_univ
            (Finset.univ.image fun q : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => (x₀, (q.1, s₀), q.2)))]
          · rw [Finset.sum_image (fun a _ b _ hab => Prod.ext (congrArg (fun z => z.2.1.1) hab)
              (congrArg (fun z => z.2.2) hab))]
            exact Finset.sum_congr rfl fun q _ => by
              simp only [B, supA_liftSupRE, Matrix.of_apply, and_self, if_true]; convert rfl
          · intro ⟨x', ⟨r', s'⟩, e'⟩ _ hnot
            have hne : ¬ (x₀ = x' ∧ s₀ = s') := fun ⟨hx, hs⟩ => hnot (Finset.mem_image.2
              ⟨(r', e'), Finset.mem_univ _, by subst hx hs; rfl⟩)
            simp [supA_liftSupRE, hne]
        exact h ((Matrix.isUnit_iff_isUnit_det A).1 ⟨⟨A, B, hAB, mul_eq_one_comm.mp hAB⟩, rfl⟩)
      rw [Matrix.nonsing_inv_apply_not_isUnit _ h]
      rw [show (supA_liftSupRE (m := m) (X := X) P A)⁻¹ = 0 by
        convert Matrix.nonsing_inv_apply_not_isUnit (supA_liftSupRE (m := m) (X := X) P A) hnu]
      ext; simp [supA_liftSupRE]
  have hS : supA_liftSupRE (m := m) (X := X) P (Ssum ℛ (.slotIn t) (priorRegsB P des r t)) =
      Ssum ℛ_s (.slotIn t) (priorRegsB P des r t) := by
    unfold Ssum; rw [supA_liftSupRE_sum]
    exact Finset.sum_congr rfl fun j hj =>
      supA_liftSupRE_op2 P (by simp) (by rintro rfl; exact out_notMem_priorRegsB P des r t hj)
        (by rintro rfl; exact slotIn_notMem_priorRegsB P des r t hj) _
  have hpt : ∀ a : TC.Addr P.L, a ≠ .out →
      supA_liftSupRE (m := m) (X := X) P (ℛ.op1 a 1) = ℛ_s.op1 a 1 := fun a ha =>
    supA_liftSupRE_op1 P a ha 1
  have hptAt : ∀ (a : TC.Addr P.L) (ha : a ≠ .out) (M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      supA_liftSupRE (m := m) (X := X) P (ℛ.ptAt a M) =
        ℛ_s.ptAt a (supA_liftSupRE (m := m) (X := X) P M) := fun a ha M => by
    have hop1_eq : ∀ B : CMatrix (TC.Dat k), supA_liftSupRE (m := m) (X := X) P (ℛ.op1 a B) = ℛ_s.op1 a B :=
      fun B => supA_liftSupRE_op1 P a ha B
    rw [TC.Regs.ptAt_apply, TC.Regs.ptAt_apply, hadd, supA_liftSupRE_sum]
    congr 1
    · exact Finset.sum_congr rfl fun v _ => by
        rw [supA_liftSupRE_sum]; exact Finset.sum_congr rfl fun w _ => by
          conv_lhs => rw [supA_liftSupRE_mul, supA_liftSupRE_mul, hop1_eq]
    · rw [supA_liftSupRE_mul, supA_liftSupRE_mul, hsub, supA_liftSupRE_one, hop1_eq]; convert rfl
  have hav : ∀ (a : TC.Addr P.L) (ha : a ≠ .out) (M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      supA_liftSupRE (m := m) (X := X) P (ℛ.avAt a M) =
        ℛ_s.avAt a (supA_liftSupRE (m := m) (X := X) P M) := fun a ha M => by
    have hop1_eq : ∀ B : CMatrix (TC.Dat k), supA_liftSupRE (m := m) (X := X) P (ℛ.op1 a B) = ℛ_s.op1 a B :=
      fun B => supA_liftSupRE_op1 P a ha B
    rw [TC.Regs.avAt_apply, TC.Regs.avAt_apply, hadd, supA_liftSupRE_smul, supA_liftSupRE_sum]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun v _ => by
        rw [supA_liftSupRE_sum]; exact Finset.sum_congr rfl fun w _ => by
          conv_lhs => rw [supA_liftSupRE_mul, supA_liftSupRE_mul, hop1_eq, hop1_eq]
    · rw [supA_liftSupRE_mul, supA_liftSupRE_mul, hsub, supA_liftSupRE_one, hop1_eq]; convert rfl
  have hC : supA_liftSupRE (m := m) (X := X) P (transferWeight ℛ (.slotIn t) (priorRegsB P des r t) θ_val) =
      transferWeight ℛ_s (.slotIn t) (priorRegsB P des r t) θ_val := by
    unfold transferWeight bellResolvent
    rw [hptAt (.slotIn t) (by simp), hinv, hadd, supA_liftSupRE_one,
      supA_liftSupRE_smul, hS]
    convert rfl
  have hnorm : supA_liftSupRE (m := m) (X := X) P (transNormalizer ℛ (.slotIn t) (priorRegsB P des r t) θ_val) =
      transNormalizer ℛ_s (.slotIn t) (priorRegsB P des r t) θ_val := by
    unfold transNormalizer transDenom; simp only [sq]
    rw [supA_liftSupRE_smul, hinv, hsub, supA_liftSupRE_mul, hav (.slotIn t) (by simp), hC,
      supA_liftSupRE_smul, hav (.slotIn t) (by simp), supA_liftSupRE_mul, hC]
    convert rfl
  change supA_liftSupRE (m := m) (X := X) P
    (transJ ℛ .ref (.slotIn t) (priorRegsB P des r t) θ_val * ℛ.op2 .ref (.slotIn t) 1) = _
  rw [supA_liftSupRE_mul, supA_liftSupRE_op2 P (by simp) (by simp) (by simp)]
  congr 1
  unfold transJ; simp only [Matrix.mul_assoc]
  rw [supA_liftSupRE_mul, supA_liftSupRE_mul, supA_liftSupRE_mul,
    hnorm, hC, hsub, supA_liftSupRE_smul, supA_liftSupRE_one]
  congr 1; congr 1; congr 1
  · unfold TC.Regs.bellAt; rw [supA_liftSupRE_op2 P (by simp) (by simp) (by simp)]; convert rfl

set_option maxHeartbeats 800000 in
theorem supA_liftSupRE_LtRef_eq_LtSample {m : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (des : Design (TC.Dat k))
    (a : ℝ) (M : CMatrix (TC.Dat k)) (t : Fin P.L) (r : SampleSeq P.L des) :
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    supA_liftSupRE (m := m) (X := (Fin 2 × Fin D) × P.Junk) P (LtRef P rL hrL des a M t r) =
      LtSample P (LC.Ref k × SupRem k m) (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k))
        (rL.fst (β := SupRem k m)) TC.Lens.Lawful.empty hrL.fst des a M t r := by
  classical
  intro rL hrL
  let ℛ := uvRefEnvRegs P.L k
  let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
    (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k)) (rL.fst (β := SupRem k m))
    TC.Lens.Lawful.empty hrL.fst
  have hEst : ∀ s : Fin P.L, s ≠ t →
      supA_liftSupRE (m := m) (X := (Fin 2 × Fin D) × P.Junk) P (EstSample ℛ des P.pattern a s t r) =
        EstSample ℛ_s des P.pattern a s t r := fun s hst => by
    rw [EstSample_eq_pauli_sum ℛ des P.pattern a hst r,
      EstSample_eq_pauli_sum ℛ_s des P.pattern a hst r,
      supA_liftSupRE_smul, supA_liftSupRE_sum]
    congr 1; exact Finset.sum_congr rfl fun Q _ => by
      rw [supA_liftSupRE_mul, supA_liftSupRE_op1 (X := (Fin 2 × Fin D) × P.Junk) P (.slotOut s) (by simp),
        supA_liftSupRE_op1 (X := (Fin 2 × Fin D) × P.Junk) P (.slotOut t) (by simp)]
      convert rfl
  unfold LtRef LtSample LtCfg; dsimp only
  rw [supA_liftSupRE_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hst : s ≠ t := ne_of_lt (Finset.mem_filter.mp hs).2.2.1
  rw [supA_liftSupRE_smul, supA_liftSupRE_mul, supA_liftSupRE_mul, supA_liftSupRE_mul,
    supA_liftSupRE_envRegOpRE, supA_liftSupRE_envRegOpRE,
    show (TC.Regs.refEnv rL hrL) = ℛ from rfl,
    supA_liftSupRE_op1 (X := (Fin 2 × Fin D) × P.Junk) P (.slotIn s) (by simp), hEst s hst]
  simp only [slotSignOpCfg, ℛ_s]; convert rfl

theorem supA_liftSupRE_LtRef_eq_LtCfg_X {m : ℕ} {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (des : Design (TC.Dat k))
    (a : ℝ) (M : CMatrix (TC.Dat k)) (t : Fin P.L) (r : SampleSeq P.L des) :
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    supA_liftSupRE (m := m) (X := X) P (LtRef P rL hrL des a M t r) =
      LtCfg (TC.Lens.empty (α := X) (V := TC.Dat k))
        (rL.fst (β := SupRem k m)) TC.Lens.Lawful.empty hrL.fst des P.pattern a M t r := by
  classical
  intro rL hrL
  let ℛ := uvRefEnvRegs P.L k
  let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
    (TC.Lens.empty (α := X) (V := TC.Dat k)) (rL.fst (β := SupRem k m))
    TC.Lens.Lawful.empty hrL.fst
  have hEst : ∀ s : Fin P.L, s ≠ t →
      supA_liftSupRE (m := m) (X := X) P (EstSample ℛ des P.pattern a s t r) =
        EstSample ℛ_s des P.pattern a s t r := fun s hst => by
    rw [EstSample_eq_pauli_sum ℛ des P.pattern a hst r,
      EstSample_eq_pauli_sum ℛ_s des P.pattern a hst r,
      supA_liftSupRE_smul, supA_liftSupRE_sum]
    congr 1; exact Finset.sum_congr rfl fun Q _ => by
      rw [supA_liftSupRE_mul, supA_liftSupRE_op1 (X := X) P (.slotOut s) (by simp),
        supA_liftSupRE_op1 (X := X) P (.slotOut t) (by simp)]
  unfold LtRef LtCfg; dsimp only
  rw [supA_liftSupRE_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hst : s ≠ t := ne_of_lt (Finset.mem_filter.mp hs).2.2.1
  rw [supA_liftSupRE_smul, supA_liftSupRE_mul, supA_liftSupRE_mul, supA_liftSupRE_mul,
    supA_liftSupRE_envRegOpRE, supA_liftSupRE_envRegOpRE,
    show (TC.Regs.refEnv rL hrL) = ℛ from rfl,
    supA_liftSupRE_op1 (X := X) P (.slotIn s) (by simp), hEst s hst]
  simp only [slotSignOpCfg, ℛ_s]; convert rfl

set_option maxHeartbeats 800000 in
theorem norm_transJRef_le_eight {cs : TC.HighConsts}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (des : Design (TC.Dat k))
    (HP : TC.HighParams cs k) (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (t : Fin P.L) (r : SampleSeq P.L des) :
    ‖transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des (cs.lam / HP.β) t r‖ ≤ 8 := by
  have hθ0 : 0 ≤ cs.lam / HP.β := div_nonneg cs.lam_pos.le HP.β_pos.le
  have hθ1 : cs.lam / HP.β ≤ 1 := (div_le_one HP.β_pos).2 (by linarith [HP.one_le_β])
  have hP : cs.lam / HP.β * ((priorRegsB P des r t).card : ℝ) ≤ 4 ^ k / 8 := by
    have hcard : (priorRegsB P des r t).card ≤ HP.ℓ := (priorRegsB_card_le P des r t).trans hc.countB_le
    calc cs.lam / HP.β * ((priorRegsB P des r t).card : ℝ)
        ≤ cs.lam / HP.β * (HP.ℓ : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hθ0
      _ = cs.lam * 4 ^ k := by rw [HP.hℓ]; field_simp [HP.β_pos.ne']
      _ ≤ (1 / 8) * 4 ^ k := by gcongr; linarith
      _ = 4 ^ k / 8 := by ring
  let ℛ := uvRefEnvRegs P.L k
  have hJ : ‖transJ ℛ .ref (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β)‖ ≤ 8 :=
    norm_transJ_le ℛ hθ0 hθ1 hk (slotIn_notMem_priorRegsB P des r t)
      (fun h => by
        unfold priorRegsB priorRegs at h
        rcases Finset.mem_image.mp h with ⟨_, _, hs⟩
        cases hs)
      (by simp) hP
  have hop1 : ∀ a : TC.Addr P.L, ‖ℛ.op1 a 1‖ ≤ 1 := fun a => by
    rw [norm_le_iff_mulVec_normSq_uva _ zero_le_one, one_pow]
    intro v; rw [one_mul]; refine Finset.sum_le_sum fun ω _ => ?_
    have hval : (ℛ.op1 a 1 *ᵥ v) ω = if ((ℛ.lens a).get ω).isSome then v ω else 0 := by
      simp only [Matrix.mulVec, dotProduct, TC.Regs.op1_apply]
      cases hg : (ℛ.lens a).get ω with
      | none => simp [TC.Lens.link, hg]
      | some d =>
        simp only [Option.isSome_some, if_true]
        rw [Finset.sum_eq_single ω]
        · simp [TC.Lens.link, hg, (ℛ.lawful a).set_get ω d hg, Matrix.one_apply]
        · intro ω' _ hne
          cases hg' : (ℛ.lens a).get ω' with
          | none => simp [TC.Lens.link, hg, hg']
          | some d' =>
            simp only [TC.Lens.link, hg, hg', Option.elim_some]
            by_cases hst : (ℛ.lens a).set ω d' = ω'
            · by_cases hd : d = d'
              · subst hd; exfalso; exact hne (((ℛ.lawful a).set_get ω d hg).symm.trans hst).symm
              · simp [hst, Matrix.one_apply, hd]
            · simp [hst]
        · intro hm; exact absurd (Finset.mem_univ ω) hm
    rw [hval]; split_ifs <;> simp [sq_nonneg]
  have hop2 : ‖ℛ.op2 .ref (.slotIn t) 1‖ ≤ 1 := by
    rw [ℛ.op2_one (by simp)]
    exact (Matrix.l2_opNorm_mul _ _).trans (by
      calc ‖ℛ.op1 .ref 1‖ * ‖ℛ.op1 (.slotIn t) 1‖ ≤ 1 * 1 :=
            mul_le_mul (hop1 .ref) (hop1 (.slotIn t)) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  change ‖transJ ℛ .ref (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β) * ℛ.op2 .ref (.slotIn t) 1‖ ≤ 8
  exact (Matrix.l2_opNorm_mul _ _).trans (by
    calc ‖transJ ℛ .ref (.slotIn t) (priorRegsB P des r t) (cs.lam / HP.β)‖ * ‖ℛ.op2 .ref (.slotIn t) 1‖
        ≤ 8 * 1 := mul_le_mul hJ hop2 (norm_nonneg _) (by norm_num)
      _ = 8 := mul_one 8)

set_option maxHeartbeats 800000 in
theorem norm_LtRef_le_150L {cs : TC.HighConsts}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (des : Design (TC.Dat k))
    (HP : TC.HighParams cs k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {M : CMatrix (TC.Dat k)} (hM : ‖M‖ ≤ 1) (t : Fin P.L) (r : SampleSeq P.L des) :
    ‖LtRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des HP.a M t r‖ ≤ 150 * (P.L : ℝ) := by
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le; omega
  have hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    calc HP.a * (P.L : ℝ) ≤ HP.a * (2 * HP.m : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hL) HP.a_pos.le
      _ = HP.a * (2 * (HP.b * 4 ^ k)) := by rw [HP.hm]
      _ = 2 * cs.lam * (2 : ℝ) ^ k := by
          rw [TC.HighParams.a, TC.HighParams.T₀, h4]
          field_simp [HP.b_pos.ne', show (2 : ℝ) ^ k ≠ 0 by positivity]
  have h1 := norm_LtCfg_le (X := PUnit) (R := LC.Ref k)
    (TC.Lens.empty (α := PUnit) (V := TC.Dat k)) (uvRefDataLens k)
    TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd des P.pattern HP.a
    HP.a_pos.le cs.lam_pos.le (by linarith) hbd hM t r
  have h2 : ‖LtRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des HP.a M t r‖ ≤
      letI := Classical.decEq (TC.Cfg PUnit (LC.Ref k) P.L (LC.Lab2 k ⊕ LC.Lab2 k))
      ‖LtCfg (X := PUnit) (R := LC.Ref k)
        (TC.Lens.empty (α := PUnit) (V := TC.Dat k)) (uvRefDataLens k)
        TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd des P.pattern HP.a M t r‖ := by
    classical
    rw [norm_le_iff_mulVec_normSq_uva _ (norm_nonneg _)]; intro v
    let v' : PUnit × (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) → ℂ := fun p => v p.2
    have hval : ∀ re,
        (LtRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des HP.a M t r *ᵥ v) re =
          (LtCfg (X := PUnit) (R := LC.Ref k)
            (TC.Lens.empty (α := PUnit) (V := TC.Dat k)) (uvRefDataLens k)
            TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd des P.pattern HP.a M t r *ᵥ v')
            ((), re) := fun re => by
      have heq : liftRE (In := Fin 2 × Fin D) (Out := Fin 2 × Fin D) P
            (LtRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des HP.a M t r) = _ := rfl
      have hop1 : ∀ (q : TC.Addr P.L), q ≠ .out → ∀ A,
          (1 : CMatrix PUnit) ⊗ₖ ((uvRefEnvRegs P.L k).op1 q A) =
            (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
              (TC.Lens.empty (α := PUnit) (V := TC.Dat k)) (uvRefDataLens k)
              TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd).op1 q A := fun q hq A => by
        ext ⟨_, r₁, e₁⟩ ⟨_, r₂, e₂⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, TC.Regs.op1_apply]
        cases q with
        | out => exact absurd rfl hq
        | ref => simp [uvRefEnvRegs, TC.Regs.refEnv, TC.Regs.cfg, TC.cfgLens, TC.refEnvLens, TC.Lens.snd, TC.Lens.fst, TC.Lens.link]
        | slotIn j => simp [uvRefEnvRegs, TC.Regs.refEnv, TC.Regs.cfg, TC.cfgLens, TC.refEnvLens, TC.Lens.snd, TC.Lens.pi, TC.slotInLens, TC.Lens.link]
        | slotOut j => simp [uvRefEnvRegs, TC.Regs.refEnv, TC.Regs.cfg, TC.cfgLens, TC.refEnvLens, TC.Lens.snd, TC.Lens.pi, TC.slotOutLens, TC.Lens.link]
      have hkr_sum : ∀ {ι : Type} {β : Type} [Fintype β] (s : Finset ι) (f : ι → CMatrix β),
          (1 : CMatrix PUnit) ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, (1 : CMatrix PUnit) ⊗ₖ f i := fun s f => by
        ext ⟨_, b₁⟩ ⟨_, b₂⟩; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
      have hkr_mul : ∀ {β : Type} [Fintype β] (A B : CMatrix β),
          (1 : CMatrix PUnit) ⊗ₖ (A * B) = ((1 : CMatrix PUnit) ⊗ₖ A) * ((1 : CMatrix PUnit) ⊗ₖ B) := fun A B => by
        ext ⟨_, b₁⟩ ⟨_, b₂⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.mul_apply,
          Fintype.sum_prod_type]
        simp [Fintype.sum_unique]
      have hkr : (1 : CMatrix PUnit) ⊗ₖ LtRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des HP.a M t r =
          LtCfg (X := PUnit) (R := LC.Ref k)
            (TC.Lens.empty (α := PUnit) (V := TC.Dat k)) (uvRefDataLens k)
            TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd des P.pattern HP.a M t r := by
        unfold LtRef LtCfg; dsimp only; rw [hkr_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hst : s ≠ t := ne_of_lt (Finset.mem_filter.mp hs).2.2.1
        rw [Matrix.kronecker_smul]
        congr 1
        rw [hkr_mul, hkr_mul, hkr_mul]
        congr 1; congr 1; congr 1
        · ext ⟨_, r₁, e₁⟩ ⟨_, r₂, e₂⟩
          simp only [Matrix.kroneckerMap_apply, envRegOpRE, slotSignOpCfg, envRegOp_apply, Matrix.one_apply,
            true_and, if_true, one_mul, Matrix.of_apply]
          by_cases hr : r₁ = r₂
          · subst hr; by_cases hup : Function.update e₁ s none = Function.update e₂ s none <;>
              simp only [hup, true_and, false_and, if_true, if_false, one_mul, zero_mul]
          · simp only [hr, false_and, if_false, zero_mul]
        · ext ⟨_, r₁, e₁⟩ ⟨_, r₂, e₂⟩
          simp only [Matrix.kroneckerMap_apply, envRegOpRE, ordPairOp, envRegOp_apply, Matrix.one_apply,
            true_and, if_true, one_mul, Matrix.of_apply]
          by_cases hr : r₁ = r₂
          · subst hr; by_cases hup : Function.update e₁ s none = Function.update e₂ s none <;>
              simp only [hup, true_and, false_and, if_true, if_false, one_mul, zero_mul]
          · simp only [hr, false_and, if_false, zero_mul]
        · exact hop1 (.slotIn s) (by simp) _
        · let ℛ_cfg : TC.Regs (TC.Cfg PUnit.{1} (LC.Ref k) P.L (LC.Lab2 k ⊕ LC.Lab2 k)) P.L k :=
            TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
              (TC.Lens.empty (α := PUnit.{1}) (V := TC.Dat k)) (uvRefDataLens k)
              TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd
          rw [EstSample_eq_pauli_sum (TC.Regs.refEnv (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd) des P.pattern HP.a hst r]
          convert (EstSample_eq_pauli_sum (ℛ := ℛ_cfg) (des := des) (pat := P.pattern) (a := HP.a) hst r).symm
          rw [Matrix.kronecker_smul, hkr_sum]
          exact congrArg ((4 ^ k : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun Q _ =>
            (hkr_mul _ _).trans (by
              change kroneckerMap _ 1 ((uvRefEnvRegs P.L k).op1 (.slotOut s) _) *
                  kroneckerMap _ 1 ((uvRefEnvRegs P.L k).op1 (.slotOut t) _) = _
              rw [hop1 (.slotOut s) (by simp), hop1 (.slotOut t) (by simp)]
              convert rfl))
      rw [← hkr]
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, v']
      conv_rhs => rw [Fintype.sum_prod_type]
      exact (Fintype.sum_unique (fun _ : PUnit => ∑ y, LtRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des HP.a M t r re y * v y)).symm
    simp_rw [hval]
    have hnorm := TC.norm_mulVec_le (LtCfg (X := PUnit) (R := LC.Ref k)
      (TC.Lens.empty (α := PUnit) (V := TC.Dat k)) (uvRefDataLens k)
      TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd des P.pattern HP.a M t r) v'
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hunit : (Finset.univ : Finset PUnit) = {PUnit.unit} := by ext x; cases x; simp
    have heq_l : ∑ re, ‖(LtCfg (X := PUnit) (R := LC.Ref k)
        (TC.Lens.empty (α := PUnit) (V := TC.Dat k)) (uvRefDataLens k)
        TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd des P.pattern HP.a M t r *ᵥ v') ((), re)‖ ^ 2 =
      ∑ p : PUnit × (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)), ‖(LtCfg (X := PUnit) (R := LC.Ref k)
        (TC.Lens.empty (α := PUnit) (V := TC.Dat k)) (uvRefDataLens k)
        TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd des P.pattern HP.a M t r *ᵥ v') p‖ ^ 2 := by
      rw [show (∑ p : PUnit × (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)), _) =
          ∑ u : PUnit, ∑ re, _ from Fintype.sum_prod_type _, hunit, Finset.sum_singleton]
    have heq_r : ∑ p : PUnit × (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)), ‖v' p‖ ^ 2 =
      ∑ re, ‖v re‖ ^ 2 := by
      rw [show (∑ p : PUnit × (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)), _) =
          ∑ u : PUnit, ∑ re, _ from Fintype.sum_prod_type _, hunit, Finset.sum_singleton]
    rw [heq_l, ← heq_r]
    simpa only [mul_pow, EuclideanSpace.norm_sq_eq] using hsq
  exact h2.trans h1

/-- The `h₀`-th component of `derivDVA_u`. -/
def derivDVA_u_h (S : TC.Sectors k D) (p : ℝ) (h₀ : Fin 2) (H : LC.PIdx k)
    (θ : LC.Theta2 k) : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ :=
  (((Complex.I * (LC.flowSign h₀ : ℂ)) •
      S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h₀ h₀ 1)
        (LC.gate2 θ.U h₀ * LC.pauli H * (LC.gate2 θ.U h₀)ᴴ)) ⊗ₖ
      (1 : CMatrix (LC.Lab2 k))) * LC.boxA2 S p 0 0 0 θ

/-- Extract member `h₀` of a unitary pair `P` as an element of `LC.U (LC.Bits k)`. -/
def pairAtU {k : ℕ} (P : LC.Pair (LC.Bits k)) (h₀ : Fin 2) : LC.U (LC.Bits k) :=
  if h₀ = 0 then P.1 else P.2

theorem coe_pairAtU {k : ℕ} (P : LC.Pair (LC.Bits k)) (h₀ : Fin 2) :
    ((pairAtU P h₀ : LC.U (LC.Bits k)) : CMatrix (TC.Dat k)) = LC.gate2 P h₀ := by
  fin_cases h₀ <;> rfl

theorem setThetaU_pairAtU {k : ℕ} (θ : LC.Theta2 k) (h₀ : Fin 2) :
    setThetaU θ h₀ (pairAtU θ.1.2 h₀) = θ := by
  rcases θ with ⟨⟨G, ⟨U0, U1⟩⟩, VW⟩
  fin_cases h₀ <;> rfl

set_option maxHeartbeats 3600000 in
theorem hasDerivAt_boxA2_setThetaU_pexp (S : TC.Sectors k D) (p : ℝ) (h₀ : Fin 2)
    (H : LC.PIdx k) (θ : LC.Theta2 k) (x : Fin D × LC.Lab2 k) (y : Fin D) :
    let uU (τ : ℝ) : LC.U (LC.Bits k) :=
      LC.pexpU (LC.pauli H) (LC.pauli_isHermitian H) (LC.pauli_mul_self H) τ
    HasDerivAt
      (fun τ : ℝ => LC.boxA2 S p 0 0 0 (setThetaU θ h₀ (pairAtU θ.1.2 h₀ * uU τ)) x y)
      ((LC.flowSign h₀ : ℂ) * derivDVA_u_h S p h₀ H θ x y) 0 := by
  intro uU
  let Γ : CMatrix (Fin D) :=
    (Complex.I • S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h₀ h₀ 1)
      (LC.gate2 θ.1.2 h₀ * LC.pauli H * (LC.gate2 θ.1.2 h₀)ᴴ))
  have hflow_sq : (LC.flowSign h₀ : ℂ) * (LC.flowSign h₀ : ℂ) = 1 := by
    fin_cases h₀ <;> simp [LC.flowSign]
  have hΓ_eq : (LC.flowSign h₀ : ℂ) * derivDVA_u_h S p h₀ H θ x y =
      ((Γ ⊗ₖ (1 : CMatrix (LC.Lab2 k))) * LC.boxA2 S p 0 0 0 θ) x y := by
    have hmat : (LC.flowSign h₀ : ℂ) • derivDVA_u_h S p h₀ H θ =
        (Γ ⊗ₖ (1 : CMatrix (LC.Lab2 k))) * LC.boxA2 S p 0 0 0 θ := by
      unfold derivDVA_u_h
      dsimp only [Γ]
      rw [← Matrix.smul_mul, Matrix.smul_kronecker, smul_smul, ← Matrix.smul_kronecker]
      congr 2; congr 1
      rw [mul_comm (LC.flowSign h₀ : ℂ), mul_assoc, hflow_sq, mul_one]
    simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hmat x) y
  rw [hΓ_eq]
  have hkron : ((Γ ⊗ₖ (1 : CMatrix (LC.Lab2 k))) * LC.boxA2 S p 0 0 0 θ) x y =
      ∑ b : LC.Lab2 k, LC.biasOp 0 0 0 x.2 b * (Γ * LC.branchA2 S p θ b) x.1 y := by
    have hsum : (Γ ⊗ₖ (1 : CMatrix (LC.Lab2 k))) * LC.boxA2 S p 0 0 0 θ =
        TC.EnvBox.iso (TC.EnvBox.ofFactor (fun b => Γ * LC.branchA2 S p θ b) (LC.biasOp 0 0 0)) := by
      ext ⟨d1, l1⟩ d2
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, mul_ite, mul_one, mul_zero,
        TC.EnvBox.iso_apply, TC.EnvBox.kraus_apply, TC.EnvBox.ofFactor,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, LC.boxA2, LC.boxA2Env,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
    rw [hsum, TC.EnvBox.iso_apply, TC.EnvBox.kraus_apply]
    simp only [TC.EnvBox.ofFactor, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hkron]
  have heq_f : (fun τ : ℝ => LC.boxA2 S p 0 0 0 (setThetaU θ h₀ (pairAtU θ.1.2 h₀ * uU τ)) x y) =
      fun τ : ℝ => ∑ b : LC.Lab2 k,
        LC.biasOp 0 0 0 x.2 b * LC.branchA2 S p (setThetaU θ h₀ (pairAtU θ.1.2 h₀ * uU τ)) b x.1 y := by
    funext τ
    change (LC.boxA2Env S p 0 0 0 (setThetaU θ h₀ (pairAtU θ.1.2 h₀ * uU τ))).iso (x.1, x.2) y = _
    rw [TC.EnvBox.iso_apply, TC.EnvBox.kraus_apply]
    simp only [LC.boxA2Env, TC.EnvBox.ofFactor, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [heq_f]
  refine HasDerivAt.fun_sum fun b _ => (HasDerivAt.const_mul _ ?_)
  have hcore_mul : ∀ (P₁ P₂ : Matrix TC.Path TC.Path ℂ) (C₁ C₂ : Matrix (Fin 2) (Fin 2) ℂ)
      (M₁ M₂ : CMatrix (TC.Dat k)),
      S.coreOp P₁ C₁ M₁ * S.coreOp P₂ C₂ M₂ = S.coreOp (P₁ * P₂) (C₁ * C₂) (M₁ * M₂) :=
    fun P₁ P₂ C₁ C₂ M₁ M₂ => by
      ext a b
      rw [Matrix.mul_apply]
      rcases S.lvl_or_unusedLvl a with ⟨pa, ha, da, rfl⟩ | ⟨ja, rfl⟩ <;>
      rcases S.lvl_or_unusedLvl b with ⟨pb, hb, db, rfl⟩ | ⟨jb, rfl⟩
      · simp only [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.mul_apply]
        have heq : ∑ c : Fin D, S.coreOp P₁ C₁ M₁ (S.lvl pa ha da) c * S.coreOp P₂ C₂ M₂ c (S.lvl pb hb db) =
            ∑ pc : TC.Path, ∑ hc : Fin 2, ∑ dc : TC.Dat k,
              (P₁ pa pc * C₁ ha hc * M₁ da dc) * (P₂ pc pb * C₂ hc hb * M₂ dc db) := by
          rw [← Finset.sum_subset (Finset.subset_univ
            (Finset.univ.image fun q : TC.Path × Fin 2 × TC.Dat k => S.lvl q.1 q.2.1 q.2.2))]
          · rw [Finset.sum_image (fun q₁ _ q₂ _ h => by
              have h' := S.lvl_inj.mp h
              exact Prod.ext h'.1 (Prod.ext h'.2.1 h'.2.2))]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun pc _ => ?_
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun hc _ => Finset.sum_congr rfl fun dc _ => by
              simp [TC.Sectors.coreOp_apply_lvl_lvl]; ring
          · intro c _ hnot
            rcases S.lvl_or_unusedLvl c with ⟨pc, hc, dc, rfl⟩ | ⟨jc, rfl⟩
            · exact absurd (Finset.mem_image.2 ⟨(pc, hc, dc), Finset.mem_univ _, rfl⟩) hnot
            · simp
        rw [heq]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun pc _ => Finset.sum_congr rfl fun hc _ =>
          Finset.sum_congr rfl fun dc _ => by ring
      · simp only [TC.Sectors.coreOp_apply_unusedLvl_right]
        exact Finset.sum_eq_zero fun c _ => by simp
      · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]
        exact Finset.sum_eq_zero fun c _ => by simp
      · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]
        exact Finset.sum_eq_zero fun c _ => by simp
  have hmul_core : ∀ (p₁ p₂ q₁ q₂ : TC.Path) (a₁ a₂ b₁ b₂ : Fin 2) (M₁ M₂ : CMatrix (TC.Dat k)),
      S.coreOp (Matrix.single p₁ p₂ 1) (Matrix.single a₁ a₂ 1) M₁ *
        S.coreOp (Matrix.single q₁ q₂ 1) (Matrix.single b₁ b₂ 1) M₂ =
      if p₂ = q₁ ∧ a₂ = b₁ then
        S.coreOp (Matrix.single p₁ q₂ 1) (Matrix.single a₁ b₂ 1) (M₁ * M₂)
      else 0 := fun p₁ p₂ q₁ q₂ a₁ a₂ b₁ b₂ M₁ M₂ => by
    rw [hcore_mul]
    by_cases h1 : p₂ = q₁ <;> by_cases h2 : a₂ = b₁
    · subst h1; subst h2; simp [Matrix.single_mul_single_same]
    · simp only [h1, h2, and_false, if_false, Matrix.single_mul_single_of_ne _ _ _ _ h2]
      ext a b; rcases S.lvl_or_unusedLvl a with ⟨pa, ha, da, rfl⟩ | ⟨ja, rfl⟩ <;>
        rcases S.lvl_or_unusedLvl b with ⟨pb, hb, db, rfl⟩ | ⟨jb, rfl⟩ <;>
        simp [TC.Sectors.coreOp_apply_lvl_lvl, TC.Sectors.coreOp_apply_unusedLvl_left,
          TC.Sectors.coreOp_apply_unusedLvl_right]
    · simp only [h1, h2, false_and, if_false, Matrix.single_mul_single_of_ne _ _ _ _ h1]
      ext a b; rcases S.lvl_or_unusedLvl a with ⟨pa, ha, da, rfl⟩ | ⟨ja, rfl⟩ <;>
        rcases S.lvl_or_unusedLvl b with ⟨pb, hb, db, rfl⟩ | ⟨jb, rfl⟩ <;>
        simp [TC.Sectors.coreOp_apply_lvl_lvl, TC.Sectors.coreOp_apply_unusedLvl_left,
          TC.Sectors.coreOp_apply_unusedLvl_right]
    · simp only [h1, h2, false_and, if_false, Matrix.single_mul_single_of_ne _ _ _ _ h1]
      ext a b; rcases S.lvl_or_unusedLvl a with ⟨pa, ha, da, rfl⟩ | ⟨ja, rfl⟩ <;>
        rcases S.lvl_or_unusedLvl b with ⟨pb, hb, db, rfl⟩ | ⟨jb, rfl⟩ <;>
        simp [TC.Sectors.coreOp_apply_lvl_lvl, TC.Sectors.coreOp_apply_unusedLvl_left,
          TC.Sectors.coreOp_apply_unusedLvl_right]
  cases b with
  | ord f u v =>
    have hRHS : (Γ * LC.branchA2 S p θ (.ord f u v)) x.1 y =
        LC.amp2 k * (∑ h : Fin 2, if h + f = h₀ then
          S.coreOp (Matrix.single .zero .one 1) (Matrix.single h₀ h 1)
            (Complex.I • (LC.gate2 θ.1.2 h₀ * LC.pauli H) * Matrix.single u v 1) x.1 y
          else 0) := by
      have hU_unit : (LC.gate2 θ.1.2 h₀)ᴴ * LC.gate2 θ.1.2 h₀ = 1 :=
        LC.conjTranspose_gate2_mul θ.1.2 h₀
      have hmat : Γ * LC.branchA2 S p θ (.ord f u v) =
          LC.amp2 k • ∑ h : Fin 2, if h + f = h₀ then
            S.coreOp (Matrix.single .zero .one 1) (Matrix.single h₀ h 1)
              (Complex.I • (LC.gate2 θ.1.2 h₀ * LC.pauli H) * Matrix.single u v 1)
            else 0 := by
        simp only [LC.branchA2, LC.flipWire, Pi.one_apply, Γ, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_add, Matrix.mul_sum]
        congr 1
        have hflip0 : (Real.sqrt (1 - p) : ℂ) • ∑ h : Fin 2, Complex.I •
            (S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h₀ h₀ 1)
                (LC.gate2 θ.1.2 h₀ * LC.pauli H * (LC.gate2 θ.1.2 h₀)ᴴ) *
              S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
                ((LC.gate2 θ.1.1 (h + f))ᴴ * Matrix.single v u 1 * 1)) = 0 := by
          refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun h _ => ?_)
          rw [hmul_core]; simp
        change (Real.sqrt (1 - p) : ℂ) • ∑ h : Fin 2, Complex.I •
            (S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h₀ h₀ 1)
                (LC.gate2 θ.1.2 h₀ * LC.pauli H * (LC.gate2 θ.1.2 h₀)ᴴ) *
              S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
                ((LC.gate2 θ.1.1 (h + f))ᴴ * Matrix.single v u 1 * 1)) + _ = _
        rw [hflip0, zero_add]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [hmul_core]
        by_cases hh : h + f = h₀
        · simp only [true_and, hh, if_true]
          have hsc : ∀ (c : ℂ) (P₁ : Matrix TC.Path TC.Path ℂ) (C₁ : Matrix (Fin 2) (Fin 2) ℂ) (M₁ : CMatrix (TC.Dat k)),
              c • S.coreOp P₁ C₁ M₁ = S.coreOp P₁ C₁ (c • M₁) := fun c P₁ C₁ M₁ => by
            ext a b; rcases S.lvl_or_unusedLvl a with ⟨pa, ha, da, rfl⟩ | ⟨ja, rfl⟩ <;>
              rcases S.lvl_or_unusedLvl b with ⟨pb, hb, db, rfl⟩ | ⟨jb, rfl⟩ <;>
              simp only [Matrix.smul_apply, smul_eq_mul, TC.Sectors.coreOp_apply_lvl_lvl,
                TC.Sectors.coreOp_apply_unusedLvl_left, TC.Sectors.coreOp_apply_unusedLvl_right, mul_zero]
            ring
          rw [← hsc]; congr 1
          simp only [Matrix.mul_one, Matrix.smul_mul, Matrix.mul_assoc]
          rw [show (LC.gate2 θ.1.2 h₀)ᴴ * (LC.gate2 θ.1.2 h₀ * Matrix.single u v 1) =
              ((LC.gate2 θ.1.2 h₀)ᴴ * LC.gate2 θ.1.2 h₀) * Matrix.single u v 1 by rw [Matrix.mul_assoc],
            hU_unit, Matrix.one_mul]
        · simp [hh, Ne.symm hh]
      have hent := congrFun (congrFun hmat x.1) y
      simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, smul_eq_mul, Fin.sum_univ_two] at hent ⊢
      simpa only [apply_ite (fun (A : CMatrix (Fin D)) => A x.1 y), Matrix.zero_apply] using hent
    rw [hRHS]
    simp only [LC.branchA2, LC.flipWire, Pi.one_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul]
    apply HasDerivAt.const_mul
    have h1 := hasDerivAt_const (0 : ℝ) ((Real.sqrt (1 - p) : ℂ) * ∑ h : Fin 2,
      S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
        ((LC.gate2 θ.1.1 (h + f))ᴴ * Matrix.single v u 1 * 1) x.1 y)
    rw [← zero_add (∑ h : Fin 2, _)]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun (h : Fin 2) _ => show
        HasDerivAt (fun τ : ℝ => S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
          (LC.gate2 (setThetaU θ h₀ (pairAtU θ.1.2 h₀ * uU τ)).1.2 (h + f) * Matrix.single u v 1 * 1) x.1 y)
          (if h + f = h₀ then S.coreOp (Matrix.single .zero .one 1) (Matrix.single h₀ h 1)
            (Complex.I • (LC.gate2 θ.1.2 h₀ * LC.pauli H) * Matrix.single u v 1) x.1 y else 0) 0 by
      by_cases hh : h + f = h₀
      · simp only [hh, if_true]
        rcases S.lvl_or_unusedLvl x.1 with ⟨px, hx, dx, hx_eq⟩ | ⟨jx, hx_eq⟩ <;>
        rcases S.lvl_or_unusedLvl y with ⟨py, hy, dy, hy_eq⟩ | ⟨jy, hy_eq⟩
        · rw [hx_eq, hy_eq]
          simp only [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, Matrix.mul_one]
          by_cases hcond : px = .zero ∧ py = .one ∧ hx = h₀ ∧ hy = h
          · rcases hcond with ⟨rfl, rfl, hx_eq', hy_eq'⟩
            rw [hx_eq', hy_eq']
            simp only [and_self, if_true, one_mul]
            have hgate : ∀ τ : ℝ, LC.gate2 (setThetaU θ h₀ (pairAtU θ.1.2 h₀ * uU τ)).1.2 h₀ =
                LC.gate2 θ.1.2 h₀ * LC.pexp (LC.pauli H) τ := fun τ => by
              fin_cases h₀ <;> simp [setThetaU, setPairAt, pairAtU, uU, LC.gate2, LC.coe_pexpU]
            have hgate_sum : ∀ τ : ℝ,
                ∑ x : TC.Dat k, (if u = x ∧ v = dy then
                  LC.gate2 (setThetaU θ h₀ (pairAtU θ.1.2 h₀ * uU τ)).1.2 h₀ dx x else 0) =
                  (LC.gate2 θ.1.2 h₀ * LC.pexp (LC.pauli H) τ) dx u * (if v = dy then (1 : ℂ) else 0) := fun τ => by
              rw [hgate τ, Finset.sum_eq_single u]
              · by_cases hvy : v = dy <;> simp [hvy]
              · intro x _ hx; simp [Ne.symm hx]
              · intro hm; exact absurd (Finset.mem_univ u) hm
            simp_rw [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero, hgate_sum]
            have hd : ∀ a : TC.Dat k,
                HasDerivAt (fun τ : ℝ => (LC.gate2 θ.1.2 h₀ * LC.pexp (LC.pauli H) τ) dx a)
                  ((Complex.I • (LC.gate2 θ.1.2 h₀ * LC.pauli H)) dx a) 0 := fun a => by
              simp_rw [Matrix.mul_apply]
              have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun m _ =>
                (LC.hasDerivAt_pexp_apply_zero (LC.pauli H) m a).const_mul (LC.gate2 θ.1.2 h₀ dx m)
              convert hsum using 1
              simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun m _ => by ring
            by_cases hvy : v = dy
            · subst hvy; simpa using hd u
            · simp [hvy]; exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
          · simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, if_true]
            have hf0 : (if px = .zero ∧ .one = py then (1 : ℂ) else 0) = 0 ∨
                (if hx = h₀ ∧ h = hy then (1 : ℂ) else 0) = 0 := by
              by_cases hp1 : px = .zero ∧ .one = py
              · right; by_cases hh1 : hx = h₀ ∧ h = hy
                · exact absurd ⟨hp1.1, hp1.2.symm, hh1.1, hh1.2.symm⟩ hcond
                · simp [hh1]
              · left; simp [hp1]
            rcases hf0 with h0 | h0
            · have h' : ¬ (TC.Path.zero = px ∧ TC.Path.one = py) := fun hp => by simp [hp.1, hp.2] at h0
              simp only [h', if_false, zero_mul, mul_zero]; exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
            · have h' : ¬ (h₀ = hx ∧ h = hy) := fun hh => by simp [hh.1, hh.2] at h0
              simp only [h', if_false, zero_mul, mul_zero]; exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
        · rw [hx_eq, hy_eq]; simp [TC.Sectors.coreOp_apply_unusedLvl_right, hasDerivAt_const]
        · rw [hx_eq, hy_eq]; simp [TC.Sectors.coreOp_apply_unusedLvl_left, hasDerivAt_const]
        · rw [hx_eq, hy_eq]; simp [TC.Sectors.coreOp_apply_unusedLvl_left, hasDerivAt_const]
      · simp only [hh, if_false]
        have hsame : ∀ τ : ℝ,
            LC.gate2 (setThetaU θ h₀ (pairAtU θ.1.2 h₀ * uU τ)).1.2 (h + f) =
              LC.gate2 θ.1.2 (h + f) := fun τ => by
          fin_cases h₀ <;> fin_cases h <;> fin_cases f <;> simp [setThetaU, setPairAt, LC.gate2] at hh ⊢
        simp_rw [hsame]; exact hasDerivAt_const 0 _
    convert h1.add hsum using 1
  | mark f u v =>
    have h0 : Γ * LC.branchA2 S p θ (.mark f u v) = 0 := by
      simp only [LC.branchA2, LC.flipWire, Pi.one_apply, Γ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum]
      refine smul_eq_zero_of_right _ (smul_eq_zero_of_right _ (Finset.sum_eq_zero fun h _ => ?_))
      rw [hmul_core]; simp
    rw [h0, Matrix.zero_apply]
    have hconst : ∀ τ : ℝ,
        LC.branchA2 S p (setThetaU θ h₀ (pairAtU θ.1.2 h₀ * uU τ)) (.mark f u v) x.1 y =
          LC.branchA2 S p θ (.mark f u v) x.1 y := fun _ => rfl
    simp_rw [hconst]; exact hasDerivAt_const (0 : ℝ) _
  | bot =>
    have hbot_eq : S.pathProj .bot = S.coreOp (Matrix.single .bot .bot 1) 1 1 := by
      ext a b
      rcases S.lvl_or_unusedLvl a with ⟨pa, ha, da, rfl⟩ | ⟨ja, rfl⟩ <;>
      rcases S.lvl_or_unusedLvl b with ⟨pb, hb, db, rfl⟩ | ⟨jb, rfl⟩
      · simp only [TC.Sectors.pathProj_apply, TC.Sectors.coreOp_apply_lvl_lvl,
          Matrix.single_apply, Matrix.one_apply, S.lvl_inj]
        by_cases hpa : pa = .bot <;> by_cases hpb : pb = .bot <;>
          by_cases hpab : pa = pb <;> by_cases hh : ha = hb <;> by_cases hd : da = db <;>
          simp [hpa, hpb, hpab, hh, hd, eq_comm]
      · simp [TC.Sectors.pathProj_apply, TC.Sectors.coreOp_apply_unusedLvl_right]
      · simp [TC.Sectors.pathProj_apply, TC.Sectors.coreOp_apply_unusedLvl_left]
      · simp [TC.Sectors.pathProj_apply, TC.Sectors.coreOp_apply_unusedLvl_left]
    have h0 : Γ * LC.branchA2 S p θ .bot = 0 := by
      simp only [LC.branchA2, Γ, Matrix.smul_mul]
      rw [hbot_eq, hcore_mul, Matrix.single_mul_single_of_ne _ _ _ _ (by decide : TC.Path.zero ≠ .bot)]
      refine smul_eq_zero_of_right _ ?_
      ext a b; rcases S.lvl_or_unusedLvl a with ⟨pa, ha, da, rfl⟩ | ⟨ja, rfl⟩ <;>
        rcases S.lvl_or_unusedLvl b with ⟨pb, hb, db, rfl⟩ | ⟨jb, rfl⟩ <;>
        simp [TC.Sectors.coreOp_apply_lvl_lvl, TC.Sectors.coreOp_apply_unusedLvl_left,
          TC.Sectors.coreOp_apply_unusedLvl_right]
    rw [h0, Matrix.zero_apply]
    exact hasDerivAt_const (0 : ℝ) _
  | unused =>
    have h0 : Γ * LC.branchA2 S p θ .unused = 0 := by
      ext a b
      simp only [LC.branchA2, Γ, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun d _ => ?_
      rcases S.lvl_or_unusedLvl d with ⟨pd, hd, dd, rfl⟩ | ⟨jd, rfl⟩
      · simp [TC.Sectors.unusedProj_apply]
      · simp [TC.Sectors.coreOp_apply_unusedLvl_right]
    rw [h0, Matrix.zero_apply]
    exact hasDerivAt_const (0 : ℝ) _

/-- `t`-step protocol derivative along `U_{h₀} ↦ U_{h₀} pexp H τ`. -/
def prefDerivU (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (p : ℝ) (h₀ : Fin 2) (H : LC.PIdx k) (θ : LC.Theta2 k)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    ℕ → LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ
  | 0 => 0
  | n + 1 =>
      if hn : n < P.L then
        LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ⟨n, hn⟩ *ᵥ
          (LC.slotOp P (LC.Ref k) (derivDVA_u_h S p h₀ H θ) 0 ⟨n, hn⟩ *ᵥ
              LC.history P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) ψ n +
            LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) ⟨n, hn⟩ *ᵥ
              prefDerivU P S p h₀ H θ ψ n)
      else prefDerivU P S p h₀ H θ ψ n

theorem prefDerivU_eq_sum (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) (h₀ : Fin 2) (H : LC.PIdx k) (θ : LC.Theta2 k)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ prefDerivU P S p h₀ H θ ψ P.L =
      ∑ i : Fin P.L,
        LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
          (LC.insAt P i (LC.slotOp P (LC.Ref k) (derivDVA_u_h S p h₀ H θ) 0 i)) ψ := by
  let slots : Fin P.L → CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
    LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
  let dslots (i : Fin P.L) : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
    LC.slotOp P (LC.Ref k) (derivDVA_u_h S p h₀ H θ) 0 i
  let mid := LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)
  have hstep : ∀ t : ℕ, t ≤ P.L →
      prefDerivU P S p h₀ H θ ψ t =
        ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => i.1 < t),
          LC.historyWith P (LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
            (LC.insAt P i (dslots i))) ψ t := by
    intro t
    induction t with
    | zero =>
      intro _; simp [prefDerivU]
    | succ t ih =>
      intro htl
      have ht : t < P.L := htl
      have hfil : Finset.univ.filter (fun i : Fin P.L => i.1 < t + 1) =
          insert ⟨t, ht⟩ (Finset.univ.filter (fun i : Fin P.L => i.1 < t)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨t, ht⟩ : Fin P.L) ∉ Finset.univ.filter (fun i : Fin P.L => i.1 < t) := by
        simp
      rw [prefDerivU, dif_pos ht, ih ht.le, hfil, Finset.sum_insert hnot]
      have hsame_before : ∀ (i : Fin P.L), t ≤ i.1 →
          LC.historyWith P (LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
            (LC.insAt P i (dslots i))) ψ t =
          LC.history P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) ψ t := by
        intro i hi
        clear ih hfil hnot
        have haux : ∀ s : ℕ, s ≤ t →
            LC.historyWith P (LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
              (LC.insAt P i (dslots i))) ψ s =
            LC.history P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) ψ s := fun s => by
          induction s with
          | zero => intro _; rfl
          | succ s ihs =>
            intro hs
            have hsl : s < P.L := by omega
            have hne : (⟨s, hsl⟩ : Fin P.L) ≠ i := fun h => by
              have : s = i.1 := congrArg Fin.val h; omega
            rw [LC.historyWith_succ P _ _ hsl, LC.history, LC.historyWith_succ P _ _ hsl,
              show LC.historyWith P (LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)) ψ s =
                LC.history P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) ψ s from rfl,
              ihs (by omega)]
            simp [LC.insOps, LC.insAt, hne]
        exact haux t le_rfl
      rw [LC.historyWith_succ P _ _ ht,
        show LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
            (LC.insAt P ⟨t, ht⟩ (dslots ⟨t, ht⟩)) ⟨t, ht⟩ = dslots ⟨t, ht⟩ by
          simp [LC.insOps, LC.insAt],
        hsame_before ⟨t, ht⟩ le_rfl,
        Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : (⟨t, ht⟩ : Fin P.L) ≠ i := fun h => by
        have := (Finset.mem_filter.mp hi).2; have : t = i.1 := congrArg Fin.val h; omega
      rw [LC.historyWith_succ P _ _ ht]
      simp [LC.insOps, LC.insAt, hne]
  rw [hstep P.L le_rfl, Matrix.mulVec_sum]
  have huniv : Finset.univ.filter (fun i : Fin P.L => i.1 < P.L) = Finset.univ := by
    ext i; simp [i.2]
  rw [huniv]
  exact Finset.sum_congr rfl fun i _ => rfl

/-- Exact derivative of the `P.L`-step protocol history along `U_{h₀} ↦ U_{h₀} pexp H τ`
matches `supplyHistDeriv L (LC.pauli H) (pairAtU θ.1.2 h₀)`. -/
theorem supplyHistDeriv_eq_deriv_U (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) (h₀ : Fin 2) (H : LC.PIdx k) (θ : LC.Theta2 k)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) {m : ℕ}
    (L : (c_cnt : Fin (m + 1)) →
      Matrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))
        (QIT.TensorPower (TC.Dat k × TC.Dat k) c_cnt) ℂ)
    (hL : ∀ U : LC.U (LC.Bits k),
      supplyHist L (U : CMatrix (TC.Dat k)) =
        LC.history P (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U)) (LC.boxB2 S θ) ψ P.L) :
    supplyHistDeriv L (LC.pauli H) (pairAtU θ.1.2 h₀) =
      (LC.flowSign h₀ : ℂ) • prefDerivU P S p h₀ H θ ψ P.L := by
  let slots : Fin P.L → CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
    LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
  let dslots (i : Fin P.L) : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
    LC.slotOp P (LC.Ref k) (derivDVA_u_h S p h₀ H θ) 0 i
  let pref := prefDerivU P S p h₀ H θ ψ
  let uU (τ : ℝ) : LC.U (LC.Bits k) :=
    LC.pexpU (LC.pauli H) (LC.pauli_isHermitian H) (LC.pauli_mul_self H) τ
  have hslot_d : ∀ (i : Fin P.L) (ω' ω),
      HasDerivAt
        (fun τ : ℝ =>
          LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ (pairAtU θ.1.2 h₀ * uU τ)))
            (LC.boxB2 S θ) i ω' ω)
        ((LC.flowSign h₀ : ℂ) * dslots i ω' ω) 0 := fun i ω' ω => by
    simp only [LC.slotOp_apply, dslots]
    split_ifs
    · cases ω'.2.2 i with
      | none => simp [hasDerivAt_const]
      | some l => cases l with
        | inl a =>
          by_cases hi : P.pattern i = false
          · simpa [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hi, TC.krausOf_apply] using
              hasDerivAt_boxA2_setThetaU_pexp S p h₀ H θ (ω'.1.1, a) ω.1.1
          · simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hi]; exact hasDerivAt_const 0 _
        | inr b =>
          cases hi : P.pattern i <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hi] <;>
            exact hasDerivAt_const 0 _
    · simp [hasDerivAt_const]
  have hslot_0 : ∀ (i : Fin P.L),
      LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ (pairAtU θ.1.2 h₀ * uU 0)))
        (LC.boxB2 S θ) i = slots i := fun i => by
    have h1 : pairAtU θ.1.2 h₀ * uU 0 = pairAtU θ.1.2 h₀ := by
      apply Subtype.ext; simp [uU, LC.coe_pexpU, LC.pexp_zero]
    rw [h1, setThetaU_pairAtU]
  have hhist_d : ∀ (n : ℕ) (ω),
      HasDerivAt
        (fun τ : ℝ =>
          LC.history P (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ (pairAtU θ.1.2 h₀ * uU τ)))
            (LC.boxB2 S θ) ψ n ω)
        ((LC.flowSign h₀ : ℂ) * pref n ω) 0 := by
    intro n; induction n with
    | zero =>
      intro ω; simp only [LC.history, LC.historyWith_zero, pref, prefDerivU, Pi.zero_apply, mul_zero]
      exact hasDerivAt_const 0 _
    | succ n ih =>
      intro ω
      by_cases hn : n < P.L
      · simp only [LC.history, LC.historyWith_succ P _ _ hn, pref, prefDerivU, dif_pos hn,
          Matrix.mulVec, dotProduct]
        have hstep_d : ∀ ω',
            HasDerivAt
              (fun τ : ℝ =>
                (LC.slotOp P (LC.Ref k)
                    (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ (pairAtU θ.1.2 h₀ * uU τ)))
                    (LC.boxB2 S θ) ⟨n, hn⟩ *ᵥ
                  LC.history P (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ (pairAtU θ.1.2 h₀ * uU τ)))
                    (LC.boxB2 S θ) ψ n) ω')
              ((LC.flowSign h₀ : ℂ) *
                ((dslots ⟨n, hn⟩ *ᵥ LC.history P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) ψ n) ω' +
                  (slots ⟨n, hn⟩ *ᵥ pref n) ω')) 0 := fun ω' => by
          simp only [Matrix.mulVec, dotProduct]
          have h := HasDerivAt.fun_sum (u := Finset.univ) fun ω'' _ => (hslot_d ⟨n, hn⟩ ω' ω'').mul (ih ω'')
          convert h using 1
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ω'' _ => ?_
          have h0_s := congrFun (congrFun (hslot_0 ⟨n, hn⟩) ω') ω''
          have h0_h : LC.history P
              (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ (pairAtU θ.1.2 h₀ * uU 0)))
              (LC.boxB2 S θ) ψ n ω'' =
              LC.history P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) ψ n ω'' := by
            have h1 : pairAtU θ.1.2 h₀ * uU 0 = pairAtU θ.1.2 h₀ := by
              apply Subtype.ext; simp [uU, LC.coe_pexpU, LC.pexp_zero]
            rw [h1, setThetaU_pairAtU]
          rw [h0_s, h0_h]; ring
        have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun ω' _ => (hstep_d ω').const_mul
          (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ⟨n, hn⟩ ω ω')
        convert hsum using 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω' _ => by simp only [dslots, slots, pref, LC.history, Pi.add_apply]; ring
      · simp only [LC.history, LC.historyWith_succ_of_le P _ _ (not_lt.mp hn), pref, prefDerivU,
          dif_neg hn]
        exact ih ω
  funext ω
  have h1 := hasDerivAt_supplyHist L (LC.pauli H) (pairAtU θ.1.2 h₀ : CMatrix (TC.Dat k))
    (fun τ => (uU τ : CMatrix (TC.Dat k)))
    (by simp [uU, LC.coe_pexpU, LC.pexp_zero])
    (fun i j => by simpa [uU, LC.coe_pexpU] using LC.hasDerivAt_pexp_apply_zero (LC.pauli H) i j) ω
  have hfn : (fun τ : ℝ => supplyHist L ((pairAtU θ.1.2 h₀ : CMatrix (TC.Dat k)) * (uU τ : CMatrix (TC.Dat k))) ω) =
      fun τ : ℝ => LC.history P (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ (pairAtU θ.1.2 h₀ * uU τ)))
        (LC.boxB2 S θ) ψ P.L ω :=
    funext fun τ => congrFun (hL (pairAtU θ.1.2 h₀ * uU τ)) ω
  rw [hfn] at h1
  exact h1.unique (hhist_d P.L ω)

theorem derivDvU_h_side (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) (h₀ : Fin 2) (H : LC.PIdx k) (θ : LC.Theta2 k)
    (j : Fin P.L) (ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))
    (hne : (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
      prefDerivU P S p h₀ H θ (LC.basisInput S true) P.L) ω ≠ 0) :
    match ω.2.2 j with
    | none => True
    | some (Sum.inl _) => P.pattern j = false
    | some (Sum.inr _) => P.pattern j = true := by
  rw [prefDerivU_eq_sum] at hne
  rw [Finset.sum_apply] at hne
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hrun_side : ∀ (t : ℕ) (ω' : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)),
      LC.runHist P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
        (LC.insAt P i (LC.slotOp P (LC.Ref k) (derivDVA_u_h S p h₀ H θ) 0 i))
        (LC.basisInput S true) t ω' ≠ 0 →
      match ω'.2.2 j with
      | none => True
      | some (Sum.inl _) => P.pattern j = false
      | some (Sum.inr _) => P.pattern j = true := by
    intro t; induction t with
    | zero =>
      intro ω' hω'; simp [LC.runHist, LC.historyWith_zero, LC.initVec] at hω'
      rw [hω'.1]; simp [TC.Env.blank]
    | succ t ih =>
      intro ω' hω'
      by_cases ht : t < P.L
      · simp only [LC.runHist] at hω'; rw [LC.historyWith_succ P _ _ ht] at hω'
        obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hω')
        have hm : LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩ ω' ω₁ ≠ 0 := left_ne_zero_of_mul h1
        have hκm : ω'.2.2 = ω₁.2.2 := by
          simp only [LC.midOp, Matrix.kroneckerMap_apply] at hm
          have h2 : (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) ω'.2 ω₁.2 ≠ 0 := right_ne_zero_of_mul hm
          exact congrArg Prod.snd (by by_contra hne'; exact h2 (Matrix.one_apply_ne hne'))
        obtain ⟨ω₂, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h1)
        have hs := left_ne_zero_of_mul h2
        have hih := ih ω₂ (right_ne_zero_of_mul h2)
        rw [hκm]
        have hslot_side : ∀ (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ),
            LC.slotOp P (LC.Ref k) VA VB ⟨t, ht⟩ ω₁ ω₂ ≠ 0 →
            match ω₁.2.2 j with
            | none => True
            | some (Sum.inl _) => P.pattern j = false
            | some (Sum.inr _) => P.pattern j = true := fun VA VB hs' => by
          rw [LC.slotOp_apply] at hs'; split_ifs at hs' with hsc
          · by_cases hj : j = ⟨t, ht⟩
            · subst hj; cases hl : ω₁.2.2 ⟨t, ht⟩ with
              | none => simp [hl] at hs'
              | some l => cases l with
                | inl a => cases hp' : P.pattern ⟨t, ht⟩ <;> simp [hl, TC.Protocol.slotKraus, hp'] at hs' ⊢
                | inr b => cases hp' : P.pattern ⟨t, ht⟩ <;> simp [hl, TC.Protocol.slotKraus, hp'] at hs' ⊢
            · have heq : ω₁.2.2 j = ω₂.2.2 j := by simpa [hj] using congrFun hsc.2.2 j
              rw [heq]; exact hih
          · simp at hs'
        by_cases hti : (⟨t, ht⟩ : Fin P.L) = i
        · subst hti; simp only [LC.insOps, LC.insAt, if_true] at hs; exact hslot_side _ _ hs
        · simp only [LC.insOps, LC.insAt, if_neg hti] at hs; exact hslot_side _ _ hs
      · simp only [LC.runHist] at hω'; rw [LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)] at hω'; exact ih ω' hω'
  rw [LC.runWith_def] at hi
  obtain ⟨ω', _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hi)
  have hp : LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ω ω' ≠ 0 := left_ne_zero_of_mul h1
  have hκ : ω.2.2 = ω'.2.2 := by
    simp only [LC.postOp, Matrix.kroneckerMap_apply] at hp
    have h2 : (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) ω.2 ω'.2 ≠ 0 := right_ne_zero_of_mul hp
    exact congrArg Prod.snd (by by_contra hne'; exact h2 (Matrix.one_apply_ne hne'))
  rw [hκ]; exact hrun_side P.L ω' (right_ne_zero_of_mul h1)

/-- Embed a matrix on `LC.Ref k × Env` into `(LC.Ref k × SupRem k m) × Env` acting as identity on
`SupRem k m`. -/
def matSup {m : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) :
    CMatrix ((LC.Ref k × SupRem k m) × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  Matrix.of fun p q => if p.1.2 = q.1.2 then M (p.1.1, p.2) (q.1.1, q.2) else 0

theorem liftRE_matSup {m : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) :
    liftRE P (matSup (m := m) P M) = supA_liftSupRE (m := m) P M := by
  ext ⟨x₁, ⟨r₁, s₁⟩, e₁⟩ ⟨x₂, ⟨r₂, s₂⟩, e₂⟩
  simp only [liftRE, matSup, supA_liftSupRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  by_cases hx : x₁ = x₂ <;> by_cases hs : s₁ = s₂ <;> simp [hx, hs]

theorem liftRunRE_matSup {m : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) :
    liftRunRE P (matSup (m := m) P M) = supA_liftSupRE (m := m) P M := by
  ext ⟨x₁, ⟨r₁, s₁⟩, e₁⟩ ⟨x₂, ⟨r₂, s₂⟩, e₂⟩
  simp only [liftRunRE, matSup, supA_liftSupRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  by_cases hx : x₁ = x₂ <;> by_cases hs : s₁ = s₂ <;> simp [hx, hs]

theorem suppLERE_matSup {m : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {t : ℕ} {M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))}
    (hM : SuppLERE t M) : SuppLERE t (matSup (m := m) P M) := by
  intro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ e₁ e₂
  simp only [matSup, Matrix.of_apply]
  by_cases hs : s₁ = s₂
  · subst hs; simp only [if_true]; exact hM r₁ r₂ e₁ e₂
  · simp [hs]

set_option maxHeartbeats 800000 in
theorem commute_supA_liftSupRE_slotOp_of_lt {m : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k) {t j : Fin P.L} (htj : t.1 < j.1)
    {M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))}
    (hM : SuppLERE t.1 M) :
    Commute (supA_liftSupRE (m := m) P M) (supA_slots P S p h₀ θ m j) := by
  show _ * _ = _ * _
  ext ⟨x₁, ⟨r₁, s₁⟩, e₁⟩ ⟨x₂, ⟨r₂, s₂⟩, e₂⟩
  have hL : (supA_liftSupRE (m := m) (X := Fin D × P.Mem) P M *
        supA_slots P S p h₀ θ m j)
        (x₁, (r₁, s₁), e₁) (x₂, (r₂, s₂), e₂) =
      ∑ r' : LC.Ref k, ∑ e' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        M (r₁, e₁) (r', e') * supA_slots P S p h₀ θ m j (x₁, (r', s₁), e') (x₂, (r₂, s₂), e₂) := by
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image fun q : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => (x₁, (q.1, s₁), q.2)))]
    · rw [Finset.sum_image (fun a _ b _ h => Prod.ext (congrArg (fun z => z.2.1.1) h) (congrArg (fun z => z.2.2) h)),
        Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun e' _ => by simp [supA_liftSupRE]
    · intro ⟨x', ⟨r', s'⟩, e'⟩ _ hnot
      have hne : ¬ (x₁ = x' ∧ s₁ = s') := fun ⟨a, b⟩ => hnot (Finset.mem_image.2
        ⟨(r', e'), Finset.mem_univ _, by subst a b; rfl⟩)
      simp [supA_liftSupRE, hne]
  have hR : (supA_slots P S p h₀ θ m j *
        supA_liftSupRE (m := m) (X := Fin D × P.Mem) P M)
        (x₁, (r₁, s₁), e₁) (x₂, (r₂, s₂), e₂) =
      ∑ r' : LC.Ref k, ∑ e' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        supA_slots P S p h₀ θ m j (x₁, (r₁, s₁), e₁) (x₂, (r', s₂), e') * M (r', e') (r₂, e₂) := by
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image fun q : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => (x₂, (q.1, s₂), q.2)))]
    · rw [Finset.sum_image (fun a _ b _ h => Prod.ext (congrArg (fun z => z.2.1.1) h) (congrArg (fun z => z.2.2) h)),
        Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun e' _ => by simp [supA_liftSupRE]
    · intro ⟨x', ⟨r', s'⟩, e'⟩ _ hnot
      have hne : ¬ (x' = x₂ ∧ s' = s₂) := fun ⟨a, b⟩ => hnot (Finset.mem_image.2
        ⟨(r', e'), Finset.mem_univ _, by subst a b; rfl⟩)
      simp [supA_liftSupRE, hne]
  rw [hL, hR]
  have hslot_ref : ∀ (r' : LC.Ref k) (ea eb : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
      r' ≠ r₂ → supA_slots P S p h₀ θ m j (x₁, (r', s₁), ea) (x₂, (r₂, s₂), eb) = 0 := fun r' ea eb hne => by
    simp [supA_slots, supSlotMatrix, hne]
  have hslot_ref' : ∀ (r' : LC.Ref k) (ea eb : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
      r' ≠ r₁ → supA_slots P S p h₀ θ m j (x₁, (r₁, s₁), ea) (x₂, (r', s₂), eb) = 0 := fun r' ea eb hne => by
    simp [supA_slots, supSlotMatrix, Ne.symm hne]
  have hslot_eq_r : ∀ (x₁' x₂' : Fin D × P.Mem) (r₁' r₂' : LC.Ref k) (s₁' s₂' : SupRem k m)
      (ea eb : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
      supA_slots P S p h₀ θ m j (x₁', (r₁', s₁'), ea) (x₂', (r₂', s₂'), eb) =
        if r₁' = r₂' ∧ x₁'.2 = x₂'.2 ∧ eb j = none ∧
            Function.update ea j none = Function.update eb j none then
          supA_slots P S p h₀ θ m j
            (x₁', (r₁', s₁'), Function.update (fun _ => none) j (ea j))
            (x₂', (r₁', s₂'), Function.update (fun _ => none) j none)
        else 0 := fun x₁' x₂' r₁' r₂' s₁' s₂' ea eb => by
    simp only [supA_slots, supSlotMatrix, Matrix.of_apply, Function.update_idem, Function.update_self]
    by_cases hc : r₁' = r₂' ∧ x₁'.2 = x₂'.2 ∧ eb j = none ∧
        Function.update ea j none = Function.update eb j none
    · rcases hc with ⟨rfl, hx, hb, hu⟩
      rw [if_pos ⟨hx, rfl, hb, hu⟩]
      have hupd1 : Function.update ea j none = eb := by
        rw [hu]
        funext q
        by_cases hq : q = j
        · subst hq; simp [hb]
        · simp [hq]
      by_cases h1 : x₁'.2 = x₂'.2 ∧ Function.update ea j none = eb
      · simp only [LC.slotOp_apply, hx, hupd1, hb, and_self, if_true, not_true_eq_false, if_false]
        cases P.pattern j <;> simp [hb]
      · exact absurd ⟨hx, hupd1⟩ h1
    · rw [if_neg hc]
      by_cases h' : x₁'.2 = x₂'.2 ∧ r₁' = r₂' ∧ eb j = none ∧
          Function.update ea j none = Function.update eb j none
      · exact absurd ⟨h'.2.1, h'.1, h'.2.2.1, h'.2.2.2⟩ hc
      · rw [if_neg h']
  have hslot_val : ∀ (a b : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k)),
      supA_slots P S p h₀ θ m j a b ≠ 0 →
        a.1.2 = b.1.2 ∧ a.2.1.1 = b.2.1.1 ∧ b.2.2 j = none ∧
          Function.update a.2.2 j none = Function.update b.2.2 j none := fun a b hne => by
    by_contra hnot; simp only [supA_slots, supSlotMatrix, Matrix.of_apply, if_neg hnot] at hne; exact hne rfl
  rw [Finset.sum_eq_single r₂, Finset.sum_eq_single r₁]
  · have hL' : ∑ e' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          M (r₁, e₁) (r₂, e') * supA_slots P S p h₀ θ m j (x₁, (r₂, s₁), e') (x₂, (r₂, s₂), e₂) =
        if e₂ j = none ∧ x₁.2 = x₂.2 then
          M (r₁, e₁) (r₂, Function.update e₂ j (e₁ j)) *
            supA_slots P S p h₀ θ m j
              (x₁, (r₂, s₁), Function.update (fun _ => none) j (e₁ j))
              (x₂, (r₂, s₂), Function.update (fun _ => none) j none)
        else 0 := by
      by_cases hc : e₂ j = none ∧ x₁.2 = x₂.2
      · rw [if_pos hc, Finset.sum_eq_single (Function.update e₂ j (e₁ j))]
        · congr 1; rw [hslot_eq_r]; simp [hc.1, hc.2, Function.update_idem]
        · intro e' _ he'
          by_cases hs : supA_slots P S p h₀ θ m j (x₁, (r₂, s₁), e') (x₂, (r₂, s₂), e₂) = 0
          · rw [hs, mul_zero]
          · obtain ⟨_, _, _, hup⟩ := hslot_val _ _ hs
            have hnot : ¬ ∀ q : Fin P.L, t.1 + 1 ≤ q.1 → e₁ q = e' q := fun hall => by
              apply he'; funext q; by_cases hq : q = j
              · subst hq; simpa using (hall q (by omega)).symm
              · simpa [hq] using congrFun hup q
            rw [hM r₁ r₂ e₁ e', if_neg hnot, zero_mul]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      · rw [if_neg hc]; refine Finset.sum_eq_zero fun e' _ => ?_
        by_cases hs : supA_slots P S p h₀ θ m j (x₁, (r₂, s₁), e') (x₂, (r₂, s₂), e₂) = 0
        · rw [hs, mul_zero]
        · obtain ⟨hx, _, hb, _⟩ := hslot_val _ _ hs; exact absurd ⟨hb, hx⟩ hc
    have hR' : ∑ e' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          supA_slots P S p h₀ θ m j (x₁, (r₁, s₁), e₁) (x₂, (r₁, s₂), e') * M (r₁, e') (r₂, e₂) =
        if e₂ j = none ∧ x₁.2 = x₂.2 then
          supA_slots P S p h₀ θ m j
            (x₁, (r₁, s₁), Function.update (fun _ => none) j (e₁ j))
            (x₂, (r₁, s₂), Function.update (fun _ => none) j none) *
          M (r₁, Function.update e₁ j (e₂ j)) (r₂, e₂)
        else 0 := by
      by_cases hc : e₂ j = none ∧ x₁.2 = x₂.2
      · rw [if_pos hc, Finset.sum_eq_single (Function.update e₁ j none)]
        · congr 1
          · rw [hslot_eq_r]; simp [hc.2, Function.update_idem]
          · rw [hc.1]
        · intro e' _ he'
          by_cases hs : supA_slots P S p h₀ θ m j (x₁, (r₁, s₁), e₁) (x₂, (r₁, s₂), e') = 0
          · rw [hs, zero_mul]
          · obtain ⟨_, _, hb, hup⟩ := hslot_val _ _ hs
            have heq : e' = Function.update e₁ j none := by
              funext q
              by_cases hq : q = j
              · subst hq; rw [Function.update_self]; exact hb
              · have := congrFun hup q; simp [hq] at this; simp [hq, this.symm]
            exact absurd heq he'
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      · rw [if_neg hc]; refine Finset.sum_eq_zero fun e' _ => ?_
        by_cases hs : supA_slots P S p h₀ θ m j (x₁, (r₁, s₁), e₁) (x₂, (r₁, s₂), e') = 0
        · rw [hs, zero_mul]
        · obtain ⟨hx, _, hb, _⟩ := hslot_val _ _ hs
          by_cases hmz : M (r₁, e') (r₂, e₂) = 0
          · rw [hmz, mul_zero]
          · have hgt : ∀ q : Fin P.L, t.1 + 1 ≤ q.1 → e' q = e₂ q := by
              by_contra hnot; rw [hM r₁ r₂ e' e₂, if_neg hnot] at hmz; exact hmz rfl
            exact absurd ⟨(hgt j (by omega)).symm.trans hb, hx⟩ hc
    rw [hL', hR']
    by_cases hc : e₂ j = none ∧ x₁.2 = x₂.2
    · rw [if_pos hc, if_pos hc, mul_comm]; congr 1
      · simp only [supA_slots, supSlotMatrix, Matrix.of_apply, hc.2, true_and,
          Function.update_self, Function.update_idem, and_self, if_true]
        split_ifs <;> simp [LC.slotOp_apply, hc.2]
      · rw [hM r₁ r₂ e₁ (Function.update e₂ j (e₁ j)), hM r₁ r₂ (Function.update e₁ j (e₂ j)) e₂]
        have hiff : (∀ q : Fin P.L, t.1 + 1 ≤ q.1 → e₁ q = Function.update e₂ j (e₁ j) q) ↔
            (∀ q : Fin P.L, t.1 + 1 ≤ q.1 → Function.update e₁ j (e₂ j) q = e₂ q) :=
          forall_congr' fun q => imp_congr_right fun _ => by
            by_cases hq : q = j
            · subst hq; simp
            · simp [hq]
        rw [if_congr hiff rfl rfl]; split_ifs
        · congr 1
          · exact Prod.ext rfl (funext fun q => by
              by_cases hq : q.1 < t.1 + 1
              · simp [hq, show q ≠ j from fun h => by subst h; omega]
              · simp [hq])
          · exact Prod.ext rfl (funext fun q => by
              by_cases hq : q.1 < t.1 + 1
              · simp [hq, show q ≠ j from fun h => by subst h; omega]
              · simp [hq])
        · rfl
    · rw [if_neg hc, if_neg hc]
  · intro r' _ hr'; exact Finset.sum_eq_zero fun e' _ => by rw [hslot_ref' r' _ _ hr', zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro r' _ hr'; exact Finset.sum_eq_zero fun e' _ => by rw [hslot_ref r' _ _ hr', mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem ordPart_set_in_uva {k : ℕ} (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (w : TC.Dat k) :
    (ordPart ((TC.HasData.inField (k := k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)).option.set c w)).map Prod.fst =
      (ordPart c).map Prod.fst := by
  cases c with
  | none => rfl
  | some l => cases l with
    | inl a => cases a <;> rfl
    | inr b => cases b <;> rfl

theorem ordPart_set_out_uva {k : ℕ} (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (w : TC.Dat k) :
    (ordPart ((TC.HasData.outField (k := k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)).option.set c w)).map Prod.fst =
      (ordPart c).map Prod.fst := by
  cases c with
  | none => rfl
  | some l => cases l with
    | inl a => cases a <;> rfl
    | inr b => cases b <;> rfl

set_option maxHeartbeats 800000 in
theorem commute_diag_transJRef_uva (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ)
    (j t : Fin P.L) (θ_val : ℝ) (r : SampleSeq P.L des)
    (hd : ∀ c₁ c₂, (ordPart c₁).map Prod.fst = (ordPart c₂).map Prod.fst → d c₁ = d c₂) :
    Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d))
      (transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r) := by
  let ℛ := uvRefEnvRegs P.L k
  have hcomm_op1 : ∀ (a : TC.Addr P.L) (A : CMatrix (TC.Dat k)),
      Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d)) (ℛ.op1 a A) := fun a A => by
    show _ * _ = _ * _
    ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
    have hD : envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d) =
        Matrix.diagonal (fun p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => d (p.2 j)) := by
      ext ⟨ra, ea⟩ ⟨rb, eb⟩
      simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Matrix.diagonal_apply]
      by_cases hr : ra = rb
      · by_cases he : ea = eb
        · subst hr he; simp
        · simp only [hr, true_and, if_true, if_neg he, mul_zero]
          by_cases hgt : ∀ q : Fin P.L, q ≠ j → ea q = eb q
          · have hjne : ea j ≠ eb j := fun hj => he (funext fun q => by
              by_cases hq : q = j
              · subst hq; exact hj
              · exact hgt q hq)
            simp [he, show Function.update ea j none = Function.update eb j none by
              funext q; by_cases hq : q = j
              · subst hq; simp
              · simp [hq, hgt q hq], hjne]
          · have hupd_ne : Function.update ea j none ≠ Function.update eb j none := fun hu =>
              hgt fun q hq => by simpa [hq] using congrFun hu q
            simp [he, hupd_ne]
      · simp [hr]
    rw [hD, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h0 : ℛ.op1 a A (r₁, e₁) (r₂, e₂) = 0
    · simp [h0]
    · rw [mul_comm]; congr 1
      have hlink : (ℛ.lens a).link (r₁, e₁) (r₂, e₂) ≠ none := fun hn => h0 (by simp [TC.Regs.op1_apply, hn])
      cases hg1 : (ℛ.lens a).get (r₁, e₁) <;> cases hg2 : (ℛ.lens a).get (r₂, e₂) <;>
        simp [TC.Lens.link, hg1, hg2] at hlink
      have hset := congrFun (congrArg Prod.snd hlink) j
      dsimp only
      cases a with
      | out => simp [ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.empty] at hg1
      | ref => change e₁ j = e₂ j at hset; rw [hset]
      | slotIn s =>
        by_cases hs : j = s
        · subst hs
          simp only [ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.Lens.pi,
            TC.slotInLens, Function.update_self] at hset
          rw [← hset]; exact hd _ _ (ordPart_set_in_uva _ _).symm
        · simp only [ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.Lens.pi,
            TC.slotInLens, Function.update_of_ne hs] at hset
          rw [hset]
      | slotOut s =>
        by_cases hs : j = s
        · subst hs
          simp only [ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.Lens.pi,
            TC.slotOutLens, Function.update_self] at hset
          rw [← hset]; exact hd _ _ (ordPart_set_out_uva _ _).symm
        · simp only [ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.Lens.pi,
            TC.slotOutLens, Function.update_of_ne hs] at hset
          rw [hset]
  change Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d))
    (transJ ℛ .ref (.slotIn t) (priorRegsB P des r t) θ_val * ℛ.op2 .ref (.slotIn t) 1)
  refine Commute.mul_right
    ((commute_trans_of_commute_op1 ℛ (D := .ref) (Y := .slotIn t) (P := priorRegsB P des r t)
      (hcomm_op1 (.slotIn t)) (fun s _ => hcomm_op1 s) θ_val).2.2.2 (hcomm_op1 .ref)) ?_
  rw [ℛ.op2_one (by simp)]
  exact (hcomm_op1 .ref 1).mul_right (hcomm_op1 (.slotIn t) 1)

theorem transJ_isHermitian_uva {Ω : Type} [Fintype Ω] [DecidableEq Ω] {L : ℕ}
    (ℛ : TC.Regs Ω L k) {D Y : TC.Addr L} {Pset : Finset (TC.Addr L)} {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hk : 2 ≤ k) (hY : Y ∉ Pset) (hD : D ∉ Pset) (hDY : D ≠ Y)
    (hP : θ * Pset.card ≤ 4 ^ k / 8) :
    (transJ ℛ D Y Pset θ).IsHermitian := by
  let c := transNormalizer ℛ Y Pset θ
  let C := transferWeight ℛ Y Pset θ
  let B := ℛ.bellAt D Y - (4 ^ k : ℂ)⁻¹ • (1 : Matrix Ω Ω ℂ)
  have hc_h : c.IsHermitian := by
    have h := (transNormalizer_bounds ℛ hθ hθ1 hk hY hP).1.isHermitian
    simpa [sub_zero] using h
  have hC_h : C.IsHermitian := by
    have h := (transfer_bounds ℛ hθ hY).1.isHermitian
    simpa [sub_zero] using h
  have hB_h : B.IsHermitian :=
    (bellAt_posSemidef ℛ hDY).isHermitian.sub
      (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
  have hcommC : Commute c C := transNormalizer_commute_weight ℛ hY θ
  have hcommB : Commute c B := (transNormalizer_commute_bellAt ℛ hY hD hDY θ).sub_right
    ((Commute.one_right c).smul_right _)
  show (c * (C * B * C)).IsHermitian
  change (c * (C * B * C))ᴴ = c * (C * B * C)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hC_h.eq, hB_h.eq, hc_h.eq]
  calc C * (B * C) * c = C * B * C * c := by simp only [Matrix.mul_assoc]
    _ = C * B * (c * C) := by rw [Matrix.mul_assoc (C * B), hcommC.eq.symm]
    _ = C * (B * c) * C := by simp only [Matrix.mul_assoc]
    _ = C * (c * B) * C := by rw [hcommB.eq.symm]
    _ = (C * c) * B * C := by simp only [Matrix.mul_assoc]
    _ = c * (C * B * C) := by rw [hcommC.eq.symm]; simp only [Matrix.mul_assoc]

set_option maxHeartbeats 1600000 in
theorem ordPairOp_true_one_eq_diagonal_uva :
    ordPairOp (k := k) true 1 = Matrix.diagonal (fun c =>
      match ordPart c with | some (b', _, _, _) => if b' = true then (1 : ℂ) else 0 | none => 0) := by
  ext c₁ c₂
  cases c₁ with
  | none => cases c₂ <;> simp [ordPairOp, ordPart, Matrix.diagonal_apply]
  | some l1 => cases c₂ with
    | none => simp [ordPairOp, ordPart, Matrix.diagonal_apply]
    | some l2 =>
      simp only [ordPairOp, ordPart, Matrix.diagonal_apply, Matrix.of_apply]
      cases l1 with
      | inl a1 => cases a1 <;> cases l2 with
        | inl a2 => cases a2 <;> simp only [Option.some.injEq, Sum.inl.injEq, reduceCtorEq, if_false, if_true, LC.Lab2.ord.injEq, Bool.false_eq_true, Matrix.one_apply, and_self, and_false, false_and, ite_self, true_and, Prod.mk.injEq, ite_and]
        | inr b2 => cases b2 <;> simp only [Option.some.injEq, reduceCtorEq, if_false, if_true, Bool.false_eq_true, Matrix.one_apply, and_self, and_false, false_and, ite_self]
      | inr b1 => cases b1 <;> cases l2 with
        | inl a2 => cases a2 <;> simp only [Option.some.injEq, reduceCtorEq, if_false, if_true, Bool.false_eq_true, Matrix.one_apply, and_self, and_false, false_and, ite_self]
        | inr b2 => cases b2 <;> simp only [Option.some.injEq, Sum.inr.injEq, reduceCtorEq, if_false, if_true, LC.Lab2.ord.injEq, Matrix.one_apply, and_self, and_false, false_and, ite_self, true_and, Prod.mk.injEq, ite_and]

theorem commute_ordPairOp_true_one_op1 {m : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    [DecidableEq (TC.Cfg X (LC.Ref k × SupRem k m) P.L (LC.Lab2 k ⊕ LC.Lab2 k))]
    (t : Fin P.L) (a : TC.Addr P.L) (A : CMatrix (TC.Dat k)) :
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      (TC.Lens.empty (α := X) (V := TC.Dat k)) (rL.fst (β := SupRem k m)) TC.Lens.Lawful.empty hrL.fst
    Commute (envRegOp (X := X) (R := LC.Ref k × SupRem k m) t (ordPairOp true 1)) (ℛ_s.op1 a A) := by
  classical
  intro rL hrL ℛ_s
  have hdiag := ordPairOp_true_one_eq_diagonal_uva (k := k)
  rw [hdiag]; show _ * _ = _ * _; ext ω₁ ω₂
  have hD : envRegOp (X := X) (R := LC.Ref k × SupRem k m) t
        (Matrix.diagonal fun c => match ordPart (k := k) c with | some (b', _, _, _) => if b' = true then (1 : ℂ) else 0 | none => 0) =
      Matrix.diagonal (fun ω => match ordPart (k := k) (ω.2.2 t) with | some (b', _, _, _) => if b' = true then (1 : ℂ) else 0 | none => 0) := by
    ext ωa ωb; simp only [envRegOp_apply, Matrix.diagonal_apply]
    by_cases h : ωa = ωb
    · subst h; simp
    · rw [if_neg h]; split_ifs with h1 h2
      · exfalso; exact h (Prod.ext h1.1 (Prod.ext h1.2.1 (funext fun q => by
          by_cases hq : q = t
          · subst hq; exact h2
          · simpa [hq] using congrFun h1.2.2 q)))
      all_goals simp
  rw [hD, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h0 : ℛ_s.op1 a A ω₁ ω₂ = 0
  · simp [h0]
  · rw [mul_comm]; congr 1
    have hlink : (ℛ_s.lens a).link ω₁ ω₂ ≠ none := fun hn => h0 (by simp [TC.Regs.op1_apply, hn])
    cases hg1 : (ℛ_s.lens a).get ω₁ <;> cases hg2 : (ℛ_s.lens a).get ω₂ <;>
      simp [TC.Lens.link, hg1, hg2] at hlink
    have ht_eq := congrFun (congrArg (fun z => z.2.2) hlink) t
    cases a with
    | out =>
      change (TC.Lens.empty (α := X) (V := TC.Dat k)).get ω₁.1 = some _ at hg1
      simp [TC.Lens.empty] at hg1
    | ref => change ω₁.2.2 t = ω₂.2.2 t at ht_eq; rw [ht_eq]
    | slotIn s =>
      by_cases hs : t = s
      · subst hs; simp only [ℛ_s, TC.Regs.cfg, TC.cfgLens_of_ne_out, TC.refEnvLens,
          TC.Lens.snd, TC.Lens.pi, TC.slotInLens, Function.update_self] at ht_eq
        rw [← ht_eq]
        dsimp only [ℛ_s, TC.Regs.cfg, TC.cfgLens, TC.refEnvLens,
          TC.Lens.snd, TC.Lens.pi, TC.slotInLens]
        rw [Function.update_self]
        have hfst : ∀ (o₁ o₂ : Option (Bool × Fin 2 × TC.Dat k × TC.Dat k)),
            o₁.map Prod.fst = o₂.map Prod.fst →
            (match o₁ with | some (b', _, _, _) => if b' = true then (1 : ℂ) else 0 | none => 0) =
              (match o₂ with | some (b', _, _, _) => if b' = true then (1 : ℂ) else 0 | none => 0) := by
          rintro (_ | ⟨b1, _, _, _⟩) (_ | ⟨b2, _, _, _⟩) h <;> simp_all
        exact hfst _ _ (ordPart_set_in_uva _ _).symm
      · dsimp only [ℛ_s, TC.Regs.cfg, TC.cfgLens, TC.refEnvLens, TC.Lens.snd, TC.Lens.pi, TC.slotInLens] at ht_eq
        rw [Function.update_of_ne hs] at ht_eq
        rw [ht_eq]
    | slotOut s =>
      by_cases hs : t = s
      · subst hs; simp only [ℛ_s, TC.Regs.cfg, TC.cfgLens_of_ne_out, TC.refEnvLens,
          TC.Lens.snd, TC.Lens.pi, TC.slotOutLens, Function.update_self] at ht_eq
        rw [← ht_eq]
        dsimp only [ℛ_s, TC.Regs.cfg, TC.cfgLens, TC.refEnvLens,
          TC.Lens.snd, TC.Lens.pi, TC.slotOutLens]
        rw [Function.update_self]
        have hfst : ∀ (o₁ o₂ : Option (Bool × Fin 2 × TC.Dat k × TC.Dat k)),
            o₁.map Prod.fst = o₂.map Prod.fst →
            (match o₁ with | some (b', _, _, _) => if b' = true then (1 : ℂ) else 0 | none => 0) =
              (match o₂ with | some (b', _, _, _) => if b' = true then (1 : ℂ) else 0 | none => 0) := by
          rintro (_ | ⟨b1, _, _, _⟩) (_ | ⟨b2, _, _, _⟩) h <;> simp_all
        exact hfst _ _ (ordPart_set_out_uva _ _).symm
      · dsimp only [ℛ_s, TC.Regs.cfg, TC.cfgLens, TC.refEnvLens, TC.Lens.snd, TC.Lens.pi, TC.slotOutLens] at ht_eq
        rw [Function.update_of_ne hs] at ht_eq
        rw [ht_eq]

theorem commute_op1_one_transJ_uva {Ω : Type} [Fintype Ω] [DecidableEq Ω] {L : ℕ}
    (ℛ : TC.Regs Ω L k) (a D Y : TC.Addr L) (Pset : Finset (TC.Addr L)) (θ : ℝ) :
    Commute (ℛ.op1 a 1) (transJ ℛ D Y Pset θ) := by
  have hop1 : ∀ (b : TC.Addr L) (A : CMatrix (TC.Dat k)), Commute (ℛ.op1 a 1) (ℛ.op1 b A) := fun b A => by
    by_cases h : a = b
    · subst h; show _ * _ = _ * _; rw [← ℛ.op1_mul, ← ℛ.op1_mul, Matrix.one_mul, Matrix.mul_one]
    · exact ℛ.op1_commute h 1 A
  exact (commute_trans_of_commute_op1 ℛ (D := D) (Y := Y) (P := Pset) (hop1 Y) (fun b _ => hop1 b) θ).2.2.2 (hop1 D)

theorem op1_one_mulVec_normSq_le_uva {Ω : Type} [Fintype Ω] [DecidableEq Ω] {L : ℕ}
    (ℛ : TC.Regs Ω L k) (a : TC.Addr L) (v : Ω → ℂ) :
    ∑ ω, ‖(ℛ.op1 a 1 *ᵥ v) ω‖ ^ 2 ≤ ∑ ω, ‖v ω‖ ^ 2 := by
  refine Finset.sum_le_sum fun ω _ => ?_
  have hval : (ℛ.op1 a 1 *ᵥ v) ω = if ((ℛ.lens a).get ω).isSome then v ω else 0 := by
    simp only [Matrix.mulVec, dotProduct, TC.Regs.op1_apply]
    cases hg : (ℛ.lens a).get ω with
    | none => simp [TC.Lens.link, hg]
    | some d =>
      simp only [Option.isSome_some, if_true]
      rw [Finset.sum_eq_single ω]
      · simp [TC.Lens.link, hg, (ℛ.lawful a).set_get ω d hg, Matrix.one_apply]
      · intro ω' _ hne
        cases hg' : (ℛ.lens a).get ω' with
        | none => simp [TC.Lens.link, hg, hg']
        | some d' =>
          simp only [TC.Lens.link, hg, hg', Option.elim_some]
          by_cases hst : (ℛ.lens a).set ω d' = ω'
          · by_cases hd : d = d'
            · subst hd; exfalso; exact hne (((ℛ.lawful a).set_get ω d hg).symm.trans hst).symm
            · simp [hst, Matrix.one_apply, hd]
          · simp [hst]
      · intro hm; exact absurd (Finset.mem_univ ω) hm
  rw [hval]; split_ifs <;> simp

set_option maxHeartbeats 800000 in
theorem sum_transJ_mulVec_le {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (des : Design (TC.Dat k))
    {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hk : 2 ≤ k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (ℛ : TC.Regs Ω P.L k) (r : SampleSeq P.L des)
    (𝒮 : Finset (Fin P.L)) (h𝒮 : 𝒮 = Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none))
    (v : Ω → ℂ) :
    ∑ t ∈ 𝒮, ∑ ω, ‖((transJ ℛ .ref (.slotIn t) (priorRegs 𝒮 TC.Addr.slotIn t) (cs.lam / HP.β) *
        ℛ.op2 .ref (.slotIn t) 1) *ᵥ v) ω‖ ^ 2 ≤
      (33 * HP.β / cs.lam) * ∑ ω, ‖v ω‖ ^ 2 := by
  have hθ0 : 0 ≤ cs.lam / HP.β := div_nonneg cs.lam_pos.le HP.β_pos.le
  have hθ1 : cs.lam / HP.β ≤ 1 := (div_le_one HP.β_pos).2 (by linarith [HP.one_le_β])
  have hprior : ∀ t ∈ 𝒮, priorRegs 𝒮 TC.Addr.slotIn t = priorRegsB P des r t := fun t _ => by
    subst h𝒮
    ext a; simp only [priorRegs, priorRegsB, unsampB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  let J (t : Fin P.L) := transJ ℛ .ref (.slotIn t) (priorRegs 𝒮 TC.Addr.slotIn t) (cs.lam / HP.β)
  have hpat_𝒮 : ∀ t ∈ 𝒮, P.pattern t = true := fun t ht => by
    subst h𝒮; exact (Finset.mem_filter.mp ht).2.1
  have hJsum : ∑ t ∈ 𝒮, J t * J t ≤ ((33 * HP.β / cs.lam : ℝ) : ℂ) • 1 := by
    have h0 := sum_J_sq_le_transferred_high HP hc ℛ 𝒮 hpat_𝒮 (by linarith) hk
    rwa [show (∑ t ∈ 𝒮, transJ ℛ .ref (.slotIn t) (priorRegs 𝒮 TC.Addr.slotIn t) (cs.lam / HP.β) ^ 2) =
        ∑ t ∈ 𝒮, J t * J t from Finset.sum_congr rfl fun _ _ => sq _] at h0
  have hquad : ∀ t ∈ 𝒮,
      ∑ ω, ‖((J t * ℛ.op2 .ref (.slotIn t) 1) *ᵥ v) ω‖ ^ 2 ≤
        (star v ⬝ᵥ ((J t * J t) *ᵥ v)).re := fun t ht => by
    have hcommO : Commute (ℛ.op2 .ref (.slotIn t) 1) (J t) := by
      have hc1 := commute_op1_one_transJ_uva ℛ .ref .ref (.slotIn t) (priorRegs 𝒮 TC.Addr.slotIn t) (cs.lam / HP.β)
      have hc2 := commute_op1_one_transJ_uva ℛ (.slotIn t) .ref (.slotIn t) (priorRegs 𝒮 TC.Addr.slotIn t) (cs.lam / HP.β)
      rw [ℛ.op2_one (by simp)]
      exact hc1.mul_left hc2
    have hdrop : ∑ ω, ‖((J t * ℛ.op2 .ref (.slotIn t) 1) *ᵥ v) ω‖ ^ 2 ≤
        ∑ ω, ‖(J t *ᵥ v) ω‖ ^ 2 := by
      rw [hcommO.symm.eq, ← Matrix.mulVec_mulVec, ℛ.op2_one (by simp), ← Matrix.mulVec_mulVec]
      exact (op1_one_mulVec_normSq_le_uva ℛ .ref _).trans (op1_one_mulVec_normSq_le_uva ℛ (.slotIn t) _)
    refine hdrop.trans_eq ?_
    have hnorm_sq : ∀ u : Ω → ℂ, (star u ⬝ᵥ u).re = ∑ ω, ‖u ω‖ ^ 2 := fun u => by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      exact Finset.sum_congr rfl fun ω _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [← hnorm_sq]
    congr 1
    have hP : cs.lam / HP.β * ((priorRegs 𝒮 TC.Addr.slotIn t).card : ℝ) ≤ 4 ^ k / 8 := by
      rw [hprior t ht]
      have hcard : (priorRegsB P des r t).card ≤ HP.ℓ := (priorRegsB_card_le P des r t).trans hc.countB_le
      calc cs.lam / HP.β * ((priorRegsB P des r t).card : ℝ)
          ≤ cs.lam / HP.β * (HP.ℓ : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hθ0
        _ = cs.lam * 4 ^ k := by rw [HP.hℓ]; field_simp [HP.β_pos.ne']
        _ ≤ (1 / 8) * 4 ^ k := by gcongr; linarith
        _ = 4 ^ k / 8 := by ring
    have hH := transJ_isHermitian_uva ℛ (D := .ref) (Y := .slotIn t) hθ0 hθ1 hk
      (by rw [hprior t ht]; exact slotIn_notMem_priorRegsB P des r t)
      (by rw [hprior t ht]; intro h; simp only [priorRegsB, priorRegs, Finset.mem_image] at h; rcases h with ⟨_, _, hs⟩; exact absurd hs (by simp))
      (by simp) hP
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hH.eq]
  calc ∑ t ∈ 𝒮, ∑ ω, ‖((J t * ℛ.op2 .ref (.slotIn t) 1) *ᵥ v) ω‖ ^ 2
      ≤ ∑ t ∈ 𝒮, (star v ⬝ᵥ ((J t * J t) *ᵥ v)).re := Finset.sum_le_sum hquad
    _ = (star v ⬝ᵥ ((∑ t ∈ 𝒮, J t * J t) *ᵥ v)).re := by
        rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    _ ≤ (star v ⬝ᵥ ((((33 * HP.β / cs.lam : ℝ) : ℂ) • 1) *ᵥ v)).re := by
        have hpsd := Matrix.le_iff.mp hJsum
        have hnn : 0 ≤ (star v ⬝ᵥ ((((33 * HP.β / cs.lam : ℝ) : ℂ) • 1 -
            ∑ t ∈ 𝒮, J t * J t) *ᵥ v)).re :=
          (Complex.le_def.1 (hpsd.dotProduct_mulVec_nonneg v)).1
        rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hnn
        linarith
    _ = (33 * HP.β / cs.lam) * ∑ ω, ‖v ω‖ ^ 2 := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
        congr 1; simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        exact Finset.sum_congr rfl fun ω _ => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

set_option maxHeartbeats 800000 in
theorem derivU_h_bounded_per_r (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (r : SampleSeq P.L des)
    (v : LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
      ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
          (transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des (cs.lam / HP.β) t r) *ᵥ
        (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ v)) ω‖ ^ 2 ≤
      (33 * HP.β / cs.lam) * ∑ ω, ‖v ω‖ ^ 2 := by
  let 𝒮 := Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none)
  let rL := uvRefDataLens k
  let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
  let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
    (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k)) (rL.fst (β := SupRem k HP.m))
    TC.Lens.Lawful.empty (hrL.fst (β := SupRem k HP.m))
  haveI : Nonempty ((Fin 2 × Fin D) × P.Junk) := by
    let x₀ : Fin 2 × Fin D := (0, S.e.symm (Sum.inl (TC.Path.zero, 0, fun _ => 0)))
    have hi1 : (P.preᴴ * P.pre) x₀ x₀ = 1 := by
      simpa [Matrix.one_apply] using congrFun (congrFun P.pre_iso x₀) x₀
    have ⟨m₀, hm₀⟩ : ∃ m₀, P.pre m₀ x₀ ≠ 0 := by
      by_contra h; push Not at h; rw [Matrix.mul_apply] at hi1; simp [h] at hi1
    have hp1 : (P.postᴴ * P.post) m₀ m₀ = 1 := by
      simpa [Matrix.one_apply] using congrFun (congrFun P.post_iso m₀) m₀
    have ⟨j₀, hj₀⟩ : ∃ j₀, P.post j₀ m₀ ≠ 0 := by
      by_contra h; push Not at h; rw [Matrix.mul_apply] at hp1; simp [h] at hp1
    exact ⟨j₀⟩
  have hstep1 : ∀ t ∈ 𝒮,
      ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
          (transJRef P rL hrL des (cs.lam / HP.β) t r) *ᵥ
        (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ v)) ω‖ ^ 2 ≤
      ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
          (transJRef P rL hrL des (cs.lam / HP.β) t r) *ᵥ v) ω‖ ^ 2 := fun t ht => by
    have hpt : P.pattern t = true := (Finset.mem_filter.mp ht).2.1
    have hdiag := ordPairOp_true_one_eq_diagonal_uva (k := k)
    have hcomm : Commute (ordSideOp P (LC.Ref k × SupRem k HP.m) k t)
        (supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des (cs.lam / HP.β) t r)) := by
      show _ * _ = _ * _
      simp only [ordSideOp, hpt, ← supA_liftSupRE_envRegOpRE, ← supA_liftSupRE_mul]
      congr 1; rw [hdiag]
      exact (commute_diag_transJRef_uva P des _ t t (cs.lam / HP.β) r (fun c₁ c₂ h => by
        cases h1 : ordPart c₁ <;> cases h2 : ordPart c₂ <;> simp [h1, h2] at h ⊢; rw [h])).eq
    rw [Matrix.mulVec_mulVec, hcomm.symm.eq, ← Matrix.mulVec_mulVec]
    simp only [ordSideOp, hpt, Matrix.mulVec, dotProduct, envRegOp_apply]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [Finset.sum_eq_single ω]
    · simp only [and_self, if_true, hdiag, Matrix.diagonal_apply]
      cases ordPart (ω.2.2 t) with
      | none => simp
      | some q => dsimp only; split_ifs <;> simp
    · intro ω' _ hne
      by_cases hbase : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1 ∧ Function.update ω.2.2 t none = Function.update ω'.2.2 t none
      · rw [if_pos hbase, hdiag, Matrix.diagonal_apply]
        have hjt : ω.2.2 t ≠ ω'.2.2 t := fun he => hne (Prod.ext hbase.1.symm (Prod.ext hbase.2.1.symm (funext fun q => by
          by_cases hq : q = t
          · subst hq; exact he.symm
          · simpa [hq] using (congrFun hbase.2.2 q).symm)))
        simp [hjt]
      · simp [hbase]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hprior : ∀ t ∈ 𝒮, priorRegs 𝒮 TC.Addr.slotIn t = priorRegsB P des r t := fun t _ => by
    ext a; simp only [priorRegs, priorRegsB, unsampB, 𝒮, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine (Finset.sum_le_sum fun t ht => (hstep1 t ht).trans_eq ?_).trans
    (sum_transJ_mulVec_le P des HP hk hc hlam ℛ_s r 𝒮 rfl v)
  rw [supA_liftSupRE_transJRef, ← hprior t ht]
  convert rfl

set_option maxHeartbeats 1600000 in
theorem derivU_h_bounded_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (w : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * HP.m) → ℂ) :
    let rf (r : SampleSeq P.L des) :=
      LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
        supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) w) r P.L
    ∑ r : SampleSeq P.L des,
      ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
            (transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des (cs.lam / HP.β) t r) *ᵥ
          (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf r)) ω‖ ^ 2 ≤
      (33 * HP.β / cs.lam) * ∑ x, ‖w x‖ ^ 2 := by
  intro rf
  have hper_r : ∀ r : SampleSeq P.L des,
      ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
            (transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des (cs.lam / HP.β) t r) *ᵥ
          (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf r)) ω‖ ^ 2 ≤
        (33 * HP.β / cs.lam) * ∑ ω, ‖rf r ω‖ ^ 2 :=
    fun r => derivU_h_bounded_per_r P S des HP hk hc hlam r (rf r)
  have hmass : ∑ r : SampleSeq P.L des, ∑ ω, ‖rf r ω‖ ^ 2 = ∑ x, ‖w x‖ ^ 2 := by
    set d := ∑ x, ‖w x‖ ^ 2
    by_cases hd : d = 0
    · have hw0 : w = 0 := by
        funext x; by_contra hne
        have : 0 < d := Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, Finset.mem_univ _, by positivity⟩
        linarith
      have hψ0 : supInitVec HP.m (LC.basisInput S true) w = 0 := by
        funext x; simp [supInitVec, hw0]
      have hrf0 : ∀ r, rf r = 0 := fun r => by
        have hhist0 : ∀ t, supA_recHist P S des p h₀ θ HP.m
            (0 : (Fin 2 × Fin D) × (LC.Ref k × SupRem k HP.m) → ℂ) r t = 0 := fun t => by
          induction t with
          | zero => funext ω; simp [supA_recHist, LC.historyWith_zero, LC.initVec]
          | succ t ih =>
            by_cases ht : t < P.L
            · rw [supA_recHist, LC.historyWith_succ P _ _ ht, show LC.historyWith P _ 0 t = 0 from ih]; simp
            · rw [supA_recHist, LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)]; exact ih
        simp [rf, hψ0, hhist0 P.L]
      simp_rw [hrf0, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, hd]
    · have hd_pos : 0 < d := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hd)
      let wn := (((Real.sqrt d)⁻¹ : ℝ) : ℂ) • w
      have hwn : ∑ x, ‖wn x‖ ^ 2 = 1 := by
        simp_rw [wn, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
          Real.sq_sqrt hd_pos.le, ← Finset.mul_sum]
        exact inv_mul_cancel₀ hd_pos.ne'
      have hsum_n := (supA_bad_mass_le_exp_of_le P S des p h₀ θ hp HP hc wn hwn (by norm_num : (40 : ℝ) ≤ 40)).1
      have hsc : ∀ r, ∑ ω, ‖LC.finalWith P (fun j =>
            envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) j (regKraus des (r j)) *
              supA_slots P S p h₀ θ HP.m j) (supInitVec HP.m (LC.basisInput S true) wn) ω‖ ^ 2 =
          d⁻¹ * ∑ ω, ‖rf r ω‖ ^ 2 := fun r => by
        have hinit : supInitVec HP.m (LC.basisInput S true) wn =
            (((Real.sqrt d)⁻¹ : ℝ) : ℂ) • supInitVec HP.m (LC.basisInput S true) w := by
          funext x; dsimp only [supInitVec, wn, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
        have hhist_smul : ∀ t, supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) wn) r t =
            (((Real.sqrt d)⁻¹ : ℝ) : ℂ) • supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) w) r t := fun t => by
          induction t with
          | zero =>
            funext ω; simp only [supA_recHist, LC.historyWith_zero, LC.initVec, hinit, Pi.smul_apply, smul_eq_mul]
            split_ifs
            · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            · simp
          | succ t ih =>
            by_cases ht : t < P.L
            · dsimp only [supA_recHist]
              rw [LC.historyWith_succ P _ _ ht,
                show LC.historyWith P _ _ t = _ from ih, Matrix.mulVec_smul, Matrix.mulVec_smul,
                LC.historyWith_succ P _ _ ht]
            · rw [supA_recHist, LC.historyWith_succ_of_le P _ _ (not_lt.mp ht),
                supA_recHist, LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)]
              exact ih
        rw [LC.finalWith_def, show LC.historyWith P _ _ P.L = _ from hhist_smul P.L, Matrix.mulVec_smul]
        simp_rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
          Real.sq_sqrt hd_pos.le, ← Finset.mul_sum]
        rfl
      have hsum_n' : d⁻¹ * ∑ r, ∑ ω, ‖rf r ω‖ ^ 2 = 1 := by
        simpa only [hsc, ← Finset.mul_sum] using hsum_n
      calc ∑ r, ∑ ω, ‖rf r ω‖ ^ 2 = d * (d⁻¹ * ∑ r, ∑ ω, ‖rf r ω‖ ^ 2) := by
              rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
        _ = d := by rw [hsum_n', mul_one]
  calc ∑ r, ∑ t ∈ _, ∑ ω, ‖_‖ ^ 2
      ≤ ∑ r, (33 * HP.β / cs.lam) * ∑ ω, ‖rf r ω‖ ^ 2 := Finset.sum_le_sum fun r _ => hper_r r
    _ = (33 * HP.β / cs.lam) * ∑ r, ∑ ω, ‖rf r ω‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = (33 * HP.β / cs.lam) * ∑ x, ‖w x‖ ^ 2 := by rw [hmass]

theorem derivU_h_bad_const_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160) :
    4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (P.L : ℝ) ^ 3 * 10 *
      Real.exp (-(1 / 16 : ℝ) * 40 * HP.b) * (1 + 72000 * HP.b) ≤
      (10 : ℝ) ^ 20 / cs.lam ^ 3 * (HP.β * HP.b ^ 2) := by
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le; omega
  have hb_ge_n : (2 : ℝ) ^ k ≤ HP.b := HP.n_le_b
  have hb1 : 1 ≤ HP.b := HP.one_le_b
  have hn_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hb_pos : 0 < HP.b := HP.b_pos
  have hL3 : (P.L : ℝ) ^ 3 ≤ 8 * HP.b ^ 3 * ((2 : ℝ) ^ k) ^ 6 := by
    have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hL1 : (P.L : ℝ) ≤ 2 * HP.b * ((2 : ℝ) ^ k) ^ 2 := by
      calc (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
        _ = 2 * (HP.b * (4 : ℝ) ^ k) := by rw [HP.hm]
        _ = 2 * HP.b * ((2 : ℝ) ^ k) ^ 2 := by rw [h4]; ring
    calc (P.L : ℝ) ^ 3 ≤ (2 * HP.b * ((2 : ℝ) ^ k) ^ 2) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hL1 3
      _ = 8 * HP.b ^ 3 * ((2 : ℝ) ^ k) ^ 6 := by ring
  have hexp_split : Real.exp (-(1 / 16 : ℝ) * 40 * HP.b) ≤
      Real.exp (-HP.b) * Real.exp (-(3 / 2 : ℝ) * (2 : ℝ) ^ k) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hb2_exp : HP.b ^ 2 * Real.exp (-HP.b) ≤ 2 := by
    have h := Real.pow_div_factorial_le_exp HP.b hb_pos.le 2
    norm_num [Nat.factorial] at h
    rw [Real.exp_neg]
    calc HP.b ^ 2 * (Real.exp HP.b)⁻¹ ≤ 2 * Real.exp HP.b * (Real.exp HP.b)⁻¹ := by
          gcongr; linarith
      _ = 2 := by rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  have hn6_exp : ((2 : ℝ) ^ k) ^ 6 * Real.exp (-(3 / 2 : ℝ) * (2 : ℝ) ^ k) ≤ 64 := by
    set x : ℝ := (3 / 2 : ℝ) * (2 : ℝ) ^ k
    have hx : 0 ≤ x := by positivity
    have h := Real.pow_div_factorial_le_exp x hx 6
    have hfac : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [hfac] at h
    have hpow : x ^ 6 = (3 / 2 : ℝ) ^ 6 * ((2 : ℝ) ^ k) ^ 6 := by dsimp [x]; ring
    rw [hpow] at h
    have hle : ((2 : ℝ) ^ k) ^ 6 ≤ 64 * Real.exp x := by
      have hc : (3 / 2 : ℝ) ^ 6 = 729 / 64 := by norm_num
      rw [hc] at h; nlinarith [Real.exp_pos x]
    rw [show -(3 / 2 : ℝ) * (2 : ℝ) ^ k = -x by dsimp [x]; ring, Real.exp_neg]
    calc ((2 : ℝ) ^ k) ^ 6 * (Real.exp x)⁻¹ ≤ 64 * Real.exp x * (Real.exp x)⁻¹ := by gcongr
      _ = 64 := by rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  have hlam3 : (1 : ℝ) ≤ 1 / cs.lam ^ 3 := by
    rw [le_div_iff₀ (pow_pos cs.lam_pos 3)]
    have : cs.lam ^ 3 ≤ 1 := pow_le_one₀ cs.lam_pos.le (by linarith)
    linarith
  calc 4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (P.L : ℝ) ^ 3 * 10 *
          Real.exp (-(1 / 16 : ℝ) * 40 * HP.b) * (1 + 72000 * HP.b)
      ≤ 4 * 8 ^ 2 * 150 ^ 2 * (8 * HP.b ^ 3 * ((2 : ℝ) ^ k) ^ 6) * 10 *
          (Real.exp (-HP.b) * Real.exp (-(3 / 2 : ℝ) * (2 : ℝ) ^ k)) * (72001 * HP.b) := by
        have h1b : 1 + 72000 * HP.b ≤ 72001 * HP.b := by linarith
        gcongr
    _ = (4 * 8 ^ 2 * 150 ^ 2 * 8 * 10 * 72001) * HP.b ^ 2 *
          (HP.b ^ 2 * Real.exp (-HP.b)) * (((2 : ℝ) ^ k) ^ 6 * Real.exp (-(3 / 2 : ℝ) * (2 : ℝ) ^ k)) := by ring
    _ ≤ (4 * 8 ^ 2 * 150 ^ 2 * 8 * 10 * 72001) * HP.b ^ 2 * 2 * 64 := by gcongr
    _ ≤ (10 : ℝ) ^ 20 * (1 * HP.b ^ 2) := by nlinarith [sq_nonneg HP.b]
    _ ≤ (10 : ℝ) ^ 20 * ((1 / cs.lam ^ 3) * (HP.β * HP.b ^ 2)) := by
        gcongr
        exact le_mul_of_one_le_left (sq_nonneg _) HP.one_le_β
    _ = (10 : ℝ) ^ 20 / cs.lam ^ 3 * (HP.β * HP.b ^ 2) := by ring

/-- Step 1 of `derivU_h_sq_le`: apply `LAppSupply.eq_deriv_pauli` for fixed `θ` over the non-identity
Paulis using `exists_supHist_supplyMaps` at `side = false`, `m = HP.m`. -/
theorem derivU_h_step1_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) {p : ℝ} (h₀ : Fin 2) (θ : LC.Theta2 k)
    (L₀ : (c_cnt : Fin (HP.m + 1)) →
      Matrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))
        (QIT.TensorPower (TC.Dat k × TC.Dat k) c_cnt) ℂ)
    (hL₀ : ∀ U : LC.U (LC.Bits k),
      supplyHist L₀ (U : CMatrix (TC.Dat k)) =
        LC.history P (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U)) (LC.boxB2 S θ)
          (LC.basisInput S true) P.L) :
    let Wmap : CMatrix (TC.Dat k) →ₗ[ℂ]
        CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
      { toFun := fun M => LC.lift P (derivUMap P des HP.a (cs.lam / HP.β) M)
        map_add' := fun M N => by
          rw [map_add]; ext ω₁ ω₂
          simp only [LC.lift, Matrix.kroneckerMap_apply, Matrix.add_apply]; ring
        map_smul' := fun z M => by
          rw [map_smul]; ext ω₁ ω₂
          simp only [LC.lift, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }
    let L (c_cnt : Fin (HP.m + 1)) :=
      LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) * L₀ c_cnt
    ∫ U, ∑ ω,
        ‖(∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          LC.lift P (derivBUsum P des HP.a (cs.lam / HP.β) H) *ᵥ
            (∑ i : Fin P.L,
              LC.runWith P (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U)) (LC.boxB2 S θ)
                (LC.insAt P i (LC.slotOp P (LC.Ref k) (derivDVA_u_h S p h₀ H (setThetaU θ h₀ U)) 0 i))
                (LC.basisInput S true))) ω‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := LC.Bits k) ≤
      ∫ g, ∑ y, ‖(supplyIso (fun c_cnt => Wmap (supplyM g) * L c_cnt) *ᵥ
        (ICO.MHSymmetric.occupationEmbedding (a := TC.Dat k × TC.Dat k) (2 * HP.m) *ᵥ
          (supplySqrt (c := TC.Dat k) (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g))) y‖ ^ 2
        ∂cgaussPi (TC.Dat k × TC.Dat k) := by
  intro Wmap L
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  have hcard_sq : (Fintype.card (TC.Dat k) : ℂ) ^ 2 = (4 ^ k : ℂ) := by
    have h1 : Fintype.card (TC.Dat k) = 2 ^ k := by simp [TC.Dat]
    rw [h1]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hterm_eq : ∀ U : LC.U (LC.Bits k),
      ∑ ω, ‖(∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          LC.lift P (derivBUsum P des HP.a (cs.lam / HP.β) H) *ᵥ
            (∑ i : Fin P.L,
              LC.runWith P (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U)) (LC.boxB2 S θ)
                (LC.insAt P i (LC.slotOp P (LC.Ref k) (derivDVA_u_h S p h₀ H (setThetaU θ h₀ U)) 0 i))
                (LC.basisInput S true))) ω‖ ^ 2 =
      ∑ ω, ‖(∑ a : {H : LC.PIdx k // H ≠ 0},
          Wmap (((Fintype.card (TC.Dat k) : ℂ) ^ 2)⁻¹ • (LC.pauli a.1)ᵀ) *ᵥ
            supplyHistDeriv L (LC.pauli a.1) (U : CMatrix (TC.Dat k))) ω‖ ^ 2 := fun U => by
    have hvec : (∑ a : {H : LC.PIdx k // H ≠ 0},
          Wmap (((Fintype.card (TC.Dat k) : ℂ) ^ 2)⁻¹ • (LC.pauli a.1)ᵀ) *ᵥ
            supplyHistDeriv L (LC.pauli a.1) (U : CMatrix (TC.Dat k))) =
        (LC.flowSign h₀ : ℂ) • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          LC.lift P (derivBUsum P des HP.a (cs.lam / HP.β) H) *ᵥ
            (∑ i : Fin P.L,
              LC.runWith P (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U)) (LC.boxB2 S θ)
                (LC.insAt P i (LC.slotOp P (LC.Ref k) (derivDVA_u_h S p h₀ H (setThetaU θ h₀ U)) 0 i))
                (LC.basisInput S true)) := by
      rw [Finset.smul_sum]
      refine (Finset.sum_bij (fun (a : {H : LC.PIdx k // H ≠ 0}) _ => a.1)
        (fun a _ => Finset.mem_erase.2 ⟨a.2, Finset.mem_univ _⟩)
        (fun a b _ _ h => Subtype.ext h)
        (fun H hH => ⟨⟨H, (Finset.mem_erase.mp hH).1⟩, Finset.mem_univ _, rfl⟩)
        fun a _ => ?_)
      have hpost : supplyHistDeriv L (LC.pauli a.1) (U : CMatrix (TC.Dat k)) =
          LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
            supplyHistDeriv L₀ (LC.pauli a.1) (U : CMatrix (TC.Dat k)) := by
        unfold supplyHistDeriv; rw [Matrix.mulVec_sum]
        exact Finset.sum_congr rfl fun c_cnt _ => (Matrix.mulVec_mulVec _ _ _).symm
      have hder := supplyHistDeriv_eq_deriv_U P S p h₀ a.1 (setThetaU θ h₀ U) (LC.basisInput S true) L₀
        (fun U' => by
          have hset : setThetaU (setThetaU θ h₀ U) h₀ U' = setThetaU θ h₀ U' := by
            rcases θ with ⟨⟨G, ⟨U0, U1⟩⟩, VW⟩; fin_cases h₀ <;> rfl
          rw [hset]; exact hL₀ U')
      have hpair : pairAtU (setThetaU θ h₀ U).1.2 h₀ = U := by
        rcases θ with ⟨⟨G, ⟨U0, U1⟩⟩, VW⟩; fin_cases h₀ <;> rfl
      rw [hpair] at hder
      rw [hpost, hder, Matrix.mulVec_smul, prefDerivU_eq_sum, Matrix.mulVec_smul, hcard_sq]
      congr 1
      have hbu := derivBUsum_mulVec_eq_derivUMap_of_side P des HP.a (cs.lam / HP.β) a.1
        (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          prefDerivU P S p h₀ a.1 (setThetaU θ h₀ U) (LC.basisInput S true) P.L)
        (derivDvU_h_side P S p h₀ a.1 (setThetaU θ h₀ U))
      rw [prefDerivU_eq_sum] at hbu
      exact hbu.symm
    rw [hvec]
    have hnorm1 : ‖(LC.flowSign h₀ : ℂ)‖ = 1 := by fin_cases h₀ <;> simp [LC.flowSign]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hnorm1, one_mul]
  have htr : ∀ a : {H : LC.PIdx k // H ≠ 0}, (LC.pauli a.1).trace = 0 := fun a => by
    rw [LC.trace_pauli, if_neg a.2]
  exact (integral_congr_ae (Filter.Eventually.of_forall hterm_eq)).trans_le
    (eq_deriv_pauli L (fun a : {H : LC.PIdx k // H ≠ 0} => LC.pauli a.1)
      htr (pauli_nonzero_comp_uva k) Wmap)

theorem comm_envRegOp_transJ_Lt_uva {m : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (a_val θ_val : ℝ) (M : CMatrix (TC.Dat k))
    (E : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) (t : Fin P.L) (r : SampleSeq P.L des)
    (rL : TC.Lens (LC.Ref k) (TC.Dat k)) (hrL : rL.Lawful)
    (hop1 : ∀ (a : TC.Addr P.L) (A : CMatrix (TC.Dat k)),
      Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) t E)
        ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
          (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL.fst TC.Lens.Lawful.empty hrL.fst).op1 a A))
    (hdisj : ∀ (s : Fin P.L), s ≠ t → ∀ B : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) t E)
        (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) s B)) :
    let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL.fst TC.Lens.Lawful.empty hrL.fst
    Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) t E)
      ((transJ ℛ_s .ref (.slotIn t) (priorRegsB P des r t) θ_val * ℛ_s.op2 .ref (.slotIn t) 1) *
        LtCfg (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k))
          rL.fst TC.Lens.Lawful.empty hrL.fst des P.pattern a_val M t r) := by
  intro ℛ_s
  have hJ : Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) t E)
      (transJ ℛ_s .ref (.slotIn t) (priorRegsB P des r t) θ_val * ℛ_s.op2 .ref (.slotIn t) 1) :=
    Commute.mul_right
      ((commute_trans_of_commute_op1 ℛ_s (D := .ref) (Y := .slotIn t) (P := priorRegsB P des r t)
        (hop1 (.slotIn t)) (fun a _ => hop1 a) θ_val).2.2.2 (hop1 .ref))
      (by rw [ℛ_s.op2_one (by simp)]; exact (hop1 .ref 1).mul_right (hop1 (.slotIn t) 1))
  have hL : Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) t E)
      (LtCfg (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k))
        rL.fst TC.Lens.Lawful.empty hrL.fst des P.pattern a_val M t r) := by
    unfold LtCfg; dsimp only
    refine Commute.sum_right _ _ _ fun s hs => ?_
    have hst : s ≠ t := ne_of_lt (Finset.mem_filter.mp hs).2.2.1
    refine Commute.smul_right ?_ _
    refine (((hdisj s hst _).mul_right (hdisj s hst _)).mul_right (hop1 (.slotIn s) _)).mul_right ?_
    rw [EstSample_eq_pauli_sum ℛ_s des P.pattern a_val hst r]
    exact Commute.smul_right (Commute.sum_right _ _ _ fun Q _ =>
      (hop1 (.slotOut s) _).mul_right (hop1 (.slotOut t) _)) _
  exact hJ.mul_right hL


end DerivUHSqLe
end LAppDerivUVAAux
end DerivU
end
end Indefinite.LApp
