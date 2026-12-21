import Indefinite.LAppDerivUReserve

/-! # Density slicing, positivity and reserve drift -/

set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT
namespace Indefinite.LApp
noncomputable section
section DerivU
variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
namespace LAppDerivUVAAux
section DerivUHSqLe
variable {k D : ℕ}
def liftPermSucc : ∀ {n₁ n₂ : ℕ} (hn : n₂ = n₁ + 1) (σ₁ : Equiv.Perm (Fin n₁)),
    Equiv.Perm (Fin n₂) := by
  intro n₁ n₂ hn σ₁; subst hn
  exact {
    toFun := fun q => if hq : q.1 = 0 then q else ⟨(σ₁ ⟨q.1 - 1, by omega⟩).1 + 1, by omega⟩
    invFun := fun q => if hq : q.1 = 0 then q else ⟨(σ₁.symm ⟨q.1 - 1, by omega⟩).1 + 1, by omega⟩
    left_inv := fun q => by
      by_cases hq : q.1 = 0; · simp [hq]
      · have hne : (σ₁ ⟨q.1 - 1, by omega⟩).1 + 1 ≠ 0 := by omega
        simp only [dif_neg hq, dif_neg hne]
        apply Fin.ext; dsimp only
        have hlt := (σ₁ ⟨q.1 - 1, by omega⟩).2
        have hsub : (⟨(σ₁ ⟨q.1 - 1, by omega⟩).1 + 1 - 1, by omega⟩ : Fin n₁) = σ₁ ⟨q.1 - 1, by omega⟩ :=
          Fin.ext (Nat.add_sub_cancel _ 1)
        rw [hsub, Equiv.symm_apply_apply]; dsimp; omega
    right_inv := fun q => by
      by_cases hq : q.1 = 0; · simp [hq]
      · have hne : (σ₁.symm ⟨q.1 - 1, by omega⟩).1 + 1 ≠ 0 := by omega
        simp only [dif_neg hq, dif_neg hne]
        apply Fin.ext; dsimp only
        have hlt := (σ₁.symm ⟨q.1 - 1, by omega⟩).2
        have hsub : (⟨(σ₁.symm ⟨q.1 - 1, by omega⟩).1 + 1 - 1, by omega⟩ : Fin n₁) = σ₁.symm ⟨q.1 - 1, by omega⟩ :=
          Fin.ext (Nat.add_sub_cancel _ 1)
        rw [hsub, Equiv.apply_symm_apply]; dsimp; omega }

theorem permEquiv_splitFirstEquiv_tail (m_rem : ℕ) (hm : 1 ≤ m_rem)
    (σ : Equiv.Perm (Fin (m_rem - 1))) (r : QIT.TensorPower (TC.Dat k × TC.Dat k) m_rem) :
    let σ' : Equiv.Perm (Fin m_rem) :=
      { toFun := fun t => if ht : t.1 = 0 then t else ⟨(σ ⟨t.1 - 1, by omega⟩).1 + 1, by have := (σ ⟨t.1 - 1, by omega⟩).2; omega⟩
        invFun := fun t => if ht : t.1 = 0 then t else ⟨(σ.symm ⟨t.1 - 1, by omega⟩).1 + 1, by have := (σ.symm ⟨t.1 - 1, by omega⟩).2; omega⟩
        left_inv := fun t => by
          by_cases ht : t.1 = 0
          · simp [ht]
          · simp only [dif_neg ht, show (σ ⟨t.1 - 1, by omega⟩).1 + 1 ≠ 0 by omega, dite_false]
            apply Fin.ext; dsimp only
            have : (⟨(σ ⟨t.1 - 1, by omega⟩).1 + 1 - 1, by have := (σ ⟨t.1 - 1, by omega⟩).2; omega⟩ : Fin (m_rem - 1)) = σ ⟨t.1 - 1, by omega⟩ :=
              Fin.ext (Nat.add_sub_cancel _ 1)
            rw [this, Equiv.symm_apply_apply]; dsimp; omega
        right_inv := fun t => by
          by_cases ht : t.1 = 0
          · simp [ht]
          · simp only [dif_neg ht, show (σ.symm ⟨t.1 - 1, by omega⟩).1 + 1 ≠ 0 by omega, dite_false]
            apply Fin.ext; dsimp only
            have : (⟨(σ.symm ⟨t.1 - 1, by omega⟩).1 + 1 - 1, by have := (σ.symm ⟨t.1 - 1, by omega⟩).2; omega⟩ : Fin (m_rem - 1)) = σ.symm ⟨t.1 - 1, by omega⟩ :=
              Fin.ext (Nat.add_sub_cancel _ 1)
            rw [this, Equiv.apply_symm_apply]; dsimp; omega }
    splitFirstEquiv k m_rem hm (permEquiv m_rem σ' r) =
      ((splitFirstEquiv k m_rem hm r).1, permEquiv (m_rem - 1) σ (splitFirstEquiv k m_rem hm r).2) := by
  intro σ'
  apply Prod.ext
  · simp only [splitFirstEquiv, Equiv.coe_fn_mk, QIT.permEquiv, QIT.precompPerm, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact congrArg ((QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) m_rem) r) (Fin.ext (by simp [σ']))
  · apply (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (m_rem - 1)).injective
    funext i
    simp only [splitFirstEquiv, Equiv.coe_fn_mk, QIT.permEquiv, QIT.precompPerm, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact congrArg ((QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) m_rem) r)
      (Fin.ext (by simp [σ', Nat.add_sub_cancel]))

theorem permEquiv_eq_sym_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (σ : Equiv.Perm (Fin n₂))
    (r : QIT.TensorPower (TC.Dat k × TC.Dat k) n₁) :
    permEquiv n₂ σ (h ▸ r) = h ▸ permEquiv n₁ (h.symm ▸ σ) r := by
  subst h; rfl

theorem splitFirstEquiv_tail_liftPermSucc {n₁ m_rem : ℕ} (hn : m_rem = n₁ + 1) (hm : 1 ≤ m_rem)
    (σ : Equiv.Perm (Fin n₁)) (r : QIT.TensorPower (TC.Dat k × TC.Dat k) m_rem) :
    (splitFirstEquiv k m_rem hm (permEquiv m_rem (liftPermSucc hn σ) r)).2 =
      permEquiv (m_rem - 1) ((by omega : n₁ = m_rem - 1) ▸ σ) (splitFirstEquiv k m_rem hm r).2 := by
  subst hn
  exact congrArg Prod.snd (permEquiv_splitFirstEquiv_tail (k := k) (n₁ + 1) hm σ r)

theorem splitFirstEquiv_fst_liftPermSucc {n₁ m_rem : ℕ} (hn : m_rem = n₁ + 1) (hm : 1 ≤ m_rem)
    (σ : Equiv.Perm (Fin n₁)) (r : QIT.TensorPower (TC.Dat k × TC.Dat k) m_rem) :
    (splitFirstEquiv k m_rem hm (permEquiv m_rem (liftPermSucc hn σ) r)).1 =
      (splitFirstEquiv k m_rem hm r).1 := by
  subst hn
  have hfst := congrArg Prod.fst (permEquiv_splitFirstEquiv_tail (k := k) (n₁ + 1) hm σ r)
  exact hfst

set_option maxHeartbeats 2400000 in
theorem supA_dir_recHist_perm (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (m : ℕ) (a : ℝ) (M : CMatrix (TC.Dat k)) (mask : Fin P.L → Bool) (w_dir : TC.Dat k → ℂ)
    (w : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m) → ℂ)
    (hw_sym : ∀ σ : Equiv.Perm (Fin (2 * m)), ∀ r, w (permEquiv (2 * m) σ r) = w r)
    (rd : Fin P.L → SignedLDirRec des) :
    ∀ t : ℕ, ∀ (ω : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k))
      (σ : Equiv.Perm (Fin (2 * m - ω.2.1.2.1))),
      supA_dir_recHist P S des p h₀ θ m a M mask w_dir
          (supInitVec m (LC.basisInput S true) w) rd t
          (ω.1, (ω.2.1.1, ⟨ω.2.1.2.1, permEquiv (2 * m - ω.2.1.2.1) σ ω.2.1.2.2⟩), ω.2.2) =
        supA_dir_recHist P S des p h₀ θ m a M mask w_dir
          (supInitVec m (LC.basisInput S true) w) rd t ω := by
  intro t; induction t with
  | zero =>
    intro ω σ
    simp only [supA_dir_recHist, LC.historyWith_zero, LC.initVec]
    split_ifs with hκ
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; simp only [supInitVec]
      split_ifs with hc
      · have : ∀ (c : Fin (m + 1)) (hc : c = ⟨0, Nat.succ_pos m⟩)
            (r : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c)) (τ : Equiv.Perm (Fin (2 * m - c))),
            w ((by rw [hc]; simp : 2 * m - c = 2 * m) ▸ permEquiv (2 * m - c) τ r) =
              w ((by rw [hc]; simp : 2 * m - c = 2 * m) ▸ r) := by
          intro c hc r τ; subst hc; exact hw_sym τ r
        exact congrArg (LC.basisInput S true (i, ω.2.1.1) * ·) (this ω.2.1.2.1 hc ω.2.1.2.2 σ)
      · rfl
    · rfl
  | succ t ih =>
    by_cases ht : t < P.L
    · intro ω σ
      let i : Fin P.L := ⟨t, ht⟩
      let h_prev := supA_dir_recHist P S des p h₀ θ m a M mask w_dir
        (supInitVec m (LC.basisInput S true) w) rd t
      have hmid_perm : ∀ (u : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
          (hup : ∀ ω' (τ : Equiv.Perm (Fin (2 * m - ω'.2.1.2.1))),
            u (ω'.1, (ω'.2.1.1, ⟨ω'.2.1.2.1, permEquiv _ τ ω'.2.1.2.2⟩), ω'.2.2) = u ω')
          (ω' : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k))
          (τ : Equiv.Perm (Fin (2 * m - ω'.2.1.2.1))),
          (LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ u)
            (ω'.1, (ω'.2.1.1, ⟨ω'.2.1.2.1, permEquiv _ τ ω'.2.1.2.2⟩), ω'.2.2) =
          (LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ u) ω' := by
        intro u hup ω' τ
        simp only [Matrix.mulVec, dotProduct, LC.midOp, Matrix.kroneckerMap_apply, Matrix.one_apply]
        rw [Fintype.sum_prod_type]
        conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single ((ω'.2.1.1, ⟨ω'.2.1.2.1, permEquiv _ τ ω'.2.1.2.2⟩), ω'.2.2)]
        · rw [Finset.sum_eq_single (ω'.2.1, ω'.2.2)]
          · simp only [if_true, one_mul, hup (x, ω'.2) τ]
          · intro q _ hq; simp [Ne.symm hq]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro q _ hq; simp [Ne.symm hq]
        · intro h; exact absurd (Finset.mem_univ _) h
      have henv_perm : ∀ (K : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
          (u : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
          (hup : ∀ ω' (τ : Equiv.Perm (Fin (2 * m - ω'.2.1.2.1))),
            u (ω'.1, (ω'.2.1.1, ⟨ω'.2.1.2.1, permEquiv _ τ ω'.2.1.2.2⟩), ω'.2.2) = u ω')
          (ω' : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k))
          (τ : Equiv.Perm (Fin (2 * m - ω'.2.1.2.1))),
          (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i K *ᵥ u)
            (ω'.1, (ω'.2.1.1, ⟨ω'.2.1.2.1, permEquiv _ τ ω'.2.1.2.2⟩), ω'.2.2) =
          (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i K *ᵥ u) ω' := by
        intro K u hup ω' τ
        simp only [Matrix.mulVec, dotProduct, envRegOp_apply]
        rw [Fintype.sum_prod_type]
        conv_rhs => rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single ω'.1, Finset.sum_eq_single ω'.1]
        · rw [Fintype.sum_prod_type]
          conv_rhs => rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (ω'.2.1.1, ⟨ω'.2.1.2.1, permEquiv _ τ ω'.2.1.2.2⟩),
            Finset.sum_eq_single ω'.2.1]
          · refine Finset.sum_congr rfl fun κ _ => ?_
            simp only [true_and, if_true, hup (ω'.1, ω'.2.1, κ) τ]
          · intro r _ hr; exact Finset.sum_eq_zero fun κ _ => by simp [Ne.symm hr]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro r _ hr; exact Finset.sum_eq_zero fun κ _ => by simp [Ne.symm hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hx; rw [Fintype.sum_prod_type]; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hx; rw [Fintype.sum_prod_type]; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hslot_perm : ∀ (ω' : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k))
          (τ : Equiv.Perm (Fin (2 * m - ω'.2.1.2.1))),
          (supA_slots P S p h₀ θ m i *ᵥ h_prev)
            (ω'.1, (ω'.2.1.1, ⟨ω'.2.1.2.1, permEquiv _ τ ω'.2.1.2.2⟩), ω'.2.2) =
          (supA_slots P S p h₀ θ m i *ᵥ h_prev) ω' := by
        intro ω' τ
        let act : SupRem k m → SupRem k m := fun s =>
          if h : s.1 = ω'.2.1.2.1 then
            ⟨s.1, permEquiv (2 * m - s.1) (h ▸ τ) s.2⟩
          else if hc : s.1.1 + 1 = ω'.2.1.2.1.1 then
            ⟨s.1, permEquiv (2 * m - s.1) (liftPermSucc (by omega) τ) s.2⟩
          else s
        have hact_bij : Function.Bijective act := by
          refine (Fintype.bijective_iff_injective_and_card act).2 ⟨fun s₁ s₂ h => ?_, rfl⟩
          have hf : (act s₁).1 = (act s₂).1 := congrArg Sigma.fst h
          have hf1 : ∀ s : SupRem k m, (act s).1 = s.1 := fun s => by dsimp only [act]; split_ifs <;> rfl
          rw [hf1, hf1] at hf
          rcases s₁ with ⟨c₁, r₁⟩; rcases s₂ with ⟨c₂, r₂⟩; dsimp only at hf; subst hf
          dsimp only [act] at h
          split_ifs at h with h1 h2
          · exact Sigma.ext rfl (heq_of_eq ((permEquiv _ _).injective (eq_of_heq (Sigma.mk.inj h).2)))
          · exact Sigma.ext rfl (heq_of_eq ((permEquiv _ _).injective (eq_of_heq (Sigma.mk.inj h).2)))
          · exact h
        let e : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) ≃
            LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) :=
          Equiv.ofBijective (fun q => (q.1, (q.2.1.1, act q.2.1.2), q.2.2))
            (by
              refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b h => ?_, rfl⟩
              dsimp only at h
              rcases a with ⟨xa, ⟨ra, sa⟩, κa⟩; rcases b with ⟨xb, ⟨rb, sb⟩, κb⟩
              simp only [Prod.mk.injEq] at h
              rcases h with ⟨rfl, ⟨rfl, hs⟩, rfl⟩
              exact Prod.ext rfl (Prod.ext (Prod.ext rfl (hact_bij.1 hs)) rfl))
        simp only [Matrix.mulVec, dotProduct]
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hprev_eq : h_prev (e q) = h_prev q := by
          dsimp only [e, act, Equiv.ofBijective_apply]
          rcases q with ⟨xq, ⟨rq, ⟨cq, remq⟩⟩, κq⟩
          dsimp only
          by_cases h1 : cq = ω'.2.1.2.1
          · subst h1
            rw [dif_pos rfl]
            exact ih (xq, (rq, ⟨ω'.2.1.2.1, remq⟩), κq) τ
          · by_cases h2 : cq.1 + 1 = ω'.2.1.2.1.1
            · rw [dif_neg h1, dif_pos h2]
              exact ih (xq, (rq, ⟨cq, remq⟩), κq) _
            · rw [dif_neg h1, dif_neg h2]
        rw [hprev_eq]; congr 1
        dsimp only [e, supA_slots, supSlotMatrix, Matrix.of_apply, act, Equiv.ofBijective_apply]
        rcases q with ⟨xq, ⟨rq, ⟨cq, remq⟩⟩, κq⟩; dsimp only
        have hcast_perm : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (π : Equiv.Perm (Fin n₂))
            (v : QIT.TensorPower (TC.Dat k × TC.Dat k) n₁),
            hn ▸ permEquiv n₁ (hn.symm ▸ π) v = permEquiv n₂ π (hn ▸ v) := by
          intro n₁ n₂ hn π v; subst hn; rfl
        have hcons_eq : ∀ (cω : Fin (m + 1)) (remω : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - cω))
            (τ' : Equiv.Perm (Fin (2 * m - cω))) (hcq : (cq : ℕ) < m) (hnext : cq.1 + 1 = cω.1),
            (⟨⟨cq.1 + 1, by omega⟩, (by omega : 2 * m - (cq : ℕ) - 1 = 2 * m - (cq.1 + 1)) ▸
                (splitFirstEquiv k (2 * m - cq) (by omega)
                  (permEquiv (2 * m - cq) (liftPermSucc (by omega) τ') remq)).2⟩ : SupRem k m) =
            ⟨cω, permEquiv (2 * m - cω) τ' remω⟩ ↔
            (⟨⟨cq.1 + 1, by omega⟩, (by omega : 2 * m - (cq : ℕ) - 1 = 2 * m - (cq.1 + 1)) ▸
                (splitFirstEquiv k (2 * m - cq) (by omega) remq).2⟩ : SupRem k m) =
            ⟨cω, remω⟩ := by
          intro cω remω τ' hcq hnext
          have hcore : ∀ (hcq' : (cq : ℕ) < m) (c' : Fin (m + 1)) (hc_eq : cq.1 + 1 = c'.1)
              (rem' : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c'))
              (π : Equiv.Perm (Fin (2 * m - c'))),
              (⟨⟨cq.1 + 1, by omega⟩, (by omega : 2 * m - (cq : ℕ) - 1 = 2 * m - (cq.1 + 1)) ▸
                  (splitFirstEquiv k (2 * m - cq) (by omega)
                    (permEquiv (2 * m - cq) (liftPermSucc (by omega) π) remq)).2⟩ : SupRem k m) =
              ⟨c', permEquiv (2 * m - c') π rem'⟩ ↔
              (⟨⟨cq.1 + 1, by omega⟩, (by omega : 2 * m - (cq : ℕ) - 1 = 2 * m - (cq.1 + 1)) ▸
                  (splitFirstEquiv k (2 * m - cq) (by omega) remq).2⟩ : SupRem k m) =
              ⟨c', rem'⟩ := by
            intro hcq' c' hc_eq rem' π
            have hsub : c' = ⟨cq.1 + 1, Nat.succ_lt_succ hcq'⟩ := Fin.ext hc_eq.symm
            subst c'
            have hpf := splitFirstEquiv_tail_liftPermSucc (k := k)
              (by omega : 2 * m - cq = (2 * m - (cq.1 + 1)) + 1) (by omega) π remq
            have hstep : (by omega : 2 * m - (cq : ℕ) - 1 = 2 * m - (cq.1 + 1)) ▸
                  (splitFirstEquiv k (2 * m - cq) (by omega)
                    (permEquiv (2 * m - cq) (liftPermSucc (by omega) π) remq)).2 =
                permEquiv (2 * m - (cq.1 + 1)) π
                  ((by omega : 2 * m - (cq : ℕ) - 1 = 2 * m - (cq.1 + 1)) ▸
                    (splitFirstEquiv k (2 * m - cq) (by omega) remq).2) := by
              rw [hpf]
              exact hcast_perm (2 * m - cq - 1) (2 * m - (cq.1 + 1)) (by omega) π _
            dsimp only [Fin.val_mk] at hstep ⊢
            simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
            rw [hstep]
            exact ⟨fun h => (permEquiv _ π).injective h, fun h => congrArg (permEquiv _ π) h⟩
          exact hcore hcq cω hnext remω τ'
        by_cases hbase : ω'.1.2 = xq.2 ∧ ω'.2.1.1 = rq ∧ κq i = none ∧
            Function.update ω'.2.2 i none = Function.update κq i none
        · simp only [if_pos hbase]
          by_cases hpf : P.pattern i = false
          · simp only [ne_eq, hpf, not_true_eq_false, if_false]
            by_cases h1 : cq = ω'.2.1.2.1
            · rw [dif_pos h1]
              by_cases hcq : (cq : ℕ) < m
              · rw [dif_pos hcq, dif_pos hcq]
                have hne_cons : ∀ (x y : SupRem k m), x.1.1 = cq.1 + 1 → y.1 = cq → y ≠ x := fun _ _ hx hy h => by
                  rw [h] at hy; have := congrArg Fin.val hy; omega
                subst h1
                have hpeq : (⟨ω'.2.1.2.1, permEquiv (2 * m - ω'.2.1.2.1) τ ω'.2.1.2.2⟩ : SupRem k m) =
                    ⟨ω'.2.1.2.1, permEquiv (2 * m - ω'.2.1.2.1) τ remq⟩ ↔
                    ω'.2.1.2 = ⟨ω'.2.1.2.1, remq⟩ := by
                  constructor
                  · intro h; exact Sigma.ext rfl (heq_of_eq ((permEquiv _ τ).injective (eq_of_heq (Sigma.mk.inj h).2)))
                  · intro h; exact Sigma.ext rfl (heq_of_eq (congrArg (permEquiv _ τ) (eq_of_heq (Sigma.mk.inj h).2)))
                rw [if_congr hpeq rfl rfl]
                have hne_sig : ∀ (x : SupRem k m)
                    (r' : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - (ω'.2.1.2.1.1 + 1))),
                    x.1 = ω'.2.1.2.1 → x ≠ ⟨⟨ω'.2.1.2.1.1 + 1, by omega⟩, r'⟩ := fun _ _ hx h => by
                  have hv := congrArg (fun z : SupRem k m => z.1.1) h; simp [hx] at hv
                dsimp only
                rw [if_neg (hne_sig ⟨ω'.2.1.2.1, permEquiv (2 * m - ω'.2.1.2.1) τ ω'.2.1.2.2⟩ _ rfl),
                  if_neg (hne_sig ω'.2.1.2 _ rfl)]
              · rw [dif_neg hcq, dif_neg hcq]
                subst h1
                have hpeq : (⟨ω'.2.1.2.1, permEquiv (2 * m - ω'.2.1.2.1) τ ω'.2.1.2.2⟩ : SupRem k m) =
                    ⟨ω'.2.1.2.1, permEquiv (2 * m - ω'.2.1.2.1) τ remq⟩ ↔
                    ω'.2.1.2 = ⟨ω'.2.1.2.1, remq⟩ := by
                  constructor
                  · intro h; exact Sigma.ext rfl (heq_of_eq ((permEquiv _ τ).injective (eq_of_heq (Sigma.mk.inj h).2)))
                  · intro h; exact Sigma.ext rfl (heq_of_eq (congrArg (permEquiv _ τ) (eq_of_heq (Sigma.mk.inj h).2)))
                rw [if_congr hpeq rfl rfl]
            · rw [dif_neg h1]
              by_cases h2 : cq.1 + 1 = ω'.2.1.2.1.1
              · rw [dif_pos h2]
                have hcq : (cq : ℕ) < m := by omega
                rw [dif_pos hcq, dif_pos hcq]
                have hne_eq : ∀ (x y : SupRem k m), x.1 = ω'.2.1.2.1 → y.1 = cq → x ≠ y := fun _ _ hx hy h => by
                  apply h1; rw [← hy, ← h, hx]
                have hce : (⟨ω'.2.1.2.1, permEquiv (2 * m - ω'.2.1.2.1) τ ω'.2.1.2.2⟩ : SupRem k m) =
                    ⟨⟨cq.1 + 1, by omega⟩, (by omega : 2 * m - (cq : ℕ) - 1 = 2 * m - (cq.1 + 1)) ▸
                      (splitFirstEquiv k (2 * m - cq) (by omega)
                        (permEquiv (2 * m - cq) (liftPermSucc (by omega) τ) remq)).2⟩ ↔
                    ω'.2.1.2 = ⟨⟨cq.1 + 1, by omega⟩, (by omega : 2 * m - (cq : ℕ) - 1 = 2 * m - (cq.1 + 1)) ▸
                      (splitFirstEquiv k (2 * m - cq) (by omega) remq).2⟩ := by
                  rw [eq_comm, eq_comm (a := ω'.2.1.2)]
                  exact hcons_eq ω'.2.1.2.1 ω'.2.1.2.2 τ hcq h2
                rw [if_neg (hne_eq ⟨ω'.2.1.2.1, permEquiv (2 * m - ω'.2.1.2.1) τ ω'.2.1.2.2⟩
                      ⟨cq, permEquiv (2 * m - cq) (liftPermSucc (by omega) τ) remq⟩ rfl rfl),
                    if_neg (hne_eq ω'.2.1.2 ⟨cq, remq⟩ rfl rfl), if_congr hce rfl rfl]
                by_cases hmc : ω'.2.1.2 = ⟨⟨cq.1 + 1, by omega⟩, (by omega : 2 * m - (cq : ℕ) - 1 = 2 * m - (cq.1 + 1)) ▸
                    (splitFirstEquiv k (2 * m - cq) (by omega) remq).2⟩
                · rw [if_pos hmc, if_pos hmc]
                  have hf_eq := splitFirstEquiv_fst_liftPermSucc (k := k)
                    (by omega : 2 * m - cq = (2 * m - ω'.2.1.2.1) + 1) (by omega) τ remq
                  dsimp only [Fin.val_mk] at hf_eq ⊢
                  rw [hf_eq]
                · rw [if_neg hmc, if_neg hmc]
              · rw [dif_neg h2]
                have hne_eq : ∀ (x y : SupRem k m), x.1 = ω'.2.1.2.1 → y.1 = cq → x ≠ y := fun _ _ hx hy h => by
                  apply h1; rw [← hy, ← h, hx]
                have hne_cons : ∀ (x y : SupRem k m), x.1 = ω'.2.1.2.1 → y.1.1 = cq.1 + 1 → x ≠ y := fun _ _ hx hy h => by
                  apply h2; rw [← hy, ← h, hx]
                by_cases hcq : (cq : ℕ) < m
                · rw [dif_pos hcq, dif_pos hcq,
                    if_neg (fun h => h1 (by have hv := congrArg (fun z : SupRem k m => z.1.1) h; dsimp at hv; exact Fin.ext hv.symm)),
                    if_neg (fun h => h2 (by have hv := congrArg (fun z : SupRem k m => z.1.1) h; dsimp at hv; omega)),
                    if_neg (fun h => h1 (by have hv := congrArg (fun z : SupRem k m => z.1.1) h; dsimp at hv; exact Fin.ext hv.symm)),
                    if_neg (fun h => h2 (by have hv := congrArg (fun z : SupRem k m => z.1.1) h; dsimp at hv; omega))]
                · rw [dif_neg hcq, dif_neg hcq,
                    if_neg (fun h => h1 (by have hv := congrArg (fun z : SupRem k m => z.1.1) h; dsimp at hv; exact Fin.ext hv.symm)),
                    if_neg (fun h => h1 (by have hv := congrArg (fun z : SupRem k m => z.1.1) h; dsimp at hv; exact Fin.ext hv.symm))]
          · simp only [ne_eq, hpf, Bool.true_eq_false, not_false_eq_true, if_true]
            by_cases h1 : cq = ω'.2.1.2.1
            · rw [dif_pos h1]; subst h1
              have hpeq : (⟨ω'.2.1.2.1, permEquiv (2 * m - ω'.2.1.2.1) τ ω'.2.1.2.2⟩ : SupRem k m) =
                  ⟨ω'.2.1.2.1, permEquiv (2 * m - ω'.2.1.2.1) τ remq⟩ ↔
                  ω'.2.1.2 = ⟨ω'.2.1.2.1, remq⟩ := by
                constructor
                · intro h; exact Sigma.ext rfl (heq_of_eq ((permEquiv _ τ).injective (eq_of_heq (Sigma.mk.inj h).2)))
                · intro h; exact Sigma.ext rfl (heq_of_eq (congrArg (permEquiv _ τ) (eq_of_heq (Sigma.mk.inj h).2)))
              rw [if_congr hpeq rfl rfl]
            · rw [dif_neg h1]
              by_cases h2 : cq.1 + 1 = ω'.2.1.2.1.1
              · rw [dif_pos h2]
                simp only [if_neg (show ¬ (⟨ω'.2.1.2.1, permEquiv (2 * m - ω'.2.1.2.1) τ ω'.2.1.2.2⟩ : SupRem k m) = ⟨cq, permEquiv (2 * m - cq) (liftPermSucc (by omega) τ) remq⟩ from fun h => h1 (congrArg Sigma.fst h).symm),
                  if_neg (show ¬ ω'.2.1.2 = ⟨cq, remq⟩ from fun h => h1 (congrArg Sigma.fst h).symm)]
              · rw [dif_neg h2]
                simp only [if_neg (show ¬ (⟨ω'.2.1.2.1, permEquiv (2 * m - ω'.2.1.2.1) τ ω'.2.1.2.2⟩ : SupRem k m) = ⟨cq, remq⟩ from fun h => h1 (congrArg Sigma.fst h).symm),
                  if_neg (show ¬ ω'.2.1.2 = ⟨cq, remq⟩ from fun h => h1 (congrArg Sigma.fst h).symm)]
        · simp only [if_neg hbase]
      rw [show supA_dir_recHist P S des p h₀ θ m a M mask w_dir (supInitVec m (LC.basisInput S true) w) rd (t + 1) =
          LC.midOp P _ (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
            (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i
              (signedLDirKraus des P.pattern a M mask w_dir i rd (rd i)) *ᵥ
              (supA_slots P S p h₀ θ m i *ᵥ h_prev)) by
        simp only [supA_dir_recHist, LC.historyWith_succ P _ _ ht, Matrix.mulVec_mulVec, Matrix.mul_assoc]; rfl]
      exact hmid_perm _ (henv_perm _ _ hslot_perm) ω σ
    · intro ω σ
      conv_lhs => rw [supA_dir_recHist, LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)]
      conv_rhs => rw [supA_dir_recHist, LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)]
      exact ih ω σ

theorem supA_dir_recHist_sym (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (m : ℕ) (a : ℝ) (M : CMatrix (TC.Dat k)) (mask : Fin P.L → Bool) (w_dir : TC.Dat k → ℂ)
    (v_in : TensorPowerProfile (TC.Dat k × TC.Dat k) (2 * m) → ℂ)
    (rd : Fin P.L → SignedLDirRec des) (t : ℕ) (c : Fin (m + 1)) :
    let w := ICO.MHSymmetric.occupationEmbedding (a := TC.Dat k × TC.Dat k) (2 * m) *ᵥ v_in
    let ψ_c : ((Fin D × P.Mem) × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) ×
        QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c) → ℂ :=
      fun q => supA_dir_recHist P S des p h₀ θ m a M mask w_dir
        (supInitVec m (LC.basisInput S true) w) rd t (q.1.1, (q.1.2.1, ⟨c, q.2⟩), q.1.2.2)
    ((1 : Matrix ((Fin D × P.Mem) × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) _ ℂ) ⊗ₖ
      QIT.symmetricProjectionMatrix (a := TC.Dat k × TC.Dat k) (2 * m - c)) *ᵥ ψ_c = ψ_c := by
  intro w ψ_c
  have hw_sym : ∀ σ : Equiv.Perm (Fin (2 * m)), ∀ r, w (permEquiv (2 * m) σ r) = w r := by
    intro σ r
    have hmem : w ∈ QIT.symmetricSubspace (a := TC.Dat k × TC.Dat k) (2 * m) := by
      rw [QIT.mem_symmetric_iff_symmetricProjectionMatrix_mulVec_eq_self]
      dsimp only [w]; rw [Matrix.mulVec_mulVec, ICO.MHSymmetric.symmetricProjection_occupationEmbedding]
    exact congrFun ((QIT.mem_symmetric (a := TC.Dat k × TC.Dat k) (2 * m) w).mp hmem σ) r
  funext ⟨x, rem⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    have hmem : (fun r => ψ_c (x, r)) ∈ QIT.symmetricSubspace (a := TC.Dat k × TC.Dat k) (2 * m - c) := by
      rw [QIT.mem_symmetric]; intro σ; funext r
      exact supA_dir_recHist_perm P S des p h₀ θ m a M mask w_dir w hw_sym rd t
        (x.1, (x.2.1, ⟨c, r⟩), x.2.2) σ
    exact congrFun ((QIT.mem_symmetric_iff_symmetricProjectionMatrix_mulVec_eq_self
      (2 * m - c) _).mp hmem) rem
  · intro x' _ hx'; refine Finset.sum_eq_zero fun _ _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

set_option maxHeartbeats 1200000 in
open Classical in
theorem nextRetainedState_entry {X : Type*} [Fintype X] [DecidableEq X]
    (N : ℕ) (hN : 1 ≤ N) (ψ : X × QIT.TensorPower (TC.Dat k × TC.Dat k) N → ℂ)
    (a b : TC.Dat k) :
    nextRetainedState N hN ψ a b =
      ∑ x : X, ∑ d' : TC.Dat k, ∑ rest : QIT.TensorPower (TC.Dat k × TC.Dat k) (N - 1),
        ψ (x, (splitFirstEquiv k N hN).symm ((a, d'), rest)) *
          star (ψ (x, (splitFirstEquiv k N hN).symm ((b, d'), rest))) := by
  rw [nextRetainedState, Matrix.of_apply, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (splitFirstEquiv k N hN).symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have heq0 : ∀ (p : (TC.Dat k × TC.Dat k) × QIT.TensorPower (TC.Dat k × TC.Dat k) (N - 1)),
      QIT.tensorPowerEquiv N ((splitFirstEquiv k N hN).symm p) ⟨0, by omega⟩ = p.1 := fun p => by
    simp [splitFirstEquiv, Equiv.apply_symm_apply]
  have hne0 : ∀ (p q : (TC.Dat k × TC.Dat k) × QIT.TensorPower (TC.Dat k × TC.Dat k) (N - 1)),
      (∀ s : Fin N, s ≠ ⟨0, by omega⟩ →
        QIT.tensorPowerEquiv N ((splitFirstEquiv k N hN).symm p) s =
        QIT.tensorPowerEquiv N ((splitFirstEquiv k N hN).symm q) s) ↔ p.2 = q.2 := fun p q => by
    constructor
    · intro hall; apply (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (N - 1)).injective; funext j
      have := hall ⟨j.1 + 1, by omega⟩ (fun h => Nat.succ_ne_zero j.1 (congrArg Fin.val h))
      simpa [splitFirstEquiv, Equiv.apply_symm_apply] using this
    · intro h2 s hs; simp [splitFirstEquiv, Equiv.apply_symm_apply, show s.1 ≠ 0 from fun h0 => hs (Fin.ext h0), h2]
  have hpair : ∀ (u d' : TC.Dat k) (rest : QIT.TensorPower (TC.Dat k × TC.Dat k) (N - 1)),
      (((1 : Matrix X X ℂ) ⊗ₖ tpSite N ⟨0, by omega⟩
          (Matrix.single b a (1 : ℂ) ⊗ₖ (1 : CMatrix (TC.Dat k)))) *ᵥ ψ)
        (x, (splitFirstEquiv k N hN).symm ((u, d'), rest)) =
      if u = b then ψ (x, (splitFirstEquiv k N hN).symm ((a, d'), rest)) else 0 := fun u d' rest => by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
      rw [← Equiv.sum_comp (splitFirstEquiv k N hN).symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single d']
        · rw [Finset.sum_eq_single rest]
          · have htp : tpSite N ⟨0, by omega⟩
                (Matrix.single b a (1 : ℂ) ⊗ₖ (1 : CMatrix (TC.Dat k)))
                ((splitFirstEquiv k N hN).symm ((u, d'), rest))
                ((splitFirstEquiv k N hN).symm ((a, d'), rest)) =
                if u = b then 1 else 0 := by
              rw [tpSite_apply]
              rw [if_pos ((hne0 ((u, d'), rest) ((a, d'), rest)).mpr rfl), heq0, heq0]
              by_cases hu : u = b
              · subst hu; simp [Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply]
              · simp [hu, Ne.symm hu, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply]
            rw [htp]; split_ifs <;> simp
          · intro r' _ hr'; rw [tpSite_apply, if_neg]; · simp
            · intro hall; apply hr'; exact ((hne0 _ _).mp hall).symm
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro d'' _ hd''; refine Finset.sum_eq_zero fun y _ => ?_; rw [tpSite_apply]; split_ifs
          · simp [heq0, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hd'']
          · simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u' _ hu'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          rw [tpSite_apply]; split_ifs
          · simp [heq0, Matrix.kroneckerMap_apply, Matrix.single_apply, Ne.symm hu']
          · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hpair]; rw [Finset.sum_eq_single b]
  · simp only [Pi.star_apply, if_true, mul_comm]
  · intro u' _ hu'; simp [hu']
  · intro h; exact absurd (Finset.mem_univ _) h

open Classical in
set_option maxHeartbeats 3600000 in
theorem supA_pairState_hzero (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k) (m : ℕ)
    {i : Fin P.L} {v_pre : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hsupp_c : ∀ ω, v_pre ω ≠ 0 → (ω.2.1.2.1 : ℕ) < m)
    (hblank : ∀ ω, ω.2.2 i ≠ none → v_pre ω = 0)
    (f : Fin 2) (u₁ v₁ u₂ v₂ : TC.Dat k)
    (hamp : LC.amp2 k * star (LC.amp2 k) = ((2 * 2 ^ k : ℝ) : ℂ)⁻¹)
    (hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((2⁻¹ : ℝ) : ℂ))
    (hU_id : ∀ (h' : Fin 2) (a₁ a₂ : TC.Dat k),
      ∑ d' : TC.Dat k, LC.gate2 θ.U h' d' a₁ * star (LC.gate2 θ.U h' d' a₂) =
        if a₁ = a₂ then 1 else 0)
    (hact_lvl : ∀ (u v_d : TC.Dat k) (x' : TC.Path) (h' : Fin 2) (d' : TC.Dat k)
      (mem : P.Mem) (ref : LC.Ref k) (c : Fin (m + 1))
      (rem : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c))
      (κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)), κ i = none →
      (supA_slots P S p h₀ θ m i *ᵥ v_pre)
        ((S.lvl x' h' d', mem), (ref, ⟨c, rem⟩), Function.update κ i (some (.inl (.ord f u v_d)))) =
      match x' with
      | .one => LC.amp2 k * (Real.sqrt (1 - p) : ℂ) *
          ((LC.gate2 θ.G h')ᴴ d' v_d * v_pre ((S.lvl .zero (h' + f) u, mem), (ref, ⟨c, rem⟩), κ))
      | .zero =>
          if h' = h₀ then
            if hc : 1 ≤ c.1 then
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                v_pre ((S.lvl .one (h₀ + f) v_d, mem), (ref, ⟨⟨c.1 - 1, by omega⟩,
                  (splitFirstEquiv k (2 * m - (c.1 - 1)) (by omega)).symm
                    ((u, d'), (by omega : 2 * m - c = 2 * m - (c.1 - 1) - 1) ▸ rem)⟩), κ)
            else 0
          else
            LC.amp2 k * (LC.gate2 θ.U h' d' u *
              v_pre ((S.lvl .one (h' + f) v_d, mem), (ref, ⟨c, rem⟩), κ))
      | .bot => 0)
    (jointCons : Fin 2 → CMatrix (TC.Dat k × TC.Dat k))
    (hjc_def : ∀ h_in a b, jointCons h_in a b =
      ∑ c : Fin m, ∑ mem : P.Mem, ∑ ref : LC.Ref k, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        ∑ d' : TC.Dat k, ∑ rest : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c - 1),
          v_pre ((S.lvl .one h_in a.2, mem), (ref, ⟨⟨c.1, by omega⟩,
              (splitFirstEquiv k (2 * m - c) (by omega)).symm ((a.1, d'), rest)⟩), κ) *
            star (v_pre ((S.lvl .one h_in b.2, mem), (ref, ⟨⟨c.1, by omega⟩,
              (splitFirstEquiv k (2 * m - c) (by omega)).symm ((b.1, d'), rest)⟩), κ)))
    (path1 : Fin 2 → CMatrix (TC.Dat k))
    (hp1_def : ∀ h_in a b, path1 h_in a b =
      ∑ c : Fin m, ∑ mem : P.Mem, ∑ ref : LC.Ref k, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        ∑ rem : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c),
          v_pre ((S.lvl .one h_in a, mem), (ref, ⟨⟨c.1, by omega⟩, rem⟩), κ) *
            star (v_pre ((S.lvl .one h_in b, mem), (ref, ⟨⟨c.1, by omega⟩, rem⟩), κ))) :
    ∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ mem : P.Mem, ∑ ref : LC.Ref k, ∑ sr : SupRem k m,
        ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          (if κ i = none then
            (supA_slots P S p h₀ θ m i *ᵥ v_pre) ((S.lvl .zero h' d', mem), (ref, sr), Function.update κ i (some (.inl (.ord f u₁ v₁)))) *
            star ((supA_slots P S p h₀ θ m i *ᵥ v_pre) ((S.lvl .zero h' d', mem), (ref, sr), Function.update κ i (some (.inl (.ord f u₂ v₂)))))
          else 0) =
      ((2⁻¹ : ℝ) : ℂ) * jointCons (h₀ + f) (u₁, v₁) (u₂, v₂) +
        ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ * ((if u₁ = u₂ then (1 : ℂ) else 0) * path1 (h₀ + 1 + f) v₁ v₂) := by
  rw [show (Finset.univ : Finset (Fin 2)) = {h₀, h₀ + 1} by ext h; fin_cases h₀ <;> fin_cases h <;> decide,
    Finset.sum_pair (by fin_cases h₀ <;> decide)]
  congr 1
  · have hstep0 : ∀ d' mem ref sr κ,
        (if κ i = none then
          (supA_slots P S p h₀ θ m i *ᵥ v_pre) ((S.lvl .zero h₀ d', mem), (ref, sr), Function.update κ i (some (.inl (.ord f u₁ v₁)))) *
          star ((supA_slots P S p h₀ θ m i *ᵥ v_pre) ((S.lvl .zero h₀ d', mem), (ref, sr), Function.update κ i (some (.inl (.ord f u₂ v₂)))))
        else 0) =
        (if κ i = none then
          (if hc : 1 ≤ sr.1.1 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            v_pre ((S.lvl .one (h₀ + f) v₁, mem), (ref, ⟨⟨sr.1.1 - 1, by omega⟩,
              (splitFirstEquiv k (2 * m - (sr.1.1 - 1)) (by omega)).symm
                ((u₁, d'), (by omega : 2 * m - sr.1 = 2 * m - (sr.1.1 - 1) - 1) ▸ sr.2)⟩), κ) else 0) *
          star (if hc : 1 ≤ sr.1.1 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            v_pre ((S.lvl .one (h₀ + f) v₂, mem), (ref, ⟨⟨sr.1.1 - 1, by omega⟩,
              (splitFirstEquiv k (2 * m - (sr.1.1 - 1)) (by omega)).symm
                ((u₂, d'), (by omega : 2 * m - sr.1 = 2 * m - (sr.1.1 - 1) - 1) ▸ sr.2)⟩), κ) else 0)
        else 0) := fun d' mem ref ⟨c, rem⟩ κ => by
      by_cases hκ : κ i = none
      · rw [if_pos hκ, if_pos hκ, hact_lvl _ _ .zero h₀ d' mem ref c rem κ hκ,
          hact_lvl _ _ .zero h₀ d' mem ref c rem κ hκ]; simp
      · rw [if_neg hκ, if_neg hκ]
    simp_rw [hstep0, hjc_def]
    have hcons_sum : ∑ d' : TC.Dat k, ∑ mem : P.Mem, ∑ ref : LC.Ref k, ∑ sr : SupRem k m,
        ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          (if κ i = none then
            (if hc : 1 ≤ sr.1.1 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              v_pre ((S.lvl .one (h₀ + f) v₁, mem), (ref, ⟨⟨sr.1.1 - 1, by omega⟩,
                (splitFirstEquiv k (2 * m - (sr.1.1 - 1)) (by omega)).symm
                  ((u₁, d'), (by omega : 2 * m - sr.1 = 2 * m - (sr.1.1 - 1) - 1) ▸ sr.2)⟩), κ) else 0) *
            star (if hc : 1 ≤ sr.1.1 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              v_pre ((S.lvl .one (h₀ + f) v₂, mem), (ref, ⟨⟨sr.1.1 - 1, by omega⟩,
                (splitFirstEquiv k (2 * m - (sr.1.1 - 1)) (by omega)).symm
                  ((u₂, d'), (by omega : 2 * m - sr.1 = 2 * m - (sr.1.1 - 1) - 1) ▸ sr.2)⟩), κ) else 0)
          else 0) =
        ((2⁻¹ : ℝ) : ℂ) * ∑ c : Fin m, ∑ mem, ∑ ref, ∑ κ, ∑ d',
          ∑ rest : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c - 1),
            v_pre ((S.lvl .one (h₀ + f) v₁, mem), (ref, ⟨⟨c.1, by omega⟩,
              (splitFirstEquiv k (2 * m - c) (by omega)).symm ((u₁, d'), rest)⟩), κ) *
            star (v_pre ((S.lvl .one (h₀ + f) v₂, mem), (ref, ⟨⟨c.1, by omega⟩,
              (splitFirstEquiv k (2 * m - c) (by omega)).symm ((u₂, d'), rest)⟩), κ)) := by
      have hdrop : ∀ (c : Fin m) (mem : P.Mem) (ref : LC.Ref k) (κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))
          (d' : TC.Dat k) (rest : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c - 1)),
          (if κ i = none then
            v_pre ((S.lvl .one (h₀ + f) v₁, mem), (ref, ⟨⟨c.1, by omega⟩,
              (splitFirstEquiv k (2 * m - c) (by omega)).symm ((u₁, d'), rest)⟩), κ) *
            star (v_pre ((S.lvl .one (h₀ + f) v₂, mem), (ref, ⟨⟨c.1, by omega⟩,
              (splitFirstEquiv k (2 * m - c) (by omega)).symm ((u₂, d'), rest)⟩), κ)) else 0) = _ :=
        fun _ _ _ κ _ _ => by
          split_ifs with hκ
          · rfl
          · rw [hblank _ hκ, zero_mul]
      let F0 (d' : TC.Dat k) (mem : P.Mem) (ref : LC.Ref k) (sr : SupRem k m)
          (κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) : ℂ :=
        if κ i = none then
          (if hc : 1 ≤ sr.1.1 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            v_pre ((S.lvl .one (h₀ + f) v₁, mem), (ref, ⟨⟨sr.1.1 - 1, by omega⟩,
              (splitFirstEquiv k (2 * m - (sr.1.1 - 1)) (by omega)).symm
                ((u₁, d'), (by omega : 2 * m - sr.1 = 2 * m - (sr.1.1 - 1) - 1) ▸ sr.2)⟩), κ) else 0) *
          star (if hc : 1 ≤ sr.1.1 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            v_pre ((S.lvl .one (h₀ + f) v₂, mem), (ref, ⟨⟨sr.1.1 - 1, by omega⟩,
              (splitFirstEquiv k (2 * m - (sr.1.1 - 1)) (by omega)).symm
                ((u₂, d'), (by omega : 2 * m - sr.1 = 2 * m - (sr.1.1 - 1) - 1) ▸ sr.2)⟩), κ) else 0)
        else 0
      calc _ = ∑ d', ∑ mem, ∑ ref, ∑ κ, ∑ sr : SupRem k m, F0 d' mem ref sr κ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ d', ∑ mem, ∑ ref, ∑ κ, ∑ c : Fin m,
              ∑ rest : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c - 1),
                ((2⁻¹ : ℝ) : ℂ) * (v_pre ((S.lvl .one (h₀ + f) v₁, mem), (ref, ⟨⟨c.1, by omega⟩,
                  (splitFirstEquiv k (2 * m - c) (by omega)).symm ((u₁, d'), rest)⟩), κ) *
                star (v_pre ((S.lvl .one (h₀ + f) v₂, mem), (ref, ⟨⟨c.1, by omega⟩,
                  (splitFirstEquiv k (2 * m - c) (by omega)).symm ((u₂, d'), rest)⟩), κ))) := by
            refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun mem _ =>
              Finset.sum_congr rfl fun ref _ => Finset.sum_congr rfl fun κ _ => ?_
            rw [Fintype.sum_sigma, Fin.sum_univ_succ]
            simp only [F0, Fin.val_zero, show ¬ (1 ≤ 0) by omega,
              dite_false, zero_mul, mul_zero, ite_self, Finset.sum_const_zero, zero_add]
            refine Finset.sum_congr (M := ℂ) rfl fun c _ => ?_
            have hsub : (⟨c.succ.1 - 1, by omega⟩ : Fin (m + 1)) = ⟨c.1, by omega⟩ := Fin.ext (by simp)
            simp only [Fin.val_succ, show 1 ≤ c.1 + 1 by omega, dite_true, Nat.add_sub_cancel]
            have hn_eq : 2 * m - c.1 - 1 = 2 * m - (c.1 + 1) := by omega
            have hsub_eq : ∀ {a b : ℕ} (h : a = b) (ha : a < m + 1) (hb : b < m + 1)
                (h1a : 1 ≤ 2 * m - a) (h1b : 1 ≤ 2 * m - b) (p : TC.Dat k × TC.Dat k)
                (x : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - a - 1))
                (y : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - b - 1)),
                x ≍ y →
                (⟨⟨a, ha⟩, (splitFirstEquiv k (2 * m - a) h1a).symm (p, x)⟩ : SupRem k m) =
                ⟨⟨b, hb⟩, (splitFirstEquiv k (2 * m - b) h1b).symm (p, y)⟩ := by
              rintro a _ rfl ha hb h1a h1b p x y hxy; cases hxy; rfl
            refine (Equiv.sum_comp (Equiv.cast (congrArg (QIT.TensorPower (TC.Dat k × TC.Dat k)) hn_eq)) _).symm.trans ?_
            refine Finset.sum_congr rfl fun rest _ => ?_
            have hcast : ∀ {a b d : ℕ} (h : a = b) (g : b = d)
                (x : QIT.TensorPower (TC.Dat k × TC.Dat k) a),
                (g ▸ (Equiv.cast (congrArg (QIT.TensorPower (TC.Dat k × TC.Dat k)) h) x) :
                  QIT.TensorPower (TC.Dat k × TC.Dat k) d) ≍ x := by
              rintro _ _ _ rfl rfl x
              rfl
            have hg : 2 * m - (c.1 + 1) = 2 * m - (c.1 + 1 - 1) - 1 := by omega
            have hv1 := congrArg (fun z : SupRem k m => v_pre ((S.lvl .one (h₀ + f) v₁, mem), (ref, z), κ))
              (hsub_eq (Nat.add_sub_cancel c.1 1) (by omega) (by omega) (by omega) (by omega) (u₁, d')
                _ rest (hcast hn_eq hg rest))
            have hv2 := congrArg (fun z : SupRem k m => v_pre ((S.lvl .one (h₀ + f) v₂, mem), (ref, z), κ))
              (hsub_eq (Nat.add_sub_cancel c.1 1) (by omega) (by omega) (by omega) (by omega) (u₂, d')
                _ rest (hcast hn_eq hg rest))
            have hmul (x y : ℂ) :
                ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * x * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * y) =
                  ((2⁻¹ : ℝ) : ℂ) * (x * star y) := by
              rw [star_mul', ← hsq2]
              ring
            split_ifs with hκ
            · rw [hmul]
              exact congrArg (fun w : ℂ => ((2⁻¹ : ℝ) : ℂ) * w)
                (congrArg₂ (· * ·) hv1 (congrArg star hv2))
            · rw [hblank _ hκ, zero_mul, mul_zero]
        _ = _ := by
            simp_rw [← Finset.mul_sum]; congr 1
            have hswap_d : ∀ (F : TC.Dat k → P.Mem → LC.Ref k → TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) →
                Fin m → ℂ),
                ∑ d', ∑ mem, ∑ ref, ∑ κ, ∑ c, F d' mem ref κ c =
                ∑ c, ∑ mem, ∑ ref, ∑ κ, ∑ d', F d' mem ref κ c := fun F => by
              calc ∑ d', ∑ mem, ∑ ref, ∑ κ, ∑ c, F d' mem ref κ c
                  = ∑ mem, ∑ d', ∑ ref, ∑ κ, ∑ c, F d' mem ref κ c := Finset.sum_comm
                _ = ∑ mem, ∑ ref, ∑ d', ∑ κ, ∑ c, F d' mem ref κ c :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ mem, ∑ ref, ∑ κ, ∑ d', ∑ c, F d' mem ref κ c :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ mem, ∑ ref, ∑ κ, ∑ c, ∑ d', F d' mem ref κ c :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ mem, ∑ ref, ∑ c, ∑ κ, ∑ d', F d' mem ref κ c :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ mem, ∑ c, ∑ ref, ∑ κ, ∑ d', F d' mem ref κ c :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ c, ∑ mem, ∑ ref, ∑ κ, ∑ d', F d' mem ref κ c := Finset.sum_comm
            exact hswap_d fun d' mem ref κ c =>
              ∑ rest : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c - 1),
                v_pre ((S.lvl .one (h₀ + f) v₁, mem), (ref, ⟨⟨c.1, by omega⟩,
                  (splitFirstEquiv k (2 * m - c) (by omega)).symm ((u₁, d'), rest)⟩), κ) *
                star (v_pre ((S.lvl .one (h₀ + f) v₂, mem), (ref, ⟨⟨c.1, by omega⟩,
                  (splitFirstEquiv k (2 * m - c) (by omega)).symm ((u₂, d'), rest)⟩), κ))
    exact hcons_sum
  · have hne : h₀ + 1 ≠ h₀ := by fin_cases h₀ <;> decide
    have hstep1 : ∀ d' mem ref sr κ,
        (if κ i = none then
          (supA_slots P S p h₀ θ m i *ᵥ v_pre) ((S.lvl .zero (h₀ + 1) d', mem), (ref, sr), Function.update κ i (some (.inl (.ord f u₁ v₁)))) *
          star ((supA_slots P S p h₀ θ m i *ᵥ v_pre) ((S.lvl .zero (h₀ + 1) d', mem), (ref, sr), Function.update κ i (some (.inl (.ord f u₂ v₂)))))
        else 0) =
        (if κ i = none then
          (LC.amp2 k * (LC.gate2 θ.U (h₀ + 1) d' u₁ * v_pre ((S.lvl .one (h₀ + 1 + f) v₁, mem), (ref, sr), κ))) *
          star (LC.amp2 k * (LC.gate2 θ.U (h₀ + 1) d' u₂ * v_pre ((S.lvl .one (h₀ + 1 + f) v₂, mem), (ref, sr), κ)))
        else 0) := fun d' mem ref ⟨c, rem⟩ κ => by
      by_cases hκ : κ i = none
      · rw [if_pos hκ, if_pos hκ, hact_lvl _ _ .zero (h₀ + 1) d' mem ref c rem κ hκ,
          hact_lvl _ _ .zero (h₀ + 1) d' mem ref c rem κ hκ]; simp [hne]
      · rw [if_neg hκ, if_neg hκ]
    simp_rw [hstep1, hp1_def]
    have hdrop : ∀ (mem : P.Mem) (ref : LC.Ref k) (c : Fin m)
        (rem : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c))
        (κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
        (if κ i = none then v_pre ((S.lvl .one (h₀ + 1 + f) v₁, mem), (ref, ⟨⟨c.1, by omega⟩, rem⟩), κ) *
          star (v_pre ((S.lvl .one (h₀ + 1 + f) v₂, mem), (ref, ⟨⟨c.1, by omega⟩, rem⟩), κ)) else 0) = _ :=
      fun _ _ _ _ κ => by
        split_ifs with hκ
        · rfl
        · rw [hblank _ hκ, zero_mul]
    calc ∑ d' : TC.Dat k, ∑ mem, ∑ ref, ∑ sr : SupRem k m, ∑ κ,
            (if κ i = none then
              (LC.amp2 k * (LC.gate2 θ.U (h₀ + 1) d' u₁ * v_pre ((S.lvl .one (h₀ + 1 + f) v₁, mem), (ref, sr), κ))) *
              star (LC.amp2 k * (LC.gate2 θ.U (h₀ + 1) d' u₂ * v_pre ((S.lvl .one (h₀ + 1 + f) v₂, mem), (ref, sr), κ)))
            else 0)
        = ∑ mem, ∑ ref, ∑ sr : SupRem k m, ∑ κ,
            (LC.amp2 k * star (LC.amp2 k)) *
            (∑ d', LC.gate2 θ.U (h₀ + 1) d' u₁ * star (LC.gate2 θ.U (h₀ + 1) d' u₂)) *
            (if κ i = none then v_pre ((S.lvl .one (h₀ + 1 + f) v₁, mem), (ref, sr), κ) *
              star (v_pre ((S.lvl .one (h₀ + 1 + f) v₂, mem), (ref, sr), κ)) else 0) := by
          have hinner : ∀ (mem : P.Mem) (ref : LC.Ref k) (sr : SupRem k m)
              (κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
              (∑ d' : TC.Dat k,
                if κ i = none then
                  (LC.amp2 k * (LC.gate2 θ.U (h₀ + 1) d' u₁ * v_pre ((S.lvl .one (h₀ + 1 + f) v₁, mem), (ref, sr), κ))) *
                  star (LC.amp2 k * (LC.gate2 θ.U (h₀ + 1) d' u₂ * v_pre ((S.lvl .one (h₀ + 1 + f) v₂, mem), (ref, sr), κ)))
                else 0) =
              (LC.amp2 k * star (LC.amp2 k)) *
                (∑ d' : TC.Dat k, LC.gate2 θ.U (h₀ + 1) d' u₁ * star (LC.gate2 θ.U (h₀ + 1) d' u₂)) *
                (if κ i = none then
                  v_pre ((S.lvl .one (h₀ + 1 + f) v₁, mem), (ref, sr), κ) *
                    star (v_pre ((S.lvl .one (h₀ + 1 + f) v₂, mem), (ref, sr), κ))
                else 0) := fun mem ref sr κ => by
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d' _ => ?_
            split_ifs <;> simp [star_mul'] <;> ring
          refine Eq.trans ?_ (Finset.sum_congr rfl fun mem _ => Finset.sum_congr rfl fun ref _ =>
              Finset.sum_congr rfl fun sr _ => Finset.sum_congr rfl fun κ _ => hinner mem ref sr κ)
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]
      _ = _ := by
          simp_rw [hamp, hU_id, ← Finset.mul_sum]
          rw [mul_assoc]
          refine congrArg (((2 * 2 ^ k : ℝ) : ℂ)⁻¹ * ·) (congrArg ((if u₁ = u₂ then (1 : ℂ) else 0) * ·) ?_)
          have hsr_m : ∀ mem ref κ,
              ∑ sr : SupRem k m, (if κ i = none then
                v_pre ((S.lvl .one (h₀ + 1 + f) v₁, mem), (ref, sr), κ) *
                  star (v_pre ((S.lvl .one (h₀ + 1 + f) v₂, mem), (ref, sr), κ)) else 0) =
              ∑ c : Fin m, ∑ rem : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c),
                v_pre ((S.lvl .one (h₀ + 1 + f) v₁, mem), (ref, ⟨⟨c.1, by omega⟩, rem⟩), κ) *
                  star (v_pre ((S.lvl .one (h₀ + 1 + f) v₂, mem), (ref, ⟨⟨c.1, by omega⟩, rem⟩), κ)) := fun mem ref κ => by
            rw [Fintype.sum_sigma, Fin.sum_univ_castSucc]
            have hlast0 : ∑ rem : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - (Fin.last m)),
                (if κ i = none then
                  v_pre ((S.lvl .one (h₀ + 1 + f) v₁, mem), (ref, ⟨Fin.last m, rem⟩), κ) *
                    star (v_pre ((S.lvl .one (h₀ + 1 + f) v₂, mem), (ref, ⟨Fin.last m, rem⟩), κ)) else 0) = 0 :=
              Finset.sum_eq_zero fun rem _ => by
                split_ifs with hκ
                · by_cases hv : v_pre ((S.lvl .one (h₀ + 1 + f) v₁, mem), (ref, ⟨Fin.last m, rem⟩), κ) = 0
                  · simp [hv]
                  · have := hsupp_c _ hv; simp at this
                · rfl
            rw [hlast0, add_zero]
            exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun rem _ => hdrop mem ref c rem κ
          have h1 : ∑ mem : P.Mem, ∑ ref : LC.Ref k, ∑ sr : SupRem k m, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
                (if κ i = none then
                  v_pre ((S.lvl .one (h₀ + 1 + f) v₁, mem), (ref, sr), κ) *
                    star (v_pre ((S.lvl .one (h₀ + 1 + f) v₂, mem), (ref, sr), κ)) else 0) =
              ∑ mem, ∑ ref, ∑ κ, ∑ c : Fin m, ∑ rem : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c),
                v_pre ((S.lvl .one (h₀ + 1 + f) v₁, mem), (ref, ⟨⟨c.1, by omega⟩, rem⟩), κ) *
                  star (v_pre ((S.lvl .one (h₀ + 1 + f) v₂, mem), (ref, ⟨⟨c.1, by omega⟩, rem⟩), κ)) := by
            refine Finset.sum_congr rfl fun mem _ => Finset.sum_congr rfl fun ref _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun κ _ => hsr_m mem ref κ
          have hswap_c : ∀ (F : P.Mem → LC.Ref k → TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) → Fin m → ℂ),
              ∑ mem, ∑ ref, ∑ κ, ∑ c, F mem ref κ c = ∑ c, ∑ mem, ∑ ref, ∑ κ, F mem ref κ c := fun F => by
            calc ∑ mem, ∑ ref, ∑ κ, ∑ c, F mem ref κ c
                = ∑ mem, ∑ ref, ∑ c, ∑ κ, F mem ref κ c :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ mem, ∑ c, ∑ ref, ∑ κ, F mem ref κ c :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ c, ∑ mem, ∑ ref, ∑ κ, F mem ref κ c := Finset.sum_comm
          exact h1.trans (hswap_c fun mem ref κ c =>
            ∑ rem : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c),
              v_pre ((S.lvl .one (h₀ + 1 + f) v₁, mem), (ref, ⟨⟨c.1, Nat.lt_succ_of_lt c.2⟩, rem⟩), κ) *
                star (v_pre ((S.lvl .one (h₀ + 1 + f) v₂, mem), (ref, ⟨⟨c.1, Nat.lt_succ_of_lt c.2⟩, rem⟩), κ)))


open Classical in
set_option maxHeartbeats 3600000 in
theorem supA_pairState_hone (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k) (m : ℕ)
    {i : Fin P.L} {v_pre : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hblank : ∀ ω, ω.2.2 i ≠ none → v_pre ω = 0)
    (f : Fin 2) (u₁ v₁ u₂ v₂ : TC.Dat k)
    (hamp : LC.amp2 k * star (LC.amp2 k) = ((2 * 2 ^ k : ℝ) : ℂ)⁻¹)
    (hp_sq : (Real.sqrt (1 - p) : ℂ) * star (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ))
    (hG_id : ∀ (h' : Fin 2) (a₁ a₂ : TC.Dat k),
      ∑ d' : TC.Dat k, (LC.gate2 θ.G h')ᴴ d' a₁ * star ((LC.gate2 θ.G h')ᴴ d' a₂) =
        if a₁ = a₂ then 1 else 0)
    (hact_lvl : ∀ (u v_d : TC.Dat k) (x' : TC.Path) (h' : Fin 2) (d' : TC.Dat k)
      (mem : P.Mem) (ref : LC.Ref k) (c : Fin (m + 1))
      (rem : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c))
      (κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)), κ i = none →
      (supA_slots P S p h₀ θ m i *ᵥ v_pre)
        ((S.lvl x' h' d', mem), (ref, ⟨c, rem⟩), Function.update κ i (some (.inl (.ord f u v_d)))) =
      match x' with
      | .one => LC.amp2 k * (Real.sqrt (1 - p) : ℂ) *
          ((LC.gate2 θ.G h')ᴴ d' v_d * v_pre ((S.lvl .zero (h' + f) u, mem), (ref, ⟨c, rem⟩), κ))
      | .zero =>
          if h' = h₀ then
            if hc : 1 ≤ c.1 then
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                v_pre ((S.lvl .one (h₀ + f) v_d, mem), (ref, ⟨⟨c.1 - 1, by omega⟩,
                  (splitFirstEquiv k (2 * m - (c.1 - 1)) (by omega)).symm
                    ((u, d'), (by omega : 2 * m - c = 2 * m - (c.1 - 1) - 1) ▸ rem)⟩), κ)
            else 0
          else
            LC.amp2 k * (LC.gate2 θ.U h' d' u *
              v_pre ((S.lvl .one (h' + f) v_d, mem), (ref, ⟨c, rem⟩), κ))
      | .bot => 0) :
    ∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ mem : P.Mem, ∑ ref : LC.Ref k, ∑ sr : SupRem k m,
        ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          (if κ i = none then
            (supA_slots P S p h₀ θ m i *ᵥ v_pre) ((S.lvl .one h' d', mem), (ref, sr), Function.update κ i (some (.inl (.ord f u₁ v₁)))) *
            star ((supA_slots P S p h₀ θ m i *ᵥ v_pre) ((S.lvl .one h' d', mem), (ref, sr), Function.update κ i (some (.inl (.ord f u₂ v₂)))))
          else 0) =
      (((2 * 2 ^ k : ℝ) : ℂ)⁻¹ • (((1 - p : ℝ) : ℂ) •
        (pathState P S .zero (fun _ => 1) v_pre ⊗ₖ (1 : CMatrix (TC.Dat k))))) (u₁, v₁) (u₂, v₂) := by
  have hstep_one : ∀ h' d' mem ref sr κ,
      (if κ i = none then
        (supA_slots P S p h₀ θ m i *ᵥ v_pre) ((S.lvl .one h' d', mem), (ref, sr), Function.update κ i (some (.inl (.ord f u₁ v₁)))) *
        star ((supA_slots P S p h₀ θ m i *ᵥ v_pre) ((S.lvl .one h' d', mem), (ref, sr), Function.update κ i (some (.inl (.ord f u₂ v₂)))))
      else 0) =
      (if κ i = none then
        (LC.amp2 k * (Real.sqrt (1 - p) : ℂ) * ((LC.gate2 θ.G h')ᴴ d' v₁ * v_pre ((S.lvl .zero (h' + f) u₁, mem), (ref, sr), κ))) *
        star (LC.amp2 k * (Real.sqrt (1 - p) : ℂ) * ((LC.gate2 θ.G h')ᴴ d' v₂ * v_pre ((S.lvl .zero (h' + f) u₂, mem), (ref, sr), κ)))
      else 0) := fun h' d' mem ref ⟨c, rem⟩ κ => by
    by_cases hκ : κ i = none
    · rw [if_pos hκ, if_pos hκ, hact_lvl _ _ .one h' d' mem ref c rem κ hκ,
        hact_lvl _ _ .one h' d' mem ref c rem κ hκ]
    · rw [if_neg hκ, if_neg hκ]
  have hdrop : ∀ (h' : Fin 2) (mem : P.Mem) (ref : LC.Ref k) (sr : SupRem k m)
      (κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
      (if κ i = none then
        v_pre ((S.lvl .zero (h' + f) u₁, mem), (ref, sr), κ) *
          star (v_pre ((S.lvl .zero (h' + f) u₂, mem), (ref, sr), κ))
      else 0) =
      v_pre ((S.lvl .zero (h' + f) u₁, mem), (ref, sr), κ) *
        star (v_pre ((S.lvl .zero (h' + f) u₂, mem), (ref, sr), κ)) := fun _ _ _ _ κ => by
    split_ifs with hκ
    · rfl
    · rw [hblank _ hκ, zero_mul]
  have hinner : ∀ (h' : Fin 2) (mem : P.Mem) (ref : LC.Ref k) (sr : SupRem k m)
      (κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
      ∑ d' : TC.Dat k, (if κ i = none then
        (LC.amp2 k * (Real.sqrt (1 - p) : ℂ) * ((LC.gate2 θ.G h')ᴴ d' v₁ * v_pre ((S.lvl .zero (h' + f) u₁, mem), (ref, sr), κ))) *
        star (LC.amp2 k * (Real.sqrt (1 - p) : ℂ) * ((LC.gate2 θ.G h')ᴴ d' v₂ * v_pre ((S.lvl .zero (h' + f) u₂, mem), (ref, sr), κ)))
      else 0) =
      (LC.amp2 k * star (LC.amp2 k)) * ((Real.sqrt (1 - p) : ℂ) * star (Real.sqrt (1 - p) : ℂ)) *
        (∑ d' : TC.Dat k, (LC.gate2 θ.G h')ᴴ d' v₁ * star ((LC.gate2 θ.G h')ᴴ d' v₂)) *
        (v_pre ((S.lvl .zero (h' + f) u₁, mem), (ref, sr), κ) *
          star (v_pre ((S.lvl .zero (h' + f) u₂, mem), (ref, sr), κ))) := fun h' mem ref sr κ => by
    rw [show (∑ d', _) = ∑ d', (LC.amp2 k * star (LC.amp2 k)) * ((Real.sqrt (1 - p) : ℂ) * star (Real.sqrt (1 - p) : ℂ)) *
        ((LC.gate2 θ.G h')ᴴ d' v₁ * star ((LC.gate2 θ.G h')ᴴ d' v₂)) *
        (if κ i = none then v_pre ((S.lvl .zero (h' + f) u₁, mem), (ref, sr), κ) *
          star (v_pre ((S.lvl .zero (h' + f) u₂, mem), (ref, sr), κ)) else 0) from
      Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp [star_mul'] <;> ring]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hdrop]
  simp_rw [hstep_one]
  simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul,
    pathState, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.sum_apply, Matrix.of_apply]
  calc ∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ mem, ∑ ref, ∑ sr, ∑ κ,
          (if κ i = none then
            (LC.amp2 k * (Real.sqrt (1 - p) : ℂ) * ((LC.gate2 θ.G h')ᴴ d' v₁ * v_pre ((S.lvl .zero (h' + f) u₁, mem), (ref, sr), κ))) *
            star (LC.amp2 k * (Real.sqrt (1 - p) : ℂ) * ((LC.gate2 θ.G h')ᴴ d' v₂ * v_pre ((S.lvl .zero (h' + f) u₂, mem), (ref, sr), κ)))
          else 0)
      = ∑ h' : Fin 2, ∑ mem, ∑ ref, ∑ sr, ∑ κ,
          (LC.amp2 k * star (LC.amp2 k)) * ((Real.sqrt (1 - p) : ℂ) * star (Real.sqrt (1 - p) : ℂ)) *
          (∑ d' : TC.Dat k, (LC.gate2 θ.G h')ᴴ d' v₁ * star ((LC.gate2 θ.G h')ᴴ d' v₂)) *
          (v_pre ((S.lvl .zero (h' + f) u₁, mem), (ref, sr), κ) *
            star (v_pre ((S.lvl .zero (h' + f) u₂, mem), (ref, sr), κ))) := by
        refine Finset.sum_congr rfl fun h' _ => ?_
        refine Eq.trans ?_ (Finset.sum_congr rfl fun mem _ => Finset.sum_congr rfl fun ref _ =>
            Finset.sum_congr rfl fun sr _ => Finset.sum_congr rfl fun κ _ => hinner h' mem ref sr κ)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
    _ = ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ * (((1 - p : ℝ) : ℂ) *
          ((∑ h : Fin 2, ∑ mem, ∑ ref, ∑ sr, ∑ κ,
            v_pre ((S.lvl .zero h u₁, mem), (ref, sr), κ) *
              star (v_pre ((S.lvl .zero h u₂, mem), (ref, sr), κ))) *
            if v₁ = v₂ then 1 else 0)) := by
        simp_rw [hamp, hp_sq, hG_id]
        simp_rw [← Finset.mul_sum]
        have hsum_shift : ∑ h' : Fin 2, ∑ mem, ∑ ref, ∑ sr, ∑ κ,
              v_pre ((S.lvl .zero (h' + f) u₁, mem), (ref, sr), κ) *
                star (v_pre ((S.lvl .zero (h' + f) u₂, mem), (ref, sr), κ)) =
            ∑ h : Fin 2, ∑ mem, ∑ ref, ∑ sr, ∑ κ,
              v_pre ((S.lvl .zero h u₁, mem), (ref, sr), κ) *
                star (v_pre ((S.lvl .zero h u₂, mem), (ref, sr), κ)) :=
          Fintype.sum_equiv (Equiv.addRight f) _ _ fun _ => rfl
        rw [hsum_shift]; ring
    _ = _ := by
        congr 2; congr 1
        refine Finset.sum_congr rfl fun h _ => ?_
        refine Finset.sum_congr rfl fun mem _ => ?_
        rw [Fintype.sum_prod_type (α₁ := LC.Ref k) (α₂ := SupRem k m)]

open Classical in
set_option maxHeartbeats 4000000 in
theorem supA_pairState_A_decomp (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k) (m : ℕ)
    (hp : p ≤ 1) {i : Fin P.L} (hi : P.pattern i = false)
    {v_pre : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hsupp_c : ∀ ω, v_pre ω ≠ 0 → (ω.2.1.2.1 : ℕ) < m)
    (hblank : ∀ ω, ω.2.2 i ≠ none → v_pre ω = 0) :
    let ψ_data (h_in : Fin 2) (c : Fin m) :
        ((TC.Dat k × P.Mem × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) ×
          QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c)) → ℂ :=
      fun q => v_pre ((S.lvl .one h_in q.1.1, q.1.2.1), (q.1.2.2.1, ⟨⟨c.1, by omega⟩, q.2⟩), q.1.2.2.2)
    let jointCons (h_in : Fin 2) : CMatrix (TC.Dat k × TC.Dat k) :=
      Matrix.of fun a b =>
        ∑ c : Fin m, ∑ mem : P.Mem, ∑ ref : LC.Ref k, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          ∑ d' : TC.Dat k, ∑ rest : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c - 1),
            v_pre ((S.lvl .one h_in a.2, mem), (ref, ⟨⟨c.1, by omega⟩,
                (splitFirstEquiv k (2 * m - c) (by omega)).symm ((a.1, d'), rest)⟩), κ) *
              star (v_pre ((S.lvl .one h_in b.2, mem), (ref, ⟨⟨c.1, by omega⟩,
                (splitFirstEquiv k (2 * m - c) (by omega)).symm ((b.1, d'), rest)⟩), κ))
    let path1 (h_in : Fin 2) : CMatrix (TC.Dat k) :=
      Matrix.of fun v₁ v₂ =>
        ∑ c : Fin m, ∑ mem : P.Mem, ∑ ref : LC.Ref k, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          ∑ rem : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c),
            v_pre ((S.lvl .one h_in v₁, mem), (ref, ⟨⟨c.1, by omega⟩, rem⟩), κ) *
              star (v_pre ((S.lvl .one h_in v₂, mem), (ref, ⟨⟨c.1, by omega⟩, rem⟩), κ))
    let P_zero : CMatrix (TC.Dat k × TC.Dat k) :=
      ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ • (((1 - p : ℝ) : ℂ) •
        (pathState P S .zero (fun _ => 1) v_pre ⊗ₖ (1 : CMatrix (TC.Dat k))))
    P_zero.PosSemidef ∧
    (∀ h_in : Fin 2, (jointCons h_in).PosSemidef) ∧
    (∀ h_in : Fin 2, ∀ (φ : TC.Dat k → ℂ),
      let ψ_phi (c : Fin m) :
          ((P.Mem × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) ×
            QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c)) → ℂ :=
        fun q => ∑ v_d : TC.Dat k, star (φ v_d) * ψ_data h_in c ((v_d, q.1), q.2)
      ∀ α : CMatrix (TC.Dat k),
        ((α ⊗ₖ Matrix.vecMulVec φ (star φ)) * jointCons h_in).trace = (α * reserveState ψ_phi).trace ∧
        ((α ⊗ₖ Matrix.vecMulVec φ (star φ)) *
          ((((2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ • ((1 : CMatrix (TC.Dat k)) ⊗ₖ path1 h_in))).trace =
          (α * ((((reserveMass ψ_phi / ((2 : ℝ) ^ k : ℝ)) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)))).trace) ∧
    (∀ f : Fin 2,
      pairState P i f (supA_slots P S p h₀ θ m i *ᵥ v_pre) =
        P_zero +
        ((2⁻¹ : ℝ) : ℂ) • jointCons (h₀ + f) +
        ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ • ((1 : CMatrix (TC.Dat k)) ⊗ₖ path1 (h₀ + 1 + f))) := by
  classical
  intro ψ_data jointCons path1 P_zero
  have hP_zero_psd : P_zero.PosSemidef := by
    have hps0 : (pathState P S .zero (fun _ => 1) v_pre).PosSemidef := by
      have : pathState P S .zero (fun _ => 1) v_pre =
          ∑ h : Fin 2, ∑ mem : P.Mem, ∑ ref : LC.Ref k × SupRem k m, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            Matrix.vecMulVec (fun d => v_pre ((S.lvl .zero h d, mem), ref, κ))
              (star fun d => v_pre ((S.lvl .zero h d, mem), ref, κ)) := by
        ext d₁ d₂; simp only [pathState, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
          Matrix.sum_apply, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      rw [this]; exact Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_sum _ fun _ _ =>
        Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_sum _ fun _ _ =>
          Matrix.posSemidef_vecMulVec_self_star _
    exact (hps0.kronecker Matrix.PosSemidef.one).smul (Complex.zero_le_real.2 (sub_nonneg.2 hp))
      |>.smul (by rw [← Complex.ofReal_inv]; exact Complex.zero_le_real.2 (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 2 * 2 ^ k)))
  have hjc_psd : ∀ h_in : Fin 2, (jointCons h_in).PosSemidef := fun h_in => by
    have heq : jointCons h_in =
        ∑ c : Fin m, ∑ mem : P.Mem, ∑ ref : LC.Ref k, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          ∑ d' : TC.Dat k, ∑ rest : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c - 1),
            Matrix.vecMulVec (fun a : TC.Dat k × TC.Dat k =>
                v_pre ((S.lvl .one h_in a.2, mem), (ref, ⟨⟨c.1, by omega⟩,
                  (splitFirstEquiv k (2 * m - c) (by omega)).symm ((a.1, d'), rest)⟩), κ))
              (star fun a : TC.Dat k × TC.Dat k =>
                v_pre ((S.lvl .one h_in a.2, mem), (ref, ⟨⟨c.1, by omega⟩,
                  (splitFirstEquiv k (2 * m - c) (by omega)).symm ((a.1, d'), rest)⟩), κ)) := by
      ext a b; simp [jointCons, Matrix.sum_apply, Matrix.vecMulVec_apply]
    rw [heq]
    exact Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_sum _ fun _ _ =>
      Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_sum _ fun _ _ =>
      Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_sum _ fun _ _ =>
        Matrix.posSemidef_vecMulVec_self_star _
  refine ⟨hP_zero_psd, hjc_psd, fun h_in φ α => ?_, fun f => ?_⟩
  · let ψ_phi (c : Fin m) :
        ((P.Mem × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) ×
          QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c)) → ℂ :=
      fun q => ∑ v_d : TC.Dat k, star (φ v_d) * ψ_data h_in c ((v_d, q.1), q.2)
    refine ⟨?_, ?_⟩
    · have hres_eq : ∀ u₁ u₂ : TC.Dat k,
        reserveState ψ_phi u₁ u₂ =
          ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k,
            star (φ v₁) * φ v₂ * jointCons h_in (u₁, v₁) (u₂, v₂) := fun u₁ u₂ => by
        simp only [reserveState, Matrix.sum_apply, jointCons, Matrix.of_apply]
        have hsec : ∀ c : Fin m,
            nextRetainedState (2 * m - c) (by omega) (ψ_phi c) u₁ u₂ =
            ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k, star (φ v₁) * φ v₂ *
              ∑ mem : P.Mem, ∑ ref : LC.Ref k, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
                ∑ d' : TC.Dat k, ∑ rest : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c - 1),
                  v_pre ((S.lvl .one h_in v₁, mem), (ref, ⟨⟨c.1, by omega⟩,
                      (splitFirstEquiv k (2 * m - c) (by omega)).symm ((u₁, d'), rest)⟩), κ) *
                    star (v_pre ((S.lvl .one h_in v₂, mem), (ref, ⟨⟨c.1, by omega⟩,
                      (splitFirstEquiv k (2 * m - c) (by omega)).symm ((u₂, d'), rest)⟩), κ)) := fun c => by
          rw [nextRetainedState_entry (2 * m - c) (by omega) (ψ_phi c) u₁ u₂]
          simp only [ψ_phi, ψ_data, star_sum, star_mul', star_star]
          rw [Fintype.sum_prod_type (α₁ := P.Mem)]
          simp_rw [Fintype.sum_prod_type (α₁ := LC.Ref k) (α₂ := TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))]
          have hpull_gen : ∀ (f g : TC.Dat k → ℂ),
              (∑ v₁ : TC.Dat k, star (φ v₁) * f v₁) * (∑ v₂ : TC.Dat k, star (g v₂) * φ v₂) =
              ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k, star (φ v₁) * φ v₂ * (f v₁ * star (g v₂)) := by
            intro f g; rw [Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          have hpull_gen' : ∀ (f g : TC.Dat k → ℂ),
              (∑ v₁ : TC.Dat k, star (f v₁) * φ v₁) * (∑ v₂ : TC.Dat k, star (φ v₂) * g v₂) =
              ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k, star (φ v₂) * φ v₁ * (g v₂ * star (f v₁)) := by
            intro f g; rw [Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          have hswap1 : ∀ {α : Type} [Fintype α] (F : α → TC.Dat k → TC.Dat k → ℂ),
              ∑ a : α, ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k, F a v₁ v₂ =
              ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k, ∑ a : α, F a v₁ v₂ := by
            intro α _ F
            trans ∑ a, ∑ v₁, ∑ v₂, F a v₁ v₂; · rfl
            trans ∑ v₁, ∑ a, ∑ v₂, F a v₁ v₂; · exact Finset.sum_comm
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          have hterm_eq : ∀ (mem : P.Mem) (ref : LC.Ref k) (κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))
              (d' : TC.Dat k) (rest : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c - 1)),
              (∑ v₁ : TC.Dat k, star (φ v₁) * v_pre ((S.lvl .one h_in v₁, mem), (ref, ⟨⟨c.1, by omega⟩,
                  (splitFirstEquiv k (2 * m - c) (by omega)).symm ((u₁, d'), rest)⟩), κ)) *
              (∑ v₂ : TC.Dat k, star (v_pre ((S.lvl .one h_in v₂, mem), (ref, ⟨⟨c.1, by omega⟩,
                  (splitFirstEquiv k (2 * m - c) (by omega)).symm ((u₂, d'), rest)⟩), κ)) * φ v₂) =
              ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k, star (φ v₁) * φ v₂ *
                (v_pre ((S.lvl .one h_in v₁, mem), (ref, ⟨⟨c.1, by omega⟩,
                  (splitFirstEquiv k (2 * m - c) (by omega)).symm ((u₁, d'), rest)⟩), κ) *
                star (v_pre ((S.lvl .one h_in v₂, mem), (ref, ⟨⟨c.1, by omega⟩,
                  (splitFirstEquiv k (2 * m - c) (by omega)).symm ((u₂, d'), rest)⟩), κ))) := by
            intro mem ref κ d' rest; exact hpull_gen _ _
          let term (mem : P.Mem) (ref : LC.Ref k) (κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))
              (d' : TC.Dat k) (rest : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c - 1))
              (v₁ v₂ : TC.Dat k) : ℂ :=
            star (φ v₁) * φ v₂ *
              (v_pre ((S.lvl .one h_in v₁, mem), (ref, ⟨⟨c.1, by omega⟩,
                  (splitFirstEquiv k (2 * m - c) (by omega)).symm ((u₁, d'), rest)⟩), κ) *
              star (v_pre ((S.lvl .one h_in v₂, mem), (ref, ⟨⟨c.1, by omega⟩,
                  (splitFirstEquiv k (2 * m - c) (by omega)).symm ((u₂, d'), rest)⟩), κ)))
          have hc_lt : c.1 < m + 1 := Nat.lt_succ_of_lt c.2
          have hcm1 : 1 ≤ 2 * m - c.1 := by omega
          have hcalc : ∑ mem : P.Mem, ∑ ref : LC.Ref k, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k), ∑ d' : TC.Dat k,
                    ∑ rest : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c - 1),
                      (∑ v₁ : TC.Dat k, star (φ v₁) * v_pre ((S.lvl .one h_in v₁, mem), (ref, ⟨⟨c.1, hc_lt⟩,
                          (splitFirstEquiv k (2 * m - c) hcm1).symm ((u₁, d'), rest)⟩), κ)) *
                      (∑ v₂ : TC.Dat k, star (v_pre ((S.lvl .one h_in v₂, mem), (ref, ⟨⟨c.1, hc_lt⟩,
                          (splitFirstEquiv k (2 * m - c) hcm1).symm ((u₂, d'), rest)⟩), κ)) * φ v₂) =
                  ∑ v₁, ∑ v₂, star (φ v₁) * φ v₂ * ∑ mem, ∑ ref, ∑ κ, ∑ d', ∑ rest,
                    v_pre ((S.lvl .one h_in v₁, mem), (ref, ⟨⟨c.1, hc_lt⟩,
                        (splitFirstEquiv k (2 * m - c) hcm1).symm ((u₁, d'), rest)⟩), κ) *
                    star (v_pre ((S.lvl .one h_in v₂, mem), (ref, ⟨⟨c.1, hc_lt⟩,
                        (splitFirstEquiv k (2 * m - c) hcm1).symm ((u₂, d'), rest)⟩), κ)) := by
            calc _ = ∑ mem, ∑ ref, ∑ κ, ∑ d', ∑ rest, ∑ v₁, ∑ v₂, term mem ref κ d' rest v₁ v₂ :=
                    Finset.sum_congr rfl fun mem _ => Finset.sum_congr rfl fun ref _ =>
                      Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun d' _ =>
                      Finset.sum_congr rfl fun rest _ => hterm_eq mem ref κ d' rest
                _ = ∑ mem, ∑ ref, ∑ κ, ∑ v₁, ∑ v₂, ∑ d', ∑ rest, term mem ref κ d' rest v₁ v₂ :=
                    Finset.sum_congr rfl fun mem _ => Finset.sum_congr rfl fun ref _ =>
                      Finset.sum_congr rfl fun κ _ =>
                        (Finset.sum_congr rfl fun d' _ => hswap1 (fun rest v₁ v₂ => term mem ref κ d' rest v₁ v₂)).trans
                          (hswap1 fun d' v₁ v₂ => ∑ rest, term mem ref κ d' rest v₁ v₂)
                _ = ∑ v₁, ∑ v₂, ∑ mem, ∑ ref, ∑ κ, ∑ d', ∑ rest, term mem ref κ d' rest v₁ v₂ :=
                    (Finset.sum_congr rfl fun mem _ =>
                      (Finset.sum_congr rfl fun ref _ => hswap1 fun κ v₁ v₂ => ∑ d', ∑ rest, term mem ref κ d' rest v₁ v₂).trans
                        (hswap1 fun ref v₁ v₂ => ∑ κ, ∑ d', ∑ rest, term mem ref κ d' rest v₁ v₂)).trans
                      (hswap1 fun mem v₁ v₂ => ∑ ref, ∑ κ, ∑ d', ∑ rest, term mem ref κ d' rest v₁ v₂)
                _ = _ := by simp only [term, Finset.mul_sum]
          refine (Finset.sum_congr rfl fun mem _ => Finset.sum_congr rfl fun ref _ =>
            Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun d' _ =>
            Finset.sum_congr rfl fun rest _ => by
              congr 1; exact Finset.sum_congr rfl fun v₂ _ => by ring).trans hcalc
        simp_rw [hsec, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_comm
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      have hL : ∑ v₁, ∑ u₂, ∑ v₂, α u₁ u₂ * (φ v₁ * star (φ v₂)) * jointCons h_in (u₂, v₂) (u₁, v₁) =
          ∑ v₁, ∑ u₂, ∑ v₂, α u₁ u₂ * (star (φ v₂) * φ v₁ * jointCons h_in (u₂, v₂) (u₁, v₁)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      refine hL.trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₂ _ => ?_
      rw [Finset.sum_comm, hres_eq u₂ u₁, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
    · have hmass_eq : (reserveMass ψ_phi : ℂ) =
        ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k, star (φ v₁) * φ v₂ * path1 h_in v₁ v₂ := by
        unfold reserveMass path1
        rw [Complex.ofReal_sum]; simp_rw [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.conj_mul']
        simp only [ψ_phi, ψ_data, star_sum, star_mul', star_star, Matrix.of_apply]
        simp_rw [Fintype.sum_prod_type (α₁ := P.Mem × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
          Fintype.sum_prod_type (α₁ := P.Mem),
          Fintype.sum_prod_type (α₁ := LC.Ref k)]
        have hswap1 : ∀ {α : Type} [Fintype α] (F : α → TC.Dat k → TC.Dat k → ℂ),
            ∑ a : α, ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k, F a v₁ v₂ =
            ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k, ∑ a : α, F a v₁ v₂ := by
          intro α _ F
          trans ∑ v₁, ∑ a, ∑ v₂, F a v₁ v₂; · exact Finset.sum_comm
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        let mterm (c : Fin m) (mem : P.Mem) (ref : LC.Ref k) (κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))
            (rem : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c)) (v₁ v₂ : TC.Dat k) : ℂ :=
          star (φ v₁) * φ v₂ *
            (v_pre ((S.lvl .one h_in v₁, mem), (ref, ⟨⟨c.1, by omega⟩, rem⟩), κ) *
              star (v_pre ((S.lvl .one h_in v₂, mem), (ref, ⟨⟨c.1, by omega⟩, rem⟩), κ)))
        have hexp : ∀ (c : Fin m) (mem : P.Mem) (ref : LC.Ref k) (κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))
            (rem : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c)),
            starRingEnd ℂ (∑ v₂ : TC.Dat k, star (φ v₂) * v_pre ((S.lvl .one h_in v₂, mem), (ref, ⟨⟨c.1, by omega⟩, rem⟩), κ)) *
              (∑ v₁ : TC.Dat k, star (φ v₁) * v_pre ((S.lvl .one h_in v₁, mem), (ref, ⟨⟨c.1, by omega⟩, rem⟩), κ)) =
            ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k, mterm c mem ref κ rem v₁ v₂ := fun c mem ref κ rem => by
          rw [map_sum, Finset.sum_mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
          rw [map_mul, show starRingEnd ℂ (star (φ v₂)) = φ v₂ from star_star _,
            show starRingEnd ℂ (v_pre ((S.lvl .one h_in v₂, mem), (ref, ⟨⟨c.1, by omega⟩, rem⟩), κ)) =
              star (v_pre ((S.lvl .one h_in v₂, mem), (ref, ⟨⟨c.1, by omega⟩, rem⟩), κ)) from rfl]
          dsimp only [mterm]; ring
        have hmc : ∑ c : Fin m, ∑ mem : P.Mem, ∑ ref : LC.Ref k, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
                  ∑ rem : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c),
                    starRingEnd ℂ (∑ v₂ : TC.Dat k, star (φ v₂) * v_pre ((S.lvl .one h_in v₂, mem), (ref, ⟨⟨c.1, Nat.lt_succ_of_lt c.2⟩, rem⟩), κ)) *
                      (∑ v₁ : TC.Dat k, star (φ v₁) * v_pre ((S.lvl .one h_in v₁, mem), (ref, ⟨⟨c.1, Nat.lt_succ_of_lt c.2⟩, rem⟩), κ)) =
                ∑ v₁, ∑ v₂, star (φ v₁) * φ v₂ * ∑ c : Fin m, ∑ mem, ∑ ref, ∑ κ, ∑ rem,
                  v_pre ((S.lvl .one h_in v₁, mem), (ref, ⟨⟨c.1, Nat.lt_succ_of_lt c.2⟩, rem⟩), κ) *
                    star (v_pre ((S.lvl .one h_in v₂, mem), (ref, ⟨⟨c.1, Nat.lt_succ_of_lt c.2⟩, rem⟩), κ)) := by
          calc _ = ∑ c, ∑ mem, ∑ ref, ∑ κ, ∑ rem, ∑ v₁, ∑ v₂, mterm c mem ref κ rem v₁ v₂ :=
                  Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun mem _ =>
                    Finset.sum_congr rfl fun ref _ => Finset.sum_congr rfl fun κ _ =>
                    Finset.sum_congr rfl fun rem _ => hexp c mem ref κ rem
              _ = ∑ c, ∑ mem, ∑ ref, ∑ v₁, ∑ v₂, ∑ κ, ∑ rem, mterm c mem ref κ rem v₁ v₂ :=
                  Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun mem _ =>
                    Finset.sum_congr rfl fun ref _ =>
                      (Finset.sum_congr rfl fun κ _ => hswap1 fun rem v₁ v₂ => mterm c mem ref κ rem v₁ v₂).trans
                        (hswap1 fun κ v₁ v₂ => ∑ rem, mterm c mem ref κ rem v₁ v₂)
              _ = ∑ v₁, ∑ v₂, ∑ c, ∑ mem, ∑ ref, ∑ κ, ∑ rem, mterm c mem ref κ rem v₁ v₂ :=
                  (Finset.sum_congr rfl fun c _ =>
                    (Finset.sum_congr rfl fun mem _ => hswap1 fun ref v₁ v₂ => ∑ κ, ∑ rem, mterm c mem ref κ rem v₁ v₂).trans
                      (hswap1 fun mem v₁ v₂ => ∑ ref, ∑ κ, ∑ rem, mterm c mem ref κ rem v₁ v₂)).trans
                    (hswap1 fun c v₁ v₂ => ∑ mem, ∑ ref, ∑ κ, ∑ rem, mterm c mem ref κ rem v₁ v₂)
              _ = _ := by simp only [mterm, Finset.mul_sum]
        convert hmc
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fintype.sum_prod_type, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      calc ∑ v₁, ∑ u₂, ∑ v₂, α u₁ u₂ * (φ v₁ * star (φ v₂)) *
              (((2 : ℂ) ^ k)⁻¹ * ((if u₂ = u₁ then 1 else 0) * path1 h_in v₂ v₁))
          = ∑ v₁, ∑ v₂, α u₁ u₁ * ((2 : ℂ) ^ k)⁻¹ * (star (φ v₂) * φ v₁ * path1 h_in v₂ v₁) := by
            refine Finset.sum_congr rfl fun v₁ _ => ?_
            rw [Finset.sum_eq_single u₁]
            · exact Finset.sum_congr rfl fun v₂ _ => by simp; ring
            · intro u₂ _ hu₂; exact Finset.sum_eq_zero fun _ _ => by simp [hu₂]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = α u₁ u₁ * ((reserveMass ψ_phi : ℂ) / (2 : ℂ) ^ k) := by
            simp_rw [← Finset.mul_sum]; rw [Finset.sum_comm, hmass_eq]; ring
        _ = ∑ u₂, α u₁ u₂ * ((reserveMass ψ_phi : ℂ) / (2 : ℂ) ^ k * if u₂ = u₁ then 1 else 0) := by
            rw [Finset.sum_eq_single u₁]; · simp
            · intro u₂ _ hu₂; simp [hu₂]
            · intro h; exact absurd (Finset.mem_univ _) h
  · have hamp : LC.amp2 k * star (LC.amp2 k) = ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ := by
      rw [LC.amp2, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * 2 ^ k)]
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((2⁻¹ : ℝ) : ℂ) := by
      simp [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hp_sq : (Real.sqrt (1 - p) : ℂ) * star (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.2 hp)]
    have hU_id : ∀ (h' : Fin 2) (u₁ u₂ : TC.Dat k),
        ∑ d' : TC.Dat k, LC.gate2 θ.U h' d' u₁ * star (LC.gate2 θ.U h' d' u₂) =
          if u₁ = u₂ then 1 else 0 := fun h' u₁ u₂ => by
      have hu := congrFun (congrFun (LC.conjTranspose_gate2_mul θ.U h') u₂) u₁
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hu ⊢
      calc ∑ d', LC.gate2 θ.U h' d' u₁ * star (LC.gate2 θ.U h' d' u₂)
          = ∑ d', star (LC.gate2 θ.U h' d' u₂) * LC.gate2 θ.U h' d' u₁ :=
            Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ = if u₂ = u₁ then 1 else 0 := hu
        _ = if u₁ = u₂ then 1 else 0 := by simp [eq_comm]
    have hG_id : ∀ (h' : Fin 2) (v₁ v₂ : TC.Dat k),
        ∑ d' : TC.Dat k, (LC.gate2 θ.G h')ᴴ d' v₁ * star ((LC.gate2 θ.G h')ᴴ d' v₂) =
          if v₁ = v₂ then 1 else 0 := fun h' v₁ v₂ => by
      have hg := congrFun (congrFun (LC.gate2_mul_conjTranspose θ.G h') v₂) v₁
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hg ⊢
      calc ∑ d', (LC.gate2 θ.G h')ᴴ d' v₁ * star ((LC.gate2 θ.G h')ᴴ d' v₂)
          = ∑ d', LC.gate2 θ.G h' v₂ d' * star (LC.gate2 θ.G h' v₁ d') :=
            Finset.sum_congr rfl fun _ _ => by simp [Matrix.conjTranspose_apply, mul_comm]
        _ = if v₂ = v₁ then 1 else 0 := hg
        _ = if v₁ = v₂ then 1 else 0 := by simp [eq_comm]
    have hact_lvl : ∀ (u v_d : TC.Dat k) (x' : TC.Path) (h' : Fin 2) (d' : TC.Dat k)
        (mem : P.Mem) (ref : LC.Ref k) (c : Fin (m + 1))
        (rem : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c))
        (κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)), κ i = none →
        (supA_slots P S p h₀ θ m i *ᵥ v_pre)
          ((S.lvl x' h' d', mem), (ref, ⟨c, rem⟩), Function.update κ i (some (.inl (.ord f u v_d)))) =
        match x' with
        | .one => LC.amp2 k * (Real.sqrt (1 - p) : ℂ) *
            ((LC.gate2 θ.G h')ᴴ d' v_d * v_pre ((S.lvl .zero (h' + f) u, mem), (ref, ⟨c, rem⟩), κ))
        | .zero =>
            if h' = h₀ then
              if hc : 1 ≤ c.1 then
                ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                  v_pre ((S.lvl .one (h₀ + f) v_d, mem), (ref, ⟨⟨c.1 - 1, by omega⟩,
                    (splitFirstEquiv k (2 * m - (c.1 - 1)) (by omega)).symm
                      ((u, d'), (by omega : 2 * m - c = 2 * m - (c.1 - 1) - 1) ▸ rem)⟩), κ)
              else 0
            else
              LC.amp2 k * (LC.gate2 θ.U h' d' u *
                v_pre ((S.lvl .one (h' + f) v_d, mem), (ref, ⟨c, rem⟩), κ))
        | .bot => 0 := by
      intro u v_d x' h' d' mem ref c rem κ hκ
      have hupd0 : Function.update (Function.update κ i (some (.inl (.ord f u v_d)))) i none = κ := by
        funext q
        by_cases hq : q = i
        · subst hq; simp [hκ]
        · simp [hq]
      simp only [Matrix.mulVec, dotProduct]
      have hsum_d : ∀ (g : Fin D → SupRem k m → ℂ),
          ∑ ω', (if ω'.1.2 = mem ∧ ω'.2.1.1 = ref ∧ ω'.2.2 i = none ∧
              κ = Function.update ω'.2.2 i none then g ω'.1.1 ω'.2.1.2 else 0) * v_pre ω' =
          ∑ d : Fin D, ∑ s : SupRem k m, g d s * v_pre ((d, mem), (ref, s), κ) := fun g => by
        let emb : Fin D × SupRem k m → _ := fun q => ((q.1, mem), (ref, q.2), κ)
        have hinj : Function.Injective emb := fun a b h =>
          Prod.ext (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2.1.2) h)
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
        · rw [Finset.sum_image fun _ _ _ _ h => hinj h, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun s _ => ?_
          have hu : Function.update κ i none = κ := by
            funext q
            by_cases hq : q = i
            · subst hq; simp [hκ]
            · simp [hq]
          simp [emb, hκ, hu]
        · intro ω' _ hnot; split_ifs with hc
          · exfalso; apply hnot; refine Finset.mem_image.2 ⟨(ω'.1.1, ω'.2.1.2), Finset.mem_univ _, ?_⟩
            refine Prod.ext (Prod.ext rfl hc.1.symm) (Prod.ext (Prod.ext hc.2.1.symm rfl) ?_)
            funext q
            by_cases hq : q = i
            · subst hq; simp [emb, hc.2.2.1, hκ]
            · simpa [hq] using congrFun hc.2.2.2 q
          · exact zero_mul _
      have hsimp : (supA_slots P S p h₀ θ m i *ᵥ v_pre)
            ((S.lvl x' h' d', mem), (ref, ⟨c, rem⟩), Function.update κ i (some (.inl (.ord f u v_d)))) =
          ∑ d : Fin D, ∑ s : SupRem k m,
            (if hs_lt : s.1.1 < m then
              (if (⟨c, rem⟩ : SupRem k m) = s then supBranchNonCons S p false h₀ θ (.ord f u v_d) (S.lvl x' h' d') d else 0) +
              (if (⟨c, rem⟩ : SupRem k m) = ⟨⟨s.1.1 + 1, by omega⟩, (by omega : 2 * m - s.1 - 1 = 2 * m - (s.1.1 + 1)) ▸
                  (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).2⟩ then
                if u = (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).1.1 then
                  supBranchCons S false h₀ θ f v_d (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).1.2 (S.lvl x' h' d') d
                else 0
              else 0)
            else 0) * v_pre ((d, mem), (ref, s), κ) := by
        calc _ = ∑ ω', (if ω'.1.2 = mem ∧ ω'.2.1.1 = ref ∧ ω'.2.2 i = none ∧ κ = Function.update ω'.2.2 i none then _ else 0) * v_pre ω' := by
              refine Finset.sum_congr rfl fun ω' _ => ?_
              simp only [supA_slots, supSlotMatrix, Matrix.of_apply, hupd0, hi, ne_eq, not_true_eq_false, if_false,
                Function.update_self, Option.elim_some, true_and, and_self]
              by_cases hc : ω'.1.2 = mem ∧ ω'.2.1.1 = ref ∧ ω'.2.2 i = none ∧ κ = Function.update ω'.2.2 i none
              · rw [if_pos ⟨hc.1.symm, hc.2.1.symm, hc.2.2.1, hc.2.2.2⟩, if_pos hc]
                by_cases hsm : (ω'.2.1.2.1 : ℕ) < m
                · rw [dif_pos hsm]
                  conv_rhs => rw [dif_pos hsm]
                  have hne_step : ∀ (x : Fin (m + 1)) (y : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - x)),
                      x.1 = ω'.2.1.2.1.1 + 1 → ω'.2.1.2 ≠ ⟨x, y⟩ := fun _ _ hx he => by
                    have := congrArg (fun z : SupRem k m => z.1.1) he; dsimp only at this; omega
                  by_cases h1 : (⟨c, rem⟩ : SupRem k m) = ω'.2.1.2
                  · rw [if_pos h1, if_pos h1, if_pos trivial, if_neg (fun he => hne_step ⟨ω'.2.1.2.1.1 + 1, by omega⟩
                      ((by omega : 2 * m - ω'.2.1.2.1 - 1 = 2 * m - (ω'.2.1.2.1.1 + 1)) ▸
                        (splitFirstEquiv k (2 * m - ω'.2.1.2.1) (by omega) ω'.2.1.2.2).2) rfl (h1.symm.trans he)), add_zero]
                  · rw [if_neg h1, if_neg h1, zero_add]
                · rw [dif_neg hsm]
                  conv_rhs => rw [dif_neg hsm]
                  by_cases hv : v_pre ω' = 0
                  · simp [hv]
                  · exact absurd (hsupp_c ω' hv) hsm
              · rw [if_neg (fun h => hc ⟨h.1.symm, h.2.1.symm, h.2.2.1, h.2.2.2⟩), if_neg hc]
          _ = _ := hsum_d _
      change (supA_slots P S p h₀ θ m i *ᵥ v_pre)
          ((S.lvl x' h' d', mem), (ref, ⟨c, rem⟩), Function.update κ i (some (.inl (.ord f u v_d)))) = _
      rw [hsimp]
      have hnon : ∀ d : Fin D,
          supBranchNonCons S p false h₀ θ (.ord f u v_d) (S.lvl x' h' d') d =
          match x' with
          | .one => if d = S.lvl .zero (h' + f) u then LC.amp2 k * (Real.sqrt (1 - p) : ℂ) * (LC.gate2 θ.G h')ᴴ d' v_d else 0
          | .zero => if h' ≠ h₀ ∧ d = S.lvl .one (h' + f) v_d then LC.amp2 k * LC.gate2 θ.U h' d' u else 0
          | .bot => 0 := fun d => by
        cases x' with
        | one =>
          simp only [supBranchNonCons, if_true, LC.flipWire, Matrix.smul_apply, Matrix.add_apply,
            Matrix.sum_apply, smul_eq_mul, TC.Sectors.coreOp_apply_lvl_lvl]
          rcases S.lvl_or_unusedLvl d with ⟨pd, hd, dd, rfl⟩ | ⟨jd, rfl⟩
          · have h2 : ∑ h : Fin 2, (if h + f ≠ h₀ then S.coreOp (Matrix.single .zero .one 1)
                (Matrix.single (h + f) h 1) (LC.gate2 θ.U (h + f) * Matrix.single u v_d 1) else 0) (S.lvl .one h' d') (S.lvl pd hd dd) = 0 :=
              Finset.sum_eq_zero fun h _ => by split_ifs <;> simp [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply]
            rw [h2, add_zero]
            simp only [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, Matrix.mul_one]
            rw [Finset.sum_eq_single (h' + f)]
            · have hff : (h' + f) + f = h' := by fin_cases h' <;> fin_cases f <;> decide
              simp [hff, mul_assoc]
              by_cases h1 : pd = .zero <;> by_cases h2 : hd = h' + f <;> by_cases h3 : dd = u <;>
                simp [h1, h2, h3, eq_comm]
            · intro h _ hh
              have hne : h' ≠ h + f := fun he => hh (by rw [he]; fin_cases h <;> fin_cases f <;> decide)
              simp [hne, hne.symm]
            · intro hm'; exact absurd (Finset.mem_univ _) hm'
          · simp [TC.Sectors.coreOp_apply_unusedLvl_right]; split_ifs <;> simp
        | zero =>
          simp only [supBranchNonCons, if_true, LC.flipWire, Matrix.smul_apply, Matrix.add_apply,
            Matrix.sum_apply, smul_eq_mul, TC.Sectors.coreOp_apply_lvl_lvl]
          rcases S.lvl_or_unusedLvl d with ⟨pd, hd, dd, rfl⟩ | ⟨jd, rfl⟩
          · have h1 : ∑ h : Fin 2, S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
                ((LC.gate2 θ.G (h + f))ᴴ * Matrix.single v_d u 1 * (1 : Fin 2 → CMatrix (TC.Dat k)) h) (S.lvl .zero h' d') (S.lvl pd hd dd) = 0 :=
              Finset.sum_eq_zero fun h _ => by simp [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply]
            rw [h1, mul_zero, zero_add]
            rw [Finset.sum_eq_single (h' + f)]
            · have hff : (h' + f) + f = h' := by fin_cases h' <;> fin_cases f <;> decide
              rw [hff]; by_cases hne : h' ≠ h₀
              · rw [if_pos hne]; simp only [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, Matrix.mul_apply]
                rw [Finset.sum_eq_single u]
                · by_cases h1' : pd = .one <;> by_cases h2' : hd = h' + f <;> by_cases h3' : dd = v_d <;>
                    simp [hne, h1', h2', h3', eq_comm]
                · intro q _ hq; simp [Ne.symm hq]
                · intro hm'; exact absurd (Finset.mem_univ _) hm'
              · rw [if_neg hne, Matrix.zero_apply, mul_zero]; simp [hne]
            · intro h _ hh; split_ifs
              · have hne : h' ≠ h + f := fun he => hh (by rw [he]; fin_cases h <;> fin_cases f <;> decide)
                simp [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, hne, hne.symm]
              · rfl
            · intro hm'; exact absurd (Finset.mem_univ _) hm'
          · simp [TC.Sectors.coreOp_apply_unusedLvl_right]; split_ifs <;> simp
        | bot =>
          simp only [supBranchNonCons, if_true, LC.flipWire, Matrix.smul_apply, Matrix.add_apply,
            Matrix.sum_apply, smul_eq_mul]
          have h1 : ∀ h : Fin 2, S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
              ((LC.gate2 θ.G (h + f))ᴴ * Matrix.single v_d u 1 * (1 : Fin 2 → CMatrix (TC.Dat k)) h) (S.lvl .bot h' d') d = 0 := fun h => by
            rcases S.lvl_or_unusedLvl d with ⟨pd, hd, dd, rfl⟩ | ⟨jd, rfl⟩ <;>
              simp [TC.Sectors.coreOp_apply_lvl_lvl, TC.Sectors.coreOp_apply_unusedLvl_right, Matrix.single_apply]
          have h2 : ∀ h : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
              (LC.gate2 θ.U (h + f) * Matrix.single u v_d 1) (S.lvl .bot h' d') d = 0 := fun h => by
            rcases S.lvl_or_unusedLvl d with ⟨pd, hd, dd, rfl⟩ | ⟨jd, rfl⟩ <;>
              simp [TC.Sectors.coreOp_apply_lvl_lvl, TC.Sectors.coreOp_apply_unusedLvl_right, Matrix.single_apply]
          simp only [h1, Finset.sum_const_zero, mul_zero, zero_add]
          rw [Finset.sum_eq_zero fun h _ => by split_ifs <;> simp [h2 h]]
          simp
      have hcons : ∀ (w : TC.Dat k) (d : Fin D),
          supBranchCons S false h₀ θ f v_d w (S.lvl x' h' d') d =
          match x' with
          | .zero => if h' = h₀ ∧ d' = w ∧ d = S.lvl .one (h₀ + f) v_d then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0
          | _ => 0 := fun w d => by
        cases x' with
        | zero =>
          rcases S.lvl_or_unusedLvl d with ⟨pd, hd, dd, rfl⟩ | ⟨jd, rfl⟩
          · simp only [supBranchCons, Bool.false_eq_true, if_false, Matrix.mul_one, Matrix.smul_apply,
              smul_eq_mul, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, S.lvl_inj]
            by_cases h1 : h' = h₀ <;> by_cases h2 : d' = w <;> by_cases h3 : pd = .one <;>
              by_cases h4 : hd = h₀ + f <;> by_cases h5 : dd = v_d
            all_goals simp [h1, h2, h3, h4, h5, Ne.symm]
          · simp [supBranchCons, TC.Sectors.coreOp_apply_unusedLvl_right]
        | one =>
          rcases S.lvl_or_unusedLvl d with ⟨pd, hd, dd, rfl⟩ | ⟨jd, rfl⟩ <;>
            simp [supBranchCons, TC.Sectors.coreOp_apply_lvl_lvl, TC.Sectors.coreOp_apply_unusedLvl_right, Matrix.single_apply]
        | bot =>
          rcases S.lvl_or_unusedLvl d with ⟨pd, hd, dd, rfl⟩ | ⟨jd, rfl⟩ <;>
            simp [supBranchCons, TC.Sectors.coreOp_apply_lvl_lvl, TC.Sectors.coreOp_apply_unusedLvl_right, Matrix.single_apply]
      have hsplit_sum :
          (∑ d : Fin D, ∑ s : SupRem k m,
            (if hs_lt : s.1.1 < m then
              (if (⟨c, rem⟩ : SupRem k m) = s then supBranchNonCons S p false h₀ θ (.ord f u v_d) (S.lvl x' h' d') d else 0) +
              (if (⟨c, rem⟩ : SupRem k m) = ⟨⟨s.1.1 + 1, by omega⟩, (by omega : 2 * m - s.1 - 1 = 2 * m - (s.1.1 + 1)) ▸
                  (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).2⟩ then
                if u = (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).1.1 then
                  supBranchCons S false h₀ θ f v_d (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).1.2 (S.lvl x' h' d') d
                else 0
              else 0)
            else 0) * v_pre ((d, mem), (ref, s), κ)) =
          (∑ d : Fin D, ∑ s : SupRem k m,
            (if s.1.1 < m then
              if (⟨c, rem⟩ : SupRem k m) = s then supBranchNonCons S p false h₀ θ (.ord f u v_d) (S.lvl x' h' d') d else 0
            else 0) * v_pre ((d, mem), (ref, s), κ)) +
          (∑ d : Fin D, ∑ s : SupRem k m,
            (if hs_lt : s.1.1 < m then
              if (⟨c, rem⟩ : SupRem k m) = ⟨⟨s.1.1 + 1, by omega⟩, (by omega : 2 * m - s.1 - 1 = 2 * m - (s.1.1 + 1)) ▸
                  (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).2⟩ then
                if u = (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).1.1 then
                  supBranchCons S false h₀ θ f v_d (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).1.2 (S.lvl x' h' d') d
                else 0
              else 0
            else 0) * v_pre ((d, mem), (ref, s), κ)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun d _ => by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
      rw [hsplit_sum]
      have hT1 : ∑ d : Fin D, ∑ s : SupRem k m,
            (if s.1.1 < m then if ⟨c, rem⟩ = s then supBranchNonCons S p false h₀ θ (.ord f u v_d) (S.lvl x' h' d') d else 0 else 0) *
              v_pre ((d, mem), (ref, s), κ) =
          ∑ d : Fin D, supBranchNonCons S p false h₀ θ (.ord f u v_d) (S.lvl x' h' d') d *
            v_pre ((d, mem), (ref, ⟨c, rem⟩), κ) := Finset.sum_congr rfl fun d _ => by
        rw [Finset.sum_eq_single ⟨c, rem⟩]
        · by_cases hcm : (c : ℕ) < m
          · simp [hcm]
          · rw [if_neg hcm, zero_mul]; by_cases hv : v_pre ((d, mem), (ref, ⟨c, rem⟩), κ) = 0
            · simp [hv]
            · exact absurd (hsupp_c _ hv) hcm
        · intro s _ hs
          by_cases hsm : s.1.1 < m
          · rw [if_pos hsm, if_neg (Ne.symm hs), zero_mul]
          · rw [if_neg hsm, zero_mul]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      have hT2 : ∑ d : Fin D, ∑ s : SupRem k m,
            (if hs : s.1.1 < m then if (⟨c, rem⟩ : SupRem k m) = ⟨⟨s.1.1 + 1, by omega⟩,
                (by omega : 2 * m - s.1 - 1 = 2 * m - (s.1.1 + 1)) ▸
                (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).2⟩ then
              if u = (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).1.1 then
                supBranchCons S false h₀ θ f v_d (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).1.2 (S.lvl x' h' d') d
              else 0 else 0 else 0) * v_pre ((d, mem), (ref, s), κ) =
          match x' with
          | .zero =>
            if h' = h₀ then
              if hc : 1 ≤ c.1 then
                ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                  v_pre ((S.lvl .one (h₀ + f) v_d, mem), (ref, ⟨⟨c.1 - 1, by omega⟩,
                    (splitFirstEquiv k (2 * m - (c.1 - 1)) (by omega)).symm
                      ((u, d'), (by omega : 2 * m - c = 2 * m - (c.1 - 1) - 1) ▸ rem)⟩), κ)
              else 0
            else 0
          | _ => 0 := by
        cases x' with
        | one => exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp [hcons]
        | bot => exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp [hcons]
        | zero =>
          by_cases hh : h' = h₀
          · rw [if_pos hh]; by_cases hc : 1 ≤ c.1
            · rw [dif_pos hc]
              let s₀ : SupRem k m := ⟨⟨c.1 - 1, by omega⟩,
                (splitFirstEquiv k (2 * m - (c.1 - 1)) (by omega)).symm
                  ((u, d'), (by omega : 2 * m - c = 2 * m - (c.1 - 1) - 1) ▸ rem)⟩
              rw [Finset.sum_eq_single (S.lvl .one (h₀ + f) v_d)]
              · rw [Finset.sum_eq_single s₀]
                · have hsm : s₀.1.1 < m := by dsimp [s₀]; omega
                  have hsp_eq := (splitFirstEquiv k (2 * m - (c.1 - 1)) (by omega)).apply_symm_apply
                    ((u, d'), (by omega : 2 * m - c = 2 * m - (c.1 - 1) - 1) ▸ rem)
                  have hseq : (⟨c, rem⟩ : SupRem k m) = ⟨⟨s₀.1.1 + 1, by omega⟩,
                      (by omega : 2 * m - s₀.1 - 1 = 2 * m - (s₀.1.1 + 1)) ▸
                        (splitFirstEquiv k (2 * m - s₀.1) (by omega) s₀.2).2⟩ := by
                    apply Sigma.ext (Fin.ext (by dsimp [s₀]; omega))
                    dsimp only [s₀] at hsp_eq ⊢
                    rw [hsp_eq]
                    have hcast_tp : ∀ {a b : ℕ} (h : a = b) (x : QIT.TensorPower (TC.Dat k × TC.Dat k) a),
                        (h ▸ x) ≍ x := by rintro a _ rfl x; rfl
                    exact (hcast_tp (by omega : 2 * m - c.1 = 2 * m - (c.1 - 1) - 1) rem).symm
                  rw [dif_pos hsm, if_pos hseq]
                  dsimp only [s₀]
                  rw [hsp_eq, if_pos rfl, hcons]
                  dsimp only
                  rw [if_pos ⟨hh, rfl, rfl⟩]
                · intro s _ hs; split_ifs with h1 h2 h3
                  · rw [hcons]; dsimp only
                    by_cases hw : d' = (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).1.2
                    · exfalso; apply hs
                      have hfc : c = ⟨s.1.1 + 1, by omega⟩ := congrArg (Sigma.fst : SupRem k m → Fin (m + 1)) h2
                      have hsf_val : s.1.1 = c.1 - 1 := by
                        have := congrArg Fin.val hfc; dsimp only at this; omega
                      have hsf : s.1 = ⟨c.1 - 1, by omega⟩ := Fin.ext hsf_val
                      rcases s with ⟨sc, sr⟩
                      dsimp only at h1 h2 h3 hw hfc hsf_val hsf ⊢
                      have hcast_tp : ∀ {a b : ℕ} (h : a = b) (x : QIT.TensorPower (TC.Dat k × TC.Dat k) a),
                          (h ▸ x) ≍ x := by rintro a _ rfl x; rfl
                      apply Sigma.ext hsf
                      have hrem_heq : rem ≍ (splitFirstEquiv k (2 * m - sc) (by omega) sr).2 :=
                        (Sigma.mk.inj h2).2.trans (hcast_tp (by omega : 2 * m - sc - 1 = 2 * m - (sc.1 + 1)) _)
                      cases sc with
                      | mk scv scp =>
                        dsimp only at h1 h2 h3 hw hfc hsf_val hsf hrem_heq ⊢
                        subst scv
                        apply heq_of_eq
                        apply (splitFirstEquiv k (2 * m - (c.1 - 1)) (by omega)).injective
                        rw [Equiv.apply_symm_apply]
                        refine Prod.ext (Prod.ext h3.symm hw.symm) ?_
                        exact eq_of_heq (hrem_heq.symm.trans (hcast_tp (by omega : 2 * m - c.1 = 2 * m - (c.1 - 1) - 1) rem).symm)
                    · rw [if_neg (fun h => hw h.2.1), zero_mul]
                  · simp [hcons]
                  · simp
                  · simp
                · intro hm'; exact absurd (Finset.mem_univ _) hm'
              · intro d _ hd; exact Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp [hcons, hd]
              · intro hm'; exact absurd (Finset.mem_univ _) hm'
            · rw [dif_neg hc]; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun s _ => by
                split_ifs with h1 h2
                · have := congrArg (fun z : SupRem k m => z.1.1) h2; dsimp at this; omega
                · exact zero_mul _
                · exact zero_mul _
                · exact zero_mul _
          · rw [if_neg hh]; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
              split_ifs <;> simp [hcons, hh]
      rw [hT1, hT2]
      cases x' with
      | one =>
        simp_rw [hnon]; rw [Finset.sum_eq_single (S.lvl .zero (h' + f) u)]
        · simp [mul_assoc]
        · intro d _ hd; simp [hd]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      | zero =>
        by_cases hh : h' = h₀
        · dsimp only
          rw [if_pos hh, Finset.sum_eq_zero (fun d _ => by rw [hnon d]; dsimp only; simp [hh]), zero_add]
          simp only [hh, if_true]
        · rw [if_neg hh, add_zero]; simp_rw [hnon]; rw [Finset.sum_eq_single (S.lvl .one (h' + f) v_d)]
          · simp [hh, mul_assoc]
          · intro d _ hd; simp [hh, hd]
          · intro hm'; exact absurd (Finset.mem_univ _) hm'
      | bot => simp [hnon]
    have hact_un : ∀ (u v_d : TC.Dat k) (j : Fin (D - 6 * 2 ^ k))
        (mem : P.Mem) (ref : LC.Ref k) (sr : SupRem k m)
        (κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)), κ i = none →
        (supA_slots P S p h₀ θ m i *ᵥ v_pre)
          ((S.unusedLvl j, mem), (ref, sr), Function.update κ i (some (.inl (.ord f u v_d)))) = 0 := by
      intro u v_d j mem ref sr κ hκ
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun ω' _ => ?_
      by_cases hv : v_pre ω' = 0; · simp [hv]
      · have hsm := hsupp_c ω' hv
        simp only [supA_slots, supSlotMatrix, Matrix.of_apply, hi, ne_eq, not_true_eq_false, if_false,
          dif_pos hsm, Function.update_self, Option.elim_some]
        split_ifs
        · unfold supBranchNonCons; simp only [LC.flipWire, if_true, Matrix.smul_apply, Matrix.add_apply,
            Matrix.sum_apply, smul_eq_mul]
          refine mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
          have hz1 : ∀ h : Fin 2, S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
              ((LC.gate2 θ.G (h + f))ᴴ * Matrix.single v_d u 1 * (1 : Fin 2 → CMatrix (TC.Dat k)) h)
              (S.unusedLvl j) ω'.1.1 = 0 := fun h => by
            rcases S.lvl_or_unusedLvl ω'.1.1 with ⟨p', h', d', hω'⟩ | ⟨j', hω'⟩ <;>
              rw [hω'] <;> simp [TC.Sectors.coreOp_apply_unusedLvl_left]
          have hz2 : ∀ h : Fin 2, (if h + f ≠ h₀ then S.coreOp (Matrix.single .zero .one 1)
              (Matrix.single (h + f) h 1) (LC.gate2 θ.U (h + f) * Matrix.single u v_d 1) else 0)
              (S.unusedLvl j) ω'.1.1 = 0 := fun h => by
            rcases S.lvl_or_unusedLvl ω'.1.1 with ⟨p', h', d', hω'⟩ | ⟨j', hω'⟩ <;>
              rw [hω'] <;> split_ifs <;> simp [TC.Sectors.coreOp_apply_unusedLvl_left]
          simp [hz1, hz2]
        · unfold supBranchCons
          refine mul_eq_zero_of_left ?_ _
          rcases S.lvl_or_unusedLvl ω'.1.1 with ⟨p', h', d', hω'⟩ | ⟨j', hω'⟩ <;>
            rw [hω'] <;> split_ifs <;> simp [TC.Sectors.coreOp_apply_unusedLvl_left]
        all_goals exact zero_mul _
    ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
    simp only [pairState, regState, sideLab, hi, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := Fin D) (α₂ := P.Mem)]
    simp_rw [Fintype.sum_prod_type (α₁ := LC.Ref k × SupRem k m) (α₂ := TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
      Fintype.sum_prod_type (α₁ := LC.Ref k) (α₂ := SupRem k m)]
    rw [S.sum_eq]
    have h_un : ∑ j : Fin (D - 6 * 2 ^ k), ∑ mem : P.Mem, ∑ ref : LC.Ref k, ∑ sr : SupRem k m,
        ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          (if κ i = none then
            (supA_slots P S p h₀ θ m i *ᵥ v_pre) ((S.unusedLvl j, mem), (ref, sr), Function.update κ i (some (.inl (.ord f u₁ v₁)))) *
            star ((supA_slots P S p h₀ θ m i *ᵥ v_pre) ((S.unusedLvl j, mem), (ref, sr), Function.update κ i (some (.inl (.ord f u₂ v₂)))))
          else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun κ _ => by
          split_ifs with hκ
          · rw [hact_un _ _ _ _ _ _ _ hκ, zero_mul]
          · rfl
    rw [h_un, add_zero]
    have hsplit_p : ∀ g : TC.Path → ℂ, ∑ x : TC.Path, g x = g .one + g .zero + g .bot := by
      intro g
      have huniv_path : (Finset.univ : Finset TC.Path) = {.one, .zero, .bot} := by
        ext x; cases x <;> simp
      rw [huniv_path, Finset.sum_insert (by decide : (TC.Path.one : TC.Path) ∉ {.zero, .bot}),
        Finset.sum_insert (by decide : (TC.Path.zero : TC.Path) ∉ {.bot}), Finset.sum_singleton, add_assoc]
    rw [hsplit_p]
    have h_bot : ∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ mem : P.Mem, ∑ ref : LC.Ref k, ∑ sr : SupRem k m,
          ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            (if κ i = none then
              (supA_slots P S p h₀ θ m i *ᵥ v_pre) ((S.lvl .bot h' d', mem), (ref, sr), Function.update κ i (some (.inl (.ord f u₁ v₁)))) *
              star ((supA_slots P S p h₀ θ m i *ᵥ v_pre) ((S.lvl .bot h' d', mem), (ref, sr), Function.update κ i (some (.inl (.ord f u₂ v₂)))))
            else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun κ _ => by
          split_ifs with hκ
          · rw [hact_lvl _ _ .bot _ _ _ _ _ _ _ hκ]; simp
          · rfl
    have h_one := supA_pairState_hone P S p h₀ θ m hblank f u₁ v₁ u₂ v₂ hamp hp_sq hG_id hact_lvl
    have h_zero := supA_pairState_hzero P S p h₀ θ m hsupp_c hblank f u₁ v₁ u₂ v₂
      hamp hsq2 hU_id hact_lvl jointCons (fun _ _ _ => rfl) path1 (fun _ _ _ => rfl)
    rw [h_one, h_zero, h_bot, add_zero, add_assoc]
    dsimp only [P_zero]
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    push_cast
    ring

theorem reserveDensity_contract_le {X : Type} [Fintype X] [DecidableEq X]
    (m : ℕ) (c : Fin m) (φ : TC.Dat k → ℂ) (hφ : ∑ d : TC.Dat k, ‖φ d‖ ^ 2 ≤ 1)
    (ψ : (TC.Dat k × X) × QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c) → ℂ)
    (h_g : TC.Dat k × TC.Dat k → ℂ) :
    reserveDensity1 (2 * m - c) m (by omega)
        (fun q : X × QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c) =>
          ∑ d : TC.Dat k, star (φ d) * ψ ((d, q.1), q.2)) h_g ≤
      reserveDensity1 (2 * m - c) m (by omega) ψ h_g := by
  unfold reserveDensity1 reserveSlice
  rw [Fintype.sum_prod_type (f := fun p : X × QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c - m) => _)]
  conv_rhs =>
    rw [Fintype.sum_prod_type (f := fun p : (TC.Dat k × X) × QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c - m) => _)]
    rw [Fintype.sum_prod_type (f := fun p : TC.Dat k × X => _)]
  calc ∑ x : X, ∑ f : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c - m),
          ‖∑ last, starRingEnd ℂ (gaussQTensor m h_g last) *
            ∑ d : TC.Dat k, star (φ d) * ψ ((d, x), (splitLastEquiv (2 * m - c) m (by omega)).symm (f, last))‖ ^ 2
      ≤ ∑ x : X, ∑ f : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c - m),
          (∑ d : TC.Dat k, ‖φ d‖ ^ 2) *
            ∑ d : TC.Dat k, ‖∑ last, starRingEnd ℂ (gaussQTensor m h_g last) *
              ψ ((d, x), (splitLastEquiv (2 * m - c) m (by omega)).symm (f, last))‖ ^ 2 := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun f _ => ?_
        have hswap : ∑ last, starRingEnd ℂ (gaussQTensor m h_g last) *
              ∑ d : TC.Dat k, star (φ d) * ψ ((d, x), (splitLastEquiv (2 * m - c) m (by omega)).symm (f, last)) =
            ∑ d : TC.Dat k, star (φ d) * ∑ last, starRingEnd ℂ (gaussQTensor m h_g last) *
              ψ ((d, x), (splitLastEquiv (2 * m - c) m (by omega)).symm (f, last)) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [hswap]
        calc ‖∑ d, star (φ d) * _‖ ^ 2
            ≤ (∑ d, ‖star (φ d)‖ * ‖_‖) ^ 2 := by
              refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_mul _ _).le)
          _ ≤ (∑ d, ‖star (φ d)‖ ^ 2) * ∑ d, ‖_‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          _ = (∑ d, ‖φ d‖ ^ 2) * ∑ d, ‖_‖ ^ 2 := by simp
    _ ≤ ∑ x : X, ∑ f : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c - m),
          ∑ d : TC.Dat k, ‖∑ last, starRingEnd ℂ (gaussQTensor m h_g last) *
            ψ ((d, x), (splitLastEquiv (2 * m - c) m (by omega)).symm (f, last))‖ ^ 2 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun f _ =>
          mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hφ
    _ = ∑ d : TC.Dat k, ∑ x : X, ∑ f, ‖∑ last, starRingEnd ℂ (gaussQTensor m h_g last) *
            ψ ((d, x), (splitLastEquiv (2 * m - c) m (by omega)).symm (f, last))‖ ^ 2 := by
        calc ∑ x, ∑ f, ∑ d, _ = ∑ x, ∑ d, ∑ f, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm

set_option maxHeartbeats 3600000 in
theorem supA_dir_reserve_drift (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h₀ : Fin 2) (θ : LC.Theta2 k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin P.L → Bool) (hmask : ∀ s, mask s = true → P.pattern s = false)
    {z : EuclideanSpace ℂ (TC.Dat k)} (hz : ‖z‖ = 1)
    (g : TC.Dat k × TC.Dat k → ℂ) (hd : supplyDensity (c := TC.Dat k) (2 * HP.m) g ≠ 0)
    {u : ℝ} (hu : 0 ≤ u) (i : Fin P.L) (rd : Fin P.L → SignedLDirRec des) :
    let w_dir : TC.Dat k → ℂ := star (WithLp.ofLp z)
    let hw_dir : star w_dir ⬝ᵥ w_dir = 1 := by
      simp only [w_dir, dotProduct, Pi.star_apply, star_star]
      have h1 : (∑ x, (WithLp.ofLp z x) * star (WithLp.ofLp z x)) = ((∑ x, ‖z x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun x _ => by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [h1, ← EuclideanSpace.norm_sq_eq, hz]; norm_num
    let hL : P.L ≤ 2 * HP.m := by
      have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le; omega
    let hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
      have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hL' : (P.L : ℝ) ≤ 2 * (HP.b * 4 ^ k) := by
        calc (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
          _ = 2 * (HP.b * 4 ^ k) := by rw [HP.hm]
      have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      refine (mul_le_mul_of_nonneg_left hL' HP.a_pos.le).trans_eq ?_
      rw [TC.HighParams.a, TC.HighParams.T₀, h4]; field_simp [HP.b_pos.ne', h2.ne']
    let w_vec := ICO.MHSymmetric.occupationEmbedding (a := TC.Dat k × TC.Dat k) (2 * HP.m) *ᵥ
      (supplySqrt (c := TC.Dat k) (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g)
    let d := supplyDensity (c := TC.Dat k) (2 * HP.m) g
    let wn := ((Real.sqrt d)⁻¹ : ℂ) • w_vec
    let hwn : ∑ x, ‖supInitVec HP.m (LC.basisInput S true) wn x‖ ^ 2 = 1 := by
      have hd_pos : 0 < d := lt_of_le_of_ne (supplyDensity_nonneg _ g) (Ne.symm hd)
      have hw_norm : ∑ x, ‖w_vec x‖ ^ 2 = d := by
        haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
        have hdot : ∀ {α : Type} [Fintype α] (v : α → ℂ), (∑ x, ‖v x‖ ^ 2 : ℝ) = (star v ⬝ᵥ v).re := fun v => by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun x _ => by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [hdot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          ICO.MHSymmetric.occupationEmbedding_gram, Matrix.one_mulVec, ← hdot]; rfl
      have hwn' : ∑ r, ‖wn r‖ ^ 2 = 1 := by
        simp_rw [wn, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hd_pos.le,
          ← Finset.mul_sum, hw_norm, inv_mul_cancel₀ hd_pos.ne']
      have hbasis : ∑ y : (Fin 2 × Fin D) × LC.Ref k, ‖LC.basisInput S true y‖ ^ 2 = 1 :=
        LC.basisInput_norm S true
      rw [Fintype.sum_prod_type (f := fun p : (Fin 2 × Fin D) × _ => _)]
      calc ∑ x : Fin 2 × Fin D, ∑ rs : LC.Ref k × SupRem k HP.m,
              ‖supInitVec HP.m (LC.basisInput S true) wn (x, rs)‖ ^ 2
          = ∑ x : Fin 2 × Fin D, ∑ r : LC.Ref k, ∑ s : SupRem k HP.m,
              ‖supInitVec HP.m (LC.basisInput S true) wn (x, (r, s))‖ ^ 2 :=
            Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
        _ = ∑ x : Fin 2 × Fin D, ∑ r : LC.Ref k, ‖LC.basisInput S true (x, r)‖ ^ 2 * ∑ s, ‖wn s‖ ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => ?_
            rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨0, Nat.succ_pos HP.m⟩]
            · simp [supInitVec, norm_mul, mul_pow, ← Finset.mul_sum]
            · intro c _ hc; exact Finset.sum_eq_zero fun _ _ => by simp only [supInitVec, dif_neg hc, norm_zero, zero_pow two_ne_zero]
            · intro hm'; exact absurd (Finset.mem_univ _) hm'
        _ = (∑ y : (Fin 2 × Fin D) × LC.Ref k, ‖LC.basisInput S true y‖ ^ 2) * ∑ s, ‖wn s‖ ^ 2 := by
            rw [Fintype.sum_prod_type (f := fun y : (Fin 2 × Fin D) × LC.Ref k => ‖LC.basisInput S true y‖ ^ 2), Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
        _ = 1 := by rw [hbasis, hwn', one_mul]
    let Q := supA_dir_law P S des p h₀ θ HP.m hp hc.countA_le HP.a HP.a_pos.le cs.lam_pos.le
      (by linarith) hbd hM hM_norm mask hw_dir (supInitVec HP.m (LC.basisInput S true) wn)
      (fun x => by dsimp only [supInitVec]; by_cases h0 : x.2.2.1 = ⟨0, Nat.succ_pos HP.m⟩; exact Or.inl h0; exact Or.inr (dif_neg h0)) hwn
    let ψ_all (c : Fin HP.m) :
        ((Fin D × P.Mem) × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) ×
          QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * HP.m - c) → ℂ :=
      fun q => supA_dir_recHist P S des p h₀ θ HP.m HP.a M mask w_dir
        (supInitVec HP.m (LC.basisInput S true) w_vec) rd i.1
        (q.1.1, (q.1.2.1, ⟨⟨c.1, by omega⟩, q.2⟩), q.1.2.2)
    let R_val := (∫ h_g, (if mask i then reserveDensity ψ_all h_g else 0) *
        max (‖supplyA (c := TC.Dat k) HP.m h_g‖ / Real.sqrt HP.m - u) 0 ∂cgaussPi (TC.Dat k × TC.Dat k)) /
      (d * Q.prefixMass i.1 rd)
    |Q.condExp i (fun r' => dirXPos des i r' - dirXNeg des i r') rd| ≤
      (Fintype.card (TC.Dat k) : ℝ) *
        (u * Q.condExp i (fun r' => dirXPos des i r' + dirXNeg des i r') rd + R_val) / Real.sqrt HP.m := by
  classical
  intro w_dir hw_dir hL hbd w_vec d wn hwn Q ψ_all R_val
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  have hd_pos : 0 < d := lt_of_le_of_ne (supplyDensity_nonneg _ g) (Ne.symm hd)
  have hR_nn : 0 ≤ R_val := div_nonneg
    (integral_nonneg fun h_g => mul_nonneg (by split_ifs; exact reserveDensity_nonneg ψ_all h_g; exact le_rfl) (le_max_right _ _))
    (mul_nonneg hd_pos.le (Q.prefixMass_nonneg _ _))
  have hXsum_nn : 0 ≤ Q.condExp i (fun r' => dirXPos des i r' + dirXNeg des i r') rd :=
    Q.condExp_nonneg (fun r' => by rw [dirXPos_add_dirXNeg]; split_ifs <;> norm_num) rd
  have hcard_n : (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k := by simp [TC.Dat]
  by_cases hm_i : mask i = true
  · have hpi : P.pattern i = false := hmask i hm_i
    have hZ_nn : 0 ≤ Q.prefixMass i.1 rd := Q.prefixMass_nonneg _ _
    rcases hZ_nn.eq_or_lt with hZ0 | hZ_pos
    · have hce0 : Q.condExp i (fun r' => dirXPos des i r' - dirXNeg des i r') rd = 0 := by
        have had : Records.DependsUpTo (Rec := fun _ => SignedLDirRec des) i
            (fun r' => dirXPos des i r' - dirXNeg des i r') :=
          fun r₁ r₂ h => by simp [dirXPos, dirXNeg, h i le_rfl]
        rw [Q.condExp_eq_sum_update had rd, ← hZ0, div_zero]
      rw [hce0, abs_zero]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hu hXsum_nn) hR_nn)) (Real.sqrt_nonneg _)
    · have hm_pos : 1 ≤ HP.m := by
        have : (1 : ℝ) ≤ HP.m := by rw [HP.hm]; exact one_le_mul_of_one_le_of_one_le HP.one_le_b (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))
        exact_mod_cast this
      let v_pre_u := supA_dir_recHist P S des p h₀ θ HP.m HP.a M mask w_dir
        (supInitVec HP.m (LC.basisInput S true) w_vec) rd i.1
      let v_u := supA_slots P S p h₀ θ HP.m i *ᵥ v_pre_u
      let v_Q := supA_slots P S p h₀ θ HP.m i *ᵥ
        supA_dir_recHist P S des p h₀ θ HP.m HP.a M mask w_dir
          (supInitVec HP.m (LC.basisInput S true) wn) rd i.1
      have hsc_pre : supA_dir_recHist P S des p h₀ θ HP.m HP.a M mask w_dir
          (supInitVec HP.m (LC.basisInput S true) wn) rd i.1 =
          ((Real.sqrt d)⁻¹ : ℂ) • v_pre_u := by
        have hinit : supInitVec HP.m (LC.basisInput S true) wn =
            ((Real.sqrt d)⁻¹ : ℂ) • supInitVec HP.m (LC.basisInput S true) w_vec := by
          funext x; dsimp only [supInitVec, wn, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
        have hlin : ∀ t, supA_dir_recHist P S des p h₀ θ HP.m HP.a M mask w_dir
              (supInitVec HP.m (LC.basisInput S true) wn) rd t =
            ((Real.sqrt d)⁻¹ : ℂ) • supA_dir_recHist P S des p h₀ θ HP.m HP.a M mask w_dir
              (supInitVec HP.m (LC.basisInput S true) w_vec) rd t := fun t => by
          induction t with
          | zero => funext ω; simp only [supA_dir_recHist, LC.historyWith_zero, LC.initVec, hinit,
              Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp [Finset.mul_sum, mul_left_comm]
          | succ t ih =>
            by_cases ht : t < P.L
            · dsimp only [supA_dir_recHist]
              rw [LC.historyWith_succ P _ _ ht, LC.historyWith_succ P _ _ ht]
              exact (congrArg (fun u => LC.midOp P _ (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩ *ᵥ
                ((envRegOp ⟨t, ht⟩ (signedLDirKraus des P.pattern HP.a M mask w_dir ⟨t, ht⟩ rd (rd ⟨t, ht⟩)) *
                  supA_slots P S p h₀ θ HP.m ⟨t, ht⟩) *ᵥ u)) ih).trans
                (by dsimp only [supA_dir_recHist]; rw [Matrix.mulVec_smul, Matrix.mulVec_smul])
            · rw [supA_dir_recHist, supA_dir_recHist, LC.historyWith_succ_of_le P _ _ (not_lt.mp ht),
                LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)]; exact ih
        exact hlin i.1
      have hv_sc : v_Q = ((Real.sqrt d)⁻¹ : ℂ) • v_u := by
        dsimp only [v_Q, v_u]; rw [hsc_pre, Matrix.mulVec_smul]
      set Z_u : ℝ := d * Q.prefixMass i.1 rd
      have hZu_pos : 0 < Z_u := mul_pos hd_pos hZ_pos
      have hpair_sc : ∀ f : Fin 2, pairState P i f v_Q = ((d⁻¹ : ℝ) : ℂ) • pairState P i f v_u := fun f => by
        ext a b; simp only [pairState, regState, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hv_sc,
          Pi.smul_apply, star_mul', Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        split_ifs
        · have hsd : ((Real.sqrt d)⁻¹ : ℂ) * star (((Real.sqrt d)⁻¹ : ℂ)) = ((d⁻¹ : ℝ) : ℂ) := by
            simp [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le]
          calc ((Real.sqrt d)⁻¹ : ℂ) * v_u _ * (star ((Real.sqrt d)⁻¹ : ℂ) * star (v_u _))
              = (((Real.sqrt d)⁻¹ : ℂ) * star ((Real.sqrt d)⁻¹ : ℂ)) * (v_u _ * star (v_u _)) := by ring
            _ = ((d⁻¹ : ℝ) : ℂ) * (v_u _ * star (v_u _)) := by rw [hsd]
        · simp
      let rs : SampleSeq P.L des := fun j => (rd j).sample
      let α := signedAlpha des P.pattern HP.a M i rs
      let Fv := (2⁻¹ : ℂ) • Cv des P.pattern HP.a i rs
      let φ_dir : TC.Dat k → ℂ := Fvᴴ *ᵥ w_dir
      have hα_norm : ‖α‖ ≤ 1 := norm_signedAlpha_le_one des P.pattern HP.a HP.a_pos.le cs.lam_pos.le (by linarith) hbd hM_norm i rs
      have hFv_norm : ‖Fv‖ ≤ 1 := by
        dsimp only [Fv]; rw [norm_smul, norm_inv, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have := norm_Ci_le_two des P.pattern HP.a .v i rs
        change ‖Cv des P.pattern HP.a i rs‖ ≤ 2 at this; linarith
      have hφ_norm : ∑ x : TC.Dat k, ‖φ_dir x‖ ^ 2 ≤ 1 := by
        have h1 := TC.norm_mulVec_le Fvᴴ w_dir
        have hw1 : ‖WithLp.toLp 2 w_dir‖ = 1 := by
          have : ‖WithLp.toLp 2 w_dir‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq]
            exact_mod_cast (by
              have := hw_dir; simp only [dotProduct, Pi.star_apply] at this
              have h2 : (∑ x, star (w_dir x) * w_dir x) = ((∑ x, ‖w_dir x‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun x _ => by
                  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
              exact this.symm.trans h2 |>.symm : ((∑ x, ‖w_dir x‖ ^ 2 : ℝ) : ℂ) = 1)
          nlinarith [norm_nonneg (WithLp.toLp 2 w_dir)]
        have hct : ‖Fvᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hFv_norm
        have h2 : ‖WithLp.toLp 2 φ_dir‖ ≤ 1 := h1.trans (by rw [hw1, mul_one]; exact hct)
        have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        simpa only [EuclideanSpace.norm_sq_eq, one_pow] using h3
      have hPw_eq : Fvᴴ * Matrix.vecMulVec w_dir (star w_dir) * Fv = Matrix.vecMulVec φ_dir (star φ_dir) := by
        ext a b; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, φ_dir, Matrix.mulVec,
          dotProduct, star_sum, star_mul', Matrix.conjTranspose_apply, star_star]
        calc ∑ c₁, (∑ c₂, star (Fv c₂ a) * (w_dir c₂ * star (w_dir c₁))) * Fv c₁ b
            = ∑ c₁, ∑ c₂, (star (Fv c₂ a) * w_dir c₂) * (star (w_dir c₁) * Fv c₁ b) :=
              Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = (∑ c₂, star (Fv c₂ a) * w_dir c₂) * (∑ c₁, star (w_dir c₁) * Fv c₁ b) := by
              rw [Finset.sum_comm]
              exact (Finset.sum_mul_sum Finset.univ Finset.univ
                (fun c₂ => star (Fv c₂ a) * w_dir c₂) (fun c₁ => star (w_dir c₁) * Fv c₁ b)).symm
          _ = _ := by
              congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      have hhit_mass : ∀ b f : Fin 2, Q.prefixMass (i.1 + 1) (Function.update rd i (.survHit b f)) =
          (2⁻¹ / d) * (((signedLKrausU des P.pattern HP.a M i rs b)ᴴ *
              signedLKrausU des P.pattern HP.a M i rs b) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir) *
            pairState P i f v_u).trace.re := fun b f => by
        rw [supA_dir_prefixMass_succ, signedLDirKraus_survHit_adj_mul_uva des P.pattern HP.a M mask hw_dir i rd b f,
          if_pos hm_i, hPw_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        have htr : (ordSignProj k (P.pattern i) f *
              ordPairOp (P.pattern i) (((signedLKrausU des P.pattern HP.a M i rs b)ᴴ *
                signedLKrausU des P.pattern HP.a M i rs b) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir)) *
              regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) i v_Q).trace =
            (((signedLKrausU des P.pattern HP.a M i rs b)ᴴ *
                signedLKrausU des P.pattern HP.a M i rs b) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir) *
              pairState P i f v_Q).trace := by
          let A_tr := ((signedLKrausU des P.pattern HP.a M i rs b)ᴴ *
              signedLKrausU des P.pattern HP.a M i rs b) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir)
          let emb : TC.Dat k × TC.Dat k → Option (LC.Lab2 k ⊕ LC.Lab2 k) :=
            fun q => some (sideLab (P.pattern i) (.ord f q.1 q.2))
          have hemb_inj : Function.Injective emb := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h => by
            have := congrArg ordPart h
            simp only [emb, ordPart_sideLab, Option.some.injEq, Prod.mk.injEq] at this
            exact Prod.ext this.2.2.1 this.2.2.2
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ordSignProj, Matrix.diagonal_mul,
            ordPairOp_apply, pairState, Matrix.of_apply]
          have hterm : ∀ c₁ c₂ : Option (LC.Lab2 k ⊕ LC.Lab2 k),
              (match ordPart c₁ with | some (b', f', _, _) => if b' = P.pattern i ∧ f' = f then (1 : ℂ) else 0 | none => 0) *
              (match ordPart c₁, ordPart c₂ with
               | some (s', f', u', v'), some (s, f₂, u, v) =>
                   if s' = P.pattern i ∧ s = P.pattern i ∧ f' = f₂ then A_tr (u', v') (u, v) else 0
               | _, _ => 0) * regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) i v_Q c₂ c₁ =
              ∑ q₁ : TC.Dat k × TC.Dat k, ∑ q₂ : TC.Dat k × TC.Dat k,
                if c₁ = emb q₁ ∧ c₂ = emb q₂ then
                  A_tr q₁ q₂ * regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) i v_Q (emb q₂) (emb q₁)
                else 0 := fun c₁ c₂ => by
            cases h1 : ordPart c₁ with
            | none =>
              dsimp only; rw [zero_mul, zero_mul]; symm
              exact Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => by
                split_ifs with h
                · rw [h.1, ordPart_sideLab] at h1; simp at h1
                · rfl
            | some p₁ =>
              rcases p₁ with ⟨s₁, f₁, u₁, v₁⟩
              cases h2 : ordPart c₂ with
              | none =>
                dsimp only; rw [mul_zero, zero_mul]; symm
                exact Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => by
                  split_ifs with h
                  · rw [h.2, ordPart_sideLab] at h2; simp at h2
                  · rfl
              | some p₂ =>
                rcases p₂ with ⟨s₂, f₂, u₂, v₂⟩
                dsimp only
                by_cases hcond : s₁ = P.pattern i ∧ s₂ = P.pattern i ∧ f₁ = f ∧ f₂ = f
                · have hmk : ∀ (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (u v : TC.Dat k),
                      ordPart c = some (P.pattern i, f, u, v) → c = emb (u, v) := fun c u v hc => by
                    cases c with
                    | none => simp [ordPart] at hc
                    | some s => cases s with
                      | inl l => cases l <;> simp [ordPart, hpi] at hc; rcases hc with ⟨rfl, rfl, rfl⟩; simp [emb, sideLab, hpi]
                      | inr l => cases l <;> simp [ordPart, hpi] at hc
                  rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
                  have hc₁ := hmk c₁ u₁ v₁ h1; have hc₂ := hmk c₂ u₂ v₂ h2
                  subst hc₁; subst hc₂
                  simp only [and_self, if_true, one_mul]
                  rw [Finset.sum_eq_single (u₁, v₁)]
                  · rw [Finset.sum_eq_single (u₂, v₂)]
                    · simp
                    · intro q₂ _ hq₂; exact if_neg fun h => hq₂ (hemb_inj h.2.symm)
                    · intro hm; exact absurd (Finset.mem_univ _) hm
                  · intro q₁ _ hq₁; exact Finset.sum_eq_zero fun q₂ _ =>
                      if_neg fun h => hq₁ (hemb_inj h.1.symm)
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · have hlhs : (if s₁ = P.pattern i ∧ f₁ = f then (1 : ℂ) else 0) *
                      (if s₁ = P.pattern i ∧ s₂ = P.pattern i ∧ f₁ = f₂ then A_tr (u₁, v₁) (u₂, v₂) else 0) = 0 := by
                    by_cases ha : s₁ = P.pattern i ∧ f₁ = f
                    · have hb : ¬ (s₁ = P.pattern i ∧ s₂ = P.pattern i ∧ f₁ = f₂) := fun ⟨h1', h2', h3'⟩ =>
                        hcond ⟨ha.1, h2', ha.2, h3'.symm.trans ha.2⟩
                      rw [if_pos ha, if_neg hb, mul_zero]
                    · simp [ha]
                  rw [hlhs, zero_mul]; symm
                  exact Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ =>
                    if_neg fun ⟨ha, hb⟩ => hcond (by
                      rw [ha, ordPart_sideLab] at h1; rw [hb, ordPart_sideLab] at h2
                      simp only [Option.some.injEq, Prod.mk.injEq] at h1 h2
                      exact ⟨h1.1.symm, h2.1.symm, h1.2.1.symm, h2.2.1.symm⟩)
          have hsum_term : ∑ c₁, ∑ c₂,
              ((match ordPart c₁ with | some (b', f', _, _) => if b' = P.pattern i ∧ f' = f then (1 : ℂ) else 0 | none => 0) *
                (match ordPart c₁, ordPart c₂ with
                 | some (s', f', u', v'), some (s, f₂, u, v) =>
                     if s' = P.pattern i ∧ s = P.pattern i ∧ f' = f₂ then A_tr (u', v') (u, v) else 0
                 | _, _ => 0) * regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) i v_Q c₂ c₁) =
              ∑ c₁, ∑ c₂, ∑ q₁, ∑ q₂,
                if c₁ = emb q₁ ∧ c₂ = emb q₂ then
                  A_tr q₁ q₂ * regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) i v_Q (emb q₂) (emb q₁)
                else 0 := Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => hterm c₁ c₂
          simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          refine hsum_term.trans ?_
          calc ∑ c₁, ∑ c₂, ∑ q₁, ∑ q₂,
                  (if c₁ = emb q₁ ∧ c₂ = emb q₂ then
                    A_tr q₁ q₂ * regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) i v_Q (emb q₂) (emb q₁)
                  else (0 : ℂ))
              = ∑ q₁, ∑ q₂, ∑ c₁, ∑ c₂,
                  (if c₁ = emb q₁ ∧ c₂ = emb q₂ then
                    A_tr q₁ q₂ * regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) i v_Q (emb q₂) (emb q₁)
                  else (0 : ℂ)) := by
                rw [Finset.sum_comm]
                calc ∑ c₂, ∑ c₁, ∑ q₁, ∑ q₂, _
                    = ∑ c₂, ∑ q₁, ∑ c₁, ∑ q₂, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ q₁, ∑ c₂, ∑ c₁, ∑ q₂, _ := Finset.sum_comm
                  _ = ∑ q₁, ∑ c₂, ∑ q₂, ∑ c₁, _ := Finset.sum_congr rfl fun _ _ =>
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ q₁, ∑ q₂, ∑ c₂, ∑ c₁, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ q₁, ∑ q₂, ∑ c₁, ∑ c₂, _ := Finset.sum_congr rfl fun _ _ =>
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ q₁, ∑ q₂, A_tr q₁ q₂ * regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) i v_Q (emb q₂) (emb q₁) :=
                Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by
                  rw [Finset.sum_eq_single (emb q₁)]
                  · rw [Finset.sum_eq_single (emb q₂)]
                    · simp
                    · intro c₂ _ hc₂; simp [hc₂]
                    · intro hm; exact absurd (Finset.mem_univ _) hm
                  · intro c₁ _ hc₁; exact Finset.sum_eq_zero fun _ _ => by simp [hc₁]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [htr, hpair_sc f, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; ring
      have hce_diff : Q.condExp i (fun r' => dirXPos des i r' - dirXNeg des i r') rd =
          (2⁻¹ / Z_u) * ((α ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir)) *
            (pairState P i 0 v_u - pairState P i 1 v_u)).trace.re := by
        have had : Records.DependsUpTo (Rec := fun _ => SignedLDirRec des) i
            (fun r' => dirXPos des i r' - dirXNeg des i r') :=
          fun r₁ r₂ h => by simp [dirXPos, dirXNeg, h i le_rfl]
        rw [Q.condExp_eq_sum_update had rd]
        have hsum_upd : ∑ x : SignedLDirRec des,
              Q.prefixMass (i.1 + 1) (Function.update rd i x) *
                (dirXPos des i (Function.update rd i x) - dirXNeg des i (Function.update rd i x)) =
            (Q.prefixMass (i.1 + 1) (Function.update rd i (.survHit 0 0)) -
              Q.prefixMass (i.1 + 1) (Function.update rd i (.survHit 1 0))) -
            (Q.prefixMass (i.1 + 1) (Function.update rd i (.survHit 0 1)) -
              Q.prefixMass (i.1 + 1) (Function.update rd i (.survHit 1 1))) := by
          have hfin : (Finset.univ.filter fun x : SignedLDirRec des =>
                ∃ b f : Fin 2, x = .survHit b f) =
              {.survHit 0 0, .survHit 0 1, .survHit 1 0, .survHit 1 1} := by
            ext x; cases x with
            | survHit b f => fin_cases b <;> fin_cases f <;> simp
            | _ => simp
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x : SignedLDirRec des =>
              ∃ b f : Fin 2, x = .survHit b f))]
          · rw [hfin]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
              reduceCtorEq, not_false_eq_true, or_self, Finset.sum_singleton, dirXPos, dirXNeg,
              Function.update_self, SignedLDirRec.survHit.injEq, and_self, true_or, or_true,
              if_true, if_false, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
              and_false, false_and, or_false]; ring
          · intro x _ hx; cases x with
            | survHit b f => exfalso; exact hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, f, rfl⟩)
            | _ => simp [dirXPos, dirXNeg]
        rw [hsum_upd, hhit_mass 0 0, hhit_mass 1 0, hhit_mass 0 1, hhit_mass 1 1]
        have hdiff_f : ∀ f : Fin 2,
            (((signedLKrausU des P.pattern HP.a M i rs 0)ᴴ *
                signedLKrausU des P.pattern HP.a M i rs 0) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir) *
              pairState P i f v_u).trace.re -
            (((signedLKrausU des P.pattern HP.a M i rs 1)ᴴ *
                signedLKrausU des P.pattern HP.a M i rs 1) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir) *
              pairState P i f v_u).trace.re =
            ((α ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir)) * pairState P i f v_u).trace.re := fun f => by
          rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.sub_mul,
            show ∀ (A B C : CMatrix (TC.Dat k)), A ⊗ₖ C - B ⊗ₖ C = (A - B) ⊗ₖ C from
              fun A B C => by ext p q; simp [Matrix.kroneckerMap_apply, sub_mul],
            signedLKrausU_diff des P.pattern HP.a HP.a_pos.le cs.lam_pos.le (by linarith) hbd hM hM_norm i rs]
        rw [← mul_sub, ← mul_sub, ← mul_sub, hdiff_f 0, hdiff_f 1, ← Complex.sub_re, ← Matrix.trace_sub,
          ← Matrix.mul_sub]
        dsimp only [Z_u]; field_simp [hd_pos.ne', hZ_pos.ne']
      have hce_sum : Q.condExp i (fun r' => dirXPos des i r' + dirXNeg des i r') rd =
          (2⁻¹ / Z_u) * (((1 : CMatrix (TC.Dat k)) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir)) *
            (pairState P i 0 v_u + pairState P i 1 v_u)).trace.re := by
        have had : Records.DependsUpTo (Rec := fun _ => SignedLDirRec des) i
            (fun r' => dirXPos des i r' + dirXNeg des i r') :=
          fun r₁ r₂ h => by simp [dirXPos, dirXNeg, h i le_rfl]
        rw [Q.condExp_eq_sum_update had rd]
        have hsum_upd : ∑ x : SignedLDirRec des,
              Q.prefixMass (i.1 + 1) (Function.update rd i x) *
                (dirXPos des i (Function.update rd i x) + dirXNeg des i (Function.update rd i x)) =
            (Q.prefixMass (i.1 + 1) (Function.update rd i (.survHit 0 0)) +
              Q.prefixMass (i.1 + 1) (Function.update rd i (.survHit 1 0))) +
            (Q.prefixMass (i.1 + 1) (Function.update rd i (.survHit 0 1)) +
              Q.prefixMass (i.1 + 1) (Function.update rd i (.survHit 1 1))) := by
          have hfin : (Finset.univ.filter fun x : SignedLDirRec des =>
                ∃ b f : Fin 2, x = .survHit b f) =
              {.survHit 0 0, .survHit 0 1, .survHit 1 0, .survHit 1 1} := by
            ext x; cases x with
            | survHit b f => fin_cases b <;> fin_cases f <;> simp
            | _ => simp
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x : SignedLDirRec des =>
              ∃ b f : Fin 2, x = .survHit b f))]
          · rw [hfin]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
              reduceCtorEq, not_false_eq_true, or_self, Finset.sum_singleton, dirXPos, dirXNeg,
              Function.update_self, SignedLDirRec.survHit.injEq, and_self, true_or, or_true,
              if_true, if_false, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
              and_false, false_and, or_false]; ring
          · intro x _ hx; cases x with
            | survHit b f => exfalso; exact hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, f, rfl⟩)
            | _ => simp [dirXPos, dirXNeg]
        rw [hsum_upd, hhit_mass 0 0, hhit_mass 1 0, hhit_mass 0 1, hhit_mass 1 1]
        have hadd_f : ∀ f : Fin 2,
            (((signedLKrausU des P.pattern HP.a M i rs 0)ᴴ *
                signedLKrausU des P.pattern HP.a M i rs 0) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir) *
              pairState P i f v_u).trace.re +
            (((signedLKrausU des P.pattern HP.a M i rs 1)ᴴ *
                signedLKrausU des P.pattern HP.a M i rs 1) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir) *
              pairState P i f v_u).trace.re =
            (((1 : CMatrix (TC.Dat k)) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir)) * pairState P i f v_u).trace.re := fun f => by
          rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.add_kronecker,
            show (signedLKrausU des P.pattern HP.a M i rs 0)ᴴ * signedLKrausU des P.pattern HP.a M i rs 0 +
                (signedLKrausU des P.pattern HP.a M i rs 1)ᴴ * signedLKrausU des P.pattern HP.a M i rs 1 = 1 by
              rw [← Fin.sum_univ_two (f := fun b : Fin 2 =>
                (signedLKrausU des P.pattern HP.a M i rs b)ᴴ * signedLKrausU des P.pattern HP.a M i rs b)]
              exact signedLKrausU_complete des P.pattern HP.a HP.a_pos.le cs.lam_pos.le (by linarith) hbd hM hM_norm i rs]
        rw [← mul_add, ← mul_add, ← mul_add, hadd_f 0, hadd_f 1, ← Complex.add_re, ← Matrix.trace_add,
          ← Matrix.mul_add]
        dsimp only [Z_u]; field_simp [hd_pos.ne', hZ_pos.ne']
      have hsupp_c : ∀ ω, v_pre_u ω ≠ 0 → (ω.2.1.2.1 : ℕ) < HP.m := fun ω hne =>
        lt_of_le_of_lt (supA_dir_recHist_inv P S des p h₀ θ HP.m HP.a M mask w_dir
          (supInitVec HP.m (LC.basisInput S true) w_vec)
          (fun x => by dsimp only [supInitVec]; by_cases h0 : x.2.2.1 = ⟨0, Nat.succ_pos HP.m⟩; exact Or.inl h0; exact Or.inr (dif_neg h0))
          rd i.1 ω hne).1
          ((countSideBefore_lt_countSide P false i.2 hpi).trans_le hc.countA_le)
      have hblank : ∀ ω, ω.2.2 i ≠ none → v_pre_u ω = 0 := fun ω hω => by
        by_contra hne
        exact hω ((supA_dir_recHist_inv P S des p h₀ θ HP.m HP.a M mask w_dir
          (supInitVec HP.m (LC.basisInput S true) w_vec)
          (fun x => by dsimp only [supInitVec]; by_cases h0 : x.2.2.1 = ⟨0, Nat.succ_pos HP.m⟩; exact Or.inl h0; exact Or.inr (dif_neg h0))
          rd i.1 ω hne).2 i le_rfl)
      obtain ⟨hPz_psd, hjc_psd, htr_rel, hps_eq⟩ :=
        supA_pairState_A_decomp P S p h₀ θ HP.m hp.2 hpi hsupp_c hblank
      let ψ_phi (h_in : Fin 2) (c : Fin HP.m) :
          ((P.Mem × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) ×
            QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * HP.m - c)) → ℂ :=
        fun q => ∑ v_d : TC.Dat k, star (φ_dir v_d) *
          v_pre_u ((S.lvl .one h_in v_d, q.1.1), (q.1.2.1, ⟨⟨c.1, by omega⟩, q.2⟩), q.1.2.2)
      have hsym_phi : ∀ h_in : Fin 2, ∀ c : Fin HP.m,
          ((1 : Matrix (P.Mem × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) _ ℂ) ⊗ₖ
            QIT.symmetricProjectionMatrix (a := TC.Dat k × TC.Dat k) (2 * HP.m - c)) *ᵥ ψ_phi h_in c =
          ψ_phi h_in c := fun h_in c => by
        have hsym_all := supA_dir_recHist_sym P S des p h₀ θ HP.m HP.a M mask w_dir
          (supplySqrt (c := TC.Dat k) (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g) rd i.1 ⟨c.1, by omega⟩
        funext ⟨x, rem⟩
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single x]
        · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, ψ_phi, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v_d _ => ?_
          have h1 := congrFun hsym_all (((S.lvl .one h_in v_d, x.1), x.2), rem)
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single ((S.lvl .one h_in v_d, x.1), x.2)] at h1
          · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul] at h1
            have : ∑ rem', QIT.symmetricProjectionMatrix (2 * HP.m - c) rem rem' *
                (star (φ_dir v_d) * v_pre_u ((S.lvl .one h_in v_d, x.1), (x.2.1, ⟨⟨c.1, by omega⟩, rem'⟩), x.2.2)) =
              star (φ_dir v_d) * ∑ rem', QIT.symmetricProjectionMatrix (2 * HP.m - c) rem rem' *
                v_pre_u ((S.lvl .one h_in v_d, x.1), (x.2.1, ⟨⟨c.1, by omega⟩, rem'⟩), x.2.2) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            exact this.trans (congrArg (star (φ_dir v_d) * ·) h1)
          · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx'.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hbias : ∀ h_in : Fin 2,
          ‖(Z_u⁻¹ : ℂ) • reserveState (ψ_phi h_in) -
              ((((reserveMass (ψ_phi h_in) / Z_u) / (Fintype.card (TC.Dat k) : ℝ) : ℝ) : ℂ) •
                (1 : CMatrix (TC.Dat k)))‖ ≤
            (u * (reserveMass (ψ_phi h_in) / Z_u) +
              (∫ h_g, reserveDensity (ψ_phi h_in) h_g *
                max (‖supplyA (c := TC.Dat k) HP.m h_g‖ / Real.sqrt HP.m - u) 0 ∂cgaussPi (TC.Dat k × TC.Dat k)) / Z_u) /
              Real.sqrt HP.m := fun h_in =>
        reserve_bias hm_pos (ψ_phi h_in) (hsym_phi h_in) u (fun _ => le_rfl)
          (integrable_reserveDensity_mul_excess (ψ_phi h_in) u) hZu_pos.le
      have htr_diff : ((2⁻¹ / Z_u : ℝ) : ℂ) *
            ((α ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir)) * (pairState P i 0 v_u - pairState P i 1 v_u)).trace =
          ((4⁻¹ : ℝ) : ℂ) *
            ((α * ((Z_u⁻¹ : ℂ) • reserveState (ψ_phi h₀) -
                ((((reserveMass (ψ_phi h₀) / Z_u) / (Fintype.card (TC.Dat k) : ℝ) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k))))).trace -
             (α * ((Z_u⁻¹ : ℂ) • reserveState (ψ_phi (h₀ + 1)) -
                ((((reserveMass (ψ_phi (h₀ + 1)) / Z_u) / (Fintype.card (TC.Dat k) : ℝ) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k))))).trace) := by
        rw [hps_eq 0, hps_eq 1, show h₀ + 0 = h₀ by simp, show h₀ + 1 + 0 = h₀ + 1 by simp,
          show h₀ + 1 + 1 = h₀ by fin_cases h₀ <;> decide]
        have hrel0 := htr_rel h₀ φ_dir α
        have hrel1 := htr_rel (h₀ + 1) φ_dir α
        simp only [show (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k by simp [TC.Dat],
          Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_add,
          Matrix.trace_smul, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_mul,
          Complex.ofReal_pow, Complex.ofReal_ofNat, div_eq_mul_inv, inv_pow] at hrel0 hrel1 ⊢
        rw [hrel0.1, hrel1.1]
        have hrel0' := hrel0.2; have hrel1' := hrel1.2
        push_cast; rw [mul_inv]
        simp only [mul_assoc]
        rw [hrel0', hrel1']
        ring
      have hdrift_raw : |Q.condExp i (fun r' => dirXPos des i r' - dirXNeg des i r') rd| ≤
          4⁻¹ * (Fintype.card (TC.Dat k) : ℝ) *
            (u * (reserveMass (ψ_phi h₀) / Z_u + reserveMass (ψ_phi (h₀ + 1)) / Z_u) +
              ((∫ h_g, reserveDensity (ψ_phi h₀) h_g * max (‖supplyA (c := TC.Dat k) HP.m h_g‖ / Real.sqrt HP.m - u) 0 ∂cgaussPi (TC.Dat k × TC.Dat k)) / Z_u +
               (∫ h_g, reserveDensity (ψ_phi (h₀ + 1)) h_g * max (‖supplyA (c := TC.Dat k) HP.m h_g‖ / Real.sqrt HP.m - u) 0 ∂cgaussPi (TC.Dat k × TC.Dat k)) / Z_u)) /
            Real.sqrt HP.m := by
        rw [hce_diff, ← Complex.re_ofReal_mul, htr_diff, Complex.re_ofReal_mul]
        calc |4⁻¹ * _| = 4⁻¹ * |_| := by rw [abs_mul, abs_of_nonneg (by norm_num)]
          _ ≤ 4⁻¹ * ‖_‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
          _ ≤ 4⁻¹ * ((Fintype.card (TC.Dat k) : ℝ) * _ / Real.sqrt HP.m) :=
              mul_le_mul_of_nonneg_left (reserve_signed_drift_le hα_norm (hbias h₀) (hbias (h₀ + 1))) (by norm_num)
          _ = _ := by ring
      have hsum_mass_le : reserveMass (ψ_phi h₀) / Z_u + reserveMass (ψ_phi (h₀ + 1)) / Z_u ≤
          4 * Q.condExp i (fun r' => dirXPos des i r' + dirXNeg des i r') rd := by
        have hpsd_tr : ∀ A : CMatrix (TC.Dat k × TC.Dat k), A.PosSemidef →
            0 ≤ (((1 : CMatrix (TC.Dat k)) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir)) * A).trace.re := fun A hA => by
          have hB : ((1 : CMatrix (TC.Dat k)) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir)).PosSemidef :=
            Matrix.PosSemidef.one.kronecker (Matrix.posSemidef_vecMulVec_self_star φ_dir)
          have htr_eq : (((1 : CMatrix (TC.Dat k)) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir)) * A).trace =
              (A * ((1 : CMatrix (TC.Dat k)) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir))).trace := Matrix.trace_mul_comm _ _
          have hpsd' : (CFC.sqrt ((1 : CMatrix (TC.Dat k)) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir)) * A *
              CFC.sqrt ((1 : CMatrix (TC.Dat k)) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir))).PosSemidef := by
            have := hA.conjTranspose_mul_mul_same (CFC.sqrt ((1 : CMatrix (TC.Dat k)) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir)))
            rw [CFC.sqrt_eq_cfc] at this ⊢
            have hhh : (CFC.sqrt ((1 : CMatrix (TC.Dat k)) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir))).IsHermitian :=
              (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
            rw [CFC.sqrt_eq_cfc] at hhh
            rwa [hhh.eq] at this
          calc 0 ≤ (CFC.sqrt ((1 : CMatrix (TC.Dat k)) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir)) * A *
                  CFC.sqrt ((1 : CMatrix (TC.Dat k)) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir))).trace.re := by
                rw [Matrix.trace, Complex.re_sum]
                exact Finset.sum_nonneg fun x _ => by
                  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
                    (RCLike.nonneg_iff.mp (hpsd'.dotProduct_mulVec_nonneg (Pi.single x 1))).1
            _ = (((1 : CMatrix (TC.Dat k)) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir)) * A).trace.re := by
                congr 1; rw [Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self _ hB.nonneg]
        rw [hce_sum]
        have hrel0 := (htr_rel h₀ φ_dir 1).2
        have hrel1 := (htr_rel (h₀ + 1) φ_dir 1).2
        have htr1 : (((1 : CMatrix (TC.Dat k)) * ((((reserveMass (ψ_phi h₀) / (2 : ℝ) ^ k : ℝ) : ℂ) • 1))).trace).re =
            reserveMass (ψ_phi h₀) := by
          simp [Matrix.trace_smul, show (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k by simp [TC.Dat]]
        have htr2 : (((1 : CMatrix (TC.Dat k)) * ((((reserveMass (ψ_phi (h₀ + 1)) / (2 : ℝ) ^ k : ℝ) : ℂ) • 1))).trace).re =
            reserveMass (ψ_phi (h₀ + 1)) := by
          simp [Matrix.trace_smul, show (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k by simp [TC.Dat]]
        have hge : ((2⁻¹ : ℝ) * (reserveMass (ψ_phi h₀) + reserveMass (ψ_phi (h₀ + 1)))) ≤
            (((1 : CMatrix (TC.Dat k)) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir)) *
              (pairState P i 0 v_u + pairState P i 1 v_u)).trace.re := by
          rw [hps_eq 0, hps_eq 1, show h₀ + 0 = h₀ by simp, show h₀ + 1 + 0 = h₀ + 1 by simp,
            show h₀ + 1 + 1 = h₀ by fin_cases h₀ <;> decide]
          have hp0 := hpsd_tr _ hPz_psd
          have hj0 := hpsd_tr _ (hjc_psd h₀)
          have hj1 := hpsd_tr _ (hjc_psd (h₀ + 1))
          have hlin1 : ∀ B : CMatrix (TC.Dat k),
              (((1 : CMatrix (TC.Dat k)) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir)) *
                ((((2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ • ((1 : CMatrix (TC.Dat k)) ⊗ₖ B))).trace =
                ((1 : CMatrix (TC.Dat k)) * ((((reserveMass (ψ_phi (h₀ + 1)) / ((2 : ℝ) ^ k : ℝ)) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)))).trace →
              (((2 * 2 ^ k : ℝ) : ℂ)⁻¹ *
                (((1 : CMatrix (TC.Dat k)) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir)) *
                  ((1 : CMatrix (TC.Dat k)) ⊗ₖ B)).trace).re =
                2⁻¹ * reserveMass (ψ_phi (h₀ + 1)) := fun B hB => by
            rw [show ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) * (((2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ by push_cast; field_simp,
              mul_assoc, ← smul_eq_mul (a := (((2 : ℝ) ^ k : ℝ) : ℂ)⁻¹), ← Matrix.trace_smul, ← Matrix.mul_smul,
              Complex.re_ofReal_mul, hB, htr2]
          have hlin0 : ∀ B : CMatrix (TC.Dat k),
              (((1 : CMatrix (TC.Dat k)) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir)) *
                ((((2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ • ((1 : CMatrix (TC.Dat k)) ⊗ₖ B))).trace =
                ((1 : CMatrix (TC.Dat k)) * ((((reserveMass (ψ_phi h₀) / ((2 : ℝ) ^ k : ℝ)) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)))).trace →
              (((2 * 2 ^ k : ℝ) : ℂ)⁻¹ *
                (((1 : CMatrix (TC.Dat k)) ⊗ₖ Matrix.vecMulVec φ_dir (star φ_dir)) *
                  ((1 : CMatrix (TC.Dat k)) ⊗ₖ B)).trace).re =
                2⁻¹ * reserveMass (ψ_phi h₀) := fun B hB => by
            rw [show ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) * (((2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ by push_cast; field_simp,
              mul_assoc, ← smul_eq_mul (a := (((2 : ℝ) ^ k : ℝ) : ℂ)⁻¹), ← Matrix.trace_smul, ← Matrix.mul_smul,
              Complex.re_ofReal_mul, hB, htr1]
          have hl1 := hlin1 _ hrel1
          have hl0 := hlin0 _ hrel0
          simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
            smul_eq_mul, Complex.add_re]
          have hre_half : ∀ z : ℂ, ((2⁻¹ : ℂ) * z).re = 2⁻¹ * z.re := fun z => by
            rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
          have hre_c : ∀ z : ℂ, ((((2 * 2 ^ k : ℝ) : ℂ)⁻¹ * (((1 - p : ℝ) : ℂ) * z))).re =
              (2 * 2 ^ k : ℝ)⁻¹ * (1 - p) * z.re := fun z => by
            rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
          have hre_c' : ∀ z : ℂ, ((2 * 2 ^ k : ℂ)⁻¹ * ((1 - (p : ℂ)) * z)).re =
              (2 * 2 ^ k : ℝ)⁻¹ * (1 - p) * z.re := fun z => by
            rw [show (2 * 2 ^ k : ℂ)⁻¹ * ((1 - (p : ℂ)) * z) =
              ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ * (((1 - p : ℝ) : ℂ) * z) by push_cast; rfl, hre_c]
          simp only [hre_half, hre_c, hre_c']
          simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hre_half, hre_c, hre_c'] at hp0
          dsimp only at hj0 hj1
          push_cast at hl1 hl0 hp0 ⊢
          simp only [hre_half]
          rw [mul_add, add_comm (2⁻¹ * reserveMass (ψ_phi h₀))]
          have hh : (0 : ℝ) ≤ 2⁻¹ := by norm_num
          exact add_le_add
            (hl1.symm.le.trans (le_add_of_nonneg_left (add_nonneg hp0 (mul_nonneg hh hj0))))
            (hl0.symm.le.trans (le_add_of_nonneg_left (add_nonneg hp0 (mul_nonneg hh hj1))))
        have hdiv := mul_le_mul_of_nonneg_left hge (show (0 : ℝ) ≤ 2⁻¹ / Z_u by positivity)
        have : reserveMass (ψ_phi h₀) / Z_u + reserveMass (ψ_phi (h₀ + 1)) / Z_u =
            4 * ((2⁻¹ / Z_u) * (2⁻¹ * (reserveMass (ψ_phi h₀) + reserveMass (ψ_phi (h₀ + 1))))) := by ring
        linarith
      have hres_le : ∀ h_g, reserveDensity (ψ_phi h₀) h_g + reserveDensity (ψ_phi (h₀ + 1)) h_g ≤
          reserveDensity ψ_all h_g := fun h_g => by
        unfold reserveDensity; rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun c _ => ?_
        have h0' := reserveDensity_contract_le HP.m c φ_dir hφ_norm
          (fun q : (TC.Dat k × P.Mem × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) ×
              QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * HP.m - c) =>
            v_pre_u ((S.lvl .one h₀ q.1.1, q.1.2.1), (q.1.2.2.1, ⟨⟨c.1, by omega⟩, q.2⟩), q.1.2.2.2)) h_g
        have h1' := reserveDensity_contract_le HP.m c φ_dir hφ_norm
          (fun q : (TC.Dat k × P.Mem × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) ×
              QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * HP.m - c) =>
            v_pre_u ((S.lvl .one (h₀ + 1) q.1.1, q.1.2.1), (q.1.2.2.1, ⟨⟨c.1, by omega⟩, q.2⟩), q.1.2.2.2)) h_g
        refine (add_le_add h0' h1').trans ?_
        unfold reserveDensity1 reserveSlice
        have hsum_d : ∀ (h_in : Fin 2),
            ∑ p : (TC.Dat k × P.Mem × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) ×
                QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * HP.m - c - HP.m),
              ‖∑ last, starRingEnd ℂ (gaussQTensor HP.m h_g last) *
                v_pre_u ((S.lvl .one h_in p.1.1, p.1.2.1), (p.1.2.2.1, ⟨⟨c.1, by omega⟩,
                  (splitLastEquiv (2 * HP.m - c) HP.m (by omega)).symm (p.2, last)⟩), p.1.2.2.2)‖ ^ 2 =
            ∑ d' : TC.Dat k, ∑ mem : P.Mem, ∑ ref : LC.Ref k, ∑ κ, ∑ f,
              ‖∑ last, starRingEnd ℂ (gaussQTensor HP.m h_g last) *
                v_pre_u ((S.lvl .one h_in d', mem), (ref, ⟨⟨c.1, by omega⟩,
                  (splitLastEquiv (2 * HP.m - c) HP.m (by omega)).symm (f, last)⟩), κ)‖ ^ 2 := fun h_in => by
          rw [Fintype.sum_prod_type (f := fun p : (TC.Dat k × P.Mem × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) × _ => _)]
          rw [Fintype.sum_prod_type (f := fun p : TC.Dat k × (P.Mem × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) => _)]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Fintype.sum_prod_type]
        rw [hsum_d h₀, hsum_d (h₀ + 1)]
        let emb : (Fin 2 × TC.Dat k) × P.Mem × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) ×
            QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * HP.m - c - HP.m) →
            ((Fin D × P.Mem) × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) ×
              QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * HP.m - c - HP.m) :=
          fun q => (((S.lvl .one (if q.1.1 = 0 then h₀ else h₀ + 1) q.1.2, q.2.1), q.2.2.1, q.2.2.2.1), q.2.2.2.2)
        have hinj : Function.Injective emb := by
          rintro ⟨⟨b1, d1⟩, m1, r1, k1, f1⟩ ⟨⟨b2, d2⟩, m2, r2, k2, f2⟩ h
          have hlvl := (S.lvl_inj).mp (congrArg (fun z => z.1.1.1) h)
          have hb : b1 = b2 := by
            have h0 := hlvl.2.1
            fin_cases b1 <;> fin_cases b2 <;> fin_cases h₀ <;>
              simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, if_true, if_false,
                Fin.reduceEq, Fin.reduceAdd, reduceCtorEq] at h0 ⊢ <;>
              first | rfl | exact absurd h0 (by decide)
          subst hb; have hd' : d1 = d2 := hlvl.2.2; subst hd'
          have hm_e : m1 = m2 := congrArg (fun z => z.1.1.2) h
          have hr_e : r1 = r2 := congrArg (fun z => z.1.2.1) h
          have hk_e : k1 = k2 := congrArg (fun z => z.1.2.2) h
          have hf_e : f1 = f2 := congrArg Prod.snd h
          subst hm_e; subst hr_e; subst hk_e; subst hf_e; rfl
        calc _ = ∑ q ∈ Finset.univ.image emb,
                ‖∑ last, starRingEnd ℂ (gaussQTensor HP.m h_g last) *
                  ψ_all c (q.1, (splitLastEquiv (2 * HP.m - c) HP.m (by omega)).symm (q.2, last))‖ ^ 2 := by
              rw [Finset.sum_image fun _ _ _ _ h => hinj h, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two]
              simp only [emb, Fin.isValue, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false,
                Fintype.sum_prod_type, ψ_all]
              exact congrArg₂ (· + ·)
                (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => rfl)
                (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => rfl)
          _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      have hR_sum_le : (∫ h_g, reserveDensity (ψ_phi h₀) h_g * max (‖supplyA (c := TC.Dat k) HP.m h_g‖ / Real.sqrt HP.m - u) 0 ∂cgaussPi (TC.Dat k × TC.Dat k)) / Z_u +
            (∫ h_g, reserveDensity (ψ_phi (h₀ + 1)) h_g * max (‖supplyA (c := TC.Dat k) HP.m h_g‖ / Real.sqrt HP.m - u) 0 ∂cgaussPi (TC.Dat k × TC.Dat k)) / Z_u ≤
          R_val := by
        dsimp only [R_val]; simp_rw [if_pos hm_i]; rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ hZu_pos.le
        rw [← integral_add (integrable_reserveDensity_mul_excess (ψ_phi h₀) u)
              (integrable_reserveDensity_mul_excess (ψ_phi (h₀ + 1)) u)]
        exact integral_mono
          ((integrable_reserveDensity_mul_excess (ψ_phi h₀) u).add
            (integrable_reserveDensity_mul_excess (ψ_phi (h₀ + 1)) u))
          (integrable_reserveDensity_mul_excess ψ_all u)
          fun h_g => by
            dsimp only [Pi.add_apply]; rw [← add_mul]
            exact mul_le_mul_of_nonneg_right (hres_le h_g) (le_max_right _ _)
      refine hdrift_raw.trans ?_
      calc 4⁻¹ * (Fintype.card (TC.Dat k) : ℝ) * (u * _ + _) / Real.sqrt HP.m
          ≤ 4⁻¹ * (Fintype.card (TC.Dat k) : ℝ) * (u * (4 * _) + R_val) / Real.sqrt HP.m := by
            have h1 := mul_le_mul_of_nonneg_left hsum_mass_le hu
            have h2 := add_le_add h1 hR_sum_le
            have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 4⁻¹ * (Fintype.card (TC.Dat k) : ℝ) by positivity)
            exact div_le_div_of_nonneg_right h3 (Real.sqrt_nonneg _)
        _ ≤ (Fintype.card (TC.Dat k) : ℝ) * (u * Q.condExp i (fun r' => dirXPos des i r' + dirXNeg des i r') rd + R_val) / Real.sqrt HP.m := by
            have h4 : 4⁻¹ * (u * (4 * Q.condExp i (fun r' => dirXPos des i r' + dirXNeg des i r') rd) + R_val) ≤
                u * Q.condExp i (fun r' => dirXPos des i r' + dirXNeg des i r') rd + R_val := by linarith
            calc 4⁻¹ * (Fintype.card (TC.Dat k) : ℝ) * (u * (4 * Q.condExp i (fun r' => dirXPos des i r' + dirXNeg des i r') rd) + R_val) / Real.sqrt HP.m
                = ((Fintype.card (TC.Dat k) : ℝ) / Real.sqrt HP.m) *
                    (4⁻¹ * (u * (4 * Q.condExp i (fun r' => dirXPos des i r' + dirXNeg des i r') rd) + R_val)) := by ring
              _ ≤ ((Fintype.card (TC.Dat k) : ℝ) / Real.sqrt HP.m) *
                    (u * Q.condExp i (fun r' => dirXPos des i r' + dirXNeg des i r') rd + R_val) :=
                  mul_le_mul_of_nonneg_left h4 (by positivity)
              _ = _ := by ring
  · have h0 : ∀ bf : Fin 2 × Fin 2, Q.prefixMass (i.1 + 1) (Function.update rd i (.survHit bf.1 bf.2)) = 0 := fun bf => by
      rw [supA_dir_prefixMass_succ]
      simp [signedLDirKraus, signedLKraus, signedLStepKraus, SignedLDirRec.toSignedL, hm_i]
    have hce0 : Q.condExp i (fun r' => dirXPos des i r' - dirXNeg des i r') rd = 0 := by
      have had : Records.DependsUpTo (Rec := fun _ => SignedLDirRec des) i
          (fun r' => dirXPos des i r' - dirXNeg des i r') :=
        fun r₁ r₂ h => by simp [dirXPos, dirXNeg, h i le_rfl]
      rw [Q.condExp_eq_sum_update had rd]
      refine (div_eq_zero_iff.2 (Or.inl (Finset.sum_eq_zero fun x _ => ?_)))
      cases x with
      | survHit b f => rw [h0 (b, f), zero_mul]
      | _ => simp [dirXPos, dirXNeg]
    rw [hce0, abs_zero]
    have hXsum0 : Q.condExp i (fun r' => dirXPos des i r' + dirXNeg des i r') rd = 0 := by
      have had : Records.DependsUpTo (Rec := fun _ => SignedLDirRec des) i
          (fun r' => dirXPos des i r' + dirXNeg des i r') :=
        fun r₁ r₂ h => by simp [dirXPos, dirXNeg, h i le_rfl]
      rw [Q.condExp_eq_sum_update had rd]
      refine (div_eq_zero_iff.2 (Or.inl (Finset.sum_eq_zero fun x _ => ?_)))
      cases x with
      | survHit b f => rw [h0 (b, f), zero_mul]
      | _ => simp [dirXPos, dirXNeg]
    rw [hXsum0, mul_zero, zero_add]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hR_nn) (Real.sqrt_nonneg _)


end DerivUHSqLe
end LAppDerivUVAAux
end DerivU
end
end Indefinite.LApp
