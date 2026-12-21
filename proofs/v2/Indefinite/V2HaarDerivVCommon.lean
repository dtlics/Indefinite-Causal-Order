import Batteries.Tactic.OpenPrivate
import Indefinite.V2HaarDerivVCalibration
import Indefinite.V2HaarSupplyDefs

/-!
# V derivative splits and sampled prefix support

The derivative splits before, at and after the measured slot. The maps here use
one sample sequence and the prefix of the current side's input list. Unchanged
circuit and register identities come from Indefinite.LAppDerivV. Both input
scales coincide at HP.a in each quantitative bound.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled

noncomputable section

open Indefinite.LApp.LAppDerivUVAux

open private
  commute_envRegOpRE_diag_bf_Ft commute_envRegOpRE_diag_bf_op1
  from Indefinite.LAppDerivV

section Splits

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

/-- The `i < t` part of `derivDV` (derivative strictly before `t`). -/
def derivDV_lt (des : Design (TC.Dat k)) (a θ_val p : ℝ) (θ : LC.Theta2 k) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  ∑ t : Fin P.L,
    ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => (i : ℕ) < t),
      ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        LC.lift P (derivBV P des a θ_val H t) *ᵥ
          LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
            (LC.insAt P i (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i))
            (LC.basisInput S false)

/-- The `i > t` part of `derivDV` (derivative strictly after `t`). -/
def derivDV_gt (des : Design (TC.Dat k)) (a θ_val p : ℝ) (θ : LC.Theta2 k) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  ∑ i : Fin P.L,
    ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => (t : ℕ) < i),
      ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        LC.lift P (derivBV P des a θ_val H t) *ᵥ
          LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
            (LC.insAt P i (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i))
            (LC.basisInput S false)

/-- The `i = t` part of `derivDV` (derivative at `t` itself). -/
def derivDV_eq (des : Design (TC.Dat k)) (a θ_val p : ℝ) (θ : LC.Theta2 k) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  ∑ t : Fin P.L,
    ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
      LC.lift P (derivBV P des a θ_val H t) *ᵥ
        LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
          (LC.insAt P t (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) t))
          (LC.basisInput S false)

/-- Exact partition `derivDV = derivDV_lt + derivDV_gt + derivDV_eq`. -/
theorem derivDV_eq_add (des : Design (TC.Dat k)) (a θ_val p : ℝ) (θ : LC.Theta2 k) :
    derivDV P S des a θ_val p θ =
      derivDV_lt P S des a θ_val p θ + derivDV_gt P S des a θ_val p θ +
        derivDV_eq P S des a θ_val p θ := by
  unfold derivDV derivDvV derivDV_lt derivDV_gt derivDV_eq
  set f : Fin P.L → Fin P.L → LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ := fun t i =>
    ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
      LC.lift P (derivBV P des a θ_val H t) *ᵥ
        LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
          (LC.insAt P i (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i))
          (LC.basisInput S false)
  have hlift_sum : ∀ (s : Finset (Fin P.L))
      (F : Fin P.L → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      LC.lift P (∑ i ∈ s, F i) = ∑ i ∈ s, LC.lift P (F i) := fun s F => by
    ext a b; simp [LC.lift, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  have hLHS : ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        LC.lift P (derivBVsum P des a θ_val H) *ᵥ
          ∑ i : Fin P.L, LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
            (LC.insAt P i (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i))
            (LC.basisInput S false) =
      ∑ t : Fin P.L, ∑ i : Fin P.L, f t i := by
    have hstep : ∀ H : LC.PIdx k,
        LC.lift P (derivBVsum P des a θ_val H) *ᵥ
          ∑ i : Fin P.L, LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
            (LC.insAt P i (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i))
            (LC.basisInput S false) =
        ∑ t : Fin P.L, ∑ i : Fin P.L,
          LC.lift P (derivBV P des a θ_val H t) *ᵥ
            LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
              (LC.insAt P i (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i))
              (LC.basisInput S false) := fun H => by
      rw [derivBVsum, hlift_sum, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun t _ => Matrix.mulVec_sum _ _ _
    simp_rw [hstep]
    calc ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k), ∑ t : Fin P.L, ∑ i : Fin P.L, _
        = ∑ t : Fin P.L, ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k), ∑ i : Fin P.L, _ :=
          Finset.sum_comm
      _ = ∑ t : Fin P.L, ∑ i : Fin P.L, ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k), _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hLHS]
  have hpt : ∀ t i : Fin P.L,
      f t i = (if (i : ℕ) < t then f t i else 0) +
        (if (t : ℕ) < i then f t i else 0) + (if i = t then f t i else 0) := by
    intro t i
    rcases lt_trichotomy (i : ℕ) (t : ℕ) with h | h | h
    · have hne : i ≠ t := fun he => by subst he; omega
      simp [h, not_lt.mpr h.le, hne]
    · have he : i = t := Fin.ext h
      subst he; simp
    · have hne : i ≠ t := fun he => by subst he; omega
      simp [h, not_lt.mpr h.le, hne]
  have hsplit : ∑ t : Fin P.L, ∑ i : Fin P.L, f t i =
      (∑ t : Fin P.L, ∑ i : Fin P.L, if (i : ℕ) < t then f t i else 0) +
      (∑ t : Fin P.L, ∑ i : Fin P.L, if (t : ℕ) < i then f t i else 0) +
      (∑ t : Fin P.L, ∑ i : Fin P.L, if i = t then f t i else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => hpt t i
  rw [hsplit]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun t _ => (Finset.sum_filter _ _).symm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm
  · exact Finset.sum_congr rfl fun t _ => by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl

end Splits

namespace LAppDerivUVAux

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]

set_option maxHeartbeats 1200000 in
/-- `derivBV` is supported on registers `≤ t` (after cancelling `r_{> t}` via `regKraus_complete`). -/
theorem derivBV_eq_prefix (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (a θ_val : ℝ) (H : LC.PIdx k) (t : Fin P.L) :
    SuppLERE (t : ℕ) (derivBV P des a θ_val H t) := by
  let ℛ := uvRefEnvRegs P.L k
  have hsupp_mul : ∀ (X Y : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      SuppLERE (t : ℕ) X → SuppLERE (t : ℕ) Y → SuppLERE (t : ℕ) (X * Y) := fun X Y hX hY r₁ r₂ e₁ e₂ => by
    have hsplit_e : ∀ (e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
        (fun j : Fin P.L => if (j : ℕ) < (t : ℕ) + 1 then e j else none) =
        (fun j : Fin P.L => if (j : ℕ) < (t : ℕ) + 1 then e j else none) := fun _ => rfl
    rw [Matrix.mul_apply]
    by_cases hgt : ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j
    · rw [if_pos hgt]
      rw [Matrix.mul_apply]
      calc ∑ p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k), X (r₁, e₁) p * Y p (r₂, e₂)
          = ∑ p ∈ Finset.univ.filter (fun p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) =>
              ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → p.2 j = e₁ j), X (r₁, e₁) p * Y p (r₂, e₂) := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
            rw [hX r₁ p.1 e₁ p.2, if_neg (fun h => hp (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj => (h j hj).symm⟩)), zero_mul]
        _ = ∑ p ∈ Finset.univ.filter (fun p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) =>
              ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → p.2 j = none),
              X (r₁, fun j => if (j : ℕ) < (t : ℕ) + 1 then e₁ j else none) p *
              Y p (r₂, fun j => if (j : ℕ) < (t : ℕ) + 1 then e₂ j else none) := by
            refine Finset.sum_bij (fun p _ => (p.1, fun j => if (j : ℕ) < (t : ℕ) + 1 then p.2 j else none))
              ?_ ?_ ?_ ?_
            · intro p _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro j hj; simp [not_lt.mpr hj]
            · intro p₁ hp₁ p₂ hp₂ heq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
              dsimp only at heq
              have h1p : p₁.1 = p₂.1 := (Prod.mk.inj heq).1
              have h2p := (Prod.mk.inj heq).2
              refine Prod.ext h1p (funext fun j => ?_)
              by_cases hj : (j : ℕ) < (t : ℕ) + 1
              · have := congrFun h2p j
                rw [if_pos hj, if_pos hj] at this
                exact this
              · exact (hp₁ j (Nat.le_of_not_lt hj)).trans (hp₂ j (Nat.le_of_not_lt hj)).symm
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              refine ⟨(p.1, fun j => if (j : ℕ) < (t : ℕ) + 1 then p.2 j else e₁ j),
                Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj => by simp [not_lt.mpr hj]⟩, ?_⟩
              refine Prod.ext rfl (funext fun j => ?_)
              by_cases hj : (j : ℕ) < (t : ℕ) + 1
              · simp [hj]
              · simp [hj, hp j (Nat.le_of_not_lt hj)]
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              rw [hX r₁ p.1 e₁ p.2, if_pos (fun j hj => (hp j hj).symm),
                  hY p.1 r₂ p.2 e₂, if_pos (fun j hj => (hp j hj).trans (hgt j hj))]
        _ = _ := by
            refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
            rw [hX r₁ p.1 _ p.2, if_neg (fun h => hp (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj => by
              have := h j hj; simp [not_lt.mpr hj] at this; exact this.symm⟩)), zero_mul]
    · rw [if_neg hgt]; refine Finset.sum_eq_zero fun p _ => ?_
      rw [hX r₁ p.1 e₁ p.2, hY p.1 r₂ p.2 e₂]
      split_ifs with h1 h2
      · exact absurd (fun j hj => (h1 j hj).trans (h2 j hj)) hgt
      · simp
      · simp
      · simp
  have hsupp_sum : ∀ {ι : Type} (s : Finset ι)
      (F : ι → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      (∀ i ∈ s, SuppLERE (t : ℕ) (F i)) → SuppLERE (t : ℕ) (∑ i ∈ s, F i) := fun s F hF r₁ r₂ e₁ e₂ => by
    simp only [Matrix.sum_apply]
    by_cases hgt : ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j
    · rw [if_pos hgt]; exact Finset.sum_congr rfl fun i hi => by rw [hF i hi r₁ r₂ e₁ e₂, if_pos hgt]
    · rw [if_neg hgt]; exact Finset.sum_eq_zero fun i hi => by rw [hF i hi r₁ r₂ e₁ e₂, if_neg hgt]
  have hsupp_smul : ∀ (z : ℂ) (X : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      SuppLERE (t : ℕ) X → SuppLERE (t : ℕ) (z • X) := fun z X hX r₁ r₂ e₁ e₂ => by
    simp only [Matrix.smul_apply, smul_eq_mul, hX r₁ r₂ e₁ e₂]; split_ifs <;> simp
  have hsupp_env : ∀ (j : Fin P.L), (j : ℕ) ≤ (t : ℕ) →
      ∀ (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
        SuppLERE (t : ℕ) (envRegOpRE (R := LC.Ref k) j M) := fun j hj M r₁ r₂ e₁ e₂ => by
    simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases hgt : ∀ s : Fin P.L, (t : ℕ) + 1 ≤ (s : ℕ) → e₁ s = e₂ s
    · rw [if_pos hgt]
      have hjt : (j : ℕ) < (t : ℕ) + 1 := by omega
      simp only [hjt, ↓reduceIte]
      congr 1; refine if_congr ?_ rfl rfl
      simp only [funext_iff]; constructor
      · intro h s; by_cases hsj : s = j
        · subst hsj; simp
        · by_cases hs : (s : ℕ) < (t : ℕ) + 1
          · have := h s
            rw [Function.update_of_ne hsj, Function.update_of_ne hsj] at this
            rw [Function.update_of_ne hsj, Function.update_of_ne hsj, if_pos hs, if_pos hs]
            exact this
          · rw [Function.update_of_ne hsj, Function.update_of_ne hsj, if_neg hs, if_neg hs]
      · intro h s; by_cases hsj : s = j
        · subst hsj; simp
        · by_cases hs : (s : ℕ) < (t : ℕ) + 1
          · have := h s
            rw [Function.update_of_ne hsj, Function.update_of_ne hsj, if_pos hs, if_pos hs] at this
            rw [Function.update_of_ne hsj, Function.update_of_ne hsj]
            exact this
          · simpa [Function.update_of_ne hsj] using hgt s (Nat.le_of_not_lt hs)
    · rw [if_neg hgt]
      by_cases hrr : r₁ = r₂
      · subst hrr; simp only [if_true, one_mul]
        refine if_neg fun hall => hgt fun s hs => ?_
        have hsj : s ≠ j := fun he => by subst he; omega
        simpa [Function.update_of_ne hsj] using congrFun hall s
      · simp [hrr]
  have hsupp_op1 : ∀ (a : TC.Addr P.L),
      (a = .ref ∨ ∃ s : Fin P.L, (s : ℕ) ≤ (t : ℕ) ∧ (a = .slotIn s ∨ a = .slotOut s)) →
      ∀ (M : CMatrix (TC.Dat k)), SuppLERE (t : ℕ) (ℛ.op1 a M) := fun a ha M r₁ r₂ e₁ e₂ => by
    simp only [TC.Regs.op1_apply, ℛ, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.link]
    rcases ha with rfl | ⟨s, hs, rfl | rfl⟩
    · simp only [TC.Lens.fst]
      cases (uvRefDataLens k).get r₁ <;> cases (uvRefDataLens k).get r₂ <;>
        simp only [Option.elim_none]
      all_goals try (split_ifs <;> rfl)
      by_cases hgt : ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j
      · rw [if_pos hgt]
        have heq : e₁ = e₂ ↔ (fun j : Fin P.L => if (j : ℕ) < (t : ℕ) + 1 then e₁ j else none) =
            (fun j : Fin P.L => if (j : ℕ) < (t : ℕ) + 1 then e₂ j else none) := by
          simp only [funext_iff]; refine forall_congr' fun j => ?_
          by_cases hj : (j : ℕ) < (t : ℕ) + 1
          · simp [hj]
          · simp [hj, hgt j (Nat.le_of_not_lt hj)]
        simp [Prod.ext_iff, heq]
      · rw [if_neg hgt]; split_ifs with h
        · exact (hgt fun j _ => congrFun (congrArg Prod.snd h) j).elim
        · rfl
    · have hst : (s : ℕ) < (t : ℕ) + 1 := by omega
      have hneq : ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → j ≠ s := fun j hj he => by subst he; omega
      simp only [TC.Lens.snd]
      by_cases hgt : ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j
      · rw [if_pos hgt]; dsimp only [TC.slotInLens, TC.Lens.pi, TC.Lens.option]
        simp only [hst, ↓reduceIte]
        cases (e₁ s).bind (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get with
        | none => cases (e₂ s).bind _ <;> rfl
        | some v => cases (e₂ s).bind (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get with
          | none => rfl
          | some v' =>
            dsimp only [Option.elim_some]
            have hcond : ((r₁, Function.update e₁ s (Option.map (fun a => TC.HasData.inField.set a v') (e₁ s))) = (r₂, e₂)) ↔
                ((r₁, Function.update (fun j : Fin P.L => if (j : ℕ) < (t : ℕ) + 1 then e₁ j else none) s
                  (Option.map (fun a => TC.HasData.inField.set a v') (e₁ s))) =
                (r₂, fun j : Fin P.L => if (j : ℕ) < (t : ℕ) + 1 then e₂ j else none)) := by
              simp only [Prod.ext_iff, funext_iff]
              refine and_congr_right fun _ => forall_congr' fun j => ?_
              by_cases hjs : j = s
              · subst hjs; simp only [Function.update_self, hst, ↓reduceIte]
              · by_cases hj : (j : ℕ) < (t : ℕ) + 1
                · simp only [Function.update_of_ne hjs, hj, ↓reduceIte]
                · simp only [Function.update_of_ne hjs, hj, ↓reduceIte, hgt j (Nat.le_of_not_lt hj)]
            by_cases hc : (r₁, Function.update e₁ s (Option.map (fun a => TC.HasData.inField.set a v') (e₁ s))) = (r₂, e₂)
            · rw [if_pos hc, if_pos (hcond.mp hc)]
            · rw [if_neg hc, if_neg (mt hcond.mpr hc)]
      · rw [if_neg hgt]; simp only [TC.slotInLens, TC.Lens.pi, TC.Lens.option]
        cases (e₁ s).bind (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get with
        | none => cases (e₂ s).bind _ <;> simp
        | some v => cases (e₂ s).bind (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get with
          | none => simp
          | some v' =>
            simp only; split_ifs with h
            · exact (hgt fun j hj => by
                simpa [Function.update_of_ne (hneq j hj)] using congrFun (congrArg Prod.snd h) j).elim
            · rfl
    · have hst : (s : ℕ) < (t : ℕ) + 1 := by omega
      have hneq : ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → j ≠ s := fun j hj he => by subst he; omega
      simp only [TC.Lens.snd]
      by_cases hgt : ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j
      · rw [if_pos hgt]; dsimp only [TC.slotOutLens, TC.Lens.pi, TC.Lens.option]
        simp only [hst, ↓reduceIte]
        cases (e₁ s).bind (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get with
        | none => cases (e₂ s).bind _ <;> rfl
        | some v => cases (e₂ s).bind (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get with
          | none => rfl
          | some v' =>
            dsimp only [Option.elim_some]
            have hcond : ((r₁, Function.update e₁ s (Option.map (fun a => TC.HasData.outField.set a v') (e₁ s))) = (r₂, e₂)) ↔
                ((r₁, Function.update (fun j : Fin P.L => if (j : ℕ) < (t : ℕ) + 1 then e₁ j else none) s
                  (Option.map (fun a => TC.HasData.outField.set a v') (e₁ s))) =
                (r₂, fun j : Fin P.L => if (j : ℕ) < (t : ℕ) + 1 then e₂ j else none)) := by
              simp only [Prod.ext_iff, funext_iff]
              refine and_congr_right fun _ => forall_congr' fun j => ?_
              by_cases hjs : j = s
              · subst hjs; simp only [Function.update_self, hst, ↓reduceIte]
              · by_cases hj : (j : ℕ) < (t : ℕ) + 1
                · simp only [Function.update_of_ne hjs, hj, ↓reduceIte]
                · simp only [Function.update_of_ne hjs, hj, ↓reduceIte, hgt j (Nat.le_of_not_lt hj)]
            by_cases hc : (r₁, Function.update e₁ s (Option.map (fun a => TC.HasData.outField.set a v') (e₁ s))) = (r₂, e₂)
            · rw [if_pos hc, if_pos (hcond.mp hc)]
            · rw [if_neg hc, if_neg (mt hcond.mpr hc)]
      · rw [if_neg hgt]; simp only [TC.slotOutLens, TC.Lens.pi, TC.Lens.option]
        cases (e₁ s).bind (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get with
        | none => cases (e₂ s).bind _ <;> simp
        | some v => cases (e₂ s).bind (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).get with
          | none => simp
          | some v' =>
            simp only; split_ifs with h
            · exact (hgt fun j hj => by
                simpa [Function.update_of_ne (hneq j hj)] using congrFun (congrArg Prod.snd h) j).elim
            · rfl
  -- Collapse `∑ r_{> t} (devSuffix r)ᴴ devSuffix r = 1` in `derivBV`!
  unfold derivBV
  by_cases hpt : P.pattern t = true
  · rw [if_pos hpt]
    let M (r : SampleSeq P.L des) : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
        (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
          (envRegOpRE s (if r s = none then ordProj k else 0) *
            envRegOpRE t (if r t = none then ordProj k else 0) *
            envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
            Ji ℛ des P.pattern a s r .ref *
            transURef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r (LC.pauli H)ᵀ *
            EstSample ℛ des P.pattern a s t r))
    have hM_supp : ∀ r, SuppLERE (t : ℕ) (M r) := fun r =>
      hsupp_sum (Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t)) _ fun s hs => by
        have hst : (s : ℕ) < t := (Finset.mem_filter.mp hs).2.2
        have hs_ne_t : s ≠ t := fun h => by subst h; omega
        have hJi : SuppLERE (t : ℕ) (Ji ℛ des P.pattern a s r .ref) := by
          rw [Ji_eq_pauli_sum ℛ des P.pattern a s r (by simp)]
          exact hsupp_smul _ _ (hsupp_sum _ _ fun Q _ =>
            hsupp_mul _ _ (hsupp_op1 .ref (Or.inl rfl) _)
              (hsupp_op1 (.slotIn s) (Or.inr ⟨s, hst.le, Or.inl rfl⟩) _))
        have hEst : SuppLERE (t : ℕ) (EstSample ℛ des P.pattern a s t r) := by
          rw [EstSample_eq_pauli_sum ℛ des P.pattern a hs_ne_t r]
          exact hsupp_smul _ _ (hsupp_sum _ _ fun Q _ =>
            hsupp_mul _ _ (hsupp_op1 (.slotOut s) (Or.inr ⟨s, hst.le, Or.inr rfl⟩) _)
              (hsupp_op1 (.slotOut t) (Or.inr ⟨t, le_rfl, Or.inr rfl⟩) _))
        exact hsupp_smul _ _ (hsupp_smul _ _ (hsupp_mul _ _ (hsupp_mul _ _ (hsupp_mul _ _ (hsupp_mul _ _
          (hsupp_mul _ _ (hsupp_mul _ _ (hsupp_env s hst.le _) (hsupp_env t le_rfl _))
            (hsupp_env s hst.le _)) (hsupp_env t le_rfl _)) hJi)
          (suppLE_transURef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r _)) hEst))
    have hM_dep : ∀ r r', (∀ j : Fin P.L, (j : ℕ) ≤ (t : ℕ) → r j = r' j) → M r = M r' :=
      fun r r' hrr => Finset.sum_congr rfl fun s hs => by
        have hst : (s : ℕ) < t := (Finset.mem_filter.mp hs).2.2
        have hJi := Ji_dependsBefore ℛ des P.pattern a s .ref r r' fun j hj => hrr j (by omega)
        have hEst := EstSample_dependsBefore ℛ des P.pattern a s t r r' fun j hj => hrr j (by omega)
        have hpri := Ui_dependsBefore des P.pattern θ_val t (LC.pauli H)ᵀ r r'
          fun j hj => hrr j (by omega)
        simp only [hrr s hst.le, hrr t le_rfl, hJi, hEst, transURef, hpri]
    -- Entrywise collapse of `∑ r, (devOutRef r)ᴴ * M r * devOutRef r` via `regKraus_complete`.
    have hcollapse : ∀ (r₁ r₂ : LC.Ref k) (e₁ e₂ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
        (∑ r : SampleSeq P.L des,
          (devOutRef (LC.Ref k) P.L des r)ᴴ * M r * devOutRef (LC.Ref k) P.L des r) (r₁, e₁) (r₂, e₂) =
        if ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j then
          ∑ r₀ ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
              ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → r j = none),
            ∑ a₁ ∈ Finset.univ.filter (fun e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) =>
                ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → e j = none),
              ∑ a₂ ∈ Finset.univ.filter (fun e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) =>
                  ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → e j = none),
                (∏ j ∈ Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < (t : ℕ) + 1),
                  star (regKraus des (r₀ j) (a₁ j) (e₁ j))) *
                M r₀ (r₁, a₁) (r₂, a₂) *
                (∏ j ∈ Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < (t : ℕ) + 1),
                  regKraus des (r₀ j) (a₂ j) (e₂ j))
        else 0 := fun r₁ r₂ e₁ e₂ => by
      let Sle := Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < (t : ℕ) + 1)
      let Sgt := Finset.univ.filter (fun j : Fin P.L => (t : ℕ) + 1 ≤ (j : ℕ))
      let Ele := Finset.univ.filter (fun e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) =>
        ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → e j = none)
      let trunc (e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) :=
        fun j => if (j : ℕ) < (t : ℕ) + 1 then e j else none
      let merge (a b : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) :=
        fun j => if (j : ℕ) < (t : ℕ) + 1 then a j else b j
      have hdev_entry : ∀ (r : SampleSeq P.L des) (q₁ q₂ : LC.Ref k)
          (f₁ f₂ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
          devOutRef (LC.Ref k) P.L des r (q₁, f₁) (q₂, f₂) =
            if q₁ = q₂ then ∏ j : Fin P.L, regKraus des (r j) (f₁ j) (f₂ j) else 0 :=
        fun r q₁ q₂ f₁ f₂ => by
          simp [devOutRef, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
      have hterm_r : ∀ r : SampleSeq P.L des,
          ((devOutRef (LC.Ref k) P.L des r)ᴴ * M r * devOutRef (LC.Ref k) P.L des r) (r₁, e₁) (r₂, e₂) =
          (∏ j ∈ Sgt, ((regKraus des (r j))ᴴ * regKraus des (r j)) (e₁ j) (e₂ j)) *
          (∑ a₁ ∈ Ele, ∑ a₂ ∈ Ele,
            (∏ j ∈ Sle, star (regKraus des (r j) (a₁ j) (e₁ j))) *
            M r (r₁, a₁) (r₂, a₂) *
            (∏ j ∈ Sle, regKraus des (r j) (a₂ j) (e₂ j))) := fun r => by
        rw [Matrix.mul_apply]
        have hstep1 : ∑ p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            ((devOutRef (LC.Ref k) P.L des r)ᴴ * M r) (r₁, e₁) p *
              devOutRef (LC.Ref k) P.L des r p (r₂, e₂) =
            ∑ f₁ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              ∑ f₂ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
                star (∏ j : Fin P.L, regKraus des (r j) (f₁ j) (e₁ j)) *
                M r (r₁, f₁) (r₂, f₂) *
                (∏ j : Fin P.L, regKraus des (r j) (f₂ j) (e₂ j)) := by
          rw [Fintype.sum_prod_type (f := fun p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => _),
            Finset.sum_eq_single r₂]
          · simp_rw [Matrix.mul_apply,
              Fintype.sum_prod_type (f := fun p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => _),
              Matrix.conjTranspose_apply, hdev_entry, if_true]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f₁ _ => ?_
            rw [Finset.sum_eq_single r₁]
            · simp only [if_true, Finset.sum_mul]
            · intro q _ hq; simp [hq]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro q _ hq; exact Finset.sum_eq_zero fun f₂ _ => by simp [hdev_entry, hq]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hstep1]
        have hpair : ∀ (f₁ f₂ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
            star (∏ j : Fin P.L, regKraus des (r j) (f₁ j) (e₁ j)) *
              M r (r₁, f₁) (r₂, f₂) *
              (∏ j : Fin P.L, regKraus des (r j) (f₂ j) (e₂ j)) =
            if ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → f₁ j = f₂ j then
              (∏ j ∈ Sgt, star (regKraus des (r j) (f₁ j) (e₁ j)) *
                  regKraus des (r j) (f₁ j) (e₂ j)) *
              ((∏ j ∈ Sle, star (regKraus des (r j) (f₁ j) (e₁ j))) *
                M r (r₁, trunc f₁) (r₂, trunc f₂) *
                (∏ j ∈ Sle, regKraus des (r j) (f₂ j) (e₂ j)))
            else 0 := fun f₁ f₂ => by
          rw [hM_supp r r₁ r₂ f₁ f₂]
          by_cases hgt : ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → f₁ j = f₂ j
          · rw [if_pos hgt, if_pos hgt]
            have hs1 : (∏ j : Fin P.L, regKraus des (r j) (f₁ j) (e₁ j)) =
                (∏ j ∈ Sle, regKraus des (r j) (f₁ j) (e₁ j)) *
                (∏ j ∈ Sgt, regKraus des (r j) (f₁ j) (e₁ j)) := by
              have := (Finset.prod_filter_mul_prod_filter_not Finset.univ
                (fun j : Fin P.L => (j : ℕ) < (t : ℕ) + 1) (fun j => regKraus des (r j) (f₁ j) (e₁ j))).symm
              simpa only [Sle, Sgt, not_lt] using this
            have hs2 : (∏ j : Fin P.L, regKraus des (r j) (f₂ j) (e₂ j)) =
                (∏ j ∈ Sle, regKraus des (r j) (f₂ j) (e₂ j)) *
                (∏ j ∈ Sgt, regKraus des (r j) (f₁ j) (e₂ j)) := by
              have := (Finset.prod_filter_mul_prod_filter_not Finset.univ
                (fun j : Fin P.L => (j : ℕ) < (t : ℕ) + 1) (fun j => regKraus des (r j) (f₂ j) (e₂ j))).symm
              rw [show (∏ j : Fin P.L, regKraus des (r j) (f₂ j) (e₂ j)) =
                  (∏ j ∈ Sle, regKraus des (r j) (f₂ j) (e₂ j)) *
                  (∏ j ∈ Sgt, regKraus des (r j) (f₂ j) (e₂ j)) by simpa only [Sle, Sgt, not_lt] using this]
              congr 1
              refine Finset.prod_congr rfl fun j hj => ?_
              rw [hgt j (Finset.mem_filter.mp hj).2]
            rw [hs1, hs2, star_mul', show star (∏ j ∈ Sgt, regKraus des (r j) (f₁ j) (e₁ j)) =
                ∏ j ∈ Sgt, star (regKraus des (r j) (f₁ j) (e₁ j)) from map_prod (starRingEnd ℂ) _ _,
              show star (∏ j ∈ Sle, regKraus des (r j) (f₁ j) (e₁ j)) =
                ∏ j ∈ Sle, star (regKraus des (r j) (f₁ j) (e₁ j)) from map_prod (starRingEnd ℂ) _ _,
              Finset.prod_mul_distrib]
            ring
          · rw [if_neg hgt, if_neg hgt]; ring
        simp_rw [hpair]
        let Egt := {j : Fin P.L // (t : ℕ) + 1 ≤ (j : ℕ)} → Option (LC.Lab2 k ⊕ LC.Lab2 k)
        let merge' (a : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) (b : Egt) :
            TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) :=
          fun j => if hj : (j : ℕ) < (t : ℕ) + 1 then a j else b ⟨j, Nat.le_of_not_lt hj⟩
        have htrunc_merge' : ∀ a (b : Egt), trunc (merge' a b) = trunc a := fun a b =>
          funext fun j => by dsimp [trunc, merge']; split_ifs <;> rfl
        have hbij : ∑ q ∈ (Finset.univ : Finset (TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) ×
                TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))).filter
              (fun q => ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → q.1 j = q.2 j),
              (∏ j ∈ Sgt, star (regKraus des (r j) (q.1 j) (e₁ j)) *
                  regKraus des (r j) (q.1 j) (e₂ j)) *
              ((∏ j ∈ Sle, star (regKraus des (r j) (q.1 j) (e₁ j))) *
                M r (r₁, trunc q.1) (r₂, trunc q.2) *
                (∏ j ∈ Sle, regKraus des (r j) (q.2 j) (e₂ j))) =
            ∑ z ∈ (Ele ×ˢ Ele) ×ˢ (Finset.univ : Finset Egt),
              (∏ j : {j : Fin P.L // (t : ℕ) + 1 ≤ (j : ℕ)},
                  star (regKraus des (r j.1) (z.2 j) (e₁ j.1)) *
                    regKraus des (r j.1) (z.2 j) (e₂ j.1)) *
              ((∏ j ∈ Sle, star (regKraus des (r j) (z.1.1 j) (e₁ j))) *
                M r (r₁, z.1.1) (r₂, z.1.2) *
                (∏ j ∈ Sle, regKraus des (r j) (z.1.2 j) (e₂ j))) := by
          symm; refine Finset.sum_bij (fun z _ => (merge' z.1.1 z.2, merge' z.1.2 z.2)) ?_ ?_ ?_ ?_
          · intro ⟨⟨a₁, a₂⟩, b⟩ _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, merge']
            intro j hj; simp [not_lt.mpr hj]
          · intro ⟨⟨a₁, a₂⟩, b⟩ h1 ⟨⟨a₁', a₂'⟩, b'⟩ h2 heq
            simp only [Finset.mem_product, Ele, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            simp only [Prod.mk.injEq, funext_iff, merge'] at heq
            refine Prod.ext (Prod.ext (funext fun j => ?_) (funext fun j => ?_)) (funext fun ⟨j, hj⟩ => ?_)
            · by_cases hj : (j : ℕ) < (t : ℕ) + 1
              · simpa [hj] using heq.1 j
              · exact (h1.1.1 j (Nat.le_of_not_lt hj)).trans (h2.1.1 j (Nat.le_of_not_lt hj)).symm
            · by_cases hj : (j : ℕ) < (t : ℕ) + 1
              · simpa [hj] using heq.2 j
              · exact (h1.1.2 j (Nat.le_of_not_lt hj)).trans (h2.1.2 j (Nat.le_of_not_lt hj)).symm
            · simpa [not_lt.mpr hj] using heq.1 j
          · intro ⟨f₁, f₂⟩ hf
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
            refine ⟨((trunc f₁, trunc f₂), fun j => f₁ j.1),
              Finset.mem_product.2 ⟨Finset.mem_product.2
                ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj => by
                  dsimp only [trunc]; exact if_neg (not_lt.mpr hj)⟩,
                 Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj => by
                  dsimp only [trunc]; exact if_neg (not_lt.mpr hj)⟩⟩,
                Finset.mem_univ _⟩,
              Prod.ext (funext fun j => by dsimp only [merge', trunc]; split_ifs <;> rfl)
                (funext fun j => by
                  dsimp only [merge', trunc]; split_ifs with hj
                  · rfl
                  · exact hf j (Nat.le_of_not_lt hj))⟩
          · intro ⟨⟨a₁, a₂⟩, b⟩ h1
            simp only [Finset.mem_product, Ele, Finset.mem_filter, Finset.mem_univ, true_and] at h1
            have ha1 : trunc a₁ = a₁ := funext fun j => by
              dsimp [trunc]; split_ifs with hj
              · rfl
              · exact (h1.1.1 j (Nat.le_of_not_lt hj)).symm
            have ha2 : trunc a₂ = a₂ := funext fun j => by
              dsimp [trunc]; split_ifs with hj
              · rfl
              · exact (h1.1.2 j (Nat.le_of_not_lt hj)).symm
            rw [htrunc_merge', htrunc_merge', ha1, ha2]
            congr 1
            · refine Finset.prod_bij (fun (j : {j : Fin P.L // (t : ℕ) + 1 ≤ (j : ℕ)}) _ => j.1)
                (fun j _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
                (fun j _ => by dsimp only [merge']; rw [dif_neg (not_lt.mpr j.2)])
            · congr 1
              · congr 1; refine Finset.prod_congr rfl fun j hj => by
                  have hj' : (j : ℕ) < (t : ℕ) + 1 := (Finset.mem_filter.mp hj).2
                  dsimp only [merge']; rw [dif_pos hj']
              · refine Finset.prod_congr rfl fun j hj => by
                  have hj' : (j : ℕ) < (t : ℕ) + 1 := (Finset.mem_filter.mp hj).2
                  dsimp only [merge']; rw [dif_pos hj']
        rw [← Fintype.sum_prod_type', ← Finset.sum_filter, hbij, Finset.sum_product]
        have hsum_b : ∑ b : Egt, ∏ j : {j : Fin P.L // (t : ℕ) + 1 ≤ (j : ℕ)},
              star (regKraus des (r j.1) (b j) (e₁ j.1)) * regKraus des (r j.1) (b j) (e₂ j.1) =
            ∏ j ∈ Sgt, ((regKraus des (r j))ᴴ * regKraus des (r j)) (e₁ j) (e₂ j) := by
          rw [← Fintype.prod_sum (fun (j : {j : Fin P.L // (t : ℕ) + 1 ≤ (j : ℕ)})
            (o : Option (LC.Lab2 k ⊕ LC.Lab2 k)) =>
            star (regKraus des (r j.1) o (e₁ j.1)) * regKraus des (r j.1) o (e₂ j.1))]
          refine Finset.prod_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
          · intro j _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩
          · intro j₁ _ j₂ _ h; exact Subtype.ext h
          · intro j hj; exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
          · intro j _; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
        calc ∑ p ∈ Ele ×ˢ Ele, ∑ b : Egt,
              (∏ j : {j : Fin P.L // (t : ℕ) + 1 ≤ (j : ℕ)},
                star (regKraus des (r j.1) (b j) (e₁ j.1)) * regKraus des (r j.1) (b j) (e₂ j.1)) *
              ((∏ j ∈ Sle, star (regKraus des (r j) (p.1 j) (e₁ j))) *
                M r (r₁, p.1) (r₂, p.2) *
                (∏ j ∈ Sle, regKraus des (r j) (p.2 j) (e₂ j)))
            = (∑ b : Egt, ∏ j : {j : Fin P.L // (t : ℕ) + 1 ≤ (j : ℕ)},
                star (regKraus des (r j.1) (b j) (e₁ j.1)) * regKraus des (r j.1) (b j) (e₂ j.1)) *
              ∑ p ∈ Ele ×ˢ Ele,
                (∏ j ∈ Sle, star (regKraus des (r j) (p.1 j) (e₁ j))) *
                  M r (r₁, p.1) (r₂, p.2) *
                  (∏ j ∈ Sle, regKraus des (r j) (p.2 j) (e₂ j)) := by
              simp_rw [← Finset.sum_mul]
              rw [Finset.mul_sum]
          _ = _ := by rw [hsum_b, Finset.sum_product]
      rw [Matrix.sum_apply, Finset.sum_congr rfl fun r _ => hterm_r r]
      -- Split `r` into `r_{≤ t}` and `r_{> t}` and apply `regKraus_complete`!
      let Rle := Finset.univ.filter (fun r : SampleSeq P.L des =>
        ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → r j = none)
      let Rgt := {j : Fin P.L // (t : ℕ) + 1 ≤ (j : ℕ)} → SampleRec des
      let mergeR (r₀ : SampleSeq P.L des) (rg : Rgt) : SampleSeq P.L des :=
        fun j => if hj : (j : ℕ) < (t : ℕ) + 1 then r₀ j else rg ⟨j, Nat.le_of_not_lt hj⟩
      calc ∑ r : SampleSeq P.L des,
            (∏ j ∈ Sgt, ((regKraus des (r j))ᴴ * regKraus des (r j)) (e₁ j) (e₂ j)) *
            (∑ a₁ ∈ Ele, ∑ a₂ ∈ Ele,
              (∏ j ∈ Sle, star (regKraus des (r j) (a₁ j) (e₁ j))) *
              M r (r₁, a₁) (r₂, a₂) *
              (∏ j ∈ Sle, regKraus des (r j) (a₂ j) (e₂ j)))
          = ∑ p ∈ Rle ×ˢ (Finset.univ : Finset Rgt),
              (∏ j : {j : Fin P.L // (t : ℕ) + 1 ≤ (j : ℕ)},
                ((regKraus des (p.2 j))ᴴ * regKraus des (p.2 j)) (e₁ j.1) (e₂ j.1)) *
              (∑ a₁ ∈ Ele, ∑ a₂ ∈ Ele,
                (∏ j ∈ Sle, star (regKraus des (p.1 j) (a₁ j) (e₁ j))) *
                M p.1 (r₁, a₁) (r₂, a₂) *
                (∏ j ∈ Sle, regKraus des (p.1 j) (a₂ j) (e₂ j))) := by
            symm; refine Finset.sum_bij (fun p _ => mergeR p.1 p.2) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro ⟨r1, g1⟩ h1 ⟨r2, g2⟩ h2 heq
              simp only [Finset.mem_product, Rle, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              simp only [funext_iff, mergeR] at heq
              refine Prod.ext (funext fun j => ?_) (funext fun ⟨j, hj⟩ => ?_)
              · by_cases hj : (j : ℕ) < (t : ℕ) + 1
                · simpa [hj] using heq j
                · exact (h1.1 j (Nat.le_of_not_lt hj)).trans (h2.1 j (Nat.le_of_not_lt hj)).symm
              · simpa [not_lt.mpr hj] using heq j
            · intro r _
              refine ⟨(fun j => if (j : ℕ) < (t : ℕ) + 1 then r j else none, fun j => r j.1),
                Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj => by
                  simp [not_lt.mpr hj]⟩, Finset.mem_univ _⟩,
                funext fun j => by dsimp [mergeR]; split_ifs <;> rfl⟩
            · intro ⟨r₀, rg⟩ _
              have hm : M (mergeR r₀ rg) = M r₀ :=
                hM_dep _ _ fun j hj => by dsimp only [mergeR]; rw [dif_pos (Nat.lt_succ_of_le hj)]
              rw [hm]; congr 1
              · refine Finset.prod_bij (fun (j : {j : Fin P.L // (t : ℕ) + 1 ≤ (j : ℕ)}) _ => j.1)
                  (fun j _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
                  (fun j _ => by dsimp only [mergeR]; rw [dif_neg (not_lt.mpr j.2)])
              · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
                congr 1
                · congr 1; refine Finset.prod_congr rfl fun j hj => by
                    dsimp only [mergeR]; rw [dif_pos (Finset.mem_filter.mp hj).2]
                · refine Finset.prod_congr rfl fun j hj => by
                    dsimp only [mergeR]; rw [dif_pos (Finset.mem_filter.mp hj).2]
        _ = (∑ rg : Rgt, ∏ j : {j : Fin P.L // (t : ℕ) + 1 ≤ (j : ℕ)},
              ((regKraus des (rg j))ᴴ * regKraus des (rg j)) (e₁ j.1) (e₂ j.1)) *
            ∑ r₀ ∈ Rle, ∑ a₁ ∈ Ele, ∑ a₂ ∈ Ele,
              (∏ j ∈ Sle, star (regKraus des (r₀ j) (a₁ j) (e₁ j))) *
              M r₀ (r₁, a₁) (r₂, a₂) *
              (∏ j ∈ Sle, regKraus des (r₀ j) (a₂ j) (e₂ j)) := by
            rw [Finset.sum_product]
            simp_rw [← Finset.sum_mul]
            rw [Finset.mul_sum]
        _ = _ := by
            have hcomp : ∑ rg : Rgt, ∏ j : {j : Fin P.L // (t : ℕ) + 1 ≤ (j : ℕ)},
                  ((regKraus des (rg j))ᴴ * regKraus des (rg j)) (e₁ j.1) (e₂ j.1) =
                if ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j then 1 else 0 := by
              rw [← Fintype.prod_sum (fun (j : {j : Fin P.L // (t : ℕ) + 1 ≤ (j : ℕ)}) (x : SampleRec des) =>
                ((regKraus des x)ᴴ * regKraus des x) (e₁ j.1) (e₂ j.1))]
              have hfac : ∀ j : {j : Fin P.L // (t : ℕ) + 1 ≤ (j : ℕ)},
                  ∑ x : SampleRec des, ((regKraus des x)ᴴ * regKraus des x) (e₁ j.1) (e₂ j.1) =
                    if e₁ j.1 = e₂ j.1 then 1 else 0 := fun j => by
                have := congrFun (congrFun (regKraus_complete des) (e₁ j.1)) (e₂ j.1)
                simpa [Matrix.sum_apply, Matrix.one_apply] using this
              simp_rw [hfac]
              by_cases hgt : ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j
              · rw [if_pos hgt]
                exact Finset.prod_eq_one fun j _ => if_pos (hgt j.1 j.2)
              · rw [if_neg hgt]; push Not at hgt; obtain ⟨j, hj, hne⟩ := hgt
                exact Finset.prod_eq_zero (Finset.mem_univ ⟨j, hj⟩) (if_neg hne)
            rw [hcomp]
            split_ifs <;> simp [Rle, Ele, Sle]
    have hsum_eq : ∀ (r₁' r₂' : LC.Ref k) (e₁' e₂' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
        (∑ r : SampleSeq P.L des,
          (devOutRef (LC.Ref k) P.L des r)ᴴ * M r * devOutRef (LC.Ref k) P.L des r) (r₁', e₁') (r₂', e₂') =
        ∑ r : SampleSeq P.L des,
          ((devOutRef (LC.Ref k) P.L des r)ᴴ * M r * devOutRef (LC.Ref k) P.L des r) (r₁', e₁') (r₂', e₂') :=
      fun _ _ _ _ => by simp only [Matrix.sum_apply]
    intro r₁ r₂ e₁ e₂
    rw [hcollapse r₁ r₂ e₁ e₂]
    split_ifs with hgt
    · rw [hcollapse r₁ r₂ _ _]
      rw [if_pos (fun j hj => by simp [not_lt.mpr hj])]
      refine Finset.sum_congr rfl fun r₀ _ => Finset.sum_congr rfl fun a₁ _ =>
        Finset.sum_congr rfl fun a₂ _ => ?_
      congr 1; congr 1
      · refine Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
      · refine Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
    · rfl
  · rw [if_neg hpt]; intro r₁ r₂ e₁ e₂; simp

set_option maxHeartbeats 2000000 in
theorem commute_envRegOpRE_diag_bf_T
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (des : Design (TC.Dat k))
    (j : Fin P.L) (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ)
    (hd : ∀ c' c, (ordPart c').map (fun x => (x.1, x.2.1)) =
        (ordPart c).map (fun x => (x.1, x.2.1)) → d c' = d c)
    (θ_val : ℝ) (t : Fin P.L) (r : SampleSeq P.L des) :
    Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d))
      (transCalibDiffRef P des θ_val t r) := by
  let ℛ := uvRefEnvRegs P.L k
  let Dj := envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d)
  have hop1 : ∀ (q : TC.Addr P.L) (M : CMatrix (TC.Dat k)), Commute Dj (ℛ.op1 q M) :=
    commute_envRegOpRE_diag_bf_op1 P j d hd
  unfold transCalibDiffRef
  exact ((Commute.sum_right _ _ _ fun H _ =>
    ((hop1 (.slotIn t) _).mul_right (hop1 (.slotIn t) _))).smul_right _).sub_right
    ((hop1 (.slotIn t) 1).smul_right _)

set_option maxHeartbeats 800000 in
/-- A diagonal operator depending only on the side and sign commutes with the
single-register operators, sampled tests and centered local difference. -/
theorem commute_envRegOpRE_diag_bf
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (des : Design (TC.Dat k))
    (j : Fin P.L) (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ)
    (hd : ∀ c' c, (ordPart c').map (fun x => (x.1, x.2.1)) =
        (ordPart c).map (fun x => (x.1, x.2.1)) → d c' = d c) :
    let ℛ := uvRefEnvRegs P.L k
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    let Dj := envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d)
    (∀ (q : TC.Addr P.L) (M : CMatrix (TC.Dat k)), Commute Dj (ℛ.op1 q M)) ∧
    (∀ (a : ℝ) (s : Fin P.L) (r : SampleSeq P.L des), Commute Dj (Ji ℛ des P.pattern a s r .ref)) ∧
    (∀ (a : ℝ) (s t : Fin P.L), s ≠ t → ∀ r : SampleSeq P.L des,
      Commute Dj (EstSample ℛ des P.pattern a s t r)) ∧
    (∀ (θ_val : ℝ) (t : Fin P.L) (r : SampleSeq P.L des),
      Commute Dj (transCalibDiffRef P des θ_val t r)) ∧
    (∀ (a : ℝ) (t : Fin P.L) (r : SampleSeq P.L des),
      Commute Dj (FtRef P rL hrL des a t r)) := by
  intro ℛ rL hrL Dj
  have hop1 : ∀ (q : TC.Addr P.L) (M : CMatrix (TC.Dat k)), Commute Dj (ℛ.op1 q M) :=
    commute_envRegOpRE_diag_bf_op1 P j d hd
  have hJi : ∀ (a : ℝ) (s : Fin P.L) (r : SampleSeq P.L des), Commute Dj (Ji ℛ des P.pattern a s r .ref) := fun a s r => by
    rw [Ji_eq_pauli_sum ℛ des P.pattern a s r (by simp)]
    exact (Commute.sum_right _ _ _ fun Q _ => (hop1 .ref _).mul_right (hop1 (.slotIn s) _)).smul_right _
  have hEst : ∀ (a : ℝ) (s t : Fin P.L), s ≠ t → ∀ r : SampleSeq P.L des,
      Commute Dj (EstSample ℛ des P.pattern a s t r) := fun a s t hst r => by
    rw [EstSample_eq_pauli_sum ℛ des P.pattern a hst r]
    exact (Commute.sum_right _ _ _ fun Q _ => (hop1 (.slotOut s) _).mul_right (hop1 (.slotOut t) _)).smul_right _
  have hT := commute_envRegOpRE_diag_bf_T P des j d hd
  have hFt := commute_envRegOpRE_diag_bf_Ft P des j d hd
  exact ⟨hop1, hJi, hEst, hT, hFt⟩

end LAppDerivUVAux

end

end Indefinite.LApp.Sampled
