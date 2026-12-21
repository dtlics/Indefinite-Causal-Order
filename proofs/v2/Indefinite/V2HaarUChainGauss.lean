import Indefinite.V2HaarUReserve
import Indefinite.LAppDerivUGaussian

/-! # Block independence and Gaussian contraction for the sampled insertion -/

set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT
open Indefinite.LApp.LAppDerivUVAAux hiding supA_liftSupRE_transJRef norm_transJRef_le_eight comm_envRegOp_transJ_Lt_uva supA_transJRef_blockIndep transJRef_commute_op1_uva Ct_blockIndep_and_norm_uva supA_signedL_pair_to_gaussNu2

namespace Indefinite.LApp.Sampled
noncomputable section
section DerivU
variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
namespace LAppDerivUVAAux
section DerivUHSqLe
variable {k D : ℕ}

open Classical in
set_option maxHeartbeats 4800000 in
theorem Ct_blockIndep_and_norm_uva (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D)
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (t : Fin P.L) (ht : P.pattern t = true) (r : SampleSeq P.L des)
    (S_pos S_neg : Finset (TC.Addr P.L))
    (hmem_slot : ∀ a ∈ S_pos ∪ S_neg, ∃ s : Fin P.L, a = .slotOut s ∧ P.pattern s = false ∧ s < t)
    (p₁ : Fin S_pos.card → TC.Addr P.L) (p₂ : Fin S_neg.card → TC.Addr P.L)
    (hp₁_mem : ∀ j, p₁ j ∈ S_pos) (hp₂_mem : ∀ j, p₂ j ∈ S_neg)
    (v₀ : TC.Dat k × QIT.TensorPower (TC.Dat k) S_pos.card × QIT.TensorPower (TC.Dat k) S_neg.card) :
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k)) (rL.fst (β := SupRem k HP.m))
      TC.Lens.Lawful.empty hrL.fst
    let Y : TC.Addr P.L := .slotOut t
    let ℓ₁₂ := (sitesLens ℛ_s p₁).pair (sitesLens ℛ_s p₂)
    let ℓ := (ℛ_s.lens Y).pair ℓ₁₂
    let C_t : CMatrix (LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k)) :=
      (8⁻¹ : ℂ) • (supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des HP.a t r) *
        ordSideOp P (LC.Ref k × SupRem k HP.m) k t)
    let ΩOut := LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k)
    let Iω := {z : ΩOut // ℓ.get z = some v₀}
    letI : Fintype Iω := Subtype.fintype _
    let C_0 : Matrix Iω Iω ℂ := Matrix.of fun z₁ z₂ => C_t (ℓ.set z₁.1 v₀) (ℓ.set z₂.1 v₀)
    ℓ.Lawful →
    BlockIndep ℓ v₀ C_t ∧ ‖C_0‖ ≤ 1 := by
  intro rL hrL ℛ_s Y ℓ₁₂ ℓ C_t ΩOut Iω C_0 hℓ
  letI : Fintype Iω := Subtype.fintype _
  have hC_bi : BlockIndep ℓ v₀ C_t := by
    have hind_out : ∀ (a : TC.Addr P.L), (∀ s : Fin P.L, a ≠ .slotOut s) → (ℛ_s.lens a).Indep ℓ := fun a ha => by
      have hind_sites : ∀ {m : ℕ} (q : Fin m → TC.Addr P.L), (∀ j, a ≠ q j) →
          (ℛ_s.lens a).Indep (sitesLens ℛ_s q) := fun {m} q hq =>
        (indep_sitesLens ℛ_s q hq)
      have haY : a ≠ Y := ha t
      have ha1 : ∀ j, a ≠ p₁ j := fun j h => by
        obtain ⟨s, hs, _, _⟩ := hmem_slot (p₁ j) (Finset.mem_union_left _ (hp₁_mem j))
        exact ha s (h.trans hs)
      have ha2 : ∀ j, a ≠ p₂ j := fun j h => by
        obtain ⟨s, hs, _, _⟩ := hmem_slot (p₂ j) (Finset.mem_union_right _ (hp₂_mem j))
        exact ha s (h.trans hs)
      exact (ℛ_s.indep a Y haY).pair_right ((hind_sites p₁ ha1).pair_right (hind_sites p₂ ha2))
    have hT_bi := supA_transJRef_blockIndep (m := HP.m) P S des HP.a t r hℓ v₀ fun a ha =>
      hind_out a fun s hs => by
        rcases ha with rfl | rfl <;> cases hs
    have hpres_ord : ∀ (z : ΩOut) (v : TC.Dat k × QIT.TensorPower (TC.Dat k) S_pos.card × QIT.TensorPower (TC.Dat k) S_neg.card),
        (ordPart ((ℓ.set z v).2.2 t)).map Prod.fst = (ordPart (z.2.2 t)).map Prod.fst := fun z v => by
      have hset_out : ∀ (s : Fin P.L) (w : TC.Dat k) (x : ΩOut),
          (ordPart (((ℛ_s.lens (.slotOut s)).set x w).2.2 t)).map Prod.fst = (ordPart (x.2.2 t)).map Prod.fst := fun s w x => by
        by_cases hst : s = t
        · subst s
          simp only [ℛ_s, TC.Regs.cfg, TC.cfgLens, TC.refEnvLens, TC.Lens.snd, TC.Lens.pi,
            TC.slotOutLens, Function.update_self]
          exact ordPart_set_out_uva (x.2.2 t) w
        · simp only [ℛ_s, TC.Regs.cfg, TC.cfgLens, TC.refEnvLens, TC.Lens.snd, TC.Lens.pi,
            TC.slotOutLens, Function.update_of_ne (Ne.symm hst)]
      have hset_sites : ∀ {m : ℕ} (q : Fin m → TC.Addr P.L) (hq : ∀ j, ∃ s, q j = .slotOut s)
          (w : QIT.TensorPower (TC.Dat k) m) (x : ΩOut),
          (ordPart (((sitesLens ℛ_s q).set x w).2.2 t)).map Prod.fst = (ordPart (x.2.2 t)).map Prod.fst := by
        intro m; induction m with
        | zero => intro _ _ _ _; rfl
        | succ m ih =>
          intro q hq w x
          obtain ⟨s₀, hs₀⟩ := hq 0
          change (ordPart ((if ((ℛ_s.lens (q 0)).get x).isSome ∧ ((sitesLens ℛ_s (fun j : Fin m => q j.succ)).get x).isSome
            then (ℛ_s.lens (q 0)).set ((sitesLens ℛ_s (fun j : Fin m => q j.succ)).set x w.2) w.1 else x).2.2 t)).map Prod.fst = _
          split_ifs
          · rw [hs₀, hset_out s₀, ih (fun j => q j.succ) (fun j => hq j.succ)]
          · rfl
      change (ordPart ((if ((ℛ_s.lens Y).get z).isSome ∧ (ℓ₁₂.get z).isSome
        then (ℛ_s.lens Y).set (ℓ₁₂.set z v.2) v.1 else z).2.2 t)).map Prod.fst = _
      split_ifs
      · rw [hset_out t]
        change (ordPart ((if ((sitesLens ℛ_s p₁).get z).isSome ∧ ((sitesLens ℛ_s p₂).get z).isSome
          then (sitesLens ℛ_s p₁).set ((sitesLens ℛ_s p₂).set z v.2.2) v.2.1 else z).2.2 t)).map Prod.fst = _
        split_ifs
        · rw [hset_sites p₁ (fun j => let ⟨s, hs, _, _⟩ := hmem_slot (p₁ j) (Finset.mem_union_left _ (hp₁_mem j)); ⟨s, hs⟩),
            hset_sites p₂ (fun j => let ⟨s, hs, _, _⟩ := hmem_slot (p₂ j) (Finset.mem_union_right _ (hp₂_mem j)); ⟨s, hs⟩)]
        · rfl
      · rfl
    exact blockIndep_smul _ (blockIndep_mul hℓ hT_bi (blockIndep_ordSideOp P t ht ℓ hℓ v₀ hpres_ord))
  have hC_sq : ∀ v : ΩOut → ℂ, ∑ ω, ‖(C_t *ᵥ v) ω‖ ^ 2 ≤ ∑ ω, ‖v ω‖ ^ 2 := fun v => by
    have hO1_sq : ∑ ω, ‖(ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ v) ω‖ ^ 2 ≤ ∑ ω, ‖v ω‖ ^ 2 := by
      have hdiag := ordPairOp_true_one_eq_diagonal_uva (k := k)
      simp only [ordSideOp, ht, Matrix.mulVec, dotProduct, envRegOp_apply]
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [Finset.sum_eq_single ω]
      · simp only [and_self, if_true, hdiag, Matrix.diagonal_apply]
        cases ordPart (ω.2.2 t) with
        | none => simp
        | some q => rcases q with ⟨b', f', u', v'⟩; dsimp only; split_ifs <;> simp
      · intro ω' _ hne
        by_cases hbase : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1 ∧ Function.update ω.2.2 t none = Function.update ω'.2.2 t none
        · rw [if_pos hbase, hdiag, Matrix.diagonal_apply]
          have hjt : ω.2.2 t ≠ ω'.2.2 t := fun he => hne (Prod.ext hbase.1.symm (Prod.ext hbase.2.1.symm (funext fun q => by
            by_cases hq : q = t
            · subst hq; exact he.symm
            · simpa [hq] using (congrFun hbase.2.2 q).symm)))
          simp [hjt]
        · simp [hbase]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    have hT8_sq := mulVec_normSq_supA_liftSupRE_le (m := HP.m) (X := (Fin 2 × Fin D) × P.Junk) P
      (transJRef P rL hrL des HP.a t r) (by norm_num)
      (norm_transJRef_le_eight P des HP hk hc hlam t r)
      (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ v)
    calc ∑ ω, ‖(C_t *ᵥ v) ω‖ ^ 2
        = ((8 : ℝ)⁻¹ ^ 2) * ∑ ω, ‖(supA_liftSupRE (m := HP.m) (X := (Fin 2 × Fin D) × P.Junk) P
            (transJRef P rL hrL des HP.a t r) *ᵥ
            (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ v)) ω‖ ^ 2 := by
          simp only [C_t, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω _ => by simp [Pi.smul_apply, mul_pow, norm_mul]
      _ ≤ (8 : ℝ)⁻¹ ^ 2 * ((8 : ℝ) ^ 2 * ∑ ω, ‖(ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ v) ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hT8_sq (by norm_num)
      _ = ∑ ω, ‖(ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ v) ω‖ ^ 2 := by ring
      _ ≤ ∑ ω, ‖v ω‖ ^ 2 := hO1_sq
  have hC0_norm : ‖C_0‖ ≤ 1 := by
    refine (norm_le_iff_mulVec_normSq_uva C_0 zero_le_one).2 fun u => ?_
    let v : ΩOut → ℂ := fun ω => if h : ℓ.get ω = some v₀ then u ⟨ω, h⟩ else 0
    have hval : ∀ z : Iω, (C_0 *ᵥ u) z = (C_t *ᵥ v) z.1 := fun z => by
      simp only [Matrix.mulVec, dotProduct, C_0, Matrix.of_apply, v]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun z' : Iω => z'.1))]
      · rw [Finset.sum_image fun _ _ _ _ h => Subtype.ext h]
        exact Finset.sum_congr rfl fun z' _ => by
          rw [dif_pos z'.2, hℓ.set_get z.1 v₀ z.2, hℓ.set_get z'.1 v₀ z'.2]
      · intro ω _ hnot
        have hn : ℓ.get ω ≠ some v₀ := fun h => hnot (Finset.mem_image.2 ⟨⟨ω, h⟩, Finset.mem_univ _, rfl⟩)
        simp [hn]
    have hnorm_v : ∑ ω : ΩOut, ‖v ω‖ ^ 2 = ∑ z : Iω, ‖u z‖ ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun z' : Iω => z'.1))]
      · rw [Finset.sum_image fun _ _ _ _ h => Subtype.ext h]
        exact Finset.sum_congr rfl fun z' _ => by simp [v, z'.2]
      · intro ω _ hnot
        have hn : ℓ.get ω ≠ some v₀ := fun h => hnot (Finset.mem_image.2 ⟨⟨ω, h⟩, Finset.mem_univ _, rfl⟩)
        simp [v, hn]
    have hsub : ∑ z : Iω, ‖(C_t *ᵥ v) z.1‖ ^ 2 ≤ ∑ ω : ΩOut, ‖(C_t *ᵥ v) ω‖ ^ 2 := by
      have himg : ∑ z : Iω, ‖(C_t *ᵥ v) z.1‖ ^ 2 =
          ∑ ω ∈ Finset.univ.image (fun z' : Iω => z'.1), ‖(C_t *ᵥ v) ω‖ ^ 2 :=
        (Finset.sum_image (f := fun ω => ‖(C_t *ᵥ v) ω‖ ^ 2) fun _ _ _ _ h => Subtype.ext h).symm
      rw [himg]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    rw [one_pow, one_mul]
    calc ∑ z : Iω, ‖(C_0 *ᵥ u) z‖ ^ 2
        = ∑ z : Iω, ‖(C_t *ᵥ v) z.1‖ ^ 2 := Finset.sum_congr rfl fun z _ => by rw [hval z]
      _ ≤ ∑ ω : ΩOut, ‖(C_t *ᵥ v) ω‖ ^ 2 := hsub
      _ ≤ ∑ ω : ΩOut, ‖v ω‖ ^ 2 := hC_sq v
      _ = ∑ z : Iω, ‖u z‖ ^ 2 := hnorm_v
  exact ⟨hC_bi, hC0_norm⟩

open Classical in
set_option maxHeartbeats 22000000 in
/-- Explicit, continuous reduction of a single `(t, r, rs)` signed-Bell term (with the contraction
`C_t := 8⁻¹ • (transJRef t r * ordSideOp t)`) to `d_with ≤ d_t` over `cgaussPi × cgaussPi`,
preserving `res_countWeight2` and joint continuity in `(g, p)`. -/
theorem supA_signedL_pair_to_gaussNu2 (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (t : Fin P.L) (ht : P.pattern t = true) (r : SampleSeq P.L des)
    (rs : Fin P.L → SignedLRec des)
    (hsurv : ∀ s : Fin P.L, (!P.pattern s && decide (s < t)) = false → ∀ b f, rs s ≠ .survive b f)
    (rf : (TC.Dat k × TC.Dat k → ℂ) → LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (hrf_cont : Continuous rf) :
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k)) (rL.fst (β := SupRem k HP.m))
      TC.Lens.Lawful.empty hrL.fst
    let S_pos := signedLPosAddrs rs
    let S_neg := signedLNegAddrs rs
    let k₁ := S_pos.card
    let k₂ := S_neg.card
    let mask : Fin P.L → Bool := fun s => !P.pattern s && decide (s < t)
    let C_t : CMatrix (LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k)) :=
      (8⁻¹ : ℂ) • (supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des HP.a t r) *
        ordSideOp P (LC.Ref k × SupRem k HP.m) k t)
    let η (g : TC.Dat k × TC.Dat k → ℂ) :=
      signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask rs *ᵥ rf g
    ∃ (Z_t : Type) (_ : Fintype Z_t) (_ : DecidableEq Z_t)
      (α_t : Type) (_ : Fintype α_t)
      (ξ_t : (TC.Dat k × TC.Dat k → ℂ) → α_t →
        Z_t × TensorPowerProfile (TC.Dat k × TC.Dat k) k₁ × TensorPowerProfile (TC.Dat k × TC.Dat k) k₂ → ℂ)
      (d_with d_t : (TC.Dat k × TC.Dat k → ℂ) → (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ) → ℝ),
      (∀ g p, 0 ≤ d_with g p) ∧
      (∀ g p, d_with g p ≤ d_t g p) ∧
      Continuous (fun gp : (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) => d_with gp.1 gp.2) ∧
      Continuous (fun gp : (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) => d_t gp.1 gp.2) ∧
      (∀ g p, d_t g p = ∑ a : α_t, ∑ z : Z_t, ‖(res_gaussBra2 k₁ k₂ p.1 p.2 *ᵥ ξ_t g a) z‖ ^ 2) ∧
      (∀ g, ∑ ω, ‖((Ssum ℛ_s (.slotOut t) S_pos - Ssum ℛ_s (.slotOut t) S_neg) *ᵥ (C_t *ᵥ η g)) ω‖ ^ 2 ≤
        ∫ p, ‖gaussDiff p.1 p.2‖ ^ 2 * d_with g p ∂((cgaussPi (TC.Dat k × TC.Dat k)).prod (cgaussPi (TC.Dat k × TC.Dat k)))) ∧
      (∀ g, ∫ p, d_with g p ∂((cgaussPi (TC.Dat k × TC.Dat k)).prod (cgaussPi (TC.Dat k × TC.Dat k))) ≤
        ∑ ω, ‖(C_t *ᵥ η g) ω‖ ^ 2) ∧
      (∀ g, ∫ p, d_t g p ∂((cgaussPi (TC.Dat k × TC.Dat k)).prod (cgaussPi (TC.Dat k × TC.Dat k))) =
        ∑ a : α_t, ∑ i, ‖ξ_t g a i‖ ^ 2) ∧
      (∀ g, ∑ a : α_t, ∑ i, ‖ξ_t g a i‖ ^ 2 ≤ ∑ ω, ‖η g ω‖ ^ 2) ∧
      (∀ g (w : TC.Dat k → ℂ), star w ⬝ᵥ w = 1 → ∀ K₁ K₂ : ℕ,
        ∑ a : α_t, res_countWeight2 k₁ k₂ w K₁ K₂ (ξ_t g a) ≤
          (star (η g) ⬝ᵥ ((regCountProj ℛ_s S_pos w K₁ * regCountProj ℛ_s S_neg w K₂) *ᵥ η g)).re) := by
  classical
  intro rL hrL ℛ_s S_pos S_neg k₁ k₂ mask C_t η
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  let Y : TC.Addr P.L := .slotOut t
  have hdisj : Disjoint S_pos S_neg := disjoint_signedLAddrs rs
  have hmem_slot : ∀ a ∈ S_pos ∪ S_neg, ∃ s : Fin P.L, a = .slotOut s ∧ P.pattern s = false ∧ s < t := fun a ha => by
    rcases Finset.mem_union.mp ha with h | h
    · simp only [S_pos, signedLPosAddrs, Finset.mem_image] at h
      obtain ⟨s, hs, rfl⟩ := h
      obtain ⟨b, f, hrs, _⟩ := (Finset.mem_filter.mp hs).2
      have hm : mask s = true := by
        cases hms : mask s
        · exact absurd hrs (hsurv s hms b f)
        · rfl
      simp only [mask, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hm
      exact ⟨s, rfl, hm.1, hm.2⟩
    · simp only [S_neg, signedLNegAddrs, Finset.mem_image] at h
      obtain ⟨s, hs, rfl⟩ := h
      obtain ⟨b, f, hrs, _⟩ := (Finset.mem_filter.mp hs).2
      have hm : mask s = true := by
        cases hms : mask s
        · exact absurd hrs (hsurv s hms b f)
        · rfl
      simp only [mask, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hm
      exact ⟨s, rfl, hm.1, hm.2⟩
  have hYp_pos : Y ∉ S_pos := fun ha => by
    obtain ⟨s, hs, hps, _⟩ := hmem_slot Y (Finset.mem_union_left _ ha)
    have : s = t := (TC.Addr.slotOut.inj hs).symm; subst this; rw [ht] at hps; cases hps
  have hYp_neg : Y ∉ S_neg := fun ha => by
    obtain ⟨s, hs, hps, _⟩ := hmem_slot Y (Finset.mem_union_right _ ha)
    have : s = t := (TC.Addr.slotOut.inj hs).symm; subst this; rw [ht] at hps; cases hps
  let p₁ : Fin k₁ → TC.Addr P.L := fun j => ((S_pos.equivFin.symm j).val)
  let p₂ : Fin k₂ → TC.Addr P.L := fun j => ((S_neg.equivFin.symm j).val)
  have hp₁ : Function.Injective p₁ := fun _ _ h => S_pos.equivFin.symm.injective (Subtype.ext h)
  have hp₂ : Function.Injective p₂ := fun _ _ h => S_neg.equivFin.symm.injective (Subtype.ext h)
  have himg₁ : Finset.univ.image p₁ = S_pos := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, p₁]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ (S_pos.equivFin.symm j).property, fun hx => ⟨S_pos.equivFin ⟨x, hx⟩, by simp⟩⟩
  have himg₂ : Finset.univ.image p₂ = S_neg := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, p₂]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ (S_neg.equivFin.symm j).property, fun hx => ⟨S_neg.equivFin ⟨x, hx⟩, by simp⟩⟩
  have hYp₁ : ∀ j, Y ≠ p₁ j := fun j h => hYp_pos (h ▸ (S_pos.equivFin.symm j).property)
  have hYp₂ : ∀ j, Y ≠ p₂ j := fun j h => hYp_neg (h ▸ (S_neg.equivFin.symm j).property)
  have hind₁₂ : (sitesLens ℛ_s p₁).Indep (sitesLens ℛ_s p₂) := by
    have haux : ∀ {m : ℕ} (q : Fin m → TC.Addr P.L), (∀ j, q j ∉ S_neg) →
        (sitesLens ℛ_s q).Indep (sitesLens ℛ_s p₂) := by
      intro m; induction m with
      | zero => intro _ _; exact (LAppCountsAAux.indep_unitLens _).symm
      | succ m ih =>
        intro q hq
        exact (indep_sitesLens ℛ_s p₂ fun j h => hq 0 (by rw [h]; exact (S_neg.equivFin.symm j).property)).pair_left
          (ih (fun j => q j.succ) fun j => hq j.succ)
    exact haux p₁ fun j h => Finset.disjoint_left.mp hdisj (S_pos.equivFin.symm j).property h
  let ℓ₁₂ := (sitesLens ℛ_s p₁).pair (sitesLens ℛ_s p₂)
  have hℓ₁₂ : ℓ₁₂.Lawful := (sitesLens_lawful ℛ_s p₁ hp₁).pair (sitesLens_lawful ℛ_s p₂ hp₂) hind₁₂
  have hY₁₂ : (ℛ_s.lens Y).Indep ℓ₁₂ := (indep_sitesLens ℛ_s p₁ hYp₁).pair_right (indep_sitesLens ℛ_s p₂ hYp₂)
  let ℓ := (ℛ_s.lens Y).pair ℓ₁₂
  have hℓ : ℓ.Lawful := (ℛ_s.lawful Y).pair hℓ₁₂ hY₁₂
  let v₀ : TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂ :=
    (default, LAppSignedLAAux.arbTensorPower k₁, LAppSignedLAAux.arbTensorPower k₂)
  let ΩOut := LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k)
  letI : Fintype ΩOut := inferInstance
  letI : DecidableEq ΩOut := inferInstance
  let Iω := {z : ΩOut // ℓ.get z = some v₀}
  letI : Fintype Iω := Subtype.fintype _
  let Z_t := Iω × TC.Dat k
  let α_t := (Z_t × QIT.TensorPower (TC.Dat k) k₂) × (Z_t × TensorPowerProfile (TC.Dat k × TC.Dat k) k₁)
  let C_0 : Matrix Iω Iω ℂ := Matrix.of fun z₁ z₂ => C_t (ℓ.set z₁.1 v₀) (ℓ.set z₂.1 v₀)
  obtain ⟨hC_bi, hC0_norm⟩ := Ct_blockIndep_and_norm_uva P S des HP hk hc hlam t ht r S_pos S_neg hmem_slot p₁ p₂
    (fun j => (S_pos.equivFin.symm j).property) (fun j => (S_neg.equivFin.symm j).property) v₀ hℓ
  let V := TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂
  let W := TC.Dat k × TensorPowerProfile (TC.Dat k × TC.Dat k) k₁ × TensorPowerProfile (TC.Dat k × TC.Dat k) k₂
  let ζ (g : TC.Dat k × TC.Dat k → ℂ) : Z_t × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂ → ℂ :=
    fun p => η g (ℓ.set p.1.1.val (p.1.2, p.2))
  let ξ (g : TC.Dat k × TC.Dat k → ℂ) (a : α_t) (i : Iω) : W → ℂ :=
    fun x => symExt2Vec (ζ g) a ((i, x.1), x.2)
  let ξC (g : TC.Dat k × TC.Dat k → ℂ) (a : α_t) (i : Iω) : W → ℂ :=
    fun x => ∑ j, C_0 i j * ξ g a j x
  let μ := (cgaussPi (TC.Dat k × TC.Dat k)).prod (cgaussPi (TC.Dat k × TC.Dat k))
  let Dens (v : W → ℂ) (p : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) :=
    ∑ d : TC.Dat k, ‖(res_gaussBra2 k₁ k₂ p.1 p.2 *ᵥ v) d‖ ^ 2
  let d_with (g : TC.Dat k × TC.Dat k → ℂ) (p : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) :=
    ∑ a : α_t, ∑ i : Iω, Dens (ξC g a i) p
  let d_t (g : TC.Dat k × TC.Dat k → ℂ) (p : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) :=
    ∑ a : α_t, ∑ i : Iω, Dens (ξ g a i) p
  have hC_comm_pres : Commute C_t (regPresProj ℛ_s (S_pos ∪ S_neg)) := by
    unfold regPresProj
    refine Finset.noncommProd_commute _ _ _ _ fun a ha => ?_
    obtain ⟨s, rfl, _, _⟩ := hmem_slot a ha
    have hT : Commute (supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des HP.a t r))
        (ℛ_s.op1 (.slotOut s) 1) := by
      have he : ℛ_s.op1 (.slotOut s) 1 =
          supA_liftSupRE (m := HP.m) (X := (Fin 2 × Fin D) × P.Junk) P
            ((uvRefEnvRegs P.L k).op1 (.slotOut s) 1) := by
        have hd : ∀ d d' : DecidableEq ΩOut,
            @TC.Regs.op1 ΩOut d P.L k ℛ_s (.slotOut s) 1 =
              @TC.Regs.op1 ΩOut d' P.L k ℛ_s (.slotOut s) 1 :=
          fun d d' => by rw [Subsingleton.elim d d']
        exact (hd _ _).trans (supA_liftSupRE_op1 (m := HP.m) (X := (Fin 2 × Fin D) × P.Junk)
          P (.slotOut s) (by simp) (1 : CMatrix (TC.Dat k))).symm
      rw [he]
      have ht' := transJRef_commute_op1_uva P des HP.a t r (.slotOut s) 1
        (by simp) (by simp)
      show _ * _ = _ * _
      rw [← supA_liftSupRE_mul, ← supA_liftSupRE_mul, ht'.eq]
    have hO : Commute (ordSideOp P (LC.Ref k × SupRem k HP.m) k t) (ℛ_s.op1 (.slotOut s) 1) := by
      simp only [ordSideOp, ht]
      exact commute_ordPairOp_true_one_op1 (m := HP.m) (X := (Fin 2 × Fin D) × P.Junk)
        P t (.slotOut s) 1
    show C_t * _ = _ * C_t
    dsimp only [C_t]
    rw [Matrix.smul_mul, Matrix.mul_smul, (hT.mul_left hO).eq]
  have hη_pres : ∀ g, regPresProj ℛ_s (S_pos ∪ S_neg) *ᵥ η g = η g := fun g => by
    unfold regPresProj
    refine Finset.noncommProd_induction (p := fun Q : CMatrix ΩOut => Q *ᵥ η g = η g) _ _ _
      (fun A B hA hB => by dsimp only at hA hB ⊢; rw [← Matrix.mulVec_mulVec, hB, hA]) (Matrix.one_mulVec _) fun a ha => ?_
    have hex : ∃ s b f, mask s = true ∧ rs s = .survive b f ∧ a = .slotOut s := by
      rcases Finset.mem_union.mp ha with h1 | h2
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨b, f, hrs', _⟩ := (Finset.mem_filter.mp hs).2
        exact ⟨s, b, f, by cases hm : mask s; exact absurd hrs' (hsurv s hm b f); rfl, hrs', rfl⟩
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨b, f, hrs', _⟩ := (Finset.mem_filter.mp hs).2
        exact ⟨s, b, f, by cases hm : mask s; exact absurd hrs' (hsurv s hm b f); rfl, hrs', rfl⟩
    obtain ⟨s, b, f, hm, hrs, rfl⟩ := hex
    funext ω
    change ((ℛ_s.lens (.slotOut s)).op 1 *ᵥ η g) ω = _
    rw [gauss_op_one_uva (ℛ_s.lawful (.slotOut s))]
    cases hg : (ℛ_s.lens (.slotOut s)).get ω with
    | some _ => rfl
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, if_false]
      symm
      have hn : ordPart (ω.2.2 s) = none := gauss_missing_out_uva _ hg
      dsimp only [η]
      refine Finset.sum_eq_zero fun ω' _ => ?_
      have hzero : signedLStepKraus des P.pattern HP.a (normSupplyM g) mask s
          (fun j => (rs j).sample) (rs s) (ω.2.2 s) (ω'.2.2 s) = 0 := by
        simp only [hrs, signedLStepKraus, hm, if_true, ordSignProj, Matrix.diagonal_mul, hn, zero_mul]
      simp only [signedLOut, envTensorOut, Matrix.of_apply]
      split_ifs
      · rw [Finset.prod_eq_zero (Finset.mem_univ s) hzero, zero_mul]
      · exact zero_mul _
  have hη_cont : Continuous η := by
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
    have h1 := continuous_signedLOut_normSupplyM_uva (L := P.L) (R := LC.Ref k × SupRem k HP.m) P des HP.a
      HP.a_pos.le cs.lam_pos.le (by linarith) hbd mask rs
    exact continuous_pi fun ω => continuous_finsetSum _ fun ω' _ =>
      ((continuous_apply_apply ω ω').comp h1).mul ((continuous_apply ω').comp hrf_cont)
  have hζ_cont : Continuous ζ := continuous_pi fun p =>
    (continuous_apply (ℓ.set p.1.1.val (p.1.2, p.2))).comp hη_cont
  have hξ : ∀ a i, Continuous (fun g => ξ g a i) := fun a i =>
    continuous_pi fun x => (continuous_apply ((i, x.1), x.2)).comp (continuous_symExt2Vec ζ hζ_cont a)
  have hξC : ∀ a i, Continuous (fun g => ξC g a i) := fun a i =>
    continuous_pi fun x => continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_apply x).comp (hξ a j))
  have hdens_cont : ∀ v : (TC.Dat k × TC.Dat k → ℂ) → W → ℂ, Continuous v →
      Continuous (fun gp : (TC.Dat k × TC.Dat k → ℂ) × ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) =>
        Dens (v gp.1) gp.2) := fun v hv => by
    refine continuous_finsetSum _ fun d _ => (Continuous.norm ?_).pow 2
    simp only [Matrix.mulVec, dotProduct, res_gaussBra2, Matrix.of_apply]
    refine continuous_finsetSum _ fun x _ => ?_
    by_cases hd : d = x.1
    · simp only [hd, ↓reduceIte]
      refine Continuous.mul (Continuous.mul ?_ ?_) ((continuous_apply x).comp (hv.comp continuous_fst))
      · exact (Complex.continuous_conj.comp (continuous_gaussQ k₁ x.2.1)).comp (continuous_fst.comp continuous_snd)
      · exact (Complex.continuous_conj.comp (continuous_gaussQ k₂ x.2.2)).comp (continuous_snd.comp continuous_snd)
    · simp only [hd, ↓reduceIte, zero_mul]; exact continuous_const
  let O_pos : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂)
      (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) ℂ :=
    Matrix.of fun p q => bellSites k₁ (p.1, p.2.1) (q.1, q.2.1) *
      (1 : Matrix (QIT.TensorPower (TC.Dat k) k₂) (QIT.TensorPower (TC.Dat k) k₂) ℂ) p.2.2 q.2.2
  let O_neg : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂)
      (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) ℂ :=
    Matrix.of fun p q => bellSites k₂ (p.1, p.2.2) (q.1, q.2.2) *
      (1 : Matrix (QIT.TensorPower (TC.Dat k) k₁) (QIT.TensorPower (TC.Dat k) k₁) ℂ) p.2.1 q.2.1
  let O_Δ := O_pos - O_neg
  have hO_inv : DoublySitePermInvariant O_Δ :=
    LAppSignedLAAux.symExtComp_reindex_of_both O_Δ
      (fun σ₁ y w₁ w₂ y' w₁' w₂' => by
        simp only [O_Δ, O_pos, O_neg, Matrix.sub_apply, Matrix.of_apply]
        have hb1 := (sitePermInvariant_bellSites (c := TC.Dat k) k₁).apply σ₁ y w₁ y' w₁'
        have ho1 : (1 : Matrix (QIT.TensorPower (TC.Dat k) k₁) _ ℂ)
            (permEquiv k₁ σ₁ w₁) (permEquiv k₁ σ₁ w₁') =
            (1 : Matrix (QIT.TensorPower (TC.Dat k) k₁) _ ℂ) w₁ w₁' := by
          simp [Matrix.one_apply, (permEquiv (a := TC.Dat k) k₁ σ₁).injective.eq_iff]
        rw [hb1, ho1])
      (fun σ₂ y w₁ w₂ y' w₁' w₂' => by
        simp only [O_Δ, O_pos, O_neg, Matrix.sub_apply, Matrix.of_apply]
        have hb2 := (sitePermInvariant_bellSites (c := TC.Dat k) k₂).apply σ₂ y w₂ y' w₂'
        have ho2 : (1 : Matrix (QIT.TensorPower (TC.Dat k) k₂) _ ℂ)
            (permEquiv k₂ σ₂ w₂) (permEquiv k₂ σ₂ w₂') =
            (1 : Matrix (QIT.TensorPower (TC.Dat k) k₂) _ ℂ) w₂ w₂' := by
          simp [Matrix.one_apply, (permEquiv (a := TC.Dat k) k₂ σ₂).injective.eq_iff]
        rw [hb2, ho2])
  have hO_sq_inv : DoublySitePermInvariant (O_Δᴴ * O_Δ) := by
    let e₁ := ((Equiv.refl (TC.Dat k)).prodCongr (Equiv.prodComm (QIT.TensorPower (TC.Dat k) k₁)
      (QIT.TensorPower (TC.Dat k) k₂))).trans (Equiv.prodAssoc _ _ _).symm
    let e₂ := (Equiv.prodAssoc (TC.Dat k) (QIT.TensorPower (TC.Dat k) k₂)
      (TensorPowerProfile (TC.Dat k × TC.Dat k) k₁)).trans
      (((Equiv.refl (TC.Dat k)).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
    refine ⟨?_, ?_⟩
    · have hm : (O_Δᴴ * O_Δ).reindex e₁ e₁ =
          (O_Δ.reindex e₁ e₁)ᴴ * O_Δ.reindex e₁ e₁ := by
        simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
        exact (Matrix.submatrix_mul_equiv O_Δᴴ O_Δ e₁.symm e₁.symm e₁.symm).symm
      rw [hm]; exact hO_inv.1.conjTranspose.mul hO_inv.1
    · have hm1 : (O_Δᴴ * O_Δ).reindex e₁ e₁ =
          (O_Δ.reindex e₁ e₁)ᴴ * O_Δ.reindex e₁ e₁ := by
        simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
        exact (Matrix.submatrix_mul_equiv O_Δᴴ O_Δ e₁.symm e₁.symm e₁.symm).symm
      rw [hm1, symExtComp_mul_of_left hO_inv.1.conjTranspose, symExtComp_conjTranspose]
      have hm2 : ((symExtComp (O_Δ.reindex e₁ e₁))ᴴ *
          symExtComp (O_Δ.reindex e₁ e₁)).reindex e₂ e₂ =
          ((symExtComp (O_Δ.reindex e₁ e₁)).reindex e₂ e₂)ᴴ *
            (symExtComp (O_Δ.reindex e₁ e₁)).reindex e₂ e₂ := by
        simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
        exact (Matrix.submatrix_mul_equiv _ _ e₂.symm e₂.symm e₂.symm).symm
      rw [hm2]; exact hO_inv.2.conjTranspose.mul hO_inv.2
  have hO_op : ℓ.op O_Δ =
      (Ssum ℛ_s Y (S_pos) - Ssum ℛ_s Y (S_neg)) * regPresProj ℛ_s (S_pos ∪ S_neg) := by
    have hY_law := ℛ_s.lawful Y
    have h1_law := sitesLens_lawful ℛ_s p₁ hp₁
    have h2_law := sitesLens_lawful ℛ_s p₂ hp₂
    have hY1 : (ℛ_s.lens Y).Indep (sitesLens ℛ_s p₁) := indep_sitesLens ℛ_s p₁ hYp₁
    have hY2 : (ℛ_s.lens Y).Indep (sitesLens ℛ_s p₂) := indep_sitesLens ℛ_s p₂ hYp₂
    have hpair_comm_op : ℓ.op O_pos =
        ((ℛ_s.lens Y).pair (sitesLens ℛ_s p₁)).op (bellSites k₁) * (sitesLens ℛ_s p₂).op 1 := by
      dsimp only [ℓ, ℓ₁₂]
      rw [TC.Lens.op_pair_assoc hY2 hind₁₂,
        ← TC.Lens.op_pair_kronecker (hY_law.pair h1_law hY1) h2_law (hY2.pair_left hind₁₂)] <;> rfl
    have hpair_comm_op_neg : ℓ.op O_neg =
        ((ℛ_s.lens Y).pair (sitesLens ℛ_s p₂)).op (bellSites k₂) * (sitesLens ℛ_s p₁).op 1 := by
      dsimp only [ℓ, ℓ₁₂]
      rw [TC.Lens.op_pair_assoc hY2 hind₁₂,
        TC.Lens.op_pair_swap (hY2.pair_left hind₁₂).symm,
        TC.Lens.op_pair_assoc hind₁₂.symm hY1, TC.Lens.op_pair_swap hY2.symm,
        ← TC.Lens.op_pair_kronecker (h2_law.pair hY_law hY2.symm) h1_law
          (hind₁₂.symm.pair_left hY1)] <;> rfl
    have hp_eq : ℓ.op O_pos = Ssum ℛ_s Y (S_pos) * regPresProj ℛ_s (S_pos ∪ S_neg) := by
      rw [hpair_comm_op, show ((ℛ_s.lens Y).pair (sitesLens ℛ_s p₁)) = centerSitesLens ℛ_s Y p₁ from rfl,
        LAppSignedLAAux.centerSitesLens_op_bellSites ℛ_s p₁ hp₁ hYp₁,
        LAppSignedLAAux.sitesLens_op_one ℛ_s p₂ hp₂, himg₁, himg₂,
        Matrix.mul_assoc, show regPresProj ℛ_s (S_pos) * regPresProj ℛ_s (S_neg) =
          regPresProj ℛ_s (S_pos ∪ S_neg) by
            unfold regPresProj
            exact (Finset.noncommProd_union_of_disjoint (hdisj) _ _).symm]
    have hn_eq : ℓ.op O_neg = Ssum ℛ_s Y (S_neg) * regPresProj ℛ_s (S_pos ∪ S_neg) := by
      rw [hpair_comm_op_neg, show ((ℛ_s.lens Y).pair (sitesLens ℛ_s p₂)) = centerSitesLens ℛ_s Y p₂ from rfl,
        LAppSignedLAAux.centerSitesLens_op_bellSites ℛ_s p₂ hp₂ hYp₂,
        LAppSignedLAAux.sitesLens_op_one ℛ_s p₁ hp₁, himg₁, himg₂,
        Matrix.mul_assoc, show regPresProj ℛ_s (S_neg) * regPresProj ℛ_s (S_pos) =
          regPresProj ℛ_s (S_pos ∪ S_neg) by
            unfold regPresProj
            rw [Finset.union_comm]
            exact (Finset.noncommProd_union_of_disjoint (hdisj).symm _ _).symm]
    rw [TC.Lens.op_sub, hp_eq, hn_eq, sub_mul]
  have h1_inv : DoublySitePermInvariant
      (1 : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) _ ℂ) := by
    let e₁ : (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) ≃
        ((TC.Dat k × QIT.TensorPower (TC.Dat k) k₂) × QIT.TensorPower (TC.Dat k) k₁) :=
      ((Equiv.refl (TC.Dat k)).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
    let e₂ : ((TC.Dat k × QIT.TensorPower (TC.Dat k) k₂) × TensorPowerProfile (TC.Dat k × TC.Dat k) k₁) ≃
        ((TC.Dat k × TensorPowerProfile (TC.Dat k × TC.Dat k) k₁) × QIT.TensorPower (TC.Dat k) k₂) :=
      (Equiv.prodAssoc _ _ _).trans
        (((Equiv.refl (TC.Dat k)).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
    have hre₁ : (1 : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) _ ℂ).reindex e₁ e₁ = 1 := by
      ext a b; simp [Matrix.reindex_apply, Matrix.one_apply]
    have hre₂ : (1 : Matrix ((TC.Dat k × QIT.TensorPower (TC.Dat k) k₂) × TensorPowerProfile (TC.Dat k × TC.Dat k) k₁) _ ℂ).reindex e₂ e₂ = 1 := by
      ext a b; simp [Matrix.reindex_apply, Matrix.one_apply]
    exact ⟨by show SitePermInvariant ((1 : Matrix _ _ ℂ).reindex e₁ e₁)
              rw [hre₁]; exact SitePermInvariant.one,
           by show SitePermInvariant ((symExtComp ((1 : Matrix _ _ ℂ).reindex e₁ e₁)).reindex e₂ e₂)
              rw [hre₁, symExtComp_one, hre₂]; exact SitePermInvariant.one⟩
  have h1_sym : symExtComp2
      (1 : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) _ ℂ) = 1 := by
    unfold symExtComp2; simp [symExtComp_one]
  have hslice : ∀ (g) (O : Matrix V V ℂ), DoublySitePermInvariant O →
      star (η g) ⬝ᵥ (ℓ.op O *ᵥ η g) =
        ∑ a : α_t, ∑ i : Iω, star (ξ g a i) ⬝ᵥ (symExtComp2 O *ᵥ ξ g a i) := by
    intro g O hO
    rw [gauss_slice_quad_uva hℓ v₀ O (η g)]
    exact gauss_ext_quad_one_uva O hO (ζ g)
  have hsliceC : ∀ (g) (O : Matrix V V ℂ), DoublySitePermInvariant O →
      star (C_t *ᵥ η g) ⬝ᵥ (ℓ.op O *ᵥ (C_t *ᵥ η g)) =
        ∑ a : α_t, ∑ i : Iω, star (ξC g a i) ⬝ᵥ (symExtComp2 O *ᵥ ξC g a i) := by
    intro g O hO
    rw [gauss_slice_quad_uva hℓ v₀ O (C_t *ᵥ η g)]
    refine Eq.trans ?_ (gauss_ext_quad_uva C_0 O hO (ζ g))
    refine Finset.sum_congr rfl fun i _ => ?_
    have hv : (fun x : V => (C_t *ᵥ η g) (ℓ.set i.1 x)) =
        (fun x : V => ∑ j : Iω, C_0 i j * ζ g ((j, x.1), x.2)) :=
      funext fun x => gauss_block_slice_uva hℓ hC_bi (η g) i x
    rw [hv]
  have hsingle_O := hsingle_O_uva O_Δ hO_inv
    (LAppSignedLAAux.symExtComp2_bellDiff (c := TC.Dat k) k₁ k₂)
  have hmass : ∀ B : α_t → Iω → W → ℂ, (∫ p, ∑ a, ∑ i, Dens (B a i) p ∂μ) =
      ∑ a, ∑ i, ∑ x, ‖B a i x‖ ^ 2 := fun B => by
    have hi : ∀ a i, Integrable (Dens (B a i)) μ :=
      fun a i => integrable_normSq_gaussBra2 k₁ k₂ (B a i)
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => hi a i]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun i _ => hi a i]
    exact Finset.sum_congr rfl fun i _ => integral_normSq_gaussBra2 k₁ k₂ (B a i)
  have hprod : ∀ f : α_t × Iω → ℝ, ∑ ai, f ai = ∑ a, ∑ i, f (a, i) :=
    fun f => Fintype.sum_prod_type f
  refine ⟨TC.Dat k, inferInstance, inferInstance, α_t × Iω, inferInstance,
    (fun g ai => ξ g ai.1 ai.2), d_with, d_t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g p
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  · intro g p
    dsimp only [d_with, d_t, Dens]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun d _ => ?_
    let B := res_gaussBra2 (Z := TC.Dat k) k₁ k₂ p.1 p.2
    let v : Iω → ℂ := fun j => (B *ᵥ ξ g a j) d
    have hmix : ∀ i, (B *ᵥ ξC g a i) d = (C_0 *ᵥ v) i := fun i => by
      simp only [Matrix.mulVec, dotProduct, ξC, v, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
    have hc0 := (norm_le_iff_mulVec_normSq_uva C_0 zero_le_one).1 hC0_norm v
    rw [one_pow, one_mul] at hc0
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun i _ =>
      congrArg (fun z : ℂ => ‖z‖ ^ 2) (hmix i))) hc0
  · exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun i _ =>
      hdens_cont (fun g => ξC g a i) (hξC a i)
  · exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun i _ =>
      hdens_cont (fun g => ξ g a i) (hξ a i)
  · intro g p
    exact (hprod fun ai => Dens (ξ g ai.1 ai.2) p).symm
  · intro g
    have hΔ_eq : (Ssum ℛ_s Y S_pos - Ssum ℛ_s Y S_neg) *ᵥ (C_t *ᵥ η g) =
        ℓ.op O_Δ *ᵥ (C_t *ᵥ η g) := by
      have hp : regPresProj ℛ_s (S_pos ∪ S_neg) *ᵥ (C_t *ᵥ η g) = C_t *ᵥ η g := by
        rw [Matrix.mulVec_mulVec, hC_comm_pres.symm.eq, ← Matrix.mulVec_mulVec, hη_pres g]
      rw [hO_op, ← Matrix.mulVec_mulVec, hp]
    change (∑ ω, ‖((Ssum ℛ_s Y S_pos - Ssum ℛ_s Y S_neg) *ᵥ (C_t *ᵥ η g)) ω‖ ^ 2) ≤ _
    rw [hΔ_eq, LAppSignedLAAux.normSq_mulVec_eq', TC.Lens.op_conjTranspose hℓ,
      ← TC.Lens.op_mul hℓ, hsliceC g (O_Δᴴ * O_Δ) hO_sq_inv, Complex.re_sum]
    have hint : ∀ a i, Integrable (fun p => ‖gaussDiff p.1 p.2‖ ^ 2 * Dens (ξC g a i) p) μ := by
      intro a i
      have hi := LAppSignedLAAux.integrable_gaussT2_integrand
        (LAppSignedLAAux.gaussT2Integrable_smul_const
          (gaussTs2Integrable_norm_gaussDiff_sq (c := TC.Dat k) k₁ k₂)
          (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ)) (ξC g a i) (ξC g a i)
      refine (LAppSignedLAAux.integrable_complex_re' hi).congr (ae_of_all _ fun p => ?_)
      dsimp only
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.re_ofReal_mul, LAppSignedLAAux.re_star_dotProduct_self'] <;> rfl
    have he : (∫ p, ‖gaussDiff p.1 p.2‖ ^ 2 * d_with g p ∂μ) =
        ∑ a, ∑ i, ∫ p, ‖gaussDiff p.1 p.2‖ ^ 2 * Dens (ξC g a i) p ∂μ := by
      simp only [d_with, Finset.mul_sum]
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => hint a i]
      exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun i _ => hint a i
    rw [he]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_le_sum fun i _ => hsingle_O (ξC g a i)
  · intro g
    have h := congrArg Complex.re (hsliceC g 1 h1_inv)
    simp only [h1_sym, Matrix.one_mulVec, Complex.re_sum, LAppSignedLAAux.re_star_dotProduct_self'] at h
    exact (hmass (ξC g)).trans_le (h.symm.trans_le (gauss_slice_quad_le_uva hℓ (C_t *ᵥ η g)))
  · intro g
    exact (hmass (ξ g)).trans (hprod fun ai => ∑ x, ‖ξ g ai.1 ai.2 x‖ ^ 2).symm
  · intro g
    have h := congrArg Complex.re (hslice g 1 h1_inv)
    simp only [h1_sym, Matrix.one_mulVec, Complex.re_sum, LAppSignedLAAux.re_star_dotProduct_self'] at h
    rw [hprod]
    exact h.symm.trans_le (gauss_slice_quad_le_uva hℓ (η g))
  · intro g w hw K₁ K₂
    let O_K : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) _ ℂ :=
      (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) ⊗ₖ (siteCountProj k₁ w K₁ ⊗ₖ siteCountProj k₂ w K₂)
    have hO_K_inv : DoublySitePermInvariant O_K := by
      refine LAppSignedLAAux.symExtComp_reindex_of_both O_K ?_ ?_
      · intro σ₁ y w₁ w₂ y' w₁' w₂'
        have hs := (sitePermInvariant_kronecker_siteCountProj (Z := TC.Dat k) k₁ w K₁).apply
          σ₁ y w₁ y' w₁'
        simp only [O_K, Matrix.kroneckerMap_apply, Matrix.one_apply] at hs ⊢
        by_cases hy : y = y' <;> simp [hy] at hs ⊢
        exact Or.inl hs
      · intro σ₂ y w₁ w₂ y' w₁' w₂'
        have hs := (sitePermInvariant_kronecker_siteCountProj (Z := TC.Dat k) k₂ w K₂).apply
          σ₂ y w₂ y' w₂'
        simp only [O_K, Matrix.kroneckerMap_apply, Matrix.one_apply] at hs ⊢
        by_cases hy : y = y' <;> simp [hy] at hs ⊢
        exact Or.inl hs
    let Q := regCountProj ℛ_s S_pos w K₁ * regCountProj ℛ_s S_neg w K₂
    let A := ℛ_s.op1 Y 1
    have hO_K_op : ℓ.op O_K = A * Q := by
      dsimp only [O_K, ℓ, ℓ₁₂, A, Q]
      rw [TC.Lens.op_pair_kronecker (ℛ_s.lawful Y) hℓ₁₂ hY₁₂,
        TC.Lens.op_pair_kronecker (sitesLens_lawful ℛ_s p₁ hp₁) (sitesLens_lawful ℛ_s p₂ hp₂) hind₁₂,
        LAppSignedLAAux.sitesLens_op_siteCountProj ℛ_s hw p₁ hp₁ K₁,
        LAppSignedLAAux.sitesLens_op_siteCountProj ℛ_s hw p₂ hp₂ K₂, himg₁, himg₂]
      rfl
    have hcount : (∑ a, ∑ i, res_countWeight2 k₁ k₂ w K₁ K₂ (ξ g a i)) =
        (star (η g) ⬝ᵥ ((A * Q) *ᵥ η g)).re := by
      rw [← hO_K_op, hslice g O_K hO_K_inv, LAppSignedLAAux.symExtComp2_siteCountProj2, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa only [Complex.ofReal_re] using congrArg Complex.re
        (countWeight2_eq_inner k₁ k₂ hw K₁ K₂ (ξ g a i))
    have hQ : Q.IsHermitian ∧ Q * Q = Q :=
      LAppSignedLAAux.regCountProj_pair_isHermitian_idem ℛ_s hdisj hw K₁ K₂
    have hA : Aᴴ = A := (ℛ_s.op1_isHermitian Y Matrix.isHermitian_one).eq
    have hAA : A * A = A := by dsimp only [A]; rw [← ℛ_s.op1_mul, Matrix.mul_one]
    have hcomm : Commute Q A :=
      (LAppSignedLAAux.commute_regCountProj_op1_of_notMem ℛ_s hYp_pos w K₁ 1).mul_left
        (LAppSignedLAAux.commute_regCountProj_op1_of_notMem ℛ_s hYp_neg w K₂ 1)
    have hAQ : (A * Q)ᴴ * (A * Q) = A * Q := by
      rw [Matrix.conjTranspose_mul, hA, hQ.1.eq, Matrix.mul_assoc, ← Matrix.mul_assoc A,
        hAA, ← Matrix.mul_assoc, hcomm.eq, Matrix.mul_assoc, hQ.2]
    have hb : ∑ ω, ‖(A *ᵥ (Q *ᵥ η g)) ω‖ ^ 2 ≤ ∑ ω, ‖(Q *ᵥ η g) ω‖ ^ 2 :=
      op1_one_mulVec_normSq_le_uva ℛ_s Y _
    rw [Matrix.mulVec_mulVec, TC.sum_norm_sq_mulVec_eq, hAQ, TC.sum_norm_sq_mulVec_eq,
      hQ.1.eq, hQ.2] at hb
    rw [hprod, hcount]
    exact hb

end DerivUHSqLe
end LAppDerivUVAAux
end DerivU
end
end Indefinite.LApp.Sampled
