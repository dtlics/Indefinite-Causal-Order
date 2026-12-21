import Indefinite.UBCrossingA

/-!
# Lemma 11: crossing between the two `A` programs (`UBCrossing`)

Upper-bound track, wave 2, milestone M4.  Paper: Lemma 11 (`lem:upper-crossing`) in Appendix G.3
(`app:two-programs`, `sections/decoder.tex`), used in Sections 4.2–4.3 (`sections/ports.tex`,
E7: "Lemma 11 gives `‖QT‖, ‖WQ‖ ≤ √a_A` and `‖SQ‖ = ‖QT‖`") and in Appendix G.4
(`app:crossing-final`).  Plans: Tier C outline Part 3.6 (`UB.lemma11`, re-exported as
`TC.lemma11` by `TCFinal`) and the Part 5.5 row `UBCrossing`; upper-bound outline §5.2 module 10
and §2.2 (Lemma 11 (iii), (iv)).

The operators (`crossT`, `crossJ`, `crossW`, `crossP`, `crossS`, `crossX`, `crossXacc`,
`crossJhat`), the identities S5, C1, S8, Lemma 11 (i), (ii), E6, E7 and the algebra of `X(F)` are
in `UBCrossingA`, imported here.  Consumers (`UBTwoProgInst`, `UBThreeBatchCircuit`, `TCFinal`)
import this file only.

## Contents

* `norm_W_adj_perp`, the main computation of (iii): `‖W† z‖² ≤ (d²/m) ‖z‖²` for `z ⊥ ran V`
  (vector norms are written as sums of squared moduli of the entries).
* `norm_W_adj_mul_perp` and **`lemma11_iii`**: `‖W Q‖ = ‖Q W†‖ = ‖W† (1 − V V†)‖ ≤ √a_A`.
* **`lemma11_iv`**: the off-diagonal blocks `Q X(F) P` and `P X(F) Q` have norm `≤ √a_A ‖F‖`,
  for `F` on the decoded target and external registers `𝒳`; `norm_lie_crossX_le` is the
  commutator form used by `TwoProg` (`‖[P, X(F)]‖ ≤ 2 √a_A ‖F‖`, fields `hXc`, `hXPic`).
* **`lemma11`**: the bundled statement of Lemma 11 ((i) with `0 ≤ γ ≤ 1`, (ii) with
  `(d² − 1)/m ≤ a_A`, (iii), (iv) for every register type `𝒳`).

Here `m = m' + 1`, `γ = bellGamma d m'` and `a_A = d²/m` is written `(d : ℝ) ^ 2 / ((m' : ℝ) + 1)`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix

namespace Indefinite.UB

noncomputable section

universe u

section Crossing

variable {d : ℕ} [NeZero d] (m' : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
  {A : I → Matrix (Fin d) (Fin d) ℂ}

/-! ### Lemma 11 (iii) -/

private theorem insertNth_eq_iff {α : Type*} {n : ℕ} (s : Fin (n + 1)) (a : α) (x : Fin n → α)
    (z : Fin (n + 1) → α) :
    (Fin.insertNth s a x : Fin (n + 1) → α) = z ↔ z s = a ∧ x = s.removeNth z := by
  have h := (slotEquiv α s).apply_eq_iff_eq_symm_apply (x := (a, x)) (y := z)
  simp only [slotEquiv_apply, slotEquiv_symm_apply, Prod.mk.injEq] at h
  rw [h, eq_comm (a := a)]

private theorem insertNth_apply_ne {α : Type*} {n : ℕ} (s : Fin (n + 1)) (a b : α)
    (x : Fin n → α) {r : Fin (n + 1)} (hr : r ≠ s) :
    (Fin.insertNth s a x : Fin (n + 1) → α) r = (Fin.insertNth s b x : Fin (n + 1) → α) r := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hr
  simp only [Fin.insertNth_apply_succAbove]

private def bellCrossCoeff (d m' : ℕ) : ℝ :=
  ((m' : ℝ) + 1)⁻¹ * Real.sqrt d * bellScale d m'

private theorem bellCrossCoeff_sq (d m' : ℕ) :
    bellCrossCoeff d m' ^ 2 =
      (((m' : ℝ) + 1) * (d : ℝ) ^ m')⁻¹ * ((d : ℝ) / ((m' : ℝ) + 1)) := by
  rw [bellCrossCoeff, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), bellScale_sq,
    mul_inv, div_eq_mul_inv]
  ring

private def bellCrossPhi {d : ℕ} (m' : ℕ) {I : Type*} (A : I → Matrix (Fin d) (Fin d) ℂ)
    (z : Fin d × I → ℂ) (s : Fin (m' + 1)) (o : Fin (m' + 1) → Fin d) (e : Fin (m' + 1) → I)
    (p : Fin d × (Fin (m' + 1) → Fin d)) : ℂ :=
  if p.1 = p.2 s then
    ((bellCrossCoeff d m' : ℝ) : ℂ) * z (o s, e s) *
      prodOp (fun r => A (s.removeNth e r)) (s.removeNth o) (s.removeNth p.2)
  else 0

private theorem W_adj_mulVec_eq (A : I → Matrix (Fin d) (Fin d) ℂ) (z : Fin d × I → ℂ)
    (p : Fin d × (Fin (m' + 1) → Fin d)) (o : Fin (m' + 1) → Fin d) (e : Fin (m' + 1) → I) :
    ((crossW m' A)ᴴ *ᵥ z) ((p, o), e) =
      (cfc TC.invSqrtFn (bellData d m').gram *ᵥ
        fun p₂ => ∑ s, bellCrossPhi m' A z s o e p₂) p := by
  have hjunk : ∀ (t₁ : Fin d) (z₁ : ZC d m') (i₁ : I) (e₁ : Fin m' → I),
      ((bellData d m').junkMap A *ᵥ z) ((t₁, z₁), (i₁, e₁)) =
        (bellData d m').junkVecZ A z₁ e₁ * z (t₁, i₁) := by
    intro t₁ z₁ i₁ e₁
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, PortData.junkMap_apply]
    rw [Fintype.sum_eq_single t₁]
    · rw [Fintype.sum_eq_single i₁]
      · simp only [and_self, if_true]
      · intro i hi
        simp only [Ne.symm hi, and_false, if_false, zero_mul]
    · intro t ht
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [Ne.symm ht, false_and, if_false, zero_mul]
  have hdec_inl : ∀ (t₁ : Fin d) (z₀ : PortJunk d m'),
      star ((bellData d m').decoder (t₁, Sum.inl z₀) (p, o)) =
        ∑ p₂, cfc TC.invSqrtFn (bellData d m').gram p p₂ *
          star ((bellData d m').retrieval (t₁, z₀) (p₂, o)) := by
    intro t₁ z₀
    rw [PortData.decoder_apply_inl, TC.polarPart, PortData.retrieval_gram, TC.cfc_kronecker_one,
      Matrix.mul_apply, UBCrossingAux.sum_mul_kron_one, star_sum]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [star_mul, (TC.cfc_isHermitian TC.invSqrtFn (bellData d m').gram).apply]
  have hinner : ∀ (s : Fin (m' + 1)) (p₂ : Fin d × (Fin (m' + 1) → Fin d)),
      ∑ t₁ : Fin d, ∑ x' : Fin m' → Fin d, ∑ o' : Fin m' → Fin d,
        star ((bellData d m').retrieval (t₁, (s, x', o')) (p₂, o)) *
          ((bellData d m').junkVec A (s, x', o') (s.removeNth e) * z (t₁, e s)) =
        bellCrossPhi m' A z s o e p₂ := by
    intro s ⟨t₂, x₂⟩
    have hrew : ∀ t₁ x' o',
        star ((bellData d m').retrieval (t₁, (s, x', o')) ((t₂, x₂), o)) *
          ((bellData d m').junkVec A (s, x', o') (s.removeNth e) * z (t₁, e s)) =
        if t₁ = o s then
          if x' = s.removeNth x₂ then
            if o' = s.removeNth o then
              if t₂ = x₂ s then
                star (portScale m' * ((Real.sqrt d : ℝ) : ℂ)) *
                  ((bellData d m').junkVec A (s, x', o') (s.removeNth e) * z (t₁, e s))
              else 0
            else 0
          else 0
        else 0 := by
      intro t₁ x' o'
      rw [bell_retrieval_apply]
      have ho_iff : o = (Fin.insertNth s t₁ o' : Fin (m' + 1) → Fin d) ↔
          t₁ = o s ∧ o' = s.removeNth o := by
        rw [eq_comm, insertNth_eq_iff, eq_comm (a := o s)]
      have hx_iff : x₂ = (Fin.insertNth s t₂ x' : Fin (m' + 1) → Fin d) ↔
          t₂ = x₂ s ∧ x' = s.removeNth x₂ := by
        rw [eq_comm, insertNth_eq_iff, eq_comm (a := x₂ s)]
      simp only [ho_iff, hx_iff]
      by_cases h1 : t₁ = o s <;> by_cases h2 : x' = s.removeNth x₂ <;>
        by_cases h3 : o' = s.removeNth o <;> by_cases h4 : t₂ = x₂ s <;>
        simp [h1, h2, h3, h4]
    simp only [hrew]
    rw [Fintype.sum_eq_single (o s)]
    · simp only [if_true]
      rw [Fintype.sum_eq_single (s.removeNth x₂)]
      · simp only [if_true]
        rw [Fintype.sum_eq_single (s.removeNth o)]
        · rw [if_pos rfl, bellCrossPhi]
          by_cases ht : t₂ = x₂ s
          · rw [if_pos ht, if_pos ht, bell_junkVec_apply]
            have hcoeff : star (portScale m' * ((Real.sqrt d : ℝ) : ℂ)) * portScale m' *
                ((bellScale d m' : ℝ) : ℂ) = ((bellCrossCoeff d m' : ℝ) : ℂ) := by
              have hsqrt : star ((Real.sqrt d : ℝ) : ℂ) = ((Real.sqrt d : ℝ) : ℂ) := by
                rw [Complex.star_def, Complex.conj_ofReal]
              rw [star_mul, hsqrt]
              calc ((Real.sqrt d : ℝ) : ℂ) * star (portScale m') * portScale m' *
                    ((bellScale d m' : ℝ) : ℂ)
                  = (star (portScale m') * portScale m') * ((Real.sqrt d : ℝ) : ℂ) *
                      ((bellScale d m' : ℝ) : ℂ) := by ring
                _ = ((bellCrossCoeff d m' : ℝ) : ℂ) := by
                    rw [star_portScale_mul_self, bellCrossCoeff]
                    push_cast
                    ring
            calc star (portScale m' * ((Real.sqrt d : ℝ) : ℂ)) *
                  (portScale m' * (((bellScale d m' : ℝ) : ℂ) *
                    prodOp (fun r => A (s.removeNth e r)) (s.removeNth o) (s.removeNth x₂)) *
                    z (o s, e s))
                = (star (portScale m' * ((Real.sqrt d : ℝ) : ℂ)) * portScale m' *
                    ((bellScale d m' : ℝ) : ℂ)) * z (o s, e s) *
                    prodOp (fun r => A (s.removeNth e r)) (s.removeNth o) (s.removeNth x₂) := by
                  ring
              _ = ((bellCrossCoeff d m' : ℝ) : ℂ) * z (o s, e s) *
                    prodOp (fun r => A (s.removeNth e r)) (s.removeNth o) (s.removeNth x₂) := by
                  rw [hcoeff]
          · rw [if_neg ht, if_neg ht]
        · intro o' ho'
          rw [if_neg ho']
      · intro x' hx'
        simp only [if_neg hx', Finset.sum_const_zero]
    · intro t₁ ht₁
      simp only [if_neg ht₁, Finset.sum_const_zero]
  have hsum_z : ∀ t₁ : Fin d,
      ∑ z₁ : ZC d m', ∑ i₁ : I, ∑ e₁ : Fin m' → I,
        star ((bellData d m').decoderEnv I ((t₁, z₁), (i₁, e₁)) ((p, o), e)) *
          ((bellData d m').junkVecZ A z₁ e₁ * z (t₁, i₁)) =
      ∑ s : Fin (m' + 1), ∑ x' : Fin m' → Fin d, ∑ o' : Fin m' → Fin d,
        star ((bellData d m').decoder (t₁, Sum.inl (s, x', o')) (p, o)) *
          ((bellData d m').junkVec A (s, x', o') (s.removeNth e) * z (t₁, e s)) := by
    intro t₁
    rw [Fintype.sum_sum_type]
    simp only [PortData.junkVecZ_inl, PortData.junkVecZ_inr, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x' _ =>
      Finset.sum_congr rfl fun o' _ => ?_
    have he_rew : ∀ i₁ e₁,
        star ((bellData d m').decoderEnv I ((t₁, Sum.inl (s, x', o')), (i₁, e₁)) ((p, o), e)) *
          ((bellData d m').junkVec A (s, x', o') e₁ * z (t₁, i₁)) =
        if i₁ = e s then
          if e₁ = s.removeNth e then
            star ((bellData d m').decoder (t₁, Sum.inl (s, x', o')) (p, o)) *
              ((bellData d m').junkVec A (s, x', o') e₁ * z (t₁, i₁))
          else 0
        else 0 := by
      intro i₁ e₁
      rw [PortData.decoderEnv_apply, zcSlot_inl]
      have hiff : (Fin.insertNth s i₁ e₁ : Fin (m' + 1) → I) = e ↔
          i₁ = e s ∧ e₁ = s.removeNth e := by
        rw [insertNth_eq_iff, eq_comm (a := e s)]
      simp only [hiff]
      by_cases h1 : i₁ = e s <;> by_cases h2 : e₁ = s.removeNth e <;> simp [h1, h2]
    simp only [he_rew]
    rw [Fintype.sum_eq_single (e s)]
    · simp only [if_true]
      rw [Fintype.sum_eq_single (s.removeNth e)]
      · rw [if_pos rfl]
      · intro e₁ he₁; rw [if_neg he₁]
    · intro i₁ hi₁; simp only [if_neg hi₁, Finset.sum_const_zero]
  rw [crossW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec]
  have hlhs_init :
      (((bellData d m').decoderEnv I)ᴴ *ᵥ ((bellData d m').junkMap A *ᵥ z)) ((p, o), e) =
      ∑ t₁, ∑ s, ∑ x', ∑ o',
        (∑ p₂, cfc TC.invSqrtFn (bellData d m').gram p p₂ *
          star ((bellData d m').retrieval (t₁, (s, x', o')) (p₂, o))) *
          ((bellData d m').junkVec A (s, x', o') (s.removeNth e) * z (t₁, e s)) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, Fintype.sum_prod_type, hjunk, hsum_z, hdec_inl]
  rw [hlhs_init]
  show _ = ∑ p₂, cfc TC.invSqrtFn (bellData d m').gram p p₂ * ∑ s, bellCrossPhi m' A z s o e p₂
  let F : Fin d → Fin (m' + 1) → (Fin m' → Fin d) → (Fin m' → Fin d) →
      Fin d × (Fin (m' + 1) → Fin d) → ℂ :=
    fun t₁ s x' o' p₂ =>
      cfc TC.invSqrtFn (bellData d m').gram p p₂ *
        (star ((bellData d m').retrieval (t₁, (s, x', o')) (p₂, o)) *
          ((bellData d m').junkVec A (s, x', o') (s.removeNth e) * z (t₁, e s)))
  calc ∑ t₁, ∑ s, ∑ x', ∑ o',
        (∑ p₂, cfc TC.invSqrtFn (bellData d m').gram p p₂ *
          star ((bellData d m').retrieval (t₁, (s, x', o')) (p₂, o))) *
          ((bellData d m').junkVec A (s, x', o') (s.removeNth e) * z (t₁, e s))
      = ∑ t₁, ∑ s, ∑ x', ∑ o', ∑ p₂, F t₁ s x' o' p₂ := by
        refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun o' _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun p₂ _ => by simp only [F, mul_assoc]
    _ = ∑ p₂, ∑ s, ∑ t₁, ∑ x', ∑ o', F t₁ s x' o' p₂ := by
        calc ∑ t₁, ∑ s, ∑ x', ∑ o', ∑ p₂, F t₁ s x' o' p₂
            = ∑ t₁, ∑ s, ∑ p₂, ∑ x', ∑ o', F t₁ s x' o' p₂ :=
              Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun s _ =>
                UBCrossingAux.sum_comm_three _
          _ = ∑ p₂, ∑ t₁, ∑ s, ∑ x', ∑ o', F t₁ s x' o' p₂ :=
              UBCrossingAux.sum_comm_three _
          _ = ∑ p₂, ∑ s, ∑ t₁, ∑ x', ∑ o', F t₁ s x' o' p₂ :=
              Finset.sum_congr rfl fun p₂ _ => Finset.sum_comm
    _ = ∑ p₂, cfc TC.invSqrtFn (bellData d m').gram p p₂ * ∑ s, bellCrossPhi m' A z s o e p₂ := by
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← hinner s p₂, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.mul_sum]

omit [DecidableEq I] in
private theorem sum_star_bellCrossPhi_mul_ne {z : Fin d × I → ℂ} (hz : (stine A)ᴴ *ᵥ z = 0)
    {s₁ s₂ : Fin (m' + 1)} (hne : s₁ ≠ s₂) (p₁ p₂ : Fin d × (Fin (m' + 1) → Fin d)) :
    ∑ o : Fin (m' + 1) → Fin d, ∑ e : Fin (m' + 1) → I,
      star (bellCrossPhi m' A z s₁ o e p₁) * bellCrossPhi m' A z s₂ o e p₂ = 0 := by
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · exact Finset.sum_eq_zero fun o _ => Finset.sum_eq_zero fun e _ => (hI.false (e 0)).elim
  by_cases hp : p₁.1 = p₁.2 s₁ ∧ p₂.1 = p₂.2 s₂
  · obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨j₁, hj₁⟩ := Fin.exists_succAbove_eq hne
    obtain ⟨j₂, hj₂⟩ := Fin.exists_succAbove_eq hne.symm
    have hz_slot : ∑ a : Fin d, ∑ i : I, star (z (a, i)) * A i a (p₂.2 s₁) = 0 := by
      have h0 := congrArg star (congrFun hz (p₂.2 s₁))
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, stine_apply,
        Pi.zero_apply, star_zero, Fintype.sum_prod_type, star_sum, star_mul, star_star] at h0
      exact h0
    let G : (Fin m' → Fin d) → (Fin m' → I) → ℂ := fun o' e' =>
      star ((bellCrossCoeff d m' : ℝ) : ℂ) * ((bellCrossCoeff d m' : ℝ) : ℂ) *
        star (prodOp (fun r => A (e' r)) o' (s₁.removeNth p₁.2)) *
        z (o' j₂, e' j₂) *
        ∏ r ∈ Finset.univ.erase j₁,
          A ((Fin.insertNth s₁ i₀ e' : Fin (m' + 1) → I) (s₂.succAbove r))
            ((Fin.insertNth s₁ (0 : Fin d) o' : Fin (m' + 1) → Fin d) (s₂.succAbove r))
            (p₂.2 (s₂.succAbove r))
    have hterm : ∀ (a : Fin d) (o' : Fin m' → Fin d) (i : I) (e' : Fin m' → I),
        star (bellCrossPhi m' A z s₁ (Fin.insertNth s₁ a o') (Fin.insertNth s₁ i e') p₁) *
          bellCrossPhi m' A z s₂ (Fin.insertNth s₁ a o') (Fin.insertNth s₁ i e') p₂ =
        G o' e' * (star (z (a, i)) * A i a (p₂.2 s₁)) := by
      intro a o' i e'
      simp only [bellCrossPhi, hp1, hp2, if_true, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
      have ho2 : (Fin.insertNth s₁ a o' : Fin (m' + 1) → Fin d) s₂ = o' j₂ := by
        rw [← hj₂, Fin.insertNth_apply_succAbove]
      have he2 : (Fin.insertNth s₁ i e' : Fin (m' + 1) → I) s₂ = e' j₂ := by
        rw [← hj₂, Fin.insertNth_apply_succAbove]
      have hprod2 : prodOp
            (fun r => A (s₂.removeNth (Fin.insertNth s₁ i e' : Fin (m' + 1) → I) r))
            (s₂.removeNth (Fin.insertNth s₁ a o' : Fin (m' + 1) → Fin d)) (s₂.removeNth p₂.2) =
          A i a (p₂.2 s₁) * ∏ r ∈ Finset.univ.erase j₁,
            A ((Fin.insertNth s₁ i₀ e' : Fin (m' + 1) → I) (s₂.succAbove r))
              ((Fin.insertNth s₁ (0 : Fin d) o' : Fin (m' + 1) → Fin d) (s₂.succAbove r))
              (p₂.2 (s₂.succAbove r)) := by
        rw [prodOp_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
        simp only [Fin.removeNth_apply, hj₁, Fin.insertNth_apply_same]
        congr 1
        refine Finset.prod_congr rfl fun r hr => ?_
        have hne_r : s₂.succAbove r ≠ s₁ := by
          rw [← hj₁]
          exact (Fin.strictMono_succAbove s₂).injective.ne (Finset.ne_of_mem_erase hr)
        rw [insertNth_apply_ne s₁ i i₀ e' hne_r, insertNth_apply_ne s₁ a (0 : Fin d) o' hne_r]
      rw [ho2, he2, hprod2, star_mul', star_mul']
      simp only [G]
      ring
    rw [sum_insertNth s₁]
    simp only [sum_insertNth s₁, hterm]
    calc ∑ a : Fin d, ∑ o' : Fin m' → Fin d, ∑ i : I, ∑ e' : Fin m' → I,
          G o' e' * (star (z (a, i)) * A i a (p₂.2 s₁))
        = ∑ o' : Fin m' → Fin d, ∑ a : Fin d, ∑ e' : Fin m' → I, ∑ i : I,
            G o' e' * (star (z (a, i)) * A i a (p₂.2 s₁)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun o' _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ o' : Fin m' → Fin d, ∑ e' : Fin m' → I, ∑ a : Fin d, ∑ i : I,
            G o' e' * (star (z (a, i)) * A i a (p₂.2 s₁)) :=
          Finset.sum_congr rfl fun o' _ => Finset.sum_comm
      _ = 0 := by
          refine Finset.sum_eq_zero fun o' _ => Finset.sum_eq_zero fun e' _ => ?_
          simp only [← Finset.mul_sum]
          rw [hz_slot, mul_zero]
  · refine Finset.sum_eq_zero fun o _ => Finset.sum_eq_zero fun e _ => ?_
    by_cases hp1 : p₁.1 = p₁.2 s₁
    · have hp2 : p₂.1 ≠ p₂.2 s₂ := fun h => hp ⟨hp1, h⟩
      simp only [bellCrossPhi, hp2, if_false, mul_zero]
    · simp only [bellCrossPhi, hp1, if_false, star_zero, zero_mul]

omit [NeZero d] [DecidableEq I] in
private theorem sum_star_bellCrossPhi_mul_self (hA : ∑ i, (A i)ᴴ * A i = 1)
    (z : Fin d × I → ℂ) (s : Fin (m' + 1)) (p₁ p₂ : Fin d × (Fin (m' + 1) → Fin d)) :
    ∑ o : Fin (m' + 1) → Fin d, ∑ e : Fin (m' + 1) → I,
      star (bellCrossPhi m' A z s o e p₁) * bellCrossPhi m' A z s o e p₂ =
    (((((m' : ℝ) + 1) * (d : ℝ) ^ m')⁻¹ * ∑ q, ‖z q‖ ^ 2 : ℝ) : ℂ) * Gs d m' s p₂ p₁ := by
  obtain ⟨t₁, x₁⟩ := p₁
  obtain ⟨t₂, x₂⟩ := p₂
  by_cases hp : t₁ = x₁ s ∧ t₂ = x₂ s
  · obtain ⟨ht1, ht2⟩ := hp
    have hz_norm : ∑ a : Fin d, ∑ i : I, star (z (a, i)) * z (a, i) =
        ((∑ q : Fin d × I, ‖z q‖ ^ 2 : ℝ) : ℂ) := by
      rw [Fintype.sum_prod_type]
      push_cast
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    have hprod : ∑ o' : Fin m' → Fin d, ∑ e' : Fin m' → I,
        star (prodOp (fun r => A (e' r)) o' (s.removeNth x₁)) *
          prodOp (fun r => A (e' r)) o' (s.removeNth x₂) =
        (1 : Matrix (Fin m' → Fin d) (Fin m' → Fin d) ℂ) (s.removeNth x₁) (s.removeNth x₂) := by
      rw [Finset.sum_comm, ← prodOp_complete (k := m') A hA, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun e' _ => ?_
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
    have hlhs : ∑ o : Fin (m' + 1) → Fin d, ∑ e : Fin (m' + 1) → I,
        star (bellCrossPhi m' A z s o e (t₁, x₁)) * bellCrossPhi m' A z s o e (t₂, x₂) =
        ((bellCrossCoeff d m' ^ 2 : ℝ) : ℂ) * ((∑ q : Fin d × I, ‖z q‖ ^ 2 : ℝ) : ℂ) *
          (1 : Matrix (Fin m' → Fin d) (Fin m' → Fin d) ℂ) (s.removeNth x₁) (s.removeNth x₂) := by
      rw [sum_insertNth s]
      simp only [sum_insertNth s, bellCrossPhi, ht1, ht2, if_true, Fin.insertNth_apply_same,
        Fin.removeNth_insertNth]
      have hterm : ∀ (a : Fin d) (o' : Fin m' → Fin d) (i : I) (e' : Fin m' → I),
          star (((bellCrossCoeff d m' : ℝ) : ℂ) * z (a, i) *
              prodOp (fun r => A (e' r)) o' (s.removeNth x₁)) *
            (((bellCrossCoeff d m' : ℝ) : ℂ) * z (a, i) *
              prodOp (fun r => A (e' r)) o' (s.removeNth x₂)) =
          ((bellCrossCoeff d m' ^ 2 : ℝ) : ℂ) * (star (z (a, i)) * z (a, i)) *
            (star (prodOp (fun r => A (e' r)) o' (s.removeNth x₁)) *
              prodOp (fun r => A (e' r)) o' (s.removeNth x₂)) := by
        intro a o' i e'
        have hc : star ((bellCrossCoeff d m' : ℝ) : ℂ) = ((bellCrossCoeff d m' : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        rw [star_mul', star_mul', hc, Complex.ofReal_pow, sq]
        ring
      simp only [hterm]
      calc ∑ a : Fin d, ∑ o' : Fin m' → Fin d, ∑ i : I, ∑ e' : Fin m' → I,
            ((bellCrossCoeff d m' ^ 2 : ℝ) : ℂ) * (star (z (a, i)) * z (a, i)) *
              (star (prodOp (fun r => A (e' r)) o' (s.removeNth x₁)) *
                prodOp (fun r => A (e' r)) o' (s.removeNth x₂))
          = ∑ a : Fin d, ∑ i : I, ∑ o' : Fin m' → Fin d, ∑ e' : Fin m' → I,
              ((bellCrossCoeff d m' ^ 2 : ℝ) : ℂ) * (star (z (a, i)) * z (a, i)) *
                (star (prodOp (fun r => A (e' r)) o' (s.removeNth x₁)) *
                  prodOp (fun r => A (e' r)) o' (s.removeNth x₂)) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : Fin d, ∑ i : I,
              (((bellCrossCoeff d m' ^ 2 : ℝ) : ℂ) * (star (z (a, i)) * z (a, i))) *
                (1 : Matrix (Fin m' → Fin d) (Fin m' → Fin d) ℂ) (s.removeNth x₁)
                  (s.removeNth x₂) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
            simp only [← Finset.mul_sum, hprod]
        _ = ((bellCrossCoeff d m' ^ 2 : ℝ) : ℂ) * ((∑ q : Fin d × I, ‖z q‖ ^ 2 : ℝ) : ℂ) *
              (1 : Matrix (Fin m' → Fin d) (Fin m' → Fin d) ℂ) (s.removeNth x₁)
                (s.removeNth x₂) := by
            simp only [← Finset.sum_mul, ← Finset.mul_sum, hz_norm]
    rw [hlhs, Gs_apply, Matrix.one_apply]
    by_cases hx : s.removeNth x₂ = s.removeNth x₁
    · rw [if_pos hx.symm, if_pos ⟨ht2, ht1, hx⟩, mul_one, bellCrossCoeff_sq]
      push_cast
      ring
    · rw [if_neg (Ne.symm hx), if_neg (fun h => hx h.2.2), mul_zero, mul_zero]
  · have hlhs : ∑ o : Fin (m' + 1) → Fin d, ∑ e : Fin (m' + 1) → I,
        star (bellCrossPhi m' A z s o e (t₁, x₁)) * bellCrossPhi m' A z s o e (t₂, x₂) = 0 := by
      refine Finset.sum_eq_zero fun o _ => Finset.sum_eq_zero fun e _ => ?_
      by_cases ht1 : t₁ = x₁ s
      · have ht2 : t₂ ≠ x₂ s := fun h => hp ⟨ht1, h⟩
        simp only [bellCrossPhi, ht2, if_false, mul_zero]
      · simp only [bellCrossPhi, ht1, if_false, star_zero, zero_mul]
    rw [hlhs, Gs_apply, if_neg (fun h => hp ⟨h.2.1, h.1⟩), mul_zero]

private theorem re_trace_invSqrtSq_mul_gram_le :
    ((cfc TC.invSqrtFn (bellData d m').gram * cfc TC.invSqrtFn (bellData d m').gram *
        (bellData d m').gram).trace).re ≤ (d : ℝ) * (d : ℝ) ^ (m' + 1) := by
  have hmul : cfc TC.invSqrtFn (bellData d m').gram * cfc TC.invSqrtFn (bellData d m').gram *
        (bellData d m').gram = 1 - TC.kerProj (bellData d m').gram := by
    rw [Matrix.mul_assoc, TC.cfc_invSqrtFn_mul (bellData d m').gram_isHermitian,
      TC.cfc_invSqrtFn_mul_sqrt (bellData d m').gram_posSemidef]
  rw [hmul, Matrix.trace_sub, Complex.sub_re]
  have hker : 0 ≤ (TC.kerProj (bellData d m').gram).trace.re :=
    (Complex.nonneg_iff.1 (TC.posSemidef_of_isProj (TC.kerProj_isHermitian _)
      (TC.kerProj_mul_self _)).trace_nonneg).1
  have hone : ((1 : Matrix (Fin d × (Fin (m' + 1) → Fin d))
      (Fin d × (Fin (m' + 1) → Fin d)) ℂ).trace).re = (d : ℝ) * (d : ℝ) ^ (m' + 1) := by
    rw [Matrix.trace_one, Complex.natCast_re, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  linarith

/-- **Lemma 11 (iii), the main computation** (UB §2.2 (iii), steps 3–6): for `z ⊥ ran V`,
`‖W† z‖² ≤ (d²/m) ‖z‖²`.

Proof route.  `W† z = U^ℰ† (Λ z)`, and `Λ z` has no kernel (`inr`) part, so with the
environment permutation undone `W† z = ((G⁺)^{1/2} ⊗ 1_{𝒪ℰ}) ∑_s φ_s` (`decoder_eq`), where
`φ_s (((t, x), o), e) = c₀ δ_{x s, t} z (o s, e s) ∏_{r ≠ s} A_{e r} (o r, x r)` and
`c₀ = m⁻¹ d^{1/2} d^{−(m−1)/2}` (`portScale`, `bell_retrieval_apply`, `bell_junkVec_apply`).
Cross terms `s ≠ s'` vanish: the contraction over `(o s, e s)` is a component of `V† z = 0`.
Diagonal terms: contracting the ports `r ≠ s` with `∑_e A_e† A_e = 1` gives
`⟨φ_s, (G⁺ ⊗ 1) φ_s⟩ = (m d^{m−1})⁻¹ ‖z‖² Tr(G⁺ G_s)` (`Gs`, `bell_gram`).  Summing,
`‖W† z‖² = (m d^{m−1})⁻¹ Tr(G⁺ G) ‖z‖² = rank(G) ‖z‖² / (m d^{m−1}) ≤ (d²/m) ‖z‖²`, since
`Tr(G⁺ G) ≤ dim(𝒯 ⊗ ℐ) = d^{m+1}`. -/
theorem norm_W_adj_perp (hA : ∑ i, (A i)ᴴ * A i = 1) {z : Fin d × I → ℂ}
    (hz : (stine A)ᴴ *ᵥ z = 0) :
    ∑ q, ‖((crossW m' A)ᴴ *ᵥ z) q‖ ^ 2 ≤ (d : ℝ) ^ 2 / ((m' : ℝ) + 1) * ∑ p, ‖z p‖ ^ 2 := by
  set K := cfc TC.invSqrtFn (bellData d m').gram
  set M := K * K
  have hKM : Kᴴ * K = M := by
    rw [TC.cfc_conjTranspose]
  have hsum : ∑ q : AReg d m' I, ‖((crossW m' A)ᴴ *ᵥ z) q‖ ^ 2 =
      ((((((m' : ℝ) + 1) * (d : ℝ) ^ m')⁻¹ * ∑ p, ‖z p‖ ^ 2 : ℝ) : ℂ) *
        (M * (bellData d m').gram).trace).re := by
    calc ∑ q : AReg d m' I, ‖((crossW m' A)ᴴ *ᵥ z) q‖ ^ 2
        = ∑ o : Fin (m' + 1) → Fin d, ∑ e : Fin (m' + 1) → I,
            ∑ p : Fin d × (Fin (m' + 1) → Fin d),
              ‖(K *ᵥ fun p₂ => ∑ s, bellCrossPhi m' A z s o e p₂) p‖ ^ 2 := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          calc ∑ p, ∑ o, ∑ e, ‖((crossW m' A)ᴴ *ᵥ z) ((p, o), e)‖ ^ 2
              = ∑ o, ∑ p, ∑ e, ‖((crossW m' A)ᴴ *ᵥ z) ((p, o), e)‖ ^ 2 := Finset.sum_comm
            _ = ∑ o, ∑ e, ∑ p, ‖((crossW m' A)ᴴ *ᵥ z) ((p, o), e)‖ ^ 2 :=
                Finset.sum_congr rfl fun o _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun e _ =>
                Finset.sum_congr rfl fun p _ => by rw [W_adj_mulVec_eq]
      _ = (∑ o : Fin (m' + 1) → Fin d, ∑ e : Fin (m' + 1) → I,
            star (fun p₂ => ∑ s, bellCrossPhi m' A z s o e p₂) ⬝ᵥ
              (M *ᵥ fun p₂ => ∑ s, bellCrossPhi m' A z s o e p₂)).re := by
          simp only [TC.sum_norm_sq_mulVec_eq, hKM, Complex.re_sum]
      _ = (((( ((m' : ℝ) + 1) * (d : ℝ) ^ m')⁻¹ * ∑ p, ‖z p‖ ^ 2 : ℝ) : ℂ) *
            (M * (bellData d m').gram).trace).re := by
          congr 1
          let T : (Fin (m' + 1) → Fin d) → (Fin (m' + 1) → I) →
              Fin d × (Fin (m' + 1) → Fin d) → Fin d × (Fin (m' + 1) → Fin d) →
              Fin (m' + 1) → Fin (m' + 1) → ℂ :=
            fun o e p₁ p₂ s₁ s₂ =>
              M p₁ p₂ * (star (bellCrossPhi m' A z s₁ o e p₁) * bellCrossPhi m' A z s₂ o e p₂)
          calc ∑ o : Fin (m' + 1) → Fin d, ∑ e : Fin (m' + 1) → I,
                star (fun p₂ => ∑ s, bellCrossPhi m' A z s o e p₂) ⬝ᵥ
                  (M *ᵥ fun p₂ => ∑ s, bellCrossPhi m' A z s o e p₂)
              = ∑ o, ∑ e, ∑ p₁, ∑ p₂, ∑ s₁, ∑ s₂, T o e p₁ p₂ s₁ s₂ := by
                refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun e _ => ?_
                simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, T]
                refine Finset.sum_congr rfl fun p₁ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun p₂ _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun s₁ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s₂ _ => ?_
                ring
            _ = ∑ p₁, ∑ p₂, ∑ s₁, ∑ s₂, ∑ o, ∑ e, T o e p₁ p₂ s₁ s₂ := by
                calc ∑ o, ∑ e, ∑ p₁, ∑ p₂, ∑ s₁, ∑ s₂, T o e p₁ p₂ s₁ s₂
                    = ∑ p₁, ∑ o, ∑ e, ∑ p₂, ∑ s₁, ∑ s₂, T o e p₁ p₂ s₁ s₂ :=
                      UBCrossingAux.sum_comm_three _
                  _ = ∑ p₁, ∑ p₂, ∑ o, ∑ e, ∑ s₁, ∑ s₂, T o e p₁ p₂ s₁ s₂ :=
                      Finset.sum_congr rfl fun p₁ _ => UBCrossingAux.sum_comm_three _
                  _ = ∑ p₁, ∑ p₂, ∑ s₁, ∑ o, ∑ e, ∑ s₂, T o e p₁ p₂ s₁ s₂ :=
                      Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
                        UBCrossingAux.sum_comm_three _
                  _ = ∑ p₁, ∑ p₂, ∑ s₁, ∑ s₂, ∑ o, ∑ e, T o e p₁ p₂ s₁ s₂ :=
                      Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
                        Finset.sum_congr rfl fun s₁ _ => UBCrossingAux.sum_comm_three _
            _ = ∑ p₁, ∑ p₂, ∑ s₁, ∑ s₂, M p₁ p₂ *
                  ∑ o, ∑ e, star (bellCrossPhi m' A z s₁ o e p₁) *
                    bellCrossPhi m' A z s₂ o e p₂ := by
                refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
                  Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
                simp only [T, ← Finset.mul_sum]
            _ = ∑ p₁, ∑ p₂, ∑ s : Fin (m' + 1),
                  (((((m' : ℝ) + 1) * (d : ℝ) ^ m')⁻¹ * ∑ p, ‖z p‖ ^ 2 : ℝ) : ℂ) *
                    (M p₁ p₂ * Gs d m' s p₂ p₁) := by
                refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
                  Finset.sum_congr rfl fun s _ => ?_
                rw [Fintype.sum_eq_single s]
                · rw [sum_star_bellCrossPhi_mul_self m' hA z s p₁ p₂]
                  ring
                · intro s₂ hs₂
                  rw [sum_star_bellCrossPhi_mul_ne m' hz hs₂.symm p₁ p₂, mul_zero]
            _ = (((((m' : ℝ) + 1) * (d : ℝ) ^ m')⁻¹ * ∑ p, ‖z p‖ ^ 2 : ℝ) : ℂ) *
                  (M * (bellData d m').gram).trace := by
                simp only [← Finset.mul_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
                  bell_gram, Matrix.sum_apply]
  rw [hsum, Complex.re_ofReal_mul]
  have hc_nn : 0 ≤ (((m' : ℝ) + 1) * (d : ℝ) ^ m')⁻¹ * ∑ p, ‖z p‖ ^ 2 :=
    mul_nonneg (inv_nonneg.2 (by positivity)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc (((m' : ℝ) + 1) * (d : ℝ) ^ m')⁻¹ * (∑ p, ‖z p‖ ^ 2) *
        ((M * (bellData d m').gram).trace).re
      ≤ (((m' : ℝ) + 1) * (d : ℝ) ^ m')⁻¹ * (∑ p, ‖z p‖ ^ 2) *
          ((d : ℝ) * (d : ℝ) ^ (m' + 1)) :=
        mul_le_mul_of_nonneg_left (re_trace_invSqrtSq_mul_gram_le m') hc_nn
    _ = (d : ℝ) ^ 2 / ((m' : ℝ) + 1) * ∑ p, ‖z p‖ ^ 2 := by
        have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
        have hm : ((m' : ℝ) + 1) ≠ 0 := by positivity
        field_simp
        ring

/-- **Lemma 11 (iii), step 2**: `‖W† (1 − V V†)‖ ≤ √a_A`.  `1 − V V†` is the orthogonal
projection onto `(ran V)^⊥` (`V† V = 1`), so `z = (1 − V V†) v` satisfies `V† z = 0` and
`‖z‖ ≤ ‖v‖`; apply `norm_W_adj_perp` and `TC.norm_le_of_sum_norm_sq_le`. -/
theorem norm_W_adj_mul_perp (hA : ∑ i, (A i)ᴴ * A i = 1) :
    ‖(crossW m' A)ᴴ * (1 - stine A * (stine A)ᴴ)‖ ≤
      Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) := by
  have hP_herm : (1 - stine A * (stine A)ᴴ).IsHermitian :=
    isHermitian_one.sub (isHermitian_mul_conjTranspose_self (stine A))
  have hVV : (stine A * (stine A)ᴴ) * (stine A * (stine A)ᴴ) = stine A * (stine A)ᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (stine A)ᴴ, stine_isometry hA, Matrix.one_mul]
  have hP_idem : (1 - stine A * (stine A)ᴴ) * (1 - stine A * (stine A)ᴴ) =
      1 - stine A * (stine A)ᴴ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hVV, sub_self,
      sub_zero]
  have hP_norm : ‖1 - stine A * (stine A)ᴴ‖ ≤ 1 :=
    TC.norm_le_one_of_isProj hP_herm hP_idem
  have hV_perp : (stine A)ᴴ * (1 - stine A * (stine A)ᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, stine_isometry hA, Matrix.one_mul,
      sub_self]
  refine TC.norm_le_of_sum_norm_sq_le (Real.sqrt_nonneg _) fun v => ?_
  rw [Real.sq_sqrt (by positivity), ← Matrix.mulVec_mulVec]
  set z := (1 - stine A * (stine A)ᴴ) *ᵥ v
  have hz : (stine A)ᴴ *ᵥ z = 0 := by
    rw [Matrix.mulVec_mulVec, hV_perp, Matrix.zero_mulVec]
  have hzn : ∑ p, ‖z p‖ ^ 2 ≤ ∑ p, ‖v p‖ ^ 2 := by
    calc ∑ p, ‖z p‖ ^ 2 ≤ ‖1 - stine A * (stine A)ᴴ‖ ^ 2 * ∑ p, ‖v p‖ ^ 2 :=
          TC.sum_norm_sq_mulVec_le _ v
      _ ≤ 1 ^ 2 * ∑ p, ‖v p‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hP_norm 2)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = ∑ p, ‖v p‖ ^ 2 := by ring
  exact (norm_W_adj_perp m' hA hz).trans (mul_le_mul_of_nonneg_left hzn (by positivity))

/-- **Lemma 11 (iii)**: `‖W Q‖ ≤ √a_A`, since `‖W Q‖ = ‖Q W†‖ = ‖W† (1 − V V†)‖` (`Q_W_adj`). -/
theorem lemma11_iii (hA : ∑ i, (A i)ᴴ * A i = 1) :
    ‖crossW m' A * (1 - crossP m' A)‖ ≤ Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) := by
  have hQ : (1 - crossP m' A)ᴴ = 1 - crossP m' A := by
    rw [conjTranspose_sub, conjTranspose_one, (crossP_isHermitian m' A).eq]
  rw [← Matrix.l2_opNorm_conjTranspose (crossW m' A * (1 - crossP m' A)), conjTranspose_mul, hQ,
    Q_W_adj m' hA]
  exact norm_W_adj_mul_perp m' hA

/-! ### Lemma 11 (iv) -/

/-- **Lemma 11 (iv)**: for `F` acting on the decoded target and on external registers `𝒳`
(disjoint from the `A` program), both off-diagonal blocks of `X(F) = U^ℰ† (F ⊗ 1) U^ℰ` in the
decomposition `P + Q` (here `P ⊗ 1_𝒳`) have norm at most `√a_A ‖F‖`.

Proof route (UB §2.2 (iv)).  `X(F) (J ⊗ 1) = (W† ⊗ 1) F̂ (V ⊗ 1)` with `F̂ = midLift I F`
(`crossX_mul_crossJ`), so `(Q ⊗ 1) X(F) (J ⊗ 1) = ((W† (1 − V V†)) ⊗ 1) F̂ (V ⊗ 1)` (`Q_W_adj`),
of norm `≤ √a_A ‖F‖` (`norm_W_adj_mul_perp`, `UBCrossingAux.norm_midLift_le`, `‖V‖ ≤ 1`); and
`‖Q X(F) P‖ = ‖Q X(F) J‖` (`TC.norm_mul_proj`).  The other block is the adjoint of the first for
`F†` (`crossX_conjTranspose`, `‖F†‖ = ‖F‖`). -/
theorem lemma11_iv (hA : ∑ i, (A i)ᴴ * A i = 1) {𝒳 : Type*} [Fintype 𝒳] [DecidableEq 𝒳]
    (F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) :
    ‖(1 - crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) * crossX m' I F *
        (crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))‖ ≤
        Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) * ‖F‖ ∧
      ‖(crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) * crossX m' I F *
          (1 - crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))‖ ≤
        Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) * ‖F‖ := by
  have hfirst : ∀ G : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ,
      ‖(1 - crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) * crossX m' I G *
          (crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))‖ ≤
        Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) * ‖G‖ := by
    intro G
    have hJ1 : (crossJ m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))ᴴ * (crossJ m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) = 1 := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        crossJ_isometry m' hA, Matrix.mul_one, Matrix.one_kronecker_one]
    have hQ1 : (1 : Matrix (AReg d m' I × 𝒳) (AReg d m' I × 𝒳) ℂ) -
        crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ) =
        (1 - crossP m' A) ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [Matrix.sub_apply, Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases hab : a = b <;> simp [hab]
    have hQW1 : (1 - crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) *
          ((crossW m' A)ᴴ ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) =
        ((crossW m' A)ᴴ * (1 - stine A * (stine A)ᴴ)) ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ) := by
      rw [hQ1, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Q_W_adj m' hA]
    have hV1 : ‖stine A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)‖ ≤ 1 :=
      (TC.norm_kronecker_one_le _).trans (TC.norm_le_one_of_isometry (stine_isometry hA))
    have hF1 : ‖((crossW m' A)ᴴ * (1 - stine A * (stine A)ᴴ)) ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)‖ ≤
        Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) :=
      (TC.norm_kronecker_one_le _).trans (norm_W_adj_mul_perp m' hA)
    calc ‖(1 - crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) * crossX m' I G *
            (crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))‖
        = ‖(1 - crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) * crossX m' I G *
            (crossJ m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) * (crossJ m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))ᴴ‖ := by
          rw [← crossJ_kronecker_mul_conjTranspose, ← Matrix.mul_assoc]
      _ = ‖(1 - crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) *
            (crossX m' I G * (crossJ m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)))‖ := by
          rw [TC.norm_mul_proj hJ1, Matrix.mul_assoc]
      _ = ‖(((crossW m' A)ᴴ * (1 - stine A * (stine A)ᴴ)) ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) *
            midLift I G * (stine A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))‖ := by
          rw [crossX_mul_crossJ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQW1]
      _ ≤ ‖(((crossW m' A)ᴴ * (1 - stine A * (stine A)ᴴ)) ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) *
            midLift I G‖ * ‖stine A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖((crossW m' A)ᴴ * (1 - stine A * (stine A)ᴴ)) ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)‖ *
            ‖midLift I G‖) * 1 :=
          mul_le_mul (Matrix.l2_opNorm_mul _ _) hV1 (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) * ‖G‖) * 1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hF1 (UBCrossingAux.norm_midLift_le I G) (norm_nonneg _)
              (Real.sqrt_nonneg _))
            zero_le_one
      _ = Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) * ‖G‖ := by ring
  refine ⟨hfirst F, ?_⟩
  have hP1 : (crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))ᴴ = crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (crossP_isHermitian m' A).eq]
  have hQ1 : (1 - crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))ᴴ = 1 - crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP1]
  rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hQ1, hP1, crossX_conjTranspose, ← Matrix.mul_assoc]
  have h := hfirst Fᴴ
  rwa [Matrix.l2_opNorm_conjTranspose] at h

/-- **Lemma 11 (iv), commutator form** (`TwoProg.hXc`, `TwoProg.hXPic`, with
`crossJ_kronecker_mul_conjTranspose`): `[P, X] = P X Q − Q X P`, hence
`‖[P ⊗ 1, X(F)]‖ ≤ 2 √a_A ‖F‖`. -/
theorem norm_lie_crossX_le (hA : ∑ i, (A i)ᴴ * A i = 1) {𝒳 : Type*} [Fintype 𝒳]
    [DecidableEq 𝒳] (F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) :
    ‖⁅crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ), crossX m' I F⁆‖ ≤
      2 * Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) * ‖F‖ := by
  obtain ⟨h1, h2⟩ := lemma11_iv m' hA F
  have e : ⁅crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ), crossX m' I F⁆ =
      (crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) * crossX m' I F *
          (1 - crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) -
        (1 - crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) * crossX m' I F *
          (crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) := by
    rw [Ring.lie_def]
    noncomm_ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-! ### The bundled Lemma 11 -/

/-- **Lemma 11** (`lem:upper-crossing`; master plan Part 3.6, `UB.lemma11`).  For a complete
Kraus family `A` and the Bell port programs with `m = m' + 1` ports, with `P = J J†`, `Q = 1 − P`
and `γ = bellGamma d m'`:
* (i) `J† T = γ · 1`, with `0 ≤ γ ≤ 1`;
* (ii) `‖Q T‖² = 1 − γ² ≤ (d² − 1)/m ≤ a_A` (FLAG-11: slightly stronger than the paper);
* (iii) `‖W Q‖ ≤ √a_A`;
* (iv) for every `F` on the decoded target and registers `𝒳` disjoint from the `A` program, both
  off-diagonal blocks of `X(F) = U^ℰ† (F ⊗ 1) U^ℰ` have norm `≤ √a_A ‖F‖`. -/
theorem lemma11 (hA : ∑ i, (A i)ᴴ * A i = 1) :
    (crossJ m' A)ᴴ * crossT m' A = ((bellGamma d m' : ℝ) : ℂ) • 1 ∧
      (0 ≤ bellGamma d m' ∧ bellGamma d m' ≤ 1) ∧
      ‖(1 - crossP m' A) * crossT m' A‖ ^ 2 = 1 - bellGamma d m' ^ 2 ∧
      1 - bellGamma d m' ^ 2 ≤ ((d : ℝ) ^ 2 - 1) / ((m' : ℝ) + 1) ∧
      ((d : ℝ) ^ 2 - 1) / ((m' : ℝ) + 1) ≤ (d : ℝ) ^ 2 / ((m' : ℝ) + 1) ∧
      ‖crossW m' A * (1 - crossP m' A)‖ ≤ Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) ∧
      ∀ (𝒳 : Type u) [Fintype 𝒳] [DecidableEq 𝒳] (F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ),
        ‖(1 - crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) * crossX m' I F *
            (crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))‖ ≤
          Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) * ‖F‖ ∧
        ‖(crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) * crossX m' I F *
            (1 - crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))‖ ≤
          Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) * ‖F‖ := by
  refine ⟨lemma11_i m' hA, ⟨bellGamma_nonneg, bellGamma_le_one⟩, (lemma11_ii m' hA).1,
    (lemma11_ii m' hA).2, div_le_div_of_nonneg_right (by linarith) (by positivity),
    lemma11_iii m' hA, ?_⟩
  intro 𝒳 _ _ F
  exact lemma11_iv m' hA F

end Crossing

end

end Indefinite.UB
