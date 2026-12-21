import Indefinite.HMBell

/-!
# Lemma 7 blueprint: the insertion estimates (eq. `noise-insertion`), part A

Appendix H (`sec:errproof`), with `k = |S|` and `400 k² ≤ d`:
`‖A†A - I‖ ≤ k/d`, `‖B†B - I‖ ≤ 2k/d`, `‖A - B‖ ≤ 2√k/d`, `‖Γ_S (A - B)‖ ≤ 8/√d` on the direct sum
of return domains, and the single-block estimate `‖V_i - A_i‖ ≤ 4√k/d`.

Proof route (paper): stack the contractions `C_{ij} = ⟨Φ|_{X_i Y_j}` into `C`, let `D` insert Bell
pairs with traceless inputs; then `CD = D†D`, `‖CD - I‖ ≤ 2(k-1)/d`, `‖CA‖ = √k/d`,
`z = (CD)^{-1} C A v`, `(A - B) v = D z`, and by column orthogonality
`Γ_S D z = √d Σ_i Γ_{S \ {i}} z_{ii}` with `‖(z_{ii})_i‖ ≤ 2‖v‖/d`; the omission estimate
`l2sq_sum_omit` finishes the third bound.
-/

open Matrix QIT MeasureTheory

namespace Indefinite.HMInsertAAux

open Indefinite.HM

noncomputable section

variable {d : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]

/-! ### Scalars -/

/-- `δ = d^{-1/2}` as a complex number. -/
abbrev cδ (d : ℕ) : ℂ := (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ)

theorem cδ_mul_self (d : ℕ) [NeZero d] : cδ d * cδ d = ((d : ℂ))⁻¹ := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  rw [cδ, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd.le]
  simp

theorem conj_cδ (d : ℕ) : (starRingEnd ℂ) (cδ d) = cδ d := Complex.conj_ofReal _

theorem natCast_mul_cδ_sq (d : ℕ) [NeZero d] : (d : ℂ) * (cδ d * cδ d) = 1 := by
  rw [cδ_mul_self]
  have : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp

theorem cδ_ne_zero (d : ℕ) [NeZero d] : cδ d ≠ 0 := by
  intro h
  have := natCast_mul_cδ_sq d
  rw [h] at this
  simp at this

/-! ### Reindexing along registers -/

/-- Reindexing a sum along one register (a "lens" `π`, `upd`). -/
theorem sum_lens {α β : Type*} [Fintype α] [AddCommMonoid β] (π : α → Fin d)
    (upd : α → Fin d → α) (h1 : ∀ x a, π (upd x a) = a)
    (h2 : ∀ x a b, upd (upd x a) b = upd x b) (h3 : ∀ x, upd x (π x) = x) (f : α → β) :
    ∑ x, f x = ∑ x, if π x = 0 then ∑ a, f (upd x a) else 0 := by
  have step : ∀ a : Fin d,
      (∑ x, if π x = 0 then f (upd x a) else 0) = ∑ x, if π x = a then f x else 0 := by
    intro a
    let τ : Equiv.Perm (Fin d) := Equiv.swap 0 a
    let e : α ≃ α :=
      { toFun := fun x => upd x (τ (π x))
        invFun := fun x => upd x (τ (π x))
        left_inv := fun x => by
          simp only [h1, h2, τ, Equiv.swap_apply_self, h3]
        right_inv := fun x => by
          simp only [h1, h2, τ, Equiv.swap_apply_self, h3] }
    conv_rhs => rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro x _
    simp only [e, Equiv.coe_fn_mk, h1, τ]
    by_cases hx : π x = 0
    · simp [hx, Equiv.swap_apply_left]
    · have : (Equiv.swap (0 : Fin d) a) (π x) ≠ a := by
        intro h
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
        exact hx h
      simp [hx, this]
  calc ∑ x, f x = ∑ x, ∑ a : Fin d, if π x = a then f x else 0 := by
        apply Finset.sum_congr rfl; intro x _; simp
    _ = ∑ a : Fin d, ∑ x, if π x = a then f x else 0 := Finset.sum_comm
    _ = ∑ a : Fin d, ∑ x, if π x = 0 then f (upd x a) else 0 := by
        apply Finset.sum_congr rfl; intro a _; rw [step]
    _ = ∑ x, ∑ a : Fin d, if π x = 0 then f (upd x a) else 0 := Finset.sum_comm
    _ = ∑ x, if π x = 0 then ∑ a, f (upd x a) else 0 := by
        apply Finset.sum_congr rfl; intro x _
        split_ifs <;> simp

/-- Reindexing a sum containing a Bell pair between two commuting registers. -/
theorem sum_bell {α β : Type*} [Fintype α] [AddCommMonoid β]
    (π₁ π₂ : α → Fin d) (u₁ u₂ : α → Fin d → α)
    (h11 : ∀ x a, π₁ (u₁ x a) = a) (h12 : ∀ x a b, u₁ (u₁ x a) b = u₁ x b)
    (h13 : ∀ x, u₁ x (π₁ x) = x)
    (h21 : ∀ x a, π₂ (u₂ x a) = a) (h22 : ∀ x a b, u₂ (u₂ x a) b = u₂ x b)
    (h23 : ∀ x, u₂ x (π₂ x) = x)
    (hc : ∀ x a b, u₁ (u₂ x b) a = u₂ (u₁ x a) b) (hp1 : ∀ x b, π₁ (u₂ x b) = π₁ x)
    (hp2 : ∀ x a, π₂ (u₁ x a) = π₂ x) (G : α → α → Fin d → β) :
    ∑ x, (if π₁ x = π₂ x then G x (u₁ (u₂ x 0) 0) (π₁ x) else 0) =
      ∑ x, (if π₁ x = 0 ∧ π₂ x = 0 then ∑ a, G (u₁ (u₂ x a) a) x a else 0) := by
  set L : α → β := fun x => if π₁ x = π₂ x then G x (u₁ (u₂ x 0) 0) (π₁ x) else 0 with hL
  calc ∑ x, L x = ∑ x, (if π₁ x = 0 then ∑ a, L (u₁ x a) else 0) :=
        sum_lens π₁ u₁ h11 h12 h13 L
    _ = ∑ x, (if π₂ x = 0 then ∑ b, (if π₁ (u₂ x b) = 0 then ∑ a, L (u₁ (u₂ x b) a) else 0)
          else 0) := sum_lens π₂ u₂ h21 h22 h23 _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : π₁ x = 0 ∧ π₂ x = 0
      · rw [if_pos h.2, if_pos h]
        have e2 : u₂ x 0 = x := by have := h23 x; rwa [h.2] at this
        have e1 : u₁ x 0 = x := by have := h13 x; rwa [h.1] at this
        apply Finset.sum_congr rfl
        intro b _
        rw [if_pos (by rw [hp1]; exact h.1)]
        have key : ∀ a, L (u₁ (u₂ x b) a) = if a = b then G (u₁ (u₂ x a) a) x a else 0 := by
          intro a
          simp only [hL, h11, hp2, h21]
          by_cases hab : a = b
          · subst hab
            rw [if_pos rfl, if_pos rfl]
            have : u₁ (u₂ (u₁ (u₂ x a) a) 0) 0 = x := by
              rw [← hc, h22, e2, h12, e1]
            rw [this]
          · rw [if_neg hab, if_neg hab]
        simp only [key]
        rw [Finset.sum_ite_eq']
        simp
      · rw [if_neg h]
        by_cases h2 : π₂ x = 0
        · rw [if_pos h2]
          apply Finset.sum_eq_zero
          intro b _
          rw [if_neg]
          rw [hp1]
          exact fun h1 => h ⟨h1, h2⟩
        · rw [if_neg h2]

section Lens
variable {β : Type*} [AddCommMonoid β]

theorem sum_splitY (j : Fin d) (f : Idx d M → β) :
    ∑ z, f z = ∑ z : Idx d M, if z.1.2 j = 0 then
      ∑ a, f ((z.1.1, Function.update z.1.2 j a), z.2) else 0 :=
  sum_lens (fun z : Idx d M => z.1.2 j) (fun z a => ((z.1.1, Function.update z.1.2 j a), z.2))
    (fun z a => by simp) (fun z a b => by simp) (fun z => by simp) f

theorem sum_splitQ (f : Idx d M → β) :
    ∑ z, f z = ∑ z : Idx d M, if z.2.1 = 0 then ∑ a, f (z.1, (a, z.2.2)) else 0 :=
  sum_lens (fun z : Idx d M => z.2.1) (fun z a => (z.1, (a, z.2.2)))
    (fun z a => by simp) (fun z a b => by simp) (fun z => by simp) f

theorem sum_bellXY (i j : Fin d) (G : Idx d M → Idx d M → Fin d → β) :
    ∑ z : Idx d M, (if z.1.1 i = z.1.2 j then
      G z ((Function.update z.1.1 i 0, Function.update z.1.2 j 0), z.2) (z.1.1 i) else 0) =
    ∑ z : Idx d M, (if z.1.1 i = 0 ∧ z.1.2 j = 0 then
      ∑ a, G ((Function.update z.1.1 i a, Function.update z.1.2 j a), z.2) z a else 0) :=
  sum_bell (fun z : Idx d M => z.1.1 i) (fun z => z.1.2 j)
    (fun z a => ((Function.update z.1.1 i a, z.1.2), z.2))
    (fun z a => ((z.1.1, Function.update z.1.2 j a), z.2))
    (fun z a => by simp) (fun z a b => by simp) (fun z => by simp)
    (fun z a => by simp) (fun z a b => by simp) (fun z => by simp)
    (fun z a b => rfl) (fun z b => rfl) (fun z a => rfl) G

theorem sum_bellXQ (i : Fin d) (G : Idx d M → Idx d M → Fin d → β) :
    ∑ z : Idx d M, (if z.1.1 i = z.2.1 then
      G z ((Function.update z.1.1 i 0, z.1.2), (0, z.2.2)) (z.1.1 i) else 0) =
    ∑ z : Idx d M, (if z.1.1 i = 0 ∧ z.2.1 = 0 then
      ∑ a, G ((Function.update z.1.1 i a, z.1.2), (a, z.2.2)) z a else 0) :=
  sum_bell (fun z : Idx d M => z.1.1 i) (fun z => z.2.1)
    (fun z a => ((Function.update z.1.1 i a, z.1.2), z.2))
    (fun z a => (z.1, (a, z.2.2)))
    (fun z a => by simp) (fun z a b => by simp) (fun z => by simp)
    (fun z a => by simp) (fun z a b => by simp) (fun z => by simp)
    (fun z a b => rfl) (fun z b => rfl) (fun z a => rfl) G

theorem sum_bellH (i j : Fin d) (G : Hid d → Hid d → Fin d → β) :
    ∑ h : Hid d, (if h.1 i = h.2 j then
      G h (Function.update h.1 i 0, Function.update h.2 j 0) (h.1 i) else 0) =
    ∑ h : Hid d, (if h.1 i = 0 ∧ h.2 j = 0 then
      ∑ a, G (Function.update h.1 i a, Function.update h.2 j a) h a else 0) :=
  sum_bell (fun h : Hid d => h.1 i) (fun h => h.2 j)
    (fun h a => (Function.update h.1 i a, h.2))
    (fun h a => (h.1, Function.update h.2 j a))
    (fun h a => by simp) (fun h a b => by simp) (fun h => by simp)
    (fun h a => by simp) (fun h a b => by simp) (fun h => by simp)
    (fun h a b => rfl) (fun h b => rfl) (fun h a => rfl) G

end Lens

/-! ### Membership characterizations -/

theorem coord_apply (z : Idx d M) (w : Ten d M) : coord z w = w z := by
  simp [coord]

theorem contrF_apply (i j : Fin d) (z : Idx d M) (w : Ten d M) :
    contrF i j z w =
      ∑ a : Fin d, w ((Function.update z.1.1 i a, Function.update z.1.2 j a), z.2) := by
  simp [contrF]

theorem mem_suppSub (S : Finset (Fin d)) (w : Ten d M) :
    w ∈ suppSub (M := M) S ↔ ∀ z : Idx d M, ¬ Good S z.1 → w z = 0 := by
  simp [suppSub, Submodule.mem_iInf, LinearMap.mem_ker]

theorem mem_tlSub (S : Finset (Fin d)) (w : Ten d M) :
    w ∈ tlSub (M := M) S ↔ (∀ z : Idx d M, ¬ Good S z.1 → w z = 0) ∧
      ∀ i ∈ S, ∀ j ∈ S, ∀ z : Idx d M, contrF i j z w = 0 := by
  simp [tlSub, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, mem_suppSub]

theorem mem_retDom (S : Finset (Fin d)) (i : Fin d) (w : Ten d M) :
    w ∈ retDom (M := M) S i ↔ (∀ z : Idx d M, ¬ Good S z.1 → w z = 0) ∧
      (∀ z : Idx d M, (z.1.1 i ≠ 0 ∨ z.2.1 ≠ 0) → w z = 0) ∧
      ∀ l ∈ S.erase i, ∀ m ∈ S, ∀ z : Idx d M, contrF l m z w = 0 := by
  simp only [retDom, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, mem_suppSub,
    coord_apply]
  tauto

theorem slice_apply (u : BigT d M) (j : Fin d) (z : Idx d M) : slice u j z = u (j, z) := by
  simp [slice, mact, Matrix.mulVec, dotProduct, sliceMat]

theorem mem_bigDom (S : Finset (Fin d)) (u : BigT d M) :
    u ∈ bigDom (M := M) S ↔
      ∀ j : Fin d, (j ∈ S → slice u j ∈ retDom (M := M) S j) ∧ (j ∉ S → slice u j = 0) := by
  simp only [bigDom, Submodule.mem_iInf, Submodule.mem_comap]
  apply forall_congr'
  intro j
  have e : Matrix.toEuclideanLin (sliceMat (M := M) j) u = slice u j := rfl
  rw [e]
  by_cases hj : j ∈ S
  · simp [hj]
  · simp [hj]

theorem insA_apply (i : Fin d) (u : Ten d M) (z : Idx d M) :
    mact (insMat (M := M) i) u z = if z.1.1 i = z.2.1 then
      cδ d * u ((Function.update z.1.1 i 0, z.1.2), (0, z.2.2)) else 0 := by
  simp only [mact, PiLp.toLp_apply, Matrix.mulVec, dotProduct, insMat]
  split_ifs with h
  · rw [Finset.sum_eq_single ((Function.update z.1.1 i 0, z.1.2), ((0 : Fin d), z.2.2))]
    · simp [h]
    · intro b _ hb
      rw [if_neg]
      · simp
      · rintro ⟨-, h1, h2, h3, h4⟩
        apply hb
        obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := b
        simp_all
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    · simp
    · rintro ⟨h', -⟩
      exact h h'

/-! ### Bell insertions, contractions and register swaps -/

/-- Insertion `D_{ij}` of `|Φ⟩` on `X_i Y_j` (normalized Bell pair). -/
def bIns (i j : Fin d) : Ten d M →ₗ[ℂ] Ten d M where
  toFun w := WithLp.toLp 2 (fun z : Idx d M => if z.1.1 i = z.1.2 j then
    cδ d * w ((Function.update z.1.1 i 0, Function.update z.1.2 j 0), z.2) else 0)
  map_add' v w := by
    ext z
    simp only [PiLp.toLp_apply, PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c w := by
    ext z
    simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The contraction `C_{ij} = ⟨Φ|_{X_i Y_j}` (adjoint of `bIns i j`). -/
def bCon (i j : Fin d) : Ten d M →ₗ[ℂ] Ten d M where
  toFun w := WithLp.toLp 2 (fun z : Idx d M => if z.1.1 i = 0 ∧ z.1.2 j = 0 then
    cδ d * ∑ a : Fin d, w ((Function.update z.1.1 i a, Function.update z.1.2 j a), z.2) else 0)
  map_add' v w := by
    ext z
    simp only [PiLp.toLp_apply, PiLp.add_apply, Finset.sum_add_distrib]
    split_ifs <;> ring
  map_smul' c w := by
    ext z
    simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    split_ifs <;> ring

/-- The contraction `⟨Φ|_{X_i Q}` (adjoint of the insertion `A_i`). -/
def qCon (i : Fin d) : Ten d M →ₗ[ℂ] Ten d M where
  toFun w := WithLp.toLp 2 (fun z : Idx d M => if z.1.1 i = 0 ∧ z.2.1 = 0 then
    cδ d * ∑ a : Fin d, w ((Function.update z.1.1 i a, z.1.2), (a, z.2.2)) else 0)
  map_add' v w := by
    ext z
    simp only [PiLp.toLp_apply, PiLp.add_apply, Finset.sum_add_distrib]
    split_ifs <;> ring
  map_smul' c w := by
    ext z
    simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    split_ifs <;> ring

theorem bIns_apply (i j : Fin d) (w : Ten d M) (z : Idx d M) :
    bIns i j w z = if z.1.1 i = z.1.2 j then
      cδ d * w ((Function.update z.1.1 i 0, Function.update z.1.2 j 0), z.2) else 0 := rfl

theorem bCon_apply (i j : Fin d) (w : Ten d M) (z : Idx d M) :
    bCon i j w z = if z.1.1 i = 0 ∧ z.1.2 j = 0 then
      cδ d * ∑ a : Fin d, w ((Function.update z.1.1 i a, Function.update z.1.2 j a), z.2)
      else 0 := rfl

theorem qCon_apply (i : Fin d) (w : Ten d M) (z : Idx d M) :
    qCon i w z = if z.1.1 i = 0 ∧ z.2.1 = 0 then
      cδ d * ∑ a : Fin d, w ((Function.update z.1.1 i a, z.1.2), (a, z.2.2)) else 0 := rfl

/-- Swap of the registers `Y_j` and `Y_m`. -/
def swY (j m : Fin d) (w : Ten d M) : Ten d M :=
  WithLp.toLp 2 (fun z : Idx d M => w ((z.1.1, z.1.2 ∘ Equiv.swap j m), z.2))

/-- Swap of the registers `X_i` and `X_l`. -/
def swX (i l : Fin d) (w : Ten d M) : Ten d M :=
  WithLp.toLp 2 (fun z : Idx d M => w ((z.1.1 ∘ Equiv.swap i l, z.1.2), z.2))

/-- Move the query register into the (empty) register `Y_j`, read with `Q = 0`. -/
def mvQ (j : Fin d) (w : Ten d M) : Ten d M :=
  WithLp.toLp 2 (fun z : Idx d M => if z.1.2 j = 0 then
    w ((z.1.1, Function.update z.1.2 j z.2.1), (0, z.2.2)) else 0)

theorem swY_apply (j m : Fin d) (w : Ten d M) (z : Idx d M) :
    swY j m w z = w ((z.1.1, z.1.2 ∘ Equiv.swap j m), z.2) := rfl

theorem swX_apply (i l : Fin d) (w : Ten d M) (z : Idx d M) :
    swX i l w z = w ((z.1.1 ∘ Equiv.swap i l, z.1.2), z.2) := rfl

theorem mvQ_apply (j : Fin d) (w : Ten d M) (z : Idx d M) :
    mvQ j w z = if z.1.2 j = 0 then
      w ((z.1.1, Function.update z.1.2 j z.2.1), (0, z.2.2)) else 0 := rfl

theorem comp_swap_eq (y : Fin d → Fin d) (j m : Fin d) (hjm : j ≠ m) (hy : y j = 0) :
    y ∘ Equiv.swap j m = Function.update (Function.update y j (y m)) m 0 := by
  funext n
  simp only [Function.comp_apply, Function.update_apply, Equiv.swap_apply_def]
  by_cases h1 : n = j
  · subst h1; simp [hjm]
  · by_cases h2 : n = m
    · subst h2; simp [hy, h1]
    · simp [h1, h2]

/-! ### Norms of the register operations -/

theorem norm_swY (j m : Fin d) (w : Ten d M) : ‖swY j m w‖ = ‖w‖ := by
  let e : Idx d M ≃ Idx d M :=
    { toFun := fun z => ((z.1.1, z.1.2 ∘ Equiv.swap j m), z.2)
      invFun := fun z => ((z.1.1, z.1.2 ∘ Equiv.swap j m), z.2)
      left_inv := fun z => by
        ext n <;> simp [Function.comp_apply, Equiv.swap_apply_self]
      right_inv := fun z => by
        ext n <;> simp [Function.comp_apply, Equiv.swap_apply_self] }
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp e (fun z => ‖w z‖ ^ 2)

theorem norm_swX (i l : Fin d) (w : Ten d M) : ‖swX i l w‖ = ‖w‖ := by
  let e : Idx d M ≃ Idx d M :=
    { toFun := fun z => ((z.1.1 ∘ Equiv.swap i l, z.1.2), z.2)
      invFun := fun z => ((z.1.1 ∘ Equiv.swap i l, z.1.2), z.2)
      left_inv := fun z => by
        ext n <;> simp [Function.comp_apply, Equiv.swap_apply_self]
      right_inv := fun z => by
        ext n <;> simp [Function.comp_apply, Equiv.swap_apply_self] }
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp e (fun z => ‖w z‖ ^ 2)

theorem norm_mvQ_le (j : Fin d) (u : Ten d M) : ‖mvQ j u‖ ≤ ‖u‖ := by
  have h1 : ‖mvQ j u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [sum_splitQ (fun z => ‖mvQ j u z‖ ^ 2), sum_splitY j (fun z => ‖u z‖ ^ 2)]
    apply Finset.sum_le_sum
    intro z _
    simp only [mvQ_apply]
    by_cases hq : z.2.1 = 0
    · by_cases hy : z.1.2 j = 0
      · have e : ((0 : Fin d), z.2.2) = z.2 := Prod.ext hq.symm rfl
        simp [hq, hy, e]
      · simp only [hq, hy, if_true, if_false, norm_zero]
        simp
    · rw [if_neg hq]
      split_ifs
      · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      · exact le_rfl
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-! ### Adjointness -/

theorem inner_bIns (i j : Fin d) (w v : Ten d M) :
    inner ℂ (bIns i j w) v = inner ℂ w (bCon i j v) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, bIns_apply, bCon_apply]
  calc ∑ z : Idx d M, v z * (starRingEnd ℂ) (if z.1.1 i = z.1.2 j then
          cδ d * w ((Function.update z.1.1 i 0, Function.update z.1.2 j 0), z.2) else 0)
        = ∑ z : Idx d M, (if z.1.1 i = z.1.2 j then
          (fun (f b : Idx d M) (_ : Fin d) => v f * (starRingEnd ℂ) (cδ d * w b)) z
            ((Function.update z.1.1 i 0, Function.update z.1.2 j 0), z.2) (z.1.1 i) else 0) := by
          apply Finset.sum_congr rfl; intro z _; split_ifs <;> simp
    _ = _ := sum_bellXY i j
          (fun (f b : Idx d M) (_ : Fin d) => v f * (starRingEnd ℂ) (cδ d * w b))
    _ = _ := by
          apply Finset.sum_congr rfl; intro z _
          split_ifs
          · simp only [map_mul, conj_cδ, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a _; ring
          · simp

theorem inner_insA (i : Fin d) (w v : Ten d M) :
    inner ℂ (mact (insMat (M := M) i) w) v = inner ℂ w (qCon i v) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, insA_apply, qCon_apply]
  calc ∑ z : Idx d M, v z * (starRingEnd ℂ) (if z.1.1 i = z.2.1 then
          cδ d * w ((Function.update z.1.1 i 0, z.1.2), (0, z.2.2)) else 0)
        = ∑ z : Idx d M, (if z.1.1 i = z.2.1 then
          (fun (f b : Idx d M) (_ : Fin d) => v f * (starRingEnd ℂ) (cδ d * w b)) z
            ((Function.update z.1.1 i 0, z.1.2), (0, z.2.2)) (z.1.1 i) else 0) := by
          apply Finset.sum_congr rfl; intro z _; split_ifs <;> simp
    _ = _ := sum_bellXQ i
          (fun (f b : Idx d M) (_ : Fin d) => v f * (starRingEnd ℂ) (cδ d * w b))
    _ = _ := by
          apply Finset.sum_congr rfl; intro z _
          split_ifs
          · simp only [map_mul, conj_cδ, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a _; ring
          · simp

/-! ### Compositions `C_{ij} D_{lm}` -/

theorem bCon_bIns_self (i j : Fin d) (w : Ten d M)
    (hw : ∀ z : Idx d M, (z.1.1 i ≠ 0 ∨ z.1.2 j ≠ 0) → w z = 0) :
    bCon i j (bIns i j w) = w := by
  ext z
  simp only [bCon_apply, bIns_apply, Function.update_self, Function.update_idem, if_true]
  split_ifs with h
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Function.update_eq_self_iff.2 h.1.symm, Function.update_eq_self_iff.2 h.2.symm]
    calc cδ d * ((d : ℂ) * (cδ d * w ((z.1.1, z.1.2), z.2)))
        = ((d : ℂ) * (cδ d * cδ d)) * w z := by ring
      _ = w z := by rw [natCast_mul_cδ_sq, one_mul]
  · exact (hw z (not_and_or.1 h)).symm

theorem bCon_bIns_disj (i j l m : Fin d) (hil : i ≠ l) (hjm : j ≠ m) (w : Ten d M)
    (hw : ∀ z : Idx d M, contrF i j z w = 0) : bCon i j (bIns l m w) = 0 := by
  ext z
  simp only [bCon_apply, bIns_apply, PiLp.zero_apply]
  split_ifs with h
  · have hx : ∀ a : Fin d, (Function.update z.1.1 i a) l = z.1.1 l :=
      fun a => Function.update_of_ne hil.symm a z.1.1
    have hy : ∀ a : Fin d, (Function.update z.1.2 j a) m = z.1.2 m :=
      fun a => Function.update_of_ne hjm.symm a z.1.2
    simp only [hx, hy, Function.update_comm hil, Function.update_comm hjm]
    by_cases h2 : z.1.1 l = z.1.2 m
    · rw [Finset.sum_congr rfl (fun a _ => if_pos h2)]
      rw [← Finset.mul_sum]
      have := hw ((Function.update z.1.1 l 0, Function.update z.1.2 m 0), z.2)
      rw [contrF_apply] at this
      rw [this, mul_zero, mul_zero]
    · rw [Finset.sum_congr rfl (fun a _ => if_neg h2)]
      simp
  · rfl

theorem bCon_bIns_shareX (i j m : Fin d) (hjm : j ≠ m) (w : Ten d M)
    (hw : ∀ z : Idx d M, (z.1.1 i ≠ 0 ∨ z.1.2 m ≠ 0) → w z = 0) :
    bCon i j (bIns i m w) = ((d : ℂ))⁻¹ • swY j m w := by
  ext z
  simp only [bCon_apply, bIns_apply, PiLp.smul_apply, smul_eq_mul, swY_apply,
    Function.update_self, Function.update_idem]
  have hm : ∀ a : Fin d, (Function.update z.1.2 j a) m = z.1.2 m :=
    fun a => Function.update_of_ne hjm.symm a z.1.2
  simp only [hm]
  split_ifs with h
  · rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    rw [← mul_assoc, cδ_mul_self]
    rw [Function.update_eq_self_iff.2 h.1.symm, ← comp_swap_eq z.1.2 j m hjm h.2]
  · rw [hw _ ?_, mul_zero]
    rcases not_and_or.1 h with h' | h'
    · exact Or.inl h'
    · right
      simpa [Equiv.swap_apply_right] using h'

theorem bCon_bIns_shareY (i j l : Fin d) (hil : i ≠ l) (w : Ten d M)
    (hw : ∀ z : Idx d M, (z.1.1 l ≠ 0 ∨ z.1.2 j ≠ 0) → w z = 0) :
    bCon i j (bIns l j w) = ((d : ℂ))⁻¹ • swX i l w := by
  ext z
  simp only [bCon_apply, bIns_apply, PiLp.smul_apply, smul_eq_mul, swX_apply,
    Function.update_self, Function.update_idem]
  have hl : ∀ a : Fin d, (Function.update z.1.1 i a) l = z.1.1 l :=
    fun a => Function.update_of_ne hil.symm a z.1.1
  simp only [hl]
  split_ifs with h
  · rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    rw [← mul_assoc, cδ_mul_self]
    rw [show Function.update z.1.2 j 0 = z.1.2 from Function.update_eq_self_iff.2 h.2.symm,
      ← comp_swap_eq z.1.1 i l hil h.1]
  · rw [hw _ ?_, mul_zero]
    rcases not_and_or.1 h with h' | h'
    · left
      simpa [Equiv.swap_apply_right] using h'
    · exact Or.inr h'

theorem qCon_insA (i j : Fin d) (hij : i ≠ j) (w : Ten d M)
    (hw : ∀ z : Idx d M, (z.1.1 j ≠ 0 ∨ z.2.1 ≠ 0) → w z = 0) :
    qCon i (mact (insMat (M := M) j) w) = ((d : ℂ))⁻¹ • swX i j w := by
  ext z
  simp only [qCon_apply, insA_apply, PiLp.smul_apply, smul_eq_mul, swX_apply]
  have hj : ∀ a : Fin d, (Function.update z.1.1 i a) j = z.1.1 j :=
    fun a => Function.update_of_ne hij.symm a z.1.1
  simp only [hj]
  split_ifs with h
  · rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    rw [← mul_assoc, cδ_mul_self]
    have e : ((0 : Fin d), z.2.2) = z.2 := Prod.ext h.2.symm rfl
    rw [e, ← comp_swap_eq z.1.1 i j hij h.1]
  · rw [hw _ ?_, mul_zero]
    rcases not_and_or.1 h with h' | h'
    · left
      simpa [Equiv.swap_apply_right] using h'
    · exact Or.inr h'

theorem bCon_insA_ne (S : Finset (Fin d)) (i j l : Fin d) (hi : i ∈ S) (hj : j ∈ S)
    (hli : l ≠ i) (u : Ten d M) (hu : u ∈ retDom (M := M) S l) :
    bCon i j (mact (insMat (M := M) l) u) = 0 := by
  have hc := ((mem_retDom S l u).1 hu).2.2
  ext z
  simp only [bCon_apply, insA_apply, PiLp.zero_apply]
  split_ifs with h
  · have hx : ∀ a : Fin d, (Function.update z.1.1 i a) l = z.1.1 l :=
      fun a => Function.update_of_ne hli a z.1.1
    simp only [hx, Function.update_comm hli.symm]
    by_cases h2 : z.1.1 l = z.2.1
    · rw [Finset.sum_congr rfl (fun a _ => if_pos h2)]
      rw [← Finset.mul_sum]
      have := hc i (Finset.mem_erase.2 ⟨hli.symm, hi⟩) j hj
        ((Function.update z.1.1 l 0, z.1.2), ((0 : Fin d), z.2.2))
      rw [contrF_apply] at this
      rw [this, mul_zero, mul_zero]
    · rw [Finset.sum_congr rfl (fun a _ => if_neg h2)]
      simp
  · rfl

theorem bCon_insA_self (i j : Fin d) (u : Ten d M)
    (hu : ∀ z : Idx d M, z.1.1 i ≠ 0 → u z = 0) :
    bCon i j (mact (insMat (M := M) i) u) = ((d : ℂ))⁻¹ • mvQ j u := by
  ext z
  simp only [bCon_apply, insA_apply, PiLp.smul_apply, smul_eq_mul, mvQ_apply,
    Function.update_self, Function.update_idem]
  by_cases h : z.1.1 i = 0 ∧ z.1.2 j = 0
  · rw [if_pos h, if_pos h.2, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    rw [← mul_assoc, cδ_mul_self, Function.update_eq_self_iff.2 h.1.symm]
  · rw [if_neg h]
    by_cases h' : z.1.2 j = 0
    · rw [if_pos h', hu _ ?_, mul_zero]
      rcases not_and_or.1 h with h'' | h''
      · exact h''
      · exact absurd h' h''
    · rw [if_neg h', mul_zero]

/-! ### Matrix actions -/

section MactGen
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem mact_eq_lin (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    mact A v = Matrix.toEuclideanLin A v := rfl

theorem mact_add (A : Matrix m n ℂ) (v w : EuclideanSpace ℂ n) :
    mact A (v + w) = mact A v + mact A w := by
  simp only [mact_eq_lin, map_add]

theorem mact_sub (A : Matrix m n ℂ) (v w : EuclideanSpace ℂ n) :
    mact A (v - w) = mact A v - mact A w := by
  simp only [mact_eq_lin, map_sub]

theorem mact_mul {l : Type} [Fintype l] [DecidableEq l] (A : Matrix m n ℂ) (B : Matrix n l ℂ)
    (v : EuclideanSpace ℂ l) : mact (A * B) v = mact A (mact B v) := by
  simp only [mact, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

theorem inner_mact (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) (y : EuclideanSpace ℂ m) :
    inner ℂ (mact A x) y = inner ℂ x (mact Aᴴ y) := by
  rw [mact_eq_lin, mact_eq_lin, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]

end MactGen

section Proj
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem mact_projMat (K : Submodule ℂ (EuclideanSpace ℂ ι)) (v : EuclideanSpace ℂ ι) :
    mact (projMat K) v = K.starProjection v := by
  have h : mact (projMat K) v = (Matrix.toEuclideanCLM (𝕜 := ℂ) (projMat K)) v := rfl
  rw [h, projMat, StarAlgEquiv.apply_symm_apply]

theorem projMat_conjTranspose (K : Submodule ℂ (EuclideanSpace ℂ ι)) :
    (projMat K)ᴴ = projMat K := by
  have h : star (projMat K) = projMat K := by
    rw [projMat, ← map_star, (isSelfAdjoint_starProjection K).star_eq]
  exact h

end Proj

theorem sum_apply' {ι : Type*} (s : Finset ι) (f : ι → Ten d M) (z : Idx d M) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]

theorem norm_dinv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (v : E) :
    ‖((d : ℂ))⁻¹ • v‖ = ‖v‖ / d := by
  rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]

theorem natCast_mul_cδ (d : ℕ) [NeZero d] : (d : ℂ) * cδ d = ((Real.sqrt (d : ℝ) : ℝ) : ℂ) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hs : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  have h1 : (d : ℝ) * (Real.sqrt (d : ℝ))⁻¹ = Real.sqrt (d : ℝ) := by
    rw [mul_inv_eq_iff_eq_mul₀ hs, Real.mul_self_sqrt hd.le]
  rw [cδ, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, h1]

/-! ### The big insertion `A` -/

theorem bigA_apply_eq (S : Finset (Fin d)) (u : BigT d M) :
    mact (bigA S) u =
      ∑ l ∈ S, mact (insMat (M := M) l * projMat (retDom (M := M) S l)) (slice u l) := by
  ext z
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [mact, PiLp.toLp_apply, Matrix.mulVec, dotProduct, slice_apply]
  rw [Fintype.sum_prod_type]
  rw [← Finset.sum_subset (Finset.subset_univ S) ?_]
  · apply Finset.sum_congr rfl
    intro l hl
    apply Finset.sum_congr rfl
    intro z' _
    simp [bigA, hl]
  · intro l _ hl
    apply Finset.sum_eq_zero
    intro z' _
    simp [bigA, hl]

theorem bigA_eq (S : Finset (Fin d)) (u : BigT d M) (hu : u ∈ bigDom (M := M) S) :
    mact (bigA S) u = ∑ l ∈ S, mact (insMat (M := M) l) (slice u l) := by
  rw [bigA_apply_eq]
  apply Finset.sum_congr rfl
  intro l hl
  rw [mact_mul, mact_projMat,
    Submodule.starProjection_eq_self_iff.2 (((mem_bigDom S u).1 hu l).1 hl)]

theorem norm_sq_eq_sum_slice (S : Finset (Fin d)) (u : BigT d M) (hu : u ∈ bigDom (M := M) S) :
    ‖u‖ ^ 2 = ∑ l ∈ S, ‖slice u l‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rw [← Finset.sum_subset (Finset.subset_univ S) ?_]
  · apply Finset.sum_congr rfl
    intro l _
    rw [EuclideanSpace.norm_sq_eq]
    simp only [slice_apply]
  · intro l _ hl
    have h0 := ((mem_bigDom S u).1 hu l).2 hl
    apply Finset.sum_eq_zero
    intro z _
    have : u (l, z) = 0 := by
      have h1 := congrArg (fun w : Ten d M => w z) h0
      simpa [slice_apply] using h1
    simp [this]

theorem sliceMat_mul_bigAH (S : Finset (Fin d)) (j : Fin d) :
    sliceMat (M := M) j * (bigA (M := M) S)ᴴ =
      if j ∈ S then (insMat (M := M) j * projMat (retDom (M := M) S j))ᴴ else 0 := by
  ext z z'
  rw [Matrix.mul_apply, Finset.sum_eq_single (j, z)]
  · by_cases hj : j ∈ S
    · simp [sliceMat, bigA, hj, Matrix.conjTranspose_apply]
    · simp [sliceMat, bigA, hj, Matrix.conjTranspose_apply]
  · intro p _ hp
    simp [sliceMat, hp]
  · simp

theorem bigAH_range (S : Finset (Fin d)) (w : Ten d M) :
    mact (bigA (M := M) S)ᴴ w ∈ bigDom (M := M) S := by
  rw [mem_bigDom]
  intro j
  have e : slice (mact (bigA (M := M) S)ᴴ w) j =
      if j ∈ S then mact (projMat (retDom (M := M) S j)) (mact (insMat (M := M) j)ᴴ w) else 0 := by
    rw [slice, ← mact_mul, sliceMat_mul_bigAH]
    split_ifs
    · rw [Matrix.conjTranspose_mul, projMat_conjTranspose, mact_mul]
    · simp [mact]
  rw [e]
  constructor
  · intro hj
    rw [if_pos hj, mact_projMat]
    exact Submodule.starProjection_apply_mem _ _
  · intro hj
    rw [if_neg hj]

theorem bigBH_range (S : Finset (Fin d)) (w : Ten d M) :
    mact (bigB (M := M) S)ᴴ w ∈ bigDom (M := M) S := by
  rw [bigB, Matrix.conjTranspose_mul, mact_mul]
  exact bigAH_range S _

/-! ### Support lemmas -/

theorem good_updX (S : Finset (Fin d)) (x y : Fin d → Fin d) (i : Fin d) (hi : i ∈ S)
    (a : Fin d) : Good S (Function.update x i a, y) ↔ Good S (x, y) := by
  unfold Good
  apply forall_congr'
  intro l
  apply imp_congr_right
  intro hl
  have hli : l ≠ i := fun h => hl (by rw [h]; exact hi)
  simp only [Function.update_of_ne hli]

theorem good_updY (S : Finset (Fin d)) (x y : Fin d → Fin d) (j : Fin d) (hj : j ∈ S)
    (b : Fin d) : Good S (x, Function.update y j b) ↔ Good S (x, y) := by
  unfold Good
  apply forall_congr'
  intro l
  apply imp_congr_right
  intro hl
  have hlj : l ≠ j := fun h => hl (by rw [h]; exact hj)
  simp only [Function.update_of_ne hlj]

theorem good_swapX (S : Finset (Fin d)) (x y : Fin d → Fin d) (i l : Fin d) (hi : i ∈ S)
    (hl : l ∈ S) : Good S (x ∘ Equiv.swap i l, y) ↔ Good S (x, y) := by
  unfold Good
  apply forall_congr'
  intro n
  apply imp_congr_right
  intro hn
  have hni : n ≠ i := fun h => hn (by rw [h]; exact hi)
  have hnl : n ≠ l := fun h => hn (by rw [h]; exact hl)
  simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hni hnl]

theorem good_swapY (S : Finset (Fin d)) (x y : Fin d → Fin d) (j m : Fin d) (hj : j ∈ S)
    (hm : m ∈ S) : Good S (x, y ∘ Equiv.swap j m) ↔ Good S (x, y) := by
  unfold Good
  apply forall_congr'
  intro n
  apply imp_congr_right
  intro hn
  have hnj : n ≠ j := fun h => hn (by rw [h]; exact hj)
  have hnm : n ≠ m := fun h => hn (by rw [h]; exact hm)
  simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hnj hnm]

theorem bIns_supp (S : Finset (Fin d)) (i j : Fin d) (hi : i ∈ S) (hj : j ∈ S) (w : Ten d M)
    (hw : ∀ z : Idx d M, ¬ Good S z.1 → w z = 0) :
    ∀ z : Idx d M, ¬ Good S z.1 → bIns i j w z = 0 := by
  intro z hz
  rw [bIns_apply]
  split_ifs
  · rw [hw _ ?_, mul_zero]
    show ¬ Good S (Function.update z.1.1 i 0, Function.update z.1.2 j 0)
    rw [good_updX S _ _ i hi, good_updY S _ _ j hj]
    exact hz
  · rfl

theorem insA_supp (S : Finset (Fin d)) (l : Fin d) (hl : l ∈ S) (u : Ten d M)
    (hu : ∀ z : Idx d M, ¬ Good S z.1 → u z = 0) :
    ∀ z : Idx d M, ¬ Good S z.1 → mact (insMat (M := M) l) u z = 0 := by
  intro z hz
  rw [insA_apply]
  split_ifs
  · rw [hu _ ?_, mul_zero]
    show ¬ Good S (Function.update z.1.1 l 0, z.1.2)
    rw [good_updX S _ _ l hl]
    exact hz
  · rfl

theorem bCon_tl (S : Finset (Fin d)) (i j : Fin d) (hi : i ∈ S) (hj : j ∈ S) (t : Ten d M)
    (ht : t ∈ tlSub (M := M) S) : bCon i j t = 0 := by
  have hc := ((mem_tlSub S t).1 ht).2 i hi j hj
  ext z
  rw [bCon_apply, PiLp.zero_apply]
  split_ifs
  · have := hc z
    rw [contrF_apply] at this
    rw [this, mul_zero]
  · rfl

theorem tl_of_bCon (S : Finset (Fin d)) (w : Ten d M)
    (hs : ∀ z : Idx d M, ¬ Good S z.1 → w z = 0)
    (hc : ∀ i ∈ S, ∀ j ∈ S, bCon i j w = 0) : w ∈ tlSub (M := M) S := by
  refine (mem_tlSub S w).2 ⟨hs, ?_⟩
  intro i hi j hj z
  have h := congrArg (fun v : Ten d M => v ((Function.update z.1.1 i 0,
    Function.update z.1.2 j 0), z.2)) (hc i hi j hj)
  simp only [bCon_apply] at h
  rw [if_pos ⟨Function.update_self _ _ _, Function.update_self _ _ _⟩] at h
  simp only [Function.update_idem, PiLp.zero_apply] at h
  rw [contrF_apply]
  exact (mul_eq_zero.1 h).resolve_left (cδ_ne_zero d)

/-! ### The spaces `T_{ij}` -/

/-- Inputs of the Bell insertion `D_{ij}`: supported on `S`, empty `X_i`, `Y_j`, and traceless
for all other pairs. -/
def Tsp (S : Finset (Fin d)) (i j : Fin d) : Submodule ℂ (Ten d M) :=
  suppSub S ⊓ (⨅ (z : Idx d M) (_ : z.1.1 i ≠ 0 ∨ z.1.2 j ≠ 0), LinearMap.ker (coord z)) ⊓
    ⨅ (l : Fin d) (_ : l ∈ S.erase i) (m : Fin d) (_ : m ∈ S.erase j) (z : Idx d M),
      LinearMap.ker (contrF l m z)

theorem mem_Tsp (S : Finset (Fin d)) (i j : Fin d) (w : Ten d M) :
    w ∈ Tsp (M := M) S i j ↔ (∀ z : Idx d M, ¬ Good S z.1 → w z = 0) ∧
      (∀ z : Idx d M, (z.1.1 i ≠ 0 ∨ z.1.2 j ≠ 0) → w z = 0) ∧
      ∀ l ∈ S.erase i, ∀ m ∈ S.erase j, ∀ z : Idx d M, contrF l m z w = 0 := by
  simp only [Tsp, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, mem_suppSub,
    coord_apply]
  tauto

theorem swY_mem (S : Finset (Fin d)) (i j m : Fin d) (hj : j ∈ S) (hm : m ∈ S)
    (w : Ten d M) (hw : w ∈ Tsp (M := M) S i m) : swY j m w ∈ Tsp (M := M) S i j := by
  obtain ⟨h1, h2, h3⟩ := (mem_Tsp S i m w).1 hw
  refine (mem_Tsp S i j _).2 ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [swY_apply]
    apply h1
    show ¬ Good S (z.1.1, z.1.2 ∘ Equiv.swap j m)
    rw [good_swapY S z.1.1 z.1.2 j m hj hm]
    exact hz
  · intro z hz
    rw [swY_apply]
    apply h2
    show z.1.1 i ≠ 0 ∨ (z.1.2 ∘ Equiv.swap j m) m ≠ 0
    rw [Function.comp_apply, Equiv.swap_apply_right]
    exact hz
  · intro l hl n hn z
    rw [contrF_apply]
    simp only [swY_apply]
    have key : ∀ a : Fin d, Function.update z.1.2 n a ∘ Equiv.swap j m =
        Function.update (z.1.2 ∘ Equiv.swap j m) (Equiv.swap j m n) a := by
      intro a
      rw [Function.update_comp_equiv, Equiv.symm_swap]
    simp only [key]
    have hn' := Finset.mem_erase.1 hn
    have hmem : Equiv.swap j m n ∈ S.erase m := by
      refine Finset.mem_erase.2 ⟨?_, ?_⟩
      · intro h
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
        exact hn'.1 h
      · by_cases hnm : n = m
        · rw [hnm, Equiv.swap_apply_right]; exact hj
        · rw [Equiv.swap_apply_of_ne_of_ne hn'.1 hnm]; exact hn'.2
    have := h3 l hl (Equiv.swap j m n) hmem ((z.1.1, z.1.2 ∘ Equiv.swap j m), z.2)
    rw [contrF_apply] at this
    exact this

theorem swX_mem (S : Finset (Fin d)) (i j l : Fin d) (hi : i ∈ S) (hl : l ∈ S)
    (w : Ten d M) (hw : w ∈ Tsp (M := M) S l j) : swX i l w ∈ Tsp (M := M) S i j := by
  obtain ⟨h1, h2, h3⟩ := (mem_Tsp S l j w).1 hw
  refine (mem_Tsp S i j _).2 ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [swX_apply]
    apply h1
    show ¬ Good S (z.1.1 ∘ Equiv.swap i l, z.1.2)
    rw [good_swapX S z.1.1 z.1.2 i l hi hl]
    exact hz
  · intro z hz
    rw [swX_apply]
    apply h2
    show (z.1.1 ∘ Equiv.swap i l) l ≠ 0 ∨ z.1.2 j ≠ 0
    rw [Function.comp_apply, Equiv.swap_apply_right]
    exact hz
  · intro l' hl' n hn z
    rw [contrF_apply]
    simp only [swX_apply]
    have key : ∀ a : Fin d, Function.update z.1.1 l' a ∘ Equiv.swap i l =
        Function.update (z.1.1 ∘ Equiv.swap i l) (Equiv.swap i l l') a := by
      intro a
      rw [Function.update_comp_equiv, Equiv.symm_swap]
    simp only [key]
    have hl'' := Finset.mem_erase.1 hl'
    have hmem : Equiv.swap i l l' ∈ S.erase l := by
      refine Finset.mem_erase.2 ⟨?_, ?_⟩
      · intro h
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
        exact hl''.1 h
      · by_cases hll : l' = l
        · rw [hll, Equiv.swap_apply_right]; exact hi
        · rw [Equiv.swap_apply_of_ne_of_ne hl''.1 hll]; exact hl''.2
    have := h3 (Equiv.swap i l l') hmem n hn ((z.1.1 ∘ Equiv.swap i l, z.1.2), z.2)
    rw [contrF_apply] at this
    exact this

theorem mvQ_mem (S : Finset (Fin d)) (i j : Fin d) (hj : j ∈ S) (u : Ten d M)
    (hu : u ∈ retDom (M := M) S i) : mvQ j u ∈ Tsp (M := M) S i j := by
  obtain ⟨h1, h2, h3⟩ := (mem_retDom S i u).1 hu
  refine (mem_Tsp S i j _).2 ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [mvQ_apply]
    split_ifs with h0
    · apply h1
      show ¬ Good S (z.1.1, Function.update z.1.2 j z.2.1)
      rw [good_updY S z.1.1 z.1.2 j hj]
      exact hz
    · rfl
  · intro z hz
    rw [mvQ_apply]
    split_ifs with h0
    · apply h2
      left
      rcases hz with hz | hz
      · exact hz
      · exact absurd h0 hz
    · rfl
  · intro l hl n hn z
    rw [contrF_apply]
    simp only [mvQ_apply]
    have hnj : n ≠ j := (Finset.mem_erase.1 hn).1
    have hy : ∀ a : Fin d, (Function.update z.1.2 n a) j = z.1.2 j :=
      fun a => Function.update_of_ne hnj.symm a z.1.2
    simp only [hy]
    by_cases h0 : z.1.2 j = 0
    · rw [Finset.sum_congr rfl (fun a _ => if_pos h0)]
      have := h3 l hl n (Finset.mem_erase.1 hn).2
        ((z.1.1, Function.update z.1.2 j z.2.1), ((0 : Fin d), z.2.2))
      rw [contrF_apply] at this
      simp only [Function.update_comm hnj]
      exact this
    · rw [Finset.sum_congr rfl (fun a _ => if_neg h0)]
      simp

theorem Tsp_sub_tl (S : Finset (Fin d)) (i : Fin d) (w : Ten d M)
    (hw : w ∈ Tsp (M := M) S i i) : IsTL (S.erase i) w := by
  obtain ⟨h1, h2, h3⟩ := (mem_Tsp S i i w).1 hw
  refine (mem_tlSub (S.erase i) w).2 ⟨?_, fun l hl m hm z => h3 l hl m hm z⟩
  intro z hz
  by_cases hg : Good S z.1
  · apply h2
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    apply hz
    intro l hl
    by_cases hli : l = i
    · rw [hli]; exact hcon
    · exact hg l (fun hlS => hl (Finset.mem_erase.2 ⟨hli, hlS⟩))
  · exact h1 z hg

/-! ### Compositions on `T` -/

theorem bCon_bigA (S : Finset (Fin d)) (u : BigT d M) (hu : u ∈ bigDom (M := M) S)
    (i j : Fin d) (hi : i ∈ S) (hj : j ∈ S) :
    bCon i j (mact (bigA S) u) = ((d : ℂ))⁻¹ • mvQ j (slice u i) := by
  have hul : ∀ l ∈ S, slice u l ∈ retDom (M := M) S l :=
    fun l hl => ((mem_bigDom S u).1 hu l).1 hl
  rw [bigA_eq S u hu, map_sum, Finset.sum_eq_single i]
  · apply bCon_insA_self
    intro z hz
    exact ((mem_retDom S i _).1 (hul i hi)).2.1 z (Or.inl hz)
  · intro l hl hli
    exact bCon_insA_ne S i j l hi hj hli _ (hul l hl)
  · intro h
    exact absurd hi h

theorem bCon_bIns_mem (S : Finset (Fin d)) (p q : Fin d × Fin d) (hp : p ∈ S ×ˢ S)
    (hq : q ∈ S ×ˢ S) (w : Ten d M) (hw : w ∈ Tsp (M := M) S q.1 q.2) :
    bCon p.1 p.2 (bIns q.1 q.2 w) ∈ Tsp (M := M) S p.1 p.2 := by
  obtain ⟨i, j⟩ := p
  obtain ⟨l, m⟩ := q
  obtain ⟨hi, hj⟩ := Finset.mem_product.1 hp
  obtain ⟨hl, hm⟩ := Finset.mem_product.1 hq
  change w ∈ Tsp (M := M) S l m at hw
  change bCon i j (bIns l m w) ∈ Tsp (M := M) S i j
  have hws := (mem_Tsp S l m w).1 hw
  by_cases hil : i = l
  · subst hil
    by_cases hjm : j = m
    · subst hjm
      rw [bCon_bIns_self _ _ w hws.2.1]
      exact hw
    · rw [bCon_bIns_shareX _ _ _ hjm w hws.2.1]
      exact Submodule.smul_mem _ _ (swY_mem S _ _ _ hj hm w hw)
  · by_cases hjm : j = m
    · subst hjm
      rw [bCon_bIns_shareY _ _ _ hil w hws.2.1]
      exact Submodule.smul_mem _ _ (swX_mem S _ _ _ hi hl w hw)
    · rw [bCon_bIns_disj _ _ _ _ hil hjm w ?_]
      · exact Submodule.zero_mem _
      · intro z
        exact hws.2.2 _ (Finset.mem_erase.2 ⟨hil, hi⟩) _ (Finset.mem_erase.2 ⟨hjm, hj⟩) z

theorem norm_bCon_bIns_le (S : Finset (Fin d)) (p q : Fin d × Fin d) (hp : p ∈ S ×ˢ S)
    (hpq : p ≠ q) (w : Ten d M) (hw : w ∈ Tsp (M := M) S q.1 q.2) :
    ‖bCon p.1 p.2 (bIns q.1 q.2 w)‖ ≤ ‖w‖ / d := by
  obtain ⟨i, j⟩ := p
  obtain ⟨l, m⟩ := q
  obtain ⟨hi, hj⟩ := Finset.mem_product.1 hp
  change w ∈ Tsp (M := M) S l m at hw
  change ‖bCon i j (bIns l m w)‖ ≤ ‖w‖ / d
  have hws := (mem_Tsp S l m w).1 hw
  by_cases hil : i = l
  · subst hil
    by_cases hjm : j = m
    · subst hjm
      exact absurd rfl hpq
    · exact le_of_eq (by rw [bCon_bIns_shareX _ _ _ hjm w hws.2.1, norm_dinv_smul, norm_swY])
  · by_cases hjm : j = m
    · subst hjm
      exact le_of_eq (by rw [bCon_bIns_shareY _ _ _ hil w hws.2.1, norm_dinv_smul, norm_swX])
    · rw [bCon_bIns_disj _ _ _ _ hil hjm w ?_, norm_zero]
      · positivity
      · intro z
        exact hws.2.2 _ (Finset.mem_erase.2 ⟨hil, hi⟩) _ (Finset.mem_erase.2 ⟨hjm, hj⟩) z

/-- The span of the Bell insertions `D_{ij}` on their input spaces. -/
def Kins (S : Finset (Fin d)) : Submodule ℂ (Ten d M) :=
  ⨆ p ∈ S ×ˢ S, (Tsp (M := M) S p.1 p.2).map (bIns p.1 p.2)

theorem bIns_mem_Kins (S : Finset (Fin d)) (p : Fin d × Fin d) (hp : p ∈ S ×ˢ S) (t : Ten d M)
    (ht : t ∈ Tsp (M := M) S p.1 p.2) : bIns p.1 p.2 t ∈ Kins (M := M) S :=
  Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hp (Submodule.mem_map_of_mem ht))

/-! ### Real-number estimates -/

theorem sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  have e1 : ∑ i ∈ s, (1 : ℝ) * f i = ∑ i ∈ s, f i :=
    Finset.sum_congr rfl (fun i _ => one_mul _)
  have e2 : ∑ _i ∈ s, (1 : ℝ) ^ 2 = (s.card : ℝ) := by simp
  rw [e1, e2] at h
  exact h

theorem core_numeric (Y N σ Q U k d V : ℝ) (hd : 0 < d) (hk0 : 0 ≤ k) (hk2 : 400 * k ^ 2 ≤ d)
    (hN0 : 0 ≤ N) (hU0 : 0 ≤ U) (hY0 : 0 ≤ Y) (hQ0 : 0 ≤ Q)
    (hI1 : Y ≤ Q) (hI2 : N - σ * (σ / d) ≤ Y) (hσN : σ ^ 2 ≤ k ^ 2 * N)
    (hCS : Q ^ 2 ≤ N * V) (hV0 : 0 ≤ V) (hV : V * d ^ 2 = k * U) :
    Y * (399 * d ^ 2) ≤ 400 * k * U ∧ k * σ ^ 2 ≤ U := by
  have hd2 : 0 < d ^ 2 := pow_pos hd 2
  have hσσ : σ * (σ / d) ≤ N / 400 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 400)]
    have h := mul_le_mul_of_nonneg_right hk2 hN0
    linarith
  have hN : 399 * N ≤ 400 * Y := by linarith
  have hY2 : Y * Y ≤ N * V := by
    have h := mul_le_mul hI1 hI1 hY0 hQ0
    linarith
  have hYV : 399 * Y ≤ 400 * V := by
    rcases eq_or_lt_of_le hY0 with h0 | hpos
    · rw [← h0]
      linarith
    · have h3 : Y * (399 * Y) ≤ Y * (400 * V) := by
        have h := mul_le_mul_of_nonneg_right hN hV0
        linarith
      exact le_of_mul_le_mul_left h3 hpos
  have h1 : Y * (399 * d ^ 2) ≤ 400 * k * U := by
    have h := mul_le_mul_of_nonneg_right hYV hd2.le
    linarith
  refine ⟨h1, ?_⟩
  have hNb : N * (399 * 399 * d ^ 2) ≤ 400 * 400 * k * U := by
    have h2 := mul_le_mul_of_nonneg_right hN (by positivity : (0 : ℝ) ≤ 399 * d ^ 2)
    linarith
  have hk4 : 160000 * k ^ 4 ≤ d ^ 2 := by
    have h := mul_le_mul hk2 hk2 (by positivity) hd.le
    linarith
  have h5 := mul_le_mul_of_nonneg_left hNb (pow_nonneg hk0 3)
  have h6 := mul_le_mul_of_nonneg_right hk4 hU0
  have h7 : k ^ 3 * N * (399 * 399) * d ^ 2 ≤ U * d ^ 2 := by linarith
  have h8 : k ^ 3 * N * (399 * 399) ≤ U := le_of_mul_le_mul_right h7 hd2
  have h9 := mul_le_mul_of_nonneg_left hσN hk0
  have h4 : 0 ≤ k ^ 3 * N := mul_nonneg (pow_nonneg hk0 3) hN0
  linarith

theorem diag_numeric {ι : Type*} (S : Finset ι) (f a : ι → ℝ) (σ U d : ℝ) (hd : 0 < d)
    (hf : ∀ i ∈ S, 0 ≤ f i)
    (hfa : ∀ i ∈ S, f i ≤ a i / d + σ / d) (hU : ∑ i ∈ S, a i ^ 2 = U)
    (hkσ : (S.card : ℝ) * σ ^ 2 ≤ U) :
    ∑ i ∈ S, f i ^ 2 ≤ (2 / d) ^ 2 * U := by
  have h1 : ∀ i ∈ S, f i ^ 2 ≤ 2 / d ^ 2 * a i ^ 2 + 2 / d ^ 2 * σ ^ 2 := by
    intro i hi
    have h0 := hf i hi
    have h2 : f i ^ 2 ≤ (a i / d + σ / d) ^ 2 := pow_le_pow_left₀ h0 (hfa i hi) 2
    have h3 : (a i / d + σ / d) ^ 2 ≤ 2 * (a i / d) ^ 2 + 2 * (σ / d) ^ 2 := by
      nlinarith [sq_nonneg (a i / d - σ / d)]
    have h4 : 2 * (a i / d) ^ 2 + 2 * (σ / d) ^ 2 =
        2 / d ^ 2 * a i ^ 2 + 2 / d ^ 2 * σ ^ 2 := by
      rw [div_pow, div_pow]
      ring
    linarith
  have hc : 0 ≤ 2 / d ^ 2 := div_nonneg (by norm_num) (pow_nonneg hd.le 2)
  calc ∑ i ∈ S, f i ^ 2 ≤ ∑ i ∈ S, (2 / d ^ 2 * a i ^ 2 + 2 / d ^ 2 * σ ^ 2) :=
        Finset.sum_le_sum h1
    _ = 2 / d ^ 2 * U + 2 / d ^ 2 * ((S.card : ℝ) * σ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← hU, Finset.mul_sum]
        ring
    _ ≤ 2 / d ^ 2 * U + 2 / d ^ 2 * U := by
        have := mul_le_mul_of_nonneg_left hkσ hc
        linarith
    _ = (2 / d) ^ 2 * U := by
        rw [div_pow]
        ring

/-! ### The core decomposition `(A - B) u = Σ D_{ij} z_{ij}` -/

/-- The orthogonal projection onto `Kins S`, written as a sum of Bell insertions. -/
theorem core_proj (S : Finset (Fin d)) (x : Ten d M) :
    ∃ y : Ten d M, ∃ zf : Fin d × Fin d → Ten d M,
      (∀ p, zf p ∈ Tsp (M := M) S p.1 p.2) ∧ y = ∑ p ∈ S ×ˢ S, bIns p.1 p.2 (zf p) ∧
      y ∈ Kins (M := M) S ∧ x - y ∈ (Kins (M := M) S)ᗮ := by
  obtain ⟨y, hyK, hxy⟩ : ∃ y ∈ Kins (M := M) S, x - y ∈ (Kins (M := M) S)ᗮ :=
    ⟨(Kins (M := M) S).starProjection x,
      Submodule.starProjection_apply_mem _ _, Submodule.sub_starProjection_mem_orthogonal _⟩
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum
    (fun p : Fin d × Fin d => (Tsp (M := M) S p.1 p.2).map (bIns p.1 p.2)) y).1 hyK
  have hμ' : ∀ p : Fin d × Fin d, ∃ w, w ∈ Tsp (M := M) S p.1 p.2 ∧
      bIns p.1 p.2 w = (μ p : Ten d M) := fun p => Submodule.mem_map.1 (μ p).2
  choose zf hzf hzf' using hμ'
  refine ⟨y, zf, hzf, ?_, hyK, hxy⟩
  rw [← hμ]
  exact Finset.sum_congr rfl (fun p _ => (hzf' p).symm)

theorem core_con (S : Finset (Fin d)) (u : BigT d M) (hu : u ∈ bigDom (M := M) S)
    (y : Ten d M) (zf : Fin d × Fin d → Ten d M) (hzf : ∀ p, zf p ∈ Tsp (M := M) S p.1 p.2)
    (hysum : y = ∑ p ∈ S ×ˢ S, bIns p.1 p.2 (zf p))
    (hxy : mact (bigA S) u - y ∈ (Kins (M := M) S)ᗮ) :
    ∀ p ∈ S ×ˢ S, bCon p.1 p.2 (mact (bigA S) u - y) = 0 := by
  intro p hp
  have hp' := Finset.mem_product.1 hp
  have hul : slice u p.1 ∈ retDom (M := M) S p.1 := ((mem_bigDom S u).1 hu p.1).1 hp'.1
  have hmem : bCon p.1 p.2 (mact (bigA S) u - y) ∈ Tsp (M := M) S p.1 p.2 := by
    rw [map_sub]
    refine Submodule.sub_mem _ ?_ ?_
    · rw [bCon_bigA S u hu p.1 p.2 hp'.1 hp'.2]
      exact Submodule.smul_mem _ _ (mvQ_mem S p.1 p.2 hp'.2 _ hul)
    · rw [hysum, map_sum]
      exact Submodule.sum_mem _ (fun q hq => bCon_bIns_mem S p q hp hq _ (hzf q))
  have horth : inner ℂ (bCon p.1 p.2 (mact (bigA S) u - y))
      (bCon p.1 p.2 (mact (bigA S) u - y)) = 0 := by
    rw [← inner_bIns]
    exact Submodule.inner_right_of_mem_orthogonal (bIns_mem_Kins S p hp _ hmem) hxy
  exact inner_self_eq_zero.1 horth

theorem core_B (S : Finset (Fin d)) (u : BigT d M) (hu : u ∈ bigDom (M := M) S)
    (y : Ten d M) (zf : Fin d × Fin d → Ten d M) (hzf : ∀ p, zf p ∈ Tsp (M := M) S p.1 p.2)
    (hysum : y = ∑ p ∈ S ×ˢ S, bIns p.1 p.2 (zf p))
    (hcon : ∀ p ∈ S ×ˢ S, bCon p.1 p.2 (mact (bigA S) u - y) = 0) :
    mact (bigB S) u = mact (bigA S) u - y := by
  have hul : ∀ l ∈ S, slice u l ∈ retDom (M := M) S l :=
    fun l hl => ((mem_bigDom S u).1 hu l).1 hl
  have hsx : ∀ z : Idx d M, ¬ Good S z.1 → mact (bigA S) u z = 0 := by
    intro z hz
    rw [bigA_eq S u hu, sum_apply']
    exact Finset.sum_eq_zero (fun l hl =>
      insA_supp S l hl _ ((mem_retDom S l _).1 (hul l hl)).1 z hz)
  have hsy : ∀ z : Idx d M, ¬ Good S z.1 → y z = 0 := by
    intro z hz
    rw [hysum, sum_apply']
    exact Finset.sum_eq_zero (fun q hq => bIns_supp S q.1 q.2 (Finset.mem_product.1 hq).1
      (Finset.mem_product.1 hq).2 _ ((mem_Tsp S q.1 q.2 _).1 (hzf q)).1 z hz)
  have htl : mact (bigA S) u - y ∈ tlSub (M := M) S := by
    apply tl_of_bCon
    · intro z hz
      rw [PiLp.sub_apply, hsx z hz, hsy z hz, sub_zero]
    · intro i hi j hj
      exact hcon (i, j) (Finset.mem_product.2 ⟨hi, hj⟩)
  have hperp : ∀ t ∈ tlSub (M := M) S, inner ℂ y t = 0 := by
    intro t ht
    rw [hysum, sum_inner]
    apply Finset.sum_eq_zero
    intro q hq
    rw [inner_bIns, bCon_tl S q.1 q.2 (Finset.mem_product.1 hq).1 (Finset.mem_product.1 hq).2 t ht,
      inner_zero_right]
  rw [bigB, tlMat, mact_mul, mact_projMat]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero htl
  intro t ht
  rw [sub_sub_cancel]
  exact hperp t ht

theorem core_bounds (S : Finset (Fin d)) (u : BigT d M) (hu : u ∈ bigDom (M := M) S)
    (y : Ten d M) (zf : Fin d × Fin d → Ten d M) (hzf : ∀ p, zf p ∈ Tsp (M := M) S p.1 p.2)
    (hysum : y = ∑ p ∈ S ×ˢ S, bIns p.1 p.2 (zf p))
    (hyx : inner ℂ y y = inner ℂ y (mact (bigA S) u))
    (hcon : ∀ p ∈ S ×ˢ S, bCon p.1 p.2 (mact (bigA S) u - y) = 0) :
    ‖y‖ ^ 2 ≤ ∑ p ∈ S ×ˢ S, ‖zf p‖ * (‖slice u p.1‖ / d) ∧
    (∑ q ∈ S ×ˢ S, ‖zf q‖ ^ 2) -
        (∑ q ∈ S ×ˢ S, ‖zf q‖) * ((∑ q ∈ S ×ˢ S, ‖zf q‖) / d) ≤ ‖y‖ ^ 2 ∧
    ∀ i ∈ S, ‖zf (i, i)‖ ≤ ‖slice u i‖ / d + (∑ q ∈ S ×ˢ S, ‖zf q‖) / d := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = ∑ q ∈ S ×ˢ S, ‖zf q‖ := ⟨_, rfl⟩
  rw [← hσdef]
  obtain ⟨Ep, hEp⟩ : ∃ Ep : Fin d × Fin d → Ten d M, ∀ p,
      Ep p = ∑ q ∈ (S ×ˢ S).erase p, bCon p.1 p.2 (bIns q.1 q.2 (zf q)) := ⟨_, fun p => rfl⟩
  have hEq : ∀ p ∈ S ×ˢ S, bCon p.1 p.2 y = zf p + Ep p := by
    intro p hp
    rw [hEp, hysum, map_sum, ← Finset.add_sum_erase _ _ hp,
      bCon_bIns_self p.1 p.2 _ ((mem_Tsp S p.1 p.2 _).1 (hzf p)).2.1]
  have hE : ∀ p ∈ S ×ˢ S, ‖Ep p‖ ≤ σ / d := by
    intro p hp
    rw [hEp]
    calc ‖∑ q ∈ (S ×ˢ S).erase p, bCon p.1 p.2 (bIns q.1 q.2 (zf q))‖
        ≤ ∑ q ∈ (S ×ˢ S).erase p, ‖bCon p.1 p.2 (bIns q.1 q.2 (zf q))‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ (S ×ˢ S).erase p, ‖zf q‖ / d :=
          Finset.sum_le_sum (fun q hq => norm_bCon_bIns_le S p q hp
            (Finset.ne_of_mem_erase hq).symm _ (hzf q))
      _ ≤ ∑ q ∈ S ×ˢ S, ‖zf q‖ / d :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun q _ _ => div_nonneg (norm_nonneg _) hd.le)
      _ = σ / d := by rw [hσdef, Finset.sum_div]
  refine ⟨?_, ?_, ?_⟩
  · -- upper bound `‖y‖² ≤ Σ ‖z_p‖ ‖u_i‖ / d`
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hyx, hysum, sum_inner, map_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hp' := Finset.mem_product.1 hp
    rw [inner_bIns, bCon_bigA S u hu p.1 p.2 hp'.1 hp'.2]
    calc RCLike.re (inner ℂ (zf p) (((d : ℂ))⁻¹ • mvQ p.2 (slice u p.1)))
        ≤ ‖zf p‖ * ‖((d : ℂ))⁻¹ • mvQ p.2 (slice u p.1)‖ := re_inner_le_norm _ _
      _ ≤ ‖zf p‖ * (‖slice u p.1‖ / d) := by
          rw [norm_dinv_smul]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (norm_mvQ_le _ _) hd.le) (norm_nonneg _)
  · -- lower bound `‖y‖² ≥ N - σ²/d`
    have h1 : inner ℂ y y = ∑ p ∈ S ×ˢ S, inner ℂ (zf p) (bCon p.1 p.2 y) := by
      calc inner ℂ y y = inner ℂ (∑ p ∈ S ×ˢ S, bIns p.1 p.2 (zf p)) y := by rw [← hysum]
        _ = _ := by
            rw [sum_inner]
            exact Finset.sum_congr rfl (fun p _ => inner_bIns _ _ _ _)
    have h2 : ∀ p ∈ S ×ˢ S, ‖zf p‖ ^ 2 - ‖zf p‖ * (σ / d) ≤
        RCLike.re (inner ℂ (zf p) (bCon p.1 p.2 y)) := by
      intro p hp
      rw [hEq p hp, inner_add_right, map_add, inner_self_eq_norm_sq]
      have h3 : |RCLike.re (inner ℂ (zf p) (Ep p))| ≤ ‖zf p‖ * ‖Ep p‖ :=
        (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      have h4 : ‖zf p‖ * ‖Ep p‖ ≤ ‖zf p‖ * (σ / d) :=
        mul_le_mul_of_nonneg_left (hE p hp) (norm_nonneg _)
      have h5 := neg_abs_le (RCLike.re (inner ℂ (zf p) (Ep p)))
      linarith
    calc (∑ q ∈ S ×ˢ S, ‖zf q‖ ^ 2) - σ * (σ / d)
        = ∑ p ∈ S ×ˢ S, (‖zf p‖ ^ 2 - ‖zf p‖ * (σ / d)) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hσdef]
      _ ≤ ∑ p ∈ S ×ˢ S, RCLike.re (inner ℂ (zf p) (bCon p.1 p.2 y)) := Finset.sum_le_sum h2
      _ = ‖y‖ ^ 2 := by rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h1, map_sum]
  · -- the diagonal blocks
    intro i hi
    have hp : (i, i) ∈ S ×ˢ S := Finset.mem_product.2 ⟨hi, hi⟩
    have h2 : bCon i i y = zf (i, i) + Ep (i, i) := hEq (i, i) hp
    have h3 : bCon i i (mact (bigA S) u - y) = 0 := hcon (i, i) hp
    rw [map_sub, sub_eq_zero] at h3
    have h5 : zf (i, i) = bCon i i (mact (bigA S) u) - Ep (i, i) := by
      rw [h3, h2, add_sub_cancel_right]
    have h6 : ‖bCon i i (mact (bigA S) u)‖ ≤ ‖slice u i‖ / d := by
      rw [bCon_bigA S u hu i i hi hi, norm_dinv_smul]
      exact div_le_div_of_nonneg_right (norm_mvQ_le _ _) hd.le
    have h7 := hE (i, i) hp
    rw [h5]
    calc ‖bCon i i (mact (bigA S) u) - Ep (i, i)‖
        ≤ ‖bCon i i (mact (bigA S) u)‖ + ‖Ep (i, i)‖ := norm_sub_le _ _
      _ ≤ ‖slice u i‖ / d + σ / d := add_le_add h6 h7

theorem core_decomp (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (u : BigT d M)
    (hu : u ∈ bigDom (M := M) S) :
    ∃ zf : Fin d × Fin d → Ten d M,
      (∀ p, zf p ∈ Tsp (M := M) S p.1 p.2) ∧
      mact (bigA S) u - mact (bigB S) u = ∑ p ∈ S ×ˢ S, bIns p.1 p.2 (zf p) ∧
      ‖mact (bigA S) u‖ ^ 2 =
        ‖mact (bigB S) u‖ ^ 2 + ‖mact (bigA S) u - mact (bigB S) u‖ ^ 2 ∧
      ‖mact (bigA S) u - mact (bigB S) u‖ ^ 2 * (399 * (d : ℝ) ^ 2) ≤
        400 * S.card * ‖u‖ ^ 2 ∧
      ∑ i ∈ S, ‖zf (i, i)‖ ^ 2 ≤ (2 / d) ^ 2 * ‖u‖ ^ 2 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨y, zf, hzf, hysum, hyK, hxy⟩ := core_proj (M := M) S (mact (bigA S) u)
  have hcon := core_con S u hu y zf hzf hysum hxy
  have hB := core_B S u hu y zf hzf hysum hcon
  have hAB : mact (bigA S) u - mact (bigB S) u = y := by rw [hB, sub_sub_cancel]
  have hyx : inner ℂ y y = inner ℂ y (mact (bigA S) u) := by
    have h0 : inner ℂ y (mact (bigA S) u - y) = 0 :=
      Submodule.inner_right_of_mem_orthogonal hyK hxy
    rw [inner_sub_right, sub_eq_zero] at h0
    exact h0.symm
  obtain ⟨hI1, hI2, hdiag1⟩ := core_bounds S u hu y zf hzf hysum hyx hcon
  have hU := norm_sq_eq_sum_slice S u hu
  have hk0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hk2 : 400 * (S.card : ℝ) ^ 2 ≤ d := by exact_mod_cast hS
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := pow_pos hd 2
  have hσN : (∑ q ∈ S ×ˢ S, ‖zf q‖) ^ 2 ≤ (S.card : ℝ) ^ 2 * ∑ q ∈ S ×ˢ S, ‖zf q‖ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq' (S ×ˢ S) (fun q => ‖zf q‖)
    rw [Finset.card_product] at h
    calc (∑ q ∈ S ×ˢ S, ‖zf q‖) ^ 2
        ≤ ((S.card * S.card : ℕ) : ℝ) * ∑ q ∈ S ×ˢ S, ‖zf q‖ ^ 2 := h
      _ = (S.card : ℝ) ^ 2 * ∑ q ∈ S ×ˢ S, ‖zf q‖ ^ 2 := by push_cast; ring
  have hCS : (∑ p ∈ S ×ˢ S, ‖zf p‖ * (‖slice u p.1‖ / d)) ^ 2 ≤
      (∑ q ∈ S ×ˢ S, ‖zf q‖ ^ 2) * ((S.card : ℝ) * ‖u‖ ^ 2 / d ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ S) (fun p => ‖zf p‖)
      (fun p => ‖slice u p.1‖ / (d : ℝ))
    have h2 : ∑ p ∈ S ×ˢ S, (‖slice u p.1‖ / (d : ℝ)) ^ 2 =
        (S.card : ℝ) * ‖u‖ ^ 2 / d ^ 2 := by
      rw [Finset.sum_product, hU, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.sum_const, nsmul_eq_mul, div_pow]
      ring
    rw [h2] at h
    exact h
  obtain ⟨hYb, hkσ⟩ := core_numeric (‖y‖ ^ 2) (∑ q ∈ S ×ˢ S, ‖zf q‖ ^ 2)
    (∑ q ∈ S ×ˢ S, ‖zf q‖) (∑ p ∈ S ×ˢ S, ‖zf p‖ * (‖slice u p.1‖ / d)) (‖u‖ ^ 2)
    (S.card : ℝ) (d : ℝ) ((S.card : ℝ) * ‖u‖ ^ 2 / d ^ 2) hd hk0 hk2
    (Finset.sum_nonneg (fun q _ => sq_nonneg _)) (sq_nonneg _) (sq_nonneg _)
    (Finset.sum_nonneg (fun p _ => mul_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hd.le)))
    hI1 hI2 hσN hCS (div_nonneg (mul_nonneg hk0 (sq_nonneg _)) hd2.le)
    (div_mul_cancel₀ _ hd2.ne')
  have hdiag := diag_numeric S (fun i => ‖zf (i, i)‖) (fun i => ‖slice u i‖)
    (∑ q ∈ S ×ˢ S, ‖zf q‖) (‖u‖ ^ 2) (d : ℝ) hd (fun i _ => norm_nonneg _) hdiag1 hU.symm hkσ
  refine ⟨zf, hzf, hAB.trans hysum, ?_, ?_, hdiag⟩
  · rw [hAB, hB]
    have h0 : inner ℂ (mact (bigA S) u - y) y = 0 := by
      rw [inner_eq_zero_symm]
      exact Submodule.inner_right_of_mem_orthogonal hyK hxy
    have h5 := norm_add_sq (𝕜 := ℂ) (mact (bigA S) u - y) y
    rw [h0, map_zero, mul_zero, add_zero, sub_add_cancel] at h5
    exact h5
  · rw [hAB]
    exact hYb

/-! ### Evaluation of the Bell insertions -/

theorem col_orth (U : UG d) (i j : Fin d) :
    ∑ a : Fin d, (U : Matrix (Fin d) (Fin d) ℂ) a i * star ((U : Matrix (Fin d) (Fin d) ℂ) a j) =
      if j = i then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U) j) i
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.star_apply, mul_comm]

/-- `∏_{l ∈ S} U(x_l, l) conj U(y_l, l)`. -/
abbrev prodU (S : Finset (Fin d)) (U : UG d) (h : Hid d) : ℂ :=
  ∏ l ∈ S, ((U : Matrix (Fin d) (Fin d) ℂ) (h.1 l) l *
    star ((U : Matrix (Fin d) (Fin d) ℂ) (h.2 l) l))

theorem sum_prodU_self (S : Finset (Fin d)) (U : UG d) (i : Fin d) (hi : i ∈ S) (h : Hid d) :
    ∑ a : Fin d, prodU S U (Function.update h.1 i a, Function.update h.2 i a) =
      prodU (S.erase i) U h := by
  have key : ∀ a : Fin d, prodU S U (Function.update h.1 i a, Function.update h.2 i a) =
      ((U : Matrix (Fin d) (Fin d) ℂ) a i * star ((U : Matrix (Fin d) (Fin d) ℂ) a i)) *
        prodU (S.erase i) U h := by
    intro a
    simp only [prodU]
    rw [← Finset.mul_prod_erase S _ hi]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro l hl
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl),
      Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  simp only [key]
  rw [← Finset.sum_mul, col_orth U i i, if_pos rfl, one_mul]

theorem sum_prodU_ne (S : Finset (Fin d)) (U : UG d) (i j : Fin d) (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) (h : Hid d) :
    ∑ a : Fin d, prodU S U (Function.update h.1 i a, Function.update h.2 j a) = 0 := by
  have hj' : j ∈ S.erase i := Finset.mem_erase.2 ⟨hij.symm, hj⟩
  have key : ∀ a : Fin d, prodU S U (Function.update h.1 i a, Function.update h.2 j a) =
      ((U : Matrix (Fin d) (Fin d) ℂ) a i * star ((U : Matrix (Fin d) (Fin d) ℂ) a j)) *
        (star ((U : Matrix (Fin d) (Fin d) ℂ) (h.2 i) i) * (U : Matrix (Fin d) (Fin d) ℂ) (h.1 j) j *
          ∏ l ∈ (S.erase i).erase j, ((U : Matrix (Fin d) (Fin d) ℂ) (h.1 l) l *
            star ((U : Matrix (Fin d) (Fin d) ℂ) (h.2 l) l))) := by
    intro a
    simp only [prodU]
    rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase (S.erase i) _ hj']
    rw [Function.update_self, Function.update_of_ne hij, Function.update_of_ne hij.symm,
      Function.update_self]
    have hprod : ∏ l ∈ (S.erase i).erase j,
        ((U : Matrix (Fin d) (Fin d) ℂ) (Function.update h.1 i a l) l *
          star ((U : Matrix (Fin d) (Fin d) ℂ) (Function.update h.2 j a l) l)) =
        ∏ l ∈ (S.erase i).erase j, ((U : Matrix (Fin d) (Fin d) ℂ) (h.1 l) l *
          star ((U : Matrix (Fin d) (Fin d) ℂ) (h.2 l) l)) := by
      apply Finset.prod_congr rfl
      intro l hl
      rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)),
        Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [hprod]
    ring
  simp only [key]
  rw [← Finset.sum_mul, col_orth U i j, if_neg (Ne.symm hij), zero_mul]

theorem gam_bIns_self (S : Finset (Fin d)) (i : Fin d) (hi : i ∈ S) (w : Ten d M)
    (hw : ∀ z : Idx d M, (z.1.1 i ≠ 0 ∨ z.1.2 i ≠ 0) → w z = 0) (U : UG d) :
    gam S (bIns i i w) U = ((Real.sqrt (d : ℝ) : ℝ) : ℂ) • gam (S.erase i) w U := by
  refine PiLp.ext (fun c => ?_)
  simp only [gam, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
  change (d : ℂ) ^ S.card * ∑ h : Hid d, bIns i i w (h, c) * prodU S U h =
    ((Real.sqrt (d : ℝ) : ℝ) : ℂ) *
      ((d : ℂ) ^ (S.erase i).card * ∑ h : Hid d, w (h, c) * prodU (S.erase i) U h)
  have step : ∑ h : Hid d, bIns i i w (h, c) * prodU S U h =
      cδ d * ∑ h : Hid d, w (h, c) * prodU (S.erase i) U h := by
    calc ∑ h : Hid d, bIns i i w (h, c) * prodU S U h
        = ∑ h : Hid d, (if h.1 i = h.2 i then
            cδ d * w ((Function.update h.1 i 0, Function.update h.2 i 0), c) * prodU S U h
            else 0) := by
          apply Finset.sum_congr rfl
          intro h _
          simp only [bIns_apply]
          split_ifs <;> simp
      _ = ∑ h : Hid d, (if h.1 i = 0 ∧ h.2 i = 0 then
            ∑ a, cδ d * w (h, c) * prodU S U (Function.update h.1 i a, Function.update h.2 i a)
            else 0) :=
          sum_bellH i i (fun (g g' : Hid d) (_ : Fin d) => cδ d * w (g', c) * prodU S U g)
      _ = ∑ h : Hid d, cδ d * (w (h, c) * prodU (S.erase i) U h) := by
          apply Finset.sum_congr rfl
          intro h _
          split_ifs with h0
          · rw [← Finset.mul_sum, sum_prodU_self S U i hi h]
            ring
          · rw [hw (h, c) (not_and_or.1 h0)]
            ring
      _ = cδ d * ∑ h : Hid d, w (h, c) * prodU (S.erase i) U h := by
          rw [Finset.mul_sum]
  rw [step, ← Finset.card_erase_add_one hi, pow_succ]
  calc (d : ℂ) ^ (S.erase i).card * (d : ℂ) *
        (cδ d * ∑ h : Hid d, w (h, c) * prodU (S.erase i) U h)
      = (d : ℂ) ^ (S.erase i).card * ((d : ℂ) * cδ d) *
          ∑ h : Hid d, w (h, c) * prodU (S.erase i) U h := by ring
    _ = _ := by rw [natCast_mul_cδ]; ring

theorem gam_bIns_ne (S : Finset (Fin d)) (i j : Fin d) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (w : Ten d M) (U : UG d) : gam S (bIns i j w) U = 0 := by
  refine PiLp.ext (fun c => ?_)
  simp only [gam, PiLp.toLp_apply, PiLp.zero_apply]
  change (d : ℂ) ^ S.card * ∑ h : Hid d, bIns i j w (h, c) * prodU S U h = 0
  have step : ∑ h : Hid d, bIns i j w (h, c) * prodU S U h = 0 := by
    calc ∑ h : Hid d, bIns i j w (h, c) * prodU S U h
        = ∑ h : Hid d, (if h.1 i = h.2 j then
            cδ d * w ((Function.update h.1 i 0, Function.update h.2 j 0), c) * prodU S U h
            else 0) := by
          apply Finset.sum_congr rfl
          intro h _
          simp only [bIns_apply]
          split_ifs <;> simp
      _ = ∑ h : Hid d, (if h.1 i = 0 ∧ h.2 j = 0 then
            ∑ a, cδ d * w (h, c) * prodU S U (Function.update h.1 i a, Function.update h.2 j a)
            else 0) :=
          sum_bellH i j (fun (g g' : Hid d) (_ : Fin d) => cδ d * w (g', c) * prodU S U g)
      _ = 0 := by
          apply Finset.sum_eq_zero
          intro h _
          split_ifs
          · rw [← Finset.mul_sum, sum_prodU_ne S U i j hi hj hij h, mul_zero]
          · rfl
  rw [step, mul_zero]

theorem gam_zero' (S : Finset (Fin d)) (U : UG d) : gam S (0 : Ten d M) U = 0 := by
  refine PiLp.ext (fun c => ?_)
  simp [gam]

/-- `Γ_S(·)(U)` as an additive map. -/
def gamHom (S : Finset (Fin d)) (U : UG d) : Ten d M →+ Vis d M where
  toFun w := gam S w U
  map_zero' := gam_zero' S U
  map_add' w₁ w₂ := by
    have h := gam_add_smul S 1 w₁ w₂ U
    rwa [one_smul, one_smul] at h

theorem gam_sum' {ι : Type*} (S : Finset (Fin d)) (s : Finset ι) (f : ι → Ten d M) (U : UG d) :
    gam S (∑ q ∈ s, f q) U = ∑ q ∈ s, gam S (f q) U :=
  map_sum (gamHom (M := M) S U) f s

/-! ### The Gram estimate for `A` -/

theorem bigA_gram_aux (S : Finset (Fin d)) (u : BigT d M) (hu : u ∈ bigDom (M := M) S) :
    |‖mact (bigA S) u‖ ^ 2 - ‖u‖ ^ 2| ≤ (S.card : ℝ) / d * ‖u‖ ^ 2 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hul : ∀ l ∈ S, slice u l ∈ retDom (M := M) S l :=
    fun l hl => ((mem_bigDom S u).1 hu l).1 hl
  have hT : ∀ l ∈ S, ∀ m ∈ S,
      |RCLike.re (inner ℂ (mact (insMat (M := M) l) (slice u l))
          (mact (insMat (M := M) m) (slice u m))) -
        (if l = m then ‖slice u l‖ ^ 2 else 0)| ≤ ‖slice u l‖ * ‖slice u m‖ / d := by
    intro l hl m hm
    by_cases hlm : l = m
    · rw [if_pos hlm, ← hlm, inner_self_eq_norm_sq, (insMat_props S l _ (hul l hl)).1, sub_self,
        abs_zero]
      positivity
    · rw [if_neg hlm, sub_zero, inner_insA,
        qCon_insA l m hlm _ (fun z hz => ((mem_retDom S m _).1 (hul m hm)).2.1 z hz),
        inner_smul_right]
      calc |RCLike.re (((d : ℂ))⁻¹ * inner ℂ (slice u l) (swX l m (slice u m)))|
          ≤ ‖((d : ℂ))⁻¹ * inner ℂ (slice u l) (swX l m (slice u m))‖ := RCLike.abs_re_le_norm _
        _ = ‖inner ℂ (slice u l) (swX l m (slice u m))‖ / d := by
            rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
        _ ≤ ‖slice u l‖ * ‖slice u m‖ / d := by
            gcongr
            calc ‖inner ℂ (slice u l) (swX l m (slice u m))‖
                ≤ ‖slice u l‖ * ‖swX l m (slice u m)‖ := norm_inner_le_norm _ _
              _ = ‖slice u l‖ * ‖slice u m‖ := by rw [norm_swX]
  have hx := bigA_eq S u hu
  have hU := norm_sq_eq_sum_slice S u hu
  have key : ‖mact (bigA S) u‖ ^ 2 - ‖u‖ ^ 2 = ∑ l ∈ S, ∑ m ∈ S,
      (RCLike.re (inner ℂ (mact (insMat (M := M) l) (slice u l))
          (mact (insMat (M := M) m) (slice u m))) -
        (if l = m then ‖slice u l‖ ^ 2 else 0)) := by
    rw [hU, ← inner_self_eq_norm_sq (𝕜 := ℂ), hx, sum_inner, map_sum]
    simp only [inner_sum, map_sum, Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.sum_ite_eq, if_pos hl]
  rw [key]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun l _ => Finset.abs_sum_le_sum_abs _ _)).trans ?_
  refine (Finset.sum_le_sum (fun l hl => Finset.sum_le_sum (fun m hm => hT l hl m hm))).trans ?_
  have h1 : ∑ l ∈ S, ∑ m ∈ S, ‖slice u l‖ * ‖slice u m‖ / (d : ℝ) =
      (∑ l ∈ S, ‖slice u l‖) ^ 2 / d := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_div]
  rw [h1, hU]
  have h2 := sq_sum_le_card_mul_sum_sq' S (fun l => ‖slice u l‖)
  calc (∑ l ∈ S, ‖slice u l‖) ^ 2 / d ≤ (S.card * ∑ l ∈ S, ‖slice u l‖ ^ 2) / d :=
        div_le_div_of_nonneg_right h2 hd.le
    _ = S.card / d * ∑ l ∈ S, ‖slice u l‖ ^ 2 := by ring

/-! ### Polar parts -/

theorem invSqrtFn_cube (x : ℝ) : x * (invSqrtFn x * invSqrtFn x * invSqrtFn x) = invSqrtFn x := by
  unfold invSqrtFn
  split_ifs with h
  · have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt h.le
    have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 h).ne'
    calc x * ((Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹)
        = (Real.sqrt x * Real.sqrt x) *
            ((Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹) := by rw [hs]
      _ = (Real.sqrt x * (Real.sqrt x)⁻¹) * (Real.sqrt x * (Real.sqrt x)⁻¹) *
            (Real.sqrt x)⁻¹ := by ring
      _ = (Real.sqrt x)⁻¹ := by rw [mul_inv_cancel₀ hs0]; ring
  · ring

theorem invSqrtFn_proj (x : ℝ) (hx : 0 ≤ x) : x * (invSqrtFn x * x * invSqrtFn x) = x := by
  unfold invSqrtFn
  split_ifs with h
  · have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt h.le
    have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 h).ne'
    calc x * ((Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹)
        = x * ((Real.sqrt x)⁻¹ * (Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹) := by rw [hs]
      _ = x * ((Real.sqrt x * (Real.sqrt x)⁻¹) * (Real.sqrt x * (Real.sqrt x)⁻¹)) := by ring
      _ = x := by rw [mul_inv_cancel₀ hs0]; ring
  · have h0 : x = 0 := le_antisymm (not_lt.1 h) hx
    rw [h0]
    ring

open scoped ComplexOrder in
theorem polar_ids {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix m n ℂ) :
    ∃ R : Matrix n n ℂ, polarPart B = B * R ∧ Rᴴ = R ∧
      R * (Bᴴ * B) * R = Bᴴ * B * (R * R) ∧
      Bᴴ * B * (R * (Bᴴ * B) * R) = Bᴴ * B ∧
      R = Bᴴ * B * (R * R * R) := by
  have hG : (Bᴴ * B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  have hsa : IsSelfAdjoint (Bᴴ * B) := hG
  have hfin : (spectrum ℝ (Bᴴ * B)).Finite := by
    rw [hG.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ (Bᴴ * B)) :=
    fun f => hfin.continuousOn f
  have hnn : ∀ x ∈ spectrum ℝ (Bᴴ * B), 0 ≤ x := by
    intro x hx
    rw [hG.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (Matrix.posSemidef_conjTranspose_mul_self B).eigenvalues_nonneg i
  have hm : ∀ f g : ℝ → ℝ, cfc (fun x => f x * g x) (Bᴴ * B) =
      cfc f (Bᴴ * B) * cfc g (Bᴴ * B) := fun f g => cfc_mul f g (Bᴴ * B) (hcont f) (hcont g)
  have hid : cfc (fun x : ℝ => x) (Bᴴ * B) = Bᴴ * B := cfc_id' ℝ (Bᴴ * B) hsa
  have m1 : cfc (fun x => invSqrtFn x * x * invSqrtFn x) (Bᴴ * B) =
      cfc (fun x => invSqrtFn x * x) (Bᴴ * B) * cfc invSqrtFn (Bᴴ * B) :=
    hm (fun x => invSqrtFn x * x) invSqrtFn
  have m2 : cfc (fun x => invSqrtFn x * x) (Bᴴ * B) =
      cfc invSqrtFn (Bᴴ * B) * cfc (fun x : ℝ => x) (Bᴴ * B) :=
    hm invSqrtFn (fun x => x)
  have m3 : cfc (fun x => x * (invSqrtFn x * invSqrtFn x)) (Bᴴ * B) =
      cfc (fun x : ℝ => x) (Bᴴ * B) * cfc (fun x => invSqrtFn x * invSqrtFn x) (Bᴴ * B) :=
    hm (fun x => x) (fun x => invSqrtFn x * invSqrtFn x)
  have m4 : cfc (fun x => invSqrtFn x * invSqrtFn x) (Bᴴ * B) =
      cfc invSqrtFn (Bᴴ * B) * cfc invSqrtFn (Bᴴ * B) :=
    hm invSqrtFn invSqrtFn
  have m5 : cfc (fun x => x * (invSqrtFn x * x * invSqrtFn x)) (Bᴴ * B) =
      cfc (fun x : ℝ => x) (Bᴴ * B) * cfc (fun x => invSqrtFn x * x * invSqrtFn x) (Bᴴ * B) :=
    hm (fun x => x) (fun x => invSqrtFn x * x * invSqrtFn x)
  have m6 : cfc (fun x => invSqrtFn x * invSqrtFn x * invSqrtFn x) (Bᴴ * B) =
      cfc (fun x => invSqrtFn x * invSqrtFn x) (Bᴴ * B) * cfc invSqrtFn (Bᴴ * B) :=
    hm (fun x => invSqrtFn x * invSqrtFn x) invSqrtFn
  have m7 : cfc (fun x => x * (invSqrtFn x * invSqrtFn x * invSqrtFn x)) (Bᴴ * B) =
      cfc (fun x : ℝ => x) (Bᴴ * B) *
        cfc (fun x => invSqrtFn x * invSqrtFn x * invSqrtFn x) (Bᴴ * B) :=
    hm (fun x => x) (fun x => invSqrtFn x * invSqrtFn x * invSqrtFn x)
  have e1 : cfc invSqrtFn (Bᴴ * B) * (Bᴴ * B) * cfc invSqrtFn (Bᴴ * B) =
      cfc (fun x => invSqrtFn x * x * invSqrtFn x) (Bᴴ * B) := by
    rw [m1, m2, hid]
  have e2 : Bᴴ * B * (cfc invSqrtFn (Bᴴ * B) * cfc invSqrtFn (Bᴴ * B)) =
      cfc (fun x => x * (invSqrtFn x * invSqrtFn x)) (Bᴴ * B) := by
    rw [m3, m4, hid]
  refine ⟨cfc invSqrtFn (Bᴴ * B), ?_, ?_, ?_, ?_, ?_⟩
  · unfold polarPart
    rw [hG.cfc_eq invSqrtFn]
  · exact (cfc_predicate invSqrtFn (Bᴴ * B) : IsSelfAdjoint (cfc invSqrtFn (Bᴴ * B))).star_eq
  · rw [e1, e2]
    congr 1
    funext x
    ring
  · calc Bᴴ * B * (cfc invSqrtFn (Bᴴ * B) * (Bᴴ * B) * cfc invSqrtFn (Bᴴ * B))
        = cfc (fun x => x * (invSqrtFn x * x * invSqrtFn x)) (Bᴴ * B) := by
          rw [e1, m5, hid]
      _ = cfc (fun x : ℝ => x) (Bᴴ * B) :=
          cfc_congr (fun x hx => invSqrtFn_proj x (hnn x hx))
      _ = Bᴴ * B := hid
  · calc cfc invSqrtFn (Bᴴ * B)
        = cfc (fun x => x * (invSqrtFn x * invSqrtFn x * invSqrtFn x)) (Bᴴ * B) :=
          cfc_congr (fun x _ => (invSqrtFn_cube x).symm)
      _ = Bᴴ * B * (cfc invSqrtFn (Bᴴ * B) * cfc invSqrtFn (Bᴴ * B) *
            cfc invSqrtFn (Bᴴ * B)) := by
          rw [m7, m6, m4, hid]

/-- The properties of `W`, given the Gram estimate for `B`. -/
theorem bigW_aux (S : Finset (Fin d)) (hkd : 2 * (S.card : ℝ) < d)
    (hgram : ∀ v ∈ bigDom (M := M) S,
      |‖mact (bigB S) v‖ ^ 2 - ‖v‖ ^ 2| ≤ 2 * (S.card : ℝ) / d * ‖v‖ ^ 2) :
    (∀ u ∈ bigDom (M := M) S, ‖mact (bigW S) u‖ = ‖u‖ ∧ IsTL S (mact (bigW S) u)) ∧
    (∀ w : Ten d M, retPart S w ∈ bigDom (M := M) S ∧
      ‖retPart S w‖ ^ 2 + ‖restPart S w‖ ^ 2 = ‖w‖ ^ 2) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨R, hW, hRh, hRGR, hGP, hRc⟩ := polar_ids (bigB (M := M) S)
  have hWd : bigW (M := M) S = bigB S * R := hW
  refine ⟨fun u hu => ⟨?_, ?_⟩, fun w => ⟨?_, ?_⟩⟩
  · have hPmem : mact (R * ((bigB (M := M) S)ᴴ * bigB S) * R) u ∈ bigDom (M := M) S := by
      rw [hRGR, Matrix.mul_assoc, mact_mul]
      exact bigBH_range S _
    obtain ⟨v, hv⟩ : ∃ v : BigT d M, v = u - mact (R * ((bigB (M := M) S)ᴴ * bigB S) * R) u :=
      ⟨_, rfl⟩
    have hvmem : v ∈ bigDom (M := M) S := by
      rw [hv]
      exact Submodule.sub_mem _ hu hPmem
    have hGv : mact ((bigB (M := M) S)ᴴ * bigB S) v = 0 := by
      rw [hv, mact_sub, ← mact_mul, hGP, sub_self]
    have hBv : mact (bigB (M := M) S) v = 0 := by
      have h1 : ‖mact (bigB (M := M) S) v‖ ^ 2 = 0 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_mact, ← mact_mul, hGv, inner_zero_right,
          map_zero]
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)
    have hv0 : v = 0 := by
      have h := hgram v hvmem
      rw [hBv, norm_zero, zero_pow two_ne_zero, zero_sub, abs_neg,
        abs_of_nonneg (sq_nonneg _)] at h
      have h3 : 2 * (S.card : ℝ) / d < 1 := by rw [div_lt_one hd]; exact hkd
      have h4 : ‖v‖ ^ 2 = 0 := by
        by_contra hne
        have hpos : 0 < ‖v‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
        nlinarith
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h4)
    have hPu : mact (R * ((bigB (M := M) S)ᴴ * bigB S) * R) u = u := by
      have h := hv.symm.trans hv0
      exact (sub_eq_zero.1 h).symm
    have hWW : (bigW (M := M) S)ᴴ * bigW S = R * ((bigB (M := M) S)ᴴ * bigB S) * R := by
      rw [hWd, Matrix.conjTranspose_mul, hRh]
      simp only [Matrix.mul_assoc]
    have hsq : ‖mact (bigW (M := M) S) u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_mact,
        ← mact_mul, hWW, hPu]
    exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq.le)
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq.ge)
  · show mact (bigW (M := M) S) u ∈ tlSub (M := M) S
    rw [hWd, bigB, tlMat, Matrix.mul_assoc, mact_mul, mact_projMat]
    exact Submodule.starProjection_apply_mem _ _
  · show mact (bigW (M := M) S)ᴴ w ∈ bigDom (M := M) S
    rw [hWd, Matrix.conjTranspose_mul, hRh]
    have e : R * (bigB (M := M) S)ᴴ = (bigB S)ᴴ * (bigB S * (R * R * R) * (bigB S)ᴴ) := by
      calc R * (bigB (M := M) S)ᴴ = ((bigB S)ᴴ * bigB S * (R * R * R)) * (bigB S)ᴴ := by
            rw [← hRc]
        _ = (bigB S)ᴴ * (bigB S * (R * R * R) * (bigB S)ᴴ) := by simp only [Matrix.mul_assoc]
    rw [e, mact_mul]
    exact bigBH_range S _
  · have hPI : bigW (M := M) S * (bigW S)ᴴ * bigW S = bigW S :=
      polarPart_partialIsometry (bigB (M := M) S)
    change ‖mact (bigW (M := M) S)ᴴ w‖ ^ 2 +
      ‖w - mact (bigW S) (mact (bigW S)ᴴ w)‖ ^ 2 = ‖w‖ ^ 2
    have h3 : (bigW (M := M) S)ᴴ * bigW S * (bigW S)ᴴ = (bigW S)ᴴ := by
      have := congrArg (fun X => Xᴴ) hPI
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at this
      rw [Matrix.mul_assoc]
      exact this
    have h1 : RCLike.re (inner ℂ w (mact (bigW (M := M) S) (mact (bigW S)ᴴ w))) =
        ‖mact (bigW (M := M) S)ᴴ w‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_mact, Matrix.conjTranspose_conjTranspose]
    have h2 : ‖mact (bigW (M := M) S) (mact (bigW S)ᴴ w)‖ ^ 2 =
        ‖mact (bigW (M := M) S)ᴴ w‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_mact,
        ← mact_mul, ← mact_mul, h3]
    rw [norm_sub_sq (𝕜 := ℂ), h1, h2]
    ring

end

end Indefinite.HMInsertAAux

namespace Indefinite.HM

noncomputable section

variable {d : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]

theorem bigA_gram (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (u : BigT d M)
    (hu : u ∈ bigDom (M := M) S) :
    |‖mact (bigA S) u‖ ^ 2 - ‖u‖ ^ 2| ≤ (S.card : ℝ) / d * ‖u‖ ^ 2 := by
  exact Indefinite.HMInsertAAux.bigA_gram_aux S u hu

theorem bigA_sub_bigB (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (u : BigT d M)
    (hu : u ∈ bigDom (M := M) S) :
    ‖mact (bigA S) u - mact (bigB S) u‖ ≤ 2 * Real.sqrt S.card / d * ‖u‖ := by
  obtain ⟨_, _, _, _, hY, _⟩ := Indefinite.HMInsertAAux.core_decomp S hS u hu
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hk0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hR : 0 ≤ 2 * Real.sqrt S.card / d * ‖u‖ :=
    mul_nonneg (div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hd.le) (norm_nonneg _)
  have hsq : (2 * Real.sqrt S.card / d * ‖u‖) ^ 2 = 4 * S.card * ‖u‖ ^ 2 / d ^ 2 := by
    rw [show (2 * Real.sqrt S.card / d * ‖u‖) ^ 2 =
      4 * Real.sqrt S.card ^ 2 * ‖u‖ ^ 2 / d ^ 2 by ring, Real.sq_sqrt hk0]
  apply (sq_le_sq₀ (norm_nonneg _) hR).1
  rw [hsq, le_div_iff₀ (pow_pos hd 2)]
  have hU0 : 0 ≤ (S.card : ℝ) * ‖u‖ ^ 2 := mul_nonneg hk0 (sq_nonneg _)
  linarith

theorem bigB_gram (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (u : BigT d M)
    (hu : u ∈ bigDom (M := M) S) :
    |‖mact (bigB S) u‖ ^ 2 - ‖u‖ ^ 2| ≤ 2 * (S.card : ℝ) / d * ‖u‖ ^ 2 := by
  obtain ⟨_, _, _, hpy, hY, _⟩ := Indefinite.HMInsertAAux.core_decomp S hS u hu
  have hA := Indefinite.HMInsertAAux.bigA_gram_aux S u hu
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hk0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hU0 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
  have hd400 : (S.card : ℝ) * 400 ≤ S.card * (399 * d) := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ S.card := Nat.one_le_cast.mpr hpos
      have hk2 : 400 * (S.card : ℝ) ^ 2 ≤ d := by exact_mod_cast hS
      have h3 : (S.card : ℝ) * 1 ≤ S.card * S.card := mul_le_mul_of_nonneg_left h1 hk0
      have h2 : (400 : ℝ) ≤ 399 * d := by linarith
      exact mul_le_mul_of_nonneg_left h2 hk0
  have hE : ‖mact (bigA S) u - mact (bigB S) u‖ ^ 2 ≤ (S.card : ℝ) / d * ‖u‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    have h3 : (‖mact (bigA S) u - mact (bigB S) u‖ ^ 2 * d) * (399 * d) ≤
        ((S.card : ℝ) * ‖u‖ ^ 2) * (399 * d) := by
      have h4 := mul_le_mul_of_nonneg_right hd400 hU0
      linarith
    exact le_of_mul_le_mul_right h3 (mul_pos (by norm_num) hd)
  rw [hpy] at hA
  have hE0 := sq_nonneg ‖mact (bigA S) u - mact (bigB S) u‖
  have e : 2 * (S.card : ℝ) / d * ‖u‖ ^ 2 = 2 * ((S.card : ℝ) / d * ‖u‖ ^ 2) := by ring
  rw [e]
  rw [abs_le] at hA ⊢
  constructor <;> linarith [hA.1, hA.2]

/-- The defect of the projection onto traceless tensors (paper: `(A - B) v = D z` and, by column
orthogonality, `Γ_S D z = √d Σ_i Γ_{S \ {i}} z_{ii}` with `‖(z_{ii})_i‖ ≤ 2‖v‖/d`). -/
theorem insertion_defect (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (u : BigT d M)
    (hu : u ∈ bigDom (M := M) S) :
    ∃ z : Fin d → Ten d M, (∀ i ∈ S, IsTL (S.erase i) (z i)) ∧
      (∀ U, gam S (mact (bigA S) u - mact (bigB S) u) U =
        ((Real.sqrt (d : ℝ) : ℝ) : ℂ) • ∑ i ∈ S, gam (S.erase i) (z i) U) ∧
      ∑ i ∈ S, ‖z i‖ ^ 2 ≤ (2 / d) ^ 2 * ‖u‖ ^ 2 := by
  obtain ⟨zf, hzf, hdec, _, _, hdiag⟩ := Indefinite.HMInsertAAux.core_decomp S hS u hu
  refine ⟨fun i => zf (i, i), ?_, ?_, hdiag⟩
  · intro i _
    exact Indefinite.HMInsertAAux.Tsp_sub_tl S i (zf (i, i)) (hzf (i, i))
  · intro U
    rw [hdec, Indefinite.HMInsertAAux.gam_sum', Finset.sum_product, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i]
    · exact Indefinite.HMInsertAAux.gam_bIns_self S i hi (zf (i, i))
        ((Indefinite.HMInsertAAux.mem_Tsp S i i _).1 (hzf (i, i))).2.1 U
    · intro j hj hji
      exact Indefinite.HMInsertAAux.gam_bIns_ne S i j hi hj (Ne.symm hji) (zf (i, j)) U
    · intro h
      exact absurd hi h

/-- `W = B G^{-1/2}`: isometric on the return domains with traceless outputs; `v = W† w` lies in
the return domains and `‖v‖² + ‖w₀‖² = ‖w‖²`. -/
theorem bigW_props (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) :
    (∀ u ∈ bigDom (M := M) S, ‖mact (bigW S) u‖ = ‖u‖ ∧ IsTL S (mact (bigW S) u)) ∧
    (∀ w : Ten d M, retPart S w ∈ bigDom (M := M) S ∧
      ‖retPart S w‖ ^ 2 + ‖restPart S w‖ ^ 2 = ‖w‖ ^ 2) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hkd : 2 * (S.card : ℝ) < d := by
    have hk0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0, Nat.cast_zero, mul_zero]
      exact hd
    · have h1 : (1 : ℝ) ≤ S.card := Nat.one_le_cast.mpr hpos
      have hk2 : 400 * (S.card : ℝ) ^ 2 ≤ d := by exact_mod_cast hS
      have h3 : (S.card : ℝ) * 1 ≤ S.card * S.card := mul_le_mul_of_nonneg_left h1 hk0
      linarith
  exact Indefinite.HMInsertAAux.bigW_aux S hkd (fun v hv => bigB_gram S hS v hv)

end

end Indefinite.HM
