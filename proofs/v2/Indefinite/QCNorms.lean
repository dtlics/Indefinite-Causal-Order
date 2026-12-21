import Indefinite.QCBell
import Indefinite.QCRepBound
import Indefinite.QCShiftPaths

/-!
# Proposition 8: orthogonality and norm bounds for `T`

Blueprint module for the proof of Proposition 8 (`Indefinite.qubit_cubic_lower_bound`).
`Ko = liftK M (Kb d)` is the oracle of the channel `D`, `v_a = (T_π |a⟩)_π`, `T = tOp` and
`h = (R^{[L]}_π |1⟩)_π = v₁'(0)` with `L = Lf M d`.

* `base_J_facts`, `Lf_facts` : `W D`, `W† D`, `L` are centred contractions and `W L` is a
  contraction ("a fixed list of contractions `J` satisfying `D†J = 0`");
* `inner_v0_Th` : "Now `⟨v₀|T|h⟩ = 0`";
* `pnorm_T_v0`, `pnorm_Tadj_v0`, `pnorm_T_h` : "We get `‖T v₀‖, ‖T† v₀‖ ≤ q` and
  `‖T h‖ = O(q^{3/2})`".
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite
noncomputable section

open ICO.BudgetQueryTree

variable {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ}

namespace QCNormsAux

/-! ### The concrete families, entry by entry -/

theorem liftK_Kb_zero : liftK M (Kb d) 0 = K0 d ⊗ₖ (1 : CMatrix M) := rfl

theorem liftK_Kb_one : liftK M (Kb d) 1 = K1 d ⊗ₖ (1 : CMatrix M) := rfl

theorem Lf_zero : Lf M d 0 = L0 d ⊗ₖ (1 : CMatrix M) := rfl

theorem Lf_one : Lf M d 1 = 0 := rfl

theorem JC_zero {H : Type} [Fintype H] [DecidableEq H] (L : Fin 2 → CMatrix H) : JC L 0 = 0 :=
  rfl

theorem JC_one {H : Type} [Fintype H] [DecidableEq H] (L : Fin 2 → CMatrix H) : JC L 1 = L 0 :=
  rfl

/-- `K₀† L₀ = (|0⟩⟨1|)(|0⟩⟨0|) = 0`. -/
theorem K0H_L0 : (K0 d)ᴴ * L0 d = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  simp only [Matrix.conjTranspose_apply, K0, L0, Matrix.of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem vsq_zero {X : Type*} [Fintype X] : vsq (0 : X → ℂ) = 0 := by
  simp [vsq]

/-- `L₀ ⊗ 1` keeps the components on target level `0` and kills the others. -/
theorem L0kron_mulVec_apply (ψ : Fin d × M → ℂ) (i : Fin d) (m : M) :
    ((L0 d ⊗ₖ (1 : CMatrix M)) *ᵥ ψ) (i, m) = if (i : ℕ) = 0 then ψ (i, m) else 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_eq_single (i, m)]
  · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
    simp only [L0, Matrix.of_apply, and_self]
    split_ifs <;> simp
  · rintro ⟨j, m'⟩ hne
    rw [Matrix.kronecker_apply, Matrix.one_apply]
    by_cases hm : m = m'
    · subst hm
      have hij : ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 0) := by
        rintro ⟨hi, hj⟩
        exact hne (Prod.ext (Fin.ext (hj.trans hi.symm)) rfl)
      simp only [L0, Matrix.of_apply, if_neg hij, zero_mul]
    · simp only [if_neg hm, mul_zero, zero_mul]

/-- `L₀ ⊗ 1` is a contraction. -/
theorem vsq_L0kron_le (ψ : Fin d × M → ℂ) :
    vsq ((L0 d ⊗ₖ (1 : CMatrix M)) *ᵥ ψ) ≤ vsq ψ := by
  unfold vsq
  refine Finset.sum_le_sum (fun x _ => ?_)
  obtain ⟨i, m⟩ := x
  rw [L0kron_mulVec_apply]
  split_ifs
  · exact le_rfl
  · exact (by simp : ‖(0 : ℂ)‖ ^ 2 = 0).trans_le (sq_nonneg _)

/-! ### Norms of path families -/

section general
variable {P X : Type*} [Fintype P] [Fintype X]

theorem pnorm_le_of_psq_le (f : P → X → ℂ) {c : ℝ} (hc : 0 ≤ c) (h : psq f ≤ c ^ 2) :
    pnorm f ≤ c :=
  (Real.sqrt_le_left hc).2 h

theorem pnorm_le_mul_sqrt (f : P → X → ℂ) (n : ℕ) (h : psq f ≤ (n : ℝ) ^ 3) :
    pnorm f ≤ n * Real.sqrt n := by
  refine pnorm_le_of_psq_le f (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc psq f ≤ (n : ℝ) ^ 3 := h
    _ = (n : ℝ) ^ 2 * n := by ring

theorem pnorm_add4_le (a b c e : P → X → ℂ) {r : ℝ} (ha : pnorm a ≤ r) (hb : pnorm b ≤ r)
    (hc : pnorm c ≤ r) (he : pnorm e ≤ r) : pnorm (a + b + c + e) ≤ 4 * r := by
  have h1 := pnorm_add_le (a + b + c) e
  have h2 := pnorm_add_le (a + b) c
  have h3 := pnorm_add_le a b
  linarith

theorem all2 {α : Type*} {p : α → Prop} {a b : α} (ha : p a) (hb : p b) :
    ∀ x ∈ [a, b], p x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> assumption

theorem all3 {α : Type*} {p : α → Prop} {a b c : α} (ha : p a) (hb : p b) (hc : p c) :
    ∀ x ∈ [a, b, c], p x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

end general

/-! ### The general statements, for any oracle family -/

section tree
variable {H O B : Type} [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O] [Fintype B]
  [DecidableEq B]

/-- "Cancel backwards to the last chosen position": the path vectors are orthogonal to a
replacement whose last member is centred. -/
theorem pinner_pv_rv_eq_zero (Ko : Fin 2 → CMatrix H) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1)
    (tree : Tree H O q B) (Js : List (Fin 2 → CMatrix H)) (hne : Js ≠ [])
    (hc : IsCentered Ko (Js.getLast hne)) (φ ψ : B → ℂ) :
    pinner (tree.pv Ko φ) (tree.rv Ko Js ψ) = 0 := by
  have h := Tree.sum_pathOp_adj_repOp Ko hK tree Js hne hc
  calc pinner (tree.pv Ko φ) (tree.rv Ko Js ψ)
      = ∑ π, star φ ⬝ᵥ (((tree.pathOp Ko π)ᴴ * tree.repOp Ko Js π) *ᵥ ψ) := by
        simp only [pinner, Tree.pv, Tree.rv]
        refine Finset.sum_congr rfl (fun π _ => ?_)
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = star φ ⬝ᵥ ((∑ π, (tree.pathOp Ko π)ᴴ * tree.repOp Ko Js π) *ᵥ ψ) := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
    _ = 0 := by rw [h, Matrix.zero_mulVec, dotProduct_zero]

/-- `⟨v_φ, T R^{[L]} ψ⟩ = 0` when `W† D` and `L` are centred and `L₁ = 0`. -/
theorem inner_pv_tOp_rv (Ko L : Fin 2 → CMatrix H) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1)
    (hBc : IsCentered Ko (JB Ko)) (hLc : IsCentered Ko L) (hL1 : L 1 = 0)
    (tree : Tree H O q B) (φ ψ : B → ℂ) :
    pinner (tree.pv Ko φ) (tree.tOp (tree.rv Ko [L] ψ)) = 0 := by
  rw [Tree.tOp_rv_single Ko L hL1 tree ψ, pinner_add_right, pinner_add_right, pinner_add_right,
    pinner_pv_rv_eq_zero Ko hK tree [L, JA Ko, JB Ko] (List.cons_ne_nil _ _) hBc,
    pinner_pv_rv_eq_zero Ko hK tree [JA Ko, L, JB Ko] (List.cons_ne_nil _ _) hBc,
    pinner_pv_rv_eq_zero Ko hK tree [JA Ko, JB Ko, L] (List.cons_ne_nil _ _) hLc,
    pinner_pv_rv_eq_zero Ko hK tree [JC L, JB Ko] (List.cons_ne_nil _ _) hBc]
  simp

theorem pnorm_tOp_pv_le (Ko : Fin 2 → CMatrix H) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1)
    (hA : IsCentered Ko (JA Ko) ∧ IsContr (JA Ko)) (hB : IsCentered Ko (JB Ko) ∧ IsContr (JB Ko))
    (tree : Tree H O q B) (ψ : B → ℂ) (hψ : vsq ψ = 1) :
    pnorm (tree.tOp (tree.pv Ko ψ)) ≤ q := by
  have h := Tree.repOp_bound Ko hK [JA Ko, JB Ko]
    (all2 (p := fun J => IsCentered Ko J ∧ IsContr J) hA hB) tree ψ
  have hlen : ([JA Ko, JB Ko] : List (Fin 2 → CMatrix H)).length = 2 := rfl
  rw [hlen, hψ, mul_one] at h
  rw [Tree.tOp_pv]
  exact pnorm_le_of_psq_le _ (Nat.cast_nonneg q) h

theorem pnorm_tAdj_pv_le (Ko : Fin 2 → CMatrix H) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1)
    (hA : IsCentered Ko (JA Ko) ∧ IsContr (JA Ko)) (hB : IsCentered Ko (JB Ko) ∧ IsContr (JB Ko))
    (tree : Tree H O q B) (ψ : B → ℂ) (hψ : vsq ψ = 1) :
    pnorm (tree.tAdj (tree.pv Ko ψ)) ≤ q := by
  have h := Tree.repOp_bound Ko hK [JB Ko, JA Ko]
    (all2 (p := fun J => IsCentered Ko J ∧ IsContr J) hB hA) tree ψ
  have hlen : ([JB Ko, JA Ko] : List (Fin 2 → CMatrix H)).length = 2 := rfl
  rw [hlen, hψ, mul_one] at h
  rw [Tree.tAdj_pv]
  exact pnorm_le_of_psq_le _ (Nat.cast_nonneg q) h

/-- `‖T R^{[L]} ψ‖ ≤ 4 q √q`: the three orders of distinct positions (`R3`), and `L` at the
earlier position of `T` (`R4`, `W L` need not be centred). -/
theorem pnorm_tOp_rv_le (Ko L : Fin 2 → CMatrix H) (hK : ∑ j, (Ko j)ᴴ * Ko j = 1)
    (hA : IsCentered Ko (JA Ko) ∧ IsContr (JA Ko)) (hB : IsCentered Ko (JB Ko) ∧ IsContr (JB Ko))
    (hL : IsCentered Ko L ∧ IsContr L) (hCL : IsContr (JC L)) (hL1 : L 1 = 0)
    (tree : Tree H O q B) (ψ : B → ℂ) (hψ : vsq ψ = 1) :
    pnorm (tree.tOp (tree.rv Ko [L] ψ)) ≤ 4 * (q : ℝ) * Real.sqrt q := by
  have cube : ∀ Js : List (Fin 2 → CMatrix H), Js.length = 3 →
      (∀ J ∈ Js, IsCentered Ko J ∧ IsContr J) → pnorm (tree.rv Ko Js ψ) ≤ q * Real.sqrt q := by
    intro Js hlen hJs
    have h := Tree.repOp_bound Ko hK Js hJs tree ψ
    rw [hlen, hψ, mul_one] at h
    exact pnorm_le_mul_sqrt _ q h
  have b1 := cube [L, JA Ko, JB Ko] rfl
    (all3 (p := fun J => IsCentered Ko J ∧ IsContr J) hL hA hB)
  have b2 := cube [JA Ko, L, JB Ko] rfl
    (all3 (p := fun J => IsCentered Ko J ∧ IsContr J) hA hL hB)
  have b3 := cube [JA Ko, JB Ko, L] rfl
    (all3 (p := fun J => IsCentered Ko J ∧ IsContr J) hA hB hL)
  have b4 : pnorm (tree.rv Ko [JC L, JB Ko] ψ) ≤ q * Real.sqrt q := by
    have h := Tree.repOp_pair_bound Ko hK (JC L) (JB Ko) hCL hB.1 hB.2 tree ψ
    rw [hψ, mul_one] at h
    exact pnorm_le_mul_sqrt _ q h
  rw [Tree.tOp_rv_single Ko L hL1 tree ψ]
  calc _ ≤ 4 * ((q : ℝ) * Real.sqrt q) := pnorm_add4_le _ _ _ _ b1 b2 b3 b4
    _ = 4 * (q : ℝ) * Real.sqrt q := by ring

end tree

end QCNormsAux

/-- `W D` and `W† D` are centred contractions for the oracle `D ⊗ 1_M`. -/
theorem base_J_facts (hd : 2 ≤ d) :
    IsCentered (liftK M (Kb d)) (JA (liftK M (Kb d))) ∧ IsContr (JA (liftK M (Kb d))) ∧
      IsCentered (liftK M (Kb d)) (JB (liftK M (Kb d))) ∧ IsContr (JB (liftK M (Kb d))) := by
  refine JA_JB_facts (liftK M (Kb d)) (liftK_complete M (Kb_complete hd)) ?_ ?_
  · rw [QCNormsAux.liftK_Kb_zero, QCNormsAux.liftK_Kb_one, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, K0_conjTranspose_mul_K1,
      Matrix.zero_kronecker]
  · rw [QCNormsAux.liftK_Kb_zero, QCNormsAux.liftK_Kb_one, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, K1_conjTranspose_mul_K0,
      Matrix.zero_kronecker]

/-- `L` is a centred contraction with `L₁ = 0` (`D† L = 0`), and `W L` is a contraction. -/
theorem Lf_facts :
    IsCentered (liftK M (Kb d)) (Lf M d) ∧ IsContr (Lf M d) ∧ IsContr (JC (Lf M d)) ∧
      Lf M d 1 = 0 := by
  refine ⟨?_, ?_, ?_, QCNormsAux.Lf_one⟩
  · unfold IsCentered
    rw [Fin.sum_univ_two, QCNormsAux.Lf_zero, QCNormsAux.Lf_one, Matrix.mul_zero, add_zero,
      QCNormsAux.liftK_Kb_zero, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, QCNormsAux.K0H_L0, Matrix.zero_kronecker]
  · intro ψ
    rw [Fin.sum_univ_two, QCNormsAux.Lf_zero, QCNormsAux.Lf_one, Matrix.zero_mulVec,
      QCNormsAux.vsq_zero, add_zero]
    exact QCNormsAux.vsq_L0kron_le ψ
  · intro ψ
    rw [Fin.sum_univ_two, QCNormsAux.JC_zero, QCNormsAux.JC_one, QCNormsAux.Lf_zero,
      Matrix.zero_mulVec, QCNormsAux.vsq_zero, zero_add]
    exact QCNormsAux.vsq_L0kron_le ψ

/-- "Now `⟨v₀|T|h⟩ = 0`." -/
theorem inner_v0_Th (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) :
    pinner (tree.pv (liftK M (Kb d)) (eb hd 0))
      (tree.tOp (tree.rv (liftK M (Kb d)) [Lf M d] (eb hd 1))) = 0 := by
  obtain ⟨-, -, hBc, -⟩ := base_J_facts (M := M) hd
  obtain ⟨hLc, -, -, hL1⟩ := Lf_facts (M := M) (d := d)
  exact QCNormsAux.inner_pv_tOp_rv _ _ (liftK_complete M (Kb_complete hd)) hBc hLc hL1 tree _ _

/-- "`‖T v₀‖ ≤ q`". -/
theorem pnorm_T_v0 (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) :
    pnorm (tree.tOp (tree.pv (liftK M (Kb d)) (eb hd 0))) ≤ q := by
  obtain ⟨hAc, hA, hBc, hB⟩ := base_J_facts (M := M) hd
  exact QCNormsAux.pnorm_tOp_pv_le _ (liftK_complete M (Kb_complete hd)) ⟨hAc, hA⟩ ⟨hBc, hB⟩
    tree _ (vsq_eb hd 0)

/-- "`‖T† v₀‖ ≤ q`". -/
theorem pnorm_Tadj_v0 (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) :
    pnorm (tree.tAdj (tree.pv (liftK M (Kb d)) (eb hd 0))) ≤ q := by
  obtain ⟨hAc, hA, hBc, hB⟩ := base_J_facts (M := M) hd
  exact QCNormsAux.pnorm_tAdj_pv_le _ (liftK_complete M (Kb_complete hd)) ⟨hAc, hA⟩ ⟨hBc, hB⟩
    tree _ (vsq_eb hd 0)

/-- "`‖T h‖ = O(q^{3/2})`": three orders of distinct positions cost `q^{3/2}` each, and `L` at the
earlier position of `T` costs `q · √q`. -/
theorem pnorm_T_h (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) :
    pnorm (tree.tOp (tree.rv (liftK M (Kb d)) [Lf M d] (eb hd 1))) ≤
      4 * (q : ℝ) * Real.sqrt q := by
  obtain ⟨hAc, hA, hBc, hB⟩ := base_J_facts (M := M) hd
  obtain ⟨hLc, hL, hCL, hL1⟩ := Lf_facts (M := M) (d := d)
  exact QCNormsAux.pnorm_tOp_rv_le _ _ (liftK_complete M (Kb_complete hd)) ⟨hAc, hA⟩ ⟨hBc, hB⟩
    ⟨hLc, hL⟩ hCL hL1 tree _ (vsq_eb hd 1)

end
end Indefinite
