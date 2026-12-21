import Indefinite.OTCrossOp

/-!
# Proposition 13 blueprint: one call seen from the list register

The list register holds `j : Fin r → Fin d`.  A call with addresses `c` (bra side) and `c'`
(ket side) acts on a list operator `Y` as
`(otListCross N c c' Y)_{j j'} = Σ_{y,y'} N(|y⟩⟨y'|)_{j_c, j'_{c'}} Y_{j[c↦y], j'[c'↦y']}`.
(This is what `CSWAP_s · (N ⊗ id) · CSWAP_s` does to the block `(α, α')` of the joint state,
with `c = α_s`, `c' = α'_s`; see `otCallMap_block`.)

* For `c = c'` it is `N` acting on list entry `c`; it is unital/trace preserving if `N` is.
* For `c ≠ c'` it maps `1` to `X_N` placed on the entries `c, c'` (`otEmbed2`), and
  `Tr(otListCross N c c' Y) = Tr(otEmbed2 X_N c c' · Y)`.
* For `N = Σ_k K_k · K_k†` it has the Kraus-like form `Σ_k L_{k,c} Y L_{k,c'}†`.

`otChainCross N l` composes the calls along a list of address pairs (head first), and
`otAddrState` is the reduced state of the address register after the `t` calls of one run.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite
namespace OrdTest

noncomputable section

/-- Operators on the list register `Fin r → Fin d`. -/
abbrev OTListM (d r : ℕ) := Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ

variable {d r : ℕ}

/-- One call, seen from the list register, with bra address `c` and ket address `c'`. -/
def otListCross (N : MatrixMap (Fin d) (Fin d)) (c c' : Fin r) : Module.End ℂ (OTListM d r) where
  toFun Y := fun j j' => ∑ y : Fin d, ∑ y' : Fin d,
    N (Matrix.single y y' 1) (j c) (j' c') * Y (Function.update j c y) (Function.update j' c' y')
  map_add' Y Y' := by
    ext j j'
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' z Y := by
    ext j j'
    simp [Finset.mul_sum, mul_left_comm]

/-- The calls along a list of address pairs, the head of the list first. -/
def otChainCross (N : MatrixMap (Fin d) (Fin d)) :
    List (Fin r × Fin r) → Module.End ℂ (OTListM d r)
  | [] => 1
  | cc :: l => otChainCross N l * otListCross N cc.1 cc.2

/-- `X₀` placed on the list entries `c, c'` (identity on the other entries). -/
def otEmbed2 (X0 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (c c' : Fin r) : OTListM d r :=
  fun k k' => if ∀ e, e ≠ c → e ≠ c' → k e = k' e then X0 (k c, k c') (k' c, k' c') else 0

/-- The Kraus operator `K_k` acting on list entry `c`. -/
def otKrausLift {κ : Type} (K : κ → Matrix (Fin d) (Fin d) ℂ) (k : κ) (c : Fin r) :
    OTListM d r :=
  fun j m => if ∀ e, e ≠ c → j e = m e then K k (j c) (m c) else 0

/-- The reduced state of the address register after one run of `t` calls with channel `N`:
`ρ(α, α') = (r^t d^r)⁻¹ Tr(otChainCross N [(α_s, α'_s)]_s 1)`.  (Initial state:
`|0⟩⟨0| ⊗ I/d^r ⊗ |+⟩⟨+|` with `|+⟩ = r^{-t/2} Σ_α |α⟩`.) -/
def otAddrState (d r t : ℕ) (N : MatrixMap (Fin d) (Fin d)) :
    Matrix (Fin t → Fin r) (Fin t → Fin r) ℂ :=
  fun α α' => ((r : ℂ) ^ t * (d : ℂ) ^ r)⁻¹ *
    trace (otChainCross N ((List.finRange t).map fun s => (α s, α' s)) (1 : OTListM d r))

/-! ### Private helpers -/

/-- Entries of one call. -/
private theorem otl_apply (N : MatrixMap (Fin d) (Fin d)) (c c' : Fin r) (Y : OTListM d r)
    (j j' : Fin r → Fin d) :
    otListCross N c c' Y j j' = ∑ y : Fin d, ∑ y' : Fin d,
      N (Matrix.single y y' 1) (j c) (j' c') *
        Y (Function.update j c y) (Function.update j' c' y') := rfl

/-- A double sum with a single nonzero term. -/
private theorem otl_sum_sum_ite (a b : Fin d) (F : Fin d → Fin d → ℂ) :
    ∑ y : Fin d, ∑ y' : Fin d, (if y = a ∧ y' = b then F y y' else 0) = F a b := by
  rw [Fintype.sum_eq_single a]
  · rw [Fintype.sum_eq_single b]
    · exact if_pos ⟨rfl, rfl⟩
    · intro y' hy'
      exact if_neg fun h => hy' h.2
  · intro y hy
    exact Finset.sum_eq_zero fun y' _ => if_neg fun h => hy h.1

/-- `Σ_y |y⟩⟨y| = 1`. -/
private theorem otl_sum_single_diag : ∑ y : Fin d, Matrix.single y y (1 : ℂ) = 1 := by
  ext a b
  rw [Matrix.sum_apply, Fintype.sum_eq_single a]
  · rw [Matrix.single_apply, Matrix.one_apply]
    exact if_congr (and_iff_right rfl) rfl rfl
  · intro y hy
    rw [Matrix.single_apply, if_neg fun h => hy h.1]

/-- The identity channel gives the identity call. -/
private theorem otl_id_sum (Y : OTListM d r) (c c' : Fin r) (j j' : Fin r → Fin d) :
    ∑ y : Fin d, ∑ y' : Fin d, Matrix.single y y' (1 : ℂ) (j c) (j' c') *
      Y (Function.update j c y) (Function.update j' c' y') = Y j j' := by
  simp only [Matrix.single_apply, ite_mul, one_mul, zero_mul]
  rw [otl_sum_sum_ite, Function.update_eq_self, Function.update_eq_self]

/-- `(A |a⟩⟨b| B)_{xy} = A_{xa} B_{by}`. -/
private theorem otl_mul_single_mul_apply (A B : Matrix (Fin d) (Fin d) ℂ) (a b x y : Fin d) :
    (A * Matrix.single a b (1 : ℂ) * B) x y = A x a * B b y := by
  have h1 : ∀ k, (A * Matrix.single a b (1 : ℂ)) x k = if b = k then A x a else 0 := by
    intro k
    by_cases hk : b = k
    · subst hk
      rw [Matrix.mul_single_apply_same, mul_one, if_pos rfl]
    · rw [Matrix.mul_single_apply_of_ne (hbj := Ne.symm hk), if_neg hk]
  rw [Matrix.mul_apply]
  simp only [h1, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Two updates at the same entry agree iff the values and the other entries agree. -/
private theorem otl_update_eq_update_same (c : Fin r) (j j' : Fin r → Fin d) (y y' : Fin d) :
    Function.update j c y = Function.update j' c y' ↔ y = y' ∧ ∀ e, e ≠ c → j e = j' e := by
  constructor
  · intro h
    refine ⟨?_, fun e he => ?_⟩
    · have h1 := congr_fun h c
      rwa [Function.update_self, Function.update_self] at h1
    · have h1 := congr_fun h e
      rwa [Function.update_of_ne he, Function.update_of_ne he] at h1
  · rintro ⟨rfl, h⟩
    funext e
    by_cases he : e = c
    · rw [he, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne he, Function.update_of_ne he, h e he]

/-- Two updates at different entries `c ≠ c'` agree iff the values are crossed and the other
entries agree. -/
private theorem otl_update_eq_update_ne {c c' : Fin r} (hcc : c ≠ c') (j j' : Fin r → Fin d)
    (y y' : Fin d) :
    Function.update j c y = Function.update j' c' y' ↔
      (y = j' c ∧ y' = j c') ∧ ∀ e, e ≠ c → e ≠ c' → j e = j' e := by
  constructor
  · intro h
    have h1 := congr_fun h c
    have h2 := congr_fun h c'
    rw [Function.update_self, Function.update_of_ne hcc] at h1
    rw [Function.update_of_ne (Ne.symm hcc), Function.update_self] at h2
    refine ⟨⟨h1, h2.symm⟩, fun e he he' => ?_⟩
    have h3 := congr_fun h e
    rwa [Function.update_of_ne he, Function.update_of_ne he'] at h3
  · rintro ⟨⟨rfl, rfl⟩, h⟩
    funext e
    by_cases he : e = c
    · rw [he, Function.update_self, Function.update_of_ne hcc]
    · by_cases he' : e = c'
      · rw [he', Function.update_of_ne (Ne.symm hcc), Function.update_self]
      · rw [Function.update_of_ne he, Function.update_of_ne he', h e he he']

/-- A list obtained from `m` by changing the entries `c ≠ c'`. -/
private theorem otl_upd2_eq_iff {c c' : Fin r} (hcc : c ≠ c') (m k : Fin r → Fin d)
    (a b : Fin d) :
    Function.update (Function.update m c a) c' b = k ↔
      (a = k c ∧ b = k c') ∧ ∀ e, e ≠ c → e ≠ c' → k e = m e := by
  constructor
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun e he he' => ?_⟩
    · rw [Function.update_of_ne hcc, Function.update_self]
    · rw [Function.update_self]
    · rw [Function.update_of_ne he', Function.update_of_ne he]
  · rintro ⟨⟨rfl, rfl⟩, h⟩
    funext e
    by_cases he' : e = c'
    · rw [he', Function.update_self]
    · rw [Function.update_of_ne he']
      by_cases he : e = c
      · rw [he, Function.update_self]
      · rw [Function.update_of_ne he, h e he he']

/-- Summing over the lists that agree with `j` outside the entry `c`. -/
private theorem otl_sum_upd1 (c : Fin r) (j : Fin r → Fin d) (g : (Fin r → Fin d) → ℂ) :
    ∑ m : Fin r → Fin d, (if ∀ e, e ≠ c → j e = m e then g m else 0) =
      ∑ a : Fin d, g (Function.update j c a) := by
  have hm : ∀ m : Fin r → Fin d, (if ∀ e, e ≠ c → j e = m e then g m else 0) =
      ∑ a : Fin d, if Function.update j c a = m then g m else 0 := by
    intro m
    by_cases hP : ∀ e, e ≠ c → j e = m e
    · rw [if_pos hP]
      have hiff : ∀ a : Fin d, Function.update j c a = m ↔ a = m c := by
        intro a
        rw [Function.update_eq_iff]
        exact and_iff_left hP
      simp only [hiff]
      rw [Finset.sum_ite_eq']
      exact (if_pos (Finset.mem_univ _)).symm
    · rw [if_neg hP]
      refine (Finset.sum_eq_zero fun a _ => if_neg ?_).symm
      intro h
      exact hP (Function.update_eq_iff.1 h).2
  rw [Finset.sum_congr rfl fun m _ => hm m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]
  exact if_pos (Finset.mem_univ _)

/-- Summing over the lists that agree with `m` outside the entries `c ≠ c'`. -/
private theorem otl_sum_embed2 {c c' : Fin r} (hcc : c ≠ c') (m : Fin r → Fin d)
    (f : (Fin r → Fin d) → ℂ) :
    ∑ k : Fin r → Fin d, (if ∀ e, e ≠ c → e ≠ c' → k e = m e then f k else 0) =
      ∑ a : Fin d, ∑ b : Fin d, f (Function.update (Function.update m c a) c' b) := by
  have hk : ∀ k : Fin r → Fin d,
      (if ∀ e, e ≠ c → e ≠ c' → k e = m e then f k else 0) =
        ∑ a : Fin d, ∑ b : Fin d,
          if Function.update (Function.update m c a) c' b = k then f k else 0 := by
    intro k
    by_cases hP : ∀ e, e ≠ c → e ≠ c' → k e = m e
    · rw [if_pos hP]
      have hiff : ∀ a b : Fin d,
          Function.update (Function.update m c a) c' b = k ↔ (a = k c ∧ b = k c') := by
        intro a b
        rw [otl_upd2_eq_iff hcc]
        exact and_iff_left hP
      simp only [hiff]
      exact (otl_sum_sum_ite (k c) (k c') fun _ _ => f k).symm
    · rw [if_neg hP]
      refine (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => if_neg ?_).symm
      intro h
      exact hP ((otl_upd2_eq_iff hcc m k a b).1 h).2
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_eq]
  exact if_pos (Finset.mem_univ _)

/-- Reindexing `(j, y) ↦ (j[c ↦ y], j_c)` (a bijection of `(Fin r → Fin d) × Fin d`). -/
private theorem otl_sum_swap (c : Fin r) (F : (Fin r → Fin d) → Fin d → ℂ) :
    ∑ j : Fin r → Fin d, ∑ y : Fin d, F (Function.update j c y) (j c) =
      ∑ k : Fin r → Fin d, ∑ a : Fin d, F k a := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun p => (Function.update p.1 c p.2, p.1 c)
      invFun := fun p => (Function.update p.1 c p.2, p.1 c)
      left_inv := fun p => by simp
      right_inv := fun p => by simp } _ _ fun p => rfl

/-- Reordering a triple sum. -/
private theorem otl_sum_rot {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ g, f a b g = ∑ g, ∑ b, ∑ a, f a b g := by
  calc ∑ a, ∑ b, ∑ g, f a b g = ∑ a, ∑ g, ∑ b, f a b g :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ g, ∑ a, ∑ b, f a b g := Finset.sum_comm
    _ = ∑ g, ∑ b, ∑ a, f a b g := Finset.sum_congr rfl fun g _ => Finset.sum_comm

/-- The call map is affine in the channel: `id` gives the identity for every `c, c'`. -/
theorem otListCross_comb (p : ℝ) (C : MatrixMap (Fin d) (Fin d)) (c c' : Fin r)
    (Y : OTListM d r) :
    otListCross ((1 - p) • LinearMap.id + p • C) c c' Y =
      (1 - p) • Y + p • otListCross C c c' Y := by
  ext j j'
  rw [otl_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, otl_apply]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, Matrix.add_apply,
    Matrix.smul_apply, add_mul, Finset.sum_add_distrib, smul_mul_assoc, ← Finset.smul_sum]
  rw [otl_id_sum]

/-- Diagonal calls of a unital channel fix `1`. -/
theorem otListCross_diag_one (N : MatrixMap (Fin d) (Fin d)) (hN : N 1 = 1) (c : Fin r) :
    otListCross N c c (1 : OTListM d r) = 1 := by
  ext j j'
  rw [otl_apply]
  by_cases hP : ∀ e, e ≠ c → j e = j' e
  · have hiff : ∀ y y' : Fin d, Function.update j c y = Function.update j' c y' ↔ y = y' :=
      fun y y' => (otl_update_eq_update_same c j j' y y').trans (and_iff_left hP)
    have hsum : ∑ y : Fin d, N (Matrix.single y y 1) (j c) (j' c) = N 1 (j c) (j' c) := by
      rw [← otl_sum_single_diag, map_sum, Matrix.sum_apply]
    have hiff2 : j c = j' c ↔ j = j' := by
      constructor
      · intro h
        funext e
        by_cases he : e = c
        · rw [he]
          exact h
        · exact hP e he
      · intro h
        rw [h]
    simp only [Matrix.one_apply, hiff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [hsum, hN, Matrix.one_apply]
    exact if_congr hiff2 rfl rfl
  · rw [Matrix.one_apply_ne (fun h : j = j' => hP fun e _ => congr_fun h e)]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun y' _ => ?_
    rw [Matrix.one_apply_ne (fun h => hP ((otl_update_eq_update_same c j j' y y').1 h).2),
      mul_zero]

/-- Diagonal calls of a trace-preserving channel preserve the trace. -/
theorem otListCross_diag_trace (N : MatrixMap (Fin d) (Fin d))
    (hN : MatrixMap.IsTracePreserving N) (c : Fin r) (Y : OTListM d r) :
    trace (otListCross N c c Y) = trace Y := by
  have htr : ∀ a b : Fin d, ∑ x : Fin d, N (Matrix.single a b 1) x x =
      if a = b then 1 else 0 := by
    intro a b
    have h := hN (Matrix.single a b (1 : ℂ))
    change ∑ x : Fin d, N (Matrix.single a b 1) x x = Matrix.trace (Matrix.single a b (1 : ℂ))
      at h
    rw [h]
    split_ifs with hab
    · rw [hab, Matrix.trace_single_eq_same]
    · exact Matrix.trace_single_eq_of_ne _ _ _ hab
  calc trace (otListCross N c c Y) = ∑ j : Fin r → Fin d, ∑ y : Fin d, ∑ y' : Fin d,
        N (Matrix.single y y' 1) (j c) (j c) *
          Y (Function.update j c y) (Function.update j c y') := rfl
    _ = ∑ k : Fin r → Fin d, ∑ a : Fin d, ∑ y' : Fin d,
          N (Matrix.single (k c) y' 1) a a * Y k (Function.update k c y') := by
        have h2 := otl_sum_swap c (fun (k : Fin r → Fin d) (a : Fin d) => ∑ y' : Fin d,
          N (Matrix.single (k c) y' 1) a a * Y k (Function.update k c y'))
        simpa only [Function.update_self, Function.update_idem] using h2
    _ = ∑ k : Fin r → Fin d, Y k k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, htr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, if_true, Function.update_eq_self]
    _ = trace Y := rfl

/-- Off-diagonal calls map `1` to `X_N` on the entries `c, c'`. -/
theorem otListCross_offdiag_one (N : MatrixMap (Fin d) (Fin d)) {c c' : Fin r} (hcc : c ≠ c') :
    otListCross N c c' (1 : OTListM d r) = otEmbed2 (otCross N) c c' := by
  ext j j'
  rw [otl_apply]
  show _ = if (∀ e, e ≠ c → e ≠ c' → j e = j' e) then
    N (Matrix.single (j' c) (j c') 1) (j c) (j' c') else 0
  by_cases hP : ∀ e, e ≠ c → e ≠ c' → j e = j' e
  · rw [if_pos hP]
    have hiff : ∀ y y' : Fin d, Function.update j c y = Function.update j' c' y' ↔
        (y = j' c ∧ y' = j c') := fun y y' =>
      (otl_update_eq_update_ne hcc j j' y y').trans (and_iff_left hP)
    simp only [Matrix.one_apply, hiff, mul_ite, mul_one, mul_zero]
    exact otl_sum_sum_ite (j' c) (j c') fun y y' => N (Matrix.single y y' 1) (j c) (j' c')
  · rw [if_neg hP]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun y' _ => ?_
    rw [Matrix.one_apply, if_neg fun h => hP ((otl_update_eq_update_ne hcc j j' y y').1 h).2,
      mul_zero]

/-- Off-diagonal calls: `Tr(otListCross N c c' Y) = Tr(otEmbed2 X_N c c' · Y)`. -/
theorem otListCross_offdiag_trace (N : MatrixMap (Fin d) (Fin d)) {c c' : Fin r}
    (hcc : c ≠ c') (Y : OTListM d r) :
    trace (otListCross N c c' Y) = trace (otEmbed2 (otCross N) c c' * Y) := by
  calc trace (otListCross N c c' Y) = ∑ j : Fin r → Fin d, ∑ y : Fin d, ∑ y' : Fin d,
        N (Matrix.single y y' 1) (j c) (j c') *
          Y (Function.update j c y) (Function.update j c' y') := rfl
    _ = ∑ m : Fin r → Fin d, ∑ a : Fin d, ∑ b : Fin d,
          N (Matrix.single (m c) b 1) a (m c') *
            Y m (Function.update (Function.update m c a) c' b) := by
        have h2 := otl_sum_swap c (fun (m : Fin r → Fin d) (a : Fin d) => ∑ b : Fin d,
          N (Matrix.single (m c) b 1) a (m c') *
            Y m (Function.update (Function.update m c a) c' b))
        simpa only [Function.update_self, Function.update_of_ne (Ne.symm hcc),
          Function.update_idem, Function.update_eq_self] using h2
    _ = ∑ m : Fin r → Fin d, ∑ k : Fin r → Fin d,
          (if ∀ e, e ≠ c → e ≠ c' → k e = m e then
            N (Matrix.single (m c) (k c') 1) (k c) (m c') * Y m k else 0) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [otl_sum_embed2 hcc m]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Function.update_self, Function.update_of_ne hcc, Function.update_self]
    _ = trace (otEmbed2 (otCross N) c c' * Y) := by
        rw [Finset.sum_comm]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
        show _ = (if ∀ e, e ≠ c → e ≠ c' → k e = m e then
            N (Matrix.single (m c) (k c') 1) (k c) (m c') else 0) * Y m k
        rw [ite_mul, zero_mul]

/-- Kraus form: `otListCross (Σ_k K_k · K_k†) c c' Y = Σ_k L_{k,c} Y L_{k,c'}†`. -/
theorem otListCross_ofKraus {κ : Type} [Fintype κ] (K : κ → Matrix (Fin d) (Fin d) ℂ)
    (c c' : Fin r) (Y : OTListM d r) :
    otListCross (MatrixMap.ofKraus K) c c' Y =
      ∑ k, otKrausLift K k c * Y * (otKrausLift K k c')ᴴ := by
  ext j j'
  have hK : ∀ y y' : Fin d, MatrixMap.ofKraus K (Matrix.single y y' 1) (j c) (j' c') =
      ∑ k, K k (j c) y * star (K k (j' c') y') := by
    intro y y'
    show (∑ k, K k * Matrix.single y y' (1 : ℂ) * (K k)ᴴ : Matrix (Fin d) (Fin d) ℂ)
      (j c) (j' c') = _
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [otl_mul_single_mul_apply, Matrix.conjTranspose_apply]
  have hL : ∀ (k : κ) (m' : Fin r → Fin d), (otKrausLift K k c * Y) j m' =
      ∑ y, K k (j c) y * Y (Function.update j c y) m' := by
    intro k m'
    rw [Matrix.mul_apply]
    have h1 : ∀ m, otKrausLift K k c j m * Y m m' =
        if ∀ e, e ≠ c → j e = m e then K k (j c) (m c) * Y m m' else 0 := by
      intro m
      show (if ∀ e, e ≠ c → j e = m e then K k (j c) (m c) else 0) * Y m m' = _
      rw [ite_mul, zero_mul]
    rw [Finset.sum_congr rfl fun m _ => h1 m, otl_sum_upd1]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Function.update_self]
  have hR : ∀ k : κ, (otKrausLift K k c * Y * (otKrausLift K k c')ᴴ) j j' =
      ∑ y', ∑ y, K k (j c) y * Y (Function.update j c y) (Function.update j' c' y') *
        star (K k (j' c') y') := by
    intro k
    rw [Matrix.mul_apply]
    have h1 : ∀ m', (otKrausLift K k c * Y) j m' * (otKrausLift K k c')ᴴ m' j' =
        if ∀ e, e ≠ c' → j' e = m' e then
          (∑ y, K k (j c) y * Y (Function.update j c y) m') * star (K k (j' c') (m' c'))
        else 0 := by
      intro m'
      rw [hL, Matrix.conjTranspose_apply]
      show _ * star (if ∀ e, e ≠ c' → j' e = m' e then K k (j' c') (m' c') else 0) = _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun m' _ => h1 m', otl_sum_upd1]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Function.update_self, Finset.sum_mul]
  rw [otl_apply, Matrix.sum_apply]
  simp only [hK, hR, Finset.sum_mul]
  rw [otl_sum_rot]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y' _ =>
    Finset.sum_congr rfl fun y _ => ?_
  exact mul_right_comm _ _ _

/-- Calls along a list of diagonal address pairs preserve the trace. -/
private theorem otl_chain_trace_diag (N : MatrixMap (Fin d) (Fin d))
    (hN : MatrixMap.IsTracePreserving N) (l : List (Fin r × Fin r)) :
    (∀ cc ∈ l, cc.1 = cc.2) → ∀ Y : OTListM d r, trace (otChainCross N l Y) = trace Y := by
  induction l with
  | nil =>
    intro _ Y
    rfl
  | cons cc l ih =>
    intro hl Y
    have hcc : cc.1 = cc.2 := hl cc (by simp)
    have hl' : ∀ cc' ∈ l, cc'.1 = cc'.2 := fun cc' h => hl cc' (by simp [h])
    show trace (otChainCross N l (otListCross N cc.1 cc.2 Y)) = trace Y
    rw [ih hl', ← hcc, otListCross_diag_trace N hN]

/-- For a trace-preserving channel the address state has trace `1` (its diagonal blocks only
involve diagonal calls). -/
theorem otAddrState_trace (N : MatrixMap (Fin d) (Fin d)) (hN : MatrixMap.IsTracePreserving N)
    (hd : 0 < d) (hr : 0 < r) (t : ℕ) : trace (otAddrState d r t N) = 1 := by
  have hdiag : ∀ α : Fin t → Fin r, otAddrState d r t N α α =
      ((r : ℂ) ^ t * (d : ℂ) ^ r)⁻¹ * (d : ℂ) ^ r := by
    intro α
    have hl : ∀ cc ∈ (List.finRange t).map (fun s => (α s, α s)), cc.1 = cc.2 := by
      intro cc hcc
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 hcc
      rfl
    show ((r : ℂ) ^ t * (d : ℂ) ^ r)⁻¹ *
        trace (otChainCross N ((List.finRange t).map fun s => (α s, α s)) (1 : OTListM d r)) = _
    rw [otl_chain_trace_diag N hN _ hl 1, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_pow]
  have hr' : ((r : ℂ) ^ t) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hr.ne')
  have hd' : ((d : ℂ) ^ r) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hd.ne')
  show ∑ α : Fin t → Fin r, otAddrState d r t N α α = 1
  rw [Finset.sum_congr rfl fun α _ => hdiag α, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_inv,
    ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hr', one_mul, inv_mul_cancel₀ hd']

end

end OrdTest
end Indefinite
