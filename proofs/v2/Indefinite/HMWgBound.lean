import Indefinite.HMBasic

/-!
# Lemma 7 blueprint, Haar engine 3: the Weingarten function and its `ℓ¹` bounds

Appendix H (`sec:errproof`): the squared norm of an evaluation is a sum over row and column
matchings `π, σ ∈ S_N` weighted by `Wg(π⁻¹σ)`, the convolution inverse of
`G(ρ) = d^{#cycles(ρ)}`.  With `g = G/d^N`,
`‖g − δ_e‖_{ℓ¹} = Π_{a<N}(1 + a/d) − 1 = O(N²/d)` and, by the Neumann series,
`‖d^N Wg − δ_e‖_{ℓ¹} = O(N²/d)`.  The mass of `g` on permutations moving a given point is
`(N−1) d⁻¹ Π_{a≤N-2}(1+a/d) = O(N/d)`, and the same holds for `d^N Wg` up to the factor
`Σ_ℓ ℓ ‖g−δ_e‖^{ℓ−1} = O(1)`.

We use `G(ρ) = #{a : Fin N → Fin d | a ∘ ρ = a}` (`= d^{#cycles(ρ)}`), the Gram matrix
`G(σ⁻¹ τ)` of the permutation operators, and define `Wg` through its matrix inverse.  All bounds
are stated with explicit constants under `4 N² ≤ d`.
-/

open Matrix

namespace Indefinite.HM

noncomputable section

/-- `#{a : Fin N → Fin d | a ∘ ρ = a}`, which equals `d^{#cycles(ρ)}`. -/
def fixCount (d N : ℕ) (ρ : Equiv.Perm (Fin N)) : ℕ :=
  (Finset.univ.filter (fun a : Fin N → Fin d => a ∘ ρ = a)).card

/-- The Gram matrix `Tr(P_σ† P_τ) = G(σ⁻¹ τ)` of the permutation operators. -/
def gramMat (d N : ℕ) : Matrix (Equiv.Perm (Fin N)) (Equiv.Perm (Fin N)) ℝ :=
  fun σ τ => (fixCount d N (σ⁻¹ * τ) : ℝ)

/-- The inverse Gram matrix. -/
def wgMat (d N : ℕ) : Matrix (Equiv.Perm (Fin N)) (Equiv.Perm (Fin N)) ℝ := (gramMat d N)⁻¹

/-- The Weingarten function `Wg(ρ)`. -/
def wg (d N : ℕ) (ρ : Equiv.Perm (Fin N)) : ℝ := wgMat d N 1 ρ

/-! ### Counting the colourings fixed by a permutation

`fixCount` is computed through the decomposition `Perm (Fin (n+1)) ≃ Fin (n+1) × Perm (Fin n)`
(`Equiv.Perm.decomposeFin`): the point `0` either is a new fixed point (factor `d`) or is
inserted into a cycle of the remaining permutation (factor `1`).  Hence
`Σ_ρ fixCount(ρ) = d (d+1) ⋯ (d+N−1)` and
`Σ_{ρ 0 ≠ 0} fixCount(ρ) = (N−1) Σ_{ρ ∈ S_{N−1}} fixCount(ρ)`. -/

private theorem wgb_perm_zero (ρ : Equiv.Perm (Fin 0)) : ρ = 1 :=
  Equiv.ext fun x => x.elim0

private theorem wgb_fixCount_one (d N : ℕ) : fixCount d N 1 = d ^ N := by
  unfold fixCount
  have h : Finset.univ.filter (fun a : Fin N → Fin d => a ∘ ⇑(1 : Equiv.Perm (Fin N)) = a) =
      Finset.univ :=
    Finset.filter_true_of_mem (fun a _ => by simp)
  rw [h]
  simp

private theorem wgb_fixCount_conj (d N : ℕ) (π ρ : Equiv.Perm (Fin N)) :
    fixCount d N (π * ρ * π⁻¹) = fixCount d N ρ := by
  unfold fixCount
  refine Finset.card_nbij' (fun a => a ∘ ⇑π) (fun b => b ∘ ⇑π⁻¹) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    funext x
    have hx := congrFun ha (π x)
    simpa [Equiv.Perm.mul_apply] using hx
  · intro b hb
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    funext x
    have hx := congrFun hb (π⁻¹ x)
    simpa [Equiv.Perm.mul_apply] using hx
  · intro a _
    funext x
    simp
  · intro b _
    funext x
    simp

private theorem wgb_fixCount_decomp_zero (d n : ℕ) (e : Equiv.Perm (Fin n)) :
    fixCount d (n + 1) (Equiv.Perm.decomposeFin.symm (0, e)) = d * fixCount d n e := by
  have h0 : Equiv.Perm.decomposeFin.symm ((0 : Fin (n + 1)), e) 0 = 0 := by simp
  have hs : ∀ x : Fin n, Equiv.Perm.decomposeFin.symm ((0 : Fin (n + 1)), e) x.succ =
      (e x).succ := by
    intro x
    simp
  unfold fixCount
  have hc : ((Finset.univ : Finset (Fin d)) ×ˢ
      (Finset.univ.filter (fun a' : Fin n → Fin d => a' ∘ ⇑e = a'))).card =
      d * (Finset.univ.filter (fun a' : Fin n → Fin d => a' ∘ ⇑e = a')).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [← hc]
  refine Finset.card_nbij' (fun a => (a 0, Fin.tail a))
    (fun q => (Fin.cons q.1 q.2 : Fin (n + 1) → Fin d)) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product] at ha ⊢
    funext x
    have hx := congrFun ha x.succ
    simp only [Function.comp_apply, hs] at hx
    exact hx
  · rintro ⟨c, a'⟩ ha'
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product] at ha' ⊢
    funext i
    refine Fin.cases ?_ (fun x => ?_) i
    · simp [h0]
    · have hx := congrFun ha' x
      simp only [Function.comp_apply] at hx ⊢
      rw [hs, Fin.cons_succ, Fin.cons_succ]
      exact hx
  · intro a _
    simp
  · rintro ⟨c, a'⟩ _
    simp

private theorem wgb_fixCount_decomp_succ (d n : ℕ) (k : Fin n) (e : Equiv.Perm (Fin n)) :
    fixCount d (n + 1) (Equiv.Perm.decomposeFin.symm (k.succ, e)) = fixCount d n e := by
  have h0 : Equiv.Perm.decomposeFin.symm (k.succ, e) 0 = k.succ := by simp
  have hs : ∀ x : Fin n, Equiv.Perm.decomposeFin.symm (k.succ, e) x.succ =
      if e x = k then 0 else (e x).succ := by
    intro x
    rw [Equiv.Perm.decomposeFin_symm_apply_succ]
    split_ifs with h
    · rw [h, Equiv.swap_apply_right]
    · exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (fun h' => h (Fin.succ_injective _ h'))
  unfold fixCount
  refine Finset.card_nbij' (fun a => Fin.tail a)
    (fun a' => (Fin.cons (a' k) a' : Fin (n + 1) → Fin d)) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have hk : a k.succ = a 0 := by
      have h := congrFun ha 0
      simp only [Function.comp_apply, h0] at h
      exact h
    funext x
    have hx := congrFun ha x.succ
    simp only [Function.comp_apply, hs] at hx
    show a (e x).succ = a x.succ
    split_ifs at hx with hex
    · rw [hex, hk]
      exact hx
    · exact hx
  · intro a' ha'
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha' ⊢
    funext i
    refine Fin.cases ?_ (fun x => ?_) i
    · simp [h0]
    · have hx := congrFun ha' x
      simp only [Function.comp_apply] at hx ⊢
      rw [hs]
      split_ifs with hex
      · rw [Fin.cons_zero, Fin.cons_succ, ← hx, hex]
      · rw [Fin.cons_succ, Fin.cons_succ]
        exact hx
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hk : Fin.tail a k = a 0 := by
      have h := congrFun ha 0
      simp only [Function.comp_apply, h0] at h
      exact h
    show (Fin.cons (Fin.tail a k) (Fin.tail a) : Fin (n + 1) → Fin d) = a
    rw [hk, Fin.cons_self_tail]
  · intro a' _
    simp

private theorem wgb_sum_perm_succ {β : Type*} [AddCommMonoid β] (n : ℕ)
    (f : Equiv.Perm (Fin (n + 1)) → β) :
    ∑ ρ, f ρ = ∑ p : Fin (n + 1), ∑ e : Equiv.Perm (Fin n),
      f (Equiv.Perm.decomposeFin.symm (p, e)) := by
  have h := Fintype.sum_equiv Equiv.Perm.decomposeFin f
    (fun q => f (Equiv.Perm.decomposeFin.symm q)) (fun ρ => by simp)
  rw [h, Fintype.sum_prod_type]

private theorem wgb_sumFix_succ (d n : ℕ) :
    ∑ ρ : Equiv.Perm (Fin (n + 1)), fixCount d (n + 1) ρ =
      (d + n) * ∑ e : Equiv.Perm (Fin n), fixCount d n e := by
  rw [wgb_sum_perm_succ, Fin.sum_univ_succ]
  simp only [wgb_fixCount_decomp_zero, wgb_fixCount_decomp_succ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
  ring

private theorem wgb_sumFix_zero (d : ℕ) : ∑ ρ : Equiv.Perm (Fin 0), fixCount d 0 ρ = 1 := by
  rw [Fintype.sum_eq_single 1 (fun ρ h => absurd (wgb_perm_zero ρ) h), wgb_fixCount_one,
    pow_zero]

/-- `d · Σ_ρ fixCount(ρ) ≤ d^N (d + N²)` once `N² ≤ d`. -/
private theorem wgb_sumFix_bound (d : ℕ) : ∀ N : ℕ, N ^ 2 ≤ d →
    d * ∑ ρ : Equiv.Perm (Fin N), fixCount d N ρ ≤ d ^ N * (d + N ^ 2) := by
  intro N
  induction N with
  | zero =>
    intro _
    rw [wgb_sumFix_zero]
    simp
  | succ n ih =>
    intro h
    have hn : n ^ 2 ≤ d := le_trans (Nat.pow_le_pow_left (Nat.le_succ n) 2) h
    have ih' := ih hn
    rw [wgb_sumFix_succ]
    have key : (d + n) * (d + n ^ 2) ≤ d * (d + (n + 1) ^ 2) := by
      nlinarith [Nat.mul_le_mul_left n hn]
    calc d * ((d + n) * ∑ e : Equiv.Perm (Fin n), fixCount d n e)
        = (d + n) * (d * ∑ e : Equiv.Perm (Fin n), fixCount d n e) := by ring
      _ ≤ (d + n) * (d ^ n * (d + n ^ 2)) := Nat.mul_le_mul_left _ ih'
      _ = d ^ n * ((d + n) * (d + n ^ 2)) := by ring
      _ ≤ d ^ n * (d * (d + (n + 1) ^ 2)) := Nat.mul_le_mul_left _ key
      _ = d ^ (n + 1) * (d + (n + 1) ^ 2) := by ring

/-- `Σ_{ρ 0 ≠ 0} fixCount(ρ) = n · Σ_{e ∈ S_n} fixCount(e)` on `Fin (n+1)`. -/
private theorem wgb_moveSum_zero (d n : ℕ) :
    ∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin (n + 1)) => ρ 0 ≠ 0),
      fixCount d (n + 1) ρ = n * ∑ e : Equiv.Perm (Fin n), fixCount d n e := by
  rw [Finset.sum_filter, wgb_sum_perm_succ, Fin.sum_univ_succ]
  simp [wgb_fixCount_decomp_succ, Fin.succ_ne_zero]

/-- Conjugating by the swap of `0` and `p` moves the point `p` to `0`. -/
private theorem wgb_moveSum_eq (d n : ℕ) (p : Fin (n + 1)) :
    ∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin (n + 1)) => ρ p ≠ p),
      fixCount d (n + 1) ρ =
    ∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin (n + 1)) => ρ 0 ≠ 0),
      fixCount d (n + 1) ρ := by
  let c : Equiv.Perm (Fin (n + 1)) ≃ Equiv.Perm (Fin (n + 1)) :=
    { toFun := fun x => Equiv.swap 0 p * x * (Equiv.swap 0 p)⁻¹
      invFun := fun x => (Equiv.swap 0 p)⁻¹ * x * Equiv.swap 0 p
      left_inv := fun x => by group
      right_inv := fun x => by group }
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv c _ _ (fun ρ => ?_)
  show (if ρ p ≠ p then fixCount d (n + 1) ρ else 0) =
    (if (Equiv.swap 0 p * ρ * (Equiv.swap 0 p)⁻¹) 0 ≠ 0 then
      fixCount d (n + 1) (Equiv.swap 0 p * ρ * (Equiv.swap 0 p)⁻¹) else 0)
  rw [wgb_fixCount_conj]
  have hiff : (Equiv.swap 0 p * ρ * (Equiv.swap 0 p)⁻¹) 0 = 0 ↔ ρ p = p := by
    simp only [Equiv.Perm.mul_apply, Equiv.swap_inv, Equiv.swap_apply_left,
      Equiv.swap_apply_eq_iff]
  by_cases h : ρ p = p
  · rw [if_neg (not_not.2 h), if_neg (not_not.2 (hiff.2 h))]
  · rw [if_pos h, if_pos (fun h' => h (hiff.1 h'))]

private theorem wgb_dpow_pos {d N : ℕ} (hN : 4 * N ^ 2 ≤ d) : (0 : ℝ) < (d : ℝ) ^ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp
  · have hd : 0 < d := lt_of_lt_of_le (Nat.mul_pos (by norm_num) (pow_pos hNpos 2)) hN
    exact pow_pos (by exact_mod_cast hd) N

private theorem wgb_eps_half {d N : ℕ} (hN : 4 * N ^ 2 ≤ d) :
    2 * (N : ℝ) ^ 2 / d ≤ 1 / 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · norm_num
  · rw [div_le_iff₀ (by exact_mod_cast hd)]
    have h4 : (4 : ℝ) * (N : ℝ) ^ 2 ≤ d := by exact_mod_cast hN
    linarith

/-- `Σ_{ρ ≠ e} d^{#cycles(ρ) − N} ≤ 2N²/d`. -/
theorem gram_offdiag_le {d N : ℕ} (hN : 4 * N ^ 2 ≤ d) :
    ∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin N) => ρ ≠ 1),
      (fixCount d N ρ : ℝ) / (d : ℝ) ^ N ≤ 2 * (N : ℝ) ^ 2 / d := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · rw [Finset.sum_eq_zero (fun ρ hρ => absurd (wgb_perm_zero ρ) (Finset.mem_filter.1 hρ).2)]
    simp
  · have hd : 0 < d := lt_of_lt_of_le (Nat.mul_pos (by norm_num) (pow_pos hNpos 2)) hN
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hB := wgb_sumFix_bound d N (by nlinarith)
    have hB' : (d : ℝ) * ∑ ρ : Equiv.Perm (Fin N), (fixCount d N ρ : ℝ) ≤
        (d : ℝ) ^ N * ((d : ℝ) + (N : ℝ) ^ 2) := by exact_mod_cast hB
    rw [← Finset.sum_div, Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ _),
      wgb_fixCount_one, div_le_div_iff₀ (pow_pos hdR N) hdR]
    push_cast
    nlinarith [hB', mul_nonneg (pow_pos hdR N).le (sq_nonneg (N : ℝ))]

/-- The mass of `g` on permutations moving the point `p` is at most `8N/d`. -/
theorem gram_move_le {d N : ℕ} (hN : 4 * N ^ 2 ≤ d) (p : Fin N) :
    ∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin N) => ρ p ≠ p),
      (fixCount d N ρ : ℝ) / (d : ℝ) ^ N ≤ 8 * (N : ℝ) / d := by
  cases N with
  | zero => exact p.elim0
  | succ n =>
    have hd : 0 < d := lt_of_lt_of_le (by positivity) hN
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hn2 : n ^ 2 ≤ d :=
      le_trans (Nat.pow_le_pow_left (Nat.le_succ n) 2)
        (le_trans (le_mul_of_one_le_left (Nat.zero_le _) (by norm_num)) hN)
    have hB := wgb_sumFix_bound d n hn2
    have hB' : (d : ℝ) * ∑ e : Equiv.Perm (Fin n), (fixCount d n e : ℝ) ≤
        (d : ℝ) ^ n * ((d : ℝ) + (n : ℝ) ^ 2) := by exact_mod_cast hB
    have hn2' : (n : ℝ) ^ 2 ≤ d := by exact_mod_cast hn2
    rw [← Finset.sum_div, ← Nat.cast_sum, wgb_moveSum_eq, wgb_moveSum_zero,
      div_le_div_iff₀ (pow_pos hdR _) hdR]
    push_cast
    set F : ℝ := ∑ e : Equiv.Perm (Fin n), (fixCount d n e : ℝ) with hF
    have hdn : (0 : ℝ) ≤ (d : ℝ) ^ n := pow_nonneg hdR.le n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (n : ℝ) * F * d ≤ n * ((d : ℝ) ^ n * (d + n ^ 2)) := by
      have h := mul_le_mul_of_nonneg_left hB' hn0
      linarith
    have h2 : (n : ℝ) * ((d : ℝ) ^ n * (d + n ^ 2)) ≤ n * ((d : ℝ) ^ n * (2 * d)) := by
      apply mul_le_mul_of_nonneg_left _ hn0
      apply mul_le_mul_of_nonneg_left _ hdn
      linarith
    have h3 :
        (n : ℝ) * ((d : ℝ) ^ n * (2 * d)) ≤ 8 * ((n : ℝ) + 1) * (d : ℝ) ^ (n + 1) := by
      rw [pow_succ]
      have hX : 0 ≤ (d : ℝ) ^ n * d := mul_nonneg hdn hdR.le
      nlinarith
    linarith

/-- The Gram matrix has trivial kernel: it is strictly diagonally dominant, since the
off-diagonal mass of each row is `Σ_{ρ ≠ e} fixCount(ρ) ≤ d^N / 2 < d^N = G(σ, σ)`. -/
private theorem wgb_gram_injective {d N : ℕ} (hN : 4 * N ^ 2 ≤ d) :
    Function.Injective (gramMat d N).mulVec := by
  have hpos := wgb_dpow_pos hN
  have hoff : ∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin N) => ρ ≠ 1),
      (fixCount d N ρ : ℝ) ≤ (d : ℝ) ^ N / 2 := by
    have h := (gram_offdiag_le hN).trans (wgb_eps_half hN)
    rw [← Finset.sum_div, div_le_iff₀ hpos] at h
    linarith
  have hrow : ∀ k : Equiv.Perm (Fin N), ∑ j ∈ Finset.univ.erase k, gramMat d N k j =
      ∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin N) => ρ ≠ 1),
        (fixCount d N ρ : ℝ) := by
    intro k
    rw [Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ _),
      Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    simp only [gramMat, inv_mul_cancel]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft k⁻¹) _ _ (fun τ => by simp)
  have hker : ∀ u : Equiv.Perm (Fin N) → ℝ, (gramMat d N).mulVec u = 0 → u = 0 := by
    intro u hu
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => |u i|)
      Finset.univ_nonempty
    have hk' : ∀ j, |u j| ≤ |u k| := fun j => hk j (Finset.mem_univ j)
    have hk0 := congrFun hu k
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hk0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hk0
    have hkk : gramMat d N k k = (d : ℝ) ^ N := by
      simp only [gramMat, inv_mul_cancel, wgb_fixCount_one, Nat.cast_pow]
    rw [hkk] at hk0
    have hnn : ∀ j, 0 ≤ gramMat d N k j := fun j => Nat.cast_nonneg _
    have h1 : (d : ℝ) ^ N * |u k| ≤ (d : ℝ) ^ N / 2 * |u k| := by
      calc (d : ℝ) ^ N * |u k| = |∑ j ∈ Finset.univ.erase k, gramMat d N k j * u j| := by
            have h' : ∑ j ∈ Finset.univ.erase k, gramMat d N k j * u j =
                -((d : ℝ) ^ N * u k) := by linarith
            rw [h', abs_neg, abs_mul, abs_of_pos hpos]
        _ ≤ ∑ j ∈ Finset.univ.erase k, gramMat d N k j * |u k| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
            rw [abs_mul, abs_of_nonneg (hnn j)]
            exact mul_le_mul_of_nonneg_left (hk' j) (hnn j)
        _ = (∑ j ∈ Finset.univ.erase k, gramMat d N k j) * |u k| := by rw [Finset.sum_mul]
        _ ≤ (d : ℝ) ^ N / 2 * |u k| := by
            rw [hrow k]
            exact mul_le_mul_of_nonneg_right hoff (abs_nonneg _)
    have huk : |u k| = 0 := by
      have h2 : 0 ≤ |u k| := abs_nonneg _
      have h3 : (d : ℝ) ^ N * |u k| ≤ 0 := by linarith
      have h4 : |u k| ≤ 0 := by
        by_contra hc
        have h5 := mul_pos hpos (not_le.1 hc)
        linarith
      exact le_antisymm h4 h2
    funext j
    have hj := hk' j
    rw [huk] at hj
    exact abs_nonpos_iff.1 hj
  intro u v huv
  have h0 : (gramMat d N).mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  exact sub_eq_zero.1 (hker _ h0)

/-- The Gram matrix is invertible once `4N² ≤ d`. -/
theorem gramMat_mul_wgMat {d N : ℕ} (hN : 4 * N ^ 2 ≤ d) :
    gramMat d N * wgMat d N = 1 ∧ wgMat d N * gramMat d N = 1 := by
  have hu : IsUnit (gramMat d N).det :=
    (Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.mulVec_injective_iff_isUnit.1 (wgb_gram_injective hN))
  exact ⟨Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu⟩

/-- Invariance of the inverse Gram matrix under a relabelling that preserves `σ⁻¹ τ` up to
`fixCount`. -/
private theorem wgb_wgMat_invariant (d N : ℕ) (e : Equiv.Perm (Fin N) ≃ Equiv.Perm (Fin N))
    (he : ∀ σ τ, fixCount d N ((e σ)⁻¹ * e τ) = fixCount d N (σ⁻¹ * τ))
    (σ τ : Equiv.Perm (Fin N)) :
    wgMat d N (e σ) (e τ) = wgMat d N σ τ := by
  have hG : (gramMat d N).submatrix e e = gramMat d N := by
    ext σ' τ'
    simp only [Matrix.submatrix_apply, gramMat, he]
  have h := Matrix.inv_submatrix_equiv (gramMat d N) e e
  rw [hG] at h
  have h' := congrFun (congrFun h σ) τ
  simp only [Matrix.submatrix_apply] at h'
  exact h'.symm

/-- Left invariance: `Wg` is a function of `σ⁻¹ τ`. -/
theorem wgMat_apply (d N : ℕ) (σ τ : Equiv.Perm (Fin N)) :
    wgMat d N σ τ = wg d N (σ⁻¹ * τ) := by
  have h := wgb_wgMat_invariant d N (Equiv.mulLeft σ)
    (fun x y => by
      simp only [Equiv.coe_mulLeft]
      rw [show (σ * x)⁻¹ * (σ * y) = x⁻¹ * y by group])
    1 (σ⁻¹ * τ)
  simp only [Equiv.coe_mulLeft, mul_one, mul_inv_cancel_left] at h
  exact h

/-- `Wg` is a class function. -/
theorem wg_conj (d N : ℕ) (π ρ : Equiv.Perm (Fin N)) :
    wg d N (π * ρ * π⁻¹) = wg d N ρ := by
  let c : Equiv.Perm (Fin N) ≃ Equiv.Perm (Fin N) :=
    { toFun := fun x => π * x * π⁻¹
      invFun := fun x => π⁻¹ * x * π
      left_inv := fun x => by group
      right_inv := fun x => by group }
  have h := wgb_wgMat_invariant d N c (fun x y => by
    show fixCount d N ((π * x * π⁻¹)⁻¹ * (π * y * π⁻¹)) = fixCount d N (x⁻¹ * y)
    rw [show (π * x * π⁻¹)⁻¹ * (π * y * π⁻¹) = π * (x⁻¹ * y) * π⁻¹ by group]
    exact wgb_fixCount_conj d N π (x⁻¹ * y)) 1 ρ
  have h1 : c 1 = 1 := by
    show π * 1 * π⁻¹ = 1
    group
  have h2 : c ρ = π * ρ * π⁻¹ := rfl
  rw [h1, h2] at h
  exact h

/-! ### The convolution identity `w + w ⋆ e = δ` and its `ℓ¹` consequences -/

private theorem wgb_e_nonneg (d N : ℕ) (x : Equiv.Perm (Fin N)) :
    0 ≤ (if x ≠ 1 then (fixCount d N x : ℝ) / (d : ℝ) ^ N else 0) := by
  split_ifs
  · positivity
  · exact le_refl 0

private theorem wgb_eps_le {d N : ℕ} (hN : 4 * N ^ 2 ≤ d) :
    ∑ x : Equiv.Perm (Fin N), (if x ≠ 1 then (fixCount d N x : ℝ) / (d : ℝ) ^ N else 0) ≤
      2 * (N : ℝ) ^ 2 / d := by
  rw [← Finset.sum_filter]
  exact gram_offdiag_le hN

/-- Row `1` of `Wg · G = 1`, written as `w + w ⋆ e = δ` with `w = d^N Wg` and
`e = g − δ`, `g = fixCount / d^N`. -/
private theorem wgb_key {d N : ℕ} (hN : 4 * N ^ 2 ≤ d) (ρ : Equiv.Perm (Fin N)) :
    (d : ℝ) ^ N * wg d N ρ - (if ρ = 1 then 1 else 0) =
      -∑ τ, (d : ℝ) ^ N * wg d N τ *
        (if τ⁻¹ * ρ ≠ 1 then (fixCount d N (τ⁻¹ * ρ) : ℝ) / (d : ℝ) ^ N else 0) := by
  have hdN : (d : ℝ) ^ N ≠ 0 := (wgb_dpow_pos hN).ne'
  have hrow :
      ∑ τ, wg d N τ * (fixCount d N (τ⁻¹ * ρ) : ℝ) = if ρ = 1 then 1 else 0 := by
    have h := congrFun (congrFun (gramMat_mul_wgMat hN).2 1) ρ
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    have h' : (if (1 : Equiv.Perm (Fin N)) = ρ then (1 : ℝ) else 0) =
        if ρ = 1 then 1 else 0 := by
      by_cases hρ : ρ = 1
      · rw [if_pos hρ.symm, if_pos hρ]
      · rw [if_neg (Ne.symm hρ), if_neg hρ]
    exact h.trans h'
  have hsplit : ∀ τ, wg d N τ * (fixCount d N (τ⁻¹ * ρ) : ℝ) =
      (d : ℝ) ^ N * wg d N τ *
          (if τ⁻¹ * ρ ≠ 1 then (fixCount d N (τ⁻¹ * ρ) : ℝ) / (d : ℝ) ^ N else 0) +
        (if τ = ρ then (d : ℝ) ^ N * wg d N τ else 0) := by
    intro τ
    by_cases h : τ = ρ
    · subst h
      rw [inv_mul_cancel, if_neg (not_not.2 rfl), if_pos rfl, wgb_fixCount_one, Nat.cast_pow]
      ring
    · have h' : τ⁻¹ * ρ ≠ 1 := fun h'' => h (inv_mul_eq_one.1 h'')
      rw [if_pos h', if_neg h, add_zero]
      field_simp
  rw [Finset.sum_congr rfl (fun τ _ => hsplit τ), Finset.sum_add_distrib,
    Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at hrow
  linarith

/-- Abstract `ℓ¹` bound: if `w − δ = −w ⋆ e` with `e ≥ 0` and `‖e‖₁ ≤ 1/2`, then
`‖w − δ‖₁ ≤ 2‖e‖₁` and `‖w‖₁ ≤ 1 + 2‖e‖₁`. -/
private theorem wgb_l1_conv {N : ℕ} (w e : Equiv.Perm (Fin N) → ℝ) (he : ∀ x, 0 ≤ e x)
    (hε : ∑ x, e x ≤ 1 / 2)
    (hkey : ∀ ρ, w ρ - (if ρ = 1 then 1 else 0) = -∑ τ, w τ * e (τ⁻¹ * ρ)) :
    ∑ ρ, |w ρ - if ρ = 1 then 1 else 0| ≤ 2 * ∑ x, e x ∧
      ∑ τ, |w τ| ≤ 1 + 2 * ∑ x, e x := by
  have hε0 : 0 ≤ ∑ x, e x := Finset.sum_nonneg (fun x _ => he x)
  have hshift : ∀ τ : Equiv.Perm (Fin N), ∑ ρ, e (τ⁻¹ * ρ) = ∑ x, e x := fun τ =>
    Fintype.sum_equiv (Equiv.mulLeft τ⁻¹) _ _ (fun ρ => by simp)
  have hW : ∑ τ, |w τ| ≤ ∑ ρ, |w ρ - if ρ = 1 then 1 else 0| + 1 := by
    have h1 : ∀ τ : Equiv.Perm (Fin N),
        |w τ| ≤ |w τ - if τ = 1 then 1 else 0| + (if τ = 1 then (1 : ℝ) else 0) := by
      intro τ
      by_cases hτ : τ = 1
      · rw [if_pos hτ]
        have h := abs_sub_abs_le_abs_sub (w τ) 1
        rw [abs_one] at h
        linarith
      · rw [if_neg hτ, sub_zero, add_zero]
    calc ∑ τ, |w τ|
          ≤ ∑ τ, (|w τ - if τ = 1 then 1 else 0| + (if τ = 1 then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum (fun τ _ => h1 τ)
      _ = ∑ ρ, |w ρ - if ρ = 1 then 1 else 0| + 1 := by
          rw [Finset.sum_add_distrib]
          congr 1
          simp
  set U := ∑ ρ, |w ρ - if ρ = 1 then 1 else 0| with hU
  set ε := ∑ x, e x with hεdef
  have hU0 : 0 ≤ U := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have h1 : U ≤ ε * (U + 1) := by
    calc U = ∑ ρ, |∑ τ, w τ * e (τ⁻¹ * ρ)| := by
          rw [hU]
          exact Finset.sum_congr rfl (fun ρ _ => by rw [hkey ρ, abs_neg])
      _ ≤ ∑ ρ, ∑ τ, |w τ| * e (τ⁻¹ * ρ) := by
          apply Finset.sum_le_sum
          intro ρ _
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl (fun τ _ => by rw [abs_mul, abs_of_nonneg (he _)])
      _ = ∑ τ, |w τ| * ∑ ρ, e (τ⁻¹ * ρ) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun τ _ => by rw [Finset.mul_sum])
      _ = ε * ∑ τ, |w τ| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun τ _ => by rw [hshift τ, mul_comm])
      _ ≤ ε * (U + 1) := mul_le_mul_of_nonneg_left hW hε0
  have hUle : U ≤ 2 * ε := by nlinarith [mul_le_mul_of_nonneg_right hε hU0]
  exact ⟨hUle, by linarith⟩

/-- Abstract moving-point bound: under the hypotheses of `wgb_l1_conv`, the mass of `w` on
permutations moving `p` is at most four times that of `e`. -/
private theorem wgb_move_conv {N : ℕ} (p : Fin N) (w e : Equiv.Perm (Fin N) → ℝ)
    (he : ∀ x, 0 ≤ e x) (hε : ∑ x, e x ≤ 1 / 2)
    (hkey : ∀ ρ, w ρ - (if ρ = 1 then 1 else 0) = -∑ τ, w τ * e (τ⁻¹ * ρ)) :
    ∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin N) => ρ p ≠ p), |w ρ| ≤
      4 * ∑ x ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin N) => ρ p ≠ p), e x := by
  obtain ⟨_, hW⟩ := wgb_l1_conv w e he hε hkey
  have hε0 : 0 ≤ ∑ x, e x := Finset.sum_nonneg (fun x _ => he x)
  have hshift : ∀ τ : Equiv.Perm (Fin N), ∑ ρ, e (τ⁻¹ * ρ) = ∑ x, e x := fun τ =>
    Fintype.sum_equiv (Equiv.mulLeft τ⁻¹) _ _ (fun ρ => by simp)
  set Mv := Finset.univ.filter (fun ρ : Equiv.Perm (Fin N) => ρ p ≠ p) with hMv
  set ε := ∑ x, e x with hεdef
  set m := ∑ x ∈ Mv, e x with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg (fun x _ => he x)
  have hc : ∀ τ : Equiv.Perm (Fin N),
      ∑ ρ ∈ Mv, e (τ⁻¹ * ρ) ≤ (if τ p ≠ p then ε else 0) + m := by
    intro τ
    by_cases hτ : τ p = p
    · rw [if_neg (not_not.2 hτ), zero_add]
      apply le_of_eq
      rw [hm, hMv, Finset.sum_filter, Finset.sum_filter]
      refine Fintype.sum_equiv (Equiv.mulLeft τ⁻¹) _ _ (fun ρ => ?_)
      have hiff : (τ⁻¹ * ρ) p = p ↔ ρ p = p := by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, hτ]
      simp only [Equiv.coe_mulLeft]
      by_cases hρ : ρ p = p
      · rw [if_neg (not_not.2 hρ), if_neg (not_not.2 (hiff.2 hρ))]
      · rw [if_pos hρ, if_pos (fun h => hρ (hiff.1 h))]
    · rw [if_pos hτ]
      calc ∑ ρ ∈ Mv, e (τ⁻¹ * ρ) ≤ ∑ ρ, e (τ⁻¹ * ρ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => he _)
        _ = ε := hshift τ
        _ ≤ ε + m := le_add_of_nonneg_right hm0
  have hmove : ∀ ρ ∈ Mv, |w ρ| ≤ ∑ τ, |w τ| * e (τ⁻¹ * ρ) := by
    intro ρ hρ
    have hρ1 : ρ ≠ 1 := by
      rintro rfl
      simp [hMv] at hρ
    have h := hkey ρ
    rw [if_neg hρ1, sub_zero] at h
    rw [h, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl (fun τ _ => by rw [abs_mul, abs_of_nonneg (he _)])
  set Mw := ∑ ρ ∈ Mv, |w ρ| with hMw
  have hMw0 : 0 ≤ Mw := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have h1 : Mw ≤ ε * Mw + m * ∑ τ, |w τ| := by
    calc Mw ≤ ∑ ρ ∈ Mv, ∑ τ, |w τ| * e (τ⁻¹ * ρ) := Finset.sum_le_sum hmove
      _ = ∑ τ, |w τ| * ∑ ρ ∈ Mv, e (τ⁻¹ * ρ) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun τ _ => by rw [Finset.mul_sum])
      _ ≤ ∑ τ, |w τ| * ((if τ p ≠ p then ε else 0) + m) :=
          Finset.sum_le_sum (fun τ _ => mul_le_mul_of_nonneg_left (hc τ) (abs_nonneg _))
      _ = ε * Mw + m * ∑ τ, |w τ| := by
          rw [hMw, hMv, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun τ _ => ?_)
          split_ifs <;> ring
  nlinarith [mul_le_mul_of_nonneg_right hε hMw0, mul_le_mul_of_nonneg_left hW hm0,
    mul_le_mul_of_nonneg_left hε hm0]

/-- `‖d^N Wg − δ_e‖_{ℓ¹} ≤ 4N²/d`. -/
theorem wg_l1 {d N : ℕ} (hN : 4 * N ^ 2 ≤ d) :
    ∑ ρ : Equiv.Perm (Fin N), |(d : ℝ) ^ N * wg d N ρ - if ρ = 1 then 1 else 0| ≤
      4 * (N : ℝ) ^ 2 / d := by
  have hε := wgb_eps_le hN
  have h := (wgb_l1_conv _ _ (wgb_e_nonneg d N) (hε.trans (wgb_eps_half hN)) (wgb_key hN)).1
  refine h.trans ?_
  have h4 : 4 * (N : ℝ) ^ 2 / d = 2 * (2 * (N : ℝ) ^ 2 / d) := by ring
  rw [h4]
  linarith

/-- The mass of `d^N Wg` on permutations moving the point `p` is at most `32N/d`. -/
theorem wg_move {d N : ℕ} (hN : 4 * N ^ 2 ≤ d) (p : Fin N) :
    ∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin N) => ρ p ≠ p),
      |(d : ℝ) ^ N * wg d N ρ| ≤ 32 * (N : ℝ) / d := by
  have hε := wgb_eps_le hN
  have h := wgb_move_conv p _ _ (wgb_e_nonneg d N) (hε.trans (wgb_eps_half hN)) (wgb_key hN)
  refine h.trans ?_
  have hm : ∑ x ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin N) => ρ p ≠ p),
      (if x ≠ 1 then (fixCount d N x : ℝ) / (d : ℝ) ^ N else 0) =
      ∑ x ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin N) => ρ p ≠ p),
        (fixCount d N x : ℝ) / (d : ℝ) ^ N := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hx1 : x ≠ 1 := by
      rintro rfl
      simp at hx
    rw [if_pos hx1]
  rw [hm]
  have hg := gram_move_le hN p
  have h32 : 32 * (N : ℝ) / d = 4 * (8 * (N : ℝ) / d) := by ring
  rw [h32]
  linarith

end

end Indefinite.HM
