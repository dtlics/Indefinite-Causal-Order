import Indefinite.HMAccumA

/-!
# Lemma 7 blueprint: solving the accumulation recursion

Paper (`sec:accum`): "Starting at `Y_0 = 0` gives `max_t Y_t, Σ_t D_t = O(q^{3/2} δ)` ...
`Σ_t √(Y_t D_t) ≤ √(q max_t Y_t Σ_t D_t) = O(q² δ)`. Summing (`noise-repetitions`) up to a
maximizing depth gives `A_* ≲ q²δ² + qδ√A_*`, hence `√A_* = O(q/√d)`."

`accum_solve` is the real-variable lemma with explicit constants; `Apot_bound` applies it.
-/

open Matrix QIT MeasureTheory

namespace Indefinite.HM

noncomputable section

/-- The accumulation recursion, solved: `√A_t ≤ 21000 n δ` for `t ≤ n`. -/
theorem accum_solve (A T Y D : ℕ → ℝ) (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hA0 : A 0 = 0) (hY0 : Y 0 = 0)
    (hApos : ∀ t, 0 ≤ A t) (hYpos : ∀ t, 0 ≤ Y t) (hDpos : ∀ t, t < n → 0 ≤ D t)
    (hA : ∀ t, t < n → A (t + 1) ≤ A t + 10000 * (((t : ℝ) + 1) * δ ^ 2 + δ * Real.sqrt (A t) + δ * T t))
    (hY : ∀ t, t < n → Y (t + 1) ≤ Y t - D t + 3 * δ * Real.sqrt t)
    (hT : ∀ t, t < n → T t ≤ Real.sqrt (A t) + Real.sqrt (2 * Y t * D t)) :
    ∀ t, t ≤ n → A t ≤ (21000 * n * δ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    rw [hA0]
    positivity
  have hδ0 : 0 ≤ δ := hδ.le
  -- `sn = √n`
  obtain ⟨sn, hsn⟩ : ∃ x : ℝ, x = Real.sqrt n := ⟨_, rfl⟩
  have hsn0 : 0 < sn := by
    rw [hsn]
    exact Real.sqrt_pos.mpr (by exact_mod_cast hnpos)
  have hsnsq : sn ^ 2 = n := by
    rw [hsn]
    exact Real.sq_sqrt (Nat.cast_nonneg n)
  have hsqrt_le : ∀ s : ℕ, s ≤ n → Real.sqrt s ≤ sn := fun s hs => by
    rw [hsn]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hs)
  have htn : ∀ t : ℕ, t ≤ n → (t : ℝ) ≤ n := fun t ht => by exact_mod_cast ht
  have hdsn : 0 ≤ δ * sn := mul_nonneg hδ0 hsn0.le
  -- telescoping the `Y` recursion: `Y_t + Σ_{s<t} D_s ≤ 3 δ t √n`
  have hYtel : ∀ t : ℕ, t ≤ n → Y t + ∑ s ∈ Finset.range t, D s ≤ 3 * δ * ((t : ℝ) * sn) := by
    intro t
    induction t with
    | zero => intro _; simp [hY0]
    | succ t ih =>
      intro ht
      have ht' : t < n := by omega
      have h1 := ih ht'.le
      have h2 := hY t ht'
      have h4 : δ * Real.sqrt (t : ℝ) ≤ δ * sn :=
        mul_le_mul_of_nonneg_left (hsqrt_le t ht'.le) hδ0
      rw [Finset.sum_range_succ]
      push_cast
      linarith
  have hDsum_nonneg : ∀ t : ℕ, t ≤ n → 0 ≤ ∑ s ∈ Finset.range t, D s := fun t ht =>
    Finset.sum_nonneg fun s hs => hDpos s (lt_of_lt_of_le (Finset.mem_range.mp hs) ht)
  have hYb : ∀ t : ℕ, t ≤ n → Y t ≤ 3 * δ * ((n : ℝ) * sn) := by
    intro t ht
    have h1 := hYtel t ht
    have h2 := hDsum_nonneg t ht
    have h3 : δ * sn * (t : ℝ) ≤ δ * sn * n := mul_le_mul_of_nonneg_left (htn t ht) hdsn
    linarith
  have hDb : ∀ t : ℕ, t ≤ n → ∑ s ∈ Finset.range t, D s ≤ 3 * δ * ((n : ℝ) * sn) := by
    intro t ht
    have h1 := hYtel t ht
    have h2 := hYpos t
    have h3 : δ * sn * (t : ℝ) ≤ δ * sn * n := mul_le_mul_of_nonneg_left (htn t ht) hdsn
    linarith
  -- weighted AM-GM: `2 √n √(2 Y_s D_s) ≤ Y_s + 2 n D_s`
  have hamgm : ∀ s : ℕ, s < n →
      2 * sn * Real.sqrt (2 * Y s * D s) ≤ Y s + 2 * (n : ℝ) * D s := by
    intro s hs
    have hYs := hYpos s
    have hDs := hDpos s hs
    have hprod : 0 ≤ 2 * Y s * D s := by positivity
    have hr2 : Real.sqrt (2 * Y s * D s) ^ 2 = 2 * Y s * D s := Real.sq_sqrt hprod
    have hlhs : 0 ≤ 2 * sn * Real.sqrt (2 * Y s * D s) := by positivity
    have hrhs : 0 ≤ Y s + 2 * (n : ℝ) * D s := by positivity
    have hsq : (2 * sn * Real.sqrt (2 * Y s * D s)) ^ 2 ≤ (Y s + 2 * (n : ℝ) * D s) ^ 2 := by
      have e : (2 * sn * Real.sqrt (2 * Y s * D s)) ^ 2 =
          4 * sn ^ 2 * Real.sqrt (2 * Y s * D s) ^ 2 := by ring
      rw [e, hr2, hsnsq]
      nlinarith [sq_nonneg (Y s - 2 * (n : ℝ) * D s)]
    calc 2 * sn * Real.sqrt (2 * Y s * D s)
        = Real.sqrt ((2 * sn * Real.sqrt (2 * Y s * D s)) ^ 2) := (Real.sqrt_sq hlhs).symm
      _ ≤ Real.sqrt ((Y s + 2 * (n : ℝ) * D s) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Y s + 2 * (n : ℝ) * D s := Real.sqrt_sq hrhs
  -- the cross terms: `Σ_{s<t} √(2 Y_s D_s) ≤ (9/2) δ n²`
  have hcross : ∀ t : ℕ, t ≤ n →
      ∑ s ∈ Finset.range t, Real.sqrt (2 * Y s * D s) ≤ 9 / 2 * δ * ((n : ℝ) * n) := by
    intro t ht
    have hsum : 2 * sn * ∑ s ∈ Finset.range t, Real.sqrt (2 * Y s * D s) ≤
        ∑ s ∈ Finset.range t, Y s + 2 * (n : ℝ) * ∑ s ∈ Finset.range t, D s := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun s hs =>
        hamgm s (lt_of_lt_of_le (Finset.mem_range.mp hs) ht)
    have hYsum : ∑ s ∈ Finset.range t, Y s ≤ (t : ℝ) * (3 * δ * ((n : ℝ) * sn)) := by
      have h := Finset.sum_le_card_nsmul (Finset.range t) Y (3 * δ * ((n : ℝ) * sn))
        (fun s hs => hYb s (le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hs) ht)))
      rw [Finset.card_range, nsmul_eq_mul] at h
      exact h
    have h1 := hDb t ht
    have h2 : (t : ℝ) * (3 * δ * ((n : ℝ) * sn)) ≤ (n : ℝ) * (3 * δ * ((n : ℝ) * sn)) :=
      mul_le_mul_of_nonneg_right (htn t ht) (by positivity)
    have h3 : 2 * (n : ℝ) * ∑ s ∈ Finset.range t, D s ≤
        2 * (n : ℝ) * (3 * δ * ((n : ℝ) * sn)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 2 * sn * ∑ s ∈ Finset.range t, Real.sqrt (2 * Y s * D s) ≤
        2 * sn * (9 / 2 * δ * ((n : ℝ) * n)) := by
      linarith
    exact le_of_mul_le_mul_left h4 (by positivity)
  -- telescoping the `A` recursion
  have hAtel : ∀ t : ℕ, t ≤ n → A t ≤ ∑ s ∈ Finset.range t,
      10000 * (((s : ℝ) + 1) * δ ^ 2 + δ * Real.sqrt (A s) + δ * T s) := by
    intro t
    induction t with
    | zero => intro _; simp [hA0]
    | succ t ih =>
      intro ht
      have ht' : t < n := by omega
      have h1 := ih ht'.le
      have h2 := hA t ht'
      rw [Finset.sum_range_succ]
      linarith
  -- strong induction on `t`, with the bound `√A_s ≤ 21000 n δ` for the earlier depths
  have hB : 0 ≤ 21000 * (n : ℝ) * δ := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 10000 * ((n : ℝ) * δ ^ 2 + 2 * δ * (21000 * (n : ℝ) * δ)) :=
    ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    have hsqA : ∀ s ∈ Finset.range t, Real.sqrt (A s) ≤ 21000 * (n : ℝ) * δ := by
      intro s hs
      have hs' : s < t := Finset.mem_range.mp hs
      have hAs := ih s hs' (by omega)
      calc Real.sqrt (A s) ≤ Real.sqrt ((21000 * (n : ℝ) * δ) ^ 2) := Real.sqrt_le_sqrt hAs
        _ = 21000 * (n : ℝ) * δ := Real.sqrt_sq hB
    have hterm : ∀ s ∈ Finset.range t,
        10000 * (((s : ℝ) + 1) * δ ^ 2 + δ * Real.sqrt (A s) + δ * T s) ≤
          c + 10000 * δ * Real.sqrt (2 * Y s * D s) := by
      intro s hs
      have hs' : s < t := Finset.mem_range.mp hs
      have hsn' : s < n := lt_of_lt_of_le hs' ht
      have h1' : s + 1 ≤ n := by omega
      have h1 : ((s : ℝ) + 1) ≤ n := by exact_mod_cast h1'
      have h2 := hsqA s hs
      have h3 := hT s hsn'
      have h4 : ((s : ℝ) + 1) * δ ^ 2 ≤ (n : ℝ) * δ ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h5 : δ * Real.sqrt (A s) ≤ δ * (21000 * (n : ℝ) * δ) :=
        mul_le_mul_of_nonneg_left h2 hδ0
      have h6 : δ * T s ≤ δ * (Real.sqrt (A s) + Real.sqrt (2 * Y s * D s)) :=
        mul_le_mul_of_nonneg_left h3 hδ0
      rw [hc]
      linarith
    have hsum : ∑ s ∈ Finset.range t,
        10000 * (((s : ℝ) + 1) * δ ^ 2 + δ * Real.sqrt (A s) + δ * T s) ≤
          ∑ s ∈ Finset.range t, (c + 10000 * δ * Real.sqrt (2 * Y s * D s)) :=
      Finset.sum_le_sum hterm
    have hsum2 : ∑ s ∈ Finset.range t, (c + 10000 * δ * Real.sqrt (2 * Y s * D s)) =
        (t : ℝ) * c + 10000 * δ * ∑ s ∈ Finset.range t, Real.sqrt (2 * Y s * D s) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.mul_sum]
    have h7 : (t : ℝ) * c ≤ (n : ℝ) * c := mul_le_mul_of_nonneg_right (htn t ht) hc0
    have h8 : 10000 * δ * ∑ s ∈ Finset.range t, Real.sqrt (2 * Y s * D s) ≤
        10000 * δ * (9 / 2 * δ * ((n : ℝ) * n)) :=
      mul_le_mul_of_nonneg_left (hcross t ht) (by positivity)
    have h9 := hAtel t ht
    have h10 : (n : ℝ) * c = 420010000 * ((n : ℝ) * δ) ^ 2 := by rw [hc]; ring
    linarith [sq_nonneg ((n : ℝ) * δ)]

variable {d : ℕ} [NeZero d]
variable (E : ℕ → Type) [∀ t, Fintype (E t)] [∀ t, DecidableEq (E t)]
  (V : ∀ t, Matrix (Fin d × E (t + 1)) (Fin d × E t) ℂ) (ψ : Vis d (E 0))

/-- `A_t ≤ (21000 n)² / d` for `t ≤ n`. -/
theorem Apot_bound (hV : ∀ s, (V s)ᴴ * V s = 1) (hψ : ‖ψ‖ = 1) (n : ℕ) (hn : Small d n)
    (t : ℕ) (ht : t ≤ n) : Apot E V ψ t ≤ (21000 * (n : ℝ)) ^ 2 / d := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd
  have hδ2 : (1 / Real.sqrt (d : ℝ)) ^ 2 = 1 / (d : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt hd.le]
  have key := accum_solve (Apot E V ψ) (Tpot E V ψ) (Ypot E V ψ) (Dpot E V ψ) n
    (1 / Real.sqrt (d : ℝ)) (one_div_pos.mpr hsd)
    (pot_init E V ψ 0).1 (pot_init E V ψ 0).2.1
    (fun s => (pot_init E V ψ s).2.2.1) (fun s => (pot_init E V ψ s).2.2.2)
    (fun s hs => (D_nonneg_T_le E V ψ hV hψ n hn s hs).1)
    (fun s hs => (A_step E V ψ hV hψ n hn s hs).trans_eq (by rw [hδ2]; ring))
    (fun s hs => (Y_step E V ψ hV hψ n hn s hs).trans_eq (by ring))
    (fun s hs => (D_nonneg_T_le E V ψ hV hψ n hn s hs).2) t ht
  calc Apot E V ψ t ≤ (21000 * (n : ℝ) * (1 / Real.sqrt (d : ℝ))) ^ 2 := key
    _ = (21000 * (n : ℝ)) ^ 2 / d := by rw [mul_pow, hδ2]; ring

end

end Indefinite.HM
