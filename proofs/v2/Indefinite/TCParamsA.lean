import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The parameters of the low range (`TCParamsA`)

Tier C shared module, wave 1; it imports only Mathlib.  It is the first half of `TCParams`
(split off for size; `TCParams` imports it, and consumers import `TCParams`).  Everything here
is real arithmetic.

**Paper.** Appendix F (`app:separate`, `sections/unequal.tex`), "When the longer list can be
shortened": `p_x = δ/x`, `η_x = γ x^{-1/2} (βc)^{-1/4}`, `π_x = r p_x`, ideal score
`√(π_β π_c) η_β η_c / 8 ≍ r/(βc)^{3/2} ≳ 1/(βb²)` and `ε ≳ r²/(x²y) ≥ 1/(βb²)`.  This
generalises the parameters of Appendix B (`sections/force.tex`, `sec:both`, Lemma 9,
`lem:locations`: `p = δ/b`, `η = γ/b`).

**Plan.** Tier C outline 3.3 (`TC.LowParams`) and Part 5.1, row `TCParams`; the source
plan lower-bound appendix outline §5.3 `LAppParamsLow`, Part 1.B (parameters), 1.E (`[S4]`) and
1.F (order of the constants); lower-bound outline C29 (equal budgets).

## Conventions

* `n = 2^k` is the data dimension and `N = n² = 4^k`, written as real powers `(2:ℝ)^k` and
  `(4:ℝ)^k`, as in the interface `Prop`s.
* The absolute constants are bundled in `LowConsts` and are a *parameter* of the structure
  (`LowParams cs k`): the producer of Lemma 9′ chooses them once, and the interface `Prop`s
  quantify them existentially (`∃ cs, … ∀ P : LowParams cs k`).
* `λ` is a Lean keyword, so the weight constant `λ` is spelled `lam`.  The probability `π_x` is
  spelled `pi` (under `open Real`, `π` is `Real.pi`).

## Contents: Lemma 9′ (`[L26]`, `[L27]`), regime 1 of Theorem 6 (`[S4]`)

* `LowConsts`: `δ, γ, λ, α ∈ (0, 1]` (LApp 1.F order: `δ`, then `γ`, `λ`, `α`).
* `LowParams cs k`: box `A` has the shorter list of `m_A = βN` slots; box `B` has the longer list
  of `m_B = bN` slots and is active with probability `r` at each call (otherwise it acts as the
  identity, recorded in the environment); `c = r b`; `1 ≤ β ≤ c ≤ αn/2`, `0 < r ≤ 1`, `βb ≤ N`.
* `p x = δ/x`, `η x = γ x^{-1/2} (βc)^{-1/4}` (written with square roots), `pi x = r p x`,
  `score = √(π_β π_c) η_β η_c` (eight times the ideal mean of the score test, `[L2]`).  Box `A`
  uses `(p_β, η_β)`, box `B` uses `(p_c, η_c)` and activation `r`.  For an order `π`, `x` is the
  budget of its last box and `y` that of the other box: `(x, y) ∈ {(β, c), (c, β)}`.
* `base_score_ge` (`score ≥ δγ²/(βb²)`), `δ_div_N_le_pi`, `expected_successes`,
  `expected_active`, `final_ratio` (`[L27](5)`), `pi_sq_div_ge`, and `regime_low_arith`, the
  arithmetic end of `[L27]`/`[S4]`.
* `LowParams.equal`: equal budgets `β = c = b`, `r = 1` (the paper's Lemma 9: `p = δ/b`,
  `η = γ/b`, `score = δγ²/b³`).  `LowParams.ofLists`: the regime-1 choice `c = min(b, αn/2)`,
  `r = c/b` of `[S4]`.
* `TCParamsAux.four_pow_eq_sq`: `4^k = (2^k)²`, shared with `TCParams`.
-/

namespace Indefinite
namespace TC

noncomputable section

namespace TCParamsAux

/-- `N = n²`: `4^k = (2^k)²`. -/
lemma four_pow_eq_sq (k : ℕ) : (4:ℝ) ^ k = ((2:ℝ) ^ k) ^ 2 := by
  rw [sq, ← mul_pow]
  norm_num

end TCParamsAux

/-! ## Low range -/

/-- The absolute constants of the low range (LApp 1.F): `δ, γ, λ, α ∈ (0, 1]`.  `δ` scales the
return probabilities `p_x = δ/x`, `γ` the overlaps `η_x`, `λ` (`lam`) the weights of
`app:weights` (`θ = λ/y`), and `α` bounds the range `c ≤ αn/2`. -/
structure LowConsts where
  /-- `δ`: the return probabilities are `p_x = δ/x`. -/
  δ : ℝ
  /-- `γ`: the overlaps are `η_x = γ x^{-1/2} (βc)^{-1/4}`. -/
  γ : ℝ
  /-- `λ`: the weight parameter of `app:weights` (`K_t = (I + (λ/y) Σ_{j<t} L_j)⁻¹`). -/
  lam : ℝ
  /-- `α`: the low range is `c ≤ αn/2`. -/
  α : ℝ
  δ_pos : 0 < δ
  δ_le_one : δ ≤ 1
  γ_pos : 0 < γ
  γ_le_one : γ ≤ 1
  lam_pos : 0 < lam
  lam_le_one : lam ≤ 1
  α_pos : 0 < α
  α_le_one : α ≤ 1

/-- The two-list parameters of the low range (LApp §5.3 `LowParams` and 1.B; `unequal.tex`,
"When the longer list can be shortened"), for `n = 2^k` and `N = 4^k`.

Box `A` has the shorter list of `m_A = βN` scheduled slots.  Box `B` has the longer list of
`m_B = bN` slots and is active with probability `r` at each call; `c = r b` is the shortened
length per `N`.  Equal budgets are `β = c = b`, `r = 1` (`LowParams.equal`). -/
structure LowParams (cs : LowConsts) (k : ℕ) where
  /-- `β`: box `A` has `βN` slots. -/
  β : ℝ
  /-- `c = r b`: the shortened list of box `B`. -/
  c : ℝ
  /-- `r`: the activation probability of box `B`. -/
  r : ℝ
  /-- `b`: box `B` has `bN` slots. -/
  b : ℝ
  /-- `m_A = βN`, the number of slots of box `A`. -/
  mA : ℕ
  /-- `m_B = bN`, the number of slots of box `B`. -/
  mB : ℕ
  one_le_β : 1 ≤ β
  β_le_c : β ≤ c
  c_le : c ≤ cs.α * 2 ^ k / 2
  r_pos : 0 < r
  r_le : r ≤ 1
  c_eq : c = r * b
  βb_le : β * b ≤ 4 ^ k
  hmA : (mA : ℝ) = β * 4 ^ k
  hmB : (mB : ℝ) = b * 4 ^ k

namespace LowParams

variable {cs : LowConsts} {k : ℕ} (P : LowParams cs k)

/-- `p_x = δ/x`: the return probability at the box whose list has `xN` slots. -/
def p (_ : LowParams cs k) (x : ℝ) : ℝ := cs.δ / x

/-- `η_x = γ x^{-1/2} (βc)^{-1/4}`: the overlap at the box whose list has `xN` slots.  The two
choices equalise the costs `η_x √x` of a change (`η_mul_sqrt`). -/
def η (x : ℝ) : ℝ := cs.γ / (√x * √(√(P.β * P.c)))

/-- `π_x = r p_x`: the probability of ending on path 0 in the order whose last box has budget
`xN` after shortening. -/
def pi (x : ℝ) : ℝ := P.r * P.p x

/-- The ideal score `√(π_β π_c) η_β η_c`; the ideal mean of the score test is `score / 8`
(`[L2]` with `r_h = n`). -/
def score : ℝ := √(P.pi P.β * P.pi P.c) * P.η P.β * P.η P.c

/-! ### Basic consequences of the fields -/

lemma β_pos : 0 < P.β := lt_of_lt_of_le one_pos P.one_le_β

lemma one_le_c : 1 ≤ P.c := P.one_le_β.trans P.β_le_c

lemma c_pos : 0 < P.c := lt_of_lt_of_le one_pos P.one_le_c

lemma b_pos : 0 < P.b := by
  have h := P.c_pos
  rw [P.c_eq] at h
  exact pos_of_mul_pos_right h P.r_pos.le

lemma c_le_b : P.c ≤ P.b := by
  rw [P.c_eq]
  exact mul_le_of_le_one_left P.b_pos.le P.r_le

lemma β_le_b : P.β ≤ P.b := P.β_le_c.trans P.c_le_b

lemma one_le_b : 1 ≤ P.b := P.one_le_c.trans P.c_le_b

/-- `b = c/r`. -/
lemma b_eq : P.b = P.c / P.r := by
  rw [P.c_eq, mul_div_cancel_left₀ _ P.r_pos.ne']

/-- `r = c/b`. -/
lemma r_eq : P.r = P.c / P.b := by
  rw [P.c_eq, mul_div_cancel_right₀ _ P.b_pos.ne']

/-- `b ≤ N` (since `β ≥ 1`). -/
lemma b_le_N : P.b ≤ 4 ^ k :=
  (le_mul_of_one_le_left P.b_pos.le P.one_le_β).trans P.βb_le

include P in
/-- `n ≥ 2`, since `1 ≤ c ≤ αn/2 ≤ n/2`. -/
lemma two_le_n : (2:ℝ) ≤ 2 ^ k := by
  have h1 := P.one_le_c
  have h2 := P.c_le
  have h3 := cs.α_le_one
  have h4 : (0:ℝ) ≤ 2 ^ k := by positivity
  nlinarith

include P in
/-- `k ≥ 1` (from `two_le_n`). -/
lemma one_le_k : 1 ≤ k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · have h2 := P.two_le_n
    rw [h, pow_zero] at h2
    norm_num at h2
  · exact h

lemma mA_le_mB : P.mA ≤ P.mB := by
  have h : (P.mA : ℝ) ≤ P.mB := by
    rw [P.hmA, P.hmB]
    exact mul_le_mul_of_nonneg_right P.β_le_b (by positivity)
  exact_mod_cast h

lemma N_le_mA : (4:ℝ) ^ k ≤ P.mA := by
  rw [P.hmA]
  exact le_mul_of_one_le_left (by positivity) P.one_le_β

/-! ### The derived quantities -/

lemma p_pos {x : ℝ} (hx : 0 < x) : 0 < P.p x := div_pos cs.δ_pos hx

lemma p_le_one {x : ℝ} (hx : 1 ≤ x) : P.p x ≤ 1 :=
  div_le_one_of_le₀ (cs.δ_le_one.trans hx) (zero_le_one.trans hx)

lemma η_pos {x : ℝ} (hx : 0 < x) : 0 < P.η x :=
  div_pos cs.γ_pos (mul_pos (Real.sqrt_pos.2 hx)
    (Real.sqrt_pos.2 (Real.sqrt_pos.2 (mul_pos P.β_pos P.c_pos))))

lemma η_le_one {x : ℝ} (hx : 1 ≤ x) : P.η x ≤ 1 := by
  have h1 : 1 ≤ √x := Real.one_le_sqrt.2 hx
  have h2 : 1 ≤ √(√(P.β * P.c)) :=
    Real.one_le_sqrt.2 (Real.one_le_sqrt.2 (one_le_mul_of_one_le_of_one_le P.one_le_β P.one_le_c))
  have h3 : 1 ≤ √x * √(√(P.β * P.c)) := one_le_mul_of_one_le_of_one_le h1 h2
  exact div_le_one_of_le₀ (cs.γ_le_one.trans h3) (zero_le_one.trans h3)

lemma pi_pos {x : ℝ} (hx : 0 < x) : 0 < P.pi x := mul_pos P.r_pos (P.p_pos hx)

lemma pi_le_p {x : ℝ} (hx : 0 ≤ x) : P.pi x ≤ P.p x :=
  mul_le_of_le_one_left (div_nonneg cs.δ_pos.le hx) P.r_le

/-- `π_c = rδ/c = δ/b`: shortening does not change the path-0 probability of the longer box. -/
lemma pi_c_eq : P.pi P.c = cs.δ / P.b := by
  show P.r * (cs.δ / P.c) = cs.δ / P.b
  rw [P.c_eq, mul_div_assoc', mul_div_mul_left _ _ P.r_pos.ne']

lemma score_pos : 0 < P.score :=
  mul_pos (mul_pos (Real.sqrt_pos.2 (mul_pos (P.pi_pos P.β_pos) (P.pi_pos P.c_pos)))
    (P.η_pos P.β_pos)) (P.η_pos P.c_pos)

/-- `η_x √x = γ (βc)^{-1/4}`: a change costs the same at both boxes. -/
lemma η_mul_sqrt {x : ℝ} (hx : 0 < x) : P.η x * √x = cs.γ / √(√(P.β * P.c)) := by
  unfold η
  rw [mul_comm (√x), ← div_div, div_mul_cancel₀ _ (Real.sqrt_pos.2 hx).ne']

/-- `η_β η_c = γ²/(βc)`. -/
lemma η_mul_η : P.η P.β * P.η P.c = cs.γ ^ 2 / (P.β * P.c) := by
  have h0 : 0 ≤ P.β * P.c := (mul_pos P.β_pos P.c_pos).le
  have h1 : √P.β * √(√(P.β * P.c)) * (√P.c * √(√(P.β * P.c))) = P.β * P.c := by
    calc √P.β * √(√(P.β * P.c)) * (√P.c * √(√(P.β * P.c)))
        = √P.β * √P.c * (√(√(P.β * P.c)) * √(√(P.β * P.c))) := by ring
      _ = √(P.β * P.c) * √(P.β * P.c) := by
          rw [← Real.sqrt_mul P.β_pos.le, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
      _ = P.β * P.c := Real.mul_self_sqrt h0
  unfold η
  rw [div_mul_div_comm, h1, sq]

/-- `√(π_β π_c) = rδ/√(βc)`. -/
lemma sqrt_pi_mul_pi : √(P.pi P.β * P.pi P.c) = P.r * cs.δ / √(P.β * P.c) := by
  have h : P.pi P.β * P.pi P.c = (P.r * cs.δ) ^ 2 / (P.β * P.c) := by
    unfold pi p
    ring
  rw [h, Real.sqrt_div' _ (mul_pos P.β_pos P.c_pos).le,
    Real.sqrt_sq (mul_pos P.r_pos cs.δ_pos).le]

/-- The score is `rδγ²/(βc)^{3/2}`. -/
lemma score_eq : P.score = P.r * cs.δ * cs.γ ^ 2 / (P.β * P.c * √(P.β * P.c)) := by
  unfold score
  rw [mul_assoc, P.η_mul_η, P.sqrt_pi_mul_pi]
  ring

/-! ### The arithmetic of Lemma 9′ and of `[S4]` -/

/-- `unequal.tex`: the ideal score `√(π_β π_c) η_β η_c ≍ r/(βc)^{3/2}` is at least
`δγ²/(βb²)`, since `b ≥ c ≥ β` (so `r²β ≤ c`). -/
lemma base_score_ge : cs.δ * cs.γ ^ 2 / (P.β * P.b ^ 2) ≤ P.score := by
  have hβ := P.β_pos
  have hc := P.c_pos
  have hb := P.b_pos
  have hK : 0 < cs.δ * cs.γ ^ 2 * P.β * P.r * P.b :=
    mul_pos (mul_pos (mul_pos (mul_pos cs.δ_pos (pow_pos cs.γ_pos 2)) hβ) P.r_pos) hb
  have hs0 : 0 < √(P.β * P.c) := Real.sqrt_pos.2 (mul_pos hβ hc)
  -- `√(βc) ≤ b`, since `β ≤ b` and `c ≤ b`
  have hs : √(P.β * P.c) ≤ P.b := by
    rw [Real.sqrt_le_left hb.le, sq]
    exact mul_le_mul P.β_le_b P.c_le_b hc.le hb.le
  rw [P.score_eq, div_le_div_iff₀ (mul_pos hβ (pow_pos hb 2)) (mul_pos (mul_pos hβ hc) hs0)]
  calc cs.δ * cs.γ ^ 2 * (P.β * P.c * √(P.β * P.c))
      = cs.δ * cs.γ ^ 2 * P.β * P.r * P.b * √(P.β * P.c) := by
        rw [P.c_eq]
        ring
    _ ≤ cs.δ * cs.γ ^ 2 * P.β * P.r * P.b * P.b := mul_le_mul_of_nonneg_left hs hK.le
    _ = P.r * cs.δ * cs.γ ^ 2 * (P.β * P.b ^ 2) := by ring

/-- The accuracies are inverse polynomial in `n`: `δ/N ≤ π_x` for `x ∈ {β, c}` (uses `b ≤ N`
and `βb ≤ N ≤ cN`). -/
lemma δ_div_N_le_pi {x : ℝ} (hx : x = P.β ∨ x = P.c) : cs.δ / 4 ^ k ≤ P.pi x := by
  have hN : (0:ℝ) < 4 ^ k := by positivity
  rcases hx with rfl | rfl
  · -- `β ≤ rN`, since `βb ≤ N ≤ cN = rbN`
    have h1 : P.β * P.b ≤ P.r * 4 ^ k * P.b :=
      calc P.β * P.b ≤ 4 ^ k := P.βb_le
        _ ≤ P.c * 4 ^ k := le_mul_of_one_le_left hN.le P.one_le_c
        _ = P.r * 4 ^ k * P.b := by
          rw [P.c_eq]
          ring
    have h2 : P.β ≤ P.r * 4 ^ k := le_of_mul_le_mul_right h1 P.b_pos
    show cs.δ / 4 ^ k ≤ P.r * (cs.δ / P.β)
    rw [mul_div_assoc', div_le_div_iff₀ hN P.β_pos]
    calc cs.δ * P.β ≤ cs.δ * (P.r * 4 ^ k) := mul_le_mul_of_nonneg_left h2 cs.δ_pos.le
      _ = P.r * cs.δ * 4 ^ k := by ring
  · rw [P.pi_c_eq]
    exact div_le_div_of_nonneg_left cs.δ_pos.le P.b_pos P.b_le_N

/-- Expected successful returns (`app:derivlow` in the two-list form): `m_A p_β = δN` at the
smaller box and `r m_B p_c = δN` at the larger box. -/
lemma expected_successes :
    (P.mA : ℝ) * P.p P.β = cs.δ * 4 ^ k ∧ P.r * P.mB * P.p P.c = cs.δ * 4 ^ k := by
  constructor
  · calc (P.mA : ℝ) * P.p P.β = cs.δ / P.β * P.β * 4 ^ k := by
          rw [P.hmA]
          unfold p
          ring
      _ = cs.δ * 4 ^ k := by rw [div_mul_cancel₀ _ P.β_pos.ne']
  · calc P.r * P.mB * P.p P.c = cs.δ / P.c * P.c * 4 ^ k := by
          rw [P.hmB]
          unfold p
          rw [P.c_eq]
          ring
      _ = cs.δ * 4 ^ k := by rw [div_mul_cancel₀ _ P.c_pos.ne']

/-- Expected active calls of box `B`: `r m_B = cN` (the activation strings with more than
`3cN/2` active calls are discarded). -/
lemma expected_active : P.r * P.mB = P.c * 4 ^ k := by
  rw [P.hmB, P.c_eq]
  ring

/-- `[L27](5)`: `1/(βb²) ≤ r²/(x²y)` for `(x, y) ∈ {(β, c), (c, β)}`. -/
lemma final_ratio {x y : ℝ} (h : (x, y) = (P.β, P.c) ∨ (x, y) = (P.c, P.β)) :
    1 / (P.β * P.b ^ 2) ≤ P.r ^ 2 / (x ^ 2 * y) := by
  have hβ := P.β_pos
  have hc := P.c_pos
  have hD : 0 < P.β * P.b ^ 2 := mul_pos hβ (pow_pos P.b_pos 2)
  -- `r² βb² = βc²`, since `c = rb`
  have e : P.r ^ 2 * (P.β * P.b ^ 2) = P.β * P.c ^ 2 := by
    rw [P.c_eq]
    ring
  rcases h with h | h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [div_le_div_iff₀ hD (mul_pos (pow_pos hβ 2) hc), one_mul, e]
    calc P.β ^ 2 * P.c = P.β * P.c * P.β := by ring
      _ ≤ P.β * P.c * P.c := mul_le_mul_of_nonneg_left P.β_le_c (mul_pos hβ hc).le
      _ = P.β * P.c ^ 2 := by ring
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [div_le_div_iff₀ hD (mul_pos (pow_pos hc 2) hβ), one_mul, e]
    exact le_of_eq (by ring)

/-- `π_x²/y ≥ δ²/(βb²)` for `(x, y) ∈ {(β, c), (c, β)}` (`final_ratio` times `δ²`). -/
lemma pi_sq_div_ge {x y : ℝ} (h : (x, y) = (P.β, P.c) ∨ (x, y) = (P.c, P.β)) :
    cs.δ ^ 2 / (P.β * P.b ^ 2) ≤ P.pi x ^ 2 / y := by
  have h1 := P.final_ratio h
  have h2 : P.pi x ^ 2 / y = cs.δ ^ 2 * (P.r ^ 2 / (x ^ 2 * y)) := by
    unfold pi p
    ring
  rw [h2, show cs.δ ^ 2 / (P.β * P.b ^ 2) = cs.δ ^ 2 * (1 / (P.β * P.b ^ 2)) by ring]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

/-- The arithmetic end of `[L27]` and `[S4]`.  Suppose that whenever `ε ≤ c₀ · score`, some
order (last box budget `x`, other box `y`) has `π_x ≤ A √(yε)` (Lemma 9′ gives a test with mean
`≥ κ π_x` and norms `≤ C √y`, and the backward bound gives `κ π_x ≤ 4C √(yε)`, so
`A = 4C/κ`).  Then `ε ≥ min(c₀δγ², δ²/A²)/(βb²)`. -/
lemma regime_low_arith {A c₀ ε : ℝ} (hA : 0 < A) (hc₀ : 0 ≤ c₀) (hε : 0 ≤ ε)
    (h : ε ≤ c₀ * P.score → ∃ x y : ℝ, ((x, y) = (P.β, P.c) ∨ (x, y) = (P.c, P.β)) ∧
      P.pi x ≤ A * √(y * ε)) :
    min (c₀ * cs.δ * cs.γ ^ 2) (cs.δ ^ 2 / A ^ 2) / (P.β * P.b ^ 2) ≤ ε := by
  have hD : 0 < P.β * P.b ^ 2 := mul_pos P.β_pos (pow_pos P.b_pos 2)
  by_cases hcase : ε ≤ c₀ * P.score
  · -- small `ε`: some order has `π_x ≤ A √(yε)`, so `δ²/(βb²) ≤ π_x²/y ≤ A²ε`
    obtain ⟨x, y, hxy, hpi⟩ := h hcase
    have hpos : 0 < x ∧ 0 < y := by
      rcases hxy with h' | h'
      · simp only [Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact ⟨P.β_pos, P.c_pos⟩
      · simp only [Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact ⟨P.c_pos, P.β_pos⟩
    have hA2 : 0 < A ^ 2 := pow_pos hA 2
    have h2 : P.pi x ^ 2 ≤ A ^ 2 * (y * ε) :=
      calc P.pi x ^ 2 ≤ (A * √(y * ε)) ^ 2 := pow_le_pow_left₀ (P.pi_pos hpos.1).le hpi 2
        _ = A ^ 2 * (y * ε) := by rw [mul_pow, Real.sq_sqrt (mul_nonneg hpos.2.le hε)]
    have h3 : P.pi x ^ 2 / y ≤ A ^ 2 * ε := by
      rw [div_le_iff₀ hpos.2]
      calc P.pi x ^ 2 ≤ A ^ 2 * (y * ε) := h2
        _ = A ^ 2 * ε * y := by ring
    calc min (c₀ * cs.δ * cs.γ ^ 2) (cs.δ ^ 2 / A ^ 2) / (P.β * P.b ^ 2)
        ≤ cs.δ ^ 2 / A ^ 2 / (P.β * P.b ^ 2) :=
          div_le_div_of_nonneg_right (min_le_right _ _) hD.le
      _ = cs.δ ^ 2 / (P.β * P.b ^ 2) / A ^ 2 := div_right_comm _ _ _
      _ ≤ A ^ 2 * ε / A ^ 2 :=
          div_le_div_of_nonneg_right ((P.pi_sq_div_ge hxy).trans h3) hA2.le
      _ = ε := mul_div_cancel_left₀ ε hA2.ne'
  · -- large `ε`: `ε > c₀ · score ≥ c₀ δγ²/(βb²)`
    calc min (c₀ * cs.δ * cs.γ ^ 2) (cs.δ ^ 2 / A ^ 2) / (P.β * P.b ^ 2)
        ≤ c₀ * cs.δ * cs.γ ^ 2 / (P.β * P.b ^ 2) :=
          div_le_div_of_nonneg_right (min_le_left _ _) hD.le
      _ = c₀ * (cs.δ * cs.γ ^ 2 / (P.β * P.b ^ 2)) := by ring
      _ ≤ c₀ * P.score := mul_le_mul_of_nonneg_left P.base_score_ge hc₀
      _ ≤ ε := (not_le.mp hcase).le

end LowParams

/-! ### Equal budgets and the regime-1 choice -/

namespace LowParams

variable {cs : LowConsts} {k : ℕ}

/-- Equal budgets (the paper's Lemma 9, lower-bound outline C29): `β = c = b`, `r = 1` and
`m_A = m_B = m = bN`, for `1 ≤ b ≤ αn/2`.  Then `p = δ/b`, `η = γ/b` and
`score = pη² = δγ²/b³`. -/
def equal (cs : LowConsts) (k : ℕ) (b : ℝ) (m : ℕ) (hb : 1 ≤ b)
    (hbα : b ≤ cs.α * 2 ^ k / 2) (hm : (m : ℝ) = b * 4 ^ k) : LowParams cs k where
  β := b
  c := b
  r := 1
  b := b
  mA := m
  mB := m
  one_le_β := hb
  β_le_c := le_rfl
  c_le := hbα
  r_pos := one_pos
  r_le := le_rfl
  c_eq := (one_mul b).symm
  βb_le := by
    have h4 : (4:ℝ) ^ k = 2 ^ k * 2 ^ k := by
      rw [← mul_pow]
      norm_num
    have h2 : (0:ℝ) ≤ 2 ^ k := by positivity
    have hα := cs.α_le_one
    have h1 : b ≤ 2 ^ k / 2 := hbα.trans (by nlinarith)
    rw [h4]
    nlinarith [mul_le_mul h1 h1 (by linarith) (by linarith)]
  hmA := hm
  hmB := hm

section equal

variable {b : ℝ} {m : ℕ} {hb : 1 ≤ b} {hbα : b ≤ cs.α * 2 ^ k / 2} {hm : (m : ℝ) = b * 4 ^ k}

@[simp] lemma equal_β : (equal cs k b m hb hbα hm).β = b := rfl

@[simp] lemma equal_c : (equal cs k b m hb hbα hm).c = b := rfl

@[simp] lemma equal_r : (equal cs k b m hb hbα hm).r = 1 := rfl

@[simp] lemma equal_b : (equal cs k b m hb hbα hm).b = b := rfl

@[simp] lemma equal_mA : (equal cs k b m hb hbα hm).mA = m := rfl

@[simp] lemma equal_mB : (equal cs k b m hb hbα hm).mB = m := rfl

/-- Equal budgets: `π_x = p_x = δ/x`. -/
lemma equal_pi (x : ℝ) : (equal cs k b m hb hbα hm).pi x = cs.δ / x := by
  show 1 * (cs.δ / x) = cs.δ / x
  exact one_mul _

/-- Equal budgets: `η = γ/b`. -/
lemma equal_η : (equal cs k b m hb hbα hm).η b = cs.γ / b := by
  show cs.γ / (√b * √(√(b * b))) = cs.γ / b
  rw [Real.sqrt_mul_self (show (0:ℝ) ≤ b by linarith),
    Real.mul_self_sqrt (show (0:ℝ) ≤ b by linarith)]

/-- Equal budgets: `score = pη² = δγ²/b³` (the bound `ε ≤ c₀ δγ²/b³` of Lemma 9). -/
lemma equal_score : (equal cs k b m hb hbα hm).score = cs.δ * cs.γ ^ 2 / b ^ 3 := by
  have hb0 : (0:ℝ) ≤ b := zero_le_one.trans hb
  show √((equal cs k b m hb hbα hm).pi b * (equal cs k b m hb hbα hm).pi b) *
      (equal cs k b m hb hbα hm).η b * (equal cs k b m hb hbα hm).η b = cs.δ * cs.γ ^ 2 / b ^ 3
  rw [equal_pi, equal_η, Real.sqrt_mul_self (div_nonneg cs.δ_pos.le hb0)]
  ring

end equal

/-- `[S4]`: the regime-1 parameters for padded lists `βN ≤ bN` with `β ≤ αn/2` and `βb ≤ N`:
`c = min(b, αn/2)` and `r = c/b`. -/
def ofLists (cs : LowConsts) (k : ℕ) (β b : ℝ) (mA mB : ℕ) (hβ : 1 ≤ β) (hβb : β ≤ b)
    (hβα : β ≤ cs.α * 2 ^ k / 2) (hN : β * b ≤ 4 ^ k) (hmA : (mA : ℝ) = β * 4 ^ k)
    (hmB : (mB : ℝ) = b * 4 ^ k) : LowParams cs k where
  β := β
  c := min b (cs.α * 2 ^ k / 2)
  r := min b (cs.α * 2 ^ k / 2) / b
  b := b
  mA := mA
  mB := mB
  one_le_β := hβ
  β_le_c := le_min hβb hβα
  c_le := min_le_right _ _
  r_pos := div_pos (lt_of_lt_of_le one_pos (hβ.trans (le_min hβb hβα)))
    (lt_of_lt_of_le one_pos (hβ.trans hβb))
  r_le := div_le_one_of_le₀ (min_le_left _ _) (zero_le_one.trans (hβ.trans hβb))
  c_eq := (div_mul_cancel₀ _ (lt_of_lt_of_le one_pos (hβ.trans hβb)).ne').symm
  βb_le := hN
  hmA := hmA
  hmB := hmB

section ofLists

variable {β b : ℝ} {mA mB : ℕ} {hβ : 1 ≤ β} {hβb : β ≤ b} {hβα : β ≤ cs.α * 2 ^ k / 2}
  {hN : β * b ≤ 4 ^ k} {hmA : (mA : ℝ) = β * 4 ^ k} {hmB : (mB : ℝ) = b * 4 ^ k}

@[simp] lemma ofLists_β : (ofLists cs k β b mA mB hβ hβb hβα hN hmA hmB).β = β := rfl

@[simp] lemma ofLists_b : (ofLists cs k β b mA mB hβ hβb hβα hN hmA hmB).b = b := rfl

@[simp] lemma ofLists_c :
    (ofLists cs k β b mA mB hβ hβb hβα hN hmA hmB).c = min b (cs.α * 2 ^ k / 2) := rfl

@[simp] lemma ofLists_r :
    (ofLists cs k β b mA mB hβ hβb hβα hN hmA hmB).r = min b (cs.α * 2 ^ k / 2) / b := rfl

@[simp] lemma ofLists_mA : (ofLists cs k β b mA mB hβ hβb hβα hN hmA hmB).mA = mA := rfl

@[simp] lemma ofLists_mB : (ofLists cs k β b mA mB hβ hβb hβα hN hmA hmB).mB = mB := rfl

end ofLists

end LowParams

end

end TC
end Indefinite
