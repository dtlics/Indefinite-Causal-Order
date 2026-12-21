import Indefinite.TCParamsA

/-!
# The parameters of the two lower-bound regimes (`TCParams`)

Tier C shared module, wave 1; it imports only Mathlib, through `TCParamsA` (its first half, the
low range, split off for size).  Consumers import `TCParams`.  Everything here is real
arithmetic.

**Paper.** Appendix F (`app:separate`, `sections/unequal.tex`): "When the longer list can be
shortened" (regime 1, Lemma 9′; in `TCParamsA`) and "When the longer list supports sampling"
(regime 2, Lemma 10′: `m = bN`, `ℓ = βN`, `p = δ/(βb)`, `mp ≤ δ min(b,N)`, `pb ≤ δ`).  These
generalise the parameters of Appendix B (`sections/force.tex`): `sec:both` (Lemma 9,
`lem:locations`: `p = δ/b`, `η = γ/b`) and `sec:follow` (Lemma 10, `lem:adaptive`: `p = δ/b²`).

**Plan.** Tier C outline 3.3 (`TC.LowParams`, `TC.HighParams`) and Part 5.1, row
`TCParams`; the source plan lower-bound appendix outline §5.3 `LAppParamsLow` (in `TCParamsA`),
§5.4 `LAppParamsHigh`, Part 1.D (parameters), 1.E (`[S5]`) and 1.F (order of the constants);
lower-bound outline C33, C41 (equal budgets).

## Conventions

* `n = 2^k` is the data dimension and `N = n² = 4^k`, written as real powers `(2:ℝ)^k` and
  `(4:ℝ)^k`, as in the interface `Prop`s (`TCInterfaces`, `TCLowerProps`).
* The absolute constants are bundled (`LowConsts`, `HighConsts`) and are a *parameter* of the
  structures (`LowParams cs k`, `HighParams cs k`): the producer of Lemma 9′ / Lemma 10′ chooses
  them once, and the interface `Prop`s quantify them existentially
  (`∃ cs, … ∀ P : HighParams cs k`).
* `λ` is a Lean keyword, so the weight constant `λ` is spelled `lam`; the probability `π_x` of
  the low range is spelled `pi`.

## Low range (`TCParamsA`)

`LowConsts`; `LowParams cs k` with `p`, `η`, `pi`, `score`; the lemmas `base_score_ge`,
`δ_div_N_le_pi`, `expected_successes`, `expected_active`, `final_ratio`, `pi_sq_div_ge`,
`regime_low_arith`; the constructors `LowParams.equal` (equal budgets `β = c = b`, `r = 1`) and
`LowParams.ofLists` (`[S4]`: `c = min(b, αn/2)`, `r = c/b`).

## High range: Lemma 10′ (`[H30]`, `[H34]`), regime 2 of Theorem 6 (`[S5]`)

* `HighConsts`: `δ ∈ (0, 1/2]` and the sampling constants `λ, K, u > 0` (`[H7]`, `[H9]`,
  `[H25]`); only `δ` enters the families.
* `HighParams cs k`: after renaming, box `A` is the longer list of `m = bN` slots and carries the
  marks; box `B` has `ℓ = βN` slots; `n ≤ b`, `N ≤ βb`, `1 ≤ β ≤ b`.  The mark probability is
  `p = δ/(βb)`; `T₀ = bn`, `a = λ/T₀` and `κ = 1 - 1/N` are the sampling quantities of Def D.4.
* `mp_le`, `pb_le`, `m_le_b_cube`, `min_ratio` (`[H34]`), and `regime_high_arith`, `h34_arith`,
  the arithmetic end of `[H34]`.
* `HighParams.equal`: equal budgets `β = b` (the paper's Lemma 10: `p = δ/b²`, `pb = δ/b`,
  `βb² = b³`, and `TCParamsAux.mul_sqrt_self_eq_rpow`: `b√b = b^{3/2}`).
  `HighParams.pad`: the padding `β' = max(β, n)`, `b' = max(b, n)` of `[S5]` (a protocol with at
  most `ℓ ≤ ℓ'` and `m ≤ m'` calls has at most `ℓ'` and `m'` calls).
-/

namespace Indefinite
namespace TC

noncomputable section

namespace TCParamsAux

/-- `b √b = b^{3/2}` for `b ≥ 0`: the norm scale `b √β` of Lemma 10′ at `β = b` is the scale
`b^{3/2}` of Lemmas 4 and 10. -/
lemma mul_sqrt_self_eq_rpow {b : ℝ} (hb : 0 ≤ b) : b * √b = b ^ ((3:ℝ) / 2) := by
  rcases hb.eq_or_lt with h | h
  · rw [← h, Real.sqrt_zero, zero_mul, Real.zero_rpow (by norm_num)]
  · rw [Real.sqrt_eq_rpow, show (3:ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add h,
      Real.rpow_one]

end TCParamsAux

/-! ## High range -/

/-- The constants of the high range (LApp 1.D, 1.F): the mark scale `δ ∈ (0, 1/2]` and the
sampling constants `λ` (`lam`, `a = λ/T₀`), `K` (the good-sample level of `[H9]`) and `u` (the
tail level of `[H25]`), all positive.  Only `δ` enters the families (`p = δ/(βb) ≤ 1/2`); the
producer of Lemma 10′ chooses `λ ≤ λ_*(δ)`, `K ≥ K₀` and `u ≥ u₀`. -/
structure HighConsts where
  /-- `δ`: the mark probability is `p = δ/(βb)`. -/
  δ : ℝ
  /-- `λ`: the sampling weights use `a = λ/T₀`. -/
  lam : ℝ
  /-- `K`: the good-sample level of `[H9]`. -/
  K : ℝ
  /-- `u`: the tail level of `[H25]`. -/
  u : ℝ
  δ_pos : 0 < δ
  δ_le_half : δ ≤ 1 / 2
  lam_pos : 0 < lam
  K_pos : 0 < K
  u_pos : 0 < u

/-- The two-list parameters of the high range (LApp §5.4 `HighParams` and 1.D; `unequal.tex`,
"When the longer list supports sampling"), for `n = 2^k` and `N = 4^k`.  After renaming, box
`A` is the longer list of `m = bN` slots and carries the marks; box `B` has `ℓ = βN` slots.
Equal budgets are `β = b` (`HighParams.equal`). -/
structure HighParams (cs : HighConsts) (k : ℕ) where
  /-- `β`: box `B` (the shorter list) has `βN` slots. -/
  β : ℝ
  /-- `b`: box `A` (the longer, marked list) has `bN` slots. -/
  b : ℝ
  /-- `m = bN`, the number of slots of box `A`. -/
  m : ℕ
  /-- `ℓ = βN`, the number of slots of box `B`. -/
  ℓ : ℕ
  n_le_b : (2:ℝ) ^ k ≤ b
  N_le_βb : (4:ℝ) ^ k ≤ β * b
  one_le_β : 1 ≤ β
  β_le_b : β ≤ b
  hm : (m : ℝ) = b * 4 ^ k
  hℓ : (ℓ : ℝ) = β * 4 ^ k

namespace HighParams

variable {cs : HighConsts} {k : ℕ} (P : HighParams cs k)

/-- `p = δ/(βb)`: the probability of a mark on the outward path at `A`. -/
def p : ℝ := cs.δ / (P.β * P.b)

/-- `T₀ = bn = m/n`: the sampling scale of Def D.4. -/
def T₀ : ℝ := P.b * 2 ^ k

/-- `a = λ/T₀`: the weight of a shadow estimate in `C_i = (I + a S_i)⁻¹`. -/
def a : ℝ := cs.lam / P.T₀

/-- `κ = 1 - 1/N`: the calibration constant of `eq:calibration`. -/
def κ (_ : HighParams cs k) : ℝ := 1 - 1 / (4:ℝ) ^ k

/-! ### Basic consequences of the fields -/

lemma β_pos : 0 < P.β := lt_of_lt_of_le one_pos P.one_le_β

lemma one_le_b : 1 ≤ P.b := P.one_le_β.trans P.β_le_b

lemma b_pos : 0 < P.b := lt_of_lt_of_le one_pos P.one_le_b

lemma one_le_βb : 1 ≤ P.β * P.b := one_le_mul_of_one_le_of_one_le P.one_le_β P.one_le_b

lemma p_pos : 0 < P.p := div_pos cs.δ_pos (mul_pos P.β_pos P.b_pos)

lemma p_le_δ : P.p ≤ cs.δ := div_le_self cs.δ_pos.le P.one_le_βb

lemma p_le_half : P.p ≤ 1 / 2 := P.p_le_δ.trans cs.δ_le_half

lemma half_le_one_sub_p : 1 / 2 ≤ 1 - P.p := by
  linarith [P.p_le_half]

lemma N_le_ℓ : (4:ℝ) ^ k ≤ P.ℓ := by
  rw [P.hℓ]
  exact le_mul_of_one_le_left (by positivity) P.one_le_β

lemma ℓ_le_m : P.ℓ ≤ P.m := by
  have h : (P.ℓ : ℝ) ≤ P.m := by
    rw [P.hℓ, P.hm]
    exact mul_le_mul_of_nonneg_right P.β_le_b (by positivity)
  exact_mod_cast h

/-- `N ≤ b²` (since `n ≤ b`). -/
lemma N_le_b_sq : (4:ℝ) ^ k ≤ P.b ^ 2 := by
  rw [TCParamsAux.four_pow_eq_sq]
  exact pow_le_pow_left₀ (by positivity) P.n_le_b 2

lemma T₀_pos : 0 < P.T₀ := mul_pos P.b_pos (by positivity)

lemma a_pos : 0 < P.a := div_pos cs.lam_pos P.T₀_pos

/-- `T₀ = m/n`. -/
lemma T₀_eq : P.T₀ = P.m / 2 ^ k := by
  have h2 : (2:ℝ) ^ k ≠ 0 := by positivity
  rw [P.hm, TCParamsAux.four_pow_eq_sq, eq_div_iff h2]
  unfold T₀
  ring

/-- `N ≤ T₀` (uses `b ≥ n`). -/
lemma N_le_T₀ : (4:ℝ) ^ k ≤ P.T₀ := by
  rw [TCParamsAux.four_pow_eq_sq, sq]
  exact mul_le_mul_of_nonneg_right P.n_le_b (by positivity)

lemma κ_nonneg : 0 ≤ P.κ :=
  sub_nonneg.2 (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))

lemma κ_lt_one : P.κ < 1 := sub_lt_self 1 (by positivity)

/-! ### The arithmetic of Lemma 10′ and of `[H34]` -/

/-- `p/b = δ/(βb²)`. -/
lemma p_div_b : P.p / P.b = cs.δ / (P.β * P.b ^ 2) := by
  unfold p
  rw [div_div, mul_assoc, ← sq]

/-- `mp = δN/β`. -/
lemma mp_eq : (P.m : ℝ) * P.p = cs.δ * 4 ^ k / P.β := by
  rw [P.hm]
  unfold p
  rw [mul_div_assoc', div_eq_div_iff (mul_pos P.β_pos P.b_pos).ne' P.β_pos.ne']
  ring

/-- `unequal.tex`: the mark argument uses only `mp ≤ δ min(b, N)` and `pb ≤ δ`. -/
lemma mp_le : (P.m : ℝ) * P.p ≤ cs.δ * min P.b (4 ^ k) := by
  rw [P.mp_eq, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) cs.δ_pos.le
  · rw [div_le_iff₀ P.β_pos, mul_comm P.b P.β]
    exact P.N_le_βb
  · exact div_le_self (by positivity) P.one_le_β

/-- `pb = δ/β ≤ δ`. -/
lemma pb_le : P.p * P.b ≤ cs.δ := by
  unfold p
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ P.b_pos.ne']
  exact div_le_self cs.δ_pos.le P.one_le_β

/-- `m ≤ b³`, since `N ≤ b²`: the bad-sample masses `poly(m) e^{-cb}` stay negligible. -/
lemma m_le_b_cube : (P.m : ℝ) ≤ P.b ^ 3 :=
  calc (P.m : ℝ) = P.b * 4 ^ k := P.hm
    _ ≤ P.b * P.b ^ 2 := mul_le_mul_of_nonneg_left P.N_le_b_sq P.b_pos.le
    _ = P.b ^ 3 := by ring

/-- `[H34]`: `min(p/b, 1/(βb²)) = δ/(βb²)` (uses `δ ≤ 1`). -/
lemma min_ratio : min (P.p / P.b) (1 / (P.β * P.b ^ 2)) = cs.δ / (P.β * P.b ^ 2) := by
  rw [P.p_div_b]
  exact min_eq_left (div_le_div_of_nonneg_right (by linarith [cs.δ_le_half])
    (mul_pos P.β_pos (pow_pos P.b_pos 2)).le)

/-- The arithmetic end of `[H34]`: if `1 ≤ A (√(b/p) + b√β) √ε`, then
`ε ≥ min(p/b, 1/(βb²))/(4A²) = δ/(4A²βb²)` (whichever of the two terms dominates). -/
lemma regime_high_arith {A ε : ℝ} (hA : 0 < A) (hε : 0 ≤ ε)
    (h : 1 ≤ A * (√(P.b / P.p) + P.b * √P.β) * √ε) :
    cs.δ / (4 * A ^ 2) / (P.β * P.b ^ 2) ≤ ε := by
  have hb := P.b_pos
  have hβ := P.β_pos
  have hp := P.p_pos
  have hδ := cs.δ_pos
  have hD : 0 < P.β * P.b ^ 2 := mul_pos hβ (pow_pos hb 2)
  have hA2 : 0 < A ^ 2 := pow_pos hA 2
  -- `b/p = βb²/δ`
  have hbp : P.b / P.p = P.β * P.b ^ 2 / cs.δ := by
    unfold p
    rw [div_div_eq_mul_div]
    ring
  have hu : √(P.b / P.p) ^ 2 = P.β * P.b ^ 2 / cs.δ := by
    rw [Real.sq_sqrt (div_nonneg hb.le hp.le), hbp]
  have hv : √P.β ^ 2 = P.β := Real.sq_sqrt hβ.le
  have hs : √ε ^ 2 = ε := Real.sq_sqrt hε
  rw [div_div, div_le_iff₀ (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) hA2) hD)]
  -- one of the two terms `A √(b/p) √ε` and `A b√β √ε` is at least `1/2`
  rcases le_or_gt (1 / 2) (A * √(P.b / P.p) * √ε) with hU | hU
  · have hU2 : (1 / 2) ^ 2 ≤ (A * √(P.b / P.p) * √ε) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hU 2
    rw [show (A * √(P.b / P.p) * √ε) ^ 2 = A ^ 2 * √(P.b / P.p) ^ 2 * √ε ^ 2 by ring, hu, hs,
      show A ^ 2 * (P.β * P.b ^ 2 / cs.δ) * ε = A ^ 2 * (P.β * P.b ^ 2) * ε / cs.δ by ring,
      le_div_iff₀ hδ] at hU2
    calc cs.δ = 4 * ((1 / 2) ^ 2 * cs.δ) := by ring
      _ ≤ 4 * (A ^ 2 * (P.β * P.b ^ 2) * ε) := mul_le_mul_of_nonneg_left hU2 (by norm_num)
      _ = ε * (4 * A ^ 2 * (P.β * P.b ^ 2)) := by ring
  · have hV : 1 / 2 ≤ A * (P.b * √P.β) * √ε := by
      have e : A * (√(P.b / P.p) + P.b * √P.β) * √ε =
          A * √(P.b / P.p) * √ε + A * (P.b * √P.β) * √ε := by ring
      linarith
    have hV2 : (1 / 2) ^ 2 ≤ (A * (P.b * √P.β) * √ε) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hV 2
    rw [show (A * (P.b * √P.β) * √ε) ^ 2 = A ^ 2 * P.b ^ 2 * √P.β ^ 2 * √ε ^ 2 by ring, hv,
      hs] at hV2
    have hδ1 : cs.δ ≤ 1 := by linarith [cs.δ_le_half]
    calc cs.δ ≤ 1 := hδ1
      _ = 4 * (1 / 2) ^ 2 := by norm_num
      _ ≤ 4 * (A ^ 2 * P.b ^ 2 * P.β * ε) := mul_le_mul_of_nonneg_left hV2 (by norm_num)
      _ = ε * (4 * A ^ 2 * (P.β * P.b ^ 2)) := by ring

/-- `[H34]` in the paper's form: `eq:phase` and `[H33]` give
`(1 - p)(1/2 - A√(bε/p)) ≤ A b√β √ε`, hence `ε ≥ δ/(64A²βb²)` (uses `1 - p ≥ 1/2`). -/
lemma h34_arith {A ε : ℝ} (hA : 0 < A) (hε : 0 ≤ ε)
    (h : (1 - P.p) * (1 / 2 - A * √(P.b * ε / P.p)) ≤ A * (P.b * √P.β) * √ε) :
    cs.δ / (64 * A ^ 2) / (P.β * P.b ^ 2) ≤ ε := by
  have hb := P.b_pos
  have hβ := P.β_pos
  have hp := P.p_pos
  have hδ := cs.δ_pos
  have hD : 0 < P.β * P.b ^ 2 := mul_pos hβ (pow_pos hb 2)
  have hA2 : 0 < A ^ 2 := pow_pos hA 2
  rw [div_div, div_le_iff₀ (mul_pos (mul_pos (by norm_num : (0:ℝ) < 64) hA2) hD)]
  by_contra hlt
  -- if `64 A² βb² ε < δ`, both `A √(bε/p)` and `A b√β √ε` are below `1/8`
  have hlt' : ε * (64 * A ^ 2 * (P.β * P.b ^ 2)) < cs.δ := not_le.mp hlt
  have hX : P.b * ε / P.p = P.β * P.b ^ 2 * ε / cs.δ := by
    unfold p
    rw [div_div_eq_mul_div]
    ring
  have h1 : A * √(P.b * ε / P.p) < 1 / 8 := by
    have hsq : (A * √(P.b * ε / P.p)) ^ 2 < (1 / 8) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hb.le hε) hp.le), hX, mul_div_assoc',
        div_lt_iff₀ hδ, show ((1:ℝ) / 8) ^ 2 = 1 / 64 by norm_num]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have h2 : A * (P.b * √P.β) * √ε < 1 / 8 := by
    have hsq : (A * (P.b * √P.β) * √ε) ^ 2 < (1 / 8) ^ 2 := by
      rw [show (A * (P.b * √P.β) * √ε) ^ 2 = A ^ 2 * P.b ^ 2 * √P.β ^ 2 * √ε ^ 2 by ring,
        Real.sq_sqrt hβ.le, Real.sq_sqrt hε, show ((1:ℝ) / 8) ^ 2 = 1 / 64 by norm_num]
      linarith [cs.δ_le_half]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  -- then the left side is at least `(1/2)(3/8) = 3/16 > 1/8`, a contradiction
  have hq := P.half_le_one_sub_p
  have hY : 3 / 8 < 1 / 2 - A * √(P.b * ε / P.p) := by linarith
  have h3 : 1 / 2 * (3 / 8) ≤ (1 - P.p) * (1 / 2 - A * √(P.b * ε / P.p)) :=
    mul_le_mul hq hY.le (by norm_num) (by linarith)
  exact absurd (h3.trans (h.trans h2.le)) (by norm_num)

end HighParams

/-! ### Equal budgets and padding -/

namespace HighParams

variable {cs : HighConsts} {k : ℕ}

/-- Equal budgets (the paper's Lemma 10, lower-bound outline C33, C41): `β = b` and `ℓ = m = bN`
for `b ≥ n`.  Then `p = δ/b²`, `pb = δ/b` and `βb² = b³`. -/
def equal (cs : HighConsts) (k : ℕ) (b : ℝ) (m : ℕ) (hb : (2:ℝ) ^ k ≤ b)
    (hm : (m : ℝ) = b * 4 ^ k) : HighParams cs k where
  β := b
  b := b
  m := m
  ℓ := m
  n_le_b := hb
  N_le_βb := by
    rw [TCParamsAux.four_pow_eq_sq, sq]
    exact mul_le_mul hb hb (by positivity) ((by positivity : (0:ℝ) ≤ 2 ^ k).trans hb)
  one_le_β := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hb
  β_le_b := le_rfl
  hm := hm
  hℓ := hm

section equal

variable {b : ℝ} {m : ℕ} {hb : (2:ℝ) ^ k ≤ b} {hm : (m : ℝ) = b * 4 ^ k}

@[simp] lemma equal_β : (equal cs k b m hb hm).β = b := rfl

@[simp] lemma equal_b : (equal cs k b m hb hm).b = b := rfl

@[simp] lemma equal_m : (equal cs k b m hb hm).m = m := rfl

@[simp] lemma equal_ℓ : (equal cs k b m hb hm).ℓ = m := rfl

/-- Equal budgets: `p = δ/b²`. -/
lemma equal_p : (equal cs k b m hb hm).p = cs.δ / b ^ 2 := by
  show cs.δ / (b * b) = cs.δ / b ^ 2
  rw [sq]

/-- Equal budgets: `pb = δ/b` (the `W` norm `C√(pb)` of Lemma 10 is `C√(δ/b)`). -/
lemma equal_pb : (equal cs k b m hb hm).p * b = cs.δ / b := by
  have hb0 : (0:ℝ) < b := lt_of_lt_of_le (by positivity) hb
  rw [equal_p, sq, div_mul_eq_mul_div, mul_div_mul_right _ _ hb0.ne']

/-- Equal budgets: `βb² = b³` (the bound `ε ≤ c₀/b³` of Lemma 10). -/
lemma equal_βb2 : (equal cs k b m hb hm).β * (equal cs k b m hb hm).b ^ 2 = b ^ 3 := by
  show b * b ^ 2 = b ^ 3
  ring

end equal

/-- `[S5]` padding: raise both lists to at least `nN` slots, `β' = max(β, n)`, `b' = max(b, n)`,
`ℓ' = max(ℓ, nN)`, `m' = max(m, nN)`.  Then `n ≤ b'` and `N ≤ β'b'`. -/
def pad (cs : HighConsts) (k : ℕ) (β b : ℝ) (m ℓ : ℕ) (hβ : 1 ≤ β) (hβb : β ≤ b)
    (hm : (m : ℝ) = b * 4 ^ k) (hℓ : (ℓ : ℝ) = β * 4 ^ k) : HighParams cs k where
  β := max β (2 ^ k)
  b := max b (2 ^ k)
  m := max m (2 ^ k * 4 ^ k)
  ℓ := max ℓ (2 ^ k * 4 ^ k)
  n_le_b := le_max_right _ _
  N_le_βb := by
    rw [TCParamsAux.four_pow_eq_sq, sq]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity)
      ((by positivity : (0:ℝ) ≤ 2 ^ k).trans (le_max_right _ _))
  one_le_β := hβ.trans (le_max_left _ _)
  β_le_b := max_le_max hβb le_rfl
  hm := by
    push_cast
    rw [hm, max_mul_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 4 ^ k)]
  hℓ := by
    push_cast
    rw [hℓ, max_mul_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 4 ^ k)]

section pad

variable {β b : ℝ} {m ℓ : ℕ} {hβ : 1 ≤ β} {hβb : β ≤ b} {hm : (m : ℝ) = b * 4 ^ k}
  {hℓ : (ℓ : ℝ) = β * 4 ^ k}

@[simp] lemma pad_β : (pad cs k β b m ℓ hβ hβb hm hℓ).β = max β (2 ^ k) := rfl

@[simp] lemma pad_b : (pad cs k β b m ℓ hβ hβb hm hℓ).b = max b (2 ^ k) := rfl

@[simp] lemma pad_m : (pad cs k β b m ℓ hβ hβb hm hℓ).m = max m (2 ^ k * 4 ^ k) := rfl

@[simp] lemma pad_ℓ : (pad cs k β b m ℓ hβ hβb hm hℓ).ℓ = max ℓ (2 ^ k * 4 ^ k) := rfl

lemma le_pad_m : m ≤ (pad cs k β b m ℓ hβ hβb hm hℓ).m := le_max_left _ _

lemma le_pad_ℓ : ℓ ≤ (pad cs k β b m ℓ hβ hβb hm hℓ).ℓ := le_max_left _ _

end pad

end HighParams

end

end TC
end Indefinite
