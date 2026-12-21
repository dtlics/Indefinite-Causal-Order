import Indefinite.NoiseModels

/-!
# Theorem 3, upper bound: switching two blocks of calls (Section 5.1)

* `blockKraus K m` : the Kraus operators of `m` consecutive calls to a device with Kraus operators
  `K` (call `0` acts first); `ofKraus_blockKraus` : its channel is the `m`-th power.
* `minusProbability_promiseDephasing`, `minusProbability_promiseDepolarizing` : with one call per
  slot, `Pr[X_C = -1 | E_{p,U}] = 0` and `Pr[X_C = -1 | M_p] = (p²/2)(d-1)/(d+1)`, for any Kraus
  families of the two devices; `visibility_twirledDephasing` : `S(Λ,Λ) = (d-1)/(d+1)`.
* `promiseDephasing_pow`, `promiseDepolarizing_pow` : a block of `m` calls is `E_{s,U}` with
  `s = 1-(1-p)^m`, resp. `(1-t) id + tΩ` with `t = 1-(1-pd/(d+1))^m`.
* `block_minus_dephasing`, `block_minus_depolarizing` : switching two blocks gives
  `Pr[X_C = -1] = 0`, resp. `½(1-d⁻²)t²`.
* `block_strength`, `block_minus_ge`, `testConstant_twelve` : for `m = ⌈1/p⌉`,
  `t ≥ 1 - e^{-2/3}`, `Pr[X_C = -1 | M_p^m] ≥ c = (3/8)(1-e^{-2/3})²` and `(1-c)^12 < 1/3`.
* `switch_test` : the test "report depolarization iff some control gives `-1` in twelve
  independent trials" never errs on dephasing, errs with probability `< 1/3` on depolarizing
  noise, and uses `24⌈1/p⌉ ≤ 48/p` device calls.

The `r` independent trials are modelled by the product of `r` Bernoulli distributions with the
Born probability `Pr[X_C = +1]` of one trial (`ICO.SwitchSampling.repetitions`).
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory ICO.SwitchObservable ICO.SwitchExperiment ICO.SwitchSampling

namespace Indefinite
noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Kraus operators of `m` consecutive calls to the device with Kraus operators `K`: the Kraus
operator for the outcomes `f 0, …, f (m-1)` is `K (f (m-1)) ⋯ K (f 0)`. -/
def blockKraus {ι : Type} [Fintype ι] (K : ι → Matrix n n ℂ) :
    (m : ℕ) → (Fin m → ι) → Matrix n n ℂ
  | 0, _ => 1
  | m + 1, f => K (f (Fin.last m)) * blockKraus K m (Fin.init f)

/-- Sums over `Fin (m+1) → ι` split off the last coordinate. -/
private theorem bt_sum_snoc {ι : Type} [Fintype ι] {M : Type*} [AddCommMonoid M] (m : ℕ)
    (F : (Fin (m + 1) → ι) → M) :
    ∑ f, F f = ∑ g : Fin m → ι, ∑ i : ι, F (Fin.snoc (α := fun _ => ι) g i) := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.snocEquiv (fun _ => ι))
    (fun x : ι × (Fin m → ι) => F (Fin.snoc (α := fun _ => ι) x.2 x.1)) F (fun _ => rfl)).symm

private theorem bt_blockKraus_snoc {ι : Type} [Fintype ι] (K : ι → Matrix n n ℂ) (m : ℕ)
    (g : Fin m → ι) (i : ι) :
    blockKraus K (m + 1) (Fin.snoc (α := fun _ => ι) g i) = K i * blockKraus K m g := by
  simp only [blockKraus, Fin.snoc_last, Fin.init_snoc]

theorem blockKraus_complete {ι : Type} [Fintype ι] (K : ι → Matrix n n ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (m : ℕ) :
    ∑ f, (blockKraus K m f)ᴴ * blockKraus K m f = 1 := by
  induction m with
  | zero => simp [blockKraus]
  | succ m ih =>
    rw [bt_sum_snoc]
    calc ∑ g : Fin m → ι, ∑ i : ι, (blockKraus K (m + 1) (Fin.snoc (α := fun _ => ι) g i))ᴴ *
          blockKraus K (m + 1) (Fin.snoc (α := fun _ => ι) g i)
        = ∑ g : Fin m → ι, (blockKraus K m g)ᴴ * (∑ i, (K i)ᴴ * K i) * blockKraus K m g := by
          refine Finset.sum_congr rfl (fun g _ => ?_)
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [bt_blockKraus_snoc, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = 1 := by simp only [hK, Matrix.mul_one, ih]

/-- A block of `m` calls implements the `m`-th power of the device channel. -/
theorem ofKraus_blockKraus {ι : Type} [Fintype ι] (K : ι → Matrix n n ℂ) (m : ℕ) :
    MatrixMap.ofKraus (blockKraus K m) = (MatrixMap.ofKraus K) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero]
    apply LinearMap.ext
    intro X
    show ∑ f : Fin 0 → ι, blockKraus K 0 f * X * (blockKraus K 0 f)ᴴ = X
    simp [blockKraus]
  | succ m ih =>
    rw [pow_succ', ← ih, Module.End.mul_eq_comp, MatrixMap.ofKraus_comp_ofKraus]
    apply LinearMap.ext
    intro X
    show ∑ f, blockKraus K (m + 1) f * X * (blockKraus K (m + 1) f)ᴴ =
      ∑ kl : (Fin m → ι) × ι, K kl.2 * blockKraus K m kl.1 * X * (K kl.2 * blockKraus K m kl.1)ᴴ
    rw [bt_sum_snoc, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun i _ => ?_))
    simp only [bt_blockKraus_snoc]

/-- `Pr[X_C = -1]` when two blocks of `m` calls to the device with Kraus operators `K` are
switched, with control `|+⟩` and target `I/d`. -/
def blockMinusProbability [Nonempty n] {ι : Type} [Fintype ι] (K : ι → Matrix n n ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (m : ℕ) : ℝ :=
  minusProbability (blockKraus K m) (blockKraus K m) (blockKraus_complete K hK m)
    (blockKraus_complete K hK m)

/-! ### Affine combinations of the identity with a channel -/

private theorem bt_tp_affine (X : MatrixMap n n) (hX : MatrixMap.IsTracePreserving X) (t : ℝ) :
    MatrixMap.IsTracePreserving ((1 - t) • LinearMap.id + t • X) := by
  intro Y
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, Matrix.trace_add,
    Matrix.trace_smul, hX Y]
  rw [← add_smul, sub_add_cancel, one_smul]

/-- `S((1-t) id + tX, (1-t) id + tX) = t² S(X,X)` for trace-preserving `X`. -/
private theorem bt_vis_affine_self [Nonempty n] (X : MatrixMap n n)
    (hX : MatrixMap.IsTracePreserving X) (t : ℝ) :
    visibility ((1 - t) • LinearMap.id + t • X) ((1 - t) • LinearMap.id + t • X) =
      t ^ 2 * visibility X X := by
  rw [visibility_convex_left, visibility_id_left _ (bt_tp_affine X hX t),
    visibility_convex_right, visibility_id_right _ hX]
  ring

/-- Powers of `y id + (1-y) P` for an idempotent `P`. -/
private theorem bt_affine_pow (P : MatrixMap n n) (hP : P * P = P) (y : ℝ) (m : ℕ) :
    (y • LinearMap.id + (1 - y) • P) ^ m = (y ^ m) • LinearMap.id + (1 - y ^ m) • P := by
  induction m with
  | zero => simp [Module.End.one_eq_id]
  | succ m ih =>
    rw [pow_succ, ih, ← Module.End.one_eq_id]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hP]
    module

/-- `Λ = (1/(d+1)) id + (d/(d+1)) Ω`. -/
private theorem bt_twirled_eq :
    twirledDephasing (n := n) =
      (1 - (Fintype.card n : ℝ) / (Fintype.card n + 1)) • LinearMap.id +
        ((Fintype.card n : ℝ) / (Fintype.card n + 1)) • depolarizing := by
  have hd : (Fintype.card n : ℝ) + 1 ≠ 0 := by positivity
  have h1 : ((Fintype.card n : ℝ) + 1)⁻¹ = 1 - (Fintype.card n : ℝ) / (Fintype.card n + 1) := by
    field_simp
    ring
  have h2 : ((Fintype.card n : ℝ) + 1)⁻¹ * (Fintype.card n : ℝ) =
      (Fintype.card n : ℝ) / (Fintype.card n + 1) := by
    rw [div_eq_inv_mul]
  rw [twirledDephasing, smul_add, smul_smul, h2, h1]

private theorem bt_twirled_tp [Nonempty n] :
    MatrixMap.IsTracePreserving (twirledDephasing (n := n)) := by
  rw [bt_twirled_eq]
  exact bt_tp_affine _ depolarizing_isTracePreserving _

/-- `MED²(U,U) = 0`. -/
private theorem bt_med2_self [Nonempty n] (U : Matrix.unitaryGroup n ℂ) :
    med2 (U : Matrix n n ℂ) U = 0 := by
  have hU : (U : Matrix n n ℂ)ᴴ * U = 1 := U.2.1
  have hterm : ∀ i j : n,
      Complex.normSq ((1 : Matrix n n ℂ) i j) ^ 2 = if i = j then 1 else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.one_apply_ne h, h]
  have hsum : ∑ i : n, ∑ j : n, Complex.normSq (((U : Matrix n n ℂ)ᴴ * U) i j) ^ 2 =
      (Fintype.card n : ℝ) := by
    rw [hU]
    simp [hterm]
  unfold med2
  rw [hsum, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self]

/-- `S(Λ, Λ) = (d-1)/(d+1)`. -/
theorem visibility_twirledDephasing [Nontrivial n] :
    visibility (twirledDephasing (n := n)) twirledDephasing =
      (Fintype.card n - 1) / (Fintype.card n + 1) := by
  have hd0 : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd1 : (Fintype.card n : ℝ) + 1 ≠ 0 := by positivity
  rw [bt_twirled_eq, bt_vis_affine_self _ depolarizing_isTracePreserving, visibility_depolarizing]
  field_simp
  ring

/-- One call per slot, fixed basis: `Pr[X_C = -1 | E_{p,U}] = 0`. -/
theorem minusProbability_promiseDephasing [Nonempty n] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (U : Matrix.unitaryGroup n ℂ) {ι κ : Type} [Fintype ι] [Fintype κ]
    (K : ι → Matrix n n ℂ) (L : κ → Matrix n n ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (hL : ∑ j, (L j)ᴴ * L j = 1)
    (hKU : MatrixMap.ofKraus K = promiseDephasing p (U : Matrix n n ℂ))
    (hLU : MatrixMap.ofKraus L = promiseDephasing p (U : Matrix n n ℂ)) :
    minusProbability K L hK hL = 0 := by
  have h2 := two_minusProbability_eq_visibility K L hK hL
  rw [hKU, hLU, promiseDephasing, bt_vis_affine_self _ (dephasing_isTracePreserving U),
    visibility_dephasing_dephasing, bt_med2_self] at h2
  linarith

/-- One call per slot, fresh bases: `Pr[X_C = -1 | M_p] = (p²/2)(d-1)/(d+1)`. -/
theorem minusProbability_promiseDepolarizing [Nontrivial n] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {ι κ : Type} [Fintype ι] [Fintype κ]
    (K : ι → Matrix n n ℂ) (L : κ → Matrix n n ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (hL : ∑ j, (L j)ᴴ * L j = 1)
    (hKU : MatrixMap.ofKraus K = promiseDepolarizing p)
    (hLU : MatrixMap.ofKraus L = promiseDepolarizing p) :
    minusProbability K L hK hL =
      p ^ 2 / 2 * ((Fintype.card n - 1) / (Fintype.card n + 1)) := by
  have h2 := two_minusProbability_eq_visibility K L hK hL
  rw [hKU, hLU, promiseDepolarizing, bt_vis_affine_self _ bt_twirled_tp,
    visibility_twirledDephasing] at h2
  linear_combination h2 / 2

/-- A block of `m` calls to `E_{p,U}` is `E_{s,U}` with `s = 1 - (1-p)^m`. -/
theorem promiseDephasing_pow (p : ℝ) (U : Matrix.unitaryGroup n ℂ) (m : ℕ) :
    (promiseDephasing p (U : Matrix n n ℂ)) ^ m =
      promiseDephasing (1 - (1 - p) ^ m) (U : Matrix n n ℂ) := by
  have h := bt_affine_pow (dephasing (U : Matrix n n ℂ)) (dephasing_mul_self U) (1 - p) m
  rw [sub_sub_cancel] at h
  unfold promiseDephasing
  rw [sub_sub_cancel]
  exact h

/-- A block of `m` calls to `M_p` replaces the input by `I/d` with probability
`t = 1 - (1 - pd/(d+1))^m`. -/
theorem promiseDepolarizing_pow (p : ℝ) (m : ℕ) :
    (promiseDepolarizing (n := n) p) ^ m =
      ((1 - p * Fintype.card n / (Fintype.card n + 1)) ^ m) • LinearMap.id +
        (1 - (1 - p * Fintype.card n / (Fintype.card n + 1)) ^ m) • depolarizing := by
  rcases isEmpty_or_nonempty n with hn | hn
  · apply LinearMap.ext
    intro X
    ext i j
    exact isEmptyElim i
  · rw [promiseDepolarizing_eq]
    have h := bt_affine_pow (depolarizing (n := n)) depolarizing_mul_self
      (1 - p * Fintype.card n / (Fintype.card n + 1)) m
    rw [sub_sub_cancel] at h
    exact h

/-- Switching two blocks of the fixed-basis device never gives `X_C = -1`. -/
theorem block_minus_dephasing [Nonempty n] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (U : Matrix.unitaryGroup n ℂ) {ι : Type} [Fintype ι] (K : ι → Matrix n n ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1)
    (hKU : MatrixMap.ofKraus K = promiseDephasing p (U : Matrix n n ℂ)) (m : ℕ) :
    blockMinusProbability K hK m = 0 := by
  have h0 : 0 ≤ 1 - p := by linarith [hp.2]
  have h1 : 1 - p ≤ 1 := by linarith [hp.1]
  have hs : 1 - (1 - p) ^ m ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · linarith [pow_le_one₀ (n := m) h0 h1]
    · linarith [pow_nonneg h0 m]
  have hB : MatrixMap.ofKraus (blockKraus K m) =
      promiseDephasing (1 - (1 - p) ^ m) (U : Matrix n n ℂ) := by
    rw [ofKraus_blockKraus, hKU, promiseDephasing_pow]
  unfold blockMinusProbability
  exact minusProbability_promiseDephasing hs U (blockKraus K m) (blockKraus K m) _ _ hB hB

/-- Switching two blocks of the depolarizing device: `Pr[X_C = -1] = ½(1 - d⁻²)t²`. -/
theorem block_minus_depolarizing [Nontrivial n] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {ι : Type} [Fintype ι] (K : ι → Matrix n n ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (hKU : MatrixMap.ofKraus K = promiseDepolarizing p) (m : ℕ) :
    blockMinusProbability K hK m =
      1 / 2 * (1 - 1 / (Fintype.card n : ℝ) ^ 2) *
        (1 - (1 - p * Fintype.card n / (Fintype.card n + 1)) ^ m) ^ 2 := by
  have hB : MatrixMap.ofKraus (blockKraus K m) =
      (1 - (1 - (1 - p * Fintype.card n / (Fintype.card n + 1)) ^ m)) • LinearMap.id +
        (1 - (1 - p * Fintype.card n / (Fintype.card n + 1)) ^ m) • depolarizing := by
    rw [ofKraus_blockKraus, hKU, promiseDepolarizing_pow, sub_sub_cancel]
  have h2 := two_minusProbability_eq_visibility (blockKraus K m) (blockKraus K m)
    (blockKraus_complete K hK m) (blockKraus_complete K hK m)
  rw [hB, bt_vis_affine_self _ depolarizing_isTracePreserving, visibility_depolarizing] at h2
  unfold blockMinusProbability
  linear_combination h2 / 2

/-- The block length `m = ⌈1/p⌉`. -/
def blockLength (p : ℝ) : ℕ := ⌈1 / p⌉₊

/-- For `d ≥ 2` and `m = ⌈1/p⌉`, a depolarizing block replaces the input with probability
`t ≥ 1 - e^{-2/3}`. -/
theorem block_strength [Nontrivial n] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    1 - Real.exp (-(2 / 3)) ≤
      1 - (1 - p * Fintype.card n / (Fintype.card n + 1)) ^ blockLength p := by
  have hd2 : (2 : ℝ) ≤ Fintype.card n := by
    have h : 1 < Fintype.card n := Fintype.one_lt_card
    exact_mod_cast h
  have hdp : (0 : ℝ) < Fintype.card n + 1 := by positivity
  have hdpne : (Fintype.card n : ℝ) + 1 ≠ 0 := hdp.ne'
  have hpne : p ≠ 0 := hp0.ne'
  have hx0 : 0 ≤ p * Fintype.card n / (Fintype.card n + 1) := by positivity
  have hx1 : p * Fintype.card n / (Fintype.card n + 1) ≤ 1 := by
    rw [div_le_one hdp]
    nlinarith
  have hm : 1 / p ≤ (blockLength p : ℝ) := Nat.le_ceil _
  have hxp : p * Fintype.card n / (Fintype.card n + 1) * (1 / p) =
      (Fintype.card n : ℝ) / (Fintype.card n + 1) := by
    field_simp
  have h23 : (2 : ℝ) / 3 ≤ (Fintype.card n : ℝ) / (Fintype.card n + 1) := by
    rw [div_le_div_iff₀ (by norm_num) hdp]
    linarith
  have hxm : 2 / 3 ≤ p * Fintype.card n / (Fintype.card n + 1) * (blockLength p : ℝ) := by
    calc (2 : ℝ) / 3 ≤ (Fintype.card n : ℝ) / (Fintype.card n + 1) := h23
      _ = p * Fintype.card n / (Fintype.card n + 1) * (1 / p) := hxp.symm
      _ ≤ p * Fintype.card n / (Fintype.card n + 1) * (blockLength p : ℝ) :=
          mul_le_mul_of_nonneg_left hm hx0
  have hpow : (1 - p * Fintype.card n / (Fintype.card n + 1)) ^ blockLength p ≤
      Real.exp (-(2 / 3)) := by
    calc (1 - p * Fintype.card n / (Fintype.card n + 1)) ^ blockLength p
        ≤ (Real.exp (-(p * Fintype.card n / (Fintype.card n + 1)))) ^ blockLength p := by
          apply pow_le_pow_left₀ (by linarith)
          linarith [Real.add_one_le_exp (-(p * Fintype.card n / (Fintype.card n + 1)))]
      _ = Real.exp (-(p * Fintype.card n / (Fintype.card n + 1) * (blockLength p : ℝ))) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
      _ ≤ Real.exp (-(2 / 3)) := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- The constant `c = (3/8)(1 - e^{-2/3})²`. -/
def testConstant : ℝ := 3 / 8 * (1 - Real.exp (-(2 / 3))) ^ 2

theorem block_minus_ge [Nontrivial n] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {ι : Type} [Fintype ι]
    (K : ι → Matrix n n ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (hKU : MatrixMap.ofKraus K = promiseDepolarizing p) :
    testConstant ≤ blockMinusProbability K hK (blockLength p) := by
  rw [block_minus_depolarizing ⟨hp0.le, hp1⟩ K hK hKU]
  have hs := block_strength (n := n) hp0 hp1
  have he : Real.exp (-(2 / 3)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hd2 : (2 : ℝ) ≤ Fintype.card n := by
    have h : 1 < Fintype.card n := Fintype.one_lt_card
    exact_mod_cast h
  have hinv : 1 / (Fintype.card n : ℝ) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have ht0 : 0 ≤ 1 - Real.exp (-(2 / 3)) := by linarith
  have hsq := pow_le_pow_left₀ ht0 hs 2
  unfold testConstant
  calc 3 / 8 * (1 - Real.exp (-(2 / 3))) ^ 2
      = 1 / 2 * (3 / 4) * (1 - Real.exp (-(2 / 3))) ^ 2 := by ring
    _ ≤ 1 / 2 * (1 - 1 / (Fintype.card n : ℝ) ^ 2) *
        (1 - (1 - p * Fintype.card n / (Fintype.card n + 1)) ^ blockLength p) ^ 2 := by
        apply mul_le_mul (by linarith) hsq (by positivity) (by linarith)

/-- `(1 - c)^12 < 1/3`. -/
theorem testConstant_twelve : (1 - testConstant) ^ 12 < 1 / 3 := by
  have hsum : ∑ i ∈ Finset.range 5, ((2 : ℝ) / 3) ^ i / (i.factorial : ℝ) = 473 / 243 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp : (473 : ℝ) / 243 ≤ Real.exp (2 / 3) := by
    have h := Real.sum_le_exp_of_nonneg (x := (2 : ℝ) / 3) (by norm_num) 5
    linarith
  have hprod : Real.exp (-(2 / 3)) * Real.exp (2 / 3) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hy0 : 0 < Real.exp (-(2 / 3)) := Real.exp_pos _
  have hy : Real.exp (-(2 / 3)) ≤ 243 / 473 := by nlinarith
  unfold testConstant
  have h1 : (230 / 473 : ℝ) ^ 2 ≤ (1 - Real.exp (-(2 / 3))) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h2 : (1 - Real.exp (-(2 / 3))) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hq0 : 0 ≤ 1 - 3 / 8 * (1 - Real.exp (-(2 / 3))) ^ 2 := by linarith
  have hq1 : 1 - 3 / 8 * (1 - Real.exp (-(2 / 3))) ^ 2 ≤ 1 - 3 / 8 * (230 / 473 : ℝ) ^ 2 := by
    linarith
  calc (1 - 3 / 8 * (1 - Real.exp (-(2 / 3))) ^ 2) ^ 12
      ≤ (1 - 3 / 8 * (230 / 473 : ℝ) ^ 2) ^ 12 := pow_le_pow_left₀ hq0 hq1 12
    _ < 1 / 3 := by norm_num

/-- The probability that `r` independent trials of the block switch all give `X_C = +1`, i.e.
that the test reports dephasing. -/
def allPlusProbability [Nonempty n] {ι : Type} [Fintype ι] (K : ι → Matrix n n ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (m r : ℕ) : ℝ :=
  (repetitions r ((controlMeasurement (n := n)).prob
      (switchedState (blockKraus K m) (blockKraus K m) (blockKraus_complete K hK m)
        (blockKraus_complete K hK m) mixedState) true)
      (POVM.prob_le_one _ _ _)).real {ω | ∀ i, ω i = true}

/-- All `m` Bernoulli trials succeed with probability `q^m`. -/
private theorem bt_allTrue_prob (m : ℕ) (q : NNReal) (hq : q ≤ 1) :
    (repetitions m q hq).real {ω | ∀ i, ω i = true} = (q : ℝ) ^ m := by
  have he : {ω : Fin m → Bool | ∀ i, ω i = true} = {fun _ => true} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  rw [he, measureReal_def]
  simp [repetitions, Measure.pi_singleton, PMF.bernoulli_apply]

/-- `Pr[X_C = +1] = 1 - Pr[X_C = -1]`. -/
private theorem bt_plus_eq_one_sub_minus [Nonempty n] {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → Matrix n n ℂ) (B : κ → Matrix n n ℂ)
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ((controlMeasurement (n := n)).prob (switchedState A B hA hB mixedState) true : ℝ) =
      1 - minusProbability A B hA hB := by
  have hsum := (controlMeasurement (n := n)).sum_prob (switchedState A B hA hB mixedState)
  rw [Fintype.sum_bool] at hsum
  have h : ((controlMeasurement (n := n)).prob (switchedState A B hA hB mixedState) true : ℝ) +
      ((controlMeasurement (n := n)).prob (switchedState A B hA hB mixedState) false : ℝ) = 1 := by
    exact_mod_cast hsum
  unfold minusProbability
  linarith

private theorem bt_allPlus_eq [Nonempty n] {ι : Type} [Fintype ι] (K : ι → Matrix n n ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (m r : ℕ) :
    allPlusProbability K hK m r = (1 - blockMinusProbability K hK m) ^ r := by
  unfold allPlusProbability blockMinusProbability
  rw [bt_allTrue_prob, bt_plus_eq_one_sub_minus]

/-- **Theorem 3, switch upper bound.**  Twelve trials, each switching two blocks of `⌈1/p⌉`
calls with control `|+⟩` and target `I/d`; report depolarization iff some trial gives
`X_C = -1`.  On every fixed-basis device the test reports dephasing with probability one; on the
depolarizing device it errs with probability `< 1/3`; it uses `24⌈1/p⌉ ≤ 48/p` calls.  The device
may be given by any Kraus family of its channel. -/
theorem switch_test [Nontrivial n] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∀ (U : Matrix.unitaryGroup n ℂ) (ι : Type) [Fintype ι] (K : ι → Matrix n n ℂ)
        (hK : ∑ i, (K i)ᴴ * K i = 1),
        MatrixMap.ofKraus K = promiseDephasing p (U : Matrix n n ℂ) →
          allPlusProbability K hK (blockLength p) 12 = 1) ∧
    (∀ (ι : Type) [Fintype ι] (K : ι → Matrix n n ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1),
        MatrixMap.ofKraus K = promiseDepolarizing p →
          allPlusProbability K hK (blockLength p) 12 < 1 / 3) ∧
    ((12 * (2 * blockLength p) : ℕ) : ℝ) ≤ 48 / p := by
  refine ⟨?_, ?_, ?_⟩
  · intro U ι _ K hK hKU
    rw [bt_allPlus_eq, block_minus_dephasing ⟨hp0.le, hp1⟩ U K hK hKU]
    norm_num
  · intro ι _ K hK hKU
    rw [bt_allPlus_eq]
    have hge := block_minus_ge hp0 hp1 K hK hKU
    have hle : blockMinusProbability K hK (blockLength p) ≤ 1 := by
      unfold blockMinusProbability minusProbability
      exact POVM.prob_le_one _ _ _
    calc (1 - blockMinusProbability K hK (blockLength p)) ^ 12 ≤ (1 - testConstant) ^ 12 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 12
      _ < 1 / 3 := testConstant_twelve
  · have hp' : (0 : ℝ) ≤ 1 / p := by positivity
    have hceil : (⌈1 / p⌉₊ : ℝ) < 1 / p + 1 := Nat.ceil_lt_add_one hp'
    have h1p : 1 ≤ 1 / p := by
      rw [le_div_iff₀ hp0]
      linarith
    unfold blockLength
    push_cast
    calc (12 : ℝ) * (2 * (⌈1 / p⌉₊ : ℝ)) = 24 * (⌈1 / p⌉₊ : ℝ) := by ring
      _ ≤ 24 * (2 * (1 / p)) := by linarith
      _ = 48 / p := by ring

end
end Indefinite
