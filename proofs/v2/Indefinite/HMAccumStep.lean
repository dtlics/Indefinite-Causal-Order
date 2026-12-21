import Indefinite.HMProcess

/-!
# Lemma 7 blueprint: the potentials of the accumulation argument (`sec:accum`)

At history `h` let `f_h = trueVec`, `w_h = compVec` and `g_h = encVec`.  For `i ∈ S(h)`:
`s_h² = (‖f_h‖² + ‖w_h‖²)/2`, `b_{h,i} = ‖(I - L_i) f_h‖`, `r_{h,i,j} = ‖P_j (I - L_i) f_h‖`,
`A_t = Σ_h ‖f_h - g_h‖² + Σ_{h,i} b_{h,i}²`, `T_t = Σ_{h,i} s_h r_{h,i,i}`,
`Y_t = Σ_{h,i} s_h b_{h,i}`, `D_t = Y_t - Σ_{h,i,j} s_{hj} r_{h,i,j}`.

The paper's claims: the residual recurrence (eq. `noise-recurrence`)
`b_{hj,i} ≤ r_{h,i,j} + C δ s_h 1_{j=i}`, new labels start with zero residual, `D_t ≥ 0`,
`T_t ≤ √A_t + √(2 Y_t D_t)`, eq. (`noise-repetitions`)
`A_{t+1} ≤ A_t + C((t+1)δ² + δ√A_t + δ T_t)` and `Y_{t+1} ≤ Y_t - D_t + C δ √t`.
Explicit constants: `C = 3` in the residual and `Y` recurrences (`A_step` is in `HMAccumA`).
-/

open Matrix QIT MeasureTheory

namespace Indefinite.HM

noncomputable section

variable {d : ℕ} [NeZero d]
variable (E : ℕ → Type) [∀ t, Fintype (E t)] [∀ t, DecidableEq (E t)]
  (V : ∀ t, Matrix (Fin d × E (t + 1)) (Fin d × E t) ℂ) (ψ : Vis d (E 0))

/-- `s_h`. -/
def sTerm (t : ℕ) (h : Fin t → Fin d) : ℝ :=
  Real.sqrt ((l2sq (trueVec E V ψ t h) + ‖compVec E V ψ t h‖ ^ 2) / 2)

/-- `b_{h,i}`. -/
def bres (t : ℕ) (h : Fin t → Fin d) (i : Fin d) : ℝ :=
  l2 (fun U => trueVec E V ψ t h U - linProj (labels h) i (trueVec E V ψ t h) U)

/-- `r_{h,i,j}`. -/
def rres (t : ℕ) (h : Fin t → Fin d) (i j : Fin d) : ℝ :=
  l2 (fun U => pj U j (trueVec E V ψ t h U - linProj (labels h) i (trueVec E V ψ t h) U))

/-- `A_t`. -/
def Apot (t : ℕ) : ℝ :=
  ∑ h : Fin t → Fin d, l2sq (fun U => trueVec E V ψ t h U - encVec E V ψ t h U) +
    ∑ h : Fin t → Fin d, ∑ i ∈ labels h, bres E V ψ t h i ^ 2

/-- `T_t`. -/
def Tpot (t : ℕ) : ℝ :=
  ∑ h : Fin t → Fin d, ∑ i ∈ labels h, sTerm E V ψ t h * rres E V ψ t h i i

/-- `Y_t`. -/
def Ypot (t : ℕ) : ℝ :=
  ∑ h : Fin t → Fin d, ∑ i ∈ labels h, sTerm E V ψ t h * bres E V ψ t h i

/-- `D_t`. -/
def Dpot (t : ℕ) : ℝ :=
  Ypot E V ψ t - ∑ h : Fin t → Fin d, ∑ i ∈ labels h, ∑ j : Fin d,
    sTerm E V ψ (t + 1) (hsnoc h j) * rres E V ψ t h i j

/-! ### Auxiliary facts

`L²` calculus for continuous functions of a Haar unitary (integrability, Cauchy–Schwarz, the
triangle inequality, best approximation by `L_{S,i}`), the three residual estimates behind
eq. (`noise-recurrence`), and the finite-sum (Hellinger) arguments for `D_t`, `T_t` and `Y_t`. -/

section Aux

private lemma accS_integrable {X : Type} [NormedAddCommGroup X] {g : UG d → X}
    (hg : Continuous g) : Integrable g (haar d) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma accS_l2sq_nonneg {X : Type} [NormedAddCommGroup X] (f : UG d → X) :
    0 ≤ l2sq f :=
  integral_nonneg fun _ => sq_nonneg _

private lemma accS_l2_sq {X : Type} [NormedAddCommGroup X] (f : UG d → X) :
    l2 f ^ 2 = l2sq f :=
  Real.sq_sqrt (accS_l2sq_nonneg f)

private lemma accS_l2_nonneg {X : Type} [NormedAddCommGroup X] (f : UG d → X) : 0 ≤ l2 f :=
  Real.sqrt_nonneg _

private lemma accS_mact_sub {m n : Type} [Fintype n] (A : Matrix m n ℂ)
    (x y : EuclideanSpace ℂ n) : mact A (x - y) = mact A x - mact A y := by
  unfold mact
  simp [Matrix.mulVec_sub]

omit [NeZero d] in
private lemma accS_pj_sub {M : Type} [Fintype M] [DecidableEq M] (U : UG d) (j : Fin d)
    (x y : Vis d M) : pj U j (x - y) = pj U j x - pj U j y :=
  accS_mact_sub _ x y

private lemma accS_mact_cont {m n : Type} [Fintype n] (A : Matrix m n ℂ) {X : Type}
    [TopologicalSpace X] {g : X → EuclideanSpace ℂ n} (hg : Continuous g) :
    Continuous (fun x => mact A (g x)) := by
  unfold mact
  fun_prop

omit [NeZero d] in
private lemma accS_colProj_cont {M : Type} [Fintype M] [DecidableEq M] (j : Fin d) :
    Continuous (fun U : UG d => colProj (M := M) U j) := by
  apply continuous_matrix
  intro a b
  unfold colProj ICO.SwitchObservable.basisProjection
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply]
  exact (((continuous_subtype_val.matrix_mul continuous_const).matrix_mul
    continuous_subtype_val.matrix_conjTranspose).matrix_elem a.1 b.1).mul continuous_const

omit [NeZero d] in
private lemma accS_pj_cont {M : Type} [Fintype M] [DecidableEq M] {g : UG d → Vis d M}
    (hg : Continuous g) (j : Fin d) : Continuous (fun U => pj U j (g U)) := by
  unfold pj mact
  exact (PiLp.continuous_toLp 2 _).comp
    ((accS_colProj_cont j).matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp hg))

private lemma accS_norm_mact {M M' : Type} [Fintype M] [DecidableEq M] [Fintype M']
    [DecidableEq M'] (W : Matrix (Fin d × M') (Fin d × M) ℂ) (hW : Wᴴ * W = 1) (v : Vis d M) :
    ‖mact W v‖ = ‖v‖ :=
  (norm_visAct W hW 0).2 v

private lemma accS_l2sq_mact {M M' : Type} [Fintype M] [DecidableEq M] [Fintype M']
    [DecidableEq M'] (W : Matrix (Fin d × M') (Fin d × M) ℂ) (hW : Wᴴ * W = 1)
    (g : UG d → Vis d M) : l2sq (fun U => mact W (g U)) = l2sq g := by
  unfold l2sq
  simp_rw [accS_norm_mact W hW]

/-- Finite sums of `L²` norms are integrals of the pointwise sums. -/
private lemma accS_sum_l2sq {M : Type} [Fintype M] [DecidableEq M] {ι : Type} [Fintype ι]
    (g : ι → UG d → Vis d M) (hg : ∀ k, Continuous (g k)) :
    ∑ k, l2sq (g k) = ∫ U, ∑ k, ‖g k U‖ ^ 2 ∂haar d := by
  unfold l2sq
  rw [integral_finsetSum _ (fun k _ => accS_integrable ((hg k).norm.pow 2))]

/-- The column projectors split the `L²` norm: `Σ_j ‖P_j g‖² = ‖g‖²`. -/
private lemma accS_sum_l2sq_pj {M : Type} [Fintype M] [DecidableEq M] (g : UG d → Vis d M)
    (hg : Continuous g) : ∑ j : Fin d, l2sq (fun U => pj U j (g U)) = l2sq g := by
  rw [accS_sum_l2sq (fun j U => pj U j (g U)) (fun j => accS_pj_cont hg j)]
  unfold l2sq
  congr 1
  funext U
  exact sum_norm_pj_sq U (g U)

/-- Cauchy–Schwarz for real continuous functions (discriminant argument). -/
private lemma accS_real_cs (a b : UG d → ℝ) (ha : Continuous a) (hb : Continuous b) :
    ∫ U, a U * b U ∂haar d ≤
      Real.sqrt (∫ U, a U ^ 2 ∂haar d) * Real.sqrt (∫ U, b U ^ 2 ∂haar d) := by
  have iA : Integrable (fun U => a U ^ 2) (haar d) := accS_integrable (ha.pow 2)
  have iB : Integrable (fun U => b U ^ 2) (haar d) := accS_integrable (hb.pow 2)
  have iC : Integrable (fun U => a U * b U) (haar d) := accS_integrable (ha.mul hb)
  have hα : 0 ≤ ∫ U, a U ^ 2 ∂haar d := integral_nonneg fun U => sq_nonneg _
  have hβ : 0 ≤ ∫ U, b U ^ 2 ∂haar d := integral_nonneg fun U => sq_nonneg _
  have key : ∀ x : ℝ, 0 ≤ (∫ U, a U ^ 2 ∂haar d) * (x * x) +
      (-2 * ∫ U, a U * b U ∂haar d) * x + ∫ U, b U ^ 2 ∂haar d := by
    intro x
    have hexp : ∫ U, ((x * x) * a U ^ 2 + (-2 * x) * (a U * b U) + b U ^ 2) ∂haar d =
        (∫ U, a U ^ 2 ∂haar d) * (x * x) + (-2 * ∫ U, a U * b U ∂haar d) * x +
          ∫ U, b U ^ 2 ∂haar d := by
      have i1 : Integrable (fun U => (x * x) * a U ^ 2) (haar d) := iA.const_mul (x * x)
      have i2 : Integrable (fun U => (-2 * x) * (a U * b U)) (haar d) := iC.const_mul (-2 * x)
      have i12 : Integrable (fun U => (x * x) * a U ^ 2 + (-2 * x) * (a U * b U)) (haar d) :=
        i1.add i2
      rw [integral_add i12 iB, integral_add i1 i2, integral_const_mul, integral_const_mul]
      ring
    rw [← hexp]
    refine integral_nonneg fun U => ?_
    have e : (x * x) * a U ^ 2 + (-2 * x) * (a U * b U) + b U ^ 2 = (x * a U - b U) ^ 2 := by
      ring
    simp only
    rw [e]
    exact sq_nonneg _
  have hd := discrim_le_zero key
  unfold discrim at hd
  have hsq : (∫ U, a U * b U ∂haar d) ^ 2 ≤ (∫ U, a U ^ 2 ∂haar d) * ∫ U, b U ^ 2 ∂haar d := by
    nlinarith [hd]
  calc ∫ U, a U * b U ∂haar d ≤ |∫ U, a U * b U ∂haar d| := le_abs_self _
    _ ≤ Real.sqrt ((∫ U, a U ^ 2 ∂haar d) * ∫ U, b U ^ 2 ∂haar d) := Real.abs_le_sqrt hsq
    _ = Real.sqrt (∫ U, a U ^ 2 ∂haar d) * Real.sqrt (∫ U, b U ^ 2 ∂haar d) :=
      Real.sqrt_mul hα _

/-- Cauchy–Schwarz in `L²`. -/
private lemma accS_re_l2inner_le {M : Type} [Fintype M] [DecidableEq M] (a b : UG d → Vis d M)
    (ha : Continuous a) (hb : Continuous b) : RCLike.re (l2inner a b) ≤ l2 a * l2 b := by
  have hint1 : Integrable (fun U => ‖inner ℂ (a U) (b U)‖) (haar d) :=
    accS_integrable (ha.inner hb).norm
  have hint2 : Integrable (fun U => ‖a U‖ * ‖b U‖) (haar d) :=
    accS_integrable (ha.norm.mul hb.norm)
  calc RCLike.re (l2inner a b) ≤ ‖l2inner a b‖ := RCLike.re_le_norm _
    _ ≤ ∫ U, ‖inner ℂ (a U) (b U)‖ ∂haar d :=
      norm_integral_le_integral_norm (fun U => inner ℂ (a U) (b U))
    _ ≤ ∫ U, ‖a U‖ * ‖b U‖ ∂haar d :=
      integral_mono hint1 hint2 (fun U => norm_inner_le_norm (𝕜 := ℂ) (a U) (b U))
    _ ≤ Real.sqrt (∫ U, ‖a U‖ ^ 2 ∂haar d) * Real.sqrt (∫ U, ‖b U‖ ^ 2 ∂haar d) :=
      accS_real_cs _ _ ha.norm hb.norm
    _ = l2 a * l2 b := rfl

/-- `‖a + b‖² = ‖a‖² + ‖b‖² + 2 Re ⟨a, b⟩` in `L²`. -/
private lemma accS_l2sq_add {M : Type} [Fintype M] [DecidableEq M] (a b : UG d → Vis d M)
    (ha : Continuous a) (hb : Continuous b) :
    l2sq (fun U => a U + b U) = l2sq a + l2sq b + 2 * RCLike.re (l2inner a b) := by
  have h1 : Integrable (fun U => ‖a U‖ ^ 2) (haar d) := accS_integrable (ha.norm.pow 2)
  have h2 : Integrable (fun U => ‖b U‖ ^ 2) (haar d) := accS_integrable (hb.norm.pow 2)
  have h3 : Integrable (fun U => inner ℂ (a U) (b U)) (haar d) := accS_integrable (ha.inner hb)
  have h3' : Integrable (fun U => 2 * RCLike.re (inner ℂ (a U) (b U))) (haar d) :=
    accS_integrable (continuous_const.mul (RCLike.continuous_re.comp (ha.inner hb)))
  unfold l2sq l2inner
  simp_rw [norm_add_sq (𝕜 := ℂ)]
  have h13 : Integrable (fun U => ‖a U‖ ^ 2 + 2 * RCLike.re (inner ℂ (a U) (b U))) (haar d) :=
    h1.add h3'
  rw [integral_add h13 h2, integral_add h1 h3', integral_const_mul, integral_re h3]
  ring

private lemma accS_l2inner_sub_left {M : Type} [Fintype M] [DecidableEq M]
    (a b c : UG d → Vis d M) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    l2inner (fun U => a U - b U) c = l2inner a c - l2inner b c := by
  unfold l2inner
  simp_rw [inner_sub_left]
  exact integral_sub (accS_integrable (ha.inner hc)) (accS_integrable (hb.inner hc))

private lemma accS_l2inner_sub_right {M : Type} [Fintype M] [DecidableEq M]
    (a b c : UG d → Vis d M) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    l2inner a (fun U => b U - c U) = l2inner a b - l2inner a c := by
  unfold l2inner
  simp_rw [inner_sub_right]
  exact integral_sub (accS_integrable (ha.inner hb)) (accS_integrable (ha.inner hc))

/-- The triangle inequality in `L²`. -/
private lemma accS_l2_add_le {M : Type} [Fintype M] [DecidableEq M] (a b : UG d → Vis d M)
    (ha : Continuous a) (hb : Continuous b) : l2 (fun U => a U + b U) ≤ l2 a + l2 b := by
  have h1 := accS_l2sq_add a b ha hb
  have h2 := accS_re_l2inner_le a b ha hb
  have h3 := accS_l2_sq a
  have h4 := accS_l2_sq b
  have hle : l2sq (fun U => a U + b U) ≤ (l2 a + l2 b) ^ 2 := by
    rw [h1, add_sq, h3, h4]
    linarith
  calc l2 (fun U => a U + b U) = Real.sqrt (l2sq (fun U => a U + b U)) := rfl
    _ ≤ Real.sqrt ((l2 a + l2 b) ^ 2) := Real.sqrt_le_sqrt hle
    _ = l2 a + l2 b := Real.sqrt_sq (add_nonneg (accS_l2_nonneg a) (accS_l2_nonneg b))

/-- `L_{S,i}` is the best approximation from its range: if `L g = g` then
`‖F - L F‖ ≤ ‖F - g‖`. -/
private lemma accS_best_approx {M : Type} [Fintype M] [DecidableEq M] (S : Finset (Fin d))
    (i : Fin d) (F g : UG d → Vis d M) (hF : Continuous F) (hg : Continuous g)
    (hLg : linProj S i g = g) :
    l2sq (fun U => F U - linProj S i F U) ≤ l2sq (fun U => F U - g U) := by
  have hLF : Continuous (linProj S i F) := linProj_continuous S i F hF
  have hx : Continuous (fun U => F U - linProj S i F U) := hF.sub hLF
  have hy : Continuous (fun U => linProj S i F U - g U) := hLF.sub hg
  have horth : l2inner (fun U => F U - linProj S i F U) (fun U => linProj S i F U - g U) = 0 := by
    rw [accS_l2inner_sub_left F (linProj S i F) _ hF hLF hy,
      accS_l2inner_sub_right F (linProj S i F) g hF hLF hg,
      accS_l2inner_sub_right (linProj S i F) (linProj S i F) g hLF hLF hg,
      linProj_selfAdjoint S i F (linProj S i F) hF hLF, (linProj_idem_pythag S i F hF).1,
      linProj_selfAdjoint S i F g hF hg, hLg]
    ring
  have hsplit : (fun U => F U - g U) =
      fun U => (F U - linProj S i F U) + (linProj S i F U - g U) := by
    funext U
    abel
  rw [hsplit, accS_l2sq_add _ _ hx hy, horth]
  have := accS_l2sq_nonneg (fun U => linProj S i F U - g U)
  simp only [map_zero, mul_zero, add_zero]
  linarith

/-- Residual after a repeat-free step (`j ≠ i`): multiplication by `P_j` maps the range of
`L_{S,i}` into that of `L_{S ∪ {j}, i}`, and circuit isometries act on the coefficients. -/
private lemma accS_resid_ne {M M' : Type} [Fintype M] [DecidableEq M] [Fintype M']
    [DecidableEq M'] (W : Matrix (Fin d × M') (Fin d × M) ℂ) (hW : Wᴴ * W = 1)
    (S : Finset (Fin d)) (i j : Fin d) (hji : j ≠ i) (f : UG d → Vis d M) (hf : Continuous f) :
    l2 (fun U => mact W (pj U j (f U)) -
        linProj (insert j S) i (fun U => mact W (pj U j (f U))) U) ≤
      l2 (fun U => pj U j (f U - linProj S i f U)) := by
  have hLf : Continuous (linProj S i f) := linProj_continuous S i f hf
  have hF : Continuous (fun U => mact W (pj U j (f U))) := accS_mact_cont W (accS_pj_cont hf j)
  have hg : Continuous (fun U => mact W (pj U j (linProj S i f U))) :=
    accS_mact_cont W (accS_pj_cont hLf j)
  have hLg : linProj (insert j S) i (fun U => mact W (pj U j (linProj S i f U))) =
      fun U => mact W (pj U j (linProj S i f U)) := by
    rw [linProj_mact (insert j S) i W (fun U => pj U j (linProj S i f U)) (accS_pj_cont hLf j),
      (linProj_range_facts (M := M) S i).2.1 j hji f hf]
  have hba := accS_best_approx (insert j S) i _ _ hF hg hLg
  have heq : (fun U => mact W (pj U j (f U)) - mact W (pj U j (linProj S i f U))) =
      fun U => mact W (pj U j (f U - linProj S i f U)) := by
    funext U
    rw [accS_pj_sub, accS_mact_sub]
  rw [heq, accS_l2sq_mact W hW] at hba
  exact Real.sqrt_le_sqrt hba

/-- Residual after a repeat (`j = i ∈ S`): the extra term is `(I - L_i) P_i L_i f`, bounded by
`l6_bound`. -/
private lemma accS_resid_eq {M M' : Type} [Fintype M] [DecidableEq M] [Fintype M']
    [DecidableEq M'] (W : Matrix (Fin d × M') (Fin d × M) ℂ) (hW : Wᴴ * W = 1)
    (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (i : Fin d) (hi : i ∈ S)
    (f : UG d → Vis d M) (hf : Continuous f) :
    l2 (fun U => mact W (pj U i (f U)) - linProj S i (fun U => mact W (pj U i (f U))) U) ≤
      l2 (fun U => pj U i (f U - linProj S i f U)) + 2 / Real.sqrt d * l2 f := by
  have hLf : Continuous (linProj S i f) := linProj_continuous S i f hf
  have hG0 : Continuous (fun U => pj U i (linProj S i f U)) := accS_pj_cont hLf i
  have hLG0 : Continuous (linProj S i (fun U => pj U i (linProj S i f U))) :=
    linProj_continuous S i _ hG0
  have hF : Continuous (fun U => mact W (pj U i (f U))) := accS_mact_cont W (accS_pj_cont hf i)
  have hg : Continuous (fun U => mact W (linProj S i (fun U => pj U i (linProj S i f U)) U)) :=
    accS_mact_cont W hLG0
  have hLg : linProj S i (fun U => mact W (linProj S i (fun U => pj U i (linProj S i f U)) U)) =
      fun U => mact W (linProj S i (fun U => pj U i (linProj S i f U)) U) := by
    rw [linProj_mact S i W _ hLG0, (linProj_idem_pythag S i _ hG0).1]
  have hba := accS_best_approx S i _ _ hF hg hLg
  have heq : (fun U => mact W (pj U i (f U)) -
        mact W (linProj S i (fun U => pj U i (linProj S i f U)) U)) =
      fun U => mact W (pj U i (f U - linProj S i f U) +
        (pj U i (linProj S i f U) - linProj S i (fun U => pj U i (linProj S i f U)) U)) := by
    funext U
    rw [← accS_mact_sub, accS_pj_sub]
    congr 1
    abel
  rw [heq, accS_l2sq_mact W hW] at hba
  calc l2 (fun U => mact W (pj U i (f U)) - linProj S i (fun U => mact W (pj U i (f U))) U)
      ≤ l2 (fun U => pj U i (f U - linProj S i f U) +
          (pj U i (linProj S i f U) - linProj S i (fun U => pj U i (linProj S i f U)) U)) :=
        Real.sqrt_le_sqrt hba
    _ ≤ l2 (fun U => pj U i (f U - linProj S i f U)) +
          l2 (fun U => pj U i (linProj S i f U) -
            linProj S i (fun U => pj U i (linProj S i f U)) U) :=
        accS_l2_add_le _ _ (accS_pj_cont (hf.sub hLf) i) (hG0.sub hLG0)
    _ ≤ l2 (fun U => pj U i (f U - linProj S i f U)) + 2 / Real.sqrt d * l2 f := by
        gcongr
        exact l6_bound S hS i hi f hf

/-- A new label starts with zero residual. -/
private lemma accS_resid_new {M M' : Type} [Fintype M] [DecidableEq M] [Fintype M']
    [DecidableEq M'] (W : Matrix (Fin d × M') (Fin d × M) ℂ) (S : Finset (Fin d)) (j : Fin d)
    (hj : j ∉ S) (f : UG d → Vis d M) (hf : Continuous f) (hdep : DependsOn S f) :
    l2 (fun U => mact W (pj U j (f U)) -
        linProj (insert j S) j (fun U => mact W (pj U j (f U))) U) = 0 := by
  rw [linProj_mact (insert j S) j W (fun U => pj U j (f U)) (accS_pj_cont hf j),
    (linProj_range_facts (M := M) S j).2.2 hj f hf hdep]
  simp [l2, l2sq]

omit [NeZero d] in
private lemma accS_small_mono {n k : ℕ} (hn : Small d n) (hk : k ≤ n) : Small d k := by
  unfold Small at *
  exact le_trans (Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left (by omega) 2)) hn

omit [NeZero d] in
private lemma accS_small_400 {k : ℕ} (hk : Small d k) : 400 * k ^ 2 ≤ d := by
  unfold Small at hk
  exact le_trans (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (Nat.le_succ k) 2)) hk

omit [NeZero d] in
private lemma accS_card_labels {t : ℕ} (h : Fin t → Fin d) : (labels h).card ≤ t := by
  unfold labels
  calc (Finset.univ.image h).card ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
    _ = t := by simp

omit [NeZero d] in
/-- Reindexing histories of length `t + 1` by their last outcome. -/
private lemma accS_sum_hsnoc {X : Type} [AddCommMonoid X] (t : ℕ)
    (G : (Fin (t + 1) → Fin d) → X) :
    ∑ h' : Fin (t + 1) → Fin d, G h' = ∑ h : Fin t → Fin d, ∑ j : Fin d, G (hsnoc h j) := by
  let e : Fin d × (Fin t → Fin d) ≃ (Fin (t + 1) → Fin d) :=
    { toFun := fun p => hsnoc p.2 p.1
      invFun := fun h' => (h' (Fin.last t), Fin.init h')
      left_inv := fun p => by simp [hsnoc]
      right_inv := fun h' => by simp [hsnoc] }
  rw [Finset.sum_comm, ← Fintype.sum_prod_type' (fun j h => G (hsnoc h j))]
  exact (Fintype.sum_equiv e (fun p => G (hsnoc p.2 p.1)) G (fun p => rfl)).symm

/-- Cauchy–Schwarz for double sums. -/
private lemma accS_cs_double {α β : Type} (s : Finset α) (t : α → Finset β) (x y : α → β → ℝ) :
    ∑ a ∈ s, ∑ b ∈ t a, x a b * y a b ≤
      Real.sqrt (∑ a ∈ s, ∑ b ∈ t a, x a b ^ 2) * Real.sqrt (∑ a ∈ s, ∑ b ∈ t a, y a b ^ 2) := by
  rw [Finset.sum_sigma' s t (fun a b => x a b * y a b), Finset.sum_sigma' s t (fun a b => x a b ^ 2),
    Finset.sum_sigma' s t (fun a b => y a b ^ 2)]
  exact Real.sum_mul_le_sqrt_mul_sqrt (s.sigma t) (fun p : (Σ _ : α, β) => x p.1 p.2)
    (fun p : (Σ _ : α, β) => y p.1 p.2)

private lemma accS_cs_double_sqrt {α β : Type} (s : Finset α) (t : α → Finset β)
    (x y : α → β → ℝ) (hx : ∀ a b, 0 ≤ x a b) (hy : ∀ a b, 0 ≤ y a b) :
    ∑ a ∈ s, ∑ b ∈ t a, Real.sqrt (x a b) * Real.sqrt (y a b) ≤
      Real.sqrt (∑ a ∈ s, ∑ b ∈ t a, x a b) * Real.sqrt (∑ a ∈ s, ∑ b ∈ t a, y a b) := by
  have h := accS_cs_double s t (fun a b => Real.sqrt (x a b)) (fun a b => Real.sqrt (y a b))
  have e1 : ∀ a b, Real.sqrt (x a b) ^ 2 = x a b := fun a b => Real.sq_sqrt (hx a b)
  have e2 : ∀ a b, Real.sqrt (y a b) ^ 2 = y a b := fun a b => Real.sq_sqrt (hy a b)
  simp only [e1, e2] at h
  exact h

/-- One history and one label: Cauchy–Schwarz, and the overlap (Hellinger) estimate
`s y_i - b x_i ≤ √(s b) √(2 (s b - ⟨x, y⟩))` for `‖x‖ = s`, `‖y‖ = b`. -/
private lemma accS_overlap_one {ι : Type} [Fintype ι] (x y : ι → ℝ) (s b : ℝ) (hs : 0 ≤ s)
    (hb : 0 ≤ b) (hx : ∑ j, x j ^ 2 = s ^ 2) (hy : ∑ j, y j ^ 2 = b ^ 2) :
    0 ≤ s * b - ∑ j, x j * y j ∧
    ∀ i, s * y i - b * x i ≤ Real.sqrt (s * b) * Real.sqrt (2 * (s * b - ∑ j, x j * y j)) := by
  have hcs : ∑ j, x j * y j ≤ s * b := by
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y
    rwa [hx, hy, Real.sqrt_sq hs, Real.sqrt_sq hb] at this
  refine ⟨by linarith, fun i => ?_⟩
  have hsum : ∑ j, (s * y j - b * x j) ^ 2 = 2 * (s * b) * (s * b - ∑ j, x j * y j) := by
    have e : ∀ j, (s * y j - b * x j) ^ 2 =
        s ^ 2 * y j ^ 2 + b ^ 2 * x j ^ 2 - 2 * (s * b) * (x j * y j) := fun j => by ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hx, hy]
    ring
  have hi : (s * y i - b * x i) ^ 2 ≤ 2 * (s * b) * (s * b - ∑ j, x j * y j) := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun j => (s * y j - b * x j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc s * y i - b * x i ≤ |s * y i - b * x i| := le_abs_self _
    _ ≤ Real.sqrt (2 * (s * b) * (s * b - ∑ j, x j * y j)) := Real.abs_le_sqrt hi
    _ = Real.sqrt (s * b) * Real.sqrt (2 * (s * b - ∑ j, x j * y j)) := by
      rw [← Real.sqrt_mul (mul_nonneg hs hb)]
      congr 1
      ring

/-- `Σ_{h, i ∈ S(h)} s_{hi}² ≤ Σ_{h, j} s_{hj}² = 1`. -/
private lemma accS_sum_next_sq {H L : Type} [Fintype H] [Fintype L] (S : H → Finset L)
    (s : H → ℝ) (sn : H → L → ℝ) (hs1 : ∑ h, s h ^ 2 = 1)
    (hs2 : ∀ h, ∑ j, sn h j ^ 2 = s h ^ 2) : ∑ h, ∑ i ∈ S h, sn h i ^ 2 ≤ 1 := by
  calc ∑ h, ∑ i ∈ S h, sn h i ^ 2 ≤ ∑ h, ∑ j, sn h j ^ 2 :=
        Finset.sum_le_sum fun h _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = ∑ h, s h ^ 2 := Finset.sum_congr rfl fun h _ => hs2 h
    _ = 1 := hs1

/-- The overlap argument of `sec:accum` on abstract nonnegative weights. -/
private lemma accS_overlap {H L : Type} [Fintype H] [Fintype L]
    (S : H → Finset L) (s : H → ℝ) (sn : H → L → ℝ) (b : H → L → ℝ) (r : H → L → L → ℝ)
    (A : ℝ) (hs : ∀ h, 0 ≤ s h) (hb : ∀ h i, 0 ≤ b h i)
    (hs1 : ∑ h, s h ^ 2 = 1) (hs2 : ∀ h, ∑ j, sn h j ^ 2 = s h ^ 2)
    (hrb : ∀ h i, ∑ j, r h i j ^ 2 = b h i ^ 2)
    (hA : ∑ h, ∑ i ∈ S h, b h i ^ 2 ≤ A) :
    0 ≤ (∑ h, ∑ i ∈ S h, s h * b h i) - ∑ h, ∑ i ∈ S h, ∑ j, sn h j * r h i j ∧
    ∑ h, ∑ i ∈ S h, s h * r h i i ≤ Real.sqrt A + Real.sqrt (2 * (∑ h, ∑ i ∈ S h, s h * b h i) *
      ((∑ h, ∑ i ∈ S h, s h * b h i) - ∑ h, ∑ i ∈ S h, ∑ j, sn h j * r h i j)) := by
  have hov := fun h i =>
    accS_overlap_one (sn h) (r h i) (s h) (b h i) (hs h) (hb h i) (hs2 h) (hrb h i)
  have hD : (∑ h, ∑ i ∈ S h, s h * b h i) - ∑ h, ∑ i ∈ S h, ∑ j, sn h j * r h i j =
      ∑ h, ∑ i ∈ S h, (s h * b h i - ∑ j, sn h j * r h i j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun h _ => (Finset.sum_sub_distrib ..).symm
  have hYnn : 0 ≤ ∑ h, ∑ i ∈ S h, s h * b h i :=
    Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun i _ => mul_nonneg (hs h) (hb h i)
  have hDnn : 0 ≤ (∑ h, ∑ i ∈ S h, s h * b h i) - ∑ h, ∑ i ∈ S h, ∑ j, sn h j * r h i j := by
    rw [hD]
    exact Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun i _ => (hov h i).1
  refine ⟨hDnn, ?_⟩
  have hT1 : ∑ h, ∑ i ∈ S h, s h * r h i i ≤
      ∑ h, ∑ i ∈ S h, b h i * sn h i +
        ∑ h, ∑ i ∈ S h, Real.sqrt (s h * b h i) *
          Real.sqrt (2 * (s h * b h i - ∑ j, sn h j * r h i j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    linarith [(hov h i).2 i]
  have hT2 : ∑ h, ∑ i ∈ S h, b h i * sn h i ≤ Real.sqrt A := by
    calc ∑ h, ∑ i ∈ S h, b h i * sn h i
        ≤ Real.sqrt (∑ h, ∑ i ∈ S h, b h i ^ 2) * Real.sqrt (∑ h, ∑ i ∈ S h, sn h i ^ 2) :=
          accS_cs_double _ _ _ _
      _ ≤ Real.sqrt A * 1 :=
          mul_le_mul (Real.sqrt_le_sqrt hA)
            (Real.sqrt_le_one.2 (accS_sum_next_sq S s sn hs1 hs2))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt A := mul_one _
  have hT3 : ∑ h, ∑ i ∈ S h, Real.sqrt (s h * b h i) *
        Real.sqrt (2 * (s h * b h i - ∑ j, sn h j * r h i j)) ≤
      Real.sqrt (2 * (∑ h, ∑ i ∈ S h, s h * b h i) *
        ((∑ h, ∑ i ∈ S h, s h * b h i) - ∑ h, ∑ i ∈ S h, ∑ j, sn h j * r h i j)) := by
    have e : ∑ h, ∑ i ∈ S h, 2 * (s h * b h i - ∑ j, sn h j * r h i j) =
        2 * ((∑ h, ∑ i ∈ S h, s h * b h i) - ∑ h, ∑ i ∈ S h, ∑ j, sn h j * r h i j) := by
      rw [hD, Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ => (Finset.mul_sum ..).symm
    calc ∑ h, ∑ i ∈ S h, Real.sqrt (s h * b h i) *
          Real.sqrt (2 * (s h * b h i - ∑ j, sn h j * r h i j))
        ≤ Real.sqrt (∑ h, ∑ i ∈ S h, s h * b h i) *
            Real.sqrt (∑ h, ∑ i ∈ S h, 2 * (s h * b h i - ∑ j, sn h j * r h i j)) :=
          accS_cs_double_sqrt _ _ _ _ (fun h i => mul_nonneg (hs h) (hb h i))
            (fun h i => by linarith [(hov h i).1])
      _ = _ := by
          rw [e, ← Real.sqrt_mul hYnn]
          congr 1
          ring
  linarith

/-- The `Y` recurrence on abstract nonnegative weights. -/
private lemma accS_Ystep {H L : Type} [Fintype H] [Fintype L] [DecidableEq L]
    (S : H → Finset L) (s : H → ℝ) (sn : H → L → ℝ) (bn : H → L → L → ℝ)
    (r : H → L → L → ℝ) (c : ℝ) (t : ℕ) (hc : 0 ≤ c) (hsn : ∀ h j, 0 ≤ sn h j)
    (hs1 : ∑ h, s h ^ 2 = 1) (hs2 : ∀ h, ∑ j, sn h j ^ 2 = s h ^ 2)
    (hcard : ∀ h, (S h).card ≤ t)
    (hb : ∀ h j, ∀ i ∈ S h, bn h j i ≤ r h i j + if j = i then c * s h else 0)
    (hnew : ∀ h j, j ∉ S h → bn h j j = 0) :
    ∑ h, ∑ j, ∑ i ∈ insert j (S h), sn h j * bn h j i ≤
      (∑ h, ∑ i ∈ S h, ∑ j, sn h j * r h i j) + c * Real.sqrt t := by
  have step : ∀ h j, ∑ i ∈ insert j (S h), sn h j * bn h j i ≤
      ∑ i ∈ S h, (sn h j * r h i j + sn h j * (if j = i then c * s h else 0)) := by
    intro h j
    have hrest : ∑ i ∈ insert j (S h), sn h j * bn h j i = ∑ i ∈ S h, sn h j * bn h j i := by
      by_cases hj : j ∈ S h
      · rw [Finset.insert_eq_of_mem hj]
      · rw [Finset.sum_insert hj, hnew h j hj, mul_zero, zero_add]
    rw [hrest]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hb h j i hi) (hsn h j)
  have hite : ∀ h i, ∑ j, sn h j * (if j = i then c * s h else 0) = sn h i * (c * s h) := by
    intro h i
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp
  have hsq2 : ∑ h, ∑ i ∈ S h, s h ^ 2 ≤ t := by
    calc ∑ h, ∑ i ∈ S h, s h ^ 2 = ∑ h, ((S h).card : ℝ) * s h ^ 2 := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ h, (t : ℝ) * s h ^ 2 :=
          Finset.sum_le_sum fun h _ =>
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard h) (sq_nonneg _)
      _ = t := by rw [← Finset.mul_sum, hs1, mul_one]
  have hcross : ∑ h, ∑ i ∈ S h, sn h i * s h ≤ Real.sqrt t := by
    calc ∑ h, ∑ i ∈ S h, sn h i * s h
        ≤ Real.sqrt (∑ h, ∑ i ∈ S h, sn h i ^ 2) * Real.sqrt (∑ h, ∑ i ∈ S h, s h ^ 2) :=
          accS_cs_double _ _ _ _
      _ ≤ 1 * Real.sqrt t :=
          mul_le_mul (Real.sqrt_le_one.2 (accS_sum_next_sq S s sn hs1 hs2))
            (Real.sqrt_le_sqrt hsq2) (Real.sqrt_nonneg _) zero_le_one
      _ = Real.sqrt t := one_mul _
  have hswap : ∀ h, ∑ j, ∑ i ∈ S h, (sn h j * r h i j + sn h j * (if j = i then c * s h else 0)) =
      ∑ i ∈ S h, ∑ j, sn h j * r h i j + c * ∑ i ∈ S h, sn h i * s h := by
    intro h
    calc ∑ j, ∑ i ∈ S h, (sn h j * r h i j + sn h j * (if j = i then c * s h else 0))
        = ∑ i ∈ S h, ∑ j, (sn h j * r h i j + sn h j * (if j = i then c * s h else 0)) :=
          Finset.sum_comm
      _ = ∑ i ∈ S h, (∑ j, sn h j * r h i j + sn h i * (c * s h)) :=
          Finset.sum_congr rfl fun i _ => by rw [Finset.sum_add_distrib, hite h i]
      _ = ∑ i ∈ S h, ∑ j, sn h j * r h i j + c * ∑ i ∈ S h, sn h i * s h := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
  calc ∑ h, ∑ j, ∑ i ∈ insert j (S h), sn h j * bn h j i
      ≤ ∑ h, ∑ j, ∑ i ∈ S h, (sn h j * r h i j + sn h j * (if j = i then c * s h else 0)) :=
        Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun j _ => step h j
    _ = (∑ h, ∑ i ∈ S h, ∑ j, sn h j * r h i j) + c * ∑ h, ∑ i ∈ S h, sn h i * s h := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun h _ => hswap h
    _ ≤ (∑ h, ∑ i ∈ S h, ∑ j, sn h j * r h i j) + c * Real.sqrt t := by
        gcongr

end Aux

/-! ### One step of the true and comparison processes -/

private lemma accS_trueVec_hsnoc (t : ℕ) (h : Fin t → Fin d) (j : Fin d) (U : UG d) :
    trueVec E V ψ (t + 1) (hsnoc h j) U = mact (V t) (pj U j (trueVec E V ψ t h U)) := by
  obtain ⟨-, h2, h3, -⟩ := labels_hsnoc h j
  show mact (V t) (pj U ((hsnoc h j) (Fin.last t)) (trueVec E V ψ t (Fin.init (hsnoc h j)) U)) = _
  rw [h2, h3]

private lemma accS_compVec_hsnoc (t : ℕ) (h : Fin t → Fin d) (j : Fin d) :
    compVec E V ψ (t + 1) (hsnoc h j) = visAct (V t) (split (labels h) (compVec E V ψ t h) j) := by
  obtain ⟨-, h2, h3, -⟩ := labels_hsnoc h j
  show visAct (V t) (split (labels (Fin.init (hsnoc h j))) (compVec E V ψ t (Fin.init (hsnoc h j)))
    ((hsnoc h j) (Fin.last t))) = _
  rw [h2, h3]

private lemma accS_sTerm_sq (t : ℕ) (h : Fin t → Fin d) :
    sTerm E V ψ t h ^ 2 = (l2sq (trueVec E V ψ t h) + ‖compVec E V ψ t h‖ ^ 2) / 2 :=
  Real.sq_sqrt (div_nonneg (add_nonneg (accS_l2sq_nonneg _) (sq_nonneg _)) (by norm_num))

/-- `2 δ ‖f_h‖ ≤ 3 δ s_h`, since `s_h² ≥ ‖f_h‖²/2`. -/
private lemma accS_two_l2_le (t : ℕ) (h : Fin t → Fin d) :
    2 / Real.sqrt d * l2 (trueVec E V ψ t h) ≤ 3 / Real.sqrt d * sTerm E V ψ t h := by
  have ha := accS_l2sq_nonneg (trueVec E V ψ t h)
  have hb := sq_nonneg ‖compVec E V ψ t h‖
  have h1 : l2 (trueVec E V ψ t h) ^ 2 = l2sq (trueVec E V ψ t h) := accS_l2_sq _
  have h2 := accS_sTerm_sq E V ψ t h
  have h3 := accS_l2_nonneg (trueVec E V ψ t h)
  have h4 : 0 ≤ sTerm E V ψ t h := Real.sqrt_nonneg _
  have hkey : 2 * l2 (trueVec E V ψ t h) ≤ 3 * sTerm E V ψ t h := by
    calc 2 * l2 (trueVec E V ψ t h) = Real.sqrt ((2 * l2 (trueVec E V ψ t h)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((3 * sTerm E V ψ t h) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [mul_pow, mul_pow, h1, h2]; linarith)
      _ = 3 * sTerm E V ψ t h := Real.sqrt_sq (by positivity)
  have hd : 0 ≤ 1 / Real.sqrt d := by positivity
  calc 2 / Real.sqrt d * l2 (trueVec E V ψ t h) =
        1 / Real.sqrt d * (2 * l2 (trueVec E V ψ t h)) := by ring
    _ ≤ 1 / Real.sqrt d * (3 * sTerm E V ψ t h) := mul_le_mul_of_nonneg_left hkey hd
    _ = 3 / Real.sqrt d * sTerm E V ψ t h := by ring

/-- Normalizations: `Σ_h s_h² = 1`, `Σ_j s_{hj}² = s_h²`, `Σ_j r_{h,i,j}² = b_{h,i}²`. -/
theorem s_r_sums (hV : ∀ s, (V s)ᴴ * V s = 1) (hψ : ‖ψ‖ = 1) (n : ℕ) (hn : Small d n)
    (t : ℕ) (ht : t < n) :
    ∑ h : Fin t → Fin d, sTerm E V ψ t h ^ 2 = 1 ∧
    (∀ h : Fin t → Fin d, ∑ j : Fin d, sTerm E V ψ (t + 1) (hsnoc h j) ^ 2 = sTerm E V ψ t h ^ 2) ∧
    (∀ (h : Fin t → Fin d) (i : Fin d), ∑ j : Fin d, rres E V ψ t h i j ^ 2 = bres E V ψ t h i ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [accS_sTerm_sq E V ψ t]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    have h1 : ∑ h : Fin t → Fin d, l2sq (trueVec E V ψ t h) = 1 := by
      rw [accS_sum_l2sq (fun h => trueVec E V ψ t h) (fun h => (trueVec_props E V ψ t h).1)]
      have hU : ∀ U, ∑ h : Fin t → Fin d, ‖trueVec E V ψ t h U‖ ^ 2 = 1 := fun U => by
        rw [(trueVec_props E V ψ t (fun _ => 0)).2.2 hV U, hψ, one_pow]
      simp_rw [hU]
      simp
    have h2 : ∑ h : Fin t → Fin d, ‖compVec E V ψ t h‖ ^ 2 = 1 := by
      rw [(compVec_props E V ψ hV n hn t ht.le).2, hψ, one_pow]
    rw [h1, h2]
    norm_num
  · intro h
    rw [accS_sTerm_sq E V ψ t h]
    simp_rw [accS_sTerm_sq E V ψ (t + 1)]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    congr 2
    · have e : ∀ j, l2sq (trueVec E V ψ (t + 1) (hsnoc h j)) =
          l2sq (fun U => pj U j (trueVec E V ψ t h U)) := by
        intro j
        have hF : trueVec E V ψ (t + 1) (hsnoc h j) =
            fun U => mact (V t) (pj U j (trueVec E V ψ t h U)) :=
          funext (accS_trueVec_hsnoc E V ψ t h j)
        rw [hF]
        exact accS_l2sq_mact (V t) (hV t) _
      simp_rw [e]
      exact accS_sum_l2sq_pj _ (trueVec_props E V ψ t h).1
    · have e : ∀ j, ‖compVec E V ψ (t + 1) (hsnoc h j)‖ =
          ‖split (labels h) (compVec E V ψ t h) j‖ := by
        intro j
        rw [accS_compVec_hsnoc E V ψ t h j]
        exact (norm_visAct (V t) (hV t) _).1
      simp_rw [e]
      exact split_norm (labels h) (accS_small_mono hn ((accS_card_labels h).trans ht.le)) _
        ((compVec_props E V ψ hV n hn t ht.le).1 h)
  · intro h i
    have hf := (trueVec_props E V ψ t h).1
    have hg : Continuous (fun U => trueVec E V ψ t h U - linProj (labels h) i (trueVec E V ψ t h) U) :=
      hf.sub (linProj_continuous _ _ _ hf)
    unfold rres bres
    simp_rw [accS_l2_sq]
    exact accS_sum_l2sq_pj _ hg

/-- The residual recurrence (eq. `noise-recurrence`) and zero residual for new labels. -/
theorem bres_step (hV : ∀ s, (V s)ᴴ * V s = 1) (n : ℕ) (hn : Small d n) (t : ℕ) (ht : t < n)
    (h : Fin t → Fin d) (j : Fin d) :
    (∀ i ∈ labels h, bres E V ψ (t + 1) (hsnoc h j) i ≤
      rres E V ψ t h i j + if j = i then 3 / Real.sqrt d * sTerm E V ψ t h else 0) ∧
    (j ∉ labels h → bres E V ψ (t + 1) (hsnoc h j) j = 0) := by
  have hlab : labels (hsnoc h j) = insert j (labels h) := (labels_hsnoc h j).1
  have hf : Continuous (trueVec E V ψ t h) := (trueVec_props E V ψ t h).1
  have hF : trueVec E V ψ (t + 1) (hsnoc h j) =
      fun U => mact (V t) (pj U j (trueVec E V ψ t h U)) :=
    funext (accS_trueVec_hsnoc E V ψ t h j)
  have h400 : 400 * (labels h).card ^ 2 ≤ d :=
    accS_small_400 (accS_small_mono hn ((accS_card_labels h).trans ht.le))
  refine ⟨fun i hi => ?_, fun hj => ?_⟩
  · unfold bres rres
    rw [hF, hlab]
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl, Finset.insert_eq_of_mem hi]
      refine (accS_resid_eq (V t) (hV t) (labels h) h400 _ hi _ hf).trans ?_
      exact add_le_add (le_refl _) (accS_two_l2_le E V ψ t h)
    · rw [if_neg hji, add_zero]
      exact accS_resid_ne (V t) (hV t) (labels h) i j hji _ hf
  · unfold bres
    rw [hF, hlab]
    exact accS_resid_new (V t) (labels h) j hj _ hf (trueVec_props E V ψ t h).2.1

/-- `D_t ≥ 0` and `T_t ≤ √A_t + √(2 Y_t D_t)` (the overlap argument). -/
theorem D_nonneg_T_le (hV : ∀ s, (V s)ᴴ * V s = 1) (hψ : ‖ψ‖ = 1) (n : ℕ) (hn : Small d n)
    (t : ℕ) (ht : t < n) :
    0 ≤ Dpot E V ψ t ∧
      Tpot E V ψ t ≤ Real.sqrt (Apot E V ψ t) + Real.sqrt (2 * Ypot E V ψ t * Dpot E V ψ t) := by
  obtain ⟨hs1, hs2, hrb⟩ := s_r_sums E V ψ hV hψ n hn t ht
  have hA : ∑ h : Fin t → Fin d, ∑ i ∈ labels h, bres E V ψ t h i ^ 2 ≤ Apot E V ψ t := by
    unfold Apot
    have := Finset.sum_nonneg (fun (h : Fin t → Fin d) (_ : h ∈ Finset.univ) =>
      accS_l2sq_nonneg (fun U => trueVec E V ψ t h U - encVec E V ψ t h U))
    linarith
  unfold Dpot Ypot Tpot
  exact accS_overlap (fun h : Fin t → Fin d => labels h) (sTerm E V ψ t)
    (fun h j => sTerm E V ψ (t + 1) (hsnoc h j)) (bres E V ψ t) (rres E V ψ t) (Apot E V ψ t)
    (fun _ => Real.sqrt_nonneg _) (fun _ _ => accS_l2_nonneg _) hs1 hs2 hrb hA

/-- `Y_{t+1} ≤ Y_t - D_t + 3 δ √t`. -/
theorem Y_step (hV : ∀ s, (V s)ᴴ * V s = 1) (hψ : ‖ψ‖ = 1) (n : ℕ) (hn : Small d n)
    (t : ℕ) (ht : t < n) :
    Ypot E V ψ (t + 1) ≤ Ypot E V ψ t - Dpot E V ψ t + 3 / Real.sqrt d * Real.sqrt t := by
  obtain ⟨hs1, hs2, -⟩ := s_r_sums E V ψ hV hψ n hn t ht
  have key := accS_Ystep (fun h : Fin t → Fin d => labels h) (sTerm E V ψ t)
    (fun h j => sTerm E V ψ (t + 1) (hsnoc h j)) (fun h j i => bres E V ψ (t + 1) (hsnoc h j) i)
    (rres E V ψ t) (3 / Real.sqrt d) t (by positivity) (fun _ _ => Real.sqrt_nonneg _) hs1 hs2
    (fun h => accS_card_labels h)
    (fun h j i hi => (bres_step E V ψ hV n hn t ht h j).1 i hi)
    (fun h j hj => (bres_step E V ψ hV n hn t ht h j).2 hj)
  have hY1 : Ypot E V ψ (t + 1) = ∑ h : Fin t → Fin d, ∑ j : Fin d, ∑ i ∈ insert j (labels h),
      sTerm E V ψ (t + 1) (hsnoc h j) * bres E V ψ (t + 1) (hsnoc h j) i := by
    unfold Ypot
    rw [accS_sum_hsnoc t]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun j _ => ?_
    rw [(labels_hsnoc h j).1]
  have hYD : Ypot E V ψ t - Dpot E V ψ t = ∑ h : Fin t → Fin d, ∑ i ∈ labels h, ∑ j : Fin d,
      sTerm E V ψ (t + 1) (hsnoc h j) * rres E V ψ t h i j := by
    unfold Dpot
    ring
  rw [hY1, hYD]
  exact key

/-- Initial values and signs. -/
theorem pot_init (t : ℕ) :
    Apot E V ψ 0 = 0 ∧ Ypot E V ψ 0 = 0 ∧ 0 ≤ Apot E V ψ t ∧ 0 ≤ Ypot E V ψ t := by
  have hlab0 : ∀ h : Fin 0 → Fin d, labels h = ∅ := fun h => by
    unfold labels
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Apot
    simp only [hlab0, Finset.sum_empty, Finset.sum_const_zero, add_zero]
    refine Finset.sum_eq_zero fun h _ => ?_
    have hz : (fun U => trueVec E V ψ 0 h U - encVec E V ψ 0 h U) = fun _ => 0 := by
      funext U
      show ψ - gam (labels h) (embed0 ψ) U = 0
      rw [hlab0, gam_embed0, sub_self]
    rw [hz]
    simp [l2sq]
  · unfold Ypot
    simp only [hlab0, Finset.sum_empty, Finset.sum_const_zero]
  · unfold Apot
    exact add_nonneg (Finset.sum_nonneg fun h _ => accS_l2sq_nonneg _)
      (Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
  · unfold Ypot
    exact Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (Real.sqrt_nonneg _) (accS_l2_nonneg _)

end

end Indefinite.HM
