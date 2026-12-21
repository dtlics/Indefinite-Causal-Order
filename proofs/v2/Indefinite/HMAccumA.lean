import Indefinite.HMAccumStep

/-!
# Lemma 7 blueprint: the recurrence for `A_t` (eq. `noise-repetitions`)

Paper (`sec:accum`): "For the histories use `f_{hj} - g_{hj} = P_j(f_h - g_h) + e_j + R_j` before
the next known operation. The squared errors from one call cost `O((t+1)δ²)` and the cross term
with `R` costs `O(δ√A_t)`. For an old label, `P_i e_i = e_i` and `L_i g_h = g_h` give
`|⟨P_i(f_h - g_h), e_i⟩| ≲ s_h (δ²‖f_h - g_h‖ + δ r_{h,i,i})`."

Constants: `‖R‖ ≤ 64δ‖w‖`, `‖e_i‖ ≤ 4δ‖w‖`, `‖L_i e_i‖ ≤ 8δ²‖w‖`, `‖w_h‖ ≤ √2 s_h`, `tδ ≤ 1/100`.
-/

open Matrix QIT MeasureTheory

namespace Indefinite.HM

noncomputable section

variable {d : ℕ} [NeZero d]
variable (E : ℕ → Type) [∀ t, Fintype (E t)] [∀ t, DecidableEq (E t)]
  (V : ∀ t, Matrix (Fin d × E (t + 1)) (Fin d × E t) ℂ) (ψ : Vis d (E 0))

/-! ### Auxiliary lemmas -/

section Aux

variable {M : Type} [Fintype M] [DecidableEq M]

private lemma accA_integ {X : Type} [NormedAddCommGroup X] {F : UG d → X}
    (hF : Continuous F) : Integrable F (haar d) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma accA_l2sq_nonneg {X : Type} [NormedAddCommGroup X] (f : UG d → X) :
    0 ≤ l2sq f :=
  integral_nonneg fun _ => sq_nonneg _

private lemma accA_l2_nonneg {X : Type} [NormedAddCommGroup X] (f : UG d → X) : 0 ≤ l2 f :=
  Real.sqrt_nonneg _

private lemma accA_l2_sq {X : Type} [NormedAddCommGroup X] (f : UG d → X) :
    l2 f ^ 2 = l2sq f :=
  Real.sq_sqrt (accA_l2sq_nonneg f)

omit [NeZero d] in
private lemma accA_small_mono {k n : ℕ} (hk : k ≤ n) (hn : Small d n) : Small d k := by
  unfold Small at *
  calc 10000 * (k + 1) ^ 2 ≤ 10000 * (n + 1) ^ 2 := by gcongr
    _ ≤ d := hn

omit [NeZero d] in
private lemma accA_sqrt_d {n : ℕ} (hn : Small d n) : 100 * ((n : ℝ) + 1) ≤ Real.sqrt d := by
  apply Real.le_sqrt_of_sq_le
  have h : 10000 * (n + 1) ^ 2 ≤ d := hn
  have h' : (10000 * ((n : ℝ) + 1) ^ 2) ≤ (d : ℝ) := by exact_mod_cast h
  nlinarith

omit [NeZero d] in
private lemma accA_card_labels {t : ℕ} (h : Fin t → Fin d) : (labels h).card ≤ t := by
  unfold labels
  calc (Finset.univ.image h).card ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
    _ = t := by simp

/-- Histories of length `t + 1` are pairs (history of length `t`, last outcome). -/
private def accA_snocE (t : ℕ) : (Fin t → Fin d) × Fin d ≃ (Fin (t + 1) → Fin d) where
  toFun p := hsnoc p.1 p.2
  invFun h' := (Fin.init h', h' (Fin.last t))
  left_inv p := by simp [hsnoc]
  right_inv h' := by simp [hsnoc]

omit [NeZero d] in
private lemma accA_sum_snoc {β : Type*} [AddCommMonoid β] (t : ℕ)
    (F : (Fin (t + 1) → Fin d) → β) :
    ∑ h' : Fin (t + 1) → Fin d, F h' = ∑ h : Fin t → Fin d, ∑ j : Fin d, F (hsnoc h j) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (accA_snocE t) (fun p => F (hsnoc p.1 p.2)) F fun _ => rfl).symm

omit [NeZero d] [Fintype M] in
private lemma accA_colProj_cont (j : Fin d) :
    Continuous (fun U : UG d => colProj (M := M) U j) := by
  apply continuous_matrix
  intro a b
  unfold colProj ICO.SwitchObservable.basisProjection
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply]
  exact (((continuous_subtype_val.matrix_mul continuous_const).matrix_mul
    continuous_subtype_val.matrix_conjTranspose).matrix_elem a.1 b.1).mul continuous_const

omit [NeZero d] in
private lemma accA_pj_cont (j : Fin d) {x : UG d → Vis d M} (hx : Continuous x) :
    Continuous (fun U => pj U j (x U)) := by
  unfold pj mact
  exact (PiLp.continuous_toLp 2 _).comp
    ((accA_colProj_cont j).matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp hx))

/-- Cauchy–Schwarz for integrals of continuous real functions. -/
private lemma accA_cs {F G : UG d → ℝ} (hF : Continuous F) (hG : Continuous G) :
    ∫ U, F U * G U ∂haar d ≤
      Real.sqrt (∫ U, F U ^ 2 ∂haar d) * Real.sqrt (∫ U, G U ^ 2 ∂haar d) := by
  have ha : 0 ≤ ∫ U, F U ^ 2 ∂haar d := integral_nonneg fun _ => sq_nonneg _
  have key : ∀ x : ℝ, 0 ≤ (∫ U, F U ^ 2 ∂haar d) * (x * x) +
      (-2 * ∫ U, F U * G U ∂haar d) * x + ∫ U, G U ^ 2 ∂haar d := by
    intro x
    have h1 : ∫ U, (x * F U - G U) ^ 2 ∂haar d = (∫ U, F U ^ 2 ∂haar d) * (x * x) +
        (-2 * ∫ U, F U * G U ∂haar d) * x + ∫ U, G U ^ 2 ∂haar d := by
      have e : (fun U => (x * F U - G U) ^ 2) =
          fun U => x * x * F U ^ 2 + (-2 * x * (F U * G U) + G U ^ 2) := by
        funext U
        ring
      rw [e, integral_add, integral_add, integral_const_mul, integral_const_mul]
      · ring
      all_goals exact accA_integ (by fun_prop)
    rw [← h1]
    exact integral_nonneg fun _ => sq_nonneg _
  have hd := discrim_le_zero key
  unfold discrim at hd
  rw [← Real.sqrt_mul ha]
  apply Real.le_sqrt_of_sq_le
  nlinarith

private lemma accA_norm_mul_le {X : Type} [NormedAddCommGroup X] {f g : UG d → X}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ U, ‖f U‖ * ‖g U‖ ∂haar d ≤ l2 f * l2 g :=
  accA_cs hf.norm hg.norm

private lemma accA_norm_l2inner_le {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {f g : UG d → X} (hf : Continuous f) (hg : Continuous g) :
    ‖l2inner f g‖ ≤ l2 f * l2 g := by
  unfold l2inner
  calc ‖∫ U, inner ℂ (f U) (g U) ∂haar d‖ ≤ ∫ U, ‖inner ℂ (f U) (g U)‖ ∂haar d :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ U, ‖f U‖ * ‖g U‖ ∂haar d :=
        integral_mono (accA_integ (by fun_prop)) (accA_integ (by fun_prop))
          fun U => norm_inner_le_norm (𝕜 := ℂ) (f U) (g U)
    _ ≤ l2 f * l2 g := accA_norm_mul_le hf hg

/-- Pointwise expansion of `‖a + b + c‖²`. -/
private lemma accA_pt {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (a b c : X) :
    ‖a + b + c‖ ^ 2 ≤ ‖a‖ ^ 2 + 2 * RCLike.re (inner ℂ a b) + 2 * (‖a‖ * ‖c‖) +
      2 * ‖b‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
  have h1 : ‖a + b + c‖ ^ 2 = ‖a‖ ^ 2 + 2 * RCLike.re (inner ℂ a b) +
      2 * RCLike.re (inner ℂ a c) + ‖b + c‖ ^ 2 := by
    rw [add_assoc, norm_add_sq (𝕜 := ℂ), inner_add_right, map_add]
    ring
  have h2 : RCLike.re (inner ℂ a c) ≤ ‖a‖ * ‖c‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) a c)
  have h3 : ‖b + c‖ ^ 2 ≤ 2 * ‖b‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
    have h4 : ‖b + c‖ ^ 2 ≤ (‖b‖ + ‖c‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le b c) 2
    nlinarith [sq_nonneg (‖b‖ - ‖c‖)]
  linarith

/-- Integrated expansion of `‖a + b + c‖²`. -/
private lemma accA_expand {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {a b c : UG d → X} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    ∫ U, ‖a U + b U + c U‖ ^ 2 ∂haar d ≤
      l2sq a + 2 * ‖l2inner a b‖ + 2 * (l2 a * l2 c) + 2 * l2sq b + 2 * l2sq c := by
  have hmono : ∫ U, ‖a U + b U + c U‖ ^ 2 ∂haar d ≤
      ∫ U, (‖a U‖ ^ 2 + 2 * RCLike.re (inner ℂ (a U) (b U)) + 2 * (‖a U‖ * ‖c U‖) +
        2 * ‖b U‖ ^ 2 + 2 * ‖c U‖ ^ 2) ∂haar d :=
    integral_mono (accA_integ (by fun_prop)) (accA_integ (by fun_prop))
      fun U => accA_pt (a U) (b U) (c U)
  have hval : ∫ U, (‖a U‖ ^ 2 + 2 * RCLike.re (inner ℂ (a U) (b U)) + 2 * (‖a U‖ * ‖c U‖) +
        2 * ‖b U‖ ^ 2 + 2 * ‖c U‖ ^ 2) ∂haar d =
      ∫ U, ‖a U‖ ^ 2 ∂haar d + 2 * RCLike.re (∫ U, inner ℂ (a U) (b U) ∂haar d) +
        2 * ∫ U, ‖a U‖ * ‖c U‖ ∂haar d + 2 * ∫ U, ‖b U‖ ^ 2 ∂haar d +
        2 * ∫ U, ‖c U‖ ^ 2 ∂haar d := by
    rw [integral_add, integral_add, integral_add, integral_add, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_re]
    all_goals exact accA_integ (by fun_prop)
  have hre : RCLike.re (l2inner a b) ≤ ‖l2inner a b‖ := RCLike.re_le_norm _
  have hcs : ∫ U, ‖a U‖ * ‖c U‖ ∂haar d ≤ l2 a * l2 c := accA_norm_mul_le ha hc
  rw [hval] at hmono
  unfold l2inner at hre
  unfold l2inner l2sq
  linarith

/-- The column projectors split the squared `L²` norm. -/
private lemma accA_sum_pj {x : UG d → Vis d M} (hx : Continuous x) :
    ∑ j : Fin d, l2sq (fun U => pj U j (x U)) = l2sq x := by
  calc ∑ j : Fin d, l2sq (fun U => pj U j (x U))
      = ∫ U, ∑ j : Fin d, ‖pj U j (x U)‖ ^ 2 ∂haar d := by
        unfold l2sq
        exact (integral_finsetSum _ fun j _ => accA_integ ((accA_pj_cont j hx).norm.pow 2)).symm
    _ = l2sq x := by
        unfold l2sq
        congr 1
        funext U
        exact sum_norm_pj_sq U (x U)

/-- The abstract interference estimate behind `cross_e_bound`. -/
private lemma accA_cross (S : Finset (Fin d)) (i : Fin d) (f g e : UG d → Vis d M)
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (hLg : linProj S i g = g) (hPe : ∀ U, pj U i (e U) = e U) :
    ‖l2inner (fun U => pj U i (f U - g U)) e‖ ≤
      l2 (fun U => f U - g U) * l2 (linProj S i e) +
        l2 (fun U => pj U i (f U - linProj S i f U)) * l2 e := by
  have hLf := linProj_continuous S i f hf
  have hLe := linProj_continuous S i e he
  have hsa_f := linProj_selfAdjoint S i f e hf he
  have hsa_g := linProj_selfAdjoint S i g e hg he
  rw [hLg] at hsa_g
  have hpt : ∀ U, inner ℂ (pj U i (f U - g U)) (e U) =
      (inner ℂ (linProj S i f U) (e U) - inner ℂ (g U) (e U)) +
        inner ℂ (pj U i (f U - linProj S i f U)) (e U) := by
    intro U
    rw [inner_pj_left, hPe U, inner_pj_left, hPe U, inner_sub_left, inner_sub_left]
    ring
  have hpt2 : ∀ U, inner ℂ (f U - g U) (linProj S i e U) =
      inner ℂ (f U) (linProj S i e U) - inner ℂ (g U) (linProj S i e U) :=
    fun U => inner_sub_left _ _ _
  have i1 : Integrable (fun U => inner ℂ (linProj S i f U) (e U)) (haar d) :=
    accA_integ (Continuous.inner (𝕜 := ℂ) hLf he)
  have i2 : Integrable (fun U => inner ℂ (g U) (e U)) (haar d) :=
    accA_integ (Continuous.inner (𝕜 := ℂ) hg he)
  have i3 : Integrable (fun U => inner ℂ (pj U i (f U - linProj S i f U)) (e U)) (haar d) :=
    accA_integ (Continuous.inner (𝕜 := ℂ) (accA_pj_cont i (hf.sub hLf)) he)
  have i4 : Integrable (fun U => inner ℂ (f U) (linProj S i e U)) (haar d) :=
    accA_integ (Continuous.inner (𝕜 := ℂ) hf hLe)
  have i5 : Integrable (fun U => inner ℂ (g U) (linProj S i e U)) (haar d) :=
    accA_integ (Continuous.inner (𝕜 := ℂ) hg hLe)
  have key : l2inner (fun U => pj U i (f U - g U)) e =
      l2inner (fun U => f U - g U) (linProj S i e) +
        l2inner (fun U => pj U i (f U - linProj S i f U)) e := by
    unfold l2inner at hsa_f hsa_g ⊢
    simp_rw [hpt, hpt2]
    rw [integral_add, integral_sub, integral_sub, hsa_f, hsa_g]
    all_goals first
      | exact i1 | exact i2 | exact i3 | exact i4 | exact i5 | exact i1.sub i2
  rw [key]
  exact (norm_add_le _ _).trans (add_le_add (accA_norm_l2inner_le (hf.sub hg) hLe)
    (accA_norm_l2inner_le (accA_pj_cont i (hf.sub hLf)) he))

/-- The abstract one-step estimate behind `diff_sq_step`. -/
private lemma accA_gen_step (S : Finset (Fin d)) (x : UG d → Vis d M)
    (e R : Fin d → UG d → Vis d M)
    (hx : Continuous x) (hec : ∀ j, Continuous (e j)) (hRc : ∀ j, Continuous (R j))
    (W s : ℝ) (r : Fin d → ℝ) (hW0 : 0 ≤ W) (hr0 : ∀ i, 0 ≤ r i) (hWs : 8 * W ≤ 12 * s)
    (hk : 16 * (S.card : ℝ) ≤ Real.sqrt d)
    (he0 : ∀ j, j ∉ S → e j = 0)
    (hcross : ∀ i ∈ S, ‖l2inner (fun U => pj U i (x U)) (e i)‖ ≤
      l2 x * (8 / d * W) + r i * (4 / Real.sqrt d * W))
    (he : ∀ i ∈ S, l2 (e i) ≤ 4 / Real.sqrt d * W)
    (hR : Real.sqrt (∑ j : Fin d, l2sq (R j)) ≤ 64 / Real.sqrt d * W) :
    ∑ j : Fin d, ∫ U, ‖pj U j (x U) + e j U + R j U‖ ^ 2 ∂haar d ≤
      l2sq x + 129 / Real.sqrt d * (l2 x * W) + 12 / Real.sqrt d * (s * ∑ i ∈ S, r i) +
        (32 * (S.card : ℝ) + 8192) / d * W ^ 2 := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hq : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hqq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd0.le
  have hj : ∀ j, ∫ U, ‖pj U j (x U) + e j U + R j U‖ ^ 2 ∂haar d ≤
      l2sq (fun U => pj U j (x U)) + 2 * ‖l2inner (fun U => pj U j (x U)) (e j)‖ +
      2 * (l2 (fun U => pj U j (x U)) * l2 (R j)) + 2 * l2sq (e j) + 2 * l2sq (R j) :=
    fun j => accA_expand (accA_pj_cont j hx) (hec j) (hRc j)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hj j
  have hsplit : ∑ j : Fin d, (l2sq (fun U => pj U j (x U)) +
      2 * ‖l2inner (fun U => pj U j (x U)) (e j)‖ +
      2 * (l2 (fun U => pj U j (x U)) * l2 (R j)) + 2 * l2sq (e j) + 2 * l2sq (R j)) =
      ∑ j : Fin d, l2sq (fun U => pj U j (x U)) +
      2 * ∑ j : Fin d, ‖l2inner (fun U => pj U j (x U)) (e j)‖ +
      2 * ∑ j : Fin d, l2 (fun U => pj U j (x U)) * l2 (R j) +
      2 * ∑ j : Fin d, l2sq (e j) + 2 * ∑ j : Fin d, l2sq (R j) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have h1 : ∑ j : Fin d, l2sq (fun U => pj U j (x U)) = l2sq x := accA_sum_pj hx
  have h2 : ∑ j : Fin d, ‖l2inner (fun U => pj U j (x U)) (e j)‖ ≤
      (S.card : ℝ) * (l2 x * (8 / d * W)) + 4 / Real.sqrt d * W * ∑ i ∈ S, r i := by
    have hle : ∀ j, ‖l2inner (fun U => pj U j (x U)) (e j)‖ ≤
        if j ∈ S then l2 x * (8 / d * W) + r j * (4 / Real.sqrt d * W) else 0 := by
      intro j
      split_ifs with hjS
      · exact hcross j hjS
      · rw [he0 j hjS]
        simp [l2inner]
    refine (Finset.sum_le_sum fun j _ => hle j).trans (le_of_eq ?_)
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.sum_mul]
    ring
  have h3 : ∑ j : Fin d, l2 (fun U => pj U j (x U)) * l2 (R j) ≤
      l2 x * (64 / Real.sqrt d * W) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    simp only [accA_l2_sq]
    rw [h1]
    exact mul_le_mul_of_nonneg_left hR (accA_l2_nonneg x)
  have h4 : ∑ j : Fin d, l2sq (e j) ≤ (S.card : ℝ) * (16 / d * W ^ 2) := by
    have hle : ∀ j, l2sq (e j) ≤ if j ∈ S then 16 / d * W ^ 2 else 0 := by
      intro j
      split_ifs with hjS
      · rw [← accA_l2_sq]
        calc l2 (e j) ^ 2 ≤ (4 / Real.sqrt d * W) ^ 2 :=
              pow_le_pow_left₀ (accA_l2_nonneg _) (he j hjS) 2
          _ = 16 / d * W ^ 2 := by
              rw [mul_pow, div_pow, Real.sq_sqrt hd0.le]
              norm_num
      · rw [he0 j hjS]
        simp [l2sq]
    refine (Finset.sum_le_sum fun j _ => hle j).trans (le_of_eq ?_)
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have h5 : ∑ j : Fin d, l2sq (R j) ≤ 4096 / d * W ^ 2 := by
    have hnn : 0 ≤ ∑ j : Fin d, l2sq (R j) :=
      Finset.sum_nonneg fun j _ => accA_l2sq_nonneg _
    calc ∑ j : Fin d, l2sq (R j) = Real.sqrt (∑ j : Fin d, l2sq (R j)) ^ 2 :=
          (Real.sq_sqrt hnn).symm
      _ ≤ (64 / Real.sqrt d * W) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hR 2
      _ = 4096 / d * W ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt hd0.le]
          norm_num
  have hl2x := accA_l2_nonneg x
  have hsr : 0 ≤ ∑ i ∈ S, r i := Finset.sum_nonneg fun i _ => hr0 i
  have ha : 16 * (S.card : ℝ) / d ≤ 1 / Real.sqrt d := by
    rw [div_le_div_iff₀ hd0 hq]
    have := mul_le_mul_of_nonneg_right hk hq.le
    rw [hqq] at this
    linarith
  have ha' : 16 * (S.card : ℝ) / d * (l2 x * W) ≤ 1 / Real.sqrt d * (l2 x * W) :=
    mul_le_mul_of_nonneg_right ha (mul_nonneg hl2x hW0)
  have hb : 8 * W * ((∑ i ∈ S, r i) / Real.sqrt d) ≤
      12 * s * ((∑ i ∈ S, r i) / Real.sqrt d) :=
    mul_le_mul_of_nonneg_right hWs (div_nonneg hsr hq.le)
  simp only [div_eq_mul_inv] at h2 h3 h4 h5 ha' hb ⊢
  linarith [hsum, hsplit, h1]

omit [NeZero d] in
/-- The abstract residual estimate behind `bres_sq_step`. -/
private lemma accA_bres_gen (S : Finset (Fin d)) (B : Fin d → Fin d → ℝ) (b : Fin d → ℝ)
    (r : Fin d → Fin d → ℝ) (c : ℝ) (hB0 : ∀ j i, 0 ≤ B j i)
    (hold : ∀ j, ∀ i ∈ S, B j i ≤ r i j + if j = i then c else 0)
    (hnew : ∀ j, j ∉ S → B j j = 0)
    (hrb : ∀ i, ∑ j : Fin d, r i j ^ 2 = b i ^ 2) :
    ∑ j : Fin d, ∑ i ∈ insert j S, B j i ^ 2 ≤
      ∑ i ∈ S, b i ^ 2 + 2 * c * ∑ i ∈ S, r i i + (S.card : ℝ) * c ^ 2 := by
  have hsq : ∀ j, ∀ i ∈ S, B j i ^ 2 ≤
      r i j ^ 2 + if j = i then 2 * c * r i i + c ^ 2 else 0 := by
    intro j i hi
    have hb := hold j i hi
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl] at hb ⊢
      have := pow_le_pow_left₀ (hB0 j j) hb 2
      nlinarith
    · rw [if_neg hji] at hb ⊢
      have := pow_le_pow_left₀ (hB0 j i) hb 2
      nlinarith
  have hj : ∀ j, ∑ i ∈ insert j S, B j i ^ 2 ≤
      ∑ i ∈ S, (r i j ^ 2 + if j = i then 2 * c * r i i + c ^ 2 else 0) := by
    intro j
    by_cases hjS : j ∈ S
    · rw [Finset.insert_eq_of_mem hjS]
      exact Finset.sum_le_sum (hsq j)
    · rw [Finset.sum_insert hjS, hnew j hjS]
      have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
      rw [h0, zero_add]
      exact Finset.sum_le_sum (hsq j)
  refine (Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  have hinner : ∀ i ∈ S, ∑ j : Fin d, (r i j ^ 2 + if j = i then 2 * c * r i i + c ^ 2 else 0) =
      b i ^ 2 + (2 * c * r i i + c ^ 2) := by
    intro i _
    rw [Finset.sum_add_distrib, hrb i, Finset.sum_ite_eq']
    simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring

end Aux

/-- The interference estimate for an old label:
`|⟨P_i(f_h - g_h), e_i⟩| ≤ ‖f_h - g_h‖ · 8δ²‖w_h‖ + r_{h,i,i} · 4δ‖w_h‖`. -/
theorem cross_e_bound (hV : ∀ s, (V s)ᴴ * V s = 1) (hψ : ‖ψ‖ = 1) (n : ℕ) (hn : Small d n)
    (t : ℕ) (ht : t < n) (h : Fin t → Fin d) (i : Fin d) (hi : i ∈ labels h) :
    ‖l2inner (fun U => pj U i (trueVec E V ψ t h U - encVec E V ψ t h U))
        (errE (labels h) (compVec E V ψ t h) i)‖ ≤
      l2 (fun U => trueVec E V ψ t h U - encVec E V ψ t h U) * (8 / d * ‖compVec E V ψ t h‖) +
        rres E V ψ t h i i * (4 / Real.sqrt d * ‖compVec E V ψ t h‖) := by
  have hcard : (labels h).card ≤ t := accA_card_labels h
  have hS : Small d (labels h).card := accA_small_mono (by omega) hn
  have hTL : IsTL (labels h) (compVec E V ψ t h) := (compVec_props E V ψ hV n hn t ht.le).1 h
  obtain ⟨hPe, he, hLe⟩ := (errE_props (labels h) hS (compVec E V ψ t h) hTL).2 i hi
  have hTL' : compVec E V ψ t h ∈ tlSub (M := E t) (labels h) := hTL
  have hsupp : compVec E V ψ t h ∈ suppSub (M := E t) (labels h) :=
    (Submodule.mem_inf.mp hTL').1
  have hLg : linProj (labels h) i (encVec E V ψ t h) = encVec E V ψ t h :=
    (linProj_range_facts (M := E t) (labels h) i).1 hi (compVec E V ψ t h) hsupp
  have key := accA_cross (labels h) i (trueVec E V ψ t h) (encVec E V ψ t h)
    (errE (labels h) (compVec E V ψ t h) i) (trueVec_props E V ψ t h).1
    (gam_continuous (labels h) (compVec E V ψ t h)) (err_continuous _ _ i).1 hLg hPe
  refine key.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left hLe (accA_l2_nonneg _)
  · exact mul_le_mul_of_nonneg_left he (accA_l2_nonneg _)

/-- One history: the one-step estimate summed over the outcomes `j`. -/
private lemma accA_diff_h (hV : ∀ s, (V s)ᴴ * V s = 1) (hψ : ‖ψ‖ = 1) (n : ℕ)
    (hn : Small d n) (t : ℕ) (ht : t < n) (h : Fin t → Fin d) :
    ∑ j : Fin d, l2sq (fun U => trueVec E V ψ (t + 1) (hsnoc h j) U -
        encVec E V ψ (t + 1) (hsnoc h j) U) ≤
      l2sq (fun U => trueVec E V ψ t h U - encVec E V ψ t h U) +
      129 / Real.sqrt d * (l2 (fun U => trueVec E V ψ t h U - encVec E V ψ t h U) *
        ‖compVec E V ψ t h‖) +
      12 / Real.sqrt d * (sTerm E V ψ t h * ∑ i ∈ labels h, rres E V ψ t h i i) +
      (32 * (t : ℝ) + 8192) / d * ‖compVec E V ψ t h‖ ^ 2 := by
  have hcard : (labels h).card ≤ t := accA_card_labels h
  have hS : Small d (labels h).card := accA_small_mono (by omega) hn
  have hTL : IsTL (labels h) (compVec E V ψ t h) := (compVec_props E V ψ hV n hn t ht.le).1 h
  obtain ⟨he0, hei⟩ := errE_props (labels h) hS (compVec E V ψ t h) hTL
  have hR := errR_bound (labels h) hS (compVec E V ψ t h) hTL
  have hxc : Continuous (fun U => trueVec E V ψ t h U - encVec E V ψ t h U) :=
    (trueVec_props E V ψ t h).1.sub (gam_continuous (labels h) (compVec E V ψ t h))
  have hiso : ∀ y : Vis d (E t), ‖mact (V t) y‖ = ‖y‖ := (norm_visAct (V t) (hV t) 0).2
  have hrw : ∀ j, l2sq (fun U => trueVec E V ψ (t + 1) (hsnoc h j) U -
      encVec E V ψ (t + 1) (hsnoc h j) U) =
      ∫ U, ‖pj U j (trueVec E V ψ t h U - encVec E V ψ t h U) +
        errE (labels h) (compVec E V ψ t h) j U + errR (labels h) (compVec E V ψ t h) j U‖ ^ 2
        ∂haar d := by
    intro j
    unfold l2sq
    congr 1
    funext U
    beta_reduce
    rw [diff_step E V ψ t h j U, hiso]
  have hsum_rw : ∑ j : Fin d, l2sq (fun U => trueVec E V ψ (t + 1) (hsnoc h j) U -
      encVec E V ψ (t + 1) (hsnoc h j) U) =
      ∑ j : Fin d, ∫ U, ‖pj U j (trueVec E V ψ t h U - encVec E V ψ t h U) +
        errE (labels h) (compVec E V ψ t h) j U + errR (labels h) (compVec E V ψ t h) j U‖ ^ 2
        ∂haar d :=
    Finset.sum_congr rfl fun j _ => hrw j
  rw [hsum_rw]
  have hWs : 8 * ‖compVec E V ψ t h‖ ≤ 12 * sTerm E V ψ t h := by
    have h1 : 2 / 3 * ‖compVec E V ψ t h‖ ≤ sTerm E V ψ t h := by
      unfold sTerm
      apply Real.le_sqrt_of_sq_le
      have := accA_l2sq_nonneg (trueVec E V ψ t h)
      nlinarith [sq_nonneg ‖compVec E V ψ t h‖]
    linarith
  have hk : 16 * ((labels h).card : ℝ) ≤ Real.sqrt d := by
    have h100 := accA_sqrt_d hn
    have hkn : ((labels h).card : ℝ) ≤ n := by exact_mod_cast (hcard.trans ht.le)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hgen := accA_gen_step (labels h) (fun U => trueVec E V ψ t h U - encVec E V ψ t h U)
    (fun j => errE (labels h) (compVec E V ψ t h) j)
    (fun j => errR (labels h) (compVec E V ψ t h) j)
    hxc (fun j => (err_continuous _ _ j).1) (fun j => (err_continuous _ _ j).2)
    ‖compVec E V ψ t h‖ (sTerm E V ψ t h) (fun i => rres E V ψ t h i i) (norm_nonneg _)
    (fun i => accA_l2_nonneg _) hWs hk he0
    (fun i hi => cross_e_bound E V ψ hV hψ n hn t ht h i hi)
    (fun i hi => (hei i hi).2.1) hR
  refine hgen.trans ?_
  have hc' : ((labels h).card : ℝ) ≤ t := by exact_mod_cast hcard
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have : (32 * ((labels h).card : ℝ) + 8192) / d * ‖compVec E V ψ t h‖ ^ 2 ≤
      (32 * (t : ℝ) + 8192) / d * ‖compVec E V ψ t h‖ ^ 2 := by
    gcongr
  linarith

/-- The history part of `A_{t+1}`. -/
theorem diff_sq_step (hV : ∀ s, (V s)ᴴ * V s = 1) (hψ : ‖ψ‖ = 1) (n : ℕ) (hn : Small d n)
    (t : ℕ) (ht : t < n) :
    ∑ h : Fin (t + 1) → Fin d, l2sq (fun U => trueVec E V ψ (t + 1) h U - encVec E V ψ (t + 1) h U) ≤
      ∑ h : Fin t → Fin d, l2sq (fun U => trueVec E V ψ t h U - encVec E V ψ t h U) +
        (32 * (t : ℝ) + 8192) / d + 129 / Real.sqrt d * Real.sqrt (Apot E V ψ t) +
        12 / Real.sqrt d * Tpot E V ψ t := by
  rw [accA_sum_snoc t]
  refine (Finset.sum_le_sum fun h _ => accA_diff_h E V ψ hV hψ n hn t ht h).trans ?_
  have hw1 : ∑ h : Fin t → Fin d, ‖compVec E V ψ t h‖ ^ 2 = 1 := by
    rw [(compVec_props E V ψ hV n hn t ht.le).2, hψ, one_pow]
  have hT : ∑ h : Fin t → Fin d, sTerm E V ψ t h * ∑ i ∈ labels h, rres E V ψ t h i i =
      Tpot E V ψ t := by
    unfold Tpot
    exact Finset.sum_congr rfl fun h _ => Finset.mul_sum _ _ _
  have hCS : ∑ h : Fin t → Fin d, l2 (fun U => trueVec E V ψ t h U - encVec E V ψ t h U) *
      ‖compVec E V ψ t h‖ ≤ Real.sqrt (Apot E V ψ t) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    rw [hw1, Real.sqrt_one, mul_one]
    apply Real.sqrt_le_sqrt
    simp only [accA_l2_sq]
    have hb : 0 ≤ ∑ h : Fin t → Fin d, ∑ i ∈ labels h, bres E V ψ t h i ^ 2 :=
      Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun i _ => sq_nonneg _
    unfold Apot
    linarith
  have hsplit : ∑ h : Fin t → Fin d,
      (l2sq (fun U => trueVec E V ψ t h U - encVec E V ψ t h U) +
        129 / Real.sqrt d * (l2 (fun U => trueVec E V ψ t h U - encVec E V ψ t h U) *
          ‖compVec E V ψ t h‖) +
        12 / Real.sqrt d * (sTerm E V ψ t h * ∑ i ∈ labels h, rres E V ψ t h i i) +
        (32 * (t : ℝ) + 8192) / d * ‖compVec E V ψ t h‖ ^ 2) =
      ∑ h : Fin t → Fin d, l2sq (fun U => trueVec E V ψ t h U - encVec E V ψ t h U) +
        129 / Real.sqrt d * ∑ h : Fin t → Fin d,
          l2 (fun U => trueVec E V ψ t h U - encVec E V ψ t h U) * ‖compVec E V ψ t h‖ +
        12 / Real.sqrt d * ∑ h : Fin t → Fin d,
          sTerm E V ψ t h * ∑ i ∈ labels h, rres E V ψ t h i i +
        (32 * (t : ℝ) + 8192) / d * ∑ h : Fin t → Fin d, ‖compVec E V ψ t h‖ ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hw1, hT] at hsplit
  have hq : 0 ≤ 129 / Real.sqrt d := by positivity
  have := mul_le_mul_of_nonneg_left hCS hq
  linarith

/-- One history: the residual recurrence squared and summed over the outcomes `j`. -/
private lemma accA_bres_h (hV : ∀ s, (V s)ᴴ * V s = 1) (hψ : ‖ψ‖ = 1) (n : ℕ)
    (hn : Small d n) (t : ℕ) (ht : t < n) (h : Fin t → Fin d) :
    ∑ j : Fin d, ∑ i ∈ labels (hsnoc h j), bres E V ψ (t + 1) (hsnoc h j) i ^ 2 ≤
      ∑ i ∈ labels h, bres E V ψ t h i ^ 2 +
      6 / Real.sqrt d * (sTerm E V ψ t h * ∑ i ∈ labels h, rres E V ψ t h i i) +
      9 * (t : ℝ) / d * sTerm E V ψ t h ^ 2 := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  obtain ⟨-, -, hrb⟩ := s_r_sums E V ψ hV hψ n hn t ht
  have hL : ∀ j, labels (hsnoc h j) = insert j (labels h) := fun j => (labels_hsnoc h j).1
  simp_rw [hL]
  have key := accA_bres_gen (labels h) (fun j i => bres E V ψ (t + 1) (hsnoc h j) i)
    (fun i => bres E V ψ t h i) (fun i j => rres E V ψ t h i j)
    (3 / Real.sqrt d * sTerm E V ψ t h)
    (fun j i => accA_l2_nonneg _)
    (fun j i hi => (bres_step E V ψ hV n hn t ht h j).1 i hi)
    (fun j hj => (bres_step E V ψ hV n hn t ht h j).2 hj)
    (fun i => hrb h i)
  refine key.trans ?_
  have hk : ((labels h).card : ℝ) ≤ t := by exact_mod_cast accA_card_labels h
  have hc2 : (3 / Real.sqrt d * sTerm E V ψ t h) ^ 2 = 9 / d * sTerm E V ψ t h ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hd0.le]
    norm_num
  rw [hc2]
  have hs2 : 0 ≤ 9 / (d : ℝ) * sTerm E V ψ t h ^ 2 := by positivity
  have h1 : ((labels h).card : ℝ) * (9 / d * sTerm E V ψ t h ^ 2) ≤
      t * (9 / d * sTerm E V ψ t h ^ 2) :=
    mul_le_mul_of_nonneg_right hk hs2
  have h2 : 2 * (3 / Real.sqrt d * sTerm E V ψ t h) * ∑ i ∈ labels h, rres E V ψ t h i i =
      6 / Real.sqrt d * (sTerm E V ψ t h * ∑ i ∈ labels h, rres E V ψ t h i i) := by
    ring
  have h3 : 9 * (t : ℝ) / d * sTerm E V ψ t h ^ 2 = t * (9 / d * sTerm E V ψ t h ^ 2) := by
    ring
  beta_reduce
  linarith

/-- The residual part of `A_{t+1}` (squaring eq. `noise-recurrence`). -/
theorem bres_sq_step (hV : ∀ s, (V s)ᴴ * V s = 1) (hψ : ‖ψ‖ = 1) (n : ℕ) (hn : Small d n)
    (t : ℕ) (ht : t < n) :
    ∑ h : Fin (t + 1) → Fin d, ∑ i ∈ labels h, bres E V ψ (t + 1) h i ^ 2 ≤
      ∑ h : Fin t → Fin d, ∑ i ∈ labels h, bres E V ψ t h i ^ 2 +
        6 / Real.sqrt d * Tpot E V ψ t + 9 * (t : ℝ) / d := by
  obtain ⟨hs1, -, -⟩ := s_r_sums E V ψ hV hψ n hn t ht
  rw [accA_sum_snoc t]
  refine (Finset.sum_le_sum fun h _ => accA_bres_h E V ψ hV hψ n hn t ht h).trans (le_of_eq ?_)
  have hT : ∑ h : Fin t → Fin d, sTerm E V ψ t h * ∑ i ∈ labels h, rres E V ψ t h i i =
      Tpot E V ψ t := by
    unfold Tpot
    exact Finset.sum_congr rfl fun h _ => Finset.mul_sum _ _ _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs1,
    hT]
  ring

/-- Eq. (`noise-repetitions`) with `C = 10⁴`. -/
theorem A_step (hV : ∀ s, (V s)ᴴ * V s = 1) (hψ : ‖ψ‖ = 1) (n : ℕ) (hn : Small d n)
    (t : ℕ) (ht : t < n) :
    Apot E V ψ (t + 1) ≤ Apot E V ψ t + 10000 * (((t : ℝ) + 1) / d +
      1 / Real.sqrt d * Real.sqrt (Apot E V ψ t) + 1 / Real.sqrt d * Tpot E V ψ t) := by
  have h1 := diff_sq_step E V ψ hV hψ n hn t ht
  have h2 := bres_sq_step E V ψ hV hψ n hn t ht
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hq : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hT0 : 0 ≤ Tpot E V ψ t := by
    unfold Tpot
    exact Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (Real.sqrt_nonneg _) (accA_l2_nonneg _)
  have eA1 : Apot E V ψ (t + 1) =
      ∑ h : Fin (t + 1) → Fin d,
        l2sq (fun U => trueVec E V ψ (t + 1) h U - encVec E V ψ (t + 1) h U) +
      ∑ h : Fin (t + 1) → Fin d, ∑ i ∈ labels h, bres E V ψ (t + 1) h i ^ 2 := rfl
  have eA0 : Apot E V ψ t =
      ∑ h : Fin t → Fin d, l2sq (fun U => trueVec E V ψ t h U - encVec E V ψ t h U) +
      ∑ h : Fin t → Fin d, ∑ i ∈ labels h, bres E V ψ t h i ^ 2 := rfl
  have hdi : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr hd0.le
  have hqi : 0 ≤ (Real.sqrt d)⁻¹ := inv_nonneg.mpr hq.le
  have p1 : 0 ≤ (t : ℝ) * (d : ℝ)⁻¹ := mul_nonneg (Nat.cast_nonneg t) hdi
  have p2 : 0 ≤ (Real.sqrt d)⁻¹ * Real.sqrt (Apot E V ψ t) :=
    mul_nonneg hqi (Real.sqrt_nonneg _)
  have p3 : 0 ≤ (Real.sqrt d)⁻¹ * Tpot E V ψ t := mul_nonneg hqi hT0
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith

end

end Indefinite.HM
