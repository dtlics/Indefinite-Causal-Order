import Indefinite.HMAccumSum
import QIT.States.TraceNorm.Variational
import ICO.RecordingDistance

/-!
# Lemma 7 blueprint: the output chain for a sequential circuit

Paper, end of `sec:accum`: "Taking outer products and tracing out the histories and Haar
register costs `O(√A_*)` in trace norm. Removing the final encoding costs `O(q²/d)` by
Lemma 12 ... By the lemma and trace-norm contractivity the reference experiment differs from
the circuit with `Ω` by another `O(q²/d)`. Replacing `Ω` by `Λ` costs at most `q/(d+1)` in trace
distance."

With `n` calls and `Small d n`:
(i) `td_true_enc`: `≤ (√6/2) √A_n`; (ii) `td_enc_hid`: `≤ 8n²/d`;
(iii) `td_hid_omega`: `≤ 8n(n+1)/d`; (iv) `td_omega_lambda`: `≤ n/(d+1)`;
and `seq_bound`: `TD(E_U ρ_n(Δ_U), ρ_n(Λ)) ≤ 26000 n/√d` using `Apot_bound`.
-/

open Matrix QIT MeasureTheory

namespace Indefinite.HM

noncomputable section

variable {d : ℕ} [NeZero d]
variable (E : ℕ → Type) [∀ t, Fintype (E t)] [∀ t, DecidableEq (E t)]
  (V : ∀ t, Matrix (Fin d × E (t + 1)) (Fin d × E t) ℂ) (ψ : Vis d (E 0))

/-! ### Auxiliary facts (private)

Coordinates and traces of Haar integrals, Cauchy–Schwarz, the trace norm of a mixture of rank-one
differences, linearity of `Ω`, and positivity of the three evolutions. -/

section AsmAux

open scoped ComplexOrder MatrixOrder

/-- Coordinates of a continuous family of Euclidean vectors are continuous. -/
private lemma asm_coord_cont {ι X : Type} [Fintype ι] [TopologicalSpace X]
    {f : X → EuclideanSpace ℂ ι} (hf : Continuous f) (a : ι) : Continuous fun x => f x a :=
  (continuous_apply a).comp ((PiLp.continuous_ofLp 2 _).comp hf)

/-- Continuous functions of a Haar unitary are integrable. -/
private lemma asm_integrable {X : Type} [NormedAddCommGroup X] {g : UG d → X}
    (hg : Continuous g) : Integrable g (haar d) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [NeZero d] in
private lemma asm_small_mono {k n : ℕ} (hn : Small d n) (hk : k ≤ n) : Small d k := by
  unfold Small at *
  exact le_trans (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (by omega) 2)) hn

omit [NeZero d] in
private lemma asm_small16 {k n : ℕ} (hn : Small d n) (hk : k ≤ n) : 16 * k ^ 2 ≤ d := by
  unfold Small at hn
  have h1 : k ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact le_trans (Nat.mul_le_mul (by norm_num) h1) hn

/-- The trace against `W` of an entrywise Haar integral is the Haar integral of the traces. -/
private lemma asm_trace_integral_mul {ι : Type} [Fintype ι] (F : UG d → CMatrix ι)
    (hF : ∀ a b, Continuous fun U => F U a b) (W : CMatrix ι) :
    ((Matrix.of fun a b => ∫ U, F U a b ∂haar d) * W).trace = ∫ U, (F U * W).trace ∂haar d := by
  have hint : ∀ a b, Integrable (fun U => F U a b * W b a) (haar d) := fun a b =>
    asm_integrable ((hF a b).mul continuous_const)
  have hint2 : ∀ a, Integrable (fun U => ∑ b, F U a b * W b a) (haar d) := fun a =>
    asm_integrable (continuous_finsetSum _ fun b _ => (hF a b).mul continuous_const)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
  rw [integral_finsetSum _ fun a _ => hint2 a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hint a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_mul_const]

/-- `Tr(|v⟩⟨v| W) = ⟨v, W v⟩`. -/
private lemma asm_trace_rankOneV_mul {ι : Type} [Fintype ι] (v : EuclideanSpace ℂ ι)
    (W : Matrix ι ι ℂ) : (rankOneV v * W).trace = inner ℂ v (mact W v) := by
  rw [PiLp.inner_apply]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rankOneV, mact, PiLp.toLp_apply,
    Matrix.mulVec, dotProduct, RCLike.inner_apply, starRingEnd_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- `Tr |v⟩⟨v| = ‖v‖²`. -/
private lemma asm_trace_rankOneV {ι : Type} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    (rankOneV v).trace = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  push_cast
  simp only [Matrix.trace, Matrix.diag, rankOneV]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← starRingEnd_apply, Complex.mul_conj']

private lemma asm_rankOneV_psd {ι : Type} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℂ ι) :
    (rankOneV v).PosSemidef := by
  have e : rankOneV v = Matrix.vecMulVec (WithLp.ofLp v) (star (WithLp.ofLp v)) := by
    ext a b
    simp only [rankOneV, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [e]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- Cauchy–Schwarz for finite sums of continuous real functions of a Haar unitary. -/
private lemma asm_cs {ι : Type} [Fintype ι] (x y : ι → UG d → ℝ) (hx : ∀ i, Continuous (x i))
    (hy : ∀ i, Continuous (y i)) :
    ∫ U, ∑ i, x i U * y i U ∂haar d ≤
      Real.sqrt (∫ U, ∑ i, x i U ^ 2 ∂haar d) * Real.sqrt (∫ U, ∑ i, y i U ^ 2 ∂haar d) := by
  have cA : Continuous fun U => ∑ i, x i U ^ 2 := continuous_finsetSum _ fun i _ => (hx i).pow 2
  have cB : Continuous fun U => ∑ i, y i U ^ 2 := continuous_finsetSum _ fun i _ => (hy i).pow 2
  have cC : Continuous fun U => ∑ i, x i U * y i U :=
    continuous_finsetSum _ fun i _ => (hx i).mul (hy i)
  have iA := asm_integrable cA
  have iB := asm_integrable cB
  have iC := asm_integrable cC
  have hA : 0 ≤ ∫ U, ∑ i, x i U ^ 2 ∂haar d :=
    integral_nonneg fun U => Finset.sum_nonneg fun i _ => sq_nonneg _
  have key : ∀ t : ℝ, 0 ≤ (∫ U, ∑ i, x i U ^ 2 ∂haar d) * (t * t) +
      (-2 * ∫ U, ∑ i, x i U * y i U ∂haar d) * t + ∫ U, ∑ i, y i U ^ 2 ∂haar d := by
    intro t
    have hexp : ∫ U, ((t * t) * ∑ i, x i U ^ 2 + (-2 * t) * ∑ i, x i U * y i U +
        ∑ i, y i U ^ 2) ∂haar d =
        (∫ U, ∑ i, x i U ^ 2 ∂haar d) * (t * t) + (-2 * ∫ U, ∑ i, x i U * y i U ∂haar d) * t +
          ∫ U, ∑ i, y i U ^ 2 ∂haar d := by
      have i1 : Integrable (fun U => (t * t) * ∑ i, x i U ^ 2) (haar d) := iA.const_mul (t * t)
      have i2 : Integrable (fun U => (-2 * t) * ∑ i, x i U * y i U) (haar d) :=
        iC.const_mul (-2 * t)
      have i12 : Integrable (fun U => (t * t) * ∑ i, x i U ^ 2 +
          (-2 * t) * ∑ i, x i U * y i U) (haar d) := i1.add i2
      rw [integral_add i12 iB, integral_add i1 i2, integral_const_mul, integral_const_mul]
      ring
    rw [← hexp]
    refine integral_nonneg fun U => ?_
    have e : (t * t) * ∑ i, x i U ^ 2 + (-2 * t) * ∑ i, x i U * y i U + ∑ i, y i U ^ 2 =
        ∑ i, (t * x i U - y i U) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    show 0 ≤ (t * t) * ∑ i, x i U ^ 2 + (-2 * t) * ∑ i, x i U * y i U + ∑ i, y i U ^ 2
    rw [e]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hd := discrim_le_zero key
  unfold discrim at hd
  have hsq : (∫ U, ∑ i, x i U * y i U ∂haar d) ^ 2 ≤
      (∫ U, ∑ i, x i U ^ 2 ∂haar d) * ∫ U, ∑ i, y i U ^ 2 ∂haar d := by
    nlinarith [hd]
  calc ∫ U, ∑ i, x i U * y i U ∂haar d ≤ |∫ U, ∑ i, x i U * y i U ∂haar d| := le_abs_self _
    _ ≤ Real.sqrt ((∫ U, ∑ i, x i U ^ 2 ∂haar d) * ∫ U, ∑ i, y i U ^ 2 ∂haar d) :=
      Real.abs_le_sqrt hsq
    _ = _ := Real.sqrt_mul hA _

/-- The trace norm of a Haar average of rank-one differences:
`‖E_U Σ_h (|f_h⟩⟨f_h| - |g_h⟩⟨g_h|)‖₁ ≤ E_U Σ_h ‖f_h - g_h‖ (‖f_h‖ + ‖g_h‖)`. -/
private lemma asm_traceNorm_rankOne_integral {M : Type} [Fintype M] [DecidableEq M] {H : Type}
    [Fintype H] (f g : H → UG d → Vis d M) (hf : ∀ h, Continuous (f h))
    (hg : ∀ h, Continuous (g h)) :
    traceNorm ((Matrix.of fun a b => ∫ U, (∑ h, rankOneV (f h U)) a b ∂haar d) -
        (Matrix.of fun a b => ∫ U, (∑ h, rankOneV (g h U)) a b ∂haar d)) ≤
      ∫ U, ∑ h, ‖f h U - g h U‖ * (‖f h U‖ + ‖g h U‖) ∂haar d := by
  obtain ⟨W, hW⟩ := traceNorm_variational_exists_unitary_abs_trace
    ((Matrix.of fun a b => ∫ U, (∑ h, rankOneV (f h U)) a b ∂haar d) -
        (Matrix.of fun a b => ∫ U, (∑ h, rankOneV (g h U)) a b ∂haar d))
  have hWW : (W : Matrix (Fin d × M) (Fin d × M) ℂ)ᴴ * (W : Matrix (Fin d × M) (Fin d × M) ℂ)
      = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp W.2
  have hWn : ∀ v : Vis d M, ‖mact (W : Matrix (Fin d × M) (Fin d × M) ℂ) v‖ = ‖v‖ :=
    (norm_visAct _ hWW 0).2
  have hent : ∀ (F : H → UG d → Vis d M), (∀ h, Continuous (F h)) → ∀ a b,
      Continuous fun U => (∑ h, rankOneV (F h U)) a b := by
    intro F hF a b
    simp only [Matrix.sum_apply, rankOneV]
    exact continuous_finsetSum _ fun h _ =>
      (asm_coord_cont (hF h) a).mul (asm_coord_cont (hF h) b).star
  have hmc : ∀ (F : H → UG d → Vis d M), (∀ h, Continuous (F h)) →
      Continuous fun U => ((∑ h, rankOneV (F h U)) *
        (W : Matrix (Fin d × M) (Fin d × M) ℂ)).trace := by
    intro F hF
    exact ((continuous_matrix fun a b => hent F hF a b).matrix_mul continuous_const).matrix_trace
  have htr : ∀ (F : H → UG d → Vis d M), (∀ h, Continuous (F h)) →
      ((Matrix.of fun a b => ∫ U, (∑ h, rankOneV (F h U)) a b ∂haar d) *
          (W : Matrix (Fin d × M) (Fin d × M) ℂ)).trace =
        ∫ U, ((∑ h, rankOneV (F h U)) * (W : Matrix (Fin d × M) (Fin d × M) ℂ)).trace ∂haar d :=
    fun F hF => asm_trace_integral_mul (fun U => ∑ h, rankOneV (F h U)) (hent F hF) _
  have key : ∀ x y : Vis d M, ‖inner ℂ x (mact (W : Matrix (Fin d × M) (Fin d × M) ℂ) x) -
      inner ℂ y (mact (W : Matrix (Fin d × M) (Fin d × M) ℂ) y)‖ ≤ ‖x - y‖ * (‖x‖ + ‖y‖) := by
    intro x y
    have hsub : mact (W : Matrix (Fin d × M) (Fin d × M) ℂ) (x - y) =
        mact (W : Matrix (Fin d × M) (Fin d × M) ℂ) x -
          mact (W : Matrix (Fin d × M) (Fin d × M) ℂ) y := by
      simp only [mact, WithLp.ofLp_sub, Matrix.mulVec_sub, WithLp.toLp_sub]
    have e : inner ℂ x (mact (W : Matrix (Fin d × M) (Fin d × M) ℂ) x) -
          inner ℂ y (mact (W : Matrix (Fin d × M) (Fin d × M) ℂ) y) =
        inner ℂ (x - y) (mact (W : Matrix (Fin d × M) (Fin d × M) ℂ) x) +
          inner ℂ y (mact (W : Matrix (Fin d × M) (Fin d × M) ℂ) (x - y)) := by
      rw [hsub, inner_sub_left, inner_sub_right]
      ring
    rw [e]
    calc _ ≤ ‖inner ℂ (x - y) (mact (W : Matrix (Fin d × M) (Fin d × M) ℂ) x)‖ +
          ‖inner ℂ y (mact (W : Matrix (Fin d × M) (Fin d × M) ℂ) (x - y))‖ := norm_add_le _ _
      _ ≤ ‖x - y‖ * ‖mact (W : Matrix (Fin d × M) (Fin d × M) ℂ) x‖ +
          ‖y‖ * ‖mact (W : Matrix (Fin d × M) (Fin d × M) ℂ) (x - y)‖ :=
        add_le_add (norm_inner_le_norm (𝕜 := ℂ) _ _) (norm_inner_le_norm (𝕜 := ℂ) _ _)
      _ = ‖x - y‖ * (‖x‖ + ‖y‖) := by rw [hWn, hWn]; ring
  have hpt : ∀ U, ‖((∑ h, rankOneV (f h U)) * (W : Matrix (Fin d × M) (Fin d × M) ℂ)).trace -
      ((∑ h, rankOneV (g h U)) * (W : Matrix (Fin d × M) (Fin d × M) ℂ)).trace‖ ≤
      ∑ h, ‖f h U - g h U‖ * (‖f h U‖ + ‖g h U‖) := by
    intro U
    rw [Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum,
      ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
    rw [asm_trace_rankOneV_mul, asm_trace_rankOneV_mul]
    exact key _ _
  have hrc : Continuous fun U => ∑ h, ‖f h U - g h U‖ * (‖f h U‖ + ‖g h U‖) :=
    continuous_finsetSum _ fun h _ => ((hf h).sub (hg h)).norm.mul ((hf h).norm.add (hg h).norm)
  calc traceNorm _ = ‖(((Matrix.of fun a b => ∫ U, (∑ h, rankOneV (f h U)) a b ∂haar d) -
        (Matrix.of fun a b => ∫ U, (∑ h, rankOneV (g h U)) a b ∂haar d)) *
          (W : Matrix (Fin d × M) (Fin d × M) ℂ)).trace‖ := hW.symm
    _ = ‖∫ U, (((∑ h, rankOneV (f h U)) * (W : Matrix (Fin d × M) (Fin d × M) ℂ)).trace -
          ((∑ h, rankOneV (g h U)) * (W : Matrix (Fin d × M) (Fin d × M) ℂ)).trace) ∂haar d‖ := by
        rw [Matrix.sub_mul, Matrix.trace_sub, htr f hf, htr g hg,
          integral_sub (asm_integrable (hmc f hf)) (asm_integrable (hmc g hg))]
    _ ≤ ∫ U, ‖((∑ h, rankOneV (f h U)) * (W : Matrix (Fin d × M) (Fin d × M) ℂ)).trace -
          ((∑ h, rankOneV (g h U)) * (W : Matrix (Fin d × M) (Fin d × M) ℂ)).trace‖ ∂haar d :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ U, ∑ h, ‖f h U - g h U‖ * (‖f h U‖ + ‖g h U‖) ∂haar d :=
        integral_mono (asm_integrable ((hmc f hf).sub (hmc g hg)).norm) (asm_integrable hrc) hpt

/-- Conjugation by an isometry does not increase the trace norm of a Hermitian matrix. -/
private lemma asm_traceNorm_conj {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (W : Matrix m n ℂ) (hW : Wᴴ * W = 1) (X : CMatrix n) (hX : X.IsHermitian) :
    traceNorm (W * X * Wᴴ) ≤ traceNorm X := by
  have hmap : ∀ Y : CMatrix n, MatrixMap.ofKraus (fun _ : Unit => W) Y = W * Y * Wᴴ := by
    intro Y
    show ∑ _k : Unit, W * Y * Wᴴ = _
    rw [Fintype.sum_unique]
  have hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus (fun _ : Unit => W)) := by
    apply MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one
    show ∑ _k : Unit, Wᴴ * 1 * W = 1
    rw [Fintype.sum_unique, Matrix.mul_one, hW]
  have hΦ : MatrixMap.TraceNonincreasingCP (MatrixMap.ofKraus (fun _ : Unit => W)) :=
    MatrixMap.traceNonincreasingCP_of_tracePreserving (MatrixMap.ofKraus_completelyPositive _) hTP
  have h := ICO.RecordingDistance.traceNorm_contract_hermitian _ hΦ X hX
  rwa [hmap] at h

/-- The oracle map of `Λ` does not increase the trace norm of a Hermitian matrix. -/
private lemma asm_oracle_contract {M : Type} [Fintype M] [DecidableEq M] {I : Type} [Fintype I]
    [DecidableEq I] (L : I → CMatrix (Fin d)) (hL : MatrixMap.ofKraus L = twirledDephasing)
    (X : CMatrix (Fin d × M)) (hX : X.IsHermitian) :
    traceNorm (ICO.AllChannelDilation.oracleMap (M := M) L X) ≤ traceNorm X := by
  have hTP : MatrixMap.IsTracePreserving (ICO.AllChannelDilation.oracleMap (M := M) L) := by
    intro Y
    have hd : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    rw [oracleMap_twirled L hL Y, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
      (omegaQ_props Y).2.1]
    simp only [smul_eq_mul]
    calc ((d : ℂ) + 1)⁻¹ * (Y.trace + (d : ℂ) * Y.trace) =
        ((d : ℂ) + 1)⁻¹ * ((d : ℂ) + 1) * Y.trace := by ring
      _ = Y.trace := by rw [inv_mul_cancel₀ hd, one_mul]
  have hΦ : MatrixMap.TraceNonincreasingCP (ICO.AllChannelDilation.oracleMap (M := M) L) :=
    MatrixMap.traceNonincreasingCP_of_tracePreserving
      (MatrixMap.ofKraus_completelyPositive (fun i => Matrix.kronecker (L i) (1 : CMatrix M))) hTP
  exact ICO.RecordingDistance.traceNorm_contract_hermitian _ hΦ X hX

private lemma asm_isHermitian_sum {n ι : Type} (s : Finset ι) (A : ι → Matrix n n ℂ)
    (h : ∀ i ∈ s, (A i).IsHermitian) : (∑ i ∈ s, A i).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi

omit [NeZero d] in
private lemma asm_hidTrace_herm {M : Type} [Fintype M] [DecidableEq M] (w : Ten d M) :
    (hidTrace w).IsHermitian := by
  refine Matrix.IsHermitian.ext fun c c' => ?_
  simp only [hidTrace, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

omit [NeZero d] in
/-- `Ω ⊗ id` is linear: differences. -/
private lemma asm_omegaQ_sub {M : Type} [Fintype M] [DecidableEq M] (X Y : CMatrix (Fin d × M)) :
    omegaQ (X - Y) = omegaQ X - omegaQ Y := by
  ext c c'
  simp only [omegaQ, Matrix.sub_apply]
  split_ifs
  · rw [Finset.sum_sub_distrib, mul_sub]
  · rw [sub_zero]

omit [NeZero d] in
/-- `Ω ⊗ id` is linear: finite sums. -/
private lemma asm_omegaQ_sum {M : Type} [Fintype M] [DecidableEq M] {ι : Type} (s : Finset ι)
    (X : ι → CMatrix (Fin d × M)) : omegaQ (∑ i ∈ s, X i) = ∑ i ∈ s, omegaQ (X i) := by
  ext c c'
  by_cases hc : c.1 = c'.1
  · simp only [omegaQ, Matrix.sum_apply, if_pos hc]
    rw [Finset.sum_comm, Finset.mul_sum]
  · simp only [omegaQ, Matrix.sum_apply, if_neg hc, Finset.sum_const_zero]

omit [NeZero d] in
/-- Regrouping `Σ_i X_i - Ω σ = Σ_i (X_i - Ω Y_i) + Ω (Σ_i Y_i - σ)`. -/
private lemma asm_regroup {M ι : Type} [Fintype M] [DecidableEq M] [Fintype ι]
    (X Y : ι → CMatrix (Fin d × M)) (σ : CMatrix (Fin d × M)) :
    (∑ i, X i) - omegaQ σ = (∑ i, (X i - omegaQ (Y i))) + omegaQ ((∑ i, Y i) - σ) := by
  rw [asm_omegaQ_sub, asm_omegaQ_sum, Finset.sum_sub_distrib]
  abel

/-- The `Ω`-evolution stays a state. -/
private lemma asm_omegaRun_facts (hV : ∀ s, (V s)ᴴ * V s = 1) (hψ : ‖ψ‖ = 1) (t : ℕ) :
    (omegaRun E V (rankOneV ψ) t).IsHermitian ∧
      (omegaQ (omegaRun E V (rankOneV ψ) t)).IsHermitian ∧
      traceNorm (omegaRun E V (rankOneV ψ) t) = 1 ∧
      traceNorm (omegaQ (omegaRun E V (rankOneV ψ) t)) = 1 := by
  have key : (omegaRun E V (rankOneV ψ) t).PosSemidef ∧
      (omegaRun E V (rankOneV ψ) t).trace = 1 := by
    induction t with
    | zero =>
      refine ⟨asm_rankOneV_psd ψ, ?_⟩
      show (rankOneV ψ).trace = 1
      rw [asm_trace_rankOneV, hψ]
      norm_num
    | succ t ih =>
      obtain ⟨hp, htr⟩ := ih
      refine ⟨((omegaQ_props _).1 hp).mul_mul_conjTranspose_same (V t), ?_⟩
      show (V t * omegaQ (omegaRun E V (rankOneV ψ) t) * (V t)ᴴ).trace = 1
      rw [Matrix.trace_mul_cycle, hV t, Matrix.one_mul, (omegaQ_props _).2.1, htr]
  obtain ⟨hp, htr⟩ := key
  have hq := (omegaQ_props _).1 hp
  refine ⟨hp.isHermitian, hq.isHermitian, ?_, ?_⟩
  · rw [traceNorm_posSemidef_eq_trace_re _ hp, htr]
    simp
  · rw [traceNorm_posSemidef_eq_trace_re _ hq, (omegaQ_props _).2.1, htr]
    simp

omit [NeZero d] in
/-- The `Λ`-evolution stays positive. -/
private lemma asm_seqRun_herm {I : Type} [Fintype I] [DecidableEq I] (L : I → CMatrix (Fin d))
    (t : ℕ) : (seqRun E V L (rankOneV ψ) t).IsHermitian ∧
      (ICO.AllChannelDilation.oracleMap (M := E t) L (seqRun E V L (rankOneV ψ) t)).IsHermitian := by
  have key : ∀ t, (seqRun E V L (rankOneV ψ) t).PosSemidef := by
    intro t
    induction t with
    | zero => exact asm_rankOneV_psd ψ
    | succ t ih =>
      have h := MatrixMap.ofKraus_mapsPositive
        (fun i => Matrix.kronecker (L i) (1 : CMatrix (E t))) _ ih
      exact h.mul_mul_conjTranspose_same (V t)
  refine ⟨(key t).isHermitian, ?_⟩
  exact (MatrixMap.ofKraus_mapsPositive
    (fun i => Matrix.kronecker (L i) (1 : CMatrix (E t))) _ (key t)).isHermitian

omit [NeZero d] in
/-- Histories of length `t + 1` are a history of length `t` and a last outcome. -/
private theorem asm_sum_hist_succ {t : ℕ} {β : Type*} [AddCommMonoid β]
    (F : (Fin (t + 1) → Fin d) → β) :
    ∑ h' : Fin (t + 1) → Fin d, F h' = ∑ h : Fin t → Fin d, ∑ j : Fin d, F (hsnoc h j) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv ((Equiv.prodComm (Fin t → Fin d) (Fin d)).trans
    (Fin.snocEquiv (fun _ : Fin (t + 1) => Fin d)))
    (fun x : (Fin t → Fin d) × Fin d => F (hsnoc x.1 x.2)) F (fun x => rfl)).symm

private theorem asm_compVec_hsnoc (t : ℕ) (h : Fin t → Fin d) (j : Fin d) :
    compVec E V ψ (t + 1) (hsnoc h j) =
      visAct (V t) (split (labels h) (compVec E V ψ t h) j) := by
  show visAct (V t) (split (labels (Fin.init (hsnoc h j)))
    (compVec E V ψ t (Fin.init (hsnoc h j))) ((hsnoc h j) (Fin.last t))) = _
  rw [(labels_hsnoc h j).2.1, (labels_hsnoc h j).2.2.1]

/-- The numerical combination of the four estimates. -/
private lemma asm_numeric (n : ℕ) (hn : Small d n) (A : ℝ)
    (hA : A ≤ (21000 * (n : ℝ)) ^ 2 / d) :
    Real.sqrt 6 / 2 * Real.sqrt A + 8 * (n : ℝ) ^ 2 / d + 8 * (n : ℝ) * (n + 1) / d +
        (n : ℝ) / (d + 1) ≤ 26000 * (n : ℝ) / Real.sqrt d := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hs0 : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd
  have hss : Real.sqrt (d : ℝ) ^ 2 = d := Real.sq_sqrt hd.le
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsmall : 10000 * ((n : ℝ) + 1) ^ 2 ≤ d := by
    have h := hn
    unfold Small at h
    exact_mod_cast h
  have hs100 : 100 * ((n : ℝ) + 1) ≤ Real.sqrt d := by
    rw [Real.le_sqrt (by positivity) hd.le]
    nlinarith [hsmall]
  have hsix : Real.sqrt 6 ≤ 49 / 20 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsqA : Real.sqrt A ≤ 21000 * n / Real.sqrt d := by
    have h1 : (21000 * (n : ℝ)) ^ 2 / d = (21000 * n / Real.sqrt d) ^ 2 := by
      rw [div_pow, hss]
    rw [h1] at hA
    calc Real.sqrt A ≤ Real.sqrt ((21000 * n / Real.sqrt d) ^ 2) := Real.sqrt_le_sqrt hA
      _ = 21000 * n / Real.sqrt d := Real.sqrt_sq (by positivity)
  have hT1 : Real.sqrt 6 / 2 * Real.sqrt A ≤ 25725 * n / Real.sqrt d := by
    have h0 : 0 ≤ Real.sqrt A := Real.sqrt_nonneg _
    have h6 : Real.sqrt 6 / 2 ≤ 49 / 40 := by linarith
    calc Real.sqrt 6 / 2 * Real.sqrt A ≤ 49 / 40 * (21000 * n / Real.sqrt d) :=
          mul_le_mul h6 hsqA h0 (by norm_num)
      _ = 25725 * n / Real.sqrt d := by ring
  have hT2 : 8 * (n : ℝ) ^ 2 / d + 8 * (n : ℝ) * (n + 1) / d + (n : ℝ) / (d + 1) ≤
      275 * n / Real.sqrt d := by
    have h3 : (n : ℝ) / (d + 1) ≤ n / d := div_le_div_of_nonneg_left hN hd (by linarith)
    have h4 : 8 * (n : ℝ) ^ 2 / d + 8 * (n : ℝ) * (n + 1) / d + (n : ℝ) / d =
        (16 * (n : ℝ) ^ 2 + 9 * n) / Real.sqrt d ^ 2 := by
      rw [hss]
      ring
    have h5 : (16 * (n : ℝ) ^ 2 + 9 * n) / Real.sqrt d ^ 2 ≤ 275 * n / Real.sqrt d := by
      rw [div_le_div_iff₀ (by positivity) hs0]
      have hk : 0 ≤ 275 * Real.sqrt d - 16 * n - 9 := by linarith
      nlinarith [mul_nonneg (mul_nonneg hN hs0.le) hk]
    linarith
  have e : 25725 * (n : ℝ) / Real.sqrt d + 275 * n / Real.sqrt d = 26000 * n / Real.sqrt d := by
    ring
  linarith

end AsmAux

/-- (i) Outer products of the true and encoded comparison vectors. -/
theorem td_true_enc (hV : ∀ s, (V s)ᴴ * V s = 1) (hψ : ‖ψ‖ = 1) (n : ℕ) (hn : Small d n) :
    normalizedTraceDistance
        (Matrix.of fun a b => ∫ U, (∑ h : Fin n → Fin d, rankOneV (trueVec E V ψ n h U)) a b ∂haar d)
        (Matrix.of fun a b => ∫ U, (∑ h : Fin n → Fin d, rankOneV (encVec E V ψ n h U)) a b ∂haar d) ≤
      Real.sqrt 6 / 2 * Real.sqrt (Apot E V ψ n) := by
  obtain ⟨hTL, hN⟩ := compVec_props E V ψ hV n hn n le_rfl
  have hS : ∀ h : Fin n → Fin d, 16 * (labels h).card ^ 2 ≤ d := fun h =>
    asm_small16 hn (labels_hsnoc h 0).2.2.2
  have hfc : ∀ h, Continuous (trueVec E V ψ n h) := fun h => (trueVec_props E V ψ n h).1
  have hgc : ∀ h, Continuous (encVec E V ψ n h) := fun h => gam_continuous _ _
  have hmain := asm_traceNorm_rankOne_integral (trueVec E V ψ n) (encVec E V ψ n) hfc hgc
  have hcs : ∫ U, ∑ h : Fin n → Fin d, ‖trueVec E V ψ n h U - encVec E V ψ n h U‖ *
        (‖trueVec E V ψ n h U‖ + ‖encVec E V ψ n h U‖) ∂haar d ≤
      Real.sqrt (∫ U, ∑ h : Fin n → Fin d,
          ‖trueVec E V ψ n h U - encVec E V ψ n h U‖ ^ 2 ∂haar d) *
        Real.sqrt (∫ U, ∑ h : Fin n → Fin d,
          (‖trueVec E V ψ n h U‖ + ‖encVec E V ψ n h U‖) ^ 2 ∂haar d) :=
    asm_cs (fun h U => ‖trueVec E V ψ n h U - encVec E V ψ n h U‖)
      (fun h U => ‖trueVec E V ψ n h U‖ + ‖encVec E V ψ n h U‖)
      (fun h => ((hfc h).sub (hgc h)).norm) (fun h => (hfc h).norm.add (hgc h).norm)
  -- the history part of `A_n`
  have hA1 : ∫ U, ∑ h : Fin n → Fin d, ‖trueVec E V ψ n h U - encVec E V ψ n h U‖ ^ 2 ∂haar d ≤
      Apot E V ψ n := by
    rw [integral_finsetSum _ fun h _ => asm_integrable (((hfc h).sub (hgc h)).norm.pow 2)]
    have e : ∑ h : Fin n → Fin d, ∫ U, ‖trueVec E V ψ n h U - encVec E V ψ n h U‖ ^ 2 ∂haar d =
        ∑ h : Fin n → Fin d, l2sq (fun U => trueVec E V ψ n h U - encVec E V ψ n h U) := rfl
    have hb : 0 ≤ ∑ h : Fin n → Fin d, ∑ i ∈ labels h, bres E V ψ n h i ^ 2 :=
      Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [e]
    unfold Apot
    linarith
  -- the norms: `E Σ_h (‖f_h‖ + ‖g_h‖)² ≤ 2 (1 + Σ_h ‖Γ w_h‖²) ≤ 6`
  have hB1 : ∫ U, ∑ h : Fin n → Fin d,
      (‖trueVec E V ψ n h U‖ + ‖encVec E V ψ n h U‖) ^ 2 ∂haar d ≤ 6 := by
    have hf1 : ∀ U, ∑ h : Fin n → Fin d, ‖trueVec E V ψ n h U‖ ^ 2 = 1 := fun U => by
      rw [(trueVec_props E V ψ n (fun _ => 0)).2.2 hV U, hψ, one_pow]
    have hpt : ∀ U, ∑ h : Fin n → Fin d, (‖trueVec E V ψ n h U‖ + ‖encVec E V ψ n h U‖) ^ 2 ≤
        2 + 2 * ∑ h : Fin n → Fin d, ‖encVec E V ψ n h U‖ ^ 2 := by
      intro U
      have h1 : ∑ h : Fin n → Fin d, (‖trueVec E V ψ n h U‖ + ‖encVec E V ψ n h U‖) ^ 2 ≤
          ∑ h : Fin n → Fin d, (2 * ‖trueVec E V ψ n h U‖ ^ 2 + 2 * ‖encVec E V ψ n h U‖ ^ 2) :=
        Finset.sum_le_sum fun h _ => by
          nlinarith [sq_nonneg (‖trueVec E V ψ n h U‖ - ‖encVec E V ψ n h U‖)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hf1 U] at h1
      linarith
    have hint_g : ∀ h : Fin n → Fin d, Integrable (fun U => ‖encVec E V ψ n h U‖ ^ 2) (haar d) :=
      fun h => asm_integrable ((hgc h).norm.pow 2)
    have hsum_g : ∫ U, ∑ h : Fin n → Fin d, ‖encVec E V ψ n h U‖ ^ 2 ∂haar d =
        ∑ h : Fin n → Fin d, l2sq (encVec E V ψ n h) :=
      integral_finsetSum _ fun h _ => hint_g h
    have hI : ∫ U, (2 + 2 * ∑ h : Fin n → Fin d, ‖encVec E V ψ n h U‖ ^ 2) ∂haar d =
        2 + 2 * ∑ h : Fin n → Fin d, l2sq (encVec E V ψ n h) := by
      rw [integral_add (integrable_const _)
        ((integrable_finsetSum _ fun h _ => hint_g h).const_mul 2), integral_const_mul, hsum_g]
      simp
    have hg2 : ∑ h : Fin n → Fin d, l2sq (encVec E V ψ n h) ≤ 2 := by
      calc ∑ h : Fin n → Fin d, l2sq (encVec E V ψ n h) ≤
            ∑ h : Fin n → Fin d, 2 * ‖compVec E V ψ n h‖ ^ 2 :=
            Finset.sum_le_sum fun h _ => l2sq_gam_le (labels h) (hS h) (compVec E V ψ n h) (hTL h)
        _ = 2 := by rw [← Finset.mul_sum, hN, hψ]; norm_num
    have ic1 : Continuous fun U => ∑ h : Fin n → Fin d,
        (‖trueVec E V ψ n h U‖ + ‖encVec E V ψ n h U‖) ^ 2 :=
      continuous_finsetSum _ fun h _ => ((hfc h).norm.add (hgc h).norm).pow 2
    have ic2 : Continuous fun U => 2 + 2 * ∑ h : Fin n → Fin d, ‖encVec E V ψ n h U‖ ^ 2 :=
      continuous_const.add (continuous_const.mul
        (continuous_finsetSum _ fun h _ => (hgc h).norm.pow 2))
    calc _ ≤ ∫ U, (2 + 2 * ∑ h : Fin n → Fin d, ‖encVec E V ψ n h U‖ ^ 2) ∂haar d :=
          integral_mono (asm_integrable ic1) (asm_integrable ic2) hpt
      _ = 2 + 2 * ∑ h : Fin n → Fin d, l2sq (encVec E V ψ n h) := hI
      _ ≤ 6 := by linarith
  have hprod : Real.sqrt (∫ U, ∑ h : Fin n → Fin d,
          ‖trueVec E V ψ n h U - encVec E V ψ n h U‖ ^ 2 ∂haar d) *
        Real.sqrt (∫ U, ∑ h : Fin n → Fin d,
          (‖trueVec E V ψ n h U‖ + ‖encVec E V ψ n h U‖) ^ 2 ∂haar d) ≤
      Real.sqrt (Apot E V ψ n) * Real.sqrt 6 :=
    mul_le_mul (Real.sqrt_le_sqrt hA1) (Real.sqrt_le_sqrt hB1) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  have htot := hmain.trans (hcs.trans hprod)
  show (1 / 2 : ℝ) * traceNorm (_ - _) ≤ _
  linarith

/-- (ii) Removing the final encoding (`traceNorm_encoding` summed over histories). -/
theorem td_enc_hid (hV : ∀ s, (V s)ᴴ * V s = 1) (hψ : ‖ψ‖ = 1) (n : ℕ) (hn : Small d n) :
    normalizedTraceDistance
        (Matrix.of fun a b => ∫ U, (∑ h : Fin n → Fin d, rankOneV (encVec E V ψ n h U)) a b ∂haar d)
        (∑ h : Fin n → Fin d, hidTrace (compVec E V ψ n h)) ≤
      8 * (n : ℝ) ^ 2 / d := by
  obtain ⟨hTL, hN⟩ := compVec_props E V ψ hV n hn n le_rfl
  have hS : ∀ h : Fin n → Fin d, 16 * (labels h).card ^ 2 ≤ d := fun h =>
    asm_small16 hn (labels_hsnoc h 0).2.2.2
  have hcont : ∀ (h : Fin n → Fin d) (c : Fin d × E n),
      Continuous fun U => gam (labels h) (compVec E V ψ n h) U c :=
    fun h c => asm_coord_cont (gam_continuous _ _) c
  have heq : (Matrix.of fun a b => ∫ U, (∑ h : Fin n → Fin d,
        rankOneV (encVec E V ψ n h U)) a b ∂haar d) =
      ∑ h : Fin n → Fin d, Matrix.of fun c c' => ∫ U, gam (labels h) (compVec E V ψ n h) U c *
        star (gam (labels h) (compVec E V ψ n h) U c') ∂haar d := by
    ext a b
    simp only [Matrix.of_apply, Matrix.sum_apply, rankOneV, encVec]
    exact integral_finsetSum _ fun h _ => asm_integrable ((hcont h a).mul (hcont h b).star)
  have hb : traceNorm (∑ h : Fin n → Fin d, ((Matrix.of fun c c' =>
      ∫ U, gam (labels h) (compVec E V ψ n h) U c *
        star (gam (labels h) (compVec E V ψ n h) U c') ∂haar d) -
      hidTrace (compVec E V ψ n h))) ≤ 16 * (n : ℝ) ^ 2 / d := by
    calc _ ≤ ∑ h : Fin n → Fin d, traceNorm ((Matrix.of fun c c' =>
          ∫ U, gam (labels h) (compVec E V ψ n h) U c *
            star (gam (labels h) (compVec E V ψ n h) U c') ∂haar d) -
          hidTrace (compVec E V ψ n h)) := traceNorm_sum_le_sum_traceNorm _ _
      _ ≤ ∑ h : Fin n → Fin d, 16 * ((labels h).card : ℝ) ^ 2 / d * ‖compVec E V ψ n h‖ ^ 2 :=
          Finset.sum_le_sum fun h _ => traceNorm_encoding _ (hS h) _ (hTL h)
      _ ≤ ∑ h : Fin n → Fin d, 16 * (n : ℝ) ^ 2 / d * ‖compVec E V ψ n h‖ ^ 2 := by
          refine Finset.sum_le_sum fun h _ => ?_
          have hc : ((labels h).card : ℝ) ≤ n := by exact_mod_cast (labels_hsnoc h 0).2.2.2
          gcongr
      _ = 16 * (n : ℝ) ^ 2 / d := by rw [← Finset.mul_sum, hN, hψ]; ring
  have hb' : traceNorm ((Matrix.of fun a b => ∫ U, (∑ h : Fin n → Fin d,
        rankOneV (encVec E V ψ n h U)) a b ∂haar d) -
      ∑ h : Fin n → Fin d, hidTrace (compVec E V ψ n h)) ≤ 16 * (n : ℝ) ^ 2 / d := by
    rw [heq, ← Finset.sum_sub_distrib]
    exact hb
  have e : 8 * (n : ℝ) ^ 2 / d = (1 / 2 : ℝ) * (16 * (n : ℝ) ^ 2 / d) := by ring
  show (1 / 2 : ℝ) * traceNorm (_ - _) ≤ _
  rw [e]
  exact mul_le_mul_of_nonneg_left hb' (by norm_num)

/-- (iii) The reference experiment versus the circuit with `Ω` (`split_state` and
contractivity). -/
theorem td_hid_omega (hV : ∀ s, (V s)ᴴ * V s = 1) (hψ : ‖ψ‖ = 1) (n : ℕ) (hn : Small d n) :
    normalizedTraceDistance (∑ h : Fin n → Fin d, hidTrace (compVec E V ψ n h))
        (omegaRun E V (rankOneV ψ) n) ≤ 8 * (n : ℝ) * (n + 1) / d := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have key : ∀ t, t ≤ n → traceNorm ((∑ h : Fin t → Fin d, hidTrace (compVec E V ψ t h)) -
      omegaRun E V (rankOneV ψ) t) ≤ 8 * (t : ℝ) * (t + 1) / d := by
    intro t
    induction t with
    | zero =>
      intro _
      have h0 : (∑ h : Fin 0 → Fin d, hidTrace (compVec E V ψ 0 h)) -
          omegaRun E V (rankOneV ψ) 0 = 0 := by
        rw [Fintype.sum_unique]
        show hidTrace (embed0 ψ) - rankOneV ψ = 0
        rw [hidTrace_embed0, sub_self]
      rw [h0, traceNorm_zero]
      simp
    | succ t ih =>
      intro ht
      have ih' := ih (by omega)
      obtain ⟨hTL, hN⟩ := compVec_props E V ψ hV n hn t (by omega)
      obtain ⟨hσH, hΩσH, -, -⟩ := asm_omegaRun_facts E V ψ hV hψ t
      have hsm : ∀ h : Fin t → Fin d, Small d (labels h).card := fun h =>
        asm_small_mono hn (le_trans (labels_hsnoc h 0).2.2.2 (by omega))
      have hρ1 : (∑ h' : Fin (t + 1) → Fin d, hidTrace (compVec E V ψ (t + 1) h')) =
          V t * (∑ h : Fin t → Fin d, ∑ j : Fin d,
            hidTrace (split (labels h) (compVec E V ψ t h) j)) * (V t)ᴴ := by
        rw [asm_sum_hist_succ]
        simp only [asm_compVec_hsnoc, hidTrace_visAct, Matrix.mul_sum, Matrix.sum_mul]
      have hσ1 : omegaRun E V (rankOneV ψ) (t + 1) =
          V t * omegaQ (omegaRun E V (rankOneV ψ) t) * (V t)ᴴ := rfl
      have hρH : (∑ h : Fin t → Fin d, hidTrace (compVec E V ψ t h)).IsHermitian :=
        asm_isHermitian_sum _ _ fun h _ => asm_hidTrace_herm _
      have hAH : (∑ h : Fin t → Fin d, ∑ j : Fin d,
          hidTrace (split (labels h) (compVec E V ψ t h) j)).IsHermitian :=
        asm_isHermitian_sum _ _ fun h _ => asm_isHermitian_sum _ _ fun j _ => asm_hidTrace_herm _
      have e2 : (∑ h : Fin t → Fin d, ∑ j : Fin d,
            hidTrace (split (labels h) (compVec E V ψ t h) j)) -
            omegaQ (omegaRun E V (rankOneV ψ) t) =
          (∑ h : Fin t → Fin d, ((∑ j : Fin d,
            hidTrace (split (labels h) (compVec E V ψ t h) j)) -
              omegaQ (hidTrace (compVec E V ψ t h)))) +
          omegaQ ((∑ h : Fin t → Fin d, hidTrace (compVec E V ψ t h)) -
            omegaRun E V (rankOneV ψ) t) :=
        asm_regroup (fun h => ∑ j : Fin d, hidTrace (split (labels h) (compVec E V ψ t h) j))
          (fun h => hidTrace (compVec E V ψ t h)) _
      have hb1 : traceNorm (∑ h : Fin t → Fin d, ((∑ j : Fin d,
            hidTrace (split (labels h) (compVec E V ψ t h) j)) -
              omegaQ (hidTrace (compVec E V ψ t h)))) ≤ 16 * ((t : ℝ) + 1) / d := by
        calc _ ≤ ∑ h : Fin t → Fin d, traceNorm ((∑ j : Fin d,
              hidTrace (split (labels h) (compVec E V ψ t h) j)) -
                omegaQ (hidTrace (compVec E V ψ t h))) := traceNorm_sum_le_sum_traceNorm _ _
          _ ≤ ∑ h : Fin t → Fin d, 16 * ((t : ℝ) + 1) / d * ‖compVec E V ψ t h‖ ^ 2 := by
            refine Finset.sum_le_sum fun h _ => (split_state _ (hsm h) _ (hTL h)).trans ?_
            have hc : ((labels h).card : ℝ) ≤ t := by exact_mod_cast (labels_hsnoc h 0).2.2.2
            gcongr
          _ = 16 * ((t : ℝ) + 1) / d := by rw [← Finset.mul_sum, hN, hψ]; ring
      have hb2 : traceNorm (omegaQ ((∑ h : Fin t → Fin d, hidTrace (compVec E V ψ t h)) -
            omegaRun E V (rankOneV ψ) t)) ≤
          traceNorm ((∑ h : Fin t → Fin d, hidTrace (compVec E V ψ t h)) -
            omegaRun E V (rankOneV ψ) t) :=
        (omegaQ_props _).2.2 (hρH.sub hσH)
      rw [hρ1, hσ1, ← Matrix.sub_mul, ← Matrix.mul_sub]
      calc _ ≤ traceNorm ((∑ h : Fin t → Fin d, ∑ j : Fin d,
              hidTrace (split (labels h) (compVec E V ψ t h) j)) -
              omegaQ (omegaRun E V (rankOneV ψ) t)) :=
            asm_traceNorm_conj (V t) (hV t) _ (hAH.sub hΩσH)
        _ = traceNorm ((∑ h : Fin t → Fin d, ((∑ j : Fin d,
              hidTrace (split (labels h) (compVec E V ψ t h) j)) -
                omegaQ (hidTrace (compVec E V ψ t h)))) +
              omegaQ ((∑ h : Fin t → Fin d, hidTrace (compVec E V ψ t h)) -
                omegaRun E V (rankOneV ψ) t)) := by rw [e2]
        _ ≤ _ := traceNorm_add_le _ _
        _ ≤ 16 * ((t : ℝ) + 1) / d + 8 * (t : ℝ) * (t + 1) / d := add_le_add hb1 (hb2.trans ih')
        _ = 8 * ((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1) / d := by push_cast; ring
  have hk := key n le_rfl
  show (1 / 2 : ℝ) * traceNorm (_ - _) ≤ _
  have h0 : (0 : ℝ) ≤ 8 * (n : ℝ) * (n + 1) / d := by positivity
  linarith

/-- (iv) Replacing `Ω` by `Λ = (id + dΩ)/(d+1)` costs at most `1/(d+1)` per call. -/
theorem td_omega_lambda (hV : ∀ s, (V s)ᴴ * V s = 1) (hψ : ‖ψ‖ = 1) {I : Type} [Fintype I]
    [DecidableEq I] (L : I → CMatrix (Fin d)) (hL : MatrixMap.ofKraus L = twirledDephasing)
    (n : ℕ) :
    normalizedTraceDistance (omegaRun E V (rankOneV ψ) n) (seqRun E V L (rankOneV ψ) n) ≤
      (n : ℝ) / (d + 1) := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hc0 : (0 : ℝ) ≤ ((d : ℝ) + 1)⁻¹ := by positivity
  have hcC : ((d : ℂ) + 1)⁻¹ = ((((d : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by simp
  have hcd : ((d : ℂ) + 1)⁻¹ * ((d : ℂ) + 1) = 1 :=
    inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero d)
  have key : ∀ t, traceNorm (omegaRun E V (rankOneV ψ) t - seqRun E V L (rankOneV ψ) t) ≤
      2 * (t : ℝ) / (d + 1) := by
    intro t
    induction t with
    | zero =>
      show traceNorm (rankOneV ψ - rankOneV ψ) ≤ _
      rw [sub_self, traceNorm_zero]
      simp
    | succ t ih =>
      obtain ⟨hσH, hΩσH, hσ1, hΩσ1⟩ := asm_omegaRun_facts E V ψ hV hψ t
      obtain ⟨hτH, hOτH⟩ := asm_seqRun_herm E V ψ L t
      have e1 : omegaRun E V (rankOneV ψ) (t + 1) - seqRun E V L (rankOneV ψ) (t + 1) =
          V t * (omegaQ (omegaRun E V (rankOneV ψ) t) -
            ICO.AllChannelDilation.oracleMap (M := E t) L (seqRun E V L (rankOneV ψ) t)) *
              (V t)ᴴ := by
        show V t * omegaQ (omegaRun E V (rankOneV ψ) t) * (V t)ᴴ -
          V t * ICO.AllChannelDilation.oracleMap (M := E t) L (seqRun E V L (rankOneV ψ) t) *
            (V t)ᴴ = _
        rw [Matrix.mul_sub, Matrix.sub_mul]
      have e2 : omegaQ (omegaRun E V (rankOneV ψ) t) -
            ICO.AllChannelDilation.oracleMap (M := E t) L (seqRun E V L (rankOneV ψ) t) =
          ICO.AllChannelDilation.oracleMap (M := E t) L
              (omegaRun E V (rankOneV ψ) t - seqRun E V L (rankOneV ψ) t) +
            ((((d : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
              (omegaQ (omegaRun E V (rankOneV ψ) t) - omegaRun E V (rankOneV ψ) t) := by
        rw [map_sub, oracleMap_twirled L hL (omegaRun E V (rankOneV ψ) t), ← hcC]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination (-(omegaQ (omegaRun E V (rankOneV ψ) t) i j)) * hcd
      have hb1 : traceNorm (ICO.AllChannelDilation.oracleMap (M := E t) L
            (omegaRun E V (rankOneV ψ) t - seqRun E V L (rankOneV ψ) t)) ≤
          traceNorm (omegaRun E V (rankOneV ψ) t - seqRun E V L (rankOneV ψ) t) :=
        asm_oracle_contract L hL _ (hσH.sub hτH)
      have hb2 : traceNorm (((((d : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
            (omegaQ (omegaRun E V (rankOneV ψ) t) - omegaRun E V (rankOneV ψ) t)) ≤
          ((d : ℝ) + 1)⁻¹ * 2 := by
        rw [traceNorm_real_smul_eq hc0]
        refine mul_le_mul_of_nonneg_left ?_ hc0
        calc traceNorm (omegaQ (omegaRun E V (rankOneV ψ) t) - omegaRun E V (rankOneV ψ) t)
            ≤ traceNorm (omegaQ (omegaRun E V (rankOneV ψ) t)) +
              traceNorm (-omegaRun E V (rankOneV ψ) t) := by
              rw [sub_eq_add_neg]
              exact traceNorm_add_le _ _
          _ = 2 := by rw [traceNorm_neg, hΩσ1, hσ1]; norm_num
      rw [e1]
      calc _ ≤ traceNorm (omegaQ (omegaRun E V (rankOneV ψ) t) -
              ICO.AllChannelDilation.oracleMap (M := E t) L (seqRun E V L (rankOneV ψ) t)) :=
            asm_traceNorm_conj (V t) (hV t) _ (hΩσH.sub hOτH)
        _ = traceNorm (ICO.AllChannelDilation.oracleMap (M := E t) L
              (omegaRun E V (rankOneV ψ) t - seqRun E V L (rankOneV ψ) t) +
            ((((d : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
              (omegaQ (omegaRun E V (rankOneV ψ) t) - omegaRun E V (rankOneV ψ) t)) := by
            rw [e2]
        _ ≤ _ := traceNorm_add_le _ _
        _ ≤ 2 * (t : ℝ) / (d + 1) + ((d : ℝ) + 1)⁻¹ * 2 := add_le_add (hb1.trans ih) hb2
        _ = 2 * ((t + 1 : ℕ) : ℝ) / (d + 1) := by push_cast; ring
  have hk := key n
  show (1 / 2 : ℝ) * traceNorm (_ - _) ≤ _
  have e : (1 / 2 : ℝ) * (2 * (n : ℝ) / (d + 1)) = (n : ℝ) / (d + 1) := by ring
  linarith

/-- The Lüders evolution averaged over the hidden basis versus the evolution with `Λ`. -/
theorem seq_bound (hV : ∀ s, (V s)ᴴ * V s = 1) (hψ : ‖ψ‖ = 1) {I : Type} [Fintype I]
    [DecidableEq I] (L : I → CMatrix (Fin d)) (hL : MatrixMap.ofKraus L = twirledDephasing)
    (n : ℕ) (hn : Small d n) :
    normalizedTraceDistance
        (Matrix.of fun a b => ∫ U, seqRun E V
          (ICO.SwitchObservable.basisProjection (U : CMatrix (Fin d))) (rankOneV ψ) n a b ∂haar d)
        (seqRun E V L (rankOneV ψ) n) ≤ 26000 * (n : ℝ) / Real.sqrt d := by
  have hfirst : (Matrix.of fun a b => ∫ U, seqRun E V
        (ICO.SwitchObservable.basisProjection (U : CMatrix (Fin d))) (rankOneV ψ) n a b ∂haar d) =
      (Matrix.of fun a b => ∫ U, (∑ h : Fin n → Fin d,
        rankOneV (trueVec E V ψ n h U)) a b ∂haar d) := by
    simp only [seqRun_luders]
  rw [hfirst]
  have h1 := td_true_enc E V ψ hV hψ n hn
  have h2 := td_enc_hid E V ψ hV hψ n hn
  have h3 := td_hid_omega E V ψ hV hψ n hn
  have h4 := td_omega_lambda E V ψ hV hψ L hL n
  have t1 := normalizedTraceDistance_triangle
    (Matrix.of fun a b => ∫ U, (∑ h : Fin n → Fin d,
      rankOneV (trueVec E V ψ n h U)) a b ∂haar d)
    (Matrix.of fun a b => ∫ U, (∑ h : Fin n → Fin d,
      rankOneV (encVec E V ψ n h U)) a b ∂haar d)
    (seqRun E V L (rankOneV ψ) n)
  have t2 := normalizedTraceDistance_triangle
    (Matrix.of fun a b => ∫ U, (∑ h : Fin n → Fin d,
      rankOneV (encVec E V ψ n h U)) a b ∂haar d)
    (∑ h : Fin n → Fin d, hidTrace (compVec E V ψ n h))
    (seqRun E V L (rankOneV ψ) n)
  have t3 := normalizedTraceDistance_triangle
    (∑ h : Fin n → Fin d, hidTrace (compVec E V ψ n h))
    (omegaRun E V (rankOneV ψ) n)
    (seqRun E V L (rankOneV ψ) n)
  have hA := Apot_bound E V ψ hV hψ n hn n le_rfl
  have hnum := asm_numeric n hn (Apot E V ψ n) hA
  linarith

end

end Indefinite.HM
