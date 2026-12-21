import Indefinite.LAppDerivLowA

/-!
# Low-range derivative norm bound `[L25]` (`LAppDerivLow`)

Tier C module `LAppDerivLow` (row `LAppDerivLow` of Tier C outline Part 5.7, Lemma 9
chain).  The helper definitions and lemmas (`retProb`, `dVA1`/`dVB1`, `[L24]` `slotDeriv_gram`,
`derivHist_normSq_le`, `pauli_slotOut_mul_slotDeriv`, `chiIns`/`chiHist`/`chiOut`, `avgY`,
`embedY` intertwinings, `normSq_sum_liftRun_BHtSet_eq_auxY`, and `BHt_orthogonal_pair`) live in
`LAppDerivLowA`, imported and re-exported here; consumers (`LAppLemma9`) import this file only.

**Paper.**  Appendix D (`sections/weights.tex`), subsection `app:derivlow` (lines 267–306), and
Appendix F (`sections/unequal.tex`, lines 86–90).  Decompose `𝒟 v_π = ∑_{H ≠ 0} B_H ∂_H v_π` by the
relative order of the differentiated returning slot `i`, the returning test slot `s`, and the
outward test slot `t` (`s < t`, `i ≠ t` since `i, s ∈ slotSet P (!π)` and `t ∈ slotSet P π`):
* **`i > t`** (`deriv_case_after`): orthogonal over `i` (`LC.insertion_last`) and `H`
  (`slotDeriv_gram`), `LAppNormLow.norm_test_prefix` ⇒ `≤ 4 ((1+λ)/λ)² ((1+θ)/θ) R_ret ‖ψ‖²`;
* **`s < i < t`** (`deriv_case_between`): orthogonal over `t` (`BHt_orthogonal_pair`), `O_t → Y`,
  `LC.prefix_ineq`, `sum_BtEnv_sq_le`, Pythagoras over `i`, `slotDeriv_gram` over `H`, and
  `LAppNormLow.LH_norm_le_lt` ⇒ `≤ 4 ((1+λ)/λ)² ((1+θ)/θ) R_ret ‖ψ‖²`;
* **`i < s < t`** (`deriv_case_before`): orthogonal over `t`, `O_t → Y`, `LC.prefix_ineq`,
  `sum_BtEnv_sq_le`, Pythagoras over `s` (`toRefY_pauli_mul_WsAux_centered`), trace `O_s` to get
  orthogonality over `H`, trace `Y` (`avY_WsAux_sq_le`), `normSq_tagCProj_slotOp_le`, and
  `derivHist_normSq_le` ⇒ `≤ (1+λ)⁴ ((1+θ)/θ) R_ret² ‖ψ‖²`;
* **`i = s < t`** (`deriv_case_equal`): orthogonal over `t`, `pauli_slotOut_mul_slotDeriv` (factor
  `(N - 1)/N · i` of modulus `≤ 1`), `O_t → Y`, propagate to `chiOut`,
  `LAppNormLow.sum_normSq_Bt_sum_WsAux_le`, `avY_AsAux_le`, and `normSq_chiOut_le`
  ⇒ `≤ 4 ((1+λ)/λ) (1+λ)² ((1+θ)/θ) R_ret ‖ψ‖²`.

Here `R_ret = |slotSet P (!π)| · retProb pA pB r π / 4^k`, which is `≤ δ` for `LowParams` with
`P.CountLE LP.mA LP.mB` (`card_retSlots_mul_retProb_le_low`).  Combining the four cases via
`(a₁ + a₂ + a₃ + a₄)² ≤ 4 (a₁² + a₂² + a₃² + a₄²)` yields `deriv_normSq_le`, `deriv_normSq_le_low`
(`≤ 640 δ / λ³ · y`), `deriv_norm_le`, and `deriv_norm_le_low` (`≤ √(640 δ / λ³ · y)`).

**Plan.**  Tier C outline Part 5.7 (row `LAppDerivLow`: imports `LAppNormLow`,
`LCBackward`; consumers `LAppLemma9`), R12; lower-bound appendix outline `[L24]`, `[L25]`, and §5.3
entry `LAppDerivLow` (`deriv_case_after`, `deriv_case_between`, `deriv_case_before`,
`deriv_case_equal`, `deriv_norm_le`).

## Conventions

* `DvLow` is definitionally equal to `TCInterfaces.LowTest2.Dv` when `T.coeff H t ϕ = BHt … H.1 t`
  (`dVA1`/`dVB1` match `TC.lowDVA`/`TC.lowDVB` and `BH = ∑ t, BHt … t`).
* `deriv_norm_le` and `deriv_norm_le_low` state continuity entrywise (`∀ i j, Continuous …`) to
  avoid any topology mismatch between `Pi.topologicalSpace` and `Matrix.Norms.L2Operator`.
* Explicit constants in `θ, λ, R_ret`; `*_low` specializes to `θ = outTheta LP π`, `lam = cs.lam`,
  `R_ret ≤ cs.δ ≤ 1`, and `∑ x, ‖ψ x‖ ^ 2 ≤ 1`, giving `640 * cs.δ / cs.lam ^ 3 * outLen LP π`.

## Proof routes

* `DvLow_eq_add`: expand `BH = ∑ t, BHt` and `derivFinal = ∑ i, runWith (insAt i …)`; drop
  `t ∉ slotSet P π` (`BHt_eq_zero_of_notMem`) and `i ∉ slotSet P (!π)` (`dSlot_eq_zero_of_notMem`);
  split `i ≠ t` into `t < i` and `i < t`; for `i < t`, partition `(slotSet P (!π)).filter (· < t)`
  into `filter (· < i)`, `filter (i < ·)` and `{i}` using `BHtSet_union_of_disjoint`.
* `deriv_case_after`: regroup by `(H, i)`.  Distinct `i₁ ≠ i₂` vanish by `LC.insertion_last`
  (`SuppLT (max i₁ i₂)` for `(∑_{t < i₁} BHt H₁ t)ᴴ * ∑_{t < i₂} BHt H₂ t`).  For `i₁ = i₂ = i`,
  cancel backwards to `i + 1`, cancel `midOp i`, commute `liftRun (∑_{t < i} BHt)` past
  `slotOp dVA dVB i` (`SuppLT i`), and apply `slotDeriv_gram` (vanishes for `H₁ ≠ H₂`).  For
  `H₁ = H₂`, apply `slotDeriv_normSq_le` and `LAppNormLow.norm_test_prefix`.
* `deriv_case_between`: split into squares over `t ∈ slotSet P π` (`BHt_orthogonal_pair`), cancel
  backwards to `t + 1` and drop `midOp t`, apply `normSq_sum_liftRun_BHtSet_eq_auxY` (noting
  `LHAux H (filter (· < i)) = LHAuxLt H i`).  Propagate by `LC.prefix_ineq` to
  `z(y, τ) = ∑_{H, i < τ} LHAuxLt H i *ᵥ embedY y (runHist (insAt i dS_{i, H}) ψ τ)` (centered
  increments at `i ∈ slotSet P (!π)` by `toRefY_LHAuxLt_suppLT` and `slotDeriv_centered`), apply
  `sum_BtEnv_sq_le`, Pythagoras over `i`, `slotDeriv_gram` over `H`, `slotDeriv_normSq_le`, and
  `LAppNormLow.LH_norm_le_lt`.
* `deriv_case_before`: split into squares over `t ∈ slotSet P π` (`BHt_orthogonal_pair`), swap
  `∑_{i < t} ∑_{i < s < t}` to `∑_{s < t} ∑_{i < s}`, cancel to `t + 1`, apply
  `normSq_sum_liftRun_BHtSet_eq_auxY`.  Propagate by `LC.prefix_ineq` to
  `z(y, τ) = ∑_{H, s < τ} (Hᵀ_{O_s} W_s) *ᵥ embedY y (∑_{i < s} runHist (insAt i dS_{i, H}) ψ τ)`
  (centered increments at `s ∈ slotSet P (!π)` by `toRefY_pauli_mul_WsAux_centered`), apply
  `sum_BtEnv_sq_le`, Pythagoras over `s`, trace `O_s` (`slotOp_conjTranspose_mul_avAt`,
  `WsAux_commute_op1_slotOut`, `LC.trace_pauli_mul`), apply `sum_inner_embedY_eq_avgY`,
  `avgY_tagC_mul_mul_tagC`, `avgY_le_smul_one` with `avY_WsAux_sq_le`, `normSq_tagCProj_slotOp_le`,
  and `derivHist_normSq_le_card`.
* `deriv_case_equal`: split into squares over `t ∈ slotSet P π` (`BHt_orthogonal_pair`), cancel to
  `t + 1`, apply `normSq_sum_liftRun_BHtSet_eq_auxY`, move `op1 (Oreg s) Hᵀ` past `WsAux s`,
  `embedY`, and slots `> s`, apply `pauli_slotOut_mul_slotDeriv` (factor `i (4^k - 1) / 4^k` of
  norm `≤ 1`), propagate `(1 ⊗ B_t) ∑_{s < t} W_s χ_s(t + 1, y)` to `chiOut` via `postOp` and
  `slotOp`/`midOp` intertwinings (`SuppLE t`), apply `LAppNormLow.sum_normSq_Bt_sum_WsAux_le`,
  `sum_inner_embedYOut_eq_avgY`, `avgY_le_smul_one` with `avY_AsAux_le`, and `normSq_chiOut_le`.
* `deriv_norm_le`: integrate `deriv_normSq_le` over the probability measure `LC.mu1 k κ` using
  `LC.integrable_compact_of_continuous` (`continuous_BHt`, `LC.continuous_lift`,
  `LC.continuous_derivFinal`) and `MeasureTheory.integral_mono`.

Private helpers go in the namespace `Indefinite.LApp.LAppDerivLowAux`.
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory QIT

namespace Indefinite.LApp

noncomputable section

namespace LAppDerivLowAux

theorem card_pidx_ne_zero_le (k : ℕ) : (Fintype.card {H : LC.PIdx k // H ≠ 0} : ℝ) ≤ 4 ^ k := by
  have h1 : Fintype.card {H : LC.PIdx k // H ≠ 0} ≤ Fintype.card (LC.PIdx k) :=
    Fintype.card_subtype_le _
  rw [LC.card_pidx] at h1
  exact_mod_cast h1

theorem normSq_sum_le_card_mul_sum {ι Ω : Type*} [Fintype Ω] (s : Finset ι)
    (f : ι → Ω → ℂ) :
    ∑ ω, ‖(∑ i ∈ s, f i) ω‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ∑ ω, ‖f i ω‖ ^ 2 := by
  have hpt : ∀ ω : Ω, ‖(∑ i ∈ s, f i) ω‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i ω‖ ^ 2 := by
    intro ω
    rw [Finset.sum_apply]
    calc ‖∑ i ∈ s, f i ω‖ ^ 2
        ≤ (∑ i ∈ s, ‖f i ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s _) 2
      _ ≤ (∑ _i ∈ s, (1 : ℝ) ^ 2) * ∑ i ∈ s, ‖f i ω‖ ^ 2 := by
          simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i ω‖)
      _ = (s.card : ℝ) * ∑ i ∈ s, ‖f i ω‖ ^ 2 := by simp
  calc ∑ ω, ‖(∑ i ∈ s, f i) ω‖ ^ 2
      ≤ ∑ ω, (s.card : ℝ) * ∑ i ∈ s, ‖f i ω‖ ^ 2 := Finset.sum_le_sum fun ω _ => hpt ω
    _ = (s.card : ℝ) * ∑ i ∈ s, ∑ ω, ‖f i ω‖ ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]

theorem sum_normSq_add_of_orth {Ω : Type*} [Fintype Ω] {a b : Ω → ℂ} (h : star a ⬝ᵥ b = 0) :
    ∑ ω, ‖(a + b) ω‖ ^ 2 = ∑ ω, ‖a ω‖ ^ 2 + ∑ ω, ‖b ω‖ ^ 2 := by
  have h' : star b ⬝ᵥ a = 0 := by
    have := congrArg star h
    rw [star_zero, star_dotProduct, star_star] at this
    exact this
  have hexp : star (a + b) ⬝ᵥ (a + b) = star a ⬝ᵥ a + star b ⬝ᵥ b := by
    rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, h, h', add_zero, zero_add]
  rw [LAppDerivLowAAux.star_dotProduct_self, LAppDerivLowAAux.star_dotProduct_self,
    LAppDerivLowAAux.star_dotProduct_self, ← Complex.ofReal_add] at hexp
  exact_mod_cast hexp

theorem sum_normSq_sum_of_orth {ι Ω : Type*} [Fintype Ω] (s : Finset ι) (f : ι → Ω → ℂ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → star (f i) ⬝ᵥ f j = 0) :
    ∑ ω, ‖(∑ i ∈ s, f i) ω‖ ^ 2 = ∑ i ∈ s, ∑ ω, ‖f i ω‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hcross : star (f a) ⬝ᵥ (∑ i ∈ s, f i) = 0 := by
      rw [dotProduct_sum]
      exact Finset.sum_eq_zero fun i hi =>
        horth a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun heq => ha (heq ▸ hi))
    rw [sum_normSq_add_of_orth hcross,
      ih (fun i hi j hj hne =>
        horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne)]

theorem inner_mulVec_conj {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (B : CMatrix m) (x y : n → ℂ) :
    star (A *ᵥ x) ⬝ᵥ (B *ᵥ (A *ᵥ y)) = star x ⬝ᵥ ((Aᴴ * B * A) *ᵥ y) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem sum_normSq_mulVec_eq_re_dot {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (x : n → ℂ) :
    ∑ i, ‖(A *ᵥ x) i‖ ^ 2 = (star x ⬝ᵥ ((Aᴴ * A) *ᵥ x)).re := by
  have hc : ((∑ i, ‖(A *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) = star x ⬝ᵥ ((Aᴴ * A) *ᵥ x) := by
    rw [← LAppDerivLowAAux.star_dotProduct_self, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec]
  simpa only [Complex.ofReal_re] using congrArg Complex.re hc

theorem re_dot_le_of_le_smul_one {α : Type*} [Fintype α] [DecidableEq α]
    {M : CMatrix α} {c : ℝ} (hM : M ≤ ((c : ℝ) : ℂ) • (1 : CMatrix α)) (v : α → ℂ) :
    (star v ⬝ᵥ (M *ᵥ v)).re ≤ c * ∑ i, ‖v i‖ ^ 2 := by
  have h := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hM).dotProduct_mulVec_nonneg v)).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, LAppDerivLowAAux.star_dotProduct_self,
    Complex.ofReal_re] at h
  linarith

theorem sum_normSq_mulVec_le_norm_sq {α : Type*} [Fintype α] [DecidableEq α]
    (M : CMatrix α) (v : α → ℂ) :
    ∑ i, ‖(M *ᵥ v) i‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  have h : ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 v‖ := by
    simpa [Matrix.l2_opNorm_def] using
      ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin M).toContinuousLinearMap
        (WithLp.toLp 2 v)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  simpa only [WithLp.ofLp_toLp] using hsq

theorem re_dot_liftRun_le_of_le_smul_one {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    {M : CMatrix (R × TC.Env P.L (LA ⊕ LB))} {c : ℝ}
    (hM : M ≤ ((c : ℝ) : ℂ) • (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB))))
    (v : LC.Omega P R LA LB → ℂ) :
    (star v ⬝ᵥ (LC.liftRun P M *ᵥ v)).re ≤ c * ∑ ω, ‖v ω‖ ^ 2 := by
  have heq : (star v ⬝ᵥ (LC.liftRun P M *ᵥ v)).re =
      ∑ a : Fin D × P.Mem,
        (star (fun q => v (a, q)) ⬝ᵥ (M *ᵥ fun q => v (a, q))).re := by
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Fintype.sum_prod_type, LC.liftRun_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => ?_
    congr 2
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hm'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Ne.symm hm']
      · intro hm; exact absurd (Finset.mem_univ m) hm
    · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx']
    · intro hm; exact absurd (Finset.mem_univ x) hm
  rw [heq]
  calc ∑ a : Fin D × P.Mem, (star (fun q => v (a, q)) ⬝ᵥ (M *ᵥ fun q => v (a, q))).re
      ≤ ∑ a : Fin D × P.Mem, c * ∑ q, ‖v (a, q)‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => re_dot_le_of_le_smul_one hM _
    _ = c * ∑ ω, ‖v ω‖ ^ 2 := by rw [← Finset.mul_sum, ← Fintype.sum_prod_type']

theorem re_dot_lift_le_of_le_smul_one {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    {M : CMatrix (R × TC.Env P.L (LA ⊕ LB))} {c : ℝ}
    (hM : M ≤ ((c : ℝ) : ℂ) • (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB))))
    (v : LC.OmegaOut P R LA LB → ℂ) :
    (star v ⬝ᵥ (LC.lift P M *ᵥ v)).re ≤ c * ∑ ω, ‖v ω‖ ^ 2 := by
  have heq : (star v ⬝ᵥ (LC.lift P M *ᵥ v)).re =
      ∑ a : (Fin 2 × Fin D) × P.Junk,
        (star (fun q => v (a, q)) ⬝ᵥ (M *ᵥ fun q => v (a, q))).re := by
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Fintype.sum_prod_type, LC.lift_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun z _ => ?_
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun i _ => ?_
    congr 2
    rw [Finset.sum_eq_single o]
    · rw [Finset.sum_eq_single z]
      · simp
      · intro z' _ hz'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Ne.symm hz']
      · intro hm; exact absurd (Finset.mem_univ z) hm
    · intro o' _ ho'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ho']
    · intro hm; exact absurd (Finset.mem_univ o) hm
  rw [heq]
  calc ∑ a : (Fin 2 × Fin D) × P.Junk,
          (star (fun q => v (a, q)) ⬝ᵥ (M *ᵥ fun q => v (a, q))).re
      ≤ ∑ a : (Fin 2 × Fin D) × P.Junk, c * ∑ q, ‖v (a, q)‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => re_dot_le_of_le_smul_one hM _
    _ = c * ∑ ω, ‖v ω‖ ^ 2 := by rw [← Finset.mul_sum, ← Fintype.sum_prod_type']

theorem sum_normSq_liftRun_le_norm_sq {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (M : CMatrix (R × TC.Env P.L (LA ⊕ LB))) (v : LC.Omega P R LA LB → ℂ) :
    ∑ ω, ‖(LC.liftRun P M *ᵥ v) ω‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ ω, ‖v ω‖ ^ 2 := by
  have heq : ∑ ω, ‖(LC.liftRun P M *ᵥ v) ω‖ ^ 2 =
      ∑ a : Fin D × P.Mem, ∑ q, ‖(M *ᵥ fun q' => v (a, q')) q‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => ?_
    congr 2
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, LC.liftRun_apply]
    rw [Finset.sum_eq_single a.1]
    · rw [Finset.sum_eq_single a.2]
      · simp
      · intro m' _ hm'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Prod.ext_iff, Ne.symm hm']
      · intro hm; exact absurd (Finset.mem_univ a.2) hm
    · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, Ne.symm hx']
    · intro hm; exact absurd (Finset.mem_univ a.1) hm
  rw [heq]
  calc ∑ a : Fin D × P.Mem, ∑ q, ‖(M *ᵥ fun q' => v (a, q')) q‖ ^ 2
      ≤ ∑ a : Fin D × P.Mem, ‖M‖ ^ 2 * ∑ q, ‖v (a, q)‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => sum_normSq_mulVec_le_norm_sq M _
    _ = ‖M‖ ^ 2 * ∑ ω, ‖v ω‖ ^ 2 := by rw [← Finset.mul_sum, ← Fintype.sum_prod_type']

theorem sum_normSq_liftRun_toRefY_le {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (M : CMatrix (RefEnvYCfg P k κ))
    (v : LC.Omega P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) → ℂ) :
    ∑ ω, ‖(LC.liftRun P (toRefY P k κ M) *ᵥ v) ω‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ ω, ‖v ω‖ ^ 2 := by
  have hle : Mᴴ * M ≤ ((‖M‖ ^ 2 : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun u => ?_⟩
    · show (((‖M‖ ^ 2 : ℝ) : ℂ) • 1 - Mᴴ * M)ᴴ = _
      simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
    · rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, LAppDerivLowAAux.star_dotProduct_self,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
        LAppDerivLowAAux.star_dotProduct_self, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      exact Complex.zero_le_real.mpr (sub_nonneg.mpr (sum_normSq_mulVec_le_norm_sq M u))
  have hle' : (toRefY P k κ M)ᴴ * toRefY P k κ M ≤
      ((‖M‖ ^ 2 : ℝ) : ℂ) • (1 : CMatrix ((TC.Dat k × LC.Ref k) × LowEnv P k κ)) := by
    rw [← toRefY_conjTranspose, ← toRefY_mul, Matrix.le_iff]
    have hsub : ((‖M‖ ^ 2 : ℝ) : ℂ) • (1 : CMatrix ((TC.Dat k × LC.Ref k) × LowEnv P k κ)) -
        toRefY P k κ (Mᴴ * M) =
        toRefY P k κ (((‖M‖ ^ 2 : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) - Mᴴ * M) := by
      rw [toRefY_sub, toRefY_smul, toRefY_one]
    rw [hsub]
    exact (Matrix.le_iff.mp hle).submatrix _
  rw [sum_normSq_mulVec_eq_re_dot, LC.liftRun_conjTranspose, ← LC.liftRun_mul]
  exact re_dot_liftRun_le_of_le_smul_one P hle' v

theorem BHtSet_orthogonal_pair {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S_sec : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ϕ : LC.Theta1 k κ)
    (π : Bool) {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) (H₁ H₂ : LC.PIdx k)
    {S₁ S₂ : Finset (Fin P.L)} (hS₁ : S₁ ⊆ slotSet P (!π)) (hS₂ : S₂ ⊆ slotSet P (!π))
    {t₁ t₂ : Fin P.L} (hne : t₁ ≠ t₂)
    {ins₁ ins₂ : Fin P.L → Option (CMatrix (LowOmega P k κ))}
    (h₁ : ∀ j : Fin P.L, max t₁ t₂ ≤ j → ins₁ j = none)
    (h₂ : ∀ j : Fin P.L, max t₁ t₂ ≤ j → ins₂ j = none)
    (hl₁ : LC.InsLocal P ins₁) (hl₂ : LC.InsLocal P ins₂)
    (ψ₁ ψ₂ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
    let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
    star (LC.lift P (BHtSet P k κ π θ lam D₀ E₀ H₁ S₁ t₁) *ᵥ LC.runWith P VA VB ins₁ ψ₁) ⬝ᵥ
      (LC.lift P (BHtSet P k κ π θ lam D₀ E₀ H₂ S₂ t₂) *ᵥ LC.runWith P VA VB ins₂ ψ₂) = 0 := by
  dsimp only
  have hA := LC.boxA1_iso S_sec hpA hηA ϕ
  have hB := LC.boxB1_iso S_sec hpB hηB hr ϕ
  have hstep : ∀ (G₁ G₂ : LC.PIdx k) (U₁ U₂ : Finset (Fin P.L))
      (_ : U₁ ⊆ slotSet P (!π)) (hU₂ : U₂ ⊆ slotSet P (!π)) {a b : Fin P.L}, a < b →
      ∀ (j₁ j₂ : Fin P.L → Option (CMatrix (LowOmega P k κ))),
      (∀ j : Fin P.L, b ≤ j → j₁ j = none) → (∀ j : Fin P.L, b ≤ j → j₂ j = none) →
      LC.InsLocal P j₂ → ∀ (φ₁ φ₂ : (Fin 2 × Fin D) × LC.Ref k → ℂ),
      star (LC.lift P (BHtSet P k κ π θ lam D₀ E₀ G₁ U₁ a) *ᵥ
          LC.runWith P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso j₁ φ₁) ⬝ᵥ
        (LC.lift P (BHtSet P k κ π θ lam D₀ E₀ G₂ U₂ b) *ᵥ
          LC.runWith P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso j₂ φ₂) = 0 := by
    intro G₁ G₂ U₁ U₂ _ hU₂ a b hab j₁ j₂ hj₁ hj₂ hloc₂ φ₁ φ₂
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      LC.lift_conjTranspose, ← LC.lift_mul]
    have hsupp : LC.SuppLE (b : ℕ)
        ((BHtSet P k κ π θ lam D₀ E₀ G₁ U₁ a)ᴴ * BHtSet P k κ π θ lam D₀ E₀ G₂ U₂ b) := by
      rw [LC.suppLE_iff]
      exact ((BHtSet_suppLE P π hθ hlam D₀ E₀ G₁ U₁ a).conjTranspose.mono
        (Nat.succ_le_succ hab.le)).mul (BHtSet_suppLE P π hθ hlam D₀ E₀ G₂ U₂ b).suppLT
    have hcent : LC.CenteredTest P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso b
        ((BHtSet P k κ π θ lam D₀ E₀ G₁ U₁ a)ᴴ * BHtSet P k κ π θ lam D₀ E₀ G₂ U₂ b) :=
      (BHtSet_centered P S_sec pA ηA pB ηB r ϕ π θ lam D₀ E₀ G₂ hU₂ b).mul_left
        ((BHtSet_suppLE P π hθ hlam D₀ E₀ G₁ U₁ a).conjTranspose.mono hab)
    exact LC.test_last P _ _ hA hB hsupp hcent hj₁ hj₂ hloc₂ φ₁ φ₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [max_eq_right hlt.le] at h₁ h₂
    exact hstep H₁ H₂ S₁ S₂ hS₁ hS₂ hlt ins₁ ins₂ h₁ h₂ hl₂ ψ₁ ψ₂
  · rw [max_eq_left hgt.le] at h₁ h₂
    have hswap : ∀ (a b : LowOmegaOut P k κ → ℂ), star a ⬝ᵥ b = star (star b ⬝ᵥ a) := fun a b => by
      simp [dotProduct, star_sum, star_mul, mul_comm]
    rw [hswap, hstep H₂ H₁ S₂ S₁ hS₂ hS₁ hgt ins₂ ins₁ h₂ h₁ hl₁ ψ₂ ψ₁, star_zero]

theorem sum_normSq_liftRun_eq_sum_normSq_lift_propagate {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    {VA : Matrix (Fin D × LA) (Fin D) ℂ} {VB : Matrix (Fin D × LB) (Fin D) ℂ}
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {τ : ℕ}
    {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hX : LC.SuppLT τ X)
    {x : LC.Omega P R LA LB → ℂ} (hx : LC.BlankFrom P τ x) :
    ∑ ω, ‖(LC.liftRun P X *ᵥ x) ω‖ ^ 2 =
      ∑ ω, ‖(LC.lift P X *ᵥ LC.propagate P VA VB τ x) ω‖ ^ 2 := by
  have hc := LC.suffix_cancel P VA VB hA hB (hX.conjTranspose.mul hX) x hx
  have h1 : star (LC.lift P X *ᵥ LC.propagate P VA VB τ x) ⬝ᵥ
      (LC.lift P X *ᵥ LC.propagate P VA VB τ x) =
      star (LC.liftRun P X *ᵥ x) ⬝ᵥ (LC.liftRun P X *ᵥ x) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      LC.lift_conjTranspose, LC.liftRun_conjTranspose, ← LC.lift_mul, ← LC.liftRun_mul]
    exact hc
  rw [LAppDerivLowAAux.star_dotProduct_self, LAppDerivLowAAux.star_dotProduct_self] at h1
  exact_mod_cast h1.symm

theorem sum_normSq_lift_toRefY_one_kron_BtEnv_le {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) {θ : ℝ} (hθ : 0 < θ) {D₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1)
    (v : LC.OmegaOut P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) → ℂ) :
    ∑ t ∈ slotSet P π, ∑ ω,
        ‖(LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ v) ω‖ ^ 2
      ≤ (1 + θ) / θ * ∑ ω, ‖v ω‖ ^ 2 := by
  have hterm : ∀ t : Fin P.L,
      ∑ ω, ‖(LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ v)
        ω‖ ^ 2 =
      (star v ⬝ᵥ (LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ
        (BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t))) *ᵥ v)).re := by
    intro t
    rw [sum_normSq_mulVec_eq_re_dot, LC.lift_conjTranspose, ← LC.lift_mul,
      ← toRefY_conjTranspose, ← toRefY_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, (BtEnv_posSemidef P π hθ.le D₀ t).isHermitian.eq,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  simp_rw [hterm, ← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec]
  have hsum_mat :
      ∑ t ∈ slotSet P π, LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ
        (BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t))) =
      LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ
        ∑ t ∈ slotSet P π, BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t)) := by
    have hl : ∀ (s : Finset (Fin P.L)) (f : Fin P.L → CMatrix ((TC.Dat k × LC.Ref k) × LowEnv P k κ)),
        ∑ t ∈ s, LC.lift P (f t) = LC.lift P (∑ t ∈ s, f t) := fun s f => by
      classical
      induction s using Finset.induction_on with
      | empty => ext ω ω'; simp [LC.lift_apply]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← LC.lift_add]
    rw [hl, ← toRefY_sum]
    congr 2; ext ⟨y₁, q₁⟩ ⟨y₂, q₂⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  rw [hsum_mat]
  refine re_dot_lift_le_of_le_smul_one P ?_ v
  rw [Matrix.le_iff]
  have hsub : (((1 + θ) / θ : ℝ) : ℂ) • (1 : CMatrix ((TC.Dat k × LC.Ref k) × LowEnv P k κ)) -
      toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ
        ∑ t ∈ slotSet P π, BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t) =
      toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ ((((1 + θ) / θ : ℝ) : ℂ) • 1 -
        ∑ t ∈ slotSet P π, BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t)) := by
    rw [← toRefY_one, ← toRefY_smul, ← toRefY_sub]
    congr 1; ext ⟨y₁, q₁⟩ ⟨y₂, q₂⟩
    by_cases hy : y₁ = y₂ <;> simp [hy, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [hsub]
  exact (Matrix.PosSemidef.one.kronecker (Matrix.le_iff.mp (sum_BtEnv_sq_le P π hθ hD))).submatrix _

theorem runFrom_comm_liftRun {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    {τ₀ : ℕ} {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hX : LC.SuppLT τ₀ X)
    (x : LC.Omega P R LA LB → ℂ) {τ : ℕ} (hτ : τ₀ ≤ τ) :
    LC.runFrom P (LC.slotOp P R VA VB) τ₀ (LC.liftRun P X *ᵥ x) τ =
      LC.liftRun P X *ᵥ LC.runFrom P (LC.slotOp P R VA VB) τ₀ x τ := by
  induction τ, hτ using Nat.le_induction with
  | base => rw [LC.runFrom_of_le P _ _ le_rfl, LC.runFrom_of_le P _ _ le_rfl]
  | succ t ht ih =>
    by_cases hlt : t < P.L
    · rw [LC.runFrom_succ P _ _ ht hlt, LC.runFrom_succ P _ _ ht hlt, ih]
      calc LC.midOp P R LA LB ⟨t, hlt⟩ *ᵥ (LC.slotOp P R VA VB ⟨t, hlt⟩ *ᵥ
              (LC.liftRun P X *ᵥ LC.runFrom P (LC.slotOp P R VA VB) τ₀ x t))
          = LC.midOp P R LA LB ⟨t, hlt⟩ *ᵥ ((LC.slotOp P R VA VB ⟨t, hlt⟩ * LC.liftRun P X) *ᵥ
              LC.runFrom P (LC.slotOp P R VA VB) τ₀ x t) := by
              congr 1; exact Matrix.mulVec_mulVec _ _ _
        _ = LC.midOp P R LA LB ⟨t, hlt⟩ *ᵥ ((LC.liftRun P X * LC.slotOp P R VA VB ⟨t, hlt⟩) *ᵥ
              LC.runFrom P (LC.slotOp P R VA VB) τ₀ x t) := by
              rw [← LC.liftRun_mul_slotOp P VA VB hX (j := ⟨t, hlt⟩) ht]
        _ = (LC.midOp P R LA LB ⟨t, hlt⟩ * LC.liftRun P X) *ᵥ
              (LC.slotOp P R VA VB ⟨t, hlt⟩ *ᵥ LC.runFrom P (LC.slotOp P R VA VB) τ₀ x t) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = LC.liftRun P X *ᵥ (LC.midOp P R LA LB ⟨t, hlt⟩ *ᵥ
              (LC.slotOp P R VA VB ⟨t, hlt⟩ *ᵥ LC.runFrom P (LC.slotOp P R VA VB) τ₀ x t)) := by
              rw [LC.midOp_mul_liftRun, ← Matrix.mulVec_mulVec]
    · rw [LC.runFrom_succ_of_le P _ _ (not_lt.mp hlt), LC.runFrom_succ_of_le P _ _ (not_lt.mp hlt),
        ih]

theorem propagate_comm_liftRun {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    {τ₀ : ℕ} {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hX : LC.SuppLT τ₀ X)
    (x : LC.Omega P R LA LB → ℂ) :
    LC.propagate P VA VB τ₀ (LC.liftRun P X *ᵥ x) =
      LC.lift P X *ᵥ LC.propagate P VA VB τ₀ x := by
  rw [LC.propagate_def, LC.propagate_def]
  by_cases hle : τ₀ ≤ P.L
  · rw [runFrom_comm_liftRun P VA VB hX x hle, Matrix.mulVec_mulVec,
      LC.postOp_mul_liftRun, ← Matrix.mulVec_mulVec]
  · have hge : P.L ≤ τ₀ := le_of_not_ge hle
    rw [LC.runFrom_of_le P _ _ hge, LC.runFrom_of_le P _ _ hge, Matrix.mulVec_mulVec,
      LC.postOp_mul_liftRun, ← Matrix.mulVec_mulVec]

theorem embedY_runHist_insAt {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (VA VB : Matrix (Fin D × LC.Lab1 k κ) (Fin D) ℂ) (y : TC.Dat k) (i : Fin P.L)
    (E : CMatrix (LowOmega P k κ))
    (E' : CMatrix (LC.Omega P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ)))
    (hE : ∀ x, embedY P k κ y (E *ᵥ x) = E' *ᵥ embedY P k κ y x)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) (τ : ℕ) :
    embedY P k κ y (LC.runHist P VA VB (LC.insAt P i E) ψ τ) =
      LC.runHist P VA VB (LC.insAt P i E')
        (fun p => if p.2.1 = y then ψ (p.1, p.2.2) else 0) τ := by
  induction τ with
  | zero =>
    simp only [LC.runHist_zero]
    ext ⟨⟨x, m⟩, ⟨y', r⟩, e⟩
    by_cases hy : y' = y <;> simp [embedY, LC.initVec, hy]
  | succ τ ih =>
    by_cases hτ : τ < P.L
    · rw [LC.runHist_succ P VA VB _ ψ hτ, LC.runHist_succ P VA VB _ _ hτ,
        embedY_midOp_mulVec, ← ih]
      congr 1
      by_cases hi : (⟨τ, hτ⟩ : Fin P.L) = i
      · subst hi
        rw [LC.insOps_of_eq_some P VA VB (LC.insAt_self P _ _),
          LC.insOps_of_eq_some P VA VB (LC.insAt_self P _ _), hE]
      · rw [LC.insOps_of_eq_none P VA VB (LC.insAt_of_ne P hi _),
          LC.insOps_of_eq_none P VA VB (LC.insAt_of_ne P hi _),
          embedY_slotOp_mulVec]
    · rw [LC.runHist_succ_of_le P VA VB _ ψ (not_lt.mp hτ),
        LC.runHist_succ_of_le P VA VB _ _ (not_lt.mp hτ), ih]

theorem embedY_runHist_insAt_slotDeriv {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S_sec : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool) (H : LC.PIdx k)
    (ϕ : LC.Theta1 k κ) (y : TC.Dat k) (i : Fin P.L)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) (τ : ℕ) :
    let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
    let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
    embedY P k κ y (LC.runHist P VA VB (LC.insAt P i
        (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H ϕ) (dVB1 S_sec pB ηB r π H ϕ) i)) ψ τ) =
      LC.runHist P VA VB (LC.insAt P i
        (LC.slotOp P (TC.Dat k × LC.Ref k) (dVA1 S_sec pA ηA π H ϕ)
          (dVB1 S_sec pB ηB r π H ϕ) i))
        (fun p => if p.2.1 = y then ψ (p.1, p.2.2) else 0) τ :=
  embedY_runHist_insAt P _ _ y i _ _ (fun x => embedY_slotOp_mulVec P _ _ i y x) ψ τ

theorem embedYOut_runWith_insAt {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (VA VB : Matrix (Fin D × LC.Lab1 k κ) (Fin D) ℂ) (y : TC.Dat k) (i : Fin P.L)
    (E : CMatrix (LowOmega P k κ))
    (E' : CMatrix (LC.Omega P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ)))
    (hE : ∀ x, embedY P k κ y (E *ᵥ x) = E' *ᵥ embedY P k κ y x)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    embedYOut P k κ y (LC.runWith P VA VB (LC.insAt P i E) ψ) =
      LC.runWith P VA VB (LC.insAt P i E')
        (fun p => if p.2.1 = y then ψ (p.1, p.2.2) else 0) := by
  rw [LC.runWith_def, LC.runWith_def, embedYOut_postOp_mulVec,
    embedY_runHist_insAt P VA VB y i E E' hE ψ P.L]

theorem embedY_propagate {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (VA VB : Matrix (Fin D × LC.Lab1 k κ) (Fin D) ℂ) (y : TC.Dat k) (τ : ℕ)
    (x : LowOmega P k κ → ℂ) :
    embedYOut P k κ y (LC.propagate P VA VB τ x) =
      LC.propagate P VA VB τ (embedY P k κ y x) := by
  have hrf : ∀ t : ℕ, embedY P k κ y (LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) τ x t) =
      LC.runFrom P (LC.slotOp P (TC.Dat k × LC.Ref k) VA VB) τ (embedY P k κ y x) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      by_cases h : τ ≤ t ∧ t < P.L
      · rw [LC.runFrom_succ P _ _ h.1 h.2, LC.runFrom_succ P _ _ h.1 h.2,
          embedY_midOp_mulVec, embedY_slotOp_mulVec, ih]
      · by_cases hlt : t < τ
        · rw [LC.runFrom_succ_of_lt P _ _ hlt, LC.runFrom_succ_of_lt P _ _ hlt, ih]
        · have hge : P.L ≤ t := by omega
          rw [LC.runFrom_succ_of_le P _ _ hge, LC.runFrom_succ_of_le P _ _ hge, ih]
  rw [LC.propagate_def, LC.propagate_def, embedYOut_postOp_mulVec, hrf P.L]

theorem liftRun_op1_slotOut_embedY {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (s : Fin P.L) (A : CMatrix (TC.Dat k)) (y : TC.Dat k) (v : LowOmega P k κ → ℂ) :
    LC.liftRun P (toRefY P k κ ((refEnvYRegs P k κ).op1 (Oreg s) A)) *ᵥ embedY P k κ y v =
      embedY P k κ y (LC.liftRun P ((refEnvRegs P.L k κ).op1 (Oreg s) A) *ᵥ v) := by
  rw [refEnvYRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h)]
  exact liftRun_toRefY_one_kron_embedY P _ y v

theorem refEnv_op1_slotOut_eq_regOp {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (s : Fin P.L) (A : CMatrix (TC.Dat k)) :
    (refEnvRegs P.L k κ).op1 (Oreg s) A =
      LC.regOp (R := LC.Ref k) s ((TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).op A) := by
  ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
  rw [refEnvRegs, TC.Regs.refEnv_op1_slotOut, Matrix.kroneckerMap_apply, Matrix.one_apply,
    LC.regOp_apply]
  simp only [TC.Lens.op_apply]
  by_cases hr : r₁ = r₂
  · subst hr
    simp only [if_true, one_mul, true_and]
    simp only [TC.Lens.link]
    cases he₁ : e₁ s with
    | none => simp [he₁]
    | some l₁ =>
      cases he₂ : e₂ s with
      | none =>
        cases hget : (TC.HasData.outField (k := k)).get l₁ with
        | none => simp [he₁, he₂, hget]
        | some u => simp [he₁, he₂, hget]
      | some l₂ =>
        cases hget₁ : (TC.HasData.outField (k := k)).get l₁ with
        | none => simp [he₁, he₂, hget₁]
        | some u₁ =>
          cases hget₂ : (TC.HasData.outField (k := k)).get l₂ with
          | none => simp [he₁, he₂, hget₁, hget₂]
          | some u₂ =>
            have hset : (TC.slotOutLens s).set e₁ u₂ =
                Function.update e₁ s (some ((TC.HasData.outField (k := k)).set l₁ u₂)) := by
              simp [TC.slotOutLens, TC.Lens.pi, TC.Lens.option, he₁]
            have hget₁' : (TC.slotOutLens s).get e₁ = some u₁ := by
              simp [TC.slotOutLens, TC.Lens.pi, TC.Lens.option, he₁, hget₁]
            have hget₂' : (TC.slotOutLens s).get e₂ = some u₂ := by
              simp [TC.slotOutLens, TC.Lens.pi, TC.Lens.option, he₂, hget₂]
            rw [hget₁', hget₂']
            dsimp only
            rw [hset]
            have heq : (Function.update e₁ s (some ((TC.HasData.outField (k := k)).set l₁ u₂)) = e₂) ↔
                (Function.update e₁ s none = Function.update e₂ s none ∧
                  (TC.HasData.outField (k := k)).set l₁ u₂ = l₂) := by
              constructor
              · intro h
                refine ⟨?_, ?_⟩
                · funext j; by_cases hj : j = s
                  · subst hj; simp
                  · simpa [Function.update_of_ne hj] using congrFun h j
                · have := congrFun h s; simp [he₂] at this; exact this
              · rintro ⟨hu, hs⟩
                funext j; by_cases hj : j = s
                · subst hj; simp [he₂, hs]
                · simpa [Function.update_of_ne hj] using congrFun hu j
            by_cases h1 : Function.update e₁ s none = Function.update e₂ s none <;>
              by_cases h2 : (TC.HasData.outField (k := k)).set l₁ u₂ = l₂
            · rw [if_pos (heq.mpr ⟨h1, h2⟩)]; simp [hget₁, hget₂, h1, h2]
            · rw [if_neg (fun hh => h2 (heq.mp hh).2)]; simp [hget₁, hget₂, h1, h2]
            · rw [if_neg (fun hh => h1 (heq.mp hh).1)]; simp [h1]
            · rw [if_neg (fun hh => h1 (heq.mp hh).1)]; simp [h1]
  · simp [hr]

theorem liftRun_op1_slotOut_mul_runHist_insAt {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S_sec : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool) (H : LC.PIdx k)
    (ϕ : LC.Theta1 k κ) (s : Fin P.L) (hs : s ∈ slotSet P (!π))
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) {τ : ℕ} (hτ : (s : ℕ) < τ) :
    let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
    let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
    LC.liftRun P ((refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H)ᵀ) *ᵥ
        LC.runHist P VA VB (LC.insAt P s
          (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H ϕ) (dVB1 S_sec pB ηB r π H ϕ) s)) ψ τ =
      Complex.I • chiHist P S_sec pA ηA pB ηB r ϕ ψ s τ := by
  dsimp only
  induction τ, hτ using Nat.le_induction with
  | base =>
    rw [LC.runHist_succ P _ _ _ ψ s.isLt, LC.insOps_of_eq_some P _ _ (LC.insAt_self P s _),
      chiHist, LC.runHist_succ P _ _ _ ψ s.isLt, LC.insOps_of_eq_some P _ _ (LC.insAt_self P s _)]
    calc LC.liftRun P ((refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H)ᵀ) *ᵥ
            (LC.midOp P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) ⟨s.1, s.isLt⟩ *ᵥ
              (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H ϕ) (dVB1 S_sec pB ηB r π H ϕ) s *ᵥ
                LC.runHist P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso
                  (LC.insAt P s (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H ϕ)
                    (dVB1 S_sec pB ηB r π H ϕ) s)) ψ s.1))
        = LC.midOp P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) ⟨s.1, s.isLt⟩ *ᵥ
            ((LC.liftRun P ((refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H)ᵀ) *
              LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H ϕ) (dVB1 S_sec pB ηB r π H ϕ) s) *ᵥ
                LC.runHist P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso
                  (LC.insAt P s (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H ϕ)
                    (dVB1 S_sec pB ηB r π H ϕ) s)) ψ s.1) := by
            rw [Matrix.mulVec_mulVec, ← LC.midOp_mul_liftRun]
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Complex.I • (LC.midOp P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) ⟨s.1, s.isLt⟩ *ᵥ
            (chiIns P S_sec pA ηA pB ηB r ϕ s *ᵥ
              LC.runHist P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso
                (LC.insAt P s (chiIns P S_sec pA ηA pB ηB r ϕ s)) ψ s.1)) := by
            rw [pauli_slotOut_mul_slotDeriv P S_sec pA ηA pB ηB r π ϕ H hs,
              Matrix.smul_mulVec, Matrix.mulVec_smul]
            congr 3
            rw [LC.runHist_congr P _ _ ψ (ins' := fun _ => none) (fun j hj =>
                LC.insAt_of_ne P (fun heq => by subst heq; omega) _),
              LC.runHist_congr P _ _ ψ (ins' := fun _ => none) (fun j hj =>
                LC.insAt_of_ne P (fun heq => by subst heq; omega) _)]
  | succ t ht ih =>
    by_cases htl : t < P.L
    · have hne : (⟨t, htl⟩ : Fin P.L) ≠ s := fun heq => by
        have := congrArg Fin.val heq; simp at this; omega
      rw [LC.runHist_succ P _ _ _ ψ htl, LC.insOps_of_eq_none P _ _ (LC.insAt_of_ne P hne _),
        chiHist, LC.runHist_succ P _ _ _ ψ htl, LC.insOps_of_eq_none P _ _ (LC.insAt_of_ne P hne _)]
      calc LC.liftRun P ((refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H)ᵀ) *ᵥ
              (LC.midOp P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) ⟨t, htl⟩ *ᵥ
                (LC.slotOp P (LC.Ref k) (LC.boxA1 S_sec pA ηA ϕ).iso
                  (LC.boxB1 S_sec pB ηB r ϕ).iso ⟨t, htl⟩ *ᵥ
                  LC.runHist P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso
                    (LC.insAt P s (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H ϕ)
                      (dVB1 S_sec pB ηB r π H ϕ) s)) ψ t))
          = LC.midOp P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) ⟨t, htl⟩ *ᵥ
              ((LC.liftRun P ((refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H)ᵀ) *
                LC.slotOp P (LC.Ref k) (LC.boxA1 S_sec pA ηA ϕ).iso
                  (LC.boxB1 S_sec pB ηB r ϕ).iso ⟨t, htl⟩) *ᵥ
                  LC.runHist P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso
                    (LC.insAt P s (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H ϕ)
                      (dVB1 S_sec pB ηB r π H ϕ) s)) ψ t) := by
              rw [Matrix.mulVec_mulVec, ← LC.midOp_mul_liftRun]
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = LC.midOp P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) ⟨t, htl⟩ *ᵥ
              (LC.slotOp P (LC.Ref k) (LC.boxA1 S_sec pA ηA ϕ).iso
                (LC.boxB1 S_sec pB ηB r ϕ).iso ⟨t, htl⟩ *ᵥ
                (LC.liftRun P ((refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H)ᵀ) *ᵥ
                  LC.runHist P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso
                    (LC.insAt P s (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H ϕ)
                      (dVB1 S_sec pB ηB r π H ϕ) s)) ψ t)) := by
              rw [refEnv_op1_slotOut_eq_regOp, LC.liftRun_regOp_mul_slotOp P _ _ hne,
                ← Matrix.mulVec_mulVec, ← refEnv_op1_slotOut_eq_regOp]
        _ = _ := by rw [ih, Matrix.mulVec_smul, Matrix.mulVec_smul]; rfl
    · rw [LC.runHist_succ_of_le P _ _ _ ψ (not_lt.mp htl),
        chiHist, LC.runHist_succ_of_le P _ _ _ ψ (not_lt.mp htl), ih]
      rfl

theorem avgY_avAt_out {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (M : CMatrix (RefEnvYCfg P k κ)) :
    avgY P k κ ((refEnvYRegs P k κ).avAt .out M) = avgY P k κ M := by
  rw [avAt_out_eq_one_kron_avgY]
  ext q₁ q₂
  simp only [avgY, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    if_true, one_mul, Finset.sum_const, Finset.card_univ, TC.card_dat, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k (two_ne_zero : (2 : ℂ) ≠ 0)), one_mul]

theorem avgY_op1_slotOut_mul {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (s : Fin P.L) (A : CMatrix (TC.Dat k)) (M : CMatrix (RefEnvYCfg P k κ)) :
    avgY P k κ ((refEnvYRegs P k κ).op1 (Oreg s) A * M) =
      (refEnvRegs P.L k κ).op1 (Oreg s) A * avgY P k κ M := by
  ext q₁ q₂
  rw [refEnvYRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h)]
  simp only [avgY, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hsplit : ∀ y : TC.Dat k,
      ∑ p : RefEnvYCfg P k κ,
        (if y = p.1 then (1 : ℂ) else 0) * (refEnvRegs P.L k κ).op1 (Oreg s) A q₁ p.2 *
          M p (y, q₂) =
      ∑ q' : LC.Ref k × LowEnv P k κ,
        (refEnvRegs P.L k κ).op1 (Oreg s) A q₁ q' * M (y, q') (y, q₂) := by
    intro y
    rw [Fintype.sum_prod_type (f := fun p : TC.Dat k × (LC.Ref k × LowEnv P k κ) => _)]
    rw [Finset.sum_eq_single y]
    · simp only [if_true, one_mul]
    · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [hy'.symm]
    · intro hm; exact absurd (Finset.mem_univ y) hm
  change (2 ^ k : ℂ)⁻¹ * ∑ y : TC.Dat k,
      ∑ p : RefEnvYCfg P k κ,
        (if y = p.1 then (1 : ℂ) else 0) * (refEnvRegs P.L k κ).op1 (Oreg s) A q₁ p.2 *
          M p (y, q₂) = _
  simp_rw [hsplit]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q' _ => ?_
  exact Finset.sum_congr rfl fun y _ => by ring

theorem avgY_commute_op1_slotOut {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (s : Fin P.L) (A : CMatrix (TC.Dat k)) (M : CMatrix (RefEnvYCfg P k κ))
    (hcomm : Commute M ((refEnvYRegs P k κ).op1 (Oreg s) A)) :
    Commute (avgY P k κ M) ((refEnvRegs P.L k κ).op1 (Oreg s) A) := by
  change avgY P k κ M * (refEnvRegs P.L k κ).op1 (Oreg s) A =
    (refEnvRegs P.L k κ).op1 (Oreg s) A * avgY P k κ M
  rw [← avgY_op1_slotOut_mul, hcomm.symm.eq]
  ext q₁ q₂
  rw [refEnvYRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h)]
  simp only [avgY, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hsplit : ∀ y : TC.Dat k,
      ∑ p : RefEnvYCfg P k κ,
        M (y, q₁) p *
          ((if p.1 = y then (1 : ℂ) else 0) * (refEnvRegs P.L k κ).op1 (Oreg s) A p.2 q₂) =
      ∑ q' : LC.Ref k × LowEnv P k κ,
        M (y, q₁) (y, q') * (refEnvRegs P.L k κ).op1 (Oreg s) A q' q₂ := by
    intro y
    rw [Fintype.sum_prod_type (f := fun p : TC.Dat k × (LC.Ref k × LowEnv P k κ) => _)]
    rw [Finset.sum_eq_single y]
    · simp only [if_true, one_mul]
    · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [hy']
    · intro hm; exact absurd (Finset.mem_univ y) hm
  symm
  change (2 ^ k : ℂ)⁻¹ * ∑ y : TC.Dat k,
      ∑ p : RefEnvYCfg P k κ,
        M (y, q₁) p *
          ((if p.1 = y then (1 : ℂ) else 0) * (refEnvRegs P.L k κ).op1 (Oreg s) A p.2 q₂) = _
  simp_rw [hsplit]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q' _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem sum_normSq_BHtSet_split {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S_sec : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ϕ : LC.Theta1 k κ)
    (π : Bool) {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) {ι : Type*} (I : Fin P.L → Finset ι)
    (H : Fin P.L → ι → LC.PIdx k) (S : Fin P.L → ι → Finset (Fin P.L))
    (hS : ∀ t ∈ slotSet P π, ∀ p ∈ I t, S t p ⊆ slotSet P (!π))
    (ins : Fin P.L → ι → Fin P.L → Option (CMatrix (LowOmega P k κ)))
    (hins : ∀ t ∈ slotSet P π, ∀ p ∈ I t, ∀ j : Fin P.L, t ≤ j → ins t p j = none)
    (hloc : ∀ t ∈ slotSet P π, ∀ p ∈ I t, LC.InsLocal P (ins t p))
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
    let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
    ∑ ω, ‖(∑ t ∈ slotSet P π, ∑ p ∈ I t,
        LC.lift P (BHtSet P k κ π θ lam D₀ E₀ (H t p) (S t p) t) *ᵥ
          LC.runWith P VA VB (ins t p) ψ) ω‖ ^ 2 =
    ∑ t ∈ slotSet P π, ∑ ω, ‖(∑ p ∈ I t,
        LC.lift P (BHtSet P k κ π θ lam D₀ E₀ (H t p) (S t p) t) *ᵥ
          LC.runWith P VA VB (ins t p) ψ) ω‖ ^ 2 := by
  dsimp only
  refine sum_normSq_sum_of_orth (slotSet P π) _ fun t₁ ht₁ t₂ ht₂ hne => ?_
  rw [star_sum, sum_dotProduct]
  refine Finset.sum_eq_zero fun p₁ hp₁ => ?_
  rw [dotProduct_sum]
  refine Finset.sum_eq_zero fun p₂ hp₂ => ?_
  exact BHtSet_orthogonal_pair P S_sec hpA hηA hpB hηB hr ϕ π hθ hlam D₀ E₀
    (H t₁ p₁) (H t₂ p₂) (hS t₁ ht₁ p₁ hp₁) (hS t₂ ht₂ p₂ hp₂) hne
    (fun j hj => hins t₁ ht₁ p₁ hp₁ j ((le_max_left t₁ t₂).trans hj))
    (fun j hj => hins t₂ ht₂ p₂ hp₂ j ((le_max_right t₁ t₂).trans hj))
    (hloc t₁ ht₁ p₁ hp₁) (hloc t₂ ht₂ p₂ hp₂) ψ ψ

theorem sum_normSq_cancel_to_slot_succ {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S_sec : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ϕ : LC.Theta1 k κ)
    (π : Bool) {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) {ι : Type*} (I : Finset ι)
    (H : ι → LC.PIdx k) (S : ι → Finset (Fin P.L))
    (hS : ∀ p ∈ I, S p ⊆ slotSet P (!π)) {t : Fin P.L}
    (ins : ι → Fin P.L → Option (CMatrix (LowOmega P k κ)))
    (hins : ∀ p ∈ I, ∀ j : Fin P.L, t ≤ j → ins p j = none)
    (hloc : ∀ p ∈ I, LC.InsLocal P (ins p))
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
    let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
    ∑ ω, ‖(∑ p ∈ I, LC.lift P (BHtSet P k κ π θ lam D₀ E₀ (H p) (S p) t) *ᵥ
        LC.runWith P VA VB (ins p) ψ) ω‖ ^ 2 =
    ∑ ω, ‖(∑ p ∈ I, LC.liftRun P (BHtSet P k κ π θ lam D₀ E₀ (H p) (S p) t) *ᵥ
        (LC.slotOp P (LC.Ref k) VA VB t *ᵥ LC.runHist P VA VB (ins p) ψ (t : ℕ))) ω‖ ^ 2 := by
  dsimp only
  have hA := LC.boxA1_iso S_sec hpA hηA ϕ
  have hB := LC.boxB1_iso S_sec hpB hηB hr ϕ
  let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
  let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
  have hc :
      star (∑ p ∈ I, LC.lift P (BHtSet P k κ π θ lam D₀ E₀ (H p) (S p) t) *ᵥ
          LC.runWith P VA VB (ins p) ψ) ⬝ᵥ
        (∑ p ∈ I, LC.lift P (BHtSet P k κ π θ lam D₀ E₀ (H p) (S p) t) *ᵥ
          LC.runWith P VA VB (ins p) ψ) =
      star (∑ p ∈ I, LC.liftRun P (BHtSet P k κ π θ lam D₀ E₀ (H p) (S p) t) *ᵥ
          (LC.slotOp P (LC.Ref k) VA VB t *ᵥ LC.runHist P VA VB (ins p) ψ (t : ℕ))) ⬝ᵥ
        (∑ p ∈ I, LC.liftRun P (BHtSet P k κ π θ lam D₀ E₀ (H p) (S p) t) *ᵥ
          (LC.slotOp P (LC.Ref k) VA VB t *ᵥ LC.runHist P VA VB (ins p) ψ (t : ℕ))) := by
    rw [star_sum, star_sum, sum_dotProduct, sum_dotProduct]
    refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
    rw [dotProduct_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      LC.lift_conjTranspose, ← LC.lift_mul]
    have hsupp : LC.SuppLT ((t : ℕ) + 1)
        ((BHtSet P k κ π θ lam D₀ E₀ (H p₁) (S p₁) t)ᴴ *
          BHtSet P k κ π θ lam D₀ E₀ (H p₂) (S p₂) t) :=
      (BHtSet_suppLE P π hθ hlam D₀ E₀ (H p₁) (S p₁) t).conjTranspose.mul
        (BHtSet_suppLE P π hθ hlam D₀ E₀ (H p₂) (S p₂) t)
    rw [LC.cancel_backwards P VA VB hA hB hsupp
      (fun j hj => hins p₁ hp₁ j (Nat.le_of_succ_le hj))
      (fun j hj => hins p₂ hp₂ j (Nat.le_of_succ_le hj)) (hloc p₂ hp₂),
      LC.runHist_succ P VA VB _ ψ t.isLt, LC.runHist_succ P VA VB _ ψ t.isLt,
      LC.insOps_of_eq_none P VA VB (hins p₁ hp₁ t le_rfl),
      LC.insOps_of_eq_none P VA VB (hins p₂ hp₂ t le_rfl),
      inner_mulVec_conj, LC.conjTranspose_midOp_mul_liftRun_mul_midOp,
      LC.liftRun_mul, ← LC.liftRun_conjTranspose, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  rw [LAppDerivLowAAux.star_dotProduct_self, LAppDerivLowAAux.star_dotProduct_self] at hc
  exact_mod_cast hc

end LAppDerivLowAux



/-! ### Decomposition of `𝒟 B_H v_π` into the four relative-order pieces -/

section Decomp

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

variable (k κ) in
/-- **`𝒟 B_H v_π`** (`weights.tex` line 267, definitionally `TCInterfaces.LowTest2.Dv` when
`T.coeff H t ϕ = BHt … H.1 t`):
`∑_{H ≠ 0} B_H ∂_H v_π`. -/
def DvLow (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k))
    (S_sec : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (ϕ : LC.Theta1 k κ)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) : LowOmegaOut P k κ → ℂ :=
  ∑ H : {H : LC.PIdx k // H ≠ 0},
    LC.lift P (BH P k κ π θ lam D₀ E₀ H.1) *ᵥ
      LC.derivFinal P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso
        (dVA1 S_sec pA ηA π H.1 ϕ) (dVB1 S_sec pB ηB r π H.1 ϕ) ψ

variable (k κ) in
/-- Case **`i > t`** (`weights.tex` lines 267–278): `t < i`. -/
def DvAfter (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k))
    (S_sec : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (ϕ : LC.Theta1 k κ)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) : LowOmegaOut P k κ → ℂ :=
  ∑ H : {H : LC.PIdx k // H ≠ 0}, ∑ t ∈ slotSet P π,
    ∑ i ∈ (slotSet P (!π)).filter (t < ·),
      LC.lift P (BHt P k κ π θ lam D₀ E₀ H.1 t) *ᵥ
        LC.runWith P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso
          (LC.insAt P i (LC.slotOp P (LC.Ref k)
            (dVA1 S_sec pA ηA π H.1 ϕ) (dVB1 S_sec pB ηB r π H.1 ϕ) i)) ψ

variable (k κ) in
/-- Case **`s < i < t`** (`weights.tex` lines 282–283). -/
def DvBetween (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k))
    (S_sec : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (ϕ : LC.Theta1 k κ)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) : LowOmegaOut P k κ → ℂ :=
  ∑ H : {H : LC.PIdx k // H ≠ 0}, ∑ t ∈ slotSet P π,
    ∑ i ∈ (slotSet P (!π)).filter (· < t),
      LC.lift P (BHtSet P k κ π θ lam D₀ E₀ H.1 ((slotSet P (!π)).filter (· < i)) t) *ᵥ
        LC.runWith P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso
          (LC.insAt P i (LC.slotOp P (LC.Ref k)
            (dVA1 S_sec pA ηA π H.1 ϕ) (dVB1 S_sec pB ηB r π H.1 ϕ) i)) ψ

variable (k κ) in
/-- Case **`i < s < t`** (`weights.tex` lines 283–289). -/
def DvBefore (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k))
    (S_sec : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (ϕ : LC.Theta1 k κ)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) : LowOmegaOut P k κ → ℂ :=
  ∑ H : {H : LC.PIdx k // H ≠ 0}, ∑ t ∈ slotSet P π,
    ∑ i ∈ (slotSet P (!π)).filter (· < t),
      LC.lift P (BHtSet P k κ π θ lam D₀ E₀ H.1 ((slotSet P (!π)).filter (i < ·)) t) *ᵥ
        LC.runWith P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso
          (LC.insAt P i (LC.slotOp P (LC.Ref k)
            (dVA1 S_sec pA ηA π H.1 ϕ) (dVB1 S_sec pB ηB r π H.1 ϕ) i)) ψ

variable (k κ) in
/-- Case **`i = s < t`** (`weights.tex` lines 294–305). -/
def DvEqual (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k))
    (S_sec : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (ϕ : LC.Theta1 k κ)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) : LowOmegaOut P k κ → ℂ :=
  ∑ H : {H : LC.PIdx k // H ≠ 0}, ∑ t ∈ slotSet P π,
    ∑ i ∈ (slotSet P (!π)).filter (· < t),
      LC.lift P (BHtSet P k κ π θ lam D₀ E₀ H.1 {i} t) *ᵥ
        LC.runWith P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso
          (LC.insAt P i (LC.slotOp P (LC.Ref k)
            (dVA1 S_sec pA ηA π H.1 ϕ) (dVB1 S_sec pB ηB r π H.1 ϕ) i)) ψ

/-- Exact decomposition `𝒟 B_H v_π = DvAfter + DvBetween + DvBefore + DvEqual`. -/
theorem DvLow_eq_add (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k))
    (S_sec : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (ϕ : LC.Theta1 k κ)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    DvLow P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ =
      DvAfter P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ +
        DvBetween P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ +
        DvBefore P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ +
        DvEqual P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ := by
  let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
  let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
  have hterm : ∀ H : {H : LC.PIdx k // H ≠ 0},
      LC.lift P (BH P k κ π θ lam D₀ E₀ H.1) *ᵥ
        LC.derivFinal P VA VB (dVA1 S_sec pA ηA π H.1 ϕ) (dVB1 S_sec pB ηB r π H.1 ϕ) ψ =
      (∑ t ∈ slotSet P π, ∑ i ∈ (slotSet P (!π)).filter (t < ·),
          LC.lift P (BHt P k κ π θ lam D₀ E₀ H.1 t) *ᵥ
            LC.runWith P VA VB (LC.insAt P i
              (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H.1 ϕ)
                (dVB1 S_sec pB ηB r π H.1 ϕ) i)) ψ) +
      (∑ t ∈ slotSet P π, ∑ i ∈ (slotSet P (!π)).filter (· < t),
          LC.lift P (BHtSet P k κ π θ lam D₀ E₀ H.1 ((slotSet P (!π)).filter (· < i)) t) *ᵥ
            LC.runWith P VA VB (LC.insAt P i
              (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H.1 ϕ)
                (dVB1 S_sec pB ηB r π H.1 ϕ) i)) ψ) +
      (∑ t ∈ slotSet P π, ∑ i ∈ (slotSet P (!π)).filter (· < t),
          LC.lift P (BHtSet P k κ π θ lam D₀ E₀ H.1 ((slotSet P (!π)).filter (i < ·)) t) *ᵥ
            LC.runWith P VA VB (LC.insAt P i
              (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H.1 ϕ)
                (dVB1 S_sec pB ηB r π H.1 ϕ) i)) ψ) +
      (∑ t ∈ slotSet P π, ∑ i ∈ (slotSet P (!π)).filter (· < t),
          LC.lift P (BHtSet P k κ π θ lam D₀ E₀ H.1 {i} t) *ᵥ
            LC.runWith P VA VB (LC.insAt P i
              (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H.1 ϕ)
                (dVB1 S_sec pB ηB r π H.1 ϕ) i)) ψ) := by
    intro H
    have hBH : BH P k κ π θ lam D₀ E₀ H.1 = ∑ t ∈ slotSet P π, BHt P k κ π θ lam D₀ E₀ H.1 t := by
      rw [BH]
      exact (Finset.sum_subset (Finset.subset_univ _) fun t _ ht =>
        BHt_eq_zero_of_notMem P π θ lam D₀ E₀ H.1 ht).symm
    have hDF : LC.derivFinal P VA VB (dVA1 S_sec pA ηA π H.1 ϕ) (dVB1 S_sec pB ηB r π H.1 ϕ) ψ =
        ∑ i ∈ slotSet P (!π),
          LC.runWith P VA VB (LC.insAt P i
            (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H.1 ϕ)
              (dVB1 S_sec pB ηB r π H.1 ϕ) i)) ψ := by
      rw [LC.derivFinal_eq_sum_pattern P VA VB _ _ (b := !π) (fun j hj =>
        dSlot_eq_zero_of_notMem P S_sec pA ηA pB ηB r π H.1 ϕ (by simpa [mem_slotSet] using hj))]
      rfl
    have hlift_sum : ∀ (s : Finset (Fin P.L)) (f : Fin P.L → CMatrix (LC.Ref k × LowEnv P k κ)),
        LC.lift P (∑ t ∈ s, f t) = ∑ t ∈ s, LC.lift P (f t) := fun s f => by
      classical
      induction s using Finset.induction_on with
      | empty => ext ω ω'; simp [LC.lift_apply]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LC.lift_add, ih]
    rw [hBH, hlift_sum, Matrix.sum_mulVec, hDF]
    have ht_split : ∀ t ∈ slotSet P π,
        LC.lift P (BHt P k κ π θ lam D₀ E₀ H.1 t) *ᵥ
            (∑ i ∈ slotSet P (!π), LC.runWith P VA VB (LC.insAt P i
              (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H.1 ϕ)
                (dVB1 S_sec pB ηB r π H.1 ϕ) i)) ψ) =
        (∑ i ∈ (slotSet P (!π)).filter (t < ·),
          LC.lift P (BHt P k κ π θ lam D₀ E₀ H.1 t) *ᵥ
            LC.runWith P VA VB (LC.insAt P i
              (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H.1 ϕ)
                (dVB1 S_sec pB ηB r π H.1 ϕ) i)) ψ) +
        (∑ i ∈ (slotSet P (!π)).filter (· < t),
          LC.lift P (BHtSet P k κ π θ lam D₀ E₀ H.1 ((slotSet P (!π)).filter (· < i)) t) *ᵥ
            LC.runWith P VA VB (LC.insAt P i
              (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H.1 ϕ)
                (dVB1 S_sec pB ηB r π H.1 ϕ) i)) ψ) +
        (∑ i ∈ (slotSet P (!π)).filter (· < t),
          LC.lift P (BHtSet P k κ π θ lam D₀ E₀ H.1 ((slotSet P (!π)).filter (i < ·)) t) *ᵥ
            LC.runWith P VA VB (LC.insAt P i
              (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H.1 ϕ)
                (dVB1 S_sec pB ηB r π H.1 ϕ) i)) ψ) +
        (∑ i ∈ (slotSet P (!π)).filter (· < t),
          LC.lift P (BHtSet P k κ π θ lam D₀ E₀ H.1 {i} t) *ᵥ
            LC.runWith P VA VB (LC.insAt P i
              (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H.1 ϕ)
                (dVB1 S_sec pB ηB r π H.1 ϕ) i)) ψ) := by
      intro t ht
      rw [Matrix.mulVec_sum, ← Finset.sum_filter_add_sum_filter_not (slotSet P (!π)) (t < ·)]
      have hle_eq_lt : (slotSet P (!π)).filter (fun i => ¬ t < i) =
          (slotSet P (!π)).filter (· < t) := by
        ext i; simp only [Finset.mem_filter, not_lt]
        constructor
        · rintro ⟨hi, hle⟩
          refine ⟨hi, lt_of_le_of_ne hle fun heq => ?_⟩
          subst heq
          exact ne_of_mem_slotSet_ne (by cases π <;> decide) ht hi rfl
        · rintro ⟨hi, hlt⟩; exact ⟨hi, hlt.le⟩
      rw [hle_eq_lt]
      have hsplit_i : ∀ i ∈ (slotSet P (!π)).filter (· < t),
          BHt P k κ π θ lam D₀ E₀ H.1 t =
            BHtSet P k κ π θ lam D₀ E₀ H.1 ((slotSet P (!π)).filter (· < i)) t +
            BHtSet P k κ π θ lam D₀ E₀ H.1 ((slotSet P (!π)).filter (i < ·)) t +
            BHtSet P k κ π θ lam D₀ E₀ H.1 {i} t := by
        intro i hi
        have hmem_i : i ∈ slotSet P (!π) := (Finset.mem_filter.mp hi).1
        have hpart : slotSet P (!π) =
            ((slotSet P (!π)).filter (· < i) ∪ (slotSet P (!π)).filter (i < ·)) ∪ {i} := by
          ext s
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · intro hs
            rcases lt_trichotomy s i with h | h | h
            · exact Or.inl (Or.inl ⟨hs, h⟩)
            · exact Or.inr h
            · exact Or.inl (Or.inr ⟨hs, h⟩)
          · rintro ((⟨hs, _⟩ | ⟨hs, _⟩) | rfl) <;> assumption
        have hd1 : Disjoint ((slotSet P (!π)).filter (· < i)) ((slotSet P (!π)).filter (i < ·)) :=
          Finset.disjoint_left.mpr fun s h1 h2 =>
            lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hd2 : Disjoint ((slotSet P (!π)).filter (· < i) ∪ (slotSet P (!π)).filter (i < ·)) {i} :=
          Finset.disjoint_right.mpr fun s hs => by
            rw [Finset.mem_singleton.mp hs]
            simp
        conv_lhs => rw [BHt, hpart]
        rw [BHtSet_union_of_disjoint P π θ lam D₀ E₀ H.1 hd2 t,
          BHtSet_union_of_disjoint P π θ lam D₀ E₀ H.1 hd1 t]
      have hsum_lt :
          ∑ i ∈ (slotSet P (!π)).filter (· < t),
            LC.lift P (BHt P k κ π θ lam D₀ E₀ H.1 t) *ᵥ
              LC.runWith P VA VB (LC.insAt P i
                (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H.1 ϕ)
                  (dVB1 S_sec pB ηB r π H.1 ϕ) i)) ψ =
          (∑ i ∈ (slotSet P (!π)).filter (· < t),
            LC.lift P (BHtSet P k κ π θ lam D₀ E₀ H.1 ((slotSet P (!π)).filter (· < i)) t) *ᵥ
              LC.runWith P VA VB (LC.insAt P i
                (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H.1 ϕ)
                  (dVB1 S_sec pB ηB r π H.1 ϕ) i)) ψ) +
          (∑ i ∈ (slotSet P (!π)).filter (· < t),
            LC.lift P (BHtSet P k κ π θ lam D₀ E₀ H.1 ((slotSet P (!π)).filter (i < ·)) t) *ᵥ
              LC.runWith P VA VB (LC.insAt P i
                (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H.1 ϕ)
                  (dVB1 S_sec pB ηB r π H.1 ϕ) i)) ψ) +
          (∑ i ∈ (slotSet P (!π)).filter (· < t),
            LC.lift P (BHtSet P k κ π θ lam D₀ E₀ H.1 {i} t) *ᵥ
              LC.runWith P VA VB (LC.insAt P i
                (LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H.1 ϕ)
                  (dVB1 S_sec pB ηB r π H.1 ϕ) i)) ψ) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hsplit_i i hi, LC.lift_add, LC.lift_add, Matrix.add_mulVec, Matrix.add_mulVec]
      rw [hsum_lt]; abel
    rw [Finset.sum_congr rfl ht_split]
    simp only [Finset.sum_add_distrib]
  simp only [DvLow, DvAfter, DvBetween, DvBefore, DvEqual]
  rw [Finset.sum_congr rfl fun H _ => hterm H]
  simp only [Finset.sum_add_distrib]
  rfl

end Decomp

/-! ### The four case bounds (`[L25]`, `weights.tex` lines 267–305) -/

section CaseBounds

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **Plan `deriv_case_after`** (`i > t`, `weights.tex` lines 267–278):
`‖DvAfter‖² ≤ 4 ((1+λ)/λ)² ((1+θ)/θ) (|retSlots| · retProb / 4^k) ‖ψ‖²`. -/
theorem deriv_case_after (S_sec : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ϕ : LC.Theta1 k κ)
    (π : Bool) {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam)
    {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    ∑ ω, ‖DvAfter P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ ω‖ ^ 2 ≤
      4 * ((1 + lam) / lam) ^ 2 * ((1 + θ) / θ) *
        (((slotSet P (!π)).card : ℝ) * retProb pA pB r π / 4 ^ k) *
        ∑ x, ‖ψ x‖ ^ 2 := by
  let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
  let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
  let dS (H : LC.PIdx k) (i : Fin P.L) :=
    LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H ϕ) (dVB1 S_sec pB ηB r π H ϕ) i
  let Bpref (H : LC.PIdx k) (i : Fin P.L) : CMatrix (LC.Ref k × LowEnv P k κ) :=
    ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => (t : ℕ) < (i : ℕ)),
      BHt P k κ π θ lam D₀ E₀ H t
  have hA := LC.boxA1_iso S_sec hpA hηA ϕ
  have hB := LC.boxB1_iso S_sec hpB hηB hr ϕ
  have hBpref_eq : ∀ H i, Bpref H i =
      ∑ t ∈ (slotSet P π).filter (· < i), BHt P k κ π θ lam D₀ E₀ H t := by
    intro H i
    refine (Finset.sum_subset (fun t ht => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.2) ?_).symm
    intro t ht hnot
    have ht' : t ∉ slotSet P π := fun hm =>
      hnot (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp ht).2⟩)
    exact BHt_eq_zero_of_notMem P π θ lam D₀ E₀ H ht'
  have hBpref_supp : ∀ H (i : Fin P.L), LC.SuppLT (i : ℕ) (Bpref H i) := fun H i =>
    LC.SuppLT.sum _ fun t ht =>
      (BHt_suppLE P π hθ.le hlam.le D₀ E₀ H t).mono (by
        have := (Finset.mem_filter.mp ht).2; omega)
  have hlift_sum : ∀ (s : Finset (Fin P.L)) (f : Fin P.L → CMatrix (LC.Ref k × LowEnv P k κ)),
      LC.lift P (∑ t ∈ s, f t) = ∑ t ∈ s, LC.lift P (f t) := fun s f => by
    classical
    induction s using Finset.induction_on with
    | empty => ext ω ω'; simp [LC.lift_apply]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LC.lift_add, ih]
  have hregroup : DvAfter P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ =
      ∑ i ∈ slotSet P (!π), ∑ H : {H : LC.PIdx k // H ≠ 0},
        LC.lift P (Bpref H.1 i) *ᵥ LC.runWith P VA VB (LC.insAt P i (dS H.1 i)) ψ := by
    simp only [DvAfter]
    calc ∑ H : {H : LC.PIdx k // H ≠ 0}, ∑ t ∈ slotSet P π,
            ∑ i ∈ (slotSet P (!π)).filter (t < ·),
              LC.lift P (BHt P k κ π θ lam D₀ E₀ H.1 t) *ᵥ
                LC.runWith P VA VB (LC.insAt P i (dS H.1 i)) ψ
        = ∑ H : {H : LC.PIdx k // H ≠ 0}, ∑ i ∈ slotSet P (!π),
            ∑ t ∈ (slotSet P π).filter (· < i),
              LC.lift P (BHt P k κ π θ lam D₀ E₀ H.1 t) *ᵥ
                LC.runWith P VA VB (LC.insAt P i (dS H.1 i)) ψ := by
            refine Finset.sum_congr rfl fun H _ => ?_
            simp_rw [Finset.sum_filter]
            exact Finset.sum_comm
      _ = ∑ i ∈ slotSet P (!π), ∑ H : {H : LC.PIdx k // H ≠ 0},
            LC.lift P (Bpref H.1 i) *ᵥ LC.runWith P VA VB (LC.insAt P i (dS H.1 i)) ψ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun H _ => ?_
            rw [hBpref_eq, hlift_sum, Matrix.sum_mulVec]
  rw [hregroup]
  -- Orthogonality over `i`
  have horth_i : ∑ ω, ‖(∑ i ∈ slotSet P (!π), ∑ H : {H : LC.PIdx k // H ≠ 0},
        LC.lift P (Bpref H.1 i) *ᵥ LC.runWith P VA VB (LC.insAt P i (dS H.1 i)) ψ) ω‖ ^ 2 =
      ∑ i ∈ slotSet P (!π), ∑ ω, ‖(∑ H : {H : LC.PIdx k // H ≠ 0},
        LC.lift P (Bpref H.1 i) *ᵥ LC.runWith P VA VB (LC.insAt P i (dS H.1 i)) ψ) ω‖ ^ 2 := by
    refine LAppDerivLowAux.sum_normSq_sum_of_orth _ _ fun i₁ _ i₂ _ hne => ?_
    rw [star_sum, sum_dotProduct]
    refine Finset.sum_eq_zero fun H₁ _ => ?_
    rw [dotProduct_sum]
    refine Finset.sum_eq_zero fun H₂ _ => ?_
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      LC.lift_conjTranspose, ← LC.lift_mul]
    have hX : LC.SuppLT (max (i₁ : ℕ) (i₂ : ℕ)) ((Bpref H₁.1 i₁)ᴴ * Bpref H₂.1 i₂) :=
      ((hBpref_supp H₁.1 i₁).conjTranspose.mono (le_max_left _ _)).mul
        ((hBpref_supp H₂.1 i₂).mono (le_max_right _ _))
    exact LC.orthogonal_last P VA VB hA hB hne
      (slotDeriv_centered P S_sec pA ηA pB ηB r π H₁.2 ϕ i₁)
      (slotDeriv_centered P S_sec pA ηA pB ηB r π H₂.2 ϕ i₂) hX
      (LC.insAt_self P i₁ _) (fun j hj => LC.insAt_of_ne P (ne_of_gt hj) _)
      (LC.insLocal_insAt P (LC.keepsBlank_slotOp P _ _ i₁))
      (LC.insAt_self P i₂ _) (fun j hj => LC.insAt_of_ne P (ne_of_gt hj) _)
      (LC.insLocal_insAt P (LC.keepsBlank_slotOp P _ _ i₂)) ψ ψ
  rw [horth_i]
  -- For each `i`, cancel to `i + 1` and use `slotDeriv_gram` for orthogonality over `H`
  have hfixed_i : ∀ i ∈ slotSet P (!π),
      ∑ ω, ‖(∑ H : {H : LC.PIdx k // H ≠ 0},
        LC.lift P (Bpref H.1 i) *ᵥ LC.runWith P VA VB (LC.insAt P i (dS H.1 i)) ψ) ω‖ ^ 2 ≤
      4 * ((1 + lam) / lam) ^ 2 * ((1 + θ) / θ) * (retProb pA pB r π / 4 ^ k) *
        ∑ x, ‖ψ x‖ ^ 2 := by
    intro i _
    have hinner_eq : ∀ H₁ H₂ : {H : LC.PIdx k // H ≠ 0},
        star (LC.lift P (Bpref H₁.1 i) *ᵥ LC.runWith P VA VB (LC.insAt P i (dS H₁.1 i)) ψ) ⬝ᵥ
          (LC.lift P (Bpref H₂.1 i) *ᵥ LC.runWith P VA VB (LC.insAt P i (dS H₂.1 i)) ψ) =
        star (LC.liftRun P (Bpref H₁.1 i) *ᵥ LC.history P VA VB ψ (i : ℕ)) ⬝ᵥ
          (((dS H₁.1 i)ᴴ * dS H₂.1 i) *ᵥ
            (LC.liftRun P (Bpref H₂.1 i) *ᵥ LC.history P VA VB ψ (i : ℕ))) := by
      intro H₁ H₂
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        LC.lift_conjTranspose, ← LC.lift_mul]
      have hsupp : LC.SuppLT ((i : ℕ) + 1) ((Bpref H₁.1 i)ᴴ * Bpref H₂.1 i) :=
        ((hBpref_supp H₁.1 i).conjTranspose.mul (hBpref_supp H₂.1 i)).mono (Nat.le_succ _)
      rw [LC.cancel_backwards P VA VB hA hB hsupp
        (fun j hj => LC.insAt_of_ne P (fun heq => by subst heq; omega) _)
        (fun j hj => LC.insAt_of_ne P (fun heq => by subst heq; omega) _)
        (LC.insLocal_insAt P (LC.keepsBlank_slotOp P _ _ i)),
        LC.runHist_succ P VA VB _ ψ i.isLt, LC.runHist_succ P VA VB _ ψ i.isLt,
        LC.insOps_of_eq_some P VA VB (LC.insAt_self P i _),
        LC.insOps_of_eq_some P VA VB (LC.insAt_self P i _),
        LAppDerivLowAux.inner_mulVec_conj, LC.conjTranspose_midOp_mul_liftRun_mul_midOp,
        LC.runHist_congr P VA VB ψ (ins' := fun _ => none) (fun j hj =>
          LC.insAt_of_ne P (fun heq => by subst heq; omega) _),
        LC.runHist_congr P VA VB ψ (ins' := fun _ => none) (fun j hj =>
          LC.insAt_of_ne P (fun heq => by subst heq; omega) _)]
      change star (dS H₁.1 i *ᵥ LC.history P VA VB ψ i.1) ⬝ᵥ
          (LC.liftRun P ((Bpref H₁.1 i)ᴴ * Bpref H₂.1 i) *ᵥ
            (dS H₂.1 i *ᵥ LC.history P VA VB ψ i.1)) = _
      rw [LC.liftRun_mul, ← LC.liftRun_conjTranspose, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
        Matrix.mulVec_mulVec, LC.liftRun_mul_slotOp P _ _ (hBpref_supp H₁.1 i) le_rfl]
      have h2 : LC.liftRun P (Bpref H₂.1 i) *ᵥ (dS H₂.1 i *ᵥ LC.history P VA VB ψ i.1) =
          dS H₂.1 i *ᵥ (LC.liftRun P (Bpref H₂.1 i) *ᵥ LC.history P VA VB ψ i.1) := by
        dsimp only [dS]
        rw [Matrix.mulVec_mulVec, LC.liftRun_mul_slotOp P _ _ (hBpref_supp H₂.1 i) le_rfl,
          ← Matrix.mulVec_mulVec]
      rw [h2, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec]
    have horth_H :
        ∑ ω, ‖(∑ H : {H : LC.PIdx k // H ≠ 0},
          LC.lift P (Bpref H.1 i) *ᵥ LC.runWith P VA VB (LC.insAt P i (dS H.1 i)) ψ) ω‖ ^ 2 =
        ∑ H : {H : LC.PIdx k // H ≠ 0},
          ∑ ω, ‖(dS H.1 i *ᵥ (LC.liftRun P (Bpref H.1 i) *ᵥ LC.history P VA VB ψ (i : ℕ))) ω‖ ^ 2 := by
      have hc :
          star (∑ H : {H : LC.PIdx k // H ≠ 0},
              LC.lift P (Bpref H.1 i) *ᵥ LC.runWith P VA VB (LC.insAt P i (dS H.1 i)) ψ) ⬝ᵥ
            (∑ H : {H : LC.PIdx k // H ≠ 0},
              LC.lift P (Bpref H.1 i) *ᵥ LC.runWith P VA VB (LC.insAt P i (dS H.1 i)) ψ) =
          ∑ H : {H : LC.PIdx k // H ≠ 0},
            star (dS H.1 i *ᵥ (LC.liftRun P (Bpref H.1 i) *ᵥ LC.history P VA VB ψ (i : ℕ))) ⬝ᵥ
              (dS H.1 i *ᵥ (LC.liftRun P (Bpref H.1 i) *ᵥ LC.history P VA VB ψ (i : ℕ))) := by
        rw [star_sum, sum_dotProduct]
        refine Finset.sum_congr rfl fun H₁ _ => ?_
        rw [dotProduct_sum, Finset.sum_eq_single H₁]
        · rw [hinner_eq H₁ H₁]
          symm
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        · intro H₂ _ hne
          rw [hinner_eq H₁ H₂, slotDeriv_gram P S_sec hpA hηA hpB hηB hr π ϕ H₁.1 H₂.1 i,
            if_neg (fun h => hne (Subtype.ext h.2.symm)), Matrix.zero_mulVec, dotProduct_zero]
        · intro hm; exact absurd (Finset.mem_univ H₁) hm
      simp_rw [LAppDerivLowAAux.star_dotProduct_self] at hc
      rw [← Complex.ofReal_sum] at hc
      exact_mod_cast hc
    rw [horth_H]
    calc ∑ H : {H : LC.PIdx k // H ≠ 0},
            ∑ ω, ‖(dS H.1 i *ᵥ (LC.liftRun P (Bpref H.1 i) *ᵥ LC.history P VA VB ψ (i : ℕ))) ω‖ ^ 2
        ≤ ∑ H : {H : LC.PIdx k // H ≠ 0},
            retProb pA pB r π *
              ∑ ω, ‖(LC.liftRun P (Bpref H.1 i) *ᵥ LC.history P VA VB ψ (i : ℕ)) ω‖ ^ 2 :=
          Finset.sum_le_sum fun H _ =>
            slotDeriv_normSq_le P S_sec hpA hηA hpB hηB hr π ϕ H.1 i _
      _ ≤ ∑ _H : {H : LC.PIdx k // H ≠ 0},
            retProb pA pB r π *
              (((1 + θ) / θ * (2 * (1 + lam) / lam) ^ 2 * ∑ x, ‖ψ x‖ ^ 2) / (4 ^ k : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun H _ =>
            mul_le_mul_of_nonneg_left ?_ (retProb_nonneg hpA.1 hpB.1 hr.1 π)
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < (4 ^ k : ℝ) ^ 2), mul_comm]
          exact norm_test_prefix P S_sec hpA hηA hpB hηB hr ϕ π hθ hlam hD hE H.2 ψ (i : ℕ)
      _ = (Fintype.card {H : LC.PIdx k // H ≠ 0} : ℝ) *
            (retProb pA pB r π *
              (((1 + θ) / θ * (2 * (1 + lam) / lam) ^ 2 * ∑ x, ‖ψ x‖ ^ 2) / (4 ^ k : ℝ) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (4 ^ k : ℝ) *
            (retProb pA pB r π *
              (((1 + θ) / θ * (2 * (1 + lam) / lam) ^ 2 * ∑ x, ‖ψ x‖ ^ 2) / (4 ^ k : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (LAppDerivLowAux.card_pidx_ne_zero_le k) (by
            have := retProb_nonneg hpA.1 hpB.1 hr.1 π
            have : 0 ≤ ∑ x, ‖ψ x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            positivity)
      _ = 4 * ((1 + lam) / lam) ^ 2 * ((1 + θ) / θ) * (retProb pA pB r π / 4 ^ k) *
            ∑ x, ‖ψ x‖ ^ 2 := by
          have h4 : (4 ^ k : ℝ) ≠ 0 := by positivity
          field_simp [h4]
          ring
  calc ∑ i ∈ slotSet P (!π), ∑ ω, ‖(∑ H : {H : LC.PIdx k // H ≠ 0},
          LC.lift P (Bpref H.1 i) *ᵥ LC.runWith P VA VB (LC.insAt P i (dS H.1 i)) ψ) ω‖ ^ 2
      ≤ ∑ _i ∈ slotSet P (!π),
          (4 * ((1 + lam) / lam) ^ 2 * ((1 + θ) / θ) * (retProb pA pB r π / 4 ^ k) *
            ∑ x, ‖ψ x‖ ^ 2) := Finset.sum_le_sum hfixed_i
    _ = 4 * ((1 + lam) / lam) ^ 2 * ((1 + θ) / θ) *
          (((slotSet P (!π)).card : ℝ) * retProb pA pB r π / 4 ^ k) *
          ∑ x, ‖ψ x‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Plan `deriv_case_between`** (`s < i < t`, `weights.tex` lines 282–283):
`‖DvBetween‖² ≤ 4 ((1+λ)/λ)² ((1+θ)/θ) (|retSlots| · retProb / 4^k) ‖ψ‖²`. -/
theorem deriv_case_between (S_sec : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ϕ : LC.Theta1 k κ)
    (π : Bool) {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam)
    {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    ∑ ω, ‖DvBetween P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ ω‖ ^ 2 ≤
      4 * ((1 + lam) / lam) ^ 2 * ((1 + θ) / θ) *
        (((slotSet P (!π)).card : ℝ) * retProb pA pB r π / 4 ^ k) *
        ∑ x, ‖ψ x‖ ^ 2 := by
  let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
  let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
  let dS (H : LC.PIdx k) (i : Fin P.L) :=
    LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H ϕ) (dVB1 S_sec pB ηB r π H ϕ) i
  let dS' (H : LC.PIdx k) (i : Fin P.L) :=
    LC.slotOp P (TC.Dat k × LC.Ref k) (dVA1 S_sec pA ηA π H ϕ) (dVB1 S_sec pB ηB r π H ϕ) i
  have hA := LC.boxA1_iso S_sec hpA hηA ϕ
  have hB := LC.boxB1_iso S_sec hpB hηB hr ϕ
  let ψy (y : TC.Dat k) : (Fin 2 × Fin D) × (TC.Dat k × LC.Ref k) → ℂ :=
    fun p => if p.2.1 = y then ψ (p.1, p.2.2) else 0
  let z (y : TC.Dat k) (τ : ℕ) :
      LC.Omega P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) → ℂ :=
    ∑ H : {H : LC.PIdx k // H ≠ 0},
      ∑ i ∈ (slotSet P (!π)).filter (fun i : Fin P.L => (i : ℕ) < τ),
        LC.liftRun P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H.1 (i : ℕ))) *ᵥ
          embedY P k κ y (LC.runHist P VA VB (LC.insAt P i (dS H.1 i)) ψ τ)
  have hswap : DvBetween P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ =
      ∑ t ∈ slotSet P π,
        ∑ p ∈ (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ (slotSet P (!π)).filter (· < t),
          LC.lift P (BHtSet P k κ π θ lam D₀ E₀ p.1.1 ((slotSet P (!π)).filter (· < p.2)) t) *ᵥ
            LC.runWith P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ := by
    simp only [DvBetween]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    symm
    exact Finset.sum_product (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0})
      ((slotSet P (!π)).filter (· < t))
      (fun p => LC.lift P (BHtSet P k κ π θ lam D₀ E₀ p.1.1 ((slotSet P (!π)).filter (· < p.2)) t) *ᵥ
        LC.runWith P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ)
  have hsp := LAppDerivLowAux.sum_normSq_BHtSet_split P S_sec hpA hηA hpB hηB hr ϕ π hθ.le hlam.le
    D₀ E₀ (fun t => (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ (slotSet P (!π)).filter (· < t))
    (fun _ p => p.1.1) (fun _ p => (slotSet P (!π)).filter (· < p.2))
    (fun _ _ _ _ => Finset.filter_subset _ _)
    (fun _ p => LC.insAt P p.2 (dS p.1.1 p.2))
    (fun _ _ p hp j hj => LC.insAt_of_ne P (fun heq => by
      subst heq; exact not_lt.mpr hj (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2) _)
    (fun _ _ p _ => LC.insLocal_insAt P (LC.keepsBlank_slotOp P _ _ p.2)) ψ
  rw [hswap, show (∑ ω, ‖(∑ t ∈ slotSet P π,
        ∑ p ∈ (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ (slotSet P (!π)).filter (· < t),
          LC.lift P (BHtSet P k κ π θ lam D₀ E₀ p.1.1 ((slotSet P (!π)).filter (· < p.2)) t) *ᵥ
            LC.runWith P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ) ω‖ ^ 2) = _ from hsp]
  -- For each `t`, cancel to `t + 1` and apply `normSq_sum_liftRun_BHtSet_eq_auxY`
  have hstep_t : ∀ t ∈ slotSet P π,
      (4 ^ k : ℝ) ^ 2 *
        ∑ ω, ‖(∑ p ∈ (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ
            (slotSet P (!π)).filter (· < t),
          LC.lift P (BHtSet P k κ π θ lam D₀ E₀ p.1.1 ((slotSet P (!π)).filter (· < p.2)) t) *ᵥ
            LC.runWith P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ) ω‖ ^ 2 ≤
      (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
        ∑ ω, ‖(LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
          (LC.postOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) *ᵥ z y P.L)) ω‖ ^ 2 := by
    intro t ht
    have hcanc := LAppDerivLowAux.sum_normSq_cancel_to_slot_succ P S_sec hpA hηA hpB hηB hr ϕ π
      hθ.le hlam.le D₀ E₀
      ((Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ (slotSet P (!π)).filter (· < t))
      (fun p => p.1.1) (fun p => (slotSet P (!π)).filter (· < p.2))
      (fun _ _ => Finset.filter_subset _ _)
      (fun p => LC.insAt P p.2 (dS p.1.1 p.2))
      (fun p hp j hj => LC.insAt_of_ne P (fun heq => by
        subst heq; exact not_lt.mpr hj (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2) _)
      (fun p _ => LC.insLocal_insAt P (LC.keepsBlank_slotOp P _ _ p.2)) ψ
    dsimp only at hcanc
    rw [hcanc]
    have haux := normSq_sum_liftRun_BHtSet_eq_auxY P
      ((Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ (slotSet P (!π)).filter (· < t))
      S_sec pA ηA pB ηB r ϕ π hθ.le hlam.le D₀ E₀
      (fun p => p.1.1) (fun p => (slotSet P (!π)).filter (· < p.2)) ht
      (fun p hp s hs => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hs).1,
          lt_trans (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2⟩)
      (fun p => LC.runHist P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ (t : ℕ))
      (fun p _ => LC.runHist_blankFrom P VA VB (LC.insLocal_insAt P
        (LC.keepsBlank_slotOp P (dVA1 S_sec pA ηA π p.1.1 ϕ) (dVB1 S_sec pB ηB r π p.1.1 ϕ) p.2))
        ψ (t : ℕ) t le_rfl)
    dsimp only at haux
    rw [haux]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
    -- Identify the inner vector with `z y (t + 1)` via `midOp t` isometry
    have hzt :
        LC.midOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) t *ᵥ
          (∑ p ∈ (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ (slotSet P (!π)).filter (· < t),
            LC.liftRun P (toRefY P k κ (LHAux P k κ π lam E₀ p.1.1 ((slotSet P (!π)).filter (· < p.2)))) *ᵥ
              embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB t *ᵥ
                LC.runHist P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ (t : ℕ))) =
        z y ((t : ℕ) + 1) := by
      have hfilt : (slotSet P (!π)).filter (fun i : Fin P.L => (i : ℕ) < (t : ℕ) + 1) =
          (slotSet P (!π)).filter (· < t) := by
        ext i; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hi, hlt⟩
          refine ⟨hi, lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun heq => ?_⟩
          subst heq
          exact ne_of_mem_slotSet_ne (by cases π <;> decide) ht hi rfl
        · rintro ⟨hi, hlt⟩; exact ⟨hi, Nat.lt_succ_of_lt hlt⟩
      simp only [z, hfilt]
      rw [Matrix.mulVec_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun i hi => ?_
      have hit : i ≠ t := ne_of_lt (Finset.mem_filter.mp hi).2
      rw [Matrix.mulVec_mulVec, LC.midOp_mul_liftRun, ← Matrix.mulVec_mulVec,
        ← embedY_midOp_mulVec,
        ← LC.insOps_of_eq_none P VA VB (LC.insAt_of_ne P hit.symm (dS H.1 i)),
        ← LC.runHist_succ P VA VB _ ψ t.isLt]
      rfl
    have hnorm_mid :
        ∑ ω, ‖(LC.liftRun P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
          ∑ p ∈ (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ (slotSet P (!π)).filter (· < t),
            LC.liftRun P (toRefY P k κ (LHAux P k κ π lam E₀ p.1.1 ((slotSet P (!π)).filter (· < p.2)))) *ᵥ
              embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB t *ᵥ
                LC.runHist P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ (t : ℕ))) ω‖ ^ 2 =
        ∑ ω, ‖(LC.liftRun P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
          z y ((t : ℕ) + 1)) ω‖ ^ 2 := by
      rw [← hzt, Matrix.mulVec_mulVec, ← LC.midOp_mul_liftRun, ← Matrix.mulVec_mulVec,
        LAppDerivLowAAux.sum_normSq_mulVec_of_isometry _ (LC.midOp_isometry P t)]
    rw [hnorm_mid]
    let w (j : Fin P.L) : LC.Omega P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) → ℂ :=
      if j ∈ slotSet P (!π) then
        ∑ H : {H : LC.PIdx k // H ≠ 0},
          LC.liftRun P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H.1 (j : ℕ))) *ᵥ
            embedY P k κ y (dS H.1 j *ᵥ LC.history P VA VB ψ (j : ℕ))
      else 0
    refine LC.prefix_ineq P VA VB hA hB (toRefY_one_kron_BtEnv_suppLE P π hθ.le D₀ t)
      (z y) w ?_ ?_ ?_ t.isLt
    · intro j _
      have hfilt_eq : (slotSet P (!π)).filter (fun i : Fin P.L => (i : ℕ) < (j : ℕ) + 1) =
          if j ∈ slotSet P (!π) then insert j ((slotSet P (!π)).filter (fun i : Fin P.L => (i : ℕ) < (j : ℕ)))
          else (slotSet P (!π)).filter (fun i : Fin P.L => (i : ℕ) < (j : ℕ)) := by
        ext i; by_cases hj : j ∈ slotSet P (!π)
        · simp only [if_pos hj, Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
          constructor
          · rintro ⟨hi, hlt⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
            · exact Or.inr ⟨hi, h⟩
            · exact Or.inl h
          · rintro (heq | ⟨hi, hlt⟩)
            · have hij : i = j := Fin.ext heq; rw [hij]; exact ⟨hj, Nat.lt_succ_self _⟩
            · exact ⟨hi, Nat.lt_succ_of_lt hlt⟩
        · simp only [if_neg hj, Finset.mem_filter]
          constructor
          · rintro ⟨hi, hlt⟩
            refine ⟨hi, lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun heq => hj ?_⟩
            have : i = j := Fin.ext heq; subst this; exact hi
          · rintro ⟨hi, hlt⟩; exact ⟨hi, Nat.lt_succ_of_lt hlt⟩
      have hlt_part :
          ∑ H : {H : LC.PIdx k // H ≠ 0},
            ∑ i ∈ (slotSet P (!π)).filter (fun i : Fin P.L => (i : ℕ) < (j : ℕ)),
              LC.liftRun P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H.1 (i : ℕ))) *ᵥ
                embedY P k κ y (LC.runHist P VA VB (LC.insAt P i (dS H.1 i)) ψ ((j : ℕ) + 1)) =
          LC.midOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) j *ᵥ
            (LC.slotOp P (TC.Dat k × LC.Ref k) VA VB j *ᵥ z y (j : ℕ)) := by
        simp only [z, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun i hi => ?_
        have hlt : (i : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hi).2
        have hij : j ≠ i := fun heq => by subst heq; omega
        rw [LC.runHist_succ P VA VB _ ψ j.isLt, LC.insOps_of_eq_none P VA VB (LC.insAt_of_ne P hij _),
          embedY_midOp_mulVec, embedY_slotOp_mulVec,
          Matrix.mulVec_mulVec, ← LC.midOp_mul_liftRun, ← Matrix.mulVec_mulVec]
        congr 1
        rw [Matrix.mulVec_mulVec,
          LC.liftRun_mul_slotOp P VA VB (toRefY_LHAuxLt_suppLT P π hlam.le E₀ H.1 (i : ℕ)) hlt.le,
          ← Matrix.mulVec_mulVec]
      by_cases hj : j ∈ slotSet P (!π)
      · simp only [z, hfilt_eq, if_pos hj, w]
        have hnotmem : j ∉ (slotSet P (!π)).filter (fun i : Fin P.L => (i : ℕ) < (j : ℕ)) := by simp
        simp_rw [Finset.sum_insert hnotmem, Finset.sum_add_distrib]
        rw [hlt_part, Matrix.mulVec_add, add_comm]
        congr 1
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun H _ => ?_
        rw [LC.runHist_succ P VA VB _ ψ j.isLt, LC.insOps_of_eq_some P VA VB (LC.insAt_self P j _),
          LC.runHist_congr P VA VB ψ (ins' := fun _ => none) (fun l hl =>
            LC.insAt_of_ne P (fun heq => by subst heq; omega) _),
          LC.runHist_none, embedY_midOp_mulVec,
          Matrix.mulVec_mulVec, ← LC.midOp_mul_liftRun, ← Matrix.mulVec_mulVec]
      · simp only [z, hfilt_eq, if_neg hj, w, add_zero]
        exact hlt_part
    · intro j _
      simp only [w]
      split_ifs with hj
      · rw [Matrix.mulVec_sum]
        refine Finset.sum_eq_zero fun H _ => ?_
        rw [Matrix.mulVec_mulVec,
          LC.slotOp_conjTranspose_mul_liftRun P VA VB
            (toRefY_LHAuxLt_suppLT P π hlam.le E₀ H.1 (j : ℕ)) le_rfl,
          ← Matrix.mulVec_mulVec, embedY_slotOp_mulVec,
          show (LC.slotOp P (TC.Dat k × LC.Ref k) VA VB j)ᴴ *ᵥ (dS' H.1 j *ᵥ embedY P k κ y (LC.history P VA VB ψ (j : ℕ))) = 0 by
            rw [Matrix.mulVec_mulVec, slotDeriv_centered P S_sec pA ηA pB ηB r π H.2 ϕ j,
              Matrix.zero_mulVec],
          Matrix.mulVec_zero]
      · simp
    · intro j _
      simp only [z, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun i hi => ?_
      have hlt : (i : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hi).2
      rw [Matrix.mulVec_mulVec,
        ← LC.liftRun_mul_blankProj P (toRefY_LHAuxLt_suppLT P π hlam.le E₀ H.1 (i : ℕ)) hlt.le,
        ← Matrix.mulVec_mulVec]
      congr 1
      exact embedY_blankFrom P y (LC.runHist_blankFrom P VA VB (LC.insLocal_insAt P
        (LC.keepsBlank_slotOp P (dVA1 S_sec pA ηA π H.1 ϕ) (dVB1 S_sec pB ηB r π H.1 ϕ) i))
        ψ (j : ℕ)) j le_rfl
  -- Sum over `t ∈ slotSet P π` and use `sum_BtEnv_sq_le`
  have hsum_z : ∀ y : TC.Dat k,
      ∑ ω, ‖(LC.postOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) *ᵥ z y P.L) ω‖ ^ 2 ≤
      4 * ((1 + lam) / lam) ^ 2 * ((slotSet P (!π)).card : ℝ) * retProb pA pB r π * 4 ^ k *
        ∑ x, ‖ψ x‖ ^ 2 := by
    intro y
    have hpost_z : LC.postOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) *ᵥ z y P.L =
        ∑ i ∈ slotSet P (!π), ∑ H : {H : LC.PIdx k // H ≠ 0},
          LC.lift P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H.1 (i : ℕ))) *ᵥ
            LC.runWith P VA VB (LC.insAt P i (dS' H.1 i)) (ψy y) := by
      have hfilt : (slotSet P (!π)).filter (fun i : Fin P.L => (i : ℕ) < P.L) = slotSet P (!π) :=
        Finset.filter_eq_self.mpr fun i _ => i.isLt
      simp only [z, hfilt, Matrix.mulVec_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun H _ => ?_
      rw [Matrix.mulVec_mulVec, LC.postOp_mul_liftRun, ← Matrix.mulVec_mulVec,
        ← embedYOut_postOp_mulVec, ← LC.runWith_def,
        LAppDerivLowAux.embedYOut_runWith_insAt P VA VB y i (dS H.1 i) (dS' H.1 i)
          (fun x => embedY_slotOp_mulVec P _ _ i y x) ψ]
    rw [hpost_z]
    -- Orthogonality over `i`
    rw [LAppDerivLowAux.sum_normSq_sum_of_orth _ _ fun i₁ _ i₂ _ hne => by
      rw [star_sum, sum_dotProduct]; refine Finset.sum_eq_zero fun H₁ _ => ?_
      rw [dotProduct_sum]; refine Finset.sum_eq_zero fun H₂ _ => ?_
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        LC.lift_conjTranspose, ← LC.lift_mul]
      have hX : LC.SuppLT (max (i₁ : ℕ) (i₂ : ℕ))
          ((toRefY P k κ (LHAuxLt P k κ π lam E₀ H₁.1 (i₁ : ℕ)))ᴴ *
            toRefY P k κ (LHAuxLt P k κ π lam E₀ H₂.1 (i₂ : ℕ))) :=
        ((toRefY_LHAuxLt_suppLT P π hlam.le E₀ H₁.1 (i₁ : ℕ)).conjTranspose.mono (le_max_left _ _)).mul
          ((toRefY_LHAuxLt_suppLT P π hlam.le E₀ H₂.1 (i₂ : ℕ)).mono (le_max_right _ _))
      exact LC.orthogonal_last P VA VB hA hB hne
        (slotDeriv_centered P S_sec pA ηA pB ηB r π H₁.2 ϕ i₁)
        (slotDeriv_centered P S_sec pA ηA pB ηB r π H₂.2 ϕ i₂) hX
        (LC.insAt_self P i₁ _) (fun j hj => LC.insAt_of_ne P (ne_of_gt hj) _)
        (LC.insLocal_insAt P (LC.keepsBlank_slotOp P _ _ i₁))
        (LC.insAt_self P i₂ _) (fun j hj => LC.insAt_of_ne P (ne_of_gt hj) _)
        (LC.insLocal_insAt P (LC.keepsBlank_slotOp P _ _ i₂)) (ψy y) (ψy y)]
    have hfi : ∀ i ∈ slotSet P (!π),
        ∑ ω, ‖(∑ H : {H : LC.PIdx k // H ≠ 0},
          LC.lift P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H.1 (i : ℕ))) *ᵥ
            LC.runWith P VA VB (LC.insAt P i (dS' H.1 i)) (ψy y)) ω‖ ^ 2 ≤
        4 * ((1 + lam) / lam) ^ 2 * retProb pA pB r π * 4 ^ k * ∑ x, ‖ψ x‖ ^ 2 := by
      intro i _
      have hinner : ∀ H₁ H₂ : {H : LC.PIdx k // H ≠ 0},
          star (LC.lift P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H₁.1 (i : ℕ))) *ᵥ
              LC.runWith P VA VB (LC.insAt P i (dS' H₁.1 i)) (ψy y)) ⬝ᵥ
            (LC.lift P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H₂.1 (i : ℕ))) *ᵥ
              LC.runWith P VA VB (LC.insAt P i (dS' H₂.1 i)) (ψy y)) =
          star (LC.liftRun P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H₁.1 (i : ℕ))) *ᵥ
              LC.history P VA VB (ψy y) (i : ℕ)) ⬝ᵥ
            (((dS' H₁.1 i)ᴴ * dS' H₂.1 i) *ᵥ
              (LC.liftRun P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H₂.1 (i : ℕ))) *ᵥ
                LC.history P VA VB (ψy y) (i : ℕ))) := by
        intro H₁ H₂
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          LC.lift_conjTranspose, ← LC.lift_mul]
        have hsupp : LC.SuppLT ((i : ℕ) + 1)
            ((toRefY P k κ (LHAuxLt P k κ π lam E₀ H₁.1 (i : ℕ)))ᴴ *
              toRefY P k κ (LHAuxLt P k κ π lam E₀ H₂.1 (i : ℕ))) :=
          ((toRefY_LHAuxLt_suppLT P π hlam.le E₀ H₁.1 (i : ℕ)).conjTranspose.mul
            (toRefY_LHAuxLt_suppLT P π hlam.le E₀ H₂.1 (i : ℕ))).mono (Nat.le_succ _)
        rw [LC.cancel_backwards P VA VB hA hB hsupp
          (fun j hj => LC.insAt_of_ne P (fun heq => by subst heq; omega) _)
          (fun j hj => LC.insAt_of_ne P (fun heq => by subst heq; omega) _)
          (LC.insLocal_insAt P (LC.keepsBlank_slotOp P _ _ i)),
          LC.runHist_succ P VA VB _ _ i.isLt, LC.runHist_succ P VA VB _ _ i.isLt,
          LC.insOps_of_eq_some P VA VB (LC.insAt_self P i _),
          LC.insOps_of_eq_some P VA VB (LC.insAt_self P i _),
          LAppDerivLowAux.inner_mulVec_conj, LC.conjTranspose_midOp_mul_liftRun_mul_midOp,
          LC.runHist_congr P VA VB _ (ins' := fun _ => none) (fun j hj =>
            LC.insAt_of_ne P (fun heq => by subst heq; omega) _),
          LC.runHist_congr P VA VB _ (ins' := fun _ => none) (fun j hj =>
            LC.insAt_of_ne P (fun heq => by subst heq; omega) _),
          LC.liftRun_mul, ← LC.liftRun_conjTranspose,
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
        dsimp only [dS']
        rw [Matrix.mulVec_mulVec,
          LC.liftRun_mul_slotOp P _ _ (toRefY_LHAuxLt_suppLT P π hlam.le E₀ H₁.1 (i : ℕ)) le_rfl]
        have h2 : LC.liftRun P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H₂.1 (i : ℕ))) *ᵥ
              (LC.slotOp P (TC.Dat k × LC.Ref k) (dVA1 S_sec pA ηA π H₂.1 ϕ)
                (dVB1 S_sec pB ηB r π H₂.1 ϕ) i *ᵥ LC.history P VA VB (ψy y) i.1) =
            LC.slotOp P (TC.Dat k × LC.Ref k) (dVA1 S_sec pA ηA π H₂.1 ϕ)
              (dVB1 S_sec pB ηB r π H₂.1 ϕ) i *ᵥ
              (LC.liftRun P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H₂.1 (i : ℕ))) *ᵥ
                LC.history P VA VB (ψy y) i.1) := by
          rw [Matrix.mulVec_mulVec,
            LC.liftRun_mul_slotOp P _ _ (toRefY_LHAuxLt_suppLT P π hlam.le E₀ H₂.1 (i : ℕ)) le_rfl,
            ← Matrix.mulVec_mulVec]
        simp_rw [LC.runHist_none]
        rw [h2, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec]
      have horth_H :
          ∑ ω, ‖(∑ H : {H : LC.PIdx k // H ≠ 0},
            LC.lift P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H.1 (i : ℕ))) *ᵥ
              LC.runWith P VA VB (LC.insAt P i (dS' H.1 i)) (ψy y)) ω‖ ^ 2 =
          ∑ H : {H : LC.PIdx k // H ≠ 0},
            ∑ ω, ‖(dS' H.1 i *ᵥ (LC.liftRun P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H.1 (i : ℕ))) *ᵥ
              LC.history P VA VB (ψy y) (i : ℕ))) ω‖ ^ 2 := by
        have hc :
            star (∑ H : {H : LC.PIdx k // H ≠ 0},
                LC.lift P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H.1 (i : ℕ))) *ᵥ
                  LC.runWith P VA VB (LC.insAt P i (dS' H.1 i)) (ψy y)) ⬝ᵥ
              (∑ H : {H : LC.PIdx k // H ≠ 0},
                LC.lift P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H.1 (i : ℕ))) *ᵥ
                  LC.runWith P VA VB (LC.insAt P i (dS' H.1 i)) (ψy y)) =
            ∑ H : {H : LC.PIdx k // H ≠ 0},
              star (dS' H.1 i *ᵥ (LC.liftRun P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H.1 (i : ℕ))) *ᵥ
                LC.history P VA VB (ψy y) (i : ℕ))) ⬝ᵥ
                (dS' H.1 i *ᵥ (LC.liftRun P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H.1 (i : ℕ))) *ᵥ
                  LC.history P VA VB (ψy y) (i : ℕ))) := by
          rw [star_sum, sum_dotProduct]
          refine Finset.sum_congr rfl fun H₁ _ => ?_
          rw [dotProduct_sum, Finset.sum_eq_single H₁]
          · rw [hinner H₁ H₁]
            symm
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          · intro H₂ _ hne
            rw [hinner H₁ H₂, slotDeriv_gram P S_sec hpA hηA hpB hηB hr π ϕ H₁.1 H₂.1 i,
              if_neg (fun h => hne (Subtype.ext h.2.symm)), Matrix.zero_mulVec, dotProduct_zero]
          · intro hm; exact absurd (Finset.mem_univ H₁) hm
        simp_rw [LAppDerivLowAAux.star_dotProduct_self] at hc
        rw [← Complex.ofReal_sum] at hc
        exact_mod_cast hc
      rw [horth_H]
      have hψy_norm : ∑ ω, ‖LC.history P VA VB (ψy y) (i : ℕ) ω‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
        rw [← embedY_history P VA VB y ψ (i : ℕ), sum_normSq_embedY]
        have hk := LC.history_inner P VA VB hA hB ψ ψ (i : ℕ)
        rw [LAppDerivLowAAux.star_dotProduct_self, LAppDerivLowAAux.star_dotProduct_self] at hk
        exact_mod_cast hk
      calc ∑ H : {H : LC.PIdx k // H ≠ 0},
              ∑ ω, ‖(dS' H.1 i *ᵥ (LC.liftRun P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H.1 (i : ℕ))) *ᵥ
                LC.history P VA VB (ψy y) (i : ℕ))) ω‖ ^ 2
          ≤ ∑ H : {H : LC.PIdx k // H ≠ 0},
              retProb pA pB r π * ((2 * (1 + lam) / lam) ^ 2 * ∑ x, ‖ψ x‖ ^ 2) := by
            refine Finset.sum_le_sum fun H _ => ?_
            refine (slotDeriv_normSq_le P S_sec hpA hηA hpB hηB hr π ϕ H.1 i _).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (retProb_nonneg hpA.1 hpB.1 hr.1 π)
            refine (LAppDerivLowAux.sum_normSq_liftRun_toRefY_le P _ _).trans ?_
            rw [hψy_norm]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (LH_norm_le_lt P π hlam hE H.1 (i : ℕ)) 2)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = (Fintype.card {H : LC.PIdx k // H ≠ 0} : ℝ) *
              (retProb pA pB r π * ((2 * (1 + lam) / lam) ^ 2 * ∑ x, ‖ψ x‖ ^ 2)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (4 ^ k : ℝ) * (retProb pA pB r π * ((2 * (1 + lam) / lam) ^ 2 * ∑ x, ‖ψ x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_right (LAppDerivLowAux.card_pidx_ne_zero_le k) (by
              have := retProb_nonneg hpA.1 hpB.1 hr.1 π
              have : 0 ≤ ∑ x, ‖ψ x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
              positivity)
        _ = 4 * ((1 + lam) / lam) ^ 2 * retProb pA pB r π * 4 ^ k * ∑ x, ‖ψ x‖ ^ 2 := by ring
    calc ∑ i ∈ slotSet P (!π), ∑ ω, ‖(∑ H : {H : LC.PIdx k // H ≠ 0},
            LC.lift P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H.1 (i : ℕ))) *ᵥ
              LC.runWith P VA VB (LC.insAt P i (dS' H.1 i)) (ψy y)) ω‖ ^ 2
        ≤ ∑ _i ∈ slotSet P (!π),
            (4 * ((1 + lam) / lam) ^ 2 * retProb pA pB r π * 4 ^ k * ∑ x, ‖ψ x‖ ^ 2) :=
          Finset.sum_le_sum hfi
      _ = 4 * ((1 + lam) / lam) ^ 2 * ((slotSet P (!π)).card : ℝ) * retProb pA pB r π * 4 ^ k *
            ∑ x, ‖ψ x‖ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hmul : (4 ^ k : ℝ) ^ 2 *
        ∑ t ∈ slotSet P π, ∑ ω,
          ‖(∑ p ∈ (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ
              (slotSet P (!π)).filter (· < t),
            LC.lift P (BHtSet P k κ π θ lam D₀ E₀ p.1.1 ((slotSet P (!π)).filter (· < p.2)) t) *ᵥ
              LC.runWith P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ) ω‖ ^ 2 ≤
      (1 + θ) / θ *
        (4 * ((1 + lam) / lam) ^ 2 * ((slotSet P (!π)).card : ℝ) * retProb pA pB r π * 4 ^ k *
          ∑ x, ‖ψ x‖ ^ 2) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ t ∈ slotSet P π, (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
            ∑ ω, ‖(LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
              (LC.postOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) *ᵥ z y P.L)) ω‖ ^ 2 :=
          Finset.sum_le_sum hstep_t
      _ = (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k, ∑ t ∈ slotSet P π,
            ∑ ω, ‖(LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
              (LC.postOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) *ᵥ z y P.L)) ω‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
            (1 + θ) / θ *
              (4 * ((1 + lam) / lam) ^ 2 * ((slotSet P (!π)).card : ℝ) * retProb pA pB r π * 4 ^ k *
                ∑ x, ‖ψ x‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
          exact (LAppDerivLowAux.sum_normSq_lift_toRefY_one_kron_BtEnv_le P π hθ hD _).trans
            (mul_le_mul_of_nonneg_left (hsum_z y) (by positivity))
      _ = (1 + θ) / θ *
            (4 * ((1 + lam) / lam) ^ 2 * ((slotSet P (!π)).card : ℝ) * retProb pA pB r π * 4 ^ k *
              ∑ x, ‖ψ x‖ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, TC.card_dat, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat, ← mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero k (two_ne_zero : (2 : ℝ) ≠ 0)), one_mul]
  have h4pos : (0 : ℝ) < (4 ^ k : ℝ) ^ 2 := by positivity
  calc _ = ((4 ^ k : ℝ) ^ 2 * ∑ t ∈ slotSet P π, ∑ ω,
            ‖(∑ p ∈ (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ
                (slotSet P (!π)).filter (· < t),
              LC.lift P (BHtSet P k κ π θ lam D₀ E₀ p.1.1 ((slotSet P (!π)).filter (· < p.2)) t) *ᵥ
                LC.runWith P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ) ω‖ ^ 2) / (4 ^ k : ℝ) ^ 2 := by
          field_simp [h4pos.ne']; rfl
    _ ≤ ((1 + θ) / θ *
          (4 * ((1 + lam) / lam) ^ 2 * ((slotSet P (!π)).card : ℝ) * retProb pA pB r π * 4 ^ k *
            ∑ x, ‖ψ x‖ ^ 2)) / (4 ^ k : ℝ) ^ 2 := div_le_div_of_nonneg_right hmul h4pos.le
    _ = 4 * ((1 + lam) / lam) ^ 2 * ((1 + θ) / θ) *
          (((slotSet P (!π)).card : ℝ) * retProb pA pB r π / 4 ^ k) * ∑ x, ‖ψ x‖ ^ 2 := by
          have h4 : (4 ^ k : ℝ) ≠ 0 := by positivity
          field_simp [h4]

set_option maxHeartbeats 800000 in
/-- **Plan `deriv_case_before`** (`i < s < t`, `weights.tex` lines 283–289):
`‖DvBefore‖² ≤ (1+λ)⁴ ((1+θ)/θ) (|retSlots| · retProb / 4^k)² ‖ψ‖²`. -/
theorem deriv_case_before (S_sec : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ϕ : LC.Theta1 k κ)
    (π : Bool) {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam)
    {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    ∑ ω, ‖DvBefore P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ ω‖ ^ 2 ≤
      (1 + lam) ^ 4 * ((1 + θ) / θ) *
        (((slotSet P (!π)).card : ℝ) * retProb pA pB r π / 4 ^ k) ^ 2 *
        ∑ x, ‖ψ x‖ ^ 2 := by
  let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
  let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
  let dS (H : LC.PIdx k) (i : Fin P.L) :=
    LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H ϕ) (dVB1 S_sec pB ηB r π H ϕ) i
  let dS' (H : LC.PIdx k) (i : Fin P.L) :=
    LC.slotOp P (TC.Dat k × LC.Ref k) (dVA1 S_sec pA ηA π H ϕ) (dVB1 S_sec pB ηB r π H ϕ) i
  have hA := LC.boxA1_iso S_sec hpA hηA ϕ
  have hB := LC.boxB1_iso S_sec hpB hηB hr ϕ
  let ψy (y : TC.Dat k) : (Fin 2 × Fin D) × (TC.Dat k × LC.Ref k) → ℂ :=
    fun p => if p.2.1 = y then ψ (p.1, p.2.2) else 0
  let Wh (H : LC.PIdx k) (s : Fin P.L) : CMatrix (RefEnvYCfg P k κ) :=
    (refEnvYRegs P k κ).op1 (Oreg s) (LC.pauli H)ᵀ * WsAux P k κ π lam E₀ s
  let derivHistLt (H : LC.PIdx k) (s : Fin P.L) (τ : ℕ) : LowOmega P k κ → ℂ :=
    ∑ i ∈ (slotSet P (!π)).filter (· < s), LC.runHist P VA VB (LC.insAt P i (dS H i)) ψ τ
  let derivOutLt (H : LC.PIdx k) (s : Fin P.L) : LowOmegaOut P k κ → ℂ :=
    ∑ i ∈ (slotSet P (!π)).filter (· < s), LC.runWith P VA VB (LC.insAt P i (dS H i)) ψ
  let z (y : TC.Dat k) (τ : ℕ) :
      LC.Omega P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) → ℂ :=
    ∑ H : {H : LC.PIdx k // H ≠ 0},
      ∑ s ∈ (slotSet P (!π)).filter (fun s : Fin P.L => (s : ℕ) < τ),
        LC.liftRun P (toRefY P k κ (Wh H.1 s)) *ᵥ embedY P k κ y (derivHistLt H.1 s τ)
  have hswap : DvBefore P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ =
      ∑ t ∈ slotSet P π,
        ∑ p ∈ (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ (slotSet P (!π)).filter (· < t),
          LC.lift P (BHtSet P k κ π θ lam D₀ E₀ p.1.1 ((slotSet P (!π)).filter (p.2 < ·)) t) *ᵥ
            LC.runWith P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ := by
    simp only [DvBefore]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    symm
    exact Finset.sum_product (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0})
      ((slotSet P (!π)).filter (· < t))
      (fun p => LC.lift P (BHtSet P k κ π θ lam D₀ E₀ p.1.1 ((slotSet P (!π)).filter (p.2 < ·)) t) *ᵥ
        LC.runWith P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ)
  have hsp := LAppDerivLowAux.sum_normSq_BHtSet_split P S_sec hpA hηA hpB hηB hr ϕ π hθ.le hlam.le
    D₀ E₀ (fun t => (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ (slotSet P (!π)).filter (· < t))
    (fun _ p => p.1.1) (fun _ p => (slotSet P (!π)).filter (p.2 < ·))
    (fun _ _ _ _ => Finset.filter_subset _ _)
    (fun _ p => LC.insAt P p.2 (dS p.1.1 p.2))
    (fun _ _ p hp j hj => LC.insAt_of_ne P (fun heq => by
      subst heq; exact not_lt.mpr hj (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2) _)
    (fun _ _ p _ => LC.insLocal_insAt P (LC.keepsBlank_slotOp P _ _ p.2)) ψ
  rw [hswap, show (∑ ω, ‖(∑ t ∈ slotSet P π,
        ∑ p ∈ (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ (slotSet P (!π)).filter (· < t),
          LC.lift P (BHtSet P k κ π θ lam D₀ E₀ p.1.1 ((slotSet P (!π)).filter (p.2 < ·)) t) *ᵥ
            LC.runWith P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ) ω‖ ^ 2) = _ from hsp]
  -- For each `t`, cancel to `t + 1`, replace `O_t → Y`, swap `(i, s)`, apply `LC.prefix_ineq`
  have hstep_t : ∀ t ∈ slotSet P π,
      (4 ^ k : ℝ) ^ 2 *
        ∑ ω, ‖(∑ p ∈ (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ
            (slotSet P (!π)).filter (· < t),
          LC.lift P (BHtSet P k κ π θ lam D₀ E₀ p.1.1 ((slotSet P (!π)).filter (p.2 < ·)) t) *ᵥ
            LC.runWith P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ) ω‖ ^ 2 ≤
      (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
        ∑ ω, ‖(LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
          (LC.postOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) *ᵥ z y P.L)) ω‖ ^ 2 := by
    intro t ht
    have hcanc := LAppDerivLowAux.sum_normSq_cancel_to_slot_succ P S_sec hpA hηA hpB hηB hr ϕ π
      hθ.le hlam.le D₀ E₀
      ((Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ (slotSet P (!π)).filter (· < t))
      (fun p => p.1.1) (fun p => (slotSet P (!π)).filter (p.2 < ·))
      (fun _ _ => Finset.filter_subset _ _)
      (fun p => LC.insAt P p.2 (dS p.1.1 p.2))
      (fun p hp j hj => LC.insAt_of_ne P (fun heq => by
        subst heq; exact not_lt.mpr hj (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2) _)
      (fun p _ => LC.insLocal_insAt P (LC.keepsBlank_slotOp P _ _ p.2)) ψ
    dsimp only at hcanc
    rw [hcanc]
    have hbt_eq : ∀ p : {H : LC.PIdx k // H ≠ 0} × Fin P.L,
        BHtSet P k κ π θ lam D₀ E₀ p.1.1 ((slotSet P (!π)).filter (p.2 < ·)) t =
          BHtSet P k κ π θ lam D₀ E₀ p.1.1 ((slotSet P (!π)).filter (fun s => p.2 < s ∧ s < t)) t := by
      intro p
      simp only [BHtSet, if_pos ht]
      congr 2; ext s; simp only [Finset.mem_filter]; tauto
    simp_rw [hbt_eq]
    have haux := normSq_sum_liftRun_BHtSet_eq_auxY P
      ((Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ (slotSet P (!π)).filter (· < t))
      S_sec pA ηA pB ηB r ϕ π hθ.le hlam.le D₀ E₀
      (fun p => p.1.1) (fun p => (slotSet P (!π)).filter (fun s => p.2 < s ∧ s < t)) ht
      (fun p _ s hs => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2.2⟩)
      (fun p => LC.runHist P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ (t : ℕ))
      (fun p _ => LC.runHist_blankFrom P VA VB (LC.insLocal_insAt P
        (LC.keepsBlank_slotOp P (dVA1 S_sec pA ηA π p.1.1 ϕ) (dVB1 S_sec pB ηB r π p.1.1 ϕ) p.2))
        ψ (t : ℕ) t le_rfl)
    dsimp only at haux
    rw [haux]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
    -- Swap `(i, s)` to get `z y (t + 1)` after `midOp t`
    have hW_supp : ∀ (H : LC.PIdx k) (s : Fin P.L),
        LC.SuppLT ((s : ℕ) + 1) (toRefY P k κ (Wh H s)) := fun H s => by
      rw [show Wh H s = LHAux P k κ π lam E₀ H {s} by simp [Wh, LHAux]]
      exact toRefY_LHAux_suppLT P π hlam.le E₀ H
        (fun s' hs' => by rw [Finset.mem_singleton.mp hs']; exact Nat.lt_succ_self _)
    have hzt :
        LC.midOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) t *ᵥ
          (∑ p ∈ (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ (slotSet P (!π)).filter (· < t),
            LC.liftRun P (toRefY P k κ (LHAux P k κ π lam E₀ p.1.1
              ((slotSet P (!π)).filter (fun s => p.2 < s ∧ s < t)))) *ᵥ
              embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB t *ᵥ
                LC.runHist P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ (t : ℕ))) =
        z y ((t : ℕ) + 1) := by
      have hfilt : (slotSet P (!π)).filter (fun s : Fin P.L => (s : ℕ) < (t : ℕ) + 1) =
          (slotSet P (!π)).filter (· < t) := by
        ext s; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hs, hlt⟩
          refine ⟨hs, lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun heq => ?_⟩
          subst heq
          exact ne_of_mem_slotSet_ne (by cases π <;> decide) ht hs rfl
        · rintro ⟨hs, hlt⟩; exact ⟨hs, Nat.lt_succ_of_lt hlt⟩
      have hl_sum : ∀ (S' : Finset (Fin P.L)) (H : LC.PIdx k),
          LC.liftRun P (toRefY P k κ (LHAux P k κ π lam E₀ H S')) =
            ∑ s ∈ S', LC.liftRun P (toRefY P k κ (Wh H s)) := fun S' H => by
        rw [LHAux, toRefY_sum]
        classical
        induction S' using Finset.induction_on with
        | empty => ext ω ω'; simp [LC.liftRun_apply]
        | insert a S' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, ← LC.liftRun_add]
      rw [Matrix.mulVec_sum, Finset.sum_product]
      simp only [z, hfilt]
      refine Finset.sum_congr rfl fun H _ => ?_
      calc ∑ i ∈ (slotSet P (!π)).filter (· < t),
              LC.midOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) t *ᵥ
                (LC.liftRun P (toRefY P k κ (LHAux P k κ π lam E₀ H.1
                  ((slotSet P (!π)).filter (fun s => i < s ∧ s < t)))) *ᵥ
                  embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB t *ᵥ
                    LC.runHist P VA VB (LC.insAt P i (dS H.1 i)) ψ (t : ℕ)))
          = ∑ i ∈ (slotSet P (!π)).filter (· < t),
              ∑ s ∈ (slotSet P (!π)).filter (fun s => i < s ∧ s < t),
                LC.liftRun P (toRefY P k κ (Wh H.1 s)) *ᵥ
                  embedY P k κ y (LC.runHist P VA VB (LC.insAt P i (dS H.1 i)) ψ ((t : ℕ) + 1)) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hit : i < t := (Finset.mem_filter.mp hi).2
              rw [hl_sum, Matrix.sum_mulVec, Matrix.mulVec_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Matrix.mulVec_mulVec, LC.midOp_mul_liftRun, ← Matrix.mulVec_mulVec,
                ← embedY_midOp_mulVec,
                ← LC.insOps_of_eq_none P VA VB (LC.insAt_of_ne P (ne_of_gt hit) _),
                ← LC.runHist_succ P VA VB _ ψ t.isLt]
        _ = ∑ s ∈ (slotSet P (!π)).filter (· < t),
              ∑ i ∈ (slotSet P (!π)).filter (· < s),
                LC.liftRun P (toRefY P k κ (Wh H.1 s)) *ᵥ
                  embedY P k κ y (LC.runHist P VA VB (LC.insAt P i (dS H.1 i)) ψ ((t : ℕ) + 1)) := by
              simp_rw [Finset.sum_filter]
              calc ∑ i ∈ slotSet P (!π),
                      (if i < t then ∑ s ∈ slotSet P (!π),
                          (if i < s ∧ s < t then
                            LC.liftRun P (toRefY P k κ (Wh H.1 s)) *ᵥ
                              embedY P k κ y (LC.runHist P VA VB (LC.insAt P i (dS H.1 i)) ψ ((t : ℕ) + 1))
                          else 0)
                      else 0)
                  = ∑ i ∈ slotSet P (!π), ∑ s ∈ slotSet P (!π),
                      (if i < s ∧ s < t then
                        LC.liftRun P (toRefY P k κ (Wh H.1 s)) *ᵥ
                          embedY P k κ y (LC.runHist P VA VB (LC.insAt P i (dS H.1 i)) ψ ((t : ℕ) + 1))
                      else 0) := by
                      refine Finset.sum_congr rfl fun i _ => ?_
                      by_cases hi : i < t
                      · simp [hi]
                      · simp only [if_neg hi]
                        exact (Finset.sum_eq_zero fun s _ =>
                          if_neg fun h => hi (lt_trans h.1 h.2)).symm
                _ = ∑ s ∈ slotSet P (!π), ∑ i ∈ slotSet P (!π),
                      (if i < s ∧ s < t then
                        LC.liftRun P (toRefY P k κ (Wh H.1 s)) *ᵥ
                          embedY P k κ y (LC.runHist P VA VB (LC.insAt P i (dS H.1 i)) ψ ((t : ℕ) + 1))
                      else 0) := Finset.sum_comm
                _ = _ := by
                      refine Finset.sum_congr rfl fun s _ => ?_
                      by_cases hs : s < t
                      · simp [hs]
                      · simp [hs]
        _ = ∑ s ∈ (slotSet P (!π)).filter (· < t),
              LC.liftRun P (toRefY P k κ (Wh H.1 s)) *ᵥ
                embedY P k κ y (derivHistLt H.1 s ((t : ℕ) + 1)) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [← Matrix.mulVec_sum]
              congr 1; ext ω; simp [derivHistLt, embedY]
    have hnorm_mid :
        ∑ ω, ‖(LC.liftRun P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
          ∑ p ∈ (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ (slotSet P (!π)).filter (· < t),
            LC.liftRun P (toRefY P k κ (LHAux P k κ π lam E₀ p.1.1
              ((slotSet P (!π)).filter (fun s => p.2 < s ∧ s < t)))) *ᵥ
              embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB t *ᵥ
                LC.runHist P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ (t : ℕ))) ω‖ ^ 2 =
        ∑ ω, ‖(LC.liftRun P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
          z y ((t : ℕ) + 1)) ω‖ ^ 2 := by
      rw [← hzt, Matrix.mulVec_mulVec, ← LC.midOp_mul_liftRun, ← Matrix.mulVec_mulVec,
        LAppDerivLowAAux.sum_normSq_mulVec_of_isometry _ (LC.midOp_isometry P t)]
    rw [hnorm_mid]
    let w (j : Fin P.L) : LC.Omega P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) → ℂ :=
      if j ∈ slotSet P (!π) then
        ∑ H : {H : LC.PIdx k // H ≠ 0},
          LC.liftRun P (toRefY P k κ (Wh H.1 j)) *ᵥ
            (LC.slotOp P (TC.Dat k × LC.Ref k) VA VB j *ᵥ embedY P k κ y (derivHistLt H.1 j (j : ℕ)))
      else 0
    refine LC.prefix_ineq P VA VB hA hB (toRefY_one_kron_BtEnv_suppLE P π hθ.le D₀ t)
      (z y) w ?_ ?_ ?_ t.isLt
    · intro j _
      have hfilt_eq : (slotSet P (!π)).filter (fun s : Fin P.L => (s : ℕ) < (j : ℕ) + 1) =
          if j ∈ slotSet P (!π) then
            insert j ((slotSet P (!π)).filter (fun s : Fin P.L => (s : ℕ) < (j : ℕ)))
          else (slotSet P (!π)).filter (fun s : Fin P.L => (s : ℕ) < (j : ℕ)) := by
        ext s; by_cases hj : j ∈ slotSet P (!π)
        · simp only [if_pos hj, Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
          constructor
          · rintro ⟨hs, hlt⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
            · exact Or.inr ⟨hs, h⟩
            · exact Or.inl h
          · rintro (heq | ⟨hs, hlt⟩)
            · have hsj : s = j := Fin.ext heq; rw [hsj]; exact ⟨hj, Nat.lt_succ_self _⟩
            · exact ⟨hs, Nat.lt_succ_of_lt hlt⟩
        · simp only [if_neg hj, Finset.mem_filter]
          constructor
          · rintro ⟨hs, hlt⟩
            refine ⟨hs, lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun heq => hj ?_⟩
            have : s = j := Fin.ext heq; subst this; exact hs
          · rintro ⟨hs, hlt⟩; exact ⟨hs, Nat.lt_succ_of_lt hlt⟩
      have hlt_part :
          ∑ H : {H : LC.PIdx k // H ≠ 0},
            ∑ s ∈ (slotSet P (!π)).filter (fun s : Fin P.L => (s : ℕ) < (j : ℕ)),
              LC.liftRun P (toRefY P k κ (Wh H.1 s)) *ᵥ
                embedY P k κ y (derivHistLt H.1 s ((j : ℕ) + 1)) =
          LC.midOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) j *ᵥ
            (LC.slotOp P (TC.Dat k × LC.Ref k) VA VB j *ᵥ z y (j : ℕ)) := by
        simp only [z, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun s hs => ?_
        have hsj : (s : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hs).2
        have hd_succ : derivHistLt H.1 s ((j : ℕ) + 1) =
            LC.midOp P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) j *ᵥ
              (LC.slotOp P (LC.Ref k) VA VB j *ᵥ derivHistLt H.1 s (j : ℕ)) := by
          simp only [derivHistLt, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hij : j ≠ i := fun heq => by
            subst heq; exact not_lt.mpr (Nat.le_of_lt hsj) (Finset.mem_filter.mp hi).2
          rw [LC.runHist_succ P VA VB _ ψ j.isLt, LC.insOps_of_eq_none P VA VB (LC.insAt_of_ne P hij _)]
        rw [hd_succ, embedY_midOp_mulVec, embedY_slotOp_mulVec,
          Matrix.mulVec_mulVec, ← LC.midOp_mul_liftRun, ← Matrix.mulVec_mulVec]
        congr 1
        rw [Matrix.mulVec_mulVec, LC.liftRun_mul_slotOp P VA VB (hW_supp H.1 s) (Nat.succ_le_of_lt hsj),
          ← Matrix.mulVec_mulVec]
      by_cases hj : j ∈ slotSet P (!π)
      · simp only [z, hfilt_eq, if_pos hj, w]
        have hnotmem : j ∉ (slotSet P (!π)).filter (fun s : Fin P.L => (s : ℕ) < (j : ℕ)) := by simp
        simp_rw [Finset.sum_insert hnotmem, Finset.sum_add_distrib]
        rw [hlt_part, Matrix.mulVec_add, add_comm]
        congr 1
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun H _ => ?_
        have hd_succ : derivHistLt H.1 j ((j : ℕ) + 1) =
            LC.midOp P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) j *ᵥ
              (LC.slotOp P (LC.Ref k) VA VB j *ᵥ derivHistLt H.1 j (j : ℕ)) := by
          simp only [derivHistLt, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hij : j ≠ i := ne_of_gt (Finset.mem_filter.mp hi).2
          rw [LC.runHist_succ P VA VB _ ψ j.isLt, LC.insOps_of_eq_none P VA VB (LC.insAt_of_ne P hij _)]
        rw [hd_succ, embedY_midOp_mulVec, embedY_slotOp_mulVec,
          Matrix.mulVec_mulVec, ← LC.midOp_mul_liftRun, ← Matrix.mulVec_mulVec]
      · simp only [z, hfilt_eq, if_neg hj, w, add_zero]
        exact hlt_part
    · intro j _
      simp only [w]
      split_ifs with hj
      · rw [Matrix.mulVec_sum]
        refine Finset.sum_eq_zero fun H _ => ?_
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          toRefY_pauli_mul_WsAux_centered P S_sec pA ηA pB ηB r ϕ π lam E₀ H.2 j,
          Matrix.zero_mulVec]
      · simp
    · intro j _
      simp only [z, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun s hs => ?_
      have hsj : (s : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hs).2
      rw [Matrix.mulVec_mulVec,
        ← LC.liftRun_mul_blankProj P (hW_supp H.1 s) (Nat.succ_le_of_lt hsj),
        ← Matrix.mulVec_mulVec]
      congr 1
      have hbl : LC.BlankFrom P (j : ℕ) (embedY P k κ y (derivHistLt H.1 s (j : ℕ))) :=
        embedY_blankFrom P y (LC.BlankFrom.sum _ fun i _ =>
          LC.runHist_blankFrom P VA VB (LC.insLocal_insAt P
            (LC.keepsBlank_slotOp P _ _ i)) ψ (j : ℕ))
      exact hbl j le_rfl
  -- Bound `((2^k)⁻¹ ∑ y ‖postOp z y P.L‖²)`
  have hsum_z :
      (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
        ∑ ω, ‖(LC.postOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) *ᵥ z y P.L) ω‖ ^ 2 ≤
      (1 + lam) ^ 4 * (((slotSet P (!π)).card : ℝ) * retProb pA pB r π) ^ 2 * ∑ x, ‖ψ x‖ ^ 2 := by
    have hpost_z : ∀ y,
        LC.postOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) *ᵥ z y P.L =
        ∑ s ∈ slotSet P (!π), ∑ H : {H : LC.PIdx k // H ≠ 0},
          LC.lift P (toRefY P k κ (Wh H.1 s)) *ᵥ
            embedYOut P k κ y (derivOutLt H.1 s) := by
      intro y
      have hfilt : (slotSet P (!π)).filter (fun s : Fin P.L => (s : ℕ) < P.L) = slotSet P (!π) :=
        Finset.filter_eq_self.mpr fun s _ => s.isLt
      simp only [z, hfilt, Matrix.mulVec_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun H _ => ?_
      rw [Matrix.mulVec_mulVec, LC.postOp_mul_liftRun, ← Matrix.mulVec_mulVec,
        ← embedYOut_postOp_mulVec]
      congr 2
      simp only [derivHistLt, derivOutLt, Matrix.mulVec_sum, LC.runWith_def]
    simp_rw [hpost_z]
    -- Orthogonality over `s` (for each `y`)
    have horth_s : ∀ y,
        ∑ ω, ‖(∑ s ∈ slotSet P (!π), ∑ H : {H : LC.PIdx k // H ≠ 0},
          LC.lift P (toRefY P k κ (Wh H.1 s)) *ᵥ embedYOut P k κ y (derivOutLt H.1 s)) ω‖ ^ 2 =
        ∑ s ∈ slotSet P (!π), ∑ ω, ‖(∑ H : {H : LC.PIdx k // H ≠ 0},
          LC.lift P (toRefY P k κ (Wh H.1 s)) *ᵥ embedYOut P k κ y (derivOutLt H.1 s)) ω‖ ^ 2 := by
      intro y
      refine LAppDerivLowAux.sum_normSq_sum_of_orth _ _ fun s₁ _ s₂ _ hne => ?_
      have hstep : ∀ (s₁ s₂ : Fin P.L), s₁ < s₂ →
          star (∑ H : {H : LC.PIdx k // H ≠ 0},
              LC.lift P (toRefY P k κ (Wh H.1 s₁)) *ᵥ embedYOut P k κ y (derivOutLt H.1 s₁)) ⬝ᵥ
            (∑ H : {H : LC.PIdx k // H ≠ 0},
              LC.lift P (toRefY P k κ (Wh H.1 s₂)) *ᵥ embedYOut P k κ y (derivOutLt H.1 s₂)) = 0 := by
        intro a b hab
        rw [star_sum, sum_dotProduct]; refine Finset.sum_eq_zero fun H₁ _ => ?_
        rw [dotProduct_sum]; refine Finset.sum_eq_zero fun H₂ _ => ?_
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          LC.lift_conjTranspose, ← LC.lift_mul]
        have hW_supp : ∀ H : {H : LC.PIdx k // H ≠ 0}, ∀ s : Fin P.L,
            LC.SuppLT ((s : ℕ) + 1) (toRefY P k κ (Wh H.1 s)) := fun H s => by
          rw [show Wh H.1 s = LHAux P k κ π lam E₀ H.1 {s} by simp [Wh, LHAux]]
          exact toRefY_LHAux_suppLT P π hlam.le E₀ H.1
            (fun s' hs' => by rw [Finset.mem_singleton.mp hs']; exact Nat.lt_succ_self _)
        have hsupp : LC.SuppLE (b : ℕ)
            ((toRefY P k κ (Wh H₁.1 a))ᴴ * toRefY P k κ (Wh H₂.1 b)) := by
          rw [LC.suppLE_iff]
          exact ((hW_supp H₁ a).conjTranspose.mono (Nat.succ_le_succ hab.le)).mul (hW_supp H₂ b)
        have hcent : LC.CenteredTest P VA VB b
            ((toRefY P k κ (Wh H₁.1 a))ᴴ * toRefY P k κ (Wh H₂.1 b)) :=
          (toRefY_pauli_mul_WsAux_centered P S_sec pA ηA pB ηB r ϕ π lam E₀ H₂.2 b).mul_left
            ((hW_supp H₁ a).conjTranspose.mono hab)
        have hemb_sum : ∀ (S' : Finset (Fin P.L)) (f : Fin P.L → LowOmegaOut P k κ → ℂ),
            embedYOut P k κ y (∑ i ∈ S', f i) = ∑ i ∈ S', embedYOut P k κ y (f i) :=
          fun S' f => by ext ω; simp [embedYOut]
        have h1 : embedYOut P k κ y (derivOutLt H₁.1 a) =
            ∑ i ∈ (slotSet P (!π)).filter (· < a),
              LC.runWith P VA VB (LC.insAt P i (dS' H₁.1 i)) (ψy y) := by
          simp only [derivOutLt, hemb_sum]
          exact Finset.sum_congr rfl fun i _ =>
            LAppDerivLowAux.embedYOut_runWith_insAt P VA VB y i _ _
              (fun x => embedY_slotOp_mulVec P _ _ i y x) ψ
        have h2 : embedYOut P k κ y (derivOutLt H₂.1 b) =
            ∑ i ∈ (slotSet P (!π)).filter (· < b),
              LC.runWith P VA VB (LC.insAt P i (dS' H₂.1 i)) (ψy y) := by
          simp only [derivOutLt, hemb_sum]
          exact Finset.sum_congr rfl fun i _ =>
            LAppDerivLowAux.embedYOut_runWith_insAt P VA VB y i _ _
              (fun x => embedY_slotOp_mulVec P _ _ i y x) ψ
        rw [h1, h2, Matrix.mulVec_sum, star_sum, sum_dotProduct]
        refine Finset.sum_eq_zero fun i₁ hi₁ => ?_
        rw [dotProduct_sum]; refine Finset.sum_eq_zero fun i₂ hi₂ => ?_
        exact LC.test_last P VA VB hA hB hsupp hcent
          (fun j hj => LC.insAt_of_ne P (fun heq => by
            subst heq; exact not_lt.mpr (hab.le.trans hj) (Finset.mem_filter.mp hi₁).2) _)
          (fun j hj => LC.insAt_of_ne P (fun heq => by
            subst heq; exact not_lt.mpr hj (Finset.mem_filter.mp hi₂).2) _)
          (LC.insLocal_insAt P (LC.keepsBlank_slotOp P _ _ i₂)) (ψy y) (ψy y)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hstep s₁ s₂ hlt
      · have hsw : ∀ (a b : LC.OmegaOut P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) → ℂ),
            star a ⬝ᵥ b = star (star b ⬝ᵥ a) := fun a b => by
          simp [dotProduct, star_sum, star_mul, mul_comm]
        rw [hsw, hstep s₂ s₁ hgt, star_zero]
    simp_rw [horth_s]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hfixed_s : ∀ s ∈ slotSet P (!π),
        (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
          ∑ ω, ‖(∑ H : {H : LC.PIdx k // H ≠ 0},
            LC.lift P (toRefY P k κ (Wh H.1 s)) *ᵥ embedYOut P k κ y (derivOutLt H.1 s)) ω‖ ^ 2 ≤
        (1 + lam) ^ 4 * (slotSet P (!π)).card * retProb pA pB r π ^ 2 * ∑ x, ‖ψ x‖ ^ 2 := by
      intro s _
      let ξ (H : LC.PIdx k) : LowOmega P k κ → ℂ :=
        LC.derivHist P VA VB (dVA1 S_sec pA ηA π H ϕ) (dVB1 S_sec pB ηB r π H ϕ) ψ (s : ℕ)
      have hξ_eq : ∀ H : LC.PIdx k, derivHistLt H s (s : ℕ) = ξ H := by
        intro H
        exact Finset.sum_subset (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi.2)
          (fun i hi hnot => by
            have hni : i ∉ slotSet P (!π) := fun hm =>
              hnot (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp hi).2⟩)
            dsimp only [dS]
            rw [dSlot_eq_zero_of_notMem P S_sec pA ηA pB ηB r π H ϕ hni,
              LC.runHist_insAt_zero (ht := (Finset.mem_filter.mp hi).2)])
      have hcancel_y : ∀ y (H₁ H₂ : {H : LC.PIdx k // H ≠ 0}),
          star (LC.lift P (toRefY P k κ (Wh H₁.1 s)) *ᵥ embedYOut P k κ y (derivOutLt H₁.1 s)) ⬝ᵥ
            (LC.lift P (toRefY P k κ (Wh H₂.1 s)) *ᵥ embedYOut P k κ y (derivOutLt H₂.1 s)) =
          star (embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₁.1)) ⬝ᵥ
            (LC.liftRun P (toRefY P k κ ((Wh H₁.1 s)ᴴ * Wh H₂.1 s)) *ᵥ
              embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₂.1)) := by
        intro y H₁ H₂
        have hW_supp : ∀ H : {H : LC.PIdx k // H ≠ 0},
            LC.SuppLT ((s : ℕ) + 1) (toRefY P k κ (Wh H.1 s)) := fun H => by
          rw [show Wh H.1 s = LHAux P k κ π lam E₀ H.1 {s} by simp [Wh, LHAux]]
          exact toRefY_LHAux_suppLT P π hlam.le E₀ H.1
            (fun s' hs' => by rw [Finset.mem_singleton.mp hs']; exact Nat.lt_succ_self _)
        have hsupp := (hW_supp H₁).conjTranspose.mul (hW_supp H₂)
        have hd_eq : ∀ H : {H : LC.PIdx k // H ≠ 0},
            embedYOut P k κ y (derivOutLt H.1 s) =
              LC.propagate P VA VB ((s : ℕ) + 1)
                (LC.midOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) s *ᵥ
                  embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H.1)) := by
          intro H
          rw [← hξ_eq H, ← embedY_midOp_mulVec, ← LAppDerivLowAux.embedY_propagate]
          congr 1
          have hprop_sum : ∀ (S' : Finset (Fin P.L)) (f : Fin P.L → LowOmega P k κ → ℂ),
              LC.propagate P VA VB ((s : ℕ) + 1) (∑ i ∈ S', f i) =
                ∑ i ∈ S', LC.propagate P VA VB ((s : ℕ) + 1) (f i) := by
            intro S' f
            have hrf : ∀ t : ℕ,
                LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) ((s : ℕ) + 1) (∑ i ∈ S', f i) t =
                  ∑ i ∈ S', LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) ((s : ℕ) + 1) (f i) t := by
              intro t
              induction t with
              | zero => simp
              | succ t ih =>
                by_cases h : (s : ℕ) + 1 ≤ t ∧ t < P.L
                · simp only [LC.runFrom_succ P _ _ h.1 h.2, ih, Matrix.mulVec_sum]
                · by_cases hlt : t < (s : ℕ) + 1
                  · simp only [LC.runFrom_succ_of_lt P _ _ hlt, ih]
                  · simp only [LC.runFrom_succ_of_le P _ _ (by omega : P.L ≤ t), ih]
            simp only [LC.propagate_def, hrf P.L, Matrix.mulVec_sum]
          simp only [derivOutLt, derivHistLt, Matrix.mulVec_sum]
          rw [hprop_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have his : i < s := (Finset.mem_filter.mp hi).2
          rw [LC.runWith_eq_propagate P VA VB (τ := (s : ℕ) + 1)
              (fun j hj => LC.insAt_of_ne P (fun heq => by subst heq; omega) _),
            LC.runHist_succ P VA VB _ ψ s.isLt,
            LC.insOps_of_eq_none P VA VB (LC.insAt_of_ne P (ne_of_gt his) _)]
        have hbl : LC.BlankFrom P ((s : ℕ) + 1)
            (LC.midOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) s *ᵥ
              embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₂.1)) := by
          rw [embedY_slotOp_mulVec]
          refine (LC.keepsBlank_slotOp P VA VB s _ ?_).midOp_mulVec s
          rw [← hξ_eq H₂]
          exact embedY_blankFrom P y (LC.BlankFrom.sum _ fun i _ =>
            LC.runHist_blankFrom P VA VB (LC.insLocal_insAt P
              (LC.keepsBlank_slotOp P _ _ i)) ψ (s : ℕ))
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          LC.lift_conjTranspose, ← LC.lift_mul,
          hd_eq H₁, hd_eq H₂, LC.suffix_cancel P VA VB hA hB hsupp _ hbl,
          ← toRefY_conjTranspose, ← toRefY_mul,
          LAppDerivLowAux.inner_mulVec_conj, LC.conjTranspose_midOp_mul_liftRun_mul_midOp]
      have havg :
          (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
            ∑ ω, ‖(∑ H : {H : LC.PIdx k // H ≠ 0},
              LC.lift P (toRefY P k κ (Wh H.1 s)) *ᵥ embedYOut P k κ y (derivOutLt H.1 s)) ω‖ ^ 2 =
          ∑ H₁ : {H : LC.PIdx k // H ≠ 0}, ∑ H₂ : {H : LC.PIdx k // H ≠ 0},
            (star (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₁.1) ⬝ᵥ
              (LC.liftRun P (avgY P k κ ((Wh H₁.1 s)ᴴ * Wh H₂.1 s)) *ᵥ
                (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₂.1))).re := by
        have hstep : ∀ y,
            ∑ ω, ‖(∑ H : {H : LC.PIdx k // H ≠ 0},
              LC.lift P (toRefY P k κ (Wh H.1 s)) *ᵥ embedYOut P k κ y (derivOutLt H.1 s)) ω‖ ^ 2 =
            ∑ H₁ : {H : LC.PIdx k // H ≠ 0}, ∑ H₂ : {H : LC.PIdx k // H ≠ 0},
              (star (embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₁.1)) ⬝ᵥ
                (LC.liftRun P (toRefY P k κ ((Wh H₁.1 s)ᴴ * Wh H₂.1 s)) *ᵥ
                  embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₂.1))).re := by
          intro y
          have hc : ((∑ ω, ‖(∑ H : {H : LC.PIdx k // H ≠ 0},
              LC.lift P (toRefY P k κ (Wh H.1 s)) *ᵥ embedYOut P k κ y (derivOutLt H.1 s)) ω‖ ^ 2 : ℝ) : ℂ) =
              ∑ H₁ : {H : LC.PIdx k // H ≠ 0}, ∑ H₂ : {H : LC.PIdx k // H ≠ 0},
                star (embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₁.1)) ⬝ᵥ
                  (LC.liftRun P (toRefY P k κ ((Wh H₁.1 s)ᴴ * Wh H₂.1 s)) *ᵥ
                    embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₂.1)) := by
            rw [← LAppDerivLowAAux.star_dotProduct_self, star_sum, sum_dotProduct]
            refine Finset.sum_congr rfl fun H₁ _ => ?_
            rw [dotProduct_sum]
            exact Finset.sum_congr rfl fun H₂ _ => hcancel_y y H₁ H₂
          simpa only [Complex.ofReal_re, Complex.re_sum] using congrArg Complex.re hc
        simp_rw [hstep]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun H₁ _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun H₂ _ => sum_inner_embedY_eq_avgY P _ _ _
      rw [havg]
      -- Trace `O_s` to kill `H₁ ≠ H₂`
      have htrace_O : ∀ H₁ H₂ : {H : LC.PIdx k // H ≠ 0},
          (star (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₁.1) ⬝ᵥ
            (LC.liftRun P (avgY P k κ ((Wh H₁.1 s)ᴴ * Wh H₂.1 s)) *ᵥ
              (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₂.1))).re =
          if H₁ = H₂ then
            (star (LC.liftRun P (tagCProjEnv P k κ s) *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₁.1)) ⬝ᵥ
              (LC.liftRun P (avgY P k κ (WsAux P k κ π lam E₀ s ^ 2)) *ᵥ
                (LC.liftRun P (tagCProjEnv P k κ s) *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₂.1)))).re
          else 0 := by
        intro H₁ H₂
        have hW_tag : tagCProjRefEnvY P k κ s * WsAux P k κ π lam E₀ s = WsAux P k κ π lam E₀ s :=
          tagCProjRefEnvY_mul_WsAux P π lam E₀ s
        have hW_tag_r : WsAux P k κ π lam E₀ s * tagCProjRefEnvY P k κ s = WsAux P k κ π lam E₀ s := by
          have h := congrArg (fun M : CMatrix (RefEnvYCfg P k κ) => Mᴴ) hW_tag
          have hT : (tagCProjRefEnvY P k κ s)ᴴ = tagCProjRefEnvY P k κ s :=
            (refEnvYTagProjData P k κ).tagC_isHermitian s
          dsimp only at h
          rwa [Matrix.conjTranspose_mul, (WsAux_isHermitian P π hlam.le E₀ s).eq, hT] at h
        have hprod : (Wh H₁.1 s)ᴴ * Wh H₂.1 s =
            tagCProjRefEnvY P k κ s *
              ((refEnvYRegs P k κ).op1 (Oreg s) ((LC.pauli H₁.1)ᵀ * (LC.pauli H₂.1)ᵀ) *
                WsAux P k κ π lam E₀ s ^ 2) * tagCProjRefEnvY P k κ s := by
          have hsq_l : tagCProjRefEnvY P k κ s * WsAux P k κ π lam E₀ s ^ 2 =
              WsAux P k κ π lam E₀ s ^ 2 := by rw [sq, ← Matrix.mul_assoc, hW_tag]
          have hsq_r : WsAux P k κ π lam E₀ s ^ 2 * tagCProjRefEnvY P k κ s =
              WsAux P k κ π lam E₀ s ^ 2 := by rw [sq, Matrix.mul_assoc, hW_tag_r]
          have hcomm_op : Commute (tagCProjRefEnvY P k κ s)
              ((refEnvYRegs P k κ).op1 (Oreg s) ((LC.pauli H₁.1)ᵀ * (LC.pauli H₂.1)ᵀ)) :=
            (refEnvYTagProjData P k κ).tagC_commute_op1 s (Oreg s) _
          calc (Wh H₁.1 s)ᴴ * Wh H₂.1 s
              = WsAux P k κ π lam E₀ s * ((refEnvYRegs P k κ).op1 (Oreg s) (LC.pauli H₁.1)ᵀ *
                  ((refEnvYRegs P k κ).op1 (Oreg s) (LC.pauli H₂.1)ᵀ * WsAux P k κ π lam E₀ s)) := by
                simp only [Wh, Matrix.conjTranspose_mul, (WsAux_isHermitian P π hlam.le E₀ s).eq,
                  (refEnvYRegs P k κ).op1_conjTranspose, (LC.pauli_transpose_isHermitian H₁.1).eq,
                  Matrix.mul_assoc]
            _ = WsAux P k κ π lam E₀ s * ((refEnvYRegs P k κ).op1 (Oreg s)
                  ((LC.pauli H₁.1)ᵀ * (LC.pauli H₂.1)ᵀ) * WsAux P k κ π lam E₀ s) := by
                rw [← Matrix.mul_assoc ((refEnvYRegs P k κ).op1 (Oreg s) (LC.pauli H₁.1)ᵀ),
                  ← (refEnvYRegs P k κ).op1_mul]
            _ = (refEnvYRegs P k κ).op1 (Oreg s) ((LC.pauli H₁.1)ᵀ * (LC.pauli H₂.1)ᵀ) *
                  WsAux P k κ π lam E₀ s ^ 2 := by
                rw [← Matrix.mul_assoc, (WsAux_commute_op1_slotOut P π lam E₀ s s _).eq,
                  Matrix.mul_assoc, ← sq]
            _ = (refEnvYRegs P k κ).op1 (Oreg s) ((LC.pauli H₁.1)ᵀ * (LC.pauli H₂.1)ᵀ) *
                  (tagCProjRefEnvY P k κ s * WsAux P k κ π lam E₀ s ^ 2 *
                    tagCProjRefEnvY P k κ s) := by
                rw [hsq_l, hsq_r]
            _ = tagCProjRefEnvY P k κ s *
                  ((refEnvYRegs P k κ).op1 (Oreg s) ((LC.pauli H₁.1)ᵀ * (LC.pauli H₂.1)ᵀ) *
                    WsAux P k κ π lam E₀ s ^ 2) * tagCProjRefEnvY P k κ s := by
                simp only [← Matrix.mul_assoc]
                rw [hcomm_op.symm.eq]
        let M := avgY P k κ ((Wh H₁.1 s)ᴴ * Wh H₂.1 s)
        have hM_eq : M = tagCProjEnv P k κ s *
            ((refEnvRegs P.L k κ).op1 (Oreg s) ((LC.pauli H₁.1)ᵀ * (LC.pauli H₂.1)ᵀ) *
              avgY P k κ (WsAux P k κ π lam E₀ s ^ 2)) * tagCProjEnv P k κ s := by
          simp only [M, hprod, avgY_tagC_mul_mul_tagC, LAppDerivLowAux.avgY_op1_slotOut_mul]
        have hM_tag : (refEnvRegs P.L k κ).op1 (Oreg s) 1 * M *
            (refEnvRegs P.L k κ).op1 (Oreg s) 1 = M := by
          rw [hM_eq]
          have ht1 : (refEnvRegs P.L k κ).op1 (Oreg s) 1 * tagCProjEnv P k κ s =
              tagCProjEnv P k κ s := by
            rw [(tagCProjEnv_commute_op1 P s (Oreg s) 1).symm.eq,
              tagCProjEnv_mul_op1_slotOut_one]
          have ht2 : tagCProjEnv P k κ s * (refEnvRegs P.L k κ).op1 (Oreg s) 1 =
              tagCProjEnv P k κ s := tagCProjEnv_mul_op1_slotOut_one P s
          simp only [← Matrix.mul_assoc, ht1]
          simp only [Matrix.mul_assoc, ht2]
        have hcomm_avg : ∀ A, Commute (avgY P k κ (WsAux P k κ π lam E₀ s ^ 2))
            ((refEnvRegs P.L k κ).op1 (Oreg s) A) := fun A => by
          have hW : Commute (WsAux P k κ π lam E₀ s) ((refEnvYRegs P k κ).op1 (Oreg s) A) :=
            WsAux_commute_op1_slotOut P π lam E₀ s s A
          refine LAppDerivLowAux.avgY_commute_op1_slotOut P s A _ ?_
          rw [sq]
          exact hW.mul_left hW
        have hav : (refEnvRegs P.L k κ).avAt (Oreg s) M =
            (if H₁ = H₂ then (1 : ℂ) else 0) •
              (tagCProjEnv P k κ s * avgY P k κ (WsAux P k κ π lam E₀ s ^ 2) *
                tagCProjEnv P k κ s) := by
          rw [hM_eq, Matrix.mul_assoc, (refEnvRegs P.L k κ).avAt_mul_left (tagCProjEnv_commute_op1 P s (Oreg s)),
            (refEnvRegs P.L k κ).avAt_mul_right (fun A => tagCProjEnv_commute_op1 P s (Oreg s) A),
            (refEnvRegs P.L k κ).avAt_mul_right hcomm_avg,
            (refEnvRegs P.L k κ).avAt_op1]
          have htr : ((LC.pauli H₁.1)ᵀ * (LC.pauli H₂.1)ᵀ).trace =
              if H₁ = H₂ then (2 ^ k : ℂ) else 0 := by
            rw [← Matrix.transpose_mul, Matrix.trace_transpose, LC.trace_pauli_mul]
            by_cases h : H₁ = H₂
            · subst h; simp
            · have : H₂.1 ≠ H₁.1 := fun heq => h (Subtype.ext heq.symm)
              simp [h, this]
          rw [htr]
          by_cases h : H₁ = H₂
          · rw [if_pos h, if_pos h, div_self (pow_ne_zero k (two_ne_zero : (2 : ℂ) ≠ 0)),
              one_smul, one_smul]
            simp only [← Matrix.mul_assoc, tagCProjEnv_mul_op1_slotOut_one]
          · simp [h]
        have hslot := slotOp_conjTranspose_mul_avAt P S_sec pA ηA pB ηB r ϕ s M hM_tag
        have hinner_eq :
            star (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₁.1) ⬝ᵥ
              (LC.liftRun P M *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₂.1)) =
            star (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₁.1) ⬝ᵥ
              (LC.liftRun P ((refEnvRegs P.L k κ).avAt (Oreg s) M) *ᵥ
                (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₂.1)) := by
          rw [LAppDerivLowAux.inner_mulVec_conj, LAppDerivLowAux.inner_mulVec_conj]
          congr 2
        rw [hinner_eq, hav]
        by_cases h : H₁ = H₂
        · rw [if_pos h, if_pos h, one_smul]
          have hT : (LC.liftRun P (tagCProjEnv P k κ s))ᴴ = LC.liftRun P (tagCProjEnv P k κ s) := by
            rw [LC.liftRun_conjTranspose, (tagCProjEnv_isHermitian P s).eq]
          rw [LC.liftRun_mul, LC.liftRun_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          rw [show star (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₁.1) ⬝ᵥ
              (LC.liftRun P (tagCProjEnv P k κ s) *ᵥ
                (LC.liftRun P (avgY P k κ (WsAux P k κ π lam E₀ s ^ 2)) *ᵥ
                  (LC.liftRun P (tagCProjEnv P k κ s) *ᵥ
                    (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₂.1)))) =
            star (LC.liftRun P (tagCProjEnv P k κ s) *ᵥ
                (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₁.1)) ⬝ᵥ
              (LC.liftRun P (avgY P k κ (WsAux P k κ π lam E₀ s ^ 2)) *ᵥ
                (LC.liftRun P (tagCProjEnv P k κ s) *ᵥ
                  (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₂.1))) by
            symm; rw [Matrix.star_mulVec, hT, ← Matrix.dotProduct_mulVec]]
        · rw [if_neg h, if_neg h, zero_smul, LC.liftRun_zero, Matrix.zero_mulVec, dotProduct_zero,
            Complex.zero_re]
      simp_rw [htrace_O]
      calc ∑ H₁ : {H : LC.PIdx k // H ≠ 0}, ∑ H₂ : {H : LC.PIdx k // H ≠ 0},
            (if H₁ = H₂ then
              (star (LC.liftRun P (tagCProjEnv P k κ s) *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₁.1)) ⬝ᵥ
                (LC.liftRun P (avgY P k κ (WsAux P k κ π lam E₀ s ^ 2)) *ᵥ
                  (LC.liftRun P (tagCProjEnv P k κ s) *ᵥ
                    (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H₂.1)))).re
            else 0)
          = ∑ H : {H : LC.PIdx k // H ≠ 0},
              (star (LC.liftRun P (tagCProjEnv P k κ s) *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H.1)) ⬝ᵥ
                (LC.liftRun P (avgY P k κ (WsAux P k κ π lam E₀ s ^ 2)) *ᵥ
                  (LC.liftRun P (tagCProjEnv P k κ s) *ᵥ
                    (LC.slotOp P (LC.Ref k) VA VB s *ᵥ ξ H.1)))).re := by
              refine Finset.sum_congr rfl fun H₁ _ => ?_
              rw [Finset.sum_eq_single H₁]
              · simp
              · intro H₂ _ hne; simp [Ne.symm hne]
              · intro hm; exact absurd (Finset.mem_univ H₁) hm
        _ ≤ ∑ H : {H : LC.PIdx k // H ≠ 0},
              ((1 + lam) ^ 4 / (4 : ℝ) ^ k) *
                (((slotSet P (!π)).card : ℝ) * retProb pA pB r π ^ 2 * ∑ x, ‖ψ x‖ ^ 2) := by
              refine Finset.sum_le_sum fun H _ => ?_
              have havg_le : avgY P k κ (WsAux P k κ π lam E₀ s ^ 2) ≤
                  (((1 + lam) ^ 4 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (LC.Ref k × LowEnv P k κ)) := by
                rw [← LAppDerivLowAux.avgY_avAt_out P (WsAux P k κ π lam E₀ s ^ 2)]
                exact avgY_le_smul_one P (avY_WsAux_sq_le P π hlam.le hE s)
              refine (LAppDerivLowAux.re_dot_liftRun_le_of_le_smul_one P havg_le _).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine (normSq_tagCProj_slotOp_le P S_sec hpA hηA hpB hηB hr π ϕ ‹s ∈ slotSet P (!π)›
                (ξ H.1)).trans ?_
              have hd := derivHist_normSq_le_card P S_sec hpA hηA hpB hηB hr π ϕ H.2 ψ (s : ℕ)
              calc retProb pA pB r π * ∑ ω, ‖ξ H.1 ω‖ ^ 2
                  ≤ retProb pA pB r π *
                      (((slotSet P (!π)).card : ℝ) * retProb pA pB r π * ∑ x, ‖ψ x‖ ^ 2) :=
                    mul_le_mul_of_nonneg_left hd (retProb_nonneg hpA.1 hpB.1 hr.1 π)
                _ = ((slotSet P (!π)).card : ℝ) * retProb pA pB r π ^ 2 * ∑ x, ‖ψ x‖ ^ 2 := by ring
        _ = (Fintype.card {H : LC.PIdx k // H ≠ 0} : ℝ) *
              (((1 + lam) ^ 4 / (4 : ℝ) ^ k) *
                (((slotSet P (!π)).card : ℝ) * retProb pA pB r π ^ 2 * ∑ x, ‖ψ x‖ ^ 2)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (4 ^ k : ℝ) *
              (((1 + lam) ^ 4 / (4 : ℝ) ^ k) *
                (((slotSet P (!π)).card : ℝ) * retProb pA pB r π ^ 2 * ∑ x, ‖ψ x‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right (LAppDerivLowAux.card_pidx_ne_zero_le k) (by
                have : 0 ≤ ∑ x, ‖ψ x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
                positivity)
        _ = (1 + lam) ^ 4 * (slotSet P (!π)).card * retProb pA pB r π ^ 2 * ∑ x, ‖ψ x‖ ^ 2 := by
              have h4 : (4 ^ k : ℝ) ≠ 0 := by positivity
              field_simp [h4]
    calc _ ≤ ∑ _s ∈ slotSet P (!π),
            ((1 + lam) ^ 4 * (slotSet P (!π)).card * retProb pA pB r π ^ 2 * ∑ x, ‖ψ x‖ ^ 2) :=
          Finset.sum_le_sum hfixed_s
      _ = (1 + lam) ^ 4 * (((slotSet P (!π)).card : ℝ) * retProb pA pB r π) ^ 2 *
            ∑ x, ‖ψ x‖ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hmul : (4 ^ k : ℝ) ^ 2 *
        ∑ t ∈ slotSet P π, ∑ ω,
          ‖(∑ p ∈ (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ
              (slotSet P (!π)).filter (· < t),
            LC.lift P (BHtSet P k κ π θ lam D₀ E₀ p.1.1 ((slotSet P (!π)).filter (p.2 < ·)) t) *ᵥ
              LC.runWith P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ) ω‖ ^ 2 ≤
      (1 + θ) / θ *
        ((1 + lam) ^ 4 * (((slotSet P (!π)).card : ℝ) * retProb pA pB r π) ^ 2 *
          ∑ x, ‖ψ x‖ ^ 2) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ t ∈ slotSet P π, (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
            ∑ ω, ‖(LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
              (LC.postOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) *ᵥ z y P.L)) ω‖ ^ 2 :=
          Finset.sum_le_sum hstep_t
      _ = (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k, ∑ t ∈ slotSet P π,
            ∑ ω, ‖(LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
              (LC.postOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) *ᵥ z y P.L)) ω‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
            (1 + θ) / θ *
              ∑ ω, ‖(LC.postOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) *ᵥ z y P.L) ω‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
            LAppDerivLowAux.sum_normSq_lift_toRefY_one_kron_BtEnv_le P π hθ hD _) (by positivity)
      _ = (1 + θ) / θ * ((2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
            ∑ ω, ‖(LC.postOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) *ᵥ z y P.L) ω‖ ^ 2) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (1 + θ) / θ *
            ((1 + lam) ^ 4 * (((slotSet P (!π)).card : ℝ) * retProb pA pB r π) ^ 2 *
              ∑ x, ‖ψ x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_z (by positivity)
  have h4pos : (0 : ℝ) < (4 ^ k : ℝ) ^ 2 := by positivity
  calc _ = ((4 ^ k : ℝ) ^ 2 * ∑ t ∈ slotSet P π, ∑ ω,
            ‖(∑ p ∈ (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ
                (slotSet P (!π)).filter (· < t),
              LC.lift P (BHtSet P k κ π θ lam D₀ E₀ p.1.1 ((slotSet P (!π)).filter (p.2 < ·)) t) *ᵥ
                LC.runWith P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ) ω‖ ^ 2) / (4 ^ k : ℝ) ^ 2 := by
          field_simp [h4pos.ne']; rfl
    _ ≤ ((1 + θ) / θ *
          ((1 + lam) ^ 4 * (((slotSet P (!π)).card : ℝ) * retProb pA pB r π) ^ 2 *
            ∑ x, ‖ψ x‖ ^ 2)) / (4 ^ k : ℝ) ^ 2 := div_le_div_of_nonneg_right hmul h4pos.le
    _ = (1 + lam) ^ 4 * ((1 + θ) / θ) *
          (((slotSet P (!π)).card : ℝ) * retProb pA pB r π / 4 ^ k) ^ 2 * ∑ x, ‖ψ x‖ ^ 2 := by
          have h4 : (4 ^ k : ℝ) ≠ 0 := by positivity
          field_simp [h4]

/-- **Plan `deriv_case_equal`** (`i = s < t`, `weights.tex` lines 294–305):
`‖DvEqual‖² ≤ 4 ((1+λ)/λ) (1+λ)² ((1+θ)/θ) (|retSlots| · retProb / 4^k) ‖ψ‖²`. -/
theorem deriv_case_equal (S_sec : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ϕ : LC.Theta1 k κ)
    (π : Bool) {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam)
    {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    ∑ ω, ‖DvEqual P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ ω‖ ^ 2 ≤
      4 * ((1 + lam) / lam) * (1 + lam) ^ 2 * ((1 + θ) / θ) *
        (((slotSet P (!π)).card : ℝ) * retProb pA pB r π / 4 ^ k) *
        ∑ x, ‖ψ x‖ ^ 2 := by
  let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
  let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
  let dS (H : LC.PIdx k) (i : Fin P.L) :=
    LC.slotOp P (LC.Ref k) (dVA1 S_sec pA ηA π H ϕ) (dVB1 S_sec pB ηB r π H ϕ) i
  have hA := LC.boxA1_iso S_sec hpA hηA ϕ
  have hB := LC.boxB1_iso S_sec hpB hηB hr ϕ
  have hswap : DvEqual P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ =
      ∑ t ∈ slotSet P π,
        ∑ p ∈ (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ (slotSet P (!π)).filter (· < t),
          LC.lift P (BHtSet P k κ π θ lam D₀ E₀ p.1.1 {p.2} t) *ᵥ
            LC.runWith P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ := by
    simp only [DvEqual]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    symm
    exact Finset.sum_product (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0})
      ((slotSet P (!π)).filter (· < t))
      (fun p => LC.lift P (BHtSet P k κ π θ lam D₀ E₀ p.1.1 {p.2} t) *ᵥ
        LC.runWith P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ)
  have hsp := LAppDerivLowAux.sum_normSq_BHtSet_split P S_sec hpA hηA hpB hηB hr ϕ π hθ.le hlam.le
    D₀ E₀ (fun t => (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ (slotSet P (!π)).filter (· < t))
    (fun _ p => p.1.1) (fun _ p => {p.2})
    (fun _ _ p hp => Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1)
    (fun _ p => LC.insAt P p.2 (dS p.1.1 p.2))
    (fun _ _ p hp j hj => LC.insAt_of_ne P (fun heq => by
      subst heq; exact not_lt.mpr hj (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2) _)
    (fun _ _ p _ => LC.insLocal_insAt P (LC.keepsBlank_slotOp P _ _ p.2)) ψ
  rw [hswap, show (∑ ω, ‖(∑ t ∈ slotSet P π,
        ∑ p ∈ (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ (slotSet P (!π)).filter (· < t),
          LC.lift P (BHtSet P k κ π θ lam D₀ E₀ p.1.1 {p.2} t) *ᵥ
            LC.runWith P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ) ω‖ ^ 2) = _ from hsp]
  -- Bound `(4^k)^2 * ∑_t ‖...‖^2`
  have hmul : (4 ^ k : ℝ) ^ 2 *
        ∑ t ∈ slotSet P π, ∑ ω,
          ‖(∑ p ∈ (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ
              (slotSet P (!π)).filter (· < t),
            LC.lift P (BHtSet P k κ π θ lam D₀ E₀ p.1.1 {p.2} t) *ᵥ
              LC.runWith P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ) ω‖ ^ 2 ≤
      (4 ^ k : ℝ) ^ 2 * (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
        ∑ t ∈ slotSet P π, ∑ ω,
          ‖(LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
            ∑ s ∈ (slotSet P (!π)).filter (· < t),
              LC.lift P (toRefY P k κ (WsAux P k κ π lam E₀ s)) *ᵥ
                embedYOut P k κ y (chiOut P S_sec pA ηA pB ηB r ϕ ψ s)) ω‖ ^ 2 := by
    rw [Finset.mul_sum]
    have hstep_t : ∀ t ∈ slotSet P π,
        (4 ^ k : ℝ) ^ 2 * ∑ ω,
            ‖(∑ p ∈ (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ
                (slotSet P (!π)).filter (· < t),
              LC.lift P (BHtSet P k κ π θ lam D₀ E₀ p.1.1 {p.2} t) *ᵥ
                LC.runWith P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ) ω‖ ^ 2 ≤
        (4 ^ k : ℝ) ^ 2 * (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
          ∑ ω, ‖(LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
            ∑ s ∈ (slotSet P (!π)).filter (· < t),
              LC.lift P (toRefY P k κ (WsAux P k κ π lam E₀ s)) *ᵥ
                embedYOut P k κ y (chiOut P S_sec pA ηA pB ηB r ϕ ψ s)) ω‖ ^ 2 := by
      intro t ht
      have hcanc := LAppDerivLowAux.sum_normSq_cancel_to_slot_succ P S_sec hpA hηA hpB hηB hr ϕ π
        hθ.le hlam.le D₀ E₀
        ((Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ (slotSet P (!π)).filter (· < t))
        (fun p => p.1.1) (fun p => {p.2})
        (fun p hp => Finset.singleton_subset_iff.mpr
          (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1)
        (fun p => LC.insAt P p.2 (dS p.1.1 p.2))
        (fun p hp j hj => LC.insAt_of_ne P (fun heq => by
          subst heq; exact not_lt.mpr hj (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2) _)
        (fun p _ => LC.insLocal_insAt P (LC.keepsBlank_slotOp P _ _ p.2)) ψ
      dsimp only at hcanc
      rw [hcanc]
      have haux := normSq_sum_liftRun_BHtSet_eq_auxY P
        ((Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ (slotSet P (!π)).filter (· < t))
        S_sec pA ηA pB ηB r ϕ π hθ.le hlam.le D₀ E₀
        (fun p => p.1.1) (fun p => {p.2}) ht
        (fun p hp s hs => by
          rw [Finset.mem_singleton.mp hs]; exact (Finset.mem_product.mp hp).2)
        (fun p => LC.runHist P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ (t : ℕ))
        (fun p _ => LC.runHist_blankFrom P VA VB (LC.insLocal_insAt P
          (LC.keepsBlank_slotOp P (dVA1 S_sec pA ηA π p.1.1 ϕ) (dVB1 S_sec pB ηB r π p.1.1 ϕ) p.2))
          ψ (t : ℕ) t le_rfl)
      dsimp only at haux
      rw [haux, mul_comm ((4 ^ k : ℝ) ^ 2) ((2 ^ k : ℝ)⁻¹), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ (2 ^ k : ℝ)⁻¹)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      -- Collapse Pauli cancellation at `s` and pull out `(card {H ≠ 0} * I)`
      let vec := ∑ s ∈ (slotSet P (!π)).filter (· < t),
        LC.liftRun P (toRefY P k κ (WsAux P k κ π lam E₀ s)) *ᵥ
          embedY P k κ y (chiHist P S_sec pA ηA pB ηB r ϕ ψ s ((t : ℕ) + 1))
      have hcollapse :
          LC.midOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) t *ᵥ
            (∑ p ∈ (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ
                (slotSet P (!π)).filter (· < t),
              LC.liftRun P (toRefY P k κ (LHAux P k κ π lam E₀ p.1.1 {p.2})) *ᵥ
                embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB t *ᵥ
                  LC.runHist P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ (t : ℕ))) =
          ((Fintype.card {H : LC.PIdx k // H ≠ 0} : ℂ) * Complex.I) • vec := by
        rw [Matrix.mulVec_sum, Finset.sum_product]
        have hterm : ∀ (H : {H : LC.PIdx k // H ≠ 0}) (s : Fin P.L),
            s ∈ (slotSet P (!π)).filter (· < t) →
            LC.midOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) t *ᵥ
              (LC.liftRun P (toRefY P k κ (LHAux P k κ π lam E₀ H.1 {s})) *ᵥ
                embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB t *ᵥ
                  LC.runHist P VA VB (LC.insAt P s (dS H.1 s)) ψ (t : ℕ))) =
            Complex.I • (LC.liftRun P (toRefY P k κ (WsAux P k κ π lam E₀ s)) *ᵥ
              embedY P k κ y (chiHist P S_sec pA ηA pB ηB r ϕ ψ s ((t : ℕ) + 1))) := by
          intro H s hs
          have hs_mem := (Finset.mem_filter.mp hs).1
          have hst : s < t := (Finset.mem_filter.mp hs).2
          rw [LHAux, Finset.sum_singleton,
            (WsAux_commute_op1_slotOut P π lam E₀ s s (LC.pauli H.1)ᵀ).symm.eq,
            toRefY_mul, LC.liftRun_mul, ← Matrix.mulVec_mulVec,
            LAppDerivLowAux.liftRun_op1_slotOut_embedY,
            Matrix.mulVec_mulVec, LC.midOp_mul_liftRun, ← Matrix.mulVec_mulVec,
            ← embedY_midOp_mulVec,
            Matrix.mulVec_mulVec, LC.midOp_mul_liftRun, ← Matrix.mulVec_mulVec,
            ← LC.insOps_of_eq_none P VA VB (LC.insAt_of_ne P (ne_of_gt hst) _),
            ← LC.runHist_succ P VA VB _ ψ t.isLt,
            LAppDerivLowAux.liftRun_op1_slotOut_mul_runHist_insAt P S_sec pA ηA pB ηB r π H.1 ϕ
              s hs_mem ψ (Nat.lt_succ_of_lt hst),
            show embedY P k κ y (Complex.I • chiHist P S_sec pA ηA pB ηB r ϕ ψ s ((t : ℕ) + 1)) =
              Complex.I • embedY P k κ y (chiHist P S_sec pA ηA pB ηB r ϕ ψ s ((t : ℕ) + 1))
              by ext ω; simp [embedY],
            Matrix.mulVec_smul]
        calc ∑ H : {H : LC.PIdx k // H ≠ 0}, ∑ s ∈ (slotSet P (!π)).filter (· < t), _
            = ∑ _H : {H : LC.PIdx k // H ≠ 0}, Complex.I • vec := by
                refine Finset.sum_congr rfl fun H _ => ?_
                rw [Finset.sum_congr rfl (hterm H), ← Finset.smul_sum]
          _ = ((Fintype.card {H : LC.PIdx k // H ≠ 0} : ℂ) * Complex.I) • vec := by
                rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      have hnorm_c :
          ∑ ω, ‖(LC.liftRun P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
            ∑ p ∈ (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ
                (slotSet P (!π)).filter (· < t),
              LC.liftRun P (toRefY P k κ (LHAux P k κ π lam E₀ p.1.1 {p.2})) *ᵥ
                embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB t *ᵥ
                  LC.runHist P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ (t : ℕ))) ω‖ ^ 2 =
          (Fintype.card {H : LC.PIdx k // H ≠ 0} : ℝ) ^ 2 *
            ∑ ω, ‖(LC.liftRun P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
              vec) ω‖ ^ 2 := by
        have h1 := LAppDerivLowAAux.sum_normSq_mulVec_of_isometry
          (LC.midOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) t) (LC.midOp_isometry P t)
        rw [← h1, Matrix.mulVec_mulVec, LC.midOp_mul_liftRun, ← Matrix.mulVec_mulVec, hcollapse,
          Matrix.mulVec_smul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_natCast, mul_pow]
      rw [hnorm_c]
      refine le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (LAppDerivLowAux.card_pidx_ne_zero_le k) 2)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) ?_
      refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
      have hvec_bl : LC.BlankFrom P ((t : ℕ) + 1) vec :=
        LC.BlankFrom.sum _ fun s hs =>
          (embedY_blankFrom P y (LC.runHist_blankFrom P VA VB
            (LC.insLocal_insAt P (chiIns_keepsBlank P S_sec pA ηA pB ηB r ϕ s))
            ψ ((t : ℕ) + 1))).liftRun_mulVec
            ((toRefY_WsAux_suppLT P π hlam.le E₀ s).mono
              (Nat.succ_le_succ (Finset.mem_filter.mp hs).2.le))
      rw [LAppDerivLowAux.sum_normSq_liftRun_eq_sum_normSq_lift_propagate P hA hB
        (toRefY_one_kron_BtEnv_suppLE P π hθ.le D₀ t) hvec_bl]
      have hprop_vec : LC.propagate P VA VB ((t : ℕ) + 1) vec =
          ∑ s ∈ (slotSet P (!π)).filter (· < t),
            LC.lift P (toRefY P k κ (WsAux P k κ π lam E₀ s)) *ᵥ
              embedYOut P k κ y (chiOut P S_sec pA ηA pB ηB r ϕ ψ s) := by
        have hlin : ∀ (S' : Finset (Fin P.L)) (f : Fin P.L → _),
            LC.propagate P VA VB ((t : ℕ) + 1) (∑ s ∈ S', f s) =
              ∑ s ∈ S', LC.propagate P VA VB ((t : ℕ) + 1) (f s) := fun S' f => by
          simp only [LC.propagate_def]
          have hrf : ∀ τ', LC.runFrom P (LC.slotOp P (TC.Dat k × LC.Ref k) VA VB) ((t : ℕ) + 1)
              (∑ s ∈ S', f s) τ' =
              ∑ s ∈ S', LC.runFrom P (LC.slotOp P (TC.Dat k × LC.Ref k) VA VB) ((t : ℕ) + 1)
                (f s) τ' := fun τ' => by
            induction τ' with
            | zero => rfl
            | succ τ' ih =>
              by_cases h : (t : ℕ) + 1 ≤ τ' ∧ τ' < P.L
              · rw [LC.runFrom_succ P _ _ h.1 h.2, ih, Matrix.mulVec_sum, Matrix.mulVec_sum]
                exact Finset.sum_congr rfl fun s _ => (LC.runFrom_succ P _ _ h.1 h.2).symm
              · by_cases hlt : τ' < (t : ℕ) + 1
                · rw [LC.runFrom_succ_of_lt P _ _ hlt, ih]
                  exact Finset.sum_congr rfl fun s _ => (LC.runFrom_succ_of_lt P _ _ hlt).symm
                · have hge : P.L ≤ τ' := by omega
                  rw [LC.runFrom_succ_of_le P _ _ hge, ih]
                  exact Finset.sum_congr rfl fun s _ => (LC.runFrom_succ_of_le P _ _ hge).symm
          rw [hrf P.L, Matrix.mulVec_sum]
        rw [hlin]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [LAppDerivLowAux.propagate_comm_liftRun P VA VB
          ((toRefY_WsAux_suppLT P π hlam.le E₀ s).mono
            (Nat.succ_le_succ (Finset.mem_filter.mp hs).2.le)),
          ← LAppDerivLowAux.embedY_propagate, chiOut,
          LC.runWith_eq_propagate P VA VB (τ := (t : ℕ) + 1)
            (fun j hj => LC.insAt_of_ne P (fun heq => by
              subst heq; have := (Finset.mem_filter.mp hs).2; omega) _)]
        rfl
      rw [hprop_vec]
    refine (Finset.sum_le_sum hstep_t).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
  -- Apply `LAppNormLow.sum_normSq_Bt_sum_WsAux_le`, `sum_inner_embedYOut_eq_avgY`, `avY_AsAux_le`, `normSq_chiOut_le`
  have hrowsign : ∀ y : TC.Dat k,
      ∑ t ∈ slotSet P π, ∑ ω,
        ‖(LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
          ∑ s ∈ (slotSet P (!π)).filter (· < t),
            LC.lift P (toRefY P k κ (WsAux P k κ π lam E₀ s)) *ᵥ
              embedYOut P k κ y (chiOut P S_sec pA ηA pB ηB r ϕ ψ s)) ω‖ ^ 2 ≤
      (2 * (1 + lam) / lam) * ((1 + θ) / θ) *
        ∑ s ∈ slotSet P (!π),
          (star (embedYOut P k κ y (chiOut P S_sec pA ηA pB ηB r ϕ ψ s)) ⬝ᵥ
            (LC.lift P (toRefY P k κ (AsAux P k κ π lam E₀ s)) *ᵥ
              embedYOut P k κ y (chiOut P S_sec pA ηA pB ηB r ϕ ψ s))).re := by
    intro y
    let χ (s : Fin P.L) (a : (Fin 2 × Fin D) × P.Junk) (q : RefEnvYCfg P k κ) : ℂ :=
      embedYOut P k κ y (chiOut P S_sec pA ηA pB ηB r ϕ ψ s) (a, refEnvYEquiv P k κ q)
    have hlift_apply : ∀ (M : CMatrix (RefEnvYCfg P k κ))
        (u : LC.OmegaOut P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) → ℂ)
        (a : (Fin 2 × Fin D) × P.Junk) (q : RefEnvYCfg P k κ),
        (LC.lift P (toRefY P k κ M) *ᵥ u) (a, refEnvYEquiv P k κ q) =
          (M *ᵥ fun q' => u (a, refEnvYEquiv P k κ q')) q := by
      intro M u a q
      simp only [Matrix.mulVec, dotProduct, LC.lift_apply]
      rw [Fintype.sum_prod_type (f := fun ω : ((Fin 2 × Fin D) × P.Junk) × _ => _)]
      rw [Finset.sum_eq_single a]
      · simp only [if_true]
        rw [← (refEnvYEquiv P k κ).sum_comp]
        refine Finset.sum_congr rfl fun q' _ => ?_
        simp [toRefY, Matrix.submatrix_apply]
      · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [ha'.symm]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    have hL :
        ∑ t ∈ slotSet P π, ∑ ω,
          ‖(LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
            ∑ s ∈ (slotSet P (!π)).filter (· < t),
              LC.lift P (toRefY P k κ (WsAux P k κ π lam E₀ s)) *ᵥ
                embedYOut P k κ y (chiOut P S_sec pA ηA pB ηB r ϕ ψ s)) ω‖ ^ 2 =
        ∑ t ∈ slotSet P π, ∑ a : (Fin 2 × Fin D) × P.Junk, ∑ q : RefEnvYCfg P k κ,
          ‖(((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) *ᵥ
            ∑ s ∈ (slotSet P (!π)).filter (· < t), WsAux P k κ π lam E₀ s *ᵥ χ s a) q‖ ^ 2 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← (refEnvYEquiv P k κ).sum_comp]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hlift_apply]
      refine congrArg (fun v => ‖(((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) *ᵥ v) q‖ ^ 2) ?_
      ext q'
      simp only [Finset.sum_apply, hlift_apply, χ]
    have hR :
        ∑ s ∈ slotSet P (!π),
          (star (embedYOut P k κ y (chiOut P S_sec pA ηA pB ηB r ϕ ψ s)) ⬝ᵥ
            (LC.lift P (toRefY P k κ (AsAux P k κ π lam E₀ s)) *ᵥ
              embedYOut P k κ y (chiOut P S_sec pA ηA pB ηB r ϕ ψ s))).re =
        ∑ s ∈ slotSet P (!π), ∑ a : (Fin 2 × Fin D) × P.Junk,
          (star (χ s a) ⬝ᵥ (AsAux P k κ π lam E₀ s *ᵥ χ s a)).re := by
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← (refEnvYEquiv P k κ).sum_comp]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hlift_apply]
    rw [hL, hR]
    exact sum_normSq_Bt_sum_WsAux_le P π hθ hlam hD hE (Finset.Subset.refl _) χ
  have hfinal :
      (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
        ∑ t ∈ slotSet P π, ∑ ω,
          ‖(LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
            ∑ s ∈ (slotSet P (!π)).filter (· < t),
              LC.lift P (toRefY P k κ (WsAux P k κ π lam E₀ s)) *ᵥ
                embedYOut P k κ y (chiOut P S_sec pA ηA pB ηB r ϕ ψ s)) ω‖ ^ 2 ≤
      4 * ((1 + lam) / lam) * (1 + lam) ^ 2 * ((1 + θ) / θ) *
        (((slotSet P (!π)).card : ℝ) * retProb pA pB r π / 4 ^ k) * ∑ x, ‖ψ x‖ ^ 2 := by
    calc _ ≤ (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
            (2 * (1 + lam) / lam) * ((1 + θ) / θ) *
              ∑ s ∈ slotSet P (!π),
                (star (embedYOut P k κ y (chiOut P S_sec pA ηA pB ηB r ϕ ψ s)) ⬝ᵥ
                  (LC.lift P (toRefY P k κ (AsAux P k κ π lam E₀ s)) *ᵥ
                    embedYOut P k κ y (chiOut P S_sec pA ηA pB ηB r ϕ ψ s))).re :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hrowsign y) (by positivity)
      _ = (2 * (1 + lam) / lam) * ((1 + θ) / θ) *
            ∑ s ∈ slotSet P (!π),
              (star (chiOut P S_sec pA ηA pB ηB r ϕ ψ s) ⬝ᵥ
                (LC.lift P (avgY P k κ (AsAux P k κ π lam E₀ s)) *ᵥ
                  chiOut P S_sec pA ηA pB ηB r ϕ ψ s)).re := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          rw [show (2 ^ k : ℝ)⁻¹ * ((2 * (1 + lam) / lam) * ((1 + θ) / θ) *
              ∑ s ∈ slotSet P (!π), ∑ y : TC.Dat k, _) =
              (2 * (1 + lam) / lam) * ((1 + θ) / θ) *
              ∑ s ∈ slotSet P (!π), (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k, _ by
            rw [← Finset.mul_sum]; ring]
          congr 1
          exact Finset.sum_congr rfl fun s _ => sum_inner_embedYOut_eq_avgY P _ _ _
      _ ≤ (2 * (1 + lam) / lam) * ((1 + θ) / θ) *
            ∑ _s ∈ slotSet P (!π),
              (2 * (1 + lam) ^ 2 / 4 ^ k) * (retProb pA pB r π * ∑ x, ‖ψ x‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => ?_) (by positivity)
          have havg_le : avgY P k κ (AsAux P k κ π lam E₀ s) ≤
              ((2 * (1 + lam) ^ 2 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (LC.Ref k × LowEnv P k κ)) := by
            rw [← LAppDerivLowAux.avgY_avAt_out P (AsAux P k κ π lam E₀ s)]
            exact avgY_le_smul_one P (avY_AsAux_le P π hlam.le hE s)
          exact (LAppDerivLowAux.re_dot_lift_le_of_le_smul_one P havg_le _).trans
            (mul_le_mul_of_nonneg_left
              (normSq_chiOut_le P S_sec hpA hηA hpB hηB hr π ϕ hs ψ) (by positivity))
      _ = 4 * ((1 + lam) / lam) * (1 + lam) ^ 2 * ((1 + θ) / θ) *
            (((slotSet P (!π)).card : ℝ) * retProb pA pB r π / 4 ^ k) * ∑ x, ‖ψ x‖ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have h4pos : (0 : ℝ) < (4 ^ k : ℝ) ^ 2 := by positivity
  calc _ = ((4 ^ k : ℝ) ^ 2 * ∑ t ∈ slotSet P π, ∑ ω,
            ‖(∑ p ∈ (Finset.univ : Finset {H : LC.PIdx k // H ≠ 0}) ×ˢ
                (slotSet P (!π)).filter (· < t),
              LC.lift P (BHtSet P k κ π θ lam D₀ E₀ p.1.1 {p.2} t) *ᵥ
                LC.runWith P VA VB (LC.insAt P p.2 (dS p.1.1 p.2)) ψ) ω‖ ^ 2) / (4 ^ k : ℝ) ^ 2 := by
          field_simp [h4pos.ne']; rfl
    _ ≤ ((4 ^ k : ℝ) ^ 2 * (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
          ∑ t ∈ slotSet P π, ∑ ω,
            ‖(LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
              ∑ s ∈ (slotSet P (!π)).filter (· < t),
                LC.lift P (toRefY P k κ (WsAux P k κ π lam E₀ s)) *ᵥ
                  embedYOut P k κ y (chiOut P S_sec pA ηA pB ηB r ϕ ψ s)) ω‖ ^ 2) /
          (4 ^ k : ℝ) ^ 2 := div_le_div_of_nonneg_right hmul h4pos.le
    _ = (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
          ∑ t ∈ slotSet P π, ∑ ω,
            ‖(LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
              ∑ s ∈ (slotSet P (!π)).filter (· < t),
                LC.lift P (toRefY P k κ (WsAux P k κ π lam E₀ s)) *ᵥ
                  embedYOut P k κ y (chiOut P S_sec pA ηA pB ηB r ϕ ψ s)) ω‖ ^ 2 := by
          field_simp [h4pos.ne']
    _ ≤ _ := hfinal

end CaseBounds

/-! ### Combined pointwise and `L²` derivative norm bounds (`[L25]`) -/

section MainBounds

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem norm_add4_sq_le (a b c d : ℂ) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
    calc ‖a + b + c + d‖ ≤ ‖a + b + c‖ + ‖d‖ := norm_add_le _ _
      _ ≤ (‖a + b‖ + ‖c‖) + ‖d‖ := by linarith [norm_add_le (a + b) c]
      _ ≤ (‖a‖ + ‖b‖ + ‖c‖) + ‖d‖ := by linarith [norm_add_le a b]
  have h2 : ‖a + b + c + d‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

/-- Pointwise squared-norm bound on `𝒟 B_H v_π` combining all four cases of `[L25]`. -/
theorem deriv_normSq_le (S_sec : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ϕ : LC.Theta1 k κ)
    (π : Bool) {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam)
    {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    let R_ret := ((slotSet P (!π)).card : ℝ) * retProb pA pB r π / 4 ^ k
    ∑ ω, ‖DvLow P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ ω‖ ^ 2 ≤
      4 * (8 * ((1 + lam) / lam) ^ 2 * ((1 + θ) / θ) * R_ret +
          (1 + lam) ^ 4 * ((1 + θ) / θ) * R_ret ^ 2 +
          4 * ((1 + lam) / lam) * (1 + lam) ^ 2 * ((1 + θ) / θ) * R_ret) *
        ∑ x, ‖ψ x‖ ^ 2 := by
  dsimp only
  rw [DvLow_eq_add]
  have hsum :
      ∑ ω, ‖DvAfter P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ ω +
          DvBetween P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ ω +
          DvBefore P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ ω +
          DvEqual P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ ω‖ ^ 2 ≤
        4 * (∑ ω, ‖DvAfter P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ ω‖ ^ 2 +
          ∑ ω, ‖DvBetween P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ ω‖ ^ 2 +
          ∑ ω, ‖DvBefore P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ ω‖ ^ 2 +
          ∑ ω, ‖DvEqual P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ ω‖ ^ 2) := by
    calc _ ≤ ∑ ω, 4 * (‖DvAfter P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ ω‖ ^ 2 +
            ‖DvBetween P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ ω‖ ^ 2 +
            ‖DvBefore P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ ω‖ ^ 2 +
            ‖DvEqual P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ ω‖ ^ 2) :=
          Finset.sum_le_sum fun ω _ => norm_add4_sq_le _ _ _ _
      _ = _ := by
          rw [← Finset.mul_sum]
          simp only [Finset.sum_add_distrib]
  have h1 := deriv_case_after P S_sec hpA hηA hpB hηB hr ϕ π hθ hlam hD hE ψ
  have h2 := deriv_case_between P S_sec hpA hηA hpB hηB hr ϕ π hθ hlam hD hE ψ
  have h3 := deriv_case_before P S_sec hpA hηA hpB hηB hr ϕ π hθ hlam hD hE ψ
  have h4 := deriv_case_equal P S_sec hpA hηA hpB hηB hr ϕ π hθ hlam hD hE ψ
  have hadd :
      ∑ ω, ‖DvAfter P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ ω‖ ^ 2 +
        ∑ ω, ‖DvBetween P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ ω‖ ^ 2 +
        ∑ ω, ‖DvBefore P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ ω‖ ^ 2 +
        ∑ ω, ‖DvEqual P k κ π θ lam D₀ E₀ S_sec pA ηA pB ηB r ϕ ψ ω‖ ^ 2 ≤
      (8 * ((1 + lam) / lam) ^ 2 * ((1 + θ) / θ) *
          (((slotSet P (!π)).card : ℝ) * retProb pA pB r π / 4 ^ k) +
        (1 + lam) ^ 4 * ((1 + θ) / θ) *
          (((slotSet P (!π)).card : ℝ) * retProb pA pB r π / 4 ^ k) ^ 2 +
        4 * ((1 + lam) / lam) * (1 + lam) ^ 2 * ((1 + θ) / θ) *
          (((slotSet P (!π)).card : ℝ) * retProb pA pB r π / 4 ^ k)) *
        ∑ x, ‖ψ x‖ ^ 2 := by
    linarith
  exact hsum.trans (by linarith)

private theorem low_deriv_const_le {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (hP : P.CountLE LP.mA LP.mB) (π : Bool) :
    let R_ret := ((slotSet P (!π)).card : ℝ) * retProb (LP.p LP.β) (LP.p LP.c) LP.r π / 4 ^ k
    4 * (8 * ((1 + cs.lam) / cs.lam) ^ 2 * ((1 + outTheta LP π) / outTheta LP π) * R_ret +
        (1 + cs.lam) ^ 4 * ((1 + outTheta LP π) / outTheta LP π) * R_ret ^ 2 +
        4 * ((1 + cs.lam) / cs.lam) * (1 + cs.lam) ^ 2 *
          ((1 + outTheta LP π) / outTheta LP π) * R_ret) ≤
      640 * cs.δ / cs.lam ^ 3 * outLen LP π := by
  dsimp only
  set R_ret := ((slotSet P (!π)).card : ℝ) * retProb (LP.p LP.β) (LP.p LP.c) LP.r π / 4 ^ k
  set Θ_out := (1 + outTheta LP π) / outTheta LP π
  have hl0 : 0 < cs.lam := cs.lam_pos
  have hl1 : cs.lam ≤ 1 := cs.lam_le_one
  have hδ0 : 0 ≤ cs.δ := cs.δ_pos.le
  have hδ1 : cs.δ ≤ 1 := cs.δ_le_one
  have hR0 : 0 ≤ R_ret := by
    refine div_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (by positivity)
    exact retProb_nonneg (LP.p_pos LP.β_pos).le (LP.p_pos LP.c_pos).le LP.r_pos.le π
  have hRδ : R_ret ≤ cs.δ := by
    refine (div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ k)).mpr ?_
    exact card_retSlots_mul_retProb_le_low LP P hP π
  have hΘ0 : 0 ≤ Θ_out := div_nonneg (by linarith [outTheta_pos LP π]) (outTheta_pos LP π).le
  have hΘ : Θ_out ≤ 2 / cs.lam * outLen LP π := one_add_outTheta_div_le LP π
  have hlam : (1 + cs.lam) / cs.lam ≤ 2 / cs.lam := one_add_lam_div_le hl0 hl1
  have hlam2 : ((1 + cs.lam) / cs.lam) ^ 2 ≤ (2 / cs.lam) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlam 2
  have h1l2 : (1 + cs.lam) ^ 2 ≤ 4 := one_add_lam_sq_le hl0.le hl1
  have h1l4 : (1 + cs.lam) ^ 4 ≤ 16 := by nlinarith [sq_nonneg (1 + cs.lam)]
  have hinv : 1 ≤ 1 / cs.lam := (le_div_iff₀ hl0).mpr (by linarith)
  have ht1 : 8 * ((1 + cs.lam) / cs.lam) ^ 2 * R_ret ≤ 32 * cs.δ / cs.lam ^ 2 := by
    calc 8 * ((1 + cs.lam) / cs.lam) ^ 2 * R_ret
        ≤ 8 * (2 / cs.lam) ^ 2 * cs.δ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlam2 (by norm_num)) hRδ hR0 (by positivity)
      _ = 32 * cs.δ / cs.lam ^ 2 := by ring
  have ht2 : (1 + cs.lam) ^ 4 * R_ret ^ 2 ≤ 16 * cs.δ / cs.lam ^ 2 := by
    have hR2 : R_ret ^ 2 ≤ cs.δ :=
      calc R_ret ^ 2 ≤ cs.δ ^ 2 := pow_le_pow_left₀ hR0 hRδ 2
        _ ≤ cs.δ * 1 := by rw [sq]; exact mul_le_mul_of_nonneg_left hδ1 hδ0
        _ = cs.δ := mul_one _
    have h1inv2 : 1 ≤ 1 / cs.lam ^ 2 := by
      have : 1 * 1 ≤ (1 / cs.lam) * (1 / cs.lam) :=
        mul_le_mul hinv hinv (by norm_num) (by positivity)
      simpa [sq, div_mul_div_comm] using this
    calc (1 + cs.lam) ^ 4 * R_ret ^ 2
        ≤ 16 * cs.δ := mul_le_mul h1l4 hR2 (sq_nonneg _) (by norm_num)
      _ ≤ 16 * cs.δ * (1 / cs.lam ^ 2) :=
          le_mul_of_one_le_right (by positivity) h1inv2
      _ = 16 * cs.δ / cs.lam ^ 2 := by ring
  have ht3 : 4 * ((1 + cs.lam) / cs.lam) * (1 + cs.lam) ^ 2 * R_ret ≤
      32 * cs.δ / cs.lam ^ 2 := by
    calc 4 * ((1 + cs.lam) / cs.lam) * (1 + cs.lam) ^ 2 * R_ret
        ≤ 4 * (2 / cs.lam) * 4 * cs.δ :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hlam (by norm_num))
            h1l2 (by positivity) (by positivity)) hRδ hR0 (by positivity)
      _ = 32 * cs.δ / cs.lam := by ring
      _ = 32 * cs.δ / cs.lam * 1 := (mul_one _).symm
      _ ≤ 32 * cs.δ / cs.lam * (1 / cs.lam) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 32 * cs.δ / cs.lam ^ 2 := by ring
  have hsum : (8 * ((1 + cs.lam) / cs.lam) ^ 2 * R_ret + (1 + cs.lam) ^ 4 * R_ret ^ 2 +
      4 * ((1 + cs.lam) / cs.lam) * (1 + cs.lam) ^ 2 * R_ret) ≤
      80 * cs.δ / cs.lam ^ 2 := by
    calc 8 * ((1 + cs.lam) / cs.lam) ^ 2 * R_ret + (1 + cs.lam) ^ 4 * R_ret ^ 2 +
          4 * ((1 + cs.lam) / cs.lam) * (1 + cs.lam) ^ 2 * R_ret
        ≤ 32 * cs.δ / cs.lam ^ 2 + 16 * cs.δ / cs.lam ^ 2 + 32 * cs.δ / cs.lam ^ 2 := by
          linarith
      _ = 80 * cs.δ / cs.lam ^ 2 := by ring
  calc 4 * (8 * ((1 + cs.lam) / cs.lam) ^ 2 * Θ_out * R_ret +
          (1 + cs.lam) ^ 4 * Θ_out * R_ret ^ 2 +
          4 * ((1 + cs.lam) / cs.lam) * (1 + cs.lam) ^ 2 * Θ_out * R_ret)
      = 4 * Θ_out * (8 * ((1 + cs.lam) / cs.lam) ^ 2 * R_ret + (1 + cs.lam) ^ 4 * R_ret ^ 2 +
          4 * ((1 + cs.lam) / cs.lam) * (1 + cs.lam) ^ 2 * R_ret) := by ring
    _ ≤ 4 * (2 / cs.lam * outLen LP π) * (80 * cs.δ / cs.lam ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hΘ (by norm_num)) hsum
          (by positivity) (mul_nonneg (by norm_num) (mul_nonneg (by positivity)
            (outLen_pos LP π).le))
    _ = 640 * cs.δ / cs.lam ^ 3 * outLen LP π := by ring

/-- Low-range pointwise specialization of `deriv_normSq_le`:
`‖𝒟 B_H v_π‖² ≤ 640 δ / λ³ · y`. -/
theorem deriv_normSq_le_low {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (hP : P.CountLE LP.mA LP.mB) (S_sec : TC.Sectors k D) (ϕ : LC.Theta1 k (TC.Dat k))
    (π : Bool) {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1)
    {ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 ≤ 1) :
    ∑ ω, ‖DvLow P k (TC.Dat k) π (outTheta LP π) cs.lam D₀ E₀ S_sec
        (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r ϕ ψ ω‖ ^ 2 ≤
      640 * cs.δ / cs.lam ^ 3 * outLen LP π := by
  have hpA : LP.p LP.β ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
  have hηA : LP.η LP.β ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
  have hpB : LP.p LP.c ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
  have hηB : LP.η LP.c ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
  have hr : LP.r ∈ Set.Icc (0 : ℝ) 1 := ⟨LP.r_pos.le, LP.r_le⟩
  refine (deriv_normSq_le P S_sec hpA hηA hpB hηB hr ϕ π (outTheta_pos LP π) cs.lam_pos
    hD hE ψ).trans ?_
  have hc := low_deriv_const_le P LP hP π
  have hpos : 0 ≤ 640 * cs.δ / cs.lam ^ 3 * outLen LP π := by
    have := cs.δ_pos; have := cs.lam_pos; have := outLen_pos LP π; positivity
  calc _ ≤ (640 * cs.δ / cs.lam ^ 3 * outLen LP π) * 1 :=
        mul_le_mul hc hψ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hpos
    _ = 640 * cs.δ / cs.lam ^ 3 * outLen LP π := mul_one _

/-- **Plan `deriv_norm_le`** (`[L25]`, `weights.tex` lines 267–305): `L²` norm bound over the Haar
measure `LC.mu1 k κ` for entrywise-continuous contraction families `D_op, E_op`. -/
theorem deriv_norm_le (S_sec : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (π : Bool) {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam)
    (D_op E_op : LC.Theta1 k κ → CMatrix (TC.Dat k))
    (hD_cont : ∀ i j, Continuous fun ϕ => D_op ϕ i j)
    (hE_cont : ∀ i j, Continuous fun ϕ => E_op ϕ i j)
    (hD : ∀ ϕ, ‖D_op ϕ‖ ≤ 1) (hE : ∀ ϕ, ‖E_op ϕ‖ ≤ 1)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    let R_ret := ((slotSet P (!π)).card : ℝ) * retProb pA pB r π / 4 ^ k
    LC.L2 (LC.mu1 k κ)
        (fun ϕ => DvLow P k κ π θ lam (D_op ϕ) (E_op ϕ) S_sec pA ηA pB ηB r ϕ ψ) ≤
      Real.sqrt (4 * (8 * ((1 + lam) / lam) ^ 2 * ((1 + θ) / θ) * R_ret +
          (1 + lam) ^ 4 * ((1 + θ) / θ) * R_ret ^ 2 +
          4 * ((1 + lam) / lam) * (1 + lam) ^ 2 * ((1 + θ) / θ) * R_ret) *
        ∑ x, ‖ψ x‖ ^ 2) := by
  dsimp only
  have hnn : 0 ≤ 4 * (8 * ((1 + lam) / lam) ^ 2 * ((1 + θ) / θ) *
        (((slotSet P (!π)).card : ℝ) * retProb pA pB r π / 4 ^ k) +
      (1 + lam) ^ 4 * ((1 + θ) / θ) *
        (((slotSet P (!π)).card : ℝ) * retProb pA pB r π / 4 ^ k) ^ 2 +
      4 * ((1 + lam) / lam) * (1 + lam) ^ 2 * ((1 + θ) / θ) *
        (((slotSet P (!π)).card : ℝ) * retProb pA pB r π / 4 ^ k)) * ∑ x, ‖ψ x‖ ^ 2 := by
    have := retProb_nonneg hpA.1 hpB.1 hr.1 π
    have : 0 ≤ ∑ x, ‖ψ x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  exact LC.L2_le_of_forall_le (LC.mu1 k κ) (Real.sqrt_nonneg _) fun ϕ => by
    rw [Real.sq_sqrt hnn]
    exact deriv_normSq_le P S_sec hpA hηA hpB hηB hr ϕ π hθ hlam (hD ϕ) (hE ϕ) ψ

/-- Low-range `L²` specialization of `deriv_norm_le`:
`‖𝒟 B_H v_π‖₂ ≤ √(640 δ / λ³ · y)`. -/
theorem deriv_norm_le_low {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (hP : P.CountLE LP.mA LP.mB) (S_sec : TC.Sectors k D) (π : Bool)
    (D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
    (hD_cont : ∀ i j, Continuous fun ϕ => D_op ϕ i j)
    (hE_cont : ∀ i j, Continuous fun ϕ => E_op ϕ i j)
    (hD : ∀ ϕ, ‖D_op ϕ‖ ≤ 1) (hE : ∀ ϕ, ‖E_op ϕ‖ ≤ 1)
    {ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 ≤ 1) :
    LC.L2 (LC.mu1 k (TC.Dat k))
        (fun ϕ => DvLow P k (TC.Dat k) π (outTheta LP π) cs.lam (D_op ϕ) (E_op ϕ)
          S_sec (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r ϕ ψ) ≤
      Real.sqrt (640 * cs.δ / cs.lam ^ 3 * outLen LP π) := by
  have hpA : LP.p LP.β ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
  have hηA : LP.η LP.β ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
  have hpB : LP.p LP.c ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
  have hηB : LP.η LP.c ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
  have hr : LP.r ∈ Set.Icc (0 : ℝ) 1 := ⟨LP.r_pos.le, LP.r_le⟩
  refine (deriv_norm_le P S_sec hpA hηA hpB hηB hr π (outTheta_pos LP π) cs.lam_pos
    D_op E_op hD_cont hE_cont hD hE ψ).trans (Real.sqrt_le_sqrt ?_)
  have hc := low_deriv_const_le P LP hP π
  have hpos : 0 ≤ 640 * cs.δ / cs.lam ^ 3 * outLen LP π := by
    have := cs.δ_pos; have := cs.lam_pos; have := outLen_pos LP π; positivity
  calc _ ≤ (640 * cs.δ / cs.lam ^ 3 * outLen LP π) * 1 :=
        mul_le_mul hc hψ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hpos
    _ = 640 * cs.δ / cs.lam ^ 3 * outLen LP π := mul_one _

end MainBounds

end

end Indefinite.LApp
