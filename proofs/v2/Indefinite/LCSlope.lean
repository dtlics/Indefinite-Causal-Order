import Indefinite.LCSlopeA
import Indefinite.LCBernstein
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Regime 2: the slope of the mark test and `eq:slope` (`LCSlope`)

The high range `b ≥ n` of Lemma 10: splitting the mark test `F_{H,Y}(τ)` by the mark count `𝒦`
into a polynomial of degree at most `K₀ = ⌊C_K b⌋` and an `e^{-b}` tail (`Fmark_split`), applying
Bernstein's inequality at `0` (`LCBernstein`) to obtain the slope lower bound `slope_fixed` (C38,
`[H4]`), and summing over Paulis `(H ≠ I, Y)` and averaging over the hidden Haar parameters
`haar2 k` to prove `eq:slope` (`slope_sum`, `slope_avg`, and their two-list `HighParams` forms
`slope_sum_high`, `slope_avg_high`; C39, `[H5]`).  The bias operator algebra and `bias_commute`
are in `LCSlopeA` (imported here; consumers import only this file).

**Paper.**  Appendix B, `sec:follow` (`sections/force.tex`): "Discarding histories with more than
a large constant times `b` marks removes a polynomial of degree at most `m ≤ b³` and uniform norm
`e^{-Ω(b)}`.  Bernstein's inequality at zero, applied separately to this tail and the remaining
polynomial of degree `O(b)`, gives slope `p + O(bε) + e^{-Ω(b)}` for the circuit. ... Thus the
slope inserts `x_s H_{u_s} Y_{v_s}ᵀ`.  Sum over `H ≠ I` and all `Y` including `I`, with weight
`1/N²`.  Using `(paulis)` twice gives `eq:slope`:
`E⟨Π_⊥ Σ ∑_{s marked} x_s (Φ_{R u_s} - I/N) Φ_{F v_s}⟩_{w_first} ≥ (1 - 1/N) p - O(bε) - e^{-Ω(b)}`."

**Plan.**  Tier C outline Part 5.3, row `LCSlope` (deps `LCMarks`, `LCBernstein`; LC
C38–C39, `[H4]`, `[H5]`; "split by mark count (FL-9)"), Part 3.3 (two-list rule), Part 6 X11,
Part 7 P33.  lower-bound outline C38, C39 (statements in 1.G, proofs in 2.D), FL-9, and §5.4
entry `LCSlope` (`bias_commute`, `Fmark_split`, `slope_fixed`, `slope_avg`).
lower-bound appendix outline `[H4]`, `[H5]`, FL27, and §5.4 entry `LAppSlope` (`slope_ge` =
`slope_fixed_high`, `eq_slope` = `slope_avg_high`).  Consumers: `LAppMarkScore` (`[H17]`),
`TCRegimeHigh`.

## Contents

* Polynomial split of `Fmark` (C38.2–C38.5):
  * `FmarkPoly`, `FmarkLowPoly`, `FmarkTailPoly : ℝ[X]` (`FmarkLowPoly_natDegree_le`,
    `FmarkPoly_eq_add`, `Fmark_eq_eval_FmarkPoly`, `FmarkTailPoly_eval_eq`,
    `FmarkTailPoly_eval_le`, **`Fmark_split`**, `FmarkTailPoly_deriv_le`);
  * `hasDerivAt_Fmark_zero` and `deriv_Fmark_zero` (the slope at `0` inserts `∑_s X̃_s`).
* **C38, `[H4]`**:
  * `C38 = 150` (`abbrev`, with `C38_eq`), `markCK_le_three`;
  * `abs_deriv_Fmark_sub_le` (two-sided bound from `bernstein_center` and `FmarkTailPoly_deriv_le`),
    **`slope_fixed`** (general parameters) and **`slope_fixed_high`** (two-list `HighParams`,
    `C38 = 150`).
* **C39, `[H5]` (`eq:slope`)**:
  * `markBotSigma S = Π_⊥ Σ = markCore S 0 0` (`markBotSigma_eq_markCore_zero`,
    `markBotSigma_isHermitian`), `markSignAt R L k s = Π^mark_s x_s` (`markSignAt_isHermitian`,
    `markSignAt_mul_self`);
  * `outDataLens`, `refDataLens`, and the canonical register layout `outRegs P S` on
    `OmegaOut P (Ref k) (Lab2 k) (Lab2 k)` (`out` = target data `F`, `ref` = reference data `R`,
    `slotIn s` = `u_s`, `slotOut s` = `v_s`);
  * `slopeOp P S = Π_⊥ Σ ∑_s Π^mark_s x_s (Φ_{R u_s} - N⁻¹) Φ_{F v_s}`;
  * `outRefOp_markCore_eq`, `lift_markXAt_eq`, `pauli_sum_markCore_markXAt`,
    `pauli_avg_deriv_Fmark`;
  * **`slope_sum`**, **`slope_sum_high`** (pointwise in `θ`);
  * `continuous_markW`, `continuous_slopeVal` (integrability on compact `Theta2 k`);
  * **`slope_avg`**, **`slope_avg_high`** (averaged over `haar2 k`).

## Conventions & Consumer Interface (`LAppMarkScore`)

* `outRegs P S` is an instance of `TC.Regs.cfg` (`TCRegisters`).  When `TCRegisterOps` is imported
  (as in `LAppMarkScore` via `LAppBellWords`), `(outRegs P S).op2 a b (bellProj (TC.Dat k))` is
  definitionally `(outRegs P S).bellAt a b`, so `slopeOp P S` directly exposes the Bell projectors
  `bellAt .ref (.slotIn s)` and `bellAt .out (.slotOut s)` used by `LAppBellWords.stack_gram_le`
  and `LAppBellWords.stack_gram_le_weighted`.
* At `τ = 0`, `markW P S p 0 H Y θ = markW P S p 0 0 0 θ` (`markW_tau_zero`), so `slope_sum` and
  `slope_avg` use `markW P S p 0 0 0 θ` as the `(H, Y)`-independent corrected output `w_first(θ)`.
* `C38 = 150` is an `abbrev`, matching `LCBernstein.C_B = 25`.

## Deviations from the plans

* **Sharper tail exponent `e^{-b}`.**  Because `1[𝒦 > K₀]` is idempotent and commutes with both
  `O` and `X̃_s`, C38.5 puts `1[𝒦 > K₀]` on both sides of the inner product, bounding
  `|F_>'(0)| ≤ P.countA · ‖1[𝒦 > K₀] v₀‖² ≤ P.countA · e^{-b}` directly (no square root).  Thus
  `slope_fixed`, `slope_avg` and their `_high` forms carry `Real.exp (-b)` instead of
  `Real.exp (-b / 2)` (strictly stronger for `b ≥ 0`, with `c = 1` in LApp `[H4]`/`[H5]`).
* **Two-list forms and pointwise `eq:slope`.**  As in `LCMarks`, general-parameter statements
  (`slope_fixed`, `slope_sum`, `slope_avg`, for any `p ∈ [0, 1]`, `1 ≤ b`, `countA · p ≤ δb`)
  come alongside their two-list `HighParams` specialisations (`slope_fixed_high`,
  `slope_sum_high`, `slope_avg_high`, with `C38 = 150` using `cs.δ ≤ 1 / 2`).  The pointwise
  version `slope_sum` / `slope_sum_high` (before integrating over `haar2 k`) is exported so
  `LAppMarkScore` can work pointwise in `θ` alongside `LAppMarkCount`.
* **No `H ≠ I` restriction in C38, and `k = 0` allowed.**  `slope_fixed` holds for every `H, Y`
  (including `H = 0`); `slope_sum` and `slope_avg` hold for every `k : ℕ` including `k = 0`
  (where both `1 - 1/4^0` and `slopeOp` vanish).

## Proof route

* `FmarkLowPoly_natDegree_le`: `Polynomial.natDegree_sum_le`, `Polynomial.natDegree_C_mul_X_pow_le`,
  and the filter condition `T.card ≤ K₀`.
* `FmarkPoly_eq_add`: split `markXProd T = (markLow K₀ + markTail K₀) * markXProd T`
  (`markLow_add_markTail`, `Matrix.one_mul`, `Matrix.add_mul`, `lift_add`, `Matrix.mul_add`,
  `Matrix.add_mulVec`, `dotProduct_add`, `Complex.add_re`, `map_add`, `add_mul`,
  `Finset.sum_add_distrib`), and drop terms with `K₀ < T.card` from the `markLow` sum using
  `markLow_mul_markXProd_of_lt`.
* `Fmark_eq_eval_FmarkPoly`: `Fmark`, `bias_commute`, `Matrix.star_mulVec`,
  `Matrix.dotProduct_mulVec`, `Matrix.vecMul_vecMul`, `lift_conjTranspose`, `biasAll_isHermitian`,
  `commute_outRefOp_lift_envProd`, `lift_mul`, `biasAll_mul_self hτ`, `Finset.sum_mul`,
  `Matrix.sum_mulVec`, `dotProduct_sum`, `Complex.re_sum`, `Polynomial.eval_finset_sum`.
* `FmarkTailPoly_eval_eq`: same computation with `markTail K₀` inserted, using
  `markTail_mul_self`, `markTail_isHermitian`, `commute_outRefOp_lift_markTail` and
  `commute_markTail_biasAll` to put one `lift (markTail K₀)` on each side of `O`.
* `FmarkTailPoly_eval_le`: from `FmarkTailPoly_eval_eq`, Cauchy–Schwarz (`|Re ⟨u, O u⟩| ≤
  ‖u‖ · ‖O u‖` via `Complex.abs_re_le_norm`, `norm_dotProduct_le` / `Finset.sum_mul_sq_le_sq_mul_sq`),
  `norm_outRefOp_mulVec_le`, `norm_markObs_le`, `markCount_tail`, `final_norm` (`boxA2_iso`,
  `boxB2_iso`), `basisInput_norm`.
* `FmarkTailPoly_deriv_le`: `(FmarkTailPoly … K₀).derivative.eval 0 = (FmarkTailPoly … K₀).coeff 1`
  is the sum over `T` with `T.card = 1`, i.e. singletons `{s}` (`markXProd_singleton`).  For
  `P.pattern s = true`, `lift (markXAt s) *ᵥ v₀ = 0` (`commute_markTail_markXAt`,
  `lift_markXAt_mulVec_final_eq_zero_of_pattern_true`).  For each of the `P.countA` remaining
  slots, move `markTail K₀` onto both sides (`markTail_mul_self`, `markTail_isHermitian`,
  `commute_outRefOp_lift_markTail`, `commute_markTail_markXAt`), apply Cauchy–Schwarz with
  `norm_outRefOp_mulVec_le`, `norm_markObs_le` and `norm_lift_markXAt_mulVec_le` to bound each
  term by `∑ ω, ‖(lift (markTail K₀) *ᵥ v₀) ω‖² ≤ Real.exp (-b)` (`markCount_tail` at `τ = 0`,
  `final_norm`, `basisInput_norm`).
* `deriv_Fmark_zero`: from `(hasDerivAt_Fmark_zero …).deriv`, the `coeff 1` of `FmarkPoly` is
  the sum over singletons `{s}` (`markXProd_singleton`); rewrite `markObs = markCorr * markCore *
  markCorrᴴ`, commute `outRefOp (markCorr S θ)` past `lift (markXAt s)`
  (`commute_outRefOp_lift_envProd`), fold `markW` and use `markW_tau_zero`.
* `abs_deriv_Fmark_sub_le`: put `G := FmarkLowPoly P S p H Y θ K₀ - C p * X` (`K₀ = markK0 δ b`).
  `G.natDegree ≤ max K₀ 1` (`FmarkLowPoly_natDegree_le`); on `[-1, 1]`, `|G.eval τ| ≤ 2ε + e^{-b}`
  from `Fmark_split` and `mark_circuit`.  `bernstein_center` gives
  `|G.derivative.eval 0| ≤ 25 * max K₀ 1 * (2ε + e^{-b})`.  Since
  `deriv Fmark 0 - p = G.derivative.eval 0 + (FmarkTailPoly … K₀).derivative.eval 0`
  (`hasDerivAt_Fmark_zero`, `FmarkPoly_eq_add`), conclude with `abs_add_le` and
  `FmarkTailPoly_deriv_le`.
* `outRefOp_markCore_eq`, `lift_markXAt_eq`: entrywise from `TC.Regs.cfg_op1_out`,
  `TC.Regs.cfg_op1_of_ne_out`, `TC.Regs.refEnv_op1_ref`, `TC.Regs.refEnv_op1_slotIn`,
  `TC.Regs.refEnv_op1_slotOut`, `TC.Sectors.lens_op`, `TC.Sectors.dataOp_eq_lens_op`,
  `TC.Sectors.pathProj_mul_unusedProj`, `outRefOp_apply`, `lift_apply`, `envProd_apply`.
* `pauli_sum_markCore_markXAt`: substitute `outRefOp_markCore_eq` and `lift_markXAt_eq`, commute
  `lift (markSignAt s)` past `op1 .ref _` and `op1 .out _` (`outRefOp` / `TC.Regs.op1_commute`),
  pull out `outRefOp (markBotSigma S)` and `lift (markSignAt s)`, apply `TC.Regs.op1_mul_op1`,
  `bell_sub_eq_pauli_sum'` (sum over `H ≠ 0`) and `bell_expansion` (sum over `Y`), and simplify
  `lift (markSignAt s) * ℛ.op2 .ref (.slotIn s) 1 = lift (markSignAt s)` (on marks, both `.ref`
  and `.slotIn s` are present).
* `pauli_avg_deriv_Fmark`: substitute `deriv_Fmark_zero`, pull real scalars and sums inside
  `Complex.re`, `Matrix.sum_mulVec`, `dotProduct_sum`, and apply `pauli_sum_markCore_markXAt`.
* `continuous_markW`: `continuous_boxA2`, `continuous_boxB2` (the entries of `final` are
  polynomials in the entries of the boxes, as in `Family.continuous_final`), and continuity of
  `markCorr` from `continuous_pair_get`.  `continuous_slopeVal`: finite sums of continuous
  functions (`fun_prop`).

Private helpers go in the namespace `Indefinite.LC.LCSlopeAux`.
-/

set_option autoImplicit false

open scoped Kronecker Matrix.Norms.L2Operator
open Matrix MeasureTheory Polynomial QIT

namespace Indefinite.LC

noncomputable section

/-! ### Polynomial expansion and split of `Fmark` (C38.2–C38.5) -/

section PolySplit

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

/-- The polynomial representing `F_{H,Y}(τ)` on `[-1, 1]` (C38.2):
`∑_T τ^{|T|} Re ⟨v₀, O (1 ⊗ ∏_{j ∈ T} X̃_j) v₀⟩`. -/
def FmarkPoly (p : ℝ) (H Y : PIdx k) (θ : Theta2 k) : ℝ[X] :=
  ∑ T : Finset (Fin P.L),
    Polynomial.C
      (star (final P (boxA2 S p 0 H Y θ) (boxB2 S θ) (basisInput S false)) ⬝ᵥ
        ((outRefOp P (Lab2 k) (Lab2 k) (markObs S H Y θ) *
          lift P (markXProd (Ref k) P.L k H Y T)) *ᵥ
          final P (boxA2 S p 0 H Y θ) (boxB2 S θ) (basisInput S false))).re *
    Polynomial.X ^ T.card

/-- The low-mark part `F_≤(τ)` of `F_{H,Y}(τ)` (C38.3): terms with `|T| ≤ K₀` projected onto
`1[𝒦 ≤ K₀]`, a real polynomial of degree at most `K₀`. -/
def FmarkLowPoly (p : ℝ) (H Y : PIdx k) (θ : Theta2 k) (K₀ : ℕ) : ℝ[X] :=
  ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin P.L) => T.card ≤ K₀),
    Polynomial.C
      (star (final P (boxA2 S p 0 H Y θ) (boxB2 S θ) (basisInput S false)) ⬝ᵥ
        ((outRefOp P (Lab2 k) (Lab2 k) (markObs S H Y θ) *
          lift P (markLow (Ref k) P.L k K₀ * markXProd (Ref k) P.L k H Y T)) *ᵥ
          final P (boxA2 S p 0 H Y θ) (boxB2 S θ) (basisInput S false))).re *
    Polynomial.X ^ T.card

/-- The high-mark tail `F_>(τ)` of `F_{H,Y}(τ)` (C38.3): projected onto `1[𝒦 > K₀]`. -/
def FmarkTailPoly (p : ℝ) (H Y : PIdx k) (θ : Theta2 k) (K₀ : ℕ) : ℝ[X] :=
  ∑ T : Finset (Fin P.L),
    Polynomial.C
      (star (final P (boxA2 S p 0 H Y θ) (boxB2 S θ) (basisInput S false)) ⬝ᵥ
        ((outRefOp P (Lab2 k) (Lab2 k) (markObs S H Y θ) *
          lift P (markTail (Ref k) P.L k K₀ * markXProd (Ref k) P.L k H Y T)) *ᵥ
          final P (boxA2 S p 0 H Y θ) (boxB2 S θ) (basisInput S false))).re *
    Polynomial.X ^ T.card

/-- `F_≤` has degree at most `K₀` (C38.3). -/
theorem FmarkLowPoly_natDegree_le (p : ℝ) (H Y : PIdx k) (θ : Theta2 k) (K₀ : ℕ) :
    (FmarkLowPoly P S p H Y θ K₀).natDegree ≤ K₀ := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le K₀, fun T hT => ?_⟩
  exact (Polynomial.natDegree_C_mul_X_pow_le _ T.card).trans (Finset.mem_filter.mp hT).2

namespace LCSlopeAux

private theorem lift_sum {ι : Type*} {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    (s : Finset ι) (f : ι → CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    lift P (∑ i ∈ s, f i) = ∑ i ∈ s, lift P (f i) := by
  ext ω ω'
  simp only [lift_apply, Matrix.sum_apply]
  split_ifs <;> simp

private theorem inner_mulVec_left {ι : Type*} [Fintype ι]
    (A B : CMatrix ι) (v w : ι → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (B *ᵥ w) = star v ⬝ᵥ ((Aᴴ * B) *ᵥ w) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

private theorem eval_deriv_zero_sum_card_one {L : ℕ} (c : Finset (Fin L) → ℝ) :
    (∑ T : Finset (Fin L), Polynomial.C (c T) * Polynomial.X ^ T.card).derivative.eval 0 =
      ∑ s : Fin L, c {s} := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp only [Nat.cast_zero, zero_add, mul_one, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_zero]
  have hfilt : ∑ T : Finset (Fin L), (if 1 = T.card then c T else 0) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin L) => T.card = 1), c T := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun T _ => by simp [eq_comm]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun s _ => ({s} : Finset (Fin L))) ?_ ?_ ?_ ?_
  · intro s _
    simp
  · intro s₁ _ s₂ _ h
    exact Finset.singleton_injective h
  · intro T hT
    obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2
    exact ⟨s, Finset.mem_univ s, rfl⟩
  · intro _ _; rfl

private theorem abs_re_dotProduct_le_of_sq_le {ι : Type*} [Fintype ι]
    {u w : ι → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∑ i, ‖u i‖ ^ 2 ≤ B) (hw : ∑ i, ‖w i‖ ^ 2 ≤ B) :
    |(star u ⬝ᵥ w).re| ≤ B := by
  have h1 : |(star u ⬝ᵥ w).re| ≤ ‖star u ⬝ᵥ w‖ := Complex.abs_re_le_norm _
  have h2 : ‖star u ⬝ᵥ w‖ ≤ ∑ i, ‖u i‖ * ‖w i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp
  have h3 : (∑ i, ‖u i‖ * ‖w i‖) ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) * (∑ i, ‖w i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖w i‖)
  have hsq : |(star u ⬝ᵥ w).re| ^ 2 ≤ B ^ 2 := by
    calc |(star u ⬝ᵥ w).re| ^ 2
        ≤ (∑ i, ‖u i‖ * ‖w i‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) 2
      _ ≤ (∑ i, ‖u i‖ ^ 2) * (∑ i, ‖w i‖ ^ 2) := h3
      _ ≤ B * B := mul_le_mul hu hw (Finset.sum_nonneg fun _ _ => sq_nonneg _) hB
      _ = B ^ 2 := by ring
  nlinarith [abs_nonneg (star u ⬝ᵥ w).re]

private theorem re_ofReal_pow_mul (τ : ℝ) (n : ℕ) (z : ℂ) :
    ((τ : ℂ) ^ n * z).re = τ ^ n * z.re := by
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]

private theorem markTail_mul_markXProd_sum_eval {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (p : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : PIdx k) (θ : Theta2 k)
    (M : CMatrix (Ref k × TC.Env P.L (Lab2 k ⊕ Lab2 k))) :
    (∑ T : Finset (Fin P.L),
      Polynomial.C
        (star (final P (boxA2 S p 0 H Y θ) (boxB2 S θ) (basisInput S false)) ⬝ᵥ
          ((outRefOp P (Lab2 k) (Lab2 k) (markObs S H Y θ) *
            lift P (M * markXProd (Ref k) P.L k H Y T)) *ᵥ
            final P (boxA2 S p 0 H Y θ) (boxB2 S θ) (basisInput S false))).re *
      Polynomial.X ^ T.card).eval τ =
    (star (final P (boxA2 S p 0 H Y θ) (boxB2 S θ) (basisInput S false)) ⬝ᵥ
      ((outRefOp P (Lab2 k) (Lab2 k) (markObs S H Y θ) *
        lift P (M * (biasAll (Ref k) P.L k τ H Y * biasAll (Ref k) P.L k τ H Y))) *ᵥ
        final P (boxA2 S p 0 H Y θ) (boxB2 S θ) (basisInput S false))).re := by
  rw [biasAll_mul_self _ _ _ hτ H Y, Finset.mul_sum, lift_sum, Finset.mul_sum,
    Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Matrix.mul_smul, lift_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    re_ofReal_pow_mul, mul_comm]

end LCSlopeAux

/-- `F = F_≤ + F_>` as polynomials (using `1[𝒦 ≤ K₀] + 1[𝒦 > K₀] = 1` and the vanishing of
`1[𝒦 ≤ K₀] ∏_{j ∈ T} X̃_j` for `|T| > K₀`). -/
theorem FmarkPoly_eq_add (p : ℝ) (H Y : PIdx k) (θ : Theta2 k) (K₀ : ℕ) :
    FmarkPoly P S p H Y θ = FmarkLowPoly P S p H Y θ K₀ + FmarkTailPoly P S p H Y θ K₀ := by
  unfold FmarkPoly FmarkLowPoly FmarkTailPoly
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hT : T.card ≤ K₀
  · rw [if_pos hT, ← add_mul, ← map_add, ← Complex.add_re, ← dotProduct_add,
      ← Matrix.add_mulVec, ← Matrix.mul_add, ← lift_add, ← add_mul,
      markLow_add_markTail, Matrix.one_mul]
  · rw [if_neg hT, zero_add]
    have hlt : K₀ < T.card := Nat.lt_of_not_ge hT
    have h1 : markTail (Ref k) P.L k K₀ * markXProd (Ref k) P.L k H Y T =
        markXProd (Ref k) P.L k H Y T := by
      have h := congrArg (· * markXProd (Ref k) P.L k H Y T)
        (markLow_add_markTail (Ref k) P.L k K₀)
      dsimp only at h
      rw [Matrix.add_mul, Matrix.one_mul, markLow_mul_markXProd_of_lt _ _ _ H Y hlt, zero_add] at h
      exact h
    rw [h1]

/-- On `[-1, 1]`, the mark test `F_{H,Y}(τ)` coincides with the polynomial `FmarkPoly` (C38.2). -/
theorem Fmark_eq_eval_FmarkPoly (p : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : PIdx k)
    (θ : Theta2 k) : Fmark P S p τ H Y θ = (FmarkPoly P S p H Y θ).eval τ := by
  have heq := LCSlopeAux.markTail_mul_markXProd_sum_eval P S p hτ H Y θ 1
  simp only [Matrix.one_mul] at heq
  rw [FmarkPoly, heq, Fmark, bias_commute P S p τ H Y θ (basisInput S false)]
  congr 1
  rw [Matrix.mulVec_mulVec, LCSlopeAux.inner_mulVec_left,
    lift_conjTranspose, (biasAll_isHermitian _ _ _ τ H Y).eq,
    ← Matrix.mul_assoc, ← (commute_outRefOp_lift_biasAll P _ τ H Y).eq,
    Matrix.mul_assoc, ← lift_mul]

/-- On `[-1, 1]`, the tail polynomial evaluates to `Re ⟨1[𝒦 > K₀] v(τ), O 1[𝒦 > K₀] v(τ)⟩`
(C38.3). -/
theorem FmarkTailPoly_eval_eq (p : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : PIdx k)
    (θ : Theta2 k) (K₀ : ℕ) :
    (FmarkTailPoly P S p H Y θ K₀).eval τ =
      (star (lift P (markTail (Ref k) P.L k K₀) *ᵥ
            final P (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false)) ⬝ᵥ
        (outRefOp P (Lab2 k) (Lab2 k) (markObs S H Y θ) *ᵥ
          (lift P (markTail (Ref k) P.L k K₀) *ᵥ
            final P (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false)))).re := by
  rw [FmarkTailPoly, LCSlopeAux.markTail_mul_markXProd_sum_eval P S p hτ H Y θ,
    bias_commute P S p τ H Y θ (basisInput S false)]
  congr 1
  set v₀ := final P (boxA2 S p 0 H Y θ) (boxB2 S θ) (basisInput S false)
  set Q := biasAll (Ref k) P.L k τ H Y
  set M := markTail (Ref k) P.L k K₀
  set O := outRefOp P (Lab2 k) (Lab2 k) (markObs S H Y θ)
  have hM : Mᴴ = M := (markTail_isHermitian (Ref k) P.L k K₀).eq
  have hQ : Qᴴ = Q := (biasAll_isHermitian (Ref k) P.L k τ H Y).eq
  have hcommOM : O * lift P M = lift P M * O := (commute_outRefOp_lift_markTail P _ K₀).eq
  have hcommOQ : O * lift P Q = lift P Q * O := (commute_outRefOp_lift_biasAll P _ τ H Y).eq
  have hcommMQ : M * Q = Q * M := (commute_markTail_biasAll (Ref k) P.L k τ H Y K₀).eq
  have hMM : M * M = M := markTail_mul_self (Ref k) P.L k K₀
  have hLHS : O * lift P (M * (Q * Q)) = lift P Q * lift P M * O * lift P M * lift P Q := by
    have hMQ : lift P M * lift P Q = lift P Q * lift P M * lift P M := by
      calc lift P M * lift P Q
          = lift P (M * Q) := (lift_mul P M Q).symm
        _ = lift P (Q * (M * M)) := by rw [hcommMQ, hMM]
        _ = lift P Q * lift P M * lift P M := by rw [lift_mul, lift_mul, Matrix.mul_assoc]
    calc O * lift P (M * (Q * Q))
        = O * (lift P M * lift P Q * lift P Q) := by rw [lift_mul, lift_mul, Matrix.mul_assoc]
      _ = lift P M * O * lift P Q * lift P Q := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcommOM]
      _ = lift P M * lift P Q * O * lift P Q := by
            rw [Matrix.mul_assoc (lift P M), hcommOQ, ← Matrix.mul_assoc]
      _ = lift P Q * lift P M * (lift P M * O) * lift P Q := by
            rw [hMQ]; simp only [Matrix.mul_assoc]
      _ = lift P Q * lift P M * O * lift P M * lift P Q := by
            rw [← hcommOM]; simp only [Matrix.mul_assoc]
  rw [hLHS]
  symm
  calc star (lift P M *ᵥ (lift P Q *ᵥ v₀)) ⬝ᵥ (O *ᵥ (lift P M *ᵥ (lift P Q *ᵥ v₀)))
      = star (lift P Q *ᵥ v₀) ⬝ᵥ (((lift P M)ᴴ * O * lift P M) *ᵥ (lift P Q *ᵥ v₀)) := by
          rw [LCSlopeAux.inner_mulVec_left, Matrix.mulVec_mulVec]
    _ = star v₀ ⬝ᵥ (((lift P Q)ᴴ * ((lift P M)ᴴ * O * lift P M) * lift P Q) *ᵥ v₀) := by
          rw [LCSlopeAux.inner_mulVec_left, Matrix.mulVec_mulVec]
    _ = star v₀ ⬝ᵥ ((lift P Q * lift P M * O * lift P M * lift P Q) *ᵥ v₀) := by
          rw [lift_conjTranspose, lift_conjTranspose, hM, hQ]
          simp only [Matrix.mul_assoc]

/-- Uniform tail bound on `[-1, 1]` (C38.3): `|F_>(τ)| ≤ e^{-b}` for `b ≥ 1` and
`#A-slots · p ≤ δb`. -/
theorem FmarkTailPoly_eval_le {p τ δ b : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : PIdx k) (θ : Theta2 k) (hb : 1 ≤ b)
    (hmp : (P.countA : ℝ) * p ≤ δ * b) :
    |(FmarkTailPoly P S p H Y θ (markK0 δ b)).eval τ| ≤ Real.exp (-b) := by
  rw [FmarkTailPoly_eval_eq P S p hτ H Y θ]
  set u := lift P (markTail (Ref k) P.L k (markK0 δ b)) *ᵥ
    final P (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false)
  have hnorm_v : ∑ ω, ‖final P (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) ω‖ ^ 2 = 1 := by
    rw [final_norm P _ _ (boxA2_iso S hp hτ H Y θ) (boxB2_iso S θ), basisInput_norm]
  have hu : ∑ ω, ‖u ω‖ ^ 2 ≤ Real.exp (-b) := by
    have h := markCount_tail P S hp hτ H Y θ hb hmp (basisInput S false)
    rwa [hnorm_v, mul_one] at h
  have hw : ∑ ω, ‖(outRefOp P (Lab2 k) (Lab2 k) (markObs S H Y θ) *ᵥ u) ω‖ ^ 2 ≤
      Real.exp (-b) := by
    have h1 := norm_outRefOp_mulVec_le P (markObs S H Y θ) u
    have hO : ‖markObs S H Y θ‖ ^ 2 ≤ 1 := by
      have hn := norm_markObs_le S H Y θ
      nlinarith [norm_nonneg (markObs S H Y θ)]
    have h2 : ‖markObs S H Y θ‖ ^ 2 * ∑ ω, ‖u ω‖ ^ 2 ≤ 1 * Real.exp (-b) :=
      mul_le_mul hO hu (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
    linarith
  exact LCSlopeAux.abs_re_dotProduct_le_of_sq_le (Real.exp_pos _).le hu hw

/-- **C38.3, splitting `Fmark` by the mark count** (plan: `Fmark_split`): on `[-1, 1]`,
`F_{H,Y} = F_≤ + F_>`, where `F_≤` is a real polynomial of degree at most `K₀ = markK0 δ b` and
`|F_>(τ)| ≤ e^{-b}`. -/
theorem Fmark_split {p δ b : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : PIdx k) (θ : Theta2 k)
    (hb : 1 ≤ b) (hmp : (P.countA : ℝ) * p ≤ δ * b) :
    (FmarkLowPoly P S p H Y θ (markK0 δ b)).natDegree ≤ markK0 δ b ∧
    (∀ τ ∈ Set.Icc (-1 : ℝ) 1,
      Fmark P S p τ H Y θ =
        (FmarkLowPoly P S p H Y θ (markK0 δ b)).eval τ +
          (FmarkTailPoly P S p H Y θ (markK0 δ b)).eval τ) ∧
    (∀ τ ∈ Set.Icc (-1 : ℝ) 1,
      |(FmarkTailPoly P S p H Y θ (markK0 δ b)).eval τ| ≤ Real.exp (-b)) := by
  refine ⟨FmarkLowPoly_natDegree_le P S p H Y θ _, fun τ hτ => ?_, fun τ hτ =>
    FmarkTailPoly_eval_le P S hp hτ H Y θ hb hmp⟩
  rw [Fmark_eq_eval_FmarkPoly P S p hτ H Y θ, FmarkPoly_eq_add P S p H Y θ (markK0 δ b),
    Polynomial.eval_add]

/-- **C38.5, tail derivative bound** (sharpened): `|F_>'(0)| ≤ #A-slots · e^{-b}` for `b ≥ 1`
and `#A-slots · p ≤ δb`. -/
theorem FmarkTailPoly_deriv_le {p δ b : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : PIdx k)
    (θ : Theta2 k) (hb : 1 ≤ b) (hmp : (P.countA : ℝ) * p ≤ δ * b) :
    |(FmarkTailPoly P S p H Y θ (markK0 δ b)).derivative.eval 0| ≤
      (P.countA : ℝ) * Real.exp (-b) := by
  rw [FmarkTailPoly, LCSlopeAux.eval_deriv_zero_sum_card_one]
  set K₀ := markK0 δ b
  set v₀ := final P (boxA2 S p 0 H Y θ) (boxB2 S θ) (basisInput S false)
  set M := markTail (Ref k) P.L k K₀
  set O := outRefOp P (Lab2 k) (Lab2 k) (markObs S H Y θ)
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hnorm_v : ∑ ω, ‖v₀ ω‖ ^ 2 = 1 := by
    rw [final_norm P _ _ (boxA2_iso S hp h0 H Y θ) (boxB2_iso S θ), basisInput_norm]
  have hu : ∑ ω, ‖(lift P M *ᵥ v₀) ω‖ ^ 2 ≤ Real.exp (-b) := by
    have h := markCount_tail P S hp h0 H Y θ hb hmp (basisInput S false)
    rwa [hnorm_v, mul_one] at h
  have hO : ‖markObs S H Y θ‖ ^ 2 ≤ 1 := by
    have hn := norm_markObs_le S H Y θ
    nlinarith [norm_nonneg (markObs S H Y θ)]
  calc |∑ s : Fin P.L, (star v₀ ⬝ᵥ
          ((O * lift P (M * markXProd (Ref k) P.L k H Y {s})) *ᵥ v₀)).re|
      ≤ ∑ s : Fin P.L, |(star v₀ ⬝ᵥ
          ((O * lift P (M * markXProd (Ref k) P.L k H Y {s})) *ᵥ v₀)).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : Fin P.L, if P.pattern s = false then Real.exp (-b) else 0 := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [markXProd_singleton]
        cases hs : P.pattern s with
        | true =>
          simp only [Bool.true_eq_false, ↓reduceIte]
          have hzero : lift P (markXAt (Ref k) P.L k H Y s) *ᵥ v₀ = 0 :=
            lift_markXAt_mulVec_final_eq_zero_of_pattern_true P _ _ _ H Y hs
          rw [lift_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hzero,
            Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero, Complex.zero_re, abs_zero]
        | false =>
          simp only [↓reduceIte]
          have hcommOM : O * lift P M = lift P M * O :=
            (commute_outRefOp_lift_markTail P _ K₀).eq
          have hcommMX : M * markXAt (Ref k) P.L k H Y s = markXAt (Ref k) P.L k H Y s * M :=
            (commute_markTail_markXAt (Ref k) P.L k H Y s K₀).eq
          have hMM : M * M = M := markTail_mul_self (Ref k) P.L k K₀
          have hM : Mᴴ = M := (markTail_isHermitian (Ref k) P.L k K₀).eq
          have hrew : star v₀ ⬝ᵥ ((O * lift P (M * markXAt (Ref k) P.L k H Y s)) *ᵥ v₀) =
              star (lift P M *ᵥ v₀) ⬝ᵥ
                (O *ᵥ (lift P (markXAt (Ref k) P.L k H Y s) *ᵥ (lift P M *ᵥ v₀))) := by
            have hmat : O * lift P (M * markXAt (Ref k) P.L k H Y s) =
                (lift P M)ᴴ * (O * lift P (markXAt (Ref k) P.L k H Y s) * lift P M) := by
              calc O * lift P (M * markXAt (Ref k) P.L k H Y s)
                  = O * lift P (M * (M * markXAt (Ref k) P.L k H Y s)) := by
                      rw [← Matrix.mul_assoc M M, hMM]
                _ = O * (lift P M * lift P (markXAt (Ref k) P.L k H Y s) * lift P M) := by
                      rw [hcommMX, lift_mul, lift_mul, Matrix.mul_assoc]
                _ = (lift P M)ᴴ * (O * lift P (markXAt (Ref k) P.L k H Y s) * lift P M) := by
                      rw [lift_conjTranspose, hM]
                      calc O * (lift P M * lift P (markXAt (Ref k) P.L k H Y s) * lift P M)
                          = (O * lift P M) * (lift P (markXAt (Ref k) P.L k H Y s) * lift P M) := by
                              simp only [Matrix.mul_assoc]
                        _ = (lift P M * O) * (lift P (markXAt (Ref k) P.L k H Y s) * lift P M) := by
                              rw [hcommOM]
                        _ = lift P M * (O * lift P (markXAt (Ref k) P.L k H Y s) * lift P M) := by
                              simp only [Matrix.mul_assoc]
            symm
            calc star (lift P M *ᵥ v₀) ⬝ᵥ
                    (O *ᵥ (lift P (markXAt (Ref k) P.L k H Y s) *ᵥ (lift P M *ᵥ v₀)))
                = star (lift P M *ᵥ v₀) ⬝ᵥ
                    ((O * lift P (markXAt (Ref k) P.L k H Y s) * lift P M) *ᵥ v₀) := by
                    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
              _ = star v₀ ⬝ᵥ
                    (((lift P M)ᴴ * (O * lift P (markXAt (Ref k) P.L k H Y s) * lift P M)) *ᵥ v₀) :=
                    LCSlopeAux.inner_mulVec_left _ _ _ _
              _ = star v₀ ⬝ᵥ ((O * lift P (M * markXAt (Ref k) P.L k H Y s)) *ᵥ v₀) := by
                    rw [← hmat]
          rw [hrew]
          have hw : ∑ ω, ‖(O *ᵥ (lift P (markXAt (Ref k) P.L k H Y s) *ᵥ
              (lift P M *ᵥ v₀))) ω‖ ^ 2 ≤ Real.exp (-b) := by
            calc ∑ ω, ‖(O *ᵥ (lift P (markXAt (Ref k) P.L k H Y s) *ᵥ
                    (lift P M *ᵥ v₀))) ω‖ ^ 2
                ≤ ‖markObs S H Y θ‖ ^ 2 *
                    ∑ ω, ‖(lift P (markXAt (Ref k) P.L k H Y s) *ᵥ (lift P M *ᵥ v₀)) ω‖ ^ 2 :=
                  norm_outRefOp_mulVec_le P _ _
              _ ≤ 1 * ∑ ω, ‖(lift P M *ᵥ v₀) ω‖ ^ 2 :=
                  mul_le_mul hO (norm_lift_markXAt_mulVec_le P H Y s _)
                    (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
              _ ≤ Real.exp (-b) := by linarith
          exact LCSlopeAux.abs_re_dotProduct_le_of_sq_le (Real.exp_pos _).le hu hw
    _ = (P.countA : ℝ) * Real.exp (-b) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rfl

/-- `F_{H,Y}` is differentiable at `τ = 0` with derivative `(FmarkPoly)'(0)`. -/
theorem hasDerivAt_Fmark_zero (p : ℝ) (H Y : PIdx k) (θ : Theta2 k) :
    HasDerivAt (fun τ => Fmark P S p τ H Y θ) ((FmarkPoly P S p H Y θ).derivative.eval 0) 0 := by
  have hev : (fun τ => Fmark P S p τ H Y θ) =ᶠ[nhds (0 : ℝ)]
      fun τ => (FmarkPoly P S p H Y θ).eval τ :=
    Filter.eventually_of_mem
      (Filter.mem_of_superset (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
        Set.Ioo_subset_Icc_self)
      fun τ hτ => Fmark_eq_eval_FmarkPoly P S p hτ H Y θ
  exact ((FmarkPoly P S p H Y θ).hasDerivAt 0).congr_of_eventuallyEq hev

/-- **C39.1, explicit slope at `τ = 0`**:
`F_{H,Y}'(0) = ∑_s Re ⟨w_first(0), (Π_⊥ Σ Hᵀ_R Y_F ⊗ X̃_s) w_first(0)⟩`, where
`w_first(0) = markW P S p 0 0 0 θ` does not depend on `(H, Y)`. -/
theorem deriv_Fmark_zero (p : ℝ) (H Y : PIdx k) (θ : Theta2 k) :
    deriv (fun τ => Fmark P S p τ H Y θ) 0 =
      ∑ s : Fin P.L,
        (star (markW P S p 0 0 0 θ) ⬝ᵥ
          ((outRefOp P (Lab2 k) (Lab2 k) (markCore S H Y) *
            lift P (markXAt (Ref k) P.L k H Y s)) *ᵥ
            markW P S p 0 0 0 θ)).re := by
  rw [(hasDerivAt_Fmark_zero P S p H Y θ).deriv, FmarkPoly,
    LCSlopeAux.eval_deriv_zero_sum_card_one]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [markXProd_singleton, ← markW_tau_zero P S p H Y 0 0 θ, markW]
  congr 1
  set v₀ := final P (boxA2 S p 0 H Y θ) (boxB2 S θ) (basisInput S false)
  set C := outRefOp P (Lab2 k) (Lab2 k) (markCorr S θ)
  set T := outRefOp P (Lab2 k) (Lab2 k) (markCore S H Y) * lift P (markXAt (Ref k) P.L k H Y s)
  have hobs : outRefOp P (Lab2 k) (Lab2 k) (markObs S H Y θ) *
      lift P (markXAt (Ref k) P.L k H Y s) = C * T * Cᴴ := by
    calc outRefOp P (Lab2 k) (Lab2 k) (markObs S H Y θ) *
            lift P (markXAt (Ref k) P.L k H Y s)
        = C * outRefOp P (Lab2 k) (Lab2 k) (markCore S H Y) *
            (Cᴴ * lift P (markXAt (Ref k) P.L k H Y s)) := by
            simp only [C, markObs, ← outRefOp_mul, outRefOp_conjTranspose, Matrix.mul_assoc]
      _ = C * outRefOp P (Lab2 k) (Lab2 k) (markCore S H Y) *
            (lift P (markXAt (Ref k) P.L k H Y s) * Cᴴ) := by
            rw [show Cᴴ = outRefOp P (Lab2 k) (Lab2 k) (markCorr S θ)ᴴ from
              outRefOp_conjTranspose P (markCorr S θ),
              (commute_outRefOp_lift_markXAt P _ H Y s).eq]
      _ = C * T * Cᴴ := by simp only [T, Matrix.mul_assoc]
  calc star v₀ ⬝ᵥ ((outRefOp P (Lab2 k) (Lab2 k) (markObs S H Y θ) *
          lift P (markXAt (Ref k) P.L k H Y s)) *ᵥ v₀)
      = star v₀ ⬝ᵥ ((C * (T * Cᴴ)) *ᵥ v₀) := by rw [hobs, Matrix.mul_assoc]
    _ = star v₀ ⬝ᵥ (((Cᴴ)ᴴ * (T * Cᴴ)) *ᵥ v₀) := by rw [Matrix.conjTranspose_conjTranspose]
    _ = star (Cᴴ *ᵥ v₀) ⬝ᵥ ((T * Cᴴ) *ᵥ v₀) := (LCSlopeAux.inner_mulVec_left Cᴴ (T * Cᴴ) v₀ v₀).symm
    _ = star (Cᴴ *ᵥ v₀) ⬝ᵥ (T *ᵥ (Cᴴ *ᵥ v₀)) := by rw [Matrix.mulVec_mulVec]

end PolySplit

/-! ### C38: the slope for fixed `(H, Y)` (`[H4]`) -/

section SlopeFixed

/-- The absolute slope constant `C₃₈ = 150` of C38/C39 (with `C_B = 25` from `LCBernstein` and
`markCK δ ≤ 3` for `δ ≤ 1 / 2`: `25 · 3 · 2 = 150`, `25 · 3 + 1 = 76 ≤ 150`). -/
abbrev C38 : ℝ := 150

theorem C38_eq : C38 = 150 := rfl

/-- For `δ ≤ 1 / 2` (as in `TC.HighConsts`), the mark cut-off multiplier `C_K = ⌈(e - 1) δ⌉ + 2`
is at most `3`. -/
theorem markCK_le_three {δ : ℝ} (hδ : δ ≤ 1 / 2) : markCK δ ≤ 3 := by
  have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have he0 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp 1]
  have hle : (Real.exp 1 - 1) * δ ≤ 1 := by nlinarith
  have hceil : ⌈(Real.exp 1 - 1) * δ⌉ ≤ (1 : ℤ) := Int.ceil_le.mpr (by exact_mod_cast hle)
  have hceilR : ((⌈(Real.exp 1 - 1) * δ⌉ : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hceil
  unfold markCK
  linarith

variable {k D : ℕ}

/-- **C38, two-sided slope bound** (`[H4]`): for every protocol with `ErrLE P ε`,
`|F_{H,Y}'(0) - p| ≤ 25 · max K₀ 1 · (2ε + e^{-b}) + #A-slots · e^{-b}` (from
`LCBernstein.bernstein_center` on `F_≤ - p X` and `FmarkTailPoly_deriv_le`). -/
theorem abs_deriv_Fmark_sub_le [NeZero D] {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (S : TC.Sectors k D) {ε p δ b : ℝ} (hP : P.ErrLE ε) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (H Y : PIdx k) (θ : Theta2 k) (hb : 1 ≤ b) (hmp : (P.countA : ℝ) * p ≤ δ * b) :
    |deriv (fun τ => Fmark P S p τ H Y θ) 0 - p| ≤
      25 * ((max (markK0 δ b) 1 : ℕ) : ℝ) * (2 * ε + Real.exp (-b)) +
        (P.countA : ℝ) * Real.exp (-b) := by
  set K₀ := markK0 δ b
  set G : ℝ[X] := FmarkLowPoly P S p H Y θ K₀ - Polynomial.C p * Polynomial.X
  have hsplit := Fmark_split P S hp H Y θ hb hmp
  have hdeg : G.natDegree ≤ max K₀ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact hsplit.1.trans (le_max_left _ _)
    · exact (Polynomial.natDegree_C_mul_le p _).trans (Polynomial.natDegree_X_le.trans (le_max_right _ _))
  have hbound : ∀ τ ∈ Set.Icc (-1 : ℝ) 1, |G.eval τ| ≤ 2 * ε + Real.exp (-b) := by
    intro τ hτ
    have hGe : G.eval τ =
        (Fmark P S p τ H Y θ - p * τ) - (FmarkTailPoly P S p H Y θ K₀).eval τ := by
      simp only [G, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linarith [hsplit.2.1 τ hτ]
    rw [hGe]
    calc |(Fmark P S p τ H Y θ - p * τ) - (FmarkTailPoly P S p H Y θ K₀).eval τ|
        ≤ |Fmark P S p τ H Y θ - p * τ| + |(FmarkTailPoly P S p H Y θ K₀).eval τ| :=
          abs_sub _ _
      _ ≤ 2 * ε + Real.exp (-b) := add_le_add (mark_circuit S hP hp hτ H Y θ) (hsplit.2.2 τ hτ)
  have hB : |G.derivative.eval 0| ≤
      25 * ((max K₀ 1 : ℕ) : ℝ) * (2 * ε + Real.exp (-b)) := by
    have h := bernstein_center G hdeg hbound
    rw [max_eq_left (le_max_right K₀ 1)] at h
    exact_mod_cast h
  have hder : deriv (fun τ => Fmark P S p τ H Y θ) 0 - p =
      G.derivative.eval 0 + (FmarkTailPoly P S p H Y θ K₀).derivative.eval 0 := by
    rw [(hasDerivAt_Fmark_zero P S p H Y θ).deriv, FmarkPoly_eq_add P S p H Y θ K₀]
    simp only [G, Polynomial.derivative_add, Polynomial.derivative_sub,
      Polynomial.derivative_C_mul_X, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C]
    ring
  rw [hder]
  calc |G.derivative.eval 0 + (FmarkTailPoly P S p H Y θ K₀).derivative.eval 0|
      ≤ |G.derivative.eval 0| + |(FmarkTailPoly P S p H Y θ K₀).derivative.eval 0| :=
        abs_add_le _ _
    _ ≤ 25 * ((max K₀ 1 : ℕ) : ℝ) * (2 * ε + Real.exp (-b)) +
          (P.countA : ℝ) * Real.exp (-b) :=
        add_le_add hB (FmarkTailPoly_deriv_le P S hp H Y θ hb hmp)

/-- **C38, slope for fixed `(H, Y)`** (plan: `slope_fixed`, `[H4]`):
`p - 25 · max K₀ 1 · (2ε + e^{-b}) - #A-slots · e^{-b} ≤ F_{H,Y}'(0)`. -/
theorem slope_fixed [NeZero D] {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (S : TC.Sectors k D) {ε p δ b : ℝ} (hP : P.ErrLE ε) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (H Y : PIdx k) (θ : Theta2 k) (hb : 1 ≤ b) (hmp : (P.countA : ℝ) * p ≤ δ * b) :
    p - 25 * ((max (markK0 δ b) 1 : ℕ) : ℝ) * (2 * ε + Real.exp (-b)) -
        (P.countA : ℝ) * Real.exp (-b) ≤
      deriv (fun τ => Fmark P S p τ H Y θ) 0 := by
  linarith [(abs_sub_le_iff.mp (abs_deriv_Fmark_sub_le S hP hp H Y θ hb hmp)).2]

namespace LCSlopeAux

/-- Combining the general slope error with `HighParams` (`δ ≤ 1 / 2`, `1 ≤ b`, `#A ≤ m ≤ b³`):
`25 · max K₀ 1 · (2ε + e^{-b}) + #A · e^{-b} ≤ C38 · (bε + b³ e^{-b})`. -/
theorem high_error_le {cs : TC.HighConsts} {k : ℕ} (HP : TC.HighParams cs k) {cA : ℕ}
    (hcA : cA ≤ HP.m) {ε : ℝ} (hε : 0 ≤ ε) :
    25 * ((max (markK0 cs.δ HP.b) 1 : ℕ) : ℝ) * (2 * ε + Real.exp (-HP.b)) +
        (cA : ℝ) * Real.exp (-HP.b) ≤
      C38 * (HP.b * ε + HP.b ^ 3 * Real.exp (-HP.b)) := by
  have hb1 : 1 ≤ HP.b := HP.one_le_b
  have hb0 : 0 ≤ HP.b := HP.b_pos.le
  have hexp : 0 ≤ Real.exp (-HP.b) := (Real.exp_pos _).le
  have hK0 : (markK0 cs.δ HP.b : ℝ) ≤ 3 * HP.b :=
    (markK0_le cs.δ_pos.le hb0).trans
      (mul_le_mul_of_nonneg_right (markCK_le_three cs.δ_le_half) hb0)
  have hmax : ((max (markK0 cs.δ HP.b) 1 : ℕ) : ℝ) ≤ 3 * HP.b := by
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le hK0 (by linarith)
  have hcA' : (cA : ℝ) ≤ HP.b ^ 3 :=
    (Nat.cast_le.mpr hcA).trans HP.m_le_b_cube
  have hb2 : 1 ≤ HP.b ^ 2 := by nlinarith
  have hb3 : HP.b ≤ HP.b ^ 3 := by
    calc HP.b = HP.b * 1 := (mul_one _).symm
      _ ≤ HP.b * HP.b ^ 2 := mul_le_mul_of_nonneg_left hb2 hb0
      _ = HP.b ^ 3 := by ring
  have h1 : 25 * ((max (markK0 cs.δ HP.b) 1 : ℕ) : ℝ) * (2 * ε + Real.exp (-HP.b)) ≤
      25 * (3 * HP.b) * (2 * ε + Real.exp (-HP.b)) := by
    nlinarith
  have h2 : (cA : ℝ) * Real.exp (-HP.b) ≤ HP.b ^ 3 * Real.exp (-HP.b) :=
    mul_le_mul_of_nonneg_right hcA' hexp
  have h3 : HP.b * Real.exp (-HP.b) ≤ HP.b ^ 3 * Real.exp (-HP.b) :=
    mul_le_mul_of_nonneg_right hb3 hexp
  rw [C38_eq]
  nlinarith

end LCSlopeAux

/-- **C38 / `[H4]`, two-list `HighParams` form** (LApp `slope_ge`): with `p = δ/(βb)` and
`#A-slots ≤ HP.m`, `p - 150 (bε + b³ e^{-b}) ≤ F_{H,Y}'(0)` for every `H, Y, θ`. -/
theorem slope_fixed_high [NeZero D] {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {mB : ℕ} (hc : P.CountLE HP.m mB)
    (S : TC.Sectors k D) {ε : ℝ} (hP : P.ErrLE ε) (H Y : PIdx k) (θ : Theta2 k) :
    HP.p - C38 * (HP.b * ε + HP.b ^ 3 * Real.exp (-HP.b)) ≤
      deriv (fun τ => Fmark P S HP.p τ H Y θ) 0 := by
  have h1 : (P.countA : ℝ) ≤ HP.m := by exact_mod_cast hc.countA_le
  have hmp : (P.countA : ℝ) * HP.p ≤ cs.δ * HP.b :=
    (mul_le_mul_of_nonneg_right h1 HP.p_pos.le).trans
      (HP.mp_le.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) cs.δ_pos.le))
  have hsf := slope_fixed S hP (highP_mem_Icc HP) H Y θ HP.one_le_b hmp
  have herr := LCSlopeAux.high_error_le HP hc.countA_le hP.nonneg
  linarith

/-- **C38, two-sided slope bound (pointwise in `(H, Y, θ)`, family-local in `τ`)**: same as
`abs_deriv_Fmark_sub_le` from the error bound on `(boxA2 S p τ H Y θ, boxB2 S θ)` for
`τ ∈ [-1, 1]`. -/
theorem abs_deriv_Fmark_sub_le_of_error [NeZero D]
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (S : TC.Sectors k D) {ε p δ b : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : PIdx k) (θ : Theta2 k)
    (hP : ∀ (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1),
      P.error (TC.krausOf (boxA2 S p τ H Y θ)) (TC.krausOf (boxB2 S θ))
        (TC.krausOf_complete (boxA2_iso S hp hτ H Y θ))
        (TC.krausOf_complete (boxB2_iso S θ)) ≤ ε)
    (hb : 1 ≤ b) (hmp : (P.countA : ℝ) * p ≤ δ * b) :
    |deriv (fun τ => Fmark P S p τ H Y θ) 0 - p| ≤
      25 * ((max (markK0 δ b) 1 : ℕ) : ℝ) * (2 * ε + Real.exp (-b)) +
        (P.countA : ℝ) * Real.exp (-b) := by
  set K₀ := markK0 δ b
  set G : ℝ[X] := FmarkLowPoly P S p H Y θ K₀ - Polynomial.C p * Polynomial.X
  have hsplit := Fmark_split P S hp H Y θ hb hmp
  have hdeg : G.natDegree ≤ max K₀ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact hsplit.1.trans (le_max_left _ _)
    · exact (Polynomial.natDegree_C_mul_le p _).trans (Polynomial.natDegree_X_le.trans (le_max_right _ _))
  have hbound : ∀ τ ∈ Set.Icc (-1 : ℝ) 1, |G.eval τ| ≤ 2 * ε + Real.exp (-b) := by
    intro τ hτ
    have hGe : G.eval τ =
        (Fmark P S p τ H Y θ - p * τ) - (FmarkTailPoly P S p H Y θ K₀).eval τ := by
      simp only [G, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linarith [hsplit.2.1 τ hτ]
    rw [hGe]
    calc |(Fmark P S p τ H Y θ - p * τ) - (FmarkTailPoly P S p H Y θ K₀).eval τ|
        ≤ |Fmark P S p τ H Y θ - p * τ| + |(FmarkTailPoly P S p H Y θ K₀).eval τ| :=
          abs_sub _ _
      _ ≤ 2 * ε + Real.exp (-b) :=
          add_le_add (mark_circuit_of_error S hp hτ H Y θ (hP τ hτ)) (hsplit.2.2 τ hτ)
  have hB : |G.derivative.eval 0| ≤
      25 * ((max K₀ 1 : ℕ) : ℝ) * (2 * ε + Real.exp (-b)) := by
    have h := bernstein_center G hdeg hbound
    rw [max_eq_left (le_max_right K₀ 1)] at h
    exact_mod_cast h
  have hder : deriv (fun τ => Fmark P S p τ H Y θ) 0 - p =
      G.derivative.eval 0 + (FmarkTailPoly P S p H Y θ K₀).derivative.eval 0 := by
    rw [(hasDerivAt_Fmark_zero P S p H Y θ).deriv, FmarkPoly_eq_add P S p H Y θ K₀]
    simp only [G, Polynomial.derivative_add, Polynomial.derivative_sub,
      Polynomial.derivative_C_mul_X, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C]
    ring
  rw [hder]
  calc |G.derivative.eval 0 + (FmarkTailPoly P S p H Y θ K₀).derivative.eval 0|
      ≤ |G.derivative.eval 0| + |(FmarkTailPoly P S p H Y θ K₀).derivative.eval 0| :=
        abs_add_le _ _
    _ ≤ 25 * ((max K₀ 1 : ℕ) : ℝ) * (2 * ε + Real.exp (-b)) +
          (P.countA : ℝ) * Real.exp (-b) :=
        add_le_add hB (FmarkTailPoly_deriv_le P S hp H Y θ hb hmp)

/-- **C38, slope for fixed `(H, Y)` (family-local in `τ`)**: same as `slope_fixed` from the error
bound on `(boxA2 S p τ H Y θ, boxB2 S θ)` for `τ ∈ [-1, 1]`. -/
theorem slope_fixed_of_error [NeZero D] {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (S : TC.Sectors k D) {ε p δ b : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (H Y : PIdx k) (θ : Theta2 k)
    (hP : ∀ (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1),
      P.error (TC.krausOf (boxA2 S p τ H Y θ)) (TC.krausOf (boxB2 S θ))
        (TC.krausOf_complete (boxA2_iso S hp hτ H Y θ))
        (TC.krausOf_complete (boxB2_iso S θ)) ≤ ε)
    (hb : 1 ≤ b) (hmp : (P.countA : ℝ) * p ≤ δ * b) :
    p - 25 * ((max (markK0 δ b) 1 : ℕ) : ℝ) * (2 * ε + Real.exp (-b)) -
        (P.countA : ℝ) * Real.exp (-b) ≤
      deriv (fun τ => Fmark P S p τ H Y θ) 0 := by
  linarith [(abs_sub_le_iff.mp (abs_deriv_Fmark_sub_le_of_error S hp H Y θ hP hb hmp)).2]

/-- **C38 / `[H4]`, two-list `HighParams` form (family-local in `τ`)**: same as `slope_fixed_high`
from the error bound on `(boxA2 S HP.p τ H Y θ, boxB2 S θ)` for `τ ∈ [-1, 1]`. -/
theorem slope_fixed_high_of_error [NeZero D] {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {mB : ℕ} (hc : P.CountLE HP.m mB)
    (S : TC.Sectors k D) {ε : ℝ} (H Y : PIdx k) (θ : Theta2 k)
    (hP : ∀ (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1),
      P.error (TC.krausOf (boxA2 S HP.p τ H Y θ)) (TC.krausOf (boxB2 S θ))
        (TC.krausOf_complete (boxA2_iso S (highP_mem_Icc HP) hτ H Y θ))
        (TC.krausOf_complete (boxB2_iso S θ)) ≤ ε) :
    HP.p - C38 * (HP.b * ε + HP.b ^ 3 * Real.exp (-HP.b)) ≤
      deriv (fun τ => Fmark P S HP.p τ H Y θ) 0 := by
  have h1 : (P.countA : ℝ) ≤ HP.m := by exact_mod_cast hc.countA_le
  have hmp : (P.countA : ℝ) * HP.p ≤ cs.δ * HP.b :=
    (mul_le_mul_of_nonneg_right h1 HP.p_pos.le).trans
      (HP.mp_le.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) cs.δ_pos.le))
  have hsf := slope_fixed_of_error S (highP_mem_Icc HP) H Y θ hP HP.one_le_b hmp
  have hε : 0 ≤ ε := nonneg_of_error_le (hP 0 ⟨by norm_num, by norm_num⟩)
  have herr := LCSlopeAux.high_error_le HP hc.countA_le hε
  linarith

end SlopeFixed

/-! ### C39: Pauli averaging and Haar averaging (`eq:slope`, `[H5]`) -/

section SlopeAvg

variable {k D : ℕ}

/-- `Π_⊥ Σ` on output ⊗ reference: `Π_⊥ Z_h` on the target (both controls) and `Z_{h'}` on the
qubit reference (`markCore S 0 0`). -/
def markBotSigma (S : TC.Sectors k D) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  ((1 : CMatrix (Fin 2)) ⊗ₖ (S.pathProj TC.Path.bot * S.Zh)) ⊗ₖ
    ((1 : CMatrix (Fin 2)) ⊗ₖ ((1 : CMatrix (TC.Dat k)) ⊗ₖ (!![1, 0; 0, -1] : CMatrix (Fin 2))))

theorem markBotSigma_eq_markCore_zero (S : TC.Sectors k D) :
    markBotSigma S = markCore S 0 0 := by
  simp [markBotSigma, markCore]

theorem markBotSigma_isHermitian (S : TC.Sectors k D) : (markBotSigma S).IsHermitian := by
  rw [markBotSigma_eq_markCore_zero]
  exact markCore_isHermitian S 0 0

/-- `Π^mark_s x_s` on `R × Env`: diagonal, equals the flip sign `(-1)^f` when register `s` holds
a mark `some (inl (mark f u v))` of `A`, and `0` elsewhere. -/
def markSignAt (R : Type) [DecidableEq R] (L k : ℕ) (s : Fin L) :
    CMatrix (R × TC.Env L (Lab2 k ⊕ Lab2 k)) :=
  Matrix.diagonal fun q =>
    match q.2 s with
    | some (Sum.inl (.mark f _ _)) => (flowSign f : ℂ)
    | _ => 0

theorem markSignAt_isHermitian (R : Type) [DecidableEq R] (L k : ℕ) (s : Fin L) :
    (markSignAt R L k s).IsHermitian := by
  show (markSignAt R L k s)ᴴ = markSignAt R L k s
  rw [markSignAt, Matrix.diagonal_conjTranspose]
  congr 1
  funext q
  simp only [Pi.star_apply]
  cases h : q.2 s with
  | none => simp
  | some x =>
    cases x with
    | inl l =>
      cases l with
      | mark f u v => simp [Complex.conj_ofReal]
      | _ => simp
    | inr _ => simp

theorem markSignAt_mul_self (R : Type) [Fintype R] [DecidableEq R] (L k : ℕ) (s : Fin L) :
    markSignAt R L k s * markSignAt R L k s = markProjAt R L k s := by
  rw [markSignAt, markProjAt, Matrix.diagonal_mul_diagonal]
  congr 1
  funext q
  cases h : q.2 s with
  | none => simp [isMarkReg]
  | some x =>
    cases x with
    | inl l =>
      cases l with
      | mark f u v =>
        simp only [isMarkReg, Lab2.isMark, if_true]
        exact_mod_cast flowSign_mul_self f
      | _ => simp [isMarkReg, Lab2.isMark]
    | inr _ => simp [isMarkReg]

/-- The output data lens `F` on `(control × target) × junk`: reads/writes the data of the target
via `S.lens` (absent on the unused levels). -/
def outDataLens {Junk : Type*} (S : TC.Sectors k D) :
    TC.Lens ((Fin 2 × Fin D) × Junk) (TC.Dat k) :=
  (S.lens.snd (α := Fin 2)).fst (β := Junk)

/-- The reference data lens `R` on `Ref k = Fin 2 × Dat k × Fin 2`. -/
def refDataLens (k : ℕ) : TC.Lens (Ref k) (TC.Dat k) :=
  ((TC.Lens.whole : TC.Lens (TC.Dat k) (TC.Dat k)).fst (β := Fin 2)).snd (α := Fin 2)

/-- **The canonical register layout on the regime-2 purified output**
`OmegaOut P (Ref k) (Lab2 k) (Lab2 k)`: `out` is the target data `F`, `ref` is the reference data
`R`, `slotIn s` is `u_s` and `slotOut s` is `v_s`.  With `TCRegisterOps`,
`(outRegs P S).op2 a b (bellProj (TC.Dat k))` is definitionally `(outRegs P S).bellAt a b`. -/
def outRegs (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D) :
    TC.Regs (OmegaOut P (Ref k) (Lab2 k) (Lab2 k)) P.L k :=
  TC.Regs.cfg (outDataLens S) (refDataLens k)
    (S.lens_lawful.snd.fst) (TC.Lens.Lawful.whole.fst.snd)

/-- **The operator of `eq:slope`** (C39, `[H5]`):
`Π_⊥ Σ ∑_s Π^mark_s x_s (Φ_{R u_s} - I/N) Φ_{F v_s}` on `OmegaOut P (Ref k) (Lab2 k) (Lab2 k)`. -/
def slopeOp (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D) :
    CMatrix (OmegaOut P (Ref k) (Lab2 k) (Lab2 k)) :=
  outRefOp P (Lab2 k) (Lab2 k) (markBotSigma S) *
    ∑ s : Fin P.L, lift P (markSignAt (Ref k) P.L k s) *
      ((outRegs P S).op2 .ref (.slotIn s) (bellProj (TC.Dat k)) - (4 ^ k : ℂ)⁻¹ • 1) *
      (outRegs P S).op2 .out (.slotOut s) (bellProj (TC.Dat k))

namespace LCSlopeAux

private def markSignReg (k : ℕ) : CMatrix (Option (Lab2 k ⊕ Lab2 k)) :=
  Matrix.diagonal fun c =>
    match c with
    | some (Sum.inl (.mark f _ _)) => (flowSign f : ℂ)
    | _ => 0

private theorem markSignAt_eq_envProd (R : Type) [DecidableEq R] (L k : ℕ) (s : Fin L) :
    markSignAt R L k s = envProd R L fun i => if i = s then markSignReg k else 1 := by
  ext ⟨r, κ⟩ ⟨r', κ'⟩
  rw [markSignAt, Matrix.diagonal_apply, envProd_apply]
  by_cases hr : r = r'
  · subst hr
    simp only [↓reduceIte, Prod.mk.injEq, true_and]
    by_cases hκ : κ = κ'
    · subst hκ
      rw [if_pos rfl, Finset.prod_eq_single s]
      · simp [markSignReg]
      · intro i _ hi; simp [hi]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    · rw [if_neg hκ]
      have ⟨j, hj⟩ : ∃ j, κ j ≠ κ' j := by
        by_contra hall; push Not at hall; exact hκ (funext hall)
      symm
      refine Finset.prod_eq_zero (f := fun i => (if i = s then markSignReg k else 1) (κ i) (κ' i))
        (Finset.mem_univ j) ?_
      by_cases hjs : j = s
      · subst hjs; simp [markSignReg, hj]
      · simp [hjs, Matrix.one_apply_ne hj]
  · simp [hr]

private theorem lens_pi_op_eq_envProd {R : Type} [DecidableEq R] {L : ℕ} {V Lab : Type}
    [DecidableEq V] [DecidableEq Lab] (s : Fin L) (ℓ : TC.Lens (Option Lab) V) (A : CMatrix V) :
    (1 : CMatrix R) ⊗ₖ (TC.Lens.pi s ℓ).op A =
      envProd R L fun i => if i = s then ℓ.op A else 1 := by
  ext ⟨r, κ⟩ ⟨r', κ'⟩
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply, envProd_apply]
  by_cases hr : r = r'
  · subst hr
    simp only [↓reduceIte, one_mul, TC.Lens.op_apply]
    by_cases hall : ∀ i : Fin L, i ≠ s → κ i = κ' i
    · rw [Finset.prod_eq_single s]
      · simp only [↓reduceIte]
        have hlink : (TC.Lens.pi s ℓ).link κ κ' = ℓ.link (κ s) (κ' s) := by
          cases h1 : ℓ.get (κ s) with
          | none =>
            rw [TC.Lens.link_of_get_left_eq_none h1,
              TC.Lens.link_of_get_left_eq_none (show (TC.Lens.pi s ℓ).get κ = none from h1)]
          | some v =>
            cases h2 : ℓ.get (κ' s) with
            | none =>
              rw [TC.Lens.link_of_get_right_eq_none h2,
                TC.Lens.link_of_get_right_eq_none (show (TC.Lens.pi s ℓ).get κ' = none from h2)]
            | some v' =>
              rw [TC.Lens.link_of_get h1 h2]
              by_cases hset : ℓ.set (κ s) v' = κ' s
              · have hset' : (TC.Lens.pi s ℓ).set κ v' = κ' := by
                  funext i
                  by_cases hi : i = s
                  · subst hi; simp [TC.Lens.pi, hset]
                  · show Function.update κ s _ i = κ' i
                    rw [Function.update_of_ne hi, hall i hi]
                rw [TC.Lens.link_of_get (show (TC.Lens.pi s ℓ).get κ = some v from h1)
                  (show (TC.Lens.pi s ℓ).get κ' = some v' from h2), if_pos hset, if_pos hset']
              · have hset' : (TC.Lens.pi s ℓ).set κ v' ≠ κ' := fun heq => hset (by
                  have := congrFun heq s
                  simpa [TC.Lens.pi] using this)
                rw [TC.Lens.link_of_get (show (TC.Lens.pi s ℓ).get κ = some v from h1)
                  (show (TC.Lens.pi s ℓ).get κ' = some v' from h2), if_neg hset, if_neg hset']
        rw [hlink]
        rfl
      · intro i _ hi; simp [hi, Matrix.one_apply, hall i hi]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    · push Not at hall
      obtain ⟨i, hi, hne⟩ := hall
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, Matrix.one_apply_ne hne])]
      cases h1 : ℓ.get (κ s) with
      | none => rw [TC.Lens.link_of_get_left_eq_none (show (TC.Lens.pi s ℓ).get κ = none from h1)]; rfl
      | some v =>
        cases h2 : ℓ.get (κ' s) with
        | none => rw [TC.Lens.link_of_get_right_eq_none (show (TC.Lens.pi s ℓ).get κ' = none from h2)]; rfl
        | some v' =>
          have hset' : (TC.Lens.pi s ℓ).set κ v' ≠ κ' := fun heq => hne (by
            have := congrFun heq i
            simpa [TC.Lens.pi, Function.update_of_ne hi] using this)
          rw [TC.Lens.link_of_get (show (TC.Lens.pi s ℓ).get κ = some v from h1)
            (show (TC.Lens.pi s ℓ).get κ' = some v' from h2), if_neg hset']; rfl
  · simp [hr]

private theorem outRegs_op1_ref_eq (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (A : CMatrix (TC.Dat k)) :
    (outRegs P S).op1 .ref A =
      outRefOp P (Lab2 k) (Lab2 k)
        ((1 : CMatrix (Fin 2 × Fin D)) ⊗ₖ
          ((1 : CMatrix (Fin 2)) ⊗ₖ (A ⊗ₖ (1 : CMatrix (Fin 2))))) := by
  rw [outRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp), TC.Regs.refEnv_op1_ref]
  have hrL : (refDataLens k).op A = (1 : CMatrix (Fin 2)) ⊗ₖ (A ⊗ₖ (1 : CMatrix (Fin 2))) := by
    rw [refDataLens, TC.Lens.op_snd, TC.Lens.op_fst, TC.Lens.op_whole]
  rw [hrL]
  ext ⟨⟨o, z⟩, r, κ⟩ ⟨⟨o', z'⟩, r', κ'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, outRefOp_apply, Prod.mk.injEq]
  by_cases hz : z = z' <;> by_cases hκ : κ = κ' <;> by_cases ho : o = o' <;> simp [hz, hκ, ho]

private theorem outRegs_op1_out_eq (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (A : CMatrix (TC.Dat k)) :
    (outRegs P S).op1 .out A =
      outRefOp P (Lab2 k) (Lab2 k)
        (((1 : CMatrix (Fin 2)) ⊗ₖ S.lens.op A) ⊗ₖ (1 : CMatrix (Ref k))) := by
  rw [outRegs, TC.Regs.cfg_op1_out]
  have hoL : (outDataLens (Junk := P.Junk) S).op A =
      ((1 : CMatrix (Fin 2)) ⊗ₖ S.lens.op A) ⊗ₖ (1 : CMatrix P.Junk) := by
    rw [outDataLens, TC.Lens.op_fst, TC.Lens.op_snd]
  rw [hoL]
  ext ⟨⟨o, z⟩, r, κ⟩ ⟨⟨o', z'⟩, r', κ'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, outRefOp_apply, Prod.mk.injEq]
  by_cases hz : z = z' <;> by_cases hκ : κ = κ' <;> by_cases hr : r = r' <;> simp [hz, hκ, hr]

private theorem outRegs_op1_slotIn_eq (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (s : Fin P.L) (A : CMatrix (TC.Dat k)) :
    (outRegs P S).op1 (.slotIn s) A =
      lift P (envProd (Ref k) P.L fun i =>
        if i = s then ((TC.HasData.inField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option).op A
        else 1) := by
  rw [outRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp), TC.Regs.refEnv_op1_slotIn]
  show lift P ((1 : CMatrix (Ref k)) ⊗ₖ (TC.slotInLens s).op A) = _
  rw [TC.slotInLens, lens_pi_op_eq_envProd]

private theorem outRegs_op1_slotOut_eq (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (s : Fin P.L) (A : CMatrix (TC.Dat k)) :
    (outRegs P S).op1 (.slotOut s) A =
      lift P (envProd (Ref k) P.L fun i =>
        if i = s then ((TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option).op A
        else 1) := by
  rw [outRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp), TC.Regs.refEnv_op1_slotOut]
  show lift P ((1 : CMatrix (Ref k)) ⊗ₖ (TC.slotOutLens s).op A) = _
  rw [TC.slotOutLens, lens_pi_op_eq_envProd]

private theorem inField_option_op_mark_left (A : CMatrix (TC.Dat k)) (f : Fin 2)
    (u v : TC.Dat k) (c' : Option (Lab2 k ⊕ Lab2 k)) :
    ((TC.HasData.inField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option).op A
      (some (Sum.inl (.mark f u v))) c' =
      match c' with
      | some (Sum.inl (.mark f' u' v')) => if f = f' ∧ v = v' then A u u' else 0
      | _ => 0 := by
  rcases c' with _ | (l' | l')
  · rfl
  · cases l' with
    | mark f' u' v' =>
      by_cases hf : f = f'
      · subst hf
        by_cases hv : v = v'
        · subst hv
          simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
            TC.HasData.inField, Lab2.uField]
        · simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
            TC.HasData.inField, Lab2.uField, hv]
      · simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
          TC.HasData.inField, Lab2.uField, hf]
    | ord _ _ _ =>
      simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
        TC.HasData.inField, Lab2.uField]
    | bot =>
      simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
        TC.HasData.inField, Lab2.uField]
    | unused =>
      simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
        TC.HasData.inField, Lab2.uField]
  · cases l' <;> simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
      TC.HasData.inField, Lab2.uField]

private theorem outField_option_op_mark_left (A : CMatrix (TC.Dat k)) (f : Fin 2)
    (u v : TC.Dat k) (c' : Option (Lab2 k ⊕ Lab2 k)) :
    ((TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option).op A
      (some (Sum.inl (.mark f u v))) c' =
      match c' with
      | some (Sum.inl (.mark f' u' v')) => if f = f' ∧ u = u' then A v v' else 0
      | _ => 0 := by
  rcases c' with _ | (l' | l')
  · rfl
  · cases l' with
    | mark f' u' v' =>
      by_cases hf : f = f'
      · subst hf
        by_cases hu : u = u'
        · subst hu
          simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
            TC.HasData.outField, Lab2.vField]
        · simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
            TC.HasData.outField, Lab2.vField, hu]
      · simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
          TC.HasData.outField, Lab2.vField, hf]
    | ord _ _ _ =>
      simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
        TC.HasData.outField, Lab2.vField]
    | bot =>
      simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
        TC.HasData.outField, Lab2.vField]
    | unused =>
      simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
        TC.HasData.outField, Lab2.vField]
  · cases l' <;> simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
      TC.HasData.outField, Lab2.vField]

private theorem markXReg_eq_mul (H Y : PIdx k) :
    markXReg H Y =
      markSignReg k *
        ((TC.HasData.inField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option).op (pauli H) *
        ((TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option).op (pauli Y)ᵀ := by
  ext c c'
  rw [markSignReg, Matrix.mul_assoc, Matrix.diagonal_mul]
  rcases c with _ | (l | l)
  · simp [markXReg]
  · cases l with
    | mark f u v =>
      rw [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_sum_type]
      rw [inField_option_op_mark_left (pauli H) f u v none]
      have hinr : ∀ l'' : Lab2 k,
          ((TC.HasData.inField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option).op (pauli H)
            (some (Sum.inl (.mark f u v))) (some (Sum.inr l'')) = 0 :=
        fun l'' => inField_option_op_mark_left (pauli H) f u v (some (Sum.inr l''))
      simp only [hinr, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
      rcases c' with _ | (l' | l')
      · have h0 : ∀ l'' : Lab2 k,
            ((TC.HasData.inField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option).op (pauli H)
              (some (Sum.inl (.mark f u v))) (some (Sum.inl l'')) *
            ((TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option).op (pauli Y)ᵀ
              (some (Sum.inl l'')) none = 0 := fun l'' => by
          rw [inField_option_op_mark_left]
          cases l'' with
          | mark f'' u'' v'' => simp [outField_option_op_mark_left]
          | _ => simp
        simp [h0, markXReg]
      · cases l' with
        | mark f' u' v' =>
          have hsum_eq : ∑ l'' : Lab2 k,
              ((TC.HasData.inField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option).op (pauli H)
                (some (Sum.inl (.mark f u v))) (some (Sum.inl l'')) *
              ((TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option).op (pauli Y)ᵀ
                (some (Sum.inl l'')) (some (Sum.inl (.mark f' u' v'))) =
              if f = f' then pauli H u u' * (pauli Y)ᵀ v v' else 0 := by
            rw [Finset.sum_eq_single (Lab2.mark f u' v)]
            · rw [inField_option_op_mark_left, outField_option_op_mark_left]
              simp
            · intro l'' _ hl''
              rw [inField_option_op_mark_left]
              cases l'' with
              | mark f'' u'' v'' =>
                by_cases hf : f = f''
                · subst hf
                  by_cases hv : v = v''
                  · subst hv
                    have hu : u' ≠ u'' := fun hu => hl'' (by subst hu; rfl)
                    rw [outField_option_op_mark_left]
                    simp [Ne.symm hu]
                  · simp [hv]
                · simp [hf]
              | ord _ _ _ => simp
              | bot => simp
              | unused => simp
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum_eq]
          simp only [markXReg, Matrix.of_apply, markX]
          split_ifs <;> simp
        | ord f' u' v' =>
          have h0 : ∀ l'' : Lab2 k,
              ((TC.HasData.inField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option).op (pauli H)
                (some (Sum.inl (.mark f u v))) (some (Sum.inl l'')) *
              ((TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option).op (pauli Y)ᵀ
                (some (Sum.inl l'')) (some (Sum.inl (.ord f' u' v'))) = 0 := fun l'' => by
            rw [inField_option_op_mark_left]
            cases l'' with
            | mark f'' u'' v'' => simp [outField_option_op_mark_left]
            | _ => simp
          simp [h0, markXReg, markX]
        | bot =>
          have h0 : ∀ l'' : Lab2 k,
              ((TC.HasData.inField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option).op (pauli H)
                (some (Sum.inl (.mark f u v))) (some (Sum.inl l'')) *
              ((TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option).op (pauli Y)ᵀ
                (some (Sum.inl l'')) (some (Sum.inl .bot)) = 0 := fun l'' => by
            rw [inField_option_op_mark_left]
            cases l'' with
            | mark f'' u'' v'' => simp [outField_option_op_mark_left]
            | _ => simp
          simp [h0, markXReg, markX]
        | unused =>
          have h0 : ∀ l'' : Lab2 k,
              ((TC.HasData.inField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option).op (pauli H)
                (some (Sum.inl (.mark f u v))) (some (Sum.inl l'')) *
              ((TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option).op (pauli Y)ᵀ
                (some (Sum.inl l'')) (some (Sum.inl .unused)) = 0 := fun l'' => by
            rw [inField_option_op_mark_left]
            cases l'' with
            | mark f'' u'' v'' => simp [outField_option_op_mark_left]
            | _ => simp
          simp [h0, markXReg, markX]
      · have h0 : ∀ l'' : Lab2 k,
            ((TC.HasData.inField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option).op (pauli H)
              (some (Sum.inl (.mark f u v))) (some (Sum.inl l'')) *
            ((TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option).op (pauli Y)ᵀ
              (some (Sum.inl l'')) (some (Sum.inr l')) = 0 := fun l'' => by
          rw [inField_option_op_mark_left]
          cases l'' with
          | mark f'' u'' v'' => simp [outField_option_op_mark_left]
          | _ => simp
        simp [h0, markXReg]
    | ord _ _ _ => rcases c' with _ | (l' | l') <;> simp [markXReg, markX]
    | bot => rcases c' with _ | (l' | l') <;> simp [markXReg, markX]
    | unused => rcases c' with _ | (l' | l') <;> simp [markXReg, markX]
  · simp [markXReg]

end LCSlopeAux

/-- Factoring `markCore S H Y` in `outRegs P S`:
`Π_⊥ Σ Hᵀ_R Y_F = (Π_⊥ Σ) Hᵀ_R Y_F`. -/
theorem outRefOp_markCore_eq (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (H Y : PIdx k) :
    outRefOp P (Lab2 k) (Lab2 k) (markCore S H Y) =
      outRefOp P (Lab2 k) (Lab2 k) (markBotSigma S) *
        (outRegs P S).op1 .ref (pauli H)ᵀ * (outRegs P S).op1 .out (pauli Y) := by
  rw [LCSlopeAux.outRegs_op1_ref_eq, LCSlopeAux.outRegs_op1_out_eq, outRefOp_mul, outRefOp_mul]
  congr 1
  simp only [markBotSigma, markCore, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  congr 2
  rw [S.dataOp_eq_lens_op, mul_add]
  have h0 : S.pathProj TC.Path.bot * S.Zh * S.unusedProj = 0 := by
    rw [Matrix.mul_assoc, show S.Zh = S.qubitOp !![1, 0; 0, -1] from rfl,
      (S.commute_qubitOp_unusedProj _).eq, ← Matrix.mul_assoc,
      S.pathProj_mul_unusedProj, Matrix.zero_mul]
  rw [h0, add_zero]

/-- Factoring `X̃_s` in `outRegs P S`:
`Π^mark_s x_s H_{u_s} Yᵀ_{v_s} = (Π^mark_s x_s) H_{u_s} Yᵀ_{v_s}`. -/
theorem lift_markXAt_eq (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (H Y : PIdx k) (s : Fin P.L) :
    lift P (markXAt (Ref k) P.L k H Y s) =
      lift P (markSignAt (Ref k) P.L k s) *
        (outRegs P S).op1 (.slotIn s) (pauli H) *
        (outRegs P S).op1 (.slotOut s) (pauli Y)ᵀ := by
  rw [LCSlopeAux.markSignAt_eq_envProd, LCSlopeAux.outRegs_op1_slotIn_eq,
    LCSlopeAux.outRegs_op1_slotOut_eq, ← lift_mul, ← lift_mul, envProd_mul, envProd_mul, markXAt]
  refine congrArg (fun f => lift P (envProd (Ref k) P.L f)) ?_
  funext j
  by_cases hj : j = s
  · subst hj
    simp only [↓reduceIte, LCSlopeAux.markXReg_eq_mul]
  · simp [hj]

/-- **C39.2, Pauli sum identity**: summing `(Π_⊥ Σ Hᵀ_R Y_F) (∑_s X̃_s)` over `H ≠ I` and all `Y`
with weight `N⁻²` gives `slopeOp P S` (using `eq:paulis` twice). -/
theorem pauli_sum_markCore_markXAt (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) :
    ((4 ^ k : ℂ)⁻¹ * (4 ^ k : ℂ)⁻¹) •
        ∑ H ∈ Finset.univ.erase (0 : PIdx k), ∑ Y : PIdx k, ∑ s : Fin P.L,
          outRefOp P (Lab2 k) (Lab2 k) (markCore S H Y) *
            lift P (markXAt (Ref k) P.L k H Y s) =
      slopeOp P S := by
  set ℛ := outRegs P S
  have hterm : ∀ (H Y : PIdx k) (s : Fin P.L),
      outRefOp P (Lab2 k) (Lab2 k) (markCore S H Y) * lift P (markXAt (Ref k) P.L k H Y s) =
        outRefOp P (Lab2 k) (Lab2 k) (markBotSigma S) *
          (lift P (markSignAt (Ref k) P.L k s) *
            ℛ.op2 .ref (.slotIn s) ((pauli H)ᵀ ⊗ₖ pauli H) *
            ℛ.op2 .out (.slotOut s) (pauli Y ⊗ₖ (pauli Y)ᵀ)) := by
    intro H Y s
    rw [outRefOp_markCore_eq P S H Y, lift_markXAt_eq P S H Y s]
    have hc1 : ℛ.op1 .out (pauli Y) * lift P (markSignAt (Ref k) P.L k s) =
        lift P (markSignAt (Ref k) P.L k s) * ℛ.op1 .out (pauli Y) := by
      rw [LCSlopeAux.outRegs_op1_out_eq, LCSlopeAux.markSignAt_eq_envProd]
      exact (commute_outRefOp_lift_envProd P _ _).eq
    have hc2 : ℛ.op1 .ref (pauli H)ᵀ * lift P (markSignAt (Ref k) P.L k s) =
        lift P (markSignAt (Ref k) P.L k s) * ℛ.op1 .ref (pauli H)ᵀ := by
      rw [LCSlopeAux.outRegs_op1_ref_eq, LCSlopeAux.markSignAt_eq_envProd]
      exact (commute_outRefOp_lift_envProd P _ _).eq
    have hc3 : ℛ.op1 .out (pauli Y) * ℛ.op1 (.slotIn s) (pauli H) =
        ℛ.op1 (.slotIn s) (pauli H) * ℛ.op1 .out (pauli Y) :=
      (ℛ.op1_commute (by simp) _ _).eq
    rw [← ℛ.op1_mul_op1 (by simp) (pauli H)ᵀ (pauli H),
      ← ℛ.op1_mul_op1 (by simp) (pauli Y) (pauli Y)ᵀ]
    calc (outRefOp P (Lab2 k) (Lab2 k) (markBotSigma S) * ℛ.op1 .ref (pauli H)ᵀ *
            ℛ.op1 .out (pauli Y)) *
          (lift P (markSignAt (Ref k) P.L k s) * ℛ.op1 (.slotIn s) (pauli H) *
            ℛ.op1 (.slotOut s) (pauli Y)ᵀ)
        = outRefOp P (Lab2 k) (Lab2 k) (markBotSigma S) *
            (ℛ.op1 .ref (pauli H)ᵀ * (ℛ.op1 .out (pauli Y) * lift P (markSignAt (Ref k) P.L k s)) *
              ℛ.op1 (.slotIn s) (pauli H) * ℛ.op1 (.slotOut s) (pauli Y)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = outRefOp P (Lab2 k) (Lab2 k) (markBotSigma S) *
            ((ℛ.op1 .ref (pauli H)ᵀ * lift P (markSignAt (Ref k) P.L k s)) *
              (ℛ.op1 .out (pauli Y) * ℛ.op1 (.slotIn s) (pauli H)) *
              ℛ.op1 (.slotOut s) (pauli Y)ᵀ) := by
          rw [hc1]; simp only [Matrix.mul_assoc]
      _ = outRefOp P (Lab2 k) (Lab2 k) (markBotSigma S) *
            (lift P (markSignAt (Ref k) P.L k s) *
              (ℛ.op1 .ref (pauli H)ᵀ * ℛ.op1 (.slotIn s) (pauli H)) *
              (ℛ.op1 .out (pauli Y) * ℛ.op1 (.slotOut s) (pauli Y)ᵀ)) := by
          rw [hc2, hc3]; simp only [Matrix.mul_assoc]
  have hpres : ∀ s : Fin P.L,
      lift P (markSignAt (Ref k) P.L k s) * ℛ.op2 .ref (.slotIn s) 1 =
        lift P (markSignAt (Ref k) P.L k s) := by
    intro s
    have h1 : ℛ.op1 .ref 1 = 1 := by
      rw [LCSlopeAux.outRegs_op1_ref_eq]
      simp only [Matrix.one_kronecker_one]
      ext ω ω'
      simp only [outRefOp_apply, Matrix.one_apply]
      obtain ⟨⟨o, z⟩, r, κ⟩ := ω
      obtain ⟨⟨o', z'⟩, r', κ'⟩ := ω'
      simp only [Prod.mk.injEq]
      by_cases hz : z = z' <;> by_cases hκ : κ = κ' <;> by_cases ho : o = o' <;> by_cases hr : r = r' <;>
        simp [hz, hκ, ho, hr]
    have h2 : lift P (markSignAt (Ref k) P.L k s) * ℛ.op1 (.slotIn s) 1 =
        lift P (markSignAt (Ref k) P.L k s) := by
      rw [LCSlopeAux.markSignAt_eq_envProd, LCSlopeAux.outRegs_op1_slotIn_eq, ← lift_mul,
        envProd_mul]
      refine congrArg (fun f => lift P (envProd (Ref k) P.L f)) ?_
      funext j
      by_cases hj : j = s
      · subst hj
        simp only [↓reduceIte]
        ext c c'
        rw [LCSlopeAux.markSignReg, Matrix.diagonal_mul]
        rcases c with _ | (l | l)
        · simp [Matrix.diagonal_apply]
        · cases l with
          | mark f u v =>
            rw [LCSlopeAux.inField_option_op_mark_left]
            rcases c' with _ | (l' | l')
            · simp
            · cases l' with
              | mark f' u' v' =>
                by_cases h : f = f' ∧ v = v'
                · obtain ⟨rfl, rfl⟩ := h
                  by_cases hu : u = u' <;> simp [hu, Matrix.one_apply]
                · have hne : (Lab2.mark f u v : Lab2 k) ≠ Lab2.mark f' u' v' := fun heq => by
                    cases heq; exact h ⟨rfl, rfl⟩
                  simp [h, hne]
              | _ => simp
            · simp
          | _ => simp [Matrix.diagonal_apply]
        · simp [Matrix.diagonal_apply]
      · simp [hj]
    rw [ℛ.op2_one (by simp), ← Matrix.mul_assoc, h1, Matrix.mul_one, h2]
  simp_rw [hterm]
  have hswap : ∑ H ∈ Finset.univ.erase (0 : PIdx k), ∑ Y : PIdx k, ∑ s : Fin P.L,
      outRefOp P (Lab2 k) (Lab2 k) (markBotSigma S) *
        (lift P (markSignAt (Ref k) P.L k s) *
          ℛ.op2 .ref (.slotIn s) ((pauli H)ᵀ ⊗ₖ pauli H) *
          ℛ.op2 .out (.slotOut s) (pauli Y ⊗ₖ (pauli Y)ᵀ)) =
      outRefOp P (Lab2 k) (Lab2 k) (markBotSigma S) *
        ∑ s : Fin P.L, lift P (markSignAt (Ref k) P.L k s) *
          (∑ H ∈ Finset.univ.erase (0 : PIdx k),
            ℛ.op2 .ref (.slotIn s) ((pauli H)ᵀ ⊗ₖ pauli H)) *
          (∑ Y : PIdx k, ℛ.op2 .out (.slotOut s) (pauli Y ⊗ₖ (pauli Y)ᵀ)) := by
    calc ∑ H ∈ Finset.univ.erase (0 : PIdx k), ∑ Y : PIdx k, ∑ s : Fin P.L,
            outRefOp P (Lab2 k) (Lab2 k) (markBotSigma S) *
              (lift P (markSignAt (Ref k) P.L k s) *
                ℛ.op2 .ref (.slotIn s) ((pauli H)ᵀ ⊗ₖ pauli H) *
                ℛ.op2 .out (.slotOut s) (pauli Y ⊗ₖ (pauli Y)ᵀ))
        = ∑ H ∈ Finset.univ.erase (0 : PIdx k), ∑ s : Fin P.L, ∑ Y : PIdx k,
            outRefOp P (Lab2 k) (Lab2 k) (markBotSigma S) *
              (lift P (markSignAt (Ref k) P.L k s) *
                ℛ.op2 .ref (.slotIn s) ((pauli H)ᵀ ⊗ₖ pauli H) *
                ℛ.op2 .out (.slotOut s) (pauli Y ⊗ₖ (pauli Y)ᵀ)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ s : Fin P.L, ∑ H ∈ Finset.univ.erase (0 : PIdx k), ∑ Y : PIdx k,
            outRefOp P (Lab2 k) (Lab2 k) (markBotSigma S) *
              (lift P (markSignAt (Ref k) P.L k s) *
                ℛ.op2 .ref (.slotIn s) ((pauli H)ᵀ ⊗ₖ pauli H) *
                ℛ.op2 .out (.slotOut s) (pauli Y ⊗ₖ (pauli Y)ᵀ)) := Finset.sum_comm
      _ = outRefOp P (Lab2 k) (Lab2 k) (markBotSigma S) *
            ∑ s : Fin P.L, lift P (markSignAt (Ref k) P.L k s) *
              (∑ H ∈ Finset.univ.erase (0 : PIdx k),
                ℛ.op2 .ref (.slotIn s) ((pauli H)ᵀ ⊗ₖ pauli H)) *
              (∑ Y : PIdx k, ℛ.op2 .out (.slotOut s) (pauli Y ⊗ₖ (pauli Y)ᵀ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  rw [hswap, slopeOp, ← Matrix.mul_smul, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have hH : (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : PIdx k),
      ℛ.op2 .ref (.slotIn s) ((pauli H)ᵀ ⊗ₖ pauli H) =
      ℛ.op2 .ref (.slotIn s) (bellProj (TC.Dat k)) -
        (4 ^ k : ℂ)⁻¹ • ℛ.op2 .ref (.slotIn s) 1 := by
    rw [← ℛ.op2_sum, ← ℛ.op2_smul, ← bell_sub_eq_pauli_sum' k, ℛ.op2_sub, ℛ.op2_smul]
  have hY : (4 ^ k : ℂ)⁻¹ • ∑ Y : PIdx k, ℛ.op2 .out (.slotOut s) (pauli Y ⊗ₖ (pauli Y)ᵀ) =
      ℛ.op2 .out (.slotOut s) (bellProj (TC.Dat k)) := by
    rw [← ℛ.op2_sum, ← ℛ.op2_smul, ← bell_expansion k]
  calc ((4 ^ k : ℂ)⁻¹ * (4 ^ k : ℂ)⁻¹) •
        (lift P (markSignAt (Ref k) P.L k s) *
          (∑ H ∈ Finset.univ.erase (0 : PIdx k),
            ℛ.op2 .ref (.slotIn s) ((pauli H)ᵀ ⊗ₖ pauli H)) *
          (∑ Y : PIdx k, ℛ.op2 .out (.slotOut s) (pauli Y ⊗ₖ (pauli Y)ᵀ)))
      = (lift P (markSignAt (Ref k) P.L k s) *
          ((4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : PIdx k),
            ℛ.op2 .ref (.slotIn s) ((pauli H)ᵀ ⊗ₖ pauli H))) *
        ((4 ^ k : ℂ)⁻¹ • ∑ Y : PIdx k, ℛ.op2 .out (.slotOut s) (pauli Y ⊗ₖ (pauli Y)ᵀ)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    _ = lift P (markSignAt (Ref k) P.L k s) *
          (ℛ.op2 .ref (.slotIn s) (bellProj (TC.Dat k)) - (4 ^ k : ℂ)⁻¹ • 1) *
          ℛ.op2 .out (.slotOut s) (bellProj (TC.Dat k)) := by
          rw [hH, hY, mul_sub, mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hpres s]

/-- The `N⁻²`-weighted sum of `F_{H,Y}'(0)` over `H ≠ I` and all `Y` equals the expectation of
`slopeOp P S` in the `τ = 0` corrected output `markW P S p 0 0 0 θ`. -/
theorem pauli_avg_deriv_Fmark (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) (θ : Theta2 k) :
    (4 ^ k : ℝ)⁻¹ * (4 ^ k : ℝ)⁻¹ *
        ∑ H ∈ Finset.univ.erase (0 : PIdx k), ∑ Y : PIdx k,
          deriv (fun τ => Fmark P S p τ H Y θ) 0 =
      (star (markW P S p 0 0 0 θ) ⬝ᵥ (slopeOp P S *ᵥ markW P S p 0 0 0 θ)).re := by
  simp_rw [deriv_Fmark_zero P S p _ _ θ]
  rw [← pauli_sum_markCore_markXAt P S, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hcast : (((4 ^ k : ℝ)⁻¹ * (4 ^ k : ℝ)⁻¹ : ℝ) : ℂ) = (4 ^ k : ℂ)⁻¹ * (4 ^ k : ℂ)⁻¹ := by
    push_cast; rfl
  rw [← hcast, Complex.re_ofReal_mul]
  congr 1
  simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

namespace LCSlopeAux

/-- Averaging a uniform lower bound `p - E ≤ f H Y` (with `0 ≤ E`) over `H ≠ 0` and all `Y` with
weight `N⁻²` gives `(1 - 1/N) p - E ≤ N⁻² ∑_{H ≠ 0, Y} f H Y` (valid for all `k`, including
`k = 0`). -/
theorem pauli_sum_lower_bound {k : ℕ} {p E : ℝ} (hE : 0 ≤ E) {f : PIdx k → PIdx k → ℝ}
    (hf : ∀ H ∈ Finset.univ.erase (0 : PIdx k), ∀ Y : PIdx k, p - E ≤ f H Y) :
    (1 - 1 / (4 ^ k : ℝ)) * p - E ≤
      (4 ^ k : ℝ)⁻¹ * (4 ^ k : ℝ)⁻¹ *
        ∑ H ∈ Finset.univ.erase (0 : PIdx k), ∑ Y : PIdx k, f H Y := by
  have hNpos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hN1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hNnat : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
  have hcardH : ((Finset.univ.erase (0 : PIdx k)).card : ℝ) = (4 : ℝ) ^ k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_pidx,
      Nat.cast_sub hNnat, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hcardY : ((Finset.univ : Finset (PIdx k)).card : ℝ) = (4 : ℝ) ^ k := by
    rw [Finset.card_univ, card_pidx, Nat.cast_pow, Nat.cast_ofNat]
  have hsum : (((Finset.univ.erase (0 : PIdx k)).card : ℝ) *
      ((Finset.univ : Finset (PIdx k)).card : ℝ)) * (p - E) ≤
      ∑ H ∈ Finset.univ.erase (0 : PIdx k), ∑ Y : PIdx k, f H Y := by
    calc (((Finset.univ.erase (0 : PIdx k)).card : ℝ) *
            ((Finset.univ : Finset (PIdx k)).card : ℝ)) * (p - E)
        = ∑ _H ∈ Finset.univ.erase (0 : PIdx k), ∑ _Y : PIdx k, (p - E) := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ H ∈ Finset.univ.erase (0 : PIdx k), ∑ Y : PIdx k, f H Y :=
            Finset.sum_le_sum fun H hH => Finset.sum_le_sum fun Y _ => hf H hH Y
  have hfac : (4 ^ k : ℝ)⁻¹ * (4 ^ k : ℝ)⁻¹ *
      (((Finset.univ.erase (0 : PIdx k)).card : ℝ) *
        ((Finset.univ : Finset (PIdx k)).card : ℝ)) = 1 - 1 / (4 ^ k : ℝ) := by
    rw [hcardH, hcardY]
    have hN0 : (4 : ℝ) ^ k ≠ 0 := hNpos.ne'
    field_simp
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (4 ^ k : ℝ)⁻¹ * (4 ^ k : ℝ)⁻¹)
  rw [← mul_assoc, hfac] at hmul
  have h1sub : 1 - 1 / (4 ^ k : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (4 ^ k : ℝ) := by positivity
    linarith
  have hE' : (1 - 1 / (4 ^ k : ℝ)) * E ≤ E := by nlinarith
  linarith

end LCSlopeAux

/-- **C39 (`eq:slope`), pointwise in `θ`** (general parameters): for every `θ : Theta2 k`,
`(1 - 1/N) p - 25 · max K₀ 1 · (2ε + e^{-b}) - #A-slots · e^{-b} ≤ Re ⟨w_first(θ), slopeOp w_first(θ)⟩`. -/
theorem slope_sum [NeZero D] {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (S : TC.Sectors k D) {ε p δ b : ℝ} (hP : P.ErrLE ε) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hb : 1 ≤ b) (hmp : (P.countA : ℝ) * p ≤ δ * b) (θ : Theta2 k) :
    (1 - 1 / (4 ^ k : ℝ)) * p -
        25 * ((max (markK0 δ b) 1 : ℕ) : ℝ) * (2 * ε + Real.exp (-b)) -
        (P.countA : ℝ) * Real.exp (-b) ≤
      (star (markW P S p 0 0 0 θ) ⬝ᵥ (slopeOp P S *ᵥ markW P S p 0 0 0 θ)).re := by
  have hE : 0 ≤ 25 * ((max (markK0 δ b) 1 : ℕ) : ℝ) * (2 * ε + Real.exp (-b)) +
      (P.countA : ℝ) * Real.exp (-b) := by
    have hε : 0 ≤ ε := hP.nonneg
    have hexp : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
    positivity
  have h := LCSlopeAux.pauli_sum_lower_bound (k := k) (p := p)
    (f := fun H Y => deriv (fun τ => Fmark P S p τ H Y θ) 0) hE fun H _ Y => by
      linarith [slope_fixed S hP hp H Y θ hb hmp]
  rw [pauli_avg_deriv_Fmark] at h
  linarith

/-- **C39 (`eq:slope`), pointwise in `θ`, two-list `HighParams` form**:
`(1 - 1/N) p - 150 (bε + b³ e^{-b}) ≤ Re ⟨w_first(θ), slopeOp w_first(θ)⟩`. -/
theorem slope_sum_high [NeZero D] {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {mB : ℕ} (hc : P.CountLE HP.m mB)
    (S : TC.Sectors k D) {ε : ℝ} (hP : P.ErrLE ε) (θ : Theta2 k) :
    (1 - 1 / (4 ^ k : ℝ)) * HP.p - C38 * (HP.b * ε + HP.b ^ 3 * Real.exp (-HP.b)) ≤
      (star (markW P S HP.p 0 0 0 θ) ⬝ᵥ (slopeOp P S *ᵥ markW P S HP.p 0 0 0 θ)).re := by
  have hE : 0 ≤ C38 * (HP.b * ε + HP.b ^ 3 * Real.exp (-HP.b)) := by
    have hε : 0 ≤ ε := hP.nonneg
    have hb0 : 0 ≤ HP.b := HP.b_pos.le
    have hexp : 0 ≤ Real.exp (-HP.b) := (Real.exp_pos _).le
    rw [C38_eq]
    positivity
  have h := LCSlopeAux.pauli_sum_lower_bound (k := k) (p := HP.p) hE fun H _ Y =>
    slope_fixed_high HP hc S hP H Y θ
  rwa [pauli_avg_deriv_Fmark] at h

/-- **C39 (`eq:slope`), pointwise in `θ` (family-local)**: same as `slope_sum` from the error bound
on `(boxA2 S p τ H Y θ, boxB2 S θ)` for `τ ∈ [-1, 1]` and all `H, Y`. -/
theorem slope_sum_of_error [NeZero D] {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (S : TC.Sectors k D) {ε p δ b : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hb : 1 ≤ b) (hmp : (P.countA : ℝ) * p ≤ δ * b) (θ : Theta2 k)
    (hP : ∀ (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : PIdx k),
      P.error (TC.krausOf (boxA2 S p τ H Y θ)) (TC.krausOf (boxB2 S θ))
        (TC.krausOf_complete (boxA2_iso S hp hτ H Y θ))
        (TC.krausOf_complete (boxB2_iso S θ)) ≤ ε) :
    (1 - 1 / (4 ^ k : ℝ)) * p -
        25 * ((max (markK0 δ b) 1 : ℕ) : ℝ) * (2 * ε + Real.exp (-b)) -
        (P.countA : ℝ) * Real.exp (-b) ≤
      (star (markW P S p 0 0 0 θ) ⬝ᵥ (slopeOp P S *ᵥ markW P S p 0 0 0 θ)).re := by
  have hE : 0 ≤ 25 * ((max (markK0 δ b) 1 : ℕ) : ℝ) * (2 * ε + Real.exp (-b)) +
      (P.countA : ℝ) * Real.exp (-b) := by
    have hε : 0 ≤ ε := nonneg_of_error_le (hP 0 ⟨by norm_num, by norm_num⟩ 0 0)
    have hexp : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
    positivity
  have h := LCSlopeAux.pauli_sum_lower_bound (k := k) (p := p)
    (f := fun H Y => deriv (fun τ => Fmark P S p τ H Y θ) 0) hE fun H _ Y => by
      linarith [slope_fixed_of_error S hp H Y θ (fun τ hτ => hP τ hτ H Y) hb hmp]
  rw [pauli_avg_deriv_Fmark] at h
  linarith

/-- **C39 (`eq:slope`), pointwise in `θ`, two-list `HighParams` form (family-local)**: same as
`slope_sum_high` from the error bound on `(boxA2 S HP.p τ H Y θ, boxB2 S θ)` for `τ ∈ [-1, 1]`
and all `H, Y`. -/
theorem slope_sum_high_of_error [NeZero D] {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {mB : ℕ} (hc : P.CountLE HP.m mB)
    (S : TC.Sectors k D) {ε : ℝ} (θ : Theta2 k)
    (hP : ∀ (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : PIdx k),
      P.error (TC.krausOf (boxA2 S HP.p τ H Y θ)) (TC.krausOf (boxB2 S θ))
        (TC.krausOf_complete (boxA2_iso S (highP_mem_Icc HP) hτ H Y θ))
        (TC.krausOf_complete (boxB2_iso S θ)) ≤ ε) :
    (1 - 1 / (4 ^ k : ℝ)) * HP.p - C38 * (HP.b * ε + HP.b ^ 3 * Real.exp (-HP.b)) ≤
      (star (markW P S HP.p 0 0 0 θ) ⬝ᵥ (slopeOp P S *ᵥ markW P S HP.p 0 0 0 θ)).re := by
  have hE : 0 ≤ C38 * (HP.b * ε + HP.b ^ 3 * Real.exp (-HP.b)) := by
    have hε : 0 ≤ ε := nonneg_of_error_le (hP 0 ⟨by norm_num, by norm_num⟩ 0 0)
    have hb0 : 0 ≤ HP.b := HP.b_pos.le
    have hexp : 0 ≤ Real.exp (-HP.b) := (Real.exp_pos _).le
    rw [C38_eq]
    positivity
  have h := LCSlopeAux.pauli_sum_lower_bound (k := k) (p := HP.p) hE fun H _ Y =>
    slope_fixed_high_of_error HP hc S H Y θ (fun τ hτ => hP τ hτ H Y)
  rwa [pauli_avg_deriv_Fmark] at h

namespace LCSlopeAux

private theorem continuous_coreOp_aux {Θ : Type*} [TopologicalSpace Θ] {k D : ℕ}
    (S : TC.Sectors k D) (P : Matrix TC.Path TC.Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    {A : Θ → CMatrix (TC.Dat k)} (hA : Continuous A) :
    Continuous fun θ => S.coreOp P Q (A θ) := by
  refine continuous_matrix fun i j => ?_
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨r, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl j with ⟨x', h', u', rfl⟩ | ⟨r', rfl⟩
  · simp only [TC.Sectors.coreOp_apply_lvl_lvl]
    exact continuous_const.mul (continuous_const.mul (hA.matrix_elem u u'))
  · simp only [TC.Sectors.coreOp_apply_unusedLvl_right]; exact continuous_const
  · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]; exact continuous_const
  · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]; exact continuous_const

private theorem continuous_markCorr {k D : ℕ} (S : TC.Sectors k D) :
    Continuous (markCorr S) := by
  have hrot : Continuous (markRot S) := by
    refine continuous_finsetSum _ fun h _ => continuous_coreOp_aux S _ _ ?_
    exact continuous_subtype_val.comp ((continuous_pair_get h).comp
      (continuous_snd.comp continuous_snd))
  refine continuous_matrix fun ⟨⟨c, d⟩, r⟩ ⟨⟨c', d'⟩, r'⟩ => ?_
  simp only [markCorr, Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.single_apply]
  exact (((continuous_const.mul ((hrot.matrix_elem d d').add continuous_const)).add
    continuous_const).mul continuous_const)

private theorem continuous_slotOp_aux {Θ : Type*} [TopologicalSpace Θ] {D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) {R LA LB : Type} [Fintype R] [DecidableEq R]
    [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    {VA : Θ → Matrix (Fin D × LA) (Fin D) ℂ} {VB : Θ → Matrix (Fin D × LB) (Fin D) ℂ}
    (hVA : Continuous VA) (hVB : Continuous VB) (j : Fin P.L) :
    Continuous fun θ => slotOp P R (VA θ) (VB θ) j := by
  refine continuous_matrix fun ω' ω => ?_
  simp only [slotOp_apply]
  split_ifs
  · cases ω'.2.2 j with
    | none => exact continuous_const
    | some l =>
      simp only [Option.elim_some, TC.Protocol.slotKraus]
      cases P.pattern j <;> cases l
      · exact hVA.matrix_elem (ω'.1.1, _) ω.1.1
      · exact continuous_const
      · exact continuous_const
      · exact hVB.matrix_elem (ω'.1.1, _) ω.1.1
  · exact continuous_const

private theorem continuous_final_aux {Θ : Type*} [TopologicalSpace Θ] {D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) {R LA LB : Type} [Fintype R] [DecidableEq R]
    [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    {VA : Θ → Matrix (Fin D × LA) (Fin D) ℂ} {VB : Θ → Matrix (Fin D × LB) (Fin D) ℂ}
    (hVA : Continuous VA) (hVB : Continuous VB) (ψ : In × R → ℂ) :
    Continuous fun θ => final P (VA θ) (VB θ) ψ := by
  have hhist : ∀ t : ℕ, Continuous fun θ => history P (VA θ) (VB θ) ψ t := by
    intro t
    induction t with
    | zero => exact continuous_const
    | succ t ih =>
      by_cases ht : t < P.L
      · simp_rw [history_succ P _ _ ψ ht]
        exact continuous_const.matrix_mulVec
          ((continuous_slotOp_aux P hVA hVB ⟨t, ht⟩).matrix_mulVec ih)
      · simp_rw [history_succ_of_le P _ _ ψ (not_lt.mp ht)]
        exact ih
  exact continuous_const.matrix_mulVec (hhist P.L)

end LCSlopeAux

/-- `markW` is continuous in the hidden parameters `θ` (entries are polynomials in the boxes and
in the unitary correction `markCorr`). -/
theorem continuous_markW (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p τ : ℝ) (H Y : PIdx k) : Continuous (markW P S p τ H Y) := by
  have hcorr : Continuous fun θ : Theta2 k => (outRefOp P (Lab2 k) (Lab2 k) (markCorr S θ))ᴴ := by
    refine continuous_matrix fun ω ω' => ?_
    simp only [Matrix.conjTranspose_apply, outRefOp_apply]
    split_ifs
    · exact continuous_star.comp
        ((LCSlopeAux.continuous_markCorr S).matrix_elem (ω'.1.1, ω'.2.1) (ω.1.1, ω.2.1))
    · exact continuous_const
  exact hcorr.matrix_mulVec
    (LCSlopeAux.continuous_final_aux P (continuous_boxA2 S p τ H Y) (continuous_boxB2 S)
      (basisInput S false))

/-- The pointwise slope expectation is continuous in `θ` (hence integrable on compact `Theta2 k`). -/
theorem continuous_slopeVal (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) :
    Continuous fun θ : Theta2 k =>
      (star (markW P S p 0 0 0 θ) ⬝ᵥ (slopeOp P S *ᵥ markW P S p 0 0 0 θ)).re := by
  have hc := continuous_markW P S p 0 0 0
  have hcoord : ∀ ω, Continuous fun θ : Theta2 k => markW P S p 0 0 0 θ ω :=
    fun ω => (continuous_apply ω).comp hc
  refine Complex.continuous_re.comp ?_
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine continuous_finsetSum _ fun ω _ => ?_
  exact (continuous_star.comp (hcoord ω)).mul
    (continuous_finsetSum _ fun ω' _ => continuous_const.mul (hcoord ω'))

/-- **C39 (`eq:slope`), Haar-averaged** (plan: `slope_avg`, general parameters):
`(1 - 1/N) p - 25 · max K₀ 1 · (2ε + e^{-b}) - #A-slots · e^{-b} ≤ 𝔼_θ Re ⟨w_first(θ), slopeOp w_first(θ)⟩`. -/
theorem slope_avg [NeZero D] {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (S : TC.Sectors k D) {ε p δ b : ℝ} (hP : P.ErrLE ε) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hb : 1 ≤ b) (hmp : (P.countA : ℝ) * p ≤ δ * b) :
    (1 - 1 / (4 ^ k : ℝ)) * p -
        25 * ((max (markK0 δ b) 1 : ℕ) : ℝ) * (2 * ε + Real.exp (-b)) -
        (P.countA : ℝ) * Real.exp (-b) ≤
      ∫ θ, (star (markW P S p 0 0 0 θ) ⬝ᵥ (slopeOp P S *ᵥ markW P S p 0 0 0 θ)).re
        ∂(haar2 k) := by
  have hint := integrable_compact_of_continuous (haar2 k) (continuous_slopeVal P S p)
  have h := MeasureTheory.integral_mono (integrable_const _) hint
    (slope_sum S hP hp hb hmp)
  simpa [MeasureTheory.integral_const] using h

/-- **C39 / `[H5]` (`eq:slope`), two-list `HighParams` form** (LApp `eq_slope`):
`(1 - 1/N) p - 150 (bε + b³ e^{-b}) ≤ 𝔼_θ Re ⟨w_first(θ), slopeOp w_first(θ)⟩`. -/
theorem slope_avg_high [NeZero D] {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {mB : ℕ} (hc : P.CountLE HP.m mB)
    (S : TC.Sectors k D) {ε : ℝ} (hP : P.ErrLE ε) :
    (1 - 1 / (4 ^ k : ℝ)) * HP.p - C38 * (HP.b * ε + HP.b ^ 3 * Real.exp (-HP.b)) ≤
      ∫ θ, (star (markW P S HP.p 0 0 0 θ) ⬝ᵥ (slopeOp P S *ᵥ markW P S HP.p 0 0 0 θ)).re
        ∂(haar2 k) := by
  have hint := integrable_compact_of_continuous (haar2 k) (continuous_slopeVal P S HP.p)
  have h := MeasureTheory.integral_mono (integrable_const _) hint
    (slope_sum_high HP hc S hP)
  simpa [MeasureTheory.integral_const] using h

/-- **C39 (`eq:slope`), Haar-averaged (family-local)**: same as `slope_avg` from the error bound on
`(boxA2 S p τ H Y θ, boxB2 S θ)` for `τ ∈ [-1, 1]` and all `H, Y, θ`. -/
theorem slope_avg_of_error [NeZero D] {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (S : TC.Sectors k D) {ε p δ b : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hb : 1 ≤ b) (hmp : (P.countA : ℝ) * p ≤ δ * b)
    (hP : ∀ (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : PIdx k) (θ : Theta2 k),
      P.error (TC.krausOf (boxA2 S p τ H Y θ)) (TC.krausOf (boxB2 S θ))
        (TC.krausOf_complete (boxA2_iso S hp hτ H Y θ))
        (TC.krausOf_complete (boxB2_iso S θ)) ≤ ε) :
    (1 - 1 / (4 ^ k : ℝ)) * p -
        25 * ((max (markK0 δ b) 1 : ℕ) : ℝ) * (2 * ε + Real.exp (-b)) -
        (P.countA : ℝ) * Real.exp (-b) ≤
      ∫ θ, (star (markW P S p 0 0 0 θ) ⬝ᵥ (slopeOp P S *ᵥ markW P S p 0 0 0 θ)).re
        ∂(haar2 k) := by
  have hint := integrable_compact_of_continuous (haar2 k) (continuous_slopeVal P S p)
  have h := MeasureTheory.integral_mono (integrable_const _) hint fun θ =>
    slope_sum_of_error S hp hb hmp θ (fun τ hτ H Y => hP τ hτ H Y θ)
  simpa [MeasureTheory.integral_const] using h

/-- **C39 / `[H5]` (`eq:slope`), two-list `HighParams` form (family-local)**: same as
`slope_avg_high` from the error bound on `(boxA2 S HP.p τ H Y θ, boxB2 S θ)` for `τ ∈ [-1, 1]`
and all `H, Y, θ`. -/
theorem slope_avg_high_of_error [NeZero D] {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {mB : ℕ} (hc : P.CountLE HP.m mB)
    (S : TC.Sectors k D) {ε : ℝ}
    (hP : ∀ (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : PIdx k) (θ : Theta2 k),
      P.error (TC.krausOf (boxA2 S HP.p τ H Y θ)) (TC.krausOf (boxB2 S θ))
        (TC.krausOf_complete (boxA2_iso S (highP_mem_Icc HP) hτ H Y θ))
        (TC.krausOf_complete (boxB2_iso S θ)) ≤ ε) :
    (1 - 1 / (4 ^ k : ℝ)) * HP.p - C38 * (HP.b * ε + HP.b ^ 3 * Real.exp (-HP.b)) ≤
      ∫ θ, (star (markW P S HP.p 0 0 0 θ) ⬝ᵥ (slopeOp P S *ᵥ markW P S HP.p 0 0 0 θ)).re
        ∂(haar2 k) := by
  have hint := integrable_compact_of_continuous (haar2 k) (continuous_slopeVal P S HP.p)
  have h := MeasureTheory.integral_mono (integrable_const _) hint fun θ =>
    slope_sum_high_of_error HP hc S θ (fun τ hτ H Y => hP τ hτ H Y θ)
  simpa [MeasureTheory.integral_const] using h

end SlopeAvg

end

end Indefinite.LC
