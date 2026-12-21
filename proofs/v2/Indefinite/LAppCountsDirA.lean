import Indefinite.LAppTelescoping
import Indefinite.LAppChernoff

/-!
# Directional counts, part A: abstract 3-design marginal, Freedman and count tails (`[H11]`)

First, self-contained part of the Tier C module `LAppCountsDir` (claim `[H11]`), split at a
lemma boundary.  `Indefinite.LAppCountsDir` imports and re-exports
this file; consumers import only `Indefinite.LAppCountsDir`.

**Paper.**  Appendix E (`sections/sampling.tex`), subsection `app:counts` ("From counts to Bell
tests", lines 130–149):
* "Now apply `eq:freedman` to `C_i z`.  This is allowed because `C_i` was fixed before the current
  coin toss.  By the fair coin, the conditional probability that the register is unsampled, passes
  the filter `C_i/2` and passes the test for `z` is one quarter the conditional mean of
  `z† C_i X_i C_i z`.  Thus the sum of these probabilities is `O(K T_0)` with tail `O(e^{-c K b})`
  on good samples.  The actual count obeys the same bound by stopping at the conditional budget
  and using Freedman's inequality again.  A fixed density matrix in place of `|z⟩⟨z|` works too,
  by convexity of the moment bounds."
* "We also need a test of the two registers at one call to `A` ... Thus the count and the sum of
  its conditional probabilities are both `O(K b)` with the same tail."

**Plan.**  Tier C outline Part 5.8 (row `LAppCountsDir`: imports `LAppTelescoping`,
`LAppChernoff`; consumer `LAppCounts`), Part 6 rows X3 (Freedman) and X4 (adaptive Chernoff);
lower-bound appendix outline claim `[H11]` (Part 1.D and Part 2.D steps (2)–(6)) and §5.4 entry
`LAppCountsDir`.

## Contents

1. **Abstract fresh 3-design marginal (`HasSampleMarginal`) and weighted trace estimates
   (`weightedTraceEst`):**
   * `HasSampleMarginal des Q samp pat ℓ`: a finite record process `Q : Records L Rec` with sample
     projection `samp` has a fresh fair-coin 3-design sample marginal on list `ℓ` (allowing
     arbitrary adaptive inputs and arbitrary extra measurements on the `none` tails branch, so it
     applies to the combined sample + survivor + test devices of `LAppCountsDir`, `LAppCounts`,
     `LAppSignedL`, and `LAppSignedF`).
   * `weightedTraceEst des pat a ℓ Z i r := Re Tr (Z (C_i X_i C_i))`, which specializes to
     `Re ((C_i z)† X_i (C_i z))` at `Z = |z⟩⟨z|` (`weightedTraceEst_vecMulVec`).
   * `abs_weightedTraceEst_le` (`≤ 4 · 2^k`), `condExp_weightedTraceEst_eq_of_marginal`,
     `condExp_weightedTraceEst_nonneg`, and `condExp_weightedTraceEst_sq_le` (`≤ 24` on list `ℓ`,
     `0` off it) for any positive semidefinite `Z` with `Tr Z ≤ 1` (`[H11]` (2), (5)).
2. **Freedman + telescoping + adaptive Chernoff tails (`[H11]` (3)–(6)):**
   * `freedman_weightedTraceEst`: two-sided Freedman tail at deviation `u T₀` (`u ≥ 1`):
     `≤ 2 exp(-u b / 102)`.
   * `pred_budget_weightedTraceEst_tail`: combining with `LAppTelescoping.sum_trace_CXC_le` on
     `Good des pat HP.T₀ K` (`λ ≤ 1/4`, `K λ ≤ 1/4`, `u ≥ 1` independent of `λ`!):
     `Q(samp ∈ Good ∧ (2/λ + u) T₀ < ∑ E[Tr(Z C_i X_i C_i) | before i]) ≤ 2 exp(-u b / 102)`.
   * `pred_budget_tail_of_le` / `count_tail_of_le`: single-register domination (`≤ (1/4) E[…]`)
     gives predictable budget `≤ (1/4)(2/λ + u) T₀` off `2 exp(-u b / 102)` and actual count
     `≤ (1/2)(2/λ + u) T₀` off `3 exp(-u b / 102)` (using `LAppChernoff.Records.count_mul_tail_budget`).
   * `pred_budget_tail_of_le_two` / `count_tail_of_le_two`: two-list domination with `1 / (4 n)`
     gain gives predictable budget `≤ (1/2)(2/λ + u) b` off `4 exp(-u b / 102)` and actual count
     `≤ (2/λ + u) b` off `5 exp(-u b / 102)` (`[H11]` (6)).
3. **`RefinesSample` bridge from `LAppRecordA.RecDevice` to `HasSampleMarginal`:**
   * Any `RecDevice` whose sampled fibers (`samp j x = some (ku, kv)`) reproduce
     `(regKraus (some (ku, kv)))ᴴ * regKraus (some (ku, kv))` satisfies `HasSampleMarginal` on
     every list `ℓ`, for arbitrary isometric boxes `VA, VB` and any unit input `ψ`
     (`hasSampleMarginal_of_refinesSample`), with the explicit `envPairState` formula for
     `condExp` of `weightedTraceEst` (`condExp_weightedTraceEst_of_refinesSample`).

## Conventions

* Separating the good-sample parameter `K` (`K * cs.lam ≤ 1/4`) from the tail parameter `u ≥ 1`
  allows `LAppCounts` to specialize `u = K` while `LAppSignedL` and `LAppSignedF` can integrate
  tails as `u → ∞` on a fixed `Good des pat HP.T₀ K` event with fixed `cs.lam`.
* All statements hold at edge cases `k = 0` (`TC.Dat 0` has card `1`, nonempty), `L = 0`, `Z = 0`,
  `prefixMass = 0`.
* Names avoid all declarations of `LAppReserve` (which sits on a parallel branch and is merged
  with `LAppCountsDir` in `LAppDerivUV`).

## Proof routes

* `abs_weightedTraceEst_le`: spectral decomposition `TC.specDecomp hZ.isHermitian` (or eigenvectors
  `hZ.isHermitian.eigenvectorBasis`) writes `Z = ∑_j λ_j |e_j⟩⟨e_j|` with `λ_j ≥ 0`,
  `∑_j λ_j = Z.trace.re ≤ 1`, `‖e_j‖ = 1`.  Apply `re_quad_Ci_mulVec`, `est_eq_maskedEst`,
  `abs_re_quad_maskedEst_le` and `TC.sum_norm_sq_mulVec_le` with `‖Ci‖ ≤ 2` (`norm_Ci_le`).
* `condExp_weightedTraceEst_eq_of_marginal`: when `inList pat ℓ i = false`, `est = 0` so both
  sides are `0`.  Otherwise pull `Ci` out (`Ci_dependsBefore`, `Records.condExp_eq_sum_update`),
  group `r' i` by the active design index `k₀ : Fin des.K` (`none` contributes `0`), substitute
  `hm k₀`, use that `(des.povm k₀ * ρ).trace` is real (`Design.povm_posSemidef`, `hρ`), rewrite
  by `Design.trace_povm_mul`, and sum via `Design.shadow_mean` (or `Design.shadow_mean_conj` when
  `ℓ = .v ∧ pat i = true`).
* `condExp_weightedTraceEst_sq_le`: same grouping over `k₀`; write `Z = ∑_j λ_j |e_j⟩⟨e_j|`,
  apply Cauchy–Schwarz `(∑_j λ_j u_j)² ≤ (∑_j λ_j)(∑_j λ_j u_j²) ≤ ∑_j λ_j u_j²`, then
  `Design.shadow_second` to `Ci *ᵥ e_j` (or `star (Ci *ᵥ e_j)` via `shadow_star` and
  `Design.quad_star` when `ℓ = .v ∧ pat i = true`), using `‖Ci *ᵥ e_j‖² ≤ 4` and `ρ.trace.re ≤ 1`.
* `freedman_weightedTraceEst`: apply `Records.freedman_centered_final` with `M = 4 * 2^k`
  (`abs_weightedTraceEst_le`), `V i _ = if inList pat ℓ i then 24 else 0`
  (`condExp_weightedTraceEst_sq_le`), `σ2 = 48 * HP.b * 4^k` (`hcard`, `HP.hm`), `t = u * HP.T₀`,
  and `LAppCountsDirAAux.freedman_exp_countsDir_le`.
* `pred_budget_weightedTraceEst_tail`: on `Good`, `sum_trace_CXC_prefix_le_of_card` /
  `sum_CXC_prefix_le_of_card` at `t = L` gives `∑ f_i ≤ (2 / cs.lam) * HP.T₀ * Z.trace.re ≤
  (2 / cs.lam) * HP.T₀`; hence `∑ condExp f_i > (2 / cs.lam + u) * HP.T₀` forces
  `|∑ (f_i - condExp f_i)| ≥ u * HP.T₀`, and `freedman_weightedTraceEst` concludes.
* `refinesSample_prefixMass_some`: sum `devLaw_prefixMass_succ` over the fiber, use `href` and
  `regKraus_some_conjTranspose_mul`, and match the `envPairState` trace just as in
  `LAppRecord.recordLaw_prefixMass_some` (using that `LC.slotOp` outputs labels of side
  `P.pattern i` only).
* `hasSampleMarginal_of_refinesSample`: at `prefixMass i r = 0` take `ρ = 0`; otherwise take
  `(prefixMass i r)⁻¹ • QIT.partialTraceB Π` (for `.uA`/`.uB`) or
  `(prefixMass i r)⁻¹ • QIT.partialTraceA Π` (for `.v`), summing `refinesSample_prefixMass_some`
  with `Design.povm_sum` and bounding the trace by `trace_envPairState_le`, `norm_slotOp_mulVec_le`
  and `devLaw_prefixMass`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

namespace LAppCountsDirAAux

/-- Elementary Freedman exponent bound for `LAppCountsDir`: at `t = u T₀ = u b 2^k`,
`σ² = 48 b 4^k`, and `M = 4 · 2^k`, for all `b > 0` and `u ≥ 1`,
`-(t² / (2 (σ² + 2 M t / 3))) ≤ -(u b / 102)`. -/
theorem freedman_exp_countsDir_le {k : ℕ} {b u : ℝ} (hb : 0 < b) (hu : 1 ≤ u) :
    -((u * (b * (2 : ℝ) ^ k)) ^ 2) /
        (2 * (48 * (b * (4 : ℝ) ^ k) + 2 * (4 * (2 : ℝ) ^ k) * (u * (b * (2 : ℝ) ^ k)) / 3)) ≤
      -(u * b / 102) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hD : 0 < 2 * (48 * (b * (4 : ℝ) ^ k) +
      2 * (4 * (2 : ℝ) ^ k) * (u * (b * (2 : ℝ) ^ k)) / 3) := by positivity
  rw [div_le_iff₀ hD, h4]
  have hpos : 0 ≤ u * (b * (2 : ℝ) ^ k) ^ 2 := by positivity
  have hu1 : 0 ≤ u - 1 := by linarith
  have hmul : 0 ≤ (u - 1) * (u * (b * (2 : ℝ) ^ k) ^ 2) := mul_nonneg hu1 hpos
  have hid : -(u * b / 102) *
      (2 * (48 * (b * ((2 : ℝ) ^ k) ^ 2) + 2 * (4 * (2 : ℝ) ^ k) * (u * (b * (2 : ℝ) ^ k)) / 3)) -
      -((u * (b * (2 : ℝ) ^ k)) ^ 2) =
      ((145 / 153 : ℝ) * (u - 1) + (1 / 153 : ℝ)) * (u * (b * (2 : ℝ) ^ k) ^ 2) := by ring
  nlinarith

/-- The active design-outcome event at slot `i` for list `ℓ` and outcome `k₀ : Fin des.K`. -/
def activeEvent {k L : ℕ} {Rec : Fin L → Type*} {des : Design (TC.Dat k)}
    (samp : ∀ j, Rec j → SampleRec des) (ℓ : SampleList) (i : Fin L) (k₀ : Fin des.K) :
    Set ((j : Fin L) → Rec j) :=
  {r' | match ℓ, samp i (r' i) with
    | .uA, some (ku, _) => ku = k₀
    | .uB, some (ku, _) => ku = k₀
    | .v,  some (_, kv) => kv = k₀
    | _,   none         => False}

/-- Transpose of a positive semidefinite complex matrix is positive semidefinite. -/
theorem posSemidef_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] {Z : CMatrix ι}
    (hZ : Z.PosSemidef) : Zᵀ.PosSemidef := by
  have hR : (cfc Real.sqrt Z)ᴴ = cfc Real.sqrt Z := (TC.cfc_sqrt_posSemidef Z).isHermitian.eq
  have hRT : (cfc Real.sqrt Z)ᵀᴴ = (cfc Real.sqrt Z)ᵀ := by
    ext i j
    have := congrFun (congrFun hR j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
  have hEq : Zᵀ = (cfc Real.sqrt Z)ᵀᴴ * (cfc Real.sqrt Z)ᵀ := by
    rw [hRT, ← Matrix.transpose_mul, TC.cfc_sqrt_mul_self hZ]
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Spectral decomposition of a Hermitian matrix as a sum of rank-one eigenvector projectors. -/
theorem spectral_decomp_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι] {Z : CMatrix ι}
    (hZ : Z.IsHermitian) :
    Z = ∑ j : ι, (hZ.eigenvalues j : ℂ) •
      Matrix.vecMulVec (⇑(hZ.eigenvectorBasis j)) (star ⇑(hZ.eigenvectorBasis j)) := by
  ext a b
  have hspec := congrFun (congrFun hZ.spectral_theorem a) b
  rw [Unitary.conjStarAlgAut_apply] at hspec
  rw [hspec, Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp only [Matrix.diagonal_apply_eq, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    ring
  · intro x _ hx
    simp only [Matrix.diagonal_apply_ne _ hx, mul_zero]
  · intro hn; exact absurd (Finset.mem_univ j) hn

/-- Unit squared Euclidean norm of each eigenvector in `hZ.eigenvectorBasis`. -/
theorem norm_sq_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι] {Z : CMatrix ι}
    (hZ : Z.IsHermitian) (j : ι) :
    ∑ a : ι, ‖(hZ.eigenvectorBasis j) a‖ ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (hZ.eigenvectorBasis j)
  rw [hZ.eigenvectorBasis.orthonormal.1 j, one_pow] at h
  exact h.symm

/-- The eigenvalues of a Hermitian matrix sum to `Re Tr Z`. -/
theorem sum_eigenvalues_eq_trace_re {ι : Type*} [Fintype ι] [DecidableEq ι] {Z : CMatrix ι}
    (hZ : Z.IsHermitian) :
    ∑ j : ι, hZ.eigenvalues j = Z.trace.re := by
  have h := congrArg (fun M : CMatrix ι => M.trace.re) (spectral_decomp_vecMulVec hZ)
  dsimp only at h
  rw [Matrix.trace_sum, Complex.re_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.trace_vecMulVec,
    dotProduct_comm, LAppGoodSamplesAux.re_star_dotProduct_self, norm_sq_eigenvector hZ j, mul_one]

/-- Trace pairing against `T ⊗ 1` reduces to the partial trace over the right subsystem. -/
theorem trace_kronecker_one_right_mul_eq {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (T : CMatrix a) (M : CMatrix (a × b)) :
    (Matrix.kronecker T (1 : CMatrix b) * M).trace =
      (T * QIT.partialTraceB (a := a) (b := b) M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply, Matrix.one_apply, QIT.partialTraceB, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  calc ∑ i : a, ∑ j : b, ∑ i' : a, ∑ j' : b,
        T i i' * (if j = j' then (1 : ℂ) else 0) * M (i', j') (i, j)
      = ∑ i : a, ∑ j : b, ∑ i' : a, T i i' * M (i', j) (i, j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [Ne.symm hj']
        · intro h; exact absurd (Finset.mem_univ j) h
    _ = ∑ i : a, ∑ i' : a, ∑ j : b, T i i' * M (i', j) (i, j) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Squared Euclidean norm bound after applying `Ci`: `‖C_i z‖² ≤ 4 ‖z‖²`. -/
theorem sum_norm_sq_Ci_mulVec_le {k L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (a : ℝ) (ℓ : SampleList) (t : ℕ) (r : SampleSeq L des) (z : TC.Dat k → ℂ) :
    ∑ d, ‖(Ci des pat a ℓ t r *ᵥ z) d‖ ^ 2 ≤ 4 * ∑ d, ‖z d‖ ^ 2 := by
  have h1 := TC.sum_norm_sq_mulVec_le (Ci des pat a ℓ t r) z
  have h2 : ‖Ci des pat a ℓ t r‖ ≤ 2 := norm_Ci_le des pat a ℓ t r
  have h3 : ‖Ci des pat a ℓ t r‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (Ci des pat a ℓ t r)]
  exact h1.trans (mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Extract a real value from the active design outcome of list `ℓ` (`0` on `none`). -/
def activeVal {k : ℕ} {des : Design (TC.Dat k)} (ℓ : SampleList) (x : SampleRec des)
    (g : Fin des.K → ℝ) : ℝ :=
  match ℓ with
  | .uA => match x with | some (ku, _) => g ku | none => 0
  | .uB => match x with | some (ku, _) => g ku | none => 0
  | .v  => match x with | some (_, kv) => g kv | none => 0

/-- Conditional expectation of a function depending only on the active sample outcome of list `ℓ`
(vanishing on `none`). -/
theorem condExp_active_eq {k L : ℕ} {Rec : Fin L → Type*} [∀ j, Fintype (Rec j)]
    (des : Design (TC.Dat k)) (Q : Records L Rec) (samp : ∀ j, Rec j → SampleRec des)
    (ℓ : SampleList) (i : Fin L) (r : (j : Fin L) → Rec j) (g : Fin des.K → ℝ)
    {ρ : CMatrix (TC.Dat k)}
    (hm : ∀ k₀ : Fin des.K,
      Q.condProb i (activeEvent samp ℓ i k₀) r = 2⁻¹ * (des.povm k₀ * ρ).trace.re) :
    Q.condExp i (fun r' => activeVal ℓ (samp i (r' i)) g) r =
      ∑ k₀ : Fin des.K, (2⁻¹ * (des.povm k₀ * ρ).trace.re) * g k₀ := by
  have hfun : (fun r' : (j : Fin L) → Rec j => activeVal ℓ (samp i (r' i)) g) =
      fun r' => ∑ k₀ : Fin des.K, g k₀ * (activeEvent samp ℓ i k₀).indicator (fun _ => 1) r' := by
    funext r'
    cases ℓ
    · cases hs : samp i (r' i) with
      | none =>
        symm
        exact Finset.sum_eq_zero fun k₀ _ => by simp [activeEvent, hs]
      | some p =>
        rcases p with ⟨ku, kv⟩
        dsimp only [activeVal]
        symm
        rw [Finset.sum_eq_single ku]
        · simp [activeEvent, hs]
        · intro k₀ _ hk₀; simp [activeEvent, hs, Ne.symm hk₀]
        · intro h; exact absurd (Finset.mem_univ ku) h
    · cases hs : samp i (r' i) with
      | none =>
        symm
        exact Finset.sum_eq_zero fun k₀ _ => by simp [activeEvent, hs]
      | some p =>
        rcases p with ⟨ku, kv⟩
        dsimp only [activeVal]
        symm
        rw [Finset.sum_eq_single ku]
        · simp [activeEvent, hs]
        · intro k₀ _ hk₀; simp [activeEvent, hs, Ne.symm hk₀]
        · intro h; exact absurd (Finset.mem_univ ku) h
    · cases hs : samp i (r' i) with
      | none =>
        symm
        exact Finset.sum_eq_zero fun k₀ _ => by simp [activeEvent, hs]
      | some p =>
        rcases p with ⟨ku, kv⟩
        dsimp only [activeVal]
        symm
        rw [Finset.sum_eq_single kv]
        · simp [activeEvent, hs]
        · intro k₀ _ hk₀; simp [activeEvent, hs, Ne.symm hk₀]
        · intro h; exact absurd (Finset.mem_univ kv) h
  rw [hfun, Q.condExp_sum]
  refine Finset.sum_congr rfl fun k₀ _ => ?_
  rw [Q.condExp_const_mul, show Q.condExp i ((activeEvent samp ℓ i k₀).indicator fun _ => 1) r =
    Q.condProb i (activeEvent samp ℓ i k₀) r from rfl, hm k₀, mul_comm]

/-- For PSD `ρ`, `(des.povm k₀ * ρ).trace` is real and equals
`2^k * des.w k₀ * Re ⟨g_{k₀} | ρ | g_{k₀}⟩`. -/
theorem re_trace_povm_mul {k : ℕ} (des : Design (TC.Dat k)) {ρ : CMatrix (TC.Dat k)}
    (k₀ : Fin des.K) :
    (des.povm k₀ * ρ).trace.re =
      (Fintype.card (TC.Dat k) : ℝ) * des.w k₀ * (star (des.g k₀) ⬝ᵥ (ρ *ᵥ des.g k₀)).re := by
  rw [Design.trace_povm_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- For PSD `ρ`, `((des.povm k₀ * ρ).trace.re : ℂ)` equals `n w_{k₀} ⟨g_{k₀} | ρ | g_{k₀}⟩`. -/
theorem ofReal_re_trace_povm_mul {k : ℕ} (des : Design (TC.Dat k)) {ρ : CMatrix (TC.Dat k)}
    (hρ : ρ.PosSemidef) (k₀ : Fin des.K) :
    ((des.povm k₀ * ρ).trace.re : ℂ) =
      (Fintype.card (TC.Dat k) : ℂ) * des.w k₀ * (star (des.g k₀) ⬝ᵥ (ρ *ᵥ des.g k₀)) := by
  rw [← Design.trace_povm_mul]
  have him : (des.povm k₀ * ρ).trace.im = 0 := by
    rw [Design.trace_povm_mul]
    have hq : (star (des.g k₀) ⬝ᵥ (ρ *ᵥ des.g k₀)).im = 0 :=
      hρ.isHermitian.im_star_dotProduct_mulVec_self (des.g k₀)
    simp only [Complex.mul_im, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im, hq]
    ring
  exact Complex.ext rfl (by simp [him])

/-- Real part of a trace against a real-weighted linear combination of matrices. -/
theorem re_trace_mul_sum_real {ι α : Type*} [Fintype ι] [DecidableEq ι] (s : Finset α)
    (A : CMatrix ι) (c : α → ℝ) (B : α → CMatrix ι) :
    ∑ x ∈ s, c x * (A * B x).trace.re = (A * ∑ x ∈ s, (c x : ℂ) • B x).trace.re := by
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Collapse a quadruple sum filtered by `a₁ = emb q₁ ∧ a₂ = emb q₂`. -/
theorem sum_pair_ite_emb {α γ R : Type*} [Fintype α] [Fintype γ] [DecidableEq α] [AddCommMonoid R]
    (emb : γ → α) (F : γ → γ → R) :
    (∑ a₁ : α, ∑ a₂ : α, ∑ q₁ : γ, ∑ q₂ : γ, if a₁ = emb q₁ ∧ a₂ = emb q₂ then F q₁ q₂ else 0) =
      ∑ q₁ : γ, ∑ q₂ : γ, F q₁ q₂ := by
  calc ∑ a₁ : α, ∑ a₂ : α, ∑ q₁ : γ, ∑ q₂ : γ, (if a₁ = emb q₁ ∧ a₂ = emb q₂ then F q₁ q₂ else 0)
      = ∑ a₁ : α, ∑ q₁ : γ, ∑ a₂ : α, ∑ q₂ : γ, (if a₁ = emb q₁ ∧ a₂ = emb q₂ then F q₁ q₂ else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ q₁ : γ, ∑ a₁ : α, ∑ a₂ : α, ∑ q₂ : γ, (if a₁ = emb q₁ ∧ a₂ = emb q₂ then F q₁ q₂ else 0) :=
        Finset.sum_comm
    _ = ∑ q₁ : γ, ∑ a₂ : α, ∑ q₂ : γ, (if a₂ = emb q₂ then F q₁ q₂ else 0) := by
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.sum_eq_single (emb q₁)]
        · simp
        · intro a₁ _ ha₁
          exact Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun q₂ _ => by simp [ha₁]
        · intro hn; exact absurd (Finset.mem_univ _) hn
    _ = ∑ q₁ : γ, ∑ q₂ : γ, ∑ a₂ : α, (if a₂ = emb q₂ then F q₁ q₂ else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ q₁ : γ, ∑ q₂ : γ, F q₁ q₂ := by
        refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
        rw [Finset.sum_eq_single (emb q₂)]
        · simp
        · intro a₂ _ ha₂; simp [ha₂]
        · intro hn; exact absurd (Finset.mem_univ _) hn

/-- Characterization of `ordPart c = some (s, f, u, v)`. -/
theorem ordPart_eq_some_iff {k : ℕ} {c : Option (LC.Lab2 k ⊕ LC.Lab2 k)}
    {s : Bool} {f : Fin 2} {u v : TC.Dat k} :
    ordPart c = some (s, f, u, v) ↔ c = some (sideLab s (.ord f u v)) := by
  constructor
  · intro h
    cases c with
    | none => simp [ordPart] at h
    | some l =>
      cases l with
      | inl l =>
        cases l <;> simp [ordPart] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        rfl
      | inr l =>
        cases l <;> simp [ordPart] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        rfl
  · rintro rfl
    exact ordPart_sideLab s f u v

/-- A slot output vector has zero reduced-state entries on ordinary labels of the opposite box. -/
theorem regState_slotOp_eq_zero_of_ne_side {k D : ℕ} {In Out R : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    [Fintype R] [DecidableEq R] (P : TC.Protocol D In Out)
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (i : Fin P.L)
    (w : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    {c₁ c₂ : Option (LC.Lab2 k ⊕ LC.Lab2 k)} {s : Bool} {f : Fin 2} {u v : TC.Dat k}
    (hc : ordPart c₁ = some (s, f, u, v)) (hs : s ≠ P.pattern i) :
    regState (X := Fin D × P.Mem) (R := R) i (LC.slotOp P R VA VB i *ᵥ w) c₁ c₂ = 0 := by
  have hc' : c₁ = some (sideLab s (.ord f u v)) := ordPart_eq_some_iff.1 hc
  subst hc'
  simp only [regState, Matrix.of_apply]
  refine Finset.sum_eq_zero fun ω _ => ?_
  split_ifs with hω
  · rcases ω with ⟨⟨x, m⟩, y, κ⟩
    rw [LC.slotOp_mulVec_apply, Function.update_self]
    have hK : P.slotKraus (TC.krausOf VA) (TC.krausOf VB) i (sideLab s (.ord f u v)) = 0 := by
      unfold TC.Protocol.slotKraus
      cases s <;> cases hp : P.pattern i
      · exact absurd hp.symm hs
      · rfl
      · rfl
      · exact absurd hp.symm hs
    simp [hK]
  · rfl

/-- `activeEvent` indicator is adapted at step `i`. -/
theorem dependsUpTo_activeEvent {k L : ℕ} {Rec : Fin L → Type*} {des : Design (TC.Dat k)}
    (samp : ∀ j, Rec j → SampleRec des) (ℓ : SampleList) (i : Fin L) (k₀ : Fin des.K) :
    Records.DependsUpTo i ((activeEvent samp ℓ i k₀).indicator fun _ => (1 : ℝ)) := by
  intro r₁ r₂ h
  have hi : r₁ i = r₂ i := h i le_rfl
  by_cases hm : r₁ ∈ activeEvent samp ℓ i k₀
  · have hm₂ : r₂ ∈ activeEvent samp ℓ i k₀ := by
      simp only [activeEvent, Set.mem_setOf_eq] at hm ⊢
      rwa [← hi]
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm₂]
  · have hm₂ : r₂ ∉ activeEvent samp ℓ i k₀ := by
      intro h₂
      apply hm
      simp only [activeEvent, Set.mem_setOf_eq] at h₂ ⊢
      rwa [hi]
    rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm₂]

/-- Exact marginal state of a `RecDevice` refining `sampleDevice` (shared by
`hasSampleMarginal_of_refinesSample` and `condExp_weightedTraceEst_of_refinesSample`). -/
theorem refinesSample_condProb_active {k D : ℕ} {In Out R : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    [Fintype R] [DecidableEq R] (P : TC.Protocol D In Out)
    {Rec : Fin P.L → Type} [∀ j, Fintype (Rec j)]
    (des : Design (TC.Dat k)) (dev : RecDevice P.L (LC.Lab2 k ⊕ LC.Lab2 k) Rec)
    (samp : ∀ j, Rec j → SampleRec des)
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (hfib : ∀ (i : Fin P.L) (r : (j : Fin P.L) → Rec j) (ku kv : Fin des.K),
      ∑ x ∈ Finset.univ.filter (fun x : Rec i => samp i x = some (ku, kv)),
          (devLaw P dev VA VB hA hB ψ hψ).prefixMass ((i : ℕ) + 1) (Function.update r i x) =
        2⁻¹ * ((des.povm ku ⊗ₖ des.povm kv) *
          envPairState P i (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i)).trace.re)
    (ℓ : SampleList) (i : Fin P.L) (r : (j : Fin P.L) → Rec j) (k₀ : Fin des.K) :
    let Q := devLaw P dev VA VB hA hB ψ hψ
    let pair := envPairState P i (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i)
    let ρ₀ := match ℓ with
      | .uA => QIT.partialTraceB pair
      | .uB => QIT.partialTraceB pair
      | .v  => QIT.partialTraceA pair
    Q.condProb i (activeEvent samp ℓ i k₀) r =
      2⁻¹ * (des.povm k₀ * (((Q.prefixMass i r)⁻¹ : ℝ) : ℂ) • ρ₀).trace.re := by
  intro Q pair ρ₀
  have hRHS : 2⁻¹ * (des.povm k₀ * (((Q.prefixMass i r)⁻¹ : ℝ) : ℂ) • ρ₀).trace.re =
      (2⁻¹ * (des.povm k₀ * ρ₀).trace.re) / Q.prefixMass i r := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      div_eq_inv_mul]
    ring
  rw [hRHS]
  unfold Records.condProb
  rw [Q.condExp_eq_sum_update (dependsUpTo_activeEvent samp ℓ i k₀) r]
  congr 1
  let pred : Fin des.K × Fin des.K → Bool := fun p =>
    match ℓ with
    | .uA => decide (p.1 = k₀)
    | .uB => decide (p.1 = k₀)
    | .v  => decide (p.2 = k₀)
  have hsum_active : ∀ (f : Rec i → ℝ),
      ∑ x : Rec i, f x * (activeEvent samp ℓ i k₀).indicator (fun _ => 1) (Function.update r i x) =
        ∑ p : Fin des.K × Fin des.K,
          if pred p = true then
            ∑ x ∈ Finset.univ.filter (fun x : Rec i => samp i x = some p), f x
          else 0 := by
    intro f
    have h1 : ∀ x : Rec i,
        f x * (activeEvent samp ℓ i k₀).indicator (fun _ => 1) (Function.update r i x) =
          ∑ p : Fin des.K × Fin des.K,
            if pred p = true then (if samp i x = some p then f x else 0) else 0 := by
      intro x
      cases hs : samp i x with
      | none =>
        have hnot : Function.update r i x ∉ activeEvent samp ℓ i k₀ := by
          simp only [activeEvent, Set.mem_setOf_eq, Function.update_self, hs]
          cases ℓ <;> simp
        rw [Set.indicator_of_notMem hnot, mul_zero]
        symm
        exact Finset.sum_eq_zero fun p _ => by
          split_ifs with h1' h2'
          · exact h2'.elim
          · rfl
          · rfl
      | some q =>
        symm
        rw [Finset.sum_eq_single q]
        · by_cases hq : pred q = true
          · have hmem : Function.update r i x ∈ activeEvent samp ℓ i k₀ := by
              simp only [activeEvent, Set.mem_setOf_eq, Function.update_self, hs]
              cases ℓ <;> simpa [pred] using hq
            rw [if_pos hq, if_pos rfl, Set.indicator_of_mem hmem, mul_one]
          · have hnot : Function.update r i x ∉ activeEvent samp ℓ i k₀ := by
              simp only [activeEvent, Set.mem_setOf_eq, Function.update_self, hs]
              cases ℓ <;> simpa [pred] using hq
            rw [if_neg hq, Set.indicator_of_notMem hnot, mul_zero]
        · intro p _ hp
          split_ifs with h1' h2'
          · exact absurd (Option.some.inj h2').symm hp
          · rfl
          · rfl
        · intro hn; exact absurd (Finset.mem_univ q) hn
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : pred p = true
    · rw [if_pos hp, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => by rw [if_pos hp]
    · rw [if_neg hp]
      exact Finset.sum_eq_zero fun x _ => by rw [if_neg hp]
  have hkron_r : ∀ (A : CMatrix (TC.Dat k)) (B : Fin des.K → CMatrix (TC.Dat k)),
      ∑ kv, A ⊗ₖ B kv = A ⊗ₖ ∑ kv, B kv := fun A B => by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  have hkron_l : ∀ (A : Fin des.K → CMatrix (TC.Dat k)) (B : CMatrix (TC.Dat k)),
      ∑ ku, A ku ⊗ₖ B = (∑ ku, A ku) ⊗ₖ B := fun A B => by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [hsum_active]
  cases ℓ with
  | uA =>
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k₀]
    · simp only [pred, decide_true, if_true]
      simp_rw [show ∀ kv, ∑ x ∈ Finset.univ.filter (fun x : Rec i => samp i x = some (k₀, kv)),
          Q.prefixMass ((i : ℕ) + 1) (Function.update r i x) =
          2⁻¹ * ((des.povm k₀ ⊗ₖ des.povm kv) * pair).trace.re from fun kv => hfib i r k₀ kv]
      rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
        hkron_r, des.povm_sum]
      exact congrArg (fun z : ℂ => 2⁻¹ * z.re) (trace_kronecker_one_right_mul_eq (des.povm k₀) pair)
    · intro ku _ hku
      exact Finset.sum_eq_zero fun kv _ => by rw [if_neg (by simp [pred, hku])]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  | uB =>
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k₀]
    · simp only [pred, decide_true, if_true]
      simp_rw [show ∀ kv, ∑ x ∈ Finset.univ.filter (fun x : Rec i => samp i x = some (k₀, kv)),
          Q.prefixMass ((i : ℕ) + 1) (Function.update r i x) =
          2⁻¹ * ((des.povm k₀ ⊗ₖ des.povm kv) * pair).trace.re from fun kv => hfib i r k₀ kv]
      rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
        hkron_r, des.povm_sum]
      exact congrArg (fun z : ℂ => 2⁻¹ * z.re) (trace_kronecker_one_right_mul_eq (des.povm k₀) pair)
    · intro ku _ hku
      exact Finset.sum_eq_zero fun kv _ => by rw [if_neg (by simp [pred, hku])]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  | v =>
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k₀]
    · simp only [pred, decide_true, if_true]
      simp_rw [show ∀ ku, ∑ x ∈ Finset.univ.filter (fun x : Rec i => samp i x = some (ku, k₀)),
          Q.prefixMass ((i : ℕ) + 1) (Function.update r i x) =
          2⁻¹ * ((des.povm ku ⊗ₖ des.povm k₀) * pair).trace.re from fun ku => hfib i r ku k₀]
      rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
        hkron_l, des.povm_sum]
      exact congrArg (fun z : ℂ => 2⁻¹ * z.re)
        (QIT.trace_kronecker_one_mul_eq_trace_mul_partialTraceA pair (des.povm k₀))
    · intro kv _ hkv
      exact Finset.sum_eq_zero fun ku _ => by rw [if_neg (by simp [pred, hkv])]
    · intro h; exact absurd (Finset.mem_univ k₀) h

end LAppCountsDirAAux

/-! ### Abstract fresh 3-design sample marginal and weighted trace estimates -/

section AbstractMarginal

variable {k L : ℕ}

/-- A finite record process `Q : Records L Rec` with sample projection `samp` has a **fresh
fair-coin 3-design sample marginal** on list `ℓ` if, at every slot `i` in list `ℓ` and every past
`r`, there is a subnormalized positive semidefinite state `ρ` (`Tr ρ ≤ 1`) whose 3-design POVM
probabilities match half the conditional probabilities of the list's sample outcomes. -/
def HasSampleMarginal {Rec : Fin L → Type*} [∀ j, Fintype (Rec j)]
    (des : Design (TC.Dat k)) (Q : Records L Rec) (samp : ∀ j, Rec j → SampleRec des)
    (pat : Fin L → Bool) (ℓ : SampleList) : Prop :=
  ∀ (i : Fin L) (r : (j : Fin L) → Rec j), inList pat ℓ i = true →
    ∃ ρ : CMatrix (TC.Dat k), ρ.PosSemidef ∧ ρ.trace.re ≤ 1 ∧
      ∀ k₀ : Fin des.K,
        Q.condProb i (LAppCountsDirAAux.activeEvent samp ℓ i k₀) r =
          2⁻¹ * (des.povm k₀ * ρ).trace.re

/-- **The weighted trace sample estimate** `Re Tr(Z C_i X_i C_i)` at slot `i` of list `ℓ`,
generalizing `Re ((C_i z)† X_i (C_i z))` from rank-one `Z = |z⟩⟨z|` to any fixed matrix `Z`
(`sampling.tex` `app:counts`, `[H11]` (2), (5)). -/
def weightedTraceEst (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (ℓ : SampleList) (Z : CMatrix (TC.Dat k)) (i : Fin L) (r : SampleSeq L des) : ℝ :=
  (Z * (Ci des pat a ℓ i r * est des pat ℓ i (r i) * Ci des pat a ℓ i r)).trace.re

/-- For rank-one `Z = |z⟩⟨z|`, `weightedTraceEst` is the directional quadratic form
`Re ((C_i z)† X_i (C_i z))`. -/
theorem weightedTraceEst_vecMulVec (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (ℓ : SampleList) (z : TC.Dat k → ℂ) (i : Fin L) (r : SampleSeq L des) :
    weightedTraceEst des pat a ℓ (Matrix.vecMulVec z (star z)) i r =
      (star (Ci des pat a ℓ i r *ᵥ z) ⬝ᵥ
        (est des pat ℓ i (r i) *ᵥ (Ci des pat a ℓ i r *ᵥ z))).re := by
  rw [weightedTraceEst, re_quad_Ci_mulVec, Matrix.trace_mul_comm,
    Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

/-- `weightedTraceEst` at slot `i` is adapted at `i` (depends only on records `j ≤ i`). -/
theorem weightedTraceEst_dependsUpTo {Rec : Fin L → Type*} (des : Design (TC.Dat k))
    (samp : ∀ j, Rec j → SampleRec des) (pat : Fin L → Bool) (a : ℝ) (ℓ : SampleList)
    (Z : CMatrix (TC.Dat k)) (i : Fin L) :
    Records.DependsUpTo i
      (fun r : (j : Fin L) → Rec j =>
        weightedTraceEst des pat a ℓ Z i (fun j => samp j (r j))) := by
  intro r r' h
  have hCi : Ci des pat a ℓ i (fun j => samp j (r j)) =
      Ci des pat a ℓ i (fun j => samp j (r' j)) :=
    Ci_dependsBefore des pat a ℓ i _ _ fun j hj => congrArg (samp j) (h j hj.le)
  have hri : samp i (r i) = samp i (r' i) := congrArg (samp i) (h i le_rfl)
  simp only [weightedTraceEst, hCi, hri]

/-- **Pointwise bound** (`[H11]` (3), (5)): for any positive semidefinite `Z` with `Tr Z ≤ 1`,
`|Re Tr(Z C_i X_i C_i)| ≤ 4 · 2^k` unconditionally (using `‖C_i‖ ≤ 2` and `|y† X_i y| ≤ n ‖y‖²`). -/
theorem abs_weightedTraceEst_le (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (ℓ : SampleList) {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef) (hZtr : Z.trace.re ≤ 1)
    (i : Fin L) (r : SampleSeq L des) :
    |weightedTraceEst des pat a ℓ Z i r| ≤ 4 * (2 : ℝ) ^ k := by
  have heq : weightedTraceEst des pat a ℓ Z i r =
      ∑ j : TC.Dat k, hZ.isHermitian.eigenvalues j *
        (star (Ci des pat a ℓ i r *ᵥ ⇑(hZ.isHermitian.eigenvectorBasis j)) ⬝ᵥ
          (est des pat ℓ i (r i) *ᵥ
            (Ci des pat a ℓ i r *ᵥ ⇑(hZ.isHermitian.eigenvectorBasis j)))).re := by
    conv_lhs => rw [weightedTraceEst, LAppCountsDirAAux.spectral_decomp_vecMulVec hZ.isHermitian]
    rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    congr 1
    exact weightedTraceEst_vecMulVec des pat a ℓ ⇑(hZ.isHermitian.eigenvectorBasis j) i r
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : TC.Dat k,
        |hZ.isHermitian.eigenvalues j *
          (star (Ci des pat a ℓ i r *ᵥ ⇑(hZ.isHermitian.eigenvectorBasis j)) ⬝ᵥ
            (est des pat ℓ i (r i) *ᵥ
              (Ci des pat a ℓ i r *ᵥ ⇑(hZ.isHermitian.eigenvectorBasis j)))).re|
      ≤ ∑ j : TC.Dat k, hZ.isHermitian.eigenvalues j * (4 * (2 : ℝ) ^ k) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hlam : 0 ≤ hZ.isHermitian.eigenvalues j := hZ.eigenvalues_nonneg j
        rw [abs_mul, abs_of_nonneg hlam]
        refine mul_le_mul_of_nonneg_left ?_ hlam
        rw [est_eq_maskedEst]
        refine (abs_re_quad_maskedEst_le des pat _ _ i (r i) _).trans ?_
        calc (2 : ℝ) ^ k * ∑ d, ‖(Ci des pat a ℓ i r *ᵥ ⇑(hZ.isHermitian.eigenvectorBasis j)) d‖ ^ 2
            ≤ (2 : ℝ) ^ k * (4 * ∑ d, ‖(hZ.isHermitian.eigenvectorBasis j) d‖ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (LAppCountsDirAAux.sum_norm_sq_Ci_mulVec_le des pat a ℓ i r _) (by positivity)
          _ = 4 * (2 : ℝ) ^ k := by
              rw [LAppCountsDirAAux.norm_sq_eigenvector hZ.isHermitian j]; ring
    _ = (∑ j : TC.Dat k, hZ.isHermitian.eigenvalues j) * (4 * (2 : ℝ) ^ k) :=
        (Finset.sum_mul _ _ _).symm
    _ = Z.trace.re * (4 * (2 : ℝ) ^ k) := by
        rw [LAppCountsDirAAux.sum_eigenvalues_eq_trace_re hZ.isHermitian]
    _ ≤ 1 * (4 * (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_right hZtr (by positivity)
    _ = 4 * (2 : ℝ) ^ k := one_mul _

/-- **Conditional mean of `weightedTraceEst`** (`[H11]` (2), (5)): given a positive semidefinite
marginal `ρ` matching the 3-design conditional probabilities at `(i, r)`,
`E[Re Tr(Z C_i X_i C_i) | before i] = ½ Re Tr(Z C_i ρ_eff C_i)` on list `ℓ` (where `ρ_eff = ρᵀ`
at `B` slots of the shared `v` list, and `ρ` otherwise), and `0` off list `ℓ`. -/
theorem condExp_weightedTraceEst_eq_of_marginal {Rec : Fin L → Type*} [∀ j, Fintype (Rec j)]
    (des : Design (TC.Dat k)) (Q : Records L Rec) (samp : ∀ j, Rec j → SampleRec des)
    (pat : Fin L → Bool) (a : ℝ) (ℓ : SampleList) (Z : CMatrix (TC.Dat k))
    (i : Fin L) (r : (j : Fin L) → Rec j) {ρ : CMatrix (TC.Dat k)} (hρ : ρ.PosSemidef)
    (hm : ∀ k₀ : Fin des.K,
      Q.condProb i (LAppCountsDirAAux.activeEvent samp ℓ i k₀) r =
        2⁻¹ * (des.povm k₀ * ρ).trace.re) :
    Q.condExp i
        (fun r' => weightedTraceEst des pat a ℓ Z i (fun j => samp j (r' j))) r =
      if inList pat ℓ i = true then
        2⁻¹ * (Z * (Ci des pat a ℓ i (fun j => samp j (r j)) *
          (if ℓ = .v ∧ pat i = true then ρᵀ else ρ) *
          Ci des pat a ℓ i (fun j => samp j (r j)))).trace.re
      else 0 := by
  let C := Ci des pat a ℓ i (fun j => samp j (r j))
  have hfreeze : Q.condExp i
      (fun r' => weightedTraceEst des pat a ℓ Z i (fun j => samp j (r' j))) r =
      Q.condExp i (fun r' => (Z * (C * est des pat ℓ i (samp i (r' i)) * C)).trace.re) r :=
    Q.condExp_congr fun r' hr' => by
      have hC : Ci des pat a ℓ i (fun j => samp j (r' j)) = C :=
        Ci_dependsBefore des pat a ℓ i _ _ fun j hj => congrArg (samp j) (hr' j hj)
      simp only [weightedTraceEst, hC]
  rw [hfreeze]
  by_cases hin : inList pat ℓ i = true
  · rw [if_pos hin]
    let g_eff : Fin des.K → TC.Dat k → ℂ := fun k₀ =>
      if ℓ = .v ∧ pat i = true then star (des.g k₀) else des.g k₀
    have hest : ∀ r' : (j : Fin L) → Rec j,
        (Z * (C * est des pat ℓ i (samp i (r' i)) * C)).trace.re =
          LAppCountsDirAAux.activeVal ℓ (samp i (r' i))
            (fun k₀ => (Z * (C * shadow (g_eff k₀) * C)).trace.re) := by
      intro r'
      cases ℓ <;> cases hs : samp i (r' i) with
      | none => simp [LAppCountsDirAAux.activeVal, est, estU, estV]
      | some p =>
        cases hpat : pat i <;>
          simp [LAppCountsDirAAux.activeVal, inList, est, estU, estV, g_eff, hpat] at hin ⊢
    rw [Q.condExp_congr (fun r' _ => hest r')]
    rw [LAppCountsDirAAux.condExp_active_eq des Q samp ℓ i r
      (fun k₀ => (Z * (C * shadow (g_eff k₀) * C)).trace.re) hm]
    calc ∑ k₀ : Fin des.K,
          (2⁻¹ * (des.povm k₀ * ρ).trace.re) * (Z * (C * shadow (g_eff k₀) * C)).trace.re
        = 2⁻¹ * ∑ k₀ : Fin des.K,
            (des.povm k₀ * ρ).trace.re * ((Z * C) * (shadow (g_eff k₀) * C)).trace.re := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₀ _ => ?_
          simp only [Matrix.mul_assoc]; ring
      _ = 2⁻¹ * ((Z * C) * ∑ k₀ : Fin des.K,
            ((des.povm k₀ * ρ).trace.re : ℂ) • (shadow (g_eff k₀) * C)).trace.re := by
          rw [LAppCountsDirAAux.re_trace_mul_sum_real]
      _ = 2⁻¹ * (Z * (C * (∑ k₀ : Fin des.K,
            ((Fintype.card (TC.Dat k) : ℂ) * des.w k₀ *
              (star (des.g k₀) ⬝ᵥ (ρ *ᵥ des.g k₀))) • shadow (g_eff k₀)) * C)).trace.re := by
          congr 2
          congr 1
          calc (Z * C) * ∑ k₀ : Fin des.K,
                ((des.povm k₀ * ρ).trace.re : ℂ) • (shadow (g_eff k₀) * C)
              = (Z * C) * ((∑ k₀ : Fin des.K,
                  ((Fintype.card (TC.Dat k) : ℂ) * des.w k₀ *
                    (star (des.g k₀) ⬝ᵥ (ρ *ᵥ des.g k₀))) • shadow (g_eff k₀)) * C) := by
                rw [Finset.sum_mul]
                congr 1
                refine Finset.sum_congr rfl fun k₀ _ => ?_
                rw [LAppCountsDirAAux.ofReal_re_trace_povm_mul des hρ k₀, Matrix.smul_mul]
            _ = Z * (C * (∑ k₀ : Fin des.K,
                  ((Fintype.card (TC.Dat k) : ℂ) * des.w k₀ *
                    (star (des.g k₀) ⬝ᵥ (ρ *ᵥ des.g k₀))) • shadow (g_eff k₀)) * C) := by
                simp only [Matrix.mul_assoc]
      _ = 2⁻¹ * (Z * (C * (if ℓ = .v ∧ pat i = true then ρᵀ else ρ) * C)).trace.re := by
          by_cases hv : ℓ = .v ∧ pat i = true
          · simp only [g_eff, if_pos hv, des.shadow_mean_conj ρ]
          · simp only [g_eff, if_neg hv, des.shadow_mean ρ]
  · rw [if_neg hin]
    have hzero : Q.condExp i (fun r' => (Z * (C * est des pat ℓ i (samp i (r' i)) * C)).trace.re) r =
        Q.condExp i (fun _ => 0) r :=
      Q.condExp_congr fun r' _ => by
        cases ℓ <;> cases hpat : pat i <;> simp [inList, est, hpat] at hin ⊢
    rw [hzero]
    exact le_antisymm (Q.condExp_le_const le_rfl (fun _ => le_rfl) r)
      (Q.condExp_nonneg (fun _ => le_rfl) r)

/-- Under `HasSampleMarginal`, the conditional mean of `weightedTraceEst` is nonnegative for every
positive semidefinite `Z`. -/
theorem condExp_weightedTraceEst_nonneg {Rec : Fin L → Type*} [∀ j, Fintype (Rec j)]
    (des : Design (TC.Dat k)) (Q : Records L Rec) (samp : ∀ j, Rec j → SampleRec des)
    (pat : Fin L → Bool) (a : ℝ) (ℓ : SampleList) (hmar : HasSampleMarginal des Q samp pat ℓ)
    {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef) (i : Fin L) (r : (j : Fin L) → Rec j) :
    0 ≤ Q.condExp i
      (fun r' => weightedTraceEst des pat a ℓ Z i (fun j => samp j (r' j))) r := by
  by_cases hin : inList pat ℓ i = true
  · obtain ⟨ρ, hρ, -, hm⟩ := hmar i r hin
    rw [condExp_weightedTraceEst_eq_of_marginal des Q samp pat a ℓ Z i r hρ hm, if_pos hin]
    have hρeff : (if ℓ = .v ∧ pat i = true then ρᵀ else ρ).PosSemidef := by
      split_ifs
      · exact LAppCountsDirAAux.posSemidef_transpose hρ
      · exact hρ
    let C := Ci des pat a ℓ i (fun j => samp j (r j))
    have hpos : (C * (if ℓ = .v ∧ pat i = true then ρᵀ else ρ) * C).PosSemidef := by
      have h := hρeff.mul_mul_conjTranspose_same C
      rwa [(Ci_isHermitian des pat a ℓ i (fun j => samp j (r j))).eq] at h
    have htr := TC.re_trace_mul_le hZ hpos.nonneg
    rw [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re] at htr
    exact mul_nonneg (by norm_num) htr
  · have hzero : Q.condExp i
        (fun r' => weightedTraceEst des pat a ℓ Z i (fun j => samp j (r' j))) r =
        Q.condExp i (fun _ => 0) r :=
      Q.condExp_congr fun r' _ => by
        unfold weightedTraceEst
        cases ℓ <;> cases hpat : pat i <;> simp [inList, est, hpat] at hin ⊢
    rw [hzero]
    exact Q.condExp_nonneg (fun _ => le_rfl) r

/-- **Conditional second moment of `weightedTraceEst`** (`[H11]` (3), (5)): by convexity of the
shadow second-moment bound (`Design.shadow_second`) and `‖C_i‖ ≤ 2`, for every positive
semidefinite `Z` with `Tr Z ≤ 1`,
`E[(Re Tr(Z C_i X_i C_i))² | before i] ≤ 24` on list `ℓ` and `0` off it. -/
theorem condExp_weightedTraceEst_sq_le {Rec : Fin L → Type*} [∀ j, Fintype (Rec j)]
    (des : Design (TC.Dat k)) (Q : Records L Rec) (samp : ∀ j, Rec j → SampleRec des)
    (pat : Fin L → Bool) (a : ℝ) (ℓ : SampleList) (hmar : HasSampleMarginal des Q samp pat ℓ)
    {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef) (hZtr : Z.trace.re ≤ 1)
    (i : Fin L) (r : (j : Fin L) → Rec j) :
    Q.condExp i
        (fun r' => weightedTraceEst des pat a ℓ Z i (fun j => samp j (r' j)) ^ 2) r ≤
      if inList pat ℓ i = true then 24 else 0 := by
  let C := Ci des pat a ℓ i (fun j => samp j (r j))
  have hfreeze : Q.condExp i
      (fun r' => weightedTraceEst des pat a ℓ Z i (fun j => samp j (r' j)) ^ 2) r =
      Q.condExp i (fun r' => (Z * (C * est des pat ℓ i (samp i (r' i)) * C)).trace.re ^ 2) r :=
    Q.condExp_congr fun r' hr' => by
      have hC : Ci des pat a ℓ i (fun j => samp j (r' j)) = C :=
        Ci_dependsBefore des pat a ℓ i _ _ fun j hj => congrArg (samp j) (hr' j hj)
      simp only [weightedTraceEst, hC]
  rw [hfreeze]
  by_cases hin : inList pat ℓ i = true
  · rw [if_pos hin]
    obtain ⟨ρ, hρ, hρtr, hm⟩ := hmar i r hin
    let g_eff : Fin des.K → TC.Dat k → ℂ := fun k₀ =>
      if ℓ = .v ∧ pat i = true then star (des.g k₀) else des.g k₀
    have hest : ∀ r' : (j : Fin L) → Rec j,
        (Z * (C * est des pat ℓ i (samp i (r' i)) * C)).trace.re ^ 2 =
          LAppCountsDirAAux.activeVal ℓ (samp i (r' i))
            (fun k₀ => (Z * (C * shadow (g_eff k₀) * C)).trace.re ^ 2) := by
      intro r'
      cases ℓ <;> cases hs : samp i (r' i) with
      | none => simp [LAppCountsDirAAux.activeVal, est, estU, estV]
      | some p =>
        cases hpat : pat i <;>
          simp [LAppCountsDirAAux.activeVal, inList, est, estU, estV, g_eff, hpat] at hin ⊢
    rw [Q.condExp_congr (fun r' _ => hest r')]
    rw [LAppCountsDirAAux.condExp_active_eq des Q samp ℓ i r
      (fun k₀ => (Z * (C * shadow (g_eff k₀) * C)).trace.re ^ 2) hm]
    let lam : TC.Dat k → ℝ := hZ.isHermitian.eigenvalues
    let e : TC.Dat k → TC.Dat k → ℂ := fun j => ⇑(hZ.isHermitian.eigenvectorBasis j)
    let u : TC.Dat k → Fin des.K → ℝ := fun j k₀ =>
      (star (C *ᵥ e j) ⬝ᵥ (shadow (g_eff k₀) *ᵥ (C *ᵥ e j))).re
    have hlam_nn : ∀ j, 0 ≤ lam j := hZ.eigenvalues_nonneg
    have hlam_sum : ∑ j, lam j = Z.trace.re :=
      LAppCountsDirAAux.sum_eigenvalues_eq_trace_re hZ.isHermitian
    have hexpand : ∀ k₀, (Z * (C * shadow (g_eff k₀) * C)).trace.re =
        ∑ j, lam j * u j k₀ := by
      intro k₀
      conv_lhs => rw [LAppCountsDirAAux.spectral_decomp_vecMulVec hZ.isHermitian]
      rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      congr 2
      calc (Matrix.vecMulVec (e j) (star (e j)) * (C * shadow (g_eff k₀) * C)).trace
          = ((C * shadow (g_eff k₀) * C) * Matrix.vecMulVec (e j) (star (e j))).trace :=
            Matrix.trace_mul_comm _ _
        _ = star (e j) ⬝ᵥ ((C * shadow (g_eff k₀) * C) *ᵥ e j) := by
            rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
        _ = star (C *ᵥ e j) ⬝ᵥ (shadow (g_eff k₀) *ᵥ (C *ᵥ e j)) := by
            rw [Matrix.star_mulVec, (Ci_isHermitian des pat a ℓ i (fun j => samp j (r j))).eq,
              ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
              Matrix.mul_assoc]
    have hcs : ∀ k₀, (Z * (C * shadow (g_eff k₀) * C)).trace.re ^ 2 ≤
        ∑ j, lam j * u j k₀ ^ 2 := by
      intro k₀
      rw [hexpand k₀]
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (TC.Dat k))
        (fun j => Real.sqrt (lam j)) (fun j => Real.sqrt (lam j) * u j k₀)
      have hL : ∑ j, Real.sqrt (lam j) * (Real.sqrt (lam j) * u j k₀) =
          ∑ j, lam j * u j k₀ :=
        Finset.sum_congr rfl fun j _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (hlam_nn j)]
      have hR1 : ∑ j, Real.sqrt (lam j) ^ 2 = ∑ j, lam j :=
        Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hlam_nn j)
      have hR2 : ∑ j, (Real.sqrt (lam j) * u j k₀) ^ 2 = ∑ j, lam j * u j k₀ ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hlam_nn j)]
      rw [hL, hR1, hR2, hlam_sum] at h1
      have hnn : 0 ≤ ∑ j, lam j * u j k₀ ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hlam_nn j) (sq_nonneg _)
      exact h1.trans (by nlinarith)
    have hwt_nn : ∀ k₀, 0 ≤ 2⁻¹ * (des.povm k₀ * ρ).trace.re := fun k₀ => by
      have h := TC.re_trace_mul_le (des.povm_posSemidef k₀) hρ.nonneg
      rw [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re] at h
      exact mul_nonneg (by norm_num) h
    have hterm : ∀ j, ∑ k₀ : Fin des.K, (2⁻¹ * (des.povm k₀ * ρ).trace.re) * u j k₀ ^ 2 ≤ 24 := by
      intro j
      let y : TC.Dat k → ℂ := C *ᵥ e j
      have hy_le : (star y ⬝ᵥ y).re ≤ 4 := by
        rw [LAppGoodSamplesAux.re_star_dotProduct_self]
        calc ∑ d, ‖y d‖ ^ 2 ≤ 4 * ∑ d, ‖e j d‖ ^ 2 :=
              LAppCountsDirAAux.sum_norm_sq_Ci_mulVec_le des pat a ℓ i (fun j => samp j (r j)) (e j)
          _ = 4 := by rw [LAppCountsDirAAux.norm_sq_eigenvector hZ.isHermitian j, mul_one]
      have hy_nn : 0 ≤ (star y ⬝ᵥ y).re := by
        rw [LAppGoodSamplesAux.re_star_dotProduct_self]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hρtr_nn : 0 ≤ ρ.trace.re := (Complex.nonneg_iff.1 hρ.trace_nonneg).1
      calc ∑ k₀ : Fin des.K, (2⁻¹ * (des.povm k₀ * ρ).trace.re) * u j k₀ ^ 2
          = 2⁻¹ * ∑ k₀ : Fin des.K,
              ((Fintype.card (TC.Dat k) : ℝ) * des.w k₀ *
                (star (des.g k₀) ⬝ᵥ (ρ *ᵥ des.g k₀)).re) * u j k₀ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k₀ _ => ?_
            rw [LAppCountsDirAAux.re_trace_povm_mul des k₀]; ring
        _ ≤ 2⁻¹ * (3 * (star y ⬝ᵥ y).re ^ 2 * ρ.trace.re) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            by_cases hv : ℓ = .v ∧ pat i = true
            · have hu_eq : ∀ k₀, u j k₀ =
                  (star (star y) ⬝ᵥ (shadow (des.g k₀) *ᵥ star y)).re := fun k₀ => by
                simp only [u, g_eff, if_pos hv, y, shadow_star]
                rw [← Design.quad_star y (shadow (des.g k₀))]
              have hy_star : (star (star y) ⬝ᵥ star y).re = (star y ⬝ᵥ y).re := by
                rw [star_star, dotProduct_comm]
              simp_rw [hu_eq]
              have h2 := des.shadow_second hρ (star y)
              rwa [hy_star] at h2
            · have hu_eq : ∀ k₀, u j k₀ =
                  (star y ⬝ᵥ (shadow (des.g k₀) *ᵥ y)).re := fun k₀ => by
                simp only [u, g_eff, if_neg hv, y]
              simp_rw [hu_eq]
              exact des.shadow_second hρ y
        _ ≤ 2⁻¹ * (3 * 4 ^ 2 * 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hsq : (star y ⬝ᵥ y).re ^ 2 ≤ 4 ^ 2 := by nlinarith
            nlinarith
        _ = 24 := by norm_num
    calc ∑ k₀ : Fin des.K, (2⁻¹ * (des.povm k₀ * ρ).trace.re) *
            (Z * (C * shadow (g_eff k₀) * C)).trace.re ^ 2
        ≤ ∑ k₀ : Fin des.K, (2⁻¹ * (des.povm k₀ * ρ).trace.re) *
            ∑ j, lam j * u j k₀ ^ 2 :=
          Finset.sum_le_sum fun k₀ _ => mul_le_mul_of_nonneg_left (hcs k₀) (hwt_nn k₀)
      _ = ∑ j, lam j * ∑ k₀ : Fin des.K, (2⁻¹ * (des.povm k₀ * ρ).trace.re) * u j k₀ ^ 2 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k₀ _ => by ring
      _ ≤ ∑ j, lam j * 24 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hterm j) (hlam_nn j)
      _ = Z.trace.re * 24 := by rw [← Finset.sum_mul, hlam_sum]
      _ ≤ 1 * 24 := mul_le_mul_of_nonneg_right hZtr (by norm_num)
      _ = 24 := one_mul 24
  · rw [if_neg hin]
    have hzero : Q.condExp i
        (fun r' => (Z * (C * est des pat ℓ i (samp i (r' i)) * C)).trace.re ^ 2) r =
        Q.condExp i (fun _ => 0) r :=
      Q.condExp_congr fun r' _ => by
        cases ℓ <;> cases hpat : pat i <;> simp [inList, est, hpat] at hin ⊢
    rw [hzero]
    exact Q.condExp_le_const le_rfl (fun _ => le_rfl) r

end AbstractMarginal

/-! ### Freedman, telescoping, predictable-budget and count tails (`[H11]` (3)–(6)) -/

section AbstractTails

variable {k L : ℕ} {Rec : Fin L → Type*} [∀ j, Fintype (Rec j)]

/-- **Freedman inequality for `weightedTraceEst`** (`[H11]` (3), (5)): under `HasSampleMarginal`
on a list of at most `2 m` slots, for any positive semidefinite `Z` with `Tr Z ≤ 1` and any
`u ≥ 1`, the centered sum deviates by at least `u T₀` with probability at most
`2 exp(-u b / 102)`. -/
theorem freedman_weightedTraceEst (des : Design (TC.Dat k)) (Q : Records L Rec)
    (samp : ∀ j, Rec j → SampleRec des) (pat : Fin L → Bool) (ℓ : SampleList)
    (hmar : HasSampleMarginal des Q samp pat ℓ) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hcard : (Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card ≤ 2 * HP.m)
    {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef) (hZtr : Z.trace.re ≤ 1)
    {u : ℝ} (hu : 1 ≤ u) :
    Q.law.toOuterMeasure
        {r | u * HP.T₀ ≤ |∑ i : Fin L,
          (weightedTraceEst des pat HP.a ℓ Z i (fun j => samp j (r j)) -
            Q.condExp i (fun r' =>
              weightedTraceEst des pat HP.a ℓ Z i (fun j => samp j (r' j))) r)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(u * HP.b / 102))) := by
  have hfr := Q.freedman_centered_final
    (f := fun i r => weightedTraceEst des pat HP.a ℓ Z i (fun j => samp j (r j)))
    (V := fun i _ => if inList pat ℓ i = true then (24 : ℝ) else 0)
    (M := 4 * (2 : ℝ) ^ k)
    (u * HP.T₀) (48 * (HP.b * (4 : ℝ) ^ k))
    (fun i => weightedTraceEst_dependsUpTo des samp pat HP.a ℓ Z i)
    (fun i r => abs_weightedTraceEst_le des pat HP.a ℓ hZ hZtr i _)
    (fun i r => condExp_weightedTraceEst_sq_le des Q samp pat HP.a ℓ hmar hZ hZtr i r)
    (mul_nonneg (by linarith) HP.T₀_pos.le)
  have hVsum : ∀ r : (j : Fin L) → Rec j,
      ∑ i : Fin L, (if inList pat ℓ i = true then (24 : ℝ) else 0) ≤ 48 * (HP.b * (4 : ℝ) ^ k) := by
    intro _
    have hcard' : ((Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card : ℝ) ≤
        2 * (HP.m : ℝ) := by exact_mod_cast hcard
    rw [HP.hm] at hcard'
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    linarith
  have hsub : {r | u * HP.T₀ ≤ |∑ i : Fin L,
        (weightedTraceEst des pat HP.a ℓ Z i (fun j => samp j (r j)) -
          Q.condExp i (fun r' =>
            weightedTraceEst des pat HP.a ℓ Z i (fun j => samp j (r' j))) r)|} ⊆
      {r | (u * HP.T₀ ≤ |∑ i : Fin L,
        (weightedTraceEst des pat HP.a ℓ Z i (fun j => samp j (r j)) -
          Q.condExp i (fun r' =>
            weightedTraceEst des pat HP.a ℓ Z i (fun j => samp j (r' j))) r)|) ∧
        (∑ i : Fin L, (if inList pat ℓ i = true then (24 : ℝ) else 0)) ≤
          48 * (HP.b * (4 : ℝ) ^ k)} := fun r hr => ⟨hr, hVsum r⟩
  refine (MeasureTheory.measure_mono hsub).trans (hfr.trans ?_)
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
  simpa only [TC.HighParams.T₀] using LAppCountsDirAAux.freedman_exp_countsDir_le HP.b_pos hu

/-- **Predictable-budget tail for `weightedTraceEst`** (`[H11]` (3), (5)): combining
`freedman_weightedTraceEst` with deterministic telescoping (`LAppTelescoping`) on
`Good des pat HP.T₀ K` (`λ ≤ 1/4`, `K λ ≤ 1/4`, `u ≥ 1`),
`Q(samp ∈ Good ∧ (2/λ + u) T₀ < ∑ E[Tr(Z C_i X_i C_i) | before i]) ≤ 2 exp(-u b / 102)`. -/
theorem pred_budget_weightedTraceEst_tail (des : Design (TC.Dat k)) (Q : Records L Rec)
    (samp : ∀ j, Rec j → SampleRec des) (pat : Fin L → Bool) (ℓ : SampleList)
    (hmar : HasSampleMarginal des Q samp pat ℓ) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hcard : (Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card ≤ 2 * HP.m)
    {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef) (hZtr : Z.trace.re ≤ 1)
    {K u : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4) (hu : 1 ≤ u) :
    Q.law.toOuterMeasure
        {r | (fun j => samp j (r j)) ∈ Good des pat HP.T₀ K ∧
          (2 / cs.lam + u) * HP.T₀ <
            ∑ i : Fin L, Q.condExp i (fun r' =>
              weightedTraceEst des pat HP.a ℓ Z i (fun j => samp j (r' j))) r} ≤
      ENNReal.ofReal (2 * Real.exp (-(u * HP.b / 102))) := by
  refine (MeasureTheory.measure_mono ?_).trans
    (freedman_weightedTraceEst des Q samp pat ℓ hmar HP hcard hZ hZtr hu)
  rintro r ⟨hgood, hlt⟩
  have htel := sum_CXC_prefix_le_of_card des pat HP ℓ hcard hlam hKlam hgood L
  have hset : Finset.univ.filter (fun i : Fin L => (i : ℕ) < L) = Finset.univ := by
    ext i; simp
  rw [hset] at htel
  have htr := TC.re_trace_mul_le hZ htel
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at htr
  have hc_nn : 0 ≤ (2 / cs.lam) * HP.T₀ :=
    mul_nonneg (div_nonneg (by norm_num) cs.lam_pos.le) HP.T₀_pos.le
  have hf_le : ∑ i : Fin L, weightedTraceEst des pat HP.a ℓ Z i (fun j => samp j (r j)) ≤
      (2 / cs.lam) * HP.T₀ :=
    htr.trans (by nlinarith)
  change u * HP.T₀ ≤ |∑ i : Fin L,
    (weightedTraceEst des pat HP.a ℓ Z i (fun j => samp j (r j)) -
      Q.condExp i (fun r' => weightedTraceEst des pat HP.a ℓ Z i (fun j => samp j (r' j))) r)|
  rw [Finset.sum_sub_distrib]
  exact le_trans (by linarith) (neg_le_abs _)

/-- **Single-register predictable-budget tail (`[H11]` (3), (5))**: if the conditional expectations
of `X i` are bounded by `(1/4) E[Re Tr(Z C_i X_i C_i) | before i]`, then on `Good des pat HP.T₀ K`
their sum exceeds `(1/4)(2/λ + u) T₀` with probability at most `2 exp(-u b / 102)`. -/
theorem pred_budget_tail_of_le (des : Design (TC.Dat k)) (Q : Records L Rec)
    (samp : ∀ j, Rec j → SampleRec des) (pat : Fin L → Bool) (ℓ : SampleList)
    (hmar : HasSampleMarginal des Q samp pat ℓ) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hcard : (Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card ≤ 2 * HP.m)
    {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef) (hZtr : Z.trace.re ≤ 1)
    {K u : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4) (hu : 1 ≤ u)
    {X : Fin L → ((j : Fin L) → Rec j) → ℝ}
    (hX_le : ∀ i r, Q.condExp i (X i) r ≤
      4⁻¹ * Q.condExp i (fun r' =>
        weightedTraceEst des pat HP.a ℓ Z i (fun j => samp j (r' j))) r) :
    Q.law.toOuterMeasure
        {r | (fun j => samp j (r j)) ∈ Good des pat HP.T₀ K ∧
          (1 / 4 : ℝ) * (2 / cs.lam + u) * HP.T₀ < ∑ i : Fin L, Q.condExp i (X i) r} ≤
      ENNReal.ofReal (2 * Real.exp (-(u * HP.b / 102))) := by
  refine (MeasureTheory.measure_mono ?_).trans
    (pred_budget_weightedTraceEst_tail des Q samp pat ℓ hmar HP hcard hZ hZtr hlam hKlam hu)
  rintro r ⟨hgood, hlt⟩
  refine ⟨hgood, ?_⟩
  have hsum : ∑ i : Fin L, Q.condExp i (X i) r ≤
      4⁻¹ * ∑ i : Fin L, Q.condExp i (fun r' =>
        weightedTraceEst des pat HP.a ℓ Z i (fun j => samp j (r' j))) r := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hX_le i r
  linarith

/-- **Single-register count tail (`[H11]` (4), (5))**: combining `pred_budget_tail_of_le` with
`LAppChernoff.Records.count_mul_tail_budget` (`η = 1`), any adapted `[0, 1]`-valued hits `X i`
dominated by `(1/4) E[Re Tr(Z C_i X_i C_i) | before i]` satisfy
`Q(samp ∈ Good ∧ (1/2)(2/λ + u) T₀ < ∑ X_i) ≤ 3 exp(-u b / 102)`. -/
theorem count_tail_of_le (des : Design (TC.Dat k)) (Q : Records L Rec)
    (samp : ∀ j, Rec j → SampleRec des) (pat : Fin L → Bool) (ℓ : SampleList)
    (hmar : HasSampleMarginal des Q samp pat ℓ) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hcard : (Finset.univ.filter fun j : Fin L => inList pat ℓ j = true).card ≤ 2 * HP.m)
    {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef) (hZtr : Z.trace.re ≤ 1)
    {K u : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4) (hu : 1 ≤ u)
    {X : Fin L → ((j : Fin L) → Rec j) → ℝ}
    (hX_ad : ∀ i, Records.DependsUpTo i (X i))
    (hX0 : ∀ i r, 0 ≤ X i r) (hX1 : ∀ i r, X i r ≤ 1)
    (hX_le : ∀ i r, Q.condExp i (X i) r ≤
      4⁻¹ * Q.condExp i (fun r' =>
        weightedTraceEst des pat HP.a ℓ Z i (fun j => samp j (r' j))) r) :
    Q.law.toOuterMeasure
        {r | (fun j => samp j (r j)) ∈ Good des pat HP.T₀ K ∧
          (1 / 2 : ℝ) * (2 / cs.lam + u) * HP.T₀ < ∑ i : Fin L, X i r} ≤
      ENNReal.ofReal (3 * Real.exp (-(u * HP.b / 102))) := by
  let B : ℝ := (1 / 4 : ℝ) * (2 / cs.lam + u) * HP.T₀
  have hB_nn : 0 ≤ B :=
    mul_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (div_nonneg (by norm_num) cs.lam_pos.le) (by linarith))) HP.T₀_pos.le
  have hsub : {r | (fun j => samp j (r j)) ∈ Good des pat HP.T₀ K ∧
        (1 / 2 : ℝ) * (2 / cs.lam + u) * HP.T₀ < ∑ i : Fin L, X i r} ⊆
      {r | (fun j => samp j (r j)) ∈ Good des pat HP.T₀ K ∧
        B < ∑ i : Fin L, Q.condExp i (X i) r} ∪
      {r | (1 + (1 : ℝ)) * B ≤ ∑ i : Fin L, X i r ∧
        ∑ i : Fin L, Q.condExp i (X i) r ≤ B} := by
    rintro r ⟨hgood, hlt⟩
    by_cases hW : ∑ i : Fin L, Q.condExp i (X i) r ≤ B
    · exact Or.inr ⟨by simp only [B]; linarith, hW⟩
    · exact Or.inl ⟨hgood, not_le.1 hW⟩
  have h1 := pred_budget_tail_of_le des Q samp pat ℓ hmar HP hcard hZ hZtr hlam hKlam hu hX_le
  have h2 := Q.count_mul_tail_budget hX_ad hX0 hX1 hB_nn (by norm_num : (0 : ℝ) ≤ 1)
  have hexp : Real.exp (-((1 : ℝ) ^ 2 * B / (2 + 1))) ≤ Real.exp (-(u * HP.b / 102)) := by
    refine Real.exp_le_exp.2 ?_
    have hlam0 : 0 ≤ 2 / cs.lam := div_nonneg (by norm_num) cs.lam_pos.le
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hb : 0 ≤ HP.b := HP.b_pos.le
    have hT : HP.T₀ = HP.b * (2 : ℝ) ^ k := rfl
    have hB_ge : u * HP.b / 4 ≤ B := by
      simp only [B, hT]
      have h1' : u ≤ 2 / cs.lam + u := by linarith
      have h2' : HP.b ≤ HP.b * (2 : ℝ) ^ k := le_mul_of_one_le_right hb h2k
      have h3' : u * HP.b ≤ (2 / cs.lam + u) * (HP.b * (2 : ℝ) ^ k) :=
        mul_le_mul h1' h2' hb (by linarith)
      linarith
    linarith
  have h2' : Q.law.toOuterMeasure
      {r | (1 + (1 : ℝ)) * B ≤ ∑ i : Fin L, X i r ∧
        ∑ i : Fin L, Q.condExp i (X i) r ≤ B} ≤
      ENNReal.ofReal (Real.exp (-(u * HP.b / 102))) :=
    h2.trans (ENNReal.ofReal_le_ofReal hexp)
  refine (MeasureTheory.measure_mono hsub).trans
    ((MeasureTheory.measure_union_le _ _).trans ((add_le_add h1 h2').trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- **Two-list predictable-budget tail with `1/n` gain (`[H11]` (6))**: if `E[X_i | before i]` is
bounded by `(4 · 2^k)⁻¹` times the sum of `weightedTraceEst` conditional expectations on two lists
`ℓ₁, ℓ₂`, then on `Good des pat HP.T₀ K` their sum exceeds `(1/2)(2/λ + u) b` with probability at
most `4 exp(-u b / 102)`. -/
theorem pred_budget_tail_of_le_two (des : Design (TC.Dat k)) (Q : Records L Rec)
    (samp : ∀ j, Rec j → SampleRec des) (pat : Fin L → Bool) (ℓ₁ ℓ₂ : SampleList)
    (hmar₁ : HasSampleMarginal des Q samp pat ℓ₁) (hmar₂ : HasSampleMarginal des Q samp pat ℓ₂)
    {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hcard₁ : (Finset.univ.filter fun j : Fin L => inList pat ℓ₁ j = true).card ≤ 2 * HP.m)
    (hcard₂ : (Finset.univ.filter fun j : Fin L => inList pat ℓ₂ j = true).card ≤ 2 * HP.m)
    {Z₁ Z₂ : CMatrix (TC.Dat k)} (hZ₁ : Z₁.PosSemidef) (hZ₁tr : Z₁.trace.re ≤ 1)
    (hZ₂ : Z₂.PosSemidef) (hZ₂tr : Z₂.trace.re ≤ 1)
    {K u : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4) (hu : 1 ≤ u)
    {X : Fin L → ((j : Fin L) → Rec j) → ℝ}
    (hX_le : ∀ i r, Q.condExp i (X i) r ≤
      (4 * (2 : ℝ) ^ k)⁻¹ *
        (Q.condExp i (fun r' =>
          weightedTraceEst des pat HP.a ℓ₁ Z₁ i (fun j => samp j (r' j))) r +
         Q.condExp i (fun r' =>
          weightedTraceEst des pat HP.a ℓ₂ Z₂ i (fun j => samp j (r' j))) r)) :
    Q.law.toOuterMeasure
        {r | (fun j => samp j (r j)) ∈ Good des pat HP.T₀ K ∧
          (1 / 2 : ℝ) * (2 / cs.lam + u) * HP.b < ∑ i : Fin L, Q.condExp i (X i) r} ≤
      ENNReal.ofReal (4 * Real.exp (-(u * HP.b / 102))) := by
  have hsub : {r | (fun j => samp j (r j)) ∈ Good des pat HP.T₀ K ∧
        (1 / 2 : ℝ) * (2 / cs.lam + u) * HP.b < ∑ i : Fin L, Q.condExp i (X i) r} ⊆
      {r | (fun j => samp j (r j)) ∈ Good des pat HP.T₀ K ∧
        (2 / cs.lam + u) * HP.T₀ < ∑ i : Fin L, Q.condExp i (fun r' =>
          weightedTraceEst des pat HP.a ℓ₁ Z₁ i (fun j => samp j (r' j))) r} ∪
      {r | (fun j => samp j (r j)) ∈ Good des pat HP.T₀ K ∧
        (2 / cs.lam + u) * HP.T₀ < ∑ i : Fin L, Q.condExp i (fun r' =>
          weightedTraceEst des pat HP.a ℓ₂ Z₂ i (fun j => samp j (r' j))) r} := by
    rintro r ⟨hgood, hlt⟩
    have hsum : ∑ i : Fin L, Q.condExp i (X i) r ≤
        (4 * (2 : ℝ) ^ k)⁻¹ *
          ((∑ i : Fin L, Q.condExp i (fun r' =>
              weightedTraceEst des pat HP.a ℓ₁ Z₁ i (fun j => samp j (r' j))) r) +
           (∑ i : Fin L, Q.condExp i (fun r' =>
              weightedTraceEst des pat HP.a ℓ₂ Z₂ i (fun j => samp j (r' j))) r)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hX_le i r
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hmul : (2 * (2 / cs.lam + u) * HP.T₀) <
        (∑ i : Fin L, Q.condExp i (fun r' =>
            weightedTraceEst des pat HP.a ℓ₁ Z₁ i (fun j => samp j (r' j))) r) +
        (∑ i : Fin L, Q.condExp i (fun r' =>
            weightedTraceEst des pat HP.a ℓ₂ Z₂ i (fun j => samp j (r' j))) r) := by
      have hpos : (0 : ℝ) < 4 * (2 : ℝ) ^ k := by positivity
      have h1 : (1 / 2 : ℝ) * (2 / cs.lam + u) * HP.b * (4 * (2 : ℝ) ^ k) =
          2 * (2 / cs.lam + u) * HP.T₀ := by
        simp only [TC.HighParams.T₀]; ring
      have h3 := lt_of_lt_of_le hlt hsum
      rwa [lt_inv_mul_iff₀ hpos, mul_comm, h1] at h3
    by_cases h1 : (2 / cs.lam + u) * HP.T₀ <
        ∑ i : Fin L, Q.condExp i (fun r' =>
          weightedTraceEst des pat HP.a ℓ₁ Z₁ i (fun j => samp j (r' j))) r
    · exact Or.inl ⟨hgood, h1⟩
    · exact Or.inr ⟨hgood, by linarith⟩
  have h1 := pred_budget_weightedTraceEst_tail des Q samp pat ℓ₁ hmar₁ HP hcard₁ hZ₁ hZ₁tr hlam hKlam hu
  have h2 := pred_budget_weightedTraceEst_tail des Q samp pat ℓ₂ hmar₂ HP hcard₂ hZ₂ hZ₂tr hlam hKlam hu
  refine (MeasureTheory.measure_mono hsub).trans
    ((MeasureTheory.measure_union_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- **Two-list count tail with `1/n` gain (`[H11]` (6))**: combining `pred_budget_tail_of_le_two`
with `LAppChernoff.Records.count_mul_tail_budget` (`η = 1`),
`Q(samp ∈ Good ∧ (2/λ + u) b < ∑ X_i) ≤ 5 exp(-u b / 102)`. -/
theorem count_tail_of_le_two (des : Design (TC.Dat k)) (Q : Records L Rec)
    (samp : ∀ j, Rec j → SampleRec des) (pat : Fin L → Bool) (ℓ₁ ℓ₂ : SampleList)
    (hmar₁ : HasSampleMarginal des Q samp pat ℓ₁) (hmar₂ : HasSampleMarginal des Q samp pat ℓ₂)
    {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hcard₁ : (Finset.univ.filter fun j : Fin L => inList pat ℓ₁ j = true).card ≤ 2 * HP.m)
    (hcard₂ : (Finset.univ.filter fun j : Fin L => inList pat ℓ₂ j = true).card ≤ 2 * HP.m)
    {Z₁ Z₂ : CMatrix (TC.Dat k)} (hZ₁ : Z₁.PosSemidef) (hZ₁tr : Z₁.trace.re ≤ 1)
    (hZ₂ : Z₂.PosSemidef) (hZ₂tr : Z₂.trace.re ≤ 1)
    {K u : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4) (hu : 1 ≤ u)
    {X : Fin L → ((j : Fin L) → Rec j) → ℝ}
    (hX_ad : ∀ i, Records.DependsUpTo i (X i))
    (hX0 : ∀ i r, 0 ≤ X i r) (hX1 : ∀ i r, X i r ≤ 1)
    (hX_le : ∀ i r, Q.condExp i (X i) r ≤
      (4 * (2 : ℝ) ^ k)⁻¹ *
        (Q.condExp i (fun r' =>
          weightedTraceEst des pat HP.a ℓ₁ Z₁ i (fun j => samp j (r' j))) r +
         Q.condExp i (fun r' =>
          weightedTraceEst des pat HP.a ℓ₂ Z₂ i (fun j => samp j (r' j))) r)) :
    Q.law.toOuterMeasure
        {r | (fun j => samp j (r j)) ∈ Good des pat HP.T₀ K ∧
          (2 / cs.lam + u) * HP.b < ∑ i : Fin L, X i r} ≤
      ENNReal.ofReal (5 * Real.exp (-(u * HP.b / 102))) := by
  let B : ℝ := (1 / 2 : ℝ) * (2 / cs.lam + u) * HP.b
  have hB_nn : 0 ≤ B :=
    mul_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (div_nonneg (by norm_num) cs.lam_pos.le) (by linarith))) HP.b_pos.le
  have hsub : {r | (fun j => samp j (r j)) ∈ Good des pat HP.T₀ K ∧
        (2 / cs.lam + u) * HP.b < ∑ i : Fin L, X i r} ⊆
      {r | (fun j => samp j (r j)) ∈ Good des pat HP.T₀ K ∧
        B < ∑ i : Fin L, Q.condExp i (X i) r} ∪
      {r | (1 + (1 : ℝ)) * B ≤ ∑ i : Fin L, X i r ∧
        ∑ i : Fin L, Q.condExp i (X i) r ≤ B} := by
    rintro r ⟨hgood, hlt⟩
    by_cases hW : ∑ i : Fin L, Q.condExp i (X i) r ≤ B
    · exact Or.inr ⟨by simp only [B]; linarith, hW⟩
    · exact Or.inl ⟨hgood, not_le.1 hW⟩
  have h1 := pred_budget_tail_of_le_two des Q samp pat ℓ₁ ℓ₂ hmar₁ hmar₂ HP hcard₁ hcard₂
    hZ₁ hZ₁tr hZ₂ hZ₂tr hlam hKlam hu hX_le
  have h2 := Q.count_mul_tail_budget hX_ad hX0 hX1 hB_nn (by norm_num : (0 : ℝ) ≤ 1)
  have hexp : Real.exp (-((1 : ℝ) ^ 2 * B / (2 + 1))) ≤ Real.exp (-(u * HP.b / 102)) := by
    refine Real.exp_le_exp.2 ?_
    have hlam0 : 0 ≤ 2 / cs.lam := div_nonneg (by norm_num) cs.lam_pos.le
    have hb : 0 ≤ HP.b := HP.b_pos.le
    have hB_ge : u * HP.b / 2 ≤ B := by
      simp only [B]
      nlinarith
    linarith
  have h2' : Q.law.toOuterMeasure
      {r | (1 + (1 : ℝ)) * B ≤ ∑ i : Fin L, X i r ∧
        ∑ i : Fin L, Q.condExp i (X i) r ≤ B} ≤
      ENNReal.ofReal (Real.exp (-(u * HP.b / 102))) :=
    h2.trans (ENNReal.ofReal_le_ofReal hexp)
  refine (MeasureTheory.measure_mono hsub).trans
    ((MeasureTheory.measure_union_le _ _).trans ((add_le_add h1 h2').trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

end AbstractTails

/-! ### `RefinesSample`: connecting record devices (`LAppRecordA`) to `HasSampleMarginal` -/

section RefinesSample

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]

/-- A `RecDevice` with sample projection `samp` **refines the sample** `sampleDevice` if at every
slot `j`, every past `r`, and every sampled pair `(ku, kv)`, the POVM elements of outcomes with
`samp j x = some (ku, kv)` sum to `(regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv))`.
Any device that only adds extra measurements on the unsampled `none` branch satisfies this. -/
def RefinesSample {L : ℕ} {Rec : Fin L → Type} [∀ j, Fintype (Rec j)]
    (des : Design (TC.Dat k)) (dev : RecDevice L (LC.Lab2 k ⊕ LC.Lab2 k) Rec)
    (samp : ∀ j, Rec j → SampleRec des) : Prop :=
  ∀ (j : Fin L) (r : (i : Fin L) → Rec i) (ku kv : Fin des.K),
    ∑ x ∈ Finset.univ.filter (fun x : Rec j => samp j x = some (ku, kv)),
        (dev.kraus j r x)ᴴ * dev.kraus j r x =
      (regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv))

variable (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  {Rec : Fin P.L → Type} [∀ j, Fintype (Rec j)]
  (des : Design (TC.Dat k)) (dev : RecDevice P.L (LC.Lab2 k ⊕ LC.Lab2 k) Rec)
  (samp : ∀ j, Rec j → SampleRec des)
  (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
  (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)

/-- Sampled-outcome fiber mass of any `RecDevice` refining `sampleDevice`, generalizing
`LAppRecord.recordLaw_prefixMass_some`. -/
theorem refinesSample_prefixMass_some (href : RefinesSample des dev samp) (i : Fin P.L)
    (r : (j : Fin P.L) → Rec j) (ku kv : Fin des.K) :
    ∑ x ∈ Finset.univ.filter (fun x : Rec i => samp i x = some (ku, kv)),
        (devLaw P dev VA VB hA hB ψ hψ).prefixMass ((i : ℕ) + 1) (Function.update r i x) =
      2⁻¹ * ((des.povm ku ⊗ₖ des.povm kv) *
        envPairState P i (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i)).trace.re := by
  let w' := LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i
  let ρ := regState (X := Fin D × P.Mem) (R := R) i w'
  calc ∑ x ∈ Finset.univ.filter (fun x : Rec i => samp i x = some (ku, kv)),
        (devLaw P dev VA VB hA hB ψ hψ).prefixMass ((i : ℕ) + 1) (Function.update r i x)
      = ∑ x ∈ Finset.univ.filter (fun x : Rec i => samp i x = some (ku, kv)),
          ((dev.kraus i r x)ᴴ * dev.kraus i r x * ρ).trace.re :=
        Finset.sum_congr rfl fun x _ => devLaw_prefixMass_succ P dev VA VB hA hB ψ hψ i r x
    _ = ((∑ x ∈ Finset.univ.filter (fun x : Rec i => samp i x = some (ku, kv)),
          (dev.kraus i r x)ᴴ * dev.kraus i r x) * ρ).trace.re := by
        rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
    _ = ((regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv)) * ρ).trace.re := by
        rw [href i r ku kv]
    _ = 2⁻¹ * ((des.povm ku ⊗ₖ des.povm kv) * envPairState P i w').trace.re := by
        have htr : ((regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv)) * ρ).trace =
            (2 : ℂ)⁻¹ * ((des.povm ku ⊗ₖ des.povm kv) * envPairState P i w').trace := by
          have hA : (regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv)) =
              Matrix.of fun c₁ c₂ =>
                match ordPart c₁, ordPart c₂ with
                | some (s₁, f₁, u₁, v₁), some (s₂, f₂, u₂, v₂) =>
                    if s₁ = s₂ ∧ f₁ = f₂ then (2 : ℂ)⁻¹ * des.povm ku u₁ u₂ * des.povm kv v₁ v₂
                    else 0
                | _, _ => 0 := by
            ext c₁ c₂
            exact regKraus_some_conjTranspose_mul des ku kv c₁ c₂
          rw [hA]
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
          let emb : Fin 2 × TC.Dat k × TC.Dat k → Option (LC.Lab2 k ⊕ LC.Lab2 k) :=
            fun q => some (sideLab (P.pattern i) (.ord q.1 q.2.1 q.2.2))
          have hemb_inj : Function.Injective emb := by
            rintro ⟨f₁, u₁, v₁⟩ ⟨f₂, u₂, v₂⟩ h
            have := congrArg ordPart h
            simp only [emb, ordPart_sideLab, Option.some.injEq, Prod.mk.injEq] at this
            exact Prod.ext this.2.1 (Prod.ext this.2.2.1 this.2.2.2)
          let F : (Fin 2 × TC.Dat k × TC.Dat k) → (Fin 2 × TC.Dat k × TC.Dat k) → ℂ :=
            fun q₁ q₂ =>
              if q₁.1 = q₂.1 then
                (2 : ℂ)⁻¹ * (des.povm ku ⊗ₖ des.povm kv) q₁.2 q₂.2 *
                  pairState P i q₁.1 w' q₂.2 q₁.2
              else 0
          have hL : ∀ c₁ c₂ : Option (LC.Lab2 k ⊕ LC.Lab2 k),
              (match ordPart c₁, ordPart c₂ with
                | some (s₁, f₁, u₁, v₁), some (s₂, f₂, u₂, v₂) =>
                    if s₁ = s₂ ∧ f₁ = f₂ then (2 : ℂ)⁻¹ * des.povm ku u₁ u₂ * des.povm kv v₁ v₂
                    else 0
                | _, _ => 0) * ρ c₂ c₁ =
              ∑ q₁ : Fin 2 × TC.Dat k × TC.Dat k, ∑ q₂ : Fin 2 × TC.Dat k × TC.Dat k,
                if c₁ = emb q₁ ∧ c₂ = emb q₂ then F q₁ q₂ else 0 := by
            intro c₁ c₂
            cases h1 : ordPart c₁ with
            | none =>
              dsimp only
              rw [zero_mul]
              symm
              refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => ?_
              split_ifs with h
              · rw [h.1, ordPart_sideLab] at h1; simp at h1
              · rfl
            | some p₁ =>
              rcases p₁ with ⟨s₁, f₁, u₁, v₁⟩
              cases h2 : ordPart c₂ with
              | none =>
                dsimp only
                rw [zero_mul]
                symm
                refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => ?_
                split_ifs with h
                · rw [h.2, ordPart_sideLab] at h2; simp at h2
                · rfl
              | some p₂ =>
                rcases p₂ with ⟨s₂, f₂, u₂, v₂⟩
                dsimp only
                by_cases hs₁ : s₁ = P.pattern i
                · subst hs₁
                  have hc₁ : c₁ = emb (f₁, u₁, v₁) := LAppCountsDirAAux.ordPart_eq_some_iff.1 h1
                  by_cases hs₂ : s₂ = P.pattern i
                  · subst hs₂
                    have hc₂ : c₂ = emb (f₂, u₂, v₂) := LAppCountsDirAAux.ordPart_eq_some_iff.1 h2
                    symm
                    rw [Finset.sum_eq_single (f₁, u₁, v₁)]
                    · rw [Finset.sum_eq_single (f₂, u₂, v₂)]
                      · rw [if_pos ⟨hc₁, hc₂⟩]
                        by_cases hf : f₁ = f₂
                        · subst hf
                          simp only [F, ρ, and_self, if_true, pairState, Matrix.of_apply,
                            Matrix.kroneckerMap_apply, hc₁, hc₂, emb, mul_assoc]
                        · simp only [F, hf, and_false, if_false, zero_mul]
                      · intro q₂ _ hq₂
                        split_ifs with h
                        · exact absurd (hemb_inj (h.2.symm.trans hc₂)) hq₂
                        · rfl
                      · intro h; exact absurd (Finset.mem_univ _) h
                    · intro q₁ _ hq₁
                      refine Finset.sum_eq_zero fun q₂ _ => ?_
                      split_ifs with h
                      · exact absurd (hemb_inj (h.1.symm.trans hc₁)) hq₁
                      · rfl
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · have hρ0 : ρ c₂ c₁ = 0 :=
                      LAppCountsDirAAux.regState_slotOp_eq_zero_of_ne_side P VA VB i
                        (devHistory P dev VA VB ψ r i) h2 hs₂
                    rw [hρ0, mul_zero]
                    symm
                    refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => ?_
                    split_ifs with h
                    · rw [h.2, ordPart_sideLab] at h2
                      simp only [Option.some.injEq, Prod.mk.injEq] at h2
                      exact absurd h2.1.symm hs₂
                    · rfl
                · by_cases hs : s₁ = s₂
                  · have hs₂ : s₂ ≠ P.pattern i := hs ▸ hs₁
                    have hρ0 : ρ c₂ c₁ = 0 :=
                      LAppCountsDirAAux.regState_slotOp_eq_zero_of_ne_side P VA VB i
                        (devHistory P dev VA VB ψ r i) h2 hs₂
                    rw [hρ0, mul_zero]
                    symm
                    refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => ?_
                    split_ifs with h
                    · rw [h.1, ordPart_sideLab] at h1
                      simp only [Option.some.injEq, Prod.mk.injEq] at h1
                      exact absurd h1.1.symm hs₁
                    · rfl
                  · simp only [hs, false_and, if_false, zero_mul]
                    symm
                    refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => ?_
                    split_ifs with h
                    · rw [h.1, ordPart_sideLab] at h1
                      simp only [Option.some.injEq, Prod.mk.injEq] at h1
                      exact absurd h1.1.symm hs₁
                    · rfl
          calc ∑ c₁, ∑ c₂,
                (match ordPart c₁, ordPart c₂ with
                  | some (s₁, f₁, u₁, v₁), some (s₂, f₂, u₂, v₂) =>
                      if s₁ = s₂ ∧ f₁ = f₂ then (2 : ℂ)⁻¹ * des.povm ku u₁ u₂ * des.povm kv v₁ v₂
                      else 0
                  | _, _ => 0) * ρ c₂ c₁
              = ∑ c₁, ∑ c₂, ∑ q₁ : Fin 2 × TC.Dat k × TC.Dat k, ∑ q₂ : Fin 2 × TC.Dat k × TC.Dat k,
                  if c₁ = emb q₁ ∧ c₂ = emb q₂ then F q₁ q₂ else 0 :=
                Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => hL c₁ c₂
            _ = ∑ q₁ : Fin 2 × TC.Dat k × TC.Dat k, ∑ q₂ : Fin 2 × TC.Dat k × TC.Dat k, F q₁ q₂ :=
                LAppCountsDirAAux.sum_pair_ite_emb emb F
            _ = (2 : ℂ)⁻¹ * ∑ p₁ : TC.Dat k × TC.Dat k, ∑ p₂ : TC.Dat k × TC.Dat k,
                  (des.povm ku ⊗ₖ des.povm kv) p₁ p₂ * envPairState P i w' p₂ p₁ := by
                have hsplit : ∑ q₁ : Fin 2 × TC.Dat k × TC.Dat k,
                      ∑ q₂ : Fin 2 × TC.Dat k × TC.Dat k, F q₁ q₂ =
                    ∑ f : Fin 2, ∑ p₁ : TC.Dat k × TC.Dat k, ∑ p₂ : TC.Dat k × TC.Dat k,
                      (2 : ℂ)⁻¹ * (des.povm ku ⊗ₖ des.povm kv) p₁ p₂ *
                        pairState P i f w' p₂ p₁ := by
                  simp only [Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun f₁ _ => Finset.sum_congr rfl fun u₁ _ =>
                    Finset.sum_congr rfl fun v₁ _ => ?_
                  rw [Finset.sum_eq_single f₁]
                  · simp [F]
                  · intro f₂ _ hf₂
                    exact Finset.sum_eq_zero fun u₂ _ => Finset.sum_eq_zero fun v₂ _ => by
                      simp [F, Ne.symm hf₂]
                  · intro h; exact absurd (Finset.mem_univ f₁) h
                rw [hsplit]
                calc ∑ f : Fin 2, ∑ p₁ : TC.Dat k × TC.Dat k, ∑ p₂ : TC.Dat k × TC.Dat k,
                        (2 : ℂ)⁻¹ * (des.povm ku ⊗ₖ des.povm kv) p₁ p₂ *
                          pairState P i f w' p₂ p₁
                    = ∑ p₁ : TC.Dat k × TC.Dat k, ∑ f : Fin 2, ∑ p₂ : TC.Dat k × TC.Dat k,
                        (2 : ℂ)⁻¹ * (des.povm ku ⊗ₖ des.povm kv) p₁ p₂ *
                          pairState P i f w' p₂ p₁ := Finset.sum_comm
                  _ = ∑ p₁ : TC.Dat k × TC.Dat k, ∑ p₂ : TC.Dat k × TC.Dat k, ∑ f : Fin 2,
                        (2 : ℂ)⁻¹ * (des.povm ku ⊗ₖ des.povm kv) p₁ p₂ *
                          pairState P i f w' p₂ p₁ :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = (2 : ℂ)⁻¹ * ∑ p₁ : TC.Dat k × TC.Dat k, ∑ p₂ : TC.Dat k × TC.Dat k,
                        (des.povm ku ⊗ₖ des.povm kv) p₁ p₂ * envPairState P i w' p₂ p₁ := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun p₁ _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun p₂ _ => ?_
                      simp only [envPairState, Matrix.sum_apply, Finset.mul_sum, mul_assoc]
        rw [htr]
        have h2 : ((2 : ℂ)⁻¹) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
        rw [h2, Complex.re_ofReal_mul]

/-- Every `RecDevice` refining `sampleDevice` has a fresh 3-design sample marginal on every list
`ℓ`, for arbitrary isometric boxes `VA, VB` and any unit input `ψ`. -/
theorem hasSampleMarginal_of_refinesSample (href : RefinesSample des dev samp)
    (ℓ : SampleList) :
    HasSampleMarginal des (devLaw P dev VA VB hA hB ψ hψ) samp P.pattern ℓ := by
  intro i r _
  let Q := devLaw P dev VA VB hA hB ψ hψ
  let pair := envPairState P i (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i)
  let ρ₀ := match ℓ with
    | .uA => QIT.partialTraceB pair
    | .uB => QIT.partialTraceB pair
    | .v  => QIT.partialTraceA pair
  let ρ : CMatrix (TC.Dat k) := (((Q.prefixMass i r)⁻¹ : ℝ) : ℂ) • ρ₀
  have hpair : pair.PosSemidef := envPairState_posSemidef P i _
  have hρ₀ : ρ₀.PosSemidef := by
    cases ℓ
    · exact QIT.partialTraceB_posSemidef hpair
    · exact QIT.partialTraceB_posSemidef hpair
    · exact QIT.partialTraceA_posSemidef hpair
  have hρ₀_tr : ρ₀.trace = pair.trace := by
    cases ℓ
    · exact QIT.partialTraceB_trace pair
    · exact QIT.partialTraceB_trace pair
    · exact QIT.partialTraceA_trace pair
  have hpm_nn : 0 ≤ Q.prefixMass i r := Q.prefixMass_nonneg i r
  refine ⟨ρ, hρ₀.smul (Complex.zero_le_real.2 (inv_nonneg.2 hpm_nn)), ?_, fun k₀ => ?_⟩
  · rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hρ₀_tr]
    have htr_le : pair.trace.re ≤ Q.prefixMass i r := by
      calc pair.trace.re
          ≤ ∑ ω, ‖(LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i) ω‖ ^ 2 :=
            trace_envPairState_le P i _
        _ ≤ ∑ ω, ‖devHistory P dev VA VB ψ r i ω‖ ^ 2 :=
            norm_slotOp_mulVec_le P VA VB hA hB i _
        _ = Q.prefixMass i r :=
            (devLaw_prefixMass P dev VA VB hA hB ψ hψ i r).symm
    by_cases h0 : Q.prefixMass i r = 0
    · rw [h0, _root_.inv_zero, zero_mul]; exact zero_le_one
    · calc (Q.prefixMass i r)⁻¹ * pair.trace.re
          ≤ (Q.prefixMass i r)⁻¹ * Q.prefixMass i r :=
            mul_le_mul_of_nonneg_left htr_le (inv_nonneg.2 hpm_nn)
        _ = 1 := inv_mul_cancel₀ h0
  · exact LAppCountsDirAAux.refinesSample_condProb_active P des dev samp VA VB hA hB ψ hψ
      (refinesSample_prefixMass_some P des dev samp VA VB hA hB ψ hψ href) ℓ i r k₀

/-- Exact conditional expectation of `weightedTraceEst` for any `RecDevice` refining `sampleDevice`,
expressed directly in terms of `envPairState` and `prefixMass`. -/
theorem condExp_weightedTraceEst_of_refinesSample (href : RefinesSample des dev samp)
    (a : ℝ) (ℓ : SampleList) (Z : CMatrix (TC.Dat k)) (i : Fin P.L)
    (r : (j : Fin P.L) → Rec j) :
    (devLaw P dev VA VB hA hB ψ hψ).condExp i
        (fun r' => weightedTraceEst des P.pattern a ℓ Z i (fun j => samp j (r' j))) r =
      if inList P.pattern ℓ i = true then
        let pair := envPairState P i (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i)
        let ρ_eff := match ℓ with
          | .uA => QIT.partialTraceB pair
          | .uB => QIT.partialTraceB pair
          | .v  => if P.pattern i then (QIT.partialTraceA pair)ᵀ else QIT.partialTraceA pair
        (2 * (devLaw P dev VA VB hA hB ψ hψ).prefixMass i r)⁻¹ *
          (Z * (Ci des P.pattern a ℓ i (fun j => samp j (r j)) * ρ_eff *
            Ci des P.pattern a ℓ i (fun j => samp j (r j)))).trace.re
      else 0 := by
  let Q := devLaw P dev VA VB hA hB ψ hψ
  let pair := envPairState P i (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i)
  let ρ₀ := match ℓ with
    | .uA => QIT.partialTraceB pair
    | .uB => QIT.partialTraceB pair
    | .v  => QIT.partialTraceA pair
  let ρ : CMatrix (TC.Dat k) := (((Q.prefixMass i r)⁻¹ : ℝ) : ℂ) • ρ₀
  have hpair : pair.PosSemidef := envPairState_posSemidef P i _
  have hρ₀ : ρ₀.PosSemidef := by
    cases ℓ
    · exact QIT.partialTraceB_posSemidef hpair
    · exact QIT.partialTraceB_posSemidef hpair
    · exact QIT.partialTraceA_posSemidef hpair
  have hρ : ρ.PosSemidef := hρ₀.smul (Complex.zero_le_real.2 (inv_nonneg.2 (Q.prefixMass_nonneg i r)))
  have hm := LAppCountsDirAAux.refinesSample_condProb_active P des dev samp VA VB hA hB ψ hψ
    (refinesSample_prefixMass_some P des dev samp VA VB hA hB ψ hψ href) ℓ i r
  rw [condExp_weightedTraceEst_eq_of_marginal des Q samp P.pattern a ℓ Z i r hρ hm]
  by_cases hin : inList P.pattern ℓ i = true
  · simp only [hin, if_true]
    have hρeff : (if ℓ = .v ∧ P.pattern i = true then ρᵀ else ρ) =
        (((Q.prefixMass i r)⁻¹ : ℝ) : ℂ) •
          (match ℓ with
            | .uA => QIT.partialTraceB pair
            | .uB => QIT.partialTraceB pair
            | .v  => if P.pattern i then (QIT.partialTraceA pair)ᵀ else QIT.partialTraceA pair) := by
      cases ℓ with
      | uA => simp only [reduceCtorEq, false_and, if_false]; rfl
      | uB => simp only [reduceCtorEq, false_and, if_false]; rfl
      | v  =>
        cases hp : P.pattern i
        · simp only [Bool.false_eq_true, and_false, if_false]; rfl
        · simp only [and_self, if_true, ρ, ρ₀, Matrix.transpose_smul]
    rw [hρeff, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul, ← mul_assoc, ← mul_inv]
    cases ℓ with
    | uA => rfl
    | uB => rfl
    | v  => rfl
  · simp only [hin, Bool.false_eq_true, if_false]

end RefinesSample

/-! ### Record types for survivors (`SurvRec`) and directional / joint tests (`DirTestRec`) -/

section RecordTypes

variable {k : ℕ}

/-- Outcome of the sample followed by a survivor filter at one slot:
`sampled ku kv`, `discard` (not a survivor), or `survive` (unsampled ordinary survivor). -/
inductive SurvRec (des : Design (TC.Dat k)) : Type
  | sampled (ku kv : Fin des.K)
  | discard
  | survive
  deriving DecidableEq

/-- Outcome of the sample followed by a survivor filter and a binary test at one slot:
`sampled ku kv`, `discard`, `survMiss` (survived, failed test), or `survHit` (survived, passed). -/
inductive DirTestRec (des : Design (TC.Dat k)) : Type
  | sampled (ku kv : Fin des.K)
  | discard
  | survMiss
  | survHit
  deriving DecidableEq

/-- Equivalence `SurvRec des ≃ (Fin des.K × Fin des.K) ⊕ Bool`. -/
def survRecEquiv (des : Design (TC.Dat k)) :
    SurvRec des ≃ (Fin des.K × Fin des.K) ⊕ Bool where
  toFun
    | .sampled ku kv => Sum.inl (ku, kv)
    | .discard => Sum.inr false
    | .survive => Sum.inr true
  invFun
    | Sum.inl (ku, kv) => .sampled ku kv
    | Sum.inr false => .discard
    | Sum.inr true => .survive
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with ⟨ku, kv⟩ | b
    · rfl
    · cases b <;> rfl

/-- Equivalence `DirTestRec des ≃ (Fin des.K × Fin des.K) ⊕ Option Bool`. -/
def dirTestRecEquiv (des : Design (TC.Dat k)) :
    DirTestRec des ≃ (Fin des.K × Fin des.K) ⊕ Option Bool where
  toFun
    | .sampled ku kv => Sum.inl (ku, kv)
    | .discard => Sum.inr none
    | .survMiss => Sum.inr (some false)
    | .survHit => Sum.inr (some true)
  invFun
    | Sum.inl (ku, kv) => .sampled ku kv
    | Sum.inr none => .discard
    | Sum.inr (some false) => .survMiss
    | Sum.inr (some true) => .survHit
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with ⟨ku, kv⟩ | o
    · rfl
    · cases o with
      | none => rfl
      | some b => cases b <;> rfl

instance instFintypeSurvRec (des : Design (TC.Dat k)) : Fintype (SurvRec des) :=
  Fintype.ofEquiv _ (survRecEquiv des).symm

instance instFintypeDirTestRec (des : Design (TC.Dat k)) : Fintype (DirTestRec des) :=
  Fintype.ofEquiv _ (dirTestRecEquiv des).symm

/-- Extract the underlying sample record from a `SurvRec`. -/
def SurvRec.sample {des : Design (TC.Dat k)} : SurvRec des → SampleRec des
  | .sampled ku kv => some (ku, kv)
  | .discard => none
  | .survive => none

/-- Indicator of survival (`survive` vs `sampled`/`discard`). -/
def SurvRec.isSurv {des : Design (TC.Dat k)} : SurvRec des → Bool
  | .survive => true
  | _ => false

/-- Forget the test outcome, projecting `DirTestRec` onto `SurvRec`. -/
def DirTestRec.toSurv {des : Design (TC.Dat k)} : DirTestRec des → SurvRec des
  | .sampled ku kv => .sampled ku kv
  | .discard => .discard
  | .survMiss => .survive
  | .survHit => .survive

/-- Extract the underlying sample record from a `DirTestRec`. -/
def DirTestRec.sample {des : Design (TC.Dat k)} (x : DirTestRec des) : SampleRec des :=
  x.toSurv.sample

/-- Indicator of a hit (`survHit`). -/
def DirTestRec.isHit {des : Design (TC.Dat k)} : DirTestRec des → Bool
  | .survHit => true
  | _ => false

@[simp] theorem DirTestRec.sample_sampled {des : Design (TC.Dat k)} (ku kv : Fin des.K) :
    (DirTestRec.sampled ku kv : DirTestRec des).sample = some (ku, kv) := rfl

@[simp] theorem DirTestRec.sample_discard {des : Design (TC.Dat k)} :
    (DirTestRec.discard : DirTestRec des).sample = none := rfl

@[simp] theorem DirTestRec.sample_survMiss {des : Design (TC.Dat k)} :
    (DirTestRec.survMiss : DirTestRec des).sample = none := rfl

@[simp] theorem DirTestRec.sample_survHit {des : Design (TC.Dat k)} :
    (DirTestRec.survHit : DirTestRec des).sample = none := rfl

theorem sum_survRec {α : Type*} [AddCommMonoid α] (des : Design (TC.Dat k))
    (f : SurvRec des → α) :
    ∑ x : SurvRec des, f x =
      (∑ ku : Fin des.K, ∑ kv : Fin des.K, f (.sampled ku kv)) + f .discard + f .survive := by
  rw [← (survRecEquiv des).symm.sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, survRecEquiv,
    Equiv.coe_fn_symm_mk]
  abel

theorem sum_dirTestRec {α : Type*} [AddCommMonoid α] (des : Design (TC.Dat k))
    (f : DirTestRec des → α) :
    ∑ x : DirTestRec des, f x =
      (∑ ku : Fin des.K, ∑ kv : Fin des.K, f (.sampled ku kv)) +
        f .discard + f .survMiss + f .survHit := by
  rw [← (dirTestRecEquiv des).symm.sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool,
    dirTestRecEquiv, Equiv.coe_fn_symm_mk]
  abel

/-- Real-valued hit indicator `1[x = survHit]` (`0` or `1`). -/
def hitIndicator {des : Design (TC.Dat k)} (x : DirTestRec des) : ℝ :=
  if x = .survHit then 1 else 0

/-- Total number of `survHit` slots in a test record sequence (`ℕ`). -/
def hitCount {L : ℕ} {des : Design (TC.Dat k)} (r : Fin L → DirTestRec des) : ℕ :=
  (Finset.univ.filter fun i : Fin L => r i = .survHit).card

theorem sum_hitIndicator_eq_hitCount {L : ℕ} {des : Design (TC.Dat k)}
    (r : Fin L → DirTestRec des) :
    ∑ i : Fin L, hitIndicator (r i) = (hitCount r : ℝ) := by
  simp [hitIndicator, hitCount]

theorem hitIndicator_eq_indicator {L : ℕ} {des : Design (TC.Dat k)} (i : Fin L)
    (r : Fin L → DirTestRec des) :
    hitIndicator (r i) =
      ({r' : Fin L → DirTestRec des | r' i = .survHit}).indicator (fun _ => (1 : ℝ)) r := by
  by_cases h : r i = .survHit <;> simp [hitIndicator, h]

theorem hitIndicator_nonneg {des : Design (TC.Dat k)} (x : DirTestRec des) :
    0 ≤ hitIndicator x := by
  unfold hitIndicator; split_ifs <;> norm_num

theorem hitIndicator_le_one {des : Design (TC.Dat k)} (x : DirTestRec des) :
    hitIndicator x ≤ 1 := by
  unfold hitIndicator; split_ifs <;> norm_num

theorem hitIndicator_dependsUpTo {L : ℕ} {des : Design (TC.Dat k)} (i : Fin L) :
    Records.DependsUpTo i (fun r : Fin L → DirTestRec des => hitIndicator (r i)) :=
  fun _ _ h => congrArg hitIndicator (h i le_rfl)

end RecordTypes

end

end Indefinite.LApp
