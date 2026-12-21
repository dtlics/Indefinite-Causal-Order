import Indefinite.LAppCountsA

/-!
# From counts to Bell tests (`LAppCounts`, `[H13]`, `eq:counts`)

Tier C module `LAppCounts` (claim `[H13]`, `eq:counts`).  The Gaussian second moment, directional
indicator bounds, site count projections, and deterministic register-level Bell-sum operator
inequalities (`survivor_bell_sum`, `gamma_mgf_counts`, `bellSites_le_countProj`,
`bellSites_sub_le_countProj`, `regBellSum_le_countProj`, `regBellSum_sub_le_countProj`) live in
`Indefinite.LAppCountsA`, imported and re-exported here; consumers (`LAppUncorrected`,
`LAppCoherent`) import only `Indefinite.LAppCounts`.

**Paper.**  Appendix E (`sections/sampling.tex`), subsection `app:counts` ("From counts to Bell
tests", lines 150–185), eq. `(counts)`:
* "The sum of Bell projectors against any center `Y` is the compression of `Dᵀ/n - I`.  The
  directional bound `O(T₀)` thus becomes `O(T₀/n) = O(b)` by gamma concentration and a `1/4`-net.
  Undoing the extra measurement that defined the survivors gives the corresponding bound on the
  weighted tests, `∑_i Φ_{Y i} ≲ b I`, `∑_i J_i² ≲ ∑_i J_i⁺ ≲ b I` on the corresponding lists of
  survivors and ordinary positions, respectively.  These are quadratic form bounds on the
  indicated histories.  For example, `∑_i ‖J_i ξ‖₂² ≤ C b ‖ξ‖₂² + e^{-Ω(b)}` for an unnormalized
  history `ξ` from a unit vector ... The error is additive before any conditioning."

**Plan.**  Tier C outline Part 5.8 (row `LAppCounts`: imports `LAppCountsDir`,
`LAppGaussMGF`, `LAppSymExt`, `LAppNet`; consumers `LAppUncorrected`, `LAppCoherent`), Part 6
rows X5, X7, X9; lower-bound appendix outline claim `[H13]` (Part 1.D and Part 2.D steps (1)–(6))
and §5.4 entry `LAppCounts` (`survivor_bell_sum`, `gamma_mgf_counts`, `counts_bell`, `counts_J`).

## Names (plan → Lean)

| plan | here / `LAppCountsA` |
|---|---|
| `survivor_bell_sum` | `survivor_bell_sum` (`LAppCountsA`) |
| `gamma_mgf_counts` | `gamma_mgf_counts` (`LAppCountsA`) |
| `counts_bell` (`[H13]` (1)–(4)) | `counts_bell`, `counts_bell_uniform`, `counts_bell_countLE` |
| undo survivor filter `C_i/2` (`[H13]` (5)) | `undo_survFilter_bellSum`, `counts_weighted_bell` |
| `counts_J` (`[H13]` (6)) | `counts_JPlus`, `counts_J`, `counts_J_countLE` |
| abstract tail-to-Bell-sum (for `[H14]`, `[H15]`) | `bellSum_of_count_tails`, `bellSum_sub_of_count_tails`, `regCountProj_sum_le` |

## Conventions

* **Sample-dependent contractions `B`:** the circuit bounds (`counts_bell`, `counts_weighted_bell`,
  `counts_JPlus`, `counts_J`) accept an arbitrary family of contractions
  `B : SampleSeq P.L des → CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k))` (`‖B r‖ ≤ 1`)
  commuting with all environment-register operators on the masked slots (`hB_comm`).  This covers
  unprojected runs (`B r = 1`), output/reference contractions (`sysRefOp P R B₀`: `Π`, `Π_⊥`,
  `C_π†`), conditioning on any sample event (`1_{r ∈ E}`), and contractions on non-mask
  environment registers simultaneously — giving `C b ‖ξ‖²` on the good term and an additive
  `C exp(-b)` error independent of `B`.
* **Unsampled ordinary restriction `o_i`:** on `recFinal`, an unsampled ordinary call at slot `i`
  is `r i = none` together with `ordSideOp P R k i := envRegOp i (ordPairOp (P.pattern i) 1)`,
  which coincides on `recFinal` with `envRegOp i (ordProj k)` (`ordSideOp_mulVec_recFinal_eq`).
* **Small-`λ` hypothesis `cs.lam ≤ 1 / 160`:** fixes the internal good-sample level `K = 40`
  (`40 * cs.lam ≤ 1 / 4`, `cs.lam ≤ 1 / 8 ≤ 1 / 4`), valid for all `k : ℕ` (including `k = 0`)
  and `P.L = 0`.
* **Consumers:**
  * `LAppUncorrected` (`[H14]`): `regBellSum_sub_le_countProj` (`LAppCountsA`),
    `bellSum_sub_of_count_tails`, `envRegOp_ordPairOp_liftList_eq`, `ordSideOp`, `sysRefOp`.
  * `LAppCoherent` (`[H15]`): `regBellSum_le_countProj` (`LAppCountsA`),
    `bellSum_of_count_tails`, `regCountProj_sum_le`, `undo_survFilter_bellSum`,
    `regPresProj_mulVec_survOut`, `regCountProj_survOut_eq_sum_dirTestOut`,
    `sum_regCountProj_survOut_submask`, `counts_bell`, `counts_JPlus`, `counts_J`.
  * `LAppSignedF` (`[H21]` FL36): re-exports `LAppGaussMGF.trace_tail_gaussD` and
    `LAppGaussMGF.gaussTs_exp_trace_gaussD`.

## Proof routes

* `regCountProj_sum_le`: `Q := regCountProj ℛ S z K` is an orthogonal projection
  (`regCountProj_isHermitian`, `regCountProj_mul_regCountProj`), so
  `Re ⟨w, Q w⟩ = ∑ x, ‖(Q *ᵥ w) x‖²`; apply Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`)
  coordinatewise on `∑ j ∈ I, (Q *ᵥ ξ j) x`.
* `bellSum_of_count_tails`, `bellSum_sub_of_count_tails`: split `∑ ω` into `ω ∈ G` and `ω ∈ Gᶜ`.
  On `ω ∈ G`, apply `regBellSum_le_countProj` / `regBellSum_sub_le_countProj`, simplify
  `regPresProj *ᵥ ξ ω = ξ ω` (`hsupp`), bound `(S ω).card ≤ mMax` and `‖M ω‖ ≤ M_norm`, sum over
  `ω ∈ G`, swap sums over `ω` and `z ∈ sphereNet`, and substitute `hdir`.  On `ω ∈ Gᶜ`, use
  `ℛ.bellAt Y a ≤ 1` (`bellAt_isHermitian`, `bellAt_mul_self`) and `‖ℛ.op1 Y (M ω)‖ ≤ ‖M ω‖`
  (every lawful `ℓ.op` is a contraction on L2 operator norm), then substitute `hbad`.
* `envRegOp_ordPairOp_liftList_eq`: entrywise using `envRegOp_apply`, `ordPairOp_apply`,
  `TC.Regs.cfg_get_slotIn`/`_slotOut`, `TC.Regs.cfg_set_slotIn`/`_slotOut`, `LC.Lab2.uField`/`vField`.
* `survStepKraus_fiber_complete`: split on `r j = some (ku, kv)` (filter is `{.sampled ku kv}`,
  Kraus is `1`) vs `r j = none` (filter is `{.discard, .survive}`; when `mask j = true`, apply
  `ordPairSurv_complete` with `‖(2⁻¹ : ℂ) • effWeight‖ ≤ 1` from `norm_Ci_le`; when `mask j = false`,
  `1ᴴ * 1 + 0ᴴ * 0 = 1`).
* `sum_normSq_survOut_fiber`, `sum_regCountProj_survOut_submask`, `undo_survFilter_bellSum`:
  write `envTensorOut` as a product of commuting `envRegOp j` over `j : Fin P.L`, sum over the
  free fiber coordinates one slot at a time using `survStepKraus_fiber_complete`, and for
  `undo_survFilter_bellSum` rewrite the active slot `i` via `envRegOp_ordPairOp_liftList_eq`
  (`effWeight` Hermitian by `Ci_isHermitian`).
* `regPresProj_mulVec_survOut`, `regCountProj_survOut_eq_sum_dirTestOut`: if
  `∃ j ∈ survSlots rs, mask j = false`, then `survOut rs = 0`; otherwise use
  `envRegOp_ordPairOp_liftList_eq`, `dirTestStepKraus_vecMulVec_hit`/`_miss`, and the bijection
  `rd ↦ (univ.filter (fun j => rd j = .survHit)).image (listAddr ℓ)` between
  `{rd | rd.toSurv = rs ∧ hitCount rd = K}` and `(survAddrs ℓ rs).powersetCard K`.
* `counts_bell_uniform`: apply `bellSum_of_count_tails` on `ι = Fin P.L → SurvRec des` with
  `S rs = survAddrs ℓ rs`, `G = univ.filter (fun rs => (fun j => (rs j).sample) ∈ Good des P.pattern HP.T₀ 40)`,
  `mMax = 2 * HP.m`, `K₀ = ⌊(1/2)(2/cs.lam + 1020) HP.T₀⌋`, `u = 2^k + K₀`,
  `α = Real.exp (-(2 * HP.b))`.  Verify `hdir` via `regCountProj_survOut_eq_sum_dirTestOut`,
  `hB_comm`, `hB_norm`, `devFinal_dirTest_eq`, and `LAppCountsDir.dir_count_le` (`K = 40`,
  `u = 1020`), and `hbad` via `sum_normSq_survOut_fiber` and `LAppGoodSamples.bad_mass_le_exp`
  (`K = 40`).  Bound the numerical constants with `Real.sum_le_exp_of_nonneg` at degrees `3` and
  `5`, `card_sphereNet_le_exp`, `HP.n_le_b`, `HP.m_le_b_cube`, and `Nat.lt_floor_add_one`.
* `counts_bell`: split `survAddrs ℓ rs` into `A`-slots (`!P.pattern j`) and `B`-slots (`P.pattern j`),
  apply `bellSum_of_count_tails` to each half using `sum_regCountProj_survOut_submask` to collapse
  the complementary parity's survivor filter onto the uniform-parity `survDevice`, and add the two
  bounds (`2 * (4/λ + 2100) = 8/λ + 4200`, `2 * 42 = 84`).
* `counts_weighted_bell`, `counts_JPlus`, `counts_J`: algebraic combinations of `counts_bell`,
  `undo_survFilter_bellSum`, `sum_normSq_survOut_fiber`, `LAppCalibration.JiPlus_le`,
  `LAppCalibration.Ji_sq_le`, and `LAppCalibrationA.c_le` (`ci ≤ 3`).
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix QIT MeasureTheory

namespace Indefinite.LApp

noncomputable section

/-! ### Abstract tail-to-Bell-sum conversion (for `LAppCounts`, `LAppUncorrected`, `LAppCoherent`) -/

section AbstractTailToBell

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}

/-- **Coherent-sum inequality on a count projection** (for `LAppCoherent`, `[H15]`):
since `regCountProj ℛ S z K` is an orthogonal projection, the squared projection norm of a sum of
`|I|` vectors is at most `|I|` times the sum of their individual squared projection norms. -/
theorem regCountProj_sum_le (ℛ : TC.Regs Ω L k) (S : Finset (TC.Addr L))
    {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1) (K : ℕ) (I : Finset ι) (ξ : ι → Ω → ℂ) :
    (star (∑ j ∈ I, ξ j) ⬝ᵥ (regCountProj ℛ S z K *ᵥ ∑ j ∈ I, ξ j)).re ≤
      (I.card : ℝ) * ∑ j ∈ I, (star (ξ j) ⬝ᵥ (regCountProj ℛ S z K *ᵥ ξ j)).re := by
  let Q := regCountProj ℛ S z K
  have hQh : Qᴴ = Q := (regCountProj_isHermitian ℛ S z K).eq
  have hQsq : Q * Q = Q := by simpa using regCountProj_mul_regCountProj ℛ S hz K K
  have hnorm : ∀ w : Ω → ℂ, (star w ⬝ᵥ (Q *ᵥ w)).re = ∑ x : Ω, ‖(Q *ᵥ w) x‖ ^ 2 := by
    intro w
    have h1 : star w ⬝ᵥ (Q *ᵥ w) = star (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQh, hQsq]
    rw [h1, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, ← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [show regCountProj ℛ S z K = Q from rfl, hnorm (∑ j ∈ I, ξ j)]
  simp_rw [hnorm]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hlin : (Q *ᵥ ∑ j ∈ I, ξ j) x = ∑ j ∈ I, (Q *ᵥ ξ j) x := by
    rw [Matrix.mulVec_sum, Finset.sum_apply]
  rw [hlin]
  calc ‖∑ j ∈ I, (Q *ᵥ ξ j) x‖ ^ 2
      ≤ (∑ j ∈ I, ‖(Q *ᵥ ξ j) x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ j ∈ I, (1 : ℝ) * ‖(Q *ᵥ ξ j) x‖) ^ 2 := by simp
    _ ≤ (∑ _j ∈ I, (1 : ℝ) ^ 2) * ∑ j ∈ I, ‖(Q *ᵥ ξ j) x‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (fun j => ‖(Q *ᵥ ξ j) x‖)
    _ = (I.card : ℝ) * ∑ j ∈ I, ‖(Q *ᵥ ξ j) x‖ ^ 2 := by simp

omit [DecidableEq Ω] in
private theorem re_quad_le_of_le {A B : Matrix Ω Ω ℂ} (hAB : A ≤ B) (v : Ω → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).re ≤ (star v ⬝ᵥ (B *ᵥ v)).re := by
  have h := (Complex.nonneg_iff.1 ((Matrix.le_iff.1 hAB).dotProduct_mulVec_nonneg v)).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at h
  linarith

private theorem re_star_dotProduct_self_eq {α : Type*} [Fintype α] (v : α → ℂ) :
    (star v ⬝ᵥ v).re = ∑ x, ‖v x‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem norm_lens_op_le {α V : Type*} [Fintype α] [DecidableEq α]
    [Fintype V] [DecidableEq V] {ℓ : TC.Lens α V} (hℓ : ℓ.Lawful) (A : Matrix V V ℂ) :
    ‖ℓ.op A‖ ≤ ‖A‖ := by
  refine TC.norm_le_of_sum_norm_sq_le (norm_nonneg A) fun v => ?_
  have hAA_herm : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have hAA_le : Aᴴ * A ≤ ((‖A‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix V V ℂ) := by
    have hn : ‖Aᴴ * A‖ ≤ ‖A‖ ^ 2 := by
      calc ‖Aᴴ * A‖ ≤ ‖Aᴴ‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
        _ = ‖A‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose, sq]
    simpa only [Complex.real_smul] using (neg_smul_one_le_of_norm_le hAA_herm hn).2
  have hlift := LAppCountsAAux.lens_op_mono hℓ hAA_le
  rw [TC.Lens.op_mul hℓ, ← TC.Lens.op_conjTranspose hℓ, TC.Lens.op_smul] at hlift
  have hone_le : ℓ.op (1 : Matrix V V ℂ) ≤ 1 := by
    rw [Matrix.le_iff]
    have hH : (1 - ℓ.op (1 : Matrix V V ℂ))ᴴ = 1 - ℓ.op (1 : Matrix V V ℂ) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, TC.Lens.op_conjTranspose hℓ,
        Matrix.conjTranspose_one]
    have hsq : (1 - ℓ.op (1 : Matrix V V ℂ)) * (1 - ℓ.op (1 : Matrix V V ℂ)) =
        1 - ℓ.op (1 : Matrix V V ℂ) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        ← TC.Lens.op_mul hℓ]
      abel
    rw [← hsq]; nth_rw 1 [← hH]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have htot : (ℓ.op A)ᴴ * ℓ.op A ≤ ((‖A‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix α α ℂ) := by
    refine hlift.trans ?_
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.1 hone_le).smul (Complex.zero_le_real.mpr (sq_nonneg _))
  have hq := re_quad_le_of_le htot v
  have hL : (star v ⬝ᵥ (((ℓ.op A)ᴴ * ℓ.op A) *ᵥ v)).re = ∑ x, ‖(ℓ.op A *ᵥ v) x‖ ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
      re_star_dotProduct_self_eq]
  have hR : (star v ⬝ᵥ ((((‖A‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix α α ℂ)) *ᵥ v)).re =
      ‖A‖ ^ 2 * ∑ x, ‖v x‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul, re_star_dotProduct_self_eq]
  rw [hL, hR] at hq
  exact hq

/-- **Abstract one-sided Bell-sum bound from directional count tails** (`[H13]` (1)–(4), `[H15]`):
for any finite family of vectors `ξ : ι → Ω → ℂ`, partner finsets `S ω` (`Y ∉ S ω`, `|S ω| ≤ mMax`),
and good event `G : Finset ι` on which `regPresProj ℛ (S ω) *ᵥ ξ ω = ξ ω`, uniform upper-count
tails `ε_dir` on `G` and bad-event squared mass `ε_bad` on `Gᶜ` yield a bound on
`∑ ω, ∑ a ∈ S ω, Re ⟨ξ ω, Φ_{Y a} (ξ ω)⟩` with no loss on the good part. -/
theorem bellSum_of_count_tails [Fintype ι] [DecidableEq ι]
    (ℛ : TC.Regs Ω L k) (Y : TC.Addr L) (S : ι → Finset (TC.Addr L))
    (hY : ∀ ω, Y ∉ S ω) {mMax : ℕ} (hmMax : ∀ ω, (S ω).card ≤ mMax)
    (ξ : ι → Ω → ℂ) (G : Finset ι)
    (hsupp : ∀ ω ∈ G, regPresProj ℛ (S ω) *ᵥ ξ ω = ξ ω)
    (K₀ : ℕ) {u α ε_dir ε_bad : ℝ} (hu : 0 ≤ u) (hα : 0 < α)
    (hdir : ∀ z ∈ sphereNet (TC.Dat k),
      ∑ ω ∈ G,
        ∑ K ∈ (Finset.range ((S ω).card + 1)).filter (fun K => K₀ < K),
          (star (ξ ω) ⬝ᵥ (regCountProj ℛ (S ω) (WithLp.ofLp z) K *ᵥ ξ ω)).re ≤ ε_dir)
    (hbad : ∑ ω ∈ Gᶜ, ∑ x, ‖ξ ω x‖ ^ 2 ≤ ε_bad) :
    let n : ℝ := (2 : ℝ) ^ k
    ∑ ω, ∑ a ∈ S ω, (star (ξ ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ ξ ω)).re ≤
      (2 * (n + K₀ + u) / n +
        α / (2 * n) * (n ^ 2 + mMax) * (n ^ 2 + mMax + 1) +
        ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) *
          Real.exp (-(u ^ 2 / (2 * (n + K₀ + u))))) * (∑ ω, ∑ x, ‖ξ ω x‖ ^ 2) +
      ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) * ε_dir +
      (mMax : ℝ) * ε_bad := by
  intro n
  have hn : 0 < n := by positivity
  let c0 : ℝ := 2 * (n + K₀ + u) / n +
    α / (2 * n) * (n ^ 2 + mMax) * (n ^ 2 + mMax + 1) +
    ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) *
      Real.exp (-(u ^ 2 / (2 * (n + K₀ + u))))
  have hc0_nn : 0 ≤ c0 := by positivity
  have hgood_pt : ∀ ω ∈ G,
      ∑ a ∈ S ω, (star (ξ ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ ξ ω)).re ≤
        c0 * (∑ x, ‖ξ ω x‖ ^ 2) +
        (2 * α * n)⁻¹ * ∑ z ∈ sphereNet (TC.Dat k),
          ∑ K ∈ (Finset.range ((S ω).card + 1)).filter (fun K => K₀ < K),
            (star (ξ ω) ⬝ᵥ (regCountProj ℛ (S ω) (WithLp.ofLp z) K *ᵥ ξ ω)).re := by
    intro ω hω
    have hL_eq : ∑ a ∈ S ω, (star (ξ ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ ξ ω)).re =
        (star (ξ ω) ⬝ᵥ ((regPresProj ℛ (S ω) * Ssum ℛ Y (S ω) * regPresProj ℛ (S ω)) *ᵥ ξ ω)).re := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsupp ω hω,
        Matrix.dotProduct_mulVec, ← (regPresProj_isHermitian ℛ (S ω)).eq, ← Matrix.star_mulVec,
        hsupp ω hω]
      rw [Ssum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    have hreg := re_quad_le_of_le (regBellSum_le_countProj ℛ (hY ω) K₀ hu hα) (ξ ω)
    rw [hL_eq]
    have hR_eval : (star (ξ ω) ⬝ᵥ
        (((((2 * (n + K₀ + u) / n +
            α / (2 * n) * (n ^ 2 + (S ω).card) * (n ^ 2 + (S ω).card + 1) +
            ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) *
              Real.exp (-(u ^ 2 / (2 * (n + K₀ + u))))) : ℝ) : ℂ) • regPresProj ℛ (S ω) +
          (((2 * α * n)⁻¹ : ℝ) : ℂ) •
            ∑ z ∈ sphereNet (TC.Dat k),
              ∑ K ∈ (Finset.range ((S ω).card + 1)).filter (fun K => K₀ < K),
                regCountProj ℛ (S ω) (WithLp.ofLp z) K) *ᵥ ξ ω)).re =
        (2 * (n + K₀ + u) / n +
          α / (2 * n) * (n ^ 2 + (S ω).card) * (n ^ 2 + (S ω).card + 1) +
          ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) *
            Real.exp (-(u ^ 2 / (2 * (n + K₀ + u))))) * (∑ x, ‖ξ ω x‖ ^ 2) +
        (2 * α * n)⁻¹ * ∑ z ∈ sphereNet (TC.Dat k),
          ∑ K ∈ (Finset.range ((S ω).card + 1)).filter (fun K => K₀ < K),
            (star (ξ ω) ⬝ᵥ (regCountProj ℛ (S ω) (WithLp.ofLp z) K *ᵥ ξ ω)).re := by
      simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, hsupp ω hω,
        re_star_dotProduct_self_eq, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    rw [hR_eval] at hreg
    have hm : ((S ω).card : ℝ) ≤ (mMax : ℝ) := by exact_mod_cast hmMax ω
    have hcoeff_le : 2 * (n + K₀ + u) / n +
          α / (2 * n) * (n ^ 2 + (S ω).card) * (n ^ 2 + (S ω).card + 1) +
          ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) *
            Real.exp (-(u ^ 2 / (2 * (n + K₀ + u)))) ≤ c0 := by
      dsimp only [c0]
      have hmul : (n ^ 2 + ((S ω).card : ℝ)) * (n ^ 2 + ((S ω).card : ℝ) + 1) ≤
          (n ^ 2 + (mMax : ℝ)) * (n ^ 2 + (mMax : ℝ) + 1) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have hsc : α / (2 * n) * (n ^ 2 + (S ω).card) * (n ^ 2 + (S ω).card + 1) ≤
          α / (2 * n) * (n ^ 2 + mMax) * (n ^ 2 + mMax + 1) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left hmul (by positivity)
      linarith
    exact hreg.trans (add_le_add
      (mul_le_mul_of_nonneg_right hcoeff_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) le_rfl)
  have hgood : ∑ ω ∈ G, ∑ a ∈ S ω, (star (ξ ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ ξ ω)).re ≤
      c0 * (∑ ω, ∑ x, ‖ξ ω x‖ ^ 2) + ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) * ε_dir := by
    calc ∑ ω ∈ G, ∑ a ∈ S ω, (star (ξ ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ ξ ω)).re
        ≤ ∑ ω ∈ G, (c0 * (∑ x, ‖ξ ω x‖ ^ 2) +
            (2 * α * n)⁻¹ * ∑ z ∈ sphereNet (TC.Dat k),
              ∑ K ∈ (Finset.range ((S ω).card + 1)).filter (fun K => K₀ < K),
                (star (ξ ω) ⬝ᵥ (regCountProj ℛ (S ω) (WithLp.ofLp z) K *ᵥ ξ ω)).re) :=
          Finset.sum_le_sum hgood_pt
      _ = c0 * (∑ ω ∈ G, ∑ x, ‖ξ ω x‖ ^ 2) +
            (2 * α * n)⁻¹ * ∑ z ∈ sphereNet (TC.Dat k),
              ∑ ω ∈ G,
                ∑ K ∈ (Finset.range ((S ω).card + 1)).filter (fun K => K₀ < K),
                  (star (ξ ω) ⬝ᵥ (regCountProj ℛ (S ω) (WithLp.ofLp z) K *ᵥ ξ ω)).re := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          congr 2; exact Finset.sum_comm
      _ ≤ c0 * (∑ ω, ∑ x, ‖ξ ω x‖ ^ 2) +
            (2 * α * n)⁻¹ * ∑ _z ∈ sphereNet (TC.Dat k), ε_dir :=
          add_le_add
            (mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              hc0_nn)
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdir) (by positivity))
      _ = c0 * (∑ ω, ∑ x, ‖ξ ω x‖ ^ 2) +
            ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) * ε_dir := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hbad_sum : ∑ ω ∈ Gᶜ, ∑ a ∈ S ω, (star (ξ ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ ξ ω)).re ≤
      (mMax : ℝ) * ε_bad := by
    have hpt : ∀ ω ∈ Gᶜ, ∑ a ∈ S ω, (star (ξ ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ ξ ω)).re ≤
        (mMax : ℝ) * ∑ x, ‖ξ ω x‖ ^ 2 := by
      intro ω _
      have hbell_le : ∀ a ∈ S ω, (star (ξ ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ ξ ω)).re ≤ ∑ x, ‖ξ ω x‖ ^ 2 := by
        intro a ha
        have hYa : Y ≠ a := fun h => hY ω (h ▸ ha)
        have hle1 : ℛ.bellAt Y a ≤ 1 := by
          rw [Matrix.le_iff]
          have hH : (1 - ℛ.bellAt Y a)ᴴ = 1 - ℛ.bellAt Y a :=
            (Matrix.isHermitian_one.sub (ℛ.bellAt_isHermitian hYa)).eq
          have hsq : (1 - ℛ.bellAt Y a) * (1 - ℛ.bellAt Y a) = 1 - ℛ.bellAt Y a := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              ℛ.bellAt_mul_self hYa]
            abel
          rw [← hsq]; nth_rw 1 [← hH]
          exact Matrix.posSemidef_conjTranspose_mul_self _
        have hq := re_quad_le_of_le hle1 (ξ ω)
        rwa [Matrix.one_mulVec, re_star_dotProduct_self_eq] at hq
      calc ∑ a ∈ S ω, (star (ξ ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ ξ ω)).re
          ≤ ∑ _a ∈ S ω, ∑ x, ‖ξ ω x‖ ^ 2 := Finset.sum_le_sum hbell_le
        _ = ((S ω).card : ℝ) * ∑ x, ‖ξ ω x‖ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (mMax : ℝ) * ∑ x, ‖ξ ω x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hmMax ω)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc ∑ ω ∈ Gᶜ, ∑ a ∈ S ω, (star (ξ ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ ξ ω)).re
        ≤ ∑ ω ∈ Gᶜ, (mMax : ℝ) * ∑ x, ‖ξ ω x‖ ^ 2 := Finset.sum_le_sum hpt
      _ = (mMax : ℝ) * ∑ ω ∈ Gᶜ, ∑ x, ‖ξ ω x‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (mMax : ℝ) * ε_bad := mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg _)
  rw [← Finset.sum_add_sum_compl G]
  linarith

open Classical in
/-- **Abstract centered Bell-sum bound from two-sided count tails** (for `LAppUncorrected`,
`[H14]` (1)–(2)): relative to any family of Hermitian matrices `M ω` with `‖M ω‖ ≤ M_norm`,
two-sided directional count deviations `|K - z† (M ω) z| > d` on `G` and bad-event mass `ε_bad`
on `Gᶜ` bound `∑ ω, (∑_{a ∈ S ω} ⟨Φ_{Y a}⟩_{ξ ω} - n⁻¹ ⟨(M ω)_Y⟩_{ξ ω})`. -/
theorem bellSum_sub_of_count_tails [Fintype ι] [DecidableEq ι]
    (ℛ : TC.Regs Ω L k) (Y : TC.Addr L) (S : ι → Finset (TC.Addr L))
    (hY : ∀ ω, Y ∉ S ω) {mMax : ℕ} (hmMax : ∀ ω, (S ω).card ≤ mMax)
    (M : ι → CMatrix (TC.Dat k)) (hM : ∀ ω, (M ω).IsHermitian)
    {M_norm : ℝ} (hM_norm0 : 0 ≤ M_norm) (hM_norm : ∀ ω, ‖M ω‖ ≤ M_norm)
    (ξ : ι → Ω → ℂ) (G : Finset ι)
    (hsupp : ∀ ω ∈ G, regPresProj ℛ (S ω) *ᵥ ξ ω = ξ ω)
    {d u α ε_dir ε_bad : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) (hα : 0 < α)
    (hdir : ∀ z ∈ sphereNet (TC.Dat k),
      ∑ ω ∈ G,
        ∑ K ∈ (Finset.range ((S ω).card + 1)).filter (fun K : ℕ => d < |(K : ℝ) - reQuad (M ω) z|),
          (star (ξ ω) ⬝ᵥ (regCountProj ℛ (S ω) (star (WithLp.ofLp z)) K *ᵥ ξ ω)).re ≤ ε_dir)
    (hbad : ∑ ω ∈ Gᶜ, ∑ x, ‖ξ ω x‖ ^ 2 ≤ ε_bad) :
    let n : ℝ := (2 : ℝ) ^ k
    ∑ ω, (∑ a ∈ S ω, (star (ξ ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ ξ ω)).re -
        n⁻¹ * (star (ξ ω) ⬝ᵥ (ℛ.op1 Y (M ω) *ᵥ ξ ω)).re) ≤
      (2 * (d + u) / n +
        α / n * ((n ^ 2 + mMax) * (n ^ 2 + mMax + 1) + (n + M_norm) ^ 2) +
        ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
          Real.exp (-(u ^ 2 / (2 * (n + mMax + u))))) * (∑ ω, ∑ x, ‖ξ ω x‖ ^ 2) +
      ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) * ε_dir +
      ((mMax : ℝ) + M_norm / n) * ε_bad := by
  intro n
  have hn : 0 < n := by positivity
  let c0 : ℝ := 2 * (d + u) / n +
    α / n * ((n ^ 2 + mMax) * (n ^ 2 + mMax + 1) + (n + M_norm) ^ 2) +
    ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
      Real.exp (-(u ^ 2 / (2 * (n + mMax + u))))
  have hc0_nn : 0 ≤ c0 := by positivity
  have hgood_pt : ∀ ω ∈ G,
      ∑ a ∈ S ω, (star (ξ ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ ξ ω)).re -
          n⁻¹ * (star (ξ ω) ⬝ᵥ (ℛ.op1 Y (M ω) *ᵥ ξ ω)).re ≤
        c0 * (∑ x, ‖ξ ω x‖ ^ 2) +
        (2 * α * n)⁻¹ * ∑ z ∈ sphereNet (TC.Dat k),
          ∑ K ∈ (Finset.range ((S ω).card + 1)).filter (fun K : ℕ => d < |(K : ℝ) - reQuad (M ω) z|),
            (star (ξ ω) ⬝ᵥ (regCountProj ℛ (S ω) (star (WithLp.ofLp z)) K *ᵥ ξ ω)).re := by
    intro ω hω
    have hL_eq : ∑ a ∈ S ω, (star (ξ ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ ξ ω)).re -
          n⁻¹ * (star (ξ ω) ⬝ᵥ (ℛ.op1 Y (M ω) *ᵥ ξ ω)).re =
        (star (ξ ω) ⬝ᵥ ((regPresProj ℛ (S ω) * Ssum ℛ Y (S ω) * regPresProj ℛ (S ω) -
          ((n⁻¹ : ℝ) : ℂ) • (ℛ.op1 Y (M ω) * regPresProj ℛ (S ω))) *ᵥ ξ ω)).re := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
      congr 1
      · rw [← Matrix.mulVec_mulVec (ξ ω) (regPresProj ℛ (S ω) * Ssum ℛ Y (S ω)), hsupp ω hω,
          ← Matrix.mulVec_mulVec (ξ ω) (regPresProj ℛ (S ω)),
          Matrix.dotProduct_mulVec, ← (regPresProj_isHermitian ℛ (S ω)).eq, ← Matrix.star_mulVec,
          hsupp ω hω, Ssum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      · rw [← Matrix.mulVec_mulVec (ξ ω) (ℛ.op1 Y (M ω)), hsupp ω hω]
    have hreg := re_quad_le_of_le
      (regBellSum_sub_le_countProj ℛ (hY ω) (hM ω) hd hu hα) (ξ ω)
    rw [hL_eq]
    have hR_eval : (star (ξ ω) ⬝ᵥ
        (((((2 * (d + u) / n +
            α / n * ((n ^ 2 + (S ω).card) * (n ^ 2 + (S ω).card + 1) + (n + ‖M ω‖) ^ 2) +
            ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
              Real.exp (-(u ^ 2 / (2 * (n + (S ω).card + u))))) : ℝ) : ℂ) • regPresProj ℛ (S ω) +
          (((2 * α * n)⁻¹ : ℝ) : ℂ) •
            ∑ z ∈ sphereNet (TC.Dat k),
              ∑ K ∈ (Finset.range ((S ω).card + 1)).filter
                  (fun K : ℕ => d < |(K : ℝ) - reQuad (M ω) z|),
                regCountProj ℛ (S ω) (star (WithLp.ofLp z)) K) *ᵥ ξ ω)).re =
        (2 * (d + u) / n +
          α / n * ((n ^ 2 + (S ω).card) * (n ^ 2 + (S ω).card + 1) + (n + ‖M ω‖) ^ 2) +
          ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
            Real.exp (-(u ^ 2 / (2 * (n + (S ω).card + u))))) * (∑ x, ‖ξ ω x‖ ^ 2) +
        (2 * α * n)⁻¹ * ∑ z ∈ sphereNet (TC.Dat k),
          ∑ K ∈ (Finset.range ((S ω).card + 1)).filter
              (fun K : ℕ => d < |(K : ℝ) - reQuad (M ω) z|),
            (star (ξ ω) ⬝ᵥ (regCountProj ℛ (S ω) (star (WithLp.ofLp z)) K *ᵥ ξ ω)).re := by
      simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, hsupp ω hω,
        re_star_dotProduct_self_eq, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    rw [hR_eval] at hreg
    have hm : ((S ω).card : ℝ) ≤ (mMax : ℝ) := by exact_mod_cast hmMax ω
    have hMn : ‖M ω‖ ≤ M_norm := hM_norm ω
    have hcoeff_le : 2 * (d + u) / n +
          α / n * ((n ^ 2 + (S ω).card) * (n ^ 2 + (S ω).card + 1) + (n + ‖M ω‖) ^ 2) +
          ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
            Real.exp (-(u ^ 2 / (2 * (n + (S ω).card + u)))) ≤ c0 := by
      dsimp only [c0]
      have h1 : (n ^ 2 + ((S ω).card : ℝ)) * (n ^ 2 + ((S ω).card : ℝ) + 1) ≤
          (n ^ 2 + (mMax : ℝ)) * (n ^ 2 + (mMax : ℝ) + 1) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have h2 : (n + ‖M ω‖) ^ 2 ≤ (n + M_norm) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h3 : Real.exp (-(u ^ 2 / (2 * (n + (S ω).card + u)))) ≤
          Real.exp (-(u ^ 2 / (2 * (n + mMax + u)))) := by
        refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith)
      have hsc1 : α / n * ((n ^ 2 + (S ω).card) * (n ^ 2 + (S ω).card + 1) + (n + ‖M ω‖) ^ 2) ≤
          α / n * ((n ^ 2 + mMax) * (n ^ 2 + mMax + 1) + (n + M_norm) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      have hsc2 : ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
            Real.exp (-(u ^ 2 / (2 * (n + (S ω).card + u)))) ≤
          ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
            Real.exp (-(u ^ 2 / (2 * (n + mMax + u)))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith
    exact hreg.trans (add_le_add
      (mul_le_mul_of_nonneg_right hcoeff_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) le_rfl)
  have hgood : ∑ ω ∈ G, (∑ a ∈ S ω, (star (ξ ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ ξ ω)).re -
          n⁻¹ * (star (ξ ω) ⬝ᵥ (ℛ.op1 Y (M ω) *ᵥ ξ ω)).re) ≤
      c0 * (∑ ω, ∑ x, ‖ξ ω x‖ ^ 2) + ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) * ε_dir := by
    calc ∑ ω ∈ G, (∑ a ∈ S ω, (star (ξ ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ ξ ω)).re -
            n⁻¹ * (star (ξ ω) ⬝ᵥ (ℛ.op1 Y (M ω) *ᵥ ξ ω)).re)
        ≤ ∑ ω ∈ G, (c0 * (∑ x, ‖ξ ω x‖ ^ 2) +
            (2 * α * n)⁻¹ * ∑ z ∈ sphereNet (TC.Dat k),
              ∑ K ∈ (Finset.range ((S ω).card + 1)).filter
                  (fun K : ℕ => d < |(K : ℝ) - reQuad (M ω) z|),
                (star (ξ ω) ⬝ᵥ (regCountProj ℛ (S ω) (star (WithLp.ofLp z)) K *ᵥ ξ ω)).re) :=
          Finset.sum_le_sum hgood_pt
      _ = c0 * (∑ ω ∈ G, ∑ x, ‖ξ ω x‖ ^ 2) +
            (2 * α * n)⁻¹ * ∑ z ∈ sphereNet (TC.Dat k),
              ∑ ω ∈ G,
                ∑ K ∈ (Finset.range ((S ω).card + 1)).filter
                    (fun K : ℕ => d < |(K : ℝ) - reQuad (M ω) z|),
                  (star (ξ ω) ⬝ᵥ (regCountProj ℛ (S ω) (star (WithLp.ofLp z)) K *ᵥ ξ ω)).re := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          congr 2; exact Finset.sum_comm
      _ ≤ c0 * (∑ ω, ∑ x, ‖ξ ω x‖ ^ 2) +
            (2 * α * n)⁻¹ * ∑ _z ∈ sphereNet (TC.Dat k), ε_dir :=
          add_le_add
            (mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              hc0_nn)
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdir) (by positivity))
      _ = c0 * (∑ ω, ∑ x, ‖ξ ω x‖ ^ 2) +
            ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) * ε_dir := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hbad_sum : ∑ ω ∈ Gᶜ, (∑ a ∈ S ω, (star (ξ ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ ξ ω)).re -
          n⁻¹ * (star (ξ ω) ⬝ᵥ (ℛ.op1 Y (M ω) *ᵥ ξ ω)).re) ≤
      ((mMax : ℝ) + M_norm / n) * ε_bad := by
    have hpt : ∀ ω ∈ Gᶜ, ∑ a ∈ S ω, (star (ξ ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ ξ ω)).re -
          n⁻¹ * (star (ξ ω) ⬝ᵥ (ℛ.op1 Y (M ω) *ᵥ ξ ω)).re ≤
        ((mMax : ℝ) + M_norm / n) * ∑ x, ‖ξ ω x‖ ^ 2 := by
      intro ω _
      have hbell_le : ∑ a ∈ S ω, (star (ξ ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ ξ ω)).re ≤
          (mMax : ℝ) * ∑ x, ‖ξ ω x‖ ^ 2 := by
        calc ∑ a ∈ S ω, (star (ξ ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ ξ ω)).re
            ≤ ∑ _a ∈ S ω, ∑ x, ‖ξ ω x‖ ^ 2 := by
                refine Finset.sum_le_sum fun a ha => ?_
                have hYa : Y ≠ a := fun h => hY ω (h ▸ ha)
                have hle1 : ℛ.bellAt Y a ≤ 1 := by
                  rw [Matrix.le_iff]
                  have hH : (1 - ℛ.bellAt Y a)ᴴ = 1 - ℛ.bellAt Y a :=
                    (Matrix.isHermitian_one.sub (ℛ.bellAt_isHermitian hYa)).eq
                  have hsq : (1 - ℛ.bellAt Y a) * (1 - ℛ.bellAt Y a) = 1 - ℛ.bellAt Y a := by
                    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
                      ℛ.bellAt_mul_self hYa]
                    abel
                  rw [← hsq]; nth_rw 1 [← hH]
                  exact Matrix.posSemidef_conjTranspose_mul_self _
                have hq := re_quad_le_of_le hle1 (ξ ω)
                rwa [Matrix.one_mulVec, re_star_dotProduct_self_eq] at hq
          _ = ((S ω).card : ℝ) * ∑ x, ‖ξ ω x‖ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (mMax : ℝ) * ∑ x, ‖ξ ω x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hmMax ω)
                (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hM_le : -(star (ξ ω) ⬝ᵥ (ℛ.op1 Y (M ω) *ᵥ ξ ω)).re ≤ M_norm * ∑ x, ‖ξ ω x‖ ^ 2 := by
        have hnorm_op : ‖ℛ.op1 Y (M ω)‖ ≤ M_norm :=
          (norm_lens_op_le (ℛ.lawful Y) (M ω)).trans (hM_norm ω)
        have hq := abs_reQuad_le (ℛ.op1 Y (M ω)) (WithLp.toLp 2 (ξ ω))
        have hnorm_sq : ‖WithLp.toLp 2 (ξ ω)‖ ^ 2 = ∑ x, ‖ξ ω x‖ ^ 2 :=
          EuclideanSpace.norm_sq_eq _
        rw [reQuad_toLp, hnorm_sq] at hq
        have h1 : -(star (ξ ω) ⬝ᵥ (ℛ.op1 Y (M ω) *ᵥ ξ ω)).re ≤
            ‖ℛ.op1 Y (M ω)‖ * ∑ x, ‖ξ ω x‖ ^ 2 := (neg_le_abs _).trans hq
        exact h1.trans (mul_le_mul_of_nonneg_right hnorm_op
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hM_div : -(n⁻¹ * (star (ξ ω) ⬝ᵥ (ℛ.op1 Y (M ω) *ᵥ ξ ω)).re) ≤
          (M_norm / n) * ∑ x, ‖ξ ω x‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hM_le (inv_nonneg.mpr hn.le)
        have hr : n⁻¹ * (M_norm * ∑ x, ‖ξ ω x‖ ^ 2) = (M_norm / n) * ∑ x, ‖ξ ω x‖ ^ 2 := by
          ring
        linarith
      linarith
    calc ∑ ω ∈ Gᶜ, (∑ a ∈ S ω, (star (ξ ω) ⬝ᵥ (ℛ.bellAt Y a *ᵥ ξ ω)).re -
            n⁻¹ * (star (ξ ω) ⬝ᵥ (ℛ.op1 Y (M ω) *ᵥ ξ ω)).re)
        ≤ ∑ ω ∈ Gᶜ, ((mMax : ℝ) + M_norm / n) * ∑ x, ‖ξ ω x‖ ^ 2 := Finset.sum_le_sum hpt
      _ = ((mMax : ℝ) + M_norm / n) * ∑ ω ∈ Gᶜ, ∑ x, ‖ξ ω x‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ ((mMax : ℝ) + M_norm / n) * ε_bad :=
          mul_le_mul_of_nonneg_left hbad (by positivity)
  rw [← Finset.sum_add_sum_compl G]
  linarith

end AbstractTailToBell

/-! ### Survivor and directional-test register bridge on `LC.OmegaOut` -/

section Bridge

variable {k L : ℕ}

/-- The register address of slot `i` belonging to sample list `ℓ`:
`u_i = .slotIn i` for `.uA`/`.uB`, and `v_i = .slotOut i` for `.v`. -/
def listAddr (ℓ : SampleList) (i : Fin L) : TC.Addr L :=
  match ℓ with
  | .uA => .slotIn i
  | .uB => .slotIn i
  | .v  => .slotOut i

theorem listAddr_injective (ℓ : SampleList) : Function.Injective (listAddr (L := L) ℓ) := by
  intro i j h
  cases ℓ with
  | uA => exact TC.Addr.slotIn.inj h
  | uB => exact TC.Addr.slotIn.inj h
  | v  => exact TC.Addr.slotOut.inj h

/-- The set of surviving slots in a survivor record sequence `rs`. -/
def survSlots {des : Design (TC.Dat k)} (rs : Fin L → SurvRec des) : Finset (Fin L) :=
  Finset.univ.filter fun i : Fin L => rs i = .survive

/-- The set of register addresses of the surviving slots of list `ℓ`. -/
def survAddrs {des : Design (TC.Dat k)} (ℓ : SampleList) (rs : Fin L → SurvRec des) :
    Finset (TC.Addr L) :=
  (survSlots rs).image (listAddr ℓ)

theorem card_survAddrs {des : Design (TC.Dat k)} (ℓ : SampleList) (rs : Fin L → SurvRec des) :
    (survAddrs ℓ rs).card = (survSlots rs).card :=
  Finset.card_image_of_injective _ (listAddr_injective ℓ)

private theorem norm_map_star_le' {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    ‖A.map star‖ ≤ ‖A‖ := by
  refine TC.norm_le_of_sum_norm_sq_le (norm_nonneg A) fun v => ?_
  have hrow : ∀ i, (A.map star *ᵥ v) i = star ((A *ᵥ star v) i) := fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.star_apply, star_sum, star_mul',
      star_star]
  have h1 : ∑ i, ‖(A.map star *ᵥ v) i‖ ^ 2 = ∑ i, ‖(A *ᵥ star v) i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [hrow i, norm_star]
  have h2 : ∑ j, ‖star (v j)‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [norm_star]
  rw [h1, ← h2]
  exact TC.sum_norm_sq_mulVec_le A (star v)

private theorem norm_transpose_le' {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    ‖Aᵀ‖ ≤ ‖A‖ := by
  have hT : Aᵀ = Aᴴ.map star := by ext i j; simp [Matrix.map_apply, Matrix.conjTranspose_apply]
  rw [hT]
  exact (norm_map_star_le' Aᴴ).trans_eq (Matrix.l2_opNorm_conjTranspose A)

private theorem conjTranspose_mul_self_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {F : CMatrix n} (hF : ‖F‖ ≤ 1) : Fᴴ * F ≤ 1 := by
  have hH : (Fᴴ * F).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self F
  have hn : ‖Fᴴ * F‖ ≤ 1 := by
    calc ‖Fᴴ * F‖ ≤ ‖Fᴴ‖ * ‖F‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖F‖ * ‖F‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ 1 * 1 := mul_le_mul hF hF (norm_nonneg F) zero_le_one
      _ = 1 := one_mul 1
  simpa only [one_smul] using (neg_smul_one_le_of_norm_le hH hn).2

/-- **Fiber completeness of `survStepKraus`**: at every slot `j` and fixed sample sequence `r`,
the survivor-filter Kraus operators over `{x | x.sample = r j}` satisfy `∑ K_x† K_x = 1`. -/
theorem survStepKraus_fiber_complete (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (ℓ : SampleList) (mask : Fin L → Bool) (j : Fin L) (r : SampleSeq L des) :
    ∑ x ∈ Finset.univ.filter (fun x : SurvRec des => x.sample = r j),
        (survStepKraus des pat a ℓ mask j r x)ᴴ * survStepKraus des pat a ℓ mask j r x = 1 := by
  cases hr : r j with
  | some p =>
    rcases p with ⟨ku, kv⟩
    have hf : Finset.univ.filter (fun x : SurvRec des => x.sample = some (ku, kv)) =
        {.sampled ku kv} := by
      ext x; cases x <;> simp [SurvRec.sample]
    rw [hf, Finset.sum_singleton]
    simp [survStepKraus]
  | none =>
    have hf : Finset.univ.filter (fun x : SurvRec des => x.sample = none) =
        {.discard, .survive} := by
      ext x; cases x <;> simp [SurvRec.sample]
    rw [hf, Finset.sum_pair (by rintro ⟨⟩)]
    dsimp only [survStepKraus]
    by_cases hm : mask j = true
    · rw [if_pos hm, if_pos hm]
      let F : CMatrix (TC.Dat k) := (2⁻¹ : ℂ) • effWeight des pat a ℓ j r
      have hFnorm : ‖F‖ ≤ 1 := by
        have hW : ‖effWeight des pat a ℓ j r‖ ≤ 2 := by
          dsimp only [effWeight]; split_ifs
          · exact (norm_transpose_le' _).trans (norm_Ci_le des pat a ℓ j r)
          · exact norm_Ci_le des pat a ℓ j r
        dsimp only [F]
        rw [norm_smul, show ‖(2⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹ by norm_num]
        linarith
      have hF1 : ((1 : CMatrix (TC.Dat k)) - Fᴴ * F).PosSemidef :=
        Matrix.le_iff.1 (conjTranspose_mul_self_le_one hFnorm)
      let F_fail := cfc Real.sqrt ((1 : CMatrix (TC.Dat k)) - Fᴴ * F)
      have hR : F_failᴴ = F_fail := (TC.cfc_sqrt_posSemidef _).isHermitian.eq
      have hsq : F_failᴴ * F_fail + Fᴴ * F = 1 := by
        rw [hR, TC.cfc_sqrt_mul_self hF1, sub_add_cancel]
      have hP := (ordPairOp_one_isHermitian (k := k) (pat j)).eq
      have hcalc :
          (ordPairOp (pat j) (liftList ℓ F_fail) + (1 - ordPairOp (pat j) 1))ᴴ *
            (ordPairOp (pat j) (liftList ℓ F_fail) + (1 - ordPairOp (pat j) 1)) +
          (ordPairOp (pat j) (liftList ℓ F))ᴴ * ordPairOp (pat j) (liftList ℓ F) =
          ordPairOp (pat j) (liftList ℓ (F_failᴴ * F_fail + Fᴴ * F)) +
            (1 - ordPairOp (pat j) 1) := by
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          ordPairOp_conjTranspose, liftList_conjTranspose, hP, Matrix.add_mul, Matrix.mul_add,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, ← ordPairOp_mul,
          ← liftList_mul, liftList_add, ordPairOp_add]
        abel
      rw [hcalc, hsq, liftList_one, add_sub_cancel]
    · rw [if_neg hm, if_neg hm]; simp

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]

/-- The projector onto ordinary labels of box `P.pattern i` at environment register `i` on
`LC.OmegaOut`.  On `recFinal`, this coincides with `envRegOp i (ordProj k)`
(`ordSideOp_mulVec_recFinal_eq`) and encodes the unsampled-ordinary indicator `o_i` when
`r i = none`. -/
def ordSideOp (k : ℕ) (i : Fin P.L) : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
  envRegOp (X := Out × P.Junk) (R := R) i (ordPairOp (P.pattern i) 1)

omit [Fintype R] in
theorem ordSideOp_isHermitian (k : ℕ) (i : Fin P.L) : (ordSideOp P R k i).IsHermitian := by
  show (envRegOp (X := Out × P.Junk) (R := R) i (ordPairOp (P.pattern i) 1))ᴴ = _
  rw [envRegOp_conjTranspose, (ordPairOp_one_isHermitian (P.pattern i)).eq]
  rfl

theorem ordSideOp_mul_self (k : ℕ) (i : Fin P.L) :
    ordSideOp P R k i * ordSideOp P R k i = ordSideOp P R k i := by
  rw [ordSideOp, ← envRegOp_mul, ordPairOp_one_mul]

/-- Lift an operator `B` on `(Out × P.Junk) × R` to `LC.OmegaOut` (identity on the frozen
environment registers). -/
def sysRefOp {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (B : CMatrix ((Out × P.Junk) × R)) : CMatrix (LC.OmegaOut P R LA LB) :=
  Matrix.of fun ω' ω => if ω'.2.2 = ω.2.2 then B (ω'.1, ω'.2.1) (ω.1, ω.2.1) else 0

omit [Fintype R] in
theorem sysRefOp_one {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB] :
    sysRefOp P R (LA := LA) (LB := LB) 1 = 1 := by
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  simp only [sysRefOp, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : e' = e <;> simp [h]

theorem sysRefOp_commute_envRegOp {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] (B : CMatrix ((Out × P.Junk) × R)) (j : Fin P.L)
    (M : CMatrix (Option (LA ⊕ LB))) :
    Commute (sysRefOp P R (LA := LA) (LB := LB) B)
      (envRegOp (X := Out × P.Junk) (R := R) j M) := by
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  show (sysRefOp P R (LA := LA) (LB := LB) B *
      envRegOp (X := Out × P.Junk) (R := R) j M : CMatrix _) (x', r', e') (x, r, e) =
    (envRegOp (X := Out × P.Junk) (R := R) j M *
      sysRefOp P R (LA := LA) (LB := LB) B : CMatrix _) (x', r', e') (x, r, e)
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext x''; rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]; arg 2; ext x''; rw [Fintype.sum_prod_type]
  simp only [sysRefOp, envRegOp_apply, Matrix.of_apply]
  have hL : ∑ x'', ∑ r'', ∑ e'',
      (if e' = e'' then B (x', r') (x'', r'') else 0) *
      (if x'' = x ∧ r'' = r ∧ Function.update e'' j none = Function.update e j none
        then M (e'' j) (e j) else 0) =
      if Function.update e' j none = Function.update e j none
        then B (x', r') (x, r) * M (e' j) (e j) else 0 := by
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single e']
        · by_cases h : Function.update e' j none = Function.update e j none <;> simp [h]
        · intro e'' _ he''; simp [Ne.symm he'']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r'' _ hr''; simp [hr'']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x'' _ hx''; simp [hx'']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ∑ x'', ∑ r'', ∑ e'',
      (if x' = x'' ∧ r' = r'' ∧ Function.update e' j none = Function.update e'' j none
        then M (e' j) (e'' j) else 0) *
      (if e'' = e then B (x'', r'') (x, r) else 0) =
      if Function.update e' j none = Function.update e j none
        then M (e' j) (e j) * B (x', r') (x, r) else 0 := by
    rw [Finset.sum_eq_single x']
    · rw [Finset.sum_eq_single r']
      · rw [Finset.sum_eq_single e]
        · by_cases h : Function.update e' j none = Function.update e j none <;> simp [h]
        · intro e'' _ he''; simp [he'']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r'' _ hr''; simp [Ne.symm hr'']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x'' _ hx''; simp [Ne.symm hx'']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR]
  by_cases h : Function.update e' j none = Function.update e j none <;> simp [h, mul_comm]

theorem norm_sysRefOp_le {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] (B : CMatrix ((Out × P.Junk) × R)) :
    ‖sysRefOp P R (LA := LA) (LB := LB) B‖ ≤ ‖B‖ := by
  refine TC.norm_le_of_sum_norm_sq_le (norm_nonneg B) fun v => ?_
  have hslice : ∀ e : TC.Env P.L (LA ⊕ LB),
      ∑ p : (Out × P.Junk) × R, ‖(sysRefOp P R B *ᵥ v) (p.1, p.2, e)‖ ^ 2 ≤
        ‖B‖ ^ 2 * ∑ p : (Out × P.Junk) × R, ‖v (p.1, p.2, e)‖ ^ 2 := by
    intro e
    have heq : ∀ p : (Out × P.Junk) × R,
        (sysRefOp P R B *ᵥ v) (p.1, p.2, e) = (B *ᵥ fun q => v (q.1, q.2, e)) p := by
      intro ⟨x, r⟩
      simp only [Matrix.mulVec, dotProduct, sysRefOp, Matrix.of_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun r' _ => ?_
      refine Finset.sum_congr rfl fun r'' _ => ?_
      rw [Finset.sum_eq_single e]
      · simp
      · intro e' _ he'; simp [Ne.symm he']
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [heq]
    exact TC.sum_norm_sq_mulVec_le B (fun q => v (q.1, q.2, e))
  have hreidx : ∀ f : LC.OmegaOut P R LA LB → ℝ,
      ∑ ω, f ω = ∑ e : TC.Env P.L (LA ⊕ LB), ∑ p : (Out × P.Junk) × R, f (p.1, p.2, e) := by
    intro f
    have hL : ∑ ω : LC.OmegaOut P R LA LB, f ω =
        ∑ x : Out × P.Junk, ∑ r : R, ∑ e : TC.Env P.L (LA ⊕ LB), f (x, r, e) := by
      rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
    have hR : ∑ e : TC.Env P.L (LA ⊕ LB), ∑ p : (Out × P.Junk) × R, f (p.1, p.2, e) =
        ∑ e : TC.Env P.L (LA ⊕ LB), ∑ x : Out × P.Junk, ∑ r : R, f (x, r, e) :=
      Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
    rw [hL, hR]
    calc ∑ x : Out × P.Junk, ∑ r : R, ∑ e : TC.Env P.L (LA ⊕ LB), f (x, r, e)
        = ∑ x, ∑ e, ∑ r, f (x, r, e) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ e, ∑ x, ∑ r, f (x, r, e) := Finset.sum_comm
  rw [hreidx, hreidx, Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ => hslice e

private theorem history_wrong_side_zero
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (ψ : In × R → ℂ)
    (i : Fin P.L) (l : LC.Lab2 k) :
    ∀ t : ℕ, (i : ℕ) < t → ∀ ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
      ω.2.2 i = some (sideLab (!P.pattern i) l) → LC.history P VA VB ψ t ω = 0 := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    intro ω hω
    by_cases htL : t < P.L
    · rw [LC.history_succ P VA VB ψ htL]
      rcases ω with ⟨⟨x, m⟩, r, κ⟩
      simp only at hω
      have hmid : (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨t, htL⟩ *ᵥ
          (LC.slotOp P R VA VB ⟨t, htL⟩ *ᵥ LC.history P VA VB ψ t)) ((x, m), r, κ) =
          ∑ p : Fin D × P.Mem, P.mid ⟨t, htL⟩ (x, m) p *
            (LC.slotOp P R VA VB ⟨t, htL⟩ *ᵥ LC.history P VA VB ψ t) (p, r, κ) := by
        simp only [Matrix.mulVec, dotProduct, LC.midOp, Matrix.kronecker_apply,
          Matrix.one_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun m' _ => ?_
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single κ]
          · simp
          · intro κ' _ hκ'; simp [Ne.symm hκ']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r' _ hr'; simp [Ne.symm hr']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmid]
      refine Finset.sum_eq_zero fun ⟨y, m'⟩ _ => ?_
      refine mul_eq_zero_of_right _ ?_
      rw [LC.slotOp_mulVec_apply]
      by_cases hti : (⟨t, htL⟩ : Fin P.L) = i
      · rw [hti, hω]
        have hK : P.slotKraus (TC.krausOf VA) (TC.krausOf VB) i
            (sideLab (!P.pattern i) l) = 0 := by
          unfold TC.Protocol.slotKraus
          cases hp : P.pattern i <;> simp [sideLab]
        simp [hK]
      · have hlt : (i : ℕ) < t := by
          have : t ≠ (i : ℕ) := fun h => hti (Fin.ext h)
          omega
        cases κ ⟨t, htL⟩ with
        | none => rfl
        | some l' =>
          refine Finset.sum_eq_zero fun y' _ => mul_eq_zero_of_right _ ?_
          exact ih hlt _ (by simp [Function.update_of_ne (Ne.symm hti), hω])
    · rw [LC.history_succ_of_le P VA VB ψ (not_lt.mp htL)]
      exact ih (by omega) ω hω

private theorem final_wrong_side_zero
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (ψ : In × R → ℂ)
    (i : Fin P.L) (l : LC.Lab2 k) (ω : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k))
    (hω : ω.2.2 i = some (sideLab (!P.pattern i) l)) :
    LC.final P VA VB ψ ω = 0 := by
  rcases ω with ⟨⟨out, junk⟩, r, κ⟩
  simp only at hω
  rw [LC.final_eq_finalWith, LC.finalWith_def]
  simp only [Matrix.mulVec, dotProduct, LC.postOp, Matrix.kronecker_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun m' _ => ?_
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single κ]
    · simp only [↓reduceIte, mul_one]
      exact mul_eq_zero_of_right _
        (history_wrong_side_zero P R VA VB ψ i l P.L i.isLt _ hω)
    · intro κ' _ hκ'; simp [Ne.symm hκ']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r' _ hr'; simp [Ne.symm hr']
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem ordPart_eq_some_iff' {k : ℕ} {c : Option (LC.Lab2 k ⊕ LC.Lab2 k)}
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
        rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
      | inr l =>
        cases l <;> simp [ordPart] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
  · rintro rfl; cases s <;> simp [ordPart, sideLab]

/-- On `recFinal`, `ordSideOp P R k i` agrees with `envRegOp i (ordProj k)` (slot `i` only ever
holds labels of box `P.pattern i`). -/
theorem ordSideOp_mulVec_recFinal_eq
    (des : Design (TC.Dat k)) (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (ψ : In × R → ℂ)
    (r : SampleSeq P.L des) (i : Fin P.L) :
    ordSideOp P R k i *ᵥ recFinal P des VA VB ψ r =
      envRegOp (X := Out × P.Junk) (R := R) i (ordProj k) *ᵥ recFinal P des VA VB ψ r := by
  have hdiag_ordPair : ∀ b : Bool,
      ordPairOp (k := k) b 1 =
        Matrix.diagonal fun c =>
          match ordPart c with | some (s, _, _, _) => if s = b then 1 else 0 | none => 0 := by
    intro b; ext c' c
    rw [ordPairOp_apply, Matrix.diagonal_apply]
    by_cases hcc : c' = c
    · subst hcc; rw [if_pos rfl]
      cases ordPart c' with
      | none => rfl
      | some p => rcases p with ⟨s, f, u, v⟩; simp [Matrix.one_apply_eq]
    · rw [if_neg hcc]
      cases h1 : ordPart c' with
      | none => rfl
      | some p' =>
        cases h2 : ordPart c with
        | none => rfl
        | some p =>
          rcases p' with ⟨s', f', u', v'⟩; rcases p with ⟨s, f, u, v⟩
          dsimp only
          split_ifs with hs
          · have hne : (u', v') ≠ (u, v) := by
              rintro h
              have hc1 : c' = some (sideLab s' (.ord f' u' v')) :=
                ordPart_eq_some_iff'.1 h1
              have hc2 : c = some (sideLab s (.ord f u v)) :=
                ordPart_eq_some_iff'.1 h2
              rcases Prod.mk.inj h with ⟨hu, hv⟩
              rw [hs.1, hs.2.2, hu, hv] at hc1
              rw [hs.2.1] at hc2
              exact hcc (hc1.trans hc2.symm)
            exact Matrix.one_apply_ne hne
          · rfl
  have hdiag_mulVec : ∀ (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ)
      (v : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) ω,
      (envRegOp (X := Out × P.Junk) (R := R) i (Matrix.diagonal d) *ᵥ v) ω =
        d (ω.2.2 i) * v ω := by
    intro d v ⟨x, r', κ⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single r']
      · rw [Finset.sum_eq_single κ]
        · simp [envRegOp_apply, Matrix.diagonal_apply_eq]
        · intro κ' _ hκ'
          rw [envRegOp_apply]
          split_ifs with h
          · have hne : κ i ≠ κ' i := by
              intro heq; apply hκ'; funext j
              by_cases hj : j = i
              · rw [hj, heq]
              · have := congrFun h.2.2 j
                simpa [Function.update_of_ne hj] using this.symm
            rw [Matrix.diagonal_apply_ne _ hne, zero_mul]
          · simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r'' _ hr''; refine Finset.sum_eq_zero fun κ' _ => ?_
        simp [envRegOp_apply, Ne.symm hr'']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hx'
      rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun r'' _ => Finset.sum_eq_zero fun κ' _ => by
        simp [envRegOp_apply, Ne.symm hx']
    · intro h; exact absurd (Finset.mem_univ _) h
  funext ω
  rw [ordSideOp, hdiag_ordPair, ordProj, hdiag_mulVec, hdiag_mulVec]
  cases hc : ordPart (ω.2.2 i) with
  | none => simp
  | some p =>
    rcases p with ⟨s, f, u, v⟩
    by_cases hs : s = P.pattern i
    · simp [hs]
    · have hne : s = !P.pattern i := by cases s <;> cases hp : P.pattern i <;> simp_all
      have hzero : recFinal P des VA VB ψ r ω = 0 := by
        rcases ω with ⟨x, r', κ⟩
        simp only at hc
        rw [recFinal, devFinal_eq]
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun x' _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun r'' _ => Finset.sum_eq_zero fun κ' _ => ?_
        simp only [devOut, Matrix.of_apply]
        split_ifs with h
        · have hprod : (∏ j : Fin P.L, (sampleDevice P.L des).kraus j r (r j) (κ j) (κ' j)) = 0 ∨
              LC.final P VA VB ψ (x', r'', κ') = 0 := by
            by_cases hκi : ∃ f' u' v', ordPart (κ' i) = some (!P.pattern i, f', u', v')
            · right
              obtain ⟨f', u', v', hf'⟩ := hκi
              exact final_wrong_side_zero P R VA VB ψ i (.ord f' u' v') _
                (ordPart_eq_some_iff'.1 hf')
            · left
              refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
              change regKraus des (r i) (κ i) (κ' i) = 0
              rw [hne] at hc
              cases hr : r i with
              | none =>
                rw [regKraus, Matrix.diagonal_apply]
                by_cases heq : κ i = κ' i
                · exfalso; exact hκi ⟨f, u, v, heq ▸ hc⟩
                · exact if_neg heq
              | some p' =>
                rcases p' with ⟨ku, kv⟩
                simp only [regKraus, Matrix.of_apply, hc]
                cases hκ' : ordPart (κ' i) with
                | none => rfl
                | some q =>
                  rcases q with ⟨s', f', u', v'⟩
                  dsimp only
                  split_ifs with hsf
                  · exfalso; exact hκi ⟨f', u', v', hsf.1 ▸ hκ'⟩
                  · rfl
          rcases hprod with hp0 | hf0
          · rw [hp0]; simp
          · rw [hf0]; simp
        · simp
      simp [hzero]

private def listFieldOp {k : ℕ} (ℓ : SampleList) (M : CMatrix (TC.Dat k)) :
    CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  match ℓ with
  | .uA => ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op M
  | .uB => ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op M
  | .v  => ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op M

omit [Fintype R] in
private theorem op1_listAddr_eq_envRegOp
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (ℓ : SampleList) (j : Fin P.L) (M : CMatrix (TC.Dat k)) :
    (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 (listAddr ℓ j) M =
      envRegOp (X := Out × P.Junk) (R := R) j (listFieldOp ℓ M) := by
  have hgen : ∀ (fL : TC.Lens (LC.Lab2 k ⊕ LC.Lab2 k) (TC.Dat k))
      (hfL : fL.Lawful) (a : TC.Addr P.L)
      (hget : ∀ ω : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k),
        ((TC.Regs.cfg oL rL hoL hrL).lens a).get ω = fL.option.get (ω.2.2 j))
      (hset : ∀ ω u, ((TC.Regs.cfg oL rL hoL hrL).lens a).set ω u =
        (ω.1, ω.2.1, Function.update ω.2.2 j (fL.option.set (ω.2.2 j) u))),
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 a M =
        envRegOp (X := Out × P.Junk) (R := R) j (fL.option.op M) := by
    intro fL hfL a hget hset
    ext ⟨x', r', e'⟩ ⟨x, r, e⟩
    rw [TC.Regs.op1_apply, envRegOp_apply, TC.Lens.op_apply]
    have hL : ((TC.Regs.cfg oL rL hoL hrL).lens a).link (x', r', e') (x, r, e) =
        if x' = x ∧ r' = r ∧ Function.update e' j none = Function.update e j none
          then fL.option.link (e' j) (e j) else none := by
      cases hl : fL.option.link (e' j) (e j) with
      | some p =>
        obtain ⟨u', u⟩ := p
        have ⟨hg, hs⟩ := (TC.Lens.link_eq_some_iff hfL.option).1 hl
        by_cases hcond : x' = x ∧ r' = r ∧ Function.update e' j none = Function.update e j none
        · rw [if_pos hcond, (TC.Lens.link_eq_some_iff ((TC.Regs.cfg oL rL hoL hrL).lawful a)).2]
          refine ⟨by rw [hget]; exact hg, ?_⟩
          rw [hset, hs]
          refine Prod.ext hcond.1 (Prod.ext hcond.2.1 ?_)
          funext i; dsimp only; by_cases hi : i = j
          · rw [hi, Function.update_self]
          · rw [Function.update_of_ne hi]
            have := congrFun hcond.2.2 i
            simpa [Function.update_of_ne hi] using this
        · rw [if_neg hcond]
          by_contra hne
          cases hopt : ((TC.Regs.cfg oL rL hoL hrL).lens a).link (x', r', e') (x, r, e) with
          | none => exact hne hopt
          | some q =>
            have ⟨_, hs'⟩ := (TC.Lens.link_eq_some_iff ((TC.Regs.cfg oL rL hoL hrL).lawful a)).1 hopt
            rw [hset] at hs'
            rcases Prod.mk.inj hs' with ⟨hx, hs''⟩
            rcases Prod.mk.inj hs'' with ⟨hr, he⟩
            apply hcond; refine ⟨hx, hr, ?_⟩
            funext i; by_cases hi : i = j
            · rw [hi, Function.update_self, Function.update_self]
            · rw [Function.update_of_ne hi, Function.update_of_ne hi]
              have := congrFun he i
              simpa [Function.update_of_ne hi] using this
      | none =>
        by_cases hcond : x' = x ∧ r' = r ∧ Function.update e' j none = Function.update e j none
        · rw [if_pos hcond]
          cases hopt : ((TC.Regs.cfg oL rL hoL hrL).lens a).link (x', r', e') (x, r, e) with
          | none => rfl
          | some q =>
            have ⟨hg', hs'⟩ := (TC.Lens.link_eq_some_iff ((TC.Regs.cfg oL rL hoL hrL).lawful a)).1 hopt
            rw [hget] at hg'; rw [hset] at hs'
            have hej : fL.option.set (e' j) q.2 = e j := by
              have := congrFun (congrArg (fun p : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) => p.2.2) hs') j
              simpa using this
            have := (TC.Lens.link_eq_some_iff hfL.option).2 ⟨hg', hej⟩
            rw [hl] at this; simp at this
        · rw [if_neg hcond]
          cases hopt : ((TC.Regs.cfg oL rL hoL hrL).lens a).link (x', r', e') (x, r, e) with
          | none => rfl
          | some q =>
            have ⟨_, hs'⟩ := (TC.Lens.link_eq_some_iff ((TC.Regs.cfg oL rL hoL hrL).lawful a)).1 hopt
            rw [hset] at hs'
            rcases Prod.mk.inj hs' with ⟨hx, hs''⟩
            rcases Prod.mk.inj hs'' with ⟨hr, he⟩
            exfalso; apply hcond; refine ⟨hx, hr, ?_⟩
            funext i; by_cases hi : i = j
            · rw [hi, Function.update_self, Function.update_self]
            · rw [Function.update_of_ne hi, Function.update_of_ne hi]
              have := congrFun he i
              simpa [Function.update_of_ne hi] using this
    rw [hL]
    split_ifs <;> simp
  cases ℓ with
  | uA =>
    exact hgen (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k))
      (TC.HasData.inField_lawful) (.slotIn j) (fun _ => rfl) (fun _ _ => rfl)
  | uB =>
    exact hgen (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k))
      (TC.HasData.inField_lawful) (.slotIn j) (fun _ => rfl) (fun _ _ => rfl)
  | v =>
    exact hgen (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k))
      (TC.HasData.outField_lawful) (.slotOut j) (fun _ => rfl) (fun _ _ => rfl)

private theorem ordPairOp_liftList_eq {k : ℕ} (b : Bool) (ℓ : SampleList) (M : CMatrix (TC.Dat k)) :
    ordPairOp b (liftList ℓ M) = listFieldOp ℓ M * ordPairOp b 1 := by
  have hsingle : ∀ (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      ordPairOp b (liftList ℓ M) c' c =
        (listFieldOp ℓ M * ordPairOp b 1 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) c' c := by
    intro c' c
    have hdiag : ∀ c'', ordPairOp (k := k) b 1 c'' c =
        match ordPart c'' with | some (s, _, _, _) => if s = b ∧ c'' = c then 1 else 0 | none => 0 := by
      intro c''
      rw [ordPairOp_apply]
      by_cases hcc : c'' = c
      · subst hcc; cases ordPart c'' with
        | none => rfl
        | some p => rcases p with ⟨s, f, u, v⟩; simp [Matrix.one_apply_eq]
      · cases h1 : ordPart c'' with
        | none => rfl
        | some p' =>
          rcases p' with ⟨s', f', u', v'⟩
          dsimp only
          cases h2 : ordPart c with
          | none => simp [hcc]
          | some p =>
            rcases p with ⟨s, f, u, v⟩
            dsimp only
            by_cases hs : s' = b ∧ s = b ∧ f' = f
            · rw [if_pos hs]
              have hne : (u', v') ≠ (u, v) := fun h => hcc (by
                have hc1 := ordPart_eq_some_iff'.1 h1
                have hc2 := ordPart_eq_some_iff'.1 h2
                rcases Prod.mk.inj h with ⟨hu, hv⟩
                rw [hs.1, hs.2.2, hu, hv] at hc1; rw [hs.2.1] at hc2
                exact hc1.trans hc2.symm)
              rw [Matrix.one_apply_ne hne]; simp [hcc]
            · rw [if_neg hs]; simp [hcc]
    rw [Matrix.mul_apply, Finset.sum_eq_single c]
    · cases hc : ordPart c with
      | none =>
        rw [ordPairOp_apply, hc, hdiag c, hc]; simp
      | some p =>
        rcases p with ⟨s, f, u, v⟩
        have hce : c = some (sideLab s (.ord f u v)) :=
          ordPart_eq_some_iff'.1 hc
        rw [hdiag c, hc]
        by_cases hsb : s = b
        · simp only [hsb, and_self, ↓reduceIte, mul_one]
          cases hc' : ordPart c' with
          | none =>
            rw [ordPairOp_apply, hc']
            have hlink_none : ∀ (fL : TC.Lens (LC.Lab2 k) (TC.Dat k)),
                (fL = LC.Lab2.uField ∨ fL = LC.Lab2.vField) →
                (fL.sum fL).option.link c' c = none := by
              intro fL hfL
              cases hc'_val : c' with
              | none =>
                rw [hce]
                simp [TC.Lens.link, TC.Lens.option]
              | some l' =>
                cases l' with
                | inl ll =>
                  cases ll <;> rcases hfL with rfl | rfl <;>
                    cases s <;>
                    simp [hc'_val, ordPart, sideLab, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
                      LC.Lab2.uField, LC.Lab2.vField, hce] at hc' ⊢
                | inr ll =>
                  cases ll <;> rcases hfL with rfl | rfl <;>
                    cases s <;>
                    simp [hc'_val, ordPart, sideLab, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
                      LC.Lab2.uField, LC.Lab2.vField, hce] at hc' ⊢
            cases ℓ <;> simp only [listFieldOp, TC.Lens.op_apply]
            · show (0 : ℂ) = (((LC.Lab2.uField.sum LC.Lab2.uField).option.link c' c).elim 0
                fun p => M p.1 p.2)
              rw [hlink_none LC.Lab2.uField (Or.inl rfl)]; rfl
            · show (0 : ℂ) = (((LC.Lab2.uField.sum LC.Lab2.uField).option.link c' c).elim 0
                fun p => M p.1 p.2)
              rw [hlink_none LC.Lab2.uField (Or.inl rfl)]; rfl
            · show (0 : ℂ) = (((LC.Lab2.vField.sum LC.Lab2.vField).option.link c' c).elim 0
                fun p => M p.1 p.2)
              rw [hlink_none LC.Lab2.vField (Or.inr rfl)]; rfl
          | some p' =>
            rcases p' with ⟨s', f', u', v'⟩
            have hc'e : c' = some (sideLab s' (.ord f' u' v')) :=
              ordPart_eq_some_iff'.1 hc'
            rw [ordPairOp_apply, hc', hc, hsb, hc'e, hce]
            subst hsb
            cases ℓ <;> cases s' <;> cases s <;>
              simp [listFieldOp, liftList, TC.Lens.op_apply, TC.Lens.link, TC.Lens.option,
                TC.Lens.sum, TC.HasData.inField, TC.HasData.outField, LC.Lab2.uField,
                LC.Lab2.vField, sideLab, Matrix.kroneckerMap_apply, Matrix.one_apply]
            all_goals (split_ifs <;> simp_all [eq_comm])
        · simp only [hsb, false_and, ↓reduceIte, mul_zero]
          rw [ordPairOp_apply, hc]
          cases ordPart c' with
          | none => rfl
          | some p' => rcases p' with ⟨s', f', u', v'⟩; simp [hsb]
    · intro c'' _ hc''
      rw [hdiag c'']
      cases ordPart c'' with
      | none => simp
      | some p => rcases p with ⟨s, f, u, v⟩; simp [hc'']
    · intro h; exact absurd (Finset.mem_univ _) h
  ext c' c; exact hsingle c' c

private theorem listFieldOp_mul {k : ℕ} (ℓ : SampleList) (M N : CMatrix (TC.Dat k)) :
    listFieldOp ℓ (M * N) = listFieldOp ℓ M * listFieldOp ℓ N := by
  cases ℓ
  · exact TC.Lens.op_mul (TC.HasData.inField_lawful (Lab := LC.Lab2 k ⊕ LC.Lab2 k)).option M N
  · exact TC.Lens.op_mul (TC.HasData.inField_lawful (Lab := LC.Lab2 k ⊕ LC.Lab2 k)).option M N
  · exact TC.Lens.op_mul (TC.HasData.outField_lawful (Lab := LC.Lab2 k ⊕ LC.Lab2 k)).option M N

private theorem listFieldOp_conjTranspose {k : ℕ} (ℓ : SampleList) (M : CMatrix (TC.Dat k)) :
    (listFieldOp ℓ M)ᴴ = listFieldOp ℓ Mᴴ := by
  cases ℓ
  · exact TC.Lens.op_conjTranspose (TC.HasData.inField_lawful (Lab := LC.Lab2 k ⊕ LC.Lab2 k)).option M
  · exact TC.Lens.op_conjTranspose (TC.HasData.inField_lawful (Lab := LC.Lab2 k ⊕ LC.Lab2 k)).option M
  · exact TC.Lens.op_conjTranspose (TC.HasData.outField_lawful (Lab := LC.Lab2 k ⊕ LC.Lab2 k)).option M

private theorem ordPairOp_liftList_eq_right {k : ℕ} (b : Bool) (ℓ : SampleList)
    (M : CMatrix (TC.Dat k)) :
    ordPairOp b (liftList ℓ M) = ordPairOp b 1 * listFieldOp ℓ M := by
  have h := congrArg Matrix.conjTranspose (ordPairOp_liftList_eq b ℓ Mᴴ)
  rw [ordPairOp_conjTranspose, liftList_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul, (ordPairOp_one_isHermitian (k := k) b).eq,
    listFieldOp_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
  exact h

/-- **Exact match between `ordPairOp` and `TC.Regs.cfg.op1`**: on `LC.OmegaOut`, lifting `M` to
list `ℓ` of box `b` at register `j` equals `ℛ.op1 (listAddr ℓ j) M` restricted to ordinary labels
of box `b` at register `j`. -/
theorem envRegOp_ordPairOp_liftList_eq
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (b : Bool) (ℓ : SampleList) (j : Fin P.L) (M : CMatrix (TC.Dat k)) :
    envRegOp (X := Out × P.Junk) (R := R) j (ordPairOp b (liftList ℓ M)) =
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 (listAddr ℓ j) M *
        envRegOp (X := Out × P.Junk) (R := R) j (ordPairOp b 1) := by
  rw [op1_listAddr_eq_envRegOp P R oL rL hoL hrL ℓ j M, ← envRegOp_mul, ordPairOp_liftList_eq]

private theorem envTensorOut_conjTranspose {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] (K : Fin P.L → CMatrix (Option (LA ⊕ LB))) :
    (envTensorOut P R K)ᴴ = envTensorOut P R (fun j => (K j)ᴴ) := by
  ext ω' ω
  simp only [Matrix.conjTranspose_apply, envTensorOut, Matrix.of_apply]
  by_cases h : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
  · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h, star_prod]
  · have h' : ¬ (ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1) := fun h2 => h ⟨h2.1.symm, h2.2.symm⟩
    rw [if_neg h', if_neg h, star_zero]

private theorem envTensorOut_one {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] :
    envTensorOut P R (fun _ : Fin P.L => (1 : CMatrix (Option (LA ⊕ LB)))) = 1 := by
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  simp only [envTensorOut, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : x' = x ∧ r' = r
  · rw [if_pos h]
    by_cases he : e' = e
    · subst he; simp [h]
    · simp only [h.1, h.2, he, and_false, ↓reduceIte]
      have hex : ∃ j, e' j ≠ e j := by
        by_contra hall; push Not at hall; exact he (funext hall)
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]

private theorem envTensorOut_eq_zero_of_exists_zero {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] {K : Fin P.L → CMatrix (Option (LA ⊕ LB))}
    (h : ∃ j, K j = 0) : envTensorOut P R K = 0 := by
  obtain ⟨j, hj⟩ := h
  ext ω' ω
  simp only [envTensorOut, Matrix.of_apply, Matrix.zero_apply]
  split_ifs
  · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  · rfl

private theorem envRegOp_eq_envTensorOut {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] (j : Fin P.L) (M : CMatrix (Option (LA ⊕ LB))) :
    envRegOp (X := Out × P.Junk) (R := R) j M =
      envTensorOut P R (Function.update (fun _ => (1 : CMatrix (Option (LA ⊕ LB)))) j M) := by
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  simp only [envRegOp_apply, envTensorOut, Matrix.of_apply]
  by_cases hx : x' = x ∧ r' = r
  · simp only [hx.1, hx.2, true_and, if_true]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    by_cases he : Function.update e' j none = Function.update e j none
    · rw [if_pos he]
      have hprod : ∏ i ∈ Finset.univ.erase j,
          Function.update (fun _ : Fin P.L => (1 : CMatrix (Option (LA ⊕ LB)))) j M i (e' i) (e i) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          rw [Function.update_of_ne hij]
          have := congrFun he i
          simp only [Function.update_of_ne hij] at this
          rw [Matrix.one_apply, if_pos this]
      rw [hprod, mul_one]
    · rw [if_neg he]
      have hex : ∃ i, i ≠ j ∧ e' i ≠ e i := by
        by_contra hall; push Not at hall
        apply he; funext i
        by_cases hij : i = j
        · rw [hij, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hij, Function.update_of_ne hij, hall i hij]
      obtain ⟨i, hij, hei⟩ := hex
      have h0 : ∏ i' ∈ Finset.univ.erase j,
          Function.update (fun _ : Fin P.L => (1 : CMatrix (Option (LA ⊕ LB)))) j M i' (e' i') (e i') = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) (by
          rw [Function.update_of_ne hij, Matrix.one_apply_ne hei])
      rw [h0, mul_zero]
  · have h1 : ¬ (x' = x ∧ r' = r ∧ Function.update e' j none = Function.update e j none) :=
      fun h => hx ⟨h.1, h.2.1⟩
    rw [if_neg h1, if_neg hx]

private theorem envRegOp_mul_envTensorOut {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] (j : Fin P.L) (M : CMatrix (Option (LA ⊕ LB)))
    (K : Fin P.L → CMatrix (Option (LA ⊕ LB))) :
    envRegOp (X := Out × P.Junk) (R := R) j M * envTensorOut P R K =
      envTensorOut P R (Function.update K j (M * K j)) := by
  rw [envRegOp_eq_envTensorOut, ← envTensorOut_mul]
  congr 1; funext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [Function.update_of_ne hi]

private theorem envTensorOut_mul_envRegOp {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] (j : Fin P.L) (K : Fin P.L → CMatrix (Option (LA ⊕ LB)))
    (M : CMatrix (Option (LA ⊕ LB))) :
    envTensorOut P R K * envRegOp (X := Out × P.Junk) (R := R) j M =
      envTensorOut P R (Function.update K j (K j * M)) := by
  rw [envRegOp_eq_envTensorOut, ← envTensorOut_mul]
  congr 1; funext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [Function.update_of_ne hi]

private theorem envTensorOut_sum_piFinset {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] {α : Type*} [DecidableEq α]
    (S : Fin P.L → Finset α)
    (F : Fin P.L → α → CMatrix (Option (LA ⊕ LB))) :
    ∑ rs ∈ Fintype.piFinset S, envTensorOut P R (fun j => F j (rs j)) =
      envTensorOut P R (fun j => ∑ x ∈ S j, F j x) := by
  ext ω' ω
  simp only [Matrix.sum_apply, envTensorOut, Matrix.of_apply]
  by_cases h : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
  · simp only [h]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun rs _ => rfl
  · simp [h]

private theorem noncommProd_image_inj {α β M : Type*} [DecidableEq α] [DecidableEq β] [Monoid M]
    (s : Finset α) (g : α → β) (hg : Function.Injective g) (f : β → M)
    (comm : Set.Pairwise (↑(s.image g)) fun a b => Commute (f a) (f b)) :
    (s.image g).noncommProd f comm =
      s.noncommProd (fun a => f (g a))
        (fun a ha b hb hne => comm (Finset.mem_image_of_mem g ha)
          (Finset.mem_image_of_mem g hb) (fun he => hne (hg he))) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hna : g a ∉ s.image g := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro b hb he; exact ha (hg he ▸ hb)
    have hcomm' : Set.Pairwise (↑(s.image g)) fun x y => Commute (f x) (f y) :=
      comm.mono (by simp [Finset.image_insert])
    have h1 : ((insert a s).image g).noncommProd f comm =
        (insert (g a) (s.image g)).noncommProd f (by rwa [← Finset.image_insert]) :=
      Finset.noncommProd_congr (Finset.image_insert g a s) (fun _ _ => rfl) comm
    have hcomm_a : Set.Pairwise (↑(insert a s)) fun x y => Commute (f (g x)) (f (g y)) :=
      fun x hx y hy hne => comm (Finset.mem_image_of_mem g hx) (Finset.mem_image_of_mem g hy)
        (fun he => hne (hg he))
    have h2 : (insert a s).noncommProd (fun x => f (g x)) hcomm_a =
        f (g a) * s.noncommProd (fun x => f (g x))
          (fun x hx y hy hne => hcomm_a (Finset.mem_insert_of_mem hx)
            (Finset.mem_insert_of_mem hy) hne) :=
      Finset.noncommProd_insert_of_notMem s a (fun x => f (g x)) hcomm_a ha
    exact h1.trans ((Finset.noncommProd_insert_of_notMem _ _ _ _ hna).trans
      (by rw [ih hcomm', h2]))

private theorem noncommProd_op1_mul_envTensorOut
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (ℓ : SampleList) (T : Finset (Fin P.L)) (M : Fin P.L → CMatrix (TC.Dat k))
    (K : Fin P.L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    T.noncommProd (fun j => ℛ.op1 (listAddr ℓ j) (M j))
      (fun _ _ _ _ h => ℛ.op1_commute (fun he => h (listAddr_injective ℓ he)) _ _) *
      envTensorOut P R K =
      envTensorOut P R (fun j => if j ∈ T then listFieldOp ℓ (M j) * K j else K j) := by
  intro ℛ
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T' hj ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, Matrix.mul_assoc, ih,
      op1_listAddr_eq_envRegOp P R oL rL hoL hrL ℓ j (M j), envRegOp_mul_envTensorOut]
    congr 1; funext i
    by_cases hi : i = j
    · subst hi; simp [hj]
    · simp [hi]

private theorem regPresProj_mul_envTensorOut
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (ℓ : SampleList) (T : Finset (Fin P.L))
    (K : Fin P.L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    regPresProj ℛ (T.image (listAddr ℓ)) * envTensorOut P R K =
      envTensorOut P R (fun j => if j ∈ T then listFieldOp ℓ 1 * K j else K j) := by
  intro ℛ
  have hprod : regPresProj ℛ (T.image (listAddr ℓ)) =
      T.noncommProd (fun j => ℛ.op1 (listAddr ℓ j) 1)
        (fun _ _ _ _ h => ℛ.op1_commute (fun he => h (listAddr_injective ℓ he)) _ _) := by
    rw [regPresProj]
    exact noncommProd_image_inj T (listAddr ℓ) (listAddr_injective ℓ) _ _
  rw [hprod]
  exact noncommProd_op1_mul_envTensorOut P R oL rL hoL hrL ℓ T (fun _ => 1) K

private theorem regDirWord_mul_envTensorOut
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (ℓ : SampleList) (T A : Finset (Fin P.L)) (z : TC.Dat k → ℂ)
    (K : Fin P.L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    regDirWord ℛ (T.image (listAddr ℓ)) (A.image (listAddr ℓ)) z * envTensorOut P R K =
      envTensorOut P R (fun j =>
        if j ∈ T then
          listFieldOp ℓ (if j ∈ A then Matrix.vecMulVec z (star z) else 1 - Matrix.vecMulVec z (star z)) * K j
        else K j) := by
  intro ℛ
  have hprod : regDirWord ℛ (T.image (listAddr ℓ)) (A.image (listAddr ℓ)) z =
      T.noncommProd (fun j => ℛ.op1 (listAddr ℓ j)
        (if j ∈ A then Matrix.vecMulVec z (star z) else 1 - Matrix.vecMulVec z (star z)))
        (fun _ _ _ _ h => ℛ.op1_commute (fun he => h (listAddr_injective ℓ he)) _ _) := by
    rw [regDirWord, noncommProd_image_inj T (listAddr ℓ) (listAddr_injective ℓ) _ _]
    refine Finset.noncommProd_congr rfl (fun j _ => ?_) _
    have hmem : listAddr ℓ j ∈ A.image (listAddr ℓ) ↔ j ∈ A := by
      simp only [Finset.mem_image]
      exact ⟨fun ⟨j', hj', he⟩ => listAddr_injective ℓ he ▸ hj', fun hj => ⟨j, hj, rfl⟩⟩
    simp [hmem]
  rw [hprod]
  exact noncommProd_op1_mul_envTensorOut P R oL rL hoL hrL ℓ T _ K

private theorem envRegOp_commute_op1_ne
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (j : Fin P.L) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
    {a : TC.Addr P.L} (haIn : a ≠ .slotIn j) (haOut : a ≠ .slotOut j)
    (N : CMatrix (TC.Dat k)) :
    Commute (envRegOp (X := Out × P.Junk) (R := R) j M)
      ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 a N) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  cases a with
  | out =>
    have h := TC.Regs.cfg_op1_out (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL N
    show Commute (envRegOp j M) (ℛ.op1 .out N)
    rw [show ℛ.op1 .out N = sysRefOp P R (oL.op N ⊗ₖ (1 : CMatrix R)) by
      ext ⟨x', r', e'⟩ ⟨x, r, e⟩
      rw [h, sysRefOp, Matrix.of_apply, Matrix.kronecker_apply, Matrix.kronecker_apply,
        Matrix.one_apply, Matrix.one_apply]
      by_cases he : e' = e <;> by_cases hr : r' = r <;> simp [he, hr]]
    exact (sysRefOp_commute_envRegOp P R _ j M).symm
  | ref =>
    show Commute (envRegOp j M) (ℛ.op1 .ref N)
    rw [show ℛ.op1 .ref N = sysRefOp P R ((1 : CMatrix (Out × P.Junk)) ⊗ₖ rL.op N) by
      ext ⟨x', r', e'⟩ ⟨x, r, e⟩
      rw [TC.Regs.op1_apply, sysRefOp, Matrix.of_apply, Matrix.kronecker_apply,
        Matrix.one_apply]
      have hlink : (ℛ.lens .ref).link (x', r', e') (x, r, e) =
          if x' = x ∧ e' = e then rL.link r' r else none := by
        cases hl : rL.link r' r with
        | some p =>
          have ⟨hg, hs⟩ := (TC.Lens.link_eq_some_iff hrL).1 hl
          by_cases hc : x' = x ∧ e' = e
          · rw [if_pos hc, (TC.Lens.link_eq_some_iff (ℛ.lawful .ref)).2]
            exact ⟨hg, by simp [ℛ, hs, hc.1, hc.2]⟩
          · rw [if_neg hc]
            cases ho : (ℛ.lens .ref).link (x', r', e') (x, r, e) with
            | none => rfl
            | some q =>
              have ⟨_, hs'⟩ := (TC.Lens.link_eq_some_iff (ℛ.lawful .ref)).1 ho
              simp only [ℛ, TC.Regs.cfg_set_ref, Prod.mk.injEq] at hs'
              exact absurd ⟨hs'.1, hs'.2.2⟩ hc
        | none =>
          by_cases hc : x' = x ∧ e' = e
          · rw [if_pos hc]
            cases ho : (ℛ.lens .ref).link (x', r', e') (x, r, e) with
            | none => rfl
            | some q =>
              have ⟨hg', hs'⟩ := (TC.Lens.link_eq_some_iff (ℛ.lawful .ref)).1 ho
              simp only [ℛ, TC.Regs.cfg_get_ref, TC.Regs.cfg_set_ref, Prod.mk.injEq] at hg' hs'
              have := (TC.Lens.link_eq_some_iff hrL).2 ⟨hg', hs'.2.1⟩
              rw [hl] at this; simp at this
          · rw [if_neg hc]
            cases ho : (ℛ.lens .ref).link (x', r', e') (x, r, e) with
            | none => rfl
            | some q =>
              have ⟨_, hs'⟩ := (TC.Lens.link_eq_some_iff (ℛ.lawful .ref)).1 ho
              simp only [ℛ, TC.Regs.cfg_set_ref, Prod.mk.injEq] at hs'
              exact absurd ⟨hs'.1, hs'.2.2⟩ hc
      rw [hlink]
      by_cases he : e' = e <;> by_cases hx : x' = x <;> simp [he, hx, TC.Lens.op_apply]]
    exact (sysRefOp_commute_envRegOp P R _ j M).symm
  | slotIn i =>
    have hij : j ≠ i := fun h => haIn (by rw [h])
    rw [show TC.Addr.slotIn i = listAddr .uA i from rfl, op1_listAddr_eq_envRegOp]
    exact envRegOp_commute hij M _
  | slotOut i =>
    have hij : j ≠ i := fun h => haOut (by rw [h])
    rw [show TC.Addr.slotOut i = listAddr .v i from rfl, op1_listAddr_eq_envRegOp]
    exact envRegOp_commute hij M _

private theorem envRegOp_commute_bellAt
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (j : Fin P.L) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
    {a₁ a₂ : TC.Addr P.L} (hne : a₁ ≠ a₂)
    (h1In : a₁ ≠ .slotIn j) (h1Out : a₁ ≠ .slotOut j)
    (h2In : a₂ ≠ .slotIn j) (h2Out : a₂ ≠ .slotOut j) :
    Commute (envRegOp (X := Out × P.Junk) (R := R) j M)
      ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).bellAt a₁ a₂) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  have hbell : LC.bellProj (TC.Dat k) =
      (Fintype.card (TC.Dat k) : ℂ)⁻¹ •
        ∑ x : TC.Dat k, ∑ y : TC.Dat k,
          Matrix.single x y (1 : ℂ) ⊗ₖ Matrix.single x y (1 : ℂ) := by
    ext ⟨x, x'⟩ ⟨y, y'⟩
    simp only [LC.bellProj_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Matrix.kronecker_apply, Matrix.single_apply]
    by_cases h : x = x' ∧ y = y'
    · rw [if_pos h, h.1, h.2, Finset.sum_eq_single x']
      · rw [Finset.sum_eq_single y']
        · simp
        · intro j' _ hj'; simp [hj']
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro i' _ hi'; simp [hi']
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]
      refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i' _ =>
        Finset.sum_eq_zero fun j' _ => ?_)).symm
      by_cases h1 : i' = x ∧ j' = y
      · rw [if_pos h1, one_mul, if_neg]
        rintro ⟨hix, hjy⟩; exact h ⟨h1.1.symm.trans hix, h1.2.symm.trans hjy⟩
      · rw [if_neg h1, zero_mul]
  rw [TC.Regs.bellAt, hbell, ℛ.op2_smul, ℛ.op2_sum]
  refine Commute.smul_right (Commute.sum_right _ _ _ fun x _ => ?_) _
  rw [ℛ.op2_sum]
  refine Commute.sum_right _ _ _ fun y _ => ?_
  rw [← ℛ.op1_mul_op1 hne]
  exact (envRegOp_commute_op1_ne P R oL rL hoL hrL j M h1In h1Out _).mul_right
    (envRegOp_commute_op1_ne P R oL rL hoL hrL j M h2In h2Out _)

private theorem envRegOp_commute_survStep
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (ℓ : SampleList) (mask : Fin P.L → Bool)
    {Y : TC.Addr P.L} (hY : ∀ j, mask j = true → Y ≠ .slotIn j ∧ Y ≠ .slotOut j)
    (r : SampleSeq P.L des) {i j : Fin P.L} (hij : j ≠ i) (x : SurvRec des)
    (hiY : Y ≠ listAddr ℓ i) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    Commute (envRegOp (X := Out × P.Junk) (R := R) j (survStepKraus des P.pattern a ℓ mask j r x))
      (ℛ.bellAt Y (listAddr ℓ i)) := by
  intro ℛ
  by_cases hm : mask j = true
  · have ⟨hIn, hOut⟩ := hY j hm
    have h2In : listAddr ℓ i ≠ .slotIn j := by cases ℓ <;> simp [listAddr, hij.symm]
    have h2Out : listAddr ℓ i ≠ .slotOut j := by cases ℓ <;> simp [listAddr, hij.symm]
    exact envRegOp_commute_bellAt P R oL rL hoL hrL j _ hiY hIn hOut h2In h2Out
  · cases x with
    | sampled _ _ =>
      rw [survStepKraus, envRegOp_one]; exact Commute.one_left _
    | discard =>
      simp only [survStepKraus, hm, Bool.false_eq_true, ↓reduceIte, envRegOp_one]
      exact Commute.one_left _
    | survive =>
      simp only [survStepKraus, hm, Bool.false_eq_true, ↓reduceIte]
      have h0 : envRegOp (X := Out × P.Junk) (R := R) j (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 := by
        ext ω' ω; simp [envRegOp_apply]
      rw [h0]; exact Commute.zero_left _

private theorem envTensorOut_commute_of_factors {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] (K : Fin P.L → CMatrix (Option (LA ⊕ LB)))
    (A : CMatrix (LC.OmegaOut P R LA LB))
    (h : ∀ j, Commute (envRegOp (X := Out × P.Junk) (R := R) j (K j)) A) :
    Commute (envTensorOut P R K) A := by
  have hprod : ∀ T : Finset (Fin P.L),
      Commute (envTensorOut P R (fun j => if j ∈ T then K j else 1)) A := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ↓reduceIte, envTensorOut_one]
      exact Commute.one_left A
    | @insert j T' hj ih =>
      have heq : envTensorOut P R (fun i => if i ∈ insert j T' then K i else 1) =
          envRegOp (X := Out × P.Junk) (R := R) j (K j) *
            envTensorOut P R (fun i => if i ∈ T' then K i else 1) := by
        rw [envRegOp_mul_envTensorOut]
        congr 1; funext i
        by_cases hi : i = j
        · subst hi; simp [hj]
        · simp [hi]
      rw [heq]
      exact (h j).mul_left ih
  simpa using hprod Finset.univ

omit R in
private theorem effWeight_isHermitian (des : Design (TC.Dat k)) (pat : Fin P.L → Bool) (a : ℝ)
    (ℓ : SampleList) (i : Fin P.L) (r : SampleSeq P.L des) :
    (effWeight des pat a ℓ i r).IsHermitian := by
  unfold effWeight; split_ifs
  · ext u v
    have h := congrFun (congrFun (Ci_isHermitian des pat a ℓ i r).eq v) u
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
  · exact Ci_isHermitian des pat a ℓ i r

private theorem survOut_eq_zero_of_unmasked {des : Design (TC.Dat k)} {a : ℝ} {ℓ : SampleList}
    {mask : Fin P.L → Bool} {rs : Fin P.L → SurvRec des}
    (h : ∃ j ∈ survSlots rs, mask j = false) :
    survOut P R des a ℓ mask rs = 0 := by
  obtain ⟨j, hj, hm⟩ := h
  have hrs : rs j = .survive := (Finset.mem_filter.mp hj).2
  refine envTensorOut_eq_zero_of_exists_zero P R ⟨j, ?_⟩
  simp [survStepKraus, hrs, hm]

/-- **Per-sample norm preservation of `survOut`**: summing `‖survOut rs *ᵥ w‖²` over all survivor
records `rs` refining a fixed sample sequence `r` recovers `‖w‖²`. -/
theorem sum_normSq_survOut_fiber
    (des : Design (TC.Dat k)) (a : ℝ) (ℓ : SampleList)
    (mask : Fin P.L → Bool) (r : SampleSeq P.L des)
    (w : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
        ∑ ω, ‖(survOut P R des a ℓ mask rs *ᵥ w) ω‖ ^ 2 =
      ∑ ω, ‖w ω‖ ^ 2 := by
  let fib (j : Fin P.L) : Finset (SurvRec des) :=
    Finset.univ.filter fun x : SurvRec des => x.sample = r j
  have hfilt : Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r) =
      Fintype.piFinset fib := by
    ext rs; simp [fib, Fintype.mem_piFinset, funext_iff]
  rw [hfilt]
  have hnorm : ∀ rs, ∑ ω, ‖(survOut P R des a ℓ mask rs *ᵥ w) ω‖ ^ 2 =
      (star w ⬝ᵥ (((survOut P R des a ℓ mask rs)ᴴ * survOut P R des a ℓ mask rs) *ᵥ w)).re := by
    intro rs
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
      re_star_dotProduct_self_eq]
  simp_rw [hnorm]
  rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec]
  have hsum : ∑ rs ∈ Fintype.piFinset fib,
      (survOut P R des a ℓ mask rs)ᴴ * survOut P R des a ℓ mask rs = 1 := by
    have hcongr : ∑ rs ∈ Fintype.piFinset fib,
        (survOut P R des a ℓ mask rs)ᴴ * survOut P R des a ℓ mask rs =
        ∑ rs ∈ Fintype.piFinset fib, envTensorOut P R (fun j =>
          (survStepKraus des P.pattern a ℓ mask j r (rs j))ᴴ *
            survStepKraus des P.pattern a ℓ mask j r (rs j)) := by
      refine Finset.sum_congr rfl fun rs hrs => ?_
      have hsam : (fun j => (rs j).sample) = r := funext fun j => (Finset.mem_filter.mp
        (Fintype.mem_piFinset.mp hrs j)).2
      simp only [survOut, hsam, envTensorOut_conjTranspose, ← envTensorOut_mul]
    rw [hcongr, envTensorOut_sum_piFinset P R fib (fun j x =>
      (survStepKraus des P.pattern a ℓ mask j r x)ᴴ *
        survStepKraus des P.pattern a ℓ mask j r x)]
    have hcomp : (fun j => ∑ x ∈ fib j,
        (survStepKraus des P.pattern a ℓ mask j r x)ᴴ *
          survStepKraus des P.pattern a ℓ mask j r x) = fun _ => 1 :=
      funext fun j => survStepKraus_fiber_complete des P.pattern a ℓ mask j r
    rw [hcomp, envTensorOut_one]
  rw [hsum, Matrix.one_mulVec, re_star_dotProduct_self_eq]

/-- Every vector after `survOut rs` is supported on configurations carrying all surviving
registers `survAddrs ℓ rs`. -/
theorem regPresProj_mulVec_survOut
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (ℓ : SampleList) (mask : Fin P.L → Bool)
    (rs : Fin P.L → SurvRec des) (w : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    regPresProj (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL)
        (survAddrs ℓ rs) *ᵥ (survOut P R des a ℓ mask rs *ᵥ w) =
      survOut P R des a ℓ mask rs *ᵥ w := by
  rw [Matrix.mulVec_mulVec]
  suffices h : regPresProj (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL)
      (survAddrs ℓ rs) * survOut P R des a ℓ mask rs = survOut P R des a ℓ mask rs by
    rw [h]
  by_cases hun : ∃ j ∈ survSlots rs, mask j = false
  · rw [survOut_eq_zero_of_unmasked P R hun, Matrix.mul_zero]
  · push Not at hun
    rw [survAddrs, survOut, regPresProj_mul_envTensorOut]
    congr 1; funext j
    split_ifs with hj
    · have hrs : rs j = .survive := (Finset.mem_filter.mp hj).2
      have hm : mask j = true := by
        cases hm' : mask j
        · exact absurd hm' (hun j hj)
        · rfl
      have hsam : (rs j).sample = none := by rw [hrs]; rfl
      simp only [survStepKraus, hrs, hm, ↓reduceIte]
      rw [ordPairOp_liftList_eq, ← Matrix.mul_assoc, ← listFieldOp_mul, Matrix.one_mul]
    · rfl

/-- **Exact match between `regCountProj` and `dirTestOut`** for a uniform-parity mask `mask`:
on `v := survOut rs *ᵥ w`, the expectation of `regCountProj ℛ (survAddrs ℓ rs) z K` equals the sum
of `‖dirTestOut … |z_in⟩⟨z_in| rd *ᵥ v‖²` over all refinements `rd` of `rs` with `hitCount rd = K`,
where `z_in = star z` when `ℓ = .v` on `B`-slots and `z_in = z` otherwise. -/
theorem regCountProj_survOut_eq_sum_dirTestOut
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (ℓ : SampleList) (mask : Fin P.L → Bool)
    (transp : Bool) (htransp : ∀ i, mask i = true → decide (ℓ = .v ∧ P.pattern i = true) = transp)
    {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1) (rs : Fin P.L → SurvRec des)
    (w : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) (K : ℕ) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let z_in : TC.Dat k → ℂ := if transp then star z else z
    (star (survOut P R des a ℓ mask rs *ᵥ w) ⬝ᵥ
        (regCountProj ℛ (survAddrs ℓ rs) z K *ᵥ (survOut P R des a ℓ mask rs *ᵥ w))).re =
      ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → DirTestRec des =>
          (fun j => (rd j).toSurv) = rs ∧ hitCount rd = K),
        ∑ ω, ‖(dirTestOut P R des ℓ (Matrix.vecMulVec z_in (star z_in)) rd *ᵥ
          (survOut P R des a ℓ mask rs *ᵥ w)) ω‖ ^ 2 := by
  intro ℛ z_in
  by_cases hun : ∃ j ∈ survSlots rs, mask j = false
  · simp [survOut_eq_zero_of_unmasked P R hun]
  · push Not at hun
    have hmask_surv : ∀ j ∈ survSlots rs, mask j = true := fun j hj => by
      cases hm : mask j
      · exact absurd hm (hun j hj)
      · rfl
    have hz_in : star z_in ⬝ᵥ z_in = 1 := by
      dsimp only [z_in]; split_ifs
      · rwa [star_star, dotProduct_comm]
      · exact hz
    have hword_eq : ∀ rd : Fin P.L → DirTestRec des, (fun j => (rd j).toSurv) = rs →
        let A := Finset.univ.filter (fun j : Fin P.L => rd j = .survHit)
        dirTestOut P R des ℓ (Matrix.vecMulVec z_in (star z_in)) rd *
            survOut P R des a ℓ mask rs =
          regDirWord ℛ (survAddrs ℓ rs) (A.image (listAddr ℓ)) z *
            survOut P R des a ℓ mask rs := by
      intro rd hrd A
      rw [dirTestOut, survOut, ← envTensorOut_mul, survAddrs, regDirWord_mul_envTensorOut]
      congr 1; funext j
      have hj_eq : (rd j).toSurv = rs j := congrFun hrd j
      by_cases hjs : j ∈ survSlots rs
      · rw [if_pos hjs]
        have hrs : rs j = .survive := (Finset.mem_filter.mp hjs).2
        have hmj : mask j = true := hmask_surv j hjs
        have hsam : (rs j).sample = none := by rw [hrs]; rfl
        have htr : decide (ℓ = .v ∧ P.pattern j = true) = transp := htransp j hmj
        have hzeff : (if ℓ = .v ∧ P.pattern j = true then star z_in else z_in) = z := by
          dsimp only [z_in]
          by_cases hc : ℓ = .v ∧ P.pattern j = true
          · rw [if_pos hc]
            have : transp = true := by simpa [hc] using htr.symm
            rw [if_pos this, star_star]
          · rw [if_neg hc]
            have : transp = false := by simpa [hc] using htr.symm
            rw [if_neg (by simp [this])]
        have hord_abs : ordPairOp (P.pattern j) 1 *
            survStepKraus des P.pattern a ℓ mask j (fun i => (rs i).sample) (rs j) =
            survStepKraus des P.pattern a ℓ mask j (fun i => (rs i).sample) (rs j) := by
          simp only [survStepKraus, hrs, hmj, ↓reduceIte]
          exact ordPairOp_one_mul _ _
        cases hdj : rd j with
        | sampled _ _ => rw [hdj] at hj_eq; simp [DirTestRec.toSurv, hrs] at hj_eq
        | discard => rw [hdj] at hj_eq; simp [DirTestRec.toSurv, hrs] at hj_eq
        | survHit =>
          have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdj⟩
          rw [if_pos hjA, dirTestStepKraus_vecMulVec_hit des P.pattern ℓ hz_in j]
          dsimp only; rw [hzeff, ordPairOp_liftList_eq, Matrix.mul_assoc, hord_abs]
        | survMiss =>
          have hjA : j ∉ A := by simp [A, hdj]
          rw [if_neg hjA, dirTestStepKraus_vecMulVec_miss des P.pattern ℓ hz_in j]
          dsimp only; rw [hzeff, ordPairOp_liftList_eq, Matrix.mul_assoc, hord_abs]
      · rw [if_neg hjs]
        have hrs_ne : rs j ≠ .survive := fun h => hjs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        cases hdj : rd j with
        | sampled ku kv => simp [dirTestStepKraus]
        | discard => simp [dirTestStepKraus]
        | survHit => rw [hdj] at hj_eq; exact absurd hj_eq.symm hrs_ne
        | survMiss => rw [hdj] at hj_eq; exact absurd hj_eq.symm hrs_ne
    let v := survOut P R des a ℓ mask rs *ᵥ w
    have hword_herm : ∀ B : Finset (TC.Addr P.L),
        (regDirWord ℛ (survAddrs ℓ rs) B z).IsHermitian := fun B => by
      have h : ∀ S : Finset (TC.Addr P.L), (regDirWord ℛ S B z).IsHermitian := fun S => by
        induction S using Finset.induction_on with
        | empty => rw [regDirWord, Finset.noncommProd_empty]; exact Matrix.isHermitian_one
        | @insert a S ha ih =>
          rw [regDirWord, Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
          have hfac : (ℛ.op1 a (if a ∈ B then Matrix.vecMulVec z (star z)
              else 1 - Matrix.vecMulVec z (star z))).IsHermitian := by
            refine ℛ.op1_isHermitian a ?_
            split_ifs
            · exact (Matrix.posSemidef_vecMulVec_self_star z).isHermitian
            · exact Matrix.isHermitian_one.sub (Matrix.posSemidef_vecMulVec_self_star z).isHermitian
          have hcomm : Commute (regDirWord ℛ S B z)
              (ℛ.op1 a (if a ∈ B then Matrix.vecMulVec z (star z)
                else 1 - Matrix.vecMulVec z (star z))) :=
            (Finset.noncommProd_commute _ _ _ _ fun b hb =>
              ℛ.op1_commute (show a ≠ b from fun he => ha (he ▸ hb)) _ _).symm
          show (ℛ.op1 a _ * regDirWord ℛ S B z)ᴴ = _
          rw [Matrix.conjTranspose_mul, ih.eq, hfac.eq, hcomm.eq]; rfl
      exact h _
    have hword_sq : ∀ B : Finset (TC.Addr P.L),
        regDirWord ℛ (survAddrs ℓ rs) B z * regDirWord ℛ (survAddrs ℓ rs) B z =
          regDirWord ℛ (survAddrs ℓ rs) B z := fun B => by
      have h : ∀ S : Finset (TC.Addr P.L),
          regDirWord ℛ S B z * regDirWord ℛ S B z = regDirWord ℛ S B z := fun S => by
        induction S using Finset.induction_on with
        | empty => simp [regDirWord]
        | @insert a S ha ih =>
          rw [regDirWord, Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
          have hcomm : Commute (regDirWord ℛ S B z)
              (ℛ.op1 a (if a ∈ B then Matrix.vecMulVec z (star z)
                else 1 - Matrix.vecMulVec z (star z))) :=
            (Finset.noncommProd_commute _ _ _ _ fun b hb =>
              ℛ.op1_commute (show a ≠ b from fun he => ha (he ▸ hb)) _ _).symm
          let M : CMatrix (TC.Dat k) :=
            if a ∈ B then Matrix.vecMulVec z (star z) else 1 - Matrix.vecMulVec z (star z)
          have hP2 : M * M = M := by
            dsimp only [M]; split_ifs
            · rw [Matrix.vecMulVec_mul_vecMulVec, hz, one_smul]
            · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
                Matrix.vecMulVec_mul_vecMulVec, hz, one_smul]; abel
          calc ℛ.op1 a M * regDirWord ℛ S B z * (ℛ.op1 a M * regDirWord ℛ S B z)
              = ℛ.op1 a M * (regDirWord ℛ S B z * ℛ.op1 a M) * regDirWord ℛ S B z := by
                  simp only [Matrix.mul_assoc]
            _ = (ℛ.op1 a M * ℛ.op1 a M) * (regDirWord ℛ S B z * regDirWord ℛ S B z) := by
                  rw [hcomm.eq]; simp only [Matrix.mul_assoc]; rfl
            _ = ℛ.op1 a M * regDirWord ℛ S B z := by rw [← ℛ.op1_mul, hP2, ih]
      exact h _
    have hnorm_word : ∀ B ∈ (survAddrs ℓ rs).powersetCard K,
        (star v ⬝ᵥ (regDirWord ℛ (survAddrs ℓ rs) B z *ᵥ v)).re =
          ∑ ω, ‖(regDirWord ℛ (survAddrs ℓ rs) B z *ᵥ v) ω‖ ^ 2 := by
      intro B _
      let Q := regDirWord ℛ (survAddrs ℓ rs) B z
      have hQh : Qᴴ = Q := (hword_herm B).eq
      have hQsq : Q * Q = Q := hword_sq B
      have hnorm_u : ∀ u : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ,
          (star u ⬝ᵥ (Q *ᵥ u)).re = ∑ ω, ‖(Q *ᵥ u) ω‖ ^ 2 := fun u => by
        have h1 : star u ⬝ᵥ (Q *ᵥ u) = star (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQh, hQsq]
        rw [h1, re_star_dotProduct_self_eq]
      exact hnorm_u v
    rw [regCountProj, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum,
      Finset.sum_congr rfl hnorm_word]
    refine (Finset.sum_bij
      (fun rd _ => (Finset.univ.filter (fun j : Fin P.L => rd j = .survHit)).image (listAddr ℓ))
      ?_ ?_ ?_ ?_).symm
    · intro rd hrd
      obtain ⟨hsur, hhit⟩ := (Finset.mem_filter.mp hrd).2
      refine Finset.mem_powersetCard.mpr ⟨Finset.image_subset_image fun j hj => ?_, ?_⟩
      · have hdj : rd j = .survHit := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have := congrFun hsur j; rw [hdj] at this; exact this.symm
      · rw [Finset.card_image_of_injective _ (listAddr_injective ℓ)]
        have hhc : hitCount rd = (Finset.univ.filter (fun j : Fin P.L => rd j = .survHit)).card := rfl
        rw [← hhc, hhit]
    · intro rd₁ hrd₁ rd₂ hrd₂ heq
      dsimp only at heq
      have hs₁ := (Finset.mem_filter.mp hrd₁).2.1
      have hs₂ := (Finset.mem_filter.mp hrd₂).2.1
      funext j
      have h1 : (rd₁ j).toSurv = rs j := congrFun hs₁ j
      have h2 : (rd₂ j).toSurv = rs j := congrFun hs₂ j
      have hiff : rd₁ j = .survHit ↔ rd₂ j = .survHit := by
        have hm : listAddr ℓ j ∈ (Finset.univ.filter (fun i : Fin P.L => rd₁ i = .survHit)).image (listAddr ℓ) ↔
            listAddr ℓ j ∈ (Finset.univ.filter (fun i : Fin P.L => rd₂ i = .survHit)).image (listAddr ℓ) := by
          rw [heq]
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        constructor
        · intro hh
          obtain ⟨i, hi, he⟩ := hm.mp ⟨j, hh, rfl⟩
          exact listAddr_injective ℓ he ▸ hi
        · intro hh
          obtain ⟨i, hi, he⟩ := hm.mpr ⟨j, hh, rfl⟩
          exact listAddr_injective ℓ he ▸ hi
      cases hdj1 : rd₁ j with
      | sampled ku₁ kv₁ =>
        cases hdj2 : rd₂ j with
        | sampled ku₂ kv₂ =>
          rw [hdj1] at h1; rw [hdj2] at h2
          exact h1.trans h2.symm |> fun h => by
            cases h; rfl
        | discard => rw [hdj1] at h1; rw [hdj2] at h2; cases (h1.trans h2.symm)
        | survHit => rw [hdj1] at h1; rw [hdj2] at h2; cases (h1.trans h2.symm)
        | survMiss => rw [hdj1] at h1; rw [hdj2] at h2; cases (h1.trans h2.symm)
      | discard =>
        cases hdj2 : rd₂ j with
        | sampled _ _ => rw [hdj1] at h1; rw [hdj2] at h2; cases (h1.trans h2.symm)
        | discard => rfl
        | survHit => rw [hdj1] at h1; rw [hdj2] at h2; cases (h1.trans h2.symm)
        | survMiss => rw [hdj1] at h1; rw [hdj2] at h2; cases (h1.trans h2.symm)
      | survHit =>
        exact (hiff.mp hdj1).symm
      | survMiss =>
        cases hdj2 : rd₂ j with
        | sampled _ _ => rw [hdj1] at h1; rw [hdj2] at h2; cases (h1.trans h2.symm)
        | discard => rw [hdj1] at h1; rw [hdj2] at h2; cases (h1.trans h2.symm)
        | survHit =>
          have : rd₁ j = .survHit := hiff.mpr hdj2
          rw [hdj1] at this; cases this
        | survMiss => rfl
    · intro B hB
      obtain ⟨hBS, hBc⟩ := Finset.mem_powersetCard.mp hB
      let rd : Fin P.L → DirTestRec des := fun j =>
        match rs j with
        | .sampled ku kv => .sampled ku kv
        | .discard => .discard
        | .survive => if listAddr ℓ j ∈ B then .survHit else .survMiss
      have hsur : (fun j => (rd j).toSurv) = rs := funext fun j => by
        dsimp only [rd]; cases rs j with
        | sampled _ _ => rfl
        | discard => rfl
        | survive => split_ifs <;> rfl
      have himg : (Finset.univ.filter (fun j : Fin P.L => rd j = .survHit)).image (listAddr ℓ) = B := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩
          dsimp only [rd] at hj
          cases hrs : rs j with
          | sampled _ _ => rw [hrs] at hj; cases hj
          | discard => rw [hrs] at hj; cases hj
          | survive => rw [hrs] at hj; split_ifs at hj with hb; exact hb
        · intro hx
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hBS hx)
          have hrs : rs j = .survive := (Finset.mem_filter.mp hj).2
          exact ⟨j, by simp [rd, hrs, hx], rfl⟩
      have hhit : hitCount rd = K := by
        rw [hitCount, ← Finset.card_image_of_injective _ (listAddr_injective ℓ), himg, hBc]
      exact ⟨rd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsur, hhit⟩, himg⟩
    · intro rd hrd
      have heq := hword_eq rd (Finset.mem_filter.mp hrd).2.1
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, heq]

/-- **Submask marginalization of `regCountProj` over a sample fiber**: summing the count projection
on a submask `mask' ≤ mask` over all survivor records `rs` refining `r` collapses the survivor
filter on `mask \ mask'` to the identity, matching `survOut` with `mask'`. -/
theorem sum_regCountProj_survOut_submask
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (ℓ : SampleList) (mask mask' : Fin P.L → Bool)
    (hsub : ∀ j, mask' j = true → mask j = true) (r : SampleSeq P.L des)
    (w : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) (z : TC.Dat k → ℂ) (K : ℕ) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
        (star (survOut P R des a ℓ mask rs *ᵥ w) ⬝ᵥ
          (regCountProj ℛ (((survSlots rs).filter (fun j => mask' j = true)).image (listAddr ℓ)) z K *ᵥ
            (survOut P R des a ℓ mask rs *ᵥ w))).re =
      ∑ rs' ∈ Finset.univ.filter (fun rs' : Fin P.L → SurvRec des => (fun j => (rs' j).sample) = r),
        (star (survOut P R des a ℓ mask' rs' *ᵥ w) ⬝ᵥ
          (regCountProj ℛ (survAddrs ℓ rs') z K *ᵥ
            (survOut P R des a ℓ mask' rs' *ᵥ w))).re := by
  intro ℛ
  let fib (j : Fin P.L) : Finset (SurvRec des) :=
    Finset.univ.filter fun x : SurvRec des => x.sample = r j
  have hcollapse : ∀ (m : Fin P.L → Bool), (∀ j, mask' j = true → m j = true) →
      ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
          (survOut P R des a ℓ m rs)ᴴ *
            regCountProj ℛ (((survSlots rs).filter (fun j => mask' j = true)).image (listAddr ℓ)) z K *
            survOut P R des a ℓ m rs =
        ∑ p₁ ∈ Fintype.piFinset (fun j : {j : Fin P.L // mask' j = true} => fib j.1),
          ∑ A ∈ (Finset.univ.filter fun j : {j : Fin P.L // mask' j = true} => p₁ j = .survive).powersetCard K,
            envTensorOut P R (fun j =>
              if h : mask' j = true then
                (survStepKraus des P.pattern a ℓ mask' j r (p₁ ⟨j, h⟩))ᴴ *
                  (if p₁ ⟨j, h⟩ = .survive then
                    listFieldOp ℓ (if ⟨j, h⟩ ∈ A then Matrix.vecMulVec z (star z)
                      else 1 - Matrix.vecMulVec z (star z))
                   else 1) *
                  survStepKraus des P.pattern a ℓ mask' j r (p₁ ⟨j, h⟩)
              else 1) := by
    intro m hm
    let S₁ := {j : Fin P.L // mask' j = true}
    let S₂ := {j : Fin P.L // ¬ mask' j = true}
    let e := Equiv.piEquivPiSubtypeProd (fun j : Fin P.L => mask' j = true) (fun _ => SurvRec des)
    let F₁ := Fintype.piFinset (fun j : S₁ => fib j.1)
    let F₂ := Fintype.piFinset (fun j : S₂ => fib j.1)
    let T₁ (p₁ : S₁ → SurvRec des) : Finset S₁ := Finset.univ.filter fun j => p₁ j = .survive
    have hreidx :
        ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
            (survOut P R des a ℓ m rs)ᴴ *
              regCountProj ℛ (((survSlots rs).filter (fun j => mask' j = true)).image (listAddr ℓ)) z K *
              survOut P R des a ℓ m rs =
          ∑ p₁ ∈ F₁, ∑ p₂ ∈ F₂,
            (survOut P R des a ℓ m (e.symm (p₁, p₂)))ᴴ *
              regCountProj ℛ (((T₁ p₁).image Subtype.val).image (listAddr ℓ)) z K *
              survOut P R des a ℓ m (e.symm (p₁, p₂)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun rs _ => e rs) ?_ ?_ ?_ ?_
      · intro rs hrs
        have hsam : ∀ j, (rs j).sample = r j := fun j => congrFun (Finset.mem_filter.mp hrs).2 j
        exact Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsam j.1⟩,
           Fintype.mem_piFinset.mpr fun j => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsam j.1⟩⟩
      · intro _ _ _ _ h; exact e.injective h
      · intro ⟨p₁, p₂⟩ hp
        obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
        refine ⟨e.symm (p₁, p₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j => ?_⟩,
          e.apply_symm_apply _⟩
        by_cases hj : mask' j = true
        · simpa [e, hj] using (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp₁ ⟨j, hj⟩)).2
        · simpa [e, hj] using (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp₂ ⟨j, hj⟩)).2
      · intro rs _
        have heq : (T₁ (e rs).1).image Subtype.val =
            (survSlots rs).filter (fun j => mask' j = true) := by
          ext j; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            T₁, survSlots, e, Equiv.piEquivPiSubtypeProd_apply]
          constructor
          · rintro ⟨⟨j', hj'⟩, hs, rfl⟩; exact ⟨hs, hj'⟩
          · rintro ⟨hs, hj'⟩; exact ⟨⟨j, hj'⟩, hs, rfl⟩
        rw [e.symm_apply_apply, heq]
    rw [hreidx]
    refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
    have hterm : ∀ p₂ ∈ F₂,
        (survOut P R des a ℓ m (e.symm (p₁, p₂)))ᴴ *
          regCountProj ℛ (((T₁ p₁).image Subtype.val).image (listAddr ℓ)) z K *
          survOut P R des a ℓ m (e.symm (p₁, p₂)) =
        ∑ A ∈ (T₁ p₁).powersetCard K,
          envTensorOut P R (fun j =>
            if h : mask' j = true then
              (survStepKraus des P.pattern a ℓ mask' j r (p₁ ⟨j, h⟩))ᴴ *
                (if p₁ ⟨j, h⟩ = .survive then
                  listFieldOp ℓ (if ⟨j, h⟩ ∈ A then Matrix.vecMulVec z (star z)
                    else 1 - Matrix.vecMulVec z (star z))
                 else 1) *
                survStepKraus des P.pattern a ℓ mask' j r (p₁ ⟨j, h⟩)
            else
              (survStepKraus des P.pattern a ℓ m j r (p₂ ⟨j, h⟩))ᴴ *
                survStepKraus des P.pattern a ℓ m j r (p₂ ⟨j, h⟩)) := by
      intro p₂ hp₂
      let rs := e.symm (p₁, p₂)
      have hsam : (fun j => (rs j).sample) = r := funext fun j => by
        by_cases hj : mask' j = true
        · simpa [rs, e, hj] using (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp₁ ⟨j, hj⟩)).2
        · simpa [rs, e, hj] using (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp₂ ⟨j, hj⟩)).2
      rw [regCountProj, Matrix.mul_sum, Matrix.sum_mul]
      refine (Finset.sum_bij (fun (A : Finset S₁) _ => (A.image Subtype.val).image (listAddr ℓ))
        ?_ ?_ ?_ ?_).symm
      · intro A hA
        obtain ⟨hAT, hAc⟩ := Finset.mem_powersetCard.mp hA
        refine Finset.mem_powersetCard.mpr
          ⟨Finset.image_subset_image (Finset.image_subset_image hAT), ?_⟩
        rw [Finset.card_image_of_injective _ (listAddr_injective ℓ),
          Finset.card_image_of_injective _ Subtype.val_injective, hAc]
      · intro A₁ _ A₂ _ heq
        have h1 := Finset.image_injective (listAddr_injective ℓ) heq
        exact Finset.image_injective Subtype.val_injective h1
      · intro B hB
        obtain ⟨hBT, hBc⟩ := Finset.mem_powersetCard.mp hB
        let A : Finset S₁ := Finset.univ.filter fun j : S₁ => listAddr ℓ j.1 ∈ B
        have himg : (A.image Subtype.val).image (listAddr ℓ) = B := by
          ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, A]
          constructor
          · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact hj
          · intro hx
            obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp (hBT hx)
            obtain ⟨j, -, hj_eq⟩ := Finset.mem_image.mp hw
            refine ⟨j.1, ⟨j, ?_, rfl⟩, ?_⟩
            · rwa [hj_eq, hw_eq]
            · rw [hj_eq, hw_eq]
        refine ⟨A, Finset.mem_powersetCard.mpr ⟨fun j hj => ?_, ?_⟩, himg⟩
        · have hx : listAddr ℓ j.1 ∈ B := (Finset.mem_filter.mp hj).2
          obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp (hBT hx)
          obtain ⟨j', hj', hj_eq⟩ := Finset.mem_image.mp hw
          have : j' = j := Subtype.ext (listAddr_injective ℓ (by rw [← hw_eq, ← hj_eq]))
          exact this ▸ hj'
        · rw [← Finset.card_image_of_injective _ Subtype.val_injective,
            ← Finset.card_image_of_injective _ (listAddr_injective ℓ), himg, hBc]
      · intro A _
        rw [show e.symm (p₁, p₂) = rs from rfl, Matrix.mul_assoc, survOut, hsam,
          regDirWord_mul_envTensorOut, envTensorOut_conjTranspose, ← envTensorOut_mul]
        congr 1; funext j
        by_cases hj : mask' j = true
        · have hmj : m j = true := hm j hj
          have hstep : survStepKraus des P.pattern a ℓ m j r (rs j) =
              survStepKraus des P.pattern a ℓ mask' j r (p₁ ⟨j, hj⟩) := by
            have hrsj : rs j = p₁ ⟨j, hj⟩ := by simp [rs, e, hj]
            rw [hrsj]
            cases p₁ ⟨j, hj⟩ <;> simp [survStepKraus, hj, hmj]
          have hmemT : j ∈ (T₁ p₁).image Subtype.val ↔ p₁ ⟨j, hj⟩ = .survive := by
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, T₁]
            exact ⟨fun ⟨j', hj', he⟩ => (Subtype.ext he : j' = ⟨j, hj⟩) ▸ hj',
              fun h => ⟨⟨j, hj⟩, h, rfl⟩⟩
          have hmemA : j ∈ A.image Subtype.val ↔ ⟨j, hj⟩ ∈ A := by
            simp only [Finset.mem_image]
            exact ⟨fun ⟨j', hj', he⟩ => (Subtype.ext he : j' = ⟨j, hj⟩) ▸ hj',
              fun h => ⟨⟨j, hj⟩, h, rfl⟩⟩
          simp only [hj, ↓reduceDIte, hstep, hmemT, hmemA]
          split_ifs <;> simp [Matrix.mul_assoc]
        · have hnotT : j ∉ (T₁ p₁).image Subtype.val := by
            simp only [Finset.mem_image, not_exists, not_and]
            intro j' _; exact fun he => hj (he ▸ j'.2)
          have hrsj : rs j = p₂ ⟨j, hj⟩ := by simp [rs, e, hj]
          simp [hj, hnotT, hrsj]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    let box (j : Fin P.L) : Finset (SurvRec des) :=
      if h : mask' j = true then {p₁ ⟨j, h⟩} else fib j
    let step (j : Fin P.L) (x : SurvRec des) : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
      if h : mask' j = true then
        (survStepKraus des P.pattern a ℓ mask' j r (p₁ ⟨j, h⟩))ᴴ *
          (if p₁ ⟨j, h⟩ = .survive then
            listFieldOp ℓ (if ⟨j, h⟩ ∈ A then Matrix.vecMulVec z (star z)
              else 1 - Matrix.vecMulVec z (star z))
           else 1) *
          survStepKraus des P.pattern a ℓ mask' j r (p₁ ⟨j, h⟩)
      else
        (survStepKraus des P.pattern a ℓ m j r x)ᴴ *
          survStepKraus des P.pattern a ℓ m j r x
    have hbij : ∑ p₂ ∈ F₂, envTensorOut P R (fun j => step j (e.symm (p₁, p₂) j)) =
        ∑ rs ∈ Fintype.piFinset box, envTensorOut P R (fun j => step j (rs j)) := by
      refine Finset.sum_bij (fun p₂ _ => e.symm (p₁, p₂)) ?_ ?_ ?_ ?_
      · intro p₂ hp₂
        refine Fintype.mem_piFinset.mpr fun j => ?_
        by_cases hj : mask' j = true
        · simp [box, hj, e]
        · simpa [box, hj, e] using Fintype.mem_piFinset.mp hp₂ ⟨j, hj⟩
      · intro p₂ p₂' _ _ heq
        have := congrArg (fun rs => (e rs).2) heq
        simpa [e] using this
      · intro rs hrs
        have hp₂ : (e rs).2 ∈ F₂ := Fintype.mem_piFinset.mpr fun j => by
          simpa [box, j.2, e] using Fintype.mem_piFinset.mp hrs j.1
        have hp₁_eq : (e rs).1 = p₁ := funext fun j => by
          simpa [box, j.2, e] using Fintype.mem_piFinset.mp hrs j.1
        exact ⟨(e rs).2, hp₂, by dsimp only; rw [← hp₁_eq, e.symm_apply_apply]⟩
      · intro _ _; rfl
    have heqL : ∑ p₂ ∈ F₂, envTensorOut P R (fun j =>
          if h : mask' j = true then
            (survStepKraus des P.pattern a ℓ mask' j r (p₁ ⟨j, h⟩))ᴴ *
              (if p₁ ⟨j, h⟩ = .survive then
                listFieldOp ℓ (if ⟨j, h⟩ ∈ A then Matrix.vecMulVec z (star z)
                  else 1 - Matrix.vecMulVec z (star z))
               else 1) *
              survStepKraus des P.pattern a ℓ mask' j r (p₁ ⟨j, h⟩)
          else
            (survStepKraus des P.pattern a ℓ m j r (p₂ ⟨j, h⟩))ᴴ *
              survStepKraus des P.pattern a ℓ m j r (p₂ ⟨j, h⟩)) =
        ∑ p₂ ∈ F₂, envTensorOut P R (fun j => step j (e.symm (p₁, p₂) j)) := by
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      congr 1; funext j
      by_cases hj : mask' j = true <;> simp [step, hj, e]
    rw [heqL, hbij, envTensorOut_sum_piFinset]
    congr 1; funext j
    by_cases hj : mask' j = true
    · simp [box, step, hj]
    · simp only [box, step, hj]
      exact survStepKraus_fiber_complete des P.pattern a ℓ m j r
  have hRHS_eq : ∀ rs' : Fin P.L → SurvRec des,
      ((survSlots rs').filter (fun j => mask' j = true)).image (listAddr ℓ) = survAddrs ℓ rs' ∨
        survOut P R des a ℓ mask' rs' = 0 := by
    intro rs'
    by_cases hun : ∃ j ∈ survSlots rs', mask' j = false
    · exact Or.inr (survOut_eq_zero_of_unmasked P R hun)
    · left; push Not at hun
      rw [survAddrs]; congr 1
      ext j; simp only [Finset.mem_filter]
      exact ⟨fun h => h.1, fun hj => ⟨hj, by cases hm : mask' j; exact absurd hm (hun j hj); rfl⟩⟩
  have hquad : ∀ (m : Fin P.L → Bool) (rs : Fin P.L → SurvRec des) (S : Finset (TC.Addr P.L)),
      (star (survOut P R des a ℓ m rs *ᵥ w) ⬝ᵥ
        (regCountProj ℛ S z K *ᵥ (survOut P R des a ℓ m rs *ᵥ w))).re =
      (star w ⬝ᵥ (((survOut P R des a ℓ m rs)ᴴ * regCountProj ℛ S z K *
        survOut P R des a ℓ m rs) *ᵥ w)).re := by
    intro m rs S
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
  simp_rw [hquad]
  have hR_swap : ∑ rs' ∈ Finset.univ.filter (fun rs' : Fin P.L → SurvRec des => (fun j => (rs' j).sample) = r),
        (star w ⬝ᵥ (((survOut P R des a ℓ mask' rs')ᴴ * regCountProj ℛ (survAddrs ℓ rs') z K *
          survOut P R des a ℓ mask' rs') *ᵥ w)).re =
      ∑ rs' ∈ Finset.univ.filter (fun rs' : Fin P.L → SurvRec des => (fun j => (rs' j).sample) = r),
        (star w ⬝ᵥ (((survOut P R des a ℓ mask' rs')ᴴ *
          regCountProj ℛ (((survSlots rs').filter (fun j => mask' j = true)).image (listAddr ℓ)) z K *
          survOut P R des a ℓ mask' rs') *ᵥ w)).re := by
    refine Finset.sum_congr rfl fun rs' _ => ?_
    rcases hRHS_eq rs' with heq | h0
    · rw [heq]
    · simp [h0]
  rw [hR_swap, ← Complex.re_sum, ← Complex.re_sum, ← dotProduct_sum, ← dotProduct_sum,
    ← Matrix.sum_mulVec, ← Matrix.sum_mulVec, hcollapse mask hsub, hcollapse mask' (fun _ h => h)]

/-- **Undoing the survivor filter `C_i / 2`** (`[H13]` (5)): for any fixed sample `r`, center `Y`
disjoint from all slots in `mask`, and any vector `w` on `LC.OmegaOut`, summing the survivor Bell
tests over `{rs | rs.sample = r}` equals one quarter of the sum over unsampled masked slots `i` of
the `C_i`-weighted Bell test on `ordSideOp P R k i *ᵥ w`. -/
theorem undo_survFilter_bellSum
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (ℓ : SampleList) (mask : Fin P.L → Bool)
    {Y : TC.Addr P.L} (hY : ∀ j, mask j = true → Y ≠ .slotIn j ∧ Y ≠ .slotOut j)
    (r : SampleSeq P.L des) (w : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
        ∑ a' ∈ survAddrs ℓ rs,
          (star (survOut P R des a ℓ mask rs *ᵥ w) ⬝ᵥ
            (ℛ.bellAt Y a' *ᵥ (survOut P R des a ℓ mask rs *ᵥ w))).re =
      4⁻¹ * ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
        (star (ordSideOp P R k i *ᵥ w) ⬝ᵥ
          ((ℛ.op1 (listAddr ℓ i) (effWeight des P.pattern a ℓ i r) *
              ℛ.bellAt Y (listAddr ℓ i) *
              ℛ.op1 (listAddr ℓ i) (effWeight des P.pattern a ℓ i r)) *ᵥ
            (ordSideOp P R k i *ᵥ w))).re := by
  intro ℛ
  let fib (j : Fin P.L) : Finset (SurvRec des) :=
    Finset.univ.filter fun x : SurvRec des => x.sample = r j
  have hfilt : Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r) =
      Fintype.piFinset fib := by
    ext rs; simp [fib, Fintype.mem_piFinset, funext_iff]
  rw [hfilt]
  have hrew : ∀ rs, ∑ a' ∈ survAddrs ℓ rs,
        (star (survOut P R des a ℓ mask rs *ᵥ w) ⬝ᵥ
          (ℛ.bellAt Y a' *ᵥ (survOut P R des a ℓ mask rs *ᵥ w))).re =
      ∑ i : Fin P.L, if rs i = .survive then
        (star (survOut P R des a ℓ mask rs *ᵥ w) ⬝ᵥ
          (ℛ.bellAt Y (listAddr ℓ i) *ᵥ (survOut P R des a ℓ mask rs *ᵥ w))).re else 0 := by
    intro rs
    rw [survAddrs, Finset.sum_image (fun _ _ _ _ h => listAddr_injective ℓ h), survSlots,
      Finset.sum_filter]
  simp_rw [hrew]
  rw [Finset.sum_comm, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.filter fun i : Fin P.L => mask i = true ∧ r i = none))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hmi, hri⟩ := (Finset.mem_filter.mp hi).2
    have hiY : Y ≠ listAddr ℓ i := by
      have ⟨hIn, hOut⟩ := hY i hmi
      cases ℓ <;> simp [listAddr, hIn, hOut]
    let K_i : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
      survStepKraus des P.pattern a ℓ mask i r .survive
    let box (j : Fin P.L) : Finset (SurvRec des) := if j = i then {.survive} else fib j
    have hsplit_rs : ∀ rs ∈ Fintype.piFinset box,
        (survOut P R des a ℓ mask rs)ᴴ * ℛ.bellAt Y (listAddr ℓ i) *
          survOut P R des a ℓ mask rs =
        (envRegOp (X := Out × P.Junk) (R := R) i K_i)ᴴ * ℛ.bellAt Y (listAddr ℓ i) *
          envRegOp (X := Out × P.Junk) (R := R) i K_i *
          envTensorOut P R (fun j =>
            if j = i then 1 else
              (survStepKraus des P.pattern a ℓ mask j r (rs j))ᴴ *
                survStepKraus des P.pattern a ℓ mask j r (rs j)) := by
      intro rs hrs
      have hsam : (fun j => (rs j).sample) = r := funext fun j => by
        by_cases hji : j = i
        · subst hji
          have : rs j = .survive := by simpa [box] using Fintype.mem_piFinset.mp hrs j
          rw [this, hri]; rfl
        · simpa [box, hji, fib] using Fintype.mem_piFinset.mp hrs j
      have hrsi : rs i = .survive := by simpa [box] using Fintype.mem_piFinset.mp hrs i
      let rest (j : Fin P.L) : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
        if j = i then 1 else survStepKraus des P.pattern a ℓ mask j r (rs j)
      have hfac : survOut P R des a ℓ mask rs =
          envRegOp (X := Out × P.Junk) (R := R) i K_i * envTensorOut P R rest := by
        rw [survOut, hsam, envRegOp_mul_envTensorOut]
        congr 1; funext j
        by_cases hji : j = i
        · subst hji; simp [K_i, rest, hrsi]
        · rw [Function.update_of_ne hji]; dsimp only [rest]; rw [if_neg hji]
      have hcommR : Commute (envTensorOut P R rest) (ℛ.bellAt Y (listAddr ℓ i)) :=
        envTensorOut_commute_of_factors P R rest _ fun j => by
          by_cases hji : j = i
          · subst hji; simp only [rest, ↓reduceIte, Matrix.conjTranspose_one, envRegOp_one]
            exact Commute.one_left _
          · simp only [rest, hji, ↓reduceIte]
            exact envRegOp_commute_survStep P R oL rL hoL hrL des a ℓ mask hY r hji (rs j) hiY
      have hcommK : Commute (envTensorOut P R rest) (envRegOp (X := Out × P.Junk) (R := R) i K_i) :=
        envTensorOut_commute_of_factors P R rest _ fun j => by
          by_cases hji : j = i
          · subst hji; simp only [rest, ↓reduceIte, Matrix.conjTranspose_one, envRegOp_one]
            exact Commute.one_left _
          · simp only [rest, hji, ↓reduceIte]; exact envRegOp_commute hji _ _
      have hcommKh : Commute (envTensorOut P R rest)
          (envRegOp (X := Out × P.Junk) (R := R) i K_i)ᴴ :=
        envTensorOut_commute_of_factors P R rest _ fun j => by
          rw [envRegOp_conjTranspose]
          by_cases hji : j = i
          · subst hji; simp only [rest, ↓reduceIte, Matrix.conjTranspose_one, envRegOp_one]
            exact Commute.one_left _
          · simp only [rest, hji, ↓reduceIte]; exact envRegOp_commute hji _ _
      have hcommAll : Commute (envTensorOut P R rest)
          ((envRegOp (X := Out × P.Junk) (R := R) i K_i)ᴴ * ℛ.bellAt Y (listAddr ℓ i) *
            envRegOp (X := Out × P.Junk) (R := R) i K_i) :=
        (hcommKh.mul_right hcommR).mul_right hcommK
      have hcommAllH : Commute (envTensorOut P R rest)ᴴ
          ((envRegOp (X := Out × P.Junk) (R := R) i K_i)ᴴ * ℛ.bellAt Y (listAddr ℓ i) *
            envRegOp (X := Out × P.Junk) (R := R) i K_i) := by
        rw [envTensorOut_conjTranspose]
        exact envTensorOut_commute_of_factors P R _ _ fun j => by
          by_cases hji : j = i
          · subst hji; simp only [rest, ↓reduceIte, Matrix.conjTranspose_one, envRegOp_one]
            exact Commute.one_left _
          · simp only [rest, hji, ↓reduceIte]
            have hc1 : Commute (envRegOp (X := Out × P.Junk) (R := R) j
                (survStepKraus des P.pattern a ℓ mask j r (rs j))ᴴ)
                (ℛ.bellAt Y (listAddr ℓ i)) := by
              have h := (envRegOp_commute_survStep P R oL rL hoL hrL des a ℓ mask hY r hji (rs j) hiY).symm
              have h2 := congrArg Matrix.conjTranspose h.eq
              simp only [Matrix.conjTranspose_mul, envRegOp_conjTranspose] at h2
              rw [(ℛ.bellAt_isHermitian hiY).eq] at h2
              exact h2
            have hc2 : Commute (envRegOp (X := Out × P.Junk) (R := R) j
                (survStepKraus des P.pattern a ℓ mask j r (rs j))ᴴ)
                (envRegOp (X := Out × P.Junk) (R := R) i K_i) := envRegOp_commute hji _ _
            have hc3 : Commute (envRegOp (X := Out × P.Junk) (R := R) j
                (survStepKraus des P.pattern a ℓ mask j r (rs j))ᴴ)
                (envRegOp (X := Out × P.Junk) (R := R) i K_i)ᴴ := by
              rw [envRegOp_conjTranspose]; exact envRegOp_commute hji _ _
            exact (hc3.mul_right hc1).mul_right hc2
      have hrest_sq : (envTensorOut P R rest)ᴴ * envTensorOut P R rest =
          envTensorOut P R (fun j =>
            if j = i then 1 else
              (survStepKraus des P.pattern a ℓ mask j r (rs j))ᴴ *
                survStepKraus des P.pattern a ℓ mask j r (rs j)) := by
        rw [envTensorOut_conjTranspose, ← envTensorOut_mul]
        congr 1; funext j; by_cases hji : j = i <;> simp [rest, hji]
      calc (survOut P R des a ℓ mask rs)ᴴ * ℛ.bellAt Y (listAddr ℓ i) * survOut P R des a ℓ mask rs
          = (envTensorOut P R rest)ᴴ *
              ((envRegOp (X := Out × P.Junk) (R := R) i K_i)ᴴ * ℛ.bellAt Y (listAddr ℓ i) *
                envRegOp (X := Out × P.Junk) (R := R) i K_i) * envTensorOut P R rest := by
              rw [hfac, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = (envRegOp (X := Out × P.Junk) (R := R) i K_i)ᴴ * ℛ.bellAt Y (listAddr ℓ i) *
              envRegOp (X := Out × P.Junk) (R := R) i K_i *
              ((envTensorOut P R rest)ᴴ * envTensorOut P R rest) := by
              rw [hcommAllH.eq]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hrest_sq]
    have hfilt_eq : (Fintype.piFinset fib).filter (fun rs => rs i = .survive) =
        Fintype.piFinset box := by
      ext rs; simp only [Finset.mem_filter, Fintype.mem_piFinset, box]
      constructor
      · rintro ⟨hall, hsi⟩ j; split_ifs with hji
        · subst hji; exact Finset.mem_singleton.mpr hsi
        · exact hall j
      · intro hall; refine ⟨fun j => ?_, by simpa using hall i⟩
        by_cases hji : j = i
        · subst hji; have hsi : rs j = .survive := by simpa using hall j
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsi, hri]; rfl⟩
        · simpa [hji] using hall j
    have hquad_i : ∀ rs,
        (star (survOut P R des a ℓ mask rs *ᵥ w) ⬝ᵥ
          (ℛ.bellAt Y (listAddr ℓ i) *ᵥ (survOut P R des a ℓ mask rs *ᵥ w))).re =
        (star w ⬝ᵥ (((survOut P R des a ℓ mask rs)ᴴ * ℛ.bellAt Y (listAddr ℓ i) *
          survOut P R des a ℓ mask rs) *ᵥ w)).re := fun rs => by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
    rw [← Finset.sum_filter, hfilt_eq]
    simp_rw [hquad_i]
    rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec,
      Finset.sum_congr rfl hsplit_rs, ← Matrix.mul_sum]
    have hsum1 : ∑ rs ∈ Fintype.piFinset box,
        envTensorOut P R (fun j =>
          if j = i then 1 else
            (survStepKraus des P.pattern a ℓ mask j r (rs j))ᴴ *
              survStepKraus des P.pattern a ℓ mask j r (rs j)) = 1 := by
      rw [envTensorOut_sum_piFinset P R box (fun j x =>
        if j = i then (1 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) else
          (survStepKraus des P.pattern a ℓ mask j r x)ᴴ *
            survStepKraus des P.pattern a ℓ mask j r x)]
      have hcomp : (fun j => ∑ x ∈ box j,
          (if j = i then (1 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) else
            (survStepKraus des P.pattern a ℓ mask j r x)ᴴ *
              survStepKraus des P.pattern a ℓ mask j r x)) = fun _ => 1 := funext fun j => by
        by_cases hji : j = i
        · simp [box, hji]
        · simp only [box, hji, ↓reduceIte]
          exact survStepKraus_fiber_complete des P.pattern a ℓ mask j r
      rw [hcomp, envTensorOut_one]
    rw [hsum1, Matrix.mul_one]
    have hKi_eq : envRegOp (X := Out × P.Junk) (R := R) i K_i =
        (2⁻¹ : ℂ) • (ℛ.op1 (listAddr ℓ i) (effWeight des P.pattern a ℓ i r) *
          ordSideOp P R k i) := by
      have hlift_smul : liftList ℓ ((2⁻¹ : ℂ) • effWeight des P.pattern a ℓ i r) =
          (2⁻¹ : ℂ) • liftList ℓ (effWeight des P.pattern a ℓ i r) := by
        cases ℓ <;> simp [liftList, Matrix.smul_kronecker, Matrix.kronecker_smul]
      change envRegOp i (survStepKraus des P.pattern a ℓ mask i r .survive) = _
      simp only [survStepKraus, hmi, ↓reduceIte, hlift_smul, ordPairOp_smul, envRegOp_smul]
      rw [envRegOp_ordPairOp_liftList_eq P R oL rL hoL hrL (P.pattern i) ℓ i]
      rfl
    have hWh : (ℛ.op1 (listAddr ℓ i) (effWeight des P.pattern a ℓ i r))ᴴ =
        ℛ.op1 (listAddr ℓ i) (effWeight des P.pattern a ℓ i r) :=
      (ℛ.op1_isHermitian (listAddr ℓ i) (effWeight_isHermitian (P := P) des P.pattern a ℓ i r)).eq
    have hOh : (ordSideOp P R k i)ᴴ = ordSideOp P R k i := (ordSideOp_isHermitian P R k i).eq
    have hKiH_eq : (envRegOp (X := Out × P.Junk) (R := R) i K_i)ᴴ =
        (2⁻¹ : ℂ) • (ordSideOp P R k i *
          ℛ.op1 (listAddr ℓ i) (effWeight des P.pattern a ℓ i r)) := by
      rw [hKi_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hWh, hOh]
      congr 1; norm_num
    rw [hKiH_eq, hKi_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      show (2⁻¹ : ℂ) * (2⁻¹ : ℂ) = ((4⁻¹ : ℝ) : ℂ) by norm_num,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    congr 1
    have hmat : ordSideOp P R k i * ℛ.op1 (listAddr ℓ i) (effWeight des P.pattern a ℓ i r) *
        ℛ.bellAt Y (listAddr ℓ i) *
        (ℛ.op1 (listAddr ℓ i) (effWeight des P.pattern a ℓ i r) * ordSideOp P R k i) =
        ordSideOp P R k i *
          (ℛ.op1 (listAddr ℓ i) (effWeight des P.pattern a ℓ i r) * ℛ.bellAt Y (listAddr ℓ i) *
            ℛ.op1 (listAddr ℓ i) (effWeight des P.pattern a ℓ i r)) *
          ordSideOp P R k i := by simp only [Matrix.mul_assoc]
    rw [hmat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← hOh, ← Matrix.star_mulVec, hOh]
  · intro i _ hi
    refine Finset.sum_eq_zero fun rs hrs => ?_
    split_ifs with hsi
    · have hsam : r i = none := by
        have := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hrs i)).2
        rw [hsi] at this; exact this.symm
      have hm : mask i = false := by
        cases hmi : mask i
        · rfl
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmi, hsam⟩) hi
      rw [survOut_eq_zero_of_unmasked P R ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩, hm⟩]
      simp
    · rfl

end Bridge

private theorem ci_le_three_high {k L : ℕ} {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160) (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (i : Fin L) (r : SampleSeq L des) :
    ci des pat HP.a i r ≤ 3 := by
  refine c_le des pat HP.a HP.a_pos.le cs.lam_pos.le (by linarith) ?_ i r
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hL' : (L : ℝ) ≤ 2 * (HP.b * 4 ^ k) := by
    calc (L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
      _ = 2 * (HP.b * 4 ^ k) := by rw [HP.hm]
  have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  refine (mul_le_mul_of_nonneg_left hL' HP.a_pos.le).trans_eq ?_
  rw [TC.HighParams.a, TC.HighParams.T₀, h4]
  field_simp [HP.b_pos.ne', h2.ne']

/-! ### Circuit Bell-sum and `J_i` bounds (`eq:counts`, `[H13]`) -/

section CircuitCounts

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
  (hoL : oL.Lawful) (hrL : rL.Lawful)
  (des : Design (TC.Dat k))
  (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
  (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)

include hA hB hψ

open Classical in
private theorem counts_bell_submask {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    (ℓ : SampleList) (mask mask' : Fin P.L → Bool)
    (hsub : ∀ i, mask' i = true → mask i = true)
    (hmask : ∀ i, mask i = true → inList P.pattern ℓ i = true)
    (transp : Bool) (htransp : ∀ i, mask' i = true → decide (ℓ = .v ∧ P.pattern i = true) = transp)
    {Y : TC.Addr P.L} (hY : ∀ i, mask' i = true → Y ≠ listAddr ℓ i)
    (B : SampleSeq P.L des → CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)))
    (hB_norm : ∀ r, ‖B r‖ ≤ 1)
    (hB_comm : ∀ r j, mask j = true → ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute (B r) (envRegOp (X := Out × P.Junk) (R := R) j M)) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let vSurv (rs : Fin P.L → SurvRec des) :=
      B (fun j => (rs j).sample) *ᵥ
        devFinal P (survDevice des P.pattern HP.a ℓ mask) VA VB ψ rs
    ∑ rs, ∑ a ∈ ((survSlots rs).filter (fun i => mask' i = true)).image (listAddr ℓ),
        (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re ≤
      (4 / cs.lam + 2100) * HP.b * (∑ rs, ∑ ω, ‖vSurv rs ω‖ ^ 2) +
        42 * Real.exp (-HP.b) := by
  intro ℛ vSurv
  have hmask' : ∀ i, mask' i = true → inList P.pattern ℓ i = true :=
    fun i hi => hmask i (hsub i hi)
  let S (rs : Fin P.L → SurvRec des) : Finset (TC.Addr P.L) :=
    ((survSlots rs).filter (fun i => mask' i = true)).image (listAddr ℓ)
  let G : Finset (Fin P.L → SurvRec des) :=
    Finset.univ.filter fun rs => (fun j => (rs j).sample) ∈ Good des P.pattern HP.T₀ 40
  let G_samp : Finset (SampleSeq P.L des) :=
    Finset.univ.filter fun r => r ∈ Good des P.pattern HP.T₀ 40
  have hYS : ∀ rs, Y ∉ S rs := by
    intro rs hmem
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hmem
    exact hY i (Finset.mem_filter.mp hi).2 he.symm
  have hmMax : ∀ rs, (S rs).card ≤ 2 * HP.m := fun rs => by
    calc (S rs).card
        ≤ ((survSlots rs).filter (fun i => mask' i = true)).card := Finset.card_image_le
      _ ≤ P.L := (Finset.card_filter_le _ _).trans
            ((Finset.card_le_univ _).trans_eq (Fintype.card_fin P.L))
      _ ≤ 2 * HP.m := hL
  have hB_comm_op1 : ∀ r j, mask j = true → ∀ M : CMatrix (TC.Dat k),
      Commute (B r) (ℛ.op1 (listAddr ℓ j) M) := fun r j hj M => by
    rw [op1_listAddr_eq_envRegOp P R oL rL hoL hrL ℓ j M]
    exact hB_comm r j hj _
  have hsupp : ∀ rs ∈ G, regPresProj ℛ (S rs) *ᵥ vSurv rs = vSurv rs := by
    intro rs _
    have hcommP : Commute (regPresProj ℛ (S rs)) (B (fun j => (rs j).sample)) := by
      rw [regPresProj]
      refine (Finset.noncommProd_commute _ _ _ _ fun a ha => ?_).symm
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      exact hB_comm_op1 _ j (hsub j (Finset.mem_filter.mp hj).2) 1
    have hSsub : S rs ⊆ survAddrs ℓ rs :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    have hPresAbs : regPresProj ℛ (S rs) * regPresProj ℛ (survAddrs ℓ rs) =
        regPresProj ℛ (survAddrs ℓ rs) := by
      have hsub_ind : ∀ T₁ T₂ : Finset (TC.Addr P.L), T₁ ⊆ T₂ →
          regPresProj ℛ T₁ * regPresProj ℛ T₂ = regPresProj ℛ T₂ := by
        intro T₁ T₂ hT
        induction T₁ using Finset.induction_on with
        | empty => simp [regPresProj]
        | @insert a T₁' ha ih =>
          rw [regPresProj, Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Matrix.mul_assoc]
          change ℛ.op1 a 1 * (regPresProj ℛ T₁' * regPresProj ℛ T₂) = regPresProj ℛ T₂
          rw [ih (Finset.insert_subset_iff.mp hT).2]
          have ha2 : a ∈ T₂ := (Finset.insert_subset_iff.mp hT).1
          have hT2 : T₂ = insert a (T₂.erase a) := (Finset.insert_erase ha2).symm
          rw [hT2, regPresProj, Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase a T₂),
            ← Matrix.mul_assoc, ← ℛ.op1_mul, Matrix.one_mul]
      exact hsub_ind _ _ hSsub
    dsimp only [vSurv]
    rw [devFinal_surv_eq, Matrix.mulVec_mulVec, hcommP.eq, ← Matrix.mulVec_mulVec]
    congr 1
    rw [← regPresProj_mulVec_survOut P R oL rL hoL hrL des HP.a ℓ mask rs,
      Matrix.mulVec_mulVec, hPresAbs, regPresProj_mulVec_survOut]
  let n : ℝ := (2 : ℝ) ^ k
  have hn : 1 ≤ n := one_le_pow₀ (by norm_num)
  have hnb : n ≤ HP.b := HP.n_le_b
  have hb1 : 1 ≤ HP.b := HP.one_le_b
  have hlam0 : 0 < cs.lam := cs.lam_pos
  have hKlam : (40 : ℝ) * cs.lam ≤ 1 / 4 := by linarith
  have hlam4 : cs.lam ≤ 1 / 4 := by linarith
  let x₀ : ℝ := (1 / 2 : ℝ) * (2 / cs.lam + 1020) * HP.T₀
  have hx0_nn : 0 ≤ x₀ := by have := HP.T₀_pos; dsimp only [x₀]; positivity
  let K₀ : ℕ := ⌊x₀⌋₊
  let u : ℝ := n + K₀
  have hu : 0 ≤ u := by positivity
  let α : ℝ := Real.exp (-(2 * HP.b))
  have hα : 0 < α := Real.exp_pos _
  let ε_dir : ℝ := 3 * Real.exp (-(10 * HP.b))
  let ε_bad : ℝ := 10 * Real.exp (-(5 / 2 : ℝ) * HP.b)
  have hdir : ∀ z ∈ sphereNet (TC.Dat k),
      ∑ rs ∈ G,
        ∑ K ∈ (Finset.range ((S rs).card + 1)).filter (fun K => K₀ < K),
          (star (vSurv rs) ⬝ᵥ (regCountProj ℛ (S rs) (WithLp.ofLp z) K *ᵥ vSurv rs)).re ≤ ε_dir := by
    intro z hz
    let z₀ : TC.Dat k → ℂ := WithLp.ofLp z
    have hz₀ : star z₀ ⬝ᵥ z₀ = 1 :=
      LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz)
    let z_in : TC.Dat k → ℂ := if transp then star z₀ else z₀
    have hz_in : star z_in ⬝ᵥ z_in = 1 := by
      dsimp only [z_in]; split_ifs
      · rwa [star_star, dotProduct_comm]
      · exact hz₀
    let Z : CMatrix (TC.Dat k) := Matrix.vecMulVec z_in (star z_in)
    have hZ : Z.PosSemidef := Matrix.posSemidef_vecMulVec_self_star z_in
    have hZtr : Z.trace.re ≤ 1 := by
      rw [show Z = Matrix.vecMulVec z_in (star z_in) from rfl,
        Matrix.trace_vecMulVec, dotProduct_comm, hz_in, Complex.one_re]
    have hdropB : ∀ rs K,
        (star (vSurv rs) ⬝ᵥ (regCountProj ℛ (S rs) z₀ K *ᵥ vSurv rs)).re ≤
        (star (survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ (fun j => (rs j).sample)) ⬝ᵥ
          (regCountProj ℛ (S rs) z₀ K *ᵥ
            (survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ (fun j => (rs j).sample)))).re := by
      intro rs K
      let v := survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ (fun j => (rs j).sample)
      let Q := regCountProj ℛ (S rs) z₀ K
      let Br := B (fun j => (rs j).sample)
      have hcommQ : Commute Q Br :=
        Commute.sum_left _ _ _ fun A _ => by
          rw [regDirWord]
          refine (Finset.noncommProd_commute _ _ _ _ fun a ha => ?_).symm
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
          exact hB_comm_op1 _ j (hsub j (Finset.mem_filter.mp hj).2) _
      have hQh : Qᴴ = Q := (regCountProj_isHermitian ℛ (S rs) z₀ K).eq
      have hQsq : Q * Q = Q := by simpa using regCountProj_mul_regCountProj ℛ (S rs) hz₀ K K
      have hnormQ : ∀ u' : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ,
          (star u' ⬝ᵥ (Q *ᵥ u')).re = ∑ ω, ‖(Q *ᵥ u') ω‖ ^ 2 := fun u' => by
        have h1 : star u' ⬝ᵥ (Q *ᵥ u') = star (Q *ᵥ u') ⬝ᵥ (Q *ᵥ u') := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQh, hQsq]
        rw [h1, re_star_dotProduct_self_eq]
      have hvs : vSurv rs = Br *ᵥ v := by dsimp only [vSurv, v, Br]; rw [devFinal_surv_eq]
      rw [hvs, hnormQ, hnormQ, Matrix.mulVec_mulVec, hcommQ.eq, ← Matrix.mulVec_mulVec]
      have hbd := TC.sum_norm_sq_mulVec_le Br (Q *ᵥ v)
      have hBsq : ‖Br‖ ^ 2 ≤ 1 := by
        have := hB_norm (fun j => (rs j).sample); nlinarith [norm_nonneg Br]
      exact hbd.trans (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hBsq)
    have hK_ext : ∀ rs,
        ∑ K ∈ (Finset.range ((S rs).card + 1)).filter (fun K => K₀ < K),
          (star (survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ (fun j => (rs j).sample)) ⬝ᵥ
            (regCountProj ℛ (S rs) z₀ K *ᵥ
              (survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ (fun j => (rs j).sample)))).re =
        ∑ K ∈ (Finset.range (P.L + 1)).filter (fun K => K₀ < K),
          (star (survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ (fun j => (rs j).sample)) ⬝ᵥ
            (regCountProj ℛ (S rs) z₀ K *ᵥ
              (survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ (fun j => (rs j).sample)))).re := by
      intro rs
      have hle : (S rs).card ≤ P.L :=
        Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
          ((Finset.card_le_univ _).trans_eq (Fintype.card_fin P.L)))
      refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ hle)))
        fun K hK hnot => ?_
      have hgt : (S rs).card < K := by
        have h1 := (Finset.mem_filter.mp hK).2
        by_contra hle'
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle')), h1⟩)
      have hpc : (S rs).powersetCard K = ∅ := Finset.powersetCard_eq_empty.mpr hgt
      simp [regCountProj, hpc]
    let dev := dirTestDevice des P.pattern HP.a ℓ mask' hZ hZtr
    let Qlaw := devLaw P dev VA VB hA hB ψ hψ
    let E : Finset (Fin P.L → DirTestRec des) :=
      Finset.univ.filter fun rd =>
        (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40 ∧ K₀ < hitCount rd
    have hsum_eq :
        ∑ r ∈ G_samp,
          ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
            ∑ K ∈ (Finset.range (P.L + 1)).filter (fun K => K₀ < K),
              (star (survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
                (regCountProj ℛ (S rs) z₀ K *ᵥ
                  (survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ r))).re =
        ∑ rd ∈ E, devMass P dev VA VB ψ rd := by
      have hinner : ∀ r ∈ G_samp,
          ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
            ∑ K ∈ (Finset.range (P.L + 1)).filter (fun K => K₀ < K),
              (star (survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
                (regCountProj ℛ (S rs) z₀ K *ᵥ
                  (survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ r))).re =
          ∑ rd ∈ E.filter (fun rd => (fun j => (rd j).sample) = r), devMass P dev VA VB ψ rd := by
        intro r hr
        rw [Finset.sum_comm]
        have hstep1 : ∑ K ∈ (Finset.range (P.L + 1)).filter (fun K => K₀ < K),
              ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
                (star (survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
                  (regCountProj ℛ (S rs) z₀ K *ᵥ
                    (survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ r))).re =
            ∑ K ∈ (Finset.range (P.L + 1)).filter (fun K => K₀ < K),
              ∑ rs' ∈ Finset.univ.filter (fun rs' : Fin P.L → SurvRec des => (fun j => (rs' j).sample) = r),
                (star (survOut P R des HP.a ℓ mask' rs' *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
                  (regCountProj ℛ (survAddrs ℓ rs') z₀ K *ᵥ
                    (survOut P R des HP.a ℓ mask' rs' *ᵥ recFinal P des VA VB ψ r))).re :=
          Finset.sum_congr rfl fun K _ =>
            sum_regCountProj_survOut_submask P R oL rL hoL hrL des HP.a ℓ mask mask' hsub r _ z₀ K
        rw [hstep1, Finset.sum_comm]
        have hstep2 : ∀ rs' ∈ Finset.univ.filter (fun rs' : Fin P.L → SurvRec des => (fun j => (rs' j).sample) = r),
            ∑ K ∈ (Finset.range (P.L + 1)).filter (fun K => K₀ < K),
              (star (survOut P R des HP.a ℓ mask' rs' *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
                (regCountProj ℛ (survAddrs ℓ rs') z₀ K *ᵥ
                  (survOut P R des HP.a ℓ mask' rs' *ᵥ recFinal P des VA VB ψ r))).re =
            ∑ rd ∈ E.filter (fun rd => (fun j => (rd j).toSurv) = rs'), devMass P dev VA VB ψ rd := by
          intro rs' hrs'
          have hsam : (fun j => (rs' j).sample) = r := (Finset.mem_filter.mp hrs').2
          have hrw : ∀ K, (star (survOut P R des HP.a ℓ mask' rs' *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
                (regCountProj ℛ (survAddrs ℓ rs') z₀ K *ᵥ
                  (survOut P R des HP.a ℓ mask' rs' *ᵥ recFinal P des VA VB ψ r))).re =
              ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → DirTestRec des =>
                  (fun j => (rd j).toSurv) = rs' ∧ hitCount rd = K),
                ∑ ω, ‖(dirTestOut P R des ℓ Z rd *ᵥ
                  (survOut P R des HP.a ℓ mask' rs' *ᵥ recFinal P des VA VB ψ r)) ω‖ ^ 2 :=
            fun K => regCountProj_survOut_eq_sum_dirTestOut P R oL rL hoL hrL des HP.a ℓ mask'
              transp htransp hz₀ rs' (recFinal P des VA VB ψ r) K
          rw [Finset.sum_congr rfl fun K _ => hrw K, ← Finset.sum_biUnion]
          · refine Finset.sum_congr ?_ fun rd hrd => ?_
            · ext rd
              simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
                true_and, E]
              constructor
              · rintro ⟨K, ⟨_, hK0⟩, hto, hhc⟩
                have hs : (fun j => (rd j).sample) = r := by
                  funext j; change (rd j).toSurv.sample = r j
                  rw [congrFun hto j, congrFun hsam j]
                exact ⟨⟨hs.symm ▸ (Finset.mem_filter.mp hr).2, hhc.symm ▸ hK0⟩, hto⟩
              · rintro ⟨⟨_, hK0⟩, hto⟩
                have hle : hitCount rd ≤ P.L :=
                  (Finset.card_le_univ _).trans_eq (Fintype.card_fin P.L)
                exact ⟨hitCount rd, ⟨Nat.lt_succ_of_le hle, hK0⟩, hto, rfl⟩
            · have hto := (Finset.mem_filter.mp hrd).2
              dsimp only [devMass, dev]
              rw [devFinal_dirTest_eq, hto, devFinal_surv_eq, hsam]
          · intro K₁ _ K₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro rd h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
        rw [Finset.sum_congr rfl hstep2, ← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext rd
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, E]
          constructor
          · rintro ⟨rs', hrs', hE, hto⟩
            refine ⟨hE, ?_⟩
            funext j; change (rd j).toSurv.sample = r j
            rw [congrFun hto j, congrFun hrs' j]
          · rintro ⟨hE, hsr⟩
            exact ⟨fun j => (rd j).toSurv, hsr, hE, rfl⟩
        · intro rs₁ _ rs₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro rd h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext rd
        simp only [Finset.mem_biUnion, Finset.mem_filter, G_samp, E]
        exact ⟨fun ⟨_, _, hE, _⟩ => hE, fun hE => ⟨_, ⟨Finset.mem_univ _, hE.2.1⟩, hE, rfl⟩⟩
      · intro r₁ _ r₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro rd h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsplitG :
        ∑ rs ∈ G,
          ∑ K ∈ (Finset.range (P.L + 1)).filter (fun K => K₀ < K),
            (star (survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ (fun j => (rs j).sample)) ⬝ᵥ
              (regCountProj ℛ (S rs) z₀ K *ᵥ
                (survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ (fun j => (rs j).sample)))).re =
        ∑ r ∈ G_samp,
          ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
            ∑ K ∈ (Finset.range (P.L + 1)).filter (fun K => K₀ < K),
              (star (survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
                (regCountProj ℛ (S rs) z₀ K *ᵥ
                  (survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ r))).re := by
      have hbi : G = G_samp.biUnion (fun r =>
          Finset.univ.filter fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r) := by
        ext rs
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, G, G_samp]
        exact ⟨fun hg => ⟨_, hg, rfl⟩, fun ⟨_, hg, he⟩ => he.symm ▸ hg⟩
      rw [hbi, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun rs hrs => ?_
        rw [(Finset.mem_filter.mp hrs).2]
      · intro r₁ _ r₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro rs h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hE_eq : ENNReal.ofReal (∑ rd ∈ E, devMass P dev VA VB ψ rd) =
        Qlaw.law.toOuterMeasure (E : Set (Fin P.L → DirTestRec des)) := by
      rw [Qlaw.law.toOuterMeasure_apply_finset E]
      have hterm : ∀ rd : Fin P.L → DirTestRec des,
          Qlaw.law rd = ENNReal.ofReal (devMass P dev VA VB ψ rd) := fun rd => by
        rw [← devLaw_mass P dev VA VB hA hB ψ hψ rd, Records.ofReal_mass]
      simp_rw [hterm]
      rw [ENNReal.ofReal_sum_of_nonneg (fun rd _ => devMass_nonneg P dev VA VB ψ rd)]
    have hset : (E : Set (Fin P.L → DirTestRec des)) =
        {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40 ∧
          (1 / 2 : ℝ) * (2 / cs.lam + 1020) * HP.T₀ < (hitCount rd : ℝ)} := by
      ext rd
      simp only [Finset.mem_coe, E, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq, K₀, Nat.floor_lt hx0_nn, x₀]
    have htail := dir_count_le P des VA VB hA hB ψ hψ HP hL ℓ mask' hmask' hz_in
      (K := 40) (u := 1020) hlam4 hKlam (by norm_num)
    have hbound : ∑ rd ∈ E, devMass P dev VA VB ψ rd ≤ ε_dir := by
      have h1 : ENNReal.ofReal (∑ rd ∈ E, devMass P dev VA VB ψ rd) ≤
          ENNReal.ofReal (3 * Real.exp (-(1020 * HP.b / 102))) := by
        rw [hE_eq, hset]; exact htail
      have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
      simpa only [ε_dir, show (1020 : ℝ) * HP.b / 102 = 10 * HP.b by ring] using h2
    calc ∑ rs ∈ G, ∑ K ∈ (Finset.range ((S rs).card + 1)).filter (fun K => K₀ < K),
            (star (vSurv rs) ⬝ᵥ (regCountProj ℛ (S rs) z₀ K *ᵥ vSurv rs)).re
        ≤ ∑ rs ∈ G, ∑ K ∈ (Finset.range ((S rs).card + 1)).filter (fun K => K₀ < K),
            (star (survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ (fun j => (rs j).sample)) ⬝ᵥ
              (regCountProj ℛ (S rs) z₀ K *ᵥ
                (survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ (fun j => (rs j).sample)))).re :=
          Finset.sum_le_sum fun rs _ => Finset.sum_le_sum fun K _ => hdropB rs K
      _ = ∑ rs ∈ G, ∑ K ∈ (Finset.range (P.L + 1)).filter (fun K => K₀ < K),
            (star (survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ (fun j => (rs j).sample)) ⬝ᵥ
              (regCountProj ℛ (S rs) z₀ K *ᵥ
                (survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ (fun j => (rs j).sample)))).re :=
          Finset.sum_congr rfl fun rs _ => hK_ext rs
      _ = ∑ rd ∈ E, devMass P dev VA VB ψ rd := by rw [hsplitG, hsum_eq]
      _ ≤ ε_dir := hbound
  have hbad : ∑ rs ∈ Gᶜ, ∑ ω, ‖vSurv rs ω‖ ^ 2 ≤ ε_bad := by
    let Gc_samp : Finset (SampleSeq P.L des) := G_sampᶜ
    let rlaw := recordLaw P des VA VB hA hB ψ hψ
    have hsplit : ∑ rs ∈ Gᶜ, ∑ ω, ‖(devFinal P (survDevice des P.pattern HP.a ℓ mask) VA VB ψ rs) ω‖ ^ 2 =
        ∑ r ∈ Gc_samp, ∑ ω, ‖recFinal P des VA VB ψ r ω‖ ^ 2 := by
      have hbi : Gᶜ = Gc_samp.biUnion (fun r =>
          Finset.univ.filter fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r) := by
        ext rs
        simp only [Finset.mem_compl, G, Gc_samp, G_samp, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun hg => ⟨_, hg, rfl⟩, fun ⟨_, hg, he⟩ => he.symm ▸ hg⟩
      rw [hbi, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun r _ => ?_
        have hcongr : ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
              ∑ ω, ‖(devFinal P (survDevice des P.pattern HP.a ℓ mask) VA VB ψ rs) ω‖ ^ 2 =
            ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
              ∑ ω, ‖(survOut P R des HP.a ℓ mask rs *ᵥ recFinal P des VA VB ψ r) ω‖ ^ 2 :=
          Finset.sum_congr rfl fun rs hrs => by
            rw [devFinal_surv_eq, (Finset.mem_filter.mp hrs).2]
        rw [hcongr]
        exact sum_normSq_survOut_fiber P R des HP.a ℓ mask r _
      · intro r₁ _ r₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro rs h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hE_eq : ENNReal.ofReal (∑ r ∈ Gc_samp, ∑ ω, ‖recFinal P des VA VB ψ r ω‖ ^ 2) =
        rlaw.law.toOuterMeasure (Good des P.pattern HP.T₀ 40)ᶜ := by
      have hset : (Gc_samp : Set (SampleSeq P.L des)) = (Good des P.pattern HP.T₀ 40)ᶜ := by
        ext r; simp [Gc_samp, G_samp]
      rw [← hset, rlaw.law.toOuterMeasure_apply_finset Gc_samp]
      have hterm : ∀ r, rlaw.law r = ENNReal.ofReal (∑ ω, ‖recFinal P des VA VB ψ r ω‖ ^ 2) := fun r => by
        rw [← Records.ofReal_mass]; dsimp only [rlaw, recordLaw]; rw [devLaw_mass, devMass, recFinal]
      simp_rw [hterm]
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have htail := bad_mass_le_exp P des VA VB hA hB ψ hψ HP hL (K := 40) (by norm_num)
    have h1 : ENNReal.ofReal (∑ r ∈ Gc_samp, ∑ ω, ‖recFinal P des VA VB ψ r ω‖ ^ 2) ≤
        ENNReal.ofReal (10 * Real.exp (-(1 / 16 : ℝ) * 40 * HP.b)) := by
      rw [hE_eq]; exact htail
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    calc ∑ rs ∈ Gᶜ, ∑ ω, ‖vSurv rs ω‖ ^ 2
        ≤ ∑ rs ∈ Gᶜ, ∑ ω, ‖(devFinal P (survDevice des P.pattern HP.a ℓ mask) VA VB ψ rs) ω‖ ^ 2 := by
            refine Finset.sum_le_sum fun rs _ => ?_
            have hbd := TC.sum_norm_sq_mulVec_le (B (fun j => (rs j).sample))
              (devFinal P (survDevice des P.pattern HP.a ℓ mask) VA VB ψ rs)
            have hBsq : ‖B (fun j => (rs j).sample)‖ ^ 2 ≤ 1 := by
              have := hB_norm (fun j => (rs j).sample); nlinarith [norm_nonneg (B (fun j => (rs j).sample))]
            exact hbd.trans (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hBsq)
      _ = ∑ r ∈ Gc_samp, ∑ ω, ‖recFinal P des VA VB ψ r ω‖ ^ 2 := hsplit
      _ ≤ ε_bad := by simpa only [ε_bad, show -(1 / 16 : ℝ) * 40 * HP.b = -(5 / 2 : ℝ) * HP.b by ring] using h2
  have hmain := bellSum_of_count_tails ℛ Y S hYS hmMax vSurv G hsupp K₀ hu hα hdir hbad
  dsimp only at hmain
  have hK0_le : (K₀ : ℝ) ≤ x₀ := Nat.floor_le hx0_nn
  have hK0_gt : x₀ < (K₀ : ℝ) + 1 := Nat.lt_floor_add_one x₀
  have hcard : ((sphereNet (TC.Dat k)).card : ℝ) ≤ Real.exp (5 * HP.b) := by
    have h1 : ((sphereNet (TC.Dat k)).card : ℝ) ≤ Real.exp (5 * n) := by
      simpa [LC.card_bits, n] using card_sphereNet_le_exp (TC.Dat k)
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  have hm_le : (2 * HP.m : ℝ) ≤ 2 * HP.b ^ 3 := by
    have h4 : (4 : ℝ) ^ k = n ^ 2 := by
      dsimp only [n]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h1 : (4 : ℝ) ^ k ≤ HP.b ^ 2 := by rw [h4]; exact pow_le_pow_left₀ (by positivity) hnb 2
    rw [HP.hm]
    calc 2 * (HP.b * (4 : ℝ) ^ k) ≤ 2 * (HP.b * HP.b ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 HP.b_pos.le) (by norm_num)
      _ = 2 * HP.b ^ 3 := by ring
  have ht1 : 2 * (n + K₀ + u) / n ≤ (4 / cs.lam + 2044) * HP.b := by
    have hu_eq : n + K₀ + u = 2 * (n + K₀) := by dsimp only [u]; ring
    rw [hu_eq]
    have hx0_eq : x₀ = (1 / cs.lam + 510) * HP.b * n := by
      dsimp only [x₀, n]; rw [TC.HighParams.T₀]; field_simp [hlam0.ne']; ring
    have hnum : n + (K₀ : ℝ) ≤ (1 / cs.lam + 511) * HP.b * n := by
      have : n ≤ 1 * HP.b * n := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hb1 (show 0 ≤ n by positivity)
      linarith only [hK0_le, hx0_eq, this]
    have h2' : 2 * (2 * (n + (K₀ : ℝ))) / n ≤ 4 * (1 / cs.lam + 511) * HP.b := by
      rw [div_le_iff₀ (by positivity : 0 < n)]; linarith only [hnum]
    refine h2'.trans_eq ?_; ring
  have ht2 : α / (2 * n) * (n ^ 2 + (2 * HP.m : ℕ)) * (n ^ 2 + (2 * HP.m : ℕ) + 1) ≤ 23 * HP.b := by
    have htaylor : (4 / 15 : ℝ) * HP.b ^ 5 ≤ Real.exp (2 * HP.b) := by
      have h := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * HP.b by positivity) 6
      have hmem : 5 ∈ Finset.range 6 := Finset.mem_range.mpr (by norm_num)
      have hterm := Finset.single_le_sum (f := fun i => (2 * HP.b) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) hmem
      have heq : (2 * HP.b) ^ 5 / ((5 : ℕ).factorial : ℝ) = (4 / 15 : ℝ) * HP.b ^ 5 := by
        norm_num [Nat.factorial]; ring
      linarith only [h, hterm, heq]
    have hα_le : α ≤ 15 / (4 * HP.b ^ 5) := by
      dsimp only [α]; rw [Real.exp_neg]
      calc (Real.exp (2 * HP.b))⁻¹
          ≤ ((4 / 15 : ℝ) * HP.b ^ 5)⁻¹ := inv_anti₀ (by positivity) htaylor
        _ = 15 / (4 * HP.b ^ 5) := by field_simp [HP.b_pos.ne']
    have hn2 : n ^ 2 ≤ HP.b ^ 3 := calc
      n ^ 2 ≤ HP.b ^ 2 := pow_le_pow_left₀ (by positivity) hnb 2
      _ = HP.b ^ 2 * 1 := (mul_one _).symm
      _ ≤ HP.b ^ 2 * HP.b := mul_le_mul_of_nonneg_left hb1 (sq_nonneg _)
      _ = HP.b ^ 3 := by ring
    have hcast : ((2 * HP.m : ℕ) : ℝ) = 2 * (HP.m : ℝ) := by push_cast; ring
    have hf1 : n ^ 2 + ((2 * HP.m : ℕ) : ℝ) ≤ 3 * HP.b ^ 3 := by
      rw [hcast]; linarith only [hn2, hm_le]
    have hf2 : n ^ 2 + ((2 * HP.m : ℕ) : ℝ) + 1 ≤ 4 * HP.b ^ 3 := by
      have : 1 ≤ HP.b ^ 3 := one_le_pow₀ hb1; linarith only [hf1, this]
    have hprod : (n ^ 2 + ((2 * HP.m : ℕ) : ℝ)) * (n ^ 2 + ((2 * HP.m : ℕ) : ℝ) + 1) ≤
        12 * HP.b ^ 6 :=
      (mul_le_mul hf1 hf2 (by positivity) (by positivity)).trans_eq (by ring)
    calc α / (2 * n) * (n ^ 2 + ((2 * HP.m : ℕ) : ℝ)) * (n ^ 2 + ((2 * HP.m : ℕ) : ℝ) + 1)
        = (α / (2 * n)) * ((n ^ 2 + ((2 * HP.m : ℕ) : ℝ)) * (n ^ 2 + ((2 * HP.m : ℕ) : ℝ) + 1)) := by
            ring
      _ ≤ (α / 2) * (12 * HP.b ^ 6) :=
          mul_le_mul (div_le_div_of_nonneg_left hα.le (by norm_num) (by linarith))
            hprod (by positivity) (by positivity)
      _ ≤ ((15 / (4 * HP.b ^ 5)) / 2) * (12 * HP.b ^ 6) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hα_le (by norm_num)) (by positivity)
      _ = (45 / 2 : ℝ) * HP.b := by field_simp [HP.b_pos.ne']; ring
      _ ≤ 23 * HP.b := by linarith
  have hfac_le : ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) ≤
      (1 / 2 : ℝ) * Real.exp (7 * HP.b) := by
    have hdiv : ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) ≤
        ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by nlinarith)
    calc ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n)
        ≤ Real.exp (5 * HP.b) / (2 * Real.exp (-(2 * HP.b))) :=
          hdiv.trans (div_le_div_of_nonneg_right hcard (by positivity))
      _ = (1 / 2 : ℝ) * (Real.exp (5 * HP.b) * Real.exp (2 * HP.b)) := by
          rw [Real.exp_neg]; field_simp
      _ = (1 / 2 : ℝ) * Real.exp (7 * HP.b) := by
          rw [← Real.exp_add]; congr 2; ring
  have ht3 : ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) *
      Real.exp (-(u ^ 2 / (2 * (n + K₀ + u)))) ≤ HP.b := by
    have hu_gt : 670 * HP.b ≤ u := by
      have h1 : (1 / cs.lam : ℝ) ≥ 160 := by
        rw [ge_iff_le, le_div_iff₀ hlam0]; linarith
      have hx0_eq : x₀ = (1 / cs.lam + 510) * HP.b * n := by
        dsimp only [x₀, n]; rw [TC.HighParams.T₀]; field_simp [hlam0.ne']; ring
      have hx0_ge : 670 * HP.b ≤ x₀ := by
        rw [hx0_eq]
        calc 670 * HP.b = 670 * HP.b * 1 := (mul_one _).symm
          _ ≤ (1 / cs.lam + 510) * HP.b * n :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [h1]) HP.b_pos.le)
                hn (by norm_num) (by positivity)
      dsimp only [u]; linarith only [hK0_gt, hx0_ge, hn]
    have hexp_arg : 167 * HP.b ≤ u ^ 2 / (2 * (n + K₀ + u)) := by
      have heq : u ^ 2 / (2 * (n + K₀ + u)) = u / 4 := by
        have hupos : 0 < u := by linarith
        have : n + K₀ + u = 2 * u := by dsimp only [u]; ring
        rw [this]; field_simp [hupos.ne']; ring
      rw [heq]; linarith
    calc ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) *
            Real.exp (-(u ^ 2 / (2 * (n + K₀ + u))))
        ≤ (1 / 2 : ℝ) * Real.exp (7 * HP.b) * Real.exp (-(167 * HP.b)) :=
          mul_le_mul hfac_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
      _ = (1 / 2 : ℝ) * Real.exp (-(160 * HP.b)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (1 / 2 : ℝ) * 1 := by
          gcongr; exact Real.exp_le_one_iff.mpr (by linarith)
      _ ≤ HP.b := by linarith
  have hdir_term : ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) * ε_dir ≤
      2 * Real.exp (-HP.b) := by
    calc ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) * ε_dir
        ≤ (1 / 2 : ℝ) * Real.exp (7 * HP.b) * (3 * Real.exp (-(10 * HP.b))) :=
          mul_le_mul hfac_le le_rfl (by positivity) (by positivity)
      _ = (3 / 2 : ℝ) * (Real.exp (7 * HP.b) * Real.exp (-(10 * HP.b))) := by ring
      _ = (3 / 2 : ℝ) * Real.exp (-(3 * HP.b)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ 2 * Real.exp (-HP.b) := by
          have := Real.exp_le_exp.mpr (show -(3 * HP.b) ≤ -HP.b by linarith)
          linarith [Real.exp_pos (-HP.b)]
  have hbad_term : ((2 * HP.m : ℕ) : ℝ) * ε_bad ≤ 40 * Real.exp (-HP.b) := by
    have htaylor : (9 / 16 : ℝ) * HP.b ^ 3 ≤ Real.exp ((3 / 2 : ℝ) * HP.b) := by
      have h := Real.sum_le_exp_of_nonneg (show 0 ≤ (3 / 2 : ℝ) * HP.b by positivity) 4
      have hmem : 3 ∈ Finset.range 4 := Finset.mem_range.mpr (by norm_num)
      have hterm := Finset.single_le_sum (f := fun i => ((3 / 2 : ℝ) * HP.b) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) hmem
      have heq : ((3 / 2 : ℝ) * HP.b) ^ 3 / ((3 : ℕ).factorial : ℝ) = (9 / 16 : ℝ) * HP.b ^ 3 := by
        norm_num [Nat.factorial]; ring
      linarith
    have hsplit_e : Real.exp (-(5 / 2 : ℝ) * HP.b) =
        Real.exp (-((3 / 2 : ℝ) * HP.b)) * Real.exp (-HP.b) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul_b : HP.b ^ 3 * Real.exp (-((3 / 2 : ℝ) * HP.b)) ≤ 16 / 9 := by
      rw [Real.exp_neg]
      calc HP.b ^ 3 * (Real.exp ((3 / 2 : ℝ) * HP.b))⁻¹
          ≤ HP.b ^ 3 * ((9 / 16 : ℝ) * HP.b ^ 3)⁻¹ := by gcongr
        _ = 16 / 9 := by field_simp [HP.b_pos.ne']
    have hcast : ((2 * HP.m : ℕ) : ℝ) = 2 * (HP.m : ℝ) := by push_cast; ring
    calc ((2 * HP.m : ℕ) : ℝ) * ε_bad
        ≤ (2 * HP.b ^ 3) * (10 * (Real.exp (-((3 / 2 : ℝ) * HP.b)) * Real.exp (-HP.b))) := by
            rw [hcast, ← hsplit_e]
            exact mul_le_mul_of_nonneg_right hm_le (by positivity)
      _ = 20 * (HP.b ^ 3 * Real.exp (-((3 / 2 : ℝ) * HP.b))) * Real.exp (-HP.b) := by ring
      _ ≤ 20 * (16 / 9 : ℝ) * Real.exp (-HP.b) := by gcongr
      _ ≤ 40 * Real.exp (-HP.b) := by linarith [Real.exp_pos (-HP.b)]
  have hsum_nn : 0 ≤ ∑ rs, ∑ ω, ‖vSurv rs ω‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcoeff : 2 * (n + K₀ + u) / n +
      α / (2 * n) * (n ^ 2 + ((2 * HP.m : ℕ) : ℝ)) * (n ^ 2 + ((2 * HP.m : ℕ) : ℝ) + 1) +
      ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) *
        Real.exp (-(u ^ 2 / (2 * (n + K₀ + u)))) ≤
      (4 / cs.lam + 2100) * HP.b := by linarith only [ht1, ht2, ht3, hb1]
  have htot1 := mul_le_mul_of_nonneg_right hcoeff hsum_nn
  linarith only [hmain, htot1, hdir_term, hbad_term]

/-- **`counts_bell` for a uniform-parity mask `mask`** (`[H13]` (1)–(4)): for arbitrary isometric
boxes `VA, VB`, unit input `ψ`, and any sample-dependent contractions `B r` commuting with the
masked environment registers, the survivor Bell sum satisfies
`∑_rs ∑_{a ∈ survAddrs ℓ rs} ⟨Φ_{Y a}⟩_{v_surv rs} ≤ (4/λ + 2100) b ‖v_surv‖² + 42 exp(-b)`. -/
theorem counts_bell_uniform {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    (ℓ : SampleList) (mask : Fin P.L → Bool)
    (hmask : ∀ i, mask i = true → inList P.pattern ℓ i = true)
    (transp : Bool) (htransp : ∀ i, mask i = true → decide (ℓ = .v ∧ P.pattern i = true) = transp)
    {Y : TC.Addr P.L} (hY : ∀ i, mask i = true → Y ≠ listAddr ℓ i)
    (B : SampleSeq P.L des → CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)))
    (hB_norm : ∀ r, ‖B r‖ ≤ 1)
    (hB_comm : ∀ r j, mask j = true → ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute (B r) (envRegOp (X := Out × P.Junk) (R := R) j M)) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let vSurv (rs : Fin P.L → SurvRec des) :=
      B (fun j => (rs j).sample) *ᵥ
        devFinal P (survDevice des P.pattern HP.a ℓ mask) VA VB ψ rs
    ∑ rs, ∑ a ∈ survAddrs ℓ rs, (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re ≤
      (4 / cs.lam + 2100) * HP.b * (∑ rs, ∑ ω, ‖vSurv rs ω‖ ^ 2) +
        42 * Real.exp (-HP.b) := by
  intro ℛ vSurv
  have h := counts_bell_submask P oL rL hoL hrL des VA VB hA hB ψ hψ HP hL hlam ℓ mask mask
    (fun _ h => h) hmask transp htransp hY B hB_norm hB_comm
  refine (le_of_eq ?_).trans h
  refine Finset.sum_congr rfl fun rs _ => ?_
  by_cases hun : ∃ j ∈ survSlots rs, mask j = false
  · simp [vSurv, devFinal_surv_eq, survOut_eq_zero_of_unmasked P R hun]
  · push Not at hun
    congr 1; rw [survAddrs]; congr 1
    ext j; simp only [Finset.mem_filter]
    exact ⟨fun hj => ⟨hj, by cases hm : mask j; exact absurd hm (hun j hj); rfl⟩, fun h => h.1⟩

/-- **`counts_bell`** (plan §5.4, `[H13]`, `eq:counts` first inequality): for any list `ℓ`, any
slot mask `mask` inside `ℓ`, any center `Y` disjoint from `{listAddr ℓ i | mask i = true}`,
arbitrary isometric `VA, VB`, unit `ψ`, and any sample-dependent contractions `B r` commuting
with the masked environment registers,
`∑_rs ∑_{a ∈ survAddrs ℓ rs} ⟨Φ_{Y a}⟩_{v_surv rs} ≤ (8/λ + 4200) b ‖v_surv‖² + 84 exp(-b)`. -/
theorem counts_bell {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    (ℓ : SampleList) (mask : Fin P.L → Bool)
    (hmask : ∀ i, mask i = true → inList P.pattern ℓ i = true)
    {Y : TC.Addr P.L} (hY : ∀ i, mask i = true → Y ≠ listAddr ℓ i)
    (B : SampleSeq P.L des → CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)))
    (hB_norm : ∀ r, ‖B r‖ ≤ 1)
    (hB_comm : ∀ r j, mask j = true → ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute (B r) (envRegOp (X := Out × P.Junk) (R := R) j M)) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let vSurv (rs : Fin P.L → SurvRec des) :=
      B (fun j => (rs j).sample) *ᵥ
        devFinal P (survDevice des P.pattern HP.a ℓ mask) VA VB ψ rs
    ∑ rs, ∑ a ∈ survAddrs ℓ rs, (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re ≤
      (8 / cs.lam + 4200) * HP.b * (∑ rs, ∑ ω, ‖vSurv rs ω‖ ^ 2) +
        84 * Real.exp (-HP.b) := by
  intro ℛ vSurv
  let maskA (i : Fin P.L) : Bool := mask i && !P.pattern i
  let maskB (i : Fin P.L) : Bool := mask i && P.pattern i
  have hsubA : ∀ i, maskA i = true → mask i = true := fun i h => by
    simp only [maskA, Bool.and_eq_true] at h; exact h.1
  have hsubB : ∀ i, maskB i = true → mask i = true := fun i h => by
    simp only [maskB, Bool.and_eq_true] at h; exact h.1
  have htrA : ∀ i, maskA i = true → decide (ℓ = .v ∧ P.pattern i = true) = false := fun i h => by
    simp only [maskA, Bool.and_eq_true, Bool.not_eq_true'] at h; simp [h.2]
  have htrB : ∀ i, maskB i = true → decide (ℓ = .v ∧ P.pattern i = true) = decide (ℓ = .v) := fun i h => by
    simp only [maskB, Bool.and_eq_true] at h; simp [h.2]
  have hsplit : ∀ rs,
      ∑ a ∈ survAddrs ℓ rs, (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re =
        ∑ a ∈ ((survSlots rs).filter (fun i => maskA i = true)).image (listAddr ℓ),
          (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re +
        ∑ a ∈ ((survSlots rs).filter (fun i => maskB i = true)).image (listAddr ℓ),
          (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re := by
    intro rs
    by_cases hun : ∃ j ∈ survSlots rs, mask j = false
    · simp [vSurv, devFinal_surv_eq, survOut_eq_zero_of_unmasked P R hun]
    · push Not at hun
      rw [survAddrs, Finset.sum_image (fun _ _ _ _ h => listAddr_injective ℓ h),
        Finset.sum_image (fun _ _ _ _ h => listAddr_injective ℓ h),
        Finset.sum_image (fun _ _ _ _ h => listAddr_injective ℓ h),
        ← Finset.sum_union]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hj
          have hm : mask j = true := by cases h : mask j; exact absurd h (hun j hj); rfl
          cases hp : P.pattern j <;> simp [maskA, maskB, hj, hm, hp]
        · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
      · rw [Finset.disjoint_left]
        intro j h1 h2
        have hp1 := (Finset.mem_filter.mp h1).2
        have hp2 := (Finset.mem_filter.mp h2).2
        simp [maskA, maskB] at hp1 hp2
        rw [hp1.2] at hp2; simp at hp2
  have h1 := counts_bell_submask P oL rL hoL hrL des VA VB hA hB ψ hψ HP hL hlam ℓ mask maskA
    hsubA hmask false htrA (fun i hi => hY i (hsubA i hi)) B hB_norm hB_comm
  have h2 := counts_bell_submask P oL rL hoL hrL des VA VB hA hB ψ hψ HP hL hlam ℓ mask maskB
    hsubB hmask (decide (ℓ = .v)) htrB (fun i hi => hY i (hsubB i hi)) B hB_norm hB_comm
  calc ∑ rs, ∑ a ∈ survAddrs ℓ rs, (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re
      = ∑ rs, ∑ a ∈ ((survSlots rs).filter (fun i => maskA i = true)).image (listAddr ℓ),
            (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re +
          ∑ rs, ∑ a ∈ ((survSlots rs).filter (fun i => maskB i = true)).image (listAddr ℓ),
            (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re := by
          simp_rw [hsplit]; rw [Finset.sum_add_distrib]
    _ ≤ ((4 / cs.lam + 2100) * HP.b * (∑ rs, ∑ ω, ‖vSurv rs ω‖ ^ 2) + 42 * Real.exp (-HP.b)) +
          ((4 / cs.lam + 2100) * HP.b * (∑ rs, ∑ ω, ‖vSurv rs ω‖ ^ 2) + 42 * Real.exp (-HP.b)) :=
          add_le_add h1 h2
    _ = (8 / cs.lam + 4200) * HP.b * (∑ rs, ∑ ω, ‖vSurv rs ω‖ ^ 2) + 84 * Real.exp (-HP.b) := by ring

/-- `counts_bell` specialized to a protocol satisfying `P.CountLE HP.m HP.ℓ`. -/
theorem counts_bell_countLE {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (ℓ : SampleList) (mask : Fin P.L → Bool)
    (hmask : ∀ i, mask i = true → inList P.pattern ℓ i = true)
    {Y : TC.Addr P.L} (hY : ∀ i, mask i = true → Y ≠ listAddr ℓ i)
    (B : SampleSeq P.L des → CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)))
    (hB_norm : ∀ r, ‖B r‖ ≤ 1)
    (hB_comm : ∀ r j, mask j = true → ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute (B r) (envRegOp (X := Out × P.Junk) (R := R) j M)) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let vSurv (rs : Fin P.L → SurvRec des) :=
      B (fun j => (rs j).sample) *ᵥ
        devFinal P (survDevice des P.pattern HP.a ℓ mask) VA VB ψ rs
    ∑ rs, ∑ a ∈ survAddrs ℓ rs, (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re ≤
      (8 / cs.lam + 4200) * HP.b * (∑ rs, ∑ ω, ‖vSurv rs ω‖ ^ 2) +
        84 * Real.exp (-HP.b) := by
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le
    omega
  exact counts_bell P oL rL hoL hrL des VA VB hA hB ψ hψ HP hL hlam ℓ mask hmask hY B hB_norm
    hB_comm

/-- **Weighted Bell-sum bound after undoing the survivor filter `C_i / 2`** (`[H13]` (5)):
on the sample-projected histories `ξ r = B r *ᵥ recFinal P des VA VB ψ r`,
`∑_r ∑_{i : mask i ∧ r i = none} ⟨C_i Φ_{Y i} C_i⟩_{o_i ξ r} ≤ (32/λ + 16800) b ‖ξ‖² + 336 exp(-b)`. -/
theorem counts_weighted_bell {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    (ℓ : SampleList) (mask : Fin P.L → Bool)
    (hmask : ∀ i, mask i = true → inList P.pattern ℓ i = true)
    {Y : TC.Addr P.L} (hY : ∀ j, mask j = true → Y ≠ .slotIn j ∧ Y ≠ .slotOut j)
    (B : SampleSeq P.L des → CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)))
    (hB_norm : ∀ r, ‖B r‖ ≤ 1)
    (hB_comm : ∀ r j, mask j = true → ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute (B r) (envRegOp (X := Out × P.Junk) (R := R) j M)) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let ξ (r : SampleSeq P.L des) := B r *ᵥ recFinal P des VA VB ψ r
    ∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
        (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
          ((ℛ.op1 (listAddr ℓ i) (effWeight des P.pattern HP.a ℓ i r) *
              ℛ.bellAt Y (listAddr ℓ i) *
              ℛ.op1 (listAddr ℓ i) (effWeight des P.pattern HP.a ℓ i r)) *ᵥ
            (ordSideOp P R k i *ᵥ ξ r))).re ≤
      (32 / cs.lam + 16800) * HP.b * (∑ r, ∑ ω, ‖ξ r ω‖ ^ 2) +
        336 * Real.exp (-HP.b) := by
  intro ℛ ξ
  let vSurv (rs : Fin P.L → SurvRec des) :=
    B (fun j => (rs j).sample) *ᵥ
      devFinal P (survDevice des P.pattern HP.a ℓ mask) VA VB ψ rs
  have hcomm_surv : ∀ r rs, (fun j => (rs j).sample) = r →
      survOut P R des HP.a ℓ mask rs *ᵥ ξ r = vSurv rs := by
    intro r rs hsam
    have hcomm : Commute (survOut P R des HP.a ℓ mask rs) (B r) :=
      envTensorOut_commute_of_factors P R _ (B r) fun j => by
        by_cases hm : mask j = true
        · exact (hB_comm r j hm _).symm
        · cases rs j with
          | sampled _ _ => rw [survStepKraus, envRegOp_one]; exact Commute.one_left _
          | discard =>
            simp only [survStepKraus, hm, Bool.false_eq_true, ↓reduceIte, envRegOp_one]
            exact Commute.one_left _
          | survive =>
            simp only [survStepKraus, hm, Bool.false_eq_true, ↓reduceIte]
            have h0 : envRegOp (X := Out × P.Junk) (R := R) j
                (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 := by
              ext ω' ω; simp [envRegOp_apply]
            rw [h0]; exact Commute.zero_left _
    dsimp only [ξ, vSurv]
    rw [devFinal_surv_eq, hsam, Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec]
  have hLHS : ∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
        (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
          ((ℛ.op1 (listAddr ℓ i) (effWeight des P.pattern HP.a ℓ i r) *
              ℛ.bellAt Y (listAddr ℓ i) *
              ℛ.op1 (listAddr ℓ i) (effWeight des P.pattern HP.a ℓ i r)) *ᵥ
            (ordSideOp P R k i *ᵥ ξ r))).re =
      4 * ∑ rs, ∑ a ∈ survAddrs ℓ rs, (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re := by
    have hpart : ∀ f : (Fin P.L → SurvRec des) → ℝ,
        ∑ rs, f rs = ∑ r : SampleSeq P.L des,
          ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
            f rs := fun f => by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext rs; simp
      · intro r₁ _ r₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro rs h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hu := undo_survFilter_bellSum P R oL rL hoL hrL des HP.a ℓ mask hY r (ξ r)
    dsimp only at hu
    have hcongr : ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
          ∑ a ∈ survAddrs ℓ rs, (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re =
        ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
          ∑ a ∈ survAddrs ℓ rs,
            (star (survOut P R des HP.a ℓ mask rs *ᵥ ξ r) ⬝ᵥ
              (ℛ.bellAt Y a *ᵥ (survOut P R des HP.a ℓ mask rs *ᵥ ξ r))).re :=
      Finset.sum_congr rfl fun rs hrs => by
        rw [hcomm_surv r rs (Finset.mem_filter.mp hrs).2]
    rw [hcongr, hu]; ring
  have hnorm : ∑ rs, ∑ ω, ‖vSurv rs ω‖ ^ 2 = ∑ r, ∑ ω, ‖ξ r ω‖ ^ 2 := by
    have hbi : (Finset.univ : Finset (Fin P.L → SurvRec des)) =
        Finset.univ.biUnion (fun r : SampleSeq P.L des =>
          Finset.univ.filter fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r) := by
      ext rs; simp
    rw [hbi, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hcongr : ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
            ∑ ω, ‖vSurv rs ω‖ ^ 2 =
          ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
            ∑ ω, ‖(survOut P R des HP.a ℓ mask rs *ᵥ ξ r) ω‖ ^ 2 :=
        Finset.sum_congr rfl fun rs hrs => by
          rw [hcomm_surv r rs (Finset.mem_filter.mp hrs).2]
      rw [hcongr]
      exact sum_normSq_survOut_fiber P R des HP.a ℓ mask r (ξ r)
    · intro r₁ _ r₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro rs h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hY' : ∀ i, mask i = true → Y ≠ listAddr ℓ i := fun i hi => by
    have ⟨hIn, hOut⟩ := hY i hi; cases ℓ <;> simp [listAddr, hIn, hOut]
  have hcb := counts_bell P oL rL hoL hrL des VA VB hA hB ψ hψ HP hL hlam ℓ mask hmask hY'
    B hB_norm hB_comm
  rw [hLHS, ← hnorm]
  calc 4 * ∑ rs, ∑ a ∈ survAddrs ℓ rs, (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re
      ≤ 4 * ((8 / cs.lam + 4200) * HP.b * (∑ rs, ∑ ω, ‖vSurv rs ω‖ ^ 2) +
          84 * Real.exp (-HP.b)) := mul_le_mul_of_nonneg_left hcb (by norm_num)
    _ = (32 / cs.lam + 16800) * HP.b * (∑ rs, ∑ ω, ‖vSurv rs ω‖ ^ 2) +
          336 * Real.exp (-HP.b) := by ring

/-- **Positive dominating test bound `∑_i ⟨J_i⁺(Y)⟩`** (`[H13]` (6), `eq:counts` middle
inequality): for any slot mask `mask : Fin P.L → Bool` (including `A`-slots, `B`-slots, or all
slots) and any center `Y` disjoint from `mask`,
`∑_r ∑_{i : mask i ∧ r i = none} ⟨J_i⁺(Y)⟩_{o_i ξ r} ≤ (200/λ + 101000) b ‖ξ‖² + 2100 exp(-b)`. -/
theorem counts_JPlus {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    (mask : Fin P.L → Bool)
    {Y : TC.Addr P.L} (hY : ∀ j, mask j = true → Y ≠ .slotIn j ∧ Y ≠ .slotOut j)
    (B : SampleSeq P.L des → CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)))
    (hB_norm : ∀ r, ‖B r‖ ≤ 1)
    (hB_comm : ∀ r j, mask j = true → ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute (B r) (envRegOp (X := Out × P.Junk) (R := R) j M)) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let ξ (r : SampleSeq P.L des) := B r *ᵥ recFinal P des VA VB ψ r
    ∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
        (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
          (JiPlus ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ ξ r))).re ≤
      (200 / cs.lam + 101000) * HP.b * (∑ r, ∑ ω, ‖ξ r ω‖ ^ 2) +
        2100 * Real.exp (-HP.b) := by
  intro ℛ ξ
  let maskA (i : Fin P.L) : Bool := mask i && !P.pattern i
  let maskB (i : Fin P.L) : Bool := mask i && P.pattern i
  have hsubA : ∀ i, maskA i = true → mask i = true := fun i h => by
    simp only [maskA, Bool.and_eq_true] at h; exact h.1
  have hsubB : ∀ i, maskB i = true → mask i = true := fun i h => by
    simp only [maskB, Bool.and_eq_true] at h; exact h.1
  have hnorm_o : ∀ r i, ∑ ω, ‖(ordSideOp P R k i *ᵥ ξ r) ω‖ ^ 2 ≤ ∑ ω, ‖ξ r ω‖ ^ 2 := fun r i => by
    have hle1 : ordSideOp P R k i ≤ 1 := by
      rw [Matrix.le_iff]
      have hH : (1 - ordSideOp P R k i)ᴴ = 1 - ordSideOp P R k i :=
        (Matrix.isHermitian_one.sub (ordSideOp_isHermitian P R k i)).eq
      have hsq : (1 - ordSideOp P R k i) * (1 - ordSideOp P R k i) = 1 - ordSideOp P R k i := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          ordSideOp_mul_self]; abel
      rw [← hsq]; nth_rw 1 [← hH]; exact Matrix.posSemidef_conjTranspose_mul_self _
    have h1 : ∑ ω, ‖(ordSideOp P R k i *ᵥ ξ r) ω‖ ^ 2 =
        (star (ξ r) ⬝ᵥ (ordSideOp P R k i *ᵥ ξ r)).re := by
      rw [← re_star_dotProduct_self_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, (ordSideOp_isHermitian P R k i).eq, ordSideOp_mul_self]
    rw [h1]
    have hq := re_quad_le_of_le hle1 (ξ r)
    rwa [Matrix.one_mulVec, re_star_dotProduct_self_eq] at hq
  have hpt : ∀ r i, mask i = true →
      (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
        (JiPlus ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ ξ r))).re ≤
      3 * (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
        ((ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r) * ℛ.bellAt Y (.slotIn i) *
            ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r)) *ᵥ
          (ordSideOp P R k i *ᵥ ξ r))).re +
        (12 / (4 : ℝ) ^ k) * ∑ ω, ‖ξ r ω‖ ^ 2 := by
    intro r i hmi
    have hYi : Y ≠ .slotIn i := (hY i hmi).1
    have hq := re_quad_le_of_le (JiPlus_le ℛ des P.pattern HP.a i r hYi) (ordSideOp P R k i *ᵥ ξ r)
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
      Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, re_star_dotProduct_self_eq] at hq
    have hci0 : 0 ≤ ci des P.pattern HP.a i r := ci_nonneg des P.pattern HP.a i r
    have hci3 : ci des P.pattern HP.a i r ≤ 3 := ci_le_three_high HP hL hlam des P.pattern i r
    have hterm_nn : 0 ≤ (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
        ((ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r) * ℛ.bellAt Y (.slotIn i) *
            ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r)) *ᵥ
          (ordSideOp P R k i *ᵥ ξ r))).re := by
      have hbell_psd : (ℛ.bellAt Y (.slotIn i)).PosSemidef := by
        have hbp : (LC.bellProj (TC.Dat k)).PosSemidef := by
          have hH := LC.bellProj_isHermitian (ι := TC.Dat k).eq
          have hsq : LC.bellProj (TC.Dat k) * LC.bellProj (TC.Dat k) = LC.bellProj (TC.Dat k) :=
            LC.bellProj_mul_self
          rw [← hsq]; nth_rw 1 [← hH]; exact Matrix.posSemidef_conjTranspose_mul_self _
        exact LAppCountsAAux.lens_op_posSemidef
          ((ℛ.lawful Y).pair (ℛ.lawful (.slotIn i)) (ℛ.indep Y (.slotIn i) hYi)) hbp
      have hCu_h : (ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r))ᴴ =
          ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r) :=
        (ℛ.op1_isHermitian (.slotIn i) (Cu_posDef des P.pattern HP.a i r).isHermitian).eq
      have hpsd : (ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r) * ℛ.bellAt Y (.slotIn i) *
          ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r)).PosSemidef := by
        nth_rw 1 [← hCu_h]; exact hbell_psd.conjTranspose_mul_mul_same _
      exact (Complex.nonneg_iff.1 (hpsd.dotProduct_mulVec_nonneg _)).1
    have h1 : ci des P.pattern HP.a i r * (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
          ((ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r) * ℛ.bellAt Y (.slotIn i) *
              ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r)) *ᵥ
            (ordSideOp P R k i *ᵥ ξ r))).re ≤
        3 * (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
          ((ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r) * ℛ.bellAt Y (.slotIn i) *
              ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r)) *ᵥ
            (ordSideOp P R k i *ᵥ ξ r))).re :=
      mul_le_mul_of_nonneg_right hci3 hterm_nn
    have h2 : ci des P.pattern HP.a i r *
          ((4 / (4 : ℝ) ^ k) * ∑ ω, ‖(ordSideOp P R k i *ᵥ ξ r) ω‖ ^ 2) ≤
        (12 / (4 : ℝ) ^ k) * ∑ ω, ‖ξ r ω‖ ^ 2 := by
      calc ci des P.pattern HP.a i r *
              ((4 / (4 : ℝ) ^ k) * ∑ ω, ‖(ordSideOp P R k i *ᵥ ξ r) ω‖ ^ 2)
          ≤ 3 * ((4 / (4 : ℝ) ^ k) * ∑ ω, ‖ξ r ω‖ ^ 2) :=
            mul_le_mul hci3 (mul_le_mul_of_nonneg_left (hnorm_o r i) (by positivity))
              (by positivity) (by norm_num)
        _ = (12 / (4 : ℝ) ^ k) * ∑ ω, ‖ξ r ω‖ ^ 2 := by ring
    linarith
  have hsum_le :
      ∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
          (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
            (JiPlus ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ ξ r))).re ≤
      3 * (∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => maskA i = true ∧ r i = none),
            (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
              ((ℛ.op1 (listAddr .uA i) (effWeight des P.pattern HP.a .uA i r) *
                  ℛ.bellAt Y (listAddr .uA i) *
                  ℛ.op1 (listAddr .uA i) (effWeight des P.pattern HP.a .uA i r)) *ᵥ
                (ordSideOp P R k i *ᵥ ξ r))).re +
          ∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => maskB i = true ∧ r i = none),
            (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
              ((ℛ.op1 (listAddr .uB i) (effWeight des P.pattern HP.a .uB i r) *
                  ℛ.bellAt Y (listAddr .uB i) *
                  ℛ.op1 (listAddr .uB i) (effWeight des P.pattern HP.a .uB i r)) *ᵥ
                (ordSideOp P R k i *ᵥ ξ r))).re) +
        24 * HP.b * ∑ r, ∑ ω, ‖ξ r ω‖ ^ 2 := by
    have hconst_le : ∀ r,
        ∑ _i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
          (12 / (4 : ℝ) ^ k) * ∑ ω, ‖ξ r ω‖ ^ 2 ≤
        24 * HP.b * ∑ ω, ‖ξ r ω‖ ^ 2 := fun r => by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter fun i : Fin P.L => mask i = true ∧ r i = none).card : ℝ) ≤
          2 * HP.b * (4 : ℝ) ^ k := by
        have h1 : (Finset.univ.filter fun i : Fin P.L => mask i = true ∧ r i = none).card ≤ 2 * HP.m :=
          (Finset.card_filter_le _ _).trans ((by simpa using hL))
        calc _ ≤ (2 * HP.m : ℝ) := by exact_mod_cast h1
          _ = 2 * HP.b * (4 : ℝ) ^ k := by rw [HP.hm]; ring
      calc _ ≤ (2 * HP.b * (4 : ℝ) ^ k) * ((12 / (4 : ℝ) ^ k) * ∑ ω, ‖ξ r ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 24 * HP.b * ∑ ω, ‖ξ r ω‖ ^ 2 := by
            have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [h4]; ring
    have hrow : ∀ r,
        ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
            (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
              (JiPlus ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ ξ r))).re ≤
        3 * (∑ i ∈ Finset.univ.filter (fun i : Fin P.L => maskA i = true ∧ r i = none),
              (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
                ((ℛ.op1 (listAddr .uA i) (effWeight des P.pattern HP.a .uA i r) *
                    ℛ.bellAt Y (listAddr .uA i) *
                    ℛ.op1 (listAddr .uA i) (effWeight des P.pattern HP.a .uA i r)) *ᵥ
                  (ordSideOp P R k i *ᵥ ξ r))).re +
            ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => maskB i = true ∧ r i = none),
              (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
                ((ℛ.op1 (listAddr .uB i) (effWeight des P.pattern HP.a .uB i r) *
                    ℛ.bellAt Y (listAddr .uB i) *
                    ℛ.op1 (listAddr .uB i) (effWeight des P.pattern HP.a .uB i r)) *ᵥ
                  (ordSideOp P R k i *ᵥ ξ r))).re) +
          24 * HP.b * ∑ ω, ‖ξ r ω‖ ^ 2 := by
      intro r
      have h1 := Finset.sum_le_sum
        (s := Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none))
        fun i hi => hpt r i (Finset.mem_filter.mp hi).2.1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      have hsp : ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
            (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
              ((ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r) * ℛ.bellAt Y (.slotIn i) *
                  ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r)) *ᵥ
                (ordSideOp P R k i *ᵥ ξ r))).re =
          ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => maskA i = true ∧ r i = none),
            (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
              ((ℛ.op1 (listAddr .uA i) (effWeight des P.pattern HP.a .uA i r) *
                  ℛ.bellAt Y (listAddr .uA i) *
                  ℛ.op1 (listAddr .uA i) (effWeight des P.pattern HP.a .uA i r)) *ᵥ
                (ordSideOp P R k i *ᵥ ξ r))).re +
          ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => maskB i = true ∧ r i = none),
            (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
              ((ℛ.op1 (listAddr .uB i) (effWeight des P.pattern HP.a .uB i r) *
                  ℛ.bellAt Y (listAddr .uB i) *
                  ℛ.op1 (listAddr .uB i) (effWeight des P.pattern HP.a .uB i r)) *ᵥ
                (ordSideOp P R k i *ᵥ ξ r))).re := by
        have hconA : ∀ i ∈ Finset.univ.filter (fun i : Fin P.L => maskA i = true ∧ r i = none),
            effWeight des P.pattern HP.a .uA i r = Cu des P.pattern HP.a i r := fun i hi => by
          have hp : P.pattern i = false := by
            have := (Finset.mem_filter.mp hi).2.1; simp [maskA] at this; exact this.2
          rw [effWeight, if_neg (by simp), Cu, uList, hp]; simp
        have hconB : ∀ i ∈ Finset.univ.filter (fun i : Fin P.L => maskB i = true ∧ r i = none),
            effWeight des P.pattern HP.a .uB i r = Cu des P.pattern HP.a i r := fun i hi => by
          have hp : P.pattern i = true := by
            have := (Finset.mem_filter.mp hi).2.1; simp [maskB] at this; exact this.2
          rw [effWeight, if_neg (by simp), Cu, uList, hp]; simp
        have hA_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => maskA i = true ∧ r i = none),
              (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
                ((ℛ.op1 (listAddr .uA i) (effWeight des P.pattern HP.a .uA i r) *
                    ℛ.bellAt Y (listAddr .uA i) *
                    ℛ.op1 (listAddr .uA i) (effWeight des P.pattern HP.a .uA i r)) *ᵥ
                  (ordSideOp P R k i *ᵥ ξ r))).re =
            ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => maskA i = true ∧ r i = none),
              (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
                ((ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r) * ℛ.bellAt Y (.slotIn i) *
                    ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r)) *ᵥ
                  (ordSideOp P R k i *ᵥ ξ r))).re :=
          Finset.sum_congr rfl fun i hi => by rw [hconA i hi]; rfl
        have hB_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => maskB i = true ∧ r i = none),
              (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
                ((ℛ.op1 (listAddr .uB i) (effWeight des P.pattern HP.a .uB i r) *
                    ℛ.bellAt Y (listAddr .uB i) *
                    ℛ.op1 (listAddr .uB i) (effWeight des P.pattern HP.a .uB i r)) *ᵥ
                  (ordSideOp P R k i *ᵥ ξ r))).re =
            ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => maskB i = true ∧ r i = none),
              (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
                ((ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r) * ℛ.bellAt Y (.slotIn i) *
                    ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r)) *ᵥ
                  (ordSideOp P R k i *ᵥ ξ r))).re :=
          Finset.sum_congr rfl fun i hi => by rw [hconB i hi]; rfl
        rw [hA_eq, hB_eq, ← Finset.sum_union]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases hp : P.pattern i <;> simp [maskA, maskB, hp]
        · rw [Finset.disjoint_left]; intro i h1 h2
          have h1' := (Finset.mem_filter.mp h1).2.1
          have h2' := (Finset.mem_filter.mp h2).2.1
          simp only [maskA, maskB, Bool.and_eq_true, Bool.not_eq_true'] at h1' h2'
          rw [h1'.2] at h2'; cases h2'.2
      rw [hsp] at h1
      exact h1.trans (add_le_add le_rfl (hconst_le r))
    calc _ ≤ ∑ r, (3 * _ + 24 * HP.b * ∑ ω, ‖ξ r ω‖ ^ 2) := Finset.sum_le_sum fun r _ => hrow r
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hwA := counts_weighted_bell P oL rL hoL hrL des VA VB hA hB ψ hψ HP hL hlam .uA maskA
    (fun i hi => by simp [maskA, inList] at hi ⊢; exact hi.2)
    (fun j hj => hY j (hsubA j hj)) B hB_norm
    (fun r j hj M => hB_comm r j (hsubA j hj) M)
  have hwB := counts_weighted_bell P oL rL hoL hrL des VA VB hA hB ψ hψ HP hL hlam .uB maskB
    (fun i hi => by simp [maskB, inList] at hi ⊢; exact hi.2)
    (fun j hj => hY j (hsubB j hj)) B hB_norm
    (fun r j hj M => hB_comm r j (hsubB j hj) M)
  have hsum_nn : 0 ≤ ∑ r, ∑ ω, ‖ξ r ω‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb_nn : 0 ≤ HP.b := HP.b_pos.le
  have hlam0 : 0 < cs.lam := cs.lam_pos
  have hexp_nn : 0 ≤ Real.exp (-HP.b) := (Real.exp_pos _).le
  have h1 : (192 / cs.lam + 100824) * HP.b * (∑ r, ∑ ω, ‖ξ r ω‖ ^ 2) ≤
      (200 / cs.lam + 101000) * HP.b * (∑ r, ∑ ω, ‖ξ r ω‖ ^ 2) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hb_nn) hsum_nn
    have : 192 / cs.lam ≤ 200 / cs.lam := div_le_div_of_nonneg_right (by norm_num) hlam0.le
    linarith only [this]
  calc ∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
          (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
            (JiPlus ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ ξ r))).re
      ≤ 3 * (((32 / cs.lam + 16800) * HP.b * (∑ r, ∑ ω, ‖ξ r ω‖ ^ 2) + 336 * Real.exp (-HP.b)) +
          ((32 / cs.lam + 16800) * HP.b * (∑ r, ∑ ω, ‖ξ r ω‖ ^ 2) + 336 * Real.exp (-HP.b))) +
          24 * HP.b * (∑ r, ∑ ω, ‖ξ r ω‖ ^ 2) :=
        hsum_le.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hwA hwB) (by norm_num)) le_rfl)
    _ = (192 / cs.lam + 100824) * HP.b * (∑ r, ∑ ω, ‖ξ r ω‖ ^ 2) + 2016 * Real.exp (-HP.b) := by ring
    _ ≤ (200 / cs.lam + 101000) * HP.b * (∑ r, ∑ ω, ‖ξ r ω‖ ^ 2) + 2100 * Real.exp (-HP.b) :=
        add_le_add h1 (mul_le_mul_of_nonneg_right (by norm_num) hexp_nn)

/-- **`counts_J`** (plan §5.4, `[H13]` (6), `eq:counts` squared-norm bound): for any slot mask
`mask : Fin P.L → Bool`, any center `Y` disjoint from `mask`, arbitrary isometric `VA, VB`, unit
`ψ`, and any sample-dependent contractions `B r` commuting with the masked environment registers,
`∑_r ∑_{i : mask i ∧ r i = none} ‖J_i(Y) (o_i ξ r)‖₂² ≤ (2400/λ + 1212000) b ‖ξ‖² + 25200 exp(-b)`. -/
theorem counts_J {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    (mask : Fin P.L → Bool)
    {Y : TC.Addr P.L} (hY : ∀ j, mask j = true → Y ≠ .slotIn j ∧ Y ≠ .slotOut j)
    (B : SampleSeq P.L des → CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)))
    (hB_norm : ∀ r, ‖B r‖ ≤ 1)
    (hB_comm : ∀ r j, mask j = true → ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute (B r) (envRegOp (X := Out × P.Junk) (R := R) j M)) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let ξ (r : SampleSeq P.L des) := B r *ᵥ recFinal P des VA VB ψ r
    ∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
        ∑ ω, ‖(Ji ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ ξ r)) ω‖ ^ 2 ≤
      (2400 / cs.lam + 1212000) * HP.b * (∑ r, ∑ ω, ‖ξ r ω‖ ^ 2) +
        25200 * Real.exp (-HP.b) := by
  intro ℛ ξ
  have hpt : ∀ r i, mask i = true →
      ∑ ω, ‖(Ji ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ ξ r)) ω‖ ^ 2 ≤
      12 * (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
        (JiPlus ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ ξ r))).re := by
    intro r i hmi
    have hYi : Y ≠ .slotIn i := (hY i hmi).1
    have hJh : (Ji ℛ des P.pattern HP.a i r Y)ᴴ = Ji ℛ des P.pattern HP.a i r Y :=
      (sampleJ_isHermitian ℛ hYi (Cu_posDef des P.pattern HP.a i r).isHermitian).eq
    have heq : ∑ ω, ‖(Ji ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ ξ r)) ω‖ ^ 2 =
        (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
          ((Ji ℛ des P.pattern HP.a i r Y ^ 2) *ᵥ (ordSideOp P R k i *ᵥ ξ r))).re := by
      rw [sq, ← re_star_dotProduct_self_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        hJh, Matrix.mulVec_mulVec (ordSideOp P R k i *ᵥ ξ r)]
    rw [heq]
    have hq := re_quad_le_of_le (Ji_sq_le ℛ des P.pattern HP.a i r hYi) (ordSideOp P R k i *ᵥ ξ r)
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at hq
    have hci3 := ci_le_three_high HP hL hlam des P.pattern i r
    have hJp_nn : 0 ≤ (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
        (JiPlus ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ ξ r))).re :=
      (Complex.nonneg_iff.1 ((sampleJPlus_posSemidef ℛ hYi
        (Cu_posDef des P.pattern HP.a i r).posSemidef).dotProduct_mulVec_nonneg _)).1
    exact hq.trans (mul_le_mul_of_nonneg_right (by linarith) hJp_nn)
  have hsum : ∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
        ∑ ω, ‖(Ji ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ ξ r)) ω‖ ^ 2 ≤
      12 * ∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
        (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
          (JiPlus ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ ξ r))).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => hpt r i (Finset.mem_filter.mp hi).2.1
  have hJp := counts_JPlus P oL rL hoL hrL des VA VB hA hB ψ hψ HP hL hlam mask hY B hB_norm hB_comm
  calc ∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
          ∑ ω, ‖(Ji ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ ξ r)) ω‖ ^ 2
      ≤ 12 * ∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
          (star (ordSideOp P R k i *ᵥ ξ r) ⬝ᵥ
            (JiPlus ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ ξ r))).re := hsum
    _ ≤ 12 * ((200 / cs.lam + 101000) * HP.b * (∑ r, ∑ ω, ‖ξ r ω‖ ^ 2) +
          2100 * Real.exp (-HP.b)) := mul_le_mul_of_nonneg_left hJp (by norm_num)
    _ = (2400 / cs.lam + 1212000) * HP.b * (∑ r, ∑ ω, ‖ξ r ω‖ ^ 2) +
          25200 * Real.exp (-HP.b) := by ring

/-- `counts_J` specialized to a protocol satisfying `P.CountLE HP.m HP.ℓ`. -/
theorem counts_J_countLE {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (mask : Fin P.L → Bool)
    {Y : TC.Addr P.L} (hY : ∀ j, mask j = true → Y ≠ .slotIn j ∧ Y ≠ .slotOut j)
    (B : SampleSeq P.L des → CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)))
    (hB_norm : ∀ r, ‖B r‖ ≤ 1)
    (hB_comm : ∀ r j, mask j = true → ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute (B r) (envRegOp (X := Out × P.Junk) (R := R) j M)) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let ξ (r : SampleSeq P.L des) := B r *ᵥ recFinal P des VA VB ψ r
    ∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
        ∑ ω, ‖(Ji ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ ξ r)) ω‖ ^ 2 ≤
      (2400 / cs.lam + 1212000) * HP.b * (∑ r, ∑ ω, ‖ξ r ω‖ ^ 2) +
        25200 * Real.exp (-HP.b) := by
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le
    omega
  exact counts_J P oL rL hoL hrL des VA VB hA hB ψ hψ HP hL hlam mask hY B hB_norm hB_comm

end CircuitCounts

end

end Indefinite.LApp
