import Indefinite.LAppCountsDir
import Indefinite.LAppGaussMGF
import Indefinite.LAppSymExt
import Indefinite.LAppNet

/-!
# From counts to Bell tests, part A: Gaussian tails and deterministic Bell-sum inequalities (`LAppCountsA`)

First, self-contained part of the Tier C module `LAppCounts` (claim `[H13]`, with two-sided support
for `LAppUncorrected` `[H14]` and coherent-sum support for `LAppCoherent` `[H15]`), split at a
lemma boundary.  `Indefinite.LAppCounts` imports and
re-exports this file; consumers import only `Indefinite.LAppCounts`.

**Paper.**  Appendix E (`sections/sampling.tex`), subsection `app:counts` ("From counts to Bell
tests", lines 150–196):
* "`Σ_{i ∈ survivors} Φ_{Y i} = 𝒯(Dᵀ/n - I)`" (`survivor_bell_sum`, `[H13]` (1));
* "For any fixed `z`, the law of `z† D z` is obtained by drawing the count in direction `z` and
  then a unit-scale gamma variable of shape `n` plus that count" (`gamma_mgf_counts`, `[H12]`);
* "The directional bound `O(T₀)` thus becomes `O(T₀/n) = O(b)` by gamma concentration and a
  `1/4`-net" (`bellSites_le_countProj`, `regBellSum_le_countProj`, `[H13]` (2)–(4));
* "A net shows that `Dᵀ` for this list differs by `O(T₀)` from the conjugated `B` contribution to
  `S_s^v`" (`bellSites_sub_le_countProj`, `regBellSum_sub_le_countProj`, `[H14]` (1)–(2)).

**Plan.**  Tier C outline Part 5.8 (row `LAppCounts`: imports `LAppCountsDir`,
`LAppGaussMGF`, `LAppSymExt`, `LAppNet`; consumers `LAppUncorrected`, `LAppCoherent`), Part 6 rows
X5, X7, X9; lower-bound appendix outline claims `[H13]` (1)–(4), `[H14]` (1)–(2), and §5.4 entry
`LAppCounts` (`survivor_bell_sum`, `gamma_mgf_counts`).

## Architecture: pure deterministic Loewner operator inequalities

Instead of pushing individual vectors through the nonlinear purification `√ρ̄` of
`LAppSymExt.symExt_vector`, we combine pointwise AM–GM, the `1/4`-net `LAppNet.sphereNet`, the
exact Gaussian second moment `𝒯(‖g‖⁴) = (h² + m)(h² + m + 1) I`, and the directional indicator
bounds on `Sym^m(ℂ^c ⊗ ℂ^c)`, then pull the resulting Loewner inequality back to
`ℂ^c ⊗ (ℂ^c)^{⊗m}` via `LAppSymExt.symExtComp_le_symExtComp_iff` and lift it to any register
layout `ℛ : TC.Regs Ω L k` via `(centerSitesLens ℛ Y p).op`.  Because the resulting bounds
(`regBellSum_le_countProj`, `regBellSum_sub_le_countProj`) are pure operator inequalities whose
bad-event terms are orthogonal register count projections `regCountProj ℛ S z K`:
* `LAppCounts` (`[H13]`) applies them directly to survivor states;
* `LAppCoherent` (`[H15]`) applies them directly to coherent sums `w = ∑_{j ∈ I} ξ_j`, paying no
  factor `|I|` on the good part and `‖Q w‖² ≤ |I| ∑_j ‖Q ξ_j‖²` on each count projection `Q`;
* `LAppUncorrected` (`[H14]`) sandwiches `regBellSum_sub_le_countProj` by `R_s` at `Y = .slotOut s`.

## Names (plan → Lean)

| plan | here |
|---|---|
| `survivor_bell_sum` | `survivor_bell_sum` (`symExtComp (bellSites m) = gaussT m (Yᵀ - 1)`) |
| `gamma_mgf_counts` | `gamma_mgf_counts` (plan alias for `gaussTs_exp_direction`) |
| site count projections `P_K^{(z)}` | `siteProjWord`, `siteCountProj`, `regDirWord`, `regCountProj` |
| net + gamma + second moment (`[H13]` (2)–(4)) | `bellSites_le_countProj`, `regBellSum_le_countProj` |
| centered net + gamma (`[H14]` (1)–(2)) | `bellSites_sub_le_countProj`, `regBellSum_sub_le_countProj` |

## Conventions

* `c` is the single-leg finite type (`TC.Dat k` for registers, card `2^k`); `m` is the number of
  partner sites.  All statements hold at edge cases `m = 0`, `k = 0`, `S = ∅`, `u = 0`, `d = 0`,
  and empty `c` (where `c × TensorPower c m` is empty).
* `‖·‖` on matrices is the L2 operator norm (`Matrix.Norms.L2Operator`); `≤` on matrices is the
  Loewner order (`MatrixOrder`), with real scalars cast as `((r : ℝ) : ℂ) • _`.
* Private helpers live in `Indefinite.LApp.LAppCountsAAux`.

## Proof routes

* `gaussTs_gaussNormSq_sq`: `gaussNormSq g = gaussQuad 1 g`, apply `gaussTs_gaussQuad_mul m 1 1`
  and `gaussTs_gaussQuad m 1`, using `symOneBody m 1 = (m : ℂ) • 1` (entrywise via
  `tensorPowerTypeProfile_sum_of_mem_profiles` or `symOneBody_succ` + induction).
* `norm_gaussD_transpose_eq`: for Hermitian `A`, `Aᵀ = A.map star` (`conj`); `‖A.map star‖ = ‖A‖`
  by `TC.norm_le_of_sum_norm_sq_le` on `v ↦ star v`.
* `gaussTs_indicator_gaussDirVar_le`: both sides are Hermitian; test quadratic forms against any
  `ξ : TensorPowerProfile (c × c) m → ℂ` via `LAppGaussMGF.integral_gaussNu_eq_inner` (with
  `Z = PUnit`), `LAppGaussMGF.direction_tail`, and `LAppGaussMGF.countWeight_eq_inner`.
* `gaussTs_indicator_abs_gaussDirVar_sub_le`: same quadratic-form test via `map_gaussDirVar_gaussNu`;
  for sectors `K` with `d < |K - r|` bound the measure by the total mass `countWeight m z K ξ'`;
  for `|K - r| ≤ d`, `|X - (h + r)| ≥ d + u` implies `X ≥ h + K + u` (upper gamma tail via
  `LAppGaussMGFAux.gamma_upper_tail` with `mgf_gaussDirVar_sector`) or `X ≤ h + K - u` (lower
  gamma tail via Markov on `exp(-t X)` at `t = u / (h + K)` with `s = -t < 1` and
  `log(1 + t) ≥ t - t²/2` for all `t ≥ 0`).
* `sitePermInvariant_kronecker_siteCountProj`, `symExtComp_kronecker_siteCountProj`: `SitePermInvariant`
  is a `ℂ`-subalgebra (`SitePermInvariant.one`, `.add`, `.smul`, `.mul`), and `symExtComp` is a
  unital `ℂ`-algebra homomorphism on it (`symExtComp_one`, `_add`, `_smul`, `_mul_of_left`, `_pow`);
  by `Polynomial.induction_on'` both commute with `Polynomial.aeval` applied to
  `1 ⊗ₖ siteSum m (vecMulVec z (star z))`, whose image is `1 ⊗ₖ dirCount m z`
  (`symExtComp_kronecker_siteSum`).
* `siteCountProj_eq_sum_siteProjWord`: for `hz : star z ⬝ᵥ z = 1`, `P = vecMulVec z (star z)` is
  a Hermitian idempotent; the `siteProjWord m z f` are pairwise orthogonal projections summing to `1`
  and satisfy `siteSum m P * siteProjWord m z f = (#{f = true} : ℂ) • siteProjWord m z f`, hence
  `siteCountProj m z K * siteProjWord m z f = (if #{f = true} = K then 1 else 0) • siteProjWord m z f`.
* `bellSites_le_countProj`: vacuous if `IsEmpty c`; else `h = card c ≥ 1`.  Pointwise in `g`,
  `(gaussY g)ᵀ - 1 ≤ (‖gaussD g‖ / h) • 1` (`norm_gaussD_transpose_eq`,
  `neg_smul_one_le_of_norm_le`).  Split on `‖gaussD g‖ ≤ 2(h + K₀ + u)` vs `>`: in the latter case
  `exists_mem_sphereNet_lt_abs_reQuad` finds `z ∈ sphereNet c` with `h + K₀ + u < gaussDirVar z g`,
  and AM–GM gives `‖gaussD g‖ ≤ (α/2) (gaussNormSq g)² + (2α)⁻¹ ∑_{z ∈ 𝒩} 1_{h + K₀ + u ≤ gaussDirVar z g}`
  (`norm_gaussD_le_gaussNormSq`).  Apply `gaussT_mono`, `gaussT_smul_const`, `gaussTs_gaussNormSq_sq_prod`,
  `gaussTs_indicator_gaussDirVar_le`, `survivor_bell_sum`, `symExtComp_kronecker_siteCountProj`,
  and pull back via `symExtComp_le_symExtComp_iff`.
* `bellSites_sub_le_countProj`: same argument on the Hermitian matrix `Δ(g) = (gaussD g)ᵀ - h • 1 - M`,
  using `reQuad (gaussD g)ᵀ z = gaussDirVar (star (ofLp z)) g`, `‖Δ(g)‖² ≤ 2 (gaussNormSq g)² + 2 (h + ‖M‖)²`,
  and `gaussTs_indicator_abs_gaussDirVar_sub_le`.
* `regBellSum_le_countProj`, `regBellSum_sub_le_countProj`: enumerate `S` by a bijection
  `p : Fin S.card ≃ S` (`Finset.equivFin`), lift `bellSites_le_countProj` / `bellSites_sub_le_countProj`
  through `LAppCountsAAux.lens_op_mono` for `centerSitesLens ℛ Y (Subtype.val ∘ p)`, identify the
  images of `1`, `M ⊗ 1`, `bellSites m`, and `1 ⊗ siteCountProj m z K` (`siteCountProj_eq_sum_siteProjWord`),
  and drop `ℛ.op1 Y 1 ≤ 1` (commuting with `regPresProj ℛ S` and `regCountProj ℛ S`).
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix QIT MeasureTheory

namespace Indefinite.LApp

noncomputable section

/-! ### Auxiliary helpers -/

namespace LAppCountsAAux

/-- A unit vector in `EuclideanSpace ℂ c` satisfies `star (ofLp z) ⬝ᵥ ofLp z = 1`. -/
theorem star_ofLp_dotProduct_ofLp_eq_one {c : Type*} [Fintype c] [DecidableEq c]
    {z : EuclideanSpace ℂ c} (hz : ‖z‖ = 1) :
    star (WithLp.ofLp z) ⬝ᵥ WithLp.ofLp z = 1 := by
  have h1 := ofReal_reQuad (Matrix.isHermitian_one (n := c) (α := ℂ)) z
  rw [reQuad_one, hz, one_pow, Complex.ofReal_one, Matrix.one_mulVec] at h1
  exact h1.symm

/-- The conjugate of a unit vector is a unit vector. -/
theorem star_star_dotProduct_star_eq_one {c : Type*} [Fintype c] {z : c → ℂ}
    (hz : star z ⬝ᵥ z = 1) : star (star z) ⬝ᵥ star z = 1 := by
  rwa [star_star, dotProduct_comm]

/-- The quadratic form of `(gaussD g)ᵀ` at `z` is `gaussDirVar (star (ofLp z)) g`. -/
theorem reQuad_gaussD_transpose {c : Type*} [Fintype c] (g : c × c → ℂ)
    (z : EuclideanSpace ℂ c) :
    reQuad (gaussD g)ᵀ z = gaussDirVar (star (WithLp.ofLp z)) g := by
  rw [reQuad_def, gaussDirVar, star_star]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The always-present trivial partial field valued in `PUnit` (for the base case `m = 0` of
`sitesLens`, since `QIT.TensorPower a 0 = PUnit`). -/
def unitLens {Ω : Type*} : TC.Lens Ω PUnit where
  get _ := some PUnit.unit
  set ω _ := ω

theorem unitLens_lawful {Ω : Type*} : (unitLens (Ω := Ω)).Lawful where
  get_set _ _ := rfl
  set_set _ _ _ := rfl
  set_get _ _ _ := rfl
  set_of_get_eq_none _ _ h := absurd h (by simp [unitLens])

theorem indep_unitLens {Ω V : Type*} (ℓ : TC.Lens Ω V) : ℓ.Indep unitLens where
  get_left_set_right _ _ := rfl
  get_right_set_left _ _ := rfl
  set_comm _ _ _ := rfl

theorem unitLens_op_one {Ω : Type*} [DecidableEq Ω] :
    (unitLens (Ω := Ω)).op (1 : Matrix PUnit PUnit ℂ) = 1 := by
  ext ω ω'
  by_cases h : ω = ω'
  · subst h
    simp [TC.Lens.op_apply, TC.Lens.link, unitLens]
  · simp [TC.Lens.op_apply, TC.Lens.link, unitLens, h]

/-- Every lawful lens operator `ℓ.op` preserves positive semidefiniteness. -/
theorem lens_op_posSemidef {Ω V : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype V] [DecidableEq V]
    {ℓ : TC.Lens Ω V} (hℓ : ℓ.Lawful) {A : Matrix V V ℂ} (hA : A.PosSemidef) :
    (ℓ.op A).PosSemidef := by
  have hR : (cfc Real.sqrt A)ᴴ * cfc Real.sqrt A = A := by
    rw [(TC.cfc_sqrt_posSemidef A).isHermitian.eq, TC.cfc_sqrt_mul_self hA]
  rw [← hR, TC.Lens.op_mul hℓ, ← TC.Lens.op_conjTranspose hℓ]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Every lawful lens operator `ℓ.op` is monotone in the Loewner order. -/
theorem lens_op_mono {Ω V : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype V] [DecidableEq V]
    {ℓ : TC.Lens Ω V} (hℓ : ℓ.Lawful) {A B : Matrix V V ℂ} (hAB : A ≤ B) :
    ℓ.op A ≤ ℓ.op B := by
  rw [Matrix.le_iff, ← TC.Lens.op_sub]
  exact lens_op_posSemidef hℓ (Matrix.le_iff.1 hAB)

private theorem norm_map_star_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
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

private theorem re_star_dotProduct_self' {n : Type*} [Fintype n] (w : n → ℂ) :
    (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem nonempty_of_unit' {c : Type*} [Fintype c] {z : c → ℂ} (hz : star z ⬝ᵥ z = 1) :
    Nonempty c := by
  by_contra h
  rw [not_nonempty_iff] at h
  simp [dotProduct, Finset.univ_eq_empty] at hz

private theorem one_kronecker_sum {Z X α : Type*} [Fintype Z] [DecidableEq Z] [Fintype X]
    [DecidableEq X] (s : Finset α) (F : α → Matrix X X ℂ) :
    (1 : Matrix Z Z ℂ) ⊗ₖ (∑ i ∈ s, F i) = ∑ i ∈ s, (1 : Matrix Z Z ℂ) ⊗ₖ F i := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [Matrix.kronecker_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem one_kronecker_sub' {Z X : Type*} [Fintype Z] [DecidableEq Z] [Fintype X]
    [DecidableEq X] (A B : Matrix X X ℂ) :
    (1 : Matrix Z Z ℂ) ⊗ₖ (A - B) = (1 : Matrix Z Z ℂ) ⊗ₖ A - (1 : Matrix Z Z ℂ) ⊗ₖ B := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [Matrix.kronecker_apply, Matrix.sub_apply, mul_sub]

private theorem isHermitian_transpose {n : Type*} {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    Aᵀ.IsHermitian := by
  ext i j
  have h := congrFun (congrFun hA.eq j) i
  simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h

private theorem gaussTs_ofReal_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ)
    (F : (ι → ℂ) → ℝ) : (gaussTs m (fun g : ι → ℂ => (F g : ℂ))).IsHermitian := by
  ext p p'
  rw [Matrix.conjTranspose_apply, gaussTs_apply, gaussTs_apply, Complex.star_def,
    ← integral_conj]
  congr 1
  funext g
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
  ring

private theorem gaussTsIntegrable_indicator_real {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ)
    {S : Set (ι → ℂ)} (hS : MeasurableSet S) :
    GaussTsIntegrable m (fun g => ((S.indicator (fun _ => (1 : ℝ)) g : ℝ) : ℂ)) := by
  refine gaussTsIntegrable_of_norm_le_poly (C := 1) (m := 0) ?_ fun g => ?_
  · exact (Complex.continuous_ofReal.measurable.comp
      (measurable_const.indicator hS)).aestronglyMeasurable
  · rw [pow_zero, mul_one, Complex.norm_real]
    by_cases hg : g ∈ S <;> simp [hg]

private theorem log_one_add_ge {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
  let f : ℝ → ℝ := fun x => Real.log (1 + x) - (x - x ^ 2 / 2)
  have hderiv : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (x ^ 2 / (1 + x)) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith
    have hdl : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log h1x
    have hdq : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - x) x := by
      have hd1 : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id x
      have hd2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
        simpa [mul_div_cancel_left₀] using (hasDerivAt_pow 2 x).div_const 2
      exact hd1.sub hd2
    refine (hdl.sub hdq).congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      rw [(hderiv x hx0).deriv]
      positivity
  have h0 := hmono Set.self_mem_Ici ht ht
  dsimp [f] at h0
  norm_num at h0
  linarith

private theorem gamma_lower_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} {a M : ℝ} (ha : 0 < a)
    (hint : ∀ s : ℝ, s ≤ 0 → Integrable (fun ω => Real.exp (s * X ω)) μ)
    (hmgf : ∀ s : ℝ, s ≤ 0 → ProbabilityTheory.mgf X μ s ≤ M * (1 - s) ^ (-a))
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | X ω ≤ a - u} ≤ M * Real.exp (-(u ^ 2 / (2 * (a + u)))) := by
  have hM : 0 ≤ M := by
    have h0 := hmgf 0 le_rfl
    rw [ProbabilityTheory.mgf_zero', sub_zero, Real.one_rpow, mul_one] at h0
    exact measureReal_nonneg.trans h0
  let t : ℝ := u / a
  have ht0 : 0 ≤ t := div_nonneg hu ha.le
  have hnt : -t ≤ 0 := neg_nonpos.mpr ht0
  have hpos : 0 < 1 + t := by linarith
  have hset : {ω | X ω ≤ a - u} = {ω | -(a - u) ≤ (-X) ω} := by
    ext ω; simp only [Set.mem_setOf_eq, Pi.neg_apply, neg_le_neg_iff]
  have hint' : Integrable (fun ω => Real.exp (t * (-X) ω)) μ := by
    simpa only [Pi.neg_apply, mul_neg, neg_mul] using hint (-t) hnt
  have hmgf' : ProbabilityTheory.mgf (-X) μ t = ProbabilityTheory.mgf X μ (-t) := by
    unfold ProbabilityTheory.mgf
    congr 1; funext ω; simp only [Pi.neg_apply, mul_neg, neg_mul]
  have hrpow : (1 - -t) ^ (-a) = Real.exp (-(a * Real.log (1 + t))) := by
    rw [sub_neg_eq_add, Real.rpow_def_of_pos hpos]
    congr 1; ring
  have hexp_le : -t * (-(a - u)) + -(a * Real.log (1 + t)) ≤ -(u ^ 2 / (2 * (a + u))) := by
    have hlog := mul_le_mul_of_nonneg_left (log_one_add_ge ht0) ha.le
    have h1 : -t * (-(a - u)) + -(a * Real.log (1 + t)) ≤ -(u ^ 2 / (2 * a)) := by
      calc -t * (-(a - u)) + -(a * Real.log (1 + t))
          ≤ -t * (-(a - u)) + -(a * (t - t ^ 2 / 2)) := by linarith
        _ = -(u ^ 2 / (2 * a)) := by dsimp [t]; field_simp; ring
    have h2 : u ^ 2 / (2 * (a + u)) ≤ u ^ 2 / (2 * a) :=
      div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith)
    linarith
  calc μ.real {ω | X ω ≤ a - u}
      = μ.real {ω | -(a - u) ≤ (-X) ω} := by rw [hset]
    _ ≤ Real.exp (-t * (-(a - u))) * ProbabilityTheory.mgf (-X) μ t :=
        ProbabilityTheory.measure_ge_le_exp_mul_mgf (-(a - u)) ht0 hint'
    _ = Real.exp (-t * (-(a - u))) * ProbabilityTheory.mgf X μ (-t) := by rw [hmgf']
    _ ≤ Real.exp (-t * (-(a - u))) * (M * (1 - -t) ^ (-a)) :=
        mul_le_mul_of_nonneg_left (hmgf (-t) hnt) (Real.exp_pos _).le
    _ = M * Real.exp (-t * (-(a - u)) + -(a * Real.log (1 + t))) := by
        rw [hrpow, Real.exp_add]; ring
    _ ≤ M * Real.exp (-(u ^ 2 / (2 * (a + u)))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hM

private theorem kronecker_one_pow {Z X : Type*} [Fintype Z] [DecidableEq Z] [Fintype X]
    [DecidableEq X] (B : Matrix X X ℂ) (n : ℕ) :
    ((1 : Matrix Z Z ℂ) ⊗ₖ B) ^ n = (1 : Matrix Z Z ℂ) ⊗ₖ (B ^ n) := by
  induction n with
  | zero => simp only [pow_zero, Matrix.one_kronecker_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

private theorem aeval_one_kronecker {Z X : Type*} [Fintype Z] [DecidableEq Z] [Fintype X]
    [DecidableEq X] (B : Matrix X X ℂ) (q : Polynomial ℂ) :
    Polynomial.aeval ((1 : Matrix Z Z ℂ) ⊗ₖ B) q =
      (1 : Matrix Z Z ℂ) ⊗ₖ Polynomial.aeval B q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Matrix.kronecker_add]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, kronecker_one_pow, Matrix.kronecker_smul]

private theorem sitePermInvariant_aeval {Z ι : Type*} [Fintype Z] [DecidableEq Z] [Fintype ι]
    [DecidableEq ι] {m : ℕ} {A : Matrix (Z × QIT.TensorPower ι m) (Z × QIT.TensorPower ι m) ℂ}
    (hA : SitePermInvariant A) (q : Polynomial ℂ) :
    SitePermInvariant (Polynomial.aeval A q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact SitePermInvariant.smul r (hA.pow n)

private theorem symExtComp_aeval {Z ι : Type*} [Fintype Z] [DecidableEq Z] [Fintype ι]
    [DecidableEq ι] {m : ℕ} {A : Matrix (Z × QIT.TensorPower ι m) (Z × QIT.TensorPower ι m) ℂ}
    (hA : SitePermInvariant A) (q : Polynomial ℂ) :
    symExtComp (Polynomial.aeval A q) = Polynomial.aeval (symExtComp A) q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, symExtComp_add, hp, hq]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [symExtComp_smul, symExtComp_pow hA n]

private theorem one_kronecker_le_one_kronecker {Z X : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype X] [DecidableEq X] {A B : Matrix X X ℂ} (hAB : A ≤ B) :
    (1 : Matrix Z Z ℂ) ⊗ₖ A ≤ (1 : Matrix Z Z ℂ) ⊗ₖ B := by
  rw [Matrix.le_iff, ← one_kronecker_sub']
  exact Matrix.PosSemidef.one.kronecker (Matrix.le_iff.1 hAB)

private theorem re_quad_punit_kronecker {X : Type*} [Fintype X] [DecidableEq X]
    (M : Matrix X X ℂ) (ξ : X → ℂ) :
    (star (fun p : PUnit × X => ξ p.2) ⬝ᵥ (((1 : Matrix PUnit PUnit ℂ) ⊗ₖ M) *ᵥ
        (fun p : PUnit × X => ξ p.2))).re =
      (star ξ ⬝ᵥ (M *ᵥ ξ)).re := by
  congr 1
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.univ_punit,
    Finset.sum_singleton, Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul]
  rfl

private theorem gaussTIntegrable_real_smul_one {c : Type*} [Fintype c] [DecidableEq c] (m : ℕ)
    {F : (c × c → ℂ) → ℝ} (hF : GaussTsIntegrable m (fun g => (F g : ℂ))) :
    GaussTIntegrable m (fun g : c × c → ℂ => (F g : ℂ) • (1 : Matrix c c ℂ)) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    simpa [Matrix.smul_apply, Matrix.one_apply_eq] using hF
  · simpa [Matrix.smul_apply, Matrix.one_apply_ne hij] using gaussTsIntegrable_const m (0 : ℂ)

private theorem gaussT_real_smul_one {c : Type*} [Fintype c] [DecidableEq c] (m : ℕ)
    (F : (c × c → ℂ) → ℝ) :
    gaussT m (fun g : c × c → ℂ => (F g : ℂ) • (1 : Matrix c c ℂ)) =
      (1 : Matrix c c ℂ) ⊗ₖ gaussTs m (fun g => (F g : ℂ)) :=
  gaussT_smul_const m (fun g => (F g : ℂ)) (1 : Matrix c c ℂ)

private theorem gaussNormSq_eq_gaussQuad_one {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℂ) :
    ((gaussNormSq g : ℝ) : ℂ) = gaussQuad 1 g := by
  rw [gaussNormSq, gaussQuad, Matrix.one_mulVec, dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private theorem gaussTsIntegrable_gaussNormSq_sq {c : Type*} [Fintype c] [DecidableEq c] (m : ℕ) :
    GaussTsIntegrable m (fun g : c × c → ℂ => ((gaussNormSq g ^ 2 : ℝ) : ℂ)) := by
  have h : (fun g : c × c → ℂ => ((gaussNormSq g ^ 2 : ℝ) : ℂ)) =
      fun g => gaussQuad 1 g * gaussQuad 1 g := by
    funext g
    rw [Complex.ofReal_pow, sq, gaussNormSq_eq_gaussQuad_one]
  rw [h]
  exact gaussTsIntegrable_gaussQuad_mul m 1 1

end LAppCountsAAux

/-! ### Gaussian second moment, plan-named identities, and directional indicator bounds -/

section GaussBounds

variable {ι c : Type*} [Fintype ι] [DecidableEq ι] [Fintype c] [DecidableEq c]

/-- **Second moment of `‖g‖²` under `𝒯`**: `𝒯(‖g‖⁴) = (|ι| + m)(|ι| + m + 1) I` (from
`LAppGaussMomentsA.gaussTs_gaussQuad_mul` at `A = B = 1`). -/
theorem gaussTs_gaussNormSq_sq (m : ℕ) :
    gaussTs m (fun g : ι → ℂ => ((gaussNormSq g ^ 2 : ℝ) : ℂ)) =
      ((((Fintype.card ι + m : ℕ) * (Fintype.card ι + m + 1) : ℕ) : ℝ) : ℂ) • 1 := by
  have hfun : (fun g : ι → ℂ => ((gaussNormSq g ^ 2 : ℝ) : ℂ)) =
      fun g => gaussQuad 1 g * gaussQuad 1 g := by
    funext g
    rw [Complex.ofReal_pow, sq, LAppCountsAAux.gaussNormSq_eq_gaussQuad_one]
  have h1 : gaussTs m (gaussQuad (1 : Matrix ι ι ℂ)) =
      ((Fintype.card ι + m : ℕ) : ℂ) • 1 := by
    rw [gaussTs_gaussQuad, Matrix.trace_one, symOneBody_one, ← add_smul, Nat.cast_add]
  rw [hfun, gaussTs_gaussQuad_mul, Matrix.mul_one, h1, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul, ← add_smul]
  congr 1
  push_cast
  ring

/-- Specialization of `gaussTs_gaussNormSq_sq` to `ι = c × c` (`‖g‖² = Tr D`):
`𝒯((Tr D)²) = (h² + m)(h² + m + 1) I`. -/
theorem gaussTs_gaussNormSq_sq_prod (m : ℕ) :
    gaussTs m (fun g : c × c → ℂ => ((gaussNormSq g ^ 2 : ℝ) : ℂ)) =
      ((((Fintype.card c ^ 2 + m : ℕ) * (Fintype.card c ^ 2 + m + 1) : ℕ) : ℝ) : ℂ) • 1 := by
  simpa only [Fintype.card_prod, sq] using gaussTs_gaussNormSq_sq (ι := c × c) m

/-- For `D = g g†`, `‖D‖ ≤ Tr D = ‖g‖²`. -/
theorem norm_gaussD_le_gaussNormSq (g : c × c → ℂ) : ‖gaussD g‖ ≤ gaussNormSq g := by
  rcases isEmpty_or_nonempty c with hc | hc
  · have h0 : gaussD g = 0 := by ext i; exact isEmptyElim i
    rw [h0, norm_zero]
    exact gaussNormSq_nonneg g
  · obtain ⟨x, hx, hxq⟩ := exists_unit_abs_reQuad_eq_norm (gaussD_posSemidef g).isHermitian
    rw [← hxq, abs_of_nonneg (reQuad_nonneg (gaussD_posSemidef g) x), reQuad_def]
    exact gaussDirVar_le_gaussNormSq (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one hx) g

/-- Transposition preserves the operator norm of `D = g g†`. -/
theorem norm_gaussD_transpose_eq (g : c × c → ℂ) : ‖(gaussD g)ᵀ‖ = ‖gaussD g‖ := by
  have hT : (gaussD g)ᵀ = (gaussD g).map star := by
    ext i j
    have h := congrFun (congrFun (gaussD_posSemidef g).isHermitian.eq j) i
    simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply] using h.symm
  refine le_antisymm ?_ ?_
  · rw [hT]; exact LAppCountsAAux.norm_map_star_le (gaussD g)
  · have hT2 : gaussD g = ((gaussD g)ᵀ).map star := by
      rw [hT]; ext i j; simp [Matrix.map_apply]
    conv_lhs => rw [hT2]
    exact LAppCountsAAux.norm_map_star_le (gaussD g)ᵀ

/-- **`survivor_bell_sum`** (plan §5.4, `[H13]` (1)): the compression of the single-site Bell sum
`bellSites m` to the symmetric extension is `𝒯(Dᵀ/h - I) = 𝒯(Yᵀ - I)`. -/
theorem survivor_bell_sum (m : ℕ) :
    symExtComp (bellSites (c := c) m) = gaussT m (fun g : c × c → ℂ => (gaussY g)ᵀ - 1) := by
  rw [symExtComp_bellSites, gaussT_Yt_sub_one]

/-- **`gamma_mgf_counts`** (plan §5.4, `[H12]`): for a unit direction `z` and `s < 1`,
`𝒯(e^{s z†Dz}) = ∑_{K ≤ m} (1 - s)^{-(h + K)} P_K^{(z)}`. -/
theorem gamma_mgf_counts (m : ℕ) {z : c → ℂ} (hz : star z ⬝ᵥ z = 1) {s : ℝ} (hs : s < 1) :
    gaussTs m (fun g : c × c → ℂ => (Real.exp (s * gaussDirVar z g) : ℂ)) =
      ∑ K ∈ Finset.range (m + 1),
        (((1 - s) ^ (-((Fintype.card c : ℝ) + K)) : ℝ) : ℂ) • countProj m z K :=
  gaussTs_exp_direction m hz hs

open Classical in
/-- **One-sided directional indicator bound on `Sym^m(ℂ^c ⊗ ℂ^c)`** (`[H13]` (4)):
`𝒯(1_{h + K₀ + u ≤ z†Dz}) ⪯ ∑_{K > K₀} P_K^{(z)} + exp(-u² / (2(h + K₀ + u))) I`. -/
theorem gaussTs_indicator_gaussDirVar_le (m : ℕ) {z : c → ℂ} (hz : star z ⬝ᵥ z = 1)
    (K₀ : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    gaussTs m (fun g : c × c → ℂ =>
        if (Fintype.card c : ℝ) + K₀ + u ≤ gaussDirVar z g then (1 : ℂ) else 0) ≤
      (∑ K ∈ (Finset.range (m + 1)).filter (fun K => K₀ < K), countProj m z K) +
        ((Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + K₀ + u)))) : ℝ) : ℂ) • 1 := by
  let S : Set (c × c → ℂ) := {g | (Fintype.card c : ℝ) + K₀ + u ≤ gaussDirVar z g}
  let F : (c × c → ℂ) → ℝ := S.indicator fun _ => (1 : ℝ)
  have hS : MeasurableSet S := measurableSet_le measurable_const (continuous_gaussDirVar z).measurable
  have hFeq : (fun g : c × c → ℂ =>
      if (Fintype.card c : ℝ) + K₀ + u ≤ gaussDirVar z g then (1 : ℂ) else 0) =
      fun g => (F g : ℂ) := by
    funext g; dsimp [F, S]; by_cases hg : (Fintype.card c : ℝ) + K₀ + u ≤ gaussDirVar z g <;> simp [hg]
  have hFint : GaussTsIntegrable m (fun g => (F g : ℂ)) :=
    LAppCountsAAux.gaussTsIntegrable_indicator_real m hS
  have hLH : (gaussTs m (fun g => (F g : ℂ))).IsHermitian :=
    LAppCountsAAux.gaussTs_ofReal_isHermitian m F
  have hRH : ((∑ K ∈ (Finset.range (m + 1)).filter (fun K => K₀ < K), countProj m z K) +
      ((Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + K₀ + u)))) : ℝ) : ℂ) • 1).IsHermitian := by
    refine Matrix.IsHermitian.add ?_ ?_
    · show (∑ K ∈ _, countProj m z K)ᴴ = _
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun K _ => (countProj_isHermitian m hz K).eq
    · show (_ • (1 : Matrix _ _ ℂ))ᴴ = _
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  rw [hFeq, Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hRH.sub hLH) fun ξ => ?_
  let ξ' : PUnit.{1} × TensorPowerProfile (c × c) m → ℂ := fun p => ξ p.2
  have hquad : ∀ M : Matrix (TensorPowerProfile (c × c) m) (TensorPowerProfile (c × c) m) ℂ,
      (star ξ' ⬝ᵥ (((1 : Matrix PUnit.{1} PUnit.{1} ℂ) ⊗ₖ M) *ᵥ ξ')).re = (star ξ ⬝ᵥ (M *ᵥ ξ)).re :=
    fun M => LAppCountsAAux.re_quad_punit_kronecker M ξ
  have hLval : (star ξ ⬝ᵥ (gaussTs m (fun g => (F g : ℂ)) *ᵥ ξ)).re = (gaussNu m ξ').real S := by
    rw [← hquad, ← integral_gaussNu_eq_inner m ξ' hFint]
    exact integral_indicator_one hS
  have hcw : ∀ K, countWeight m z K ξ' = (star ξ ⬝ᵥ (countProj m z K *ᵥ ξ)).re := fun K => by
    have h := congrArg Complex.re (countWeight_eq_inner m hz K ξ')
    rw [Complex.ofReal_re, hquad] at h
    exact h
  have hnorm : ∑ i, ‖ξ' i‖ ^ 2 = (star ξ ⬝ᵥ ξ).re := by
    rw [LAppCountsAAux.re_star_dotProduct_self', Fintype.sum_prod_type, Fintype.univ_punit,
      Finset.sum_singleton]
  have htail : (star ξ ⬝ᵥ (gaussTs m (fun g => (F g : ℂ)) *ᵥ ξ)).re ≤
      (star ξ ⬝ᵥ (((∑ K ∈ (Finset.range (m + 1)).filter (fun K => K₀ < K), countProj m z K) +
        ((Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + K₀ + u)))) : ℝ) : ℂ) • 1) *ᵥ ξ)).re := by
    rw [hLval]
    refine (direction_tail m hz K₀ ξ' hu).trans_eq ?_
    simp_rw [hcw, hnorm]
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.sum_mulVec, dotProduct_sum,
      Complex.re_sum, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul, mul_comm]
  have hre : 0 ≤ (star ξ ⬝ᵥ ((((∑ K ∈ (Finset.range (m + 1)).filter (fun K => K₀ < K),
        countProj m z K) +
      ((Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + K₀ + u)))) : ℝ) : ℂ) • 1) -
      gaussTs m (fun g => (F g : ℂ))) *ᵥ ξ)).re := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    linarith
  rw [← ofReal_reQuad (hRH.sub hLH) (WithLp.toLp 2 ξ)]
  exact Complex.zero_le_real.mpr hre

open Classical in
/-- **Two-sided directional indicator bound on `Sym^m(ℂ^c ⊗ ℂ^c)`** (for `LAppUncorrected`,
`[H14]` (2)): for any real center `r`, slack `d ≥ 0`, and gamma deviation `u ≥ 0`,
`𝒯(1_{d + u ≤ |z†Dz - (h + r)|}) ⪯ ∑_{|K - r| > d} P_K^{(z)} + 2 exp(-u² / (2(h + m + u))) I`. -/
theorem gaussTs_indicator_abs_gaussDirVar_sub_le (m : ℕ) {z : c → ℂ} (hz : star z ⬝ᵥ z = 1)
    (r : ℝ) {d u : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) :
    gaussTs m (fun g : c × c → ℂ =>
        if d + u ≤ |gaussDirVar z g - ((Fintype.card c : ℝ) + r)| then (1 : ℂ) else 0) ≤
      (∑ K ∈ (Finset.range (m + 1)).filter (fun K : ℕ => d < |(K : ℝ) - r|), countProj m z K) +
        ((2 * Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + m + u)))) : ℝ) : ℂ) • 1 := by
  haveI : Nonempty c := LAppCountsAAux.nonempty_of_unit' hz
  let B : Set ℝ := {x | d + u ≤ |x - ((Fintype.card c : ℝ) + r)|}
  let S : Set (c × c → ℂ) := gaussDirVar z ⁻¹' B
  let F : (c × c → ℂ) → ℝ := S.indicator fun _ => (1 : ℝ)
  have hB : MeasurableSet B := measurableSet_le measurable_const
    (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
  have hmeasD : Measurable (gaussDirVar z) := (continuous_gaussDirVar z).measurable
  have hS : MeasurableSet S := hmeasD hB
  have hFeq : (fun g : c × c → ℂ =>
      if d + u ≤ |gaussDirVar z g - ((Fintype.card c : ℝ) + r)| then (1 : ℂ) else 0) =
      fun g => (F g : ℂ) := by
    funext g; dsimp [F, S, B]
    by_cases hg : d + u ≤ |gaussDirVar z g - ((Fintype.card c : ℝ) + r)| <;> simp [hg]
  have hFint : GaussTsIntegrable m (fun g => (F g : ℂ)) :=
    LAppCountsAAux.gaussTsIntegrable_indicator_real m hS
  have hLH : (gaussTs m (fun g => (F g : ℂ))).IsHermitian :=
    LAppCountsAAux.gaussTs_ofReal_isHermitian m F
  have hRH : ((∑ K ∈ (Finset.range (m + 1)).filter (fun K : ℕ => d < |(K : ℝ) - r|),
        countProj m z K) +
      ((2 * Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + m + u)))) : ℝ) : ℂ) • 1).IsHermitian := by
    refine Matrix.IsHermitian.add ?_ ?_
    · show (∑ K ∈ _, countProj m z K)ᴴ = _
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun K _ => (countProj_isHermitian m hz K).eq
    · show (_ • (1 : Matrix _ _ ℂ))ᴴ = _
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  rw [hFeq, Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hRH.sub hLH) fun ξ => ?_
  let ξ' : PUnit.{1} × TensorPowerProfile (c × c) m → ℂ := fun p => ξ p.2
  have hquad : ∀ M : Matrix (TensorPowerProfile (c × c) m) (TensorPowerProfile (c × c) m) ℂ,
      (star ξ' ⬝ᵥ (((1 : Matrix PUnit.{1} PUnit.{1} ℂ) ⊗ₖ M) *ᵥ ξ')).re = (star ξ ⬝ᵥ (M *ᵥ ξ)).re :=
    fun M => LAppCountsAAux.re_quad_punit_kronecker M ξ
  have hLval : (star ξ ⬝ᵥ (gaussTs m (fun g => (F g : ℂ)) *ᵥ ξ)).re = (gaussNu m ξ').real S := by
    rw [← hquad, ← integral_gaussNu_eq_inner m ξ' hFint]
    exact integral_indicator_one hS
  have hsplit : (gaussNu m ξ').real S =
      ∑ K ∈ Finset.range (m + 1), (gaussNu m (sectorVec m z K ξ')).real S := by
    have hmap := congrArg (fun μ : Measure ℝ => μ B) (map_gaussDirVar_gaussNu m hz ξ')
    dsimp only at hmap
    rw [Measure.map_apply hmeasD hB, Measure.coe_finsetSum, Finset.sum_apply] at hmap
    simp_rw [Measure.map_apply hmeasD hB] at hmap
    rw [measureReal_def, hmap, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    rfl
  have hnu_tail : (gaussNu m ξ').real S ≤
      ∑ K ∈ (Finset.range (m + 1)).filter (fun K : ℕ => d < |(K : ℝ) - r|),
        countWeight m z K ξ' +
      (∑ i, ‖ξ' i‖ ^ 2) * (2 * Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + m + u))))) := by
    rw [hsplit, ← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1))
      (fun K : ℕ => d < |(K : ℝ) - r|)]
    refine add_le_add ?_ ?_
    · exact Finset.sum_le_sum fun K _ =>
        (measureReal_mono (Set.subset_univ _)).trans_eq (gaussNu_sectorVec_real_univ m z K ξ')
    · have hterm : ∀ K ∈ (Finset.range (m + 1)).filter (fun K : ℕ => ¬ d < |(K : ℝ) - r|),
          (gaussNu m (sectorVec m z K ξ')).real S ≤
            countWeight m z K ξ' *
              (2 * Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + m + u))))) := by
        intro K hK
        have hKmem := Finset.mem_filter.mp hK
        have hKm : (K : ℝ) ≤ m := by
          exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hKmem.1)
        have hKr : |(K : ℝ) - r| ≤ d := not_lt.mp hKmem.2
        have ha : (0 : ℝ) < (Fintype.card c : ℝ) + K := by
          have hc : 0 < Fintype.card c := Fintype.card_pos
          positivity
        have hsub : S ⊆ {g | (Fintype.card c : ℝ) + K + u ≤ gaussDirVar z g} ∪
            {g | gaussDirVar z g ≤ (Fintype.card c : ℝ) + K - u} := by
          intro g hg
          change d + u ≤ |gaussDirVar z g - ((Fintype.card c : ℝ) + r)| at hg
          have htri : |gaussDirVar z g - ((Fintype.card c : ℝ) + r)| ≤
              |gaussDirVar z g - ((Fintype.card c : ℝ) + K)| + |(K : ℝ) - r| := by
            have heq : gaussDirVar z g - ((Fintype.card c : ℝ) + r) =
                (gaussDirVar z g - ((Fintype.card c : ℝ) + K)) + ((K : ℝ) - r) := by ring
            rw [heq]; exact abs_add_le _ _
          have hu' : u ≤ |gaussDirVar z g - ((Fintype.card c : ℝ) + K)| := by linarith
          rcases le_or_gt 0 (gaussDirVar z g - ((Fintype.card c : ℝ) + K)) with hpos | hneg
          · left; rw [abs_of_nonneg hpos] at hu'; simp only [Set.mem_setOf_eq]; linarith
          · right; rw [abs_of_neg hneg] at hu'; simp only [Set.mem_setOf_eq]; linarith
        have hup : (gaussNu m (sectorVec m z K ξ')).real
            {g | (Fintype.card c : ℝ) + K + u ≤ gaussDirVar z g} ≤
            countWeight m z K ξ' *
              Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + K + u)))) :=
          LAppGaussMGFAux.gamma_upper_tail ha
            (fun s _ hs1 => integrable_exp_gaussDirVar m hz hs1 (sectorVec m z K ξ'))
            (fun s _ hs1 => (mgf_gaussDirVar_sector m hz hs1 K ξ').le) hu
        have hlo : (gaussNu m (sectorVec m z K ξ')).real
            {g | gaussDirVar z g ≤ (Fintype.card c : ℝ) + K - u} ≤
            countWeight m z K ξ' *
              Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + K + u)))) :=
          LAppCountsAAux.gamma_lower_tail ha
            (fun s hs0 => integrable_exp_gaussDirVar m hz (by linarith) (sectorVec m z K ξ'))
            (fun s hs0 => (mgf_gaussDirVar_sector m hz (by linarith) K ξ').le) hu
        have hexp : Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + K + u)))) ≤
            Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + m + u)))) := by
          refine Real.exp_le_exp.mpr (neg_le_neg ?_)
          exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith)
        calc (gaussNu m (sectorVec m z K ξ')).real S
            ≤ (gaussNu m (sectorVec m z K ξ')).real
                ({g | (Fintype.card c : ℝ) + K + u ≤ gaussDirVar z g} ∪
                 {g | gaussDirVar z g ≤ (Fintype.card c : ℝ) + K - u}) := measureReal_mono hsub
          _ ≤ (gaussNu m (sectorVec m z K ξ')).real
                {g | (Fintype.card c : ℝ) + K + u ≤ gaussDirVar z g} +
              (gaussNu m (sectorVec m z K ξ')).real
                {g | gaussDirVar z g ≤ (Fintype.card c : ℝ) + K - u} := measureReal_union_le _ _
          _ ≤ countWeight m z K ξ' *
                (2 * Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + K + u))))) := by linarith
          _ ≤ countWeight m z K ξ' *
                (2 * Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + m + u))))) :=
              mul_le_mul_of_nonneg_left (by linarith) (countWeight_nonneg m z K ξ')
      calc ∑ K ∈ (Finset.range (m + 1)).filter (fun K : ℕ => ¬ d < |(K : ℝ) - r|),
              (gaussNu m (sectorVec m z K ξ')).real S
          ≤ ∑ K ∈ (Finset.range (m + 1)).filter (fun K : ℕ => ¬ d < |(K : ℝ) - r|),
              countWeight m z K ξ' *
                (2 * Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + m + u))))) :=
            Finset.sum_le_sum hterm
        _ = (∑ K ∈ (Finset.range (m + 1)).filter (fun K : ℕ => ¬ d < |(K : ℝ) - r|),
              countWeight m z K ξ') *
              (2 * Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + m + u))))) := by
            rw [← Finset.sum_mul]
        _ ≤ (∑ K ∈ Finset.range (m + 1), countWeight m z K ξ') *
              (2 * Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + m + u))))) :=
            mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => countWeight_nonneg m z _ ξ') (by positivity)
        _ = (∑ i, ‖ξ' i‖ ^ 2) *
              (2 * Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + m + u))))) := by
            rw [sum_countWeight m hz ξ']
  have hcw : ∀ K, countWeight m z K ξ' = (star ξ ⬝ᵥ (countProj m z K *ᵥ ξ)).re := fun K => by
    have h := congrArg Complex.re (countWeight_eq_inner m hz K ξ')
    rw [Complex.ofReal_re, hquad] at h
    exact h
  have hnorm : ∑ i, ‖ξ' i‖ ^ 2 = (star ξ ⬝ᵥ ξ).re := by
    rw [LAppCountsAAux.re_star_dotProduct_self', Fintype.sum_prod_type, Fintype.univ_punit,
      Finset.sum_singleton]
  have htail : (star ξ ⬝ᵥ (gaussTs m (fun g => (F g : ℂ)) *ᵥ ξ)).re ≤
      (star ξ ⬝ᵥ (((∑ K ∈ (Finset.range (m + 1)).filter (fun K : ℕ => d < |(K : ℝ) - r|),
          countProj m z K) +
        ((2 * Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + m + u)))) : ℝ) : ℂ) • 1) *ᵥ ξ)).re := by
    rw [hLval]
    refine hnu_tail.trans_eq ?_
    simp_rw [hcw, hnorm]
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.sum_mulVec, dotProduct_sum,
      Complex.re_sum, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul, mul_comm]
  have hre : 0 ≤ (star ξ ⬝ᵥ ((((∑ K ∈ (Finset.range (m + 1)).filter
        (fun K : ℕ => d < |(K : ℝ) - r|), countProj m z K) +
      ((2 * Real.exp (-(u ^ 2 / (2 * ((Fintype.card c : ℝ) + m + u)))) : ℝ) : ℂ) • 1) -
      gaussTs m (fun g => (F g : ℂ))) *ᵥ ξ)).re := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    linarith
  rw [← ofReal_reQuad (hRH.sub hLH) (WithLp.toLp 2 ξ)]
  exact Complex.zero_le_real.mpr hre

end GaussBounds

/-! ### Site count projections and Bell-sum operator inequalities on `ℂ^c ⊗ (ℂ^c)^{⊗m}` -/

section SiteBellBounds

variable {Z c : Type*} [Fintype Z] [DecidableEq Z] [Fintype c] [DecidableEq c]

/-- Product across the `m` sites of `|z⟩⟨z|` (on `true`) and `1 - |z⟩⟨z|` (on `false`). -/
def siteProjWord (m : ℕ) (z : c → ℂ) (f : Fin m → Bool) :
    Matrix (QIT.TensorPower c m) (QIT.TensorPower c m) ℂ :=
  Matrix.of fun w w' =>
    ∏ t : Fin m,
      (if f t then Matrix.vecMulVec z (star z) else 1 - Matrix.vecMulVec z (star z))
        (QIT.tensorPowerEquiv m w t) (QIT.tensorPowerEquiv m w' t)

/-- The site-level count projection `P_K^{(z)}` on `(ℂ^c)^{⊗m}`: the Lagrange basis polynomial at
`K` evaluated on the one-body number operator `siteSum m |z⟩⟨z|`. -/
def siteCountProj (m : ℕ) (z : c → ℂ) (K : ℕ) :
    Matrix (QIT.TensorPower c m) (QIT.TensorPower c m) ℂ :=
  Polynomial.aeval (siteSum m (Matrix.vecMulVec z (star z)))
    (Lagrange.basis (Finset.range (m + 1)) (fun j : ℕ => (j : ℂ)) K)

/-- `1 ⊗ siteCountProj m z K` is site-permutation invariant. -/
theorem sitePermInvariant_kronecker_siteCountProj (m : ℕ) (z : c → ℂ) (K : ℕ) :
    SitePermInvariant ((1 : Matrix Z Z ℂ) ⊗ₖ siteCountProj m z K) := by
  rw [siteCountProj, ← LAppCountsAAux.aeval_one_kronecker]
  exact LAppCountsAAux.sitePermInvariant_aeval
    (sitePermInvariant_kronecker_siteSum (1 : Matrix Z Z ℂ) (Matrix.vecMulVec z (star z))) _

/-- The compression of `1 ⊗ siteCountProj m z K` to the symmetric extension is
`1 ⊗ countProj m z K`. -/
theorem symExtComp_kronecker_siteCountProj (m : ℕ) (z : c → ℂ) (K : ℕ) :
    symExtComp ((1 : Matrix Z Z ℂ) ⊗ₖ siteCountProj m z K) =
      (1 : Matrix Z Z ℂ) ⊗ₖ countProj m z K := by
  have hinv : SitePermInvariant
      ((1 : Matrix Z Z ℂ) ⊗ₖ siteSum m (Matrix.vecMulVec z (star z))) :=
    sitePermInvariant_kronecker_siteSum (1 : Matrix Z Z ℂ) (Matrix.vecMulVec z (star z))
  rw [siteCountProj, ← LAppCountsAAux.aeval_one_kronecker,
    LAppCountsAAux.symExtComp_aeval hinv,
    symExtComp_kronecker_siteSum,
    LAppCountsAAux.aeval_one_kronecker]
  rfl

/-- For a unit vector `z`, `siteCountProj m z K` is the sum of `siteProjWord m z f` over all
Boolean strings `f : Fin m → Bool` of Hamming weight `K`. -/
theorem siteCountProj_eq_sum_siteProjWord (m : ℕ) {z : c → ℂ} (hz : star z ⬝ᵥ z = 1) (K : ℕ) :
    siteCountProj m z K =
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → Bool =>
          (Finset.univ.filter (fun t : Fin m => f t = true)).card = K),
        siteProjWord m z f := by
  let P : Matrix c c ℂ := Matrix.vecMulVec z (star z)
  have hPP : P * P = P := by dsimp [P]; rw [Matrix.vecMulVec_mul_vecMulVec, hz, one_smul]
  let Q : Bool → Matrix c c ℂ := fun b => if b then P else 1 - P
  have hPQ : ∀ b, P * Q b = (if b then (1 : ℂ) else 0) • Q b := by
    intro b; cases b <;> simp only [Q, ↓reduceIte, Bool.false_eq_true, one_smul, zero_smul,
      Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
  have hsumQ : Q true + Q false = 1 := by simp [Q]
  have hsumW : ∑ f : Fin m → Bool, siteProjWord m z f = 1 := by
    ext w w'
    rw [Matrix.sum_apply]
    have hprod : ∑ f : Fin m → Bool, siteProjWord m z f w w' =
        ∏ t : Fin m, (∑ b : Bool, Q b (QIT.tensorPowerEquiv m w t) (QIT.tensorPowerEquiv m w' t)) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      dsimp only [siteProjWord, Matrix.of_apply, Q, P]
    rw [hprod]
    have hfac : ∀ t : Fin m,
        ∑ b : Bool, Q b (QIT.tensorPowerEquiv m w t) (QIT.tensorPowerEquiv m w' t) =
          (1 : Matrix c c ℂ) (QIT.tensorPowerEquiv m w t) (QIT.tensorPowerEquiv m w' t) := fun t => by
      have h := congrFun (congrFun hsumQ (QIT.tensorPowerEquiv m w t)) (QIT.tensorPowerEquiv m w' t)
      simpa [Fintype.sum_bool, Matrix.add_apply] using h
    simp_rw [hfac]
    by_cases hww : w = w'
    · subst hww; simp [Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne hww]
      have hex : ∃ t : Fin m, QIT.tensorPowerEquiv m w t ≠ QIT.tensorPowerEquiv m w' t := by
        by_contra hall; push Not at hall
        exact hww ((QIT.tensorPowerEquiv m).injective (funext hall))
      obtain ⟨t, ht⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ t) (Matrix.one_apply_ne ht)
  let hw : (Fin m → Bool) → ℕ := fun f => (Finset.univ.filter (fun t : Fin m => f t = true)).card
  have hsite : ∀ (f : Fin m → Bool) (t : Fin m),
      siteOp m t P * siteProjWord m z f = (if f t then (1 : ℂ) else 0) • siteProjWord m z f := by
    intro f t
    ext w w'
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    have hreidx : ∑ u : QIT.TensorPower c m, siteOp m t P w u * siteProjWord m z f u w' =
        ∑ u : Fin m → c,
          (if ∀ s, s ≠ t → QIT.tensorPowerEquiv m w s = u s then
            P (QIT.tensorPowerEquiv m w t) (u t) else 0) *
          ∏ s : Fin m, Q (f s) (u s) (QIT.tensorPowerEquiv m w' s) :=
      Fintype.sum_equiv (QIT.tensorPowerEquiv m) _ _ fun u => by
        simp only [siteOp_apply, siteProjWord, Matrix.of_apply, ite_mul, zero_mul, Q, P]
    rw [hreidx]
    let e := Function.update (QIT.tensorPowerEquiv m w) t
    have hcollapse : ∑ u : Fin m → c,
        (if ∀ s, s ≠ t → QIT.tensorPowerEquiv m w s = u s then
          P (QIT.tensorPowerEquiv m w t) (u t) else 0) *
        ∏ s : Fin m, Q (f s) (u s) (QIT.tensorPowerEquiv m w' s) =
      ∑ x : c, P (QIT.tensorPowerEquiv m w t) x *
        ∏ s : Fin m, Q (f s) (e x s) (QIT.tensorPowerEquiv m w' s) := by
      let S_u := Finset.univ.filter fun u : Fin m → c =>
        ∀ s, s ≠ t → QIT.tensorPowerEquiv m w s = u s
      have hfilt : ∑ u : Fin m → c,
          (if ∀ s, s ≠ t → QIT.tensorPowerEquiv m w s = u s then
            P (QIT.tensorPowerEquiv m w t) (u t) else 0) *
          ∏ s : Fin m, Q (f s) (u s) (QIT.tensorPowerEquiv m w' s) =
        ∑ u ∈ S_u, P (QIT.tensorPowerEquiv m w t) (u t) *
          ∏ s : Fin m, Q (f s) (u s) (QIT.tensorPowerEquiv m w' s) := by
        rw [← Finset.sum_subset (Finset.subset_univ S_u)]
        · refine Finset.sum_congr rfl fun u hu => ?_
          rw [if_pos (Finset.mem_filter.mp hu).2]
        · intro u _ hu
          have hnot : ¬ ∀ s, s ≠ t → QIT.tensorPowerEquiv m w s = u s := by
            simpa [S_u] using hu
          rw [if_neg hnot, zero_mul]
      rw [hfilt]
      refine (Finset.sum_bij (fun x _ => e x) ?_ ?_ ?_ ?_).symm
      · intro x _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s hs => by simp [e, hs]⟩
      · intro x _ y _ hxy
        have := congrFun hxy t
        simpa [e] using this
      · intro u hu
        refine ⟨u t, Finset.mem_univ _, funext fun s => ?_⟩
        by_cases hs : s = t
        · subst hs; simp [e]
        · simp [e, hs, (Finset.mem_filter.mp hu).2 s hs]
      · intro x _
        simp [e]
    rw [hcollapse]
    have hprod_split : ∀ x : c,
        ∏ s : Fin m, Q (f s) (e x s) (QIT.tensorPowerEquiv m w' s) =
          Q (f t) x (QIT.tensorPowerEquiv m w' t) *
          ∏ s ∈ Finset.univ.erase t,
            Q (f s) (QIT.tensorPowerEquiv m w s) (QIT.tensorPowerEquiv m w' s) := by
      intro x
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
      congr 1
      · simp [e]
      · refine Finset.prod_congr rfl fun s hs => ?_
        have hne : s ≠ t := (Finset.mem_erase.mp hs).1
        simp [e, hne]
    simp_rw [hprod_split, ← mul_assoc, ← Finset.sum_mul]
    have hPQ_apply : ∑ x : c, P (QIT.tensorPowerEquiv m w t) x *
        Q (f t) x (QIT.tensorPowerEquiv m w' t) =
        (if f t then (1 : ℂ) else 0) * Q (f t) (QIT.tensorPowerEquiv m w t)
          (QIT.tensorPowerEquiv m w' t) := by
      rw [← Matrix.mul_apply, hPQ (f t), Matrix.smul_apply, smul_eq_mul]
    rw [hPQ_apply, mul_assoc, Finset.mul_prod_erase Finset.univ
      (fun s => Q (f s) (QIT.tensorPowerEquiv m w s) (QIT.tensorPowerEquiv m w' s))
      (Finset.mem_univ t)]
    dsimp only [siteProjWord, Matrix.of_apply, Q, P]
  have hsum_eig : ∀ f : Fin m → Bool,
      siteSum m P * siteProjWord m z f = (hw f : ℂ) • siteProjWord m z f := by
    intro f
    rw [siteSum, Finset.sum_mul]
    simp_rw [hsite f, ← Finset.sum_smul]
    congr 1
    simp [hw, Finset.sum_boole]
  have haeval : ∀ (q : Polynomial ℂ) (f : Fin m → Bool),
      Polynomial.aeval (siteSum m P) q * siteProjWord m z f =
        q.eval (hw f : ℂ) • siteProjWord m z f := by
    intro q f
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, Matrix.add_mul, hp, hq, Polynomial.eval_add, add_smul]
    | monomial n r =>
      have hpow : ∀ n : ℕ, (siteSum m P) ^ n * siteProjWord m z f =
          (hw f : ℂ) ^ n • siteProjWord m z f := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, Matrix.mul_assoc, hsum_eig f, Matrix.mul_smul, ih, smul_smul,
            pow_succ']
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, hpow, smul_smul, Polynomial.eval_monomial]
  have hvs : Set.InjOn (fun j : ℕ => (j : ℂ)) (Finset.range (m + 1)) :=
    (Nat.cast_injective (R := ℂ)).injOn
  calc siteCountProj m z K
      = siteCountProj m z K * ∑ f : Fin m → Bool, siteProjWord m z f := by
          rw [hsumW, Matrix.mul_one]
    _ = ∑ f : Fin m → Bool, siteCountProj m z K * siteProjWord m z f := by
          rw [Matrix.mul_sum]
    _ = ∑ f : Fin m → Bool,
          (Lagrange.basis (Finset.range (m + 1)) (fun j : ℕ => (j : ℂ)) K).eval (hw f : ℂ) •
            siteProjWord m z f :=
          Finset.sum_congr rfl fun f _ => haeval _ f
    _ = ∑ f : Fin m → Bool, if hw f = K then siteProjWord m z f else 0 := by
          refine Finset.sum_congr rfl fun f _ => ?_
          have hmem : hw f ∈ Finset.range (m + 1) := by
            rw [Finset.mem_range]
            have hle : hw f ≤ m := (Finset.card_filter_le _ _).trans (by simp)
            omega
          by_cases hK : hw f = K
          · rw [if_pos hK, ← hK, Lagrange.eval_basis_self hvs hmem, one_smul]
          · rw [if_neg hK, Lagrange.eval_basis_of_ne (Ne.symm hK) hmem, zero_smul]
    _ = ∑ f ∈ Finset.univ.filter (fun f : Fin m → Bool => hw f = K), siteProjWord m z f := by
          rw [← Finset.sum_filter]

set_option maxHeartbeats 800000 in
/-- **One-sided deterministic Bell-sum inequality on `ℂ^c ⊗ (ℂ^c)^{⊗m}`** (`[H13]` (1)–(4)):
pullback via `symExtComp_le_symExtComp_iff` of the `1/4`-net + AM–GM + gamma-tail bound on
`𝒯(Dᵀ/h - I)`.  Holds for all `c`, `m`, `K₀`, `u ≥ 0`, `α > 0`. -/
theorem bellSites_le_countProj (m K₀ : ℕ) {u α : ℝ} (hu : 0 ≤ u) (hα : 0 < α) :
    let h : ℝ := (Fintype.card c : ℝ)
    bellSites (c := c) m ≤
      (((2 * (h + K₀ + u) / h +
          α / (2 * h) * (h ^ 2 + m) * (h ^ 2 + m + 1) +
          ((sphereNet c).card : ℝ) / (2 * α * h) *
            Real.exp (-(u ^ 2 / (2 * (h + K₀ + u))))) : ℝ) : ℂ) • 1 +
        (((2 * α * h)⁻¹ : ℝ) : ℂ) •
          ∑ z ∈ sphereNet c,
            (1 : Matrix c c ℂ) ⊗ₖ
              ∑ K ∈ (Finset.range (m + 1)).filter (fun K => K₀ < K),
                siteCountProj m (WithLp.ofLp z) K := by
  intro h
  rcases isEmpty_or_nonempty c with hc | hc
  · rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun v => ?_)
    · ext i; exact isEmptyElim i.1
    · simp [dotProduct]
  have hh : 0 < h := by
    change (0 : ℝ) < (Fintype.card c : ℝ)
    exact_mod_cast Fintype.card_pos
  have hL_inv : SitePermInvariant (bellSites (c := c) m) := sitePermInvariant_bellSites m
  have hR_inv : SitePermInvariant
      ((((2 * (h + K₀ + u) / h +
          α / (2 * h) * (h ^ 2 + m) * (h ^ 2 + m + 1) +
          ((sphereNet c).card : ℝ) / (2 * α * h) *
            Real.exp (-(u ^ 2 / (2 * (h + K₀ + u))))) : ℝ) : ℂ) • 1 +
        (((2 * α * h)⁻¹ : ℝ) : ℂ) •
          ∑ z ∈ sphereNet c,
            (1 : Matrix c c ℂ) ⊗ₖ
              ∑ K ∈ (Finset.range (m + 1)).filter (fun K => K₀ < K),
                siteCountProj m (WithLp.ofLp z) K) := by
    refine SitePermInvariant.add (SitePermInvariant.smul _ SitePermInvariant.one) ?_
    refine SitePermInvariant.smul _ (SitePermInvariant.sum fun z _ => ?_)
    rw [LAppCountsAAux.one_kronecker_sum]
    exact SitePermInvariant.sum fun K _ => sitePermInvariant_kronecker_siteCountProj m _ K
  rw [← symExtComp_le_symExtComp_iff hL_inv hR_inv, survivor_bell_sum]
  rw [symExtComp_add, symExtComp_smul, symExtComp_one, symExtComp_smul, symExtComp_sum]
  have hR_sum : ∑ z ∈ sphereNet c,
      symExtComp ((1 : Matrix c c ℂ) ⊗ₖ
        ∑ K ∈ (Finset.range (m + 1)).filter (fun K => K₀ < K),
          siteCountProj m (WithLp.ofLp z) K) =
      ∑ z ∈ sphereNet c,
        (1 : Matrix c c ℂ) ⊗ₖ
          ∑ K ∈ (Finset.range (m + 1)).filter (fun K => K₀ < K),
            countProj m (WithLp.ofLp z) K := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [LAppCountsAAux.one_kronecker_sum, symExtComp_sum, LAppCountsAAux.one_kronecker_sum]
    exact Finset.sum_congr rfl fun K _ => symExtComp_kronecker_siteCountProj m _ K
  rw [hR_sum]
  let ind (z : EuclideanSpace ℂ c) (g : c × c → ℂ) : ℝ :=
    if h + K₀ + u ≤ gaussDirVar (WithLp.ofLp z) g then 1 else 0
  let sFun (g : c × c → ℂ) : ℝ :=
    2 * (h + K₀ + u) / h +
      α / (2 * h) * gaussNormSq g ^ 2 +
      (2 * α * h)⁻¹ * ∑ z ∈ sphereNet c, ind z g
  have hind_nn : ∀ z g, 0 ≤ ind z g := fun z g => by dsimp [ind]; split_ifs <;> norm_num
  have hpt : ∀ g : c × c → ℂ, (gaussY g)ᵀ - 1 ≤ (sFun g : ℂ) • (1 : Matrix c c ℂ) := by
    intro g
    have hY_le : (gaussY g)ᵀ - 1 ≤ ((‖gaussD g‖ / h : ℝ) : ℂ) • (1 : Matrix c c ℂ) := by
      have h1 : (gaussY g)ᵀ - 1 ≤ (gaussY g)ᵀ := sub_le_self _ Matrix.PosSemidef.one.nonneg
      have hDT_herm : ((gaussD g)ᵀ).IsHermitian :=
        LAppCountsAAux.isHermitian_transpose (gaussD_posSemidef g).isHermitian
      have hDT_le : (gaussD g)ᵀ ≤ ‖gaussD g‖ • (1 : Matrix c c ℂ) := by
        simpa only [norm_gaussD_transpose_eq] using
          (neg_smul_one_le_of_norm_le hDT_herm le_rfl).2
      have h2 : (gaussY g)ᵀ ≤ ((‖gaussD g‖ / h : ℝ) : ℂ) • (1 : Matrix c c ℂ) := by
        have hY_eq : (gaussY g)ᵀ = (((h⁻¹ : ℝ) : ℂ) • (gaussD g)ᵀ) := by
          ext i j
          simp only [Matrix.transpose_apply, gaussY_apply, Matrix.smul_apply, smul_eq_mul,
            Complex.ofReal_inv, Complex.ofReal_natCast, h]
        rw [hY_eq, Matrix.le_iff]
        have hDT' : (gaussD g)ᵀ ≤ ((‖gaussD g‖ : ℝ) : ℂ) • (1 : Matrix c c ℂ) := by
          simpa only [Complex.real_smul] using hDT_le
        have hsub : ((‖gaussD g‖ / h : ℝ) : ℂ) • (1 : Matrix c c ℂ) -
            ((h⁻¹ : ℝ) : ℂ) • (gaussD g)ᵀ =
            ((h⁻¹ : ℝ) : ℂ) • (((‖gaussD g‖ : ℝ) : ℂ) • (1 : Matrix c c ℂ) - (gaussD g)ᵀ) := by
          rw [smul_sub, smul_smul, ← Complex.ofReal_mul]
          congr 2; ring
        rw [hsub]
        exact (Matrix.le_iff.1 hDT').smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hh.le))
      exact h1.trans h2
    have hscalar : ‖gaussD g‖ / h ≤ sFun g := by
      have hmain : ‖gaussD g‖ ≤ 2 * (h + K₀ + u) + α / 2 * gaussNormSq g ^ 2 +
          (2 * α)⁻¹ * ∑ z ∈ sphereNet c, ind z g := by
        by_cases hle : ‖gaussD g‖ ≤ 2 * (h + K₀ + u)
        · have hpos1 : 0 ≤ α / 2 * gaussNormSq g ^ 2 := by positivity
          have hpos2 : 0 ≤ (2 * α)⁻¹ * ∑ z ∈ sphereNet c, ind z g :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => hind_nn z g)
          linarith
        · push Not at hle
          obtain ⟨z, hz, hlt⟩ := exists_mem_sphereNet_lt_abs_reQuad (gaussD_posSemidef g).isHermitian
            (by positivity : (0 : ℝ) ≤ 2 * (h + K₀ + u)) hle
          have hlt' : h + K₀ + u ≤ gaussDirVar (WithLp.ofLp z) g := by
            rw [abs_of_nonneg (reQuad_nonneg (gaussD_posSemidef g) z), reQuad_def] at hlt
            have hdiv : 2 * (h + K₀ + u) / 2 = h + K₀ + u := by ring
            rw [hdiv] at hlt
            exact le_of_lt hlt
          have hsum_ge : 1 ≤ ∑ z' ∈ sphereNet c, ind z' g := by
            have h1 : ind z g = 1 := by dsimp [ind]; rw [if_pos hlt']
            rw [← h1]
            exact Finset.single_le_sum (f := fun z' => ind z' g) (fun z' _ => hind_nn z' g) hz
          have hamgm : ‖gaussD g‖ ≤ α / 2 * gaussNormSq g ^ 2 + (2 * α)⁻¹ := by
            have hsq : 0 ≤ (α * gaussNormSq g - 1) ^ 2 := sq_nonneg _
            have hdle := norm_gaussD_le_gaussNormSq g
            have h1 : gaussNormSq g ≤ α / 2 * gaussNormSq g ^ 2 + (2 * α)⁻¹ := by
              field_simp [hα.ne']; nlinarith
            linarith
          have hmul : (2 * α)⁻¹ ≤ (2 * α)⁻¹ * ∑ z' ∈ sphereNet c, ind z' g :=
            le_mul_of_one_le_right (by positivity) hsum_ge
          linarith
      calc ‖gaussD g‖ / h
          ≤ (2 * (h + K₀ + u) + α / 2 * gaussNormSq g ^ 2 +
              (2 * α)⁻¹ * ∑ z ∈ sphereNet c, ind z g) / h :=
            div_le_div_of_nonneg_right hmain hh.le
        _ = sFun g := by dsimp [sFun]; field_simp [hh.ne', hα.ne']
    refine hY_le.trans ?_
    rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
    exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hscalar))
  have hint_ind : ∀ z ∈ sphereNet c, GaussTsIntegrable m (fun g => (ind z g : ℂ)) := by
    intro z _
    have hS : MeasurableSet {g : c × c → ℂ | h + K₀ + u ≤ gaussDirVar (WithLp.ofLp z) g} :=
      measurableSet_le measurable_const (continuous_gaussDirVar _).measurable
    have heq : (fun g => (ind z g : ℂ)) = fun g =>
        (({g : c × c → ℂ | h + K₀ + u ≤ gaussDirVar (WithLp.ofLp z) g}.indicator
          (fun _ => (1 : ℝ)) g : ℝ) : ℂ) := by
      funext g; dsimp [ind]
      by_cases hg : h + K₀ + u ≤ gaussDirVar (WithLp.ofLp z) g <;> simp [hg]
    rw [heq]
    exact LAppCountsAAux.gaussTsIntegrable_indicator_real m hS
  have hint_s : GaussTsIntegrable m (fun g => (sFun g : ℂ)) := by
    have h1 : GaussTsIntegrable m (fun _ : c × c → ℂ => ((2 * (h + K₀ + u) / h : ℝ) : ℂ)) :=
      gaussTsIntegrable_const m _
    have h2 : GaussTsIntegrable m
        (fun g : c × c → ℂ => ((α / (2 * h) : ℝ) : ℂ) * ((gaussNormSq g ^ 2 : ℝ) : ℂ)) :=
      (LAppCountsAAux.gaussTsIntegrable_gaussNormSq_sq m).const_mul _
    have h3 : GaussTsIntegrable m
        (fun g : c × c → ℂ => (((2 * α * h)⁻¹ : ℝ) : ℂ) * ∑ z ∈ sphereNet c, (ind z g : ℂ)) :=
      (gaussTsIntegrable_sum _ hint_ind).const_mul _
    have heq : (fun g => (sFun g : ℂ)) = fun g =>
        (((2 * (h + K₀ + u) / h : ℝ) : ℂ) +
          ((α / (2 * h) : ℝ) : ℂ) * ((gaussNormSq g ^ 2 : ℝ) : ℂ)) +
          (((2 * α * h)⁻¹ : ℝ) : ℂ) * ∑ z ∈ sphereNet c, (ind z g : ℂ) := by
      funext g; dsimp [sFun]; push_cast; ring
    rw [heq]
    exact (h1.add h2).add h3
  have hint_L : GaussTIntegrable m (fun g : c × c → ℂ => (gaussY g)ᵀ - 1) :=
    (gaussTIntegrable_gaussY_transpose m).sub (gaussTIntegrable_const m 1)
  have hstep1 := gaussT_mono hint_L (LAppCountsAAux.gaussTIntegrable_real_smul_one m hint_s) hpt
  rw [LAppCountsAAux.gaussT_real_smul_one] at hstep1
  have hts_eval : gaussTs m (fun g => (sFun g : ℂ)) =
      (((2 * (h + K₀ + u) / h + α / (2 * h) * (h ^ 2 + m) * (h ^ 2 + m + 1) : ℝ) : ℂ) • 1) +
        (((2 * α * h)⁻¹ : ℝ) : ℂ) • ∑ z ∈ sphereNet c, gaussTs m (fun g => (ind z g : ℂ)) := by
    have heq : (fun g => (sFun g : ℂ)) = fun g =>
        (((2 * (h + K₀ + u) / h : ℝ) : ℂ) +
          ((α / (2 * h) : ℝ) : ℂ) * ((gaussNormSq g ^ 2 : ℝ) : ℂ)) +
          (((2 * α * h)⁻¹ : ℝ) : ℂ) * ∑ z ∈ sphereNet c, (ind z g : ℂ) := by
      funext g; dsimp [sFun]; push_cast; ring
    have h1 := gaussTsIntegrable_const (ι := c × c) m ((2 * (h + K₀ + u) / h : ℝ) : ℂ)
    have h2 := (LAppCountsAAux.gaussTsIntegrable_gaussNormSq_sq (c := c) m).const_mul
      ((α / (2 * h) : ℝ) : ℂ)
    have h3 := (gaussTsIntegrable_sum _ hint_ind).const_mul (((2 * α * h)⁻¹ : ℝ) : ℂ)
    rw [heq, gaussTs_add (h1.add h2) h3, gaussTs_add h1 h2, gaussTs_const,
      gaussTs_const_mul, gaussTs_gaussNormSq_sq_prod, gaussTs_const_mul,
      gaussTs_sum _ hint_ind, smul_smul, ← add_smul]
    congr 2; push_cast [h]; ring
  have htail_sum : ∑ z ∈ sphereNet c, gaussTs m (fun g => (ind z g : ℂ)) ≤
      ∑ z ∈ sphereNet c,
        ((∑ K ∈ (Finset.range (m + 1)).filter (fun K => K₀ < K), countProj m (WithLp.ofLp z) K) +
          ((Real.exp (-(u ^ 2 / (2 * (h + K₀ + u)))) : ℝ) : ℂ) • 1) := by
    refine Finset.sum_le_sum fun z hz => ?_
    have hz1 := LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz)
    have hi := gaussTs_indicator_gaussDirVar_le m hz1 K₀ hu
    have hfeq : (fun g : c × c → ℂ => (ind z g : ℂ)) = fun g =>
        if (Fintype.card c : ℝ) + K₀ + u ≤ gaussDirVar (WithLp.ofLp z) g then (1 : ℂ) else 0 := by
      funext g; dsimp [ind, h]; split_ifs <;> simp
    rw [hfeq]
    exact hi
  have hstep2 : gaussTs m (fun g => (sFun g : ℂ)) ≤
      (((2 * (h + K₀ + u) / h +
          α / (2 * h) * (h ^ 2 + m) * (h ^ 2 + m + 1) +
          ((sphereNet c).card : ℝ) / (2 * α * h) *
            Real.exp (-(u ^ 2 / (2 * (h + K₀ + u))))) : ℝ) : ℂ) • 1 +
        (((2 * α * h)⁻¹ : ℝ) : ℂ) •
          ∑ z ∈ sphereNet c,
            ∑ K ∈ (Finset.range (m + 1)).filter (fun K => K₀ < K), countProj m (WithLp.ofLp z) K := by
    rw [hts_eval]
    have hsmul_le : (((2 * α * h)⁻¹ : ℝ) : ℂ) • ∑ z ∈ sphereNet c, gaussTs m (fun g => (ind z g : ℂ)) ≤
        (((2 * α * h)⁻¹ : ℝ) : ℂ) • ∑ z ∈ sphereNet c,
          ((∑ K ∈ (Finset.range (m + 1)).filter (fun K => K₀ < K), countProj m (WithLp.ofLp z) K) +
            ((Real.exp (-(u ^ 2 / (2 * (h + K₀ + u)))) : ℝ) : ℂ) • 1) := by
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.1 htail_sum).smul (Complex.zero_le_real.mpr (by positivity))
    refine (add_le_add le_rfl hsmul_le).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_add,
      smul_smul, smul_smul, show ∀ x y z : Matrix _ _ ℂ, x + (y + z) = (x + z) + y from
        fun x y z => by abel, ← add_smul]
    congr 2; push_cast; ring
  refine hstep1.trans ((LAppCountsAAux.one_kronecker_le_one_kronecker hstep2).trans_eq ?_)
  rw [Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.one_kronecker_one,
    Matrix.kronecker_smul, LAppCountsAAux.one_kronecker_sum]

set_option maxHeartbeats 800000 in
open Classical in
/-- **Centered deterministic Bell-sum inequality on `ℂ^c ⊗ (ℂ^c)^{⊗m}`** (for `LAppUncorrected`,
`[H14]` (1)–(2)): relative to any Hermitian matrix `M : Matrix c c ℂ`, controls
`bellSites m - h⁻¹ • (M ⊗ 1)` by the two-sided count deviations `|K - z† M z| > d` in the
conjugated net directions `star z`. -/
theorem bellSites_sub_le_countProj (m : ℕ) {M : Matrix c c ℂ} (hM : M.IsHermitian)
    {d u α : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) (hα : 0 < α) :
    let h : ℝ := (Fintype.card c : ℝ)
    bellSites (c := c) m - ((h⁻¹ : ℝ) : ℂ) • (M ⊗ₖ (1 : Matrix (QIT.TensorPower c m) _ ℂ)) ≤
      (((2 * (d + u) / h +
          α / h * ((h ^ 2 + m) * (h ^ 2 + m + 1) + (h + ‖M‖) ^ 2) +
          ((sphereNet c).card : ℝ) / (α * h) *
            Real.exp (-(u ^ 2 / (2 * (h + m + u))))) : ℝ) : ℂ) • 1 +
        (((2 * α * h)⁻¹ : ℝ) : ℂ) •
          ∑ z ∈ sphereNet c,
            (1 : Matrix c c ℂ) ⊗ₖ
              ∑ K ∈ (Finset.range (m + 1)).filter (fun K : ℕ => d < |(K : ℝ) - reQuad M z|),
                siteCountProj m (star (WithLp.ofLp z)) K := by
  intro h
  rcases isEmpty_or_nonempty c with hc | hc
  · rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun v => ?_)
    · ext i; exact isEmptyElim i.1
    · simp [dotProduct]
  have hh : 0 < h := by
    change (0 : ℝ) < (Fintype.card c : ℝ)
    exact_mod_cast Fintype.card_pos
  have hL_inv : SitePermInvariant
      (bellSites (c := c) m - ((h⁻¹ : ℝ) : ℂ) • (M ⊗ₖ (1 : Matrix (QIT.TensorPower c m) _ ℂ))) :=
    (sitePermInvariant_bellSites m).sub
      (SitePermInvariant.smul _ (sitePermInvariant_kronecker_one M))
  have hR_inv : SitePermInvariant
      ((((2 * (d + u) / h +
          α / h * ((h ^ 2 + m) * (h ^ 2 + m + 1) + (h + ‖M‖) ^ 2) +
          ((sphereNet c).card : ℝ) / (α * h) *
            Real.exp (-(u ^ 2 / (2 * (h + m + u))))) : ℝ) : ℂ) • 1 +
        (((2 * α * h)⁻¹ : ℝ) : ℂ) •
          ∑ z ∈ sphereNet c,
            (1 : Matrix c c ℂ) ⊗ₖ
              ∑ K ∈ (Finset.range (m + 1)).filter (fun K : ℕ => d < |(K : ℝ) - reQuad M z|),
                siteCountProj m (star (WithLp.ofLp z)) K) := by
    refine SitePermInvariant.add (SitePermInvariant.smul _ SitePermInvariant.one) ?_
    refine SitePermInvariant.smul _ (SitePermInvariant.sum fun z _ => ?_)
    rw [LAppCountsAAux.one_kronecker_sum]
    exact SitePermInvariant.sum fun K _ => sitePermInvariant_kronecker_siteCountProj m _ K
  rw [← symExtComp_le_symExtComp_iff hL_inv hR_inv, symExtComp_sub, survivor_bell_sum,
    symExtComp_smul, symExtComp_kronecker_one]
  let Δ (g : c × c → ℂ) : Matrix c c ℂ := (gaussD g)ᵀ - (h : ℂ) • 1 - M
  have hLHS_eq : gaussT m (fun g : c × c → ℂ => (gaussY g)ᵀ - 1) -
      ((h⁻¹ : ℝ) : ℂ) • (M ⊗ₖ (1 : Matrix (TensorPowerProfile (c × c) m) _ ℂ)) =
      gaussT m (fun g => ((h⁻¹ : ℝ) : ℂ) • Δ g) := by
    have hconst : ((h⁻¹ : ℝ) : ℂ) • (M ⊗ₖ (1 : Matrix (TensorPowerProfile (c × c) m) _ ℂ)) =
        gaussT m (fun _ => ((h⁻¹ : ℝ) : ℂ) • M) := by
      rw [gaussT_const, Matrix.smul_kronecker]
    rw [hconst, ← gaussT_sub
      ((gaussTIntegrable_gaussY_transpose m).sub (gaussTIntegrable_const m 1))
      (gaussTIntegrable_const m _)]
    congr 1; funext g; ext i j
    simp only [Δ, Matrix.sub_apply, Matrix.transpose_apply, gaussY_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_natCast, h]
    have hhC : (Fintype.card c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hhC]
  rw [hLHS_eq, symExtComp_add, symExtComp_smul, symExtComp_one, symExtComp_smul, symExtComp_sum]
  have hR_sum : ∑ z ∈ sphereNet c,
      symExtComp ((1 : Matrix c c ℂ) ⊗ₖ
        ∑ K ∈ (Finset.range (m + 1)).filter (fun K : ℕ => d < |(K : ℝ) - reQuad M z|),
          siteCountProj m (star (WithLp.ofLp z)) K) =
      ∑ z ∈ sphereNet c,
        (1 : Matrix c c ℂ) ⊗ₖ
          ∑ K ∈ (Finset.range (m + 1)).filter (fun K : ℕ => d < |(K : ℝ) - reQuad M z|),
            countProj m (star (WithLp.ofLp z)) K := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [LAppCountsAAux.one_kronecker_sum, symExtComp_sum, LAppCountsAAux.one_kronecker_sum]
    exact Finset.sum_congr rfl fun K _ => symExtComp_kronecker_siteCountProj m _ K
  rw [hR_sum]
  let ind (z : EuclideanSpace ℂ c) (g : c × c → ℂ) : ℝ :=
    if d + u ≤ |gaussDirVar (star (WithLp.ofLp z)) g - (h + reQuad M z)| then 1 else 0
  let sFun (g : c × c → ℂ) : ℝ :=
    2 * (d + u) / h +
      α / h * (gaussNormSq g ^ 2 + (h + ‖M‖) ^ 2) +
      (2 * α * h)⁻¹ * ∑ z ∈ sphereNet c, ind z g
  have hind_nn : ∀ z g, 0 ≤ ind z g := fun z g => by dsimp [ind]; split_ifs <;> norm_num
  have hpt : ∀ g : c × c → ℂ, ((h⁻¹ : ℝ) : ℂ) • Δ g ≤ (sFun g : ℂ) • (1 : Matrix c c ℂ) := by
    intro g
    have hΔ_herm : (Δ g).IsHermitian :=
      ((LAppCountsAAux.isHermitian_transpose (gaussD_posSemidef g).isHermitian).sub
        (by
          show ((h : ℂ) • (1 : Matrix c c ℂ))ᴴ = _
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
            show (h : ℂ) = ((h : ℝ) : ℂ) by rfl, Complex.conj_ofReal])).sub hM
    have hΔ_le : ((h⁻¹ : ℝ) : ℂ) • Δ g ≤ ((‖Δ g‖ / h : ℝ) : ℂ) • (1 : Matrix c c ℂ) := by
      have h1 : Δ g ≤ ((‖Δ g‖ : ℝ) : ℂ) • (1 : Matrix c c ℂ) := by
        simpa only [Complex.real_smul] using (neg_smul_one_le_of_norm_le hΔ_herm le_rfl).2
      rw [Matrix.le_iff]
      have hsub : ((‖Δ g‖ / h : ℝ) : ℂ) • (1 : Matrix c c ℂ) - ((h⁻¹ : ℝ) : ℂ) • Δ g =
          ((h⁻¹ : ℝ) : ℂ) • (((‖Δ g‖ : ℝ) : ℂ) • (1 : Matrix c c ℂ) - Δ g) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div,
          Complex.ofReal_inv]
        ring
      rw [hsub]
      exact (Matrix.le_iff.1 h1).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hh.le))
    have hscalar : ‖Δ g‖ / h ≤ sFun g := by
      have hmain : ‖Δ g‖ ≤ 2 * (d + u) + α * (gaussNormSq g ^ 2 + (h + ‖M‖) ^ 2) +
          (2 * α)⁻¹ * ∑ z ∈ sphereNet c, ind z g := by
        by_cases hle : ‖Δ g‖ ≤ 2 * (d + u)
        · have hpos1 : 0 ≤ α * (gaussNormSq g ^ 2 + (h + ‖M‖) ^ 2) := by positivity
          have hpos2 : 0 ≤ (2 * α)⁻¹ * ∑ z ∈ sphereNet c, ind z g :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => hind_nn z g)
          linarith
        · push Not at hle
          obtain ⟨z, hz, hlt⟩ := exists_mem_sphereNet_lt_abs_reQuad hΔ_herm
            (by positivity : (0 : ℝ) ≤ 2 * (d + u)) hle
          have hreΔ : reQuad (Δ g) z = gaussDirVar (star (WithLp.ofLp z)) g - (h + reQuad M z) := by
            dsimp [Δ]
            rw [reQuad_sub, reQuad_sub, LAppCountsAAux.reQuad_gaussD_transpose]
            have hre_h : reQuad (h • (1 : Matrix c c ℂ)) z = h := by
              rw [reQuad_smul, reQuad_one, norm_of_mem_sphereNet hz, one_pow, mul_one]
            rw [hre_h]
            ring
          rw [hreΔ] at hlt
          have hdiv : 2 * (d + u) / 2 = d + u := by ring
          rw [hdiv] at hlt
          have hsum_ge : 1 ≤ ∑ z' ∈ sphereNet c, ind z' g := by
            have h1 : ind z g = 1 := by dsimp [ind]; rw [if_pos (le_of_lt hlt)]
            rw [← h1]
            exact Finset.single_le_sum (f := fun z' => ind z' g) (fun z' _ => hind_nn z' g) hz
          have hnormΔ : ‖Δ g‖ ≤ gaussNormSq g + (h + ‖M‖) := by
            have h1 : ‖(gaussD g)ᵀ‖ ≤ gaussNormSq g := by
              rw [norm_gaussD_transpose_eq]; exact norm_gaussD_le_gaussNormSq g
            have h2 : ‖(h : ℂ) • (1 : Matrix c c ℂ)‖ ≤ h := by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh.le]
              exact mul_le_of_le_one_right hh.le TC.norm_one_le
            have htri1 := norm_sub_le ((gaussD g)ᵀ - (h : ℂ) • (1 : Matrix c c ℂ)) M
            have htri2 := norm_sub_le (gaussD g)ᵀ ((h : ℂ) • (1 : Matrix c c ℂ))
            calc ‖Δ g‖
                = ‖(gaussD g)ᵀ - (h : ℂ) • (1 : Matrix c c ℂ) - M‖ := rfl
              _ ≤ ‖(gaussD g)ᵀ - (h : ℂ) • (1 : Matrix c c ℂ)‖ + ‖M‖ := htri1
              _ ≤ (‖(gaussD g)ᵀ‖ + ‖(h : ℂ) • (1 : Matrix c c ℂ)‖) + ‖M‖ := by linarith [htri2]
              _ ≤ (gaussNormSq g + h) + ‖M‖ := by linarith [h1, h2]
              _ = gaussNormSq g + (h + ‖M‖) := by ring
          have hsq : ‖Δ g‖ ^ 2 ≤ 2 * (gaussNormSq g ^ 2 + (h + ‖M‖) ^ 2) := by
            nlinarith [norm_nonneg (Δ g), sq_nonneg (gaussNormSq g - (h + ‖M‖))]
          have hamgm : ‖Δ g‖ ≤ α / 2 * ‖Δ g‖ ^ 2 + (2 * α)⁻¹ := by
            have hq : 0 ≤ (α * ‖Δ g‖ - 1) ^ 2 := sq_nonneg _
            field_simp [hα.ne']; nlinarith
          have hmul : (2 * α)⁻¹ ≤ (2 * α)⁻¹ * ∑ z' ∈ sphereNet c, ind z' g :=
            le_mul_of_one_le_right (by positivity) hsum_ge
          nlinarith
      calc ‖Δ g‖ / h
          ≤ (2 * (d + u) + α * (gaussNormSq g ^ 2 + (h + ‖M‖) ^ 2) +
              (2 * α)⁻¹ * ∑ z ∈ sphereNet c, ind z g) / h :=
            div_le_div_of_nonneg_right hmain hh.le
        _ = sFun g := by dsimp [sFun]; field_simp [hh.ne', hα.ne']
    refine hΔ_le.trans ?_
    rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
    exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hscalar))
  have hint_ind : ∀ z ∈ sphereNet c, GaussTsIntegrable m (fun g => (ind z g : ℂ)) := by
    intro z _
    have hS : MeasurableSet {g : c × c → ℂ |
        d + u ≤ |gaussDirVar (star (WithLp.ofLp z)) g - (h + reQuad M z)|} :=
      measurableSet_le measurable_const
        (continuous_abs.comp ((continuous_gaussDirVar _).sub continuous_const)).measurable
    have heq : (fun g => (ind z g : ℂ)) = fun g =>
        (({g : c × c → ℂ |
            d + u ≤ |gaussDirVar (star (WithLp.ofLp z)) g - (h + reQuad M z)|}.indicator
          (fun _ => (1 : ℝ)) g : ℝ) : ℂ) := by
      funext g; dsimp [ind]
      by_cases hg : d + u ≤ |gaussDirVar (star (WithLp.ofLp z)) g - (h + reQuad M z)| <;> simp [hg]
    rw [heq]
    exact LAppCountsAAux.gaussTsIntegrable_indicator_real m hS
  let c0 : ℝ := 2 * (d + u) / h + α / h * (h + ‖M‖) ^ 2
  have hs_eq : (fun g => (sFun g : ℂ)) = fun g =>
      ((c0 : ℂ) + ((α / h : ℝ) : ℂ) * ((gaussNormSq g ^ 2 : ℝ) : ℂ)) +
        (((2 * α * h)⁻¹ : ℝ) : ℂ) * ∑ z ∈ sphereNet c, (ind z g : ℂ) := by
    funext g; dsimp [sFun, c0]; push_cast; ring
  have hint_s : GaussTsIntegrable m (fun g => (sFun g : ℂ)) := by
    rw [hs_eq]
    exact ((gaussTsIntegrable_const m _).add
      ((LAppCountsAAux.gaussTsIntegrable_gaussNormSq_sq m).const_mul _)).add
      ((gaussTsIntegrable_sum _ hint_ind).const_mul _)
  have hint_L : GaussTIntegrable m (fun g => ((h⁻¹ : ℝ) : ℂ) • Δ g) := by
    have heq : (fun g => ((h⁻¹ : ℝ) : ℂ) • Δ g) = fun g =>
        ((gaussY g)ᵀ - 1) - ((h⁻¹ : ℝ) : ℂ) • M := by
      funext g; ext i j
      simp only [Δ, Matrix.sub_apply, Matrix.transpose_apply, gaussY_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_natCast, h]
      have hhC : (Fintype.card c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hhC]
    rw [heq]
    exact ((gaussTIntegrable_gaussY_transpose m).sub (gaussTIntegrable_const m 1)).sub
      (gaussTIntegrable_const m _)
  have hstep1 := gaussT_mono hint_L (LAppCountsAAux.gaussTIntegrable_real_smul_one m hint_s) hpt
  rw [LAppCountsAAux.gaussT_real_smul_one] at hstep1
  have hts_eval : gaussTs m (fun g => (sFun g : ℂ)) =
      (((2 * (d + u) / h + α / h * ((h ^ 2 + m) * (h ^ 2 + m + 1) + (h + ‖M‖) ^ 2) : ℝ) : ℂ) • 1) +
        (((2 * α * h)⁻¹ : ℝ) : ℂ) • ∑ z ∈ sphereNet c, gaussTs m (fun g => (ind z g : ℂ)) := by
    have h1 := gaussTsIntegrable_const (ι := c × c) m (c0 : ℂ)
    have h2 := (LAppCountsAAux.gaussTsIntegrable_gaussNormSq_sq (c := c) m).const_mul
      ((α / h : ℝ) : ℂ)
    have h3 := (gaussTsIntegrable_sum _ hint_ind).const_mul (((2 * α * h)⁻¹ : ℝ) : ℂ)
    rw [hs_eq, gaussTs_add (h1.add h2) h3, gaussTs_add h1 h2, gaussTs_const,
      gaussTs_const_mul, gaussTs_gaussNormSq_sq_prod, gaussTs_const_mul,
      gaussTs_sum _ hint_ind, smul_smul, ← add_smul]
    congr 2; dsimp [c0]; push_cast [h]; ring
  have htail_sum : ∑ z ∈ sphereNet c, gaussTs m (fun g => (ind z g : ℂ)) ≤
      ∑ z ∈ sphereNet c,
        ((∑ K ∈ (Finset.range (m + 1)).filter (fun K : ℕ => d < |(K : ℝ) - reQuad M z|),
            countProj m (star (WithLp.ofLp z)) K) +
          ((2 * Real.exp (-(u ^ 2 / (2 * (h + m + u)))) : ℝ) : ℂ) • 1) := by
    refine Finset.sum_le_sum fun z hz => ?_
    have hz1 := LAppCountsAAux.star_star_dotProduct_star_eq_one
      (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz))
    have hi := gaussTs_indicator_abs_gaussDirVar_sub_le m hz1 (reQuad M z) hd hu
    have hfeq : (fun g : c × c → ℂ => (ind z g : ℂ)) = fun g =>
        if d + u ≤ |gaussDirVar (star (WithLp.ofLp z)) g - ((Fintype.card c : ℝ) + reQuad M z)|
          then (1 : ℂ) else 0 := by
      funext g; dsimp [ind, h]; split_ifs <;> simp
    rw [hfeq]
    exact hi
  have hstep2 : gaussTs m (fun g => (sFun g : ℂ)) ≤
      (((2 * (d + u) / h +
          α / h * ((h ^ 2 + m) * (h ^ 2 + m + 1) + (h + ‖M‖) ^ 2) +
          ((sphereNet c).card : ℝ) / (α * h) *
            Real.exp (-(u ^ 2 / (2 * (h + m + u))))) : ℝ) : ℂ) • 1 +
        (((2 * α * h)⁻¹ : ℝ) : ℂ) •
          ∑ z ∈ sphereNet c,
            ∑ K ∈ (Finset.range (m + 1)).filter (fun K : ℕ => d < |(K : ℝ) - reQuad M z|),
              countProj m (star (WithLp.ofLp z)) K := by
    rw [hts_eval]
    have hsmul_le : (((2 * α * h)⁻¹ : ℝ) : ℂ) • ∑ z ∈ sphereNet c, gaussTs m (fun g => (ind z g : ℂ)) ≤
        (((2 * α * h)⁻¹ : ℝ) : ℂ) • ∑ z ∈ sphereNet c,
          ((∑ K ∈ (Finset.range (m + 1)).filter (fun K : ℕ => d < |(K : ℝ) - reQuad M z|),
              countProj m (star (WithLp.ofLp z)) K) +
            ((2 * Real.exp (-(u ^ 2 / (2 * (h + m + u)))) : ℝ) : ℂ) • 1) := by
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.1 htail_sum).smul (Complex.zero_le_real.mpr (by positivity))
    refine (add_le_add le_rfl hsmul_le).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_add,
      smul_smul, smul_smul, show ∀ x y z : Matrix _ _ ℂ, x + (y + z) = (x + z) + y from
        fun x y z => by abel, ← add_smul]
    congr 2
    push_cast
    have hne : (2 * α * h : ℝ) ≠ 0 := by positivity
    have hne' : (α * h : ℝ) ≠ 0 := by positivity
    field_simp [hne, hne']
  refine hstep1.trans ((LAppCountsAAux.one_kronecker_le_one_kronecker hstep2).trans_eq ?_)
  rw [Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.one_kronecker_one,
    Matrix.kronecker_smul, LAppCountsAAux.one_kronecker_sum]

end SiteBellBounds

/-! ### Lifting to register layouts `TC.Regs Ω L k` -/

section RegisterLift

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ} (ℛ : TC.Regs Ω L k)

/-- The iterated joint partial field of `m` register addresses `p : Fin m → TC.Addr L`, valued in
`QIT.TensorPower (TC.Dat k) m`. -/
def sitesLens : ∀ {m : ℕ}, (Fin m → TC.Addr L) → TC.Lens Ω (QIT.TensorPower (TC.Dat k) m)
  | 0, _ => LAppCountsAAux.unitLens
  | _ + 1, p => (ℛ.lens (p 0)).pair (sitesLens (fun t => p t.succ))

omit [Fintype Ω] [DecidableEq Ω] in
/-- A register `Y` outside the image of `p` is independent of `sitesLens ℛ p`. -/
theorem indep_sitesLens {Y : TC.Addr L} :
    ∀ {m : ℕ} (p : Fin m → TC.Addr L), (∀ t, Y ≠ p t) → (ℛ.lens Y).Indep (sitesLens ℛ p)
  | 0, _, _ => LAppCountsAAux.indep_unitLens _
  | _ + 1, p, hY =>
      (ℛ.indep Y (p 0) (hY 0)).pair_right
        (indep_sitesLens (fun t => p t.succ) fun t => hY t.succ)

omit [Fintype Ω] [DecidableEq Ω] in
/-- `sitesLens ℛ p` is lawful whenever `p` is injective. -/
theorem sitesLens_lawful :
    ∀ {m : ℕ} (p : Fin m → TC.Addr L), Function.Injective p → (sitesLens ℛ p).Lawful
  | 0, _, _ => LAppCountsAAux.unitLens_lawful
  | _ + 1, p, hp =>
      (ℛ.lawful (p 0)).pair
        (sitesLens_lawful (fun t => p t.succ) fun _ _ h => Fin.succ_injective _ (hp h))
        (indep_sitesLens ℛ (fun t => p t.succ) fun t h => Fin.succ_ne_zero t (hp h.symm))

/-- Joint partial field of a center register `Y` and `m` partner registers `p`. -/
def centerSitesLens (Y : TC.Addr L) {m : ℕ} (p : Fin m → TC.Addr L) :
    TC.Lens Ω (TC.Dat k × QIT.TensorPower (TC.Dat k) m) :=
  (ℛ.lens Y).pair (sitesLens ℛ p)

omit [Fintype Ω] [DecidableEq Ω] in
theorem centerSitesLens_lawful {Y : TC.Addr L} {m : ℕ} {p : Fin m → TC.Addr L}
    (hp : Function.Injective p) (hY : ∀ t, Y ≠ p t) :
    (centerSitesLens ℛ Y p).Lawful :=
  (ℛ.lawful Y).pair (sitesLens_lawful ℛ p hp) (indep_sitesLens ℛ p hY)

/-- **Presence projector `Π_S = ∏_{a ∈ S} op1 a 1`** onto configurations where every register in
the finset `S` holds data (equals `1` when `S = ∅`). -/
def regPresProj (S : Finset (TC.Addr L)) : Matrix Ω Ω ℂ :=
  S.noncommProd (fun a => ℛ.op1 a 1) (fun _ _ _ _ h => ℛ.op1_commute h 1 1)

/-- For `A ⊆ S` and `z : TC.Dat k → ℂ`, the ordering-independent product of `(|z⟩⟨z|)_a` on
`a ∈ A` and `(1 - |z⟩⟨z|)_a` on `a ∈ S \ A`. -/
def regDirWord (S A : Finset (TC.Addr L)) (z : TC.Dat k → ℂ) : Matrix Ω Ω ℂ :=
  S.noncommProd
    (fun a => ℛ.op1 a (if a ∈ A then Matrix.vecMulVec z (star z) else 1 - Matrix.vecMulVec z (star z)))
    (fun _ _ _ _ h => ℛ.op1_commute h _ _)

/-- **Register-level count projection** on a finset `S` of registers in direction `z`: the sum of
`regDirWord ℛ S A z` over all `K`-element subsets `A ⊆ S`. -/
def regCountProj (S : Finset (TC.Addr L)) (z : TC.Dat k → ℂ) (K : ℕ) : Matrix Ω Ω ℂ :=
  ∑ A ∈ S.powersetCard K, regDirWord ℛ S A z

theorem regPresProj_isHermitian (S : Finset (TC.Addr L)) : (regPresProj ℛ S).IsHermitian := by
  induction S using Finset.induction_on with
  | empty =>
    rw [regPresProj, Finset.noncommProd_empty]
    exact Matrix.isHermitian_one
  | @insert a S ha ih =>
    rw [regPresProj, Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    have hcomm : Commute (ℛ.op1 a 1) (regPresProj ℛ S) := by
      rw [regPresProj]
      refine Finset.noncommProd_commute _ _ _ _ (fun b hb => ?_)
      have hne : a ≠ b := fun h => ha (h ▸ hb)
      exact ℛ.op1_commute hne 1 1
    show (ℛ.op1 a 1 * regPresProj ℛ S)ᴴ = ℛ.op1 a 1 * regPresProj ℛ S
    rw [Matrix.conjTranspose_mul, ih.eq, (ℛ.op1_isHermitian a Matrix.isHermitian_one).eq,
      hcomm.eq]

theorem regPresProj_mul_self (S : Finset (TC.Addr L)) :
    regPresProj ℛ S * regPresProj ℛ S = regPresProj ℛ S := by
  induction S using Finset.induction_on with
  | empty => simp [regPresProj]
  | @insert a S ha ih =>
    rw [regPresProj, Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    have hcomm : Commute (ℛ.op1 a 1) (regPresProj ℛ S) := by
      rw [regPresProj]
      exact Finset.noncommProd_commute _ _ _ _ fun b hb =>
        ℛ.op1_commute (show a ≠ b from fun h => ha (h ▸ hb)) 1 1
    have hsq : ℛ.op1 a 1 * ℛ.op1 a 1 = ℛ.op1 a 1 := by rw [← ℛ.op1_mul, Matrix.one_mul]
    calc ℛ.op1 a 1 * regPresProj ℛ S * (ℛ.op1 a 1 * regPresProj ℛ S)
        = (ℛ.op1 a 1 * ℛ.op1 a 1) * (regPresProj ℛ S * regPresProj ℛ S) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc (regPresProj ℛ S), ← hcomm.eq,
              Matrix.mul_assoc, Matrix.mul_assoc]
      _ = ℛ.op1 a 1 * regPresProj ℛ S := by rw [hsq, ih]

theorem regPresProj_le_one (S : Finset (TC.Addr L)) : regPresProj ℛ S ≤ 1 := by
  rw [Matrix.le_iff]
  have hH : (1 - regPresProj ℛ S)ᴴ = 1 - regPresProj ℛ S :=
    (Matrix.isHermitian_one.sub (regPresProj_isHermitian ℛ S)).eq
  have hsq : (1 - regPresProj ℛ S) * (1 - regPresProj ℛ S) = 1 - regPresProj ℛ S := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      regPresProj_mul_self]
    abel
  rw [← hsq]
  nth_rw 1 [← hH]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem regPresProj_commute_op1 (S : Finset (TC.Addr L)) {a : TC.Addr L} (ha : a ∉ S)
    (M : CMatrix (TC.Dat k)) : Commute (regPresProj ℛ S) (ℛ.op1 a M) := by
  rw [regPresProj]
  exact (Finset.noncommProd_commute _ _ _ _ fun b hb =>
    ℛ.op1_commute (show a ≠ b from fun h => ha (h ▸ hb)) M 1).symm

private theorem regPresProj_commute_op1_all (S : Finset (TC.Addr L)) (a : TC.Addr L)
    (M : CMatrix (TC.Dat k)) : Commute (regPresProj ℛ S) (ℛ.op1 a M) := by
  show Commute (S.noncommProd (fun b => ℛ.op1 b 1) (fun _ _ _ _ h => ℛ.op1_commute h 1 1))
    (ℛ.op1 a M)
  refine (Finset.noncommProd_commute _ _ _ _ fun b _ => ?_).symm
  by_cases hab : b = a
  · subst hab
    show ℛ.op1 b M * ℛ.op1 b 1 = ℛ.op1 b 1 * ℛ.op1 b M
    rw [← ℛ.op1_mul, ← ℛ.op1_mul, Matrix.one_mul, Matrix.mul_one]
  · exact ℛ.op1_commute (Ne.symm hab) M 1

private theorem regDirWord_commute_op1 (S A : Finset (TC.Addr L)) {a : TC.Addr L} (ha : a ∉ S)
    (z : TC.Dat k → ℂ) (M : CMatrix (TC.Dat k)) : Commute (regDirWord ℛ S A z) (ℛ.op1 a M) := by
  rw [regDirWord]
  exact (Finset.noncommProd_commute _ _ _ _ fun b hb =>
    ℛ.op1_commute (show a ≠ b from fun h => ha (h ▸ hb)) M _).symm

private theorem regDirWord_isHermitian (S A : Finset (TC.Addr L)) (z : TC.Dat k → ℂ) :
    (regDirWord ℛ S A z).IsHermitian := by
  induction S using Finset.induction_on with
  | empty =>
    rw [regDirWord, Finset.noncommProd_empty]
    exact Matrix.isHermitian_one
  | @insert a S ha ih =>
    rw [regDirWord, Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    have hfac : (ℛ.op1 a (if a ∈ A then Matrix.vecMulVec z (star z)
        else 1 - Matrix.vecMulVec z (star z))).IsHermitian := by
      refine ℛ.op1_isHermitian a ?_
      split_ifs
      · exact (Matrix.posSemidef_vecMulVec_self_star z).isHermitian
      · exact Matrix.isHermitian_one.sub (Matrix.posSemidef_vecMulVec_self_star z).isHermitian
    have hcomm := regDirWord_commute_op1 ℛ S A ha z
      (if a ∈ A then Matrix.vecMulVec z (star z) else 1 - Matrix.vecMulVec z (star z))
    show (ℛ.op1 a _ * regDirWord ℛ S A z)ᴴ = _
    rw [Matrix.conjTranspose_mul, ih.eq, hfac.eq, hcomm.eq]
    rfl

private theorem regDirWord_congr (S : Finset (TC.Addr L)) {A B : Finset (TC.Addr L)}
    (h : A ∩ S = B ∩ S) (z : TC.Dat k → ℂ) :
    regDirWord ℛ S A z = regDirWord ℛ S B z := by
  rw [regDirWord, regDirWord]
  refine Finset.noncommProd_congr rfl (fun a ha => ?_) _
  have hiff : a ∈ A ↔ a ∈ B := by
    have := Finset.ext_iff.mp h a
    simpa [ha] using this
  simp [hiff]

private theorem regDirWord_mul_regDirWord (S : Finset (TC.Addr L)) {A B : Finset (TC.Addr L)}
    (hA : A ⊆ S) (hB : B ⊆ S) {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1) :
    regDirWord ℛ S A z * regDirWord ℛ S B z = if A = B then regDirWord ℛ S A z else 0 := by
  induction S using Finset.induction_on generalizing A B with
  | empty =>
    have hAe : A = ∅ := Finset.subset_empty.mp hA
    have hBe : B = ∅ := Finset.subset_empty.mp hB
    subst hAe; subst hBe
    simp [regDirWord]
  | @insert a S ha ih =>
    let P : CMatrix (TC.Dat k) := Matrix.vecMulVec z (star z)
    let Q (b : Bool) : CMatrix (TC.Dat k) := if b then P else 1 - P
    have hQQ : ∀ b₁ b₂, Q b₁ * Q b₂ = if b₁ = b₂ then Q b₁ else 0 := by
      have hPP : P * P = P := by dsimp [P]; rw [Matrix.vecMulVec_mul_vecMulVec, hz, one_smul]
      intro b₁ b₂; cases b₁ <;> cases b₂ <;>
        simp [Q, Matrix.sub_mul, Matrix.mul_sub, hPP]
    have hAs : A.erase a ⊆ S := by
      intro x hx
      have := hA (Finset.mem_of_mem_erase hx)
      exact (Finset.mem_insert.mp this).resolve_left (Finset.ne_of_mem_erase hx)
    have hBs : B.erase a ⊆ S := by
      intro x hx
      have := hB (Finset.mem_of_mem_erase hx)
      exact (Finset.mem_insert.mp this).resolve_left (Finset.ne_of_mem_erase hx)
    have hAw : regDirWord ℛ S A z = regDirWord ℛ S (A.erase a) z :=
      regDirWord_congr ℛ S (by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨hxA, hxS⟩; exact ⟨⟨fun h => ha (h ▸ hxS), hxA⟩, hxS⟩
        · rintro ⟨⟨_, hxA⟩, hxS⟩; exact ⟨hxA, hxS⟩) z
    have hBw : regDirWord ℛ S B z = regDirWord ℛ S (B.erase a) z :=
      regDirWord_congr ℛ S (by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨hxB, hxS⟩; exact ⟨⟨fun h => ha (h ▸ hxS), hxB⟩, hxS⟩
        · rintro ⟨⟨_, hxB⟩, hxS⟩; exact ⟨hxB, hxS⟩) z
    rw [regDirWord, Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      regDirWord, Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    have hQA : (if a ∈ A then P else 1 - P) = Q (decide (a ∈ A)) := by
      by_cases h : a ∈ A <;> simp [Q, h]
    have hQB : (if a ∈ B then P else 1 - P) = Q (decide (a ∈ B)) := by
      by_cases h : a ∈ B <;> simp [Q, h]
    change ℛ.op1 a (if a ∈ A then P else 1 - P) * regDirWord ℛ S A z *
        (ℛ.op1 a (if a ∈ B then P else 1 - P) * regDirWord ℛ S B z) = _
    rw [hQA, hQB]
    have hrearr :
        ℛ.op1 a (Q (decide (a ∈ A))) * regDirWord ℛ S A z *
          (ℛ.op1 a (Q (decide (a ∈ B))) * regDirWord ℛ S B z) =
        ℛ.op1 a (Q (decide (a ∈ A)) * Q (decide (a ∈ B))) *
          (regDirWord ℛ S (A.erase a) z * regDirWord ℛ S (B.erase a) z) := by
      rw [← hAw, ← hBw, Matrix.mul_assoc,
        ← Matrix.mul_assoc (regDirWord ℛ S A z),
        (regDirWord_commute_op1 ℛ S A ha z (Q (decide (a ∈ B)))).eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc (ℛ.op1 a _), ← ℛ.op1_mul]
    rw [hrearr, hQQ, ih hAs hBs]
    by_cases haAB : decide (a ∈ A) = decide (a ∈ B)
    · rw [if_pos haAB]
      have ha_iff : a ∈ A ↔ a ∈ B := by simpa using haAB
      by_cases her : A.erase a = B.erase a
      · have hAB : A = B := by
          ext x
          by_cases hx : x = a
          · subst hx; exact ha_iff
          · have := Finset.ext_iff.mp her x
            simpa [hx] using this
        rw [if_pos her, if_pos hAB]
        congr 1
        exact hAw.symm
      · have hAB : A ≠ B := fun h => her (by rw [h])
        rw [if_neg her, if_neg hAB, Matrix.mul_zero]
    · have hAB : A ≠ B := fun h => haAB (by rw [h])
      rw [if_neg haAB, if_neg hAB, ℛ.op1_zero, Matrix.zero_mul]

private theorem sum_regDirWord (S : Finset (TC.Addr L)) (z : TC.Dat k → ℂ) :
    ∑ A ∈ S.powerset, regDirWord ℛ S A z = regPresProj ℛ S := by
  induction S using Finset.induction_on with
  | empty => simp [regDirWord, regPresProj]
  | @insert a S ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ A ∈ S.powerset, regDirWord ℛ (insert a S) A z =
          ℛ.op1 a (1 - Matrix.vecMulVec z (star z)) * regPresProj ℛ S := by
        calc ∑ A ∈ S.powerset, regDirWord ℛ (insert a S) A z
            = ∑ A ∈ S.powerset, ℛ.op1 a (1 - Matrix.vecMulVec z (star z)) * regDirWord ℛ S A z := by
                refine Finset.sum_congr rfl fun A hA => ?_
                have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
                rw [regDirWord, Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
                simp [haA, regDirWord]
          _ = ℛ.op1 a (1 - Matrix.vecMulVec z (star z)) *
                ∑ A ∈ S.powerset, regDirWord ℛ S A z := by rw [← Matrix.mul_sum]
          _ = ℛ.op1 a (1 - Matrix.vecMulVec z (star z)) * regPresProj ℛ S := by rw [ih]
      have h2 : ∑ A ∈ S.powerset.image (insert a), regDirWord ℛ (insert a S) A z =
          ℛ.op1 a (Matrix.vecMulVec z (star z)) * regPresProj ℛ S := by
        rw [Finset.sum_image]
        · calc ∑ A ∈ S.powerset, regDirWord ℛ (insert a S) (insert a A) z
              = ∑ A ∈ S.powerset, ℛ.op1 a (Matrix.vecMulVec z (star z)) * regDirWord ℛ S A z := by
                  refine Finset.sum_congr rfl fun A hA => ?_
                  rw [regDirWord, Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
                  simp only [Finset.mem_insert_self, ↓reduceIte]
                  congr 1
                  exact regDirWord_congr ℛ S (by
                    ext x; simp only [Finset.mem_inter, Finset.mem_insert]
                    constructor
                    · rintro ⟨rfl | hxA, hxS⟩
                      · exact absurd hxS ha
                      · exact ⟨hxA, hxS⟩
                    · rintro ⟨hxA, hxS⟩; exact ⟨Or.inr hxA, hxS⟩) z
            _ = ℛ.op1 a (Matrix.vecMulVec z (star z)) *
                  ∑ A ∈ S.powerset, regDirWord ℛ S A z := by rw [← Matrix.mul_sum]
            _ = ℛ.op1 a (Matrix.vecMulVec z (star z)) * regPresProj ℛ S := by rw [ih]
        · intro A hA B hB hEq
          have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
          have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
          have := congrArg (fun T => T.erase a) hEq
          simpa [Finset.erase_insert haA, Finset.erase_insert haB] using this
      rw [h1, h2, ← Matrix.add_mul, ← ℛ.op1_add, sub_add_cancel]
      conv_rhs => rw [regPresProj, Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
      rfl
    · rw [Finset.disjoint_left]
      intro A hA hA'
      obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp hA'
      exact ha (Finset.mem_powerset.mp hA (Finset.mem_insert_self a B))

theorem regCountProj_isHermitian (S : Finset (TC.Addr L)) (z : TC.Dat k → ℂ) (K : ℕ) :
    (regCountProj ℛ S z K).IsHermitian := by
  show (∑ A ∈ S.powersetCard K, regDirWord ℛ S A z)ᴴ = _
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun A _ => (regDirWord_isHermitian ℛ S A z).eq

theorem regCountProj_mul_regCountProj (S : Finset (TC.Addr L)) {z : TC.Dat k → ℂ}
    (hz : star z ⬝ᵥ z = 1) (K K' : ℕ) :
    regCountProj ℛ S z K * regCountProj ℛ S z K' =
      if K = K' then regCountProj ℛ S z K else 0 := by
  rw [regCountProj, regCountProj, Matrix.sum_mul]
  have hinner : ∀ A ∈ S.powersetCard K,
      regDirWord ℛ S A z * ∑ B ∈ S.powersetCard K', regDirWord ℛ S B z =
        if K = K' then regDirWord ℛ S A z else 0 := by
    intro A hA
    obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.mp hA
    rw [Matrix.mul_sum]
    have hcongr : ∑ B ∈ S.powersetCard K', regDirWord ℛ S A z * regDirWord ℛ S B z =
        ∑ B ∈ S.powersetCard K', if A = B then regDirWord ℛ S A z else 0 :=
      Finset.sum_congr rfl fun B hB =>
        regDirWord_mul_regDirWord ℛ S hAS (Finset.mem_powersetCard.mp hB).1 hz
    rw [hcongr, Finset.sum_ite_eq]
    by_cases hKK : K = K'
    · subst hKK; rw [if_pos hA, if_pos rfl]
    · have hnot : A ∉ S.powersetCard K' := fun h => hKK (hAc.symm.trans (Finset.mem_powersetCard.mp h).2)
      rw [if_neg hnot, if_neg hKK]
  rw [Finset.sum_congr rfl hinner]
  split_ifs <;> simp

theorem regCountProj_posSemidef (S : Finset (TC.Addr L)) {z : TC.Dat k → ℂ}
    (hz : star z ⬝ᵥ z = 1) (K : ℕ) :
    (regCountProj ℛ S z K).PosSemidef := by
  have hH := (regCountProj_isHermitian ℛ S z K).eq
  have hsq : regCountProj ℛ S z K * regCountProj ℛ S z K = regCountProj ℛ S z K := by
    simpa using regCountProj_mul_regCountProj ℛ S hz K K
  rw [← hsq]
  nth_rw 1 [← hH]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem regCountProj_commute_op1 (S : Finset (TC.Addr L)) {a : TC.Addr L} (ha : a ∉ S)
    (z : TC.Dat k → ℂ) (K : ℕ) (M : CMatrix (TC.Dat k)) :
    Commute (regCountProj ℛ S z K) (ℛ.op1 a M) :=
  Commute.sum_left _ _ _ fun A _ => regDirWord_commute_op1 ℛ S A ha z M

theorem sum_regCountProj (S : Finset (TC.Addr L)) (z : TC.Dat k → ℂ) :
    ∑ K ∈ Finset.range (S.card + 1), regCountProj ℛ S z K = regPresProj ℛ S := by
  have hbi : (Finset.range (S.card + 1)).biUnion (fun K => S.powersetCard K) = S.powerset := by
    ext A
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.mem_powerset]
    constructor
    · rintro ⟨K, -, hAS, -⟩; exact hAS
    · intro hAS
      exact ⟨A.card, Nat.lt_succ_of_le (Finset.card_le_card hAS), hAS, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (S.card + 1) : Set ℕ)
      (fun K => S.powersetCard K) := by
    intro K _ K' _ hKK'
    change Disjoint (S.powersetCard K) (S.powersetCard K')
    rw [Finset.disjoint_left]
    intro A hA hA'
    exact hKK' ((Finset.mem_powersetCard.mp hA).2.symm.trans (Finset.mem_powersetCard.mp hA').2)
  rw [← sum_regDirWord ℛ S z, ← hbi, Finset.sum_biUnion hdisj]
  rfl

private theorem sitesLens_op_one :
    ∀ {m : ℕ} (p : Fin m → TC.Addr L), Function.Injective p →
      (sitesLens ℛ p).op (1 : Matrix (QIT.TensorPower (TC.Dat k) m) _ ℂ) =
        regPresProj ℛ (Finset.univ.image p)
  | 0, _, _ => by
    change LAppCountsAAux.unitLens.op (1 : Matrix PUnit PUnit ℂ) = regPresProj ℛ ∅
    rw [LAppCountsAAux.unitLens_op_one]
    simp [regPresProj]
  | m + 1, p, hp => by
    have hps : Function.Injective (fun t : Fin m => p t.succ) :=
      fun _ _ h => Fin.succ_injective _ (hp h)
    have hnot : p 0 ∉ Finset.univ.image (fun t : Fin m => p t.succ) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro t h; exact Fin.succ_ne_zero t (hp h)
    have himg : Finset.univ.image p = insert (p 0) (Finset.univ.image (fun t : Fin m => p t.succ)) := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨i, rfl⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨t, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨t, rfl⟩
      · rintro (rfl | ⟨t, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨t.succ, rfl⟩
    have hpair := TC.Lens.op_pair_kronecker (ℛ.lawful (p 0)) (sitesLens_lawful ℛ _ hps)
      (indep_sitesLens ℛ _ fun t h => Fin.succ_ne_zero t (hp h.symm))
      (1 : CMatrix (TC.Dat k)) (1 : Matrix (QIT.TensorPower (TC.Dat k) m) _ ℂ)
    rw [Matrix.one_kronecker_one] at hpair
    refine hpair.trans ?_
    rw [sitesLens_op_one _ hps, himg]
    conv_rhs => rw [regPresProj, Finset.noncommProd_insert_of_notMem _ _ _ _ hnot]
    rfl

private theorem sitesLens_op_siteProjWord (z : TC.Dat k → ℂ) :
    ∀ {m : ℕ} (p : Fin m → TC.Addr L), Function.Injective p → ∀ (f : Fin m → Bool),
      (sitesLens ℛ p).op (siteProjWord m z f) =
        regDirWord ℛ (Finset.univ.image p)
          ((Finset.univ.filter (fun t : Fin m => f t = true)).image p) z
  | 0, _, _, f => by
    have h1 : siteProjWord 0 z f = (1 : Matrix PUnit PUnit ℂ) := by
      ext u v; cases u; cases v; simp [siteProjWord]
    rw [h1]
    change LAppCountsAAux.unitLens.op (1 : Matrix PUnit PUnit ℂ) = _
    rw [LAppCountsAAux.unitLens_op_one]
    simp [regDirWord]
  | m + 1, p, hp, f => by
    have hps : Function.Injective (fun t : Fin m => p t.succ) :=
      fun _ _ h => Fin.succ_injective _ (hp h)
    have hnot : p 0 ∉ Finset.univ.image (fun t : Fin m => p t.succ) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro t h; exact Fin.succ_ne_zero t (hp h)
    have himg : Finset.univ.image p = insert (p 0) (Finset.univ.image (fun t : Fin m => p t.succ)) := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨i, rfl⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨t, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨t, rfl⟩
      · rintro (rfl | ⟨t, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨t.succ, rfl⟩
    have hsplit : siteProjWord (m + 1) z f =
        (if f 0 then Matrix.vecMulVec z (star z) else 1 - Matrix.vecMulVec z (star z)) ⊗ₖ
          siteProjWord m z (fun t => f t.succ) := by
      ext ⟨a, u⟩ ⟨b, v⟩
      rw [siteProjWord, Matrix.of_apply, Fin.prod_univ_succ, Matrix.kronecker_apply,
        siteProjWord, Matrix.of_apply]
      rfl
    have hmem0 : p 0 ∈ (Finset.univ.filter (fun t : Fin (m + 1) => f t = true)).image p ↔ f 0 = true := by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, heq⟩; rw [hp heq] at hi; exact hi
      · intro h; exact ⟨0, h, rfl⟩
    have hinter :
        ((Finset.univ.filter (fun t : Fin (m + 1) => f t = true)).image p) ∩
          Finset.univ.image (fun t : Fin m => p t.succ) =
        ((Finset.univ.filter (fun t : Fin m => f t.succ = true)).image (fun t => p t.succ)) ∩
          Finset.univ.image (fun t : Fin m => p t.succ) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, ⟨t, ht⟩⟩
        rw [← hp ht] at hi
        exact ⟨⟨t, hi, ht⟩, ⟨t, ht⟩⟩
      · rintro ⟨⟨t, hi, rfl⟩, ⟨t', ht'⟩⟩
        exact ⟨⟨t.succ, hi, rfl⟩, ⟨t', ht'⟩⟩
    have hpair := TC.Lens.op_pair_kronecker (ℛ.lawful (p 0)) (sitesLens_lawful ℛ _ hps)
      (indep_sitesLens ℛ _ fun t h => Fin.succ_ne_zero t (hp h.symm))
      (if f 0 then Matrix.vecMulVec z (star z) else 1 - Matrix.vecMulVec z (star z))
      (siteProjWord m z (fun t => f t.succ))
    rw [sitesLens, hsplit]
    refine hpair.trans ?_
    rw [sitesLens_op_siteProjWord z _ hps _, himg]
    conv_rhs => rw [regDirWord, Finset.noncommProd_insert_of_notMem _ _ _ _ hnot]
    simp only [hmem0]
    change ℛ.op1 (p 0) _ * regDirWord ℛ _ _ z = ℛ.op1 (p 0) _ * regDirWord ℛ _ _ z
    congr 1
    exact (regDirWord_congr ℛ _ hinter z).symm

private theorem sitesLens_op_siteCountProj {m : ℕ} (p : Fin m → TC.Addr L)
    (hp : Function.Injective p) {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1) (K : ℕ) :
    (sitesLens ℛ p).op (siteCountProj m z K) = regCountProj ℛ (Finset.univ.image p) z K := by
  rw [siteCountProj_eq_sum_siteProjWord m hz K, TC.Lens.op_sum, regCountProj]
  refine Finset.sum_bij
    (fun f _ => (Finset.univ.filter (fun t : Fin m => f t = true)).image p) ?_ ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf
    refine Finset.mem_powersetCard.mpr ⟨Finset.image_subset_image (Finset.subset_univ _), ?_⟩
    rw [Finset.card_image_of_injective _ hp, hf.2]
  · intro f₁ _ f₂ _ heq
    dsimp only at heq
    funext t
    have ht : p t ∈ (Finset.univ.filter (fun s : Fin m => f₁ s = true)).image p ↔
        p t ∈ (Finset.univ.filter (fun s : Fin m => f₂ s = true)).image p := by rw [heq]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have h1 : (∃ s, f₁ s = true ∧ p s = p t) ↔ f₁ t = true :=
      ⟨fun ⟨s, hs, hst⟩ => (hp hst) ▸ hs, fun h => ⟨t, h, rfl⟩⟩
    have h2 : (∃ s, f₂ s = true ∧ p s = p t) ↔ f₂ t = true :=
      ⟨fun ⟨s, hs, hst⟩ => (hp hst) ▸ hs, fun h => ⟨t, h, rfl⟩⟩
    rw [h1, h2] at ht
    cases hf1 : f₁ t <;> cases hf2 : f₂ t <;> simp_all
  · intro A hA
    obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.mp hA
    refine ⟨fun t => decide (p t ∈ A), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have himg : (Finset.univ.filter (fun t : Fin m => decide (p t ∈ A) = true)).image p = A := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ht
        · intro hx
          obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp (hAS hx)
          exact ⟨t, hx, rfl⟩
      rw [← Finset.card_image_of_injective _ hp, himg, hAc]
    · ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro hx
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp (hAS hx)
        exact ⟨t, hx, rfl⟩
  · intro f _
    exact sitesLens_op_siteProjWord ℛ z p hp f

private theorem sitesLens_op_siteOp :
    ∀ {m : ℕ} (p : Fin m → TC.Addr L), Function.Injective p → ∀ (t : Fin m) (M : CMatrix (TC.Dat k)),
      (sitesLens ℛ p).op (siteOp m t M) = ℛ.op1 (p t) M * regPresProj ℛ (Finset.univ.image p)
  | 0, _, _, t, _ => Fin.elim0 t
  | m + 1, p, hp, t, M => by
    have hps : Function.Injective (fun s : Fin m => p s.succ) :=
      fun _ _ h => Fin.succ_injective _ (hp h)
    have hnot : p 0 ∉ Finset.univ.image (fun s : Fin m => p s.succ) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro s h; exact Fin.succ_ne_zero s (hp h)
    have himg : Finset.univ.image p = insert (p 0) (Finset.univ.image (fun s : Fin m => p s.succ)) := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨i, rfl⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨s, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨s, rfl⟩
      · rintro (rfl | ⟨s, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨s.succ, rfl⟩
    rw [sitesLens, himg, regPresProj, Finset.noncommProd_insert_of_notMem _ _ _ _ hnot]
    cases t using Fin.cases with
    | zero =>
      have h0 : siteOp (m + 1) 0 M = M ⊗ₖ (1 : Matrix (QIT.TensorPower (TC.Dat k) m) _ ℂ) := by
        ext ⟨a, u⟩ ⟨b, v⟩
        rw [siteOp_apply, Matrix.kronecker_apply, Matrix.one_apply]
        have hiff : (∀ r : Fin (m + 1), r ≠ 0 →
            QIT.tensorPowerEquiv (m + 1) ((a, u) : QIT.TensorPower (TC.Dat k) (m + 1)) r =
              QIT.tensorPowerEquiv (m + 1) ((b, v) : QIT.TensorPower (TC.Dat k) (m + 1)) r) ↔
            u = v := by
          constructor
          · intro h
            refine (QIT.tensorPowerEquiv m).injective (funext fun r' => ?_)
            have := h r'.succ (Fin.succ_ne_zero r')
            simpa [QIT.tensorPowerEquiv_succ_succ] using this
          · rintro rfl r hr
            cases r using Fin.cases with
            | zero => exact absurd rfl hr
            | succ r' => simp [QIT.tensorPowerEquiv_succ_succ]
        by_cases h : u = v
        · rw [if_pos (hiff.mpr h), if_pos h, mul_one]; simp [QIT.tensorPowerEquiv_succ_zero]
        · rw [if_neg (mt hiff.mp h), if_neg h, mul_zero]
      rw [h0]
      have hpair := TC.Lens.op_pair_kronecker (ℛ.lawful (p 0)) (sitesLens_lawful ℛ _ hps)
        (indep_sitesLens ℛ _ fun s h => Fin.succ_ne_zero s (hp h.symm))
        M (1 : Matrix (QIT.TensorPower (TC.Dat k) m) _ ℂ)
      refine hpair.trans ?_
      rw [sitesLens_op_one ℛ _ hps]
      change ℛ.op1 (p 0) M * regPresProj ℛ _ =
        ℛ.op1 (p 0) M * (ℛ.op1 (p 0) 1 * regPresProj ℛ _)
      rw [← Matrix.mul_assoc, ← ℛ.op1_mul, Matrix.mul_one]
    | succ s =>
      have hs : siteOp (m + 1) s.succ M = (1 : CMatrix (TC.Dat k)) ⊗ₖ siteOp m s M := by
        ext ⟨a, u⟩ ⟨b, v⟩
        rw [siteOp_apply, Matrix.kronecker_apply, Matrix.one_apply, siteOp_apply]
        have hiff : (∀ r : Fin (m + 1), r ≠ s.succ →
            QIT.tensorPowerEquiv (m + 1) ((a, u) : QIT.TensorPower (TC.Dat k) (m + 1)) r =
              QIT.tensorPowerEquiv (m + 1) ((b, v) : QIT.TensorPower (TC.Dat k) (m + 1)) r) ↔
            (a = b ∧ ∀ r' : Fin m, r' ≠ s →
              QIT.tensorPowerEquiv m u r' = QIT.tensorPowerEquiv m v r') := by
          constructor
          · intro h
            refine ⟨by simpa [QIT.tensorPowerEquiv_succ_zero] using h 0 (Fin.succ_ne_zero s).symm,
              fun r' hr' => ?_⟩
            have := h r'.succ (fun hc => hr' (Fin.succ_injective _ hc))
            simpa [QIT.tensorPowerEquiv_succ_succ] using this
          · rintro ⟨hab, hrest⟩ r hr
            cases r using Fin.cases with
            | zero => simpa [QIT.tensorPowerEquiv_succ_zero] using hab
            | succ r' =>
              have hr' : r' ≠ s := fun hc => hr (congrArg Fin.succ hc)
              simpa [QIT.tensorPowerEquiv_succ_succ] using hrest r' hr'
        by_cases h : a = b ∧ ∀ r' : Fin m, r' ≠ s →
            QIT.tensorPowerEquiv m u r' = QIT.tensorPowerEquiv m v r'
        · rw [if_pos (hiff.mpr h), if_pos h.1, if_pos h.2, one_mul]
          rfl
        · rw [if_neg (mt hiff.mp h)]
          by_cases hab : a = b
          · rw [if_pos hab, one_mul, if_neg (fun hr => h ⟨hab, hr⟩)]
          · rw [if_neg hab, zero_mul]
      rw [hs]
      have hpair := TC.Lens.op_pair_kronecker (ℛ.lawful (p 0)) (sitesLens_lawful ℛ _ hps)
        (indep_sitesLens ℛ _ fun r h => Fin.succ_ne_zero r (hp h.symm))
        (1 : CMatrix (TC.Dat k)) (siteOp m s M)
      refine hpair.trans ?_
      rw [sitesLens_op_siteOp _ hps s M]
      change ℛ.op1 (p 0) 1 * (ℛ.op1 (p s.succ) M * regPresProj ℛ _) =
        ℛ.op1 (p s.succ) M * (ℛ.op1 (p 0) 1 * regPresProj ℛ _)
      have hne : p 0 ≠ p s.succ := fun h => Fin.succ_ne_zero s (hp h.symm)
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (ℛ.op1_commute hne 1 M).eq]

private theorem centerSitesLens_op_bellSites {Y : TC.Addr L} {m : ℕ} {p : Fin m → TC.Addr L}
    (hp : Function.Injective p) (hY : ∀ t, Y ≠ p t) :
    (centerSitesLens ℛ Y p).op (bellSites (c := TC.Dat k) m) =
      regPresProj ℛ (Finset.univ.image p) * Ssum ℛ Y (Finset.univ.image p) *
        regPresProj ℛ (Finset.univ.image p) := by
  let S := Finset.univ.image p
  have hbell : ∀ a : TC.Addr L, a ≠ Y →
      LC.bellProj (TC.Dat k) =
        (Fintype.card (TC.Dat k) : ℂ)⁻¹ •
          ∑ i : TC.Dat k, ∑ j : TC.Dat k,
            Matrix.single i j (1 : ℂ) ⊗ₖ Matrix.single i j (1 : ℂ) := by
    intro _ _
    ext ⟨x, x'⟩ ⟨y, y'⟩
    simp only [LC.bellProj_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Matrix.kronecker_apply, Matrix.single_apply]
    by_cases h : x = x' ∧ y = y'
    · rw [if_pos h, h.1, h.2, Finset.sum_eq_single x']
      · rw [Finset.sum_eq_single y']
        · simp
        · intro j _ hj; simp [hj]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro i _ hi; simp [hi]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]
      refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ =>
        Finset.sum_eq_zero fun j _ => ?_)).symm
      by_cases h1 : i = x ∧ j = y
      · rw [if_pos h1, one_mul, if_neg]
        rintro ⟨hix, hjy⟩
        exact h ⟨h1.1.symm.trans hix, h1.2.symm.trans hjy⟩
      · rw [if_neg h1, zero_mul]
  have hstep : (centerSitesLens ℛ Y p).op (bellSites (c := TC.Dat k) m) =
      ∑ t : Fin m, ℛ.bellAt Y (p t) * regPresProj ℛ S := by
    rw [bellSites, TC.Lens.op_smul, TC.Lens.op_sum, Finset.smul_sum]
    simp_rw [TC.Lens.op_sum]
    have hterm : ∀ i j : TC.Dat k,
        (centerSitesLens ℛ Y p).op
          (Matrix.single i j (1 : ℂ) ⊗ₖ siteSum m (Matrix.single i j (1 : ℂ))) =
        ∑ t : Fin m, ℛ.op2 Y (p t) (Matrix.single i j (1 : ℂ) ⊗ₖ Matrix.single i j (1 : ℂ)) *
          regPresProj ℛ S := by
      intro i j
      rw [centerSitesLens, TC.Lens.op_pair_kronecker (ℛ.lawful Y) (sitesLens_lawful ℛ p hp)
          (indep_sitesLens ℛ p hY), siteSum, TC.Lens.op_sum, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [sitesLens_op_siteOp ℛ p hp t _, ← Matrix.mul_assoc]
      change ℛ.op1 Y _ * ℛ.op1 (p t) _ * regPresProj ℛ S = _
      rw [ℛ.op1_mul_op1 (hY t)]
    simp_rw [hterm]
    rw [← Finset.smul_sum]
    calc (Fintype.card (TC.Dat k) : ℂ)⁻¹ • ∑ i : TC.Dat k, ∑ j : TC.Dat k,
            ∑ t : Fin m, ℛ.op2 Y (p t) (Matrix.single i j 1 ⊗ₖ Matrix.single i j 1) * regPresProj ℛ S
        = (Fintype.card (TC.Dat k) : ℂ)⁻¹ • ∑ i : TC.Dat k, ∑ t : Fin m, ∑ j : TC.Dat k,
            ℛ.op2 Y (p t) (Matrix.single i j 1 ⊗ₖ Matrix.single i j 1) * regPresProj ℛ S := by
            congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ t : Fin m, ((Fintype.card (TC.Dat k) : ℂ)⁻¹ • ∑ i : TC.Dat k, ∑ j : TC.Dat k,
            ℛ.op2 Y (p t) (Matrix.single i j 1 ⊗ₖ Matrix.single i j 1)) * regPresProj ℛ S := by
            rw [Finset.sum_comm, Finset.smul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [Finset.sum_mul, Matrix.smul_mul]
      _ = ∑ t : Fin m, ℛ.bellAt Y (p t) * regPresProj ℛ S := by
            refine Finset.sum_congr rfl fun t _ => ?_
            congr 1
            rw [TC.Regs.bellAt, hbell (p t) (hY t).symm, ℛ.op2_smul, ℛ.op2_sum]
            congr 1
            exact Finset.sum_congr rfl fun i _ => (ℛ.op2_sum _ _ _ _).symm
  rw [hstep, ← Finset.sum_mul]
  have hSsum : ∑ t : Fin m, ℛ.bellAt Y (p t) = Ssum ℛ Y S := by
    rw [Ssum, Finset.sum_image (fun a _ b _ h => hp h)]
  rw [hSsum]
  have hcomm : Commute (Ssum ℛ Y S) (regPresProj ℛ S) := by
    rw [Ssum]
    refine Commute.sum_left _ _ _ fun a ha => ?_
    have hYa : Y ≠ a := fun h => by
      obtain ⟨t, -, ht⟩ := Finset.mem_image.mp ha
      exact hY t (ht.symm ▸ h)
    rw [regPresProj]
    refine Finset.noncommProd_commute _ _ _ _ fun b _ => ?_
    have h1 : Commute (ℛ.bellAt Y a) (ℛ.op1 b 1) := by
      by_cases hbY : b = Y
      · subst hbY
        show ℛ.bellAt b a * ℛ.op1 b 1 = ℛ.op1 b 1 * ℛ.bellAt b a
        rw [TC.Regs.bellAt, ℛ.op2_mul_op1_left hYa, ℛ.op1_mul_op2_left hYa,
          Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
      · by_cases hba : b = a
        · subst hba
          show ℛ.bellAt Y b * ℛ.op1 b 1 = ℛ.op1 b 1 * ℛ.bellAt Y b
          rw [TC.Regs.bellAt, ℛ.op2_mul_op1_right hYa, ℛ.op1_mul_op2_right hYa,
            Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
        · exact (ℛ.op1_op2_commute hYa hbY hba 1 _).symm
    exact h1
  calc Ssum ℛ Y S * regPresProj ℛ S
      = Ssum ℛ Y S * (regPresProj ℛ S * regPresProj ℛ S) := by rw [regPresProj_mul_self]
    _ = Ssum ℛ Y S * regPresProj ℛ S * regPresProj ℛ S := by rw [Matrix.mul_assoc]
    _ = regPresProj ℛ S * Ssum ℛ Y S * regPresProj ℛ S := by rw [hcomm.eq]

private theorem mul_op1_one_le_of_commute {A : Matrix Ω Ω ℂ} (hA : A.PosSemidef)
    (Y : TC.Addr L) (hcomm : Commute A (ℛ.op1 Y 1)) :
    A * ℛ.op1 Y 1 ≤ A := by
  rw [Matrix.le_iff]
  have hQ : (1 - ℛ.op1 Y 1).PosSemidef := by
    have hH : (1 - ℛ.op1 Y 1)ᴴ = 1 - ℛ.op1 Y 1 :=
      (Matrix.isHermitian_one.sub (ℛ.op1_isHermitian Y Matrix.isHermitian_one)).eq
    have hsq : (1 - ℛ.op1 Y 1) * (1 - ℛ.op1 Y 1) = 1 - ℛ.op1 Y 1 := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        ← ℛ.op1_mul]
      abel
    rw [← hsq]; nth_rw 1 [← hH]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hsub : A - A * ℛ.op1 Y 1 = (1 - ℛ.op1 Y 1)ᴴ * A * (1 - ℛ.op1 Y 1) := by
    have hH : (1 - ℛ.op1 Y 1)ᴴ = 1 - ℛ.op1 Y 1 :=
      (Matrix.isHermitian_one.sub (ℛ.op1_isHermitian Y Matrix.isHermitian_one)).eq
    have hsq : (1 - ℛ.op1 Y 1) * (1 - ℛ.op1 Y 1) = 1 - ℛ.op1 Y 1 := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, ← ℛ.op1_mul]
      abel
    have hcomm' : Commute A (1 - ℛ.op1 Y 1) := (Commute.one_right A).sub_right hcomm
    rw [hH, Matrix.mul_assoc, hcomm'.eq, ← Matrix.mul_assoc, hsq, Matrix.sub_mul,
      Matrix.one_mul, hcomm.eq]
  rw [hsub]
  exact hA.conjTranspose_mul_mul_same _

/-- **One-sided deterministic Bell-sum inequality on registers** (`[H13]` (1)–(4)): lifts
`bellSites_le_countProj` to any register layout `ℛ`, center `Y`, and partner finset `S` with
`Y ∉ S`.  The RHS does not depend on `Y`. -/
theorem regBellSum_le_countProj {Y : TC.Addr L} {S : Finset (TC.Addr L)} (hY : Y ∉ S)
    (K₀ : ℕ) {u α : ℝ} (hu : 0 ≤ u) (hα : 0 < α) :
    let n : ℝ := (2 : ℝ) ^ k
    let m : ℕ := S.card
    regPresProj ℛ S * Ssum ℛ Y S * regPresProj ℛ S ≤
      (((2 * (n + K₀ + u) / n +
          α / (2 * n) * (n ^ 2 + m) * (n ^ 2 + m + 1) +
          ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) *
            Real.exp (-(u ^ 2 / (2 * (n + K₀ + u))))) : ℝ) : ℂ) • regPresProj ℛ S +
        (((2 * α * n)⁻¹ : ℝ) : ℂ) •
          ∑ z ∈ sphereNet (TC.Dat k),
            ∑ K ∈ (Finset.range (m + 1)).filter (fun K => K₀ < K),
              regCountProj ℛ S (WithLp.ofLp z) K := by
  intro n m
  let p : Fin m → TC.Addr L := fun t => (S.equivFin.symm t).1
  have hp : Function.Injective p := fun _ _ h => S.equivFin.symm.injective (Subtype.ext h)
  have hYp : ∀ t, Y ≠ p t := fun t h => hY (h ▸ (S.equivFin.symm t).2)
  have himg : Finset.univ.image p = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, p]
    constructor
    · rintro ⟨t, rfl⟩; exact (S.equivFin.symm t).2
    · intro hx; exact ⟨S.equivFin ⟨x, hx⟩, by simp⟩
  have hcard : (Fintype.card (TC.Dat k) : ℝ) = n := by simp [n]
  have hlift := LAppCountsAAux.lens_op_mono (centerSitesLens_lawful ℛ hp hYp)
    (bellSites_le_countProj (c := TC.Dat k) m K₀ hu hα)
  rw [centerSitesLens_op_bellSites ℛ hp hYp, himg] at hlift
  let c0 : ℝ := 2 * (n + K₀ + u) / n + α / (2 * n) * (n ^ 2 + m) * (n ^ 2 + m + 1) +
    ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * n) *
      Real.exp (-(u ^ 2 / (2 * (n + K₀ + u))))
  have hc0_nn : 0 ≤ c0 := by positivity
  have hRHS : (centerSitesLens ℛ Y p).op
      ((((2 * ((Fintype.card (TC.Dat k) : ℝ) + K₀ + u) / (Fintype.card (TC.Dat k) : ℝ) +
          α / (2 * (Fintype.card (TC.Dat k) : ℝ)) * ((Fintype.card (TC.Dat k) : ℝ) ^ 2 + m) *
            ((Fintype.card (TC.Dat k) : ℝ) ^ 2 + m + 1) +
          ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * (Fintype.card (TC.Dat k) : ℝ)) *
            Real.exp (-(u ^ 2 / (2 * ((Fintype.card (TC.Dat k) : ℝ) + K₀ + u))))) : ℝ) : ℂ) • 1 +
        (((2 * α * (Fintype.card (TC.Dat k) : ℝ))⁻¹ : ℝ) : ℂ) •
          ∑ z ∈ sphereNet (TC.Dat k),
            (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) ⊗ₖ
              ∑ K ∈ (Finset.range (m + 1)).filter (fun K => K₀ < K),
                siteCountProj m (WithLp.ofLp z) K) =
      (c0 : ℂ) • (regPresProj ℛ S * ℛ.op1 Y 1) +
        (((2 * α * n)⁻¹ : ℝ) : ℂ) •
          ∑ z ∈ sphereNet (TC.Dat k),
            ∑ K ∈ (Finset.range (m + 1)).filter (fun K => K₀ < K),
              regCountProj ℛ S (WithLp.ofLp z) K * ℛ.op1 Y 1 := by
    rw [hcard, TC.Lens.op_add, TC.Lens.op_smul, TC.Lens.op_smul, TC.Lens.op_sum]
    congr 1
    · rw [← Matrix.one_kronecker_one, centerSitesLens,
        TC.Lens.op_pair_kronecker (ℛ.lawful Y) (sitesLens_lawful ℛ p hp)
          (indep_sitesLens ℛ p hYp),
        sitesLens_op_one ℛ p hp, himg]
      change _ • (ℛ.op1 Y 1 * regPresProj ℛ S) = _
      rw [(regPresProj_commute_op1 ℛ S hY 1).eq]
    · congr 1
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz1 := LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz)
      rw [centerSitesLens,
        TC.Lens.op_pair_kronecker (ℛ.lawful Y) (sitesLens_lawful ℛ p hp)
          (indep_sitesLens ℛ p hYp),
        TC.Lens.op_sum, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [sitesLens_op_siteCountProj ℛ p hp hz1 K, himg]
      exact (regCountProj_commute_op1 ℛ S hY _ K 1).symm.eq
  rw [hRHS] at hlift
  have h1 : (c0 : ℂ) • (regPresProj ℛ S * ℛ.op1 Y 1) ≤ (c0 : ℂ) • regPresProj ℛ S := by
    have hP : (regPresProj ℛ S).PosSemidef := by
      have hH := (regPresProj_isHermitian ℛ S).eq
      rw [← regPresProj_mul_self ℛ S]; nth_rw 1 [← hH]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.1 (mul_op1_one_le_of_commute ℛ hP Y (regPresProj_commute_op1 ℛ S hY 1))).smul
      (Complex.zero_le_real.mpr hc0_nn)
  have h2 : (((2 * α * n)⁻¹ : ℝ) : ℂ) •
      ∑ z ∈ sphereNet (TC.Dat k),
        ∑ K ∈ (Finset.range (m + 1)).filter (fun K => K₀ < K),
          regCountProj ℛ S (WithLp.ofLp z) K * ℛ.op1 Y 1 ≤
      (((2 * α * n)⁻¹ : ℝ) : ℂ) •
        ∑ z ∈ sphereNet (TC.Dat k),
          ∑ K ∈ (Finset.range (m + 1)).filter (fun K => K₀ < K),
            regCountProj ℛ S (WithLp.ofLp z) K := by
    rw [Matrix.le_iff, ← smul_sub]
    refine (Matrix.le_iff.1 (Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun K _ => ?_)).smul
      (Complex.zero_le_real.mpr (by positivity))
    have hz1 := LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz)
    exact mul_op1_one_le_of_commute ℛ (regCountProj_posSemidef ℛ S hz1 K) Y
      (regCountProj_commute_op1 ℛ S hY _ K 1)
  exact hlift.trans (add_le_add h1 h2)

open Classical in
/-- **Centered deterministic Bell-sum inequality on registers** (for `LAppUncorrected`, `[H14]`
(1)–(2)): lifts `bellSites_sub_le_countProj` to any register layout `ℛ`, center `Y`, partner
finset `S` (`Y ∉ S`), and Hermitian matrix `M : CMatrix (TC.Dat k)`. -/
theorem regBellSum_sub_le_countProj {Y : TC.Addr L} {S : Finset (TC.Addr L)} (hY : Y ∉ S)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) {d u α : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hα : 0 < α) :
    let n : ℝ := (2 : ℝ) ^ k
    let m : ℕ := S.card
    regPresProj ℛ S * Ssum ℛ Y S * regPresProj ℛ S -
        ((n⁻¹ : ℝ) : ℂ) • (ℛ.op1 Y M * regPresProj ℛ S) ≤
      (((2 * (d + u) / n +
          α / n * ((n ^ 2 + m) * (n ^ 2 + m + 1) + (n + ‖M‖) ^ 2) +
          ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
            Real.exp (-(u ^ 2 / (2 * (n + m + u))))) : ℝ) : ℂ) • regPresProj ℛ S +
        (((2 * α * n)⁻¹ : ℝ) : ℂ) •
          ∑ z ∈ sphereNet (TC.Dat k),
            ∑ K ∈ (Finset.range (m + 1)).filter (fun K : ℕ => d < |(K : ℝ) - reQuad M z|),
              regCountProj ℛ S (star (WithLp.ofLp z)) K := by
  intro n m
  let p : Fin m → TC.Addr L := fun t => (S.equivFin.symm t).1
  have hp : Function.Injective p := fun _ _ h => S.equivFin.symm.injective (Subtype.ext h)
  have hYp : ∀ t, Y ≠ p t := fun t h => hY (h ▸ (S.equivFin.symm t).2)
  have himg : Finset.univ.image p = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, p]
    constructor
    · rintro ⟨t, rfl⟩; exact (S.equivFin.symm t).2
    · intro hx; exact ⟨S.equivFin ⟨x, hx⟩, by simp⟩
  have hcard : (Fintype.card (TC.Dat k) : ℝ) = n := by simp [n]
  have hlift := LAppCountsAAux.lens_op_mono (centerSitesLens_lawful ℛ hp hYp)
    (bellSites_sub_le_countProj (c := TC.Dat k) m hM hd hu hα)
  rw [TC.Lens.op_sub, TC.Lens.op_smul, centerSitesLens_op_bellSites ℛ hp hYp,
    centerSitesLens, TC.Lens.op_pair_kronecker (ℛ.lawful Y) (sitesLens_lawful ℛ p hp)
      (indep_sitesLens ℛ p hYp),
    sitesLens_op_one ℛ p hp, himg, hcard] at hlift
  let c0 : ℝ := 2 * (d + u) / n + α / n * ((n ^ 2 + m) * (n ^ 2 + m + 1) + (n + ‖M‖) ^ 2) +
    ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
      Real.exp (-(u ^ 2 / (2 * (n + m + u))))
  have hc0_nn : 0 ≤ c0 := by positivity
  have hRHS' : ((ℛ.lens Y).pair (sitesLens ℛ p)).op
      ((((2 * (d + u) / n +
          α / n * ((n ^ 2 + m) * (n ^ 2 + m + 1) + (n + ‖M‖) ^ 2) +
          ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
            Real.exp (-(u ^ 2 / (2 * (n + m + u))))) : ℝ) : ℂ) • 1 +
        (((2 * α * n)⁻¹ : ℝ) : ℂ) •
          ∑ z ∈ sphereNet (TC.Dat k),
            (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) ⊗ₖ
              ∑ K ∈ (Finset.range (m + 1)).filter (fun K : ℕ => d < |(K : ℝ) - reQuad M z|),
                siteCountProj m (star (WithLp.ofLp z)) K) =
      (c0 : ℂ) • (regPresProj ℛ S * ℛ.op1 Y 1) +
        (((2 * α * n)⁻¹ : ℝ) : ℂ) •
          ∑ z ∈ sphereNet (TC.Dat k),
            ∑ K ∈ (Finset.range (m + 1)).filter (fun K : ℕ => d < |(K : ℝ) - reQuad M z|),
              regCountProj ℛ S (star (WithLp.ofLp z)) K * ℛ.op1 Y 1 := by
    rw [TC.Lens.op_add, TC.Lens.op_smul, TC.Lens.op_smul, TC.Lens.op_sum]
    congr 1
    · rw [← Matrix.one_kronecker_one,
        TC.Lens.op_pair_kronecker (ℛ.lawful Y) (sitesLens_lawful ℛ p hp)
          (indep_sitesLens ℛ p hYp),
        sitesLens_op_one ℛ p hp, himg]
      change _ • (ℛ.op1 Y 1 * regPresProj ℛ S) = _
      rw [(regPresProj_commute_op1 ℛ S hY 1).eq]
    · congr 1
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz1 := LAppCountsAAux.star_star_dotProduct_star_eq_one
        (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz))
      rw [TC.Lens.op_pair_kronecker (ℛ.lawful Y) (sitesLens_lawful ℛ p hp)
          (indep_sitesLens ℛ p hYp),
        TC.Lens.op_sum, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [sitesLens_op_siteCountProj ℛ p hp hz1 K, himg]
      exact (regCountProj_commute_op1 ℛ S hY _ K 1).symm.eq
  rw [hRHS'] at hlift
  have h1 : (c0 : ℂ) • (regPresProj ℛ S * ℛ.op1 Y 1) ≤ (c0 : ℂ) • regPresProj ℛ S := by
    have hP : (regPresProj ℛ S).PosSemidef := by
      have hH := (regPresProj_isHermitian ℛ S).eq
      rw [← regPresProj_mul_self ℛ S]; nth_rw 1 [← hH]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.1 (mul_op1_one_le_of_commute ℛ hP Y (regPresProj_commute_op1 ℛ S hY 1))).smul
      (Complex.zero_le_real.mpr hc0_nn)
  have h2 : (((2 * α * n)⁻¹ : ℝ) : ℂ) •
      ∑ z ∈ sphereNet (TC.Dat k),
        ∑ K ∈ (Finset.range (m + 1)).filter (fun K : ℕ => d < |(K : ℝ) - reQuad M z|),
          regCountProj ℛ S (star (WithLp.ofLp z)) K * ℛ.op1 Y 1 ≤
      (((2 * α * n)⁻¹ : ℝ) : ℂ) •
        ∑ z ∈ sphereNet (TC.Dat k),
          ∑ K ∈ (Finset.range (m + 1)).filter (fun K : ℕ => d < |(K : ℝ) - reQuad M z|),
            regCountProj ℛ S (star (WithLp.ofLp z)) K := by
    rw [Matrix.le_iff, ← smul_sub]
    refine (Matrix.le_iff.1 (Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun K _ => ?_)).smul
      (Complex.zero_le_real.mpr (by positivity))
    have hz1 := LAppCountsAAux.star_star_dotProduct_star_eq_one
      (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz))
    exact mul_op1_one_le_of_commute ℛ (regCountProj_posSemidef ℛ S hz1 K) Y
      (regCountProj_commute_op1 ℛ S hY _ K 1)
  exact hlift.trans (add_le_add h1 h2)

end RegisterLift

end

end Indefinite.LApp
