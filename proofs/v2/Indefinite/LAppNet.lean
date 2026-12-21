import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `1/4`-nets of the unit sphere of `ℂ^n` (sub-project X5)

The analytic tool "nets" of Appendix E of the paper (`readypaper/sections/sampling.tex`,
`app:sampling`, `app:counts`, `app:reserve`). The paper fixes one `1/4`-net `𝒩` of the unit
sphere of `ℂ^n` with `|𝒩| ≤ 9^{2n}` points and uses it in five places:

* after `eq:freedman`: "Use a `1/4`-net of size `9^{2n}` on the centered matrices, then add back
  the positive conditional means" (plan [H9], module `LAppGoodSamples`);
* before `eq:counts`: "`O(T₀/n) = O(b)` by gamma concentration and a `1/4`-net" ([H13],
  `LAppCounts`), and after `eq:uncorrected`: "A net shows that ..." ([H14]);
* before `eq:signed`: "Gamma concentration and a net show that ...; here the net is on one random
  matrix" ([H22], `LAppSignedL`), and in the cost-two bound: "Discard the common bad sample event
  once, before taking a `1/4`-net for this positive quadratic form" ([H21], FL13);
* before `eq:gen`: "Binomial and gamma concentration followed by a net" ([H25], `LAppGenerator`),
  and in the reserve bound ("take a net", [H26]).

Every use combines two facts: a `1/4`-net with at most `9^{2n}` points exists, and a Hermitian
matrix satisfies `‖Y‖ ≤ 2 max_{z ∈ 𝒩} |z†Yz|`.

Plan: Tier C outline Part 5.6 (row `LAppNet`) and Part 6 (X5);
lower-bound appendix outline §5.1 (`LAppNet`) and Part 3, E6. Route of `exists_net` (E6): a maximal
`1/4`-separated subset of the sphere; the balls of radius `1/8` around its points are disjoint
and lie in the ball of radius `9/8`; compare volumes with `MeasureTheory.Measure.addHaar_ball` on
`ℂ^n ≅ ℝ^{2n}` (real dimension `2·card ι`).

## Conventions

* Vectors are elements of `EuclideanSpace ℂ ι` (Euclidean norm) for a finite index type `ι`; the
  paper's `ℂ^n` is `ι = Fin n` (`card_sphereNet_fin_le`).
* `‖Y‖` for a matrix is the operator norm (`open scoped Matrix.Norms.L2Operator`), the project's
  convention (upper-bound plan, G1). `≤` on matrices is the Loewner order
  (`open scoped MatrixOrder`); multiples of the identity are written `c • 1` with `c : ℝ`.
* `reQuad Y x = Re (x† Y x)` is the quadratic form (`reQuad_def`, `reQuad_toLp`); for Hermitian
  `Y` it is the whole of `x† Y x` (`ofReal_reQuad`).

## Main statements

* `exists_net`; the fixed net `sphereNet ι` (the paper's `𝒩`) with `card_sphereNet_le`,
  `norm_of_mem_sphereNet`, `exists_mem_sphereNet_near`, `card_sphereNet_le_exp`.
* `norm_le_two_mul_of_net`, `norm_le_two_sup_net`: `‖Y‖ ≤ 2 max_{z ∈ 𝒩} |z†Yz|` (Hermitian `Y`);
  `exists_mem_sphereNet_lt_abs_reQuad` is the contrapositive used in union bounds.
* `neg_le_and_le_of_net`: `|z†Yz| ≤ c` on `𝒩` gives `-2c ≤ Y ≤ 2c`; `neg_le_of_net_sub`: the
  net on the centered matrix `S − P` with `P ⪰ 0` gives `S ⪰ -2c` ([H9]).
* `lower_bound_of_net`, `upper_bound_of_net`: one-sided Loewner bounds from one-sided net bounds
  and a norm bound.
* `measure_lt_norm_le_sum`, `measure_lt_norm_le`: the union bound over the net,
  `μ(‖Y‖ > t, G) ≤ Σ_{z ∈ 𝒩} μ(|z†Yz| > t/2, G) ≤ 9^{2n} · sup_{‖z‖ = 1} μ(|z†Yz| > t/2, G)`;
  `measure_lt_norm_le_of_posSemidef` drops the absolute value for `Y ⪰ 0`.
* Helpers: `abs_reQuad_le`, `abs_reQuad_sub_reQuad_le`, `exists_unit_abs_reQuad_eq_norm`,
  `smul_one_le_iff_reQuad`, `le_smul_one_iff_reQuad`, `neg_smul_one_le_of_norm_le`.

## Deviations from the plan

* The index type is any `Fintype ι` (bound `9^{2·card ι}`), and the net is a `Finset` of unit
  vectors of `EuclideanSpace ℂ ι` (the plan: `Finset (unitSphere n)`).
* `lower_bound_of_net` assumes `Y.IsHermitian` (the Loewner order only compares Hermitian
  matrices); its mirror `upper_bound_of_net` is added.
* `norm_le_two_sup_net` (the plan's form with `Finset.sup'`) needs `[Nonempty ι]`; the form
  `norm_le_two_mul_of_net` holds for every `ι` (it assumes `0 ≤ c` for the empty `ι`).
* The measure-theoretic union bounds are added for the four consumers.
-/

open scoped ENNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory

namespace Indefinite
namespace LApp

noncomputable section

/-! ### The quadratic form -/

section Form

variable {ι : Type*} [Fintype ι]

/-- The real quadratic form `x ↦ Re (x† Y x)` of a complex square matrix, on Euclidean vectors. -/
def reQuad (Y : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) : ℝ :=
  (star (WithLp.ofLp x) ⬝ᵥ (Y *ᵥ WithLp.ofLp x)).re

theorem reQuad_def (Y : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    reQuad Y x = (star (WithLp.ofLp x) ⬝ᵥ (Y *ᵥ WithLp.ofLp x)).re :=
  rfl

/-- The quadratic form at a plain vector `v : ι → ℂ`. -/
theorem reQuad_toLp (Y : Matrix ι ι ℂ) (v : ι → ℂ) :
    reQuad Y (WithLp.toLp 2 v) = (star v ⬝ᵥ (Y *ᵥ v)).re :=
  rfl

theorem reQuad_add (Y Z : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    reQuad (Y + Z) x = reQuad Y x + reQuad Z x := by
  simp only [reQuad, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

theorem reQuad_neg (Y : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    reQuad (-Y) x = -reQuad Y x := by
  simp only [reQuad, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]

theorem reQuad_sub (Y Z : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    reQuad (Y - Z) x = reQuad Y x - reQuad Z x := by
  simp only [reQuad, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

theorem reQuad_smul (r : ℝ) (Y : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    reQuad (r • Y) x = r * reQuad Y x := by
  simp only [reQuad, Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul]

theorem reQuad_zero (x : EuclideanSpace ℂ ι) : reQuad (0 : Matrix ι ι ℂ) x = 0 := by
  simp only [reQuad, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]

/-- `Re (x† x) = ‖x‖²`. -/
theorem reQuad_one [DecidableEq ι] (x : EuclideanSpace ℂ ι) :
    reQuad (1 : Matrix ι ι ℂ) x = ‖x‖ ^ 2 := by
  rw [reQuad_def, Matrix.one_mulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) x

/-- A positive semidefinite matrix has a nonnegative quadratic form. -/
theorem reQuad_nonneg {Y : Matrix ι ι ℂ} (hY : Y.PosSemidef) (x : EuclideanSpace ℂ ι) :
    0 ≤ reQuad Y x :=
  (Complex.nonneg_iff.1 (hY.dotProduct_mulVec_nonneg (WithLp.ofLp x))).1

/-- For a Hermitian matrix the quadratic form is real: `x† Y x = Re (x† Y x)`. -/
theorem ofReal_reQuad {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian) (x : EuclideanSpace ℂ ι) :
    ((reQuad Y x : ℝ) : ℂ) = star (WithLp.ofLp x) ⬝ᵥ (Y *ᵥ WithLp.ofLp x) := by
  have h : (starRingEnd ℂ) (star (WithLp.ofLp x) ⬝ᵥ (Y *ᵥ WithLp.ofLp x)) =
      star (WithLp.ofLp x) ⬝ᵥ (Y *ᵥ WithLp.ofLp x) := by
    rw [starRingEnd_apply, ← star_dotProduct_star, star_star, star_mulVec, hY.eq,
      ← dotProduct_mulVec]
  exact Complex.conj_eq_iff_re.mp h

end Form

/-! ### Auxiliary facts for the net: dimension count and a maximal separated set -/

namespace LAppNetAux

variable {ι : Type*} [Fintype ι]

/-- The real dimension of `ℂ^ι` is `2 · card ι`. -/
theorem finrank_real_euclideanSpace_complex :
    Module.finrank ℝ (EuclideanSpace ℂ ι) = 2 * Fintype.card ι := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ ι), finrank_euclideanSpace,
    Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]

/-- Volume count: a set of unit vectors with pairwise distances `> 1/4` has at most
`9^{2·card ι}` points (the balls of radius `1/8` around them are disjoint and lie in the ball of
radius `9/8`). -/
theorem card_le_of_sep {S : Finset (EuclideanSpace ℂ ι)} (h1 : ∀ z ∈ S, ‖z‖ = 1)
    (h2 : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 1 / 4 < ‖z - w‖) :
    S.card ≤ 9 ^ (2 * Fintype.card ι) := by
  classical
  letI : MeasurableSpace (EuclideanSpace ℂ ι) := borel _
  haveI : BorelSpace (EuclideanSpace ℂ ι) := ⟨rfl⟩
  let μ : Measure (EuclideanSpace ℂ ι) := Measure.addHaar
  have hdisj : (S : Set (EuclideanSpace ℂ ι)).PairwiseDisjoint
      (fun z => Metric.ball z (1 / 8 : ℝ)) := by
    intro z hz w hw hzw
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm]
    have := h2 z (Finset.mem_coe.1 hz) w (Finset.mem_coe.1 hw) hzw
    linarith
  have hsub : (⋃ z ∈ S, Metric.ball z (1 / 8 : ℝ)) ⊆
      Metric.ball (0 : EuclideanSpace ℂ ι) (9 / 8) := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.1 hy
    rw [Metric.mem_ball, dist_eq_norm] at hyz
    rw [mem_ball_zero_iff]
    have hz1 := h1 z hz
    calc ‖y‖ = ‖(y - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
      _ < 9 / 8 := by linarith
  have hball : ∀ z : EuclideanSpace ℂ ι, μ (Metric.ball z (1 / 8)) =
      ENNReal.ofReal ((1 / 8 : ℝ) ^ (2 * Fintype.card ι)) * μ (Metric.ball 0 1) := fun z => by
    rw [Measure.addHaar_ball_of_pos μ z (by norm_num), finrank_real_euclideanSpace_complex]
  have hbig : μ (Metric.ball (0 : EuclideanSpace ℂ ι) (9 / 8)) =
      ENNReal.ofReal ((9 / 8 : ℝ) ^ (2 * Fintype.card ι)) * μ (Metric.ball 0 1) := by
    rw [Measure.addHaar_ball_of_pos μ 0 (by norm_num), finrank_real_euclideanSpace_complex]
  have hpos : μ (Metric.ball (0 : EuclideanSpace ℂ ι) 1) ≠ 0 :=
    (Metric.measure_ball_pos μ _ one_pos).ne'
  have htop : μ (Metric.ball (0 : EuclideanSpace ℂ ι) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have key : ((S.card : ℝ≥0∞) * ENNReal.ofReal ((1 / 8 : ℝ) ^ (2 * Fintype.card ι))) *
      μ (Metric.ball 0 1) ≤
      ENNReal.ofReal ((9 / 8 : ℝ) ^ (2 * Fintype.card ι)) * μ (Metric.ball 0 1) := by
    calc ((S.card : ℝ≥0∞) * ENNReal.ofReal ((1 / 8 : ℝ) ^ (2 * Fintype.card ι))) *
          μ (Metric.ball 0 1)
        = ∑ z ∈ S, μ (Metric.ball z (1 / 8)) := by
          rw [Finset.sum_congr rfl fun z _ => hball z, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = μ (⋃ z ∈ S, Metric.ball z (1 / 8)) :=
          (measure_biUnion_finset hdisj fun z _ => measurableSet_ball).symm
      _ ≤ μ (Metric.ball 0 (9 / 8)) := measure_mono hsub
      _ = ENNReal.ofReal ((9 / 8 : ℝ) ^ (2 * Fintype.card ι)) * μ (Metric.ball 0 1) := hbig
  have key2 := (ENNReal.mul_le_mul_iff_left hpos htop).1 key
  rw [← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (p := (S.card : ℝ)) (q := (1 / 8 : ℝ) ^ (2 * Fintype.card ι))
      (by positivity),
    ENNReal.ofReal_le_ofReal_iff (p := (S.card : ℝ) * (1 / 8 : ℝ) ^ (2 * Fintype.card ι))
      (q := (9 / 8 : ℝ) ^ (2 * Fintype.card ι)) (by positivity)] at key2
  have h8 : (0 : ℝ) < (1 / 8 : ℝ) ^ (2 * Fintype.card ι) := by positivity
  have h98 : (9 / 8 : ℝ) ^ (2 * Fintype.card ι) =
      (9 : ℝ) ^ (2 * Fintype.card ι) * (1 / 8 : ℝ) ^ (2 * Fintype.card ι) := by
    rw [← mul_pow]
    norm_num
  rw [h98] at key2
  have key3 : (S.card : ℝ) ≤ (9 : ℝ) ^ (2 * Fintype.card ι) := le_of_mul_le_mul_right key2 h8
  exact_mod_cast key3

/-- A maximal `1/4`-separated set of unit vectors: every unit vector is within `1/4` of it. -/
theorem exists_maximal_sep :
    ∃ S : Finset (EuclideanSpace ℂ ι), (∀ z ∈ S, ‖z‖ = 1) ∧
      (∀ x : EuclideanSpace ℂ ι, ‖x‖ = 1 → ∃ z ∈ S, ‖x - z‖ ≤ 1 / 4) ∧
      S.card ≤ 9 ^ (2 * Fintype.card ι) := by
  classical
  let P : ℕ → Prop := fun k => ∃ S : Finset (EuclideanSpace ℂ ι), (∀ z ∈ S, ‖z‖ = 1) ∧
    (∀ z ∈ S, ∀ w ∈ S, z ≠ w → 1 / 4 < ‖z - w‖) ∧ S.card = k
  have hP0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  have hPle : ∀ k, P k → k ≤ 9 ^ (2 * Fintype.card ι) := by
    rintro k ⟨S, hS1, hS2, rfl⟩
    exact card_le_of_sep hS1 hS2
  obtain ⟨S, hS1, hS2, hSm⟩ :=
    Nat.findGreatest_spec (P := P) (n := 9 ^ (2 * Fintype.card ι)) (Nat.zero_le _) hP0
  refine ⟨S, hS1, fun x hx => ?_, card_le_of_sep hS1 hS2⟩
  by_contra hcon
  have hfar : ∀ z ∈ S, 1 / 4 < ‖x - z‖ := fun z hz => not_le.1 fun h => hcon ⟨z, hz, h⟩
  have hxS : x ∉ S := by
    intro hxS
    have := hfar x hxS
    rw [sub_self, norm_zero] at this
    norm_num at this
  have hP : P (S.card + 1) := by
    refine ⟨insert x S, fun z hz => ?_, fun z hz w hw hzw => ?_,
      Finset.card_insert_of_notMem hxS⟩
    · rcases Finset.mem_insert.1 hz with hzx | hzS
      · rw [hzx]
        exact hx
      · exact hS1 z hzS
    · rcases Finset.mem_insert.1 hz with hzx | hzS <;>
        rcases Finset.mem_insert.1 hw with hwx | hwS
      · exact absurd (hzx.trans hwx.symm) hzw
      · rw [hzx]
        exact hfar w hwS
      · rw [hwx, norm_sub_rev]
        exact hfar z hzS
      · exact hS2 z hzS w hwS hzw
  have := Nat.le_findGreatest (P := P) (hPle _ hP) hP
  omega

/-- `81 ≤ e^5`. -/
theorem eightyOne_le_exp_five : (81 : ℝ) ≤ Real.exp 5 := by
  have h := Real.exp_one_gt_d9
  have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h5]
  calc (81 : ℝ) ≤ 2.7182818283 ^ 5 := by norm_num
    _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h.le 5

end LAppNetAux

/-! ### The net -/

section Net

/-- `S` is an `r`-net of the unit sphere of `ℂ^ι`: its points are unit vectors and every unit
vector lies within (Euclidean) distance `r` of one of them. -/
def IsSphereNet {ι : Type*} [Fintype ι] (S : Finset (EuclideanSpace ℂ ι)) (r : ℝ) : Prop :=
  (∀ z ∈ S, ‖z‖ = 1) ∧ ∀ x : EuclideanSpace ℂ ι, ‖x‖ = 1 → ∃ z ∈ S, ‖x - z‖ ≤ r

variable (ι : Type*) [Fintype ι]

/-- **E6 / X5.** The unit sphere of `ℂ^ι` has a `1/4`-net with at most `9^{2·card ι}` points
(maximal `1/4`-separated set and a volume count in real dimension `2·card ι`). -/
theorem exists_net :
    ∃ S : Finset (EuclideanSpace ℂ ι),
      IsSphereNet S (1 / 4) ∧ S.card ≤ 9 ^ (2 * Fintype.card ι) := by
  obtain ⟨S, hS1, hS2, hS3⟩ := LAppNetAux.exists_maximal_sep (ι := ι)
  exact ⟨S, ⟨hS1, hS2⟩, hS3⟩

/-- The fixed `1/4`-net `𝒩` of the unit sphere of `ℂ^ι` (a choice from `exists_net`). -/
def sphereNet : Finset (EuclideanSpace ℂ ι) :=
  (exists_net ι).choose

theorem sphereNet_isSphereNet : IsSphereNet (sphereNet ι) (1 / 4) :=
  (exists_net ι).choose_spec.1

/-- `|𝒩| ≤ 9^{2n}`. -/
theorem card_sphereNet_le : (sphereNet ι).card ≤ 9 ^ (2 * Fintype.card ι) :=
  (exists_net ι).choose_spec.2

variable {ι}

/-- The points of `𝒩` are unit vectors. -/
theorem norm_of_mem_sphereNet {z : EuclideanSpace ℂ ι} (hz : z ∈ sphereNet ι) : ‖z‖ = 1 :=
  (sphereNet_isSphereNet ι).1 z hz

/-- Every unit vector lies within distance `1/4` of a point of `𝒩`. -/
theorem exists_mem_sphereNet_near {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) :
    ∃ z ∈ sphereNet ι, ‖x - z‖ ≤ 1 / 4 :=
  (sphereNet_isSphereNet ι).2 x hx

variable (ι)

/-- `|𝒩| ≤ 9^{2n}` on `ℂ^n`. -/
theorem card_sphereNet_fin_le (n : ℕ) : (sphereNet (Fin n)).card ≤ 9 ^ (2 * n) := by
  simpa using card_sphereNet_le (Fin n)

theorem sphereNet_nonempty [Nonempty ι] : (sphereNet ι).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨z, hz, -⟩ :=
    exists_mem_sphereNet_near (x := EuclideanSpace.single i (1 : ℂ)) (by simp)
  exact ⟨z, hz⟩

/-- `|𝒩| ≤ e^{5n}` (since `81 ≤ e^5`): a constant `K ≥ 6` in an exponent `e^{-Kn}` absorbs the
net ("A large fixed `K` absorbs the net"). -/
theorem card_sphereNet_le_exp :
    ((sphereNet ι).card : ℝ) ≤ Real.exp (5 * Fintype.card ι) := by
  have h1 : ((sphereNet ι).card : ℝ) ≤ (81 : ℝ) ^ Fintype.card ι := by
    have h := card_sphereNet_le ι
    rw [pow_mul] at h
    norm_num at h
    exact_mod_cast h
  calc ((sphereNet ι).card : ℝ) ≤ (81 : ℝ) ^ Fintype.card ι := h1
    _ ≤ Real.exp 5 ^ Fintype.card ι :=
        pow_le_pow_left₀ (by norm_num) LAppNetAux.eightyOne_le_exp_five _
    _ = Real.exp (5 * Fintype.card ι) := by
        rw [← Real.exp_nat_mul, mul_comm]

end Net

/-! ### Operator norm and Loewner order through the quadratic form -/

section Norm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quadratic form through the inner product of `EuclideanSpace ℂ ι`. -/
private theorem reQuad_eq_re_inner (Y : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    reQuad Y x = (inner ℂ x (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Y x)).re := by
  rw [reQuad_def, EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM,
    dotProduct_comm]

/-- `|Re (x† Y x)| ≤ ‖Y‖ ‖x‖²` (operator norm). -/
theorem abs_reQuad_le (Y : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    |reQuad Y x| ≤ ‖Y‖ * ‖x‖ ^ 2 := by
  have hT := Matrix.l2_opNorm_toEuclideanCLM (n := ι) (𝕜 := ℂ) Y
  rw [reQuad_eq_re_inner]
  generalize Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Y = T at hT ⊢
  rw [← hT]
  calc |(inner ℂ x (T x)).re| ≤ ‖inner ℂ x (T x)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖x‖ * ‖T x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg _)
    _ = ‖T‖ * ‖x‖ ^ 2 := by ring

/-- The quadratic form is Lipschitz: `|x†Yx − z†Yz| ≤ ‖Y‖ (‖x‖ + ‖z‖) ‖x − z‖`. -/
theorem abs_reQuad_sub_reQuad_le (Y : Matrix ι ι ℂ) (x z : EuclideanSpace ℂ ι) :
    |reQuad Y x - reQuad Y z| ≤ ‖Y‖ * (‖x‖ + ‖z‖) * ‖x - z‖ := by
  have hT := Matrix.l2_opNorm_toEuclideanCLM (n := ι) (𝕜 := ℂ) Y
  rw [reQuad_eq_re_inner, reQuad_eq_re_inner]
  generalize Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Y = T at hT ⊢
  rw [← hT]
  have h : inner ℂ x (T x) - inner ℂ z (T z) =
      inner ℂ (x - z) (T x) + inner ℂ z (T (x - z)) := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  rw [← Complex.sub_re, h]
  calc |(inner ℂ (x - z) (T x) + inner ℂ z (T (x - z))).re|
      ≤ ‖inner ℂ (x - z) (T x) + inner ℂ z (T (x - z))‖ := Complex.abs_re_le_norm _
    _ ≤ ‖inner ℂ (x - z) (T x)‖ + ‖inner ℂ z (T (x - z))‖ := norm_add_le _ _
    _ ≤ ‖x - z‖ * (‖T‖ * ‖x‖) + ‖z‖ * (‖T‖ * ‖x - z‖) :=
        add_le_add
          ((norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg _)))
          ((norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)))
    _ = ‖T‖ * (‖x‖ + ‖z‖) * ‖x - z‖ := by ring

/-- A Hermitian matrix attains its operator norm as `|x† Y x|` at a unit vector (an eigenvector
of an eigenvalue of largest modulus). -/
theorem exists_unit_abs_reQuad_eq_norm [Nonempty ι] {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian) :
    ∃ x : EuclideanSpace ℂ ι, ‖x‖ = 1 ∧ |reQuad Y x| = ‖Y‖ := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |hY.eigenvalues i|)
    Finset.univ_nonempty
  have hx1 : ‖hY.eigenvectorBasis i₀‖ = 1 := hY.eigenvectorBasis.orthonormal.1 i₀
  have hq : reQuad Y (hY.eigenvectorBasis i₀) = hY.eigenvalues i₀ := by
    rw [reQuad_def, hY.eigenvalues_eq i₀]
    rfl
  refine ⟨hY.eigenvectorBasis i₀, hx1, le_antisymm ?_ ?_⟩
  · have h := abs_reQuad_le Y (hY.eigenvectorBasis i₀)
    rwa [hx1, one_pow, mul_one] at h
  · have h1 : ‖Y‖ = ‖(diagonal (RCLike.ofReal ∘ hY.eigenvalues) : Matrix ι ι ℂ)‖ := by
      conv_lhs => rw [hY.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
        CStarRing.norm_coe_unitary_mul]
    rw [h1, Matrix.l2_opNorm_diagonal, hq]
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_
    rw [Function.comp_apply, RCLike.norm_ofReal]
    exact hi₀ i (Finset.mem_univ i)

omit [DecidableEq ι] in
/-- A Hermitian matrix is positive semidefinite iff its quadratic form is nonnegative. -/
private theorem posSemidef_iff_reQuad_nonneg {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    M.PosSemidef ↔ ∀ x : EuclideanSpace ℂ ι, 0 ≤ reQuad M x := by
  refine ⟨fun h x => reQuad_nonneg h x, fun h => ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM fun v => ?_
  have h2 : (0 : ℂ) ≤ ((reQuad M (WithLp.toLp 2 v) : ℝ) : ℂ) := Complex.zero_le_real.2 (h _)
  rw [ofReal_reQuad hM] at h2
  exact h2

omit [Fintype ι] in
/-- `c • 1` is Hermitian for real `c`. -/
private theorem isHermitian_real_smul_one (c : ℝ) : (c • (1 : Matrix ι ι ℂ)).IsHermitian := by
  show (c • (1 : Matrix ι ι ℂ))ᴴ = c • 1
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]

/-- `c • 1 ≤ Y` iff `c ‖x‖² ≤ Re (x† Y x)` for every `x` (Hermitian `Y`, real `c`). -/
theorem smul_one_le_iff_reQuad {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian) (c : ℝ) :
    c • (1 : Matrix ι ι ℂ) ≤ Y ↔ ∀ x : EuclideanSpace ℂ ι, c * ‖x‖ ^ 2 ≤ reQuad Y x := by
  rw [Matrix.le_iff, posSemidef_iff_reQuad_nonneg (hY.sub (isHermitian_real_smul_one c))]
  simp only [reQuad_sub, reQuad_smul, reQuad_one, sub_nonneg]

/-- `Y ≤ c • 1` iff `Re (x† Y x) ≤ c ‖x‖²` for every `x` (Hermitian `Y`, real `c`). -/
theorem le_smul_one_iff_reQuad {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian) (c : ℝ) :
    Y ≤ c • (1 : Matrix ι ι ℂ) ↔ ∀ x : EuclideanSpace ℂ ι, reQuad Y x ≤ c * ‖x‖ ^ 2 := by
  rw [Matrix.le_iff, posSemidef_iff_reQuad_nonneg ((isHermitian_real_smul_one c).sub hY)]
  simp only [reQuad_sub, reQuad_smul, reQuad_one, sub_nonneg]

/-- A norm bound gives two-sided Loewner bounds: `‖Y‖ ≤ c → -c ≤ Y ≤ c`. -/
theorem neg_smul_one_le_of_norm_le {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian) {c : ℝ}
    (h : ‖Y‖ ≤ c) : (-c) • (1 : Matrix ι ι ℂ) ≤ Y ∧ Y ≤ c • (1 : Matrix ι ι ℂ) := by
  have hb : ∀ x : EuclideanSpace ℂ ι, |reQuad Y x| ≤ c * ‖x‖ ^ 2 := fun x =>
    (abs_reQuad_le Y x).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  refine ⟨(smul_one_le_iff_reQuad hY _).2 fun x => ?_, (le_smul_one_iff_reQuad hY _).2 fun x => ?_⟩
  · obtain ⟨h1, -⟩ := abs_le.1 (hb x)
    linarith
  · obtain ⟨-, h2⟩ := abs_le.1 (hb x)
    linarith

/-- The quadratic form vanishes at `0`. -/
private theorem reQuad_zero_vec (Y : Matrix ι ι ℂ) : reQuad Y (0 : EuclideanSpace ℂ ι) = 0 := by
  rw [reQuad_eq_re_inner, inner_zero_left, Complex.zero_re]

/-- Real scaling: `(r x)† Y (r x) = r² x† Y x`. -/
private theorem reQuad_ofReal_smul (Y : Matrix ι ι ℂ) (r : ℝ) (x : EuclideanSpace ℂ ι) :
    reQuad Y ((r : ℂ) • x) = r ^ 2 * reQuad Y x := by
  rw [reQuad_eq_re_inner, reQuad_eq_re_inner, map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

end Norm

/-! ### The net bounds -/

section NetBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The net step: a unit vector `u` has a point `z ∈ 𝒩` with `|u†Yu − z†Yz| ≤ ‖Y‖/2`. -/
private theorem exists_mem_sphereNet_abs_sub_le (Y : Matrix ι ι ℂ) {u : EuclideanSpace ℂ ι}
    (hu : ‖u‖ = 1) : ∃ z ∈ sphereNet ι, |reQuad Y u - reQuad Y z| ≤ ‖Y‖ / 2 := by
  obtain ⟨z, hz, huz⟩ := exists_mem_sphereNet_near hu
  refine ⟨z, hz, (abs_reQuad_sub_reQuad_le Y u z).trans ?_⟩
  rw [hu, norm_of_mem_sphereNet hz]
  calc ‖Y‖ * (1 + 1) * ‖u - z‖ ≤ ‖Y‖ * (1 + 1) * (1 / 4) :=
        mul_le_mul_of_nonneg_left huz (by positivity)
    _ = ‖Y‖ / 2 := by ring

/-- **The net bound** (E6): for Hermitian `Y`, `‖Y‖ ≤ 2 max_{z ∈ 𝒩} |z† Y z|`. Proof: take a
unit `x` with `|x†Yx| = ‖Y‖` and `z ∈ 𝒩` with `‖x − z‖ ≤ 1/4`; then
`|x†Yx − z†Yz| ≤ ‖Y‖/2`. -/
theorem norm_le_two_mul_of_net {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z ∈ sphereNet ι, |reQuad Y z| ≤ c) : ‖Y‖ ≤ 2 * c := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hY0 : Y = 0 := by
      ext i
      exact isEmptyElim i
    rw [hY0, norm_zero]
    linarith
  · obtain ⟨x, hx, hxY⟩ := exists_unit_abs_reQuad_eq_norm hY
    obtain ⟨z, hz, hxz⟩ := exists_mem_sphereNet_abs_sub_le Y hx
    have h1 := h z hz
    have h2 := abs_sub_abs_le_abs_sub (reQuad Y x) (reQuad Y z)
    linarith

/-- The plan's form of the net bound, with the maximum over `𝒩` (nonempty when `ι` is). -/
theorem norm_le_two_sup_net [Nonempty ι] {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian) :
    ‖Y‖ ≤ 2 * (sphereNet ι).sup' (sphereNet_nonempty ι) (fun z => |reQuad Y z|) := by
  obtain ⟨z₀, hz₀⟩ := sphereNet_nonempty ι
  exact norm_le_two_mul_of_net hY
    ((abs_nonneg _).trans (Finset.le_sup' (fun z => |reQuad Y z|) hz₀))
    (fun z hz => Finset.le_sup' (fun z => |reQuad Y z|) hz)

/-- Contrapositive form, for union bounds: if `‖Y‖ > t ≥ 0`, some point of `𝒩` has
`|z† Y z| > t / 2`. -/
theorem exists_mem_sphereNet_lt_abs_reQuad {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian) {t : ℝ}
    (ht : 0 ≤ t) (hlt : t < ‖Y‖) : ∃ z ∈ sphereNet ι, t / 2 < |reQuad Y z| := by
  by_contra hcon
  push Not at hcon
  have := norm_le_two_mul_of_net hY (by linarith) hcon
  linarith

/-- Pointwise form: `|z† Y z| ≤ c` on `𝒩` gives `|x† Y x| ≤ 2 c ‖x‖²` for every `x`. -/
theorem abs_reQuad_le_of_net {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z ∈ sphereNet ι, |reQuad Y z| ≤ c) (x : EuclideanSpace ℂ ι) :
    |reQuad Y x| ≤ 2 * c * ‖x‖ ^ 2 :=
  (abs_reQuad_le Y x).trans
    (mul_le_mul_of_nonneg_right (norm_le_two_mul_of_net hY hc h) (sq_nonneg _))

/-- Loewner form ([H9](3): "use a `1/4`-net on the centered matrices"): `|z† Y z| ≤ c` on `𝒩`
gives `-2c ≤ Y ≤ 2c`. -/
theorem neg_le_and_le_of_net {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z ∈ sphereNet ι, |reQuad Y z| ≤ c) :
    (-(2 * c)) • (1 : Matrix ι ι ℂ) ≤ Y ∧ Y ≤ (2 * c) • (1 : Matrix ι ι ℂ) :=
  neg_smul_one_le_of_norm_le hY (norm_le_two_mul_of_net hY hc h)

/-- [H9](3), "Use a `1/4`-net of size `9^{2n}` on the centered matrices, then add back the
positive conditional means": if `|z†(S − P)z| ≤ c` on `𝒩` and `P ⪰ 0`, then `S ⪰ -2c`. -/
theorem neg_le_of_net_sub {S P : Matrix ι ι ℂ} (hS : S.IsHermitian) (hP : P.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ z ∈ sphereNet ι, |reQuad (S - P) z| ≤ c) :
    (-(2 * c)) • (1 : Matrix ι ι ℂ) ≤ S :=
  calc (-(2 * c)) • (1 : Matrix ι ι ℂ) ≤ S - P :=
        (neg_le_and_le_of_net (hS.sub hP.isHermitian) hc h).1
    _ ≤ S := sub_le_self S hP.nonneg

/-- One-sided net bound: `z† Y z ≥ -c` on `𝒩` and `‖Y‖ ≤ M` give `Y ≥ -(c + M/2)`. -/
theorem lower_bound_of_net {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian) {c M : ℝ}
    (h : ∀ z ∈ sphereNet ι, -c ≤ reQuad Y z) (hM : ‖Y‖ ≤ M) :
    (-(c + M / 2)) • (1 : Matrix ι ι ℂ) ≤ Y := by
  rw [smul_one_le_iff_reQuad hY]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [norm_zero, reQuad_zero_vec]
    simp
  · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    obtain ⟨u, hu, hxu⟩ : ∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧ x = ((‖x‖ : ℝ) : ℂ) • u := by
      refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_, ?_⟩
      · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
      · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hxn.ne', Complex.ofReal_one,
          one_smul]
    have hq : reQuad Y x = ‖x‖ ^ 2 * reQuad Y u := by
      conv_lhs => rw [hxu]
      rw [reQuad_ofReal_smul]
    obtain ⟨z, hz, huz⟩ := exists_mem_sphereNet_abs_sub_le Y hu
    have h1 := h z hz
    obtain ⟨h2, -⟩ := abs_le.1 huz
    have h3 : -(c + M / 2) ≤ reQuad Y u := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖x‖)
    rw [hq]
    linarith

/-- One-sided net bound from above: `z† Y z ≤ c` on `𝒩` and `‖Y‖ ≤ M` give `Y ≤ c + M/2`. -/
theorem upper_bound_of_net {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian) {c M : ℝ}
    (h : ∀ z ∈ sphereNet ι, reQuad Y z ≤ c) (hM : ‖Y‖ ≤ M) :
    Y ≤ (c + M / 2) • (1 : Matrix ι ι ℂ) := by
  have h' := lower_bound_of_net hY.neg (c := c) (M := M)
    (fun z hz => by rw [reQuad_neg]; linarith [h z hz]) (by rwa [norm_neg])
  rw [neg_smul] at h'
  exact neg_le_neg_iff.mp h'

end NetBound

/-! ### Union bounds over the net -/

section Measure

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*}

/-- The event `‖Y‖ > t` is covered by the events `|z† Y z| > t/2`, `z ∈ 𝒩`. -/
theorem setOf_lt_norm_subset (Y : Ω → Matrix ι ι ℂ) (hY : ∀ ω, (Y ω).IsHermitian) {t : ℝ}
    (ht : 0 ≤ t) :
    {ω | t < ‖Y ω‖} ⊆ ⋃ z ∈ sphereNet ι, {ω | t / 2 < |reQuad (Y ω) z|} := by
  intro ω hω
  obtain ⟨z, hz, hlt⟩ := exists_mem_sphereNet_lt_abs_reQuad (hY ω) ht hω
  exact Set.mem_iUnion₂.2 ⟨z, hz, hlt⟩

variable [MeasurableSpace Ω]

/-- **Union bound over the net**: `μ(‖Y‖ > t, G) ≤ Σ_{z ∈ 𝒩} μ(|z† Y z| > t/2, G)` for any
measure `μ` and any event `G` (for example good samples). -/
theorem measure_lt_norm_le_sum (μ : Measure Ω) (Y : Ω → Matrix ι ι ℂ)
    (hY : ∀ ω, (Y ω).IsHermitian) {t : ℝ} (ht : 0 ≤ t) (G : Set Ω) :
    μ ({ω | t < ‖Y ω‖} ∩ G) ≤ ∑ z ∈ sphereNet ι, μ ({ω | t / 2 < |reQuad (Y ω) z|} ∩ G) := by
  calc μ ({ω | t < ‖Y ω‖} ∩ G)
      ≤ μ (⋃ z ∈ sphereNet ι, ({ω | t / 2 < |reQuad (Y ω) z|} ∩ G)) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨z, hz, hlt⟩ := exists_mem_sphereNet_lt_abs_reQuad (hY ω) ht hω.1
        exact Set.mem_iUnion₂.2 ⟨z, hz, Set.mem_inter hlt hω.2⟩
    _ ≤ ∑ z ∈ sphereNet ι, μ ({ω | t / 2 < |reQuad (Y ω) z|} ∩ G) :=
        measure_biUnion_finset_le _ _

/-- **Union bound over the net**, uniform form: if every unit direction `z` has
`μ(|z† Y z| > t/2, G) ≤ ε`, then `μ(‖Y‖ > t, G) ≤ 9^{2·card ι} ε`. -/
theorem measure_lt_norm_le (μ : Measure Ω) (Y : Ω → Matrix ι ι ℂ)
    (hY : ∀ ω, (Y ω).IsHermitian) {t : ℝ} (ht : 0 ≤ t) (G : Set Ω) {ε : ℝ≥0∞}
    (hε : ∀ z : EuclideanSpace ℂ ι, ‖z‖ = 1 → μ ({ω | t / 2 < |reQuad (Y ω) z|} ∩ G) ≤ ε) :
    μ ({ω | t < ‖Y ω‖} ∩ G) ≤ 9 ^ (2 * Fintype.card ι) * ε := by
  calc μ ({ω | t < ‖Y ω‖} ∩ G)
      ≤ ∑ z ∈ sphereNet ι, μ ({ω | t / 2 < |reQuad (Y ω) z|} ∩ G) :=
        measure_lt_norm_le_sum μ Y hY ht G
    _ ≤ ∑ _z ∈ sphereNet ι, ε :=
        Finset.sum_le_sum fun z hz => hε z (norm_of_mem_sphereNet hz)
    _ = ((sphereNet ι).card : ℝ≥0∞) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 9 ^ (2 * Fintype.card ι) * ε := by
        gcongr
        exact_mod_cast card_sphereNet_le ι

/-- The uniform union bound for positive semidefinite random matrices (for example `D = gg†` in
[H13]): directional bounds on `μ(z† Y z > t/2, G)` give `μ(‖Y‖ > t, G) ≤ 9^{2·card ι} ε`. -/
theorem measure_lt_norm_le_of_posSemidef (μ : Measure Ω) (Y : Ω → Matrix ι ι ℂ)
    (hY : ∀ ω, (Y ω).PosSemidef) {t : ℝ} (ht : 0 ≤ t) (G : Set Ω) {ε : ℝ≥0∞}
    (hε : ∀ z : EuclideanSpace ℂ ι, ‖z‖ = 1 → μ ({ω | t / 2 < reQuad (Y ω) z} ∩ G) ≤ ε) :
    μ ({ω | t < ‖Y ω‖} ∩ G) ≤ 9 ^ (2 * Fintype.card ι) * ε := by
  refine measure_lt_norm_le μ Y (fun ω => (hY ω).isHermitian) ht G fun z hz => ?_
  have hset : {ω | t / 2 < |reQuad (Y ω) z|} = {ω | t / 2 < reQuad (Y ω) z} := by
    ext ω
    simp only [Set.mem_setOf_eq, abs_of_nonneg (reQuad_nonneg (hY ω) z)]
  rw [hset]
  exact hε z hz

end Measure

end

end LApp
end Indefinite
