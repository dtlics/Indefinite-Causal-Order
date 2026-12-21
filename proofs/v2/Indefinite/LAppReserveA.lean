import Indefinite.LAppGenerator
import Indefinite.LAppFreedman
import Indefinite.LAppRecord

/-!
# Controlling the bias with unused pairs, part A: reserve exchangeability and `eq:reserve` (`[H26]`)

First, self-contained part of the Tier C module `LAppReserve` (claim `[H26]`).
`LAppReserve` imports and re-exports this file. Consumers
import only `Indefinite.LAppReserve`.

**Paper.** Appendix E (`sections/sampling.tex`), subsection `app:reserve` ("Controlling the bias
with unused pairs"), first three paragraphs and equation `eq:reserve`:
* "No call touches the last `m` pairs. To estimate the bias of the next pair after drawing `g`,
  measure this reserve by the same Gaussian resolution, giving `D_m`. Hide the result from all
  tests. Averaging over `g` restores the Haar supply, so `eq:gen` applies to `A_m`."
* "Fix `g` and the past outcomes at step `i`. In each sector of the counter, the next unused pair
  is exchangeable with every reserved pair. Select an outcome `B_i` on systems outside the unused
  pairs, allowing the test to depend on the sector. Let `σ_i` be the unnormalized state of the next
  retained half on this outcome, summed over sectors, and `p_i = Tr σ_i`. By symmetry we can average
  over the `m` reserved halves instead. The first moment in `eq:moments` therefore gives
  `σ_i - p_i I / n = m⁻¹ E[1_{B_i} A_m | g, past]`."
* "Let `ω = ‖A_m‖ / √m` and `r_i = E[(ω - u)_+ | g, past]`. Splitting at `u` gives
  `‖σ_i - p_i I / n‖ ≤ (u p_i + r_i) / √m`, `E r_i ≤ C e^{-c u n}` (`eq:reserve`)."
* "Converting the operator norm in `eq:reserve` to trace norm costs a factor `n`."
* Also defines the normalized generator contraction `M̃(g) = M(g) / max(1, ‖M(g)‖)` used in
  `app:reserve` and `LAppDerivUV`.

**Plan.**
* lower-bound appendix outline:
  * claim `[H26]` (Part 1.D) and proof steps (1)–(3) (Part 2.D): (1) exchangeability of the next
    unused pair with the `m` reserved pairs in each counter sector; (2) first moment on the reserve
    `σ_i - p_i I / n = m⁻¹ E[1_{B_i} A_m | g, past]`; (3) split at `u`;
  * §5.4 entry `LAppReserve` (`reserve_bias`, `unsigned_budget`, `signed_reserve_norm`), consumed
    by `LAppDerivUV` (`[H27]`).
* Tier C outline: Part 5.8 (row `LAppReserve`: imports `LAppGenerator`, `LAppFreedman`,
  `LAppRecord`; consumer `LAppDerivUV`).

## Names (plan or paper → Lean)

| plan or paper | here |
|---|---|
| `M(g) / max(1, ‖M(g)‖)` | `normSupplyM g` |
| split of `N` unused pairs into `N - m` active and `m` reserved | `splitLastEquiv N m h` |
| next retained-half state `σ` (one sector / summed) | `nextRetainedState`, `reserveState` |
| `p_i = Tr σ_i` (unnormalized) | `reserveMass` |
| reserve Gaussian slice `(1 ⊗ ⟨q_m(h)\|) φ` and density `w_i(h)` | `reserveSlice`, `reserveDensity1`, `reserveDensity` |
| first moment `σ_i - p_i I/n = m⁻¹ E[1_{B_i} A_m \| g, past]` | `reserve_first_moment_sector`, `reserveState_sub_smul_eq` |
| `eq:reserve`, bias bound (plan: `reserve_bias`) | `reserve_bias_unnorm`, `reserve_bias`, `integrable_reserveDensity_mul_excess` |
| trace-norm conversion for the two signs at `A` | `norm_trace_mul_le`, `reserve_signed_drift_le` |
| supply density `‖ρ_l^{1/2} q_l(g)‖²` and reserve marginal | `supplyDensity`, `supplyVec2m`, `reserveDensitySupply` |
| `E r_i ≤ C e^{-c u n}` (`eq:reserve`, second bound) | `reserveExcessNorm`, `reserve_excess_expect_le`, `reserve_excess_lintegral_le` |

## Conventions

* `c : Type` is the leg type (`n = Fintype.card c`), matching `LAppSupply` and `LAppGenerator`.
  Operator norms on `Matrix c c ℂ` use `Matrix.Norms.L2Operator`.
* Retained leg first: in `c × c`, the first coordinate is the retained leg (`u_s`), matching
  `LAppSupplyA.supplyPair`, `LAppGaussMoments.gaussD`, and `LAppGenerator.gaussTs_supplyA_apply`.
* In counter sector `k : Fin m` (meaning `k < m` pairs used strictly before the current `A` slot),
  `LAppSupply.supplyIsoSector L k` outputs on `Ω × TensorPower (c × c) (2 * m - k)`. The first
  `m - k ≥ 1` of these unused pairs start with the next unused pair (site `0`), and the last `m`
  are the untouched reserved pairs (`splitLastEquiv (2 * m - k) m (by omega)`), with no index casts.
* `reserveState φ` and `reserveMass φ` are unnormalized; `reserve_bias` divides by an arbitrary
  nonnegative past mass `Z` (`0 / 0 = 0` keeps the `Z = 0` case valid).
* Prefix-indexed densities use `PrefixSeq Rec i` and `restrictPrefix i`, so `DependsBefore i` is
  automatic and summing over distinct past prefixes requires no auxiliary extension.

## Proof routes

* `nextRetainedState_posSemidef`, `trace_nextRetainedState`: write `nextRetainedState` as a sum of
  `vecMulVec v (star v)` over `(x, α, rest)` (as in `LAppRecordA.regState_posSemidef`), and sum
  the diagonal using `tpSite_one` (`LAppGaussMomentsA`).
* `integral_reserveDensity1`: rewrite `reserveSlice` through `gaussQ_eq_conjTranspose_mulVec`
  (`LAppGaussResA`) as `gaussBra m h_g *ᵥ ((1 ⊗ E_mᴴ) *ᵥ φ_split)`; apply `integral_normSq_gaussBra`
  (`LAppGaussRes`) and use `E_m E_mᴴ = symmetricProjectionMatrix m` together with the symmetry of
  `φ` on all `N` sites (hence on the last `m` sites).
* `reserve_first_moment_sector`: by `gaussTs_inner` (`LAppGaussResA`) and `gaussTs_supplyA_apply`
  (`LAppGenerator`), the integral equals
  `⟨φ_split, (1 ⊗ E_m (symOneBody m (single b a 1 ⊗ₖ 1) - (m/n) δ_{ab} 1) E_mᴴ) φ_split⟩`.
  Use `tpOneBody_mul_occupationEmbedding` (`LAppGaussMomentsA`) and symmetry of `φ` on the last `m`
  sites to get `∑_{t ∈ last m} ⟨φ, (1 ⊗ tpSite N t (single b a 1 ⊗ₖ 1)) φ⟩ - (m/n) δ_{ab} ‖φ‖²`.
  By symmetry of `φ` on all `N` sites (`Equiv.swap 0 t` and `tpSite_permEquiv`), every `t` in the
  sum equals the `t = 0` term `nextRetainedState N _ φ a b`, giving `m * (σ - (p/n) 1) a b`.
* `reserve_bias_unnorm`: for any unit `z : EuclideanSpace ℂ c`, take `reQuad` of
  `reserveState_sub_smul_eq` (since `reserveState φ - (p/n) 1` is Hermitian by
  `nextRetainedState_posSemidef`). Pull `reQuad` inside the integral, apply `abs_reQuad_le` to
  `supplyA m h_g`, split `‖supplyA m h_g‖ ≤ √m * (u + max (‖supplyA m h_g‖ / √m - u) 0)`, use
  `reserveDensity φ h_g ≤ w_dom h_g` on the nonnegative excess term, and conclude via
  `exists_unit_abs_reQuad_eq_norm` (`LAppNet`) and `integral_reserveDensity1`.
* `integral_reserveDensitySupply`: expand `reserveDensity1` and exchange finite sums with the `g`
  integral using `integral_supplySqrt_gaussQ` (`LAppSupplyA`), giving
  `Tr(E_{2m}† (1_m ⊗ E_m |q_m(h)⟩⟨q_m(h)| E_m†) E_{2m} * supplyState (2 * m))`. Apply
  `trace_mul_supplyState` (`LAppSupplyA`), `occupationEmbedding_mulVec_supplyVec`, `tpVec_split`
  (`LAppSupply`), `sum_normSq_supplyPair` (`LAppSupplyA`) to trace out the first `m` pairs, and
  `trace_mul_supplyState` back at level `m` to get `⟨q_m(h), supplyState m *ᵥ q_m(h)⟩ = supplyDensity m h`.
* `integral_reserveDensitySupply_mul`: Tonelli (`lintegral_lintegral_swap`) using nonnegativity
  and continuity of `reserveDensitySupply`, together with `integral_reserveDensitySupply` and
  `supplyMeasure_eq_withDensity` (`LAppGenerator`).
* `expect_div_prefixMass_le`: partition `Finset.univ` along `restrictPrefix i`
  (`Finset.sum_fiberwise_of_maps_to` / `Fintype.sum_fiberwise`); each nonempty fiber containing `r₀`
  is `prefixSet i r₀`, where `prefixMass i` is constant and sums `P.mass` to `prefixMass i r₀`.
* `reserve_excess_expect_le` / `reserve_excess_lintegral_le`: pointwise for every `g`,
  `supplyDensity (2 * m) g * (P g).expect (reserveExcessNorm m u P i w_past g) ≤
  ∫ h_g, reserveDensitySupply m g h_g * max (‖supplyA m h_g‖ / √m - u) 0 ∂cgaussPi`
  (trivial when `supplyDensity (2 * m) g = 0`; otherwise use `expect_div_prefixMass_le`,
  `integral_finset_sum`, and `hw_sum`). Integrate over `g` via `integral_supplyMeasure`,
  `integral_reserveDensitySupply_mul`, and `integral_excess_supplyA_le` (`LAppGenerator`).

Private helpers go in the namespace `Indefinite.LApp.LAppReserveAAux`.
-/

set_option autoImplicit false

namespace Indefinite.LApp

open MeasureTheory ComplexConjugate QIT
open scoped Nat Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

noncomputable section

/-! ### Normalized generator contraction `M̃(g)` and trace-norm helper -/

section NormSupplyM

variable {c : Type} [Fintype c] [DecidableEq c]

/-- The normalized generator matrix `M̃(g) = M(g) / max 1 ‖M(g)‖` (`app:reserve`, `[H26]`):
a traceless Hermitian contraction for every `g`. -/
def normSupplyM (g : c × c → ℂ) : Matrix c c ℂ :=
  ((max 1 ‖supplyM g‖)⁻¹ : ℝ) • supplyM g

theorem normSupplyM_isHermitian (g : c × c → ℂ) : (normSupplyM g).IsHermitian := by
  show (normSupplyM g)ᴴ = normSupplyM g
  rw [normSupplyM, Matrix.conjTranspose_smul, (supplyM_isHermitian g).eq, star_trivial]

theorem normSupplyM_trace (g : c × c → ℂ) : (normSupplyM g).trace = 0 := by
  rw [normSupplyM, Matrix.trace_smul, supplyM_trace, smul_zero]

theorem norm_normSupplyM_le_one (g : c × c → ℂ) : ‖normSupplyM g‖ ≤ 1 := by
  have hpos : (0 : ℝ) < max 1 ‖supplyM g‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [normSupplyM, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_iff₀ hpos,
    mul_one]
  exact le_max_right _ _

theorem supplyM_eq_max_smul_normSupplyM (g : c × c → ℂ) :
    supplyM g = (max 1 ‖supplyM g‖ : ℝ) • normSupplyM g := by
  have hne : max 1 ‖supplyM g‖ ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  rw [normSupplyM, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- Converting operator norm to trace norm costs a factor `n = card c` (`app:reserve`):
`‖Tr(M X)‖ ≤ n ‖M‖ ‖X‖` for all `M, X : Matrix c c ℂ`. -/
theorem norm_trace_mul_le (M X : Matrix c c ℂ) :
    ‖(M * X).trace‖ ≤ (Fintype.card c : ℝ) * ‖M‖ * ‖X‖ := by
  have hentry : ∀ i : c, ‖(M * X) i i‖ ≤ ‖M * X‖ := fun i => by
    let e : EuclideanSpace ℂ c := EuclideanSpace.single i (1 : ℂ)
    have he : ‖e‖ = 1 := by simp [e]
    have hval : (M * X) i i = inner ℂ e (Matrix.toEuclideanCLM (n := c) (𝕜 := ℂ) (M * X) e) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
      simp [e, dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hval]
    calc ‖inner ℂ e (Matrix.toEuclideanCLM (n := c) (𝕜 := ℂ) (M * X) e)‖
        ≤ ‖e‖ * ‖Matrix.toEuclideanCLM (n := c) (𝕜 := ℂ) (M * X) e‖ := norm_inner_le_norm _ _
      _ ≤ ‖e‖ * (‖Matrix.toEuclideanCLM (n := c) (𝕜 := ℂ) (M * X)‖ * ‖e‖) :=
          mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (n := c) (𝕜 := ℂ) (M * X)).le_opNorm e)
            (norm_nonneg _)
      _ = ‖M * X‖ := by rw [he, Matrix.l2_opNorm_toEuclideanCLM]; ring
  calc ‖(M * X).trace‖ = ‖∑ i : c, (M * X) i i‖ := rfl
    _ ≤ ∑ i : c, ‖(M * X) i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : c, ‖M * X‖ := Finset.sum_le_sum fun i _ => hentry i
    _ = (Fintype.card c : ℝ) * ‖M * X‖ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card c : ℝ) * (‖M‖ * ‖X‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le M X) (Nat.cast_nonneg _)
    _ = (Fintype.card c : ℝ) * ‖M‖ * ‖X‖ := by ring

end NormSupplyM

/-! ### Splitting unused pairs and the single-sector reserve identity (`[H26](1)–(2)`) -/

section ReserveSector

variable {c : Type} [Fintype c] [DecidableEq c]

/-- Split `N` pairs into the first `N - m` active unused pairs and the last `m` reserved pairs
(`m ≤ N`), directly through `QIT.tensorPowerEquiv` (avoiding index casts). For counter sector
`k : Fin m` of `LAppSupply.supplyIsoSector`, taking `N = 2 * m - k` puts the next unused pair at
index `0` of the first factor and the untouched `m` reserved pairs in the second factor. -/
def splitLastEquiv (N m : ℕ) (h : m ≤ N) :
    QIT.TensorPower (c × c) N ≃
      QIT.TensorPower (c × c) (N - m) × QIT.TensorPower (c × c) m where
  toFun w :=
    ((QIT.tensorPowerEquiv (a := c × c) (N - m)).symm fun i =>
        QIT.tensorPowerEquiv (a := c × c) N w ⟨i.1, by omega⟩,
      (QIT.tensorPowerEquiv (a := c × c) m).symm fun j =>
        QIT.tensorPowerEquiv (a := c × c) N w ⟨(N - m) + j.1, by omega⟩)
  invFun p :=
    (QIT.tensorPowerEquiv (a := c × c) N).symm fun t =>
      if ht : (t : ℕ) < N - m then
        QIT.tensorPowerEquiv (a := c × c) (N - m) p.1 ⟨t.1, ht⟩
      else
        QIT.tensorPowerEquiv (a := c × c) m p.2 ⟨t.1 - (N - m), by omega⟩
  left_inv w := by
    apply (QIT.tensorPowerEquiv (a := c × c) N).injective
    rw [Equiv.apply_symm_apply]
    funext t
    by_cases ht : (t : ℕ) < N - m
    · rw [dif_pos ht, Equiv.apply_symm_apply]
    · rw [dif_neg ht, Equiv.apply_symm_apply]
      apply congrArg ((QIT.tensorPowerEquiv (a := c × c) N) w)
      apply Fin.ext
      dsimp
      omega
  right_inv p := by
    apply Prod.ext
    · apply (QIT.tensorPowerEquiv (a := c × c) (N - m)).injective
      rw [Equiv.apply_symm_apply]
      funext i
      rw [Equiv.apply_symm_apply, dif_pos i.2]
    · apply (QIT.tensorPowerEquiv (a := c × c) m).injective
      rw [Equiv.apply_symm_apply]
      funext j
      rw [Equiv.apply_symm_apply]
      dsimp only
      rw [dif_neg (by omega)]
      apply congrArg ((QIT.tensorPowerEquiv (a := c × c) m) p.2)
      apply Fin.ext
      dsimp
      omega

/-- The unnormalized reduced state of the retained leg (first component `c`) of the next unused
pair (site `0` among `N > 0` unused pairs) of a vector `ψ ∈ ℂ^X ⊗ (ℂ^c ⊗ ℂ^c)^{⊗N}`:
`σ a b = ⟨ψ, (1_X ⊗ (|b⟩⟨a| ⊗ 1)_{site 0}) ψ⟩ = ∑ ψ(x, (a, α), rest) conj ψ(x, (b, α), rest)`. -/
def nextRetainedState {X : Type*} [Fintype X] [DecidableEq X] (N : ℕ) (hN : 0 < N)
    (ψ : X × QIT.TensorPower (c × c) N → ℂ) : Matrix c c ℂ :=
  Matrix.of fun a b =>
    star ψ ⬝ᵥ
      (((1 : Matrix X X ℂ) ⊗ₖ
        tpSite N ⟨0, hN⟩ (Matrix.single b a (1 : ℂ) ⊗ₖ (1 : Matrix c c ℂ))) *ᵥ ψ)

namespace LAppReserveAAux

section Helpers

variable {c : Type} [Fintype c] [DecidableEq c]

private theorem star_eq_conj (z : ℂ) : star z = conj z := rfl

private theorem sum_tensorPower_succ {ι M : Type*} [Fintype ι] [AddCommMonoid M] (k : ℕ)
    (f : QIT.TensorPower ι (k + 1) → M) :
    ∑ o, f o = ∑ y : ι, ∑ v : QIT.TensorPower ι k, f (y, v) :=
  Fintype.sum_prod_type f

private theorem tpSite_succ_zero_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (A : Matrix ι ι ℂ) (y y' : ι) (v v' : QIT.TensorPower ι k) :
    tpSite (k + 1) 0 A ((y, v) : QIT.TensorPower ι (k + 1))
        ((y', v') : QIT.TensorPower ι (k + 1)) =
      if v = v' then A y y' else 0 := by
  rw [tpSite_apply, tensorPowerEquiv_succ_zero, tensorPowerEquiv_succ_zero]
  have hiff : (∀ s : Fin (k + 1), s ≠ 0 →
      tensorPowerEquiv (k + 1) ((y, v) : QIT.TensorPower ι (k + 1)) s =
        tensorPowerEquiv (k + 1) ((y', v') : QIT.TensorPower ι (k + 1)) s) ↔ v = v' := by
    constructor
    · intro h
      apply (tensorPowerEquiv (a := ι) k).injective
      funext i
      have h1 := h i.succ (Fin.succ_ne_zero i)
      rwa [tensorPowerEquiv_succ_succ, tensorPowerEquiv_succ_succ] at h1
    · rintro rfl s hs
      obtain ⟨i, rfl⟩ : ∃ i : Fin k, s = i.succ := by
        rcases Fin.eq_zero_or_eq_succ s with h0 | h1
        · exact absurd h0 hs
        · exact h1
      rw [tensorPowerEquiv_succ_succ, tensorPowerEquiv_succ_succ]
  by_cases h : v = v'
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

private theorem tpSite_permEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (t : Fin k) (A : Matrix ι ι ℂ) (σ : Equiv.Perm (Fin k))
    (x y : QIT.TensorPower ι k) :
    tpSite k t A (permEquiv k σ x) (permEquiv k σ y) = tpSite k (σ⁻¹ t) A x y := by
  have hx : ∀ s, tensorPowerEquiv k (permEquiv k σ x) s = tensorPowerEquiv k x (σ⁻¹ s) :=
    fun s => by rw [tensorPowerEquiv_permEquiv]
  have hy : ∀ s, tensorPowerEquiv k (permEquiv k σ y) s = tensorPowerEquiv k y (σ⁻¹ s) :=
    fun s => by rw [tensorPowerEquiv_permEquiv]
  have hiff : (∀ s, s ≠ t → tensorPowerEquiv k (permEquiv k σ x) s =
        tensorPowerEquiv k (permEquiv k σ y) s) ↔
      (∀ s, s ≠ σ⁻¹ t → tensorPowerEquiv k x s = tensorPowerEquiv k y s) := by
    constructor
    · intro h s hs
      have e : σ⁻¹ (σ s) = s := by simp
      have h1 := h (σ s) (fun hc => hs (by rw [← hc, e]))
      rwa [hx, hy, e] at h1
    · intro h s hs
      rw [hx, hy]
      exact h (σ⁻¹ s) (fun hc => hs ((σ⁻¹ : Equiv.Perm (Fin k)).injective hc))
  rw [tpSite_apply, tpSite_apply, hx, hy]
  by_cases h : ∀ s, s ≠ σ⁻¹ t → tensorPowerEquiv k x s = tensorPowerEquiv k y s
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

private theorem gaussAmp_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (ψ : TensorPowerProfile ι k → ℂ) (g : ι → ℂ) :
    gaussAmp k ψ g = ∑ p, conj (gaussQ k g p) * ψ p := by
  simp only [gaussAmp, dotProduct, Pi.star_apply]; rfl

private theorem norm_gaussAmp_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (ψ : TensorPowerProfile ι k → ℂ) (g : ι → ℂ) :
    ‖gaussAmp k ψ g‖ ≤ (∑ p, ‖ψ p‖) * (1 + ∑ x, ‖g x‖ ^ 2) ^ k := by
  rw [gaussAmp_eq_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_mul, Complex.norm_conj, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_gaussQ_le k g p) (norm_nonneg _)

private theorem re_star_dotProduct_self {α : Type*} [Fintype α] (v : α → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, star_eq_conj, Complex.conj_mul']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem normSq_mulVec_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix β α ℂ) (v : α → ℂ) :
    ∑ b, ‖(M *ᵥ v) b‖ ^ 2 = (star v ⬝ᵥ ((Mᴴ * M) *ᵥ v)).re := by
  rw [← re_star_dotProduct_self (M *ᵥ v), Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]

private theorem integrable_mul_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ) (hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ) :
    Integrable (fun x => f x * g x) μ := by
  refine ((hf2.fun_add hg2).div_const 2).mono' (hf.mul hg) (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

private theorem integral_complex_re {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : Integrable f μ) :
    ∫ x, (f x).re ∂μ = (∫ x, f x ∂μ).re :=
  Complex.reCLM.integral_comp_comm hf

private theorem integrable_complex_re {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : Integrable f μ) :
    Integrable (fun x => (f x).re) μ :=
  Complex.reCLM.integrable_comp hf

private theorem sum_normSq_tpVec (v : c × c → ℂ) (k : ℕ) :
    ∑ w : QIT.TensorPower (c × c) k, ‖tpVec v k w‖ ^ 2 = (∑ x, ‖v x‖ ^ 2) ^ k := by
  rw [← (QIT.tensorPowerEquiv (a := c × c) k).symm.sum_comp (fun w => ‖tpVec v k w‖ ^ 2)]
  have hpt : ∀ f : Fin k → c × c,
      ‖tpVec v k ((QIT.tensorPowerEquiv (a := c × c) k).symm f)‖ ^ 2 =
        ∏ i : Fin k, ‖v (f i)‖ ^ 2 := fun f => by
    rw [tpVec_apply, Equiv.apply_symm_apply, norm_prod, Finset.prod_pow]
  simp_rw [hpt]
  rw [← Fintype.prod_sum (fun (_ : Fin k) x => ‖v x‖ ^ 2), Finset.prod_const, Finset.card_fin]

private theorem integrable_supplyVec_mul_conj [Nonempty c] (k : ℕ)
    (p p' : TensorPowerProfile (c × c) k) :
    Integrable (fun U : Matrix.unitaryGroup c ℂ =>
      supplyVec k (U : Matrix c c ℂ) p * conj (supplyVec k (U : Matrix c c ℂ) p'))
      (QIT.unitaryHaarMeasure (a := c)) := by
  have hbd : ∀ (U : Matrix.unitaryGroup c ℂ) (q : TensorPowerProfile (c × c) k),
      ‖supplyVec k (U : Matrix c c ℂ) q‖ ≤ 1 := fun U q => by
    have hnorm_sum : ∑ q' : TensorPowerProfile (c × c) k,
        ‖supplyVec k (U : Matrix c c ℂ) q'‖ ^ 2 = 1 := by
      have h := normSq_mulVec_eq (M := ICO.MHSymmetric.occupationEmbedding (a := c × c) k)
        (supplyVec k (U : Matrix c c ℂ))
      rw [ICO.MHSymmetric.occupationEmbedding_gram, Matrix.one_mulVec,
        re_star_dotProduct_self, occupationEmbedding_mulVec_supplyVec,
        sum_normSq_tpVec, sum_normSq_supplyPair U.2, one_pow] at h
      exact h.symm
    have hle : ‖supplyVec k (U : Matrix c c ℂ) q‖ ^ 2 ≤ 1 := by
      rw [← hnorm_sum]
      exact Finset.single_le_sum (f := fun q' => ‖supplyVec k (U : Matrix c c ℂ) q'‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ q)
    nlinarith [norm_nonneg (supplyVec k (U : Matrix c c ℂ) q)]
  have hmeas : Continuous fun U : Matrix.unitaryGroup c ℂ =>
      supplyVec k (U : Matrix c c ℂ) p * conj (supplyVec k (U : Matrix c c ℂ) p') :=
    ((continuous_supplyVec k p).comp continuous_subtype_val).mul
      (Complex.continuous_conj.comp ((continuous_supplyVec k p').comp continuous_subtype_val))
  refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun U => ?_)
  rw [norm_mul, Complex.norm_conj]
  nlinarith [hbd U p, hbd U p', norm_nonneg (supplyVec k (U : Matrix c c ℂ) p),
    norm_nonneg (supplyVec k (U : Matrix c c ℂ) p')]

private theorem quad_vecMulVec {α : Type*} [Fintype α] (g y : α → ℂ) :
    star y ⬝ᵥ (Matrix.vecMulVec g (star g) *ᵥ y) = (star y ⬝ᵥ g) * (star g ⬝ᵥ y) := by
  simp only [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
  ring

private theorem trace_mul_vecMulVec_self {α : Type*} [Fintype α]
    (ρ : Matrix α α ℂ) (y : α → ℂ) :
    (ρ * Matrix.vecMulVec y (star y)).trace = star y ⬝ᵥ (ρ *ᵥ y) := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

private theorem norm_one_le_one : ‖(1 : Matrix c c ℂ)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (n := c) (𝕜 := ℂ) 1]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, map_one, ContinuousLinearMap.one_apply]

private theorem gaussTsIntegrable_supplyA (l : ℕ) (i j : c) :
    GaussTsIntegrable l fun g : c × c → ℂ => supplyA l g i j := by
  have hfn : (fun g : c × c → ℂ => supplyA l g i j) = fun g =>
      (gaussD g i j - (Fintype.card c : ℂ) * (if j = i then 1 else 0)) -
        ((l : ℂ) / (Fintype.card c : ℂ) * (if i = j then 1 else 0)) := by
    funext g
    simp only [supplyA, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul]
    by_cases hij : i = j
    · subst hij
      simp only [if_true, mul_one, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_div]
      ring
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  rw [hfn]
  exact ((gaussTsIntegrable_gaussD_apply l i j).sub (gaussTsIntegrable_const l _)).sub
    (gaussTsIntegrable_const l _)

private theorem ofReal_integral_le_lintegral_ofReal' {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : α → ℝ) (hf0 : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hf : Integrable f μ
  · exact (ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf0)).le
  · rw [integral_undef hf, ENNReal.ofReal_zero]
    exact bot_le

private theorem tpVec_splitLastEquiv (v : c × c → ℂ) (N m : ℕ) (h : m ≤ N)
    (w : QIT.TensorPower (c × c) N) :
    tpVec v N w =
      tpVec v (N - m) (splitLastEquiv (c := c) N m h w).1 *
        tpVec v m (splitLastEquiv (c := c) N m h w).2 := by
  have hNm : (N - m) + m = N := Nat.sub_add_cancel h
  simp only [tpVec_apply, splitLastEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
  let e : (Fin (N - m) ⊕ Fin m) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr hNm)
  rw [← e.prod_comp (fun t => v (QIT.tensorPowerEquiv N w t)), Fintype.prod_sum_type]
  congr 1

private theorem nextRetainedState_succ_apply {X : Type*} [Fintype X] [DecidableEq X]
    (m : ℕ) (ψ : X × QIT.TensorPower (c × c) (m + 1) → ℂ) (a b : c) :
    nextRetainedState (m + 1) (Nat.succ_pos m) ψ a b =
      ∑ x : X, ∑ α : c, ∑ rest : QIT.TensorPower (c × c) m,
        ψ (x, ((a, α), rest)) * star (ψ (x, ((b, α), rest))) := by
  unfold nextRetainedState
  rw [Matrix.of_apply, dotProduct, Fintype.sum_prod_type]
  simp_rw [sum_tensorPower_succ]
  simp only [Pi.star_apply, Matrix.mulVec, dotProduct]
  have hinner : ∀ (x : X) (y : c × c) (v : QIT.TensorPower (c × c) m),
      (((1 : Matrix X X ℂ) ⊗ₖ
          tpSite (m + 1) 0 (Matrix.single b a (1 : ℂ) ⊗ₖ (1 : Matrix c c ℂ))) *ᵥ ψ)
          (x, (y, v)) =
        if y.1 = b then ψ (x, ((a, y.2), v)) else 0 := by
    intro x ⟨y1, y2⟩ v
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp_rw [sum_tensorPower_succ]
      rw [Finset.sum_eq_single (a, y2)]
      · rw [Finset.sum_eq_single v]
        · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
            tpSite_succ_zero_apply, ↓reduceIte, Matrix.single_apply]
          by_cases hy1 : y1 = b
          · subst hy1; simp
          · simp [hy1, Ne.symm hy1]
        · intro v' _ hv'
          simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
            tpSite_succ_zero_apply, if_neg hv'.symm, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro ⟨y1', y2'⟩ _ hy'
        refine Finset.sum_eq_zero fun v' _ => ?_
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
          tpSite_succ_zero_apply, Matrix.single_apply, Matrix.one_apply]
        split_ifs with hv h1 h2
        · exfalso; apply hy'; exact Prod.ext h1.2.symm h2.symm
        · ring
        · ring
        · ring
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun p _ => ?_
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx'.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun rest _ => ?_
    change star (ψ (x, ((b, α), rest))) *
      (((1 : Matrix X X ℂ) ⊗ₖ
        tpSite (m + 1) 0 (Matrix.single b a (1 : ℂ) ⊗ₖ (1 : Matrix c c ℂ))) *ᵥ ψ)
        (x, ((b, α), rest)) = _
    rw [hinner x (b, α) rest, if_pos rfl, mul_comm]
  · intro y1 _ hy1
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun rest _ => ?_
    change star (ψ (x, ((y1, α), rest))) *
      (((1 : Matrix X X ℂ) ⊗ₖ
        tpSite (m + 1) 0 (Matrix.single b a (1 : ℂ) ⊗ₖ (1 : Matrix c c ℂ))) *ᵥ ψ)
        (x, ((y1, α), rest)) = 0
    rw [hinner x (y1, α) rest, if_neg hy1, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem sym_perm_invariant {X : Type*} [Fintype X] [DecidableEq X] (N : ℕ)
    {ψ : X × QIT.TensorPower (c × c) N → ℂ}
    (hψ : ((1 : Matrix X X ℂ) ⊗ₖ symmetricProjectionMatrix (a := c × c) N) *ᵥ ψ = ψ)
    (σ : Equiv.Perm (Fin N)) (x : X) (w : QIT.TensorPower (c × c) N) :
    ψ (x, permEquiv N σ w) = ψ (x, w) := by
  have hmem : (fun w' => ψ (x, w')) ∈ symmetricSubspace (a := c × c) N := by
    rw [mem_symmetric_iff_symmetricProjectionMatrix_mulVec_eq_self]
    funext w'
    have h1 := congrFun hψ (x, w')
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single x] at h1
    · simpa only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.mulVec,
        dotProduct] using h1
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun w'' _ => ?_
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact congrFun ((mem_symmetric (a := c × c) N _).mp hmem σ) w

private def extLastPerm (N m : ℕ) (h : m ≤ N) (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin N) where
  toFun t :=
    if ht : (t : ℕ) < N - m then t
    else ⟨(N - m) + (τ ⟨t.1 - (N - m), by omega⟩).1, by have := (τ ⟨t.1 - (N - m), by omega⟩).2; omega⟩
  invFun t :=
    if ht : (t : ℕ) < N - m then t
    else ⟨(N - m) + (τ.symm ⟨t.1 - (N - m), by omega⟩).1, by
      have := (τ.symm ⟨t.1 - (N - m), by omega⟩).2; omega⟩
  left_inv t := by
    by_cases ht : (t : ℕ) < N - m
    · simp [ht]
    · simp only [dif_neg ht, show ¬ ((N - m) + (τ ⟨t.1 - (N - m), by omega⟩).1 < N - m) by omega,
        dite_false]
      apply Fin.ext
      dsimp only
      have hsub : (N - m) + (τ ⟨t.1 - (N - m), by omega⟩).1 - (N - m) = (τ ⟨t.1 - (N - m), by omega⟩).1 := by
        omega
      have heq : (⟨(N - m) + (τ ⟨t.1 - (N - m), by omega⟩).1 - (N - m), by omega⟩ : Fin m) =
          τ ⟨t.1 - (N - m), by omega⟩ := Fin.ext hsub
      rw [heq, Equiv.symm_apply_apply]
      dsimp only
      omega
  right_inv t := by
    by_cases ht : (t : ℕ) < N - m
    · simp [ht]
    · simp only [dif_neg ht,
        show ¬ ((N - m) + (τ.symm ⟨t.1 - (N - m), by omega⟩).1 < N - m) by omega, dite_false]
      apply Fin.ext
      dsimp only
      have hsub : (N - m) + (τ.symm ⟨t.1 - (N - m), by omega⟩).1 - (N - m) =
          (τ.symm ⟨t.1 - (N - m), by omega⟩).1 := by omega
      have heq : (⟨(N - m) + (τ.symm ⟨t.1 - (N - m), by omega⟩).1 - (N - m), by omega⟩ : Fin m) =
          τ.symm ⟨t.1 - (N - m), by omega⟩ := Fin.ext hsub
      rw [heq, Equiv.apply_symm_apply]
      dsimp only
      omega

private theorem splitLastEquiv_symm_perm (N m : ℕ) (h : m ≤ N) (τ : Equiv.Perm (Fin m))
    (u : QIT.TensorPower (c × c) (N - m)) (v : QIT.TensorPower (c × c) m) :
    (splitLastEquiv (c := c) N m h).symm (u, permEquiv m τ v) =
      permEquiv N (extLastPerm N m h τ) ((splitLastEquiv (c := c) N m h).symm (u, v)) := by
  apply (QIT.tensorPowerEquiv (a := c × c) N).injective
  rw [tensorPowerEquiv_permEquiv]
  funext t
  simp only [splitLastEquiv, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
  by_cases ht : (t : ℕ) < N - m
  · have hinv : (extLastPerm N m h τ)⁻¹ t = t := by
      show (if _ : (t : ℕ) < N - m then t else _) = t
      exact dif_pos ht
    rw [hinv, dif_pos ht, dif_pos ht]
  · have hinv : (extLastPerm N m h τ)⁻¹ t =
        ⟨(N - m) + (τ.symm ⟨t.1 - (N - m), by omega⟩).1, by
          have := (τ.symm ⟨t.1 - (N - m), by omega⟩).2; omega⟩ := by
      show (if _ : (t : ℕ) < N - m then t else _) = _
      exact dif_neg ht
    rw [hinv, dif_neg ht, dif_neg (by dsimp only; omega), tensorPowerEquiv_permEquiv]
    dsimp only
    exact congrArg (QIT.tensorPowerEquiv m v)
      (Fin.ext (by simp only [Nat.add_sub_cancel_left]; rfl))

private def phiSplit {X : Type*} (N m : ℕ) (h : m ≤ N)
    (ψ : X × QIT.TensorPower (c × c) N → ℂ) :
    (X × QIT.TensorPower (c × c) (N - m)) × QIT.TensorPower (c × c) m → ℂ :=
  fun p => ψ (p.1.1, (splitLastEquiv (c := c) N m h).symm (p.1.2, p.2))

private def reserveXi {X : Type*} [Fintype X] [DecidableEq X] (N m : ℕ) (h : m ≤ N)
    (ψ : X × QIT.TensorPower (c × c) N → ℂ) :
    (X × QIT.TensorPower (c × c) (N - m)) × TensorPowerProfile (c × c) m → ℂ :=
  ((1 : Matrix (X × QIT.TensorPower (c × c) (N - m)) (X × QIT.TensorPower (c × c) (N - m)) ℂ) ⊗ₖ
    (ICO.MHSymmetric.occupationEmbedding (a := c × c) m)ᴴ) *ᵥ phiSplit N m h ψ

private theorem reserveXi_embed {X : Type*} [Fintype X] [DecidableEq X] (N m : ℕ) (h : m ≤ N)
    {ψ : X × QIT.TensorPower (c × c) N → ℂ}
    (hψ : ((1 : Matrix X X ℂ) ⊗ₖ symmetricProjectionMatrix (a := c × c) N) *ᵥ ψ = ψ) :
    ((1 : Matrix (X × QIT.TensorPower (c × c) (N - m)) (X × QIT.TensorPower (c × c) (N - m)) ℂ) ⊗ₖ
      ICO.MHSymmetric.occupationEmbedding (a := c × c) m) *ᵥ reserveXi N m h ψ =
      phiSplit N m h ψ := by
  unfold reserveXi
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    ICO.MHSymmetric.occupationEmbedding_projection]
  funext ⟨⟨x, u⟩, v⟩
  have hmem : (fun v' => phiSplit N m h ψ ((x, u), v')) ∈ symmetricSubspace (a := c × c) m := by
    rw [mem_symmetric]
    intro τ
    funext v'
    dsimp only [Function.comp_apply, phiSplit]
    rw [splitLastEquiv_symm_perm, sym_perm_invariant N hψ]
  have hfix := congrFun
    ((mem_symmetric_iff_symmetricProjectionMatrix_mulVec_eq_self m _).mp hmem) v
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single (x, u)]
  · simpa only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.mulVec,
      dotProduct] using hfix
  · intro q _ hq
    refine Finset.sum_eq_zero fun v' _ => ?_
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hq.symm]
  · intro h'; exact absurd (Finset.mem_univ _) h'

omit [DecidableEq c] in
private theorem sum_normSq_phiSplit {X : Type*} [Fintype X] (N m : ℕ) (h : m ≤ N)
    (ψ : X × QIT.TensorPower (c × c) N → ℂ) :
    ∑ p, ‖phiSplit N m h ψ p‖ ^ 2 = ∑ z, ‖ψ z‖ ^ 2 := by
  let e : (X × QIT.TensorPower (c × c) (N - m)) × QIT.TensorPower (c × c) m ≃
      X × QIT.TensorPower (c × c) N :=
    (Equiv.prodAssoc X _ _).trans (Equiv.prodCongr (Equiv.refl X) (splitLastEquiv (c := c) N m h).symm)
  exact e.sum_comp fun z => ‖ψ z‖ ^ 2

private theorem sum_normSq_reserveXi {X : Type*} [Fintype X] [DecidableEq X] (N m : ℕ) (h : m ≤ N)
    {ψ : X × QIT.TensorPower (c × c) N → ℂ}
    (hψ : ((1 : Matrix X X ℂ) ⊗ₖ symmetricProjectionMatrix (a := c × c) N) *ᵥ ψ = ψ) :
    ∑ i, ‖reserveXi N m h ψ i‖ ^ 2 = ∑ z, ‖ψ z‖ ^ 2 := by
  let E := (1 : Matrix (X × QIT.TensorPower (c × c) (N - m)) (X × QIT.TensorPower (c × c) (N - m)) ℂ) ⊗ₖ
    ICO.MHSymmetric.occupationEmbedding (a := c × c) m
  have hgram : Eᴴ * E = 1 := by
    dsimp [E]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, ICO.MHSymmetric.occupationEmbedding_gram, Matrix.one_kronecker_one]
  have h1 : ∑ i, ‖reserveXi N m h ψ i‖ ^ 2 = ∑ p, ‖(E *ᵥ reserveXi N m h ψ) p‖ ^ 2 := by
    rw [normSq_mulVec_eq, hgram, Matrix.one_mulVec, re_star_dotProduct_self]
  rw [h1, reserveXi_embed N m h hψ, sum_normSq_phiSplit]

private theorem tpSite_last_phiSplit {X : Type*} [Fintype X] [DecidableEq X] (N m : ℕ) (h : m ≤ N)
    (ψ : X × QIT.TensorPower (c × c) N → ℂ) (A : Matrix (c × c) (c × c) ℂ) (j : Fin m) :
    star (phiSplit N m h ψ) ⬝ᵥ
        (((1 : Matrix (X × QIT.TensorPower (c × c) (N - m))
              (X × QIT.TensorPower (c × c) (N - m)) ℂ) ⊗ₖ tpSite m j A) *ᵥ phiSplit N m h ψ) =
      star ψ ⬝ᵥ
        (((1 : Matrix X X ℂ) ⊗ₖ tpSite N ⟨(N - m) + j.1, by have := j.2; omega⟩ A) *ᵥ ψ) := by
  let e : (X × QIT.TensorPower (c × c) (N - m)) × QIT.TensorPower (c × c) m ≃
      X × QIT.TensorPower (c × c) N :=
    (Equiv.prodAssoc X _ _).trans (Equiv.prodCongr (Equiv.refl X) (splitLastEquiv (c := c) N m h).symm)
  have hmat : ∀ p p',
      ((1 : Matrix (X × QIT.TensorPower (c × c) (N - m))
            (X × QIT.TensorPower (c × c) (N - m)) ℂ) ⊗ₖ tpSite m j A) p p' =
        ((1 : Matrix X X ℂ) ⊗ₖ tpSite N ⟨(N - m) + j.1, by have := j.2; omega⟩ A) (e p) (e p') := by
    intro ⟨⟨x, u⟩, v⟩ ⟨⟨x', u'⟩, v'⟩
    simp only [e, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, tpSite_apply]
    by_cases hx : x = x'
    · subst hx
      simp only [Prod.mk.injEq, true_and, ↓reduceIte, one_mul]
      by_cases hu : u = u'
      · subst hu
        simp only [↓reduceIte, one_mul]
        have hcoord : ∀ t : Fin N,
            tensorPowerEquiv N ((splitLastEquiv (c := c) N m h).symm (u, v)) t =
              tensorPowerEquiv N ((splitLastEquiv (c := c) N m h).symm (u, v')) t ↔
              if ht : (t : ℕ) < N - m then True
              else tensorPowerEquiv m v ⟨t.1 - (N - m), by omega⟩ =
                tensorPowerEquiv m v' ⟨t.1 - (N - m), by omega⟩ := by
          intro t
          simp only [splitLastEquiv, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
          by_cases ht : (t : ℕ) < N - m <;> simp [ht]
        have hiff : (∀ s : Fin m, s ≠ j → tensorPowerEquiv m v s = tensorPowerEquiv m v' s) ↔
            (∀ t : Fin N, t ≠ ⟨(N - m) + j.1, by have := j.2; omega⟩ →
              tensorPowerEquiv N ((splitLastEquiv (c := c) N m h).symm (u, v)) t =
                tensorPowerEquiv N ((splitLastEquiv (c := c) N m h).symm (u, v')) t) := by
          constructor
          · intro hs t ht
            rw [hcoord]
            by_cases hlt : (t : ℕ) < N - m
            · simp [hlt]
            · simp only [dif_neg hlt]
              refine hs ⟨t.1 - (N - m), by omega⟩ fun heq => ht ?_
              have hv := congrArg Fin.val heq
              dsimp only at hv
              apply Fin.ext; dsimp only; omega
          · intro hs s hsj
            have hne : (⟨(N - m) + s.1, by have := s.2; omega⟩ : Fin N) ≠
                ⟨(N - m) + j.1, by have := j.2; omega⟩ := fun heq =>
              hsj (Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega))
            have h1 := (hcoord ⟨(N - m) + s.1, by have := s.2; omega⟩).mp (hs _ hne)
            have hnot : ¬ ((N - m) + s.1 < N - m) := by omega
            simp only [dif_neg hnot] at h1
            have heq : (⟨(N - m) + s.1 - (N - m), by omega⟩ : Fin m) = s := Fin.ext (by dsimp; omega)
            rwa [heq] at h1
        have hself : tensorPowerEquiv N ((splitLastEquiv (c := c) N m h).symm (u, v))
              ⟨(N - m) + j.1, by have := j.2; omega⟩ = tensorPowerEquiv m v j ∧
            tensorPowerEquiv N ((splitLastEquiv (c := c) N m h).symm (u, v'))
              ⟨(N - m) + j.1, by have := j.2; omega⟩ = tensorPowerEquiv m v' j := by
          simp only [splitLastEquiv, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply,
            show ¬ ((N - m) + j.1 < N - m) by omega, dite_false]
          exact ⟨congrArg (tensorPowerEquiv m v) (Fin.ext (by dsimp; omega)),
            congrArg (tensorPowerEquiv m v') (Fin.ext (by dsimp; omega))⟩
        rw [hself.1, hself.2]
        by_cases hcond : ∀ s : Fin m, s ≠ j → tensorPowerEquiv m v s = tensorPowerEquiv m v' s
        · rw [if_pos hcond, if_pos (hiff.mp hcond)]
        · rw [if_neg hcond, if_neg (mt hiff.mpr hcond)]
      · rw [if_neg hu, zero_mul]
        rw [if_neg]
        intro hall
        apply hu
        apply (tensorPowerEquiv (a := c × c) (N - m)).injective
        funext i
        have hi := hall ⟨i.1, by have := i.2; omega⟩ (fun heq => by
          have := congrArg Fin.val heq; dsimp only at this; omega)
        simp only [splitLastEquiv, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply, dif_pos i.2] at hi
        exact hi
    · simp [hx]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [hmat p p']
  rfl

private theorem tpSite_sym_eq {X : Type*} [Fintype X] [DecidableEq X] (N : ℕ)
    {ψ : X × QIT.TensorPower (c × c) N → ℂ}
    (hψ : ((1 : Matrix X X ℂ) ⊗ₖ symmetricProjectionMatrix (a := c × c) N) *ᵥ ψ = ψ)
    (t₀ t₁ : Fin N) (A : Matrix (c × c) (c × c) ℂ) :
    star ψ ⬝ᵥ (((1 : Matrix X X ℂ) ⊗ₖ tpSite N t₁ A) *ᵥ ψ) =
      star ψ ⬝ᵥ (((1 : Matrix X X ℂ) ⊗ₖ tpSite N t₀ A) *ᵥ ψ) := by
  let σ : Equiv.Perm (Fin N) := Equiv.swap t₀ t₁
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (permEquiv (a := c × c) N σ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [sym_perm_invariant N hψ σ x w]
  congr 1
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · rw [← Equiv.sum_comp (permEquiv (a := c × c) N σ)]
      refine Finset.sum_congr rfl fun w' _ => ?_
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
        tpSite_permEquiv, σ, Equiv.swap_inv, Equiv.swap_apply_right,
        sym_perm_invariant N hψ σ x w']
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun w' _ => ?_
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun w' _ => ?_
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem norm_gaussD_le_gaussNormSq [Nonempty c] (g : c × c → ℂ) :
    ‖gaussD g‖ ≤ gaussNormSq g := by
  obtain ⟨z, hz, hnorm⟩ := exists_unit_abs_reQuad_eq_norm (gaussD_posSemidef g).isHermitian
  rw [← hnorm, abs_of_nonneg (reQuad_nonneg (gaussD_posSemidef g) z)]
  have hunit : star (WithLp.ofLp z) ⬝ᵥ WithLp.ofLp z = 1 := by
    have h1 := reQuad_one z
    rw [hz, one_pow, reQuad_def, Matrix.one_mulVec] at h1
    have h2 : (star (WithLp.ofLp z) ⬝ᵥ WithLp.ofLp z).im = 0 := by
      simp only [dotProduct, Pi.star_apply, Complex.im_sum, star_eq_conj, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_im, Finset.sum_const_zero]
    exact Complex.ext h1 h2
  exact gaussDirVar_le_gaussNormSq hunit g

private theorem norm_supplyA_le [Nonempty c] (m : ℕ) (g : c × c → ℂ) :
    ‖supplyA (c := c) m g‖ ≤
      gaussNormSq g + ((Fintype.card c : ℝ) + (m : ℝ) / (Fintype.card c : ℝ)) := by
  unfold supplyA
  calc ‖gaussD g - ((Fintype.card c : ℝ) + (m : ℝ) / (Fintype.card c : ℝ)) • (1 : Matrix c c ℂ)‖
      ≤ ‖gaussD g‖ +
          ‖((Fintype.card c : ℝ) + (m : ℝ) / (Fintype.card c : ℝ)) • (1 : Matrix c c ℂ)‖ :=
        norm_sub_le _ _
    _ = ‖gaussD g‖ +
          ((Fintype.card c : ℝ) + (m : ℝ) / (Fintype.card c : ℝ)) * ‖(1 : Matrix c c ℂ)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ gaussNormSq g + ((Fintype.card c : ℝ) + (m : ℝ) / (Fintype.card c : ℝ)) * 1 := by
        gcongr
        · exact norm_gaussD_le_gaussNormSq g
        · exact norm_one_le_one
    _ = _ := by ring

end Helpers

end LAppReserveAAux

theorem nextRetainedState_posSemidef {X : Type*} [Fintype X] [DecidableEq X] (N : ℕ) (hN : 0 < N)
    (ψ : X × QIT.TensorPower (c × c) N → ℂ) : (nextRetainedState N hN ψ).PosSemidef := by
  cases N with
  | zero => omega
  | succ m =>
    have heq : nextRetainedState (m + 1) hN ψ =
        ∑ p : X × c × QIT.TensorPower (c × c) m,
          Matrix.vecMulVec (fun a => ψ (p.1, ((a, p.2.1), p.2.2)))
            (star fun a => ψ (p.1, ((a, p.2.1), p.2.2))) := by
      ext a b
      rw [LAppReserveAAux.nextRetainedState_succ_apply, Matrix.sum_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun rest _ => ?_
      rfl
    rw [heq]
    exact Matrix.posSemidef_sum Finset.univ fun p _ => Matrix.posSemidef_vecMulVec_self_star _

theorem trace_nextRetainedState {X : Type*} [Fintype X] [DecidableEq X] (N : ℕ) (hN : 0 < N)
    (ψ : X × QIT.TensorPower (c × c) N → ℂ) :
    (nextRetainedState N hN ψ).trace = ((∑ z, ‖ψ z‖ ^ 2 : ℝ) : ℂ) := by
  cases N with
  | zero => omega
  | succ m =>
    rw [Matrix.trace, Complex.ofReal_sum]
    simp only [Matrix.diag, LAppReserveAAux.nextRetainedState_succ_apply]
    have hpt : ∀ a x α rest,
        ψ (x, ((a, α), rest)) * star (ψ (x, ((a, α), rest))) =
          ((‖ψ (x, ((a, α), rest))‖ ^ 2 : ℝ) : ℂ) := fun a x α rest => by
      change ψ _ * conj (ψ _) = _
      rw [Complex.mul_conj', Complex.ofReal_pow]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    have hRHS : ∑ z : X × QIT.TensorPower (c × c) (m + 1), ((‖ψ z‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : X, ∑ a : c, ∑ α : c, ∑ rest : QIT.TensorPower (c × c) m,
          ((‖ψ (x, ((a, α), rest))‖ ^ 2 : ℝ) : ℂ) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [LAppReserveAAux.sum_tensorPower_succ, Fintype.sum_prod_type]
    rw [hRHS]

/-- Acting on the outside space `X` preserves symmetry on the `N` unused pairs (for selecting
an outcome `B_i` outside the unused pairs in each counter sector). -/
theorem symmetric_kronecker_one_mulVec {X X' : Type*} [Fintype X] [DecidableEq X] [Fintype X']
    [DecidableEq X'] (N : ℕ) (B : Matrix X' X ℂ) {ψ : X × QIT.TensorPower (c × c) N → ℂ}
    (hψ : ((1 : Matrix X X ℂ) ⊗ₖ symmetricProjectionMatrix (a := c × c) N) *ᵥ ψ = ψ) :
    ((1 : Matrix X' X' ℂ) ⊗ₖ symmetricProjectionMatrix (a := c × c) N) *ᵥ
        ((B ⊗ₖ (1 : Matrix (QIT.TensorPower (c × c) N) (QIT.TensorPower (c × c) N) ℂ)) *ᵥ ψ) =
      (B ⊗ₖ (1 : Matrix (QIT.TensorPower (c × c) N) (QIT.TensorPower (c × c) N) ℂ)) *ᵥ ψ := by
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  conv_rhs => rw [← hψ]
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- The reserve Gaussian slice `(1_{X × (N - m)} ⊗ ⟨q_m(h)| E_m†) ψ` obtained by measuring the
last `m` pairs of `ψ` with the Gaussian resolution `gaussQTensor m h`. -/
def reserveSlice {X : Type*} (N m : ℕ) (h : m ≤ N) (ψ : X × QIT.TensorPower (c × c) N → ℂ)
    (h_g : c × c → ℂ) : X × QIT.TensorPower (c × c) (N - m) → ℂ :=
  fun p => ∑ v : QIT.TensorPower (c × c) m,
    conj (gaussQTensor m h_g v) * ψ (p.1, (splitLastEquiv (c := c) N m h).symm (p.2, v))

/-- The unnormalized reserve density `‖reserveSlice N m h ψ h_g‖²` at reserve outcome `h_g`,
relative to `cgaussPi (c × c)`. -/
def reserveDensity1 {X : Type*} [Fintype X] (N m : ℕ) (h : m ≤ N)
    (ψ : X × QIT.TensorPower (c × c) N → ℂ) (h_g : c × c → ℂ) : ℝ :=
  ∑ p, ‖reserveSlice N m h ψ h_g p‖ ^ 2

omit [DecidableEq c] in
theorem reserveDensity1_nonneg {X : Type*} [Fintype X] (N m : ℕ) (h : m ≤ N)
    (ψ : X × QIT.TensorPower (c × c) N → ℂ) (h_g : c × c → ℂ) :
    0 ≤ reserveDensity1 N m h ψ h_g :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_reserveDensity1 {X : Type*} [Fintype X] (N m : ℕ) (h : m ≤ N)
    (ψ : X × QIT.TensorPower (c × c) N → ℂ) :
    Continuous (reserveDensity1 N m h ψ) := by
  unfold reserveDensity1 reserveSlice gaussQTensor
  refine continuous_finsetSum _ fun p _ => (continuous_finsetSum _ fun v _ => ?_).norm.pow 2
  refine (Complex.continuous_conj.comp ?_).mul continuous_const
  exact (continuous_finsetProd Finset.univ fun i _ =>
    continuous_apply (QIT.tensorPowerEquiv (a := c × c) m v i)).div_const _

namespace LAppReserveAAux

section ReserveDensity1Helpers

variable {c : Type} [Fintype c] [DecidableEq c]

private theorem gaussBra_reserveXi_eq {X : Type*} [Fintype X] [DecidableEq X] (N m : ℕ) (h : m ≤ N)
    (ψ : X × QIT.TensorPower (c × c) N → ℂ) (h_g : c × c → ℂ) :
    gaussBra m h_g *ᵥ reserveXi N m h ψ = reserveSlice N m h ψ h_g := by
  funext q
  rw [gaussBra_mulVec_apply, gaussAmp_eq_sum]
  have hxi : ∀ p : TensorPowerProfile (c × c) m,
      reserveXi N m h ψ (q, p) =
        ∑ v : QIT.TensorPower (c × c) m,
          conj (ICO.MHSymmetric.occupationEmbedding (a := c × c) m v p) *
            phiSplit N m h ψ (q, v) := by
    intro p
    unfold reserveXi
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single q]
    · refine Finset.sum_congr rfl fun v _ => ?_
      simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, star_eq_conj]
    · intro q' _ hq'
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hq'.symm]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  simp_rw [hxi, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold reserveSlice
  refine Finset.sum_congr rfl fun v _ => ?_
  have hqT : gaussQTensor m h_g v =
      ∑ p, ICO.MHSymmetric.occupationEmbedding (a := c × c) m v p * gaussQ m h_g p :=
    (congrFun (occupationEmbedding_mulVec_gaussQ m h_g) v).symm
  rw [hqT, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [map_mul, phiSplit]
  ring

private theorem reserveDensity1_eq_normSq_gaussBra {X : Type*} [Fintype X] [DecidableEq X]
    (N m : ℕ) (h : m ≤ N) (ψ : X × QIT.TensorPower (c × c) N → ℂ) (h_g : c × c → ℂ) :
    reserveDensity1 N m h ψ h_g = ∑ q, ‖(gaussBra m h_g *ᵥ reserveXi N m h ψ) q‖ ^ 2 := by
  rw [gaussBra_reserveXi_eq]
  rfl

private theorem reserveDensity1_le_poly {X : Type*} [Fintype X] [DecidableEq X]
    (N m : ℕ) (h : m ≤ N) (ψ : X × QIT.TensorPower (c × c) N → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h_g : c × c → ℂ,
      reserveDensity1 N m h ψ h_g ≤ C * (1 + gaussNormSq h_g) ^ (2 * m) := by
  let ξ := reserveXi N m h ψ
  refine ⟨∑ q, (∑ p, ‖ξ (q, p)‖) ^ 2,
    Finset.sum_nonneg fun _ _ => sq_nonneg _, fun h_g => ?_⟩
  rw [reserveDensity1_eq_normSq_gaussBra, Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [gaussBra_mulVec_apply, mul_comm 2 m, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_gaussAmp_le m (fun p => ξ (q, p)) h_g) 2

private theorem integrable_reserveDensity1_mul_supplyA_entry [Nonempty c] {X : Type*} [Fintype X]
    [DecidableEq X] (N m : ℕ) (h : m ≤ N) (ψ : X × QIT.TensorPower (c × c) N → ℂ) (a b : c) :
    Integrable (fun h_g => (reserveDensity1 N m h ψ h_g : ℂ) * supplyA m h_g a b)
      (cgaussPi (c × c)) := by
  obtain ⟨C, hC0, hC⟩ := reserveDensity1_le_poly N m h ψ
  let B : ℝ := 1 + (Fintype.card c : ℝ) + (m : ℝ) / (Fintype.card c : ℝ)
  have hcont : Continuous fun h_g => (reserveDensity1 N m h ψ h_g : ℂ) * supplyA m h_g a b := by
    have hD : Continuous fun h_g : c × c → ℂ => supplyA m h_g a b := by
      simp only [supplyA, Matrix.sub_apply, gaussD_apply, Matrix.smul_apply, Matrix.one_apply,
        Complex.real_smul]
      fun_prop
    have hr : Continuous (reserveDensity1 N m h ψ) := continuous_reserveDensity1 N m h ψ
    exact (Complex.continuous_ofReal.comp hr).mul hD
  refine integrable_cgaussPi_of_norm_le_poly (C := C * B) (m := 2 * m + 1)
    hcont.aestronglyMeasurable fun h_g => ?_
  have h1 : 0 ≤ 1 + gaussNormSq h_g := add_nonneg zero_le_one (gaussNormSq_nonneg h_g)
  have hAent : ‖supplyA m h_g a b‖ ≤ B * (1 + gaussNormSq h_g) := by
    have hA := norm_supplyA_le m h_g
    have he : ‖supplyA m h_g a b‖ ≤ ‖supplyA m h_g‖ := by
      let ea : EuclideanSpace ℂ c := EuclideanSpace.single a (1 : ℂ)
      let eb : EuclideanSpace ℂ c := EuclideanSpace.single b (1 : ℂ)
      have hval : supplyA m h_g a b =
          inner ℂ ea (Matrix.toEuclideanCLM (n := c) (𝕜 := ℂ) (supplyA m h_g) eb) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
        simp [ea, eb, dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hval]
      calc ‖inner ℂ ea (Matrix.toEuclideanCLM (n := c) (𝕜 := ℂ) (supplyA m h_g) eb)‖
          ≤ ‖ea‖ * ‖Matrix.toEuclideanCLM (n := c) (𝕜 := ℂ) (supplyA m h_g) eb‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖ea‖ * (‖Matrix.toEuclideanCLM (n := c) (𝕜 := ℂ) (supplyA m h_g)‖ * ‖eb‖) :=
            mul_le_mul_of_nonneg_left
              ((Matrix.toEuclideanCLM (n := c) (𝕜 := ℂ) (supplyA m h_g)).le_opNorm eb)
              (norm_nonneg _)
        _ = ‖supplyA m h_g‖ := by simp [ea, eb, Matrix.l2_opNorm_toEuclideanCLM]
    calc ‖supplyA m h_g a b‖ ≤ ‖supplyA m h_g‖ := he
      _ ≤ gaussNormSq h_g + ((Fintype.card c : ℝ) + (m : ℝ) / (Fintype.card c : ℝ)) := hA
      _ ≤ B * (1 + gaussNormSq h_g) := by
          dsimp [B]
          have hnn := gaussNormSq_nonneg h_g
          have hc0 : (0 : ℝ) ≤ (Fintype.card c : ℝ) + (m : ℝ) / (Fintype.card c : ℝ) := by positivity
          nlinarith
  rw [norm_mul, Complex.norm_of_nonneg (reserveDensity1_nonneg _ _ _ _ _)]
  calc reserveDensity1 N m h ψ h_g * ‖supplyA m h_g a b‖
      ≤ (C * (1 + gaussNormSq h_g) ^ (2 * m)) * (B * (1 + gaussNormSq h_g)) :=
        mul_le_mul (hC h_g) hAent (norm_nonneg _) (mul_nonneg hC0 (pow_nonneg h1 _))
    _ = C * B * (1 + ∑ x, ‖h_g x‖ ^ 2) ^ (2 * m + 1) := by
        rw [gaussNormSq, pow_succ]
        ring

private theorem integrable_reserveDensity1_mul_excess [Nonempty c] {X : Type*} [Fintype X]
    [DecidableEq X] (N m : ℕ) (h : m ≤ N) (ψ : X × QIT.TensorPower (c × c) N → ℂ) (u : ℝ) :
    Integrable
      (fun h_g => reserveDensity1 N m h ψ h_g * max (‖supplyA (c := c) m h_g‖ / Real.sqrt m - u) 0)
      (cgaussPi (c × c)) := by
  obtain ⟨C, hC0, hC⟩ := reserveDensity1_le_poly N m h ψ
  let B : ℝ := (1 + (Fintype.card c : ℝ) + (m : ℝ) / (Fintype.card c : ℝ)) / Real.sqrt m + |u|
  have hr : Continuous (reserveDensity1 N m h ψ) := continuous_reserveDensity1 N m h ψ
  have hcont : Continuous fun h_g =>
      reserveDensity1 N m h ψ h_g * max (‖supplyA (c := c) m h_g‖ / Real.sqrt m - u) 0 :=
    hr.mul (((continuous_norm_supplyA m).div_const _).sub continuous_const |>.max continuous_const)
  refine integrable_cgaussPi_of_norm_le_poly (C := C * B) (m := 2 * m + 1)
    hcont.aestronglyMeasurable fun h_g => ?_
  have h1 : 0 ≤ 1 + gaussNormSq h_g := add_nonneg zero_le_one (gaussNormSq_nonneg h_g)
  have hex : max (‖supplyA (c := c) m h_g‖ / Real.sqrt m - u) 0 ≤ B * (1 + gaussNormSq h_g) := by
    refine max_le ?_ (by positivity)
    have hA := norm_supplyA_le m h_g
    have hdiv : ‖supplyA (c := c) m h_g‖ / Real.sqrt m ≤
        ((1 + (Fintype.card c : ℝ) + (m : ℝ) / (Fintype.card c : ℝ)) / Real.sqrt m) *
          (1 + gaussNormSq h_g) := by
      have hnum : ‖supplyA (c := c) m h_g‖ ≤
          (1 + (Fintype.card c : ℝ) + (m : ℝ) / (Fintype.card c : ℝ)) * (1 + gaussNormSq h_g) := by
        have hnn := gaussNormSq_nonneg h_g
        have hc0 : (0 : ℝ) ≤ (Fintype.card c : ℝ) + (m : ℝ) / (Fintype.card c : ℝ) := by positivity
        nlinarith
      calc ‖supplyA (c := c) m h_g‖ / Real.sqrt m
          ≤ ((1 + (Fintype.card c : ℝ) + (m : ℝ) / (Fintype.card c : ℝ)) * (1 + gaussNormSq h_g)) /
              Real.sqrt m := div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
        _ = _ := by ring
    have hu_le : -u ≤ |u| * (1 + gaussNormSq h_g) := by
      calc -u ≤ |u| := neg_le_abs u
        _ = |u| * 1 := (mul_one _).symm
        _ ≤ |u| * (1 + gaussNormSq h_g) :=
            mul_le_mul_of_nonneg_left (by linarith [gaussNormSq_nonneg h_g]) (abs_nonneg u)
    dsimp [B]
    linarith
  rw [Real.norm_of_nonneg (mul_nonneg (reserveDensity1_nonneg _ _ _ _ _) (le_max_right _ _))]
  calc reserveDensity1 N m h ψ h_g * max (‖supplyA (c := c) m h_g‖ / Real.sqrt m - u) 0
      ≤ (C * (1 + gaussNormSq h_g) ^ (2 * m)) * (B * (1 + gaussNormSq h_g)) :=
        mul_le_mul (hC h_g) hex (le_max_right _ _) (mul_nonneg hC0 (pow_nonneg h1 _))
    _ = C * B * (1 + ∑ x, ‖h_g x‖ ^ 2) ^ (2 * m + 1) := by
        rw [gaussNormSq, pow_succ]
        ring

end ReserveDensity1Helpers

end LAppReserveAAux

/-- For a vector `ψ` symmetric on all `N` unused pairs (hence on the last `m` pairs), integrating
the reserve density over `h_g` recovers `‖ψ‖²` (unitality of the Gaussian resolution). -/
theorem integral_reserveDensity1 {X : Type*} [Fintype X] [DecidableEq X] (N m : ℕ) (h : m ≤ N)
    {ψ : X × QIT.TensorPower (c × c) N → ℂ}
    (hψ : ((1 : Matrix X X ℂ) ⊗ₖ symmetricProjectionMatrix (a := c × c) N) *ᵥ ψ = ψ) :
    ∫ h_g, reserveDensity1 N m h ψ h_g ∂cgaussPi (c × c) = ∑ z, ‖ψ z‖ ^ 2 := by
  simp_rw [LAppReserveAAux.reserveDensity1_eq_normSq_gaussBra]
  rw [integral_normSq_gaussBra, LAppReserveAAux.sum_normSq_reserveXi N m h hψ]

/-- **Single-sector reserve first-moment identity (`[H26](1)–(2)`)**: for `1 ≤ m ≤ N` and a vector
`ψ` symmetric on its `N` unused pairs, exchangeability of site `0` with the `m` reserved sites and
`LAppGenerator.gaussTs_supplyA_apply` give
`σ - (‖ψ‖² / n) I = m⁻¹ ∫ w(h) A_m(h) dμ(h)`, entrywise. -/
theorem reserve_first_moment_sector [Nonempty c] {X : Type*} [Fintype X] [DecidableEq X]
    {N m : ℕ} (hm : 1 ≤ m) (h : m ≤ N) {ψ : X × QIT.TensorPower (c × c) N → ℂ}
    (hψ : ((1 : Matrix X X ℂ) ⊗ₖ symmetricProjectionMatrix (a := c × c) N) *ᵥ ψ = ψ) (a b : c) :
    (nextRetainedState N (by omega) ψ -
        (((∑ z, ‖ψ z‖ ^ 2) / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ)) a b =
      (m : ℂ)⁻¹ *
        ∫ h_g, (reserveDensity1 N m h ψ h_g : ℂ) * supplyA m h_g a b ∂cgaussPi (c × c) := by
  let Z := X × QIT.TensorPower (c × c) (N - m)
  let ξ := LAppReserveAAux.reserveXi N m h ψ
  let E := ICO.MHSymmetric.occupationEmbedding (a := c × c) m
  let M : Matrix (c × c) (c × c) ℂ := Matrix.single b a (1 : ℂ) ⊗ₖ (1 : Matrix c c ℂ)
  have hint : GaussTIntegrable (Z := Z) m (fun h_g => supplyA m h_g a b • (1 : Matrix Z Z ℂ)) :=
    gaussTIntegrable_smul_const (LAppReserveAAux.gaussTsIntegrable_supplyA m a b) 1
  have hcast : ∀ h_g, (reserveDensity1 N m h ψ h_g : ℂ) * supplyA m h_g a b =
      star (gaussBra m h_g *ᵥ ξ) ⬝ᵥ
        ((supplyA m h_g a b • (1 : Matrix Z Z ℂ)) *ᵥ (gaussBra m h_g *ᵥ ξ)) := fun h_g => by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]
    congr 1
    rw [LAppReserveAAux.reserveDensity1_eq_normSq_gaussBra, Complex.ofReal_sum]
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hcm := Complex.conj_mul' ((gaussBra m h_g *ᵥ ξ) q)
    exact hcm.symm
  have hgauss : ∫ h_g, (reserveDensity1 N m h ψ h_g : ℂ) * supplyA m h_g a b ∂cgaussPi (c × c) =
      star ξ ⬝ᵥ (((1 : Matrix Z Z ℂ) ⊗ₖ gaussTs m (fun h_g => supplyA m h_g a b)) *ᵥ ξ) := by
    simp_rw [hcast]
    rw [← gaussT_inner hint ξ ξ, gaussT_smul_const]
  rw [hgauss, gaussTs_supplyA_apply m a b]
  have hsub : (1 : Matrix Z Z ℂ) ⊗ₖ (symOneBody m M -
        ((m : ℂ) / (Fintype.card c : ℂ) * (if a = b then 1 else 0)) • 1) =
      (1 : Matrix Z Z ℂ) ⊗ₖ symOneBody m M -
        ((m : ℂ) / (Fintype.card c : ℂ) * (if a = b then 1 else 0)) • 1 := by
    ext ⟨z1, p1⟩ ⟨z2, p2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases hz : z1 = z2
    · subst hz; simp
    · simp [hz]
  rw [hsub, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]
  have hterm1 : star ξ ⬝ᵥ (((1 : Matrix Z Z ℂ) ⊗ₖ symOneBody m M) *ᵥ ξ) =
      (m : ℂ) * nextRetainedState N (by omega) ψ a b := by
    have hE : ((1 : Matrix Z Z ℂ) ⊗ₖ E)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ tpOneBody m M) *
          ((1 : Matrix Z Z ℂ) ⊗ₖ E) = (1 : Matrix Z Z ℂ) ⊗ₖ symOneBody m M := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
      rfl
    rw [← hE, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec, LAppReserveAAux.reserveXi_embed N m h hψ]
    have hsum : (1 : Matrix Z Z ℂ) ⊗ₖ tpOneBody m M =
        ∑ j : Fin m, (1 : Matrix Z Z ℂ) ⊗ₖ tpSite m j M := by
      ext ⟨z1, w1⟩ ⟨z2, w2⟩
      simp only [tpOneBody, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [hsum, Matrix.sum_mulVec, dotProduct_sum]
    have hterm : ∀ j : Fin m,
        star (LAppReserveAAux.phiSplit N m h ψ) ⬝ᵥ
            (((1 : Matrix Z Z ℂ) ⊗ₖ tpSite m j M) *ᵥ LAppReserveAAux.phiSplit N m h ψ) =
          nextRetainedState N (by omega) ψ a b := fun j => by
      rw [LAppReserveAAux.tpSite_last_phiSplit N m h ψ M j,
        LAppReserveAAux.tpSite_sym_eq N hψ ⟨0, by omega⟩ ⟨(N - m) + j.1, by have := j.2; omega⟩ M]
      rfl
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hterm2 : star ξ ⬝ᵥ ξ = ((∑ z, ‖ψ z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← LAppReserveAAux.sum_normSq_reserveXi N m h hψ, Complex.ofReal_sum]
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    change conj _ * _ = _
    rw [Complex.conj_mul']
  rw [hterm1, hterm2]
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_natCast]
  field_simp [hm0]

end ReserveSector

/-! ### Multi-sector reserve bias `eq:reserve` (`[H26](2)–(3)`) -/

section ReserveBias

variable {c : Type} [Fintype c] [DecidableEq c]

/-- The unnormalized state `σ_i` of the next retained half on an outcome `B_i`, summed over the
counter sectors `k < m` (`app:reserve`). -/
def reserveState {m : ℕ} {X : Fin m → Type*} [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)]
    (ψ : (k : Fin m) → X k × QIT.TensorPower (c × c) (2 * m - k) → ℂ) : Matrix c c ℂ :=
  ∑ k : Fin m, nextRetainedState (2 * m - k) (by have := k.2; omega) (ψ k)

/-- The total unnormalized mass `p_i = Tr σ_i = ∑_{k < m} ‖ψ_k‖²` across counter sectors `k < m`. -/
def reserveMass {m : ℕ} {X : Fin m → Type*} [∀ k, Fintype (X k)]
    (ψ : (k : Fin m) → X k × QIT.TensorPower (c × c) (2 * m - k) → ℂ) : ℝ :=
  ∑ k : Fin m, ∑ z, ‖ψ k z‖ ^ 2

/-- The summed unnormalized reserve density `w_i(h)` across counter sectors `k < m`. -/
def reserveDensity {m : ℕ} {X : Fin m → Type*} [∀ k, Fintype (X k)]
    (ψ : (k : Fin m) → X k × QIT.TensorPower (c × c) (2 * m - k) → ℂ) (h_g : c × c → ℂ) : ℝ :=
  ∑ k : Fin m, reserveDensity1 (2 * m - k) m (by have := k.2; omega) (ψ k) h_g

omit [DecidableEq c] in
theorem reserveMass_nonneg {m : ℕ} {X : Fin m → Type*} [∀ k, Fintype (X k)]
    (ψ : (k : Fin m) → X k × QIT.TensorPower (c × c) (2 * m - k) → ℂ) :
    0 ≤ reserveMass ψ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq c] in
theorem reserveDensity_nonneg {m : ℕ} {X : Fin m → Type*} [∀ k, Fintype (X k)]
    (ψ : (k : Fin m) → X k × QIT.TensorPower (c × c) (2 * m - k) → ℂ) (h_g : c × c → ℂ) :
    0 ≤ reserveDensity ψ h_g :=
  Finset.sum_nonneg fun _ _ => reserveDensity1_nonneg _ _ _ _ _

namespace LAppReserveAAux

section ReserveDensityHelpers

variable {c : Type} [Fintype c] [DecidableEq c]

private theorem integrable_reserveDensity_mul_supplyA_entry [Nonempty c] {m : ℕ}
    {X : Fin m → Type*} [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)]
    (ψ : (k : Fin m) → X k × QIT.TensorPower (c × c) (2 * m - k) → ℂ) (a b : c) :
    Integrable (fun h_g => (reserveDensity ψ h_g : ℂ) * supplyA m h_g a b)
      (cgaussPi (c × c)) := by
  have heq : (fun h_g => (reserveDensity ψ h_g : ℂ) * supplyA m h_g a b) =
      fun h_g => ∑ k : Fin m, (reserveDensity1 (2 * m - k) m (by have := k.2; omega) (ψ k) h_g : ℂ) *
        supplyA m h_g a b := by
    funext h_g
    simp only [reserveDensity, Complex.ofReal_sum, Finset.sum_mul]
  rw [heq]
  exact integrable_finsetSum _ fun k _ =>
    integrable_reserveDensity1_mul_supplyA_entry (2 * m - k) m (by have := k.2; omega) (ψ k) a b

end ReserveDensityHelpers

end LAppReserveAAux

/-- Polynomial growth of `reserveDensity` and `supplyA` makes `reserveDensity ψ * (‖A_m‖/√m - u)_+`
integrable under `cgaussPi`, supplying the `hw_int` hypothesis of `reserve_bias` when
`w_dom = reserveDensity ψ_past`. -/
theorem integrable_reserveDensity_mul_excess [Nonempty c] {m : ℕ} {X : Fin m → Type*}
    [∀ k, Fintype (X k)]
    (ψ : (k : Fin m) → X k × QIT.TensorPower (c × c) (2 * m - k) → ℂ) (u : ℝ) :
    Integrable
      (fun h_g => reserveDensity ψ h_g * max (‖supplyA (c := c) m h_g‖ / Real.sqrt m - u) 0)
      (cgaussPi (c × c)) := by
  classical
  have heq : (fun h_g => reserveDensity ψ h_g *
        max (‖supplyA (c := c) m h_g‖ / Real.sqrt m - u) 0) =
      fun h_g => ∑ k : Fin m, reserveDensity1 (2 * m - k) m (by have := k.2; omega) (ψ k) h_g *
        max (‖supplyA (c := c) m h_g‖ / Real.sqrt m - u) 0 := by
    funext h_g
    simp only [reserveDensity, Finset.sum_mul]
  rw [heq]
  exact integrable_finsetSum _ fun k _ =>
    LAppReserveAAux.integrable_reserveDensity1_mul_excess (2 * m - k) m (by have := k.2; omega) (ψ k) u

theorem reserveState_posSemidef {m : ℕ} {X : Fin m → Type*} [∀ k, Fintype (X k)]
    [∀ k, DecidableEq (X k)] (ψ : (k : Fin m) → X k × QIT.TensorPower (c × c) (2 * m - k) → ℂ) :
    (reserveState ψ).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun k _ => nextRetainedState_posSemidef _ _ (ψ k)

theorem trace_reserveState {m : ℕ} {X : Fin m → Type*} [∀ k, Fintype (X k)]
    [∀ k, DecidableEq (X k)] (ψ : (k : Fin m) → X k × QIT.TensorPower (c × c) (2 * m - k) → ℂ) :
    (reserveState ψ).trace = (reserveMass ψ : ℂ) := by
  simp only [reserveState, reserveMass, Matrix.trace_sum, trace_nextRetainedState, Complex.ofReal_sum]

/-- **Multi-sector reserve first-moment identity (`[H26](2)`)**:
`σ_i - p_i I / n = m⁻¹ ∫ w_i(h) A_m(h) dμ(h)`, entrywise, summed over counter sectors `k < m`. -/
theorem reserveState_sub_smul_eq [Nonempty c] {m : ℕ} (hm : 1 ≤ m) {X : Fin m → Type*}
    [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)]
    (ψ : (k : Fin m) → X k × QIT.TensorPower (c × c) (2 * m - k) → ℂ)
    (hψ : ∀ k : Fin m,
      ((1 : Matrix (X k) (X k) ℂ) ⊗ₖ symmetricProjectionMatrix (a := c × c) (2 * m - k)) *ᵥ ψ k =
        ψ k)
    (a b : c) :
    (reserveState ψ -
        (((reserveMass ψ / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ))) a b =
      (m : ℂ)⁻¹ *
        ∫ h_g, (reserveDensity ψ h_g : ℂ) * supplyA m h_g a b ∂cgaussPi (c × c) := by
  have heq : (fun h_g => (reserveDensity ψ h_g : ℂ) * supplyA m h_g a b) =
      fun h_g => ∑ k : Fin m,
        (reserveDensity1 (2 * m - k) m (by have := k.2; omega) (ψ k) h_g : ℂ) *
          supplyA m h_g a b := by
    funext h_g
    simp only [reserveDensity, Complex.ofReal_sum, Finset.sum_mul]
  rw [heq, integral_finsetSum _ fun k _ =>
    LAppReserveAAux.integrable_reserveDensity1_mul_supplyA_entry
      (2 * m - k.1) m (by have := k.2; omega) (ψ k) a b, Finset.mul_sum]
  have hsec : ∑ k : Fin m, (m : ℂ)⁻¹ *
        ∫ h_g, (reserveDensity1 (2 * m - k.1) m (by have := k.2; omega) (ψ k) h_g : ℂ) *
          supplyA m h_g a b ∂cgaussPi (c × c) =
      ∑ k : Fin m, (nextRetainedState (2 * m - k.1) (by have := k.2; omega) (ψ k) -
        (((∑ z, ‖ψ k z‖ ^ 2) / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ)) a b :=
    Finset.sum_congr rfl fun k _ => (reserve_first_moment_sector hm (by have := k.2; omega) (hψ k) a b).symm
  rw [hsec]
  simp only [reserveState, reserveMass, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Finset.sum_div, Complex.ofReal_sum, Finset.sum_mul,
    Finset.sum_sub_distrib]

/-- **`eq:reserve`, unnormalized operator-norm bound (`[H26](3)`)**: splitting `‖A_m‖ / √m` at `u`
against any integrable dominating reserve density `w_dom ≥ reserveDensity ψ` (in particular
`w_dom = w_past`, the full past-state reserve density independent of `B_i`). -/
theorem reserve_bias_unnorm [Nonempty c] {m : ℕ} (hm : 1 ≤ m) {X : Fin m → Type*}
    [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)]
    (ψ : (k : Fin m) → X k × QIT.TensorPower (c × c) (2 * m - k) → ℂ)
    (hψ : ∀ k : Fin m,
      ((1 : Matrix (X k) (X k) ℂ) ⊗ₖ symmetricProjectionMatrix (a := c × c) (2 * m - k)) *ᵥ ψ k =
        ψ k)
    (u : ℝ) {w_dom : (c × c → ℂ) → ℝ} (hw : ∀ h_g, reserveDensity ψ h_g ≤ w_dom h_g)
    (hw_int : Integrable
      (fun h_g => w_dom h_g * max (‖supplyA (c := c) m h_g‖ / Real.sqrt m - u) 0)
      (cgaussPi (c × c))) :
    ‖reserveState ψ -
        (((reserveMass ψ / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ))‖ ≤
      (u * reserveMass ψ +
        ∫ h_g, w_dom h_g * max (‖supplyA (c := c) m h_g‖ / Real.sqrt m - u) 0
          ∂cgaussPi (c × c)) / Real.sqrt m := by
  let E := reserveState ψ -
    (((reserveMass ψ / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ))
  have hEh : E.IsHermitian := by
    refine (reserveState_posSemidef ψ).isHermitian.sub ?_
    show ((((reserveMass ψ / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ)))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  obtain ⟨z, hz, hnorm⟩ := exists_unit_abs_reQuad_eq_norm hEh
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hsqpos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmpos
  have hint_w : Integrable (reserveDensity ψ) (cgaussPi (c × c)) := by
    unfold reserveDensity
    refine integrable_finsetSum _ fun k _ => ?_
    have hfun : reserveDensity1 (2 * m - k.1) m (by have := k.2; omega) (ψ k) =
        fun h_g => ∑ q, ‖(gaussBra m h_g *ᵥ LAppReserveAAux.reserveXi (2 * m - k.1) m (by have := k.2; omega) (ψ k)) q‖ ^ 2 :=
      funext fun h_g => LAppReserveAAux.reserveDensity1_eq_normSq_gaussBra _ m _ (ψ k) h_g
    rw [hfun]
    exact integrable_normSq_gaussBra m _
  have hint_w_val : ∫ h_g, reserveDensity ψ h_g ∂cgaussPi (c × c) = reserveMass ψ := by
    unfold reserveDensity reserveMass
    rw [integral_finsetSum _ fun k _ => by
      have hfun : reserveDensity1 (2 * m - k.1) m (by have := k.2; omega) (ψ k) =
          fun h_g => ∑ q, ‖(gaussBra m h_g *ᵥ LAppReserveAAux.reserveXi (2 * m - k.1) m (by have := k.2; omega) (ψ k)) q‖ ^ 2 :=
        funext fun h_g => LAppReserveAAux.reserveDensity1_eq_normSq_gaussBra _ m _ (ψ k) h_g
      rw [hfun]
      exact integrable_normSq_gaussBra m _]
    exact Finset.sum_congr rfl fun k _ => integral_reserveDensity1 _ m _ (hψ k)
  have hint_E : Integrable (fun h_g =>
      (reserveDensity ψ h_g : ℂ) * (star (WithLp.ofLp z) ⬝ᵥ (supplyA m h_g *ᵥ WithLp.ofLp z)))
      (cgaussPi (c × c)) := by
    have heq : (fun h_g => (reserveDensity ψ h_g : ℂ) *
          (star (WithLp.ofLp z) ⬝ᵥ (supplyA m h_g *ᵥ WithLp.ofLp z))) =
        fun h_g => ∑ a, ∑ b, (star (WithLp.ofLp z) a * WithLp.ofLp z b) *
          ((reserveDensity ψ h_g : ℂ) * supplyA m h_g a b) := by
      funext h_g
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [heq]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (LAppReserveAAux.integrable_reserveDensity_mul_supplyA_entry ψ a b).const_mul _
  have hreQuad : reQuad E z =
      (m : ℝ)⁻¹ * ∫ h_g, reserveDensity ψ h_g * reQuad (supplyA m h_g) z ∂cgaussPi (c × c) := by
    have h1 : star (WithLp.ofLp z) ⬝ᵥ (E *ᵥ WithLp.ofLp z) =
        (m : ℂ)⁻¹ * ∫ h_g, (reserveDensity ψ h_g : ℂ) *
          (star (WithLp.ofLp z) ⬝ᵥ (supplyA m h_g *ᵥ WithLp.ofLp z)) ∂cgaussPi (c × c) := by
      have heq : (fun h_g => (reserveDensity ψ h_g : ℂ) *
            (star (WithLp.ofLp z) ⬝ᵥ (supplyA m h_g *ᵥ WithLp.ofLp z))) =
          fun h_g => ∑ a, ∑ b, (star (WithLp.ofLp z) a * WithLp.ofLp z b) *
            ((reserveDensity ψ h_g : ℂ) * supplyA m h_g a b) := by
        funext h_g
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [heq, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
        (LAppReserveAAux.integrable_reserveDensity_mul_supplyA_entry ψ a b).const_mul _]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ =>
        (LAppReserveAAux.integrable_reserveDensity_mul_supplyA_entry ψ a b).const_mul _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_const_mul, show E a b = (m : ℂ)⁻¹ * ∫ h_g, (reserveDensity ψ h_g : ℂ) *
        supplyA m h_g a b ∂cgaussPi (c × c) from reserveState_sub_smul_eq hm ψ hψ a b]
      ring
    rw [reQuad_def, h1, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    congr 1
    rw [← LAppReserveAAux.integral_complex_re hint_E]
    refine integral_congr_ae (ae_of_all _ fun h_g => ?_)
    dsimp only
    rw [Complex.re_ofReal_mul]
    rfl
  have hint_q : Integrable (fun h_g => reserveDensity ψ h_g * reQuad (supplyA m h_g) z)
      (cgaussPi (c × c)) :=
    (LAppReserveAAux.integrable_complex_re hint_E).congr (ae_of_all _ fun h_g => by
      dsimp only
      rw [Complex.re_ofReal_mul]; rfl)
  have hint_ex : Integrable (fun h_g => reserveDensity ψ h_g *
      max (‖supplyA (c := c) m h_g‖ / Real.sqrt m - u) 0) (cgaussPi (c × c)) :=
    integrable_reserveDensity_mul_excess ψ u
  have hpt : ∀ h_g, reserveDensity ψ h_g * |reQuad (supplyA m h_g) z| ≤
      Real.sqrt m * (u * reserveDensity ψ h_g +
        w_dom h_g * max (‖supplyA (c := c) m h_g‖ / Real.sqrt m - u) 0) := fun h_g => by
    have hq : |reQuad (supplyA m h_g) z| ≤ ‖supplyA m h_g‖ := by
      have h1 := abs_reQuad_le (supplyA m h_g) z
      rwa [hz, one_pow, mul_one] at h1
    have hsplit : ‖supplyA m h_g‖ ≤
        Real.sqrt m * (u + max (‖supplyA m h_g‖ / Real.sqrt m - u) 0) := by
      have h1 : ‖supplyA m h_g‖ / Real.sqrt m ≤ u + max (‖supplyA m h_g‖ / Real.sqrt m - u) 0 := by
        linarith [le_max_left (‖supplyA m h_g‖ / Real.sqrt m - u) 0]
      have h2 := mul_le_mul_of_nonneg_left h1 hsqpos.le
      rwa [mul_div_cancel₀ _ hsqpos.ne'] at h2
    calc reserveDensity ψ h_g * |reQuad (supplyA m h_g) z|
        ≤ reserveDensity ψ h_g *
            (Real.sqrt m * (u + max (‖supplyA m h_g‖ / Real.sqrt m - u) 0)) :=
          mul_le_mul_of_nonneg_left (hq.trans hsplit) (reserveDensity_nonneg ψ h_g)
      _ = Real.sqrt m * (u * reserveDensity ψ h_g +
            reserveDensity ψ h_g * max (‖supplyA m h_g‖ / Real.sqrt m - u) 0) := by ring
      _ ≤ Real.sqrt m * (u * reserveDensity ψ h_g +
            w_dom h_g * max (‖supplyA m h_g‖ / Real.sqrt m - u) 0) := by
          gcongr
          exact hw h_g
  have hRHS_int : Integrable (fun h_g => Real.sqrt m * (u * reserveDensity ψ h_g +
      w_dom h_g * max (‖supplyA (c := c) m h_g‖ / Real.sqrt m - u) 0)) (cgaussPi (c × c)) :=
    ((hint_w.const_mul u).add hw_int).const_mul (Real.sqrt m)
  rw [← hnorm, hreQuad, abs_mul, abs_of_nonneg (inv_nonneg.mpr hmpos.le)]
  have hint_abs : Integrable (fun h_g => reserveDensity ψ h_g * |reQuad (supplyA m h_g) z|)
      (cgaussPi (c × c)) :=
    hint_q.norm.congr (ae_of_all _ fun h_g => by
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (reserveDensity_nonneg ψ h_g)])
  calc (m : ℝ)⁻¹ * |∫ h_g, reserveDensity ψ h_g * reQuad (supplyA m h_g) z ∂cgaussPi (c × c)|
      ≤ (m : ℝ)⁻¹ * ∫ h_g, |reserveDensity ψ h_g * reQuad (supplyA m h_g) z| ∂cgaussPi (c × c) :=
        mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (inv_nonneg.mpr hmpos.le)
    _ = (m : ℝ)⁻¹ * ∫ h_g, reserveDensity ψ h_g * |reQuad (supplyA m h_g) z| ∂cgaussPi (c × c) := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun h_g => ?_)
        dsimp only
        rw [abs_mul, abs_of_nonneg (reserveDensity_nonneg ψ h_g)]
    _ ≤ (m : ℝ)⁻¹ * ∫ h_g, Real.sqrt m * (u * reserveDensity ψ h_g +
          w_dom h_g * max (‖supplyA (c := c) m h_g‖ / Real.sqrt m - u) 0) ∂cgaussPi (c × c) :=
        mul_le_mul_of_nonneg_left (integral_mono hint_abs hRHS_int hpt) (inv_nonneg.mpr hmpos.le)
    _ = (m : ℝ)⁻¹ * (Real.sqrt m * (u * reserveMass ψ +
          ∫ h_g, w_dom h_g * max (‖supplyA (c := c) m h_g‖ / Real.sqrt m - u) 0
            ∂cgaussPi (c × c))) := by
        rw [integral_const_mul, integral_add (hint_w.const_mul u) hw_int, integral_const_mul,
          hint_w_val]
    _ = _ := by
        have hcoeff : (m : ℝ)⁻¹ * Real.sqrt m = (Real.sqrt m)⁻¹ := by
          have hm_eq : (m : ℝ) = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt hmpos.le).symm
          calc (m : ℝ)⁻¹ * Real.sqrt m
              = (Real.sqrt m * Real.sqrt m)⁻¹ * Real.sqrt m := by rw [← hm_eq]
            _ = (Real.sqrt m)⁻¹ * ((Real.sqrt m)⁻¹ * Real.sqrt m) := by rw [mul_inv, mul_assoc]
            _ = (Real.sqrt m)⁻¹ := by rw [inv_mul_cancel₀ hsqpos.ne', mul_one]
        rw [← mul_assoc, hcoeff, inv_mul_eq_div]

/-- **`eq:reserve`, normalized bias bound (plan: `reserve_bias`, `[H26](3)`)**: dividing
`reserve_bias_unnorm` by any nonnegative past mass `Z` (`0 / 0 = 0` handles `Z = 0`):
`‖σ_i - (p_i / n) I‖ ≤ (u p_i + r_i) / √m`. -/
theorem reserve_bias [Nonempty c] {m : ℕ} (hm : 1 ≤ m) {X : Fin m → Type*}
    [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)]
    (ψ : (k : Fin m) → X k × QIT.TensorPower (c × c) (2 * m - k) → ℂ)
    (hψ : ∀ k : Fin m,
      ((1 : Matrix (X k) (X k) ℂ) ⊗ₖ symmetricProjectionMatrix (a := c × c) (2 * m - k)) *ᵥ ψ k =
        ψ k)
    (u : ℝ) {w_dom : (c × c → ℂ) → ℝ} (hw : ∀ h_g, reserveDensity ψ h_g ≤ w_dom h_g)
    (hw_int : Integrable
      (fun h_g => w_dom h_g * max (‖supplyA (c := c) m h_g‖ / Real.sqrt m - u) 0)
      (cgaussPi (c × c)))
    {Z : ℝ} (hZ : 0 ≤ Z) :
    ‖(Z⁻¹ : ℂ) • reserveState ψ -
        ((((reserveMass ψ / Z) / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ))‖ ≤
      (u * (reserveMass ψ / Z) +
        (∫ h_g, w_dom h_g * max (‖supplyA (c := c) m h_g‖ / Real.sqrt m - u) 0
          ∂cgaussPi (c × c)) / Z) / Real.sqrt m := by
  rcases hZ.eq_or_lt with rfl | hZpos
  · simp
  · have hscale : (Z⁻¹ : ℂ) • reserveState ψ -
        ((((reserveMass ψ / Z) / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ)) =
        (Z⁻¹ : ℝ) • (reserveState ψ -
          (((reserveMass ψ / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ))) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_div]
      ring
    rw [hscale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZpos.le)]
    have hle := reserve_bias_unnorm hm ψ hψ u hw hw_int
    calc Z⁻¹ * ‖reserveState ψ -
            (((reserveMass ψ / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ))‖
        ≤ Z⁻¹ * ((u * reserveMass ψ +
            ∫ h_g, w_dom h_g * max (‖supplyA (c := c) m h_g‖ / Real.sqrt m - u) 0
              ∂cgaussPi (c × c)) / Real.sqrt m) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hZpos.le)
      _ = _ := by ring

/-- **Signed drift conversion at an `A` slot (`app:reserve`)**: given a contraction `M` (`‖M‖ ≤ 1`)
and the two sign states `σ₀, σ₁` obeying `eq:reserve`, converting operator norm to trace norm costs
a factor `n = card c`:
`|Tr(M (σ₀ - p₀ I/n)) - Tr(M (σ₁ - p₁ I/n))| ≤ n (u (p₀ + p₁) + (r₀ + r₁)) / √m`. -/
theorem reserve_signed_drift_le {m : ℕ} {M σ₀ σ₁ : Matrix c c ℂ} (hM : ‖M‖ ≤ 1)
    {p₀ p₁ r₀ r₁ u : ℝ}
    (h0 : ‖σ₀ - (((p₀ / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ))‖ ≤
      (u * p₀ + r₀) / Real.sqrt m)
    (h1 : ‖σ₁ - (((p₁ / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ))‖ ≤
      (u * p₁ + r₁) / Real.sqrt m) :
    ‖(M * (σ₀ - (((p₀ / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ)))).trace -
      (M * (σ₁ - (((p₁ / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ)))).trace‖ ≤
      (Fintype.card c : ℝ) * (u * (p₀ + p₁) + (r₀ + r₁)) / Real.sqrt m := by
  have hb : ∀ σ : Matrix c c ℂ, ∀ p r : ℝ,
      ‖σ - (((p / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ))‖ ≤
        (u * p + r) / Real.sqrt m →
      ‖(M * (σ - (((p / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ)))).trace‖ ≤
        (Fintype.card c : ℝ) * ((u * p + r) / Real.sqrt m) := fun σ p r h => by
    calc ‖(M * (σ - (((p / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ)))).trace‖
        ≤ (Fintype.card c : ℝ) * ‖M‖ *
            ‖σ - (((p / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ))‖ :=
          norm_trace_mul_le M _
      _ ≤ (Fintype.card c : ℝ) * 1 *
            ‖σ - (((p / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ))‖ := by
          gcongr
      _ = (Fintype.card c : ℝ) *
            ‖σ - (((p / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ))‖ := by ring
      _ ≤ (Fintype.card c : ℝ) * ((u * p + r) / Real.sqrt m) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  calc ‖(M * (σ₀ - (((p₀ / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ)))).trace -
          (M * (σ₁ - (((p₁ / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ)))).trace‖
      ≤ ‖(M * (σ₀ - (((p₀ / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ)))).trace‖ +
          ‖(M * (σ₁ - (((p₁ / (Fintype.card c : ℝ) : ℝ) : ℂ) • (1 : Matrix c c ℂ)))).trace‖ :=
        norm_sub_le _ _
    _ ≤ (Fintype.card c : ℝ) * ((u * p₀ + r₀) / Real.sqrt m) +
          (Fintype.card c : ℝ) * ((u * p₁ + r₁) / Real.sqrt m) :=
        add_le_add (hb σ₀ p₀ r₀ h0) (hb σ₁ p₁ r₁ h1)
    _ = (Fintype.card c : ℝ) * (u * (p₀ + p₁) + (r₀ + r₁)) / Real.sqrt m := by ring

end ReserveBias

/-! ### Averaging over `g` restores `supplyMeasure m` and bounds `E r_i` (`[H26](3)`) -/

section ReserveExpect

variable {c : Type} [Fintype c] [DecidableEq c]

/-- The density `‖ρ_l^{1/2} q_l(g)‖²` of `supplyMeasure l` relative to `cgaussPi (c × c)`. -/
def supplyDensity [Nonempty c] (l : ℕ) (g : c × c → ℂ) : ℝ :=
  ∑ p, ‖(supplySqrt (c := c) l *ᵥ gaussQ l g) p‖ ^ 2

theorem supplyDensity_nonneg [Nonempty c] (l : ℕ) (g : c × c → ℂ) :
    0 ≤ supplyDensity (c := c) l g :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_supplyDensity [Nonempty c] (l : ℕ) :
    Continuous (supplyDensity (c := c) l) := by
  unfold supplyDensity
  refine continuous_finsetSum _ fun p _ => ?_
  have heq : (fun g => ‖(supplySqrt (c := c) l *ᵥ gaussQ l g) p‖ ^ 2) =
      fun g => ‖∑ q, supplySqrt (c := c) l p q * gaussQ l g q‖ ^ 2 := rfl
  rw [heq]
  exact (continuous_finsetSum _ fun q _ => continuous_const.mul (continuous_gaussQ l q)).norm.pow 2

/-- The unnormalized `2m`-pair supply vector `E_{2m} (ρ_{2m}^{1/2} q_{2m}(g))`, viewed with
trivial outside space `Unit`. -/
def supplyVec2m [Nonempty c] (m : ℕ) (g : c × c → ℂ) :
    Unit × QIT.TensorPower (c × c) (2 * m) → ℂ :=
  fun p =>
    (ICO.MHSymmetric.occupationEmbedding (a := c × c) (2 * m) *ᵥ
      (supplySqrt (c := c) (2 * m) *ᵥ gaussQ (2 * m) g)) p.2

/-- The reserve density of the untouched `2m`-pair supply vector at fixed `g` and reserve outcome
`h_g`. Summing the reserve densities of any complete isometric measurement on the first `m` pairs
gives at most (in fact equal to) `reserveDensitySupply m g h_g`. -/
def reserveDensitySupply [Nonempty c] (m : ℕ) (g h_g : c × c → ℂ) : ℝ :=
  reserveDensity1 (2 * m) m (by omega) (supplyVec2m (c := c) m g) h_g

theorem reserveDensitySupply_nonneg [Nonempty c] (m : ℕ) (g h_g : c × c → ℂ) :
    0 ≤ reserveDensitySupply (c := c) m g h_g :=
  reserveDensity1_nonneg _ _ _ _ _

theorem continuous_reserveDensitySupply [Nonempty c] (m : ℕ) :
    Continuous fun p : (c × c → ℂ) × (c × c → ℂ) => reserveDensitySupply (c := c) m p.1 p.2 := by
  unfold reserveDensitySupply reserveDensity1 reserveSlice gaussQTensor
  refine continuous_finsetSum _ fun q _ => (continuous_finsetSum _ fun v _ => ?_).norm.pow 2
  refine Continuous.mul ?_ ?_
  · refine Complex.continuous_conj.comp ?_
    exact (continuous_finsetProd Finset.univ fun i _ =>
      (continuous_apply (QIT.tensorPowerEquiv (a := c × c) m v i)).comp continuous_snd).div_const _
  · simp only [supplyVec2m, Matrix.mulVec, dotProduct]
    refine continuous_finsetSum _ fun r _ => continuous_const.mul ?_
    refine continuous_finsetSum _ fun s _ => continuous_const.mul ?_
    exact (continuous_gaussQ (2 * m) s).comp continuous_fst

namespace LAppReserveAAux

section SupplyHelpers

variable {c : Type} [Fintype c] [DecidableEq c]

private theorem supplyVec2m_eq_integral [Nonempty c] (m : ℕ)
    (w w' : QIT.TensorPower (c × c) (2 * m)) :
    ∫ g, supplyVec2m (c := c) m g ((), w) * conj (supplyVec2m (c := c) m g ((), w'))
        ∂cgaussPi (c × c) =
      ∫ U, tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m) w *
          conj (tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m) w')
        ∂QIT.unitaryHaarMeasure (a := c) := by
  let E := ICO.MHSymmetric.occupationEmbedding (a := c × c) (2 * m)
  have hint_g : ∀ p p' : TensorPowerProfile (c × c) (2 * m),
      Integrable (fun g => (supplySqrt (c := c) (2 * m) *ᵥ gaussQ (2 * m) g) p *
        conj ((supplySqrt (c := c) (2 * m) *ᵥ gaussQ (2 * m) g) p')) (cgaussPi (c × c)) := by
    intro p p'
    have h1 : ∀ q, Integrable (fun g => ‖(supplySqrt (c := c) (2 * m) *ᵥ gaussQ (2 * m) g) q‖ ^ 2)
        (cgaussPi (c × c)) := fun q => by
      have hc : Continuous fun g => ‖(supplySqrt (c := c) (2 * m) *ᵥ gaussQ (2 * m) g) q‖ ^ 2 := by
        have he : (fun g => ‖(supplySqrt (c := c) (2 * m) *ᵥ gaussQ (2 * m) g) q‖ ^ 2) =
            fun g => ‖∑ r, supplySqrt (c := c) (2 * m) q r * gaussQ (2 * m) g r‖ ^ 2 := rfl
        rw [he]
        exact (continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_gaussQ _ r)).norm.pow 2
      refine integrable_cgaussPi_of_norm_le_poly
        (C := (∑ r, ‖supplySqrt (c := c) (2 * m) q r‖) ^ 2) (m := 2 * (2 * m))
        hc.aestronglyMeasurable fun g => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_comm 2 (2 * m), pow_mul, ← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_gaussQ_le _ g r) (norm_nonneg _)
    have hcg : ∀ q, AEStronglyMeasurable
        (fun g => (supplySqrt (c := c) (2 * m) *ᵥ gaussQ (2 * m) g) q) (cgaussPi (c × c)) := fun q =>
      (continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_gaussQ _ r)).aestronglyMeasurable
    exact integrable_mul_of_sq (hcg p)
      (Complex.continuous_conj.comp_aestronglyMeasurable (hcg p')) (h1 p)
      (by simpa only [Complex.norm_conj] using h1 p')
  have hL : ∫ g, supplyVec2m (c := c) m g ((), w) * conj (supplyVec2m (c := c) m g ((), w'))
        ∂cgaussPi (c × c) =
      ∑ p, ∑ p', E w p * conj (E w' p') * supplyState (c := c) (2 * m) p p' := by
    have hpt : ∀ g, supplyVec2m (c := c) m g ((), w) * conj (supplyVec2m (c := c) m g ((), w')) =
        ∑ p, ∑ p', E w p * conj (E w' p') *
          ((supplySqrt (c := c) (2 * m) *ᵥ gaussQ (2 * m) g) p *
            conj ((supplySqrt (c := c) (2 * m) *ᵥ gaussQ (2 * m) g) p')) := by
      intro g
      simp only [supplyVec2m, Matrix.mulVec, dotProduct, map_sum, map_mul]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
      ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun p _ =>
      integrable_finsetSum _ fun p' _ => (hint_g p p').const_mul _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ fun p' _ => (hint_g p p').const_mul _]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [integral_const_mul, integral_supplySqrt_gaussQ]
  have hint_U := fun p p' => integrable_supplyVec_mul_conj (c := c) (2 * m) p p'
  have hR : ∫ U, tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m) w *
          conj (tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m) w')
        ∂QIT.unitaryHaarMeasure (a := c) =
      ∑ p, ∑ p', E w p * conj (E w' p') * supplyState (c := c) (2 * m) p p' := by
    have hpt : ∀ U : Matrix.unitaryGroup c ℂ,
        tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m) w *
            conj (tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m) w') =
          ∑ p, ∑ p', E w p * conj (E w' p') *
            (supplyVec (2 * m) (U : Matrix c c ℂ) p *
              conj (supplyVec (2 * m) (U : Matrix c c ℂ) p')) := by
      intro U
      rw [← occupationEmbedding_mulVec_supplyVec (2 * m) (U : Matrix c c ℂ)]
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
      ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun p _ =>
      integrable_finsetSum _ fun p' _ => (hint_U p p').const_mul _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ fun p' _ => (hint_U p p').const_mul _]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [integral_const_mul, supplyState_apply]
  rw [hL, hR]

private theorem integrable_reserveDensitySupply_left [Nonempty c] (m : ℕ) (h_g : c × c → ℂ) :
    Integrable (fun g => reserveDensitySupply (c := c) m g h_g) (cgaussPi (c × c)) := by
  have hcont_g : Continuous fun g => reserveDensitySupply (c := c) m g h_g :=
    (continuous_reserveDensitySupply (c := c) m).comp
      (f := fun g => (g, h_g)) (continuous_id.prodMk continuous_const)
  let E := ICO.MHSymmetric.occupationEmbedding (a := c × c) (2 * m)
  let S := supplySqrt (c := c) (2 * m)
  let C1 := ∑ x : QIT.TensorPower (c × c) (2 * m - m),
    (∑ y : QIT.TensorPower (c × c) m,
      ‖gaussQTensor m h_g y‖ *
        ∑ p, ∑ q, ‖E ((splitLastEquiv (c := c) (2 * m) m (by omega)).symm (x, y)) p‖ *
          ‖S p q‖) ^ 2
  refine integrable_cgaussPi_of_norm_le_poly (C := C1) (m := 2 * (2 * m))
    hcont_g.aestronglyMeasurable fun g => ?_
  rw [Real.norm_of_nonneg (reserveDensitySupply_nonneg m g h_g),
    reserveDensitySupply, reserveDensity1, Fintype.sum_prod_type, Finset.sum_eq_single ()]
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_comm 2 (2 * m), pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [reserveSlice, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_mul, Complex.norm_conj, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    let u := (splitLastEquiv (c := c) (2 * m) m (by omega)).symm (x, y)
    show ‖supplyVec2m (c := c) m g ((), u)‖ ≤
      (∑ p, ∑ q, ‖E u p‖ * ‖S p q‖) * (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * m)
    simp only [supplyVec2m, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul]
    calc ‖E u p‖ * ‖∑ q, S p q * gaussQ (2 * m) g q‖
        ≤ ‖E u p‖ * ∑ q, ‖S p q * gaussQ (2 * m) g q‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ = ∑ q, ‖E u p‖ * (‖S p q‖ * ‖gaussQ (2 * m) g q‖) := by
          simp_rw [norm_mul, Finset.mul_sum]
      _ ≤ ∑ q, ‖E u p‖ * ‖S p q‖ * (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * m) :=
          Finset.sum_le_sum fun q _ => by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_gaussQ_le _ g q) (norm_nonneg _)) (norm_nonneg _)
  · intro u _ hu; exact absurd rfl hu
  · intro h'; exact absurd (Finset.mem_univ _) h'

end SupplyHelpers

end LAppReserveAAux

/-- **Averaging over `g` restores the Haar supply on the `m` reserved pairs (`app:reserve`)**:
`∫ g, reserveDensitySupply m g h_g dμ(g) = supplyDensity m h_g`. -/
theorem integral_reserveDensitySupply [Nonempty c] (m : ℕ) (h_g : c × c → ℂ) :
    ∫ g, reserveDensitySupply (c := c) m g h_g ∂cgaussPi (c × c) =
      supplyDensity (c := c) m h_g := by
  have hint_vv : ∀ w w' : QIT.TensorPower (c × c) (2 * m),
      Integrable (fun g => supplyVec2m (c := c) m g ((), w) *
        conj (supplyVec2m (c := c) m g ((), w'))) (cgaussPi (c × c)) := by
    intro w w'
    have h1 : ∀ u, Integrable (fun g => ‖supplyVec2m (c := c) m g ((), u)‖ ^ 2)
        (cgaussPi (c × c)) := fun u => by
      let E := ICO.MHSymmetric.occupationEmbedding (a := c × c) (2 * m)
      let S := supplySqrt (c := c) (2 * m)
      have hc : Continuous fun g => ‖supplyVec2m (c := c) m g ((), u)‖ ^ 2 := by
        simp only [supplyVec2m, Matrix.mulVec, dotProduct]
        exact (continuous_finsetSum _ fun p _ => continuous_const.mul
          (continuous_finsetSum _ fun q _ => continuous_const.mul (continuous_gaussQ _ q))).norm.pow 2
      refine integrable_cgaussPi_of_norm_le_poly
        (C := (∑ p, ∑ q, ‖E u p‖ * ‖S p q‖) ^ 2) (m := 2 * (2 * m))
        hc.aestronglyMeasurable fun g => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_comm 2 (2 * m), pow_mul, ← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simp only [supplyVec2m, Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [norm_mul]
      calc ‖E u p‖ * ‖∑ q, S p q * gaussQ (2 * m) g q‖
          ≤ ‖E u p‖ * ∑ q, ‖S p q * gaussQ (2 * m) g q‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
        _ = ∑ q, ‖E u p‖ * (‖S p q‖ * ‖gaussQ (2 * m) g q‖) := by
            simp_rw [norm_mul, Finset.mul_sum]
        _ ≤ ∑ q, ‖E u p‖ * ‖S p q‖ * (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * m) :=
            Finset.sum_le_sum fun q _ => by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (norm_gaussQ_le _ g q) (norm_nonneg _)) (norm_nonneg _)
    have hcg : ∀ u, AEStronglyMeasurable (fun g => supplyVec2m (c := c) m g ((), u))
        (cgaussPi (c × c)) := fun u => by
      simp only [supplyVec2m, Matrix.mulVec, dotProduct]
      exact (continuous_finsetSum _ fun p _ => continuous_const.mul
        (continuous_finsetSum _ fun q _ => continuous_const.mul (continuous_gaussQ _ q))).aestronglyMeasurable
    exact LAppReserveAAux.integrable_mul_of_sq (hcg w)
      (Complex.continuous_conj.comp_aestronglyMeasurable (hcg w')) (h1 w)
      (by simpa only [Complex.norm_conj] using h1 w')
  have hpt_g : ∀ g, ((reserveDensitySupply (c := c) m g h_g : ℝ) : ℂ) =
      ∑ x : QIT.TensorPower (c × c) (2 * m - m),
        ∑ y : QIT.TensorPower (c × c) m, ∑ y' : QIT.TensorPower (c × c) m,
          (conj (gaussQTensor m h_g y) * gaussQTensor m h_g y') *
            (supplyVec2m (c := c) m g ((), (splitLastEquiv (c := c) (2 * m) m (by omega)).symm (x, y)) *
              conj (supplyVec2m (c := c) m g ((), (splitLastEquiv (c := c) (2 * m) m (by omega)).symm (x, y')))) := by
    intro g
    rw [reserveDensitySupply, reserveDensity1, Complex.ofReal_sum, Fintype.sum_prod_type,
      Finset.sum_eq_single ()]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.ofReal_pow, ← Complex.mul_conj', reserveSlice, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
      simp only [map_mul, Complex.conj_conj]
      ring
    · intro u _ hu; exact absurd rfl hu
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hc : ((∫ g, reserveDensitySupply (c := c) m g h_g ∂cgaussPi (c × c) : ℝ) : ℂ) =
      ((supplyDensity (c := c) m h_g : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [hpt_g]
    rw [integral_finsetSum _ fun x _ =>
      integrable_finsetSum _ fun y _ =>
        integrable_finsetSum _ fun y' _ => (hint_vv _ _).const_mul _]
    have hstep1 : ∀ x : QIT.TensorPower (c × c) (2 * m - m),
        ∫ g, ∑ y, ∑ y',
            (conj (gaussQTensor m h_g y) * gaussQTensor m h_g y') *
              (supplyVec2m (c := c) m g ((), (splitLastEquiv (c := c) (2 * m) m (by omega)).symm (x, y)) *
                conj (supplyVec2m (c := c) m g ((), (splitLastEquiv (c := c) (2 * m) m (by omega)).symm (x, y'))))
            ∂cgaussPi (c × c) =
        ∑ y, ∑ y', (conj (gaussQTensor m h_g y) * gaussQTensor m h_g y') *
          ∫ U, tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)
              ((splitLastEquiv (c := c) (2 * m) m (by omega)).symm (x, y)) *
            conj (tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)
              ((splitLastEquiv (c := c) (2 * m) m (by omega)).symm (x, y')))
            ∂QIT.unitaryHaarMeasure (a := c) := by
      intro x
      rw [integral_finsetSum _ fun y _ =>
        integrable_finsetSum _ fun y' _ => (hint_vv _ _).const_mul _]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [integral_finsetSum _ fun y' _ => (hint_vv _ _).const_mul _]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [integral_const_mul, LAppReserveAAux.supplyVec2m_eq_integral]
    simp_rw [hstep1]
    have hint_U_tp : ∀ w w' : QIT.TensorPower (c × c) (2 * m),
        Integrable (fun U : Matrix.unitaryGroup c ℂ =>
          tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m) w *
            conj (tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m) w'))
          (QIT.unitaryHaarMeasure (a := c)) := fun w w' => by
      have hcU : Continuous fun U : Matrix.unitaryGroup c ℂ =>
          tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m) w := by
        unfold tpVec supplyPair
        exact continuous_finsetProd _ fun t _ => continuous_const.mul
          ((continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val))
      exact (hcU.mul (Complex.continuous_conj.comp
        (by unfold tpVec supplyPair
            exact continuous_finsetProd _ fun t _ => continuous_const.mul
              ((continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpull : ∑ x : QIT.TensorPower (c × c) (2 * m - m),
          ∑ y : QIT.TensorPower (c × c) m, ∑ y' : QIT.TensorPower (c × c) m,
            (conj (gaussQTensor m h_g y) * gaussQTensor m h_g y') *
              ∫ U, tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)
                  ((splitLastEquiv (c := c) (2 * m) m (by omega)).symm (x, y)) *
                conj (tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)
                  ((splitLastEquiv (c := c) (2 * m) m (by omega)).symm (x, y')))
                ∂QIT.unitaryHaarMeasure (a := c) =
        ∫ U, ∑ x : QIT.TensorPower (c × c) (2 * m - m),
          ∑ y : QIT.TensorPower (c × c) m, ∑ y' : QIT.TensorPower (c × c) m,
            (conj (gaussQTensor m h_g y) * gaussQTensor m h_g y') *
              (tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)
                  ((splitLastEquiv (c := c) (2 * m) m (by omega)).symm (x, y)) *
                conj (tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)
                  ((splitLastEquiv (c := c) (2 * m) m (by omega)).symm (x, y'))))
          ∂QIT.unitaryHaarMeasure (a := c) := by
      rw [integral_finsetSum _ fun x _ =>
        integrable_finsetSum _ fun y _ =>
          integrable_finsetSum _ fun y' _ => (hint_U_tp _ _).const_mul _]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finsetSum _ fun y _ =>
        integrable_finsetSum _ fun y' _ => (hint_U_tp _ _).const_mul _]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [integral_finsetSum _ fun y' _ => (hint_U_tp _ _).const_mul _]
      exact Finset.sum_congr rfl fun y' _ => (integral_const_mul _ _).symm
    rw [hpull]
    have hpt_U : ∀ U : Matrix.unitaryGroup c ℂ,
        ∑ x : QIT.TensorPower (c × c) (2 * m - m),
          ∑ y : QIT.TensorPower (c × c) m, ∑ y' : QIT.TensorPower (c × c) m,
            (conj (gaussQTensor m h_g y) * gaussQTensor m h_g y') *
              (tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)
                  ((splitLastEquiv (c := c) (2 * m) m (by omega)).symm (x, y)) *
                conj (tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)
                  ((splitLastEquiv (c := c) (2 * m) m (by omega)).symm (x, y')))) =
        star (supplyVec m (U : Matrix c c ℂ)) ⬝ᵥ
          (Matrix.vecMulVec (gaussQ m h_g) (star (gaussQ m h_g)) *ᵥ
            supplyVec m (U : Matrix c c ℂ)) := by
      intro U
      have hsplit : ∀ x y,
          tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)
            ((splitLastEquiv (c := c) (2 * m) m (by omega)).symm (x, y)) =
          tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m - m) x *
            tpVec (supplyPair (U : Matrix c c ℂ)) m y := fun x y => by
        rw [LAppReserveAAux.tpVec_splitLastEquiv _ (2 * m) m (by omega), Equiv.apply_symm_apply]
      simp_rw [hsplit, map_mul]
      have hfac : ∀ x : QIT.TensorPower (c × c) (2 * m - m),
          ∑ y, ∑ y', (conj (gaussQTensor m h_g y) * gaussQTensor m h_g y') *
              (tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m - m) x *
                  tpVec (supplyPair (U : Matrix c c ℂ)) m y *
                (conj (tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m - m) x) *
                  conj (tpVec (supplyPair (U : Matrix c c ℂ)) m y'))) =
          ((‖tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m - m) x‖ ^ 2 : ℝ) : ℂ) *
            ∑ y, ∑ y', (conj (gaussQTensor m h_g y) * gaussQTensor m h_g y') *
              (tpVec (supplyPair (U : Matrix c c ℂ)) m y *
                conj (tpVec (supplyPair (U : Matrix c c ℂ)) m y')) := fun x => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => ?_
        calc (conj (gaussQTensor m h_g y) * gaussQTensor m h_g y') *
                (tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m - m) x *
                    tpVec (supplyPair (U : Matrix c c ℂ)) m y *
                  (conj (tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m - m) x) *
                    conj (tpVec (supplyPair (U : Matrix c c ℂ)) m y')))
            = (tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m - m) x *
                  conj (tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m - m) x)) *
                ((conj (gaussQTensor m h_g y) * gaussQTensor m h_g y') *
                  (tpVec (supplyPair (U : Matrix c c ℂ)) m y *
                    conj (tpVec (supplyPair (U : Matrix c c ℂ)) m y'))) := by ring
          _ = ((‖tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m - m) x‖ ^ 2 : ℝ) : ℂ) *
                ((conj (gaussQTensor m h_g y) * gaussQTensor m h_g y') *
                  (tpVec (supplyPair (U : Matrix c c ℂ)) m y *
                    conj (tpVec (supplyPair (U : Matrix c c ℂ)) m y'))) := by
              rw [Complex.mul_conj', Complex.ofReal_pow]
      simp_rw [hfac, ← Finset.sum_mul, ← Complex.ofReal_sum,
        LAppReserveAAux.sum_normSq_tpVec, sum_normSq_supplyPair U.2, one_pow, Complex.ofReal_one,
        one_mul]
      have hinner : star (gaussQTensor m h_g) ⬝ᵥ tpVec (supplyPair (U : Matrix c c ℂ)) m =
          star (gaussQ m h_g) ⬝ᵥ supplyVec m (U : Matrix c c ℂ) := by
        rw [← occupationEmbedding_mulVec_gaussQ, ← occupationEmbedding_mulVec_supplyVec,
          Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          ICO.MHSymmetric.occupationEmbedding_gram, Matrix.one_mulVec]
      calc ∑ y, ∑ y', (conj (gaussQTensor m h_g y) * gaussQTensor m h_g y') *
              (tpVec (supplyPair (U : Matrix c c ℂ)) m y *
                conj (tpVec (supplyPair (U : Matrix c c ℂ)) m y'))
          = (star (gaussQTensor m h_g) ⬝ᵥ tpVec (supplyPair (U : Matrix c c ℂ)) m) *
              conj (star (gaussQTensor m h_g) ⬝ᵥ tpVec (supplyPair (U : Matrix c c ℂ)) m) := by
            simp only [dotProduct, Pi.star_apply, map_sum, map_mul, Finset.sum_mul_sum,
              Complex.star_def, Complex.conj_conj]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
        _ = (star (gaussQ m h_g) ⬝ᵥ supplyVec m (U : Matrix c c ℂ)) *
              conj (star (gaussQ m h_g) ⬝ᵥ supplyVec m (U : Matrix c c ℂ)) := by rw [hinner]
        _ = star (supplyVec m (U : Matrix c c ℂ)) ⬝ᵥ
              (Matrix.vecMulVec (gaussQ m h_g) (star (gaussQ m h_g)) *ᵥ
                supplyVec m (U : Matrix c c ℂ)) := by
            rw [LAppReserveAAux.quad_vecMulVec, mul_comm]
            congr 1
            simp only [dotProduct, Pi.star_apply, map_sum, map_mul, Complex.star_def,
              Complex.conj_conj]
            exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    simp_rw [hpt_U]
    rw [← trace_mul_supplyState m (Matrix.vecMulVec (gaussQ m h_g) (star (gaussQ m h_g))),
      Matrix.trace_mul_comm, LAppReserveAAux.trace_mul_vecMulVec_self, ← supplySqrt_mul_self,
      show star (gaussQ m h_g) ⬝ᵥ ((supplySqrt (c := c) m * supplySqrt (c := c) m) *ᵥ gaussQ m h_g) =
        star (supplySqrt (c := c) m *ᵥ gaussQ m h_g) ⬝ᵥ (supplySqrt (c := c) m *ᵥ gaussQ m h_g) by
        rw [← Matrix.mulVec_mulVec, Matrix.star_mulVec, (supplySqrt_isHermitian (c := c) m).eq,
          Matrix.dotProduct_mulVec]]
    rw [supplyDensity, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    change conj _ * _ = _
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
  exact Complex.ofReal_injective hc

namespace LAppReserveAAux

private theorem lintegral_reserveDensitySupply_eq [Nonempty c] (m : ℕ) (h_g : c × c → ℂ) :
    ∫⁻ g, ENNReal.ofReal (reserveDensitySupply (c := c) m g h_g) ∂cgaussPi (c × c) =
      ENNReal.ofReal (supplyDensity (c := c) m h_g) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_reserveDensitySupply_left m h_g)
    (ae_of_all _ fun g => reserveDensitySupply_nonneg m g h_g),
    integral_reserveDensitySupply]

end LAppReserveAAux

/-- **Double-integral marginal**: integrating `reserveDensitySupply m g h_g * F h_g` over `(g, h_g)`
against `cgaussPi × cgaussPi` gives the expectation of `F` under `supplyMeasure m`. -/
theorem integral_reserveDensitySupply_mul [Nonempty c] (m : ℕ) {F : (c × c → ℂ) → ℝ}
    (hF : Measurable F) (hF0 : ∀ h_g, 0 ≤ F h_g)
    (hFint : Integrable F (supplyMeasure (c := c) m)) :
    ∫ g, (∫ h_g, reserveDensitySupply (c := c) m g h_g * F h_g ∂cgaussPi (c × c))
        ∂cgaussPi (c × c) =
      ∫ h_g, F h_g ∂supplyMeasure (c := c) m := by
  let μ := cgaussPi (c × c)
  have hmeas_w_real : Measurable fun p : (c × c → ℂ) × (c × c → ℂ) =>
      reserveDensitySupply (c := c) m p.1 p.2 * F p.2 :=
    (continuous_reserveDensitySupply m).measurable.mul (hF.comp measurable_snd)
  have hmeas_w : Measurable fun p : (c × c → ℂ) × (c × c → ℂ) =>
      ENNReal.ofReal (reserveDensitySupply (c := c) m p.1 p.2 * F p.2) :=
    hmeas_w_real.ennreal_ofReal
  have hlint_eq : ∫⁻ g, ∫⁻ h_g,
        ENNReal.ofReal (reserveDensitySupply (c := c) m g h_g * F h_g) ∂μ ∂μ =
      ∫⁻ h_g, ENNReal.ofReal (F h_g) ∂supplyMeasure (c := c) m := by
    rw [lintegral_lintegral_swap hmeas_w.aemeasurable]
    have hinner : ∀ h_g,
        ∫⁻ g, ENNReal.ofReal (reserveDensitySupply (c := c) m g h_g * F h_g) ∂μ =
          ENNReal.ofReal (supplyDensity (c := c) m h_g) * ENNReal.ofReal (F h_g) := fun h_g => by
      simp_rw [ENNReal.ofReal_mul (reserveDensitySupply_nonneg m _ h_g)]
      have hm_g : Measurable fun g => ENNReal.ofReal (reserveDensitySupply (c := c) m g h_g) :=
        ((continuous_reserveDensitySupply m).comp
          (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal
      rw [lintegral_mul_const (ENNReal.ofReal (F h_g)) hm_g,
        LAppReserveAAux.lintegral_reserveDensitySupply_eq]
    simp_rw [hinner]
    have hsd : supplyMeasure (c := c) m =
        μ.withDensity fun g => ENNReal.ofReal (supplyDensity (c := c) m g) :=
      supplyMeasure_eq_withDensity m
    rw [hsd, lintegral_withDensity_eq_lintegral_mul μ
      (continuous_supplyDensity m).measurable.ennreal_ofReal hF.ennreal_ofReal]
    exact lintegral_congr fun _ => by simp only [Pi.mul_apply]
  have hfin : ∫⁻ g, ∫⁻ h_g,
        ENNReal.ofReal (reserveDensitySupply (c := c) m g h_g * F h_g) ∂μ ∂μ ≠ ⊤ := by
    rw [hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hFint (ae_of_all _ hF0)]
    exact ENNReal.ofReal_ne_top
  have hmeas_inner : Measurable fun g =>
      ∫⁻ h_g, ENNReal.ofReal (reserveDensitySupply (c := c) m g h_g * F h_g) ∂μ :=
    hmeas_w.lintegral_prod_right'
  have hae_fin : ∀ᵐ g ∂μ,
      ∫⁻ h_g, ENNReal.ofReal (reserveDensitySupply (c := c) m g h_g * F h_g) ∂μ < ⊤ :=
    ae_lt_top hmeas_inner hfin
  have hae_eq : (fun g => ENNReal.ofReal
        (∫ h_g, reserveDensitySupply (c := c) m g h_g * F h_g ∂μ)) =ᵐ[μ]
      (fun g => ∫⁻ h_g, ENNReal.ofReal (reserveDensitySupply (c := c) m g h_g * F h_g) ∂μ) := by
    filter_upwards [hae_fin] with g hg
    have hmg : Measurable fun h_g => reserveDensitySupply (c := c) m g h_g * F h_g :=
      ((continuous_reserveDensitySupply m).comp
        (f := fun h_g => (g, h_g)) (continuous_const.prodMk continuous_id)).measurable.mul hF
    have hnn : ∀ h_g, 0 ≤ reserveDensitySupply (c := c) m g h_g * F h_g :=
      fun h_g => mul_nonneg (reserveDensitySupply_nonneg m g h_g) (hF0 h_g)
    have hint_g : Integrable (fun h_g => reserveDensitySupply (c := c) m g h_g * F h_g) μ := by
      refine ⟨hmg.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : ∀ h_g, ‖reserveDensitySupply (c := c) m g h_g * F h_g‖ₑ =
          ENNReal.ofReal (reserveDensitySupply (c := c) m g h_g * F h_g) :=
        fun h_g => Real.enorm_eq_ofReal (hnn h_g)
      simp_rw [heq]
      exact hg
    exact ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ hnn)
  have hmeas_lhs : Measurable fun g =>
      ∫ h_g, reserveDensitySupply (c := c) m g h_g * F h_g ∂μ :=
    hmeas_w_real.stronglyMeasurable.integral_prod_right.measurable
  rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun g => integral_nonneg fun h_g =>
          mul_nonneg (reserveDensitySupply_nonneg m g h_g) (hF0 h_g))
        hmeas_lhs.aestronglyMeasurable,
      lintegral_congr_ae hae_eq, hlint_eq,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF0) hFint.aestronglyMeasurable]

/-- Prefix record sequences strictly before step `i`. -/
abbrev PrefixSeq {L : ℕ} (Rec : Fin L → Type*) (i : Fin L) : Type _ :=
  (j : Fin i) → Rec ⟨j.1, lt_trans j.2 i.2⟩

/-- Restrict a full record sequence to the steps strictly before `i`. -/
def restrictPrefix {L : ℕ} {Rec : Fin L → Type*} (i : Fin L) (r : (j : Fin L) → Rec j) :
    PrefixSeq Rec i :=
  fun j => r ⟨j.1, lt_trans j.2 i.2⟩

theorem dependsBefore_comp_restrictPrefix {L : ℕ} {Rec : Fin L → Type*} {β : Type*}
    (i : Fin L) (f : PrefixSeq Rec i → β) :
    Records.DependsBefore i (fun r => f (restrictPrefix i r)) := by
  intro r r' hr
  apply congrArg f
  funext j
  exact hr ⟨j.1, lt_trans j.2 i.2⟩ j.2

/-- Partitioning an expectation of a prefix function divided by `prefixMass i` over distinct
prefixes cancels `prefixMass i` in the denominator. -/
theorem expect_div_prefixMass_le {L : ℕ} {Rec : Fin L → Type*} [∀ j, Fintype (Rec j)]
    (P : Records L Rec) (i : Fin L) {F : PrefixSeq Rec i → ℝ} (hF : ∀ p, 0 ≤ F p) :
    P.expect (fun r => F (restrictPrefix i r) / P.prefixMass i r) ≤
      ∑ p : PrefixSeq Rec i, F p := by
  classical
  unfold Records.expect
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := restrictPrefix (Rec := Rec) i) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hne : (Finset.univ.filter fun r : (j : Fin L) → Rec j => restrictPrefix i r = p).Nonempty
  · obtain ⟨r₀, hr₀⟩ := hne
    have hp₀ : restrictPrefix i r₀ = p := (Finset.mem_filter.mp hr₀).2
    have hmem_iff : ∀ r : (j : Fin L) → Rec j, restrictPrefix i r = p ↔ r ∈ Records.prefixSet i r₀ := by
      intro r
      constructor
      · intro hr j hj
        have := congrFun (hr.trans hp₀.symm) ⟨j.1, hj⟩
        exact this
      · intro hr
        funext j
        have := hr ⟨j.1, lt_trans j.2 i.2⟩ j.2
        exact this.trans (congrFun hp₀ j)
    have hpm : ∀ r ∈ Finset.univ.filter (fun r => restrictPrefix i r = p),
        P.prefixMass i r = P.prefixMass i r₀ := fun r hr =>
      P.prefixMass_congr fun j hj => (hmem_iff r).mp (Finset.mem_filter.mp hr).2 j hj
    have hsum_mass : ∑ r ∈ Finset.univ.filter (fun r => restrictPrefix i r = p), P.mass r =
        P.prefixMass i r₀ := by
      rw [Records.prefixMass]
      simp_rw [Set.indicator_apply]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r
      simp [hmem_iff]
    calc ∑ r ∈ Finset.univ.filter (fun r => restrictPrefix i r = p),
            P.mass r * (F (restrictPrefix i r) / P.prefixMass i r)
        = ∑ r ∈ Finset.univ.filter (fun r => restrictPrefix i r = p),
            P.mass r * (F p / P.prefixMass i r₀) :=
          Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2, hpm r hr]
      _ = (∑ r ∈ Finset.univ.filter (fun r => restrictPrefix i r = p), P.mass r) *
            (F p / P.prefixMass i r₀) := (Finset.sum_mul _ _ _).symm
      _ = P.prefixMass i r₀ * (F p / P.prefixMass i r₀) := by rw [hsum_mass]
      _ ≤ F p := by
          by_cases h0 : P.prefixMass i r₀ = 0
          · rw [h0, zero_mul]; exact hF p
          · rw [mul_div_cancel₀ _ h0]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact hF p

/-- The normalized reserve excess `r_i(g, past) = E[(‖A_m‖/√m - u)_+ | g, past]` (`eq:reserve`),
defined from the unnormalized prefix reserve density `w_past g p h_g` (`p = restrictPrefix i r`)
divided by the joint prefix density `supplyDensity (2 * m) g * (P g).prefixMass i r`. -/
def reserveExcessNorm [Nonempty c] {L : ℕ} {Rec : Fin L → Type*} [∀ j, Fintype (Rec j)]
    (m : ℕ) (u : ℝ) (P : (c × c → ℂ) → Records L Rec) (i : Fin L)
    (w_past : (c × c → ℂ) → PrefixSeq Rec i → (c × c → ℂ) → ℝ)
    (g : c × c → ℂ) (r : (j : Fin L) → Rec j) : ℝ :=
  (∫ h_g, w_past g (restrictPrefix i r) h_g *
      max (‖supplyA (c := c) m h_g‖ / Real.sqrt m - u) 0 ∂cgaussPi (c × c)) /
    (supplyDensity (c := c) (2 * m) g * (P g).prefixMass i r)

theorem reserveExcessNorm_nonneg [Nonempty c] {L : ℕ} {Rec : Fin L → Type*} [∀ j, Fintype (Rec j)]
    (m : ℕ) (u : ℝ) (P : (c × c → ℂ) → Records L Rec) (i : Fin L)
    {w_past : (c × c → ℂ) → PrefixSeq Rec i → (c × c → ℂ) → ℝ}
    (hw0 : ∀ g p h_g, 0 ≤ w_past g p h_g) (g : c × c → ℂ) (r : (j : Fin L) → Rec j) :
    0 ≤ reserveExcessNorm (c := c) m u P i w_past g r :=
  div_nonneg
    (integral_nonneg fun h_g => mul_nonneg (hw0 g _ h_g) (le_max_right _ _))
    (mul_nonneg (supplyDensity_nonneg _ g) ((P g).prefixMass_nonneg _ r))

theorem measurable_reserveExcessNorm [Nonempty c] {L : ℕ} {Rec : Fin L → Type*}
    [∀ j, Fintype (Rec j)] (m : ℕ) (u : ℝ) (P : (c × c → ℂ) → Records L Rec) (i : Fin L)
    {w_past : (c × c → ℂ) → PrefixSeq Rec i → (c × c → ℂ) → ℝ}
    (hw_meas : ∀ p, Measurable fun gh : (c × c → ℂ) × (c × c → ℂ) => w_past gh.1 p gh.2)
    (hP_meas : ∀ r, Measurable fun g => (P g).mass r) (r : (j : Fin L) → Rec j) :
    Measurable fun g => reserveExcessNorm (c := c) m u P i w_past g r := by
  unfold reserveExcessNorm
  refine Measurable.div ?_ ?_
  · have hm_int : StronglyMeasurable fun gh : (c × c → ℂ) × (c × c → ℂ) =>
        w_past gh.1 (restrictPrefix i r) gh.2 *
          max (‖supplyA (c := c) m gh.2‖ / Real.sqrt m - u) 0 :=
      ((hw_meas (restrictPrefix i r)).mul
        ((((continuous_norm_supplyA m).div_const _).sub continuous_const |>.max
          continuous_const).measurable.comp measurable_snd)).stronglyMeasurable
    exact hm_int.integral_prod_right.measurable
  · refine (continuous_supplyDensity (2 * m)).measurable.mul ?_
    unfold Records.prefixMass
    refine Finset.measurable_sum _ fun r' _ => ?_
    by_cases hmem : r' ∈ Records.prefixSet (i : ℕ) r
    · simp only [Set.indicator_of_mem hmem]; exact hP_meas r'
    · simp only [Set.indicator_of_notMem hmem]; exact measurable_const

namespace LAppReserveAAux

private theorem reserve_excess_lintegral_le_aux {c : Type} [Fintype c] [DecidableEq c] [Nonempty c]
    {L : ℕ} {Rec : Fin L → Type*}
    [∀ j, Fintype (Rec j)] {m : ℕ} (hm : Fintype.card c ^ 2 ≤ m) {u : ℝ} (hu : genU0 ≤ u)
    (P : (c × c → ℂ) → Records L Rec) (i : Fin L)
    {w_past : (c × c → ℂ) → PrefixSeq Rec i → (c × c → ℂ) → ℝ}
    (hw0 : ∀ g p h_g, 0 ≤ w_past g p h_g)
    (hw_sum : ∀ g h_g, ∑ p : PrefixSeq Rec i, w_past g p h_g ≤ reserveDensitySupply (c := c) m g h_g)
    (hw_meas : ∀ p, Measurable fun gh : (c × c → ℂ) × (c × c → ℂ) => w_past gh.1 p gh.2)
    (hP_meas : ∀ r, Measurable fun g => (P g).mass r) :
    ∫⁻ g, ENNReal.ofReal ((P g).expect (reserveExcessNorm (c := c) m u P i w_past g))
        ∂supplyMeasure (c := c) (2 * m) ≤
      ENNReal.ofReal ((24 / (Fintype.card c : ℝ)) * Real.exp (-(u * Fintype.card c / 12))) := by
  let μ := cgaussPi (c × c)
  let exc : (c × c → ℂ) → ℝ := fun h_g => max (‖supplyA (c := c) m h_g‖ / Real.sqrt m - u) 0
  have hexc_meas : Measurable exc :=
    (((continuous_norm_supplyA m).div_const _).sub continuous_const |>.max continuous_const).measurable
  have hexc0 : ∀ h_g, 0 ≤ exc h_g := fun h_g => le_max_right _ _
  have hexc_int : Integrable exc (supplyMeasure (c := c) m) := by
    have hdom : Integrable (fun h_g => ‖supplyA (c := c) m h_g‖ / Real.sqrt m + |u|)
        (supplyMeasure (c := c) m) :=
      (((integrable_norm_supplyA_pow (c := c) m 1).congr
        (ae_of_all _ fun h_g => pow_one _)).div_const _).add (integrable_const _)
    refine hdom.mono' hexc_meas.aestronglyMeasurable (ae_of_all _ fun h_g => ?_)
    rw [Real.norm_of_nonneg (hexc0 h_g)]
    refine max_le ?_ (by positivity)
    linarith [neg_le_abs u]
  have hpt : ∀ g, supplyDensity (c := c) (2 * m) g *
        (P g).expect (reserveExcessNorm (c := c) m u P i w_past g) ≤
      ∫ h_g, reserveDensitySupply (c := c) m g h_g * exc h_g ∂μ := fun g => by
    have hint_sup : Integrable (fun h_g => reserveDensitySupply (c := c) m g h_g * exc h_g) μ := by
      simpa only [reserveDensitySupply] using
        integrable_reserveDensity1_mul_excess (2 * m) m (by omega)
          (supplyVec2m (c := c) m g) u
    by_cases h0 : supplyDensity (c := c) (2 * m) g = 0
    · rw [h0, zero_mul]
      exact integral_nonneg fun h_g => mul_nonneg (reserveDensitySupply_nonneg m g h_g) (hexc0 h_g)
    · have hpull : supplyDensity (c := c) (2 * m) g *
            (P g).expect (reserveExcessNorm (c := c) m u P i w_past g) =
          (P g).expect (fun r =>
            (∫ h_g, w_past g (restrictPrefix i r) h_g * exc h_g ∂μ) / (P g).prefixMass i r) := by
        rw [Records.expect, Records.expect, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold reserveExcessNorm
        have h1 : supplyDensity (c := c) (2 * m) g *
            ((P g).mass r * ((∫ h_g, w_past g (restrictPrefix i r) h_g * exc h_g ∂μ) /
              (supplyDensity (c := c) (2 * m) g * (P g).prefixMass i r))) =
            (P g).mass r * ((supplyDensity (c := c) (2 * m) g / supplyDensity (c := c) (2 * m) g) *
              ((∫ h_g, w_past g (restrictPrefix i r) h_g * exc h_g ∂μ) / (P g).prefixMass i r)) := by
          ring
        rw [h1, div_self h0, one_mul]
      have hint_p : ∀ p : PrefixSeq Rec i, Integrable (fun h_g => w_past g p h_g * exc h_g) μ := by
        intro p
        have hmp : Measurable fun h_g => w_past g p h_g * exc h_g :=
          ((hw_meas p).comp (measurable_const.prodMk measurable_id)).mul hexc_meas
        refine hint_sup.mono' hmp.aestronglyMeasurable (ae_of_all _ fun h_g => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hw0 g p h_g) (hexc0 h_g))]
        refine mul_le_mul_of_nonneg_right ?_ (hexc0 h_g)
        exact (Finset.single_le_sum (fun p' _ => hw0 g p' h_g) (Finset.mem_univ p)).trans
          (hw_sum g h_g)
      rw [hpull]
      calc (P g).expect (fun r =>
              (∫ h_g, w_past g (restrictPrefix i r) h_g * exc h_g ∂μ) / (P g).prefixMass i r)
          ≤ ∑ p : PrefixSeq Rec i, ∫ h_g, w_past g p h_g * exc h_g ∂μ :=
            expect_div_prefixMass_le (P g) i fun p =>
              integral_nonneg fun h_g => mul_nonneg (hw0 g p h_g) (hexc0 h_g)
        _ = ∫ h_g, (∑ p : PrefixSeq Rec i, w_past g p h_g) * exc h_g ∂μ := by
            rw [← integral_finsetSum _ fun p _ => hint_p p]
            congr 1; funext h_g; rw [Finset.sum_mul]
        _ ≤ ∫ h_g, reserveDensitySupply (c := c) m g h_g * exc h_g ∂μ :=
            integral_mono
              ((integrable_finsetSum _ fun p _ => hint_p p).congr
                (ae_of_all _ fun h_g => (Finset.sum_mul _ _ _).symm))
              hint_sup
              fun h_g => mul_le_mul_of_nonneg_right (hw_sum g h_g) (hexc0 h_g)
  have hmeas_exp : Measurable fun g =>
      (P g).expect (reserveExcessNorm (c := c) m u P i w_past g) := by
    unfold Records.expect
    exact Finset.measurable_sum _ fun r _ =>
      (hP_meas r).mul (measurable_reserveExcessNorm m u P i hw_meas hP_meas r)
  have hmeas_rhs : Measurable fun g => ∫ h_g, reserveDensitySupply (c := c) m g h_g * exc h_g ∂μ :=
    (((continuous_reserveDensitySupply m).measurable.mul
      (hexc_meas.comp measurable_snd)).stronglyMeasurable).integral_prod_right.measurable
  have hint_rhs : Integrable (fun g => ∫ h_g, reserveDensitySupply (c := c) m g h_g * exc h_g ∂μ)
      μ := by
    have hmeas_w : Measurable fun p : (c × c → ℂ) × (c × c → ℂ) =>
        ENNReal.ofReal (reserveDensitySupply (c := c) m p.1 p.2 * exc p.2) :=
      ((continuous_reserveDensitySupply m).measurable.mul (hexc_meas.comp measurable_snd)).ennreal_ofReal
    have hfin : ∫⁻ g, ∫⁻ h_g, ENNReal.ofReal (reserveDensitySupply (c := c) m g h_g * exc h_g)
        ∂μ ∂μ < ⊤ := by
      rw [lintegral_lintegral_swap hmeas_w.aemeasurable]
      have hinner : ∀ h_g, ∫⁻ g, ENNReal.ofReal (reserveDensitySupply (c := c) m g h_g * exc h_g) ∂μ =
          ENNReal.ofReal (supplyDensity (c := c) m h_g) * ENNReal.ofReal (exc h_g) := fun h_g => by
        simp_rw [ENNReal.ofReal_mul (reserveDensitySupply_nonneg m _ h_g)]
        have hm_g : Measurable fun g => ENNReal.ofReal (reserveDensitySupply (c := c) m g h_g) :=
          ((continuous_reserveDensitySupply m).comp
            (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal
        rw [lintegral_mul_const (ENNReal.ofReal (exc h_g)) hm_g,
          lintegral_reserveDensitySupply_eq]
      simp_rw [hinner]
      have hsd : supplyMeasure (c := c) m =
          μ.withDensity fun g => ENNReal.ofReal (supplyDensity (c := c) m g) :=
        supplyMeasure_eq_withDensity m
      have hmul_eq : ∫⁻ y, ENNReal.ofReal (supplyDensity (c := c) m y) * ENNReal.ofReal (exc y) ∂μ =
          ∫⁻ y, ENNReal.ofReal (exc y) ∂supplyMeasure (c := c) m := by
        rw [hsd, lintegral_withDensity_eq_lintegral_mul μ
          (continuous_supplyDensity m).measurable.ennreal_ofReal hexc_meas.ennreal_ofReal]
        rfl
      rw [hmul_eq, ← ofReal_integral_eq_lintegral_ofReal hexc_int (ae_of_all _ hexc0)]
      exact ENNReal.ofReal_lt_top
    refine ⟨hmeas_rhs.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun g => ?_) hfin
    rw [Real.enorm_eq_ofReal (integral_nonneg fun h_g =>
      mul_nonneg (reserveDensitySupply_nonneg m g h_g) (hexc0 h_g))]
    exact ofReal_integral_le_lintegral_ofReal' _
      (fun h_g => mul_nonneg (reserveDensitySupply_nonneg m g h_g) (hexc0 h_g))
  have hsd2 : supplyMeasure (c := c) (2 * m) =
      μ.withDensity fun g => ENNReal.ofReal (supplyDensity (c := c) (2 * m) g) :=
    supplyMeasure_eq_withDensity (2 * m)
  rw [hsd2,
    lintegral_withDensity_eq_lintegral_mul μ
      (continuous_supplyDensity (2 * m)).measurable.ennreal_ofReal hmeas_exp.ennreal_ofReal]
  calc ∫⁻ g, ENNReal.ofReal (supplyDensity (c := c) (2 * m) g) *
          ENNReal.ofReal ((P g).expect (reserveExcessNorm (c := c) m u P i w_past g)) ∂μ
      ≤ ∫⁻ g, ENNReal.ofReal (∫ h_g, reserveDensitySupply (c := c) m g h_g * exc h_g ∂μ) ∂μ := by
        refine lintegral_mono fun g => ?_
        rw [← ENNReal.ofReal_mul (supplyDensity_nonneg _ g)]
        exact ENNReal.ofReal_le_ofReal (hpt g)
    _ = ENNReal.ofReal (∫ g, (∫ h_g, reserveDensitySupply (c := c) m g h_g * exc h_g ∂μ) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hint_rhs
          (ae_of_all _ fun g => integral_nonneg fun h_g =>
            mul_nonneg (reserveDensitySupply_nonneg m g h_g) (hexc0 h_g))).symm
    _ = ENNReal.ofReal (∫ h_g, exc h_g ∂supplyMeasure (c := c) m) := by
        rw [integral_reserveDensitySupply_mul m hexc_meas hexc0 hexc_int]
    _ ≤ ENNReal.ofReal ((24 / (Fintype.card c : ℝ)) * Real.exp (-(u * Fintype.card c / 12))) :=
        ENNReal.ofReal_le_ofReal (integral_excess_supplyA_le hm (by omega) hu)

end LAppReserveAAux

/-- **`eq:reserve`, expectation bound (`[H26](3)`)**: when the unnormalized prefix reserve
densities `w_past g p h_g` sum over all prefixes `p : PrefixSeq Rec i` to at most
`reserveDensitySupply m g h_g`, the expectation of `r_i = reserveExcessNorm` over `(g, past)` is
at most `(24 / n) exp (-u n / 12)` for `n² ≤ m` and `u ≥ genU0 = 60` (from
`LAppGenerator.integral_excess_supplyA_le`). -/
theorem reserve_excess_expect_le [Nonempty c] {L : ℕ} {Rec : Fin L → Type*} [∀ j, Fintype (Rec j)]
    {m : ℕ} (hm : Fintype.card c ^ 2 ≤ m) {u : ℝ} (hu : genU0 ≤ u)
    (P : (c × c → ℂ) → Records L Rec) (i : Fin L)
    {w_past : (c × c → ℂ) → PrefixSeq Rec i → (c × c → ℂ) → ℝ}
    (hw0 : ∀ g p h_g, 0 ≤ w_past g p h_g)
    (hw_sum : ∀ g h_g, ∑ p : PrefixSeq Rec i, w_past g p h_g ≤ reserveDensitySupply (c := c) m g h_g)
    (hw_meas : ∀ p, Measurable fun gh : (c × c → ℂ) × (c × c → ℂ) => w_past gh.1 p gh.2)
    (hP_meas : ∀ r, Measurable fun g => (P g).mass r) :
    ∫ g, (P g).expect (reserveExcessNorm (c := c) m u P i w_past g)
        ∂supplyMeasure (c := c) (2 * m) ≤
      (24 / (Fintype.card c : ℝ)) * Real.exp (-(u * Fintype.card c / 12)) := by
  have hmeas_exp : Measurable fun g =>
      (P g).expect (reserveExcessNorm (c := c) m u P i w_past g) := by
    unfold Records.expect
    exact Finset.measurable_sum _ fun r _ =>
      (hP_meas r).mul (measurable_reserveExcessNorm m u P i hw_meas hP_meas r)
  have hnn : ∀ g, 0 ≤ (P g).expect (reserveExcessNorm (c := c) m u P i w_past g) := fun g =>
    (P g).expect_nonneg fun r => reserveExcessNorm_nonneg m u P i hw0 g r
  have hlint := LAppReserveAAux.reserve_excess_lintegral_le_aux hm hu P i hw0 hw_sum hw_meas hP_meas
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas_exp.aestronglyMeasurable]
  calc (∫⁻ g, ENNReal.ofReal ((P g).expect (reserveExcessNorm (c := c) m u P i w_past g))
          ∂supplyMeasure (c := c) (2 * m)).toReal
      ≤ (ENNReal.ofReal ((24 / (Fintype.card c : ℝ)) * Real.exp (-(u * Fintype.card c / 12)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
    _ = (24 / (Fintype.card c : ℝ)) * Real.exp (-(u * Fintype.card c / 12)) :=
        ENNReal.toReal_ofReal (by positivity)

/-- `ENNReal`-integral form of `reserve_excess_expect_le`, for direct use with Markov's inequality
in `LAppReserve.directional_signed_count_tail`. -/
theorem reserve_excess_lintegral_le [Nonempty c] {L : ℕ} {Rec : Fin L → Type*}
    [∀ j, Fintype (Rec j)] {m : ℕ} (hm : Fintype.card c ^ 2 ≤ m) {u : ℝ} (hu : genU0 ≤ u)
    (P : (c × c → ℂ) → Records L Rec) (i : Fin L)
    {w_past : (c × c → ℂ) → PrefixSeq Rec i → (c × c → ℂ) → ℝ}
    (hw0 : ∀ g p h_g, 0 ≤ w_past g p h_g)
    (hw_sum : ∀ g h_g, ∑ p : PrefixSeq Rec i, w_past g p h_g ≤ reserveDensitySupply (c := c) m g h_g)
    (hw_meas : ∀ p, Measurable fun gh : (c × c → ℂ) × (c × c → ℂ) => w_past gh.1 p gh.2)
    (hP_meas : ∀ r, Measurable fun g => (P g).mass r) :
    ∫⁻ g, ENNReal.ofReal ((P g).expect (reserveExcessNorm (c := c) m u P i w_past g))
        ∂supplyMeasure (c := c) (2 * m) ≤
      ENNReal.ofReal ((24 / (Fintype.card c : ℝ)) * Real.exp (-(u * Fintype.card c / 12))) :=
  LAppReserveAAux.reserve_excess_lintegral_le_aux hm hu P i hw0 hw_sum hw_meas hP_meas

end ReserveExpect

end

end Indefinite.LApp
