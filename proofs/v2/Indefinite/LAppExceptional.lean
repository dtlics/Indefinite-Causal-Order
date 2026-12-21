import Indefinite.LAppExceptionalA
import Indefinite.LAppChernoff
import QIT.Symmetry.UnitaryTwirl
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exceptional masses of the fresh lists: `eq:rows` and `eq:jointrow` (`LAppExceptional`)

Tier C module `LAppExceptional` (row `LAppExceptional` of Tier C outline, Part 5.7, the
Lemma 9 chain).  The first part `LAppExceptionalA` (the label effects `labelEffect`, the
freshness hypotheses `IsFresh`, `EffectLE`, the sites of the slots `slotFamily`, the expectation
`finalExp` in the purified output, `fresh_marginal_le` (`[L7]`) and `product_marginal_le`) is
imported and re-exported; consumers import only this file.

**Paper.** Appendix C (`locations.tex`), subsection `app:port`: "If the first row has length at
least `a`, some set of `a` sites can be symmetric.  More precisely the sum of the `a`-site
symmetrizers dominates the projection onto these sectors. ... The antisymmetrizers do the same
for the first column.  Either exceptional probability is at most" `eq:rows`,
`C(m,a) C(n+a-1,a) (z/n)^a ≤ [e² m z (n+a)/(n a²)]^a`.  "In the first setting `mp = δN`, so the
fresh lists for `C, P` have first rows `O(n), O(m/n)` respectively, except on mass `e^{-Ω(n)}`.
... The number of `C` successes is at most `2δN` with the same qualification by binomial
domination."  The joint list, `eq:jointrow`: "In an interval of length `ℓ`, the upper bound is
now `C(ℓ,a) C(N+a-1,a) n^{-a}`.  Since `m ≤ n³`, the first row is at most `a_ℓ = C(√(nℓ) + n)` on
every dyadic interval, except on exponentially small mass. ... Sites with the wrong tag
contribute zero. ... Each tail bound applies before restricting to the output."

**Plan.** lower-bound appendix outline: `[L8]`, `[L9]` (claims in Part 1, proof notes in Part 2),
§5.3 entry `LAppExceptional`, flags FL11 and FL34, external results E2 (Harrow, Prop. 6) and E5
(adaptive Chernoff).  Tier C outline: Part 5.7 (row `LAppExceptional`), Part 6 rows X4
(adaptive Chernoff, here through `LAppChernoff`) and X8 (symmetric-subspace resolution, QIT
`UnitaryTwirl`).

## Names (plan → Lean)

| plan | here |
|---|---|
| `𝔼 ⟪1 - kerProj (Nsym a sites)⟫ ≤ (e² m z (n+a)/(n a²))^a` (`[L8]`) | `exceptional_mass_le` (fresh lists, rows and columns); `exceptional_mass_le_of_effect` (lists with a fresh leg, rows) |
| `C_r` | `Cr` (`= 32`) |
| `typical_rows` | `rowC_tail` (`C` list, first row or column `≤ C_r n`), `rowP_tail` (`P` list, `≤ C_r m / n`), `typical_rows` (both lists) |
| `successes_le`, `#successes` | `successes_le`, `presentCount g T` |
| `a_ℓ = C_j (√(nℓ) + n)`, `C_j` | `jointRow n ℓ = ⌈C_j (√(nℓ) + n)⌉₊`, `Cj` (`= 32`) |
| `joint_row_tail` (`[L9]`) | `joint_row_tail` (any set of at most `ℓ` sites, hence every padded dyadic interval) |
| `mass (event)` | `finalExp P VA VB ψ (projection)` |
| sector "first row `≤ a`" ("first column `≤ a`") | `(slotFamily R g hg).sectorProj false a sites` (`true`) |

## Conventions

As in `LAppExceptionalA`: a list is a label field `g s` at each slot, `n = |W|` is the dimension
of a site (`n = 2^k` for the fresh lists, `N = n² = 4^k` for the joint list), the weights of the
freshness hypotheses are `z / n` (`z = p` for successful returns, `z = 1` outward), and every bound
holds for every pair of isometric boxes, times `‖ψ‖² = Σ_x ‖ψ x‖ ^ 2`.
The thresholds are natural numbers: `Cr * n` (`C` list), `Cr * m / n` (`P` list, natural
division; `m ≥ n²` bounds the number of sites, e.g. the scheduled slots of the box) and
`jointRow n ℓ`.  The sector of first row (column) `≤ a` is
`sectorProj t a = nullProj (Nsym t (a + 1))`, so a tail for it is `[L8]` at `a + 1`.

## Main statements

* `exceptional_mass_le` (`[L8]`, `eq:rows`): fresh lists (`IsFresh` of weight `z / n` at every
  site), both twists `t`: `finalExp (1 - nullProj N_a) ≤ (e² m z (n + a)/(n a²))^a ‖ψ‖²` with
  `m = |sites|` (`a = 0` included: the bound is `‖ψ‖²`).
* `exceptional_mass_le_of_effect`: the same bound for the first rows of lists with a fresh leg
  (`EffectLE` of weight `z / N`, `N = |W|`), through Harrow's resolution of the symmetrizer and
  `product_marginal_le`.
* `rowC_tail`, `rowP_tail`, `typical_rows`: the consequences of `[L8]` in the first setting
  (`m z ≤ n²`; outward lists of `≤ m` sites with `n² ≤ m`); the exceptional masses are at most
  `(1/2)^(Cr n + 1)` each and `(1/2)^(Cr n)` together.
* `successes_le` (`[L8]`(5)): if at each slot of `T` the tag has effect at most `zI` and
  `|T| z ≤ μ`, at least `2μ` present tags have mass at most `exp(-μ/3)`.
* `joint_row_tail` (`[L9]`, `eq:jointrow`): for a list with a fresh leg of weight `1/n` on sites
  of dimension `n²`, at most `ℓ ≤ 2 n³` sites: first row `≤ jointRow n ℓ` except on mass
  `(1/2)^(jointRow n ℓ + 1)`.

## Numerics

`e² < 7.39`.  With `A` the size of the symmetrizers in `[L8]` and `r` the ratio
`e² m z (n + A)/(n A²)`, the bound is `r^A ≤ (1/2)^A` once `0 ≤ r ≤ 1/2`.
* `rowC_tail`: `A = Cr n + 1`, `m z ≤ n²`: `r ≤ e² (n²/A² + n/A) ≤ e² (1/Cr² + 1/Cr) < 0.24`.
* `rowP_tail`: `A = Cr m / n + 1 > Cr m / n`, `|sites| ≤ m`, `n² ≤ m`, `z = 1`:
  `r ≤ e² (m/A² + m/(nA)) ≤ e² (n²/(Cr² m) + 1/Cr) < 0.24`; and `Cr m / n ≥ Cr n`.
* `joint_row_tail`: `exceptional_mass_le_of_effect` with `N = n²`, `z = n`,
  `A = jointRow n ℓ + 1 > Cj (√(nℓ) + n)`: `r ≤ e² (ℓ n/A² + ℓ/(n A)) ≤ e² (1/Cj² + √(ℓ/n³)/Cj)
  ≤ e² (1/Cj² + √2/Cj) < 0.34`.
* `n = 0` (sites of an empty type) is trivial: no field is ever present, `N_A = 0` for `A ≥ 1`.

## Proof routes

* `exceptional_mass_le`: `one_sub_kerProj_le` with `finalExp_mono`; `Nsym_def` with
  `finalExp_sum`; each summand `symProjAt t T = (lensOn T).op (symMat t)` (`symMat_posSemidef`)
  is bounded by `fresh_marginal_le` (`|T| = a`); the traces `trace_symMat_false`
  (`C(a + n - 1, a)`) and `trace_symMat_true` (`C(n, a) ≤ C(n + a - 1, a)` for `a ≥ 1`,
  `Nat.choose_le_choose`); `Finset.card_powersetCard`; `choose_mul_choose_le`.
* `exceptional_mass_le_of_effect`: as above, but each `Π^sym_T` is resolved into an average of
  `(|φ⟩⟨φ|)^{⊗a}` over unit vectors (`symMat_false_submatrix_tensorPowerEquiv` and QIT
  `unitaryTwirl_mul_symmetricProjectionMatrix_eq_trace_smul_choose`: the twirl of
  `(|e⟩⟨e|)^{⊗a}` is `Π^sym / C(a + N - 1, a)`); `product_marginal_le` with `Y s = |φ⟩⟨φ|`
  bounds each tensor power by `(z/N)^a ‖ψ‖²`; integrate entrywise (`finalExp` is linear in the
  test).
* `typical_rows`: `finalExp_one_sub_mul_le` (`sectorProj_isHermitian`, `sectorProj_mul_self`),
  `rowC_tail`, `rowP_tail`, `(1/2)^(c+1) + (1/2)^(c+1) = (1/2)^c`.
* `successes_le`: the presence string `(1_{g s present at s})_{s ∈ T}` is a classical record of
  the output (environment registers are never touched after their call); its law is a
  `Records` law (`LAppFreedmanA`) whose conditional presence probabilities are at most `z`
  (`hT`, and the positivity argument of `product_marginal_le` with the presence projectors
  `(lens s).op 1`); then `Records.count_mul_tail` with `η = 1`.  Alternatively, an operator MGF
  induction over the slots and Markov's inequality.
* `rowC_tail`, `rowP_tail`, `joint_row_tail`: `exceptional_mass_le` (resp.
  `exceptional_mass_le_of_effect`) at `A`, `one_sub_sectorProj_le`, and the numerics above;
  `le_jointRow`.

## Use by the consumers

* `LAppChangeOps` (`[L10]`(2)): the typical sectors `sectorProj t (Cr * n)` (`C` list) and
  `sectorProj t (Cr * m / n)` (`P` list), whose insertion maps have `‖V‖² ≤ 1 + Cr` and
  `≤ 1 + Cr m / n²` by `PortBound`.
* `LAppOrderedMass` (`[L11]`), `LAppMeanLow`, `LAppDyadic`: the exceptional masses
  `rowC_tail`, `rowP_tail`, `typical_rows`, `successes_le`, and `joint_row_tail` for every
  (padded) dyadic interval (`jointRow_lt` for `a_ℓ / N`).
* `LAppFixedMiddle` (`[X2]`): `exceptional_mass_le` for both twists with `z = 1`.
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

namespace LAppExceptionalAux

theorem exp_two_lt : Real.exp 2 < 7.5 := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith

theorem trace_symMat_le_choose {κ V : Type*} [Fintype κ] [DecidableEq κ] [Fintype V]
    [DecidableEq V] (t : Bool) {a n : ℕ} (hκ : Fintype.card κ = a) (hV : Fintype.card V = n) :
    (SiteFamily.symMat (κ := κ) (V := V) t).trace.re ≤ ((n + a - 1).choose a : ℝ) := by
  cases t
  · rw [SiteFamily.trace_symMat_false, hκ, hV, add_comm a n]
    simp
  · rw [SiteFamily.trace_symMat_true, hκ, hV]
    simp only [Complex.natCast_re]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · exact_mod_cast Nat.choose_le_choose a (by omega : n ≤ n + a - 1)

section Twirl
open scoped Matrix.Norms.L2Operator

local instance twirlCMatrixContinuousENorm {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ContinuousENorm (CMatrix ι) :=
  SeminormedAddGroup.toContinuousENorm

/-- Continuous linear map extracting one entry of a complex matrix. -/
def entryCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) : CMatrix ι →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Harrow's resolution of the symmetric projection matrix (QIT `UnitaryTwirl`):
for nonempty `W` of cardinality `N`, `Π^{sym}_a = C(N + a - 1, a) ∫_U (|φ_U⟩⟨φ_U|)^{⊗a} dU`,
entrywise, where `φ_U` is a fixed column of `U`. -/
theorem symmetricProjectionMatrix_eq_choose_mul_integral {W : Type} [Fintype W] [DecidableEq W]
    [Nonempty W] {N : ℕ} (hN : Fintype.card W = N) (a : ℕ) (x y : TensorPower W a) :
    let w₀ : W := Classical.arbitrary W
    let YU : Matrix.unitaryGroup W ℂ → CMatrix W := fun U =>
      Matrix.of fun w w' => (U : CMatrix W) w w₀ * star ((U : CMatrix W) w' w₀)
    QIT.symmetricProjectionMatrix (a := W) a x y =
      ((N + a - 1).choose a : ℂ) *
        ∫ U : Matrix.unitaryGroup W ℂ,
          (∏ i : Fin a, YU U (QIT.tensorPowerEquiv a x i) (QIT.tensorPowerEquiv a y i))
          ∂QIT.unitaryHaarMeasure (a := W) := by
  classical
  intro w₀ YU
  let x₀ : TensorPower W a := (QIT.tensorPowerEquiv a).symm fun _ => w₀
  let A₀ : CMatrix (TensorPower W a) := Matrix.of fun u v => if u = x₀ ∧ v = x₀ then 1 else 0
  let P : CMatrix (TensorPower W a) := QIT.symmetricProjectionMatrix (a := W) a
  let μ := QIT.unitaryHaarMeasure (a := W)
  have hperm_fix : ∀ σ : Equiv.Perm (Fin a), QIT.permEquiv (a := W) a σ x₀ = x₀ := by
    intro σ
    apply (QIT.tensorPowerEquiv a).injective
    funext i
    rw [QIT.tensorPowerEquiv_permEquiv]
    simp [x₀]
  have hP_x₀ : ∀ v : TensorPower W a, P x₀ v = if x₀ = v then 1 else 0 := by
    intro v
    change QIT.symmetricProjectionMatrix (a := W) a x₀ v = _
    rw [QIT.symmetricProjectionMatrix_eq_perm_average]
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, QIT.permutationMatrix,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq, hperm_fix, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_ne : (Fintype.card (Equiv.Perm (Fin a)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    by_cases hv : x₀ = v
    · simp [hv, hcard_ne]
    · simp [hv]
  have hA₀P : A₀ * P = A₀ := by
    ext u v
    rw [Matrix.mul_apply, Finset.sum_eq_single x₀]
    · simp only [A₀, Matrix.of_apply, and_true, hP_x₀]
      by_cases hu : u = x₀ <;> by_cases hv : v = x₀ <;> simp [hu, hv, eq_comm]
    · intro k _ hk; simp [A₀, hk]
    · intro h; exact absurd (Finset.mem_univ x₀) h
  have hPA₀_trace : (P * A₀).trace = 1 := by
    rw [Matrix.trace, Finset.sum_eq_single x₀]
    · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single x₀]
      · simp [A₀, hP_x₀]
      · intro k _ hk; simp [A₀, hk]
      · intro h; exact absurd (Finset.mem_univ x₀) h
    · intro u _ hu
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by simp [A₀, hu]
    · intro h; exact absurd (Finset.mem_univ x₀) h
  have hint_eq : ∀ (U : Matrix.unitaryGroup W ℂ) (u v : TensorPower W a),
      QIT.unitaryTwirlIntegrand (a := W) a A₀ U u v =
        ∏ i : Fin a, YU U (QIT.tensorPowerEquiv a u i) (QIT.tensorPowerEquiv a v i) := by
    intro U u v
    rw [QIT.unitaryTwirlIntegrand, Matrix.mul_apply, Finset.sum_eq_single x₀]
    · rw [Matrix.mul_apply, Finset.sum_eq_single x₀]
      · simp only [A₀, Matrix.of_apply, and_self, ↓reduceIte, mul_one, Matrix.star_apply,
          QIT.unitaryTensorPowerMatrix_apply_eq_fin_prod]
        rw [star_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [YU, x₀]
      · intro k _ hk; simp [A₀, hk]
      · intro h; exact absurd (Finset.mem_univ x₀) h
    · intro k _ hk
      have h0 : (QIT.unitaryTensorPowerMatrix U a : CMatrix _) * A₀ =
          Matrix.of fun p q => if q = x₀ then (QIT.unitaryTensorPowerMatrix U a : CMatrix _) p x₀
            else 0 := by
        ext p q
        rw [Matrix.mul_apply, Finset.sum_eq_single x₀]
        · simp [A₀]
        · intro r _ hr; simp [A₀, hr]
        · intro h; exact absurd (Finset.mem_univ x₀) h
      rw [h0, Matrix.of_apply, if_neg hk, zero_mul]
    · intro h; exact absurd (Finset.mem_univ x₀) h
  have htw_mul : QIT.unitaryTwirl (a := W) a A₀ * P = QIT.unitaryTwirl (a := W) a A₀ := by
    have hf : MeasureTheory.Integrable (QIT.unitaryTwirlIntegrand (a := W) a A₀) μ :=
      (QIT.unitaryTwirl_integrand_continuous (a := W) a A₀).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    ext u v
    have hmul_P : ∀ U : Matrix.unitaryGroup W ℂ,
        QIT.unitaryTwirlIntegrand (a := W) a A₀ U * P =
          QIT.unitaryTwirlIntegrand (a := W) a A₀ U := by
      intro U
      have hcomm : star (QIT.unitaryTensorPowerMatrix U a : CMatrix _) * P =
          P * star (QIT.unitaryTensorPowerMatrix U a : CMatrix _) := by
        rw [Matrix.star_eq_conjTranspose, QIT.unitaryTensorPowerMatrix_conjTranspose]
        exact (QIT.symmetricProjectionMatrix_mul_unitaryTensorPowerMatrix U⁻¹ a).symm
      rw [QIT.unitaryTwirlIntegrand, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc _ P,
        Matrix.mul_assoc _ A₀ P, hA₀P]
    have hcentry : ∀ (p q : TensorPower W a),
        QIT.unitaryTwirl (a := W) a A₀ p q =
          ∫ U : Matrix.unitaryGroup W ℂ, QIT.unitaryTwirlIntegrand (a := W) a A₀ U p q ∂μ :=
      fun p q => by simpa [entryCLM, QIT.unitaryTwirl] using
        ((entryCLM p q).integral_comp_comm hf).symm
    have hientry : ∀ (p q : TensorPower W a),
        MeasureTheory.Integrable (fun U => QIT.unitaryTwirlIntegrand (a := W) a A₀ U p q) μ :=
      fun p q => (entryCLM p q).integrable_comp hf
    rw [Matrix.mul_apply, hcentry u v]
    simp_rw [hcentry u _]
    rw [Finset.sum_congr rfl fun k _ => (MeasureTheory.integral_mul_const _ _).symm,
      ← MeasureTheory.integral_finsetSum _ fun k _ => (hientry u k).mul_const _]
    congr 1; funext U
    change (QIT.unitaryTwirlIntegrand (a := W) a A₀ U * P) u v = _
    rw [hmul_P U]
  have hschur := QIT.unitaryTwirl_mul_symmetricProjectionMatrix_eq_trace_smul_choose (a := W) a A₀
  rw [htw_mul, hPA₀_trace, show a + Fintype.card W - 1 = N + a - 1 by rw [hN, add_comm]] at hschur
  have hne : ((N + a - 1).choose a : ℂ) ≠ 0 := by
    have hpos : 0 < (N + a - 1).choose a := by
      have hNpos : 0 < N := hN ▸ Fintype.card_pos
      exact Nat.choose_pos (by omega)
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hP_eq : P = ((N + a - 1).choose a : ℂ) • QIT.unitaryTwirl (a := W) a A₀ := by
    rw [hschur, smul_smul, one_div, mul_inv_cancel₀ hne, one_smul]
  have hf : MeasureTheory.Integrable (QIT.unitaryTwirlIntegrand (a := W) a A₀) μ :=
    (QIT.unitaryTwirl_integrand_continuous (a := W) a A₀).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hxy := congrFun (congrFun hP_eq x) y
  rw [Matrix.smul_apply, smul_eq_mul] at hxy
  rw [show QIT.unitaryTwirl (a := W) a A₀ x y =
      ∫ U : Matrix.unitaryGroup W ℂ, QIT.unitaryTwirlIntegrand (a := W) a A₀ U x y ∂μ by
    simpa [entryCLM, QIT.unitaryTwirl] using ((entryCLM x y).integral_comp_comm hf).symm] at hxy
  rw [show QIT.symmetricProjectionMatrix (a := W) a x y = P x y from rfl, hxy]
  congr 1
  congr 1
  funext U
  exact hint_eq U x y

end Twirl

theorem column_rankOne_posSemidef {W : Type} [Fintype W] [DecidableEq W]
    (U : Matrix.unitaryGroup W ℂ) (w₀ : W) :
    (Matrix.of fun w w' : W => (U : CMatrix W) w w₀ * star ((U : CMatrix W) w' w₀)).PosSemidef := by
  let B : CMatrix W := Matrix.of fun i j => if i = w₀ then star ((U : CMatrix W) j w₀) else 0
  have heq : (Matrix.of fun w w' : W => (U : CMatrix W) w w₀ * star ((U : CMatrix W) w' w₀)) =
      Bᴴ * B := by
    ext w w'
    rw [Matrix.mul_apply, Finset.sum_eq_single w₀]
    · simp [B]
    · intro i _ hi; simp [B, hi]
    · intro h; exact absurd (Finset.mem_univ w₀) h
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self B

theorem column_rankOne_trace {W : Type} [Fintype W] [DecidableEq W]
    (U : Matrix.unitaryGroup W ℂ) (w₀ : W) :
    (Matrix.of fun w w' : W => (U : CMatrix W) w w₀ * star ((U : CMatrix W) w' w₀)).trace = 1 := by
  have hunit := Matrix.mem_unitaryGroup_iff'.mp U.2
  have h := congrFun (congrFun hunit w₀) w₀
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  rw [Matrix.trace]
  simpa [mul_comm] using h

theorem symMat_false_eq_choose_mul_integral {T W : Type} [Fintype T] [DecidableEq T]
    [Fintype W] [DecidableEq W] [Nonempty W] {a N : ℕ} (hT : Fintype.card T = a)
    (hN : Fintype.card W = N) (x y : T → W) :
    let w₀ : W := Classical.arbitrary W
    let YU : Matrix.unitaryGroup W ℂ → CMatrix W := fun U =>
      Matrix.of fun w w' => (U : CMatrix W) w w₀ * star ((U : CMatrix W) w' w₀)
    SiteFamily.symMat (κ := T) (V := W) false x y =
      ((N + a - 1).choose a : ℂ) *
        ∫ U : Matrix.unitaryGroup W ℂ, piKron (fun _ : T => YU U) x y
          ∂QIT.unitaryHaarMeasure (a := W) := by
  intro w₀ YU
  let eT : Fin a ≃ T := (Fintype.equivFinOfCardEq hT).symm
  let eW : (Fin a → W) ≃ (T → W) := Equiv.arrowCongr eT (Equiv.refl W)
  let e : TensorPower W a ≃ (T → W) := (QIT.tensorPowerEquiv a).trans eW
  have hsub : (SiteFamily.symMat (κ := T) (V := W) false).submatrix eW eW =
      SiteFamily.symMat (κ := Fin a) (V := W) false := by
    ext u v
    simp only [Matrix.submatrix_apply, SiteFamily.symMat, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, SiteFamily.twist_false, one_smul, Fintype.card_fin, hT]
    congr 1
    refine Fintype.sum_equiv eT.permCongr.symm _ _ fun σ => ?_
    rw [SiteFamily.wordMat_apply, SiteFamily.wordMat_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h; funext i
      have := congrFun h (eT i)
      simpa [eW, Equiv.arrowCongr_apply, Equiv.permCongr_symm] using this
    · intro h; funext j
      have := congrFun h (eT.symm j)
      simpa [eW, Equiv.arrowCongr_apply, Equiv.permCongr_symm] using this
  have hsym : SiteFamily.symMat (κ := T) (V := W) false x y =
      QIT.symmetricProjectionMatrix (a := W) a (e.symm x) (e.symm y) := by
    rw [← SiteFamily.symMat_false_submatrix_tensorPowerEquiv (V := W) a, ← hsub]
    simp [Matrix.submatrix_apply, e]
  rw [hsym, symmetricProjectionMatrix_eq_choose_mul_integral hN a]
  congr 1; congr 1; funext U
  rw [piKron_apply]
  refine (Fintype.prod_equiv eT
    (fun i : Fin a => YU U (QIT.tensorPowerEquiv a (e.symm x) i)
      (QIT.tensorPowerEquiv a (e.symm y) i))
    (fun t : T => YU U (x t) (y t)) fun i => ?_)
  have hx : QIT.tensorPowerEquiv a (e.symm x) i = x (eT i) := by
    have := congrFun (e.apply_symm_apply x) (eT i)
    simp [e, eW, Equiv.arrowCongr_apply] at this ⊢
  have hy : QIT.tensorPowerEquiv a (e.symm y) i = y (eT i) := by
    have := congrFun (e.apply_symm_apply y) (eT i)
    simp [e, eW, Equiv.arrowCongr_apply] at this ⊢
  dsimp only
  rw [hx, hy]

/-- Diagonal MGF matrix for the presence count of slots `j ∈ T` with `j < k`. -/
def mgfDiag {L : ℕ} {R Lab W : Type*} [DecidableEq R] [DecidableEq Lab]
    (g : Fin L → TC.Lens Lab W) (T : Finset (Fin L)) (s : ℝ) (k : ℕ) :
    CMatrix (R × TC.Env L Lab) :=
  Matrix.diagonal fun q =>
    ∏ j ∈ T.filter (fun j : Fin L => j.val < k),
      if ((q.2 j).bind (g j).get).isSome then (Real.exp s : ℂ) else 1

theorem mgfDiag_posSemidef {L : ℕ} {R Lab W : Type*} [Fintype R] [DecidableEq R]
    [Fintype Lab] [DecidableEq Lab]
    (g : Fin L → TC.Lens Lab W) (T : Finset (Fin L)) (s : ℝ) (k : ℕ) :
    (mgfDiag (R := R) g T s k).PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun q => ?_
  have hprod : (∏ j ∈ T.filter (fun j : Fin L => j.val < k),
      if ((q.2 j).bind (g j).get).isSome then (Real.exp s : ℂ) else 1) =
      ((∏ j ∈ T.filter (fun j : Fin L => j.val < k),
        if ((q.2 j).bind (g j).get).isSome then Real.exp s else (1 : ℝ) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
  rw [hprod]
  exact Complex.nonneg_iff.mpr
    ⟨Finset.prod_nonneg fun j _ => by split_ifs; exact (Real.exp_pos s).le; exact zero_le_one, rfl⟩

theorem suppLT_mgfDiag {L : ℕ} {R Lab W : Type} [DecidableEq R] [DecidableEq Lab]
    (g : Fin L → TC.Lens Lab W) (T : Finset (Fin L)) (s : ℝ) (k : ℕ) :
    LC.SuppLT k (mgfDiag (R := R) g T s k) := by
  intro r r' κ κ'
  have hval : (∏ j ∈ T.filter (fun j : Fin L => j.val < k),
        if ((LC.cutEnv k κ j).bind (g j).get).isSome then (Real.exp s : ℂ) else 1) =
      ∏ j ∈ T.filter (fun j : Fin L => j.val < k),
        if ((κ j).bind (g j).get).isSome then (Real.exp s : ℂ) else 1 := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [LC.cutEnv_apply, if_pos (Finset.mem_filter.mp hj).2]
  simp only [mgfDiag, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases h : ∀ j : Fin L, k ≤ (j : ℕ) → κ j = κ' j
  · rw [if_pos h]
    have heq : κ = κ' ↔ LC.cutEnv k κ = LC.cutEnv k κ' := by
      constructor
      · rintro rfl; rfl
      · intro hc; funext j
        by_cases hj : (j : ℕ) < k
        · simpa [LC.cutEnv_apply, hj] using congrFun hc j
        · exact h j (not_lt.mp hj)
    simp only [heq, hval]
  · rw [if_neg h, if_neg]
    rintro ⟨_, rfl⟩
    exact h fun _ _ => rfl

theorem slotLens_op_one {L : ℕ} {R Lab W : Type*} [DecidableEq R] [DecidableEq Lab] [DecidableEq W]
    (f : TC.Lens Lab W) (hf : f.Lawful) (j : Fin L) :
    (TC.Lens.pi j f.option).snd.op (1 : Matrix W W ℂ) =
      Matrix.diagonal fun q : R × TC.Env L Lab =>
        if ((q.2 j).bind f.get).isSome then (1 : ℂ) else 0 := by
  have hl : ((TC.Lens.pi j f.option).snd (α := R)).Lawful := (hf.option.pi j).snd
  ext q q'
  rw [TC.Lens.op_apply, Matrix.diagonal_apply]
  cases h1 : ((TC.Lens.pi j f.option).snd).get q with
  | none =>
    rw [TC.Lens.link_of_get_left_eq_none h1, Option.elim_none]
    have hnone : ((q.2 j).bind f.get).isSome = false := by
      change (f.option.get (q.2 j)).isSome = false
      have : f.option.get (q.2 j) = none := h1
      rw [this]; rfl
    by_cases hqq : q = q'
    · subst hqq; rw [if_pos rfl, if_neg (by simp [hnone])]
    · rw [if_neg hqq]
  | some v =>
    have hsome : ((q.2 j).bind f.get).isSome = true := by
      change (f.option.get (q.2 j)).isSome = true
      have : f.option.get (q.2 j) = some v := h1
      rw [this]; rfl
    by_cases hqq : q = q'
    · subst hqq
      rw [if_pos rfl, if_pos (by simp [hsome]),
        (TC.Lens.link_eq_some_iff hl).mpr ⟨h1, hl.set_get q v h1⟩]
      simp
    · rw [if_neg hqq]
      cases hlk : ((TC.Lens.pi j f.option).snd).link q q' with
      | none => rfl
      | some p =>
        obtain ⟨hp1, hset⟩ := (TC.Lens.link_eq_some_iff hl).mp hlk
        have hv : p.1 = v := Option.some.inj (hp1.symm.trans h1)
        subst hv
        rw [Option.elim_some, Matrix.one_apply]
        by_cases hp : p.1 = p.2
        · exfalso; apply hqq; rw [← hset, ← hp, hl.set_get q p.1 h1]
        · exact if_neg hp

theorem lift_sum {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out]
    [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type} {ι : Type*} (s : Finset ι)
    (X : ι → CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    LC.lift P (∑ i ∈ s, X i) = ∑ i ∈ s, LC.lift P (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LC.lift]
  | insert a s ha ih => rw [Finset.sum_insert ha, LC.lift_add, ih, Finset.sum_insert ha]

end LAppExceptionalAux

/-! ### Constants and counts -/

/-- The absolute row constant `C_r` of `[L8]`: `e² (1/C_r² + 1/C_r) ≤ 1/2`. -/
def Cr : ℕ := 32

theorem Cr_eq : Cr = 32 := rfl

/-- The absolute constant `C_j` of `eq:jointrow`: `e² (1/C_j² + √2/C_j) ≤ 1/2`. -/
def Cj : ℕ := 32

theorem Cj_eq : Cj = 32 := rfl

/-- `a_ℓ = ⌈C_j (√(nℓ) + n)⌉`: the first-row bound of the joint list on an interval of length
`ℓ` (`eq:jointrow`). -/
def jointRow (n ℓ : ℕ) : ℕ :=
  ⌈(Cj : ℝ) * (Real.sqrt ((n : ℝ) * ℓ) + n)⌉₊

theorem le_jointRow (n ℓ : ℕ) : (Cj : ℝ) * (Real.sqrt ((n : ℝ) * ℓ) + n) ≤ jointRow n ℓ :=
  Nat.le_ceil _

theorem jointRow_lt (n ℓ : ℕ) :
    (jointRow n ℓ : ℝ) < (Cj : ℝ) * (Real.sqrt ((n : ℝ) * ℓ) + n) + 1 :=
  Nat.ceil_lt_add_one (by positivity)

/-- The number of slots `s ∈ T` whose label carries the field `g s` (for the return field: the
successful returns among the slots `T`). -/
def presentCount {L : ℕ} {Lab W : Type*} (g : Fin L → TC.Lens Lab W) (T : Finset (Fin L))
    (e : TC.Env L Lab) : ℕ :=
  (T.filter fun s => ((e s).bind (g s).get).isSome).card

/-! ### Exceptional masses -/

section Exceptional

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
  (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)

/-- **`[L8]` Exceptional mass (`eq:rows`).**  For a fresh list (the fields `g s` are fresh with
weight `z / n`, `n = |W|`, at every site) of `m = |sites|` sites, the mass outside the sector of
first row (`t = false`) or first column (`t = true`) `< a` is at most
`C(m,a) C(n+a-1,a) (z/n)^a ≤ (e² m z (n + a)/(n a²))^a`. -/
theorem exceptional_mass_le (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {W : Type} [Fintype W]
    [DecidableEq W] (g : Fin P.L → TC.Lens (LA ⊕ LB) W) (hg : ∀ s, (g s).Lawful) {n : ℕ}
    (hn : Fintype.card W = n) {z : ℝ} (hz : 0 ≤ z) (sites : Finset (Fin P.L))
    (hfresh : ∀ s ∈ sites,
      IsFresh (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (g s) (z / n))
    (t : Bool) (a : ℕ) (ψ : In × R → ℂ) :
    finalExp P VA VB ψ (1 - nullProj ((slotFamily R g hg).Nsym t a sites)) ≤
      (Real.exp 2 * sites.card * z * (n + a) / (n * a ^ 2)) ^ a * ∑ x, ‖ψ x‖ ^ 2 := by
  let F := slotFamily R g hg
  have hnorm : 0 ≤ ∑ x, ‖ψ x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw : 0 ≤ z / (n : ℝ) := div_nonneg hz (Nat.cast_nonneg n)
  calc finalExp P VA VB ψ (1 - nullProj (F.Nsym t a sites))
      ≤ finalExp P VA VB ψ (F.Nsym t a sites) :=
        finalExp_mono P VA VB ψ (F.one_sub_kerProj_le t a sites)
    _ = ∑ T ∈ sites.powersetCard a, finalExp P VA VB ψ (F.symProjAt t T) := by
        rw [F.Nsym_def, finalExp_sum]
    _ ≤ ∑ _T ∈ sites.powersetCard a,
          (z / n) ^ a * ((n + a - 1).choose a : ℝ) * ∑ x, ‖ψ x‖ ^ 2 := by
        refine Finset.sum_le_sum fun T hT => ?_
        obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
        have hf := fresh_marginal_le P VA VB hA hB g hg hw T
          (fun s hs => hfresh s (hTsub hs)) (SiteFamily.symMat_posSemidef (κ := T) (V := W) t) ψ
        rw [hTcard] at hf
        refine hf.trans ?_
        have htr := LAppExceptionalAux.trace_symMat_le_choose (κ := T) (V := W) t
          (by rw [Fintype.card_coe, hTcard]) hn
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htr (pow_nonneg hw a)) hnorm
    _ = (sites.card.choose a : ℝ) * ((n + a - 1).choose a : ℝ) * (z / n) ^ a *
          ∑ x, ‖ψ x‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        ring
    _ ≤ (Real.exp 2 * sites.card * z * (n + a) / (n * a ^ 2)) ^ a * ∑ x, ‖ψ x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (choose_mul_choose_le sites.card n a hz) hnorm

/-- **`[L8]` for lists with a fresh leg** (first rows; the joint list of `eq:jointrow`): if the
fields have a fresh leg with weight `z / N`, `N = |W|` (`EffectLE`), the mass outside the
sector of first row `< a` is at most `C(m,a) C(N+a-1,a) (z/N)^a ≤ (e² m z (N + a)/(N a²))^a`
(Harrow's resolution of the symmetrizer and chronological testing). -/
theorem exceptional_mass_le_of_effect (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {W : Type}
    [Fintype W] [DecidableEq W] (g : Fin P.L → TC.Lens (LA ⊕ LB) W) (hg : ∀ s, (g s).Lawful)
    {N : ℕ} (hN : Fintype.card W = N) {z : ℝ} (hz : 0 ≤ z) (sites : Finset (Fin P.L))
    (heff : ∀ s ∈ sites,
      EffectLE (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (g s) (z / N))
    (a : ℕ) (ψ : In × R → ℂ) :
    finalExp P VA VB ψ (1 - nullProj ((slotFamily R g hg).Nsym false a sites)) ≤
      (Real.exp 2 * sites.card * z * (N + a) / (N * a ^ 2)) ^ a * ∑ x, ‖ψ x‖ ^ 2 := by
  let F := slotFamily R g hg
  have hnorm : 0 ≤ ∑ x, ‖ψ x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw : 0 ≤ z / (N : ℝ) := div_nonneg hz (Nat.cast_nonneg N)
  calc finalExp P VA VB ψ (1 - nullProj (F.Nsym false a sites))
      ≤ finalExp P VA VB ψ (F.Nsym false a sites) :=
        finalExp_mono P VA VB ψ (F.one_sub_kerProj_le false a sites)
    _ = ∑ T ∈ sites.powersetCard a, finalExp P VA VB ψ (F.symProjAt false T) := by
        rw [F.Nsym_def, finalExp_sum]
    _ ≤ ∑ _T ∈ sites.powersetCard a,
          (z / N) ^ a * ((N + a - 1).choose a : ℝ) * ∑ x, ‖ψ x‖ ^ 2 := by
        refine Finset.sum_le_sum fun T hT => ?_
        obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
        cases isEmpty_or_nonempty W with
        | inl hW =>
          rcases Nat.eq_zero_or_pos a with rfl | hapos
          · have hTe : T = ∅ := Finset.card_eq_zero.mp hTcard
            subst hTe
            rw [F.symProjAt_empty, finalExp_one P VA VB hA hB]
            simp
          · have hne : T.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨s, hs⟩ := hne
            have hzero : F.symProjAt false T = 0 := by
              change (F.lensOn T).op (SiteFamily.symMat false) = 0
              ext q q'
              rw [TC.Lens.op_apply, Matrix.zero_apply]
              have hnone : (F.lensOn T).get q = none := by
                cases hgq : (F.lensOn T).get q with
                | none => rfl
                | some f => exact isEmptyElim (f ⟨s, hs⟩)
              rw [TC.Lens.link_of_get_left_eq_none hnone, Option.elim_none]
            rw [hzero, show finalExp P VA VB ψ 0 = 0 by simp [finalExp, LC.lift]]
            exact mul_nonneg (mul_nonneg (pow_nonneg hw a) (Nat.cast_nonneg _)) hnorm
        | inr hW =>
          let w₀ : W := Classical.arbitrary W
          let YU : Matrix.unitaryGroup W ℂ → CMatrix W := fun U =>
            Matrix.of fun w w' => (U : CMatrix W) w w₀ * star ((U : CMatrix W) w' w₀)
          let μ := QIT.unitaryHaarMeasure (a := W)
          let E : (T → W) → (T → W) → CMatrix (T → W) := fun u v =>
            Matrix.of fun u' v' => if u' = u ∧ v' = v then (1 : ℂ) else 0
          let c : (T → W) → (T → W) → ℂ := fun u v =>
            star (LC.final P VA VB ψ) ⬝ᵥ
              (LC.lift P ((F.lensOn T).op (E u v)) *ᵥ LC.final P VA VB ψ)
          have hlin : ∀ M : CMatrix (T → W),
              finalExp P VA VB ψ ((F.lensOn T).op M) =
                (∑ u : T → W, ∑ v : T → W, M u v * c u v).re := by
            intro M
            have hM : M = ∑ u : T → W, ∑ v : T → W, M u v • E u v := by
              ext u' v'
              simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply]
              rw [Finset.sum_eq_single u']
              · rw [Finset.sum_eq_single v']
                · simp
                · intro v _ hv; simp [hv.symm]
                · intro h; exact absurd (Finset.mem_univ v') h
              · intro u _ hu; exact Finset.sum_eq_zero fun v _ => by simp [hu.symm]
              · intro h; exact absurd (Finset.mem_univ u') h
            conv_lhs => rw [hM]
            unfold finalExp
            simp only [TC.Lens.op_sum, TC.Lens.op_smul, LAppExceptionalAux.lift_sum, LC.lift_smul,
              Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul,
              c]
          have hcont_Y : ∀ u v : T → W,
              Continuous fun U : Matrix.unitaryGroup W ℂ => piKron (fun _ : T => YU U) u v := by
            intro u v
            have : (fun U : Matrix.unitaryGroup W ℂ => piKron (fun _ : T => YU U) u v) =
                fun U : Matrix.unitaryGroup W ℂ =>
                  ∏ t : T, (U : CMatrix W) (u t) w₀ * star ((U : CMatrix W) (v t) w₀) :=
              funext fun U => rfl
            rw [this]
            have hcU : ∀ w : W, Continuous fun U : Matrix.unitaryGroup W ℂ =>
                (U : CMatrix W) w w₀ := fun w =>
              (continuous_apply w₀).comp ((continuous_apply w).comp
                (continuous_subtype_val :
                  Continuous fun U : Matrix.unitaryGroup W ℂ => (U : CMatrix W)))
            refine continuous_finsetProd _ fun t _ =>
              (hcU (u t)).mul (continuous_star.comp (hcU (v t)))
          have hint_Y : ∀ u v : T → W,
              MeasureTheory.Integrable (fun U : Matrix.unitaryGroup W ℂ =>
                piKron (fun _ : T => YU U) u v * c u v) μ := fun u v =>
            ((hcont_Y u v).mul continuous_const).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have heq_int : finalExp P VA VB ψ (F.symProjAt false T) =
              ((N + a - 1).choose a : ℝ) *
                ∫ U : Matrix.unitaryGroup W ℂ,
                  finalExp P VA VB ψ ((F.lensOn T).op (piKron fun _ : T => YU U)) ∂μ := by
            change finalExp P VA VB ψ ((F.lensOn T).op (SiteFamily.symMat false)) = _
            rw [hlin]
            have hsym_eq : ∀ u v : T → W, SiteFamily.symMat (κ := T) (V := W) false u v * c u v =
                ((N + a - 1).choose a : ℂ) *
                  ∫ U : Matrix.unitaryGroup W ℂ,
                    piKron (fun _ : T => YU U) u v * c u v ∂μ := by
              intro u v
              rw [LAppExceptionalAux.symMat_false_eq_choose_mul_integral
                  (by rw [Fintype.card_coe, hTcard]) hN u v,
                mul_assoc, ← MeasureTheory.integral_mul_const]
            simp_rw [hsym_eq, ← Finset.mul_sum]
            rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
            congr 1
            have hsum_eq : ∑ u : T → W, ∑ v : T → W,
                  ∫ U : Matrix.unitaryGroup W ℂ, piKron (fun _ : T => YU U) u v * c u v ∂μ =
                ∫ U : Matrix.unitaryGroup W ℂ,
                  ∑ u : T → W, ∑ v : T → W, piKron (fun _ : T => YU U) u v * c u v ∂μ := by
              simp_rw [← MeasureTheory.integral_finsetSum _ fun v _ => hint_Y _ v]
              exact (MeasureTheory.integral_finsetSum _ fun u _ =>
                MeasureTheory.integrable_finsetSum _ fun v _ => hint_Y u v).symm
            rw [hsum_eq]
            have htot_int : MeasureTheory.Integrable (fun U : Matrix.unitaryGroup W ℂ =>
                ∑ u : T → W, ∑ v : T → W, piKron (fun _ : T => YU U) u v * c u v) μ :=
              MeasureTheory.integrable_finsetSum _ fun u _ =>
                MeasureTheory.integrable_finsetSum _ fun v _ => hint_Y u v
            change Complex.reCLM (∫ U : Matrix.unitaryGroup W ℂ,
                ∑ u : T → W, ∑ v : T → W, piKron (fun _ : T => YU U) u v * c u v ∂μ) = _
            rw [← Complex.reCLM.integral_comp_comm htot_int]
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
            exact (hlin (piKron fun _ : T => YU U)).symm
          rw [heq_int]
          have hbound : ∫ U : Matrix.unitaryGroup W ℂ,
                finalExp P VA VB ψ ((F.lensOn T).op (piKron fun _ : T => YU U)) ∂μ ≤
              ∫ _U : Matrix.unitaryGroup W ℂ, (z / N) ^ a * ∑ x, ‖ψ x‖ ^ 2 ∂μ := by
            refine MeasureTheory.integral_mono ?_ (MeasureTheory.integrable_const _) fun U => ?_
            · have htot_int : MeasureTheory.Integrable (fun U : Matrix.unitaryGroup W ℂ =>
                  ∑ u : T → W, ∑ v : T → W, piKron (fun _ : T => YU U) u v * c u v) μ :=
                MeasureTheory.integrable_finsetSum _ fun u _ =>
                  MeasureTheory.integrable_finsetSum _ fun v _ => hint_Y u v
              have hre := Complex.reCLM.integrable_comp htot_int
              refine hre.congr (Filter.Eventually.of_forall fun U => ?_)
              exact (hlin (piKron fun _ : T => YU U)).symm
            · have hp := product_marginal_le P VA VB hA hB g hg hw T
                (fun s hs => heff s (hTsub hs)) (fun _ => YU U)
                (fun _ _ => LAppExceptionalAux.column_rankOne_posSemidef U w₀) ψ
              rw [hTcard, show (∏ _s ∈ T, (YU U).trace.re) = 1 by
                rw [LAppExceptionalAux.column_rankOne_trace U w₀]; simp, mul_one] at hp
              exact hp
          rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at hbound
          calc ((N + a - 1).choose a : ℝ) * ∫ U, finalExp P VA VB ψ
                ((F.lensOn T).op (piKron fun _ : T => YU U)) ∂μ
              ≤ ((N + a - 1).choose a : ℝ) * ((z / N) ^ a * ∑ x, ‖ψ x‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
            _ = (z / N) ^ a * ((N + a - 1).choose a : ℝ) * ∑ x, ‖ψ x‖ ^ 2 := by ring
    _ = (sites.card.choose a : ℝ) * ((N + a - 1).choose a : ℝ) * (z / N) ^ a *
          ∑ x, ‖ψ x‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        ring
    _ ≤ (Real.exp 2 * sites.card * z * (N + a) / (N * a ^ 2)) ^ a * ∑ x, ‖ψ x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (choose_mul_choose_le sites.card N a hz) hnorm

/-- **The `C` list** (first setting, `m z ≤ n²`): first row (`t = false`) or first column
(`t = true`) at most `C_r n`, except on mass at most `(1/2)^(C_r n + 1)`. -/
theorem rowC_tail (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {W : Type} [Fintype W]
    [DecidableEq W] (g : Fin P.L → TC.Lens (LA ⊕ LB) W) (hg : ∀ s, (g s).Lawful) {n : ℕ}
    (hn : Fintype.card W = n) {z : ℝ} (hz : 0 ≤ z) (sites : Finset (Fin P.L))
    (hfresh : ∀ s ∈ sites,
      IsFresh (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (g s) (z / n))
    (hmz : (sites.card : ℝ) * z ≤ (n : ℝ) ^ 2) (t : Bool) (ψ : In × R → ℂ) :
    finalExp P VA VB ψ (1 - (slotFamily R g hg).sectorProj t (Cr * n) sites) ≤
      (1 / 2 : ℝ) ^ (Cr * n + 1) * ∑ x, ‖ψ x‖ ^ 2 := by
  have hnorm : 0 ≤ ∑ x, ‖ψ x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [SiteFamily.sectorProj_def]
  refine (exceptional_mass_le P VA VB hA hB g hg hn hz sites hfresh t (Cr * n + 1) ψ).trans ?_
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hnorm
  set a : ℕ := Cr * n + 1
  have ha_eq : (a : ℝ) = 32 * (n : ℝ) + 1 := by
    simp [a, Cr]
  have hexp := LAppExceptionalAux.exp_two_lt
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) * (a : ℝ) ^ 2)]
    have h1 : Real.exp 2 * ((sites.card : ℝ) * z) * ((n : ℝ) + a) ≤
        Real.exp 2 * (n : ℝ) ^ 2 * ((n : ℝ) + a) := by
      have : 0 ≤ Real.exp 2 * ((n : ℝ) + a) := by positivity
      nlinarith
    have h2 : Real.exp 2 * (n : ℝ) ^ 2 * ((n : ℝ) + a) ≤ (1 / 2 : ℝ) * ((n : ℝ) * (a : ℝ) ^ 2) := by
      rw [ha_eq]
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hquad : Real.exp 2 * (n : ℝ) * (33 * (n : ℝ) + 1) ≤
          (1 / 2 : ℝ) * (32 * (n : ℝ) + 1) ^ 2 := by
        have : 0 ≤ (n : ℝ) * (33 * (n : ℝ) + 1) := by positivity
        nlinarith [sq_nonneg (n : ℝ)]
      calc Real.exp 2 * (n : ℝ) ^ 2 * ((n : ℝ) + (32 * (n : ℝ) + 1))
          = (n : ℝ) * (Real.exp 2 * (n : ℝ) * (33 * (n : ℝ) + 1)) := by ring
        _ ≤ (n : ℝ) * ((1 / 2 : ℝ) * (32 * (n : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hquad hn0
        _ = (1 / 2 : ℝ) * ((n : ℝ) * (32 * (n : ℝ) + 1) ^ 2) := by ring
    linarith

/-- **The `P` list** (`z = 1`, at most `m` sites with `n² ≤ m`): first row (`t = false`) or
first column (`t = true`) at most `C_r m / n`, except on mass at most `(1/2)^(C_r n + 1)`. -/
theorem rowP_tail (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {W : Type} [Fintype W]
    [DecidableEq W] (g : Fin P.L → TC.Lens (LA ⊕ LB) W) (hg : ∀ s, (g s).Lawful) {n m : ℕ}
    (hn : Fintype.card W = n) (sites : Finset (Fin P.L))
    (hfresh : ∀ s ∈ sites,
      IsFresh (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (g s) (1 / (n : ℝ)))
    (hm : sites.card ≤ m) (hnm : n ^ 2 ≤ m) (t : Bool) (ψ : In × R → ℂ) :
    finalExp P VA VB ψ (1 - (slotFamily R g hg).sectorProj t (Cr * m / n) sites) ≤
      (1 / 2 : ℝ) ^ (Cr * n + 1) * ∑ x, ‖ψ x‖ ^ 2 := by
  have hnorm : 0 ≤ ∑ x, ‖ψ x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [SiteFamily.sectorProj_def]
  set a : ℕ := Cr * m / n + 1
  refine (exceptional_mass_le P VA VB hA hB g hg hn zero_le_one sites hfresh t a ψ).trans ?_
  have hratio : Real.exp 2 * (sites.card : ℝ) * 1 * ((n : ℝ) + a) / ((n : ℝ) * (a : ℝ) ^ 2) ≤
      1 / 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) * (a : ℝ) ^ 2)]
      have hna_nat : 32 * m ≤ n * a := by
        have hdm := Nat.div_add_mod (Cr * m) n
        have hmod : Cr * m % n < n := Nat.mod_lt _ hnpos
        simp only [a, Cr] at *
        nlinarith
      have hna : 32 * (m : ℝ) ≤ (n : ℝ) * (a : ℝ) := by exact_mod_cast hna_nat
      have hn_le_a_nat : 32 * n ≤ a := by
        have : 32 * n ≤ 32 * m / n := by
          rw [Nat.le_div_iff_mul_le hnpos]
          have : 32 * n * n = 32 * n ^ 2 := by ring
          exact this.trans_le (Nat.mul_le_mul_left 32 hnm)
        simp only [a, Cr]
        omega
      have hn_le_a : 32 * (n : ℝ) ≤ (a : ℝ) := by exact_mod_cast hn_le_a_nat
      have hs : (sites.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      have hexp := LAppExceptionalAux.exp_two_lt
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have ht1 : 1024 * ((sites.card : ℝ) * (n : ℝ)) ≤ (n : ℝ) * (a : ℝ) ^ 2 := by
        calc 1024 * ((sites.card : ℝ) * (n : ℝ))
            ≤ 1024 * ((m : ℝ) * (n : ℝ)) := by nlinarith
          _ = (32 * (m : ℝ)) * (32 * (n : ℝ)) := by ring
          _ ≤ ((n : ℝ) * (a : ℝ)) * (a : ℝ) :=
              mul_le_mul hna hn_le_a (by positivity) (by positivity)
          _ = (n : ℝ) * (a : ℝ) ^ 2 := by ring
      have ht2 : 32 * ((sites.card : ℝ) * (a : ℝ)) ≤ (n : ℝ) * (a : ℝ) ^ 2 := by
        calc 32 * ((sites.card : ℝ) * (a : ℝ))
            ≤ 32 * ((m : ℝ) * (a : ℝ)) := by nlinarith
          _ = (32 * (m : ℝ)) * (a : ℝ) := by ring
          _ ≤ ((n : ℝ) * (a : ℝ)) * (a : ℝ) := mul_le_mul_of_nonneg_right hna ha0
          _ = (n : ℝ) * (a : ℝ) ^ 2 := by ring
      calc Real.exp 2 * (sites.card : ℝ) * 1 * ((n : ℝ) + a)
          = Real.exp 2 * ((sites.card : ℝ) * (n : ℝ) + (sites.card : ℝ) * (a : ℝ)) := by ring
        _ ≤ 7.5 * ((1 / 1024 + 1 / 32) * ((n : ℝ) * (a : ℝ) ^ 2)) := by
            have hsum : (sites.card : ℝ) * (n : ℝ) + (sites.card : ℝ) * (a : ℝ) ≤
                (1 / 1024 + 1 / 32) * ((n : ℝ) * (a : ℝ) ^ 2) := by linarith
            have hnn : 0 ≤ (sites.card : ℝ) * (n : ℝ) + (sites.card : ℝ) * (a : ℝ) := by positivity
            have h1 := mul_le_mul_of_nonneg_right hexp.le hnn
            have h2 := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 7.5)
            linarith
        _ = (7.5 * (1 / 1024 + 1 / 32)) * ((n : ℝ) * (a : ℝ) ^ 2) := by ring
        _ ≤ (1 / 2 : ℝ) * ((n : ℝ) * (a : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have ha_ge : Cr * n + 1 ≤ a := by
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp [a]
    · refine Nat.succ_le_succ ?_
      rw [Nat.le_div_iff_mul_le hnpos]
      have : Cr * n * n = Cr * n ^ 2 := by ring
      exact this.trans_le (Nat.mul_le_mul_left Cr hnm)
  refine mul_le_mul_of_nonneg_right ?_ hnorm
  calc (Real.exp 2 * (sites.card : ℝ) * 1 * ((n : ℝ) + a) / ((n : ℝ) * (a : ℝ) ^ 2)) ^ a
      ≤ (1 / 2 : ℝ) ^ a := pow_le_pow_left₀ (by positivity) hratio a
    _ ≤ (1 / 2 : ℝ) ^ (Cr * n + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) ha_ge

/-- **Typical rows** (`[L8]`, first setting): the `C` list has first row (column) at most
`C_r n` and the `P` list at most `C_r m / n`, except on mass at most `(1/2)^(C_r n)`.  The two
sector projections must commute (they do for lists of fields with disjoint tags, or on
different slots). -/
theorem typical_rows (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {WC WP : Type} [Fintype WC]
    [DecidableEq WC] [Fintype WP] [DecidableEq WP] (gC : Fin P.L → TC.Lens (LA ⊕ LB) WC)
    (hgC : ∀ s, (gC s).Lawful) (gP : Fin P.L → TC.Lens (LA ⊕ LB) WP)
    (hgP : ∀ s, (gP s).Lawful) {n m : ℕ} (hnC : Fintype.card WC = n)
    (hnP : Fintype.card WP = n) {z : ℝ} (hz : 0 ≤ z) (sitesC sitesP : Finset (Fin P.L))
    (hC : ∀ s ∈ sitesC,
      IsFresh (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (gC s) (z / n))
    (hmz : (sitesC.card : ℝ) * z ≤ (n : ℝ) ^ 2)
    (hP : ∀ s ∈ sitesP,
      IsFresh (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (gP s) (1 / (n : ℝ)))
    (hm : sitesP.card ≤ m) (hnm : n ^ 2 ≤ m) (tC tP : Bool)
    (hcomm : Commute ((slotFamily R gC hgC).sectorProj tC (Cr * n) sitesC)
      ((slotFamily R gP hgP).sectorProj tP (Cr * m / n) sitesP))
    (ψ : In × R → ℂ) :
    finalExp P VA VB ψ (1 - (slotFamily R gC hgC).sectorProj tC (Cr * n) sitesC *
        (slotFamily R gP hgP).sectorProj tP (Cr * m / n) sitesP) ≤
      (1 / 2 : ℝ) ^ (Cr * n) * ∑ x, ‖ψ x‖ ^ 2 := by
  have hu := finalExp_one_sub_mul_le P VA VB ψ
    ((slotFamily R gC hgC).sectorProj_isHermitian tC (Cr * n) sitesC)
    ((slotFamily R gC hgC).sectorProj_mul_self tC (Cr * n) sitesC)
    ((slotFamily R gP hgP).sectorProj_isHermitian tP (Cr * m / n) sitesP)
    ((slotFamily R gP hgP).sectorProj_mul_self tP (Cr * m / n) sitesP)
    hcomm
  have h1 := rowC_tail P VA VB hA hB gC hgC hnC hz sitesC hC hmz tC ψ
  have h2 := rowP_tail P VA VB hA hB gP hgP hnP sitesP hP hm hnm tP ψ
  calc finalExp P VA VB ψ (1 - (slotFamily R gC hgC).sectorProj tC (Cr * n) sitesC *
          (slotFamily R gP hgP).sectorProj tP (Cr * m / n) sitesP)
      ≤ (1 / 2 : ℝ) ^ (Cr * n + 1) * ∑ x, ‖ψ x‖ ^ 2 +
          (1 / 2 : ℝ) ^ (Cr * n + 1) * ∑ x, ‖ψ x‖ ^ 2 := hu.trans (add_le_add h1 h2)
    _ = (1 / 2 : ℝ) ^ (Cr * n) * ∑ x, ‖ψ x‖ ^ 2 := by rw [pow_succ]; ring

/-- **Successful returns** (`[L8]`(5), "binomial domination"): if at every slot of `T` the tag
(the presence of the field `g s`) has effect at most `zI` on the input and `|T| z ≤ μ`, then at
least `2μ` present tags among `T` have mass at most `exp(-μ/3)`.  With `μ = δN`: the number of
successful returns is below `2δN` except on mass `e^{-δN/3}`. -/
theorem successes_le (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {W : Type} [Fintype W]
    [DecidableEq W] (g : Fin P.L → TC.Lens (LA ⊕ LB) W) (hg : ∀ s, (g s).Lawful)
    (T : Finset (Fin P.L)) {z μ : ℝ}
    (hT : ∀ s ∈ T, labelEffect (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) ((g s).op 1) ≤
      (z : ℂ) • (1 : CMatrix (Fin D)))
    (hμ : (T.card : ℝ) * z ≤ μ) (ψ : In × R → ℂ) :
    finalExp P VA VB ψ (Matrix.diagonal fun q : R × TC.Env P.L (LA ⊕ LB) =>
        if 2 * μ ≤ (presentCount g T q.2 : ℝ) then (1 : ℂ) else 0) ≤
      Real.exp (-(μ / 3)) * ∑ x, ‖ψ x‖ ^ 2 := by
  have hnorm : 0 ≤ ∑ x, ‖ψ x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases lt_or_ge μ 0 with hμneg | hμ0
  · have hle1 : (Matrix.diagonal fun q : R × TC.Env P.L (LA ⊕ LB) =>
        if 2 * μ ≤ (presentCount g T q.2 : ℝ) then (1 : ℂ) else 0) ≤ 1 := by
      rw [Matrix.le_iff]
      have heq : (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB))) -
          Matrix.diagonal (fun q : R × TC.Env P.L (LA ⊕ LB) =>
            if 2 * μ ≤ (presentCount g T q.2 : ℝ) then (1 : ℂ) else 0) =
          Matrix.diagonal (fun q : R × TC.Env P.L (LA ⊕ LB) =>
            if 2 * μ ≤ (presentCount g T q.2 : ℝ) then (0 : ℂ) else 1) := by
        ext q q'; by_cases hqq : q = q' <;> simp [hqq]
        split_ifs <;> norm_num
      rw [heq]
      exact Matrix.PosSemidef.diagonal fun q => by split_ifs <;> norm_num
    have hexp : 1 ≤ Real.exp (-(μ / 3)) := Real.one_le_exp (by linarith)
    calc finalExp P VA VB ψ _ ≤ finalExp P VA VB ψ 1 := finalExp_mono P VA VB ψ hle1
      _ = ∑ x, ‖ψ x‖ ^ 2 := finalExp_one P VA VB hA hB ψ
      _ ≤ Real.exp (-(μ / 3)) * ∑ x, ‖ψ x‖ ^ 2 := by nlinarith
  · let s : ℝ := Real.log 2
    have hes : Real.exp s = 2 := Real.exp_log two_pos
    have hmgf : ∀ k : ℕ, k ≤ P.L →
        finalExp P VA VB ψ (LAppExceptionalAux.mgfDiag (R := R) g T s k) ≤
          Real.exp (((T.filter fun j : Fin P.L => j.val < k).card : ℝ) * z) * ∑ x, ‖ψ x‖ ^ 2 := by
      intro k
      induction k with
      | zero =>
        intro _
        have h0 : LAppExceptionalAux.mgfDiag (R := R) g T s 0 = 1 := by
          ext q q'
          simp [LAppExceptionalAux.mgfDiag, Matrix.one_apply]
        rw [h0, finalExp_one P VA VB hA hB ψ]
        simp
      | succ k ih =>
        intro hk1
        have hk : k < P.L := Nat.lt_of_succ_le hk1
        let j : Fin P.L := ⟨k, hk⟩
        have hih := ih (Nat.le_of_lt hk)
        by_cases hjT : j ∈ T
        · have hfilt : T.filter (fun i : Fin P.L => i.val < k + 1) =
              insert j (T.filter (fun i : Fin P.L => i.val < k)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hiT, hi⟩
              by_cases hik : i.val = k
              · left; exact Fin.ext hik
              · right; exact ⟨hiT, by omega⟩
            · rintro (rfl | ⟨hiT, hi⟩)
              · exact ⟨hjT, Nat.lt_succ_self k⟩
              · exact ⟨hiT, Nat.lt_succ_of_lt hi⟩
          have hjnot : j ∉ T.filter (fun i : Fin P.L => i.val < k) := by
            simp [j]
          let Mk := LAppExceptionalAux.mgfDiag (R := R) g T s k
          let Pj := ((TC.Lens.pi j (g j).option).snd (α := R)).op (1 : Matrix W W ℂ)
          have hstep : LAppExceptionalAux.mgfDiag (R := R) g T s (k + 1) = Mk + Pj * Mk := by
            have hPj := LAppExceptionalAux.slotLens_op_one (R := R) (g j) (hg j) j
            ext q q'
            simp only [LAppExceptionalAux.mgfDiag, Mk, Pj, hPj, Matrix.add_apply,
              Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
            by_cases hqq : q = q'
            · subst hqq
              simp only [↓reduceIte, hfilt, Finset.prod_insert hjnot, hes]
              split_ifs <;> push_cast <;> ring
            · simp [hqq]
          have hMk_psd : Mk.PosSemidef := LAppExceptionalAux.mgfDiag_posSemidef g T s k
          have hMk_supp : LC.SuppLT k Mk := LAppExceptionalAux.suppLT_mgfDiag g T s k
          have hPj_supp : LC.SuppLT (k + 1) Pj := by
            let F := slotFamily R g hg
            have hsingle : Pj = (F.lensOn {j}).op (1 : CMatrix (({j} : Finset (Fin P.L)) → W)) := by
              have hPj_d := LAppExceptionalAux.slotLens_op_one (R := R) (g j) (hg j) j
              ext q q'
              dsimp only [Pj]
              rw [hPj_d, TC.Lens.op_apply, Matrix.diagonal_apply]
              cases h1 : (F.lensOn {j}).get q with
              | none =>
                rw [TC.Lens.link_of_get_left_eq_none h1, Option.elim_none]
                obtain ⟨t, ht, htn⟩ := F.lensOn_get_eq_none_iff.mp h1
                rw [Finset.mem_singleton.mp ht] at htn
                have hb : ((q.2 j).bind (g j).get).isSome = false := by
                  change ((F.lens j).get q).isSome = false; rw [htn]; rfl
                by_cases hqq : q = q'
                · subst hqq; rw [if_pos rfl, if_neg (by simp [hb])]
                · rw [if_neg hqq]
              | some f =>
                have hf_j : (F.lens j).get q = some (f ⟨j, Finset.mem_singleton_self j⟩) :=
                  F.lensOn_get_eq_some_iff.mp h1 ⟨j, Finset.mem_singleton_self j⟩
                have hb : ((q.2 j).bind (g j).get).isSome = true := by
                  change ((F.lens j).get q).isSome = true; rw [hf_j]; rfl
                by_cases hqq : q = q'
                · subst hqq
                  rw [if_pos rfl, if_pos (by simp [hb]),
                    (TC.Lens.link_eq_some_iff (F.lensOn_lawful {j})).mpr
                      ⟨h1, (F.lensOn_lawful {j}).set_get q f h1⟩]
                  simp
                · rw [if_neg hqq]
                  cases hlk : (F.lensOn {j}).link q q' with
                  | none => rfl
                  | some p =>
                    obtain ⟨hp1, hset⟩ := (TC.Lens.link_eq_some_iff (F.lensOn_lawful {j})).mp hlk
                    have hpf : p.1 = f := Option.some.inj (hp1.symm.trans h1)
                    rw [Option.elim_some, Matrix.one_apply]
                    by_cases hp : p.1 = p.2
                    · exfalso; apply hqq; rw [← hset, ← hp, (F.lensOn_lawful {j}).set_get q p.1 hp1]
                    · exact (if_neg hp).symm
            rw [hsingle]
            exact LAppExceptionalAAux.suppLT_lens_op g hg (fun t ht => by
              rw [Finset.mem_singleton.mp ht]; exact Nat.lt_succ_self k) 1
          have hterm_le : finalExp P VA VB ψ (Pj * Mk) ≤ z * finalExp P VA VB ψ Mk := by
            let hvec := LC.history P VA VB ψ k
            have hblank : LC.blankProj P R LA LB j *ᵥ hvec = hvec :=
              LC.blankProj_mulVec_history P VA VB ψ le_rfl
            have hPM_supp : LC.SuppLT (k + 1) (Pj * Mk) := hPj_supp.mul (hMk_supp.mono (Nat.le_succ k))
            have hback : finalExp P VA VB ψ (Pj * Mk) =
                (star hvec ⬝ᵥ ((LAppExceptionalAAux.dataLift P
                  (labelEffect (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j) ((g j).op 1)) *
                  LC.liftRun P Mk) *ᵥ hvec)).re := by
              unfold finalExp
              rw [LC.cancel_backwards_final P VA VB hA hB hPM_supp ψ ψ,
                LC.history_succ P VA VB ψ hk]
              have hmid : star (LC.midOp P R LA LB j *ᵥ (LC.slotOp P R VA VB j *ᵥ hvec)) ⬝ᵥ
                    (LC.liftRun P (Pj * Mk) *ᵥ
                      (LC.midOp P R LA LB j *ᵥ (LC.slotOp P R VA VB j *ᵥ hvec))) =
                  star hvec ⬝ᵥ (((LC.slotOp P R VA VB j)ᴴ * LC.liftRun P (Pj * Mk) *
                    LC.slotOp P R VA VB j) *ᵥ hvec) := by
                rw [LAppExceptionalAAux.inner_mulVec_conj,
                  LC.conjTranspose_midOp_mul_liftRun_mul_midOp,
                  LAppExceptionalAAux.inner_mulVec_conj]
              rw [hmid, LC.liftRun_mul, Matrix.mul_assoc (LC.slotOp P R VA VB j)ᴴ,
                Matrix.mul_assoc (LC.liftRun P Pj),
                LC.liftRun_mul_slotOp P VA VB hMk_supp (le_rfl : k ≤ j.val),
                ← Matrix.mul_assoc (LC.liftRun P Pj),
                ← Matrix.mul_assoc (LC.slotOp P R VA VB j)ᴴ,
                ← Matrix.mul_assoc (LC.slotOp P R VA VB j)ᴴ,
                LAppExceptionalAAux.slotOp_adj_mul_liftRun_lens_mul_slotOp
                  (R := R) P VA VB j (g j) 1,
                Matrix.mul_assoc, ← LC.liftRun_mul_blankProj P hMk_supp (le_rfl : k ≤ j.val),
                ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hblank]
            rw [hback]
            calc (star hvec ⬝ᵥ ((LAppExceptionalAAux.dataLift P _ * LC.liftRun P Mk) *ᵥ hvec)).re
                ≤ z * (star hvec ⬝ᵥ (LC.liftRun P Mk *ᵥ hvec)).re :=
                  LAppExceptionalAAux.dataLift_mul_liftRun_re_le P (hT j hjT) hMk_psd hvec
              _ = z * finalExp P VA VB ψ Mk := by
                  rw [finalExp, LC.cancel_backwards_final P VA VB hA hB hMk_supp ψ ψ]
          have hMk_nn : 0 ≤ finalExp P VA VB ψ Mk := finalExp_nonneg P VA VB ψ hMk_psd
          rw [hstep, finalExp_add]
          calc finalExp P VA VB ψ Mk + finalExp P VA VB ψ (Pj * Mk)
              ≤ (1 + z) * finalExp P VA VB ψ Mk := by linarith
            _ ≤ Real.exp z * finalExp P VA VB ψ Mk :=
                mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp z]) hMk_nn
            _ ≤ Real.exp z * (Real.exp (((T.filter fun i : Fin P.L => i.val < k).card : ℝ) * z) *
                  ∑ x, ‖ψ x‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hih (Real.exp_pos z).le
            _ = Real.exp (((T.filter fun i : Fin P.L => i.val < k + 1).card : ℝ) * z) *
                  ∑ x, ‖ψ x‖ ^ 2 := by
                rw [hfilt, Finset.card_insert_of_notMem hjnot, Nat.cast_add, Nat.cast_one,
                  ← mul_assoc, ← Real.exp_add]
                congr 2; ring
        · have hfilt : T.filter (fun i : Fin P.L => i.val < k + 1) =
              T.filter (fun i : Fin P.L => i.val < k) := by
            ext i; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hiT, hi⟩
              refine ⟨hiT, lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) fun hik => hjT ?_⟩
              exact (show j = i from Fin.ext hik.symm) ▸ hiT
            · rintro ⟨hiT, hi⟩; exact ⟨hiT, Nat.lt_succ_of_lt hi⟩
          simpa only [LAppExceptionalAux.mgfDiag, hfilt] using hih
    have hL := hmgf P.L le_rfl
    have hfiltL : T.filter (fun j : Fin P.L => j.val < P.L) = T :=
      Finset.filter_true_of_mem fun j _ => j.isLt
    rw [hfiltL] at hL
    have hL' : finalExp P VA VB ψ (LAppExceptionalAux.mgfDiag (R := R) g T s P.L) ≤
        Real.exp μ * ∑ x, ‖ψ x‖ ^ 2 :=
      hL.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hμ) hnorm)
    have hs_pos : 0 ≤ s := Real.log_nonneg (by norm_num)
    have hmarkov : ((Real.exp (s * (2 * μ)) : ℝ) : ℂ) •
        (Matrix.diagonal fun q : R × TC.Env P.L (LA ⊕ LB) =>
          if 2 * μ ≤ (presentCount g T q.2 : ℝ) then (1 : ℂ) else 0) ≤
        LAppExceptionalAux.mgfDiag (R := R) g T s P.L := by
      rw [Matrix.le_iff]
      have hdiag : LAppExceptionalAux.mgfDiag (R := R) g T s P.L -
          ((Real.exp (s * (2 * μ)) : ℝ) : ℂ) •
            (Matrix.diagonal fun q : R × TC.Env P.L (LA ⊕ LB) =>
              if 2 * μ ≤ (presentCount g T q.2 : ℝ) then (1 : ℂ) else 0) =
          Matrix.diagonal fun q : R × TC.Env P.L (LA ⊕ LB) =>
            ((Real.exp (s * (presentCount g T q.2 : ℝ)) -
              if 2 * μ ≤ (presentCount g T q.2 : ℝ) then Real.exp (s * (2 * μ)) else 0 : ℝ) : ℂ) := by
        ext q q'
        simp only [LAppExceptionalAux.mgfDiag, hfiltL, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.diagonal_apply, smul_eq_mul]
        by_cases hqq : q = q'
        · subst hqq
          have hprod : (∏ j ∈ T, if ((q.2 j).bind (g j).get).isSome then (Real.exp s : ℂ) else 1) =
              (Real.exp (s * (presentCount g T q.2 : ℝ)) : ℂ) := by
            rw [← Finset.prod_filter, Finset.prod_const, presentCount, mul_comm s,
              Real.exp_nat_mul]
            push_cast; rfl
          simp only [↓reduceIte, hprod]
          split_ifs <;> simp
        · simp [hqq]
      rw [hdiag]
      refine Matrix.PosSemidef.diagonal fun q => Complex.nonneg_iff.mpr ⟨?_, rfl⟩
      simp only [Complex.ofReal_re]
      split_ifs with hc
      · have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc hs_pos)
        linarith
      · exact sub_nonneg.mpr (by linarith [Real.exp_pos (s * (presentCount g T q.2 : ℝ))])
    have hfin := (finalExp_mono P VA VB ψ hmarkov).trans hL'
    rw [finalExp_smul] at hfin
    have hpos : 0 < Real.exp (s * (2 * μ)) := Real.exp_pos _
    have hdiv : finalExp P VA VB ψ (Matrix.diagonal fun q : R × TC.Env P.L (LA ⊕ LB) =>
          if 2 * μ ≤ (presentCount g T q.2 : ℝ) then (1 : ℂ) else 0) ≤
        Real.exp (-(s * (2 * μ)) + μ) * ∑ x, ‖ψ x‖ ^ 2 := by
      calc _ = (Real.exp (s * (2 * μ)))⁻¹ * (Real.exp (s * (2 * μ)) * _) := by
            rw [inv_mul_cancel_left₀ hpos.ne']
        _ ≤ (Real.exp (s * (2 * μ)))⁻¹ * (Real.exp μ * ∑ x, ‖ψ x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hfin (inv_pos.mpr hpos).le
        _ = Real.exp (-(s * (2 * μ)) + μ) * ∑ x, ‖ψ x‖ ^ 2 := by
            rw [← Real.exp_neg, ← mul_assoc, ← Real.exp_add]
    refine hdiv.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hnorm)
    have hmul := LAppChernoffAAux.mul_tail_exponent_le (η := 1) (μ := μ) zero_le_one hμ0
    have hs1 : s = Real.log (1 + 1) := by norm_num [s]
    rw [hs1]
    linarith

/-- **`[L9]` The joint list (`eq:jointrow`).**  For a list whose fields (the pairs `(I_t, O_t)`,
sites of dimension `N = n²`) have a fresh leg with weight `1/n`, on a set of at most `ℓ` sites
with `ℓ ≤ 2 n³` (a dyadic interval of the scheduled slots padded to length at most `2m`,
`m ≤ n³`), the first row is at most `a_ℓ = jointRow n ℓ` except on mass at most
`(1/2)^(a_ℓ + 1)`. -/
theorem joint_row_tail (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {W : Type} [Fintype W]
    [DecidableEq W] (g : Fin P.L → TC.Lens (LA ⊕ LB) W) (hg : ∀ s, (g s).Lawful) {n ℓ : ℕ}
    (hW : Fintype.card W = n ^ 2) (sites : Finset (Fin P.L))
    (heff : ∀ s ∈ sites,
      EffectLE (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (g s) (1 / (n : ℝ)))
    (hℓ : sites.card ≤ ℓ) (hℓn : ℓ ≤ 2 * n ^ 3) (ψ : In × R → ℂ) :
    finalExp P VA VB ψ (1 - (slotFamily R g hg).sectorProj false (jointRow n ℓ) sites) ≤
      (1 / 2 : ℝ) ^ (jointRow n ℓ + 1) * ∑ x, ‖ψ x‖ ^ 2 := by
  have hnorm : 0 ≤ ∑ x, ‖ψ x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have heff' : ∀ s ∈ sites,
      EffectLE (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (g s)
        ((n : ℝ) / ((n ^ 2 : ℕ) : ℝ)) := by
    intro s hs
    have hEq : (n : ℝ) / ((n ^ 2 : ℕ) : ℝ) = 1 / (n : ℝ) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · push_cast; field_simp
    rw [hEq]; exact heff s hs
  rw [SiteFamily.sectorProj_def]
  set a : ℕ := jointRow n ℓ + 1
  refine (exceptional_mass_le_of_effect P VA VB hA hB g hg hW (Nat.cast_nonneg n) sites
    heff' a ψ).trans ?_
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hnorm
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
    have ha_ge : (32 : ℝ) * (Real.sqrt ((n : ℝ) * ℓ) + n) ≤ (a : ℝ) := by
      have hj := le_jointRow n ℓ
      simp only [Cj] at hj
      norm_num at hj
      rw [← Real.sqrt_mul (Nat.cast_nonneg n)] at hj
      have : (jointRow n ℓ : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    have hsq_a : 1024 * ((n : ℝ) * ℓ) ≤ (a : ℝ) ^ 2 := by
      have h1 : 32 * Real.sqrt ((n : ℝ) * ℓ) ≤ (a : ℝ) := by linarith
      have h2 : (32 * Real.sqrt ((n : ℝ) * ℓ)) ^ 2 ≤ (a : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (32 * Real.sqrt ((n : ℝ) * ℓ)) ^ 2 = 1024 * ((n : ℝ) * ℓ) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
      linarith
    have hℓ_bound : 22 * (ℓ : ℝ) ≤ (n : ℝ) * (a : ℝ) := by
      have hℓn' : (ℓ : ℝ) ≤ 2 * (n : ℝ) ^ 3 := by exact_mod_cast hℓn
      have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
      have hsq : (22 * (ℓ : ℝ)) ^ 2 ≤ ((n : ℝ) * (a : ℝ)) ^ 2 := by
        calc (22 * (ℓ : ℝ)) ^ 2 = 484 * (ℓ : ℝ) * (ℓ : ℝ) := by ring
          _ ≤ 484 * (2 * (n : ℝ) ^ 3) * (ℓ : ℝ) := by nlinarith
          _ = 968 * (n : ℝ) ^ 2 * ((n : ℝ) * ℓ) := by ring
          _ ≤ 1024 * (n : ℝ) ^ 2 * ((n : ℝ) * ℓ) := by nlinarith
          _ = (n : ℝ) ^ 2 * (1024 * ((n : ℝ) * ℓ)) := by ring
          _ ≤ (n : ℝ) ^ 2 * (a : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq_a (sq_nonneg _)
          _ = ((n : ℝ) * (a : ℝ)) ^ 2 := by ring
      nlinarith [mul_nonneg hn_pos.le (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    have hcast : ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by push_cast; rfl
    rw [hcast, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 * (a : ℝ) ^ 2)]
    have hs : (sites.card : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hℓ
    have hexp := LAppExceptionalAux.exp_two_lt
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hterm1 : 1024 * ((ℓ : ℝ) * (n : ℝ) ^ 2) ≤ (n : ℝ) * (a : ℝ) ^ 2 := by nlinarith
    have hterm2 : 22 * ((ℓ : ℝ) * (a : ℝ)) ≤ (n : ℝ) * (a : ℝ) ^ 2 := by nlinarith
    have hcomb : Real.exp 2 * (sites.card : ℝ) * (n : ℝ) * ((n : ℝ) ^ 2 + a) ≤
        Real.exp 2 * (n : ℝ) * ((ℓ : ℝ) * (n : ℝ) ^ 2 + (ℓ : ℝ) * (a : ℝ)) := by
      have : 0 ≤ Real.exp 2 * (n : ℝ) * ((n : ℝ) ^ 2 + a) := by positivity
      nlinarith
    calc Real.exp 2 * (sites.card : ℝ) * (n : ℝ) * ((n : ℝ) ^ 2 + a)
        ≤ Real.exp 2 * (n : ℝ) * ((ℓ : ℝ) * (n : ℝ) ^ 2 + (ℓ : ℝ) * (a : ℝ)) := hcomb
      _ ≤ 7.5 * (n : ℝ) * ((1 / 1024 + 1 / 22) * ((n : ℝ) * (a : ℝ) ^ 2)) := by
          have hsum : (ℓ : ℝ) * (n : ℝ) ^ 2 + (ℓ : ℝ) * (a : ℝ) ≤
              (1 / 1024 + 1 / 22) * ((n : ℝ) * (a : ℝ) ^ 2) := by linarith
          have hnn : 0 ≤ (n : ℝ) * ((ℓ : ℝ) * (n : ℝ) ^ 2 + (ℓ : ℝ) * (a : ℝ)) := by positivity
          have h1 := mul_le_mul_of_nonneg_right hexp.le hnn
          have h2 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 7.5 * (n : ℝ))
          linarith
      _ = (7.5 * (1 / 1024 + 1 / 22)) * ((n : ℝ) ^ 2 * (a : ℝ) ^ 2) := by ring
      _ ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * (a : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end Exceptional

end

end Indefinite.LApp
