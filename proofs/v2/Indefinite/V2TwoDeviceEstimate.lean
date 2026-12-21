import Indefinite.V2Interface
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# v2 Corollary 20: Two-device disturbance estimation on all eligible dimensions

Proves all components of v2 Corollary 20 (`collisions.tex`) in `namespace Indefinite.V2`:

1. **Fourier separating witness (`fourierBasis`, `fourier_flat`, `fourier_med2`, `fourier_med`)**:
   valid in every positive dimension `d ≥ 1` (`[NeZero d]`), including non-powers-of-two such as
   `d = 3`, built directly via Mathlib's `ZMod.stdAddChar` (matching `QIT.YangNavascues.fourierMatrix`).
2. **Pair-slot lower bound (`pair_estimate_lower_bound`)**: proves `V2.PairEstimateTarget z`
   (`1 / (3 * p) ≤ q`) for both `MED²` (`2η < 1 - 1/d`) and `MED` (`2η < √(1 - 1/d)`) via the
   exact all-identity `(1 - p)^q` multilinear expansion comparing `(1, 1)` against
   `(1, fourierBasis d)`.
3. **Adaptive query-tree embedding (`tree_to_pairLaw`)**: embeds every finite adaptive query tree
   `ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit` into `V2.PairLaw d q O` preserving the exact
   query cap `q` and classical output probability distribution `TD.estimateWithinProbability`
   (normalizing early-stopped slots by a linear functional equal to `1` on all channels).
4. **Ordinary-circuit lower bound (`ordinary_estimate_lower_bound`)**: proves
   `V2.OrdinaryEstimateTarget z` (`c * √d / p ≤ q`) across ALL eligible dimensions
   `V2.separated z d η`, combining `TD.estimate_med2_lower_bound_explicit` /
   `TD.estimate_med_lower_bound_explicit` for `d ≥ d₀` with `pair_estimate_lower_bound` +
   `tree_to_pairLaw` for `2 ≤ d < d₀`.
5. **Block-switch upper bounds (`med2_estimate_upper_bound`, `med_estimate_upper_bound`,
   `switch_estimate_upper_bound`)**: explicit `O(1 / (η² p))` (`MED²`) and `O(1 / (η⁴ p))`
   (`MED`) upper bounds using `δ = η` / `δ = η²` and `|√a - √b| ≤ √|a - b|`, linked directly to
   `two_device_trials_process` and realized inside `V2.PairLaw` (`blockSwitch_to_pairLaw`).
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT MeasureTheory ICO.SwitchObservable ICO.SwitchExperiment ICO.SwitchSampling

namespace Indefinite.V2
noncomputable section

/-! ## 1. Fourier separating witness in every positive dimension -/

private def fourierScale (d : ℕ) : ℂ :=
  (((Real.sqrt (d : ℝ)) : ℂ)⁻¹)

private def fourierMatrix (d : ℕ) [NeZero d] : CMatrix (Fin d) :=
  fun i j =>
    fourierScale d * ZMod.stdAddChar (ZMod.finEquiv d i * ZMod.finEquiv d j)

private theorem zmod_character_sum (d : ℕ) [NeZero d] (t : ZMod d) :
    ∑ i : ZMod d, ZMod.stdAddChar (t * i) = if t = 0 then (d : ℂ) else 0 := by
  classical
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d h)

private theorem fourier_scale_norm (d : ℕ) [NeZero d] :
    star (fourierScale d) * fourierScale d * (d : ℂ) = 1 := by
  have hdne : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have hsq : (((Real.sqrt d : ℝ) : ℂ) ^ 2) = (d : ℂ) := by
    have hreal : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    exact_mod_cast hreal
  simp only [fourierScale, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  calc
    ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ)⁻¹ * (d : ℂ)
        = (((Real.sqrt d : ℝ) : ℂ) ^ 2)⁻¹ * (d : ℂ) := by ring
    _ = (d : ℂ)⁻¹ * (d : ℂ) := by rw [hsq]
    _ = 1 := inv_mul_cancel₀ hdne

private theorem stdAddChar_star_mul (d : ℕ) [NeZero d] (a b : ZMod d) :
    star (ZMod.stdAddChar a) * ZMod.stdAddChar b = ZMod.stdAddChar (b - a) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply]
  have hstar :
      star ((ZMod.toCircle a : Circle) : ℂ) = (((ZMod.toCircle a : Circle) : ℂ))⁻¹ := by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj]
    exact Circle.coe_inv _
  rw [hstar, ← Circle.coe_inv, ← Circle.coe_mul]
  congr 1
  rw [← (ZMod.toCircle : AddChar (ZMod d) Circle).map_neg_eq_inv]
  rw [← (ZMod.toCircle : AddChar (ZMod d) Circle).map_add_eq_mul]
  congr 1
  abel

private theorem fourierMatrix_isUnitary (d : ℕ) [NeZero d] :
    Matrix.conjTranspose (fourierMatrix d) * fourierMatrix d = 1 := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourierMatrix]
  have hsum :
      (∑ x : Fin d,
          star (fourierScale d * ZMod.stdAddChar (ZMod.finEquiv d x * ZMod.finEquiv d i)) *
            (fourierScale d * ZMod.stdAddChar (ZMod.finEquiv d x * ZMod.finEquiv d j))) =
        star (fourierScale d) * fourierScale d *
          (∑ x : ZMod d,
            ZMod.stdAddChar ((ZMod.finEquiv d j - ZMod.finEquiv d i) * x)) := by
    calc
      (∑ x : Fin d,
          star (fourierScale d * ZMod.stdAddChar (ZMod.finEquiv d x * ZMod.finEquiv d i)) *
            (fourierScale d * ZMod.stdAddChar (ZMod.finEquiv d x * ZMod.finEquiv d j))) =
          ∑ x : Fin d,
            star (fourierScale d) * fourierScale d *
              ZMod.stdAddChar ((ZMod.finEquiv d j - ZMod.finEquiv d i) * ZMod.finEquiv d x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            calc
              star (fourierScale d *
                    ZMod.stdAddChar (ZMod.finEquiv d x * ZMod.finEquiv d i)) *
                  (fourierScale d *
                    ZMod.stdAddChar (ZMod.finEquiv d x * ZMod.finEquiv d j)) =
                  star (fourierScale d) * fourierScale d *
                    (star (ZMod.stdAddChar (ZMod.finEquiv d x * ZMod.finEquiv d i)) *
                      ZMod.stdAddChar (ZMod.finEquiv d x * ZMod.finEquiv d j)) := by
                    rw [star_mul]
                    ring
              _ = star (fourierScale d) * fourierScale d *
                    ZMod.stdAddChar
                      ((ZMod.finEquiv d j - ZMod.finEquiv d i) * ZMod.finEquiv d x) := by
                    rw [stdAddChar_star_mul]
                    congr 2
                    ring
      _ = star (fourierScale d) * fourierScale d *
          (∑ x : Fin d,
            ZMod.stdAddChar ((ZMod.finEquiv d j - ZMod.finEquiv d i) * ZMod.finEquiv d x)) := by
            rw [Finset.mul_sum]
      _ = star (fourierScale d) * fourierScale d *
          (∑ x : ZMod d,
            ZMod.stdAddChar ((ZMod.finEquiv d j - ZMod.finEquiv d i) * x)) := by
            congr 1
            exact Fintype.sum_equiv (ZMod.finEquiv d).toEquiv
              (fun x : Fin d =>
                ZMod.stdAddChar ((ZMod.finEquiv d j - ZMod.finEquiv d i) * ZMod.finEquiv d x))
              (fun x : ZMod d =>
                ZMod.stdAddChar ((ZMod.finEquiv d j - ZMod.finEquiv d i) * x))
              (by intro x; rfl)
  rw [hsum]
  by_cases hij : i = j
  · subst j
    have hchar :
        (∑ x : ZMod d,
            ZMod.stdAddChar (((ZMod.finEquiv d) i - (ZMod.finEquiv d) i) * x)) =
          (d : ℂ) := by
      simp
    rw [hchar]
    simpa using fourier_scale_norm d
  · have hzij : (ZMod.finEquiv d j - ZMod.finEquiv d i : ZMod d) ≠ 0 := by
      intro hzero
      apply hij
      apply (ZMod.finEquiv d).injective
      exact (sub_eq_zero.mp hzero).symm
    rw [zmod_character_sum, if_neg hzij]
    simp [hij]

/-- The discrete Fourier basis on `ℂ^d`, valid for every positive dimension `d ≥ 1`. -/
def fourierBasis (d : ℕ) [NeZero d] : Basis d :=
  ⟨fourierMatrix d, Matrix.mem_unitaryGroup_iff'.mpr (fourierMatrix_isUnitary d)⟩

/-- Every entry of the Fourier basis has squared modulus `1 / d`. -/
theorem fourier_flat (d : ℕ) [NeZero d] (i j : Fin d) :
    Complex.normSq ((fourierBasis d : CMatrix (Fin d)) i j) = 1 / (d : ℝ) := by
  change Complex.normSq (fourierScale d * ZMod.stdAddChar
    (ZMod.finEquiv d i * ZMod.finEquiv d j)) = _
  rw [Complex.normSq_mul, ZMod.stdAddChar_apply, Circle.normSq_coe, mul_one,
      fourierScale, Complex.normSq_inv, Complex.normSq_ofReal,
      Real.mul_self_sqrt (Nat.cast_nonneg _), one_div]

/-- The computational and Fourier bases have `MED²(1, F_d) = 1 - 1 / d` in every `d ≥ 1`. -/
theorem fourier_med2 (d : ℕ) [NeZero d] :
    med2 (1 : CMatrix (Fin d)) (fourierBasis d) = 1 - 1 / (d : ℝ) := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  simp only [med2, Matrix.conjTranspose_one, Matrix.one_mul, fourier_flat,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The computational and Fourier bases have `MED(1, F_d) = √(1 - 1 / d)` in every `d ≥ 1`. -/
theorem fourier_med (d : ℕ) [NeZero d] :
    TD.med (1 : CMatrix (Fin d)) (fourierBasis d) = Real.sqrt (1 - 1 / (d : ℝ)) := by
  rw [TD.med, fourier_med2]

/-- Identical bases have disturbance zero for both `MED²` and `MED`. -/
theorem value_self (z : MetricChoice) {d : ℕ} [NeZero d] (U : Basis d) :
    value z U U = 0 := by
  cases z with
  | squared => exact OLB.med2_self U
  | root => exact TD.med_self U

/-- The value of the computational/Fourier pair `(1, fourierBasis d)` under metric `z`. -/
theorem value_one_fourier (z : MetricChoice) (d : ℕ) [NeZero d] :
    value z 1 (fourierBasis d) =
      match z with
      | .squared => 1 - 1 / (d : ℝ)
      | .root => Real.sqrt (1 - 1 / (d : ℝ)) := by
  cases z with
  | squared => exact fourier_med2 d
  | root => exact fourier_med d

/-! ## 2. General pair-slot lower bound (`PairEstimateTarget`) -/

/-- The promise dephasing device `E_{p,U} = (1 - p) id + p Δ_U` packaged as a `Box d`. -/
def promiseDephasingChannel {d : ℕ} (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (U : Basis d) : Box d :=
  ICO.EmbeddingChannels.krausChannel (promiseDephasingKraus p (U : CMatrix (Fin d)))
    (promiseDephasingKraus_complete hp U)

theorem promiseDephasingChannel_map {d : ℕ} (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (U : Basis d) :
    (promiseDephasingChannel p hp U).map = promiseDephasing p (U : CMatrix (Fin d)) :=
  ofKraus_promiseDephasingKraus hp (U : CMatrix (Fin d))

/-- Multilinear expansion of a `PairLaw` when every slot receives `(1 - p) x₀ + p x₁`. -/
private theorem pairLaw_expand {d q : ℕ} {O : Type} [Fintype O]
    (P : PairLaw d q O) (p : ℝ) (x₀ x₁ : PairMap d) :
    P.out (fun _ => ((1 - p : ℝ) : ℂ) • x₀ + (p : ℂ) • x₁) =
      ∑ s : Finset (Fin q), ((ProcessBoundAux.weight p s : ℝ) : ℂ) •
        P.out (s.piecewise (fun _ => x₀) (fun _ => x₁)) := by
  have hsplit : (fun _ : Fin q => ((1 - p : ℝ) : ℂ) • x₀ + (p : ℂ) • x₁) =
      (fun _ : Fin q => ((1 - p : ℝ) : ℂ) • x₀) + (fun _ : Fin q => (p : ℂ) • x₁) := rfl
  rw [hsplit, P.out.map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hpw : s.piecewise (fun _ : Fin q => ((1 - p : ℝ) : ℂ) • x₀)
        (fun _ : Fin q => (p : ℂ) • x₁) =
      fun i => (s.piecewise (fun _ : Fin q => ((1 - p : ℝ) : ℂ)) (fun _ : Fin q => (p : ℂ)) i) •
        s.piecewise (fun _ : Fin q => x₀) (fun _ : Fin q => x₁) i := by
    funext i
    by_cases h : i ∈ s
    · simp only [Finset.piecewise_eq_of_mem _ _ _ h]
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ h]
  rw [hpw, P.out.map_smul_univ]
  congr 1
  rw [Finset.prod_piecewise, Finset.univ_inter, Finset.prod_const, Finset.prod_const,
    ← Finset.compl_eq_univ_sdiff, Finset.card_compl]
  simp only [ProcessBoundAux.weight, Complex.ofReal_mul, Complex.ofReal_pow]

private theorem pairLaw_nonneg_re {d q : ℕ} {O : Type} [Fintype O]
    (P : PairLaw d q O) (A B : Fin q → Box d) (o : O) :
    0 ≤ (P.out (fun i => ((A i).map, (B i).map)) o).re :=
  (Complex.nonneg_iff.mp (P.nonneg A B o)).1

private theorem pairLaw_sum_re_univ {d q : ℕ} {O : Type} [Fintype O]
    (P : PairLaw d q O) (A B : Fin q → Box d) :
    ∑ o : O, (P.out (fun i => ((A i).map, (B i).map)) o).re = 1 := by
  have h := congrArg Complex.re (P.total A B)
  rw [Complex.re_sum, Complex.one_re] at h
  exact h

private theorem pairLaw_event_bounds {d q : ℕ} {O : Type} [Fintype O]
    (P : PairLaw d q O) (A B : Fin q → Box d) (S : Finset O) :
    0 ≤ ∑ o ∈ S, (P.out (fun i => ((A i).map, (B i).map)) o).re ∧
      ∑ o ∈ S, (P.out (fun i => ((A i).map, (B i).map)) o).re ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun o _ => pairLaw_nonneg_re P A B o
  · rw [← pairLaw_sum_re_univ P A B]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun o _ _ => pairLaw_nonneg_re P A B o

private theorem pairLaw_piecewise_event_bounds {d q : ℕ} {O : Type} [Fintype O]
    (P : PairLaw d q O) (s : Finset (Fin q)) (C₀ A B : Box d) (S : Finset O) :
    0 ≤ ∑ o ∈ S, (P.out (s.piecewise (fun _ => (C₀.map, C₀.map))
        (fun _ => (A.map, B.map))) o).re ∧
      ∑ o ∈ S, (P.out (s.piecewise (fun _ => (C₀.map, C₀.map))
        (fun _ => (A.map, B.map))) o).re ≤ 1 := by
  have hpw : s.piecewise (fun _ : Fin q => (C₀.map, C₀.map)) (fun _ => (A.map, B.map)) =
      fun i => ((s.piecewise (fun _ => C₀) (fun _ => A) i).map,
        (s.piecewise (fun _ => C₀) (fun _ => B) i).map) := by
    funext i
    by_cases hi : i ∈ s
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hi]
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hi]
  rw [hpw]
  exact pairLaw_event_bounds P _ _ S

private theorem pairLaw_event_gap {d q : ℕ} {O : Type} [Fintype O]
    (P : PairLaw d q O) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (C₀ A₁ B₁ A₂ B₂ : Box d) (S : Finset O) :
    (∑ o ∈ S, (P.out (fun _ => ((1 - p : ℝ) : ℂ) • (C₀.map, C₀.map) +
        (p : ℂ) • (A₁.map, B₁.map)) o).re) -
      (∑ o ∈ S, (P.out (fun _ => ((1 - p : ℝ) : ℂ) • (C₀.map, C₀.map) +
        (p : ℂ) • (A₂.map, B₂.map)) o).re) ≤ 1 - (1 - p) ^ q := by
  have hexp : ∀ A B : Box d,
      ∑ o ∈ S, (P.out (fun _ => ((1 - p : ℝ) : ℂ) • (C₀.map, C₀.map) +
          (p : ℂ) • (A.map, B.map)) o).re =
        ∑ s : Finset (Fin q), ProcessBoundAux.weight p s *
          ∑ o ∈ S, (P.out (s.piecewise (fun _ => (C₀.map, C₀.map))
            (fun _ => (A.map, B.map))) o).re := by
    intro A B
    rw [pairLaw_expand]
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum,
      Complex.re_ofReal_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum]
  rw [hexp A₁ B₁, hexp A₂ B₂, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  have h := ProcessBoundAux.sum_weight_mul_le hp
    (fun s : Finset (Fin q) =>
      (∑ o ∈ S, (P.out (s.piecewise (fun _ => (C₀.map, C₀.map))
        (fun _ => (A₁.map, B₁.map))) o).re) -
      (∑ o ∈ S, (P.out (s.piecewise (fun _ => (C₀.map, C₀.map))
        (fun _ => (A₂.map, B₂.map))) o).re))
    (c := 1)
    (fun s => by
      have b1 := pairLaw_piecewise_event_bounds P s C₀ A₁ B₁ S
      have b2 := pairLaw_piecewise_event_bounds P s C₀ A₂ B₂ S
      linarith [b1.2, b2.1])
    (by simp only [Finset.piecewise_univ, sub_self])
  simpa only [one_mul, Fintype.card_fin] using h

private theorem promiseDephasing_pair_eq {d : ℕ} (p : ℝ) (U V : Basis d) :
    (promiseDephasing p (U : CMatrix (Fin d)), promiseDephasing p (V : CMatrix (Fin d))) =
      ((1 - p : ℝ) : ℂ) • ((Channel.idChannel (Fin d)).map, (Channel.idChannel (Fin d)).map) +
        (p : ℂ) • ((dephasingChannel U).map, (dephasingChannel V).map) := by
  ext1
  · simp only [Prod.fst_add, Prod.smul_fst, ProcessBoundAux.idChannel_map, dephasingChannel_map,
      promiseDephasing, ProcessBoundAux.real_smul_eq]
  · simp only [Prod.snd_add, Prod.smul_snd, ProcessBoundAux.idChannel_map, dephasingChannel_map,
      promiseDephasing, ProcessBoundAux.real_smul_eq]

/-- **v2 Corollary 20, general pair-slot lower bound (`PairEstimateTarget`).**
On the exact domain `separated z d η` (`2η < 1 - 1/d` for `MED²`, `2η < √(1 - 1/d)` for `MED`),
any `q`-slot `PairLaw` estimating `value z U V` to accuracy `η` with probability at least `2/3`
requires `1 / (3 * p) ≤ q`. -/
theorem pair_estimate_lower_bound (z : MetricChoice) : PairEstimateTarget z := by
  intro η _ _ d hsep p hp0 hp1 q O _ P est hest
  have hd2 : 2 ≤ d := hsep.1
  haveI : NeZero d := ⟨by omega⟩
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1⟩
  set U₀ : Basis d := 1
  set F : Basis d := fourierBasis d
  have hv0 : value z U₀ U₀ = 0 := value_self z U₀
  have hvF : 2 * η < value z U₀ F := by
    rw [value_one_fourier]
    exact hsep.2
  have hacc0 : 2 / 3 ≤ ∑ o ∈ Finset.univ.filter (fun o => |est o - 0| ≤ η),
      (P.out (fun _ => (promiseDephasing p (U₀ : CMatrix (Fin d)),
        promiseDephasing p (U₀ : CMatrix (Fin d)))) o).re := by
    simpa only [hv0] using hest U₀ U₀
  have haccF : 2 / 3 ≤ ∑ o ∈ Finset.univ.filter (fun o => |est o - value z U₀ F| ≤ η),
      (P.out (fun _ => (promiseDephasing p (U₀ : CMatrix (Fin d)),
        promiseDephasing p (F : CMatrix (Fin d)))) o).re := hest U₀ F
  -- On `(U₀, F)`, the `η`-balls around `0` and `value z U₀ F` are disjoint, so `Pr[ball 0] ≤ 1/3`.
  have hFchan : (fun _ : Fin q => (promiseDephasing p (U₀ : CMatrix (Fin d)),
      promiseDephasing p (F : CMatrix (Fin d)))) =
      fun _ => ((promiseDephasingChannel p hp U₀).map, (promiseDephasingChannel p hp F).map) := by
    funext _
    simp only [promiseDephasingChannel_map]
  have hrejF : ∑ o ∈ Finset.univ.filter (fun o => |est o - 0| ≤ η),
      (P.out (fun _ => (promiseDephasing p (U₀ : CMatrix (Fin d)),
        promiseDephasing p (F : CMatrix (Fin d)))) o).re ≤ 1 / 3 := by
    set f : O → ℝ := fun o =>
      (P.out (fun _ => (promiseDephasing p (U₀ : CMatrix (Fin d)),
        promiseDephasing p (F : CMatrix (Fin d)))) o).re
    have hf0 : ∀ o, 0 ≤ f o := fun o => by
      dsimp only [f]
      rw [hFchan]
      exact pairLaw_nonneg_re P _ _ o
    have hfsum : ∑ o : O, f o = 1 := by
      dsimp only [f]
      rw [hFchan]
      exact pairLaw_sum_re_univ P _ _
    have hsum_le :
        (∑ o ∈ Finset.univ.filter (fun o => |est o - 0| ≤ η), f o) +
          (∑ o ∈ Finset.univ.filter (fun o => |est o - value z U₀ F| ≤ η), f o) ≤ 1 := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← hfsum]
      refine Finset.sum_le_sum fun o _ => ?_
      by_cases h0 : |est o - 0| ≤ η
      · by_cases h1 : |est o - value z U₀ F| ≤ η
        · exfalso
          have h0' := (abs_le.mp h0).2
          have h1' := (abs_le.mp h1).1
          linarith
        · rw [if_pos h0, if_neg h1, add_zero]
      · by_cases h1 : |est o - value z U₀ F| ≤ η
        · rw [if_neg h0, if_pos h1, zero_add]
        · rw [if_neg h0, if_neg h1, add_zero]
          exact hf0 o
    linarith
  -- Compare `(U₀, U₀)` against `(U₀, F)` via the all-identity event `(1 - p)^q`.
  have hgap := pairLaw_event_gap P hp (Channel.idChannel (Fin d))
    (dephasingChannel U₀) (dephasingChannel U₀) (dephasingChannel U₀) (dephasingChannel F)
    (Finset.univ.filter fun o => |est o - 0| ≤ η)
  simp_rw [← promiseDephasing_pair_eq] at hgap
  have hpow := one_sub_one_sub_pow_le hp q
  have h3 : (1 : ℝ) ≤ (q : ℝ) * (3 * p) := by linarith
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * p)).mpr h3

/-! ## 3. Embedding finite adaptive query trees into `PairLaw` -/

/-- A `ℂ`-linear functional on `PairMap d` equal to `1` on every pair of CPTP channels, used to
normalize early-stopped slots of an adaptive query tree while preserving multilinearity. -/
def pairNorm {d : ℕ} [NeZero d] : PairMap d →ₗ[ℂ] ℂ where
  toFun x := (x.1 (Matrix.single (0 : Fin d) 0 1)).trace
  map_add' x y := by
    simp only [Prod.fst_add, LinearMap.add_apply, Matrix.trace_add]
  map_smul' c x := by
    simp only [Prod.smul_fst, LinearMap.smul_apply, Matrix.trace_smul, RingHom.id_apply]

theorem pairNorm_channel {d : ℕ} [NeZero d] (A B : Box d) :
    pairNorm (A.map, B.map) = 1 := by
  change (A.map (Matrix.single (0 : Fin d) 0 1)).trace = 1
  rw [A.tracePreserving, Matrix.trace_single_eq_same]

/-- Linearly select the first or second box map from `PairMap d` and lift it onto `Fin d × M`. -/
def selectLift {d : ℕ} (M : Type) [Fintype M] [DecidableEq M] (second : Bool) :
    PairMap d →ₗ[ℂ] MatrixMap (Fin d × M) (Fin d × M) :=
  if second then
    ICO.OracleLift.liftLinear.comp (LinearMap.snd ℂ _ _)
  else
    ICO.OracleLift.liftLinear.comp (LinearMap.fst ℂ _ _)

private theorem liftMap_eq_prod_id_map {d : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    (C : Box d) :
    ICO.OracleLift.liftMap (M := M) C.map = (C.prod (Channel.idChannel M)).map := by
  rw [TC.prod_id_map_ofKraus M C.map_eq_ofKraus]
  change ICO.OracleLift.liftMap (M := M) C.map = ICO.AllChannelDilation.oracleMap (M := M) C.kraus
  rw [ICO.OracleLift.oracleMap_lift, ← C.map_eq_ofKraus]

private theorem selectLift_channel {d : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    (second : Bool) (A B : Box d) :
    selectLift M second (A.map, B.map) =
      ((if second then B else A).prod (Channel.idChannel M)).map := by
  cases second <;> simp [selectLift, ICO.OracleLift.liftLinear, liftMap_eq_prod_id_map]

/-- Right composition as a `ℂ`-linear map between matrix-map spaces. -/
private def compRightLinear {B C O : Type} [Fintype B] [Fintype C] [Fintype O]
    [DecidableEq B] [DecidableEq C] [DecidableEq O] (Φ : MatrixMap B C) :
    MatrixMap C O →ₗ[ℂ] MatrixMap B O where
  toFun Ψ := Ψ.comp Φ
  map_add' _ _ := LinearMap.add_comp _ _ _
  map_smul' _ _ := LinearMap.smul_comp _ _ _

/-- Prepend one query slot (`slot 0`) to a `q`-slot multilinear map. -/
private def queryConsMultilinear {d q : ℕ} {M O : Type} [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] (second : Bool)
    (g : MultilinearMap ℂ (fun _ : Fin q => PairMap d) (MatrixMap (Fin d × M) O)) :
    MultilinearMap ℂ (fun _ : Fin (q + 1) => PairMap d) (MatrixMap (Fin d × M) O) where
  toFun v := (g (fun i => v i.succ)).comp (selectLift M second (v 0))
  map_update_add' := by
    intro dec v j x y
    have hdec : dec = instDecidableEqFin (q + 1) := Subsingleton.elim _ _
    subst hdec
    cases j using Fin.cases with
    | zero =>
      have htail : ∀ z, (fun i : Fin q => Function.update v 0 z i.succ) = fun i => v i.succ :=
        fun z => funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) z v
      simp only [htail, Function.update_self, map_add, LinearMap.comp_add]
    | succ k =>
      have hzero : ∀ z, Function.update v k.succ z 0 = v 0 :=
        fun z => Function.update_of_ne (Fin.succ_ne_zero k).symm z v
      have htail : ∀ z, (fun i : Fin q => Function.update v k.succ z i.succ) =
          Function.update (fun i : Fin q => v i.succ) k z := fun z => by
        funext i
        by_cases hi : i = k
        · subst hi
          simp only [Function.update_self]
        · have hne : i.succ ≠ k.succ := fun h => hi (Fin.succ_injective _ h)
          rw [Function.update_of_ne hne, Function.update_of_ne hi]
      simp only [hzero, htail, g.map_update_add, LinearMap.add_comp]
  map_update_smul' := by
    intro dec v j c x
    have hdec : dec = instDecidableEqFin (q + 1) := Subsingleton.elim _ _
    subst hdec
    cases j using Fin.cases with
    | zero =>
      have htail : ∀ z, (fun i : Fin q => Function.update v 0 z i.succ) = fun i => v i.succ :=
        fun z => funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) z v
      simp only [htail, Function.update_self, map_smul, LinearMap.comp_smul]
    | succ k =>
      have hzero : ∀ z, Function.update v k.succ z 0 = v 0 :=
        fun z => Function.update_of_ne (Fin.succ_ne_zero k).symm z v
      have htail : ∀ z, (fun i : Fin q => Function.update v k.succ z i.succ) =
          Function.update (fun i : Fin q => v i.succ) k z := fun z => by
        funext i
        by_cases hi : i = k
        · subst hi
          simp only [Function.update_self]
        · have hne : i.succ ≠ k.succ := fun h => hi (Fin.succ_injective _ h)
          rw [Function.update_of_ne hne, Function.update_of_ne hi]
      simp only [hzero, htail, g.map_update_smul, LinearMap.smul_comp]

/-- Multilinear representation of an adaptive query tree of budget `q`. -/
def treeMultilinear {d q : ℕ} [NeZero d] {M O B : Type}
    [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O] [Fintype B] [DecidableEq B]
    (t : ICO.BudgetQueryTree.Tree (Fin d × M) O q B) :
    MultilinearMap ℂ (fun _ : Fin q => PairMap d) (MatrixMap B O) := by
  induction t with
  | @stop q _ _ _ after =>
      exact (MultilinearMap.mkPiRing ℂ (Fin q) after.map).compLinearMap (fun _ => pairNorm)
  | query second _ ih =>
      exact queryConsMultilinear second ih
  | node I _ ih =>
      exact ∑ l, (compRightLinear (ICO.InstrumentCompression.branchMap I l)).compMultilinearMap
        (ih l)

/-- Slot-by-slot channel evaluation of an adaptive query tree on arbitrary channel sequences. -/
def treeChannelSlots {d q : ℕ} {M O B : Type}
    [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O] [Fintype B] [DecidableEq B]
    (t : ICO.BudgetQueryTree.Tree (Fin d × M) O q B) :
    (Fin q → Box d) → (Fin q → Box d) → Channel B O := by
  induction t with
  | stop after =>
      exact fun _ _ => after
  | query second _ ih =>
      exact fun A B_ch =>
        (ih (fun i => A i.succ) (fun i => B_ch i.succ)).comp
          ((if second then B_ch 0 else A 0).prod (Channel.idChannel M))
  | node I _ ih =>
      exact fun A B_ch =>
        ICO.InstrumentCompression.adaptiveChannel I (fun l => ih l A B_ch)

/-- On any sequence of CPTP channels, `treeMultilinear` agrees with the genuine channel
`treeChannelSlots`. -/
theorem treeMultilinear_channels {d q : ℕ} [NeZero d] {M O B : Type}
    [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O] [Fintype B] [DecidableEq B]
    (t : ICO.BudgetQueryTree.Tree (Fin d × M) O q B) (A B_ch : Fin q → Box d) :
    treeMultilinear t (fun i => ((A i).map, (B_ch i).map)) =
      (treeChannelSlots t A B_ch).map := by
  induction t with
  | stop after =>
    change ((MultilinearMap.mkPiRing ℂ (Fin _) after.map).compLinearMap (fun _ => pairNorm))
      (fun i => ((A i).map, (B_ch i).map)) = after.map
    simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply,
      pairNorm_channel, Finset.prod_const_one, one_smul]
  | query second after ih =>
    change (treeMultilinear after (fun i => ((A i.succ).map, (B_ch i.succ).map))).comp
        (selectLift M second ((A 0).map, (B_ch 0).map)) = _
    rw [ih (fun i => A i.succ) (fun i => B_ch i.succ), selectLift_channel]
    rfl
  | node I next ih =>
    change (∑ l, (compRightLinear (ICO.InstrumentCompression.branchMap I l)).compMultilinearMap
        (treeMultilinear (next l))) (fun i => ((A i).map, (B_ch i).map)) =
      ∑ l, (treeChannelSlots (next l) A B_ch).map.comp (ICO.InstrumentCompression.branchMap I l)
    rw [MultilinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    change (treeMultilinear (next l) (fun i => ((A i).map, (B_ch i).map))).comp _ = _
    rw [ih l A B_ch]

/-- On constant channel sequences, `treeChannelSlots` recovers `Tree.channel`. -/
theorem treeChannelSlots_const {d q : ℕ} {M O B : Type}
    [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O] [Fintype B] [DecidableEq B]
    (t : ICO.BudgetQueryTree.Tree (Fin d × M) O q B) (A B_ch : Box d) :
    treeChannelSlots t (fun _ => A) (fun _ => B_ch) =
      t.channel (A.prod (Channel.idChannel M)) (B_ch.prod (Channel.idChannel M)) := by
  induction t with
  | stop after => rfl
  | query second after ih =>
    change (treeChannelSlots after (fun _ => A) (fun _ => B_ch)).comp
        ((if second then B_ch else A).prod (Channel.idChannel M)) =
      (after.channel (A.prod (Channel.idChannel M)) (B_ch.prod (Channel.idChannel M))).comp
        (if second then B_ch.prod (Channel.idChannel M) else A.prod (Channel.idChannel M))
    rw [ih]
    cases second <;> rfl
  | node I next ih =>
    change ICO.InstrumentCompression.adaptiveChannel I
        (fun l => treeChannelSlots (next l) (fun _ => A) (fun _ => B_ch)) =
      ICO.InstrumentCompression.adaptiveChannel I
        (fun l => (next l).channel (A.prod (Channel.idChannel M)) (B_ch.prod (Channel.idChannel M)))
    congr 1
    funext l
    exact ih l

/-- Linear readout of the classical diagonal probabilities of a state-preparation map. -/
private def diagReadout {O : Type} [Fintype O] [DecidableEq O] :
    MatrixMap PUnit O →ₗ[ℂ] (O → ℂ) where
  toFun Φ := fun o => Φ (1 : CMatrix PUnit) o o
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Explicit embedding of any finite adaptive query tree into `V2.PairLaw`**, preserving the
exact query cap `q` and classical output probability distribution. -/
def tree_to_pairLaw {d q : ℕ} [NeZero d] {M O : Type}
    [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
    (T : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit) : PairLaw d q O where
  out := diagReadout.compMultilinearMap (treeMultilinear T)
  nonneg A B o := by
    change 0 ≤ treeMultilinear T (fun i => ((A i).map, (B i).map)) 1 o o
    rw [treeMultilinear_channels]
    exact ((treeChannelSlots T A B).mapsPositive 1 Matrix.PosSemidef.one).diag_nonneg
  total A B := by
    change ∑ o : O, treeMultilinear T (fun i => ((A i).map, (B i).map)) 1 o o = 1
    rw [treeMultilinear_channels]
    have htr := (treeChannelSlots T A B).tracePreserving (1 : CMatrix PUnit)
    simpa [Matrix.trace] using htr

/-- The embedded `PairLaw` has the exact same diagonal output distribution as `circuitState`. -/
theorem tree_to_pairLaw_out_eq_circuitState {d q : ℕ} [NeZero d] {M O : Type}
    [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
    (T : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) (o : O) :
    (tree_to_pairLaw T).out (fun _ => (MatrixMap.ofKraus KA, MatrixMap.ofKraus KB)) o =
      circuitState T KA KB hKA hKB o o := by
  let CA : Box d := ICO.EmbeddingChannels.krausChannel KA hKA
  let CB : Box d := ICO.EmbeddingChannels.krausChannel KB hKB
  have hA : CA.prod (Channel.idChannel M) =
      ICO.AllChannelDilation.oracleChannel (M := M) KA hKA :=
    TC.channel_ext (TC.prod_id_map_ofKraus M (TC.krausChannel_map KA hKA))
  have hB : CB.prod (Channel.idChannel M) =
      ICO.AllChannelDilation.oracleChannel (M := M) KB hKB :=
    TC.channel_ext (TC.prod_id_map_ofKraus M (TC.krausChannel_map KB hKB))
  change treeMultilinear T (fun _ => (CA.map, CB.map)) 1 o o = _
  rw [treeMultilinear_channels, treeChannelSlots_const, hA, hB]
  rfl

/-- The embedded `PairLaw` preserves `TD.estimateWithinProbability` verbatim. -/
theorem tree_to_pairLaw_estimateWithinProbability {d q : ℕ} [NeZero d] {M O : Type}
    [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
    (T : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1)
    (est : O → ℝ) (x a : ℝ) :
    ∑ o ∈ Finset.univ.filter (fun o => |est o - x| ≤ a),
        ((tree_to_pairLaw T).out (fun _ => (MatrixMap.ofKraus KA, MatrixMap.ofKraus KB)) o).re =
      TD.estimateWithinProbability T KA KB hKA hKB est x a := by
  rw [TD.estimateWithinProbability_eq]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [tree_to_pairLaw_out_eq_circuitState]

/-- Consequently, every adaptive query tree estimating `value z U V` on `separated z d η`
automatically satisfies `1 / (3 * p) ≤ q`. -/
theorem tree_estimate_one_over_3p (z : MetricChoice) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {d : ℕ} (hsep : separated z d η) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp0 : 0 < p)
    {q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
    (T : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit) (est : O → ℝ)
    (hest : ∀ U V : Basis d,
      2 / 3 ≤ TD.estimateWithinProbability T
        (promiseDephasingKraus p (U : CMatrix (Fin d)))
        (promiseDephasingKraus p (V : CMatrix (Fin d)))
        (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp V)
        est (value z U V) η) :
    1 / (3 * p) ≤ (q : ℝ) := by
  have hd2 : 2 ≤ d := hsep.1
  haveI : NeZero d := ⟨by omega⟩
  refine pair_estimate_lower_bound z η hη0 hη1 d hsep p hp0 hp.2 (tree_to_pairLaw T) est ?_
  intro U V
  rw [← ofKraus_promiseDephasingKraus hp (U : CMatrix (Fin d)),
    ← ofKraus_promiseDephasingKraus hp (V : CMatrix (Fin d)),
    tree_to_pairLaw_estimateWithinProbability]
  exact hest U V

/-! ## 4. Ordinary-circuit lower bound on ALL eligible dimensions (`OrdinaryEstimateTarget`) -/

private theorem ordinary_combine {d₀ : ℕ} (hd₀ : 0 < d₀) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (z : MetricChoice) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hbig : ∀ d : ℕ, d₀ ≤ d → ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1), 0 < p →
      ∀ {q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
        (T : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit) (est : O → ℝ),
        (∀ U V : Basis d,
          2 / 3 ≤ TD.estimateWithinProbability T
            (promiseDephasingKraus p (U : CMatrix (Fin d)))
            (promiseDephasingKraus p (V : CMatrix (Fin d)))
            (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp V)
            est (value z U V) η) → c₁ * Real.sqrt d / p ≤ q) :
    ∃ c : ℝ, 0 < c ∧
      ∀ d : ℕ, separated z d η → ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1), 0 < p →
        ∀ {q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
          (T : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit) (est : O → ℝ),
          (∀ U V : Basis d,
            2 / 3 ≤ TD.estimateWithinProbability T
              (promiseDephasingKraus p (U : CMatrix (Fin d)))
              (promiseDephasingKraus p (V : CMatrix (Fin d)))
              (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp V)
              est (value z U V) η) → c * Real.sqrt d / p ≤ q := by
  have hd₀R : (0 : ℝ) < d₀ := by exact_mod_cast hd₀
  have hsd₀ : 0 < Real.sqrt d₀ := Real.sqrt_pos.mpr hd₀R
  have hc₂ : 0 < 1 / (3 * Real.sqrt d₀) := by positivity
  refine ⟨min c₁ (1 / (3 * Real.sqrt d₀)), lt_min hc₁ hc₂, ?_⟩
  intro d hsep p hp hp0 q M O _ _ _ _ T est hest
  rcases le_or_gt d₀ d with hge | hlt
  · have hq := hbig d hge p hp hp0 T est hest
    have hmul : min c₁ (1 / (3 * Real.sqrt d₀)) * Real.sqrt d / p ≤ c₁ * Real.sqrt d / p :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)) hp0.le
    exact hmul.trans hq
  · have hq := tree_estimate_one_over_3p z hη0 hη1 hsep hp hp0 T est hest
    have hsd : Real.sqrt d ≤ Real.sqrt d₀ := Real.sqrt_le_sqrt (by exact_mod_cast hlt.le)
    calc min c₁ (1 / (3 * Real.sqrt d₀)) * Real.sqrt d / p
        ≤ 1 / (3 * Real.sqrt d₀) * Real.sqrt d / p :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)) hp0.le
      _ ≤ 1 / (3 * Real.sqrt d₀) * Real.sqrt d₀ / p :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsd hc₂.le) hp0.le
      _ = 1 / (3 * p) := by
          have hne : Real.sqrt d₀ ≠ 0 := hsd₀.ne'
          field_simp
      _ ≤ (q : ℝ) := hq

/-- **v2 Corollary 20, ordinary-circuit lower bound (`OrdinaryEstimateTarget`).**
Covers ALL eligible dimensions `separated z d η` for both `MED²` (`2η < 1 - 1/d`) and `MED`
(`2η < √(1 - 1/d)`), combining `TDEstimationLowerBound` for `d ≥ d₀` with the Fourier
all-identity lower bound for `2 ≤ d < d₀`. -/
theorem ordinary_estimate_lower_bound (z : MetricChoice) : OrdinaryEstimateTarget z := by
  intro η hη0 hη1
  cases z with
  | squared =>
    obtain ⟨c₁, hc₁, hbig⟩ := TD.estimate_med2_lower_bound_explicit
    have hd₀ : 0 < TD.farDim (1 / 2 + η) := by
      have h144 : 144 ≤ TD.farDim (1 / 2 + η) := le_max_left _ _
      omega
    exact ordinary_combine hd₀ hc₁ .squared hη0 hη1 (hbig η hη1)
  | root =>
    obtain ⟨c₁, hc₁, hbig⟩ := TD.estimate_med_lower_bound_explicit
    have hd₀ : 0 < TD.farDim ((max (1 / 2 + η) 0) ^ 2) := by
      have h144 : 144 ≤ TD.farDim ((max (1 / 2 + η) 0) ^ 2) := le_max_left _ _
      omega
    exact ordinary_combine hd₀ hc₁ .root hη0 hη1 (hbig η hη1)

/-- Specialization of `ordinary_estimate_lower_bound` to `MED²`. -/
theorem ordinary_estimate_med2_lower_bound : OrdinaryEstimateTarget .squared :=
  ordinary_estimate_lower_bound .squared

/-- Specialization of `ordinary_estimate_lower_bound` to `MED`. -/
theorem ordinary_estimate_med_lower_bound : OrdinaryEstimateTarget .root :=
  ordinary_estimate_lower_bound .root

/-! ## 5. Switch-assisted upper bounds for `MED²` and `MED` -/

/-- The `MED²` estimator `2 F / s²` computed from `r` block-switch control outcomes. -/
def med2Est (p : ℝ) {r : ℕ} (ω : Fin r → Bool) : ℝ :=
  2 * minusFraction ω / (1 - (1 - p) ^ blockLength p) ^ 2

/-- The `MED` estimator `√(2 F / s²)`. -/
def medEst (p : ℝ) {r : ℕ} (ω : Fin r → Bool) : ℝ :=
  Real.sqrt (med2Est p ω)

/-- The unified block-switch estimator for metric `z`. -/
def switchEst (z : MetricChoice) (p : ℝ) {r : ℕ} (ω : Fin r → Bool) : ℝ :=
  match z with
  | .squared => med2Est p ω
  | .root => medEst p ω

/-- The `MED²` estimator is always nonnegative. -/
theorem med2Est_nonneg (p : ℝ) {r : ℕ} (ω : Fin r → Bool) : 0 ≤ med2Est p ω := by
  unfold med2Est minusFraction
  have hsum : 0 ≤ ∑ i : Fin r, (1 - outcome i ω) :=
    Finset.sum_nonneg fun i _ => sub_nonneg.mpr (outcome_bounded i ω).2
  have hfrac : 0 ≤ (∑ i : Fin r, (1 - outcome i ω)) / (r : ℝ) :=
    div_nonneg hsum (Nat.cast_nonneg r)
  exact div_nonneg (mul_nonneg (by norm_num) hfrac) (sq_nonneg _)

/-- Elementary square-root Hölder bound: `|√a - √b| ≤ √|a - b|` for `a, b ≥ 0`. -/
theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have hle : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → Real.sqrt y - Real.sqrt x ≤ Real.sqrt (y - x) := by
    intro x y hx hxy
    have hsqx : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
    have hmul : x ≤ Real.sqrt y * Real.sqrt x := by
      calc x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx).symm
        _ ≤ Real.sqrt y * Real.sqrt x := mul_le_mul_of_nonneg_right hsqx (Real.sqrt_nonneg x)
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : (Real.sqrt y - Real.sqrt x) ^ 2 = y + x - 2 * (Real.sqrt y * Real.sqrt x) := by
      have hsy : Real.sqrt y ^ 2 = y := Real.sq_sqrt (hx.trans hxy)
      have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
      nlinarith
    linarith
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hab)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hle ha hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hle hb hba

private theorem trace_mul_nonneg_of_posSemidef {N : Type} [Fintype N] [DecidableEq N]
    {X E : Matrix N N ℂ} (hX : X.PosSemidef) (hE : E.PosSemidef) :
    0 ≤ (X * E).trace := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  have htr : (X * E).trace = (B * E * Bᴴ).trace := by
    rw [hB, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [htr, Matrix.trace]
  exact Finset.sum_nonneg fun i _ => (hE.mul_mul_conjTranspose_same B).diag_nonneg

private def trialSlotEquiv (m r : ℕ) : Fin (2 * r * m) ≃ Fin r × (Fin m ⊕ Fin m) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, card_trial_slots]
    ring)

private def trialSlotProj {d m r : ℕ} (k : Fin r × (Fin m ⊕ Fin m)) :
    PairMap d →ₗ[ℂ] MatrixMap (Fin d) (Fin d) :=
  match k.2 with
  | Sum.inl _ => LinearMap.fst ℂ _ _
  | Sum.inr _ => LinearMap.snd ℂ _ _

private def outcomeReadout {d r : ℕ} :
    Matrix (Fin r → Fin d ⊕ Fin d) (Fin r → Fin d ⊕ Fin d) ℂ →ₗ[ℂ] ((Fin r → Bool) → ℂ) where
  toFun X := fun ω => (X * NoiseExtrasAux.outcomeEffect (n := Fin d) ω).trace
  map_add' X Y := by
    funext ω
    simp only [Pi.add_apply, Matrix.add_mul, Matrix.trace_add]
  map_smul' c X := by
    funext ω
    simp only [Pi.smul_apply, Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply]

/-- The `r`-trial block-switch protocol (`m` calls per block, `2 * r * m` calls total) packaged
as a `V2.PairLaw`, directly realizing the `QueryProcess` of `two_device_trials_process`. -/
def blockSwitch_to_pairLaw (d m r : ℕ) [NeZero d] :
    PairLaw d (2 * r * m) (Fin r → Bool) where
  out := outcomeReadout.compMultilinearMap
    (((NoiseExtrasAux.tensorProcess (blockTrialProcess (n := Fin d) m) r).out.domDomCongr
      (trialSlotEquiv m r).symm).compLinearMap
      (fun i => trialSlotProj (trialSlotEquiv m r i)))
  nonneg A B ω := by
    let e := trialSlotEquiv m r
    let Φ : Fin r × (Fin m ⊕ Fin m) → Box d := fun k =>
      match k.2 with
      | Sum.inl _ => A (e.symm k)
      | Sum.inr _ => B (e.symm k)
    have harg : (fun k : Fin r × (Fin m ⊕ Fin m) =>
        trialSlotProj (e (e.symm k)) ((A (e.symm k)).map, (B (e.symm k)).map)) =
        fun k => (Φ k).map := by
      funext k
      rw [e.apply_symm_apply]
      cases hk : k.2 <;> simp [Φ, trialSlotProj, hk]
    change 0 ≤ (((NoiseExtrasAux.tensorProcess (blockTrialProcess (n := Fin d) m) r).out
        (fun k => trialSlotProj (e (e.symm k)) ((A (e.symm k)).map, (B (e.symm k)).map))) *
        NoiseExtrasAux.outcomeEffect (n := Fin d) ω).trace
    rw [harg]
    exact trace_mul_nonneg_of_posSemidef
      ((NoiseExtrasAux.tensorProcess (blockTrialProcess (n := Fin d) m) r).out_posSemidef Φ)
      (NoiseExtrasAux.tensorPi_posSemidef fun k => (controlMeasurement (n := Fin d)).pos (ω k))
  total A B := by
    let e := trialSlotEquiv m r
    let Φ : Fin r × (Fin m ⊕ Fin m) → Box d := fun k =>
      match k.2 with
      | Sum.inl _ => A (e.symm k)
      | Sum.inr _ => B (e.symm k)
    have harg : (fun k : Fin r × (Fin m ⊕ Fin m) =>
        trialSlotProj (e (e.symm k)) ((A (e.symm k)).map, (B (e.symm k)).map)) =
        fun k => (Φ k).map := by
      funext k
      rw [e.apply_symm_apply]
      cases hk : k.2 <;> simp [Φ, trialSlotProj, hk]
    change ∑ ω : Fin r → Bool,
        (((NoiseExtrasAux.tensorProcess (blockTrialProcess (n := Fin d) m) r).out
          (fun k => trialSlotProj (e (e.symm k)) ((A (e.symm k)).map, (B (e.symm k)).map))) *
          NoiseExtrasAux.outcomeEffect (n := Fin d) ω).trace = 1
    rw [harg, ← Matrix.trace_sum, ← Matrix.mul_sum, NoiseExtrasAux.sum_outcomeEffect,
      Matrix.mul_one]
    exact (NoiseExtrasAux.tensorProcess (blockTrialProcess (n := Fin d) m) r).out_trace Φ

/-- Exact agreement between `blockSwitch_to_pairLaw`, the `QueryProcess` of
`two_device_trials_process`, and the `repetitions` Bernoulli-trial distribution. -/
theorem blockSwitch_to_pairLaw_prob_eq (d m r : ℕ) [NeZero d]
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (K : ι → CMatrix (Fin d)) (L : κ → CMatrix (Fin d))
    (hK : ∑ i, (K i)ᴴ * K i = 1) (hL : ∑ j, (L j)ᴴ * L j = 1)
    (T : Finset (Fin r → Bool)) :
    (∑ ω ∈ T, ((blockSwitch_to_pairLaw d m r).out
        (fun _ => (MatrixMap.ofKraus K, MatrixMap.ofKraus L)) ω).re =
      (((NoiseExtrasAux.tensorProcess (blockTrialProcess (n := Fin d) m) r).out fun k =>
          Sum.elim (fun _ => MatrixMap.ofKraus K) (fun _ => MatrixMap.ofKraus L) k.2) *
        NoiseExtrasAux.eventEffect (n := Fin d) T).trace.re) ∧
    ((((NoiseExtrasAux.tensorProcess (blockTrialProcess (n := Fin d) m) r).out fun k =>
          Sum.elim (fun _ => MatrixMap.ofKraus K) (fun _ => MatrixMap.ofKraus L) k.2) *
        NoiseExtrasAux.eventEffect (n := Fin d) T).trace.re =
      (repetitions r ((controlMeasurement (n := Fin d)).prob
          (switchedState (blockKraus K m) (blockKraus L m)
            (blockKraus_complete K hK m) (blockKraus_complete L hL m) mixedState) true)
          (POVM.prob_le_one _ _ _)).real ↑T) := by
  have harg : (fun k : Fin r × (Fin m ⊕ Fin m) =>
      trialSlotProj (trialSlotEquiv m r ((trialSlotEquiv m r).symm k))
        (MatrixMap.ofKraus K, MatrixMap.ofKraus L)) =
      fun k => Sum.elim (fun _ => MatrixMap.ofKraus K) (fun _ => MatrixMap.ofKraus L) k.2 := by
    funext k
    rw [(trialSlotEquiv m r).apply_symm_apply]
    cases hk : k.2 <;> simp [trialSlotProj, hk]
  constructor
  · change ∑ ω ∈ T, (((NoiseExtrasAux.tensorProcess (blockTrialProcess (n := Fin d) m) r).out
        (fun k => trialSlotProj (trialSlotEquiv m r ((trialSlotEquiv m r).symm k))
          (MatrixMap.ofKraus K, MatrixMap.ofKraus L))) *
        NoiseExtrasAux.outcomeEffect (n := Fin d) ω).trace.re = _
    rw [harg, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
    rfl
  · rw [NoiseExtrasAux.repetitions_real_finset, NoiseExtrasAux.two_device_trace K L hK hL m r T]

private theorem repetitions_prob_compl_ge {r : ℕ} (q : NNReal) (hq : q ≤ 1)
    (A B : Set (Fin r → Bool)) (hsub : Aᶜ ⊆ B) (hB : (repetitions r q hq).real B ≤ 1 / 3) :
    2 / 3 ≤ (repetitions r q hq).real A := by
  have hmeasA : MeasurableSet A := A.toFinite.measurableSet
  have hmeasAc : MeasurableSet Aᶜ := Aᶜ.toFinite.measurableSet
  have hunion := measureReal_union (μ := repetitions r q hq) disjoint_compl_right hmeasAc
  rw [Set.union_compl_self, probReal_univ] at hunion
  have hmono : (repetitions r q hq).real Aᶜ ≤ (repetitions r q hq).real B :=
    measureReal_mono hsub
  linarith

/-- **v2 Corollary 20, switch-assisted upper bound for `MED²` (`O(1 / (η² p))` calls).**
The trial count `r`, block-switch `QueryProcess` `Q` (matching `two_device_trials_process`),
single `U,V`-independent POVM `E_out`, `PairLaw` `P`, and estimator `est` are all fixed before
the unknown bases `(U, V)`, and achieve error `≤ η` with probability `≥ 2/3` using
`2 * r * blockLength p ≤ 4 * (23 / η² + 1) / p` calls. -/
theorem med2_estimate_upper_bound {d : ℕ} [NeZero d] {p η : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hη : 0 < η) :
    ∃ (r : ℕ)
      (Q : QueryProcess (Fin d) (Fin r → Fin d ⊕ Fin d)
        (Fin r × (Fin (blockLength p) ⊕ Fin (blockLength p))))
      (E_out : (Fin r → Bool) →
        Matrix (Fin r → Fin d ⊕ Fin d) (Fin r → Fin d ⊕ Fin d) ℂ)
      (P : PairLaw d (2 * r * blockLength p) (Fin r → Bool))
      (est : (Fin r → Bool) → ℝ),
      Fintype.card (Fin r × (Fin (blockLength p) ⊕ Fin (blockLength p))) =
        2 * r * blockLength p ∧
      ((2 * r * blockLength p : ℕ) : ℝ) ≤ 4 * (23 / η ^ 2 + 1) / p ∧
      (∀ ω, 0 ≤ E_out ω) ∧
      (∑ ω, E_out ω = 1) ∧
      (∀ U V : Basis d,
        2 / 3 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => |est ω - med2 (U : CMatrix (Fin d)) V| ≤ η),
          (P.out (fun _ => (promiseDephasing p (U : CMatrix (Fin d)),
            promiseDephasing p (V : CMatrix (Fin d)))) ω).re) ∧
      (∀ (U V : Basis d) {ι κ : Type} [Fintype ι] [Fintype κ]
        (K : ι → CMatrix (Fin d)) (L : κ → CMatrix (Fin d))
        (hK : ∑ i, (K i)ᴴ * K i = 1) (hL : ∑ j, (L j)ᴴ * L j = 1),
        MatrixMap.ofKraus K = promiseDephasing p (U : CMatrix (Fin d)) →
        MatrixMap.ofKraus L = promiseDephasing p (V : CMatrix (Fin d)) →
        let S : Finset (Fin r → Bool) :=
          Finset.univ.filter fun ω => |est ω - med2 (U : CMatrix (Fin d)) V| ≤ η
        (repetitions r ((controlMeasurement (n := Fin d)).prob
            (switchedState (blockKraus K (blockLength p)) (blockKraus L (blockLength p))
              (blockKraus_complete K hK _) (blockKraus_complete L hL _) mixedState) true)
            (POVM.prob_le_one _ _ _)).real ↑S =
          ((Q.out fun k => Sum.elim (fun _ => MatrixMap.ofKraus K)
              (fun _ => MatrixMap.ofKraus L) k.2) * (∑ ω ∈ S, E_out ω)).trace.re ∧
        2 / 3 ≤ ((Q.out fun k => Sum.elim (fun _ => MatrixMap.ofKraus K)
            (fun _ => MatrixMap.ofKraus L) k.2) * (∑ ω ∈ S, E_out ω)).trace.re) := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1⟩
  obtain ⟨hr, hcount⟩ := med2_estimate_calls hp0 hp1 hη
  let r : ℕ := ⌈23 / η ^ 2⌉₊
  refine ⟨r, NoiseExtrasAux.tensorProcess (blockTrialProcess (n := Fin d) (blockLength p)) r,
    NoiseExtrasAux.outcomeEffect (n := Fin d), blockSwitch_to_pairLaw d (blockLength p) r,
    med2Est p, ?_, hcount, ?_, NoiseExtrasAux.sum_outcomeEffect r, ?_, ?_⟩
  · rw [card_trial_slots]
    ring
  · intro ω
    exact Matrix.nonneg_iff_posSemidef.mpr
      (NoiseExtrasAux.tensorPi_posSemidef fun k => (controlMeasurement (n := Fin d)).pos (ω k))
  · intro U V
    let K := promiseDephasingKraus p (U : CMatrix (Fin d))
    let L := promiseDephasingKraus p (V : CMatrix (Fin d))
    have hK := promiseDephasingKraus_complete hp U
    have hL := promiseDephasingKraus_complete hp V
    have hKU := ofKraus_promiseDephasingKraus hp (U : CMatrix (Fin d))
    have hLV := ofKraus_promiseDephasingKraus hp (V : CMatrix (Fin d))
    let S : Finset (Fin r → Bool) :=
      Finset.univ.filter fun ω => |med2Est p ω - med2 (U : CMatrix (Fin d)) V| ≤ η
    rw [← hKU, ← hLV]
    obtain ⟨h1, h2⟩ := blockSwitch_to_pairLaw_prob_eq d (blockLength p) r K L hK hL S
    rw [h1, h2]
    have hfail := med2_estimate hp0 hp1 U V K L hK hL hKU hLV hη r hr
    refine repetitions_prob_compl_ge _ _ (↑S) _ ?_ hfail
    intro ω hω
    simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ,
      true_and, not_le] at hω
    exact hω.le
  · intro U V ι κ _ _ K L hK hL hKU hLV
    let S : Finset (Fin r → Bool) :=
      Finset.univ.filter fun ω => |med2Est p ω - med2 (U : CMatrix (Fin d)) V| ≤ η
    obtain ⟨_, h2⟩ := blockSwitch_to_pairLaw_prob_eq d (blockLength p) r K L hK hL S
    have hfail := med2_estimate hp0 hp1 U V K L hK hL hKU hLV hη r hr
    have hsucc : 2 / 3 ≤ (repetitions r ((controlMeasurement (n := Fin d)).prob
        (switchedState (blockKraus K (blockLength p)) (blockKraus L (blockLength p))
          (blockKraus_complete K hK _) (blockKraus_complete L hL _) mixedState) true)
        (POVM.prob_le_one _ _ _)).real ↑S := by
      refine repetitions_prob_compl_ge _ _ (↑S) _ ?_ hfail
      intro ω hω
      simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ,
        true_and, not_le] at hω
      exact hω.le
    exact ⟨h2.symm, h2.symm ▸ hsucc⟩

/-- **v2 Corollary 20, switch-assisted upper bound for `MED` (`O(1 / (η⁴ p))` calls).**
Estimates `MED²(U, V)` to accuracy `δ = η²` and takes the nonnegative square root, using
`|√a - √b| ≤ √|a - b|` to achieve additive error `≤ η` with probability `≥ 2/3` in
`2 * r * blockLength p ≤ 4 * (23 / η⁴ + 1) / p` calls, linked directly to
`two_device_trials_process` and `blockSwitch_to_pairLaw`. -/
theorem med_estimate_upper_bound {d : ℕ} [NeZero d] {p η : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hη : 0 < η) :
    ∃ (r : ℕ)
      (Q : QueryProcess (Fin d) (Fin r → Fin d ⊕ Fin d)
        (Fin r × (Fin (blockLength p) ⊕ Fin (blockLength p))))
      (E_out : (Fin r → Bool) →
        Matrix (Fin r → Fin d ⊕ Fin d) (Fin r → Fin d ⊕ Fin d) ℂ)
      (P : PairLaw d (2 * r * blockLength p) (Fin r → Bool))
      (est : (Fin r → Bool) → ℝ),
      Fintype.card (Fin r × (Fin (blockLength p) ⊕ Fin (blockLength p))) =
        2 * r * blockLength p ∧
      ((2 * r * blockLength p : ℕ) : ℝ) ≤ 4 * (23 / η ^ 4 + 1) / p ∧
      (∀ ω, 0 ≤ E_out ω) ∧
      (∑ ω, E_out ω = 1) ∧
      (∀ U V : Basis d,
        2 / 3 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => |est ω - TD.med (U : CMatrix (Fin d)) V| ≤ η),
          (P.out (fun _ => (promiseDephasing p (U : CMatrix (Fin d)),
            promiseDephasing p (V : CMatrix (Fin d)))) ω).re) ∧
      (∀ (U V : Basis d) {ι κ : Type} [Fintype ι] [Fintype κ]
        (K : ι → CMatrix (Fin d)) (L : κ → CMatrix (Fin d))
        (hK : ∑ i, (K i)ᴴ * K i = 1) (hL : ∑ j, (L j)ᴴ * L j = 1),
        MatrixMap.ofKraus K = promiseDephasing p (U : CMatrix (Fin d)) →
        MatrixMap.ofKraus L = promiseDephasing p (V : CMatrix (Fin d)) →
        let S : Finset (Fin r → Bool) :=
          Finset.univ.filter fun ω => |est ω - TD.med (U : CMatrix (Fin d)) V| ≤ η
        (repetitions r ((controlMeasurement (n := Fin d)).prob
            (switchedState (blockKraus K (blockLength p)) (blockKraus L (blockLength p))
              (blockKraus_complete K hK _) (blockKraus_complete L hL _) mixedState) true)
            (POVM.prob_le_one _ _ _)).real ↑S =
          ((Q.out fun k => Sum.elim (fun _ => MatrixMap.ofKraus K)
              (fun _ => MatrixMap.ofKraus L) k.2) * (∑ ω ∈ S, E_out ω)).trace.re ∧
        2 / 3 ≤ ((Q.out fun k => Sum.elim (fun _ => MatrixMap.ofKraus K)
            (fun _ => MatrixMap.ofKraus L) k.2) * (∑ ω ∈ S, E_out ω)).trace.re) := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1⟩
  have hη2 : 0 < η ^ 2 := by positivity
  obtain ⟨hr, hcount⟩ := med2_estimate_calls hp0 hp1 hη2
  have hcount' : ((2 * ⌈23 / (η ^ 2) ^ 2⌉₊ * blockLength p : ℕ) : ℝ) ≤ 4 * (23 / η ^ 4 + 1) / p := by
    calc ((2 * ⌈23 / (η ^ 2) ^ 2⌉₊ * blockLength p : ℕ) : ℝ)
        ≤ 4 * (23 / (η ^ 2) ^ 2 + 1) / p := hcount
      _ = 4 * (23 / η ^ 4 + 1) / p := by ring
  let r : ℕ := ⌈23 / (η ^ 2) ^ 2⌉₊
  have hsub_fail : ∀ (U V : Basis d) (ω : Fin r → Bool),
      η < |medEst p ω - TD.med (U : CMatrix (Fin d)) V| →
      η ^ 2 ≤ |med2Est p ω - med2 (U : CMatrix (Fin d)) V| := by
    intro U V ω hgt
    by_contra hlt
    have hlt' : |med2Est p ω - med2 (U : CMatrix (Fin d)) V| < η ^ 2 := lt_of_not_ge hlt
    have hle : |medEst p ω - TD.med (U : CMatrix (Fin d)) V| ≤ η := by
      calc |medEst p ω - TD.med (U : CMatrix (Fin d)) V|
          ≤ Real.sqrt |med2Est p ω - med2 (U : CMatrix (Fin d)) V| :=
            abs_sqrt_sub_sqrt_le (med2Est_nonneg p ω) (OrdTest.otMed2_nonneg U V)
        _ ≤ Real.sqrt (η ^ 2) := Real.sqrt_le_sqrt hlt'.le
        _ = η := Real.sqrt_sq hη.le
    linarith
  refine ⟨r, NoiseExtrasAux.tensorProcess (blockTrialProcess (n := Fin d) (blockLength p)) r,
    NoiseExtrasAux.outcomeEffect (n := Fin d), blockSwitch_to_pairLaw d (blockLength p) r,
    medEst p, ?_, hcount', ?_, NoiseExtrasAux.sum_outcomeEffect r, ?_, ?_⟩
  · rw [card_trial_slots]
    ring
  · intro ω
    exact Matrix.nonneg_iff_posSemidef.mpr
      (NoiseExtrasAux.tensorPi_posSemidef fun k => (controlMeasurement (n := Fin d)).pos (ω k))
  · intro U V
    let K := promiseDephasingKraus p (U : CMatrix (Fin d))
    let L := promiseDephasingKraus p (V : CMatrix (Fin d))
    have hK := promiseDephasingKraus_complete hp U
    have hL := promiseDephasingKraus_complete hp V
    have hKU := ofKraus_promiseDephasingKraus hp (U : CMatrix (Fin d))
    have hLV := ofKraus_promiseDephasingKraus hp (V : CMatrix (Fin d))
    let S : Finset (Fin r → Bool) :=
      Finset.univ.filter fun ω => |medEst p ω - TD.med (U : CMatrix (Fin d)) V| ≤ η
    rw [← hKU, ← hLV]
    obtain ⟨h1, h2⟩ := blockSwitch_to_pairLaw_prob_eq d (blockLength p) r K L hK hL S
    rw [h1, h2]
    have hfail := med2_estimate hp0 hp1 U V K L hK hL hKU hLV hη2 r hr
    refine repetitions_prob_compl_ge _ _ (↑S) _ ?_ hfail
    intro ω hω
    simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ,
      true_and, not_le] at hω
    exact hsub_fail U V ω hω
  · intro U V ι κ _ _ K L hK hL hKU hLV
    let S : Finset (Fin r → Bool) :=
      Finset.univ.filter fun ω => |medEst p ω - TD.med (U : CMatrix (Fin d)) V| ≤ η
    obtain ⟨_, h2⟩ := blockSwitch_to_pairLaw_prob_eq d (blockLength p) r K L hK hL S
    have hfail := med2_estimate hp0 hp1 U V K L hK hL hKU hLV hη2 r hr
    have hsucc : 2 / 3 ≤ (repetitions r ((controlMeasurement (n := Fin d)).prob
        (switchedState (blockKraus K (blockLength p)) (blockKraus L (blockLength p))
          (blockKraus_complete K hK _) (blockKraus_complete L hL _) mixedState) true)
        (POVM.prob_le_one _ _ _)).real ↑S := by
      refine repetitions_prob_compl_ge _ _ (↑S) _ ?_ hfail
      intro ω hω
      simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ,
        true_and, not_le] at hω
      exact hsub_fail U V ω hω
    exact ⟨h2.symm, h2.symm ▸ hsucc⟩

/-- Unified switch-assisted upper bound for Corollary 20 covering both `MED²` (`O(1 / (η² p))`)
and `MED` (`O(1 / (η⁴ p))`). -/
theorem switch_estimate_upper_bound (z : MetricChoice) {d : ℕ} [NeZero d] {p η : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hη : 0 < η) :
    ∃ (r : ℕ)
      (Q : QueryProcess (Fin d) (Fin r → Fin d ⊕ Fin d)
        (Fin r × (Fin (blockLength p) ⊕ Fin (blockLength p))))
      (E_out : (Fin r → Bool) →
        Matrix (Fin r → Fin d ⊕ Fin d) (Fin r → Fin d ⊕ Fin d) ℂ)
      (P : PairLaw d (2 * r * blockLength p) (Fin r → Bool))
      (est : (Fin r → Bool) → ℝ),
      Fintype.card (Fin r × (Fin (blockLength p) ⊕ Fin (blockLength p))) =
        2 * r * blockLength p ∧
      ((2 * r * blockLength p : ℕ) : ℝ) ≤
        4 * (23 / (match z with | .squared => η ^ 2 | .root => η ^ 4) + 1) / p ∧
      (∀ ω, 0 ≤ E_out ω) ∧
      (∑ ω, E_out ω = 1) ∧
      (∀ U V : Basis d,
        2 / 3 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => |est ω - value z U V| ≤ η),
          (P.out (fun _ => (promiseDephasing p (U : CMatrix (Fin d)),
            promiseDephasing p (V : CMatrix (Fin d)))) ω).re) ∧
      (∀ (U V : Basis d) {ι κ : Type} [Fintype ι] [Fintype κ]
        (K : ι → CMatrix (Fin d)) (L : κ → CMatrix (Fin d))
        (hK : ∑ i, (K i)ᴴ * K i = 1) (hL : ∑ j, (L j)ᴴ * L j = 1),
        MatrixMap.ofKraus K = promiseDephasing p (U : CMatrix (Fin d)) →
        MatrixMap.ofKraus L = promiseDephasing p (V : CMatrix (Fin d)) →
        let S : Finset (Fin r → Bool) :=
          Finset.univ.filter fun ω => |est ω - value z U V| ≤ η
        (repetitions r ((controlMeasurement (n := Fin d)).prob
            (switchedState (blockKraus K (blockLength p)) (blockKraus L (blockLength p))
              (blockKraus_complete K hK _) (blockKraus_complete L hL _) mixedState) true)
            (POVM.prob_le_one _ _ _)).real ↑S =
          ((Q.out fun k => Sum.elim (fun _ => MatrixMap.ofKraus K)
              (fun _ => MatrixMap.ofKraus L) k.2) * (∑ ω ∈ S, E_out ω)).trace.re ∧
        2 / 3 ≤ ((Q.out fun k => Sum.elim (fun _ => MatrixMap.ofKraus K)
            (fun _ => MatrixMap.ofKraus L) k.2) * (∑ ω ∈ S, E_out ω)).trace.re) := by
  cases z with
  | squared => exact med2_estimate_upper_bound hp0 hp1 hη
  | root => exact med_estimate_upper_bound hp0 hp1 hη

end
end Indefinite.V2
