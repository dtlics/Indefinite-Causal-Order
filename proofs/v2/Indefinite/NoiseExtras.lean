import Indefinite.ProcessBound
import Indefinite.TwoDevices

/-!
# Bookkeeping claims of Section 5.1 and Appendix I

* `med2_estimate_calls` (Appendix I): "Since `s` is known and bounded below, `O(1/p)` calls
  suffice to estimate the squared disturbance to any fixed additive accuracy with success
  probability at least `2/3`."  `TwoDevices.med2_estimate` is the accuracy statement for
  `r ≥ 23/δ²` trials of `2⌈1/p⌉` calls each; with `r = ⌈23/δ²⌉₊` the number of calls is at most
  `4(23/δ² + 1)/p`.
* `switch_test_is_process` (Section 5.1): the `r`-trial switch test of `BlockTest` (each trial
  switches two blocks of `m` calls) has the acceptance probability of a `QueryProcess` with `r(m + m)` calls: its acceptance
  probability (all `r` controls give `+1`) is `Re Tr(out · E)` for an effect `0 ≤ E ≤ 1`.  With
  `r = 12` and `m = ⌈1/p⌉` this is the test of `BlockTest.switch_test` (`24 m` calls), so the
  upper bound lies in the class of processes bounded by `ProcessBound.switch_lower_bound`.
* `process_fresh_basis` (Section 5.1): if a fresh Haar basis is drawn independently at each call,
  every process gives on average its output with the channel `M_p` in every slot.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory ICO.SwitchObservable ICO.SwitchExperiment ICO.SwitchSampling

namespace Indefinite
noncomputable section

/-- With `r = ⌈23/δ²⌉₊` trials (enough for `med2_estimate`) the two-device estimator makes
`2 r ⌈1/p⌉ ≤ 4(23/δ² + 1)/p` calls. -/
theorem med2_estimate_calls {p δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hδ : 0 < δ) :
    23 / δ ^ 2 ≤ (⌈23 / δ ^ 2⌉₊ : ℝ) ∧
      ((2 * ⌈23 / δ ^ 2⌉₊ * blockLength p : ℕ) : ℝ) ≤ 4 * (23 / δ ^ 2 + 1) / p := by
  have hx : (0 : ℝ) ≤ 23 / δ ^ 2 := by positivity
  refine ⟨Nat.le_ceil _, ?_⟩
  have hR : (⌈23 / δ ^ 2⌉₊ : ℝ) < 23 / δ ^ 2 + 1 := Nat.ceil_lt_add_one hx
  have hp' : (0 : ℝ) ≤ 1 / p := by positivity
  have hm : (blockLength p : ℝ) < 1 / p + 1 := Nat.ceil_lt_add_one hp'
  have h1p : 1 ≤ 1 / p := by
    rw [le_div_iff₀ hp0]
    linarith
  have hm2 : (blockLength p : ℝ) ≤ 2 / p := by
    have e : 2 / p = 1 / p + 1 / p := by ring
    linarith
  have hm0 : (0 : ℝ) ≤ (blockLength p : ℝ) := Nat.cast_nonneg _
  push_cast
  calc 2 * (⌈23 / δ ^ 2⌉₊ : ℝ) * (blockLength p : ℝ)
      ≤ 2 * (23 / δ ^ 2 + 1) * (2 / p) :=
        mul_le_mul (by linarith) hm2 hm0 (by positivity)
    _ = 4 * (23 / δ ^ 2 + 1) / p := by ring

namespace NoiseExtrasAux

variable {n : Type} [Fintype n] [DecidableEq n]

/-! ### Tensor products of `r` square matrices -/

/-- The tensor product `X₀ ⊗ ⋯ ⊗ X_{r-1}` of `r` matrices on `N`, as a matrix on `Fin r → N`. -/
def tensorPi {r : ℕ} {N : Type} (X : Fin r → Matrix N N ℂ) :
    Matrix (Fin r → N) (Fin r → N) ℂ :=
  Matrix.of fun x y => ∏ k, X k (x k) (y k)

theorem tensorPi_apply {r : ℕ} {N : Type} (X : Fin r → Matrix N N ℂ) (x y : Fin r → N) :
    tensorPi X x y = ∏ k, X k (x k) (y k) := rfl

theorem tensorPi_mul {r : ℕ} {N : Type} [Fintype N] (X Y : Fin r → Matrix N N ℂ) :
    tensorPi X * tensorPi Y = tensorPi fun k => X k * Y k := by
  ext x y
  simp only [tensorPi_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

theorem tensorPi_conjTranspose {r : ℕ} {N : Type} (X : Fin r → Matrix N N ℂ) :
    (tensorPi X)ᴴ = tensorPi fun k => (X k)ᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, tensorPi_apply, star_prod]

theorem tensorPi_trace {r : ℕ} {N : Type} [Fintype N] (X : Fin r → Matrix N N ℂ) :
    (tensorPi X).trace = ∏ k, (X k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorPi_apply]
  rw [Fintype.prod_sum]

/-- A tensor product of positive semidefinite matrices is positive semidefinite. -/
theorem tensorPi_posSemidef {r : ℕ} {N : Type} [Fintype N] [DecidableEq N]
    {X : Fin r → Matrix N N ℂ} (hX : ∀ k, (X k).PosSemidef) : (tensorPi X).PosSemidef := by
  have h : ∀ k, ∃ B : Matrix N N ℂ, X k = star B * B := fun k =>
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hX k).nonneg
  choose B hB using h
  have hT : tensorPi X = (tensorPi B)ᴴ * tensorPi B := by
    rw [tensorPi_conjTranspose, tensorPi_mul]
    congr 1
    funext k
    rw [hB k, Matrix.star_eq_conjTranspose]
  rw [hT]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-! ### `r` independent copies of a multilinear process -/

/-- The slots `(k, ·)` of an update of a family indexed by `Fin r × κ`. -/
theorem slice_update {κ M : Type} {r : ℕ} [DecidableEq (Fin r × κ)] [DecidableEq κ]
    (Φ : Fin r × κ → M) (k0 : Fin r) (s0 : κ) (v : M) (k : Fin r) :
    (fun s => Function.update Φ (k0, s0) v (k, s)) =
      if k = k0 then Function.update (fun s => Φ (k0, s)) s0 v else fun s => Φ (k, s) := by
  by_cases hk : k = k0
  · subst hk
    rw [if_pos rfl]
    funext s
    by_cases hs : s = s0
    · subst hs
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hs, Function.update_of_ne]
      intro h
      exact hs (congrArg Prod.snd h)
  · rw [if_neg hk]
    funext s
    rw [Function.update_of_ne]
    intro h
    exact hk (congrArg Prod.fst h)

/-- The product over the copies, after an update in slot `(k0, s0)`. -/
theorem prod_update_slice {κ M O : Type} [DecidableEq κ] [AddCommMonoid M] [Module ℂ M]
    {r : ℕ} [DecidableEq (Fin r × κ)] (Q : MultilinearMap ℂ (fun _ : κ => M) (Matrix O O ℂ))
    (Φ : Fin r × κ → M) (k0 : Fin r) (s0 : κ) (v : M) (a b : Fin r → O) :
    ∏ k, (Q fun s => Function.update Φ (k0, s0) v (k, s)) (a k) (b k) =
      (Q (Function.update (fun s => Φ (k0, s)) s0 v)) (a k0) (b k0) *
        ∏ k ∈ Finset.univ.erase k0, (Q fun s => Φ (k, s)) (a k) (b k) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k0)]
  congr 1
  · rw [slice_update Φ k0 s0 v k0, if_pos rfl]
  · refine Finset.prod_congr rfl fun k hk => ?_
    rw [slice_update Φ k0 s0 v k, if_neg (Finset.ne_of_mem_erase hk)]

/-- `r` independent copies of a matrix-valued multilinear map: the `k`-th copy uses the slots
`(k, ·)`, and the outputs are tensored. -/
def tensorOut {κ M O : Type} [DecidableEq κ] [AddCommMonoid M] [Module ℂ M] (r : ℕ)
    (Q : MultilinearMap ℂ (fun _ : κ => M) (Matrix O O ℂ)) :
    MultilinearMap ℂ (fun _ : Fin r × κ => M) (Matrix (Fin r → O) (Fin r → O) ℂ) where
  toFun Φ := tensorPi fun k => Q fun s => Φ (k, s)
  map_update_add' := by
    intro _ Φ i x y
    obtain ⟨k0, s0⟩ := i
    ext a b
    simp only [tensorPi_apply, Matrix.add_apply]
    rw [prod_update_slice, prod_update_slice, prod_update_slice, Q.map_update_add,
      Matrix.add_apply, add_mul]
  map_update_smul' := by
    intro _ Φ i c x
    obtain ⟨k0, s0⟩ := i
    ext a b
    simp only [tensorPi_apply, Matrix.smul_apply, smul_eq_mul]
    rw [prod_update_slice, prod_update_slice, Q.map_update_smul, Matrix.smul_apply, smul_eq_mul,
      mul_assoc]

/-- `r` independent copies of a process, the `k`-th copy in the slots `(k, ·)`. -/
def tensorProcess {κ O : Type} [Fintype κ] [DecidableEq κ] [Fintype O] [DecidableEq O]
    (Q : QueryProcess n O κ) (r : ℕ) : QueryProcess n (Fin r → O) (Fin r × κ) where
  out := tensorOut r Q.out
  out_posSemidef Φ := by
    change (tensorPi fun k => Q.out fun s => (Φ (k, s)).map).PosSemidef
    exact tensorPi_posSemidef fun k => Q.out_posSemidef fun s => Φ (k, s)
  out_trace Φ := by
    change (tensorPi fun k => Q.out fun s => (Φ (k, s)).map).trace = 1
    rw [tensorPi_trace]
    exact Finset.prod_eq_one fun k _ => Q.out_trace fun s => Φ (k, s)

/-! ### The acceptance probability -/

/-- All `m` Bernoulli trials succeed with probability `q^m`. -/
theorem allTrue_prob (m : ℕ) (q : NNReal) (hq : q ≤ 1) :
    (repetitions m q hq).real {ω | ∀ i, ω i = true} = (q : ℝ) ^ m := by
  have he : {ω : Fin m → Bool | ∀ i, ω i = true} = {fun _ => true} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  rw [he, measureReal_def]
  simp [repetitions, Measure.pi_singleton, PMF.bernoulli_apply]

/-- `Tr(AB)` is real for Hermitian `A`, `B`. -/
theorem trace_mul_im_eq_zero {N : Type} [Fintype N] {A B : Matrix N N ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (A * B).trace.im = 0 := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  have h2 : (star (A * B).trace).im = -((A * B).trace).im := Complex.conj_im _
  rw [h] at h2
  linarith

/-- `Pr[X_C = +1] = Tr(ρ_out · plusEffect)` as a complex number. -/
theorem plus_prob_eq_trace {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → Matrix n n ℂ) (B : κ → Matrix n n ℂ) (hA : ∑ i, (A i)ᴴ * A i = 1)
    (hB : ∑ j, (B j)ᴴ * B j = 1) (ρ : State n) :
    (((controlMeasurement (n := n)).prob (switchedState A B hA hB ρ) true : ℝ) : ℂ) =
      (switchOutput A B ρ.matrix * plusEffect).trace := by
  have hre := POVM.prob_eq_trace_re (controlMeasurement (n := n))
    (switchedState A B hA hB ρ) true
  have him : (switchOutput A B ρ.matrix * plusEffect).trace.im = 0 :=
    trace_mul_im_eq_zero (switchedState A B hA hB ρ).pos.isHermitian plusEffect_hermitian
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact hre
  · rw [Complex.ofReal_im, him]

end NoiseExtrasAux

/-- The `r`-trial switch test is a process with `r (m + m)` device calls: its acceptance
probability is `Re Tr(out · E)` for an effect `E`. -/
theorem switch_test_is_process {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (m r : ℕ) :
    ∃ (P : QueryProcess n (Fin r → n ⊕ n) (Fin r × (Fin m ⊕ Fin m)))
      (E : Matrix (Fin r → n ⊕ n) (Fin r → n ⊕ n) ℂ),
      0 ≤ E ∧ E ≤ 1 ∧
      ∀ {ι : Type} [Fintype ι] (K : ι → Matrix n n ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1),
        allPlusProbability K hK m r = ((P.out fun _ => MatrixMap.ofKraus K) * E).trace.re := by
  have hE0 : (NoiseExtrasAux.tensorPi fun _ : Fin r => (plusEffect (n := n))).PosSemidef :=
    NoiseExtrasAux.tensorPi_posSemidef fun _ => plusEffect_pos
  have hEE : (NoiseExtrasAux.tensorPi fun _ : Fin r => (plusEffect (n := n))) *
      NoiseExtrasAux.tensorPi (fun _ : Fin r => (plusEffect (n := n))) =
        NoiseExtrasAux.tensorPi fun _ : Fin r => (plusEffect (n := n)) := by
    rw [NoiseExtrasAux.tensorPi_mul]
    simp only [plusEffect_square]
  refine ⟨NoiseExtrasAux.tensorProcess (blockTrialProcess m) r,
    NoiseExtrasAux.tensorPi fun _ => plusEffect, Matrix.nonneg_iff_posSemidef.mpr hE0,
    Matrix.le_iff.mpr (MatrixMap.posSemidef_one_sub_of_posSemidef_idempotent _ hE0 hEE), ?_⟩
  intro ι _ K hK
  unfold allPlusProbability
  rw [NoiseExtrasAux.allTrue_prob]
  change _ = ((NoiseExtrasAux.tensorPi fun _ : Fin r =>
      (blockTrialProcess m).out fun _ => MatrixMap.ofKraus K) *
    NoiseExtrasAux.tensorPi fun _ : Fin r => (plusEffect (n := n))).trace.re
  rw [blockTrialProcess_out, NoiseExtrasAux.tensorPi_mul, NoiseExtrasAux.tensorPi_trace,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← NoiseExtrasAux.plus_prob_eq_trace (blockKraus K m) (blockKraus K m)
      (blockKraus_complete K hK m) (blockKraus_complete K hK m) mixedState,
    ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The number of calls of the `r`-trial test. -/
theorem card_trial_slots (m r : ℕ) : Fintype.card (Fin r × (Fin m ⊕ Fin m)) = r * (2 * m) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  ring

namespace NoiseExtrasAux

variable {n : Type} [Fintype n] [DecidableEq n]

/-! ### Expanding a multilinear process in the matrix-unit coordinates of each slot -/

/-- The coordinate `Φ(|i⟩⟨j|)_{kl}` of a linear map, `t = (i, j, k, l)`. -/
def coord (t : n × n × n × n) (Φ : MatrixMap n n) : ℂ :=
  Φ (Matrix.single t.1 t.2.1 1) t.2.2.1 t.2.2.2

/-- The elementary map `X ↦ X_{ij} |k⟩⟨l|`, `t = (i, j, k, l)`. -/
def unitMap (t : n × n × n × n) : MatrixMap n n where
  toFun X := X t.1 t.2.1 • Matrix.single t.2.2.1 t.2.2.2 (1 : ℂ)
  map_add' X Y := by simp only [Matrix.add_apply, add_smul]
  map_smul' c X := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul]

theorem unitMap_apply (t : n × n × n × n) (X : Matrix n n ℂ) :
    unitMap t X = X t.1 t.2.1 • Matrix.single t.2.2.1 t.2.2.2 (1 : ℂ) := rfl

theorem sum_single_mul (M : Matrix n n ℂ) (x : ℂ) (c e : n) :
    ∑ k, ∑ l, M k l * (x * Matrix.single k l (1 : ℂ) c e) = x * M c e := by
  have hrow : ∀ k, k ≠ c → ∑ l, M k l * (x * Matrix.single k l (1 : ℂ) c e) = 0 := by
    intro k hk
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Matrix.single_apply_of_row_ne hk, mul_zero, mul_zero]
  have hcol : ∀ l, l ≠ e → M c l * (x * Matrix.single c l (1 : ℂ) c e) = 0 := by
    intro l hl
    rw [Matrix.single_apply_of_col_ne c c hl, mul_zero, mul_zero]
  rw [Fintype.sum_eq_single c hrow, Fintype.sum_eq_single e hcol, Matrix.single_apply_same,
    mul_one, mul_comm]

/-- Every linear map is a combination of the elementary maps. -/
theorem decomp (Φ : MatrixMap n n) : Φ = ∑ t : n × n × n × n, coord t Φ • unitMap t := by
  apply LinearMap.ext
  intro X
  ext c e
  rw [MatrixMap.map_eq_sum_single Φ X]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, unitMap_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, coord, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sum_single_mul]

/-- A multilinear map of linear maps, expanded in the coordinates of every slot. -/
theorem expand {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M] [Module ℂ M]
    (f : MultilinearMap ℂ (fun _ : ι => MatrixMap n n) M) (Φ : ι → MatrixMap n n) :
    f Φ = ∑ β : ι → n × n × n × n, (∏ k, coord (β k) (Φ k)) • f fun k => unitMap (β k) := by
  have h : Φ = fun k => ∑ t : n × n × n × n, coord t (Φ k) • unitMap t :=
    funext fun k => decomp (Φ k)
  conv_lhs => rw [h]
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [MultilinearMap.map_smul_univ]

theorem expand_apply {O ι : Type} [Fintype O] [DecidableEq O] [Fintype ι] [DecidableEq ι]
    (P : QueryProcess n O ι) (Φ : ι → MatrixMap n n) (a b : O) :
    (P.out Φ) a b = ∑ β : ι → n × n × n × n,
      (∏ k, coord (β k) (Φ k)) * (P.out fun k => unitMap (β k)) a b := by
  rw [expand P.out Φ]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-! ### One slot: the Haar average of `E_{p,U}` is `M_p` entrywise -/

theorem dephasing_continuous (X : Matrix n n ℂ) :
    Continuous (fun U : Matrix.unitaryGroup n ℂ => dephasing (U : Matrix n n ℂ) X) := by
  have hU : Continuous (fun U : Matrix.unitaryGroup n ℂ => (U : Matrix n n ℂ)) :=
    continuous_subtype_val
  have hP : ∀ i : n, Continuous
      (fun U : Matrix.unitaryGroup n ℂ => basisProjection (U : Matrix n n ℂ) i) := by
    intro i
    show Continuous (fun U : Matrix.unitaryGroup n ℂ =>
      (U : Matrix n n ℂ) * Matrix.single i i 1 * (U : Matrix n n ℂ)ᴴ)
    exact (hU.matrix_mul continuous_const).matrix_mul hU.matrix_conjTranspose
  show Continuous (fun U : Matrix.unitaryGroup n ℂ =>
    ∑ i, basisProjection (U : Matrix n n ℂ) i * X * (basisProjection (U : Matrix n n ℂ) i)ᴴ)
  exact continuous_finsetSum _ fun i _ =>
    ((hP i).matrix_mul continuous_const).matrix_mul (hP i).matrix_conjTranspose

theorem promise_entry_continuous (p : ℝ) (Y : Matrix n n ℂ) (c e : n) :
    Continuous (fun U : Matrix.unitaryGroup n ℂ =>
      promiseDephasing p (U : Matrix n n ℂ) Y c e) := by
  have h : (fun U : Matrix.unitaryGroup n ℂ => promiseDephasing p (U : Matrix n n ℂ) Y c e) =
      fun U : Matrix.unitaryGroup n ℂ =>
        ((1 - p : ℝ) : ℂ) * Y c e + (p : ℂ) * dephasing (U : Matrix n n ℂ) Y c e := by
    funext U
    simp only [promiseDephasing, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  rw [h]
  exact continuous_const.add (continuous_const.mul ((dephasing_continuous Y).matrix_elem c e))

theorem haar_promise_entry [Nontrivial n] (p : ℝ) (Y : Matrix n n ℂ) (c e : n) :
    ∫ U, promiseDephasing p (U : Matrix n n ℂ) Y c e ∂unitaryHaarMeasure (a := n) =
      promiseDepolarizing p Y c e := by
  have hint : Integrable (fun U : Matrix.unitaryGroup n ℂ => dephasing (U : Matrix n n ℂ) Y c e)
      (unitaryHaarMeasure (a := n)) :=
    ((dephasing_continuous Y).matrix_elem c e).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : ∀ U : Matrix.unitaryGroup n ℂ, promiseDephasing p (U : Matrix n n ℂ) Y c e =
      ((1 - p : ℝ) : ℂ) * Y c e + (p : ℂ) * dephasing (U : Matrix n n ℂ) Y c e := by
    intro U
    simp only [promiseDephasing, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  have h2 : promiseDepolarizing p Y c e =
      ((1 - p : ℝ) : ℂ) * Y c e + (p : ℂ) * twirledDephasing Y c e := by
    simp only [promiseDepolarizing, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  simp only [h1]
  rw [integral_add (integrable_const _) (hint.const_mul _), integral_const, integral_const_mul,
    haar_average_dephasing, h2, probReal_univ, one_smul]

end NoiseExtrasAux

/-- A fresh Haar basis at each call: averaging the fixed-basis devices `E_{p,U_k}` over
independent Haar-random `U_k` gives the process with `M_p` in every slot (entrywise). -/
theorem process_fresh_basis {n : Type} [Fintype n] [DecidableEq n] [Nontrivial n]
    {O ι : Type} [Fintype O] [DecidableEq O] [Fintype ι] [DecidableEq ι]
    (P : QueryProcess n O ι) (p : ℝ) (a b : O) :
    ∫ U, (P.out fun k => promiseDephasing p (U k : Matrix n n ℂ)) a b
        ∂(Measure.pi fun _ : ι => unitaryHaarMeasure (a := n)) =
      (P.out fun _ => promiseDepolarizing p) a b := by
  have hint : ∀ t : n × n × n × n, Integrable
      (fun V : Matrix.unitaryGroup n ℂ =>
        NoiseExtrasAux.coord t (promiseDephasing p (V : Matrix n n ℂ)))
      (unitaryHaarMeasure (a := n)) := fun t =>
    (NoiseExtrasAux.promise_entry_continuous p (Matrix.single t.1 t.2.1 1) t.2.2.1
      t.2.2.2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have havg : ∀ t : n × n × n × n,
      ∫ V, NoiseExtrasAux.coord t (promiseDephasing p (V : Matrix n n ℂ))
          ∂unitaryHaarMeasure (a := n) =
        NoiseExtrasAux.coord t (promiseDepolarizing p) := fun t =>
    NoiseExtrasAux.haar_promise_entry p (Matrix.single t.1 t.2.1 1) t.2.2.1 t.2.2.2
  have hF : (fun U : ι → Matrix.unitaryGroup n ℂ =>
      (P.out fun k => promiseDephasing p (U k : Matrix n n ℂ)) a b) =
      fun U => ∑ β : ι → n × n × n × n,
        (∏ k, NoiseExtrasAux.coord (β k) (promiseDephasing p (U k : Matrix n n ℂ))) *
          (P.out fun k => NoiseExtrasAux.unitMap (β k)) a b :=
    funext fun U => NoiseExtrasAux.expand_apply P _ a b
  rw [hF, NoiseExtrasAux.expand_apply P (fun _ => promiseDepolarizing p) a b,
    integral_finsetSum]
  · refine Finset.sum_congr rfl fun β _ => ?_
    rw [integral_mul_const, integral_fintype_prod_eq_prod
      (fun k (V : Matrix.unitaryGroup n ℂ) =>
        NoiseExtrasAux.coord (β k) (promiseDephasing p (V : Matrix n n ℂ)))]
    congr 1
    exact Finset.prod_congr rfl fun k _ => havg (β k)
  · intro β _
    exact (Integrable.fintype_prod (f := fun k (V : Matrix.unitaryGroup n ℂ) =>
      NoiseExtrasAux.coord (β k) (promiseDephasing p (V : Matrix n n ℂ)))
      fun k => hint (β k)).mul_const _

/-! ### Composed forms (suggested by the statement review) -/

/-- **Theorem 3, switch upper bound, in the language of `switch_lower_bound`.**  Twelve trials of
the block test: a process with `24 ⌈1/p⌉ ≤ 48/p` calls and an effect that accepts every
fixed-basis device `E_{p,U}` with probability one and the depolarizing device `M_p` with
probability below `1/3`. -/
theorem switch_upper_bound_process {n : Type} [Fintype n] [DecidableEq n] [Nontrivial n]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ (P : QueryProcess n (Fin 12 → n ⊕ n)
        (Fin 12 × (Fin (blockLength p) ⊕ Fin (blockLength p))))
      (E : Matrix (Fin 12 → n ⊕ n) (Fin 12 → n ⊕ n) ℂ), 0 ≤ E ∧ E ≤ 1 ∧
      (∀ U : Matrix.unitaryGroup n ℂ,
        ((P.out fun _ => promiseDephasing p (U : Matrix n n ℂ)) * E).trace.re = 1) ∧
      ((P.out fun _ => promiseDepolarizing p) * E).trace.re < 1 / 3 ∧
      (Fintype.card (Fin 12 × (Fin (blockLength p) ⊕ Fin (blockLength p))) : ℝ) ≤ 48 / p := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1⟩
  obtain ⟨P, E, hE0, hE1, hPE⟩ := switch_test_is_process (n := n) (blockLength p) 12
  obtain ⟨hdeph, hdepol, hcount⟩ := switch_test (n := n) hp0 hp1
  refine ⟨P, E, hE0, hE1, ?_, ?_, ?_⟩
  · intro U
    have h1 := hPE (promiseDephasingKraus p (U : Matrix n n ℂ))
      (promiseDephasingKraus_complete hp U)
    rw [ofKraus_promiseDephasingKraus hp] at h1
    rw [← h1]
    exact hdeph U _ _ _ (ofKraus_promiseDephasingKraus hp _)
  · have h1 := hPE (promiseDepolarizingKraus (n := n) p) (promiseDepolarizingKraus_complete hp)
    rw [ofKraus_promiseDepolarizingKraus hp] at h1
    rw [← h1]
    exact hdepol _ _ _ (ofKraus_promiseDepolarizingKraus hp)
  · rw [card_trial_slots]
    exact hcount

/-- **Appendix I: `O(1/p)` calls estimate `MED²(U,V)` to accuracy `δ`** (accuracy and call count
in one statement). -/
theorem med2_estimate_bundled {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {p δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hδ : 0 < δ) :
    ∃ r : ℕ, ((2 * r * blockLength p : ℕ) : ℝ) ≤ 4 * (23 / δ ^ 2 + 1) / p ∧
      ∀ (U V : Matrix.unitaryGroup n ℂ) {ι κ : Type} [Fintype ι] [Fintype κ]
        (K : ι → Matrix n n ℂ) (L : κ → Matrix n n ℂ)
        (hK : ∑ i, (K i)ᴴ * K i = 1) (hL : ∑ j, (L j)ᴴ * L j = 1),
        MatrixMap.ofKraus K = promiseDephasing p (U : Matrix n n ℂ) →
        MatrixMap.ofKraus L = promiseDephasing p (V : Matrix n n ℂ) →
        (repetitions r ((controlMeasurement (n := n)).prob
            (switchedState (blockKraus K (blockLength p)) (blockKraus L (blockLength p))
              (blockKraus_complete K hK _) (blockKraus_complete L hL _) mixedState) true)
            (POVM.prob_le_one _ _ _)).real
          {ω | δ ≤ |2 * minusFraction ω / (1 - (1 - p) ^ blockLength p) ^ 2 -
            med2 (U : Matrix n n ℂ) V|} ≤ 1 / 3 := by
  obtain ⟨hr, hcount⟩ := med2_estimate_calls hp0 hp1 hδ
  refine ⟨⌈23 / δ ^ 2⌉₊, hcount, ?_⟩
  intro U V ι κ _ _ K L hK hL hKU hLV
  exact med2_estimate hp0 hp1 U V K L hK hL hKU hLV hδ _ hr

namespace NoiseExtrasAux

variable {n : Type} [Fintype n] [DecidableEq n]

/-! ### Events of the `r` control outcomes -/

/-- The tensor product of identity matrices is the identity. -/
theorem tensorPi_one {r : ℕ} {N : Type} [DecidableEq N] :
    tensorPi (fun _ : Fin r => (1 : Matrix N N ℂ)) = 1 := by
  ext x y
  rw [tensorPi_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    exact Finset.prod_eq_one fun k _ => Matrix.one_apply_eq (x k)
  · obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)

/-- Expanding a tensor product of sums. -/
theorem sum_tensorPi {r : ℕ} {N β : Type} [Fintype β] (X : Fin r → β → Matrix N N ℂ) :
    ∑ ω : Fin r → β, tensorPi (fun k => X k (ω k)) = tensorPi fun k => ∑ b, X k b := by
  ext x y
  simp only [Matrix.sum_apply, tensorPi_apply]
  rw [Fintype.prod_sum]

/-- The effect of the outcome string `ω` of `r` control measurements. -/
def outcomeEffect {r : ℕ} (ω : Fin r → Bool) : Matrix (Fin r → n ⊕ n) (Fin r → n ⊕ n) ℂ :=
  tensorPi fun k => (controlMeasurement (n := n)).effects (ω k)

/-- The effect of a set `T` of outcome strings. -/
def eventEffect {r : ℕ} (T : Finset (Fin r → Bool)) :
    Matrix (Fin r → n ⊕ n) (Fin r → n ⊕ n) ℂ :=
  ∑ ω ∈ T, outcomeEffect ω

/-- The effects of the `2^r` outcome strings sum to the identity. -/
theorem sum_outcomeEffect (r : ℕ) : ∑ ω : Fin r → Bool, outcomeEffect (n := n) ω = 1 := by
  have h := sum_tensorPi (r := r) (fun _ b => (controlMeasurement (n := n)).effects b)
  simp only [(controlMeasurement (n := n)).sum_eq_one, tensorPi_one] at h
  exact h

theorem eventEffect_posSemidef {r : ℕ} (T : Finset (Fin r → Bool)) :
    (eventEffect (n := n) T).PosSemidef :=
  Matrix.posSemidef_sum T fun ω _ =>
    tensorPi_posSemidef fun k => (controlMeasurement (n := n)).pos (ω k)

theorem one_sub_eventEffect_posSemidef {r : ℕ} (T : Finset (Fin r → Bool)) :
    (1 - eventEffect (n := n) T).PosSemidef := by
  have h := Finset.sum_sdiff (f := outcomeEffect (n := n)) (Finset.subset_univ T)
  rw [sum_outcomeEffect] at h
  rw [← h, eventEffect, add_sub_cancel_right]
  exact eventEffect_posSemidef _

theorem trace_tensorPi_mul_eventEffect {r : ℕ} (X : Matrix (n ⊕ n) (n ⊕ n) ℂ)
    (T : Finset (Fin r → Bool)) :
    (tensorPi (fun _ : Fin r => X) * eventEffect (n := n) T).trace =
      ∑ ω ∈ T, ∏ k, (X * (controlMeasurement (n := n)).effects (ω k)).trace := by
  rw [eventEffect, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [outcomeEffect, tensorPi_mul, tensorPi_trace]

/-- A binary measurement: the probability of `false` is one minus that of `true`. -/
theorem bool_prob_eq_cond {N : Type} [Fintype N] [DecidableEq N] (M : POVM Bool N)
    (σ : State N) (b : Bool) :
    M.prob σ b = cond b (M.prob σ true) (1 - M.prob σ true) := by
  cases b
  · show M.prob σ false = 1 - M.prob σ true
    have h := M.sum_prob σ
    rw [Fintype.sum_bool] at h
    rw [← h, add_tsub_cancel_left]
  · rfl

/-- `Pr[X_C = b] = Tr(ρ_out · E_b)` as a complex number. -/
theorem prob_eq_trace_switch {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → Matrix n n ℂ) (B : κ → Matrix n n ℂ) (hA : ∑ i, (A i)ᴴ * A i = 1)
    (hB : ∑ j, (B j)ᴴ * B j = 1) (ρ : State n) (b : Bool) :
    (((controlMeasurement (n := n)).prob (switchedState A B hA hB ρ) b : ℝ) : ℂ) =
      (switchOutput A B ρ.matrix * (controlMeasurement (n := n)).effects b).trace := by
  have hre := POVM.prob_eq_trace_re (controlMeasurement (n := n))
    (switchedState A B hA hB ρ) b
  have him : (switchOutput A B ρ.matrix * (controlMeasurement (n := n)).effects b).trace.im = 0 :=
    trace_mul_im_eq_zero (switchedState A B hA hB ρ).pos.isHermitian
      ((controlMeasurement (n := n)).pos b).isHermitian
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact hre
  · rw [Complex.ofReal_im, him]

/-- The probability of a set of outcome strings under `r` Bernoulli trials. -/
theorem repetitions_real_finset (r : ℕ) (q : NNReal) (hq : q ≤ 1) (T : Finset (Fin r → Bool)) :
    (repetitions r q hq).real ↑T = ∑ ω ∈ T, ∏ k, ((cond (ω k) q (1 - q) : NNReal) : ℝ) := by
  rw [← sum_measureReal_singleton]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [measureReal_def, repetitions, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.bernoulli_apply,
    ENNReal.coe_toReal]

/-- One trial with the device `K` in the `inl` slots and the device `L` in the `inr` slots. -/
theorem blockTrialProcess_out_two [Nonempty n] {ι κ : Type} [Fintype ι] [Fintype κ]
    (K : ι → Matrix n n ℂ) (L : κ → Matrix n n ℂ) (m : ℕ) :
    (blockTrialProcess m).out (fun s => Sum.elim (fun _ => MatrixMap.ofKraus K)
        (fun _ => MatrixMap.ofKraus L) s) =
      switchOutput (blockKraus K m) (blockKraus L m) (mixedState (n := n)).matrix := by
  refine (ProcessBoundAux.blockOut_apply m _).trans ?_
  simp only [Sum.elim_inl, Sum.elim_inr, List.ofFn_const, List.prod_replicate]
  rw [← ofKraus_blockKraus, ← ofKraus_blockKraus, ← fullSwitch_eq_fullSwitchOf,
    ← switchOutput_eq_fullSwitch]

/-- The `r` two-device trials against the effect of a set `T` of outcome strings. -/
theorem two_device_trace [Nonempty n] {ι κ : Type} [Fintype ι] [Fintype κ]
    (K : ι → Matrix n n ℂ) (L : κ → Matrix n n ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (hL : ∑ j, (L j)ᴴ * L j = 1) (m r : ℕ) (T : Finset (Fin r → Bool)) :
    (((tensorProcess (blockTrialProcess m) r).out fun k =>
        Sum.elim (fun _ => MatrixMap.ofKraus K) (fun _ => MatrixMap.ofKraus L) k.2) *
          eventEffect T).trace.re =
      ∑ ω ∈ T, ∏ k, ((cond (ω k)
        ((controlMeasurement (n := n)).prob (switchedState (blockKraus K m) (blockKraus L m)
          (blockKraus_complete K hK m) (blockKraus_complete L hL m) mixedState) true)
        (1 - (controlMeasurement (n := n)).prob (switchedState (blockKraus K m)
          (blockKraus L m) (blockKraus_complete K hK m) (blockKraus_complete L hL m)
            mixedState) true) : NNReal) : ℝ) := by
  have hout : ((tensorProcess (blockTrialProcess m) r).out fun k =>
      Sum.elim (fun _ => MatrixMap.ofKraus K) (fun _ => MatrixMap.ofKraus L) k.2) =
        tensorPi fun _ : Fin r =>
          switchOutput (blockKraus K m) (blockKraus L m) (mixedState (n := n)).matrix := by
    change (tensorPi fun k : Fin r => (blockTrialProcess m).out fun s =>
      Sum.elim (fun _ => MatrixMap.ofKraus K) (fun _ => MatrixMap.ofKraus L) s) = _
    rw [blockTrialProcess_out_two]
  have hb : ∀ b : Bool, (switchOutput (blockKraus K m) (blockKraus L m)
      (mixedState (n := n)).matrix * (controlMeasurement (n := n)).effects b).trace =
        (((cond b
          ((controlMeasurement (n := n)).prob (switchedState (blockKraus K m) (blockKraus L m)
            (blockKraus_complete K hK m) (blockKraus_complete L hL m) mixedState) true)
          (1 - (controlMeasurement (n := n)).prob (switchedState (blockKraus K m)
            (blockKraus L m) (blockKraus_complete K hK m) (blockKraus_complete L hL m)
              mixedState) true) : NNReal) : ℝ) : ℂ) := by
    intro b
    rw [← prob_eq_trace_switch _ _ (blockKraus_complete K hK m) (blockKraus_complete L hL m),
      bool_prob_eq_cond _ _ b]
  rw [hout, trace_tensorPi_mul_eventEffect, ← Complex.ofReal_re (∑ ω ∈ T, _),
    Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun k _ => hb (ω k)

end NoiseExtrasAux

/-- The `r` two-device trials (device `K` in the `inl` slots, device `L` in the `inr` slots of each
trial) are a process with `r (m + m)` calls, and every event `S` of the `r` control outcomes (for
example the failure event of `med2_estimate`) has the probability `Re Tr(out · E_S)` of an
effect `E_S`. -/
theorem two_device_trials_process {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (m r : ℕ) :
    ∃ P : QueryProcess n (Fin r → n ⊕ n) (Fin r × (Fin m ⊕ Fin m)),
      ∀ S : Set (Fin r → Bool), ∃ E : Matrix (Fin r → n ⊕ n) (Fin r → n ⊕ n) ℂ,
        0 ≤ E ∧ E ≤ 1 ∧
        ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (K : ι → Matrix n n ℂ) (L : κ → Matrix n n ℂ)
          (hK : ∑ i, (K i)ᴴ * K i = 1) (hL : ∑ j, (L j)ᴴ * L j = 1),
          (repetitions r ((controlMeasurement (n := n)).prob
              (switchedState (blockKraus K m) (blockKraus L m) (blockKraus_complete K hK m)
                (blockKraus_complete L hL m) mixedState) true) (POVM.prob_le_one _ _ _)).real S =
            ((P.out fun k => Sum.elim (fun _ => MatrixMap.ofKraus K)
                (fun _ => MatrixMap.ofKraus L) k.2) * E).trace.re := by
  classical
  refine ⟨NoiseExtrasAux.tensorProcess (blockTrialProcess m) r, fun S => ?_⟩
  have hS : ((Finset.univ.filter (· ∈ S) : Finset (Fin r → Bool)) : Set (Fin r → Bool)) = S := by
    ext ω
    simp
  refine ⟨NoiseExtrasAux.eventEffect (n := n) (Finset.univ.filter (· ∈ S)),
    Matrix.nonneg_iff_posSemidef.mpr (NoiseExtrasAux.eventEffect_posSemidef _),
    Matrix.le_iff.mpr (NoiseExtrasAux.one_sub_eventEffect_posSemidef _), ?_⟩
  intro ι κ _ _ K L hK hL
  conv_lhs => rw [← hS]
  rw [NoiseExtrasAux.repetitions_real_finset, NoiseExtrasAux.two_device_trace K L hK hL m r]

/-- The averaged output of the fresh-basis model: a fresh Haar basis at each call. -/
def freshOutput {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {O ι : Type} [Fintype O] [DecidableEq O] [Fintype ι]
    (P : QueryProcess n O ι) (p : ℝ) : Matrix O O ℂ :=
  Matrix.of fun a b => ∫ U, (P.out fun k => promiseDephasing p (U k : Matrix n n ℂ)) a b
    ∂(Measure.pi fun _ : ι => unitaryHaarMeasure (a := n))

/-- `process_distance` for the paper's fresh-basis model: "all `q` calls act as the identity with
probability `(1-p)^q` in either model". -/
theorem process_distance_fresh {n : Type} [Fintype n] [DecidableEq n] [Nontrivial n]
    {O ι : Type} [Fintype O] [DecidableEq O] [Fintype ι] [DecidableEq ι]
    (P : QueryProcess n O ι) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (U : Matrix.unitaryGroup n ℂ) :
    normalizedTraceDistance (P.out fun _ => promiseDephasing p (U : Matrix n n ℂ))
        (freshOutput P p) ≤ 1 - (1 - p) ^ Fintype.card ι := by
  have h : freshOutput P p = P.out fun _ => promiseDepolarizing p := by
    ext a b
    rw [freshOutput, Matrix.of_apply]
    exact process_fresh_basis P p a b
  rw [h]
  exact process_distance P hp U

/-- `switch_lower_bound` for the paper's fresh-basis model. -/
theorem switch_lower_bound_fresh {n : Type} [Fintype n] [DecidableEq n] [Nontrivial n]
    {O ι : Type} [Fintype O] [DecidableEq O] [Fintype ι] [DecidableEq ι]
    (P : QueryProcess n O ι) (E : Matrix O O ℂ) (hE0 : 0 ≤ E) (hE1 : E ≤ 1) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (U : Matrix.unitaryGroup n ℂ)
    (hdeph : 2 / 3 ≤ ((P.out fun _ => promiseDephasing p (U : Matrix n n ℂ)) * E).trace.re)
    (hfresh : (freshOutput P p * E).trace.re ≤ 1 / 3) :
    1 / (3 * p) ≤ Fintype.card ι := by
  have h : freshOutput P p = P.out fun _ => promiseDepolarizing p := by
    ext a b
    rw [freshOutput, Matrix.of_apply]
    exact process_fresh_basis P p a b
  rw [h] at hfresh
  exact switch_lower_bound P E hE0 hE1 hp0 hp1 U hdeph hfresh

end
end Indefinite
