import Indefinite.Visibility
import ICO.HaarMoments
import ICO.OracleLift
import ICO.EmbeddingChannels

/-!
# The two noise models of Theorem 3 (Section 5.1)

* `dephasing U` : `Δ_U(ρ) = Σ_i P_i ρ P_i`, `P_i = |u_i⟩⟨u_i|` for the columns `u_i` of `U`;
* `depolarizing` : `Ω(ρ) = I Tr(ρ) / d`;
* `twirledDephasing` : `Λ = (id + dΩ)/(d+1)`; `haar_average_dephasing` is eq. (validation-pair),
  `Λ = E_U Δ_U` for Haar-random `U` (an entrywise Haar integral);
* `promiseDephasing p U = (1-p) id + p Δ_U` and `promiseDepolarizing p = (1-p) id + p Λ`
  (eq. (promise)), with their Kraus families;
* `promiseDephasing_basis` : `E_{p,U}` preserves every `|u_i⟩`;
* `promiseDepolarizing_eq` : `M_p` replaces the input by `I/d` with probability `pd/(d+1)`;
* `haar_average_promise` : on a single call, even on an entangled input, the Haar average of
  `E_{p,U}` is `M_p`;
* `avgGateFidelity` : the average gate fidelity `E_ψ ⟨ψ|Φ(|ψ⟩⟨ψ|)|ψ⟩` over Haar-random pure states
  `ψ = W|i₀⟩`; both noise models have average gate infidelity `p(d-1)/(d+1)`.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory ICO.SwitchObservable ICO.SwitchExperiment

namespace Indefinite
noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `Δ_U(ρ) = Σ_i P_i ρ P_i` with `P_i = |u_i⟩⟨u_i|` (`basisProjection U i = U E_ii U†`). -/
def dephasing (U : Matrix n n ℂ) : MatrixMap n n := MatrixMap.ofKraus (basisProjection U)

/-- `Ω(ρ) = I Tr(ρ) / d`. -/
def depolarizing : MatrixMap n n :=
  ((Fintype.card n : ℝ)⁻¹) • (Matrix.traceLinearMap n ℂ ℂ).smulRight (1 : Matrix n n ℂ)

/-- `Λ = (id + dΩ)/(d+1)`. -/
def twirledDephasing : MatrixMap n n :=
  ((Fintype.card n : ℝ) + 1)⁻¹ • (LinearMap.id + (Fintype.card n : ℝ) • depolarizing)

/-! ### Private helpers: entries of `Δ_U`, `Ω`, `Λ` -/

private theorem nm_dephasing_apply (U X : Matrix n n ℂ) :
    dephasing U X = ∑ i, basisProjection U i * X * basisProjection U i := by
  change ∑ i, basisProjection U i * X * (basisProjection U i)ᴴ = _
  simp only [basisProjection_hermitian]

private theorem nm_basisProjection_apply (U : Matrix n n ℂ) (i a c : n) :
    basisProjection U i a c = U a i * star (U c i) := by
  rw [ICO.LudersPromise.basisProjection_rankOne, rankOneMatrix_apply]

private theorem nm_dephasing_entry (U X : Matrix n n ℂ) (a b : n) :
    dephasing U X a b =
      ∑ i, ∑ c, ∑ e, X c e * ((U a i * U e i) * star (U c i * U b i)) := by
  rw [nm_dephasing_apply]
  simp only [Matrix.sum_apply, Matrix.mul_apply, nm_basisProjection_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [star_mul]
  ring

private theorem nm_term_continuous (X : Matrix n n ℂ) (a b i c e : n) :
    Continuous (fun U : Matrix.unitaryGroup n ℂ =>
      X c e * (((U : Matrix n n ℂ) a i * (U : Matrix n n ℂ) e i) *
        star ((U : Matrix n n ℂ) c i * (U : Matrix n n ℂ) b i))) :=
  continuous_const.mul
    (((ICO.HaarSecondMoment.entry_continuous a i).mul
        (ICO.HaarSecondMoment.entry_continuous e i)).mul
      ((ICO.HaarSecondMoment.entry_continuous c i).mul
        (ICO.HaarSecondMoment.entry_continuous b i)).star)

private theorem nm_dephasing_entry_continuous (Y : Matrix n n ℂ) (a b : n) :
    Continuous (fun U : Matrix.unitaryGroup n ℂ => dephasing (U : Matrix n n ℂ) Y a b) := by
  simp_rw [nm_dephasing_entry]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ =>
    continuous_finsetSum _ fun e _ => nm_term_continuous Y a b i c e

private theorem nm_fourthMoment_dephasing [Nontrivial n] (a e i c b : n) :
    ICO.HaarMoments.fourthMoment a e i i c b i i =
      (ICO.HaarMoments.delta a c * ICO.HaarMoments.delta e b +
        ICO.HaarMoments.delta a b * ICO.HaarMoments.delta e c) /
        ((Fintype.card n : ℂ) * ((Fintype.card n : ℂ) + 1)) := by
  rw [ICO.HaarMoments.fourthMoment_delta]
  have h1 : ICO.HaarMoments.delta i i = (1 : ℂ) := by simp [ICO.HaarMoments.delta]
  rw [h1]
  have hd : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hm : (Fintype.card n : ℂ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast ne_of_gt (Fintype.one_lt_card (α := n)))
  have hp : (Fintype.card n : ℂ) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (Fintype.card n)
  have hs : (Fintype.card n : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [show (Fintype.card n : ℂ) ^ 2 - 1 =
      ((Fintype.card n : ℂ) - 1) * ((Fintype.card n : ℂ) + 1) by ring]
    exact mul_ne_zero hm hp
  field_simp
  try ring

private theorem nm_delta_sum (X : Matrix n n ℂ) (a b : n) :
    ∑ c, ∑ e, X c e * (ICO.HaarMoments.delta a c * ICO.HaarMoments.delta e b +
      ICO.HaarMoments.delta a b * ICO.HaarMoments.delta e c) =
      X a b + ICO.HaarMoments.delta a b * X.trace := by
  have h1 : ∀ x : n, ICO.HaarMoments.delta x x = (1 : ℂ) := fun x => by
    simp [ICO.HaarMoments.delta]
  have h0 : ∀ x y : n, x ≠ y → ICO.HaarMoments.delta x y = (0 : ℂ) := fun x y h => by
    simp [ICO.HaarMoments.delta, h]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp only [h1, mul_one]
      · intro e _ he
        simp only [h0 e b he, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc
      refine Finset.sum_eq_zero fun e _ => ?_
      simp only [h0 a c (Ne.symm hc), zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single c]
    · rw [h1, mul_one, Matrix.diag_apply, mul_comm]
    · intro e _ he
      simp only [h0 e c he, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem nm_depolarizing_apply (X : Matrix n n ℂ) :
    depolarizing X = ((Fintype.card n : ℂ)⁻¹ * X.trace) • (1 : Matrix n n ℂ) := by
  rw [depolarizing, LinearMap.smul_apply, LinearMap.smulRight_apply,
    Matrix.traceLinearMap_apply, ← smul_assoc, Complex.real_smul]
  push_cast
  rfl

private theorem nm_twirledDephasing_apply [Nonempty n] (X : Matrix n n ℂ) :
    twirledDephasing X =
      (((Fintype.card n : ℝ) + 1)⁻¹) • (X + X.trace • (1 : Matrix n n ℂ)) := by
  have hd : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : (Fintype.card n : ℝ) • depolarizing X = X.trace • (1 : Matrix n n ℂ) := by
    rw [nm_depolarizing_apply, ← smul_assoc, Complex.real_smul]
    congr 1
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  rw [twirledDephasing, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.smul_apply, h]

private theorem nm_twirledDephasing_entry (X : Matrix n n ℂ) (a b : n) :
    twirledDephasing X a b =
      (X a b + ICO.HaarMoments.delta a b * X.trace) / ((Fintype.card n : ℂ) + 1) := by
  haveI : Nonempty n := ⟨a⟩
  rw [nm_twirledDephasing_apply]
  simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul,
    Matrix.one_apply, ICO.HaarMoments.delta]
  push_cast
  split_ifs <;> ring

/-- Eq. (validation-pair): `Λ = E_U Δ_U` for Haar-random `U` (each matrix entry is a Haar
integral). -/
theorem haar_average_dephasing [Nontrivial n] (X : Matrix n n ℂ) (a b : n) :
    ∫ U, dephasing (U : Matrix n n ℂ) X a b ∂unitaryHaarMeasure (a := n) =
      twirledDephasing X a b := by
  have hint : ∀ i c e : n, Integrable (fun U : Matrix.unitaryGroup n ℂ =>
      X c e * (((U : Matrix n n ℂ) a i * (U : Matrix n n ℂ) e i) *
        star ((U : Matrix n n ℂ) c i * (U : Matrix n n ℂ) b i)))
      (unitaryHaarMeasure (a := n)) := fun i c e =>
    (nm_term_continuous X a b i c e).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hce : ∀ i c e : n, ∫ U, X c e * (((U : Matrix n n ℂ) a i * (U : Matrix n n ℂ) e i) *
      star ((U : Matrix n n ℂ) c i * (U : Matrix n n ℂ) b i)) ∂unitaryHaarMeasure (a := n) =
      X c e * ((ICO.HaarMoments.delta a c * ICO.HaarMoments.delta e b +
        ICO.HaarMoments.delta a b * ICO.HaarMoments.delta e c) /
        ((Fintype.card n : ℂ) * ((Fintype.card n : ℂ) + 1))) := by
    intro i c e
    rw [integral_const_mul, ← nm_fourthMoment_dephasing a e i c b]
    rfl
  have hrow : ∀ i : n, ∫ U, ∑ c, ∑ e, X c e * (((U : Matrix n n ℂ) a i *
      (U : Matrix n n ℂ) e i) * star ((U : Matrix n n ℂ) c i * (U : Matrix n n ℂ) b i))
      ∂unitaryHaarMeasure (a := n) =
      (X a b + ICO.HaarMoments.delta a b * X.trace) /
        ((Fintype.card n : ℂ) * ((Fintype.card n : ℂ) + 1)) := by
    intro i
    rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ (fun e _ => hint i c e)),
      ← nm_delta_sum X a b, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_finsetSum _ (fun e _ => hint i c e), Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hce]
    ring
  simp_rw [nm_dephasing_entry]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun c _ =>
    integrable_finsetSum _ (fun e _ => hint i c e)))]
  simp only [hrow]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nm_twirledDephasing_entry]
  have hd : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_div_assoc', mul_div_mul_left _ _ hd]

/-! ### Elementary properties of `Δ_U`, `Ω`, `Λ` -/

private theorem nm_proj_sandwich (P : n → Matrix n n ℂ)
    (hmul : ∀ i j, P i * P j = if i = j then P i else 0) (X : Matrix n n ℂ) (k i : n) :
    P k * (P i * X * P i) * P k = if k = i then P i * X * P i else 0 := by
  split_ifs with h
  · subst h
    have h1 := hmul k k
    rw [if_pos rfl] at h1
    calc P k * (P k * X * P k) * P k = (P k * P k) * X * (P k * P k) := by
          simp only [Matrix.mul_assoc]
      _ = P k * X * P k := by rw [h1]
  · have h1 := hmul k i
    rw [if_neg h] at h1
    calc P k * (P i * X * P i) * P k = (P k * P i) * X * P i * P k := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1]; simp

theorem dephasing_mul_self (U : Matrix.unitaryGroup n ℂ) :
    dephasing (U : Matrix n n ℂ) * dephasing (U : Matrix n n ℂ) = dephasing (U : Matrix n n ℂ) := by
  have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := U.2.1
  apply LinearMap.ext
  intro X
  change dephasing (U : Matrix n n ℂ) (dephasing (U : Matrix n n ℂ) X) =
    dephasing (U : Matrix n n ℂ) X
  simp only [nm_dephasing_apply, Matrix.mul_sum, Matrix.sum_mul,
    nm_proj_sandwich _ (basisProjection_mul _ hU)]
  simp

theorem depolarizing_mul_self [Nonempty n] :
    depolarizing (n := n) * depolarizing = depolarizing := by
  apply LinearMap.ext
  intro X
  change depolarizing (depolarizing X) = depolarizing X
  have hd : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [nm_depolarizing_apply (depolarizing X), nm_depolarizing_apply X, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul]
  congr 1
  field_simp

theorem dephasing_isTracePreserving (U : Matrix.unitaryGroup n ℂ) :
    MatrixMap.IsTracePreserving (dephasing (U : Matrix n n ℂ)) := by
  exact MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one _
    (by simpa [MatrixMap.krausAdjoint] using hidden_basis_kraus_complete _ U.2.1 U.2.2)

theorem depolarizing_isTracePreserving [Nonempty n] :
    MatrixMap.IsTracePreserving (depolarizing (n := n)) := by
  intro X
  have hd : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [nm_depolarizing_apply, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  field_simp

private theorem nm_ofKraus_depolarizingKraus [Nonempty n] :
    MatrixMap.ofKraus (depolarizingKraus (n := n)) = depolarizing := by
  apply LinearMap.ext
  intro X
  change (∑ p : n × n, depolarizingKraus p * X * (depolarizingKraus p)ᴴ) = depolarizing X
  rw [depolarizing_channel, nm_depolarizing_apply, div_eq_inv_mul]

/-- `S(Ω, Ω) = 1 - d⁻²`. -/
theorem visibility_depolarizing [Nonempty n] :
    visibility (depolarizing (n := n)) depolarizing = 1 - 1 / (Fintype.card n : ℝ) ^ 2 := by
  rw [← nm_ofKraus_depolarizingKraus, visibility_ofKraus, depolarizing_low]

/-- `S(Δ_U, Δ_V) = MED²(U,V)` as channels. -/
theorem visibility_dephasing_dephasing [Nonempty n] (U V : Matrix.unitaryGroup n ℂ) :
    visibility (dephasing (U : Matrix n n ℂ)) (dephasing (V : Matrix n n ℂ)) =
      med2 (U : Matrix n n ℂ) V := by
  unfold dephasing
  rw [visibility_ofKraus, ICO.LudersPromise.basis_interference]
  rfl

/-- `Δ_U` as a channel. -/
def dephasingChannel (U : Matrix.unitaryGroup n ℂ) : Channel n n :=
  ICO.EmbeddingChannels.krausChannel (basisProjection (U : Matrix n n ℂ))
    (hidden_basis_kraus_complete _ U.2.1 U.2.2)

theorem dephasingChannel_map (U : Matrix.unitaryGroup n ℂ) :
    (dephasingChannel U).map = dephasing (U : Matrix n n ℂ) := by
  rfl

omit [DecidableEq n] in
private theorem nm_ratio_mem :
    (Fintype.card n : ℝ) / (Fintype.card n + 1) ∈ Set.Icc (0 : ℝ) 1 := by
  have hd : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have hd1 : (0 : ℝ) < Fintype.card n + 1 := by positivity
  exact ⟨div_nonneg hd hd1.le, (div_le_one hd1).mpr (by linarith)⟩

/-- `Λ` as a channel (Kraus family of `(1/(d+1)) id + (d/(d+1)) Ω`). -/
def twirledDephasingChannel [Nonempty n] : Channel n n :=
  ICO.EmbeddingChannels.krausChannel
    (ICO.OracleLift.mixtureKraus (Fintype.card n / (Fintype.card n + 1)) (depolarizingKraus (n := n)))
    (by exact ICO.OracleLift.mixtureKraus_complete _ nm_ratio_mem _ depolarizing_kraus_complete)

theorem twirledDephasingChannel_map [Nonempty n] :
    (twirledDephasingChannel (n := n)).map = twirledDephasing := by
  change MatrixMap.ofKraus (ICO.OracleLift.mixtureKraus
    ((Fintype.card n : ℝ) / (Fintype.card n + 1)) (depolarizingKraus (n := n))) = twirledDephasing
  rw [ICO.OracleLift.mixtureKraus_map _ nm_ratio_mem, nm_ofKraus_depolarizingKraus]
  unfold twirledDephasing
  have hd : (Fintype.card n : ℝ) + 1 ≠ 0 := by positivity
  match_scalars <;> field_simp
  ring

/-- Eq. (promise): `E_{p,U} = (1-p) id + p Δ_U`. -/
def promiseDephasing (p : ℝ) (U : Matrix n n ℂ) : MatrixMap n n :=
  (1 - p) • LinearMap.id + p • dephasing U

/-- Eq. (promise): `M_p = (1-p) id + p Λ`. -/
def promiseDepolarizing (p : ℝ) : MatrixMap n n :=
  (1 - p) • LinearMap.id + p • twirledDephasing

/-- `E_{p,U}` preserves every basis state `|u_i⟩`. -/
theorem promiseDephasing_basis (p : ℝ) (U : Matrix.unitaryGroup n ℂ) (i : n) :
    promiseDephasing p (U : Matrix n n ℂ) (basisProjection (U : Matrix n n ℂ) i) =
      basisProjection (U : Matrix n n ℂ) i := by
  have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := U.2.1
  have hD : dephasing (U : Matrix n n ℂ) (basisProjection (U : Matrix n n ℂ) i) =
      basisProjection (U : Matrix n n ℂ) i := by
    rw [nm_dephasing_apply, Finset.sum_eq_single i]
    · have h := basisProjection_mul (U : Matrix n n ℂ) hU i i
      rw [if_pos rfl] at h
      rw [h, h]
    · intro k _ hk
      have h := basisProjection_mul (U : Matrix n n ℂ) hU k i
      rw [if_neg hk] at h
      rw [h, Matrix.zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [promiseDephasing, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, hD, ← add_smul, sub_add_cancel, one_smul]

/-- `M_p` replaces the input by `I/d` with probability `pd/(d+1)` and otherwise does nothing. -/
theorem promiseDepolarizing_eq (p : ℝ) :
    promiseDepolarizing (n := n) p =
      (1 - p * Fintype.card n / (Fintype.card n + 1)) • LinearMap.id +
        (p * Fintype.card n / (Fintype.card n + 1)) • depolarizing := by
  unfold promiseDepolarizing twirledDephasing
  have hd : ((Fintype.card n : ℝ) + 1) ≠ 0 := by positivity
  match_scalars <;> field_simp
  ring

private theorem nm_kron_id_apply {R : Type} [Fintype R] [DecidableEq R] (Φ : MatrixMap n n)
    (X : Matrix (n × R) (n × R) ℂ) (a b : n × R) :
    MatrixMap.kron Φ (LinearMap.id : MatrixMap R R) X a b =
      Φ (fun i i' => X (i, a.2) (i', b.2)) a.1 b.1 := by
  rw [MatrixMap.map_eq_sum_single Φ (fun i i' => X (i, a.2) (i', b.2))]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  change (∑ j : R, ∑ j' : R, ∑ i : n, ∑ i' : n,
      X (i, j) (i', j') * Φ (Matrix.single i i' (1 : ℂ)) a.1 b.1 *
        (Matrix.single j j' (1 : ℂ) : Matrix R R ℂ) a.2 b.2) = _
  rw [Finset.sum_eq_single a.2]
  · rw [Finset.sum_eq_single b.2]
    · simp only [Matrix.single_apply_same, mul_one]
    · intro j' _ hj'
      simp only [Matrix.single_apply_of_col_ne a.2 a.2 hj' (1 : ℂ), mul_zero,
        Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    simp only [Matrix.single_apply_of_row_ne hj, mul_zero, Finset.sum_const_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem nm_haar_promise_entry [Nontrivial n] (p : ℝ) (Y : Matrix n n ℂ) (c e : n) :
    ∫ U, promiseDephasing p (U : Matrix n n ℂ) Y c e ∂unitaryHaarMeasure (a := n) =
      promiseDepolarizing p Y c e := by
  have hint : Integrable (fun U : Matrix.unitaryGroup n ℂ => dephasing (U : Matrix n n ℂ) Y c e)
      (unitaryHaarMeasure (a := n)) :=
    (nm_dephasing_entry_continuous Y c e).integrable_of_hasCompactSupport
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

/-- On a single call the Haar average of `E_{p,U}` is exactly `M_p`, even on an entangled input
(`E_{p,U} ⊗ id_R`, entrywise Haar integral). -/
theorem haar_average_promise [Nontrivial n] {R : Type} [Fintype R] [DecidableEq R] (p : ℝ)
    (X : Matrix (n × R) (n × R) ℂ) (a b : n × R) :
    ∫ U, MatrixMap.kron (promiseDephasing p (U : Matrix n n ℂ)) (LinearMap.id : MatrixMap R R)
        X a b ∂unitaryHaarMeasure (a := n) =
      MatrixMap.kron (promiseDepolarizing p) (LinearMap.id : MatrixMap R R) X a b := by
  simp only [nm_kron_id_apply]
  exact nm_haar_promise_entry p _ a.1 b.1

/-- Average gate fidelity of `Φ` relative to the identity: `E_ψ ⟨ψ|Φ(|ψ⟩⟨ψ|)|ψ⟩` over
Haar-random pure states `ψ = W|i₀⟩` (`basisProjection W i₀ = |ψ⟩⟨ψ|`). -/
def avgGateFidelity [Nonempty n] (i₀ : n) (Φ : MatrixMap n n) : ℝ :=
  ∫ W, (basisProjection (W : Matrix n n ℂ) i₀ *
      Φ (basisProjection (W : Matrix n n ℂ) i₀)).trace.re ∂unitaryHaarMeasure (a := n)

private theorem nm_trace_basisProjection (W : Matrix n n ℂ) (hW : Wᴴ * W = 1) (i : n) :
    (basisProjection W i).trace = 1 := by
  rw [basisProjection, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul,
    Matrix.trace_single_eq_same]

private theorem nm_trace_dephasing_basis (U W : Matrix n n ℂ) (i₀ : n) :
    (basisProjection W i₀ * dephasing U (basisProjection W i₀)).trace =
      ((∑ i, Complex.normSq ((Uᴴ * W) i i₀) ^ 2 : ℝ) : ℂ) := by
  rw [nm_dephasing_apply, Matrix.mul_sum, Matrix.trace_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ICO.LudersPromise.basisProjection_rankOne W,
    ICO.LudersPromise.basisProjection_rankOne U, ICO.LudersPromise.rankOne_four_trace]
  have hdot : (star (fun a => U a i) ⬝ᵥ (fun a => W a i₀)) = (Uᴴ * W) i i₀ := by
    simp [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hdot]

private theorem nm_fidelity_dephasing_pointwise (p : ℝ) (U : Matrix n n ℂ)
    (W : Matrix.unitaryGroup n ℂ) (i₀ : n) :
    (basisProjection (W : Matrix n n ℂ) i₀ *
        promiseDephasing p U (basisProjection (W : Matrix n n ℂ) i₀)).trace.re =
      (1 - p) + p * ∑ i, Complex.normSq ((Uᴴ * (W : Matrix n n ℂ)) i i₀) ^ 2 := by
  have hW : (W : Matrix n n ℂ)ᴴ * (W : Matrix n n ℂ) = 1 := W.2.1
  have hPP := basisProjection_mul (W : Matrix n n ℂ) hW i₀ i₀
  rw [if_pos rfl] at hPP
  simp only [promiseDephasing, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Matrix.mul_add, Matrix.mul_smul, hPP, Matrix.trace_add, Matrix.trace_smul,
    nm_trace_basisProjection _ hW, nm_trace_dephasing_basis, Complex.add_re, Complex.smul_re,
    Complex.one_re, Complex.ofReal_re, smul_eq_mul, mul_one]

private theorem nm_fidelity_depolarizing_pointwise [Nonempty n] (p : ℝ)
    (W : Matrix.unitaryGroup n ℂ) (i₀ : n) :
    (basisProjection (W : Matrix n n ℂ) i₀ *
        promiseDepolarizing p (basisProjection (W : Matrix n n ℂ) i₀)).trace.re =
      (1 - p) + p * (((Fintype.card n : ℝ) + 1)⁻¹ * 2) := by
  have hW : (W : Matrix n n ℂ)ᴴ * (W : Matrix n n ℂ) = 1 := W.2.1
  have hPP := basisProjection_mul (W : Matrix n n ℂ) hW i₀ i₀
  rw [if_pos rfl] at hPP
  have htr := nm_trace_basisProjection _ hW i₀
  simp only [promiseDepolarizing, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    nm_twirledDephasing_apply, htr, one_smul, Matrix.mul_add, Matrix.mul_smul,
    hPP, Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.smul_re, Complex.one_re,
    smul_eq_mul, mul_one]
  ring

/-- `E_{p,U}` has average gate infidelity `p(d-1)/(d+1)`. -/
theorem infidelity_promiseDephasing [Nontrivial n] (i₀ : n) (p : ℝ)
    (U : Matrix.unitaryGroup n ℂ) :
    1 - avgGateFidelity i₀ (promiseDephasing p (U : Matrix n n ℂ)) =
      p * (Fintype.card n - 1) / (Fintype.card n + 1) := by
  have hint : Integrable (fun W : Matrix.unitaryGroup n ℂ =>
      ∑ i, Complex.normSq (((U : Matrix n n ℂ)ᴴ * (W : Matrix n n ℂ)) i i₀) ^ 2)
      (unitaryHaarMeasure (a := n)) :=
    integrable_finsetSum _ fun i _ => ICO.LudersPromise.relative_entry_integrable U i i₀
  unfold avgGateFidelity
  simp only [nm_fidelity_dephasing_pointwise]
  rw [integral_add (integrable_const _) (hint.const_mul p), integral_const, integral_const_mul,
    integral_finsetSum _ fun i _ => ICO.LudersPromise.relative_entry_integrable U i i₀]
  simp only [ICO.LudersPromise.relative_fourth_entry_average, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, probReal_univ, one_smul]
  have hd : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hp : (Fintype.card n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- `M_p` has average gate infidelity `p(d-1)/(d+1)`. -/
theorem infidelity_promiseDepolarizing [Nontrivial n] (i₀ : n) (p : ℝ) :
    1 - avgGateFidelity i₀ (promiseDepolarizing (n := n) p) =
      p * (Fintype.card n - 1) / (Fintype.card n + 1) := by
  unfold avgGateFidelity
  simp only [nm_fidelity_depolarizing_pointwise, integral_const, probReal_univ, one_smul]
  have hp : (Fintype.card n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-! ### Kraus families of the two devices -/

/-- Kraus family of `E_{p,U}`: `√(1-p) I` and `√p P_i`. -/
def promiseDephasingKraus (p : ℝ) (U : Matrix n n ℂ) : Option n → Matrix n n ℂ :=
  ICO.OracleLift.mixtureKraus p (basisProjection U)

theorem promiseDephasingKraus_complete {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (U : Matrix.unitaryGroup n ℂ) :
    ∑ i, (promiseDephasingKraus p (U : Matrix n n ℂ) i)ᴴ *
      promiseDephasingKraus p (U : Matrix n n ℂ) i = 1 := by
  exact ICO.OracleLift.mixtureKraus_complete p hp _ (hidden_basis_kraus_complete _ U.2.1 U.2.2)

theorem ofKraus_promiseDephasingKraus {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (U : Matrix n n ℂ) :
    MatrixMap.ofKraus (promiseDephasingKraus p U) = promiseDephasing p U := by
  exact ICO.OracleLift.mixtureKraus_map p hp (basisProjection U)

omit [DecidableEq n] in
private theorem nm_promise_ratio_mem {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    p * (Fintype.card n : ℝ) / (Fintype.card n + 1) ∈ Set.Icc (0 : ℝ) 1 := by
  have hd : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have hd1 : (0 : ℝ) < Fintype.card n + 1 := by positivity
  refine ⟨div_nonneg (mul_nonneg hp.1 hd) hd1.le, (div_le_one hd1).mpr ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.2 hp.2) hd]

/-- Kraus family of `M_p = (1 - pd/(d+1)) id + (pd/(d+1)) Ω`. -/
def promiseDepolarizingKraus [Nonempty n] (p : ℝ) : Option (n × n) → Matrix n n ℂ :=
  ICO.OracleLift.mixtureKraus (p * Fintype.card n / (Fintype.card n + 1)) depolarizingKraus

theorem promiseDepolarizingKraus_complete [Nonempty n] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, (promiseDepolarizingKraus (n := n) p i)ᴴ * promiseDepolarizingKraus p i = 1 := by
  exact ICO.OracleLift.mixtureKraus_complete _ (nm_promise_ratio_mem hp) _
    depolarizing_kraus_complete

theorem ofKraus_promiseDepolarizingKraus [Nonempty n] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    MatrixMap.ofKraus (promiseDepolarizingKraus (n := n) p) = promiseDepolarizing p := by
  rw [promiseDepolarizing_eq, ← nm_ofKraus_depolarizingKraus]
  exact ICO.OracleLift.mixtureKraus_map _ (nm_promise_ratio_mem hp) _

end
end Indefinite
