import Indefinite.TCFunCalc

/-!
# The resolvent update and its telescoping sum (`LCResolvent`)

Tier C module, namespace `Indefinite.LC`. It imports `Indefinite.TCFunCalc` (functional calculus
of Hermitian matrices, Loewner order, `TC.inv_le_inv_of_posDef`, `TC.posSemidef_of_isProj`,
`TC.conjTranspose_mul_mul_le`) and no other Tier C module.

**Paper.** Appendix B (`force.tex`, §`sec:both`, after Lemma 9 `lem:locations`): to discount the
directions already tested, take `K_t = (I + θ ∑_{i<t} P_i)⁻¹` for Bell projectors `P_t`; "the
inverse update gives" `eq:resolvent`, `K_t - K_{t+1} ⪰ (θ/(1+θ)) K_t P_t K_t`, and summing gives
`∑_t K_t P_t K_t ⪯ O_λ(b) I` (`θ = λ/b`) on every input, while `⟨I - K_t⟩ ≤ θ(t-1)/N` because
`I - K_t ⪯ θ ∑_{i<t} P_i`. The same inequality is used in
* Appendix C (`locations.tex`, `app:fixed`): `∑_t K_t L_t K_t ⪯ 2I` (`θ = 1`);
* Appendix D (`weights.tex`): the weights `eq:weightsB`, `eq:weightsE`; in `app:lost`
  `Δ_J ⪯ θ K_old (∑_{j∈J} L_j) K_old` and `I - H⁻¹ ⪯ λY`; in `app:derivlow` `∑_t B_t ≲_λ b I`;
* Appendix F (`unequal.tex`): `K_t ⪰ I - (λ/β) ∑_{j<t} Φ_{R u_j}` and
  `∑_t K_t Φ_{R u_t} K_t ≲ β I`.

**Plan.** lower-bound outline C30, C31, E9 and §5.2 `LCResolvent`; lower-bound appendix outline
[L13], E17 and §5.1 `LAppLoewner` (its [L13] part); Tier C outline §5.2 (row
`LCResolvent`: `resolvent_step`, `resolvent_sum`, `one_sub_inv_le`, `one_sub_le_inv`) and
resolution R9 (`LCResolvent` takes `resolvent_step`, `resolvent_sum_le` and `one_sub_le_inv`;
`LAppLoewner` keeps Jensen, the `±`-lemmas, `rowsign` and E16). Consumer: `LAppLoewner`, and
through it `LAppWeightsDef` (`Kt`, `sum_Bt_le`, `Bt_le_one`, `sum_Est_le`), `LAppDyadic`
(`one_sub_Kt_eq`, `Δ_le`), `LAppFixedWeights` ([X3]), `LAppCalibration` ([H7] (8), (10)),
`LAppNormLow`, `LAppInvCompression`.

## Conventions
* Matrices are `Matrix ι ι ℂ` over a finite type with `open scoped MatrixOrder`
  (`A ≤ B ↔ (B - A).PosSemidef`, `Matrix.le_iff`). Loewner bounds use complex scalars
  `((c : ℝ) : ℂ) • 1`, as in `TCFunCalcA`; a real strength `θ` acts as `(θ : ℂ) • S`. Inverses
  are Mathlib's `A⁻¹` (`0` for a singular matrix).
* An orthogonal projection (`IsOrthProj P` in the plans) is given by the two hypotheses
  `P.IsHermitian` and `P * P = P` (as in `TC.posSemidef_of_isProj`, `TC.isProj_le_one`).
* The weights `resolventWeight θ P t = (1 + θ ∑_{i<t} P_i)⁻¹` (LC's `Kt t`, LApp's `Kr t`) are
  indexed by any preorder with finite lower intervals: `Fin T` for slot positions, or `ℕ`
  (where `Finset.Iio t = Finset.range t`, `Nat.Iio_eq_range`). A position that does not count
  (an untagged one) carries `P t = 0`.

## Main statements
* scalar comparisons (C30 step 3): `inv_ge_of_le_scalar` (`0 ≺ X ⪯ c·1 ⇒ X⁻¹ ⪰ c⁻¹·1`),
  `inv_le_of_scalar_le`; helpers `posDef_one_add_smul`, `posDef_inv_add_smul`;
* `one_sub_inv_le : 1 - (1 + X)⁻¹ ⪯ X` (C30 step 6, C31) and
  `one_sub_le_inv : 1 - θS ⪯ (1 + θS)⁻¹` (E17, `unequal.tex`);
* one update, `M = K⁻¹ + θS`: the identity `resolvent_diff_eq` (`K - M⁻¹ = θKSK - θ²KSM⁻¹SK`),
  `resolvent_step_nonneg` (`0 ⪯ K - M⁻¹`), `resolvent_step_le` (`K - M⁻¹ ⪯ θKSK` for every
  `S ⪰ 0`; [L19] step (1)) and `resolvent_step` (`K - M⁻¹ ⪰ (θ/(1+θ)) KPK` for a projection `P`
  and `0 ≺ K ⪯ 1`; C30 steps 1–4, [L13]);
* the weights: `resolventWeight`, `resolventWeight_of_isMin`, `resolventWeight_posDef`,
  `resolventWeight_le_one`, `one_sub_resolventWeight_le` (C31), `one_sub_le_resolventWeight`,
  `inv_resolventWeight_add_smul` and `resolventWeight_succ` (C30 step 5:
  `K_{t+1} = (K_t⁻¹ + θP_t)⁻¹`), `resolventWeight_step` (`eq:resolvent` itself);
* the sums: `resolvent_telescope` (on a finite lower set `u`:
  `(θ/(1+θ)) ∑_{t∈u} K_tP_tK_t ⪯ 1 - (1 + θ∑_{i∈u} P_i)⁻¹`), `resolvent_telescope_Iio`
  (`⪯ 1 - K_t` for the prefix `t' < t`), `resolvent_sum_le` (any finite set of indices) and
  `resolvent_sum` (all of `Fin T`): `∑_t K_t P_t K_t ⪯ ((1+θ)/θ)·1`;
* `mul_mul_le_one_of_le_one` (`KQK ⪯ 1` for `0 ⪯ K ⪯ 1`, `Q ⪯ 1`; LApp `Bt_le_one`).

## Route
1. `inv_le_of_scalar_le`: `TC.inv_le_inv_of_posDef` against the positive definite `c·1`, with
   `(c·1)⁻¹ = c⁻¹·1` (`Matrix.inv_eq_left_inv`). `inv_ge_of_le_scalar`: for empty `ι` both sides
   are equal (`Subsingleton`); otherwise `c > 0` (an eigenvalue of `X` lies in `(0, c]`:
   `TC.le_smul_one_iff`, `TC.spectrum_pos_of_posDef`), then `TC.inv_le_inv_of_posDef hX h`.
   Alternatively compare `TC.inv_eq_cfc` with `TC.cfc_const_eq` on the spectrum.
2. `one_sub_inv_le`: `(1 + X)⁻¹ = cfc (fun x => (1 + x)⁻¹) X` (`TC.inv_eq_cfc`,
   `TC.cfc_one_add`), `1 = cfc 1 X`, `X = cfc id X` (`TC.cfc_const_eq`, `TC.cfc_id_eq`,
   `TC.cfc_sub_cfc`), and `1 - (1 + x)⁻¹ ≤ x` for `x ≥ 0` (`TC.cfc_le_cfc_of_le`,
   `TC.spectrum_nonneg_of_posSemidef`).
3. `resolvent_diff_eq`: `KM = 1 + θKS` and `MK = 1 + θSK` give `K - M⁻¹ = θKSM⁻¹` and
   `M⁻¹ = K - θM⁻¹SK` (`Matrix.mul_nonsing_inv`, `Matrix.nonsing_inv_mul`; `M` is positive
   definite by `posDef_inv_add_smul`).
4. `resolvent_step_le`: drop `θ²(SK)ᴴM⁻¹(SK) ⪰ 0` (`Matrix.PosSemidef.conjTranspose_mul_mul_same`
   with `M⁻¹ ≻ 0`, `(SK)ᴴ = KS`).
5. `resolvent_step`: `1 ⪯ K⁻¹` (`TC.inv_le_inv_of_posDef hK hK1`), so `1 + θP ⪯ M` and
   `M⁻¹ ⪯ (1 + θP)⁻¹ = 1 - (θ/(1+θ))P` (check the product, `Matrix.inv_eq_right_inv`); hence
   `P M⁻¹ P ⪯ (1+θ)⁻¹ P`, and the congruence by `K` (`TC.conjTranspose_mul_mul_le` with
   `T = PK`) gives `KPM⁻¹PK ⪯ (1+θ)⁻¹KPK`; insert into `resolvent_diff_eq`
   (`θ - θ²/(1+θ) = θ/(1+θ)`). (LApp [L13] route instead: `M⁻¹ = R(1 + θQ)⁻¹R` with
   `R = cfc Real.sqrt K`, `Q = RPR`, `0 ⪯ Q ⪯ K ⪯ 1`, and `θx/(1+θx) ≥ θx/(1+θ)` on `[0, 1]`.)
6. `resolvent_telescope`: `Finset.induction_on_max` on `u`. If `u = insert a s` is a lower set
   and every element of `s` is `< a`, then `s` is a lower set and `Finset.Iio a = s`; add
   `resolventWeight_step` at `a` to the induction hypothesis (`Finset.sum_insert`).
7. `resolvent_sum_le`: enlarge `s` to the lower set `s.biUnion Finset.Iic` (the terms are
   `⪰ 0`: `Matrix.PosSemidef.conjTranspose_mul_mul_same`; `Finset.sum_le_sum_of_subset_of_nonneg`),
   apply `resolvent_telescope`, drop `(1 + θ∑P)⁻¹ ⪰ 0` (`Matrix.PosDef.inv`) and multiply by
   `(1+θ)/θ`.
8. `mul_mul_le_one_of_le_one`: `KQK ⪯ KK` (`TC.conjTranspose_mul_mul_le`, `Kᴴ = K`) and
   `KK ⪯ 1` (`TC.cfc_mul_cfc`: `x² ≤ 1` on the spectrum, which lies in `[0, 1]`).

## Deviations from the plans' pseudocode
* `IsOrthProj P` / `IsProj P` become `P.IsHermitian` and `P * P = P`; LApp's
  `0 ≤ K ∧ IsUnit K` becomes `K.PosDef` (`Matrix.PosSemidef.posDef_iff_isUnit`).
* Real scalars are written `((r : ℝ) : ℂ) • _`.
* `resolvent_sum_le` (LApp's name) is stated for every finite set `s` of indices in a linear order
  with finite lower intervals, so partial sums `∑_{s<t}` (`sum_Est_le`) and `ℕ`-indexed families
  are covered; `resolvent_sum` (LC: `P : Fin T → _`, the sum over all `t`) is its case
  `s = Finset.univ`.
* C30 step 1 (Woodbury, `Matrix.add_mul_mul_inv_eq_sub`) is replaced by the elementary identity
  `resolvent_diff_eq`; the plan's route stays possible inside the proof of `resolvent_step`.
* New names (not in the plans' lists): `inv_le_of_scalar_le`, `posDef_one_add_smul`,
  `posDef_inv_add_smul`, `resolvent_diff_eq`, `resolvent_step_nonneg`, `resolvent_step_le`,
  `resolventWeight` and its lemmas, `inv_resolventWeight_add_smul`, `resolventWeight_succ`,
  `resolventWeight_step`, `resolvent_telescope`, `resolvent_telescope_Iio`,
  `mul_mul_le_one_of_le_one`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Indefinite.LC

noncomputable section

section Loewner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace LCResolventAux

/-- `1 = cfc 1 A` for Hermitian `A`. -/
theorem one_eq_cfc {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (1 : Matrix ι ι ℂ) = cfc (fun _ : ℝ => (1 : ℝ)) A := by
  rw [TC.cfc_const_eq hA, Complex.ofReal_one, one_smul]

/-- `(c·1)⁻¹ = c⁻¹·1` for a real `c ≠ 0`. -/
theorem smul_one_inv {c : ℝ} (hc : c ≠ 0) :
    ((c : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ = ((c⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hc, Complex.ofReal_one, one_smul]

/-- The update identity for an abstract `M = K⁻¹ + tS` (with `K`, `M` invertible):
`K - M⁻¹ = t KSK - t² K S M⁻¹ S K`. -/
theorem diff_aux {K S M : Matrix ι ι ℂ} (hKd : IsUnit K.det) (hMd : IsUnit M.det) {t : ℂ}
    (hM : K⁻¹ + t • S = M) :
    K - M⁻¹ = t • (K * S * K) - t ^ 2 • (K * S * M⁻¹ * S * K) := by
  have hKM : K * M = 1 + t • (K * S) := by
    rw [← hM, Matrix.mul_add, Matrix.mul_nonsing_inv (A := K) hKd, Matrix.mul_smul]
  have hMK : M * K = 1 + t • (S * K) := by
    rw [← hM, Matrix.add_mul, Matrix.nonsing_inv_mul (A := K) hKd, Matrix.smul_mul]
  have e1 : K - M⁻¹ = t • (K * S * M⁻¹) := by
    have h : K * M * M⁻¹ = M⁻¹ + t • (K * S * M⁻¹) := by
      rw [hKM, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv (A := M) hMd, Matrix.mul_one] at h
    exact sub_eq_iff_eq_add'.2 h
  have e2 : M⁻¹ = K - t • (M⁻¹ * S * K) := by
    have h : M⁻¹ * (M * K) = M⁻¹ + t • (M⁻¹ * S * K) := by
      rw [hMK, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul (A := M) hMd, Matrix.one_mul] at h
    exact eq_sub_of_add_eq h.symm
  calc K - M⁻¹ = t • (K * S * M⁻¹) := e1
    _ = t • (K * S * (K - t • (M⁻¹ * S * K))) := by rw [← e2]
    _ = t • (K * S * K) - t ^ 2 • (K * S * M⁻¹ * S * K) := by
        rw [Matrix.mul_sub, Matrix.mul_smul, smul_sub, smul_smul, pow_two]
        simp only [Matrix.mul_assoc]

end LCResolventAux

/-! ### Scalar comparisons (C30 step 3) and positivity helpers -/

/-- **C30 step 3.** `0 ≺ X ⪯ c·1` gives `X⁻¹ ⪰ c⁻¹·1` (the eigenvalues of `X` lie in `(0, c]`).
No hypothesis on `c` is needed: for a nonempty index type `c > 0` is forced, and for an empty one
all matrices are equal. -/
theorem inv_ge_of_le_scalar {X : Matrix ι ι ℂ} (hX : X.PosDef) {c : ℝ}
    (h : X ≤ (c : ℂ) • (1 : Matrix ι ι ℂ)) :
    ((c⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) ≤ X⁻¹ := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · exact le_of_eq (Matrix.ext fun a => isEmptyElim a)
  · have hmem : hX.isHermitian.eigenvalues i ∈ spectrum ℝ X := by
      rw [hX.isHermitian.spectrum_real_eq_range_eigenvalues]
      exact Set.mem_range_self i
    have hc : 0 < c := lt_of_lt_of_le (hX.eigenvalues_pos i)
      ((TC.le_smul_one_iff hX.isHermitian c).1 h _ hmem)
    have h' := TC.inv_le_inv_of_posDef hX h
    rwa [LCResolventAux.smul_one_inv hc.ne'] at h'

/-- The dual comparison: `c·1 ⪯ X` with `c > 0` gives `X⁻¹ ⪯ c⁻¹·1` (for instance `K_t ⪯ 1`). -/
theorem inv_le_of_scalar_le {X : Matrix ι ι ℂ} {c : ℝ} (hc : 0 < c)
    (h : (c : ℂ) • (1 : Matrix ι ι ℂ) ≤ X) :
    X⁻¹ ≤ ((c⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  have hpd : ((c : ℂ) • (1 : Matrix ι ι ℂ)).PosDef :=
    Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hc)
  have h' := TC.inv_le_inv_of_posDef hpd h
  rwa [LCResolventAux.smul_one_inv hc.ne'] at h'

omit [Fintype ι] in
/-- `1 + θS` is positive definite for `S ⪰ 0` and `θ ≥ 0`. -/
theorem posDef_one_add_smul {S : Matrix ι ι ℂ} (hS : S.PosSemidef) {θ : ℝ} (hθ : 0 ≤ θ) :
    (1 + (θ : ℂ) • S).PosDef :=
  Matrix.PosDef.one.add_posSemidef (hS.smul (Complex.zero_le_real.mpr hθ))

/-- `K⁻¹ + θS` is positive definite for `K ≻ 0`, `S ⪰ 0` and `θ ≥ 0`. -/
theorem posDef_inv_add_smul {K S : Matrix ι ι ℂ} (hK : K.PosDef) (hS : S.PosSemidef) {θ : ℝ}
    (hθ : 0 ≤ θ) : (K⁻¹ + (θ : ℂ) • S).PosDef :=
  hK.inv.add_posSemidef (hS.smul (Complex.zero_le_real.mpr hθ))

/-! ### `1 - (1 + X)⁻¹ ⪯ X` and `1 - X ⪯ (1 + X)⁻¹` (C30 step 6, C31, E17) -/

/-- **C30 step 6** (used for C31): `1 - (1 + X)⁻¹ ⪯ X` for `X ⪰ 0`, since
`1 - 1/(1+x) = x/(1+x) ≤ x` on the spectrum (`weights.tex`: `I - H⁻¹ ⪯ λY`). -/
theorem one_sub_inv_le {X : Matrix ι ι ℂ} (hX : X.PosSemidef) : 1 - (1 + X)⁻¹ ≤ X := by
  have hXh := hX.isHermitian
  have hu : IsUnit (1 + X) := (Matrix.PosDef.one.add_posSemidef hX).isUnit
  have h1 : (1 + X)⁻¹ = cfc (fun x : ℝ => (1 + x)⁻¹) X := by
    rw [TC.inv_eq_cfc (Matrix.isHermitian_one.add hXh) hu, TC.cfc_one_add hXh]
  have h2 : (1 : Matrix ι ι ℂ) - cfc (fun x : ℝ => (1 + x)⁻¹) X =
      cfc (fun x : ℝ => 1 - (1 + x)⁻¹) X := by
    conv_lhs => rw [LCResolventAux.one_eq_cfc hXh]
    exact TC.cfc_sub_cfc _ _ _
  calc 1 - (1 + X)⁻¹ = cfc (fun x : ℝ => 1 - (1 + x)⁻¹) X := by rw [h1, h2]
    _ ≤ cfc (fun x : ℝ => x) X := TC.cfc_le_cfc_of_le fun x hx => by
        have hx0 := TC.spectrum_nonneg_of_posSemidef hX x hx
        have hpos : (0 : ℝ) < 1 + x := by linarith
        have h3 : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have h4 : (1 + x) * (1 + x)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
        have h5 := mul_le_mul_of_nonneg_left h3 hx0
        show 1 - (1 + x)⁻¹ ≤ x
        nlinarith
    _ = X := TC.cfc_id_eq hXh

/-- **E17** (LApp `one_sub_le_inv`, `(1 + x)⁻¹ ≥ 1 - x`): `1 - θS ⪯ (1 + θS)⁻¹` for `S ⪰ 0` and
`θ ≥ 0` (`unequal.tex`: `K_t ⪰ I - (λ/β) ∑_{j<t} Φ_{R u_j}`). A rearrangement of
`one_sub_inv_le`. -/
theorem one_sub_le_inv {S : Matrix ι ι ℂ} (hS : S.PosSemidef) {θ : ℝ} (hθ : 0 ≤ θ) :
    1 - (θ : ℂ) • S ≤ (1 + (θ : ℂ) • S)⁻¹ :=
  sub_le_comm.mp (one_sub_inv_le (hS.smul (Complex.zero_le_real.mpr hθ)))

/-! ### One update of the inverse (C30 steps 1–4, [L13], [L19] step (1)) -/

/-- **The update identity.** With `M = K⁻¹ + θS` (positive definite):
`K - M⁻¹ = θ KSK - θ² K S M⁻¹ S K`. It replaces the Woodbury identity of C30 step 1. -/
theorem resolvent_diff_eq {K S : Matrix ι ι ℂ} (hK : K.PosDef) (hS : S.PosSemidef) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    K - (K⁻¹ + (θ : ℂ) • S)⁻¹ =
      (θ : ℂ) • (K * S * K) - (θ : ℂ) ^ 2 • (K * S * (K⁻¹ + (θ : ℂ) • S)⁻¹ * S * K) := by
  have hMpd := posDef_inv_add_smul hK hS hθ
  exact LCResolventAux.diff_aux (t := (θ : ℂ))
    ((Matrix.isUnit_iff_isUnit_det (A := K)).1 hK.isUnit)
    ((Matrix.isUnit_iff_isUnit_det (A := K⁻¹ + (θ : ℂ) • S)).1 hMpd.isUnit) rfl

/-- The update decreases the inverse: `0 ⪯ K - (K⁻¹ + θS)⁻¹` for `K ≻ 0`, `S ⪰ 0`, `θ ≥ 0`
(the inverse is operator antitone). -/
theorem resolvent_step_nonneg {K S : Matrix ι ι ℂ} (hK : K.PosDef) (hS : S.PosSemidef) {θ : ℝ}
    (hθ : 0 ≤ θ) : 0 ≤ K - (K⁻¹ + (θ : ℂ) • S)⁻¹ := by
  have h := TC.inv_le_inv_of_posDef hK.inv
    (le_add_of_nonneg_right (hS.smul (Complex.zero_le_real.mpr hθ)).nonneg :
      K⁻¹ ≤ K⁻¹ + (θ : ℂ) • S)
  rw [Matrix.nonsing_inv_nonsing_inv (A := K)
    ((Matrix.isUnit_iff_isUnit_det (A := K)).1 hK.isUnit)] at h
  exact sub_nonneg.2 h

/-- **Upper bound for one update** ([L19] step (1), `weights.tex` `app:lost`:
`Δ_J ⪯ θ K_old (∑_{j∈J} L_j) K_old`): `K - (K⁻¹ + θS)⁻¹ ⪯ θ KSK` for every `K ≻ 0`, `S ⪰ 0`,
`θ ≥ 0` (no bound `K ⪯ 1` and no projection needed). -/
theorem resolvent_step_le {K S : Matrix ι ι ℂ} (hK : K.PosDef) (hS : S.PosSemidef) {θ : ℝ}
    (hθ : 0 ≤ θ) : K - (K⁻¹ + (θ : ℂ) • S)⁻¹ ≤ (θ : ℂ) • (K * S * K) := by
  have hdiff := resolvent_diff_eq hK hS hθ
  have hMpd := posDef_inv_add_smul hK hS hθ
  generalize K⁻¹ + (θ : ℂ) • S = M at hdiff hMpd ⊢
  have hθ2 : (0 : ℂ) ≤ (θ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow]
    exact Complex.zero_le_real.mpr (sq_nonneg θ)
  have e : K * S * M⁻¹ * S * K = (S * K)ᴴ * M⁻¹ * (S * K) := by
    rw [Matrix.conjTranspose_mul, hK.isHermitian.eq, hS.isHermitian.eq]
    simp only [Matrix.mul_assoc]
  rw [hdiff, Matrix.le_iff, sub_sub_cancel, e]
  exact (hMpd.inv.posSemidef.conjTranspose_mul_mul_same (S * K)).smul hθ2

/-- **C30 steps 1–4, [L13]** (`eq:resolvent`, one step): for `0 ≺ K ⪯ 1`, an orthogonal
projection `P` and `θ > 0`, `K - (K⁻¹ + θP)⁻¹ ⪰ (θ/(1+θ)) KPK`. -/
theorem resolvent_step (K P : Matrix ι ι ℂ) (hK : K.PosDef) (hK1 : K ≤ 1) (hP : P.IsHermitian)
    (hPP : P * P = P) (θ : ℝ) (hθ : 0 < θ) :
    ((θ / (1 + θ) : ℝ) : ℂ) • (K * P * K) ≤ K - (K⁻¹ + (θ : ℂ) • P)⁻¹ := by
  have hP0 : P.PosSemidef := TC.posSemidef_of_isProj hP hPP
  have hθ1 : (0 : ℝ) < 1 + θ := by linarith
  have hc1 : θ / (1 + θ) * (1 + θ) = θ := div_mul_cancel₀ θ hθ1.ne'
  have hcC : ((θ / (1 + θ) : ℝ) : ℂ) * (1 + (θ : ℂ)) = (θ : ℂ) := by exact_mod_cast hc1
  have hθ2 : (0 : ℂ) ≤ (θ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow]
    exact Complex.zero_le_real.mpr (sq_nonneg θ)
  -- `1 ⪯ K⁻¹`, hence `1 + θP ⪯ M := K⁻¹ + θP`
  have hKi : (1 : Matrix ι ι ℂ) ≤ K⁻¹ := by
    have h := TC.inv_le_inv_of_posDef hK hK1
    rwa [inv_one] at h
  have hdiff := resolvent_diff_eq hK hP0 hθ.le
  have h1M : 1 + (θ : ℂ) • P ≤ K⁻¹ + (θ : ℂ) • P := add_le_add hKi le_rfl
  generalize K⁻¹ + (θ : ℂ) • P = M at hdiff h1M ⊢
  -- `M⁻¹ ⪯ (1 + θP)⁻¹ = 1 - cP` with `c = θ/(1+θ)`
  have hMi : M⁻¹ ≤ (1 + (θ : ℂ) • P)⁻¹ :=
    TC.inv_le_inv_of_posDef (posDef_one_add_smul hP0 hθ.le) h1M
  have hinv : (1 + (θ : ℂ) • P)⁻¹ = 1 - ((θ / (1 + θ) : ℝ) : ℂ) • P := by
    apply Matrix.inv_eq_right_inv
    have hs : (θ : ℂ) - ((θ / (1 + θ) : ℝ) : ℂ) - (θ : ℂ) * ((θ / (1 + θ) : ℝ) : ℂ) = 0 := by
      linear_combination (-1 : ℂ) * hcC
    calc (1 + (θ : ℂ) • P) * (1 - ((θ / (1 + θ) : ℝ) : ℂ) • P)
        = 1 + ((θ : ℂ) - ((θ / (1 + θ) : ℝ) : ℂ) - (θ : ℂ) * ((θ / (1 + θ) : ℝ) : ℂ)) • P := by
          rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
            Matrix.mul_smul, hPP, smul_smul, sub_smul, sub_smul]
          abel
      _ = 1 := by rw [hs, zero_smul, add_zero]
  -- `P M⁻¹ P ⪯ P (1 - cP) P = (1 - c) P`
  have hPMP : P * M⁻¹ * P ≤ (1 - ((θ / (1 + θ) : ℝ) : ℂ)) • P := by
    have h := TC.conjTranspose_mul_mul_le hMi P
    rw [hP.eq, hinv] at h
    refine h.trans_eq ?_
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.smul_mul, hPP, sub_smul, one_smul]
  -- the congruence by `K`: `K P M⁻¹ P K ⪯ (1 - c) K P K`
  have hY : K * P * M⁻¹ * P * K ≤ (1 - ((θ / (1 + θ) : ℝ) : ℂ)) • (K * P * K) := by
    have h := TC.conjTranspose_mul_mul_le hPMP K
    rw [hK.isHermitian.eq] at h
    calc K * P * M⁻¹ * P * K = K * (P * M⁻¹ * P) * K := by simp only [Matrix.mul_assoc]
      _ ≤ K * ((1 - ((θ / (1 + θ) : ℝ) : ℂ)) • P) * K := h
      _ = (1 - ((θ / (1 + θ) : ℝ) : ℂ)) • (K * P * K) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
  -- insert into the update identity: `θ - c = θ² (1 - c)`
  have hs2 : (θ : ℂ) - ((θ / (1 + θ) : ℝ) : ℂ) =
      (θ : ℂ) ^ 2 * (1 - ((θ / (1 + θ) : ℝ) : ℂ)) := by
    linear_combination ((θ : ℂ) - 1) * hcC
  have e : (θ : ℂ) • (K * P * K) - (θ : ℂ) ^ 2 • (K * P * M⁻¹ * P * K) -
        ((θ / (1 + θ) : ℝ) : ℂ) • (K * P * K) =
      (θ : ℂ) ^ 2 • ((1 - ((θ / (1 + θ) : ℝ) : ℂ)) • (K * P * K) - K * P * M⁻¹ * P * K) := by
    rw [smul_sub, smul_smul, ← hs2, sub_smul]
    abel
  rw [hdiff, Matrix.le_iff, e]
  exact (Matrix.le_iff.1 hY).smul hθ2

/-- `KQK ⪯ 1` for `0 ⪯ K ⪯ 1` and `Q ⪯ 1` (LApp `Bt_le_one`: `K_t L_t K_t ⪯ 1`). -/
theorem mul_mul_le_one_of_le_one {K Q : Matrix ι ι ℂ} (hK : K.PosSemidef) (hK1 : K ≤ 1)
    (hQ : Q ≤ 1) : K * Q * K ≤ 1 := by
  have hKh := hK.isHermitian
  have h1 : K * Q * K ≤ K * K := by
    have h := TC.conjTranspose_mul_mul_le hQ K
    rwa [hKh.eq, Matrix.mul_one] at h
  have hspec1 : ∀ x ∈ spectrum ℝ K, x ≤ 1 := by
    refine (TC.le_smul_one_iff hKh 1).1 ?_
    rw [Complex.ofReal_one, one_smul]
    exact hK1
  have e1 : K * K = cfc (fun x : ℝ => x * x) K := by
    have h := TC.cfc_mul_cfc (fun x : ℝ => x) (fun x : ℝ => x) K
    rwa [TC.cfc_id_eq hKh] at h
  have h2 : K * K ≤ 1 := by
    calc K * K = cfc (fun x : ℝ => x * x) K := e1
      _ ≤ cfc (fun _ : ℝ => (1 : ℝ)) K := TC.cfc_le_cfc_of_le fun x hx => by
          have h0 := TC.spectrum_nonneg_of_posSemidef hK x hx
          have h1' := hspec1 x hx
          show x * x ≤ 1
          nlinarith
      _ = 1 := (LCResolventAux.one_eq_cfc hKh).symm
  exact h1.trans h2

/-! ### The resolvent weights (`eq:resolvent`, C30 step 5, C31) -/

section Weights

variable {τ : Type*}

/-- **The resolvent weights** (`force.tex`; LC `Kt`, LApp `Kr`, Def B.4 `Kt`):
`K_t = (1 + θ ∑_{i<t} P_i)⁻¹`. -/
def resolventWeight [Preorder τ] [LocallyFiniteOrderBot τ] (θ : ℝ) (P : τ → Matrix ι ι ℂ)
    (t : τ) : Matrix ι ι ℂ :=
  (1 + (θ : ℂ) • ∑ i ∈ Finset.Iio t, P i)⁻¹

/-- At a minimal index (for instance `t = 0` in `ℕ` or in `Fin (T + 1)`) the weight is `1`. -/
theorem resolventWeight_of_isMin [Preorder τ] [LocallyFiniteOrderBot τ] (θ : ℝ)
    (P : τ → Matrix ι ι ℂ) {t : τ} (ht : IsMin t) : resolventWeight θ P t = 1 := by
  rw [resolventWeight, Finset.Iio_eq_empty.2 ht, Finset.sum_empty, smul_zero, add_zero, inv_one]

/-- The weights are positive definite. -/
theorem resolventWeight_posDef [Preorder τ] [LocallyFiniteOrderBot τ] {P : τ → Matrix ι ι ℂ}
    (hP : ∀ i, (P i).PosSemidef) {θ : ℝ} (hθ : 0 ≤ θ) (t : τ) :
    (resolventWeight θ P t).PosDef :=
  (posDef_one_add_smul (Matrix.posSemidef_sum (Finset.Iio t) fun i _ => hP i) hθ).inv

/-- The weights are at most `1`. -/
theorem resolventWeight_le_one [Preorder τ] [LocallyFiniteOrderBot τ] {P : τ → Matrix ι ι ℂ}
    (hP : ∀ i, (P i).PosSemidef) {θ : ℝ} (hθ : 0 ≤ θ) (t : τ) :
    resolventWeight θ P t ≤ 1 := by
  have h := TC.inv_le_inv_of_posDef (Matrix.PosDef.one : (1 : Matrix ι ι ℂ).PosDef)
    (le_add_of_nonneg_right
      ((Matrix.posSemidef_sum (Finset.Iio t) fun i _ => hP i).smul
        (Complex.zero_le_real.mpr hθ)).nonneg :
      (1 : Matrix ι ι ℂ) ≤ 1 + (θ : ℂ) • ∑ i ∈ Finset.Iio t, P i)
  rwa [inv_one] at h

/-- **C31** (the loss of a weight): `1 - K_t ⪯ θ ∑_{i<t} P_i` (`force.tex`:
`⟨I - K_t⟩ ≤ θ(t-1)/N`). -/
theorem one_sub_resolventWeight_le [Preorder τ] [LocallyFiniteOrderBot τ]
    {P : τ → Matrix ι ι ℂ} (hP : ∀ i, (P i).PosSemidef) {θ : ℝ} (hθ : 0 ≤ θ) (t : τ) :
    1 - resolventWeight θ P t ≤ (θ : ℂ) • ∑ i ∈ Finset.Iio t, P i :=
  one_sub_inv_le ((Matrix.posSemidef_sum (Finset.Iio t) fun i _ => hP i).smul
    (Complex.zero_le_real.mpr hθ))

/-- `K_t ⪰ 1 - θ ∑_{i<t} P_i` (`unequal.tex`: `K_t ⪰ I - (λ/β) ∑_{j<t} Φ_{R u_j}`). -/
theorem one_sub_le_resolventWeight [Preorder τ] [LocallyFiniteOrderBot τ]
    {P : τ → Matrix ι ι ℂ} (hP : ∀ i, (P i).PosSemidef) {θ : ℝ} (hθ : 0 ≤ θ) (t : τ) :
    1 - (θ : ℂ) • ∑ i ∈ Finset.Iio t, P i ≤ resolventWeight θ P t :=
  one_sub_le_inv (Matrix.posSemidef_sum (Finset.Iio t) fun i _ => hP i) hθ

/-- **C30 step 5** (the update): `K_t⁻¹ + θP_t = 1 + θ ∑_{i ≤ t} P_i`, so the next weight is
`(K_t⁻¹ + θP_t)⁻¹`. -/
theorem inv_resolventWeight_add_smul [PartialOrder τ] [LocallyFiniteOrderBot τ]
    {P : τ → Matrix ι ι ℂ} (hP : ∀ i, (P i).PosSemidef) {θ : ℝ} (hθ : 0 ≤ θ) (t : τ) :
    (resolventWeight θ P t)⁻¹ + (θ : ℂ) • P t = 1 + (θ : ℂ) • ∑ i ∈ Finset.Iic t, P i := by
  have hU : IsUnit (1 + (θ : ℂ) • ∑ i ∈ Finset.Iio t, P i).det :=
    (Matrix.isUnit_iff_isUnit_det (A := 1 + (θ : ℂ) • ∑ i ∈ Finset.Iio t, P i)).1
      (posDef_one_add_smul (Matrix.posSemidef_sum (Finset.Iio t) fun i _ => hP i) hθ).isUnit
  rw [resolventWeight, Matrix.nonsing_inv_nonsing_inv (A := 1 + (θ : ℂ) • ∑ i ∈ Finset.Iio t, P i) hU,
    Finset.Iic_eq_cons_Iio, Finset.sum_cons, smul_add]
  abel

/-- **C30 step 5 for `ℕ`-indexed weights**: `K_{t+1} = (K_t⁻¹ + θP_t)⁻¹`. -/
theorem resolventWeight_succ {P : ℕ → Matrix ι ι ℂ} (hP : ∀ i, (P i).PosSemidef) {θ : ℝ}
    (hθ : 0 ≤ θ) (t : ℕ) :
    resolventWeight θ P (t + 1) = ((resolventWeight θ P t)⁻¹ + (θ : ℂ) • P t)⁻¹ := by
  rw [inv_resolventWeight_add_smul hP hθ t, resolventWeight, Finset.Iio_add_one_eq_Iic]

/-- **`eq:resolvent`** (`force.tex`) in terms of the weights:
`K_t - K_{t+1} ⪰ (θ/(1+θ)) K_t P_t K_t`, where `K_{t+1} = (1 + θ ∑_{i ≤ t} P_i)⁻¹`. -/
theorem resolventWeight_step [PartialOrder τ] [LocallyFiniteOrderBot τ] (P : τ → Matrix ι ι ℂ)
    (hP : ∀ i, (P i).IsHermitian) (hPP : ∀ i, P i * P i = P i) {θ : ℝ} (hθ : 0 < θ) (t : τ) :
    ((θ / (1 + θ) : ℝ) : ℂ) • (resolventWeight θ P t * P t * resolventWeight θ P t) ≤
      resolventWeight θ P t - (1 + (θ : ℂ) • ∑ i ∈ Finset.Iic t, P i)⁻¹ := by
  have hP0 : ∀ i, (P i).PosSemidef := fun i => TC.posSemidef_of_isProj (hP i) (hPP i)
  rw [← inv_resolventWeight_add_smul hP0 hθ.le t]
  exact resolvent_step _ _ (resolventWeight_posDef hP0 hθ.le t)
    (resolventWeight_le_one hP0 hθ.le t) (hP t) (hPP t) θ hθ

/-! ### Telescoping (C30 step 5, [L13] (4)) -/

/-- **Telescoping on a lower set** (C30 step 5): for a finite lower set `u` of indices,
`(θ/(1+θ)) ∑_{t∈u} K_t P_t K_t ⪯ 1 - (1 + θ ∑_{i∈u} P_i)⁻¹`. -/
theorem resolvent_telescope [LinearOrder τ] [LocallyFiniteOrderBot τ] (P : τ → Matrix ι ι ℂ)
    (hP : ∀ i, (P i).IsHermitian) (hPP : ∀ i, P i * P i = P i) {θ : ℝ} (hθ : 0 < θ)
    {u : Finset τ} (hu : IsLowerSet (u : Set τ)) :
    ((θ / (1 + θ) : ℝ) : ℂ) • ∑ t ∈ u, resolventWeight θ P t * P t * resolventWeight θ P t ≤
      1 - (1 + (θ : ℂ) • ∑ i ∈ u, P i)⁻¹ := by
  revert hu
  induction u using Finset.induction_on_max with
  | empty =>
    intro _
    simp
  | insert a s hlt ih =>
    intro hu
    -- `s` is a lower set and `Iio a = s`
    have hs : IsLowerSet (s : Set τ) := by
      intro x y hyx hx
      have hy : y ∈ insert a s := Finset.mem_coe.1
        (hu hyx (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hx))))
      rcases Finset.mem_insert.1 hy with hya | hy'
      · subst hya
        exact absurd (hlt x (Finset.mem_coe.1 hx)) (not_lt.2 hyx)
      · exact Finset.mem_coe.2 hy'
    have hIio : Finset.Iio a = s := by
      ext x
      rw [Finset.mem_Iio]
      constructor
      · intro hxa
        have hx : x ∈ insert a s := Finset.mem_coe.1
          (hu hxa.le (Finset.mem_coe.2 (Finset.mem_insert_self a s)))
        rcases Finset.mem_insert.1 hx with hxa' | hx'
        · subst hxa'
          exact absurd hxa (lt_irrefl _)
        · exact hx'
      · exact hlt x
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have e1 : ∑ t ∈ insert a s, resolventWeight θ P t * P t * resolventWeight θ P t =
        resolventWeight θ P a * P a * resolventWeight θ P a +
          ∑ t ∈ s, resolventWeight θ P t * P t * resolventWeight θ P t :=
      Finset.sum_insert ha
    have e2 : resolventWeight θ P a = (1 + (θ : ℂ) • ∑ i ∈ s, P i)⁻¹ := by
      rw [resolventWeight, hIio]
    have e3 : Finset.Iic a = insert a s := by
      rw [← Finset.Iio_insert, hIio]
    have hstep := resolventWeight_step P hP hPP hθ a
    rw [e3] at hstep
    rw [e1, smul_add]
    calc _ ≤ (resolventWeight θ P a - (1 + (θ : ℂ) • ∑ i ∈ insert a s, P i)⁻¹) +
          (1 - (1 + (θ : ℂ) • ∑ i ∈ s, P i)⁻¹) := add_le_add hstep (ih hs)
      _ = 1 - (1 + (θ : ℂ) • ∑ i ∈ insert a s, P i)⁻¹ := by
        rw [← e2]
        abel

/-- **Telescoping up to `t`**: `(θ/(1+θ)) ∑_{s<t} K_s P_s K_s ⪯ 1 - K_t`. -/
theorem resolvent_telescope_Iio [LinearOrder τ] [LocallyFiniteOrderBot τ]
    (P : τ → Matrix ι ι ℂ) (hP : ∀ i, (P i).IsHermitian) (hPP : ∀ i, P i * P i = P i)
    {θ : ℝ} (hθ : 0 < θ) (t : τ) :
    ((θ / (1 + θ) : ℝ) : ℂ) •
        ∑ s ∈ Finset.Iio t, resolventWeight θ P s * P s * resolventWeight θ P s ≤
      1 - resolventWeight θ P t :=
  resolvent_telescope P hP hPP hθ (by
    intro a b hba ha
    simp only [Finset.mem_coe, Finset.mem_Iio] at ha ⊢
    exact lt_of_le_of_lt hba ha)

/-- **C30, [L13]** (LApp `resolvent_sum_le`): for orthogonal projections `P_i`, `θ > 0` and any
finite set `s` of indices, `∑_{t∈s} K_t P_t K_t ⪯ ((1+θ)/θ)·1`, where
`K_t = (1 + θ ∑_{i<t} P_i)⁻¹`. (With `θ = λ/b` this is `⪯ (2b/λ)·1` for `λ ≤ 1 ≤ b`.) -/
theorem resolvent_sum_le [LinearOrder τ] [LocallyFiniteOrderBot τ] (P : τ → Matrix ι ι ℂ)
    (hP : ∀ i, (P i).IsHermitian) (hPP : ∀ i, P i * P i = P i) {θ : ℝ} (hθ : 0 < θ)
    (s : Finset τ) :
    ∑ t ∈ s, resolventWeight θ P t * P t * resolventWeight θ P t ≤
      (((1 + θ) / θ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  have hP0 : ∀ i, (P i).PosSemidef := fun i => TC.posSemidef_of_isProj (hP i) (hPP i)
  have hθ1 : (0 : ℝ) < 1 + θ := by linarith
  have hnn : ∀ t, 0 ≤ resolventWeight θ P t * P t * resolventWeight θ P t := by
    intro t
    have h := (hP0 t).conjTranspose_mul_mul_same (resolventWeight θ P t)
    rw [(resolventWeight_posDef hP0 hθ.le t).isHermitian.eq] at h
    exact h.nonneg
  -- enlarge `s` to the lower set `⋃_{t∈s} Iic t`
  obtain ⟨u, hsu, hu⟩ : ∃ u : Finset τ, s ⊆ u ∧ IsLowerSet (u : Set τ) := by
    refine ⟨s.biUnion fun t => Finset.Iic t, fun t ht =>
      Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_Iic.2 le_rfl⟩, ?_⟩
    intro x y hyx hx
    obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2
      ⟨t, ht, Finset.mem_Iic.2 (hyx.trans (Finset.mem_Iic.1 hxt))⟩)
  have h1 : ∑ t ∈ s, resolventWeight θ P t * P t * resolventWeight θ P t ≤
      ∑ t ∈ u, resolventWeight θ P t * P t * resolventWeight θ P t :=
    Finset.sum_le_sum_of_subset_of_nonneg hsu fun t _ _ => hnn t
  have h3 : 1 - (1 + (θ : ℂ) • ∑ i ∈ u, P i)⁻¹ ≤ 1 :=
    sub_le_self 1 (posDef_one_add_smul (Matrix.posSemidef_sum u fun i _ => hP0 i)
      hθ.le).inv.posSemidef.nonneg
  have h4 := Matrix.le_iff.1 ((resolvent_telescope P hP hPP hθ hu).trans h3)
  refine h1.trans (Matrix.le_iff.2 ?_)
  have hc0 : θ / (1 + θ) ≠ 0 := (div_pos hθ hθ1).ne'
  have e : (((1 + θ) / θ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
        ∑ t ∈ u, resolventWeight θ P t * P t * resolventWeight θ P t =
      (((1 + θ) / θ : ℝ) : ℂ) • (1 - ((θ / (1 + θ) : ℝ) : ℂ) •
        ∑ t ∈ u, resolventWeight θ P t * P t * resolventWeight θ P t) := by
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul, ← inv_div θ (1 + θ), inv_mul_cancel₀ hc0,
      Complex.ofReal_one, one_smul]
  rw [e]
  exact h4.smul (Complex.zero_le_real.mpr (div_pos hθ1 hθ).le)

end Weights

/-- **C30** (LC `resolvent_sum`): for orthogonal projections `P_0, …, P_{T-1}` and `θ > 0`,
`∑_t K_t P_t K_t ⪯ ((1+θ)/θ)·1` with `K_t = (1 + θ ∑_{i<t} P_i)⁻¹`. -/
theorem resolvent_sum {T : ℕ} (P : Fin T → Matrix ι ι ℂ) (hP : ∀ t, (P t).IsHermitian)
    (hPP : ∀ t, P t * P t = P t) (θ : ℝ) (hθ : 0 < θ) :
    ∑ t, resolventWeight θ P t * P t * resolventWeight θ P t ≤
      (((1 + θ) / θ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) :=
  resolvent_sum_le P hP hPP hθ Finset.univ

end Loewner

end

end Indefinite.LC
