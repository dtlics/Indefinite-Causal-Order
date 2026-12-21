import Indefinite.LAppFixedWeightsA

/-!
# Fixed-error ordered mass and weight upper bounds (`LAppFixedWeights`)

Third module of the fixed-error track (Tier C outline Part 5.9, row `LAppFixedWeights`;
lower-bound appendix outline §1.C, §2.C, §5.6, claims `[X2b]` and `[X3]`, TD-35).  The first,
self-contained part `LAppFixedWeightsA` (constants `fixedMassC`, `fixedMaxC`; `FixedMiddleReady`
and `lam = 0` bridges; the fresh-half Bell bra `braIO` and its `PortBound` sum bound; and the
two-fresh-halves norm bounds `sum_normSq_dropped_ref_le` and `fixed_total_normSq_le`) is imported
and re-exported; consumers (`LAppFixedBound`) import this file only.

**Paper.**
* Appendix C (`sections/locations.tex`), subsection `app:sequences` (lines 274–285,
  `eq:orderedmass`, second setting): `[L12]` cannot be used here because its small-error
  hypothesis fails at fixed error (TD-35).  Instead, combine the bare overlap
  `≥ Δ ρ³ / (2 h₀²)` from `[X2]` with the two total squared-norm bounds `≤ 4` (reference test
  dropped, two bounds on fresh halves) and the shared Cauchy--Schwarz order-selection step
  `LAppOrderedMass.ordered_mass_of_overlap` to obtain a backward mass
  `≥ fixedMassC fp = Δ² ρ⁶ / (64 h₀⁴)`.
* Appendix C (`sections/locations.tex`), subsection `app:fixed` (lines 286–307, `[X3]`): with
  `L_t = Π^P_t Φ_{R I_t}` and `K_t = (1 + ∑_{i < t} L_i)⁻¹` (`θ = 1` in `LAppWeightsDef`),
  `∑_t K_t L_t K_t ⪯ 2 I` and `L_t (1 - K_t)² L_t ⪯ (q / N) L_t`.  Splitting `1 = K_t + (1 - K_t)`
  to the left of `D_R` yields `≤ 2 q / N` for the `K_t` part (drop `Q_s` and path/control
  restrictions, average the fresh half `O_t`, sum `≤ q` earlier `s` and `∑ B_t ⪯ 2 I`) and
  `≤ 4 q / N` for the `1 - K_t` part (`‖(1 - K_t) L_t (1 - K_t)‖ = ‖L_t (1 - K_t)² L_t‖ ≤ q / N`,
  then `sum_normSq_dropped_ref_le`), hence `≤ 12 q / N` in total.

**Plan.**  Tier C outline Part 3.2, Part 5.9 (row `LAppFixedWeights`: imports
`LAppFixedMiddle`, `LAppWeightsDef`, `LAppLeg`; consumer `LAppFixedBound`), TD-35;
lower-bound appendix outline §1.C `[X2b]`, `[X3]`, §2.C `[X2b]`, `[X3]`, §5.6.

## Consumer interface (`LAppFixedBound`, `[X4]`)

* `fixedMassC fp` (`= Δ² ρ⁶ / (64 h₀⁴) > 0`), `fixedMaxC fp` (`= fixedMassC fp / 12 > 0`).
* `fixed_ordered_mass_of_ready` (and `fixed_ordered_mass_of_error`, `fixed_ordered_mass`):
  from `PortBound`, `PortBoundTwoSided`, `FixedMiddleReady fp (fixedBeta fp) k`,
  `P.CountLE q q`, `q ≤ fixedMiddleC fp * 4^k`, and error `≤ 1/2 - fp.μ`, produces
  `π : Bool` and `D_op, E_op : FixedHidden fp k → CMatrix (TC.Dat k)` (from
  `{(D_Y, 1), (D_X, D_Z)}`, hence pointwise L2-operator contractions by `TC.norm_defect_le` and
  `TC.norm_one_le`) with backward mass `≥ fixedMassC fp`.
* `fixed_ordered_mass_le_of_ready` (and `fixed_ordered_mass_le`): for any `π` and pointwise
  L2-operator contractions `D_op, E_op`, the same backward mass is `≤ 12 * q / 4^k`.

## Proof routes

* `fixed_ordered_mass_of_ready`: invoke `fixed_bare_overlap_ge_of_ready` and
  `fixed_score_ge_of_error` to get `a := fp.Δ * fp.ρ ^ 3 / (2 * fp.h0 ^ 2) ≤ fixedOverlap fp P S`;
  invoke `LAppOrderedMass.ordered_mass_of_overlap` on `S₁ = slotsA P`, `S₂ = slotsB P`,
  `ord s t' := s < t'`, `μ = fixedMeasure fp k`, `C₁ = C₂ = 4` (using `fixed_total_normSq_le_of_ready`,
  `TC.norm_defect_le`, `TC.norm_one_le`, `Finset.sum_comm` for `X`, and `Γ_mul_op1_slotOut_one` for
  `Y`; integrability from continuity on compact `FixedHidden fp k` via `TC.continuous_defect`,
  `continuous_fixedPsi`, `LC.integrable_compact_of_continuous`).  In the first disjunct use
  `ne_of_mem_slotSet_ne` to turn `¬ s < t'` into `t' < s` and swap sums with `Finset.sum_comm`;
  finish with `fixedMassC_eq_overlap_sq_div_16`.
* `fixed_one_sub_Kt_mul_Lt_le`: set `A := Lt * (1 - Kt)`.  Since `Lt` and `1 - Kt` are Hermitian
  and `Lt * Lt = Lt`, `Aᴴ * A = (1 - Kt) * Lt * (1 - Kt)` and `A * Aᴴ = Lt * (1 - Kt)² * Lt`.
  By `fixed_Lt_mul_one_sub_Kt_sq_mul_Lt_le` and `Lt ≤ 1`, `0 ≤ A * Aᴴ ≤ (q / 4^k) • 1`, so
  `‖A * Aᴴ‖ ≤ q / 4^k`.  By the L2 operator-norm identity `‖Aᴴ * A‖ = ‖A * Aᴴ‖` (from
  `‖Aᴴ * A‖ ≤ ‖Aᴴ‖ ‖A‖ = ‖A‖²` and `‖A‖² ≤ ‖Aᴴ * A‖`), `‖Aᴴ * A‖ ≤ q / 4^k`, hence
  `Aᴴ * A ≤ (q / 4^k) • 1` (`LAppLegAux.isHermitian_le_norm_smul_one`).
* `fixed_first_part_le`: for `s ∈ slotSet P (!π)`, `t' ∈ slotSet P π`, `s < t'`, expand the
  squared norm via `normSq_Γ_mulVec` (`s ≠ t'`).  Commute `Kt t'` and `op1 .ref D₀` past `Qs s`
  and `Pst s t'`, rewrite `D_Rᴴ * Kt t' * Lt t' * Kt t' * D_R = Bt t'` and
  `E_{O_{t'}}ᴴ * Pst s t' * E_{O_{t'}} = Est π 0 E₀ s t'` (`Est_zero`).  Drop the commuting
  projection `Qs s ≤ 1` (`Qs_commute_Bt`, `Qs_commute_Est`, `Bt_commute_Est`), lift to
  `fixedFinal fp P S π t` via `Bt_eq_one_kron` and `Est_eq_one_kron` (dropping nonnegative fibers
  outside path `0` / control `orderCtrl π`), apply `LAppTestsLow.fresh_expect_eq_avAt` at slot `t'`
  (using `BtEnv_suppLE`, `EstEnv_suppLE`, `tagPProjEnv_mul_BtEnv`, `tagPProjEnv_mul_EstEnv`,
  `tagPProjEnv_mul_op1_slotOut_one`), pull `BtEnv t'` out of `avAt (Oreg t')` (`avAt_mul_left`),
  bound `avAt (Oreg t') (EstEnv s t') ≤ (4^k)⁻¹ • 1` (`avOut_EstEnv_le` at `lam = 0`, commuting
  with `BtEnv t'` via `BtEnv_commute_avOut_EstEnv`), sum over `≤ q` earlier `s` (`hP`), apply
  `fixed_sum_BtEnv_le` (`≤ 2 • 1`), and finish with `fixedFinal_norm`.
* `fixed_second_part_le`: expand via `normSq_Γ_mulVec`, commute `1 - Kt t'` and `op1 .ref D₀` past
  `Qs s * Pst s t'`, apply `fixed_one_sub_Kt_mul_Lt_le` (since `Qs s * Pst s t'` is a commuting
  Hermitian idempotent), use `(op1 .ref D₀)ᴴ * op1 .ref D₀ ≤ 1` (`‖D₀‖ ≤ 1`), drop the `if s < t'`
  filter, and apply `sum_normSq_dropped_ref_le`.
* `fixed_ordered_mass_pt_le`: write `w = Kt t' *ᵥ u + (1 - Kt t') *ᵥ u`, apply `‖a + b‖² ≤ 2 ‖a‖²
  + 2 ‖b‖²` entrywise, and combine `fixed_first_part_le` and `fixed_second_part_le`
  (`2 * (2 q / N) + 2 * (4 q / N) = 12 q / N`).
* `fixed_ordered_mass_le`: if the integrand is not `Integrable`, its Bochner integral is `0 ≤
  12 q / 4^k`; otherwise apply `MeasureTheory.integral_mono` to `fixed_ordered_mass_pt_le` over
  the probability measure `fixedMeasure fp k`.

Private helpers go in the namespace `Indefinite.LApp.LAppFixedWeightsAux`.
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory QIT

namespace Indefinite.LApp
noncomputable section

namespace LAppFixedWeightsAux

private theorem re_quad_nonneg' {α : Type*} [Fintype α] {A : CMatrix α} (hA : A.PosSemidef)
    (v : α → ℂ) : 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re :=
  (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v)).1

private theorem re_quad_mono' {α : Type*} [Fintype α] [DecidableEq α] {A B : CMatrix α}
    (h : A ≤ B) (v : α → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).re ≤ (star v ⬝ᵥ (B *ᵥ v)).re := by
  have hnn := re_quad_nonneg' (Matrix.le_iff.mp h) v
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hnn
  linarith

private theorem re_quad_conj' {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix β α ℂ) (M : CMatrix β) (v : α → ℂ) :
    star v ⬝ᵥ ((Aᴴ * M * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (M *ᵥ (A *ᵥ v)) :=
  calc star v ⬝ᵥ ((Aᴴ * M * A) *ᵥ v)
      = (star v ᵥ* (Aᴴ * M * A)) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
    _ = (((star v ᵥ* Aᴴ) ᵥ* M) ᵥ* A) ⬝ᵥ v := by
        rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc]
    _ = ((star v ᵥ* Aᴴ) ᵥ* M) ⬝ᵥ (A *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = (star v ᵥ* Aᴴ) ⬝ᵥ (M *ᵥ (A *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = star (A *ᵥ v) ⬝ᵥ (M *ᵥ (A *ᵥ v)) := by rw [Matrix.star_mulVec]

private theorem norm_add_sq_le' (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private theorem re_dotProduct_star_self' {α : Type*} [Fintype α] (v : α → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i : α, ‖v i‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add, Complex.sq_norm, Complex.normSq_apply]

private theorem norm_le_of_posSemidef_le_smul_one {α : Type*} [Fintype α] [DecidableEq α]
    {M : CMatrix α} (hMp : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hMle : M ≤ (c : ℂ) • (1 : CMatrix α)) : ‖M‖ ≤ c := by
  have hMh : M.IsHermitian := hMp.isHermitian
  have hnorm : ‖M‖ = ‖(RCLike.ofReal ∘ hMh.eigenvalues : α → ℂ)‖ := by
    have hsp := hMh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hsp
    set hU := hMh.eigenvectorUnitary
    have hM' : M = (hU : CMatrix α) * Matrix.diagonal (RCLike.ofReal ∘ hMh.eigenvalues) *
        ((star hU : unitary (CMatrix α)) : CMatrix α) := hsp
    have h1 : ‖M‖ = ‖(hU : CMatrix α) * Matrix.diagonal (RCLike.ofReal ∘ hMh.eigenvalues) *
        ((star hU : unitary (CMatrix α)) : CMatrix α)‖ := congrArg norm hM'
    have h2 : ‖(hU : CMatrix α) * Matrix.diagonal (RCLike.ofReal ∘ hMh.eigenvalues) *
        ((star hU : unitary (CMatrix α)) : CMatrix α)‖ =
        ‖(hU : CMatrix α) * Matrix.diagonal (RCLike.ofReal ∘ hMh.eigenvalues)‖ :=
      CStarRing.norm_mul_coe_unitary _ (star hU)
    have h3 : ‖(hU : CMatrix α) * Matrix.diagonal (RCLike.ofReal ∘ hMh.eigenvalues)‖ =
        ‖Matrix.diagonal (RCLike.ofReal ∘ hMh.eigenvalues)‖ :=
      CStarRing.norm_coe_unitary_mul hU _
    have h4 : ‖Matrix.diagonal (RCLike.ofReal ∘ hMh.eigenvalues)‖ =
        ‖(RCLike.ofReal ∘ hMh.eigenvalues : α → ℂ)‖ := Matrix.l2_opNorm_diagonal _
    exact ((h1.trans h2).trans h3).trans h4
  rw [hnorm, pi_norm_le_iff_of_nonneg hc]
  intro i
  simp only [Function.comp_apply, RCLike.norm_ofReal, abs_of_nonneg (hMp.eigenvalues_nonneg i)]
  set U : CMatrix α := (hMh.eigenvectorUnitary : CMatrix α)
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hMh.eigenvectorUnitary.2
  have hconj := (Matrix.le_iff.mp hMle).conjTranspose_mul_mul_same U
  have hsp := hMh.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hsp
  change M = U * Matrix.diagonal (RCLike.ofReal ∘ hMh.eigenvalues) * Uᴴ at hsp
  have heq : Uᴴ * ((c : ℂ) • (1 : CMatrix α) - M) * U =
      Matrix.diagonal fun j => ((c - hMh.eigenvalues j : ℝ) : ℂ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    have hUM : Uᴴ * M * U = Matrix.diagonal (RCLike.ofReal ∘ hMh.eigenvalues) := by
      have h1 : Uᴴ * M * U = Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ hMh.eigenvalues) * Uᴴ) * U :=
        congrArg (fun X => Uᴴ * X * U) hsp
      calc Uᴴ * M * U
          = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ hMh.eigenvalues) * (Uᴴ * U) := by
            rw [h1]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (RCLike.ofReal ∘ hMh.eigenvalues) := by
            rw [hUU, Matrix.one_mul, Matrix.mul_one]
    rw [hUM]
    ext r s
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul, Function.comp_apply]
    split_ifs <;> simp
  rw [heq] at hconj
  have hi := (Complex.nonneg_iff.mp (hconj.diag_nonneg (i := i))).1
  simp only [Matrix.diagonal_apply_eq, Complex.ofReal_re] at hi
  exact sub_nonneg.mp hi

private theorem norm_conjTranspose_mul_self_eq_self_mul {α : Type*} [Fintype α] [DecidableEq α]
    (A : CMatrix α) : ‖Aᴴ * A‖ = ‖A * Aᴴ‖ := by
  have h1 : ‖Aᴴ * A‖ = ‖A‖ * ‖A‖ := by
    simpa [Matrix.star_eq_conjTranspose] using CStarRing.norm_star_mul_self (x := A)
  have h2 : ‖A * Aᴴ‖ = ‖A‖ * ‖A‖ := by
    simpa [Matrix.star_eq_conjTranspose] using CStarRing.norm_self_mul_star (x := A)
  exact h1.trans h2.symm

private theorem gamma_middle_eq {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {s t' : Fin P.L} (_hst : s ≠ t') :
    tagCProj P k κ s * tagPProj P k κ t' *
      (psiRegs P k κ).bellAt .out (Oreg s) *
      (psiRegs P k κ).bellAt (Ireg s) (Oreg t') *
      (psiRegs P k κ).bellAt .ref (Ireg t') =
      Qs P k κ s * Pst P k κ s t' * Lt P k κ t' := by
  set ℛ := psiRegs P k κ
  set C := tagCProj P k κ s
  set Pt := tagPProj P k κ t'
  set Bo := ℛ.bellAt .out (Oreg s)
  set Bi := ℛ.bellAt (Ireg s) (Oreg t')
  set Br := ℛ.bellAt .ref (Ireg t')
  have hP_Bo : Pt * Bo = Bo * Pt :=
    (tagPProj_commute_op2 P t' (a := .out) (b := Oreg s) (by intro h; cases h) _).eq
  have hP_Bi : Pt * Bi = Bi * Pt :=
    (tagPProj_commute_op2 P t' (a := Ireg s) (b := Oreg t') (Ireg_ne_Oreg s t') _).eq
  have hC_Bo : C * Bo = Bo * C :=
    (tagCProj_commute_op2 P s (a := .out) (b := Oreg s) (by intro h; cases h) _).eq
  have hCC : C * C = C := tagCProj_mul_self P s
  have hPP : Pt * Pt = Pt := tagPProj_mul_self P t'
  change C * Pt * Bo * Bi * Br = (C * Bo) * (C * Pt * Bi) * (Pt * Br)
  symm
  calc (C * Bo) * (C * Pt * Bi) * (Pt * Br)
      = C * ((Bo * C) * (Pt * ((Bi * Pt) * Br))) := by simp only [Matrix.mul_assoc]
    _ = C * ((C * Bo) * (Pt * ((Pt * Bi) * Br))) := by rw [← hC_Bo, ← hP_Bi]
    _ = (C * C) * (Bo * ((Pt * Pt) * (Bi * Br))) := by simp only [Matrix.mul_assoc]
    _ = C * ((Bo * Pt) * (Bi * Br)) := by rw [hCC, hPP]; simp only [Matrix.mul_assoc]
    _ = C * ((Pt * Bo) * (Bi * Br)) := by rw [← hP_Bo]
    _ = C * Pt * Bo * Bi * Br := by simp only [Matrix.mul_assoc]

private theorem Qs_commute_Kt {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (θ : ℝ) (s t' : Fin P.L) :
    Commute (Qs P k κ s) (Kt P k κ π θ t') :=
  commute_nonsing_inv ((Commute.one_right _).add_right
    ((Commute.sum_right _ _ _ fun j _ =>
      ((tagPProj_commute_tagCProj P j s).symm.mul_left
        (tagPProj_commute_op2 P j (a := .out) (b := Oreg s) (by intro h; cases h) _).symm).mul_right
      ((tagCProj_commute_op2 P s (a := .ref) (b := Ireg j) (by intro h; cases h) _).mul_left
        ((psiRegs P k κ).op2_commute_of_disjoint (a := .out) (b := Oreg s) (c := .ref) (e := Ireg j)
          (by intro h; cases h) (by intro h; cases h)
          (by intro h; cases h) (by intro h; cases h)
          (by intro h; cases h) (Ireg_ne_Oreg j s).symm _ _))).smul_right _))

private theorem Pst_commute_Kt {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (θ : ℝ) {s t' : Fin P.L} (hs : s ∈ slotSet P (!π)) :
    Commute (Pst P k κ s t') (Kt P k κ π θ t') := by
  refine commute_nonsing_inv ((Commute.one_right _).add_right
    ((Commute.sum_right _ _ _ fun j hj => ?_).smul_right _))
  have hjt : j ≠ t' := ne_of_lt (Finset.mem_filter.mp hj).2
  have hjs : j ≠ s := fun h => ne_of_mem_slotSet_ne (Bool.not_ne_self π).symm (Finset.mem_filter.mp hj).1 hs h
  have hcC : Commute (tagCProj P k κ s) (Lt P k κ j) :=
    (tagPProj_commute_tagCProj P j s).symm.mul_right
      (tagCProj_commute_op2 P s (a := .ref) (b := Ireg j) (by intro h; cases h) _)
  have hcP : Commute (tagPProj P k κ t') (Lt P k κ j) :=
    ((psiTagProjData P k κ).tagP_commute_tagP t' j).mul_right
      (tagPProj_commute_op2 P t' (a := .ref) (b := Ireg j) (by intro h; cases h) _)
  have hcB : Commute ((psiRegs P k κ).bellAt (Ireg s) (Oreg t')) (Lt P k κ j) :=
    (tagPProj_commute_op2 P j (a := Ireg s) (b := Oreg t') (Ireg_ne_Oreg s t') _).symm.mul_right
      ((psiRegs P k κ).op2_commute_of_disjoint (a := Ireg s) (b := Oreg t') (c := .ref) (e := Ireg j)
        (Ireg_ne_Oreg s t') (by intro h; cases h)
        (by intro h; cases h) (fun h => hjs (TC.Addr.slotIn.inj h).symm)
        (by intro h; cases h) (Ireg_ne_Oreg j t').symm _ _)
  exact (hcC.mul_left hcP).mul_left hcB

private theorem Qs_Pst_commute_op1_ref {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (s t' : Fin P.L) (A : CMatrix (TC.Dat k)) :
    Commute (Qs P k κ s * Pst P k κ s t') ((psiRegs P k κ).op1 .ref A) := by
  have hcC : Commute (tagCProj P k κ s) ((psiRegs P k κ).op1 .ref A) :=
    tagCProj_commute_op1 (k := k) (κ := κ) P s .ref A
  have hcP : Commute (tagPProj P k κ t') ((psiRegs P k κ).op1 .ref A) :=
    tagPProj_commute_op1 (k := k) (κ := κ) P t' .ref A
  have hcBo : Commute ((psiRegs P k κ).bellAt .out (Oreg s)) ((psiRegs P k κ).op1 .ref A) :=
    ((psiRegs P k κ).op1_op2_commute (a := .out) (b := Oreg s) (c := .ref)
      (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) A (LC.bellProj (TC.Dat k))).symm
  have hcBi : Commute ((psiRegs P k κ).bellAt (Ireg s) (Oreg t')) ((psiRegs P k κ).op1 .ref A) :=
    ((psiRegs P k κ).op1_op2_commute (a := Ireg s) (b := Oreg t') (c := .ref)
      (Ireg_ne_Oreg s t') (by intro h; cases h)
      (by intro h; cases h) A (LC.bellProj (TC.Dat k))).symm
  exact (hcC.mul_left hcBo).mul_left ((hcC.mul_left hcP).mul_left hcBi)

private theorem Qs_commute_op1_slotOut {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {s t' : Fin P.L} (hst : s ≠ t') (A : CMatrix (TC.Dat k)) :
    Commute (Qs P k κ s) ((psiRegs P k κ).op1 (Oreg t') A) :=
  (tagCProj_commute_op1 P s (Oreg t') A).mul_left
    ((psiRegs P k κ).op1_op2_commute (a := .out) (b := Oreg s) (c := Oreg t')
      (by intro h; cases h) (by intro h; cases h)
      (fun h => hst (Oreg_injective h).symm) A (LC.bellProj (TC.Dat k))).symm

private theorem Qs_mul_Pst_isHermitian_idem' {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {s t : Fin P.L} (hst : s ≠ t) :
    (Qs P k κ s * Pst P k κ s t).IsHermitian ∧
      (Qs P k κ s * Pst P k κ s t) * (Qs P k κ s * Pst P k κ s t) = Qs P k κ s * Pst P k κ s t := by
  have hOsOt : Oreg s ≠ Oreg t := fun h => hst (Oreg_injective h)
  have h1 : Commute (Qs P k κ s) (tagCProj P k κ s) :=
    ((psiTagProjData P k κ).tagC_commute_tagC s s).mul_left
      (tagCProj_commute_op2 P (k := k) (κ := κ) s (a := .out) (b := Oreg s)
        (by intro h; cases h) _).symm
  have h2 : Commute (Qs P k κ s) (tagPProj P k κ t) :=
    (tagPProj_commute_tagCProj P (k := k) (κ := κ) t s).symm.mul_left
      (tagPProj_commute_op2 P (k := k) (κ := κ) t (a := .out) (b := Oreg s)
        (by intro h; cases h) _).symm
  have h3 : Commute (Qs P k κ s) ((psiRegs P k κ).bellAt (Ireg s) (Oreg t)) :=
    (tagCProj_commute_op2 P (k := k) (κ := κ) s (a := Ireg s) (b := Oreg t)
      (Ireg_ne_Oreg s t) _).mul_left
      ((psiRegs P k κ).op2_commute_of_disjoint (a := .out) (b := Oreg s) (c := Ireg s) (e := Oreg t)
        (by intro h; cases h) (Ireg_ne_Oreg s t)
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) hOsOt _ _)
  have hc : Commute (Qs P k κ s) (Pst P k κ s t) := (h1.mul_right h2).mul_right h3
  have hc1 := commute_bellAt_of_commute_op1 (psiRegs P k κ) (tagCProj_commute_op1 (k := k) (κ := κ) P s)
    (Ireg_ne_Oreg s t)
  have hc2 := commute_bellAt_of_commute_op1 (psiRegs P k κ) (tagPProj_commute_op1 (k := k) (κ := κ) P t)
    (Ireg_ne_Oreg s t)
  have hc3 := tagPProj_commute_tagCProj P (k := k) (κ := κ) t s
  have hPh : (Pst P k κ s t).IsHermitian := by
    rw [Pst, weightPAt, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      ((psiRegs P k κ).bellAt_isHermitian (Ireg_ne_Oreg s t)).eq,
      (tagPProj_isHermitian P t).eq, (tagCProj_isHermitian P s).eq,
      hc3.eq, Matrix.mul_assoc, (hc1.mul_left hc2).symm.eq, Matrix.mul_assoc]
  have hPp : Pst P k κ s t * Pst P k κ s t = Pst P k κ s t := by
    have hCP_idem : (tagCProj P k κ s * tagPProj P k κ t) * (tagCProj P k κ s * tagPProj P k κ t) =
        tagCProj P k κ s * tagPProj P k κ t := by
      calc (tagCProj P k κ s * tagPProj P k κ t) * (tagCProj P k κ s * tagPProj P k κ t)
          = tagCProj P k κ s * (tagPProj P k κ t * tagCProj P k κ s) * tagPProj P k κ t := by
            simp only [Matrix.mul_assoc]
        _ = (tagCProj P k κ s * tagCProj P k κ s) * (tagPProj P k κ t * tagPProj P k κ t) := by
            rw [hc3.eq]; simp only [Matrix.mul_assoc]
        _ = tagCProj P k κ s * tagPProj P k κ t := by rw [tagCProj_mul_self, tagPProj_mul_self]
    have hcCP := hc1.mul_left hc2
    calc Pst P k κ s t * Pst P k κ s t
        = (tagCProj P k κ s * tagPProj P k κ t) *
            ((psiRegs P k κ).bellAt (Ireg s) (Oreg t) * (tagCProj P k κ s * tagPProj P k κ t)) *
            (psiRegs P k κ).bellAt (Ireg s) (Oreg t) := by
          simp only [Pst, weightPAt, Matrix.mul_assoc]
      _ = ((tagCProj P k κ s * tagPProj P k κ t) * (tagCProj P k κ s * tagPProj P k κ t)) *
            ((psiRegs P k κ).bellAt (Ireg s) (Oreg t) * (psiRegs P k κ).bellAt (Ireg s) (Oreg t)) := by
          rw [hcCP.symm.eq]; simp only [Matrix.mul_assoc]
      _ = Pst P k κ s t := by
          rw [hCP_idem, (psiRegs P k κ).bellAt_mul_self (Ireg_ne_Oreg s t)]; rfl
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hPh.eq, (Qs_isHermitian P s).eq, hc.symm.eq]
  · calc Qs P k κ s * Pst P k κ s t * (Qs P k κ s * Pst P k κ s t)
        = Qs P k κ s * (Pst P k κ s t * Qs P k κ s) * Pst P k κ s t := by
          simp only [Matrix.mul_assoc]
      _ = (Qs P k κ s * Qs P k κ s) * (Pst P k κ s t * Pst P k κ s t) := by
          rw [hc.symm.eq]; simp only [Matrix.mul_assoc]
      _ = Qs P k κ s * Pst P k κ s t := by rw [Qs_mul_self, hPp]

private theorem Lt_commute_op1_slotOut {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (t' t : Fin P.L) (A : CMatrix (TC.Dat k)) :
    Commute (Lt P k κ t') ((psiRegs P k κ).op1 (Oreg t) A) :=
  (tagPProj_commute_op1 P t' (Oreg t) A).mul_left
    ((psiRegs P k κ).op1_op2_commute (a := .ref) (b := Ireg t') (c := Oreg t)
      (by intro h; cases h) (by intro h; cases h)
      (Ireg_ne_Oreg t' t).symm A (LC.bellProj (TC.Dat k))).symm

private theorem Kt_commute_op1_slotOut {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (θ : ℝ) (t' t : Fin P.L) (A : CMatrix (TC.Dat k)) :
    Commute (Kt P k κ π θ t') ((psiRegs P k κ).op1 (Oreg t) A) := by
  have hL : ∀ j : Fin P.L, Commute (Lt P k κ j) ((psiRegs P k κ).op1 (Oreg t) A) :=
    fun j => Lt_commute_op1_slotOut (k := k) (κ := κ) P j t A
  have hsum : Commute (∑ j ∈ (slotSet P π).filter (· < t'), Lt P k κ j)
      ((psiRegs P k κ).op1 (Oreg t) A) :=
    Commute.sum_left _ _ _ fun j _ => hL j
  have hinner : Commute (1 + (θ : ℂ) • ∑ j ∈ (slotSet P π).filter (· < t'), Lt P k κ j)
      ((psiRegs P k κ).op1 (Oreg t) A) :=
    (Commute.one_left _).add_left (hsum.smul_left (θ : ℂ))
  exact (commute_nonsing_inv hinner.symm).symm

private theorem BtEnv_commute_op1_slotOut {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (θ : ℝ) (D₀ : CMatrix (TC.Dat k)) (t' t : Fin P.L) (A : CMatrix (TC.Dat k)) :
    Commute (BtEnv P k κ π θ D₀ t') ((refEnvRegs P.L k κ).op1 (Oreg t) A) := by
  let hT := refEnvTagProjData P k κ
  have hD : Commute ((refEnvRegs P.L k κ).op1 .ref D₀) ((refEnvRegs P.L k κ).op1 (Oreg t) A) :=
    (refEnvRegs P.L k κ).op1_commute (by intro h; cases h) D₀ A
  have hDh : Commute ((refEnvRegs P.L k κ).op1 .ref D₀)ᴴ ((refEnvRegs P.L k κ).op1 (Oreg t) A) := by
    rw [(refEnvRegs P.L k κ).op1_conjTranspose]
    exact (refEnvRegs P.L k κ).op1_commute (by intro h; cases h) D₀ᴴ A
  have hL : ∀ j, Commute (LtEnv P k κ j) ((refEnvRegs P.L k κ).op1 (Oreg t) A) := fun j => by
    have hcP : Commute (hT.tagP j) ((refEnvRegs P.L k κ).op1 (Oreg t) A) :=
      hT.tagP_commute_op1 j (Oreg t) A
    have hcB : Commute ((refEnvRegs P.L k κ).bellAt .ref (Ireg j))
        ((refEnvRegs P.L k κ).op1 (Oreg t) A) :=
      ((refEnvRegs P.L k κ).op1_op2_commute (a := .ref) (b := Ireg j) (c := Oreg t)
        (by intro h; cases h) (by intro h; cases h)
        (Ireg_ne_Oreg j t).symm A (LC.bellProj (TC.Dat k))).symm
    exact hcP.mul_left hcB
  have hsum : Commute (∑ j ∈ (slotSet P π).filter (· < t'), LtEnv P k κ j)
      ((refEnvRegs P.L k κ).op1 (Oreg t) A) :=
    Commute.sum_left _ _ _ fun j _ => hL j
  have hinner : Commute (1 + (θ : ℂ) • ∑ j ∈ (slotSet P π).filter (· < t'), LtEnv P k κ j)
      ((refEnvRegs P.L k κ).op1 (Oreg t) A) :=
    (Commute.one_left _).add_left (hsum.smul_left (θ : ℂ))
  have hK : Commute (KtEnv P k κ π θ t') ((refEnvRegs P.L k κ).op1 (Oreg t) A) :=
    (commute_nonsing_inv hinner.symm).symm
  have h1 : Commute ((refEnvRegs P.L k κ).op1 .ref D₀)ᴴ ((refEnvRegs P.L k κ).op1 (Oreg t) A) := hDh
  have h2 := h1.mul_left hK
  have h3 := h2.mul_left (hL t')
  have h4 := h3.mul_left hK
  exact h4.mul_left hD

private theorem conjTranspose_mul_self_le_one_of_norm_le' {α : Type*} [Fintype α] [DecidableEq α]
    {M : CMatrix α} (hM : ‖M‖ ≤ 1) : Mᴴ * M ≤ 1 := by
  rw [Matrix.le_iff]
  refine (Matrix.posSemidef_iff_dotProduct_mulVec).mpr ⟨?_, fun v => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · have hquad : star v ⬝ᵥ ((1 - Mᴴ * M) *ᵥ v) =
        ((∑ i, ‖v i‖ ^ 2 - ∑ i, ‖(M *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      have h1 : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
      have h2 : star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) = ((∑ i, ‖(M *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        change (star v ᵥ* Mᴴ) ⬝ᵥ (M *ᵥ v) = _
        rw [← Matrix.star_mulVec]
        simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
      rw [h1, h2, Complex.ofReal_sub]
    rw [hquad]
    refine Complex.zero_le_real.mpr ?_
    let x : EuclideanSpace ℂ α := WithLp.toLp 2 v
    have hnorm := Matrix.l2_opNorm_mulVec M x
    have hle : ‖Matrix.toEuclideanLin M x‖ ≤ ‖x‖ :=
      hnorm.trans (mul_le_of_le_one_left (norm_nonneg x) hM)
    have hsq : ‖Matrix.toEuclideanLin M x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    simp only [x, EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply] at hsq
    linarith

private theorem op1_ref_conjTranspose_mul_le_one' {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {D₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) :
    ((psiRegs P k κ).op1 .ref D₀)ᴴ * (psiRegs P k κ).op1 .ref D₀ ≤ 1 := by
  have h1 : D₀ᴴ * D₀ ≤ 1 := conjTranspose_mul_self_le_one_of_norm_le' hD
  have hpsd : (1 - D₀ᴴ * D₀).PosSemidef := Matrix.le_iff.mp h1
  set hsh := hpsd.isHermitian
  set U : CMatrix (TC.Dat k) := (hsh.eigenvectorUnitary : CMatrix (TC.Dat k))
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hsh.eigenvectorUnitary.2
  set B : CMatrix (TC.Dat k) :=
    U * Matrix.diagonal (fun i => (Real.sqrt (hsh.eigenvalues i) : ℂ)) * Uᴴ
  have hBh : Bᴴ = B := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc]
    congr 2; ext i j
    simp [Matrix.diagonal_apply]
  have hB : 1 - D₀ᴴ * D₀ = Bᴴ * B := by
    rw [hBh]
    have hsp := hsh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hsp
    change 1 - D₀ᴴ * D₀ = U * Matrix.diagonal (RCLike.ofReal ∘ hsh.eigenvalues) * Uᴴ at hsp
    rw [hsp]
    symm
    calc B * B
        = U * Matrix.diagonal (fun i => (Real.sqrt (hsh.eigenvalues i) : ℂ)) *
            (Uᴴ * U) *
            Matrix.diagonal (fun i => (Real.sqrt (hsh.eigenvalues i) : ℂ)) * Uᴴ := by
          simp only [B, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (Real.sqrt (hsh.eigenvalues i) : ℂ) *
            (Real.sqrt (hsh.eigenvalues i) : ℂ)) * Uᴴ := by
          rw [hUU, Matrix.mul_one, Matrix.mul_assoc U _ (Matrix.diagonal _),
            Matrix.diagonal_mul_diagonal]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hsh.eigenvalues) * Uᴴ := by
          congr 2; ext i j
          simp only [Matrix.diagonal_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
          split_ifs
          · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hpsd.eigenvalues_nonneg i)]
          · rfl
  rw [Matrix.le_iff, (psiRegs P k κ).op1_conjTranspose, ← (psiRegs P k κ).op1_mul]
  have href1 : (psiRegs P k κ).op1 .ref 1 = 1 := by
    ext ω ω'
    rw [TC.Regs.op1, TC.Lens.op_apply, Matrix.one_apply]
    have hℓ := (psiRegs P k κ).lawful .ref
    have hv : ((psiRegs P k κ).lens .ref).get ω = some ω.2.1.2.1 := rfl
    cases hl : ((psiRegs P k κ).lens .ref).link ω ω' with
    | none =>
      simp only [Option.elim_none]
      rw [if_neg]; intro heq; subst heq
      have := (TC.Lens.link_eq_some_iff hℓ).mpr ⟨hv, hℓ.set_get ω _ hv⟩
      rw [hl] at this; cases this
    | some p =>
      obtain ⟨p1, p2⟩ := p
      obtain ⟨hg, hs⟩ := (TC.Lens.link_eq_some_iff hℓ).mp hl
      have hp1 : p1 = ω.2.1.2.1 := Option.some.inj (hg.symm.trans hv)
      subst hp1
      simp only [Option.elim_some, Matrix.one_apply]
      by_cases hp : ω.2.1.2.1 = p2
      · subst hp; rw [if_pos ((hℓ.set_get ω ω.2.1.2.1 hv).symm.trans hs), if_pos rfl]
      · rw [if_neg hp, if_neg]; intro heq; subst heq
        have h' := congrArg ((psiRegs P k κ).lens .ref).get hs
        rw [hℓ.get_set, hv, Option.map_some] at h'
        exact hp (Option.some.inj h').symm
  rw [← href1, ← (psiRegs P k κ).op1_sub, hB, (psiRegs P k κ).op1_mul,
    ← (psiRegs P k κ).op1_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem suppLE_mul {L k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (t : Fin L)
    {A B : CMatrix (LC.Ref k × TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ))}
    (hA : ∀ r₁ r₂ e₁ e₂, A (r₁, e₁) (r₂, e₂) =
      if ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j then
        A (r₁, fun j => if (j : ℕ) < (t : ℕ) + 1 then e₁ j else none)
          (r₂, fun j => if (j : ℕ) < (t : ℕ) + 1 then e₂ j else none)
      else 0)
    (hB : ∀ r₁ r₂ e₁ e₂, B (r₁, e₁) (r₂, e₂) =
      if ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j then
        B (r₁, fun j => if (j : ℕ) < (t : ℕ) + 1 then e₁ j else none)
          (r₂, fun j => if (j : ℕ) < (t : ℕ) + 1 then e₂ j else none)
      else 0) :
    ∀ r₁ r₂ e₁ e₂, (A * B) (r₁, e₁) (r₂, e₂) =
      if ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j then
        (A * B) (r₁, fun j => if (j : ℕ) < (t : ℕ) + 1 then e₁ j else none)
          (r₂, fun j => if (j : ℕ) < (t : ℕ) + 1 then e₂ j else none)
      else 0 := by
  intro r₁ r₂ e₁ e₂
  by_cases h12 : ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j
  · rw [if_pos h12, Matrix.mul_apply, Matrix.mul_apply]
    let mask : TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ) → TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ) :=
      fun e j => if (j : ℕ) < (t : ℕ) + 1 then e j else none
    let paste : TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ) → TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ) :=
      fun e j => if (j : ℕ) < (t : ℕ) + 1 then e j else e₁ j
    have hper : ∀ r : LC.Ref k,
        ∑ e : TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ), A (r₁, e₁) (r, e) * B (r, e) (r₂, e₂) =
        ∑ e : TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ), A (r₁, mask e₁) (r, e) * B (r, e) (r₂, mask e₂) := by
      intro r
      have hL : ∑ e, A (r₁, e₁) (r, e) * B (r, e) (r₂, e₂) =
          ∑ e ∈ Finset.univ.filter (fun e => ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e j = e₁ j),
            A (r₁, mask e₁) (r, mask e) * B (r, mask e) (r₂, mask e₂) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun e => ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e j = e₁ j)]
        have hz : ∑ e ∈ Finset.univ.filter (fun e => ¬ ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e j = e₁ j),
            A (r₁, e₁) (r, e) * B (r, e) (r₂, e₂) = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          have hne : ¬ ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e j := by
            intro hh; exact (Finset.mem_filter.mp he).2 fun j hj => (hh j hj).symm
          rw [hA r₁ r e₁ e, if_neg hne, zero_mul]
        rw [hz, add_zero]
        refine Finset.sum_congr rfl fun e he => ?_
        have he1 : ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e j :=
          fun j hj => ((Finset.mem_filter.mp he).2 j hj).symm
        have he2 : ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e j = e₂ j :=
          fun j hj => (he1 j hj).symm.trans (h12 j hj)
        rw [hA r₁ r e₁ e, if_pos he1, hB r r₂ e e₂, if_pos he2]
      have hR : ∑ e, A (r₁, mask e₁) (r, e) * B (r, e) (r₂, mask e₂) =
          ∑ e ∈ Finset.univ.filter (fun e => ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e j = none),
            A (r₁, mask e₁) (r, mask e) * B (r, mask e) (r₂, mask e₂) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun e => ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e j = none)]
        have hz : ∑ e ∈ Finset.univ.filter (fun e => ¬ ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e j = none),
            A (r₁, mask e₁) (r, e) * B (r, e) (r₂, mask e₂) = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          have hne : ¬ ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → mask e₁ j = e j := by
            intro hh; exact (Finset.mem_filter.mp he).2 fun j hj => by
              have h := hh j hj
              dsimp only [mask] at h
              rw [if_neg (not_lt.mpr hj)] at h
              exact h.symm
          rw [hA r₁ r (mask e₁) e, if_neg hne, zero_mul]
        rw [hz, add_zero]
        refine Finset.sum_congr rfl fun e he => ?_
        have hmask_e : mask e = e := funext fun j => by
          dsimp only [mask]
          by_cases hj : (j : ℕ) < (t : ℕ) + 1
          · rw [if_pos hj]
          · rw [if_neg hj]; exact ((Finset.mem_filter.mp he).2 j (not_lt.mp hj)).symm
        rw [hmask_e]
      rw [hL, hR]
      refine Finset.sum_bij (fun e _ => mask e) ?_ ?_ ?_ ?_
      · intro e _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
        dsimp only [mask]
        rw [if_neg (not_lt.mpr hj)]
      · intro e₁' h₁' e₂' h₂' heq
        funext j
        by_cases hj : (j : ℕ) < (t : ℕ) + 1
        · have h := congrFun heq j
          dsimp only [mask] at h
          rwa [if_pos hj, if_pos hj] at h
        · have hgt := not_lt.mp hj
          exact ((Finset.mem_filter.mp h₁').2 j hgt).trans ((Finset.mem_filter.mp h₂').2 j hgt).symm
      · intro e he
        refine ⟨paste e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, funext fun j => ?_⟩
        · dsimp only [paste]; rw [if_neg (not_lt.mpr hj)]
        · dsimp only [mask, paste]
          by_cases hj : (j : ℕ) < (t : ℕ) + 1
          · rw [if_pos hj, if_pos hj]
          · rw [if_neg hj]; exact ((Finset.mem_filter.mp he).2 j (not_lt.mp hj)).symm
      · intro e _
        have hmm : mask (mask e) = mask e := funext fun j => by
          dsimp only [mask]
          by_cases hj : (j : ℕ) < (t : ℕ) + 1
          · rw [if_pos hj, if_pos hj]
          · rw [if_neg hj, if_neg hj]
        rw [hmm]
    exact (Fintype.sum_prod_type (fun p : LC.Ref k × TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ) =>
        A (r₁, e₁) p * B p (r₂, e₂))).trans
      ((Finset.sum_congr rfl fun r _ => hper r).trans
        (Fintype.sum_prod_type (fun p : LC.Ref k × TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ) =>
          A (r₁, mask e₁) p * B p (r₂, mask e₂))).symm)
  · rw [if_neg h12, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun ⟨r, e⟩ _ => ?_
    by_cases h1 : ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e j
    · have h2 : ¬ ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e j = e₂ j :=
        fun hh => h12 fun j hj => (h1 j hj).trans (hh j hj)
      rw [hB r r₂ e e₂, if_neg h2, mul_zero]
    · rw [hA r₁ r e₁ e, if_neg h1, zero_mul]

private theorem re_quad_one_kron_restrict_le {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) (π : Bool)
    {M : CMatrix (LC.Ref k × LowEnv P k κ)} (hM : M.PosSemidef)
    (w : LowOmegaOut P k κ → ℂ) :
    (star (restrictPath0Control P S π w) ⬝ᵥ
      (((1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ M) *ᵥ
        restrictPath0Control P S π w)).re ≤
      (star w ⬝ᵥ (((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ M) *ᵥ w)).re := by
  have h1 : ∀ (X : Type) [Fintype X] [DecidableEq X] (u : X × (LC.Ref k × LowEnv P k κ) → ℂ),
      (star u ⬝ᵥ (((1 : CMatrix X) ⊗ₖ M) *ᵥ u)).re =
        ∑ x : X, (star (fun q => u (x, q)) ⬝ᵥ (M *ᵥ fun q => u (x, q))).re := by
    intro X _ _ u
    have hmul : ∀ (x : X) (q : LC.Ref k × LowEnv P k κ),
        (((1 : CMatrix X) ⊗ₖ M) *ᵥ u) (x, q) = (M *ᵥ fun q' => u (x, q')) q := by
      intro x q
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [hx'.symm]
      · intro h0; exact absurd (Finset.mem_univ x) h0
    simp only [dotProduct, Fintype.sum_prod_type, Complex.re_sum, hmul]
    rfl
  rw [h1, h1]
  let emb : (TC.Dat k × Fin 2) × P.Junk → (Fin 2 × Fin D) × P.Junk :=
    fun ⟨⟨d, h⟩, z⟩ => ((LC.orderCtrl π, S.lvl TC.Path.zero h d), z)
  have hemb : Function.Injective emb := by
    rintro ⟨⟨d₁, h₁⟩, z₁⟩ ⟨⟨d₂, h₂⟩, z₂⟩ heq
    have h1 := Prod.mk.inj heq
    have h2 : (TC.Path.zero, h₁, d₁) = (TC.Path.zero, h₂, d₂) :=
      Sum.inl.inj (S.e.symm.injective (congrArg Prod.snd h1.1))
    have h3 := Prod.mk.inj h2
    have h4 := Prod.mk.inj h3.2
    rw [h4.1, h4.2, h1.2]
  calc ∑ x : (TC.Dat k × Fin 2) × P.Junk,
          (star (fun q => restrictPath0Control P S π w (x, q)) ⬝ᵥ
            (M *ᵥ fun q => restrictPath0Control P S π w (x, q))).re
      = ∑ y ∈ Finset.univ.image emb,
          (star (fun q => w (y, q)) ⬝ᵥ (M *ᵥ fun q => w (y, q))).re :=
        (Finset.sum_image (f := fun y => (star (fun q => w (y, q)) ⬝ᵥ (M *ᵥ fun q => w (y, q))).re)
          fun _ _ _ _ h => hemb h).symm
    _ ≤ ∑ y : (Fin 2 × Fin D) × P.Junk,
          (star (fun q => w (y, q)) ⬝ᵥ (M *ᵥ fun q => w (y, q))).re :=
        Finset.sum_le_univ_sum_of_nonneg fun y => re_quad_nonneg' hM _

private theorem tagPProjEnv_mul_op1_slotOut_one_symm {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (t : Fin P.L) :
    (refEnvRegs P.L k κ).op1 (Oreg t) 1 * tagPProjEnv P k κ t = tagPProjEnv P k κ t := by
  have h1 := congrArg Matrix.conjTranspose (tagPProjEnv_mul_op1_slotOut_one P (k := k) (κ := κ) t)
  simpa [Matrix.conjTranspose_mul, (tagPProjEnv_isHermitian P t).eq,
    (refEnvRegs P.L k κ).op1_conjTranspose] using h1

private theorem re_quad_conj3' {α : Type*} [Fintype α]
    (A B C M : CMatrix α) (v : α → ℂ) :
    star (A *ᵥ (B *ᵥ (C *ᵥ v))) ⬝ᵥ (M *ᵥ (A *ᵥ (B *ᵥ (C *ᵥ v)))) =
    star v ⬝ᵥ ((Cᴴ * Bᴴ * Aᴴ * M * A * B * C) *ᵥ v) := by
  rw [← re_quad_conj' A M, ← re_quad_conj' B, ← re_quad_conj' C]
  simp only [Matrix.mul_assoc]

private theorem fixed_first_part_op_eq {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (D₀ E₀ : CMatrix (TC.Dat k)) {s t' : Fin P.L}
    (hs : s ∈ slotSet P (!π)) (hst : s ≠ t') :
    let ℛ := psiRegs P k κ
    (ℛ.op1 (Oreg t') E₀)ᴴ * (ℛ.op1 .ref D₀)ᴴ * (Kt P k κ π 1 t')ᴴ *
      (Qs P k κ s * Pst P k κ s t' * Lt P k κ t') *
      Kt P k κ π 1 t' * ℛ.op1 .ref D₀ * ℛ.op1 (Oreg t') E₀ =
    Qs P k κ s * (Bt P k κ π 1 D₀ t' * Est P k κ π 0 E₀ s t') := by
  intro ℛ
  have hKh : (Kt P k κ π 1 t').IsHermitian := (Kt_posDef P π zero_le_one t').isHermitian
  have hQ_K := Qs_commute_Kt (k := k) (κ := κ) P π 1 s t'
  have hP_K := Pst_commute_Kt (k := k) (κ := κ) P π 1 hs (t' := t')
  have hQP_Dh : Commute (Qs P k κ s * Pst P k κ s t') (ℛ.op1 .ref D₀)ᴴ := by
    rw [ℛ.op1_conjTranspose]; exact Qs_Pst_commute_op1_ref (k := k) (κ := κ) P s t' D₀ᴴ
  have hQ_Eh : Commute (Qs P k κ s) (ℛ.op1 (Oreg t') E₀)ᴴ := by
    rw [ℛ.op1_conjTranspose]; exact Qs_commute_op1_slotOut (k := k) (κ := κ) P hst E₀ᴴ
  have hB_E : Commute (Bt P k κ π 1 D₀ t') (ℛ.op1 (Oreg t') E₀) := by
    have hK_E := Kt_commute_op1_slotOut (k := k) (κ := κ) P π 1 t' t' E₀
    have hL_E := Lt_commute_op1_slotOut (k := k) (κ := κ) P t' t' E₀
    have hD_E := ℛ.op1_commute (a := .ref) (b := Oreg t') (by intro h; cases h) D₀ E₀
    have hDh_E : Commute (ℛ.op1 .ref D₀)ᴴ (ℛ.op1 (Oreg t') E₀) := by
      rw [ℛ.op1_conjTranspose]
      exact ℛ.op1_commute (a := .ref) (b := Oreg t') (by intro h; cases h) D₀ᴴ E₀
    exact (((hDh_E.mul_left hK_E).mul_left hL_E).mul_left hK_E).mul_left hD_E
  rw [hKh.eq, Est_zero]
  have h1 : (ℛ.op1 .ref D₀)ᴴ * Kt P k κ π 1 t' *
        (Qs P k κ s * Pst P k κ s t' * Lt P k κ t') *
        Kt P k κ π 1 t' * ℛ.op1 .ref D₀ =
      Qs P k κ s * Pst P k κ s t' * Bt P k κ π 1 D₀ t' := by
    calc (ℛ.op1 .ref D₀)ᴴ * Kt P k κ π 1 t' *
            (Qs P k κ s * Pst P k κ s t' * Lt P k κ t') *
            Kt P k κ π 1 t' * ℛ.op1 .ref D₀
        = (ℛ.op1 .ref D₀)ᴴ * (Kt P k κ π 1 t' * (Qs P k κ s * Pst P k κ s t')) *
            (Lt P k κ t' * Kt P k κ π 1 t' * ℛ.op1 .ref D₀) := by simp only [Matrix.mul_assoc]
      _ = ((ℛ.op1 .ref D₀)ᴴ * (Qs P k κ s * Pst P k κ s t')) *
            (Kt P k κ π 1 t' * Lt P k κ t' * Kt P k κ π 1 t' * ℛ.op1 .ref D₀) := by
          rw [(hQ_K.mul_left hP_K).symm.eq]; simp only [Matrix.mul_assoc]
      _ = Qs P k κ s * Pst P k κ s t' *
            ((ℛ.op1 .ref D₀)ᴴ * Kt P k κ π 1 t' * Lt P k κ t' * Kt P k κ π 1 t' *
              ℛ.op1 .ref D₀) := by
          rw [hQP_Dh.symm.eq]; simp only [Matrix.mul_assoc]
      _ = Qs P k κ s * Pst P k κ s t' * Bt P k κ π 1 D₀ t' := rfl
  have hBt_Est : Commute (Bt P k κ π 1 D₀ t')
      ((ℛ.op1 (Oreg t') E₀)ᴴ * Pst P k κ s t' * ℛ.op1 (Oreg t') E₀) := by
    have hE0 := Est_zero (k := k) (κ := κ) P π E₀ s t'
    have hB1 := Bt_eq_one_kron (k := k) (κ := κ) P π 1 D₀ t'
    have hE1 := Est_eq_one_kron (k := k) (κ := κ) P π 0 E₀ s t'
    rw [← hE0, hB1, hE1]
    have hcE := BtEnv_commute_EstEnv (k := k) (κ := κ) P π 1 0 D₀ E₀ hs (t := t')
    change ((1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ BtEnv P k κ π 1 D₀ t') *
        ((1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ EstEnv P k κ π 0 E₀ s t') =
      ((1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ EstEnv P k κ π 0 E₀ s t') *
        ((1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ BtEnv P k κ π 1 D₀ t')
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hcE.eq]
  calc (ℛ.op1 (Oreg t') E₀)ᴴ * (ℛ.op1 .ref D₀)ᴴ * Kt P k κ π 1 t' *
          (Qs P k κ s * Pst P k κ s t' * Lt P k κ t') *
          Kt P k κ π 1 t' * ℛ.op1 .ref D₀ * ℛ.op1 (Oreg t') E₀
      = (ℛ.op1 (Oreg t') E₀)ᴴ *
          ((ℛ.op1 .ref D₀)ᴴ * Kt P k κ π 1 t' *
            (Qs P k κ s * Pst P k κ s t' * Lt P k κ t') *
            Kt P k κ π 1 t' * ℛ.op1 .ref D₀) * ℛ.op1 (Oreg t') E₀ := by
          simp only [Matrix.mul_assoc]
    _ = (ℛ.op1 (Oreg t') E₀)ᴴ * (Qs P k κ s * (Pst P k κ s t' * Bt P k κ π 1 D₀ t')) *
          ℛ.op1 (Oreg t') E₀ := by rw [h1, Matrix.mul_assoc (Qs P k κ s)]
    _ = Qs P k κ s * ((ℛ.op1 (Oreg t') E₀)ᴴ * (Pst P k κ s t' * Bt P k κ π 1 D₀ t')) *
          ℛ.op1 (Oreg t') E₀ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (ℛ.op1 (Oreg t') E₀)ᴴ (Qs P k κ s), hQ_Eh.symm.eq]
          simp only [Matrix.mul_assoc]
    _ = Qs P k κ s * ((ℛ.op1 (Oreg t') E₀)ᴴ * Pst P k κ s t' *
          (Bt P k κ π 1 D₀ t' * ℛ.op1 (Oreg t') E₀)) := by simp only [Matrix.mul_assoc]
    _ = Qs P k κ s * ((ℛ.op1 (Oreg t') E₀)ᴴ * Pst P k κ s t' *
          (ℛ.op1 (Oreg t') E₀ * Bt P k κ π 1 D₀ t')) := by rw [hB_E.eq]
    _ = Qs P k κ s * (((ℛ.op1 (Oreg t') E₀)ᴴ * Pst P k κ s t' * ℛ.op1 (Oreg t') E₀) *
          Bt P k κ π 1 D₀ t') := by simp only [Matrix.mul_assoc]
    _ = Qs P k κ s * (Bt P k κ π 1 D₀ t' *
          ((ℛ.op1 (Oreg t') E₀)ᴴ * Pst P k κ s t' * ℛ.op1 (Oreg t') E₀)) :=
        congrArg (Qs P k κ s * ·) hBt_Est.symm.eq

private theorem fixed_first_part_term_le (fp : FixedParams) {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (π : Bool) (t : FixedHidden fp k) (D₀ E₀ : CMatrix (TC.Dat k))
    {s t' : Fin P.L} (hs : s ∈ slotSet P (!π)) (hlt : s < t') :
    ∑ ω' : RestCfg P k (fp.Rows k),
      ‖(Γ P k (fp.Rows k) s t' *ᵥ
        (Kt P k (fp.Rows k) π 1 t' *ᵥ
          ((psiRegs P k (fp.Rows k)).op1 .ref D₀ *ᵥ
            ((psiRegs P k (fp.Rows k)).op1 (Oreg t') E₀ *ᵥ
              fixedPsi fp P S π t)))) ω'‖ ^ 2 ≤
    (star (fixedFinal fp P S π t) ⬝ᵥ (((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ
      (BtEnv P k (fp.Rows k) π 1 D₀ t' *
        (refEnvRegs P.L k (fp.Rows k)).avAt (Oreg t')
          (EstEnv P k (fp.Rows k) π 0 E₀ s t'))) *ᵥ fixedFinal fp P S π t)).re := by
  set κ := fp.Rows k
  set ℛ := psiRegs P k κ
  set ℛE := refEnvRegs P.L k κ
  set v := fixedPsi fp P S π t
  set w := fixedFinal fp P S π t
  have hst : s ≠ t' := ne_of_lt hlt
  rw [normSq_Γ_mulVec P hst, gamma_middle_eq P hst]
  have hop_eq := fixed_first_part_op_eq (k := k) (κ := κ) P π D₀ E₀ hs hst
  have hM_eq : Bt P k κ π 1 D₀ t' * Est P k κ π 0 E₀ s t' =
      (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
        (BtEnv P k κ π 1 D₀ t' * EstEnv P k κ π 0 E₀ s t') := by
    rw [Bt_eq_one_kron (k := k) (κ := κ), Est_eq_one_kron (k := k) (κ := κ),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hM_psd : (BtEnv P k κ π 1 D₀ t' * EstEnv P k κ π 0 E₀ s t').PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (Commute.mul_nonneg
      (BtEnv_posSemidef (k := k) (κ := κ) P π zero_le_one D₀ t').nonneg
      (EstEnv_posSemidef (k := k) (κ := κ) P π le_rfl E₀ s t').nonneg
      (BtEnv_commute_EstEnv (k := k) (κ := κ) P π 1 0 D₀ E₀ hs (t := t')))
  have hdrop : Qs P k κ s * (Bt P k κ π 1 D₀ t' * Est P k κ π 0 E₀ s t') ≤
      Bt P k κ π 1 D₀ t' * Est P k κ π 0 E₀ s t' := by
    have hBE_psd : (Bt P k κ π 1 D₀ t' * Est P k κ π 0 E₀ s t').PosSemidef := by
      rw [hM_eq]; exact Matrix.PosSemidef.one.kronecker hM_psd
    have hc : Commute (1 - Qs P k κ s) (Bt P k κ π 1 D₀ t' * Est P k κ π 0 E₀ s t') :=
      (Commute.one_left _).sub_left
        ((Qs_commute_Bt (k := k) (κ := κ) P π 1 D₀ s t').mul_right
          (Qs_commute_Est (k := k) (κ := κ) P π 0 E₀ hs (t := t')))
    rw [Matrix.le_iff]
    have hsub : Bt P k κ π 1 D₀ t' * Est P k κ π 0 E₀ s t' -
        Qs P k κ s * (Bt P k κ π 1 D₀ t' * Est P k κ π 0 E₀ s t') =
        (1 - Qs P k κ s) * (Bt P k κ π 1 D₀ t' * Est P k κ π 0 E₀ s t') := by
      rw [Matrix.sub_mul, Matrix.one_mul]
    rw [hsub]
    exact Matrix.nonneg_iff_posSemidef.mp (Commute.mul_nonneg
      (Matrix.le_iff.mp (Qs_le_one (k := k) (κ := κ) P s)).nonneg hBE_psd.nonneg hc)
  have hM_supp := suppLE_mul (k := k) (κ := κ) t'
    (BtEnv_suppLE (k := k) (κ := κ) P π zero_le_one D₀ t')
    (EstEnv_suppLE (k := k) (κ := κ) P π le_rfl E₀ hlt.le)
  have hM_tag : ℛE.op1 (Oreg t') 1 * (BtEnv P k κ π 1 D₀ t' * EstEnv P k κ π 0 E₀ s t') *
      ℛE.op1 (Oreg t') 1 = BtEnv P k κ π 1 D₀ t' * EstEnv P k κ π 0 E₀ s t' := by
    have hB_left : ℛE.op1 (Oreg t') 1 * BtEnv P k κ π 1 D₀ t' = BtEnv P k κ π 1 D₀ t' := by
      rw [← tagPProjEnv_mul_BtEnv (k := k) (κ := κ) P π 1 D₀ t', ← Matrix.mul_assoc,
        tagPProjEnv_mul_op1_slotOut_one_symm]
    have hE_right : EstEnv P k κ π 0 E₀ s t' * ℛE.op1 (Oreg t') 1 = EstEnv P k κ π 0 E₀ s t' := by
      have h1 : EstEnv P k κ π 0 E₀ s t' * tagPProjEnv P k κ t' = EstEnv P k κ π 0 E₀ s t' := by
        have hh := congrArg Matrix.conjTranspose (tagPProjEnv_mul_EstEnv (k := k) (κ := κ) P π 0 E₀ s t')
        simpa [Matrix.conjTranspose_mul,
          (EstEnv_posSemidef (k := k) (κ := κ) P π le_rfl E₀ s t').isHermitian.eq,
          (tagPProjEnv_isHermitian (k := k) (κ := κ) P t').eq] using hh
      rw [← h1, Matrix.mul_assoc, tagPProjEnv_mul_op1_slotOut_one]
    calc ℛE.op1 (Oreg t') 1 * (BtEnv P k κ π 1 D₀ t' * EstEnv P k κ π 0 E₀ s t') *
            ℛE.op1 (Oreg t') 1
        = (ℛE.op1 (Oreg t') 1 * BtEnv P k κ π 1 D₀ t') *
            (EstEnv P k κ π 0 E₀ s t' * ℛE.op1 (Oreg t') 1) := by simp only [Matrix.mul_assoc]
      _ = BtEnv P k κ π 1 D₀ t' * EstEnv P k κ π 0 E₀ s t' := by rw [hB_left, hE_right]
  have hfresh := fresh_expect_eq_avAt P S
    ⟨zero_le_one, le_rfl⟩ ⟨fp.η_pos.le, fp.η_lt_one.le⟩
    ⟨zero_le_one, le_rfl⟩ ⟨fp.η_pos.le, fp.η_lt_one.le⟩
    ⟨zero_le_one, le_rfl⟩ (t, (1, 1)) t'
    (BtEnv P k κ π 1 D₀ t' * EstEnv P k κ π 0 E₀ s t') hM_supp hM_tag (LC.basisInput S π)
  have hw_eq : LC.final P (LC.boxA1 S 1 fp.η (t, (1, 1))).iso
      (LC.boxB1 S 1 fp.η 1 (t, (1, 1))).iso (LC.basisInput S π) = w := by
    rw [show w = fixedFinal fp P S π t from rfl, fixedFinal, fixedBoxA_eq, fixedBoxB_eq]
  rw [hw_eq] at hfresh
  have hpull : ℛE.avAt (Oreg t') (BtEnv P k κ π 1 D₀ t' * EstEnv P k κ π 0 E₀ s t') =
      BtEnv P k κ π 1 D₀ t' * ℛE.avAt (Oreg t') (EstEnv P k κ π 0 E₀ s t') :=
    ℛE.avAt_mul_left (fun A => BtEnv_commute_op1_slotOut P π 1 D₀ t' t' A) _
  have hconj :
      (star (Kt P k κ π 1 t' *ᵥ (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v))) ⬝ᵥ
        ((Qs P k κ s * Pst P k κ s t' * Lt P k κ t') *ᵥ
          (Kt P k κ π 1 t' *ᵥ (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v))))).re =
      (star v ⬝ᵥ ((Qs P k κ s * (Bt P k κ π 1 D₀ t' * Est P k κ π 0 E₀ s t')) *ᵥ v)).re := by
    have h := re_quad_conj3'
      (Kt P k κ π 1 t') (ℛ.op1 .ref D₀) (ℛ.op1 (Oreg t') E₀)
      (Qs P k κ s * Pst P k κ s t' * Lt P k κ t') v
    rw [hop_eq] at h
    exact congrArg Complex.re h
  have hv : v = restrictPath0Control P S π w := fixedPsi_eq_restrict fp P S π t
  calc (star (Kt P k κ π 1 t' *ᵥ (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v))) ⬝ᵥ
          ((Qs P k κ s * Pst P k κ s t' * Lt P k κ t') *ᵥ
            (Kt P k κ π 1 t' *ᵥ (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v))))).re
      = (star v ⬝ᵥ ((Qs P k κ s * (Bt P k κ π 1 D₀ t' * Est P k κ π 0 E₀ s t')) *ᵥ v)).re := hconj
    _ ≤ (star v ⬝ᵥ ((Bt P k κ π 1 D₀ t' * Est P k κ π 0 E₀ s t') *ᵥ v)).re :=
        re_quad_mono' hdrop v
    _ = (star (restrictPath0Control P S π w) ⬝ᵥ
          (((1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
            (BtEnv P k κ π 1 D₀ t' * EstEnv P k κ π 0 E₀ s t')) *ᵥ
            restrictPath0Control P S π w)).re := by
        rw [hM_eq, hv]
    _ ≤ (star w ⬝ᵥ (((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ
          (BtEnv P k κ π 1 D₀ t' * EstEnv P k κ π 0 E₀ s t')) *ᵥ w)).re :=
        re_quad_one_kron_restrict_le P S π hM_psd w
    _ = (star w ⬝ᵥ (((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ
          ℛE.avAt (Oreg t') (BtEnv P k κ π 1 D₀ t' * EstEnv P k κ π 0 E₀ s t')) *ᵥ w)).re :=
        congrArg Complex.re hfresh
    _ = (star w ⬝ᵥ (((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ
          (BtEnv P k κ π 1 D₀ t' *
            ℛE.avAt (Oreg t') (EstEnv P k κ π 0 E₀ s t'))) *ᵥ w)).re := by
        rw [hpull]

end LAppFixedWeightsAux

/-! ### `[X2b]` Fixed-error ordered mass (`locations.tex` lines 274–285, TD-35) -/

section OrderedMassFixed

/-- **`[X2b]` ready-size form** (TD-35, replaces `[L12]` at fixed error): from `PortBound`,
`PortBoundTwoSided`, `FixedMiddleReady fp (fixedBeta fp) k`, `P.CountLE q q`,
`q ≤ fixedMiddleC fp * 4^k`, and error `≤ 1/2 - fp.μ` on the fixed-error family, there is an order
`π` (with `(D_op, E_op)` equal to `(D_Y, 1)` or `(D_X, D_Z)`) whose backward mass is at least
`fixedMassC fp = Δ² ρ⁶ / (64 h₀⁴)`. -/
theorem fixed_ordered_mass_of_ready (hPB : PortBound) (hPB2 : PortBoundTwoSided) (fp : FixedParams)
    {k D : ℕ} [NeZero D] (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (hready : FixedMiddleReady fp (fixedBeta fp) k)
    {q : ℕ} {ε : ℝ} (hP : P.CountLE q q) (hq : (q : ℝ) ≤ fixedMiddleC fp * (4 : ℝ) ^ k)
    (hεm : ε ≤ 1 / 2 - fp.μ)
    (hε : ∀ t : FixedHidden fp k,
      P.error (TC.krausOf (fixedBoxA fp S t).iso) (TC.krausOf (fixedBoxB fp S t).iso)
        (TC.krausOf_complete (fixedBoxA_iso fp S t))
        (TC.krausOf_complete (fixedBoxB_iso fp S t)) ≤ ε) :
    ∃ π : Bool, ∃ D_op E_op : FixedHidden fp k → CMatrix (TC.Dat k),
      ((π = true ∧ D_op = (fun t => TC.defect t.2.1) ∧ E_op = fun _ => 1) ∨
       (π = false ∧ D_op = (fun t => TC.defect t.1) ∧ E_op = fun t => TC.defect t.2.2)) ∧
      fixedMassC fp ≤
        ∫ t, ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
          (if s < t' then
            ∑ ω' : RestCfg P k (fp.Rows k),
              ‖(Γ P k (fp.Rows k) s t' *ᵥ
                ((psiRegs P k (fp.Rows k)).op1 .ref (D_op t) *ᵥ
                  ((psiRegs P k (fp.Rows k)).op1 (Oreg t') (E_op t) *ᵥ
                    fixedPsi fp P S π t))) ω'‖ ^ 2
           else 0) ∂fixedMeasure fp k := by
  have hscore : 3 / 4 * fp.Δ ≤ fixedScore fp P S :=
    fixed_score_ge_of_error fp S hready.1 hεm hε
  have hoverlap_raw : fp.Δ * fp.ρ ^ 3 / (2 * fp.h0 ^ 2) ≤ fixedOverlap fp P S :=
    fixed_bare_overlap_ge_of_ready hPB hPB2 fp P S hready hP hq hscore
  set κ := fp.Rows k
  set a : ℝ := fp.Δ * fp.ρ ^ 3 / (2 * fp.h0 ^ 2)
  have ha : 0 ≤ a := by
    have := fp.Δ_pos; have := fp.ρ_pos; have := fp.h0_pos; positivity
  let X : FixedHidden fp k → Fin P.L → Fin P.L → RestCfg P k κ → ℂ := fun t s t' =>
    Γ P k κ t' s *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect t.1) *ᵥ
      ((psiRegs P k κ).op1 (Oreg s) (TC.defect t.2.2) *ᵥ fixedPsi fp P S false t))
  let Y : FixedHidden fp k → Fin P.L → Fin P.L → RestCfg P k κ → ℂ := fun t s t' =>
    Γ P k κ s t' *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect t.2.1) *ᵥ
      ((psiRegs P k κ).op1 (Oreg t') (1 : CMatrix (TC.Dat k)) *ᵥ fixedPsi fp P S true t))
  have hY_simp : ∀ t s t',
      Y t s t' = Γ P k κ s t' *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect t.2.1) *ᵥ
        fixedPsi fp P S true t) := by
    intro t s t'
    simp only [Y, Matrix.mulVec_mulVec]
    congr 1
    rw [((psiRegs P k κ).op1_commute (by intro h; cases h) _ _).eq,
      ← Matrix.mul_assoc, Γ_mul_op1_slotOut_one]
  have hcont_mulVec : ∀ {α β : Type} [Fintype α] [Fintype β]
      {M : FixedHidden fp k → Matrix α β ℂ} {v : FixedHidden fp k → β → ℂ},
      (∀ i j, Continuous fun t => M t i j) → Continuous v → Continuous fun t => M t *ᵥ v t := by
    intro α β _ _ M v hM hv
    refine continuous_pi fun i => continuous_finsetSum _ fun j _ => ?_
    exact (hM i j).mul ((continuous_apply j).comp hv)
  have hcont_op1 : ∀ (r : TC.Addr P.L) {M : FixedHidden fp k → CMatrix (TC.Dat k)},
      (∀ i j, Continuous fun t => M t i j) →
        ∀ ω₁ ω₂, Continuous fun t => (psiRegs P k κ).op1 r (M t) ω₁ ω₂ := by
    intro r M hM ω₁ ω₂
    simp only [TC.Regs.op1, TC.Lens.op_apply]
    cases ((psiRegs P k κ).lens r).link ω₁ ω₂ with
    | none => exact continuous_const
    | some p => exact hM p.1 p.2
  have hcont_def1 : ∀ i j, Continuous fun t : FixedHidden fp k => TC.defect t.1 i j :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp
      (TC.continuous_defect.comp continuous_fst))
  have hcont_def2 : ∀ i j, Continuous fun t : FixedHidden fp k => TC.defect t.2.1 i j :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp
      (TC.continuous_defect.comp (continuous_fst.comp continuous_snd)))
  have hcont_def3 : ∀ i j, Continuous fun t : FixedHidden fp k => TC.defect t.2.2 i j :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp
      (TC.continuous_defect.comp (continuous_snd.comp continuous_snd)))
  have hcont_X : ∀ s t', Continuous fun t => X t s t' := fun s t' =>
    hcont_mulVec (fun _ _ => continuous_const)
      (hcont_mulVec (hcont_op1 .ref hcont_def1)
        (hcont_mulVec (hcont_op1 (Oreg s) hcont_def3) (continuous_fixedPsi fp P S false)))
  have hcont_Y : ∀ s t', Continuous fun t => Y t s t' := fun s t' => by
    simp_rw [hY_simp]
    exact hcont_mulVec (fun _ _ => continuous_const)
      (hcont_mulVec (hcont_op1 .ref hcont_def2) (continuous_fixedPsi fp P S true))
  have hX_int : ∀ s ∈ slotsA P, ∀ t' ∈ slotsB P,
      Integrable (fun t => ∑ ω', ‖X t s t' ω'‖ ^ 2) (fixedMeasure fp k) := fun s _ t' _ =>
    LC.integrable_compact_of_continuous _
      (continuous_finsetSum _ fun ω' _ => (((continuous_apply ω').comp (hcont_X s t')).norm).pow 2)
  have hY_int : ∀ s ∈ slotsA P, ∀ t' ∈ slotsB P,
      Integrable (fun t => ∑ ω', ‖Y t s t' ω'‖ ^ 2) (fixedMeasure fp k) := fun s _ t' _ =>
    LC.integrable_compact_of_continuous _
      (continuous_finsetSum _ fun ω' _ => (((continuous_apply ω').comp (hcont_Y s t')).norm).pow 2)
  have hXY_int : ∀ s ∈ slotsA P, ∀ t' ∈ slotsB P,
      Integrable (fun t => star (X t s t') ⬝ᵥ Y t s t') (fixedMeasure fp k) := fun s _ t' _ =>
    LC.integrable_compact_of_continuous _
      (continuous_finsetSum _ fun ω' _ =>
        ((continuous_apply ω').comp (hcont_X s t')).star.mul
          ((continuous_apply ω').comp (hcont_Y s t')))
  have hoverlap : a ≤ (∫ t, ∑ s ∈ slotsA P, ∑ t' ∈ slotsB P,
      star (X t s t') ⬝ᵥ Y t s t' ∂fixedMeasure fp k).re := by
    have heq : (fun t => ∑ s ∈ slotsA P, ∑ t' ∈ slotsB P, star (X t s t') ⬝ᵥ Y t s t') =
        fixedOverlapPt fp P S := by
      funext t; simp only [fixedOverlapPt, X, hY_simp, κ]
    rw [heq]; exact hoverlap_raw
  have hX_le : ∫ t, ∑ s ∈ slotsA P, ∑ t' ∈ slotsB P, ∑ ω', ‖X t s t' ω'‖ ^ 2
      ∂fixedMeasure fp k ≤ 4 := by
    have hpt : ∀ t, ∑ s ∈ slotsA P, ∑ t' ∈ slotsB P, ∑ ω', ‖X t s t' ω'‖ ^ 2 ≤ 4 := by
      intro t
      rw [Finset.sum_comm]
      exact fixed_total_normSq_le_of_ready hPB fp P S hready hP hq false t
        (TC.norm_defect_le t.1) (TC.norm_defect_le t.2.2)
    have hint : Integrable (fun t => ∑ s ∈ slotsA P, ∑ t' ∈ slotsB P, ∑ ω', ‖X t s t' ω'‖ ^ 2)
        (fixedMeasure fp k) :=
      integrable_finsetSum _ fun s hs => integrable_finsetSum _ fun t' ht' => hX_int s hs t' ht'
    calc ∫ t, ∑ s ∈ slotsA P, ∑ t' ∈ slotsB P, ∑ ω', ‖X t s t' ω'‖ ^ 2 ∂fixedMeasure fp k
        ≤ ∫ _t, (4 : ℝ) ∂fixedMeasure fp k :=
          MeasureTheory.integral_mono hint (integrable_const _) hpt
      _ = 4 := by simp
  have hY_le : ∫ t, ∑ s ∈ slotsA P, ∑ t' ∈ slotsB P, ∑ ω', ‖Y t s t' ω'‖ ^ 2
      ∂fixedMeasure fp k ≤ 4 := by
    have hpt : ∀ t, ∑ s ∈ slotsA P, ∑ t' ∈ slotsB P, ∑ ω', ‖Y t s t' ω'‖ ^ 2 ≤ 4 := fun t =>
      fixed_total_normSq_le_of_ready hPB fp P S hready hP hq true t
        (TC.norm_defect_le t.2.1) TC.norm_one_le
    have hint : Integrable (fun t => ∑ s ∈ slotsA P, ∑ t' ∈ slotsB P, ∑ ω', ‖Y t s t' ω'‖ ^ 2)
        (fixedMeasure fp k) :=
      integrable_finsetSum _ fun s hs => integrable_finsetSum _ fun t' ht' => hY_int s hs t' ht'
    calc ∫ t, ∑ s ∈ slotsA P, ∑ t' ∈ slotsB P, ∑ ω', ‖Y t s t' ω'‖ ^ 2 ∂fixedMeasure fp k
        ≤ ∫ _t, (4 : ℝ) ∂fixedMeasure fp k :=
          MeasureTheory.integral_mono hint (integrable_const _) hpt
      _ = 4 := by simp
  have hord := ordered_mass_of_overlap (fixedMeasure fp k) (slotsA P) (slotsB P) (· < ·) X Y
    ha (by norm_num) (by norm_num) hX_int hY_int hXY_int hoverlap hX_le hY_le
  rcases hord with h1 | h2
  · refine ⟨false, fun t => TC.defect t.1, fun t => TC.defect t.2.2, Or.inr ⟨rfl, rfl, rfl⟩, ?_⟩
    rw [← fixedMassC_eq_overlap_sq_div_16 fp]
    refine h1.trans_eq ?_
    congr 1; funext t
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' ht' => Finset.sum_congr rfl fun s hs => ?_
    have hne : s ≠ t' := fun h => ne_of_mem_slotSet_ne Bool.false_ne_true hs ht' h
    have hiff : t' < s ↔ ¬ s < t' :=
      ⟨fun h1 h2 => lt_asymm h1 h2, fun h => lt_of_le_of_ne (not_lt.mp h) hne.symm⟩
    by_cases hlt : s < t'
    · rw [if_pos hlt, if_neg (mt hiff.mp (not_not.mpr hlt))]
    · rw [if_neg hlt, if_pos (hiff.mpr hlt)]
  · refine ⟨true, fun t => TC.defect t.2.1, fun _ => 1, Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
    rw [← fixedMassC_eq_overlap_sq_div_16 fp]
    exact h2

/-- **`[X2b]` with family-member error hypothesis (R21)** and existential threshold
`n₀ ≥ fp.nScore`. -/
theorem fixed_ordered_mass_of_error (hPB : PortBound) (hPB2 : PortBoundTwoSided) (fp : FixedParams) :
    ∃ n₀ : ℕ, fp.nScore ≤ n₀ ∧
      ∀ {k D : ℕ} [NeZero D] (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
        (S : TC.Sectors k D),
        n₀ ≤ 2 ^ k →
        ∀ {q : ℕ} {ε : ℝ}, P.CountLE q q → (q : ℝ) ≤ fixedMiddleC fp * (4 : ℝ) ^ k →
          ε ≤ 1 / 2 - fp.μ →
          (∀ t : FixedHidden fp k,
            P.error (TC.krausOf (fixedBoxA fp S t).iso) (TC.krausOf (fixedBoxB fp S t).iso)
              (TC.krausOf_complete (fixedBoxA_iso fp S t))
              (TC.krausOf_complete (fixedBoxB_iso fp S t)) ≤ ε) →
          ∃ π : Bool, ∃ D_op E_op : FixedHidden fp k → CMatrix (TC.Dat k),
            ((π = true ∧ D_op = (fun t => TC.defect t.2.1) ∧ E_op = fun _ => 1) ∨
             (π = false ∧ D_op = (fun t => TC.defect t.1) ∧ E_op = fun t => TC.defect t.2.2)) ∧
            fixedMassC fp ≤
              ∫ t, ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
                (if s < t' then
                  ∑ ω' : RestCfg P k (fp.Rows k),
                    ‖(Γ P k (fp.Rows k) s t' *ᵥ
                      ((psiRegs P k (fp.Rows k)).op1 .ref (D_op t) *ᵥ
                        ((psiRegs P k (fp.Rows k)).op1 (Oreg t') (E_op t) *ᵥ
                          fixedPsi fp P S π t))) ω'‖ ^ 2
                 else 0) ∂fixedMeasure fp k := by
  obtain ⟨n₀, hn₀, hready⟩ := exists_fixedMiddle_threshold fp (fixedBeta_pos fp)
  refine ⟨n₀, hn₀, ?_⟩
  intro k D _ P S hk q ε hP hq hεm hε
  exact fixed_ordered_mass_of_ready hPB hPB2 fp P S (hready k hk) hP hq hεm hε

/-- **`[X2b]` main fixed-error ordered mass from `P.ErrLE ε`** (TD-35). -/
theorem fixed_ordered_mass (hPB : PortBound) (hPB2 : PortBoundTwoSided) (fp : FixedParams) :
    ∃ n₀ : ℕ, fp.nScore ≤ n₀ ∧
      ∀ {k D : ℕ} [NeZero D] (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
        (S : TC.Sectors k D),
        n₀ ≤ 2 ^ k →
        ∀ {q : ℕ} {ε : ℝ}, P.CountLE q q → (q : ℝ) ≤ fixedMiddleC fp * (4 : ℝ) ^ k →
          P.ErrLE ε → ε ≤ 1 / 2 - fp.μ →
          ∃ π : Bool, ∃ D_op E_op : FixedHidden fp k → CMatrix (TC.Dat k),
            ((π = true ∧ D_op = (fun t => TC.defect t.2.1) ∧ E_op = fun _ => 1) ∨
             (π = false ∧ D_op = (fun t => TC.defect t.1) ∧ E_op = fun t => TC.defect t.2.2)) ∧
            fixedMassC fp ≤
              ∫ t, ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
                (if s < t' then
                  ∑ ω' : RestCfg P k (fp.Rows k),
                    ‖(Γ P k (fp.Rows k) s t' *ᵥ
                      ((psiRegs P k (fp.Rows k)).op1 .ref (D_op t) *ᵥ
                        ((psiRegs P k (fp.Rows k)).op1 (Oreg t') (E_op t) *ᵥ
                          fixedPsi fp P S π t))) ω'‖ ^ 2
                 else 0) ∂fixedMeasure fp k := by
  obtain ⟨n₀, hn₀, h⟩ := fixed_ordered_mass_of_error hPB hPB2 fp
  refine ⟨n₀, hn₀, ?_⟩
  intro k D _ P S hk q ε hP hq hErr hεm
  exact h P S hk hP hq hεm fun _ => hErr _ _ _ _

end OrderedMassFixed

/-! ### `[X3]` Fixed-error weight upper bounds (`locations.tex` lines 286–307) -/

section WeightBounds

/-- **`[X3]` resolvent sum (`θ = 1`)**: `∑_t K_t L_t K_t ⪯ 2 I`. -/
theorem fixed_sum_Kt_Lt_Kt_le {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} [Fintype κ] [DecidableEq κ] (π : Bool) :
    ∑ t ∈ slotSet P π, Kt P k κ π 1 t * Lt P k κ t * Kt P k κ π 1 t ≤
      (2 : ℂ) • (1 : CMatrix (PsiCfg P k κ)) := by
  have h := sum_Kt_Lt_Kt_le (k := k) (κ := κ) P π zero_lt_one
  norm_num at h
  exact h

/-- **`[X3]` environment-level `B_t` sum (`θ = 1`, `‖D₀‖ ≤ 1`)**: `∑_t B_t ⪯ 2 I`. -/
theorem fixed_sum_BtEnv_le {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} [Fintype κ] [DecidableEq κ] (π : Bool) {D₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) :
    ∑ t ∈ slotSet P π, BtEnv P k κ π 1 D₀ t ≤
      (2 : ℂ) • (1 : CMatrix (LC.Ref k × LowEnv P k κ)) := by
  have h := sum_BtEnv_le (κ := κ) P π zero_lt_one hD
  norm_num at h
  exact h

/-- **`[X3]` Bell-contraction bound (`θ = 1`, `locations.tex` line 297)**:
`L_t (1 - K_t)² L_t ⪯ (q / N) L_t`. -/
theorem fixed_Lt_mul_one_sub_Kt_sq_mul_Lt_le {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {q : ℕ} (hP : P.CountLE q q) (π : Bool) (t : Fin P.L) :
    Lt P k κ t * (1 - Kt P k κ π 1 t) ^ 2 * Lt P k κ t ≤
      (((q : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • Lt P k κ t := by
  refine (Lt_mul_one_sub_Kt_sq_mul_Lt_le (κ := κ) P π zero_le_one t).trans ?_
  have hcard : ((slotSet P π).filter (· < t)).card ≤ q := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [card_slotSet]
    cases π
    · exact hP.1
    · exact hP.2
  have hle : 1 * (((slotSet P π).filter (· < t)).card : ℝ) / (4 : ℝ) ^ k ≤
      (q : ℝ) / (4 : ℝ) ^ k := by
    rw [one_mul]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  exact (weightL_posSemidef (psiRegs P k κ) (tagPProj P k κ) (tagPProj_isHermitian P)
    (tagPProj_mul_self P) (tagPProj_commute_op1 P) t).smul
    (Complex.zero_le_real.mpr (sub_nonneg.mpr hle))

/-- **`[X3]` operator-norm form (`locations.tex` line 300)**:
`‖(1 - K_t) L_t (1 - K_t)‖ ≤ q / N` (same nonzero eigenvalues as `L_t (1 - K_t)² L_t`). -/
theorem fixed_norm_one_sub_Kt_mul_Lt_le {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {q : ℕ} (hP : P.CountLE q q) (π : Bool) (t : Fin P.L) :
    ‖(1 - Kt P k κ π 1 t) * Lt P k κ t * (1 - Kt P k κ π 1 t)‖ ≤ (q : ℝ) / (4 : ℝ) ^ k := by
  set L := Lt P k κ t
  set K := Kt P k κ π 1 t
  set A := L * (1 - K)
  have hLh : L.IsHermitian :=
    weightL_isHermitian (psiRegs P k κ) (tagPProj P k κ) (tagPProj_isHermitian P)
      (tagPProj_commute_op1 P) t
  have hLp : L * L = L :=
    weightL_mul_self (psiRegs P k κ) (tagPProj P k κ) (tagPProj_mul_self P)
      (tagPProj_commute_op1 P) t
  have hKh : (1 - K).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (Kt_posDef P π zero_le_one t).isHermitian.eq]
  have hAAh : A * Aᴴ = L * (1 - K) ^ 2 * L := by
    rw [show Aᴴ = (1 - K) * L by rw [Matrix.conjTranspose_mul, hKh.eq, hLh.eq], sq]
    simp only [A, Matrix.mul_assoc]
  have hAhA : Aᴴ * A = (1 - K) * L * (1 - K) := by
    rw [show Aᴴ = (1 - K) * L by rw [Matrix.conjTranspose_mul, hKh.eq, hLh.eq]]
    calc (1 - K) * L * (L * (1 - K))
        = (1 - K) * (L * L) * (1 - K) := by simp only [Matrix.mul_assoc]
      _ = (1 - K) * L * (1 - K) := by rw [hLp]
  have hAAh_le : A * Aᴴ ≤ (((q : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (PsiCfg P k κ)) := by
    rw [hAAh]
    refine (fixed_Lt_mul_one_sub_Kt_sq_mul_Lt_le P hP π t).trans ?_
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp (TC.isProj_le_one hLh hLp)).smul
      (Complex.zero_le_real.mpr (by positivity))
  have hnorm_AAh : ‖A * Aᴴ‖ ≤ (q : ℝ) / (4 : ℝ) ^ k :=
    LAppFixedWeightsAux.norm_le_of_posSemidef_le_smul_one
      (by simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Aᴴ)
      (by positivity) hAAh_le
  rw [← hAhA, LAppFixedWeightsAux.norm_conjTranspose_mul_self_eq_self_mul]
  exact hnorm_AAh

/-- **`[X3]` Loewner form**: `(1 - K_t) L_t (1 - K_t) ⪯ (q / N) I`. -/
theorem fixed_one_sub_Kt_mul_Lt_le {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {q : ℕ} (hP : P.CountLE q q) (π : Bool) (t : Fin P.L) :
    (1 - Kt P k κ π 1 t) * Lt P k κ t * (1 - Kt P k κ π 1 t) ≤
      (((q : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (PsiCfg P k κ)) := by
  have hLh : (Lt P k κ t).IsHermitian :=
    weightL_isHermitian (psiRegs P k κ) (tagPProj P k κ) (tagPProj_isHermitian P)
      (tagPProj_commute_op1 P) t
  have hKh : (1 - Kt P k κ π 1 t).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (Kt_posDef P π zero_le_one t).isHermitian.eq]
  have hH : ((1 - Kt P k κ π 1 t) * Lt P k κ t * (1 - Kt P k κ π 1 t)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hKh.eq, hLh.eq,
      Matrix.mul_assoc]
  refine (LAppLegAux.isHermitian_le_norm_smul_one hH).trans ?_
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  exact Matrix.PosSemidef.one.smul
    (Complex.zero_le_real.mpr (sub_nonneg.mpr (fixed_norm_one_sub_Kt_mul_Lt_le P hP π t)))

/-- **`[X3]`, first part (`K_t`, unconditional)**: dropping `Q_s` and path/control restrictions,
averaging the fresh half `O_{t'}` at slot `t'`, summing over `≤ q` earlier `s`, and applying
`∑ B_{t'} ⪯ 2 I` bounds the `K_t` part by `2 q / N`. -/
theorem fixed_first_part_le (fp : FixedParams) {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    {q : ℕ} (hP : P.CountLE q q) (π : Bool) (t : FixedHidden fp k)
    {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1) :
    ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
      (if s < t' then
        ∑ ω' : RestCfg P k (fp.Rows k),
          ‖(Γ P k (fp.Rows k) s t' *ᵥ
            (Kt P k (fp.Rows k) π 1 t' *ᵥ
              ((psiRegs P k (fp.Rows k)).op1 .ref D₀ *ᵥ
                ((psiRegs P k (fp.Rows k)).op1 (Oreg t') E₀ *ᵥ
                  fixedPsi fp P S π t)))) ω'‖ ^ 2
       else 0) ≤
      2 * (q : ℝ) / (4 : ℝ) ^ k := by
  set κ := fp.Rows k
  set ℛ := psiRegs P k κ
  set ℛE := refEnvRegs P.L k κ
  set v := fixedPsi fp P S π t
  set w := fixedFinal fp P S π t
  have hterm : ∀ s ∈ slotSet P (!π), ∀ t' ∈ slotSet P π, s < t' →
      ∑ ω' : RestCfg P k κ,
        ‖(Γ P k κ s t' *ᵥ
          (Kt P k κ π 1 t' *ᵥ (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v)))) ω'‖ ^ 2 ≤
      (star w ⬝ᵥ (((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ
        (BtEnv P k κ π 1 D₀ t' *
          ℛE.avAt (Oreg t') (EstEnv P k κ π 0 E₀ s t'))) *ᵥ w)).re :=
    fun _ hs _ _ hlt => LAppFixedWeightsAux.fixed_first_part_term_le fp P S π t D₀ E₀ hs hlt
  have hsum_le : ∑ t' ∈ slotSet P π, ∑ s ∈ (slotSet P (!π)).filter (· < t'),
      BtEnv P k κ π 1 D₀ t' * ℛE.avAt (Oreg t') (EstEnv P k κ π 0 E₀ s t') ≤
      ((2 * (q : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (LC.Ref k × LowEnv P k κ)) := by
    calc ∑ t' ∈ slotSet P π, ∑ s ∈ (slotSet P (!π)).filter (· < t'),
            BtEnv P k κ π 1 D₀ t' * ℛE.avAt (Oreg t') (EstEnv P k κ π 0 E₀ s t')
        ≤ ∑ t' ∈ slotSet P π, ∑ _s ∈ (slotSet P (!π)).filter (· < t'),
            (((1 : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • BtEnv P k κ π 1 D₀ t' := by
          refine Finset.sum_le_sum fun t' _ => Finset.sum_le_sum fun s hs => ?_
          have hs_mem := (Finset.mem_filter.mp hs).1
          have hav := avOut_EstEnv_le (k := k) (κ := κ) P π le_rfl hE s t'
          have hav' : ℛE.avAt (Oreg t') (EstEnv P k κ π 0 E₀ s t') ≤
              (((1 : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (LC.Ref k × LowEnv P k κ)) := by
            simpa only [add_zero, one_pow] using hav
          have hcomm := BtEnv_commute_avOut_EstEnv (k := k) (κ := κ) P π 1 0 D₀ E₀ hs_mem (t := t')
          rw [Matrix.le_iff]
          have hsub : (((1 : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • BtEnv P k κ π 1 D₀ t' -
              BtEnv P k κ π 1 D₀ t' * ℛE.avAt (Oreg t') (EstEnv P k κ π 0 E₀ s t') =
              BtEnv P k κ π 1 D₀ t' *
                ((((1 : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • 1 -
                  ℛE.avAt (Oreg t') (EstEnv P k κ π 0 E₀ s t')) := by
            rw [Matrix.mul_sub, Algebra.mul_smul_comm, Matrix.mul_one]
          rw [hsub]
          exact Matrix.nonneg_iff_posSemidef.mp (Commute.mul_nonneg
            (BtEnv_posSemidef (k := k) (κ := κ) P π zero_le_one D₀ t').nonneg
            (Matrix.le_iff.mp hav').nonneg
            (((Commute.one_right _).smul_right _).sub_right hcomm))
      _ = ∑ t' ∈ slotSet P π,
            (((((slotSet P (!π)).filter (· < t')).card : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) •
              BtEnv P k κ π 1 D₀ t' := by
          refine Finset.sum_congr rfl fun t' _ => ?_
          rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
          congr 1; push_cast; ring
      _ ≤ ∑ t' ∈ slotSet P π, (((q : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • BtEnv P k κ π 1 D₀ t' := by
          refine Finset.sum_le_sum fun t' _ => ?_
          have hcard : ((slotSet P (!π)).filter (· < t')).card ≤ q := by
            refine (Finset.card_filter_le _ _).trans ?_
            rw [card_slotSet]; cases π; exact hP.2; exact hP.1
          have hle : (((slotSet P (!π)).filter (· < t')).card : ℝ) / (4 : ℝ) ^ k ≤
              (q : ℝ) / (4 : ℝ) ^ k :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
          exact (BtEnv_posSemidef (k := k) (κ := κ) P π zero_le_one D₀ t').smul
            (Complex.zero_le_real.mpr (sub_nonneg.mpr hle))
      _ = (((q : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • ∑ t' ∈ slotSet P π, BtEnv P k κ π 1 D₀ t' :=
          (Finset.smul_sum).symm
      _ ≤ (((q : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • ((2 : ℂ) • 1) := by
          rw [Matrix.le_iff, ← smul_sub]
          exact (Matrix.le_iff.mp (fixed_sum_BtEnv_le (k := k) (κ := κ) P π hD)).smul
            (Complex.zero_le_real.mpr (by positivity))
      _ = ((2 * (q : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • 1 := by
          rw [smul_smul]; congr 1; push_cast; ring
  have hsum_eq : ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
      (if s < t' then (star w ⬝ᵥ (((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ
        (BtEnv P k κ π 1 D₀ t' * ℛE.avAt (Oreg t') (EstEnv P k κ π 0 E₀ s t'))) *ᵥ w)).re
       else 0) =
      (star w ⬝ᵥ (((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ
        ∑ t' ∈ slotSet P π, ∑ s ∈ (slotSet P (!π)).filter (· < t'),
          BtEnv P k κ π 1 D₀ t' * ℛE.avAt (Oreg t') (EstEnv P k κ π 0 E₀ s t')) *ᵥ w)).re := by
    rw [Finset.sum_comm]
    have hkron_sum : ∀ {ι : Type} (S' : Finset ι) (f : ι → CMatrix (LC.Ref k × LowEnv P k κ)),
        (1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ (∑ i ∈ S', f i) =
          ∑ i ∈ S', (1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ f i := by
      intro ι S' f; ext p r; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [hkron_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [← Finset.sum_filter, hkron_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  calc ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
          (if s < t' then
            ∑ ω' : RestCfg P k κ,
              ‖(Γ P k κ s t' *ᵥ
                (Kt P k κ π 1 t' *ᵥ (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v)))) ω'‖ ^ 2
           else 0)
      ≤ ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
          (if s < t' then (star w ⬝ᵥ (((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ
            (BtEnv P k κ π 1 D₀ t' * ℛE.avAt (Oreg t') (EstEnv P k κ π 0 E₀ s t'))) *ᵥ w)).re
           else 0) :=
        Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t' ht' => by
          split_ifs with hlt
          · exact hterm s hs t' ht' hlt
          · exact le_rfl
    _ = (star w ⬝ᵥ (((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ
          ∑ t' ∈ slotSet P π, ∑ s ∈ (slotSet P (!π)).filter (· < t'),
            BtEnv P k κ π 1 D₀ t' * ℛE.avAt (Oreg t') (EstEnv P k κ π 0 E₀ s t')) *ᵥ w)).re :=
        hsum_eq
    _ ≤ (star w ⬝ᵥ (((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ
          (((2 * (q : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) •
            (1 : CMatrix (LC.Ref k × LowEnv P k κ)))) *ᵥ w)).re := by
        refine LAppFixedWeightsAux.re_quad_mono' ?_ w
        rw [Matrix.le_iff]
        have hsub : (1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ
              (((2 * (q : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • 1) -
            (1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ
              ∑ t' ∈ slotSet P π, ∑ s ∈ (slotSet P (!π)).filter (· < t'),
                BtEnv P k κ π 1 D₀ t' * ℛE.avAt (Oreg t') (EstEnv P k κ π 0 E₀ s t') =
            (1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ
              ((((2 * (q : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • 1) -
                ∑ t' ∈ slotSet P π, ∑ s ∈ (slotSet P (!π)).filter (· < t'),
                  BtEnv P k κ π 1 D₀ t' * ℛE.avAt (Oreg t') (EstEnv P k κ π 0 E₀ s t')) := by
          ext p r; simp [Matrix.kroneckerMap_apply, mul_sub]
        rw [hsub]
        exact Matrix.PosSemidef.one.kronecker (Matrix.le_iff.mp hsum_le)
    _ = 2 * (q : ℝ) / (4 : ℝ) ^ k := by
        rw [Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, LAppFixedWeightsAux.re_dotProduct_star_self',
          fixedFinal_norm fp P S π t, mul_one]

/-- **`[X3]`, second part (`1 - K_t`)**: replacing `(1 - K_{t'}) L_{t'} (1 - K_{t'})` by
`(q / N) I` (`fixed_one_sub_Kt_mul_Lt_le`), dropping `D_R`, and applying `sum_normSq_dropped_ref_le`
bounds the `1 - K_t` part by `4 q / N`. -/
theorem fixed_second_part_le (hPB : PortBound) (fp : FixedParams) {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    {q : ℕ} (hP : P.CountLE q q) {β' : ℝ} (hβ0 : 0 < β') (hβ1 : β' ≤ 1 / 8)
    (hq : (q : ℝ) ≤ fixedTailC β' * ((2 : ℝ) ^ k) ^ 2)
    (htail : 16 * ((2 : ℝ) ^ k) ^ 4 * (1 / 4 : ℝ) ^ (fixedSectorBound β' k + 1) ≤ 1)
    (π : Bool) (t : FixedHidden fp k)
    {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1) :
    ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
      (if s < t' then
        ∑ ω' : RestCfg P k (fp.Rows k),
          ‖(Γ P k (fp.Rows k) s t' *ᵥ
            ((1 - Kt P k (fp.Rows k) π 1 t') *ᵥ
              ((psiRegs P k (fp.Rows k)).op1 .ref D₀ *ᵥ
                ((psiRegs P k (fp.Rows k)).op1 (Oreg t') E₀ *ᵥ
                  fixedPsi fp P S π t)))) ω'‖ ^ 2
       else 0) ≤
      4 * (q : ℝ) / (4 : ℝ) ^ k := by
  set κ := fp.Rows k
  set ℛ := psiRegs P k κ
  set v := fixedPsi fp P S π t
  have hterm : ∀ s ∈ slotSet P (!π), ∀ t' ∈ slotSet P π,
      (if s < t' then
        ∑ ω' : RestCfg P k κ,
          ‖(Γ P k κ s t' *ᵥ
            ((1 - Kt P k κ π 1 t') *ᵥ (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v)))) ω'‖ ^ 2
       else 0) ≤
      ((q : ℝ) / (4 : ℝ) ^ k) *
        (star v ⬝ᵥ (((ℛ.op1 (Oreg t') E₀)ᴴ * (Qs P k κ s * Pst P k κ s t') *
          ℛ.op1 (Oreg t') E₀) *ᵥ v)).re := by
    intro s hs t' ht'
    have hst : s ≠ t' := fun h => ne_of_mem_slotSet_ne (Bool.not_ne_self π) hs ht' h
    set QP := Qs P k κ s * Pst P k κ s t'
    obtain ⟨hQPh, hQPp⟩ := LAppFixedWeightsAux.Qs_mul_Pst_isHermitian_idem' (k := k) (κ := κ) P hst
    have hQP_psd : QP.PosSemidef := TC.posSemidef_of_isProj hQPh hQPp
    split_ifs with hlt
    · rw [normSq_Γ_mulVec P hst, LAppFixedWeightsAux.gamma_middle_eq P hst]
      set K1 := 1 - Kt P k κ π 1 t'
      have hK1h : K1.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          (Kt_posDef P π zero_le_one t').isHermitian.eq]
      have hK1_QP : Commute QP K1 :=
        (Commute.one_right QP).sub_right
          ((LAppFixedWeightsAux.Qs_commute_Kt P π 1 s t').mul_left
            (LAppFixedWeightsAux.Pst_commute_Kt P π 1 hs (t' := t')))
      have hL_QP : Commute QP (Lt P k κ t') := by
        have h1 : Commute (Qs P k κ s) (Lt P k κ t') :=
          ((tagPProj_commute_tagCProj P t' s).symm.mul_left
            (tagPProj_commute_op2 P t' (a := .out) (b := Oreg s) (by intro h; cases h) _).symm).mul_right
            ((tagCProj_commute_op2 P s (a := .ref) (b := Ireg t') (by intro h; cases h) _).mul_left
              (ℛ.op2_commute_of_disjoint (a := .out) (b := Oreg s) (c := .ref) (e := Ireg t')
                (by intro h; cases h) (by intro h; cases h)
                (by intro h; cases h) (by intro h; cases h)
                (by intro h; cases h) (Ireg_ne_Oreg t' s).symm _ _))
        have h2 : Commute (Pst P k κ s t') (Lt P k κ t') :=
          (((tagPProj_commute_tagCProj P t' s).symm.mul_right
              (tagCProj_commute_op2 P s (a := .ref) (b := Ireg t') (by intro h; cases h) _)).mul_left
            ((Commute.refl _).mul_right
              (tagPProj_commute_op2 P t' (a := .ref) (b := Ireg t') (by intro h; cases h) _))).mul_left
            ((tagPProj_commute_op2 P t' (a := Ireg s) (b := Oreg t') (Ireg_ne_Oreg s t') _).symm.mul_right
              (ℛ.op2_commute_of_disjoint (a := Ireg s) (b := Oreg t') (c := .ref) (e := Ireg t')
                (Ireg_ne_Oreg s t') (by intro h; cases h)
                (by intro h; cases h) (fun h => hst (TC.Addr.slotIn.inj h))
                (by intro h; cases h) (Ireg_ne_Oreg t' t').symm _ _))
        exact h1.mul_left h2
      have hmid_le : K1 * (QP * Lt P k κ t') * K1 ≤
          (((q : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • QP := by
        have h1 : K1 * (QP * Lt P k κ t') * K1 = QP * (K1 * Lt P k κ t' * K1) := by
          calc K1 * (QP * Lt P k κ t') * K1
              = (K1 * QP) * Lt P k κ t' * K1 := by simp only [Matrix.mul_assoc]
            _ = QP * (K1 * Lt P k κ t' * K1) := by rw [hK1_QP.symm.eq]; simp only [Matrix.mul_assoc]
        rw [h1, Matrix.le_iff]
        have hsub : (((q : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • QP - QP * (K1 * Lt P k κ t' * K1) =
            QP * ((((q : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • 1 - K1 * Lt P k κ t' * K1) := by
          set R := K1 * Lt P k κ t' * K1
          calc (((q : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • QP - QP * R
              = QP * ((((q : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • 1) - QP * R := by
                rw [mul_smul_comm, Matrix.mul_one]
            _ = QP * ((((q : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • 1 - R) := (Matrix.mul_sub _ _ _).symm
        rw [hsub]
        have hc : Commute QP ((((q : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • 1 - K1 * Lt P k κ t' * K1) :=
          ((Commute.one_right QP).smul_right _).sub_right
            ((hK1_QP.mul_right hL_QP).mul_right hK1_QP)
        exact Matrix.nonneg_iff_posSemidef.mp (Commute.mul_nonneg hQP_psd.nonneg
          (Matrix.le_iff.mp (fixed_one_sub_Kt_mul_Lt_le P hP π t')).nonneg hc)
      have hD_le : (ℛ.op1 .ref D₀)ᴴ * ℛ.op1 .ref D₀ ≤ 1 :=
        LAppFixedWeightsAux.op1_ref_conjTranspose_mul_le_one' P hD
      have hD_QP : Commute QP (ℛ.op1 .ref D₀) :=
        LAppFixedWeightsAux.Qs_Pst_commute_op1_ref P s t' D₀
      have hDh_QP : Commute QP (ℛ.op1 .ref D₀)ᴴ := by
        rw [ℛ.op1_conjTranspose]; exact LAppFixedWeightsAux.Qs_Pst_commute_op1_ref P s t' D₀ᴴ
      have hstep2 : (ℛ.op1 .ref D₀)ᴴ * QP * ℛ.op1 .ref D₀ ≤ QP := by
        rw [Matrix.mul_assoc, hD_QP.eq, ← Matrix.mul_assoc, Matrix.le_iff]
        have hsub : QP - ((ℛ.op1 .ref D₀)ᴴ * ℛ.op1 .ref D₀) * QP =
            (1 - (ℛ.op1 .ref D₀)ᴴ * ℛ.op1 .ref D₀) * QP := by
          rw [Matrix.sub_mul, Matrix.one_mul]
        have hc : Commute ((ℛ.op1 .ref D₀)ᴴ * ℛ.op1 .ref D₀) QP :=
          hDh_QP.symm.mul_left hD_QP.symm
        rw [hsub]
        exact Matrix.nonneg_iff_posSemidef.mp (Commute.mul_nonneg
          (Matrix.le_iff.mp hD_le).nonneg hQP_psd.nonneg ((Commute.one_left QP).sub_left hc))
      calc (star (K1 *ᵥ (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v))) ⬝ᵥ
              ((QP * Lt P k κ t') *ᵥ
                (K1 *ᵥ (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v))))).re
          = (star (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v)) ⬝ᵥ
              ((K1 * (QP * Lt P k κ t') * K1) *ᵥ
                (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v)))).re := by
            rw [← LAppFixedWeightsAux.re_quad_conj', hK1h.eq]
        _ ≤ (star (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v)) ⬝ᵥ
              (((((q : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • QP) *ᵥ
                (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v)))).re :=
            LAppFixedWeightsAux.re_quad_mono' hmid_le _
        _ = ((q : ℝ) / (4 : ℝ) ^ k) *
              (star (ℛ.op1 (Oreg t') E₀ *ᵥ v) ⬝ᵥ
                (((ℛ.op1 .ref D₀)ᴴ * QP * ℛ.op1 .ref D₀) *ᵥ
                  (ℛ.op1 (Oreg t') E₀ *ᵥ v))).re := by
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              LAppFixedWeightsAux.re_quad_conj']
        _ ≤ ((q : ℝ) / (4 : ℝ) ^ k) *
              (star (ℛ.op1 (Oreg t') E₀ *ᵥ v) ⬝ᵥ (QP *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v))).re :=
            mul_le_mul_of_nonneg_left (LAppFixedWeightsAux.re_quad_mono' hstep2 _) (by positivity)
        _ = ((q : ℝ) / (4 : ℝ) ^ k) *
              (star v ⬝ᵥ (((ℛ.op1 (Oreg t') E₀)ᴴ * QP * ℛ.op1 (Oreg t') E₀) *ᵥ v)).re := by
            rw [LAppFixedWeightsAux.re_quad_conj']
    · refine mul_nonneg (by positivity) ?_
      exact LAppFixedWeightsAux.re_quad_nonneg'
        (hQP_psd.conjTranspose_mul_mul_same (ℛ.op1 (Oreg t') E₀)) v
  calc ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
          (if s < t' then
            ∑ ω' : RestCfg P k κ,
              ‖(Γ P k κ s t' *ᵥ
                ((1 - Kt P k κ π 1 t') *ᵥ (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v)))) ω'‖ ^ 2
           else 0)
      ≤ ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
          ((q : ℝ) / (4 : ℝ) ^ k) *
            (star v ⬝ᵥ (((ℛ.op1 (Oreg t') E₀)ᴴ * (Qs P k κ s * Pst P k κ s t') *
              ℛ.op1 (Oreg t') E₀) *ᵥ v)).re :=
        Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t' ht' => hterm s hs t' ht'
    _ = ((q : ℝ) / (4 : ℝ) ^ k) *
          ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
            (star v ⬝ᵥ (((ℛ.op1 (Oreg t') E₀)ᴴ * (Qs P k κ s * Pst P k κ s t') *
              ℛ.op1 (Oreg t') E₀) *ᵥ v)).re := by
        simp_rw [← Finset.mul_sum]
    _ ≤ ((q : ℝ) / (4 : ℝ) ^ k) * 4 :=
        mul_le_mul_of_nonneg_left
          (sum_normSq_dropped_ref_le hPB fp P S hP hβ0 hβ1 hq htail π t hE) (by positivity)
    _ = 4 * (q : ℝ) / (4 : ℝ) ^ k := by ring

/-- Ready-size specialization of `fixed_second_part_le` at `β' = fixedBeta fp`. -/
theorem fixed_second_part_le_of_ready (hPB : PortBound) (fp : FixedParams) {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (hready : FixedMiddleReady fp (fixedBeta fp) k)
    {q : ℕ} (hP : P.CountLE q q) (hq : (q : ℝ) ≤ fixedMiddleC fp * (4 : ℝ) ^ k)
    (π : Bool) (t : FixedHidden fp k)
    {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1) :
    ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
      (if s < t' then
        ∑ ω' : RestCfg P k (fp.Rows k),
          ‖(Γ P k (fp.Rows k) s t' *ᵥ
            ((1 - Kt P k (fp.Rows k) π 1 t') *ᵥ
              ((psiRegs P k (fp.Rows k)).op1 .ref D₀ *ᵥ
                ((psiRegs P k (fp.Rows k)).op1 (Oreg t') E₀ *ᵥ
                  fixedPsi fp P S π t)))) ω'‖ ^ 2
       else 0) ≤
      4 * (q : ℝ) / (4 : ℝ) ^ k := by
  have hq' : (q : ℝ) ≤ fixedTailC (fixedBeta fp) * ((2 : ℝ) ^ k) ^ 2 := by
    simpa only [fixedMiddleC, two_pow_sq_eq_four_pow] using hq
  exact fixed_second_part_le hPB fp P S hP (fixedBeta_pos fp) (fixedBeta_le_eighth fp) hq'
    (fixedTail_of_ready fp hready) π t hD hE

/-- **`[X3]` pointwise combined bound (`≤ 12 q / N`)**: `2 (2 q / N) + 2 (4 q / N) = 12 q / N`. -/
theorem fixed_ordered_mass_pt_le (hPB : PortBound) (fp : FixedParams) {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    {q : ℕ} (hP : P.CountLE q q) {β' : ℝ} (hβ0 : 0 < β') (hβ1 : β' ≤ 1 / 8)
    (hq : (q : ℝ) ≤ fixedTailC β' * ((2 : ℝ) ^ k) ^ 2)
    (htail : 16 * ((2 : ℝ) ^ k) ^ 4 * (1 / 4 : ℝ) ^ (fixedSectorBound β' k + 1) ≤ 1)
    (π : Bool) (t : FixedHidden fp k)
    {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1) :
    ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
      (if s < t' then
        ∑ ω' : RestCfg P k (fp.Rows k),
          ‖(Γ P k (fp.Rows k) s t' *ᵥ
            ((psiRegs P k (fp.Rows k)).op1 .ref D₀ *ᵥ
              ((psiRegs P k (fp.Rows k)).op1 (Oreg t') E₀ *ᵥ
                fixedPsi fp P S π t))) ω'‖ ^ 2
       else 0) ≤
      12 * (q : ℝ) / (4 : ℝ) ^ k := by
  set κ := fp.Rows k
  set ℛ := psiRegs P k κ
  set v := fixedPsi fp P S π t
  have h1 := fixed_first_part_le fp P S hP π t hD hE
  have h2 := fixed_second_part_le hPB fp P S hP hβ0 hβ1 hq htail π t hD hE
  have hpt : ∀ s t' : Fin P.L,
      (if s < t' then
        ∑ ω' : RestCfg P k κ,
          ‖(Γ P k κ s t' *ᵥ (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v))) ω'‖ ^ 2
       else 0) ≤
      2 * (if s < t' then
        ∑ ω' : RestCfg P k κ,
          ‖(Γ P k κ s t' *ᵥ (Kt P k κ π 1 t' *ᵥ (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v)))) ω'‖ ^ 2
       else 0) +
      2 * (if s < t' then
        ∑ ω' : RestCfg P k κ,
          ‖(Γ P k κ s t' *ᵥ ((1 - Kt P k κ π 1 t') *ᵥ (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v)))) ω'‖ ^ 2
       else 0) := by
    intro s t'
    split_ifs with hlt
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω' _ => ?_
      set u := ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v)
      have hu : u = Kt P k κ π 1 t' *ᵥ u + (1 - Kt P k κ π 1 t') *ᵥ u := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
      conv_lhs => rw [hu, Matrix.mulVec_add, Pi.add_apply]
      exact LAppFixedWeightsAux.norm_add_sq_le' _ _
    · simp
  calc ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
          (if s < t' then
            ∑ ω' : RestCfg P k κ,
              ‖(Γ P k κ s t' *ᵥ (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v))) ω'‖ ^ 2
           else 0)
      ≤ ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
          (2 * (if s < t' then
              ∑ ω' : RestCfg P k κ,
                ‖(Γ P k κ s t' *ᵥ (Kt P k κ π 1 t' *ᵥ (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v)))) ω'‖ ^ 2
             else 0) +
           2 * (if s < t' then
              ∑ ω' : RestCfg P k κ,
                ‖(Γ P k κ s t' *ᵥ ((1 - Kt P k κ π 1 t') *ᵥ (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v)))) ω'‖ ^ 2
             else 0)) :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t' _ => hpt s t'
    _ = 2 * ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
            (if s < t' then
              ∑ ω' : RestCfg P k κ,
                ‖(Γ P k κ s t' *ᵥ (Kt P k κ π 1 t' *ᵥ (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v)))) ω'‖ ^ 2
             else 0) +
        2 * ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
            (if s < t' then
              ∑ ω' : RestCfg P k κ,
                ‖(Γ P k κ s t' *ᵥ ((1 - Kt P k κ π 1 t') *ᵥ (ℛ.op1 .ref D₀ *ᵥ (ℛ.op1 (Oreg t') E₀ *ᵥ v)))) ω'‖ ^ 2
             else 0) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * (2 * (q : ℝ) / (4 : ℝ) ^ k) + 2 * (4 * (q : ℝ) / (4 : ℝ) ^ k) := by linarith
    _ = 12 * (q : ℝ) / (4 : ℝ) ^ k := by ring

/-- Ready-size specialization of `fixed_ordered_mass_pt_le` at `β' = fixedBeta fp`. -/
theorem fixed_ordered_mass_pt_le_of_ready (hPB : PortBound) (fp : FixedParams) {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (hready : FixedMiddleReady fp (fixedBeta fp) k)
    {q : ℕ} (hP : P.CountLE q q) (hq : (q : ℝ) ≤ fixedMiddleC fp * (4 : ℝ) ^ k)
    (π : Bool) (t : FixedHidden fp k)
    {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1) :
    ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
      (if s < t' then
        ∑ ω' : RestCfg P k (fp.Rows k),
          ‖(Γ P k (fp.Rows k) s t' *ᵥ
            ((psiRegs P k (fp.Rows k)).op1 .ref D₀ *ᵥ
              ((psiRegs P k (fp.Rows k)).op1 (Oreg t') E₀ *ᵥ
                fixedPsi fp P S π t))) ω'‖ ^ 2
       else 0) ≤
      12 * (q : ℝ) / (4 : ℝ) ^ k := by
  have hq' : (q : ℝ) ≤ fixedTailC (fixedBeta fp) * ((2 : ℝ) ^ k) ^ 2 := by
    simpa only [fixedMiddleC, two_pow_sq_eq_four_pow] using hq
  exact fixed_ordered_mass_pt_le hPB fp P S hP (fixedBeta_pos fp) (fixedBeta_le_eighth fp) hq'
    (fixedTail_of_ready fp hready) π t hD hE

/-- **`[X3]` main integrated bound (`≤ 12 q / N`)** for any order `π` and any pointwise
L2-operator contractions `D_op, E_op`. -/
theorem fixed_ordered_mass_le (hPB : PortBound) (fp : FixedParams) {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    {q : ℕ} (hP : P.CountLE q q) {β' : ℝ} (hβ0 : 0 < β') (hβ1 : β' ≤ 1 / 8)
    (hq : (q : ℝ) ≤ fixedTailC β' * ((2 : ℝ) ^ k) ^ 2)
    (htail : 16 * ((2 : ℝ) ^ k) ^ 4 * (1 / 4 : ℝ) ^ (fixedSectorBound β' k + 1) ≤ 1)
    (π : Bool) (D_op E_op : FixedHidden fp k → CMatrix (TC.Dat k))
    (hD : ∀ t, ‖D_op t‖ ≤ 1) (hE : ∀ t, ‖E_op t‖ ≤ 1) :
    ∫ t, ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
      (if s < t' then
        ∑ ω' : RestCfg P k (fp.Rows k),
          ‖(Γ P k (fp.Rows k) s t' *ᵥ
            ((psiRegs P k (fp.Rows k)).op1 .ref (D_op t) *ᵥ
              ((psiRegs P k (fp.Rows k)).op1 (Oreg t') (E_op t) *ᵥ
                fixedPsi fp P S π t))) ω'‖ ^ 2
       else 0) ∂fixedMeasure fp k ≤
      12 * (q : ℝ) / (4 : ℝ) ^ k := by
  set f : FixedHidden fp k → ℝ := fun t =>
    ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
      (if s < t' then
        ∑ ω' : RestCfg P k (fp.Rows k),
          ‖(Γ P k (fp.Rows k) s t' *ᵥ
            ((psiRegs P k (fp.Rows k)).op1 .ref (D_op t) *ᵥ
              ((psiRegs P k (fp.Rows k)).op1 (Oreg t') (E_op t) *ᵥ
                fixedPsi fp P S π t))) ω'‖ ^ 2
       else 0)
  change ∫ t, f t ∂fixedMeasure fp k ≤ _
  by_cases hi : Integrable f (fixedMeasure fp k)
  · calc ∫ t, f t ∂fixedMeasure fp k
        ≤ ∫ _t, (12 * (q : ℝ) / (4 : ℝ) ^ k) ∂fixedMeasure fp k :=
          MeasureTheory.integral_mono hi (integrable_const _) fun t =>
            fixed_ordered_mass_pt_le hPB fp P S hP hβ0 hβ1 hq htail π t (hD t) (hE t)
      _ = 12 * (q : ℝ) / (4 : ℝ) ^ k := by simp
  · rw [MeasureTheory.integral_undef hi]
    positivity

/-- **`[X3]` ready-size integrated bound (`≤ 12 q / N`)** — directly paired with
`fixed_ordered_mass_of_ready` in `LAppFixedBound` (`[X4]`). -/
theorem fixed_ordered_mass_le_of_ready (hPB : PortBound) (fp : FixedParams) {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (hready : FixedMiddleReady fp (fixedBeta fp) k)
    {q : ℕ} (hP : P.CountLE q q) (hq : (q : ℝ) ≤ fixedMiddleC fp * (4 : ℝ) ^ k)
    (π : Bool) (D_op E_op : FixedHidden fp k → CMatrix (TC.Dat k))
    (hD : ∀ t, ‖D_op t‖ ≤ 1) (hE : ∀ t, ‖E_op t‖ ≤ 1) :
    ∫ t, ∑ s ∈ slotSet P (!π), ∑ t' ∈ slotSet P π,
      (if s < t' then
        ∑ ω' : RestCfg P k (fp.Rows k),
          ‖(Γ P k (fp.Rows k) s t' *ᵥ
            ((psiRegs P k (fp.Rows k)).op1 .ref (D_op t) *ᵥ
              ((psiRegs P k (fp.Rows k)).op1 (Oreg t') (E_op t) *ᵥ
                fixedPsi fp P S π t))) ω'‖ ^ 2
       else 0) ∂fixedMeasure fp k ≤
      12 * (q : ℝ) / (4 : ℝ) ^ k := by
  have hq' : (q : ℝ) ≤ fixedTailC (fixedBeta fp) * ((2 : ℝ) ^ k) ^ 2 := by
    simpa only [fixedMiddleC, two_pow_sq_eq_four_pow] using hq
  exact fixed_ordered_mass_le hPB fp P S hP (fixedBeta_pos fp) (fixedBeta_le_eighth fp) hq'
    (fixedTail_of_ready fp hready) π D_op E_op hD hE

end WeightBounds

end
end Indefinite.LApp
