import Indefinite.LCMarks

/-!
# Regime 2: bias operators on the environment and commuting the bias out (`LCSlopeA`)

First part of `LCSlope` (LC C38–C39, LApp `[H4]`–`[H5]`), split off by the size rule of
Tier C outline 3.2.  Consumers import `LCSlope` (which imports this file); this file
depends only on `LCMarks`.

**Paper.**  Appendix B, `sec:follow` (`sections/force.tex`): "To implement the bias it suffices to
act on the two environment registers with `√(I + τ x_s H_{u_s} Y_{v_s}ᵀ)` before tracing it out.
Thus the slope inserts `x_s H_{u_s} Y_{v_s}ᵀ`"; only marks introduce dependence on `τ`, and each
contributes linearly.

**Plan.**  Tier C outline Part 5.3, row `LCSlope` (deps `LCMarks`, `LCBernstein`; LC
C38–C39, LApp `[H4]`, `[H5]`; "split by mark count (FL-9)"), 3.2 (split rule), P33.
lower-bound outline C38.1–C38.3 (commuting the bias `Q(τ) = ∏_s Q_s(τ)` out of the purified
run, expanding `Q(τ)² = ∏_s (1 + τ X̃_s)`, vanishing of `1[𝒦 ≤ K₀] ∏_{s ∈ T} X̃_s` for `|T| > K₀`),
and §5.4 entry `LCSlope` (`bias_commute`).  lower-bound appendix outline `[H4]`(1), FL27.

## Contents

* Single-register operators on `Option (Lab2 k ⊕ Lab2 k)`:
  * `biasReg τ H Y`: `biasOp τ H Y` on `A`'s labels `some (inl _)`, the identity on `B`'s labels
    `some (inr _)` and on the blank register `none` (`biasReg_zero`, `biasReg_isHermitian`,
    `biasReg_mul_self : Q_τ² = 1 + τ X_reg` for `τ ∈ [-1, 1]`);
  * `markXReg H Y`: `markX H Y` on `some (inl _)`, `0` elsewhere (`markXReg_isHermitian`,
    `markXReg_mul_self`);
  * mark-status preservation (`isMarkReg_eq_of_biasReg_ne_zero`, `isMarkReg_of_markXReg_ne_zero`).
* Product operators across the environment registers:
  * `envProd R L A` on `R × TC.Env L Lab`: diagonal on `R` and tensor product `∏_j A j` on the
    registers (`envProd_one`, `envProd_mul`, `envProd_conjTranspose`, `envProd_one_add_smul`,
    `suppLT_envProd`, `commute_markLow_envProd`, `commute_markTail_envProd`,
    `commute_outRefOp_lift_envProd`).
* The multi-register bias and mark-insertion operators on `R × TC.Env L (Lab2 k ⊕ Lab2 k)`:
  * `biasAt R L k τ H Y j` (`Q_j(τ)` at slot `j`), `biasPrefix R L k τ H Y t` (`∏_{j < t} Q_j`),
    `biasAll R L k τ H Y` (`Q(τ) = ∏_j Q_j`);
  * `markXAt R L k H Y s` (`X̃_s = Π^mark_s X_s`), `markXProd R L k H Y T` (`∏_{j ∈ T} X̃_j`);
  * `biasAll_zero`, `biasAll_isHermitian`, `biasAll_mul_self` (C38.2:
    `Q(τ)² = ∑_T τ^{|T|} ∏_{j ∈ T} X̃_j` for `τ ∈ [-1, 1]`), `markXProd_empty`,
    `markXProd_singleton`, `markXAt_isHermitian`, `markXAt_conjTranspose_mul_self`
    (`X̃_sᴴ X̃_s = Π^mark_s`), `markLow_mul_markXProd_of_lt` (degree bound:
    `1[𝒦 ≤ K₀] ∏_{j ∈ T} X̃_j = 0` when `K₀ < |T|`), and the commutations with `markLow`,
    `markTail` and `outRefOp`.
* **C38.1**: `slotOp_boxA2_bias`, **`bias_commute`** (`v(τ) = (1 ⊗ Q(τ)) v(0)` for every
  protocol, input, `p, τ, H, Y, θ`) and `markW_bias_commute` (`w_first(τ) = (1 ⊗ Q(τ)) w_first(0)`).
* Vanishing at `B`-slots and vector-norm bounds (for C38.3 and C38.5 in `LCSlope`):
  * `lift_markXAt_mulVec_final_eq_zero_of_pattern_true` (`X̃_s v = 0` at every `B`-slot `s`);
  * `norm_outRefOp_mulVec_le` (`‖(O ⊗ 1) u‖² ≤ ‖O‖² ‖u‖²`);
  * `norm_lift_markXAt_mulVec_le` (`‖X̃_s u‖² ≤ ‖u‖²`).

## Conventions

* As in `LCMarks`, `LCHistory` and `LCPurified`: vectors are functions `Ω → ℂ`, inner products
  `star v ⬝ᵥ w`, squared norms `∑ ω, ‖v ω‖ ^ 2`; matrix norms are L2 operator norms
  (`Matrix.Norms.L2Operator`).
* The bias operators `biasAt`, `biasPrefix`, `biasAll` and the insertions `markXAt`, `markXProd`
  live on the coefficient space `R × TC.Env L (Lab2 k ⊕ Lab2 k)` and act on the purified output
  via `lift P` (and on the run space via `liftRun P`).
* Because `biasReg` acts as `biasOp` on `some (inl _)` (`A`'s labels) and as the identity on
  `some (inr _)` (`B`'s labels) and `none`, it acts on every slot uniformly without referencing
  `P.pattern`; on `B`-slots `final` carries only `some (inr _)` labels, so `markXAt s` vanishes
  on `final` there (`lift_markXAt_mulVec_final_eq_zero_of_pattern_true`).

## Proof route

* `SingleReg`: entrywise case splits on `Option (Lab2 k ⊕ Lab2 k)` (`none`, `some (inl _)`,
  `some (inr _)`), reducing to `biasOp_zero`, `biasOp_isHermitian`, `biasOp_mul_self`,
  `markX_isHermitian`, `markX_mul_self` (`LCFamily2A`).  For `isMarkReg_eq_of_biasReg_ne_zero`
  and `isMarkReg_of_markXReg_ne_zero`: `biasOp` is `(1 - markProj) + α markProj + β markX`, and
  `markX` is nonzero only between two `.mark` labels.
* `envProd_one`: `Matrix.one_apply`, `Prod.ext_iff`, `Fintype.prod_ite_zero` (or `Finset.prod_eq_one`
  / `Finset.prod_eq_zero`).
* `envProd_mul`: entrywise; `Fintype.sum_prod_type`, `Finset.sum_ite_eq`, then
  `Fintype.prod_sum` turns `∑ κ'', ∏ j, A j (κ j) (κ'' j) * B j (κ'' j) (κ' j)` into
  `∏ j, ∑ c'', A j (κ j) c'' * B j c'' (κ' j)`.
* `envProd_conjTranspose`: `Matrix.conjTranspose_apply`, `star_prod`, `eq_comm`.
* `envProd_one_add_smul`: entrywise; on `p.1 = q.1`, apply `Finset.prod_add` to
  `∏ j : Fin L, ((1 : CMatrix _) (κ j) (κ' j) + c * B j (κ j) (κ' j))` (using
  `Finset.powerset_univ`), pull `c ^ T.card` out of `∏ j ∈ T`, and combine the `T` and `univ \ T`
  products into `∏ j, (if j ∈ T then B j else 1) (κ j) (κ' j)`.
* `suppLT_envProd`: entrywise from `SuppLT`, `cutEnv_apply`; for `j ≥ t`, `A j = 1` forces
  `κ j = κ' j`, and for `j < t`, `cutEnv t κ j = κ j`.
* `commute_markLow_envProd`, `commute_markTail_envProd`: entrywise (`Matrix.diagonal_mul`,
  `Matrix.mul_diagonal`).  If `∏ j, A j (κ j) (κ' j) ≠ 0`, every factor is nonzero, so
  `isMarkReg (κ j) = isMarkReg (κ' j)` for all `j`, hence `markNum κ = markNum κ'`
  (`Finset.filter_congr`).
* `commute_outRefOp_lift_envProd`: entrywise (`Matrix.mul_apply`, `outRefOp_apply`, `lift_apply`,
  `envProd_apply`, `Fintype.sum_prod_type`, `Finset.sum_ite_eq`); both products equal
  `if ω.1.2 = ω'.1.2 then O (ω.1.1, ω.2.1) (ω'.1.1, ω'.2.1) * ∏ j, A j (ω.2.2 j) (ω'.2.2 j) else 0`.
* `markXAt_conjTranspose_mul_self`: `envProd_conjTranspose`, `envProd_mul`, `markXReg_isHermitian`,
  `markXReg_mul_self`, then compare entrywise with `markProjAt` (`Matrix.diagonal_apply`,
  `Finset.prod_ite_eq` or split `j = s` vs `j ≠ s`).
* `markLow_mul_markXProd_of_lt`: entrywise (`Matrix.diagonal_mul`); if `markXProd T p q ≠ 0`, then
  every `j ∈ T` has `markXReg H Y (p.2 j) (q.2 j) ≠ 0`, so `isMarkReg (p.2 j) = true`
  (`isMarkReg_of_markXReg_ne_zero`), giving `T.card ≤ markNum p.2` (`card_le_markNum`), contradicting
  `markNum p.2 ≤ K₀ < T.card`.
* `slotOp_boxA2_bias`: entrywise (`Matrix.mul_apply`, `liftRun_apply`, `envProd_apply`,
  `slotOp_apply`, `Fintype.sum_prod_type`).  At `j`, `biasAt j` fixes all coordinates except
  register `j`, where `Function.update_self` / `Function.update_of_ne` turn the sum into a sum over
  `c'' : Option (Lab2 k ⊕ Lab2 k)`; case on `P.pattern j` (`TC.Protocol.slotKraus`,
  `TC.Protocol.boxKraus`), using `krausOf_boxA2` and `boxA2_tau_zero` (`TC.krausOf_stine`) for
  `P.pattern j = false`, and `biasReg` = identity on `some (inr _)` for `P.pattern j = true`.
* **`bias_commute`**: prove `history P (boxA2 S p τ H Y θ) (boxB2 S θ) ψ t =
  liftRun P (biasPrefix R P.L k τ H Y t) *ᵥ history P (boxA2 S p 0 H Y θ) (boxB2 S θ) ψ t` by
  induction on `t ≤ P.L`.  Base `t = 0`: `biasPrefix 0 = 1`, `liftRun_one`.  Step `t < P.L`:
  `history_succ`, IH, `slotOp_boxA2_bias`, `liftRun_mul_slotOp` (using `suppLT_envProd` for
  `biasPrefix t`), `midOp_mul_liftRun`, `liftRun_mul` and `biasAt ⟨t, ht⟩ * biasPrefix t =
  biasPrefix (t + 1)` (`envProd_mul`).  At `t = P.L`: `biasPrefix P.L = biasAll`, `final_def` and
  `postOp_mul_liftRun`.
* `lift_markXAt_mulVec_final_eq_zero_of_pattern_true`: `funext ω`, expand `lift P (markXAt s) *ᵥ
  final ...`; nonzero entries of `markXAt s` require `ω'.2.2 s = some (Sum.inl (.mark _ _ _))`,
  while at a `B`-slot (`P.pattern s = true`), `final_apply_some` / `final_apply_of_eq_none` give
  `final ... ω' = 0` (`TC.Protocol.kraus`, `TC.Protocol.boxKraus_true_inl`).
* `norm_outRefOp_mulVec_le`: regroup `∑ ω` by `(z, κ) : P.Junk × TC.Env P.L (LA ⊕ LB)`; on each
  fibre `(outRefOp O *ᵥ u) ((o, z), r, κ) = (O *ᵥ u_{z,κ}) (o, r)`, apply
  `Matrix.l2_opNorm_mulVec` squared (`EuclideanSpace.norm_sq_eq`), sum over `(z, κ)`.
* `norm_lift_markXAt_mulVec_le`: `LCPurifiedAux.star_dotProduct_self`, `Matrix.star_mulVec`,
  `Matrix.dotProduct_mulVec`, `Matrix.vecMul_vecMul`, `lift_conjTranspose`, `lift_mul`,
  `markXAt_conjTranspose_mul_self`; `markProjAt` is a 0-1 diagonal matrix.

Private helpers go in the namespace `Indefinite.LC.LCSlopeAAux`.
-/

set_option autoImplicit false

open scoped Kronecker Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.LC

noncomputable section

/-! ### Single-register bias and mark-insertion operators -/

section SingleReg

variable {k : ℕ}

/-- The bias operator `Q_τ` on one environment register `Option (Lab2 k ⊕ Lab2 k)`:
`biasOp τ H Y` on `A`'s labels `some (inl _)`, the identity on `B`'s labels `some (inr _)` and
on the blank register `none`, zero between different sectors. -/
def biasReg (τ : ℝ) (H Y : PIdx k) : CMatrix (Option (Lab2 k ⊕ Lab2 k)) :=
  Matrix.of fun c c' =>
    match c, c' with
    | some (Sum.inl l), some (Sum.inl l') => biasOp τ H Y l l'
    | some (Sum.inr l), some (Sum.inr l') => if l = l' then 1 else 0
    | none, none => 1
    | _, _ => 0

/-- The mark observable `X̃ = Π^mark X` on one environment register `Option (Lab2 k ⊕ Lab2 k)`:
`markX H Y` on `A`'s labels `some (inl _)` (supported on `A`'s marks), zero elsewhere. -/
def markXReg (H Y : PIdx k) : CMatrix (Option (Lab2 k ⊕ Lab2 k)) :=
  Matrix.of fun c c' =>
    match c, c' with
    | some (Sum.inl l), some (Sum.inl l') => markX H Y l l'
    | _, _ => 0

/-- At zero bias `biasReg` is the identity. -/
theorem biasReg_zero (H Y : PIdx k) : biasReg 0 H Y = 1 := by
  ext c c'
  rcases c with _ | (l | l) <;> rcases c' with _ | (l' | l') <;>
    simp [biasReg, biasOp_zero, Matrix.one_apply]

theorem biasReg_isHermitian (τ : ℝ) (H Y : PIdx k) : (biasReg τ H Y).IsHermitian := by
  ext c c'
  simp only [Matrix.conjTranspose_apply, biasReg, Matrix.of_apply]
  rcases c with _ | (l | l) <;> rcases c' with _ | (l' | l') <;> simp
  · simpa [Matrix.conjTranspose_apply] using
      congr_fun (congr_fun (biasOp_isHermitian τ H Y).eq l) l'
  · by_cases h : l' = l
    · subst h; simp
    · simp [h, Ne.symm h]

theorem markXReg_isHermitian (H Y : PIdx k) : (markXReg H Y).IsHermitian := by
  ext c c'
  simp only [Matrix.conjTranspose_apply, markXReg, Matrix.of_apply]
  rcases c with _ | (l | l) <;> rcases c' with _ | (l' | l') <;> simp
  simpa [Matrix.conjTranspose_apply] using
    congr_fun (congr_fun (markX_isHermitian H Y).eq l) l'

/-- `Q_τ² = 1 + τ X̃` on one environment register for `τ ∈ [-1, 1]` (C38.2). -/
theorem biasReg_mul_self {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : PIdx k) :
    biasReg τ H Y * biasReg τ H Y = 1 + (τ : ℂ) • markXReg H Y := by
  ext c c'
  rw [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_sum_type]
  rcases c with _ | (l | l) <;> rcases c' with _ | (l' | l') <;>
    simp [biasReg, markXReg, Matrix.one_apply, Matrix.add_apply]
  · simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.add_apply]
      using congr_fun (congr_fun (biasOp_mul_self hτ H Y) l) l'

/-- `X̃² = Π^mark` on one environment register. -/
theorem markXReg_mul_self (H Y : PIdx k) :
    markXReg H Y * markXReg H Y =
      Matrix.diagonal fun c : Option (Lab2 k ⊕ Lab2 k) => if isMarkReg c = true then 1 else 0 := by
  ext c c'
  rw [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_sum_type]
  rcases c with _ | (l | l) <;> rcases c' with _ | (l' | l') <;>
    simp [markXReg, Matrix.diagonal_apply, isMarkReg]
  simpa [Matrix.mul_apply, markProj, Matrix.diagonal_apply] using
    congr_fun (congr_fun (markX_mul_self H Y) l) l'

/-- `biasReg` preserves the mark status of a register (so `biasAll` preserves `𝒦`). -/
theorem isMarkReg_eq_of_biasReg_ne_zero {τ : ℝ} {H Y : PIdx k}
    {c c' : Option (Lab2 k ⊕ Lab2 k)} (h : biasReg τ H Y c c' ≠ 0) :
    isMarkReg c = isMarkReg c' := by
  rcases c with _ | (l | l) <;> rcases c' with _ | (l' | l')
  · rfl
  · simp [biasReg] at h
  · simp [biasReg] at h
  · simp [biasReg] at h
  · simp only [biasReg, Matrix.of_apply] at h
    cases l with
    | ord f u v =>
      cases l' with
      | ord f' u' v' =>
        simp only [isMarkReg, Lab2.isMark]
      | mark f' u' v' => simp [biasOp, markProj, markX, Lab2.isMark] at h
      | bot => simp [biasOp, markProj, markX, Lab2.isMark] at h
      | unused => simp [biasOp, markProj, markX, Lab2.isMark] at h
    | mark f u v =>
      cases l' with
      | mark f' u' v' =>
        simp only [isMarkReg, Lab2.isMark]
      | ord f' u' v' => simp [biasOp, markProj, markX, Lab2.isMark] at h
      | bot => simp [biasOp, markProj, markX, Lab2.isMark] at h
      | unused => simp [biasOp, markProj, markX, Lab2.isMark] at h
    | bot =>
      cases l' <;> simp [isMarkReg, biasOp, markProj, markX, Lab2.isMark] at h ⊢
    | unused =>
      cases l' <;> simp [isMarkReg, biasOp, markProj, markX, Lab2.isMark] at h ⊢
  · simp [biasReg] at h
  · simp [biasReg] at h
  · simp [biasReg] at h
  · rfl

/-- `markXReg` is supported on mark registers on both sides. -/
theorem isMarkReg_of_markXReg_ne_zero {H Y : PIdx k} {c c' : Option (Lab2 k ⊕ Lab2 k)}
    (h : markXReg H Y c c' ≠ 0) : isMarkReg c = true ∧ isMarkReg c' = true := by
  rcases c with _ | (l | l) <;> rcases c' with _ | (l' | l')
  · simp [markXReg] at h
  · simp [markXReg] at h
  · simp [markXReg] at h
  · simp [markXReg] at h
  · simp only [markXReg, Matrix.of_apply] at h
    cases l <;> cases l' <;> simp_all [isMarkReg, Lab2.isMark, markX]
  · simp [markXReg] at h
  · simp [markXReg] at h
  · simp [markXReg] at h
  · simp [markXReg] at h

end SingleReg

/-! ### Product operators across the environment registers -/

section EnvProd

variable (R : Type) [DecidableEq R] (L : ℕ)

/-- Tensor product of single-register operators `A j` across the `L` environment registers of
`R × TC.Env L Lab`, with the identity on the reference `R`. -/
def envProd {Lab : Type} (A : Fin L → CMatrix (Option Lab)) : CMatrix (R × TC.Env L Lab) :=
  Matrix.of fun p q => if p.1 = q.1 then ∏ j : Fin L, A j (p.2 j) (q.2 j) else 0

theorem envProd_apply {Lab : Type} (A : Fin L → CMatrix (Option Lab))
    (p q : R × TC.Env L Lab) :
    envProd R L A p q = if p.1 = q.1 then ∏ j : Fin L, A j (p.2 j) (q.2 j) else 0 :=
  rfl

theorem envProd_one {Lab : Type} [DecidableEq Lab] :
    envProd R L (fun _ : Fin L => (1 : CMatrix (Option Lab))) = 1 := by
  ext ⟨r, κ⟩ ⟨r', κ'⟩
  simp only [envProd_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hr : r = r'
  · subst hr
    simp only [true_and, ↓reduceIte]
    rw [Fintype.prod_boole]
    by_cases hκ : κ = κ'
    · subst hκ; simp
    · rw [if_neg hκ, if_neg fun hall => hκ (funext hall)]
  · simp [hr]

theorem envProd_mul [Fintype R] {Lab : Type} [Fintype Lab]
    (A B : Fin L → CMatrix (Option Lab)) :
    envProd R L A * envProd R L B = envProd R L fun j => A j * B j := by
  ext ⟨r, κ⟩ ⟨r', κ'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, envProd_apply]
  by_cases hr : r = r'
  · subst hr
    rw [if_pos rfl, Finset.sum_eq_single r]
    · simp only [↓reduceIte]
      rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun κ'' _ => by rw [Finset.prod_mul_distrib]
    · intro r'' _ hr''
      exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr'']
    · intro h; exact absurd (Finset.mem_univ r) h
  · rw [if_neg hr]
    refine Finset.sum_eq_zero fun r'' _ => Finset.sum_eq_zero fun κ'' _ => ?_
    by_cases h1 : r = r''
    · subst h1; simp [hr]
    · simp [h1]

theorem envProd_conjTranspose {Lab : Type} (A : Fin L → CMatrix (Option Lab)) :
    (envProd R L A)ᴴ = envProd R L fun j => (A j)ᴴ := by
  ext ⟨r, κ⟩ ⟨r', κ'⟩
  simp only [Matrix.conjTranspose_apply, envProd_apply]
  by_cases hr : r = r'
  · subst hr; simp [star_prod]
  · simp [hr, Ne.symm hr]

/-- Product expansion: `∏_j (1 + c B_j) = ∑_T c^{|T|} ∏_{j ∈ T} B_j` (C38.2). -/
theorem envProd_one_add_smul {Lab : Type} [DecidableEq Lab] (c : ℂ)
    (B : Fin L → CMatrix (Option Lab)) :
    envProd R L (fun j => 1 + c • B j) =
      ∑ T : Finset (Fin L), c ^ T.card • envProd R L fun j => if j ∈ T then B j else 1 := by
  ext ⟨r, κ⟩ ⟨r', κ'⟩
  rw [envProd_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, envProd_apply]
  by_cases hr : r = r'
  · subst hr
    simp only [↓reduceIte]
    have hprod : ∏ j : Fin L, (1 + c • B j) (κ j) (κ' j) =
        ∏ j : Fin L, (c * B j (κ j) (κ' j) + (1 : CMatrix (Option Lab)) (κ j) (κ' j)) :=
      Finset.prod_congr rfl fun j _ => by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_comm]
    rw [hprod, Finset.prod_add]
    rw [show (Finset.univ : Finset (Finset (Fin L))) = (Finset.univ : Finset (Fin L)).powerset by
      ext T; simp]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
    congr 1
    symm
    calc ∏ x : Fin L, (if x ∈ T then B x else 1) (κ x) (κ' x)
        = ∏ x : Fin L, if x ∈ T then B x (κ x) (κ' x) else (1 : CMatrix (Option Lab)) (κ x) (κ' x) :=
          Finset.prod_congr rfl fun x _ => by split_ifs <;> rfl
      _ = (∏ x ∈ Finset.univ.filter (· ∈ T), B x (κ x) (κ' x)) *
            ∏ x ∈ Finset.univ.filter (· ∉ T), (1 : CMatrix (Option Lab)) (κ x) (κ' x) :=
          Finset.prod_ite _ _
      _ = (∏ x ∈ T, B x (κ x) (κ' x)) *
            ∏ i ∈ Finset.univ \ T, (1 : CMatrix (Option Lab)) (κ i) (κ' i) := by
          congr 1
          · congr 1; ext j; simp
          · congr 1; ext j; simp
  · simp [hr]

/-- If `A j = 1` for all `j ≥ t`, then `envProd R L A` is supported before `t` (`SuppLT t`). -/
theorem suppLT_envProd {Lab : Type} [DecidableEq Lab] {t : ℕ}
    {A : Fin L → CMatrix (Option Lab)} (hA : ∀ j : Fin L, t ≤ (j : ℕ) → A j = 1) :
    SuppLT t (envProd R L A) := by
  intro r r' κ κ'
  simp only [envProd_apply]
  by_cases hr : r = r'
  · subst hr
    simp only [↓reduceIte]
    by_cases hκ : ∀ j : Fin L, t ≤ (j : ℕ) → κ j = κ' j
    · rw [if_pos hκ]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [cutEnv_apply]
      split_ifs with hj
      · rfl
      · simp [hA j (not_lt.mp hj), hκ j (not_lt.mp hj)]
    · rw [if_neg hκ]
      push Not at hκ
      obtain ⟨j, hj, hne⟩ := hκ
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hA j hj, Matrix.one_apply_ne hne])
  · simp [hr]

namespace LCSlopeAAux

private theorem markNum_eq_of_envProd_ne_zero {R : Type} [DecidableEq R] {L k : ℕ}
    {A : Fin L → CMatrix (Option (Lab2 k ⊕ Lab2 k))}
    (hA : ∀ j c c', A j c c' ≠ 0 → isMarkReg c = isMarkReg c')
    {p q : R × TC.Env L (Lab2 k ⊕ Lab2 k)} (h : envProd R L A p q ≠ 0) :
    markNum p.2 = markNum q.2 := by
  rw [envProd_apply] at h
  split_ifs at h with hr
  · have hall : ∀ j : Fin L, isMarkReg (p.2 j) = isMarkReg (q.2 j) := fun j =>
      hA j _ _ fun h0 => h (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    simp only [markNum]
    congr 1
    exact Finset.filter_congr fun j _ => by rw [hall j]
  · exact absurd rfl h

end LCSlopeAAux

/-- Any product of single-register operators that preserve `isMarkReg` commutes with
`1[𝒦 ≤ K₀]`. -/
theorem commute_markLow_envProd [Fintype R] {k : ℕ}
    {A : Fin L → CMatrix (Option (Lab2 k ⊕ Lab2 k))}
    (hA : ∀ j c c', A j c c' ≠ 0 → isMarkReg c = isMarkReg c') (K₀ : ℕ) :
    Commute (markLow R L k K₀) (envProd R L A) := by
  show markLow R L k K₀ * envProd R L A = envProd R L A * markLow R L k K₀
  ext p q
  rw [markLow, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h0 : envProd R L A p q = 0
  · simp [h0]
  · rw [LCSlopeAAux.markNum_eq_of_envProd_ne_zero hA h0]
    split_ifs <;> simp

/-- Any product of single-register operators that preserve `isMarkReg` commutes with
`1[𝒦 > K₀]`. -/
theorem commute_markTail_envProd [Fintype R] {k : ℕ}
    {A : Fin L → CMatrix (Option (Lab2 k ⊕ Lab2 k))}
    (hA : ∀ j c c', A j c c' ≠ 0 → isMarkReg c = isMarkReg c') (K₀ : ℕ) :
    Commute (markTail R L k K₀) (envProd R L A) := by
  show markTail R L k K₀ * envProd R L A = envProd R L A * markTail R L k K₀
  ext p q
  rw [markTail, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h0 : envProd R L A p q = 0
  · simp [h0]
  · rw [LCSlopeAAux.markNum_eq_of_envProd_ne_zero hA h0]
    split_ifs <;> simp

variable {R L}

/-- Any output-reference operator commutes with the lift of any environment product operator
(which acts on the environment registers only). -/
theorem commute_outRefOp_lift_envProd {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) [Fintype R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (O : CMatrix (Out × R)) (A : Fin P.L → CMatrix (Option (LA ⊕ LB))) :
    Commute (outRefOp P LA LB O) (lift P (envProd R P.L A)) := by
  show outRefOp P LA LB O * lift P (envProd R P.L A) =
    lift P (envProd R P.L A) * outRefOp P LA LB O
  ext ⟨⟨o, z⟩, r, κ⟩ ⟨⟨o', z'⟩, r', κ'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, outRefOp_apply, lift_apply, envProd_apply,
    Prod.mk.injEq]
  have hLHS : ∑ o'' : Out, ∑ z'' : P.Junk, ∑ r'' : R, ∑ κ'' : TC.Env P.L (LA ⊕ LB),
      (if z = z'' ∧ κ = κ'' then O (o, r) (o'', r'') else 0) *
      (if o'' = o' ∧ z'' = z' then if r'' = r' then ∏ j, A j (κ'' j) (κ' j) else 0 else 0) =
      if z = z' then O (o, r) (o', r') * ∏ j, A j (κ j) (κ' j) else 0 := by
    rw [Finset.sum_eq_single o']
    · rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single r']
        · rw [Finset.sum_eq_single κ]
          · by_cases hz : z = z' <;> simp [hz]
          · intro κ'' _ hκ''; simp [Ne.symm hκ'']
          · intro h; exact absurd (Finset.mem_univ κ) h
        · intro r'' _ hr''; exact Finset.sum_eq_zero fun _ _ => by simp [hr'']
        · intro h; exact absurd (Finset.mem_univ r') h
      · intro z'' _ hz''; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Ne.symm hz'']
      · intro h; exact absurd (Finset.mem_univ z) h
    · intro o'' _ ho''; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [ho'']
    · intro h; exact absurd (Finset.mem_univ o') h
  have hRHS : ∑ o'' : Out, ∑ z'' : P.Junk, ∑ r'' : R, ∑ κ'' : TC.Env P.L (LA ⊕ LB),
      (if o = o'' ∧ z = z'' then if r = r'' then ∏ j, A j (κ j) (κ'' j) else 0 else 0) *
      (if z'' = z' ∧ κ'' = κ' then O (o'', r'') (o', r') else 0) =
      if z = z' then (∏ j, A j (κ j) (κ' j)) * O (o, r) (o', r') else 0 := by
    rw [Finset.sum_eq_single o]
    · rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single κ']
          · by_cases hz : z = z' <;> simp [hz]
          · intro κ'' _ hκ''; simp [hκ'']
          · intro h; exact absurd (Finset.mem_univ κ') h
        · intro r'' _ hr''; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr'']
        · intro h; exact absurd (Finset.mem_univ r) h
      · intro z'' _ hz''; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Ne.symm hz'']
      · intro h; exact absurd (Finset.mem_univ z) h
    · intro o'' _ ho''; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ho'']
    · intro h; exact absurd (Finset.mem_univ o) h
  rw [hLHS, hRHS]
  by_cases hz : z = z' <;> simp [hz, mul_comm]

end EnvProd

/-! ### Multi-register bias and mark-insertion operators (C38.1–C38.3) -/

section BiasOps

variable (R : Type) [DecidableEq R] (L k : ℕ)

/-- `Q_j(τ)`: the bias operator at register `j`, identity on all other registers. -/
def biasAt (τ : ℝ) (H Y : PIdx k) (j : Fin L) : CMatrix (R × TC.Env L (Lab2 k ⊕ Lab2 k)) :=
  envProd R L fun i => if i = j then biasReg τ H Y else 1

/-- `∏_{j < t} Q_j(τ)`: the bias operator on the first `t` environment registers (the invariant
of the induction proving `bias_commute`). -/
def biasPrefix (τ : ℝ) (H Y : PIdx k) (t : ℕ) : CMatrix (R × TC.Env L (Lab2 k ⊕ Lab2 k)) :=
  envProd R L fun i => if (i : ℕ) < t then biasReg τ H Y else 1

/-- **`Q(τ) = ∏_j Q_j(τ)`** (C38.1): the bias operator on all environment registers. -/
def biasAll (τ : ℝ) (H Y : PIdx k) : CMatrix (R × TC.Env L (Lab2 k ⊕ Lab2 k)) :=
  envProd R L fun _ => biasReg τ H Y

/-- **`X̃_s = Π^mark_s X_s`** (C38.2): the mark observable `x̂_s H_{u_s} Y_{v_s}ᵀ` on register `s`
(supported on `A`'s marks), identity on all other registers. -/
def markXAt (H Y : PIdx k) (s : Fin L) : CMatrix (R × TC.Env L (Lab2 k ⊕ Lab2 k)) :=
  envProd R L fun i => if i = s then markXReg H Y else 1

/-- `∏_{j ∈ T} X̃_j`: the product of the mark observables at the slots `j ∈ T`. -/
def markXProd (H Y : PIdx k) (T : Finset (Fin L)) : CMatrix (R × TC.Env L (Lab2 k ⊕ Lab2 k)) :=
  envProd R L fun i => if i ∈ T then markXReg H Y else 1

theorem biasAll_zero (H Y : PIdx k) : biasAll R L k 0 H Y = 1 := by
  simp only [biasAll, biasReg_zero, envProd_one]

theorem biasAll_isHermitian (τ : ℝ) (H Y : PIdx k) : (biasAll R L k τ H Y).IsHermitian := by
  show (biasAll R L k τ H Y)ᴴ = biasAll R L k τ H Y
  rw [biasAll, envProd_conjTranspose]
  congr 1
  funext _
  exact (biasReg_isHermitian τ H Y).eq

theorem markXProd_empty (H Y : PIdx k) : markXProd R L k H Y ∅ = 1 := by
  simp only [markXProd, Finset.notMem_empty, if_false, envProd_one]

theorem markXProd_singleton (H Y : PIdx k) (s : Fin L) :
    markXProd R L k H Y {s} = markXAt R L k H Y s := by
  simp only [markXProd, markXAt, Finset.mem_singleton]

theorem markXAt_isHermitian (H Y : PIdx k) (s : Fin L) : (markXAt R L k H Y s).IsHermitian := by
  show (markXAt R L k H Y s)ᴴ = markXAt R L k H Y s
  rw [markXAt, envProd_conjTranspose]
  congr 1
  funext i
  split_ifs
  · exact (markXReg_isHermitian H Y).eq
  · exact Matrix.conjTranspose_one

variable [Fintype R]

/-- **C38.2**: `Q(τ)² = ∑_T τ^{|T|} ∏_{j ∈ T} X̃_j` for `τ ∈ [-1, 1]`. -/
theorem biasAll_mul_self {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : PIdx k) :
    biasAll R L k τ H Y * biasAll R L k τ H Y =
      ∑ T : Finset (Fin L), (τ : ℂ) ^ T.card • markXProd R L k H Y T := by
  rw [biasAll, envProd_mul]
  simp only [biasReg_mul_self hτ]
  exact envProd_one_add_smul R L (τ : ℂ) fun _ => markXReg H Y

/-- `X̃_sᴴ X̃_s = Π^mark_s`. -/
theorem markXAt_conjTranspose_mul_self (H Y : PIdx k) (s : Fin L) :
    (markXAt R L k H Y s)ᴴ * markXAt R L k H Y s = markProjAt R L k s := by
  rw [markXAt, envProd_conjTranspose, envProd_mul]
  ext ⟨r, κ⟩ ⟨r', κ'⟩
  rw [envProd_apply, markProjAt, Matrix.diagonal_apply]
  by_cases hr : r = r'
  · subst hr
    simp only [↓reduceIte, Prod.mk.injEq, true_and]
    by_cases hκ : κ = κ'
    · subst hκ
      rw [if_pos rfl, Finset.prod_eq_single s]
      · simp only [↓reduceIte, (markXReg_isHermitian H Y).eq, markXReg_mul_self,
          Matrix.diagonal_apply]
      · intro j _ hj; simp [hj]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    · rw [if_neg hκ]
      have ⟨j, hj⟩ : ∃ j, κ j ≠ κ' j := by
        by_contra hall; push Not at hall; exact hκ (funext hall)
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      by_cases hjs : j = s
      · subst hjs
        simp only [↓reduceIte, (markXReg_isHermitian H Y).eq, markXReg_mul_self,
          Matrix.diagonal_apply, if_neg hj]
      · simp [hjs, Matrix.one_apply_ne hj]
  · simp [hr]

/-- **Degree bound on `𝒦 ≤ K₀`** (C38.3): every monomial of degree `|T| > K₀` vanishes after
projecting onto `𝒦 ≤ K₀`. -/
theorem markLow_mul_markXProd_of_lt (H Y : PIdx k) {K₀ : ℕ} {T : Finset (Fin L)}
    (hT : K₀ < T.card) : markLow R L k K₀ * markXProd R L k H Y T = 0 := by
  ext p q
  rw [markLow, Matrix.diagonal_mul, Matrix.zero_apply]
  split_ifs with hp
  · rw [one_mul, markXProd, envProd_apply]
    split_ifs with hr
    · by_contra hne
      have hcard : T.card ≤ markNum p.2 := card_le_markNum p.2 fun j hj => by
        have hfac : (if j ∈ T then markXReg H Y else 1) (p.2 j) (q.2 j) ≠ 0 :=
          fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
        rw [if_pos hj] at hfac
        exact (isMarkReg_of_markXReg_ne_zero hfac).1
      omega
    · rfl
  · exact zero_mul _

theorem commute_markLow_biasAll (τ : ℝ) (H Y : PIdx k) (K₀ : ℕ) :
    Commute (markLow R L k K₀) (biasAll R L k τ H Y) :=
  commute_markLow_envProd R L (fun _ _ _ h => isMarkReg_eq_of_biasReg_ne_zero h) K₀

theorem commute_markTail_biasAll (τ : ℝ) (H Y : PIdx k) (K₀ : ℕ) :
    Commute (markTail R L k K₀) (biasAll R L k τ H Y) :=
  commute_markTail_envProd R L (fun _ _ _ h => isMarkReg_eq_of_biasReg_ne_zero h) K₀

theorem commute_markLow_markXProd (H Y : PIdx k) (T : Finset (Fin L)) (K₀ : ℕ) :
    Commute (markLow R L k K₀) (markXProd R L k H Y T) := by
  refine commute_markLow_envProd R L (fun j c c' h => ?_) K₀
  by_cases hj : j ∈ T
  · rw [if_pos hj] at h
    have ⟨h1, h2⟩ := isMarkReg_of_markXReg_ne_zero h
    rw [h1, h2]
  · rw [if_neg hj, Matrix.one_apply] at h
    split_ifs at h with hcc
    · rw [hcc]
    · exact absurd rfl h

theorem commute_markTail_markXProd (H Y : PIdx k) (T : Finset (Fin L)) (K₀ : ℕ) :
    Commute (markTail R L k K₀) (markXProd R L k H Y T) := by
  refine commute_markTail_envProd R L (fun j c c' h => ?_) K₀
  by_cases hj : j ∈ T
  · rw [if_pos hj] at h
    have ⟨h1, h2⟩ := isMarkReg_of_markXReg_ne_zero h
    rw [h1, h2]
  · rw [if_neg hj, Matrix.one_apply] at h
    split_ifs at h with hcc
    · rw [hcc]
    · exact absurd rfl h

theorem commute_markTail_markXAt (H Y : PIdx k) (s : Fin L) (K₀ : ℕ) :
    Commute (markTail R L k K₀) (markXAt R L k H Y s) := by
  rw [← markXProd_singleton]
  exact commute_markTail_markXProd R L k H Y {s} K₀

variable {R L k}

theorem commute_outRefOp_lift_biasAll {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out)
    (O : CMatrix (Out × R)) (τ : ℝ) (H Y : PIdx k) :
    Commute (outRefOp P (Lab2 k) (Lab2 k) O) (lift P (biasAll R P.L k τ H Y)) :=
  commute_outRefOp_lift_envProd P O _

theorem commute_outRefOp_lift_markXProd {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out)
    (O : CMatrix (Out × R)) (H Y : PIdx k) (T : Finset (Fin P.L)) :
    Commute (outRefOp P (Lab2 k) (Lab2 k) O) (lift P (markXProd R P.L k H Y T)) :=
  commute_outRefOp_lift_envProd P O _

theorem commute_outRefOp_lift_markXAt {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out)
    (O : CMatrix (Out × R)) (H Y : PIdx k) (s : Fin P.L) :
    Commute (outRefOp P (Lab2 k) (Lab2 k) O) (lift P (markXAt R P.L k H Y s)) :=
  commute_outRefOp_lift_envProd P O _

end BiasOps

/-! ### Commuting the bias out of the purified run (C38.1) and norm helpers -/

section BiasCommute

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R] {k : ℕ}

namespace LCSlopeAAux

private theorem sum_env_agree_off {L : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (j : Fin L) (κ' : Fin L → α) (f : (Fin L → α) → ℂ) :
    ∑ κ'' : Fin L → α, (if ∀ i : Fin L, i ≠ j → κ' i = κ'' i then f κ'' else 0) =
      ∑ c : α, f (Function.update κ' j c) := by
  have hinj : Function.Injective (fun c : α => Function.update κ' j c) := by
    intro c₁ c₂ h
    have := congrFun h j
    simpa using this
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun c : α =>
    Function.update κ' j c))]
  · rw [Finset.sum_image fun a _ b _ h => hinj h]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [if_pos fun i hi => (Function.update_of_ne hi c κ').symm]
  · intro κ'' _ hnot
    rw [if_neg]
    intro hall
    apply hnot
    refine Finset.mem_image.mpr ⟨κ'' j, Finset.mem_univ _, ?_⟩
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · rw [Function.update_of_ne hi, hall i hi]

private theorem prod_env_biasAt {L k : ℕ} (τ : ℝ) (H Y : PIdx k) (j : Fin L)
    (κ' κ'' : TC.Env L (Lab2 k ⊕ Lab2 k)) :
    ∏ i : Fin L, (if i = j then biasReg τ H Y else 1) (κ' i) (κ'' i) =
      if ∀ i : Fin L, i ≠ j → κ' i = κ'' i then biasReg τ H Y (κ' j) (κ'' j) else 0 := by
  by_cases hall : ∀ i : Fin L, i ≠ j → κ' i = κ'' i
  · rw [if_pos hall, Finset.prod_eq_single j]
    · simp
    · intro i _ hi
      simp [hi, Matrix.one_apply, hall i hi]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [if_neg hall]
    push Not at hall
    obtain ⟨i, hi, hne⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, Matrix.one_apply_ne hne])

private theorem prefixOp_eq_zero_of_slotKraus_eq_zero {D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) {LA LB : Type}
    (KA : LA → CMatrix (Fin D)) (KB : LB → CMatrix (Fin D)) (e : Fin P.L → LA ⊕ LB)
    {s : Fin P.L} (hs : P.slotKraus KA KB s (e s) = 0) {t : ℕ} (ht : (s : ℕ) < t) :
    P.prefixOp KA KB e t = 0 := by
  induction t with
  | zero => exact absurd ht (Nat.not_lt_zero _)
  | succ t ih =>
    by_cases hlt : t < P.L
    · rw [TC.Protocol.prefixOp_succ P KA KB e hlt]
      by_cases hst : (s : ℕ) = t
      · have hs' : (⟨t, hlt⟩ : Fin P.L) = s := Fin.ext hst.symm
        rw [hs', TC.Protocol.stepOp, hs, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
      · rw [ih (by omega), Matrix.mul_zero]
    · rw [TC.Protocol.prefixOp_succ_of_le P KA KB e (not_lt.mp hlt)]
      exact ih (lt_of_lt_of_le s.isLt (not_lt.mp hlt))

private theorem sum_normSq_mulVec_le_of_opNorm {α : Type} [Fintype α] [DecidableEq α]
    (A : CMatrix α) (x : α → ℂ) :
    ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  have hsq_eq : ∀ y : EuclideanSpace ℂ α, ‖y‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := fun y => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  let xe : EuclideanSpace ℂ α := (EuclideanSpace.equiv α ℂ).symm x
  have h := Matrix.l2_opNorm_mulVec A xe
  have h2 : ‖(EuclideanSpace.equiv α ℂ).symm (A *ᵥ xe)‖ ^ 2 ≤ (‖A‖ * ‖xe‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, hsq_eq, hsq_eq] at h2
  exact h2

end LCSlopeAAux

/-- One slot step of C38.1: the biased slot operator equals `(1 ⊗ Q_j(τ))` times the unbiased
slot operator (for both `A`-slots and `B`-slots). -/
theorem slotOp_boxA2_bias (S : TC.Sectors k D) (p τ : ℝ) (H Y : PIdx k) (θ : Theta2 k)
    (j : Fin P.L) :
    slotOp P R (boxA2 S p τ H Y θ) (boxB2 S θ) j =
      liftRun P (biasAt R P.L k τ H Y j) * slotOp P R (boxA2 S p 0 H Y θ) (boxB2 S θ) j := by
  ext ⟨⟨x', m'⟩, r', κ'⟩ ⟨⟨x, m⟩, r, κ⟩
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type]
  have hRHS : ∑ a : Fin D, ∑ b : P.Mem, ∑ r'' : R, ∑ κ'' : TC.Env P.L (Lab2 k ⊕ Lab2 k),
      liftRun P (biasAt R P.L k τ H Y j) ((x', m'), r', κ') ((a, b), r'', κ'') *
      slotOp P R (boxA2 S p 0 H Y θ) (boxB2 S θ) j ((a, b), r'', κ'') ((x, m), r, κ) =
    if m' = m ∧ r' = r ∧ Function.update κ' j none = κ then
      ∑ c'' : Option (Lab2 k ⊕ Lab2 k),
        biasReg τ H Y (κ' j) c'' *
        c''.elim 0 fun l =>
          P.slotKraus (TC.krausOf (boxA2 S p 0 H Y θ)) (TC.krausOf (boxB2 S θ)) j l x' x
    else 0 := by
    rw [Finset.sum_eq_single x']
    · rw [Finset.sum_eq_single m']
      · rw [Finset.sum_eq_single r']
        · simp only [liftRun_apply, ↓reduceIte, biasAt, envProd_apply, slotOp_apply,
            LCSlopeAAux.prod_env_biasAt, ite_mul, zero_mul]
          rw [LCSlopeAAux.sum_env_agree_off j κ' fun κ'' =>
            biasReg τ H Y (κ' j) (κ'' j) *
              if m' = m ∧ r' = r ∧ Function.update κ'' j none = κ then
                (κ'' j).elim 0 fun l =>
                  P.slotKraus (TC.krausOf (boxA2 S p 0 H Y θ)) (TC.krausOf (boxB2 S θ)) j l x' x
              else 0]
          by_cases hcond : m' = m ∧ r' = r ∧ Function.update κ' j none = κ
          · rw [if_pos hcond]
            refine Finset.sum_congr rfl fun c'' _ => ?_
            have hupd : Function.update (Function.update κ' j c'') j none = κ := by
              rw [Function.update_idem]; exact hcond.2.2
            rw [Function.update_self, if_pos ⟨hcond.1, hcond.2.1, hupd⟩]
          · rw [if_neg hcond]
            refine Finset.sum_eq_zero fun c'' _ => ?_
            have hnot : ¬ (m' = m ∧ r' = r ∧
                Function.update (Function.update κ' j c'') j none = κ) := by
              rw [Function.update_idem]; exact hcond
            rw [if_neg hnot, mul_zero]
        · intro r'' _ hr''
          exact Finset.sum_eq_zero fun _ _ => by simp [liftRun_apply, biasAt, envProd_apply, Ne.symm hr'']
        · intro h; exact absurd (Finset.mem_univ r') h
      · intro b _ hb
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [liftRun_apply, Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ m') h
    · intro a _ ha
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [liftRun_apply, Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ x') h
  rw [hRHS, slotOp_apply]
  by_cases hcond : m' = m ∧ r' = r ∧ Function.update κ' j none = κ
  · rw [if_pos hcond, if_pos hcond]
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    cases hκ' : κ' j with
    | none => simp [hκ', biasReg]
    | some s =>
      cases s with
      | inr l => cases hpat : P.pattern j <;> simp [hκ', hpat, biasReg, TC.Protocol.slotKraus, TC.Protocol.boxKraus]
      | inl l =>
        simp only [hκ', Option.elim_some, biasReg, Matrix.of_apply, zero_mul, Finset.sum_const_zero,
          zero_add, add_zero]
        cases hpat : P.pattern j with
        | true =>
          simp [TC.Protocol.slotKraus, hpat, TC.Protocol.boxKraus_true_inl]
        | false =>
          simp only [TC.Protocol.slotKraus, hpat, TC.Protocol.boxKraus_false_inl,
            boxA2_tau_zero, TC.krausOf_stine, krausOf_boxA2, Matrix.sum_apply,
            Matrix.smul_apply, smul_eq_mul]
  · rw [if_neg hcond, if_neg hcond]

/-- **C38.1, commuting the bias out** (plan: `bias_commute`): for every protocol, every input,
every `p, τ : ℝ` and all `H, Y, θ`, the biased purified output is `(1 ⊗ Q(τ))` applied to the
unbiased (`τ = 0`) output. -/
theorem bias_commute (S : TC.Sectors k D) (p τ : ℝ) (H Y : PIdx k) (θ : Theta2 k)
    (ψ : In × R → ℂ) :
    final P (boxA2 S p τ H Y θ) (boxB2 S θ) ψ =
      lift P (biasAll R P.L k τ H Y) *ᵥ final P (boxA2 S p 0 H Y θ) (boxB2 S θ) ψ := by
  have hhist : ∀ t : ℕ, t ≤ P.L →
      history P (boxA2 S p τ H Y θ) (boxB2 S θ) ψ t =
        liftRun P (biasPrefix R P.L k τ H Y t) *ᵥ
          history P (boxA2 S p 0 H Y θ) (boxB2 S θ) ψ t := by
    intro t ht
    induction t with
    | zero =>
      have hb0 : biasPrefix R P.L k τ H Y 0 = 1 := by
        simp only [biasPrefix, Nat.not_lt_zero, ↓reduceIte, envProd_one]
      simp [hb0, liftRun_one]
    | succ t ih =>
      have hlt : t < P.L := Nat.lt_of_succ_le ht
      have hsupp : SuppLT t (biasPrefix R P.L k τ H Y t) :=
        suppLT_envProd R P.L fun i hi => if_neg (not_lt.mpr hi)
      have hmul : biasAt R P.L k τ H Y ⟨t, hlt⟩ * biasPrefix R P.L k τ H Y t =
          biasPrefix R P.L k τ H Y (t + 1) := by
        rw [biasAt, biasPrefix, biasPrefix, envProd_mul]
        congr 1
        funext i
        by_cases h1 : (i : ℕ) < t
        · have hne : i ≠ ⟨t, hlt⟩ := fun h => by subst h; exact Nat.lt_irrefl t h1
          simp [hne, h1, Nat.lt_succ_of_lt h1]
        · by_cases h2 : (i : ℕ) = t
          · have heq : i = ⟨t, hlt⟩ := Fin.ext h2
            subst heq
            simp
          · have hne : i ≠ ⟨t, hlt⟩ := fun h => h2 (congrArg Fin.val h)
            have hn : ¬ (i : ℕ) < t + 1 := by omega
            simp [hne, h1, hn]
      rw [history_succ P _ _ ψ hlt, history_succ P _ _ ψ hlt, ih hlt.le,
        slotOp_boxA2_bias P S p τ H Y θ ⟨t, hlt⟩,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc (midOp P R (Lab2 k) (Lab2 k) ⟨t, hlt⟩),
        Matrix.mul_assoc (liftRun P (biasAt R P.L k τ H Y ⟨t, hlt⟩)),
        ← liftRun_mul_slotOp P _ _ hsupp (le_rfl : t ≤ t),
        ← Matrix.mul_assoc (liftRun P (biasAt R P.L k τ H Y ⟨t, hlt⟩)),
        ← liftRun_mul, hmul, ← Matrix.mul_assoc, midOp_mul_liftRun,
        Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hPL : biasPrefix R P.L k τ H Y P.L = biasAll R P.L k τ H Y := by
    simp only [biasPrefix, biasAll]
    congr 1
    funext i
    exact if_pos i.isLt
  rw [final_def, final_def, hhist P.L le_rfl, hPL, Matrix.mulVec_mulVec, postOp_mul_liftRun,
    ← Matrix.mulVec_mulVec]

/-- Commuting the bias out of the corrected output `markW`: `w_first(τ) = (1 ⊗ Q(τ)) w_first(0)`,
with `w_first(0) = markW P S p 0 0 0 θ` independent of `(H, Y)`. -/
theorem markW_bias_commute (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p τ : ℝ) (H Y : PIdx k) (θ : Theta2 k) :
    markW P S p τ H Y θ =
      lift P (biasAll (Ref k) P.L k τ H Y) *ᵥ markW P S p 0 0 0 θ := by
  rw [markW, bias_commute, Matrix.mulVec_mulVec, outRefOp_conjTranspose,
    (commute_outRefOp_lift_biasAll P _ τ H Y).eq, ← Matrix.mulVec_mulVec,
    ← outRefOp_conjTranspose]
  exact congrArg (lift P (biasAll (Ref k) P.L k τ H Y) *ᵥ ·) (markW_tau_zero P S p H Y 0 0 θ)

/-- At a `B`-slot (`P.pattern s = true`), the mark insertion `X̃_s` vanishes on the purified
output of any pair of boxes (only `B`-labels `inr _` can appear at `s`). -/
theorem lift_markXAt_mulVec_final_eq_zero_of_pattern_true
    (VA : Matrix (Fin D × Lab2 k) (Fin D) ℂ) (VB : Matrix (Fin D × Lab2 k) (Fin D) ℂ)
    (ψ : In × R → ℂ) (H Y : PIdx k) {s : Fin P.L} (hs : P.pattern s = true) :
    lift P (markXAt R P.L k H Y s) *ᵥ final P VA VB ψ = 0 := by
  funext ⟨⟨o, z⟩, r, κ⟩
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fintype.sum_prod_type, lift_apply,
    markXAt, envProd_apply, Prod.mk.injEq]
  refine Finset.sum_eq_zero fun o' _ => Finset.sum_eq_zero fun z' _ =>
    Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun κ' _ => ?_
  by_cases h1 : (o = o' ∧ z = z') ∧ r = r'
  · rw [if_pos h1.1, if_pos h1.2]
    by_cases hprod : (∏ j : Fin P.L, (if j = s then markXReg H Y else 1) (κ j) (κ' j)) = 0
    · rw [hprod, zero_mul]
    · have hs_ne : markXReg H Y (κ s) (κ' s) ≠ 0 := fun h0 =>
        hprod (Finset.prod_eq_zero (Finset.mem_univ s) (by simpa using h0))
      have hm : isMarkReg (κ' s) = true := (isMarkReg_of_markXReg_ne_zero hs_ne).2
      have hfin0 : final P VA VB ψ ((o', z'), r', κ') = 0 := by
        by_cases hnone : ∃ j : Fin P.L, κ' j = none
        · obtain ⟨j, hj⟩ := hnone
          exact final_apply_of_eq_none P VA VB ψ (ω := ((o', z'), r', κ')) hj
        · push Not at hnone
          have hex : ∀ j : Fin P.L, ∃ l, κ' j = some l := fun j =>
            Option.ne_none_iff_exists'.mp (hnone j)
          let e : Fin P.L → Lab2 k ⊕ Lab2 k := fun j => (hex j).choose
          have hκ'eq : κ' = fun j => some (e j) := funext fun j => (hex j).choose_spec
          rw [hκ'eq, final_apply_some]
          have hes : ∃ l : Lab2 k, e s = Sum.inl l := by
            have hcs : κ' s = some (e s) := congrFun hκ'eq s
            rw [hcs] at hm
            cases he : e s with
            | inl l => exact ⟨l, rfl⟩
            | inr _ => simp [he, isMarkReg] at hm
          obtain ⟨l, hl⟩ := hes
          have hslot0 : P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s (e s) = 0 := by
            simp [TC.Protocol.slotKraus, hs, hl, TC.Protocol.boxKraus_true_inl]
          have hpath0 : P.pathOp (TC.krausOf VA) (TC.krausOf VB) e = 0 :=
            LCSlopeAAux.prefixOp_eq_zero_of_slotKraus_eq_zero P _ _ e hslot0 s.isLt
          refine Finset.sum_eq_zero fun i _ => ?_
          simp [TC.Protocol.kraus_apply, hpath0]
      rw [hfin0, mul_zero]
  · by_cases h2 : o = o' ∧ z = z'
    · have hr : r ≠ r' := fun hr => h1 ⟨h2, hr⟩
      simp [h2, hr]
    · simp [h2]

/-- An output-reference operator acts fibrewise with norm at most `‖O‖`:
`‖(O ⊗ 1) u‖² ≤ ‖O‖² ‖u‖²`. -/
theorem norm_outRefOp_mulVec_le {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB]
    [DecidableEq LB] (O : CMatrix (Out × R)) (u : OmegaOut P R LA LB → ℂ) :
    ∑ ω, ‖(outRefOp P LA LB O *ᵥ u) ω‖ ^ 2 ≤ ‖O‖ ^ 2 * ∑ ω, ‖u ω‖ ^ 2 := by
  have hfib : ∀ (z : P.Junk) (κ : TC.Env P.L (LA ⊕ LB)) (o : Out) (r : R),
      (outRefOp P LA LB O *ᵥ u) ((o, z), r, κ) =
        (O *ᵥ fun p : Out × R => u ((p.1, z), p.2, κ)) (o, r) := by
    intro z κ o r
    simp only [Matrix.mulVec, dotProduct, outRefOp_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun o' _ => ?_
    rw [Finset.sum_eq_single z]
    · refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.sum_eq_single κ]
      · simp
      · intro κ' _ hκ'; simp [Ne.symm hκ']
      · intro h; exact absurd (Finset.mem_univ κ) h
    · intro z' _ hz'; simp [Ne.symm hz']
    · intro h; exact absurd (Finset.mem_univ z) h
  have hreindex : ∀ f : OmegaOut P R LA LB → ℝ,
      ∑ ω, f ω = ∑ z : P.Junk, ∑ κ : TC.Env P.L (LA ⊕ LB),
        ∑ p : Out × R, f ((p.1, z), p.2, κ) := by
    intro f
    let e : (P.Junk × TC.Env P.L (LA ⊕ LB)) × (Out × R) ≃ OmegaOut P R LA LB :=
      { toFun := fun q => ((q.2.1, q.1.1), q.2.2, q.1.2)
        invFun := fun ω => ((ω.1.2, ω.2.2), (ω.1.1, ω.2.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← e.sum_comp f, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rfl
  rw [hreindex, hreindex, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun κ _ => ?_
  calc ∑ p : Out × R, ‖(outRefOp P LA LB O *ᵥ u) ((p.1, z), p.2, κ)‖ ^ 2
      = ∑ p : Out × R, ‖(O *ᵥ fun q : Out × R => u ((q.1, z), q.2, κ)) p‖ ^ 2 :=
        Finset.sum_congr rfl fun ⟨o, r⟩ _ => by rw [hfib]
    _ ≤ ‖O‖ ^ 2 * ∑ p : Out × R, ‖u ((p.1, z), p.2, κ)‖ ^ 2 :=
        LCSlopeAAux.sum_normSq_mulVec_le_of_opNorm O _

/-- Each mark insertion `X̃_s` is a contraction on vectors: `‖(1 ⊗ X̃_s) u‖² ≤ ‖u‖²`. -/
theorem norm_lift_markXAt_mulVec_le (H Y : PIdx k) (s : Fin P.L)
    (u : OmegaOut P R (Lab2 k) (Lab2 k) → ℂ) :
    ∑ ω, ‖(lift P (markXAt R P.L k H Y s) *ᵥ u) ω‖ ^ 2 ≤ ∑ ω, ‖u ω‖ ^ 2 := by
  have key : star (lift P (markXAt R P.L k H Y s) *ᵥ u) ⬝ᵥ
      (lift P (markXAt R P.L k H Y s) *ᵥ u) =
      star u ⬝ᵥ (lift P (markProjAt R P.L k s) *ᵥ u) := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      lift_conjTranspose, ← lift_mul, markXAt_conjTranspose_mul_self, ← Matrix.dotProduct_mulVec]
  rw [LCPurifiedAux.star_dotProduct_self] at key
  have hproj : ∀ ω, (lift P (markProjAt R P.L k s) *ᵥ u) ω =
      if isMarkReg (ω.2.2 s) = true then u ω else 0 := by
    intro ⟨⟨o, z⟩, r, κ⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, lift_apply, markProjAt,
      Matrix.diagonal_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single o]
    · rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single κ]
          · simp only [and_self, ↓reduceIte]
            split_ifs <;> simp
          · intro κ' _ hκ'; simp [Ne.symm hκ']
          · intro h; exact absurd (Finset.mem_univ κ) h
        · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
        · intro h; exact absurd (Finset.mem_univ r) h
      · intro z' _ hz'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Ne.symm hz']
      · intro h; exact absurd (Finset.mem_univ z) h
    · intro o' _ ho'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ho']
    · intro h; exact absurd (Finset.mem_univ o) h
  have hRHS : star u ⬝ᵥ (lift P (markProjAt R P.L k s) *ᵥ u) =
      ((∑ ω, if isMarkReg (ω.2.2 s) = true then ‖u ω‖ ^ 2 else 0 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, hproj, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs
    · rw [Complex.ofReal_pow]
      exact Complex.conj_mul' (u ω)
    · simp
  rw [hRHS] at key
  have hreal : ∑ ω, ‖(lift P (markXAt R P.L k H Y s) *ᵥ u) ω‖ ^ 2 =
      ∑ ω, if isMarkReg (ω.2.2 s) = true then ‖u ω‖ ^ 2 else 0 := by
    exact_mod_cast key
  rw [hreal]
  exact Finset.sum_le_sum fun ω _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]

end BiasCommute

end

end Indefinite.LC
