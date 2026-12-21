import Indefinite.LCFamily1

/-!
# Score operator, regime-1 corrections and two-sided test operator (`LCScoreA`)

First part of `LCScore` (LC C26–C27; LApp `[L2]`), split off by the size rule of
Tier C outline 3.2 (consumers import `LCScore`, which imports this file).  It defines:

* the data swap `swapDat k` and the score test operator `scoreOp θ = (Y ⊗ Xᴴ) * Swap` on
  `Dat k × Dat k`, with its entry formula, continuity and contraction bound `‖scoreOp θ‖ ≤ 1`;
* the path-0 embedding `liftDataRef S T` of an operator on `(F, R)` into the target-and-reference
  space `Fin D × (Dat k × Fin 2)` (acting as the identity on the qubits `h, h'` and zero off
  path 0), with `‖liftDataRef S T‖ ≤ ‖T‖`;
* the regime-1 terminal corrections `corr1 S π θ` (D7, FL-18: undoing `V` on path 0 at control 0
  in order `first` and `U` on path 0 at control 1 in order `second`; identity when `U = V = 1`,
  used at fixed error), the control-and-path-0 projector `ctrlPath0Proj S c = Π^C_c Π_0`, their
  unitarity, continuity and commutations with `Σ = parityZ S` and `Π^C_c Π_0`;
* the two-sided test operator `scoreTestY S θ = (C_first ⊗ 1) · liftDataRef S (scoreOp θ) ·
  (C_second ⊗ 1)ᴴ` on `Fin D × (Dat k × Fin 2)`, with `‖scoreTestY S θ‖ ≤ 1` and its conjugation
  identity with `ctrlCrossOp`.

**Paper.**  Appendix B (`sections/force.tex`), `sec:both`, around eq. `(cross)`: test the cross
block `f = Tr_rest |ψ_second⟩⟨ψ_first|` against `X̄_{aj} Y_{gi}`, "the entries of
`(Y ⊗ X†) Swap` with row `gj` and column `ai`"; "the observable has norm at most one, so the
circuit loses at most `2ε`".  Appendix B (`app:variation`): "undo the final rotation `C_π`
appropriate to each order".  Appendix C (`sections/locations.tex`, `app:locations`): fixed-error
setting with no terminal rotations (`U = V = 1`).

**Plan.**  Tier C outline Part 5.3, row `LCScore` (deps `LCFamily1`), 3.2 (split rule),
R5 (two-list from the start); lower-bound outline D7, C26–C27, FL-18 and §5.4 entry `LCScore`
(`scoreOp`, `scoreOp_norm_le`); lower-bound appendix outline `[L2]`, `[X1]`, FL-5.

## Conventions

* `k : ℕ`, `n = 2^k`, data `TC.Dat k = Fin k → Fin 2`; `κ : Type` indexes the hidden rows of the
  hidden unitaries (`r_h = |κ|`; `κ = Dat k` in `sec:both` / Lemma 9, `κ = Fin ⌈ρn⌉` at fixed
  error).
* `scoreOp θ` acts on `Dat k × Dat k` with first coordinate final data `F` and second coordinate
  data reference `R`: `scoreOp θ (g, j) (a, i) = Y_{gi} conj(X_{aj})`.
* Operator norms are L2 operator norms (`Matrix.Norms.L2Operator`, opened only in the `Norms`
  sections so that `Continuous` statements use the default product topology on matrices, matching
  `LCFamily1` and `TCHaarBlocks`).
* The order `π : Bool` is `false` = *first* (`A` first, `B` returns, control `0`, correction `V`)
  and `true` = *second* (`B` first, `A` returns, control `1`, correction `U`), matching
  `LCErrorTests.orderCtrl` and `LCAlignmentA.alignCorr`.

## Main statements

* `swapDat_isHermitian`, `swapDat_mul_self`, `swapDat_mem_unitaryGroup`;
* `scoreOp_apply`, `scoreOp_norm_le`, `continuous_scoreOp`;
* `liftDataRef_apply_lvl_lvl`, `norm_liftDataRef_le`, `continuous_liftDataRef`;
* `path0Rot_one`, `corr1Target_one`, `corr1Out_one`, `corr1_one` (fixed error: no terminal
  rotations);
* `path0Rot_mem_unitaryGroup`, `corr1Target_mem_unitaryGroup`, `corr1Out_mem_unitaryGroup`,
  `corr1_mem_unitaryGroup`, `continuous_path0Rot`, `continuous_corr1`;
* `path0Rot_mul_Zh`, `corr1_mul_parityZ` (commutation with `Σ = Z_h Z_{h'}` for `no_flips`),
  `path0Rot_mul_pathProj`, `corr1_mul_ctrlPath0Proj`, `ctrlPath0Proj_isHermitian`,
  `ctrlPath0Proj_mul_self`;
* `norm_scoreTestY_le`, `ctrlCrossOp_scoreTestY`.

## Proof route

* `scoreOp_norm_le`: `‖(Y ⊗ Xᴴ) * swapDat‖ ≤ ‖Y ⊗ Xᴴ‖ * ‖swapDat‖`; `swapDat` is unitary so
  `‖swapDat‖ ≤ 1` (`TCHaarBlocksAux.norm_le_one_of_isometry_aux` or direct from
  `Matrix.l2_opNorm_conjTranspose_mul_self`).  For `Y ⊗ Xᴴ`: show `‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖` (or
  directly show `∑ p, ‖((Y ⊗ₖ Xᴴ) *ᵥ v) p‖² ≤ ∑ q, ‖v q‖²` by applying `Y` along the first
  coordinate and `Xᴴ` along the second with `TC.norm_block_le θ.Yh`,
  `Matrix.l2_opNorm_conjTranspose`, `TC.norm_block_le θ.Xh`).
* `continuous_scoreOp`, `continuous_liftDataRef`, `continuous_path0Rot`, `continuous_corr1`:
  `continuous_matrix`, `TC.continuous_block`, `continuous_pair_get`, `Continuous.matrix_elem`,
  `Continuous.matrix_conjTranspose`, `Continuous.matrix_mul`.
* `norm_liftDataRef_le`: via `Matrix.l2_opNorm_def` / `ContinuousLinearMap.opNorm_le_bound` and
  `EuclideanSpace.norm_sq_eq`: split the sum over `Fin D` via `S.sum_eq` and `TC.Path.sum_univ`;
  only path `0` contributes, where each fibre `(h, h')` applies `T` to the slice
  `fun p => v (S.lvl .zero h p.1, (p.2, h'))` with squared norm at most `‖T‖²` times the slice
  norm; summing over `(h, h')` gives at most `‖T‖² * ‖v‖²`.
* `path0Rot_one`: `Pair.get (1 : Pair _) h = 1`, `∑ h, Matrix.single h h 1 = 1` (`Fin.sum_univ_two`),
  `S.coreOp_add_mid`, `S.pathProj`, `add_sub_cancel`.
* `path0Rot_mem_unitaryGroup`, `corr1Out_mem_unitaryGroup`, `corr1_mem_unitaryGroup`: block
  algebra via `S.coreOp_mul_coreOp`, `S.conjTranspose_coreOp`, `Matrix.single_mul_single_same`,
  `Matrix.single_mul_single_of_ne`, `Matrix.mem_unitaryGroup_iff`, `Matrix.mul_kronecker_mul`,
  `Matrix.conjTranspose_kronecker`, exactly as in `LCAlignmentA`.
* `path0Rot_mul_Zh`, `corr1_mul_parityZ`, `path0Rot_mul_pathProj`, `corr1_mul_ctrlPath0Proj`:
  `S.coreOp_mul_qubitOp`, `S.qubitOp_mul_coreOp`, `S.commute_Zh_pathProj`, `Matrix.mul_kronecker_mul`,
  diagonal `Fin 2` matrices commute.
* `norm_scoreTestY_le`: `corr1Target S π θ ⊗ₖ 1` is unitary (`Matrix.mul_kronecker_mul`,
  `Matrix.conjTranspose_kronecker`), hence has norm `≤ 1`, and
  `‖liftDataRef S (scoreOp θ)‖ ≤ ‖scoreOp θ‖ ≤ 1` (`norm_liftDataRef_le`, `scoreOp_norm_le`,
  `Matrix.l2_opNorm_mul`).
* `ctrlCrossOp_scoreTestY`: entrywise on `((C, x), (c, r))` and `((C', y), (c', r'))`;
  `corr1 S false θ` acts as `corr1Target S false θ` on `C = 0`, `(corr1 S true θ)ᴴ` acts as
  `(corr1Target S true θ)ᴴ` on `C' = 1`, and `ctrlCrossOp` forces `C = 0`, `C' = 1`, `c = c'`.

Private helpers go in the namespace `Indefinite.LC.LCScoreAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix QIT

namespace Indefinite.LC
noncomputable section

/-! ### The data swap and the score operator `T = (Y ⊗ Xᴴ) Swap` -/

section SwapScore

/-- The swap operator on `Dat k × Dat k` (`F ⊗ R`): `|a, i⟩ ↦ |i, a⟩`. -/
def swapDat (k : ℕ) : CMatrix (TC.Dat k × TC.Dat k) :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

@[simp] theorem swapDat_apply (k : ℕ) (g j a i : TC.Dat k) :
    swapDat k (g, j) (a, i) = if g = i ∧ j = a then 1 else 0 :=
  rfl

theorem swapDat_isHermitian (k : ℕ) : (swapDat k).IsHermitian := by
  ext ⟨g, j⟩ ⟨a, i⟩
  simp only [Matrix.conjTranspose_apply, swapDat_apply]
  by_cases h : g = i ∧ j = a
  · have h' : a = j ∧ i = g := ⟨h.2.symm, h.1.symm⟩
    rw [if_pos h, if_pos h', star_one]
  · have h' : ¬(a = j ∧ i = g) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
    rw [if_neg h, if_neg h', star_zero]

theorem swapDat_mul_self (k : ℕ) : swapDat k * swapDat k = 1 := by
  ext ⟨g, j⟩ ⟨a, i⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [swapDat_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single g]
    · by_cases h : j = i ∧ g = a
      · simp [h.1, h.2]
      · have h' : ¬(g = a ∧ j = i) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
        simp [h, h']
    · intro y _ hy
      simp [Ne.symm hy]
    · intro hg
      exact absurd (Finset.mem_univ g) hg
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [Ne.symm hx]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem swapDat_mem_unitaryGroup (k : ℕ) :
    swapDat k ∈ Matrix.unitaryGroup (TC.Dat k × TC.Dat k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (swapDat_isHermitian k).eq,
    swapDat_mul_self]

variable {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **The score test operator** (LC C27, `force.tex` below eq. `(cross)`):
`T = (Y ⊗ Xᴴ) * Swap` on `F ⊗ R` (`Dat k × Dat k`), with entries `T_{(g, j), (a, i)} =
Y_{gi} conj(X_{aj})`. -/
def scoreOp (θ : Theta1 k κ) : CMatrix (TC.Dat k × TC.Dat k) :=
  (θ.Y ⊗ₖ θ.Xᴴ) * swapDat k

theorem scoreOp_apply (θ : Theta1 k κ) (g j a i : TC.Dat k) :
    scoreOp θ (g, j) (a, i) = θ.Y g i * star (θ.X a j) := by
  rw [scoreOp, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single a]
    · simp [swapDat_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
    · intro y _ hy
      simp [swapDat_apply, hy]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [swapDat_apply, hx]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem continuous_scoreOp : Continuous fun θ : Theta1 k κ => scoreOp θ := by
  refine continuous_matrix fun ⟨g, j⟩ ⟨a, i⟩ => ?_
  simp only [scoreOp_apply]
  have hY : Continuous fun θ : Theta1 k κ => θ.Y :=
    TC.continuous_block.comp continuous_fst.snd.fst
  have hX : Continuous fun θ : Theta1 k κ => θ.X :=
    TC.continuous_block.comp continuous_fst.fst
  exact (hY.matrix_elem g i).mul (hX.matrix_elem a j).star

section ScoreNorm

open scoped Matrix.Norms.L2Operator

namespace LCScoreAux

theorem norm_sq_eq {α : Type*} [Fintype α] (x : EuclideanSpace ℂ α) :
    ‖x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

theorem norm_sq_mulVec_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℂ) (x : β → ℂ) :
    ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ j, ‖x j‖ ^ 2 := by
  let xe : EuclideanSpace ℂ β := (EuclideanSpace.equiv β ℂ).symm x
  have h := Matrix.l2_opNorm_mulVec A xe
  have h2 : ‖(EuclideanSpace.equiv α ℂ).symm (A *ᵥ xe)‖ ^ 2 ≤ (‖A‖ * ‖xe‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, norm_sq_eq, norm_sq_eq] at h2
  exact h2

theorem norm_one_le_aux {α : Type*} [Fintype α] [DecidableEq α] :
    ‖(1 : CMatrix α)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  simpa using (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := EuclideanSpace ℂ α))

theorem norm_le_one_of_unitary {α : Type*} [Fintype α] [DecidableEq α] {M : CMatrix α}
    (hM : M ∈ Matrix.unitaryGroup α ℂ) : ‖M‖ ≤ 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hM
  rw [Matrix.star_eq_conjTranspose] at h
  have hsq : ‖M‖ * ‖M‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self M, h]
    exact norm_one_le_aux
  nlinarith [norm_nonneg M]

theorem norm_kronecker_le_one {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : CMatrix α} {B : CMatrix β} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖A ⊗ₖ B‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  change ‖(EuclideanSpace.equiv (α × β) ℂ).symm ((A ⊗ₖ B) *ᵥ v.ofLp)‖ ≤ 1 * ‖v‖
  rw [one_mul]
  have hA2 : ‖A‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg A]
  have hB2 : ‖B‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg B]
  have hsum : ∑ p : α × β, ‖((A ⊗ₖ B) *ᵥ v.ofLp) p‖ ^ 2 ≤ ∑ q : α × β, ‖v.ofLp q‖ ^ 2 := by
    have hlhs : ∑ p : α × β, ‖((A ⊗ₖ B) *ᵥ v.ofLp) p‖ ^ 2 =
        ∑ j : β, ∑ g : α, ‖((A ⊗ₖ B) *ᵥ v.ofLp) (g, j)‖ ^ 2 :=
      Fintype.sum_prod_type_right _
    have hrhs : ∑ q : α × β, ‖v.ofLp q‖ ^ 2 = ∑ a : α, ∑ i : β, ‖v.ofLp (a, i)‖ ^ 2 :=
      Fintype.sum_prod_type _
    rw [hlhs, hrhs]
    have hstep1 : ∀ j : β,
        ∑ g : α, ‖((A ⊗ₖ B) *ᵥ v.ofLp) (g, j)‖ ^ 2 ≤
          ∑ a : α, ‖(B *ᵥ fun i => v.ofLp (a, i)) j‖ ^ 2 := by
      intro j
      let w : α → ℂ := fun a => (B *ᵥ fun i => v.ofLp (a, i)) j
      have heq : ∀ g : α, ((A ⊗ₖ B) *ᵥ v.ofLp) (g, j) = (A *ᵥ w) g := by
        intro g
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, w,
          Finset.mul_sum, mul_assoc]
      calc ∑ g : α, ‖((A ⊗ₖ B) *ᵥ v.ofLp) (g, j)‖ ^ 2
          = ∑ g : α, ‖(A *ᵥ w) g‖ ^ 2 := Finset.sum_congr rfl fun g _ => by rw [heq g]
        _ ≤ ‖A‖ ^ 2 * ∑ a : α, ‖w a‖ ^ 2 := norm_sq_mulVec_le A w
        _ ≤ 1 * ∑ a : α, ‖w a‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hA2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = ∑ a : α, ‖w a‖ ^ 2 := one_mul _
    calc ∑ j : β, ∑ g : α, ‖((A ⊗ₖ B) *ᵥ v.ofLp) (g, j)‖ ^ 2
        ≤ ∑ j : β, ∑ a : α, ‖(B *ᵥ fun i => v.ofLp (a, i)) j‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => hstep1 j
      _ = ∑ a : α, ∑ j : β, ‖(B *ᵥ fun i => v.ofLp (a, i)) j‖ ^ 2 := Finset.sum_comm
      _ ≤ ∑ a : α, ∑ i : β, ‖v.ofLp (a, i)‖ ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          calc ∑ j : β, ‖(B *ᵥ fun i => v.ofLp (a, i)) j‖ ^ 2
              ≤ ‖B‖ ^ 2 * ∑ i : β, ‖v.ofLp (a, i)‖ ^ 2 := norm_sq_mulVec_le B _
            _ ≤ 1 * ∑ i : β, ‖v.ofLp (a, i)‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hB2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            _ = ∑ i : β, ‖v.ofLp (a, i)‖ ^ 2 := one_mul _
  have hsq : ‖(EuclideanSpace.equiv (α × β) ℂ).symm ((A ⊗ₖ B) *ᵥ v.ofLp)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    exact hsum
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg v) (by simpa only [sq] using hsq)

end LCScoreAux

/-- **C27**: the score test operator is a contraction, `‖scoreOp θ‖ ≤ 1`, since `X` and `Y` are
blocks of unitaries and `Swap` is unitary. -/
theorem scoreOp_norm_le (θ : Theta1 k κ) : ‖scoreOp θ‖ ≤ 1 := by
  have hY : ‖θ.Y‖ ≤ 1 := TC.norm_block_le θ.Yh
  have hX : ‖θ.Xᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact TC.norm_block_le θ.Xh
  have hS : ‖swapDat k‖ ≤ 1 := LCScoreAux.norm_le_one_of_unitary (swapDat_mem_unitaryGroup k)
  calc ‖scoreOp θ‖
      = ‖(θ.Y ⊗ₖ θ.Xᴴ) * swapDat k‖ := rfl
    _ ≤ ‖θ.Y ⊗ₖ θ.Xᴴ‖ * ‖swapDat k‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * 1 := mul_le_mul (LCScoreAux.norm_kronecker_le_one hY hX) hS (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

end ScoreNorm

end SwapScore

/-! ### Lifting an `(F, R)` operator to target ⊗ `(R, h')` -/

section LiftDataRef

variable {k D : ℕ}

/-- Lift an operator `T` on `(F, R)` (`Dat k × Dat k`) to the target-and-reference space
`Fin D × (Dat k × Fin 2)`: project onto path `0` on both sides, act as `T` on `(F, R)`, and act
as the identity on the qubits `(h, h')` (zero on paths `1, ⊥` and on the unused levels). -/
def liftDataRef (S : TC.Sectors k D) (T : CMatrix (TC.Dat k × TC.Dat k)) :
    CMatrix (Fin D × (TC.Dat k × Fin 2)) :=
  Matrix.of fun x y =>
    match S.e x.1, S.e y.1 with
    | .inl (.zero, h, g), .inl (.zero, h₁, a) =>
        if h = h₁ ∧ x.2.2 = y.2.2 then T (g, x.2.1) (a, y.2.1) else 0
    | _, _ => 0

@[simp] theorem liftDataRef_apply_lvl_lvl (S : TC.Sectors k D)
    (T : CMatrix (TC.Dat k × TC.Dat k)) (x : TC.Path) (h : Fin 2) (g j : TC.Dat k) (h' : Fin 2)
    (y : TC.Path) (h₁ : Fin 2) (a i : TC.Dat k) (h₁' : Fin 2) :
    liftDataRef S T (S.lvl x h g, (j, h')) (S.lvl y h₁ a, (i, h₁')) =
      if x = .zero ∧ y = .zero ∧ h = h₁ ∧ h' = h₁' then T (g, j) (a, i) else 0 := by
  cases x <;> cases y <;> simp [liftDataRef]

@[simp] theorem liftDataRef_apply_unusedLvl_left (S : TC.Sectors k D)
    (T : CMatrix (TC.Dat k × TC.Dat k)) (u : Fin (D - 6 * 2 ^ k)) (r : TC.Dat k × Fin 2)
    (y : Fin D × (TC.Dat k × Fin 2)) :
    liftDataRef S T (S.unusedLvl u, r) y = 0 := by
  simp [liftDataRef]

@[simp] theorem liftDataRef_apply_unusedLvl_right (S : TC.Sectors k D)
    (T : CMatrix (TC.Dat k × TC.Dat k)) (x : Fin D × (TC.Dat k × Fin 2))
    (u : Fin (D - 6 * 2 ^ k)) (r : TC.Dat k × Fin 2) :
    liftDataRef S T x (S.unusedLvl u, r) = 0 := by
  simp only [liftDataRef, Matrix.of_apply, TC.Sectors.e_unusedLvl]
  rcases S.e x.1 with ⟨p, h, g⟩ | v
  · cases p <;> rfl
  · rfl

theorem continuous_liftDataRef (S : TC.Sectors k D) {Θ : Type*} [TopologicalSpace Θ]
    {T : Θ → CMatrix (TC.Dat k × TC.Dat k)} (hT : Continuous T) :
    Continuous fun θ => liftDataRef S (T θ) := by
  refine continuous_matrix fun x y => ?_
  simp only [liftDataRef, Matrix.of_apply]
  cases hx : S.e x.1 with
  | inr _ => exact continuous_const
  | inl a =>
    rcases a with ⟨px, h, g⟩
    cases px with
    | one => exact continuous_const
    | bot => exact continuous_const
    | zero =>
      cases hy : S.e y.1 with
      | inr _ => exact continuous_const
      | inl b =>
        rcases b with ⟨py, h₁, a₁⟩
        cases py with
        | one => exact continuous_const
        | bot => exact continuous_const
        | zero =>
          by_cases hcond : h = h₁ ∧ x.2.2 = y.2.2
          · simp only [if_pos hcond]
            exact hT.matrix_elem (g, x.2.1) (a₁, y.2.1)
          · simp only [if_neg hcond]
            exact continuous_const

section LiftNorm

open scoped Matrix.Norms.L2Operator

/-- Lifting an `(F, R)` operator to path 0 tensored with `1_{h, h'}` does not increase the L2
operator norm: `‖liftDataRef S T‖ ≤ ‖T‖`. -/
theorem norm_liftDataRef_le (S : TC.Sectors k D) (T : CMatrix (TC.Dat k × TC.Dat k)) :
    ‖liftDataRef S T‖ ≤ ‖T‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v => ?_
  change ‖(EuclideanSpace.equiv _ ℂ).symm (liftDataRef S T *ᵥ v)‖ ≤ ‖T‖ * ‖v‖
  have hmul_zero : ∀ (x : TC.Path) (h : Fin 2) (g j : TC.Dat k) (h' : Fin 2), x ≠ .zero →
      (liftDataRef S T *ᵥ v) (S.lvl x h g, (j, h')) = 0 := by
    intro x h g j h' hx
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, S.sum_eq]
    simp only [liftDataRef_apply_unusedLvl_right, zero_mul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun h₁ _ =>
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun ⟨i, h₁'⟩ _ => by
        simp [liftDataRef_apply_lvl_lvl, hx]
  have hmul_un : ∀ (u : Fin (D - 6 * 2 ^ k)) (r : TC.Dat k × Fin 2),
      (liftDataRef S T *ᵥ v) (S.unusedLvl u, r) = 0 := by
    intro u r
    rw [Matrix.mulVec, dotProduct]
    simp
  have hmul_hit : ∀ (h : Fin 2) (g j : TC.Dat k) (h' : Fin 2),
      (liftDataRef S T *ᵥ v) (S.lvl .zero h g, (j, h')) =
        (T *ᵥ fun p => v (S.lvl .zero h p.1, (p.2, h'))) (g, j) := by
    intro h g j h'
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, S.sum_eq, TC.Path.sum_univ]
    simp only [liftDataRef_apply_unusedLvl_right, zero_mul, Finset.sum_const_zero, add_zero,
      Fintype.sum_prod_type, liftDataRef_apply_lvl_lvl, true_and, false_and, reduceCtorEq,
      if_false, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single h]
    · simp only [true_and, if_true, Finset.sum_ite_eq, Finset.mem_univ, ite_mul, zero_mul]
    · intro h₁ _ hh₁
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ =>
        Finset.sum_eq_zero fun h₁' _ => by simp [Ne.symm hh₁]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsum : ∑ y : Fin D × (TC.Dat k × Fin 2), ‖(liftDataRef S T *ᵥ v) y‖ ^ 2 ≤
      ‖T‖ ^ 2 * ∑ y : Fin D × (TC.Dat k × Fin 2), ‖v y‖ ^ 2 := by
    have hlhs : ∑ y : Fin D × (TC.Dat k × Fin 2), ‖(liftDataRef S T *ᵥ v) y‖ ^ 2 =
        ∑ h : Fin 2, ∑ h' : Fin 2, ∑ p : TC.Dat k × TC.Dat k,
          ‖(T *ᵥ fun q => v (S.lvl .zero h q.1, (q.2, h'))) p‖ ^ 2 := by
      rw [Fintype.sum_prod_type, S.sum_eq, TC.Path.sum_univ]
      have hu : ∑ u : Fin (D - 6 * 2 ^ k), ∑ r : TC.Dat k × Fin 2,
          ‖(liftDataRef S T *ᵥ v) (S.unusedLvl u, r)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun r _ => by simp [hmul_un]
      have h1 : ∑ h : Fin 2, ∑ g : TC.Dat k, ∑ r : TC.Dat k × Fin 2,
          ‖(liftDataRef S T *ᵥ v) (S.lvl .one h g, r)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun g _ =>
          Finset.sum_eq_zero fun ⟨j, h'⟩ _ => by simp [hmul_zero .one h g j h' (by decide)]
      have hb : ∑ h : Fin 2, ∑ g : TC.Dat k, ∑ r : TC.Dat k × Fin 2,
          ‖(liftDataRef S T *ᵥ v) (S.lvl .bot h g, r)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun g _ =>
          Finset.sum_eq_zero fun ⟨j, h'⟩ _ => by simp [hmul_zero .bot h g j h' (by decide)]
      rw [hu, h1, hb, add_zero, add_zero, add_zero]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp_rw [Fintype.sum_prod_type (α₁ := TC.Dat k) (α₂ := Fin 2),
        Fintype.sum_prod_type (α₁ := TC.Dat k) (α₂ := TC.Dat k), hmul_hit]
      calc ∑ g : TC.Dat k, ∑ j : TC.Dat k, ∑ h' : Fin 2,
              ‖(T *ᵥ fun p => v (S.lvl .zero h p.1, (p.2, h'))) (g, j)‖ ^ 2
          = ∑ g : TC.Dat k, ∑ h' : Fin 2, ∑ j : TC.Dat k,
              ‖(T *ᵥ fun p => v (S.lvl .zero h p.1, (p.2, h'))) (g, j)‖ ^ 2 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ h' : Fin 2, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
              ‖(T *ᵥ fun p => v (S.lvl .zero h p.1, (p.2, h'))) (g, j)‖ ^ 2 :=
            Finset.sum_comm
    have hslice : ∑ h : Fin 2, ∑ h' : Fin 2, ∑ q : TC.Dat k × TC.Dat k,
          ‖v (S.lvl .zero h q.1, (q.2, h'))‖ ^ 2 ≤
        ∑ y : Fin D × (TC.Dat k × Fin 2), ‖v y‖ ^ 2 := by
      rw [Fintype.sum_prod_type, S.sum_eq, TC.Path.sum_univ]
      have h0 : ∑ h : Fin 2, ∑ h' : Fin 2, ∑ q : TC.Dat k × TC.Dat k,
            ‖v (S.lvl .zero h q.1, (q.2, h'))‖ ^ 2 =
          ∑ h : Fin 2, ∑ g : TC.Dat k, ∑ r : TC.Dat k × Fin 2,
            ‖v (S.lvl .zero h g, r)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun h _ => ?_
        simp_rw [Fintype.sum_prod_type (α₁ := TC.Dat k) (α₂ := TC.Dat k),
          Fintype.sum_prod_type (α₁ := TC.Dat k) (α₂ := Fin 2)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => Finset.sum_comm
      rw [h0]
      have hnn1 : 0 ≤ ∑ h : Fin 2, ∑ g : TC.Dat k, ∑ r : TC.Dat k × Fin 2,
          ‖v (S.lvl .one h g, r)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn2 : 0 ≤ ∑ h : Fin 2, ∑ g : TC.Dat k, ∑ r : TC.Dat k × Fin 2,
          ‖v (S.lvl .bot h g, r)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn3 : 0 ≤ ∑ u : Fin (D - 6 * 2 ^ k), ∑ r : TC.Dat k × Fin 2,
          ‖v (S.unusedLvl u, r)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    rw [hlhs]
    calc ∑ h : Fin 2, ∑ h' : Fin 2, ∑ p : TC.Dat k × TC.Dat k,
            ‖(T *ᵥ fun q => v (S.lvl .zero h q.1, (q.2, h'))) p‖ ^ 2
        ≤ ∑ h : Fin 2, ∑ h' : Fin 2,
            ‖T‖ ^ 2 * ∑ q : TC.Dat k × TC.Dat k, ‖v (S.lvl .zero h q.1, (q.2, h'))‖ ^ 2 :=
          Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun h' _ =>
            LCScoreAux.norm_sq_mulVec_le T _
      _ = ‖T‖ ^ 2 * ∑ h : Fin 2, ∑ h' : Fin 2,
            ∑ q : TC.Dat k × TC.Dat k, ‖v (S.lvl .zero h q.1, (q.2, h'))‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]
      _ ≤ ‖T‖ ^ 2 * ∑ y : Fin D × (TC.Dat k × Fin 2), ‖v y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hslice (sq_nonneg _)
  have hsq : ‖(EuclideanSpace.equiv _ ℂ).symm (liftDataRef S T *ᵥ v)‖ ^ 2 ≤ (‖T‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, LCScoreAux.norm_sq_eq, LCScoreAux.norm_sq_eq]
    exact hsum
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (norm_nonneg T) (norm_nonneg v))
    (by simpa only [sq] using hsq)

end LiftNorm

end LiftDataRef

/-! ### Regime-1 terminal corrections `C_π` and path-0 projector -/

section Corrections

variable {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The path-0 rotation `∑_h |0, h⟩⟨0, h| ⊗ T_h + (1 - Π_0)` on the target `Fin D`: unitary for
every pair `T` of unitaries on `Dat k`, and equal to `1` when `T = 1` (no terminal rotations). -/
def path0Rot (S : TC.Sectors k D) (T : Pair (TC.Dat k)) : CMatrix (Fin D) :=
  (∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
    (T.get h : CMatrix (TC.Dat k))) + (1 - S.pathProj .zero)

/-- The terminal unitary pair of the returning box in order `π` (D7, FL-18): `V` at box `B` for
order `first` (`false`), and `U` at box `A` for order `second` (`true`). -/
def retPair (π : Bool) (θ : Theta1 k κ) : Pair (TC.Dat k) :=
  if π then θ.UA else θ.VB

/-- The target part of the regime-1 correction `C_π` (D7, FL-18): applies `V_h` (order `first`)
or `U_h` (order `second`) on path 0, controlled by `h`, and the identity elsewhere. -/
def corr1Target (S : TC.Sectors k D) (π : Bool) (θ : Theta1 k κ) : CMatrix (Fin D) :=
  path0Rot S (retPair π θ)

/-- The regime-1 correction `C_π` on control ⊗ target: `Π^C_π ⊗ corr1Target + (1 - Π^C_π) ⊗ 1`. -/
def corr1Out (S : TC.Sectors k D) (π : Bool) (θ : Theta1 k κ) : CMatrix (Fin 2 × Fin D) :=
  (Matrix.single (orderCtrl π) (orderCtrl π) 1 : CMatrix (Fin 2)) ⊗ₖ corr1Target S π θ +
    (1 - Matrix.single (orderCtrl π) (orderCtrl π) 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))

/-- **The regime-1 correction `C_π`** (D7, FL-18) on output ⊗ reference: `corr1Out S π θ ⊗ 1_{Ref}`.
The corrected purified output is `(outRefOp P _ _ (corr1 S π θ))ᴴ *ᵥ v_π`. -/
def corr1 (S : TC.Sectors k D) (π : Bool) (θ : Theta1 k κ) :
    CMatrix ((Fin 2 × Fin D) × Ref k) :=
  corr1Out S π θ ⊗ₖ (1 : CMatrix (Ref k))

/-- The projector `Π^C_c Π_0` onto control value `c` and target path `0` on output ⊗ reference. -/
def ctrlPath0Proj (S : TC.Sectors k D) (c : Fin 2) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  ((Matrix.single c c 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) ⊗ₖ (1 : CMatrix (Ref k))

namespace LCScoreAux

theorem star_ofReal_sqrt_mul {s : ℝ} (hs : 0 ≤ s) :
    star (Real.sqrt s : ℂ) * (Real.sqrt s : ℂ) = (s : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hs]

theorem ofReal_sqrt_mul_star {s : ℝ} (hs : 0 ≤ s) :
    (Real.sqrt s : ℂ) * star (Real.sqrt s : ℂ) = (s : ℂ) := by
  rw [mul_comm]
  exact star_ofReal_sqrt_mul hs

theorem star_inv_sqrt_mul {s : ℝ} (hs : 0 ≤ s) :
    star (Real.sqrt s : ℂ)⁻¹ * (Real.sqrt s : ℂ)⁻¹ = (s : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hs]

theorem single_mul_single_path (i j j' l : TC.Path) (a b : ℂ) :
    Matrix.single i j a * Matrix.single j' l b =
      if j = j' then Matrix.single i l (a * b) else 0 := by
  split_ifs with h
  · subst h; exact Matrix.single_mul_single_same a i j l b
  · exact Matrix.single_mul_single_of_ne a i j j' h b

theorem single_mul_single_fin2 (i j j' l : Fin 2) (a b : ℂ) :
    Matrix.single i j a * Matrix.single j' l b =
      if j = j' then Matrix.single i l (a * b) else 0 := by
  split_ifs with h
  · subst h; exact Matrix.single_mul_single_same a i j l b
  · exact Matrix.single_mul_single_of_ne a i j j' h b

theorem coreOp_sum_mid {k D : ℕ} (S : TC.Sectors k D) (P : Matrix TC.Path TC.Path ℂ)
    (A : Matrix (TC.Dat k) (TC.Dat k) ℂ) {β : Type*} (s : Finset β)
    (f : β → Matrix (Fin 2) (Fin 2) ℂ) :
    S.coreOp P (∑ a ∈ s, f a) A = ∑ a ∈ s, S.coreOp P (f a) A :=
  map_sum (AddMonoidHom.mk' (fun Q => S.coreOp P Q A) (fun Q Q' => S.coreOp_add_mid P Q Q' A)) f s

theorem continuous_coreOp {k D : ℕ} {Θ : Type*} [TopologicalSpace Θ] (S : TC.Sectors k D)
    (P : Matrix TC.Path TC.Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    {A : Θ → Matrix (TC.Dat k) (TC.Dat k) ℂ} (hA : Continuous A) :
    Continuous fun θ => S.coreOp P Q (A θ) := by
  refine continuous_matrix fun i j => ?_
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨a, rfl⟩
  · rcases S.lvl_or_unusedLvl j with ⟨x', h', u', rfl⟩ | ⟨b, rfl⟩
    · simp only [TC.Sectors.coreOp_apply_lvl_lvl]
      exact continuous_const.mul (continuous_const.mul (hA.matrix_elem u u'))
    · simp only [TC.Sectors.coreOp_apply_unusedLvl_right]
      exact continuous_const
  · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]
    exact continuous_const

end LCScoreAux

theorem path0Rot_one (S : TC.Sectors k D) : path0Rot S (1 : Pair (TC.Dat k)) = 1 := by
  have hget : ∀ h : Fin 2, ((1 : Pair (TC.Dat k)).get h : CMatrix (TC.Dat k)) = 1 := by
    intro h; fin_cases h <;> rfl
  simp only [path0Rot, hget]
  rw [← LCScoreAux.coreOp_sum_mid, Matrix.sum_single_one]
  exact add_sub_cancel (S.pathProj .zero) 1

/-- With no terminal rotations (`U = V = 1`, fixed error), the target correction is `1`. -/
theorem corr1Target_one (S : TC.Sectors k D) (π : Bool) (t : TC.HiddenTriple (TC.Dat k) κ) :
    corr1Target S π (t, (1, 1)) = 1 := by
  cases π <;> exact path0Rot_one S

theorem corr1Out_one (S : TC.Sectors k D) (π : Bool) (t : TC.HiddenTriple (TC.Dat k) κ) :
    corr1Out S π (t, (1, 1)) = 1 := by
  rw [corr1Out, corr1Target_one, ← Matrix.add_kronecker,
    show (Matrix.single (orderCtrl π) (orderCtrl π) (1 : ℂ) : CMatrix (Fin 2)) +
      (1 - Matrix.single (orderCtrl π) (orderCtrl π) 1) = 1 by abel,
    Matrix.one_kronecker_one]

/-- With no terminal rotations (`U = V = 1`, fixed error), `C_π = 1`. -/
theorem corr1_one (S : TC.Sectors k D) (π : Bool) (t : TC.HiddenTriple (TC.Dat k) κ) :
    corr1 S π (t, (1, 1)) = 1 := by
  rw [corr1, corr1Out_one, Matrix.one_kronecker_one]

theorem path0Rot_mem_unitaryGroup (S : TC.Sectors k D) (T : Pair (TC.Dat k)) :
    path0Rot S T ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  set A := ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
    (T.get h : CMatrix (TC.Dat k))
  set P := S.pathProj .zero
  have hAP : A * (1 - P) = 0 := by
    have hP0 : ∀ h : Fin 2,
        S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
          (T.get h : CMatrix (TC.Dat k)) * (1 - P) = 0 := fun h => by
      rw [mul_sub, Matrix.mul_one, show P = S.coreOp (Matrix.single .zero .zero 1) 1 1 from rfl,
        TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one, mul_one, mul_one,
        sub_self]
    simp only [A, Finset.sum_mul, hP0, Finset.sum_const_zero]
  have hPA : (1 - P) * Aᴴ = 0 := by
    have := congrArg Matrix.conjTranspose hAP
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      P, TC.Sectors.conjTranspose_pathProj, Matrix.conjTranspose_zero] using this
  have hAA : A * Aᴴ = P := by
    have hterm : ∀ h h' : Fin 2,
        S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
            (T.get h : CMatrix (TC.Dat k)) *
          (S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h' h' 1)
            (T.get h' : CMatrix (TC.Dat k)))ᴴ =
        if h = h' then
          S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) 1
        else 0 := by
      intro h h'
      rw [TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
        star_one, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one,
        LCScoreAux.single_mul_single_fin2]
      by_cases hh : h = h'
      · subst hh
        have hu := Matrix.mem_unitaryGroup_iff.mp (T.get h).2
        rw [Matrix.star_eq_conjTranspose] at hu
        rw [if_pos rfl, if_pos rfl, mul_one, hu]
      · rw [if_neg hh, if_neg hh, TC.Sectors.coreOp_zero_mid]
    rw [show A * Aᴴ = ∑ h : Fin 2, ∑ h' : Fin 2,
        S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
            (T.get h : CMatrix (TC.Dat k)) *
          (S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h' h' 1)
            (T.get h' : CMatrix (TC.Dat k)))ᴴ by
      simp only [A, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm]
    simp_rw [hterm]
    calc ∑ h : Fin 2, ∑ h' : Fin 2,
            (if h = h' then S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) 1 else 0)
        = ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) 1 := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_eq_single h]
          · simp
          · intro h' _ hh'; simp [Ne.symm hh']
          · intro hm; exact absurd (Finset.mem_univ _) hm
      _ = P := by
          rw [← LCScoreAux.coreOp_sum_mid, Matrix.sum_single_one]
          rfl
  have hPh : (1 - P)ᴴ = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, TC.Sectors.conjTranspose_pathProj]
  have hPP : (1 - P) * (1 - P)ᴴ = 1 - P := by
    have hPi : P * P = P := TC.Sectors.pathProj_mul_pathProj_self S .zero
    rw [hPh]
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hPi]
    abel
  change (A + (1 - P)) * (A + (1 - P))ᴴ = 1
  rw [Matrix.conjTranspose_add, add_mul, mul_add, mul_add, hAA, hPP, hPh, hAP, hPA, add_zero,
    zero_add, add_sub_cancel]

theorem corr1Target_mem_unitaryGroup (S : TC.Sectors k D) (π : Bool) (θ : Theta1 k κ) :
    corr1Target S π θ ∈ Matrix.unitaryGroup (Fin D) ℂ :=
  path0Rot_mem_unitaryGroup S (retPair π θ)

theorem corr1Out_mem_unitaryGroup (S : TC.Sectors k D) (π : Bool) (θ : Theta1 k κ) :
    corr1Out S π θ ∈ Matrix.unitaryGroup (Fin 2 × Fin D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  set q : CMatrix (Fin 2) := Matrix.single (orderCtrl π) (orderCtrl π) 1
  set U := corr1Target S π θ
  have hqh : qᴴ = q := by simp [q]
  have hqq : q * q = q := by simp [q, Matrix.single_mul_single_same]
  have hq1 : q * (1 - q) = 0 := by rw [mul_sub, mul_one, hqq, sub_self]
  have h1q : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hqq, sub_self]
  have h11 : (1 - q) * (1 - q) = 1 - q := by
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hqq]
    abel
  have hU : U * Uᴴ = 1 := by
    have h0 := Matrix.mem_unitaryGroup_iff.mp (corr1Target_mem_unitaryGroup S π θ)
    rwa [Matrix.star_eq_conjTranspose] at h0
  change (q ⊗ₖ U + (1 - q) ⊗ₖ (1 : CMatrix (Fin D))) *
    (q ⊗ₖ U + (1 - q) ⊗ₖ (1 : CMatrix (Fin D)))ᴴ = 1
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_one, hqh,
    add_mul, mul_add, mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hqq, hq1, h1q, h11, hU,
    Matrix.one_mul, Matrix.one_mul, Matrix.zero_kronecker, Matrix.zero_kronecker, add_zero, zero_add,
    ← Matrix.add_kronecker, add_sub_cancel, Matrix.one_kronecker_one]

/-- `C_π` is unitary (D7). -/
theorem corr1_mem_unitaryGroup (S : TC.Sectors k D) (π : Bool) (θ : Theta1 k κ) :
    corr1 S π θ ∈ Matrix.unitaryGroup ((Fin 2 × Fin D) × Ref k) ℂ := by
  have h1 := Matrix.mem_unitaryGroup_iff.mp (corr1Out_mem_unitaryGroup S π θ)
  rw [Matrix.star_eq_conjTranspose] at h1
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, corr1,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, h1,
    Matrix.mul_one, Matrix.one_kronecker_one]

theorem continuous_path0Rot (S : TC.Sectors k D) : Continuous (path0Rot S) := by
  unfold path0Rot
  refine (continuous_finsetSum _ fun h _ => ?_).add continuous_const
  exact LCScoreAux.continuous_coreOp S _ _ (continuous_subtype_val.comp (continuous_pair_get h))

theorem continuous_corr1Target (S : TC.Sectors k D) (π : Bool) :
    Continuous fun θ : Theta1 k κ => corr1Target S π θ := by
  cases π
  · exact (continuous_path0Rot S).comp (continuous_snd.comp continuous_snd)
  · exact (continuous_path0Rot S).comp (continuous_fst.comp continuous_snd)

theorem continuous_corr1 (S : TC.Sectors k D) (π : Bool) :
    Continuous fun θ : Theta1 k κ => corr1 S π θ := by
  refine continuous_matrix fun ⟨⟨C, x⟩, r⟩ ⟨⟨C', x'⟩, r'⟩ => ?_
  simp only [corr1, corr1Out, Matrix.kroneckerMap_apply, Matrix.add_apply]
  exact ((continuous_const.mul ((continuous_corr1Target S π).matrix_elem x x')).add
    continuous_const).mul continuous_const

/-- `path0Rot S T` commutes with `Z_h` (`S.Zh` is diagonal in `h`). -/
theorem path0Rot_mul_Zh (S : TC.Sectors k D) (T : Pair (TC.Dat k)) :
    path0Rot S T * S.Zh = S.Zh * path0Rot S T := by
  have hdiag : ∀ h : Fin 2,
      (Matrix.single h h 1 : CMatrix (Fin 2)) * !![1, 0; 0, -1] =
        !![1, 0; 0, -1] * Matrix.single h h 1 := by
    intro h; ext i j; fin_cases h <;> fin_cases i <;> fin_cases j <;> simp
  have hterm : ∀ h : Fin 2,
      S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) (T.get h : CMatrix (TC.Dat k)) *
        S.Zh =
      S.Zh * S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
        (T.get h : CMatrix (TC.Dat k)) := by
    intro h
    rw [TC.Sectors.Zh, TC.Sectors.coreOp_mul_qubitOp, TC.Sectors.qubitOp_mul_coreOp, hdiag h]
  have hp : (1 - S.pathProj .zero) * S.Zh = S.Zh * (1 - S.pathProj .zero) := by
    rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, (S.commute_Zh_pathProj .zero).eq]
  simp only [path0Rot, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, hterm, hp]

/-- `C_π` commutes with `Σ = Z_h Z_{h'}` (used in `TCRegimeLow.no_flips`). -/
theorem corr1_mul_parityZ (S : TC.Sectors k D) (π : Bool) (θ : Theta1 k κ) :
    corr1 S π θ * parityZ S = parityZ S * corr1 S π θ := by
  have hout : corr1Out S π θ * ((1 : CMatrix (Fin 2)) ⊗ₖ S.Zh) =
      ((1 : CMatrix (Fin 2)) ⊗ₖ S.Zh) * corr1Out S π θ := by
    simp only [corr1Out, add_mul, mul_add, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul]
    rw [corr1Target, path0Rot_mul_Zh]
  simp only [corr1, parityZ, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hout]

/-- `path0Rot S T` preserves every path sector. -/
theorem path0Rot_mul_pathProj (S : TC.Sectors k D) (T : Pair (TC.Dat k)) (x : TC.Path) :
    path0Rot S T * S.pathProj x = S.pathProj x * path0Rot S T := by
  have hterm : ∀ h : Fin 2,
      S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) (T.get h : CMatrix (TC.Dat k)) *
        S.pathProj x =
      S.pathProj x * S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
        (T.get h : CMatrix (TC.Dat k)) := by
    intro h
    simp only [TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp, mul_one, one_mul,
      LCScoreAux.single_mul_single_path]
    by_cases hx : x = .zero
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  have hp : S.pathProj .zero * S.pathProj x = S.pathProj x * S.pathProj .zero := by
    by_cases hx : x = .zero
    · subst hx; rfl
    · rw [S.pathProj_mul_pathProj_of_ne (Ne.symm hx), S.pathProj_mul_pathProj_of_ne hx]
  have hsub : (1 - S.pathProj .zero) * S.pathProj x = S.pathProj x * (1 - S.pathProj .zero) := by
    rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hp]
  simp only [path0Rot, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, hterm, hsub]

/-- `C_π` commutes with `Π^C_c Π_0`. -/
theorem corr1_mul_ctrlPath0Proj (S : TC.Sectors k D) (π : Bool) (θ : Theta1 k κ) (c : Fin 2) :
    corr1 S π θ * ctrlPath0Proj S c = ctrlPath0Proj S c * corr1 S π θ := by
  have hq : (Matrix.single (orderCtrl π) (orderCtrl π) 1 : CMatrix (Fin 2)) *
      Matrix.single c c 1 =
      Matrix.single c c 1 * Matrix.single (orderCtrl π) (orderCtrl π) 1 := by
    simp only [LCScoreAux.single_mul_single_fin2]
    by_cases h : orderCtrl π = c
    · subst h; simp
    · simp [h, Ne.symm h]
  have hq' : (1 - Matrix.single (orderCtrl π) (orderCtrl π) 1 : CMatrix (Fin 2)) *
      Matrix.single c c 1 =
      Matrix.single c c 1 * (1 - Matrix.single (orderCtrl π) (orderCtrl π) 1) := by
    rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hq]
  have hT : corr1Target S π θ * S.pathProj .zero = S.pathProj .zero * corr1Target S π θ :=
    path0Rot_mul_pathProj S (retPair π θ) .zero
  have hout : corr1Out S π θ * ((Matrix.single c c 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) =
      ((Matrix.single c c 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) * corr1Out S π θ := by
    simp only [corr1Out, add_mul, mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, hq, hq', hT]
  simp only [corr1, ctrlPath0Proj, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hout]

theorem ctrlPath0Proj_isHermitian (S : TC.Sectors k D) (c : Fin 2) :
    (ctrlPath0Proj S c).IsHermitian := by
  change (ctrlPath0Proj S c)ᴴ = ctrlPath0Proj S c
  simp [ctrlPath0Proj, Matrix.conjTranspose_kronecker]

theorem ctrlPath0Proj_mul_self (S : TC.Sectors k D) (c : Fin 2) :
    ctrlPath0Proj S c * ctrlPath0Proj S c = ctrlPath0Proj S c := by
  simp [ctrlPath0Proj, ← Matrix.mul_kronecker_mul, Matrix.single_mul_single_same]

end Corrections

/-! ### The two-sided test operator `Y_test` (C27) -/

section ScoreTest

variable {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **The two-sided score test operator** `Y_test = (C_first ⊗ 1) · liftDataRef (scoreOp θ) ·
(C_second ⊗ 1)ᴴ` on `Fin D × (Dat k × Fin 2)` (LC C27): its two-sided control test
`twoSidedOp (scoreTestY S θ)` reads `Re Tr (scoreOp θ * f)` on the control-Bell input. -/
def scoreTestY (S : TC.Sectors k D) (θ : Theta1 k κ) :
    CMatrix (Fin D × (TC.Dat k × Fin 2)) :=
  (corr1Target S false θ ⊗ₖ (1 : CMatrix (TC.Dat k × Fin 2))) *
    liftDataRef S (scoreOp θ) *
    (corr1Target S true θ ⊗ₖ (1 : CMatrix (TC.Dat k × Fin 2)))ᴴ

namespace LCScoreAux

theorem corr1_apply {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) (π : Bool) (θ : Theta1 k κ)
    (C : Fin 2) (x : Fin D) (c : Fin 2) (r : TC.Dat k × Fin 2)
    (C' : Fin 2) (x' : Fin D) (c' : Fin 2) (r' : TC.Dat k × Fin 2) :
    corr1 S π θ ((C, x), (c, r)) ((C', x'), (c', r')) =
      if C = C' ∧ c = c' ∧ r = r' then
        if C = orderCtrl π then corr1Target S π θ x x' else (1 : CMatrix (Fin D)) x x'
      else 0 := by
  simp only [corr1, corr1Out, Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.single_apply, Prod.mk.injEq]
  by_cases hC : C = C' <;> by_cases hc : c = c' <;> by_cases hr : r = r'
  · subst hC; subst hc; subst hr
    by_cases hπ : C = orderCtrl π <;> simp [hπ, eq_comm]
  · simp [hC, hc, hr]
  · simp [hC, hc, hr]
  · simp [hC, hc, hr]
  · have hne : ¬(orderCtrl π = C ∧ orderCtrl π = C') := fun ⟨h1, h2⟩ => hC (h1.symm.trans h2)
    simp [hC, hne]
  · simp [hC, hc, hr]
  · simp [hC, hc, hr]
  · simp [hC, hc, hr]

end LCScoreAux

/-- Conjugation identity: `|0⟩⟨1|_C ⊗ 1_c ⊗ Y_test = C_first (|0⟩⟨1|_C ⊗ 1_c ⊗ liftDataRef T)
C_secondᴴ`. -/
theorem ctrlCrossOp_scoreTestY (S : TC.Sectors k D) (θ : Theta1 k κ) :
    ctrlCrossOp (scoreTestY S θ) =
      corr1 S false θ * ctrlCrossOp (liftDataRef S (scoreOp θ)) * (corr1 S true θ)ᴴ := by
  ext ⟨⟨C, x⟩, ⟨c, r⟩⟩ ⟨⟨C', y⟩, ⟨c', r'⟩⟩
  have h1 : ∀ (C' : Fin 2) (y : Fin D) (c' : Fin 2) (r' : TC.Dat k × Fin 2),
      (corr1 S false θ * ctrlCrossOp (liftDataRef S (scoreOp θ)))
        ((C, x), (c, r)) ((C', y), (c', r')) =
      if C = 0 ∧ C' = 1 ∧ c = c' then
        ∑ x₁ : Fin D, corr1Target S false θ x x₁ * liftDataRef S (scoreOp θ) (x₁, r) (y, r')
      else 0 := by
    intro C' y c' r'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := Fin D),
      Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := TC.Dat k × Fin 2),
      LCScoreAux.corr1_apply, ctrlCrossOp, Matrix.of_apply, orderCtrl]
    rw [Finset.sum_eq_single C]
    · simp only [true_and, Bool.false_eq_true, ↓reduceIte]
      by_cases hC : C = 0
      · subst hC
        simp only [↓reduceIte, true_and]
        by_cases hC' : C' = 1
        · subst hC'
          by_cases hc : c = c'
          · subst hc
            simp only [and_self, ↓reduceIte]
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.sum_eq_single c]
            · simp only [true_and]
              rw [Finset.sum_eq_single r]
              · simp
              · intro r₁ _ hr₁; simp [Ne.symm hr₁]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro c₁ _ hc₁; exact Finset.sum_eq_zero fun r₁ _ => by simp [Ne.symm hc₁]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp [hc]
        · simp [hC']
      · simp [hC]
    · intro C₁ _ hC₁
      exact Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun c₁ _ =>
        Finset.sum_eq_zero fun r₁ _ => by simp [Ne.symm hC₁]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hrhs_eq :
      ∑ a : Fin 2 × Fin D, ∑ b : Ref k,
        (corr1 S false θ * ctrlCrossOp (liftDataRef S (scoreOp θ))) ((C, x), (c, r)) (a, b) *
          (corr1 S true θ)ᴴ (a, b) ((C', y), (c', r')) =
      ∑ C₂ : Fin 2, ∑ x₂ : Fin D, ∑ c₂ : Fin 2, ∑ r₂ : TC.Dat k × Fin 2,
        (if C = 0 ∧ C₂ = 1 ∧ c = c₂ then
          ∑ x₁ : Fin D, corr1Target S false θ x x₁ * liftDataRef S (scoreOp θ) (x₁, r) (x₂, r₂)
        else 0) *
        star (if C' = C₂ ∧ c' = c₂ ∧ r' = r₂ then
          if C' = 1 then corr1Target S true θ y x₂ else (1 : CMatrix (Fin D)) y x₂
        else 0) := by
    refine Fintype.sum_prod_type _ |>.trans (Finset.sum_congr rfl fun C₂ _ =>
      Finset.sum_congr rfl fun x₂ _ =>
        Fintype.sum_prod_type _ |>.trans (Finset.sum_congr rfl fun c₂ _ =>
          Finset.sum_congr rfl fun r₂ _ => ?_))
    rw [h1, Matrix.conjTranspose_apply, LCScoreAux.corr1_apply, orderCtrl]
    simp only [↓reduceIte]
  rw [hrhs_eq]
  by_cases hcond : C = 0 ∧ C' = 1 ∧ c = c'
  · obtain ⟨rfl, rfl, rfl⟩ := hcond
    simp only [ctrlCrossOp, Matrix.of_apply, and_self, ↓reduceIte, true_and]
    rw [Finset.sum_eq_single 1]
    · simp only [true_and]
      calc scoreTestY S θ (x, r) (y, r')
          = ∑ x₂ : Fin D, ∑ r₂ : TC.Dat k × Fin 2,
              (∑ x₁ : Fin D, ∑ r₁ : TC.Dat k × Fin 2,
                (corr1Target S false θ x x₁ * (1 : CMatrix (TC.Dat k × Fin 2)) r r₁) *
                  liftDataRef S (scoreOp θ) (x₁, r₁) (x₂, r₂)) *
              (star (corr1Target S true θ y x₂) *
                star ((1 : CMatrix (TC.Dat k × Fin 2)) r' r₂)) := by
            simp only [scoreTestY, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.kroneckerMap_apply, Fintype.sum_prod_type (α₁ := Fin D) (α₂ := TC.Dat k × Fin 2),
              star_mul']
        _ = ∑ x₂ : Fin D, (∑ x₁ : Fin D, corr1Target S false θ x x₁ *
              liftDataRef S (scoreOp θ) (x₁, r) (x₂, r')) *
              star (corr1Target S true θ y x₂) := by
            refine Finset.sum_congr rfl fun x₂ _ => ?_
            rw [Finset.sum_eq_single r']
            · simp only [Matrix.one_apply_eq, star_one, mul_one]
              congr 1
              refine Finset.sum_congr rfl fun x₁ _ => ?_
              rw [Finset.sum_eq_single r]
              · simp
              · intro r₁ _ hr₁; simp [Matrix.one_apply_ne (Ne.symm hr₁)]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro r₂ _ hr₂; simp [Matrix.one_apply_ne (Ne.symm hr₂)]
            · intro hm; exact absurd (Finset.mem_univ _) hm
        _ = _ := by
            symm
            refine Finset.sum_congr rfl fun x₂ _ => ?_
            rw [Finset.sum_eq_single c]
            · rw [Finset.sum_eq_single r']
              · simp
              · intro r₂ _ hr₂; simp [Ne.symm hr₂]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro c₂ _ hc₂; exact Finset.sum_eq_zero fun r₂ _ => by simp [Ne.symm hc₂]
            · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro C₂ _ hC₂; exact Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun c₂ _ =>
        Finset.sum_eq_zero fun r₂ _ => by simp [hC₂]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [ctrlCrossOp, Matrix.of_apply, if_neg hcond]
    symm
    refine Finset.sum_eq_zero fun C₂ _ => Finset.sum_eq_zero fun x₂ _ =>
      Finset.sum_eq_zero fun c₂ _ => Finset.sum_eq_zero fun r₂ _ => ?_
    by_cases h1c : C = 0 ∧ C₂ = 1 ∧ c = c₂
    · by_cases h2c : C' = C₂ ∧ c' = c₂ ∧ r' = r₂
      · exfalso; exact hcond ⟨h1c.1, h2c.1.trans h1c.2.1, h1c.2.2.trans h2c.2.1.symm⟩
      · simp [h2c]
    · simp [h1c]

section TestNorm

open scoped Matrix.Norms.L2Operator

/-- **C27**: the two-sided score test operator is a contraction, `‖scoreTestY S θ‖ ≤ 1`. -/
theorem norm_scoreTestY_le (S : TC.Sectors k D) (θ : Theta1 k κ) : ‖scoreTestY S θ‖ ≤ 1 := by
  have hU : ∀ π : Bool,
      corr1Target S π θ ⊗ₖ (1 : CMatrix (TC.Dat k × Fin 2)) ∈
        Matrix.unitaryGroup (Fin D × (TC.Dat k × Fin 2)) ℂ := fun π => by
    have h0 := Matrix.mem_unitaryGroup_iff.mp (corr1Target_mem_unitaryGroup S π θ)
    rw [Matrix.star_eq_conjTranspose] at h0
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, h0, Matrix.mul_one,
      Matrix.one_kronecker_one]
  have hLf := LCScoreAux.norm_le_one_of_unitary (hU false)
  have hRt : ‖(corr1Target S true θ ⊗ₖ (1 : CMatrix (TC.Dat k × Fin 2)))ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact LCScoreAux.norm_le_one_of_unitary (hU true)
  have hM : ‖liftDataRef S (scoreOp θ)‖ ≤ 1 :=
    (norm_liftDataRef_le S (scoreOp θ)).trans (scoreOp_norm_le θ)
  calc ‖scoreTestY S θ‖
      ≤ ‖(corr1Target S false θ ⊗ₖ (1 : CMatrix (TC.Dat k × Fin 2))) *
          liftDataRef S (scoreOp θ)‖ *
        ‖(corr1Target S true θ ⊗ₖ (1 : CMatrix (TC.Dat k × Fin 2)))ᴴ‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖corr1Target S false θ ⊗ₖ (1 : CMatrix (TC.Dat k × Fin 2))‖ *
          ‖liftDataRef S (scoreOp θ)‖) *
        ‖(corr1Target S true θ ⊗ₖ (1 : CMatrix (TC.Dat k × Fin 2)))ᴴ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * 1) * 1 :=
        mul_le_mul (mul_le_mul hLf hM (norm_nonneg _) zero_le_one) hRt
          (norm_nonneg _) (by norm_num)
    _ = 1 := by norm_num

end TestNorm

end ScoreTest

end
end Indefinite.LC
