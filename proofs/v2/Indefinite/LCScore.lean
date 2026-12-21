import Indefinite.LCScoreA

/-!
# The regime-1 ideal cross block and circuit score (`LCScore`)

The interference score of the regime-1 family `fam1` (LC C26–C27; LApp `[L2]`), written once in
the two-list form with general hidden-row index `κ` (master plan R5, R14).  This covers all three
settings of the paper:

* equal budgets (`r_h = n`, `p_A = p_B = p`, `η_A = η_B = η`, `r = 1`: `force.tex`, `sec:both`,
  ideal mean `p η² / 8`);
* two lists (`r_h = n`, `TC.LowParams`: `unequal.tex`, `[S4]`, ideal mean `√(π_β π_c) η_β η_c / 8`,
  where `π_x = r p_x`);
* fixed error (`r_h = ⌈ρn⌉`, `p = 1`, `r = 1`, no terminal rotations `U = V = 1`: `locations.tex`,
  `app:locations` second setting, `[X1]`, ideal mean `η² (n / (n + r_h))³`).

The score test operator `scoreOp`, the path-0 lift `liftDataRef`, the regime-1 corrections `corr1`,
the projector `ctrlPath0Proj` and the two-sided test operator `scoreTestY` are in `LCScoreA`
(imported and re-exported here; consumers import only `LCScore`).

**Paper.**  Appendix B (`sections/force.tex`), `sec:both`, eq. `(cross)` and the paragraph after
it: for the ideal switch `f^{id}_{ai,gj} = p η² X_{aj} Ȳ_{gi} ‖Z‖²_HS / n³`; testing against
`X̄_{aj} Y_{gi}` gives ideal mean `p η² / 8` and circuit score at least `p η² / 8 - 2ε`; no flips
occur on the ideal output (`Σ = +1`, `X_h X_{h'} = +1`).  Appendix C (`sections/locations.tex`,
`app:locations`), eq. `(score)`: general `r_h` gives `p η² (n / (n + r_h))³ - 2ε`, and
`‖ψ_π‖² ≤ π_x + ε`.  Appendix F (`sections/unequal.tex`, `app:separate`): two lists with
activation `r = c/b`, where an inactive call at `B` leaves the final path at `1` in both orders,
giving ideal score `√(π_β π_c) η_β η_c / 8`.

**Plan.**  Tier C outline Part 5.3, row `LCScore` (deps `LCFamily1`; LC C26–C27,
LApp `[L2]`), R5 (two-list from the start), R14 (`TCHaarBlocks` provides the Haar block moments),
R21 (family-member error hypotheses specialised from `ErrLE`); lower-bound outline C26–C27,
FL-18, FL-25 and §5.4 entry `LCScore` (`scoreOp`, `scoreOp_norm_le`, `ideal_cross`,
`ideal_score_mean`, `circuit_score`); lower-bound appendix outline `[L2]`, `[X1]`, §5.3
(`LAppScoreLow`: `crossBlockOf`, `idealScore_eq`, `score_ge`; `LAppOrderedMass`), §5.6
(`LAppFixedScore`).

Consumers:
* `TCRegimeLow`: `ideal1_parityZ_branch`, `ideal1_parityZ_trace`, `ideal1_parityZ_trace_corr`,
  `ideal1_parityX_branch`, `ideal1_parityX_trace` (for `no_flips` / C32.2 and `minus_part_le` / C7);
* `LAppOrderedMass`: `circuitCross`, `circuitScore`, `circuitScore_eq_sum`, `circuit_score_low`,
  `circuit_score_low_of_error`, `circuit1_path0_mass_le`;
* `LAppFixedScore`: `corr1_one`, `corr1W_one`, `circuit_score_fixed`, `circuit_score_fixed_of_error`.

## Conventions

* Boxes are `boxA1 S pA ηA θ` (`r_A = 1`) and `boxB1 S pB ηB r θ` (`r_B = r`) of `LCFamily1`, on
  `Theta1 k κ = TC.HiddenTriple (Dat k) κ × (Pair (Dat k) × Pair (Dat k))` with Haar law `mu1 k κ`.
* The corrected ideal branch is `ideal1W S pA ηA pB ηB r π θ ab = (corr1 S π θ)ᴴ *ᵥ idealBranch …`
  and the corrected purified circuit output is `corr1W P S pA ηA pB ηB r π θ =
  (outRefOp P _ _ (corr1 S π θ))ᴴ *ᵥ final …`.
* The cross block `f = Tr_rest |ψ_second⟩⟨ψ_first|` (`idealCross`, `circuitCross`) is a matrix on
  `Dat k × Dat k` (`(F, R)`), tracing out `(Junk, c, h, h', Env)` on the path-0, correct-control
  slice (`C = 1` in order `second`, `C = 0` in order `first`).  On `basisInput S π`, the `c = 1`
  term vanishes (`circuitCross_apply_c0`).
* The score is `Tr (scoreOp θ * f) = ∑_{a,i,g,j} star (X a j) * Y g i * f (a, i) (g, j)`
  (`idealScore`, `circuitScore`).  At fixed error, setting `θ = (t, (1, 1))` drops the terminal
  rotations (`corr1_one`, `corr1W_one`).

## Main statements

* Ideal switch: `ideal1W_first_apply`, `ideal1W_second_apply`, `ideal1_parityX_branch`,
  `ideal1_parityX_trace` (C7), `ideal1_parityZ_branch`, `ideal1_parityZ_branch_uncorr`,
  `ideal1_parityZ_trace`, `ideal1_parityZ_trace_corr` (`no_flips`), `ideal1_path0_mass`;
* **C26 / `[L2](1)-(3)`**: `ideal_cross` (`eq:cross`), `idealScore_eq`, `idealScore_eq_twoSided`;
* Circuit score & path-0 mass: `corr1W_one`, `circuitCross_apply_c0`, `circuitScore_eq_sum`,
  `circuitScore_eq_corr1W_inner`, `circuitScore_eq_inner`, `continuous_corr1W`,
  `continuous_circuitCross`, `continuous_circuitScore`, `integrable_circuitScore`,
  `re_integral_circuitScore`, `circuit1_path0_mass_le_of_error`, `circuit1_path0_mass_le`,
  `circuitScore_close_of_error`, `circuitScore_close`;
* **C26 / `[L2](4)`** (ideal means): `ideal_score_mean_gen`, `ideal_score_mean_twoList`,
  `ideal_score_mean_low`, `ideal_score_mean`;
* **C27 / `[L2]` / `[X1]`** (circuit lower bounds): `circuit_score_of_error`, `circuit_score_gen`,
  `circuit_score_twoList`, `circuit_score_low_of_error`, `circuit_score_low`, `circuit_score`,
  `circuit_score_fixedPair_of_error`, `circuit_score_fixedPair`, `circuit_score_fixed_of_error`,
  `circuit_score_fixed`.

## Proof route

* `ideal1W_first_apply`, `ideal1W_second_apply`: unfold `ideal1W`, `idealBranch`,
  `switchKrausFull`, `TC.EnvBox.krausOf_iso`, `TC.EnvBox.kraus_apply`; expand the Kraus operators
  over `Br1.sum_univ` (avoiding case analysis on `Lab1`).  On path 0 input `|0, h', j⟩`, `boxA1`'s
  `idle` branch is `0` (`Real.sqrt (1 - 1) = 0`), so only `.out` survives at the outward box; at
  the returning box, `B`'s `idle` branch stays on path `1` (or in order `second`, `B`'s `idle`
  leaves path `0`, which `A.out` then sends to path `1`), so only `.ret` lands on path `0`.  Then
  `(corr1 S π θ)ᴴ` cancels `θ.VB.get h` (first) or `θ.UA.get h` (second) on path `0`, leaving
  `(√(2 * 2^k))⁻¹ (2^k)⁻¹ √r √p` times the sum of products of environment vectors.
* `ideal1_parityX_branch`, `ideal1_parityZ_branch`: expand `ideal1W` on all four sectors
  (`S.lvl_or_unusedLvl`, paths `zero, one, bot` and `unusedLvl`).  On every path, `h` passes
  unchanged (`box1`'s `.out`, `.fail`, `.idle` act as `1` on `h`, and on path `0` the correction
  `corr1` removes `VB_h` / `UA_h`), so every entry at `(path, h, d)` and `(c, r, h')` has `h = h'`
  with amplitude independent of `h`; hence both `X_h X_{h'}` and `Z_h Z_{h'}` fix every branch.
  `ideal1_parityX_trace`, `ideal1_parityZ_trace`: from `ideal_expect` and `ideal1_parity*_branch`.
* `ideal1_path0_mass`: `ideal_expect` with `ctrlPath0Proj`; commute `corr1` across
  `ctrlPath0Proj` (`corr1_mul_ctrlPath0Proj`) to rewrite in terms of `ideal1W`, substitute
  `ideal1W_first_apply` / `ideal1W_second_apply`, and contract the sums over `κA`, `κB` using
  `envP_orthonormal` and `envC_orthonormal` (`r * p * n³ / n³ = r * p`).
* `ideal_cross`: substitute `ideal1W_first_apply` and `ideal1W_second_apply` into `idealCross`;
  summing over `c, h, h'` cancels the `2` in `(√(2 * 2^k))⁻²`; summing over `κA` gives
  `inner_envP_envC` (`ηA X_{aj} conj(Z_{uv})`) and over `κB` gives `star` of
  `inner_envP_envC_transpose` (`ηB conj(Y_{gi}) Z_{uv}`); summing `star (Z_{uv}) * Z_{uv}` gives
  `TC.ofReal_hsNormSq θ.Z`.
* `idealScore_eq`: `Matrix.trace`, `scoreOp_apply`, `ideal_cross`, `TC.ofReal_hsNormSq` for
  `θ.X` and `θ.Y`, `TC.blockScore`, `TC.card_dat`.
* `idealScore_eq_twoSided`: `ideal_twoSided`, `ctrlCrossOp_scoreTestY`, and expand the trace of
  `scoreOp θ * idealCross`.
* `circuitCross_apply_c0`: `Fin.sum_univ_two` on `c`; the `c = 1` term vanishes because `corr1`
  preserves `c` and `final_basisInput_of_ne` kills `c = 1`.
* `circuitScore_eq_sum`: `Matrix.trace`, `Matrix.mul_apply`, `Fintype.sum_prod_type`,
  `scoreOp_apply`, `Finset.sum_comm`.
* `circuitScore_eq_corr1W_inner`, `circuitScore_eq_inner`: expand `outRefOp`, `ctrlCrossOp`,
  `liftDataRef` via `S.sum_eq` and `TC.Path.sum_univ`, then `ctrlCrossOp_scoreTestY` and
  `outRefOp_mul`, `outRefOp_conjTranspose`.
* `continuous_corr1W`, `continuous_circuitCross`, `continuous_circuitScore`: `continuous_corr1`,
  `Family.continuous_final` (or `continuous_boxA1_iso`, `continuous_boxB1_iso` with `final`
  polynomial), `continuous_scoreOp`, finite sums and products.
* `circuit1_path0_mass_le_of_error`, `circuitScore_close_of_error`: turn `basisInput S π` /
  `bellInput S` into a `QIT.State` (`PureVector.state`, norm `1` by `basisInput_norm` /
  `bellInput_norm`), apply `TC.proj_mass_le` / `TC.expect_close` with `refEmb S` and `hε`,
  `LCPurified.expect_final`, `LCErrorTests.twoSided`, `LCErrorTests.norm_twoSidedOp`,
  `norm_scoreTestY_le`, `ideal1_path0_mass`, `idealScore_eq_twoSided`, `idealScore_eq`.

Private helpers go in the namespace `Indefinite.LC.LCScoreAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LC
noncomputable section

/-! ### Ideal switch: branches, parity, path-0 mass, cross block and score (C26) -/

section Ideal

variable {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

namespace LCScoreAux

theorem card_dat_fin2 (k : ℕ) : Fintype.card (TC.Dat k × Fin 2) = 2 * 2 ^ k := by
  rw [Fintype.card_prod, TC.card_dat, Fintype.card_fin, mul_comm]

theorem basisInput_apply_eq (S : TC.Sectors k D) (π : Bool) (C : Fin 2) (i : Fin D)
    (c : Fin 2) (j : TC.Dat k) (h' : Fin 2) :
    basisInput S π ((C, i), (c, j, h')) =
      if C = orderCtrl π ∧ c = 0 ∧ i = S.lvl .zero h' j then
        (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹
      else 0 := by
  rw [basisInput_apply, targetVec_apply, card_dat_fin2]
  push_cast
  split_ifs <;> simp_all

theorem corr1Target_apply_lvl_lvl (S : TC.Sectors k D) (π : Bool) (θ : Theta1 k κ)
    (py : TC.Path) (hy : Fin 2) (uy : TC.Dat k)
    (px : TC.Path) (hx : Fin 2) (ux : TC.Dat k) :
    corr1Target S π θ (S.lvl py hy uy) (S.lvl px hx ux) =
      if py = px ∧ hy = hx then
        if px = .zero then ((retPair π θ).get hx : CMatrix (TC.Dat k)) uy ux
        else if uy = ux then 1 else 0
      else 0 := by
  simp only [corr1Target, path0Rot, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply, TC.Sectors.coreOp_apply_lvl_lvl, TC.Sectors.pathProj_apply,
    TC.Sectors.lvl_inj, TC.Sectors.path_lvl, Option.some.injEq, Matrix.single_apply,
    Fin.sum_univ_two]
  cases py <;> cases px <;> fin_cases hy <;> fin_cases hx <;> simp [eq_comm]

theorem corr1Target_apply_lvl_unusedLvl (S : TC.Sectors k D) (π : Bool) (θ : Theta1 k κ)
    (py : TC.Path) (hy : Fin 2) (uy : TC.Dat k) (u : Fin (D - 6 * 2 ^ k)) :
    corr1Target S π θ (S.lvl py hy uy) (S.unusedLvl u) = 0 := by
  simp [corr1Target, path0Rot, TC.Sectors.pathProj_apply]

theorem corr1Target_apply_unusedLvl_lvl (S : TC.Sectors k D) (π : Bool) (θ : Theta1 k κ)
    (u : Fin (D - 6 * 2 ^ k)) (px : TC.Path) (hx : Fin 2) (ux : TC.Dat k) :
    corr1Target S π θ (S.unusedLvl u) (S.lvl px hx ux) = 0 := by
  simp [corr1Target, path0Rot, TC.Sectors.pathProj_apply]

theorem corr1Target_apply_unusedLvl_unusedLvl (S : TC.Sectors k D) (π : Bool) (θ : Theta1 k κ)
    (u u' : Fin (D - 6 * 2 ^ k)) :
    corr1Target S π θ (S.unusedLvl u) (S.unusedLvl u') = if u = u' then 1 else 0 := by
  simp [corr1Target, path0Rot, TC.Sectors.pathProj_apply, Matrix.one_apply]

theorem corr1_conjTranspose_mulVec_apply (S : TC.Sectors k D) (π : Bool) (θ : Theta1 k κ)
    (v : (Fin 2 × Fin D) × Ref k → ℂ) (C : Fin 2) (x : Fin D) (c : Fin 2)
    (r : TC.Dat k × Fin 2) :
    ((corr1 S π θ)ᴴ *ᵥ v) ((C, x), (c, r)) =
      if C = orderCtrl π then
        ∑ y : Fin D, star (corr1Target S π θ y x) * v ((C, y), (c, r))
      else v ((C, x), (c, r)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := Fin D),
    Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := TC.Dat k × Fin 2),
    Matrix.conjTranspose_apply, corr1_apply]
  rw [Finset.sum_eq_single C]
  · by_cases hC : C = orderCtrl π
    · simp only [if_pos hC, true_and]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro r' _ hr'; simp [hr']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro c' _ hc'; exact Finset.sum_eq_zero fun r' _ => by simp [hc']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [if_neg hC, true_and]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single r]
          · simp
          · intro r' _ hr'; simp [hr']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro c' _ hc'; exact Finset.sum_eq_zero fun r' _ => by simp [hc']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro y _ hy; exact Finset.sum_eq_zero fun c' _ =>
          Finset.sum_eq_zero fun r' _ => by simp [Matrix.one_apply_ne hy]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro C' _ hC'; exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun c' _ =>
      Finset.sum_eq_zero fun r' _ => by simp [hC']
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem corr1_conjTranspose_mulVec_lvl_zero (S : TC.Sectors k D) (π : Bool) (θ : Theta1 k κ)
    (v : (Fin 2 × Fin D) × Ref k → ℂ) (h : Fin 2) (g : TC.Dat k) (c : Fin 2)
    (r : TC.Dat k × Fin 2) :
    ((corr1 S π θ)ᴴ *ᵥ v) ((orderCtrl π, S.lvl .zero h g), (c, r)) =
      ∑ y : TC.Dat k, ((retPair π θ).get h : CMatrix (TC.Dat k))ᴴ g y *
        v ((orderCtrl π, S.lvl .zero h y), (c, r)) := by
  rw [corr1_conjTranspose_mulVec_apply, if_pos rfl, S.sum_eq, TC.Path.sum_univ]
  simp only [corr1Target_apply_unusedLvl_lvl, star_zero, zero_mul, Finset.sum_const_zero, add_zero,
    corr1Target_apply_lvl_lvl, reduceCtorEq, false_and, ↓reduceIte, true_and]
  rw [Finset.sum_eq_single h]
  · simp [Matrix.conjTranspose_apply]
  · intro h' _ hh'; exact Finset.sum_eq_zero fun y _ => by simp [hh']
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem corr1_conjTranspose_mulVec_lvl_ne_zero (S : TC.Sectors k D) (π : Bool) (θ : Theta1 k κ)
    (v : (Fin 2 × Fin D) × Ref k → ℂ) {px : TC.Path} (hpx : px ≠ .zero) (h : Fin 2)
    (g : TC.Dat k) (c : Fin 2) (r : TC.Dat k × Fin 2) :
    ((corr1 S π θ)ᴴ *ᵥ v) ((orderCtrl π, S.lvl px h g), (c, r)) =
      v ((orderCtrl π, S.lvl px h g), (c, r)) := by
  rw [corr1_conjTranspose_mulVec_apply, if_pos rfl, S.sum_eq]
  have hsum : ∑ py : TC.Path, ∑ hy : Fin 2, ∑ uy : TC.Dat k,
      star (corr1Target S π θ (S.lvl py hy uy) (S.lvl px h g)) *
        v ((orderCtrl π, S.lvl py hy uy), (c, r)) =
      v ((orderCtrl π, S.lvl px h g), (c, r)) := by
    rw [Finset.sum_eq_single px]
    · rw [Finset.sum_eq_single h]
      · rw [Finset.sum_eq_single g]
        · simp [corr1Target_apply_lvl_lvl, hpx]
        · intro uy _ huy; simp [corr1Target_apply_lvl_lvl, hpx, huy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro hy _ hhy; exact Finset.sum_eq_zero fun uy _ => by
          simp [corr1Target_apply_lvl_lvl, hhy]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro py _ hpy; exact Finset.sum_eq_zero fun hy _ => Finset.sum_eq_zero fun uy _ => by
        simp [corr1Target_apply_lvl_lvl, hpy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hsum]
  simp [corr1Target_apply_unusedLvl_lvl]

theorem corr1_conjTranspose_mulVec_unusedLvl (S : TC.Sectors k D) (π : Bool) (θ : Theta1 k κ)
    (v : (Fin 2 × Fin D) × Ref k → ℂ) (u : Fin (D - 6 * 2 ^ k)) (c : Fin 2)
    (r : TC.Dat k × Fin 2) :
    ((corr1 S π θ)ᴴ *ᵥ v) ((orderCtrl π, S.unusedLvl u), (c, r)) =
      v ((orderCtrl π, S.unusedLvl u), (c, r)) := by
  rw [corr1_conjTranspose_mulVec_apply, if_pos rfl, S.sum_eq]
  simp only [corr1Target_apply_lvl_unusedLvl, star_zero, zero_mul, Finset.sum_const_zero, zero_add,
    corr1Target_apply_unusedLvl_unusedLvl]
  rw [Finset.sum_eq_single u]
  · simp
  · intro u' _ hu'; simp [hu']
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem idealBranch_basisInput_apply {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] (S : TC.Sectors k D)
    (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    (π : Bool) (ab : LA × LB) (C : Fin 2) (x : Fin D) (c : Fin 2) (j : TC.Dat k) (h' : Fin 2) :
    idealBranch VA VB (basisInput S π) ab ((C, x), (c, j, h')) =
      if C = orderCtrl π ∧ c = 0 then
        (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ *
          (if π then TC.krausOf VA ab.1 * TC.krausOf VB ab.2
            else TC.krausOf VB ab.2 * TC.krausOf VA ab.1) x (S.lvl .zero h' j)
      else 0 := by
  simp only [idealBranch, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, switchKrausFull, Matrix.of_apply]
  rw [Finset.sum_eq_single C]
  · simp only [basisInput_apply_eq]
    cases π
    · fin_cases C
      · by_cases hc : c = 0
        · subst hc
          simp only [orderCtrl, Bool.false_eq_true, ↓reduceIte, true_and]
          rw [Finset.sum_eq_single (S.lvl .zero h' j)]
          · simp [mul_comm]
          · intro y _ hy; simp [hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp [hc]
      · simp [orderCtrl]
    · fin_cases C
      · simp [orderCtrl]
      · by_cases hc : c = 0
        · subst hc
          simp only [orderCtrl, ↓reduceIte, true_and]
          rw [Finset.sum_eq_single (S.lvl .zero h' j)]
          · simp [mul_comm]
          · intro y _ hy; simp [hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp [hc]
  · intro C' _ hC'; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hC']
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem kraus_box1_apply_lvl_zero_right (S : TC.Sectors k D) (p η r : ℝ)
    (X Z : U (TC.Dat k ⊕ κ)) (T : Pair (TC.Dat k)) (l : Lab1 k κ)
    (x : Fin D) (h' : Fin 2) (j : TC.Dat k) :
    (box1 S p η r X Z T).kraus l x (S.lvl .zero h' j) =
      match S.e x with
      | .inl (.one, h, v) =>
          if h = h' then (Real.sqrt r : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹ * envP η j v l else 0
      | .inl (.zero, h, v) =>
          if h = h' ∧ v = j then
            (Real.sqrt (1 - r) : ℂ) * (Pi.single Lab1.idle (1 : ℂ) : Lab1 k κ → ℂ) l
          else 0
      | _ => 0 := by
  rw [TC.EnvBox.kraus_apply, Matrix.sum_apply, Br1.sum_univ]
  have hret0 : ∀ u a : TC.Dat k,
      ((box1 S p η r X Z T).e (.ret u a) l • (box1 S p η r X Z T).B (.ret u a)) x
        (S.lvl .zero h' j) = 0 := by
    intro u a
    rcases S.lvl_or_unusedLvl x with ⟨px, hx, ux, rfl⟩ | ⟨uw, rfl⟩ <;> simp [box1]
  have hfail0 : ∀ u : TC.Dat k,
      ((box1 S p η r X Z T).e (.fail u) l • (box1 S p η r X Z T).B (.fail u)) x
        (S.lvl .zero h' j) = 0 := by
    intro u
    rcases S.lvl_or_unusedLvl x with ⟨px, hx, ux, rfl⟩ | ⟨uw, rfl⟩ <;> simp [box1]
  have hbot0 : ((box1 S p η r X Z T).e .bot l • (box1 S p η r X Z T).B .bot) x
      (S.lvl .zero h' j) = 0 := by
    rcases S.lvl_or_unusedLvl x with ⟨px, hx, ux, rfl⟩ | ⟨uw, rfl⟩
    · cases px <;> simp [box1, TC.Sectors.pathProj_apply]
    · simp [box1, TC.Sectors.pathProj_apply]
  have hun0 : ((box1 S p η r X Z T).e .unused l • (box1 S p η r X Z T).B .unused) x
      (S.lvl .zero h' j) = 0 := by
    rcases S.lvl_or_unusedLvl x with ⟨px, hx, ux, rfl⟩ | ⟨uw, rfl⟩ <;>
      simp [box1, TC.Sectors.unusedProj_apply]
  simp only [hret0, hfail0, hbot0, hun0, Finset.sum_const_zero, add_zero]
  rcases S.lvl_or_unusedLvl x with ⟨px, h, v, rfl⟩ | ⟨uw, rfl⟩
  · cases px with
    | bot => simp [box1]
    | one =>
      have hidle0 : ((box1 S p η r X Z T).e .idle l • (box1 S p η r X Z T).B .idle)
          (S.lvl .one h v) (S.lvl .zero h' j) = 0 := by
        simp [box1]
      rw [hidle0, add_zero, TC.Sectors.e_lvl]
      simp only [box1, Matrix.smul_apply, smul_eq_mul, TC.Sectors.coreOp_apply_lvl_lvl,
        Matrix.single_apply, true_and, ↓reduceIte, Matrix.one_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single v]
        · by_cases hh : h = h' <;> simp [hh, mul_comm, mul_assoc]
        · intro v' _ hv'; simp [hv']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro j' _ hj'; exact Finset.sum_eq_zero fun v' _ => by simp [hj']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    | zero =>
      have hout0 : ∀ j' v' : TC.Dat k,
          ((box1 S p η r X Z T).e (.out j' v') l • (box1 S p η r X Z T).B (.out j' v'))
            (S.lvl .zero h v) (S.lvl .zero h' j) = 0 := by
        intro j' v'; simp [box1]
      simp only [hout0, Finset.sum_const_zero, zero_add, TC.Sectors.e_lvl, box1,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, TC.Sectors.lvl_inj, true_and]
      by_cases hh : h = h' ∧ v = j
      · simp [hh, mul_comm]
      · simp [hh]
  · simp [box1, Matrix.one_apply]

theorem kraus_box1_apply_lvl_one_right (S : TC.Sectors k D) (p η r : ℝ)
    (X Z : U (TC.Dat k ⊕ κ)) (T : Pair (TC.Dat k)) (l : Lab1 k κ)
    (x : Fin D) (h₁ : Fin 2) (v : TC.Dat k) :
    (box1 S p η r X Z T).kraus l x (S.lvl .one h₁ v) =
      match S.e x with
      | .inl (.zero, h, g) =>
          if h = h₁ then
            (Real.sqrt r : ℂ) * (Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹ *
              ∑ a : TC.Dat k, (T.get h : CMatrix (TC.Dat k)) g a * envC η X Z v a l
          else 0
      | .inl (.one, h, g) =>
          if h = h₁ ∧ g = v then
            (Real.sqrt (1 - r) : ℂ) * (Pi.single Lab1.idle (1 : ℂ) : Lab1 k κ → ℂ) l
          else 0
      | .inl (.bot, h, g) =>
          if h = h₁ ∧ g = 0 then
            (Real.sqrt r : ℂ) * (Real.sqrt (1 - p) : ℂ) *
              (Pi.single (Lab1.fail v) (1 : ℂ) : Lab1 k κ → ℂ) l
          else 0
      | .inr _ => 0 := by
  rw [TC.EnvBox.kraus_apply, Matrix.sum_apply, Br1.sum_univ]
  have hout0 : ∀ j' v' : TC.Dat k,
      ((box1 S p η r X Z T).e (.out j' v') l • (box1 S p η r X Z T).B (.out j' v')) x
        (S.lvl .one h₁ v) = 0 := by
    intro j' v'
    rcases S.lvl_or_unusedLvl x with ⟨px, hx, ux, rfl⟩ | ⟨uw, rfl⟩ <;> simp [box1]
  have hbot0 : ((box1 S p η r X Z T).e .bot l • (box1 S p η r X Z T).B .bot) x
      (S.lvl .one h₁ v) = 0 := by
    rcases S.lvl_or_unusedLvl x with ⟨px, hx, ux, rfl⟩ | ⟨uw, rfl⟩
    · cases px <;> simp [box1, TC.Sectors.pathProj_apply]
    · simp [box1, TC.Sectors.pathProj_apply]
  have hun0 : ((box1 S p η r X Z T).e .unused l • (box1 S p η r X Z T).B .unused) x
      (S.lvl .one h₁ v) = 0 := by
    rcases S.lvl_or_unusedLvl x with ⟨px, hx, ux, rfl⟩ | ⟨uw, rfl⟩ <;>
      simp [box1, TC.Sectors.unusedProj_apply]
  simp only [hout0, hbot0, hun0, Finset.sum_const_zero, zero_add, add_zero]
  rcases S.lvl_or_unusedLvl x with ⟨px, h, g, rfl⟩ | ⟨uw, rfl⟩
  · cases px with
    | zero =>
      have hfail0 : ∀ u : TC.Dat k,
          ((box1 S p η r X Z T).e (.fail u) l • (box1 S p η r X Z T).B (.fail u))
            (S.lvl .zero h g) (S.lvl .one h₁ v) = 0 := by
        intro u; simp [box1]
      have hidle0 : ((box1 S p η r X Z T).e .idle l • (box1 S p η r X Z T).B .idle)
          (S.lvl .zero h g) (S.lvl .one h₁ v) = 0 := by
        simp [box1]
      rw [Finset.sum_eq_zero fun u _ => hfail0 u, hidle0, add_zero, add_zero]
      simp only [TC.Sectors.e_lvl, box1,
        Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, TC.Sectors.coreOp_apply_lvl_lvl,
        Matrix.single_apply, true_and, ↓reduceIte, one_mul]
      rw [Finset.sum_eq_single v]
      · by_cases hh : h = h₁
        · subst hh
          simp only [↓reduceIte]
          conv_rhs => rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single h]
          · simp only [true_and, ↓reduceIte, one_mul, Matrix.mul_apply, Matrix.single_apply]
            rw [Finset.sum_eq_single a]
            · simp; ring
            · intro a' _ ha'; simp [Ne.symm ha']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro h' _ hh'; simp [hh']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp only [if_neg hh]
          refine Finset.sum_eq_zero fun a _ => ?_
          have hz : ∑ h' : Fin 2, (if h' = h ∧ h' = h₁ then (1 : ℂ) else 0) *
              ((T.get h' : CMatrix (TC.Dat k)) *
                (Matrix.single a v (1 : ℂ) : CMatrix (TC.Dat k))) g v = 0 :=
            Finset.sum_eq_zero fun h' _ => by
              by_cases h1 : h' = h
              · subst h1; simp [hh]
              · simp [h1]
          rw [hz, mul_zero, mul_zero]
      · intro u _ hu
        refine Finset.sum_eq_zero fun a _ => ?_
        have hz : ∑ h' : Fin 2, (if h' = h ∧ h' = h₁ then (1 : ℂ) else 0) *
            ((T.get h' : CMatrix (TC.Dat k)) *
              (Matrix.single a u (1 : ℂ) : CMatrix (TC.Dat k))) g v = 0 :=
          Finset.sum_eq_zero fun h' _ => by
            rw [Matrix.mul_apply]
            have hz2 : ∑ a' : TC.Dat k, (T.get h' : CMatrix (TC.Dat k)) g a' *
                (Matrix.single a u (1 : ℂ) : CMatrix (TC.Dat k)) a' v = 0 :=
              Finset.sum_eq_zero fun a' _ => by simp [Matrix.single_apply, hu]
            rw [hz2, mul_zero]
        rw [hz, mul_zero, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    | one =>
      have hret0 : ∀ u a : TC.Dat k,
          ((box1 S p η r X Z T).e (.ret u a) l • (box1 S p η r X Z T).B (.ret u a))
            (S.lvl .one h g) (S.lvl .one h₁ v) = 0 := by
        intro u a; simp [box1]
      have hfail0 : ∀ u : TC.Dat k,
          ((box1 S p η r X Z T).e (.fail u) l • (box1 S p η r X Z T).B (.fail u))
            (S.lvl .one h g) (S.lvl .one h₁ v) = 0 := by
        intro u; simp [box1]
      rw [Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun a _ => hret0 u a,
        Finset.sum_eq_zero fun u _ => hfail0 u, zero_add, zero_add]
      simp only [TC.Sectors.e_lvl, box1, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        TC.Sectors.lvl_inj, true_and]
      by_cases hh : h = h₁ ∧ g = v
      · simp [hh, mul_comm]
      · simp [hh]
    | bot =>
      have hret0 : ∀ u a : TC.Dat k,
          ((box1 S p η r X Z T).e (.ret u a) l • (box1 S p η r X Z T).B (.ret u a))
            (S.lvl .bot h g) (S.lvl .one h₁ v) = 0 := by
        intro u a; simp [box1]
      have hidle0 : ((box1 S p η r X Z T).e .idle l • (box1 S p η r X Z T).B .idle)
          (S.lvl .bot h g) (S.lvl .one h₁ v) = 0 := by
        simp [box1]
      rw [Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun a _ => hret0 u a,
        hidle0, zero_add, add_zero]
      simp only [TC.Sectors.e_lvl, box1, Matrix.smul_apply, smul_eq_mul,
        TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, true_and, ↓reduceIte, one_mul,
        Matrix.one_apply]
      rw [Finset.sum_eq_single v]
      · by_cases hh : h = h₁ ∧ g = 0
        · simp [hh, mul_comm, mul_assoc]
        · simp only [if_neg hh]
          by_cases hg : g = 0
          · have hne : h ≠ h₁ := fun he => hh ⟨he, hg⟩; simp [hne]
          · simp [Ne.symm hg]
      · intro u _ hu; simp [hu]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp [box1]

theorem box1_mul_box1_lvl_zero (S : TC.Sectors k D)
    (p₁ η₁ r₁ : ℝ) (X₁ Z₁ : U (TC.Dat k ⊕ κ)) (T₁ : Pair (TC.Dat k))
    (p₂ η₂ r₂ : ℝ) (X₂ Z₂ : U (TC.Dat k ⊕ κ)) (T₂ : Pair (TC.Dat k))
    (l₁ l₂ : Lab1 k κ) (x : Fin D) (h' : Fin 2) (j : TC.Dat k) :
    ((box1 S p₂ η₂ r₂ X₂ Z₂ T₂).kraus l₂ * (box1 S p₁ η₁ r₁ X₁ Z₁ T₁).kraus l₁)
        x (S.lvl .zero h' j) =
      ((Real.sqrt (1 - r₁) : ℂ) * (Pi.single Lab1.idle (1 : ℂ) : Lab1 k κ → ℂ) l₁) *
        (box1 S p₂ η₂ r₂ X₂ Z₂ T₂).kraus l₂ x (S.lvl .zero h' j) +
      (Real.sqrt r₁ : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹ *
        ∑ v : TC.Dat k, envP η₁ j v l₁ *
          (box1 S p₂ η₂ r₂ X₂ Z₂ T₂).kraus l₂ x (S.lvl .one h' v) := by
  rw [Matrix.mul_apply, S.sum_eq, TC.Path.sum_univ]
  have hun : ∑ uw : Fin (D - 6 * 2 ^ k),
      (box1 S p₂ η₂ r₂ X₂ Z₂ T₂).kraus l₂ x (S.unusedLvl uw) *
        (box1 S p₁ η₁ r₁ X₁ Z₁ T₁).kraus l₁ (S.unusedLvl uw) (S.lvl .zero h' j) = 0 :=
    Finset.sum_eq_zero fun uw _ => by rw [kraus_box1_apply_lvl_zero_right]; simp
  have hbot : ∑ h : Fin 2, ∑ v : TC.Dat k,
      (box1 S p₂ η₂ r₂ X₂ Z₂ T₂).kraus l₂ x (S.lvl .bot h v) *
        (box1 S p₁ η₁ r₁ X₁ Z₁ T₁).kraus l₁ (S.lvl .bot h v) (S.lvl .zero h' j) = 0 :=
    Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun v _ => by
      rw [kraus_box1_apply_lvl_zero_right]; simp
  have h0 : ∑ h : Fin 2, ∑ v : TC.Dat k,
      (box1 S p₂ η₂ r₂ X₂ Z₂ T₂).kraus l₂ x (S.lvl .zero h v) *
        (box1 S p₁ η₁ r₁ X₁ Z₁ T₁).kraus l₁ (S.lvl .zero h v) (S.lvl .zero h' j) =
      ((Real.sqrt (1 - r₁) : ℂ) * (Pi.single Lab1.idle (1 : ℂ) : Lab1 k κ → ℂ) l₁) *
        (box1 S p₂ η₂ r₂ X₂ Z₂ T₂).kraus l₂ x (S.lvl .zero h' j) := by
    rw [Finset.sum_eq_single h']
    · rw [Finset.sum_eq_single j]
      · rw [kraus_box1_apply_lvl_zero_right S p₁ η₁ r₁ X₁ Z₁ T₁ l₁]; simp [mul_comm]
      · intro v _ hv; rw [kraus_box1_apply_lvl_zero_right S p₁ η₁ r₁ X₁ Z₁ T₁ l₁]; simp [hv]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro h _ hh; exact Finset.sum_eq_zero fun v _ => by
        rw [kraus_box1_apply_lvl_zero_right S p₁ η₁ r₁ X₁ Z₁ T₁ l₁]; simp [hh]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h1 : ∑ h : Fin 2, ∑ v : TC.Dat k,
      (box1 S p₂ η₂ r₂ X₂ Z₂ T₂).kraus l₂ x (S.lvl .one h v) *
        (box1 S p₁ η₁ r₁ X₁ Z₁ T₁).kraus l₁ (S.lvl .one h v) (S.lvl .zero h' j) =
      (Real.sqrt r₁ : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹ *
        ∑ v : TC.Dat k, envP η₁ j v l₁ *
          (box1 S p₂ η₂ r₂ X₂ Z₂ T₂).kraus l₂ x (S.lvl .one h' v) := by
    rw [Finset.sum_eq_single h']
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [kraus_box1_apply_lvl_zero_right]; simp; ring
    · intro h _ hh; exact Finset.sum_eq_zero fun v _ => by
        rw [kraus_box1_apply_lvl_zero_right]; simp [hh]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hun, hbot, h0, h1, add_zero, add_zero]

theorem inv_sqrt_two_pow_mul (k : ℕ) :
    (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ = ((2 ^ k : ℝ) : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]

theorem ideal1W_lvl_zero_gen (S : TC.Sectors k D)
    (p₁ η₁ r₁ : ℝ) (X₁ Z₁ : U (TC.Dat k ⊕ κ)) (T₁ : Pair (TC.Dat k))
    (p₂ η₂ r₂ : ℝ) (X₂ Z₂ : U (TC.Dat k ⊕ κ)) (T₂ : Pair (TC.Dat k))
    (hr : r₁ = 1 ∨ r₂ = 1) (π : Bool) (θ : Theta1 k κ)
    (hret : retPair π θ = T₂) (l₁ l₂ : Lab1 k κ) (h : Fin 2) (g : TC.Dat k)
    (c : Fin 2) (j : TC.Dat k) (h' : Fin 2) :
    ((corr1 S π θ)ᴴ *ᵥ fun ω : (Fin 2 × Fin D) × Ref k =>
        if ω.1.1 = orderCtrl π ∧ ω.2.1 = 0 then
          (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ *
            ((box1 S p₂ η₂ r₂ X₂ Z₂ T₂).kraus l₂ * (box1 S p₁ η₁ r₁ X₁ Z₁ T₁).kraus l₁)
              ω.1.2 (S.lvl .zero ω.2.2.2 ω.2.2.1)
        else 0)
        ((orderCtrl π, S.lvl .zero h g), (c, j, h')) =
      if c = 0 ∧ h = h' then
        (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
          (Real.sqrt r₁ : ℂ) * (Real.sqrt r₂ : ℂ) * (Real.sqrt p₂ : ℂ) *
          ∑ v : TC.Dat k, envP η₁ j v l₁ * envC η₂ X₂ Z₂ v g l₂
      else 0 := by
  rw [corr1_conjTranspose_mulVec_lvl_zero, hret]
  by_cases hc : c = 0
  · subst hc
    simp only [true_and, ↓reduceIte]
    by_cases hh : h = h'
    · subst hh
      simp only [↓reduceIte]
      have hterm : ∀ y : TC.Dat k,
          ((box1 S p₂ η₂ r₂ X₂ Z₂ T₂).kraus l₂ * (box1 S p₁ η₁ r₁ X₁ Z₁ T₁).kraus l₁)
              (S.lvl .zero h y) (S.lvl .zero h j) =
            (Real.sqrt r₁ : ℂ) * (Real.sqrt r₂ : ℂ) * (Real.sqrt p₂ : ℂ) * ((2 ^ k : ℝ) : ℂ)⁻¹ *
              ∑ v : TC.Dat k, envP η₁ j v l₁ *
                ∑ a : TC.Dat k, (T₂.get h : CMatrix (TC.Dat k)) y a * envC η₂ X₂ Z₂ v a l₂ := by
        intro y
        rw [box1_mul_box1_lvl_zero]
        have hzero : ((Real.sqrt (1 - r₁) : ℂ) *
            (Pi.single Lab1.idle (1 : ℂ) : Lab1 k κ → ℂ) l₁) *
            (box1 S p₂ η₂ r₂ X₂ Z₂ T₂).kraus l₂ (S.lvl .zero h y) (S.lvl .zero h j) = 0 := by
          rw [kraus_box1_apply_lvl_zero_right]
          rcases hr with rfl | rfl <;> simp
        rw [hzero, zero_add]
        simp_rw [kraus_box1_apply_lvl_one_right, TC.Sectors.e_lvl, if_true]
        calc (Real.sqrt r₁ : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹ *
              ∑ v : TC.Dat k, envP η₁ j v l₁ *
                ((Real.sqrt r₂ : ℂ) * (Real.sqrt p₂ : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹ *
                  ∑ a : TC.Dat k, (T₂.get h : CMatrix (TC.Dat k)) y a * envC η₂ X₂ Z₂ v a l₂)
            = (Real.sqrt r₁ : ℂ) * (Real.sqrt r₂ : ℂ) * (Real.sqrt p₂ : ℂ) *
                ((Real.sqrt (2 ^ k) : ℂ)⁻¹ * (Real.sqrt (2 ^ k) : ℂ)⁻¹) *
                ∑ v : TC.Dat k, envP η₁ j v l₁ *
                  ∑ a : TC.Dat k, (T₂.get h : CMatrix (TC.Dat k)) y a * envC η₂ X₂ Z₂ v a l₂ := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => by ring
          _ = _ := by
              rw [show (Real.sqrt (2 ^ k) : ℂ) = (Real.sqrt (2 ^ k : ℝ) : ℂ) by push_cast; rfl,
                inv_sqrt_two_pow_mul]
      simp_rw [hterm]
      have hu : (T₂.get h : CMatrix (TC.Dat k))ᴴ * (T₂.get h : CMatrix (TC.Dat k)) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (T₂.get h).2
      calc ∑ y : TC.Dat k, (T₂.get h : CMatrix (TC.Dat k))ᴴ g y *
              ((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ *
                ((Real.sqrt r₁ : ℂ) * (Real.sqrt r₂ : ℂ) * (Real.sqrt p₂ : ℂ) *
                  ((2 ^ k : ℝ) : ℂ)⁻¹ *
                  ∑ v : TC.Dat k, envP η₁ j v l₁ *
                    ∑ a : TC.Dat k, (T₂.get h : CMatrix (TC.Dat k)) y a * envC η₂ X₂ Z₂ v a l₂))
          = (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
              (Real.sqrt r₁ : ℂ) * (Real.sqrt r₂ : ℂ) * (Real.sqrt p₂ : ℂ) *
              ∑ v : TC.Dat k, envP η₁ j v l₁ *
                ∑ a : TC.Dat k,
                  ((T₂.get h : CMatrix (TC.Dat k))ᴴ * (T₂.get h : CMatrix (TC.Dat k))) g a *
                    envC η₂ X₂ Z₂ v a l₂ := by
            simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            refine Finset.sum_congr rfl fun y _ => by ring
        _ = (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
              (Real.sqrt r₁ : ℂ) * (Real.sqrt r₂ : ℂ) * (Real.sqrt p₂ : ℂ) *
              ∑ v : TC.Dat k, envP η₁ j v l₁ * envC η₂ X₂ Z₂ v g l₂ := by
            rw [hu]
            congr 1
            refine Finset.sum_congr rfl fun v _ => ?_
            congr 1
            rw [Finset.sum_eq_single g]
            · simp
            · intro a _ ha; simp [Matrix.one_apply_ne (Ne.symm ha)]
            · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [if_neg hh]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [box1_mul_box1_lvl_zero, kraus_box1_apply_lvl_zero_right]
      simp [hh, kraus_box1_apply_lvl_one_right]
  · simp [hc]

theorem ideal1W_diag_gen (S : TC.Sectors k D)
    (p₁ η₁ r₁ : ℝ) (X₁ Z₁ : U (TC.Dat k ⊕ κ)) (T₁ : Pair (TC.Dat k))
    (p₂ η₂ r₂ : ℝ) (X₂ Z₂ : U (TC.Dat k ⊕ κ)) (T₂ : Pair (TC.Dat k))
    (hr : r₁ = 1 ∨ r₂ = 1) (π : Bool) (θ : Theta1 k κ) (hret : retPair π θ = T₂)
    (l₁ l₂ : Lab1 k κ) (c : Fin 2) (j : TC.Dat k) (h' : Fin 2) :
    let f : (Fin 2 × Fin D) × Ref k → ℂ := (corr1 S π θ)ᴴ *ᵥ fun ω =>
      if ω.1.1 = orderCtrl π ∧ ω.2.1 = 0 then
        (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ *
          ((box1 S p₂ η₂ r₂ X₂ Z₂ T₂).kraus l₂ * (box1 S p₁ η₁ r₁ X₁ Z₁ T₁).kraus l₁)
            ω.1.2 (S.lvl .zero ω.2.2.2 ω.2.2.1)
      else 0
    (∀ u, f ((orderCtrl π, S.unusedLvl u), (c, j, h')) = 0) ∧
    (∀ px h g, h ≠ h' → f ((orderCtrl π, S.lvl px h g), (c, j, h')) = 0) ∧
    (∀ px g, f ((orderCtrl π, S.lvl px 0 g), (c, j, 0)) =
      f ((orderCtrl π, S.lvl px 1 g), (c, j, 1))) := by
  intro f
  refine ⟨?_, ?_, ?_⟩
  · intro u
    simp only [f, corr1_conjTranspose_mulVec_unusedLvl]
    split_ifs
    · rw [box1_mul_box1_lvl_zero, kraus_box1_apply_lvl_zero_right]
      simp [kraus_box1_apply_lvl_one_right]
    · rfl
  · intro px h g hh
    cases px with
    | zero =>
      dsimp only [f]
      rw [ideal1W_lvl_zero_gen S p₁ η₁ r₁ X₁ Z₁ T₁ p₂ η₂ r₂ X₂ Z₂ T₂ hr π θ hret]
      simp [hh]
    | one =>
      simp only [f, corr1_conjTranspose_mulVec_lvl_ne_zero S π θ _ (by decide : TC.Path.one ≠ .zero)]
      split_ifs
      · rw [box1_mul_box1_lvl_zero, kraus_box1_apply_lvl_zero_right]
        simp [kraus_box1_apply_lvl_one_right, hh]
      · rfl
    | bot =>
      simp only [f, corr1_conjTranspose_mulVec_lvl_ne_zero S π θ _ (by decide : TC.Path.bot ≠ .zero)]
      split_ifs
      · rw [box1_mul_box1_lvl_zero, kraus_box1_apply_lvl_zero_right]
        simp [kraus_box1_apply_lvl_one_right, hh]
      · rfl
  · intro px g
    cases px with
    | zero =>
      dsimp only [f]
      rw [ideal1W_lvl_zero_gen S p₁ η₁ r₁ X₁ Z₁ T₁ p₂ η₂ r₂ X₂ Z₂ T₂ hr π θ hret,
        ideal1W_lvl_zero_gen S p₁ η₁ r₁ X₁ Z₁ T₁ p₂ η₂ r₂ X₂ Z₂ T₂ hr π θ hret]
      simp
    | one =>
      simp only [f, corr1_conjTranspose_mulVec_lvl_ne_zero S π θ _ (by decide : TC.Path.one ≠ .zero)]
      split_ifs
      · rw [box1_mul_box1_lvl_zero, box1_mul_box1_lvl_zero,
          kraus_box1_apply_lvl_zero_right, kraus_box1_apply_lvl_zero_right]
        simp [kraus_box1_apply_lvl_one_right]
      · rfl
    | bot =>
      simp only [f, corr1_conjTranspose_mulVec_lvl_ne_zero S π θ _ (by decide : TC.Path.bot ≠ .zero)]
      split_ifs
      · rw [box1_mul_box1_lvl_zero, box1_mul_box1_lvl_zero,
          kraus_box1_apply_lvl_zero_right, kraus_box1_apply_lvl_zero_right]
        simp [kraus_box1_apply_lvl_one_right]
      · rfl

theorem parityX_mulVec_apply (S : TC.Sectors k D) (f : (Fin 2 × Fin D) × Ref k → ℂ)
    (C : Fin 2) (x : Fin D) (c : Fin 2) (j : TC.Dat k) (h' : Fin 2) :
    (parityX S *ᵥ f) ((C, x), (c, j, h')) =
      match S.e x with
      | .inl (px, h, g) => f ((C, S.lvl px (1 - h) g), (c, j, 1 - h'))
      | .inr _ => f ((C, x), (c, j, 1 - h')) := by
  have hq_ul : ∀ (Q : Matrix (Fin 2) (Fin 2) ℂ) (uw : Fin (D - 6 * 2 ^ k)) (px : TC.Path)
      (h : Fin 2) (g : TC.Dat k), S.qubitOp Q (S.unusedLvl uw) (S.lvl px h g) = 0 := by
    intro Q uw px h g; simp [TC.Sectors.qubitOp]
  have hq_lu : ∀ (Q : Matrix (Fin 2) (Fin 2) ℂ) (px : TC.Path) (h : Fin 2) (g : TC.Dat k)
      (uw : Fin (D - 6 * 2 ^ k)), S.qubitOp Q (S.lvl px h g) (S.unusedLvl uw) = 0 := by
    intro Q px h g uw; simp [TC.Sectors.qubitOp]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := Fin D),
    Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := TC.Dat k × Fin 2),
    Fintype.sum_prod_type (α₁ := TC.Dat k) (α₂ := Fin 2),
    parityX, refQubitOp, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single C]
  · simp only [↓reduceIte, one_mul]
    rw [S.sum_eq]
    rcases S.lvl_or_unusedLvl x with ⟨px, h, g, rfl⟩ | ⟨uw, rfl⟩
    · simp only [TC.Sectors.e_lvl, TC.Sectors.Xh, TC.Sectors.qubitOp_apply_lvl_lvl, hq_lu,
        zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single px]
      · rw [Finset.sum_eq_single (1 - h)]
        · rw [Finset.sum_eq_single g]
          · rw [Finset.sum_eq_single c]
            · rw [Finset.sum_eq_single j]
              · rw [Finset.sum_eq_single (1 - h')]
                · fin_cases h <;> fin_cases h' <;> simp
                · intro h₁' _ hh₁'; fin_cases h' <;> fin_cases h₁' <;> simp_all
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro j₁ _ hj₁; exact Finset.sum_eq_zero fun h₁' _ => by simp [Ne.symm hj₁]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro c₁ _ hc₁; exact Finset.sum_eq_zero fun j₁ _ =>
                Finset.sum_eq_zero fun h₁' _ => by simp [Ne.symm hc₁]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro g₁ _ hg₁; simp [Ne.symm hg₁]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro h₁ _ hh₁; exact Finset.sum_eq_zero fun g₁ _ => by
            fin_cases h <;> fin_cases h₁ <;> simp_all
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro p₁ _ hp₁; exact Finset.sum_eq_zero fun h₁ _ =>
          Finset.sum_eq_zero fun g₁ _ => by simp [Ne.symm hp₁]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [TC.Sectors.e_unusedLvl, TC.Sectors.Xh, hq_ul,
        TC.Sectors.qubitOp_apply_unusedLvl_unusedLvl, zero_mul, mul_zero, Finset.sum_const_zero,
        zero_add]
      rw [Finset.sum_eq_single uw]
      · rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single (1 - h')]
            · fin_cases h' <;> simp
            · intro h₁' _ hh₁'; fin_cases h' <;> fin_cases h₁' <;> simp_all
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro j₁ _ hj₁; exact Finset.sum_eq_zero fun h₁' _ => by simp [Ne.symm hj₁]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro c₁ _ hc₁; exact Finset.sum_eq_zero fun j₁ _ =>
            Finset.sum_eq_zero fun h₁' _ => by simp [Ne.symm hc₁]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro u₁ _ hu₁; simp [Ne.symm hu₁]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro C₁ _ hC₁; exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun c₁ _ =>
      Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun h₁' _ => by simp [Ne.symm hC₁]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem parityZ_mulVec_apply (S : TC.Sectors k D) (f : (Fin 2 × Fin D) × Ref k → ℂ)
    (C : Fin 2) (x : Fin D) (c : Fin 2) (j : TC.Dat k) (h' : Fin 2) :
    (parityZ S *ᵥ f) ((C, x), (c, j, h')) =
      (match S.e x with
        | .inl (_, h, _) => (if h = h' then (1 : ℂ) else -1)
        | .inr _ => if h' = 0 then (1 : ℂ) else -1) * f ((C, x), (c, j, h')) := by
  have hq_ul : ∀ (Q : Matrix (Fin 2) (Fin 2) ℂ) (uw : Fin (D - 6 * 2 ^ k)) (px : TC.Path)
      (h : Fin 2) (g : TC.Dat k), S.qubitOp Q (S.unusedLvl uw) (S.lvl px h g) = 0 := by
    intro Q uw px h g; simp [TC.Sectors.qubitOp]
  have hq_lu : ∀ (Q : Matrix (Fin 2) (Fin 2) ℂ) (px : TC.Path) (h : Fin 2) (g : TC.Dat k)
      (uw : Fin (D - 6 * 2 ^ k)), S.qubitOp Q (S.lvl px h g) (S.unusedLvl uw) = 0 := by
    intro Q px h g uw; simp [TC.Sectors.qubitOp]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := Fin D),
    Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := TC.Dat k × Fin 2),
    Fintype.sum_prod_type (α₁ := TC.Dat k) (α₂ := Fin 2),
    parityZ, refQubitOp, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single C]
  · simp only [↓reduceIte, one_mul]
    rw [S.sum_eq]
    rcases S.lvl_or_unusedLvl x with ⟨px, h, g, rfl⟩ | ⟨uw, rfl⟩
    · simp only [TC.Sectors.e_lvl, TC.Sectors.Zh, TC.Sectors.qubitOp_apply_lvl_lvl, hq_lu,
        zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single px]
      · rw [Finset.sum_eq_single h]
        · rw [Finset.sum_eq_single g]
          · rw [Finset.sum_eq_single c]
            · rw [Finset.sum_eq_single j]
              · rw [Finset.sum_eq_single h']
                · fin_cases h <;> fin_cases h' <;> simp
                · intro h₁' _ hh₁'; fin_cases h' <;> fin_cases h₁' <;> simp_all
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro j₁ _ hj₁; exact Finset.sum_eq_zero fun h₁' _ => by simp [Ne.symm hj₁]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro c₁ _ hc₁; exact Finset.sum_eq_zero fun j₁ _ =>
                Finset.sum_eq_zero fun h₁' _ => by simp [Ne.symm hc₁]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro g₁ _ hg₁; simp [Ne.symm hg₁]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro h₁ _ hh₁; exact Finset.sum_eq_zero fun g₁ _ => by
            fin_cases h <;> fin_cases h₁ <;> simp_all
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro p₁ _ hp₁; exact Finset.sum_eq_zero fun h₁ _ =>
          Finset.sum_eq_zero fun g₁ _ => by simp [Ne.symm hp₁]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [TC.Sectors.e_unusedLvl, TC.Sectors.Zh, hq_ul,
        TC.Sectors.qubitOp_apply_unusedLvl_unusedLvl, zero_mul, mul_zero, Finset.sum_const_zero,
        zero_add]
      rw [Finset.sum_eq_single uw]
      · rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single h']
            · fin_cases h' <;> simp
            · intro h₁' _ hh₁'; fin_cases h' <;> fin_cases h₁' <;> simp_all
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro j₁ _ hj₁; exact Finset.sum_eq_zero fun h₁' _ => by simp [Ne.symm hj₁]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro c₁ _ hc₁; exact Finset.sum_eq_zero fun j₁ _ =>
            Finset.sum_eq_zero fun h₁' _ => by simp [Ne.symm hc₁]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro u₁ _ hu₁; simp [Ne.symm hu₁]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro C₁ _ hC₁; exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun c₁ _ =>
      Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun h₁' _ => by simp [Ne.symm hC₁]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem dotProduct_ctrlCrossOp_liftDataRef (S : TC.Sectors k D)
    (T : CMatrix (TC.Dat k × TC.Dat k)) (u w : (Fin 2 × Fin D) × Ref k → ℂ) :
    star u ⬝ᵥ (ctrlCrossOp (liftDataRef S T) *ᵥ w) =
      ∑ c : Fin 2, ∑ h : Fin 2, ∑ h' : Fin 2, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
        ∑ a : TC.Dat k, ∑ i : TC.Dat k,
          star (u ((0, S.lvl .zero h g), (c, j, h'))) *
            (T (g, j) (a, i) * w ((1, S.lvl .zero h a), (c, i, h'))) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type,
    ctrlCrossOp, Matrix.of_apply]
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, true_and, one_ne_zero, false_and, ↓reduceIte, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero]
  have hcol : ∀ (x : Fin D) (c : Fin 2) (j : TC.Dat k) (h' : Fin 2),
      ∑ C' : Fin 2, ∑ y : Fin D, ∑ c' : Fin 2, ∑ i : TC.Dat k, ∑ h₁' : Fin 2,
        (if C' = 1 ∧ c = c' then
          liftDataRef S T (x, (j, h')) (y, (i, h₁')) else 0) * w ((C', y), (c', i, h₁')) =
      ∑ y : Fin D, ∑ c' : Fin 2, ∑ i : TC.Dat k, ∑ h₁' : Fin 2,
        (if c = c' then liftDataRef S T (x, (j, h')) (y, (i, h₁')) else 0) *
          w ((1, y), (c', i, h₁')) := by
    intro x c j h'
    rw [Finset.sum_eq_single (1 : Fin 2)]
    · simp only [true_and]
    · intro C' _ hC'; exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun c' _ =>
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun h₁' _ => by simp [hC']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hcol]
  rw [S.sum_eq, TC.Path.sum_univ]
  simp only [liftDataRef_apply_unusedLvl_left, ite_self, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero]
  have hzero_p : ∀ (px : TC.Path) (h : Fin 2) (g : TC.Dat k), px ≠ .zero →
      ∑ c : Fin 2, ∑ j : TC.Dat k, ∑ h' : Fin 2,
        star (u ((0, S.lvl px h g), (c, j, h'))) *
          ∑ y : Fin D, ∑ c' : Fin 2, ∑ i : TC.Dat k, ∑ h₁' : Fin 2,
            (if c = c' then liftDataRef S T (S.lvl px h g, (j, h')) (y, (i, h₁')) else 0) *
              w ((1, y), (c', i, h₁')) = 0 := by
    intro px h g hpx
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun h' _ => ?_
    have hy0 : ∀ y : Fin D, ∀ i : TC.Dat k, ∀ h₁' : Fin 2,
        liftDataRef S T (S.lvl px h g, (j, h')) (y, (i, h₁')) = 0 := fun y i h₁' => by
      rcases S.lvl_or_unusedLvl y with ⟨py, hy, a, rfl⟩ | ⟨uw, rfl⟩
      · simp [liftDataRef_apply_lvl_lvl, hpx]
      · simp
    have hsum0 : ∑ y : Fin D, ∑ c' : Fin 2, ∑ i : TC.Dat k, ∑ h₁' : Fin 2,
        (if c = c' then liftDataRef S T (S.lvl px h g, (j, h')) (y, (i, h₁')) else 0) *
          w ((1, y), (c', i, h₁')) = 0 :=
      Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun c' _ =>
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun h₁' _ => by
          rw [hy0 y i h₁']; simp
    rw [hsum0, mul_zero]
  have h1z : ∑ h : Fin 2, ∑ g : TC.Dat k, ∑ c : Fin 2, ∑ j : TC.Dat k, ∑ h' : Fin 2,
      star (u ((0, S.lvl .one h g), (c, j, h'))) *
        ∑ y : Fin D, ∑ c' : Fin 2, ∑ i : TC.Dat k, ∑ h₁' : Fin 2,
          (if c = c' then liftDataRef S T (S.lvl .one h g, (j, h')) (y, (i, h₁')) else 0) *
            w ((1, y), (c', i, h₁')) = 0 :=
    Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun g _ => hzero_p .one h g (by decide)
  have hbz : ∑ h : Fin 2, ∑ g : TC.Dat k, ∑ c : Fin 2, ∑ j : TC.Dat k, ∑ h' : Fin 2,
      star (u ((0, S.lvl .bot h g), (c, j, h'))) *
        ∑ y : Fin D, ∑ c' : Fin 2, ∑ i : TC.Dat k, ∑ h₁' : Fin 2,
          (if c = c' then liftDataRef S T (S.lvl .bot h g, (j, h')) (y, (i, h₁')) else 0) *
            w ((1, y), (c', i, h₁')) = 0 :=
    Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun g _ => hzero_p .bot h g (by decide)
  rw [h1z, hbz, add_zero, add_zero]
  have hinner : ∀ (h : Fin 2) (g : TC.Dat k) (c : Fin 2) (j : TC.Dat k) (h' : Fin 2),
      star (u ((0, S.lvl .zero h g), (c, j, h'))) *
        ∑ y : Fin D, ∑ c' : Fin 2, ∑ i : TC.Dat k, ∑ h₁' : Fin 2,
          (if c = c' then liftDataRef S T (S.lvl .zero h g, (j, h')) (y, (i, h₁')) else 0) *
            w ((1, y), (c', i, h₁')) =
      ∑ a : TC.Dat k, ∑ i : TC.Dat k,
        star (u ((0, S.lvl .zero h g), (c, j, h'))) *
          (T (g, j) (a, i) * w ((1, S.lvl .zero h a), (c, i, h'))) := by
    intro h g c j h'
    rw [S.sum_eq, TC.Path.sum_univ]
    simp only [liftDataRef_apply_unusedLvl_right, ite_self, zero_mul, Finset.sum_const_zero,
      add_zero, liftDataRef_apply_lvl_lvl, true_and, false_and, reduceCtorEq, ↓reduceIte]
    rw [Finset.sum_eq_single h]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single c]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single h']
        · simp
        · intro h₁' _ hh₁'; simp [Ne.symm hh₁']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro c' _ hc'; exact Finset.sum_eq_zero fun i _ =>
          Finset.sum_eq_zero fun h₁' _ => by simp [Ne.symm hc']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro h₁ _ hh₁; exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c' _ =>
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun h₁' _ => by simp [Ne.symm hh₁]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hstep : ∀ (h : Fin 2) (g : TC.Dat k) (c : Fin 2) (j : TC.Dat k),
      ∑ h' : Fin 2, star (u ((0, S.lvl .zero h g), (c, j, h'))) *
        ∑ y : Fin D, ∑ c' : Fin 2, ∑ i : TC.Dat k, ∑ h₁' : Fin 2,
          (if c = c' then liftDataRef S T (S.lvl .zero h g, (j, h')) (y, (i, h₁')) else 0) *
            w ((1, y), (c', i, h₁')) =
      ∑ h' : Fin 2, ∑ a : TC.Dat k, ∑ i : TC.Dat k,
        star (u ((0, S.lvl .zero h g), (c, j, h'))) *
          (T (g, j) (a, i) * w ((1, S.lvl .zero h a), (c, i, h'))) :=
    fun h g c j => Finset.sum_congr rfl fun h' _ => hinner h g c j h'
  simp_rw [hstep]
  calc ∑ h : Fin 2, ∑ g : TC.Dat k, ∑ c : Fin 2, ∑ j : TC.Dat k, ∑ h' : Fin 2,
          ∑ a : TC.Dat k, ∑ i : TC.Dat k,
            star (u ((0, S.lvl .zero h g), (c, j, h'))) *
              (T (g, j) (a, i) * w ((1, S.lvl .zero h a), (c, i, h')))
      = ∑ h : Fin 2, ∑ c : Fin 2, ∑ g : TC.Dat k, ∑ j : TC.Dat k, ∑ h' : Fin 2,
          ∑ a : TC.Dat k, ∑ i : TC.Dat k, _ :=
        Finset.sum_congr rfl fun h _ => Finset.sum_comm
    _ = ∑ c : Fin 2, ∑ h : Fin 2, ∑ g : TC.Dat k, ∑ j : TC.Dat k, ∑ h' : Fin 2,
          ∑ a : TC.Dat k, ∑ i : TC.Dat k, _ := Finset.sum_comm
    _ = ∑ c : Fin 2, ∑ h : Fin 2, ∑ h' : Fin 2, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
          ∑ a : TC.Dat k, ∑ i : TC.Dat k, _ := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun h _ => ?_
        calc ∑ g : TC.Dat k, ∑ j : TC.Dat k, ∑ h' : Fin 2, ∑ a : TC.Dat k, ∑ i : TC.Dat k, _
            = ∑ g : TC.Dat k, ∑ h' : Fin 2, ∑ j : TC.Dat k, ∑ a : TC.Dat k, ∑ i : TC.Dat k, _ :=
              Finset.sum_congr rfl fun g _ => Finset.sum_comm
          _ = ∑ h' : Fin 2, ∑ g : TC.Dat k, ∑ j : TC.Dat k, ∑ a : TC.Dat k, ∑ i : TC.Dat k, _ :=
              Finset.sum_comm

end LCScoreAux

/-- The corrected ideal branch `(C_π)ᴴ (K_{ab} ⊗ 1) ψ_π` of the regime-1 boxes `boxA1 S pA ηA θ`
and `boxB1 S pB ηB r θ` on the basis-control input of order `π`. -/
def ideal1W (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool) (θ : Theta1 k κ)
    (ab : Lab1 k κ × Lab1 k κ) : (Fin 2 × Fin D) × Ref k → ℂ :=
  (corr1 S π θ)ᴴ *ᵥ
    idealBranch (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso (basisInput S π) ab

namespace LCScoreAux

theorem ideal1W_eq_zero_of_ne {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool)
    (θ : Theta1 k κ) (ab : Lab1 k κ × Lab1 k κ) {C : Fin 2} (x : Fin D) {c : Fin 2}
    (j : TC.Dat k) (h' : Fin 2) (h : C ≠ orderCtrl π ∨ c ≠ 0) :
    ideal1W S pA ηA pB ηB r π θ ab ((C, x), (c, j, h')) = 0 := by
  rw [ideal1W, corr1_conjTranspose_mulVec_apply]
  rcases h with hC | hc
  · rw [if_neg hC, idealBranch_basisInput_apply, if_neg (fun hp => hC hp.1)]
  · split_ifs
    · exact Finset.sum_eq_zero fun y _ => by
        rw [idealBranch_basisInput_apply, if_neg (fun hp => hc hp.2), mul_zero]
    · rw [idealBranch_basisInput_apply, if_neg (fun hp => hc hp.2)]

theorem ideal1W_eq_gen {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool) (θ : Theta1 k κ)
    (ab : Lab1 k κ × Lab1 k κ) :
    ideal1W S pA ηA pB ηB r π θ ab =
      if π then
        (corr1 S true θ)ᴴ *ᵥ fun ω =>
          if ω.1.1 = orderCtrl true ∧ ω.2.1 = 0 then
            (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ *
              ((box1 S pA ηA 1 θ.Xh θ.Zh θ.UA).kraus ab.1 *
                (box1 S pB ηB r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus ab.2)
                ω.1.2 (S.lvl .zero ω.2.2.2 ω.2.2.1)
          else 0
      else
        (corr1 S false θ)ᴴ *ᵥ fun ω =>
          if ω.1.1 = orderCtrl false ∧ ω.2.1 = 0 then
            (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ *
              ((box1 S pB ηB r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus ab.2 *
                (box1 S pA ηA 1 θ.Xh θ.Zh θ.UA).kraus ab.1)
                ω.1.2 (S.lvl .zero ω.2.2.2 ω.2.2.1)
          else 0 := by
  cases π <;> simp only [↓reduceIte, Bool.false_eq_true, ideal1W] <;> congr 1 <;>
    funext ⟨⟨C, x⟩, ⟨c, j, h'⟩⟩ <;>
    rw [idealBranch_basisInput_apply] <;> rfl

theorem ideal1W_diag {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool) (θ : Theta1 k κ)
    (ab : Lab1 k κ × Lab1 k κ) (C : Fin 2) (c : Fin 2) (j : TC.Dat k) (h' : Fin 2) :
    (∀ u, ideal1W S pA ηA pB ηB r π θ ab ((C, S.unusedLvl u), (c, j, h')) = 0) ∧
    (∀ px h g, h ≠ h' → ideal1W S pA ηA pB ηB r π θ ab ((C, S.lvl px h g), (c, j, h')) = 0) ∧
    (∀ px g, ideal1W S pA ηA pB ηB r π θ ab ((C, S.lvl px 0 g), (c, j, 0)) =
      ideal1W S pA ηA pB ηB r π θ ab ((C, S.lvl px 1 g), (c, j, 1))) := by
  by_cases hC : C = orderCtrl π
  · subst hC
    rw [ideal1W_eq_gen]
    cases π
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ideal1W_diag_gen S pA ηA 1 θ.Xh θ.Zh θ.UA pB ηB r
        θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB (Or.inl rfl) false θ rfl ab.1 ab.2 c j h'
    · simp only [↓reduceIte]
      exact ideal1W_diag_gen S pB ηB r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB pA ηA 1
        θ.Xh θ.Zh θ.UA (Or.inr rfl) true θ rfl ab.2 ab.1 c j h'
  · exact ⟨fun u => ideal1W_eq_zero_of_ne S pA ηA pB ηB r π θ ab _ j h' (Or.inl hC),
      fun px h g _ => ideal1W_eq_zero_of_ne S pA ηA pB ηB r π θ ab _ j h' (Or.inl hC),
      fun px g => by
        rw [ideal1W_eq_zero_of_ne S pA ηA pB ηB r π θ ab _ j 0 (Or.inl hC),
          ideal1W_eq_zero_of_ne S pA ηA pB ηB r π θ ab _ j 1 (Or.inl hC)]⟩

end LCScoreAux

/-- Corrected ideal branch of order `first` (`A` then `B`, control `0`) on path `0`: only `A.out`
followed by `B.ret` lands on path `0`, and `corr1` cancels `V_h` (C26 step 2, `[L2](1)`). -/
theorem ideal1W_first_apply (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : Theta1 k κ)
    (κA κB : Lab1 k κ) (h : Fin 2) (g : TC.Dat k) (c : Fin 2) (j : TC.Dat k) (h' : Fin 2) :
    ideal1W S pA ηA pB ηB r false θ (κA, κB) ((0, S.lvl .zero h g), (c, j, h')) =
      if c = 0 ∧ h = h' then
        (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
          (Real.sqrt r : ℂ) * (Real.sqrt pB : ℂ) *
          ∑ v : TC.Dat k, envP ηA j v κA * envCB ηB θ.Yh θ.Zh v g κB
      else 0 := by
  rw [LCScoreAux.ideal1W_eq_gen]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 := LCScoreAux.ideal1W_lvl_zero_gen S pA ηA 1 θ.Xh θ.Zh θ.UA pB ηB r
    θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB (Or.inl rfl) false θ rfl κA κB h g c j h'
  simpa only [orderCtrl, Bool.false_eq_true, ↓reduceIte, Real.sqrt_one, Complex.ofReal_one,
    mul_one, envCB] using h1

/-- Corrected ideal branch of order `second` (`B` then `A`, control `1`) on path `0`: only `B.out`
followed by `A.ret` lands on path `0` (an inactive `B` leaves path `0` and `A` sends it to
path `1`), and `corr1` cancels `U_h` (C26 step 3, `[L2](1)`). -/
theorem ideal1W_second_apply (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : Theta1 k κ)
    (κA κB : Lab1 k κ) (h : Fin 2) (a : TC.Dat k) (c : Fin 2) (i : TC.Dat k) (h' : Fin 2) :
    ideal1W S pA ηA pB ηB r true θ (κA, κB) ((1, S.lvl .zero h a), (c, i, h')) =
      if c = 0 ∧ h = h' then
        (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
          (Real.sqrt r : ℂ) * (Real.sqrt pA : ℂ) *
          ∑ u : TC.Dat k, envC ηA θ.Xh θ.Zh u a κA * envP ηB i u κB
      else 0 := by
  rw [LCScoreAux.ideal1W_eq_gen]
  simp only [↓reduceIte]
  have h1 := LCScoreAux.ideal1W_lvl_zero_gen S pB ηB r
    θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB pA ηA 1 θ.Xh θ.Zh θ.UA (Or.inr rfl)
    true θ rfl κB κA h a c i h'
  simp only [orderCtrl, ↓reduceIte, Real.sqrt_one, Complex.ofReal_one, mul_one] at h1
  simp only [orderCtrl, ↓reduceIte]
  rw [h1]
  split_ifs
  · congr 1
    exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  · rfl

/-- **C7 input**: `X_h X_{h'} = +1` on every corrected ideal branch of the regime-1 family. -/
theorem ideal1_parityX_branch (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool)
    (θ : Theta1 k κ) (ab : Lab1 k κ × Lab1 k κ) :
    parityX S *ᵥ ideal1W S pA ηA pB ηB r π θ ab = ideal1W S pA ηA pB ηB r π θ ab := by
  funext ⟨⟨C, x⟩, ⟨c, j, h'⟩⟩
  rw [LCScoreAux.parityX_mulVec_apply]
  rcases S.lvl_or_unusedLvl x with ⟨px, h, g, rfl⟩ | ⟨uw, rfl⟩
  · simp only [TC.Sectors.e_lvl]
    have hd := LCScoreAux.ideal1W_diag S pA ηA pB ηB r π θ ab C c j
    fin_cases h <;> fin_cases h' <;> simp only [Fin.zero_eta, Fin.mk_one]
    · simpa using ((hd 0).2.2 px g).symm
    · rw [show (1 - (0 : Fin 2)) = 1 by decide, show (1 - (1 : Fin 2)) = 0 by decide,
        (hd 0).2.1 px 1 g (by decide), (hd 1).2.1 px 0 g (by decide)]
    · rw [show (1 - (1 : Fin 2)) = 0 by decide, show (1 - (0 : Fin 2)) = 1 by decide,
        (hd 1).2.1 px 0 g (by decide), (hd 0).2.1 px 1 g (by decide)]
    · simpa using (hd 0).2.2 px g
  · simp only [TC.Sectors.e_unusedLvl]
    rw [(LCScoreAux.ideal1W_diag S pA ηA pB ηB r π θ ab C c j (1 - h')).1 uw,
      (LCScoreAux.ideal1W_diag S pA ηA pB ηB r π θ ab C c j h').1 uw]

/-- **C7 input (trace form)**: the hypothesis `hid` of `LCErrorTests.minus_part_le` for the
regime-1 family and correction `corr1 S π θ`. -/
theorem ideal1_parityX_trace (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (π : Bool) (θ : Theta1 k κ) :
    (corr1 S π θ * ((2⁻¹ : ℂ) • (1 - parityX S)) * (corr1 S π θ)ᴴ *
        idealOut (boxA1_iso S hpA hηA θ) (boxB1_iso S hpB hηB hr θ) (basisInput S π)).trace =
      0 := by
  rw [ideal_expect]
  refine Finset.sum_eq_zero fun ab _ => ?_
  have h1 : (corr1 S π θ * ((2⁻¹ : ℂ) • (1 - parityX S)) * (corr1 S π θ)ᴴ) *ᵥ
        idealBranch (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso (basisInput S π) ab =
      corr1 S π θ *ᵥ (((2⁻¹ : ℂ) • (1 - parityX S)) *ᵥ
        ideal1W S pA ηA pB ηB r π θ ab) := by
    simp only [ideal1W, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [h1, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    ideal1_parityX_branch, sub_self, smul_zero, Matrix.mulVec_zero, dotProduct_zero]

/-- **No flips** (C32.2, FL-25): `Σ = Z_h Z_{h'} = +1` on every corrected ideal branch of the
regime-1 family (`h` passes unchanged on every branch). -/
theorem ideal1_parityZ_branch (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool)
    (θ : Theta1 k κ) (ab : Lab1 k κ × Lab1 k κ) :
    parityZ S *ᵥ ideal1W S pA ηA pB ηB r π θ ab = ideal1W S pA ηA pB ηB r π θ ab := by
  funext ⟨⟨C, x⟩, ⟨c, j, h'⟩⟩
  rw [LCScoreAux.parityZ_mulVec_apply]
  rcases S.lvl_or_unusedLvl x with ⟨px, h, g, rfl⟩ | ⟨uw, rfl⟩
  · simp only [TC.Sectors.e_lvl]
    by_cases hh : h = h'
    · simp [hh]
    · rw [(LCScoreAux.ideal1W_diag S pA ηA pB ηB r π θ ab C c j h').2.1 px h g hh, mul_zero]
  · simp only [TC.Sectors.e_unusedLvl]
    rw [(LCScoreAux.ideal1W_diag S pA ηA pB ηB r π θ ab C c j h').1 uw, mul_zero]

/-- **No flips** (uncorrected): `Σ = Z_h Z_{h'} = +1` on every ideal branch of the regime-1 family
(since `corr1` commutes with `parityZ`). -/
theorem ideal1_parityZ_branch_uncorr (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool)
    (θ : Theta1 k κ) (ab : Lab1 k κ × Lab1 k κ) :
    parityZ S *ᵥ
        idealBranch (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso (basisInput S π) ab =
      idealBranch (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso (basisInput S π) ab := by
  have h := congrArg (corr1 S π θ *ᵥ ·) (ideal1_parityZ_branch S pA ηA pB ηB r π θ ab)
  have hu : corr1 S π θ * (corr1 S π θ)ᴴ = 1 := by
    have h0 := Matrix.mem_unitaryGroup_iff.mp (corr1_mem_unitaryGroup S π θ)
    rwa [Matrix.star_eq_conjTranspose] at h0
  have hmat : corr1 S π θ * parityZ S * (corr1 S π θ)ᴴ = parityZ S := by
    rw [corr1_mul_parityZ, Matrix.mul_assoc, hu, Matrix.mul_one]
  simpa only [ideal1W, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hmat, hu, Matrix.one_mulVec] using h

/-- **No flips (trace form)**: the projector `(1 - Σ)/2` has ideal probability `0` on the
regime-1 family. -/
theorem ideal1_parityZ_trace (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (π : Bool) (θ : Theta1 k κ) :
    (((2⁻¹ : ℂ) • (1 - parityZ S)) *
        idealOut (boxA1_iso S hpA hηA θ) (boxB1_iso S hpB hηB hr θ) (basisInput S π)).trace =
      0 := by
  rw [ideal_expect]
  refine Finset.sum_eq_zero fun ab _ => ?_
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    ideal1_parityZ_branch_uncorr, sub_self, smul_zero, dotProduct_zero]

/-- **No flips (with any `Σ`-commuting correction)**: the hypothesis `hid` of `minus_part_le_gen`
for `XX = parityZ S` and any unitary correction `C` commuting with `parityZ S` (used by
`TCRegimeLow.no_flips`). -/
theorem ideal1_parityZ_trace_corr (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (π : Bool) (θ : Theta1 k κ)
    {C : CMatrix ((Fin 2 × Fin D) × Ref k)}
    (hC : C ∈ Matrix.unitaryGroup ((Fin 2 × Fin D) × Ref k) ℂ)
    (hcomm : C * parityZ S = parityZ S * C) :
    (C * ((2⁻¹ : ℂ) • (1 - parityZ S)) * Cᴴ *
        idealOut (boxA1_iso S hpA hηA θ) (boxB1_iso S hpB hηB hr θ) (basisInput S π)).trace =
      0 := by
  have hu : C * Cᴴ = 1 := by
    have h0 := Matrix.mem_unitaryGroup_iff.mp hC
    rwa [Matrix.star_eq_conjTranspose] at h0
  have hconj : C * ((2⁻¹ : ℂ) • (1 - parityZ S)) * Cᴴ = (2⁻¹ : ℂ) • (1 - parityZ S) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hu,
      hcomm, Matrix.mul_assoc, hu, Matrix.mul_one]
  rw [hconj]
  exact ideal1_parityZ_trace S hpA hηA hpB hηB hr π θ

/-- Ideal path-0 probability in order `π` (`unequal.tex`: "`π_x = r p_x` is the probability of
ending on path 0 in the order whose last box has return probability `p_x`"): `r p_B` in order
`first` (`false`), `r p_A` in order `second` (`true`). -/
theorem ideal1_path0_mass (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (π : Bool) (θ : Theta1 k κ) :
    (ctrlPath0Proj S (orderCtrl π) *
        idealOut (boxA1_iso S hpA hηA θ) (boxB1_iso S hpB hηB hr θ) (basisInput S π)).trace =
      ((if π then r * pA else r * pB : ℝ) : ℂ) := by
  have hu : corr1 S π θ * (corr1 S π θ)ᴴ = 1 := by
    have h0 := Matrix.mem_unitaryGroup_iff.mp (corr1_mem_unitaryGroup S π θ)
    rwa [Matrix.star_eq_conjTranspose] at h0
  have hconj : ctrlPath0Proj S (orderCtrl π) =
      corr1 S π θ * ctrlPath0Proj S (orderCtrl π) * (corr1 S π θ)ᴴ := by
    rw [corr1_mul_ctrlPath0Proj, Matrix.mul_assoc, hu, Matrix.mul_one]
  rw [ideal_expect, hconj]
  have hterm : ∀ ab : Lab1 k κ × Lab1 k κ,
      star (idealBranch (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso (basisInput S π) ab) ⬝ᵥ
          ((corr1 S π θ * ctrlPath0Proj S (orderCtrl π) * (corr1 S π θ)ᴴ) *ᵥ
            idealBranch (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso (basisInput S π) ab) =
        ∑ h : Fin 2, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
          star (ideal1W S pA ηA pB ηB r π θ ab ((orderCtrl π, S.lvl .zero h g), (0, j, h))) *
            ideal1W S pA ηA pB ηB r π θ ab ((orderCtrl π, S.lvl .zero h g), (0, j, h)) := by
    intro ab
    have h1 : star (idealBranch (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso
          (basisInput S π) ab) ⬝ᵥ
          ((corr1 S π θ * ctrlPath0Proj S (orderCtrl π) * (corr1 S π θ)ᴴ) *ᵥ
            idealBranch (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso (basisInput S π) ab) =
        star (ideal1W S pA ηA pB ηB r π θ ab) ⬝ᵥ
          (ctrlPath0Proj S (orderCtrl π) *ᵥ ideal1W S pA ηA pB ηB r π θ ab) := by
      have hvec : (corr1 S π θ * ctrlPath0Proj S (orderCtrl π) * (corr1 S π θ)ᴴ) *ᵥ
            idealBranch (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso (basisInput S π) ab =
          corr1 S π θ *ᵥ (ctrlPath0Proj S (orderCtrl π) *ᵥ ideal1W S pA ηA pB ηB r π θ ab) := by
        simp only [ideal1W, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      rw [hvec, Matrix.dotProduct_mulVec]
      have hst : star (idealBranch (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso
            (basisInput S π) ab) ᵥ* corr1 S π θ =
          star (ideal1W S pA ηA pB ηB r π θ ab) := by
        rw [ideal1W, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [hst]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type,
      ctrlPath0Proj, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply,
      TC.Sectors.pathProj_apply]
    rw [Finset.sum_eq_single (orderCtrl π)]
    · rw [S.sum_eq, TC.Path.sum_univ]
      simp only [TC.Sectors.path_unusedLvl, TC.Sectors.path_lvl, reduceCtorEq, and_false,
        Option.some.injEq, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
        and_true, true_and]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_eq_single (0 : Fin 2)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single h]
        · rw [Finset.sum_eq_single (orderCtrl π)]
          · rw [Finset.sum_eq_single (S.lvl .zero h g)]
            · rw [Finset.sum_eq_single (0 : Fin 2)]
              · rw [Finset.sum_eq_single j]
                · rw [Finset.sum_eq_single h]
                  · simp
                  · intro h₁' _ hh₁'; simp [Ne.symm hh₁']
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · intro j₁ _ hj₁; exact Finset.sum_eq_zero fun h₁' _ => by simp [Ne.symm hj₁]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro c₁ _ hc₁; exact Finset.sum_eq_zero fun j₁ _ =>
                  Finset.sum_eq_zero fun h₁' _ => by simp [Ne.symm hc₁]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro y _ hy; exact Finset.sum_eq_zero fun c₁ _ =>
                Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun h₁' _ => by
                  simp [Ne.symm hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro C₁ _ hC₁; exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun c₁ _ =>
              Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun h₁' _ => by
                simp [Ne.symm hC₁]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro h' _ hh'
          have h0 := (LCScoreAux.ideal1W_diag S pA ηA pB ηB r π θ ab (orderCtrl π) 0 j h').2.1
            .zero h g (Ne.symm hh')
          simp [h0]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro c _ hc
        exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun h' _ => by
          have hz := LCScoreAux.ideal1W_eq_zero_of_ne S pA ηA pB ηB r π θ ab
            (C := orderCtrl π) (S.lvl .zero h g) (c := c) j h' (Or.inr hc)
          simp [hz]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro C _ hC; exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun c _ =>
        Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun h' _ => by
          have hz := LCScoreAux.ideal1W_eq_zero_of_ne S pA ηA pB ηB r π θ ab
            (C := C) x (c := c) j h' (Or.inl hC)
          simp [hz]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hterm]
  have hswap : ∀ F : Lab1 k κ × Lab1 k κ → Fin 2 → TC.Dat k → TC.Dat k → ℂ,
      ∑ ab, ∑ h, ∑ g, ∑ j, F ab h g j = ∑ h, ∑ g, ∑ j, ∑ ab, F ab h g j := by
    intro F
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_comm
  rw [hswap]
  have h2ne : (2 ^ k : ℂ) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hcoef : ∀ p : ℝ, 0 ≤ p →
      star ((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
          (Real.sqrt r : ℂ) * (Real.sqrt p : ℂ)) *
        ((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
          (Real.sqrt r : ℂ) * (Real.sqrt p : ℂ)) =
      (2 * (2 ^ k : ℂ) ^ 3)⁻¹ * ((r * p : ℝ) : ℂ) := by
    intro p hp
    have h1 : star (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ *
        (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ = ((2 * (2 ^ k : ℝ) : ℝ) : ℂ)⁻¹ :=
      LCScoreAux.star_inv_sqrt_mul (by positivity)
    have h2 : star (((2 ^ k : ℝ) : ℂ)⁻¹) * ((2 ^ k : ℝ) : ℂ)⁻¹ =
        (((2 ^ k : ℝ) : ℂ) ^ 2)⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, sq]
    calc star ((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
            (Real.sqrt r : ℂ) * (Real.sqrt p : ℂ)) *
          ((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
            (Real.sqrt r : ℂ) * (Real.sqrt p : ℂ))
        = (star (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹) *
          (star (((2 ^ k : ℝ) : ℂ)⁻¹) * ((2 ^ k : ℝ) : ℂ)⁻¹) *
          (star (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) *
          (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) := by simp only [star_mul']; ring
      _ = ((2 * (2 ^ k : ℝ) : ℝ) : ℂ)⁻¹ * (((2 ^ k : ℝ) : ℂ) ^ 2)⁻¹ * (r : ℂ) * (p : ℂ) := by
          rw [h1, h2, LCScoreAux.star_ofReal_sqrt_mul hr.1,
            LCScoreAux.star_ofReal_sqrt_mul hp]
      _ = (2 * (2 ^ k : ℂ) ^ 3)⁻¹ * ((r * p : ℝ) : ℂ) := by
          push_cast; field_simp
  have hsum_prod_on : ∀ (p q : TC.Dat k → Lab1 k κ → ℂ),
      (∀ v v', star (p v) ⬝ᵥ p v' = if v = v' then 1 else 0) →
      (∀ v, star (q v) ⬝ᵥ q v = 1) →
      ∑ ab : Lab1 k κ × Lab1 k κ,
        star (∑ v : TC.Dat k, p v ab.1 * q v ab.2) *
          (∑ v' : TC.Dat k, p v' ab.1 * q v' ab.2) = (2 ^ k : ℂ) := by
    intro p q hp hq
    rw [Fintype.sum_prod_type]
    have hexp : ∀ (κA κB : Lab1 k κ),
        star (∑ v : TC.Dat k, p v κA * q v κB) * (∑ v' : TC.Dat k, p v' κA * q v' κB) =
          ∑ v : TC.Dat k, ∑ v' : TC.Dat k,
            (star (p v κA) * p v' κA) * (star (q v κB) * q v' κB) := by
      intro κA κB
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [star_mul']; ring
    simp_rw [hexp]
    have hswap4 : ∀ (F : Lab1 k κ → Lab1 k κ → TC.Dat k → TC.Dat k → ℂ),
        ∑ κA, ∑ κB, ∑ v, ∑ v', F κA κB v v' = ∑ v, ∑ v', ∑ κA, ∑ κB, F κA κB v v' := by
      intro F
      calc ∑ κA, ∑ κB, ∑ v, ∑ v', F κA κB v v'
          = ∑ κA, ∑ v, ∑ κB, ∑ v', F κA κB v v' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ v, ∑ κA, ∑ κB, ∑ v', F κA κB v v' := Finset.sum_comm
        _ = ∑ v, ∑ κA, ∑ v', ∑ κB, F κA κB v v' :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ v, ∑ v', ∑ κA, ∑ κB, F κA κB v v' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap4]
    have hfac : ∀ v v' : TC.Dat k,
        ∑ κA : Lab1 k κ, ∑ κB : Lab1 k κ,
            (star (p v κA) * p v' κA) * (star (q v κB) * q v' κB) =
          (star (p v) ⬝ᵥ p v') * (star (q v) ⬝ᵥ q v') := fun v v' => by
      simp only [dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    have hdiag : ∀ v : TC.Dat k,
        ∑ v' : TC.Dat k, ∑ κA : Lab1 k κ, ∑ κB : Lab1 k κ,
            (star (p v κA) * p v' κA) * (star (q v κB) * q v' κB) = 1 := fun v => by
      rw [Finset.sum_eq_single v]
      · rw [hfac, hp, hq]; simp
      · intro v' _ hv'; rw [hfac, hp, if_neg (Ne.symm hv'), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    calc ∑ v : TC.Dat k, ∑ v' : TC.Dat k, ∑ κA : Lab1 k κ, ∑ κB : Lab1 k κ,
            (star (p v κA) * p v' κA) * (star (q v κB) * q v' κB)
        = ∑ v : TC.Dat k, (1 : ℂ) := Finset.sum_congr rfl fun v _ => hdiag v
      _ = (2 ^ k : ℂ) := by
          simp only [Finset.sum_const, Finset.card_univ, TC.card_dat, nsmul_eq_mul, mul_one]
          push_cast; rfl
  cases π
  · have hfirst : ∀ (ab : Lab1 k κ × Lab1 k κ) (h : Fin 2) (g j : TC.Dat k),
        ideal1W S pA ηA pB ηB r false θ ab ((orderCtrl false, S.lvl .zero h g), (0, j, h)) =
          ((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
              (Real.sqrt r : ℂ) * (Real.sqrt pB : ℂ)) *
            ∑ v : TC.Dat k, envP ηA j v ab.1 * envCB ηB θ.Yh θ.Zh v g ab.2 := by
      intro ⟨κA, κB⟩ h g j
      simpa only [orderCtrl, Bool.false_eq_true, ↓reduceIte, and_self] using
        ideal1W_first_apply S pA ηA pB ηB r θ κA κB h g 0 j h
    simp_rw [hfirst]
    have hinner : ∀ (h : Fin 2) (g j : TC.Dat k),
        ∑ ab : Lab1 k κ × Lab1 k κ,
          star (∑ v : TC.Dat k, envP ηA j v ab.1 * envCB ηB θ.Yh θ.Zh v g ab.2) *
          (∑ v' : TC.Dat k, envP ηA j v' ab.1 * envCB ηB θ.Yh θ.Zh v' g ab.2) =
        (2 ^ k : ℂ) := fun h g j =>
      hsum_prod_on (fun v => envP ηA j v) (fun v => envCB ηB θ.Yh θ.Zh v g)
        (fun v v' => by simpa only [true_and] using envP_orthonormal (κ := κ) hηA j v j v')
        (fun v => by simpa only [and_self, ↓reduceIte] using
          envC_orthonormal (κ := κ) hηB θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) v g v g)
    have hfactor : ∀ (h : Fin 2) (g j : TC.Dat k),
        ∑ ab : Lab1 k κ × Lab1 k κ,
          star (((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
              (Real.sqrt r : ℂ) * (Real.sqrt pB : ℂ)) *
            ∑ v : TC.Dat k, envP ηA j v ab.1 * envCB ηB θ.Yh θ.Zh v g ab.2) *
          (((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
              (Real.sqrt r : ℂ) * (Real.sqrt pB : ℂ)) *
            ∑ v' : TC.Dat k, envP ηA j v' ab.1 * envCB ηB θ.Yh θ.Zh v' g ab.2) =
        (2 * (2 ^ k : ℂ) ^ 3)⁻¹ * ((r * pB : ℝ) : ℂ) * (2 ^ k : ℂ) := by
      intro h g j
      calc ∑ ab : Lab1 k κ × Lab1 k κ,
              star (((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
                  (Real.sqrt r : ℂ) * (Real.sqrt pB : ℂ)) *
                ∑ v : TC.Dat k, envP ηA j v ab.1 * envCB ηB θ.Yh θ.Zh v g ab.2) *
              (((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
                  (Real.sqrt r : ℂ) * (Real.sqrt pB : ℂ)) *
                ∑ v' : TC.Dat k, envP ηA j v' ab.1 * envCB ηB θ.Yh θ.Zh v' g ab.2)
          = (star ((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
                (Real.sqrt r : ℂ) * (Real.sqrt pB : ℂ)) *
              ((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
                (Real.sqrt r : ℂ) * (Real.sqrt pB : ℂ))) *
            ∑ ab : Lab1 k κ × Lab1 k κ,
              star (∑ v : TC.Dat k, envP ηA j v ab.1 * envCB ηB θ.Yh θ.Zh v g ab.2) *
              (∑ v' : TC.Dat k, envP ηA j v' ab.1 * envCB ηB θ.Yh θ.Zh v' g ab.2) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ab _ => by rw [star_mul']; ring
        _ = (2 * (2 ^ k : ℂ) ^ 3)⁻¹ * ((r * pB : ℝ) : ℂ) * (2 ^ k : ℂ) := by
              rw [hcoef pB hpB.1, hinner h g j]
    have hsum_all : ∑ h : Fin 2, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
        ∑ ab : Lab1 k κ × Lab1 k κ,
          star (((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
              (Real.sqrt r : ℂ) * (Real.sqrt pB : ℂ)) *
            ∑ v : TC.Dat k, envP ηA j v ab.1 * envCB ηB θ.Yh θ.Zh v g ab.2) *
          (((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
              (Real.sqrt r : ℂ) * (Real.sqrt pB : ℂ)) *
            ∑ v' : TC.Dat k, envP ηA j v' ab.1 * envCB ηB θ.Yh θ.Zh v' g ab.2) =
        ∑ h : Fin 2, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
          (2 * (2 ^ k : ℂ) ^ 3)⁻¹ * ((r * pB : ℝ) : ℂ) * (2 ^ k : ℂ) :=
      Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g _ =>
        Finset.sum_congr rfl fun j _ => hfactor h g j
    rw [hsum_all]
    simp only [Finset.sum_const, Finset.card_univ, TC.card_dat, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  · have hsecond : ∀ (ab : Lab1 k κ × Lab1 k κ) (h : Fin 2) (a i : TC.Dat k),
        ideal1W S pA ηA pB ηB r true θ ab ((orderCtrl true, S.lvl .zero h a), (0, i, h)) =
          ((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
              (Real.sqrt r : ℂ) * (Real.sqrt pA : ℂ)) *
            ∑ u : TC.Dat k, envC ηA θ.Xh θ.Zh u a ab.1 * envP ηB i u ab.2 := by
      intro ⟨κA, κB⟩ h a i
      simpa only [orderCtrl, ↓reduceIte, and_self] using
        ideal1W_second_apply S pA ηA pB ηB r θ κA κB h a 0 i h
    simp_rw [hsecond]
    have hinner : ∀ (h : Fin 2) (a i : TC.Dat k),
        ∑ ab : Lab1 k κ × Lab1 k κ,
          star (∑ u : TC.Dat k, envC ηA θ.Xh θ.Zh u a ab.1 * envP ηB i u ab.2) *
          (∑ u' : TC.Dat k, envC ηA θ.Xh θ.Zh u' a ab.1 * envP ηB i u' ab.2) =
        (2 ^ k : ℂ) := fun h a i =>
      hsum_prod_on (fun u => envC ηA θ.Xh θ.Zh u a) (fun u => envP ηB i u)
        (fun u u' => by simpa only [and_true] using
          envC_orthonormal (κ := κ) hηA θ.Xh θ.Zh u a u' a)
        (fun u => by simpa only [and_self, ↓reduceIte] using
          envP_orthonormal (κ := κ) hηB i u i u)
    have hfactor : ∀ (h : Fin 2) (a i : TC.Dat k),
        ∑ ab : Lab1 k κ × Lab1 k κ,
          star (((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
              (Real.sqrt r : ℂ) * (Real.sqrt pA : ℂ)) *
            ∑ u : TC.Dat k, envC ηA θ.Xh θ.Zh u a ab.1 * envP ηB i u ab.2) *
          (((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
              (Real.sqrt r : ℂ) * (Real.sqrt pA : ℂ)) *
            ∑ u' : TC.Dat k, envC ηA θ.Xh θ.Zh u' a ab.1 * envP ηB i u' ab.2) =
        (2 * (2 ^ k : ℂ) ^ 3)⁻¹ * ((r * pA : ℝ) : ℂ) * (2 ^ k : ℂ) := by
      intro h a i
      calc ∑ ab : Lab1 k κ × Lab1 k κ,
              star (((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
                  (Real.sqrt r : ℂ) * (Real.sqrt pA : ℂ)) *
                ∑ u : TC.Dat k, envC ηA θ.Xh θ.Zh u a ab.1 * envP ηB i u ab.2) *
              (((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
                  (Real.sqrt r : ℂ) * (Real.sqrt pA : ℂ)) *
                ∑ u' : TC.Dat k, envC ηA θ.Xh θ.Zh u' a ab.1 * envP ηB i u' ab.2)
          = (star ((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
                (Real.sqrt r : ℂ) * (Real.sqrt pA : ℂ)) *
              ((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
                (Real.sqrt r : ℂ) * (Real.sqrt pA : ℂ))) *
            ∑ ab : Lab1 k κ × Lab1 k κ,
              star (∑ u : TC.Dat k, envC ηA θ.Xh θ.Zh u a ab.1 * envP ηB i u ab.2) *
              (∑ u' : TC.Dat k, envC ηA θ.Xh θ.Zh u' a ab.1 * envP ηB i u' ab.2) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ab _ => by rw [star_mul']; ring
        _ = (2 * (2 ^ k : ℂ) ^ 3)⁻¹ * ((r * pA : ℝ) : ℂ) * (2 ^ k : ℂ) := by
              rw [hcoef pA hpA.1, hinner h a i]
    have hsum_all : ∑ h : Fin 2, ∑ a : TC.Dat k, ∑ i : TC.Dat k,
        ∑ ab : Lab1 k κ × Lab1 k κ,
          star (((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
              (Real.sqrt r : ℂ) * (Real.sqrt pA : ℂ)) *
            ∑ u : TC.Dat k, envC ηA θ.Xh θ.Zh u a ab.1 * envP ηB i u ab.2) *
          (((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
              (Real.sqrt r : ℂ) * (Real.sqrt pA : ℂ)) *
            ∑ u' : TC.Dat k, envC ηA θ.Xh θ.Zh u' a ab.1 * envP ηB i u' ab.2) =
        ∑ h : Fin 2, ∑ a : TC.Dat k, ∑ i : TC.Dat k,
          (2 * (2 ^ k : ℂ) ^ 3)⁻¹ * ((r * pA : ℝ) : ℂ) * (2 ^ k : ℂ) :=
      Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun i _ => hfactor h a i
    rw [hsum_all]
    simp only [Finset.sum_const, Finset.card_univ, TC.card_dat, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp

/-- **The ideal cross block** `f^{id} = Tr_rest |ψ^{id}_second⟩⟨ψ^{id}_first|` on `Dat k × Dat k`
(`(F, R)`, eq. `(cross)`). -/
def idealCross (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : Theta1 k κ) :
    CMatrix (TC.Dat k × TC.Dat k) :=
  Matrix.of fun p q =>
    ∑ ab : Lab1 k κ × Lab1 k κ, ∑ c : Fin 2, ∑ h : Fin 2, ∑ h' : Fin 2,
      ideal1W S pA ηA pB ηB r true θ ab ((1, S.lvl .zero h p.1), (c, p.2, h')) *
        star (ideal1W S pA ηA pB ηB r false θ ab ((0, S.lvl .zero h q.1), (c, q.2, h')))

/-- **C26, eq. `(cross)`** (LApp `[L2](1)-(2)`): the ideal cross block of the regime-1 family is
`f^{id}_{(a, i), (g, j)} = r √(p_A p_B) η_A η_B ‖Z‖²_HS / n³ · X_{aj} conj(Y_{gi})`.  Notice
`r √(p_A p_B) = √(π_A π_B)` where `π_x = r p_x`. -/
theorem ideal_cross (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : 0 ≤ pA) (hηA : 0 ≤ ηA) (hpB : 0 ≤ pB) (hηB : 0 ≤ ηB) (hr : 0 ≤ r)
    (θ : Theta1 k κ) (a i g j : TC.Dat k) :
    idealCross S pA ηA pB ηB r θ (a, i) (g, j) =
      ((r * Real.sqrt (pA * pB) * ηA * ηB * hsNormSq θ.Z / (2 ^ k : ℝ) ^ 3 : ℝ) : ℂ) *
        θ.X a j * star (θ.Y g i) := by
  unfold idealCross
  have hfirst : ∀ (ab : Lab1 k κ × Lab1 k κ) (h : Fin 2) (c h' : Fin 2),
      ideal1W S pA ηA pB ηB r false θ ab ((0, S.lvl .zero h g), (c, j, h')) =
        if c = 0 ∧ h = h' then
          (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
            (Real.sqrt r : ℂ) * (Real.sqrt pB : ℂ) *
            ∑ v : TC.Dat k, envP ηA j v ab.1 * envCB ηB θ.Yh θ.Zh v g ab.2
        else 0 := fun ⟨κA, κB⟩ h c h' =>
    ideal1W_first_apply S pA ηA pB ηB r θ κA κB h g c j h'
  have hsecond : ∀ (ab : Lab1 k κ × Lab1 k κ) (h : Fin 2) (c h' : Fin 2),
      ideal1W S pA ηA pB ηB r true θ ab ((1, S.lvl .zero h a), (c, i, h')) =
        if c = 0 ∧ h = h' then
          (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
            (Real.sqrt r : ℂ) * (Real.sqrt pA : ℂ) *
            ∑ u : TC.Dat k, envC ηA θ.Xh θ.Zh u a ab.1 * envP ηB i u ab.2
        else 0 := fun ⟨κA, κB⟩ h c h' =>
    ideal1W_second_apply S pA ηA pB ηB r θ κA κB h a c i h'
  simp only [Matrix.of_apply, hsecond, hfirst]
  have hc_sum : ∀ ab : Lab1 k κ × Lab1 k κ,
      ∑ c : Fin 2, ∑ h : Fin 2, ∑ h' : Fin 2,
        (if c = 0 ∧ h = h' then
          (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
            (Real.sqrt r : ℂ) * (Real.sqrt pA : ℂ) *
            ∑ u : TC.Dat k, envC ηA θ.Xh θ.Zh u a ab.1 * envP ηB i u ab.2
        else 0) *
        star (if c = 0 ∧ h = h' then
          (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
            (Real.sqrt r : ℂ) * (Real.sqrt pB : ℂ) *
            ∑ v : TC.Dat k, envP ηA j v ab.1 * envCB ηB θ.Yh θ.Zh v g ab.2
        else 0) =
      ((r * Real.sqrt (pA * pB) / (2 ^ k : ℝ) ^ 3 : ℝ) : ℂ) *
        ((∑ u : TC.Dat k, envC ηA θ.Xh θ.Zh u a ab.1 * envP ηB i u ab.2) *
          star (∑ v : TC.Dat k, envP ηA j v ab.1 * envCB ηB θ.Yh θ.Zh v g ab.2)) := by
    intro ab
    have hcoeff : (2 : ℂ) *
        ((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
          (Real.sqrt r : ℂ) * (Real.sqrt pA : ℂ)) *
        star ((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
          (Real.sqrt r : ℂ) * (Real.sqrt pB : ℂ)) =
        ((r * Real.sqrt (pA * pB) / (2 ^ k : ℝ) ^ 3 : ℝ) : ℂ) := by
      have hsq2 : (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ *
          star (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ = ((2 * (2 ^ k : ℝ) : ℝ) : ℂ)⁻¹ := by
        rw [mul_comm]; exact LCScoreAux.star_inv_sqrt_mul (by positivity)
      have hsqr : (Real.sqrt r : ℂ) * star (Real.sqrt r : ℂ) = (r : ℂ) :=
        LCScoreAux.ofReal_sqrt_mul_star hr
      have hsqrt_ab : (Real.sqrt pA : ℂ) * star (Real.sqrt pB : ℂ) =
          (Real.sqrt (pA * pB) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.sqrt_mul hpA]
      have hst : star (((2 ^ k : ℝ) : ℂ)⁻¹) = ((2 ^ k : ℝ) : ℂ)⁻¹ := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      have h2ne : (2 ^ k : ℂ) ≠ 0 := pow_ne_zero _ two_ne_zero
      calc (2 : ℂ) *
            ((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
              (Real.sqrt r : ℂ) * (Real.sqrt pA : ℂ)) *
            star ((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
              (Real.sqrt r : ℂ) * (Real.sqrt pB : ℂ))
          = (2 : ℂ) *
            ((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * star (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹) *
            (((2 ^ k : ℝ) : ℂ)⁻¹ * star (((2 ^ k : ℝ) : ℂ)⁻¹)) *
            ((Real.sqrt r : ℂ) * star (Real.sqrt r : ℂ)) *
            ((Real.sqrt pA : ℂ) * star (Real.sqrt pB : ℂ)) := by simp only [star_mul']; ring
        _ = (2 : ℂ) * ((2 * (2 ^ k : ℝ) : ℝ) : ℂ)⁻¹ * (((2 ^ k : ℝ) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹) *
            (r : ℂ) * (Real.sqrt (pA * pB) : ℂ) := by
            rw [hsq2, hst, hsqr, hsqrt_ab]
        _ = ((r * Real.sqrt (pA * pB) / (2 ^ k : ℝ) ^ 3 : ℝ) : ℂ) := by
            push_cast; field_simp
    rw [Finset.sum_eq_single (0 : Fin 2)]
    · have hh : ∑ h : Fin 2, ∑ h' : Fin 2,
          (if (0 : Fin 2) = 0 ∧ h = h' then
            (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
              (Real.sqrt r : ℂ) * (Real.sqrt pA : ℂ) *
              ∑ u : TC.Dat k, envC ηA θ.Xh θ.Zh u a ab.1 * envP ηB i u ab.2
          else 0) *
          star (if (0 : Fin 2) = 0 ∧ h = h' then
            (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
              (Real.sqrt r : ℂ) * (Real.sqrt pB : ℂ) *
              ∑ v : TC.Dat k, envP ηA j v ab.1 * envCB ηB θ.Yh θ.Zh v g ab.2
          else 0) =
          (2 : ℂ) *
            ((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
              (Real.sqrt r : ℂ) * (Real.sqrt pA : ℂ)) *
            star ((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
              (Real.sqrt r : ℂ) * (Real.sqrt pB : ℂ)) *
            ((∑ u : TC.Dat k, envC ηA θ.Xh θ.Zh u a ab.1 * envP ηB i u ab.2) *
              star (∑ v : TC.Dat k, envP ηA j v ab.1 * envCB ηB θ.Yh θ.Zh v g ab.2)) := by
        have h1 : ∀ h : Fin 2, ∑ h' : Fin 2,
            (if h = h' then
              (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
                (Real.sqrt r : ℂ) * (Real.sqrt pA : ℂ) *
                ∑ u : TC.Dat k, envC ηA θ.Xh θ.Zh u a ab.1 * envP ηB i u ab.2
            else 0) *
            star (if h = h' then
              (Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
                (Real.sqrt r : ℂ) * (Real.sqrt pB : ℂ) *
                ∑ v : TC.Dat k, envP ηA j v ab.1 * envCB ηB θ.Yh θ.Zh v g ab.2
            else 0) =
            ((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
              (Real.sqrt r : ℂ) * (Real.sqrt pA : ℂ)) *
            star ((Real.sqrt (2 * (2 ^ k : ℝ)) : ℂ)⁻¹ * ((2 ^ k : ℝ) : ℂ)⁻¹ *
              (Real.sqrt r : ℂ) * (Real.sqrt pB : ℂ)) *
            ((∑ u : TC.Dat k, envC ηA θ.Xh θ.Zh u a ab.1 * envP ηB i u ab.2) *
              star (∑ v : TC.Dat k, envP ηA j v ab.1 * envCB ηB θ.Yh θ.Zh v g ab.2)) := by
          intro h
          rw [Finset.sum_eq_single h]
          · simp only [↓reduceIte, star_mul']; ring
          · intro h' _ hh'; simp [Ne.symm hh']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp only [true_and]
        simp_rw [h1]
        rw [Fin.sum_univ_two]
        ring
      rw [hh, hcoeff]
    · intro c _ hc; exact Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun h' _ => by
        simp [hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hc_sum]
  rw [← Finset.mul_sum]
  have hsum_ab : ∑ ab : Lab1 k κ × Lab1 k κ,
        (∑ u : TC.Dat k, envC ηA θ.Xh θ.Zh u a ab.1 * envP ηB i u ab.2) *
          star (∑ v : TC.Dat k, envP ηA j v ab.1 * envCB ηB θ.Yh θ.Zh v g ab.2) =
      (ηA : ℂ) * (ηB : ℂ) * ((hsNormSq θ.Z : ℝ) : ℂ) * θ.X a j * star (θ.Y g i) := by
    rw [Fintype.sum_prod_type]
    simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum, star_mul']
    have hpull : ∑ κA : Lab1 k κ, ∑ κB : Lab1 k κ, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
          envC ηA θ.Xh θ.Zh u a κA * envP ηB i u κB *
            (star (envP ηA j v κA) * star (envCB ηB θ.Yh θ.Zh v g κB)) =
        ∑ u : TC.Dat k, ∑ v : TC.Dat k,
          (star (envP (κ := κ) ηA j v) ⬝ᵥ envC ηA θ.Xh θ.Zh u a) *
            star (star (envP (κ := κ) ηB i u) ⬝ᵥ envCB ηB θ.Yh θ.Zh v g) := by
      calc ∑ κA : Lab1 k κ, ∑ κB : Lab1 k κ, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
              envC ηA θ.Xh θ.Zh u a κA * envP ηB i u κB *
                (star (envP ηA j v κA) * star (envCB ηB θ.Yh θ.Zh v g κB))
          = ∑ κA : Lab1 k κ, ∑ u : TC.Dat k, ∑ κB : Lab1 k κ, ∑ v : TC.Dat k, _ :=
            Finset.sum_congr rfl fun κA _ => Finset.sum_comm
        _ = ∑ u : TC.Dat k, ∑ κA : Lab1 k κ, ∑ κB : Lab1 k κ, ∑ v : TC.Dat k, _ := Finset.sum_comm
        _ = ∑ u : TC.Dat k, ∑ κA : Lab1 k κ, ∑ v : TC.Dat k, ∑ κB : Lab1 k κ, _ :=
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun κA _ => Finset.sum_comm
        _ = ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ κA : Lab1 k κ, ∑ κB : Lab1 k κ, _ :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ u : TC.Dat k, ∑ v : TC.Dat k,
              (star (envP (κ := κ) ηA j v) ⬝ᵥ envC ηA θ.Xh θ.Zh u a) *
                star (star (envP (κ := κ) ηB i u) ⬝ᵥ envCB ηB θ.Yh θ.Zh v g) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star,
              Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun κA _ => Finset.sum_congr rfl fun κB _ => by ring
    rw [hpull]
    simp_rw [inner_envP_envC hηA, inner_envP_envC_transpose hηB, star_mul', star_star,
      Complex.star_def, Complex.conj_ofReal]
    rw [TC.ofReal_hsNormSq θ.Z]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      simp only [Complex.star_def]; ring
  rw [hsum_ab]
  push_cast
  ring

/-- **The ideal score** `Tr (scoreOp θ * f^{id}) = ∑ X̄_{aj} Y_{gi} f^{id}_{ai,gj}` (C26). -/
def idealScore (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : Theta1 k κ) : ℂ :=
  (scoreOp θ * idealCross S pA ηA pB ηB r θ).trace

/-- **C26 / `[L2](3)`**: pointwise, the ideal score equals
`r √(p_A p_B) η_A η_B ‖X‖²_HS ‖Y‖²_HS ‖Z‖²_HS / n³ = r √(p_A p_B) η_A η_B · blockScore θ.1`. -/
theorem idealScore_eq (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : 0 ≤ pA) (hηA : 0 ≤ ηA) (hpB : 0 ≤ pB) (hηB : 0 ≤ ηB) (hr : 0 ≤ r)
    (θ : Theta1 k κ) :
    idealScore S pA ηA pB ηB r θ =
      ((r * Real.sqrt (pA * pB) * ηA * ηB * TC.blockScore θ.1 : ℝ) : ℂ) := by
  simp only [idealScore, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    scoreOp_apply, ideal_cross S hpA hηA hpB hηB hr]
  set c : ℂ := ((r * Real.sqrt (pA * pB) * ηA * ηB * hsNormSq θ.Z / (2 ^ k : ℝ) ^ 3 : ℝ) : ℂ)
  calc ∑ g : TC.Dat k, ∑ j : TC.Dat k, ∑ a : TC.Dat k, ∑ i : TC.Dat k,
          θ.Y g i * star (θ.X a j) * (c * θ.X a j * star (θ.Y g i))
      = c * ((∑ a : TC.Dat k, ∑ j : TC.Dat k, star (θ.X a j) * θ.X a j) *
          (∑ g : TC.Dat k, ∑ i : TC.Dat k, star (θ.Y g i) * θ.Y g i)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        calc ∑ g : TC.Dat k, ∑ j : TC.Dat k, ∑ a : TC.Dat k, ∑ i : TC.Dat k,
                θ.Y g i * star (θ.X a j) * (c * θ.X a j * star (θ.Y g i))
            = ∑ g : TC.Dat k, ∑ a : TC.Dat k, ∑ j : TC.Dat k, ∑ i : TC.Dat k, _ :=
              Finset.sum_congr rfl fun g _ => Finset.sum_comm
          _ = ∑ a : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k, ∑ i : TC.Dat k, _ := Finset.sum_comm
          _ = ∑ a : TC.Dat k, ∑ j : TC.Dat k, ∑ g : TC.Dat k, ∑ i : TC.Dat k, _ :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ a : TC.Dat k, ∑ j : TC.Dat k, ∑ g : TC.Dat k, ∑ i : TC.Dat k,
                c * (star (θ.X a j) * θ.X a j * (star (θ.Y g i) * θ.Y g i)) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => by ring
    _ = c * (((hsNormSq θ.X : ℝ) : ℂ) * ((hsNormSq θ.Y : ℝ) : ℂ)) := by
        rw [← TC.ofReal_hsNormSq θ.X, ← TC.ofReal_hsNormSq θ.Y]
    _ = ((r * Real.sqrt (pA * pB) * ηA * ηB * TC.blockScore θ.1 : ℝ) : ℂ) := by
        simp only [c, TC.blockScore, TC.card_dat, Nat.cast_pow, Nat.cast_ofNat]
        push_cast; ring

/-- The two-sided control test `O(scoreTestY S θ)` on the ideal control-Bell output equals
`Re (idealScore S pA ηA pB ηB r θ)` (C27). -/
theorem idealScore_eq_twoSided (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : Theta1 k κ) :
    (twoSidedOp (scoreTestY S θ) *
        idealOut (boxA1_iso S hpA hηA θ) (boxB1_iso S hpB hηB hr θ) (bellInput S)).trace =
      ((idealScore S pA ηA pB ηB r θ).re : ℂ) := by
  rw [ideal_twoSided]
  congr 2
  have hterm : ∀ ab : Lab1 k κ × Lab1 k κ,
      star (idealBranch (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso (basisInput S false) ab) ⬝ᵥ
          (ctrlCrossOp (scoreTestY S θ) *ᵥ
            idealBranch (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso (basisInput S true) ab) =
        ∑ c : Fin 2, ∑ h : Fin 2, ∑ h' : Fin 2, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
          ∑ a : TC.Dat k, ∑ i : TC.Dat k,
            scoreOp θ (g, j) (a, i) *
              (ideal1W S pA ηA pB ηB r true θ ab ((1, S.lvl .zero h a), (c, i, h')) *
                star (ideal1W S pA ηA pB ηB r false θ ab ((0, S.lvl .zero h g), (c, j, h')))) := by
    intro ab
    rw [ctrlCrossOp_scoreTestY]
    have hpull : star (idealBranch (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso
          (basisInput S false) ab) ⬝ᵥ
          ((corr1 S false θ * ctrlCrossOp (liftDataRef S (scoreOp θ)) * (corr1 S true θ)ᴴ) *ᵥ
            idealBranch (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso (basisInput S true) ab) =
        star (ideal1W S pA ηA pB ηB r false θ ab) ⬝ᵥ
          (ctrlCrossOp (liftDataRef S (scoreOp θ)) *ᵥ ideal1W S pA ηA pB ηB r true θ ab) := by
      have hv : (corr1 S false θ * ctrlCrossOp (liftDataRef S (scoreOp θ)) * (corr1 S true θ)ᴴ) *ᵥ
            idealBranch (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso (basisInput S true) ab =
          corr1 S false θ *ᵥ
            (ctrlCrossOp (liftDataRef S (scoreOp θ)) *ᵥ ideal1W S pA ηA pB ηB r true θ ab) := by
        simp only [ideal1W, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      rw [hv, Matrix.dotProduct_mulVec]
      have hst : star (idealBranch (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso
            (basisInput S false) ab) ᵥ* corr1 S false θ =
          star (ideal1W S pA ηA pB ηB r false θ ab) := by
        rw [ideal1W, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [hst]
    rw [hpull, LCScoreAux.dotProduct_ctrlCrossOp_liftDataRef]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun h _ =>
      Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun g _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hterm]
  simp only [idealScore, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    idealCross, Matrix.of_apply]
  simp_rw [Fintype.sum_prod_type (α₁ := TC.Dat k) (α₂ := TC.Dat k)]
  simp only [Finset.mul_sum]
  have hreord : ∀ {α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ : Type}
      [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype α₄]
      [Fintype β₁] [Fintype β₂] [Fintype β₃] [Fintype β₄]
      (F : α₁ → α₂ → α₃ → α₄ → β₁ → β₂ → β₃ → β₄ → ℂ),
      ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ =
      ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ := by
    intro α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ _ _ _ _ _ _ _ _ F
    have hmove : ∀ {γ : Type} [Fintype γ]
        (G : γ → β₁ → β₂ → β₃ → β₄ → ℂ),
        ∑ x, ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, G x b₁ b₂ b₃ b₄ =
        ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ x, G x b₁ b₂ b₃ b₄ := by
      intro γ _ G
      calc ∑ x, ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, G x b₁ b₂ b₃ b₄
          = ∑ b₁, ∑ x, ∑ b₂, ∑ b₃, ∑ b₄, G x b₁ b₂ b₃ b₄ := Finset.sum_comm
        _ = ∑ b₁, ∑ b₂, ∑ x, ∑ b₃, ∑ b₄, G x b₁ b₂ b₃ b₄ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b₁, ∑ b₂, ∑ b₃, ∑ x, ∑ b₄, G x b₁ b₂ b₃ b₄ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ x, G x b₁ b₂ b₃ b₄ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    calc ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
        = ∑ a₁, ∑ a₂, ∑ a₃, ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ a₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ :=
          Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
            Finset.sum_congr rfl fun a₃ _ =>
              hmove (γ := α₄) fun a₄ b₁ b₂ b₃ b₄ => F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
      _ = ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ :=
          Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
            hmove (γ := α₃) fun a₃ b₁ b₂ b₃ b₄ => ∑ a₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
      _ = ∑ a₁, ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ a₂, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ :=
          Finset.sum_congr rfl fun a₁ _ =>
            hmove (γ := α₂) fun a₂ b₁ b₂ b₃ b₄ => ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
      _ = ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ :=
          hmove (γ := α₁) fun a₁ b₁ b₂ b₃ b₄ => ∑ a₂, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
  exact hreord (α₁ := Lab1 k κ × Lab1 k κ) (α₂ := Fin 2) (α₃ := Fin 2) (α₄ := Fin 2)
    (β₁ := TC.Dat k) (β₂ := TC.Dat k) (β₃ := TC.Dat k) (β₄ := TC.Dat k)
    fun ab c h h' g j a i =>
      scoreOp θ (g, j) (a, i) *
        (ideal1W S pA ηA pB ηB r true θ ab ((1, S.lvl .zero h a), (c, i, h')) *
          star (ideal1W S pA ηA pB ηB r false θ ab ((0, S.lvl .zero h g), (c, j, h'))))

end Ideal

/-! ### Circuit cross block, score, path-0 mass and pointwise bound (C27) -/

section Circuit

variable {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
  (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

/-- **The corrected purified output** `w_π = (C_π ⊗ 1)ᴴ v_π` (D7) of the protocol `P` on the
regime-1 boxes and the basis-control input of order `π`. -/
def corr1W (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool) (θ : Theta1 k κ) :
    OmegaOut P (Ref k) (Lab1 k κ) (Lab1 k κ) → ℂ :=
  (outRefOp P (Lab1 k κ) (Lab1 k κ) (corr1 S π θ))ᴴ *ᵥ
    final P (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso (basisInput S π)

/-- With no terminal rotations (`U = V = 1`, fixed error), `w_π = v_π`. -/
theorem corr1W_one (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool)
    (t : TC.HiddenTriple (TC.Dat k) κ) :
    corr1W P S pA ηA pB ηB r π (t, (1, 1)) =
      final P (boxA1 S pA ηA (t, (1, 1))).iso (boxB1 S pB ηB r (t, (1, 1))).iso
        (basisInput S π) := by
  rw [corr1W, corr1_one, LCErrorTestsAux.outRefOp_one, Matrix.conjTranspose_one,
    Matrix.one_mulVec]

/-- **The circuit cross block** `f = Tr_rest |ψ_second⟩⟨ψ_first|` on `Dat k × Dat k` (`(F, R)`,
LApp `crossBlockOf`, LC C27). -/
def circuitCross (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : Theta1 k κ) :
    CMatrix (TC.Dat k × TC.Dat k) :=
  Matrix.of fun p q =>
    ∑ z : P.Junk, ∑ c : Fin 2, ∑ h : Fin 2, ∑ h' : Fin 2,
      ∑ env : TC.Env P.L (Lab1 k κ ⊕ Lab1 k κ),
        corr1W P S pA ηA pB ηB r true θ (((1, S.lvl .zero h p.1), z), (c, p.2, h'), env) *
          star (corr1W P S pA ηA pB ηB r false θ
            (((0, S.lvl .zero h q.1), z), (c, q.2, h'), env))

namespace LCScoreAux

theorem corr1W_eq_zero_of_c_ne {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool) (θ : Theta1 k κ)
    (o : (Fin 2 × Fin D) × P.Junk) {c : Fin 2} (hc : c ≠ 0) (j : TC.Dat k) (h' : Fin 2)
    (env : TC.Env P.L (Lab1 k κ ⊕ Lab1 k κ)) :
    corr1W P S pA ηA pB ηB r π θ (o, (c, j, h'), env) = 0 := by
  rw [corr1W, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun ω' _ => ?_
  rw [Matrix.conjTranspose_apply, outRefOp_apply]
  split_ifs with hcond
  · rw [LCScoreAux.corr1_apply]
    split_ifs with hcnd
    · have hc' : ω'.2.1.1 ≠ 0 := by rwa [hcnd.2.1]
      rw [final_basisInput_of_ne P _ _ S π hc' ω'.1 ω'.2.1.2 ω'.2.2, mul_zero]
    · have hc' : ω'.2.1.1 ≠ 0 := by rwa [hcnd.2.1]
      rw [final_basisInput_of_ne P _ _ S π hc' ω'.1 ω'.2.1.2 ω'.2.2, mul_zero]
    · simp
  · simp

theorem continuous_final_of_continuous {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out)
    {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    {Θ : Type*} [TopologicalSpace Θ]
    {VA : Θ → Matrix (Fin D × LA) (Fin D) ℂ} {VB : Θ → Matrix (Fin D × LB) (Fin D) ℂ}
    (hVA : Continuous VA) (hVB : Continuous VB) (ψ : In × R → ℂ) :
    Continuous fun θ => final P (VA θ) (VB θ) ψ := by
  have hslot : ∀ (j : Fin P.L) (l : LA ⊕ LB) (x y : Fin D),
      Continuous fun θ => P.slotKraus (TC.krausOf (VA θ)) (TC.krausOf (VB θ)) j l x y := by
    intro j l x y
    unfold TC.Protocol.slotKraus TC.Protocol.boxKraus
    cases P.pattern j <;> cases l with
    | inl a =>
      first
      | exact continuous_const
      | simpa [TC.krausOf_apply] using
          (continuous_apply y).comp ((continuous_apply (x, a)).comp hVA)
    | inr b =>
      first
      | exact continuous_const
      | simpa [TC.krausOf_apply] using
          (continuous_apply y).comp ((continuous_apply (x, b)).comp hVB)
  have hhist : ∀ t : ℕ, Continuous fun θ => history P (VA θ) (VB θ) ψ t := by
    intro t
    induction t with
    | zero => simpa only [history_zero] using continuous_const
    | succ t ih =>
      by_cases ht : t < P.L
      · refine continuous_pi fun ⟨⟨x, m⟩, r, env⟩ => ?_
        simp only [history_succ P _ _ ψ ht, midOp_mulVec_apply]
        refine continuous_finsetSum _ fun ⟨y₁, y₂⟩ _ => continuous_const.mul ?_
        simp only [slotOp_mulVec_apply]
        cases env ⟨t, ht⟩ with
        | none => exact continuous_const
        | some l =>
          refine continuous_finsetSum _ fun z _ => ?_
          exact (hslot ⟨t, ht⟩ l y₁ z).mul
            ((continuous_apply ((z, y₂), r, Function.update env ⟨t, ht⟩ none)).comp ih)
      · have ht' : P.L ≤ t := not_lt.mp ht
        simpa only [history_succ_of_le P _ _ ψ ht'] using ih
  refine continuous_pi fun ⟨o, r, env⟩ => ?_
  simp only [final_def, postOp_mulVec_apply]
  refine continuous_finsetSum _ fun y _ => continuous_const.mul ?_
  exact (continuous_apply (y, r, env)).comp (hhist P.L)

def pureVecOfNorm {α : Type*} [Fintype α] [DecidableEq α] {ψ : α → ℂ}
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : PureVector α where
  amp := ψ
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace]
    have h : ψ ⬝ᵥ (fun i => star (ψ i)) = star ψ ⬝ᵥ ψ := by
      simp only [dotProduct, Pi.star_apply, mul_comm]
    rw [h, LCPurifiedAux.star_dotProduct_self, hψ, Complex.ofReal_one]

end LCScoreAux

/-- On the basis-control inputs, only the `c = 0` term contributes to `circuitCross`. -/
theorem circuitCross_apply_c0 (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : Theta1 k κ)
    (a i g j : TC.Dat k) :
    circuitCross P S pA ηA pB ηB r θ (a, i) (g, j) =
      ∑ z : P.Junk, ∑ h : Fin 2, ∑ h' : Fin 2, ∑ env : TC.Env P.L (Lab1 k κ ⊕ Lab1 k κ),
        corr1W P S pA ηA pB ηB r true θ (((1, S.lvl .zero h a), z), (0, i, h'), env) *
          star (corr1W P S pA ηA pB ηB r false θ
            (((0, S.lvl .zero h g), z), (0, j, h'), env)) := by
  unfold circuitCross
  simp only [Matrix.of_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fin.sum_univ_two]
  have h1 : ∑ h : Fin 2, ∑ h' : Fin 2, ∑ env : TC.Env P.L (Lab1 k κ ⊕ Lab1 k κ),
      corr1W P S pA ηA pB ηB r true θ (((1, S.lvl .zero h a), z), (1, i, h'), env) *
        star (corr1W P S pA ηA pB ηB r false θ
          (((0, S.lvl .zero h g), z), (1, j, h'), env)) = 0 :=
    Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun h' _ =>
      Finset.sum_eq_zero fun env _ => by
        rw [LCScoreAux.corr1W_eq_zero_of_c_ne P S pA ηA pB ηB r true θ _ (by decide), zero_mul]
  rw [h1, add_zero]

/-- **The circuit score** `Tr (scoreOp θ * f)` (LC C27 `circuitScore`, LApp `[L2]`). -/
def circuitScore (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : Theta1 k κ) : ℂ :=
  (scoreOp θ * circuitCross P S pA ηA pB ηB r θ).trace

/-- Explicit index sum form of the circuit score (eq. `(score)`, LApp `LAppScoreLow.score`):
`∑_{a,i,g,j} star (X_{aj}) Y_{gi} f_{(a,i),(g,j)}`. -/
theorem circuitScore_eq_sum (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : Theta1 k κ) :
    circuitScore P S pA ηA pB ηB r θ =
      ∑ a, ∑ i, ∑ g, ∑ j,
        star (θ.X a j) * θ.Y g i * circuitCross P S pA ηA pB ηB r θ (a, i) (g, j) := by
  simp only [circuitScore, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    scoreOp_apply]
  calc ∑ g, ∑ j, ∑ a, ∑ i, θ.Y g i * star (θ.X a j) *
          circuitCross P S pA ηA pB ηB r θ (a, i) (g, j)
      = ∑ g, ∑ a, ∑ j, ∑ i, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ g, ∑ j, ∑ i, _ := Finset.sum_comm
    _ = ∑ a, ∑ g, ∑ i, ∑ j, _ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ g, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ g, ∑ j, star (θ.X a j) * θ.Y g i *
          circuitCross P S pA ηA pB ηB r θ (a, i) (g, j) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The circuit score as an inner product of the corrected purified outputs `w_first`, `w_second`. -/
theorem circuitScore_eq_corr1W_inner (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : Theta1 k κ) :
    circuitScore P S pA ηA pB ηB r θ =
      star (corr1W P S pA ηA pB ηB r false θ) ⬝ᵥ
        (outRefOp P (Lab1 k κ) (Lab1 k κ) (ctrlCrossOp (liftDataRef S (scoreOp θ))) *ᵥ
          corr1W P S pA ηA pB ηB r true θ) := by
  let e : OmegaOut P (Ref k) (Lab1 k κ) (Lab1 k κ) ≃
      ((Fin 2 × Fin D) × Ref k) × (P.Junk × TC.Env P.L (Lab1 k κ ⊕ Lab1 k κ)) :=
    { toFun := fun ⟨⟨o, z⟩, ref, env⟩ => ((o, ref), (z, env))
      invFun := fun ⟨⟨o, ref⟩, ⟨z, env⟩⟩ => ((o, z), ref, env)
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hrew : star (corr1W P S pA ηA pB ηB r false θ) ⬝ᵥ
        (outRefOp P (Lab1 k κ) (Lab1 k κ) (ctrlCrossOp (liftDataRef S (scoreOp θ))) *ᵥ
          corr1W P S pA ηA pB ηB r true θ) =
      ∑ z : P.Junk, ∑ env : TC.Env P.L (Lab1 k κ ⊕ Lab1 k κ),
        star (fun p => corr1W P S pA ηA pB ηB r false θ ((p.1, z), p.2, env)) ⬝ᵥ
          (ctrlCrossOp (liftDataRef S (scoreOp θ)) *ᵥ
            fun p => corr1W P S pA ηA pB ηB r true θ ((p.1, z), p.2, env)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun env _ =>
      Finset.sum_congr rfl fun p _ => ?_
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single (z, env)]
    · refine Finset.sum_congr rfl fun q _ => ?_
      simp [e, outRefOp_apply]
    · intro ⟨z', env'⟩ _ hz'
      exact Finset.sum_eq_zero fun q _ => by
        simp only [e, Equiv.coe_fn_symm_mk, outRefOp_apply]
        have : ¬(z = z' ∧ env = env') := fun ⟨h1, h2⟩ => hz' (Prod.ext h1.symm h2.symm)
        rw [if_neg this, zero_mul, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hrew]
  simp_rw [LCScoreAux.dotProduct_ctrlCrossOp_liftDataRef]
  simp only [circuitScore, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    circuitCross, Matrix.of_apply, Finset.mul_sum]
  have hreord : ∀ {α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ β₅ : Type}
      [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype α₄]
      [Fintype β₁] [Fintype β₂] [Fintype β₃] [Fintype β₄] [Fintype β₅]
      (F : α₁ → α₂ → α₃ → α₄ → β₁ → β₂ → β₃ → β₄ → β₅ → ℂ),
      ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ b₅, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ b₅ =
      ∑ b₁, ∑ b₅, ∑ b₂, ∑ b₃, ∑ b₄, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ b₅ := by
    intro α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ β₅ _ _ _ _ _ _ _ _ _ F
    have hmove : ∀ {γ : Type} [Fintype γ]
        (G : γ → β₁ → β₅ → β₂ → β₃ → β₄ → ℂ),
        ∑ x, ∑ b₁, ∑ b₅, ∑ b₂, ∑ b₃, ∑ b₄, G x b₁ b₅ b₂ b₃ b₄ =
        ∑ b₁, ∑ b₅, ∑ b₂, ∑ b₃, ∑ b₄, ∑ x, G x b₁ b₅ b₂ b₃ b₄ := by
      intro γ _ G
      calc ∑ x, ∑ b₁, ∑ b₅, ∑ b₂, ∑ b₃, ∑ b₄, G x b₁ b₅ b₂ b₃ b₄
          = ∑ b₁, ∑ x, ∑ b₅, ∑ b₂, ∑ b₃, ∑ b₄, G x b₁ b₅ b₂ b₃ b₄ := Finset.sum_comm
        _ = ∑ b₁, ∑ b₅, ∑ x, ∑ b₂, ∑ b₃, ∑ b₄, G x b₁ b₅ b₂ b₃ b₄ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b₁, ∑ b₅, ∑ b₂, ∑ x, ∑ b₃, ∑ b₄, G x b₁ b₅ b₂ b₃ b₄ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b₁, ∑ b₅, ∑ b₂, ∑ b₃, ∑ x, ∑ b₄, G x b₁ b₅ b₂ b₃ b₄ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b₁, ∑ b₅, ∑ b₂, ∑ b₃, ∑ b₄, ∑ x, G x b₁ b₅ b₂ b₃ b₄ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hrot : ∀ (H : β₂ → β₃ → β₄ → β₅ → ℂ),
        ∑ b₂, ∑ b₃, ∑ b₄, ∑ b₅, H b₂ b₃ b₄ b₅ = ∑ b₅, ∑ b₂, ∑ b₃, ∑ b₄, H b₂ b₃ b₄ b₅ := by
      intro H
      calc ∑ b₂, ∑ b₃, ∑ b₄, ∑ b₅, H b₂ b₃ b₄ b₅
          = ∑ b₂, ∑ b₃, ∑ b₅, ∑ b₄, H b₂ b₃ b₄ b₅ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b₂, ∑ b₅, ∑ b₃, ∑ b₄, H b₂ b₃ b₄ b₅ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b₅, ∑ b₂, ∑ b₃, ∑ b₄, H b₂ b₃ b₄ b₅ := Finset.sum_comm
    calc ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ b₅, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ b₅
        = ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b₁, ∑ b₅, ∑ b₂, ∑ b₃, ∑ b₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ b₅ :=
          Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
            Finset.sum_congr rfl fun a₃ _ => Finset.sum_congr rfl fun a₄ _ =>
              Finset.sum_congr rfl fun b₁ _ => hrot fun b₂ b₃ b₄ b₅ => F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ b₅
      _ = ∑ a₁, ∑ a₂, ∑ a₃, ∑ b₁, ∑ b₅, ∑ b₂, ∑ b₃, ∑ b₄, ∑ a₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ b₅ :=
          Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
            Finset.sum_congr rfl fun a₃ _ =>
              hmove (γ := α₄) fun a₄ b₁ b₅ b₂ b₃ b₄ => F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ b₅
      _ = ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₅, ∑ b₂, ∑ b₃, ∑ b₄, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ b₅ :=
          Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
            hmove (γ := α₃) fun a₃ b₁ b₅ b₂ b₃ b₄ => ∑ a₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ b₅
      _ = ∑ a₁, ∑ b₁, ∑ b₅, ∑ b₂, ∑ b₃, ∑ b₄, ∑ a₂, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ b₅ :=
          Finset.sum_congr rfl fun a₁ _ =>
            hmove (γ := α₂) fun a₂ b₁ b₅ b₂ b₃ b₄ => ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ b₅
      _ = ∑ b₁, ∑ b₅, ∑ b₂, ∑ b₃, ∑ b₄, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ b₅ :=
          hmove (γ := α₁) fun a₁ b₁ b₅ b₂ b₃ b₄ => ∑ a₂, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ b₅
  have hmul_comm : ∀ g j a i z c h h' env,
      scoreOp θ (g, j) (a, i) *
        (corr1W P S pA ηA pB ηB r true θ (((1, S.lvl .zero h a), z), (c, i, h'), env) *
          star (corr1W P S pA ηA pB ηB r false θ
            (((0, S.lvl .zero h g), z), (c, j, h'), env))) =
      star (corr1W P S pA ηA pB ηB r false θ (((0, S.lvl .zero h g), z), (c, j, h'), env)) *
        (scoreOp θ (g, j) (a, i) *
          corr1W P S pA ηA pB ηB r true θ (((1, S.lvl .zero h a), z), (c, i, h'), env)) :=
    fun _ _ _ _ _ _ _ _ _ => by ring
  simp_rw [hmul_comm]
  exact hreord (α₁ := TC.Dat k) (α₂ := TC.Dat k) (α₃ := TC.Dat k) (α₄ := TC.Dat k)
    (β₁ := P.Junk) (β₂ := Fin 2) (β₃ := Fin 2) (β₄ := Fin 2)
    (β₅ := TC.Env P.L (Lab1 k κ ⊕ Lab1 k κ))
    fun g j a i z c h h' env =>
      star (corr1W P S pA ηA pB ηB r false θ (((0, S.lvl .zero h g), z), (c, j, h'), env)) *
        (scoreOp θ (g, j) (a, i) *
          corr1W P S pA ηA pB ηB r true θ (((1, S.lvl .zero h a), z), (c, i, h'), env))

/-- The circuit score as the two-sided control test inner product on the uncorrected purified
outputs `v_first`, `v_second` (C27 step 2). -/
theorem circuitScore_eq_inner (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : Theta1 k κ) :
    circuitScore P S pA ηA pB ηB r θ =
      star (final P (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso (basisInput S false)) ⬝ᵥ
        (outRefOp P (Lab1 k κ) (Lab1 k κ) (ctrlCrossOp (scoreTestY S θ)) *ᵥ
          final P (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso (basisInput S true)) := by
  rw [circuitScore_eq_corr1W_inner, ctrlCrossOp_scoreTestY, ← outRefOp_mul, ← outRefOp_mul,
    ← outRefOp_conjTranspose]
  simp only [corr1W, Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.star_mulVec,
    Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]

theorem continuous_corr1W (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool) :
    Continuous fun θ : Theta1 k κ => corr1W P S pA ηA pB ηB r π θ := by
  have hfin : Continuous fun θ : Theta1 k κ =>
      final P (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso (basisInput S π) :=
    LCScoreAux.continuous_final_of_continuous P
      (continuous_boxA1_iso S pA ηA) (continuous_boxB1_iso S pB ηB r) (basisInput S π)
  refine continuous_pi fun ω => ?_
  simp only [corr1W, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, outRefOp_apply]
  refine continuous_finsetSum _ fun ω' _ => ?_
  split_ifs
  · exact (((continuous_corr1 S π).matrix_elem (ω'.1.1, ω'.2.1) (ω.1.1, ω.2.1)).star).mul
      ((continuous_apply ω').comp hfin)
  · simpa only [star_zero, zero_mul] using continuous_const

theorem continuous_circuitCross (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) :
    Continuous fun θ : Theta1 k κ => circuitCross P S pA ηA pB ηB r θ := by
  refine continuous_matrix fun p q => ?_
  simp only [circuitCross, Matrix.of_apply]
  refine continuous_finsetSum _ fun z _ => continuous_finsetSum _ fun c _ =>
    continuous_finsetSum _ fun h _ => continuous_finsetSum _ fun h' _ =>
      continuous_finsetSum _ fun env _ => ?_
  exact ((continuous_apply _).comp (continuous_corr1W P S pA ηA pB ηB r true)).mul
    (((continuous_apply _).comp (continuous_corr1W P S pA ηA pB ηB r false)).star)

theorem continuous_circuitScore (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) :
    Continuous fun θ : Theta1 k κ => circuitScore P S pA ηA pB ηB r θ := by
  unfold circuitScore
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
    (continuous_scoreOp.matrix_elem p q).mul
      ((continuous_circuitCross P S pA ηA pB ηB r).matrix_elem q p)

theorem integrable_circuitScore (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) :
    Integrable (fun θ : Theta1 k κ => circuitScore P S pA ηA pB ηB r θ) (mu1 k κ) :=
  integrable_compact_of_continuous (mu1 k κ) (continuous_circuitScore P S pA ηA pB ηB r)

theorem integrable_circuitScore_re (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) :
    Integrable (fun θ : Theta1 k κ => (circuitScore P S pA ηA pB ηB r θ).re) (mu1 k κ) :=
  integrable_compact_of_continuous (mu1 k κ)
    (Complex.continuous_re.comp (continuous_circuitScore P S pA ηA pB ηB r))

/-- `Re (𝔼 circuitScore) = 𝔼 (Re circuitScore)` (connects LApp's `re (𝔼 ...)` and LC's
`𝔼 (re ...)`). -/
theorem re_integral_circuitScore (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) :
    (∫ θ, circuitScore P S pA ηA pB ηB r θ ∂mu1 k κ).re =
      ∫ θ, (circuitScore P S pA ηA pB ηB r θ).re ∂mu1 k κ :=
  (Complex.reCLM.integral_comp_comm (integrable_circuitScore P S pA ηA pB ηB r)).symm

variable {P}

/-- Path-0 mass bound (pointwise in `θ`, family-member error hypothesis; LApp `[L10]`, `[L11]`):
`‖Π^C_π Π_0 w_π‖² ≤ ε + π_last(π)`. -/
theorem circuit1_path0_mass_le_of_error [NeZero D] {ε : ℝ} (S : TC.Sectors k D)
    {pA ηA pB ηB r : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (π : Bool) (θ : Theta1 k κ)
    (hε : P.error (TC.krausOf (boxA1 S pA ηA θ).iso) (TC.krausOf (boxB1 S pB ηB r θ).iso)
      (TC.krausOf_complete (boxA1_iso S hpA hηA θ))
      (TC.krausOf_complete (boxB1_iso S hpB hηB hr θ)) ≤ ε) :
    ∑ ω, ‖(outRefOp P (Lab1 k κ) (Lab1 k κ) (ctrlPath0Proj S (orderCtrl π)) *ᵥ
        corr1W P S pA ηA pB ηB r π θ) ω‖ ^ 2 ≤
      ε + if π then r * pA else r * pB := by
  set Q := ctrlPath0Proj S (orderCtrl π)
  set Q' := outRefOp P (Lab1 k κ) (Lab1 k κ) Q
  set w := corr1W P S pA ηA pB ηB r π θ
  set v := final P (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso (basisInput S π)
  have hu : corr1 S π θ * (corr1 S π θ)ᴴ = 1 := by
    have h0 := Matrix.mem_unitaryGroup_iff.mp (corr1_mem_unitaryGroup S π θ)
    rwa [Matrix.star_eq_conjTranspose] at h0
  have hQeq : corr1 S π θ * Q * (corr1 S π θ)ᴴ = Q := by
    rw [corr1_mul_ctrlPath0Proj, Matrix.mul_assoc, hu, Matrix.mul_one]
  have hQ'h : Q'ᴴ = Q' := by
    rw [outRefOp_conjTranspose, (ctrlPath0Proj_isHermitian S (orderCtrl π)).eq]
  have hQ'i : Q' * Q' = Q' := by
    rw [outRefOp_mul, ctrlPath0Proj_mul_self]
  have hnorm : ∑ ω, ‖(Q' *ᵥ w) ω‖ ^ 2 = (star v ⬝ᵥ (Q' *ᵥ v)).re := by
    have h1 : star (Q' *ᵥ w) ⬝ᵥ (Q' *ᵥ w) = star v ⬝ᵥ (Q' *ᵥ v) := by
      have hvw : star w ⬝ᵥ (Q' *ᵥ w) = star v ⬝ᵥ (Q' *ᵥ v) := by
        have hmat : outRefOp P (Lab1 k κ) (Lab1 k κ) (corr1 S π θ) * Q' *
            (outRefOp P (Lab1 k κ) (Lab1 k κ) (corr1 S π θ))ᴴ = Q' := by
          rw [outRefOp_conjTranspose, outRefOp_mul, outRefOp_mul, hQeq]
        calc star w ⬝ᵥ (Q' *ᵥ w)
            = star v ⬝ᵥ ((outRefOp P (Lab1 k κ) (Lab1 k κ) (corr1 S π θ) * Q' *
                (outRefOp P (Lab1 k κ) (Lab1 k κ) (corr1 S π θ))ᴴ) *ᵥ v) := by
              simp only [w, v, corr1W, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
                Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc,
                Matrix.mulVec_mulVec]
          _ = star v ⬝ᵥ (Q' *ᵥ v) := by rw [hmat]
      rw [← hvw]
      calc star (Q' *ᵥ w) ⬝ᵥ (Q' *ᵥ w)
          = (star w ᵥ* Q'ᴴ) ⬝ᵥ (Q' *ᵥ w) := by rw [Matrix.star_mulVec]
        _ = star w ⬝ᵥ (Q'ᴴ *ᵥ (Q' *ᵥ w)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star w ⬝ᵥ ((Q'ᴴ * Q') *ᵥ w) := by rw [Matrix.mulVec_mulVec]
        _ = star w ⬝ᵥ (Q' *ᵥ w) := by rw [hQ'h, hQ'i]
    rw [← h1, LCPurifiedAux.star_dotProduct_self, Complex.ofReal_re]
  set Φ := P.channel (TC.krausOf (boxA1 S pA ηA θ).iso) (TC.krausOf (boxB1 S pB ηB r θ).iso)
    (TC.krausOf_complete (boxA1_iso S hpA hηA θ))
    (TC.krausOf_complete (boxB1_iso S hpB hηB hr θ))
  set Ψ := fullSwitchChannel (TC.krausOf (boxA1 S pA ηA θ).iso)
    (TC.krausOf (boxB1 S pB ηB r θ).iso)
    (TC.krausOf_complete (boxA1_iso S hpA hηA θ))
    (TC.krausOf_complete (boxB1_iso S hpB hηB hr θ))
  have hbound := TC.proj_mass_le (refEmb S) Φ Ψ
    (LCScoreAux.pureVecOfNorm (basisInput_norm S π)).state hε Q
    (ctrlPath0Proj_isHermitian S (orderCtrl π)) (ctrlPath0Proj_mul_self S (orderCtrl π))
  have hcirc : (Q * ((Φ.prod (Channel.idChannel (Ref k))).applyState
      (LCScoreAux.pureVecOfNorm (basisInput_norm S π)).state).matrix).trace.re =
      (star v ⬝ᵥ (Q' *ᵥ v)).re := by
    have he := congrArg Complex.re
      (expect_final P (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso
        (boxA1_iso S hpA hηA θ) (boxB1_iso S hpB hηB hr θ) Q (basisInput S π))
    exact he.symm
  have hid : (Q * ((Ψ.prod (Channel.idChannel (Ref k))).applyState
      (LCScoreAux.pureVecOfNorm (basisInput_norm S π)).state).matrix).trace.re =
      if π then r * pA else r * pB := by
    have he := congrArg Complex.re
      (ideal1_path0_mass S hpA hηA hpB hηB hr π θ)
    simpa only [Complex.ofReal_re] using he
  rw [hnorm, ← hcirc]
  exact hbound.trans_eq (by rw [hid])

/-- Path-0 mass bound from `ErrLE P ε`: `‖Π^C_π Π_0 w_π‖² ≤ ε + (if π then r p_A else r p_B)`. -/
theorem circuit1_path0_mass_le [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) (S : TC.Sectors k D)
    {pA ηA pB ηB r : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (π : Bool) (θ : Theta1 k κ) :
    ∑ ω, ‖(outRefOp P (Lab1 k κ) (Lab1 k κ) (ctrlPath0Proj S (orderCtrl π)) *ᵥ
        corr1W P S pA ηA pB ηB r π θ) ω‖ ^ 2 ≤
      ε + if π then r * pA else r * pB :=
  circuit1_path0_mass_le_of_error S hpA hηA hpB hηB hr π θ (hP _ _ _ _)

section ScoreCloseAux

open scoped Matrix.Norms.L2Operator

private theorem circuitScore_close_of_error_aux [NeZero D] {ε : ℝ} (S : TC.Sectors k D)
    {pA ηA pB ηB r : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : Theta1 k κ)
    (hε : P.error (TC.krausOf (boxA1 S pA ηA θ).iso) (TC.krausOf (boxB1 S pB ηB r θ).iso)
      (TC.krausOf_complete (boxA1_iso S hpA hηA θ))
      (TC.krausOf_complete (boxB1_iso S hpB hηB hr θ)) ≤ ε) :
    |(circuitScore P S pA ηA pB ηB r θ).re -
        r * Real.sqrt (pA * pB) * ηA * ηB * TC.blockScore θ.1| ≤ 2 * ε := by
  have hε0 : 0 ≤ ε := (TC.diamond_nonneg _ _).trans hε
  set O := twoSidedOp (scoreTestY S θ)
  have hO : ‖O‖ ≤ 1 := by
    rw [norm_twoSidedOp]
    exact norm_scoreTestY_le S θ
  set Φ := P.channel (TC.krausOf (boxA1 S pA ηA θ).iso) (TC.krausOf (boxB1 S pB ηB r θ).iso)
    (TC.krausOf_complete (boxA1_iso S hpA hηA θ))
    (TC.krausOf_complete (boxB1_iso S hpB hηB hr θ))
  set Ψ := fullSwitchChannel (TC.krausOf (boxA1 S pA ηA θ).iso)
    (TC.krausOf (boxB1 S pB ηB r θ).iso)
    (TC.krausOf_complete (boxA1_iso S hpA hηA θ))
    (TC.krausOf_complete (boxB1_iso S hpB hηB hr θ))
  have hcl := TC.expect_close (refEmb S) Φ Ψ
    (LCScoreAux.pureVecOfNorm (bellInput_norm S)).state hε O
  have hcirc : (O * ((Φ.prod (Channel.idChannel (Ref k))).applyState
      (LCScoreAux.pureVecOfNorm (bellInput_norm S)).state).matrix).trace.re =
      (circuitScore P S pA ηA pB ηB r θ).re := by
    have he := congrArg Complex.re
      (expect_final P (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso
        (boxA1_iso S hpA hηA θ) (boxB1_iso S hpB hηB hr θ) O (bellInput S))
    have ht := congrArg Complex.re
      (twoSided P (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso S (scoreTestY S θ))
    rw [Complex.ofReal_re] at ht
    calc (O * ((Φ.prod (Channel.idChannel (Ref k))).applyState
            (LCScoreAux.pureVecOfNorm (bellInput_norm S)).state).matrix).trace.re
        = (star (final P (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso (bellInput S)) ⬝ᵥ
            outRefOp P (Lab1 k κ) (Lab1 k κ) O *ᵥ
              final P (boxA1 S pA ηA θ).iso (boxB1 S pB ηB r θ).iso (bellInput S)).re := he.symm
      _ = (circuitScore P S pA ηA pB ηB r θ).re := by rw [ht, ← circuitScore_eq_inner]
  have hid : (O * ((Ψ.prod (Channel.idChannel (Ref k))).applyState
      (LCScoreAux.pureVecOfNorm (bellInput_norm S)).state).matrix).trace.re =
      r * Real.sqrt (pA * pB) * ηA * ηB * TC.blockScore θ.1 := by
    have he := congrArg Complex.re
      (idealScore_eq_twoSided S hpA hηA hpB hηB hr θ)
    have hsc := congrArg Complex.re
      (idealScore_eq S hpA.1 hηA.1 hpB.1 hηB.1 hr.1 θ)
    rw [Complex.ofReal_re] at he hsc
    change (O * idealOut (boxA1_iso S hpA hηA θ) (boxB1_iso S hpB hηB hr θ) (bellInput S)).trace.re = _
    rw [he, hsc]
  have habs : |(O * ((Φ.prod (Channel.idChannel (Ref k))).applyState
        (LCScoreAux.pureVecOfNorm (bellInput_norm S)).state).matrix).trace.re -
      (O * ((Ψ.prod (Channel.idChannel (Ref k))).applyState
        (LCScoreAux.pureVecOfNorm (bellInput_norm S)).state).matrix).trace.re| ≤
      2 * ‖O‖ * ε := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hcl
  rw [hcirc, hid] at habs
  exact habs.trans (by nlinarith)

end ScoreCloseAux

/-- **C27, pointwise bound** (family-member error hypothesis, R21; LApp `[L2](5)`): for each `θ`,
the circuit score is within `2ε` of the ideal score `r √(p_A p_B) η_A η_B · blockScore θ.1`. -/
theorem circuitScore_close_of_error [NeZero D] {ε : ℝ} (S : TC.Sectors k D)
    {pA ηA pB ηB r : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : Theta1 k κ)
    (hε : P.error (TC.krausOf (boxA1 S pA ηA θ).iso) (TC.krausOf (boxB1 S pB ηB r θ).iso)
      (TC.krausOf_complete (boxA1_iso S hpA hηA θ))
      (TC.krausOf_complete (boxB1_iso S hpB hηB hr θ)) ≤ ε) :
    |(circuitScore P S pA ηA pB ηB r θ).re -
        r * Real.sqrt (pA * pB) * ηA * ηB * TC.blockScore θ.1| ≤ 2 * ε :=
  circuitScore_close_of_error_aux S hpA hηA hpB hηB hr θ hε

/-- **C27, pointwise bound** from `ErrLE P ε`. -/
theorem circuitScore_close [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) (S : TC.Sectors k D)
    {pA ηA pB ηB r : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : Theta1 k κ) :
    |(circuitScore P S pA ηA pB ηB r θ).re -
        r * Real.sqrt (pA * pB) * ηA * ηB * TC.blockScore θ.1| ≤ 2 * ε :=
  circuitScore_close_of_error S hpA hηA hpB hηB hr θ (hP _ _ _ _)

end Circuit

/-! ### Expectations: ideal means and circuit score lower bounds (C26, C27, `[L2]`, `[X1]`) -/

section Expectations

variable {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **C26 / `[L2](4)`, general form** (arbitrary hidden-row type `κ`, two lists and activation
`r`): the expected ideal score is `r √(p_A p_B) η_A η_B (n / (n + r_h))³`. -/
theorem ideal_score_mean_gen (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : 0 ≤ pA) (hηA : 0 ≤ ηA) (hpB : 0 ≤ pB) (hηB : 0 ≤ ηB) (hr : 0 ≤ r) :
    ∫ θ, (idealScore (κ := κ) S pA ηA pB ηB r θ).re ∂mu1 k κ =
      r * Real.sqrt (pA * pB) * ηA * ηB *
        ((2 ^ k : ℝ) / ((2 ^ k : ℝ) + Fintype.card κ)) ^ 3 := by
  simp_rw [idealScore_eq S hpA hηA hpB hηB hr, Complex.ofReal_re]
  rw [MeasureTheory.integral_const_mul,
    TC.integral_blockScore_comp (μ := mu1 k κ) MeasureTheory.measurePreserving_fst]
  simp only [TC.card_dat, Nat.cast_pow, Nat.cast_ofNat]

/-- **C26 / `[L2](4)`, two-list form** (`r_h = n`, `κ = Dat k`): the expected ideal score is
`r √(p_A p_B) η_A η_B / 8`. -/
theorem ideal_score_mean_twoList (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : 0 ≤ pA) (hηA : 0 ≤ ηA) (hpB : 0 ≤ pB) (hηB : 0 ≤ ηB) (hr : 0 ≤ r) :
    ∫ θ, (idealScore (κ := TC.Dat k) S pA ηA pB ηB r θ).re ∂mu1 k (TC.Dat k) =
      r * Real.sqrt (pA * pB) * ηA * ηB / 8 := by
  rw [ideal_score_mean_gen S hpA hηA hpB hηB hr]
  have h1 := TC.blockRatio_cube_of_card_eq (ι := TC.Dat k) (κ := TC.Dat k) rfl
  simp only [TC.card_dat, Nat.cast_pow, Nat.cast_ofNat] at h1 ⊢
  rw [h1]
  ring

/-- **LApp `idealScore_eq`** (`[L2](1)-(4)` for `TC.LowParams`): the expected ideal score is
`LP.score / 8 = √(π_β π_c) η_β η_c / 8`. -/
theorem ideal_score_mean_low (S : TC.Sectors k D) {cs : TC.LowConsts} (LP : TC.LowParams cs k) :
    ∫ θ, (idealScore (κ := TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c)
        LP.r θ).re ∂mu1 k (TC.Dat k) =
      LP.score / 8 := by
  rw [ideal_score_mean_twoList S (LP.p_pos LP.β_pos).le (LP.η_pos LP.β_pos).le
    (LP.p_pos LP.c_pos).le (LP.η_pos LP.c_pos).le LP.r_pos.le]
  have hsc : LP.r * Real.sqrt (LP.p LP.β * LP.p LP.c) * LP.η LP.β * LP.η LP.c = LP.score := by
    unfold TC.LowParams.score TC.LowParams.pi
    have heq : LP.r * LP.p LP.β * (LP.r * LP.p LP.c) =
        (LP.r * LP.r) * (LP.p LP.β * LP.p LP.c) := by ring
    rw [heq, Real.sqrt_mul (mul_self_nonneg LP.r), Real.sqrt_mul_self LP.r_pos.le]
  rw [hsc]

/-- **C26, equal budgets** (lower-bound outline §5.4 `ideal_score_mean`): the expected ideal score is
`p η² / 8`. -/
theorem ideal_score_mean (S : TC.Sectors k D) {p η : ℝ} (hp : 0 ≤ p) (hη : 0 ≤ η) :
    ∫ θ, (idealScore (κ := TC.Dat k) S p η p η 1 θ).re ∂mu1 k (TC.Dat k) = p * η ^ 2 / 8 := by
  rw [ideal_score_mean_twoList S hp hη hp hη zero_le_one, Real.sqrt_mul_self hp]
  ring

variable [NeZero D] {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε : ℝ}

/-- **C27 / `[L2]`, general form** (arbitrary `κ`, two lists, activation `r`, family-member error
hypothesis, R21):
`r √(p_A p_B) η_A η_B (n / (n + r_h))³ - 2ε ≤ 𝔼 Re (circuitScore)`. -/
theorem circuit_score_of_error (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hε : ∀ θ : Theta1 k κ,
      P.error (TC.krausOf (boxA1 S pA ηA θ).iso) (TC.krausOf (boxB1 S pB ηB r θ).iso)
        (TC.krausOf_complete (boxA1_iso S hpA hηA θ))
        (TC.krausOf_complete (boxB1_iso S hpB hηB hr θ)) ≤ ε) :
    r * Real.sqrt (pA * pB) * ηA * ηB *
        ((2 ^ k : ℝ) / ((2 ^ k : ℝ) + Fintype.card κ)) ^ 3 - 2 * ε ≤
      ∫ θ, (circuitScore P S pA ηA pB ηB r θ).re ∂mu1 k κ := by
  set c := r * Real.sqrt (pA * pB) * ηA * ηB
  have hpt : ∀ θ : Theta1 k κ,
      c * TC.blockScore θ.1 - 2 * ε ≤ (circuitScore P S pA ηA pB ηB r θ).re := fun θ => by
    have h := circuitScore_close_of_error S hpA hηA hpB hηB hr θ (hε θ)
    linarith [(abs_sub_le_iff.mp h).2]
  have hintL : Integrable (fun θ : Theta1 k κ => c * TC.blockScore θ.1 - 2 * ε) (mu1 k κ) :=
    ((TC.integrable_blockScore_comp (μ := mu1 k κ) MeasureTheory.measurePreserving_fst).const_mul c).sub
      (integrable_const (2 * ε))
  have hmono := MeasureTheory.integral_mono hintL (integrable_circuitScore_re P S pA ηA pB ηB r) hpt
  rw [MeasureTheory.integral_sub
      ((TC.integrable_blockScore_comp (μ := mu1 k κ) MeasureTheory.measurePreserving_fst).const_mul c)
      (integrable_const (2 * ε)),
    MeasureTheory.integral_const_mul,
    TC.integral_blockScore_comp (μ := mu1 k κ) MeasureTheory.measurePreserving_fst,
    MeasureTheory.integral_const] at hmono
  simpa only [TC.card_dat, Nat.cast_pow, Nat.cast_ofNat, probReal_univ, one_smul] using hmono

/-- **C27 / `[L2]`, general form** from `ErrLE P ε`. -/
theorem circuit_score_gen (hP : P.ErrLE ε) (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    r * Real.sqrt (pA * pB) * ηA * ηB *
        ((2 ^ k : ℝ) / ((2 ^ k : ℝ) + Fintype.card κ)) ^ 3 - 2 * ε ≤
      ∫ θ, (circuitScore P S pA ηA pB ηB r θ).re ∂mu1 k κ :=
  circuit_score_of_error S hpA hηA hpB hηB hr fun _ => hP _ _ _ _

/-- **C27 / `[L2]`, two-list form** (`r_h = n`, `κ = Dat k`, `ErrLE P ε`):
`r √(p_A p_B) η_A η_B / 8 - 2ε ≤ 𝔼 Re (circuitScore)`. -/
theorem circuit_score_twoList (hP : P.ErrLE ε) (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    r * Real.sqrt (pA * pB) * ηA * ηB / 8 - 2 * ε ≤
      ∫ θ, (circuitScore (κ := TC.Dat k) P S pA ηA pB ηB r θ).re ∂mu1 k (TC.Dat k) := by
  have h := circuit_score_gen (κ := TC.Dat k) hP S hpA hηA hpB hηB hr
  have h1 := TC.blockRatio_cube_of_card_eq (ι := TC.Dat k) (κ := TC.Dat k) rfl
  simp only [TC.card_dat, Nat.cast_pow, Nat.cast_ofNat] at h1 h
  rw [h1] at h
  linarith

/-- **LApp `score_ge`** (`[L2]` for `TC.LowParams`, family-member error hypothesis, used by
`LAppOrderedMass`): `LP.score / 8 - 2ε ≤ 𝔼 Re (circuitScore)`. -/
theorem circuit_score_low_of_error (S : TC.Sectors k D) {cs : TC.LowConsts}
    (LP : TC.LowParams cs k)
    (hε : ∀ θ : Theta1 k (TC.Dat k),
      P.error (TC.krausOf (boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
        (TC.krausOf (boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso)
        (TC.krausOf_complete (boxA1_iso S
          ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
          ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩ θ))
        (TC.krausOf_complete (boxB1_iso S
          ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
          ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
          ⟨LP.r_pos.le, LP.r_le⟩ θ)) ≤ ε) :
    LP.score / 8 - 2 * ε ≤
      ∫ θ, (circuitScore (κ := TC.Dat k) P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c)
        LP.r θ).re ∂mu1 k (TC.Dat k) := by
  have h := circuit_score_of_error (κ := TC.Dat k) S
    ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
    ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
    ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
    ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
    ⟨LP.r_pos.le, LP.r_le⟩ hε
  have h1 := TC.blockRatio_cube_of_card_eq (ι := TC.Dat k) (κ := TC.Dat k) rfl
  simp only [TC.card_dat, Nat.cast_pow, Nat.cast_ofNat] at h1 h
  have hsc : LP.r * Real.sqrt (LP.p LP.β * LP.p LP.c) * LP.η LP.β * LP.η LP.c = LP.score := by
    unfold TC.LowParams.score TC.LowParams.pi
    have heq : LP.r * LP.p LP.β * (LP.r * LP.p LP.c) =
        (LP.r * LP.r) * (LP.p LP.β * LP.p LP.c) := by ring
    rw [heq, Real.sqrt_mul (mul_self_nonneg LP.r), Real.sqrt_mul_self LP.r_pos.le]
  rw [h1, hsc] at h
  linarith

/-- **LApp `score_ge`** for `TC.LowParams` from `ErrLE P ε`. -/
theorem circuit_score_low (hP : P.ErrLE ε) (S : TC.Sectors k D) {cs : TC.LowConsts}
    (LP : TC.LowParams cs k) :
    LP.score / 8 - 2 * ε ≤
      ∫ θ, (circuitScore (κ := TC.Dat k) P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c)
        LP.r θ).re ∂mu1 k (TC.Dat k) :=
  circuit_score_low_of_error S LP fun _ => hP _ _ _ _

/-- **C27, equal budgets** (lower-bound outline §5.4 `circuit_score`):
`p η² / 8 - 2ε ≤ 𝔼 Re (circuitScore)`. -/
theorem circuit_score (hP : P.ErrLE ε) (S : TC.Sectors k D) {p η : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    p * η ^ 2 / 8 - 2 * ε ≤
      ∫ θ, (circuitScore (κ := TC.Dat k) P S p η p η 1 θ).re ∂mu1 k (TC.Dat k) := by
  have h := circuit_score_twoList hP S hp hη hp hη ⟨zero_le_one, le_rfl⟩
  rw [Real.sqrt_mul_self hp.1] at h
  linarith

/-- **Fixed terminal pairs** (for `LAppFixedScore`, `[X1]`): integrating only over the hidden
triple `TC.haarTriple (Dat k) κ` with fixed terminal pairs `TA, TB` (family-member error
hypothesis). -/
theorem circuit_score_fixedPair_of_error (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (TA TB : Pair (TC.Dat k))
    (hε : ∀ t : TC.HiddenTriple (TC.Dat k) κ,
      P.error (TC.krausOf (boxA1 S pA ηA (t, (TA, TB))).iso)
        (TC.krausOf (boxB1 S pB ηB r (t, (TA, TB))).iso)
        (TC.krausOf_complete (boxA1_iso S hpA hηA (t, (TA, TB))))
        (TC.krausOf_complete (boxB1_iso S hpB hηB hr (t, (TA, TB)))) ≤ ε) :
    r * Real.sqrt (pA * pB) * ηA * ηB *
        ((2 ^ k : ℝ) / ((2 ^ k : ℝ) + Fintype.card κ)) ^ 3 - 2 * ε ≤
      ∫ t, (circuitScore P S pA ηA pB ηB r (t, (TA, TB))).re ∂TC.haarTriple (TC.Dat k) κ := by
  set c := r * Real.sqrt (pA * pB) * ηA * ηB
  have hpt : ∀ t : TC.HiddenTriple (TC.Dat k) κ,
      c * TC.blockScore t - 2 * ε ≤ (circuitScore P S pA ηA pB ηB r (t, (TA, TB))).re :=
    fun t => by
      have h := circuitScore_close_of_error S hpA hηA hpB hηB hr (t, (TA, TB)) (hε t)
      linarith [(abs_sub_le_iff.mp h).2]
  have hintL : Integrable (fun t : TC.HiddenTriple (TC.Dat k) κ => c * TC.blockScore t - 2 * ε)
      (TC.haarTriple (TC.Dat k) κ) :=
    (TC.integrable_blockScore.const_mul c).sub (integrable_const (2 * ε))
  have hcontR : Continuous fun t : TC.HiddenTriple (TC.Dat k) κ =>
      (circuitScore P S pA ηA pB ηB r (t, (TA, TB))).re :=
    (Complex.continuous_re.comp (continuous_circuitScore P S pA ηA pB ηB r)).comp
      (continuous_id.prodMk continuous_const)
  have hintR : Integrable (fun t : TC.HiddenTriple (TC.Dat k) κ =>
      (circuitScore P S pA ηA pB ηB r (t, (TA, TB))).re) (TC.haarTriple (TC.Dat k) κ) :=
    integrable_compact_of_continuous (TC.haarTriple (TC.Dat k) κ) hcontR
  have hmono := MeasureTheory.integral_mono hintL hintR hpt
  rw [MeasureTheory.integral_sub (TC.integrable_blockScore.const_mul c) (integrable_const (2 * ε)),
    MeasureTheory.integral_const_mul, TC.integral_blockScore, MeasureTheory.integral_const] at hmono
  simpa only [TC.card_dat, Nat.cast_pow, Nat.cast_ofNat, probReal_univ, one_smul] using hmono

/-- **Fixed terminal pairs** from `ErrLE P ε`. -/
theorem circuit_score_fixedPair (hP : P.ErrLE ε) (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (TA TB : Pair (TC.Dat k)) :
    r * Real.sqrt (pA * pB) * ηA * ηB *
        ((2 ^ k : ℝ) / ((2 ^ k : ℝ) + Fintype.card κ)) ^ 3 - 2 * ε ≤
      ∫ t, (circuitScore P S pA ηA pB ηB r (t, (TA, TB))).re ∂TC.haarTriple (TC.Dat k) κ :=
  circuit_score_fixedPair_of_error S hpA hηA hpB hηB hr TA TB fun _ => hP _ _ _ _

/-- **Fixed-error score (`[X1]`, eq. `(score)` second setting, family-member error hypothesis)**:
`p = 1`, `r = 1`, no terminal rotations (`U = V = 1`, so `corr1 = 1`), arbitrary hidden-row type
`κ` (`Fin ⌈ρn⌉` in `LAppFixedScore`):
`η² (n / (n + r_h))³ - 2ε ≤ 𝔼 Re (circuitScore)`. -/
theorem circuit_score_fixed_of_error (S : TC.Sectors k D) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hε : ∀ t : TC.HiddenTriple (TC.Dat k) κ,
      P.error (TC.krausOf (boxA1 S 1 η (t, (1, 1))).iso)
        (TC.krausOf (boxB1 S 1 η 1 (t, (1, 1))).iso)
        (TC.krausOf_complete (boxA1_iso S ⟨zero_le_one, le_rfl⟩ hη (t, (1, 1))))
        (TC.krausOf_complete (boxB1_iso S ⟨zero_le_one, le_rfl⟩ hη ⟨zero_le_one, le_rfl⟩
          (t, (1, 1)))) ≤ ε) :
    η ^ 2 * ((2 ^ k : ℝ) / ((2 ^ k : ℝ) + Fintype.card κ)) ^ 3 - 2 * ε ≤
      ∫ t, (circuitScore P S 1 η 1 η 1 (t, (1, 1))).re ∂TC.haarTriple (TC.Dat k) κ := by
  have h := circuit_score_fixedPair_of_error S ⟨zero_le_one, le_rfl⟩ hη ⟨zero_le_one, le_rfl⟩ hη
    ⟨zero_le_one, le_rfl⟩ 1 1 hε
  have h1 : (1 : ℝ) * Real.sqrt (1 * 1) * η * η = η ^ 2 := by
    rw [mul_one, Real.sqrt_one]
    ring
  rwa [h1] at h

/-- **Fixed-error score (`[X1]`)** from `ErrLE P ε`. -/
theorem circuit_score_fixed (hP : P.ErrLE ε) (S : TC.Sectors k D) {η : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    η ^ 2 * ((2 ^ k : ℝ) / ((2 ^ k : ℝ) + Fintype.card κ)) ^ 3 - 2 * ε ≤
      ∫ t, (circuitScore P S 1 η 1 η 1 (t, (1, 1))).re ∂TC.haarTriple (TC.Dat k) κ :=
  circuit_score_fixed_of_error S hη fun _ => hP _ _ _ _

end Expectations

end
end Indefinite.LC
