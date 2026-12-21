import Indefinite.LAppCountsDirA

/-!
# Directional counts and joint two-register tests (`LAppCountsDir`, `[H11]`)

Tier C module `LAppCountsDir` (claim `[H11]`).  The abstract 3-design marginal, Freedman /
telescoping / adaptive Chernoff tail bounds, and the `RefinesSample` bridge are in
`Indefinite.LAppCountsDirA`, imported and re-exported here; consumers import only
`Indefinite.LAppCountsDir`.

**Paper.**  Appendix E (`sections/sampling.tex`), subsections `app:record` (lines 79–85,
survivor filter `C_i / 2`) and `app:counts` (lines 130–149, directional counts, density-matrix
tests, and the joint two-register test at one call to `A`).

**Plan.**  Tier C outline Part 5.8 (row `LAppCountsDir`: imports `LAppTelescoping`,
`LAppChernoff`; consumer `LAppCounts`), Part 6 rows X3–X4; lower-bound appendix outline claim `[H11]`
(Part 1.D, Part 2.D steps (1)–(6)) and §5.4 entry `LAppCountsDir` (`dir_prob_eq`, `dir_count_le`,
`joint_count_le`).

## Names (plan → Lean)

| plan | here / `LAppCountsDirA` |
|---|---|
| survivor filter `C_i / 2` | `SurvRec`, `survStepKraus`, `survKraus`, `survDevice`, `survOut`, `devFinal_surv_eq` |
| directional / density test | `DirTestRec`, `dirTestStepKraus`, `dirTestKraus`, `dirTestDevice`, `dirTestOut`, `devFinal_dirTest_eq` |
| `dir_prob_eq` (`[H11]` (1)) | `dir_prob_eq`, `density_prob_eq`, `density_prob_eq_quarter_condExp` |
| `dir_count_le` (`[H11]` (3)–(5)) | `dir_count_le`, `dir_count_le_countLE`, `dir_budget_le`, `density_count_le`, `density_budget_le` |
| joint test at `A` (`[H11]` (6)) | `jointSurvDevice`, `jointTestDevice`, `jointTestOut`, `devFinal_jointTest_eq`, `joint_state_bound`, `joint_prob_eq`, `joint_prob_le`, `joint_budget_le`, `joint_count_le`, `joint_count_le_countLE`, `joint_density_budget_le`, `joint_density_count_le` |
| abstract 3-design / Freedman / Chernoff | `HasSampleMarginal`, `weightedTraceEst`, `RefinesSample`, `hasSampleMarginal_of_refinesSample`, `pred_budget_tail_of_le`, `count_tail_of_le`, `count_tail_of_le_two` (`LAppCountsDirA`) |

## Conventions

* **Slot mask `mask : Fin L → Bool`** (`hmask : ∀ i, mask i = true → inList pat ℓ i = true`):
  single-register devices accept any subset `mask` of list `ℓ`, allowing `LAppCounts` to use
  `mask = fun i => !pat i` on `ℓ = .v` (all `A` slots of the shared `v` list, avoiding transpose
  while telescoping against the full `v` list) as well as `mask = inList pat ℓ` on `.uA`/`.uB`/`.v`.
* **Two-parameter `(K, u)` form**: `Good des pat HP.T₀ K` uses `K * cs.lam ≤ 1/4`, while `u ≥ 1`
  is free (set `u = K` for `LAppCounts`; integrate over `u → ∞` for `LAppSignedL`/`LAppSignedF`).
* **Arbitrary isometric boxes**: single-register theorems allow arbitrary isometric `VA, VB` and
  unit `ψ` (for `LAppCoherent`).  Joint `A`-slot theorems fix `VA = LC.boxA2 S p 0 H Y θ`
  (`p ∈ [0, 1]`, for `[H6]` `conditional_env_state_A`) and keep `VB` arbitrary isometric.

## Consumers

* `LAppCounts` (`[H13]`): `SurvRec`, `DirTestRec`, `survDevice`, `dirTestDevice`, `survOut`,
  `dirTestOut`, `devFinal_surv_eq`, `devFinal_dirTest_eq`, `dirTestStepKraus_vecMulVec_hit`/`_miss`,
  `hitCount`, `dir_count_le`, `dir_count_le_countLE`.
* `LAppUncorrected` (`[H14]`): `RefinesSample`, `hasSampleMarginal_of_refinesSample`.
* `LAppSignedL` / `LAppSignedF` (`[H21]`–`[H22]`): `HasSampleMarginal`, `RefinesSample`,
  `pred_budget_tail_of_le`, `count_tail_of_le`, `dir_count_le`, `jointSurvDevice`,
  `jointTestDevice`, `jointTestOut`, `devFinal_jointTest_eq`, `joint_budget_le`, `joint_count_le`,
  `joint_count_le_countLE`.

## Proof routes

* `ordPairOp_mul`, `ordPairOp_mul_regKraus_none`, `trace_ordPairOp_mul_regState`: entrywise
  computations using `ordPart_sideLab` and injectivity of `(f, u, v) ↦ some (sideLab b (.ord f u v))`.
* `cfc_sqrt_of_proj`: every `x ∈ spectrum ℝ P` satisfies `x ^ 2 = x` (`x = 0 ∨ x = 1`), hence
  `Real.sqrt x = x`, so `cfc Real.sqrt P = cfc id P = P` (`TC.cfc_id_eq`).
* `posSemidef_one_sub_of_trace_le_one`: every `x ∈ spectrum ℝ Z` satisfies `0 ≤ x ≤ Z.trace.re ≤ 1`,
  so `Z ≤ 1` (`TC.le_smul_one_iff`).
* `envTensorOut_mul`: entrywise via `Finset.prod_univ_sum` (`Fintype.piFinset_univ`) on
  `κ'' : Fin P.L → Option (LA ⊕ LB)`.
* `survKraus_complete`, `jointSurvKraus_complete`: `sum_survRec`, `ordPairSurv_complete` (proved
  below) with `Fᴴ * F ≤ 1` (`Ci_le_two`, `mul_le_smul_one_of_commute`; for `jointSurvKraus`,
  `1 - A ⊗ₖ B = (1 - A) ⊗ₖ 1 + A ⊗ₖ (1 - B)`), and `regKraus_complete`.
* `density_prob_eq`, `joint_prob_eq`: `Records.condProb_next_eq`, `devLaw_prefixMass_succ`,
  `ordPairOp_mul_regKraus_none`, `trace_ordPairOp_mul_regState`, partial-trace trace identities
  `((A ⊗ₖ 1) * pair).trace = (A * QIT.partialTraceB pair).trace` (and `partialTraceA` for `1 ⊗ₖ A`),
  and `(Cᵀ * Zᵀ * Cᵀ * ρ).trace = (Z * (C * ρᵀ * C)).trace` when `ℓ = .v ∧ pat i = true`.
* `joint_state_bound`: `Tr(((Cu ⊗ₖ Cv) M (Cu ⊗ₖ Cv)) pair) = Tr(M ((1-p)(Cu ρ Cu) ⊗ₖ Cv² +
  Cu² ⊗ₖ (Cv σ Cv))) / 2^k`; bound `Cu², Cv² ≤ 4 • 1`, `(1 - p) • ρ ≤ partialTraceB pair`,
  `σ ≤ partialTraceA pair`, apply `TC.re_trace_mul_le`, reduce to `partialTraceB M`/`partialTraceA M`.
* `joint_prob_le`: `joint_prob_eq`; on `P.pattern i = true` LHS is `0 ≤ RHS`
  (`condExp_weightedTraceEst_nonneg`); on `P.pattern i = false`, substitute `conditional_env_state_A`
  (`devHistory_blank`), apply `joint_state_bound`, and match `condExp_weightedTraceEst_of_refinesSample`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

namespace LAppCountsDirAux

/-- Transpose of a positive semidefinite complex matrix is positive semidefinite. -/
theorem posSemidef_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] {Z : CMatrix ι}
    (hZ : Z.PosSemidef) : Zᵀ.PosSemidef := by
  have hR : (cfc Real.sqrt Z)ᴴ = cfc Real.sqrt Z := (TC.cfc_sqrt_posSemidef Z).isHermitian.eq
  have hRT : (cfc Real.sqrt Z)ᵀᴴ = (cfc Real.sqrt Z)ᵀ := by
    ext i j
    have := congrFun (congrFun hR j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
  have hEq : Zᵀ = (cfc Real.sqrt Z)ᵀᴴ * (cfc Real.sqrt Z)ᵀ := by
    rw [hRT, ← Matrix.transpose_mul, TC.cfc_sqrt_mul_self hZ]
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- For `0 ≤ C ≤ 2 • 1`, the scaled matrix `F = (1/2) C` satisfies `Fᴴ * F ≤ 1`. -/
theorem half_conjTranspose_mul_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {C : CMatrix ι}
    (hC : C.PosSemidef) (hC2 : C ≤ ((2 : ℝ) : ℂ) • (1 : CMatrix ι)) :
    ((2⁻¹ : ℂ) • C)ᴴ * ((2⁻¹ : ℂ) • C) ≤ 1 := by
  have hsq : C * C ≤ ((4 : ℝ) : ℂ) • (1 : CMatrix ι) := by
    simpa [show (2 : ℝ) * 2 = 4 by norm_num] using
      mul_le_smul_one_of_commute (by norm_num : (0 : ℝ) ≤ 2) hC2 hC.nonneg hC2 (Commute.refl C)
  have hsc := QIT.cMatrix_ofReal_smul_le_smul (by norm_num : (0 : ℝ) ≤ 4⁻¹) hsq
  have hL : ((4⁻¹ : ℝ) : ℂ) • (C * C) = ((2⁻¹ : ℂ) • C)ᴴ * ((2⁻¹ : ℂ) • C) := by
    rw [Matrix.conjTranspose_smul, hC.isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    norm_num
  have hR : ((4⁻¹ : ℝ) : ℂ) • (((4 : ℝ) : ℂ) • (1 : CMatrix ι)) = 1 := by
    rw [smul_smul]; norm_num
  rwa [hL, hR] at hsc

/-- Transpose preserves a Loewner upper bound `C ≤ c • 1`. -/
theorem transpose_le_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] {C : CMatrix ι} {c : ℝ}
    (h : C ≤ (c : ℂ) • (1 : CMatrix ι)) : Cᵀ ≤ (c : ℂ) • (1 : CMatrix ι) := by
  rw [Matrix.le_iff] at h ⊢
  have hT := posSemidef_transpose h
  simpa only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one] using hT

/-- `sum` over `SampleRec des` splits into `some (ku, kv)` and `none`. -/
theorem sum_sampleRec {k : ℕ} {α : Type*} [AddCommMonoid α] (des : Design (TC.Dat k))
    (f : SampleRec des → α) :
    ∑ x : SampleRec des, f x =
      (∑ ku : Fin des.K, ∑ kv : Fin des.K, f (some (ku, kv))) + f none := by
  rw [Fintype.sum_option, Fintype.sum_prod_type, add_comm]

theorem kronecker_sub {a b : Type*} (A : CMatrix a) (B B' : CMatrix b) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [Matrix.kroneckerMap_apply, mul_sub]

theorem sub_kronecker {a b : Type*} (A A' : CMatrix a) (B : CMatrix b) :
    (A - A') ⊗ₖ B = A ⊗ₖ B - A' ⊗ₖ B := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [Matrix.kroneckerMap_apply, sub_mul]

/-- Left factor monotonicity of the Kronecker product in the Loewner order. -/
theorem kronecker_le_kronecker_right {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] {A : CMatrix a} {B B' : CMatrix b}
    (hA : A.PosSemidef) (hB : B ≤ B') : A ⊗ₖ B ≤ A ⊗ₖ B' := by
  rw [Matrix.le_iff] at hB ⊢
  rw [← kronecker_sub]
  exact hA.kronecker hB

/-- Right factor monotonicity of the Kronecker product in the Loewner order. -/
theorem kronecker_le_kronecker_left {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] {A A' : CMatrix a} {B : CMatrix b}
    (hA : A ≤ A') (hB : B.PosSemidef) : A ⊗ₖ B ≤ A' ⊗ₖ B := by
  rw [Matrix.le_iff] at hA ⊢
  rw [← sub_kronecker]
  exact hA.kronecker hB

end LAppCountsDirAux

/-! ### Lifting pair operators to ordinary register labels, `cfc` square roots, and `envTensorOut` -/

section OrdPairOp

variable {k : ℕ}

/-- Lift an operator `M` on `(u, v) : TC.Dat k × TC.Dat k` to the ordinary labels of box `b`
(`false` = `A`, `true` = `B`) on an environment register `Option (LC.Lab2 k ⊕ LC.Lab2 k)`:
acts as `M` on `(u, v)` within each fixed sign `f : Fin 2` of box `b`, and vanishes everywhere
else. -/
def ordPairOp (b : Bool) (M : CMatrix (TC.Dat k × TC.Dat k)) :
    CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  Matrix.of fun c' c =>
    match ordPart c', ordPart c with
    | some (s', f', u', v'), some (s, f, u, v) =>
        if s' = b ∧ s = b ∧ f' = f then M (u', v') (u, v) else 0
    | _, _ => 0

theorem ordPairOp_apply (b : Bool) (M : CMatrix (TC.Dat k × TC.Dat k))
    (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) :
    ordPairOp b M c' c =
      match ordPart c', ordPart c with
      | some (s', f', u', v'), some (s, f, u, v) =>
          if s' = b ∧ s = b ∧ f' = f then M (u', v') (u, v) else 0
      | _, _ => 0 :=
  rfl

theorem ordPairOp_zero (b : Bool) : ordPairOp (k := k) b 0 = 0 := by
  ext c' c
  simp only [ordPairOp_apply, Matrix.zero_apply]
  cases ordPart c' <;> cases ordPart c <;> simp

theorem ordPairOp_add (b : Bool) (M N : CMatrix (TC.Dat k × TC.Dat k)) :
    ordPairOp b (M + N) = ordPairOp b M + ordPairOp b N := by
  ext c' c
  simp only [ordPairOp_apply, Matrix.add_apply]
  cases ordPart c' with
  | none => cases ordPart c <;> simp
  | some p' =>
    cases ordPart c with
    | none => simp
    | some p =>
      rcases p' with ⟨s', f', u', v'⟩
      rcases p with ⟨s, f, u, v⟩
      dsimp only
      split_ifs <;> simp

theorem ordPairOp_sub (b : Bool) (M N : CMatrix (TC.Dat k × TC.Dat k)) :
    ordPairOp b (M - N) = ordPairOp b M - ordPairOp b N := by
  ext c' c
  simp only [ordPairOp_apply, Matrix.sub_apply]
  cases ordPart c' with
  | none => cases ordPart c <;> simp
  | some p' =>
    cases ordPart c with
    | none => simp
    | some p =>
      rcases p' with ⟨s', f', u', v'⟩
      rcases p with ⟨s, f, u, v⟩
      dsimp only
      split_ifs <;> simp

theorem ordPairOp_smul (b : Bool) (c : ℂ) (M : CMatrix (TC.Dat k × TC.Dat k)) :
    ordPairOp b (c • M) = c • ordPairOp b M := by
  ext c' d
  simp only [ordPairOp_apply, Matrix.smul_apply, smul_eq_mul]
  cases ordPart c' with
  | none => cases ordPart d <;> simp
  | some p' =>
    cases ordPart d with
    | none => simp
    | some p =>
      rcases p' with ⟨s', f', u', v'⟩
      rcases p with ⟨s, f, u, v⟩
      dsimp only
      split_ifs <;> simp

theorem ordPairOp_conjTranspose (b : Bool) (M : CMatrix (TC.Dat k × TC.Dat k)) :
    (ordPairOp b M)ᴴ = ordPairOp b Mᴴ := by
  ext c' c
  simp only [Matrix.conjTranspose_apply, ordPairOp_apply]
  cases ordPart c' with
  | none => cases ordPart c <;> simp
  | some p' =>
    cases ordPart c with
    | none => simp
    | some p =>
      rcases p' with ⟨s', f', u', v'⟩
      rcases p with ⟨s, f, u, v⟩
      dsimp only
      by_cases h : s' = b ∧ s = b ∧ f' = f
      · have h' : s = b ∧ s' = b ∧ f = f' := ⟨h.2.1, h.1, h.2.2.symm⟩
        rw [if_pos h', if_pos h]
      · have h' : ¬ (s = b ∧ s' = b ∧ f = f') := fun h2 => h ⟨h2.2.1, h2.1, h2.2.2.symm⟩
        rw [if_neg h', if_neg h, star_zero]

/-- `ordPairOp b` is multiplicative on `CMatrix (TC.Dat k × TC.Dat k)`. -/
theorem ordPairOp_mul (b : Bool) (M N : CMatrix (TC.Dat k × TC.Dat k)) :
    ordPairOp b (M * N) = ordPairOp b M * ordPairOp b N := by
  ext c' c
  simp only [ordPairOp_apply, Matrix.mul_apply]
  cases h' : ordPart c' with
  | none =>
    symm
    exact Finset.sum_eq_zero fun d _ => by simp
  | some p' =>
    rcases p' with ⟨s', f', u', v'⟩
    cases h : ordPart c with
    | none =>
      symm
      exact Finset.sum_eq_zero fun d _ => by
        cases ordPart d <;> simp
    | some p =>
      rcases p with ⟨s, f, u, v⟩
      dsimp only
      by_cases hcond : s' = b ∧ s = b ∧ f' = f
      · rcases hcond with ⟨rfl, rfl, rfl⟩
        simp only [and_self, if_true]
        let emb : TC.Dat k × TC.Dat k → Option (LC.Lab2 k ⊕ LC.Lab2 k) :=
          fun q => some (sideLab s (.ord f' q.1 q.2))
        have hemb_inj : Function.Injective emb := by
          rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
          have := congrArg ordPart heq
          simp only [emb, ordPart_sideLab, Option.some.injEq, Prod.mk.injEq] at this
          exact Prod.ext this.2.2.1 this.2.2.2
        have hterm : ∀ d : Option (LC.Lab2 k ⊕ LC.Lab2 k),
            ordPairOp s M c' d * ordPairOp s N d c =
            ∑ q : TC.Dat k × TC.Dat k,
              if d = emb q then M (u', v') q * N q (u, v) else 0 := by
          intro d
          simp only [ordPairOp_apply, h', h]
          cases hd : ordPart d with
          | none =>
            simp only [zero_mul]
            symm
            refine Finset.sum_eq_zero fun q _ => ?_
            split_ifs with hde
            · rw [hde, ordPart_sideLab] at hd; simp at hd
            · rfl
          | some pd =>
            rcases pd with ⟨sd, fd, ud, vd⟩
            dsimp only
            by_cases hsd : sd = s ∧ fd = f'
            · rcases hsd with ⟨rfl, rfl⟩
              have hd_eq : d = emb (ud, vd) := LAppCountsDirAAux.ordPart_eq_some_iff.1 hd
              symm
              rw [Finset.sum_eq_single (ud, vd)]
              · simp [hd_eq]
              · intro q _ hq
                split_ifs with hde
                · exact absurd (hemb_inj (hde.symm.trans hd_eq)) hq
                · rfl
              · intro hn; exact absurd (Finset.mem_univ _) hn
            · have h1 : ¬ (s = s ∧ sd = s ∧ f' = fd) := fun hh => hsd ⟨hh.2.1, hh.2.2.symm⟩
              rw [if_neg h1, zero_mul]
              symm
              refine Finset.sum_eq_zero fun q _ => ?_
              split_ifs with hde
              · rw [hde, ordPart_sideLab] at hd
                simp only [Option.some.injEq, Prod.mk.injEq] at hd
                exact absurd ⟨hd.1.symm, hd.2.1.symm⟩ hsd
              · rfl
        symm
        calc ∑ d, (match some (s, f', u', v'), ordPart d with
                | some (s', f', u', v'), some (s_1, f, u, v) =>
                    if s' = s ∧ s_1 = s ∧ f' = f then M (u', v') (u, v) else 0
                | _, _ => 0) *
              (match ordPart d, some (s, f', u, v) with
                | some (s', f', u', v'), some (s_1, f, u, v) =>
                    if s' = s ∧ s_1 = s ∧ f' = f then N (u', v') (u, v) else 0
                | _, _ => 0)
            = ∑ d, ordPairOp s M c' d * ordPairOp s N d c :=
              Finset.sum_congr rfl fun d _ => by simp only [ordPairOp_apply, h', h]
          _ = ∑ d, ∑ q : TC.Dat k × TC.Dat k,
                if d = emb q then M (u', v') q * N q (u, v) else 0 :=
              Finset.sum_congr rfl fun d _ => hterm d
          _ = ∑ q : TC.Dat k × TC.Dat k, ∑ d,
                if d = emb q then M (u', v') q * N q (u, v) else 0 := Finset.sum_comm
          _ = ∑ q : TC.Dat k × TC.Dat k, M (u', v') q * N q (u, v) := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.sum_eq_single (emb q)]
              · simp
              · intro d _ hd; simp [hd]
              · intro hn; exact absurd (Finset.mem_univ _) hn
      · rw [if_neg hcond]
        symm
        refine Finset.sum_eq_zero fun d _ => ?_
        cases ordPart d with
        | none => simp
        | some pd =>
          rcases pd with ⟨sd, fd, ud, vd⟩
          dsimp only
          split_ifs with h1 h2
          · exact absurd ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩ hcond
          · simp
          · simp
          · simp

theorem ordPairOp_one_mul (b : Bool) (M : CMatrix (TC.Dat k × TC.Dat k)) :
    ordPairOp b 1 * ordPairOp b M = ordPairOp b M := by
  rw [← ordPairOp_mul, Matrix.one_mul]

theorem ordPairOp_mul_one (b : Bool) (M : CMatrix (TC.Dat k × TC.Dat k)) :
    ordPairOp b M * ordPairOp b 1 = ordPairOp b M := by
  rw [← ordPairOp_mul, Matrix.mul_one]

theorem ordPairOp_one_isHermitian (b : Bool) : (ordPairOp (k := k) b 1).IsHermitian := by
  show (ordPairOp b 1)ᴴ = ordPairOp b 1
  rw [ordPairOp_conjTranspose, Matrix.conjTranspose_one]

/-- On the tails branch of `sampleDevice`, every ordinary label carries weight `1 / √2`, so
`ordPairOp b M * regKraus des none = (√2)⁻¹ • ordPairOp b M`. -/
theorem ordPairOp_mul_regKraus_none (des : Design (TC.Dat k)) (b : Bool)
    (M : CMatrix (TC.Dat k × TC.Dat k)) :
    ordPairOp b M * regKraus des none = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ordPairOp b M := by
  ext c' c
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · simp only [regKraus, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, ordPairOp_apply]
    cases ordPart c' with
    | none => simp
    | some p' =>
      cases ordPart c with
      | none => simp
      | some p => simp [mul_comm]
  · intro d _ hd
    simp only [regKraus, Matrix.diagonal_apply_ne _ hd, mul_zero]
  · intro h; exact absurd (Finset.mem_univ c) h

/-- **Trace identity for `ordPairOp`**: tracing `ordPairOp (P.pattern i) A` against the reduced
register state `regState i w` equals tracing `A` against `envPairState P i w`. -/
theorem trace_ordPairOp_mul_regState {D : ℕ} {In Out R : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] [Fintype R] [DecidableEq R]
    (P : TC.Protocol D In Out) (i : Fin P.L) (A : CMatrix (TC.Dat k × TC.Dat k))
    (w : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    (ordPairOp (P.pattern i) A *
        regState (X := Fin D × P.Mem) (R := R) i w).trace =
      (A * envPairState P i w).trace := by
  let ρ := regState (X := Fin D × P.Mem) (R := R) i w
  let emb : Fin 2 × TC.Dat k × TC.Dat k → Option (LC.Lab2 k ⊕ LC.Lab2 k) :=
    fun q => some (sideLab (P.pattern i) (.ord q.1 q.2.1 q.2.2))
  have hemb_inj : Function.Injective emb := by
    rintro ⟨f₁, u₁, v₁⟩ ⟨f₂, u₂, v₂⟩ h
    have := congrArg ordPart h
    simp only [emb, ordPart_sideLab, Option.some.injEq, Prod.mk.injEq] at this
    exact Prod.ext this.2.1 (Prod.ext this.2.2.1 this.2.2.2)
  let F : (Fin 2 × TC.Dat k × TC.Dat k) → (Fin 2 × TC.Dat k × TC.Dat k) → ℂ :=
    fun q₁ q₂ => if q₁.1 = q₂.1 then A q₁.2 q₂.2 * pairState P i q₁.1 w q₂.2 q₁.2 else 0
  have hterm : ∀ c₁ c₂ : Option (LC.Lab2 k ⊕ LC.Lab2 k),
      ordPairOp (P.pattern i) A c₁ c₂ * ρ c₂ c₁ =
        ∑ q₁ : Fin 2 × TC.Dat k × TC.Dat k, ∑ q₂ : Fin 2 × TC.Dat k × TC.Dat k,
          if c₁ = emb q₁ ∧ c₂ = emb q₂ then F q₁ q₂ else 0 := by
    intro c₁ c₂
    simp only [ordPairOp_apply]
    cases h1 : ordPart c₁ with
    | none =>
      dsimp only
      rw [zero_mul]
      symm
      refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => ?_
      split_ifs with h
      · rw [h.1, ordPart_sideLab] at h1; simp at h1
      · rfl
    | some p₁ =>
      rcases p₁ with ⟨s₁, f₁, u₁, v₁⟩
      cases h2 : ordPart c₂ with
      | none =>
        dsimp only
        rw [zero_mul]
        symm
        refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => ?_
        split_ifs with h
        · rw [h.2, ordPart_sideLab] at h2; simp at h2
        · rfl
      | some p₂ =>
        rcases p₂ with ⟨s₂, f₂, u₂, v₂⟩
        dsimp only
        by_cases hcond : s₁ = P.pattern i ∧ s₂ = P.pattern i ∧ f₁ = f₂
        · rcases hcond with ⟨rfl, rfl, rfl⟩
          have hc₁ : c₁ = emb (f₁, u₁, v₁) := LAppCountsDirAAux.ordPart_eq_some_iff.1 h1
          have hc₂ : c₂ = emb (f₁, u₂, v₂) := LAppCountsDirAAux.ordPart_eq_some_iff.1 h2
          simp only [and_self, if_true]
          symm
          rw [Finset.sum_eq_single (f₁, u₁, v₁)]
          · rw [Finset.sum_eq_single (f₁, u₂, v₂)]
            · simp only [F, hc₁, hc₂, and_self, if_true, emb, pairState, Matrix.of_apply, ρ]
            · intro q₂ _ hq₂
              split_ifs with h
              · exact absurd (hemb_inj (h.2.symm.trans hc₂)) hq₂
              · rfl
            · intro hn; exact absurd (Finset.mem_univ _) hn
          · intro q₁ _ hq₁
            refine Finset.sum_eq_zero fun q₂ _ => ?_
            split_ifs with h
            · exact absurd (hemb_inj (h.1.symm.trans hc₁)) hq₁
            · rfl
          · intro hn; exact absurd (Finset.mem_univ _) hn
        · rw [if_neg hcond, zero_mul]
          symm
          refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => ?_
          split_ifs with h
          · by_cases hff : q₁.1 = q₂.1
            · rw [h.1, ordPart_sideLab] at h1
              rw [h.2, ordPart_sideLab] at h2
              simp only [Option.some.injEq, Prod.mk.injEq] at h1 h2
              exact absurd ⟨h1.1.symm, h2.1.symm, h1.2.1.symm.trans (hff.trans h2.2.1)⟩ hcond
            · simp [F, hff]
          · rfl
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  calc ∑ c₁, ∑ c₂, ordPairOp (P.pattern i) A c₁ c₂ * ρ c₂ c₁
      = ∑ c₁, ∑ c₂, ∑ q₁ : Fin 2 × TC.Dat k × TC.Dat k, ∑ q₂ : Fin 2 × TC.Dat k × TC.Dat k,
          if c₁ = emb q₁ ∧ c₂ = emb q₂ then F q₁ q₂ else 0 :=
        Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => hterm c₁ c₂
    _ = ∑ q₁ : Fin 2 × TC.Dat k × TC.Dat k, ∑ q₂ : Fin 2 × TC.Dat k × TC.Dat k, F q₁ q₂ :=
        LAppCountsDirAAux.sum_pair_ite_emb emb F
    _ = ∑ p₁ : TC.Dat k × TC.Dat k, ∑ p₂ : TC.Dat k × TC.Dat k,
          A p₁ p₂ * envPairState P i w p₂ p₁ := by
        have hsplit : ∑ q₁ : Fin 2 × TC.Dat k × TC.Dat k,
              ∑ q₂ : Fin 2 × TC.Dat k × TC.Dat k, F q₁ q₂ =
            ∑ f : Fin 2, ∑ p₁ : TC.Dat k × TC.Dat k, ∑ p₂ : TC.Dat k × TC.Dat k,
              A p₁ p₂ * pairState P i f w p₂ p₁ := by
          simp only [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun f₁ _ => Finset.sum_congr rfl fun u₁ _ =>
            Finset.sum_congr rfl fun v₁ _ => ?_
          rw [Finset.sum_eq_single f₁]
          · simp [F]
          · intro f₂ _ hf₂
            exact Finset.sum_eq_zero fun u₂ _ => Finset.sum_eq_zero fun v₂ _ => by
              simp [F, Ne.symm hf₂]
          · intro hn; exact absurd (Finset.mem_univ f₁) hn
        rw [hsplit]
        calc ∑ f : Fin 2, ∑ p₁ : TC.Dat k × TC.Dat k, ∑ p₂ : TC.Dat k × TC.Dat k,
                A p₁ p₂ * pairState P i f w p₂ p₁
            = ∑ p₁ : TC.Dat k × TC.Dat k, ∑ f : Fin 2, ∑ p₂ : TC.Dat k × TC.Dat k,
                A p₁ p₂ * pairState P i f w p₂ p₁ := Finset.sum_comm
          _ = ∑ p₁ : TC.Dat k × TC.Dat k, ∑ p₂ : TC.Dat k × TC.Dat k, ∑ f : Fin 2,
                A p₁ p₂ * pairState P i f w p₂ p₁ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p₁ : TC.Dat k × TC.Dat k, ∑ p₂ : TC.Dat k × TC.Dat k,
                A p₁ p₂ * envPairState P i w p₂ p₁ := by
              refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
              simp only [envPairState, Matrix.sum_apply, Finset.mul_sum]

/-- Square root of an orthogonal projection (`Pᴴ = P`, `P * P = P`) is `P` itself. -/
theorem cfc_sqrt_of_proj {ι : Type*} [Fintype ι] [DecidableEq ι] {P : CMatrix ι}
    (hPh : P.IsHermitian) (hPp : P * P = P) :
    cfc Real.sqrt P = P := by
  conv_rhs => rw [← TC.cfc_id_eq hPh]
  refine cfc_congr fun x hx => ?_
  rw [hPh.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  let v : ι → ℂ := ⇑(hPh.eigenvectorBasis i)
  have hev : P *ᵥ v = (hPh.eigenvalues i : ℂ) • v := by
    simpa [v, RCLike.real_smul_eq_coe_smul] using hPh.mulVec_eigenvectorBasis i
  have hsq_vec : (hPh.eigenvalues i : ℂ) • v =
      ((hPh.eigenvalues i : ℂ) * (hPh.eigenvalues i : ℂ)) • v := by
    calc (hPh.eigenvalues i : ℂ) • v = P *ᵥ v := hev.symm
      _ = (P * P) *ᵥ v := by rw [hPp]
      _ = P *ᵥ (P *ᵥ v) := (Matrix.mulVec_mulVec v P P).symm
      _ = P *ᵥ ((hPh.eigenvalues i : ℂ) • v) := by rw [hev]
      _ = (hPh.eigenvalues i : ℂ) • (P *ᵥ v) := Matrix.mulVec_smul P _ v
      _ = ((hPh.eigenvalues i : ℂ) * (hPh.eigenvalues i : ℂ)) • v := by rw [hev, smul_smul]
  have hvv : (star v ⬝ᵥ v).re = 1 := by
    rw [LAppGoodSamplesAux.re_star_dotProduct_self]
    exact LAppCountsDirAAux.norm_sq_eigenvector hPh i
  have hdot := congrArg (fun u : ι → ℂ => (star v ⬝ᵥ u).re) hsq_vec
  simp only [dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
    show (hPh.eigenvalues i : ℂ) * (hPh.eigenvalues i : ℂ) =
      ((hPh.eigenvalues i * hPh.eigenvalues i : ℝ) : ℂ) by push_cast; rfl,
    hvv, mul_one] at hdot
  have h01 : hPh.eigenvalues i = 0 ∨ hPh.eigenvalues i = 1 := by
    have hfac : hPh.eigenvalues i * (hPh.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.1 hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h1)
  rcases h01 with h0 | h1
  · rw [h0, Real.sqrt_zero]
  · rw [h1, Real.sqrt_one]

/-- For a unit vector `z`, `√(|z⟩⟨z|) = |z⟩⟨z|`. -/
theorem cfc_sqrt_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι] {z : ι → ℂ}
    (hz : star z ⬝ᵥ z = 1) :
    cfc Real.sqrt (Matrix.vecMulVec z (star z)) = Matrix.vecMulVec z (star z) :=
  cfc_sqrt_of_proj (Matrix.posSemidef_vecMulVec_self_star z).isHermitian
    (by rw [Matrix.vecMulVec_mul_vecMulVec, hz, one_smul])

/-- For a unit vector `z`, `√(1 - |z⟩⟨z|) = 1 - |z⟩⟨z|`. -/
theorem cfc_sqrt_one_sub_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι] {z : ι → ℂ}
    (hz : star z ⬝ᵥ z = 1) :
    cfc Real.sqrt ((1 : CMatrix ι) - Matrix.vecMulVec z (star z)) =
      (1 : CMatrix ι) - Matrix.vecMulVec z (star z) :=
  cfc_sqrt_of_proj
    (Matrix.isHermitian_one.sub (Matrix.posSemidef_vecMulVec_self_star z).isHermitian)
    (by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.vecMulVec_mul_vecMulVec, hz, one_smul]
      abel)

/-- Every positive semidefinite matrix with trace at most `1` satisfies `1 - Z ⪰ 0`. -/
theorem posSemidef_one_sub_of_trace_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : CMatrix ι} (hZ : Z.PosSemidef) (hZtr : Z.trace.re ≤ 1) :
    ((1 : CMatrix ι) - Z).PosSemidef := by
  rw [← Matrix.le_iff]
  have h1 : (1 : CMatrix ι) = ((1 : ℝ) : ℂ) • (1 : CMatrix ι) := by simp
  rw [h1, TC.le_smul_one_iff hZ.isHermitian 1]
  intro x hx
  rw [hZ.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  calc hZ.isHermitian.eigenvalues i
      ≤ ∑ j : ι, hZ.isHermitian.eigenvalues j :=
        Finset.single_le_sum (fun j _ => hZ.eigenvalues_nonneg j) (Finset.mem_univ i)
    _ = Z.trace.re := LAppCountsDirAAux.sum_eigenvalues_eq_trace_re hZ.isHermitian
    _ ≤ 1 := hZtr

/-- Completeness of the binary square-root POVM `{√(1 - Z), √Z}` for `Z ⪰ 0`, `Tr Z ≤ 1`. -/
theorem cfc_sqrt_test_complete {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : CMatrix ι} (hZ : Z.PosSemidef) (hZtr : Z.trace.re ≤ 1) :
    (cfc Real.sqrt ((1 : CMatrix ι) - Z))ᴴ * cfc Real.sqrt ((1 : CMatrix ι) - Z) +
      (cfc Real.sqrt Z)ᴴ * cfc Real.sqrt Z = 1 := by
  rw [(TC.cfc_sqrt_posSemidef _).isHermitian.eq, (TC.cfc_sqrt_posSemidef _).isHermitian.eq,
    TC.cfc_sqrt_mul_self (posSemidef_one_sub_of_trace_le_one hZ hZtr),
    TC.cfc_sqrt_mul_self hZ, sub_add_cancel]

/-- Completeness of the survivor filter `{ordPairOp b √(1 - Fᴴ F) + (1 - ordPairOp b 1),
ordPairOp b F}` for any contraction `F` (`Fᴴ * F ≤ 1`). -/
theorem ordPairSurv_complete (b : Bool) {F : CMatrix (TC.Dat k × TC.Dat k)} (hF : Fᴴ * F ≤ 1) :
    (ordPairOp b (cfc Real.sqrt ((1 : CMatrix (TC.Dat k × TC.Dat k)) - Fᴴ * F)) +
        (1 - ordPairOp b 1))ᴴ *
      (ordPairOp b (cfc Real.sqrt ((1 : CMatrix (TC.Dat k × TC.Dat k)) - Fᴴ * F)) +
        (1 - ordPairOp b 1)) +
      (ordPairOp b F)ᴴ * ordPairOp b F = 1 := by
  have h1 : ((1 : CMatrix (TC.Dat k × TC.Dat k)) - Fᴴ * F).PosSemidef := Matrix.le_iff.1 hF
  have hR : (cfc Real.sqrt ((1 : CMatrix (TC.Dat k × TC.Dat k)) - Fᴴ * F))ᴴ =
      cfc Real.sqrt ((1 : CMatrix (TC.Dat k × TC.Dat k)) - Fᴴ * F) :=
    (TC.cfc_sqrt_posSemidef _).isHermitian.eq
  have hP := (ordPairOp_one_isHermitian (k := k) b).eq
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    ordPairOp_conjTranspose, hR, hP, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, ← ordPairOp_mul,
    TC.cfc_sqrt_mul_self h1, ordPairOp_sub]
  abel

/-- Product of per-register operators on the frozen environment registers of `LC.OmegaOut`
(generalizing `devOut`). -/
def envTensorOut {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    (K : Fin P.L → CMatrix (Option (LA ⊕ LB))) :
    CMatrix (LC.OmegaOut P R LA LB) :=
  Matrix.of fun ω' ω =>
    if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 then ∏ j, K j (ω'.2.2 j) (ω.2.2 j) else 0

/-- Register-wise multiplication of `envTensorOut`. -/
theorem envTensorOut_mul {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] {LA LB : Type} [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB]
    (A B : Fin P.L → CMatrix (Option (LA ⊕ LB))) :
    envTensorOut P R (fun j => A j * B j) = envTensorOut P R A * envTensorOut P R B := by
  ext ω' ω
  simp only [envTensorOut, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ω.1.1]
  · rw [Finset.sum_eq_single ω.1.2]
    · rw [Finset.sum_eq_single ω.2.1]
      · by_cases h : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
        · simp only [h.1, h.2, and_self, if_true]
          calc ∏ j, ∑ c, A j (ω'.2.2 j) c * B j c (ω.2.2 j)
              = ∑ κ : Fin P.L → Option (LA ⊕ LB),
                  ∏ j, (A j (ω'.2.2 j) (κ j) * B j (κ j) (ω.2.2 j)) :=
                Fintype.prod_sum fun j c => A j (ω'.2.2 j) c * B j c (ω.2.2 j)
            _ = ∑ κ : Fin P.L → Option (LA ⊕ LB),
                  (∏ j, A j (ω'.2.2 j) (κ j)) * (∏ j, B j (κ j) (ω.2.2 j)) :=
                Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib
        · simp only [h, if_false]
          symm
          exact Finset.sum_eq_zero fun κ _ => by simp
      · intro r _ hr
        exact Finset.sum_eq_zero fun κ _ => by simp [hr]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · intro y _ hy
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun κ _ => ?_
      have hne : (ω.1.1, y) ≠ ω.1 := fun heq => hy (congrArg Prod.snd heq)
      simp [hne]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun r _ =>
      Finset.sum_eq_zero fun κ _ => ?_
    have hne : (x, y) ≠ ω.1 := fun heq => hx (congrArg Prod.fst heq)
    simp [hne]
  · intro hn; exact absurd (Finset.mem_univ _) hn

end OrdPairOp

/-! ### Single-register survivor filter and directional / density-matrix test (`[H11]` (1)–(5)) -/

section SingleRegister

variable {k L : ℕ}

/-- Place a single-register matrix `M` on the wire corresponding to list `ℓ`:
`M ⊗ 1` for `.uA`/`.uB`, and `1 ⊗ M` for `.v`. -/
def liftList (ℓ : SampleList) (M : CMatrix (TC.Dat k)) : CMatrix (TC.Dat k × TC.Dat k) :=
  match ℓ with
  | .uA => M ⊗ₖ (1 : CMatrix (TC.Dat k))
  | .uB => M ⊗ₖ (1 : CMatrix (TC.Dat k))
  | .v  => (1 : CMatrix (TC.Dat k)) ⊗ₖ M

theorem liftList_one (ℓ : SampleList) : liftList (k := k) ℓ 1 = 1 := by
  cases ℓ <;> simp [liftList]

theorem liftList_add (ℓ : SampleList) (A B : CMatrix (TC.Dat k)) :
    liftList ℓ (A + B) = liftList ℓ A + liftList ℓ B := by
  cases ℓ <;> simp [liftList, Matrix.add_kronecker, Matrix.kronecker_add]

theorem liftList_mul (ℓ : SampleList) (A B : CMatrix (TC.Dat k)) :
    liftList ℓ (A * B) = liftList ℓ A * liftList ℓ B := by
  cases ℓ <;> simp only [liftList, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

theorem liftList_conjTranspose (ℓ : SampleList) (A : CMatrix (TC.Dat k)) :
    (liftList ℓ A)ᴴ = liftList ℓ Aᴴ := by
  cases ℓ <;> simp [liftList, Matrix.conjTranspose_kronecker]

/-- Effective filter weight on list `ℓ` at slot `i`: `C_i`, transposed at `B` slots of `.v`. -/
def effWeight (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) (ℓ : SampleList)
    (i : Fin L) (s : SampleSeq L des) : CMatrix (TC.Dat k) :=
  if ℓ = .v ∧ pat i = true then (Ci des pat a ℓ i s)ᵀ else Ci des pat a ℓ i s

/-- Effective test matrix on list `ℓ` at slot `i`: `Z`, transposed at `B` slots of `.v`. -/
def effTest (pat : Fin L → Bool) (ℓ : SampleList) (i : Fin L) (Z : CMatrix (TC.Dat k)) :
    CMatrix (TC.Dat k) :=
  if ℓ = .v ∧ pat i = true then Zᵀ else Z

/-- Survivor-filter step Kraus operator on register `i` (acting AFTER `sampleDevice`). -/
def survStepKraus (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) (ℓ : SampleList)
    (mask : Fin L → Bool) (i : Fin L) (s : SampleSeq L des) :
    SurvRec des → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))
  | .sampled _ _ => 1
  | .discard =>
      if mask i then
        let F := (2⁻¹ : ℂ) • effWeight des pat a ℓ i s
        let F_fail := cfc Real.sqrt ((1 : CMatrix (TC.Dat k)) - Fᴴ * F)
        ordPairOp (pat i) (liftList ℓ F_fail) + (1 - ordPairOp (pat i) 1)
      else 1
  | .survive =>
      if mask i then
        let F := (2⁻¹ : ℂ) • effWeight des pat a ℓ i s
        ordPairOp (pat i) (liftList ℓ F)
      else 0

/-- Full Kraus operator of the sample + survivor filter at slot `i`. -/
def survKraus (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) (ℓ : SampleList)
    (mask : Fin L → Bool) (i : Fin L) (r : Fin L → SurvRec des) (x : SurvRec des) :
    CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  survStepKraus des pat a ℓ mask i (fun j => (r j).sample) x * regKraus des x.sample

theorem survKraus_adapted (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (ℓ : SampleList) (mask : Fin L → Bool) (i : Fin L) :
    Records.DependsBefore i (fun r : Fin L → SurvRec des => survKraus des pat a ℓ mask i r) := by
  intro r r' h
  funext x
  have hCi : Ci des pat a ℓ i (fun j => (r j).sample) =
      Ci des pat a ℓ i (fun j => (r' j).sample) :=
    Ci_dependsBefore des pat a ℓ i _ _ fun j hj => congrArg SurvRec.sample (h j hj)
  have heff : effWeight des pat a ℓ i (fun j => (r j).sample) =
      effWeight des pat a ℓ i (fun j => (r' j).sample) := by
    simp only [effWeight, hCi]
  cases x <;> simp [survKraus, survStepKraus, heff]

/-- Completeness of the sample + survivor filter measurement at every slot. -/
theorem survKraus_complete (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (ℓ : SampleList) (mask : Fin L → Bool) (i : Fin L) (r : Fin L → SurvRec des) :
    ∑ x : SurvRec des, (survKraus des pat a ℓ mask i r x)ᴴ * survKraus des pat a ℓ mask i r x =
      1 := by
  rw [sum_survRec]
  have hnone : (survKraus des pat a ℓ mask i r .discard)ᴴ *
        survKraus des pat a ℓ mask i r .discard +
      (survKraus des pat a ℓ mask i r .survive)ᴴ *
        survKraus des pat a ℓ mask i r .survive =
      (regKraus des none)ᴴ * regKraus des none := by
    let K0 := regKraus des none
    let s : SampleSeq L des := fun j => (r j).sample
    have hstep :
        (survStepKraus des pat a ℓ mask i s .discard)ᴴ *
          survStepKraus des pat a ℓ mask i s .discard +
        (survStepKraus des pat a ℓ mask i s .survive)ᴴ *
          survStepKraus des pat a ℓ mask i s .survive = 1 := by
      unfold survStepKraus
      by_cases hm : mask i = true
      · rw [if_pos hm, if_pos hm]
        let Ce := effWeight des pat a ℓ i s
        have hCe_psd : Ce.PosSemidef := by
          unfold Ce effWeight; split_ifs
          · exact LAppCountsDirAux.posSemidef_transpose (Ci_posDef des pat a ℓ i s).posSemidef
          · exact (Ci_posDef des pat a ℓ i s).posSemidef
        have hCe_le : Ce ≤ ((2 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
          unfold Ce effWeight; split_ifs
          · exact LAppCountsDirAux.transpose_le_smul_one (Ci_le_two des pat a ℓ i s)
          · exact Ci_le_two des pat a ℓ i s
        let F : CMatrix (TC.Dat k) := (2⁻¹ : ℂ) • Ce
        have hF : ((1 : CMatrix (TC.Dat k)) - Fᴴ * F).PosSemidef :=
          Matrix.le_iff.1 (LAppCountsDirAux.half_conjTranspose_mul_le_one hCe_psd hCe_le)
        let R := cfc Real.sqrt ((1 : CMatrix (TC.Dat k)) - Fᴴ * F)
        have hRh : Rᴴ = R := (TC.cfc_sqrt_posSemidef _).isHermitian.eq
        have hRR : R * R = 1 - Fᴴ * F := TC.cfc_sqrt_mul_self hF
        have hP := (ordPairOp_one_isHermitian (k := k) (pat i)).eq
        have hsub : ∀ X Y : CMatrix (TC.Dat k), liftList ℓ (X - Y) = liftList ℓ X - liftList ℓ Y :=
          fun X Y => by
            cases ℓ
            · exact LAppCountsDirAux.sub_kronecker X Y 1
            · exact LAppCountsDirAux.sub_kronecker X Y 1
            · exact LAppCountsDirAux.kronecker_sub 1 X Y
        change (ordPairOp (pat i) (liftList ℓ R) + (1 - ordPairOp (pat i) 1))ᴴ *
            (ordPairOp (pat i) (liftList ℓ R) + (1 - ordPairOp (pat i) 1)) +
          (ordPairOp (pat i) (liftList ℓ F))ᴴ * ordPairOp (pat i) (liftList ℓ F) = 1
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          ordPairOp_conjTranspose, liftList_conjTranspose, hRh, hP, Matrix.add_mul, Matrix.mul_add,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, ← ordPairOp_mul,
          ← liftList_mul, hRR, hsub, liftList_one, ordPairOp_sub]
        abel
      · simp [hm]
    calc (survStepKraus des pat a ℓ mask i s .discard * K0)ᴴ *
            (survStepKraus des pat a ℓ mask i s .discard * K0) +
          (survStepKraus des pat a ℓ mask i s .survive * K0)ᴴ *
            (survStepKraus des pat a ℓ mask i s .survive * K0)
        = K0ᴴ * (((survStepKraus des pat a ℓ mask i s .discard)ᴴ *
            survStepKraus des pat a ℓ mask i s .discard +
          (survStepKraus des pat a ℓ mask i s .survive)ᴴ *
            survStepKraus des pat a ℓ mask i s .survive) * K0) := by
          simp only [Matrix.conjTranspose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      _ = K0ᴴ * K0 := by rw [hstep, Matrix.one_mul]
  rw [add_assoc, hnone]
  have hsamp : ∀ ku kv : Fin des.K,
      (survKraus des pat a ℓ mask i r (.sampled ku kv))ᴴ *
        survKraus des pat a ℓ mask i r (.sampled ku kv) =
      (regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv)) := fun _ _ => by
    simp [survKraus, survStepKraus, SurvRec.sample]
  simp_rw [hsamp]
  rw [← LAppCountsDirAux.sum_sampleRec des (fun x => (regKraus des x)ᴴ * regKraus des x)]
  exact regKraus_complete des

/-- **The survivor record device** (`app:record`, `app:counts`): runs `sampleDevice` followed by
the survivor filter `C_i / 2` on the unsampled ordinary slots of `mask`. -/
def survDevice (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) (ℓ : SampleList)
    (mask : Fin L → Bool) :
    RecDevice L (LC.Lab2 k ⊕ LC.Lab2 k) (fun _ => SurvRec des) where
  kraus := survKraus des pat a ℓ mask
  adapted := survKraus_adapted des pat a ℓ mask
  complete := survKraus_complete des pat a ℓ mask
  nonempty := fun _ => ⟨.discard⟩

theorem survDevice_refinesSample (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (ℓ : SampleList) (mask : Fin L → Bool) :
    RefinesSample des (survDevice des pat a ℓ mask) (fun _ x => x.sample) := by
  intro j r ku kv
  have hf : Finset.univ.filter (fun x : SurvRec des => x.sample = some (ku, kv)) =
      {.sampled ku kv} := by
    ext x; cases x <;> simp [SurvRec.sample]
  rw [hf, Finset.sum_singleton]
  simp [survDevice, survKraus, survStepKraus, SurvRec.sample]

/-- Single-register binary test step Kraus operator on register `i` (acting AFTER `survDevice`). -/
def dirTestStepKraus (des : Design (TC.Dat k)) (pat : Fin L → Bool) (ℓ : SampleList)
    (Z : CMatrix (TC.Dat k)) (i : Fin L) :
    DirTestRec des → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))
  | .sampled _ _ => 1
  | .discard => 1
  | .survMiss => ordPairOp (pat i) (liftList ℓ (cfc Real.sqrt (1 - effTest pat ℓ i Z)))
  | .survHit => ordPairOp (pat i) (liftList ℓ (cfc Real.sqrt (effTest pat ℓ i Z)))

/-- For a unit vector `z` (`Z = |z⟩⟨z|`), `survHit` uses the exact projection `|z_eff⟩⟨z_eff|`. -/
theorem dirTestStepKraus_vecMulVec_hit (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (ℓ : SampleList) {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1) (i : Fin L) :
    dirTestStepKraus des pat ℓ (Matrix.vecMulVec z (star z)) i .survHit =
      ordPairOp (pat i) (liftList ℓ
        (let z_eff := if ℓ = .v ∧ pat i = true then star z else z
         Matrix.vecMulVec z_eff (star z_eff))) := by
  dsimp only [dirTestStepKraus, effTest]
  split_ifs with h
  · have hz' : star (star z) ⬝ᵥ star z = 1 := by rwa [star_star, dotProduct_comm]
    have hT : (Matrix.vecMulVec z (star z))ᵀ = Matrix.vecMulVec (star z) (star (star z)) := by
      rw [Matrix.transpose_vecMulVec, star_star]
    rw [hT, cfc_sqrt_vecMulVec hz']
  · rw [cfc_sqrt_vecMulVec hz]

/-- For a unit vector `z` (`Z = |z⟩⟨z|`), `survMiss` uses the exact projection `1 - |z_eff⟩⟨z_eff|`. -/
theorem dirTestStepKraus_vecMulVec_miss (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (ℓ : SampleList) {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1) (i : Fin L) :
    dirTestStepKraus des pat ℓ (Matrix.vecMulVec z (star z)) i .survMiss =
      ordPairOp (pat i) (liftList ℓ
        (let z_eff := if ℓ = .v ∧ pat i = true then star z else z
         1 - Matrix.vecMulVec z_eff (star z_eff))) := by
  dsimp only [dirTestStepKraus, effTest]
  split_ifs with h
  · have hz' : star (star z) ⬝ᵥ star z = 1 := by rwa [star_star, dotProduct_comm]
    have hT : (Matrix.vecMulVec z (star z))ᵀ = Matrix.vecMulVec (star z) (star (star z)) := by
      rw [Matrix.transpose_vecMulVec, star_star]
    rw [hT, cfc_sqrt_one_sub_vecMulVec hz']
  · rw [cfc_sqrt_one_sub_vecMulVec hz]

/-- Full Kraus operator of the sample + survivor filter + single-register test at slot `i`. -/
def dirTestKraus (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) (ℓ : SampleList)
    (mask : Fin L → Bool) (Z : CMatrix (TC.Dat k)) (i : Fin L) (r : Fin L → DirTestRec des)
    (x : DirTestRec des) : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  dirTestStepKraus des pat ℓ Z i x *
    survKraus des pat a ℓ mask i (fun j => (r j).toSurv) x.toSurv

theorem dirTestKraus_adapted (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (ℓ : SampleList) (mask : Fin L → Bool) (Z : CMatrix (TC.Dat k)) (i : Fin L) :
    Records.DependsBefore i
      (fun r : Fin L → DirTestRec des => dirTestKraus des pat a ℓ mask Z i r) := by
  intro r r' h
  funext x
  have hs := survKraus_adapted des pat a ℓ mask i (fun j => (r j).toSurv) (fun j => (r' j).toSurv)
    (fun j hj => congrArg DirTestRec.toSurv (h j hj))
  simp only [dirTestKraus, hs]

theorem dirTestKraus_complete (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (ℓ : SampleList) (mask : Fin L → Bool) {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef)
    (hZtr : Z.trace.re ≤ 1) (i : Fin L) (r : Fin L → DirTestRec des) :
    ∑ x : DirTestRec des,
        (dirTestKraus des pat a ℓ mask Z i r x)ᴴ * dirTestKraus des pat a ℓ mask Z i r x = 1 := by
  have hZe : (effTest pat ℓ i Z).PosSemidef := by
    unfold effTest; split_ifs
    · exact LAppCountsDirAux.posSemidef_transpose hZ
    · exact hZ
  have hZetr : (effTest pat ℓ i Z).trace.re ≤ 1 := by
    unfold effTest; split_ifs
    · simpa [Matrix.trace_transpose] using hZtr
    · exact hZtr
  have htest :
      (dirTestStepKraus des pat ℓ Z i .survMiss)ᴴ * dirTestStepKraus des pat ℓ Z i .survMiss +
        (dirTestStepKraus des pat ℓ Z i .survHit)ᴴ * dirTestStepKraus des pat ℓ Z i .survHit =
      ordPairOp (pat i) 1 := by
    simp only [dirTestStepKraus, ordPairOp_conjTranspose, liftList_conjTranspose, ← ordPairOp_mul,
      ← liftList_mul, ← ordPairOp_add, ← liftList_add, cfc_sqrt_test_complete hZe hZetr,
      liftList_one]
  have hS : ordPairOp (pat i) 1 *
      survKraus des pat a ℓ mask i (fun j => (r j).toSurv) .survive =
      survKraus des pat a ℓ mask i (fun j => (r j).toSurv) .survive := by
    simp only [survKraus, survStepKraus]
    split_ifs
    · rw [← Matrix.mul_assoc, ordPairOp_one_mul]
    · simp
  let S := survKraus des pat a ℓ mask i (fun j => (r j).toSurv) .survive
  let A := dirTestStepKraus des pat ℓ Z i .survMiss
  let B := dirTestStepKraus des pat ℓ Z i .survHit
  have hcomb : (A * S)ᴴ * (A * S) + (B * S)ᴴ * (B * S) = Sᴴ * S := by
    calc (A * S)ᴴ * (A * S) + (B * S)ᴴ * (B * S)
        = Sᴴ * ((Aᴴ * A + Bᴴ * B) * S) := by
          simp only [Matrix.conjTranspose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      _ = Sᴴ * (ordPairOp (pat i) 1 * S) := by rw [htest]
      _ = Sᴴ * S := by rw [hS]
  rw [sum_dirTestRec, ← survKraus_complete des pat a ℓ mask i (fun j => (r j).toSurv), sum_survRec]
  simp only [dirTestKraus, DirTestRec.toSurv]
  have h1 : ∀ ku kv, dirTestStepKraus des pat ℓ Z i (.sampled ku kv) = 1 := fun _ _ => rfl
  have h2 : dirTestStepKraus des pat ℓ Z i .discard = 1 := rfl
  simp only [h1, h2, Matrix.one_mul]
  rw [add_assoc]
  exact congrArg (_ + ·) hcomb

/-- **The single-register directional / density-matrix test device** (`[H11]` (1)–(5)). -/
def dirTestDevice (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) (ℓ : SampleList)
    (mask : Fin L → Bool) {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef) (hZtr : Z.trace.re ≤ 1) :
    RecDevice L (LC.Lab2 k ⊕ LC.Lab2 k) (fun _ => DirTestRec des) where
  kraus := dirTestKraus des pat a ℓ mask Z
  adapted := dirTestKraus_adapted des pat a ℓ mask Z
  complete := dirTestKraus_complete des pat a ℓ mask hZ hZtr
  nonempty := fun _ => ⟨.discard⟩

theorem dirTestDevice_refinesSample (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (ℓ : SampleList) (mask : Fin L → Bool) {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef)
    (hZtr : Z.trace.re ≤ 1) :
    RefinesSample des (dirTestDevice des pat a ℓ mask hZ hZtr) (fun _ x => x.sample) := by
  intro j r ku kv
  have hf : Finset.univ.filter (fun x : DirTestRec des => x.sample = some (ku, kv)) =
      {.sampled ku kv} := by
    ext x; cases x <;> simp [DirTestRec.sample, DirTestRec.toSurv, SurvRec.sample]
  rw [hf, Finset.sum_singleton]
  simp [dirTestDevice, dirTestKraus, dirTestStepKraus, survKraus, survStepKraus,
    DirTestRec.toSurv, SurvRec.sample]

/-! #### Output-level refinement identities (for `LAppCounts`, `[H13]` (4)–(5)) -/

section SingleRefinement

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]

/-- Joint survivor-filter operator on `LC.OmegaOut` (applied after `recFinal`). -/
def survOut (des : Design (TC.Dat k)) (a : ℝ) (ℓ : SampleList) (mask : Fin P.L → Bool)
    (rs : Fin P.L → SurvRec des) : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
  envTensorOut P R fun j => survStepKraus des P.pattern a ℓ mask j (fun i => (rs i).sample) (rs j)

/-- Joint directional-test operator on `LC.OmegaOut` (applied after `devFinal` of `survDevice`). -/
def dirTestOut (des : Design (TC.Dat k)) (ℓ : SampleList) (Z : CMatrix (TC.Dat k))
    (rd : Fin P.L → DirTestRec des) : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
  envTensorOut P R fun j => dirTestStepKraus des P.pattern ℓ Z j (rd j)

/-- The survivor-projected output factors as `survOut` applied to `recFinal`. -/
theorem devFinal_surv_eq (des : Design (TC.Dat k)) (a : ℝ) (ℓ : SampleList)
    (mask : Fin P.L → Bool) (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (ψ : In × R → ℂ) (rs : Fin P.L → SurvRec des) :
    devFinal P (survDevice des P.pattern a ℓ mask) VA VB ψ rs =
      survOut P R des a ℓ mask rs *ᵥ recFinal P des VA VB ψ (fun j => (rs j).sample) := by
  rw [devFinal_eq, recFinal, devFinal_eq, Matrix.mulVec_mulVec]
  congr 1
  exact envTensorOut_mul P R
    (fun j => survStepKraus des P.pattern a ℓ mask j (fun i => (rs i).sample) (rs j))
    (fun j => regKraus des (rs j).sample)

/-- The test-projected output factors as `dirTestOut` applied to `devFinal` of `survDevice`. -/
theorem devFinal_dirTest_eq (des : Design (TC.Dat k)) (a : ℝ) (ℓ : SampleList)
    (mask : Fin P.L → Bool) {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef) (hZtr : Z.trace.re ≤ 1)
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (ψ : In × R → ℂ)
    (rd : Fin P.L → DirTestRec des) :
    devFinal P (dirTestDevice des P.pattern a ℓ mask hZ hZtr) VA VB ψ rd =
      dirTestOut P R des ℓ Z rd *ᵥ
        devFinal P (survDevice des P.pattern a ℓ mask) VA VB ψ (fun j => (rd j).toSurv) := by
  rw [devFinal_eq, devFinal_eq, Matrix.mulVec_mulVec]
  congr 1
  exact envTensorOut_mul P R
    (fun j => dirTestStepKraus des P.pattern ℓ Z j (rd j))
    (fun j => survKraus des P.pattern a ℓ mask j (fun i => (rd i).toSurv) (rd j).toSurv)

end SingleRefinement

/-! #### Conditional hit probabilities and directional / density-matrix count bounds (`[H11]` (1)–(5)) -/

section SingleBounds

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  (des : Design (TC.Dat k))
  (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
  (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)

/-- **Exact conditional hit probability for a fixed density matrix `Z`** (`[H11]` (1), (5)). -/
theorem density_prob_eq (a : ℝ) (ℓ : SampleList) (mask : Fin P.L → Bool)
    {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef) (hZtr : Z.trace.re ≤ 1)
    (i : Fin P.L) (r : Fin P.L → DirTestRec des) :
    let dev := dirTestDevice des P.pattern a ℓ mask hZ hZtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    let pair := envPairState P i (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i)
    let ρ_eff := match ℓ with
      | .uA => QIT.partialTraceB pair
      | .uB => QIT.partialTraceB pair
      | .v  => if P.pattern i then (QIT.partialTraceA pair)ᵀ else QIT.partialTraceA pair
    Q.condProb i {r' | r' i = .survHit} r =
      if mask i then
        (8 * Q.prefixMass i r)⁻¹ *
          (Z * (Ci des P.pattern a ℓ i (fun j => (r j).sample) * ρ_eff *
            Ci des P.pattern a ℓ i (fun j => (r j).sample))).trace.re
      else 0 := by
  intro dev Q pair ρ_eff
  rw [Records.condProb_next_eq, devLaw_prefixMass_succ P dev VA VB hA hB ψ hψ i r .survHit]
  by_cases hm : mask i = true
  · rw [if_pos hm]
    let s : SampleSeq P.L des := fun j => (r j).sample
    let C := Ci des P.pattern a ℓ i s
    let Ce := effWeight des P.pattern a ℓ i s
    let Ze := effTest P.pattern ℓ i Z
    have hCe_h : Ceᴴ = Ce := by
      unfold Ce effWeight; split_ifs
      · ext u v
        have := congrFun (congrFun (Ci_isHermitian des P.pattern a ℓ i s).eq v) u
        simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
      · exact (Ci_isHermitian des P.pattern a ℓ i s).eq
    have hZe_psd : Ze.PosSemidef := by
      unfold Ze effTest; split_ifs
      · exact LAppCountsDirAux.posSemidef_transpose hZ
      · exact hZ
    have hK_eq : dev.kraus i r .survHit =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
          ordPairOp (P.pattern i) (liftList ℓ (cfc Real.sqrt Ze * ((2⁻¹ : ℂ) • Ce))) := by
      change dirTestStepKraus des P.pattern ℓ Z i .survHit *
          (survStepKraus des P.pattern a ℓ mask i s .survive * regKraus des none) = _
      simp only [dirTestStepKraus, survStepKraus, hm, if_true]
      rw [ordPairOp_mul_regKraus_none, Matrix.mul_smul, ← ordPairOp_mul, ← liftList_mul]
    have hKK : (dev.kraus i r .survHit)ᴴ * dev.kraus i r .survHit =
        ((8⁻¹ : ℝ) : ℂ) • ordPairOp (P.pattern i) (liftList ℓ (Ce * Ze * Ce)) := by
      rw [hK_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ordPairOp_conjTranspose, liftList_conjTranspose, ← ordPairOp_mul, ← liftList_mul]
      have hsq2 : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hmid : (cfc Real.sqrt Ze * ((2⁻¹ : ℂ) • Ce))ᴴ *
          (cfc Real.sqrt Ze * ((2⁻¹ : ℂ) • Ce)) = ((4⁻¹ : ℝ) : ℂ) • (Ce * Ze * Ce) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hCe_h,
          (TC.cfc_sqrt_posSemidef Ze).isHermitian.eq, Matrix.mul_assoc, ← Matrix.mul_assoc (cfc Real.sqrt Ze),
          TC.cfc_sqrt_mul_self hZe_psd]
        have h2s : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
        rw [h2s, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]
        congr 1; norm_num
      have hlift_smul : ∀ (c : ℂ) (A : CMatrix (TC.Dat k)),
          liftList ℓ (c • A) = c • liftList ℓ A := by
        intro c A; cases ℓ <;> simp [liftList, Matrix.smul_kronecker, Matrix.kronecker_smul]
      rw [hsq2, hmid, hlift_smul, ordPairOp_smul, smul_smul]
      congr 1; norm_num
    rw [hKK, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      trace_ordPairOp_mul_regState]
    have hcyc4 : ∀ A : CMatrix (TC.Dat k),
        (C * Z * C * A).trace = (Z * (C * A * C)).trace := fun A =>
      calc (C * Z * C * A).trace
          = ((C * Z) * (C * A)).trace := by simp only [Matrix.mul_assoc]
        _ = ((C * A) * (C * Z)).trace := Matrix.trace_mul_comm _ _
        _ = ((C * A * C) * Z).trace := by simp only [Matrix.mul_assoc]
        _ = (Z * (C * A * C)).trace := Matrix.trace_mul_comm _ _
    have htr : (liftList ℓ (Ce * Ze * Ce) * pair).trace = (Z * (C * ρ_eff * C)).trace := by
      cases ℓ with
      | uA =>
        calc (liftList .uA (Ce * Ze * Ce) * pair).trace
            = ((Ce * Ze * Ce) * QIT.partialTraceB pair).trace :=
              LAppCountsDirAAux.trace_kronecker_one_right_mul_eq (Ce * Ze * Ce) pair
          _ = (Z * (C * ρ_eff * C)).trace := by
              simp only [Ce, Ze, effWeight, effTest, reduceCtorEq, false_and, if_false, ρ_eff]
              exact hcyc4 _
      | uB =>
        calc (liftList .uB (Ce * Ze * Ce) * pair).trace
            = ((Ce * Ze * Ce) * QIT.partialTraceB pair).trace :=
              LAppCountsDirAAux.trace_kronecker_one_right_mul_eq (Ce * Ze * Ce) pair
          _ = (Z * (C * ρ_eff * C)).trace := by
              simp only [Ce, Ze, effWeight, effTest, reduceCtorEq, false_and, if_false, ρ_eff]
              exact hcyc4 _
      | v =>
        have hstep := QIT.trace_kronecker_one_mul_eq_trace_mul_partialTraceA pair (Ce * Ze * Ce)
        change (liftList .v (Ce * Ze * Ce) * pair).trace = _ at hstep
        rw [hstep]
        by_cases hp : P.pattern i = true
        · simp only [Ce, Ze, effWeight, effTest, hp, and_self, if_true, ρ_eff]
          have hT3 : Cᵀ * Zᵀ * Cᵀ = (C * Z * C)ᵀ := by
            rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, Matrix.mul_assoc]
          calc (Cᵀ * Zᵀ * Cᵀ * QIT.partialTraceA pair).trace
              = ((C * Z * C)ᵀ * QIT.partialTraceA pair).trace := by rw [hT3]
            _ = (((C * Z * C)ᵀ * QIT.partialTraceA pair)ᵀ).trace :=
                (Matrix.trace_transpose _).symm
            _ = ((QIT.partialTraceA pair)ᵀ * (C * Z * C)).trace := by
                rw [Matrix.transpose_mul, Matrix.transpose_transpose]
            _ = (C * Z * C * (QIT.partialTraceA pair)ᵀ).trace := Matrix.trace_mul_comm _ _
            _ = (Z * (C * (QIT.partialTraceA pair)ᵀ * C)).trace := hcyc4 _
        · simp only [Ce, Ze, effWeight, effTest, hp, ρ_eff]
          exact hcyc4 _
    rw [htr, div_eq_inv_mul, ← mul_assoc, ← mul_inv, mul_comm (Q.prefixMass i r) 8]
  · rw [if_neg hm]
    have hK0 : dev.kraus i r .survHit = 0 := by
      simp [dev, dirTestDevice, dirTestKraus, survKraus, survStepKraus, DirTestRec.toSurv, hm]
    simp [hK0]

/-- **One-quarter comparison with the conditional shadow mean** (`sampling.tex` `app:counts`,
`[H11]` (1)–(2)). -/
theorem density_prob_eq_quarter_condExp (a : ℝ) (ℓ : SampleList) (mask : Fin P.L → Bool)
    (hmask : ∀ i, mask i = true → inList P.pattern ℓ i = true)
    {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef) (hZtr : Z.trace.re ≤ 1)
    (i : Fin P.L) (r : Fin P.L → DirTestRec des) :
    let dev := dirTestDevice des P.pattern a ℓ mask hZ hZtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    Q.condProb i {r' | r' i = .survHit} r =
      if mask i then
        4⁻¹ * Q.condExp i
          (fun r' => weightedTraceEst des P.pattern a ℓ Z i (fun j => (r' j).sample)) r
      else 0 := by
  intro dev Q
  have hprob := density_prob_eq P des VA VB hA hB ψ hψ a ℓ mask hZ hZtr i r
  have href := dirTestDevice_refinesSample des P.pattern a ℓ mask hZ hZtr
  have hce := condExp_weightedTraceEst_of_refinesSample P des dev (fun _ x => x.sample)
    VA VB hA hB ψ hψ href a ℓ Z i r
  dsimp only at hprob hce ⊢
  rw [hprob]
  by_cases hm : mask i = true
  · rw [if_pos hm, if_pos hm, hce, if_pos (hmask i hm)]
    have h8 : (8 * Q.prefixMass i r)⁻¹ = 4⁻¹ * (2 * Q.prefixMass i r)⁻¹ := by
      rw [show (8 : ℝ) * Q.prefixMass i r = 4 * (2 * Q.prefixMass i r) by ring, mul_inv]
    change (8 * Q.prefixMass i r)⁻¹ * _ = 4⁻¹ * ((2 * Q.prefixMass i r)⁻¹ * _)
    rw [h8, mul_assoc]
    rfl
  · rw [if_neg hm, if_neg hm]

/-- **`dir_prob_eq`** (plan §5.4, `[H11]` (1)): for a unit vector `z`, the conditional probability
that slot `i` is unsampled, survives `C_i / 2`, and passes `|z⟩⟨z|` equals
`(8 * prefixMass)⁻¹ * Re ⟨C_i z, ρ_eff (C_i z)⟩` when `mask i = true`, and `0` otherwise. -/
theorem dir_prob_eq (a : ℝ) (ℓ : SampleList) (mask : Fin P.L → Bool)
    {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1) (i : Fin P.L) (r : Fin P.L → DirTestRec des) :
    let hZ : (Matrix.vecMulVec z (star z)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star z
    let hZtr : (Matrix.vecMulVec z (star z)).trace.re ≤ 1 := by
      rw [Matrix.trace_vecMulVec, dotProduct_comm, hz, Complex.one_re]
    let dev := dirTestDevice des P.pattern a ℓ mask hZ hZtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    let pair := envPairState P i (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i)
    let ρ_eff := match ℓ with
      | .uA => QIT.partialTraceB pair
      | .uB => QIT.partialTraceB pair
      | .v  => if P.pattern i then (QIT.partialTraceA pair)ᵀ else QIT.partialTraceA pair
    Q.condProb i {r' | r' i = .survHit} r =
      if mask i then
        (8 * Q.prefixMass i r)⁻¹ *
          (star (Ci des P.pattern a ℓ i (fun j => (r j).sample) *ᵥ z) ⬝ᵥ
            (ρ_eff *ᵥ (Ci des P.pattern a ℓ i (fun j => (r j).sample) *ᵥ z))).re
      else 0 := by
  intro hZ hZtr dev Q pair ρ_eff
  have h := density_prob_eq P des VA VB hA hB ψ hψ a ℓ mask hZ hZtr i r
  dsimp only at h ⊢
  rw [h]
  by_cases hm : mask i = true
  · rw [if_pos hm, if_pos hm]
    congr 2
    rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm,
      Matrix.star_mulVec, (Ci_isHermitian des P.pattern a ℓ i (fun j => (r j).sample)).eq,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rw [if_neg hm, if_neg hm]

private theorem density_condExp_hit_le (a : ℝ) (ℓ : SampleList) (mask : Fin P.L → Bool)
    (hmask : ∀ i, mask i = true → inList P.pattern ℓ i = true)
    {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef) (hZtr : Z.trace.re ≤ 1)
    (i : Fin P.L) (r : Fin P.L → DirTestRec des) :
    let dev := dirTestDevice des P.pattern a ℓ mask hZ hZtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    Q.condExp i (fun r' => hitIndicator (r' i)) r ≤
      4⁻¹ * Q.condExp i
        (fun r' => weightedTraceEst des P.pattern a ℓ Z i (fun j => (r' j).sample)) r := by
  intro dev Q
  have hmar := hasSampleMarginal_of_refinesSample P des dev (fun _ x => x.sample) VA VB hA hB ψ hψ
    (dirTestDevice_refinesSample des P.pattern a ℓ mask hZ hZtr) ℓ
  have hprob : Q.condExp i (fun r' => hitIndicator (r' i)) r =
      Q.condProb i {r' | r' i = .survHit} r := by
    unfold Records.condProb; congr 1; funext r'; exact hitIndicator_eq_indicator i r'
  rw [hprob, density_prob_eq_quarter_condExp P des VA VB hA hB ψ hψ a ℓ mask hmask hZ hZtr i r]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by norm_num)
      (condExp_weightedTraceEst_nonneg des Q (fun _ x => x.sample) P.pattern a ℓ hmar hZ i r)

/-- **Predictable-budget tail for a fixed density matrix `Z`** (`[H11]` (3), (5)). -/
theorem density_budget_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (ℓ : SampleList) (mask : Fin P.L → Bool)
    (hmask : ∀ i, mask i = true → inList P.pattern ℓ i = true)
    {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef) (hZtr : Z.trace.re ≤ 1)
    {K u : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4) (hu : 1 ≤ u) :
    let dev := dirTestDevice des P.pattern HP.a ℓ mask hZ hZtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    Q.law.toOuterMeasure
        {r | (fun j => (r j).sample) ∈ Good des P.pattern HP.T₀ K ∧
          (1 / 4 : ℝ) * (2 / cs.lam + u) * HP.T₀ <
            ∑ i : Fin P.L, Q.condProb i {r' | r' i = .survHit} r} ≤
      ENNReal.ofReal (2 * Real.exp (-(u * HP.b / 102))) := by
  intro dev Q
  have hmar := hasSampleMarginal_of_refinesSample P des dev (fun _ x => x.sample) VA VB hA hB ψ hψ
    (dirTestDevice_refinesSample des P.pattern HP.a ℓ mask hZ hZtr) ℓ
  have hcard : (Finset.univ.filter fun j : Fin P.L => inList P.pattern ℓ j = true).card ≤
      2 * HP.m := (Finset.card_filter_le _ _).trans (by simpa using hL)
  refine (MeasureTheory.measure_mono ?_).trans
    (pred_budget_tail_of_le des Q (fun _ x => x.sample) P.pattern ℓ hmar HP hcard
      hZ hZtr hlam hKlam hu
      (density_condExp_hit_le P des VA VB hA hB ψ hψ HP.a ℓ mask hmask hZ hZtr))
  rintro r ⟨hgood, hlt⟩
  refine ⟨hgood, ?_⟩
  have hsum : (∑ i : Fin P.L, Q.condProb i {r' | r' i = .survHit} r) =
      ∑ i : Fin P.L, Q.condExp i (fun r' => hitIndicator (r' i)) r := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Records.condProb; congr 1; funext r'; exact (hitIndicator_eq_indicator i r').symm
  rwa [← hsum]

/-- **Count tail for a fixed density matrix `Z`** (`[H11]` (4)–(5)). -/
theorem density_count_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (ℓ : SampleList) (mask : Fin P.L → Bool)
    (hmask : ∀ i, mask i = true → inList P.pattern ℓ i = true)
    {Z : CMatrix (TC.Dat k)} (hZ : Z.PosSemidef) (hZtr : Z.trace.re ≤ 1)
    {K u : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4) (hu : 1 ≤ u) :
    let dev := dirTestDevice des P.pattern HP.a ℓ mask hZ hZtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    Q.law.toOuterMeasure
        {r | (fun j => (r j).sample) ∈ Good des P.pattern HP.T₀ K ∧
          (1 / 2 : ℝ) * (2 / cs.lam + u) * HP.T₀ < (hitCount r : ℝ)} ≤
      ENNReal.ofReal (3 * Real.exp (-(u * HP.b / 102))) := by
  intro dev Q
  have hmar := hasSampleMarginal_of_refinesSample P des dev (fun _ x => x.sample) VA VB hA hB ψ hψ
    (dirTestDevice_refinesSample des P.pattern HP.a ℓ mask hZ hZtr) ℓ
  have hcard : (Finset.univ.filter fun j : Fin P.L => inList P.pattern ℓ j = true).card ≤
      2 * HP.m := (Finset.card_filter_le _ _).trans (by simpa using hL)
  have hres := count_tail_of_le des Q (fun _ x => x.sample) P.pattern ℓ hmar HP hcard
    hZ hZtr hlam hKlam hu (fun i => hitIndicator_dependsUpTo i)
    (fun i r => hitIndicator_nonneg (r i)) (fun i r => hitIndicator_le_one (r i))
    (density_condExp_hit_le P des VA VB hA hB ψ hψ HP.a ℓ mask hmask hZ hZtr)
  simpa only [sum_hitIndicator_eq_hitCount] using hres

/-- **Directional predictable-budget tail** (`[H11]` (3)). -/
theorem dir_budget_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (ℓ : SampleList) (mask : Fin P.L → Bool)
    (hmask : ∀ i, mask i = true → inList P.pattern ℓ i = true)
    {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1)
    {K u : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4) (hu : 1 ≤ u) :
    let hZ : (Matrix.vecMulVec z (star z)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star z
    let hZtr : (Matrix.vecMulVec z (star z)).trace.re ≤ 1 := by
      rw [Matrix.trace_vecMulVec, dotProduct_comm, hz, Complex.one_re]
    let dev := dirTestDevice des P.pattern HP.a ℓ mask hZ hZtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    Q.law.toOuterMeasure
        {r | (fun j => (r j).sample) ∈ Good des P.pattern HP.T₀ K ∧
          (1 / 4 : ℝ) * (2 / cs.lam + u) * HP.T₀ <
            ∑ i : Fin P.L, Q.condProb i {r' | r' i = .survHit} r} ≤
      ENNReal.ofReal (2 * Real.exp (-(u * HP.b / 102))) :=
  density_budget_le P des VA VB hA hB ψ hψ HP hL ℓ mask hmask
    (Matrix.posSemidef_vecMulVec_self_star z)
    (by rw [Matrix.trace_vecMulVec, dotProduct_comm, hz, Complex.one_re]) hlam hKlam hu

/-- **`dir_count_le`** (plan §5.4, `[H11]`): for a fixed unit vector `z`, on
`Good des P.pattern HP.T₀ K`, the hit count exceeds `(1/2)(2/λ + u) T₀` with probability at most
`3 exp(-u b / 102)`. -/
theorem dir_count_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (ℓ : SampleList) (mask : Fin P.L → Bool)
    (hmask : ∀ i, mask i = true → inList P.pattern ℓ i = true)
    {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1)
    {K u : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4) (hu : 1 ≤ u) :
    let hZ : (Matrix.vecMulVec z (star z)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star z
    let hZtr : (Matrix.vecMulVec z (star z)).trace.re ≤ 1 := by
      rw [Matrix.trace_vecMulVec, dotProduct_comm, hz, Complex.one_re]
    let dev := dirTestDevice des P.pattern HP.a ℓ mask hZ hZtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    Q.law.toOuterMeasure
        {r | (fun j => (r j).sample) ∈ Good des P.pattern HP.T₀ K ∧
          (1 / 2 : ℝ) * (2 / cs.lam + u) * HP.T₀ < (hitCount r : ℝ)} ≤
      ENNReal.ofReal (3 * Real.exp (-(u * HP.b / 102))) :=
  density_count_le P des VA VB hA hB ψ hψ HP hL ℓ mask hmask
    (Matrix.posSemidef_vecMulVec_self_star z)
    (by rw [Matrix.trace_vecMulVec, dotProduct_comm, hz, Complex.one_re]) hlam hKlam hu

/-- `dir_count_le` specialized to a protocol satisfying `P.CountLE HP.m HP.ℓ`. -/
theorem dir_count_le_countLE {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (ℓ : SampleList) (mask : Fin P.L → Bool)
    (hmask : ∀ i, mask i = true → inList P.pattern ℓ i = true)
    {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1)
    {K u : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4) (hu : 1 ≤ u) :
    let hZ : (Matrix.vecMulVec z (star z)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star z
    let hZtr : (Matrix.vecMulVec z (star z)).trace.re ≤ 1 := by
      rw [Matrix.trace_vecMulVec, dotProduct_comm, hz, Complex.one_re]
    let dev := dirTestDevice des P.pattern HP.a ℓ mask hZ hZtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    Q.law.toOuterMeasure
        {r | (fun j => (r j).sample) ∈ Good des P.pattern HP.T₀ K ∧
          (1 / 2 : ℝ) * (2 / cs.lam + u) * HP.T₀ < (hitCount r : ℝ)} ≤
      ENNReal.ofReal (3 * Real.exp (-(u * HP.b / 102))) := by
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le
    omega
  exact dir_count_le P des VA VB hA hB ψ hψ HP hL ℓ mask hmask hz hlam hKlam hu

end SingleBounds

end SingleRegister

/-! ### Joint two-register test at one `A` call (`[H11]` (6)) -/

section JointTest

variable {k L : ℕ}

/-- Joint survivor-filter step Kraus operator at an `A` slot (`pat i = false`), applying
`(C_i^u / 2) ⊗ (C_i^v / 2)` on `(u_i, v_i)`. -/
def jointSurvStepKraus (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (i : Fin L) (s : SampleSeq L des) :
    SurvRec des → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))
  | .sampled _ _ => 1
  | .discard =>
      if pat i = false then
        let F := ((2⁻¹ : ℂ) • Cu des pat a i s) ⊗ₖ ((2⁻¹ : ℂ) • Cv des pat a i s)
        let F_fail := cfc Real.sqrt ((1 : CMatrix (TC.Dat k × TC.Dat k)) - Fᴴ * F)
        ordPairOp false F_fail + (1 - ordPairOp false 1)
      else 1
  | .survive =>
      if pat i = false then
        let F := ((2⁻¹ : ℂ) • Cu des pat a i s) ⊗ₖ ((2⁻¹ : ℂ) • Cv des pat a i s)
        ordPairOp false F
      else 0

/-- Full Kraus operator of the sample + joint `A`-slot survivor filter. -/
def jointSurvKraus (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) (i : Fin L)
    (r : Fin L → SurvRec des) (x : SurvRec des) :
    CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  jointSurvStepKraus des pat a i (fun j => (r j).sample) x * regKraus des x.sample

theorem jointSurvKraus_adapted (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (i : Fin L) :
    Records.DependsBefore i (fun r : Fin L → SurvRec des => jointSurvKraus des pat a i r) := by
  intro r r' h
  funext x
  have hCu : Cu des pat a i (fun j => (r j).sample) =
      Cu des pat a i (fun j => (r' j).sample) :=
    Cu_dependsBefore des pat a i _ _ fun j hj => congrArg SurvRec.sample (h j hj)
  have hCv : Cv des pat a i (fun j => (r j).sample) =
      Cv des pat a i (fun j => (r' j).sample) :=
    Cv_dependsBefore des pat a i _ _ fun j hj => congrArg SurvRec.sample (h j hj)
  cases x <;> simp [jointSurvKraus, jointSurvStepKraus, hCu, hCv]

/-- Completeness of the sample + joint `A`-slot survivor filter. -/
theorem jointSurvKraus_complete (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (i : Fin L) (r : Fin L → SurvRec des) :
    ∑ x : SurvRec des,
        (jointSurvKraus des pat a i r x)ᴴ * jointSurvKraus des pat a i r x = 1 := by
  rw [sum_survRec]
  have hnone : (jointSurvKraus des pat a i r .discard)ᴴ *
        jointSurvKraus des pat a i r .discard +
      (jointSurvKraus des pat a i r .survive)ᴴ *
        jointSurvKraus des pat a i r .survive =
      (regKraus des none)ᴴ * regKraus des none := by
    let K0 := regKraus des none
    let s : SampleSeq L des := fun j => (r j).sample
    have hstep :
        (jointSurvStepKraus des pat a i s .discard)ᴴ *
          jointSurvStepKraus des pat a i s .discard +
        (jointSurvStepKraus des pat a i s .survive)ᴴ *
          jointSurvStepKraus des pat a i s .survive = 1 := by
      unfold jointSurvStepKraus
      by_cases hp : pat i = false
      · rw [if_pos hp, if_pos hp]
        let Fu : CMatrix (TC.Dat k) := (2⁻¹ : ℂ) • Cu des pat a i s
        let Fv : CMatrix (TC.Dat k) := (2⁻¹ : ℂ) • Cv des pat a i s
        have hAu : Fuᴴ * Fu ≤ 1 :=
          LAppCountsDirAux.half_conjTranspose_mul_le_one
            (Cu_posDef des pat a i s).posSemidef (Ci_le_two des pat a (uList (pat i)) i s)
        have hAv : Fvᴴ * Fv ≤ 1 :=
          LAppCountsDirAux.half_conjTranspose_mul_le_one
            (Cv_posDef des pat a i s).posSemidef (Ci_le_two des pat a .v i s)
        have hF : (Fu ⊗ₖ Fv)ᴴ * (Fu ⊗ₖ Fv) ≤ 1 := by
          rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.le_iff]
          have hdecomp : (1 : CMatrix (TC.Dat k × TC.Dat k)) - (Fuᴴ * Fu) ⊗ₖ (Fvᴴ * Fv) =
              ((1 : CMatrix (TC.Dat k)) - Fuᴴ * Fu) ⊗ₖ (1 : CMatrix (TC.Dat k)) +
              (Fuᴴ * Fu) ⊗ₖ ((1 : CMatrix (TC.Dat k)) - Fvᴴ * Fv) := by
            rw [LAppCountsDirAux.sub_kronecker, LAppCountsDirAux.kronecker_sub,
              Matrix.one_kronecker_one]
            abel
          rw [hdecomp]
          exact ((Matrix.le_iff.1 hAu).kronecker Matrix.PosSemidef.one).add
            ((Matrix.posSemidef_conjTranspose_mul_self Fu).kronecker (Matrix.le_iff.1 hAv))
        exact ordPairSurv_complete false hF
      · simp [hp]
    calc (jointSurvStepKraus des pat a i s .discard * K0)ᴴ *
            (jointSurvStepKraus des pat a i s .discard * K0) +
          (jointSurvStepKraus des pat a i s .survive * K0)ᴴ *
            (jointSurvStepKraus des pat a i s .survive * K0)
        = K0ᴴ * (((jointSurvStepKraus des pat a i s .discard)ᴴ *
            jointSurvStepKraus des pat a i s .discard +
          (jointSurvStepKraus des pat a i s .survive)ᴴ *
            jointSurvStepKraus des pat a i s .survive) * K0) := by
          simp only [Matrix.conjTranspose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      _ = K0ᴴ * K0 := by rw [hstep, Matrix.one_mul]
  rw [add_assoc, hnone]
  have hsamp : ∀ ku kv : Fin des.K,
      (jointSurvKraus des pat a i r (.sampled ku kv))ᴴ *
        jointSurvKraus des pat a i r (.sampled ku kv) =
      (regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv)) := fun _ _ => by
    simp [jointSurvKraus, jointSurvStepKraus, SurvRec.sample]
  simp_rw [hsamp]
  rw [← LAppCountsDirAux.sum_sampleRec des (fun x => (regKraus des x)ᴴ * regKraus des x)]
  exact regKraus_complete des

/-- **The joint `A`-slot survivor device**. -/
def jointSurvDevice (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) :
    RecDevice L (LC.Lab2 k ⊕ LC.Lab2 k) (fun _ => SurvRec des) where
  kraus := jointSurvKraus des pat a
  adapted := jointSurvKraus_adapted des pat a
  complete := jointSurvKraus_complete des pat a
  nonempty := fun _ => ⟨.discard⟩

/-- Joint test step Kraus operator on `(u_i, v_i)` at `A` slots (acting AFTER `jointSurvDevice`). -/
def jointTestStepKraus (des : Design (TC.Dat k)) (M : CMatrix (TC.Dat k × TC.Dat k)) :
    DirTestRec des → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))
  | .sampled _ _ => 1
  | .discard => 1
  | .survMiss => ordPairOp false (cfc Real.sqrt (1 - M))
  | .survHit => ordPairOp false (cfc Real.sqrt M)

theorem jointTestStepKraus_vecMulVec_hit (des : Design (TC.Dat k))
    {ζ : TC.Dat k × TC.Dat k → ℂ} (hζ : star ζ ⬝ᵥ ζ = 1) :
    jointTestStepKraus des (Matrix.vecMulVec ζ (star ζ)) .survHit =
      ordPairOp false (Matrix.vecMulVec ζ (star ζ)) := by
  simp only [jointTestStepKraus, cfc_sqrt_vecMulVec hζ]

theorem jointTestStepKraus_vecMulVec_miss (des : Design (TC.Dat k))
    {ζ : TC.Dat k × TC.Dat k → ℂ} (hζ : star ζ ⬝ᵥ ζ = 1) :
    jointTestStepKraus des (Matrix.vecMulVec ζ (star ζ)) .survMiss =
      ordPairOp false (1 - Matrix.vecMulVec ζ (star ζ)) := by
  simp only [jointTestStepKraus, cfc_sqrt_one_sub_vecMulVec hζ]

/-- Full Kraus operator of the sample + joint `A`-slot survivor filter + joint test `M`. -/
def jointTestKraus (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (M : CMatrix (TC.Dat k × TC.Dat k)) (i : Fin L) (r : Fin L → DirTestRec des)
    (x : DirTestRec des) : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  jointTestStepKraus des M x *
    jointSurvKraus des pat a i (fun j => (r j).toSurv) x.toSurv

theorem jointTestKraus_adapted (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (M : CMatrix (TC.Dat k × TC.Dat k)) (i : Fin L) :
    Records.DependsBefore i
      (fun r : Fin L → DirTestRec des => jointTestKraus des pat a M i r) := by
  intro r r' h
  funext x
  have hs := jointSurvKraus_adapted des pat a i (fun j => (r j).toSurv) (fun j => (r' j).toSurv)
    (fun j hj => congrArg DirTestRec.toSurv (h j hj))
  simp only [jointTestKraus, hs]

theorem jointTestKraus_complete (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    {M : CMatrix (TC.Dat k × TC.Dat k)} (hM : M.PosSemidef) (hMtr : M.trace.re ≤ 1)
    (i : Fin L) (r : Fin L → DirTestRec des) :
    ∑ x : DirTestRec des,
        (jointTestKraus des pat a M i r x)ᴴ * jointTestKraus des pat a M i r x = 1 := by
  have htest :
      (jointTestStepKraus des M .survMiss)ᴴ * jointTestStepKraus des M .survMiss +
        (jointTestStepKraus des M .survHit)ᴴ * jointTestStepKraus des M .survHit =
      ordPairOp false 1 := by
    simp only [jointTestStepKraus, ordPairOp_conjTranspose, ← ordPairOp_mul, ← ordPairOp_add,
      cfc_sqrt_test_complete hM hMtr]
  have hS : ordPairOp false 1 *
      jointSurvKraus des pat a i (fun j => (r j).toSurv) .survive =
      jointSurvKraus des pat a i (fun j => (r j).toSurv) .survive := by
    simp only [jointSurvKraus, jointSurvStepKraus]
    split_ifs
    · rw [← Matrix.mul_assoc, ordPairOp_one_mul]
    · simp
  let S := jointSurvKraus des pat a i (fun j => (r j).toSurv) .survive
  let A := jointTestStepKraus des M .survMiss
  let B := jointTestStepKraus des M .survHit
  have hcomb : (A * S)ᴴ * (A * S) + (B * S)ᴴ * (B * S) = Sᴴ * S := by
    calc (A * S)ᴴ * (A * S) + (B * S)ᴴ * (B * S)
        = Sᴴ * ((Aᴴ * A + Bᴴ * B) * S) := by
          simp only [Matrix.conjTranspose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      _ = Sᴴ * (ordPairOp false 1 * S) := by rw [htest]
      _ = Sᴴ * S := by rw [hS]
  rw [sum_dirTestRec, ← jointSurvKraus_complete des pat a i (fun j => (r j).toSurv), sum_survRec]
  simp only [jointTestKraus, DirTestRec.toSurv]
  have h1 : ∀ ku kv, jointTestStepKraus des M (.sampled ku kv) = 1 := fun _ _ => rfl
  have h2 : jointTestStepKraus des M .discard = 1 := rfl
  simp only [h1, h2, Matrix.one_mul]
  rw [add_assoc]
  exact congrArg (_ + ·) hcomb

/-- **The joint `A`-slot test device** (`[H11]` (6)). -/
def jointTestDevice (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    {M : CMatrix (TC.Dat k × TC.Dat k)} (hM : M.PosSemidef) (hMtr : M.trace.re ≤ 1) :
    RecDevice L (LC.Lab2 k ⊕ LC.Lab2 k) (fun _ => DirTestRec des) where
  kraus := jointTestKraus des pat a M
  adapted := jointTestKraus_adapted des pat a M
  complete := jointTestKraus_complete des pat a hM hMtr
  nonempty := fun _ => ⟨.discard⟩

theorem jointTestDevice_refinesSample (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    {M : CMatrix (TC.Dat k × TC.Dat k)} (hM : M.PosSemidef) (hMtr : M.trace.re ≤ 1) :
    RefinesSample des (jointTestDevice des pat a hM hMtr) (fun _ x => x.sample) := by
  intro j r ku kv
  have hf : Finset.univ.filter (fun x : DirTestRec des => x.sample = some (ku, kv)) =
      {.sampled ku kv} := by
    ext x; cases x <;> simp [DirTestRec.sample, DirTestRec.toSurv, SurvRec.sample]
  rw [hf, Finset.sum_singleton]
  simp [jointTestDevice, jointTestKraus, jointTestStepKraus, jointSurvKraus, jointSurvStepKraus,
    DirTestRec.toSurv, SurvRec.sample]

/-- Joint test operator on `LC.OmegaOut` (applied after `devFinal` of `jointSurvDevice`). -/
def jointTestOut {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (des : Design (TC.Dat k)) (M : CMatrix (TC.Dat k × TC.Dat k))
    (rd : Fin P.L → DirTestRec des) : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
  envTensorOut P R fun j => jointTestStepKraus des M (rd j)

/-- Output factorization of `jointTestDevice` through `jointSurvDevice`. -/
theorem devFinal_jointTest_eq {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (des : Design (TC.Dat k)) (a : ℝ)
    {M : CMatrix (TC.Dat k × TC.Dat k)} (hM : M.PosSemidef) (hMtr : M.trace.re ≤ 1)
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (ψ : In × R → ℂ)
    (rd : Fin P.L → DirTestRec des) :
    devFinal P (jointTestDevice des P.pattern a hM hMtr) VA VB ψ rd =
      jointTestOut P R des M rd *ᵥ
        devFinal P (jointSurvDevice des P.pattern a) VA VB ψ (fun j => (rd j).toSurv) := by
  rw [devFinal_eq, devFinal_eq, Matrix.mulVec_mulVec]
  congr 1
  exact envTensorOut_mul P R
    (fun j => jointTestStepKraus des M (rd j))
    (fun j => jointSurvKraus des P.pattern a j (fun i => (rd i).toSurv) (rd j).toSurv)

/-- **Core matrix inequality for the joint test at `A`** (`sampling.tex` `app:counts`, `[H11]` (6)):
for `pair = (1/n)((1 - p) ρ ⊗ 1 + 1 ⊗ σ)` (`p ≤ 1`, `ρ, σ ⪰ 0`), weights `0 ⪯ Cu, Cv ⪯ 2 I`, and
`M ⪰ 0` with reduced densities `Z₁ = Tr_v M`, `Z₂ = Tr_u M`:
`Re Tr(((Cu ⊗ Cv) M (Cu ⊗ Cv)) pair) ≤ (4 / n) [Re Tr(Z₁ Cu (Tr_v pair) Cu) + Re Tr(Z₂ Cv (Tr_u pair) Cv)]`. -/
theorem joint_state_bound {p : ℝ} (hp : p ≤ 1)
    {ρ σ Cu Cv : CMatrix (TC.Dat k)} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hCu : Cu.PosSemidef) (hCu2 : Cu ≤ ((2 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)))
    (hCv : Cv.PosSemidef) (hCv2 : Cv ≤ ((2 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)))
    {M : CMatrix (TC.Dat k × TC.Dat k)} (hM : M.PosSemidef) :
    let pair : CMatrix (TC.Dat k × TC.Dat k) :=
      ((2 ^ k : ℝ) : ℂ)⁻¹ •
        (((1 - p : ℝ) : ℂ) • (ρ ⊗ₖ (1 : CMatrix (TC.Dat k))) +
          (1 : CMatrix (TC.Dat k)) ⊗ₖ σ)
    (((Cu ⊗ₖ Cv) * M * (Cu ⊗ₖ Cv)) * pair).trace.re ≤
      (4 / (2 : ℝ) ^ k) *
        ((QIT.partialTraceB M * (Cu * QIT.partialTraceB pair * Cu)).trace.re +
         (QIT.partialTraceA M * (Cv * QIT.partialTraceA pair * Cv)).trace.re) := by
  intro pair
  have h1p : 0 ≤ 1 - p := sub_nonneg.2 hp
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k_ne : ((2 : ℝ) ^ k : ℂ) ≠ 0 := by exact_mod_cast h2k_pos.ne'
  have hCu_sq : Cu * Cu ≤ ((4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
    simpa [show (2 : ℝ) * 2 = 4 by norm_num] using
      mul_le_smul_one_of_commute (by norm_num : (0 : ℝ) ≤ 2) hCu2 hCu.nonneg hCu2 (Commute.refl Cu)
  have hCv_sq : Cv * Cv ≤ ((4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
    simpa [show (2 : ℝ) * 2 = 4 by norm_num] using
      mul_le_smul_one_of_commute (by norm_num : (0 : ℝ) ≤ 2) hCv2 hCv.nonneg hCv2 (Commute.refl Cv)
  have htr1 : (1 : CMatrix (TC.Dat k)).trace = ((2 : ℝ) ^ k : ℂ) := by
    rw [Matrix.trace_one, LC.card_bits]; push_cast; rfl
  have hptB : ((1 - p : ℝ) : ℂ) • ρ ≤ QIT.partialTraceB pair := by
    have hcalc : QIT.partialTraceB pair =
        ((1 - p : ℝ) : ℂ) • ρ + (((2 ^ k : ℝ) : ℂ)⁻¹ * σ.trace) • (1 : CMatrix (TC.Dat k)) := by
      simp only [pair, QIT.partialTraceB_smul, QIT.partialTraceB_add]
      rw [show QIT.partialTraceB (ρ ⊗ₖ (1 : CMatrix (TC.Dat k))) =
            QIT.matrixScale (1 : CMatrix (TC.Dat k)).trace ρ from
          QIT.partialTraceB_kronecker ρ 1,
        show QIT.partialTraceB ((1 : CMatrix (TC.Dat k)) ⊗ₖ σ) =
            QIT.matrixScale σ.trace (1 : CMatrix (TC.Dat k)) from
          QIT.partialTraceB_kronecker 1 σ, htr1]
      change ((2 ^ k : ℝ) : ℂ)⁻¹ • (((1 - p : ℝ) : ℂ) • (((2 : ℝ) ^ k : ℂ) • ρ) +
        σ.trace • (1 : CMatrix (TC.Dat k))) = _
      rw [smul_add, smul_smul, smul_smul, smul_smul]
      congr 1
      have hcancel : ((2 ^ k : ℝ) : ℂ)⁻¹ * (((1 - p : ℝ) : ℂ) * ((2 : ℝ) ^ k : ℂ)) =
          ((1 - p : ℝ) : ℂ) := by
        rw [← mul_assoc, mul_comm _ ((1 - p : ℝ) : ℂ), mul_assoc]
        have hcast : ((2 ^ k : ℝ) : ℂ) = ((2 : ℝ) ^ k : ℂ) := by push_cast; rfl
        rw [hcast, inv_mul_cancel₀ h2k_ne, mul_one]
      rw [mul_assoc, hcancel]
    rw [hcalc, Matrix.le_iff, add_sub_cancel_left]
    refine Matrix.PosSemidef.one.smul (mul_nonneg ?_ hσ.trace_nonneg)
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.2 (inv_nonneg.2 h2k_pos.le)
  have hptA : σ ≤ QIT.partialTraceA pair := by
    have hcalc : QIT.partialTraceA pair =
        (((2 ^ k : ℝ) : ℂ)⁻¹ * (((1 - p : ℝ) : ℂ) * ρ.trace)) • (1 : CMatrix (TC.Dat k)) + σ := by
      simp only [pair, QIT.partialTraceA_smul, QIT.partialTraceA_add]
      rw [show QIT.partialTraceA (ρ ⊗ₖ (1 : CMatrix (TC.Dat k))) =
            QIT.matrixScale ρ.trace (1 : CMatrix (TC.Dat k)) from
          QIT.partialTraceA_kronecker ρ 1,
        show QIT.partialTraceA ((1 : CMatrix (TC.Dat k)) ⊗ₖ σ) =
            QIT.matrixScale (1 : CMatrix (TC.Dat k)).trace σ from
          QIT.partialTraceA_kronecker 1 σ, htr1]
      change ((2 ^ k : ℝ) : ℂ)⁻¹ • (((1 - p : ℝ) : ℂ) • (ρ.trace • (1 : CMatrix (TC.Dat k))) +
        ((2 : ℝ) ^ k : ℂ) • σ) = _
      rw [smul_add, smul_smul, smul_smul, smul_smul]
      have hcast : ((2 ^ k : ℝ) : ℂ) = ((2 : ℝ) ^ k : ℂ) := by push_cast; rfl
      refine congrArg₂ (· + ·) (by rw [mul_assoc]) (by rw [hcast, inv_mul_cancel₀ h2k_ne, one_smul])
    rw [hcalc, Matrix.le_iff, add_sub_cancel_right]
    refine Matrix.PosSemidef.one.smul
      (mul_nonneg ?_ (mul_nonneg (Complex.zero_le_real.2 h1p) hρ.trace_nonneg))
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.2 (inv_nonneg.2 h2k_pos.le)
  have hCuρ : ((1 - p : ℝ) : ℂ) • (Cu * ρ * Cu) ≤ Cu * QIT.partialTraceB pair * Cu := by
    have h := TC.conjTranspose_mul_mul_le hptB Cu
    rwa [hCu.isHermitian.eq, Matrix.mul_smul, Matrix.smul_mul] at h
  have hCvσ : Cv * σ * Cv ≤ Cv * QIT.partialTraceA pair * Cv := by
    have h := TC.conjTranspose_mul_mul_le hptA Cv
    rwa [hCv.isHermitian.eq] at h
  have hCuρ_psd : (((1 - p : ℝ) : ℂ) • (Cu * ρ * Cu)).PosSemidef := by
    have h := hρ.mul_mul_conjTranspose_same Cu
    rw [hCu.isHermitian.eq] at h
    exact h.smul (Complex.zero_le_real.2 h1p)
  have hCvσ_psd : (Cv * σ * Cv).PosSemidef := by
    have h := hσ.mul_mul_conjTranspose_same Cv
    rwa [hCv.isHermitian.eq] at h
  have hT1 : ((1 - p : ℝ) : ℂ) • ((Cu * ρ * Cu) ⊗ₖ (Cv * Cv)) ≤
      ((4 : ℝ) : ℂ) • ((Cu * QIT.partialTraceB pair * Cu) ⊗ₖ (1 : CMatrix (TC.Dat k))) := by
    calc ((1 - p : ℝ) : ℂ) • ((Cu * ρ * Cu) ⊗ₖ (Cv * Cv))
        = (((1 - p : ℝ) : ℂ) • (Cu * ρ * Cu)) ⊗ₖ (Cv * Cv) :=
          (Matrix.smul_kronecker _ _ _).symm
      _ ≤ (((1 - p : ℝ) : ℂ) • (Cu * ρ * Cu)) ⊗ₖ (((4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k))) :=
          LAppCountsDirAux.kronecker_le_kronecker_right hCuρ_psd hCv_sq
      _ = ((4 : ℝ) : ℂ) • ((((1 - p : ℝ) : ℂ) • (Cu * ρ * Cu)) ⊗ₖ (1 : CMatrix (TC.Dat k))) :=
          Matrix.kronecker_smul _ _ _
      _ ≤ ((4 : ℝ) : ℂ) • ((Cu * QIT.partialTraceB pair * Cu) ⊗ₖ (1 : CMatrix (TC.Dat k))) :=
          QIT.cMatrix_ofReal_smul_le_smul (by norm_num)
            (LAppCountsDirAux.kronecker_le_kronecker_left hCuρ Matrix.PosSemidef.one)
  have hT2 : (Cu * Cu) ⊗ₖ (Cv * σ * Cv) ≤
      ((4 : ℝ) : ℂ) • ((1 : CMatrix (TC.Dat k)) ⊗ₖ (Cv * QIT.partialTraceA pair * Cv)) := by
    calc (Cu * Cu) ⊗ₖ (Cv * σ * Cv)
        ≤ (((4 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k))) ⊗ₖ (Cv * σ * Cv) :=
          LAppCountsDirAux.kronecker_le_kronecker_left hCu_sq hCvσ_psd
      _ = ((4 : ℝ) : ℂ) • ((1 : CMatrix (TC.Dat k)) ⊗ₖ (Cv * σ * Cv)) :=
          Matrix.smul_kronecker _ _ _
      _ ≤ ((4 : ℝ) : ℂ) • ((1 : CMatrix (TC.Dat k)) ⊗ₖ (Cv * QIT.partialTraceA pair * Cv)) :=
          QIT.cMatrix_ofReal_smul_le_smul (by norm_num)
            (LAppCountsDirAux.kronecker_le_kronecker_right Matrix.PosSemidef.one hCvσ)
  have hmain : (Cu ⊗ₖ Cv) * pair * (Cu ⊗ₖ Cv) ≤
      ((4 / (2 : ℝ) ^ k : ℝ) : ℂ) •
        ((Cu * QIT.partialTraceB pair * Cu) ⊗ₖ (1 : CMatrix (TC.Dat k)) +
         (1 : CMatrix (TC.Dat k)) ⊗ₖ (Cv * QIT.partialTraceA pair * Cv)) := by
    have hexp : (Cu ⊗ₖ Cv) * pair * (Cu ⊗ₖ Cv) =
        ((2 ^ k : ℝ) : ℂ)⁻¹ •
          (((1 - p : ℝ) : ℂ) • ((Cu * ρ * Cu) ⊗ₖ (Cv * Cv)) +
           (Cu * Cu) ⊗ₖ (Cv * σ * Cv)) := by
      simp only [pair, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hexp]
    have hadd := QIT.cMatrix_ofReal_smul_le_smul (inv_nonneg.2 h2k_pos.le) (add_le_add hT1 hT2)
    rw [Complex.ofReal_inv] at hadd
    refine hadd.trans_eq ?_
    rw [← smul_add, smul_smul]
    congr 1; push_cast; ring
  have hcyc : (((Cu ⊗ₖ Cv) * M * (Cu ⊗ₖ Cv)) * pair).trace =
      (M * ((Cu ⊗ₖ Cv) * pair * (Cu ⊗ₖ Cv))).trace := by
    calc (((Cu ⊗ₖ Cv) * M * (Cu ⊗ₖ Cv)) * pair).trace
        = ((Cu ⊗ₖ Cv) * (M * ((Cu ⊗ₖ Cv) * pair))).trace := by simp only [Matrix.mul_assoc]
      _ = ((M * ((Cu ⊗ₖ Cv) * pair)) * (Cu ⊗ₖ Cv)).trace := Matrix.trace_mul_comm _ _
      _ = (M * ((Cu ⊗ₖ Cv) * pair * (Cu ⊗ₖ Cv))).trace := by simp only [Matrix.mul_assoc]
  rw [hcyc]
  refine (TC.re_trace_mul_le hM hmain).trans_eq ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.mul_add,
    Matrix.trace_add, Complex.add_re]
  congr 1
  congr 1
  · rw [Matrix.trace_mul_comm M]
    exact congrArg Complex.re
      ((LAppCountsDirAAux.trace_kronecker_one_right_mul_eq (Cu * QIT.partialTraceB pair * Cu) M).trans
        (Matrix.trace_mul_comm _ _))
  · rw [Matrix.trace_mul_comm M]
    exact congrArg Complex.re
      ((QIT.trace_kronecker_one_mul_eq_trace_mul_partialTraceA M
          (Cv * QIT.partialTraceA pair * Cv)).trans
        (Matrix.trace_mul_comm _ _))

section JointBounds

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  (des : Design (TC.Dat k)) (S : TC.Sectors k D)
  {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : LC.PIdx k) (θ : LC.Theta2 k)
  (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hB : VBᴴ * VB = 1)
  (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)

/-- Exact conditional hit probability of `jointTestDevice` at slot `i`. -/
theorem joint_prob_eq (a : ℝ) {M : CMatrix (TC.Dat k × TC.Dat k)} (hM : M.PosSemidef)
    (hMtr : M.trace.re ≤ 1) (i : Fin P.L) (r : Fin P.L → DirTestRec des) :
    let VA := LC.boxA2 S p 0 H Y θ
    let hA := LC.boxA2_iso S hp ⟨by norm_num, by norm_num⟩ H Y θ
    let dev := jointTestDevice des P.pattern a hM hMtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    let pair := envPairState P i (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i)
    let Cu_i := Cu des P.pattern a i (fun j => (r j).sample)
    let Cv_i := Cv des P.pattern a i (fun j => (r j).sample)
    Q.condProb i {r' | r' i = .survHit} r =
      if P.pattern i = false then
        (32 * Q.prefixMass i r)⁻¹ * (((Cu_i ⊗ₖ Cv_i) * M * (Cu_i ⊗ₖ Cv_i)) * pair).trace.re
      else 0 := by
  intro VA hA dev Q pair Cu_i Cv_i
  rw [Records.condProb_next_eq, devLaw_prefixMass_succ P dev VA VB hA hB ψ hψ i r .survHit]
  by_cases hp_eq : P.pattern i = false
  · rw [if_pos hp_eq]
    let s : SampleSeq P.L des := fun j => (r j).sample
    have hK_eq : dev.kraus i r .survHit =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
          ordPairOp false (cfc Real.sqrt M * (((4⁻¹ : ℝ) : ℂ) • (Cu_i ⊗ₖ Cv_i))) := by
      change jointTestStepKraus des M .survHit *
          (jointSurvStepKraus des P.pattern a i s .survive * regKraus des none) = _
      simp only [jointTestStepKraus, jointSurvStepKraus, hp_eq, if_true]
      rw [ordPairOp_mul_regKraus_none, Matrix.mul_smul, ← ordPairOp_mul]
      congr 2
      rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
      congr 1; norm_num
      rfl
    have hKK : (dev.kraus i r .survHit)ᴴ * dev.kraus i r .survHit =
        ((32⁻¹ : ℝ) : ℂ) • ordPairOp false ((Cu_i ⊗ₖ Cv_i) * M * (Cu_i ⊗ₖ Cv_i)) := by
      rw [hK_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ordPairOp_conjTranspose, ← ordPairOp_mul]
      have hsq2 : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hCh : (Cu_i ⊗ₖ Cv_i)ᴴ = Cu_i ⊗ₖ Cv_i := by
        rw [Matrix.conjTranspose_kronecker, (Cu_posDef des P.pattern a i s).isHermitian.eq,
          (Cv_posDef des P.pattern a i s).isHermitian.eq]
      have hmid : (cfc Real.sqrt M * (((4⁻¹ : ℝ) : ℂ) • (Cu_i ⊗ₖ Cv_i)))ᴴ *
          (cfc Real.sqrt M * (((4⁻¹ : ℝ) : ℂ) • (Cu_i ⊗ₖ Cv_i))) =
          ((16⁻¹ : ℝ) : ℂ) • ((Cu_i ⊗ₖ Cv_i) * M * (Cu_i ⊗ₖ Cv_i)) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hCh,
          (TC.cfc_sqrt_posSemidef M).isHermitian.eq, Matrix.mul_assoc,
          ← Matrix.mul_assoc (cfc Real.sqrt M), TC.cfc_sqrt_mul_self hM]
        have h4s : star ((4⁻¹ : ℝ) : ℂ) = ((4⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
        rw [h4s, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]
        congr 1; norm_num
      rw [hsq2, hmid, ordPairOp_smul, smul_smul]
      congr 1; norm_num
    rw [hKK, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have htr := trace_ordPairOp_mul_regState P i ((Cu_i ⊗ₖ Cv_i) * M * (Cu_i ⊗ₖ Cv_i))
      (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i)
    rw [hp_eq] at htr
    rw [htr, div_eq_inv_mul, ← mul_assoc, ← mul_inv, mul_comm (Q.prefixMass i r) 32]
  · rw [if_neg hp_eq]
    have hK0 : dev.kraus i r .survHit = 0 := by
      simp [dev, jointTestDevice, jointTestKraus, jointSurvKraus, jointSurvStepKraus,
        DirTestRec.toSurv, hp_eq]
    simp [hK0]

/-- **Conditional hit bound with `1/n` gain at `A`** (`sampling.tex` `app:counts`, `[H11]` (6)). -/
theorem joint_prob_le (a : ℝ) {M : CMatrix (TC.Dat k × TC.Dat k)} (hM : M.PosSemidef)
    (hMtr : M.trace.re ≤ 1) (i : Fin P.L) (r : Fin P.L → DirTestRec des) :
    let VA := LC.boxA2 S p 0 H Y θ
    let hA := LC.boxA2_iso S hp ⟨by norm_num, by norm_num⟩ H Y θ
    let dev := jointTestDevice des P.pattern a hM hMtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    Q.condProb i {r' | r' i = .survHit} r ≤
      (4 * (2 : ℝ) ^ k)⁻¹ *
        (Q.condExp i (fun r' =>
            weightedTraceEst des P.pattern a .uA (QIT.partialTraceB M) i (fun j => (r' j).sample)) r +
         Q.condExp i (fun r' =>
            weightedTraceEst des P.pattern a .v (QIT.partialTraceA M) i (fun j => (r' j).sample)) r) := by
  intro VA hA dev Q
  have href := jointTestDevice_refinesSample des P.pattern a hM hMtr
  rw [joint_prob_eq P des S hp H Y θ VB hB ψ hψ a hM hMtr i r]
  by_cases hp_eq : P.pattern i = false
  · rw [if_pos hp_eq]
    have hblank : ∀ ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k), ω.2.2 i ≠ none →
        devHistory P dev VA VB ψ r i ω = 0 :=
      fun _ hω => devHistory_blank P dev VA VB ψ r le_rfl hω
    let pair := envPairState P i (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i)
    have hpair_eq := conditional_env_state_A P S hp.2 H Y θ VB hp_eq hblank
    let s : SampleSeq P.L des := fun j => (r j).sample
    have hsb := joint_state_bound hp.2
      (pathState_posSemidef P S .zero (fun _ => 1) (devHistory P dev VA VB ψ r i))
      (pathState_posSemidef P S .one (fun _ => 1) (devHistory P dev VA VB ψ r i))
      (Cu_posDef des P.pattern a i s).posSemidef
      (Ci_le_two des P.pattern a (uList (P.pattern i)) i s)
      (Cv_posDef des P.pattern a i s).posSemidef
      (Ci_le_two des P.pattern a .v i s) hM
    dsimp only at hsb
    rw [← hpair_eq] at hsb
    have hpm_nn : 0 ≤ (32 * Q.prefixMass i r)⁻¹ :=
      inv_nonneg.2 (mul_nonneg (by norm_num) (Q.prefixMass_nonneg i r))
    have hce1 := condExp_weightedTraceEst_of_refinesSample P des dev (fun _ x => x.sample)
      VA VB hA hB ψ hψ href a .uA (QIT.partialTraceB M) i r
    have hce2 := condExp_weightedTraceEst_of_refinesSample P des dev (fun _ x => x.sample)
      VA VB hA hB ψ hψ href a .v (QIT.partialTraceA M) i r
    have hin1 : inList P.pattern .uA i = true := by simp [inList, hp_eq]
    have hin2 : inList P.pattern .v i = true := rfl
    rw [if_pos hin1] at hce1
    rw [if_pos hin2] at hce2
    dsimp only at hce1 hce2
    rw [hce1, hce2, hp_eq]
    simp only [Bool.false_eq_true, if_false]
    have hCu_eq : Ci des P.pattern a .uA i s = Cu des P.pattern a i s := by
      simp [Cu, uList, hp_eq]
    have hCv_eq : Ci des P.pattern a .v i s = Cv des P.pattern a i s := rfl
    rw [hCu_eq, hCv_eq]
    calc (32 * Q.prefixMass i r)⁻¹ *
            (((Cu des P.pattern a i s ⊗ₖ Cv des P.pattern a i s) * M *
              (Cu des P.pattern a i s ⊗ₖ Cv des P.pattern a i s)) * pair).trace.re
        ≤ (32 * Q.prefixMass i r)⁻¹ * ((4 / (2 : ℝ) ^ k) *
            ((QIT.partialTraceB M * (Cu des P.pattern a i s * QIT.partialTraceB pair *
                Cu des P.pattern a i s)).trace.re +
             (QIT.partialTraceA M * (Cv des P.pattern a i s * QIT.partialTraceA pair *
                Cv des P.pattern a i s)).trace.re)) :=
          mul_le_mul_of_nonneg_left hsb hpm_nn
      _ = (4 * (2 : ℝ) ^ k)⁻¹ *
            ((2 * Q.prefixMass i r)⁻¹ *
              (QIT.partialTraceB M * (Cu des P.pattern a i s * QIT.partialTraceB pair *
                Cu des P.pattern a i s)).trace.re +
             (2 * Q.prefixMass i r)⁻¹ *
              (QIT.partialTraceA M * (Cv des P.pattern a i s * QIT.partialTraceA pair *
                Cv des P.pattern a i s)).trace.re) := by
          rw [← mul_add, ← mul_assoc]
          conv_rhs => rw [← mul_assoc]
          congr 1
          have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          by_cases hpm : Q.prefixMass i r = 0
          · simp [hpm]
          · field_simp [h2k, hpm]; ring
  · rw [if_neg hp_eq]
    have hmar1 := hasSampleMarginal_of_refinesSample P des dev (fun _ x => x.sample)
      VA VB hA hB ψ hψ href .uA
    have hmar2 := hasSampleMarginal_of_refinesSample P des dev (fun _ x => x.sample)
      VA VB hA hB ψ hψ href .v
    exact mul_nonneg (by positivity) (add_nonneg
      (condExp_weightedTraceEst_nonneg des Q (fun _ x => x.sample) P.pattern a .uA hmar1
        (QIT.partialTraceB_posSemidef hM) i r)
      (condExp_weightedTraceEst_nonneg des Q (fun _ x => x.sample) P.pattern a .v hmar2
        (QIT.partialTraceA_posSemidef hM) i r))

private theorem joint_condExp_hit_le (a : ℝ) {M : CMatrix (TC.Dat k × TC.Dat k)}
    (hM : M.PosSemidef) (hMtr : M.trace.re ≤ 1) (i : Fin P.L) (r : Fin P.L → DirTestRec des) :
    let VA := LC.boxA2 S p 0 H Y θ
    let hA := LC.boxA2_iso S hp ⟨by norm_num, by norm_num⟩ H Y θ
    let dev := jointTestDevice des P.pattern a hM hMtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    Q.condExp i (fun r' => hitIndicator (r' i)) r ≤
      (4 * (2 : ℝ) ^ k)⁻¹ *
        (Q.condExp i (fun r' =>
            weightedTraceEst des P.pattern a .uA (QIT.partialTraceB M) i (fun j => (r' j).sample)) r +
         Q.condExp i (fun r' =>
            weightedTraceEst des P.pattern a .v (QIT.partialTraceA M) i (fun j => (r' j).sample)) r) := by
  intro VA hA dev Q
  have hprob : Q.condExp i (fun r' => hitIndicator (r' i)) r =
      Q.condProb i {r' | r' i = .survHit} r := by
    unfold Records.condProb; congr 1; funext r'; exact hitIndicator_eq_indicator i r'
  rw [hprob]
  exact joint_prob_le P des S hp H Y θ VB hB ψ hψ a hM hMtr i r

/-- **Joint predictable-budget tail for a general density matrix `M`** (`[H11]` (6)). -/
theorem joint_density_budget_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) {M : CMatrix (TC.Dat k × TC.Dat k)} (hM : M.PosSemidef)
    (hMtr : M.trace.re ≤ 1) {K u : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4)
    (hu : 1 ≤ u) :
    let VA := LC.boxA2 S p 0 H Y θ
    let hA := LC.boxA2_iso S hp ⟨by norm_num, by norm_num⟩ H Y θ
    let dev := jointTestDevice des P.pattern HP.a hM hMtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    Q.law.toOuterMeasure
        {r | (fun j => (r j).sample) ∈ Good des P.pattern HP.T₀ K ∧
          (1 / 2 : ℝ) * (2 / cs.lam + u) * HP.b <
            ∑ i : Fin P.L, Q.condProb i {r' | r' i = .survHit} r} ≤
      ENNReal.ofReal (4 * Real.exp (-(u * HP.b / 102))) := by
  intro VA hA dev Q
  have href := jointTestDevice_refinesSample des P.pattern HP.a hM hMtr
  have hmar₁ := hasSampleMarginal_of_refinesSample P des dev (fun _ x => x.sample) VA VB hA hB ψ hψ
    href .uA
  have hmar₂ := hasSampleMarginal_of_refinesSample P des dev (fun _ x => x.sample) VA VB hA hB ψ hψ
    href .v
  have hcard₁ : (Finset.univ.filter fun j : Fin P.L => inList P.pattern .uA j = true).card ≤
      2 * HP.m := (Finset.card_filter_le _ _).trans (by simpa using hL)
  have hcard₂ : (Finset.univ.filter fun j : Fin P.L => inList P.pattern .v j = true).card ≤
      2 * HP.m := (Finset.card_filter_le _ _).trans (by simpa using hL)
  refine (MeasureTheory.measure_mono ?_).trans
    (pred_budget_tail_of_le_two des Q (fun _ x => x.sample) P.pattern .uA .v
      hmar₁ hmar₂ HP hcard₁ hcard₂
      (QIT.partialTraceB_posSemidef hM) (by rw [QIT.partialTraceB_trace]; exact hMtr)
      (QIT.partialTraceA_posSemidef hM) (by rw [QIT.partialTraceA_trace]; exact hMtr)
      hlam hKlam hu (joint_condExp_hit_le P des S hp H Y θ VB hB ψ hψ HP.a hM hMtr))
  rintro r ⟨hgood, hlt⟩
  refine ⟨hgood, ?_⟩
  have hsum : (∑ i : Fin P.L, Q.condProb i {r' | r' i = .survHit} r) =
      ∑ i : Fin P.L, Q.condExp i (fun r' => hitIndicator (r' i)) r := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Records.condProb; congr 1; funext r'; exact (hitIndicator_eq_indicator i r').symm
  rwa [← hsum]

/-- **Joint count tail for a general density matrix `M`** (`[H11]` (6)). -/
theorem joint_density_count_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) {M : CMatrix (TC.Dat k × TC.Dat k)} (hM : M.PosSemidef)
    (hMtr : M.trace.re ≤ 1) {K u : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4)
    (hu : 1 ≤ u) :
    let VA := LC.boxA2 S p 0 H Y θ
    let hA := LC.boxA2_iso S hp ⟨by norm_num, by norm_num⟩ H Y θ
    let dev := jointTestDevice des P.pattern HP.a hM hMtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    Q.law.toOuterMeasure
        {r | (fun j => (r j).sample) ∈ Good des P.pattern HP.T₀ K ∧
          (2 / cs.lam + u) * HP.b < (hitCount r : ℝ)} ≤
      ENNReal.ofReal (5 * Real.exp (-(u * HP.b / 102))) := by
  intro VA hA dev Q
  have href := jointTestDevice_refinesSample des P.pattern HP.a hM hMtr
  have hmar₁ := hasSampleMarginal_of_refinesSample P des dev (fun _ x => x.sample) VA VB hA hB ψ hψ
    href .uA
  have hmar₂ := hasSampleMarginal_of_refinesSample P des dev (fun _ x => x.sample) VA VB hA hB ψ hψ
    href .v
  have hcard₁ : (Finset.univ.filter fun j : Fin P.L => inList P.pattern .uA j = true).card ≤
      2 * HP.m := (Finset.card_filter_le _ _).trans (by simpa using hL)
  have hcard₂ : (Finset.univ.filter fun j : Fin P.L => inList P.pattern .v j = true).card ≤
      2 * HP.m := (Finset.card_filter_le _ _).trans (by simpa using hL)
  have hres := count_tail_of_le_two des Q (fun _ x => x.sample) P.pattern .uA .v
    hmar₁ hmar₂ HP hcard₁ hcard₂
    (QIT.partialTraceB_posSemidef hM) (by rw [QIT.partialTraceB_trace]; exact hMtr)
    (QIT.partialTraceA_posSemidef hM) (by rw [QIT.partialTraceA_trace]; exact hMtr)
    hlam hKlam hu (fun i => hitIndicator_dependsUpTo i) (fun i r => hitIndicator_nonneg (r i))
    (fun i r => hitIndicator_le_one (r i))
    (joint_condExp_hit_le P des S hp H Y θ VB hB ψ hψ HP.a hM hMtr)
  simpa only [sum_hitIndicator_eq_hitCount] using hres

/-- **Joint predictable-budget tail for a unit vector `ζ`** (`[H11]` (6)). -/
theorem joint_budget_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) {ζ : TC.Dat k × TC.Dat k → ℂ} (hζ : star ζ ⬝ᵥ ζ = 1)
    {K u : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4) (hu : 1 ≤ u) :
    let hM : (Matrix.vecMulVec ζ (star ζ)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star ζ
    let hMtr : (Matrix.vecMulVec ζ (star ζ)).trace.re ≤ 1 := by
      rw [Matrix.trace_vecMulVec, dotProduct_comm, hζ, Complex.one_re]
    let VA := LC.boxA2 S p 0 H Y θ
    let hA := LC.boxA2_iso S hp ⟨by norm_num, by norm_num⟩ H Y θ
    let dev := jointTestDevice des P.pattern HP.a hM hMtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    Q.law.toOuterMeasure
        {r | (fun j => (r j).sample) ∈ Good des P.pattern HP.T₀ K ∧
          (1 / 2 : ℝ) * (2 / cs.lam + u) * HP.b <
            ∑ i : Fin P.L, Q.condProb i {r' | r' i = .survHit} r} ≤
      ENNReal.ofReal (4 * Real.exp (-(u * HP.b / 102))) :=
  joint_density_budget_le P des S hp H Y θ VB hB ψ hψ HP hL
    (Matrix.posSemidef_vecMulVec_self_star ζ)
    (by rw [Matrix.trace_vecMulVec, dotProduct_comm, hζ, Complex.one_re]) hlam hKlam hu

/-- **`joint_count_le`** (plan §5.4, `[H11]` (6)): for a fixed unit vector `ζ` on
`TC.Dat k × TC.Dat k`, box `A = LC.boxA2 S p 0 H Y θ` (`p ∈ [0, 1]`), and arbitrary isometric `VB`,
on `Good des P.pattern HP.T₀ K` the joint hit count at `A` exceeds `(2/λ + u) b` with probability
at most `5 exp(-u b / 102)`. -/
theorem joint_count_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) {ζ : TC.Dat k × TC.Dat k → ℂ} (hζ : star ζ ⬝ᵥ ζ = 1)
    {K u : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4) (hu : 1 ≤ u) :
    let hM : (Matrix.vecMulVec ζ (star ζ)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star ζ
    let hMtr : (Matrix.vecMulVec ζ (star ζ)).trace.re ≤ 1 := by
      rw [Matrix.trace_vecMulVec, dotProduct_comm, hζ, Complex.one_re]
    let VA := LC.boxA2 S p 0 H Y θ
    let hA := LC.boxA2_iso S hp ⟨by norm_num, by norm_num⟩ H Y θ
    let dev := jointTestDevice des P.pattern HP.a hM hMtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    Q.law.toOuterMeasure
        {r | (fun j => (r j).sample) ∈ Good des P.pattern HP.T₀ K ∧
          (2 / cs.lam + u) * HP.b < (hitCount r : ℝ)} ≤
      ENNReal.ofReal (5 * Real.exp (-(u * HP.b / 102))) :=
  joint_density_count_le P des S hp H Y θ VB hB ψ hψ HP hL
    (Matrix.posSemidef_vecMulVec_self_star ζ)
    (by rw [Matrix.trace_vecMulVec, dotProduct_comm, hζ, Complex.one_re]) hlam hKlam hu

/-- `joint_count_le` specialized to a protocol satisfying `P.CountLE HP.m HP.ℓ`. -/
theorem joint_count_le_countLE {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) {ζ : TC.Dat k × TC.Dat k → ℂ} (hζ : star ζ ⬝ᵥ ζ = 1)
    {K u : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4) (hu : 1 ≤ u) :
    let hM : (Matrix.vecMulVec ζ (star ζ)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star ζ
    let hMtr : (Matrix.vecMulVec ζ (star ζ)).trace.re ≤ 1 := by
      rw [Matrix.trace_vecMulVec, dotProduct_comm, hζ, Complex.one_re]
    let VA := LC.boxA2 S p 0 H Y θ
    let hA := LC.boxA2_iso S hp ⟨by norm_num, by norm_num⟩ H Y θ
    let dev := jointTestDevice des P.pattern HP.a hM hMtr
    let Q := devLaw P dev VA VB hA hB ψ hψ
    Q.law.toOuterMeasure
        {r | (fun j => (r j).sample) ∈ Good des P.pattern HP.T₀ K ∧
          (2 / cs.lam + u) * HP.b < (hitCount r : ℝ)} ≤
      ENNReal.ofReal (5 * Real.exp (-(u * HP.b / 102))) := by
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le
    omega
  exact joint_count_le P des S hp H Y θ VB hB ψ hψ HP hL hζ hlam hKlam hu

end JointBounds

end JointTest

end

end Indefinite.LApp
