import Indefinite.LAppSignedLA

/-!
# The signed sum `L_t(M)` and `eq:costtwo` for `L_t` (`LAppSignedL`, `[H21]` L part, `[H22]`)

Second part of the Tier C module `LAppSignedL` (claim `[H21]` L part and re-exported claim `[H22]`
`eq:signed`).  Imports and re-exports `Indefinite.LAppSignedLA` (containing `gaussDiff`,
`gaussT2`/`gaussTs2`, `gaussNu2`, `eq_signed`, `eq_signed_sq_tail`, `exists_symExt2_vector`,
`signedBellSum_sq_le_of_tails`, and `regSignedBellSum_sq_le_of_count_and_diff`).
Consumers (`LAppSignedF`, `LAppOutputNorms`) import only this file.

**Paper.**  Appendix E (`sections/sampling.tex`), subsection `app:signed` ("Two signed sums of
Bell tests", lines 305–358):
* `L_t(M) = ∑_{s < t} 2 x_s 𝒰_s(M) E_{st}`, where `s` ranges over unsampled ordinary `A` slots
  before an unsampled ordinary `B` slot `t`, and `M` is a Hermitian contraction.
* Measure `𝒰_s(M)` on `u_s` with the binary POVM `(I ± α_s) / 2` (absorbing `(av C_s^v)⁻²` into
  `α_s`), filter `v_s` by `C_s^v / 2`, and split surviving slots by the product of the POVM sign
  and `x_s`.
* Equation `(eq:conditional)` (`LAppRecord.pairState_A`) centers the signed outcomes.
* Apply `(eq:signed)` with `r = T₀ = b n` (`regSignedBellSum_sq_le_of_count_and_diff`); the signed
  matrix commutes with `J_t(R)` (and with any `J_t` touching only `.ref`, `.slotIn t`, and
  earlier `B` slots, covering regime-2 `transJ` as well).
* Bounded part costs `O(b) ∑_t ‖J_t(R) ξ(t)‖₂² = O(b²)` by `eq:counts`
  (`LAppCoherent.coherent_counts_J`); integrated tails cost `O(m b e^{-c n}) = O(b²)`; bad-sample
  mass costs `O(m³ e^{-K b / 16}) = O(b²)`.

**Plan.**  Tier C outline Part 5.8 (row `LAppSignedL`: imports `LAppCoherent`,
`LAppGaussMGF`, `LAppFreedman`, `LAppNet`; consumer `LAppSignedF`); lower-bound appendix outline
claims `[H21]` steps (1)–(5), `[H22]`, and §5.4 entry `LAppSignedL` (`eq_signed`, `costtwo_L`).

## Names (plan → Lean)

| plan | here / `LAppSignedLA` |
|---|---|
| `eq_signed` (`[H22]`) | `eq_signed`, `eq_signed_sq_tail` (`LAppSignedLA`) |
| sign `x_s` and sign projector | `ordSignOp`, `ordSignProj`, `slotSignOp` |
| `Lt M t` (`L_t(M)`) | `LtCfg` (general `TC.Cfg`), `LtSample` (on `LC.OmegaOut`) |
| binary POVM + survivor filter + sign device (`[H21]` (1)–(2)) | `SignedLRec`, `SignedLDirRec`, `signedLDevice`, `signedLOut`, `signedLDirDevice`, `signedLDirOut` |
| `costtwo_L` (`[H21]` L part) | `costtwo_L_gen` (arbitrary commuting `J_t`), `costtwo_L`, `costtwo_L_countLE`, `costtwo_L_prefix` |

## Conventions

* `LtSample` includes `ordSideOp P R k s` explicitly (which equals the identity on `ordSignOp`
  applied to `recFinal`, since `recFinal` at slot `s` carries only side `P.pattern s`).  This
  makes the fiber recovery identity `LtSample_eq_signedL_sum` hold identically on all of
  `LC.OmegaOut`.
* `cL = 75 / 4 = 12 * (25 / 16)` absorbs both `‖Ui des pat a s r M‖ ≤ 12` (for `‖M‖ ≤ 1`,
  `lam ≤ 1/8`) and `(avg Cv_s).re⁻² ≤ (1 + 2 lam)² ≤ 25 / 16`.  Together with the factor `4`
  from `Fv_s = (1/2) Cv_s` and the factor `2` in `2 x_s`, the recovery factor is `8 * cL = 150`.
* `costtwo_L` holds for `VA = LC.boxA2 S p 0 H Y θ` (`p ∈ [0, 1]`), **arbitrary** isometric `VB`,
  arbitrary ancilla `R`, arbitrary lawful lenses `oL, rL`, arbitrary `HP : TC.HighParams cs k` with
  `cs.lam ≤ 1 / 160` and `P.L ≤ 2 * HP.m`, and arbitrary Hermitian contraction `M` (`‖M‖ ≤ 1`).
* `costtwo_L_gen` additionally accepts an arbitrary family `J_op t r` of operator norm `≤ C_J`
  commuting with `envRegOp s _` for `s < t` with `P.pattern s = false` and with
  `ℛ.op1 (.slotOut t) _`, so `LAppOutputNorms` can apply it with either `Ji` or regime-2 `transJ`.
* All statements hold at edge cases `k = 0` (`ci = 0`, `LtSample = 0`), `P.L = 0`, `t = 0`, and
  `M = 0`.

## Consumers

* `LAppSignedF` (`[H21]` F part): re-exports `eq_signed`, `eq_signed_sq_tail`,
  `exists_symExt2_vector`, `signedBellSum_sq_le_of_tails`, `regSignedBellSum_sq_le_of_count_and_diff`
  from `LAppSignedLA`, plus `ordSignOp`, `ordSignProj`, `slotSignOp`, `LtSample`.
* `LAppOutputNorms` (`[H23]`): `LtSample`, `LtSample_dependsBefore`, `commute_Ji_LtSample`,
  `commute_ordSideOp_LtSample`, `costtwo_L_gen`, `costtwo_L`, `costtwo_L_countLE`,
  `costtwo_L_prefix`.

## Proof routes

* `ordSignOp` / `ordSignProj` / `slotSignOp` lemmas: entrywise using `Matrix.diagonal_apply`,
  `ordPairOp`, `envRegOp_apply`, `LC.flowSign`.
* `signedLKrausU_complete` / `signedLKrausU_diff`: `‖signedAlpha‖ ≤ 1` from `avg_Ci_ge`,
  `norm_calibU_le`, `c_le`, `norm_Cu_le`, `hM_norm`; apply `neg_smul_one_le_of_norm_le` to show
  `(2⁻¹ : ℂ) • (1 + (LC.flowSign b : ℂ) • signedAlpha)` is PSD; use `TC.cfc_sqrt_mul_self`.
* `signedLStepKraus_fiber_complete`, `sum_normSq_signedLOut_fiber`: mirror
  `LAppCounts.survStepKraus_fiber_complete` and `LAppUncorrected.sum_normSq_unsampOut_fiber`.
* `LtSample_eq_signedL_sum`: expand `Ssum ℛ (.slotOut t) (signedLPosAddrs rs) - Ssum ...`, swap
  sums over `rs ∈ fiber r` and `s`, sum all `j ≠ s` to `1` (`mask t = false`), expand
  `ℛ.bellAt (.slotOut t) (.slotOut s)` via `bellAt_eq_sum_pauli`, apply
  `envRegOp_ordPairOp_liftList_eq`, `signedLKrausU_diff`, `ordSignProj_sub`, and
  `8 * cL * (γ_s² / cL) * 4⁻¹ = 2 * γ_s²`.
* `normSq_LtSample_mulVec_le_signedL`: apply `LtSample_eq_signedL_sum` and Cauchy–Schwarz for a
  complete Kraus family `∑ K_rs† K_rs = 1` (`|⟨u, ∑ K_rs† A_rs K_rs w⟩| ≤ ‖u‖ √(∑ ‖A_rs K_rs w‖²)`).
* `signedLDir_hit_prob_eq_quarter_condExp`: mirror `LAppCountsDir.density_prob_eq_quarter_condExp`
  using `signedLKrausU_complete`, `ordSignProj_add`, `trace_ordPairOp_mul_regState`, and
  `condExp_weightedTraceEst_of_refinesSample`.
* `signedLDir_sign_balanced`: `devLaw_prefixMass_succ`, `norm_envRegOp_mulVec`,
  `trace_ordPairOp_mul_regState`, and `LAppRecord.pairState_A` (independent of `f : Fin 2`).
* `signedLDir_diff_condExp_zero`: `Records.condExp_eq_sum_update` + `signedLDir_sign_balanced`.
* `signedLDir_budget_le`, `signedLDir_count_le`: `LAppCountsDirA.pred_budget_tail_of_le` and
  `count_tail_of_le` via `signedLDirDevice_refinesSample` and `hasSampleMarginal_of_refinesSample`.
* `signedLDir_diff_le`: split into `{∑ V_i > c₁ u T₀ ∧ Good}` (`signedLDir_budget_le` at
  `u' = 612 u`) and `{|K_+ - K_-| > δ ∧ ∑ V_i ≤ c₁ u T₀}` (`LAppFreedman.freedman_final_of_le`
  with `R = 1`, `σ² = c₁ u T₀`, checking `δ² / (2 (c₁ u T₀ + δ / 3)) ≥ 6 u n`).
* `regCountProj_signedLOut_eq_sum_signedLDirOut`: mirror
  `LAppCounts.regCountProj_survOut_eq_sum_dirTestOut` (bijection between `rd` refining `rs` with
  `(hitCountPos rd, hitCountNeg rd) = (K₁, K₂)` and pairs of subsets of size `(K₁, K₂)`).
* `costtwo_L_gen`: split `∑ r` into `Good 40` and `(Good 40)ᶜ`.  On `Good 40`, for each `t` with
  `P.pattern t = true`, apply `normSq_LtSample_mulVec_le_signedL`, commute `J_op t r * ordSideOp t`
  past `signedLOut rs`, apply `regSignedBellSum_sq_le_of_count_and_diff` with `r_scale = HP.T₀`,
  `c₁ = 1 / cs.lam + 306`, `c_cnt = 3`, `c_diff = 4`, and sum over `t` (using `n² e^{-2n} ≤ 1` for
  `u₀ = 4` and `sum_normSq_signedLOut_fiber`).  On `(Good 40)ᶜ`, bound `‖J_op t r * LtSample‖ ≤
  C_J * 300 * HP.m` and apply `LAppGoodSamples.bad_mass_le_exp` (`K = 40`).
* `costtwo_L`: instantiate `costtwo_L_gen` with `J_op t r = Ji ℛ des P.pattern HP.a t r .ref`,
  `C_J = 15`, `u₀ = 4`, apply `LAppCoherent.coherent_counts_J` (`I = {()}`, `K = 40`), and use
  `HP.m_le_b_cube`, `HP.one_le_b`, `HP.b ^ 7 * exp(-(5/2) HP.b) ≤ 9`, and `cs.lam ≤ 1/160`.
* `costtwo_L_prefix`: relate the prefix sum over `prefixRep t` to `2 *` the `recFinal` sum by
  marginalizing future records `j > t` and applying `ordPairOp_mul_regKraus_none` at slot `t`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Ordinary sign operators `x_s`, sign projectors, and `LtSample` (`L_t(M)`) -/

section SignAndLt

/-- Diagonal sign operator `x_s = (-1)^f` on the ordinary labels of a register (`0` elsewhere). -/
def ordSignOp (k : ℕ) : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  Matrix.diagonal fun c =>
    match ordPart c with
    | some (_, f, _, _) => (LC.flowSign f : ℂ)
    | none => 0

/-- Projector onto the ordinary labels of box `b` and sign `f : Fin 2`. -/
def ordSignProj (k : ℕ) (b : Bool) (f : Fin 2) : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  Matrix.diagonal fun c =>
    match ordPart c with
    | some (b', f', _, _) => if b' = b ∧ f' = f then 1 else 0
    | none => 0

theorem ordSignOp_isHermitian (k : ℕ) : (ordSignOp k).IsHermitian := by
  show (ordSignOp k)ᴴ = ordSignOp k
  rw [ordSignOp, Matrix.diagonal_conjTranspose]
  congr 1; funext c
  change star (match ordPart c with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) = _
  cases ordPart c with
  | none => simp
  | some x => rcases x with ⟨b, f, u, v⟩; simp

theorem ordSignOp_mul_self (k : ℕ) : ordSignOp k * ordSignOp k = ordProj k := by
  simp only [ordSignOp, ordProj, Matrix.diagonal_mul_diagonal]
  congr 1; funext c
  cases ordPart c with
  | none => simp
  | some x =>
      rcases x with ⟨b, f, u, v⟩
      simp only [Option.isSome_some, ite_true, ← Complex.ofReal_mul]
      fin_cases f <;> simp [LC.flowSign]

theorem ordSignProj_isHermitian (k : ℕ) (b : Bool) (f : Fin 2) :
    (ordSignProj k b f).IsHermitian := by
  show (ordSignProj k b f)ᴴ = ordSignProj k b f
  rw [ordSignProj, Matrix.diagonal_conjTranspose]
  congr 1; funext c
  change star (match ordPart c with
    | some (b', f', _, _) => if b' = b ∧ f' = f then (1 : ℂ) else 0
    | none => 0) = _
  cases ordPart c with
  | none => simp
  | some x => rcases x with ⟨b', f', u, v⟩; dsimp only; split_ifs <;> simp

theorem ordSignProj_mul_ordSignProj (k : ℕ) (b : Bool) (f f' : Fin 2) :
    ordSignProj k b f * ordSignProj k b f' = if f = f' then ordSignProj k b f else 0 := by
  simp only [ordSignProj, Matrix.diagonal_mul_diagonal]
  by_cases hf : f = f'
  · subst hf; rw [if_pos rfl]; congr 1; funext c
    cases ordPart c with
    | none => simp
    | some x => rcases x with ⟨b', g, u, v⟩; dsimp only; split_ifs <;> simp
  · rw [if_neg hf]
    have h0 : (fun c : Option (LC.Lab2 k ⊕ LC.Lab2 k) =>
        (match ordPart c with
         | some (b', f'_1, _, _) => if b' = b ∧ f'_1 = f then (1 : ℂ) else 0
         | none => 0) *
        (match ordPart c with
         | some (b', f'_1, _, _) => if b' = b ∧ f'_1 = f' then (1 : ℂ) else 0
         | none => 0)) = 0 := by
      funext c; cases ordPart c with
      | none => simp
      | some x =>
        rcases x with ⟨b', g, u, v⟩; dsimp only
        by_cases h1 : b' = b ∧ g = f
        · have h2 : ¬ (b' = b ∧ g = f') := fun h => hf (h1.2.symm.trans h.2)
          rw [if_pos h1, if_neg h2, mul_zero]; rfl
        · rw [if_neg h1, zero_mul]; rfl
    rw [h0]; exact Matrix.diagonal_zero

private theorem eq_of_ordPart_eq_some {k : ℕ} {c : Option (LC.Lab2 k ⊕ LC.Lab2 k)}
    {b : Bool} {f : Fin 2} {u v : TC.Dat k} (h : ordPart c = some (b, f, u, v)) :
    c = some (sideLab b (.ord f u v)) := by
  cases c with
  | none => simp [ordPart] at h
  | some s =>
    cases s with
    | inl l => cases l <;> simp [ordPart] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
    | inr l => cases l <;> simp [ordPart] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem ordSignProj_add (k : ℕ) (b : Bool) :
    ordSignProj k b 0 + ordSignProj k b 1 = ordPairOp (k := k) b 1 := by
  ext c' c
  simp only [Matrix.add_apply, ordSignProj, Matrix.diagonal_apply, ordPairOp_apply]
  by_cases hcc : c' = c
  · subst hcc; simp only [↓reduceIte]
    cases ordPart c' with
    | none => simp
    | some x =>
      rcases x with ⟨b', f, u, v⟩; dsimp only
      fin_cases f <;> by_cases hb : b' = b <;> simp [hb]
  · simp only [if_neg hcc, add_zero]
    cases h1 : ordPart c' with
    | none => simp
    | some x' =>
      rcases x' with ⟨b', f', u', v'⟩
      cases h2 : ordPart c with
      | none => simp
      | some x =>
        rcases x with ⟨b'', f'', u'', v''⟩; dsimp only
        split_ifs with h
        · rcases h with ⟨hb, hf, heq⟩
          subst hb; subst hf
          have hne : (u', v') ≠ (u'', v'') := fun he => by
            apply hcc
            rcases Prod.mk.inj he with ⟨rfl, rfl⟩
            rw [eq_of_ordPart_eq_some h1, eq_of_ordPart_eq_some h2, heq]
          simp [Matrix.one_apply_ne hne]
        · rfl

theorem ordSignProj_sub (k : ℕ) (b : Bool) :
    ordSignProj k b 0 - ordSignProj k b 1 = ordPairOp (k := k) b 1 * ordSignOp k := by
  ext c' c
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · simp only [Matrix.sub_apply, ordSignProj, ordSignOp, Matrix.diagonal_apply, ordPairOp_apply,
      ↓reduceIte]
    by_cases hcc : c' = c
    · subst hcc; simp only [↓reduceIte]
      cases ordPart c' with
      | none => simp
      | some x =>
        rcases x with ⟨b', f, u, v⟩; dsimp only
        fin_cases f <;> by_cases hb : b' = b <;> simp [hb, LC.flowSign]
    · simp only [if_neg hcc, sub_zero]
      cases h1 : ordPart c' with
      | none => simp
      | some x' =>
        rcases x' with ⟨b', f', u', v'⟩
        cases h2 : ordPart c with
        | none => simp
        | some x =>
          rcases x with ⟨b'', f'', u'', v''⟩; dsimp only
          split_ifs with h
          · rcases h with ⟨hb, hf, heq⟩
            subst hb; subst hf
            have hne : (u', v') ≠ (u'', v'') := fun he => by
              apply hcc
              rcases Prod.mk.inj he with ⟨rfl, rfl⟩
              rw [eq_of_ordPart_eq_some h1, eq_of_ordPart_eq_some h2, heq]
            simp [Matrix.one_apply_ne hne]
          · simp
  · intro d _ hd; simp [ordSignOp, Matrix.diagonal_apply_ne _ hd]
  · intro h; exact absurd (Finset.mem_univ c) h

theorem commute_ordSignOp_ordPairOp {k : ℕ} (b : Bool) (M : CMatrix (TC.Dat k × TC.Dat k)) :
    Commute (ordSignOp k) (ordPairOp b M) := by
  show ordSignOp k * ordPairOp b M = ordPairOp b M * ordSignOp k
  ext c' c
  simp only [ordSignOp, Matrix.diagonal_mul, Matrix.mul_diagonal, ordPairOp_apply]
  cases ordPart c' with
  | none => cases ordPart c <;> simp
  | some p' =>
    cases ordPart c with
    | none => simp
    | some p =>
      rcases p' with ⟨s', f', u', v'⟩; rcases p with ⟨s, f, u, v⟩; dsimp only
      split_ifs with h
      · rw [h.2.2, mul_comm]
      · simp

theorem commute_ordSignProj_ordPairOp {k : ℕ} (b b' : Bool) (f : Fin 2)
    (M : CMatrix (TC.Dat k × TC.Dat k)) :
    Commute (ordSignProj k b f) (ordPairOp b' M) := by
  show ordSignProj k b f * ordPairOp b' M = ordPairOp b' M * ordSignProj k b f
  ext c' c
  simp only [ordSignProj, Matrix.diagonal_mul, Matrix.mul_diagonal, ordPairOp_apply]
  cases ordPart c' with
  | none => cases ordPart c <;> simp
  | some p' =>
    cases ordPart c with
    | none => simp
    | some p =>
      rcases p' with ⟨s', f', u', v'⟩; rcases p with ⟨s, f'', u, v⟩; dsimp only
      split_ifs <;> simp_all

namespace LAppSignedLAux

theorem norm_envRegOp_diag_le_one {X R Lab : Type} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] [Fintype Lab] [DecidableEq Lab] {L : ℕ}
    (s : Fin L) (d : Option Lab → ℂ) (hd : ∀ c, ‖d c‖ ≤ 1) :
    ‖envRegOp (X := X) (R := R) s (Matrix.diagonal d)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  have hsq : ‖WithLp.toLp 2 (envRegOp (X := X) (R := R) s (Matrix.diagonal d) *ᵥ v.ofLp)‖ ^ 2 ≤
      ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun ω _ => ?_
    have heq : (envRegOp (X := X) (R := R) s (Matrix.diagonal d) *ᵥ v.ofLp) ω =
        d (ω.2.2 s) * v.ofLp ω := by
      simp only [Matrix.mulVec, dotProduct, envRegOp_apply]
      rw [Finset.sum_eq_single ω]
      · simp
      · intro ω' _ hne
        split_ifs with hc
        · have hne_s : ω.2.2 s ≠ ω'.2.2 s := fun he => hne (by
            rcases ω with ⟨x, r, κ⟩; rcases ω' with ⟨x', r', κ'⟩
            dsimp only at hc he ⊢
            refine Prod.ext hc.1.symm (Prod.ext hc.2.1.symm (funext fun j => ?_))
            by_cases hj : j = s
            · subst hj; exact he.symm
            · have := congrFun hc.2.2 j
              simpa [Function.update_of_ne hj] using this.symm)
          simp [Matrix.diagonal_apply_ne _ hne_s]
        · simp
      · intro h; exact absurd (Finset.mem_univ ω) h
    change ‖(envRegOp (X := X) (R := R) s (Matrix.diagonal d) *ᵥ v.ofLp) ω‖ ^ 2 ≤ ‖v.ofLp ω‖ ^ 2
    rw [heq, norm_mul, mul_pow]
    have h1 : ‖d (ω.2.2 s)‖ ^ 2 ≤ 1 := by nlinarith [hd (ω.2.2 s), norm_nonneg (d (ω.2.2 s))]
    exact mul_le_of_le_one_left (sq_nonneg _) h1
  have h1 : ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
        (envRegOp (X := X) (R := R) s (Matrix.diagonal d))) v‖ =
      ‖WithLp.toLp 2 (envRegOp (X := X) (R := R) s (Matrix.diagonal d) *ᵥ v.ofLp)‖ := rfl
  rw [h1]
  nlinarith [norm_nonneg (WithLp.toLp 2 (envRegOp (X := X) (R := R) s (Matrix.diagonal d) *ᵥ v.ofLp)),
    norm_nonneg v]

theorem ordPairOp_one_eq_diagonal {k : ℕ} (b : Bool) :
    ordPairOp (k := k) b 1 = Matrix.diagonal fun c =>
      match ordPart c with
      | some (b', _, _, _) => if b' = b then (1 : ℂ) else 0
      | none => 0 := by
  ext c' c
  simp only [ordPairOp_apply, Matrix.diagonal_apply]
  by_cases hcc : c' = c
  · subst hcc; simp only [↓reduceIte]
    cases ordPart c' with
    | none => simp
    | some x => rcases x with ⟨b', f, u, v⟩; dsimp only; by_cases hb : b' = b <;> simp [hb]
  · simp only [if_neg hcc]
    cases h1 : ordPart c' with
    | none => simp
    | some x' =>
      rcases x' with ⟨b', f', u', v'⟩
      cases h2 : ordPart c with
      | none => simp
      | some x =>
        rcases x with ⟨b'', f'', u'', v''⟩; dsimp only
        split_ifs with h
        · rcases h with ⟨hb, hf, heq⟩
          subst hb; subst hf
          have hne : (u', v') ≠ (u'', v'') := fun he => by
            apply hcc
            rcases Prod.mk.inj he with ⟨rfl, rfl⟩
            rw [eq_of_ordPart_eq_some h1, eq_of_ordPart_eq_some h2, heq]
          simp [Matrix.one_apply_ne hne]
        · rfl

theorem norm_envRegOp_ordPairOp_one_le {X R : Type} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] {k L : ℕ} (s : Fin L) (b : Bool) :
    ‖envRegOp (X := X) (R := R) s (ordPairOp (k := k) b 1)‖ ≤ 1 := by
  rw [ordPairOp_one_eq_diagonal]
  refine norm_envRegOp_diag_le_one s _ fun c => ?_
  cases ordPart c with
  | none => norm_num
  | some x => rcases x with ⟨b', f, u, v⟩; dsimp only; split_ifs <;> norm_num

end LAppSignedLAux

section OnCfg

variable {k L : ℕ} {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]

/-- Sign operator `x_s` lifted to environment register `s` of `TC.Cfg X R L (Lab2 k ⊕ Lab2 k)`. -/
def slotSignOpCfg (s : Fin L) : CMatrix (TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  envRegOp (X := X) (R := R) s (ordSignOp k)

theorem norm_slotSignOpCfg_le (s : Fin L) : ‖slotSignOpCfg (k := k) (X := X) (R := R) s‖ ≤ 1 := by
  unfold slotSignOpCfg ordSignOp
  refine LAppSignedLAux.norm_envRegOp_diag_le_one s _ fun c => ?_
  cases ordPart c with
  | none => norm_num
  | some x => rcases x with ⟨b, f, u, v⟩; fin_cases f <;> simp [LC.flowSign]

/-- **`L_t(M) = ∑_{s < t, s ∈ A, r s = none} 2 x_s o_s 𝒰_s(M) E_{st}`** on any configuration type
`TC.Cfg X R L (Lab2 k ⊕ Lab2 k)` (used on `LC.OmegaOut` as `LtSample` and on `LC.Omega` for
`costtwo_L_prefix`). -/
def LtCfg (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) (M : CMatrix (TC.Dat k))
    (t : Fin L) (r : SampleSeq L des) :
    CMatrix (TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  let ℛ := TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  ∑ s ∈ Finset.univ.filter (fun s : Fin L => pat s = false ∧ s < t ∧ r s = none),
    (2 : ℂ) • (slotSignOpCfg (k := k) (X := X) (R := R) s *
      envRegOp (X := X) (R := R) s (ordPairOp (pat s) 1) *
      ℛ.op1 (.slotIn s) (Ui des pat a s r M) *
      EstSample ℛ des pat a s t r)

theorem LtCfg_dependsBefore (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) (M : CMatrix (TC.Dat k))
    (t : Fin L) :
    Records.DependsBefore t (fun r : SampleSeq L des => LtCfg oL rL hoL hrL des pat a M t r) := by
  intro r r' h
  unfold LtCfg
  have hflt : Finset.univ.filter (fun s : Fin L => pat s = false ∧ s < t ∧ r s = none) =
      Finset.univ.filter (fun s : Fin L => pat s = false ∧ s < t ∧ r' s = none) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hp, hs, hr⟩ => ⟨hp, hs, by rwa [← h s hs]⟩,
      fun ⟨hp, hs, hr⟩ => ⟨hp, hs, by rwa [h s hs]⟩⟩
  dsimp only
  rw [hflt]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hst : s < t := (Finset.mem_filter.mp hs).2.2.1
  have hsub : ∀ j : Fin L, j < s → r j = r' j := fun j hj => h j (lt_trans hj hst)
  rw [show Ui des pat a s r M = Ui des pat a s r' M from Ui_dependsBefore des pat a s M r r' hsub,
    show EstSample (TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL)
        des pat a s t r =
      EstSample (TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL)
        des pat a s t r' from EstSample_dependsBefore _ des pat a s t r r' hsub]

theorem norm_LtCfg_le (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM_norm : ‖M‖ ≤ 1) (t : Fin L) (r : SampleSeq L des) :
    ‖LtCfg oL rL hoL hrL des pat a M t r‖ ≤ 150 * (L : ℝ) := by
  unfold LtCfg
  dsimp only
  let ℛ := TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  let S := Finset.univ.filter (fun s : Fin L => pat s = false ∧ s < t ∧ r s = none)
  have hcard : (S.card : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast ((Finset.card_filter_le _ _).trans (by simp))
  calc ‖∑ s ∈ S, (2 : ℂ) • (slotSignOpCfg (k := k) (X := X) (R := R) s *
          envRegOp (X := X) (R := R) s (ordPairOp (pat s) 1) *
          ℛ.op1 (.slotIn s) (Ui des pat a s r M) *
          EstSample ℛ des pat a s t r)‖
      ≤ ∑ s ∈ S, ‖(2 : ℂ) • (slotSignOpCfg (k := k) (X := X) (R := R) s *
          envRegOp (X := X) (R := R) s (ordPairOp (pat s) 1) *
          ℛ.op1 (.slotIn s) (Ui des pat a s r M) *
          EstSample ℛ des pat a s t r)‖ := norm_sum_le _ _
    _ ≤ ∑ _s ∈ S, (150 : ℝ) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hst : s ≠ t := ne_of_lt (Finset.mem_filter.mp hs).2.2.1
        have h1 : ‖slotSignOpCfg (k := k) (X := X) (R := R) s‖ ≤ 1 := norm_slotSignOpCfg_le s
        have h2 : ‖envRegOp (X := X) (R := R) s (ordPairOp (k := k) (pat s) 1)‖ ≤ 1 :=
          LAppSignedLAux.norm_envRegOp_ordPairOp_one_le (k := k) s (pat s)
        have h3 : ‖ℛ.op1 (.slotIn s) (Ui des pat a s r M)‖ ≤ 12 :=
          (LAppBellWordsAux.norm_op1_le ℛ _ _).trans
            ((norm_Ui_le des pat a ha hlam0 hlam8 hbd s r M).trans (by nlinarith))
        have h4 : ‖EstSample ℛ des pat a s t r‖ ≤ 25 / 4 :=
          norm_EstSample_le_quarter ℛ des pat a ha hlam0 hlam8 hbd hst r
        rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have hm12 := (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one)
        have hm123 := (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul hm12 h3 (norm_nonneg _) (by norm_num))
        have hm := (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul hm123 h4 (norm_nonneg _) (by norm_num))
        linarith
    _ = (S.card : ℝ) * 150 := by simp
    _ ≤ 150 * (L : ℝ) := by linarith

end OnCfg

section OnOut

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]

/-- Sign operator `x_s` on `LC.OmegaOut P R (Lab2 k) (Lab2 k)`. -/
abbrev slotSignOp (s : Fin P.L) : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
  slotSignOpCfg (k := k) (X := Out × P.Junk) (R := R) s

/-- **`L_t(M)`** (`app:signed`, lines 311–315) on `LC.OmegaOut P R (Lab2 k) (Lab2 k)`. -/
abbrev LtSample (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (M : CMatrix (TC.Dat k))
    (t : Fin P.L) (r : SampleSeq P.L des) :
    CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
  LtCfg oL rL hoL hrL des P.pattern a M t r

namespace LAppSignedLAux

private theorem ordSignOp_commute_inField {k : ℕ} (A : CMatrix (TC.Dat k)) :
    Commute (ordSignOp k)
      (((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op A) := by
  show ordSignOp k * _ = _ * ordSignOp k
  ext c' c
  simp only [ordSignOp, Matrix.diagonal_mul, Matrix.mul_diagonal, TC.Lens.op_apply, TC.Lens.link]
  by_cases h1 : (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get c' = none
  · simp [h1]
  · cases h' : (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get c' with
    | none => simp [h'] at h1
    | some u' =>
      cases h : (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get c with
      | none => simp [h]
      | some u =>
        simp only [Option.elim_some]
        split_ifs with heq
        · cases c' with
          | none => simp [TC.Lens.option, TC.HasData.inField] at h'
          | some s' => cases c with
            | none => simp [TC.Lens.option, TC.HasData.inField] at h
            | some s =>
              have hset : (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.set
                  (some s') u = some s := heq
              cases s' with
              | inl l' => cases l' <;> cases s with
                | inl l => cases l <;>
                    simp [TC.Lens.option, TC.HasData.inField, TC.Lens.sum, LC.Lab2.uField,
                      ordPart, sideLab] at hset ⊢ <;>
                    try (rcases hset with ⟨rfl, _, _⟩; rw [mul_comm])
                | inr l => cases l <;>
                    simp [TC.Lens.option, TC.HasData.inField, TC.Lens.sum, LC.Lab2.uField,
                      ordPart, sideLab] at hset ⊢
              | inr l' => cases l' <;> cases s with
                | inl l => cases l <;>
                    simp [TC.Lens.option, TC.HasData.inField, TC.Lens.sum, LC.Lab2.uField,
                      ordPart, sideLab] at hset ⊢
                | inr l => cases l <;>
                    simp [TC.Lens.option, TC.HasData.inField, TC.Lens.sum, LC.Lab2.uField,
                      ordPart, sideLab] at hset ⊢ <;>
                    try (rcases hset with ⟨rfl, _, _⟩; rw [mul_comm])
        · simp

private theorem ordSignOp_commute_outField {k : ℕ} (A : CMatrix (TC.Dat k)) :
    Commute (ordSignOp k)
      (((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op A) := by
  show ordSignOp k * _ = _ * ordSignOp k
  ext c' c
  simp only [ordSignOp, Matrix.diagonal_mul, Matrix.mul_diagonal, TC.Lens.op_apply, TC.Lens.link]
  by_cases h1 : (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get c' = none
  · simp [h1]
  · cases h' : (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get c' with
    | none => simp [h'] at h1
    | some v' =>
      cases h : (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get c with
      | none => simp [h]
      | some v =>
        simp only [Option.elim_some]
        split_ifs with heq
        · cases c' with
          | none => simp [TC.Lens.option, TC.HasData.outField] at h'
          | some s' => cases c with
            | none => simp [TC.Lens.option, TC.HasData.outField] at h
            | some s =>
              have hset : (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.set
                  (some s') v = some s := heq
              cases s' with
              | inl l' => cases l' <;> cases s with
                | inl l => cases l <;>
                    simp [TC.Lens.option, TC.HasData.outField, TC.Lens.sum, LC.Lab2.vField,
                      ordPart, sideLab] at hset ⊢ <;>
                    try (rcases hset with ⟨rfl, _, _⟩; rw [mul_comm])
                | inr l => cases l <;>
                    simp [TC.Lens.option, TC.HasData.outField, TC.Lens.sum, LC.Lab2.vField,
                      ordPart, sideLab] at hset ⊢
              | inr l' => cases l' <;> cases s with
                | inl l => cases l <;>
                    simp [TC.Lens.option, TC.HasData.outField, TC.Lens.sum, LC.Lab2.vField,
                      ordPart, sideLab] at hset ⊢
                | inr l => cases l <;>
                    simp [TC.Lens.option, TC.HasData.outField, TC.Lens.sum, LC.Lab2.vField,
                      ordPart, sideLab] at hset ⊢ <;>
                    try (rcases hset with ⟨rfl, _, _⟩; rw [mul_comm])
        · simp

private lemma op1_slotIn_eq_envRegOp_gen {k L : ℕ} {X R : Type} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R]
    (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (j : Fin L) (A : CMatrix (TC.Dat k)) :
    (TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 (.slotIn j) A =
      envRegOp (X := X) (R := R) j
        (((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op A) := by
  ext ω' ω
  simp only [TC.Regs.op1_apply, envRegOp_apply, TC.Lens.op_apply]
  unfold TC.Lens.link
  simp only [TC.Regs.cfg_get_slotIn, TC.Regs.cfg_set_slotIn]
  by_cases h : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
      Function.update ω'.2.2 j none = Function.update ω.2.2 j none
  · rw [if_pos h]
    have hset : ∀ (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)),
        ((ω'.1, ω'.2.1, Function.update ω'.2.2 j c) = ω) ↔ c = ω.2.2 j := fun c => by
      constructor
      · intro he; have := congrFun (congrArg (fun p : TC.Cfg X R L _ => p.2.2) he) j
        simpa using this
      · intro hc; rcases ω' with ⟨x', r', κ'⟩; rcases ω with ⟨x, r, κ⟩
        dsimp only at h hc ⊢; subst hc; refine Prod.ext h.1 (Prod.ext h.2.1 (funext fun i => ?_))
        by_cases hi : i = j
        · subst hi; simp
        · have := congrFun h.2.2 i; simpa [Function.update_of_ne hi] using this
    simp only [hset]
    rfl
  · rw [if_neg h]
    cases h1 : (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get (ω'.2.2 j) <;>
    cases h2 : (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get (ω.2.2 j) <;>
    simp only [TC.Lens.option] at h1 h2 ⊢ <;>
    simp only [h1, h2, Option.elim_none, Option.elim_some]
    · rename_i v v'
      have hne : (ω'.1, ω'.2.1, Function.update ω'.2.2 j
          (Option.map (fun l => (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).set l v') (ω'.2.2 j))) ≠ ω := by
        intro he; apply h; rcases ω' with ⟨x', r', κ'⟩; rcases ω with ⟨x, r, κ⟩
        simp only [Prod.mk.injEq] at he
        exact ⟨he.1, he.2.1, by rw [← he.2.2, Function.update_idem]⟩
      rw [if_neg hne]; rfl

theorem op1_slotIn_eq_envRegOp' {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R]
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (j : Fin P.L) (A : CMatrix (TC.Dat k)) :
    (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 (.slotIn j) A =
      envRegOp (X := Out × P.Junk) (R := R) j
        (((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op A) :=
  op1_slotIn_eq_envRegOp_gen oL rL hoL hrL j A

private lemma op1_slotOut_eq_envRegOp_gen {k L : ℕ} {X R : Type} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R]
    (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (j : Fin L) (A : CMatrix (TC.Dat k)) :
    (TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 (.slotOut j) A =
      envRegOp (X := X) (R := R) j
        (((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op A) := by
  ext ω' ω
  simp only [TC.Regs.op1_apply, envRegOp_apply, TC.Lens.op_apply]
  unfold TC.Lens.link
  simp only [TC.Regs.cfg_get_slotOut, TC.Regs.cfg_set_slotOut]
  by_cases h : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
      Function.update ω'.2.2 j none = Function.update ω.2.2 j none
  · rw [if_pos h]
    have hset : ∀ (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)),
        ((ω'.1, ω'.2.1, Function.update ω'.2.2 j c) = ω) ↔ c = ω.2.2 j := fun c => by
      constructor
      · intro he; have := congrFun (congrArg (fun p : TC.Cfg X R L _ => p.2.2) he) j
        simpa using this
      · intro hc; rcases ω' with ⟨x', r', κ'⟩; rcases ω with ⟨x, r, κ⟩
        dsimp only at h hc ⊢; subst hc; refine Prod.ext h.1 (Prod.ext h.2.1 (funext fun i => ?_))
        by_cases hi : i = j
        · subst hi; simp
        · have := congrFun h.2.2 i; simpa [Function.update_of_ne hi] using this
    simp only [hset]
    rfl
  · rw [if_neg h]
    cases h1 : (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get (ω'.2.2 j) <;>
    cases h2 : (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get (ω.2.2 j) <;>
    simp only [TC.Lens.option] at h1 h2 ⊢ <;>
    simp only [h1, h2, Option.elim_none, Option.elim_some]
    · rename_i v v'
      have hne : (ω'.1, ω'.2.1, Function.update ω'.2.2 j
          (Option.map (fun l => (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).set l v') (ω'.2.2 j))) ≠ ω := by
        intro he; apply h; rcases ω' with ⟨x', r', κ'⟩; rcases ω with ⟨x, r, κ⟩
        simp only [Prod.mk.injEq] at he
        exact ⟨he.1, he.2.1, by rw [← he.2.2, Function.update_idem]⟩
      rw [if_neg hne]; rfl

theorem op1_slotOut_eq_envRegOp' {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R]
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (j : Fin P.L) (A : CMatrix (TC.Dat k)) :
    (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 (.slotOut j) A =
      envRegOp (X := Out × P.Junk) (R := R) j
        (((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op A) :=
  op1_slotOut_eq_envRegOp_gen oL rL hoL hrL j A

private theorem cfc_sqrt_unique_local {n : Type*} [Fintype n] [DecidableEq n]
    {A B : CMatrix n} (hB : B.PosSemidef) (hsq : B * B = A) :
    B = cfc Real.sqrt A := by
  have hA : A.IsHermitian := by
    rw [← hsq]; show (B * B)ᴴ = B * B; rw [Matrix.conjTranspose_mul, hB.isHermitian.eq]
  let ev := hB.isHermitian.eigenvalues
  have hbasis : ∀ i : n, cfc Real.sqrt A *ᵥ ⇑(hB.isHermitian.eigenvectorBasis i) =
      B *ᵥ ⇑(hB.isHermitian.eigenvectorBasis i) := fun i => by
    let v : n → ℂ := ⇑(hB.isHermitian.eigenvectorBasis i)
    have hBv : B *ᵥ v = (ev i : ℂ) • v := by
      simpa [v, ev, RCLike.real_smul_eq_coe_smul] using hB.isHermitian.mulVec_eigenvectorBasis i
    have hAv : A *ᵥ v = ((ev i ^ 2 : ℝ) : ℂ) • v := by
      calc A *ᵥ v = (B * B) *ᵥ v := by rw [← hsq]
        _ = B *ᵥ (B *ᵥ v) := (Matrix.mulVec_mulVec v B B).symm
        _ = B *ᵥ ((ev i : ℂ) • v) := by rw [hBv]
        _ = (ev i : ℂ) • (B *ᵥ v) := Matrix.mulVec_smul B _ v
        _ = ((ev i ^ 2 : ℝ) : ℂ) • v := by rw [hBv, smul_smul]; push_cast; ring_nf
    rw [TC.cfc_eq_sum_specProj hA Real.sqrt, Matrix.sum_mulVec]
    have hterm : ∀ ℓ : ℝ,
        ((Real.sqrt ℓ : ℂ) • TC.specProj A ℓ) *ᵥ v =
          (ev i : ℂ) • (TC.specProj A ℓ *ᵥ v) := fun ℓ => by
      rw [Matrix.smul_mulVec]
      by_cases hℓ : ℓ = ev i ^ 2
      · subst hℓ; rw [Real.sqrt_sq (hB.eigenvalues_nonneg i)]
      · have h0 : TC.specProj A ℓ *ᵥ v = 0 := by
          have h1 : (ℓ : ℂ) • (TC.specProj A ℓ *ᵥ v) =
              ((ev i ^ 2 : ℝ) : ℂ) • (TC.specProj A ℓ *ᵥ v) := by
            calc (ℓ : ℂ) • (TC.specProj A ℓ *ᵥ v)
                = ((ℓ : ℂ) • TC.specProj A ℓ) *ᵥ v := (Matrix.smul_mulVec _ _ _).symm
              _ = (TC.specProj A ℓ * A) *ᵥ v := by rw [TC.specProj_mul hA ℓ]
              _ = TC.specProj A ℓ *ᵥ (A *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
              _ = TC.specProj A ℓ *ᵥ (((ev i ^ 2 : ℝ) : ℂ) • v) := by rw [hAv]
              _ = ((ev i ^ 2 : ℝ) : ℂ) • (TC.specProj A ℓ *ᵥ v) := Matrix.mulVec_smul _ _ _
          have hsub : ((ℓ - ev i ^ 2 : ℝ) : ℂ) • (TC.specProj A ℓ *ᵥ v) = 0 := by
            rw [Complex.ofReal_sub, sub_smul, h1, sub_self]
          exact (smul_eq_zero.mp hsub).resolve_left
            (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hℓ))
        rw [h0, smul_zero, smul_zero]
    calc ∑ ℓ ∈ TC.specVals A, ((Real.sqrt ℓ : ℂ) • TC.specProj A ℓ) *ᵥ v
        = ∑ ℓ ∈ TC.specVals A, (ev i : ℂ) • (TC.specProj A ℓ *ᵥ v) :=
          Finset.sum_congr rfl fun ℓ _ => hterm ℓ
      _ = (ev i : ℂ) • ((∑ ℓ ∈ TC.specVals A, TC.specProj A ℓ) *ᵥ v) := by
          rw [← Finset.smul_sum, ← Matrix.sum_mulVec]
      _ = B *ᵥ v := by rw [TC.sum_specProj hA, Matrix.one_mulVec, hBv]
  symm
  ext a b
  have hcol : cfc Real.sqrt A *ᵥ Pi.single b 1 = B *ᵥ Pi.single b 1 := by
    have hexp : WithLp.toLp 2 (Pi.single b (1 : ℂ)) =
        ∑ i : n, hB.isHermitian.eigenvectorBasis.repr (WithLp.toLp 2 (Pi.single b 1)) i •
          hB.isHermitian.eigenvectorBasis i :=
      (hB.isHermitian.eigenvectorBasis.sum_repr _).symm
    have hexp' : Pi.single b (1 : ℂ) =
        ∑ i : n, hB.isHermitian.eigenvectorBasis.repr (WithLp.toLp 2 (Pi.single b 1)) i •
          ⇑(hB.isHermitian.eigenvectorBasis i) := by
      have := congrArg WithLp.ofLp hexp
      simpa using this
    rw [hexp', Matrix.mulVec_sum, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hbasis i]
  simpa [Matrix.mulVec_single_one] using congrFun hcol a

private theorem commute_ordSignProj_outField_op {k : ℕ} (b : Bool) (f : Fin 2)
    (A : CMatrix (TC.Dat k)) :
    Commute (ordSignProj k b f)
      (((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op A) := by
  show _ * _ = _ * _
  ext c' c
  simp only [ordSignProj, Matrix.diagonal_mul, Matrix.mul_diagonal, TC.Lens.op_apply, TC.Lens.link]
  cases h1 : (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get c' with
  | none => simp
  | some v' =>
    cases h2 : (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get c with
    | none => simp
    | some v =>
      simp only [Option.elim_some]
      split_ifs with heq
      · cases c' with
        | none => simp [TC.Lens.option, TC.HasData.outField] at h1
        | some s' =>
          cases c with
          | none => simp [TC.Lens.option, TC.HasData.outField] at h2
          | some s =>
            cases s' with
            | inl l' =>
              cases l' <;> cases s with
              | inl l =>
                cases l <;>
                  simp [TC.Lens.option, TC.HasData.outField, TC.Lens.sum, LC.Lab2.vField,
                    ordPart, sideLab] at heq ⊢ <;>
                  try (split_ifs <;> simp_all [mul_comm])
              | inr l =>
                cases l <;>
                  simp [TC.Lens.option, TC.HasData.outField, TC.Lens.sum, LC.Lab2.vField,
                    ordPart, sideLab] at heq ⊢
            | inr l' =>
              cases l' <;> cases s with
              | inl l =>
                cases l <;>
                  simp [TC.Lens.option, TC.HasData.outField, TC.Lens.sum, LC.Lab2.vField,
                    ordPart, sideLab] at heq ⊢
              | inr l =>
                cases l <;>
                  simp [TC.Lens.option, TC.HasData.outField, TC.Lens.sum, LC.Lab2.vField,
                    ordPart, sideLab] at heq ⊢ <;>
                  try (split_ifs <;> simp_all [mul_comm])
      · simp

end LAppSignedLAux

theorem commute_slotSignOp_op1 (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (s : Fin P.L) (addr : TC.Addr P.L)
    (A : CMatrix (TC.Dat k)) :
    Commute (slotSignOp P R s)
      ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 addr A) := by
  by_cases hne : addr ≠ .slotIn s ∧ addr ≠ .slotOut s
  · exact (commute_op1_envRegOp_of_ne P oL rL hoL hrL hne A (ordSignOp k)).symm
  · push_neg at hne
    by_cases hi : addr = .slotIn s
    · subst hi
      rw [slotSignOp, slotSignOpCfg, LAppSignedLAux.op1_slotIn_eq_envRegOp']
      show envRegOp s _ * envRegOp s _ = envRegOp s _ * envRegOp s _
      rw [← envRegOp_mul, ← envRegOp_mul, (LAppSignedLAux.ordSignOp_commute_inField A).eq]
    · have ho : addr = .slotOut s := hne hi
      subst ho
      rw [slotSignOp, slotSignOpCfg, LAppSignedLAux.op1_slotOut_eq_envRegOp']
      show envRegOp s _ * envRegOp s _ = envRegOp s _ * envRegOp s _
      rw [← envRegOp_mul, ← envRegOp_mul, (LAppSignedLAux.ordSignOp_commute_outField A).eq]

theorem commute_slotSignOp_EstSample (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (i : Fin P.L) {s t : Fin P.L} (hst : s ≠ t)
    (r : SampleSeq P.L des) :
    Commute (slotSignOp P R i)
      (EstSample (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL)
        des P.pattern a s t r) := by
  rw [EstSample_eq_pauli_sum _ des P.pattern a hst r]
  refine Commute.smul_right ?_ _
  refine Commute.sum_right _ _ _ fun M _ => ?_
  exact (commute_slotSignOp_op1 P R oL rL hoL hrL i (.slotOut s) _).mul_right
    (commute_slotSignOp_op1 P R oL rL hoL hrL i (.slotOut t) _)

theorem commute_ordSideOp_LtSample (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (M : CMatrix (TC.Dat k))
    (t : Fin P.L) (r : SampleSeq P.L des) :
    Commute (ordSideOp P R k t) (LtSample P R oL rL hoL hrL des a M t r) := by
  unfold LtSample LtCfg
  refine Commute.sum_right _ _ _ fun s hs => ?_
  have hst : s ≠ t := ne_of_lt (Finset.mem_filter.mp hs).2.2.1
  refine Commute.smul_right ?_ _
  have hc1 : Commute (ordSideOp P R k t) (slotSignOpCfg (k := k) (X := Out × P.Junk) (R := R) s) :=
    envRegOp_commute hst.symm _ _
  have hc2 : Commute (ordSideOp P R k t) (envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp (P.pattern s) 1)) :=
    envRegOp_commute hst.symm _ _
  have hc3 : Commute (ordSideOp P R k t)
      ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 (.slotIn s)
        (Ui des P.pattern a s r M)) :=
    commute_ordSideOp_op1 P oL rL hoL hrL t (.slotIn s) _
  have hc4 : Commute (ordSideOp P R k t)
      (EstSample (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL)
        des P.pattern a s t r) :=
    commute_ordSideOp_EstSample P oL rL hoL hrL des P.pattern a t hst r
  exact ((hc1.mul_right hc2).mul_right hc3).mul_right hc4

theorem commute_Ji_LtSample (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (M : CMatrix (TC.Dat k))
    (t : Fin P.L) (r : SampleSeq P.L des) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    Commute (Ji ℛ des P.pattern a t r .ref) (LtSample P R oL rL hoL hrL des a M t r) := by
  intro ℛ
  rw [Ji_eq_pauli_sum ℛ des P.pattern a t r (by simp : (TC.Addr.ref : TC.Addr P.L) ≠ .slotIn t)]
  refine Commute.smul_left (Commute.sum_left _ _ _ fun H _ => ?_) _
  have hcomm_addr : ∀ d : TC.Addr P.L, (d = .ref ∨ d = .slotIn t) →
      ∀ A : CMatrix (TC.Dat k), Commute (ℛ.op1 d A) (LtSample P R oL rL hoL hrL des a M t r) := by
    intro d hd A
    unfold LtSample LtCfg
    refine Commute.sum_right _ _ _ fun s hs => ?_
    have hst : s ≠ t := ne_of_lt (Finset.mem_filter.mp hs).2.2.1
    have hne_in : d ≠ .slotIn s := by rcases hd with rfl | rfl <;> simp [hst.symm]
    have hne_out_s : d ≠ .slotOut s := by rcases hd with rfl | rfl <;> simp
    have hne_out_t : d ≠ .slotOut t := by rcases hd with rfl | rfl <;> simp
    refine Commute.smul_right ?_ _
    have hc1 := commute_op1_envRegOp_of_ne P oL rL hoL hrL ⟨hne_in, hne_out_s⟩ A (ordSignOp k)
    have hc2 := commute_op1_envRegOp_of_ne P oL rL hoL hrL ⟨hne_in, hne_out_s⟩ A (ordPairOp (P.pattern s) 1)
    have hc3 := ℛ.op1_commute hne_in A (Ui des P.pattern a s r M)
    have hc4 : Commute (ℛ.op1 d A) (EstSample ℛ des P.pattern a s t r) := by
      rw [EstSample_eq_pauli_sum ℛ des P.pattern a hst r]
      refine Commute.smul_right (Commute.sum_right _ _ _ fun N _ => ?_) _
      exact (ℛ.op1_commute hne_out_s A _).mul_right (ℛ.op1_commute hne_out_t A _)
    exact ((hc1.mul_right hc2).mul_right hc3).mul_right hc4
  exact (hcomm_addr .ref (Or.inl rfl) _).mul_left (hcomm_addr (.slotIn t) (Or.inr rfl) _)

end OnOut

end SignAndLt

/-! ### Binary POVM + survivor filter + sign-reading device for `L_t(M)` (`[H21]` (1)–(3)) -/

section SignedLDevice

variable {k L : ℕ}

/-- Record of the `L_t(M)` measurement at one slot: sample outcome, survivor discard, or survival
with POVM sign bit `b : Fin 2` and ordinary sign bit `f : Fin 2` (combined sign `b + f`). -/
inductive SignedLRec (des : Design (TC.Dat k)) : Type
  | sampled (ku kv : Fin des.K)
  | discard
  | survive (b f : Fin 2)
  deriving DecidableEq, Fintype

/-- Forget `SignedLRec` to the underlying sample record `SampleRec`. -/
def SignedLRec.sample {des : Design (TC.Dat k)} : SignedLRec des → SampleRec des
  | .sampled ku kv => some (ku, kv)
  | .discard => none
  | .survive _ _ => none

/-- Record augmenting `SignedLRec` with the single-register directional test `|w⟩⟨w|` on `v_s`. -/
inductive SignedLDirRec (des : Design (TC.Dat k)) : Type
  | sampled (ku kv : Fin des.K)
  | discard
  | survMiss (b f : Fin 2)
  | survHit (b f : Fin 2)
  deriving DecidableEq, Fintype

def SignedLDirRec.toSignedL {des : Design (TC.Dat k)} : SignedLDirRec des → SignedLRec des
  | .sampled ku kv => .sampled ku kv
  | .discard => .discard
  | .survMiss b f => .survive b f
  | .survHit b f => .survive b f

def SignedLDirRec.sample {des : Design (TC.Dat k)} (x : SignedLDirRec des) : SampleRec des :=
  x.toSignedL.sample

/-- Normalization constant `cL = 12 * (25 / 16) = 75 / 4` absorbing both `‖Ui(M)‖ ≤ 12` and
`(avg Cv_s).re⁻² ≤ (5 / 4)² = 25 / 16` (for `‖M‖ ≤ 1`, `lam ≤ 1 / 8`). -/
def cL : ℝ := 75 / 4

/-- Hermitian operator `α_s = ((avg C_s^v)⁻² / cL) • 𝒰_s(M)` measured by the binary POVM on `u_s`. -/
def signedAlpha (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (M : CMatrix (TC.Dat k)) (s : Fin L) (r : SampleSeq L des) : CMatrix (TC.Dat k) :=
  (((avg (Cv des pat a s r)).re⁻¹ ^ 2 / cL : ℝ) : ℂ) • Ui des pat a s r M

theorem signedAlpha_isHermitian (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (s : Fin L) (r : SampleSeq L des) :
    (signedAlpha des pat a M s r).IsHermitian := by
  unfold signedAlpha Ui calibU
  show (((((avg (Cv des pat a s r)).re⁻¹ ^ 2 / cL : ℝ) : ℂ) •
      ((calibScalar (Cu des pat a s r) : ℂ) • (Cu des pat a s r * M * Cu des pat a s r)))ᴴ = _)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, (Cu_posDef des pat a s r).isHermitian.eq, hM.eq, Matrix.mul_assoc]
  simp

theorem norm_signedAlpha_le_one (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM_norm : ‖M‖ ≤ 1) (s : Fin L) (r : SampleSeq L des) :
    ‖signedAlpha des pat a M s r‖ ≤ 1 := by
  have havg := avg_Ci_ge des pat a ha hlam0 hbd .v s r
  have hpos : (0 : ℝ) < (1 + 2 * lam)⁻¹ := by positivity
  have hinv_le : (avg (Cv des pat a s r)).re⁻¹ ≤ 5 / 4 := by
    have h1 := inv_anti₀ hpos havg
    rw [inv_inv] at h1
    change (avg (Cv des pat a s r)).re⁻¹ ≤ 1 + 2 * lam at h1
    linarith
  have hinv_nn : 0 ≤ (avg (Cv des pat a s r)).re⁻¹ :=
    inv_nonneg.mpr (le_trans hpos.le havg)
  have hsq : (avg (Cv des pat a s r)).re⁻¹ ^ 2 ≤ 25 / 16 := by nlinarith
  have hUi : ‖Ui des pat a s r M‖ ≤ 12 :=
    (norm_Ui_le des pat a ha hlam0 hlam8 hbd s r M).trans (by linarith)
  rw [signedAlpha, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by unfold cL; norm_num))]
  calc (avg (Cv des pat a s r)).re⁻¹ ^ 2 / cL * ‖Ui des pat a s r M‖
      ≤ (25 / 16) / (75 / 4) * 12 := by
        unfold cL
        exact mul_le_mul (div_le_div_of_nonneg_right hsq (by norm_num)) hUi
          (norm_nonneg _) (by norm_num)
    _ = 1 := by norm_num

namespace LAppSignedLAux

theorem signedLKrausU_arg_posSemidef {k L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (s : Fin L) (r : SampleSeq L des) (b : Fin 2) :
    (((2⁻¹ : ℝ) : ℂ) • (1 + (LC.flowSign b : ℂ) • signedAlpha des pat a M s r)).PosSemidef := by
  have hαH := signedAlpha_isHermitian des pat a hM s r
  have hαN := norm_signedAlpha_le_one des pat a ha hlam0 hlam8 hbd hM_norm s r
  have hpm := neg_smul_one_le_of_norm_le hαH hαN
  have hpos1 : (1 + (LC.flowSign b : ℂ) • signedAlpha des pat a M s r).PosSemidef := by
    fin_cases b
    · simp only [Fin.zero_eta, LC.flowSign_zero, Complex.ofReal_one, one_smul]
      have h := Matrix.le_iff.mp hpm.1
      rw [show (1 : CMatrix (TC.Dat k)) + signedAlpha des pat a M s r =
          signedAlpha des pat a M s r - (-1 : ℂ) • (1 : CMatrix (TC.Dat k)) by
        simp [sub_eq_add_neg, add_comm]]
      simpa only [neg_smul, one_smul] using h
    · simp only [Fin.mk_one, LC.flowSign_one, Complex.ofReal_neg, Complex.ofReal_one,
        neg_smul, one_smul]
      have h := Matrix.le_iff.mp hpm.2
      simpa only [one_smul, ← sub_eq_add_neg] using h
  exact hpos1.smul (Complex.zero_le_real.mpr (by norm_num))

end LAppSignedLAux

/-- Kraus operator `√((I + (-1)^b α_s) / 2)` of the binary POVM on `u_s`. -/
def signedLKrausU (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (M : CMatrix (TC.Dat k)) (s : Fin L) (r : SampleSeq L des) (b : Fin 2) : CMatrix (TC.Dat k) :=
  cfc Real.sqrt (((2⁻¹ : ℝ) : ℂ) • (1 + (LC.flowSign b : ℂ) • signedAlpha des pat a M s r))

theorem signedLKrausU_complete (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (s : Fin L) (r : SampleSeq L des) :
    ∑ b : Fin 2, (signedLKrausU des pat a M s r b)ᴴ * signedLKrausU des pat a M s r b = 1 := by
  have hsq : ∀ b : Fin 2, (signedLKrausU des pat a M s r b)ᴴ * signedLKrausU des pat a M s r b =
      ((2⁻¹ : ℝ) : ℂ) • (1 + (LC.flowSign b : ℂ) • signedAlpha des pat a M s r) := fun b => by
    unfold signedLKrausU
    rw [(TC.cfc_sqrt_posSemidef _).isHermitian.eq,
      TC.cfc_sqrt_mul_self (LAppSignedLAux.signedLKrausU_arg_posSemidef
        des pat a ha hlam0 hlam8 hbd hM hM_norm s r b)]
  simp_rw [hsq]
  rw [Fin.sum_univ_two, LC.flowSign_zero, LC.flowSign_one]
  ext i j; simp; ring

theorem signedLKrausU_diff (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (s : Fin L) (r : SampleSeq L des) :
    (signedLKrausU des pat a M s r 0)ᴴ * signedLKrausU des pat a M s r 0 -
        (signedLKrausU des pat a M s r 1)ᴴ * signedLKrausU des pat a M s r 1 =
      signedAlpha des pat a M s r := by
  have hsq : ∀ b : Fin 2, (signedLKrausU des pat a M s r b)ᴴ * signedLKrausU des pat a M s r b =
      ((2⁻¹ : ℝ) : ℂ) • (1 + (LC.flowSign b : ℂ) • signedAlpha des pat a M s r) := fun b => by
    unfold signedLKrausU
    rw [(TC.cfc_sqrt_posSemidef _).isHermitian.eq,
      TC.cfc_sqrt_mul_self (LAppSignedLAux.signedLKrausU_arg_posSemidef
        des pat a ha hlam0 hlam8 hbd hM hM_norm s r b)]
  rw [hsq 0, hsq 1, LC.flowSign_zero, LC.flowSign_one]
  ext i j; simp; ring

/-- Step Kraus operator of the binary POVM on `u_s`, survivor filter `C_s^v / 2` on `v_s`, and
ordinary-sign readout `f` (applied after `sampleDevice`). -/
def signedLStepKraus (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (M : CMatrix (TC.Dat k)) (mask : Fin L → Bool) (s : Fin L) (r : SampleSeq L des) :
    SignedLRec des → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))
  | .sampled _ _ => 1
  | .discard =>
      if mask s then
        let Fv := (2⁻¹ : ℂ) • Cv des pat a s r
        let Fv_fail := cfc Real.sqrt ((1 : CMatrix (TC.Dat k)) - Fvᴴ * Fv)
        ordPairOp (pat s) ((1 : CMatrix (TC.Dat k)) ⊗ₖ Fv_fail) + (1 - ordPairOp (pat s) 1)
      else 1
  | .survive b f =>
      if mask s then
        let Fv := (2⁻¹ : ℂ) • Cv des pat a s r
        ordSignProj k (pat s) f * ordPairOp (pat s) (signedLKrausU des pat a M s r b ⊗ₖ Fv)
      else 0

theorem signedLStepKraus_fiber_complete (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin L → Bool) (s : Fin L) (r : SampleSeq L des) :
    ∑ x ∈ Finset.univ.filter (fun x : SignedLRec des => x.sample = r s),
        (signedLStepKraus des pat a M mask s r x)ᴴ *
          signedLStepKraus des pat a M mask s r x = 1 := by
  cases hrs : r s with
  | some p =>
    rcases p with ⟨ku, kv⟩
    have hf : Finset.univ.filter (fun x : SignedLRec des => x.sample = some (ku, kv)) =
        {.sampled ku kv} := by
      ext x; cases x <;> simp [SignedLRec.sample]
    rw [hf, Finset.sum_singleton]
    simp [signedLStepKraus]
  | none =>
    have hf : Finset.univ.filter (fun x : SignedLRec des => x.sample = none) =
        insert .discard (Finset.univ.image fun bf : Fin 2 × Fin 2 => SignedLRec.survive bf.1 bf.2) := by
      ext x; cases x <;> simp [SignedLRec.sample]
    have hnot : (SignedLRec.discard : SignedLRec des) ∉
        Finset.univ.image (fun bf : Fin 2 × Fin 2 => SignedLRec.survive bf.1 bf.2) := by
      simp
    have hinj : Function.Injective (fun bf : Fin 2 × Fin 2 => (SignedLRec.survive bf.1 bf.2 : SignedLRec des)) := by
      rintro ⟨b₁, f₁⟩ ⟨b₂, f₂⟩ h; cases h; rfl
    rw [hf, Finset.sum_insert hnot, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    by_cases hm : mask s = true
    · set Fv : CMatrix (TC.Dat k) := (2⁻¹ : ℂ) • Cv des pat a s r
      have hsurv : ∑ bf : Fin 2 × Fin 2,
          (signedLStepKraus des pat a M mask s r (.survive bf.1 bf.2))ᴴ *
            signedLStepKraus des pat a M mask s r (.survive bf.1 bf.2) =
          (ordPairOp (pat s) ((1 : CMatrix (TC.Dat k)) ⊗ₖ Fv))ᴴ *
            ordPairOp (pat s) ((1 : CMatrix (TC.Dat k)) ⊗ₖ Fv) := by
        have hterm : ∀ b f : Fin 2,
            (signedLStepKraus des pat a M mask s r (.survive b f))ᴴ *
              signedLStepKraus des pat a M mask s r (.survive b f) =
            ordSignProj k (pat s) f *
              ordPairOp (pat s) (((signedLKrausU des pat a M s r b)ᴴ *
                signedLKrausU des pat a M s r b) ⊗ₖ (Fvᴴ * Fv)) := fun b f => by
          simp only [signedLStepKraus, hm, if_true, Fv, Matrix.conjTranspose_mul,
            (ordSignProj_isHermitian k (pat s) f).eq]
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ordSignProj k (pat s) f),
            ordSignProj_mul_ordSignProj, if_pos rfl,
            (commute_ordSignProj_ordPairOp (pat s) (pat s) f _).eq,
            ordPairOp_conjTranspose, ← Matrix.mul_assoc (ordPairOp (pat s) _),
            ← ordPairOp_mul, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
            (commute_ordSignProj_ordPairOp (pat s) (pat s) f _).symm.eq]
        rw [Fintype.sum_prod_type]
        simp_rw [hterm]
        have hsum_f : ∑ f : Fin 2, ordSignProj k (pat s) f = ordPairOp (pat s) 1 := by
          rw [Fin.sum_univ_two, ordSignProj_add]
        rw [Finset.sum_comm]
        have hinner_b : ∀ f : Fin 2,
            (∑ b : Fin 2, ordSignProj k (pat s) f *
              ordPairOp (pat s) (((signedLKrausU des pat a M s r b)ᴴ *
                signedLKrausU des pat a M s r b) ⊗ₖ (Fvᴴ * Fv))) =
            ordSignProj k (pat s) f *
              ordPairOp (pat s) ((1 : CMatrix (TC.Dat k)) ⊗ₖ (Fvᴴ * Fv)) := fun f => by
          rw [← Finset.mul_sum]; congr 1
          have hadd : ∑ b : Fin 2,
              ordPairOp (pat s) (((signedLKrausU des pat a M s r b)ᴴ *
                signedLKrausU des pat a M s r b) ⊗ₖ (Fvᴴ * Fv)) =
              ordPairOp (pat s) ((∑ b : Fin 2, (signedLKrausU des pat a M s r b)ᴴ *
                signedLKrausU des pat a M s r b) ⊗ₖ (Fvᴴ * Fv)) := by
            rw [Fin.sum_univ_two, Fin.sum_univ_two, ← ordPairOp_add, ← Matrix.add_kronecker]
          rw [hadd, signedLKrausU_complete des pat a ha hlam0 hlam8 hbd hM hM_norm s r]
        calc ∑ f : Fin 2, ∑ b : Fin 2, ordSignProj k (pat s) f *
                ordPairOp (pat s) (((signedLKrausU des pat a M s r b)ᴴ *
                  signedLKrausU des pat a M s r b) ⊗ₖ (Fvᴴ * Fv))
            = ∑ f : Fin 2, ordSignProj k (pat s) f *
                ordPairOp (pat s) ((1 : CMatrix (TC.Dat k)) ⊗ₖ (Fvᴴ * Fv)) :=
              Finset.sum_congr rfl fun f _ => hinner_b f
          _ = (∑ f : Fin 2, ordSignProj k (pat s) f) *
                ordPairOp (pat s) ((1 : CMatrix (TC.Dat k)) ⊗ₖ (Fvᴴ * Fv)) :=
              (Finset.sum_mul ..).symm
          _ = (ordPairOp (pat s) ((1 : CMatrix (TC.Dat k)) ⊗ₖ Fv))ᴴ *
                ordPairOp (pat s) ((1 : CMatrix (TC.Dat k)) ⊗ₖ Fv) := by
              rw [hsum_f, ordPairOp_one_mul, ordPairOp_conjTranspose, ← ordPairOp_mul,
                Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
                Matrix.one_mul]
      rw [hsurv]
      simp only [signedLStepKraus, hm, if_true]
      have hFv_le : Fvᴴ * Fv ≤ (1 : CMatrix (TC.Dat k)) := by
        have hCvN : ‖Cv des pat a s r‖ ≤ 2 := norm_Ci_le des pat a .v s r
        have hFvN : ‖Fv‖ ≤ 1 := by
          rw [show Fv = (2⁻¹ : ℂ) • Cv des pat a s r from rfl, norm_smul,
            show ‖(2⁻¹ : ℂ)‖ = 2⁻¹ by norm_num]
          linarith
        rw [Matrix.le_iff]
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          (Matrix.isHermitian_one.sub (Matrix.isHermitian_conjTranspose_mul_self Fv)) fun v => ?_
        rw [Matrix.sub_mulVec, dotProduct_sub, Complex.nonneg_iff]
        refine ⟨?_, ?_⟩
        · rw [Complex.sub_re, sub_nonneg, Matrix.one_mulVec,
            LAppSignedLAAux.re_star_dotProduct_self' v,
            show (star v ⬝ᵥ (Fvᴴ * Fv) *ᵥ v).re = ∑ i, ‖(Fv *ᵥ v) i‖ ^ 2 by
              rw [← LAppSignedLAAux.re_star_dotProduct_self' (Fv *ᵥ v), Matrix.star_mulVec,
                ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]]
          have h := Matrix.l2_opNorm_mulVec Fv (WithLp.toLp 2 v)
          have hsq : ∑ i, ‖(Fv *ᵥ v) i‖ ^ 2 ≤ (‖Fv‖ * ‖WithLp.toLp 2 v‖) ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) h 2
            rwa [EuclideanSpace.norm_sq_eq] at this
          rw [mul_pow, EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v)] at hsq
          have hnorm_sq : ‖Fv‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg Fv, hFvN]
          exact hsq.trans (mul_le_of_le_one_left
            (Finset.sum_nonneg fun i _ => sq_nonneg ‖v i‖) hnorm_sq)
        · rw [← dotProduct_sub, ← Matrix.sub_mulVec]
          exact ((Matrix.isHermitian_one.sub
            (Matrix.isHermitian_conjTranspose_mul_self Fv)).im_star_dotProduct_mulVec_self v).symm
      have hkron_sub : ∀ (A B : CMatrix (TC.Dat k)),
          (1 : CMatrix (TC.Dat k)) ⊗ₖ (A - B) =
            (1 : CMatrix (TC.Dat k)) ⊗ₖ A - (1 : CMatrix (TC.Dat k)) ⊗ₖ B := by
        intro A B; ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [Matrix.kroneckerMap_apply, mul_sub]
      have hkron_le : ((1 : CMatrix (TC.Dat k)) ⊗ₖ Fv)ᴴ * ((1 : CMatrix (TC.Dat k)) ⊗ₖ Fv) ≤
          (1 : CMatrix (TC.Dat k × TC.Dat k)) := by
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
          Matrix.one_mul, Matrix.le_iff, ← Matrix.one_kronecker_one, ← hkron_sub]
        exact Matrix.PosSemidef.one.kronecker (Matrix.le_iff.mp hFv_le)
      have h1F : ((1 : CMatrix (TC.Dat k)) ⊗ₖ
            cfc Real.sqrt ((1 : CMatrix (TC.Dat k)) - Fvᴴ * Fv)) =
          cfc Real.sqrt ((1 : CMatrix (TC.Dat k × TC.Dat k)) -
            ((1 : CMatrix (TC.Dat k)) ⊗ₖ Fv)ᴴ * ((1 : CMatrix (TC.Dat k)) ⊗ₖ Fv)) := by
        have hsub : (1 : CMatrix (TC.Dat k × TC.Dat k)) -
            ((1 : CMatrix (TC.Dat k)) ⊗ₖ Fv)ᴴ * ((1 : CMatrix (TC.Dat k)) ⊗ₖ Fv) =
            (1 : CMatrix (TC.Dat k)) ⊗ₖ ((1 : CMatrix (TC.Dat k)) - Fvᴴ * Fv) := by
          rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
            Matrix.one_mul, ← Matrix.one_kronecker_one, ← hkron_sub]
        rw [hsub]
        have hpsd := Matrix.le_iff.mp hFv_le
        have hR := TC.cfc_sqrt_posSemidef ((1 : CMatrix (TC.Dat k)) - Fvᴴ * Fv)
        have hsq : ((1 : CMatrix (TC.Dat k)) ⊗ₖ
              cfc Real.sqrt ((1 : CMatrix (TC.Dat k)) - Fvᴴ * Fv)) *
            ((1 : CMatrix (TC.Dat k)) ⊗ₖ
              cfc Real.sqrt ((1 : CMatrix (TC.Dat k)) - Fvᴴ * Fv)) =
            (1 : CMatrix (TC.Dat k)) ⊗ₖ ((1 : CMatrix (TC.Dat k)) - Fvᴴ * Fv) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, TC.cfc_sqrt_mul_self hpsd]
        have hpsdl : ((1 : CMatrix (TC.Dat k)) ⊗ₖ
            cfc Real.sqrt ((1 : CMatrix (TC.Dat k)) - Fvᴴ * Fv)).PosSemidef :=
          Matrix.PosSemidef.one.kronecker (TC.cfc_sqrt_posSemidef _)
        exact LAppSignedLAux.cfc_sqrt_unique_local hpsdl hsq
      rw [show cfc Real.sqrt ((1 : CMatrix (TC.Dat k)) - Fvᴴ * Fv) = _ from rfl]
      rw [h1F]
      exact ordPairSurv_complete (pat s) hkron_le
    · simp [signedLStepKraus, hm]

/-- Full Kraus operator of the sample + binary POVM + survivor filter + sign readout at slot `s`. -/
def signedLKraus (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (M : CMatrix (TC.Dat k)) (mask : Fin L → Bool) (s : Fin L)
    (r : Fin L → SignedLRec des) (x : SignedLRec des) :
    CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  signedLStepKraus des pat a M mask s (fun j => (r j).sample) x * regKraus des x.sample

/-- **The signed `L_t(M)` record device** (`[H21]` (1)–(2)). -/
def signedLDevice (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin L → Bool) :
    RecDevice L (LC.Lab2 k ⊕ LC.Lab2 k) (fun _ => SignedLRec des) where
  kraus := signedLKraus des pat a M mask
  adapted := by
    intro s r r' h
    funext x
    unfold signedLKraus
    have hsub : ∀ j : Fin L, j < s → (r j).sample = (r' j).sample := fun j hj => by rw [h j hj]
    have hCu := Cu_dependsBefore des pat a s (fun j => (r j).sample) (fun j => (r' j).sample) hsub
    have hCv := Cv_dependsBefore des pat a s (fun j => (r j).sample) (fun j => (r' j).sample) hsub
    cases x <;> simp [signedLStepKraus, signedLKrausU, signedAlpha, Ui, hCu, hCv]
  complete := by
    intro s r
    let rs : SampleSeq L des := fun j => (r j).sample
    have hpart : ∑ x : SignedLRec des, (signedLKraus des pat a M mask s r x)ᴴ *
          signedLKraus des pat a M mask s r x =
        ∑ y : SampleRec des, ∑ x ∈ Finset.univ.filter (fun x : SignedLRec des => x.sample = y),
          (signedLKraus des pat a M mask s r x)ᴴ * signedLKraus des pat a M mask s r x := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := SignedLRec.sample) (fun _ _ => Finset.mem_univ _)]
    rw [hpart]
    have hfib : ∀ y : SampleRec des,
        ∑ x ∈ Finset.univ.filter (fun x : SignedLRec des => x.sample = y),
          (signedLKraus des pat a M mask s r x)ᴴ * signedLKraus des pat a M mask s r x =
        (regKraus des y)ᴴ * regKraus des y := fun y => by
      have hterm : ∀ x ∈ Finset.univ.filter (fun x : SignedLRec des => x.sample = y),
          (signedLKraus des pat a M mask s r x)ᴴ * signedLKraus des pat a M mask s r x =
            (regKraus des y)ᴴ *
              ((signedLStepKraus des pat a M mask s (Function.update rs s y) x)ᴴ *
                signedLStepKraus des pat a M mask s (Function.update rs s y) x) *
              regKraus des y := fun x hx => by
        have hxy : x.sample = y := (Finset.mem_filter.mp hx).2
        have hsub : ∀ j : Fin L, j < s → rs j = Function.update rs s y j :=
          fun j hj => (Function.update_of_ne (ne_of_lt hj) y rs).symm
        have hCu := Cu_dependsBefore des pat a s rs (Function.update rs s y) hsub
        have hCv := Cv_dependsBefore des pat a s rs (Function.update rs s y) hsub
        have hstep : signedLStepKraus des pat a M mask s rs x =
            signedLStepKraus des pat a M mask s (Function.update rs s y) x := by
          cases x <;> simp [signedLStepKraus, signedLKrausU, signedAlpha, Ui, hCu, hCv]
        rw [signedLKraus, hxy, hstep, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum]
      have hcomp := signedLStepKraus_fiber_complete des pat a ha hlam0 hlam8 hbd hM hM_norm mask s
        (Function.update rs s y)
      rw [Function.update_self] at hcomp
      rw [hcomp, Matrix.mul_one]
    simp_rw [hfib]
    exact regKraus_complete des
  nonempty := fun _ => ⟨.discard⟩

/-- Step Kraus operator of the binary test `|w⟩⟨w|` on `v_s` (acting after `signedLDevice`). -/
def signedLDirStepKraus (des : Design (TC.Dat k)) (pat : Fin L → Bool) (w : TC.Dat k → ℂ)
    (s : Fin L) : SignedLDirRec des → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))
  | .sampled _ _ => 1
  | .discard => 1
  | .survMiss _ _ =>
      ordPairOp (pat s) (liftList .v ((1 : CMatrix (TC.Dat k)) - Matrix.vecMulVec w (star w)))
  | .survHit _ _ =>
      ordPairOp (pat s) (liftList .v (Matrix.vecMulVec w (star w)))

/-- Full Kraus operator of `signedLDevice` followed by `|w⟩⟨w|` on `v_s`. -/
def signedLDirKraus (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (M : CMatrix (TC.Dat k)) (mask : Fin L → Bool) (w : TC.Dat k → ℂ) (s : Fin L)
    (r : Fin L → SignedLDirRec des) (x : SignedLDirRec des) :
    CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  signedLDirStepKraus des pat w s x *
    signedLKraus des pat a M mask s (fun j => (r j).toSignedL) x.toSignedL

/-- **The signed `L_t(M)` directional-test device** (adds `|w⟩⟨w|` on `v_s` to `signedLDevice`). -/
def signedLDirDevice (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin L → Bool) {w : TC.Dat k → ℂ} (hw : star w ⬝ᵥ w = 1) :
    RecDevice L (LC.Lab2 k ⊕ LC.Lab2 k) (fun _ => SignedLDirRec des) where
  kraus := signedLDirKraus des pat a M mask w
  adapted := by
    intro s r r' h
    funext x
    unfold signedLDirKraus
    exact congrArg (signedLDirStepKraus des pat w s x * ·)
      (congrFun ((signedLDevice des pat a ha hlam0 hlam8 hbd hM hM_norm mask).adapted s
        (fun j => (r j).toSignedL) (fun j => (r' j).toSignedL) fun j hj => by dsimp only; rw [h j hj]) x.toSignedL)
  complete := by
    intro s r
    have hpart : ∑ x : SignedLDirRec des, (signedLDirKraus des pat a M mask w s r x)ᴴ *
          signedLDirKraus des pat a M mask w s r x =
        ∑ y : SignedLRec des,
          ∑ x ∈ Finset.univ.filter (fun x : SignedLDirRec des => x.toSignedL = y),
            (signedLDirKraus des pat a M mask w s r x)ᴴ *
              signedLDirKraus des pat a M mask w s r x := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := SignedLDirRec.toSignedL) (fun _ _ => Finset.mem_univ _)]
    rw [hpart]
    have hPwH : (Matrix.vecMulVec w (star w)).IsHermitian :=
      (Matrix.posSemidef_vecMulVec_self_star w).isHermitian
    have hPw2 : Matrix.vecMulVec w (star w) * Matrix.vecMulVec w (star w) =
        Matrix.vecMulVec w (star w) := by
      rw [Matrix.vecMulVec_mul_vecMulVec, hw, one_smul]
    have hproj_sum :
        (ordPairOp (pat s) (liftList .v ((1 : CMatrix (TC.Dat k)) - Matrix.vecMulVec w (star w))))ᴴ *
          ordPairOp (pat s) (liftList .v ((1 : CMatrix (TC.Dat k)) - Matrix.vecMulVec w (star w))) +
        (ordPairOp (pat s) (liftList .v (Matrix.vecMulVec w (star w))))ᴴ *
          ordPairOp (pat s) (liftList .v (Matrix.vecMulVec w (star w))) =
        ordPairOp (pat s) 1 := by
      have h1 : (1 - Matrix.vecMulVec w (star w))ᴴ * (1 - Matrix.vecMulVec w (star w)) =
          1 - Matrix.vecMulVec w (star w) := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPwH.eq, Matrix.sub_mul,
          Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
          hPw2, sub_self, sub_zero]
      have h2 : (Matrix.vecMulVec w (star w))ᴴ * Matrix.vecMulVec w (star w) =
          Matrix.vecMulVec w (star w) := by rw [hPwH.eq, hPw2]
      simp only [ordPairOp_conjTranspose, liftList_conjTranspose, ← ordPairOp_mul, ← liftList_mul,
        h1, h2, ← ordPairOp_add, ← liftList_add, sub_add_cancel, liftList_one]
    have hfib : ∀ y : SignedLRec des,
        ∑ x ∈ Finset.univ.filter (fun x : SignedLDirRec des => x.toSignedL = y),
          (signedLDirKraus des pat a M mask w s r x)ᴴ *
            signedLDirKraus des pat a M mask w s r x =
        (signedLKraus des pat a M mask s (fun j => (r j).toSignedL) y)ᴴ *
          signedLKraus des pat a M mask s (fun j => (r j).toSignedL) y := fun y => by
      cases y with
      | sampled ku kv =>
        have hf : Finset.univ.filter (fun x : SignedLDirRec des => x.toSignedL = .sampled ku kv) =
            {.sampled ku kv} := by ext x; cases x <;> simp [SignedLDirRec.toSignedL]
        rw [hf, Finset.sum_singleton]; simp [signedLDirKraus, signedLDirStepKraus, SignedLDirRec.toSignedL]
      | discard =>
        have hf : Finset.univ.filter (fun x : SignedLDirRec des => x.toSignedL = .discard) =
            {.discard} := by ext x; cases x <;> simp [SignedLDirRec.toSignedL]
        rw [hf, Finset.sum_singleton]; simp [signedLDirKraus, signedLDirStepKraus, SignedLDirRec.toSignedL]
      | survive b f =>
        have hf : Finset.univ.filter (fun x : SignedLDirRec des => x.toSignedL = .survive b f) =
            {.survMiss b f, .survHit b f} := by ext x; cases x <;> simp [SignedLDirRec.toSignedL]
        rw [hf, Finset.sum_pair (by intro h; cases h)]
        simp only [signedLDirKraus, signedLDirStepKraus, Matrix.conjTranspose_mul]
        have htr : (SignedLDirRec.survMiss b f : SignedLDirRec des).toSignedL = .survive b f := rfl
        have htr' : (SignedLDirRec.survHit b f : SignedLDirRec des).toSignedL = .survive b f := rfl
        rw [htr, htr']
        calc _ = (signedLKraus des pat a M mask s (fun j => (r j).toSignedL) (.survive b f))ᴴ *
              ((ordPairOp (pat s) (liftList .v (1 - Matrix.vecMulVec w (star w))))ᴴ *
                ordPairOp (pat s) (liftList .v (1 - Matrix.vecMulVec w (star w))) +
               (ordPairOp (pat s) (liftList .v (Matrix.vecMulVec w (star w))))ᴴ *
                ordPairOp (pat s) (liftList .v (Matrix.vecMulVec w (star w)))) *
              signedLKraus des pat a M mask s (fun j => (r j).toSignedL) (.survive b f) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = _ := by
              rw [hproj_sum]
              have hP : ordPairOp (pat s) 1 *
                  signedLKraus des pat a M mask s (fun j => (r j).toSignedL) (.survive b f) =
                signedLKraus des pat a M mask s (fun j => (r j).toSignedL) (.survive b f) := by
                unfold signedLKraus signedLStepKraus
                by_cases hm : mask s = true
                · simp only [hm, if_true]
                  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
                    (commute_ordSignProj_ordPairOp (pat s) (pat s) f 1).symm.eq,
                    Matrix.mul_assoc (ordSignProj k (pat s) f), ordPairOp_one_mul]
                · simp [hm]
              rw [Matrix.mul_assoc, hP]
    simp_rw [hfib]
    exact (signedLDevice des pat a ha hlam0 hlam8 hbd hM hM_norm mask).complete s
      (fun j => (r j).toSignedL)
  nonempty := fun _ => ⟨.discard⟩

theorem signedLDirDevice_refinesSample (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin L → Bool) {w : TC.Dat k → ℂ} (hw : star w ⬝ᵥ w = 1) :
    RefinesSample des (signedLDirDevice des pat a ha hlam0 hlam8 hbd hM hM_norm mask hw)
      (fun _ x => x.sample) := by
  intro j r ku kv
  have hf : Finset.univ.filter (fun x : SignedLDirRec des => x.sample = some (ku, kv)) =
      {.sampled ku kv} := by
    ext x; cases x <;> simp [SignedLDirRec.sample, SignedLDirRec.toSignedL, SignedLRec.sample]
  rw [hf, Finset.sum_singleton]
  simp [signedLDirDevice, signedLDirKraus, signedLDirStepKraus, signedLKraus,
    signedLStepKraus, SignedLDirRec.toSignedL, SignedLRec.sample]

/-- Surviving slots with combined sign `+1` (`b + f = 0`). -/
def signedLPosSlots {des : Design (TC.Dat k)} (rs : Fin L → SignedLRec des) : Finset (Fin L) :=
  Finset.univ.filter fun s : Fin L => ∃ b f : Fin 2, rs s = .survive b f ∧ b + f = 0

/-- Surviving slots with combined sign `-1` (`b + f = 1`). -/
def signedLNegSlots {des : Design (TC.Dat k)} (rs : Fin L → SignedLRec des) : Finset (Fin L) :=
  Finset.univ.filter fun s : Fin L => ∃ b f : Fin 2, rs s = .survive b f ∧ b + f = 1

/-- Output register addresses `v_s` of positive surviving slots. -/
def signedLPosAddrs {des : Design (TC.Dat k)} (rs : Fin L → SignedLRec des) :
    Finset (TC.Addr L) :=
  (signedLPosSlots rs).image TC.Addr.slotOut

/-- Output register addresses `v_s` of negative surviving slots. -/
def signedLNegAddrs {des : Design (TC.Dat k)} (rs : Fin L → SignedLRec des) :
    Finset (TC.Addr L) :=
  (signedLNegSlots rs).image TC.Addr.slotOut

theorem disjoint_signedLAddrs {des : Design (TC.Dat k)} (rs : Fin L → SignedLRec des) :
    Disjoint (signedLPosAddrs rs) (signedLNegAddrs rs) := by
  rw [Finset.disjoint_left]
  simp only [signedLPosAddrs, signedLNegAddrs, signedLPosSlots, signedLNegSlots,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro _ ⟨s, ⟨b₁, f₁, h₁, hs₁⟩, rfl⟩ ⟨s', ⟨b₂, f₂, h₂, hs₂⟩, hss⟩
  have hse : s' = s := TC.Addr.slotOut.inj hss
  subst hse
  rw [h₁] at h₂
  cases h₂
  rw [hs₁] at hs₂
  exact absurd hs₂ (by decide)

/-- Positive hit count of a `SignedLDirRec` sequence. -/
def signedLHitPos {des : Design (TC.Dat k)} (rd : Fin L → SignedLDirRec des) : ℕ :=
  (Finset.univ.filter fun s : Fin L => ∃ b f : Fin 2, rd s = .survHit b f ∧ b + f = 0).card

/-- Negative hit count of a `SignedLDirRec` sequence. -/
def signedLHitNeg {des : Design (TC.Dat k)} (rd : Fin L → SignedLDirRec des) : ℕ :=
  (Finset.univ.filter fun s : Fin L => ∃ b f : Fin 2, rd s = .survHit b f ∧ b + f = 1).card

/-- Signed hit indicator `Δ_s = (-1)^{b + f} 1_{survHit b f}` at slot `s`. -/
def signedLHitDiff {des : Design (TC.Dat k)} (s : Fin L) (rd : Fin L → SignedLDirRec des) : ℝ :=
  match rd s with
  | .survHit b f => LC.flowSign (b + f)
  | _ => 0

section OutAndRecovery

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]

/-- Joint measurement operator of `signedLStepKraus` on `LC.OmegaOut`. -/
def signedLOut (des : Design (TC.Dat k)) (a : ℝ) (M : CMatrix (TC.Dat k)) (mask : Fin P.L → Bool)
    (rs : Fin P.L → SignedLRec des) : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
  envTensorOut P R fun s =>
    signedLStepKraus des P.pattern a M mask s (fun j => (rs j).sample) (rs s)

/-- Joint directional-test operator of `signedLDirStepKraus` on `LC.OmegaOut`. -/
def signedLDirOut (des : Design (TC.Dat k)) (w : TC.Dat k → ℂ)
    (rd : Fin P.L → SignedLDirRec des) : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
  envTensorOut P R fun s => signedLDirStepKraus des P.pattern w s (rd s)

namespace LAppSignedLAux

private def envTensorOn' {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (S : Finset (Fin P.L))
    (K : Fin P.L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
  Matrix.of fun ω' ω =>
    if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ ∀ j, j ∉ S → ω'.2.2 j = ω.2.2 j then
      ∏ j ∈ S, K j (ω'.2.2 j) (ω.2.2 j)
    else 0

private theorem envTensorOn'_empty {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (K : Fin P.L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    envTensorOn' P R ∅ K = 1 := by
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  simp only [envTensorOn', Matrix.of_apply, Finset.notMem_empty, not_false_eq_true,
    forall_const, Finset.prod_empty, Matrix.one_apply, Prod.mk.injEq]
  have h : (∀ j, e' j = e j) ↔ e' = e := ⟨funext, fun he j => congrFun he j⟩
  simp only [h]

private theorem envTensorOn'_univ {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (K : Fin P.L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    envTensorOn' P R Finset.univ K = envTensorOut P R K := by
  ext ω' ω; simp [envTensorOn', envTensorOut]

private theorem envTensorOn'_insert {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] {j : Fin P.L} {S : Finset (Fin P.L)} (hj : j ∉ S)
    (K : Fin P.L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    envTensorOn' P R (insert j S) K =
      envRegOp (X := Out × P.Junk) (R := R) j (K j) * envTensorOn' P R S K := by
  ext ω' ω
  simp only [envTensorOn', Matrix.of_apply, Matrix.mul_apply, envRegOp_apply, Finset.prod_insert hj]
  let ω₀ : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) :=
    (ω'.1, ω'.2.1, Function.update ω'.2.2 j (ω.2.2 j))
  rw [Finset.sum_eq_single ω₀]
  · have hcond :
        (ω'.1 = ω₀.1 ∧ ω'.2.1 = ω₀.2.1 ∧
          Function.update ω'.2.2 j none = Function.update ω₀.2.2 j none) ∧
        (ω₀.1 = ω.1 ∧ ω₀.2.1 = ω.2.1 ∧ ∀ i, i ∉ S → ω₀.2.2 i = ω.2.2 i) ↔
        (ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ ∀ i, i ∉ insert j S → ω'.2.2 i = ω.2.2 i) := by
      simp only [ω₀, Function.update_idem, true_and, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, fun i ⟨hij, hiS⟩ => by simpa [Function.update_of_ne hij] using h3 i hiS⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, fun i hiS => ?_⟩
        by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne hij]; exact h3 i ⟨hij, hiS⟩
    by_cases h : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ ∀ i, i ∉ insert j S → ω'.2.2 i = ω.2.2 i
    · have ⟨ha, hb⟩ := hcond.2 h
      rw [if_pos h, if_pos ha, if_pos hb]
      congr 1
      · simp [ω₀]
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp [ω₀, Function.update_of_ne (fun e : i = j => hj (e ▸ hi))]
    · rw [if_neg h]
      by_cases ha : ω'.1 = ω₀.1 ∧ ω'.2.1 = ω₀.2.1 ∧
          Function.update ω'.2.2 j none = Function.update ω₀.2.2 j none
      · rw [if_pos ha, if_neg (fun hb => h (hcond.1 ⟨ha, hb⟩)), mul_zero]
      · rw [if_neg ha, zero_mul]
  · intro ω₁ _ hne
    by_cases ha : ω'.1 = ω₁.1 ∧ ω'.2.1 = ω₁.2.1 ∧
        Function.update ω'.2.2 j none = Function.update ω₁.2.2 j none
    · by_cases hb : ω₁.1 = ω.1 ∧ ω₁.2.1 = ω.2.1 ∧ ∀ i, i ∉ S → ω₁.2.2 i = ω.2.2 i
      · exfalso; apply hne
        refine Prod.ext ha.1.symm (Prod.ext ha.2.1.symm (funext fun i => ?_))
        by_cases hij : i = j
        · subst hij; simpa [ω₀] using hb.2.2 i hj
        · simpa [ω₀, Function.update_of_ne hij] using (congrFun ha.2.2 i).symm
      · rw [if_neg hb, mul_zero]
    · rw [if_neg ha, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem envTensorOn'_split_slot {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (j : Fin P.L)
    (K : Fin P.L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    envTensorOut P R K =
      envRegOp (X := Out × P.Junk) (R := R) j (K j) *
        envTensorOn' P R (Finset.univ.erase j) K := by
  conv_lhs => rw [← envTensorOn'_univ, ← Finset.insert_erase (Finset.mem_univ j)]
  exact envTensorOn'_insert P R (Finset.notMem_erase j _) K

private theorem envTensorOut_eq_zero' {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] {K : Fin P.L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))}
    {j : Fin P.L} (hj : K j = 0) : envTensorOut P R K = 0 := by
  ext ω' ω; simp only [envTensorOut, Matrix.of_apply, Matrix.zero_apply]
  split_ifs
  · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  · rfl

private theorem commute_envTensorOn' {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (S : Finset (Fin P.L))
    (K : Fin P.L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
    {B : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k))}
    (hB : ∀ j ∈ S, Commute B (envRegOp (X := Out × P.Junk) (R := R) j (K j))) :
    Commute B (envTensorOn' P R S K) := by
  induction S using Finset.induction_on with
  | empty => rw [envTensorOn'_empty]; exact Commute.one_right B
  | insert j S hj ih =>
    rw [envTensorOn'_insert P R hj]
    exact (hB j (Finset.mem_insert_self j S)).mul_right
      (ih fun i hi => hB i (Finset.mem_insert_of_mem hi))

private theorem envTensorOn'_congr {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (S : Finset (Fin P.L))
    {K K' : Fin P.L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))}
    (hK : ∀ j ∈ S, K j = K' j) : envTensorOn' P R S K = envTensorOn' P R S K' := by
  ext ω' ω; simp only [envTensorOn', Matrix.of_apply]
  split_ifs
  · exact Finset.prod_congr rfl fun j hj => by rw [hK j hj]
  · rfl

private theorem envTensorOut_conj_sum_on {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (des : Design (TC.Dat k)) (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin P.L → Bool) (r : SampleSeq P.L des)
    (T : Finset (Fin P.L))
    (A : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)))
    (hA : ∀ j ∈ T, ∀ N : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute A (envRegOp (X := Out × P.Junk) (R := R) j N)) :
    let F_rs := Finset.univ.filter
      (fun rs : Fin P.L → SignedLRec des => (fun j => (rs j).sample) = r)
    let K_on (rs : Fin P.L → SignedLRec des) :=
      envTensorOn' P R T fun j =>
        signedLStepKraus des P.pattern a M mask j r (rs j)
    ∑ rs ∈ F_rs.filter (fun rs => ∀ j, j ∉ T → rs j =
        match r j with | some (ku, kv) => .sampled ku kv | none => .discard),
      (K_on rs)ᴴ * A * K_on rs = A := by
  intro F_rs K_on
  induction T using Finset.induction_on with
  | empty =>
    have hcard : F_rs.filter (fun rs => ∀ j, j ∉ (∅ : Finset (Fin P.L)) → rs j =
        match r j with | some (ku, kv) => .sampled ku kv | none => .discard) =
        {fun j => match r j with | some (ku, kv) => .sampled ku kv | none => .discard} := by
      ext rs; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        not_false_eq_true, forall_const, Finset.mem_singleton, F_rs]
      constructor
      · intro h; funext j; exact h.2 j
      · intro h; subst h; refine ⟨funext fun j => ?_, fun _ => rfl⟩
        dsimp only; cases r j with | none => rfl | some p => cases p; rfl
    rw [hcard, Finset.sum_singleton]
    simp [K_on, envTensorOn'_empty]
  | @insert j T hj ih =>
    let S_old := F_rs.filter (fun rs => ∀ i, i ∉ T → rs i =
        match r i with | some (ku, kv) => .sampled ku kv | none => .discard)
    let S_new := F_rs.filter (fun rs => ∀ i, i ∉ insert j T → rs i =
        match r i with | some (ku, kv) => .sampled ku kv | none => .discard)
    let fib_j := Finset.univ.filter (fun x : SignedLRec des => x.sample = r j)
    have hbij : ∑ rs ∈ S_new,
        (envTensorOn' P R (insert j T) (fun i => signedLStepKraus des P.pattern a M mask i r (rs i)))ᴴ *
          A *
          envTensorOn' P R (insert j T) (fun i => signedLStepKraus des P.pattern a M mask i r (rs i)) =
        ∑ rs ∈ S_old, ∑ x ∈ fib_j,
          (envTensorOn' P R T (fun i => signedLStepKraus des P.pattern a M mask i r (rs i)))ᴴ *
            ((envRegOp (X := Out × P.Junk) (R := R) j
                (signedLStepKraus des P.pattern a M mask j r x))ᴴ * A *
              envRegOp (X := Out × P.Junk) (R := R) j
                (signedLStepKraus des P.pattern a M mask j r x)) *
            envTensorOn' P R T (fun i => signedLStepKraus des P.pattern a M mask i r (rs i)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij'
        (fun rs => (Function.update rs j (match r j with | some (ku, kv) => .sampled ku kv | none => .discard), rs j))
        (fun p => Function.update p.1 j p.2) ?_ ?_ ?_ ?_ ?_
      · intro rs hrs
        have ⟨hF, hrest⟩ := Finset.mem_filter.mp hrs
        have hsr := (Finset.mem_filter.mp hF).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hsr j⟩⟩
        · funext i; by_cases hi : i = j
          · subst hi; simp only [Function.update_self]; cases r i with | none => rfl | some p => cases p; rfl
          · simp only [Function.update_of_ne hi]; exact congrFun hsr i
        · intro i hiT; dsimp only; by_cases hi : i = j
          · subst hi; simp
          · rw [Function.update_of_ne hi]; exact hrest i (by simp [hi, hiT])
      · intro ⟨rs, x⟩ hp
        obtain ⟨hrs, hx⟩ := Finset.mem_product.mp hp
        have ⟨hF, hrest⟩ := Finset.mem_filter.mp hrs
        have hsr := (Finset.mem_filter.mp hF).2
        have hxr := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · funext i; dsimp only; by_cases hi : i = j
          · subst hi; simp [hxr]
          · simp [Function.update_of_ne hi, congrFun hsr i]
        · intro i hi; simp only [Finset.mem_insert, not_or] at hi
          dsimp only; rw [Function.update_of_ne hi.1]; exact hrest i hi.2
      · intro rs hrs
        simp [Function.update_idem, Function.update_eq_self]
      · intro ⟨rs, x⟩ hp
        obtain ⟨hrs, hx⟩ := Finset.mem_product.mp hp
        have hrest := (Finset.mem_filter.mp hrs).2
        refine Prod.ext ?_ (by simp)
        funext i; dsimp only; by_cases hi : i = j
        · subst hi; simp only [Function.update_self]; exact (hrest i hj).symm
        · simp [Function.update_of_ne hi]
      · intro rs _
        have hT : envTensorOn' P R T (fun i => signedLStepKraus des P.pattern a M mask i r
              (Function.update rs j (match r j with | some (ku, kv) => .sampled ku kv | none => .discard) i)) =
            envTensorOn' P R T (fun i => signedLStepKraus des P.pattern a M mask i r (rs i)) :=
          envTensorOn'_congr P R T fun i hi => by
            rw [Function.update_of_ne (fun e : i = j => hj (e ▸ hi))]
        rw [hT, envTensorOn'_insert P R hj, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    change ∑ rs ∈ S_new, _ = A
    rw [hbij]
    have hinner : ∀ rs ∈ S_old,
        ∑ x ∈ fib_j,
          (envTensorOn' P R T (fun i => signedLStepKraus des P.pattern a M mask i r (rs i)))ᴴ *
            ((envRegOp (X := Out × P.Junk) (R := R) j
                (signedLStepKraus des P.pattern a M mask j r x))ᴴ * A *
              envRegOp (X := Out × P.Junk) (R := R) j
                (signedLStepKraus des P.pattern a M mask j r x)) *
            envTensorOn' P R T (fun i => signedLStepKraus des P.pattern a M mask i r (rs i)) =
        (envTensorOn' P R T (fun i => signedLStepKraus des P.pattern a M mask i r (rs i)))ᴴ * A *
          envTensorOn' P R T (fun i => signedLStepKraus des P.pattern a M mask i r (rs i)) := fun rs _ => by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      congr 2
      have hcomm : ∀ x,
          (envRegOp (X := Out × P.Junk) (R := R) j
              (signedLStepKraus des P.pattern a M mask j r x))ᴴ * A *
            envRegOp (X := Out × P.Junk) (R := R) j
              (signedLStepKraus des P.pattern a M mask j r x) =
          A * envRegOp (X := Out × P.Junk) (R := R) j
              ((signedLStepKraus des P.pattern a M mask j r x)ᴴ *
                signedLStepKraus des P.pattern a M mask j r x) := fun x => by
        rw [envRegOp_conjTranspose, (hA j (Finset.mem_insert_self j T) _).symm.eq,
          Matrix.mul_assoc, ← envRegOp_mul]
      simp_rw [hcomm, ← Finset.mul_sum, ← envRegOp_sum]
      rw [signedLStepKraus_fiber_complete des P.pattern a ha hlam0 hlam8 hbd hM hM_norm mask j r,
        envRegOp_one, Matrix.mul_one]
    rw [Finset.sum_congr rfl hinner]
    exact ih fun i hi N => hA i (Finset.mem_insert_of_mem hi) N

private theorem signedLOut_conj_sum {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (des : Design (TC.Dat k)) (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin P.L → Bool) (r : SampleSeq P.L des)
    (A : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)))
    (hA : ∀ j : Fin P.L, ∀ N : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute A (envRegOp (X := Out × P.Junk) (R := R) j N)) :
    ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SignedLRec des => (fun j => (rs j).sample) = r),
        (signedLOut P R des a M mask rs)ᴴ * A * signedLOut P R des a M mask rs = A := by
  have h := envTensorOut_conj_sum_on P R des a ha hlam0 hlam8 hbd hM hM_norm mask r
    Finset.univ A (fun j _ N => hA j N)
  dsimp only at h
  have hflt : (Finset.univ.filter (fun rs : Fin P.L → SignedLRec des => (fun j => (rs j).sample) = r)).filter
      (fun rs => ∀ j, j ∉ (Finset.univ : Finset (Fin P.L)) → rs j =
        match r j with | some (ku, kv) => .sampled ku kv | none => .discard) =
      Finset.univ.filter (fun rs : Fin P.L → SignedLRec des => (fun j => (rs j).sample) = r) := by
    ext rs; simp
  rw [hflt] at h
  convert h using 2 with rs hrs
  · have hsr := (Finset.mem_filter.mp hrs).2
    rw [signedLOut, hsr, envTensorOn'_univ]

private theorem regDirWord_union_of_disjoint_pub {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {L k : ℕ} (ℛ : TC.Regs Ω L k) {S₁ S₂ A : Finset (TC.Addr L)}
    (hdisj : Disjoint S₁ S₂) (w : TC.Dat k → ℂ) :
    regDirWord ℛ (S₁ ∪ S₂) A w =
      regDirWord ℛ S₁ (A ∩ S₁) w * regDirWord ℛ S₂ (A ∩ S₂) w := by
  unfold regDirWord
  rw [Finset.noncommProd_union_of_disjoint hdisj]
  congr 1
  · refine Finset.noncommProd_congr rfl (fun a ha => ?_) _; simp [Finset.mem_inter, ha]
  · refine Finset.noncommProd_congr rfl (fun a ha => ?_) _; simp [Finset.mem_inter, ha]

private theorem commute_regDirWord_of_disjoint_pub {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {L k : ℕ} (ℛ : TC.Regs Ω L k) {S₁ S₂ A₁ A₂ : Finset (TC.Addr L)}
    (hdisj : Disjoint S₁ S₂) (w : TC.Dat k → ℂ) :
    Commute (regDirWord ℛ S₁ A₁ w) (regDirWord ℛ S₂ A₂ w) := by
  unfold regDirWord
  refine Finset.noncommProd_commute _ _ _ _ fun a₁ ha₁ => ?_
  refine (Finset.noncommProd_commute _ _ _ _ fun a₂ ha₂ => ?_).symm
  exact ℛ.op1_commute (fun he => by subst he; exact Finset.disjoint_left.mp hdisj ha₂ ha₁) _ _

private theorem regDirWord_isHermitian_pub {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {L k : ℕ} (ℛ : TC.Regs Ω L k) (S A : Finset (TC.Addr L)) (w : TC.Dat k → ℂ) :
    (regDirWord ℛ S A w).IsHermitian := by
  unfold regDirWord
  let f : TC.Addr L → Matrix Ω Ω ℂ := fun a =>
    ℛ.op1 a (if a ∈ A then Matrix.vecMulVec w (star w) else 1 - Matrix.vecMulVec w (star w))
  have hf_h : ∀ a, (f a).IsHermitian := fun a => by
    refine ℛ.op1_isHermitian a ?_
    have hP : (Matrix.vecMulVec w (star w)).IsHermitian :=
      (Matrix.posSemidef_vecMulVec_self_star w).isHermitian
    split_ifs
    · exact hP
    · exact Matrix.isHermitian_one.sub hP
  induction S using Finset.induction_on with
  | empty => simp [Matrix.isHermitian_one]
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    show (f a * s.noncommProd f _)ᴴ = f a * s.noncommProd f _
    rw [Matrix.conjTranspose_mul, (hf_h a).eq, ih.eq]
    have hcomm : Commute (f a) (s.noncommProd f (fun x hx y hy hxy =>
        ℛ.op1_commute (fun he : x = y => hxy he) _ _)) :=
      Finset.noncommProd_commute _ _ _ _ fun b hb =>
        ℛ.op1_commute (fun he : a = b => ha (he ▸ hb)) _ _
    exact hcomm.symm.eq

private theorem regDirWord_mul_self_pub {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {L k : ℕ} (ℛ : TC.Regs Ω L k) (S A : Finset (TC.Addr L)) {w : TC.Dat k → ℂ}
    (hw : star w ⬝ᵥ w = 1) :
    regDirWord ℛ S A w * regDirWord ℛ S A w = regDirWord ℛ S A w := by
  unfold regDirWord
  have hP2 : Matrix.vecMulVec w (star w) * Matrix.vecMulVec w (star w) =
      Matrix.vecMulVec w (star w) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hw, one_smul]
  have hf2 : ∀ a, (ℛ.op1 a (if a ∈ A then Matrix.vecMulVec w (star w) else
      1 - Matrix.vecMulVec w (star w))) *
      (ℛ.op1 a (if a ∈ A then Matrix.vecMulVec w (star w) else
      1 - Matrix.vecMulVec w (star w))) =
      ℛ.op1 a (if a ∈ A then Matrix.vecMulVec w (star w) else
      1 - Matrix.vecMulVec w (star w)) := fun a => by
    rw [← ℛ.op1_mul]; congr 1; split_ifs
    · exact hP2
    · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, hP2, sub_self, sub_zero]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    have hc : Commute
        (ℛ.op1 a (if a ∈ A then Matrix.vecMulVec w (star w) else 1 - Matrix.vecMulVec w (star w)))
        (s.noncommProd
          (fun a => ℛ.op1 a (if a ∈ A then Matrix.vecMulVec w (star w) else 1 - Matrix.vecMulVec w (star w)))
          (fun x hx y hy hxy => ℛ.op1_commute (fun he : x = y => hxy he) _ _)) :=
      Finset.noncommProd_commute _ _ _ _ fun b hb =>
        ℛ.op1_commute (fun he : a = b => ha (he ▸ hb)) _ _
    calc (ℛ.op1 a _ * s.noncommProd _ _) * (ℛ.op1 a _ * s.noncommProd _ _)
        = (ℛ.op1 a _ * ℛ.op1 a _) * (s.noncommProd _ _ * s.noncommProd _ _) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (s.noncommProd _ _), ← hc.eq,
            Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = ℛ.op1 a _ * s.noncommProd _ _ := by rw [hf2 a, ih]

private theorem re_star_dotProduct_self_out {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (v : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    (star v ⬝ᵥ v).re = ∑ ω, ‖v ω‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]

end LAppSignedLAux

theorem sum_normSq_signedLOut_fiber (des : Design (TC.Dat k)) (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin P.L → Bool) (r : SampleSeq P.L des)
    (v : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SignedLRec des => (fun j => (rs j).sample) = r),
        ∑ ω, ‖(signedLOut P R des a M mask rs *ᵥ v) ω‖ ^ 2 =
      ∑ ω, ‖v ω‖ ^ 2 := by
  have hsum := LAppSignedLAux.signedLOut_conj_sum P R des a ha hlam0 hlam8 hbd hM hM_norm mask r 1
    (fun _ _ => Commute.one_left _)
  have hterm : ∀ rs : Fin P.L → SignedLRec des,
      ∑ ω, ‖(signedLOut P R des a M mask rs *ᵥ v) ω‖ ^ 2 =
        (star v ⬝ᵥ (((signedLOut P R des a M mask rs)ᴴ * 1 *
          signedLOut P R des a M mask rs) *ᵥ v)).re := fun rs => by
    rw [Matrix.mul_one, ← LAppSignedLAux.re_star_dotProduct_self_out P R, Matrix.star_mulVec,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  simp_rw [hterm]
  rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, hsum, Matrix.one_mulVec,
    LAppSignedLAux.re_star_dotProduct_self_out P R]

namespace LAppSignedLAux

private lemma signedL_reg_conj {k L : ℕ} (pat : Fin L → Bool) (s : Fin L) (f : Fin 2)
    (Ku Fv Q : CMatrix (TC.Dat k)) :
    (ordSignProj k (pat s) f * ordPairOp (pat s) (Ku ⊗ₖ Fv))ᴴ *
        ordPairOp (pat s) (1 ⊗ₖ Q) *
        (ordSignProj k (pat s) f * ordPairOp (pat s) (Ku ⊗ₖ Fv)) =
      ordSignProj k (pat s) f * ordPairOp (pat s) ((Kuᴴ * Ku) ⊗ₖ (Fvᴴ * Q * Fv)) := by
  have hcm1 : Commute (ordPairOp (pat s) (Kuᴴ ⊗ₖ Fvᴴ)) (ordSignProj k (pat s) f) :=
    (commute_ordSignProj_ordPairOp (pat s) (pat s) f (Kuᴴ ⊗ₖ Fvᴴ)).symm
  have hcm2 : Commute (ordPairOp (pat s) ((1 : CMatrix (TC.Dat k)) ⊗ₖ Q))
      (ordSignProj k (pat s) f) :=
    (commute_ordSignProj_ordPairOp (pat s) (pat s) f ((1 : CMatrix (TC.Dat k)) ⊗ₖ Q)).symm
  have hP2 : ordSignProj k (pat s) f * ordSignProj k (pat s) f = ordSignProj k (pat s) f := by
    rw [ordSignProj_mul_ordSignProj, if_pos rfl]
  rw [Matrix.conjTranspose_mul, (ordSignProj_isHermitian k (pat s) f).eq,
    ordPairOp_conjTranspose, Matrix.conjTranspose_kronecker,
    hcm1.eq]
  have h1 : ordPairOp (pat s) ((1 : CMatrix (TC.Dat k)) ⊗ₖ Q) *
      (ordSignProj k (pat s) f * ordPairOp (pat s) (Ku ⊗ₖ Fv)) =
      ordSignProj k (pat s) f * (ordPairOp (pat s) ((1 : CMatrix (TC.Dat k)) ⊗ₖ Q) *
        ordPairOp (pat s) (Ku ⊗ₖ Fv)) := by
    rw [← Matrix.mul_assoc, hcm2.eq, Matrix.mul_assoc]
  rw [Matrix.mul_assoc (ordSignProj k (pat s) f * ordPairOp (pat s) (Kuᴴ ⊗ₖ Fvᴴ)),
    h1, Matrix.mul_assoc (ordSignProj k (pat s) f),
    ← Matrix.mul_assoc (ordPairOp (pat s) (Kuᴴ ⊗ₖ Fvᴴ)), hcm1.eq,
    Matrix.mul_assoc (ordSignProj k (pat s) f) (ordPairOp (pat s) (Kuᴴ ⊗ₖ Fvᴴ)) _,
    ← Matrix.mul_assoc (ordSignProj k (pat s) f) (ordSignProj k (pat s) f) _, hP2,
    ← Matrix.mul_assoc (ordPairOp (pat s) (Kuᴴ ⊗ₖ Fvᴴ)),
    ← ordPairOp_mul, ← ordPairOp_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

private lemma signedL_reg_diff {k L : ℕ} (pat : Fin L → Bool) (s : Fin L)
    (Ku : Fin 2 → CMatrix (TC.Dat k)) (Fv Q U D : CMatrix (TC.Dat k)) (α β : ℝ)
    (hdiff : (Ku 0)ᴴ * Ku 0 - (Ku 1)ᴴ * Ku 1 = (α : ℂ) • U)
    (hFvQ : Fvᴴ * Q * Fv = (β : ℂ) • D) :
    ∑ b : Fin 2, ∑ f : Fin 2, (LC.flowSign (b + f) : ℂ) •
      (ordSignProj k (pat s) f *
        ordPairOp (pat s) (((Ku b)ᴴ * Ku b) ⊗ₖ (Fvᴴ * Q * Fv))) =
    ((α * β : ℝ) : ℂ) •
      (ordSignOp k * ordPairOp (pat s) 1 *
        ordPairOp (pat s) (U ⊗ₖ 1) * ordPairOp (pat s) (1 ⊗ₖ D)) := by
  have hflow : ∀ x y : Fin 2, LC.flowSign (x + y) = LC.flowSign x * LC.flowSign y :=
    fun x y => by fin_cases x <;> fin_cases y <;> simp [LC.flowSign]
  simp_rw [Fin.sum_univ_two, hflow, LC.flowSign_zero, LC.flowSign_one]
  simp only [Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_neg,
    one_mul, neg_mul, one_smul, neg_smul]
  have hstep1 :
      (ordSignProj k (pat s) 0 * ordPairOp (pat s) (((Ku 0)ᴴ * Ku 0) ⊗ₖ (Fvᴴ * Q * Fv)) +
        -(ordSignProj k (pat s) 1 * ordPairOp (pat s) (((Ku 0)ᴴ * Ku 0) ⊗ₖ (Fvᴴ * Q * Fv)))) +
      (-(ordSignProj k (pat s) 0 * ordPairOp (pat s) (((Ku 1)ᴴ * Ku 1) ⊗ₖ (Fvᴴ * Q * Fv))) +
        -(-(ordSignProj k (pat s) 1 * ordPairOp (pat s) (((Ku 1)ᴴ * Ku 1) ⊗ₖ (Fvᴴ * Q * Fv))))) =
      (ordSignProj k (pat s) 0 - ordSignProj k (pat s) 1) *
        ordPairOp (pat s) (((Ku 0)ᴴ * Ku 0 - (Ku 1)ᴴ * Ku 1) ⊗ₖ (Fvᴴ * Q * Fv)) := by
    have hsub_k : ∀ (A B C : CMatrix (TC.Dat k)), (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
      intro A B C; ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [Matrix.kroneckerMap_apply, sub_mul]
    rw [hsub_k, ordPairOp_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
    ext c' c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]; ring
  rw [hstep1, ordSignProj_sub, hdiff, hFvQ, Matrix.smul_kronecker, Matrix.kronecker_smul,
    ordPairOp_smul, ordPairOp_smul, Matrix.mul_smul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [(commute_ordSignOp_ordPairOp (pat s) 1).symm.eq,
    Matrix.mul_assoc (ordSignOp k) (ordPairOp (pat s) 1) _, ordPairOp_one_mul]
  symm
  rw [Matrix.mul_assoc (ordSignOp k), Matrix.mul_assoc (ordSignOp k),
    Matrix.mul_assoc (ordPairOp (pat s) 1),
    ← ordPairOp_mul (pat s) (U ⊗ₖ 1) (1 ⊗ₖ D), ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, ordPairOp_one_mul]

end LAppSignedLAux

set_option maxHeartbeats 800000 in
/-- **Exact recovery identity for `LtSample`** (`[H21]` (1)): with `mask s = !P.pattern s && s < t`,
`L_t(M) = (8 * cL) • ∑_{rs ∈ fiber r} signedLOut(rs)† (S_+(rs) - S_-(rs)) signedLOut(rs)`
where `8 * cL = 150`. -/
theorem LtSample_eq_signedL_sum (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (t : Fin P.L) (r : SampleSeq P.L des) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let mask : Fin P.L → Bool := fun s => !P.pattern s && decide (s < t)
    LtSample P R oL rL hoL hrL des a M t r =
      ((8 * cL : ℝ) : ℂ) •
        ∑ rs ∈ Finset.univ.filter
            (fun rs : Fin P.L → SignedLRec des => (fun j => (rs j).sample) = r),
          (signedLOut P R des a M mask rs)ᴴ *
            (Ssum ℛ (.slotOut t) (signedLPosAddrs rs) - Ssum ℛ (.slotOut t) (signedLNegAddrs rs)) *
            signedLOut P R des a M mask rs := by
  intro ℛ mask
  let F_rs := Finset.univ.filter
    (fun rs : Fin P.L → SignedLRec des => (fun j => (rs j).sample) = r)
  let S_A := Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r s = none)
  let sgn (x : SignedLRec des) : ℂ :=
    match x with
    | .survive b f => (LC.flowSign (b + f) : ℂ)
    | _ => 0
  have hSdiff : ∀ rs ∈ F_rs,
      (signedLOut P R des a M mask rs)ᴴ *
          (Ssum ℛ (.slotOut t) (signedLPosAddrs rs) - Ssum ℛ (.slotOut t) (signedLNegAddrs rs)) *
          signedLOut P R des a M mask rs =
        ∑ s ∈ S_A, sgn (rs s) •
          ((signedLOut P R des a M mask rs)ᴴ * ℛ.bellAt (.slotOut s) (.slotOut t) *
            signedLOut P R des a M mask rs) := by
    intro rs hrs
    have hsr : (fun j => (rs j).sample) = r := (Finset.mem_filter.mp hrs).2
    by_cases hkill : ∃ j, mask j = false ∧ ∃ b f, rs j = .survive b f
    · obtain ⟨j, hmj, b, f, hrj⟩ := hkill
      have h0 : signedLOut P R des a M mask rs = 0 :=
        LAppSignedLAux.envTensorOut_eq_zero' P R (j := j) (by simp [signedLStepKraus, hmj, hrj])
      simp [h0]
    · push_neg at hkill
      have hSsum_eq : Ssum ℛ (.slotOut t) (signedLPosAddrs rs) -
          Ssum ℛ (.slotOut t) (signedLNegAddrs rs) =
          ∑ s ∈ S_A, sgn (rs s) • ℛ.bellAt (.slotOut s) (.slotOut t) := by
        have hpos : Ssum ℛ (.slotOut t) (signedLPosAddrs rs) =
            ∑ s ∈ signedLPosSlots rs, ℛ.bellAt (.slotOut s) (.slotOut t) := by
          unfold Ssum signedLPosAddrs
          rw [Finset.sum_image (fun _ _ _ _ h => TC.Addr.slotOut.inj h)]
          refine Finset.sum_congr rfl fun s hs => ?_
          obtain ⟨b, f, hr, _⟩ := (Finset.mem_filter.mp hs).2
          have hst : s ≠ t := by
            intro h; subst h
            have hm := hkill s (by simp [mask]) b f
            exact hm hr
          exact ℛ.bellAt_comm (fun e => hst (TC.Addr.slotOut.inj e))
        have hneg : Ssum ℛ (.slotOut t) (signedLNegAddrs rs) =
            ∑ s ∈ signedLNegSlots rs, ℛ.bellAt (.slotOut s) (.slotOut t) := by
          unfold Ssum signedLNegAddrs
          rw [Finset.sum_image (fun _ _ _ _ h => TC.Addr.slotOut.inj h)]
          refine Finset.sum_congr rfl fun s hs => ?_
          obtain ⟨b, f, hr, _⟩ := (Finset.mem_filter.mp hs).2
          have hst : s ≠ t := by
            intro h; subst h
            have hm := hkill s (by simp [mask]) b f
            exact hm hr
          exact ℛ.bellAt_comm (fun e => hst (TC.Addr.slotOut.inj e))
        rw [hpos, hneg]
        have hdisj : Disjoint (signedLPosSlots rs) (signedLNegSlots rs) := by
          rw [Finset.disjoint_left]
          intro s h1 h2
          obtain ⟨b₁, f₁, hr₁, hs₁⟩ := (Finset.mem_filter.mp h1).2
          obtain ⟨b₂, f₂, hr₂, hs₂⟩ := (Finset.mem_filter.mp h2).2
          rw [hr₁] at hr₂; cases hr₂; rw [hs₁] at hs₂; exact absurd hs₂ (by decide)
        have hsub : signedLPosSlots rs ∪ signedLNegSlots rs ⊆ S_A := by
          intro s hs
          have hex : ∃ b f, rs s = .survive b f := by
            rcases Finset.mem_union.mp hs with h1 | h2
            · obtain ⟨b, f, hr, _⟩ := (Finset.mem_filter.mp h1).2; exact ⟨b, f, hr⟩
            · obtain ⟨b, f, hr, _⟩ := (Finset.mem_filter.mp h2).2; exact ⟨b, f, hr⟩
          obtain ⟨b, f, hrs'⟩ := hex
          have hms : mask s = true := by
            cases hm : mask s
            · exact absurd hrs' (hkill s hm b f)
            · rfl
          simp only [mask, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hms
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, hms.1, hms.2, ?_⟩
          rw [← congrFun hsr s, hrs', SignedLRec.sample]
        have hrew : ∑ s ∈ S_A, sgn (rs s) • ℛ.bellAt (.slotOut s) (.slotOut t) =
            ∑ s ∈ signedLPosSlots rs ∪ signedLNegSlots rs,
              sgn (rs s) • ℛ.bellAt (.slotOut s) (.slotOut t) := by
          symm
          refine Finset.sum_subset hsub fun s _ hsnot => ?_
          have hn : ¬ ∃ b f, rs s = .survive b f := fun ⟨b, f, h⟩ => by
            apply hsnot; rw [Finset.mem_union]
            fin_cases b <;> fin_cases f
            · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, 0, 0, h, by decide⟩
            · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, 0, 1, h, by decide⟩
            · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, 1, 0, h, by decide⟩
            · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, 1, 1, h, by decide⟩
          cases hrs' : rs s with
          | sampled _ _ => simp [sgn]
          | discard => simp [sgn]
          | survive b f => exact absurd ⟨b, f, hrs'⟩ hn
        rw [hrew, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun s hs => ?_
          obtain ⟨b, f, hr, hbf⟩ := (Finset.mem_filter.mp hs).2
          simp [sgn, hr, hbf, LC.flowSign_zero]
        · refine Finset.sum_congr rfl fun s hs => ?_
          obtain ⟨b, f, hr, hbf⟩ := (Finset.mem_filter.mp hs).2
          simp [sgn, hr, hbf, LC.flowSign_one]
      rw [hSsum_eq, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.sum_congr rfl hSdiff, Finset.sum_comm, Finset.smul_sum]
  unfold LtSample LtCfg
  refine Finset.sum_congr rfl fun s hs => ?_
  have ⟨hps, hst, hrs_none⟩ := (Finset.mem_filter.mp hs).2
  have hms : mask s = true := by simp [mask, hps, hst]
  have hmt : mask t = false := by simp [mask]
  have hne : s ≠ t := ne_of_lt hst
  -- Rewrite the sum over `rs ∈ F_rs` into a sum over `x ∈ {survive b f}` and `rs' ∈ rest`.
  let K_s (x : SignedLRec des) := signedLStepKraus des P.pattern a M mask s r x
  let term_s (s' : Fin P.L) :=
    ∑ rs ∈ F_rs, sgn (rs s') •
      ((signedLOut P R des a M mask rs)ᴴ * ℛ.bellAt (.slotOut s') (.slotOut t) *
        signedLOut P R des a M mask rs)
  have hsingle_s : ∀ (B : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k))),
      (∀ j : Fin P.L, j ≠ s → ∀ N : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
        Commute B (envRegOp (X := Out × P.Junk) (R := R) j N)) →
      ∑ rs ∈ F_rs, sgn (rs s) •
        ((signedLOut P R des a M mask rs)ᴴ * B * signedLOut P R des a M mask rs) =
      ∑ b : Fin 2, ∑ f : Fin 2, (LC.flowSign (b + f) : ℂ) •
        (envRegOp (X := Out × P.Junk) (R := R) s (K_s (.survive b f))ᴴ * B *
          envRegOp (X := Out × P.Junk) (R := R) s (K_s (.survive b f))) := by
    intro B hB
    let F_rest := F_rs.filter (fun rs => ∀ j, j ∉ Finset.univ.erase s →
        rs j = match r j with | some (ku, kv) => .sampled ku kv | none => .discard)
    have hsplit : ∑ rs ∈ F_rs, sgn (rs s) •
        ((signedLOut P R des a M mask rs)ᴴ * B * signedLOut P R des a M mask rs) =
      ∑ b : Fin 2, ∑ f : Fin 2, (LC.flowSign (b + f) : ℂ) •
        ∑ rs ∈ F_rest,
          (LAppSignedLAux.envTensorOn' P R (Finset.univ.erase s)
            (fun j => signedLStepKraus des P.pattern a M mask j r (rs j)))ᴴ *
            (envRegOp (X := Out × P.Junk) (R := R) s (K_s (.survive b f))ᴴ * B *
              envRegOp (X := Out × P.Junk) (R := R) s (K_s (.survive b f))) *
            LAppSignedLAux.envTensorOn' P R (Finset.univ.erase s)
              (fun j => signedLStepKraus des P.pattern a M mask j r (rs j)) := by
      have hterm_eq : ∀ rs ∈ F_rs,
          sgn (rs s) • ((signedLOut P R des a M mask rs)ᴴ * B * signedLOut P R des a M mask rs) =
          sgn (rs s) •
            ((LAppSignedLAux.envTensorOn' P R (Finset.univ.erase s)
                (fun j => signedLStepKraus des P.pattern a M mask j r (rs j)))ᴴ *
              (envRegOp (X := Out × P.Junk) (R := R) s (K_s (rs s))ᴴ * B *
                envRegOp (X := Out × P.Junk) (R := R) s (K_s (rs s))) *
              LAppSignedLAux.envTensorOn' P R (Finset.univ.erase s)
                (fun j => signedLStepKraus des P.pattern a M mask j r (rs j))) := by
        intro rs hrs
        have hsr := (Finset.mem_filter.mp hrs).2
        have hsp : signedLOut P R des a M mask rs =
            envRegOp (X := Out × P.Junk) (R := R) s (K_s (rs s)) *
              LAppSignedLAux.envTensorOn' P R (Finset.univ.erase s)
                (fun j => signedLStepKraus des P.pattern a M mask j r (rs j)) := by
          rw [signedLOut, hsr, LAppSignedLAux.envTensorOn'_split_slot P R s]
        rw [hsp, Matrix.conjTranspose_mul, envRegOp_conjTranspose]
        simp only [Matrix.mul_assoc]
      rw [Finset.sum_congr rfl hterm_eq]
      rw [← Finset.sum_fiberwise_of_maps_to (s := F_rs) (t := Finset.univ)
        (g := fun rs => rs s) (fun _ _ => Finset.mem_univ _)]
      have hfib_zero : ∀ x : SignedLRec des, (¬ ∃ b f, x = .survive b f) →
          ∑ rs ∈ F_rs.filter (fun rs => rs s = x),
            sgn (rs s) •
              ((LAppSignedLAux.envTensorOn' P R (Finset.univ.erase s)
                  (fun j => signedLStepKraus des P.pattern a M mask j r (rs j)))ᴴ *
                (envRegOp (X := Out × P.Junk) (R := R) s (K_s (rs s))ᴴ * B *
                  envRegOp (X := Out × P.Junk) (R := R) s (K_s (rs s))) *
                LAppSignedLAux.envTensorOn' P R (Finset.univ.erase s)
                  (fun j => signedLStepKraus des P.pattern a M mask j r (rs j))) = 0 := fun x hx =>
        Finset.sum_eq_zero fun rs hrs => by
          rw [(Finset.mem_filter.mp hrs).2]
          cases x with
          | sampled _ _ => simp [sgn]
          | discard => simp [sgn]
          | survive b f => exact absurd ⟨b, f, rfl⟩ hx
      rw [show ∑ x : SignedLRec des, _ = ∑ bf : Fin 2 × Fin 2,
          ∑ rs ∈ F_rs.filter (fun rs => rs s = .survive bf.1 bf.2), _ by
        have himg := Finset.sum_image (s := (Finset.univ : Finset (Fin 2 × Fin 2)))
          (f := fun x : SignedLRec des =>
            ∑ rs ∈ F_rs.filter (fun rs => rs s = x),
              sgn (rs s) •
                ((LAppSignedLAux.envTensorOn' P R (Finset.univ.erase s)
                    (fun j => signedLStepKraus des P.pattern a M mask j r (rs j)))ᴴ *
                  (envRegOp (X := Out × P.Junk) (R := R) s (K_s (rs s))ᴴ * B *
                    envRegOp (X := Out × P.Junk) (R := R) s (K_s (rs s))) *
                  LAppSignedLAux.envTensorOn' P R (Finset.univ.erase s)
                    (fun j => signedLStepKraus des P.pattern a M mask j r (rs j))))
          (g := fun bf : Fin 2 × Fin 2 => SignedLRec.survive bf.1 bf.2)
          (by rintro ⟨b₁, f₁⟩ _ ⟨b₂, f₂⟩ _ h; cases h; rfl)
        rw [← himg]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        refine hfib_zero x fun ⟨b, f, h⟩ => hx ?_
        exact Finset.mem_image.mpr ⟨(b, f), Finset.mem_univ _, h.symm⟩]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_nbij'
        (fun rs => Function.update rs s .discard)
        (fun rs => Function.update rs s (.survive b f)) ?_ ?_ ?_ ?_ ?_
      · intro rs hrs
        obtain ⟨hF, hrss⟩ := Finset.mem_filter.mp hrs
        have hsr := (Finset.mem_filter.mp hF).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · funext j; by_cases hj : j = s
          · subst hj; simp [hrs_none, SignedLRec.sample]
          · simp [Function.update_of_ne hj, congrFun hsr j]
        · intro j hj; simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, not_not] at hj
          subst hj; simp [hrs_none]
      · intro rs hrs
        obtain ⟨hF, _⟩ := Finset.mem_filter.mp hrs
        have hsr := (Finset.mem_filter.mp hF).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        funext j; by_cases hj : j = s
        · subst hj; simp [hrs_none, SignedLRec.sample]
        · simp [Function.update_of_ne hj, congrFun hsr j]
      · intro rs hrs
        have hrss := (Finset.mem_filter.mp hrs).2
        funext j; by_cases hj : j = s
        · subst hj; simp [hrss]
        · simp [Function.update_of_ne hj]
      · intro rs hrs
        have hrest := (Finset.mem_filter.mp hrs).2
        funext j; by_cases hj : j = s
        · subst j; simpa [hrs_none] using (hrest s (by simp)).symm
        · simp [Function.update_of_ne hj]
      · intro rs hrs
        have hrss := (Finset.mem_filter.mp hrs).2
        have hE : LAppSignedLAux.envTensorOn' P R (Finset.univ.erase s)
              (fun j => signedLStepKraus des P.pattern a M mask j r (Function.update rs s .discard j)) =
            LAppSignedLAux.envTensorOn' P R (Finset.univ.erase s)
              (fun j => signedLStepKraus des P.pattern a M mask j r (rs j)) :=
          LAppSignedLAux.envTensorOn'_congr P R _ fun j hj => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrss, hE]
    rw [hsplit]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun f _ => ?_
    congr 1
    have hconj := LAppSignedLAux.envTensorOut_conj_sum_on P R des a ha hlam0 hlam8 hbd hM hM_norm mask r
      (Finset.univ.erase s)
      (envRegOp (X := Out × P.Junk) (R := R) s (K_s (.survive b f))ᴴ * B *
        envRegOp (X := Out × P.Junk) (R := R) s (K_s (.survive b f)))
      fun j hj N => by
        have hjs : j ≠ s := Finset.ne_of_mem_erase hj
        exact ((envRegOp_commute hjs.symm _ N).mul_left (hB j hjs N)).mul_left
          (envRegOp_commute hjs.symm _ N)
    exact hconj
  -- Expand `bellAt (.slotOut s) (.slotOut t)` via Paulis and pull `op1 (.slotOut t)` outside!
  rw [ℛ.bellAt_eq_sum_pauli (fun h => hne (TC.Addr.slotOut.inj h))]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  simp_rw [smul_comm (sgn _)]
  conv_rhs =>
    arg 2; ext N
    rw [← Finset.smul_sum]
  rw [← Finset.smul_sum]
  have hpauli_term : ∀ N : LC.PIdx k,
      ∑ rs ∈ F_rs, sgn (rs s) •
        ((signedLOut P R des a M mask rs)ᴴ *
          (ℛ.op1 (.slotOut s) (LC.pauli N) * ℛ.op1 (.slotOut t) (LC.pauli N)ᵀ) *
          signedLOut P R des a M mask rs) =
      (((avg (Cv des P.pattern a s r)).re⁻¹ ^ 2 / cL *
          (4⁻¹ * (avg (Cv des P.pattern a s r)).re ^ 2) : ℝ) : ℂ) •
        (slotSignOpCfg (k := k) (X := Out × P.Junk) (R := R) s *
          envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp (P.pattern s) 1) *
          ℛ.op1 (.slotIn s) (Ui des P.pattern a s r M) *
          (ℛ.op1 (.slotOut s) (Ds des P.pattern a s r (LC.pauli N)) *
            ℛ.op1 (.slotOut t) (LC.pauli N)ᵀ)) := fun N => by
    have hcomm_t : ∀ rs : Fin P.L → SignedLRec des,
        Commute (ℛ.op1 (.slotOut t) (LC.pauli N)ᵀ) (signedLOut P R des a M mask rs) := fun rs => by
      unfold signedLOut
      rw [← LAppSignedLAux.envTensorOn'_univ]
      refine LAppSignedLAux.commute_envTensorOn' P R Finset.univ _ fun j _ => ?_
      by_cases hjt : j = t
      · subst hjt; cases rs j <;> simp [signedLStepKraus, hmt, envRegOp_one,
          Commute.one_right] <;>
        exact (by
          have : envRegOp (X := Out × P.Junk) (R := R) j
              (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 := by
            ext ω' ω; simp [envRegOp_apply]
          rw [this]; exact Commute.zero_right _)
      · exact commute_op1_envRegOp_of_ne P oL rL hoL hrL
          ⟨by simp, by simp [Ne.symm hjt]⟩ _ _
    have hpull : ∀ rs : Fin P.L → SignedLRec des,
        (signedLOut P R des a M mask rs)ᴴ *
          (ℛ.op1 (.slotOut s) (LC.pauli N) * ℛ.op1 (.slotOut t) (LC.pauli N)ᵀ) *
          signedLOut P R des a M mask rs =
        ((signedLOut P R des a M mask rs)ᴴ * ℛ.op1 (.slotOut s) (LC.pauli N) *
          signedLOut P R des a M mask rs) * ℛ.op1 (.slotOut t) (LC.pauli N)ᵀ := fun rs => by
      calc _ = (signedLOut P R des a M mask rs)ᴴ * ℛ.op1 (.slotOut s) (LC.pauli N) *
              (ℛ.op1 (.slotOut t) (LC.pauli N)ᵀ * signedLOut P R des a M mask rs) := by
              simp only [Matrix.mul_assoc]
        _ = ((signedLOut P R des a M mask rs)ᴴ * ℛ.op1 (.slotOut s) (LC.pauli N) *
              signedLOut P R des a M mask rs) * ℛ.op1 (.slotOut t) (LC.pauli N)ᵀ := by
              rw [(hcomm_t rs).eq, ← Matrix.mul_assoc]
    simp_rw [hpull, ← smul_mul_assoc]
    rw [← Finset.sum_mul]
    simp_rw [smul_mul_assoc]
    have hB_comm : ∀ j : Fin P.L, j ≠ s → ∀ A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
        Commute (ℛ.op1 (.slotOut s) (LC.pauli N)) (envRegOp (X := Out × P.Junk) (R := R) j A) :=
      fun j hjs A => commute_op1_envRegOp_of_ne P oL rL hoL hrL
        ⟨by simp, by simp [hjs.symm]⟩ _ _
    rw [hsingle_s (ℛ.op1 (.slotOut s) (LC.pauli N)) hB_comm]
    -- Compute the single-register sum at slot `s`!
    set Fv : CMatrix (TC.Dat k) := (2⁻¹ : ℂ) • Cv des P.pattern a s r
    have hFv_eq : Fv = ((2⁻¹ * (avg (Cv des P.pattern a s r)).re : ℝ) : ℂ) •
        Rv des P.pattern a s r := by
      unfold Fv Rv normWeight
      have hpos : (avg (Cv des P.pattern a s r)).re ≠ 0 :=
        (lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 + 2 * lam)⁻¹)
          (avg_Ci_ge des P.pattern a ha hlam0 hbd .v s r)).ne'
      rw [smul_smul]; congr 1
      push_cast; field_simp [hpos]
    have hFv_mul : Fvᴴ * LC.pauli N * Fv =
        ((4⁻¹ * (avg (Cv des P.pattern a s r)).re ^ 2 : ℝ) : ℂ) •
          Ds des P.pattern a s r (LC.pauli N) := by
      rw [hFv_eq, Matrix.conjTranspose_smul]; unfold Rv
      rw [(normWeight_isHermitian (Cv_posDef des P.pattern a s r).isHermitian).eq]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
        Complex.conj_ofReal, Ds, calibD]
      congr 1; push_cast; ring
    have hreg_sum :
        ∑ b : Fin 2, ∑ f : Fin 2, (LC.flowSign (b + f) : ℂ) •
          (envRegOp (X := Out × P.Junk) (R := R) s (K_s (.survive b f))ᴴ *
            ℛ.op1 (.slotOut s) (LC.pauli N) *
            envRegOp (X := Out × P.Junk) (R := R) s (K_s (.survive b f))) =
        (((avg (Cv des P.pattern a s r)).re⁻¹ ^ 2 / cL *
            (4⁻¹ * (avg (Cv des P.pattern a s r)).re ^ 2) : ℝ) : ℂ) •
          (slotSignOpCfg (k := k) (X := Out × P.Junk) (R := R) s *
            envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp (P.pattern s) 1) *
            ℛ.op1 (.slotIn s) (Ui des P.pattern a s r M) *
            ℛ.op1 (.slotOut s) (Ds des P.pattern a s r (LC.pauli N))) := by
      have hterm_bf : ∀ b f : Fin 2,
          envRegOp (X := Out × P.Junk) (R := R) s (K_s (.survive b f))ᴴ *
            ℛ.op1 (.slotOut s) (LC.pauli N) *
            envRegOp (X := Out × P.Junk) (R := R) s (K_s (.survive b f)) =
          envRegOp (X := Out × P.Junk) (R := R) s
            (ordSignProj k (P.pattern s) f *
              ordPairOp (P.pattern s) (((signedLKrausU des P.pattern a M s r b)ᴴ *
                signedLKrausU des P.pattern a M s r b) ⊗ₖ (Fvᴴ * LC.pauli N * Fv))) := by
        intro b f
        have hlift : ℛ.op1 (.slotOut s) (LC.pauli N) *
            envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp (P.pattern s) 1) =
            envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp (P.pattern s) (liftList .v (LC.pauli N))) :=
          (envRegOp_ordPairOp_liftList_eq P R oL rL hoL hrL (P.pattern s) .v s (LC.pauli N)).symm
        have hK_ord : K_s (.survive b f) = ordPairOp (P.pattern s) 1 * K_s (.survive b f) := by
          dsimp only [K_s]; rw [signedLStepKraus, if_pos hms]
          rw [← Matrix.mul_assoc,
            (commute_ordSignProj_ordPairOp (P.pattern s) (P.pattern s) f 1).symm.eq,
            Matrix.mul_assoc, ordPairOp_one_mul]
        conv_lhs => arg 2; rw [hK_ord]
        rw [envRegOp_mul, Matrix.mul_assoc (envRegOp s _),
          ← Matrix.mul_assoc (ℛ.op1 _ _), hlift, ← envRegOp_mul, ← envRegOp_mul]
        congr 1
        dsimp only [K_s]; rw [signedLStepKraus, if_pos hms]; dsimp only
        have hrc := LAppSignedLAux.signedL_reg_conj P.pattern s f
          (signedLKrausU des P.pattern a M s r b) Fv (LC.pauli N)
        dsimp only [Fv] at hrc ⊢
        rw [← Matrix.mul_assoc]
        exact hrc
      have hmid_eq :
          ∑ b : Fin 2, ∑ f : Fin 2, (LC.flowSign (b + f) : ℂ) •
            (ordSignProj k (P.pattern s) f *
              ordPairOp (P.pattern s) (((signedLKrausU des P.pattern a M s r b)ᴴ *
                signedLKrausU des P.pattern a M s r b) ⊗ₖ (Fvᴴ * LC.pauli N * Fv))) =
          (((avg (Cv des P.pattern a s r)).re⁻¹ ^ 2 / cL *
              (4⁻¹ * (avg (Cv des P.pattern a s r)).re ^ 2) : ℝ) : ℂ) •
            (ordSignOp k * ordPairOp (P.pattern s) 1 *
              ordPairOp (P.pattern s) (Ui des P.pattern a s r M ⊗ₖ 1) *
              ordPairOp (P.pattern s) (1 ⊗ₖ Ds des P.pattern a s r (LC.pauli N))) :=
        LAppSignedLAux.signedL_reg_diff P.pattern s
          (fun b => signedLKrausU des P.pattern a M s r b) Fv (LC.pauli N)
          (Ui des P.pattern a s r M) (Ds des P.pattern a s r (LC.pauli N))
          ((avg (Cv des P.pattern a s r)).re⁻¹ ^ 2 / cL)
          (4⁻¹ * (avg (Cv des P.pattern a s r)).re ^ 2)
          (signedLKrausU_diff des P.pattern a ha hlam0 hlam8 hbd hM hM_norm s r)
          hFv_mul
      simp_rw [hterm_bf, ← envRegOp_smul, ← envRegOp_sum]
      rw [hmid_eq, envRegOp_smul]
      congr 1
      have hmid_u : envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp (P.pattern s) 1) *
          ℛ.op1 (.slotIn s) (Ui des P.pattern a s r M) =
          envRegOp (X := Out × P.Junk) (R := R) s
            (ordPairOp (P.pattern s) (liftList .uA (Ui des P.pattern a s r M))) := by
        have hc : Commute (ordSideOp P R k s) (ℛ.op1 (.slotIn s) (Ui des P.pattern a s r M)) :=
          commute_ordSideOp_op1 P oL rL hoL hrL s (.slotIn s) _
        calc envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp (P.pattern s) 1) *
              ℛ.op1 (.slotIn s) (Ui des P.pattern a s r M)
            = ℛ.op1 (.slotIn s) (Ui des P.pattern a s r M) *
              envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp (P.pattern s) 1) := hc.eq
          _ = envRegOp (X := Out × P.Junk) (R := R) s
              (ordPairOp (P.pattern s) (liftList .uA (Ui des P.pattern a s r M))) :=
              (envRegOp_ordPairOp_liftList_eq P R oL rL hoL hrL (P.pattern s) .uA s _).symm
      rw [slotSignOpCfg, Matrix.mul_assoc (envRegOp s (ordSignOp k))]
      have h1 : envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp (P.pattern s) 1) *
          ℛ.op1 (.slotIn s) (Ui des P.pattern a s r M) *
          ℛ.op1 (.slotOut s) (Ds des P.pattern a s r (LC.pauli N)) =
          envRegOp (X := Out × P.Junk) (R := R) s
            (ordPairOp (P.pattern s) (Ui des P.pattern a s r M ⊗ₖ
              Ds des P.pattern a s r (LC.pauli N))) := by
        have hlift_u : ordPairOp (P.pattern s) (liftList .uA (Ui des P.pattern a s r M)) =
            ordPairOp (P.pattern s) (liftList .uA (Ui des P.pattern a s r M)) *
              ordPairOp (P.pattern s) 1 := (ordPairOp_mul_one _ _).symm
        rw [hmid_u, hlift_u, envRegOp_mul, Matrix.mul_assoc,
          show envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp (P.pattern s) 1) *
              ℛ.op1 (.slotOut s) (Ds des P.pattern a s r (LC.pauli N)) =
            ℛ.op1 (.slotOut s) (Ds des P.pattern a s r (LC.pauli N)) *
              envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp (P.pattern s) 1) from
            (commute_ordSideOp_op1 P oL rL hoL hrL s (.slotOut s) _).eq]
        rw [show ℛ.op1 (.slotOut s) (Ds des P.pattern a s r (LC.pauli N)) *
              envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp (P.pattern s) 1) =
            envRegOp (X := Out × P.Junk) (R := R) s
              (ordPairOp (P.pattern s) (liftList .v (Ds des P.pattern a s r (LC.pauli N)))) from
            (envRegOp_ordPairOp_liftList_eq P R oL rL hoL hrL (P.pattern s) .v s _).symm,
          ← envRegOp_mul, ← ordPairOp_mul, liftList, liftList,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      rw [Matrix.mul_assoc (envRegOp s (ordSignOp k)), h1, ← envRegOp_mul,
        Matrix.mul_assoc (ordSignOp k), Matrix.mul_assoc (ordSignOp k),
        Matrix.mul_assoc (ordPairOp (P.pattern s) 1),
        ← ordPairOp_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        ordPairOp_one_mul]
    rw [hreg_sum, smul_mul_assoc]
    simp only [Matrix.mul_assoc]
  have hsum_pauli : ∑ N : LC.PIdx k, ∑ rs ∈ F_rs, sgn (rs s) •
        ((signedLOut P R des a M mask rs)ᴴ *
          (ℛ.op1 (.slotOut s) (LC.pauli N) * ℛ.op1 (.slotOut t) (LC.pauli N)ᵀ) *
          signedLOut P R des a M mask rs) =
      ∑ N : LC.PIdx k, (((avg (Cv des P.pattern a s r)).re⁻¹ ^ 2 / cL *
          (4⁻¹ * (avg (Cv des P.pattern a s r)).re ^ 2) : ℝ) : ℂ) •
        (slotSignOpCfg (k := k) (X := Out × P.Junk) (R := R) s *
          envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp (P.pattern s) 1) *
          ℛ.op1 (.slotIn s) (Ui des P.pattern a s r M) *
          (ℛ.op1 (.slotOut s) (Ds des P.pattern a s r (LC.pauli N)) *
            ℛ.op1 (.slotOut t) (LC.pauli N)ᵀ)) :=
    Finset.sum_congr rfl fun N _ => hpauli_term N
  simp_rw [← Finset.smul_sum]; rw [hsum_pauli]
  have hcancel : (8 * cL : ℝ) *
      ((avg (Cv des P.pattern a s r)).re⁻¹ ^ 2 / cL *
        (4⁻¹ * (avg (Cv des P.pattern a s r)).re ^ 2)) = 2 := by
    have hpos : (avg (Cv des P.pattern a s r)).re ≠ 0 :=
      (lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 + 2 * lam)⁻¹)
        (avg_Ci_ge des P.pattern a ha hlam0 hbd .v s r)).ne'
    have hcL : cL ≠ 0 := by unfold cL; norm_num
    field_simp [hpos, hcL]; ring
  rw [← Finset.smul_sum, smul_smul, smul_smul]
  rw [show ((8 * cL : ℝ) : ℂ) * (4 ^ k : ℂ)⁻¹ *
      (((avg (Cv des P.pattern a s r)).re⁻¹ ^ 2 / cL *
        (4⁻¹ * (avg (Cv des P.pattern a s r)).re ^ 2) : ℝ) : ℂ) =
      (2 : ℂ) * (4 ^ k : ℂ)⁻¹ by
    rw [mul_right_comm ((8 * cL : ℝ) : ℂ), ← Complex.ofReal_mul, hcancel]; norm_num]
  rw [EstSample_eq_pauli_sum ℛ des P.pattern a hne r, mul_smul_comm, smul_smul, Finset.mul_sum]

/-- **Isometry Cauchy–Schwarz reduction of `‖L_t(M) v‖²`** (`[H21]` (1)):
`‖L_t(M) v‖² ≤ 150² ∑_{rs ∈ fiber r} ‖(S_+(rs) - S_-(rs)) (signedLOut rs *ᵥ v)‖²`. -/
theorem normSq_LtSample_mulVec_le_signedL (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (t : Fin P.L) (r : SampleSeq P.L des)
    (v : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let mask : Fin P.L → Bool := fun s => !P.pattern s && decide (s < t)
    ∑ ω, ‖(LtSample P R oL rL hoL hrL des a M t r *ᵥ v) ω‖ ^ 2 ≤
      150 ^ 2 *
        ∑ rs ∈ Finset.univ.filter
            (fun rs : Fin P.L → SignedLRec des => (fun j => (rs j).sample) = r),
          ∑ ω, ‖((Ssum ℛ (.slotOut t) (signedLPosAddrs rs) -
                Ssum ℛ (.slotOut t) (signedLNegAddrs rs)) *ᵥ
              (signedLOut P R des a M mask rs *ᵥ v)) ω‖ ^ 2 := by
  intro ℛ mask
  let F_rs := Finset.univ.filter
    (fun rs : Fin P.L → SignedLRec des => (fun j => (rs j).sample) = r)
  let K (rs : Fin P.L → SignedLRec des) := signedLOut P R des a M mask rs
  let A (rs : Fin P.L → SignedLRec des) :=
    Ssum ℛ (.slotOut t) (signedLPosAddrs rs) - Ssum ℛ (.slotOut t) (signedLNegAddrs rs)
  let w := LtSample P R oL rL hoL hrL des a M t r *ᵥ v
  have hcL : 8 * cL = 150 := by unfold cL; norm_num
  have hrec := LtSample_eq_signedL_sum P R oL rL hoL hrL des a ha hlam0 hlam8 hbd hM hM_norm t r
  have hw_eq : ∑ ω, ‖w ω‖ ^ 2 =
      150 * ∑ rs ∈ F_rs, (star (K rs *ᵥ w) ⬝ᵥ (A rs *ᵥ (K rs *ᵥ v))).re := by
    change ∑ ω, ‖(LtSample P R oL rL hoL hrL des a M t r *ᵥ v) ω‖ ^ 2 = _
    have h1 := LAppSignedLAux.re_star_dotProduct_self_out P R w
    rw [← h1]
    change (star w ⬝ᵥ (LtSample P R oL rL hoL hrL des a M t r *ᵥ v)).re = _
    rw [hrec, hcL, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
      Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun rs _ => ?_
    calc (star w ⬝ᵥ (((K rs)ᴴ * A rs * K rs) *ᵥ v)).re
        = (star w ⬝ᵥ ((K rs)ᴴ *ᵥ (A rs *ᵥ (K rs *ᵥ v)))).re := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = ((star w ᵥ* (K rs)ᴴ) ⬝ᵥ (A rs *ᵥ (K rs *ᵥ v))).re := by
          rw [Matrix.dotProduct_mulVec]
      _ = (star (K rs *ᵥ w) ⬝ᵥ (A rs *ᵥ (K rs *ᵥ v))).re := by
          rw [← Matrix.star_mulVec]
  have ham : ∀ rs : Fin P.L → SignedLRec des,
      150 * (star (K rs *ᵥ w) ⬝ᵥ (A rs *ᵥ (K rs *ᵥ v))).re ≤
        (∑ ω, ‖(K rs *ᵥ w) ω‖ ^ 2 + 150 ^ 2 * ∑ ω, ‖(A rs *ᵥ (K rs *ᵥ v)) ω‖ ^ 2) / 2 := by
    intro rs
    have h := LAppSignedLAAux.re_star_dotProduct_le' (K rs *ᵥ w) ((150 : ℂ) • (A rs *ᵥ (K rs *ᵥ v)))
    rw [dotProduct_smul, smul_eq_mul, show (150 : ℂ) = ((150 : ℝ) : ℂ) by norm_num,
      Complex.re_ofReal_mul] at h
    have hn : ∑ ω, ‖((150 : ℂ) • (A rs *ᵥ (K rs *ᵥ v))) ω‖ ^ 2 =
        150 ^ 2 * ∑ ω, ‖(A rs *ᵥ (K rs *ᵥ v)) ω‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_
      simp [Pi.smul_apply, norm_mul, mul_pow]
    calc 150 * (star (K rs *ᵥ w) ⬝ᵥ (A rs *ᵥ (K rs *ᵥ v))).re
        ≤ (∑ i, ‖(K rs *ᵥ w) i‖ ^ 2 + ∑ i, ‖((150 : ℂ) • (A rs *ᵥ (K rs *ᵥ v))) i‖ ^ 2) / 2 := h
      _ = (∑ ω, ‖(K rs *ᵥ w) ω‖ ^ 2 + 150 ^ 2 * ∑ ω, ‖(A rs *ᵥ (K rs *ᵥ v)) ω‖ ^ 2) / 2 := by
          rw [hn]
  have hsum_le : ∑ ω, ‖w ω‖ ^ 2 ≤
      (∑ rs ∈ F_rs, ∑ ω, ‖(K rs *ᵥ w) ω‖ ^ 2 +
        150 ^ 2 * ∑ rs ∈ F_rs, ∑ ω, ‖(A rs *ᵥ (K rs *ᵥ v)) ω‖ ^ 2) / 2 := by
    rw [hw_eq, Finset.mul_sum]
    calc ∑ rs ∈ F_rs, 150 * (star (K rs *ᵥ w) ⬝ᵥ (A rs *ᵥ (K rs *ᵥ v))).re
        ≤ ∑ rs ∈ F_rs, (∑ ω, ‖(K rs *ᵥ w) ω‖ ^ 2 +
            150 ^ 2 * ∑ ω, ‖(A rs *ᵥ (K rs *ᵥ v)) ω‖ ^ 2) / 2 :=
          Finset.sum_le_sum fun rs _ => ham rs
      _ = (∑ rs ∈ F_rs, ∑ ω, ‖(K rs *ᵥ w) ω‖ ^ 2 +
            150 ^ 2 * ∑ rs ∈ F_rs, ∑ ω, ‖(A rs *ᵥ (K rs *ᵥ v)) ω‖ ^ 2) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum]
  have hpres := sum_normSq_signedLOut_fiber P R des a ha hlam0 hlam8 hbd hM hM_norm mask r w
  linarith

set_option maxHeartbeats 800000 in
/-- Joint count projections on `signedLPosAddrs rs` and `signedLNegAddrs rs` decompose into the
records `rd` refining `rs` with `(signedLHitPos rd, signedLHitNeg rd) = (K₁, K₂)`. -/
theorem regCountProj_signedLOut_eq_sum_signedLDirOut
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (M : CMatrix (TC.Dat k)) (mask : Fin P.L → Bool)
    (hmask : ∀ s, mask s = true → P.pattern s = false)
    {w : TC.Dat k → ℂ} (hw : star w ⬝ᵥ w = 1) (rs : Fin P.L → SignedLRec des)
    (K₁ K₂ : ℕ) (v : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    (star (signedLOut P R des a M mask rs *ᵥ v) ⬝ᵥ
        ((regCountProj ℛ (signedLPosAddrs rs) w K₁ *
            regCountProj ℛ (signedLNegAddrs rs) w K₂) *ᵥ
          (signedLOut P R des a M mask rs *ᵥ v))).re =
      ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → SignedLDirRec des =>
          (fun j => (rd j).toSignedL) = rs ∧ signedLHitPos rd = K₁ ∧ signedLHitNeg rd = K₂),
        ∑ ω, ‖(signedLDirOut P R des w rd *ᵥ (signedLOut P R des a M mask rs *ᵥ v)) ω‖ ^ 2 := by
  intro ℛ
  by_cases hkill : ∃ j, mask j = false ∧ ∃ b f, rs j = .survive b f
  · obtain ⟨j, hmj, b, f, hrj⟩ := hkill
    have h0 : signedLOut P R des a M mask rs = 0 :=
      LAppSignedLAux.envTensorOut_eq_zero' P R (j := j) (by simp [signedLStepKraus, hmj, hrj])
    simp [h0]
  · push_neg at hkill
    let S_all : Finset (Fin P.L) := signedLPosSlots rs ∪ signedLNegSlots rs
    let S_addr : Finset (TC.Addr P.L) := signedLPosAddrs rs ∪ signedLNegAddrs rs
    have hdisjS : Disjoint (signedLPosSlots rs) (signedLNegSlots rs) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      obtain ⟨b₁, f₁, hr₁, hs₁⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨b₂, f₂, hr₂, hs₂⟩ := (Finset.mem_filter.mp h2).2
      rw [hr₁] at hr₂; cases hr₂; rw [hs₁] at hs₂; exact absurd hs₂ (by decide)
    have hdisjA : Disjoint (signedLPosAddrs rs) (signedLNegAddrs rs) := disjoint_signedLAddrs rs
    have hmem_all : ∀ j, j ∈ S_all ↔ ∃ b f, rs j = .survive b f := fun j => by
      simp only [S_all, Finset.mem_union, signedLPosSlots, signedLNegSlots,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨b, f, h, _⟩ | ⟨b, f, h, _⟩) <;> exact ⟨b, f, h⟩
      · rintro ⟨b, f, h⟩
        fin_cases b <;> fin_cases f
        · exact Or.inl ⟨0, 0, h, by decide⟩
        · exact Or.inr ⟨0, 1, h, by decide⟩
        · exact Or.inr ⟨1, 0, h, by decide⟩
        · exact Or.inl ⟨1, 1, h, by decide⟩
    have hmatch : ∀ rd : Fin P.L → SignedLDirRec des, (fun j => (rd j).toSignedL) = rs →
        let A := (Finset.univ.filter fun j : Fin P.L =>
          ∃ b f, rd j = .survHit b f).image TC.Addr.slotOut
        signedLDirOut P R des w rd * signedLOut P R des a M mask rs =
          regDirWord ℛ (signedLPosAddrs rs) (A ∩ signedLPosAddrs rs) w *
            regDirWord ℛ (signedLNegAddrs rs) (A ∩ signedLNegAddrs rs) w *
            signedLOut P R des a M mask rs := by
      intro rd hrd A
      have hunion := LAppSignedLAux.regDirWord_union_of_disjoint_pub ℛ hdisjA (A := A) w
      have hfactor : ∀ (T : Finset (Fin P.L)),
          LAppSignedLAux.envTensorOn' P R T (fun j => signedLDirStepKraus des P.pattern w j (rd j)) *
            signedLOut P R des a M mask rs =
          (T.filter fun j => j ∈ S_all).noncommProd
              (fun j => ℛ.op1 (.slotOut j)
                (if TC.Addr.slotOut j ∈ A then Matrix.vecMulVec w (star w)
                 else 1 - Matrix.vecMulVec w (star w)))
              (fun _ _ _ _ h => ℛ.op1_commute (fun e => h (TC.Addr.slotOut.inj e)) _ _) *
            signedLOut P R des a M mask rs := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp [LAppSignedLAux.envTensorOn'_empty]
        | insert j T hj ih =>
          rw [LAppSignedLAux.envTensorOn'_insert P R hj, Matrix.mul_assoc, ih]
          by_cases hjs : j ∈ S_all
          · obtain ⟨b, f, hrj⟩ := (hmem_all j).mp hjs
            have hmj : mask j = true := by
              cases hm : mask j
              · exact absurd hrj (hkill j hm b f)
              · rfl
            rw [Finset.filter_insert, if_pos hjs,
              Finset.noncommProd_insert_of_notMem _ _ _ _ (by simp [hj])]
            have hstep_single :
                envRegOp (X := Out × P.Junk) (R := R) j
                    (signedLDirStepKraus des P.pattern w j (rd j)) *
                  signedLOut P R des a M mask rs =
                ℛ.op1 (.slotOut j)
                    (if TC.Addr.slotOut j ∈ A then Matrix.vecMulVec w (star w)
                     else 1 - Matrix.vecMulVec w (star w)) *
                  signedLOut P R des a M mask rs := by
              have htoS : (rd j).toSignedL = .survive b f := by
                rw [congrFun hrd j]; exact hrj
              have hmat : signedLDirStepKraus des P.pattern w j (rd j) =
                  ordPairOp (P.pattern j) (liftList .v
                    (if TC.Addr.slotOut j ∈ A then Matrix.vecMulVec w (star w)
                     else 1 - Matrix.vecMulVec w (star w))) := by
                cases hdj : rd j with
                | sampled _ _ => simp [hdj, SignedLDirRec.toSignedL] at htoS
                | discard => simp [hdj, SignedLDirRec.toSignedL] at htoS
                | survMiss b' f' =>
                  have hnotA : TC.Addr.slotOut j ∉ A := by
                    simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                    rintro ⟨j', ⟨b'', f'', hj'⟩, he⟩
                    have := TC.Addr.slotOut.inj he; subst this; simp [hdj] at hj'
                  rw [if_neg hnotA]; rfl
                | survHit b' f' =>
                  have hinA : TC.Addr.slotOut j ∈ A :=
                    Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, b', f', hdj⟩, rfl⟩
                  rw [if_pos hinA]; rfl
              unfold signedLOut
              rw [hmat, LAppSignedLAux.envTensorOn'_split_slot P R j]
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
              congr 1
              simp only [signedLStepKraus, hrj, hmj, if_true, ← envRegOp_mul]
              rw [← Matrix.mul_assoc,
                (commute_ordSignProj_ordPairOp (P.pattern j) (P.pattern j) f _).symm.eq,
                Matrix.mul_assoc,
                envRegOp_mul, envRegOp_mul,
                show envRegOp (X := Out × P.Junk) (R := R) j (ordPairOp (P.pattern j)
                    (liftList .v (if TC.Addr.slotOut j ∈ A then Matrix.vecMulVec w (star w)
                      else 1 - Matrix.vecMulVec w (star w)))) =
                  ℛ.op1 (.slotOut j) (if TC.Addr.slotOut j ∈ A then Matrix.vecMulVec w (star w)
                      else 1 - Matrix.vecMulVec w (star w)) *
                    envRegOp (X := Out × P.Junk) (R := R) j (ordPairOp (P.pattern j) 1) from
                  envRegOp_ordPairOp_liftList_eq P R oL rL hoL hrL (P.pattern j) .v j _,
                Matrix.mul_assoc, ← envRegOp_mul, ordPairOp_one_mul]
              have hco := commute_ordSideOp_op1 P oL rL hoL hrL j (.slotOut j)
                (if TC.Addr.slotOut j ∈ A then Matrix.vecMulVec w (star w)
                 else 1 - Matrix.vecMulVec w (star w))
              have hcs := commute_slotSignOp_op1 P R oL rL hoL hrL j (.slotOut j)
              have hcproj : Commute (ordSignProj k (P.pattern j) f)
                  (((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op
                    (if TC.Addr.slotOut j ∈ A then Matrix.vecMulVec w (star w)
                     else 1 - Matrix.vecMulVec w (star w))) :=
                LAppSignedLAux.commute_ordSignProj_outField_op (P.pattern j) f _
              rw [LAppSignedLAux.op1_slotOut_eq_envRegOp' P R oL rL hoL hrL,
                ← Matrix.mul_assoc, ← envRegOp_mul,
                hcproj.eq, envRegOp_mul, Matrix.mul_assoc,
                ← LAppSignedLAux.op1_slotOut_eq_envRegOp' P R oL rL hoL hrL,
                ← envRegOp_mul]
            have hcommP : Commute
                (envRegOp (X := Out × P.Junk) (R := R) j
                  (signedLDirStepKraus des P.pattern w j (rd j)))
                ((T.filter fun i => i ∈ S_all).noncommProd
                  (fun i => ℛ.op1 (.slotOut i)
                    (if TC.Addr.slotOut i ∈ A then Matrix.vecMulVec w (star w)
                     else 1 - Matrix.vecMulVec w (star w)))
                  (fun i₁ _ i₂ _ _ => ℛ.op1_commute (by
                    intro h; exact absurd (TC.Addr.slotOut.inj h) (by assumption)) _ _)) :=
              Finset.noncommProd_commute _ _ _ _ fun i hi =>
                (commute_op1_envRegOp_of_ne P oL rL hoL hrL (a := .slotOut i) ⟨by simp,
                  by simp [show i ≠ j from fun e => hj (e ▸ (Finset.mem_filter.mp hi).1)]⟩ _ _).symm
            have hcommQ : Commute
                ((T.filter fun i => i ∈ S_all).noncommProd
                  (fun i => ℛ.op1 (.slotOut i)
                    (if TC.Addr.slotOut i ∈ A then Matrix.vecMulVec w (star w)
                     else 1 - Matrix.vecMulVec w (star w)))
                  (fun i₁ _ i₂ _ _ => ℛ.op1_commute (by
                    intro h; exact absurd (TC.Addr.slotOut.inj h) (by assumption)) _ _))
                (ℛ.op1 (.slotOut j)
                  (if TC.Addr.slotOut j ∈ A then Matrix.vecMulVec w (star w)
                   else 1 - Matrix.vecMulVec w (star w))) :=
              (Finset.noncommProd_commute _ _ _ _ fun i hi =>
                ℛ.op1_commute (by simp [show j ≠ i from fun e => hj (e ▸ (Finset.mem_filter.mp hi).1)]) _ _).symm
            rw [← Matrix.mul_assoc, hcommP.eq, Matrix.mul_assoc, hstep_single,
              ← Matrix.mul_assoc, hcommQ.eq, Matrix.mul_assoc]
          · rw [Finset.filter_insert, if_neg hjs]
            have hnotS : ¬ ∃ b f, rs j = .survive b f := fun h => hjs ((hmem_all j).mpr h)
            have h1 : signedLDirStepKraus des P.pattern w j (rd j) = 1 := by
              cases hdj : rd j with
              | sampled _ _ => rfl
              | discard => rfl
              | survMiss b' f' =>
                exact absurd ⟨b', f', by rw [← congrFun hrd j, hdj]; rfl⟩ hnotS
              | survHit b' f' =>
                exact absurd ⟨b', f', by rw [← congrFun hrd j, hdj]; rfl⟩ hnotS
            rw [h1, envRegOp_one, Matrix.one_mul]
      have htot := hfactor Finset.univ
      rw [LAppSignedLAux.envTensorOn'_univ] at htot
      rw [signedLDirOut, htot, ← hunion]
      congr 1
      unfold regDirWord
      have himg : signedLPosAddrs rs ∪ signedLNegAddrs rs = S_all.image TC.Addr.slotOut := by
        simp [S_all, signedLPosAddrs, signedLNegAddrs, Finset.image_union]
      have himg_prod : ∀ (U : Finset (Fin P.L))
          (hc1 : (U.image TC.Addr.slotOut : Set (TC.Addr P.L)).Pairwise (Function.onFun Commute
            fun a => ℛ.op1 a (if a ∈ A then Matrix.vecMulVec w (star w)
              else 1 - Matrix.vecMulVec w (star w))))
          (hc2 : (U : Set (Fin P.L)).Pairwise (Function.onFun Commute
            fun i => ℛ.op1 (.slotOut i) (if TC.Addr.slotOut i ∈ A then Matrix.vecMulVec w (star w)
              else 1 - Matrix.vecMulVec w (star w)))),
          (U.image TC.Addr.slotOut).noncommProd
            (fun a => ℛ.op1 a (if a ∈ A then Matrix.vecMulVec w (star w)
              else 1 - Matrix.vecMulVec w (star w))) hc1 =
          U.noncommProd
            (fun i => ℛ.op1 (.slotOut i) (if TC.Addr.slotOut i ∈ A then Matrix.vecMulVec w (star w)
              else 1 - Matrix.vecMulVec w (star w))) hc2 := by
        intro U; induction U using Finset.induction_on with
        | empty => intro _ _; simp
        | @insert x s hx ih =>
          intro hc1 hc2
          have h1 : (Finset.image TC.Addr.slotOut (insert x s)).noncommProd
              (fun a => ℛ.op1 a (if a ∈ A then Matrix.vecMulVec w (star w)
                else 1 - Matrix.vecMulVec w (star w))) hc1 =
            (insert (TC.Addr.slotOut x) (s.image TC.Addr.slotOut)).noncommProd
              (fun a => ℛ.op1 a (if a ∈ A then Matrix.vecMulVec w (star w)
                else 1 - Matrix.vecMulVec w (star w)))
              (by rwa [← Finset.image_insert]) :=
            Finset.noncommProd_congr (Finset.image_insert _ _ _) (fun _ _ => rfl) _
          rw [h1,
            Finset.noncommProd_insert_of_notMem _ _ _ _ (by simp [Finset.mem_image, hx]),
            Finset.noncommProd_insert_of_notMem _ _ _ _ hx, ih]
      rw [himg, Finset.filter_mem_eq_inter, Finset.univ_inter, himg_prod S_all]
    unfold regCountProj
    rw [Finset.sum_mul_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    simp_rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun q j => match rs j with
        | .sampled ku kv => .sampled ku kv
        | .discard => .discard
        | .survive b f =>
            if TC.Addr.slotOut j ∈ q.1 ∪ q.2 then .survHit b f else .survMiss b f)
      (fun rd =>
        ((Finset.univ.filter fun j : Fin P.L => ∃ b f, rd j = .survHit b f ∧ b + f = 0).image
            TC.Addr.slotOut,
         (Finset.univ.filter fun j : Fin P.L => ∃ b f, rd j = .survHit b f ∧ b + f = 1).image
            TC.Addr.slotOut)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨A₁, A₂⟩ hq
      obtain ⟨hA₁, hA₂⟩ := Finset.mem_product.mp hq
      obtain ⟨hs₁, hc₁⟩ := Finset.mem_powersetCard.mp hA₁
      obtain ⟨hs₂, hc₂⟩ := Finset.mem_powersetCard.mp hA₂
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · funext j; cases hrj : rs j with
        | sampled _ _ => simp [hrj, SignedLDirRec.toSignedL]
        | discard => simp [hrj, SignedLDirRec.toSignedL]
        | survive b f => simp only [hrj]; split_ifs <;> rfl
      · unfold signedLHitPos
        have himg : (Finset.univ.filter fun j : Fin P.L => ∃ b f,
            (match rs j with
             | .sampled ku kv => SignedLDirRec.sampled ku kv | .discard => SignedLDirRec.discard
             | .survive b f => if TC.Addr.slotOut j ∈ A₁ ∪ A₂ then SignedLDirRec.survHit b f
                 else SignedLDirRec.survMiss b f) =
            SignedLDirRec.survHit b f ∧ b + f = 0).image TC.Addr.slotOut = A₁ := by
          ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, ⟨b, f, h, hbf⟩, rfl⟩
            cases hrj : rs j with
            | sampled _ _ => simp [hrj] at h
            | discard => simp [hrj] at h
            | survive b' f' =>
              simp only [hrj] at h
              split_ifs at h with hin
              · cases h; rcases Finset.mem_union.mp hin with h1 | h2
                · exact h1
                · obtain ⟨j', hj', he⟩ := Finset.mem_image.mp (hs₂ h2)
                  have := TC.Addr.slotOut.inj he; subst this
                  obtain ⟨b'', f'', hr', hbf'⟩ := (Finset.mem_filter.mp hj').2
                  rw [hrj] at hr'; cases hr'; rw [hbf] at hbf'; exact absurd hbf' (by decide)
          · intro ha
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hs₁ ha)
            obtain ⟨b, f, hrj, hbf⟩ := (Finset.mem_filter.mp hj).2
            exact ⟨j, ⟨b, f, by simp [hrj, ha], hbf⟩, rfl⟩
        have hcard := Finset.card_image_of_injective
          (s := Finset.univ.filter fun j : Fin P.L => ∃ b f,
            (match rs j with
             | .sampled ku kv => SignedLDirRec.sampled ku kv | .discard => SignedLDirRec.discard
             | .survive b f => if TC.Addr.slotOut j ∈ A₁ ∪ A₂ then SignedLDirRec.survHit b f
                 else SignedLDirRec.survMiss b f) =
            SignedLDirRec.survHit b f ∧ b + f = 0)
          (f := TC.Addr.slotOut) (fun _ _ h => TC.Addr.slotOut.inj h)
        rw [himg] at hcard
        rw [← hc₁, ← hcard]
      · unfold signedLHitNeg
        have himg : (Finset.univ.filter fun j : Fin P.L => ∃ b f,
            (match rs j with
             | .sampled ku kv => SignedLDirRec.sampled ku kv | .discard => SignedLDirRec.discard
             | .survive b f => if TC.Addr.slotOut j ∈ A₁ ∪ A₂ then SignedLDirRec.survHit b f
                 else SignedLDirRec.survMiss b f) =
            SignedLDirRec.survHit b f ∧ b + f = 1).image TC.Addr.slotOut = A₂ := by
          ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, ⟨b, f, h, hbf⟩, rfl⟩
            cases hrj : rs j with
            | sampled _ _ => simp [hrj] at h
            | discard => simp [hrj] at h
            | survive b' f' =>
              simp only [hrj] at h
              split_ifs at h with hin
              · cases h; rcases Finset.mem_union.mp hin with h1 | h2
                · obtain ⟨j', hj', he⟩ := Finset.mem_image.mp (hs₁ h1)
                  have := TC.Addr.slotOut.inj he; subst this
                  obtain ⟨b'', f'', hr', hbf'⟩ := (Finset.mem_filter.mp hj').2
                  rw [hrj] at hr'; cases hr'; rw [hbf] at hbf'; exact absurd hbf' (by decide)
                · exact h2
          · intro ha
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hs₂ ha)
            obtain ⟨b, f, hrj, hbf⟩ := (Finset.mem_filter.mp hj).2
            exact ⟨j, ⟨b, f, by simp [hrj, ha], hbf⟩, rfl⟩
        have hcard := Finset.card_image_of_injective
          (s := Finset.univ.filter fun j : Fin P.L => ∃ b f,
            (match rs j with
             | .sampled ku kv => SignedLDirRec.sampled ku kv | .discard => SignedLDirRec.discard
             | .survive b f => if TC.Addr.slotOut j ∈ A₁ ∪ A₂ then SignedLDirRec.survHit b f
                 else SignedLDirRec.survMiss b f) =
            SignedLDirRec.survHit b f ∧ b + f = 1)
          (f := TC.Addr.slotOut) (fun _ _ h => TC.Addr.slotOut.inj h)
        rw [himg] at hcard
        rw [← hc₂, ← hcard]
    · intro rd hrd
      obtain ⟨h1, hK₁, hK₂⟩ := (Finset.mem_filter.mp hrd).2
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
        Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · intro a ha; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b, f, hdj, hbf⟩ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, b, f, by rw [← congrFun h1 j, hdj]; rfl, hbf⟩, rfl⟩
      · rw [Finset.card_image_of_injective _ (fun _ _ h => TC.Addr.slotOut.inj h)]; exact hK₁
      · intro a ha; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b, f, hdj, hbf⟩ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, b, f, by rw [← congrFun h1 j, hdj]; rfl, hbf⟩, rfl⟩
      · rw [Finset.card_image_of_injective _ (fun _ _ h => TC.Addr.slotOut.inj h)]; exact hK₂
    · rintro ⟨A₁, A₂⟩ hq
      obtain ⟨hA₁, hA₂⟩ := Finset.mem_product.mp hq
      have hs₁ := (Finset.mem_powersetCard.mp hA₁).1
      have hs₂ := (Finset.mem_powersetCard.mp hA₂).1
      ext a
      · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, ⟨b, f, h, hbf⟩, rfl⟩
          cases hrj : rs j with
          | sampled _ _ => simp [hrj] at h
          | discard => simp [hrj] at h
          | survive b' f' =>
            simp only [hrj] at h; split_ifs at h with hin
            · cases h; rcases Finset.mem_union.mp hin with h1 | h2
              · exact h1
              · obtain ⟨j', hj', he⟩ := Finset.mem_image.mp (hs₂ h2)
                have := TC.Addr.slotOut.inj he; subst this
                obtain ⟨b'', f'', hr', hbf'⟩ := (Finset.mem_filter.mp hj').2
                rw [hrj] at hr'; cases hr'; rw [hbf] at hbf'; exact absurd hbf' (by decide)
        · intro ha; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hs₁ ha)
          obtain ⟨b, f, hrj, hbf⟩ := (Finset.mem_filter.mp hj).2
          exact ⟨j, ⟨b, f, by simp [hrj, ha], hbf⟩, rfl⟩
      · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, ⟨b, f, h, hbf⟩, rfl⟩
          cases hrj : rs j with
          | sampled _ _ => simp [hrj] at h
          | discard => simp [hrj] at h
          | survive b' f' =>
            simp only [hrj] at h; split_ifs at h with hin
            · cases h; rcases Finset.mem_union.mp hin with h1 | h2
              · obtain ⟨j', hj', he⟩ := Finset.mem_image.mp (hs₁ h1)
                have := TC.Addr.slotOut.inj he; subst this
                obtain ⟨b'', f'', hr', hbf'⟩ := (Finset.mem_filter.mp hj').2
                rw [hrj] at hr'; cases hr'; rw [hbf] at hbf'; exact absurd hbf' (by decide)
              · exact h2
        · intro ha; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hs₂ ha)
          obtain ⟨b, f, hrj, hbf⟩ := (Finset.mem_filter.mp hj).2
          exact ⟨j, ⟨b, f, by simp [hrj, ha], hbf⟩, rfl⟩
    · intro rd hrd
      have h1 := (Finset.mem_filter.mp hrd).2.1
      funext j
      have hto := congrFun h1 j
      cases hdj : rd j with
      | sampled ku kv => simp [hdj, SignedLDirRec.toSignedL] at hto; simp [← hto]
      | discard => simp [hdj, SignedLDirRec.toSignedL] at hto; simp [← hto]
      | survMiss b f =>
        simp [hdj, SignedLDirRec.toSignedL] at hto
        have hnot : TC.Addr.slotOut j ∉
            (Finset.univ.filter fun i : Fin P.L => ∃ b' f', rd i = .survHit b' f' ∧ b' + f' = 0).image TC.Addr.slotOut ∪
            (Finset.univ.filter fun i : Fin P.L => ∃ b' f', rd i = .survHit b' f' ∧ b' + f' = 1).image TC.Addr.slotOut := by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro (⟨i, ⟨_, _, hi, _⟩, he⟩ | ⟨i, ⟨_, _, hi, _⟩, he⟩) <;>
          · have := TC.Addr.slotOut.inj he; subst this; simp [hdj] at hi
        simp [← hto, hdj, if_neg hnot]
      | survHit b f =>
        simp [hdj, SignedLDirRec.toSignedL] at hto
        have hin : TC.Addr.slotOut j ∈
            (Finset.univ.filter fun i : Fin P.L => ∃ b' f', rd i = .survHit b' f' ∧ b' + f' = 0).image TC.Addr.slotOut ∪
            (Finset.univ.filter fun i : Fin P.L => ∃ b' f', rd i = .survHit b' f' ∧ b' + f' = 1).image TC.Addr.slotOut := by
          rw [Finset.mem_union]; fin_cases b <;> fin_cases f
          · left; exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, 0, 0, hdj, by decide⟩, rfl⟩
          · right; exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, 0, 1, hdj, by decide⟩, rfl⟩
          · right; exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, 1, 0, hdj, by decide⟩, rfl⟩
          · left; exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, 1, 1, hdj, by decide⟩, rfl⟩
        dsimp only; rw [← hto]; simp only [if_pos hin]
    · rintro ⟨A₁, A₂⟩ hq
      obtain ⟨hA₁, hA₂⟩ := Finset.mem_product.mp hq
      have hs₁ := (Finset.mem_powersetCard.mp hA₁).1
      have hs₂ := (Finset.mem_powersetCard.mp hA₂).1
      let rd : Fin P.L → SignedLDirRec des := fun j =>
        match rs j with
        | .sampled ku kv => .sampled ku kv
        | .discard => .discard
        | .survive b f =>
            if TC.Addr.slotOut j ∈ A₁ ∪ A₂ then .survHit b f else .survMiss b f
      have hrd : (fun j => (rd j).toSignedL) = rs := by
        funext j; dsimp [rd]; cases rs j <;> simp [SignedLDirRec.toSignedL]; split_ifs <;> rfl
      have hAeq : (Finset.univ.filter fun j : Fin P.L => ∃ b f, rd j = .survHit b f).image TC.Addr.slotOut =
          A₁ ∪ A₂ := by
        ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨j, ⟨b, f, h⟩, rfl⟩
          dsimp [rd] at h; cases hrj : rs j <;> simp [hrj] at h
          split_ifs at h with hin
          · exact hin
        · intro ha
          rcases ha with h1 | h2
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hs₁ h1)
            obtain ⟨b, f, hrj, _⟩ := (Finset.mem_filter.mp hj).2
            exact ⟨j, ⟨b, f, by simp [rd, hrj, h1]⟩, rfl⟩
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hs₂ h2)
            obtain ⟨b, f, hrj, _⟩ := (Finset.mem_filter.mp hj).2
            exact ⟨j, ⟨b, f, by simp [rd, hrj, h2]⟩, rfl⟩
      have hQ1 : (A₁ ∪ A₂) ∩ signedLPosAddrs rs = A₁ := by
        ext a; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hP⟩ => h.elim id fun h2 => absurd hP (Finset.disjoint_left.mp hdisjA.symm (hs₂ h2)),
          fun h => ⟨Or.inl h, hs₁ h⟩⟩
      have hQ2 : (A₁ ∪ A₂) ∩ signedLNegAddrs rs = A₂ := by
        ext a; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hN⟩ => h.elim (fun h1 => absurd hN (Finset.disjoint_left.mp hdisjA (hs₁ h1))) id,
          fun h => ⟨Or.inr h, hs₂ h⟩⟩
      have hm := hmatch rd hrd
      dsimp only at hm
      rw [hAeq, show (A₁ ∪ A₂) ∩ signedLPosAddrs rs = A₁ from hQ1, hQ2] at hm
      dsimp only
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hm]
      have hP1H := LAppSignedLAux.regDirWord_isHermitian_pub ℛ (signedLPosAddrs rs) A₁ w
      have hP2H := LAppSignedLAux.regDirWord_isHermitian_pub ℛ (signedLNegAddrs rs) A₂ w
      have hP12 := LAppSignedLAux.regDirWord_mul_self_pub ℛ (signedLPosAddrs rs) A₁ hw
      have hP22 := LAppSignedLAux.regDirWord_mul_self_pub ℛ (signedLNegAddrs rs) A₂ hw
      have hc := LAppSignedLAux.commute_regDirWord_of_disjoint_pub ℛ hdisjA (A₁ := A₁) (A₂ := A₂) w
      rw [← LAppSignedLAux.re_star_dotProduct_self_out P R]
      conv_lhs => rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      conv_rhs => rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP1H.eq, hP2H.eq]
      have hproj_eq : regDirWord ℛ (signedLNegAddrs rs) A₂ w * regDirWord ℛ (signedLPosAddrs rs) A₁ w *
          (regDirWord ℛ (signedLPosAddrs rs) A₁ w * regDirWord ℛ (signedLNegAddrs rs) A₂ w) =
          regDirWord ℛ (signedLPosAddrs rs) A₁ w * regDirWord ℛ (signedLNegAddrs rs) A₂ w := by
        calc regDirWord ℛ (signedLNegAddrs rs) A₂ w * regDirWord ℛ (signedLPosAddrs rs) A₁ w *
              (regDirWord ℛ (signedLPosAddrs rs) A₁ w * regDirWord ℛ (signedLNegAddrs rs) A₂ w)
            = regDirWord ℛ (signedLNegAddrs rs) A₂ w *
                (regDirWord ℛ (signedLPosAddrs rs) A₁ w * regDirWord ℛ (signedLPosAddrs rs) A₁ w) *
                regDirWord ℛ (signedLNegAddrs rs) A₂ w := by simp only [Matrix.mul_assoc]
          _ = regDirWord ℛ (signedLPosAddrs rs) A₁ w *
                (regDirWord ℛ (signedLNegAddrs rs) A₂ w * regDirWord ℛ (signedLNegAddrs rs) A₂ w) := by
              rw [hP12, ← hc.eq, Matrix.mul_assoc]
          _ = regDirWord ℛ (signedLPosAddrs rs) A₁ w * regDirWord ℛ (signedLNegAddrs rs) A₂ w := by
              rw [hP22]
      refine congrArg (fun M => (star v ⬝ᵥ M *ᵥ v).re) ?_
      calc (signedLOut P R des a M mask rs)ᴴ *
            (regDirWord ℛ (signedLPosAddrs rs) A₁ w * regDirWord ℛ (signedLNegAddrs rs) A₂ w *
              signedLOut P R des a M mask rs)
          = (signedLOut P R des a M mask rs)ᴴ *
              (regDirWord ℛ (signedLPosAddrs rs) A₁ w * regDirWord ℛ (signedLNegAddrs rs) A₂ w) *
              signedLOut P R des a M mask rs := by simp only [Matrix.mul_assoc]
        _ = (signedLOut P R des a M mask rs)ᴴ *
              (regDirWord ℛ (signedLNegAddrs rs) A₂ w * regDirWord ℛ (signedLPosAddrs rs) A₁ w *
                (regDirWord ℛ (signedLPosAddrs rs) A₁ w * regDirWord ℛ (signedLNegAddrs rs) A₂ w)) *
              signedLOut P R des a M mask rs := by rw [hproj_eq]
        _ = (signedLOut P R des a M mask rs)ᴴ *
              (regDirWord ℛ (signedLNegAddrs rs) A₂ w * regDirWord ℛ (signedLPosAddrs rs) A₁ w) *
              (regDirWord ℛ (signedLPosAddrs rs) A₁ w * regDirWord ℛ (signedLNegAddrs rs) A₂ w *
                signedLOut P R des a M mask rs) := by simp only [Matrix.mul_assoc]

end OutAndRecovery

section DirBounds

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  (des : Design (TC.Dat k))

namespace LAppSignedLAux

private theorem trace_ordSignProj_ordPairOp_mul_regState {k D : ℕ} {In Out R : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out] [Fintype R] [DecidableEq R]
    (P : TC.Protocol D In Out) (i : Fin P.L) (f : Fin 2) (A : CMatrix (TC.Dat k × TC.Dat k))
    (w : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    (ordSignProj k (P.pattern i) f * ordPairOp (P.pattern i) A *
        regState (X := Fin D × P.Mem) (R := R) i w).trace =
      (A * pairState P i f w).trace := by
  let ρ := regState (X := Fin D × P.Mem) (R := R) i w
  let emb : TC.Dat k × TC.Dat k → Option (LC.Lab2 k ⊕ LC.Lab2 k) :=
    fun q => some (sideLab (P.pattern i) (.ord f q.1 q.2))
  have hemb_inj : Function.Injective emb := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
    have := congrArg ordPart h
    simp only [emb, ordPart_sideLab, Option.some.injEq, Prod.mk.injEq] at this
    exact Prod.ext this.2.2.1 this.2.2.2
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, ordSignProj, Matrix.diagonal_mul,
    ordPairOp_apply, pairState, Matrix.of_apply]
  have hterm : ∀ c₁ c₂ : Option (LC.Lab2 k ⊕ LC.Lab2 k),
      (match ordPart c₁ with | some (b', f', _, _) => if b' = P.pattern i ∧ f' = f then (1 : ℂ) else 0 | none => 0) *
      (match ordPart c₁, ordPart c₂ with
       | some (s', f', u', v'), some (s, f₂, u, v) =>
           if s' = P.pattern i ∧ s = P.pattern i ∧ f' = f₂ then A (u', v') (u, v) else 0
       | _, _ => 0) * ρ c₂ c₁ =
      ∑ q₁ : TC.Dat k × TC.Dat k, ∑ q₂ : TC.Dat k × TC.Dat k,
        if c₁ = emb q₁ ∧ c₂ = emb q₂ then A q₁ q₂ * ρ (emb q₂) (emb q₁) else 0 := by
    intro c₁ c₂
    cases h1 : ordPart c₁ with
    | none =>
      dsimp only; rw [zero_mul, zero_mul]; symm
      refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => ?_
      split_ifs with h
      · rw [h.1, ordPart_sideLab] at h1; simp at h1
      · rfl
    | some p₁ =>
      rcases p₁ with ⟨s₁, f₁, u₁, v₁⟩
      cases h2 : ordPart c₂ with
      | none =>
        dsimp only; rw [mul_zero, zero_mul]; symm
        refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => ?_
        split_ifs with h
        · rw [h.2, ordPart_sideLab] at h2; simp at h2
        · rfl
      | some p₂ =>
        rcases p₂ with ⟨s₂, f₂, u₂, v₂⟩
        dsimp only
        by_cases hcond : s₁ = P.pattern i ∧ s₂ = P.pattern i ∧ f₁ = f ∧ f₂ = f
        · rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
          have hc₁ : c₁ = emb (u₁, v₁) := by
            cases c₁ with
            | none => simp [ordPart] at h1
            | some s => cases s with
              | inl l => cases l <;> simp [ordPart] at h1; rcases h1 with ⟨hp, rfl, rfl, rfl⟩; simp [emb, sideLab, hp]
              | inr l => cases l <;> simp [ordPart] at h1; rcases h1 with ⟨hp, rfl, rfl, rfl⟩; simp [emb, sideLab, hp]
          have hc₂ : c₂ = emb (u₂, v₂) := by
            cases c₂ with
            | none => simp [ordPart] at h2
            | some s => cases s with
              | inl l => cases l <;> simp [ordPart] at h2; rcases h2 with ⟨hp, rfl, rfl, rfl⟩; simp [emb, sideLab, hp]
              | inr l => cases l <;> simp [ordPart] at h2; rcases h2 with ⟨hp, rfl, rfl, rfl⟩; simp [emb, sideLab, hp]
          simp only [and_self, if_true, one_mul]; symm
          rw [Finset.sum_eq_single (u₁, v₁)]
          · rw [Finset.sum_eq_single (u₂, v₂)]
            · simp [hc₁, hc₂]
            · intro q₂ _ hq₂; rw [if_neg (fun h => hq₂ (hemb_inj (h.2.symm.trans hc₂)))]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro q₁ _ hq₁
            exact Finset.sum_eq_zero fun q₂ _ =>
              if_neg (fun h => hq₁ (hemb_inj (h.1.symm.trans hc₁)))
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hzero : (if s₁ = P.pattern i ∧ f₁ = f then (1 : ℂ) else 0) *
              (if s₁ = P.pattern i ∧ s₂ = P.pattern i ∧ f₁ = f₂ then A (u₁, v₁) (u₂, v₂) else 0) *
              ρ c₂ c₁ = 0 := by
            split_ifs with h1' h2'
            · exact absurd ⟨h1'.1, h2'.2.1, h1'.2, h2'.2.2.symm.trans h1'.2⟩ hcond
            · simp
            · simp
            · simp
          rw [hzero]; symm
          refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => ?_
          split_ifs with h
          · rw [h.1, ordPart_sideLab] at h1; rw [h.2, ordPart_sideLab] at h2
            simp only [Option.some.injEq, Prod.mk.injEq] at h1 h2
            exact absurd ⟨h1.1.symm, h2.1.symm, h1.2.1.symm, h2.2.1.symm⟩ hcond
          · rfl
  calc ∑ c₁, ∑ c₂, (ordSignProj k (P.pattern i) f * ordPairOp (P.pattern i) A) c₁ c₂ * ρ c₂ c₁
      = ∑ c₁, ∑ c₂, ∑ q₁, ∑ q₂,
          (if emb q₁ = c₁ ∧ emb q₂ = c₂ then A q₁ q₂ * ρ (emb q₂) (emb q₁) else 0) :=
        Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => by
          simp only [ordSignProj, Matrix.diagonal_mul, ordPairOp_apply]
          exact (hterm c₁ c₂).trans
            (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [eq_comm])
    _ = ∑ q₁, ∑ q₂, ∑ c₁, ∑ c₂,
          (if emb q₁ = c₁ ∧ emb q₂ = c₂ then A q₁ q₂ * ρ (emb q₂) (emb q₁) else 0) := by
        calc ∑ c₁, ∑ c₂, ∑ q₁, ∑ q₂,
              (if emb q₁ = c₁ ∧ emb q₂ = c₂ then A q₁ q₂ * ρ (emb q₂) (emb q₁) else 0)
            = ∑ q₁, ∑ c₁, ∑ c₂, ∑ q₂,
                (if emb q₁ = c₁ ∧ emb q₂ = c₂ then A q₁ q₂ * ρ (emb q₂) (emb q₁) else 0) := by
                trans ∑ c₁, ∑ q₁, ∑ c₂, ∑ q₂,
                    (if emb q₁ = c₁ ∧ emb q₂ = c₂ then A q₁ q₂ * ρ (emb q₂) (emb q₁) else 0)
                · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                · exact Finset.sum_comm
          _ = ∑ q₁, ∑ q₂, ∑ c₁, ∑ c₂,
                (if emb q₁ = c₁ ∧ emb q₂ = c₂ then A q₁ q₂ * ρ (emb q₂) (emb q₁) else 0) := by
                refine Finset.sum_congr rfl fun q₁ _ => ?_
                trans ∑ c₁, ∑ q₂, ∑ c₂,
                    (if emb q₁ = c₁ ∧ emb q₂ = c₂ then A q₁ q₂ * ρ (emb q₂) (emb q₁) else 0)
                · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                · exact Finset.sum_comm
    _ = ∑ q₁, ∑ q₂, A q₁ q₂ * ρ (emb q₂) (emb q₁) := by
        refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
        rw [Finset.sum_eq_single (emb q₁)]
        · rw [Finset.sum_eq_single (emb q₂)]
          · simp
          · intro c₂ _ hc₂; simp [Ne.symm hc₂]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro c₁ _ hc₁; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hc₁]
        · intro h; exact absurd (Finset.mem_univ _) h

private theorem signedLDirKraus_survHit_adj_mul {k L : ℕ} (des : Design (TC.Dat k))
    (pat : Fin L → Bool) (a : ℝ) (M : CMatrix (TC.Dat k)) (mask : Fin L → Bool)
    {w : TC.Dat k → ℂ} (hw : star w ⬝ᵥ w = 1) (s : Fin L) (r : Fin L → SignedLDirRec des) (b f : Fin 2) :
    let rs : SampleSeq L des := fun j => (r j).sample
    let Ku := signedLKrausU des pat a M s rs b
    let Fv := (2⁻¹ : ℂ) • Cv des pat a s rs
    let Pw := Matrix.vecMulVec w (star w)
    (signedLDirKraus des pat a M mask w s r (.survHit b f))ᴴ *
        signedLDirKraus des pat a M mask w s r (.survHit b f) =
      if mask s then
        ((2⁻¹ : ℝ) : ℂ) • (ordSignProj k (pat s) f *
          ordPairOp (pat s) ((Kuᴴ * Ku) ⊗ₖ (Fvᴴ * Pw * Fv)))
      else 0 := by
  intro rs Ku Fv Pw
  by_cases hm : mask s = true
  · rw [if_pos hm]
    have hPwH : Pwᴴ = Pw := (Matrix.posSemidef_vecMulVec_self_star w).isHermitian.eq
    have hPw2 : Pw * Pw = Pw := by
      dsimp only [Pw]; rw [Matrix.vecMulVec_mul_vecMulVec, hw, one_smul]
    have hK_eq : signedLDirKraus des pat a M mask w s r (.survHit b f) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
          (ordSignProj k (pat s) f * ordPairOp (pat s) (Ku ⊗ₖ (Pw * Fv))) := by
      change signedLDirStepKraus des pat w s (.survHit b f) *
          (signedLStepKraus des pat a M mask s rs (.survive b f) * regKraus des none) = _
      simp only [signedLDirStepKraus, signedLStepKraus, hm, if_true, Matrix.mul_assoc,
        ordPairOp_mul_regKraus_none, Matrix.mul_smul, liftList]
      rw [← Matrix.mul_assoc, (commute_ordSignProj_ordPairOp (pat s) (pat s) f _).symm.eq,
        Matrix.mul_assoc, ← ordPairOp_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hsq2 : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hK_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq2]
    congr 1
    rw [Matrix.conjTranspose_mul, (ordSignProj_isHermitian k (pat s) f).eq,
      ordPairOp_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.mul_assoc, ← Matrix.mul_assoc (ordSignProj k (pat s) f),
      ordSignProj_mul_ordSignProj, if_pos rfl,
      (commute_ordSignProj_ordPairOp (pat s) (pat s) f _).eq,
      ← Matrix.mul_assoc (ordPairOp (pat s) _), ← ordPairOp_mul, ← Matrix.mul_kronecker_mul,
      (commute_ordSignProj_ordPairOp (pat s) (pat s) f _).symm.eq]
    congr 2; congr 1
    rw [Matrix.conjTranspose_mul, hPwH, Matrix.mul_assoc, ← Matrix.mul_assoc Pw, hPw2,
      ← Matrix.mul_assoc]
  · rw [if_neg hm]
    simp [signedLDirKraus, signedLKraus, signedLStepKraus, SignedLDirRec.toSignedL, hm]

end LAppSignedLAux

/-- **Exact sign symmetry from `[H6]` (`pairState_A`)** (`[H21]` (2)): at every `A` slot, for
every POVM outcome `b : Fin 2`, the ordinary signs `f = 0` and `f = 1` have equal conditional
probability of surviving and passing `|w⟩⟨w|`. -/
theorem signedLDir_sign_balanced
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin P.L → Bool) (hmask : ∀ s, mask s = true → P.pattern s = false)
    {w : TC.Dat k → ℂ} (hw : star w ⬝ᵥ w = 1)
    (i : Fin P.L) (b : Fin 2) (r : Fin P.L → SignedLDirRec des) :
    let hA := LC.boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) H Y θ
    let dev := signedLDirDevice des P.pattern a ha hlam0 hlam8 hbd hM hM_norm mask hw
    let Q := devLaw P dev (LC.boxA2 S p 0 H Y θ) VB hA hB ψ hψ
    Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit b 0)) =
      Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit b 1)) := by
  intro hA dev Q
  rw [devLaw_prefixMass_succ P dev (LC.boxA2 S p 0 H Y θ) VB hA hB ψ hψ i r (.survHit b 0),
    devLaw_prefixMass_succ P dev (LC.boxA2 S p 0 H Y θ) VB hA hB ψ hψ i r (.survHit b 1)]
  by_cases hm : mask i = true
  · have hpi : P.pattern i = false := hmask i hm
    have hblk : ∀ ω, ω.2.2 i ≠ none → devHistory P dev (LC.boxA2 S p 0 H Y θ) VB ψ r i ω = 0 :=
      fun _ hω => devHistory_blank P dev (LC.boxA2 S p 0 H Y θ) VB ψ r le_rfl hω
    have hp0 := pairState_A P S hp.2 H Y θ VB hpi hblk 0
    have hp1 := pairState_A P S hp.2 H Y θ VB hpi hblk 1
    have hK := fun f : Fin 2 =>
      LAppSignedLAux.signedLDirKraus_survHit_adj_mul des P.pattern a M mask hw i r b f
    change ((signedLDirKraus des P.pattern a M mask w i r (.survHit b 0))ᴴ *
        signedLDirKraus des P.pattern a M mask w i r (.survHit b 0) * _).trace.re =
      ((signedLDirKraus des P.pattern a M mask w i r (.survHit b 1))ᴴ *
        signedLDirKraus des P.pattern a M mask w i r (.survHit b 1) * _).trace.re
    rw [hK 0, hK 1, if_pos hm, if_pos hm, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_smul, Matrix.trace_smul,
      LAppSignedLAux.trace_ordSignProj_ordPairOp_mul_regState,
      LAppSignedLAux.trace_ordSignProj_ordPairOp_mul_regState, hp0, hp1]
  · simp [dev, signedLDirDevice, signedLDirKraus, signedLKraus, signedLStepKraus,
      SignedLDirRec.toSignedL, hm]

/-- **Conditional centering of the signed hit indicator** (`[H21]` (2)):
`E[(-1)^{b + f} 1_{survHit b f} | before i] = 0`. -/
theorem signedLDir_diff_condExp_zero
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin P.L → Bool) (hmask : ∀ s, mask s = true → P.pattern s = false)
    {w : TC.Dat k → ℂ} (hw : star w ⬝ᵥ w = 1)
    (i : Fin P.L) (r : Fin P.L → SignedLDirRec des) :
    let hA := LC.boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) H Y θ
    let dev := signedLDirDevice des P.pattern a ha hlam0 hlam8 hbd hM hM_norm mask hw
    let Q := devLaw P dev (LC.boxA2 S p 0 H Y θ) VB hA hB ψ hψ
    Q.condExp i (signedLHitDiff i) r = 0 := by
  intro hA dev Q
  have had : Records.DependsUpTo (Rec := fun _ => SignedLDirRec des) i (signedLHitDiff i) :=
    fun r₁ r₂ h => by simp [signedLHitDiff, h i le_rfl]
  rw [Q.condExp_eq_sum_update had r]
  have hsum : ∑ x : SignedLDirRec des,
      Q.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
        signedLHitDiff i (Function.update r i x) = 0 := by
    have hfilt : ∑ x : SignedLDirRec des,
        Q.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
          signedLHitDiff i (Function.update r i x) =
      ∑ bf : Fin 2 × Fin 2,
        Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit bf.1 bf.2)) *
          LC.flowSign (bf.1 + bf.2) := by
      symm
      have heq_f : ∀ bf : Fin 2 × Fin 2,
          Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit bf.1 bf.2)) *
            LC.flowSign (bf.1 + bf.2) =
          Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit bf.1 bf.2)) *
            signedLHitDiff i (Function.update r i (.survHit bf.1 bf.2)) := fun bf => by
        simp [signedLHitDiff]
      simp_rw [heq_f]
      rw [← Finset.sum_image (f := fun x =>
          Q.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
            signedLHitDiff i (Function.update r i x))
        (g := fun bf : Fin 2 × Fin 2 => SignedLDirRec.survHit bf.1 bf.2)
        (by rintro ⟨b₁, f₁⟩ _ ⟨b₂, f₂⟩ _ h; cases h; rfl)]
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      cases x with
      | sampled _ _ => simp [signedLHitDiff]
      | discard => simp [signedLHitDiff]
      | survMiss _ _ => simp [signedLHitDiff]
      | survHit b f =>
        exact absurd (Finset.mem_image.mpr ⟨(b, f), Finset.mem_univ _, rfl⟩) hx
    rw [hfilt, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hflow_add : ∀ x y : Fin 2, LC.flowSign (x + y) = LC.flowSign x * LC.flowSign y := by
      intro x y; fin_cases x <;> fin_cases y <;> simp [LC.flowSign]
    rw [Fin.sum_univ_two,
      signedLDir_sign_balanced P des S hp H Y θ VB hB ψ hψ a ha hlam0 hlam8 hbd hM hM_norm
        mask hmask hw i b r,
      hflow_add b 0, hflow_add b 1, LC.flowSign_zero, LC.flowSign_one]
    ring
  rw [hsum, zero_div]

/-- **Quarter comparison with the conditional shadow mean** for `signedLDirDevice`. -/
theorem signedLDir_hit_prob_eq_quarter_condExp
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin P.L → Bool) (hmask : ∀ s, mask s = true → P.pattern s = false)
    {w : TC.Dat k → ℂ} (hw : star w ⬝ᵥ w = 1)
    (i : Fin P.L) (r : Fin P.L → SignedLDirRec des) :
    let dev := signedLDirDevice des P.pattern a ha hlam0 hlam8 hbd hM hM_norm mask hw
    let Q := devLaw P dev VA VB hA hB ψ hψ
    let hZ : (Matrix.vecMulVec w (star w)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star w
    Q.condProb i {r' | ∃ b f : Fin 2, r' i = .survHit b f} r =
      if mask i then
        4⁻¹ * Q.condExp i
          (fun r' => weightedTraceEst des P.pattern a .v (Matrix.vecMulVec w (star w)) i
            (fun j => (r' j).sample)) r
      else 0 := by
  intro dev Q hZ
  have href := signedLDirDevice_refinesSample des P.pattern a ha hlam0 hlam8 hbd hM hM_norm mask hw
  have hce := condExp_weightedTraceEst_of_refinesSample P des dev (fun _ x => x.sample)
    VA VB hA hB ψ hψ href a .v (Matrix.vecMulVec w (star w)) i r
  have hind_eq : ∀ r' : Fin P.L → SignedLDirRec des,
      ({r'' | ∃ b f : Fin 2, r'' i = .survHit b f}).indicator (fun _ => (1 : ℝ)) r' =
        ∑ bf : Fin 2 × Fin 2,
          ({r'' | r'' i = .survHit bf.1 bf.2}).indicator (fun _ => (1 : ℝ)) r' := fun r' => by
    cases h : r' i with
    | sampled _ _ => simp [Set.indicator, h]
    | discard => simp [Set.indicator, h]
    | survMiss _ _ => simp [Set.indicator, h]
    | survHit b f =>
      have hmem : r' ∈ {r'' : Fin P.L → SignedLDirRec des | ∃ b f : Fin 2, r'' i = .survHit b f} :=
        ⟨b, f, h⟩
      rw [Set.indicator_of_mem hmem]
      rw [Finset.sum_eq_single (b, f)]
      · simp [Set.indicator, h]
      · rintro ⟨b', f'⟩ _ hne
        simp [Set.indicator, h, show ¬ (b = b' ∧ f = f') from fun ⟨e1, e2⟩ => hne (by subst e1 e2; rfl)]
      · intro hn; exact absurd (Finset.mem_univ _) hn
  have hprob : Q.condProb i {r' | ∃ b f : Fin 2, r' i = .survHit b f} r =
      (∑ bf : Fin 2 × Fin 2,
        Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit bf.1 bf.2))) /
      Q.prefixMass i r := by
    have had : Records.DependsUpTo (Rec := fun _ => SignedLDirRec des) i
        (({r'' : Fin P.L → SignedLDirRec des | ∃ b f : Fin 2, r'' i = .survHit b f}).indicator
          (fun _ => (1 : ℝ))) :=
      fun r₁ r₂ h => by simp [Set.indicator, h i le_rfl]
    unfold Records.condProb
    rw [Q.condExp_eq_sum_update had r]
    congr 1
    symm
    rw [← Finset.sum_image (f := fun x => Q.prefixMass ((i : ℕ) + 1) (Function.update r i x))
      (g := fun bf : Fin 2 × Fin 2 => SignedLDirRec.survHit bf.1 bf.2)
      (by rintro ⟨b₁, f₁⟩ _ ⟨b₂, f₂⟩ _ h; cases h; rfl)]
    calc ∑ x ∈ Finset.univ.image (fun bf : Fin 2 × Fin 2 => SignedLDirRec.survHit bf.1 bf.2),
            Q.prefixMass ((i : ℕ) + 1) (Function.update r i x)
        = ∑ x ∈ Finset.univ.image (fun bf : Fin 2 × Fin 2 => SignedLDirRec.survHit bf.1 bf.2),
            Q.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
              ({r'' | ∃ b f : Fin 2, r'' i = .survHit b f}).indicator (fun _ => (1 : ℝ))
                (Function.update r i x) :=
          Finset.sum_congr rfl fun x hx => by
            obtain ⟨⟨b, f⟩, -, rfl⟩ := Finset.mem_image.mp hx
            have hmem : Function.update r i (SignedLDirRec.survHit b f) ∈
                {r'' : Fin P.L → SignedLDirRec des | ∃ b f : Fin 2, r'' i = .survHit b f} :=
              ⟨b, f, by simp⟩
            rw [Set.indicator_of_mem hmem, mul_one]
      _ = ∑ x : SignedLDirRec des,
            Q.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
              ({r'' | ∃ b f : Fin 2, r'' i = .survHit b f}).indicator (fun _ => (1 : ℝ))
                (Function.update r i x) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
          cases x with
          | sampled _ _ => simp [Set.indicator]
          | discard => simp [Set.indicator]
          | survMiss _ _ => simp [Set.indicator]
          | survHit b f =>
            exact absurd (Finset.mem_image.mpr ⟨(b, f), Finset.mem_univ _, rfl⟩) hx
  rw [hprob]
  by_cases hm : mask i = true
  · have hpi : P.pattern i = false := hmask i hm
    have hin : inList P.pattern .v i = true := by simp [inList, hpi]
    rw [if_pos hm, hce, if_pos hin]
    have hsum_KK : ∑ bf : Fin 2 × Fin 2,
        (signedLDirKraus des P.pattern a M mask w i r (.survHit bf.1 bf.2))ᴴ *
          signedLDirKraus des P.pattern a M mask w i r (.survHit bf.1 bf.2) =
        ((8⁻¹ : ℝ) : ℂ) • ordPairOp (P.pattern i)
          ((1 : CMatrix (TC.Dat k)) ⊗ₖ
            (Cv des P.pattern a i (fun j => (r j).sample) *
              Matrix.vecMulVec w (star w) *
              Cv des P.pattern a i (fun j => (r j).sample))) := by
      let rs : SampleSeq P.L des := fun j => (r j).sample
      let Cv_i := Cv des P.pattern a i rs
      let Fv := (2⁻¹ : ℂ) • Cv_i
      let Pw := Matrix.vecMulVec w (star w)
      have hterm : ∀ bf : Fin 2 × Fin 2,
          (signedLDirKraus des P.pattern a M mask w i r (.survHit bf.1 bf.2))ᴴ *
            signedLDirKraus des P.pattern a M mask w i r (.survHit bf.1 bf.2) =
          ((2⁻¹ : ℝ) : ℂ) • (ordSignProj k (P.pattern i) bf.2 *
            ordPairOp (P.pattern i) (((signedLKrausU des P.pattern a M i rs bf.1)ᴴ *
              signedLKrausU des P.pattern a M i rs bf.1) ⊗ₖ (Fvᴴ * Pw * Fv))) := fun bf => by
        have h := LAppSignedLAux.signedLDirKraus_survHit_adj_mul
          des P.pattern a M mask hw i r bf.1 bf.2
        simpa only [if_pos hm] using h
      simp_rw [hterm, ← Finset.smul_sum]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hinner_b : ∀ f : Fin 2,
          ∑ b : Fin 2, ordSignProj k (P.pattern i) f *
            ordPairOp (P.pattern i) (((signedLKrausU des P.pattern a M i rs b)ᴴ *
              signedLKrausU des P.pattern a M i rs b) ⊗ₖ (Fvᴴ * Pw * Fv)) =
          ordSignProj k (P.pattern i) f * ordPairOp (P.pattern i) (1 ⊗ₖ (Fvᴴ * Pw * Fv)) := fun f => by
        rw [← Finset.mul_sum]; congr 1
        rw [Fin.sum_univ_two, ← ordPairOp_add, ← Matrix.add_kronecker,
          show (signedLKrausU des P.pattern a M i rs 0)ᴴ *
                signedLKrausU des P.pattern a M i rs 0 +
              (signedLKrausU des P.pattern a M i rs 1)ᴴ *
                signedLKrausU des P.pattern a M i rs 1 = 1 by
            rw [← Fin.sum_univ_two (f := fun b : Fin 2 =>
              (signedLKrausU des P.pattern a M i rs b)ᴴ *
                signedLKrausU des P.pattern a M i rs b)]
            exact signedLKrausU_complete des P.pattern a ha hlam0 hlam8 hbd hM hM_norm i rs]
      simp_rw [hinner_b]
      rw [← Finset.sum_mul, Fin.sum_univ_two, ordSignProj_add, ordPairOp_one_mul]
      have hFv_mul : Fvᴴ * Pw * Fv = ((4⁻¹ : ℝ) : ℂ) • (Cv_i * Pw * Cv_i) := by
        dsimp only [Fv]
        rw [Matrix.conjTranspose_smul, (Cv_posDef des P.pattern a i rs).isHermitian.eq,
          Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1; norm_num
      rw [hFv_mul, Matrix.kronecker_smul, ordPairOp_smul, smul_smul]
      congr 1; norm_num
    have hnum : ∑ bf : Fin 2 × Fin 2,
        Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit bf.1 bf.2)) =
      8⁻¹ * (Matrix.vecMulVec w (star w) *
        (Cv des P.pattern a i (fun j => (r j).sample) *
          QIT.partialTraceA (envPairState P i
            (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i)) *
          Cv des P.pattern a i (fun j => (r j).sample))).trace.re := by
      have hstep : ∀ bf : Fin 2 × Fin 2,
          Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit bf.1 bf.2)) =
          ((signedLDirKraus des P.pattern a M mask w i r (.survHit bf.1 bf.2))ᴴ *
            signedLDirKraus des P.pattern a M mask w i r (.survHit bf.1 bf.2) *
            regState (X := Fin D × P.Mem) (R := R) i
              (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i)).trace.re := fun bf =>
        devLaw_prefixMass_succ P dev VA VB hA hB ψ hψ i r (.survHit bf.1 bf.2)
      simp_rw [hstep]
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hsum_KK,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        trace_ordPairOp_mul_regState]
      have htrA := QIT.trace_kronecker_one_mul_eq_trace_mul_partialTraceA
        (envPairState P i (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i))
        (Cv des P.pattern a i (fun j => (r j).sample) *
          Matrix.vecMulVec w (star w) *
          Cv des P.pattern a i (fun j => (r j).sample))
      rw [show ((1 : CMatrix (TC.Dat k)) ⊗ₖ
            (Cv des P.pattern a i (fun j => (r j).sample) *
              Matrix.vecMulVec w (star w) *
              Cv des P.pattern a i (fun j => (r j).sample)) *
            envPairState P i (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i)).trace =
          ((Cv des P.pattern a i (fun j => (r j).sample) *
              Matrix.vecMulVec w (star w) *
              Cv des P.pattern a i (fun j => (r j).sample)) *
            QIT.partialTraceA (envPairState P i (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i))).trace
          from htrA]
      congr 2
      rw [Matrix.mul_assoc (Cv des P.pattern a i (fun j => (r j).sample)),
        Matrix.mul_assoc (Cv des P.pattern a i (fun j => (r j).sample)),
        Matrix.trace_mul_comm (Cv des P.pattern a i (fun j => (r j).sample)),
        Matrix.mul_assoc (Matrix.vecMulVec w (star w)),
        Matrix.mul_assoc (Matrix.vecMulVec w (star w))]
    rw [hnum]
    change (8⁻¹ * _) / Q.prefixMass i r = 4⁻¹ * ((2 * Q.prefixMass i r)⁻¹ * _)
    simp only [effWeight, effTest, hpi, Bool.false_eq_true, if_false]
    have h8 : (8⁻¹ : ℝ) * (Q.prefixMass i r)⁻¹ = 4⁻¹ * (2 * Q.prefixMass i r)⁻¹ := by
      rw [mul_inv]; ring
    rw [div_eq_mul_inv, mul_right_comm 8⁻¹ _ _, h8, mul_assoc]; rfl
  · rw [if_neg hm]
    have h0 : ∀ bf : Fin 2 × Fin 2,
        Q.prefixMass ((i : ℕ) + 1) (Function.update r i (.survHit bf.1 bf.2)) = 0 := fun bf => by
      rw [devLaw_prefixMass_succ P dev VA VB hA hB ψ hψ i r (.survHit bf.1 bf.2)]
      simp [dev, signedLDirDevice, signedLDirKraus, signedLKraus, signedLStepKraus,
        SignedLDirRec.toSignedL, hm]
    simp [h0]

/-- **Unsigned count tail for `signedLDirDevice`** (from `LAppCountsDirA.count_tail_of_le` at
`u' = 612 * u`): `P(Good 40 ∧ (1/λ + 306) u T₀ < K_+ + K_-) ≤ 3 exp(-6 u n)`. -/
theorem signedLDir_count_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin P.L → Bool) (hmask : ∀ s, mask s = true → P.pattern s = false)
    {w : TC.Dat k → ℂ} (hw : star w ⬝ᵥ w = 1) {u : ℝ} (hu : 1 ≤ u) :
    let ha : 0 ≤ HP.a := HP.a_pos.le
    let hlam0 : 0 ≤ cs.lam := cs.lam_pos.le
    let hlam8 : cs.lam ≤ 1 / 8 := by linarith
    let hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
      have h1 : (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
      have h2 := mul_le_mul_of_nonneg_left h1 ha
      have h3 : HP.a * (2 * (HP.m : ℝ)) = 2 * cs.lam * (2 : ℝ) ^ k := by
        rw [TC.HighParams.a, TC.HighParams.T₀, HP.hm]
        have hb : HP.b ≠ 0 := (lt_of_lt_of_le (by positivity) HP.n_le_b).ne'
        have h2p : (2 : ℝ) ^ k ≠ 0 := by positivity
        have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
        rw [h4]; field_simp [hb, h2p]
      linarith
    let dev := signedLDirDevice des P.pattern HP.a ha hlam0 hlam8 hbd hM hM_norm mask hw
    let Q := devLaw P dev VA VB hA hB ψ hψ
    Q.law.toOuterMeasure
        {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40 ∧
          (1 / cs.lam + 306) * u * HP.T₀ < (signedLHitPos rd + signedLHitNeg rd : ℝ)} ≤
      ENNReal.ofReal (3 * Real.exp (-(6 * u * (2 : ℝ) ^ k))) := by
  intro ha hlam0 hlam8 hbd dev Q
  have href := signedLDirDevice_refinesSample des P.pattern HP.a ha hlam0 hlam8 hbd hM hM_norm mask hw
  have hmar := hasSampleMarginal_of_refinesSample P des dev (fun _ x => x.sample)
    VA VB hA hB ψ hψ href .v
  have hcard : (Finset.univ.filter fun j : Fin P.L => inList P.pattern .v j = true).card ≤ 2 * HP.m :=
    (Finset.card_filter_le _ _).trans (by simpa using hL)
  have hZ : (Matrix.vecMulVec w (star w)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star w
  have hZtr : (Matrix.vecMulVec w (star w)).trace.re ≤ 1 := by
    rw [Matrix.trace_vecMulVec, dotProduct_comm, hw, Complex.one_re]
  let X (i : Fin P.L) (rd : Fin P.L → SignedLDirRec des) : ℝ :=
    ({r' | ∃ b f : Fin 2, r' i = .survHit b f}).indicator (fun _ => (1 : ℝ)) rd
  have hX_le : ∀ i rd, Q.condExp i (X i) rd ≤
      4⁻¹ * Q.condExp i (fun r' =>
        weightedTraceEst des P.pattern HP.a .v (Matrix.vecMulVec w (star w)) i
          (fun j => (r' j).sample)) rd := fun i rd => by
    change Q.condProb i {r' | ∃ b f : Fin 2, r' i = .survHit b f} rd ≤ _
    rw [signedLDir_hit_prob_eq_quarter_condExp P des VA VB hA hB ψ hψ HP.a ha hlam0 hlam8 hbd
      hM hM_norm mask hmask hw i rd]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by norm_num)
        (condExp_weightedTraceEst_nonneg des Q (fun _ x => x.sample) P.pattern HP.a .v hmar hZ i rd)
  have htail := count_tail_of_le des Q (fun _ x => x.sample) P.pattern .v hmar HP hcard hZ hZtr
    (K := 40) (u := 612 * u) (by linarith) (by linarith) (by linarith)
    (fun i r₁ r₂ h => by simp [X, Set.indicator, h i le_rfl])
    (fun i rd => Set.indicator_nonneg (fun _ _ => zero_le_one) rd)
    (fun i rd => by
      by_cases h : rd ∈ {r' : Fin P.L → SignedLDirRec des | ∃ b f : Fin 2, r' i = .survHit b f}
      · change _ ≤ 1; rw [Set.indicator_of_mem h]
      · change _ ≤ 1; rw [Set.indicator_of_notMem h]; exact zero_le_one)
    hX_le
  refine (MeasureTheory.measure_mono ?_).trans (htail.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro rd ⟨hgood, hlt⟩
    refine ⟨hgood, ?_⟩
    have hsum : ∑ i : Fin P.L, X i rd = (signedLHitPos rd + signedLHitNeg rd : ℝ) := by
      unfold signedLHitPos signedLHitNeg
      have hdisj : Disjoint
          (Finset.univ.filter fun s : Fin P.L => ∃ b f : Fin 2, rd s = .survHit b f ∧ b + f = 0)
          (Finset.univ.filter fun s : Fin P.L => ∃ b f : Fin 2, rd s = .survHit b f ∧ b + f = 1) := by
        rw [Finset.disjoint_left]; intro s h1 h2
        obtain ⟨b₁, f₁, hr₁, hs₁⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨b₂, f₂, hr₂, hs₂⟩ := (Finset.mem_filter.mp h2).2
        rw [hr₁] at hr₂; cases hr₂; rw [hs₁] at hs₂; exact absurd hs₂ (by decide)
      have hun : (Finset.univ.filter fun s : Fin P.L => ∃ b f : Fin 2, rd s = .survHit b f) =
          (Finset.univ.filter fun s : Fin P.L => ∃ b f : Fin 2, rd s = .survHit b f ∧ b + f = 0) ∪
          (Finset.univ.filter fun s : Fin P.L => ∃ b f : Fin 2, rd s = .survHit b f ∧ b + f = 1) := by
        ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨b, f, h⟩; fin_cases b <;> fin_cases f
          · exact Or.inl ⟨0, 0, h, by decide⟩
          · exact Or.inr ⟨0, 1, h, by decide⟩
          · exact Or.inr ⟨1, 0, h, by decide⟩
          · exact Or.inl ⟨1, 1, h, by decide⟩
        · rintro (⟨b, f, h, _⟩ | ⟨b, f, h, _⟩) <;> exact ⟨b, f, h⟩
      have hcard_eq : ∑ i : Fin P.L, X i rd =
          ((Finset.univ.filter fun s : Fin P.L => ∃ b f : Fin 2, rd s = .survHit b f).card : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : ∃ b f, rd i = .survHit b f <;> simp [X, Set.indicator, h]
      rw [hcard_eq, hun, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    rw [hsum]
    have hlam_pos := cs.lam_pos
    have hT_pos := HP.T₀_pos
    have hle : (1 / 2 : ℝ) * (2 / cs.lam + 612 * u) ≤ (1 / cs.lam + 306) * u := by
      have h1 : 1 / cs.lam ≤ 1 / cs.lam * u := le_mul_of_one_le_right (by positivity) hu
      have heq : (1 / 2 : ℝ) * (2 / cs.lam + 612 * u) = 1 / cs.lam + 306 * u := by ring
      rw [heq]; linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle hT_pos.le) hlt
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have := HP.n_le_b; nlinarith

/-- **Signed-difference tail for `signedLDirDevice`** (`[H21]` (2)–(3), `[H22]` (2)): combining
`pred_budget_tail_of_le` (`u' = 612 u`) and `LAppFreedman.freedman_final_of_le`,
`P(Good 40 ∧ δ < |K_+ - K_-|) ≤ 4 exp(-6 u n)` with `c₁ = 1 / λ + 306`. -/
theorem signedLDir_diff_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin P.L → Bool) (hmask : ∀ s, mask s = true → P.pattern s = false)
    {w : TC.Dat k → ℂ} (hw : star w ⬝ᵥ w = 1) {u : ℝ} (hu : 1 ≤ u) :
    let ha : 0 ≤ HP.a := HP.a_pos.le
    let hlam0 : 0 ≤ cs.lam := cs.lam_pos.le
    let hlam8 : cs.lam ≤ 1 / 8 := by linarith
    let hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
      have h1 : (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
      have h2 := mul_le_mul_of_nonneg_left h1 ha
      have h3 : HP.a * (2 * (HP.m : ℝ)) = 2 * cs.lam * (2 : ℝ) ^ k := by
        rw [TC.HighParams.a, TC.HighParams.T₀, HP.hm]
        have hb : HP.b ≠ 0 := (lt_of_lt_of_le (by positivity) HP.n_le_b).ne'
        have h2p : (2 : ℝ) ^ k ≠ 0 := by positivity
        have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
        rw [h4]; field_simp [hb, h2p]
      linarith
    let hA := LC.boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) H Y θ
    let dev := signedLDirDevice des P.pattern HP.a ha hlam0 hlam8 hbd hM hM_norm mask hw
    let Q := devLaw P dev (LC.boxA2 S p 0 H Y θ) VB hA hB ψ hψ
    let c₁ : ℝ := 1 / cs.lam + 306
    let δ : ℝ := 24 * Real.sqrt (1 + c₁) * u * Real.sqrt ((2 : ℝ) ^ k * HP.T₀)
    Q.law.toOuterMeasure
        {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40 ∧
          δ < |(signedLHitPos rd : ℝ) - (signedLHitNeg rd : ℝ)|} ≤
      ENNReal.ofReal (4 * Real.exp (-(6 * u * (2 : ℝ) ^ k))) := by
  intro ha hlam0 hlam8 hbd hA dev Q c₁ δ
  let X (i : Fin P.L) (rd : Fin P.L → SignedLDirRec des) : ℝ :=
    ({r' | ∃ b f : Fin 2, r' i = .survHit b f}).indicator (fun _ => (1 : ℝ)) rd
  let V (i : Fin P.L) (rd : Fin P.L → SignedLDirRec des) : ℝ := Q.condExp i (X i) rd
  have href := signedLDirDevice_refinesSample des P.pattern HP.a ha hlam0 hlam8 hbd hM hM_norm mask hw
  have hmar := hasSampleMarginal_of_refinesSample P des dev (fun _ x => x.sample)
    (LC.boxA2 S p 0 H Y θ) VB hA hB ψ hψ href .v
  have hcard : (Finset.univ.filter fun j : Fin P.L => inList P.pattern .v j = true).card ≤ 2 * HP.m :=
    (Finset.card_filter_le _ _).trans (by simpa using hL)
  have hZ : (Matrix.vecMulVec w (star w)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star w
  have hZtr : (Matrix.vecMulVec w (star w)).trace.re ≤ 1 := by
    rw [Matrix.trace_vecMulVec, dotProduct_comm, hw, Complex.one_re]
  have hX_le : ∀ i rd, Q.condExp i (X i) rd ≤
      4⁻¹ * Q.condExp i (fun r' =>
        weightedTraceEst des P.pattern HP.a .v (Matrix.vecMulVec w (star w)) i
          (fun j => (r' j).sample)) rd := fun i rd => by
    change Q.condProb i {r' | ∃ b f : Fin 2, r' i = .survHit b f} rd ≤ _
    rw [signedLDir_hit_prob_eq_quarter_condExp P des (LC.boxA2 S p 0 H Y θ) VB hA hB ψ hψ
      HP.a ha hlam0 hlam8 hbd hM hM_norm mask hmask hw i rd]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by norm_num)
        (condExp_weightedTraceEst_nonneg des Q (fun _ x => x.sample) P.pattern HP.a .v hmar hZ i rd)
  have hbud := pred_budget_tail_of_le des Q (fun _ x => x.sample) P.pattern .v hmar HP hcard hZ hZtr
    (K := 40) (u := 612 * u) (by linarith) (by linarith) (by linarith) hX_le
  have hbud' : Q.law.toOuterMeasure
      {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40 ∧
        c₁ * u * HP.T₀ < ∑ i, V i rd} ≤
      ENNReal.ofReal (2 * Real.exp (-(6 * u * (2 : ℝ) ^ k))) := by
    refine (MeasureTheory.measure_mono ?_).trans (hbud.trans (ENNReal.ofReal_le_ofReal ?_))
    · rintro rd ⟨hg, hlt⟩
      refine ⟨hg, lt_of_le_of_lt ?_ hlt⟩
      have hlam_pos := cs.lam_pos; have hT_pos := HP.T₀_pos
      have : (1 / 4 : ℝ) * (2 / cs.lam + 612 * u) ≤ c₁ * u := by
        dsimp only [c₁]
        have h1 : 1 / cs.lam ≤ 1 / cs.lam * u := le_mul_of_one_le_right (by positivity) hu
        have h2 : 0 ≤ 1 / cs.lam := by positivity
        have heq : (1 / 4 : ℝ) * (2 / cs.lam + 612 * u) = (1 / 2) * (1 / cs.lam) + 153 * u := by ring
        rw [heq]; linarith
      exact mul_le_mul_of_nonneg_right this hT_pos.le
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have := HP.n_le_b; nlinarith
  have hsum_diff : ∀ rd : Fin P.L → SignedLDirRec des,
      ∑ i : Fin P.L, signedLHitDiff i rd = (signedLHitPos rd : ℝ) - (signedLHitNeg rd : ℝ) := by
    intro rd
    unfold signedLHitPos signedLHitNeg
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_sum,
      Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : rd i with
    | sampled _ _ => simp [signedLHitDiff, h]
    | discard => simp [signedLHitDiff, h]
    | survMiss _ _ => simp [signedLHitDiff, h]
    | survHit b f =>
      fin_cases b <;> fin_cases f <;> simp [signedLHitDiff, h, LC.flowSign_zero, LC.flowSign_one]
  have hΔ_sq : ∀ i rd, signedLHitDiff i rd ^ 2 = X i rd := fun i rd => by
    cases h : rd i with
    | sampled _ _ => simp [signedLHitDiff, X, Set.indicator, h]
    | discard => simp [signedLHitDiff, X, Set.indicator, h]
    | survMiss _ _ => simp [signedLHitDiff, X, Set.indicator, h]
    | survHit b f =>
      fin_cases b <;> fin_cases f <;>
        simp [signedLHitDiff, X, Set.indicator, h, LC.flowSign_zero, LC.flowSign_one]
  have hfreed := Q.freedman_final_of_le (Δ := signedLHitDiff) (V := V) (R := 1) δ (c₁ * u * HP.T₀)
    (fun i r₁ r₂ h => by simp [signedLHitDiff, h i le_rfl])
    (signedLDir_diff_condExp_zero P des S hp H Y θ VB hB ψ hψ HP.a ha hlam0 hlam8 hbd
      hM hM_norm mask hmask hw)
    (fun i rd => by
      cases h : rd i with
      | sampled _ _ => simp [signedLHitDiff, h]
      | discard => simp [signedLHitDiff, h]
      | survMiss _ _ => simp [signedLHitDiff, h]
      | survHit b f =>
        fin_cases b <;> fin_cases f <;> simp [signedLHitDiff, h, LC.flowSign_zero, LC.flowSign_one])
    (fun i rd => by simp_rw [hΔ_sq]; exact le_rfl)
    (by positivity)
  have hfreed' : Q.law.toOuterMeasure
      {rd | δ ≤ |∑ i, signedLHitDiff i rd| ∧ ∑ i, V i rd ≤ c₁ * u * HP.T₀} ≤
      ENNReal.ofReal (2 * Real.exp (-(6 * u * (2 : ℝ) ^ k))) := by
    refine hfreed.trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hlam_pos := cs.lam_pos
    have hc₁_nn : 0 ≤ c₁ := by dsimp [c₁]; positivity
    have hn_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hT_pos : 0 < HP.T₀ := HP.T₀_pos
    have hden_pos : 0 < 2 * (c₁ * u * HP.T₀ + 1 * δ / 3) := by positivity
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos]
    have hδ_sq : δ ^ 2 = 576 * (1 + c₁) * u ^ 2 * ((2 : ℝ) ^ k * HP.T₀) := by
      dsimp only [δ]
      calc (24 * Real.sqrt (1 + c₁) * u * Real.sqrt ((2 : ℝ) ^ k * HP.T₀)) ^ 2
          = 576 * Real.sqrt (1 + c₁) ^ 2 * u ^ 2 * Real.sqrt ((2 : ℝ) ^ k * HP.T₀) ^ 2 := by ring
        _ = 576 * (1 + c₁) * u ^ 2 * ((2 : ℝ) ^ k * HP.T₀) := by
            rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]
    have hsq_le : Real.sqrt ((2 : ℝ) ^ k * HP.T₀) ≤ HP.T₀ := by
      have hnb : (2 : ℝ) ^ k ≤ HP.T₀ := by
        dsimp only [TC.HighParams.T₀]
        exact le_mul_of_one_le_left hn_pos.le (by linarith [HP.one_le_b])
      calc Real.sqrt ((2 : ℝ) ^ k * HP.T₀) ≤ Real.sqrt (HP.T₀ * HP.T₀) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hnb hT_pos.le)
        _ = HP.T₀ := by rw [← sq, Real.sqrt_sq hT_pos.le]
    have hsc_le : Real.sqrt (1 + c₁) ≤ 1 + c₁ := by
      nlinarith [Real.sq_sqrt (show 0 ≤ 1 + c₁ by linarith), Real.sqrt_nonneg (1 + c₁)]
    have hδ_le : δ ≤ 24 * (1 + c₁) * u * HP.T₀ := by
      dsimp only [δ]
      have h1 := mul_le_mul hsc_le hsq_le (Real.sqrt_nonneg _) (by linarith)
      nlinarith
    rw [hδ_sq]
    nlinarith [mul_le_mul_of_nonneg_left hδ_le (show 0 ≤ 4 * u * (2 : ℝ) ^ k by positivity)]
  have hsub : {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40 ∧
        δ < |(signedLHitPos rd : ℝ) - (signedLHitNeg rd : ℝ)|} ⊆
      {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40 ∧
        c₁ * u * HP.T₀ < ∑ i, V i rd} ∪
      {rd | δ ≤ |∑ i, signedLHitDiff i rd| ∧ ∑ i, V i rd ≤ c₁ * u * HP.T₀} := by
    rintro rd ⟨hg, hlt⟩
    by_cases hV : ∑ i, V i rd ≤ c₁ * u * HP.T₀
    · exact Or.inr ⟨by rw [hsum_diff]; exact hlt.le, hV⟩
    · exact Or.inl ⟨hg, not_le.mp hV⟩
  calc Q.law.toOuterMeasure _
      ≤ Q.law.toOuterMeasure _ + Q.law.toOuterMeasure _ :=
        (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(6 * u * (2 : ℝ) ^ k))) +
        ENNReal.ofReal (2 * Real.exp (-(6 * u * (2 : ℝ) ^ k))) := add_le_add hbud' hfreed'
    _ = ENNReal.ofReal (4 * Real.exp (-(6 * u * (2 : ℝ) ^ k))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end DirBounds

end SignedLDevice

/-! ### `costtwo_L`: the `L_t(M)` half of `eq:costtwo` (`[H21]` (1)–(5)) -/

section CostTwoL

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
  (hoL : oL.Lawful) (hrL : rL.Lawful)
  (des : Design (TC.Dat k))

set_option maxHeartbeats 800000 in
/-- **Generic `costtwo_L` for any commuting bounded operators `J_op t r`** (`[H21]` (1)–(5),
`unequal.tex` line 132): applies to both `J_t(R) = Ji ℛ des P.pattern HP.a t r .ref` and
regime-2 transferred tests `transJ` (which touch only `.ref`, `.slotIn t`, and earlier `B` slots). -/
theorem costtwo_L_gen {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (J_op : Fin P.L → SampleSeq P.L des → CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)))
    {C_J u₀ : ℝ} (hCJ : 0 ≤ C_J) (hu₀ : 1 ≤ u₀)
    (hJ_norm : ∀ t r, P.pattern t = true → ‖J_op t r‖ ≤ C_J)
    (hJ_comm_A : ∀ t r s, P.pattern t = true → P.pattern s = false → s < t →
      ∀ A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
        Commute (J_op t r) (envRegOp (X := Out × P.Junk) (R := R) s A))
    (hJ_comm_vt : ∀ t r, P.pattern t = true → ∀ A : CMatrix (TC.Dat k),
      Commute (J_op t r)
        ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 (.slotOut t) A)) :
    let hA := LC.boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) H Y θ
    let c₁ : ℝ := 1 / cs.lam + 306
    let aSq : ℝ := 20736 * (1 + c₁) * HP.b
    let rf (r : SampleSeq P.L des) := recFinal P des (LC.boxA2 S p 0 H Y θ) VB ψ r
    ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ ω, ‖(J_op t r *ᵥ (LtSample P R oL rL hoL hrL des HP.a M t r *ᵥ
          (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2 ≤
      150 ^ 2 * (aSq * u₀ ^ 2) *
          (∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ ω, ‖(J_op t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2) +
        150 ^ 2 * 96 * 11 * C_J ^ 2 * (2 * (HP.m : ℝ)) * aSq *
          Real.exp (-(u₀ * (2 : ℝ) ^ k / 2)) +
        10 * C_J ^ 2 * (2 * (HP.m : ℝ)) * (300 * (HP.m : ℝ)) ^ 2 *
          Real.exp (-(5 / 2 : ℝ) * HP.b) := by
  classical
  intro hA c₁ aSq rf
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  have ha : 0 ≤ HP.a := HP.a_pos.le
  have hlam0 : 0 ≤ cs.lam := cs.lam_pos.le
  have hlam8 : cs.lam ≤ 1 / 8 := by linarith
  have hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
    have h1 : (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
    have h2 := mul_le_mul_of_nonneg_left h1 ha
    have h3 : HP.a * (2 * (HP.m : ℝ)) = 2 * cs.lam * (2 : ℝ) ^ k := by
      rw [TC.HighParams.a, TC.HighParams.T₀, HP.hm]
      have hb : HP.b ≠ 0 := (lt_of_lt_of_le (by positivity) HP.n_le_b).ne'
      have h2p : (2 : ℝ) ^ k ≠ 0 := by positivity
      have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      rw [h4]; field_simp [hb, h2p]
    linarith
  have hc₁_nn : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have haSq_eq : (144 * Real.sqrt (1 + c₁) * Real.sqrt (HP.T₀ / (2 : ℝ) ^ k)) ^ 2 = aSq := by
    have hratio : HP.T₀ / (2 : ℝ) ^ k = HP.b := by
      rw [TC.HighParams.T₀]; field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
    rw [hratio]
    dsimp only [aSq]
    calc (144 * Real.sqrt (1 + c₁) * Real.sqrt HP.b) ^ 2
        = 20736 * Real.sqrt (1 + c₁) ^ 2 * Real.sqrt HP.b ^ 2 := by ring
      _ = 20736 * (1 + c₁) * HP.b := by
          rw [Real.sq_sqrt (by linarith), Real.sq_sqrt HP.b_pos.le]
  let G_r := Finset.univ.filter fun r : SampleSeq P.L des => r ∈ Good des P.pattern HP.T₀ 40
  -- Split the sum over `r` into `Good 40` and `(Good 40)ᶜ`.
  have hsplit_r :
      ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(J_op t r *ᵥ (LtSample P R oL rL hoL hrL des HP.a M t r *ᵥ
            (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2 =
        (∑ r ∈ G_r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ ω, ‖(J_op t r *ᵥ (LtSample P R oL rL hoL hrL des HP.a M t r *ᵥ
              (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2) +
        (∑ r ∈ G_rᶜ, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ ω, ‖(J_op t r *ᵥ (LtSample P R oL rL hoL hrL des HP.a M t r *ᵥ
              (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2) := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit_r]
  -- Bad part: bound `‖J_op t r * LtSample‖ ≤ C_J * (150 * L) ≤ C_J * (300 * m)` and use `bad_mass_le_exp`.
  have hbad :
      ∑ r ∈ G_rᶜ, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(J_op t r *ᵥ (LtSample P R oL rL hoL hrL des HP.a M t r *ᵥ
            (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2 ≤
        10 * C_J ^ 2 * (2 * (HP.m : ℝ)) * (300 * (HP.m : ℝ)) ^ 2 *
          Real.exp (-(5 / 2 : ℝ) * HP.b) := by
    have hpt_bad : ∀ r t, P.pattern t = true →
        ∑ ω, ‖(J_op t r *ᵥ (LtSample P R oL rL hoL hrL des HP.a M t r *ᵥ
          (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2 ≤
        C_J ^ 2 * (300 * (HP.m : ℝ)) ^ 2 * ∑ ω, ‖rf r ω‖ ^ 2 := by
      intro r t hpt
      have hJ := hJ_norm t r hpt
      have hLt : ‖LtSample P R oL rL hoL hrL des HP.a M t r‖ ≤ 300 * (HP.m : ℝ) := by
        refine (norm_LtCfg_le oL rL hoL hrL des P.pattern HP.a ha hlam0 hlam8 hbd hM_norm t r).trans ?_
        have hLm : (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
        linarith
      have hO : ‖ordSideOp P R k t‖ ≤ 1 := by
        unfold ordSideOp; exact LAppSignedLAux.norm_envRegOp_ordPairOp_one_le t (P.pattern t)
      calc ∑ ω, ‖(J_op t r *ᵥ (LtSample P R oL rL hoL hrL des HP.a M t r *ᵥ
              (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2
          ≤ C_J ^ 2 * ∑ ω, ‖(LtSample P R oL rL hoL hrL des HP.a M t r *ᵥ
              (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 := by
            have := TC.sum_norm_sq_mulVec_le (J_op t r)
              (LtSample P R oL rL hoL hrL des HP.a M t r *ᵥ (ordSideOp P R k t *ᵥ rf r))
            exact this.trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) hJ 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        _ ≤ C_J ^ 2 * ((300 * (HP.m : ℝ)) ^ 2 * ∑ ω, ‖(ordSideOp P R k t *ᵥ rf r) ω‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have := TC.sum_norm_sq_mulVec_le
              (LtSample P R oL rL hoL hrL des HP.a M t r) (ordSideOp P R k t *ᵥ rf r)
            exact this.trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) hLt 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        _ ≤ C_J ^ 2 * ((300 * (HP.m : ℝ)) ^ 2 * ∑ ω, ‖rf r ω‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (sq_nonneg _)
            have := TC.sum_norm_sq_mulVec_le (ordSideOp P R k t) (rf r)
            exact this.trans (by
              have h1 : ‖ordSideOp P R k t‖ ^ 2 ≤ 1 := by nlinarith [hO, norm_nonneg (ordSideOp P R k t)]
              exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) h1)
        _ = C_J ^ 2 * (300 * (HP.m : ℝ)) ^ 2 * ∑ ω, ‖rf r ω‖ ^ 2 := by ring
    have hmass_bad : ∑ r ∈ G_rᶜ, ∑ ω, ‖rf r ω‖ ^ 2 ≤ 10 * Real.exp (-(5 / 2 : ℝ) * HP.b) := by
      let Q := recordLaw P des (LC.boxA2 S p 0 H Y θ) VB hA hB ψ hψ
      have hb := bad_mass_le_exp P des (LC.boxA2 S p 0 H Y θ) VB hA hB ψ hψ HP hL
        (K := 40) (by norm_num)
      have hmeas : Q.law.toOuterMeasure (Good des P.pattern HP.T₀ 40)ᶜ =
          ENNReal.ofReal (∑ r ∈ G_rᶜ, ∑ ω, ‖rf r ω‖ ^ 2) := by
        have hset : (G_rᶜ : Set (SampleSeq P.L des)) = (Good des P.pattern HP.T₀ 40)ᶜ := by
          ext r; simp [G_r]
        rw [← hset, ← Finset.coe_compl, Q.law.toOuterMeasure_apply_finset G_rᶜ,
          ENNReal.ofReal_sum_of_nonneg fun r _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Records.ofReal_mass Q r]
        congr 1
        dsimp only [Q, recordLaw, rf, recFinal]
        rw [devLaw_mass P (sampleDevice P.L des) (LC.boxA2 S p 0 H Y θ) VB hA hB ψ hψ r, devMass]
      rw [hmeas] at hb
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
      simpa only [show -(1 / 16 : ℝ) * 40 * HP.b = -(5 / 2 : ℝ) * HP.b by ring] using hreal
    calc ∑ r ∈ G_rᶜ, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ ω, ‖(J_op t r *ᵥ (LtSample P R oL rL hoL hrL des HP.a M t r *ᵥ
              (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2
        ≤ ∑ r ∈ G_rᶜ, (2 * (HP.m : ℝ)) * (C_J ^ 2 * (300 * (HP.m : ℝ)) ^ 2 * ∑ ω, ‖rf r ω‖ ^ 2) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hcard : ((Finset.univ.filter fun t : Fin P.L =>
              P.pattern t = true ∧ r t = none).card : ℝ) ≤ 2 * (HP.m : ℝ) := by
            exact_mod_cast ((Finset.card_filter_le _ _).trans (by simpa using hL))
          calc _ ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
                  C_J ^ 2 * (300 * (HP.m : ℝ)) ^ 2 * ∑ ω, ‖rf r ω‖ ^ 2 :=
                Finset.sum_le_sum fun t ht => hpt_bad r t (Finset.mem_filter.mp ht).2.1
            _ = _ * _ := by simp
            _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C_J ^ 2 * (2 * (HP.m : ℝ)) * (300 * (HP.m : ℝ)) ^ 2 *
            ∑ r ∈ G_rᶜ, ∑ ω, ‖rf r ω‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
      _ ≤ C_J ^ 2 * (2 * (HP.m : ℝ)) * (300 * (HP.m : ℝ)) ^ 2 *
            (10 * Real.exp (-(5 / 2 : ℝ) * HP.b)) :=
          mul_le_mul_of_nonneg_left hmass_bad (by positivity)
      _ = _ := by ring
  -- Good part: swap `r` and `t`, apply `normSq_LtSample_mulVec_le_signedL` + `regSignedBellSum_sq_le_of_count_and_diff`.
  have hgood_t : ∀ t : Fin P.L, P.pattern t = true →
      ∑ r ∈ G_r.filter (fun r => r t = none),
          ∑ ω, ‖(J_op t r *ᵥ (LtSample P R oL rL hoL hrL des HP.a M t r *ᵥ
            (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2 ≤
        150 ^ 2 * (aSq * u₀ ^ 2) *
            (∑ r ∈ G_r.filter (fun r => r t = none),
              ∑ ω, ‖(J_op t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2) +
          150 ^ 2 * 96 * 11 * C_J ^ 2 * aSq * Real.exp (-(u₀ * (2 : ℝ) ^ k / 2)) := by
    intro t hpt
    let mask : Fin P.L → Bool := fun s => !P.pattern s && decide (s < t)
    have hmask : ∀ s, mask s = true → P.pattern s = false := fun s hs => by
      simp only [mask, Bool.and_eq_true, Bool.not_eq_true'] at hs; exact hs.1
    let F_rs (r : SampleSeq P.L des) := Finset.univ.filter
      (fun rs : Fin P.L → SignedLRec des => (fun j => (rs j).sample) = r)
    let G_rs := (G_r.filter (fun r => r t = none)).biUnion F_rs
    have hdisj_bi : Set.PairwiseDisjoint (G_r.filter (fun r => r t = none) : Set (SampleSeq P.L des)) F_rs := by
      intro r₁ _ r₂ _ hne
      change Disjoint (F_rs r₁) (F_rs r₂)
      rw [Finset.disjoint_left]; intro rs h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hJ_comm_K : ∀ r rs, Commute (J_op t r) (signedLOut P R des HP.a M mask rs) := fun r rs => by
      unfold signedLOut
      rw [← LAppSignedLAux.envTensorOn'_univ]
      refine LAppSignedLAux.commute_envTensorOn' P R Finset.univ _ fun s _ => ?_
      cases hm : mask s
      · cases hrs : rs s with
        | sampled _ _ => simp [signedLStepKraus, hm, envRegOp_one, Commute.one_right]
        | discard => simp [signedLStepKraus, hm, envRegOp_one, Commute.one_right]
        | survive _ _ =>
          simp only [signedLStepKraus, hm, Bool.false_eq_true, ↓reduceIte]
          have : envRegOp (X := Out × P.Junk) (R := R) s
              (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 := by
            ext ω' ω; simp [envRegOp_apply]
          rw [this]; exact Commute.zero_right _
      · simp only [mask, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hm
        exact hJ_comm_A t r s hpt hm.1 hm.2 _
    -- Step 1: reduce LHS to `150² * ∑_{rs ∈ G_rs} ‖(S_+ - S_-) (J_op * ξ rs)‖²`.
    let ξ (rs : Fin P.L → SignedLRec des) :=
      signedLOut P R des HP.a M mask rs *ᵥ (ordSideOp P R k t *ᵥ rf (fun j => (rs j).sample))
    let B (rs : Fin P.L → SignedLRec des) := J_op t (fun j => (rs j).sample)
    have hstep1 :
        ∑ r ∈ G_r.filter (fun r => r t = none),
            ∑ ω, ‖(J_op t r *ᵥ (LtSample P R oL rL hoL hrL des HP.a M t r *ᵥ
              (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2 ≤
          150 ^ 2 * ∑ rs ∈ G_rs,
            ∑ ω, ‖((Ssum ℛ (.slotOut t) (signedLPosAddrs rs) -
                Ssum ℛ (.slotOut t) (signedLNegAddrs rs)) *ᵥ (B rs *ᵥ ξ rs)) ω‖ ^ 2 := by
      rw [Finset.sum_biUnion hdisj_bi, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      have hcomm_L : Commute (J_op t r) (LtSample P R oL rL hoL hrL des HP.a M t r) := by
        -- `J_op t r` commutes with `LtSample` term-by-term!
        unfold LtSample LtCfg
        refine Commute.sum_right _ _ _ fun s hs => ?_
        have ⟨hps, hst, _⟩ := (Finset.mem_filter.mp hs).2
        refine Commute.smul_right ?_ _
        have hc1 := hJ_comm_A t r s hpt hps hst (ordSignOp k)
        have hc2 := hJ_comm_A t r s hpt hps hst (ordPairOp (P.pattern s) 1)
        have hc3 : Commute (J_op t r) (ℛ.op1 (.slotIn s) (Ui des P.pattern HP.a s r M)) := by
          rw [LAppSignedLAux.op1_slotIn_eq_envRegOp']; exact hJ_comm_A t r s hpt hps hst _
        have hc4 : Commute (J_op t r) (EstSample ℛ des P.pattern HP.a s t r) := by
          rw [EstSample_eq_pauli_sum ℛ des P.pattern HP.a (ne_of_lt hst) r]
          refine Commute.smul_right (Commute.sum_right _ _ _ fun N _ => ?_) _
          have hc4a : Commute (J_op t r)
              (ℛ.op1 (.slotOut s) (Ds des P.pattern HP.a s r (LC.pauli N))) := by
            rw [LAppSignedLAux.op1_slotOut_eq_envRegOp']; exact hJ_comm_A t r s hpt hps hst _
          exact hc4a.mul_right (hJ_comm_vt t r hpt _)
        exact ((hc1.mul_right hc2).mul_right hc3).mul_right hc4
      rw [show J_op t r *ᵥ (LtSample P R oL rL hoL hrL des HP.a M t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) =
          LtSample P R oL rL hoL hrL des HP.a M t r *ᵥ (J_op t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) by
        rw [Matrix.mulVec_mulVec, hcomm_L.eq, ← Matrix.mulVec_mulVec]]
      refine (normSq_LtSample_mulVec_le_signedL P R oL rL hoL hrL des HP.a ha hlam0 hlam8 hbd
        hM hM_norm t r (J_op t r *ᵥ (ordSideOp P R k t *ᵥ rf r))).trans ?_
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun rs hrs => le_of_eq ?_) (by norm_num)
      have hsr := (Finset.mem_filter.mp hrs).2
      dsimp only [B, ξ]
      rw [hsr]
      refine Finset.sum_congr rfl fun ω _ => ?_
      congr 2
      refine congrFun ?_ ω
      change (Ssum ℛ (.slotOut t) (signedLPosAddrs rs) - Ssum ℛ (.slotOut t) (signedLNegAddrs rs)) *ᵥ
          (signedLOut P R des HP.a M mask rs *ᵥ (J_op t r *ᵥ (ordSideOp P R k t *ᵥ rf r))) =
        (Ssum ℛ (.slotOut t) (signedLPosAddrs rs) - Ssum ℛ (.slotOut t) (signedLNegAddrs rs)) *ᵥ
          (J_op t r *ᵥ (signedLOut P R des HP.a M mask rs *ᵥ (ordSideOp P R k t *ᵥ rf r)))
      congr 1
      rw [Matrix.mulVec_mulVec,
        ← (show J_op t r * signedLOut P R des HP.a M mask rs =
            signedLOut P R des HP.a M mask rs * J_op t r from (hJ_comm_K r rs).eq),
        ← Matrix.mulVec_mulVec]
    -- Step 2: apply `regSignedBellSum_sq_le_of_count_and_diff` on `G_rs`!
    -- First handle dead `rs` (where `signedLOut rs = 0`) by filtering to live `G_live`.
    let G_live := G_rs.filter fun rs => ∀ j, mask j = false → ∀ b f, rs j ≠ .survive b f
    have hlive_eq : ∑ rs ∈ G_rs,
          ∑ ω, ‖((Ssum ℛ (.slotOut t) (signedLPosAddrs rs) -
              Ssum ℛ (.slotOut t) (signedLNegAddrs rs)) *ᵥ (B rs *ᵥ ξ rs)) ω‖ ^ 2 =
        ∑ rs ∈ G_live,
          ∑ ω, ‖((Ssum ℛ (.slotOut t) (signedLPosAddrs rs) -
              Ssum ℛ (.slotOut t) (signedLNegAddrs rs)) *ᵥ (B rs *ᵥ ξ rs)) ω‖ ^ 2 := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun rs hrs hnot => ?_
      have hkill : ∃ j, mask j = false ∧ ∃ b f, rs j = .survive b f := by
        by_contra h; push_neg at h; exact hnot (Finset.mem_filter.mpr ⟨hrs, h⟩)
      obtain ⟨j, hmj, b, f, hrj⟩ := hkill
      have h0 : signedLOut P R des HP.a M mask rs = 0 :=
        LAppSignedLAux.envTensorOut_eq_zero' P R (j := j) (by simp [signedLStepKraus, hmj, hrj])
      simp [ξ, h0]
    have hsupp : ∀ rs ∈ G_live,
        regPresProj ℛ (signedLPosAddrs rs ∪ signedLNegAddrs rs) *ᵥ ξ rs = ξ rs := by
      intro rs hrs
      have hlive := (Finset.mem_filter.mp hrs).2
      suffices h : regPresProj ℛ (signedLPosAddrs rs ∪ signedLNegAddrs rs) *
          signedLOut P R des HP.a M mask rs = signedLOut P R des HP.a M mask rs by
        dsimp only [ξ]; rw [Matrix.mulVec_mulVec, h]
      unfold regPresProj
      refine Finset.noncommProd_induction (p := fun Q => Q * signedLOut P R des HP.a M mask rs =
          signedLOut P R des HP.a M mask rs) _ _ _ (fun a b ha hb => by
            dsimp only at ha hb ⊢; rw [Matrix.mul_assoc, hb, ha]) (Matrix.one_mul _) fun a ha => ?_
      have hex : ∃ s b f, mask s = true ∧ rs s = .survive b f ∧ a = .slotOut s := by
        rcases Finset.mem_union.mp ha with h1 | h2
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨b, f, hrs', _⟩ := (Finset.mem_filter.mp hs).2
          exact ⟨s, b, f, by cases hm : mask s; exact absurd hrs' (hlive s hm b f); rfl, hrs', rfl⟩
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h2
          obtain ⟨b, f, hrs', _⟩ := (Finset.mem_filter.mp hs).2
          exact ⟨s, b, f, by cases hm : mask s; exact absurd hrs' (hlive s hm b f); rfl, hrs', rfl⟩
      obtain ⟨s, b, f, hms, hrs', rfl⟩ := hex
      unfold signedLOut
      rw [LAppSignedLAux.envTensorOn'_split_slot P R s]
      dsimp only
      rw [← Matrix.mul_assoc]; congr 1
      have h1 : ℛ.op1 (.slotOut s) 1 * envRegOp (X := Out × P.Junk) (R := R) s
          (signedLStepKraus des P.pattern HP.a M mask s (fun j => (rs j).sample) (rs s)) =
        envRegOp (X := Out × P.Junk) (R := R) s
          (signedLStepKraus des P.pattern HP.a M mask s (fun j => (rs j).sample) (rs s)) := by
        simp only [signedLStepKraus, hrs', hms, if_true]
        rw [LAppSignedLAux.op1_slotOut_eq_envRegOp', ← envRegOp_mul]
        congr 1
        have hleft : ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op 1 *
            ordSignProj k (P.pattern s) f = ordSignProj k (P.pattern s) f := by
          ext c' c
          simp only [ordSignProj, Matrix.mul_diagonal, Matrix.diagonal_apply,
            TC.Lens.op_apply, TC.Lens.link]
          by_cases hcc : c' = c
          · subst hcc; simp only [↓reduceIte]
            cases h' : ordPart c' with
            | none => simp
            | some x =>
              rcases x with ⟨b', f', u', v'⟩
              have hget : (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get c' =
                  some v' := by
                cases c' with
                | none => simp [ordPart] at h'
                | some q => cases q with
                  | inl l => cases l <;> simp [ordPart] at h' <;> rcases h' with ⟨_, _, _, rfl⟩ <;> rfl
                  | inr l => cases l <;> simp [ordPart] at h' <;> rcases h' with ⟨_, _, _, rfl⟩ <;> rfl
              have hset_self := (TC.Lens.Lawful.option
                (TC.HasData.outField_lawful (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).set_get c' v' hget
              simp [hget, hset_self, Matrix.one_apply]
          · simp only [if_neg hcc]
            cases h' : ordPart c with
            | none => simp
            | some x =>
              rcases x with ⟨b', f', u', v'⟩
              have hget : (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get c =
                  some v' := by
                cases c with
                | none => simp [ordPart] at h'
                | some q => cases q with
                  | inl l => cases l <;> simp [ordPart] at h' <;> rcases h' with ⟨_, _, _, rfl⟩ <;> rfl
                  | inr l => cases l <;> simp [ordPart] at h' <;> rcases h' with ⟨_, _, _, rfl⟩ <;> rfl
              cases hcd : (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.get c' with
              | none => simp [hget, hcd]
              | some vc' =>
                simp only [hget, hcd, Option.elim_some]
                split_ifs with hset
                · by_cases hv : vc' = v'
                  · subst hv
                    have := (TC.Lens.Lawful.option
                      (TC.HasData.outField_lawful (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).set_get c' vc' hcd
                    exact absurd (by rw [← hset, this]) hcc
                  · simp [Matrix.one_apply, hv]
                · exact mul_zero (_ : ℂ)
                · exact zero_mul (1 : ℂ)
                · exact mul_zero (_ : ℂ)
        rw [← Matrix.mul_assoc, hleft]
      exact h1
    have hY_live : ∀ rs ∈ G_live, TC.Addr.slotOut t ∉ signedLPosAddrs rs ∧
        TC.Addr.slotOut t ∉ signedLNegAddrs rs := by
      intro rs hrs
      have hlive := (Finset.mem_filter.mp hrs).2
      have hmt : mask t = false := by simp [mask]
      constructor
      · intro h; obtain ⟨s, hs, he⟩ := Finset.mem_image.mp h
        have hst : s = t := TC.Addr.slotOut.inj he; subst hst
        obtain ⟨b, f, hrs', _⟩ := (Finset.mem_filter.mp hs).2
        exact hlive s hmt b f hrs'
      · intro h; obtain ⟨s, hs, he⟩ := Finset.mem_image.mp h
        have hst : s = t := TC.Addr.slotOut.inj he; subst hst
        obtain ⟨b, f, hrs', _⟩ := (Finset.mem_filter.mp hs).2
        exact hlive s hmt b f hrs'
    have hB_comm_live : ∀ rs ∈ G_live, ∀ addr ∈ signedLPosAddrs rs ∪ signedLNegAddrs rs,
        ∀ A : CMatrix (TC.Dat k), Commute (B rs) (ℛ.op1 addr A) := by
      intro rs hrs addr ha A
      have hlive := (Finset.mem_filter.mp hrs).2
      have hs_ex : ∃ s, mask s = true ∧ addr = .slotOut s := by
        rcases Finset.mem_union.mp ha with h1 | h2
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨b, f, hrs', _⟩ := (Finset.mem_filter.mp hs).2
          exact ⟨s, by cases hm : mask s; exact absurd hrs' (hlive s hm b f); rfl, rfl⟩
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h2
          obtain ⟨b, f, hrs', _⟩ := (Finset.mem_filter.mp hs).2
          exact ⟨s, by cases hm : mask s; exact absurd hrs' (hlive s hm b f); rfl, rfl⟩
      obtain ⟨s, hms, rfl⟩ := hs_ex
      simp only [mask, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hms
      rw [LAppSignedLAux.op1_slotOut_eq_envRegOp']
      exact hJ_comm_A t _ s hpt hms.1 hms.2 _
    have htail_le : ∀ (u : ℝ) (z : EuclideanSpace ℂ (TC.Dat k)),
        let w : TC.Dat k → ℂ := star (WithLp.ofLp z)
        ∀ (hw : star w ⬝ᵥ w = 1),
        let dev := signedLDirDevice des P.pattern HP.a ha hlam0 hlam8 hbd hM hM_norm mask hw
        let Q := devLaw P dev (LC.boxA2 S p 0 H Y θ) VB hA hB ψ hψ
        ∀ (rs : Fin P.L → SignedLRec des) (K₁ K₂ : ℕ),
          (star (ξ rs) ⬝ᵥ ((regCountProj ℛ (signedLPosAddrs rs) w K₁ *
              regCountProj ℛ (signedLNegAddrs rs) w K₂) *ᵥ ξ rs)).re ≤
            ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → SignedLDirRec des =>
                (fun j => (rd j).toSignedL) = rs ∧ signedLHitPos rd = K₁ ∧ signedLHitNeg rd = K₂),
              Q.mass rd := by
      intro u z w hw dev Q rs K₁ K₂
      rw [regCountProj_signedLOut_eq_sum_signedLDirOut P R oL rL hoL hrL des HP.a M mask hmask hw rs]
      refine Finset.sum_le_sum fun rd hrd => ?_
      have hrs_eq := (Finset.mem_filter.mp hrd).2.1
      have hr_eq : (fun j => (rd j).sample) = fun j => (rs j).sample := by
        funext j; simp [SignedLDirRec.sample, congrFun hrs_eq j]
      have hdev_eq : signedLDirOut P R des w rd *ᵥ ξ rs =
          envRegOp (X := Out × P.Junk) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
            devFinal P dev (LC.boxA2 S p 0 H Y θ) VB ψ rd := by
        dsimp only [ξ, rf]
        rw [devFinal_eq P dev _ VB ψ rd]
        unfold recFinal
        rw [devFinal_eq P (sampleDevice P.L des) _ VB ψ]
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        congr 1
        have hc_t : Commute (ordSideOp P R k t) (signedLDirOut P R des w rd *
            signedLOut P R des HP.a M mask rs) := by
          have hmt : mask t = false := by simp [mask]
          have hc1 : Commute (ordSideOp P R k t) (signedLDirOut P R des w rd) := by
            unfold signedLDirOut; rw [← LAppSignedLAux.envTensorOn'_univ]
            refine LAppSignedLAux.commute_envTensorOn' P R Finset.univ _ fun j _ => ?_
            by_cases hjt : j = t
            · subst hjt; cases rd j with
              | sampled _ _ => simp [signedLDirStepKraus, envRegOp_one, Commute.one_right]
              | discard => simp [signedLDirStepKraus, envRegOp_one, Commute.one_right]
              | survMiss _ f' =>
                show envRegOp j (ordPairOp (P.pattern j) 1) *
                    envRegOp j (signedLDirStepKraus des P.pattern w j (.survMiss _ f')) =
                  envRegOp j (signedLDirStepKraus des P.pattern w j (.survMiss _ f')) *
                    envRegOp j (ordPairOp (P.pattern j) 1)
                dsimp only [signedLDirStepKraus]
                rw [← envRegOp_mul, ← envRegOp_mul, ordPairOp_one_mul, ordPairOp_mul_one]
              | survHit _ f' =>
                show envRegOp j (ordPairOp (P.pattern j) 1) *
                    envRegOp j (signedLDirStepKraus des P.pattern w j (.survHit _ f')) =
                  envRegOp j (signedLDirStepKraus des P.pattern w j (.survHit _ f')) *
                    envRegOp j (ordPairOp (P.pattern j) 1)
                dsimp only [signedLDirStepKraus]
                rw [← envRegOp_mul, ← envRegOp_mul, ordPairOp_one_mul, ordPairOp_mul_one]
            · exact envRegOp_commute (Ne.symm hjt) _ _
          have hc2 : Commute (ordSideOp P R k t) (signedLOut P R des HP.a M mask rs) := by
            unfold signedLOut; rw [← LAppSignedLAux.envTensorOn'_univ]
            refine LAppSignedLAux.commute_envTensorOn' P R Finset.univ _ fun j _ => ?_
            by_cases hjt : j = t
            · subst hjt; cases rs j with
              | sampled _ _ => simp [signedLStepKraus, hmt, envRegOp_one, Commute.one_right]
              | discard => simp [signedLStepKraus, hmt, envRegOp_one, Commute.one_right]
              | survive _ _ =>
                simp only [signedLStepKraus, hmt, Bool.false_eq_true, ↓reduceIte]
                have : envRegOp (X := Out × P.Junk) (R := R) j
                    (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 := by
                  ext ω' ω; simp [envRegOp_apply]
                rw [this]; exact Commute.zero_right _
            · exact envRegOp_commute (Ne.symm hjt) _ _
          exact hc1.mul_right hc2
        calc signedLDirOut P R des w rd * signedLOut P R des HP.a M mask rs *
              ordSideOp P R k t * devOut P R (sampleDevice P.L des) (fun j => (rs j).sample)
            = (signedLDirOut P R des w rd * signedLOut P R des HP.a M mask rs) *
                ordSideOp P R k t * devOut P R (sampleDevice P.L des) (fun j => (rs j).sample) := rfl
          _ = ordSideOp P R k t * (signedLDirOut P R des w rd * signedLOut P R des HP.a M mask rs) *
                devOut P R (sampleDevice P.L des) (fun j => (rs j).sample) := by rw [← hc_t.eq]
          _ = ordSideOp P R k t *
                (signedLDirOut P R des w rd * signedLOut P R des HP.a M mask rs *
                  devOut P R (sampleDevice P.L des) (fun j => (rs j).sample)) := by
                simp only [Matrix.mul_assoc]
          _ = ordSideOp P R k t * devOut P R dev rd := by
                change ordSideOp P R k t *
                    ((envTensorOut P R fun j => signedLDirStepKraus des P.pattern w j (rd j)) *
                     (envTensorOut P R fun j => signedLStepKraus des P.pattern HP.a M mask j (fun j => (rs j).sample) (rs j)) *
                     (envTensorOut P R fun j => (sampleDevice P.L des).kraus j (fun j => (rs j).sample) ((fun j => (rs j).sample) j))) =
                  ordSideOp P R k t * (envTensorOut P R fun j => dev.kraus j rd (rd j))
                rw [← envTensorOut_mul, ← envTensorOut_mul]
                refine congrArg (ordSideOp P R k t * ·) (congrArg (envTensorOut P R) (funext fun j => ?_))
                rw [← hrs_eq]
                cases hdj : rd j <;> simp [dev, signedLDirDevice, signedLDirKraus, signedLKraus,
                  SignedLDirRec.toSignedL, SignedLDirRec.sample, hdj, sampleDevice, Matrix.mul_assoc]
      have hm_le : ∑ ω, ‖(signedLDirOut P R des w rd *ᵥ ξ rs) ω‖ ^ 2 ≤
          ∑ ω, ‖devFinal P dev (LC.boxA2 S p 0 H Y θ) VB ψ rd ω‖ ^ 2 := by
        rw [hdev_eq]
        have := TC.sum_norm_sq_mulVec_le (ordSideOp P R k t)
          (devFinal P dev (LC.boxA2 S p 0 H Y θ) VB ψ rd)
        exact this.trans (by
          have hO : ‖ordSideOp P R k t‖ ≤ 1 := by
            unfold ordSideOp; exact LAppSignedLAux.norm_envRegOp_ordPairOp_one_le t (P.pattern t)
          have h1 : ‖ordSideOp P R k t‖ ^ 2 ≤ 1 := by nlinarith [hO, norm_nonneg (ordSideOp P R k t)]
          exact mul_le_of_le_one_left (Finset.sum_nonneg fun ω _ =>
            sq_nonneg ‖devFinal P dev (LC.boxA2 S p 0 H Y θ) VB ψ rd ω‖) h1)
      exact hm_le.trans_eq (by
        dsimp only [Q]
        rw [devLaw_mass P dev (LC.boxA2 S p 0 H Y θ) VB hA hB ψ hψ rd, devMass])
    have hcnt_bound : ∀ u : ℝ, u₀ ≤ u → ∀ z ∈ sphereNet (TC.Dat k),
        let n : ℝ := (2 : ℝ) ^ k
        let w : TC.Dat k → ℂ := star (WithLp.ofLp z)
        let R : ℕ := ⌊c₁ * u * HP.T₀⌋₊
        ∑ rs ∈ G_live,
          ∑ K ∈ (Finset.range ((signedLPosAddrs rs ∪ signedLNegAddrs rs).card + 1)).filter
              (fun K => R < K),
            (star (ξ rs) ⬝ᵥ (regCountProj ℛ (signedLPosAddrs rs ∪ signedLNegAddrs rs) w K *ᵥ ξ rs)).re ≤
          3 * Real.exp (-(6 * u * n)) := by
      intro u hu z hz n w R
      have hw : star w ⬝ᵥ w = 1 :=
        LAppCountsAAux.star_star_dotProduct_star_eq_one
          (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz))
      let dev := signedLDirDevice des P.pattern HP.a ha hlam0 hlam8 hbd hM hM_norm mask hw
      let Q := devLaw P dev (LC.boxA2 S p 0 H Y θ) VB hA hB ψ hψ
      have htail := signedLDir_count_le P des HP hL hlam (LC.boxA2 S p 0 H Y θ) VB hA hB ψ hψ
        hM hM_norm mask hmask hw (hu₀.trans hu)
      let E_rd : Finset (Fin P.L → SignedLDirRec des) :=
        Finset.univ.filter (fun rd =>
          (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40 ∧
            c₁ * u * HP.T₀ < (signedLHitPos rd + signedLHitNeg rd : ℝ))
      let F_rsp (rs : Fin P.L → SignedLRec des) (p : ℕ × ℕ) : Finset (Fin P.L → SignedLDirRec des) :=
        Finset.univ.filter (fun rd =>
          (fun j => (rd j).toSignedL) = rs ∧ signedLHitPos rd = p.1 ∧ signedLHitNeg rd = p.2)
      let P_rs (rs : Fin P.L → SignedLRec des) : Finset (ℕ × ℕ) :=
        (Finset.range ((signedLPosAddrs rs).card + 1) ×ˢ
          Finset.range ((signedLNegAddrs rs).card + 1)).filter (fun p => R < p.1 + p.2)
      have hle_sum : ∑ rs ∈ G_live,
          ∑ K ∈ (Finset.range ((signedLPosAddrs rs ∪ signedLNegAddrs rs).card + 1)).filter
              (fun K => R < K),
            (star (ξ rs) ⬝ᵥ (regCountProj ℛ (signedLPosAddrs rs ∪ signedLNegAddrs rs) w K *ᵥ ξ rs)).re ≤
          ∑ rd ∈ E_rd, Q.mass rd := by
        calc _ = ∑ rs ∈ G_live,
              ∑ K ∈ (Finset.range ((signedLPosAddrs rs ∪ signedLNegAddrs rs).card + 1)).filter
                  (fun K => R < K),
              ∑ p ∈ (Finset.range ((signedLPosAddrs rs).card + 1) ×ˢ
                  Finset.range ((signedLNegAddrs rs).card + 1)).filter (fun p => p.1 + p.2 = K),
                (star (ξ rs) ⬝ᵥ ((regCountProj ℛ (signedLPosAddrs rs) w p.1 *
                  regCountProj ℛ (signedLNegAddrs rs) w p.2) *ᵥ ξ rs)).re := by
              refine Finset.sum_congr rfl fun rs _ => Finset.sum_congr rfl fun K _ => ?_
              rw [regCountProj_union_eq_sum ℛ (disjoint_signedLAddrs rs) w K,
                Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
          _ = ∑ rs ∈ G_live, ∑ p ∈ P_rs rs,
                (star (ξ rs) ⬝ᵥ ((regCountProj ℛ (signedLPosAddrs rs) w p.1 *
                  regCountProj ℛ (signedLNegAddrs rs) w p.2) *ᵥ ξ rs)).re := by
              refine Finset.sum_congr rfl fun rs _ => ?_
              rw [← Finset.sum_biUnion]
              · congr 1; ext p
                simp only [P_rs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
                  Finset.mem_range]
                constructor
                · rintro ⟨K, ⟨_, hKR⟩, ⟨h1, h2⟩, hsum⟩; exact ⟨⟨h1, h2⟩, hsum ▸ hKR⟩
                · rintro ⟨⟨h1, h2⟩, hR⟩
                  exact ⟨p.1 + p.2, ⟨by
                    rw [Finset.card_union_of_disjoint (disjoint_signedLAddrs rs)]; omega, hR⟩,
                    ⟨h1, h2⟩, rfl⟩
              · intro K _ K' _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]; intro p h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          _ ≤ ∑ rs ∈ G_live, ∑ p ∈ P_rs rs, ∑ rd ∈ F_rsp rs p, Q.mass rd :=
              Finset.sum_le_sum fun rs _ => Finset.sum_le_sum fun p _ =>
                htail_le u z hw rs p.1 p.2
          _ = ∑ rs ∈ G_live, ∑ rd ∈ (P_rs rs).biUnion (F_rsp rs), Q.mass rd := by
              refine Finset.sum_congr rfl fun rs _ => (Finset.sum_biUnion ?_).symm
              intro p₁ _ p₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]; intro rd h1 h2
              obtain ⟨_, hp11, hp12⟩ := (Finset.mem_filter.mp h1).2
              obtain ⟨_, hp21, hp22⟩ := (Finset.mem_filter.mp h2).2
              exact hne (Prod.ext (hp11.symm.trans hp21) (hp12.symm.trans hp22))
          _ = ∑ rd ∈ G_live.biUnion (fun rs => (P_rs rs).biUnion (F_rsp rs)), Q.mass rd := by
              refine (Finset.sum_biUnion ?_).symm
              intro rs₁ _ rs₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]; intro rd h1 h2
              obtain ⟨_, _, h1'⟩ := Finset.mem_biUnion.mp h1
              obtain ⟨_, _, h2'⟩ := Finset.mem_biUnion.mp h2
              exact hne ((Finset.mem_filter.mp h1').2.1.symm.trans (Finset.mem_filter.mp h2').2.1)
          _ ≤ ∑ rd ∈ E_rd, Q.mass rd := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun rd hrd => ?_)
                fun _ _ _ => Q.mass_nonneg _
              obtain ⟨rs, hrs, hrd₁⟩ := Finset.mem_biUnion.mp hrd
              obtain ⟨p, hp, hrd₂⟩ := Finset.mem_biUnion.mp hrd₁
              obtain ⟨htos, hp1, hp2⟩ := (Finset.mem_filter.mp hrd₂).2
              have hrs_r := (Finset.mem_filter.mp hrs).1
              obtain ⟨r, hr, hrs_f⟩ := Finset.mem_biUnion.mp hrs_r
              have hgood_r : r ∈ Good des P.pattern HP.T₀ 40 :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
              have hsr : (fun j => (rs j).sample) = r := (Finset.mem_filter.mp hrs_f).2
              have hsamp : (fun j => (rd j).sample) = r := by
                rw [← hsr]; funext j; simp [SignedLDirRec.sample, congrFun htos j]
              have hRlt : R < p.1 + p.2 := (Finset.mem_filter.mp hp).2
              have hgt : c₁ * u * HP.T₀ < (signedLHitPos rd + signedLHitNeg rd : ℝ) := by
                rw [hp1, hp2]
                have hfl_nn : 0 ≤ c₁ * u * HP.T₀ :=
                  mul_nonneg (mul_nonneg hc₁_nn (by linarith : 0 ≤ u)) HP.T₀_pos.le
                have hfl : c₁ * u * HP.T₀ < (p.1 + p.2 : ℝ) := by
                  have hlt := (Nat.floor_lt hfl_nn).mp hRlt
                  simpa [Nat.cast_add] using hlt
                exact hfl
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsamp ▸ hgood_r, hgt⟩
      have hreal : ∑ rd ∈ E_rd, Q.mass rd ≤ 3 * Real.exp (-(6 * u * n)) := by
        have hset : (E_rd : Set (Fin P.L → SignedLDirRec des)) =
            {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40 ∧
              c₁ * u * HP.T₀ < (signedLHitPos rd + signedLHitNeg rd : ℝ)} := by
          ext rd; simp [E_rd]
        dsimp only at htail
        rw [← hset, Q.law.toOuterMeasure_apply_finset E_rd] at htail
        have hsum_eq : ∑ rd ∈ E_rd, Q.law rd = ENNReal.ofReal (∑ rd ∈ E_rd, Q.mass rd) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun rd _ => Q.mass_nonneg rd]
          exact Finset.sum_congr rfl fun rd _ => (Records.ofReal_mass Q rd).symm
        rw [hsum_eq] at htail
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htail
      exact hle_sum.trans hreal
    have hdiff_bound : ∀ u : ℝ, u₀ ≤ u → ∀ z ∈ sphereNet (TC.Dat k),
        let n : ℝ := (2 : ℝ) ^ k
        let w : TC.Dat k → ℂ := star (WithLp.ofLp z)
        let δ : ℝ := 24 * Real.sqrt (1 + c₁) * u * Real.sqrt (n * HP.T₀)
        ∑ rs ∈ G_live,
          ∑ p ∈ (Finset.range ((signedLPosAddrs rs).card + 1) ×ˢ
              Finset.range ((signedLNegAddrs rs).card + 1)).filter
              (fun p => δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
            (star (ξ rs) ⬝ᵥ ((regCountProj ℛ (signedLPosAddrs rs) w p.1 *
              regCountProj ℛ (signedLNegAddrs rs) w p.2) *ᵥ ξ rs)).re ≤
          4 * Real.exp (-(6 * u * n)) := by
      intro u hu z hz n w δ
      have hw : star w ⬝ᵥ w = 1 :=
        LAppCountsAAux.star_star_dotProduct_star_eq_one
          (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz))
      let dev := signedLDirDevice des P.pattern HP.a ha hlam0 hlam8 hbd hM hM_norm mask hw
      let Q := devLaw P dev (LC.boxA2 S p 0 H Y θ) VB hA hB ψ hψ
      have htail := signedLDir_diff_le P des HP hL hlam S hp H Y θ VB hB ψ hψ
        hM hM_norm mask hmask hw (hu₀.trans hu)
      let E_rd : Finset (Fin P.L → SignedLDirRec des) :=
        Finset.univ.filter (fun rd =>
          (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40 ∧
            δ < |(signedLHitPos rd : ℝ) - (signedLHitNeg rd : ℝ)|)
      let F_rsp (rs : Fin P.L → SignedLRec des) (p : ℕ × ℕ) : Finset (Fin P.L → SignedLDirRec des) :=
        Finset.univ.filter (fun rd =>
          (fun j => (rd j).toSignedL) = rs ∧ signedLHitPos rd = p.1 ∧ signedLHitNeg rd = p.2)
      let P_rs (rs : Fin P.L → SignedLRec des) : Finset (ℕ × ℕ) :=
        (Finset.range ((signedLPosAddrs rs).card + 1) ×ˢ
          Finset.range ((signedLNegAddrs rs).card + 1)).filter
          (fun p => δ < |(p.1 : ℝ) - (p.2 : ℝ)|)
      have hle_sum : ∑ rs ∈ G_live, ∑ p ∈ P_rs rs,
            (star (ξ rs) ⬝ᵥ ((regCountProj ℛ (signedLPosAddrs rs) w p.1 *
              regCountProj ℛ (signedLNegAddrs rs) w p.2) *ᵥ ξ rs)).re ≤
          ∑ rd ∈ E_rd, Q.mass rd := by
        calc _ ≤ ∑ rs ∈ G_live, ∑ p ∈ P_rs rs, ∑ rd ∈ F_rsp rs p, Q.mass rd :=
              Finset.sum_le_sum fun rs _ => Finset.sum_le_sum fun p _ =>
                htail_le u z hw rs p.1 p.2
          _ = ∑ rs ∈ G_live, ∑ rd ∈ (P_rs rs).biUnion (F_rsp rs), Q.mass rd := by
              refine Finset.sum_congr rfl fun rs _ => (Finset.sum_biUnion ?_).symm
              intro p₁ _ p₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]; intro rd h1 h2
              obtain ⟨_, hp11, hp12⟩ := (Finset.mem_filter.mp h1).2
              obtain ⟨_, hp21, hp22⟩ := (Finset.mem_filter.mp h2).2
              exact hne (Prod.ext (hp11.symm.trans hp21) (hp12.symm.trans hp22))
          _ = ∑ rd ∈ G_live.biUnion (fun rs => (P_rs rs).biUnion (F_rsp rs)), Q.mass rd := by
              refine (Finset.sum_biUnion ?_).symm
              intro rs₁ _ rs₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]; intro rd h1 h2
              obtain ⟨_, _, h1'⟩ := Finset.mem_biUnion.mp h1
              obtain ⟨_, _, h2'⟩ := Finset.mem_biUnion.mp h2
              exact hne ((Finset.mem_filter.mp h1').2.1.symm.trans (Finset.mem_filter.mp h2').2.1)
          _ ≤ ∑ rd ∈ E_rd, Q.mass rd := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun rd hrd => ?_)
                fun _ _ _ => Q.mass_nonneg _
              obtain ⟨rs, hrs, hrd₁⟩ := Finset.mem_biUnion.mp hrd
              obtain ⟨p, hp, hrd₂⟩ := Finset.mem_biUnion.mp hrd₁
              obtain ⟨htos, hp1, hp2⟩ := (Finset.mem_filter.mp hrd₂).2
              have hrs_r := (Finset.mem_filter.mp hrs).1
              obtain ⟨r, hr, hrs_f⟩ := Finset.mem_biUnion.mp hrs_r
              have hgood_r : r ∈ Good des P.pattern HP.T₀ 40 :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
              have hsr : (fun j => (rs j).sample) = r := (Finset.mem_filter.mp hrs_f).2
              have hsamp : (fun j => (rd j).sample) = r := by
                rw [← hsr]; funext j; simp [SignedLDirRec.sample, congrFun htos j]
              have hδlt : δ < |(p.1 : ℝ) - (p.2 : ℝ)| := (Finset.mem_filter.mp hp).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsamp ▸ hgood_r, by
                rwa [hp1, hp2]⟩
      have hreal : ∑ rd ∈ E_rd, Q.mass rd ≤ 4 * Real.exp (-(6 * u * n)) := by
        have hset : (E_rd : Set (Fin P.L → SignedLDirRec des)) =
            {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ 40 ∧
              δ < |(signedLHitPos rd : ℝ) - (signedLHitNeg rd : ℝ)|} := by
          ext rd; simp [E_rd]
        dsimp only at htail
        rw [← hset, Q.law.toOuterMeasure_apply_finset E_rd] at htail
        have hsum_eq : ∑ rd ∈ E_rd, Q.law rd = ENNReal.ofReal (∑ rd ∈ E_rd, Q.mass rd) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun rd _ => Q.mass_nonneg rd]
          exact Finset.sum_congr rfl fun rd _ => (Records.ofReal_mass Q rd).symm
        rw [hsum_eq] at htail
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htail
      exact hle_sum.trans hreal
    have hreg := regSignedBellSum_sq_le_of_count_and_diff ℛ (.slotOut t)
      signedLPosAddrs signedLNegAddrs G_live
      (fun rs _ => disjoint_signedLAddrs rs) hY_live ξ hsupp B hCJ
      (fun rs _ => hJ_norm t _ hpt) hB_comm_live
      (show (2 : ℝ) ^ k ≤ HP.T₀ from le_mul_of_one_le_left (by positivity) (by linarith [HP.one_le_b]))
      hc₁_nn hu₀ (by norm_num) (by norm_num) hcnt_bound hdiff_bound
    have hξ_norm : ∑ rs ∈ G_live, ∑ ω, ‖ξ rs ω‖ ^ 2 ≤ 1 := by
      calc ∑ rs ∈ G_live, ∑ ω, ‖ξ rs ω‖ ^ 2
          ≤ ∑ rs ∈ G_rs, ∑ ω, ‖ξ rs ω‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        _ = ∑ r ∈ G_r.filter (fun r => r t = none), ∑ ω, ‖(ordSideOp P R k t *ᵥ rf r) ω‖ ^ 2 := by
            rw [Finset.sum_biUnion hdisj_bi]
            refine Finset.sum_congr rfl fun r _ => ?_
            have h1 : ∀ rs ∈ F_rs r, ξ rs = signedLOut P R des HP.a M mask rs *ᵥ (ordSideOp P R k t *ᵥ rf r) :=
              fun rs hrs => by dsimp only [ξ]; rw [(Finset.mem_filter.mp hrs).2]
            rw [Finset.sum_congr rfl fun rs hrs => by rw [h1 rs hrs]]
            exact sum_normSq_signedLOut_fiber P R des HP.a ha hlam0 hlam8 hbd hM hM_norm mask r _
        _ ≤ ∑ r, ∑ ω, ‖rf r ω‖ ^ 2 := by
            calc ∑ r ∈ G_r.filter (fun r => r t = none), ∑ ω, ‖(ordSideOp P R k t *ᵥ rf r) ω‖ ^ 2
                ≤ ∑ r ∈ G_r.filter (fun r => r t = none), ∑ ω, ‖rf r ω‖ ^ 2 :=
                  Finset.sum_le_sum fun r _ => by
                    rw [show ordSideOp P R k t = envRegOp (X := Out × P.Junk) (R := R) t
                        (Matrix.diagonal fun c => match ordPart c with
                          | some (b', _, _, _) => if b' = P.pattern t then (1 : ℂ) else 0
                          | none => 0) by
                      unfold ordSideOp; rw [LAppSignedLAux.ordPairOp_one_eq_diagonal]]
                    refine Finset.sum_le_sum fun ω _ => ?_
                    simp only [Matrix.mulVec, dotProduct, envRegOp_apply]
                    rw [Finset.sum_eq_single ω]
                    · simp only [and_self, Function.update_eq_self, ↓reduceIte, Matrix.diagonal_apply_eq]
                      cases ordPart (ω.2.2 t) with
                      | none => simp
                      | some x => rcases x with ⟨b', _, _, _⟩; dsimp only; split_ifs <;> simp
                    · intro ω' _ hne
                      by_cases h : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1 ∧
                          Function.update ω.2.2 t none = Function.update ω'.2.2 t none
                      · rw [if_pos h]
                        have hneq : ω.2.2 t ≠ ω'.2.2 t := fun he => hne (by
                          rcases ω with ⟨x, r1, κ⟩; rcases ω' with ⟨x', r2, κ'⟩
                          dsimp only at h he; refine Prod.ext h.1.symm (Prod.ext h.2.1.symm (funext fun i => ?_))
                          by_cases hi : i = t
                          · subst hi; exact he.symm
                          · have := congrFun h.2.2 i; simpa [Function.update_of_ne hi] using this.symm)
                        simp [Matrix.diagonal_apply_ne _ hneq]
                      · simp [if_neg h]
                    · intro h; exact absurd (Finset.mem_univ _) h
              _ ≤ ∑ r, ∑ ω, ‖rf r ω‖ ^ 2 :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        _ = 1 := by
            let Q := recordLaw P des (LC.boxA2 S p 0 H Y θ) VB hA hB ψ hψ
            have hmass : ∀ r, ∑ ω, ‖rf r ω‖ ^ 2 = Q.mass r := fun r => by
              dsimp only [Q, recordLaw, rf, recFinal]
              rw [devLaw_mass P (sampleDevice P.L des) (LC.boxA2 S p 0 H Y θ) VB hA hB ψ hψ r,
                devMass]
            simp_rw [hmass]
            exact Q.sum_mass
    have hBξ_norm : ∑ rs ∈ G_live, ∑ ω, ‖(B rs *ᵥ ξ rs) ω‖ ^ 2 ≤
        ∑ r ∈ G_r.filter (fun r => r t = none),
          ∑ ω, ‖(J_op t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 := by
      calc ∑ rs ∈ G_live, ∑ ω, ‖(B rs *ᵥ ξ rs) ω‖ ^ 2
          ≤ ∑ rs ∈ G_rs, ∑ ω, ‖(B rs *ᵥ ξ rs) ω‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        _ = ∑ r ∈ G_r.filter (fun r => r t = none),
              ∑ ω, ‖(J_op t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 := by
            rw [Finset.sum_biUnion hdisj_bi]
            refine Finset.sum_congr rfl fun r _ => ?_
            have h1 : ∀ rs ∈ F_rs r, B rs *ᵥ ξ rs =
                signedLOut P R des HP.a M mask rs *ᵥ (J_op t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) := by
              intro rs hrs; have hsr := (Finset.mem_filter.mp hrs).2
              dsimp only [B, ξ]; rw [hsr, Matrix.mulVec_mulVec, (hJ_comm_K r rs).eq, ← Matrix.mulVec_mulVec]
            rw [Finset.sum_congr rfl fun rs hrs => by rw [h1 rs hrs]]
            exact sum_normSq_signedLOut_fiber P R des HP.a ha hlam0 hlam8 hbd hM hM_norm mask r _
    rw [hlive_eq] at hstep1
    refine hstep1.trans ?_
    have ha_mul : (144 * Real.sqrt (1 + c₁) * Real.sqrt (HP.T₀ / (2 : ℝ) ^ k) * u₀) ^ 2 =
        aSq * u₀ ^ 2 := by rw [mul_pow, haSq_eq]
    calc 150 ^ 2 * ∑ rs ∈ G_live, _
        ≤ 150 ^ 2 * ((aSq * u₀ ^ 2) * ∑ rs ∈ G_live, ∑ ω, ‖(B rs *ᵥ ξ rs) ω‖ ^ 2 +
            96 * (3 + 4 + 4 * ∑ rs ∈ G_live, ∑ ω, ‖ξ rs ω‖ ^ 2) * C_J ^ 2 * aSq *
              Real.exp (-(u₀ * (2 : ℝ) ^ k / 2))) := by
          refine mul_le_mul_of_nonneg_left (hreg.trans_eq ?_) (by norm_num)
          rw [ha_mul, haSq_eq]
      _ ≤ 150 ^ 2 * ((aSq * u₀ ^ 2) * ∑ r ∈ G_r.filter (fun r => r t = none),
              ∑ ω, ‖(J_op t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 +
            96 * 11 * C_J ^ 2 * aSq * Real.exp (-(u₀ * (2 : ℝ) ^ k / 2))) := by
          have haSq_nn : 0 ≤ aSq := by
            dsimp only [aSq]
            exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [hc₁_nn])) HP.b_pos.le
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
          · exact mul_le_mul_of_nonneg_left hBξ_norm (by positivity)
          · gcongr; linarith
      _ = _ := by ring
  have hgood :
      ∑ r ∈ G_r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(J_op t r *ᵥ (LtSample P R oL rL hoL hrL des HP.a M t r *ᵥ
            (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2 ≤
        150 ^ 2 * (aSq * u₀ ^ 2) *
            (∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
              ∑ ω, ‖(J_op t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2) +
          150 ^ 2 * 96 * 11 * C_J ^ 2 * (2 * (HP.m : ℝ)) * aSq *
            Real.exp (-(u₀ * (2 : ℝ) ^ k / 2)) := by
    have hswap : ∀ (f : SampleSeq P.L des → Fin P.L → ℝ),
        ∑ r ∈ G_r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none), f r t =
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
          ∑ r ∈ G_r.filter (fun r => r t = none), f r t := fun f => by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hp : P.pattern t = true <;> simp [hp]
    rw [hswap]
    have hcard_B : ((Finset.univ.filter fun t : Fin P.L => P.pattern t = true).card : ℝ) ≤
        2 * (HP.m : ℝ) := by
      exact_mod_cast ((Finset.card_filter_le _ _).trans (by simpa using hL))
    calc ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true), _
        ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
            (150 ^ 2 * (aSq * u₀ ^ 2) *
                (∑ r ∈ G_r.filter (fun r => r t = none),
                  ∑ ω, ‖(J_op t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2) +
              150 ^ 2 * 96 * 11 * C_J ^ 2 * aSq * Real.exp (-(u₀ * (2 : ℝ) ^ k / 2))) :=
          Finset.sum_le_sum fun t ht => hgood_t t (Finset.mem_filter.mp ht).2
      _ = 150 ^ 2 * (aSq * u₀ ^ 2) *
            (∑ r ∈ G_r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
              ∑ ω, ‖(J_op t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2) +
          ((Finset.univ.filter fun t : Fin P.L => P.pattern t = true).card : ℝ) *
            (150 ^ 2 * 96 * 11 * C_J ^ 2 * aSq * Real.exp (-(u₀ * (2 : ℝ) ^ k / 2))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hswap, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 150 ^ 2 * (aSq * u₀ ^ 2) *
            (∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
              ∑ ω, ‖(J_op t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2) +
          (2 * (HP.m : ℝ)) * (150 ^ 2 * 96 * 11 * C_J ^ 2 * aSq * Real.exp (-(u₀ * (2 : ℝ) ^ k / 2))) := by
          have haSq_nn : 0 ≤ aSq := by
            dsimp only [aSq]
            exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [hc₁_nn])) HP.b_pos.le
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (by positivity)
          · exact mul_le_mul_of_nonneg_right hcard_B (by positivity)
      _ = _ := by ring
  linarith

set_option maxHeartbeats 800000 in
/-- **`costtwo_L`** (plan §5.4, `[H21]` L part, `eq:costtwo`):
`∑_r ∑_{t : B, r t = none} ‖J_t(R) L_t(M) o_t recFinal r‖² ≤ (10^16 / λ²) b²`.
Holds for all `k : ℕ`, `P.L ≤ 2 * HP.m`, `cs.lam ≤ 1 / 160`, any isometric `VB`, any ancilla `R`,
any lawful lenses `oL, rL`, and any Hermitian contraction `M`. -/
theorem costtwo_L {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let rf (r : SampleSeq P.L des) := recFinal P des (LC.boxA2 S p 0 H Y θ) VB ψ r
    ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ ω, ‖(Ji ℛ des P.pattern HP.a t r .ref *ᵥ
          (LtSample P R oL rL hoL hrL des HP.a M t r *ᵥ
            (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2 ≤
      (10 : ℝ) ^ 16 / cs.lam ^ 2 * HP.b ^ 2 := by
  intro ℛ rf
  have ha : 0 ≤ HP.a := HP.a_pos.le
  have hlam0 : 0 ≤ cs.lam := cs.lam_pos.le
  have hlam8 : cs.lam ≤ 1 / 8 := by linarith
  have hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
    have h1 : (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
    have h2 := mul_le_mul_of_nonneg_left h1 ha
    have h3 : HP.a * (2 * (HP.m : ℝ)) = 2 * cs.lam * (2 : ℝ) ^ k := by
      rw [TC.HighParams.a, TC.HighParams.T₀, HP.hm]
      have hb : HP.b ≠ 0 := (lt_of_lt_of_le (by positivity) HP.n_le_b).ne'
      have h2p : (2 : ℝ) ^ k ≠ 0 := by positivity
      have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      rw [h4]; field_simp [hb, h2p]
    linarith
  have hgen := costtwo_L_gen P oL rL hoL hrL des HP hL hlam S hp H Y θ VB hB ψ hψ hM hM_norm
    (fun t r => Ji ℛ des P.pattern HP.a t r .ref) (C_J := 15) (u₀ := 4) (by norm_num) (by norm_num)
    (fun t r _ => norm_Ji_le_fifteen ℛ des P.pattern HP.a ha hlam0 hlam8 hbd t r (by simp))
    (fun t r s _ _ hst A => by
      dsimp only
      rw [Ji_eq_pauli_sum ℛ des P.pattern HP.a t r (by simp : (TC.Addr.ref : TC.Addr P.L) ≠ .slotIn t)]
      refine Commute.smul_left (Commute.sum_left _ _ _ fun N _ => ?_) _
      exact (commute_op1_envRegOp_of_ne P oL rL hoL hrL ⟨by simp, by simp⟩ _ A).mul_left
        (commute_op1_envRegOp_of_ne P oL rL hoL hrL ⟨by simp [ne_of_gt hst], by simp⟩ _ A))
    (fun t r _ A => by
      dsimp only
      rw [Ji_eq_pauli_sum ℛ des P.pattern HP.a t r (by simp : (TC.Addr.ref : TC.Addr P.L) ≠ .slotIn t)]
      refine Commute.smul_left (Commute.sum_left _ _ _ fun N _ => ?_) _
      exact (ℛ.op1_commute (by simp) _ A).mul_left (ℛ.op1_commute (by simp) _ A))
  dsimp only at hgen
  -- Bound the `∑ ‖Ji * o_t * rf‖²` term via `LAppCoherent.coherent_counts_J`.
  have hA := LC.boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) H Y θ
  let ξ0 := CoherentSummand.ofPlain P R des (LC.boxA2 S p 0 H Y θ) VB hA hB ψ hψ
  have hcoh := coherent_counts_J P oL rL hoL hrL des HP hL (K := 40) (by norm_num) (by linarith)
    P.pattern (Y := .ref) (fun _ _ => ⟨by simp, by simp⟩) ({()} : Finset Unit) (fun _ => ξ0) (q := 0)
    (fun _ _ => by simp [ξ0, CoherentSummand.ofPlain])
  dsimp only at hcoh
  have hrf_sum : ∑ r, ∑ ω, ‖rf r ω‖ ^ 2 = 1 := by
    let Q := recordLaw P des (LC.boxA2 S p 0 H Y θ) VB hA hB ψ hψ
    have hmass : ∀ r, ∑ ω, ‖rf r ω‖ ^ 2 = Q.mass r := fun r => by
      dsimp only [Q, recordLaw, rf, recFinal]
      rw [devLaw_mass P (sampleDevice P.L des) (LC.boxA2 S p 0 H Y θ) VB hA hB ψ hψ r, devMass]
    simp_rw [hmass]
    exact Q.sum_mass
  have hcoh' : ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
      ∑ ω, ‖(Ji ℛ des P.pattern HP.a t r .ref *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2 ≤
      (2304 / cs.lam + 1169568) * HP.b + 70272 * Real.exp (-(5 / 4 : ℝ) * HP.b) := by
    have heq : ∀ r, (∑ _a ∈ ({()} : Finset Unit), ξ0.vec r) = rf r := fun r => by
      simp [ξ0, rf, CoherentSummand.ofPlain_vec]
    simp_rw [heq, hrf_sum] at hcoh
    have hW : (({()} : Finset Unit).card : ℝ) * ∑ _a ∈ ({()} : Finset Unit), ξ0.normBound ^ 2 = 1 := by
      simp [ξ0, CoherentSummand.ofPlain]
    rw [hW] at hcoh
    linarith [show (2304 / cs.lam + 7488 * 40 + 870048 + 2304 * (0 : ℝ)) =
      2304 / cs.lam + 1169568 by ring,
      show -(40 / 32 : ℝ) * HP.b = -(5 / 4 : ℝ) * HP.b by ring]
  have hb1 : 1 ≤ HP.b := HP.one_le_b
  have hlam_pos := cs.lam_pos
  have hc₁_le : 1 + (1 / cs.lam + 306) ≤ 3 / cs.lam := by
    have hinv : 160 ≤ 1 / cs.lam := (le_div_iff₀ hlam_pos).mpr (by linarith)
    have h2 : 2 / cs.lam = 2 * (1 / cs.lam) := by ring
    have h3 : 3 / cs.lam = 3 * (1 / cs.lam) := by ring
    linarith
  have haSq_le : 20736 * (1 + (1 / cs.lam + 306)) * HP.b ≤ 62208 / cs.lam * HP.b := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₁_le (by norm_num : (0 : ℝ) ≤ 20736))
      HP.b_pos.le
    calc 20736 * (1 + (1 / cs.lam + 306)) * HP.b
        ≤ 20736 * (3 / cs.lam) * HP.b := h1
      _ = 62208 / cs.lam * HP.b := by ring
  have hcoh_le : (2304 / cs.lam + 1169568) * HP.b + 70272 * Real.exp (-(5 / 4 : ℝ) * HP.b) ≤
      11000 / cs.lam * HP.b := by
    have hinv : 160 ≤ 1 / cs.lam := (le_div_iff₀ hlam_pos).mpr (by linarith)
    have hexp_le : Real.exp (-(5 / 4 : ℝ) * HP.b) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hconst : (1169568 + 70272 : ℝ) ≤ 8696 * (1 / cs.lam) := by linarith
    have heq : 11000 / cs.lam * HP.b = (2304 * (1 / cs.lam) + 8696 * (1 / cs.lam)) * HP.b := by ring
    rw [heq, show 2304 / cs.lam = 2304 * (1 / cs.lam) by ring]
    have hexp_b : 70272 * Real.exp (-(5 / 4 : ℝ) * HP.b) ≤ 70272 * HP.b := by nlinarith
    nlinarith
  have ht1 : 150 ^ 2 * (20736 * (1 + (1 / cs.lam + 306)) * HP.b * (4 : ℝ) ^ 2) *
      (∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ ω, ‖(Ji ℛ des P.pattern HP.a t r .ref *ᵥ (ordSideOp P R k t *ᵥ rf r)) ω‖ ^ 2) ≤
      3 * (10 : ℝ) ^ 14 / cs.lam ^ 2 * HP.b ^ 2 := by
    have hprod := mul_le_mul
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right haSq_le (by norm_num : (0 : ℝ) ≤ 4 ^ 2))
        (by norm_num : (0 : ℝ) ≤ 150 ^ 2))
      (hcoh'.trans hcoh_le)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity)
    refine hprod.trans ?_
    have : 150 ^ 2 * (62208 / cs.lam * HP.b * 4 ^ 2) * (11000 / cs.lam * HP.b) =
        246343680000000 * (HP.b ^ 2 / cs.lam ^ 2) := by ring
    rw [this, show 3 * (10 : ℝ) ^ 14 / cs.lam ^ 2 * HP.b ^ 2 =
        3 * (10 : ℝ) ^ 14 * (HP.b ^ 2 / cs.lam ^ 2) by ring]
    have hnn : 0 ≤ HP.b ^ 2 / cs.lam ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_right (by norm_num) hnn
  have ht2 : 150 ^ 2 * 96 * 11 * (15 : ℝ) ^ 2 * (2 * (HP.m : ℝ)) *
      (20736 * (1 + (1 / cs.lam + 306)) * HP.b) * Real.exp (-(4 * (2 : ℝ) ^ k / 2)) ≤
      (10 : ℝ) ^ 15 / cs.lam ^ 2 * HP.b ^ 2 := by
    have hn_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hexp_n : ((2 : ℝ) ^ k) ^ 2 * Real.exp (-(4 * (2 : ℝ) ^ k / 2)) ≤ 1 := by
      have hx : 0 ≤ 2 * (2 : ℝ) ^ k := by positivity
      have hs := Real.sum_le_exp_of_nonneg hx 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
      have hge : ((2 : ℝ) ^ k) ^ 2 ≤ Real.exp (2 * (2 : ℝ) ^ k) := by
        norm_num [Finset.sum_range_succ, Nat.factorial] at hs
        nlinarith [sq_nonneg ((2 : ℝ) ^ k)]
      have : -(4 * (2 : ℝ) ^ k / 2) = -(2 * (2 : ℝ) ^ k) := by ring
      rw [this, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact hge
    have hm_exp : 2 * (HP.m : ℝ) * Real.exp (-(4 * (2 : ℝ) ^ k / 2)) ≤ 2 * HP.b := by
      rw [HP.hm, h4]
      calc 2 * (HP.b * ((2 : ℝ) ^ k) ^ 2) * Real.exp (-(4 * (2 : ℝ) ^ k / 2))
          = 2 * HP.b * (((2 : ℝ) ^ k) ^ 2 * Real.exp (-(4 * (2 : ℝ) ^ k / 2))) := by ring
        _ ≤ 2 * HP.b * 1 := mul_le_mul_of_nonneg_left hexp_n (by positivity)
        _ = 2 * HP.b := mul_one _
    have hinv : 1 ≤ 1 / cs.lam := (le_div_iff₀ hlam_pos).mpr (by linarith)
    calc 150 ^ 2 * 96 * 11 * (15 : ℝ) ^ 2 * (2 * (HP.m : ℝ)) *
            (20736 * (1 + (1 / cs.lam + 306)) * HP.b) * Real.exp (-(4 * (2 : ℝ) ^ k / 2))
        = (150 ^ 2 * 96 * 11 * (15 : ℝ) ^ 2) *
            (20736 * (1 + (1 / cs.lam + 306)) * HP.b) *
            (2 * (HP.m : ℝ) * Real.exp (-(4 * (2 : ℝ) ^ k / 2))) := by ring
      _ ≤ (150 ^ 2 * 96 * 11 * (15 : ℝ) ^ 2) * (62208 / cs.lam * HP.b) * (2 * HP.b) :=
          mul_le_mul (mul_le_mul_of_nonneg_left haSq_le (by norm_num)) hm_exp
            (by positivity) (by positivity)
      _ = 665127936000000 * ((1 / cs.lam) * HP.b ^ 2) := by ring
      _ ≤ 665127936000000 * ((1 / cs.lam ^ 2) * HP.b ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg HP.b)) (by norm_num)
          rw [div_le_div_iff₀ hlam_pos (sq_pos_of_pos hlam_pos)]; nlinarith
      _ = 665127936000000 * (HP.b ^ 2 / cs.lam ^ 2) := by ring
      _ ≤ (10 : ℝ) ^ 15 / cs.lam ^ 2 * HP.b ^ 2 := by
          rw [show (10 : ℝ) ^ 15 / cs.lam ^ 2 * HP.b ^ 2 =
            (10 : ℝ) ^ 15 * (HP.b ^ 2 / cs.lam ^ 2) by ring]
          have : 0 ≤ HP.b ^ 2 / cs.lam ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_right (by norm_num) this
  have ht3 : 10 * (15 : ℝ) ^ 2 * (2 * (HP.m : ℝ)) * (300 * (HP.m : ℝ)) ^ 2 *
      Real.exp (-(5 / 2 : ℝ) * HP.b) ≤ (10 : ℝ) ^ 13 / cs.lam ^ 2 * HP.b ^ 2 := by
    have hm_le : (HP.m : ℝ) ≤ HP.b ^ 3 := HP.m_le_b_cube
    have hm3 : (HP.m : ℝ) ^ 3 ≤ HP.b ^ 9 := by
      calc (HP.m : ℝ) ^ 3 ≤ (HP.b ^ 3) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 3
        _ = HP.b ^ 9 := by ring
    have hb7 : HP.b ^ 7 * Real.exp (-(5 / 2 : ℝ) * HP.b) ≤ 9 := by
      have hx : 0 ≤ (5 / 2 : ℝ) * HP.b := by linarith [HP.b_pos]
      have hterm := Real.pow_div_factorial_le_exp ((5 / 2 : ℝ) * HP.b) hx 7
      have hval : ((5 / 2 : ℝ) * HP.b) ^ 7 / (Nat.factorial 7 : ℝ) =
          (78125 / 645120 : ℝ) * HP.b ^ 7 := by
        simp only [Nat.factorial]; ring
      rw [hval] at hterm
      have hge : HP.b ^ 7 ≤ 9 * Real.exp ((5 / 2 : ℝ) * HP.b) := by
        have h9 : 9 * ((78125 / 645120 : ℝ) * HP.b ^ 7) ≤ 9 * Real.exp ((5 / 2 : ℝ) * HP.b) :=
          mul_le_mul_of_nonneg_left hterm (by norm_num)
        have hcoeff : HP.b ^ 7 ≤ 9 * ((78125 / 645120 : ℝ) * HP.b ^ 7) := by
          have hb7_nn : 0 ≤ HP.b ^ 7 := by positivity
          exact le_of_le_of_eq (le_mul_of_one_le_left hb7_nn (by norm_num : (1 : ℝ) ≤ 9 * (78125 / 645120))) (by ring)
        exact hcoeff.trans h9
      rw [show -(5 / 2 : ℝ) * HP.b = -((5 / 2 : ℝ) * HP.b) by ring, Real.exp_neg,
        ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      exact hge
    have hinv2 : 1 ≤ 1 / cs.lam ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hlam_pos)).mpr
        (by have := mul_le_mul hlam hlam hlam_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 160); linarith)
    calc 10 * (15 : ℝ) ^ 2 * (2 * (HP.m : ℝ)) * (300 * (HP.m : ℝ)) ^ 2 *
            Real.exp (-(5 / 2 : ℝ) * HP.b)
        = 405000000 * (HP.m : ℝ) ^ 3 * Real.exp (-(5 / 2 : ℝ) * HP.b) := by ring
      _ ≤ 405000000 * HP.b ^ 9 * Real.exp (-(5 / 2 : ℝ) * HP.b) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hm3 (by norm_num)) (Real.exp_pos _).le
      _ = 405000000 * (HP.b ^ 7 * Real.exp (-(5 / 2 : ℝ) * HP.b)) * HP.b ^ 2 := by ring
      _ ≤ 405000000 * 9 * HP.b ^ 2 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hb7 (by norm_num)) (sq_nonneg _)
      _ = 3645000000 * HP.b ^ 2 := by ring
      _ ≤ (10 : ℝ) ^ 13 / cs.lam ^ 2 * HP.b ^ 2 := by
          rw [show (10 : ℝ) ^ 13 / cs.lam ^ 2 * HP.b ^ 2 =
            (10 : ℝ) ^ 13 * (HP.b ^ 2 / cs.lam ^ 2) by ring]
          have : HP.b ^ 2 ≤ HP.b ^ 2 / cs.lam ^ 2 := by
            simpa [div_eq_mul_inv, mul_comm] using
              mul_le_mul_of_nonneg_right hinv2 (sq_nonneg HP.b)
          nlinarith [sq_nonneg HP.b]
  have hnn : 0 ≤ HP.b ^ 2 / cs.lam ^ 2 := by positivity
  rw [show (10 : ℝ) ^ 16 / cs.lam ^ 2 * HP.b ^ 2 = (10 : ℝ) ^ 16 * (HP.b ^ 2 / cs.lam ^ 2) by ring]
  rw [show 3 * (10 : ℝ) ^ 14 / cs.lam ^ 2 * HP.b ^ 2 =
        3 * (10 : ℝ) ^ 14 * (HP.b ^ 2 / cs.lam ^ 2) by ring] at ht1
  rw [show (10 : ℝ) ^ 15 / cs.lam ^ 2 * HP.b ^ 2 =
        (10 : ℝ) ^ 15 * (HP.b ^ 2 / cs.lam ^ 2) by ring] at ht2
  rw [show (10 : ℝ) ^ 13 / cs.lam ^ 2 * HP.b ^ 2 =
        (10 : ℝ) ^ 13 * (HP.b ^ 2 / cs.lam ^ 2) by ring] at ht3
  linarith

/-- `costtwo_L` specialized to a protocol satisfying `P.CountLE HP.m HP.ℓ`. -/
theorem costtwo_L_countLE {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let rf (r : SampleSeq P.L des) := recFinal P des (LC.boxA2 S p 0 H Y θ) VB ψ r
    ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ ω, ‖(Ji ℛ des P.pattern HP.a t r .ref *ᵥ
          (LtSample P R oL rL hoL hrL des HP.a M t r *ᵥ
            (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2 ≤
      (10 : ℝ) ^ 16 / cs.lam ^ 2 * HP.b ^ 2 := by
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le
    omega
  exact costtwo_L P oL rL hoL hrL des HP hL hlam S hp H Y θ VB hB ψ hψ hM hM_norm

private def cutEnv' {L : ℕ} {Lab : Type} (t : ℕ) (κ : TC.Env L Lab) : TC.Env L Lab :=
  fun i => if i.1 < t then κ i else none

private theorem cutEnv'_apply {L : ℕ} {Lab : Type} (t : ℕ) (κ : TC.Env L Lab) (i : Fin L) :
    cutEnv' t κ i = if i.1 < t then κ i else none := rfl

open Classical in
private def SuppLT' {R : Type} {L : ℕ} {Lab : Type} (t : ℕ)
    (X : CMatrix (R × TC.Env L Lab)) : Prop :=
  ∀ r' r κ' κ, X (r', κ') (r, κ) =
    if ∀ i : Fin L, t ≤ i.1 → κ' i = κ i then X (r', cutEnv' t κ') (r, cutEnv' t κ) else 0

open Classical in
private theorem SuppLT'.smul {R : Type} {L : ℕ} {Lab : Type} {t : ℕ}
    {X : CMatrix (R × TC.Env L Lab)} (hX : SuppLT' t X) (c : ℂ) :
    SuppLT' t (c • X) := fun r' r κ' κ => by
  simp only [Matrix.smul_apply, smul_eq_mul, hX r' r κ' κ]; split_ifs <;> simp

open Classical in
private theorem SuppLT'.sum {ι R : Type} {L : ℕ} {Lab : Type} {t : ℕ} (s : Finset ι)
    {X : ι → CMatrix (R × TC.Env L Lab)} (hX : ∀ i ∈ s, SuppLT' t (X i)) :
    SuppLT' t (∑ i ∈ s, X i) := fun r' r κ' κ => by
  simp only [Matrix.sum_apply]
  split_ifs with h
  · exact Finset.sum_congr rfl fun i hi => by rw [hX i hi r' r κ' κ, if_pos h]
  · exact Finset.sum_eq_zero fun i hi => by rw [hX i hi r' r κ' κ, if_neg h]

open Classical in
private theorem SuppLT'.mul {R : Type} [Fintype R] {L : ℕ} {Lab : Type} [Fintype Lab]
    [DecidableEq Lab] {t : ℕ} {X Y : CMatrix (R × TC.Env L Lab)}
    (hX : SuppLT' t X) (hY : SuppLT' t Y) :
    SuppLT' t (X * Y) := fun r' r κ' κ => by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : ∀ i : Fin L, t ≤ i.1 → κ' i = κ i
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun r'' _ => ?_
    let S₁ := Finset.univ.filter fun κ'' : TC.Env L Lab => ∀ i : Fin L, t ≤ i.1 → κ'' i = κ i
    let S₂ := Finset.univ.filter fun κ'' : TC.Env L Lab => ∀ i : Fin L, t ≤ i.1 → κ'' i = none
    have h1 : ∑ κ'' : TC.Env L Lab, X (r', κ') (r'', κ'') * Y (r'', κ'') (r, κ) =
        ∑ κ'' ∈ S₁, X (r', cutEnv' t κ') (r'', cutEnv' t κ'') *
          Y (r'', cutEnv' t κ'') (r, cutEnv' t κ) := by
      rw [← Finset.sum_subset (Finset.subset_univ S₁)]
      · refine Finset.sum_congr rfl fun κ'' hκ'' => ?_
        have hκ := (Finset.mem_filter.mp hκ'').2
        rw [hX r' r'' κ' κ'', if_pos fun i hi => (h i hi).trans (hκ i hi).symm,
          hY r'' r κ'' κ, if_pos hκ]
      · intro κ'' _ hnot
        have : ¬ ∀ i : Fin L, t ≤ i.1 → κ'' i = κ i := fun ha =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
        rw [hY r'' r κ'' κ, if_neg this, mul_zero]
    have h2 : ∑ κ'' : TC.Env L Lab,
          X (r', cutEnv' t κ') (r'', κ'') * Y (r'', κ'') (r, cutEnv' t κ) =
        ∑ κ'' ∈ S₂, X (r', cutEnv' t κ') (r'', cutEnv' t κ'') *
          Y (r'', cutEnv' t κ'') (r, cutEnv' t κ) := by
      rw [← Finset.sum_subset (Finset.subset_univ S₂)]
      · refine Finset.sum_congr rfl fun κ'' hκ'' => ?_
        have hκ := (Finset.mem_filter.mp hκ'').2
        have hc : ∀ i : Fin L, t ≤ i.1 → cutEnv' t κ' i = κ'' i := fun i hi => by
          rw [cutEnv'_apply, if_neg (not_lt.mpr hi), hκ i hi]
        have hc2 : ∀ i : Fin L, t ≤ i.1 → κ'' i = cutEnv' t κ i := fun i hi => by
          rw [cutEnv'_apply, if_neg (not_lt.mpr hi), hκ i hi]
        have hid1 : cutEnv' t (cutEnv' t κ') = cutEnv' t κ' := funext fun i => by
          simp only [cutEnv'_apply]; split_ifs <;> rfl
        have hid2 : cutEnv' t (cutEnv' t κ) = cutEnv' t κ := funext fun i => by
          simp only [cutEnv'_apply]; split_ifs <;> rfl
        rw [hX r' r'' (cutEnv' t κ') κ'', if_pos hc, hid1,
          hY r'' r κ'' (cutEnv' t κ), if_pos hc2, hid2]
      · intro κ'' _ hnot
        have : ¬ ∀ i : Fin L, t ≤ i.1 → κ'' i = cutEnv' t κ i := fun ha =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
            simpa [cutEnv'_apply, not_lt.mpr hi] using ha i hi⟩)
        rw [hY r'' r κ'' (cutEnv' t κ), if_neg this, mul_zero]
    rw [h1, h2]
    refine Finset.sum_nbij' (fun η i => if i.1 < t then η i else none)
      (fun η i => if i.1 < t then η i else κ i) ?_ ?_ ?_ ?_ ?_
    · intro η _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [not_lt.mpr hi]⟩
    · intro η _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [not_lt.mpr hi]⟩
    · intro η hη; funext i; by_cases hi : i.1 < t
      · simp [hi]
      · simp [hi, (Finset.mem_filter.mp hη).2 i (Nat.le_of_not_lt hi)]
    · intro η hη; funext i; by_cases hi : i.1 < t
      · simp [hi]
      · simp [hi, (Finset.mem_filter.mp hη).2 i (Nat.le_of_not_lt hi)]
    · intro η _
      have heq : cutEnv' t (fun i : Fin L => if i.1 < t then η i else none) = cutEnv' t η :=
        funext fun i => by simp only [cutEnv'_apply]; split_ifs <;> rfl
      rw [heq]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun r'' _ => Finset.sum_eq_zero fun κ'' _ => ?_
    push_neg at h; obtain ⟨i, hi, hne⟩ := h
    by_cases h1 : κ' i = κ'' i
    · have h2 : ¬ ∀ j : Fin L, t ≤ j.1 → κ'' j = κ j := fun ha => hne (h1.trans (ha i hi))
      rw [hY r'' r κ'' κ, if_neg h2, mul_zero]
    · have h2 : ¬ ∀ j : Fin L, t ≤ j.1 → κ' j = κ'' j := fun ha => h1 (ha i hi)
      rw [hX r' r'' κ' κ'', if_neg h2, zero_mul]

private def liftRun' {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) : CMatrix (LC.Omega P R LA LB) :=
  (1 : CMatrix (Fin D × P.Mem)) ⊗ₖ X

private def lift' {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) : CMatrix (LC.OmegaOut P R LA LB) :=
  (1 : CMatrix (Out × P.Junk)) ⊗ₖ X

private theorem liftRun'_apply {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) (ω' ω : LC.Omega P R LA LB) :
    liftRun' P X ω' ω = if ω'.1 = ω.1 then X ω'.2 ω.2 else 0 := by
  simp [liftRun', Matrix.kroneckerMap_apply, Matrix.one_apply]

private theorem lift'_apply {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) (ω' ω : LC.OmegaOut P R LA LB) :
    lift' P X ω' ω = if ω'.1 = ω.1 then X ω'.2 ω.2 else 0 := by
  simp [lift', Matrix.kroneckerMap_apply, Matrix.one_apply]

private theorem liftRun'_smul {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    (c : ℂ) (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRun' P (c • X) = c • liftRun' P X := by
  ext ω' ω; simp [liftRun'_apply]

private theorem lift'_smul {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    (c : ℂ) (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    lift' P (c • X) = c • lift' P X := by
  ext ω' ω; simp [lift'_apply]

private theorem liftRun'_sum {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    {α : Type} (s : Finset α) (X : α → CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRun' P (∑ i ∈ s, X i) = ∑ i ∈ s, liftRun' P (X i) := by
  ext ω' ω; simp only [liftRun'_apply, Matrix.sum_apply]; split_ifs <;> simp

private theorem lift'_sum {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    {α : Type} (s : Finset α) (X : α → CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    lift' P (∑ i ∈ s, X i) = ∑ i ∈ s, lift' P (X i) := by
  ext ω' ω; simp only [lift'_apply, Matrix.sum_apply]; split_ifs <;> simp

private theorem liftRun'_mul {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    [Fintype R] [Fintype LA] [Fintype LB]
    (X Y : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRun' P (X * Y) = liftRun' P X * liftRun' P Y := by
  simp only [liftRun', ← Matrix.mul_kronecker_mul, Matrix.one_mul]

private theorem lift'_mul {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    [Fintype R] [Fintype LA] [Fintype LB]
    (X Y : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    lift' P (X * Y) = lift' P X * lift' P Y := by
  simp only [lift', ← Matrix.mul_kronecker_mul, Matrix.one_mul]

private theorem midOp_mul_liftRun' {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (j : Fin P.L) (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    LC.midOp P R LA LB j * liftRun' P X = liftRun' P X * LC.midOp P R LA LB j := by
  simp only [LC.midOp, liftRun', ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

private theorem postOp_mul_liftRun' {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    LC.postOp P R LA LB * liftRun' P X = lift' P X * LC.postOp P R LA LB := by
  simp only [LC.postOp, liftRun', lift', ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

open Classical in
private theorem liftRun'_mul_slotOp {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    {t : ℕ} {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hX : SuppLT' t X)
    {j : Fin P.L} (hj : t ≤ j.1) :
    liftRun' P X * LC.slotOp P R VA VB j = LC.slotOp P R VA VB j * liftRun' P X := by
  ext ⟨⟨x', m'⟩, r', κ'⟩ ⟨⟨x, m⟩, r, κ⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, liftRun'_apply, LC.slotOp_apply]
  have hLHS :
      ∑ x'' : Fin D, ∑ m'' : P.Mem, ∑ r'' : R, ∑ κ'' : TC.Env P.L (LA ⊕ LB),
        (if (x', m') = (x'', m'') then X (r', κ') (r'', κ'') else 0) *
        (if m'' = m ∧ r'' = r ∧ Function.update κ'' j none = κ then
          (κ'' j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x'' x
        else 0) =
      if m' = m ∧ κ j = none ∧ (∀ i : Fin P.L, t ≤ i.1 → i ≠ j → κ' i = κ i) then
        (κ' j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' x *
          X (r', cutEnv' t κ') (r, cutEnv' t κ)
      else 0 := by
    rw [Finset.sum_eq_single x', Finset.sum_eq_single m', Finset.sum_eq_single r,
      Finset.sum_eq_single (Function.update κ j (κ' j))]
    · simp only [↓reduceIte, true_and, Function.update_self, Function.update_idem]
      by_cases hcond : m' = m ∧ κ j = none ∧ (∀ i : Fin P.L, t ≤ i.1 → i ≠ j → κ' i = κ i)
      · rcases hcond with ⟨hm, hkj, hagree⟩
        have hupd : Function.update κ j none = κ := by rw [← hkj, Function.update_eq_self]
        have hagr : ∀ i : Fin P.L, t ≤ i.1 → κ' i = Function.update κ j (κ' j) i := fun i hi => by
          by_cases hij : i = j
          · subst i; simp
          · rw [Function.update_of_ne hij]; exact hagree i hi hij
        have hcut : cutEnv' t (Function.update κ j (κ' j)) = cutEnv' t κ := funext fun i => by
          simp only [cutEnv'_apply]; split_ifs with hi
          · rw [Function.update_of_ne (fun h => by subst i; omega)]
          · rfl
        rw [if_pos ⟨hm, hupd⟩, if_pos ⟨hm, hkj, hagree⟩, hX, if_pos hagr, hcut]
        cases hkj' : κ' j <;> simp [mul_comm]
      · rw [if_neg hcond]
        by_cases h1 : m' = m ∧ Function.update κ j none = κ
        · have hkj : κ j = none := by
            have := congrFun h1.2 j; simpa using this.symm
          have hna : ¬ ∀ i : Fin P.L, t ≤ i.1 → i ≠ j → κ' i = κ i := fun ha =>
            hcond ⟨h1.1, hkj, ha⟩
          rw [if_pos h1, hX, if_neg, zero_mul]
          intro ha; apply hna; intro i hi hij
          simpa [Function.update_of_ne hij] using ha i hi
        · rw [if_neg h1, mul_zero]
    · intro κ'' _ hne
      by_cases h2 : Function.update κ'' j none = κ
      · by_cases h1 : ∀ i : Fin P.L, t ≤ i.1 → κ' i = κ'' i
        · exfalso; apply hne; funext i
          by_cases hij : i = j
          · subst i; simp [h1 j hj]
          · have := congrFun h2 i; simpa [Function.update_of_ne hij] using this
        · rw [hX, if_neg h1, ite_self, zero_mul]
      · simp [h2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro r'' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro m'' _ hne; exact Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro x'' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hRHS :
      ∑ x'' : Fin D, ∑ m'' : P.Mem, ∑ r'' : R, ∑ κ'' : TC.Env P.L (LA ⊕ LB),
        (if m' = m'' ∧ r' = r'' ∧ Function.update κ' j none = κ'' then
          (κ' j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' x''
        else 0) *
        (if (x'', m'') = (x, m) then X (r'', κ'') (r, κ) else 0) =
      if m' = m ∧ κ j = none ∧ (∀ i : Fin P.L, t ≤ i.1 → i ≠ j → κ' i = κ i) then
        (κ' j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' x *
          X (r', cutEnv' t κ') (r, cutEnv' t κ)
      else 0 := by
    rw [Finset.sum_eq_single x, Finset.sum_eq_single m, Finset.sum_eq_single r',
      Finset.sum_eq_single (Function.update κ' j none)]
    · simp only [↓reduceIte, and_true, mul_ite, mul_zero]
      by_cases hcond : m' = m ∧ κ j = none ∧ (∀ i : Fin P.L, t ≤ i.1 → i ≠ j → κ' i = κ i)
      · rcases hcond with ⟨hm, hkj, hagree⟩
        have hagr : ∀ i : Fin P.L, t ≤ i.1 → Function.update κ' j none i = κ i := fun i hi => by
          by_cases hij : i = j
          · subst i; simp [hkj]
          · rw [Function.update_of_ne hij]; exact hagree i hi hij
        have hcut : cutEnv' t (Function.update κ' j none) = cutEnv' t κ' := funext fun i => by
          simp only [cutEnv'_apply]; split_ifs with hi
          · rw [Function.update_of_ne (fun h => by subst i; omega)]
          · rfl
        rw [if_pos hm, if_pos ⟨hm, hkj, hagree⟩, hX, if_pos hagr, hcut]
        cases hkj' : κ' j <;> simp
      · rw [if_neg hcond]
        by_cases h1 : m' = m
        · rw [if_pos h1, hX, if_neg]
          · exact mul_zero _
          · intro ha; apply hcond
            exact ⟨h1, by simpa using (ha j hj).symm, fun i hi hij => by
              simpa [Function.update_of_ne hij] using ha i hi⟩
        · rw [if_neg h1, zero_mul]
    · intro κ'' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro r'' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro m'' _ hne; exact Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro x'' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hLHS, hRHS]

private def BlankFrom' {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (m : ℕ) (v : LC.Omega P R LA LB → ℂ) : Prop :=
  ∀ j : Fin P.L, m ≤ j.1 → LC.blankProj P R LA LB j *ᵥ v = v

private theorem BlankFrom'.mono {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    {m m' : ℕ} {v : LC.Omega P R LA LB → ℂ} (hv : BlankFrom' P m v) (h : m ≤ m') :
    BlankFrom' P m' v := fun j hj => hv j (h.trans hj)

private theorem BlankFrom'.midOp_mulVec {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    {m : ℕ} {v : LC.Omega P R LA LB → ℂ} (hv : BlankFrom' P m v) (i : Fin P.L) :
    BlankFrom' P m (LC.midOp P R LA LB i *ᵥ v) := fun j hj => by
  have hcomm : LC.blankProj P R LA LB j * LC.midOp P R LA LB i =
      LC.midOp P R LA LB i * LC.blankProj P R LA LB j := by
    have hb : LC.blankProj P R LA LB j =
        (1 : CMatrix (Fin D × P.Mem)) ⊗ₖ
          Matrix.diagonal fun p : R × TC.Env P.L (LA ⊕ LB) => if p.2 j = none then 1 else 0 := by
      ext ⟨x', r', κ'⟩ ⟨x, r, κ⟩
      simp only [LC.blankProj, Matrix.diagonal_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases hx : x' = x <;> by_cases hr : r' = r <;> by_cases hk : κ' = κ <;>
        simp [hx, hr, hk]
    rw [hb, LC.midOp, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hv j hj]

private def regOpEnv {L : ℕ} {Lab : Type} [DecidableEq Lab] (j : Fin L) (M : CMatrix (Option Lab)) :
    CMatrix (TC.Env L Lab) :=
  Matrix.of fun κ' κ =>
    if Function.update κ' j none = Function.update κ j none then M (κ' j) (κ j) else 0

private def liftEnvReg {R : Type} [DecidableEq R] {L : ℕ} {Lab : Type} [DecidableEq Lab]
    (j : Fin L) (M : CMatrix (Option Lab)) : CMatrix (R × TC.Env L Lab) :=
  (1 : CMatrix R) ⊗ₖ regOpEnv j M

private theorem liftRun_liftEnvReg {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [DecidableEq R]
    {LA LB : Type} [DecidableEq LA] [DecidableEq LB]
    (j : Fin P.L) (M : CMatrix (Option (LA ⊕ LB))) :
    liftRun' P (liftEnvReg (R := R) j M) = envRegOp (X := Fin D × P.Mem) (R := R) j M := by
  ext ⟨x', r', κ'⟩ ⟨x, r, κ⟩
  simp only [liftRun'_apply, liftEnvReg, Matrix.kroneckerMap_apply, Matrix.one_apply,
    regOpEnv, Matrix.of_apply, envRegOp_apply]
  by_cases hx : x' = x <;> by_cases hr : r' = r <;> by_cases hk :
      Function.update κ' j none = Function.update κ j none <;> simp [hx, hr, hk]

private theorem lift_liftEnvReg {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [DecidableEq R]
    {LA LB : Type} [DecidableEq LA] [DecidableEq LB]
    (j : Fin P.L) (M : CMatrix (Option (LA ⊕ LB))) :
    lift' P (liftEnvReg (R := R) j M) = envRegOp (X := Out × P.Junk) (R := R) j M := by
  ext ⟨x', r', κ'⟩ ⟨x, r, κ⟩
  simp only [lift'_apply, liftEnvReg, Matrix.kroneckerMap_apply, Matrix.one_apply,
    regOpEnv, Matrix.of_apply, envRegOp_apply]
  by_cases hx : x' = x <;> by_cases hr : r' = r <;> by_cases hk :
      Function.update κ' j none = Function.update κ j none <;> simp [hx, hr, hk]

open Classical in
private theorem suppLT_liftEnvReg {R : Type} [DecidableEq R] {L : ℕ} {Lab : Type}
    [DecidableEq Lab] {t : ℕ} {j : Fin L} (hj : j.1 < t) (M : CMatrix (Option Lab)) :
    SuppLT' t (liftEnvReg (R := R) j M) := by
  intro r' r κ' κ
  simp only [liftEnvReg, Matrix.kroneckerMap_apply, Matrix.one_apply, regOpEnv, Matrix.of_apply]
  have hcut_j : ∀ η : TC.Env L Lab, cutEnv' t η j = η j := fun η => by
    simp [cutEnv'_apply, hj]
  by_cases htail : ∀ i : Fin L, t ≤ i.1 → κ' i = κ i
  · rw [if_pos htail, hcut_j, hcut_j]
    have hiff : Function.update κ' j none = Function.update κ j none ↔
        Function.update (cutEnv' t κ') j none = Function.update (cutEnv' t κ) j none := by
      constructor
      · intro he; funext i
        by_cases hij : i = j
        · subst hij; simp
        · by_cases hi : i.1 < t
          · have := congrFun he i; simpa [Function.update_of_ne hij, cutEnv'_apply, hi] using this
          · simp [Function.update_of_ne hij, cutEnv'_apply, hi]
      · intro he; funext i
        by_cases hij : i = j
        · subst hij; simp
        · by_cases hi : i.1 < t
          · have := congrFun he i; simpa [Function.update_of_ne hij, cutEnv'_apply, hi] using this
          · simpa [Function.update_of_ne hij] using htail i (Nat.le_of_not_lt hi)
    by_cases he : Function.update κ' j none = Function.update κ j none
    · rw [if_pos he, if_pos (hiff.mp he)]
    · rw [if_neg he, if_neg (mt hiff.mpr he)]
  · rw [if_neg htail]
    by_cases hr : r' = r
    · rw [if_pos hr, one_mul, if_neg]
      intro he
      exact htail fun i hi => by
        have hij : i ≠ j := fun h => by subst h; omega
        simpa [Function.update_of_ne hij] using congrFun he i
    · rw [if_neg hr, zero_mul]

private theorem suppLT_refOp {R : Type} [Fintype R] [DecidableEq R] {L k : ℕ} {Lab : Type}
    [DecidableEq Lab] (rL : TC.Lens R (TC.Dat k)) (t : ℕ) (A : CMatrix (TC.Dat k)) :
    SuppLT' t (rL.op A ⊗ₖ (1 : CMatrix (TC.Env L Lab))) := by
  intro r' r κ' κ
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hκ : κ' = κ
  · subst hκ; simp
  · by_cases ht : ∀ i : Fin L, t ≤ i.1 → κ' i = κ i
    · have hcut : cutEnv' t κ' ≠ cutEnv' t κ := fun hc => hκ <| funext fun i => by
        by_cases hi : i.1 < t
        · have := congrFun hc i; simpa [cutEnv'_apply, hi] using this
        · exact ht i (Nat.le_of_not_lt hi)
      simp [hκ, ht, hcut]
    · simp [hκ, ht]

private theorem liftRun_refOp {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {k : ℕ} (oL : TC.Lens (Fin D × P.Mem) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (A : CMatrix (TC.Dat k)) :
    liftRun' P (rL.op A ⊗ₖ (1 : CMatrix (TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) =
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 .ref A := by
  ext ⟨x', r', κ'⟩ ⟨x, r, κ⟩
  simp only [liftRun'_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    TC.Regs.op1_apply, TC.Lens.op_apply]
  unfold TC.Lens.link
  simp only [TC.Regs.cfg_get_ref, TC.Regs.cfg_set_ref]
  by_cases hx : x' = x <;> by_cases hk : κ' = κ
  · subst hx; subst hk
    simp only [↓reduceIte, mul_one]
    cases h1 : rL.get r' <;> cases h2 : rL.get r <;> simp [h1, h2]
  · simp [hx, hk, Prod.mk.injEq]; cases rL.get r' <;> cases rL.get r <;> rfl
  · simp [hx, hk, Prod.mk.injEq]; cases rL.get r' <;> cases rL.get r <;> rfl
  · simp [hx, hk, Prod.mk.injEq]; cases rL.get r' <;> cases rL.get r <;> rfl

private theorem lift_refOp {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {k : ℕ} (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (A : CMatrix (TC.Dat k)) :
    lift' P (rL.op A ⊗ₖ (1 : CMatrix (TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) =
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 .ref A := by
  ext ⟨x', r', κ'⟩ ⟨x, r, κ⟩
  simp only [lift'_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    TC.Regs.op1_apply, TC.Lens.op_apply]
  unfold TC.Lens.link
  simp only [TC.Regs.cfg_get_ref, TC.Regs.cfg_set_ref]
  by_cases hx : x' = x <;> by_cases hk : κ' = κ
  · subst hx; subst hk
    simp only [↓reduceIte, mul_one]
    cases h1 : rL.get r' <;> cases h2 : rL.get r <;> simp [h1, h2]
  · simp [hx, hk, Prod.mk.injEq]; cases rL.get r' <;> cases rL.get r <;> rfl
  · simp [hx, hk, Prod.mk.injEq]; cases rL.get r' <;> cases rL.get r <;> rfl
  · simp [hx, hk, Prod.mk.injEq]; cases rL.get r' <;> cases rL.get r <;> rfl

open Classical in
private theorem suppLT_liftRun_commute_envRegOp {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    {t : ℕ} {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hX : SuppLT' t X)
    {j : Fin P.L} (hj : t ≤ j.1) (M : CMatrix (Option (LA ⊕ LB))) :
    liftRun' P X * envRegOp (X := Fin D × P.Mem) (R := R) j M =
      envRegOp (X := Fin D × P.Mem) (R := R) j M * liftRun' P X := by
  rw [← liftRun_liftEnvReg P j M, ← liftRun'_mul, ← liftRun'_mul]
  congr 1; ext ⟨r', κ'⟩ ⟨r, κ⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, liftEnvReg, Matrix.kroneckerMap_apply,
    Matrix.one_apply, regOpEnv, Matrix.of_apply]
  rw [Finset.sum_eq_single r, Finset.sum_eq_single r']
  · simp only [↓reduceIte, mul_one, one_mul]
    rw [Finset.sum_eq_single (Function.update κ j (κ' j)),
        Finset.sum_eq_single (Function.update κ' j (κ j))]
    · simp only [Function.update_idem, Function.update_self, ↓reduceIte]
      rw [hX r' r κ' (Function.update κ j (κ' j)), hX r' r (Function.update κ' j (κ j)) κ]
      have hc1 : (∀ i : Fin P.L, t ≤ i.1 → κ' i = Function.update κ j (κ' j) i) ↔
          (∀ i : Fin P.L, t ≤ i.1 → Function.update κ' j (κ j) i = κ i) :=
        forall_congr' fun i => imp_congr_right fun _ => by
          by_cases hij : i = j
          · subst hij; simp
          · simp only [Function.update_of_ne hij]
      have hcut1 : cutEnv' t (Function.update κ j (κ' j)) = cutEnv' t κ := by
        funext i; simp only [cutEnv'_apply]; split_ifs with hi
        · have : i ≠ j := fun h => by subst h; omega
          rw [Function.update_of_ne this]
        · rfl
      have hcut2 : cutEnv' t (Function.update κ' j (κ j)) = cutEnv' t κ' := by
        funext i; simp only [cutEnv'_apply]; split_ifs with hi
        · have : i ≠ j := fun h => by subst h; omega
          rw [Function.update_of_ne this]
        · rfl
      simp only [hc1, hcut1, hcut2, mul_comm]
    · intro κ'' _ hne
      by_cases hupd : Function.update κ' j none = Function.update κ'' j none
      · have hκ''eq : κ'' = Function.update κ' j (κ'' j) := by
          funext i; by_cases hij : i = j
          · subst hij; simp
          · have := congrFun hupd i; simpa [Function.update_of_ne hij] using this.symm
        have hjne : κ'' j ≠ κ j := fun he => hne (by rw [hκ''eq, he])
        have hzero : X (r', κ'') (r, κ) = 0 := by
          rw [hX r' r κ'' κ, if_neg]
          intro h; exact hjne (h j hj)
        rw [hzero, mul_zero]
      · rw [if_neg hupd, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro κ'' _ hne
      by_cases hupd : Function.update κ'' j none = Function.update κ j none
      · have hκ''eq : κ'' = Function.update κ j (κ'' j) := by
          funext i; by_cases hij : i = j
          · subst hij; simp
          · have := congrFun hupd i; simpa [Function.update_of_ne hij] using this
        have hjne : κ'' j ≠ κ' j := fun he => hne (by rw [hκ''eq, he])
        have hzero : X (r', κ') (r, κ'') = 0 := by
          rw [hX r' r κ' κ'', if_neg]
          intro h; exact hjne (h j hj).symm
        rw [hzero, zero_mul]
      · rw [if_neg hupd, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r'' _ hr''; exact Finset.sum_eq_zero fun _ _ => by simp [hr''.symm]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro r'' _ hr''; exact Finset.sum_eq_zero fun _ _ => by simp [hr'']
  · intro h; exact absurd (Finset.mem_univ _) h

open Classical in
private theorem BlankFrom'.liftRun_mulVec {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    {t : ℕ} {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hX : SuppLT' t X)
    {v : LC.Omega P R LA LB → ℂ} (hv : BlankFrom' P t v) :
    BlankFrom' P t (liftRun' P X *ᵥ v) := fun j hj => by
  have hb : LC.blankProj P R LA LB j =
      envRegOp (X := Fin D × P.Mem) (R := R) j (Matrix.diagonal fun c => if c = none then 1 else 0) := by
    ext ⟨x', r', κ'⟩ ⟨x, r, κ⟩
    simp only [LC.blankProj, envRegOp_apply, Matrix.diagonal_apply]
    by_cases he : x' = x ∧ r' = r ∧ Function.update κ' j none = Function.update κ j none
    · rw [if_pos he]
      by_cases hj' : κ' j = κ j
      · rcases he with ⟨h1, h2, h3⟩
        have hκ : κ' = κ := funext fun i => by
          by_cases hij : i = j
          · subst hij; exact hj'
          · have := congrFun h3 i; simpa [Function.update_of_ne hij] using this
        subst h1 h2 hκ; simp
      · have hne : ((x', r', κ') : LC.Omega P R LA LB) ≠ (x, r, κ) := fun h =>
          hj' (congrFun (congrArg (fun ω : LC.Omega P R LA LB => ω.2.2) h) j)
        simp [hne, hj']
    · rw [if_neg he]
      have hne : ((x', r', κ') : LC.Omega P R LA LB) ≠ (x, r, κ) := fun h => by
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        rcases Prod.mk.inj h2 with ⟨h3, h4⟩
        exact he ⟨h1, h3, congrArg (fun f => Function.update f j none) h4⟩
      simp [hne]
  rw [hb, Matrix.mulVec_mulVec, ← suppLT_liftRun_commute_envRegOp P hX hj,
    ← Matrix.mulVec_mulVec, ← hb, hv j hj]

private def tailRun {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (r : SampleSeq P.L des) :
    (m : ℕ) → (LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) →
      LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ
  | m, v =>
      if h : m < P.L then
        tailRun P R des VA VB r (m + 1)
          (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨m, h⟩ *ᵥ
            (devSlot P R (sampleDevice P.L des) VA VB r ⟨m, h⟩ *ᵥ v))
      else LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ v
termination_by m _ => P.L - m

private theorem finalWith_eq_tailRun {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (ψ : In × R → ℂ) (r : SampleSeq P.L des) :
    ∀ m : ℕ, m ≤ P.L →
      LC.finalWith P (devSlot P R (sampleDevice P.L des) VA VB r) ψ =
        tailRun P R des VA VB r m (LC.historyWith P (devSlot P R (sampleDevice P.L des) VA VB r) ψ m)
  | m, hm => by
      unfold tailRun
      by_cases h : m < P.L
      · rw [dif_pos h, ← LC.historyWith_succ P _ ψ h]
        exact finalWith_eq_tailRun P R des VA VB ψ r (m + 1) h
      · rw [dif_neg h]
        have heq : m = P.L := Nat.le_antisymm hm (Nat.le_of_not_lt h)
        rw [heq]; rfl
termination_by m _ => P.L - m

private theorem tailRun_liftRun_mulVec {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (r : SampleSeq P.L des)
    {t : ℕ} {X : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))} (hX : SuppLT' t X) :
    ∀ m : ℕ, t ≤ m → ∀ v : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ,
      tailRun P R des VA VB r m (liftRun' P X *ᵥ v) =
        lift' P X *ᵥ tailRun P R des VA VB r m v
  | m, hm, v => by
      unfold tailRun
      by_cases h : m < P.L
      · rw [dif_pos h, dif_pos h]
        have hstep : LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨m, h⟩ *ᵥ
            (devSlot P R (sampleDevice P.L des) VA VB r ⟨m, h⟩ *ᵥ (liftRun' P X *ᵥ v)) =
            liftRun' P X *ᵥ
              (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨m, h⟩ *ᵥ
                (devSlot P R (sampleDevice P.L des) VA VB r ⟨m, h⟩ *ᵥ v)) := by
          simp only [devSlot, sampleDevice, Matrix.mulVec_mulVec]
          congr 1
          calc LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨m, h⟩ *
                (envRegOp (X := Fin D × P.Mem) (R := R) ⟨m, h⟩ (regKraus des (r ⟨m, h⟩)) *
                  LC.slotOp P R VA VB ⟨m, h⟩ * liftRun' P X)
              = LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨m, h⟩ *
                  (envRegOp (X := Fin D × P.Mem) (R := R) ⟨m, h⟩ (regKraus des (r ⟨m, h⟩)) *
                    (LC.slotOp P R VA VB ⟨m, h⟩ * liftRun' P X)) := by simp only [Matrix.mul_assoc]
            _ = LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨m, h⟩ *
                  (envRegOp (X := Fin D × P.Mem) (R := R) ⟨m, h⟩ (regKraus des (r ⟨m, h⟩)) *
                    (liftRun' P X * LC.slotOp P R VA VB ⟨m, h⟩)) := by
                rw [← liftRun'_mul_slotOp P VA VB hX (show t ≤ (⟨m, h⟩ : Fin P.L).1 from hm)]
            _ = LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨m, h⟩ *
                  (liftRun' P X *
                    (envRegOp (X := Fin D × P.Mem) (R := R) ⟨m, h⟩ (regKraus des (r ⟨m, h⟩)) *
                      LC.slotOp P R VA VB ⟨m, h⟩)) := by
                rw [← Matrix.mul_assoc (envRegOp _ _),
                  ← suppLT_liftRun_commute_envRegOp P hX (show t ≤ (⟨m, h⟩ : Fin P.L).1 from hm),
                  Matrix.mul_assoc]
            _ = liftRun' P X *
                  (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨m, h⟩ *
                    (envRegOp (X := Fin D × P.Mem) (R := R) ⟨m, h⟩ (regKraus des (r ⟨m, h⟩)) *
                      LC.slotOp P R VA VB ⟨m, h⟩)) := by
                rw [← Matrix.mul_assoc (LC.midOp _ _ _ _ _), midOp_mul_liftRun']
                simp only [Matrix.mul_assoc]
        rw [hstep]
        exact tailRun_liftRun_mulVec P R des VA VB r hX (m + 1) (Nat.le_succ_of_le hm) _
      · rw [dif_neg h, dif_neg h, Matrix.mulVec_mulVec, postOp_mul_liftRun', ← Matrix.mulVec_mulVec]
termination_by m _ _ => P.L - m

private theorem blankFrom_envRegOp_slotOp {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    {j : Fin P.L} {v : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hv : BlankFrom' P (j.1 + 1) v) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    BlankFrom' P (j.1 + 1)
      (envRegOp (X := Fin D × P.Mem) (R := R) j M *ᵥ (LC.slotOp P R VA VB j *ᵥ v)) := by
  intro i hi
  have hji : j ≠ i := fun h => by subst h; omega
  have hcomm1 : Commute (LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) i)
      (envRegOp (X := Fin D × P.Mem) (R := R) j M) := by
    show LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) i * envRegOp j M =
      envRegOp j M * LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) i
    ext ω' ω
    simp only [LC.blankProj, Matrix.diagonal_mul, Matrix.mul_diagonal, envRegOp_apply]
    by_cases h : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
        Function.update ω'.2.2 j none = Function.update ω.2.2 j none
    · rw [if_pos h]
      have hi_eq : ω'.2.2 i = ω.2.2 i := by
        have := congrFun h.2.2 i; simpa [Function.update_of_ne hji.symm] using this
      rw [hi_eq, mul_comm]
    · rw [if_neg h]; simp
  rw [Matrix.mulVec_mulVec, hcomm1.eq, ← Matrix.mulVec_mulVec]
  congr 1
  have hcomm2 : LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) i * LC.slotOp P R VA VB j =
      LC.slotOp P R VA VB j * LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) i := by
    ext ω' ω
    simp only [LC.blankProj, Matrix.diagonal_mul, Matrix.mul_diagonal, LC.slotOp_apply]
    by_cases h : ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 j none = ω.2.2
    · rw [if_pos h]
      have hi_eq : ω'.2.2 i = ω.2.2 i := by
        have := congrFun h.2.2 i; simpa [Function.update_of_ne hji.symm] using this
      rw [hi_eq, mul_comm]
    · rw [if_neg h]; simp
  rw [Matrix.mulVec_mulVec, hcomm2, ← Matrix.mulVec_mulVec, hv i hi]

private theorem blankFrom_envRegOp_slotOp_midOp {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    {j : Fin P.L} {v : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hv : BlankFrom' P (j.1 + 1) v) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    BlankFrom' P (j.1 + 1) (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j *ᵥ
      (envRegOp (X := Fin D × P.Mem) (R := R) j M *ᵥ (LC.slotOp P R VA VB j *ᵥ v))) :=
  BlankFrom'.midOp_mulVec P (blankFrom_envRegOp_slotOp P R VA VB hv M) j

private theorem sum_normSq_tailRun {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) :
    ∀ m : ℕ, ∀ (r₀ : SampleSeq P.L des) (v : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ),
      BlankFrom' P m v →
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, j.1 < m → r j = r₀ j),
          ∑ ω, ‖tailRun P R des VA VB r m v ω‖ ^ 2 =
        ∑ ω, ‖v ω‖ ^ 2
  | m, r₀, v, hv => by
      by_cases h : m < P.L
      · let j : Fin P.L := ⟨m, h⟩
        let S := Finset.univ.filter (fun r : SampleSeq P.L des => ∀ i : Fin P.L, i.1 < m → r i = r₀ i)
        have hpart : ∑ r ∈ S, ∑ ω, ‖tailRun P R des VA VB r m v ω‖ ^ 2 =
            ∑ x : SampleRec des,
              ∑ r ∈ S.filter (fun r => r j = x),
                ∑ ω, ‖tailRun P R des VA VB r m v ω‖ ^ 2 := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ) (g := fun r => r j)
            (fun _ _ => Finset.mem_univ _)]
        rw [hpart]
        have hfiber : ∀ x : SampleRec des,
            ∑ r ∈ S.filter (fun r => r j = x), ∑ ω, ‖tailRun P R des VA VB r m v ω‖ ^ 2 =
              ∑ ω, ‖(envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x) *ᵥ
                (LC.slotOp P R VA VB j *ᵥ v)) ω‖ ^ 2 := fun x => by
          let wx := LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j *ᵥ
            (envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x) *ᵥ
              (LC.slotOp P R VA VB j *ᵥ v))
          have hflt_eq : S.filter (fun r => r j = x) =
              Finset.univ.filter (fun r : SampleSeq P.L des =>
                ∀ i : Fin P.L, i.1 < m + 1 → r i = Function.update r₀ j x i) := by
            ext r; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hpre, hx⟩ i hi
              by_cases hij : i = j
              · subst hij; simp [hx]
              · have hlt : i.1 < m := by
                  have hne : i.1 ≠ m := fun he => hij (Fin.ext he)
                  omega
                rw [Function.update_of_ne hij]; exact hpre i hlt
            · intro hpre
              refine ⟨fun i hi => ?_, by simpa using hpre j (by simp [j])⟩
              have hij : i ≠ j := fun he => by subst he; exact lt_irrefl _ hi
              have := hpre i (Nat.lt_succ_of_lt hi)
              rwa [Function.update_of_ne hij] at this
          have hrew : ∀ r ∈ S.filter (fun r => r j = x),
              tailRun P R des VA VB r m v = tailRun P R des VA VB r (m + 1) wx := fun r hr => by
            conv_lhs => unfold tailRun; rw [dif_pos h]
            have hrm : r ⟨m, h⟩ = x := (Finset.mem_filter.mp hr).2
            rw [show devSlot P R (sampleDevice P.L des) VA VB r ⟨m, h⟩ =
              envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x) * LC.slotOp P R VA VB j by
              simp [devSlot, sampleDevice, hrm, j]]
            congr 1; rw [← Matrix.mulVec_mulVec]
          rw [Finset.sum_congr rfl fun r hr => by rw [hrew r hr], hflt_eq,
            sum_normSq_tailRun P R des VA VB hA hB (m + 1) (Function.update r₀ j x) wx
              (show BlankFrom' P (j.1 + 1) wx from
                blankFrom_envRegOp_slotOp_midOp P R VA VB (hv.mono P (Nat.le_succ m)) _)]
          rw [TC.sum_norm_sq_mulVec_eq, LC.midOp_isometry, Matrix.one_mulVec]
          exact LAppSignedLAAux.re_star_dotProduct_self' _
        rw [Finset.sum_congr rfl fun x _ => hfiber x]
        calc ∑ x : SampleRec des, ∑ ω,
                ‖(envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x) *ᵥ
                  (LC.slotOp P R VA VB j *ᵥ v)) ω‖ ^ 2
            = (star (LC.slotOp P R VA VB j *ᵥ v) ⬝ᵥ
                ((∑ x : SampleRec des, (envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x))ᴴ *
                  envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x)) *ᵥ
                  (LC.slotOp P R VA VB j *ᵥ v))).re := by
                simp_rw [TC.sum_norm_sq_mulVec_eq, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
          _ = (star (LC.slotOp P R VA VB j *ᵥ v) ⬝ᵥ (LC.slotOp P R VA VB j *ᵥ v)).re := by
                have hcomp : ∑ x : SampleRec des,
                    (envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x))ᴴ *
                      envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x) = 1 := by
                  simp_rw [envRegOp_conjTranspose, ← envRegOp_mul]
                  rw [← envRegOp_sum, regKraus_complete, envRegOp_one]
                rw [hcomp, Matrix.one_mulVec]
          _ = ∑ ω, ‖v ω‖ ^ 2 := by
                calc (star (LC.slotOp P R VA VB j *ᵥ v) ⬝ᵥ (LC.slotOp P R VA VB j *ᵥ v)).re
                    = ((star (LC.slotOp P R VA VB j *ᵥ v) ᵥ* LC.slotOp P R VA VB j) ⬝ᵥ v).re := by
                        rw [Matrix.dotProduct_mulVec]
                  _ = ((star v ᵥ* ((LC.slotOp P R VA VB j)ᴴ * LC.slotOp P R VA VB j)) ⬝ᵥ v).re := by
                        rw [Matrix.star_mulVec, Matrix.vecMul_vecMul]
                  _ = (star v ⬝ᵥ (((LC.slotOp P R VA VB j)ᴴ * LC.slotOp P R VA VB j) *ᵥ v)).re := by
                        rw [← Matrix.dotProduct_mulVec]
                  _ = (star v ⬝ᵥ v).re := by
                        rw [LC.slotOp_adj_mul P VA VB hA hB j, hv j le_rfl]
                  _ = ∑ ω, ‖v ω‖ ^ 2 := LAppSignedLAAux.re_star_dotProduct_self' v
      · have hS : Finset.univ.filter (fun r : SampleSeq P.L des => ∀ i : Fin P.L, i.1 < m → r i = r₀ i) =
            {r₀} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hr => funext fun i => hr i (lt_of_lt_of_le i.isLt (Nat.le_of_not_lt h)),
            fun he => he ▸ fun _ _ => rfl⟩
        rw [hS, Finset.sum_singleton]
        unfold tailRun; rw [dif_neg h]
        rw [TC.sum_norm_sq_mulVec_eq, LC.postOp_isometry, Matrix.one_mulVec]
        exact LAppSignedLAAux.re_star_dotProduct_self' v
termination_by m _ _ _ => P.L - m

private theorem tailRun_smul {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (r : SampleSeq P.L des) (c : ℂ) :
    ∀ m : ℕ, ∀ (v : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ),
      tailRun P R des VA VB r m (c • v) = c • tailRun P R des VA VB r m v
  | m, v => by
      unfold tailRun
      by_cases h : m < P.L
      · rw [dif_pos h, dif_pos h, Matrix.mulVec_smul, Matrix.mulVec_smul]
        exact tailRun_smul P R des VA VB r c (m + 1) _
      · rw [dif_neg h, dif_neg h, Matrix.mulVec_smul]
termination_by m _ => P.L - m

private theorem costtwo_L_prefix_fib {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (t : Fin P.L) (r₀ : SampleSeq P.L des)
    (hr₀_ge : ∀ j : Fin P.L, t ≤ j → r₀ j = none)
    {B : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))} (hB_supp : SuppLT' (t.1 + 1) B) :
    ∑ r ∈ (Finset.univ.filter (fun r : SampleSeq P.L des => r t = none)).filter
        (fun r => (fun j => if j < t then r j else none) = r₀),
      ∑ ω, ‖(lift' P B *ᵥ (ordSideOp P R k t *ᵥ recFinal P des VA VB ψ r)) ω‖ ^ 2 =
    (2 : ℝ)⁻¹ * ∑ ω, ‖(liftRun' P B *ᵥ
      (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
        (LC.slotOp P R VA VB t *ᵥ recHistory P des VA VB ψ r₀ t))) ω‖ ^ 2 := by
  let O_env : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    liftEnvReg t (ordPairOp (P.pattern t) 1)
  have hO_supp : SuppLT' (t.1 + 1) O_env := suppLT_liftEnvReg (Nat.lt_succ_self t.1) _
  have hr₀_t : r₀ t = none := hr₀_ge t le_rfl
  let ξ₀ := envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
    (LC.slotOp P R VA VB t *ᵥ recHistory P des VA VB ψ r₀ t)
  have hflt_eq : (Finset.univ.filter (fun r : SampleSeq P.L des => r t = none)).filter
        (fun r => (fun j => if j < t then r j else none) = r₀) =
      Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, j.1 < t.1 + 1 → r j = r₀ j) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hrt, hcut⟩ j hj
      by_cases hjt : j = t
      · subst hjt; rw [hrt, hr₀_t]
      · have hlt : j < t := lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjt
        have := congrFun hcut j; simpa [hlt] using this
    · intro hpre
      refine ⟨by rw [hpre t (Nat.lt_succ_self t.1), hr₀_t], funext fun j => ?_⟩
      by_cases hlt : j < t
      · simp [hlt, hpre j (Nat.lt_succ_of_lt hlt)]
      · simp [hlt, hr₀_ge j (le_of_not_gt hlt)]
  have hterm : ∀ r ∈ (Finset.univ.filter (fun r : SampleSeq P.L des => r t = none)).filter
        (fun r => (fun j => if j < t then r j else none) = r₀),
      lift' P B *ᵥ (ordSideOp P R k t *ᵥ recFinal P des VA VB ψ r) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
        tailRun P R des VA VB r (t.1 + 1)
          (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) t *ᵥ (liftRun' P B *ᵥ ξ₀)) := fun r hr => by
    have hpre_lt : ∀ j : Fin P.L, j < t → r j = r₀ j := fun j hj => by
      have := congrFun (Finset.mem_filter.mp hr).2 j; simpa [hj] using this
    have hrt : r t = none := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
    rw [show ordSideOp P R k t = lift' P O_env from (lift_liftEnvReg P t _).symm,
      Matrix.mulVec_mulVec, ← lift'_mul]
    unfold recFinal devFinal
    rw [finalWith_eq_tailRun P R des VA VB ψ r (t.1 + 1) (Nat.succ_le_of_lt t.isLt),
      ← tailRun_liftRun_mulVec P R des VA VB r (hB_supp.mul hO_supp) (t.1 + 1) le_rfl]
    congr 1
    rw [LC.historyWith_succ P _ ψ t.isLt]
    have hhist_eq : LC.historyWith P (devSlot P R (sampleDevice P.L des) VA VB r) ψ t.1 =
        recHistory P des VA VB ψ r₀ t.1 :=
      devHistory_congr P (sampleDevice P.L des) VA VB ψ fun j hj => hpre_lt j hj
    rw [hhist_eq, liftRun'_mul, Matrix.mulVec_mulVec,
      Matrix.mul_assoc (liftRun' P B), ← midOp_mul_liftRun' P ⟨t.1, t.isLt⟩ O_env,
      ← Matrix.mul_assoc (liftRun' P B), ← midOp_mul_liftRun' P ⟨t.1, t.isLt⟩ B,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hkraus : liftRun' P O_env *ᵥ
        (devSlot P R (sampleDevice P.L des) VA VB r t *ᵥ recHistory P des VA VB ψ r₀ t.1) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ξ₀ := by
      rw [liftRun_liftEnvReg, devSlot, sampleDevice, hrt, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, ← envRegOp_mul, ordPairOp_mul_regKraus_none,
        envRegOp_smul, smul_mul_assoc, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    rw [show liftRun' P B *ᵥ (liftRun' P O_env *ᵥ
          (devSlot P R (sampleDevice P.L des) VA VB r t *ᵥ recHistory P des VA VB ψ r₀ t.1)) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (liftRun' P B *ᵥ ξ₀) by
      rw [hkraus, Matrix.mulVec_smul], Matrix.mulVec_smul, tailRun_smul]
  rw [Finset.sum_congr rfl fun r hr => by rw [hterm r hr]]
  have hnorm_smul : ∀ v : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ,
      ∑ ω, ‖(((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • v) ω‖ ^ 2 = (2 : ℝ)⁻¹ * ∑ ω, ‖v ω‖ ^ 2 := fun v => by
    simp_rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
    congr 1
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp_rw [hnorm_smul, ← Finset.mul_sum]
  congr 1
  have hblank : BlankFrom' P (t.1 + 1)
      (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) t *ᵥ (liftRun' P B *ᵥ ξ₀)) := by
    refine BlankFrom'.midOp_mulVec P ?_ t
    refine BlankFrom'.liftRun_mulVec P hB_supp ?_
    have hrb : BlankFrom' P t.1 (recHistory P des VA VB ψ r₀ t.1) := fun j hj => by
      ext ω; rw [LC.blankProj_mulVec_apply]
      by_cases hω : ω.2.2 j = none
      · simp [hω]
      · simp [hω, devHistory_blank P (sampleDevice P.L des) VA VB ψ r₀ hj hω]
    exact blankFrom_envRegOp_slotOp P R VA VB
      (hrb.mono P (Nat.le_succ t.1)) (ordPairOp (P.pattern t) 1)
  rw [hflt_eq, sum_normSq_tailRun P R des VA VB hA hB (t.1 + 1) r₀ _ hblank]
  rw [TC.sum_norm_sq_mulVec_eq, LC.midOp_isometry, Matrix.one_mulVec]
  exact LAppSignedLAAux.re_star_dotProduct_self' (liftRun' P B *ᵥ ξ₀)

private lemma costtwo_L_prefix_J {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (t : Fin P.L) (r₀ : SampleSeq P.L des) :
    let J_env : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
      (4 ^ k : ℂ)⁻¹ • ∑ N ∈ Finset.univ.erase (0 : LC.PIdx k),
        (rL.op (LC.pauli N) ⊗ₖ (1 : CMatrix (TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
          liftEnvReg t (((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op
            (Ui des P.pattern a t r₀ (LC.pauli N)ᵀ))
    let oL : TC.Lens (Out × P.Junk) (TC.Dat k) := TC.Lens.empty
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL TC.Lens.Lawful.empty hrL
    let ℛ_pre := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL TC.Lens.Lawful.empty hrL
    (∀ r, (∀ j, j < t → r j = r₀ j) → Ji ℛ des P.pattern a t r .ref = lift' P J_env) ∧
    Ji ℛ_pre des P.pattern a t r₀ .ref = liftRun' P J_env := by
  intro J_env oL ℛ ℛ_pre
  constructor
  · intro r hpre
    rw [Ji_eq_pauli_sum ℛ des P.pattern a t r (by simp)]
    dsimp only [J_env]; rw [lift'_smul]; congr 1
    simp_rw [lift'_sum]
    refine Finset.sum_congr rfl fun N _ => ?_
    rw [lift'_mul, lift_refOp, lift_liftEnvReg,
      ← LAppSignedLAux.op1_slotIn_eq_envRegOp' P R oL rL TC.Lens.Lawful.empty hrL,
      show Ui des P.pattern a t r (LC.pauli N)ᵀ = Ui des P.pattern a t r₀ (LC.pauli N)ᵀ from
        Ui_dependsBefore des P.pattern a t (LC.pauli N)ᵀ r r₀ hpre]
  · rw [Ji_eq_pauli_sum ℛ_pre des P.pattern a t r₀ (by simp)]
    dsimp only [J_env]; rw [liftRun'_smul]; congr 1
    simp_rw [liftRun'_sum]
    refine Finset.sum_congr rfl fun N _ => ?_
    rw [liftRun'_mul, liftRun_refOp, liftRun_liftEnvReg,
      ← LAppSignedLAux.op1_slotIn_eq_envRegOp_gen]

private lemma costtwo_L_prefix_L {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (M : CMatrix (TC.Dat k)) (t : Fin P.L)
    (r₀ : SampleSeq P.L des) :
    let L_env : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r₀ s = none),
        (2 : ℂ) • (liftEnvReg s (ordSignOp k) *
          liftEnvReg s (ordPairOp (P.pattern s) 1) *
          liftEnvReg s (((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op
            (Ui des P.pattern a s r₀ M)) *
          ((4 ^ k : ℂ)⁻¹ • ∑ N : LC.PIdx k,
            liftEnvReg s (((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op
              (Ds des P.pattern a s r₀ (LC.pauli N))) *
            liftEnvReg t (((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op
              (LC.pauli N)ᵀ)))
    let oL : TC.Lens (Out × P.Junk) (TC.Dat k) := TC.Lens.empty
    (∀ r, (∀ j, j < t → r j = r₀ j) →
      LtSample P R oL rL TC.Lens.Lawful.empty hrL des a M t r = lift' P L_env) ∧
    LtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a M t r₀ =
      liftRun' P L_env := by
  intro L_env oL
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL TC.Lens.Lawful.empty hrL
  let ℛ_pre := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
    (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL TC.Lens.Lawful.empty hrL
  constructor
  · intro r hpre
    change LtCfg oL rL TC.Lens.Lawful.empty hrL des P.pattern a M t r = lift' P L_env
    have hdep := LtCfg_dependsBefore oL rL TC.Lens.Lawful.empty hrL des P.pattern a M t r r₀ hpre
    dsimp only at hdep; rw [hdep]
    unfold LtCfg; dsimp only [L_env]
    simp_rw [lift'_sum, lift'_smul, lift'_mul, lift_liftEnvReg]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hst : s ≠ t := ne_of_lt (Finset.mem_filter.mp hs).2.2.1
    congr 1
    rw [slotSignOpCfg, ← LAppSignedLAux.op1_slotIn_eq_envRegOp' P R oL rL TC.Lens.Lawful.empty hrL,
      EstSample_eq_pauli_sum ℛ des P.pattern a hst r₀, lift'_smul]
    simp_rw [lift'_sum, lift'_mul, lift_liftEnvReg,
      ← LAppSignedLAux.op1_slotOut_eq_envRegOp' P R oL rL TC.Lens.Lawful.empty hrL]
    rfl
  · unfold LtCfg; dsimp only [L_env]
    simp_rw [liftRun'_sum, liftRun'_smul, liftRun'_mul, liftRun_liftEnvReg]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hst : s ≠ t := ne_of_lt (Finset.mem_filter.mp hs).2.2.1
    congr 1
    rw [slotSignOpCfg,
      ← LAppSignedLAux.op1_slotIn_eq_envRegOp_gen
        (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL TC.Lens.Lawful.empty hrL,
      EstSample_eq_pauli_sum ℛ_pre des P.pattern a hst r₀, liftRun'_smul]
    simp_rw [liftRun'_sum, liftRun'_mul, liftRun_liftEnvReg,
      ← LAppSignedLAux.op1_slotOut_eq_envRegOp_gen
        (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL TC.Lens.Lawful.empty hrL]
    rfl

private lemma costtwo_L_prefix_slot_gen {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (M : CMatrix (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (t : Fin P.L) (r₀ : SampleSeq P.L des)
    (hr₀_ge : ∀ j : Fin P.L, t ≤ j → r₀ j = none)
    (J_env L_env : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    (hJ_supp : SuppLT' (t.1 + 1) J_env) (hL_supp : SuppLT' (t.1 + 1) L_env)
    (hJ_out : ∀ r, (∀ j, j < t → r j = r₀ j) →
      Ji (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        (TC.Lens.empty (α := Out × P.Junk) (V := TC.Dat k)) rL TC.Lens.Lawful.empty hrL)
        des P.pattern a t r .ref = lift' P J_env)
    (hJ_pre : Ji (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL TC.Lens.Lawful.empty hrL)
        des P.pattern a t r₀ .ref = liftRun' P J_env)
    (hL_out : ∀ r, (∀ j, j < t → r j = r₀ j) →
      LtSample P R (TC.Lens.empty (α := Out × P.Junk) (V := TC.Dat k)) rL
        TC.Lens.Lawful.empty hrL des a M t r = lift' P L_env)
    (hL_pre : LtCfg (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL
        TC.Lens.Lawful.empty hrL des P.pattern a M t r₀ = liftRun' P L_env) :
    let oL : TC.Lens (Out × P.Junk) (TC.Dat k) := TC.Lens.empty
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL TC.Lens.Lawful.empty hrL
    let ℛ_pre := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL TC.Lens.Lawful.empty hrL
    let rf (r : SampleSeq P.L des) := recFinal P des VA VB ψ r
    let ξ₀ := envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
      (LC.slotOp P R VA VB t *ᵥ recHistory P des VA VB ψ r₀ t)
    ∑ r ∈ (Finset.univ.filter (fun r : SampleSeq P.L des => r t = none)).filter
        (fun r => (fun j => if j < t then r j else none) = r₀),
      ∑ ω, ‖(Ji ℛ des P.pattern a t r .ref *ᵥ
        (LtSample P R oL rL TC.Lens.Lawful.empty hrL des a M t r *ᵥ (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2 =
    (2 : ℝ)⁻¹ * ∑ ω, ‖(Ji ℛ_pre des P.pattern a t r₀ .ref *ᵥ
      (LtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a M t r₀ *ᵥ ξ₀)) ω‖ ^ 2 := by
  intro oL ℛ ℛ_pre rf ξ₀
  have hrew_out : ∀ r ∈ (Finset.univ.filter (fun r : SampleSeq P.L des => r t = none)).filter
        (fun r => (fun j => if j < t then r j else none) = r₀),
      Ji ℛ des P.pattern a t r .ref *ᵥ
        (LtSample P R oL rL TC.Lens.Lawful.empty hrL des a M t r *ᵥ (ordSideOp P R k t *ᵥ rf r)) =
      lift' P (J_env * L_env) *ᵥ (ordSideOp P R k t *ᵥ rf r) := fun r hr => by
    have hpre_lt : ∀ j : Fin P.L, j < t → r j = r₀ j := fun j hj => by
      have := congrFun (Finset.mem_filter.mp hr).2 j; simpa [hj] using this
    rw [hJ_out r hpre_lt, hL_out r hpre_lt, Matrix.mulVec_mulVec, ← lift'_mul]
  rw [Finset.sum_congr rfl fun r hr => by rw [hrew_out r hr],
    hJ_pre, hL_pre, Matrix.mulVec_mulVec, ← liftRun'_mul]
  exact costtwo_L_prefix_fib P R des VA VB hA hB ψ t r₀ hr₀_ge (hJ_supp.mul hL_supp)

set_option maxHeartbeats 800000 in
private lemma costtwo_L_prefix_supp {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (rL : TC.Lens R (TC.Dat k))
    (des : Design (TC.Dat k)) (a : ℝ) (M : CMatrix (TC.Dat k)) (t : Fin P.L)
    (r₀ : SampleSeq P.L des) :
    let J_env : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
      (4 ^ k : ℂ)⁻¹ • ∑ N ∈ Finset.univ.erase (0 : LC.PIdx k),
        (rL.op (LC.pauli N) ⊗ₖ (1 : CMatrix (TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
          liftEnvReg t (((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op
            (Ui des P.pattern a t r₀ (LC.pauli N)ᵀ))
    let L_env : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r₀ s = none),
        (2 : ℂ) • (liftEnvReg s (ordSignOp k) *
          liftEnvReg s (ordPairOp (P.pattern s) 1) *
          liftEnvReg s (((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op
            (Ui des P.pattern a s r₀ M)) *
          ((4 ^ k : ℂ)⁻¹ • ∑ N : LC.PIdx k,
            liftEnvReg s (((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op
              (Ds des P.pattern a s r₀ (LC.pauli N))) *
            liftEnvReg t (((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op
              (LC.pauli N)ᵀ)))
    SuppLT' (t.1 + 1) J_env ∧ SuppLT' (t.1 + 1) L_env := by
  intro J_env L_env
  constructor
  · dsimp only [J_env]
    refine SuppLT'.smul (SuppLT'.sum _ fun N _ => ?_) (4 ^ k : ℂ)⁻¹
    exact (suppLT_refOp rL (t.1 + 1) (LC.pauli N)).mul
      (suppLT_liftEnvReg (R := R) (Nat.lt_succ_self t.1) _)
  · dsimp only [L_env]
    refine SuppLT'.sum _ fun s hs => ?_
    have hst : s.1 < t.1 + 1 := Nat.lt_succ_of_lt (Finset.mem_filter.mp hs).2.2.1
    refine SuppLT'.smul ?_ (2 : ℂ)
    refine (((suppLT_liftEnvReg hst _).mul (suppLT_liftEnvReg hst _)).mul
      (suppLT_liftEnvReg hst _)).mul ?_
    refine SuppLT'.smul (SuppLT'.sum _ fun N _ => ?_) (4 ^ k : ℂ)⁻¹
    exact (suppLT_liftEnvReg hst _).mul (suppLT_liftEnvReg (Nat.lt_succ_self t.1) _)

set_option maxHeartbeats 800000 in
private lemma costtwo_L_prefix_slot {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (M : CMatrix (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (t : Fin P.L) :
    let oL : TC.Lens (Out × P.Junk) (TC.Dat k) := TC.Lens.empty
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL TC.Lens.Lawful.empty hrL
    let ℛ_pre := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL TC.Lens.Lawful.empty hrL
    let rf (r : SampleSeq P.L des) := recFinal P des VA VB ψ r
    let ξ₀ (r₀ : SampleSeq P.L des) :=
      envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
        (LC.slotOp P R VA VB t *ᵥ recHistory P des VA VB ψ r₀ t)
    ∑ r₀ ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, t ≤ j → r j = none),
      ∑ ω, ‖(Ji ℛ_pre des P.pattern a t r₀ .ref *ᵥ
        (LtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a M t r₀ *ᵥ ξ₀ r₀)) ω‖ ^ 2 =
    2 * ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t = none),
      ∑ ω, ‖(Ji ℛ des P.pattern a t r .ref *ᵥ
        (LtSample P R oL rL TC.Lens.Lawful.empty hrL des a M t r *ᵥ (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2 := by
  intro oL ℛ ℛ_pre rf ξ₀
  let Pre := Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, t ≤ j → r j = none)
  let All := Finset.univ.filter (fun r : SampleSeq P.L des => r t = none)
  let cutR (r : SampleSeq P.L des) : SampleSeq P.L des := fun j => if j < t then r j else none
  have hpart : ∑ r ∈ All, ∑ ω, ‖(Ji ℛ des P.pattern a t r .ref *ᵥ
        (LtSample P R oL rL TC.Lens.Lawful.empty hrL des a M t r *ᵥ (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2 =
      ∑ r₀ ∈ Pre, ∑ r ∈ All.filter (fun r => cutR r = r₀),
        ∑ ω, ‖(Ji ℛ des P.pattern a t r .ref *ᵥ
          (LtSample P R oL rL TC.Lens.Lawful.empty hrL des a M t r *ᵥ (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := All) (t := Pre) (g := cutR) fun r _ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => by simp [cutR, not_lt.mpr hj]⟩]
  suffices hfib : ∀ r₀ ∈ Pre,
      ∑ r ∈ All.filter (fun r => cutR r = r₀),
        ∑ ω, ‖(Ji ℛ des P.pattern a t r .ref *ᵥ
          (LtSample P R oL rL TC.Lens.Lawful.empty hrL des a M t r *ᵥ (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2 =
      (2 : ℝ)⁻¹ * ∑ ω, ‖(Ji ℛ_pre des P.pattern a t r₀ .ref *ᵥ
        (LtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a M t r₀ *ᵥ ξ₀ r₀)) ω‖ ^ 2 by
    rw [hpart, Finset.sum_congr rfl hfib, ← Finset.mul_sum]; ring
  intro r₀ hr₀
  let J_env : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    (4 ^ k : ℂ)⁻¹ • ∑ N ∈ Finset.univ.erase (0 : LC.PIdx k),
      (rL.op (LC.pauli N) ⊗ₖ (1 : CMatrix (TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
        liftEnvReg t (((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op
          (Ui des P.pattern a t r₀ (LC.pauli N)ᵀ))
  let L_env : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r₀ s = none),
      (2 : ℂ) • (liftEnvReg s (ordSignOp k) *
        liftEnvReg s (ordPairOp (P.pattern s) 1) *
        liftEnvReg s (((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op
          (Ui des P.pattern a s r₀ M)) *
        ((4 ^ k : ℂ)⁻¹ • ∑ N : LC.PIdx k,
          liftEnvReg s (((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op
            (Ds des P.pattern a s r₀ (LC.pauli N))) *
          liftEnvReg t (((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op
            (LC.pauli N)ᵀ)))
  have ⟨hJ_supp, hL_supp⟩ := costtwo_L_prefix_supp P R rL des a M t r₀
  have ⟨hJ_out, hJ_pre⟩ := costtwo_L_prefix_J P R rL hrL des a t r₀
  have ⟨hL_out, hL_pre⟩ := costtwo_L_prefix_L P R rL hrL des a M t r₀
  dsimp only [All, cutR, oL, ℛ, ℛ_pre, rf, ξ₀]
  exact costtwo_L_prefix_slot_gen P R rL hrL des a M VA VB hA hB ψ t r₀
    (Finset.mem_filter.mp hr₀).2 J_env L_env hJ_supp hL_supp hJ_out hJ_pre hL_out hL_pre

set_option maxHeartbeats 800000 in
/-- **Prefix-history form of `costtwo_L`** (`sampling.tex` lines 316–321:
`∑_t ‖J_t(R) L_t(M) ξ(t)‖₂² ≤ C b²`): for each `B` slot `t`, sums over the unique representatives
of prefixes `r_{<t}` (with `r j = none` for `j ≥ t`); equals `2 *` the `recFinal` sum. -/
theorem costtwo_L_prefix {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1) :
    let ℛ_pre := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL TC.Lens.Lawful.empty hrL
    let ξ (t : Fin P.L) (r : SampleSeq P.L des) :=
      envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
        (LC.slotOp P R (LC.boxA2 S p 0 H Y θ) VB t *ᵥ
          recHistory P des (LC.boxA2 S p 0 H Y θ) VB ψ r t)
    ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, t ≤ j → r j = none),
        ∑ ω, ‖(Ji ℛ_pre des P.pattern HP.a t r .ref *ᵥ
          (LtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern HP.a M t r *ᵥ
            ξ t r)) ω‖ ^ 2 ≤
      2 * ((10 : ℝ) ^ 16 / cs.lam ^ 2 * HP.b ^ 2) := by
  intro ℛ_pre ξ
  let VA := LC.boxA2 S p 0 H Y θ
  have hA : VAᴴ * VA = 1 := LC.boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) H Y θ
  let oL : TC.Lens (Out × P.Junk) (TC.Dat k) := TC.Lens.empty
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL TC.Lens.Lawful.empty hrL
  let rf (r : SampleSeq P.L des) := recFinal P des VA VB ψ r
  have hmain := costtwo_L P oL rL TC.Lens.Lawful.empty hrL des HP hL hlam S hp H Y θ VB hB ψ hψ hM hM_norm
  rw [Finset.sum_congr rfl fun t _ =>
    costtwo_L_prefix_slot P R rL hrL des HP.a M VA VB hA hB ψ t, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hswap : ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r t = none),
          ∑ ω, ‖(Ji ℛ des P.pattern HP.a t r .ref *ᵥ
            (LtSample P R oL rL TC.Lens.Lawful.empty hrL des HP.a M t r *ᵥ (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2 =
      ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
        ∑ ω, ‖(Ji ℛ des P.pattern HP.a t r .ref *ᵥ
          (LtSample P R oL rL TC.Lens.Lawful.empty hrL des HP.a M t r *ᵥ (ordSideOp P R k t *ᵥ rf r))) ω‖ ^ 2 := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hp : P.pattern t = true <;> simp [hp]
  rw [hswap]; exact hmain

end CostTwoL

end

end Indefinite.LApp
