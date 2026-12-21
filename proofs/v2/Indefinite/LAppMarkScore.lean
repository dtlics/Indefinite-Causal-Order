import Indefinite.LAppMarkScoreA

/-!
# The weighted mark score (`LAppMarkScore`, `[H17]`)

Tier C module `LAppMarkScore` (claim `[H17]` of the high range, Lemma 10).  It imports and
re-exports its self-contained first part `Indefinite.LAppMarkScoreA` (good-sample weight
perturbation `markDiff`, `on_good_of_lower`, `avg_markDiff_sq_le_of_bounds`,
`avg_markDiff_sq_le_of_lower`, mark-set projectors `markSet`/`markSetProj`, Bell stacks
`stack_gram`/`stack_gram_weighted`, and fixed-mark-set quadratic bounds `mark_diff_on_sector_le`,
`weighted_mark_on_sector_le`); consumers (`LAppMarkW`, `LAppLemma10`) import only this file.

**Paper.**  Appendix E (`sections/sampling.tex`), subsection `app:mark` ("Transfer from a mark to
an ordinary call"): after showing `𝔼[K | ⊥] = O(1 + mp)` (`[H16]`, `LAppMarkCount`), stacking the
Bell bras on `(R, u_s)` and `(F, v_s)` over the `K` marks and inserting `I - √c_s C_s^u` before
each extraction, Cauchy–Schwarz conditional on `⊥` bounds the change in `eq:slope` (`LCSlope`)
when replacing `Φ_{R u_s} - I/N` with `J_s(R)` by `O(√(λ + δ + 1/N)) f + o(p)`.  Bad samples
contribute `o(p)` since `m ≤ b³` and `p ≥ δ / b²`.  Taking `λ, δ` and the error constant
sufficiently small retains at least `p / 2` in the weighted mark score `a_*`.  Also Appendix B
(`sections/force.tex`, `sec:follow`, Lemma `lem:adaptive`) and Appendix F (`sections/unequal.tex`,
"When the longer list supports sampling": only `mp ≤ δ min(b, N)` and `pb ≤ δ` are used).

**Plan.**  Tier C outline Part 5.8 (row `LAppMarkScore`: imports `LCSlope`,
`LAppMarkCount`, `LAppBellWords`, `LAppCalibration`; consumers `LAppMarkW`, `LAppLemma10`),
Part 3.5 (`Lemma10TwoList`); lower-bound appendix outline claim `[H17]` (Part 1.D and Part 2.D steps
(1)–(6)) and §5.4 entry `LAppMarkScore` (`stack_gram`, `replace_by_J`, `weighted_score_ge`).

## Names (plan / paper → Lean)

| plan / paper | here / `LAppMarkScoreA` |
|---|---|
| `stack_gram` (`[H17]` (1)) | `stack_gram`, `stack_gram_weighted` (`LAppMarkScoreA`) |
| `I - √c_s C_s^u` (`[H17]` (2)) | `markDiff` (`LAppMarkScoreA`) |
| `Π^C_0 Π_⊥` (matching `LCWeights.wtCtrlBotProj S 0`) | `ctrlBotOut S` |
| `M_W` (matching `LCWeights.WeightData.MW`) | `weightedMarkTest P S des a` |
| `a_*` (matching `LCWeights.WeightData.aStar`) | `aStarMark P S des a p` (pointwise: `weightedScorePt`) |
| `Pr[r ∉ good]` (under `recordLaw`) | `badSampleMass P S des p θ good` |
| `replace_by_J` (`[H17]` (3)–(5)) | `replace_by_J_pt_of_alpha`, `replace_by_J` |
| `weighted_score_ge` (`[H17]` (6)) | `weightedScorePt_ge_of_bounds`, `weighted_score_ge_of_bounds`, `weighted_score_ge` |

## Conventions & Consumer Interface

* **Good-sample interface (no `LAppGoodSamples` import).**  `LAppMarkScore` does not import
  `LAppGoodSamples` (which sits on the sibling sampling branch of the DAG); instead, every theorem
  takes an arbitrary good-sample event `good : Set (SampleSeq P.L des)` together with either a
  bound `α` on `av(markDiff * markDiffᴴ)` on `good` (populated via `avg_markDiff_sq_le_of_bounds`
  from `on_good`, or via `avg_markDiff_sq_le_of_lower` from `-K_g T₀ I ⪯ S_s^{uA}`) and a bound on
  `badSampleMass` (connected to `Records.law.toOuterMeasure goodᶜ` by
  `badSampleMass_eq_toOuterMeasure`).  `LAppLemma10` (which imports `LAppGoodSamples` transitively)
  instantiates `good := Good K`.
* **Exact match with `LCWeights.WeightData.aStar`.**  `LCSlope.slopeOp` carries `1_C ⊗ Π_⊥ Σ`
  (both controls), whereas `LCWeights.WeightData.MW` carries `Π^C_0 ⊗ Π_⊥` (`ctrlBotOut S`) and
  evaluates on `W.wFirst θ` (which uses `LC.wtCorr S false θ`).  Here `weightedMarkTest` carries
  `ctrlBotOut S`, `abs_weightedScoreFullPt_sub_weightedScorePt_le` bounds the `C = 1` difference by
  `12 ε + 72 (δ + 1/N) f` (using `ctrl1_bot_mass_le`), and `weightedScorePt_eq_of_corr` bridges
  `LC.markW` to any correction agreeing with `LC.markCorr` on `ctrlBotOut S` (such as
  `LC.wtCorr S false θ`), so `W.aStar = aStarMark` in `LAppLemma10`.
* **`LAppMarkW` (`[H19]`):** imports `weightedMarkTest`, `weightedMarkSum`, `ctrlBotOut`,
  `markSlotsA`, `outRegs_op1_ref_one`, and transitively `LCSlope`, `LAppMarkCount`,
  `LAppBellWords`, `LAppCalibration`.

## Proof routes

* `weightedScorePt_eq_of_corr`: `Q := outRefOp (ctrlBotOut S)` is a Hermitian projector commuting
  with `outRefOp (parityZ S)` and `weightedMarkTest`, and `Q * weightedMarkTest = weightedMarkTest`,
  so `outRefOp (parityZ S) * weightedMarkTest = Qᴴ * (outRefOp (parityZ S) * weightedMarkTest) * Q`;
  by `hU`, `Q *ᵥ ((outRefOp U)ᴴ *ᵥ v) = Q *ᵥ LC.markW`.
* `ctrl1_bot_mass_le`: `LC.projector_test_norm` on `ctrl1BotOut S` (Hermitian idempotent), whose
  ideal value on `basisInput S false` (control `0`) is `0` because `switchKrausFull` preserves
  control `0` (`LC.ideal_expect`, `LC.basisInput_apply`, `switchKrausFull`); then
  `ctrl1BotOut S * (LC.markCorr S θ)ᴴ = ctrl1BotOut S` (`markCorr` is `1` on control `1`).
* `abs_weightedScoreFullPt_sub_weightedScorePt_le`: `weightedMarkOpFull - outRefOp (parityZ S) *
  weightedMarkTest` has prefactor `outRefOp (parityZ S * ctrl1BotOut S)`.  Decompose over `r` and
  over mark sets `M ⊆ markSlotsA P` (`sum_markSetProj`; `B`-slots never hold marks on `final`, and
  `devOut r` preserves `markSet`).  Apply `weighted_mark_on_sector_le` to
  `z = markSetProj P M *ᵥ (outRefOp (ctrl1BotOut S) *ᵥ w_r)` and
  `z' = outRefOp (parityZ S) *ᵥ z` (`‖z'‖² = ‖z‖²`).  Sum over `r` (`devOut_complete`) and `M`:
  the constant term is `12 ‖outRefOp (ctrl1BotOut S) *ᵥ w‖² ≤ 12 ε` (`ctrl1_bot_mass_le`), and the
  `|M|/N` term is bounded by `(24 / N) ∑_ω K(ω) ‖botPart ω‖² ≤ 72 (δ + 1/N) f`
  (`sum_mul_botPart_of_unitary`, `sum_marks_bot_le_high`).
* `replace_by_J_pt_of_alpha`: on `w := LC.markW P S HP.p 0 0 0 θ`, `B`-slots vanish in
  `LCSlope.slopeOp`, and `devOut r` commutes with `outRefOp (LC.markBotSigma S)` and with
  `markUnweightedSum` (`regKraus none = 1` and `regKraus (some _) = 0` on marks), so `devOut_complete`
  rewrites `slopeScorePt - weightedScoreFullPt` as
  `∑_r Re ⟨w'_r, (markUnweightedSum - weightedMarkSum r) w_r⟩` with `w_r = devOut r *ᵥ w_⊥` and
  `w'_r = outRefOp (LC.markBotSigma S) *ᵥ w_r`.  Decompose each `r` over mark sets
  `M ⊆ markSlotsA P` (`sum_markSetProj`, `markSetProj` commutes with everything) and split `r ∈ good`
  vs `r ∉ good`:
  * on `r ∈ good`, apply `mark_diff_on_sector_le` with `α`, then Cauchy–Schwarz over `(r, M)`
    (`Real.sum_mul_le_sqrt_mul_sqrt`) using `∑_{r,M} ‖z_{r,M}‖² = f` (`devOut_complete`,
    `sum_mul_botPart_of_unitary`) and `∑_{r,M} (|M|/N) ‖z_{r,M}‖² ≤ 3 (δ + 1/N) f`
    (`sum_marks_bot_le_high`);
  * on `r ∉ good`, apply `mark_diff_on_sector_le` with `α = 25` (`avg_markDiff_sq_le_uncond`),
    giving `(10 + 25)(1 + |M|/N) + 13 |M|/N ≤ 48 (1 + |M|/N) ≤ 96 b` (since `|M| ≤ P.countA ≤ HP.m
    = b N` and `1 ≤ b`), and bound `∑_M ‖z_{r,M}‖² ≤ ‖devOut r *ᵥ w‖² = devMass … r`
    (`devFinal_eq`, `markCorr_mem_unitaryGroup`).
* `weighted_score_ge`: choose
  `n₀ := max 16080 (max ⌈1728000 / cs.δ⌉₊ ⌈1536 * 5040 * C_bad / (cs.δ * c_bad ^ 7)⌉₊)`, verify
  the hypotheses of `weighted_score_ge_of_bounds` using `avg_markDiff_sq_le_of_lower`,
  `HP.p ≥ cs.δ / HP.b ^ 2`, `HP.n_le_b`, and `(c_bad * b)^7 / 7! ≤ exp (c_bad * b)`
  (`Real.sum_le_exp_of_nonneg`).

Private helpers go in the namespace `Indefinite.LApp.LAppMarkScoreAux`.
-/

set_option autoImplicit false

open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Control-0 `⊥` operators, weighted mark tests, and `badSampleMass` -/

namespace LAppMarkScoreAux

private theorem star_dotProduct_self_eq {α : Type*} [Fintype α] (v : α → ℂ) :
    star v ⬝ᵥ v = ((∑ i : α, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_mul', Complex.ofReal_pow]

private theorem outRegs_op1_slotIn_apply {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (s : Fin P.L) (A : CMatrix (TC.Dat k)) (x y : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :
    (LC.outRegs P S).op1 (.slotIn s) A x y =
      if x.1 = y.1 ∧ x.2.1 = y.2.1 then
        (TC.Lens.pi s ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option)).op A x.2.2 y.2.2
      else 0 := by
  have hne : (TC.Addr.slotIn s : TC.Addr P.L) ≠ .out := by simp
  rw [LC.outRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ hne, TC.Regs.refEnv_op1_slotIn,
    TC.slotInLens, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2.1 = y.2.1 <;> simp [h1, h2, Matrix.one_apply]

private theorem outRegs_op1_slotOut_apply {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (s : Fin P.L) (A : CMatrix (TC.Dat k)) (x y : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :
    (LC.outRegs P S).op1 (.slotOut s) A x y =
      if x.1 = y.1 ∧ x.2.1 = y.2.1 then
        (TC.Lens.pi s ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option)).op A x.2.2 y.2.2
      else 0 := by
  have hne : (TC.Addr.slotOut s : TC.Addr P.L) ≠ .out := by simp
  rw [LC.outRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ hne, TC.Regs.refEnv_op1_slotOut,
    TC.slotOutLens, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2.1 = y.2.1 <;> simp [h1, h2, Matrix.one_apply]

private theorem outRegs_op1_ref_apply {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (A : CMatrix (TC.Dat k)) (x y : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :
    (LC.outRegs P S).op1 .ref A x y =
      if x.1 = y.1 ∧ x.2.2 = y.2.2 then
        ((1 : CMatrix (Fin 2)) ⊗ₖ (A ⊗ₖ (1 : CMatrix (Fin 2)))) x.2.1 y.2.1
      else 0 := by
  have hne : (TC.Addr.ref : TC.Addr P.L) ≠ .out := by simp
  rw [LC.outRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ hne, TC.Regs.refEnv_op1_ref,
    LC.refDataLens, TC.Lens.op_snd, TC.Lens.op_fst, TC.Lens.op_whole,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2.2 = y.2.2 <;> simp [h1, h2, Matrix.one_apply]

private theorem outRegs_op1_out_apply {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (A : CMatrix (TC.Dat k)) (x y : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :
    (LC.outRegs P S).op1 .out A x y =
      if x.2 = y.2 then (LC.outDataLens (Junk := P.Junk) S).op A x.1 y.1 else 0 := by
  rw [LC.outRegs, TC.Regs.cfg_op1_out, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : x.2 = y.2 <;> simp [h]

private theorem commute_pathProj_lens_op {k D : ℕ} (S : TC.Sectors k D)
    (p : TC.Path) (A : CMatrix (TC.Dat k)) :
    Commute (S.pathProj p) (S.lens.op A) := by
  rw [Commute, SemiconjBy, S.lens_op, TC.Sectors.pathProj, S.coreOp_mul_coreOp,
    S.coreOp_mul_coreOp, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.one_mul]

private theorem parityZ_unitary {k D : ℕ} (S : TC.Sectors k D) :
    (LC.parityZ S)ᴴ * LC.parityZ S = 1 := by
  rw [(LC.parityZ_isHermitian S).eq, LC.parityZ_mul_self]

private theorem outRegs_op1_ref_eq' {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (A : CMatrix (TC.Dat k)) :
    (LC.outRegs P S).op1 .ref A =
      LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k)
        ((1 : CMatrix (Fin 2 × Fin D)) ⊗ₖ
          ((1 : CMatrix (Fin 2)) ⊗ₖ (A ⊗ₖ (1 : CMatrix (Fin 2))))) := by
  have hne : (TC.Addr.ref : TC.Addr P.L) ≠ .out := by simp
  rw [LC.outRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ hne, TC.Regs.refEnv_op1_ref,
    LC.refDataLens, TC.Lens.op_snd, TC.Lens.op_fst, TC.Lens.op_whole]
  ext ⟨⟨o, z⟩, r, κ⟩ ⟨⟨o', z'⟩, r', κ'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, LC.outRefOp_apply,
    Prod.mk.injEq]
  by_cases hz : z = z' <;> by_cases hκ : κ = κ' <;> by_cases ho : o = o' <;> simp [hz, hκ, ho]

private theorem outRegs_op1_out_eq' {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (A : CMatrix (TC.Dat k)) :
    (LC.outRegs P S).op1 .out A =
      LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k)
        (((1 : CMatrix (Fin 2)) ⊗ₖ S.lens.op A) ⊗ₖ (1 : CMatrix (LC.Ref k))) := by
  rw [LC.outRegs, TC.Regs.cfg_op1_out, LC.outDataLens, TC.Lens.op_fst, TC.Lens.op_snd]
  ext ⟨⟨o, z⟩, r, κ⟩ ⟨⟨o', z'⟩, r', κ'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, LC.outRefOp_apply, Prod.mk.injEq]
  by_cases hz : z = z' <;> by_cases hκ : κ = κ' <;> by_cases hr : r = r' <;> simp [hz, hκ, hr]

private theorem commute_outRefOp_lift {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (O : CMatrix ((Fin 2 × Fin D) × LC.Ref k))
    (E : CMatrix (TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O)
      (LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ E)) := by
  rw [Commute, SemiconjBy]
  ext ⟨⟨o, z⟩, r, κ⟩ ⟨⟨o', z'⟩, r', κ'⟩
  have hL : (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O *
        LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ E)) ((o, z), r, κ) ((o', z'), r', κ') =
      if z = z' then O (o, r) (o', r') * E κ κ' else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (o', z') (fun oz _ hoz => Finset.sum_eq_zero fun rκ _ => by
      simp [LC.lift_apply, hoz]) (by simp)]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single r' (fun r'' _ hr'' => Finset.sum_eq_zero fun κ'' _ => by
      simp [LC.lift_apply, Matrix.kroneckerMap_apply, hr'']) (by simp)]
    rw [Finset.sum_eq_single κ (fun κ'' _ hκ'' => by
      simp [LC.outRefOp_apply, Ne.symm hκ'']) (by simp)]
    simp [LC.outRefOp_apply, LC.lift_apply, Matrix.kroneckerMap_apply]
  have hR : (LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ E) *
        LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O) ((o, z), r, κ) ((o', z'), r', κ') =
      if z = z' then O (o, r) (o', r') * E κ κ' else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (o, z) (fun oz _ hoz => Finset.sum_eq_zero fun rκ _ => by
      simp [LC.lift_apply, Ne.symm hoz]) (by simp)]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single r (fun r'' _ hr'' => Finset.sum_eq_zero fun κ'' _ => by
      simp [LC.lift_apply, Matrix.kroneckerMap_apply, Ne.symm hr'']) (by simp)]
    rw [Finset.sum_eq_single κ' (fun κ'' _ hκ'' => by
      simp [LC.outRefOp_apply, hκ'']) (by simp)]
    simp [LC.outRefOp_apply, LC.lift_apply, Matrix.kroneckerMap_apply, mul_comm]
  rw [hL, hR]

private theorem commute_outRefOp_devOut {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (des : Design (TC.Dat k))
    (O : CMatrix ((Fin 2 × Fin D) × LC.Ref k)) (r : SampleSeq P.L des) :
    Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O)
      (devOut P (LC.Ref k) (sampleDevice P.L des) r) := by
  rw [Commute, SemiconjBy]
  ext ⟨⟨o, z⟩, ref, κ⟩ ⟨⟨o', z'⟩, ref', κ'⟩
  have hL : (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O *
        devOut P (LC.Ref k) (sampleDevice P.L des) r) ((o, z), ref, κ) ((o', z'), ref', κ') =
      if z = z' then O (o, ref) (o', ref') * ∏ j, regKraus des (r j) (κ j) (κ' j) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (o', z') (fun oz _ hoz => Finset.sum_eq_zero fun rκ _ => by
      simp [devOut, Matrix.of_apply]; intro h1 _; exact absurd h1 hoz) (by simp)]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single ref' (fun r'' _ hr'' => Finset.sum_eq_zero fun κ'' _ => by
      simp [devOut, Matrix.of_apply, hr'']) (by simp)]
    rw [Finset.sum_eq_single κ (fun κ'' _ hκ'' => by
      simp [LC.outRefOp_apply, Ne.symm hκ'']) (by simp)]
    simp [LC.outRefOp_apply, devOut, Matrix.of_apply]
    rfl
  have hR : (devOut P (LC.Ref k) (sampleDevice P.L des) r *
        LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O) ((o, z), ref, κ) ((o', z'), ref', κ') =
      if z = z' then O (o, ref) (o', ref') * ∏ j, regKraus des (r j) (κ j) (κ' j) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (o, z) (fun oz _ hoz => Finset.sum_eq_zero fun rκ _ => by
      simp [devOut, Matrix.of_apply]; intro h1 _; exact absurd h1.symm hoz) (by simp)]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single ref (fun r'' _ hr'' => Finset.sum_eq_zero fun κ'' _ => by
      simp [devOut, Matrix.of_apply, Ne.symm hr'']) (by simp)]
    rw [Finset.sum_eq_single κ' (fun κ'' _ hκ'' => by
      simp [LC.outRefOp_apply, hκ'']) (by simp)]
    simp [LC.outRefOp_apply, devOut, Matrix.of_apply, mul_comm]
    rfl
  rw [hL, hR]

private theorem commute_outRefOp_op1_slot {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (O : CMatrix ((Fin 2 × Fin D) × LC.Ref k)) (s : Fin P.L) (A : CMatrix (TC.Dat k)) :
    Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O) ((LC.outRegs P S).op1 (.slotIn s) A) ∧
      Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O) ((LC.outRegs P S).op1 (.slotOut s) A) := by
  constructor
  · have hne : (TC.Addr.slotIn s : TC.Addr P.L) ≠ .out := by simp
    rw [LC.outRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ hne, TC.Regs.refEnv_op1_slotIn]
    exact commute_outRefOp_lift P O _
  · have hne : (TC.Addr.slotOut s : TC.Addr P.L) ≠ .out := by simp
    rw [LC.outRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ hne, TC.Regs.refEnv_op1_slotOut]
    exact commute_outRefOp_lift P O _

private theorem commute_outRefOp_markSignAt {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (O : CMatrix ((Fin 2 × Fin D) × LC.Ref k)) (s : Fin P.L) :
    Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O)
      (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s)) := by
  have h : LC.markSignAt (LC.Ref k) P.L k s =
      (1 : CMatrix (LC.Ref k)) ⊗ₖ Matrix.diagonal (fun κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) =>
        match κ s with | some (Sum.inl (.mark f _ _)) => (LC.flowSign f : ℂ) | _ => 0) := by
    ext ⟨r, κ⟩ ⟨r', κ'⟩
    simp only [LC.markSignAt, Matrix.diagonal_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Prod.mk.injEq]
    by_cases hr : r = r' <;> by_cases hκ : κ = κ' <;> simp [hr, hκ]
    rfl
  rw [h]
  exact commute_outRefOp_lift P O _

private theorem commute_outRefOp_weightedMarkSum_of_comm {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (O : CMatrix ((Fin 2 × Fin D) × LC.Ref k))
    (href : ∀ A : CMatrix (TC.Dat k),
      Commute O ((1 : CMatrix (Fin 2 × Fin D)) ⊗ₖ
        ((1 : CMatrix (Fin 2)) ⊗ₖ (A ⊗ₖ (1 : CMatrix (Fin 2))))))
    (hout : ∀ A : CMatrix (TC.Dat k),
      Commute O (((1 : CMatrix (Fin 2)) ⊗ₖ S.lens.op A) ⊗ₖ (1 : CMatrix (LC.Ref k))))
    (des : Design (TC.Dat k)) (a : ℝ) (r : SampleSeq P.L des) :
    Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O) (weightedMarkSum P S des a r) := by
  have hc_ref : ∀ A, Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O) ((LC.outRegs P S).op1 .ref A) :=
    fun A => by rw [outRegs_op1_ref_eq', Commute, SemiconjBy, LC.outRefOp_mul, LC.outRefOp_mul, (href A).eq]
  have hc_out : ∀ A, Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O) ((LC.outRegs P S).op1 .out A) :=
    fun A => by rw [outRegs_op1_out_eq', Commute, SemiconjBy, LC.outRefOp_mul, LC.outRefOp_mul, (hout A).eq]
  refine Commute.sum_right _ _ _ fun s _ => ?_
  have hc_in : ∀ A, Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O)
      ((LC.outRegs P S).op1 (.slotIn s) A) := fun A => (commute_outRefOp_op1_slot P S O s A).1
  have hc_B : Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O)
      ((LC.outRegs P S).bellAt .ref (.slotIn s)) := by
    rw [(LC.outRegs P S).bellAt_eq_sum_pauli (by simp)]
    exact Commute.smul_right (Commute.sum_right _ _ _ fun Q _ =>
      (hc_ref _).mul_right (hc_in _)) _
  have hc_F : Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O)
      ((LC.outRegs P S).bellAt .out (.slotOut s)) := by
    rw [(LC.outRegs P S).bellAt_eq_sum_pauli (by simp)]
    exact Commute.smul_right (Commute.sum_right _ _ _ fun Q _ =>
      (hc_out _).mul_right (commute_outRefOp_op1_slot P S O s _).2) _
  have hc_J : Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O)
      (Ji (LC.outRegs P S) des P.pattern a s r .ref) := by
    rw [Ji, sampleJ_eq_of_present (LC.outRegs P S) (by simp) (outRegs_op1_ref_one P S)]
    exact Commute.smul_right (((hc_in _).mul_right (hc_B.sub_right
      (Commute.smul_right (Commute.one_right _) _))).mul_right (hc_in _)) _
  exact ((commute_outRefOp_markSignAt P O s).mul_right hc_J).mul_right hc_F

private theorem commute_outRefOp_markUnweightedSum_of_comm {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (O : CMatrix ((Fin 2 × Fin D) × LC.Ref k))
    (href : ∀ A : CMatrix (TC.Dat k),
      Commute O ((1 : CMatrix (Fin 2 × Fin D)) ⊗ₖ
        ((1 : CMatrix (Fin 2)) ⊗ₖ (A ⊗ₖ (1 : CMatrix (Fin 2))))))
    (hout : ∀ A : CMatrix (TC.Dat k),
      Commute O (((1 : CMatrix (Fin 2)) ⊗ₖ S.lens.op A) ⊗ₖ (1 : CMatrix (LC.Ref k)))) :
    Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O) (markUnweightedSum P S) := by
  have hc_ref : ∀ A, Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O) ((LC.outRegs P S).op1 .ref A) :=
    fun A => by rw [outRegs_op1_ref_eq', Commute, SemiconjBy, LC.outRefOp_mul, LC.outRefOp_mul, (href A).eq]
  have hc_out : ∀ A, Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O) ((LC.outRegs P S).op1 .out A) :=
    fun A => by rw [outRegs_op1_out_eq', Commute, SemiconjBy, LC.outRefOp_mul, LC.outRefOp_mul, (hout A).eq]
  refine Commute.sum_right _ _ _ fun s _ => ?_
  have hc_B : Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O)
      ((LC.outRegs P S).bellAt .ref (.slotIn s)) := by
    rw [(LC.outRegs P S).bellAt_eq_sum_pauli (by simp)]
    exact Commute.smul_right (Commute.sum_right _ _ _ fun Q _ =>
      (hc_ref _).mul_right (commute_outRefOp_op1_slot P S O s _).1) _
  have hc_F : Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O)
      ((LC.outRegs P S).bellAt .out (.slotOut s)) := by
    rw [(LC.outRegs P S).bellAt_eq_sum_pauli (by simp)]
    exact Commute.smul_right (Commute.sum_right _ _ _ fun Q _ =>
      (hc_out _).mul_right (commute_outRefOp_op1_slot P S O s _).2) _
  exact ((commute_outRefOp_markSignAt P O s).mul_right
    (hc_B.sub_right (Commute.smul_right (Commute.one_right _) _))).mul_right hc_F

private theorem commute_botOut_weightedMarkSum {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (des : Design (TC.Dat k)) (a : ℝ) (r : SampleSeq P.L des) :
    Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S)) (weightedMarkSum P S des a r) :=
  commute_outRefOp_weightedMarkSum_of_comm P S (botOut S)
    (fun A => by
      rw [Commute, SemiconjBy, botOut, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul])
    (fun A => by
      rw [Commute, SemiconjBy, botOut, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        (commute_pathProj_lens_op S .bot A).eq])
    des a r

private theorem commute_botOut_markUnweightedSum {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D) :
    Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S)) (markUnweightedSum P S) :=
  commute_outRefOp_markUnweightedSum_of_comm P S (botOut S)
    (fun A => by
      rw [Commute, SemiconjBy, botOut, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul])
    (fun A => by
      rw [Commute, SemiconjBy, botOut, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        (commute_pathProj_lens_op S .bot A).eq])

private theorem commute_markCorr_botOut {k D : ℕ} (S : TC.Sectors k D) (θ : LC.Theta2 k) :
    Commute (LC.markCorr S θ) (botOut S) := by
  have h1 : (LC.markRot S θ + (1 - S.pathProj .bot)) * S.pathProj .bot =
      S.pathProj .bot * (LC.markRot S θ + (1 - S.pathProj .bot)) := by
    have hP : S.pathProj .bot * S.pathProj .bot = S.pathProj .bot := S.pathProj_mul_pathProj_self .bot
    have hW1 : S.pathProj .bot * LC.markRot S θ = LC.markRot S θ := by
      rw [LC.markRot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [TC.Sectors.pathProj, S.coreOp_mul_coreOp, Matrix.single_mul_single_same, one_mul, one_mul,
        Matrix.one_mul]
    have hW2 : LC.markRot S θ * S.pathProj .bot = LC.markRot S θ := by
      rw [LC.markRot, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [TC.Sectors.pathProj, S.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one, mul_one,
        Matrix.mul_one]
    rw [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, hP, hW1, hW2]
  have hsum : (Matrix.single (0 : Fin 2) 0 (1 : ℂ) : CMatrix (Fin 2)) +
      Matrix.single 1 1 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [Commute, SemiconjBy, LC.markCorr, botOut, ← hsum,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  congr 1
  have hs01 : (Matrix.single (0 : Fin 2) 0 (1 : ℂ) : CMatrix (Fin 2)) * Matrix.single 1 1 1 = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
  have hs10 : (Matrix.single (1 : Fin 2) 1 (1 : ℂ) : CMatrix (Fin 2)) * Matrix.single 0 0 1 = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
  rw [Matrix.add_kronecker, add_mul, mul_add, mul_add, add_mul, mul_add, mul_add]
  simp only [← Matrix.mul_kronecker_mul, Matrix.single_mul_single_same, hs01, hs10,
    mul_one, Matrix.one_mul, Matrix.zero_kronecker, add_zero, zero_add]
  rw [h1]

private theorem regKraus_commute_markSet {k : ℕ} (des : Design (TC.Dat k)) (x : SampleRec des)
    (c c' : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (hne : regKraus des x c c' ≠ 0) :
    isMarkRegA c = isMarkRegA c' := by
  cases x with
  | none =>
    simp only [regKraus, Matrix.diagonal_apply] at hne
    by_cases h : c = c'
    · rw [h]
    · simp [h] at hne
  | some p =>
    simp only [regKraus, Matrix.of_apply] at hne
    cases h1 : ordPart c with
    | none => simp [h1] at hne
    | some o1 =>
      cases h2 : ordPart c' with
      | none => simp [h1, h2] at hne
      | some o2 =>
        have hnm : ∀ d : Option (LC.Lab2 k ⊕ LC.Lab2 k), (ordPart d).isSome = true →
            isMarkRegA d = false := by
          intro d hd
          rcases d with _ | (l | l)
          · simp [ordPart] at hd
          · cases l <;> simp [ordPart, isMarkRegA, LC.Lab2.isMark] at hd ⊢
          · cases l <;> simp [ordPart, isMarkRegA] at hd ⊢
        rw [hnm c (by simp [h1]), hnm c' (by simp [h2])]

private theorem commute_markSetProj_devOut {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (des : Design (TC.Dat k))
    (M : Finset (Fin P.L)) (r : SampleSeq P.L des) :
    Commute (markSetProj (k := k) P M) (devOut P (LC.Ref k) (sampleDevice P.L des) r) := by
  rw [Commute, SemiconjBy, markSetProj]
  ext ω ω'
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [devOut, Matrix.of_apply]
  by_cases h : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1
  · rw [if_pos h]
    change (if markSet ω.2.2 = M then (1 : ℂ) else 0) *
        ∏ j : Fin P.L, regKraus des (r j) (ω.2.2 j) (ω'.2.2 j) =
      (∏ j : Fin P.L, regKraus des (r j) (ω.2.2 j) (ω'.2.2 j)) *
        (if markSet ω'.2.2 = M then 1 else 0)
    by_cases hprod : (∏ j : Fin P.L, regKraus des (r j) (ω.2.2 j) (ω'.2.2 j)) = 0
    · rw [hprod, mul_zero, zero_mul]
    · have heq : markSet ω.2.2 = markSet ω'.2.2 := by
        unfold markSet; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hj : regKraus des (r j) (ω.2.2 j) (ω'.2.2 j) ≠ 0 := fun h0 =>
          hprod (Finset.prod_eq_zero (Finset.mem_univ j) h0)
        rw [regKraus_commute_markSet des (r j) _ _ hj]
      rw [heq, mul_comm]
  · simp [h]

private theorem commute_markSetProj_outRefOp {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (M : Finset (Fin P.L))
    (O : CMatrix ((Fin 2 × Fin D) × LC.Ref k)) :
    Commute (markSetProj (k := k) P M) (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O) := by
  rw [Commute, SemiconjBy, markSetProj]
  ext ω ω'
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, LC.outRefOp_apply]
  by_cases h : ω.1.2 = ω'.1.2 ∧ ω.2.2 = ω'.2.2
  · rw [h.2]; exact mul_comm _ _
  · simp [h]

private theorem markSetProj_mul_eq_of_subset_zero {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (VA : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ)
    {M : Finset (Fin P.L)} (hM : ¬ M ⊆ markSlotsA P) :
    markSetProj (k := k) P M *ᵥ LC.final P VA VB ψ = 0 := by
  obtain ⟨s, hsM, hsA⟩ := Finset.not_subset.1 hM
  have hs_true : P.pattern s = true := by
    simp only [markSlotsA, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false] at hsA
    exact hsA
  funext ⟨⟨o, z⟩, r, κ⟩
  rw [markSetProj, Matrix.mulVec_diagonal, Pi.zero_apply]
  by_cases hκM : markSet κ = M
  · have hmark : isMarkRegA (κ s) = true := by
      have : s ∈ markSet κ := by rwa [hκM]
      exact (Finset.mem_filter.1 this).2
    have hfin0 : LC.final P VA VB ψ ((o, z), r, κ) = 0 := by
      by_cases hnone : ∃ j : Fin P.L, κ j = none
      · obtain ⟨j, hj⟩ := hnone
        exact LC.final_apply_of_eq_none P VA VB ψ (ω := ((o, z), r, κ)) hj
      · push Not at hnone
        have hex : ∀ j : Fin P.L, ∃ l, κ j = some l := fun j =>
          Option.ne_none_iff_exists'.1 (hnone j)
        let e : Fin P.L → LC.Lab2 k ⊕ LC.Lab2 k := fun j => (hex j).choose
        have hκeq : κ = fun j => some (e j) := funext fun j => (hex j).choose_spec
        rw [hκeq, LC.final_apply_some]
        have hes : ∃ l : LC.Lab2 k, e s = Sum.inl l := by
          have hcs : κ s = some (e s) := congrFun hκeq s
          rw [hcs] at hmark
          cases he : e s with
          | inl l => exact ⟨l, rfl⟩
          | inr _ => simp [he, isMarkRegA] at hmark
        obtain ⟨l, hl⟩ := hes
        have hslot0 : P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s (e s) = 0 := by
          simp [TC.Protocol.slotKraus, hs_true, hl, TC.Protocol.boxKraus_true_inl]
        have hpath0 : P.pathOp (TC.krausOf VA) (TC.krausOf VB) e = 0 := by
          have hpre : ∀ (t : ℕ) (ht : t ≤ P.L), (s : ℕ) < t →
              P.prefixOp (TC.krausOf VA) (TC.krausOf VB) e t = 0 := by
            intro t ht hst
            induction t with
            | zero => omega
            | succ t ih =>
              rw [TC.Protocol.prefixOp_succ P _ _ e ht]
              by_cases hts : (s : ℕ) = t
              · have : ⟨t, ht⟩ = s := Fin.ext hts.symm
                rw [this, TC.Protocol.stepOp, hslot0, Matrix.zero_kronecker,
                  Matrix.mul_zero, Matrix.zero_mul]
              · rw [ih (Nat.le_of_succ_le ht) (by omega), Matrix.mul_zero]
          exact hpre P.L le_rfl s.isLt
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [TC.Protocol.kraus_apply, hpath0]
    rw [hfin0, mul_zero]
  · simp [hκM]

private theorem regKraus_commute_markSign_op {k : ℕ} (des : Design (TC.Dat k)) (x : SampleRec des)
    (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
    (hM : ∀ c c', M c c' ≠ 0 → (∃ f u v, c = some (Sum.inl (.mark f u v))) ∧
      (∃ f' u' v', c' = some (Sum.inl (.mark f' u' v')))) :
    Commute (regKraus des x) M := by
  rw [Commute, SemiconjBy]
  ext c c'
  rw [Matrix.mul_apply, Matrix.mul_apply]
  cases x with
  | none =>
    rw [regKraus]
    rw [Finset.sum_eq_single c (fun m _ hm => by simp [Matrix.diagonal_apply_ne _ (Ne.symm hm)]) (by simp)]
    rw [Finset.sum_eq_single c' (fun m _ hm => by simp [Matrix.diagonal_apply_ne _ hm]) (by simp)]
    simp only [Matrix.diagonal_apply_eq]
    by_cases h0 : M c c' = 0
    · simp [h0]
    · obtain ⟨⟨f, u, v, rfl⟩, ⟨f', u', v', rfl⟩⟩ := hM c c' h0
      simp [ordPart]
  | some p =>
    have hL : ∀ m, regKraus des (some p) c m * M m c' = 0 := fun m => by
      by_cases h0 : M m c' = 0
      · rw [h0, mul_zero]
      · obtain ⟨⟨f, u, v, rfl⟩, _⟩ := hM m c' h0
        have : regKraus des (some p) c (some (Sum.inl (.mark f u v))) = 0 := by
          simp [regKraus, ordPart]
        rw [this, zero_mul]
    have hR : ∀ m, M c m * regKraus des (some p) m c' = 0 := fun m => by
      by_cases h0 : M c m = 0
      · rw [h0, zero_mul]
      · obtain ⟨_, ⟨f', u', v', rfl⟩⟩ := hM c m h0
        have : regKraus des (some p) (some (Sum.inl (.mark f' u' v'))) c' = 0 := by
          simp [regKraus, ordPart]
        rw [this, mul_zero]
    simp [hL, hR]

private theorem markSignAt_eq_diagonal {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (s : Fin P.L) :
    LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) =
      Matrix.diagonal fun ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
        match ω.2.2 s with
        | some (Sum.inl (.mark f _ _)) => (LC.flowSign f : ℂ)
        | _ => 0 := by
  ext ω ω'
  rw [LC.lift_apply, LC.markSignAt, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h1 : ω.1 = ω'.1
  · by_cases h2 : ω.2.1 = ω'.2.1
    · by_cases h3 : ω.2.2 = ω'.2.2
      · have hω : ω = ω' := Prod.ext h1 (Prod.ext h2 h3)
        rw [if_pos h1, if_pos (Prod.ext h2 h3), if_pos hω, h3]
        rfl
      · have hω : ω ≠ ω' := fun heq => h3 (by rw [heq])
        have hp : (ω.2.1, ω.2.2) ≠ (ω'.2.1, ω'.2.2) := fun heq => h3 (congrArg Prod.snd heq)
        simp [h1, hp, hω]
    · have hω : ω ≠ ω' := fun heq => h2 (by rw [heq])
      have hp : (ω.2.1, ω.2.2) ≠ (ω'.2.1, ω'.2.2) := fun heq => h2 (congrArg Prod.fst heq)
      simp [h1, hp, hω]
  · have hω : ω ≠ ω' := fun heq => h1 (by rw [heq])
    simp [h1, hω]

private theorem markSignAt_commute_op1_slot {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (s : Fin P.L) (A : CMatrix (TC.Dat k)) :
    Commute (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s))
      ((LC.outRegs P S).op1 (.slotIn s) A) ∧
    Commute (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s))
      ((LC.outRegs P S).op1 (.slotOut s) A) := by
  constructor
  · rw [Commute, SemiconjBy, markSignAt_eq_diagonal]
    ext ω ω'; rw [Matrix.diagonal_mul, Matrix.mul_diagonal, outRegs_op1_slotIn_apply]
    by_cases h1 : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1
    · rw [if_pos h1, TC.Lens.op_apply]
      cases hl : (TC.Lens.pi s ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option)).link ω.2.2 ω'.2.2 with
      | none => simp
      | some p =>
        simp only [TC.Lens.link, TC.Lens.pi] at hl
        cases hx : ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (ω.2.2 s) <;>
          cases hy : ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (ω'.2.2 s) <;>
          simp only [hx, hy] at hl
        · exact absurd hl (by simp)
        · exact absurd hl (by simp)
        · exact absurd hl (by simp)
        · split_ifs at hl with hset
          have hys := congrFun hset s; simp only [Function.update_self] at hys; rw [← hys]
          cases hxj : ω.2.2 s with
          | none => simp [hxj, TC.Lens.option, TC.Lens.sum, TC.HasData.inField] at hx
          | some xx => cases xx with
            | inl ll =>
              cases ll <;> simp [hxj, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField] at hx ⊢
              exact mul_comm _ _
            | inr ll =>
              cases ll <;> simp [TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField]
    · simp [h1]
  · rw [Commute, SemiconjBy, markSignAt_eq_diagonal]
    ext ω ω'; rw [Matrix.diagonal_mul, Matrix.mul_diagonal, outRegs_op1_slotOut_apply]
    by_cases h1 : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1
    · rw [if_pos h1, TC.Lens.op_apply]
      cases hl : (TC.Lens.pi s ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option)).link ω.2.2 ω'.2.2 with
      | none => simp
      | some p =>
        simp only [TC.Lens.link, TC.Lens.pi] at hl
        cases hx : ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (ω.2.2 s) <;>
          cases hy : ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (ω'.2.2 s) <;>
          simp only [hx, hy] at hl
        · exact absurd hl (by simp)
        · exact absurd hl (by simp)
        · exact absurd hl (by simp)
        · split_ifs at hl with hset
          have hys := congrFun hset s; simp only [Function.update_self] at hys; rw [← hys]
          cases hxj : ω.2.2 s with
          | none => simp [hxj, TC.Lens.option, TC.Lens.sum, TC.HasData.outField] at hx
          | some xx => cases xx with
            | inl ll =>
              cases ll <;> simp [hxj, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField] at hx ⊢
              exact mul_comm _ _
            | inr ll =>
              cases ll <;> simp [TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField]
    · simp [h1]

private theorem markSignAt_commute_bell_pair {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D) (s : Fin P.L) :
    Commute (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s))
      ((LC.outRegs P S).bellAt .ref (.slotIn s)) ∧
    Commute (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s))
      ((LC.outRegs P S).bellAt .out (.slotOut s)) := by
  constructor
  · rw [(LC.outRegs P S).bellAt_eq_sum_pauli (by simp)]
    refine Commute.smul_right (Commute.sum_right _ _ _ fun Q _ => ?_) _
    have hc1 : Commute (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s)) ((LC.outRegs P S).op1 .ref (LC.pauli Q)) := by
      rw [outRegs_op1_ref_eq']
      exact (commute_outRefOp_markSignAt P _ s).symm
    exact hc1.mul_right (markSignAt_commute_op1_slot P S s _).1
  · rw [(LC.outRegs P S).bellAt_eq_sum_pauli (by simp)]
    refine Commute.smul_right (Commute.sum_right _ _ _ fun Q _ => ?_) _
    have hc1 : Commute (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s)) ((LC.outRegs P S).op1 .out (LC.pauli Q)) := by
      rw [outRegs_op1_out_eq']
      exact (commute_outRefOp_markSignAt P _ s).symm
    exact hc1.mul_right (markSignAt_commute_op1_slot P S s _).2

private theorem commute_markSetProj_op1_any {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (M : Finset (Fin P.L)) (s : Fin P.L) (a : TC.Addr P.L) (A : CMatrix (TC.Dat k))
    (ha : a = .ref ∨ a = .out ∨ a = .slotIn s ∨ a = .slotOut s) :
    Commute (markSetProj (k := k) P M) ((LC.outRegs P S).op1 a A) := by
  rw [Commute, SemiconjBy, markSetProj]
  ext x y
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  suffices hkeep : (LC.outRegs P S).op1 a A x y ≠ 0 → markSet x.2.2 = markSet y.2.2 by
    by_cases h0 : (LC.outRegs P S).op1 a A x y = 0
    · simp [h0]
    · rw [hkeep h0]; exact mul_comm _ _
  intro hxy
  rcases ha with rfl | rfl | rfl | rfl
  · rw [outRegs_op1_ref_apply] at hxy
    by_cases h : x.1 = y.1 ∧ x.2.2 = y.2.2
    · rw [h.2]
    · simp [h] at hxy
  · rw [outRegs_op1_out_apply] at hxy
    by_cases h : x.2 = y.2
    · rw [h]
    · simp [h] at hxy
  · rw [outRegs_op1_slotIn_apply] at hxy
    by_cases h : x.1 = y.1 ∧ x.2.1 = y.2.1
    · rw [if_pos h, TC.Lens.op_apply] at hxy
      cases hl : (TC.Lens.pi s ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option)).link x.2.2 y.2.2 with
      | none => simp [hl] at hxy
      | some p =>
        unfold markSet; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [TC.Lens.link, TC.Lens.pi] at hl
        cases hx : ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (x.2.2 s) <;>
          cases hy : ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (y.2.2 s) <;>
          simp only [hx, hy] at hl
        · exact absurd hl (by simp)
        · exact absurd hl (by simp)
        · exact absurd hl (by simp)
        · split_ifs at hl with hset
          by_cases hjs : j = s
          · subst hjs
            have hys := congrFun hset j; simp only [Function.update_self] at hys; rw [← hys]
            cases hxj : x.2.2 j with
            | none => simp [hxj, TC.Lens.option, TC.Lens.sum, TC.HasData.inField] at hx
            | some xx => cases xx with
              | inl ll => cases ll <;> simp [hxj, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField, isMarkRegA, LC.Lab2.isMark] at hx ⊢
              | inr ll => cases ll <;> simp [hxj, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField, isMarkRegA] at hx ⊢
          · have := congrFun hset j; simp only [Function.update_of_ne hjs] at this; rw [this]
    · simp [h] at hxy
  · rw [outRegs_op1_slotOut_apply] at hxy
    by_cases h : x.1 = y.1 ∧ x.2.1 = y.2.1
    · rw [if_pos h, TC.Lens.op_apply] at hxy
      cases hl : (TC.Lens.pi s ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option)).link x.2.2 y.2.2 with
      | none => simp [hl] at hxy
      | some p =>
        unfold markSet; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [TC.Lens.link, TC.Lens.pi] at hl
        cases hx : ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (x.2.2 s) <;>
          cases hy : ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (y.2.2 s) <;>
          simp only [hx, hy] at hl
        · exact absurd hl (by simp)
        · exact absurd hl (by simp)
        · exact absurd hl (by simp)
        · split_ifs at hl with hset
          by_cases hjs : j = s
          · subst hjs
            have hys := congrFun hset j; simp only [Function.update_self] at hys; rw [← hys]
            cases hxj : x.2.2 j with
            | none => simp [hxj, TC.Lens.option, TC.Lens.sum, TC.HasData.outField] at hx
            | some xx => cases xx with
              | inl ll => cases ll <;> simp [hxj, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField, isMarkRegA, LC.Lab2.isMark] at hx ⊢
              | inr ll => cases ll <;> simp [hxj, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField, isMarkRegA] at hx ⊢
          · have := congrFun hset j; simp only [Function.update_of_ne hjs] at this; rw [this]
    · simp [h] at hxy

private theorem commute_markSetProj_markSignAt {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (M : Finset (Fin P.L)) (s : Fin P.L) :
    Commute (markSetProj (k := k) P M) (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s)) := by
  rw [markSetProj, markSignAt_eq_diagonal, Commute, SemiconjBy,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext ω; ring

private theorem commute_markSetProj_markUnweightedSum {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (M : Finset (Fin P.L)) :
    Commute (markSetProj (k := k) P M) (markUnweightedSum P S) := by
  refine Commute.sum_right _ _ _ fun s _ => ?_
  have hcB : Commute (markSetProj (k := k) P M) ((LC.outRegs P S).bellAt .ref (.slotIn s)) := by
    rw [(LC.outRegs P S).bellAt_eq_sum_pauli (by simp)]
    exact Commute.smul_right (Commute.sum_right _ _ _ fun Q _ =>
      (commute_markSetProj_op1_any P S M s .ref _ (by simp)).mul_right
        (commute_markSetProj_op1_any P S M s (.slotIn s) _ (by simp))) _
  have hcF : Commute (markSetProj (k := k) P M) ((LC.outRegs P S).bellAt .out (.slotOut s)) := by
    rw [(LC.outRegs P S).bellAt_eq_sum_pauli (by simp)]
    exact Commute.smul_right (Commute.sum_right _ _ _ fun Q _ =>
      (commute_markSetProj_op1_any P S M s .out _ (by simp)).mul_right
        (commute_markSetProj_op1_any P S M s (.slotOut s) _ (by simp))) _
  exact ((commute_markSetProj_markSignAt P M s).mul_right
    (hcB.sub_right (Commute.smul_right (Commute.one_right _) _))).mul_right hcF

private theorem commute_markSetProj_weightedMarkSum {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (M : Finset (Fin P.L)) (des : Design (TC.Dat k)) (a : ℝ) (r : SampleSeq P.L des) :
    Commute (markSetProj (k := k) P M) (weightedMarkSum P S des a r) := by
  refine Commute.sum_right _ _ _ fun s _ => ?_
  have hc_in := commute_markSetProj_op1_any P S M s (.slotIn s) (Cu des P.pattern a s r) (by simp)
  have hcB : Commute (markSetProj (k := k) P M) ((LC.outRegs P S).bellAt .ref (.slotIn s)) := by
    rw [(LC.outRegs P S).bellAt_eq_sum_pauli (by simp)]
    exact Commute.smul_right (Commute.sum_right _ _ _ fun Q _ =>
      (commute_markSetProj_op1_any P S M s .ref _ (by simp)).mul_right
        (commute_markSetProj_op1_any P S M s (.slotIn s) _ (by simp))) _
  have hcF : Commute (markSetProj (k := k) P M) ((LC.outRegs P S).bellAt .out (.slotOut s)) := by
    rw [(LC.outRegs P S).bellAt_eq_sum_pauli (by simp)]
    exact Commute.smul_right (Commute.sum_right _ _ _ fun Q _ =>
      (commute_markSetProj_op1_any P S M s .out _ (by simp)).mul_right
        (commute_markSetProj_op1_any P S M s (.slotOut s) _ (by simp))) _
  have hcJ : Commute (markSetProj (k := k) P M) (Ji (LC.outRegs P S) des P.pattern a s r .ref) := by
    rw [Ji, sampleJ_eq_of_present (LC.outRegs P S) (by simp) (outRegs_op1_ref_one P S)]
    exact Commute.smul_right ((hc_in.mul_right (hcB.sub_right
      (Commute.smul_right (Commute.one_right _) _))).mul_right hc_in) _
  exact ((commute_markSetProj_markSignAt P M s).mul_right hcJ).mul_right hcF

private theorem sector_sum_inner_eq {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (T : CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)))
    (hT : ∀ M : Finset (Fin P.L), Commute (markSetProj (k := k) P M) T)
    (u : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    star (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) *ᵥ u) ⬝ᵥ (T *ᵥ u) =
      ∑ M : Finset (Fin P.L),
        star (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) *ᵥ
            (markSetProj (k := k) P M *ᵥ u)) ⬝ᵥ
          (T *ᵥ (markSetProj (k := k) P M *ᵥ u)) := by
  set Zp := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S)
  have hsplit : u = ∑ M : Finset (Fin P.L), markSetProj (k := k) P M *ᵥ u := by
    rw [← Matrix.sum_mulVec, sum_markSetProj, Matrix.one_mulVec]
  conv_lhs => rw [hsplit]
  rw [Matrix.mulVec_sum, Matrix.mulVec_sum, star_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [dotProduct_sum, Finset.sum_eq_single M]
  · intro M' _ hne
    have h1 : Zp *ᵥ (markSetProj (k := k) P M *ᵥ u) = markSetProj (k := k) P M *ᵥ (Zp *ᵥ u) := by
      rw [Matrix.mulVec_mulVec,
        (commute_markSetProj_outRefOp P M (LC.parityZ S)).symm.eq, ← Matrix.mulVec_mulVec]
    have h2 : T *ᵥ (markSetProj (k := k) P M' *ᵥ u) = markSetProj (k := k) P M' *ᵥ (T *ᵥ u) := by
      rw [Matrix.mulVec_mulVec, ← (hT M').eq, ← Matrix.mulVec_mulVec]
    rw [h1, h2, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      (markSetProj_isHermitian P M).eq, markSetProj_mul_of_ne P hne.symm,
      Matrix.zero_mulVec, dotProduct_zero]
  · simp

private theorem commute_devOut_markSign_op1 {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (des : Design (TC.Dat k)) (r : SampleSeq P.L des) (s : Fin P.L) (A : CMatrix (TC.Dat k)) :
    Commute (devOut P (LC.Ref k) (sampleDevice P.L des) r)
      (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) * (LC.outRegs P S).op1 (.slotIn s) A) ∧
    Commute (devOut P (LC.Ref k) (sampleDevice P.L des) r)
      (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) * (LC.outRegs P S).op1 (.slotOut s) A) := by
  have hdev_eq : ∀ (E : Fin P.L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
      (∀ j, Commute (regKraus des (r j)) (E j)) →
      Commute (devOut P (LC.Ref k) (sampleDevice P.L des) r)
        (LC.lift P (LC.envProd (LC.Ref k) P.L E)) := by
    intro E hE
    rw [Commute, SemiconjBy]
    ext ⟨⟨o, z⟩, ref, κ⟩ ⟨⟨o', z'⟩, ref', κ'⟩
    by_cases h1 : (o = o' ∧ z = z') ∧ ref = ref'
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
      have hL_eq : (devOut P (LC.Ref k) (sampleDevice P.L des) r *
            LC.lift P (LC.envProd (LC.Ref k) P.L E)) ((o, z), ref, κ) ((o, z), ref, κ') =
          ∏ j, (regKraus des (r j) * E j) (κ j) (κ' j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (o, z) (fun oz _ hoz => Finset.sum_eq_zero fun rκ _ => by
          simp [devOut, Matrix.of_apply]; intro h1 _; exact absurd h1.symm hoz) (by simp)]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single ref (fun r'' _ hr'' => Finset.sum_eq_zero fun κ'' _ => by
          simp [devOut, Matrix.of_apply, Ne.symm hr'']) (by simp)]
        simp only [devOut, Matrix.of_apply, LC.lift_apply, LC.envProd_apply, and_self,
          ↓reduceIte, Matrix.mul_apply]
        rw [Fintype.prod_sum]
        exact Finset.sum_congr rfl fun κ'' _ => Finset.prod_mul_distrib.symm
      have hR_eq : (LC.lift P (LC.envProd (LC.Ref k) P.L E) *
            devOut P (LC.Ref k) (sampleDevice P.L des) r) ((o, z), ref, κ) ((o, z), ref, κ') =
          ∏ j, (E j * regKraus des (r j)) (κ j) (κ' j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (o, z) (fun oz _ hoz => Finset.sum_eq_zero fun rκ _ => by
          simp [LC.lift_apply, Ne.symm hoz]) (by simp)]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single ref (fun r'' _ hr'' => Finset.sum_eq_zero fun κ'' _ => by
          simp [LC.lift_apply, LC.envProd_apply, Ne.symm hr'']) (by simp)]
        simp only [devOut, Matrix.of_apply, LC.lift_apply, LC.envProd_apply, and_self,
          ↓reduceIte, Matrix.mul_apply]
        rw [Fintype.prod_sum]
        exact Finset.sum_congr rfl fun κ'' _ => Finset.prod_mul_distrib.symm
      rw [hL_eq, hR_eq]
      exact Finset.prod_congr rfl fun j _ => by rw [(hE j).eq]
    · have hL0 : (devOut P (LC.Ref k) (sampleDevice P.L des) r *
            LC.lift P (LC.envProd (LC.Ref k) P.L E)) ((o, z), ref, κ) ((o', z'), ref', κ') = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun ⟨⟨o'', z''⟩, r'', κ''⟩ _ => ?_
        by_cases ha : (o = o'' ∧ z = z'') ∧ ref = r''
        · by_cases hb : (o'', z'') = (o', z')
          · have hneq : r'' ≠ ref' := fun hc => h1 ⟨⟨ha.1.1.trans (congrArg Prod.fst hb),
              ha.1.2.trans (congrArg Prod.snd hb)⟩, ha.2.trans hc⟩
            simp [LC.lift_apply, LC.envProd_apply, hb, hneq]
          · simp [LC.lift_apply, hb]
        · simp [devOut, Matrix.of_apply, ha]
      have hR0 : (LC.lift P (LC.envProd (LC.Ref k) P.L E) *
            devOut P (LC.Ref k) (sampleDevice P.L des) r) ((o, z), ref, κ) ((o', z'), ref', κ') = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun ⟨⟨o'', z''⟩, r'', κ''⟩ _ => ?_
        by_cases ha : (o, z) = (o'', z'')
        · by_cases hb : ref = r''
          · have hneq : ¬((o'' = o' ∧ z'' = z') ∧ r'' = ref') := fun hc =>
              h1 ⟨⟨(congrArg Prod.fst ha).trans hc.1.1, (congrArg Prod.snd ha).trans hc.1.2⟩,
                hb.trans hc.2⟩
            simp [devOut, Matrix.of_apply, hneq]
          · simp [LC.lift_apply, LC.envProd_apply, ha, hb]
        · simp [LC.lift_apply, ha]
      rw [hL0, hR0]
  let msReg : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) := Matrix.diagonal fun c =>
    match c with | some (Sum.inl (.mark f _ _)) => (LC.flowSign f : ℂ) | _ => 0
  have hms_eq : LC.markSignAt (LC.Ref k) P.L k s =
      LC.envProd (LC.Ref k) P.L fun j => if j = s then msReg else 1 := by
    ext ⟨ref, κ⟩ ⟨ref', κ'⟩
    rw [LC.markSignAt, Matrix.diagonal_apply, LC.envProd_apply]
    by_cases hr : ref = ref'
    · subst hr; simp only [↓reduceIte, Prod.mk.injEq, true_and]
      by_cases hκ : κ = κ'
      · subst hκ; rw [if_pos rfl, Finset.prod_eq_single s]
        · simp [msReg]; rfl
        · intro i _ hi; simp [hi]
        · simp
      · rw [if_neg hκ]
        have ⟨j, hj⟩ : ∃ j, κ j ≠ κ' j := by by_contra h; push Not at h; exact hκ (funext h)
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        by_cases hjs : j = s
        · subst hjs; simp [msReg, hj]
        · simp [hjs, Matrix.one_apply_ne hj]
    · simp [hr]
  have hpi : ∀ (ℓ : TC.Lens (Option (LC.Lab2 k ⊕ LC.Lab2 k)) (TC.Dat k)),
      (1 : CMatrix (LC.Ref k)) ⊗ₖ (TC.Lens.pi s ℓ).op A =
        LC.envProd (LC.Ref k) P.L fun j => if j = s then ℓ.op A else 1 := by
    intro ℓ
    ext ⟨ref, κ⟩ ⟨ref', κ'⟩
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply, LC.envProd_apply]
    by_cases hr : ref = ref'
    · subst hr; simp only [↓reduceIte, one_mul, TC.Lens.op_apply]
      by_cases hall : ∀ i : Fin P.L, i ≠ s → κ i = κ' i
      · rw [Finset.prod_eq_single s (fun i _ hi => by simp [hi, Matrix.one_apply, hall i hi]) (by simp)]
        simp only [↓reduceIte]
        cases h1 : ℓ.get (κ s) <;> cases h2 : ℓ.get (κ' s)
        · simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.pi, h1]
        · simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.pi, h1]
        · simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.pi, h1, h2]
        · rename_i v v'
          simp only [TC.Lens.op_apply, TC.Lens.link, TC.Lens.pi, h1, h2]
          by_cases hs : ℓ.set (κ s) v' = κ' s
          · have hs' : Function.update κ s (ℓ.set (κ s) v') = κ' := funext fun i => by
              by_cases hi : i = s
              · subst hi; simp [hs]
              · simp [Function.update_of_ne hi, hall i hi]
            rw [if_pos hs', Option.elim_some, if_pos hs, Option.elim_some]
          · have hs' : Function.update κ s (ℓ.set (κ s) v') ≠ κ' := fun heq => hs (by
              have := congrFun heq s; simpa using this)
            rw [if_neg hs', Option.elim_none, if_neg hs, Option.elim_none]
      · push Not at hall; obtain ⟨i, hi, hne⟩ := hall
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, Matrix.one_apply_ne hne])]
        cases h1 : ℓ.get (κ s) <;> cases h2 : ℓ.get (κ' s)
        · simp [TC.Lens.link, TC.Lens.pi, h1]
        · simp [TC.Lens.link, TC.Lens.pi, h1]
        · simp [TC.Lens.link, TC.Lens.pi, h1, h2]
        · simp only [TC.Lens.link, TC.Lens.pi, h1, h2]
          rw [if_neg (fun heq => hne (by have := congrFun heq i; simpa [Function.update_of_ne hi] using this))]
          rfl
    · simp [hr]
  constructor
  · have hprod : LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) * (LC.outRegs P S).op1 (.slotIn s) A =
        LC.lift P (LC.envProd (LC.Ref k) P.L fun j =>
          if j = s then msReg * ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op A
          else 1) := by
      have hne : (TC.Addr.slotIn s : TC.Addr P.L) ≠ .out := by simp
      rw [hms_eq, LC.outRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ hne, TC.Regs.refEnv_op1_slotIn,
        TC.slotInLens, hpi]
      change LC.lift P _ * LC.lift P _ = _
      rw [← LC.lift_mul, LC.envProd_mul]
      congr 2; funext j; by_cases hj : j = s <;> simp [hj]
    rw [hprod]
    refine hdev_eq _ fun j => ?_
    by_cases hj : j = s
    · simp only [hj, ↓reduceIte]
      refine regKraus_commute_markSign_op des (r s) _ fun c c' h0 => ?_
      rw [Matrix.diagonal_mul] at h0
      have hc : ∃ f u v, c = some (Sum.inl (.mark f u v)) := by
        rcases c with _ | (l | l)
        · simp at h0
        · cases l with
          | mark f u v => exact ⟨f, u, v, rfl⟩
          | _ => simp at h0
        · simp at h0
      obtain ⟨f, u, v, rfl⟩ := hc
      refine ⟨⟨f, u, v, rfl⟩, ?_⟩
      rcases c' with _ | (l' | l')
      · simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField] at h0
      · cases l' with
        | mark f' u' v' => exact ⟨f', u', v', rfl⟩
        | _ => simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField] at h0
      · cases l' <;> simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField] at h0
    · simp [hj, Commute.one_right]
  · have hprod : LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) * (LC.outRegs P S).op1 (.slotOut s) A =
        LC.lift P (LC.envProd (LC.Ref k) P.L fun j =>
          if j = s then msReg * ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).op A
          else 1) := by
      have hne : (TC.Addr.slotOut s : TC.Addr P.L) ≠ .out := by simp
      rw [hms_eq, LC.outRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ hne, TC.Regs.refEnv_op1_slotOut,
        TC.slotOutLens, hpi]
      change LC.lift P _ * LC.lift P _ = _
      rw [← LC.lift_mul, LC.envProd_mul]
      congr 2; funext j; by_cases hj : j = s <;> simp [hj]
    rw [hprod]
    refine hdev_eq _ fun j => ?_
    by_cases hj : j = s
    · simp only [hj, ↓reduceIte]
      refine regKraus_commute_markSign_op des (r s) _ fun c c' h0 => ?_
      rw [Matrix.diagonal_mul] at h0
      have hc : ∃ f u v, c = some (Sum.inl (.mark f u v)) := by
        rcases c with _ | (l | l)
        · simp at h0
        · cases l with
          | mark f u v => exact ⟨f, u, v, rfl⟩
          | _ => simp at h0
        · simp at h0
      obtain ⟨f, u, v, rfl⟩ := hc
      refine ⟨⟨f, u, v, rfl⟩, ?_⟩
      rcases c' with _ | (l' | l')
      · simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField] at h0
      · cases l' with
        | mark f' u' v' => exact ⟨f', u', v', rfl⟩
        | _ => simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField] at h0
      · cases l' <;> simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField] at h0
    · simp [hj, Commute.one_right]

private theorem commute_devOut_markSign_op1_one {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (des : Design (TC.Dat k)) (r : SampleSeq P.L des) (s : Fin P.L) :
    Commute (devOut P (LC.Ref k) (sampleDevice P.L des) r)
      (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s)) := by
  have h1 : LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) * (LC.outRegs P S).op1 (.slotIn s) 1 =
      LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) := by
    rw [markSignAt_eq_diagonal]
    ext ω ω'; rw [Matrix.diagonal_mul, outRegs_op1_slotIn_apply, Matrix.diagonal_apply]
    cases h : ω.2.2 s with
    | none => simp
    | some x =>
      cases x with
      | inl l =>
        cases l with
        | mark f u v =>
          by_cases hω : ω = ω'
          · subst hω
            have hget : (TC.Lens.pi s ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option)).get ω.2.2 = some u := by
              simp [TC.Lens.pi, h, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField]
            have hset : (TC.Lens.pi s ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option)).set ω.2.2 u = ω.2.2 := funext fun j => by
              by_cases hj : j = s
              · subst hj; simp [TC.Lens.pi, h, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField]
              · simp [TC.Lens.pi, Function.update_of_ne hj]
            simp [TC.Lens.op_apply, TC.Lens.link_of_get hget hget, hset]
          · rw [if_neg hω]
            by_cases h1 : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1
            · rw [if_pos h1, TC.Lens.op_apply]
              cases hl : (TC.Lens.pi s ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option)).link ω.2.2 ω'.2.2 with
              | none => simp
              | some p =>
                simp only [TC.Lens.link, TC.Lens.pi] at hl
                have hget1 : ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (ω.2.2 s) = some u := by
                  simp [h, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField]
                cases hget2 : ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).get (ω'.2.2 s) with
                | none => simp [hget1, hget2] at hl
                | some u' =>
                  simp only [hget1, hget2] at hl
                  have hset : Function.update ω.2.2 s (((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).set (ω.2.2 s) u') = ω'.2.2 := by by_contra hne'; simp [hne'] at hl
                  have hu : u ≠ u' := fun heq => by
                    subst heq
                    have hself : Function.update ω.2.2 s (((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option).set (ω.2.2 s) u) = ω.2.2 := funext fun j => by
                      by_cases hj : j = s
                      · subst hj; simp [h, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField]
                      · simp [Function.update_of_ne hj]
                    exact hω (Prod.ext h1.1 (Prod.ext h1.2 (hself.symm.trans hset)))
                  simp only [hset, ↓reduceIte, Option.some.injEq] at hl
                  simp only [Option.elim_some, ← hl, Matrix.one_apply_ne hu, mul_zero]
            · simp [h1]
        | _ => simp
      | inr _ => simp
  rw [← h1]
  exact (commute_devOut_markSign_op1 P S des r s 1).1

set_option maxHeartbeats 800000 in
private theorem commute_devOut_markUnweightedSum {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (des : Design (TC.Dat k)) (r : SampleSeq P.L des) :
    Commute (devOut P (LC.Ref k) (sampleDevice P.L des) r) (markUnweightedSum P S) := by
  let D_r := devOut P (LC.Ref k) (sampleDevice P.L des) r
  let σ := fun s : Fin P.L => LC.lift P (LC.markSignAt (LC.Ref k) P.L k s)
  have hσ_cube : ∀ s, σ s * (σ s * σ s) = σ s := fun s => by
    ext ω ω'
    simp only [σ, markSignAt_eq_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h
    · subst h
      cases ω.2.2 s with
      | none => simp
      | some x => cases x with
        | inl l => cases l with
          | mark f _ _ => fin_cases f <;> simp [LC.flowSign]
          | _ => simp
        | inr _ => simp
    · rfl
  have hdev_ref : ∀ A, Commute D_r ((LC.outRegs P S).op1 .ref A) := fun A => by
    rw [outRegs_op1_ref_eq']
    exact (commute_outRefOp_devOut P des _ r).symm
  have hdev_out : ∀ A, Commute D_r ((LC.outRegs P S).op1 .out A) := fun A => by
    rw [outRegs_op1_out_eq']
    exact (commute_outRefOp_devOut P des _ r).symm
  refine Commute.sum_right _ _ _ fun s _ => ?_
  have hcσ_B := (markSignAt_commute_bell_pair P S s).1
  have hcσ_ref : ∀ A, Commute (σ s) ((LC.outRegs P S).op1 .ref A) := fun A => by
    rw [outRegs_op1_ref_eq']; exact (commute_outRefOp_markSignAt P _ s).symm
  have hcσ_out : ∀ A, Commute (σ s) ((LC.outRegs P S).op1 .out A) := fun A => by
    rw [outRegs_op1_out_eq']; exact (commute_outRefOp_markSignAt P _ s).symm
  have hdev_σB : Commute D_r (σ s * ((LC.outRegs P S).bellAt .ref (.slotIn s) - (4 ^ k : ℂ)⁻¹ • 1)) := by
    rw [mul_sub, Matrix.mul_smul, Matrix.mul_one,
      (LC.outRegs P S).bellAt_eq_sum_pauli (a := .ref) (b := .slotIn s) (by simp),
      Matrix.mul_smul, Finset.mul_sum]
    have h1 : Commute D_r ((4 ^ k : ℂ)⁻¹ • ∑ Q : LC.PIdx k,
        σ s * ((LC.outRegs P S).op1 .ref (LC.pauli Q) * (LC.outRegs P S).op1 (.slotIn s) (LC.pauli Q)ᵀ)) := by
      rw [Commute, SemiconjBy, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun Q _ => ?_
      have hQ : Commute D_r (σ s * ((LC.outRegs P S).op1 .ref (LC.pauli Q) *
          (LC.outRegs P S).op1 (.slotIn s) (LC.pauli Q)ᵀ)) := by
        rw [← Matrix.mul_assoc, (hcσ_ref _).eq, Matrix.mul_assoc]
        exact (hdev_ref _).mul_right (commute_devOut_markSign_op1 P S des r s _).1
      exact hQ.eq
    have h2 : Commute D_r ((4 ^ k : ℂ)⁻¹ • σ s) := by
      rw [Commute, SemiconjBy, Matrix.mul_smul, Matrix.smul_mul,
        (commute_devOut_markSign_op1_one P S des r s).eq]
    exact h1.sub_right h2
  have hdev_σF : Commute D_r (σ s * (LC.outRegs P S).bellAt .out (.slotOut s)) := by
    rw [(LC.outRegs P S).bellAt_eq_sum_pauli (a := .out) (b := .slotOut s) (by simp),
      Matrix.mul_smul, Finset.mul_sum]
    rw [Commute, SemiconjBy, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Q _ => ?_
    have hQ : Commute D_r (σ s * ((LC.outRegs P S).op1 .out (LC.pauli Q) *
        (LC.outRegs P S).op1 (.slotOut s) (LC.pauli Q)ᵀ)) := by
      rw [← Matrix.mul_assoc, (hcσ_out _).eq, Matrix.mul_assoc]
      exact (hdev_out _).mul_right (commute_devOut_markSign_op1 P S des r s _).2
    exact hQ.eq
  have hprod : σ s * (((LC.outRegs P S).bellAt .ref (.slotIn s) - (4 ^ k : ℂ)⁻¹ • 1) *
        (LC.outRegs P S).bellAt .out (.slotOut s)) =
      (σ s * ((LC.outRegs P S).bellAt .ref (.slotIn s) - (4 ^ k : ℂ)⁻¹ • 1)) *
        (σ s * (σ s * (LC.outRegs P S).bellAt .out (.slotOut s))) := by
    have hc1 : σ s * ((LC.outRegs P S).bellAt .ref (.slotIn s) - (4 ^ k : ℂ)⁻¹ • 1) =
        ((LC.outRegs P S).bellAt .ref (.slotIn s) - (4 ^ k : ℂ)⁻¹ • 1) * σ s :=
      (hcσ_B.sub_right (Commute.smul_right (Commute.one_right _) (4 ^ k : ℂ)⁻¹)).eq
    calc σ s * (((LC.outRegs P S).bellAt .ref (.slotIn s) - (4 ^ k : ℂ)⁻¹ • 1) *
            (LC.outRegs P S).bellAt .out (.slotOut s))
        = (σ s * (σ s * σ s)) * ((LC.outRegs P S).bellAt .ref (.slotIn s) - (4 ^ k : ℂ)⁻¹ • 1) *
            (LC.outRegs P S).bellAt .out (.slotOut s) := by rw [hσ_cube s, Matrix.mul_assoc]
      _ = σ s * (σ s * (σ s * ((LC.outRegs P S).bellAt .ref (.slotIn s) - (4 ^ k : ℂ)⁻¹ • 1))) *
            (LC.outRegs P S).bellAt .out (.slotOut s) := by simp only [Matrix.mul_assoc]
      _ = σ s * (σ s * (((LC.outRegs P S).bellAt .ref (.slotIn s) - (4 ^ k : ℂ)⁻¹ • 1) * σ s)) *
            (LC.outRegs P S).bellAt .out (.slotOut s) := by rw [hc1]
      _ = σ s * ((σ s * ((LC.outRegs P S).bellAt .ref (.slotIn s) - (4 ^ k : ℂ)⁻¹ • 1)) * σ s) *
            (LC.outRegs P S).bellAt .out (.slotOut s) := by simp only [Matrix.mul_assoc]
      _ = σ s * ((((LC.outRegs P S).bellAt .ref (.slotIn s) - (4 ^ k : ℂ)⁻¹ • 1) * σ s) * σ s) *
            (LC.outRegs P S).bellAt .out (.slotOut s) := by rw [hc1]
      _ = (σ s * ((LC.outRegs P S).bellAt .ref (.slotIn s) - (4 ^ k : ℂ)⁻¹ • 1)) *
            (σ s * (σ s * (LC.outRegs P S).bellAt .out (.slotOut s))) := by
            simp only [Matrix.mul_assoc]
  rw [Matrix.mul_assoc, hprod]
  exact hdev_σB.mul_right ((commute_devOut_markSign_op1_one P S des r s).mul_right hdev_σF)

private theorem normSq_outRefOp_unitary {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {U : CMatrix ((Fin 2 × Fin D) × LC.Ref k)} (hU : Uᴴ * U = 1)
    (v : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ ω, ‖(LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) U *ᵥ v) ω‖ ^ 2 = ∑ ω, ‖v ω‖ ^ 2 := by
  simpa using sum_mul_normSq_outRefOp_isometry P hU v (fun _ => 1)

private theorem sum_devOut_normSq {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (des : Design (TC.Dat k))
    (u : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ r : SampleSeq P.L des, ∑ ω, ‖(devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ u) ω‖ ^ 2 =
      ∑ ω, ‖u ω‖ ^ 2 := by
  have heq : ∀ r, ∑ ω, ‖(devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ u) ω‖ ^ 2 =
      (star u ⬝ᵥ (((devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
        devOut P (LC.Ref k) (sampleDevice P.L des) r) *ᵥ u)).re := fun r => by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
      star_dotProduct_self_eq, Complex.ofReal_re]
  simp_rw [heq]
  rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec,
    devOut_complete P (LC.Ref k) (sampleDevice P.L des), Matrix.one_mulVec,
    star_dotProduct_self_eq, Complex.ofReal_re]

private theorem sum_markSetProj_normSq {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (u : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ M : Finset (Fin P.L), ∑ ω, ‖(markSetProj (k := k) P M *ᵥ u) ω‖ ^ 2 = ∑ ω, ‖u ω‖ ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (markSet ω.2.2)]
  · simp [markSetProj, Matrix.mulVec_diagonal]
  · intro M _ hM; simp [markSetProj, Matrix.mulVec_diagonal, Ne.symm hM]
  · simp

private theorem sum_card_markSetProj_normSq {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (u : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ M : Finset (Fin P.L), (M.card : ℝ) * ∑ ω, ‖(markSetProj (k := k) P M *ᵥ u) ω‖ ^ 2 =
      ∑ ω, (markNumA ω.2.2 : ℝ) * ‖u ω‖ ^ 2 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (markSet ω.2.2)]
  · simp [markSetProj, Matrix.mulVec_diagonal, card_markSet]
  · intro M _ hM; simp [markSetProj, Matrix.mulVec_diagonal, Ne.symm hM]
  · simp

private theorem bot_weight_sum_high {k D : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hc : P.CountLE HP.m HP.ℓ)
    (des : Design (TC.Dat k)) {ε : ℝ} (hP : P.ErrLE ε) (hε : ε ≤ HP.p / 2) (θ : LC.Theta2 k) :
    let wBot := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ LC.markW P S HP.p 0 0 0 θ
    ∑ r : SampleSeq P.L des, ∑ M : Finset (Fin P.L),
        ((M.card : ℝ) / (4 : ℝ) ^ k) *
          ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
            (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) ω‖ ^ 2 ≤
      3 * (cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ := by
  intro wBot
  have h1 : ∑ r : SampleSeq P.L des, ∑ M : Finset (Fin P.L),
      ((M.card : ℝ) / (4 : ℝ) ^ k) *
        ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
          (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) ω‖ ^ 2 =
      ((4 : ℝ) ^ k)⁻¹ * ∑ ω, (markNumA ω.2.2 : ℝ) * ‖wBot ω‖ ^ 2 := by
    simp_rw [div_eq_inv_mul, mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc ∑ M : Finset (Fin P.L), (M.card : ℝ) * ∑ r : SampleSeq P.L des,
            ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) ω‖ ^ 2
        = ∑ M : Finset (Fin P.L), (M.card : ℝ) *
            ∑ ω, ‖(markSetProj (k := k) P M *ᵥ wBot) ω‖ ^ 2 := by
          refine Finset.sum_congr rfl fun M _ => ?_
          congr 1
          have hcomm : ∀ r, markSetProj (k := k) P M *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot) =
              devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                (markSetProj (k := k) P M *ᵥ wBot) := fun r => by
            rw [Matrix.mulVec_mulVec, (commute_markSetProj_devOut P des M r).eq,
              ← Matrix.mulVec_mulVec]
          simp_rw [hcomm]
          exact sum_devOut_normSq P des _
      _ = ∑ ω, (markNumA ω.2.2 : ℝ) * ‖wBot ω‖ ^ 2 := sum_card_markSetProj_normSq P wBot
  rw [h1]
  have h2 : ∑ ω, (markNumA ω.2.2 : ℝ) * ‖wBot ω‖ ^ 2 =
      ∑ ω, (markNumA ω.2.2 : ℝ) * ‖botPart P S HP.p 0 0 0 θ ω‖ ^ 2 :=
    sum_mul_botPart_of_unitary P S (LC.markCorr_mem_unitaryGroup S θ)
      (commute_markCorr_botOut S θ) HP.p 0 0 0 θ (fun κ => (markNumA κ : ℝ))
  rw [h2]
  have h3 := sum_marks_bot_le_high P S hP HP (τ := 0) ⟨by norm_num, by norm_num⟩ 0 0 θ
    hc.countA_le hε
  calc ((4 : ℝ) ^ k)⁻¹ * ∑ ω, (markNumA ω.2.2 : ℝ) * ‖botPart P S HP.p 0 0 0 θ ω‖ ^ 2
      ≤ ((4 : ℝ) ^ k)⁻¹ * (3 * (1 + cs.δ * (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 3 * (cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ := by
        have h4ne : (4 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [h4ne]; ring

private theorem bot_weight_sum_high_of_error {k D : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hc : P.CountLE HP.m HP.ℓ)
    (des : Design (TC.Dat k)) {ε : ℝ} (hε : ε ≤ HP.p / 2) (θ : LC.Theta2 k)
    (hP_box : P.error (TC.krausOf (LC.boxA2 S HP.p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.boxA2_iso S (LC.highP_mem_Icc HP) ⟨by norm_num, by norm_num⟩ 0 0 θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    (hP_mix : P.error (TC.krausOf (LC.mixA2 S HP.p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.mixA2_iso S (LC.highP_mem_Icc HP) ⟨by norm_num, by norm_num⟩ 0 0 θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε) :
    let wBot := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ LC.markW P S HP.p 0 0 0 θ
    ∑ r : SampleSeq P.L des, ∑ M : Finset (Fin P.L),
        ((M.card : ℝ) / (4 : ℝ) ^ k) *
          ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
            (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) ω‖ ^ 2 ≤
      3 * (cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ := by
  intro wBot
  have h1 : ∑ r : SampleSeq P.L des, ∑ M : Finset (Fin P.L),
      ((M.card : ℝ) / (4 : ℝ) ^ k) *
        ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
          (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) ω‖ ^ 2 =
      ((4 : ℝ) ^ k)⁻¹ * ∑ ω, (markNumA ω.2.2 : ℝ) * ‖wBot ω‖ ^ 2 := by
    simp_rw [div_eq_inv_mul, mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc ∑ M : Finset (Fin P.L), (M.card : ℝ) * ∑ r : SampleSeq P.L des,
            ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) ω‖ ^ 2
        = ∑ M : Finset (Fin P.L), (M.card : ℝ) *
            ∑ ω, ‖(markSetProj (k := k) P M *ᵥ wBot) ω‖ ^ 2 := by
          refine Finset.sum_congr rfl fun M _ => ?_
          congr 1
          have hcomm : ∀ r, markSetProj (k := k) P M *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot) =
              devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                (markSetProj (k := k) P M *ᵥ wBot) := fun r => by
            rw [Matrix.mulVec_mulVec, (commute_markSetProj_devOut P des M r).eq,
              ← Matrix.mulVec_mulVec]
          simp_rw [hcomm]
          exact sum_devOut_normSq P des _
      _ = ∑ ω, (markNumA ω.2.2 : ℝ) * ‖wBot ω‖ ^ 2 := sum_card_markSetProj_normSq P wBot
  rw [h1]
  have h2 : ∑ ω, (markNumA ω.2.2 : ℝ) * ‖wBot ω‖ ^ 2 =
      ∑ ω, (markNumA ω.2.2 : ℝ) * ‖botPart P S HP.p 0 0 0 θ ω‖ ^ 2 :=
    sum_mul_botPart_of_unitary P S (LC.markCorr_mem_unitaryGroup S θ)
      (commute_markCorr_botOut S θ) HP.p 0 0 0 θ (fun κ => (markNumA κ : ℝ))
  rw [h2]
  have h3 := sum_marks_bot_le_high_of_error P S HP (τ := 0) ⟨by norm_num, by norm_num⟩ 0 0 θ
    hP_box hP_mix hc.countA_le hε
  calc ((4 : ℝ) ^ k)⁻¹ * ∑ ω, (markNumA ω.2.2 : ℝ) * ‖botPart P S HP.p 0 0 0 θ ω‖ ^ 2
      ≤ ((4 : ℝ) ^ k)⁻¹ * (3 * (1 + cs.δ * (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 3 * (cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ := by
        have h4ne : (4 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [h4ne]; ring

end LAppMarkScoreAux

variable {k D : ℕ}

/-- `Π^C_0 Π_⊥` on output ⊗ reference: control `0`, target on path `⊥`, identity on `Ref k`
(definitionally `LC.wtCtrlBotProj S 0` of `LCWeightsA`). -/
def ctrlBotOut (S : TC.Sectors k D) : CMatrix ((Fin 2 × Fin D) × LC.Ref k) :=
  ((Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .bot) ⊗ₖ (1 : CMatrix (LC.Ref k))

/-- `Π^C_1 Π_⊥` on output ⊗ reference: control `1`, target on path `⊥`, identity on `Ref k`. -/
def ctrl1BotOut (S : TC.Sectors k D) : CMatrix ((Fin 2 × Fin D) × LC.Ref k) :=
  ((Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .bot) ⊗ₖ (1 : CMatrix (LC.Ref k))

theorem ctrlBotOut_isHermitian (S : TC.Sectors k D) : (ctrlBotOut S).IsHermitian := by
  show (ctrlBotOut S)ᴴ = ctrlBotOut S
  simp [ctrlBotOut, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_single]

theorem ctrlBotOut_mul_self (S : TC.Sectors k D) : ctrlBotOut S * ctrlBotOut S = ctrlBotOut S := by
  rw [ctrlBotOut, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp

theorem ctrl1BotOut_isHermitian (S : TC.Sectors k D) : (ctrl1BotOut S).IsHermitian := by
  show (ctrl1BotOut S)ᴴ = ctrl1BotOut S
  simp [ctrl1BotOut, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_single]

theorem ctrl1BotOut_mul_self (S : TC.Sectors k D) :
    ctrl1BotOut S * ctrl1BotOut S = ctrl1BotOut S := by
  rw [ctrl1BotOut, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp

theorem ctrlBotOut_add_ctrl1BotOut (S : TC.Sectors k D) :
    ctrlBotOut S + ctrl1BotOut S = botOut S := by
  rw [ctrlBotOut, ctrl1BotOut, botOut, ← Matrix.add_kronecker, ← Matrix.add_kronecker]
  have h1 : (Matrix.single 0 0 1 : CMatrix (Fin 2)) + Matrix.single 1 1 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h1]

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

/-- **The full-control weighted mark operator** (matching `LCSlope.slopeOp`, with `1_C ⊗ Π_⊥ Σ`):
`Π_⊥ Σ 𝒲ᴴ (∑_{s at A} Π^mark_s x_s J_s(R) Φ_{F v_s}) 𝒲`. -/
def weightedMarkOpFull (des : Design (TC.Dat k)) (a : ℝ) :
    CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
  LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markBotSigma S) *
    ∑ r : SampleSeq P.L des,
      (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
        weightedMarkSum P S des a r *
        devOut P (LC.Ref k) (sampleDevice P.L des) r

/-- **The weighted mark output test `M_W`** (matching `LCWeights.WeightData.MW`):
`Π^C_0 Π_⊥ 𝒲ᴴ (∑_{s at A} Π^mark_s x_s J_s(R) Φ_{F v_s}) 𝒲`. -/
def weightedMarkTest (des : Design (TC.Dat k)) (a : ℝ) :
    CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
  LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrlBotOut S) *
    ∑ r : SampleSeq P.L des,
      (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
        weightedMarkSum P S des a r *
        devOut P (LC.Ref k) (sampleDevice P.L des) r

namespace LAppMarkScoreAux

private theorem commute_ctrlBotOut_parityZ {k D : ℕ} (S : TC.Sectors k D) :
    Commute (ctrlBotOut S) (LC.parityZ S) := by
  rw [Commute, SemiconjBy, ctrlBotOut, LC.parityZ,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    (S.commute_Zh_pathProj .bot).symm]

private theorem commute_ctrl1BotOut_parityZ {k D : ℕ} (S : TC.Sectors k D) :
    Commute (ctrl1BotOut S) (LC.parityZ S) := by
  rw [Commute, SemiconjBy, ctrl1BotOut, LC.parityZ,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    (S.commute_Zh_pathProj .bot).symm]

private theorem commute_botOut_parityZ {k D : ℕ} (S : TC.Sectors k D) :
    Commute (botOut S) (LC.parityZ S) := by
  rw [← ctrlBotOut_add_ctrl1BotOut]
  exact (commute_ctrlBotOut_parityZ S).add_left (commute_ctrl1BotOut_parityZ S)

private theorem parityZ_mul_botOut {k D : ℕ} (S : TC.Sectors k D) :
    LC.parityZ S * botOut S = LC.markBotSigma S := by
  rw [LC.parityZ, botOut, LC.markBotSigma, LC.refQubitOp,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, (S.commute_Zh_pathProj .bot)]

private theorem parityZ_mul_ctrlBotOut_add_ctrl1 {k D : ℕ} (S : TC.Sectors k D) :
    LC.markBotSigma S - LC.parityZ S * ctrlBotOut S = LC.parityZ S * ctrl1BotOut S := by
  rw [← parityZ_mul_botOut, ← ctrlBotOut_add_ctrl1BotOut, mul_add, add_sub_cancel_left]

private theorem commute_ctrlBotOut_weightedMarkTest {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (des : Design (TC.Dat k)) (a : ℝ) :
    Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrlBotOut S))
      (weightedMarkTest P S des a) := by
  rw [weightedMarkTest]
  refine (Commute.refl _).mul_right (Commute.sum_right _ _ _ fun r _ => ?_)
  have hd : Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrlBotOut S))
      (devOut P (LC.Ref k) (sampleDevice P.L des) r) := commute_outRefOp_devOut P des _ r
  have hdh : Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrlBotOut S))
      (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ := by
    have h := congrArg Matrix.conjTranspose hd.eq
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, LC.outRefOp_conjTranspose,
      (ctrlBotOut_isHermitian S).eq] at h
    exact h.symm
  have hw := commute_outRefOp_weightedMarkSum_of_comm P S (ctrlBotOut S)
    (fun A => by
      rw [Commute, SemiconjBy, ctrlBotOut, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul])
    (fun A => by
      rw [Commute, SemiconjBy, ctrlBotOut, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.one_mul, (commute_pathProj_lens_op S .bot A).eq])
    des a r
  exact (hdh.mul_right hw).mul_right hd

private theorem ctrl1BotOut_mul_markCorr_conjTranspose {k D : ℕ} (S : TC.Sectors k D)
    (θ : LC.Theta2 k) :
    ctrl1BotOut S * (LC.markCorr S θ)ᴴ = ctrl1BotOut S := by
  rw [ctrl1BotOut, LC.markCorr, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_single, Matrix.conjTranspose_single, star_one, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, mul_add,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _,
    Matrix.single_mul_single_same, mul_one, Matrix.zero_kronecker, zero_add, Matrix.mul_one]

private theorem normSq_ctrl1BotOut_le_botOut {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (u : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ ω, ‖(LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ u) ω‖ ^ 2 ≤
      ∑ ω, ‖(LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ u) ω‖ ^ 2 := by
  set Q₀ := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrlBotOut S)
  set Q₁ := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S)
  set Q := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S)
  have hadd : Q = Q₀ + Q₁ := by
    ext ω ω'
    simp only [Q, Q₀, Q₁, Matrix.add_apply, LC.outRefOp_apply, ← ctrlBotOut_add_ctrl1BotOut]
    split_ifs <;> simp
  have hpyth : ∑ ω, ‖(Q *ᵥ u) ω‖ ^ 2 =
      ∑ ω, ‖(Q₀ *ᵥ u) ω‖ ^ 2 + ∑ ω, ‖(Q₁ *ᵥ u) ω‖ ^ 2 := by
    have heq : ∀ (A : CMatrix _), Aᴴ = A → A * A = A →
        ∑ ω, ‖(A *ᵥ u) ω‖ ^ 2 = (star u ⬝ᵥ (A *ᵥ u)).re := fun A hH hI => by
      have : star (A *ᵥ u) ⬝ᵥ (A *ᵥ u) = star u ⬝ᵥ (A *ᵥ u) := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hH, hI]
      rw [← this, star_dotProduct_self_eq, Complex.ofReal_re]
    rw [heq Q (by rw [LC.outRefOp_conjTranspose, (botOut_isHermitian S).eq])
          (by rw [LC.outRefOp_mul, botOut_mul_self]),
        heq Q₀ (by rw [LC.outRefOp_conjTranspose, (ctrlBotOut_isHermitian S).eq])
          (by rw [LC.outRefOp_mul, ctrlBotOut_mul_self]),
        heq Q₁ (by rw [LC.outRefOp_conjTranspose, (ctrl1BotOut_isHermitian S).eq])
          (by rw [LC.outRefOp_mul, ctrl1BotOut_mul_self]),
        hadd, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  linarith [Finset.sum_nonneg fun ω (_ : ω ∈ Finset.univ) => sq_nonneg ‖(Q₀ *ᵥ u) ω‖]

end LAppMarkScoreAux

/-- Pointwise unweighted slope score `Re ⟨w_first(θ), slopeOp w_first(θ)⟩` of `LCSlope`. -/
def slopeScorePt (p : ℝ) (θ : LC.Theta2 k) : ℝ :=
  (star (LC.markW P S p 0 0 0 θ) ⬝ᵥ (LC.slopeOp P S *ᵥ LC.markW P S p 0 0 0 θ)).re

/-- Pointwise full-control weighted mark score (without `Π^C_0`). -/
def weightedScoreFullPt (des : Design (TC.Dat k)) (a p : ℝ) (θ : LC.Theta2 k) : ℝ :=
  (star (LC.markW P S p 0 0 0 θ) ⬝ᵥ
    (weightedMarkOpFull P S des a *ᵥ LC.markW P S p 0 0 0 θ)).re

/-- Pointwise weighted mark score `Re ⟨w_first(θ), Σ M_W w_first(θ)⟩` (with `Π^C_0`, matching the
integrand of `LCWeights.WeightData.aStar`). -/
def weightedScorePt (des : Design (TC.Dat k)) (a p : ℝ) (θ : LC.Theta2 k) : ℝ :=
  (star (LC.markW P S p 0 0 0 θ) ⬝ᵥ
    ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) * weightedMarkTest P S des a) *ᵥ
      LC.markW P S p 0 0 0 θ)).re

/-- **The weighted mark score `a_*`** (`[H17]`, Lemma 10; equals `W.aStar` of `LCWeights`):
`𝔼_θ Re ⟨w_first(θ), Σ M_W w_first(θ)⟩`. -/
def aStarMark (des : Design (TC.Dat k)) (a p : ℝ) : ℝ :=
  ∫ θ, weightedScorePt P S des a p θ ∂(LC.haar2 k)

/-- **The bad-sample mass `Pr[r ∉ good]`** under `recordLaw` at `τ = 0` in order `first`. -/
def badSampleMass (des : Design (TC.Dat k)) (p : ℝ) (θ : LC.Theta2 k)
    (good : Set (SampleSeq P.L des)) : ℝ :=
  ∑ r : SampleSeq P.L des,
    goodᶜ.indicator
      (devMass P (sampleDevice P.L des)
        (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false)) r

theorem badSampleMass_nonneg (des : Design (TC.Dat k)) (p : ℝ) (θ : LC.Theta2 k)
    (good : Set (SampleSeq P.L des)) : 0 ≤ badSampleMass P S des p θ good :=
  Finset.sum_nonneg fun r _ =>
    Set.indicator_nonneg (fun r' _ => devMass_nonneg _ _ _ _ _ r') r

/-- `ENNReal.ofReal (badSampleMass …)` is the outer-measure probability `(recordLaw …) (goodᶜ)`
used by `LAppFreedman` and `LAppGoodSamples`. -/
theorem badSampleMass_eq_toOuterMeasure (des : Design (TC.Dat k)) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k) (good : Set (SampleSeq P.L des)) :
    ENNReal.ofReal (badSampleMass P S des p θ good) =
      (recordLaw P des (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
        (LC.boxA2_iso S hp ⟨by norm_num, by norm_num⟩ 0 0 θ) (LC.boxB2_iso S θ)
        (LC.basisInput S false) (LC.basisInput_norm S false)).law.toOuterMeasure goodᶜ := by
  rw [Records.toOuterMeasure_eq_ofReal_expect]
  congr 1
  unfold badSampleMass Records.expect
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [devLaw_mass]
  by_cases hr : r ∈ goodᶜ
  · simp [hr]
  · simp [hr]

theorem continuous_weightedScorePt (des : Design (TC.Dat k)) (a p : ℝ) :
    Continuous (weightedScorePt P S des a p) := by
  have hc := LC.continuous_markW P S p 0 0 0
  have hcoord : ∀ ω, Continuous fun θ : LC.Theta2 k => LC.markW P S p 0 0 0 θ ω :=
    fun ω => (continuous_apply ω).comp hc
  refine Complex.continuous_re.comp ?_
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine continuous_finsetSum _ fun ω _ => ?_
  exact (continuous_star.comp (hcoord ω)).mul
    (continuous_finsetSum _ fun ω' _ => continuous_const.mul (hcoord ω'))

/-- **Consumer bridge for `LAppLemma10`**: any output-reference correction `U` agreeing with
`LC.markCorr S θ` on `ctrlBotOut S` (in particular `LC.wtCorr S false θ` of `LCWeights`) produces
the same weighted mark expectation as `LC.markW P S p 0 0 0 θ`. -/
theorem weightedScorePt_eq_of_corr (des : Design (TC.Dat k)) (a p : ℝ) (θ : LC.Theta2 k)
    (U : CMatrix ((Fin 2 × Fin D) × LC.Ref k))
    (hU : ctrlBotOut S * Uᴴ = ctrlBotOut S * (LC.markCorr S θ)ᴴ) :
    (star ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) U)ᴴ *ᵥ
        LC.final P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false)) ⬝ᵥ
      ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) * weightedMarkTest P S des a) *ᵥ
        ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) U)ᴴ *ᵥ
          LC.final P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false)))).re =
      weightedScorePt P S des a p θ := by
  set Q := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrlBotOut S)
  set T := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) * weightedMarkTest P S des a
  set v := LC.final P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false)
  have hQh : Qᴴ = Q := by rw [LC.outRefOp_conjTranspose, (ctrlBotOut_isHermitian S).eq]
  have hQQ : Q * Q = Q := by rw [LC.outRefOp_mul, ctrlBotOut_mul_self]
  have hQT : Q * T = T := by
    dsimp only [T]
    rw [← Matrix.mul_assoc, LC.outRefOp_mul, (LAppMarkScoreAux.commute_ctrlBotOut_parityZ S).eq,
      ← LC.outRefOp_mul, Matrix.mul_assoc, weightedMarkTest, ← Matrix.mul_assoc Q, hQQ]
  have hTQ : T * Q = T := by
    dsimp only [T]
    rw [Matrix.mul_assoc, ← (LAppMarkScoreAux.commute_ctrlBotOut_weightedMarkTest P S des a).eq,
      weightedMarkTest, ← Matrix.mul_assoc Q, hQQ]
  have hsand : T = Qᴴ * T * Q := by rw [hQh, hQT, hTQ]
  have hQv : Q *ᵥ ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) U)ᴴ *ᵥ v) =
      Q *ᵥ LC.markW P S p 0 0 0 θ := by
    rw [LC.markW, LC.outRefOp_conjTranspose, LC.outRefOp_conjTranspose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, LC.outRefOp_mul, LC.outRefOp_mul, hU]
  rw [weightedScorePt]
  congr 1
  calc star ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) U)ᴴ *ᵥ v) ⬝ᵥ
          (T *ᵥ ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) U)ᴴ *ᵥ v))
      = star ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) U)ᴴ *ᵥ v) ⬝ᵥ
          ((Qᴴ * T * Q) *ᵥ ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) U)ᴴ *ᵥ v)) := by rw [← hsand]
    _ = star (Q *ᵥ ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) U)ᴴ *ᵥ v)) ⬝ᵥ
          (T *ᵥ (Q *ᵥ ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) U)ᴴ *ᵥ v))) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    _ = star (Q *ᵥ LC.markW P S p 0 0 0 θ) ⬝ᵥ (T *ᵥ (Q *ᵥ LC.markW P S p 0 0 0 θ)) := by
          rw [hQv]
    _ = star (LC.markW P S p 0 0 0 θ) ⬝ᵥ ((Qᴴ * T * Q) *ᵥ LC.markW P S p 0 0 0 θ) := by
          symm
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    _ = star (LC.markW P S p 0 0 0 θ) ⬝ᵥ (T *ᵥ LC.markW P S p 0 0 0 θ) := by rw [← hsand]

/-! ### Control-1 remainder on `⊥` -/

section ControlOne

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

/-- In order `first`, the ideal switch preserves control `0`, so the circuit has mass at most `ε`
on control `1` and path `⊥`. -/
theorem ctrl1_bot_mass_le [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k) :
    ∑ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
        ‖(LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ
          LC.markW P S p 0 0 0 θ) ω‖ ^ 2 ≤ ε := by
  have hvec : LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ
      LC.markW P S p 0 0 0 θ =
      LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ
        LC.final P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false) := by
    rw [LC.markW, LC.outRefOp_conjTranspose, Matrix.mulVec_mulVec, LC.outRefOp_mul,
      LAppMarkScoreAux.ctrl1BotOut_mul_markCorr_conjTranspose]
  rw [hvec]
  refine LC.projector_test_norm hP (LC.refEmb S)
    (LC.boxA2_iso S hp ⟨by norm_num, by norm_num⟩ 0 0 θ) (LC.boxB2_iso S θ)
    (LC.basisInput_norm S false) (ctrl1BotOut S) (ctrl1BotOut_isHermitian S)
    (ctrl1BotOut_mul_self S) ?_
  rw [LC.ideal_expect]
  refine Finset.sum_eq_zero fun ab _ => ?_
  have h0 : ctrl1BotOut S *ᵥ LC.idealBranch (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
      (LC.basisInput S false) ab = 0 := by
    funext ⟨⟨c, d⟩, r⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun ⟨⟨c', d'⟩, r'⟩ _ => ?_
    by_cases hc' : c' = 0
    · subst hc'
      simp [ctrl1BotOut, Matrix.kroneckerMap_apply]
    · have hb0 : LC.idealBranch (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
          (LC.basisInput S false) ab ((c', d'), r') = 0 := by
        simp only [LC.idealBranch, Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun ⟨⟨c'', d''⟩, r''⟩ _ => ?_
        by_cases hc'' : c'' = 0
        · subst hc''
          simp [Matrix.kroneckerMap_apply, switchKrausFull, hc']
        · rcases r'' with ⟨cr, dr⟩
          simp [LC.basisInput_apply, LC.orderCtrl, hc'']
      rw [hb0, mul_zero]
  rw [h0, dotProduct_zero]

/-- Dropping the control-1 part on `⊥` (passing from `markBotSigma` to `parityZ * ctrlBotOut`)
changes the weighted mark score by at most `12 ε + 72 (δ + 1/N) f`. -/
theorem abs_weightedScoreFullPt_sub_weightedScorePt_le [NeZero D] {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) (hc : P.CountLE HP.m HP.ℓ) (des : Design (TC.Dat k)) {ε : ℝ}
    (hP : P.ErrLE ε) (hlam8 : cs.lam ≤ 1 / 8) (hε : ε ≤ HP.p / 2) (θ : LC.Theta2 k) :
    |weightedScoreFullPt P S des HP.a HP.p θ - weightedScorePt P S des HP.a HP.p θ| ≤
      12 * ε + 72 * (cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ := by
  have hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
    have hL : P.L ≤ 2 * HP.m := by
      have := hc.countA_le; have := hc.countB_le; have := HP.ℓ_le_m; have := P.countA_add_countB; omega
    have hL' : (P.L : ℝ) ≤ 2 * (HP.b * 4 ^ k) := by
      calc (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
        _ = 2 * (HP.b * 4 ^ k) := by rw [HP.hm]
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    refine (mul_le_mul_of_nonneg_left hL' HP.a_pos.le).trans_eq ?_
    rw [TC.HighParams.a, TC.HighParams.T₀, h4]
    field_simp [HP.b_pos.ne', h2.ne']
  set w := LC.markW P S HP.p 0 0 0 θ
  set wBot := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ w
  set w1 := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ w
  have hdiff : weightedScoreFullPt P S des HP.a HP.p θ - weightedScorePt P S des HP.a HP.p θ =
      ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
        (star (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) *ᵥ
            (markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1))) ⬝ᵥ
          (weightedMarkSum P S des HP.a r *ᵥ
            (markSetProj (k := k) P M *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)))).re := by
    have hpref : weightedMarkOpFull P S des HP.a -
        LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) * weightedMarkTest P S des HP.a =
        LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S * ctrl1BotOut S) *
          ∑ r : SampleSeq P.L des,
            (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
              weightedMarkSum P S des HP.a r *
              devOut P (LC.Ref k) (sampleDevice P.L des) r := by
      have hsub_op : ∀ A B : CMatrix ((Fin 2 × Fin D) × LC.Ref k),
          LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) A - LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) B =
            LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (A - B) := fun A B => by
        ext ω ω'; simp only [Matrix.sub_apply, LC.outRefOp_apply]; split_ifs <;> simp
      rw [weightedMarkOpFull, weightedMarkTest, ← Matrix.mul_assoc, LC.outRefOp_mul,
        ← Matrix.sub_mul, hsub_op, LAppMarkScoreAux.parityZ_mul_ctrlBotOut_add_ctrl1]
    rw [weightedScoreFullPt, weightedScorePt, ← Complex.sub_re, ← dotProduct_sub,
      ← Matrix.sub_mulVec, hpref, Matrix.mul_sum, Matrix.sum_mulVec,
      dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    set D_r := devOut P (LC.Ref k) (sampleDevice P.L des) r
    set Q₁ := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S)
    set Zp := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S)
    have hterm_eq : star w ⬝ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S * ctrl1BotOut S) *
            D_rᴴ * weightedMarkSum P S des HP.a r * D_r) *ᵥ w) =
        ∑ M : Finset (Fin P.L),
          star (Zp *ᵥ (markSetProj (k := k) P M *ᵥ (D_r *ᵥ w1))) ⬝ᵥ
            (weightedMarkSum P S des HP.a r *ᵥ (markSetProj (k := k) P M *ᵥ (D_r *ᵥ w1))) := by
      have hQ₁_sq : Q₁ * Q₁ = Q₁ := by rw [LC.outRefOp_mul, ctrl1BotOut_mul_self]
      have hQ₁_h : Q₁ᴴ = Q₁ := by rw [LC.outRefOp_conjTranspose, (ctrl1BotOut_isHermitian S).eq]
      have hZp_h : Zpᴴ = Zp := by rw [LC.outRefOp_conjTranspose, (LC.parityZ_isHermitian S).eq]
      have hcQ₁D : Q₁ * D_r = D_r * Q₁ := (LAppMarkScoreAux.commute_outRefOp_devOut P des _ r).eq
      have hcZpD : Zp * D_rᴴ = D_rᴴ * Zp := by
        have h := congrArg Matrix.conjTranspose (LAppMarkScoreAux.commute_outRefOp_devOut P des (LC.parityZ S) r).eq
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hZp_h] at h
        exact h.symm
      have hcQ₁Dh : Q₁ * D_rᴴ = D_rᴴ * Q₁ := by
        have h := congrArg Matrix.conjTranspose hcQ₁D
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ₁_h] at h
        exact h.symm
      have hcQ₁W : Q₁ * weightedMarkSum P S des HP.a r = weightedMarkSum P S des HP.a r * Q₁ :=
        (LAppMarkScoreAux.commute_outRefOp_weightedMarkSum_of_comm P S (ctrl1BotOut S)
          (fun A => by
            rw [Commute, SemiconjBy, ctrl1BotOut, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
              Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul])
          (fun A => by
            rw [Commute, SemiconjBy, ctrl1BotOut, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
              Matrix.one_mul, (LAppMarkScoreAux.commute_pathProj_lens_op S .bot A).eq])
          des HP.a r).eq
      have hrew : star w ⬝ᵥ
            ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S * ctrl1BotOut S) *
              D_rᴴ * weightedMarkSum P S des HP.a r * D_r) *ᵥ w) =
          star (Zp *ᵥ (D_r *ᵥ w1)) ⬝ᵥ (weightedMarkSum P S des HP.a r *ᵥ (D_r *ᵥ w1)) := by
        have hmat : LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S * ctrl1BotOut S) *
              D_rᴴ * weightedMarkSum P S des HP.a r * D_r =
            Q₁ᴴ * D_rᴴ * Zpᴴ * weightedMarkSum P S des HP.a r * D_r * Q₁ := by
          rw [hQ₁_h, hZp_h, ← (LAppMarkScoreAux.commute_ctrl1BotOut_parityZ S).eq, ← LC.outRefOp_mul]
          calc Q₁ * Zp * D_rᴴ * weightedMarkSum P S des HP.a r * D_r
              = Q₁ * Q₁ * Zp * D_rᴴ * weightedMarkSum P S des HP.a r * D_r := by rw [hQ₁_sq]
            _ = Q₁ * (Q₁ * Zp) * D_rᴴ * weightedMarkSum P S des HP.a r * D_r := by
                  simp only [Matrix.mul_assoc]
            _ = Q₁ * Zp * (Q₁ * D_rᴴ) * weightedMarkSum P S des HP.a r * D_r := by
                  have hQZ : Q₁ * Zp = Zp * Q₁ := by
                    rw [LC.outRefOp_mul, LC.outRefOp_mul,
                      (LAppMarkScoreAux.commute_ctrl1BotOut_parityZ S).eq]
                  calc Q₁ * (Q₁ * Zp) * D_rᴴ * weightedMarkSum P S des HP.a r * D_r
                      = Q₁ * (Zp * Q₁) * D_rᴴ * weightedMarkSum P S des HP.a r * D_r := by rw [hQZ]
                    _ = Q₁ * Zp * (Q₁ * D_rᴴ) * weightedMarkSum P S des HP.a r * D_r := by
                          simp only [Matrix.mul_assoc]
            _ = Q₁ * Zp * D_rᴴ * (Q₁ * weightedMarkSum P S des HP.a r) * D_r := by
                  rw [hcQ₁Dh]; simp only [Matrix.mul_assoc]
            _ = Q₁ * Zp * D_rᴴ * weightedMarkSum P S des HP.a r * (Q₁ * D_r) := by
                  rw [hcQ₁W]; simp only [Matrix.mul_assoc]
            _ = Q₁ * D_rᴴ * Zp * weightedMarkSum P S des HP.a r * D_r * Q₁ := by
                  rw [hcQ₁D]
                  have : Q₁ * Zp * D_rᴴ = Q₁ * D_rᴴ * Zp := by
                    rw [Matrix.mul_assoc, hcZpD, ← Matrix.mul_assoc]
                  rw [this]; simp only [Matrix.mul_assoc]
        calc star w ⬝ᵥ ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S * ctrl1BotOut S) *
                D_rᴴ * weightedMarkSum P S des HP.a r * D_r) *ᵥ w)
            = star w ⬝ᵥ ((Q₁ᴴ * D_rᴴ * Zpᴴ * weightedMarkSum P S des HP.a r * D_r * Q₁) *ᵥ w) := by
                rw [hmat]
          _ = star w ⬝ᵥ (Q₁ᴴ *ᵥ (D_rᴴ *ᵥ (Zpᴴ *ᵥ (weightedMarkSum P S des HP.a r *ᵥ
                (D_r *ᵥ (Q₁ *ᵥ w)))))) := by
                simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          _ = star (Q₁ *ᵥ w) ⬝ᵥ (D_rᴴ *ᵥ (Zpᴴ *ᵥ (weightedMarkSum P S des HP.a r *ᵥ
                (D_r *ᵥ w1)))) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
          _ = star (D_r *ᵥ w1) ⬝ᵥ (Zpᴴ *ᵥ (weightedMarkSum P S des HP.a r *ᵥ
                (D_r *ᵥ w1))) := by
                rw [show Q₁ *ᵥ w = w1 from rfl, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
          _ = star (Zp *ᵥ (D_r *ᵥ w1)) ⬝ᵥ (weightedMarkSum P S des HP.a r *ᵥ
                (D_r *ᵥ w1)) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      rw [hrew]
      have hrew_M := LAppMarkScoreAux.sector_sum_inner_eq P S (weightedMarkSum P S des HP.a r)
        (fun M => LAppMarkScoreAux.commute_markSetProj_weightedMarkSum P S M des HP.a r)
        (D_r *ᵥ w1)
      simpa only [Zp] using hrew_M
    simp only [Matrix.mul_assoc] at hterm_eq ⊢
    rw [hterm_eq, Complex.re_sum]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun M _ hM => ?_
    have hsub : ¬ M ⊆ markSlotsA P := fun h => hM (Finset.mem_powerset.2 h)
    have h0 : markSetProj (k := k) P M *ᵥ (D_r *ᵥ w1) = 0 := by
      have hc1 : Commute (markSetProj (k := k) P M) D_r :=
        LAppMarkScoreAux.commute_markSetProj_devOut P des M r
      have hc2 : Commute (markSetProj (k := k) P M) Q₁ :=
        LAppMarkScoreAux.commute_markSetProj_outRefOp P M (ctrl1BotOut S)
      have hc3 : Commute (markSetProj (k := k) P M)
          (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ := by
        rw [LC.outRefOp_conjTranspose]
        exact LAppMarkScoreAux.commute_markSetProj_outRefOp P M _
      calc markSetProj (k := k) P M *ᵥ (D_r *ᵥ w1)
          = D_r *ᵥ (markSetProj (k := k) P M *ᵥ w1) := by
              rw [Matrix.mulVec_mulVec, hc1.eq, ← Matrix.mulVec_mulVec]
        _ = D_r *ᵥ (Q₁ *ᵥ (markSetProj (k := k) P M *ᵥ w)) := by
              congr 1
              rw [show w1 = Q₁ *ᵥ w from rfl, Matrix.mulVec_mulVec, hc2.eq, ← Matrix.mulVec_mulVec]
        _ = D_r *ᵥ (Q₁ *ᵥ ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ *ᵥ
              (markSetProj (k := k) P M *ᵥ
                LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false)))) := by
              congr 2
              rw [show w = _ *ᵥ _ from rfl, Matrix.mulVec_mulVec, hc3.eq, ← Matrix.mulVec_mulVec]
        _ = 0 := by
              rw [LAppMarkScoreAux.markSetProj_mul_eq_of_subset_zero P _ _ _ hsub,
                Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
    simp [h0]
  rw [hdiff]
  calc |∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
          (star (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) *ᵥ
              (markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1))) ⬝ᵥ
            (weightedMarkSum P S des HP.a r *ᵥ
              (markSetProj (k := k) P M *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)))).re|
      ≤ ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
          ‖star (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) *ᵥ
              (markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1))) ⬝ᵥ
            (weightedMarkSum P S des HP.a r *ᵥ
              (markSetProj (k := k) P M *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)))‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun M _ =>
            Complex.abs_re_le_norm _))
    _ ≤ ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
          (12 + 24 * (M.card : ℝ) / (4 : ℝ) ^ k) *
            ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun M hM => ?_
        set z := markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)
        set z' := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) *ᵥ z
        refine weighted_mark_on_sector_le P S des HP.a_pos.le cs.lam_pos.le hlam8 hbd r M
          (Finset.mem_powerset.1 hM) z z' ?_ ?_ ?_
        · intro ω hω; dsimp only [z]; rw [markSetProj, Matrix.mulVec_diagonal, if_neg hω, zero_mul]
        · intro ω hω
          have hc := (LAppMarkScoreAux.commute_markSetProj_outRefOp P M (LC.parityZ S)).symm.eq
          have : z' = markSetProj (k := k) P M *ᵥ
              (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) := by
            simp only [z', z, Matrix.mulVec_mulVec, Matrix.mul_assoc, hc]
          rw [this, markSetProj, Matrix.mulVec_diagonal, if_neg hω, zero_mul]
        · rw [LAppMarkScoreAux.normSq_outRefOp_unitary P (LAppMarkScoreAux.parityZ_unitary S) z]
    _ = 12 * ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
            ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 +
          24 * ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
            ((M.card : ℝ) / (4 : ℝ) ^ k) *
              ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 := by
        calc ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
                (12 + 24 * (M.card : ℝ) / (4 : ℝ) ^ k) *
                  ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                    (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2
            = ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
                (12 * ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                    (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 +
                  24 * (((M.card : ℝ) / (4 : ℝ) ^ k) * ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                    (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = 12 * ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
                ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                  (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 +
              24 * ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
                ((M.card : ℝ) / (4 : ℝ) ^ k) *
                  ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                    (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 12 * ε + 24 * (3 * (cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ) := by
        refine add_le_add ?_ ?_
        · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          calc ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
                  ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                    (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2
              ≤ ∑ r : SampleSeq P.L des, ∑ M : Finset (Fin P.L),
                  ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                    (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 :=
                Finset.sum_le_sum fun r _ => Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.subset_univ _) fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
            _ = ∑ ω, ‖w1 ω‖ ^ 2 := by
                simp_rw [LAppMarkScoreAux.sum_markSetProj_normSq P]
                exact LAppMarkScoreAux.sum_devOut_normSq P des w1
            _ ≤ ε := ctrl1_bot_mass_le P S hP (LC.highP_mem_Icc HP) θ
        · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hle_bot : ∀ (r : SampleSeq P.L des) (M : Finset (Fin P.L)),
              ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 ≤
              ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) ω‖ ^ 2 := by
            intro r M
            have h1 : markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1) =
                LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ
                  (markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) := by
              have hc1 := (LAppMarkScoreAux.commute_outRefOp_devOut P des (ctrl1BotOut S) r).symm.eq
              have hc2 := (LAppMarkScoreAux.commute_markSetProj_outRefOp P M (ctrl1BotOut S)).eq
              calc markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                      (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ w))
                  = markSetProj (k := k) P M *ᵥ
                      (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ
                        (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) := by
                      congr 1; rw [Matrix.mulVec_mulVec, hc1, ← Matrix.mulVec_mulVec]
                _ = LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ
                      (markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) := by
                      rw [Matrix.mulVec_mulVec, hc2, ← Matrix.mulVec_mulVec]
            have h2 : markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot) =
                LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
                  (markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) := by
              have hc1 := (LAppMarkScoreAux.commute_outRefOp_devOut P des (botOut S) r).symm.eq
              have hc2 := (LAppMarkScoreAux.commute_markSetProj_outRefOp P M (botOut S)).eq
              calc markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                      (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ w))
                  = markSetProj (k := k) P M *ᵥ
                      (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
                        (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) := by
                      congr 1; rw [Matrix.mulVec_mulVec, hc1, ← Matrix.mulVec_mulVec]
                _ = LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
                      (markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) := by
                      rw [Matrix.mulVec_mulVec, hc2, ← Matrix.mulVec_mulVec]
            rw [h1, h2]
            exact LAppMarkScoreAux.normSq_ctrl1BotOut_le_botOut P S _
          calc ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
                  ((M.card : ℝ) / (4 : ℝ) ^ k) *
                    ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                      (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2
              ≤ ∑ r : SampleSeq P.L des, ∑ M : Finset (Fin P.L),
                  ((M.card : ℝ) / (4 : ℝ) ^ k) *
                    ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                      (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) ω‖ ^ 2 :=
                Finset.sum_le_sum fun r _ =>
                  (Finset.sum_le_sum fun M _ =>
                    mul_le_mul_of_nonneg_left (hle_bot r M) (by positivity)).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
                    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            _ ≤ 3 * (cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ :=
                LAppMarkScoreAux.bot_weight_sum_high P S HP hc des hP hε θ
    _ = 12 * ε + 72 * (cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ := by ring

/-- Pointwise version of `ctrl1_bot_mass_le` from the single-pair error bound on
`(boxA2 S p 0 0 0 θ, boxB2 S θ)`. -/
theorem ctrl1_bot_mass_le_of_error [NeZero D] {ε p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k)
    (hP : P.error (TC.krausOf (LC.boxA2 S p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.boxA2_iso S hp ⟨by norm_num, by norm_num⟩ 0 0 θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε) :
    ∑ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
        ‖(LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ
          LC.markW P S p 0 0 0 θ) ω‖ ^ 2 ≤ ε := by
  have hvec : LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ
      LC.markW P S p 0 0 0 θ =
      LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ
        LC.final P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false) := by
    rw [LC.markW, LC.outRefOp_conjTranspose, Matrix.mulVec_mulVec, LC.outRefOp_mul,
      LAppMarkScoreAux.ctrl1BotOut_mul_markCorr_conjTranspose]
  rw [hvec]
  refine LC.projector_test_norm_of_error (LC.refEmb S)
    (LC.boxA2_iso S hp ⟨by norm_num, by norm_num⟩ 0 0 θ) (LC.boxB2_iso S θ) hP
    (LC.basisInput_norm S false) (ctrl1BotOut S) (ctrl1BotOut_isHermitian S)
    (ctrl1BotOut_mul_self S) ?_
  rw [LC.ideal_expect]
  refine Finset.sum_eq_zero fun ab _ => ?_
  have h0 : ctrl1BotOut S *ᵥ LC.idealBranch (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
      (LC.basisInput S false) ab = 0 := by
    funext ⟨⟨c, d⟩, r⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun ⟨⟨c', d'⟩, r'⟩ _ => ?_
    by_cases hc' : c' = 0
    · subst hc'
      simp [ctrl1BotOut, Matrix.kroneckerMap_apply]
    · have hb0 : LC.idealBranch (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
          (LC.basisInput S false) ab ((c', d'), r') = 0 := by
        simp only [LC.idealBranch, Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun ⟨⟨c'', d''⟩, r''⟩ _ => ?_
        by_cases hc'' : c'' = 0
        · subst hc''
          simp [Matrix.kroneckerMap_apply, switchKrausFull, hc']
        · rcases r'' with ⟨cr, dr⟩
          simp [LC.basisInput_apply, LC.orderCtrl, hc'']
      rw [hb0, mul_zero]
  rw [h0, dotProduct_zero]

/-- Pointwise version of `abs_weightedScoreFullPt_sub_weightedScorePt_le` from the error bounds on
`(boxA2 S HP.p 0 0 0 θ, boxB2 S θ)` and `(mixA2 S HP.p 0 0 0 θ, boxB2 S θ)`. -/
theorem abs_weightedScoreFullPt_sub_weightedScorePt_le_of_error [NeZero D] {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) (hc : P.CountLE HP.m HP.ℓ) (des : Design (TC.Dat k)) {ε : ℝ}
    (hlam8 : cs.lam ≤ 1 / 8) (hε : ε ≤ HP.p / 2) (θ : LC.Theta2 k)
    (hP_box : P.error (TC.krausOf (LC.boxA2 S HP.p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.boxA2_iso S (LC.highP_mem_Icc HP) ⟨by norm_num, by norm_num⟩ 0 0 θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    (hP_mix : P.error (TC.krausOf (LC.mixA2 S HP.p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.mixA2_iso S (LC.highP_mem_Icc HP) ⟨by norm_num, by norm_num⟩ 0 0 θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε) :
    |weightedScoreFullPt P S des HP.a HP.p θ - weightedScorePt P S des HP.a HP.p θ| ≤
      12 * ε + 72 * (cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ := by
  have hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
    have hL : P.L ≤ 2 * HP.m := by
      have := hc.countA_le; have := hc.countB_le; have := HP.ℓ_le_m; have := P.countA_add_countB; omega
    have hL' : (P.L : ℝ) ≤ 2 * (HP.b * 4 ^ k) := by
      calc (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
        _ = 2 * (HP.b * 4 ^ k) := by rw [HP.hm]
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    refine (mul_le_mul_of_nonneg_left hL' HP.a_pos.le).trans_eq ?_
    rw [TC.HighParams.a, TC.HighParams.T₀, h4]
    field_simp [HP.b_pos.ne', h2.ne']
  set w := LC.markW P S HP.p 0 0 0 θ
  set wBot := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ w
  set w1 := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ w
  have hdiff : weightedScoreFullPt P S des HP.a HP.p θ - weightedScorePt P S des HP.a HP.p θ =
      ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
        (star (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) *ᵥ
            (markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1))) ⬝ᵥ
          (weightedMarkSum P S des HP.a r *ᵥ
            (markSetProj (k := k) P M *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)))).re := by
    have hpref : weightedMarkOpFull P S des HP.a -
        LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) * weightedMarkTest P S des HP.a =
        LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S * ctrl1BotOut S) *
          ∑ r : SampleSeq P.L des,
            (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
              weightedMarkSum P S des HP.a r *
              devOut P (LC.Ref k) (sampleDevice P.L des) r := by
      have hsub_op : ∀ A B : CMatrix ((Fin 2 × Fin D) × LC.Ref k),
          LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) A - LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) B =
            LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (A - B) := fun A B => by
        ext ω ω'; simp only [Matrix.sub_apply, LC.outRefOp_apply]; split_ifs <;> simp
      rw [weightedMarkOpFull, weightedMarkTest, ← Matrix.mul_assoc, LC.outRefOp_mul,
        ← Matrix.sub_mul, hsub_op, LAppMarkScoreAux.parityZ_mul_ctrlBotOut_add_ctrl1]
    rw [weightedScoreFullPt, weightedScorePt, ← Complex.sub_re, ← dotProduct_sub,
      ← Matrix.sub_mulVec, hpref, Matrix.mul_sum, Matrix.sum_mulVec,
      dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    set D_r := devOut P (LC.Ref k) (sampleDevice P.L des) r
    set Q₁ := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S)
    set Zp := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S)
    have hterm_eq : star w ⬝ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S * ctrl1BotOut S) *
            D_rᴴ * weightedMarkSum P S des HP.a r * D_r) *ᵥ w) =
        ∑ M : Finset (Fin P.L),
          star (Zp *ᵥ (markSetProj (k := k) P M *ᵥ (D_r *ᵥ w1))) ⬝ᵥ
            (weightedMarkSum P S des HP.a r *ᵥ (markSetProj (k := k) P M *ᵥ (D_r *ᵥ w1))) := by
      have hQ₁_sq : Q₁ * Q₁ = Q₁ := by rw [LC.outRefOp_mul, ctrl1BotOut_mul_self]
      have hQ₁_h : Q₁ᴴ = Q₁ := by rw [LC.outRefOp_conjTranspose, (ctrl1BotOut_isHermitian S).eq]
      have hZp_h : Zpᴴ = Zp := by rw [LC.outRefOp_conjTranspose, (LC.parityZ_isHermitian S).eq]
      have hcQ₁D : Q₁ * D_r = D_r * Q₁ := (LAppMarkScoreAux.commute_outRefOp_devOut P des _ r).eq
      have hcZpD : Zp * D_rᴴ = D_rᴴ * Zp := by
        have h := congrArg Matrix.conjTranspose (LAppMarkScoreAux.commute_outRefOp_devOut P des (LC.parityZ S) r).eq
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hZp_h] at h
        exact h.symm
      have hcQ₁Dh : Q₁ * D_rᴴ = D_rᴴ * Q₁ := by
        have h := congrArg Matrix.conjTranspose hcQ₁D
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ₁_h] at h
        exact h.symm
      have hcQ₁W : Q₁ * weightedMarkSum P S des HP.a r = weightedMarkSum P S des HP.a r * Q₁ :=
        (LAppMarkScoreAux.commute_outRefOp_weightedMarkSum_of_comm P S (ctrl1BotOut S)
          (fun A => by
            rw [Commute, SemiconjBy, ctrl1BotOut, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
              Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul])
          (fun A => by
            rw [Commute, SemiconjBy, ctrl1BotOut, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
              Matrix.one_mul, (LAppMarkScoreAux.commute_pathProj_lens_op S .bot A).eq])
          des HP.a r).eq
      have hrew : star w ⬝ᵥ
            ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S * ctrl1BotOut S) *
              D_rᴴ * weightedMarkSum P S des HP.a r * D_r) *ᵥ w) =
          star (Zp *ᵥ (D_r *ᵥ w1)) ⬝ᵥ (weightedMarkSum P S des HP.a r *ᵥ (D_r *ᵥ w1)) := by
        have hmat : LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S * ctrl1BotOut S) *
              D_rᴴ * weightedMarkSum P S des HP.a r * D_r =
            Q₁ᴴ * D_rᴴ * Zpᴴ * weightedMarkSum P S des HP.a r * D_r * Q₁ := by
          rw [hQ₁_h, hZp_h, ← (LAppMarkScoreAux.commute_ctrl1BotOut_parityZ S).eq, ← LC.outRefOp_mul]
          calc Q₁ * Zp * D_rᴴ * weightedMarkSum P S des HP.a r * D_r
              = Q₁ * Q₁ * Zp * D_rᴴ * weightedMarkSum P S des HP.a r * D_r := by rw [hQ₁_sq]
            _ = Q₁ * (Q₁ * Zp) * D_rᴴ * weightedMarkSum P S des HP.a r * D_r := by
                  simp only [Matrix.mul_assoc]
            _ = Q₁ * Zp * (Q₁ * D_rᴴ) * weightedMarkSum P S des HP.a r * D_r := by
                  have hQZ : Q₁ * Zp = Zp * Q₁ := by
                    rw [LC.outRefOp_mul, LC.outRefOp_mul,
                      (LAppMarkScoreAux.commute_ctrl1BotOut_parityZ S).eq]
                  calc Q₁ * (Q₁ * Zp) * D_rᴴ * weightedMarkSum P S des HP.a r * D_r
                      = Q₁ * (Zp * Q₁) * D_rᴴ * weightedMarkSum P S des HP.a r * D_r := by rw [hQZ]
                    _ = Q₁ * Zp * (Q₁ * D_rᴴ) * weightedMarkSum P S des HP.a r * D_r := by
                          simp only [Matrix.mul_assoc]
            _ = Q₁ * Zp * D_rᴴ * (Q₁ * weightedMarkSum P S des HP.a r) * D_r := by
                  rw [hcQ₁Dh]; simp only [Matrix.mul_assoc]
            _ = Q₁ * Zp * D_rᴴ * weightedMarkSum P S des HP.a r * (Q₁ * D_r) := by
                  rw [hcQ₁W]; simp only [Matrix.mul_assoc]
            _ = Q₁ * D_rᴴ * Zp * weightedMarkSum P S des HP.a r * D_r * Q₁ := by
                  rw [hcQ₁D]
                  have : Q₁ * Zp * D_rᴴ = Q₁ * D_rᴴ * Zp := by
                    rw [Matrix.mul_assoc, hcZpD, ← Matrix.mul_assoc]
                  rw [this]; simp only [Matrix.mul_assoc]
        calc star w ⬝ᵥ ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S * ctrl1BotOut S) *
                D_rᴴ * weightedMarkSum P S des HP.a r * D_r) *ᵥ w)
            = star w ⬝ᵥ ((Q₁ᴴ * D_rᴴ * Zpᴴ * weightedMarkSum P S des HP.a r * D_r * Q₁) *ᵥ w) := by
                rw [hmat]
          _ = star w ⬝ᵥ (Q₁ᴴ *ᵥ (D_rᴴ *ᵥ (Zpᴴ *ᵥ (weightedMarkSum P S des HP.a r *ᵥ
                (D_r *ᵥ (Q₁ *ᵥ w)))))) := by
                simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          _ = star (Q₁ *ᵥ w) ⬝ᵥ (D_rᴴ *ᵥ (Zpᴴ *ᵥ (weightedMarkSum P S des HP.a r *ᵥ
                (D_r *ᵥ w1)))) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
          _ = star (D_r *ᵥ w1) ⬝ᵥ (Zpᴴ *ᵥ (weightedMarkSum P S des HP.a r *ᵥ
                (D_r *ᵥ w1))) := by
                rw [show Q₁ *ᵥ w = w1 from rfl, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
          _ = star (Zp *ᵥ (D_r *ᵥ w1)) ⬝ᵥ (weightedMarkSum P S des HP.a r *ᵥ
                (D_r *ᵥ w1)) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      rw [hrew]
      have hrew_M := LAppMarkScoreAux.sector_sum_inner_eq P S (weightedMarkSum P S des HP.a r)
        (fun M => LAppMarkScoreAux.commute_markSetProj_weightedMarkSum P S M des HP.a r)
        (D_r *ᵥ w1)
      simpa only [Zp] using hrew_M
    simp only [Matrix.mul_assoc] at hterm_eq ⊢
    rw [hterm_eq, Complex.re_sum]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun M _ hM => ?_
    have hsub : ¬ M ⊆ markSlotsA P := fun h => hM (Finset.mem_powerset.2 h)
    have h0 : markSetProj (k := k) P M *ᵥ (D_r *ᵥ w1) = 0 := by
      have hc1 : Commute (markSetProj (k := k) P M) D_r :=
        LAppMarkScoreAux.commute_markSetProj_devOut P des M r
      have hc2 : Commute (markSetProj (k := k) P M) Q₁ :=
        LAppMarkScoreAux.commute_markSetProj_outRefOp P M (ctrl1BotOut S)
      have hc3 : Commute (markSetProj (k := k) P M)
          (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ := by
        rw [LC.outRefOp_conjTranspose]
        exact LAppMarkScoreAux.commute_markSetProj_outRefOp P M _
      calc markSetProj (k := k) P M *ᵥ (D_r *ᵥ w1)
          = D_r *ᵥ (markSetProj (k := k) P M *ᵥ w1) := by
              rw [Matrix.mulVec_mulVec, hc1.eq, ← Matrix.mulVec_mulVec]
        _ = D_r *ᵥ (Q₁ *ᵥ (markSetProj (k := k) P M *ᵥ w)) := by
              congr 1
              rw [show w1 = Q₁ *ᵥ w from rfl, Matrix.mulVec_mulVec, hc2.eq, ← Matrix.mulVec_mulVec]
        _ = D_r *ᵥ (Q₁ *ᵥ ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ *ᵥ
              (markSetProj (k := k) P M *ᵥ
                LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false)))) := by
              congr 2
              rw [show w = _ *ᵥ _ from rfl, Matrix.mulVec_mulVec, hc3.eq, ← Matrix.mulVec_mulVec]
        _ = 0 := by
              rw [LAppMarkScoreAux.markSetProj_mul_eq_of_subset_zero P _ _ _ hsub,
                Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
    simp [h0]
  rw [hdiff]
  calc |∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
          (star (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) *ᵥ
              (markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1))) ⬝ᵥ
            (weightedMarkSum P S des HP.a r *ᵥ
              (markSetProj (k := k) P M *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)))).re|
      ≤ ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
          ‖star (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) *ᵥ
              (markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1))) ⬝ᵥ
            (weightedMarkSum P S des HP.a r *ᵥ
              (markSetProj (k := k) P M *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)))‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun M _ =>
            Complex.abs_re_le_norm _))
    _ ≤ ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
          (12 + 24 * (M.card : ℝ) / (4 : ℝ) ^ k) *
            ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun M hM => ?_
        set z := markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)
        set z' := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) *ᵥ z
        refine weighted_mark_on_sector_le P S des HP.a_pos.le cs.lam_pos.le hlam8 hbd r M
          (Finset.mem_powerset.1 hM) z z' ?_ ?_ ?_
        · intro ω hω; dsimp only [z]; rw [markSetProj, Matrix.mulVec_diagonal, if_neg hω, zero_mul]
        · intro ω hω
          have hc := (LAppMarkScoreAux.commute_markSetProj_outRefOp P M (LC.parityZ S)).symm.eq
          have : z' = markSetProj (k := k) P M *ᵥ
              (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) := by
            simp only [z', z, Matrix.mulVec_mulVec, Matrix.mul_assoc, hc]
          rw [this, markSetProj, Matrix.mulVec_diagonal, if_neg hω, zero_mul]
        · rw [LAppMarkScoreAux.normSq_outRefOp_unitary P (LAppMarkScoreAux.parityZ_unitary S) z]
    _ = 12 * ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
            ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 +
          24 * ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
            ((M.card : ℝ) / (4 : ℝ) ^ k) *
              ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 := by
        calc ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
                (12 + 24 * (M.card : ℝ) / (4 : ℝ) ^ k) *
                  ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                    (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2
            = ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
                (12 * ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                    (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 +
                  24 * (((M.card : ℝ) / (4 : ℝ) ^ k) * ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                    (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = 12 * ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
                ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                  (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 +
              24 * ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
                ((M.card : ℝ) / (4 : ℝ) ^ k) *
                  ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                    (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 12 * ε + 24 * (3 * (cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ) := by
        refine add_le_add ?_ ?_
        · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          calc ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
                  ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                    (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2
              ≤ ∑ r : SampleSeq P.L des, ∑ M : Finset (Fin P.L),
                  ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                    (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 :=
                Finset.sum_le_sum fun r _ => Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.subset_univ _) fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
            _ = ∑ ω, ‖w1 ω‖ ^ 2 := by
                simp_rw [LAppMarkScoreAux.sum_markSetProj_normSq P]
                exact LAppMarkScoreAux.sum_devOut_normSq P des w1
            _ ≤ ε := ctrl1_bot_mass_le_of_error P S (LC.highP_mem_Icc HP) θ hP_box
        · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hle_bot : ∀ (r : SampleSeq P.L des) (M : Finset (Fin P.L)),
              ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 ≤
              ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) ω‖ ^ 2 := by
            intro r M
            have h1 : markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1) =
                LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ
                  (markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) := by
              have hc1 := (LAppMarkScoreAux.commute_outRefOp_devOut P des (ctrl1BotOut S) r).symm.eq
              have hc2 := (LAppMarkScoreAux.commute_markSetProj_outRefOp P M (ctrl1BotOut S)).eq
              calc markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                      (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ w))
                  = markSetProj (k := k) P M *ᵥ
                      (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ
                        (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) := by
                      congr 1; rw [Matrix.mulVec_mulVec, hc1, ← Matrix.mulVec_mulVec]
                _ = LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ
                      (markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) := by
                      rw [Matrix.mulVec_mulVec, hc2, ← Matrix.mulVec_mulVec]
            have h2 : markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot) =
                LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
                  (markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) := by
              have hc1 := (LAppMarkScoreAux.commute_outRefOp_devOut P des (botOut S) r).symm.eq
              have hc2 := (LAppMarkScoreAux.commute_markSetProj_outRefOp P M (botOut S)).eq
              calc markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                      (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ w))
                  = markSetProj (k := k) P M *ᵥ
                      (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
                        (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) := by
                      congr 1; rw [Matrix.mulVec_mulVec, hc1, ← Matrix.mulVec_mulVec]
                _ = LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
                      (markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) := by
                      rw [Matrix.mulVec_mulVec, hc2, ← Matrix.mulVec_mulVec]
            rw [h1, h2]
            exact LAppMarkScoreAux.normSq_ctrl1BotOut_le_botOut P S _
          calc ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
                  ((M.card : ℝ) / (4 : ℝ) ^ k) *
                    ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                      (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2
              ≤ ∑ r : SampleSeq P.L des, ∑ M : Finset (Fin P.L),
                  ((M.card : ℝ) / (4 : ℝ) ^ k) *
                    ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                      (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) ω‖ ^ 2 :=
                Finset.sum_le_sum fun r _ =>
                  (Finset.sum_le_sum fun M _ =>
                    mul_le_mul_of_nonneg_left (hle_bot r M) (by positivity)).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
                    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            _ ≤ 3 * (cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ :=
                LAppMarkScoreAux.bot_weight_sum_high_of_error P S HP hc des hε θ hP_box hP_mix
    _ = 12 * ε + 72 * (cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ := by ring

end ControlOne

/-! ### Replacing `Φ_{R u_s} - I/N` by `J_s(R)` and `[H17]` (`weighted_score_ge`) -/

section Main

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

set_option maxHeartbeats 1200000 in
/-- **Pointwise score comparison in terms of an abstract diagonal-Gram bound `α`** (`[H17]`
(3)–(5)): for any good-sample set `good` on which `av(markDiff * markDiffᴴ) ≤ α` at every `A`-slot,
replacing `Φ_{R u_s} - I/N` by `J_s(R)` changes the full-control score by at most
`(2 √((1 + 3(δ + 1/N))(α + 75(δ + 1/N))) + α + 114(δ + 1/N)) f + 96 b · Pr[goodᶜ]`. -/
theorem replace_by_J_pt_of_alpha [NeZero D] {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (des : Design (TC.Dat k)) {ε : ℝ} (hP : P.ErrLE ε)
    (hlam8 : cs.lam ≤ 1 / 8) (hε : ε ≤ HP.p / 2) (θ : LC.Theta2 k)
    (good : Set (SampleSeq P.L des)) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ r ∈ good, ∀ s ∈ markSlotsA P,
      (avg (markDiff des P.pattern HP.a s r * (markDiff des P.pattern HP.a s r)ᴴ)).re ≤ α) :
    |slopeScorePt P S HP.p θ - weightedScoreFullPt P S des HP.a HP.p θ| ≤
      (2 * Real.sqrt ((1 + 3 * (cs.δ + 1 / (4 : ℝ) ^ k)) *
            (α + 75 * (cs.δ + 1 / (4 : ℝ) ^ k))) +
          (α + 114 * (cs.δ + 1 / (4 : ℝ) ^ k))) * botProb P S HP.p 0 0 0 θ +
        96 * HP.b * badSampleMass P S des HP.p θ good := by
  classical
  have hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
    have hL : P.L ≤ 2 * HP.m := by
      have := hc.countA_le; have := hc.countB_le; have := HP.ℓ_le_m; have := P.countA_add_countB; omega
    have hL' : (P.L : ℝ) ≤ 2 * (HP.b * 4 ^ k) := by
      calc (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
        _ = 2 * (HP.b * 4 ^ k) := by rw [HP.hm]
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    refine (mul_le_mul_of_nonneg_left hL' HP.a_pos.le).trans_eq ?_
    rw [TC.HighParams.a, TC.HighParams.T₀, h4]
    field_simp [HP.b_pos.ne', h2.ne']
  set w := LC.markW P S HP.p 0 0 0 θ
  set wBot := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ w
  set Zp := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S)
  let z : SampleSeq P.L des → Finset (Fin P.L) → _ := fun r M =>
    markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)
  let z' : SampleSeq P.L des → Finset (Fin P.L) → _ := fun r M => Zp *ᵥ z r M
  have hz_supp : ∀ r M ω, markSet ω.2.2 ≠ M → z r M ω = 0 := fun r M ω hω => by
    dsimp only [z]; rw [markSetProj, Matrix.mulVec_diagonal, if_neg hω, zero_mul]
  have hz'_supp : ∀ r M ω, markSet ω.2.2 ≠ M → z' r M ω = 0 := fun r M ω hω => by
    have hc := (LAppMarkScoreAux.commute_markSetProj_outRefOp P M (LC.parityZ S)).symm.eq
    have heq : z' r M = markSetProj (k := k) P M *ᵥ
        (Zp *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) := by
      calc z' r M
          = Zp *ᵥ (markSetProj (k := k) P M *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) := rfl
        _ = (Zp * markSetProj (k := k) P M) *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot) :=
              Matrix.mulVec_mulVec ..
        _ = (markSetProj (k := k) P M * Zp) *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot) := by rw [hc]
        _ = markSetProj (k := k) P M *ᵥ
              (Zp *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) :=
              (Matrix.mulVec_mulVec ..).symm
    rw [heq, markSetProj, Matrix.mulVec_diagonal, if_neg hω, zero_mul]
  have hz'_norm : ∀ r M, ∑ ω, ‖z' r M ω‖ ^ 2 ≤ ∑ ω, ‖z r M ω‖ ^ 2 := fun r M =>
    (LAppMarkScoreAux.normSq_outRefOp_unitary P (LAppMarkScoreAux.parityZ_unitary S) (z r M)).le
  have hdiff : slopeScorePt P S HP.p θ - weightedScoreFullPt P S des HP.a HP.p θ =
      ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
        (star (z' r M) ⬝ᵥ
          ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ z r M)).re := by
    have hslope_eq : LC.slopeOp P S *ᵥ w =
        LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markBotSigma S) *ᵥ (markUnweightedSum P S *ᵥ w) := by
      rw [LC.slopeOp, markUnweightedSum, ← Matrix.mulVec_mulVec]
      congr 1
      rw [Matrix.sum_mulVec, Matrix.sum_mulVec]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
      have hs_true : P.pattern s = true := by
        simp only [markSlotsA, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false] at hs
        exact hs
      have h0 : LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *ᵥ w = 0 := by
        have hM : ∑ M : Finset (Fin P.L), markSetProj (k := k) P M *ᵥ w = w := by
          rw [← Matrix.sum_mulVec, sum_markSetProj, Matrix.one_mulVec]
        rw [← hM, Matrix.mulVec_sum]
        refine Finset.sum_eq_zero fun M _ => ?_
        by_cases hsub : M ⊆ markSlotsA P
        · have hnot : s ∉ M := fun hsm => hs (hsub hsm)
          funext ω
          rw [LAppMarkScoreAux.markSignAt_eq_diagonal, Matrix.mulVec_diagonal,
            markSetProj, Matrix.mulVec_diagonal, Pi.zero_apply]
          by_cases hωM : markSet ω.2.2 = M
          · have hnm : isMarkRegA (ω.2.2 s) = false := by
              have : s ∉ markSet ω.2.2 := by rwa [hωM]
              simpa [markSet] using this
            cases hc : ω.2.2 s with
            | none => simp
            | some x => cases x with
              | inl l => cases l <;> simp [hc, isMarkRegA, LC.Lab2.isMark] at hnm ⊢
              | inr _ => simp
          · simp [hωM]
        · have hc : Commute (markSetProj (k := k) P M)
              (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ := by
            rw [LC.outRefOp_conjTranspose]
            exact LAppMarkScoreAux.commute_markSetProj_outRefOp P M _
          have hw0 : markSetProj (k := k) P M *ᵥ w = 0 := by
            rw [show w = _ *ᵥ _ from rfl, Matrix.mulVec_mulVec, hc.eq, ← Matrix.mulVec_mulVec,
              LAppMarkScoreAux.markSetProj_mul_eq_of_subset_zero P _ _ _ hsub, Matrix.mulVec_zero]
          rw [hw0, Matrix.mulVec_zero]
      have hcomm : Commute (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s))
          (((LC.outRegs P S).bellAt .ref (.slotIn s) - (4 ^ k : ℂ)⁻¹ • 1) *
            (LC.outRegs P S).bellAt .out (.slotOut s)) :=
        ((LAppMarkScoreAux.markSignAt_commute_bell_pair P S s).1.sub_right
          (Commute.smul_right (Commute.one_right _) (4 ^ k : ℂ)⁻¹)).mul_right
          (LAppMarkScoreAux.markSignAt_commute_bell_pair P S s).2
      rw [Matrix.mul_assoc, hcomm.eq, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    rw [slopeScorePt, weightedScoreFullPt, ← Complex.sub_re, ← dotProduct_sub, ← Matrix.sub_mulVec]
    have hrew : (LC.slopeOp P S - weightedMarkOpFull P S des HP.a) *ᵥ w =
        ∑ r : SampleSeq P.L des,
          (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ
            (Zp *ᵥ ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot))) := by
      have hsum_unw : LC.slopeOp P S *ᵥ w =
          ∑ r : SampleSeq P.L des,
            (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ
              (Zp *ᵥ (markUnweightedSum P S *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot))) := by
        have hcomp := devOut_complete P (LC.Ref k) (sampleDevice P.L des)
        have h1 : LC.slopeOp P S *ᵥ w = (Zp * markUnweightedSum P S) *ᵥ wBot := by
          rw [hslope_eq, ← LAppMarkScoreAux.parityZ_mul_botOut, ← LC.outRefOp_mul,
            ← Matrix.mulVec_mulVec]
          calc Zp *ᵥ (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ (markUnweightedSum P S *ᵥ w))
              = Zp *ᵥ (markUnweightedSum P S *ᵥ wBot) := by
                  congr 1
                  rw [Matrix.mulVec_mulVec,
                    (LAppMarkScoreAux.commute_botOut_markUnweightedSum P S).eq,
                    ← Matrix.mulVec_mulVec]
            _ = (Zp * markUnweightedSum P S) *ᵥ wBot := by rw [Matrix.mulVec_mulVec]
        rw [h1]
        conv_lhs => rw [← Matrix.one_mul (Zp * markUnweightedSum P S), ← hcomp, Finset.sum_mul,
          Matrix.sum_mulVec]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hcd1 : Commute (devOut P (LC.Ref k) (sampleDevice P.L des) r) Zp :=
          (LAppMarkScoreAux.commute_outRefOp_devOut P des (LC.parityZ S) r).symm
        have hcd2 : Commute (devOut P (LC.Ref k) (sampleDevice P.L des) r) (markUnweightedSum P S) :=
          LAppMarkScoreAux.commute_devOut_markUnweightedSum P S des r
        rw [Matrix.mul_assoc, (hcd1.mul_right hcd2).eq]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hsum_w : weightedMarkOpFull P S des HP.a *ᵥ w =
          ∑ r : SampleSeq P.L des,
            (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ
              (Zp *ᵥ (weightedMarkSum P S des HP.a r *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot))) := by
        rw [weightedMarkOpFull, ← LAppMarkScoreAux.parityZ_mul_botOut, ← LC.outRefOp_mul,
          Matrix.mul_assoc, Finset.mul_sum, Finset.mul_sum, Matrix.sum_mulVec]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h1 : Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S))
            (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ := by
          have h := congrArg Matrix.conjTranspose
            (LAppMarkScoreAux.commute_outRefOp_devOut P des (botOut S) r).eq
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, LC.outRefOp_conjTranspose,
            (botOut_isHermitian S).eq] at h
          exact h.symm
        have h2 : Commute Zp (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ := by
          have h := congrArg Matrix.conjTranspose
            (LAppMarkScoreAux.commute_outRefOp_devOut P des (LC.parityZ S) r).eq
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, LC.outRefOp_conjTranspose,
            (LC.parityZ_isHermitian S).eq] at h
          exact h.symm
        have h3 := LAppMarkScoreAux.commute_botOut_weightedMarkSum P S des HP.a r
        have h4 := LAppMarkScoreAux.commute_outRefOp_devOut P des (botOut S) r
        simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, wBot]
        rw [show Zp * LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *
              (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
              weightedMarkSum P S des HP.a r *
              devOut P (LC.Ref k) (sampleDevice P.L des) r =
            (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ * Zp *
              weightedMarkSum P S des HP.a r *
              devOut P (LC.Ref k) (sampleDevice P.L des) r *
              LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) by
          calc Zp * LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *
                (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
                weightedMarkSum P S des HP.a r *
                devOut P (LC.Ref k) (sampleDevice P.L des) r
              = Zp * (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
                  (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *
                    weightedMarkSum P S des HP.a r) *
                  devOut P (LC.Ref k) (sampleDevice P.L des) r := by
                  rw [Matrix.mul_assoc Zp, h1.eq, ← Matrix.mul_assoc Zp]
                  simp only [Matrix.mul_assoc]
            _ = (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ * Zp *
                  weightedMarkSum P S des HP.a r *
                  (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *
                    devOut P (LC.Ref k) (sampleDevice P.L des) r) := by
                  rw [h2.eq, h3.eq]; simp only [Matrix.mul_assoc]
            _ = (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ * Zp *
                  weightedMarkSum P S des HP.a r *
                  devOut P (LC.Ref k) (sampleDevice P.L des) r *
                  LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) := by
                  rw [h4.eq]; simp only [Matrix.mul_assoc]]
      rw [Matrix.sub_mulVec, hsum_unw, hsum_w, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub]
    rw [hrew, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hZp_h : Zpᴴ = Zp := by rw [LC.outRefOp_conjTranspose, (LC.parityZ_isHermitian S).eq]
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
      Matrix.dotProduct_mulVec,
      show star (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w) ᵥ* Zp =
          star (Zp *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) by
        symm; rw [Matrix.star_mulVec, hZp_h]]
    have hbot_ket : star (Zp *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) ⬝ᵥ
          ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ
            (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) =
        star (Zp *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) ⬝ᵥ
          ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ
            (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) := by
      set B := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S)
      set D_r := devOut P (LC.Ref k) (sampleDevice P.L des) r
      set T := markUnweightedSum P S - weightedMarkSum P S des HP.a r
      have hB_sq : B * B = B := by rw [LC.outRefOp_mul, botOut_mul_self]
      have hB_h : Bᴴ = B := by rw [LC.outRefOp_conjTranspose, (botOut_isHermitian S).eq]
      have hB_T : Commute B T := (LAppMarkScoreAux.commute_botOut_markUnweightedSum P S).sub_right
        (LAppMarkScoreAux.commute_botOut_weightedMarkSum P S des HP.a r)
      have hB_Zp : Commute B Zp := by
        rw [Commute, SemiconjBy, LC.outRefOp_mul, LC.outRefOp_mul,
          (LAppMarkScoreAux.commute_botOut_parityZ S).eq]
      have hB_D : Commute B D_r := LAppMarkScoreAux.commute_outRefOp_devOut P des (botOut S) r
      have hTw : T *ᵥ (D_r *ᵥ wBot) = B *ᵥ (T *ᵥ (D_r *ᵥ wBot)) := by
        calc T *ᵥ (D_r *ᵥ (B *ᵥ w))
            = T *ᵥ (B *ᵥ (D_r *ᵥ (B *ᵥ w))) := by
                congr 1
                calc D_r *ᵥ (B *ᵥ w)
                    = D_r *ᵥ ((B * B) *ᵥ w) := by rw [hB_sq]
                  _ = D_r *ᵥ (B *ᵥ (B *ᵥ w)) := by rw [← Matrix.mulVec_mulVec]
                  _ = B *ᵥ (D_r *ᵥ (B *ᵥ w)) := by
                      rw [Matrix.mulVec_mulVec, hB_D.symm.eq, ← Matrix.mulVec_mulVec]
          _ = B *ᵥ (T *ᵥ (D_r *ᵥ wBot)) := by
                rw [Matrix.mulVec_mulVec, hB_T.symm.eq, ← Matrix.mulVec_mulVec]
      calc star (Zp *ᵥ (D_r *ᵥ w)) ⬝ᵥ (T *ᵥ (D_r *ᵥ wBot))
          = star (Zp *ᵥ (D_r *ᵥ w)) ⬝ᵥ (B *ᵥ (T *ᵥ (D_r *ᵥ wBot))) := by rw [← hTw]
        _ = star (B *ᵥ (Zp *ᵥ (D_r *ᵥ w))) ⬝ᵥ (T *ᵥ (D_r *ᵥ wBot)) := by
              rw [Matrix.dotProduct_mulVec, show star (Zp *ᵥ (D_r *ᵥ w)) ᵥ* B =
                star (B *ᵥ (Zp *ᵥ (D_r *ᵥ w))) by symm; rw [Matrix.star_mulVec, hB_h]]
        _ = star (Zp *ᵥ (D_r *ᵥ wBot)) ⬝ᵥ (T *ᵥ (D_r *ᵥ wBot)) := by
              congr 2
              calc B *ᵥ (Zp *ᵥ (D_r *ᵥ w))
                  = Zp *ᵥ (B *ᵥ (D_r *ᵥ w)) := by
                      rw [Matrix.mulVec_mulVec, hB_Zp.eq, ← Matrix.mulVec_mulVec]
                _ = Zp *ᵥ (D_r *ᵥ wBot) := by
                      congr 1; rw [Matrix.mulVec_mulVec, hB_D.eq, ← Matrix.mulVec_mulVec]
    have heq_all : star (Zp *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) ⬝ᵥ
          ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ
            (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) =
        ∑ M : Finset (Fin P.L),
          star (z' r M) ⬝ᵥ ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ z r M) :=
      LAppMarkScoreAux.sector_sum_inner_eq P S
        (markUnweightedSum P S - weightedMarkSum P S des HP.a r)
        (fun M => (LAppMarkScoreAux.commute_markSetProj_markUnweightedSum P S M).sub_right
          (LAppMarkScoreAux.commute_markSetProj_weightedMarkSum P S M des HP.a r))
        (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)
    rw [hbot_ket, heq_all, Complex.re_sum]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun M _ hM => ?_
    have hsub : ¬ M ⊆ markSlotsA P := fun h => hM (Finset.mem_powerset.2 h)
    have h0 : z r M = 0 := by
      simp only [z, wBot, w]
      have hc1 := LAppMarkScoreAux.commute_markSetProj_devOut P des M r
      have hc2 := LAppMarkScoreAux.commute_markSetProj_outRefOp P M (botOut S)
      have hc3 : Commute (markSetProj (k := k) P M)
          (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ := by
        rw [LC.outRefOp_conjTranspose]
        exact LAppMarkScoreAux.commute_markSetProj_outRefOp P M _
      calc markSetProj (k := k) P M *ᵥ
            (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
              (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
                ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ *ᵥ
                  LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false))))
          = devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
              (markSetProj (k := k) P M *ᵥ
                (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
                  ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ *ᵥ
                    LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false)))) := by
              rw [Matrix.mulVec_mulVec, hc1.eq, ← Matrix.mulVec_mulVec]
        _ = devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
              (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
                (markSetProj (k := k) P M *ᵥ
                  ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ *ᵥ
                    LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false)))) := by
              congr 1; rw [Matrix.mulVec_mulVec, hc2.eq, ← Matrix.mulVec_mulVec]
        _ = devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
              (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
                ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ *ᵥ
                  (markSetProj (k := k) P M *ᵥ
                    LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false)))) := by
              congr 2; rw [Matrix.mulVec_mulVec, hc3.eq, ← Matrix.mulVec_mulVec]
        _ = 0 := by
              rw [LAppMarkScoreAux.markSetProj_mul_eq_of_subset_zero P _ _ _ hsub,
                Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
    simp [h0, z']
  rw [hdiff]
  set u := cs.δ + 1 / (4 : ℝ) ^ k
  set f := botProb P S HP.p 0 0 0 θ
  have hf0 : 0 ≤ f := botProb_nonneg P S HP.p 0 0 0 θ
  have hu0 : 0 ≤ u := by positivity [cs.δ_pos]
  let goodFin : Finset (SampleSeq P.L des) := Finset.univ.filter fun r => r ∈ good
  let badFin : Finset (SampleSeq P.L des) := Finset.univ.filter fun r => r ∉ good
  have hsplit_sum : ∀ g : SampleSeq P.L des → ℝ,
      ∑ r : SampleSeq P.L des, g r = ∑ r ∈ goodFin, g r + ∑ r ∈ badFin, g r := fun g => by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by by_cases hr : r ∈ good <;> simp [hr]
  have htri : |∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
        (star (z' r M) ⬝ᵥ
          ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ z r M)).re| ≤
      ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
        ‖star (z' r M) ⬝ᵥ
          ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ z r M)‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun M _ =>
        Complex.abs_re_le_norm _))
  rw [hsplit_sum] at htri
  have hgood_le : ∑ r ∈ goodFin, ∑ M ∈ (markSlotsA P).powerset,
        ‖star (z' r M) ⬝ᵥ
          ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ z r M)‖ ≤
      (2 * Real.sqrt ((1 + 3 * u) * (α + 75 * u)) + (α + 114 * u)) * f := by
    let idx := goodFin ×ˢ (markSlotsA P).powerset
    let t : SampleSeq P.L des × Finset (Fin P.L) → ℝ := fun p => ∑ ω, ‖z p.1 p.2 ω‖ ^ 2
    have ht0 : ∀ p, 0 ≤ t p := fun p => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum_t : ∑ p ∈ idx, t p ≤ f := by
      rw [Finset.sum_product]
      calc ∑ r ∈ goodFin, ∑ M ∈ (markSlotsA P).powerset, t (r, M)
          ≤ ∑ r : SampleSeq P.L des, ∑ M : Finset (Fin P.L), t (r, M) :=
            (Finset.sum_le_sum fun r _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) fun _ _ _ => ht0 _).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => ht0 _)
        _ = ∑ ω, ‖wBot ω‖ ^ 2 := by
            simp_rw [t, z, LAppMarkScoreAux.sum_markSetProj_normSq P]
            exact LAppMarkScoreAux.sum_devOut_normSq P des wBot
        _ = f := by
            have := sum_mul_botPart_of_unitary P S (LC.markCorr_mem_unitaryGroup S θ)
              (LAppMarkScoreAux.commute_markCorr_botOut S θ) HP.p 0 0 0 θ (fun _ => 1)
            simpa [wBot, w, f, botProb, LC.markW] using this
    have hsum_mt : ∑ p ∈ idx, ((p.2.card : ℝ) / (4 : ℝ) ^ k) * t p ≤ 3 * u * f := by
      rw [Finset.sum_product]
      calc ∑ r ∈ goodFin, ∑ M ∈ (markSlotsA P).powerset, ((M.card : ℝ) / (4 : ℝ) ^ k) * t (r, M)
          ≤ ∑ r : SampleSeq P.L des, ∑ M : Finset (Fin P.L),
              ((M.card : ℝ) / (4 : ℝ) ^ k) * t (r, M) :=
            (Finset.sum_le_sum fun r _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) fun _ _ _ => mul_nonneg (by positivity) (ht0 _)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (ht0 _))
        _ ≤ 3 * u * f := LAppMarkScoreAux.bot_weight_sum_high P S HP hc des hP hε θ
    have hterm : ∑ r ∈ goodFin, ∑ M ∈ (markSlotsA P).powerset,
          ‖star (z' r M) ⬝ᵥ
            ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ z r M)‖ ≤
        ∑ p ∈ idx, (2 * Real.sqrt ((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) *
              (α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k)) +
            (α + 38 * (p.2.card : ℝ) / (4 : ℝ) ^ k)) * t p := by
      rw [Finset.sum_product]
      refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun M hM => ?_
      have hr' : r ∈ good := (Finset.mem_filter.1 hr).2
      have hM' : M ⊆ markSlotsA P := Finset.mem_powerset.1 hM
      exact mark_diff_on_sector_le P S des HP.a_pos.le cs.lam_pos.le hlam8 hbd hα0 r M hM'
        (fun s hs => hα r hr' s (hM' hs)) (z r M) (z' r M) (hz_supp r M) (hz'_supp r M)
        (hz'_norm r M)
    have hcs_term : ∑ p ∈ idx, Real.sqrt ((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) *
          (α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k)) * t p ≤
        Real.sqrt ((1 + 3 * u) * (α + 75 * u)) * f := by
      let a_p := fun p : SampleSeq P.L des × Finset (Fin P.L) =>
        Real.sqrt ((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p)
      let b_p := fun p : SampleSeq P.L des × Finset (Fin P.L) =>
        Real.sqrt ((α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p)
      have heq_p : ∀ p ∈ idx, Real.sqrt ((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) *
            (α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k)) * t p = a_p p * b_p p := fun p _ => by
        dsimp only [a_p, b_p]
        calc Real.sqrt ((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) *
                (α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k)) * t p
            = Real.sqrt (((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) *
                (α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k)) * (t p) ^ 2) := by
              symm; rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (ht0 p)]
          _ = Real.sqrt (((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p) *
                ((α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p)) := by congr 1; ring
          _ = Real.sqrt ((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p) *
                Real.sqrt ((α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p) :=
              Real.sqrt_mul (mul_nonneg (by positivity) (ht0 p)) _
      calc ∑ p ∈ idx, Real.sqrt ((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) *
              (α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k)) * t p
          = ∑ p ∈ idx, a_p p * b_p p := Finset.sum_congr rfl heq_p
        _ ≤ Real.sqrt (∑ p ∈ idx, (a_p p) ^ 2) * Real.sqrt (∑ p ∈ idx, (b_p p) ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt idx a_p b_p
        _ = Real.sqrt (∑ p ∈ idx, (1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p) *
            Real.sqrt (∑ p ∈ idx, (α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p) := by
            congr 1
            · congr 1; exact Finset.sum_congr rfl fun p _ => Real.sq_sqrt (mul_nonneg (by positivity) (ht0 p))
            · congr 1; exact Finset.sum_congr rfl fun p _ => Real.sq_sqrt (mul_nonneg (by positivity) (ht0 p))
        _ ≤ Real.sqrt ((1 + 3 * u) * f) * Real.sqrt ((α + 75 * u) * f) := by
            refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            · simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
              linarith
            · have h_rew : ∑ p ∈ idx, (α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p =
                  α * ∑ p ∈ idx, t p + 25 * ∑ p ∈ idx, ((p.2.card : ℝ) / (4 : ℝ) ^ k) * t p := by
                simp_rw [add_mul, mul_div_assoc, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
              rw [h_rew]
              have h1 : α * ∑ p ∈ idx, t p ≤ α * f := mul_le_mul_of_nonneg_left hsum_t hα0
              linarith
        _ = Real.sqrt ((1 + 3 * u) * (α + 75 * u)) * f := by
            rw [← Real.sqrt_mul (mul_nonneg (by linarith) hf0),
              show (1 + 3 * u) * f * ((α + 75 * u) * f) =
                ((1 + 3 * u) * (α + 75 * u)) * f ^ 2 by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_sq hf0]
    have hlin_term : ∑ p ∈ idx, (α + 38 * (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p ≤
        (α + 114 * u) * f := by
      have h_rew : ∑ p ∈ idx, (α + 38 * (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p =
          α * ∑ p ∈ idx, t p + 38 * ∑ p ∈ idx, ((p.2.card : ℝ) / (4 : ℝ) ^ k) * t p := by
        simp_rw [add_mul, mul_div_assoc, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h_rew]
      have h1 : α * ∑ p ∈ idx, t p ≤ α * f := mul_le_mul_of_nonneg_left hsum_t hα0
      linarith
    calc _ ≤ ∑ p ∈ idx, (2 * Real.sqrt ((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) *
              (α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k)) +
            (α + 38 * (p.2.card : ℝ) / (4 : ℝ) ^ k)) * t p := hterm
      _ = 2 * ∑ p ∈ idx, Real.sqrt ((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) *
              (α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k)) * t p +
          ∑ p ∈ idx, (α + 38 * (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p := by
          simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * (Real.sqrt ((1 + 3 * u) * (α + 75 * u)) * f) + (α + 114 * u) * f := by linarith
      _ = (2 * Real.sqrt ((1 + 3 * u) * (α + 75 * u)) + (α + 114 * u)) * f := by ring
  have hbad_le : ∑ r ∈ badFin, ∑ M ∈ (markSlotsA P).powerset,
        ‖star (z' r M) ⬝ᵥ
          ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ z r M)‖ ≤
      96 * HP.b * badSampleMass P S des HP.p θ good := by
    have hcoeff_M : ∀ M ∈ (markSlotsA P).powerset,
        2 * Real.sqrt ((1 + (M.card : ℝ) / (4 : ℝ) ^ k) *
            (25 + 25 * (M.card : ℝ) / (4 : ℝ) ^ k)) +
          (25 + 38 * (M.card : ℝ) / (4 : ℝ) ^ k) ≤ 96 * HP.b := by
      intro M hM
      have hcard_le : (M.card : ℝ) ≤ (HP.m : ℝ) := by
        exact_mod_cast ((Finset.card_le_card (Finset.mem_powerset.1 hM)).trans
          (by rw [card_markSlotsA]; exact hc.countA_le))
      have hMN : (M.card : ℝ) / (4 : ℝ) ^ k ≤ HP.b := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ k), ← HP.hm]
        exact hcard_le
      have hsqrt_eq : Real.sqrt ((1 + (M.card : ℝ) / (4 : ℝ) ^ k) *
            (25 + 25 * (M.card : ℝ) / (4 : ℝ) ^ k)) =
          5 * (1 + (M.card : ℝ) / (4 : ℝ) ^ k) := by
        rw [show (1 + (M.card : ℝ) / (4 : ℝ) ^ k) * (25 + 25 * (M.card : ℝ) / (4 : ℝ) ^ k) =
            (5 * (1 + (M.card : ℝ) / (4 : ℝ) ^ k)) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      rw [hsqrt_eq]
      have hb1 : (1 : ℝ) ≤ HP.b := HP.one_le_b
      have h38 : 38 * (M.card : ℝ) / (4 : ℝ) ^ k = 38 * ((M.card : ℝ) / (4 : ℝ) ^ k) :=
        mul_div_assoc _ _ _
      linarith [hb1, hMN, h38]
    have hmass_r : ∀ r : SampleSeq P.L des,
        ∑ M ∈ (markSlotsA P).powerset, ∑ ω, ‖z r M ω‖ ^ 2 ≤
          devMass P (sampleDevice P.L des)
            (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false) r := by
      intro r
      calc ∑ M ∈ (markSlotsA P).powerset, ∑ ω, ‖z r M ω‖ ^ 2
          ≤ ∑ M : Finset (Fin P.L), ∑ ω, ‖z r M ω‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => sq_nonneg _
        _ = ∑ ω, ‖(devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot) ω‖ ^ 2 :=
            LAppMarkScoreAux.sum_markSetProj_normSq P _
        _ = ∑ ω, ‖(LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) ω‖ ^ 2 := by
            rw [show wBot = LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ w from rfl,
              Matrix.mulVec_mulVec,
              (LAppMarkScoreAux.commute_outRefOp_devOut P des (botOut S) r).symm.eq,
              ← Matrix.mulVec_mulVec]
        _ ≤ ∑ ω, ‖(devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w) ω‖ ^ 2 := by
            have hnn : 0 ≤ ∑ ω, ‖((1 - LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S)) *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) ω‖ ^ 2 :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hpyth : ∑ ω, ‖(LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
                  (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) ω‖ ^ 2 +
                ∑ ω, ‖((1 - LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S)) *ᵥ
                  (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) ω‖ ^ 2 =
                ∑ ω, ‖(devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w) ω‖ ^ 2 := by
              set u := devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w
              set Q := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S)
              have hQh : Qᴴ = Q := by rw [LC.outRefOp_conjTranspose, (botOut_isHermitian S).eq]
              have hQQ : Q * Q = Q := by rw [LC.outRefOp_mul, botOut_mul_self]
              have h1h : (1 - Q)ᴴ = 1 - Q := by
                rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQh]
              have h1sq : (1 - Q) * (1 - Q) = 1 - Q := by
                rw [sub_mul, one_mul, mul_sub, mul_one, hQQ, sub_self, sub_zero]
              have ha : ∑ ω, ‖(Q *ᵥ u) ω‖ ^ 2 = (star u ⬝ᵥ (Q *ᵥ u)).re := by
                have : star (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) = star u ⬝ᵥ (Q *ᵥ u) := by
                  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQh, hQQ]
                rw [← this, LAppMarkScoreAux.star_dotProduct_self_eq, Complex.ofReal_re]
              have hb : ∑ ω, ‖((1 - Q) *ᵥ u) ω‖ ^ 2 = (star u ⬝ᵥ ((1 - Q) *ᵥ u)).re := by
                have : star ((1 - Q) *ᵥ u) ⬝ᵥ ((1 - Q) *ᵥ u) = star u ⬝ᵥ ((1 - Q) *ᵥ u) := by
                  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h1h, h1sq]
                rw [← this, LAppMarkScoreAux.star_dotProduct_self_eq, Complex.ofReal_re]
              rw [ha, hb, ← Complex.add_re, ← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel,
                Matrix.one_mulVec, LAppMarkScoreAux.star_dotProduct_self_eq, Complex.ofReal_re]
            linarith
        _ = devMass P (sampleDevice P.L des)
              (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false) r := by
            have hcomm : devOut P (LC.Ref k) (sampleDevice P.L des) r *
                (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ =
                (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ *
                  devOut P (LC.Ref k) (sampleDevice P.L des) r := by
              rw [LC.outRefOp_conjTranspose]
              exact (LAppMarkScoreAux.commute_outRefOp_devOut P des _ r).symm.eq
            have hU : ((LC.markCorr S θ)ᴴ)ᴴ * (LC.markCorr S θ)ᴴ = 1 := by
              rw [Matrix.conjTranspose_conjTranspose]
              have h := Matrix.mem_unitaryGroup_iff.1 (LC.markCorr_mem_unitaryGroup S θ)
              rwa [Matrix.star_eq_conjTranspose] at h
            rw [show w = (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ *ᵥ
                  LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false) from rfl,
              Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec,
              LC.outRefOp_conjTranspose, LAppMarkScoreAux.normSq_outRefOp_unitary P hU,
              ← devFinal_eq, devMass]
    calc ∑ r ∈ badFin, ∑ M ∈ (markSlotsA P).powerset,
            ‖star (z' r M) ⬝ᵥ
              ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ z r M)‖
        ≤ ∑ r ∈ badFin, ∑ M ∈ (markSlotsA P).powerset,
            (96 * HP.b) * ∑ ω, ‖z r M ω‖ ^ 2 := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun M hM => ?_
          have h1 := mark_diff_on_sector_le P S des HP.a_pos.le cs.lam_pos.le hlam8 hbd
            (by norm_num : (0 : ℝ) ≤ 25) r M (Finset.mem_powerset.1 hM)
            (fun s _ => avg_markDiff_sq_le_uncond des P.pattern HP.a_pos.le cs.lam_pos.le hlam8
              hbd s r)
            (z r M) (z' r M) (hz_supp r M) (hz'_supp r M) (hz'_norm r M)
          exact h1.trans (mul_le_mul_of_nonneg_right (hcoeff_M M hM)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = 96 * HP.b * ∑ r ∈ badFin, ∑ M ∈ (markSlotsA P).powerset, ∑ ω, ‖z r M ω‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 96 * HP.b * ∑ r ∈ badFin,
            devMass P (sampleDevice P.L des)
              (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false) r :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hmass_r r)
            (mul_nonneg (by norm_num) HP.b_pos.le)
      _ = 96 * HP.b * badSampleMass P S des HP.p θ good := by
          refine congrArg (96 * HP.b * ·) ?_
          rw [badSampleMass, Finset.sum_filter]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : r ∈ good <;> simp [hr]
  rw [hsplit_sum (fun r => ∑ M ∈ (markSlotsA P).powerset,
    ‖star (z' r M) ⬝ᵥ ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ z r M)‖)] at htri
  rw [hsplit_sum (fun r => ∑ M ∈ (markSlotsA P).powerset,
    (star (z' r M) ⬝ᵥ ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ z r M)).re)]
  linarith

/-- **`replace_by_J`** (`[H17]` (3)–(5)): when `α + δ + 1/N ≤ 1`, replacing `Φ_{R u_s} - I/N` by
`J_s(R)` (and restricting to control `0`) changes the mark score by at most
`221 √(α + δ + 1/N) f + 12 ε + 96 b · Pr[goodᶜ]`. -/
theorem replace_by_J [NeZero D] {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (des : Design (TC.Dat k)) {ε : ℝ} (hP : P.ErrLE ε)
    (hlam8 : cs.lam ≤ 1 / 8) (hε : ε ≤ HP.p / 2) (θ : LC.Theta2 k)
    (good : Set (SampleSeq P.L des)) {α : ℝ} (hα0 : 0 ≤ α)
    (ht1 : α + cs.δ + 1 / (4 : ℝ) ^ k ≤ 1)
    (hα : ∀ r ∈ good, ∀ s ∈ markSlotsA P,
      (avg (markDiff des P.pattern HP.a s r * (markDiff des P.pattern HP.a s r)ᴴ)).re ≤ α) :
    |slopeScorePt P S HP.p θ - weightedScorePt P S des HP.a HP.p θ| ≤
      221 * Real.sqrt (α + cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ +
        12 * ε + 96 * HP.b * badSampleMass P S des HP.p θ good := by
  set u := cs.δ + 1 / (4 : ℝ) ^ k
  set t := α + u
  have hu0 : 0 ≤ u := by positivity [cs.δ_pos]
  have ht0 : 0 ≤ t := by linarith
  have ht1' : t ≤ 1 := by simpa [t, u, add_assoc] using ht1
  have hu_le_t : u ≤ t := by linarith
  have h1 := replace_by_J_pt_of_alpha P S HP hc des hP hlam8 hε θ good hα0 hα
  have h2 := abs_weightedScoreFullPt_sub_weightedScorePt_le P S HP hc des hP hlam8 hε θ
  have htri : |slopeScorePt P S HP.p θ - weightedScorePt P S des HP.a HP.p θ| ≤
      |slopeScorePt P S HP.p θ - weightedScoreFullPt P S des HP.a HP.p θ| +
        |weightedScoreFullPt P S des HP.a HP.p θ - weightedScorePt P S des HP.a HP.p θ| := by
    have heq : slopeScorePt P S HP.p θ - weightedScorePt P S des HP.a HP.p θ =
        (slopeScorePt P S HP.p θ - weightedScoreFullPt P S des HP.a HP.p θ) +
          (weightedScoreFullPt P S des HP.a HP.p θ - weightedScorePt P S des HP.a HP.p θ) := by
      ring
    rw [heq]
    exact abs_add_le _ _
  have hsqrt_t : t ≤ Real.sqrt t := by
    have hsq : t ^ 2 ≤ t := by nlinarith
    calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht0).symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt hsq
  have hprod : (1 + 3 * u) * (α + 75 * u) ≤ 300 * t := by
    have ha1 : 1 + 3 * u ≤ 4 := by linarith
    have ha2 : α + 75 * u ≤ 75 * t := by linarith
    nlinarith
  have hrad : 2 * Real.sqrt ((1 + 3 * u) * (α + 75 * u)) ≤ 35 * Real.sqrt t := by
    have hle : Real.sqrt ((1 + 3 * u) * (α + 75 * u)) ≤ Real.sqrt (300 * t) :=
      Real.sqrt_le_sqrt hprod
    have h300 : 2 * Real.sqrt (300 * t) ≤ 35 * Real.sqrt t := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 300)]
      have hnum : 2 * Real.sqrt 300 ≤ 35 := by
        have : (2 * Real.sqrt 300) ^ 2 ≤ 35 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 300)]
          norm_num
        nlinarith [Real.sqrt_nonneg 300]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg t)
    linarith
  have hlin : α + 114 * u + 72 * u ≤ 186 * Real.sqrt t := by
    have : α + 114 * u + 72 * u ≤ 186 * t := by linarith
    linarith
  have hf : 0 ≤ botProb P S HP.p 0 0 0 θ := botProb_nonneg P S HP.p 0 0 0 θ
  have hcoeff :
      (2 * Real.sqrt ((1 + 3 * u) * (α + 75 * u)) + (α + 114 * u) + 72 * u) *
          botProb P S HP.p 0 0 0 θ ≤
        221 * Real.sqrt t * botProb P S HP.p 0 0 0 θ :=
    mul_le_mul_of_nonneg_right (by linarith) hf
  have hcomb : |slopeScorePt P S HP.p θ - weightedScorePt P S des HP.a HP.p θ| ≤
      (2 * Real.sqrt ((1 + 3 * u) * (α + 75 * u)) + (α + 114 * u) + 72 * u) *
          botProb P S HP.p 0 0 0 θ +
        12 * ε + 96 * HP.b * badSampleMass P S des HP.p θ good := by
    linarith
  simpa only [t, u, add_assoc] using hcomb.trans (by linarith)

/-- **Pointwise `[H17]` under explicit quantitative thresholds**: for every `θ`,
`HP.p / 2 ≤ weightedScorePt P S des HP.a HP.p θ`. -/
theorem weightedScorePt_ge_of_bounds [NeZero D] {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (des : Design (TC.Dat k)) {ε : ℝ} (hP : P.ErrLE ε)
    (hlam8 : cs.lam ≤ 1 / 8) (θ : LC.Theta2 k) (good : Set (SampleSeq P.L des)) {α : ℝ}
    (hα0 : 0 ≤ α) (ht : α + cs.δ + 1 / (4 : ℝ) ^ k ≤ 1 / (1326 : ℝ) ^ 2)
    (hα : ∀ r ∈ good, ∀ s ∈ markSlotsA P,
      (avg (markDiff des P.pattern HP.a s r * (markDiff des P.pattern HP.a s r)ᴴ)).re ≤ α)
    (hε : ε ≤ (cs.δ / 3000) / (HP.β * HP.b ^ 2))
    (hn : 1728000 / cs.δ ≤ (2 : ℝ) ^ k)
    (hbad : badSampleMass P S des HP.p θ good ≤ HP.p / (1536 * HP.b)) :
    HP.p / 2 ≤ weightedScorePt P S des HP.a HP.p θ := by
  have hb1 : 1 ≤ HP.b := HP.one_le_b
  have hb0 : 0 < HP.b := HP.b_pos
  have hβ0 : 0 < HP.β := HP.β_pos
  have hp0 : 0 < HP.p := HP.p_pos
  have hε0 : 0 ≤ ε := hP.nonneg
  have hbe : HP.b * ε ≤ HP.p / 3000 := by
    calc HP.b * ε
        ≤ HP.b * ((cs.δ / 3000) / (HP.β * HP.b ^ 2)) :=
          mul_le_mul_of_nonneg_left hε hb0.le
      _ = HP.p / 3000 := by
          rw [TC.HighParams.p]
          field_simp [hb0.ne', hβ0.ne']
  have hε_half : ε ≤ HP.p / 2 := by
    have : ε ≤ HP.b * ε := le_mul_of_one_le_left hε0 hb1
    linarith
  have hslope := LC.slope_sum_high HP hc S hP θ
  have hrep := replace_by_J P S HP hc des hP hlam8 hε_half θ good hα0
    (ht.trans (by norm_num)) hα
  have hbot : botProb P S HP.p 0 0 0 θ ≤ (3 / 2 : ℝ) * HP.p := by
    have hf := bot_mass_le P S hP (LC.highP_mem_Icc HP) (τ := 0) ⟨by norm_num, by norm_num⟩ 0 0 θ
    linarith
  have hsqrt_le : Real.sqrt (α + cs.δ + 1 / (4 : ℝ) ^ k) ≤ 1 / 1326 := by
    calc Real.sqrt (α + cs.δ + 1 / (4 : ℝ) ^ k)
        ≤ Real.sqrt (1 / (1326 : ℝ) ^ 2) := Real.sqrt_le_sqrt ht
      _ = 1 / 1326 := by norm_num
  have hterm1 : (1 / (4 : ℝ) ^ k) * HP.p ≤ HP.p / 16 := by
    have h4 : 1 / (4 : ℝ) ^ k ≤ 1 / 16 := by
      have : 1 / (4 : ℝ) ^ k ≤ α + cs.δ + 1 / (4 : ℝ) ^ k := by linarith [cs.δ_pos]
      linarith [show (1 : ℝ) / (1326 : ℝ) ^ 2 ≤ 1 / 16 by norm_num]
    nlinarith
  have hterm2 : 221 * Real.sqrt (α + cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ ≤
      HP.p / 4 := by
    have h1 : 221 * Real.sqrt (α + cs.δ + 1 / (4 : ℝ) ^ k) ≤ 1 / 6 := by linarith
    have hf0 : 0 ≤ botProb P S HP.p 0 0 0 θ := botProb_nonneg P S HP.p 0 0 0 θ
    calc 221 * Real.sqrt (α + cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ
        ≤ (1 / 6 : ℝ) * botProb P S HP.p 0 0 0 θ := mul_le_mul_of_nonneg_right h1 hf0
      _ ≤ (1 / 6 : ℝ) * ((3 / 2 : ℝ) * HP.p) := by linarith
      _ = HP.p / 4 := by ring
  have hterm3 : LC.C38 * (HP.b * ε) + 12 * ε ≤ HP.p / 16 := by
    rw [LC.C38_eq]
    have : ε ≤ HP.b * ε := le_mul_of_one_le_left hε0 hb1
    linarith
  have hterm4 : LC.C38 * (HP.b ^ 3 * Real.exp (-HP.b)) ≤ HP.p / 16 := by
    rw [LC.C38_eq]
    have hexp_ge : HP.b ^ 6 / 720 ≤ Real.exp HP.b := by
      have hs := Real.sum_le_exp_of_nonneg hb0.le 7
      have hterm : HP.b ^ 6 / (Nat.factorial 6 : ℝ) ≤
          ∑ i ∈ Finset.range 7, HP.b ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hb0.le i) (Nat.cast_nonneg _))
          (Finset.mem_range.2 (by norm_num))
      have hfac : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [hfac] at hterm
      exact hterm.trans hs
    have hinv : Real.exp (-HP.b) ≤ 720 / HP.b ^ 6 := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hb0 6), ← div_eq_inv_mul,
        div_le_iff₀ (Real.exp_pos HP.b)]
      linarith
    have hb_ge : 1728000 / cs.δ ≤ HP.b := hn.trans HP.n_le_b
    have hδ_ge : 1728000 / HP.b ≤ cs.δ := by
      rw [div_le_iff₀ hb0]
      have := (div_le_iff₀ cs.δ_pos).1 hb_ge
      linarith
    have hp_ge : cs.δ / HP.b ^ 2 ≤ HP.p := by
      rw [TC.HighParams.p]
      refine div_le_div_of_nonneg_left cs.δ_pos.le (mul_pos hβ0 hb0) ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right HP.β_le_b hb0.le
    calc 150 * (HP.b ^ 3 * Real.exp (-HP.b))
        ≤ 150 * (HP.b ^ 3 * (720 / HP.b ^ 6)) := by
          gcongr
      _ = (1728000 / HP.b) / (16 * HP.b ^ 2) := by field_simp [hb0.ne']; ring
      _ ≤ cs.δ / (16 * HP.b ^ 2) := by
          exact div_le_div_of_nonneg_right hδ_ge (by positivity)
      _ = (cs.δ / HP.b ^ 2) / 16 := by ring
      _ ≤ HP.p / 16 := by linarith
  have hterm5 : 96 * HP.b * badSampleMass P S des HP.p θ good ≤ HP.p / 16 := by
    calc 96 * HP.b * badSampleMass P S des HP.p θ good
        ≤ 96 * HP.b * (HP.p / (1536 * HP.b)) :=
          mul_le_mul_of_nonneg_left hbad (by positivity)
      _ = HP.p / 16 := by field_simp [hb0.ne']; ring
  have hdiff := (abs_sub_le_iff.1 hrep).1
  change (1 - 1 / (4 : ℝ) ^ k) * HP.p -
      LC.C38 * (HP.b * ε + HP.b ^ 3 * Real.exp (-HP.b)) ≤ slopeScorePt P S HP.p θ at hslope
  linarith

/-- **Haar-averaged `[H17]` under explicit quantitative thresholds**:
`HP.p / 2 ≤ aStarMark P S des HP.a HP.p`.  Accepts any good-sample diagonal-Gram bound `α` (from
either `avg_markDiff_sq_le_of_bounds` or `avg_markDiff_sq_le_of_lower`). -/
theorem weighted_score_ge_of_bounds [NeZero D] {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (des : Design (TC.Dat k)) {ε : ℝ} (hP : P.ErrLE ε)
    (hlam8 : cs.lam ≤ 1 / 8) (good : Set (SampleSeq P.L des)) {α : ℝ}
    (hα0 : 0 ≤ α) (ht : α + cs.δ + 1 / (4 : ℝ) ^ k ≤ 1 / (1326 : ℝ) ^ 2)
    (hα : ∀ r ∈ good, ∀ s ∈ markSlotsA P,
      (avg (markDiff des P.pattern HP.a s r * (markDiff des P.pattern HP.a s r)ᴴ)).re ≤ α)
    (hε : ε ≤ (cs.δ / 3000) / (HP.β * HP.b ^ 2))
    (hn : 1728000 / cs.δ ≤ (2 : ℝ) ^ k)
    (hbad : ∀ θ : LC.Theta2 k, badSampleMass P S des HP.p θ good ≤ HP.p / (1536 * HP.b)) :
    HP.p / 2 ≤ aStarMark P S des HP.a HP.p := by
  have hint := LC.integrable_compact_of_continuous (LC.haar2 k)
    (continuous_weightedScorePt P S des HP.a HP.p)
  have h := MeasureTheory.integral_mono (integrable_const _) hint fun θ =>
    weightedScorePt_ge_of_bounds P S HP hc des hP hlam8 θ good hα0 ht hα hε hn (hbad θ)
  simpa [aStarMark, MeasureTheory.integral_const] using h

/-- **`weighted_score_ge`** (plan `[H17]`): for sufficiently small `λ, δ, c₀` (relative to the
good-sample level `K_g`) and sufficiently large `n = 2^k` (relative to `δ` and the exponential
bad-sample tail `(C_bad, c_bad)`), every protocol with `CountLE HP.m HP.ℓ` and error
`ε ≤ c₀ / (β b²)` has weighted mark score `a_* ≥ p / 2`. -/
theorem weighted_score_ge {cs : TC.HighConsts} {K_g C_bad c_bad c₀ : ℝ}
    (hKg0 : 0 ≤ K_g) (hCbad : 0 ≤ C_bad) (hcbad : 0 < c_bad)
    (hlam : 108 * cs.lam * (1 + K_g) ≤ 1 / (3 * (1326 : ℝ) ^ 2))
    (hδ : cs.δ ≤ 1 / (3 * (1326 : ℝ) ^ 2))
    (hc0 : c₀ ≤ cs.δ / 3000) :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (HP : TC.HighParams cs k)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (_ : P.CountLE HP.m HP.ℓ)
      (S : TC.Sectors k D) (des : Design (TC.Dat k)) {ε : ℝ} (_ : P.ErrLE ε)
      (_ : ε ≤ c₀ / (HP.β * HP.b ^ 2)) (good : Set (SampleSeq P.L des))
      (_ : ∀ r ∈ good, ∀ s ∈ markSlotsA P,
        -((K_g * HP.T₀ : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ Si des P.pattern .uA s r)
      (_ : ∀ θ : LC.Theta2 k,
        badSampleMass P S des HP.p θ good ≤ C_bad * HP.b ^ 3 * Real.exp (-c_bad * HP.b)),
      (n₀ : ℝ) ≤ (2 : ℝ) ^ k →
      HP.p / 2 ≤ aStarMark P S des HP.a HP.p := by
  refine ⟨max 16080 (max ⌈1728000 / cs.δ⌉₊ ⌈1536 * 5040 * C_bad / (cs.δ * c_bad ^ 7)⌉₊), ?_⟩
  intro k D _ HP P hc S des ε hP hε good hS hbad hn₀
  have hL : P.L ≤ 2 * HP.m := by
    have := hc.countA_le; have := hc.countB_le; have := HP.ℓ_le_m; have := P.countA_add_countB; omega
  have hlam8 : cs.lam ≤ 1 / 8 := by nlinarith [cs.lam_pos]
  have hlamKg : cs.lam * K_g ≤ 1 / 4 := by nlinarith [cs.lam_pos]
  set α : ℝ := 108 * cs.lam * (1 + K_g) + 48 / (4 : ℝ) ^ k
  have hα0 : 0 ≤ α := by positivity [cs.lam_pos]
  have h16080 : (16080 : ℝ) ≤ (2 : ℝ) ^ k :=
    (by exact_mod_cast le_max_left 16080 _ : (16080 : ℝ) ≤ _).trans hn₀
  have h4k_ge : (16080 : ℝ) ^ 2 ≤ (4 : ℝ) ^ k := by
    have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    exact pow_le_pow_left₀ (by norm_num) h16080 2
  have ht : α + cs.δ + 1 / (4 : ℝ) ^ k ≤ 1 / (1326 : ℝ) ^ 2 := by
    have h49 : 49 / (4 : ℝ) ^ k ≤ 1 / (3 * (1326 : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hsum : α + cs.δ + 1 / (4 : ℝ) ^ k =
        108 * cs.lam * (1 + K_g) + cs.δ + 49 / (4 : ℝ) ^ k := by simp only [α]; ring
    linarith
  have hα : ∀ r ∈ good, ∀ s ∈ markSlotsA P,
      (avg (markDiff des P.pattern HP.a s r * (markDiff des P.pattern HP.a s r)ᴴ)).re ≤ α := by
    intro r hr s hs
    have hsA : P.pattern s = false := (Finset.mem_filter.1 hs).2
    exact avg_markDiff_sq_le_of_lower HP des P.pattern hL hlam8 hKg0 hlamKg hsA r (hS r hr s hs)
  have hε' : ε ≤ (cs.δ / 3000) / (HP.β * HP.b ^ 2) :=
    hε.trans (div_le_div_of_nonneg_right hc0 (by positivity [HP.β_pos, HP.b_pos]))
  have hn : 1728000 / cs.δ ≤ (2 : ℝ) ^ k :=
    (Nat.le_ceil _).trans
      ((by exact_mod_cast (le_max_left _ _).trans (le_max_right 16080 _) : _ ≤ _).trans hn₀)
  have hb_bad : 1536 * 5040 * C_bad / (cs.δ * c_bad ^ 7) ≤ HP.b :=
    (Nat.le_ceil _).trans
      ((by exact_mod_cast (le_max_right _ _).trans (le_max_right 16080 _) : _ ≤ _).trans
        (hn₀.trans HP.n_le_b))
  have hbad' : ∀ θ : LC.Theta2 k, badSampleMass P S des HP.p θ good ≤ HP.p / (1536 * HP.b) := by
    intro θ
    have hb0 : 0 < HP.b := HP.b_pos
    have hβ0 : 0 < HP.β := HP.β_pos
    have hcb : 0 ≤ c_bad * HP.b := by positivity
    have hexp_ge : (c_bad * HP.b) ^ 7 / 5040 ≤ Real.exp (c_bad * HP.b) := by
      have hs := Real.sum_le_exp_of_nonneg hcb 8
      have hterm : (c_bad * HP.b) ^ 7 / (Nat.factorial 7 : ℝ) ≤
          ∑ i ∈ Finset.range 8, (c_bad * HP.b) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hcb i) (Nat.cast_nonneg _))
          (Finset.mem_range.2 (by norm_num))
      have hfac : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
      rw [hfac] at hterm
      exact hterm.trans hs
    have hinv : Real.exp (-c_bad * HP.b) ≤ 5040 / (c_bad * HP.b) ^ 7 := by
      rw [show -c_bad * HP.b = -(c_bad * HP.b) by ring, Real.exp_neg,
        le_div_iff₀ (pow_pos (mul_pos hcbad hb0) 7), ← div_eq_inv_mul,
        div_le_iff₀ (Real.exp_pos (c_bad * HP.b))]
      linarith
    have hp_ge : cs.δ / HP.b ^ 2 ≤ HP.p := by
      rw [TC.HighParams.p]
      refine div_le_div_of_nonneg_left cs.δ_pos.le (mul_pos hβ0 hb0) ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right HP.β_le_b hb0.le
    have hcoef : C_bad * 5040 / (c_bad ^ 7 * HP.b) ≤ cs.δ / 1536 := by
      have h1 := (div_le_iff₀ (by positivity [cs.δ_pos] : 0 < cs.δ * c_bad ^ 7)).1 hb_bad
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc badSampleMass P S des HP.p θ good
        ≤ C_bad * HP.b ^ 3 * Real.exp (-c_bad * HP.b) := hbad θ
      _ ≤ C_bad * HP.b ^ 3 * (5040 / (c_bad * HP.b) ^ 7) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (C_bad * 5040 / (c_bad ^ 7 * HP.b)) / HP.b ^ 3 := by
          rw [mul_pow]; field_simp [hb0.ne', hcbad.ne']
      _ ≤ (cs.δ / 1536) / HP.b ^ 3 := div_le_div_of_nonneg_right hcoef (by positivity)
      _ = (cs.δ / HP.b ^ 2) / (1536 * HP.b) := by ring
      _ ≤ HP.p / (1536 * HP.b) := div_le_div_of_nonneg_right hp_ge (by positivity)
  exact weighted_score_ge_of_bounds P S HP hc des hP hlam8 good hα0 ht hα hε' hn hbad'

set_option maxHeartbeats 1200000 in
/-- Pointwise version of `replace_by_J_pt_of_alpha` from the error bounds on
`(boxA2 S HP.p 0 0 0 θ, boxB2 S θ)` and `(mixA2 S HP.p 0 0 0 θ, boxB2 S θ)`. -/
theorem replace_by_J_pt_of_alpha_of_error [NeZero D] {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (des : Design (TC.Dat k)) {ε : ℝ}
    (hlam8 : cs.lam ≤ 1 / 8) (hε : ε ≤ HP.p / 2) (θ : LC.Theta2 k)
    (hP_box : P.error (TC.krausOf (LC.boxA2 S HP.p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.boxA2_iso S (LC.highP_mem_Icc HP) ⟨by norm_num, by norm_num⟩ 0 0 θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    (hP_mix : P.error (TC.krausOf (LC.mixA2 S HP.p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.mixA2_iso S (LC.highP_mem_Icc HP) ⟨by norm_num, by norm_num⟩ 0 0 θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    (good : Set (SampleSeq P.L des)) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ r ∈ good, ∀ s ∈ markSlotsA P,
      (avg (markDiff des P.pattern HP.a s r * (markDiff des P.pattern HP.a s r)ᴴ)).re ≤ α) :
    |slopeScorePt P S HP.p θ - weightedScoreFullPt P S des HP.a HP.p θ| ≤
      (2 * Real.sqrt ((1 + 3 * (cs.δ + 1 / (4 : ℝ) ^ k)) *
            (α + 75 * (cs.δ + 1 / (4 : ℝ) ^ k))) +
          (α + 114 * (cs.δ + 1 / (4 : ℝ) ^ k))) * botProb P S HP.p 0 0 0 θ +
        96 * HP.b * badSampleMass P S des HP.p θ good := by
  classical
  have hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
    have hL : P.L ≤ 2 * HP.m := by
      have := hc.countA_le; have := hc.countB_le; have := HP.ℓ_le_m; have := P.countA_add_countB; omega
    have hL' : (P.L : ℝ) ≤ 2 * (HP.b * 4 ^ k) := by
      calc (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
        _ = 2 * (HP.b * 4 ^ k) := by rw [HP.hm]
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    refine (mul_le_mul_of_nonneg_left hL' HP.a_pos.le).trans_eq ?_
    rw [TC.HighParams.a, TC.HighParams.T₀, h4]
    field_simp [HP.b_pos.ne', h2.ne']
  set w := LC.markW P S HP.p 0 0 0 θ
  set wBot := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ w
  set Zp := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S)
  let z : SampleSeq P.L des → Finset (Fin P.L) → _ := fun r M =>
    markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)
  let z' : SampleSeq P.L des → Finset (Fin P.L) → _ := fun r M => Zp *ᵥ z r M
  have hz_supp : ∀ r M ω, markSet ω.2.2 ≠ M → z r M ω = 0 := fun r M ω hω => by
    dsimp only [z]; rw [markSetProj, Matrix.mulVec_diagonal, if_neg hω, zero_mul]
  have hz'_supp : ∀ r M ω, markSet ω.2.2 ≠ M → z' r M ω = 0 := fun r M ω hω => by
    have hc := (LAppMarkScoreAux.commute_markSetProj_outRefOp P M (LC.parityZ S)).symm.eq
    have heq : z' r M = markSetProj (k := k) P M *ᵥ
        (Zp *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) := by
      calc z' r M
          = Zp *ᵥ (markSetProj (k := k) P M *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) := rfl
        _ = (Zp * markSetProj (k := k) P M) *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot) :=
              Matrix.mulVec_mulVec ..
        _ = (markSetProj (k := k) P M * Zp) *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot) := by rw [hc]
        _ = markSetProj (k := k) P M *ᵥ
              (Zp *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) :=
              (Matrix.mulVec_mulVec ..).symm
    rw [heq, markSetProj, Matrix.mulVec_diagonal, if_neg hω, zero_mul]
  have hz'_norm : ∀ r M, ∑ ω, ‖z' r M ω‖ ^ 2 ≤ ∑ ω, ‖z r M ω‖ ^ 2 := fun r M =>
    (LAppMarkScoreAux.normSq_outRefOp_unitary P (LAppMarkScoreAux.parityZ_unitary S) (z r M)).le
  have hdiff : slopeScorePt P S HP.p θ - weightedScoreFullPt P S des HP.a HP.p θ =
      ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
        (star (z' r M) ⬝ᵥ
          ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ z r M)).re := by
    have hslope_eq : LC.slopeOp P S *ᵥ w =
        LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markBotSigma S) *ᵥ (markUnweightedSum P S *ᵥ w) := by
      rw [LC.slopeOp, markUnweightedSum, ← Matrix.mulVec_mulVec]
      congr 1
      rw [Matrix.sum_mulVec, Matrix.sum_mulVec]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
      have hs_true : P.pattern s = true := by
        simp only [markSlotsA, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false] at hs
        exact hs
      have h0 : LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *ᵥ w = 0 := by
        have hM : ∑ M : Finset (Fin P.L), markSetProj (k := k) P M *ᵥ w = w := by
          rw [← Matrix.sum_mulVec, sum_markSetProj, Matrix.one_mulVec]
        rw [← hM, Matrix.mulVec_sum]
        refine Finset.sum_eq_zero fun M _ => ?_
        by_cases hsub : M ⊆ markSlotsA P
        · have hnot : s ∉ M := fun hsm => hs (hsub hsm)
          funext ω
          rw [LAppMarkScoreAux.markSignAt_eq_diagonal, Matrix.mulVec_diagonal,
            markSetProj, Matrix.mulVec_diagonal, Pi.zero_apply]
          by_cases hωM : markSet ω.2.2 = M
          · have hnm : isMarkRegA (ω.2.2 s) = false := by
              have : s ∉ markSet ω.2.2 := by rwa [hωM]
              simpa [markSet] using this
            cases hc : ω.2.2 s with
            | none => simp
            | some x => cases x with
              | inl l => cases l <;> simp [hc, isMarkRegA, LC.Lab2.isMark] at hnm ⊢
              | inr _ => simp
          · simp [hωM]
        · have hc : Commute (markSetProj (k := k) P M)
              (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ := by
            rw [LC.outRefOp_conjTranspose]
            exact LAppMarkScoreAux.commute_markSetProj_outRefOp P M _
          have hw0 : markSetProj (k := k) P M *ᵥ w = 0 := by
            rw [show w = _ *ᵥ _ from rfl, Matrix.mulVec_mulVec, hc.eq, ← Matrix.mulVec_mulVec,
              LAppMarkScoreAux.markSetProj_mul_eq_of_subset_zero P _ _ _ hsub, Matrix.mulVec_zero]
          rw [hw0, Matrix.mulVec_zero]
      have hcomm : Commute (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s))
          (((LC.outRegs P S).bellAt .ref (.slotIn s) - (4 ^ k : ℂ)⁻¹ • 1) *
            (LC.outRegs P S).bellAt .out (.slotOut s)) :=
        ((LAppMarkScoreAux.markSignAt_commute_bell_pair P S s).1.sub_right
          (Commute.smul_right (Commute.one_right _) (4 ^ k : ℂ)⁻¹)).mul_right
          (LAppMarkScoreAux.markSignAt_commute_bell_pair P S s).2
      rw [Matrix.mul_assoc, hcomm.eq, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    rw [slopeScorePt, weightedScoreFullPt, ← Complex.sub_re, ← dotProduct_sub, ← Matrix.sub_mulVec]
    have hrew : (LC.slopeOp P S - weightedMarkOpFull P S des HP.a) *ᵥ w =
        ∑ r : SampleSeq P.L des,
          (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ
            (Zp *ᵥ ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot))) := by
      have hsum_unw : LC.slopeOp P S *ᵥ w =
          ∑ r : SampleSeq P.L des,
            (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ
              (Zp *ᵥ (markUnweightedSum P S *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot))) := by
        have hcomp := devOut_complete P (LC.Ref k) (sampleDevice P.L des)
        have h1 : LC.slopeOp P S *ᵥ w = (Zp * markUnweightedSum P S) *ᵥ wBot := by
          rw [hslope_eq, ← LAppMarkScoreAux.parityZ_mul_botOut, ← LC.outRefOp_mul,
            ← Matrix.mulVec_mulVec]
          calc Zp *ᵥ (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ (markUnweightedSum P S *ᵥ w))
              = Zp *ᵥ (markUnweightedSum P S *ᵥ wBot) := by
                  congr 1
                  rw [Matrix.mulVec_mulVec,
                    (LAppMarkScoreAux.commute_botOut_markUnweightedSum P S).eq,
                    ← Matrix.mulVec_mulVec]
            _ = (Zp * markUnweightedSum P S) *ᵥ wBot := by rw [Matrix.mulVec_mulVec]
        rw [h1]
        conv_lhs => rw [← Matrix.one_mul (Zp * markUnweightedSum P S), ← hcomp, Finset.sum_mul,
          Matrix.sum_mulVec]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hcd1 : Commute (devOut P (LC.Ref k) (sampleDevice P.L des) r) Zp :=
          (LAppMarkScoreAux.commute_outRefOp_devOut P des (LC.parityZ S) r).symm
        have hcd2 : Commute (devOut P (LC.Ref k) (sampleDevice P.L des) r) (markUnweightedSum P S) :=
          LAppMarkScoreAux.commute_devOut_markUnweightedSum P S des r
        rw [Matrix.mul_assoc, (hcd1.mul_right hcd2).eq]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hsum_w : weightedMarkOpFull P S des HP.a *ᵥ w =
          ∑ r : SampleSeq P.L des,
            (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ
              (Zp *ᵥ (weightedMarkSum P S des HP.a r *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot))) := by
        rw [weightedMarkOpFull, ← LAppMarkScoreAux.parityZ_mul_botOut, ← LC.outRefOp_mul,
          Matrix.mul_assoc, Finset.mul_sum, Finset.mul_sum, Matrix.sum_mulVec]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h1 : Commute (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S))
            (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ := by
          have h := congrArg Matrix.conjTranspose
            (LAppMarkScoreAux.commute_outRefOp_devOut P des (botOut S) r).eq
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, LC.outRefOp_conjTranspose,
            (botOut_isHermitian S).eq] at h
          exact h.symm
        have h2 : Commute Zp (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ := by
          have h := congrArg Matrix.conjTranspose
            (LAppMarkScoreAux.commute_outRefOp_devOut P des (LC.parityZ S) r).eq
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, LC.outRefOp_conjTranspose,
            (LC.parityZ_isHermitian S).eq] at h
          exact h.symm
        have h3 := LAppMarkScoreAux.commute_botOut_weightedMarkSum P S des HP.a r
        have h4 := LAppMarkScoreAux.commute_outRefOp_devOut P des (botOut S) r
        simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, wBot]
        rw [show Zp * LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *
              (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
              weightedMarkSum P S des HP.a r *
              devOut P (LC.Ref k) (sampleDevice P.L des) r =
            (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ * Zp *
              weightedMarkSum P S des HP.a r *
              devOut P (LC.Ref k) (sampleDevice P.L des) r *
              LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) by
          calc Zp * LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *
                (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
                weightedMarkSum P S des HP.a r *
                devOut P (LC.Ref k) (sampleDevice P.L des) r
              = Zp * (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
                  (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *
                    weightedMarkSum P S des HP.a r) *
                  devOut P (LC.Ref k) (sampleDevice P.L des) r := by
                  rw [Matrix.mul_assoc Zp, h1.eq, ← Matrix.mul_assoc Zp]
                  simp only [Matrix.mul_assoc]
            _ = (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ * Zp *
                  weightedMarkSum P S des HP.a r *
                  (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *
                    devOut P (LC.Ref k) (sampleDevice P.L des) r) := by
                  rw [h2.eq, h3.eq]; simp only [Matrix.mul_assoc]
            _ = (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ * Zp *
                  weightedMarkSum P S des HP.a r *
                  devOut P (LC.Ref k) (sampleDevice P.L des) r *
                  LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) := by
                  rw [h4.eq]; simp only [Matrix.mul_assoc]]
      rw [Matrix.sub_mulVec, hsum_unw, hsum_w, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub]
    rw [hrew, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hZp_h : Zpᴴ = Zp := by rw [LC.outRefOp_conjTranspose, (LC.parityZ_isHermitian S).eq]
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
      Matrix.dotProduct_mulVec,
      show star (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w) ᵥ* Zp =
          star (Zp *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) by
        symm; rw [Matrix.star_mulVec, hZp_h]]
    have hbot_ket : star (Zp *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) ⬝ᵥ
          ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ
            (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) =
        star (Zp *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) ⬝ᵥ
          ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ
            (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) := by
      set B := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S)
      set D_r := devOut P (LC.Ref k) (sampleDevice P.L des) r
      set T := markUnweightedSum P S - weightedMarkSum P S des HP.a r
      have hB_sq : B * B = B := by rw [LC.outRefOp_mul, botOut_mul_self]
      have hB_h : Bᴴ = B := by rw [LC.outRefOp_conjTranspose, (botOut_isHermitian S).eq]
      have hB_T : Commute B T := (LAppMarkScoreAux.commute_botOut_markUnweightedSum P S).sub_right
        (LAppMarkScoreAux.commute_botOut_weightedMarkSum P S des HP.a r)
      have hB_Zp : Commute B Zp := by
        rw [Commute, SemiconjBy, LC.outRefOp_mul, LC.outRefOp_mul,
          (LAppMarkScoreAux.commute_botOut_parityZ S).eq]
      have hB_D : Commute B D_r := LAppMarkScoreAux.commute_outRefOp_devOut P des (botOut S) r
      have hTw : T *ᵥ (D_r *ᵥ wBot) = B *ᵥ (T *ᵥ (D_r *ᵥ wBot)) := by
        calc T *ᵥ (D_r *ᵥ (B *ᵥ w))
            = T *ᵥ (B *ᵥ (D_r *ᵥ (B *ᵥ w))) := by
                congr 1
                calc D_r *ᵥ (B *ᵥ w)
                    = D_r *ᵥ ((B * B) *ᵥ w) := by rw [hB_sq]
                  _ = D_r *ᵥ (B *ᵥ (B *ᵥ w)) := by rw [← Matrix.mulVec_mulVec]
                  _ = B *ᵥ (D_r *ᵥ (B *ᵥ w)) := by
                      rw [Matrix.mulVec_mulVec, hB_D.symm.eq, ← Matrix.mulVec_mulVec]
          _ = B *ᵥ (T *ᵥ (D_r *ᵥ wBot)) := by
                rw [Matrix.mulVec_mulVec, hB_T.symm.eq, ← Matrix.mulVec_mulVec]
      calc star (Zp *ᵥ (D_r *ᵥ w)) ⬝ᵥ (T *ᵥ (D_r *ᵥ wBot))
          = star (Zp *ᵥ (D_r *ᵥ w)) ⬝ᵥ (B *ᵥ (T *ᵥ (D_r *ᵥ wBot))) := by rw [← hTw]
        _ = star (B *ᵥ (Zp *ᵥ (D_r *ᵥ w))) ⬝ᵥ (T *ᵥ (D_r *ᵥ wBot)) := by
              rw [Matrix.dotProduct_mulVec, show star (Zp *ᵥ (D_r *ᵥ w)) ᵥ* B =
                star (B *ᵥ (Zp *ᵥ (D_r *ᵥ w))) by symm; rw [Matrix.star_mulVec, hB_h]]
        _ = star (Zp *ᵥ (D_r *ᵥ wBot)) ⬝ᵥ (T *ᵥ (D_r *ᵥ wBot)) := by
              congr 2
              calc B *ᵥ (Zp *ᵥ (D_r *ᵥ w))
                  = Zp *ᵥ (B *ᵥ (D_r *ᵥ w)) := by
                      rw [Matrix.mulVec_mulVec, hB_Zp.eq, ← Matrix.mulVec_mulVec]
                _ = Zp *ᵥ (D_r *ᵥ wBot) := by
                      congr 1; rw [Matrix.mulVec_mulVec, hB_D.eq, ← Matrix.mulVec_mulVec]
    have heq_all : star (Zp *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) ⬝ᵥ
          ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ
            (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) =
        ∑ M : Finset (Fin P.L),
          star (z' r M) ⬝ᵥ ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ z r M) :=
      LAppMarkScoreAux.sector_sum_inner_eq P S
        (markUnweightedSum P S - weightedMarkSum P S des HP.a r)
        (fun M => (LAppMarkScoreAux.commute_markSetProj_markUnweightedSum P S M).sub_right
          (LAppMarkScoreAux.commute_markSetProj_weightedMarkSum P S M des HP.a r))
        (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)
    rw [hbot_ket, heq_all, Complex.re_sum]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun M _ hM => ?_
    have hsub : ¬ M ⊆ markSlotsA P := fun h => hM (Finset.mem_powerset.2 h)
    have h0 : z r M = 0 := by
      simp only [z, wBot, w]
      have hc1 := LAppMarkScoreAux.commute_markSetProj_devOut P des M r
      have hc2 := LAppMarkScoreAux.commute_markSetProj_outRefOp P M (botOut S)
      have hc3 : Commute (markSetProj (k := k) P M)
          (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ := by
        rw [LC.outRefOp_conjTranspose]
        exact LAppMarkScoreAux.commute_markSetProj_outRefOp P M _
      calc markSetProj (k := k) P M *ᵥ
            (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
              (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
                ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ *ᵥ
                  LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false))))
          = devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
              (markSetProj (k := k) P M *ᵥ
                (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
                  ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ *ᵥ
                    LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false)))) := by
              rw [Matrix.mulVec_mulVec, hc1.eq, ← Matrix.mulVec_mulVec]
        _ = devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
              (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
                (markSetProj (k := k) P M *ᵥ
                  ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ *ᵥ
                    LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false)))) := by
              congr 1; rw [Matrix.mulVec_mulVec, hc2.eq, ← Matrix.mulVec_mulVec]
        _ = devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
              (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
                ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ *ᵥ
                  (markSetProj (k := k) P M *ᵥ
                    LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false)))) := by
              congr 2; rw [Matrix.mulVec_mulVec, hc3.eq, ← Matrix.mulVec_mulVec]
        _ = 0 := by
              rw [LAppMarkScoreAux.markSetProj_mul_eq_of_subset_zero P _ _ _ hsub,
                Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
    simp [h0, z']
  rw [hdiff]
  set u := cs.δ + 1 / (4 : ℝ) ^ k
  set f := botProb P S HP.p 0 0 0 θ
  have hf0 : 0 ≤ f := botProb_nonneg P S HP.p 0 0 0 θ
  have hu0 : 0 ≤ u := by positivity [cs.δ_pos]
  let goodFin : Finset (SampleSeq P.L des) := Finset.univ.filter fun r => r ∈ good
  let badFin : Finset (SampleSeq P.L des) := Finset.univ.filter fun r => r ∉ good
  have hsplit_sum : ∀ g : SampleSeq P.L des → ℝ,
      ∑ r : SampleSeq P.L des, g r = ∑ r ∈ goodFin, g r + ∑ r ∈ badFin, g r := fun g => by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by by_cases hr : r ∈ good <;> simp [hr]
  have htri : |∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
        (star (z' r M) ⬝ᵥ
          ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ z r M)).re| ≤
      ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
        ‖star (z' r M) ⬝ᵥ
          ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ z r M)‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun M _ =>
        Complex.abs_re_le_norm _))
  rw [hsplit_sum] at htri
  have hgood_le : ∑ r ∈ goodFin, ∑ M ∈ (markSlotsA P).powerset,
        ‖star (z' r M) ⬝ᵥ
          ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ z r M)‖ ≤
      (2 * Real.sqrt ((1 + 3 * u) * (α + 75 * u)) + (α + 114 * u)) * f := by
    let idx := goodFin ×ˢ (markSlotsA P).powerset
    let t : SampleSeq P.L des × Finset (Fin P.L) → ℝ := fun p => ∑ ω, ‖z p.1 p.2 ω‖ ^ 2
    have ht0 : ∀ p, 0 ≤ t p := fun p => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum_t : ∑ p ∈ idx, t p ≤ f := by
      rw [Finset.sum_product]
      calc ∑ r ∈ goodFin, ∑ M ∈ (markSlotsA P).powerset, t (r, M)
          ≤ ∑ r : SampleSeq P.L des, ∑ M : Finset (Fin P.L), t (r, M) :=
            (Finset.sum_le_sum fun r _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) fun _ _ _ => ht0 _).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => ht0 _)
        _ = ∑ ω, ‖wBot ω‖ ^ 2 := by
            simp_rw [t, z, LAppMarkScoreAux.sum_markSetProj_normSq P]
            exact LAppMarkScoreAux.sum_devOut_normSq P des wBot
        _ = f := by
            have := sum_mul_botPart_of_unitary P S (LC.markCorr_mem_unitaryGroup S θ)
              (LAppMarkScoreAux.commute_markCorr_botOut S θ) HP.p 0 0 0 θ (fun _ => 1)
            simpa [wBot, w, f, botProb, LC.markW] using this
    have hsum_mt : ∑ p ∈ idx, ((p.2.card : ℝ) / (4 : ℝ) ^ k) * t p ≤ 3 * u * f := by
      rw [Finset.sum_product]
      calc ∑ r ∈ goodFin, ∑ M ∈ (markSlotsA P).powerset, ((M.card : ℝ) / (4 : ℝ) ^ k) * t (r, M)
          ≤ ∑ r : SampleSeq P.L des, ∑ M : Finset (Fin P.L),
              ((M.card : ℝ) / (4 : ℝ) ^ k) * t (r, M) :=
            (Finset.sum_le_sum fun r _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) fun _ _ _ => mul_nonneg (by positivity) (ht0 _)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (ht0 _))
        _ ≤ 3 * u * f := LAppMarkScoreAux.bot_weight_sum_high_of_error P S HP hc des hε θ hP_box hP_mix
    have hterm : ∑ r ∈ goodFin, ∑ M ∈ (markSlotsA P).powerset,
          ‖star (z' r M) ⬝ᵥ
            ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ z r M)‖ ≤
        ∑ p ∈ idx, (2 * Real.sqrt ((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) *
              (α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k)) +
            (α + 38 * (p.2.card : ℝ) / (4 : ℝ) ^ k)) * t p := by
      rw [Finset.sum_product]
      refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun M hM => ?_
      have hr' : r ∈ good := (Finset.mem_filter.1 hr).2
      have hM' : M ⊆ markSlotsA P := Finset.mem_powerset.1 hM
      exact mark_diff_on_sector_le P S des HP.a_pos.le cs.lam_pos.le hlam8 hbd hα0 r M hM'
        (fun s hs => hα r hr' s (hM' hs)) (z r M) (z' r M) (hz_supp r M) (hz'_supp r M)
        (hz'_norm r M)
    have hcs_term : ∑ p ∈ idx, Real.sqrt ((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) *
          (α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k)) * t p ≤
        Real.sqrt ((1 + 3 * u) * (α + 75 * u)) * f := by
      let a_p := fun p : SampleSeq P.L des × Finset (Fin P.L) =>
        Real.sqrt ((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p)
      let b_p := fun p : SampleSeq P.L des × Finset (Fin P.L) =>
        Real.sqrt ((α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p)
      have heq_p : ∀ p ∈ idx, Real.sqrt ((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) *
            (α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k)) * t p = a_p p * b_p p := fun p _ => by
        dsimp only [a_p, b_p]
        calc Real.sqrt ((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) *
                (α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k)) * t p
            = Real.sqrt (((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) *
                (α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k)) * (t p) ^ 2) := by
              symm; rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (ht0 p)]
          _ = Real.sqrt (((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p) *
                ((α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p)) := by congr 1; ring
          _ = Real.sqrt ((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p) *
                Real.sqrt ((α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p) :=
              Real.sqrt_mul (mul_nonneg (by positivity) (ht0 p)) _
      calc ∑ p ∈ idx, Real.sqrt ((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) *
              (α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k)) * t p
          = ∑ p ∈ idx, a_p p * b_p p := Finset.sum_congr rfl heq_p
        _ ≤ Real.sqrt (∑ p ∈ idx, (a_p p) ^ 2) * Real.sqrt (∑ p ∈ idx, (b_p p) ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt idx a_p b_p
        _ = Real.sqrt (∑ p ∈ idx, (1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p) *
            Real.sqrt (∑ p ∈ idx, (α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p) := by
            congr 1
            · congr 1; exact Finset.sum_congr rfl fun p _ => Real.sq_sqrt (mul_nonneg (by positivity) (ht0 p))
            · congr 1; exact Finset.sum_congr rfl fun p _ => Real.sq_sqrt (mul_nonneg (by positivity) (ht0 p))
        _ ≤ Real.sqrt ((1 + 3 * u) * f) * Real.sqrt ((α + 75 * u) * f) := by
            refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            · simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
              linarith
            · have h_rew : ∑ p ∈ idx, (α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p =
                  α * ∑ p ∈ idx, t p + 25 * ∑ p ∈ idx, ((p.2.card : ℝ) / (4 : ℝ) ^ k) * t p := by
                simp_rw [add_mul, mul_div_assoc, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
              rw [h_rew]
              have h1 : α * ∑ p ∈ idx, t p ≤ α * f := mul_le_mul_of_nonneg_left hsum_t hα0
              linarith
        _ = Real.sqrt ((1 + 3 * u) * (α + 75 * u)) * f := by
            rw [← Real.sqrt_mul (mul_nonneg (by linarith) hf0),
              show (1 + 3 * u) * f * ((α + 75 * u) * f) =
                ((1 + 3 * u) * (α + 75 * u)) * f ^ 2 by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_sq hf0]
    have hlin_term : ∑ p ∈ idx, (α + 38 * (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p ≤
        (α + 114 * u) * f := by
      have h_rew : ∑ p ∈ idx, (α + 38 * (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p =
          α * ∑ p ∈ idx, t p + 38 * ∑ p ∈ idx, ((p.2.card : ℝ) / (4 : ℝ) ^ k) * t p := by
        simp_rw [add_mul, mul_div_assoc, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h_rew]
      have h1 : α * ∑ p ∈ idx, t p ≤ α * f := mul_le_mul_of_nonneg_left hsum_t hα0
      linarith
    calc _ ≤ ∑ p ∈ idx, (2 * Real.sqrt ((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) *
              (α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k)) +
            (α + 38 * (p.2.card : ℝ) / (4 : ℝ) ^ k)) * t p := hterm
      _ = 2 * ∑ p ∈ idx, Real.sqrt ((1 + (p.2.card : ℝ) / (4 : ℝ) ^ k) *
              (α + 25 * (p.2.card : ℝ) / (4 : ℝ) ^ k)) * t p +
          ∑ p ∈ idx, (α + 38 * (p.2.card : ℝ) / (4 : ℝ) ^ k) * t p := by
          simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * (Real.sqrt ((1 + 3 * u) * (α + 75 * u)) * f) + (α + 114 * u) * f := by linarith
      _ = (2 * Real.sqrt ((1 + 3 * u) * (α + 75 * u)) + (α + 114 * u)) * f := by ring
  have hbad_le : ∑ r ∈ badFin, ∑ M ∈ (markSlotsA P).powerset,
        ‖star (z' r M) ⬝ᵥ
          ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ z r M)‖ ≤
      96 * HP.b * badSampleMass P S des HP.p θ good := by
    have hcoeff_M : ∀ M ∈ (markSlotsA P).powerset,
        2 * Real.sqrt ((1 + (M.card : ℝ) / (4 : ℝ) ^ k) *
            (25 + 25 * (M.card : ℝ) / (4 : ℝ) ^ k)) +
          (25 + 38 * (M.card : ℝ) / (4 : ℝ) ^ k) ≤ 96 * HP.b := by
      intro M hM
      have hcard_le : (M.card : ℝ) ≤ (HP.m : ℝ) := by
        exact_mod_cast ((Finset.card_le_card (Finset.mem_powerset.1 hM)).trans
          (by rw [card_markSlotsA]; exact hc.countA_le))
      have hMN : (M.card : ℝ) / (4 : ℝ) ^ k ≤ HP.b := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ k), ← HP.hm]
        exact hcard_le
      have hsqrt_eq : Real.sqrt ((1 + (M.card : ℝ) / (4 : ℝ) ^ k) *
            (25 + 25 * (M.card : ℝ) / (4 : ℝ) ^ k)) =
          5 * (1 + (M.card : ℝ) / (4 : ℝ) ^ k) := by
        rw [show (1 + (M.card : ℝ) / (4 : ℝ) ^ k) * (25 + 25 * (M.card : ℝ) / (4 : ℝ) ^ k) =
            (5 * (1 + (M.card : ℝ) / (4 : ℝ) ^ k)) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      rw [hsqrt_eq]
      have hb1 : (1 : ℝ) ≤ HP.b := HP.one_le_b
      have h38 : 38 * (M.card : ℝ) / (4 : ℝ) ^ k = 38 * ((M.card : ℝ) / (4 : ℝ) ^ k) :=
        mul_div_assoc _ _ _
      linarith [hb1, hMN, h38]
    have hmass_r : ∀ r : SampleSeq P.L des,
        ∑ M ∈ (markSlotsA P).powerset, ∑ ω, ‖z r M ω‖ ^ 2 ≤
          devMass P (sampleDevice P.L des)
            (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false) r := by
      intro r
      calc ∑ M ∈ (markSlotsA P).powerset, ∑ ω, ‖z r M ω‖ ^ 2
          ≤ ∑ M : Finset (Fin P.L), ∑ ω, ‖z r M ω‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => sq_nonneg _
        _ = ∑ ω, ‖(devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot) ω‖ ^ 2 :=
            LAppMarkScoreAux.sum_markSetProj_normSq P _
        _ = ∑ ω, ‖(LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) ω‖ ^ 2 := by
            rw [show wBot = LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ w from rfl,
              Matrix.mulVec_mulVec,
              (LAppMarkScoreAux.commute_outRefOp_devOut P des (botOut S) r).symm.eq,
              ← Matrix.mulVec_mulVec]
        _ ≤ ∑ ω, ‖(devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w) ω‖ ^ 2 := by
            have hnn : 0 ≤ ∑ ω, ‖((1 - LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S)) *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) ω‖ ^ 2 :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hpyth : ∑ ω, ‖(LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
                  (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) ω‖ ^ 2 +
                ∑ ω, ‖((1 - LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S)) *ᵥ
                  (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) ω‖ ^ 2 =
                ∑ ω, ‖(devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w) ω‖ ^ 2 := by
              set u := devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w
              set Q := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S)
              have hQh : Qᴴ = Q := by rw [LC.outRefOp_conjTranspose, (botOut_isHermitian S).eq]
              have hQQ : Q * Q = Q := by rw [LC.outRefOp_mul, botOut_mul_self]
              have h1h : (1 - Q)ᴴ = 1 - Q := by
                rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQh]
              have h1sq : (1 - Q) * (1 - Q) = 1 - Q := by
                rw [sub_mul, one_mul, mul_sub, mul_one, hQQ, sub_self, sub_zero]
              have ha : ∑ ω, ‖(Q *ᵥ u) ω‖ ^ 2 = (star u ⬝ᵥ (Q *ᵥ u)).re := by
                have : star (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) = star u ⬝ᵥ (Q *ᵥ u) := by
                  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQh, hQQ]
                rw [← this, LAppMarkScoreAux.star_dotProduct_self_eq, Complex.ofReal_re]
              have hb : ∑ ω, ‖((1 - Q) *ᵥ u) ω‖ ^ 2 = (star u ⬝ᵥ ((1 - Q) *ᵥ u)).re := by
                have : star ((1 - Q) *ᵥ u) ⬝ᵥ ((1 - Q) *ᵥ u) = star u ⬝ᵥ ((1 - Q) *ᵥ u) := by
                  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h1h, h1sq]
                rw [← this, LAppMarkScoreAux.star_dotProduct_self_eq, Complex.ofReal_re]
              rw [ha, hb, ← Complex.add_re, ← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel,
                Matrix.one_mulVec, LAppMarkScoreAux.star_dotProduct_self_eq, Complex.ofReal_re]
            linarith
        _ = devMass P (sampleDevice P.L des)
              (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false) r := by
            have hcomm : devOut P (LC.Ref k) (sampleDevice P.L des) r *
                (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ =
                (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ *
                  devOut P (LC.Ref k) (sampleDevice P.L des) r := by
              rw [LC.outRefOp_conjTranspose]
              exact (LAppMarkScoreAux.commute_outRefOp_devOut P des _ r).symm.eq
            have hU : ((LC.markCorr S θ)ᴴ)ᴴ * (LC.markCorr S θ)ᴴ = 1 := by
              rw [Matrix.conjTranspose_conjTranspose]
              have h := Matrix.mem_unitaryGroup_iff.1 (LC.markCorr_mem_unitaryGroup S θ)
              rwa [Matrix.star_eq_conjTranspose] at h
            rw [show w = (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.markCorr S θ))ᴴ *ᵥ
                  LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false) from rfl,
              Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec,
              LC.outRefOp_conjTranspose, LAppMarkScoreAux.normSq_outRefOp_unitary P hU,
              ← devFinal_eq, devMass]
    calc ∑ r ∈ badFin, ∑ M ∈ (markSlotsA P).powerset,
            ‖star (z' r M) ⬝ᵥ
              ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ z r M)‖
        ≤ ∑ r ∈ badFin, ∑ M ∈ (markSlotsA P).powerset,
            (96 * HP.b) * ∑ ω, ‖z r M ω‖ ^ 2 := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun M hM => ?_
          have h1 := mark_diff_on_sector_le P S des HP.a_pos.le cs.lam_pos.le hlam8 hbd
            (by norm_num : (0 : ℝ) ≤ 25) r M (Finset.mem_powerset.1 hM)
            (fun s _ => avg_markDiff_sq_le_uncond des P.pattern HP.a_pos.le cs.lam_pos.le hlam8
              hbd s r)
            (z r M) (z' r M) (hz_supp r M) (hz'_supp r M) (hz'_norm r M)
          exact h1.trans (mul_le_mul_of_nonneg_right (hcoeff_M M hM)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = 96 * HP.b * ∑ r ∈ badFin, ∑ M ∈ (markSlotsA P).powerset, ∑ ω, ‖z r M ω‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 96 * HP.b * ∑ r ∈ badFin,
            devMass P (sampleDevice P.L des)
              (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false) r :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hmass_r r)
            (mul_nonneg (by norm_num) HP.b_pos.le)
      _ = 96 * HP.b * badSampleMass P S des HP.p θ good := by
          refine congrArg (96 * HP.b * ·) ?_
          rw [badSampleMass, Finset.sum_filter]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : r ∈ good <;> simp [hr]
  rw [hsplit_sum (fun r => ∑ M ∈ (markSlotsA P).powerset,
    ‖star (z' r M) ⬝ᵥ ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ z r M)‖)] at htri
  rw [hsplit_sum (fun r => ∑ M ∈ (markSlotsA P).powerset,
    (star (z' r M) ⬝ᵥ ((markUnweightedSum P S - weightedMarkSum P S des HP.a r) *ᵥ z r M)).re)]
  linarith

/-- Pointwise version of `replace_by_J` from the error bounds on
`(boxA2 S HP.p 0 0 0 θ, boxB2 S θ)` and `(mixA2 S HP.p 0 0 0 θ, boxB2 S θ)`. -/
theorem replace_by_J_of_error [NeZero D] {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (des : Design (TC.Dat k)) {ε : ℝ}
    (hlam8 : cs.lam ≤ 1 / 8) (hε : ε ≤ HP.p / 2) (θ : LC.Theta2 k)
    (hP_box : P.error (TC.krausOf (LC.boxA2 S HP.p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.boxA2_iso S (LC.highP_mem_Icc HP) ⟨by norm_num, by norm_num⟩ 0 0 θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    (hP_mix : P.error (TC.krausOf (LC.mixA2 S HP.p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.mixA2_iso S (LC.highP_mem_Icc HP) ⟨by norm_num, by norm_num⟩ 0 0 θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    (good : Set (SampleSeq P.L des)) {α : ℝ} (hα0 : 0 ≤ α)
    (ht1 : α + cs.δ + 1 / (4 : ℝ) ^ k ≤ 1)
    (hα : ∀ r ∈ good, ∀ s ∈ markSlotsA P,
      (avg (markDiff des P.pattern HP.a s r * (markDiff des P.pattern HP.a s r)ᴴ)).re ≤ α) :
    |slopeScorePt P S HP.p θ - weightedScorePt P S des HP.a HP.p θ| ≤
      221 * Real.sqrt (α + cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ +
        12 * ε + 96 * HP.b * badSampleMass P S des HP.p θ good := by
  set u := cs.δ + 1 / (4 : ℝ) ^ k
  set t := α + u
  have hu0 : 0 ≤ u := by positivity [cs.δ_pos]
  have ht0 : 0 ≤ t := by linarith
  have ht1' : t ≤ 1 := by simpa [t, u, add_assoc] using ht1
  have hu_le_t : u ≤ t := by linarith
  have h1 := replace_by_J_pt_of_alpha_of_error P S HP hc des hlam8 hε θ hP_box hP_mix good hα0 hα
  have h2 := abs_weightedScoreFullPt_sub_weightedScorePt_le_of_error P S HP hc des hlam8 hε θ
    hP_box hP_mix
  have htri : |slopeScorePt P S HP.p θ - weightedScorePt P S des HP.a HP.p θ| ≤
      |slopeScorePt P S HP.p θ - weightedScoreFullPt P S des HP.a HP.p θ| +
        |weightedScoreFullPt P S des HP.a HP.p θ - weightedScorePt P S des HP.a HP.p θ| := by
    have heq : slopeScorePt P S HP.p θ - weightedScorePt P S des HP.a HP.p θ =
        (slopeScorePt P S HP.p θ - weightedScoreFullPt P S des HP.a HP.p θ) +
          (weightedScoreFullPt P S des HP.a HP.p θ - weightedScorePt P S des HP.a HP.p θ) := by
      ring
    rw [heq]
    exact abs_add_le _ _
  have hsqrt_t : t ≤ Real.sqrt t := by
    have hsq : t ^ 2 ≤ t := by nlinarith
    calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht0).symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt hsq
  have hprod : (1 + 3 * u) * (α + 75 * u) ≤ 300 * t := by
    have ha1 : 1 + 3 * u ≤ 4 := by linarith
    have ha2 : α + 75 * u ≤ 75 * t := by linarith
    nlinarith
  have hrad : 2 * Real.sqrt ((1 + 3 * u) * (α + 75 * u)) ≤ 35 * Real.sqrt t := by
    have hle : Real.sqrt ((1 + 3 * u) * (α + 75 * u)) ≤ Real.sqrt (300 * t) :=
      Real.sqrt_le_sqrt hprod
    have h300 : 2 * Real.sqrt (300 * t) ≤ 35 * Real.sqrt t := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 300)]
      have hnum : 2 * Real.sqrt 300 ≤ 35 := by
        have : (2 * Real.sqrt 300) ^ 2 ≤ 35 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 300)]
          norm_num
        nlinarith [Real.sqrt_nonneg 300]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg t)
    linarith
  have hlin : α + 114 * u + 72 * u ≤ 186 * Real.sqrt t := by
    have : α + 114 * u + 72 * u ≤ 186 * t := by linarith
    linarith
  have hf : 0 ≤ botProb P S HP.p 0 0 0 θ := botProb_nonneg P S HP.p 0 0 0 θ
  have hcoeff :
      (2 * Real.sqrt ((1 + 3 * u) * (α + 75 * u)) + (α + 114 * u) + 72 * u) *
          botProb P S HP.p 0 0 0 θ ≤
        221 * Real.sqrt t * botProb P S HP.p 0 0 0 θ :=
    mul_le_mul_of_nonneg_right (by linarith) hf
  have hcomb : |slopeScorePt P S HP.p θ - weightedScorePt P S des HP.a HP.p θ| ≤
      (2 * Real.sqrt ((1 + 3 * u) * (α + 75 * u)) + (α + 114 * u) + 72 * u) *
          botProb P S HP.p 0 0 0 θ +
        12 * ε + 96 * HP.b * badSampleMass P S des HP.p θ good := by
    linarith
  simpa only [t, u, add_assoc] using hcomb.trans (by linarith)

/-- **Pointwise `[H17]` under explicit quantitative thresholds (family-local)**: same as
`weightedScorePt_ge_of_bounds` from the error bounds on `(boxA2 S HP.p τ H Y θ, boxB2 S θ)` for
`τ ∈ [-1, 1]`, `H, Y` and `(mixA2 S HP.p 0 0 0 θ, boxB2 S θ)`. -/
theorem weightedScorePt_ge_of_bounds_of_error [NeZero D] {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) (hc : P.CountLE HP.m HP.ℓ) (des : Design (TC.Dat k)) {ε : ℝ}
    (hlam8 : cs.lam ≤ 1 / 8) (θ : LC.Theta2 k)
    (hP_box : ∀ (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k),
      P.error (TC.krausOf (LC.boxA2 S HP.p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
        (TC.krausOf_complete (LC.boxA2_iso S (LC.highP_mem_Icc HP) hτ H Y θ))
        (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    (hP_mix : P.error (TC.krausOf (LC.mixA2 S HP.p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.mixA2_iso S (LC.highP_mem_Icc HP) ⟨by norm_num, by norm_num⟩ 0 0 θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    (good : Set (SampleSeq P.L des)) {α : ℝ}
    (hα0 : 0 ≤ α) (ht : α + cs.δ + 1 / (4 : ℝ) ^ k ≤ 1 / (1326 : ℝ) ^ 2)
    (hα : ∀ r ∈ good, ∀ s ∈ markSlotsA P,
      (avg (markDiff des P.pattern HP.a s r * (markDiff des P.pattern HP.a s r)ᴴ)).re ≤ α)
    (hε : ε ≤ (cs.δ / 3000) / (HP.β * HP.b ^ 2))
    (hn : 1728000 / cs.δ ≤ (2 : ℝ) ^ k)
    (hbad : badSampleMass P S des HP.p θ good ≤ HP.p / (1536 * HP.b)) :
    HP.p / 2 ≤ weightedScorePt P S des HP.a HP.p θ := by
  have hb1 : 1 ≤ HP.b := HP.one_le_b
  have hb0 : 0 < HP.b := HP.b_pos
  have hβ0 : 0 < HP.β := HP.β_pos
  have hp0 : 0 < HP.p := HP.p_pos
  have hε0 : 0 ≤ ε := LC.nonneg_of_error_le hP_mix
  have hbe : HP.b * ε ≤ HP.p / 3000 := by
    calc HP.b * ε
        ≤ HP.b * ((cs.δ / 3000) / (HP.β * HP.b ^ 2)) :=
          mul_le_mul_of_nonneg_left hε hb0.le
      _ = HP.p / 3000 := by
          rw [TC.HighParams.p]
          field_simp [hb0.ne', hβ0.ne']
  have hε_half : ε ≤ HP.p / 2 := by
    have : ε ≤ HP.b * ε := le_mul_of_one_le_left hε0 hb1
    linarith
  have hP0 := hP_box 0 ⟨by norm_num, by norm_num⟩ 0 0
  have hslope := LC.slope_sum_high_of_error HP hc S θ hP_box
  have hrep := replace_by_J_of_error P S HP hc des hlam8 hε_half θ hP0 hP_mix good hα0
    (ht.trans (by norm_num)) hα
  have hbot : botProb P S HP.p 0 0 0 θ ≤ (3 / 2 : ℝ) * HP.p := by
    have hf := bot_mass_le_of_error P S (LC.highP_mem_Icc HP) (τ := 0) ⟨by norm_num, by norm_num⟩
      0 0 θ hP0
    linarith
  have hsqrt_le : Real.sqrt (α + cs.δ + 1 / (4 : ℝ) ^ k) ≤ 1 / 1326 := by
    calc Real.sqrt (α + cs.δ + 1 / (4 : ℝ) ^ k)
        ≤ Real.sqrt (1 / (1326 : ℝ) ^ 2) := Real.sqrt_le_sqrt ht
      _ = 1 / 1326 := by norm_num
  have hterm1 : (1 / (4 : ℝ) ^ k) * HP.p ≤ HP.p / 16 := by
    have h4 : 1 / (4 : ℝ) ^ k ≤ 1 / 16 := by
      have : 1 / (4 : ℝ) ^ k ≤ α + cs.δ + 1 / (4 : ℝ) ^ k := by linarith [cs.δ_pos]
      linarith [show (1 : ℝ) / (1326 : ℝ) ^ 2 ≤ 1 / 16 by norm_num]
    nlinarith
  have hterm2 : 221 * Real.sqrt (α + cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ ≤
      HP.p / 4 := by
    have h1 : 221 * Real.sqrt (α + cs.δ + 1 / (4 : ℝ) ^ k) ≤ 1 / 6 := by linarith
    have hf0 : 0 ≤ botProb P S HP.p 0 0 0 θ := botProb_nonneg P S HP.p 0 0 0 θ
    calc 221 * Real.sqrt (α + cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ
        ≤ (1 / 6 : ℝ) * botProb P S HP.p 0 0 0 θ := mul_le_mul_of_nonneg_right h1 hf0
      _ ≤ (1 / 6 : ℝ) * ((3 / 2 : ℝ) * HP.p) := by linarith
      _ = HP.p / 4 := by ring
  have hterm3 : LC.C38 * (HP.b * ε) + 12 * ε ≤ HP.p / 16 := by
    rw [LC.C38_eq]
    have : ε ≤ HP.b * ε := le_mul_of_one_le_left hε0 hb1
    linarith
  have hterm4 : LC.C38 * (HP.b ^ 3 * Real.exp (-HP.b)) ≤ HP.p / 16 := by
    rw [LC.C38_eq]
    have hexp_ge : HP.b ^ 6 / 720 ≤ Real.exp HP.b := by
      have hs := Real.sum_le_exp_of_nonneg hb0.le 7
      have hterm : HP.b ^ 6 / (Nat.factorial 6 : ℝ) ≤
          ∑ i ∈ Finset.range 7, HP.b ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hb0.le i) (Nat.cast_nonneg _))
          (Finset.mem_range.2 (by norm_num))
      have hfac : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [hfac] at hterm
      exact hterm.trans hs
    have hinv : Real.exp (-HP.b) ≤ 720 / HP.b ^ 6 := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hb0 6), ← div_eq_inv_mul,
        div_le_iff₀ (Real.exp_pos HP.b)]
      linarith
    have hb_ge : 1728000 / cs.δ ≤ HP.b := hn.trans HP.n_le_b
    have hδ_ge : 1728000 / HP.b ≤ cs.δ := by
      rw [div_le_iff₀ hb0]
      have := (div_le_iff₀ cs.δ_pos).1 hb_ge
      linarith
    have hp_ge : cs.δ / HP.b ^ 2 ≤ HP.p := by
      rw [TC.HighParams.p]
      refine div_le_div_of_nonneg_left cs.δ_pos.le (mul_pos hβ0 hb0) ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right HP.β_le_b hb0.le
    calc 150 * (HP.b ^ 3 * Real.exp (-HP.b))
        ≤ 150 * (HP.b ^ 3 * (720 / HP.b ^ 6)) := by
          gcongr
      _ = (1728000 / HP.b) / (16 * HP.b ^ 2) := by field_simp [hb0.ne']; ring
      _ ≤ cs.δ / (16 * HP.b ^ 2) := by
          exact div_le_div_of_nonneg_right hδ_ge (by positivity)
      _ = (cs.δ / HP.b ^ 2) / 16 := by ring
      _ ≤ HP.p / 16 := by linarith
  have hterm5 : 96 * HP.b * badSampleMass P S des HP.p θ good ≤ HP.p / 16 := by
    calc 96 * HP.b * badSampleMass P S des HP.p θ good
        ≤ 96 * HP.b * (HP.p / (1536 * HP.b)) :=
          mul_le_mul_of_nonneg_left hbad (by positivity)
      _ = HP.p / 16 := by field_simp [hb0.ne']; ring
  have hdiff := (abs_sub_le_iff.1 hrep).1
  change (1 - 1 / (4 : ℝ) ^ k) * HP.p -
      LC.C38 * (HP.b * ε + HP.b ^ 3 * Real.exp (-HP.b)) ≤ slopeScorePt P S HP.p θ at hslope
  linarith

/-- **Haar-averaged `[H17]` under explicit quantitative thresholds (family-local)**: same as
`weighted_score_ge_of_bounds` from the family-local regime-2 error bounds matching
`TC.ErrLEOnFam2`. -/
theorem weighted_score_ge_of_bounds_of_error [NeZero D] {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) (hc : P.CountLE HP.m HP.ℓ) (des : Design (TC.Dat k)) {ε : ℝ}
    (hP_box : ∀ (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k) (θ : LC.Theta2 k),
      P.error (TC.krausOf (LC.boxA2 S HP.p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
        (TC.krausOf_complete (LC.boxA2_iso S (LC.highP_mem_Icc HP) hτ H Y θ))
        (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    (hP_mix : ∀ (θ : LC.Theta2 k),
      P.error (TC.krausOf (LC.mixA2 S HP.p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ))
        (TC.krausOf_complete (LC.mixA2_iso S (LC.highP_mem_Icc HP) ⟨by norm_num, by norm_num⟩ 0 0 θ))
        (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    (hlam8 : cs.lam ≤ 1 / 8) (good : Set (SampleSeq P.L des)) {α : ℝ}
    (hα0 : 0 ≤ α) (ht : α + cs.δ + 1 / (4 : ℝ) ^ k ≤ 1 / (1326 : ℝ) ^ 2)
    (hα : ∀ r ∈ good, ∀ s ∈ markSlotsA P,
      (avg (markDiff des P.pattern HP.a s r * (markDiff des P.pattern HP.a s r)ᴴ)).re ≤ α)
    (hε : ε ≤ (cs.δ / 3000) / (HP.β * HP.b ^ 2))
    (hn : 1728000 / cs.δ ≤ (2 : ℝ) ^ k)
    (hbad : ∀ θ : LC.Theta2 k, badSampleMass P S des HP.p θ good ≤ HP.p / (1536 * HP.b)) :
    HP.p / 2 ≤ aStarMark P S des HP.a HP.p := by
  have hint := LC.integrable_compact_of_continuous (LC.haar2 k)
    (continuous_weightedScorePt P S des HP.a HP.p)
  have h := MeasureTheory.integral_mono (integrable_const _) hint fun θ =>
    weightedScorePt_ge_of_bounds_of_error P S HP hc des hlam8 θ
      (fun τ hτ H Y => hP_box τ hτ H Y θ) (hP_mix θ) good hα0 ht hα hε hn (hbad θ)
  simpa [aStarMark, MeasureTheory.integral_const] using h

/-- **`weighted_score_ge_of_error`** (family-local plan `[H17]`): same as `weighted_score_ge`,
requiring the protocol error bound `≤ ε` only on the regime-2 family `(boxA2 S HP.p τ H Y θ,
boxB2 S θ)` (`τ ∈ [-1, 1]`) and `(mixA2 S HP.p 0 0 0 θ, boxB2 S θ)` (matching
`TC.ErrLEOnFam2`). -/
theorem weighted_score_ge_of_error {cs : TC.HighConsts} {K_g C_bad c_bad c₀ : ℝ}
    (hKg0 : 0 ≤ K_g) (hCbad : 0 ≤ C_bad) (hcbad : 0 < c_bad)
    (hlam : 108 * cs.lam * (1 + K_g) ≤ 1 / (3 * (1326 : ℝ) ^ 2))
    (hδ : cs.δ ≤ 1 / (3 * (1326 : ℝ) ^ 2))
    (hc0 : c₀ ≤ cs.δ / 3000) :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (HP : TC.HighParams cs k)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (_ : P.CountLE HP.m HP.ℓ)
      (S : TC.Sectors k D) (des : Design (TC.Dat k)) {ε : ℝ}
      (_ : ∀ (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k) (θ : LC.Theta2 k),
        P.error (TC.krausOf (LC.boxA2 S HP.p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
          (TC.krausOf_complete (LC.boxA2_iso S (LC.highP_mem_Icc HP) hτ H Y θ))
          (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
      (_ : ∀ (θ : LC.Theta2 k),
        P.error (TC.krausOf (LC.mixA2 S HP.p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ))
          (TC.krausOf_complete (LC.mixA2_iso S (LC.highP_mem_Icc HP) ⟨by norm_num, by norm_num⟩ 0 0 θ))
          (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
      (_ : ε ≤ c₀ / (HP.β * HP.b ^ 2)) (good : Set (SampleSeq P.L des))
      (_ : ∀ r ∈ good, ∀ s ∈ markSlotsA P,
        -((K_g * HP.T₀ : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ Si des P.pattern .uA s r)
      (_ : ∀ θ : LC.Theta2 k,
        badSampleMass P S des HP.p θ good ≤ C_bad * HP.b ^ 3 * Real.exp (-c_bad * HP.b)),
      (n₀ : ℝ) ≤ (2 : ℝ) ^ k →
      HP.p / 2 ≤ aStarMark P S des HP.a HP.p := by
  refine ⟨max 16080 (max ⌈1728000 / cs.δ⌉₊ ⌈1536 * 5040 * C_bad / (cs.δ * c_bad ^ 7)⌉₊), ?_⟩
  intro k D _ HP P hc S des ε hP_box hP_mix hε good hS hbad hn₀
  have hL : P.L ≤ 2 * HP.m := by
    have := hc.countA_le; have := hc.countB_le; have := HP.ℓ_le_m; have := P.countA_add_countB; omega
  have hlam8 : cs.lam ≤ 1 / 8 := by nlinarith [cs.lam_pos]
  have hlamKg : cs.lam * K_g ≤ 1 / 4 := by nlinarith [cs.lam_pos]
  set α : ℝ := 108 * cs.lam * (1 + K_g) + 48 / (4 : ℝ) ^ k
  have hα0 : 0 ≤ α := by positivity [cs.lam_pos]
  have h16080 : (16080 : ℝ) ≤ (2 : ℝ) ^ k :=
    (by exact_mod_cast le_max_left 16080 _ : (16080 : ℝ) ≤ _).trans hn₀
  have h4k_ge : (16080 : ℝ) ^ 2 ≤ (4 : ℝ) ^ k := by
    have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    exact pow_le_pow_left₀ (by norm_num) h16080 2
  have ht : α + cs.δ + 1 / (4 : ℝ) ^ k ≤ 1 / (1326 : ℝ) ^ 2 := by
    have h49 : 49 / (4 : ℝ) ^ k ≤ 1 / (3 * (1326 : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hsum : α + cs.δ + 1 / (4 : ℝ) ^ k =
        108 * cs.lam * (1 + K_g) + cs.δ + 49 / (4 : ℝ) ^ k := by simp only [α]; ring
    linarith
  have hα : ∀ r ∈ good, ∀ s ∈ markSlotsA P,
      (avg (markDiff des P.pattern HP.a s r * (markDiff des P.pattern HP.a s r)ᴴ)).re ≤ α := by
    intro r hr s hs
    have hsA : P.pattern s = false := (Finset.mem_filter.1 hs).2
    exact avg_markDiff_sq_le_of_lower HP des P.pattern hL hlam8 hKg0 hlamKg hsA r (hS r hr s hs)
  have hε' : ε ≤ (cs.δ / 3000) / (HP.β * HP.b ^ 2) :=
    hε.trans (div_le_div_of_nonneg_right hc0 (by positivity [HP.β_pos, HP.b_pos]))
  have hn : 1728000 / cs.δ ≤ (2 : ℝ) ^ k :=
    (Nat.le_ceil _).trans
      ((by exact_mod_cast (le_max_left _ _).trans (le_max_right 16080 _) : _ ≤ _).trans hn₀)
  have hb_bad : 1536 * 5040 * C_bad / (cs.δ * c_bad ^ 7) ≤ HP.b :=
    (Nat.le_ceil _).trans
      ((by exact_mod_cast (le_max_right _ _).trans (le_max_right 16080 _) : _ ≤ _).trans
        (hn₀.trans HP.n_le_b))
  have hbad' : ∀ θ : LC.Theta2 k, badSampleMass P S des HP.p θ good ≤ HP.p / (1536 * HP.b) := by
    intro θ
    have hb0 : 0 < HP.b := HP.b_pos
    have hβ0 : 0 < HP.β := HP.β_pos
    have hcb : 0 ≤ c_bad * HP.b := by positivity
    have hexp_ge : (c_bad * HP.b) ^ 7 / 5040 ≤ Real.exp (c_bad * HP.b) := by
      have hs := Real.sum_le_exp_of_nonneg hcb 8
      have hterm : (c_bad * HP.b) ^ 7 / (Nat.factorial 7 : ℝ) ≤
          ∑ i ∈ Finset.range 8, (c_bad * HP.b) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hcb i) (Nat.cast_nonneg _))
          (Finset.mem_range.2 (by norm_num))
      have hfac : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
      rw [hfac] at hterm
      exact hterm.trans hs
    have hinv : Real.exp (-c_bad * HP.b) ≤ 5040 / (c_bad * HP.b) ^ 7 := by
      rw [show -c_bad * HP.b = -(c_bad * HP.b) by ring, Real.exp_neg,
        le_div_iff₀ (pow_pos (mul_pos hcbad hb0) 7), ← div_eq_inv_mul,
        div_le_iff₀ (Real.exp_pos (c_bad * HP.b))]
      linarith
    have hp_ge : cs.δ / HP.b ^ 2 ≤ HP.p := by
      rw [TC.HighParams.p]
      refine div_le_div_of_nonneg_left cs.δ_pos.le (mul_pos hβ0 hb0) ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right HP.β_le_b hb0.le
    have hcoef : C_bad * 5040 / (c_bad ^ 7 * HP.b) ≤ cs.δ / 1536 := by
      have h1 := (div_le_iff₀ (by positivity [cs.δ_pos] : 0 < cs.δ * c_bad ^ 7)).1 hb_bad
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc badSampleMass P S des HP.p θ good
        ≤ C_bad * HP.b ^ 3 * Real.exp (-c_bad * HP.b) := hbad θ
      _ ≤ C_bad * HP.b ^ 3 * (5040 / (c_bad * HP.b) ^ 7) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (C_bad * 5040 / (c_bad ^ 7 * HP.b)) / HP.b ^ 3 := by
          rw [mul_pow]; field_simp [hb0.ne', hcbad.ne']
      _ ≤ (cs.δ / 1536) / HP.b ^ 3 := div_le_div_of_nonneg_right hcoef (by positivity)
      _ = (cs.δ / HP.b ^ 2) / (1536 * HP.b) := by ring
      _ ≤ HP.p / (1536 * HP.b) := div_le_div_of_nonneg_right hp_ge (by positivity)
  exact weighted_score_ge_of_bounds_of_error P S HP hc des hP_box hP_mix hlam8 good hα0 ht hα hε'
    hn hbad'

end Main

end

end Indefinite.LApp
