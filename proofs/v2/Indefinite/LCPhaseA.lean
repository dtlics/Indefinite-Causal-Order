import Indefinite.TCInterfaces

/-!
# Regime-2 phase bound, part A: the `W`-variation `ResponseSetting` and `phase_output` (`LCPhaseA`)

First, self-contained part of `LCPhase` (master plan Tier C outline Part 5.3, row
`LCPhase`).
Consumers (`TCRegimeHigh`) import `Indefinite.LCPhase` only, which imports and re-exports this
file.

**Paper.**  Appendix B (`sections/force.tex`, `sec:follow`, eq. `(phase)`): in order *first* at
`τ = 0`, vary the mark output rotation `W_h ↦ W_h e^{iz(-1)^h L}` for every Pauli `L ∈ 𝒫_n`
(including `I`), weighted by `B_L = N⁻¹ ∑_{s marked} x_s J_s(R) Lᵀ_{v_s}`.  The correction
`C_first` undoes `W_h` on path `⊥`, so its generator is `K_L = Π^C_0 Π_⊥ ⊗ L_F`, the output test
is `M_W = Π^C_0 Π_⊥ 𝒲ᴴ (∑_{s marked} x_s J_s(R) Φ_{F v_s}) 𝒲`, and the output term in
eq. `(response)` (`LCResponse`) is `i a_*`.

**Plan.**  Tier C outline Part 5.3 (row `LCPhase`: imports `TCInterfaces`, LC C42 /
`[H20]`, FL-20) and resolution R16; lower-bound outline D7, D9, D14, C42 (1.G and 2.D, step 1)
and §5.4 (`LCPhase`: `phase_output`); lower-bound appendix outline `[H20]`.

## Contents

* `phaseGen S L`: the correction generator `Π^C_0 Π_⊥ ⊗ L_F ⊗ 1_{Ref}` for the `W`-variation in
  order *first*, with `phaseGen_outOnly`, `phaseGen_isHermitian`, `phaseGen_comm_outZh`, and
  `outRefOp_phaseGen_eq_ctrlBotProj_mul_op1`.
* Properties of `wtCorr S false` (the regime-2 order-*first* correction, defined in `LCWeightsA`
  and definitionally equal to `LCAlignmentA.alignCorr S false`) and `dVA_w` needed to build the
  `ResponseSetting` and apply `minus_part_le` without importing `LCAlignment`:
  `phaseCorr_mem_unitaryGroup`, `continuous_phaseCorr`, `hasDerivAt_phaseCorr_wFlow2`,
  `phaseCorr_ideal_parity`, `continuous_phase_dVA_w`, `hasDerivAt_boxA2_wFlow2_zero`.
* Structural properties of the `W`-variation coefficients `W.BW L s` and `W.BL L`:
  `phaseSlotsLT`, `phase_BW_eq_compressRefEnvSet_slotsLT` (the sample measurement on slots `≥ s`
  cancels, including at `s` because marks are untouched by `sampK`), `phase_suppLE_BW`,
  `phase_BW_isHermitian`, `phase_BL_isHermitian`, `phase_indepH'_BW`, `phase_indepH'_BL`.
* `phaseResponseSetting W`: the complete `ResponseSetting (OmegaOut2 P k) (Theta2 k) (PIdx k)` for
  the `W`-variation in order *first* at `τ = 0` (`v = W.vFirst`, `w = W.wFirst`, `Dv = W.DW`,
  `Sig = outRefOp (parityZ S)`).
* **`phase_output`** (C42.1): `(phaseResponseSetting W).Mtest θ = W.MW`
  (`phaseResponseSetting_Mtest`), `phase_MW_isHermitian`, `phase_parityZ_comm_MW`,
  `phase_output_integral`, and `phase_output`.

## Conventions & name hygiene

* Every top-level helper is prefixed with `phase` (or placed in `Indefinite.LC.LCPhaseAAux`) so
  nothing clashes with sibling modules (`LCTableV`, `LCTableG`, `LCOrders`, `LCSlope`,
  `LCAlignment`) imported alongside `LCPhase` in `TCRegimeHigh`.
* `phaseResponseSetting W` takes no restriction on `p : ℝ` (every `ResponseSetting` obligation
  holds unconditionally); `p ∈ [0, 1]` enters only in `phaseCorr_ideal_parity` (for `boxA2_iso`).

## Main lemmas and proof routes

The following 8 results give the main steps.

1. `phaseCorr_mem_unitaryGroup`: show `wtCorrTarget S false θ ∈ unitaryGroup (Fin D) ℂ` by block
   orthogonality on paths `.zero`, `.bot`, and `1 - Π_0 - Π_⊥` (`S.coreOp_mul_coreOp`,
   `S.conjTranspose_coreOp`, `Matrix.single_mul_single_*`, `conjTranspose_gate2_mul`,
   `S.pathProj_three_add_unusedProj`), lift through `wtAtCtrl 0` (`wtCorrOut`), then tensor with
   `1_{Ref k}` (`Matrix.conjTranspose_kronecker`, `Matrix.mul_kronecker_mul`).
2. `continuous_phaseCorr`: `wtCorr` is built from constant matrices, `S.coreOp`, Kronecker
   products, sums and `gate2 θ.V h`, `gate2 θ.W h` (`continuous_pair_get`, `Continuous.matrix_mul`,
   `continuous_matrix`).
3. `hasDerivAt_phaseCorr_wFlow2`: show
   `wtCorr S false (wFlow2 L t θ) = wtCorr S false θ * (wtAtCtrl 0 (wtRot S .bot (fun h => pexp (pauli L) (flowSign h * t)) + (1 - S.pathProj .bot)) ⊗ₖ 1)`
   via `wFlow2_apply`, `rightFlow_get` and orthogonality of paths; differentiate entrywise with
   `hasDerivAt_pexp_apply_zero` (chain rule with `t ↦ flowSign h * t`), and match
   `S.Zh * S.coreOp (single .bot .bot 1) 1 (pauli L) = ∑_h flowSign h • S.coreOp (single .bot .bot 1) (single h h 1) (pauli L)`
   (`S.qubitOp_mul_coreOp`, `S.coreOp_add_mid`).
4. `phaseCorr_ideal_parity`: expand `idealOut` via `ideal_expect` (`LCErrorTests`) into
   `idealBranch`es at `τ = 0` (`boxA2_tau_zero`, `krausOf_boxB2`).  For `basisInput S false`
   (control `0`, path `0`, `c = 0`), `switchKrausFull (A a) (B b)` applies `B_b A_a`.  On path `0`
   the only nonzero branches are `(ord f u v, ord g u' v)` (where `G_{h+f} G_{h+f}† = 1` and
   `wtCorrᴴ` removes `V_{h+f+g}`) and `(mark f u v, bot)` (where `B_bot = Π_⊥` and `wtCorrᴴ`
   removes `W_{h+f}`).  In both cases the corrected branch is `∑_h |x, h + e, d⟩ ⊗ |0, u, h⟩`,
   which is fixed by `parityX S = X_h X_{h'}`, so `(1 - parityX S)` annihilates every corrected
   branch.
5. `continuous_phase_dVA_w`: `dVA_w S p L θ = (rotGen S .bot (gate2 θ.W) (pauli L) ⊗ₖ markProj k) * boxA2 S p 0 0 0 θ`; use `continuous_boxA2`, `continuous_pair_get`, `Continuous.matrix_mul`, `Continuous.matrix_conjTranspose`, `continuous_matrix`.
6. `phase_BW_eq_compressRefEnvSet_slotsLT`: start from `W.compressRefEnv_eq_set_univ`; apply
   `W.compressRefEnvSet_eq_of_subset` to reduce `Finset.univ` to `slotsLE P.L s` (using `W.c_past`,
   `W.Cu_past`, `W.Jref_expand`, `W.Ui_uSupp`, `wtEnvReg_commute_of_ne`).  Then split `slotsLE P.L s
   = insert s (phaseSlotsLT P.L s)` by `r s`: for `x ≠ W.tails`, `W.sampK_ord_only` and
   `wtOrdProjReg_mul_wtMarkProjReg` kill `wtMarkSignEnv s`; for `x = W.tails`, `W.sampK_tails` and
   `wtOrdProjReg_mul_wtMarkProjReg` act as `1` on `wtMarkSignEnv s`.
7. `phase_BW_isHermitian`: unfold `W.BW` and `W.compressRefEnv`; each summand `(K r)ᴴ X r (K r)`
   is Hermitian if `X r` is Hermitian.  Expand `W.Jref s r` via `W.Jref_expand`: the factors
   `wtMarkSignEnv s`, `(wtRefEnvRegs P.L k).op1 .ref (pauli H)`, `envToRefEnv (W.Ui s r (pauli H)ᵀ)`
   and `(wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ` are Hermitian and pairwise commute
   (`wtRefEnvRegs_op1_ref_comm_envToRefEnv`, `USupp.commute_op1_slotOut`, and `USupp` commuting
   with `wtMarkSignEnv s` since `wtMarkPart` depends only on `uSkel`).
8. `phaseResponseSetting_Mtest`: rewrite `outRefOp (phaseGen S L)` with
   `outRefOp_phaseGen_eq_ctrlBotProj_mul_op1`, pull `outRefOp (wtCtrlBotProj S 0)` out of the
   `L`-sum, rewrite `lift P (W.BL L)` using `W.compressOut_lift` (summing over `s ∈ slotsA P`),
   commute `(wtOutRegs P S).op1 .out (pauli L)` inside `W.compressOut` and past `lift P (...)`
   (`wtOutRegs_op1_out_comm_lift`), combine `.op1 .out (pauli L) * .op1 (.slotOut s) (pauli L)ᵀ`
   via `TC.Regs.op2_kronecker`, and close with `LCBell.bell_expansion` (`TC.Regs.op2_sum`,
   `TC.Regs.op2_smul`).

Private helpers go in the namespace `Indefinite.LC.LCPhaseAAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LC

noncomputable section

/-! ### The `W`-variation generator `phaseGen` -/

section PhaseGen

variable {k D : ℕ}

/-- **The `W`-variation correction generator** `K_L = Π^C_0 Π_⊥ ⊗ L_F ⊗ 1_{Ref}` (LC D9, C42.1):
satisfies `∂_{W, L} C_first = C_first (i Z_h K_L)` along `wFlow2 L`. -/
def phaseGen (S : TC.Sectors k D) (L : PIdx k) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  ((Matrix.single (0 : Fin 2) 0 1 : CMatrix (Fin 2)) ⊗ₖ
    S.coreOp (Matrix.single .bot .bot 1) 1 (pauli L)) ⊗ₖ (1 : CMatrix (Ref k))

theorem phaseGen_outOnly (S : TC.Sectors k D) (L : PIdx k) :
    ∃ T : CMatrix (Fin 2 × Fin D), phaseGen S L = T ⊗ₖ (1 : CMatrix (Ref k)) :=
  ⟨_, rfl⟩

theorem phaseGen_isHermitian (S : TC.Sectors k D) (L : PIdx k) :
    (phaseGen S L).IsHermitian := by
  have hsingle : ∀ {ι : Type} [DecidableEq ι] (c : ι),
      (Matrix.single c c (1 : ℂ))ᴴ = Matrix.single c c 1 := by
    intro ι _ c
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
  show (phaseGen S L)ᴴ = phaseGen S L
  simp only [phaseGen, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    S.conjTranspose_coreOp, (pauli_isHermitian L).eq, hsingle]

theorem phaseGen_comm_outZh (S : TC.Sectors k D) (L : PIdx k) :
    phaseGen S L * outZh S = outZh S * phaseGen S L := by
  simp only [phaseGen, outZh, TC.Sectors.Zh, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, S.coreOp_mul_qubitOp, S.qubitOp_mul_coreOp]

theorem phaseGen_eq_wtCtrlBotProj_mul_dataOp (S : TC.Sectors k D) (L : PIdx k) :
    phaseGen S L =
      wtCtrlBotProj S 0 *
        (((1 : CMatrix (Fin 2)) ⊗ₖ S.dataOp (pauli L)) ⊗ₖ (1 : CMatrix (Ref k))) := by
  simp only [phaseGen, wtCtrlBotProj, TC.Sectors.pathProj, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, S.coreOp_mul_dataOp, Matrix.one_mul]

/-- Lifting `phaseGen S L` to `OmegaOut2 P k` factors as `Π^C_0 Π_⊥` times the output register
operator `(wtOutRegs P S).op1 .out (pauli L)`. -/
theorem outRefOp_phaseGen_eq_ctrlBotProj_mul_op1
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D) (L : PIdx k) :
    outRefOp P (Lab2 k) (Lab2 k) (phaseGen S L) =
      outRefOp P (Lab2 k) (Lab2 k) (wtCtrlBotProj S 0) *
        (wtOutRegs P S).op1 .out (pauli L) := by
  have hdata : S.pathProj .bot * S.lens.op (pauli L) =
      S.coreOp (Matrix.single .bot .bot 1) 1 (pauli L) := by
    have h : S.pathProj .bot * S.dataOp (pauli L) =
        S.pathProj .bot * (S.lens.op (pauli L) + S.unusedProj) :=
      congrArg (S.pathProj .bot * ·) (S.dataOp_eq_lens_op (pauli L))
    rw [Matrix.mul_add, S.pathProj_mul_unusedProj, add_zero] at h
    rw [← h, TC.Sectors.pathProj, S.coreOp_mul_dataOp, Matrix.one_mul]
  have hop1 : (wtOutRegs P S).op1 .out (pauli L) =
      outRefOp P (Lab2 k) (Lab2 k)
        (((1 : CMatrix (Fin 2)) ⊗ₖ S.lens.op (pauli L)) ⊗ₖ (1 : CMatrix (Ref k))) := by
    ext ⟨⟨⟨c, x⟩, j⟩, r, κ⟩ ⟨⟨⟨c', x'⟩, j'⟩, r', κ'⟩
    rw [wtOutRegs, TC.Regs.cfg_op1_out, wtOutDataLens, TC.Lens.op_fst, TC.Lens.op_snd,
      outRefOp_apply]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h : j = j' ∧ κ = κ'
    · rcases h with ⟨rfl, rfl⟩
      by_cases hr : r = r'
      · subst hr; simp
      · simp [hr]
    · have h' : ¬(r = r' ∧ κ = κ') ∨ j ≠ j' := by tauto
      rw [if_neg h]
      rcases h' with h1 | h2
      · simp [h1]
      · simp [h2]
  rw [hop1, outRefOp_mul, wtCtrlBotProj, phaseGen]
  congr 1
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, hdata]

end PhaseGen

/-! ### Order-`first` correction `wtCorr S false` and `dVA_w` along `wFlow2` -/

section CorrAndDeriv

variable {k D : ℕ}

namespace LCPhaseAAux

variable {k D : ℕ}

theorem single_self_conjTranspose {ι : Type*} [DecidableEq ι] (c : ι) :
    (Matrix.single c c (1 : ℂ))ᴴ = Matrix.single c c 1 := by
  rw [Matrix.conjTranspose_single, star_one]

theorem single_zero_add_single_one :
    (Matrix.single (0 : Fin 2) 0 (1 : ℂ) : CMatrix (Fin 2)) + Matrix.single 1 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem wtRot_mul_wtRot (S : TC.Sectors k D) (x : TC.Path)
    (R R' : Fin 2 → CMatrix (TC.Dat k)) :
    wtRot S x R * wtRot S x R' = wtRot S x (fun h => R h * R' h) := by
  simp only [wtRot, Fin.sum_univ_two, add_mul, mul_add, TC.Sectors.coreOp_mul_coreOp,
    Matrix.single_mul_single_same, mul_one]
  rw [Matrix.single_mul_single_of_ne (1 : ℂ) (0 : Fin 2) 0 1 (by decide),
    Matrix.single_mul_single_of_ne (1 : ℂ) (1 : Fin 2) 1 0 (by decide)]
  simp only [TC.Sectors.coreOp_zero_mid, add_zero, zero_add]

theorem wtRot_mul_wtRot_of_ne (S : TC.Sectors k D) {x y : TC.Path}
    (hxy : x ≠ y) (R R' : Fin 2 → CMatrix (TC.Dat k)) :
    wtRot S x R * wtRot S y R' = 0 := by
  simp only [wtRot, Finset.sum_mul, Finset.mul_sum, TC.Sectors.coreOp_mul_coreOp]
  refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun h' _ => ?_
  rw [Matrix.single_mul_single_of_ne (1 : ℂ) x x y hxy, TC.Sectors.coreOp_zero_left]

theorem conjTranspose_wtRot (S : TC.Sectors k D) (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) :
    (wtRot S x R)ᴴ = wtRot S x (fun h => (R h)ᴴ) := by
  simp only [wtRot, Matrix.conjTranspose_sum, TC.Sectors.conjTranspose_coreOp,
    Matrix.conjTranspose_single, star_one]

theorem wtRot_one (S : TC.Sectors k D) (x : TC.Path) :
    wtRot S x (fun _ => 1) = S.pathProj x := by
  simp only [wtRot, Fin.sum_univ_two, ← TC.Sectors.coreOp_add_mid, single_zero_add_single_one,
    TC.Sectors.pathProj]

theorem wtRot_mul_pathProj_self (S : TC.Sectors k D) (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) : wtRot S x R * S.pathProj x = wtRot S x R := by
  rw [← wtRot_one S x, wtRot_mul_wtRot]
  simp only [Matrix.mul_one]

theorem pathProj_mul_wtRot_self (S : TC.Sectors k D) (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) : S.pathProj x * wtRot S x R = wtRot S x R := by
  rw [← wtRot_one S x, wtRot_mul_wtRot]
  simp only [Matrix.one_mul]

theorem wtRot_mul_pathProj_of_ne (S : TC.Sectors k D) {x y : TC.Path}
    (hxy : x ≠ y) (R : Fin 2 → CMatrix (TC.Dat k)) : wtRot S x R * S.pathProj y = 0 := by
  rw [← wtRot_one S y]
  exact wtRot_mul_wtRot_of_ne S hxy R _

theorem pathProj_mul_wtRot_of_ne (S : TC.Sectors k D) {x y : TC.Path}
    (hxy : x ≠ y) (R : Fin 2 → CMatrix (TC.Dat k)) : S.pathProj x * wtRot S y R = 0 := by
  rw [← wtRot_one S x]
  exact wtRot_mul_wtRot_of_ne S hxy _ R

theorem wtRot_mul_unusedProj (S : TC.Sectors k D) (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) : wtRot S x R * S.unusedProj = 0 := by
  simp only [wtRot, Finset.sum_mul, TC.Sectors.coreOp_mul_unusedProj, Finset.sum_const_zero]

theorem unusedProj_mul_wtRot (S : TC.Sectors k D) (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) : S.unusedProj * wtRot S x R = 0 := by
  simp only [wtRot, Finset.mul_sum, TC.Sectors.unusedProj_mul_coreOp, Finset.sum_const_zero]

theorem pauliZ_mul_single (h : Fin 2) :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single h h (1 : ℂ) =
      (flowSign h : ℂ) • Matrix.single h h (1 : ℂ) := by
  ext i j
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.single_apply, flowSign]

theorem Zh_mul_wtRot (S : TC.Sectors k D) (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) :
    S.Zh * wtRot S x R = wtRot S x (fun h => (flowSign h : ℂ) • R h) := by
  simp only [wtRot, TC.Sectors.Zh, Finset.mul_sum, TC.Sectors.qubitOp_mul_coreOp,
    pauliZ_mul_single, TC.Sectors.coreOp_smul_mid, TC.Sectors.coreOp_smul_right]

theorem wtAtCtrl_conjTranspose (c : Fin 2) (T : CMatrix (Fin D)) :
    (wtAtCtrl c T)ᴴ = wtAtCtrl c Tᴴ := by
  simp only [wtAtCtrl, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, single_self_conjTranspose]

theorem wtAtCtrl_mul (c : Fin 2) (T T' : CMatrix (Fin D)) :
    wtAtCtrl c T * wtAtCtrl c T' = wtAtCtrl c (T * T') := by
  have h1 : (Matrix.single c c (1 : ℂ)) * (1 - Matrix.single c c 1) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.single_mul_single_same, mul_one, sub_self]
  have h2 : (1 - Matrix.single c c (1 : ℂ)) * Matrix.single c c 1 = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.single_mul_single_same, mul_one, sub_self]
  have h3 : (1 - Matrix.single c c (1 : ℂ)) * (1 - Matrix.single c c 1) =
      1 - Matrix.single c c 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, h1, sub_zero]
  simp only [wtAtCtrl, add_mul, mul_add, ← Matrix.mul_kronecker_mul,
    Matrix.single_mul_single_same, mul_one, Matrix.one_mul, h1, h2, h3, Matrix.zero_kronecker,
    add_zero, zero_add]

theorem wtAtCtrl_one (c : Fin 2) :
    wtAtCtrl c (1 : CMatrix (Fin D)) = 1 := by
  rw [wtAtCtrl, ← Matrix.add_kronecker, add_sub_cancel, Matrix.one_kronecker_one]

theorem continuous_coreOp {Θ : Type*} [TopologicalSpace Θ] (S : TC.Sectors k D)
    (P : Matrix TC.Path TC.Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    {A : Θ → CMatrix (TC.Dat k)} (hA : Continuous A) :
    Continuous fun θ => S.coreOp P Q (A θ) := by
  refine continuous_matrix fun i j => ?_
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨r, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl j with ⟨x', h', u', rfl⟩ | ⟨r', rfl⟩
  · simp only [TC.Sectors.coreOp_apply_lvl_lvl]
    exact continuous_const.mul (continuous_const.mul (hA.matrix_elem u u'))
  · simp only [TC.Sectors.coreOp_apply_unusedLvl_right]
    exact continuous_const
  · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]
    exact continuous_const
  · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]
    exact continuous_const

theorem continuous_mat_conjTranspose {Θ ι : Type*} [TopologicalSpace Θ]
    {A : Θ → CMatrix ι} (hA : Continuous A) : Continuous fun θ => (A θ)ᴴ := by
  refine continuous_matrix fun i j => ?_
  simpa [Matrix.conjTranspose_apply] using continuous_star.comp (hA.matrix_elem j i)

theorem hasDerivAt_matrix_mul_const_left {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℂ) (B : ℝ → Matrix β γ ℂ) (B' : Matrix β γ ℂ) (t : ℝ)
    (hB : ∀ j l, HasDerivAt (fun s => B s j l) (B' j l) t) (i : α) (l : γ) :
    HasDerivAt (fun s => (A * B s) i l) ((A * B') i l) t := by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun j _ => (hB j l).const_mul (A i j)

theorem hasDerivAt_kronecker_const_right {α β : Type*} [DecidableEq β]
    (A : ℝ → Matrix α α ℂ) (A' : Matrix α α ℂ) (B : Matrix β β ℂ) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t) (i j : α × β) :
    HasDerivAt (fun s => (A s ⊗ₖ B) i j) ((A' ⊗ₖ B) i j) t := by
  simp only [Matrix.kroneckerMap_apply]
  exact (hA i.1 j.1).mul_const (B i.2 j.2)

theorem hasDerivAt_coreOp_right (S : TC.Sectors k D)
    (P : Matrix TC.Path TC.Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (A : ℝ → CMatrix (TC.Dat k)) (A' : CMatrix (TC.Dat k)) (t : ℝ)
    (hA : ∀ u v, HasDerivAt (fun s => A s u v) (A' u v) t) (i j : Fin D) :
    HasDerivAt (fun s => S.coreOp P Q (A s) i j) (S.coreOp P Q A' i j) t := by
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl j with ⟨x', h', u', rfl⟩ | ⟨b, rfl⟩
  · simp only [TC.Sectors.coreOp_apply_lvl_lvl]
    exact ((hA u u').const_mul (Q h h')).const_mul (P x x')
  all_goals
    simp only [TC.Sectors.coreOp_apply_unusedLvl_right, TC.Sectors.coreOp_apply_unusedLvl_left]
    exact hasDerivAt_const t 0

theorem wtCorr_false_wFlow2 (S : TC.Sectors k D) (L : PIdx k) (z : ℝ) (θ : Theta2 k) :
    wtCorr S false (wFlow2 L z θ) =
      wtCorr S false θ *
        (wtAtCtrl 0
            (wtRot S .bot (fun h => pexp (pauli L) (flowSign h * z)) +
              (1 - S.pathProj .bot)) ⊗ₖ (1 : CMatrix (Ref k))) := by
  have hord : orderCtrl false = 0 := rfl
  simp only [wtCorr, ← Matrix.mul_kronecker_mul, Matrix.mul_one, wtCorrOut, hord]
  rw [wtAtCtrl_mul]
  congr 2
  have hW : gate2 (wFlow2 L z θ).W = fun h => gate2 θ.W h * pexp (pauli L) (flowSign h * z) := by
    funext h
    simp only [wFlow2_apply, Theta2.W, gate2, pauliRightFlow, rightFlow_get,
      Matrix.UnitaryGroup.mul_val, coe_pexpU]
  have hrest : (1 : CMatrix (Fin D)) - S.pathProj .zero - S.pathProj .bot =
      S.pathProj .one + S.unusedProj := by
    rw [← S.pathProj_three_add_unusedProj]; abel
  let P := wtRot S .bot (fun h => pexp (pauli L) (flowSign h * z))
  have hV_P : wtRot S .zero (gate2 θ.V) * P = 0 :=
    wtRot_mul_wtRot_of_ne S (by decide) _ _
  have hV_1 : wtRot S .zero (gate2 θ.V) * (1 - S.pathProj .bot) = wtRot S .zero (gate2 θ.V) := by
    rw [mul_sub, Matrix.mul_one, wtRot_mul_pathProj_of_ne S (by decide), sub_zero]
  have hW_1 : wtRot S .bot (gate2 θ.W) * (1 - S.pathProj .bot) = 0 := by
    rw [mul_sub, Matrix.mul_one, wtRot_mul_pathProj_self, sub_self]
  have hR_P : (S.pathProj .one + S.unusedProj) * P = 0 := by
    rw [add_mul, pathProj_mul_wtRot_of_ne S (show TC.Path.one ≠ .bot by decide),
      unusedProj_mul_wtRot, add_zero]
  have hR_1 : (S.pathProj .one + S.unusedProj) * (1 - S.pathProj .bot) =
      S.pathProj .one + S.unusedProj := by
    simp only [mul_sub, Matrix.mul_one, add_mul,
      TC.Sectors.pathProj_mul_pathProj_of_ne S (show TC.Path.one ≠ .bot by decide),
      TC.Sectors.unusedProj_mul_pathProj, add_zero, sub_zero]
  show wtRot S .zero (gate2 θ.V) + wtRot S .bot (gate2 (wFlow2 L z θ).W) +
      (1 - S.pathProj .zero - S.pathProj .bot) =
    (wtRot S .zero (gate2 θ.V) + wtRot S .bot (gate2 θ.W) +
      (1 - S.pathProj .zero - S.pathProj .bot)) * (P + (1 - S.pathProj .bot))
  rw [hrest]
  simp only [add_mul, mul_add, hV_P, hV_1, hW_1, hR_P, hR_1, add_zero, zero_add]
  dsimp only [P]
  rw [wtRot_mul_wtRot, hW]
  abel

theorem pauliX_mul_single_fin2 (h : Fin 2) (e : Fin 2) :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single (h + e) h 1 =
      Matrix.single (h + e + 1) h 1 := by
  ext i j
  fin_cases h <;> fin_cases e <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.single_apply]

theorem single_fin2_mul_pauliX (h : Fin 2) (e : Fin 2) :
    Matrix.single (h + e) h (1 : ℂ) * !![0, 1; 1, 0] =
      Matrix.single (h + e) (h + 1) 1 := by
  ext i j
  fin_cases h <;> fin_cases e <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.single_apply]

theorem Xh_comm_flipCore (S : TC.Sectors k D) (P : Matrix TC.Path TC.Path ℂ)
    (e : Fin 2) (A : CMatrix (TC.Dat k)) :
    S.Xh * (∑ h : Fin 2, S.coreOp P (Matrix.single (h + e) h 1) A) =
      (∑ h : Fin 2, S.coreOp P (Matrix.single (h + e) h 1) A) * S.Xh := by
  simp only [TC.Sectors.Xh, Finset.mul_sum, Finset.sum_mul, TC.Sectors.qubitOp_mul_coreOp,
    TC.Sectors.coreOp_mul_qubitOp, pauliX_mul_single_fin2, single_fin2_mul_pauliX]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, add_comm]
  have h1 : ∀ a b : Fin 2, (a + b + 1 : Fin 2) = (a + 1) + b := fun a b => by
    fin_cases a <;> fin_cases b <;> decide
  have he0 : ((0 : Fin 2) + 1) = (1 : Fin 2) := by decide
  have he1 : ((1 : Fin 2) + 1) = (0 : Fin 2) := by decide
  simp only [h1, he0, he1]

theorem parityX_mulVec_targetVec (S : TC.Sectors k D) :
    (S.Xh ⊗ₖ ((1 : CMatrix (TC.Dat k)) ⊗ₖ !![0, 1; 1, 0])) *ᵥ targetVec S = targetVec S := by
  ext ⟨x, d, h'⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := TC.Dat k) (α₂ := Fin 2), targetVec_apply]
  rw [Finset.sum_eq_single (S.lvl TC.Path.zero (h' + 1) d)]
  · rw [Finset.sum_eq_single d]
    · rw [Finset.sum_eq_single (h' + 1)]
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, ↓reduceIte]
        have hx : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) h' (h' + 1) = 1 := by
          fin_cases h' <;> simp
        rw [hx, mul_one]
        rcases S.lvl_or_unusedLvl x with ⟨px, hx0, ux, rfl⟩ | ⟨r, rfl⟩
        · simp only [TC.Sectors.Xh, TC.Sectors.qubitOp]
          by_cases h1 : px = .zero ∧ ux = d
          · rcases h1 with ⟨rfl, rfl⟩
            have hxx : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) hx0 (h' + 1) =
                if hx0 = h' then 1 else 0 := by
              fin_cases hx0 <;> fin_cases h' <;> simp
            simp [hxx]
          · have hne1 : S.lvl px hx0 ux ≠ S.lvl .zero h' d := by
              rw [ne_eq, S.lvl_inj]; tauto
            have hne2 : ¬(px = .zero ∧ ux = d) := h1
            by_cases hp : px = .zero
            · have hud : ux ≠ d := fun h => hne2 ⟨hp, h⟩
              simp [hp, hud]
            · simp [hp]
        · simp [TC.Sectors.Xh, TC.Sectors.qubitOp, S.unusedLvl_ne_lvl]
      · intro h'' _ hh''
        have hne : S.lvl TC.Path.zero (h' + 1) d ≠ S.lvl TC.Path.zero h'' d := by
          rw [ne_eq, S.lvl_inj]; intro ⟨_, h, _⟩; exact hh'' h.symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro d' _ hd'
      exact Finset.sum_eq_zero fun h'' _ => by
        have hne : S.lvl TC.Path.zero (h' + 1) d ≠ S.lvl TC.Path.zero h'' d' := by
          rw [ne_eq, S.lvl_inj]; intro ⟨_, _, h⟩; exact hd' h.symm
        simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    refine Finset.sum_eq_zero fun d' _ => Finset.sum_eq_zero fun h'' _ => ?_
    by_cases hy' : y = S.lvl TC.Path.zero h'' d'
    · subst hy'
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte]
      by_cases hd : d = d'
      · subst hd
        have hh'' : h'' ≠ h' + 1 := fun hh => hy (hh ▸ rfl)
        have hxx : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) h' h'' = 0 := by
          fin_cases h' <;> fin_cases h'' <;> simp_all
        simp [hxx]
      · simp [hd]
    · simp [hy']
  · intro h; exact absurd (Finset.mem_univ _) h

theorem parityX_fix_flipCore_vec (S : TC.Sectors k D) (P : Matrix TC.Path TC.Path ℂ)
    (e : Fin 2) (A : CMatrix (TC.Dat k)) :
    let T := ∑ h : Fin 2, S.coreOp P (Matrix.single (h + e) h 1) A
    let M : CMatrix ((Fin 2 × Fin D) × Ref k) :=
      ((Matrix.single (0 : Fin 2) 0 1 : CMatrix (Fin 2)) ⊗ₖ T) ⊗ₖ (1 : CMatrix (Ref k))
    parityX S *ᵥ (M *ᵥ basisInput S false) = M *ᵥ basisInput S false := by
  intro T M
  rw [Matrix.mulVec_mulVec]
  have h1 : parityX S * M =
      ((Matrix.single (0 : Fin 2) 0 1 : CMatrix (Fin 2)) ⊗ₖ (S.Xh * T)) ⊗ₖ
        refQubitOp k !![0, 1; 1, 0] := by
    simp only [parityX, M, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have h2 : ((Matrix.single (0 : Fin 2) 0 1 : CMatrix (Fin 2)) ⊗ₖ (T * S.Xh)) ⊗ₖ
      refQubitOp k !![0, 1; 1, 0] =
      M * (((1 : CMatrix (Fin 2)) ⊗ₖ S.Xh) ⊗ₖ refQubitOp k !![0, 1; 1, 0]) := by
    simp only [M, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [h1, Xh_comm_flipCore S P e A, h2, ← Matrix.mulVec_mulVec]
  congr 1
  ext ⟨⟨C, x⟩, c, r⟩
  have hbase : ∀ (C' : Fin 2) (x' : Fin D) (c' : Fin 2) (r' : TC.Dat k × Fin 2),
      basisInput S false ((C', x'), (c', r')) =
        if C' = 0 ∧ c' = 0 then targetVec S (x', r') else 0 := fun _ _ _ _ => rfl
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := Fin D)]
  simp_rw [Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := TC.Dat k × Fin 2), hbase]
  rw [Finset.sum_eq_single C]
  · simp only [Matrix.kroneckerMap_apply, refQubitOp, Matrix.one_apply_eq, one_mul,
      Matrix.one_apply]
    rw [Finset.sum_comm, Finset.sum_eq_single c]
    · simp only [↓reduceIte, one_mul]
      by_cases hCc : C = 0 ∧ c = 0
      · simp only [hCc, and_self, ↓reduceIte]
        have := congrFun (parityX_mulVec_targetVec S) (x, r)
        simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
          Matrix.one_apply] using this
      · simp [hCc]
    · intro c' _ hc'
      exact Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun r' _ => by
        simp [Ne.symm hc']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro C' _ hC'
    exact Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun c' _ =>
      Finset.sum_eq_zero fun r' _ => by simp [Ne.symm hC']
  · intro h; exact absurd (Finset.mem_univ _) h

theorem flipWire_mul_flipWire_eq (S : TC.Sectors k D) (x y z : TC.Path) (f g : Fin 2)
    (R₂ G₂ R₁ G₁ : Fin 2 → CMatrix (TC.Dat k)) (a₂ b₂ a₁ b₁ : TC.Dat k) :
    flipWire S y z g R₂ G₂ a₂ b₂ * flipWire S x y f R₁ G₁ a₁ b₁ =
      ∑ h : Fin 2, S.coreOp (Matrix.single z x 1) (Matrix.single (h + (f + g)) h 1)
        (R₂ (h + f + g) * Matrix.single a₂ b₂ 1 * (G₂ (h + f) * R₁ (h + f)) *
          Matrix.single a₁ b₁ 1 * G₁ h) := by
  rw [flipWire, flipWire, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single (h + f)]
  · rw [TC.Sectors.coreOp_mul_coreOp]
    have hp : Matrix.single z y (1 : ℂ) * Matrix.single y x 1 = Matrix.single z x 1 := by
      rw [Matrix.single_mul_single_same, mul_one]
    have hq : Matrix.single (h + f + g) (h + f) (1 : ℂ) * Matrix.single (h + f) h 1 =
        Matrix.single (h + (f + g)) h 1 := by
      rw [Matrix.single_mul_single_same, mul_one, add_assoc]
    rw [hp, hq]
    refine congrArg (S.coreOp (Matrix.single z x 1) (Matrix.single (h + (f + g)) h 1)) ?_
    simp only [Matrix.mul_assoc]
  · intro h' _ hh'
    rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hh',
      TC.Sectors.coreOp_zero_mid]
  · intro hh; exact absurd (Finset.mem_univ _) hh

theorem flipWire_mul_flipWire_of_ne (S : TC.Sectors k D) (x y y' z : TC.Path) (hy : y ≠ y')
    (f g : Fin 2) (R₂ G₂ R₁ G₁ : Fin 2 → CMatrix (TC.Dat k)) (a₂ b₂ a₁ b₁ : TC.Dat k) :
    flipWire S y' z g R₂ G₂ a₂ b₂ * flipWire S x y f R₁ G₁ a₁ b₁ = 0 := by
  simp only [flipWire, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun h' _ => ?_
  rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hy),
    TC.Sectors.coreOp_zero_left]

theorem wtRot_mul_flipWire_same (S : TC.Sectors k D) (x y : TC.Path) (f : Fin 2)
    (R' R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    wtRot S y R' * flipWire S x y f R G a b =
      ∑ h : Fin 2, S.coreOp (Matrix.single y x 1) (Matrix.single (h + f) h 1)
        ((R' (h + f) * R (h + f)) * Matrix.single a b 1 * G h) := by
  rw [wtRot, flipWire, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single (h + f)]
  · rw [TC.Sectors.coreOp_mul_coreOp]
    have hp : Matrix.single y y (1 : ℂ) * Matrix.single y x 1 = Matrix.single y x 1 := by
      rw [Matrix.single_mul_single_same, mul_one]
    have hq : Matrix.single (h + f) (h + f) (1 : ℂ) * Matrix.single (h + f) h 1 =
        Matrix.single (h + f) h 1 := by
      rw [Matrix.single_mul_single_same, mul_one]
    rw [hp, hq]
    refine congrArg (S.coreOp (Matrix.single y x 1) (Matrix.single (h + f) h 1)) ?_
    simp only [Matrix.mul_assoc]
  · intro h' _ hh'
    rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hh',
      TC.Sectors.coreOp_zero_mid]
  · intro hh; exact absurd (Finset.mem_univ _) hh

theorem wtRot_mul_flipWire_of_ne (S : TC.Sectors k D) (x y y' : TC.Path) (hy : y' ≠ y) (f : Fin 2)
    (R' R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    wtRot S y' R' * flipWire S x y f R G a b = 0 := by
  simp only [wtRot, flipWire, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun h' _ => ?_
  rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hy,
    TC.Sectors.coreOp_zero_left]

theorem flipWire_mul_pathProj_of_ne (S : TC.Sectors k D) (x y x' : TC.Path) (hx : x ≠ x') (f : Fin 2)
    (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    flipWire S x y f R G a b * S.pathProj x' = 0 := by
  rw [flipWire, TC.Sectors.pathProj, Finset.sum_mul]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hx,
    TC.Sectors.coreOp_zero_left]

theorem flipWire_mul_pathProj_self (S : TC.Sectors k D) (x y : TC.Path) (f : Fin 2)
    (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    flipWire S x y f R G a b * S.pathProj x = flipWire S x y f R G a b := by
  rw [flipWire, TC.Sectors.pathProj, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one, Matrix.mul_one,
    Matrix.mul_one]

theorem pathProj_mul_flipWire_of_ne (S : TC.Sectors k D) (x' x y : TC.Path) (hy : x' ≠ y) (f : Fin 2)
    (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    S.pathProj x' * flipWire S x y f R G a b = 0 := by
  rw [TC.Sectors.pathProj, flipWire, Finset.mul_sum]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hy,
    TC.Sectors.coreOp_zero_left]

theorem unusedProj_mul_flipWire (S : TC.Sectors k D) (x y : TC.Path) (f : Fin 2)
    (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    S.unusedProj * flipWire S x y f R G a b = 0 := by
  rw [flipWire, Finset.mul_sum]
  refine Finset.sum_eq_zero fun h _ => S.unusedProj_mul_coreOp _ _ _

private theorem wtCorr_adj_mul_branch_ord_ord (S : TC.Sectors k D) (p : ℝ) (θ : Theta2 k)
    (f g : Fin 2) (u v u' v' : TC.Dat k) :
    (wtCorrTarget S false θ)ᴴ * branchB2 S θ (.ord g u' v') *
        ((amp2 k * (Real.sqrt (1 - p) : ℂ)) •
          flipWire S .zero .one f (fun h => (gate2 θ.G h)ᴴ) 1 v u) =
      (amp2 k * (amp2 k * (Real.sqrt (1 - p) : ℂ))) •
        ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single (h + (f + g)) h 1)
          (Matrix.single u' v' 1 * Matrix.single v u 1) := by
  have hrest : (1 : CMatrix (Fin D)) - S.pathProj .zero - S.pathProj .bot =
      S.pathProj .one + S.unusedProj := by
    rw [← S.pathProj_three_add_unusedProj]; abel
  have hCt : (wtCorrTarget S false θ)ᴴ =
      wtRot S .zero (fun h => (gate2 θ.V h)ᴴ) + wtRot S .bot (fun h => (gate2 θ.W h)ᴴ) +
        S.pathProj .one + S.unusedProj := by
    simp only [wtCorrTarget, hrest, Matrix.conjTranspose_add, conjTranspose_wtRot,
      TC.Sectors.conjTranspose_pathProj, TC.Sectors.conjTranspose_unusedProj, add_assoc]
  have hB : branchB2 S θ (.ord g u' v') *
      flipWire S .zero .one f (fun h => (gate2 θ.G h)ᴴ) 1 v u =
      amp2 k • ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1)
        (Matrix.single (h + (f + g)) h 1)
        (gate2 θ.V (h + f + g) * (Matrix.single u' v' 1 * Matrix.single v u 1)) := by
    rw [branchB2, Matrix.smul_mul, add_mul,
      flipWire_mul_flipWire_of_ne S .zero .one .zero .one (by decide), zero_add,
      flipWire_mul_flipWire_eq]
    refine congrArg (amp2 k • ·) (Finset.sum_congr rfl fun h _ => ?_)
    refine congrArg (S.coreOp (Matrix.single .zero .zero 1) (Matrix.single (h + (f + g)) h 1)) ?_
    rw [gate2_mul_conjTranspose, Matrix.mul_one, Pi.one_apply, Matrix.mul_one, Matrix.mul_assoc]
  have hCV : (wtCorrTarget S false θ)ᴴ *
      ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single (h + (f + g)) h 1)
        (gate2 θ.V (h + f + g) * (Matrix.single u' v' 1 * Matrix.single v u 1)) =
      ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single (h + (f + g)) h 1)
        (Matrix.single u' v' 1 * Matrix.single v u 1) := by
    rw [hCt]
    simp only [add_mul, Finset.mul_sum, TC.Sectors.pathProj, TC.Sectors.unusedProj_mul_coreOp,
      add_zero]
    have hz1 : ∀ h : Fin 2,
        wtRot S .bot (fun h => (gate2 θ.W h)ᴴ) *
          S.coreOp (Matrix.single .zero .zero 1) (Matrix.single (h + (f + g)) h 1)
            (gate2 θ.V (h + f + g) * (Matrix.single u' v' 1 * Matrix.single v u 1)) = 0 := by
      intro h
      rw [wtRot, Finset.sum_mul]
      refine Finset.sum_eq_zero fun h' _ => ?_
      rw [TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne _ _ _ _ (show TC.Path.bot ≠ .zero by decide),
        TC.Sectors.coreOp_zero_left]
    have hz2 : ∀ h : Fin 2,
        S.coreOp (Matrix.single .one .one 1) 1 1 *
          S.coreOp (Matrix.single .zero .zero 1) (Matrix.single (h + (f + g)) h 1)
            (gate2 θ.V (h + f + g) * (Matrix.single u' v' 1 * Matrix.single v u 1)) = 0 := by
      intro h
      rw [TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne _ _ _ _ (show TC.Path.one ≠ .zero by decide),
        TC.Sectors.coreOp_zero_left]
    simp only [hz1, hz2, add_zero]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [wtRot, Finset.sum_mul, Finset.sum_eq_single (h + (f + g))]
    · rw [TC.Sectors.coreOp_mul_coreOp]
      have hp : Matrix.single TC.Path.zero TC.Path.zero (1 : ℂ) *
          Matrix.single TC.Path.zero TC.Path.zero 1 = Matrix.single .zero .zero 1 := by
        rw [Matrix.single_mul_single_same, mul_one]
      have hq : Matrix.single (h + (f + g)) (h + (f + g)) (1 : ℂ) *
          Matrix.single (h + (f + g)) h 1 = Matrix.single (h + (f + g)) h 1 := by
        rw [Matrix.single_mul_single_same, mul_one]
      rw [hp, hq]
      refine congrArg (S.coreOp (Matrix.single .zero .zero 1) (Matrix.single (h + (f + g)) h 1)) ?_
      rw [← add_assoc, ← Matrix.mul_assoc, conjTranspose_gate2_mul, Matrix.one_mul]
    · intro h' _ hh'
      rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hh',
        TC.Sectors.coreOp_zero_mid]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  calc (wtCorrTarget S false θ)ᴴ * branchB2 S θ (.ord g u' v') *
        ((amp2 k * (Real.sqrt (1 - p) : ℂ)) •
          flipWire S .zero .one f (fun h => (gate2 θ.G h)ᴴ) 1 v u)
      = (amp2 k * (Real.sqrt (1 - p) : ℂ)) •
          ((wtCorrTarget S false θ)ᴴ * (branchB2 S θ (.ord g u' v') *
            flipWire S .zero .one f (fun h => (gate2 θ.G h)ᴴ) 1 v u)) := by
        rw [Matrix.mul_smul, Matrix.mul_assoc]
    _ = (amp2 k * (Real.sqrt (1 - p) : ℂ)) • (amp2 k •
          ((wtCorrTarget S false θ)ᴴ * ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1)
            (Matrix.single (h + (f + g)) h 1)
            (gate2 θ.V (h + f + g) * (Matrix.single u' v' 1 * Matrix.single v u 1)))) := by
        rw [hB, Matrix.mul_smul]
    _ = (amp2 k * (amp2 k * (Real.sqrt (1 - p) : ℂ))) •
          ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single (h + (f + g)) h 1)
            (Matrix.single u' v' 1 * Matrix.single v u 1) := by
        rw [hCV, smul_smul, mul_comm]

theorem wtCorr_adj_mul_branch (S : TC.Sectors k D) (p : ℝ) (θ : Theta2 k) (a b : Lab2 k) :
    ∃ (c : ℂ) (P : Matrix TC.Path TC.Path ℂ) (e : Fin 2) (A : CMatrix (TC.Dat k)),
      (wtCorrTarget S false θ)ᴴ * branchB2 S θ b * branchA2 S p θ a * S.pathProj .zero =
        c • ∑ h : Fin 2, S.coreOp P (Matrix.single (h + e) h 1) A := by
  have hrest : (1 : CMatrix (Fin D)) - S.pathProj .zero - S.pathProj .bot =
      S.pathProj .one + S.unusedProj := by
    rw [← S.pathProj_three_add_unusedProj]; abel
  have hCt : (wtCorrTarget S false θ)ᴴ =
      wtRot S .zero (fun h => (gate2 θ.V h)ᴴ) + wtRot S .bot (fun h => (gate2 θ.W h)ᴴ) +
        S.pathProj .one + S.unusedProj := by
    simp only [wtCorrTarget, hrest, Matrix.conjTranspose_add, conjTranspose_wtRot,
      TC.Sectors.conjTranspose_pathProj, TC.Sectors.conjTranspose_unusedProj, add_assoc]
  cases a with
  | ord f u v =>
    have hA : branchA2 S p θ (.ord f u v) * S.pathProj .zero =
        (amp2 k * (Real.sqrt (1 - p) : ℂ)) •
          flipWire S .zero .one f (fun h => (gate2 θ.G h)ᴴ) 1 v u := by
      simp only [branchA2, Matrix.smul_mul, Matrix.add_mul, flipWire_mul_pathProj_self,
        flipWire_mul_pathProj_of_ne S .one .zero .zero (by decide), add_zero, smul_smul]
    rw [Matrix.mul_assoc ((wtCorrTarget S false θ)ᴴ * branchB2 S θ b), hA]
    cases b with
    | ord g u' v' =>
      exact ⟨amp2 k * (amp2 k * (Real.sqrt (1 - p) : ℂ)),
        Matrix.single .zero .zero 1, f + g,
        Matrix.single u' v' 1 * Matrix.single v u 1,
        wtCorr_adj_mul_branch_ord_ord S p θ f g u v u' v'⟩
    | mark _ _ _ =>
      refine ⟨0, 0, 0, 0, ?_⟩
      simp [branchB2, TC.Sectors.coreOp_zero_right]
    | bot =>
      refine ⟨0, 0, 0, 0, ?_⟩
      rw [Matrix.mul_assoc (wtCorrTarget S false θ)ᴴ, Matrix.mul_smul, branchB2,
        pathProj_mul_flipWire_of_ne S .bot .zero .one (by decide), smul_zero, Matrix.mul_zero,
        zero_smul]
    | unused =>
      refine ⟨0, 0, 0, 0, ?_⟩
      rw [Matrix.mul_assoc (wtCorrTarget S false θ)ᴴ, Matrix.mul_smul, branchB2,
        unusedProj_mul_flipWire, smul_zero, Matrix.mul_zero, zero_smul]
  | mark f u v =>
    have hA : branchA2 S p θ (.mark f u v) * S.pathProj .zero =
        (amp2 k * (Real.sqrt p : ℂ)) • flipWire S .zero .bot f (gate2 θ.W) 1 v u := by
      simp only [branchA2, Matrix.smul_mul, flipWire_mul_pathProj_self, smul_smul]
    rw [Matrix.mul_assoc ((wtCorrTarget S false θ)ᴴ * branchB2 S θ b), hA]
    cases b with
    | ord g u' v' =>
      refine ⟨0, 0, 0, 0, ?_⟩
      rw [Matrix.mul_assoc (wtCorrTarget S false θ)ᴴ, Matrix.mul_smul, branchB2,
        Matrix.smul_mul, add_mul,
        flipWire_mul_flipWire_of_ne S .zero .bot .zero .one (by decide),
        flipWire_mul_flipWire_of_ne S .zero .bot .one .zero (by decide),
        add_zero, smul_zero, smul_zero, Matrix.mul_zero, zero_smul]
    | mark _ _ _ =>
      refine ⟨0, 0, 0, 0, ?_⟩
      simp [branchB2, TC.Sectors.coreOp_zero_right]
    | bot =>
      refine ⟨amp2 k * (Real.sqrt p : ℂ), Matrix.single .bot .zero 1, f, Matrix.single v u 1, ?_⟩
      have hB : branchB2 S θ .bot * flipWire S .zero .bot f (gate2 θ.W) 1 v u =
          flipWire S .zero .bot f (gate2 θ.W) 1 v u := by
        rw [branchB2, flipWire, TC.Sectors.pathProj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one,
          Matrix.one_mul, Matrix.one_mul]
      have hCW : (wtCorrTarget S false θ)ᴴ * flipWire S .zero .bot f (gate2 θ.W) 1 v u =
          ∑ h : Fin 2, S.coreOp (Matrix.single .bot .zero 1) (Matrix.single (h + f) h 1)
            (Matrix.single v u 1) := by
        rw [hCt]
        simp only [add_mul, wtRot_mul_flipWire_of_ne S .zero .bot .zero (by decide),
          pathProj_mul_flipWire_of_ne S .one .zero .bot (by decide),
          unusedProj_mul_flipWire, zero_add, add_zero, wtRot_mul_flipWire_same,
          conjTranspose_gate2_mul, Matrix.one_mul, Pi.one_apply, Matrix.mul_one]
      rw [Matrix.mul_assoc (wtCorrTarget S false θ)ᴴ, Matrix.mul_smul, hB, Matrix.mul_smul, hCW]
    | unused =>
      refine ⟨0, 0, 0, 0, ?_⟩
      rw [Matrix.mul_assoc (wtCorrTarget S false θ)ᴴ, Matrix.mul_smul, branchB2,
        unusedProj_mul_flipWire, smul_zero, Matrix.mul_zero, zero_smul]
  | bot =>
    refine ⟨0, 0, 0, 0, ?_⟩
    rw [Matrix.mul_assoc ((wtCorrTarget S false θ)ᴴ * branchB2 S θ b),
      show branchA2 S p θ .bot * S.pathProj .zero = 0 from
        TC.Sectors.pathProj_mul_pathProj_of_ne S (by decide),
      Matrix.mul_zero, zero_smul]
  | unused =>
    refine ⟨0, 0, 0, 0, ?_⟩
    rw [Matrix.mul_assoc ((wtCorrTarget S false θ)ᴴ * branchB2 S θ b),
      show branchA2 S p θ .unused * S.pathProj .zero = 0 from
        TC.Sectors.unusedProj_mul_pathProj S .zero,
      Matrix.mul_zero, zero_smul]

theorem comm_wtEnvReg_of_uSkel_diag {L k : ℕ} {mask : Fin L → Bool} {j : Fin L}
    {d : Option (Lab2 k ⊕ Lab2 k) → ℂ} (hd : ∀ c c', uSkel c = uSkel c' → d c = d c')
    {X : CMatrix (Env2 L k)} (hX : USupp mask X) :
    Commute (wtEnvReg j (Matrix.diagonal d)) X := by
  have hmulL : ∀ (κ κ' : Env2 L k), (wtEnvReg j (Matrix.diagonal d) * X) κ κ' =
      d (κ j) * X κ κ' := by
    intro κ κ'
    rw [Matrix.mul_apply, Finset.sum_eq_single κ]
    · simp [wtEnvReg_apply]
    · intro κ'' _ hne
      rw [wtEnvReg_apply]
      split_ifs with hu
      · have hj : κ j ≠ κ'' j := fun hj => hne (by
          funext i
          by_cases hi : i = j
          · subst hi; exact hj.symm
          · have := congrFun hu i; simpa [Function.update_of_ne hi] using this.symm)
        simp [Matrix.diagonal_apply_ne _ hj]
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmulR : ∀ (κ κ' : Env2 L k), (X * wtEnvReg j (Matrix.diagonal d)) κ κ' =
      X κ κ' * d (κ' j) := by
    intro κ κ'
    rw [Matrix.mul_apply, Finset.sum_eq_single κ']
    · simp [wtEnvReg_apply]
    · intro κ'' _ hne
      rw [wtEnvReg_apply]
      split_ifs with hu
      · have hj : κ'' j ≠ κ' j := fun hj => hne (by
          funext i
          by_cases hi : i = j
          · subst hi; exact hj
          · have := congrFun hu i; simpa [Function.update_of_ne hi] using this)
        simp [Matrix.diagonal_apply_ne _ hj]
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  ext κ κ'
  rw [hmulL, hmulR]
  by_cases hx : X κ κ' = 0
  · simp [hx]
  · have hp := hX.preserve κ κ' hx
    have hdeq : d (κ j) = d (κ' j) := by
      cases hm : mask j
      · exact congrArg d (hp.1 j hm)
      · exact hd _ _ (hp.2 j hm)
    rw [hdeq, mul_comm]

theorem uSkel_wtOrdPart_isSome {c c' : Option (Lab2 k ⊕ Lab2 k)} (h : uSkel c = uSkel c') :
    (wtOrdPart c).isSome = (wtOrdPart c').isSome := by
  rcases c with _ | (l | l) <;> rcases c' with _ | (l' | l')
  · rfl
  · cases l' <;> simp_all [uSkel]
  · cases l' <;> simp_all [uSkel]
  · cases l <;> simp_all [uSkel]
  · cases l <;> cases l' <;> simp_all [uSkel, wtOrdPart]
  · cases l <;> cases l' <;> simp_all [uSkel]
  · cases l <;> simp_all [uSkel]
  · cases l <;> cases l' <;> simp_all [uSkel]
  · cases l <;> cases l' <;> simp_all [uSkel, wtOrdPart]

theorem uSkel_wtMarkPart {c c' : Option (Lab2 k ⊕ Lab2 k)} (h : uSkel c = uSkel c') :
    (wtMarkPart c).map Prod.fst = (wtMarkPart c').map Prod.fst := by
  rcases c with _ | (l | l) <;> rcases c' with _ | (l' | l')
  · rfl
  · cases l' <;> simp_all [uSkel]
  · cases l' <;> simp_all [uSkel]
  · cases l <;> simp_all [uSkel]
  · cases l <;> cases l' <;> simp_all [uSkel, wtMarkPart]
  · cases l <;> cases l' <;> simp_all [uSkel]
  · cases l <;> simp_all [uSkel]
  · cases l <;> cases l' <;> simp_all [uSkel]
  · cases l <;> cases l' <;> simp_all [uSkel, wtMarkPart]

theorem comm_wtOrdProjEnv_of_uSupp {L : ℕ} {mask : Fin L → Bool} (j : Fin L)
    {X : CMatrix (Env2 L k)} (hX : USupp mask X) :
    Commute (wtOrdProjEnv j) X :=
  comm_wtEnvReg_of_uSkel_diag (fun _ _ h => by simp [uSkel_wtOrdPart_isSome h]) hX

theorem comm_wtMarkProjEnv_of_uSupp {L : ℕ} {mask : Fin L → Bool} (j : Fin L)
    {X : CMatrix (Env2 L k)} (hX : USupp mask X) :
    Commute (wtMarkProjEnv j) X :=
  comm_wtEnvReg_of_uSkel_diag (fun _ _ h => by
    have hm := uSkel_wtMarkPart h
    cases h1 : wtMarkPart _ <;> cases h2 : wtMarkPart _ <;> simp_all) hX

theorem comm_wtMarkSignEnv_of_uSupp {L : ℕ} {mask : Fin L → Bool} (j : Fin L)
    {X : CMatrix (Env2 L k)} (hX : USupp mask X) :
    Commute (wtMarkSignEnv j) X :=
  comm_wtEnvReg_of_uSkel_diag (fun _ _ h => by
    have hm := uSkel_wtMarkPart h
    cases h1 : wtMarkPart _ <;> cases h2 : wtMarkPart _ <;> simp_all) hX

theorem comm_wtEnvReg_of_mask_false {L : ℕ} {mask : Fin L → Bool} {j : Fin L}
    (hj : mask j = false) (M : CMatrix (Option (Lab2 k ⊕ Lab2 k)))
    {X : CMatrix (Env2 L k)} (hX : USupp mask X) :
    Commute (wtEnvReg j M) X := by
  show wtEnvReg j M * X = X * wtEnvReg j M
  ext κ κ'
  have hL : (wtEnvReg j M * X) κ κ' =
      ∑ c : Option (Lab2 k ⊕ Lab2 k), M (κ j) c * X (Function.update κ j c) κ' := by
    rw [Matrix.mul_apply]
    refine (Fintype.sum_of_injective (Function.update κ j) (fun a b h => by
        have := congrFun h j; simpa using this) _ _ (fun κ'' hnot => ?_) (fun c => ?_)).symm
    · have hne : Function.update κ j none ≠ Function.update κ'' j none := fun heq =>
        hnot ⟨κ'' j, by
          funext i
          by_cases hi : i = j
          · subst hi; simp
          · have := congrFun heq i; simpa [Function.update_of_ne hi] using this⟩
      simp [wtEnvReg_apply, hne]
    · simp [wtEnvReg_apply, Function.update_idem]
  have hR : (X * wtEnvReg j M) κ κ' =
      ∑ c : Option (Lab2 k ⊕ Lab2 k), X κ (Function.update κ' j c) * M c (κ' j) := by
    rw [Matrix.mul_apply]
    refine (Fintype.sum_of_injective (Function.update κ' j) (fun a b h => by
        have := congrFun h j; simpa using this) _ _ (fun κ'' hnot => ?_) (fun c => ?_)).symm
    · have hne : Function.update κ'' j none ≠ Function.update κ' j none := fun heq =>
        hnot ⟨κ'' j, by
          funext i
          by_cases hi : i = j
          · subst hi; simp
          · have := congrFun heq i; simpa [Function.update_of_ne hi] using this.symm⟩
      simp [wtEnvReg_apply, hne]
    · simp [wtEnvReg_apply, Function.update_idem]
  rw [hL, hR]
  by_cases hcond :
      (∀ i : Fin L, mask i = false → i ≠ j → κ i = κ' i) ∧
      (∀ i : Fin L, mask i = true → uSkel (κ i) = uSkel (κ' i))
  · rw [Finset.sum_eq_single (κ' j), Finset.sum_eq_single (κ j)]
    · rw [mul_comm]
      congr 1
      exact hX.dependsOnlyU (Function.update κ j (κ' j)) κ' κ (Function.update κ' j (κ j))
        (fun i hi => by
          by_cases hij : i = j
          · subst hij; simp
          · simp [Function.update_of_ne hij, hcond.1 i hi hij])
        (fun i hi => by
          have hij : i ≠ j := fun h => by subst h; simp_all
          simp [Function.update_of_ne hij, hcond.2 i hi])
    · intro c _ hc
      have hz : X κ (Function.update κ' j c) = 0 := by
        by_contra hx
        have := (hX.preserve _ _ hx).1 j hj
        simp only [Function.update_self] at this
        exact hc this.symm
      simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc
      have hz : X (Function.update κ j c) κ' = 0 := by
        by_contra hx
        have := (hX.preserve _ _ hx).1 j hj
        simp only [Function.update_self] at this
        exact hc this
      simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have h1 : ∑ c : Option (Lab2 k ⊕ Lab2 k), M (κ j) c * X (Function.update κ j c) κ' = 0 :=
      Finset.sum_eq_zero fun c _ => by
        have hz : X (Function.update κ j c) κ' = 0 := by
          by_contra hx
          have hp := hX.preserve _ _ hx
          exact hcond ⟨fun i hi hij => by simpa [Function.update_of_ne hij] using hp.1 i hi,
            fun i hi => by
              have hij : i ≠ j := fun h => by subst h; simp_all
              simpa [Function.update_of_ne hij] using hp.2 i hi⟩
        simp [hz]
    have h2 : ∑ c : Option (Lab2 k ⊕ Lab2 k), X κ (Function.update κ' j c) * M c (κ' j) = 0 :=
      Finset.sum_eq_zero fun c _ => by
        have hz : X κ (Function.update κ' j c) = 0 := by
          by_contra hx
          have hp := hX.preserve _ _ hx
          exact hcond ⟨fun i hi hij => by simpa [Function.update_of_ne hij] using hp.1 i hi,
            fun i hi => by
              have hij : i ≠ j := fun h => by subst h; simp_all
              simpa [Function.update_of_ne hij] using hp.2 i hi⟩
        simp [hz]
    rw [h1, h2]

theorem wtEnvRegs_op1_slotOut_eq_wtEnvReg {L : ℕ} (s : Fin L) (A : CMatrix (TC.Dat k)) :
    (wtEnvRegs L k).op1 (.slotOut s) A =
      wtEnvReg s ((TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.op A) := by
  ext κ' κ
  change (TC.slotOutLens s).op A κ' κ = _
  rw [TC.Lens.op_apply, wtEnvReg_apply, TC.Lens.op_apply]
  set ℓ := (TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option
  by_cases h : Function.update κ' s none = Function.update κ s none
  · rw [if_pos h]
    have hupd_iff : ∀ c, Function.update κ' s c = κ ↔ c = κ s := fun c => by
      constructor
      · intro heq; simpa using congrFun heq s
      · intro hc; funext i
        by_cases hi : i = s
        · subst hi; simpa using hc
        · have := congrFun h i; simpa [Function.update_of_ne hi] using this
    cases hg1 : ℓ.get (κ' s) with
    | none =>
      have hg1' : (TC.slotOutLens s).get κ' = none := hg1
      rw [TC.Lens.link_of_get_left_eq_none hg1', TC.Lens.link_of_get_left_eq_none hg1]
    | some v =>
      cases hg2 : ℓ.get (κ s) with
      | none =>
        have hg2' : (TC.slotOutLens s).get κ = none := hg2
        rw [TC.Lens.link_of_get_right_eq_none hg2', TC.Lens.link_of_get_right_eq_none hg2]
      | some v' =>
        have hg1' : (TC.slotOutLens s).get κ' = some v := hg1
        have hg2' : (TC.slotOutLens s).get κ = some v' := hg2
        rw [TC.Lens.link_of_get hg1' hg2', TC.Lens.link_of_get hg1 hg2]
        change (if Function.update κ' s (ℓ.set (κ' s) v') = κ then some (v, v') else none).elim 0 _ = _
        rw [if_congr (hupd_iff _) rfl rfl]
  · rw [if_neg h]
    cases hg1 : ℓ.get (κ' s) with
    | none =>
      have hg1' : (TC.slotOutLens s).get κ' = none := hg1
      rw [TC.Lens.link_of_get_left_eq_none hg1']; rfl
    | some v =>
      cases hg2 : ℓ.get (κ s) with
      | none =>
        have hg2' : (TC.slotOutLens s).get κ = none := hg2
        rw [TC.Lens.link_of_get_right_eq_none hg2']; rfl
      | some v' =>
        have hg1' : (TC.slotOutLens s).get κ' = some v := hg1
        have hg2' : (TC.slotOutLens s).get κ = some v' := hg2
        rw [TC.Lens.link_of_get hg1' hg2']
        change (if Function.update κ' s (ℓ.set (κ' s) v') = κ then some (v, v') else none).elim 0 _ = 0
        rw [if_neg]
        · rfl
        · intro heq; apply h; rw [← heq, Function.update_idem]

theorem envToRefEnv_wtEnvReg_comm_op1_slotOut {L : ℕ} {j s : Fin L} (hjs : j ≠ s)
    (M : CMatrix (Option (Lab2 k ⊕ Lab2 k))) (A : CMatrix (TC.Dat k)) :
    Commute (envToRefEnv (wtEnvReg j M)) ((wtRefEnvRegs L k).op1 (.slotOut s) A) := by
  rw [wtRefEnvRegs_op1_slotOut]
  show envToRefEnv (wtEnvReg j M) * envToRefEnv ((wtEnvRegs L k).op1 (.slotOut s) A) =
    envToRefEnv ((wtEnvRegs L k).op1 (.slotOut s) A) * envToRefEnv (wtEnvReg j M)
  rw [← envToRefEnv_mul, ← envToRefEnv_mul, wtEnvRegs_op1_slotOut_eq_wtEnvReg]
  exact congrArg envToRefEnv (wtEnvReg_commute_of_ne hjs M _).eq

theorem wtEnvReg_diag_comm_op1_slotOut {L : ℕ} (s : Fin L)
    {d : Option (Lab2 k ⊕ Lab2 k) → ℂ}
    (hd : ∀ c (v' : TC.Dat k),
      d c = d ((TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.set c v'))
    (A : CMatrix (TC.Dat k)) :
    Commute (wtEnvReg s (Matrix.diagonal d)) ((wtEnvRegs L k).op1 (.slotOut s) A) := by
  have hsingle : Matrix.diagonal d * (TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.op A =
      (TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.op A * Matrix.diagonal d := by
    ext c c'
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, TC.Lens.op_apply]
    set ℓ := (TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option
    cases hg : ℓ.get c with
    | none => rw [TC.Lens.link_of_get_left_eq_none hg]; simp
    | some v =>
      cases hg' : ℓ.get c' with
      | none => rw [TC.Lens.link_of_get_right_eq_none hg']; simp
      | some v' =>
        rw [TC.Lens.link_of_get hg hg']
        split_ifs with heq
        · rw [← heq, hd c v', mul_comm]
        · simp
  show wtEnvReg s (Matrix.diagonal d) * (wtEnvRegs L k).op1 (.slotOut s) A =
    (wtEnvRegs L k).op1 (.slotOut s) A * wtEnvReg s (Matrix.diagonal d)
  rw [wtEnvRegs_op1_slotOut_eq_wtEnvReg, ← wtEnvReg_mul, ← wtEnvReg_mul, hsingle]

theorem Jref_comm_envToRefEnv_wtEnvReg_of_gt {D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {s j : Fin P.L} (hsj : (s : ℕ) < (j : ℕ)) (r : Fin P.L → W.Sm)
    (M : CMatrix (Option (Lab2 k ⊕ Lab2 k))) :
    Commute (envToRefEnv (wtEnvReg j M)) (W.Jref s r) := by
  have hm : boxMask P s j = false := by
    simp only [boxMask, decide_eq_false_iff_not, not_and]
    intro hle; omega
  rw [W.Jref_expand]
  refine (Commute.sum_right _ _ _ fun H _ => ?_).smul_right _
  have h1 : Commute (envToRefEnv (wtEnvReg j M)) ((wtRefEnvRegs P.L k).op1 .ref (pauli H)) :=
    (wtRefEnvRegs_op1_ref_comm_envToRefEnv (pauli H) (wtEnvReg j M)).symm
  have h2 : Commute (envToRefEnv (wtEnvReg j M)) (envToRefEnv (W.Ui s r (pauli H)ᵀ)) := by
    show envToRefEnv (wtEnvReg j M) * envToRefEnv (W.Ui s r (pauli H)ᵀ) =
      envToRefEnv (W.Ui s r (pauli H)ᵀ) * envToRefEnv (wtEnvReg j M)
    rw [← envToRefEnv_mul, ← envToRefEnv_mul,
      (comm_wtEnvReg_of_mask_false hm M (W.Ui_uSupp s r (pauli H)ᵀ)).eq]
  exact h1.mul_right h2

theorem Jref_comm_envToRefEnv_wtOrdProjEnv {D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s : Fin P.L) (r : Fin P.L → W.Sm) :
    Commute (envToRefEnv (wtOrdProjEnv s)) (W.Jref s r) := by
  rw [W.Jref_expand]
  refine (Commute.sum_right _ _ _ fun H _ => ?_).smul_right _
  refine ((wtRefEnvRegs_op1_ref_comm_envToRefEnv _ _).symm).mul_right ?_
  show envToRefEnv (wtOrdProjEnv s) * envToRefEnv (W.Ui s r (pauli H)ᵀ) =
    envToRefEnv (W.Ui s r (pauli H)ᵀ) * envToRefEnv (wtOrdProjEnv s)
  rw [← envToRefEnv_mul, ← envToRefEnv_mul,
    (comm_wtOrdProjEnv_of_uSupp s (W.Ui_uSupp s r (pauli H)ᵀ)).eq]

theorem Jref_comm_envToRefEnv_wtMarkProjEnv {D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s : Fin P.L) (r : Fin P.L → W.Sm) :
    Commute (envToRefEnv (wtMarkProjEnv s)) (W.Jref s r) := by
  rw [W.Jref_expand]
  refine (Commute.sum_right _ _ _ fun H _ => ?_).smul_right _
  refine ((wtRefEnvRegs_op1_ref_comm_envToRefEnv _ _).symm).mul_right ?_
  show envToRefEnv (wtMarkProjEnv s) * envToRefEnv (W.Ui s r (pauli H)ᵀ) =
    envToRefEnv (W.Ui s r (pauli H)ᵀ) * envToRefEnv (wtMarkProjEnv s)
  rw [← envToRefEnv_mul, ← envToRefEnv_mul,
    (comm_wtMarkProjEnv_of_uSupp s (W.Ui_uSupp s r (pauli H)ᵀ)).eq]

theorem Jref_comm_envToRefEnv_wtMarkSignEnv {D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s : Fin P.L) (r : Fin P.L → W.Sm) :
    Commute (envToRefEnv (wtMarkSignEnv s)) (W.Jref s r) := by
  rw [W.Jref_expand]
  refine (Commute.sum_right _ _ _ fun H _ => ?_).smul_right _
  refine ((wtRefEnvRegs_op1_ref_comm_envToRefEnv _ _).symm).mul_right ?_
  show envToRefEnv (wtMarkSignEnv s) * envToRefEnv (W.Ui s r (pauli H)ᵀ) =
    envToRefEnv (W.Ui s r (pauli H)ᵀ) * envToRefEnv (wtMarkSignEnv s)
  rw [← envToRefEnv_mul, ← envToRefEnv_mul,
    (comm_wtMarkSignEnv_of_uSupp s (W.Ui_uSupp s r (pauli H)ᵀ)).eq]

theorem Jref_comm_op1_slotOut {D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s : Fin P.L) (r : Fin P.L → W.Sm) (A : CMatrix (TC.Dat k)) :
    Commute (W.Jref s r) ((wtRefEnvRegs P.L k).op1 (.slotOut s) A) := by
  rw [W.Jref_expand]
  refine (Commute.sum_left _ _ _ fun H _ => ?_).smul_left _
  have h1 : Commute ((wtRefEnvRegs P.L k).op1 .ref (pauli H))
      ((wtRefEnvRegs P.L k).op1 (.slotOut s) A) :=
    (wtRefEnvRegs P.L k).op1_commute (by simp) _ _
  have h2 : Commute (envToRefEnv (W.Ui s r (pauli H)ᵀ))
      ((wtRefEnvRegs P.L k).op1 (.slotOut s) A) := by
    rw [wtRefEnvRegs_op1_slotOut]
    show envToRefEnv (W.Ui s r (pauli H)ᵀ) * envToRefEnv ((wtEnvRegs P.L k).op1 (.slotOut s) A) =
      envToRefEnv ((wtEnvRegs P.L k).op1 (.slotOut s) A) * envToRefEnv (W.Ui s r (pauli H)ᵀ)
    rw [← envToRefEnv_mul, ← envToRefEnv_mul,
      ((W.Ui_uSupp s r (pauli H)ᵀ).commute_op1_slotOut s A).eq]
  exact h1.mul_left h2

theorem Jref_past {D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s : Fin P.L) {r r' : Fin P.L → W.Sm} (h : ∀ j : Fin P.L, (j : ℕ) < s → r j = r' j) :
    W.Jref s r = W.Jref s r' := by
  simp only [WeightData.Jref, W.c_past s r r' h, W.Cu_past s r r' h]

theorem sampEnvSet_mul_wtEnvReg {D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {I : Finset (Fin P.L)} {j : Fin P.L} (hj : j ∉ I) (r : Fin P.L → W.Sm) :
    W.sampEnvSet I r * wtEnvReg j (W.sampK j (r j)) = W.sampEnvSet (insert j I) r := by
  ext κ' κ
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update κ j (κ' j))]
  · simp only [WeightData.sampEnvSet, Matrix.of_apply, wtEnvReg_apply]
    have hu : Function.update (Function.update κ j (κ' j)) j none = Function.update κ j none := by
      simp [Function.update_idem]
    have hLprod : (∏ i : Fin P.L, (if i ∈ I then W.sampK i (r i) else 1) (κ' i)
        (Function.update κ j (κ' j) i)) =
      ∏ i ∈ Finset.univ.erase j, (if i ∈ I then W.sampK i (r i) else 1) (κ' i) (κ i) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i : Fin P.L => (if i ∈ I then W.sampK i (r i) else 1) (κ' i)
          (Function.update κ j (κ' j) i)) (Finset.mem_univ j)]
      rw [show (if j ∈ I then W.sampK j (r j) else 1) (κ' j) (Function.update κ j (κ' j) j) = 1
        by simp [hj, Matrix.one_apply], one_mul]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hRprod : (∏ i : Fin P.L, (if i ∈ insert j I then W.sampK i (r i) else 1) (κ' i) (κ i)) =
      W.sampK j (r j) (κ' j) (κ j) *
        ∏ i ∈ Finset.univ.erase j, (if i ∈ I then W.sampK i (r i) else 1) (κ' i) (κ i) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i : Fin P.L => (if i ∈ insert j I then W.sampK i (r i) else 1) (κ' i) (κ i))
        (Finset.mem_univ j)]
      simp only [Finset.mem_insert_self, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [Finset.ne_of_mem_erase hi]
    rw [if_pos hu, Function.update_self, hLprod, hRprod, mul_comm]
  · intro κ'' _ hne
    simp only [WeightData.sampEnvSet, Matrix.of_apply, wtEnvReg_apply]
    split_ifs with hu
    · by_cases hkj : κ'' j = κ' j
      · exfalso; apply hne; funext i
        by_cases hij : i = j
        · subst hij; simp [hkj]
        · have := congrFun hu i; simpa [Function.update_of_ne hij] using this
      · have hz : (∏ i : Fin P.L, (if i ∈ I then W.sampK i (r i) else 1) (κ' i) (κ'' i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, Matrix.one_apply_ne (Ne.symm hkj)])
        rw [hz, zero_mul]
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sampEnvSet_comm_wtEnvReg {D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {I : Finset (Fin P.L)} {j : Fin P.L} (hj : j ∉ I) (r : Fin P.L → W.Sm)
    (M : CMatrix (Option (Lab2 k ⊕ Lab2 k))) :
    Commute (W.sampEnvSet I r) (wtEnvReg j M) := by
  show W.sampEnvSet I r * wtEnvReg j M = wtEnvReg j M * W.sampEnvSet I r
  ext κ' κ
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single (Function.update κ j (κ' j)),
    Finset.sum_eq_single (Function.update κ' j (κ j))]
  · simp only [WeightData.sampEnvSet, Matrix.of_apply, wtEnvReg_apply, Function.update_idem,
      if_true, Function.update_self]
    have hLprod : (∏ i : Fin P.L, (if i ∈ I then W.sampK i (r i) else 1) (κ' i)
        (Function.update κ j (κ' j) i)) =
      ∏ i ∈ Finset.univ.erase j, (if i ∈ I then W.sampK i (r i) else 1) (κ' i) (κ i) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i : Fin P.L => (if i ∈ I then W.sampK i (r i) else 1) (κ' i)
          (Function.update κ j (κ' j) i)) (Finset.mem_univ j)]
      rw [show (if j ∈ I then W.sampK j (r j) else 1) (κ' j) (Function.update κ j (κ' j) j) = 1
        by simp [hj, Matrix.one_apply], one_mul]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hRprod : (∏ i : Fin P.L, (if i ∈ I then W.sampK i (r i) else 1)
        (Function.update κ' j (κ j) i) (κ i)) =
      ∏ i ∈ Finset.univ.erase j, (if i ∈ I then W.sampK i (r i) else 1) (κ' i) (κ i) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i : Fin P.L => (if i ∈ I then W.sampK i (r i) else 1)
          (Function.update κ' j (κ j) i) (κ i)) (Finset.mem_univ j)]
      rw [show (if j ∈ I then W.sampK j (r j) else 1) (Function.update κ' j (κ j) j) (κ j) = 1
        by simp [hj, Matrix.one_apply], one_mul]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hLprod, hRprod, mul_comm]
  · intro κ'' _ hne
    simp only [WeightData.sampEnvSet, Matrix.of_apply, wtEnvReg_apply]
    split_ifs with hu
    · by_cases hkj : κ'' j = κ j
      · exfalso; apply hne; funext i
        by_cases hij : i = j
        · subst hij; simp [hkj]
        · have := congrFun hu i; simpa [Function.update_of_ne hij] using this.symm
      · have hz : (∏ i : Fin P.L, (if i ∈ I then W.sampK i (r i) else 1) (κ'' i) (κ i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, Matrix.one_apply_ne hkj])
        rw [hz, mul_zero]
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro κ'' _ hne
    simp only [WeightData.sampEnvSet, Matrix.of_apply, wtEnvReg_apply]
    split_ifs with hu
    · by_cases hkj : κ'' j = κ' j
      · exfalso; apply hne; funext i
        by_cases hij : i = j
        · subst hij; simp [hkj]
        · have := congrFun hu i; simpa [Function.update_of_ne hij] using this
      · have hz : (∏ i : Fin P.L, (if i ∈ I then W.sampK i (r i) else 1) (κ' i) (κ'' i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, Matrix.one_apply_ne (Ne.symm hkj)])
        rw [hz, zero_mul]
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sampEnvSet_congr_eq {D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {I : Finset (Fin P.L)} {r r' : Fin P.L → W.Sm} (h : ∀ j ∈ I, r j = r' j) :
    W.sampEnvSet I r = W.sampEnvSet I r' := by
  ext κ' κ
  simp only [WeightData.sampEnvSet, Matrix.of_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ I
  · simp [hj, h j hj]
  · simp [hj]

theorem wtEnvReg_smul {L : ℕ} (j : Fin L) (z : ℂ) (M : CMatrix (Option (Lab2 k ⊕ Lab2 k))) :
    wtEnvReg j (z • M) = z • wtEnvReg j M := by
  ext κ' κ
  simp only [wtEnvReg_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem compressOut_sum {D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {ι : Type*} (s : Finset ι)
    (X : ι → (Fin P.L → W.Sm) → CMatrix (OmegaOut2 P k)) :
    W.compressOut (fun r => ∑ i ∈ s, X i r) = ∑ i ∈ s, W.compressOut (X i) := by
  simp only [WeightData.compressOut, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

theorem wtOutRegs_op1_out_comm_sampOut {D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (A : CMatrix (TC.Dat k)) (r : Fin P.L → W.Sm) :
    Commute ((wtOutRegs P S).op1 .out A) (W.sampOut r) :=
  wtOutRegs_op1_out_comm_lift P S A (W.sampRefEnv r)

theorem wtOutRegs_op1_out_comm_sampOut_adj {D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (A : CMatrix (TC.Dat k)) (r : Fin P.L → W.Sm) :
    Commute ((wtOutRegs P S).op1 .out A) (W.sampOut r)ᴴ := by
  rw [WeightData.sampOut, lift_conjTranspose]
  exact wtOutRegs_op1_out_comm_lift P S A (W.sampRefEnv r)ᴴ

theorem suppLT_envToRefEnv_sampEnvSet {D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {t : ℕ} {I : Finset (Fin P.L)} (hI : ∀ j ∈ I, (j : ℕ) < t) (r : Fin P.L → W.Sm) :
    SuppLT t (envToRefEnv (W.sampEnvSet I r)) := by
  intro r₁ r₂ κ₁ κ₂
  simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  by_cases hrr : r₁ = r₂
  · subst hrr
    simp only [↓reduceIte]
    by_cases htail : ∀ j : Fin P.L, t ≤ (j : ℕ) → κ₁ j = κ₂ j
    · rw [if_pos htail, WeightData.sampEnvSet, Matrix.of_apply, Matrix.of_apply]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hlt : (j : ℕ) < t
      · simp only [cutEnv_apply, if_pos hlt]
      · have hjnot : j ∉ I := fun hj => hlt (hI j hj)
        simp only [hjnot, ↓reduceIte, cutEnv_apply, if_neg hlt, Matrix.one_apply,
          htail j (not_lt.mp hlt)]
    · rw [if_neg htail, WeightData.sampEnvSet, Matrix.of_apply]
      push Not at htail
      obtain ⟨j, hge, hne⟩ := htail
      have hjnot : j ∉ I := fun hj => by have := hI j hj; omega
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjnot, Matrix.one_apply_ne hne])
  · simp [hrr]

theorem Jref_apply_slot_eq_of_uVal {D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s : Fin P.L) (r : Fin P.L → W.Sm) (r₁ r₂ : Ref k) (κ₁ κ₂ : Env2 P.L k)
    {l₁ l₂ l₁' l₂' : Lab2 k}
    (hs : uSkel (some (Sum.inl l₁)) = uSkel (some (Sum.inl l₂)))
    (hs' : uSkel (some (Sum.inl l₁')) = uSkel (some (Sum.inl l₂')))
    (hv1 : uVal (some (Sum.inl l₁)) = uVal (some (Sum.inl l₁')))
    (hv2 : uVal (some (Sum.inl l₂)) = uVal (some (Sum.inl l₂'))) :
    W.Jref s r (r₁, Function.update κ₁ s (some (Sum.inl l₁)))
        (r₂, Function.update κ₂ s (some (Sum.inl l₂))) =
      W.Jref s r (r₁, Function.update κ₁ s (some (Sum.inl l₁')))
        (r₂, Function.update κ₂ s (some (Sum.inl l₂'))) := by
  rw [W.Jref_expand]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [wtRefEnvRegs, TC.Regs.refEnv_op1_ref, envToRefEnv]
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Fintype.sum_prod_type (α₁ := Ref k), Fintype.sum_prod_type (α₁ := Ref k)]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [Finset.sum_eq_single (Function.update κ₁ s (some (Sum.inl l₁))),
    Finset.sum_eq_single (Function.update κ₁ s (some (Sum.inl l₁')))]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
    by_cases hr : r' = r₂
    · subst hr
      simp only [Matrix.one_apply_eq, one_mul]
      congr 1
      by_cases hcond :
          (∀ j : Fin P.L, boxMask P s j = false →
            Function.update κ₁ s (some (Sum.inl l₁)) j =
              Function.update κ₂ s (some (Sum.inl l₂)) j) ∧
          (∀ j : Fin P.L, boxMask P s j = true → j ≠ s →
            uSkel (Function.update κ₁ s (some (Sum.inl l₁)) j) =
              uSkel (Function.update κ₂ s (some (Sum.inl l₂)) j))
      · exact (W.Ui_uSupp s r (pauli H)ᵀ).dependsOnlyU _ _ _ _
          (fun j hj => by
            have hjs : j ≠ s := fun h => by subst h; simp [boxMask] at hj
            have := hcond.1 j hj
            simp only [Function.update_of_ne hjs] at this ⊢
            exact ⟨this, this⟩)
          (fun j hj => by
            by_cases hjs : j = s
            · subst hjs
              simp only [Function.update_self]
              exact ⟨hs, hs', hv1, hv2⟩
            · have := hcond.2 j hj hjs
              simp only [Function.update_of_ne hjs] at this ⊢
              exact ⟨this, this, trivial, trivial⟩)
      · have hz1 : W.Ui s r (pauli H)ᵀ (Function.update κ₁ s (some (Sum.inl l₁)))
            (Function.update κ₂ s (some (Sum.inl l₂))) = 0 := by
          by_contra hx
          have hp := (W.Ui_uSupp s r (pauli H)ᵀ).preserve _ _ hx
          exact hcond ⟨hp.1, fun j hj _ => hp.2 j hj⟩
        have hz2 : W.Ui s r (pauli H)ᵀ (Function.update κ₁ s (some (Sum.inl l₁')))
            (Function.update κ₂ s (some (Sum.inl l₂'))) = 0 := by
          by_contra hx
          have hp := (W.Ui_uSupp s r (pauli H)ᵀ).preserve _ _ hx
          apply hcond
          refine ⟨fun j hj => ?_, fun j hj hjs => ?_⟩
          · have hjs : j ≠ s := fun h => by subst h; simp [boxMask] at hj
            simpa [Function.update_of_ne hjs] using hp.1 j hj
          · simpa [Function.update_of_ne hjs] using hp.2 j hj
        rw [hz1, hz2]
    · simp [Matrix.one_apply_ne hr]
  · intro κ' _ hne; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hne)]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro κ' _ hne; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hne)]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem Jref_apply_slot_zero_of_uSkel_ne {D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s : Fin P.L) (r : Fin P.L → W.Sm) (r₁ r₂ : Ref k) (κ₁ κ₂ : Env2 P.L k)
    {l₁ l₂ : Lab2 k} (hne : uSkel (some (Sum.inl l₁)) ≠ uSkel (some (Sum.inl l₂))) :
    W.Jref s r (r₁, Function.update κ₁ s (some (Sum.inl l₁)))
      (r₂, Function.update κ₂ s (some (Sum.inl l₂))) = 0 := by
  rw [W.Jref_expand]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  suffices h : ∀ H ∈ Finset.univ.erase (0 : PIdx k),
      ((wtRefEnvRegs P.L k).op1 .ref (pauli H) * envToRefEnv (W.Ui s r (pauli H)ᵀ))
        (r₁, Function.update κ₁ s (some (Sum.inl l₁)))
        (r₂, Function.update κ₂ s (some (Sum.inl l₂))) = 0 by
    rw [Finset.sum_eq_zero h, mul_zero]
  intro H _
  rw [wtRefEnvRegs, TC.Regs.refEnv_op1_ref, envToRefEnv, Matrix.mul_apply,
    Fintype.sum_prod_type (α₁ := Ref k)]
  refine Finset.sum_eq_zero fun r' _ => ?_
  rw [Finset.sum_eq_single (Function.update κ₁ s (some (Sum.inl l₁)))]
  · have hzero : W.Ui s r (pauli H)ᵀ (Function.update κ₁ s (some (Sum.inl l₁)))
        (Function.update κ₂ s (some (Sum.inl l₂))) = 0 := by
      by_contra hx
      have hs : boxMask P s s = true := by simp [boxMask]
      have hp := (W.Ui_uSupp s r (pauli H)ᵀ).preserve _ _ hx
      have := hp.2 s hs
      simp only [Function.update_self] at this
      exact hne this
    simp [Matrix.kroneckerMap_apply, hzero]
  · intro κ' _ hne'; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hne')]
  · intro h; exact absurd (Finset.mem_univ _) h

end LCPhaseAAux

/-- `wtCorr S false θ` is unitary (LC D7). -/
theorem phaseCorr_mem_unitaryGroup (S : TC.Sectors k D) (θ : Theta2 k) :
    wtCorr S false θ ∈ Matrix.unitaryGroup ((Fin 2 × Fin D) × Ref k) ℂ := by
  have htarget : wtCorrTarget S false θ ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hrest : (1 : CMatrix (Fin D)) - S.pathProj .zero - S.pathProj .bot =
        S.pathProj .one + S.unusedProj := by
      rw [← S.pathProj_three_add_unusedProj]; abel
    have hT : wtCorrTarget S false θ =
        wtRot S .zero (gate2 θ.V) + wtRot S .bot (gate2 θ.W) +
          S.pathProj .one + S.unusedProj := by
      simp only [wtCorrTarget, hrest, add_assoc]
    rw [hT]
    simp only [Matrix.conjTranspose_add, LCPhaseAAux.conjTranspose_wtRot,
      TC.Sectors.conjTranspose_pathProj, TC.Sectors.conjTranspose_unusedProj,
      add_mul, mul_add, LCPhaseAAux.wtRot_mul_wtRot,
      LCPhaseAAux.wtRot_mul_wtRot_of_ne S (show TC.Path.zero ≠ .bot by decide),
      LCPhaseAAux.wtRot_mul_wtRot_of_ne S (show TC.Path.bot ≠ .zero by decide),
      LCPhaseAAux.wtRot_mul_pathProj_of_ne S (show TC.Path.zero ≠ .one by decide),
      LCPhaseAAux.wtRot_mul_pathProj_of_ne S (show TC.Path.bot ≠ .one by decide),
      LCPhaseAAux.pathProj_mul_wtRot_of_ne S (show TC.Path.one ≠ .zero by decide),
      LCPhaseAAux.pathProj_mul_wtRot_of_ne S (show TC.Path.one ≠ .bot by decide),
      LCPhaseAAux.wtRot_mul_unusedProj, LCPhaseAAux.unusedProj_mul_wtRot,
      TC.Sectors.pathProj_mul_pathProj_self, TC.Sectors.pathProj_mul_unusedProj,
      TC.Sectors.unusedProj_mul_pathProj, TC.Sectors.unusedProj_mul_unusedProj,
      conjTranspose_gate2_mul, LCPhaseAAux.wtRot_one, add_zero, zero_add]
    rw [← S.pathProj_three_add_unusedProj]; abel
  have h1 := Matrix.mem_unitaryGroup_iff'.mp htarget
  rw [Matrix.star_eq_conjTranspose] at h1
  have hout : (wtCorrOut S false θ)ᴴ * wtCorrOut S false θ = 1 := by
    rw [wtCorrOut, LCPhaseAAux.wtAtCtrl_conjTranspose, LCPhaseAAux.wtAtCtrl_mul, h1,
      LCPhaseAAux.wtAtCtrl_one]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, wtCorr,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hout,
    Matrix.one_mul, Matrix.one_kronecker_one]

theorem continuous_phaseCorr (S : TC.Sectors k D) : Continuous (wtCorr S false) := by
  have hgate : ∀ (f : Theta2 k → Pair (Bits k)) (h : Fin 2), Continuous f →
      Continuous (fun θ => gate2 (f θ) h) := fun f h hf =>
    continuous_subtype_val.comp ((continuous_pair_get h).comp hf)
  have hrot : ∀ (x : TC.Path) (f : Theta2 k → Pair (Bits k)), Continuous f →
      Continuous (fun θ => wtRot S x (gate2 (f θ))) := fun x f hf => by
    unfold wtRot
    exact continuous_finsetSum _ fun h _ => LCPhaseAAux.continuous_coreOp S _ _ (hgate f h hf)
  have htarget : Continuous (wtCorrTarget S false) :=
    ((hrot .zero (fun θ => θ.V) (continuous_fst.comp continuous_snd)).add
      (hrot .bot (fun θ => θ.W) (continuous_snd.comp continuous_snd))).add continuous_const
  have hout : Continuous (wtCorrOut S false) :=
    (continuous_matrix fun i j => by
      simp only [Matrix.kroneckerMap_apply]
      exact continuous_const.mul (htarget.matrix_elem i.2 j.2)).add continuous_const
  exact continuous_matrix fun i j => by
    simp only [wtCorr, Matrix.kroneckerMap_apply]
    exact (hout.matrix_elem i.1 j.1).mul continuous_const

/-- **Derivative of `wtCorr S false` along `wFlow2 L`** (LC D9, C42.1):
`∂_{W, L} C_first = C_first (i Z_h K_L)` at `t = 0`, entrywise. -/
theorem hasDerivAt_phaseCorr_wFlow2 (S : TC.Sectors k D) (L : PIdx k) (θ : Theta2 k)
    (i j : (Fin 2 × Fin D) × Ref k) :
    HasDerivAt (fun t : ℝ => wtCorr S false (wFlow2 L t θ) i j)
      ((wtCorr S false θ * (Complex.I • (outZh S * phaseGen S L))) i j) 0 := by
  have heq : (fun t : ℝ => wtCorr S false (wFlow2 L t θ) i j) =
      fun t : ℝ => (wtCorr S false θ *
        ((wtAtCtrl 0
            (wtRot S .bot (fun h => pexp (pauli L) (flowSign h * t)) +
              (1 - S.pathProj .bot)) : CMatrix (Fin 2 × Fin D)) ⊗ₖ
          (1 : CMatrix (Ref k)))) i j := by
    funext t
    exact congrFun (congrFun (LCPhaseAAux.wtCorr_false_wFlow2 S L t θ) i) j
  have hgen : Complex.I • (outZh S * phaseGen S L) =
      (((Matrix.single (0 : Fin 2) 0 (1 : ℂ)) ⊗ₖ
        wtRot S .bot (fun h => (Complex.I * (flowSign h : ℂ)) • pauli L)) ⊗ₖ
        (1 : CMatrix (Ref k))) := by
    have hphase : phaseGen S L =
        ((Matrix.single (0 : Fin 2) 0 1 : CMatrix (Fin 2)) ⊗ₖ
          wtRot S .bot (fun _ => pauli L)) ⊗ₖ (1 : CMatrix (Ref k)) := by
      simp only [phaseGen, wtRot, Fin.sum_univ_two, ← TC.Sectors.coreOp_add_mid,
        LCPhaseAAux.single_zero_add_single_one]
    simp only [outZh, hphase, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      LCPhaseAAux.Zh_mul_wtRot]
    rw [← Matrix.smul_kronecker, ← Matrix.kronecker_smul]
    congr 2
    simp only [wtRot, Finset.smul_sum, TC.Sectors.coreOp_smul_right, smul_smul]
  rw [heq, hgen]
  have hrot_d : ∀ a b : Fin D,
      HasDerivAt
        (fun t : ℝ => (wtRot S .bot (fun h => pexp (pauli L) (flowSign h * t)) +
          (1 - S.pathProj .bot)) a b)
        (wtRot S .bot (fun h => (Complex.I * (flowSign h : ℂ)) • pauli L) a b) 0 := by
    intro a b
    simp only [Matrix.add_apply, wtRot, Matrix.sum_apply]
    refine (HasDerivAt.fun_sum fun h _ => ?_).add_const _
    refine LCPhaseAAux.hasDerivAt_coreOp_right S _ _
      (fun t => pexp (pauli L) (flowSign h * t))
      ((Complex.I * (flowSign h : ℂ)) • pauli L) 0 (fun u v => ?_) a b
    have h0 : HasDerivAt (fun t : ℝ => pexp (pauli L) t u v)
        ((Complex.I • pauli L) u v) (flowSign h * 0) := by
      simpa only [mul_zero] using hasDerivAt_pexp_apply_zero (pauli L) u v
    have hd := h0.scomp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_mul (flowSign h))
    refine hd.congr_deriv ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  have hctrl_d : ∀ a b : Fin 2 × Fin D,
      HasDerivAt
        (fun t : ℝ => wtAtCtrl 0
          (wtRot S .bot (fun h => pexp (pauli L) (flowSign h * t)) +
            (1 - S.pathProj .bot)) a b)
        (((Matrix.single (0 : Fin 2) 0 (1 : ℂ)) ⊗ₖ
          wtRot S .bot (fun h => (Complex.I * (flowSign h : ℂ)) • pauli L)) a b) 0 := by
    intro a b
    simp only [wtAtCtrl, Matrix.add_apply, Matrix.kroneckerMap_apply]
    exact (((hrot_d a.2 b.2).const_mul _).add_const _).congr_deriv (by simp)
  exact LCPhaseAAux.hasDerivAt_matrix_mul_const_left (wtCorr S false θ) _ _ 0
    (LCPhaseAAux.hasDerivAt_kronecker_const_right _ _ _ 0 hctrl_d) i j

/-- **C7 input for order `first` at `τ = 0`**: the ideal corrected output has no `-1` component
of `X_h X_{h'}`. -/
theorem phaseCorr_ideal_parity (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (θ : Theta2 k) :
    (wtCorr S false θ * ((2⁻¹ : ℂ) • (1 - parityX S)) * (wtCorr S false θ)ᴴ *
      idealOut (boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) 0 0 θ)
        (boxB2_iso S θ) (basisInput S false)).trace = 0 := by
  rw [ideal_expect (boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) 0 0 θ)
    (boxB2_iso S θ) (basisInput S false)]
  refine Finset.sum_eq_zero fun ab _ => ?_
  set w := idealBranch (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) ab
  set u := (wtCorr S false θ)ᴴ *ᵥ w
  have heq : star w ⬝ᵥ
      ((wtCorr S false θ * ((2⁻¹ : ℂ) • (1 - parityX S)) * (wtCorr S false θ)ᴴ) *ᵥ w) =
      (2⁻¹ : ℂ) * (star u ⬝ᵥ ((1 - parityX S) *ᵥ u)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    calc star w ⬝ᵥ ((wtCorr S false θ * (1 - parityX S) * (wtCorr S false θ)ᴴ) *ᵥ w)
        = star w ⬝ᵥ (wtCorr S false θ *ᵥ ((1 - parityX S) *ᵥ u)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = star ((wtCorr S false θ)ᴴ *ᵥ w) ⬝ᵥ ((1 - parityX S) *ᵥ u) := by
          have h := (Matrix.star_mulVec (wtCorr S false θ)ᴴ w).symm
          rw [Matrix.conjTranspose_conjTranspose] at h
          rw [Matrix.dotProduct_mulVec, h]
  rw [heq]
  suffices hfix : parityX S *ᵥ u = u by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self, dotProduct_zero, mul_zero]
  obtain ⟨c, P, e, A, hmat⟩ := LCPhaseAAux.wtCorr_adj_mul_branch S p θ ab.1 ab.2
  have hu : u = c • (((Matrix.single (0 : Fin 2) 0 1 : CMatrix (Fin 2)) ⊗ₖ
      ∑ h : Fin 2, S.coreOp P (Matrix.single (h + e) h 1) A) ⊗ₖ (1 : CMatrix (Ref k))) *ᵥ
        basisInput S false := by
    have hK_eq : (wtCorrOut S false θ)ᴴ *
        switchKrausFull (TC.krausOf (boxA2 S p 0 0 0 θ) ab.1) (TC.krausOf (boxB2 S θ) ab.2) *
          ((Matrix.single (0 : Fin 2) 0 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) =
        c • ((Matrix.single (0 : Fin 2) 0 1 : CMatrix (Fin 2)) ⊗ₖ
          ∑ h : Fin 2, S.coreOp P (Matrix.single (h + e) h 1) A) := by
      have hsw : switchKrausFull (TC.krausOf (boxA2 S p 0 0 0 θ) ab.1)
            (TC.krausOf (boxB2 S θ) ab.2) *
            ((Matrix.single (0 : Fin 2) 0 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) =
          (Matrix.single (0 : Fin 2) 0 1 : CMatrix (Fin 2)) ⊗ₖ
            (branchB2 S θ ab.2 * branchA2 S p θ ab.1 * S.pathProj .zero) := by
        ext ⟨C₁, x₁⟩ ⟨C₂, x₂⟩
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, switchKrausFull, Matrix.of_apply,
          Matrix.kroneckerMap_apply, Matrix.single_apply, ite_mul, zero_mul, mul_ite, mul_zero]
        rw [Finset.sum_eq_single C₁]
        · rw [krausOf_boxA2, krausOf_boxB2]
          have hA0 : ∑ b, biasOp 0 0 0 ab.1 b • branchA2 S p θ b = branchA2 S p θ ab.1 := by
            simp [biasOp_zero, Matrix.one_apply, ite_smul]
          rw [hA0]
          fin_cases C₁ <;> fin_cases C₂ <;> simp
        · intro C' _ hC'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hC']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hord : orderCtrl false = 0 := rfl
      have hzero_ctrl : ((1 : CMatrix (Fin 2)) - Matrix.single (0 : Fin 2) 0 1) *
          Matrix.single (0 : Fin 2) 0 1 = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.single_mul_single_same, mul_one, sub_self]
      rw [Matrix.mul_assoc, hsw, wtCorrOut, hord, LCPhaseAAux.wtAtCtrl_conjTranspose,
        wtAtCtrl, add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.single_mul_single_same, mul_one, hzero_ctrl,
        Matrix.zero_kronecker, add_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmat,
        Matrix.kronecker_smul]
    have hproj : (((Matrix.single (0 : Fin 2) 0 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) ⊗ₖ
        (1 : CMatrix (Ref k))) *ᵥ basisInput S false = basisInput S false := by
      ext ⟨⟨C, x⟩, c₀, r⟩
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type (α₁ := Fin 2 × Fin D)]
      simp_rw [Fintype.sum_prod_type (α₁ := Fin 2)]
      rw [Finset.sum_eq_single C]
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply, ite_mul,
          zero_mul, one_mul]
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single c₀]
          · rw [Finset.sum_eq_single r]
            · by_cases hC : C = 0
              · subst hC
                simp only [and_self, ↓reduceIte, mul_one]
                rw [show basisInput S false ((0, x), c₀, r) =
                    if c₀ = 0 then targetVec S (x, r) else 0 from by
                  simp [basisInput, orderCtrl]]
                by_cases hc₀ : c₀ = 0
                · subst hc₀
                  simp only [↓reduceIte, targetVec_apply]
                  split_ifs with hx
                  · subst hx
                    simp [TC.Sectors.pathProj, TC.Sectors.coreOp_apply_lvl_lvl]
                  · simp
                · simp [hc₀]
              · simp [hC, basisInput, orderCtrl]
            · intro r' _ hr'; simp [Ne.symm hr']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro c' _ hc'; exact Finset.sum_eq_zero fun r' _ => by simp [Ne.symm hc']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x' _ hx'
          refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun r' _ => ?_
          by_cases hc' : c₀ = c'
          · subst hc'
            by_cases hr' : r = r'
            · subst hr'
              by_cases hC : C = 0
              · subst hC
                simp only [and_self, ↓reduceIte, mul_one]
                rw [show basisInput S false ((0, x'), c₀, r) =
                    if c₀ = 0 then targetVec S (x', r) else 0 from by
                  simp [basisInput, orderCtrl]]
                by_cases hc₀ : c₀ = 0
                · subst hc₀
                  simp only [↓reduceIte, targetVec_apply]
                  split_ifs with hx'0
                  · subst hx'0
                    rcases S.lvl_or_unusedLvl x with ⟨px, hpx, ux, rfl⟩ | ⟨a, rfl⟩
                    · have hne : ¬(px = .zero ∧ hpx = r.2 ∧ ux = r.1) := fun ⟨h1, h2, h3⟩ =>
                        hx' (by rw [h1, h2, h3])
                      simp only [TC.Sectors.pathProj, TC.Sectors.coreOp_apply_lvl_lvl,
                        Matrix.one_apply, Matrix.single_apply, zero_mul, ite_mul]
                      split_ifs <;> simp_all
                    · simp [TC.Sectors.pathProj, TC.Sectors.coreOp_apply_unusedLvl_left]
                  · simp
                · simp [hc₀]
              · simp [Ne.symm hC]
            · simp [hr']
          · simp [hc']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro C' _ hC'
        exact Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun c' _ =>
          Finset.sum_eq_zero fun r' _ => by
            simp only [Matrix.kroneckerMap_apply, Matrix.single_apply]
            split_ifs with h1
            · exact absurd (h1.2.symm.trans h1.1) hC'
            · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp only [u, w, idealBranch]
    rw [Matrix.mulVec_mulVec, ← hproj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, wtCorr,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
      hK_eq, Matrix.smul_kronecker, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, hproj]
  rw [hu, Matrix.mulVec_smul, LCPhaseAAux.parityX_fix_flipCore_vec S P e A]

theorem continuous_phase_dVA_w (S : TC.Sectors k D) (p : ℝ) (L : PIdx k) :
    Continuous (dVA_w S p L) := by
  have hW : ∀ h, Continuous fun θ : Theta2 k => gate2 θ.W h := fun h =>
    continuous_subtype_val.comp ((continuous_pair_get h).comp (continuous_snd.comp continuous_snd))
  have hgen : Continuous fun θ : Theta2 k => rotGen S .bot (gate2 θ.W) (pauli L) :=
    continuous_finsetSum _ fun h _ => continuous_const.smul
      (LCPhaseAAux.continuous_coreOp S _ _
        (((hW h).mul continuous_const).mul (LCPhaseAAux.continuous_mat_conjTranspose (hW h))))
  have hkron : Continuous fun θ : Theta2 k => rotGen S .bot (gate2 θ.W) (pauli L) ⊗ₖ markProj k :=
    continuous_matrix fun i j => by
      simp only [Matrix.kroneckerMap_apply]
      exact (hgen.matrix_elem i.1 j.1).mul continuous_const
  exact hkron.matrix_mul (continuous_boxA2 S p 0 0 0)

/-- Derivative of `boxA2 S p 0 0 0` along `wFlow2 L` at `t = 0` is `dVA_w S p L`. -/
theorem hasDerivAt_boxA2_wFlow2_zero (S : TC.Sectors k D) (p : ℝ) (L : PIdx k) (θ : Theta2 k)
    (x : Fin D × Lab2 k) (y : Fin D) :
    HasDerivAt (fun t : ℝ => boxA2 S p 0 0 0 (wFlow2 L t θ) x y) (dVA_w S p L θ x y) 0 := by
  have h := hasDerivAt_boxA2_wFlow2 S p 0 0 0 L θ 0 x y
  simpa only [wFlow2_zero, id_eq] using h

/-- Derivative of `boxB2 S` along `wFlow2 L` at `t = 0` is `0`. -/
theorem hasDerivAt_boxB2_wFlow2_zero (S : TC.Sectors k D) (L : PIdx k) (θ : Theta2 k)
    (x : Fin D × Lab2 k) (y : Fin D) :
    HasDerivAt (fun t : ℝ => boxB2 S (wFlow2 L t θ) x y)
      ((0 : Matrix (Fin D × Lab2 k) (Fin D) ℂ) x y) 0 := by
  simpa [boxB2_wFlow2] using hasDerivAt_const (0 : ℝ) (boxB2 S θ x y)

end CorrAndDeriv

/-! ### Structural properties of `W.BW` and `W.BL` -/

section BWProps

variable {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}

/-- The slots strictly before `s`. -/
def phaseSlotsLT (L : ℕ) (s : Fin L) : Finset (Fin L) :=
  Finset.univ.filter fun j : Fin L => (j : ℕ) < s

namespace LCPhaseAAux

theorem suppLE_envToRefEnv_wtEnvReg {L k : ℕ} (s : Fin L)
    (M : CMatrix (Option (Lab2 k ⊕ Lab2 k))) :
    SuppLE (s : ℕ) (envToRefEnv (wtEnvReg s M)) := by
  intro r r' κ κ'
  have hcut : ∀ (κ₀ : Env2 L k), cutEnv ((s : ℕ) + 1) κ₀ s = κ₀ s := fun κ₀ => by
    simp [cutEnv_apply]
  have hupd : ∀ (κ₀ κ₁ : Env2 L k), (∀ j : Fin L, (s : ℕ) + 1 ≤ j → κ₀ j = κ₁ j) →
      (Function.update κ₀ s none = Function.update κ₁ s none ↔
        Function.update (cutEnv ((s : ℕ) + 1) κ₀) s none =
          Function.update (cutEnv ((s : ℕ) + 1) κ₁) s none) := by
    intro κ₀ κ₁ hge
    constructor
    · intro h
      funext j
      by_cases hjs : j = s
      · subst hjs; simp
      · simp only [Function.update_of_ne hjs, cutEnv_apply]
        split_ifs
        · have hj := congrFun h j
          simpa [Function.update_of_ne hjs] using hj
        · rfl
    · intro h
      funext j
      by_cases hjs : j = s
      · subst hjs; simp
      · simp only [Function.update_of_ne hjs]
        by_cases hlt : (j : ℕ) < (s : ℕ) + 1
        · have hj := congrFun h j
          simpa [Function.update_of_ne hjs, cutEnv_apply, hlt] using hj
        · exact hge j (Nat.le_of_not_lt hlt)
  simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, wtEnvReg_apply]
  by_cases hge : ∀ j : Fin L, (s : ℕ) + 1 ≤ (j : ℕ) → κ j = κ' j
  · rw [if_pos hge, hcut κ, hcut κ']
    exact congrArg _ (if_congr (hupd κ κ' hge) rfl rfl)
  · rw [if_neg hge]
    have hne : Function.update κ s none ≠ Function.update κ' s none := by
      intro heq
      apply hge
      intro j hj
      have hjs : j ≠ s := fun h => by subst h; omega
      have := congrFun heq j
      simpa [Function.update_of_ne hjs] using this
    simp [hne]

theorem suppLE_Jref (W : WeightData S p P) (s : Fin P.L) (r : Fin P.L → W.Sm) :
    SuppLE (s : ℕ) (W.Jref s r) := by
  rw [W.Jref_expand]
  refine SuppLT.smul (SuppLT.sum _ fun H _ => ?_) _
  have h1 : SuppLE (s : ℕ) ((wtRefEnvRegs P.L k).op1 .ref (pauli H)) := by
    rw [wtRefEnvRegs, TC.Regs.refEnv_op1_ref]
    exact (suppLT_zero_kron_one P _).mono (Nat.zero_le _)
  have h2 : SuppLE (s : ℕ) (envToRefEnv (W.Ui s r (pauli H)ᵀ)) :=
    (W.Ui_uSupp s r (pauli H)ᵀ).suppLE_envToRefEnv fun j hj => by
      simp only [boxMask, decide_eq_false_iff_not, not_and]
      intro hle
      omega
  exact h1.mul h2

theorem indepH'_wtRefEnvRegs_op1_ref {L k : ℕ} (A : CMatrix (TC.Dat k)) :
    IndepH' ((wtRefEnvRegs L k).op1 .ref A) := by
  rw [wtRefEnvRegs, TC.Regs.refEnv_op1_ref, wtRefDataLens, TC.Lens.op_snd, TC.Lens.op_fst,
    TC.Lens.op_whole]
  exact indepH'_kron 1 A 1

theorem indepH'_Jref (W : WeightData S p P) (s : Fin P.L) (r : Fin P.L → W.Sm) :
    IndepH' (W.Jref s r) := by
  rw [W.Jref_expand]
  exact (IndepH'.sum _ fun H _ =>
    (indepH'_wtRefEnvRegs_op1_ref (pauli H)).mul (indepH'_envToRefEnv _)).smul _

end LCPhaseAAux

/-- **Sample cancellation in `W.BW L s`**: at any `A`-slot `s`, the sample measurements at slots
`j ≥ s` cancel out (for `j > s` by predictability and `sampK_complete`, and at `j = s` because
marks are fixed by `sampK s tails` and annihilated by `sampK s x` for `x ≠ tails`). -/
theorem phase_BW_eq_compressRefEnvSet_slotsLT (W : WeightData S p P) (L : PIdx k) {s : Fin P.L}
    (hs : P.pattern s = false) :
    W.BW L s = W.compressRefEnvSet (phaseSlotsLT P.L s) fun r =>
      (4 ^ k : ℂ)⁻¹ • (envToRefEnv (wtMarkSignEnv s) * W.Jref s r *
        (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ) := by
  let X : (Fin P.L → W.Sm) → CMatrix (RefEnv2 P.L k) := fun r =>
    (4 ^ k : ℂ)⁻¹ • (envToRefEnv (wtMarkSignEnv s) * W.Jref s r *
      (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ)
  have h1 : W.BW L s = W.compressRefEnv X := by
    simp [WeightData.BW, hs, X]
  rw [h1, W.compressRefEnv_eq_set_univ]
  have h2 : W.compressRefEnvSet Finset.univ X = W.compressRefEnvSet (slotsLE P.L s) X := by
    refine W.compressRefEnvSet_eq_of_subset (Finset.subset_univ _) X ?_ ?_
    · intro r r' hI _
      have hlt : ∀ j : Fin P.L, (j : ℕ) < s → r j = r' j := fun j hj =>
        hI j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.le⟩)
      simp only [X, LCPhaseAAux.Jref_past W s hlt]
    · intro r j _ hjnot M
      have hsj : (s : ℕ) < (j : ℕ) := by
        simp only [slotsLE, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hjnot
        exact hjnot
      have hjs : j ≠ s := fun h => by subst h; omega
      have hc1 : Commute (envToRefEnv (wtEnvReg j M)) (envToRefEnv (wtMarkSignEnv s)) := by
        show envToRefEnv (wtEnvReg j M) * envToRefEnv (wtMarkSignEnv s) =
          envToRefEnv (wtMarkSignEnv s) * envToRefEnv (wtEnvReg j M)
        rw [← envToRefEnv_mul, ← envToRefEnv_mul, wtMarkSignEnv,
          (wtEnvReg_commute_of_ne hjs M (wtMarkSignReg k)).eq]
      have hc2 : Commute (envToRefEnv (wtEnvReg j M)) (W.Jref s r) :=
        LCPhaseAAux.Jref_comm_envToRefEnv_wtEnvReg_of_gt W hsj r M
      have hc3 : Commute (envToRefEnv (wtEnvReg j M))
          ((wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ) :=
        LCPhaseAAux.envToRefEnv_wtEnvReg_comm_op1_slotOut hjs M (pauli L)ᵀ
      exact ((hc1.mul_right hc2).mul_right hc3).smul_right _
  rw [h2]
  have hs_not : s ∉ phaseSlotsLT P.L s := by simp [phaseSlotsLT]
  have hsets : slotsLE P.L s = insert s (phaseSlotsLT P.L s) := by
    ext j
    simp only [slotsLE, phaseSlotsLT, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hsets]
  let F (S' : Finset (Fin P.L)) : Finset (Fin P.L → W.Sm) :=
    Finset.univ.filter fun r : Fin P.L → W.Sm => ∀ j ∉ S', r j = W.tails
  change ∑ r ∈ F (insert s (phaseSlotsLT P.L s)), _ = ∑ r ∈ F (phaseSlotsLT P.L s), _
  have hsub : F (phaseSlotsLT P.L s) ⊆ F (insert s (phaseSlotsLT P.L s)) := fun r hr => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
    exact (Finset.mem_filter.mp hr).2 j (fun hmem => hj (Finset.mem_insert_of_mem hmem))
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hrs : r s = W.tails := (Finset.mem_filter.mp hr).2 s hs_not
    rw [← LCPhaseAAux.sampEnvSet_mul_wtEnvReg W hs_not r, hrs, envToRefEnv_mul,
      Matrix.conjTranspose_mul, envToRefEnv_conjTranspose, wtEnvReg_conjTranspose]
    set S₀ := envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r)
    set K := envToRefEnv (wtEnvReg s (W.sampK s W.tails))
    set K' := envToRefEnv (wtEnvReg s (W.sampK s W.tails)ᴴ)
    have hK_ms : K' * envToRefEnv (wtMarkSignEnv s) = envToRefEnv (wtMarkSignEnv s) := by
      have hreg : (W.sampK s W.tails)ᴴ * wtMarkSignReg k = wtMarkSignReg k := by
        have h1 : wtMarkSignReg k * W.sampK s W.tails = wtMarkSignReg k := by
          have ho : wtMarkSignReg k * wtOrdProjReg k = 0 := by
            rw [wtMarkSignReg, wtOrdProjReg, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
            congr 1; funext c
            rcases c with _ | (l | l)
            · simp [wtMarkPart, wtOrdPart]
            · cases l <;> simp [wtMarkPart, wtOrdPart]
            · cases l <;> simp [wtMarkPart, wtOrdPart]
          rw [W.sampK_tails s, Matrix.mul_add, Matrix.mul_smul, ho, smul_zero, zero_add,
            Matrix.mul_sub, Matrix.mul_one, ho, sub_zero]
        have := congrArg Matrix.conjTranspose h1
        simpa only [Matrix.conjTranspose_mul, wtMarkSignReg_isHermitian.eq] using this
      simp only [K', wtMarkSignEnv, ← envToRefEnv_mul, ← wtEnvReg_mul, hreg]
    have hmp_K : envToRefEnv (wtMarkProjEnv s) * K = envToRefEnv (wtMarkProjEnv s) := by
      have ho : wtMarkProjReg k * wtOrdProjReg k = 0 := by
        rw [wtMarkProjReg, wtOrdProjReg, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
        congr 1; funext c
        rcases c with _ | (l | l)
        · simp [wtMarkPart, wtOrdPart]
        · cases l <;> simp [wtMarkPart, wtOrdPart]
        · cases l <;> simp [wtMarkPart, wtOrdPart]
      have hreg : wtMarkProjReg k * W.sampK s W.tails = wtMarkProjReg k := by
        rw [W.sampK_tails s, Matrix.mul_add, Matrix.mul_smul, ho, smul_zero, zero_add,
          Matrix.mul_sub, Matrix.mul_one, ho, sub_zero]
      simp only [K, wtMarkProjEnv, ← envToRefEnv_mul, ← wtEnvReg_mul, hreg]
    have hms_eq : envToRefEnv (wtMarkSignEnv (L := P.L) (k := k) s) =
        envToRefEnv (wtMarkSignEnv (L := P.L) (k := k) s) *
          envToRefEnv (wtMarkProjEnv (L := P.L) (k := k) s) := by
      have hreg : wtMarkSignReg k * wtMarkProjReg k = wtMarkSignReg k := by
        rw [wtMarkSignReg, wtMarkProjReg, Matrix.diagonal_mul_diagonal]
        congr 1; funext c
        cases wtMarkPart c <;> simp
      simp only [wtMarkSignEnv, wtMarkProjEnv, ← envToRefEnv_mul, ← wtEnvReg_mul, hreg]
    have hc_mp_J : Commute (envToRefEnv (wtMarkProjEnv s)) (W.Jref s r) :=
      LCPhaseAAux.Jref_comm_envToRefEnv_wtMarkProjEnv W s r
    have hc_mp_op : Commute (envToRefEnv (wtMarkProjEnv s))
        ((wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ) := by
      rw [wtRefEnvRegs_op1_slotOut]
      show envToRefEnv (wtMarkProjEnv s) * envToRefEnv ((wtEnvRegs P.L k).op1 (.slotOut s) _) =
        envToRefEnv ((wtEnvRegs P.L k).op1 (.slotOut s) _) * envToRefEnv (wtMarkProjEnv s)
      rw [← envToRefEnv_mul, ← envToRefEnv_mul]
      congr 1
      exact (LCPhaseAAux.wtEnvReg_diag_comm_op1_slotOut s (fun c v' => by
        rcases c with _ | (l | l)
        · rfl
        · cases l <;> rfl
        · cases l <;> rfl) _).eq
    have hcore : K' * (envToRefEnv (wtMarkSignEnv s) * W.Jref s r *
          (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ) * K =
        envToRefEnv (wtMarkSignEnv s) * W.Jref s r *
          (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ := by
      set MS := envToRefEnv (wtMarkSignEnv s)
      set MP := envToRefEnv (wtMarkProjEnv s)
      set J := W.Jref s r
      set OP := (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ
      calc K' * (MS * J * OP) * K
          = (K' * MS) * J * OP * K := by simp only [Matrix.mul_assoc]
        _ = (MS * MP) * J * OP * K := by rw [hK_ms, ← hms_eq]
        _ = MS * (MP * J) * OP * K := by simp only [Matrix.mul_assoc]
        _ = MS * J * (MP * OP) * K := by rw [hc_mp_J.eq]; simp only [Matrix.mul_assoc]
        _ = MS * J * OP * (MP * K) := by rw [hc_mp_op.eq]; simp only [Matrix.mul_assoc]
        _ = MS * J * OP * MP := by rw [hmp_K]
        _ = MS * J * (MP * OP) := by rw [Matrix.mul_assoc, ← hc_mp_op.eq]
        _ = (MS * MP) * J * OP := by
            simp only [← Matrix.mul_assoc]
            rw [Matrix.mul_assoc MS J MP, ← hc_mp_J.eq, ← Matrix.mul_assoc]
        _ = MS * J * OP := by rw [← hms_eq]
    have hcK' : K' * S₀ᴴ = S₀ᴴ * K' := by
      have h := congrArg Matrix.conjTranspose
        (LCPhaseAAux.sampEnvSet_comm_wtEnvReg W hs_not r (W.sampK s W.tails)).eq
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, wtEnvReg_conjTranspose] at h
      have h' := congrArg envToRefEnv h
      rw [envToRefEnv_mul, envToRefEnv_mul, ← envToRefEnv_conjTranspose] at h'
      exact h'
    have hcK : S₀ * K = K * S₀ := by
      show envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r) *
          envToRefEnv (wtEnvReg s (W.sampK s W.tails)) =
        envToRefEnv (wtEnvReg s (W.sampK s W.tails)) *
          envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r)
      rw [← envToRefEnv_mul, ← envToRefEnv_mul,
        (LCPhaseAAux.sampEnvSet_comm_wtEnvReg W hs_not r (W.sampK s W.tails)).eq]
    calc (K' * S₀ᴴ) * X r * (S₀ * K)
        = (4 ^ k : ℂ)⁻¹ • (S₀ᴴ * (K' * (envToRefEnv (wtMarkSignEnv s) * W.Jref s r *
            (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ) * K) * S₀) := by
          rw [hcK', hcK]; simp only [X, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = S₀ᴴ * X r * S₀ := by
          rw [hcore]
          simp only [X, Matrix.mul_smul, Matrix.smul_mul]
  · intro r hr hnot
    have hne : r s ≠ W.tails := by
      intro hrs
      apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
      by_cases hjs : j = s
      · exact hjs ▸ hrs
      · exact (Finset.mem_filter.mp hr).2 j (by simp [hjs, hj])
    rw [← LCPhaseAAux.sampEnvSet_mul_wtEnvReg W hs_not r, envToRefEnv_mul,
      Matrix.conjTranspose_mul, envToRefEnv_conjTranspose, wtEnvReg_conjTranspose]
    have hzero : (W.sampK s (r s))ᴴ * wtMarkSignReg k = 0 := by
      have ho : wtOrdProjReg k * wtMarkSignReg k = 0 := by
        rw [wtOrdProjReg, wtMarkSignReg, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
        congr 1; funext c
        rcases c with _ | (l | l)
        · simp [wtOrdPart, wtMarkPart]
        · cases l <;> simp [wtOrdPart, wtMarkPart]
        · cases l <;> simp [wtOrdPart, wtMarkPart]
      have hK := congrArg Matrix.conjTranspose (W.sampK_ord_only s (r s) hne)
      simp only [Matrix.conjTranspose_mul, wtOrdProjReg_isHermitian.eq] at hK
      rw [← hK, Matrix.mul_assoc, Matrix.mul_assoc, ho, Matrix.mul_zero, Matrix.mul_zero]
    have hz : envToRefEnv (wtEnvReg s (W.sampK s (r s))ᴴ) * envToRefEnv (wtMarkSignEnv s) = 0 := by
      simp only [wtMarkSignEnv, ← envToRefEnv_mul, ← wtEnvReg_mul, hzero]
      have : wtEnvReg (L := P.L) (k := k) s 0 = 0 := by
        ext κ' κ; simp [wtEnvReg_apply]
      rw [this, envToRefEnv_zero]
    have hcK : envToRefEnv (wtEnvReg s (W.sampK s (r s))ᴴ) *
          (envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r))ᴴ =
        (envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r))ᴴ *
          envToRefEnv (wtEnvReg s (W.sampK s (r s))ᴴ) := by
      rw [envToRefEnv_conjTranspose, ← envToRefEnv_mul, ← envToRefEnv_mul]
      have h := congrArg Matrix.conjTranspose
        (LCPhaseAAux.sampEnvSet_comm_wtEnvReg W hs_not r (W.sampK s (r s))).eq
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, wtEnvReg_conjTranspose] at h
      exact congrArg envToRefEnv h
    set S₀ := envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r)
    set K := envToRefEnv (wtEnvReg s (W.sampK s (r s)))
    set K' := envToRefEnv (wtEnvReg s (W.sampK s (r s))ᴴ)
    set MS := envToRefEnv (wtMarkSignEnv (L := P.L) (k := k) s)
    set J := W.Jref s r
    set OP := (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ
    have hz' : K' * MS = 0 := hz
    have hcK' : K' * S₀ᴴ = S₀ᴴ * K' := hcK
    calc (K' * S₀ᴴ) * ((4 ^ k : ℂ)⁻¹ • (MS * J * OP)) * (S₀ * K)
        = (4 ^ k : ℂ)⁻¹ • ((K' * S₀ᴴ) * (MS * J * OP) * (S₀ * K)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = (4 ^ k : ℂ)⁻¹ • ((S₀ᴴ * (K' * MS) * J * OP) * (S₀ * K)) := by
          rw [hcK']; simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [hz', Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, smul_zero]

/-- Each slot coefficient `W.BW L s` is supported up to slot `s`. -/
theorem phase_suppLE_BW (W : WeightData S p P) (L : PIdx k) (s : Fin P.L) :
    SuppLE (s : ℕ) (W.BW L s) := by
  by_cases hs : P.pattern s = false
  · rw [phase_BW_eq_compressRefEnvSet_slotsLT W L hs]
    refine W.suppLE_compressRefEnvSet s (fun j hj => ?_) _ fun r => ?_
    · simp only [phaseSlotsLT, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hj.le
    · refine SuppLT.smul (((LCPhaseAAux.suppLE_envToRefEnv_wtEnvReg s _).mul
        (LCPhaseAAux.suppLE_Jref W s r)).mul ?_) _
      rw [wtRefEnvRegs, refEnv_op1_slotOut_eq_regOp]
      exact suppLE_regOp s _
  · simp only [WeightData.BW, if_neg hs]
    exact suppLT_zero _

/-- Each slot coefficient `W.BW L s` is Hermitian. -/
theorem phase_BW_isHermitian (W : WeightData S p P) (L : PIdx k) (s : Fin P.L) :
    (W.BW L s).IsHermitian := by
  unfold WeightData.BW
  split_ifs
  · show (∑ r : Fin P.L → W.Sm, _)ᴴ = ∑ r : Fin P.L → W.Sm, _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h4 : star ((4 ^ k : ℂ)⁻¹) = (4 ^ k : ℂ)⁻¹ := by simp
    have hA : (envToRefEnv (wtMarkSignEnv (L := P.L) (k := k) s)).IsHermitian :=
      envToRefEnv_isHermitian (wtMarkSignEnv_isHermitian s)
    have hB : (W.Jref s r).IsHermitian := W.Jref_isHermitian s r
    have hC : ((wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ).IsHermitian :=
      (wtRefEnvRegs P.L k).op1_isHermitian (.slotOut s) (pauli_transpose_isHermitian L)
    have hAB : Commute (envToRefEnv (wtMarkSignEnv s)) (W.Jref s r) :=
      LCPhaseAAux.Jref_comm_envToRefEnv_wtMarkSignEnv W s r
    have hAC : Commute (envToRefEnv (wtMarkSignEnv s))
        ((wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ) := by
      rw [wtRefEnvRegs_op1_slotOut]
      show envToRefEnv (wtMarkSignEnv s) * envToRefEnv ((wtEnvRegs P.L k).op1 (.slotOut s) _) =
        envToRefEnv ((wtEnvRegs P.L k).op1 (.slotOut s) _) * envToRefEnv (wtMarkSignEnv s)
      rw [← envToRefEnv_mul, ← envToRefEnv_mul]
      congr 1
      exact (LCPhaseAAux.wtEnvReg_diag_comm_op1_slotOut s (fun c v' => by
        rcases c with _ | (l | l)
        · rfl
        · cases l <;> rfl
        · cases l <;> rfl) _).eq
    have hBC : Commute (W.Jref s r) ((wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ) :=
      LCPhaseAAux.Jref_comm_op1_slotOut W s r (pauli L)ᵀ
    have hX : ((4 ^ k : ℂ)⁻¹ • (envToRefEnv (wtMarkSignEnv s) * W.Jref s r *
        (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ))ᴴ =
      (4 ^ k : ℂ)⁻¹ • (envToRefEnv (wtMarkSignEnv s) * W.Jref s r *
        (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ) := by
      rw [Matrix.conjTranspose_smul, h4, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hC.eq, hB.eq, hA.eq]
      congr 1
      set A := envToRefEnv (wtMarkSignEnv s)
      set B := W.Jref s r
      set C := (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ
      calc C * (B * A)
          = C * (A * B) := by rw [← hAB.eq]
        _ = (C * A) * B := by rw [← Matrix.mul_assoc]
        _ = (A * C) * B := by rw [← hAC.eq]
        _ = A * (C * B) := by rw [Matrix.mul_assoc]
        _ = A * (B * C) := by rw [← hBC.eq]
        _ = A * B * C := by rw [← Matrix.mul_assoc]
    dsimp only
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hX]
    simp only [Matrix.mul_assoc]
  · exact Matrix.isHermitian_zero

/-- Each summed `W`-variation coefficient `W.BL L` is Hermitian. -/
theorem phase_BL_isHermitian (W : WeightData S p P) (L : PIdx k) :
    (W.BL L).IsHermitian := by
  show (∑ s : Fin P.L, W.BW L s)ᴴ = ∑ s : Fin P.L, W.BW L s
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun s _ => (phase_BW_isHermitian W L s).eq

/-- Each slot coefficient `W.BW L s` is independent of the reference qubit `h'`. -/
theorem phase_indepH'_BW (W : WeightData S p P) (L : PIdx k) (s : Fin P.L) :
    IndepH' (W.BW L s) := by
  unfold WeightData.BW
  split_ifs
  · refine IndepH'.sum _ fun r _ => ?_
    refine (((indepH'_envToRefEnv _).conjTranspose).mul ?_).mul (indepH'_envToRefEnv _)
    refine (((indepH'_envToRefEnv _).mul (LCPhaseAAux.indepH'_Jref W s r)).mul ?_).smul _
    rw [wtRefEnvRegs_op1_slotOut]
    exact indepH'_envToRefEnv _
  · exact indepH'_zero

/-- Each summed `W`-variation coefficient `W.BL L` is independent of the reference qubit `h'`. -/
theorem phase_indepH'_BL (W : WeightData S p P) (L : PIdx k) :
    IndepH' (W.BL L) :=
  IndepH'.sum _ fun s _ => phase_indepH'_BW W L s

end BWProps

/-! ### The `W`-variation `ResponseSetting` and `phase_output` (C42.1) -/

section ResponseAndOutput

variable {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}

/-- **The `LCResponse.ResponseSetting` of the `W`-variation in order `first` at `τ = 0`**
(LC D9, C42): hidden parameters `Theta2 k`, law `haar2 k`, variations `wFlow2 L` (`L : PIdx k`),
correction `wtCorr S false`, generators `phaseGen S L`, and constant coefficients `lift P (W.BL L)`. -/
def phaseResponseSetting (W : WeightData S p P) :
    ResponseSetting (OmegaOut2 P k) (Theta2 k) (PIdx k) where
  μ := haar2 k
  prob := inferInstance
  v := W.vFirst
  C θ := outRefOp P (Lab2 k) (Lab2 k) (wtCorr S false θ)
  C_unitary θ := LCErrorTestsAux.outRefOp_mem_unitaryGroup P (phaseCorr_mem_unitaryGroup S θ)
  flow := wFlow2
  flow_mp := wFlow2_mp
  flow_zero := wFlow2_zero
  flow_add := wFlow2_add
  continuous_flow := continuous_wFlow2
  dv := W.dvW
  hasDerivAt_v L θ ω :=
    hasDerivAt_final_flow P (φ := wFlow2 L) (VA := boxA2 S p 0 0 0) (VB := boxB2 S)
      (dVA := dVA_w S p L) (dVB := fun _ => (0 : Matrix (Fin D × Lab2 k) (Fin D) ℂ))
      (wFlow2_zero L) (hasDerivAt_boxA2_wFlow2_zero S p L θ)
      (hasDerivAt_boxB2_wFlow2_zero S L θ) (basisInput S false) ω
  K L := outRefOp P (Lab2 k) (Lab2 k) (phaseGen S L)
  Zh := outRefOp P (Lab2 k) (Lab2 k) (outZh S)
  Zh' := outRefOp P (Lab2 k) (Lab2 k) (refZh' k D)
  XX := outRefOp P (Lab2 k) (Lab2 k) (parityX S)
  hasDerivAt_C L θ ω ω' := by
    have h := hasDerivAt_outRefOp P (hasDerivAt_phaseCorr_wFlow2 S L θ) ω ω'
    rwa [← outRefOp_mul, LCErrorTestsAux.outRefOp_smul, ← outRefOp_mul] at h
  B L _ := lift P (W.BL L)
  B_isHermitian L _ := by
    show (lift P (W.BL L))ᴴ = lift P (W.BL L)
    rw [lift_conjTranspose, (phase_BL_isHermitian W L).eq]
  B_flow _ _ _ := rfl
  continuous_v := TC.TCInterfacesAux.continuous_final_of_continuous P
    (continuous_boxA2 S p 0 0 0) (continuous_boxB2 S) (basisInput S false)
  continuous_C := continuous_outRefOp P (continuous_phaseCorr S)
  continuous_dv L := continuous_derivFinal P (continuous_boxA2 S p 0 0 0) (continuous_boxB2 S)
    (continuous_phase_dVA_w S p L) continuous_const (basisInput S false)
  continuous_B _ := continuous_const
  Zh_isHermitian := by
    show (outRefOp P (Lab2 k) (Lab2 k) (outZh S))ᴴ = outRefOp P (Lab2 k) (Lab2 k) (outZh S)
    rw [outRefOp_conjTranspose, (outZh_isHermitian S).eq]
  Zh_mul_self := by
    rw [outRefOp_mul, outZh_mul_self, LCErrorTestsAux.outRefOp_one]
  Zh'_isHermitian := by
    show (outRefOp P (Lab2 k) (Lab2 k) (refZh' k D))ᴴ = outRefOp P (Lab2 k) (Lab2 k) (refZh' k D)
    rw [outRefOp_conjTranspose, (refZh'_isHermitian k D).eq]
  Zh'_mul_self := by
    rw [outRefOp_mul, refZh'_mul_self, LCErrorTestsAux.outRefOp_one]
  XX_isHermitian := by
    show (outRefOp P (Lab2 k) (Lab2 k) (parityX S))ᴴ = outRefOp P (Lab2 k) (Lab2 k) (parityX S)
    rw [outRefOp_conjTranspose, (parityX_isHermitian S).eq]
  XX_mul_self := by
    rw [outRefOp_mul, parityX_mul_self, LCErrorTestsAux.outRefOp_one]
  K_isHermitian L := by
    show (outRefOp P (Lab2 k) (Lab2 k) (phaseGen S L))ᴴ = outRefOp P (Lab2 k) (Lab2 k) (phaseGen S L)
    rw [outRefOp_conjTranspose, (phaseGen_isHermitian S L).eq]
  K_comm_Zh L := by
    rw [outRefOp_mul, outRefOp_mul, phaseGen_comm_outZh S L]
  Zh_comm_Zh' := by
    rw [outRefOp_mul, outRefOp_mul, outZh_comm_refZh' S]
  Zh'_anticomm_XX := by
    rw [outRefOp_mul, outRefOp_mul, refZh'_anticomm_parityX S, LCBackwardAux.outRefOp_neg]
  Zh'_comm_C θ := by
    simp only [outRefOp_mul, wtCorr, refZh', ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one]
  B_comm_C L θ :=
    (outRefOp_kron_one_mul_lift P (wtCorrOut S false θ) (W.BL L)).symm
  B_comm_Zh L _ :=
    (outRefOp_kron_one_mul_lift P ((1 : CMatrix (Fin 2)) ⊗ₖ S.Zh) (W.BL L)).symm
  B_comm_Zh' L _ := by
    rw [outRefOp_refZh'_eq_lift P, ← lift_mul, ← lift_mul,
      (phase_indepH'_BL W L).comm_refEnvZh' P]
  B_comm_XX L _ :=
    lift_mul_outRefOp_parityX P S ((phase_indepH'_BL W L).comm_refEnvXh' P)
  B_comm_K L _ := by
    obtain ⟨T, hT⟩ := phaseGen_outOnly S L
    rw [hT, ← outRefOp_kron_one_mul_lift P T (W.BL L)]

@[simp] theorem phaseResponseSetting_v (W : WeightData S p P) (θ : Theta2 k) :
    (phaseResponseSetting W).v θ = W.vFirst θ :=
  rfl

@[simp] theorem phaseResponseSetting_w (W : WeightData S p P) (θ : Theta2 k) :
    (phaseResponseSetting W).w θ = W.wFirst θ :=
  rfl

@[simp] theorem phaseResponseSetting_Dv (W : WeightData S p P) (θ : Theta2 k) :
    (phaseResponseSetting W).Dv θ = W.DW θ :=
  rfl

theorem phaseResponseSetting_Sig (W : WeightData S p P) :
    (phaseResponseSetting W).Sig = outRefOp P (Lab2 k) (Lab2 k) (parityZ S) := by
  show outRefOp P (Lab2 k) (Lab2 k) (outZh S) * outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) =
    outRefOp P (Lab2 k) (Lab2 k) (parityZ S)
  rw [outRefOp_mul, outZh_mul_refZh' S]

/-- **C42.1 (operator identity)**: the `W`-variation output test of `phaseResponseSetting W` equals
`W.MW` (`N⁻¹ ∑_L L_F Lᵀ_{v_s} = Φ_{F v_s}`). -/
theorem phaseResponseSetting_Mtest (W : WeightData S p P) (θ : Theta2 k) :
    (phaseResponseSetting W).Mtest θ = W.MW := by
  change ∑ L : PIdx k, outRefOp P (Lab2 k) (Lab2 k) (phaseGen S L) * lift P (W.BL L) = W.MW
  simp_rw [outRefOp_phaseGen_eq_ctrlBotProj_mul_op1 P S, Matrix.mul_assoc]
  rw [← Finset.mul_sum, WeightData.MW]
  congr 1
  have hsum : ∑ L : PIdx k, (wtOutRegs P S).op1 .out (pauli L) * lift P (W.BL L) =
      ∑ s ∈ slotsA P, ∑ L : PIdx k,
        (wtOutRegs P S).op1 .out (pauli L) * lift P (W.BW L s) := by
    simp_rw [WeightData.BL, LCBackwardAAux.lift_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
    simp only [slotsA, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine Finset.sum_eq_zero fun L _ => ?_
    have h0 : W.BW L s = 0 := by simp [WeightData.BW, hs]
    rw [h0, lift, Matrix.kronecker_zero, Matrix.mul_zero]
  rw [hsum, LCPhaseAAux.compressOut_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsA : P.pattern s = false := (Finset.mem_filter.mp hs).2
  have hterm : ∀ L : PIdx k,
      (wtOutRegs P S).op1 .out (pauli L) * lift P (W.BW L s) =
        W.compressOut fun r =>
          (4 ^ k : ℂ)⁻¹ • (lift P (envToRefEnv (wtMarkSignEnv s) * W.Jref s r) *
            (wtOutRegs P S).op2 .out (.slotOut s) (pauli L ⊗ₖ (pauli L)ᵀ)) := by
    intro L
    simp only [WeightData.BW, if_pos hsA]
    rw [← W.compressOut_lift, WeightData.compressOut, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    set OP := (wtOutRegs P S).op1 .out (pauli L)
    set Sr := W.sampOut r
    set MJ := lift P (envToRefEnv (wtMarkSignEnv (L := P.L) (k := k) s) * W.Jref s r)
    set Ls := (wtOutRegs P S).op1 (.slotOut s) (pauli L)ᵀ
    have hcS : OP * Srᴴ = Srᴴ * OP :=
      (LCPhaseAAux.wtOutRegs_op1_out_comm_sampOut_adj W (pauli L) r).eq
    have hcMJ : OP * MJ = MJ * OP :=
      (wtOutRegs_op1_out_comm_lift P S (pauli L) _).eq
    have hLs_eq : lift P ((wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ) = Ls :=
      (wtOutRegs_op1_of_ne_out P S (show (TC.Addr.slotOut s : TC.Addr P.L) ≠ .out by simp)
        (pauli L)ᵀ).symm
    have hcombine : OP * Ls = (wtOutRegs P S).op2 .out (.slotOut s) (pauli L ⊗ₖ (pauli L)ᵀ) :=
      (wtOutRegs P S).op1_mul_op1 (show (TC.Addr.out : TC.Addr P.L) ≠ .slotOut s by simp)
        (pauli L) (pauli L)ᵀ
    calc OP * (Srᴴ * lift P ((4 ^ k : ℂ)⁻¹ •
            (envToRefEnv (wtMarkSignEnv s) * W.Jref s r *
              (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ)) * Sr)
        = (4 ^ k : ℂ)⁻¹ • ((OP * Srᴴ) * (MJ * Ls) * Sr) := by
          rw [lift_smul, lift_mul P, hLs_eq]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, MJ]
      _ = (4 ^ k : ℂ)⁻¹ • (Srᴴ * ((OP * MJ) * Ls) * Sr) := by
          rw [hcS]; simp only [Matrix.mul_assoc]
      _ = (4 ^ k : ℂ)⁻¹ • (Srᴴ * (MJ * (OP * Ls)) * Sr) := by
          rw [hcMJ, Matrix.mul_assoc MJ OP Ls]
      _ = Srᴴ * ((4 ^ k : ℂ)⁻¹ • (MJ *
            (wtOutRegs P S).op2 .out (.slotOut s) (pauli L ⊗ₖ (pauli L)ᵀ))) * Sr := by
          rw [hcombine]; simp only [Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [hterm]
  rw [← LCPhaseAAux.compressOut_sum]
  refine congrArg W.compressOut (funext fun r => ?_)
  rw [← Finset.smul_sum, ← Matrix.mul_sum, ← (wtOutRegs P S).op2_sum,
    ← Matrix.mul_smul, ← (wtOutRegs P S).op2_smul, ← bell_expansion k]

theorem phase_MW_isHermitian (W : WeightData S p P) : W.MW.IsHermitian := by
  have hθ : Nonempty (Theta2 k) := ⟨((1, 1), (1, 1))⟩
  obtain ⟨θ⟩ := hθ
  rw [← phaseResponseSetting_Mtest W θ]
  show (∑ L : PIdx k, (phaseResponseSetting W).K L * (phaseResponseSetting W).B L θ)ᴴ =
    ∑ L : PIdx k, (phaseResponseSetting W).K L * (phaseResponseSetting W).B L θ
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [Matrix.conjTranspose_mul, ((phaseResponseSetting W).B_isHermitian L θ).eq,
    ((phaseResponseSetting W).K_isHermitian L).eq, (phaseResponseSetting W).B_comm_K L θ]

theorem phase_parityZ_comm_MW (W : WeightData S p P) :
    outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.MW =
      W.MW * outRefOp P (Lab2 k) (Lab2 k) (parityZ S) := by
  have hθ : Nonempty (Theta2 k) := ⟨((1, 1), (1, 1))⟩
  obtain ⟨θ⟩ := hθ
  rw [← phaseResponseSetting_Mtest W θ, ← phaseResponseSetting_Sig W]
  show ((phaseResponseSetting W).Zh * (phaseResponseSetting W).Zh') *
        (∑ L : PIdx k, (phaseResponseSetting W).K L * (phaseResponseSetting W).B L θ) =
      (∑ L : PIdx k, (phaseResponseSetting W).K L * (phaseResponseSetting W).B L θ) *
        ((phaseResponseSetting W).Zh * (phaseResponseSetting W).Zh')
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun L _ => ?_
  have hKZh' : (phaseResponseSetting W).Zh' * (phaseResponseSetting W).K L =
      (phaseResponseSetting W).K L * (phaseResponseSetting W).Zh' := by
    obtain ⟨T, hT⟩ := phaseGen_outOnly S L
    show outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *
          outRefOp P (Lab2 k) (Lab2 k) (phaseGen S L) =
        outRefOp P (Lab2 k) (Lab2 k) (phaseGen S L) *
          outRefOp P (Lab2 k) (Lab2 k) (refZh' k D)
    simp only [outRefOp_mul, hT, refZh', ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one]
  calc ((phaseResponseSetting W).Zh * (phaseResponseSetting W).Zh') *
          ((phaseResponseSetting W).K L * (phaseResponseSetting W).B L θ)
      = (phaseResponseSetting W).Zh *
          ((phaseResponseSetting W).Zh' * (phaseResponseSetting W).K L) *
          (phaseResponseSetting W).B L θ := by simp only [Matrix.mul_assoc]
    _ = ((phaseResponseSetting W).Zh * (phaseResponseSetting W).K L) *
          ((phaseResponseSetting W).Zh' * (phaseResponseSetting W).B L θ) := by
          rw [hKZh']; simp only [Matrix.mul_assoc]
    _ = (phaseResponseSetting W).K L *
          ((phaseResponseSetting W).Zh * (phaseResponseSetting W).B L θ) *
          (phaseResponseSetting W).Zh' := by
          rw [← (phaseResponseSetting W).K_comm_Zh L, ← (phaseResponseSetting W).B_comm_Zh' L θ]
          simp only [Matrix.mul_assoc]
    _ = ((phaseResponseSetting W).K L * (phaseResponseSetting W).B L θ) *
          ((phaseResponseSetting W).Zh * (phaseResponseSetting W).Zh') := by
          rw [← (phaseResponseSetting W).B_comm_Zh L θ]; simp only [Matrix.mul_assoc]

/-- The complex expectation `E ⟨w_first | Σ M_W | w_first⟩` equals `(W.aStar : ℂ)` (because
`Σ M_W` is Hermitian). -/
theorem phase_output_integral (W : WeightData S p P) :
    ∫ θ, star (W.wFirst θ) ⬝ᵥ
        ((outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.MW) *ᵥ W.wFirst θ) ∂(haar2 k) =
      (W.aStar : ℂ) := by
  have hH : (outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.MW).IsHermitian := by
    show (outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.MW)ᴴ =
      outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.MW
    rw [Matrix.conjTranspose_mul, (phase_MW_isHermitian W).eq, outRefOp_conjTranspose,
      (parityZ_isHermitian S).eq, phase_parityZ_comm_MW W]
  have hreal : ∀ θ,
      star (W.wFirst θ) ⬝ᵥ
          ((outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.MW) *ᵥ W.wFirst θ) =
        ((star (W.wFirst θ) ⬝ᵥ
          ((outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.MW) *ᵥ W.wFirst θ)).re : ℂ) := by
    intro θ
    set z := star (W.wFirst θ) ⬝ᵥ
      ((outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.MW) *ᵥ W.wFirst θ)
    have hconj : star z = z := by
      show star (star (W.wFirst θ) ⬝ᵥ
          ((outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.MW) *ᵥ W.wFirst θ)) = z
      rw [star_dotProduct, star_star, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hH.eq]
    exact (Complex.conj_eq_iff_re.mp hconj).symm
  calc ∫ θ, star (W.wFirst θ) ⬝ᵥ
        ((outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.MW) *ᵥ W.wFirst θ) ∂(haar2 k)
      = ∫ θ, ((star (W.wFirst θ) ⬝ᵥ
        ((outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.MW) *ᵥ W.wFirst θ)).re : ℂ) ∂(haar2 k) :=
        integral_congr_ae (Filter.Eventually.of_forall hreal)
    _ = (W.aStar : ℂ) := integral_complex_ofReal

/-- **C42.1 (`phase_output`)**: the `W`-variation output test of `phaseResponseSetting W` is
`W.MW`, and the output term in eq. `(response)` is `i W.aStar`. -/
theorem phase_output (W : WeightData S p P) :
    (∀ θ, (phaseResponseSetting W).Mtest θ = W.MW) ∧
      Complex.I * ∫ θ, star (W.wFirst θ) ⬝ᵥ
          ((outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.MW) *ᵥ W.wFirst θ) ∂(haar2 k) =
        Complex.I * (W.aStar : ℂ) :=
  ⟨phaseResponseSetting_Mtest W, congrArg (Complex.I * ·) (phase_output_integral W)⟩

end ResponseAndOutput

end

end Indefinite.LC
