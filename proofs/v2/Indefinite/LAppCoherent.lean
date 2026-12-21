import Indefinite.LAppCoherentA

/-!
# Coherent sums of modified histories and `eq:rowsign` (`LAppCoherent`, `[H15]`)

Second part of the Tier C module `LAppCoherent` (claim `[H15]`); imports and re-exports
`Indefinite.LAppCoherentA` (which contains `rowsign_sum`, `coherent_rowsign`,
`coherent_gauss_bound`, `coherent_bellSum_of_count_tails`, `coherent_bellSum_sub_of_count_tails`,
`sum_regCountProj_gt_union_le`, `sum_regCountProj_abs_sub_union_le`, `halmosUnitary`, `SameSched`,
and `junkMap`).  Consumers (`LAppSumChi`, `LAppSignedL`, `LAppDerivG`) import only this file.

**Paper.**  Appendix E (`sections/sampling.tex`):
* Lines 198–224 (end of `app:counts`): coherent sums of polynomially many histories with `O(1)`
  bounded local insertions each; common exceptional set; `eq:counts` for coherent sums;
  `eq:rowsign`.
* Lines 264–275 (`app:mark`, `eq:sumchi`): `‖∑_s 2 J_s(R) χ_s‖₂ ≲ b` via `eq:rowsign` with `J_s⁺`.
* Lines 305–358 (`app:signed`, `eq:costtwo`, `eq:signed`): signed sums and coherent Gaussian tails.
* Lines 598–685 (`app:remaining`): `G` derivative at `B` (`ζ_t`, `E_{st}`, `eq:uncorrected`,
  `eq:rowsign`) and `G†` derivative at `A` (`z_L`, `eq:counts` on `J_s` and on `D_s`).

**Plan.**  Tier C outline Part 5.8 (row `LAppCoherent`: imports `LAppCounts`,
`LAppLoewner`; consumers `LAppSumChi`, `LAppSignedL`, `LAppDerivG`); lower-bound appendix outline
claim `[H15]` (Part 1.D, Part 2.D steps (1)–(4), flag FL18) and §5.4 entry `LAppCoherent`.

## Names (plan → Lean)

| plan | here / `LAppCoherentA` |
|---|---|
| `coherent_exceptional_set` | `coherent_exceptional_set` (plus `coherentSummand_bad_mass_le`, `coherentSummand_dir_tail_le`) |
| `coherent_rowsign` | `coherent_rowsign` (`LAppCoherentA`), `coherent_rowsign_J` (slot-indexed `J_s / J_s⁺` form) |
| `[H15]` (1) Gaussian coherent sum | `gaussNu_sum_le`, `coherent_gauss_bound`, `coherent_gauss_bound_sq` (`LAppCoherentA`) |
| `[H15]` (2) Halmos dilation | `halmosUnitary`, `SameSched`, `SameSched.dilatePre`, `SameSched.dilatePost`, `CoherentSummand` |
| FL18 `O(1)` count slack | `sum_regCountProj_gt_union_le`, `sum_regCountProj_abs_sub_union_le` (`LAppCoherentA`) |
| `eq:counts` on coherent sums | `coherent_counts_bell_uniform`, `coherent_counts_bell`, `coherent_counts_weighted_bell`, `coherent_counts_JPlus`, `coherent_counts_J` |

## Conventions

* A `CoherentSummand P R des` packages one modified history: a `SameSched P` protocol `sched`
  (sharing `P.L` and `P.pattern` definitionally), isometric boxes `VA, VB`, a unit input `ψ`, a
  contractive `junkOp : Matrix P.Junk sched.Junk ℂ` (e.g. `flagProjZero`), and a sample-dependent
  post-processing operator `postOp r` of norm `≤ normBound` commuting with `envRegOp j M` for all
  `j ∉ badSlots`.
* The good-sample parameter `K ≥ 40` (with `K * cs.lam ≤ 1 / 4`) and changed-site slack `q : ℕ`
  are explicit parameters so consumers can absorb polynomial coherent-sum weights
  `W = |I| ∑_{a ∈ I} (ξ a).normBound²` into `exp(-(K / 32) b)` by choosing `K` large enough and
  `cs.lam ≤ 1 / (4 K)`.
* All statements hold at edge cases `I = ∅`, `k = 0`, `P.L = 0`, `q = 0`, and empty index types.

## Consumers

* `LAppSumChi` (`[H18]`): `CoherentSummand.ofPreIns`, `CoherentSummand.smul`,
  `coherent_rowsign_J`, `norm_Ji_le_fifteen`, `commute_ordSideOp_JiPlus`.
* `LAppSignedL` (`[H21]`–`[H22]`): `gaussNu_sum_le`, `coherent_gauss_bound`,
  `coherent_gauss_bound_sq`, `coherent_exceptional_set`, `coherent_counts_J`.
* `LAppDerivG` (`[H29]`): `CoherentSummand.ofPreIns`, `CoherentSummand.ofPostIns`,
  `CoherentSummand.mulPostOp`, `coherent_bellSum_sub_of_count_tails`,
  `sum_regCountProj_abs_sub_union_le`, `regCountProj_envTensorOut_coherentSummand_le`,
  `coherent_exceptional_set`, `coherent_counts_weighted_bell`, `coherent_counts_J`,
  `coherent_rowsign`, `commute_EstSample_envRegOp_of_ne`, `norm_EstSample_le_quarter`.

## Proof routes

* `commute_op1_envRegOp_of_ne`: split `a` into `.out` (`TC.Regs.cfg_op1_out` +
  `kron_one_mul_envRegOp`), `.ref` (`TC.Regs.cfg_op1_of_ne_out` + `TC.Regs.refEnv_op1_ref`),
  `.slotIn i` / `.slotOut i` (`i ≠ j`, reduce to `envRegOp_commute`).
* `commute_ordSideOp_op1`: for `a ≠ .slotIn i ∧ a ≠ .slotOut i`, use `commute_op1_envRegOp_of_ne`;
  for `a = .slotIn i` (`listAddr .uA i`) or `a = .slotOut i` (`listAddr .v i`), apply
  `envRegOp_ordPairOp_liftList_eq` directly and to `Aᴴ` followed by `conjTranspose`.
* `norm_JiPlus_le`: if `k = 0`, `ci = 0` so `JiPlus = 0`; if `k ≥ 1`, `4 / 4^k ≤ 1`,
  `JiPlus_le` and `‖op1 (.slotIn i) Cu * bellAt D (.slotIn i) * op1 (.slotIn i) Cu‖ ≤ 4`
  (`norm_Cu_le`, `LAppBellWordsAux.norm_op1_le`, `bellAt` projection) give `JiPlus ≤ (5 * ci) • 1`.
* `norm_EstSample_le`: `EstSample = op1 (.slotOut s) Rv * bellAt (.slotOut s) (.slotOut t) * op1 (.slotOut s) Rv`,
  apply `Matrix.l2_opNorm_mul`, `LAppBellWordsAux.norm_op1_le`, `norm_Rv_le`, and `‖bellAt‖ ≤ 1`.
* `commute_postOp_envTensorOut`, `commute_postOp_regCountProj`: if `∃ j ∈ s.badSlots, K j = 0`
  then `envTensorOut P R K = 0`; else `envTensorOut` is a product of `envRegOp j (K j)` over
  `j ∉ s.badSlots`; similarly `regCountProj` is a sum of products of `ℛ.op1 a M` over `a ∈ S`,
  each of which is an `envRegOp j` for some `j ∉ s.badSlots`.
* `junkMap_mul_regCountProj`: `TC.Regs.cfg_op1_of_ne_out` on each `a ∈ S` (`a ≠ .out`) gives
  `op1 a M = 1_X ⊗ₖ op1_refEnv a M`, which commutes with `((1 ⊗ₖ E) ⊗ₖ 1)`.
* `regCountProj_envTensorOut_coherentSummand_le`: commute `s.postOp r` and `junkMap s.junkOp` to
  the outside of `regCountProj` and `envTensorOut`, write `Re ⟨u, P u⟩ = ‖P u‖²` (`regCountProj`
  Hermitian idempotent), and bound `‖s.postOp r *ᵥ (junkMap s.junkOp *ᵥ v)‖² ≤ s.normBound² ‖v‖²`
  using `TC.sum_norm_sq_mulVec_le`, `s.hpost_norm`, and `junkMap_mulVec_normSq_le`.
* `coherentSummand_bad_mass_le`: bound `‖s.vec r‖² ≤ s.normBound² ‖recFinal s.sched.toProtocol … r‖²`
  and apply `LAppGoodSamples.bad_mass_le_exp` to `s.sched.toProtocol`.
* `coherentSummand_dir_tail_le`: split `survAddrs ℓ rs` into slots `∉ s.badSlots` and `∈ s.badSlots`
  (`card ≤ q`), drop the latter by `sum_regCountProj_gt_union_le`, collapse the survivor filter on
  `s.badSlots` via `sum_regCountProj_survOut_submask` to `mask' j = mask j && decide (j ∉ s.badSlots)`,
  pull `s.postOp` and `s.junkOp` out via `regCountProj_envTensorOut_coherentSummand_le` (the terms
  with `∃ j ∈ s.badSlots, rs' j = .survive` vanish), and finish via
  `regCountProj_survOut_eq_sum_dirTestOut`, `devFinal_surv_eq`, `devFinal_dirTest_eq`, and
  `LAppCountsDir.dir_count_le` (using `Nat.lt_floor_add_one`).
* `coherent_exceptional_set`: Cauchy–Schwarz on `I` + `coherentSummand_bad_mass_le` for the bad
  event; `regCountProj_sum_le` + `coherentSummand_dir_tail_le` for the directional tail.
* `coherent_counts_bell_uniform`, `coherent_counts_bell`: `coherent_bellSum_of_count_tails` with
  `u_dir = 102 * (K / 16 + 7)`, `K₁ = ⌊(1/2)(2/cs.lam + u_dir) HP.T₀⌋`, `K₀ = K₁ + q`,
  `u_gam = 2^k + K₀`, `α = Real.exp (-(2 * HP.b))`, `coherent_exceptional_set`,
  `sum_normSq_survOut_fiber`, `regPresProj_mulVec_survOut`, and for general `mask` split into
  `A`-slots and `B`-slots using `sum_regCountProj_survOut_submask` as in `LAppCounts.counts_bell`.
* `coherent_counts_weighted_bell`, `coherent_counts_JPlus`, `coherent_counts_J`: algebraic
  combinations via `undo_survFilter_bellSum`, `sum_normSq_survOut_fiber`, `JiPlus_le`, `Ji_sq_le`,
  and `c_le` (noting `cs.lam ≤ 1/160 ≤ 1/8` from `40 ≤ K` and `K * cs.lam ≤ 1/4`).
* `coherent_rowsign_J`: rewrite `w r` as `∑ s ∈ I, (ξ s).vec r` using `mulPostOp` with
  `if r s = none then Ji s r Y * ordSideOp s else 0` (`normBound ≤ 15`, `badSlots` grows by at
  most `2`: `s` and the slot of `Y` if any); conjugate `Ji_pm_le` by `ordSideOp s`
  (`commute_ordSideOp_Ji`, `commute_ordSideOp_JiPlus`), apply `coherent_counts_JPlus` with slack
  `q + 2`, and conclude by `coherent_rowsign_of_one_le`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Coherent summands, constructors, commutation and norm helpers -/

section CoherentSummandDef

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]

/-- **One summand of a coherent sum of modified histories** (`[H15]` (2)): a `SameSched P`
dilated protocol (performing any local contractions via Halmos dilations), isometric boxes
`VA, VB`, a unit input `ψ`, a contractive `junkOp` projecting ancilla flags back to `P.Junk`, and
a sample-dependent post-processing operator `postOp r` of norm `≤ normBound` touching only the
slots in `badSlots`. -/
structure CoherentSummand (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k)) where
  /-- Dilated protocol sharing `(P.L, P.pattern)` definitionally with `P`. -/
  sched : SameSched P
  /-- Box `A` Stinespring isometry. -/
  VA : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ
  /-- Box `B` Stinespring isometry. -/
  VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ
  hA : VAᴴ * VA = 1
  hB : VBᴴ * VB = 1
  /-- Unit input state on `In × R`. -/
  ψ : In × R → ℂ
  hψ : ∑ x, ‖ψ x‖ ^ 2 = 1
  /-- Contractive map `sched.Junk → P.Junk` (for instance `flagProjZero`). -/
  junkOp : Matrix P.Junk sched.Junk ℂ
  hjunk : ‖junkOp‖ ≤ 1
  /-- Sample-dependent post-processing operator on `LC.OmegaOut P R`. -/
  postOp : SampleSeq P.L des → CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k))
  /-- Uniform operator-norm bound on `postOp r`. -/
  normBound : ℝ
  hnormBound_nonneg : 0 ≤ normBound
  hpost_norm : ∀ r, ‖postOp r‖ ≤ normBound
  /-- Constant-size set of slots on which `postOp r` may act. -/
  badSlots : Finset (Fin P.L)
  /-- Off `badSlots`, `postOp r` commutes with every single-register environment operator. -/
  hpost_comm : ∀ r j, j ∉ badSlots → ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
    Commute (postOp r) (envRegOp (X := Out × P.Junk) (R := R) j M)

namespace CoherentSummand

variable {P : TC.Protocol D In Out} {R : Type} [Fintype R] [DecidableEq R]
  {des : Design (TC.Dat k)}

/-- The sample-projected output vector represented by a `CoherentSummand`. -/
def vec (s : CoherentSummand P R des) (r : SampleSeq P.L des) :
    LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  s.postOp r *ᵥ
    (junkMap (Out := Out) (R := R) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (L := P.L) s.junkOp *ᵥ
      recFinal s.sched.toProtocol des s.VA s.VB s.ψ r)

/-- An unmodified history `recFinal P des VA VB ψ r` as a `CoherentSummand` (`badSlots = ∅`,
`normBound = 1`). -/
def ofPlain (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : CoherentSummand P R des where
  sched := SameSched.refl P
  VA := VA
  VB := VB
  hA := hA
  hB := hB
  ψ := ψ
  hψ := hψ
  junkOp := 1
  hjunk := TC.norm_one_le
  postOp _ := 1
  normBound := 1
  hnormBound_nonneg := zero_le_one
  hpost_norm _ := TC.norm_one_le
  badSlots := ∅
  hpost_comm _ _ _ _ := Commute.one_left _

theorem ofPlain_vec (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (r : SampleSeq P.L des) :
    (ofPlain P R des VA VB hA hB ψ hψ).vec r = recFinal P des VA VB ψ r := by
  simp [vec, ofPlain, junkMap_one]

/-- A history with a single contraction `C` (`‖C‖ ≤ 1`) inserted immediately **before** slot `s`
(such as `χ_s` in `LAppSumChi` or `ζ_t` / `∂_G` at `B` in `LAppDerivG`), realized via Halmos
dilation (`badSlots = ∅`, `normBound = 1`). -/
def ofPreIns (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (s : Fin P.L) (C : CMatrix (Fin D × P.Mem)) (hC : ‖C‖ ≤ 1) :
    CoherentSummand P R des where
  sched := (SameSched.refl P).dilatePre s C hC
  VA := VA
  VB := VB
  hA := hA
  hB := hB
  ψ := ψ
  hψ := hψ
  junkOp := flagProjZero P.Junk
  hjunk := norm_flagProjZero_le P.Junk
  postOp _ := 1
  normBound := 1
  hnormBound_nonneg := zero_le_one
  hpost_norm _ := TC.norm_one_le
  badSlots := ∅
  hpost_comm _ _ _ _ := Commute.one_left _

theorem ofPreIns_vec (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (s : Fin P.L) (C : CMatrix (Fin D × P.Mem)) (hC : ‖C‖ ≤ 1) (r : SampleSeq P.L des) :
    (ofPreIns P R des VA VB hA hB ψ hψ s C hC).vec r =
      devOut P R (sampleDevice P.L des) r *ᵥ
        LC.finalWith P (preInsSlotOps P R VA VB s C) ψ := by
  simp only [vec, ofPreIns, Matrix.one_mulVec]
  exact junkMap_flagProjZero_recFinal_dilatePre P R (SameSched.refl P) des s C hC VA VB ψ r

/-- A history with a single contraction `C` (`‖C‖ ≤ 1`) inserted immediately **after** slot `s`
(such as `∂_{G†}` at `A` in `LAppDerivG` or `∂_W` at `A` in `LAppMarkW`), realized via Halmos
dilation (`badSlots = ∅`, `normBound = 1`). -/
def ofPostIns (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (s : Fin P.L) (C : CMatrix (Fin D × P.Mem)) (hC : ‖C‖ ≤ 1) :
    CoherentSummand P R des where
  sched := (SameSched.refl P).dilatePost s C hC
  VA := VA
  VB := VB
  hA := hA
  hB := hB
  ψ := ψ
  hψ := hψ
  junkOp := flagProjZero P.Junk
  hjunk := norm_flagProjZero_le P.Junk
  postOp _ := 1
  normBound := 1
  hnormBound_nonneg := zero_le_one
  hpost_norm _ := TC.norm_one_le
  badSlots := ∅
  hpost_comm _ _ _ _ := Commute.one_left _

theorem ofPostIns_vec (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (s : Fin P.L) (C : CMatrix (Fin D × P.Mem)) (hC : ‖C‖ ≤ 1) (r : SampleSeq P.L des) :
    (ofPostIns P R des VA VB hA hB ψ hψ s C hC).vec r =
      devOut P R (sampleDevice P.L des) r *ᵥ
        LC.finalWith P (postInsSlotOps P R VA VB s C) ψ := by
  simp only [vec, ofPostIns, Matrix.one_mulVec]
  exact junkMap_flagProjZero_recFinal_dilatePost P R (SameSched.refl P) des s C hC VA VB ψ r

/-- Left-multiply a `CoherentSummand` by a sample-dependent operator `B r` of norm `≤ c` touching
only the slots in `Bslots`. -/
def mulPostOp (s : CoherentSummand P R des)
    (B : SampleSeq P.L des → CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)))
    (c : ℝ) (hc0 : 0 ≤ c) (hB_norm : ∀ r, ‖B r‖ ≤ c) (Bslots : Finset (Fin P.L))
    (hB_comm : ∀ r j, j ∉ Bslots → ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute (B r) (envRegOp (X := Out × P.Junk) (R := R) j M)) :
    CoherentSummand P R des where
  sched := s.sched
  VA := s.VA
  VB := s.VB
  hA := s.hA
  hB := s.hB
  ψ := s.ψ
  hψ := s.hψ
  junkOp := s.junkOp
  hjunk := s.hjunk
  postOp r := B r * s.postOp r
  normBound := c * s.normBound
  hnormBound_nonneg := mul_nonneg hc0 s.hnormBound_nonneg
  hpost_norm r :=
    (Matrix.l2_opNorm_mul (B r) (s.postOp r)).trans
      (mul_le_mul (hB_norm r) (s.hpost_norm r) (norm_nonneg _) hc0)
  badSlots := Bslots ∪ s.badSlots
  hpost_comm r j hj M := by
    rw [Finset.mem_union, not_or] at hj
    exact (hB_comm r j hj.1 M).mul_left (s.hpost_comm r j hj.2 M)

@[simp] theorem mulPostOp_vec (s : CoherentSummand P R des)
    (B : SampleSeq P.L des → CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)))
    (c : ℝ) (hc0 : 0 ≤ c) (hB_norm : ∀ r, ‖B r‖ ≤ c) (Bslots : Finset (Fin P.L))
    (hB_comm : ∀ r j, j ∉ Bslots → ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute (B r) (envRegOp (X := Out × P.Junk) (R := R) j M))
    (r : SampleSeq P.L des) :
    (s.mulPostOp B c hc0 hB_norm Bslots hB_comm).vec r = B r *ᵥ s.vec r := by
  simp only [vec, mulPostOp]
  exact (Matrix.mulVec_mulVec _ _ _).symm

/-- Scale a `CoherentSummand` by a complex scalar `α` (keeping `badSlots` unchanged). -/
def smul (s : CoherentSummand P R des) (α : ℂ) : CoherentSummand P R des where
  sched := s.sched
  VA := s.VA
  VB := s.VB
  hA := s.hA
  hB := s.hB
  ψ := s.ψ
  hψ := s.hψ
  junkOp := s.junkOp
  hjunk := s.hjunk
  postOp r := α • s.postOp r
  normBound := ‖α‖ * s.normBound
  hnormBound_nonneg := mul_nonneg (norm_nonneg α) s.hnormBound_nonneg
  hpost_norm r := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (s.hpost_norm r) (norm_nonneg α)
  badSlots := s.badSlots
  hpost_comm r j hj M := (s.hpost_comm r j hj M).smul_left α

@[simp] theorem smul_vec (s : CoherentSummand P R des) (α : ℂ) (r : SampleSeq P.L des) :
    (s.smul α).vec r = α • s.vec r := by
  simp only [vec, smul]
  exact Matrix.smul_mulVec α (s.postOp r) _

end CoherentSummand

end CoherentSummandDef

/-! ### Commutation and norm helpers for `Ji`, `JiPlus`, `EstSample`, and `ordSideOp` -/

namespace LAppCoherentAux

private theorem cfg_op1_pi_eq_envRegOp {k D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (i : Fin P.L)
    (ℓ : TC.Lens (Option (LC.Lab2 k ⊕ LC.Lab2 k)) (TC.Dat k))
    (a : TC.Addr P.L) (ha : a ≠ .out)
    (href : ∀ A, (TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op1 a A =
      (1 : CMatrix R) ⊗ₖ (TC.Lens.pi i ℓ).op A)
    (A : CMatrix (TC.Dat k)) :
    (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 a A =
      envRegOp (X := Out × P.Junk) (R := R) i (ℓ.op A) := by
  rw [TC.Regs.cfg_op1_of_ne_out _ _ _ _ ha, href]
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, envRegOp_apply,
    TC.Lens.op_apply, TC.Lens.link, TC.Lens.pi]
  by_cases hxr : x' = x ∧ r' = r
  · rcases hxr with ⟨rfl, rfl⟩
    simp only [↓reduceIte, one_mul, true_and]
    cases h1 : ℓ.get (e' i) <;> cases h2 : ℓ.get (e i)
    · simp only [Option.elim_none]
      split_ifs <;> rfl
    · simp only [Option.elim_none]
      split_ifs <;> rfl
    · simp only [Option.elim_none]
      split_ifs <;> rfl
    · rename_i v' v
      have hiff : Function.update e' i (ℓ.set (e' i) v) = e ↔
          Function.update e' i none = Function.update e i none ∧ ℓ.set (e' i) v = e i := by
        constructor
        · intro h
          refine ⟨?_, ?_⟩
          · funext j
            by_cases hj : j = i
            · subst hj; simp
            · rw [Function.update_of_ne hj, Function.update_of_ne hj, ← h,
                Function.update_of_ne hj]
          · simpa using congrFun h i
        · rintro ⟨hupd, hset⟩
          funext j
          by_cases hj : j = i
          · subst hj; simpa using hset
          · rw [Function.update_of_ne hj]
            have := congrFun hupd j
            simpa [Function.update_of_ne hj] using this
      dsimp only
      by_cases hupd : Function.update e' i none = Function.update e i none
      · rw [if_pos hupd]
        by_cases hset : ℓ.set (e' i) v = e i
        · rw [if_pos (hiff.2 ⟨hupd, hset⟩), if_pos hset]
        · rw [if_neg (fun h => hset (hiff.1 h).2), if_neg hset]
      · rw [if_neg hupd, if_neg (fun h => hupd (hiff.1 h).1)]; rfl
  · have h : ¬ (x' = x ∧ r' = r ∧ Function.update e' i none = Function.update e i none) :=
      fun h0 => hxr ⟨h0.1, h0.2.1⟩
    rw [if_neg h]
    by_cases hx : x' = x
    · have hr : r' ≠ r := fun h0 => hxr ⟨hx, h0⟩
      simp [hx, hr]
    · simp [hx]

private theorem cfg_op1_slotIn_eq_envRegOp {k D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (i : Fin P.L) (A : CMatrix (TC.Dat k)) :
    (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 (.slotIn i) A =
      envRegOp (X := Out × P.Junk) (R := R) i
        ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op A) :=
  cfg_op1_pi_eq_envRegOp P oL rL hoL hrL i _ (.slotIn i) (by simp)
    (fun A => TC.Regs.refEnv_op1_slotIn rL hrL i A) A

private theorem cfg_op1_slotOut_eq_envRegOp {k D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (i : Fin P.L) (A : CMatrix (TC.Dat k)) :
    (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 (.slotOut i) A =
      envRegOp (X := Out × P.Junk) (R := R) i
        ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op A) :=
  cfg_op1_pi_eq_envRegOp P oL rL hoL hrL i _ (.slotOut i) (by simp)
    (fun A => TC.Regs.refEnv_op1_slotOut rL hrL i A) A

private theorem envTensorOut_one {D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB] :
    envTensorOut P R (fun _ : Fin P.L => (1 : CMatrix (Option (LA ⊕ LB)))) = 1 := by
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  simp only [envTensorOut, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hxr : x' = x ∧ r' = r
  · rcases hxr with ⟨rfl, rfl⟩
    simp only [↓reduceIte, true_and]
    by_cases he : e' = e
    · subst he; simp
    · rw [if_neg he]
      obtain ⟨j, hj⟩ : ∃ j, e' j ≠ e j := by
        by_contra h; push Not at h; exact he (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  · rw [if_neg hxr, if_neg (fun h => hxr ⟨h.1, h.2.1⟩)]

private theorem envTensorOut_single {D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (j₀ : Fin P.L) (M : CMatrix (Option (LA ⊕ LB))) :
    envTensorOut P R (fun j : Fin P.L => if j = j₀ then M else 1) =
      envRegOp (X := Out × P.Junk) (R := R) j₀ M := by
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  simp only [envTensorOut, envRegOp_apply, Matrix.of_apply]
  by_cases hxr : x' = x ∧ r' = r
  · rcases hxr with ⟨rfl, rfl⟩
    simp only [↓reduceIte, true_and]
    by_cases hupd : Function.update e' j₀ none = Function.update e j₀ none
    · rw [if_pos hupd, Finset.prod_eq_single j₀]
      · simp
      · intro j _ hj
        have hej : e' j = e j := by simpa [Function.update_of_ne hj] using congrFun hupd j
        rw [if_neg hj, hej, Matrix.one_apply_eq]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hupd]
      obtain ⟨j, hj, hej⟩ : ∃ j, j ≠ j₀ ∧ e' j ≠ e j := by
        by_contra h; push Not at h
        apply hupd; funext j
        by_cases hjj : j = j₀
        · subst hjj; simp
        · rw [Function.update_of_ne hjj, Function.update_of_ne hjj, h j hjj]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hej])
  · rw [if_neg hxr, if_neg (fun h => hxr ⟨h.1, h.2.1⟩)]

private theorem envTensorOut_eq_noncommProd {D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (S : Finset (Fin P.L)) (K : Fin P.L → CMatrix (Option (LA ⊕ LB))) :
    envTensorOut P R (fun j => if j ∈ S then K j else 1) =
      S.noncommProd (fun j => envRegOp (X := Out × P.Junk) (R := R) j (K j))
        (fun _ _ _ _ h => envRegOp_commute h _ _) := by
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, ↓reduceIte, Finset.noncommProd_empty] using
      envTensorOut_one P R (LA := LA) (LB := LB)
  | @insert j₀ S hj₀ ih =>
    have hfun : (fun j : Fin P.L => if j ∈ insert j₀ S then K j else 1) =
        fun j => (if j = j₀ then K j₀ else 1) * (if j ∈ S then K j else 1) := by
      funext j
      by_cases h1 : j = j₀
      · subst h1; simp [hj₀]
      · simp [h1]
    rw [hfun, envTensorOut_mul, envTensorOut_single, ih,
      Finset.noncommProd_insert_of_notMem _ _ _ _ hj₀]

private theorem envTensorOut_eq_zero_of_eq_zero {D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    {K : Fin P.L → CMatrix (Option (LA ⊕ LB))} {j : Fin P.L} (hj : K j = 0) :
    envTensorOut P R K = 0 := by
  ext ω' ω
  simp only [envTensorOut, Matrix.of_apply, Matrix.zero_apply]
  split_ifs
  · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  · rfl

private theorem junkMap_mul_envTensorOut {D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (Q₁ Q₂ : SameSched P) (E : Matrix Q₁.Junk Q₂.Junk ℂ)
    (K : Fin P.L → CMatrix (Option (LA ⊕ LB))) :
    junkMap (Out := Out) (R := R) (Lab := LA ⊕ LB) (L := P.L) E *
        envTensorOut Q₂.toProtocol R K =
      envTensorOut Q₁.toProtocol R K *
        junkMap (Out := Out) (R := R) (Lab := LA ⊕ LB) (L := P.L) E := by
  have haux : ∀ S : Finset (Fin P.L),
      junkMap (Out := Out) (R := R) (Lab := LA ⊕ LB) (L := P.L) E *
          envTensorOut Q₂.toProtocol R (fun j => if j ∈ S then K j else 1) =
        envTensorOut Q₁.toProtocol R (fun j => if j ∈ S then K j else 1) *
          junkMap (Out := Out) (R := R) (Lab := LA ⊕ LB) (L := P.L) E := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ↓reduceIte, envTensorOut_one, Matrix.mul_one, Matrix.one_mul]
    | @insert j₀ S hj₀ ih =>
      have hfun : (fun j : Fin P.L => if j ∈ insert j₀ S then K j else 1) =
          fun j => (if j = j₀ then K j₀ else 1) * (if j ∈ S then K j else 1) := by
        funext j; by_cases h1 : j = j₀
        · subst h1; simp [hj₀]
        · simp [h1]
      rw [hfun, envTensorOut_mul, envTensorOut_mul, envTensorOut_single, envTensorOut_single,
        ← Matrix.mul_assoc, junkMap_mul_envRegOp E j₀ (K j₀), Matrix.mul_assoc, ih,
        ← Matrix.mul_assoc]
  simpa using haux Finset.univ

private def addrSlot {L : ℕ} : TC.Addr L → Finset (Fin L)
  | .out => ∅
  | .ref => ∅
  | .slotIn j => {j}
  | .slotOut j => {j}

private theorem card_addrSlot_le {L : ℕ} (a : TC.Addr L) : (addrSlot a).card ≤ 1 := by
  cases a <;> simp [addrSlot]

private theorem ne_of_notMem_addrSlot {L : ℕ} {a : TC.Addr L} {j : Fin L}
    (hj : j ∉ addrSlot a) : a ≠ .slotIn j ∧ a ≠ .slotOut j := by
  cases a <;> simp [addrSlot] at hj ⊢ <;> exact Ne.symm hj

private theorem high_lam_le_quarter {k : ℕ} {cs : TC.HighConsts} (_ : TC.HighParams cs k)
    {K : ℝ} (hK : 40 ≤ K) (hKlam : K * cs.lam ≤ 1 / 4) : cs.lam ≤ 1 / 160 := by
  have := cs.lam_pos
  nlinarith

private theorem high_a_mul_L_le {k L : ℕ} {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : L ≤ 2 * HP.m) : HP.a * (L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hL' : (L : ℝ) ≤ 2 * (HP.b * 4 ^ k) := by
    calc (L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
      _ = 2 * (HP.b * 4 ^ k) := by rw [HP.hm]
  have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hL' HP.a_pos.le
  refine hmul.trans_eq ?_
  rw [TC.HighParams.a, TC.HighParams.T₀, h4]
  field_simp [HP.b_pos.ne', h2.ne']

private theorem sum_normSq_survOut_all {k D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k)) (a : ℝ) (ℓ : SampleList) (mask : Fin P.L → Bool)
    (w : SampleSeq P.L des → LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ rs : Fin P.L → SurvRec des,
        ∑ ω, ‖(survOut P R des a ℓ mask rs *ᵥ w (fun j => (rs j).sample)) ω‖ ^ 2 =
      ∑ r : SampleSeq P.L des, ∑ ω, ‖w r ω‖ ^ 2 := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.univ)
    (g := fun rs : Fin P.L → SurvRec des => fun j => (rs j).sample)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r _ => ?_
  calc ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
            (fun j => (rs j).sample) = r),
          ∑ ω, ‖(survOut P R des a ℓ mask rs *ᵥ w (fun j => (rs j).sample)) ω‖ ^ 2
      = ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
            (fun j => (rs j).sample) = r),
          ∑ ω, ‖(survOut P R des a ℓ mask rs *ᵥ w r) ω‖ ^ 2 :=
        Finset.sum_congr rfl fun rs hrs => by
          rw [(Finset.mem_filter.1 hrs).2]
    _ = ∑ ω, ‖w r ω‖ ^ 2 := sum_normSq_survOut_fiber P R des a ℓ mask r (w r)

private theorem survOut_eq_zero_of_unmasked_surv {k D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k)) (a : ℝ) (ℓ : SampleList) (mask : Fin P.L → Bool)
    {rs : Fin P.L → SurvRec des} {j : Fin P.L} (hmask : mask j = false) (hrs : rs j = .survive) :
    survOut P R des a ℓ mask rs = 0 :=
  envTensorOut_eq_zero_of_eq_zero P R (j := j) (by simp [survStepKraus, hrs, hmask])

private theorem sum_survOut_fiber_compl_eq_one {k D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k)) (a : ℝ) (ℓ : SampleList) (mask : Fin P.L → Bool)
    (r : SampleSeq P.L des) (i : Fin P.L) :
    let K (rs : Fin P.L → SurvRec des) (j : Fin P.L) :=
      if j = i then 1 else survStepKraus des P.pattern a ℓ mask j r (rs j)
    ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
        (fun j => (rs j).sample) = r ∧ rs i = .survive),
      (envTensorOut P R (K rs))ᴴ * envTensorOut P R (K rs) =
    if r i = none then 1 else 0 := by
  intro K
  have hconj : ∀ rs : Fin P.L → SurvRec des,
      (envTensorOut P R (K rs))ᴴ * envTensorOut P R (K rs) =
        envTensorOut P R (fun j => (K rs j)ᴴ * K rs j) := by
    intro rs
    have hct : (envTensorOut P R (K rs))ᴴ = envTensorOut P R (fun j => (K rs j)ᴴ) := by
      ext ⟨x', r', e'⟩ ⟨x, r₀, e₀⟩
      simp only [Matrix.conjTranspose_apply, envTensorOut, Matrix.of_apply]
      by_cases hxr : x' = x ∧ r' = r₀
      · rcases hxr with ⟨rfl, rfl⟩
        simp
      · have hxr' : ¬ (x = x' ∧ r₀ = r') := fun h => hxr ⟨h.1.symm, h.2.symm⟩
        simp [hxr, hxr']
    rw [hct, envTensorOut_mul]
  simp_rw [hconj]
  by_cases hri : r i = none
  · rw [if_pos hri]
    ext ⟨x', r', e'⟩ ⟨x, r₀, e₀⟩
    simp only [Matrix.sum_apply, envTensorOut, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hxr : x' = x ∧ r' = r₀
    · rcases hxr with ⟨rfl, rfl⟩
      simp only [↓reduceIte, true_and]
      let F (j : Fin P.L) : Finset (SurvRec des) :=
        if j = i then {.survive}
        else Finset.univ.filter (fun x : SurvRec des => x.sample = r j)
      have hset : Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
          (fun j => (rs j).sample) = r ∧ rs i = .survive) = Fintype.piFinset F := by
        ext rs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, F]
        constructor
        · rintro ⟨hs, hi⟩ j
          by_cases hji : j = i
          · subst hji; simp [hi]
          · simp [hji, congrFun hs j]
        · intro h
          refine ⟨funext fun j => ?_, ?_⟩
          · by_cases hji : j = i
            · subst hji
              have := h j; simp only [↓reduceIte, Finset.mem_singleton] at this
              rw [this, SurvRec.sample, hri]
            · have := h j; simp only [if_neg hji, Finset.mem_filter, Finset.mem_univ,
                true_and] at this; exact this
          · have := h i; simpa using this
      let g (j : Fin P.L) (x : SurvRec des) : ℂ :=
        ((if j = i then (1 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
            else survStepKraus des P.pattern a ℓ mask j r x)ᴴ *
          (if j = i then 1 else survStepKraus des P.pattern a ℓ mask j r x)) (e' j) (e₀ j)
      rw [hset, show (∑ x ∈ Fintype.piFinset F, ∏ x_1, ((K x x_1)ᴴ * K x x_1) (e' x_1) (e₀ x_1)) =
          ∑ x ∈ Fintype.piFinset F, ∏ x_1, g x_1 (x x_1) from rfl, ← Finset.prod_univ_sum]
      have hfac : ∀ j : Fin P.L,
          ∑ x ∈ F j, g j x =
          (1 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) (e' j) (e₀ j) := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [F, g, Matrix.one_apply, eq_comm]
        · simp only [F, g, if_neg hji, ← Matrix.sum_apply,
            survStepKraus_fiber_complete des P.pattern a ℓ mask j r]
      simp_rw [hfac]
      by_cases he : e' = e₀
      · subst he; simp
      · rw [if_neg he]
        obtain ⟨j, hj⟩ : ∃ j, e' j ≠ e₀ j := by
          by_contra h; push Not at h; exact he (funext h)
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    · rw [if_neg (fun h => hxr ⟨h.1, h.2.1⟩)]
      exact Finset.sum_eq_zero fun rs _ => if_neg hxr
  · rw [if_neg hri]
    have hemp : Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
        (fun j => (rs j).sample) = r ∧ rs i = .survive) = ∅ := by
      ext rs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hs, hi⟩
      have := congrFun hs i
      rw [hi, SurvRec.sample] at this
      exact hri this.symm
    simp [hemp]

private theorem one_kron_rL_kron_one_commute_envRegOp {k D : ℕ} {In Out : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (B : CMatrix R) (j : Fin P.L) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute ((1 : CMatrix (Out × P.Junk)) ⊗ₖ (B ⊗ₖ (1 : CMatrix (TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))))
      (envRegOp (X := Out × P.Junk) (R := R) j M) := by
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, envRegOp_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x'.1]
  · rw [Finset.sum_eq_single x'.2]
    · simp only [Prod.mk.eta, ↓reduceIte, one_mul]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single e']
      · simp only [↓reduceIte, mul_one]
        by_cases he : Function.update e' j none = Function.update e j none
        · rw [Finset.sum_eq_single r]
          · rw [Finset.sum_eq_single x'.1]
            · rw [Finset.sum_eq_single x'.2]
              · rw [Finset.sum_eq_single r']
                · rw [Finset.sum_eq_single e]
                  · simp [Prod.mk.eta, he, mul_comm]
                  · intro e₁ _ he₁; simp [he₁]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro r₁ _ hr₁; simp [Ne.symm hr₁]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro y₁ _ hy₁; simp [Prod.ext_iff, Ne.symm hy₁]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x₁ _ hx₁
              refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun r₁ _ =>
                Finset.sum_eq_zero fun e₁ _ => by simp [Prod.ext_iff, Ne.symm hx₁]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro r₁ _ hr₁; simp [hr₁]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hlhs : ∑ r₁ : R, B r' r₁ *
              (if x' = x ∧ r₁ = r ∧ Function.update e' j none = Function.update e j none
                then M (e' j) (e j) else 0) = 0 :=
            Finset.sum_eq_zero fun r₁ _ => by simp [he]
          have hrhs : ∑ x₁ : Out, ∑ y₁ : P.Junk, ∑ r₁ : R,
              ∑ e₁ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              (if x' = (x₁, y₁) ∧ r' = r₁ ∧ Function.update e' j none = Function.update e₁ j none
                then M (e' j) (e₁ j) else 0) *
              ((if (x₁, y₁) = x then (1 : ℂ) else 0) * (B r₁ r * if e₁ = e then 1 else 0)) = 0 := by
            refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun y₁ _ =>
              Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun e₁ _ => ?_
            by_cases he₁ : e₁ = e
            · subst he₁; simp [he]
            · simp [he₁]
          exact hlhs.trans hrhs.symm
      · intro e₁ _ he₁
        exact Finset.sum_eq_zero fun r₁ _ => by simp [Ne.symm he₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y₁ _ hy₁
      refine Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun e₁ _ => by
        simp [Prod.ext_iff, Ne.symm hy₁]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x₁ _ hx₁
    refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun r₁ _ =>
      Finset.sum_eq_zero fun e₁ _ => by simp [Prod.ext_iff, Ne.symm hx₁]
  · intro h; exact absurd (Finset.mem_univ _) h

end LAppCoherentAux

section CommAndNorm

section Comm

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
  (hoL : oL.Lawful) (hrL : rL.Lawful)

/-- Any single-register operator `ℛ.op1 a A` whose address `a` does not lie in slot `j` commutes
with every operator `envRegOp j M` on environment register `j`. -/
theorem commute_op1_envRegOp_of_ne {a : TC.Addr P.L} {j : Fin P.L}
    (h : a ≠ .slotIn j ∧ a ≠ .slotOut j) (A : CMatrix (TC.Dat k))
    (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 a A)
      (envRegOp (X := Out × P.Junk) (R := R) j M) := by
  cases a with
  | out =>
    rw [TC.Regs.cfg_op1_out]
    exact kron_one_mul_envRegOp (oL.op A) j M
  | ref =>
    rw [TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp), TC.Regs.refEnv_op1_ref]
    exact LAppCoherentAux.one_kron_rL_kron_one_commute_envRegOp P (rL.op A) j M
  | slotIn i =>
    have hij : i ≠ j := fun he => h.1 (by rw [he])
    rw [LAppCoherentAux.cfg_op1_slotIn_eq_envRegOp]
    exact envRegOp_commute hij _ M
  | slotOut i =>
    have hij : i ≠ j := fun he => h.2 (by rw [he])
    rw [LAppCoherentAux.cfg_op1_slotOut_eq_envRegOp]
    exact envRegOp_commute hij _ M

theorem commute_bellAt_envRegOp {a b : TC.Addr P.L} (hab : a ≠ b) {j : Fin P.L}
    (ha : a ≠ .slotIn j ∧ a ≠ .slotOut j) (hb : b ≠ .slotIn j ∧ b ≠ .slotOut j)
    (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).bellAt a b)
      (envRegOp (X := Out × P.Junk) (R := R) j M) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  show Commute (ℛ.bellAt a b) _
  rw [ℛ.bellAt_eq_sum_pauli hab]
  refine (Commute.sum_left Finset.univ _ _ fun Q _ => ?_).smul_left _
  exact (commute_op1_envRegOp_of_ne P oL rL hoL hrL ha _ M).mul_left
    (commute_op1_envRegOp_of_ne P oL rL hoL hrL hb _ M)

theorem commute_Ji_envRegOp_of_ne (des : Design (TC.Dat k)) (pat : Fin P.L → Bool) (a : ℝ)
    {i j : Fin P.L} (hij : i ≠ j) {D_addr : TC.Addr P.L} (hDi : D_addr ≠ .slotIn i)
    (hDj : D_addr ≠ .slotIn j ∧ D_addr ≠ .slotOut j) (r : SampleSeq P.L des)
    (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute (Ji (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL)
        des pat a i r D_addr)
      (envRegOp (X := Out × P.Junk) (R := R) j M) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  show Commute (Ji ℛ des pat a i r D_addr) _
  rw [Ji_eq_pauli_sum ℛ des pat a i r hDi]
  refine (Commute.sum_left _ _ _ fun H _ => ?_).smul_left _
  exact (commute_op1_envRegOp_of_ne P oL rL hoL hrL hDj _ M).mul_left
    (commute_op1_envRegOp_of_ne P oL rL hoL hrL
      ⟨fun h => hij (TC.Addr.slotIn.inj h), by simp⟩ _ M)

theorem commute_EstSample_envRegOp_of_ne (des : Design (TC.Dat k)) (pat : Fin P.L → Bool) (a : ℝ)
    {s t j : Fin P.L} (hst : s ≠ t) (hsj : s ≠ j) (htj : t ≠ j) (r : SampleSeq P.L des)
    (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute (EstSample (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL)
        des pat a s t r)
      (envRegOp (X := Out × P.Junk) (R := R) j M) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  show Commute (EstSample ℛ des pat a s t r) _
  rw [EstSample_eq_pauli_sum ℛ des pat a hst r]
  refine (Commute.sum_left _ _ _ fun Q _ => ?_).smul_left _
  exact (commute_op1_envRegOp_of_ne P oL rL hoL hrL
      ⟨by simp, fun h => hsj (TC.Addr.slotOut.inj h)⟩ _ M).mul_left
    (commute_op1_envRegOp_of_ne P oL rL hoL hrL
      ⟨by simp, fun h => htj (TC.Addr.slotOut.inj h)⟩ _ M)

theorem commute_ordSideOp_envRegOp_of_ne {i j : Fin P.L} (hij : i ≠ j)
    (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute (ordSideOp P R k i) (envRegOp (X := Out × P.Junk) (R := R) j M) :=
  envRegOp_commute hij _ M

/-- `ordSideOp P R k i` commutes with every single-register operator `ℛ.op1 a A` (including
`a = .slotIn i` and `a = .slotOut i`, since data lenses preserve ordinary labels and box side). -/
theorem commute_ordSideOp_op1 (i : Fin P.L) (a : TC.Addr P.L) (A : CMatrix (TC.Dat k)) :
    Commute (ordSideOp P R k i)
      ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 a A) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  have hlist : ∀ (ℓ : SampleList) (B : CMatrix (TC.Dat k)),
      Commute (ordSideOp P R k i) (ℛ.op1 (listAddr ℓ i) B) := by
    intro ℓ B
    have h1 := envRegOp_ordPairOp_liftList_eq P R oL rL hoL hrL (P.pattern i) ℓ i B
    have h2 := congrArg Matrix.conjTranspose
      (envRegOp_ordPairOp_liftList_eq P R oL rL hoL hrL (P.pattern i) ℓ i Bᴴ)
    rw [envRegOp_conjTranspose, ordPairOp_conjTranspose, liftList_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
      envRegOp_conjTranspose, ordPairOp_conjTranspose, Matrix.conjTranspose_one,
      ℛ.op1_conjTranspose, Matrix.conjTranspose_conjTranspose] at h2
    exact h2.symm.trans h1
  by_cases h : a = .slotIn i ∨ a = .slotOut i
  · rcases h with rfl | rfl
    · exact hlist .uA A
    · exact hlist .v A
  · push Not at h
    exact (commute_op1_envRegOp_of_ne P oL rL hoL hrL h A (ordPairOp (P.pattern i) 1)).symm

theorem commute_ordSideOp_bellAt (i : Fin P.L) {a b : TC.Addr P.L} (hab : a ≠ b) :
    Commute (ordSideOp P R k i)
      ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).bellAt a b) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  show Commute (ordSideOp P R k i) (ℛ.bellAt a b)
  rw [ℛ.bellAt_eq_sum_pauli hab]
  refine (Commute.sum_right Finset.univ _ _ fun Q _ => ?_).smul_right _
  exact (commute_ordSideOp_op1 P oL rL hoL hrL i a _).mul_right
    (commute_ordSideOp_op1 P oL rL hoL hrL i b _)

theorem commute_ordSideOp_Ji (des : Design (TC.Dat k)) (pat : Fin P.L → Bool) (a : ℝ)
    (i : Fin P.L) (r : SampleSeq P.L des) {D_addr : TC.Addr P.L} (hD : D_addr ≠ .slotIn i) :
    Commute (ordSideOp P R k i)
      (Ji (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL)
        des pat a i r D_addr) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  show Commute (ordSideOp P R k i) (Ji ℛ des pat a i r D_addr)
  rw [Ji_eq_pauli_sum ℛ des pat a i r hD]
  refine (Commute.sum_right _ _ _ fun H _ => ?_).smul_right _
  exact (commute_ordSideOp_op1 P oL rL hoL hrL i D_addr _).mul_right
    (commute_ordSideOp_op1 P oL rL hoL hrL i (.slotIn i) _)

theorem commute_ordSideOp_JiPlus (des : Design (TC.Dat k)) (pat : Fin P.L → Bool) (a : ℝ)
    (i : Fin P.L) (r : SampleSeq P.L des) {D_addr : TC.Addr P.L} (hD : D_addr ≠ .slotIn i) :
    Commute (ordSideOp P R k i)
      (JiPlus (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL)
        des pat a i r D_addr) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  show Commute (ordSideOp P R k i) (JiPlus ℛ des pat a i r D_addr)
  rw [JiPlus, sampleJPlus_eq ℛ hD, ℛ.op2_one hD]
  have h1 := commute_ordSideOp_op1 P oL rL hoL hrL i (.slotIn i) (Cu des pat a i r)
  have h2 := commute_ordSideOp_bellAt P oL rL hoL hrL i hD
  have h3 := (commute_ordSideOp_op1 P oL rL hoL hrL i D_addr 1).mul_right
    (commute_ordSideOp_op1 P oL rL hoL hrL i (.slotIn i) 1)
  exact ((h1.mul_right (h2.add_right (h3.smul_right _))).mul_right h1).smul_right _

theorem commute_ordSideOp_EstSample (des : Design (TC.Dat k)) (pat : Fin P.L → Bool) (a : ℝ)
    (i : Fin P.L) {s t : Fin P.L} (hst : s ≠ t) (r : SampleSeq P.L des) :
    Commute (ordSideOp P R k i)
      (EstSample (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL)
        des pat a s t r) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  show Commute (ordSideOp P R k i) (EstSample ℛ des pat a s t r)
  rw [EstSample_eq_pauli_sum ℛ des pat a hst r]
  refine (Commute.sum_right _ _ _ fun Q _ => ?_).smul_right _
  exact (commute_ordSideOp_op1 P oL rL hoL hrL i (.slotOut s) _).mul_right
    (commute_ordSideOp_op1 P oL rL hoL hrL i (.slotOut t) _)

end Comm

section Norms

theorem norm_ordSideOp_le {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) (R : Type)
    [Fintype R] [DecidableEq R] (i : Fin P.L) :
    ‖ordSideOp P R k i‖ ≤ 1 := by
  refine TC.norm_le_of_sum_norm_sq_le zero_le_one fun v => ?_
  have hH := (ordSideOp_isHermitian P R k i).eq
  have hsq := ordSideOp_mul_self P R k i
  have hle : ordSideOp P R k i ≤ (1 : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k))) := by
    rw [Matrix.le_iff]
    have hsub : (1 - ordSideOp P R k i)ᴴ * (1 - ordSideOp P R k i) = 1 - ordSideOp P R k i := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsq, sub_self, sub_zero]
    rw [← hsub]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hq := TC.re_dotProduct_mulVec_le_of_le (c := 1) (by simpa using hle) v
  rw [TC.sum_norm_sq_mulVec_eq, hH, hsq]
  simpa using hq

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}

/-- Operator-norm bound on `JiPlus`: `‖J_i⁺(D)‖ ≤ 5 c_i` (holds for all `k : ℕ`, including
`k = 0` where `c_i = 0`). -/
theorem norm_JiPlus_le (ℛ : TC.Regs Ω L k) (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (a : ℝ) (i : Fin L) (r : SampleSeq L des) {D_addr : TC.Addr L} (hD : D_addr ≠ .slotIn i) :
    ‖JiPlus ℛ des pat a i r D_addr‖ ≤ 5 * ci des pat a i r := by
  by_cases hk : k = 0
  · subst hk
    have hC := Cu_posDef des pat a i r
    have hdenom : calibDenom (Cu des pat a i r) = 0 := by
      rw [calibDenom]
      have hcard : Fintype.card (TC.Dat 0) = 1 := by simp
      have h1 : ∀ M : CMatrix (TC.Dat 0), (avg M).re = (M (fun x => x.elim0) (fun x => x.elim0)).re := by
        intro M
        rw [avg, hcard, Nat.cast_one, div_one, Matrix.trace]
        simp_rw [Matrix.diag_apply]
        rw [Finset.sum_eq_single (fun x : Fin 0 => x.elim0)]
        · intro x _ hx; exact absurd (funext fun i => i.elim0) hx
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h1, pow_zero, div_one]
      have hsq : ((Cu des pat a i r ^ 2) (fun x => x.elim0) (fun x => x.elim0)).re =
          (Cu des pat a i r (fun x => x.elim0) (fun x => x.elim0)).re ^ 2 := by
        rw [sq, Matrix.mul_apply]
        rw [Finset.sum_eq_single (fun x : Fin 0 => x.elim0)]
        · have him : (Cu des pat a i r (fun x => x.elim0) (fun x => x.elim0)).im = 0 := by
            have := congrFun (congrFun hC.isHermitian.eq (fun x => x.elim0)) (fun x => x.elim0)
            rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im] at this
            exact this
          simp [Complex.mul_re, him, sq]
        · intro x _ hx; exact absurd (funext fun i => i.elim0) hx
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsq, sub_self]
    have hci0 : ci des pat a i r = 0 := by
      simp [ci, calibScalar, hdenom]
    have hJ0 : JiPlus ℛ des pat a i r D_addr = 0 := by
      simp [JiPlus, sampleJPlus, show calibScalar (Cu des pat a i r) = 0 from hci0]
    rw [hJ0, hci0, norm_zero, mul_zero]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
    have h4k : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
      calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
        _ ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk1
    have hdiv : 4 / (4 : ℝ) ^ k ≤ 1 := (div_le_one (by positivity)).2 h4k
    let X : Matrix Ω Ω ℂ :=
      ℛ.op1 (.slotIn i) (Cu des pat a i r) * ℛ.bellAt D_addr (.slotIn i) *
        ℛ.op1 (.slotIn i) (Cu des pat a i r)
    have hCuH := (Cu_posDef des pat a i r).isHermitian
    have hXH : X.IsHermitian := by
      show (ℛ.op1 (.slotIn i) (Cu des pat a i r) * ℛ.bellAt D_addr (.slotIn i) *
        ℛ.op1 (.slotIn i) (Cu des pat a i r))ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        (ℛ.op1_isHermitian _ hCuH).eq, (ℛ.bellAt_isHermitian hD).eq, ← Matrix.mul_assoc]
    have hXnorm : ‖X‖ ≤ 4 := by
      calc ‖X‖
          ≤ ‖ℛ.op1 (.slotIn i) (Cu des pat a i r) * ℛ.bellAt D_addr (.slotIn i)‖ *
              ‖ℛ.op1 (.slotIn i) (Cu des pat a i r)‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖ℛ.op1 (.slotIn i) (Cu des pat a i r)‖ * ‖ℛ.bellAt D_addr (.slotIn i)‖) *
              ‖ℛ.op1 (.slotIn i) (Cu des pat a i r)‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ (2 * 1) * 2 :=
            mul_le_mul
              (mul_le_mul ((LAppBellWordsAux.norm_op1_le ℛ _ _).trans (norm_Cu_le des pat a i r))
                (LAppBellWordsAux.norm_bellAt_le_one ℛ hD) (norm_nonneg _) (by norm_num))
              ((LAppBellWordsAux.norm_op1_le ℛ _ _).trans (norm_Cu_le des pat a i r))
              (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    have hXle : X ≤ ((4 : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) := by
      refine (TC.isHermitian_le_norm_smul_one hXH).trans ?_
      rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
      exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (sub_nonneg.2 hXnorm))
    have hci0 := ci_nonneg des pat a i r
    have hupper : JiPlus ℛ des pat a i r D_addr ≤
        ((5 * ci des pat a i r : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) := by
      refine (JiPlus_le ℛ des pat a i r hD).trans ?_
      have hinner : X + ((4 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) ≤
          ((5 : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) := by
        have h1 : ((4 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) ≤
            ((1 : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) := by
          rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
          exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (sub_nonneg.2 hdiv))
        simpa only [← add_smul, ← Complex.ofReal_add, show (4 : ℝ) + 1 = 5 by norm_num] using
          add_le_add hXle h1
      rw [Matrix.le_iff, show ((5 * ci des pat a i r : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) =
          (ci des pat a i r : ℂ) • (((5 : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ)) by
            rw [smul_smul, ← Complex.ofReal_mul, mul_comm], ← smul_sub]
      exact (Matrix.le_iff.1 hinner).smul (Complex.zero_le_real.2 hci0)
    have hpos : (JiPlus ℛ des pat a i r D_addr).PosSemidef :=
      sampleJPlus_posSemidef ℛ hD (Cu_posDef des pat a i r).posSemidef
    have hlower : -(((5 * ci des pat a i r : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ)) ≤
        JiPlus ℛ des pat a i r D_addr := by
      rw [Matrix.le_iff, sub_neg_eq_add]
      exact hpos.add (Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by linarith)))
    exact TC.norm_le_of_le_le hpos.isHermitian (by linarith) hlower hupper

/-- Operator-norm bound on `Ji`: `‖J_i(D)‖ ≤ 5 c_i` (from `±J_i ⪯ J_i⁺` and `norm_JiPlus_le`). -/
theorem norm_Ji_le (ℛ : TC.Regs Ω L k) (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (a : ℝ) (i : Fin L) (r : SampleSeq L des) {D_addr : TC.Addr L} (hD : D_addr ≠ .slotIn i) :
    ‖Ji ℛ des pat a i r D_addr‖ ≤ 5 * ci des pat a i r := by
  have hpm := Ji_pm_le ℛ des pat a i r hD
  have hpos := posSemidef_of_pm hpm
  have hle : JiPlus ℛ des pat a i r D_addr ≤
      ((5 * ci des pat a i r : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) := by
    refine (TC.isHermitian_le_norm_smul_one hpos.isHermitian).trans ?_
    rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
    exact Matrix.PosSemidef.one.smul
      (Complex.zero_le_real.2 (sub_nonneg.2 (norm_JiPlus_le ℛ des pat a i r hD)))
  exact norm_le_of_pm hpm (by linarith [ci_nonneg des pat a i r]) hle

theorem norm_JiPlus_le_fifteen (ℛ : TC.Regs Ω L k) (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k) (i : Fin L) (r : SampleSeq L des)
    {D_addr : TC.Addr L} (hD : D_addr ≠ .slotIn i) :
    ‖JiPlus ℛ des pat a i r D_addr‖ ≤ 15 :=
  (norm_JiPlus_le ℛ des pat a i r hD).trans
    (by linarith [c_le des pat a ha hlam0 hlam hbd i r])

theorem norm_Ji_le_fifteen (ℛ : TC.Regs Ω L k) (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k) (i : Fin L) (r : SampleSeq L des)
    {D_addr : TC.Addr L} (hD : D_addr ≠ .slotIn i) :
    ‖Ji ℛ des pat a i r D_addr‖ ≤ 15 :=
  (norm_Ji_le ℛ des pat a i r hD).trans
    (by linarith [c_le des pat a ha hlam0 hlam hbd i r])

/-- Operator-norm bound on `EstSample`: `‖E_{st}‖ ≤ (2 (1 + 2λ))²` for `s ≠ t`. -/
theorem norm_EstSample_le (ℛ : TC.Regs Ω L k) (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k) {s t : Fin L} (hst : s ≠ t)
    (r : SampleSeq L des) :
    ‖EstSample ℛ des pat a s t r‖ ≤ (2 * (1 + 2 * lam)) ^ 2 := by
  have hne : (TC.Addr.slotOut s : TC.Addr L) ≠ .slotOut t :=
    fun h => hst (TC.Addr.slotOut.inj h)
  have hRv : ‖ℛ.op1 (.slotOut s) (Rv des pat a s r)‖ ≤ 2 * (1 + 2 * lam) :=
    (LAppBellWordsAux.norm_op1_le ℛ _ _).trans (norm_Rv_le des pat a ha hlam0 hbd s r)
  have hB : ‖ℛ.bellAt (.slotOut s) (.slotOut t)‖ ≤ 1 :=
    LAppBellWordsAux.norm_bellAt_le_one ℛ hne
  have hR0 : 0 ≤ 2 * (1 + 2 * lam) := by linarith
  calc ‖EstSample ℛ des pat a s t r‖
      ≤ ‖ℛ.op1 (.slotOut s) (Rv des pat a s r) * ℛ.bellAt (.slotOut s) (.slotOut t)‖ *
          ‖ℛ.op1 (.slotOut s) (Rv des pat a s r)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖ℛ.op1 (.slotOut s) (Rv des pat a s r)‖ * ‖ℛ.bellAt (.slotOut s) (.slotOut t)‖) *
          ‖ℛ.op1 (.slotOut s) (Rv des pat a s r)‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (2 * (1 + 2 * lam) * 1) * (2 * (1 + 2 * lam)) :=
        mul_le_mul (mul_le_mul hRv hB (norm_nonneg _) hR0) hRv (norm_nonneg _) (by linarith)
    _ = (2 * (1 + 2 * lam)) ^ 2 := by ring

theorem norm_EstSample_le_quarter (ℛ : TC.Regs Ω L k) (des : Design (TC.Dat k))
    (pat : Fin L → Bool) (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k) {s t : Fin L} (hst : s ≠ t)
    (r : SampleSeq L des) :
    ‖EstSample ℛ des pat a s t r‖ ≤ 25 / 4 :=
  (norm_EstSample_le ℛ des pat a ha hlam0 hbd hst r).trans (by nlinarith)

end Norms

end CommAndNorm

/-! ### Pullout lemmas, per-summand tails, and `coherent_exceptional_set` (`[H15]` (1)–(2)) -/

section ExceptionalSet

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
  (hoL : oL.Lawful) (hrL : rL.Lawful)
  (des : Design (TC.Dat k))

/-- If every `j ∈ s.badSlots` carries `1` or `0` in `K`, then `s.postOp r` commutes with
`envTensorOut P R K`. -/
theorem commute_postOp_envTensorOut (s : CoherentSummand P R des) (r : SampleSeq P.L des)
    (K : Fin P.L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
    (hK : ∀ j ∈ s.badSlots, K j = 1 ∨ K j = 0) :
    Commute (s.postOp r) (envTensorOut P R K) := by
  by_cases hz : ∃ j ∈ s.badSlots, K j = 0
  · obtain ⟨j, _, hj⟩ := hz
    rw [LAppCoherentAux.envTensorOut_eq_zero_of_eq_zero P R hj]
    exact Commute.zero_right _
  · push Not at hz
    have hKeq : K = fun j => if j ∈ s.badSlotsᶜ then K j else 1 := by
      funext j
      by_cases hj : j ∈ s.badSlots
      · simp [hj, (hK j hj).resolve_right (hz j hj)]
      · simp [hj]
    rw [hKeq, LAppCoherentAux.envTensorOut_eq_noncommProd]
    exact Finset.noncommProd_commute _ _ _ _ fun j hj =>
      s.hpost_comm r j (by simpa using hj) (K j)

/-- If every register address in `S` belongs to a slot outside `s.badSlots`, then `s.postOp r`
commutes with `regCountProj ℛ S z c`. -/
theorem commute_postOp_regCountProj (s : CoherentSummand P R des) (r : SampleSeq P.L des)
    (S : Finset (TC.Addr P.L))
    (hS : ∀ a ∈ S, ∃ j, j ∉ s.badSlots ∧ (a = .slotIn j ∨ a = .slotOut j))
    (z : TC.Dat k → ℂ) (c : ℕ) :
    Commute (s.postOp r)
      (regCountProj (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL)
        S z c) := by
  unfold regCountProj regDirWord
  refine Commute.sum_right _ _ _ fun A _ => ?_
  refine Finset.noncommProd_commute _ _ _ _ fun a ha => ?_
  obtain ⟨j, hj, rfl | rfl⟩ := hS a ha
  · rw [LAppCoherentAux.cfg_op1_slotIn_eq_envRegOp]
    exact s.hpost_comm r j hj _
  · rw [LAppCoherentAux.cfg_op1_slotOut_eq_envRegOp]
    exact s.hpost_comm r j hj _

/-- `junkMap` intertwines `regCountProj` on any register finset `S` not containing `.out`. -/
theorem junkMap_mul_regCountProj {J₁ J₂ : Type} [Fintype J₁] [DecidableEq J₁]
    [Fintype J₂] [DecidableEq J₂] {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    [TC.HasData Lab k] {L : ℕ}
    (oL₁ : TC.Lens (Out × J₁) (TC.Dat k)) (hoL₁ : oL₁.Lawful)
    (oL₂ : TC.Lens (Out × J₂) (TC.Dat k)) (hoL₂ : oL₂.Lawful)
    (rL' : TC.Lens R (TC.Dat k)) (hrL' : rL'.Lawful)
    (E : Matrix J₁ J₂ ℂ) {S : Finset (TC.Addr L)} (hS : TC.Addr.out ∉ S)
    (z : TC.Dat k → ℂ) (c : ℕ) :
    regCountProj (TC.Regs.cfg (L := L) (Lab := Lab) oL₁ rL' hoL₁ hrL') S z c *
        junkMap (Out := Out) (R := R) (Lab := Lab) (L := L) E =
      junkMap (Out := Out) (R := R) (Lab := Lab) (L := L) E *
        regCountProj (TC.Regs.cfg (L := L) (Lab := Lab) oL₂ rL' hoL₂ hrL') S z c := by
  let ℛ₁ := TC.Regs.cfg (L := L) (Lab := Lab) oL₁ rL' hoL₁ hrL'
  let ℛ₂ := TC.Regs.cfg (L := L) (Lab := Lab) oL₂ rL' hoL₂ hrL'
  let JM := junkMap (Out := Out) (R := R) (Lab := Lab) (L := L) E
  have hop1 : ∀ a ∈ S, ∀ M : CMatrix (TC.Dat k), ℛ₁.op1 a M * JM = JM * ℛ₂.op1 a M := by
    intro a ha M
    have hne : a ≠ .out := fun h => hS (h ▸ ha)
    rw [show ℛ₁.op1 a M = (1 : CMatrix (Out × J₁)) ⊗ₖ (TC.Regs.refEnv rL' hrL').op1 a M from
        TC.Regs.cfg_op1_of_ne_out oL₁ rL' hoL₁ hrL' hne M,
      show ℛ₂.op1 a M = (1 : CMatrix (Out × J₂)) ⊗ₖ (TC.Regs.refEnv rL' hrL').op1 a M from
        TC.Regs.cfg_op1_of_ne_out oL₂ rL' hoL₂ hrL' hne M]
    simp only [JM, junkMap, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hword : ∀ (T A : Finset (TC.Addr L)), T ⊆ S →
      regDirWord ℛ₁ T A z * JM = JM * regDirWord ℛ₂ T A z := by
    intro T A hT
    unfold regDirWord
    induction T using Finset.induction_on with
    | empty => simp [Finset.noncommProd_empty]
    | @insert a T ha ih =>
      have haS : a ∈ S := hT (Finset.mem_insert_self a T)
      have hTS : T ⊆ S := (Finset.subset_insert a T).trans hT
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
        Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
        Matrix.mul_assoc, ih hTS, ← Matrix.mul_assoc, hop1 a haS, Matrix.mul_assoc]
  unfold regCountProj
  rw [Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun A _ =>
    hword S A (Finset.Subset.refl S)

/-- **General pullout lemma** (for `LAppCoherent` and `LAppDerivG`): on any `envTensorOut`
leaving `s.badSlots` trivial (`1` or `0`) and any count projection `regCountProj ℛ S z c` on
slots outside `s.badSlots`, `s.postOp r` and `s.junkOp` pull out with factor `s.normBound ^ 2`,
reducing the expectation to the genuine isometric protocol `s.sched.toProtocol`. -/
theorem regCountProj_envTensorOut_coherentSummand_le (s : CoherentSummand P R des)
    (r : SampleSeq P.L des)
    (K : Fin P.L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
    (hK : ∀ j ∈ s.badSlots, K j = 1 ∨ K j = 0)
    (S : Finset (TC.Addr P.L))
    (hS : ∀ a ∈ S, ∃ j, j ∉ s.badSlots ∧ (a = .slotIn j ∨ a = .slotOut j))
    {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1) (c : ℕ) :
    let ℛ_P := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let ℛ_Q := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      TC.Lens.empty rL TC.Lens.Lawful.empty hrL
    (star (envTensorOut P R K *ᵥ s.vec r) ⬝ᵥ
        (regCountProj ℛ_P S z c *ᵥ (envTensorOut P R K *ᵥ s.vec r))).re ≤
      s.normBound ^ 2 *
        (star (envTensorOut s.sched.toProtocol R K *ᵥ
            recFinal s.sched.toProtocol des s.VA s.VB s.ψ r) ⬝ᵥ
          (regCountProj ℛ_Q S z c *ᵥ
            (envTensorOut s.sched.toProtocol R K *ᵥ
              recFinal s.sched.toProtocol des s.VA s.VB s.ψ r))).re := by
  intro ℛ_P ℛ_Q
  have hout : TC.Addr.out ∉ S := by
    intro h
    obtain ⟨j, _, hj | hj⟩ := hS .out h <;> simp at hj
  have hQP_h := regCountProj_isHermitian ℛ_P S z c
  have hQP_sq : regCountProj ℛ_P S z c * regCountProj ℛ_P S z c = regCountProj ℛ_P S z c := by
    simpa using regCountProj_mul_regCountProj ℛ_P S hz c c
  have hQQ_h := regCountProj_isHermitian ℛ_Q S z c
  have hQQ_sq : regCountProj ℛ_Q S z c * regCountProj ℛ_Q S z c = regCountProj ℛ_Q S z c := by
    simpa using regCountProj_mul_regCountProj ℛ_Q S hz c c
  let v := recFinal s.sched.toProtocol des s.VA s.VB s.ψ r
  let u := envTensorOut s.sched.toProtocol R K *ᵥ v
  let JM := junkMap (Out := Out) (R := R) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (L := P.L) s.junkOp
  have hpull : regCountProj ℛ_P S z c *ᵥ (envTensorOut P R K *ᵥ s.vec r) =
      s.postOp r *ᵥ (JM *ᵥ (regCountProj ℛ_Q S z c *ᵥ u)) := by
    calc regCountProj ℛ_P S z c *ᵥ (envTensorOut P R K *ᵥ (s.postOp r *ᵥ (JM *ᵥ v)))
        = regCountProj ℛ_P S z c *ᵥ (s.postOp r *ᵥ (envTensorOut P R K *ᵥ (JM *ᵥ v))) :=
            congrArg (regCountProj ℛ_P S z c *ᵥ ·) (by
              rw [Matrix.mulVec_mulVec,
                (commute_postOp_envTensorOut P des s r K hK).symm.eq,
                ← Matrix.mulVec_mulVec])
      _ = s.postOp r *ᵥ (regCountProj ℛ_P S z c *ᵥ (envTensorOut P R K *ᵥ (JM *ᵥ v))) := by
            rw [Matrix.mulVec_mulVec,
              (commute_postOp_regCountProj P oL rL hoL hrL des s r S hS z c).symm.eq,
              ← Matrix.mulVec_mulVec]
      _ = s.postOp r *ᵥ (regCountProj ℛ_P S z c *ᵥ (JM *ᵥ u)) :=
            congrArg (fun x => s.postOp r *ᵥ (regCountProj ℛ_P S z c *ᵥ x)) (by
              rw [Matrix.mulVec_mulVec,
                (LAppCoherentAux.junkMap_mul_envTensorOut P R (SameSched.refl P) s.sched
                  s.junkOp K).symm,
                ← Matrix.mulVec_mulVec])
      _ = s.postOp r *ᵥ (JM *ᵥ (regCountProj ℛ_Q S z c *ᵥ u)) :=
            congrArg (s.postOp r *ᵥ ·) (by
              rw [Matrix.mulVec_mulVec,
                junkMap_mul_regCountProj (k := k) (Out := Out) (R := R) oL hoL
                  TC.Lens.empty TC.Lens.Lawful.empty rL hrL s.junkOp hout z c,
                ← Matrix.mulVec_mulVec])
  have hpost2 : ‖s.postOp r‖ ^ 2 ≤ s.normBound ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (s.hpost_norm r) 2
  have hL : (star (envTensorOut P R K *ᵥ s.vec r) ⬝ᵥ
        (regCountProj ℛ_P S z c *ᵥ (envTensorOut P R K *ᵥ s.vec r))).re =
      ∑ ω, ‖(regCountProj ℛ_P S z c *ᵥ (envTensorOut P R K *ᵥ s.vec r)) ω‖ ^ 2 := by
    have h := (TC.sum_norm_sq_mulVec_eq (regCountProj ℛ_P S z c)
      (envTensorOut P R K *ᵥ s.vec r)).symm
    rw [hQP_h.eq, hQP_sq] at h
    exact h
  rw [hL, hpull]
  calc ∑ ω, ‖(s.postOp r *ᵥ (JM *ᵥ (regCountProj ℛ_Q S z c *ᵥ u))) ω‖ ^ 2
      ≤ ‖s.postOp r‖ ^ 2 * ∑ ω, ‖(JM *ᵥ (regCountProj ℛ_Q S z c *ᵥ u)) ω‖ ^ 2 :=
        TC.sum_norm_sq_mulVec_le (s.postOp r) _
    _ ≤ s.normBound ^ 2 * ∑ ω, ‖(JM *ᵥ (regCountProj ℛ_Q S z c *ᵥ u)) ω‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hpost2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ s.normBound ^ 2 * ∑ ω, ‖(regCountProj ℛ_Q S z c *ᵥ u) ω‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (junkMap_mulVec_normSq_le s.hjunk _) (sq_nonneg _)
    _ = s.normBound ^ 2 * (star u ⬝ᵥ (regCountProj ℛ_Q S z c *ᵥ u)).re := by
        congr 1
        rw [TC.sum_norm_sq_mulVec_eq, hQQ_h.eq, hQQ_sq]

open Classical in
/-- **Bad-sample mass of one `CoherentSummand`** (`[H15]` (2)): controlled directly by
`LAppGoodSamples.bad_mass_le_exp` on `s.sched.toProtocol`. -/
theorem coherentSummand_bad_mass_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) {K : ℝ} (hK : 40 ≤ K) (s : CoherentSummand P R des) :
    ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r ∉ Good des P.pattern HP.T₀ K),
        ∑ ω, ‖s.vec r ω‖ ^ 2 ≤
      10 * s.normBound ^ 2 * Real.exp (-(1 / 16 : ℝ) * K * HP.b) := by
  let Q := recordLaw s.sched.toProtocol des s.VA s.VB s.hA s.hB s.ψ s.hψ
  have hpt : ∀ r : SampleSeq P.L des, ∑ ω, ‖s.vec r ω‖ ^ 2 ≤ s.normBound ^ 2 * Q.mass r := by
    intro r
    have hpost2 : ‖s.postOp r‖ ^ 2 ≤ s.normBound ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (s.hpost_norm r) 2
    calc ∑ ω, ‖s.vec r ω‖ ^ 2
        ≤ ‖s.postOp r‖ ^ 2 * ∑ ω, ‖(junkMap (Out := Out) (R := R)
            (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (L := P.L) s.junkOp *ᵥ
            recFinal s.sched.toProtocol des s.VA s.VB s.ψ r) ω‖ ^ 2 :=
          TC.sum_norm_sq_mulVec_le _ _
      _ ≤ s.normBound ^ 2 * ∑ ω, ‖(junkMap (Out := Out) (R := R)
            (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (L := P.L) s.junkOp *ᵥ
            recFinal s.sched.toProtocol des s.VA s.VB s.ψ r) ω‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hpost2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ s.normBound ^ 2 * ∑ ω, ‖recFinal s.sched.toProtocol des s.VA s.VB s.ψ r ω‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (junkMap_mulVec_normSq_le s.hjunk _) (sq_nonneg _)
      _ = s.normBound ^ 2 * Q.mass r := by
          rw [devLaw_mass]; rfl
  let Bad := (Good des P.pattern HP.T₀ K)ᶜ
  have hmass_eq : ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
        r ∉ Good des P.pattern HP.T₀ K), Q.mass r =
      (Q.law.toOuterMeasure Bad).toReal := by
    have hto : Q.law.toOuterMeasure Bad = ∑ r ∈ Finset.univ.filter (fun r => r ∈ Bad),
        ENNReal.ofReal (Q.mass r) := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r ∈ Bad
      · rw [Set.indicator_of_mem hr, if_pos hr]; exact (Q.ofReal_mass r).symm
      · simp [hr]
    rw [hto, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top]
    simp only [Bad, Set.mem_compl_iff]
    exact Finset.sum_congr rfl fun r _ => (ENNReal.toReal_ofReal (Q.mass_nonneg r)).symm
  have hbad := bad_mass_le_exp s.sched.toProtocol des s.VA s.VB s.hA s.hB s.ψ s.hψ HP hL hK
  have hbad_real : (Q.law.toOuterMeasure Bad).toReal ≤
      10 * Real.exp (-(1 / 16 : ℝ) * K * HP.b) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  calc ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r ∉ Good des P.pattern HP.T₀ K),
          ∑ ω, ‖s.vec r ω‖ ^ 2
      ≤ s.normBound ^ 2 * ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
          r ∉ Good des P.pattern HP.T₀ K), Q.mass r := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r _ => hpt r
    _ = s.normBound ^ 2 * (Q.law.toOuterMeasure Bad).toReal := by rw [hmass_eq]
    _ ≤ s.normBound ^ 2 * (10 * Real.exp (-(1 / 16 : ℝ) * K * HP.b)) :=
        mul_le_mul_of_nonneg_left hbad_real (sq_nonneg _)
    _ = 10 * s.normBound ^ 2 * Real.exp (-(1 / 16 : ℝ) * K * HP.b) := by ring

open Classical in
/-- **Directional count tail of one `CoherentSummand`** (`[H15]` (2), FL18): on `Good K`,
allowing slack `q ≥ s.badSlots.card` in the count threshold, the upper-count tail of
`survOut rs *ᵥ s.vec` is bounded by `3 s.normBound² exp(-u b / 102)`. -/
theorem coherentSummand_dir_tail_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) {K u : ℝ} (hlam : cs.lam ≤ 1 / 4) (hKlam : K * cs.lam ≤ 1 / 4)
    (hu : 1 ≤ u) (ℓ : SampleList) (mask : Fin P.L → Bool)
    (hmask : ∀ i, mask i = true → inList P.pattern ℓ i = true)
    (transp : Bool) (htransp : ∀ i, mask i = true → decide (ℓ = .v ∧ P.pattern i = true) = transp)
    (s : CoherentSummand P R des) {q : ℕ} (hq : s.badSlots.card ≤ q)
    {z : TC.Dat k → ℂ} (hz : star z ⬝ᵥ z = 1) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let K₁ := ⌊(1 / 2 : ℝ) * (2 / cs.lam + u) * HP.T₀⌋₊
    let vSurv (rs : Fin P.L → SurvRec des) :=
      survOut P R des HP.a ℓ mask rs *ᵥ s.vec (fun j => (rs j).sample)
    ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
        (fun j => (rs j).sample) ∈ Good des P.pattern HP.T₀ K),
      ∑ c ∈ (Finset.range ((survAddrs ℓ rs).card + 1)).filter (fun c => K₁ + q < c),
        (star (vSurv rs) ⬝ᵥ (regCountProj ℛ (survAddrs ℓ rs) z c *ᵥ vSurv rs)).re ≤
      3 * s.normBound ^ 2 * Real.exp (-(u * HP.b / 102)) := by
  intro ℛ K₁ vSurv
  let mask' : Fin P.L → Bool := fun j => mask j && decide (j ∉ s.badSlots)
  have hsub : ∀ j, mask' j = true → mask j = true := fun j h => by
    simp only [mask', Bool.and_eq_true] at h; exact h.1
  have hmask' : ∀ i, mask' i = true → inList P.pattern ℓ i = true := fun i h => hmask i (hsub i h)
  have htransp' : ∀ i, mask' i = true → decide (ℓ = .v ∧ P.pattern i = true) = transp :=
    fun i h => htransp i (hsub i h)
  let ℛ_Q := TC.Regs.cfg (X := Out × s.sched.toProtocol.Junk) (L := P.L)
    (Lab := LC.Lab2 k ⊕ LC.Lab2 k) TC.Lens.empty rL TC.Lens.Lawful.empty hrL
  let GoodR := Finset.univ.filter (fun r : SampleSeq P.L des => r ∈ Good des P.pattern HP.T₀ K)
  have hstep1 : ∀ rs : Fin P.L → SurvRec des,
      ∑ c ∈ (Finset.range ((survAddrs ℓ rs).card + 1)).filter (fun c => K₁ + q < c),
        (star (vSurv rs) ⬝ᵥ (regCountProj ℛ (survAddrs ℓ rs) z c *ᵥ vSurv rs)).re ≤
      ∑ c ∈ (Finset.range ((((survSlots rs).filter (fun j => mask' j = true)).image
            (listAddr ℓ)).card + 1)).filter (fun c => K₁ < c),
        (star (vSurv rs) ⬝ᵥ
          (regCountProj ℛ (((survSlots rs).filter (fun j => mask' j = true)).image
            (listAddr ℓ)) z c *ᵥ vSurv rs)).re := by
    intro rs
    by_cases hall : ∀ j ∈ survSlots rs, mask j = true
    · let S_good := ((survSlots rs).filter (fun j => mask' j = true)).image (listAddr ℓ)
      let S_bad := ((survSlots rs).filter (fun j => j ∈ s.badSlots)).image (listAddr ℓ)
      have hunion : survAddrs ℓ rs = S_good ∪ S_bad := by
        ext a
        simp only [survAddrs, S_good, S_bad, Finset.mem_union, Finset.mem_image,
          Finset.mem_filter, mask', Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨j, hj, rfl⟩
          by_cases hjb : j ∈ s.badSlots
          · exact Or.inr ⟨j, ⟨hj, hjb⟩, rfl⟩
          · exact Or.inl ⟨j, ⟨hj, hall j hj, hjb⟩, rfl⟩
        · rintro (⟨j, ⟨hj, _, _⟩, rfl⟩ | ⟨j, ⟨hj, _⟩, rfl⟩) <;> exact ⟨j, hj, rfl⟩
      have hdisj : Disjoint S_good S_bad := by
        rw [Finset.disjoint_left]
        rintro a ha₁ ha₂
        simp only [S_good, S_bad, Finset.mem_image, Finset.mem_filter, mask',
          Bool.and_eq_true, decide_eq_true_eq] at ha₁ ha₂
        obtain ⟨j₁, ⟨_, _, hj₁⟩, rfl⟩ := ha₁
        obtain ⟨j₂, ⟨_, hj₂⟩, heq⟩ := ha₂
        exact hj₁ ((listAddr_injective ℓ heq) ▸ hj₂)
      have hcard_bad : S_bad.card ≤ q := by
        refine (Finset.card_image_le.trans ?_).trans hq
        exact Finset.card_le_card fun j hj => (Finset.mem_filter.1 hj).2
      rw [hunion]
      exact sum_regCountProj_gt_union_le ℛ hdisj hcard_bad hz K₁ (vSurv rs)
    · push Not at hall
      obtain ⟨j, hj, hmj⟩ := hall
      have h0 : vSurv rs = 0 := by
        simp only [vSurv, LAppCoherentAux.survOut_eq_zero_of_unmasked_surv P R des HP.a ℓ mask
          (Bool.eq_false_iff.2 hmj) (Finset.mem_filter.1 hj).2, Matrix.zero_mulVec]
      simp [h0]
  have hfiber_le : ∀ r : SampleSeq P.L des,
      ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
        ∑ c ∈ (Finset.range ((((survSlots rs).filter (fun j => mask' j = true)).image
              (listAddr ℓ)).card + 1)).filter (fun c => K₁ < c),
          (star (vSurv rs) ⬝ᵥ
            (regCountProj ℛ (((survSlots rs).filter (fun j => mask' j = true)).image
              (listAddr ℓ)) z c *ᵥ vSurv rs)).re ≤
      s.normBound ^ 2 *
        ∑ rs' ∈ Finset.univ.filter (fun rs' : Fin P.L → SurvRec des =>
            (fun j => (rs' j).sample) = r),
          ∑ c ∈ (Finset.range ((survAddrs ℓ rs').card + 1)).filter (fun c => K₁ < c),
            (star (survOut s.sched.toProtocol R des HP.a ℓ mask' rs' *ᵥ
                recFinal s.sched.toProtocol des s.VA s.VB s.ψ r) ⬝ᵥ
              (regCountProj ℛ_Q (survAddrs ℓ rs') z c *ᵥ
                (survOut s.sched.toProtocol R des HP.a ℓ mask' rs' *ᵥ
                  recFinal s.sched.toProtocol des s.VA s.VB s.ψ r))).re := by
    intro r
    have hswap1 : ∀ (f : (Fin P.L → SurvRec des) → ℕ → ℝ)
        (g : (Fin P.L → SurvRec des) → ℕ), (∀ rs, g rs ≤ P.L) →
        ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
            (fun j => (rs j).sample) = r),
          ∑ c ∈ (Finset.range (g rs + 1)).filter (fun c => K₁ < c), f rs c =
        ∑ c ∈ (Finset.range (P.L + 1)).filter (fun c => K₁ < c),
          ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
              (fun j => (rs j).sample) = r),
            if c ≤ g rs then f rs c else 0 := by
      intro f g hg
      have hpad : ∀ rs, ∑ c ∈ (Finset.range (g rs + 1)).filter (fun c => K₁ < c), f rs c =
          ∑ c ∈ (Finset.range (P.L + 1)).filter (fun c => K₁ < c),
            if c ≤ g rs then f rs c else 0 := by
        intro rs
        rw [← Finset.sum_filter]
        congr 1; ext c
        simp only [Finset.mem_filter, Finset.mem_range]
        have := hg rs; omega
      simp_rw [hpad]; exact Finset.sum_comm
    have hsub_eq : ∀ c : ℕ,
        ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
            (fun j => (rs j).sample) = r),
          (star (vSurv rs) ⬝ᵥ
            (regCountProj ℛ (((survSlots rs).filter (fun j => mask' j = true)).image
              (listAddr ℓ)) z c *ᵥ vSurv rs)).re =
        ∑ rs' ∈ Finset.univ.filter (fun rs' : Fin P.L → SurvRec des =>
            (fun j => (rs' j).sample) = r),
          (star (survOut P R des HP.a ℓ mask' rs' *ᵥ s.vec r) ⬝ᵥ
            (regCountProj ℛ (survAddrs ℓ rs') z c *ᵥ
              (survOut P R des HP.a ℓ mask' rs' *ᵥ s.vec r))).re := by
      intro c
      have := sum_regCountProj_survOut_submask P R oL rL hoL hrL des HP.a ℓ mask mask' hsub r
        (s.vec r) z c
      refine (Finset.sum_congr rfl fun rs hrs => ?_).trans this
      simp only [vSurv, (Finset.mem_filter.1 hrs).2]
      rfl
    have hvanish : ∀ (rs : Fin P.L → SurvRec des) (c : ℕ),
        ((survSlots rs).filter (fun j => mask' j = true)).card < c →
        regCountProj ℛ (((survSlots rs).filter (fun j => mask' j = true)).image
          (listAddr ℓ)) z c = 0 := by
      intro rs c hc
      have hcard : (((survSlots rs).filter (fun j => mask' j = true)).image
          (listAddr ℓ)).card < c := by rwa [Finset.card_image_of_injective _ (listAddr_injective ℓ)]
      simp [regCountProj, Finset.powersetCard_eq_empty.2 hcard]
    have hvanish' : ∀ (rs' : Fin P.L → SurvRec des) (c : ℕ),
        (survAddrs ℓ rs').card < c →
        regCountProj ℛ (survAddrs ℓ rs') z c = 0 := fun rs' c hc => by
      simp [regCountProj, Finset.powersetCard_eq_empty.2 hc]
    have hvanishQ : ∀ (rs' : Fin P.L → SurvRec des) (c : ℕ),
        (survAddrs ℓ rs').card < c →
        regCountProj ℛ_Q (survAddrs ℓ rs') z c = 0 := fun rs' c hc => by
      simp [regCountProj, Finset.powersetCard_eq_empty.2 hc]
    have hpull_rs' : ∀ (rs' : Fin P.L → SurvRec des) (c : ℕ),
        (star (survOut P R des HP.a ℓ mask' rs' *ᵥ s.vec r) ⬝ᵥ
          (regCountProj ℛ (survAddrs ℓ rs') z c *ᵥ
            (survOut P R des HP.a ℓ mask' rs' *ᵥ s.vec r))).re ≤
        s.normBound ^ 2 *
          (star (survOut s.sched.toProtocol R des HP.a ℓ mask' rs' *ᵥ
              recFinal s.sched.toProtocol des s.VA s.VB s.ψ r) ⬝ᵥ
            (regCountProj ℛ_Q (survAddrs ℓ rs') z c *ᵥ
              (survOut s.sched.toProtocol R des HP.a ℓ mask' rs' *ᵥ
                recFinal s.sched.toProtocol des s.VA s.VB s.ψ r))).re := by
      intro rs' c
      by_cases hbad_surv : ∃ j ∈ s.badSlots, rs' j = .survive
      · obtain ⟨j, hj, hrsj⟩ := hbad_surv
        have hmj : mask' j = false := by simp [mask', hj]
        have h0P : survOut P R des HP.a ℓ mask' rs' = 0 :=
          LAppCoherentAux.survOut_eq_zero_of_unmasked_surv P R des HP.a ℓ mask' hmj hrsj
        have h0Q : survOut s.sched.toProtocol R des HP.a ℓ mask' rs' = 0 :=
          LAppCoherentAux.survOut_eq_zero_of_unmasked_surv s.sched.toProtocol R des HP.a ℓ
            mask' hmj hrsj
        simp [h0P, h0Q]
      · push Not at hbad_surv
        have hK' : ∀ j ∈ s.badSlots,
            survStepKraus des P.pattern HP.a ℓ mask' j (fun i => (rs' i).sample) (rs' j) = 1 ∨
            survStepKraus des P.pattern HP.a ℓ mask' j (fun i => (rs' i).sample) (rs' j) = 0 := by
          intro j hj
          have hmj : mask' j = false := by simp [mask', hj]
          cases hr : rs' j with
          | sampled _ _ => left; simp [survStepKraus]
          | discard => left; simp [survStepKraus, hmj]
          | survive => exact absurd hr (hbad_surv j hj)
        have hS' : ∀ a ∈ survAddrs ℓ rs',
            ∃ j, j ∉ s.badSlots ∧ (a = .slotIn j ∨ a = .slotOut j) := by
          intro a ha
          simp only [survAddrs, Finset.mem_image, survSlots, Finset.mem_filter,
            Finset.mem_univ, true_and] at ha
          obtain ⟨j, hj, rfl⟩ := ha
          refine ⟨j, fun hjb => hbad_surv j hjb hj, ?_⟩
          cases ℓ <;> simp [listAddr]
        exact regCountProj_envTensorOut_coherentSummand_le P oL rL hoL hrL des s r _ hK'
          (survAddrs ℓ rs') hS' hz c
    calc ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
              (fun j => (rs j).sample) = r),
            ∑ c ∈ (Finset.range ((((survSlots rs).filter (fun j => mask' j = true)).image
                (listAddr ℓ)).card + 1)).filter (fun c => K₁ < c),
              (star (vSurv rs) ⬝ᵥ
                (regCountProj ℛ (((survSlots rs).filter (fun j => mask' j = true)).image
                  (listAddr ℓ)) z c *ᵥ vSurv rs)).re
        = ∑ c ∈ (Finset.range (P.L + 1)).filter (fun c => K₁ < c),
            ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
                (fun j => (rs j).sample) = r),
              (star (vSurv rs) ⬝ᵥ
                (regCountProj ℛ (((survSlots rs).filter (fun j => mask' j = true)).image
                  (listAddr ℓ)) z c *ᵥ vSurv rs)).re := by
          rw [hswap1 _ _ (fun rs => Finset.card_image_le.trans
            ((Finset.card_le_univ _).trans (by simp)))]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun rs _ => ?_
          by_cases hc : c ≤ (((survSlots rs).filter (fun j => mask' j = true)).image
              (listAddr ℓ)).card
          · rw [if_pos hc]
          · rw [if_neg hc]
            have hlt : ((survSlots rs).filter (fun j => mask' j = true)).card < c := by
              rw [Finset.card_image_of_injective _ (listAddr_injective ℓ)] at hc; omega
            simp [hvanish rs c hlt]
      _ = ∑ c ∈ (Finset.range (P.L + 1)).filter (fun c => K₁ < c),
            ∑ rs' ∈ Finset.univ.filter (fun rs' : Fin P.L → SurvRec des =>
                (fun j => (rs' j).sample) = r),
              (star (survOut P R des HP.a ℓ mask' rs' *ᵥ s.vec r) ⬝ᵥ
                (regCountProj ℛ (survAddrs ℓ rs') z c *ᵥ
                  (survOut P R des HP.a ℓ mask' rs' *ᵥ s.vec r))).re :=
          Finset.sum_congr rfl fun c _ => hsub_eq c
      _ ≤ ∑ c ∈ (Finset.range (P.L + 1)).filter (fun c => K₁ < c),
            ∑ rs' ∈ Finset.univ.filter (fun rs' : Fin P.L → SurvRec des =>
                (fun j => (rs' j).sample) = r),
              s.normBound ^ 2 *
                (star (survOut s.sched.toProtocol R des HP.a ℓ mask' rs' *ᵥ
                    recFinal s.sched.toProtocol des s.VA s.VB s.ψ r) ⬝ᵥ
                  (regCountProj ℛ_Q (survAddrs ℓ rs') z c *ᵥ
                    (survOut s.sched.toProtocol R des HP.a ℓ mask' rs' *ᵥ
                      recFinal s.sched.toProtocol des s.VA s.VB s.ψ r))).re :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun rs' _ => hpull_rs' rs' c
      _ = s.normBound ^ 2 *
            ∑ rs' ∈ Finset.univ.filter (fun rs' : Fin P.L → SurvRec des =>
                (fun j => (rs' j).sample) = r),
              ∑ c ∈ (Finset.range ((survAddrs ℓ rs').card + 1)).filter (fun c => K₁ < c),
                (star (survOut s.sched.toProtocol R des HP.a ℓ mask' rs' *ᵥ
                    recFinal s.sched.toProtocol des s.VA s.VB s.ψ r) ⬝ᵥ
                  (regCountProj ℛ_Q (survAddrs ℓ rs') z c *ᵥ
                    (survOut s.sched.toProtocol R des HP.a ℓ mask' rs' *ᵥ
                      recFinal s.sched.toProtocol des s.VA s.VB s.ψ r))).re := by
          simp_rw [← Finset.mul_sum]
          congr 1
          rw [hswap1 _ _ (fun rs' => by
            rw [card_survAddrs]; exact (Finset.card_le_univ _).trans (by simp))]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun rs' _ => ?_
          by_cases hc : c ≤ (survAddrs ℓ rs').card
          · rw [if_pos hc]
          · rw [if_neg hc, hvanishQ rs' c (by omega)]; simp
  let z_in : TC.Dat k → ℂ := if transp then star z else z
  have hz_in : star z_in ⬝ᵥ z_in = 1 := by
    dsimp only [z_in]
    split_ifs
    · exact LAppCountsAAux.star_star_dotProduct_star_eq_one hz
    · exact hz
  let hZ : (Matrix.vecMulVec z_in (star z_in)).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star z_in
  let hZtr : (Matrix.vecMulVec z_in (star z_in)).trace.re ≤ 1 := by
    rw [Matrix.trace_vecMulVec, dotProduct_comm, hz_in, Complex.one_re]
  let dev := dirTestDevice des P.pattern HP.a ℓ mask' hZ hZtr
  let Q := devLaw s.sched.toProtocol dev s.VA s.VB s.hA s.hB s.ψ s.hψ
  let thr : ℝ := (1 / 2 : ℝ) * (2 / cs.lam + u) * HP.T₀
  have hthr_pos : 0 ≤ thr := by
    have := HP.T₀_pos
    have : 0 ≤ 2 / cs.lam + u := by
      have : 0 ≤ 2 / cs.lam := by
        by_cases hl : 0 ≤ cs.lam
        · positivity
        · -- `lam_pos` from `HighConsts`
          have := cs.lam_pos; linarith
      linarith
    positivity
  have hdir_eq : ∑ rs' ∈ Finset.univ.filter (fun rs' : Fin P.L → SurvRec des =>
        (fun j => (rs' j).sample) ∈ Good des P.pattern HP.T₀ K),
      ∑ c ∈ (Finset.range ((survAddrs ℓ rs').card + 1)).filter (fun c => K₁ < c),
        (star (survOut s.sched.toProtocol R des HP.a ℓ mask' rs' *ᵥ
            recFinal s.sched.toProtocol des s.VA s.VB s.ψ (fun j => (rs' j).sample)) ⬝ᵥ
          (regCountProj ℛ_Q (survAddrs ℓ rs') z c *ᵥ
            (survOut s.sched.toProtocol R des HP.a ℓ mask' rs' *ᵥ
              recFinal s.sched.toProtocol des s.VA s.VB s.ψ (fun j => (rs' j).sample)))).re =
      (Q.law.toOuterMeasure {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ K ∧
        thr < (hitCount rd : ℝ)}).toReal := by
    let E := Finset.univ.filter (fun rd : Fin P.L → DirTestRec des =>
      (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ K ∧ thr < (hitCount rd : ℝ))
    have hto : (Q.law.toOuterMeasure {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ K ∧
        thr < (hitCount rd : ℝ)}).toReal = ∑ rd ∈ E, Q.mass rd := by
      have h1 : Q.law.toOuterMeasure {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ K ∧
          thr < (hitCount rd : ℝ)} = ∑ rd ∈ E, ENNReal.ofReal (Q.mass rd) := by
        rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.sum_filter]
        refine Finset.sum_congr rfl fun rd _ => ?_
        rw [Set.indicator_apply, Q.ofReal_mass rd]
        exact if_congr Iff.rfl rfl rfl
      rw [h1, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top]
      exact Finset.sum_congr rfl fun rd _ => ENNReal.toReal_ofReal (Q.mass_nonneg rd)
    rw [hto]
    have hmatch : ∀ rs' : Fin P.L → SurvRec des,
        ∑ c ∈ (Finset.range ((survAddrs ℓ rs').card + 1)).filter (fun c => K₁ < c),
          (star (survOut s.sched.toProtocol R des HP.a ℓ mask' rs' *ᵥ
              recFinal s.sched.toProtocol des s.VA s.VB s.ψ (fun j => (rs' j).sample)) ⬝ᵥ
            (regCountProj ℛ_Q (survAddrs ℓ rs') z c *ᵥ
              (survOut s.sched.toProtocol R des HP.a ℓ mask' rs' *ᵥ
                recFinal s.sched.toProtocol des s.VA s.VB s.ψ (fun j => (rs' j).sample)))).re =
        ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → DirTestRec des =>
            (fun j => (rd j).toSurv) = rs' ∧ thr < (hitCount rd : ℝ)), Q.mass rd := by
      intro rs'
      refine (Finset.sum_congr rfl fun c _ =>
        regCountProj_survOut_eq_sum_dirTestOut s.sched.toProtocol R
          TC.Lens.empty rL TC.Lens.Lawful.empty hrL des HP.a ℓ mask' transp htransp' hz rs' _ c).trans ?_
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
      · rintro ⟨c, rd⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
          true_and] at hx ⊢
        refine ⟨hx.2.1, ?_⟩
        rw [hx.2.2]
        exact (Nat.floor_lt hthr_pos).1 hx.1.2
      · rintro ⟨c₁, rd₁⟩ hx₁ ⟨c₂, rd₂⟩ hx₂ h
        simp only [Finset.mem_sigma, Finset.mem_filter] at hx₁ hx₂
        dsimp only at h; subst h
        exact Sigma.ext (hx₁.2.2.2.symm.trans hx₂.2.2.2) (heq_of_eq rfl)
      · intro rd hrd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrd
        have hc_le : hitCount rd ≤ (survAddrs ℓ rs').card := by
          rw [card_survAddrs, ← hrd.1]
          refine Finset.card_le_card fun j hj => ?_
          simp only [survSlots, Finset.mem_filter, Finset.mem_univ, true_and]
          have hhit := (Finset.mem_filter.1 hj).2
          rw [hhit]; rfl
        exact ⟨⟨hitCount rd, rd⟩, by
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
            true_and]
          exact ⟨⟨Nat.lt_succ_of_le hc_le, (Nat.floor_lt hthr_pos).2 hrd.2⟩, hrd.1, trivial⟩, rfl⟩
      · rintro ⟨c, rd⟩ hrd
        have hsurv : (fun j => (rd j).toSurv) = rs' := by
          simp only [Finset.mem_sigma, Finset.mem_filter] at hrd
          exact hrd.2.2.1
        have hsamp : (fun j => (rd j).toSurv.sample) = fun j => (rs' j).sample := by
          funext j; rw [congrFun hsurv j]
        dsimp only [Q]
        symm
        rw [show (devLaw s.sched.toProtocol dev s.VA s.VB s.hA s.hB s.ψ s.hψ).mass rd =
            devMass s.sched.toProtocol dev s.VA s.VB s.ψ rd from
            devLaw_mass s.sched.toProtocol dev s.VA s.VB s.hA s.hB s.ψ s.hψ rd,
          devMass, devFinal_dirTest_eq, devFinal_surv_eq, hsurv, hsamp]
    simp_rw [hmatch]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := E)
      (t := Finset.univ.filter (fun rs' : Fin P.L → SurvRec des =>
        (fun j => (rs' j).sample) ∈ Good des P.pattern HP.T₀ K))
      (g := fun rd : Fin P.L → DirTestRec des => fun j => (rd j).toSurv)
      (fun rd hrd => by
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hrd ⊢
        exact hrd.1)]
    refine Finset.sum_congr rfl fun rs' hrs' => ?_
    congr 1; ext rd
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hrs' ⊢
    constructor
    · rintro ⟨hto, ht⟩
      refine ⟨⟨?_, ht⟩, hto⟩
      have : (fun j => (rd j).sample) = fun j => (rs' j).sample := by
        funext j; rw [← hto]; rfl
      rwa [this]
    · rintro ⟨⟨_, ht⟩, hto⟩; exact ⟨hto, ht⟩
  have htail := dir_count_le s.sched.toProtocol des s.VA s.VB s.hA s.hB s.ψ s.hψ
    HP hL ℓ mask' hmask' hz_in hlam hKlam hu
  have htail_real : (Q.law.toOuterMeasure {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ K ∧
        thr < (hitCount rd : ℝ)}).toReal ≤ 3 * Real.exp (-(u * HP.b / 102)) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  calc ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
            (fun j => (rs j).sample) ∈ Good des P.pattern HP.T₀ K),
          ∑ c ∈ (Finset.range ((survAddrs ℓ rs).card + 1)).filter (fun c => K₁ + q < c),
            (star (vSurv rs) ⬝ᵥ (regCountProj ℛ (survAddrs ℓ rs) z c *ᵥ vSurv rs)).re
      ≤ ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
            (fun j => (rs j).sample) ∈ Good des P.pattern HP.T₀ K),
          ∑ c ∈ (Finset.range ((((survSlots rs).filter (fun j => mask' j = true)).image
                (listAddr ℓ)).card + 1)).filter (fun c => K₁ < c),
            (star (vSurv rs) ⬝ᵥ
              (regCountProj ℛ (((survSlots rs).filter (fun j => mask' j = true)).image
                (listAddr ℓ)) z c *ᵥ vSurv rs)).re :=
        Finset.sum_le_sum fun rs _ => hstep1 rs
    _ = ∑ r ∈ GoodR, ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
            (fun j => (rs j).sample) = r),
          ∑ c ∈ (Finset.range ((((survSlots rs).filter (fun j => mask' j = true)).image
                (listAddr ℓ)).card + 1)).filter (fun c => K₁ < c),
            (star (vSurv rs) ⬝ᵥ
              (regCountProj ℛ (((survSlots rs).filter (fun j => mask' j = true)).image
                (listAddr ℓ)) z c *ᵥ vSurv rs)).re := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun rs : Fin P.L → SurvRec des => fun j => (rs j).sample)
          (t := GoodR) (fun rs hrs => by
            simp only [GoodR, Finset.mem_filter, Finset.mem_univ, true_and] at hrs ⊢; exact hrs)]
        refine Finset.sum_congr rfl fun r hr => ?_
        congr 1; ext rs
        simp only [GoodR, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        constructor
        · intro h; exact h.2
        · intro h; exact ⟨h.symm ▸ hr, h⟩
    _ ≤ s.normBound ^ 2 * ∑ r ∈ GoodR,
          ∑ rs' ∈ Finset.univ.filter (fun rs' : Fin P.L → SurvRec des =>
              (fun j => (rs' j).sample) = r),
            ∑ c ∈ (Finset.range ((survAddrs ℓ rs').card + 1)).filter (fun c => K₁ < c),
              (star (survOut s.sched.toProtocol R des HP.a ℓ mask' rs' *ᵥ
                  recFinal s.sched.toProtocol des s.VA s.VB s.ψ r) ⬝ᵥ
                (regCountProj ℛ_Q (survAddrs ℓ rs') z c *ᵥ
                  (survOut s.sched.toProtocol R des HP.a ℓ mask' rs' *ᵥ
                    recFinal s.sched.toProtocol des s.VA s.VB s.ψ r))).re := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r _ => hfiber_le r
    _ = s.normBound ^ 2 *
          ∑ rs' ∈ Finset.univ.filter (fun rs' : Fin P.L → SurvRec des =>
              (fun j => (rs' j).sample) ∈ Good des P.pattern HP.T₀ K),
            ∑ c ∈ (Finset.range ((survAddrs ℓ rs').card + 1)).filter (fun c => K₁ < c),
              (star (survOut s.sched.toProtocol R des HP.a ℓ mask' rs' *ᵥ
                  recFinal s.sched.toProtocol des s.VA s.VB s.ψ (fun j => (rs' j).sample)) ⬝ᵥ
                (regCountProj ℛ_Q (survAddrs ℓ rs') z c *ᵥ
                  (survOut s.sched.toProtocol R des HP.a ℓ mask' rs' *ᵥ
                    recFinal s.sched.toProtocol des s.VA s.VB s.ψ
                      (fun j => (rs' j).sample)))).re := by
        congr 1
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun rs' : Fin P.L → SurvRec des => fun j => (rs' j).sample)
          (t := GoodR) (fun rs' hrs' => by
            simp only [GoodR, Finset.mem_filter, Finset.mem_univ, true_and] at hrs' ⊢; exact hrs')]
        refine Finset.sum_congr rfl fun r hr => ?_
        have heq : Finset.univ.filter (fun rs' : Fin P.L → SurvRec des =>
              (fun j => (rs' j).sample) ∈ Good des P.pattern HP.T₀ K ∧
              (fun j => (rs' j).sample) = r) =
            Finset.univ.filter (fun rs' : Fin P.L → SurvRec des =>
              (fun j => (rs' j).sample) = r) := by
          ext rs'
          simp only [GoodR, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hr, h⟩⟩
        rw [show (Finset.univ.filter (fun rs' : Fin P.L → SurvRec des =>
            (fun j => (rs' j).sample) ∈ Good des P.pattern HP.T₀ K)).filter
              (fun rs' => (fun j => (rs' j).sample) = r) =
            Finset.univ.filter (fun rs' : Fin P.L → SurvRec des =>
              (fun j => (rs' j).sample) = r) from by
          simpa [Finset.filter_filter] using heq]
        refine Finset.sum_congr rfl fun rs' hrs' => ?_
        rw [(Finset.mem_filter.1 hrs').2]
    _ = s.normBound ^ 2 *
          (Q.law.toOuterMeasure {rd | (fun j => (rd j).sample) ∈ Good des P.pattern HP.T₀ K ∧
            thr < (hitCount rd : ℝ)}).toReal := by rw [hdir_eq]
    _ ≤ s.normBound ^ 2 * (3 * Real.exp (-(u * HP.b / 102))) :=
        mul_le_mul_of_nonneg_left htail_real (sq_nonneg _)
    _ = 3 * s.normBound ^ 2 * Real.exp (-(u * HP.b / 102)) := by ring

open Classical in
/-- **`coherent_exceptional_set`** (plan §5.4, `[H15]` (1)): for any coherent sum
`w r = ∑ a ∈ I, (ξ a).vec r` of modified histories with at most `q` changed sites each, the
common good-sample event `Good des P.pattern HP.T₀ K` and common count threshold `K₁ + q` serve
all summands simultaneously, with exceptional mass controlled by
`W := |I| ∑_{a ∈ I} (ξ a).normBound²` times the individual exponential tails. -/
theorem coherent_exceptional_set {κ : Type*} {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) {K u : ℝ} (hK : 40 ≤ K) (hlam : cs.lam ≤ 1 / 4)
    (hKlam : K * cs.lam ≤ 1 / 4) (hu : 1 ≤ u)
    (ℓ : SampleList) (mask : Fin P.L → Bool)
    (hmask : ∀ i, mask i = true → inList P.pattern ℓ i = true)
    (transp : Bool) (htransp : ∀ i, mask i = true → decide (ℓ = .v ∧ P.pattern i = true) = transp)
    (I : Finset κ) (ξ : κ → CoherentSummand P R des) {q : ℕ}
    (hq : ∀ a ∈ I, (ξ a).badSlots.card ≤ q) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let w (r : SampleSeq P.L des) := ∑ a ∈ I, (ξ a).vec r
    let vSurv (rs : Fin P.L → SurvRec des) :=
      survOut P R des HP.a ℓ mask rs *ᵥ w (fun j => (rs j).sample)
    let W : ℝ := (I.card : ℝ) * ∑ a ∈ I, (ξ a).normBound ^ 2
    let K₁ := ⌊(1 / 2 : ℝ) * (2 / cs.lam + u) * HP.T₀⌋₊
    (∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r ∉ Good des P.pattern HP.T₀ K),
        ∑ ω, ‖w r ω‖ ^ 2 ≤
      10 * W * Real.exp (-(1 / 16 : ℝ) * K * HP.b)) ∧
    (∀ z : TC.Dat k → ℂ, star z ⬝ᵥ z = 1 →
      ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
          (fun j => (rs j).sample) ∈ Good des P.pattern HP.T₀ K),
        ∑ c ∈ (Finset.range ((survAddrs ℓ rs).card + 1)).filter (fun c => K₁ + q < c),
          (star (vSurv rs) ⬝ᵥ (regCountProj ℛ (survAddrs ℓ rs) z c *ᵥ vSurv rs)).re ≤
        3 * W * Real.exp (-(u * HP.b / 102))) := by
  intro ℛ w vSurv W K₁
  constructor
  · calc ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
              r ∉ Good des P.pattern HP.T₀ K), ∑ ω, ‖w r ω‖ ^ 2
        ≤ ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
              r ∉ Good des P.pattern HP.T₀ K),
            (I.card : ℝ) * ∑ a ∈ I, ∑ ω, ‖(ξ a).vec r ω‖ ^ 2 :=
          Finset.sum_le_sum fun r _ => LAppCoherentAAux.sum_norm_sq_sum_le I (fun a => (ξ a).vec r)
      _ = (I.card : ℝ) * ∑ a ∈ I,
            ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
              r ∉ Good des P.pattern HP.T₀ K), ∑ ω, ‖(ξ a).vec r ω‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (I.card : ℝ) * ∑ a ∈ I,
            10 * (ξ a).normBound ^ 2 * Real.exp (-(1 / 16 : ℝ) * K * HP.b) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a _ => coherentSummand_bad_mass_le P des HP hL hK (ξ a))
            (Nat.cast_nonneg _)
      _ = 10 * W * Real.exp (-(1 / 16 : ℝ) * K * HP.b) := by
          dsimp only [W]
          rw [show (∑ a ∈ I, 10 * (ξ a).normBound ^ 2 * Real.exp (-(1 / 16 : ℝ) * K * HP.b)) =
              (∑ a ∈ I, (ξ a).normBound ^ 2) * (10 * Real.exp (-(1 / 16 : ℝ) * K * HP.b)) by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring]
          ring
  · intro z hz
    have hv_eq : ∀ rs, vSurv rs =
        ∑ a ∈ I, survOut P R des HP.a ℓ mask rs *ᵥ (ξ a).vec (fun j => (rs j).sample) := by
      intro rs; simp only [vSurv, w, Matrix.mulVec_sum]
    calc ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
              (fun j => (rs j).sample) ∈ Good des P.pattern HP.T₀ K),
            ∑ c ∈ (Finset.range ((survAddrs ℓ rs).card + 1)).filter (fun c => K₁ + q < c),
              (star (vSurv rs) ⬝ᵥ (regCountProj ℛ (survAddrs ℓ rs) z c *ᵥ vSurv rs)).re
        ≤ ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
              (fun j => (rs j).sample) ∈ Good des P.pattern HP.T₀ K),
            ∑ c ∈ (Finset.range ((survAddrs ℓ rs).card + 1)).filter (fun c => K₁ + q < c),
              (I.card : ℝ) * ∑ a ∈ I,
                (star (survOut P R des HP.a ℓ mask rs *ᵥ (ξ a).vec (fun j => (rs j).sample)) ⬝ᵥ
                  (regCountProj ℛ (survAddrs ℓ rs) z c *ᵥ
                    (survOut P R des HP.a ℓ mask rs *ᵥ (ξ a).vec (fun j => (rs j).sample)))).re :=
          Finset.sum_le_sum fun rs _ => Finset.sum_le_sum fun c _ => by
            rw [hv_eq rs]
            exact regCountProj_sum_le ℛ (survAddrs ℓ rs) hz c I _
      _ = (I.card : ℝ) * ∑ a ∈ I,
            ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
                (fun j => (rs j).sample) ∈ Good des P.pattern HP.T₀ K),
              ∑ c ∈ (Finset.range ((survAddrs ℓ rs).card + 1)).filter (fun c => K₁ + q < c),
                (star (survOut P R des HP.a ℓ mask rs *ᵥ (ξ a).vec (fun j => (rs j).sample)) ⬝ᵥ
                  (regCountProj ℛ (survAddrs ℓ rs) z c *ᵥ
                    (survOut P R des HP.a ℓ mask rs *ᵥ (ξ a).vec (fun j => (rs j).sample)))).re := by
          simp_rw [← Finset.mul_sum]
          congr 1
          conv_lhs =>
            arg 2; ext rs; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ ≤ (I.card : ℝ) * ∑ a ∈ I, 3 * (ξ a).normBound ^ 2 * Real.exp (-(u * HP.b / 102)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a ha =>
              coherentSummand_dir_tail_le P oL rL hoL hrL des HP hL hlam hKlam hu ℓ mask hmask
                transp htransp (ξ a) (hq a ha) hz)
            (Nat.cast_nonneg _)
      _ = 3 * W * Real.exp (-(u * HP.b / 102)) := by
          dsimp only [W]
          rw [show (∑ a ∈ I, 3 * (ξ a).normBound ^ 2 * Real.exp (-(u * HP.b / 102))) =
              (∑ a ∈ I, (ξ a).normBound ^ 2) * (3 * Real.exp (-(u * HP.b / 102))) by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring]
          ring

end ExceptionalSet

/-! ### Coherent `eq:counts` bounds and `coherent_rowsign_J` (`[H13]`, `[H15]`) -/

section CoherentCounts

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
  (hoL : oL.Lawful) (hrL : rL.Lawful)
  (des : Design (TC.Dat k))

/-- **Coherent-sum `counts_bell` for a uniform-parity mask `mask`** (`[H13]`, `[H15]`):
for any coherent sum `w r = ∑ a ∈ I, (ξ a).vec r` with `∀ a ∈ I, (ξ a).badSlots.card ≤ q`,
the factor `W = |I| ∑_{a ∈ I} (ξ a).normBound²` appears ONLY in the exponentially small error
term `122 W exp(-(K/32) b)`. -/
private theorem sum_bellAt_survOut_submask
    (des : Design (TC.Dat k)) (a : ℝ) (ℓ : SampleList) (mask mask' : Fin P.L → Bool)
    (hsub : ∀ j, mask' j = true → mask j = true)
    {Y : TC.Addr P.L} (hY : ∀ j, mask j = true → Y ≠ listAddr ℓ j)
    (r : SampleSeq P.L des) (w : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
        ∑ a' ∈ ((survSlots rs).filter (fun j => mask' j = true)).image (listAddr ℓ),
          (star (survOut P R des a ℓ mask rs *ᵥ w) ⬝ᵥ
            (ℛ.bellAt Y a' *ᵥ (survOut P R des a ℓ mask rs *ᵥ w))).re =
      ∑ rs' ∈ Finset.univ.filter (fun rs' : Fin P.L → SurvRec des => (fun j => (rs' j).sample) = r),
        ∑ a' ∈ survAddrs ℓ rs',
          (star (survOut P R des a ℓ mask' rs' *ᵥ w) ⬝ᵥ
            (ℛ.bellAt Y a' *ᵥ (survOut P R des a ℓ mask' rs' *ᵥ w))).re := by
  intro ℛ
  have hsingle : ∀ (m : Fin P.L → Bool) (i : Fin P.L), m i = true →
      (∀ j, m j = true → Y ≠ listAddr ℓ j) →
      ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
          (fun j => (rs j).sample) = r ∧ rs i = .survive),
        (star (survOut P R des a ℓ m rs *ᵥ w) ⬝ᵥ
          (ℛ.bellAt Y (listAddr ℓ i) *ᵥ (survOut P R des a ℓ m rs *ᵥ w))).re =
      if r i = none then
        let Ki := envRegOp (X := Out × P.Junk) (R := R) i
          (survStepKraus des P.pattern a ℓ m i r .survive)
        (star (Ki *ᵥ w) ⬝ᵥ (ℛ.bellAt Y (listAddr ℓ i) *ᵥ (Ki *ᵥ w))).re
      else 0 := by
    intro m i hmi hYm
    have hYi : Y ≠ listAddr ℓ i := hYm i hmi
    let Ki := envRegOp (X := Out × P.Junk) (R := R) i
      (survStepKraus des P.pattern a ℓ m i r .survive)
    let Krest (rs : Fin P.L → SurvRec des) (j : Fin P.L) :=
      if j = i then (1 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
      else survStepKraus des P.pattern a ℓ m j r (rs j)
    let Rrest (rs : Fin P.L → SurvRec des) := envTensorOut P R (Krest rs)
    have hcomm_step : ∀ (j : Fin P.L), j ≠ i → ∀ x : SurvRec des,
        m j = true →
        Commute (ℛ.bellAt Y (listAddr ℓ i))
          (envRegOp (X := Out × P.Junk) (R := R) j (survStepKraus des P.pattern a ℓ m j r x)) := by
      intro j hji x hmj
      have hord : ∀ M : CMatrix (TC.Dat k),
          Commute (ℛ.bellAt Y (listAddr ℓ i))
            (envRegOp (X := Out × P.Junk) (R := R) j (ordPairOp (P.pattern j) (liftList ℓ M))) := by
        intro M
        rw [envRegOp_ordPairOp_liftList_eq P R oL rL hoL hrL (P.pattern j) ℓ j M]
        have h1 : Commute (ℛ.bellAt Y (listAddr ℓ i)) (ℛ.op1 (listAddr ℓ j) M) := by
          rw [ℛ.bellAt_eq_sum_pauli hYi]
          refine (Commute.sum_left _ _ _ fun Q _ => ?_).smul_left _
          exact (ℛ.op1_commute (hYm j hmj) _ _).mul_left
            (ℛ.op1_commute (fun h => hji (listAddr_injective ℓ h).symm) _ _)
        have h2 : Commute (ℛ.bellAt Y (listAddr ℓ i)) (ordSideOp P R k j) :=
          (commute_ordSideOp_bellAt P oL rL hoL hrL j hYi).symm
        exact h1.mul_right h2
      cases x with
      | sampled _ _ => simp [survStepKraus, envRegOp_one]
      | survive => simp only [survStepKraus, hmj, ↓reduceIte]; exact hord _
      | discard =>
        simp only [survStepKraus, hmj, ↓reduceIte]
        rw [envRegOp_add, show envRegOp (X := Out × P.Junk) (R := R) j
            (1 - ordPairOp (P.pattern j) 1) =
          1 - envRegOp (X := Out × P.Junk) (R := R) j (ordPairOp (P.pattern j) 1) by
            rw [sub_eq_add_neg, envRegOp_add, envRegOp_one,
              show -(ordPairOp (P.pattern j) 1) = (-1 : ℂ) • ordPairOp (P.pattern j) 1 by simp,
              envRegOp_smul]; simp [sub_eq_add_neg]]
        exact (hord _).add_right
          ((Commute.one_right _).sub_right (by simpa [liftList_one] using hord 1))
    let F := Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
      (fun j => (rs j).sample) = r ∧ rs i = .survive)
    have hterm : ∀ rs ∈ F,
        (star (survOut P R des a ℓ m rs *ᵥ w) ⬝ᵥ
          (ℛ.bellAt Y (listAddr ℓ i) *ᵥ (survOut P R des a ℓ m rs *ᵥ w))).re =
        (star (Ki *ᵥ w) ⬝ᵥ
          (((Rrest rs)ᴴ * Rrest rs * ℛ.bellAt Y (listAddr ℓ i)) *ᵥ (Ki *ᵥ w))).re := by
      intro rs hrs
      have hs : (fun j => (rs j).sample) = r := (Finset.mem_filter.1 hrs).2.1
      have hi : rs i = .survive := (Finset.mem_filter.1 hrs).2.2
      by_cases hall : ∀ j, m j = false → rs j ≠ .survive
      · have hfact : survOut P R des a ℓ m rs = Rrest rs * Ki := by
          unfold survOut
          rw [show (fun j => survStepKraus des P.pattern a ℓ m j (fun i => (rs i).sample) (rs j)) =
              fun j => Krest rs j * (if j = i then survStepKraus des P.pattern a ℓ m i r .survive else 1) by
            funext j
            by_cases hji : j = i
            · subst hji; simp [Krest, hs, hi]
            · simp [Krest, hji, hs]]
          rw [envTensorOut_mul, LAppCoherentAux.envTensorOut_single]
        have hcomm_R : Commute (ℛ.bellAt Y (listAddr ℓ i)) (Rrest rs) := by
          have hKR : Rrest rs = envTensorOut P R (fun j => if j ∈ Finset.univ then Krest rs j else 1) := by
            dsimp only [Rrest]; congr 1; funext j; simp
          rw [hKR, LAppCoherentAux.envTensorOut_eq_noncommProd]
          refine Finset.noncommProd_commute _ _ _ _ fun j _ => ?_
          by_cases hji : j = i
          · simp [Krest, hji, envRegOp_one]
          · simp only [Krest, if_neg hji]
            by_cases hmj : m j = true
            · exact hcomm_step j hji (rs j) hmj
            · have hmf : m j = false := Bool.eq_false_iff.2 hmj
              cases hr : rs j with
              | sampled _ _ => simp [survStepKraus, envRegOp_one]
              | discard => simp [survStepKraus, hmf, envRegOp_one]
              | survive => exact absurd hr (hall j hmf)
        rw [hfact, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          show (Rrest rs)ᴴ * ℛ.bellAt Y (listAddr ℓ i) * Rrest rs =
            (Rrest rs)ᴴ * Rrest rs * ℛ.bellAt Y (listAddr ℓ i) by
              rw [Matrix.mul_assoc, hcomm_R.eq, ← Matrix.mul_assoc]]
      · push Not at hall
        obtain ⟨j, hmj, hrsj⟩ := hall
        have h0 : survOut P R des a ℓ m rs = 0 :=
          LAppCoherentAux.survOut_eq_zero_of_unmasked_surv P R des a ℓ m hmj hrsj
        have h0R : Rrest rs = 0 :=
          LAppCoherentAux.envTensorOut_eq_zero_of_eq_zero P R (j := j) (by
            have hji : j ≠ i := fun he => by subst he; simp [hmi] at hmj
            simp [Krest, hji, survStepKraus, hrsj, hmj])
        simp [h0, h0R]
    calc ∑ rs ∈ F, (star (survOut P R des a ℓ m rs *ᵥ w) ⬝ᵥ
              (ℛ.bellAt Y (listAddr ℓ i) *ᵥ (survOut P R des a ℓ m rs *ᵥ w))).re
        = (star (Ki *ᵥ w) ⬝ᵥ
            (((∑ rs ∈ F, (Rrest rs)ᴴ * Rrest rs) * ℛ.bellAt Y (listAddr ℓ i)) *ᵥ (Ki *ᵥ w))).re := by
          rw [Finset.sum_congr rfl hterm, ← Complex.re_sum, ← dotProduct_sum,
            ← Matrix.sum_mulVec, ← Matrix.sum_mul]
      _ = _ := by
          rw [LAppCoherentAux.sum_survOut_fiber_compl_eq_one P R des a ℓ m r i]
          split_ifs <;> simp [Ki, Matrix.mulVec_mulVec]
  have hreorg : ∀ (m : Fin P.L → Bool) (f : Fin P.L → Bool),
      (∀ j, f j = true → m j = true) →
      ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r),
          ∑ a' ∈ ((survSlots rs).filter (fun j => f j = true)).image (listAddr ℓ),
            (star (survOut P R des a ℓ m rs *ᵥ w) ⬝ᵥ
              (ℛ.bellAt Y a' *ᵥ (survOut P R des a ℓ m rs *ᵥ w))).re =
      ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => f i = true),
        ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
            (fun j => (rs j).sample) = r ∧ rs i = .survive),
          (star (survOut P R des a ℓ m rs *ᵥ w) ⬝ᵥ
            (ℛ.bellAt Y (listAddr ℓ i) *ᵥ (survOut P R des a ℓ m rs *ᵥ w))).re := by
    intro m f _
    have hstep : ∀ rs, ∑ a' ∈ ((survSlots rs).filter (fun j => f j = true)).image (listAddr ℓ),
          (star (survOut P R des a ℓ m rs *ᵥ w) ⬝ᵥ
            (ℛ.bellAt Y a' *ᵥ (survOut P R des a ℓ m rs *ᵥ w))).re =
        ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => f i = true),
          if rs i = .survive then
            (star (survOut P R des a ℓ m rs *ᵥ w) ⬝ᵥ
              (ℛ.bellAt Y (listAddr ℓ i) *ᵥ (survOut P R des a ℓ m rs *ᵥ w))).re
          else 0 := by
      intro rs
      rw [Finset.sum_image (fun _ _ _ _ h => listAddr_injective ℓ h), ← Finset.sum_filter]
      congr 1; ext i; simp [survSlots, and_comm]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.filter_filter]
  rw [hreorg mask mask' hsub]
  have hRHS : ∑ rs' ∈ Finset.univ.filter (fun rs' : Fin P.L → SurvRec des =>
          (fun j => (rs' j).sample) = r),
        ∑ a' ∈ survAddrs ℓ rs',
          (star (survOut P R des a ℓ mask' rs' *ᵥ w) ⬝ᵥ
            (ℛ.bellAt Y a' *ᵥ (survOut P R des a ℓ mask' rs' *ᵥ w))).re =
      ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask' i = true),
        ∑ rs' ∈ Finset.univ.filter (fun rs' : Fin P.L → SurvRec des =>
            (fun j => (rs' j).sample) = r ∧ rs' i = .survive),
          (star (survOut P R des a ℓ mask' rs' *ᵥ w) ⬝ᵥ
            (ℛ.bellAt Y (listAddr ℓ i) *ᵥ (survOut P R des a ℓ mask' rs' *ᵥ w))).re := by
    have heq := hreorg mask' mask' (fun _ h => h)
    refine (Finset.sum_congr rfl fun rs' hrs' => ?_).trans heq
    by_cases hall : ∀ j ∈ survSlots rs', mask' j = true
    · congr 2; simp only [survAddrs]; congr 1; ext j; simp only [Finset.mem_filter]
      exact ⟨fun hj => ⟨hj, hall j hj⟩, fun h => h.1⟩
    · push Not at hall
      obtain ⟨j, hj, hmj⟩ := hall
      have h0 := LAppCoherentAux.survOut_eq_zero_of_unmasked_surv P R des a ℓ mask'
        (Bool.eq_false_iff.2 hmj) (Finset.mem_filter.1 hj).2
      simp [h0]
  rw [hRHS]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hmi' : mask' i = true := (Finset.mem_filter.1 hi).2
  have hmi : mask i = true := hsub i hmi'
  rw [hsingle mask i hmi hY, hsingle mask' i hmi' (fun j hj => hY j (hsub j hj))]
  simp only [survStepKraus, hmi, hmi', ↓reduceIte]

/-- **Coherent-sum `counts_bell` for a uniform-parity mask `mask`** (`[H13]` (1)–(4), `[H15]`):
for any coherent sum `w r = ∑ a ∈ I, (ξ a).vec r` with `∀ a ∈ I, (ξ a).badSlots.card ≤ q`,
the factor `W = |I| ∑_{a ∈ I} (ξ a).normBound²` appears ONLY in the exponentially small error
term `122 W exp(-(K/32) b)`. -/
theorem coherent_counts_bell_uniform {κ : Type*} {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) {K : ℝ} (hK : 40 ≤ K) (hKlam : K * cs.lam ≤ 1 / 4)
    (ℓ : SampleList) (mask : Fin P.L → Bool)
    (hmask : ∀ i, mask i = true → inList P.pattern ℓ i = true)
    (transp : Bool) (htransp : ∀ i, mask i = true → decide (ℓ = .v ∧ P.pattern i = true) = transp)
    {Y : TC.Addr P.L} (hY : ∀ i, mask i = true → Y ≠ listAddr ℓ i)
    (I : Finset κ) (ξ : κ → CoherentSummand P R des) {q : ℕ}
    (hq : ∀ a ∈ I, (ξ a).badSlots.card ≤ q) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let w (r : SampleSeq P.L des) := ∑ a ∈ I, (ξ a).vec r
    let vSurv (rs : Fin P.L → SurvRec des) :=
      survOut P R des HP.a ℓ mask rs *ᵥ w (fun j => (rs j).sample)
    let W : ℝ := (I.card : ℝ) * ∑ a ∈ I, (ξ a).normBound ^ 2
    ∑ rs, ∑ a ∈ survAddrs ℓ rs, (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re ≤
      (4 / cs.lam + 13 * K + 1510 + 4 * (q : ℝ)) * HP.b * (∑ rs, ∑ ω, ‖vSurv rs ω‖ ^ 2) +
        122 * W * Real.exp (-(K / 32) * HP.b) := by
  classical
  intro ℛ w vSurv W
  have hlam160 : cs.lam ≤ 1 / 160 := LAppCoherentAux.high_lam_le_quarter HP hK hKlam
  have hlam4 : cs.lam ≤ 1 / 4 := by linarith
  have hlam_pos : 0 < cs.lam := cs.lam_pos
  have hn1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hnb : (2 : ℝ) ^ k ≤ HP.b := HP.n_le_b
  have hb1 : (1 : ℝ) ≤ HP.b := hn1.trans hnb
  have hb_pos : 0 < HP.b := lt_of_lt_of_le zero_lt_one hb1
  have hn_pos : 0 < (2 : ℝ) ^ k := by positivity
  have hm_eq : (HP.m : ℝ) = HP.b * ((2 : ℝ) ^ k) ^ 2 := by
    rw [HP.hm, show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  have hm_le : (HP.m : ℝ) ≤ HP.b ^ 3 := HP.m_le_b_cube
  let u_dir : ℝ := 102 * (K / 16 + 7)
  have hu_dir : 1 ≤ u_dir := by dsimp [u_dir]; linarith
  let K₁ : ℕ := ⌊(1 / 2 : ℝ) * (2 / cs.lam + u_dir) * HP.T₀⌋₊
  let K₀ : ℕ := K₁ + q
  let u_gam : ℝ := (2 : ℝ) ^ k + (K₀ : ℝ)
  have hu_gam : 0 ≤ u_gam := by positivity
  let α : ℝ := Real.exp (-(2 * HP.b))
  have hα : 0 < α := Real.exp_pos _
  let S (rs : Fin P.L → SurvRec des) : Finset (TC.Addr P.L) :=
    ((survSlots rs).filter (fun j => mask j = true)).image (listAddr ℓ)
  have hS_eq : ∀ rs, (∀ j ∈ survSlots rs, mask j = true) → S rs = survAddrs ℓ rs := by
    intro rs hall; ext a; simp only [S, survAddrs, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨j, ⟨hj, _⟩, ha⟩ => ⟨j, hj, ha⟩, fun ⟨j, hj, ha⟩ => ⟨j, ⟨hj, hall j hj⟩, ha⟩⟩
  have hY' : ∀ rs, Y ∉ S rs := by
    intro rs hmem
    simp only [S, Finset.mem_image, Finset.mem_filter] at hmem
    obtain ⟨j, ⟨_, hmj⟩, hj⟩ := hmem
    exact hY j hmj hj.symm
  have hmMax : ∀ rs, (S rs).card ≤ 2 * HP.m := fun rs =>
    (Finset.card_image_le.trans (Finset.card_le_univ _)).trans (by simpa using hL)
  let G : Finset (Fin P.L → SurvRec des) :=
    Finset.univ.filter fun rs => (fun j => (rs j).sample) ∈ Good des P.pattern HP.T₀ K
  let ξ' (a : κ) (rs : Fin P.L → SurvRec des) :=
    survOut P R des HP.a ℓ mask rs *ᵥ (ξ a).vec (fun j => (rs j).sample)
  have hsupp : ∀ a ∈ I, ∀ rs ∈ G, regPresProj ℛ (S rs) *ᵥ ξ' a rs = ξ' a rs := by
    intro a _ rs _
    by_cases hall : ∀ j ∈ survSlots rs, mask j = true
    · rw [hS_eq rs hall]
      exact regPresProj_mulVec_survOut P R oL rL hoL hrL des HP.a ℓ mask rs _
    · push Not at hall
      obtain ⟨j, hj, hmj⟩ := hall
      simp [ξ', LAppCoherentAux.survOut_eq_zero_of_unmasked_surv P R des HP.a ℓ mask
        (Bool.eq_false_iff.2 hmj) (Finset.mem_filter.1 hj).2]
  let ε_dir (a : κ) : ℝ := 3 * (ξ a).normBound ^ 2 * Real.exp (-(u_dir * HP.b / 102))
  let ε_bad (a : κ) : ℝ := 10 * (ξ a).normBound ^ 2 * Real.exp (-(1 / 16 : ℝ) * K * HP.b)
  have hdir : ∀ a ∈ I, ∀ z ∈ sphereNet (TC.Dat k),
      ∑ rs ∈ G, ∑ c ∈ (Finset.range ((S rs).card + 1)).filter (fun c => K₀ < c),
        (star (ξ' a rs) ⬝ᵥ (regCountProj ℛ (S rs) (WithLp.ofLp z) c *ᵥ ξ' a rs)).re ≤
      ε_dir a := by
    intro a ha z hz
    have hz1 : star (WithLp.ofLp z) ⬝ᵥ WithLp.ofLp z = 1 :=
      LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz)
    refine (Finset.sum_le_sum fun rs _ => ?_).trans
      (coherentSummand_dir_tail_le P oL rL hoL hrL des HP hL hlam4 hKlam hu_dir ℓ mask hmask
        transp htransp (ξ a) (hq a ha) hz1)
    by_cases hall : ∀ j ∈ survSlots rs, mask j = true
    · rw [hS_eq rs hall]
    · push Not at hall
      obtain ⟨j, hj, hmj⟩ := hall
      simp [ξ', LAppCoherentAux.survOut_eq_zero_of_unmasked_surv P R des HP.a ℓ mask
        (Bool.eq_false_iff.2 hmj) (Finset.mem_filter.1 hj).2]
  have hbad : ∀ a ∈ I, ∑ rs ∈ Gᶜ, ∑ ω, ‖ξ' a rs ω‖ ^ 2 ≤ ε_bad a := by
    intro a _
    let BadR := Finset.univ.filter (fun r : SampleSeq P.L des =>
      r ∉ Good des P.pattern HP.T₀ K)
    have hsum_eq : ∑ rs ∈ Gᶜ, ∑ ω, ‖ξ' a rs ω‖ ^ 2 =
        ∑ r ∈ BadR, ∑ ω, ‖(ξ a).vec r ω‖ ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := Gᶜ) (t := BadR) (g := fun rs : Fin P.L → SurvRec des => fun j => (rs j).sample)
        (fun rs hrs => by
          simp only [G, BadR, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
            true_and] at hrs ⊢; exact hrs)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hfilt : Gᶜ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r) =
          Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) = r) := by
        ext rs
        simp only [G, BadR, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and] at hr ⊢
        exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hr, h⟩⟩
      rw [hfilt]
      calc ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
                (fun j => (rs j).sample) = r), ∑ ω, ‖ξ' a rs ω‖ ^ 2
          = ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
                (fun j => (rs j).sample) = r),
              ∑ ω, ‖(survOut P R des HP.a ℓ mask rs *ᵥ (ξ a).vec r) ω‖ ^ 2 :=
            Finset.sum_congr rfl fun rs hrs => by simp only [ξ', (Finset.mem_filter.1 hrs).2]
        _ = ∑ ω, ‖(ξ a).vec r ω‖ ^ 2 := sum_normSq_survOut_fiber P R des HP.a ℓ mask r _
    rw [hsum_eq]
    exact coherentSummand_bad_mass_le P des HP hL hK (ξ a)
  have hmain := coherent_bellSum_of_count_tails ℛ Y S hY' hmMax I ξ' G hsupp K₀ hu_gam hα
    ε_dir ε_bad hdir hbad
  have hlhs_eq : ∑ rs, ∑ a ∈ survAddrs ℓ rs, (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re =
      ∑ rs, ∑ a ∈ S rs, (star (∑ a₀ ∈ I, ξ' a₀ rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ ∑ a₀ ∈ I, ξ' a₀ rs)).re := by
    refine Finset.sum_congr rfl fun rs _ => ?_
    have hv_eq : ∑ a₀ ∈ I, ξ' a₀ rs = vSurv rs := by simp only [ξ', vSurv, w, Matrix.mulVec_sum]
    rw [hv_eq]
    by_cases hall : ∀ j ∈ survSlots rs, mask j = true
    · rw [hS_eq rs hall]
    · push Not at hall
      obtain ⟨j, hj, hmj⟩ := hall
      simp [vSurv, LAppCoherentAux.survOut_eq_zero_of_unmasked_surv P R des HP.a ℓ mask
        (Bool.eq_false_iff.2 hmj) (Finset.mem_filter.1 hj).2]
  have hw_eq : ∑ rs, ∑ ω, ‖(∑ a₀ ∈ I, ξ' a₀ rs) ω‖ ^ 2 = ∑ rs, ∑ ω, ‖vSurv rs ω‖ ^ 2 := by
    refine Finset.sum_congr rfl fun rs _ => by simp only [ξ', vSurv, w, Matrix.mulVec_sum]
  rw [hlhs_eq]
  refine hmain.trans ?_
  rw [hw_eq]
  have hW0 : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsum_dir : (I.card : ℝ) * ∑ a ∈ I, ε_dir a =
      3 * W * Real.exp (-(u_dir * HP.b / 102)) := by
    dsimp only [W, ε_dir]
    rw [show (∑ a ∈ I, 3 * (ξ a).normBound ^ 2 * Real.exp (-(u_dir * HP.b / 102))) =
        (∑ a ∈ I, (ξ a).normBound ^ 2) * (3 * Real.exp (-(u_dir * HP.b / 102))) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring]
    ring
  have hsum_bad : (I.card : ℝ) * ∑ a ∈ I, ε_bad a =
      10 * W * Real.exp (-(1 / 16 : ℝ) * K * HP.b) := by
    dsimp only [W, ε_bad]
    rw [show (∑ a ∈ I, 10 * (ξ a).normBound ^ 2 * Real.exp (-(1 / 16 : ℝ) * K * HP.b)) =
        (∑ a ∈ I, (ξ a).normBound ^ 2) * (10 * Real.exp (-(1 / 16 : ℝ) * K * HP.b)) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring]
    ring
  have hnet_exp : ((sphereNet (TC.Dat k)).card : ℝ) ≤ Real.exp (5 * (2 : ℝ) ^ k) := by
    simpa [LC.card_bits] using card_sphereNet_le_exp (TC.Dat k)
  have hK1_le : (K₁ : ℝ) ≤ (1 / cs.lam + (51 / 16 : ℝ) * K + 357) * (HP.b * (2 : ℝ) ^ k) := by
    have h := Nat.floor_le (by
      have : 0 ≤ (1 / 2 : ℝ) * (2 / cs.lam + u_dir) := by positivity
      exact mul_nonneg this HP.T₀_pos.le : 0 ≤ (1 / 2 : ℝ) * (2 / cs.lam + u_dir) * HP.T₀)
    refine h.trans_eq ?_
    rw [TC.HighParams.T₀]; dsimp only [u_dir]; ring
  have hK1_ge : (1 / cs.lam + (51 / 16 : ℝ) * K + 357) * (HP.b * (2 : ℝ) ^ k) - 1 ≤ (K₁ : ℝ) := by
    have h := Nat.lt_floor_add_one ((1 / 2 : ℝ) * (2 / cs.lam + u_dir) * HP.T₀)
    have heq : (1 / 2 : ℝ) * (2 / cs.lam + u_dir) * HP.T₀ =
        (1 / cs.lam + (51 / 16 : ℝ) * K + 357) * (HP.b * (2 : ℝ) ^ k) := by
      rw [TC.HighParams.T₀]; dsimp only [u_dir]; ring
    linarith
  have hterm1 : 2 * ((2 : ℝ) ^ k + (K₀ : ℝ) + u_gam) / (2 : ℝ) ^ k ≤
      (4 / cs.lam + (51 / 4 : ℝ) * K + 1432 + 4 * (q : ℝ)) * HP.b := by
    have hnum : 2 * ((2 : ℝ) ^ k + (K₀ : ℝ) + u_gam) = 4 * ((2 : ℝ) ^ k + (K₁ : ℝ) + (q : ℝ)) := by
      dsimp only [u_gam, K₀]; push_cast; ring
    rw [hnum, div_le_iff₀ hn_pos]
    have hq_le : (q : ℝ) ≤ (q : ℝ) * HP.b * (2 : ℝ) ^ k := by
      have : 1 ≤ HP.b * (2 : ℝ) ^ k := by nlinarith only [hb1, hn1]
      nlinarith only [this, Nat.cast_nonneg (α := ℝ) q]
    have hn_le : (2 : ℝ) ^ k ≤ HP.b * (2 : ℝ) ^ k := by
      nlinarith only [hb1, hn_pos]
    calc 4 * ((2 : ℝ) ^ k + (K₁ : ℝ) + (q : ℝ))
        ≤ 4 * (HP.b * (2 : ℝ) ^ k +
            (1 / cs.lam + (51 / 16 : ℝ) * K + 357) * (HP.b * (2 : ℝ) ^ k) +
            (q : ℝ) * HP.b * (2 : ℝ) ^ k) := by linarith only [hn_le, hK1_le, hq_le]
      _ = (4 / cs.lam + (51 / 4 : ℝ) * K + 1432 + 4 * (q : ℝ)) * HP.b * (2 : ℝ) ^ k := by ring
  have hterm2 : α / (2 * (2 : ℝ) ^ k) * (((2 : ℝ) ^ k) ^ 2 + (2 * HP.m : ℕ)) *
        (((2 : ℝ) ^ k) ^ 2 + (2 * HP.m : ℕ) + 1) ≤ (45 / 2 : ℝ) * HP.b := by
    have hn2_le : ((2 : ℝ) ^ k) ^ 2 ≤ HP.b ^ 2 := by nlinarith only [hnb, hn_pos]
    have hb2_le : HP.b ^ 2 ≤ HP.b ^ 3 := by nlinarith only [hb1]
    have h1b : (1 : ℝ) ≤ HP.b ^ 3 := by nlinarith only [hb1, hb2_le]
    have hf1 : ((2 : ℝ) ^ k) ^ 2 + ((2 * HP.m : ℕ) : ℝ) ≤ 3 * HP.b ^ 3 := by
      push_cast; linarith only [hn2_le, hb2_le, hm_le]
    have hf2 : ((2 : ℝ) ^ k) ^ 2 + ((2 * HP.m : ℕ) : ℝ) + 1 ≤ 4 * HP.b ^ 3 := by
      push_cast at hf1 ⊢; linarith only [hf1, h1b]
    have hprod : (((2 : ℝ) ^ k) ^ 2 + ((2 * HP.m : ℕ) : ℝ)) *
        (((2 : ℝ) ^ k) ^ 2 + ((2 * HP.m : ℕ) : ℝ) + 1) ≤ 12 * HP.b ^ 6 := by
      calc _ ≤ (3 * HP.b ^ 3) * (4 * HP.b ^ 3) :=
            mul_le_mul hf1 hf2 (by positivity) (by positivity)
        _ = 12 * HP.b ^ 6 := by ring
    have hexp5 : (2 * HP.b) ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp (2 * HP.b) :=
      Real.pow_div_factorial_le_exp (2 * HP.b) (by positivity) 5
    have hb5 : HP.b ^ 5 * Real.exp (-(2 * HP.b)) ≤ 15 / 4 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      norm_num [Nat.factorial] at hexp5
      linarith
    calc α / (2 * (2 : ℝ) ^ k) * (((2 : ℝ) ^ k) ^ 2 + (2 * HP.m : ℕ)) *
            (((2 : ℝ) ^ k) ^ 2 + (2 * HP.m : ℕ) + 1)
        = (α / (2 * (2 : ℝ) ^ k)) *
            ((((2 : ℝ) ^ k) ^ 2 + (2 * HP.m : ℕ)) * (((2 : ℝ) ^ k) ^ 2 + (2 * HP.m : ℕ) + 1)) :=
          by ring
      _ ≤ (α / 2) * (12 * HP.b ^ 6) :=
          mul_le_mul
            (div_le_div_of_nonneg_left hα.le (by norm_num) (by linarith))
            hprod (by positivity) (by positivity)
      _ = 6 * HP.b * (HP.b ^ 5 * Real.exp (-(2 * HP.b))) := by dsimp [α]; ring
      _ ≤ 6 * HP.b * (15 / 4) := mul_le_mul_of_nonneg_left hb5 (by positivity)
      _ = (45 / 2 : ℝ) * HP.b := by ring
  have hterm3 : ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * (2 : ℝ) ^ k) *
        Real.exp (-(u_gam ^ 2 / (2 * ((2 : ℝ) ^ k + (K₀ : ℝ) + u_gam)))) ≤ (1 / 2 : ℝ) * HP.b := by
    have hpow_eq : u_gam ^ 2 / (2 * ((2 : ℝ) ^ k + (K₀ : ℝ) + u_gam)) = u_gam / 4 := by
      have : (2 : ℝ) ^ k + (K₀ : ℝ) + u_gam = 2 * u_gam := by dsimp [u_gam]; ring
      rw [this]
      by_cases hu0 : u_gam = 0
      · simp [hu0]
      · field_simp; ring
    have hug_ge : 28 * (HP.b * (2 : ℝ) ^ k) ≤ u_gam := by
      dsimp only [u_gam, K₀]; push_cast
      have hlam_inv : 0 ≤ 1 / cs.lam := by positivity
      have : 0 ≤ (1 / cs.lam + (51 / 16 : ℝ) * K) * (HP.b * (2 : ℝ) ^ k) := by positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) q]
    have hcomb_exp : 5 * (2 : ℝ) ^ k + 2 * HP.b - u_gam / 4 ≤ 0 := by
      have h1 : (2 : ℝ) ^ k ≤ HP.b * (2 : ℝ) ^ k := by nlinarith only [hb1, hn_pos]
      have h2 : HP.b ≤ HP.b * (2 : ℝ) ^ k := by nlinarith only [hn1, hb_pos]
      linarith only [hug_ge, h1, h2]
    have hdiv_le : ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * (2 : ℝ) ^ k) ≤
        (1 / 2 : ℝ) * Real.exp (5 * (2 : ℝ) ^ k + 2 * HP.b) := by
      rw [show 2 * α * (2 : ℝ) ^ k = (2 * (2 : ℝ) ^ k) * α by ring, div_mul_eq_div_div,
        div_eq_mul_inv (b := α),
        show α⁻¹ = Real.exp (2 * HP.b) by dsimp [α]; rw [Real.exp_neg, inv_inv]]
      calc ((sphereNet (TC.Dat k)).card : ℝ) / (2 * (2 : ℝ) ^ k) * Real.exp (2 * HP.b)
          ≤ (Real.exp (5 * (2 : ℝ) ^ k) / 2) * Real.exp (2 * HP.b) :=
            mul_le_mul_of_nonneg_right
              (div_le_div₀ (Real.exp_pos _).le hnet_exp (by norm_num) (by linarith only [hn1]))
              (Real.exp_pos _).le
        _ = (1 / 2 : ℝ) * Real.exp (5 * (2 : ℝ) ^ k + 2 * HP.b) := by
            rw [Real.exp_add]; ring
    calc ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * (2 : ℝ) ^ k) *
            Real.exp (-(u_gam ^ 2 / (2 * ((2 : ℝ) ^ k + (K₀ : ℝ) + u_gam))))
        = ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * (2 : ℝ) ^ k) * Real.exp (-(u_gam / 4)) := by
          rw [hpow_eq]
      _ ≤ (1 / 2 : ℝ) * Real.exp (5 * (2 : ℝ) ^ k + 2 * HP.b) * Real.exp (-(u_gam / 4)) :=
          mul_le_mul_of_nonneg_right hdiv_le (Real.exp_pos _).le
      _ = (1 / 2 : ℝ) * Real.exp (5 * (2 : ℝ) ^ k + 2 * HP.b - u_gam / 4) := by
          rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ (1 / 2 : ℝ) * Real.exp 0 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hcomb_exp) (by norm_num)
      _ = 1 / 2 := by rw [Real.exp_zero, mul_one]
      _ ≤ (1 / 2 : ℝ) * HP.b := by linarith only [hb1]
  have hterm4 : ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * (2 : ℝ) ^ k) *
        ((I.card : ℝ) * ∑ a ∈ I, ε_dir a) ≤
      2 * W * Real.exp (-(K / 32) * HP.b) := by
    rw [hsum_dir]
    have hdiv_le : ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * (2 : ℝ) ^ k) ≤
        (1 / 2 : ℝ) * Real.exp (5 * HP.b + 2 * HP.b) := by
      rw [show 2 * α * (2 : ℝ) ^ k = (2 * (2 : ℝ) ^ k) * α by ring, div_mul_eq_div_div,
        div_eq_mul_inv (b := α),
        show α⁻¹ = Real.exp (2 * HP.b) by dsimp [α]; rw [Real.exp_neg, inv_inv]]
      calc ((sphereNet (TC.Dat k)).card : ℝ) / (2 * (2 : ℝ) ^ k) * Real.exp (2 * HP.b)
          ≤ (Real.exp (5 * HP.b) / 2) * Real.exp (2 * HP.b) :=
            mul_le_mul_of_nonneg_right
              (div_le_div₀ (Real.exp_pos _).le
                (hnet_exp.trans (Real.exp_le_exp.2 (by linarith only [hnb])))
                (by norm_num) (by linarith only [hn1]))
              (Real.exp_pos _).le
        _ = (1 / 2 : ℝ) * Real.exp (5 * HP.b + 2 * HP.b) := by rw [Real.exp_add]; ring
    have hexp_le : 5 * HP.b + 2 * HP.b - u_dir * HP.b / 102 ≤ -(K / 32) * HP.b := by
      dsimp only [u_dir]; nlinarith only [hb_pos, hK]
    calc ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * (2 : ℝ) ^ k) *
            (3 * W * Real.exp (-(u_dir * HP.b / 102)))
        ≤ ((1 / 2 : ℝ) * Real.exp (5 * HP.b + 2 * HP.b)) *
            (3 * W * Real.exp (-(u_dir * HP.b / 102))) :=
          mul_le_mul_of_nonneg_right hdiv_le
            (mul_nonneg (mul_nonneg (by norm_num) hW0) (Real.exp_pos _).le)
      _ = (3 / 2 : ℝ) * W * Real.exp (5 * HP.b + 2 * HP.b - u_dir * HP.b / 102) := by
          rw [show (1 / 2 : ℝ) * Real.exp (5 * HP.b + 2 * HP.b) *
              (3 * W * Real.exp (-(u_dir * HP.b / 102))) =
              (3 / 2 : ℝ) * W * (Real.exp (5 * HP.b + 2 * HP.b) *
                Real.exp (-(u_dir * HP.b / 102))) by ring, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ (3 / 2 : ℝ) * W * Real.exp (-(K / 32) * HP.b) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_le) (mul_nonneg (by norm_num) hW0)
      _ ≤ 2 * W * Real.exp (-(K / 32) * HP.b) := by
          have hnn : 0 ≤ W * Real.exp (-(K / 32) * HP.b) :=
            mul_nonneg hW0 (Real.exp_pos _).le
          linarith only [hnn]
  have hterm5 : ((2 * HP.m : ℕ) : ℝ) * ((I.card : ℝ) * ∑ a ∈ I, ε_bad a) ≤
      120 * W * Real.exp (-(K / 32) * HP.b) := by
    rw [hsum_bad]
    have hexp3 : HP.b ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp HP.b :=
      Real.pow_div_factorial_le_exp HP.b hb_pos.le 3
    have hb3 : HP.b ^ 3 * Real.exp (-(K / 32) * HP.b) ≤ 6 := by
      have h1 : Real.exp (-(K / 32) * HP.b) ≤ Real.exp (-HP.b) :=
        Real.exp_le_exp.2 (by nlinarith only [hK, hb_pos])
      calc HP.b ^ 3 * Real.exp (-(K / 32) * HP.b)
          ≤ HP.b ^ 3 * Real.exp (-HP.b) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hb_pos.le 3)
        _ ≤ 6 := by
            rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
            norm_num [Nat.factorial] at hexp3
            linarith only [hexp3]
    have hm_bound : ((2 * HP.m : ℕ) : ℝ) ≤ 2 * HP.b ^ 3 := by push_cast; linarith only [hm_le]
    calc ((2 * HP.m : ℕ) : ℝ) * (10 * W * Real.exp (-(1 / 16 : ℝ) * K * HP.b))
        ≤ (2 * HP.b ^ 3) * (10 * W * Real.exp (-(1 / 16 : ℝ) * K * HP.b)) :=
          mul_le_mul_of_nonneg_right hm_bound
            (mul_nonneg (mul_nonneg (by norm_num) hW0) (Real.exp_pos _).le)
      _ = 20 * (HP.b ^ 3 * Real.exp (-(K / 32) * HP.b)) * (W * Real.exp (-(K / 32) * HP.b)) := by
          have : Real.exp (-(1 / 16 : ℝ) * K * HP.b) =
              Real.exp (-(K / 32) * HP.b) * Real.exp (-(K / 32) * HP.b) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [this]; ring
      _ ≤ 20 * 6 * (W * Real.exp (-(K / 32) * HP.b)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb3 (by norm_num))
            (mul_nonneg hW0 (Real.exp_pos _).le)
      _ = 120 * W * Real.exp (-(K / 32) * HP.b) := by ring
  have hnorm_nonneg : 0 ≤ ∑ rs, ∑ ω, ‖vSurv rs ω‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcoef : (2 * ((2 : ℝ) ^ k + (K₀ : ℝ) + u_gam) / (2 : ℝ) ^ k +
      α / (2 * (2 : ℝ) ^ k) * (((2 : ℝ) ^ k) ^ 2 + (2 * HP.m : ℕ)) *
        (((2 : ℝ) ^ k) ^ 2 + (2 * HP.m : ℕ) + 1) +
      ((sphereNet (TC.Dat k)).card : ℝ) / (2 * α * (2 : ℝ) ^ k) *
        Real.exp (-(u_gam ^ 2 / (2 * ((2 : ℝ) ^ k + (K₀ : ℝ) + u_gam))))) ≤
      (4 / cs.lam + 13 * K + 1510 + 4 * (q : ℝ)) * HP.b := by
    nlinarith only [hterm1, hterm2, hterm3, hK, hb_pos]
  have hgood_le := mul_le_mul_of_nonneg_right hcoef hnorm_nonneg
  linarith only [hgood_le, hterm4, hterm5]

/-- **Coherent-sum `counts_bell`** (`[H13]`, `[H15]`, `eq:counts` first inequality for any mask
inside list `ℓ`). -/
theorem coherent_counts_bell {κ : Type*} {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) {K : ℝ} (hK : 40 ≤ K) (hKlam : K * cs.lam ≤ 1 / 4)
    (ℓ : SampleList) (mask : Fin P.L → Bool)
    (hmask : ∀ i, mask i = true → inList P.pattern ℓ i = true)
    {Y : TC.Addr P.L} (hY : ∀ i, mask i = true → Y ≠ listAddr ℓ i)
    (I : Finset κ) (ξ : κ → CoherentSummand P R des) {q : ℕ}
    (hq : ∀ a ∈ I, (ξ a).badSlots.card ≤ q) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let w (r : SampleSeq P.L des) := ∑ a ∈ I, (ξ a).vec r
    let vSurv (rs : Fin P.L → SurvRec des) :=
      survOut P R des HP.a ℓ mask rs *ᵥ w (fun j => (rs j).sample)
    let W : ℝ := (I.card : ℝ) * ∑ a ∈ I, (ξ a).normBound ^ 2
    ∑ rs, ∑ a ∈ survAddrs ℓ rs, (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re ≤
      (8 / cs.lam + 26 * K + 3020 + 8 * (q : ℝ)) * HP.b * (∑ rs, ∑ ω, ‖vSurv rs ω‖ ^ 2) +
        244 * W * Real.exp (-(K / 32) * HP.b) := by
  intro ℛ w vSurv W
  let maskA : Fin P.L → Bool := fun j => mask j && !P.pattern j
  let maskB : Fin P.L → Bool := fun j => mask j && P.pattern j
  have hsubA : ∀ j, maskA j = true → mask j = true := fun j h => by
    simp only [maskA, Bool.and_eq_true] at h; exact h.1
  have hsubB : ∀ j, maskB j = true → mask j = true := fun j h => by
    simp only [maskB, Bool.and_eq_true] at h; exact h.1
  have hhalf : ∀ (mask' : Fin P.L → Bool) (transp : Bool),
      (∀ j, mask' j = true → mask j = true) →
      (∀ i, mask' i = true → decide (ℓ = .v ∧ P.pattern i = true) = transp) →
      ∑ rs, ∑ a ∈ ((survSlots rs).filter (fun j => mask' j = true)).image (listAddr ℓ),
          (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re ≤
        (4 / cs.lam + 13 * K + 1510 + 4 * (q : ℝ)) * HP.b * (∑ rs, ∑ ω, ‖vSurv rs ω‖ ^ 2) +
          122 * W * Real.exp (-(K / 32) * HP.b) := by
    intro mask' transp hsub htr
    have heq : ∑ rs, ∑ a ∈ ((survSlots rs).filter (fun j => mask' j = true)).image (listAddr ℓ),
          (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re =
        ∑ rs', ∑ a ∈ survAddrs ℓ rs',
          (star (survOut P R des HP.a ℓ mask' rs' *ᵥ w (fun j => (rs' j).sample)) ⬝ᵥ
            (ℛ.bellAt Y a *ᵥ (survOut P R des HP.a ℓ mask' rs' *ᵥ
              w (fun j => (rs' j).sample)))).re := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ) (t := Finset.univ)
        (g := fun rs : Fin P.L → SurvRec des => fun j => (rs j).sample)
        (fun _ _ => Finset.mem_univ _)]
      symm
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ) (t := Finset.univ)
        (g := fun rs' : Fin P.L → SurvRec des => fun j => (rs' j).sample)
        (fun _ _ => Finset.mem_univ _)]
      symm
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 := sum_bellAt_survOut_submask P oL rL hoL hrL des HP.a ℓ mask mask' hsub hY r (w r)
      calc ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
                (fun j => (rs j).sample) = r),
              ∑ a ∈ ((survSlots rs).filter (fun j => mask' j = true)).image (listAddr ℓ),
                (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re
          = ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
                (fun j => (rs j).sample) = r),
              ∑ a ∈ ((survSlots rs).filter (fun j => mask' j = true)).image (listAddr ℓ),
                (star (survOut P R des HP.a ℓ mask rs *ᵥ w r) ⬝ᵥ
                  (ℛ.bellAt Y a *ᵥ (survOut P R des HP.a ℓ mask rs *ᵥ w r))).re :=
            Finset.sum_congr rfl fun rs hrs => by simp only [vSurv, (Finset.mem_filter.1 hrs).2]
        _ = ∑ rs' ∈ Finset.univ.filter (fun rs' : Fin P.L → SurvRec des =>
                (fun j => (rs' j).sample) = r),
              ∑ a ∈ survAddrs ℓ rs',
                (star (survOut P R des HP.a ℓ mask' rs' *ᵥ w r) ⬝ᵥ
                  (ℛ.bellAt Y a *ᵥ (survOut P R des HP.a ℓ mask' rs' *ᵥ w r))).re := h1
        _ = ∑ rs' ∈ Finset.univ.filter (fun rs' : Fin P.L → SurvRec des =>
                (fun j => (rs' j).sample) = r),
              ∑ a ∈ survAddrs ℓ rs',
                (star (survOut P R des HP.a ℓ mask' rs' *ᵥ w (fun j => (rs' j).sample)) ⬝ᵥ
                  (ℛ.bellAt Y a *ᵥ (survOut P R des HP.a ℓ mask' rs' *ᵥ
                    w (fun j => (rs' j).sample)))).re :=
            Finset.sum_congr rfl fun rs' hrs' => by simp only [(Finset.mem_filter.1 hrs').2]
    have hnorm_eq : ∑ rs', ∑ ω,
          ‖(survOut P R des HP.a ℓ mask' rs' *ᵥ w (fun j => (rs' j).sample)) ω‖ ^ 2 =
        ∑ rs, ∑ ω, ‖vSurv rs ω‖ ^ 2 := by
      rw [LAppCoherentAux.sum_normSq_survOut_all, LAppCoherentAux.sum_normSq_survOut_all]
    rw [heq]
    have h := coherent_counts_bell_uniform P oL rL hoL hrL des HP hL hK hKlam ℓ mask'
      (fun i hi => hmask i (hsub i hi)) transp htr (fun i hi => hY i (hsub i hi)) I ξ hq
    dsimp only at h
    rwa [hnorm_eq] at h
  have hsplit : ∀ rs, ∑ a ∈ survAddrs ℓ rs, (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re =
      ∑ a ∈ ((survSlots rs).filter (fun j => maskA j = true)).image (listAddr ℓ),
        (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re +
      ∑ a ∈ ((survSlots rs).filter (fun j => maskB j = true)).image (listAddr ℓ),
        (star (vSurv rs) ⬝ᵥ (ℛ.bellAt Y a *ᵥ vSurv rs)).re := by
    intro rs
    by_cases hall : ∀ j ∈ survSlots rs, mask j = true
    · have hun : survAddrs ℓ rs =
          ((survSlots rs).filter (fun j => maskA j = true)).image (listAddr ℓ) ∪
          ((survSlots rs).filter (fun j => maskB j = true)).image (listAddr ℓ) := by
        ext a; simp only [survAddrs, maskA, maskB, Finset.mem_union, Finset.mem_image,
          Finset.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
        constructor
        · rintro ⟨j, hj, rfl⟩
          cases hp : P.pattern j
          · exact Or.inl ⟨j, ⟨hj, hall j hj, hp⟩, rfl⟩
          · exact Or.inr ⟨j, ⟨hj, hall j hj, hp⟩, rfl⟩
        · rintro (⟨j, ⟨hj, _, _⟩, rfl⟩ | ⟨j, ⟨hj, _, _⟩, rfl⟩) <;> exact ⟨j, hj, rfl⟩
      have hd : Disjoint
          (((survSlots rs).filter (fun j => maskA j = true)).image (listAddr ℓ))
          (((survSlots rs).filter (fun j => maskB j = true)).image (listAddr ℓ)) := by
        rw [Finset.disjoint_left]
        rintro a ha hb
        simp only [maskA, maskB, Finset.mem_image, Finset.mem_filter, Bool.and_eq_true,
          Bool.not_eq_true'] at ha hb
        obtain ⟨j₁, ⟨_, _, hp₁⟩, rfl⟩ := ha
        obtain ⟨j₂, ⟨_, _, hp₂⟩, heq⟩ := hb
        have := listAddr_injective ℓ heq; subst this; simp [hp₁] at hp₂
      rw [hun, Finset.sum_union hd]
    · push Not at hall
      obtain ⟨j, hj, hmj⟩ := hall
      simp [vSurv, LAppCoherentAux.survOut_eq_zero_of_unmasked_surv P R des HP.a ℓ mask
        (Bool.eq_false_iff.2 hmj) (Finset.mem_filter.1 hj).2]
  have hA := hhalf maskA false hsubA (fun i hi => by
    simp only [maskA, Bool.and_eq_true, Bool.not_eq_true'] at hi; simp [hi.2])
  have hB := hhalf maskB (decide (ℓ = .v)) hsubB (fun i hi => by
    simp only [maskB, Bool.and_eq_true] at hi; simp [hi.2])
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  exact (add_le_add hA hB).trans_eq (by ring)

/-- **Coherent-sum weighted Bell-sum bound after undoing the survivor filter `C_i / 2`**
(`[H13]` (5), `[H15]`; used for `.uA`/`.uB` and for `.v` in `LAppDerivG`). -/
theorem coherent_counts_weighted_bell {κ : Type*} {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) {K : ℝ} (hK : 40 ≤ K) (hKlam : K * cs.lam ≤ 1 / 4)
    (ℓ : SampleList) (mask : Fin P.L → Bool)
    (hmask : ∀ i, mask i = true → inList P.pattern ℓ i = true)
    {Y : TC.Addr P.L} (hY : ∀ j, mask j = true → Y ≠ .slotIn j ∧ Y ≠ .slotOut j)
    (I : Finset κ) (ξ : κ → CoherentSummand P R des) {q : ℕ}
    (hq : ∀ a ∈ I, (ξ a).badSlots.card ≤ q) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let w (r : SampleSeq P.L des) := ∑ a ∈ I, (ξ a).vec r
    let W : ℝ := (I.card : ℝ) * ∑ a ∈ I, (ξ a).normBound ^ 2
    ∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
        (star (ordSideOp P R k i *ᵥ w r) ⬝ᵥ
          ((ℛ.op1 (listAddr ℓ i) (effWeight des P.pattern HP.a ℓ i r) *
              ℛ.bellAt Y (listAddr ℓ i) *
              ℛ.op1 (listAddr ℓ i) (effWeight des P.pattern HP.a ℓ i r)) *ᵥ
            (ordSideOp P R k i *ᵥ w r))).re ≤
      (32 / cs.lam + 104 * K + 12080 + 32 * (q : ℝ)) * HP.b * (∑ r, ∑ ω, ‖w r ω‖ ^ 2) +
        976 * W * Real.exp (-(K / 32) * HP.b) := by
  intro ℛ w W
  have hY' : ∀ j, mask j = true → Y ≠ listAddr ℓ j := by
    intro j hj; cases ℓ with
    | uA => exact (hY j hj).1
    | uB => exact (hY j hj).1
    | v => exact (hY j hj).2
  have hundo : ∀ r : SampleSeq P.L des,
      ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
          (star (ordSideOp P R k i *ᵥ w r) ⬝ᵥ
            ((ℛ.op1 (listAddr ℓ i) (effWeight des P.pattern HP.a ℓ i r) *
                ℛ.bellAt Y (listAddr ℓ i) *
                ℛ.op1 (listAddr ℓ i) (effWeight des P.pattern HP.a ℓ i r)) *ᵥ
              (ordSideOp P R k i *ᵥ w r))).re =
      4 * ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
            (fun j => (rs j).sample) = r),
          ∑ a' ∈ survAddrs ℓ rs,
            (star (survOut P R des HP.a ℓ mask rs *ᵥ w r) ⬝ᵥ
              (ℛ.bellAt Y a' *ᵥ (survOut P R des HP.a ℓ mask rs *ᵥ w r))).re := by
    intro r
    have h := undo_survFilter_bellSum P R oL rL hoL hrL des HP.a ℓ mask hY r (w r)
    linarith
  have hfib : ∑ r, ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des =>
          (fun j => (rs j).sample) = r),
        ∑ a' ∈ survAddrs ℓ rs,
          (star (survOut P R des HP.a ℓ mask rs *ᵥ w r) ⬝ᵥ
            (ℛ.bellAt Y a' *ᵥ (survOut P R des HP.a ℓ mask rs *ᵥ w r))).re =
      ∑ rs, ∑ a' ∈ survAddrs ℓ rs,
        (star (survOut P R des HP.a ℓ mask rs *ᵥ w (fun j => (rs j).sample)) ⬝ᵥ
          (ℛ.bellAt Y a' *ᵥ (survOut P R des HP.a ℓ mask rs *ᵥ
            w (fun j => (rs j).sample)))).re := by
    symm
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := Finset.univ)
      (g := fun rs : Fin P.L → SurvRec des => fun j => (rs j).sample)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun rs hrs => ?_
    rw [(Finset.mem_filter.1 hrs).2]
  simp_rw [hundo, ← Finset.mul_sum, hfib]
  have h := coherent_counts_bell P oL rL hoL hrL des HP hL hK hKlam ℓ mask hmask hY' I ξ hq
  dsimp only at h
  rw [LAppCoherentAux.sum_normSq_survOut_all P R des HP.a ℓ mask w] at h
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)

/-- **Coherent-sum positive dominating test bound `∑_i ⟨J_i⁺(Y)⟩`** (`[H13]` (6), `[H15]`,
`eq:counts` middle inequality). -/
theorem coherent_counts_JPlus {κ : Type*} {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) {K : ℝ} (hK : 40 ≤ K) (hKlam : K * cs.lam ≤ 1 / 4)
    (mask : Fin P.L → Bool)
    {Y : TC.Addr P.L} (hY : ∀ j, mask j = true → Y ≠ .slotIn j ∧ Y ≠ .slotOut j)
    (I : Finset κ) (ξ : κ → CoherentSummand P R des) {q : ℕ}
    (hq : ∀ a ∈ I, (ξ a).badSlots.card ≤ q) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let w (r : SampleSeq P.L des) := ∑ a ∈ I, (ξ a).vec r
    let W : ℝ := (I.card : ℝ) * ∑ a ∈ I, (ξ a).normBound ^ 2
    ∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
        (star (ordSideOp P R k i *ᵥ w r) ⬝ᵥ
          (JiPlus ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ w r))).re ≤
      (192 / cs.lam + 624 * K + 72504 + 192 * (q : ℝ)) * HP.b * (∑ r, ∑ ω, ‖w r ω‖ ^ 2) +
        5856 * W * Real.exp (-(K / 32) * HP.b) := by
  intro ℛ w W
  have hlam8 : cs.lam ≤ 1 / 8 := by
    have := LAppCoherentAux.high_lam_le_quarter HP hK hKlam; linarith
  have hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k :=
    LAppCoherentAux.high_a_mul_L_le HP hL
  let maskA : Fin P.L → Bool := fun j => mask j && !P.pattern j
  let maskB : Fin P.L → Bool := fun j => mask j && P.pattern j
  have hsubA : ∀ j, maskA j = true → mask j = true := fun j h => by
    simp only [maskA, Bool.and_eq_true] at h; exact h.1
  have hsubB : ∀ j, maskB j = true → mask j = true := fun j h => by
    simp only [maskB, Bool.and_eq_true] at h; exact h.1
  have hpt : ∀ (r : SampleSeq P.L des) (i : Fin P.L),
      mask i = true → r i = none →
      (star (ordSideOp P R k i *ᵥ w r) ⬝ᵥ
        (JiPlus ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ w r))).re ≤
      3 * (star (ordSideOp P R k i *ᵥ w r) ⬝ᵥ
          ((ℛ.op1 (listAddr (uList (P.pattern i)) i)
                (effWeight des P.pattern HP.a (uList (P.pattern i)) i r) *
              ℛ.bellAt Y (listAddr (uList (P.pattern i)) i) *
              ℛ.op1 (listAddr (uList (P.pattern i)) i)
                (effWeight des P.pattern HP.a (uList (P.pattern i)) i r)) *ᵥ
            (ordSideOp P R k i *ᵥ w r))).re +
      (12 / (4 : ℝ) ^ k) * (∑ ω, ‖w r ω‖ ^ 2) := by
    intro r i hmi _
    have hD : Y ≠ .slotIn i := (hY i hmi).1
    have hJle := JiPlus_le ℛ des P.pattern HP.a i r hD
    have hqle := (Complex.nonneg_iff.1
      ((Matrix.le_iff.1 hJle).dotProduct_mulVec_nonneg (ordSideOp P R k i *ᵥ w r))).1
    have hci3 : ci des P.pattern HP.a i r ≤ 3 :=
      c_le des P.pattern HP.a HP.a_pos.le cs.lam_pos.le hlam8 hbd i r
    have hci0 : 0 ≤ ci des P.pattern HP.a i r := ci_nonneg des P.pattern HP.a i r
    have haddr : listAddr (uList (P.pattern i)) i = .slotIn i := by
      cases P.pattern i <;> rfl
    have heff : effWeight des P.pattern HP.a (uList (P.pattern i)) i r =
        Cu des P.pattern HP.a i r := by
      cases hp : P.pattern i <;> simp [effWeight, uList, Cu, hp]
    have hterm_nonneg : 0 ≤ (star (ordSideOp P R k i *ᵥ w r) ⬝ᵥ
        ((ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r) * ℛ.bellAt Y (.slotIn i) *
            ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r)) *ᵥ
          (ordSideOp P R k i *ᵥ w r))).re := by
      have hpsd : (ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r) * ℛ.bellAt Y (.slotIn i) *
          ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r)).PosSemidef := by
        nth_rw 1 [← (ℛ.op1_isHermitian (.slotIn i) (Cu_posDef des P.pattern HP.a i r).isHermitian).eq]
        exact (bellAt_posSemidef ℛ hD).conjTranspose_mul_mul_same _
      exact (Complex.nonneg_iff.1 (hpsd.dotProduct_mulVec_nonneg _)).1
    have ho_norm : ∑ ω, ‖(ordSideOp P R k i *ᵥ w r) ω‖ ^ 2 ≤ ∑ ω, ‖w r ω‖ ^ 2 := by
      have h1 := TC.sum_norm_sq_mulVec_le (ordSideOp P R k i) (w r)
      have h2 : ‖ordSideOp P R k i‖ ^ 2 ≤ 1 := by
        have := norm_ordSideOp_le (k := k) P R i; nlinarith [norm_nonneg (ordSideOp P R k i)]
      exact h1.trans (by nlinarith [Finset.sum_nonneg fun ω (_ : ω ∈ Finset.univ) => sq_nonneg ‖w r ω‖])
    rw [haddr, heff]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul,
      Complex.sub_re, Complex.re_ofReal_mul, Complex.add_re,
      LAppGoodSamplesAux.re_star_dotProduct_self] at hqle
    have hfirst : ci des P.pattern HP.a i r *
        ((star (ordSideOp P R k i *ᵥ w r) ⬝ᵥ
            ((ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r) * ℛ.bellAt Y (.slotIn i) *
                ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r)) *ᵥ
              (ordSideOp P R k i *ᵥ w r))).re +
          4 / (4 : ℝ) ^ k * ∑ ω, ‖(ordSideOp P R k i *ᵥ w r) ω‖ ^ 2) ≤
        3 * (star (ordSideOp P R k i *ᵥ w r) ⬝ᵥ
            ((ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r) * ℛ.bellAt Y (.slotIn i) *
                ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r)) *ᵥ
              (ordSideOp P R k i *ᵥ w r))).re +
          12 / (4 : ℝ) ^ k * ∑ ω, ‖w r ω‖ ^ 2 := by
      let tval := (star (ordSideOp P R k i *ᵥ w r) ⬝ᵥ
        ((ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r) * ℛ.bellAt Y (.slotIn i) *
            ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r)) *ᵥ
          (ordSideOp P R k i *ᵥ w r))).re
      have hsum_nn : 0 ≤ 4 / (4 : ℝ) ^ k * ∑ ω, ‖(ordSideOp P R k i *ᵥ w r) ω‖ ^ 2 := by positivity
      calc ci des P.pattern HP.a i r *
              (tval + 4 / (4 : ℝ) ^ k * ∑ ω, ‖(ordSideOp P R k i *ᵥ w r) ω‖ ^ 2)
          ≤ 3 * (tval + 4 / (4 : ℝ) ^ k * ∑ ω, ‖(ordSideOp P R k i *ᵥ w r) ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hci3 (add_nonneg hterm_nonneg hsum_nn)
        _ = 3 * tval + (12 / (4 : ℝ) ^ k) * ∑ ω, ‖(ordSideOp P R k i *ᵥ w r) ω‖ ^ 2 := by ring
        _ ≤ 3 * tval + (12 / (4 : ℝ) ^ k) * ∑ ω, ‖w r ω‖ ^ 2 :=
            add_le_add_right (mul_le_mul_of_nonneg_left ho_norm (by positivity)) _
    linarith
  have hsplit : ∀ r : SampleSeq P.L des,
      ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
          (star (ordSideOp P R k i *ᵥ w r) ⬝ᵥ
            ((ℛ.op1 (listAddr (uList (P.pattern i)) i)
                  (effWeight des P.pattern HP.a (uList (P.pattern i)) i r) *
                ℛ.bellAt Y (listAddr (uList (P.pattern i)) i) *
                ℛ.op1 (listAddr (uList (P.pattern i)) i)
                  (effWeight des P.pattern HP.a (uList (P.pattern i)) i r)) *ᵥ
              (ordSideOp P R k i *ᵥ w r))).re =
      ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => maskA i = true ∧ r i = none),
          (star (ordSideOp P R k i *ᵥ w r) ⬝ᵥ
            ((ℛ.op1 (listAddr .uA i) (effWeight des P.pattern HP.a .uA i r) *
                ℛ.bellAt Y (listAddr .uA i) *
                ℛ.op1 (listAddr .uA i) (effWeight des P.pattern HP.a .uA i r)) *ᵥ
              (ordSideOp P R k i *ᵥ w r))).re +
      ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => maskB i = true ∧ r i = none),
          (star (ordSideOp P R k i *ᵥ w r) ⬝ᵥ
            ((ℛ.op1 (listAddr .uB i) (effWeight des P.pattern HP.a .uB i r) *
                ℛ.bellAt Y (listAddr .uB i) *
                ℛ.op1 (listAddr .uB i) (effWeight des P.pattern HP.a .uB i r)) *ᵥ
              (ordSideOp P R k i *ᵥ w r))).re := by
    intro r
    have hun : Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none) =
        Finset.univ.filter (fun i : Fin P.L => maskA i = true ∧ r i = none) ∪
        Finset.univ.filter (fun i : Fin P.L => maskB i = true ∧ r i = none) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        maskA, maskB, Bool.and_eq_true, Bool.not_eq_true']
      cases P.pattern i <;> tauto
    have hd : Disjoint
        (Finset.univ.filter (fun i : Fin P.L => maskA i = true ∧ r i = none))
        (Finset.univ.filter (fun i : Fin P.L => maskB i = true ∧ r i = none)) := by
      rw [Finset.disjoint_left]
      intro i ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, maskA, maskB,
        Bool.and_eq_true, Bool.not_eq_true'] at ha hb
      simp [ha.1.2] at hb
    rw [hun, Finset.sum_union hd]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_)
      (Finset.sum_congr rfl fun i hi => ?_)
    · have hp : P.pattern i = false := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, maskA,
          Bool.and_eq_true] at hi
        exact Bool.eq_false_iff.2 (by simpa using hi.1.2)
      simp only [uList, hp, Bool.false_eq_true, ↓reduceIte]
    · have hp : P.pattern i = true := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, maskB,
          Bool.and_eq_true] at hi; exact hi.1.2
      simp only [uList, hp, ↓reduceIte]
  have hA := coherent_counts_weighted_bell P oL rL hoL hrL des HP hL hK hKlam .uA maskA
    (fun i hi => by simp [maskA, Bool.and_eq_true] at hi; simp [inList, hi.2])
    (fun j hj => hY j (hsubA j hj)) I ξ hq
  have hB := coherent_counts_weighted_bell P oL rL hoL hrL des HP hL hK hKlam .uB maskB
    (fun i hi => by simp [maskB, Bool.and_eq_true] at hi; simp [inList, hi.2])
    (fun j hj => hY j (hsubB j hj)) I ξ hq
  have hconst : ∑ r : SampleSeq P.L des,
        ∑ _i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
          (12 / (4 : ℝ) ^ k) * (∑ ω, ‖w r ω‖ ^ 2) ≤
      24 * HP.b * ∑ r, ∑ ω, ‖w r ω‖ ^ 2 := by
    have hL_le : (P.L : ℝ) ≤ 2 * (HP.b * (4 : ℝ) ^ k) := by
      calc (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
        _ = 2 * (HP.b * (4 : ℝ) ^ k) := by rw [HP.hm]
    have hcoef : (12 / (4 : ℝ) ^ k) * (P.L : ℝ) ≤ 24 * HP.b := by
      calc (12 / (4 : ℝ) ^ k) * (P.L : ℝ)
          ≤ (12 / (4 : ℝ) ^ k) * (2 * (HP.b * (4 : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_left hL_le (by positivity)
        _ = 24 * HP.b := by field_simp; ring
    calc ∑ r : SampleSeq P.L des,
            ∑ _i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
              (12 / (4 : ℝ) ^ k) * (∑ ω, ‖w r ω‖ ^ 2)
        ≤ ∑ r : SampleSeq P.L des,
            ((P.L : ℝ) * ((12 / (4 : ℝ) ^ k) * (∑ ω, ‖w r ω‖ ^ 2))) :=
          Finset.sum_le_sum fun r _ => by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_le_univ _).trans (by simp)
      _ = ((12 / (4 : ℝ) ^ k) * (P.L : ℝ)) * ∑ r, ∑ ω, ‖w r ω‖ ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ 24 * HP.b * ∑ r, ∑ ω, ‖w r ω‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc ∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
          (star (ordSideOp P R k i *ᵥ w r) ⬝ᵥ
            (JiPlus ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ w r))).re
      ≤ ∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
          (3 * (star (ordSideOp P R k i *ᵥ w r) ⬝ᵥ
              ((ℛ.op1 (listAddr (uList (P.pattern i)) i)
                    (effWeight des P.pattern HP.a (uList (P.pattern i)) i r) *
                  ℛ.bellAt Y (listAddr (uList (P.pattern i)) i) *
                  ℛ.op1 (listAddr (uList (P.pattern i)) i)
                    (effWeight des P.pattern HP.a (uList (P.pattern i)) i r)) *ᵥ
                (ordSideOp P R k i *ᵥ w r))).re +
            (12 / (4 : ℝ) ^ k) * (∑ ω, ‖w r ω‖ ^ 2)) :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun i hi =>
          hpt r i (Finset.mem_filter.1 hi).2.1 (Finset.mem_filter.1 hi).2.2
    _ = 3 * (∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => maskA i = true ∧ r i = none),
            (star (ordSideOp P R k i *ᵥ w r) ⬝ᵥ
              ((ℛ.op1 (listAddr .uA i) (effWeight des P.pattern HP.a .uA i r) *
                  ℛ.bellAt Y (listAddr .uA i) *
                  ℛ.op1 (listAddr .uA i) (effWeight des P.pattern HP.a .uA i r)) *ᵥ
                (ordSideOp P R k i *ᵥ w r))).re +
          ∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => maskB i = true ∧ r i = none),
            (star (ordSideOp P R k i *ᵥ w r) ⬝ᵥ
              ((ℛ.op1 (listAddr .uB i) (effWeight des P.pattern HP.a .uB i r) *
                  ℛ.bellAt Y (listAddr .uB i) *
                  ℛ.op1 (listAddr .uB i) (effWeight des P.pattern HP.a .uB i r)) *ᵥ
                (ordSideOp P R k i *ᵥ w r))).re) +
        ∑ r, ∑ _i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
          (12 / (4 : ℝ) ^ k) * (∑ ω, ‖w r ω‖ ^ 2) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsplit, Finset.sum_add_distrib]
    _ ≤ 3 * (((32 / cs.lam + 104 * K + 12080 + 32 * (q : ℝ)) * HP.b * (∑ r, ∑ ω, ‖w r ω‖ ^ 2) +
              976 * W * Real.exp (-(K / 32) * HP.b)) +
            ((32 / cs.lam + 104 * K + 12080 + 32 * (q : ℝ)) * HP.b * (∑ r, ∑ ω, ‖w r ω‖ ^ 2) +
              976 * W * Real.exp (-(K / 32) * HP.b))) +
          24 * HP.b * ∑ r, ∑ ω, ‖w r ω‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add hA hB) (by norm_num)) hconst
    _ = _ := by ring
/-- **Coherent-sum `counts_J`** (`[H13]` (6), `[H15]`, `eq:counts` squared-norm bound on coherent
sums of modified histories). -/
theorem coherent_counts_J {κ : Type*} {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) {K : ℝ} (hK : 40 ≤ K) (hKlam : K * cs.lam ≤ 1 / 4)
    (mask : Fin P.L → Bool)
    {Y : TC.Addr P.L} (hY : ∀ j, mask j = true → Y ≠ .slotIn j ∧ Y ≠ .slotOut j)
    (I : Finset κ) (ξ : κ → CoherentSummand P R des) {q : ℕ}
    (hq : ∀ a ∈ I, (ξ a).badSlots.card ≤ q) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let w (r : SampleSeq P.L des) := ∑ a ∈ I, (ξ a).vec r
    let W : ℝ := (I.card : ℝ) * ∑ a ∈ I, (ξ a).normBound ^ 2
    ∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
        ∑ ω, ‖(Ji ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ w r)) ω‖ ^ 2 ≤
      (2304 / cs.lam + 7488 * K + 870048 + 2304 * (q : ℝ)) * HP.b * (∑ r, ∑ ω, ‖w r ω‖ ^ 2) +
        70272 * W * Real.exp (-(K / 32) * HP.b) := by
  intro ℛ w W
  have hlam8 : cs.lam ≤ 1 / 8 := by
    have := LAppCoherentAux.high_lam_le_quarter HP hK hKlam; linarith
  have hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k :=
    LAppCoherentAux.high_a_mul_L_le HP hL
  have hpt : ∀ (r : SampleSeq P.L des) (i : Fin P.L), mask i = true →
      ∑ ω, ‖(Ji ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ w r)) ω‖ ^ 2 ≤
        12 * (star (ordSideOp P R k i *ᵥ w r) ⬝ᵥ
          (JiPlus ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ w r))).re := by
    intro r i hmi
    have hD : Y ≠ .slotIn i := (hY i hmi).1
    have hJh := sampleJ_isHermitian ℛ hD (Cu_posDef des P.pattern HP.a i r).isHermitian
    have hsq := Ji_sq_le ℛ des P.pattern HP.a i r hD
    have hpos := sampleJPlus_posSemidef ℛ hD (Cu_posDef des P.pattern HP.a i r).posSemidef
    have hq_nn : 0 ≤ (star (ordSideOp P R k i *ᵥ w r) ⬝ᵥ
        (JiPlus ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ w r))).re :=
      (Complex.nonneg_iff.1 (hpos.dotProduct_mulVec_nonneg _)).1
    have hci3 : ci des P.pattern HP.a i r ≤ 3 :=
      c_le des P.pattern HP.a HP.a_pos.le cs.lam_pos.le hlam8 hbd i r
    have h1 := (Complex.nonneg_iff.1 ((Matrix.le_iff.1 hsq).dotProduct_mulVec_nonneg
      (ordSideOp P R k i *ᵥ w r))).1
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at h1
    rw [TC.sum_norm_sq_mulVec_eq,
      show (Ji ℛ des P.pattern HP.a i r Y)ᴴ = Ji ℛ des P.pattern HP.a i r Y from hJh.eq, ← sq]
    nlinarith
  have hJP := coherent_counts_JPlus P oL rL hoL hrL des HP hL hK hKlam mask hY I ξ hq
  dsimp only at hJP
  calc ∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
          ∑ ω, ‖(Ji ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ w r)) ω‖ ^ 2
      ≤ 12 * ∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
          (star (ordSideOp P R k i *ᵥ w r) ⬝ᵥ
            (JiPlus ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ w r))).re := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun i hi =>
          hpt r i (Finset.mem_filter.1 hi).2.1
    _ ≤ _ := (mul_le_mul_of_nonneg_left hJP (by norm_num)).trans_eq (by ring)

/-- `coherent_counts_J` specialized to a protocol satisfying `P.CountLE HP.m HP.ℓ`. -/
theorem coherent_counts_J_countLE {κ : Type*} {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) {K : ℝ} (hK : 40 ≤ K) (hKlam : K * cs.lam ≤ 1 / 4)
    (mask : Fin P.L → Bool)
    {Y : TC.Addr P.L} (hY : ∀ j, mask j = true → Y ≠ .slotIn j ∧ Y ≠ .slotOut j)
    (I : Finset κ) (ξ : κ → CoherentSummand P R des) {q : ℕ}
    (hq : ∀ a ∈ I, (ξ a).badSlots.card ≤ q) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let w (r : SampleSeq P.L des) := ∑ a ∈ I, (ξ a).vec r
    let W : ℝ := (I.card : ℝ) * ∑ a ∈ I, (ξ a).normBound ^ 2
    ∑ r, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => mask i = true ∧ r i = none),
        ∑ ω, ‖(Ji ℛ des P.pattern HP.a i r Y *ᵥ (ordSideOp P R k i *ᵥ w r)) ω‖ ^ 2 ≤
      (2304 / cs.lam + 7488 * K + 870048 + 2304 * (q : ℝ)) * HP.b * (∑ r, ∑ ω, ‖w r ω‖ ^ 2) +
        70272 * W * Real.exp (-(K / 32) * HP.b) := by
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le
    omega
  exact coherent_counts_J P oL rL hoL hrL des HP hL hK hKlam mask hY I ξ hq

/-- **Slot-indexed `eq:rowsign` for `J_s(Y)`** (`[H15]` (4), for `LAppSumChi` `[H18]`):
for `w r = ∑_{s : mask s ∧ r s = none} J_s(Y) (o_s (z s).vec r)`, combines `coherent_rowsign`
with `coherent_counts_JPlus` and `±J_s ⪯ J_s⁺` to bound `‖w‖²` directly by
`O_λ(b) ∑_r ∑_s ⟨J_s⁺(Y)⟩_{o_s (z s).vec r}` plus an exponential error in `K b`. -/
theorem coherent_rowsign_J {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) {K : ℝ} (hK : 40 ≤ K) (hKlam : K * cs.lam ≤ 1 / 4)
    (mask : Fin P.L → Bool)
    {Y : TC.Addr P.L} (hY : ∀ j, mask j = true → Y ≠ .slotIn j ∧ Y ≠ .slotOut j)
    (z : Fin P.L → CoherentSummand P R des) {q : ℕ}
    (hq : ∀ s, mask s = true → (z s).badSlots.card ≤ q) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let I := Finset.univ.filter fun s : Fin P.L => mask s = true
    let w (r : SampleSeq P.L des) :=
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
        Ji ℛ des P.pattern HP.a s r Y *ᵥ (ordSideOp P R k s *ᵥ (z s).vec r)
    ∑ r, ∑ ω, ‖w r ω‖ ^ 2 ≤
      (384 / cs.lam + 1248 * K + 145776 + 384 * (q : ℝ)) * HP.b *
        (∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
          (star (ordSideOp P R k s *ᵥ (z s).vec r) ⬝ᵥ
            (JiPlus ℛ des P.pattern HP.a s r Y *ᵥ (ordSideOp P R k s *ᵥ (z s).vec r))).re) +
      1317600 * ((I.card : ℝ) * ∑ s ∈ I, (z s).normBound ^ 2) * Real.exp (-(K / 32) * HP.b) := by
  intro ℛ I w
  have hlam8 : cs.lam ≤ 1 / 8 := by
    have := LAppCoherentAux.high_lam_le_quarter HP hK hKlam; linarith
  have hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k :=
    LAppCoherentAux.high_a_mul_L_le HP hL
  let B (s : Fin P.L) (r : SampleSeq P.L des) : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
    if mask s = true ∧ r s = none then Ji ℛ des P.pattern HP.a s r Y * ordSideOp P R k s else 0
  have hB_norm : ∀ s r, ‖B s r‖ ≤ 15 := by
    intro s r
    dsimp only [B]
    split_ifs with h
    · calc ‖Ji ℛ des P.pattern HP.a s r Y * ordSideOp P R k s‖
          ≤ ‖Ji ℛ des P.pattern HP.a s r Y‖ * ‖ordSideOp P R k s‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 15 * 1 := mul_le_mul
            (norm_Ji_le_fifteen ℛ des P.pattern HP.a HP.a_pos.le cs.lam_pos.le hlam8 hbd s r
              (hY s h.1).1)
            (norm_ordSideOp_le P R s) (norm_nonneg _) (by norm_num)
        _ = 15 := mul_one 15
    · rw [norm_zero]; norm_num
  let Bslots (s : Fin P.L) : Finset (Fin P.L) := insert s (LAppCoherentAux.addrSlot Y)
  have hB_comm : ∀ s r j, j ∉ Bslots s → ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute (B s r) (envRegOp (X := Out × P.Junk) (R := R) j M) := by
    intro s r j hj M
    have hjs : s ≠ j := fun h => hj (by simp [Bslots, h])
    have hYj := LAppCoherentAux.ne_of_notMem_addrSlot (a := Y) (j := j)
      (fun h => hj (by simp [Bslots, h]))
    dsimp only [B]
    split_ifs with h
    · exact (commute_Ji_envRegOp_of_ne P oL rL hoL hrL des P.pattern HP.a hjs (hY s h.1).1 hYj
        r M).mul_left (commute_ordSideOp_envRegOp_of_ne P hjs M)
    · exact Commute.zero_left _
  let ξ (s : Fin P.L) : CoherentSummand P R des :=
    (z s).mulPostOp (B s) 15 (by norm_num) (hB_norm s) (Bslots s) (hB_comm s)
  have hq' : ∀ s ∈ I, (ξ s).badSlots.card ≤ q + 2 := by
    intro s hs
    have hms : mask s = true := (Finset.mem_filter.1 hs).2
    have h1 : (Bslots s).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (LAppCoherentAux.card_addrSlot_le Y))
    exact (Finset.card_union_le _ _).trans (by have := hq s hms; omega)
  have hw_eq : ∀ r, w r = ∑ s ∈ I, (ξ s).vec r := by
    intro r
    have hsum : ∑ s ∈ I, (ξ s).vec r = ∑ s ∈ I, B s r *ᵥ (z s).vec r :=
      Finset.sum_congr rfl fun s _ => CoherentSummand.mulPostOp_vec _ _ _ _ _ _ _ r
    rw [hsum]
    dsimp only [w, B]
    have hfilt : I.filter (fun s => r s = none) =
        Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none) := by
      ext s; simp [I]
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hms : mask s = true := (Finset.mem_filter.1 hs).2
    by_cases hrs : r s = none
    · simp [hms, hrs, Matrix.mulVec_mulVec]
    · simp [hrs]
  let A (r : SampleSeq P.L des) (s : Fin P.L) : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
    ordSideOp P R k s * JiPlus ℛ des P.pattern HP.a s r Y * ordSideOp P R k s
  let J (r : SampleSeq P.L des) (s : Fin P.L) : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
    ordSideOp P R k s * Ji ℛ des P.pattern HP.a s r Y * ordSideOp P R k s
  let S_r (r : SampleSeq P.L des) : Finset (Fin P.L) :=
    Finset.univ.filter fun s : Fin P.L => mask s = true ∧ r s = none
  have hJ_pm : ∀ r ∈ Finset.univ, ∀ s ∈ S_r r, -A r s ≤ J r s ∧ J r s ≤ A r s := by
    intro r _ s hs
    have hD : Y ≠ .slotIn s := (hY s (Finset.mem_filter.1 hs).2.1).1
    have hpm := Ji_pm_le ℛ des P.pattern HP.a s r hD
    have hO : (ordSideOp P R k s)ᴴ = ordSideOp P R k s := (ordSideOp_isHermitian P R k s).eq
    constructor
    · rw [Matrix.le_iff, show J r s - -A r s =
          (ordSideOp P R k s)ᴴ * (Ji ℛ des P.pattern HP.a s r Y - -JiPlus ℛ des P.pattern HP.a s r Y) *
            ordSideOp P R k s by
          dsimp only [A, J]; rw [hO]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
            Matrix.neg_mul]]
      exact (Matrix.le_iff.1 hpm.1).conjTranspose_mul_mul_same _
    · rw [Matrix.le_iff, show A r s - J r s =
          (ordSideOp P R k s)ᴴ * (JiPlus ℛ des P.pattern HP.a s r Y - Ji ℛ des P.pattern HP.a s r Y) *
            ordSideOp P R k s by
          dsimp only [A, J]; rw [hO]; simp only [Matrix.mul_sub, Matrix.sub_mul]]
      exact (Matrix.le_iff.1 hpm.2).conjTranspose_mul_mul_same _
  have hw_J : ∀ r ∈ Finset.univ, w r = ∑ s ∈ S_r r, J r s *ᵥ (z s).vec r := by
    intro r _
    refine Finset.sum_congr rfl fun s hs => ?_
    have hD : Y ≠ .slotIn s := (hY s (Finset.mem_filter.1 hs).2.1).1
    have hcomm := commute_ordSideOp_Ji P oL rL hoL hrL des P.pattern HP.a s r hD
    dsimp only [J]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ordSideOp P R k s), hcomm.eq,
      Matrix.mul_assoc, ordSideOp_mul_self, ← Matrix.mulVec_mulVec]
  have hA_quad : ∀ (r : SampleSeq P.L des) (s : Fin P.L)
      (v : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ),
      (star v ⬝ᵥ (A r s *ᵥ v)).re =
        (star (ordSideOp P R k s *ᵥ v) ⬝ᵥ
          (JiPlus ℛ des P.pattern HP.a s r Y *ᵥ (ordSideOp P R k s *ᵥ v))).re := by
    intro r s v
    dsimp only [A]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.star_mulVec, (ordSideOp_isHermitian P R k s).eq]
  have hJP := coherent_counts_JPlus P oL rL hoL hrL des HP hL hK hKlam mask hY I ξ hq'
  let Lcoef : ℝ := (192 / cs.lam + 624 * K + 72504 + 192 * ((q + 2 : ℕ) : ℝ)) * HP.b
  let εval : ℝ := 1317600 * ((I.card : ℝ) * ∑ s ∈ I, (z s).normBound ^ 2) *
    Real.exp (-(K / 32) * HP.b)
  have hL1 : 1 ≤ Lcoef := by
    have hb1 : 1 ≤ HP.b := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans HP.n_le_b
    have hlam_inv : 0 ≤ 192 / cs.lam := by have := cs.lam_pos; positivity
    dsimp only [Lcoef]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have hε0 : 0 ≤ εval := by
    have : 0 ≤ ∑ s ∈ I, (z s).normBound ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp only [εval]; positivity
  have hA_bound : ∑ r ∈ Finset.univ, ∑ s ∈ S_r r, (star (w r) ⬝ᵥ (A r s *ᵥ w r)).re ≤
      Lcoef * (∑ r ∈ Finset.univ, ∑ ω, ‖w r ω‖ ^ 2) + εval := by
    simp_rw [hA_quad]
    have hW_eq : (I.card : ℝ) * ∑ s ∈ I, (ξ s).normBound ^ 2 =
        225 * ((I.card : ℝ) * ∑ s ∈ I, (z s).normBound ^ 2) := by
      have : ∀ s, (ξ s).normBound ^ 2 = 225 * (z s).normBound ^ 2 := fun s => by
        dsimp only [ξ, CoherentSummand.mulPostOp]; ring
      simp_rw [this, ← Finset.mul_sum]; ring
    simp_rw [← hw_eq] at hJP
    rw [hW_eq] at hJP
    dsimp only [Lcoef, εval]
    linarith
  have hres := coherent_rowsign_of_one_le Finset.univ S_r hJ_pm (fun r s => (z s).vec r) hw_J
    hL1 hε0 hA_bound
  simp_rw [hA_quad] at hres
  dsimp only [Lcoef, εval] at hres
  push_cast at hres
  have heq_coef : 2 * ((192 / cs.lam + 624 * K + 72504 + 192 * ((q : ℝ) + 2)) * HP.b) =
      (384 / cs.lam + 1248 * K + 145776 + 384 * (q : ℝ)) * HP.b := by ring
  rw [heq_coef] at hres
  exact hres

end CoherentCounts

end

end Indefinite.LApp
