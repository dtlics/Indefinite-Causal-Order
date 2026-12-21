import Indefinite.LAppCoherent
import Indefinite.LAppCalibration

/-!
# Coherent bound on `∑_s 2 J_s(R) χ_s` (`LAppSumChi`, `[H18]`, `eq:sumchi`)

Tier C module `LAppSumChi` (claim `[H18]` of the high range, Lemma 10).  Consumers (`LAppMarkW`)
import this file directly (and receive `LAppCoherent` and `LAppCalibration` transitively).

**Paper.**  Appendix E (`sections/sampling.tex`), subsection `app:mark` ("Transfer from a mark to
an ordinary call", lines 264–275), eq. `(sumchi)`:
* "For these ordinary unsampled positions we will use `‖∑_s 2 J_s(R) χ_s‖₂ ≲ b`.
  Apply `eq:rowsign` with `J_s⁺` as the positive bound.  Its expectation on `χ_s` is at most that
  on the original history.  Cancel the operations after `s`.  Pulling the effect on `u_s, R` and
  earlier registers back through `s` gives an operator diagonal in the input path and independent
  of `h` on path `0`.  Thus inserting the path projector and `Z_h` cannot increase the expectation.
  Use `eq:counts`."
* Also Appendix B (`sections/force.tex`, `sec:follow`, lines 289–295): `χ_s` inserts `Π_0 Z_h` just
  before call `s` at `A` in `v_first`.

**Plan.**  Tier C outline Part 5.8 (row `LAppSumChi`: imports `LAppCoherent`,
`LAppCalibration`; consumer `LAppMarkW`); lower-bound appendix outline claim `[H18]` (Part 1.D and
Part 2.D steps (1)–(3)) and §5.4 entry `LAppSumChi` (`sum_chi_le`).

## Names (plan → Lean)

| plan / paper | here |
|---|---|
| `Π_0 Z_h` | `chiDataOp`, `chiInsOp` |
| `χ_s` (sample-projected, as `CoherentSummand`) | `chiSummand`, `chiSample` |
| `[H18]` (2) cancel after `s` | `sum_fiber_JPlus_preIns_eq` |
| `[H18]` (2) pullback `⟨J_s⁺⟩_{χ_s} ≤ ⟨J_s⁺⟩_{v(s)}` | `pullback_JPlus_chi_le`, `sum_JPlus_chi_le_rec` |
| `[H18]` (1)–(3), `eq:sumchi` | `sum_chi_sq_le_of_K`, `sum_chi_sq_le`, `sum_chi_le`, `sum_chi_le_countLE` |

## Conventions

* **No `LCSlope`/`LCWeights` import:** following `LAppCounts` and `LAppCoherent`, all statements
  take an arbitrary lawful register layout `ℛ := TC.Regs.cfg oL rL hoL hrL` (so `LC.outRegs P S`
  plugs in definitionally in `LAppMarkW`) and an arbitrary unit input `ψ : In × R → ℂ` (so
  `LC.basisInput S false` plugs in directly).
* **`chiSample` matches `LCWeights.WeightData.chiVec`:** for `VA = LC.boxA2 S p 0 0 0 θ`,
  `VB = LC.boxB2 S θ`, `ψ = LC.basisInput S false`, `preInsSlotOps P R VA VB s (chiInsOp P S)`
  agrees with `LC.insOps` of the single insertion `slotOp s * liftData (S.pathProj .zero * S.Zh)`
  at `s`, so `chiSample … s r = devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ W.chiVec s θ`.
* **Mask parameter:** `sum_chi_sq_le_of_K`, `sum_chi_sq_le`, and `sum_chi_le` accept any slot mask
  `mask : Fin P.L → Bool` supported on `A`-slots (`∀ s, mask s = true → P.pattern s = false`);
  `sum_chi_le_countLE` specializes to all `A`-slots under `P.CountLE HP.m HP.ℓ`.
* **Small-`λ` threshold:** `sum_chi_sq_le_of_K` leaves the good-sample parameter `K ≥ 40` free
  (with `K * cs.lam ≤ 1 / 4`); `sum_chi_sq_le` and `sum_chi_le` fix `K = 192` under
  `cs.lam ≤ 1 / 768` so that `exp(-6 b) ≤ 1 / (64 b^6)` absorbs `I.card² ≤ 4 m² ≤ 4 b^6` without
  any `n₀` hypothesis, giving the constant `1275 / cs.lam`.
* All statements hold at edge cases `k = 0`, `P.L = 0`, `D = 0`, `mask = fun _ => false`, `p = 0`,
  `p = 1`, and partial lenses `rL`.

## Consumers

* `LAppMarkW` (`[H19]`): `chiDataOp`, `chiInsOp`, `chiSample`, `ordSideOp_mulVec_chiSample_eq`,
  `sum_JPlus_chi_le_rec`, `sum_chi_sq_le`, `sum_chi_le`, `sum_chi_le_countLE`.

## Proof routes

* `norm_chiDataOp_le`, `norm_chiInsOp_le`: `chiDataOp` is Hermitian with square `S.pathProj .zero`,
  which is a Hermitian idempotent (`≤ 1`); apply `TC.norm_le_of_sum_norm_sq_le` (as in
  `LAppCoherent.norm_ordSideOp_le`), and similarly `chiInsOpᴴ * chiInsOp = S.pathProj .zero ⊗ₖ 1 ≤ 1`.
* `ordSideOp_mulVec_chiSample_eq`: same argument as `LAppCounts.ordSideOp_mulVec_recFinal_eq`
  (`chiInsOp` acts as `1` on `R × Env`, so slot `s` still writes only side `P.pattern s`).
* `sum_fiber_JPlus_preIns_eq`: for `r` in the fiber, `JiPlus` equals its value at `r₀` by
  `JiPlus_dependsBefore`, and `r s = none` gives `ordPairOp (P.pattern s) 1 * regKraus des none =
  (√2)⁻¹ • ordPairOp (P.pattern s) 1` (`regKraus_none`), yielding the factor `2⁻¹`.  Commute
  `envRegOp j (regKraus des (r j))` for `j > s` past `postOp`, `midOp`, `o_run`, and `JiPlus_run`
  (`envRegOp_commute`, `kron_one_mul_envRegOp`, `commute_Ji_envRegOp_of_ne`), sum from `P.L - 1`
  down to `s + 1` using `regKraus_complete`, and cancel `postOp`, `midOp`, and `slotOp j` (`j > s`)
  backwards using `P.post_iso`, `P.mid_unitary`, `slotOp_adj_mul`, and `devHistory_blank`.
* `pullback_JPlus_chi_le`: let `P_s := blankProj s * (S_sᴴ * M * S_s) * blankProj s`.  `M` is PSD
  (`sampleJPlus_posSemidef` and `o_run` Hermitian), so `P_s` is PSD.  Compute entries of `P_s`
  using `LC.slotOp_apply`, `LC.boxA2_tau_zero`, `LC.branchA2`, and `LC.flipWire`: only ordinary
  branches survive `o_run`; the outward piece sends `.zero → .one` and the return piece sends
  `.one → .zero`, both shifting the qubit `h ↦ h + f` with `f` preserved by `M`, and `unusedLvl`
  is annihilated.  Hence `P_s ω₁ ω₂ = 0` unless `ω₁, ω₂` lie on the same path `x ∈ {.zero, .one}`
  and the same qubit `h`, so `Q = chiDataOp S ⊗ₖ 1` commutes with `P_s`.  Since `Qᴴ = Q` and
  `Q² ≤ 1`, `P_s - Qᴴ * P_s * Q = (1 - Q²) * P_s * (1 - Q²) ≥ 0`.
* `sum_JPlus_chi_le_rec`: swap `∑ r, ∑ s` to `∑ s, ∑ r`, partition `{r | r s = none}` by the
  prefix `r_{<s}`, apply `sum_fiber_JPlus_preIns_eq` with `C = chiInsOp P S` and `C = 1`, and
  apply `pullback_JPlus_chi_le` to each fiber.
* `sum_chi_sq_le_of_K`: combine `coherent_rowsign_J` (with `z s = chiSummand … s`, `q = 0`,
  `Y = .ref`), `sum_JPlus_chi_le_rec`, and `coherent_counts_JPlus` (single plain summand
  `CoherentSummand.ofPlain`, `W = 1`, total norm `1` by `devMass_sum`), then multiply by `4`.
* `sum_chi_sq_le`: instantiate `sum_chi_sq_le_of_K` at `K = 192` (`192 * cs.lam ≤ 1/4`), bound
  `A_192 ≤ 900 / cs.lam`, `B_192 ≤ 450 / cs.lam`, `I.card² ≤ 4 m² ≤ 4 b^6` (`HP.m_le_b_cube`), and
  `exp(-6 b) ≤ (64 b^6)⁻¹` (`Real.sum_le_exp_of_nonneg` at degree `6`).
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### The `χ_s` insertion operator and sample-projected `χ_s` history -/

section ChiDefs

variable {k D : ℕ}

/-- The data-space insertion `Π_0 Z_h` defining `χ_s` (`force.tex`, `LCWeights.chiVec`). -/
def chiDataOp (S : TC.Sectors k D) : CMatrix (Fin D) :=
  S.pathProj .zero * S.Zh

theorem chiDataOp_isHermitian (S : TC.Sectors k D) : (chiDataOp S).IsHermitian := by
  show (S.pathProj .zero * S.Zh)ᴴ = S.pathProj .zero * S.Zh
  rw [Matrix.conjTranspose_mul, S.conjTranspose_Zh, S.conjTranspose_pathProj,
    (S.commute_Zh_pathProj .zero).eq]

theorem chiDataOp_mul_self (S : TC.Sectors k D) :
    chiDataOp S * chiDataOp S = S.pathProj .zero := by
  calc S.pathProj .zero * S.Zh * (S.pathProj .zero * S.Zh)
      = S.pathProj .zero * (S.Zh * S.pathProj .zero) * S.Zh := by simp only [Matrix.mul_assoc]
    _ = S.pathProj .zero * (S.pathProj .zero * S.Zh) * S.Zh := by
        rw [(S.commute_Zh_pathProj .zero).eq]
    _ = (S.pathProj .zero * S.pathProj .zero) * (S.Zh * S.Zh) := by simp only [Matrix.mul_assoc]
    _ = S.pathProj .zero := by simp

/-- `‖Π_0 Z_h‖ ≤ 1` (`(Π_0 Z_h)ᴴ (Π_0 Z_h) = Π_0 ≤ 1`). -/
theorem norm_chiDataOp_le (S : TC.Sectors k D) : ‖chiDataOp S‖ ≤ 1 := by
  refine TC.norm_le_of_sum_norm_sq_le zero_le_one fun v => ?_
  have hH := (chiDataOp_isHermitian S).eq
  have hsq := chiDataOp_mul_self S
  have hle : S.pathProj .zero ≤ (1 : CMatrix (Fin D)) := by
    rw [Matrix.le_iff]
    have hsub : (1 - S.pathProj .zero)ᴴ * (1 - S.pathProj .zero) = 1 - S.pathProj .zero := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, S.conjTranspose_pathProj,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        S.pathProj_mul_pathProj_self, sub_self, sub_zero]
    rw [← hsub]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hq := TC.re_dotProduct_mulVec_le_of_le (c := 1) (by simpa using hle) v
  rw [TC.sum_norm_sq_mulVec_eq, hH, hsq]
  simpa using hq

variable {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]

/-- The contraction `(Π_0 Z_h) ⊗ 1_Mem` on `Fin D × P.Mem` inserted before slot `s` to form
`χ_s` via `CoherentSummand.ofPreIns`. -/
def chiInsOp (P : TC.Protocol D In Out) (S : TC.Sectors k D) : CMatrix (Fin D × P.Mem) :=
  chiDataOp S ⊗ₖ (1 : CMatrix P.Mem)

theorem chiInsOp_isHermitian (P : TC.Protocol D In Out) (S : TC.Sectors k D) :
    (chiInsOp P S).IsHermitian := by
  show (chiDataOp S ⊗ₖ (1 : CMatrix P.Mem))ᴴ = chiDataOp S ⊗ₖ (1 : CMatrix P.Mem)
  rw [Matrix.conjTranspose_kronecker, (chiDataOp_isHermitian S).eq, Matrix.conjTranspose_one]

theorem chiInsOp_mul_self (P : TC.Protocol D In Out) (S : TC.Sectors k D) :
    chiInsOp P S * chiInsOp P S = S.pathProj .zero ⊗ₖ (1 : CMatrix P.Mem) := by
  rw [chiInsOp, ← Matrix.mul_kronecker_mul, chiDataOp_mul_self, Matrix.mul_one]

theorem norm_chiInsOp_le (P : TC.Protocol D In Out) (S : TC.Sectors k D) :
    ‖chiInsOp P S‖ ≤ 1 :=
  (TC.norm_kronecker_one_le (chiDataOp S)).trans (norm_chiDataOp_le S)

variable (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
  (S : TC.Sectors k D) (des : Design (TC.Dat k))

/-- The sample-projected vector `Π_r 𝒲 χ_s` (matches
`devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ W.chiVec s θ` when
`VA = LC.boxA2 S p 0 0 0 θ`, `VB = LC.boxB2 S θ`, `ψ = LC.basisInput S false`). -/
def chiSample (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (ψ : In × R → ℂ)
    (s : Fin P.L) (r : SampleSeq P.L des) :
    LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  devOut P R (sampleDevice P.L des) r *ᵥ
    LC.finalWith P (preInsSlotOps P R VA VB s (chiInsOp P S)) ψ

/-- `χ_s` packaged as a `CoherentSummand P R des` (`badSlots = ∅`, `normBound = 1`). -/
def chiSummand (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (s : Fin P.L) :
    CoherentSummand P R des :=
  CoherentSummand.ofPreIns P R des VA VB hA hB ψ hψ s (chiInsOp P S) (norm_chiInsOp_le P S)

@[simp] theorem chiSummand_badSlots (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (s : Fin P.L) :
    (chiSummand P R S des VA VB hA hB ψ hψ s).badSlots = ∅ :=
  rfl

@[simp] theorem chiSummand_normBound (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (s : Fin P.L) :
    (chiSummand P R S des VA VB hA hB ψ hψ s).normBound = 1 :=
  rfl

theorem chiSummand_vec (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (s : Fin P.L) (r : SampleSeq P.L des) :
    (chiSummand P R S des VA VB hA hB ψ hψ s).vec r = chiSample P R S des VA VB ψ s r :=
  CoherentSummand.ofPreIns_vec P R des VA VB hA hB ψ hψ s (chiInsOp P S) (norm_chiInsOp_le P S) r

namespace LAppSumChiAux

section OrdHelpers

variable {k : ℕ}

private theorem ordPart_eq_some_inj {c₁ c₂ : Option (LC.Lab2 k ⊕ LC.Lab2 k)}
    {t : Bool × Fin 2 × TC.Dat k × TC.Dat k}
    (h₁ : ordPart c₁ = some t) (h₂ : ordPart c₂ = some t) : c₁ = c₂ := by
  cases c₁ with
  | none => simp [ordPart] at h₁
  | some l₁ =>
    cases c₂ with
    | none => simp [ordPart] at h₂
    | some l₂ =>
      cases l₁ <;> cases l₂ <;> rename_i a₁ a₂ <;> cases a₁ <;> cases a₂ <;>
        simp [ordPart] at h₁ h₂
      · rw [← h₂] at h₁; simp only [Prod.mk.injEq, true_and] at h₁
        rcases h₁ with ⟨rfl, rfl, rfl⟩; rfl
      · rw [← h₂] at h₁; simp only [Prod.mk.injEq, Bool.false_eq_true, false_and] at h₁
      · rw [← h₂] at h₁; simp only [Prod.mk.injEq, Bool.true_eq_false, false_and] at h₁
      · rw [← h₂] at h₁; simp only [Prod.mk.injEq, true_and] at h₁
        rcases h₁ with ⟨rfl, rfl, rfl⟩; rfl

private def isOrdSide (b : Bool) (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) : Bool :=
  match ordPart c with
  | some (s, _, _, _) => s == b
  | none => false

private theorem isOrdSide_eq_true_iff (b : Bool) (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) :
    isOrdSide b c = true ↔ ∃ f u v, ordPart c = some (b, f, u, v) := by
  unfold isOrdSide
  cases hc : ordPart c with
  | none => simp
  | some p =>
    rcases p with ⟨s, f, u, v⟩
    simp only [beq_iff_eq, Option.some.injEq, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨f, u, v, h, rfl, rfl, rfl⟩
    · rintro ⟨_, _, _, h, _, _, _⟩; exact h

private theorem ordPairOp_one_apply (b : Bool) (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) :
    ordPairOp b (1 : CMatrix (TC.Dat k × TC.Dat k)) c' c =
      if c' = c ∧ isOrdSide b c = true then 1 else 0 := by
  rw [ordPairOp_apply]
  cases hc' : ordPart c' with
  | none =>
    have hns : isOrdSide b c = false ∨ c' ≠ c := by
      cases hc : ordPart c with
      | none => exact Or.inl (by simp [isOrdSide, hc])
      | some p =>
        exact Or.inr (fun heq => by subst heq; rw [hc'] at hc; cases hc)
    cases hns with
    | inl h => simp [h]
    | inr h => simp [h]
  | some p' =>
    cases hc : ordPart c with
    | none => simp [isOrdSide, hc]
    | some p =>
      rcases p' with ⟨s', f', u', v'⟩
      rcases p with ⟨s, f, u, v⟩
      dsimp only
      by_cases h1 : s' = b ∧ s = b ∧ f' = f
      · rw [if_pos h1, Matrix.one_apply]
        simp only [Prod.mk.injEq]
        by_cases huv : u' = u ∧ v' = v
        · have heq : c' = c := by
            apply ordPart_eq_some_inj hc'
            rw [hc, h1.1, h1.2.1, h1.2.2, huv.1, huv.2]
          have hside : isOrdSide b c = true := by simp [isOrdSide, hc, h1.2.1]
          rw [if_pos huv, if_pos ⟨heq, hside⟩]
        · have hne : c' ≠ c := by
            intro heq
            subst heq
            rw [hc'] at hc
            simp only [Option.some.injEq, Prod.mk.injEq] at hc
            exact huv ⟨hc.2.2.1, hc.2.2.2⟩
          rw [if_neg huv, if_neg (fun h => hne h.1)]
      · rw [if_neg h1]
        symm
        rw [if_neg]
        rintro ⟨rfl, hside⟩
        rw [isOrdSide_eq_true_iff] at hside
        rcases hside with ⟨f₀, u₀, v₀, h₀⟩
        rw [hc'] at hc h₀
        simp only [Option.some.injEq, Prod.mk.injEq] at hc h₀
        exact h1 ⟨h₀.1, hc.1.symm.trans h₀.1, hc.2.1⟩

private theorem ordProj_apply (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) :
    ordProj k c' c = if c' = c ∧ (ordPart c).isSome then 1 else 0 := by
  rw [ordProj, Matrix.diagonal_apply]
  by_cases h : c' = c
  · subst h; simp
  · simp [h]

private theorem ordPart_of_regKraus_ne_zero (des : Design (TC.Dat k)) (x : SampleRec des)
    {c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)} {b' : Bool} {f' : Fin 2} {u' v' : TC.Dat k}
    (h : regKraus des x c' c ≠ 0) (hc' : ordPart c' = some (b', f', u', v')) :
    ∃ f u v, ordPart c = some (b', f, u, v) := by
  cases x with
  | none =>
    simp only [regKraus, Matrix.diagonal_apply] at h
    by_cases heq : c' = c
    · subst heq; exact ⟨f', u', v', hc'⟩
    · simp [heq] at h
  | some p =>
    simp only [regKraus, Matrix.of_apply, hc'] at h
    cases hc : ordPart c with
    | none => simp [hc] at h
    | some q =>
      rcases q with ⟨b, f, u, v⟩
      simp only [hc] at h
      by_cases hb : b' = b ∧ f' = f
      · exact ⟨f, u, v, by rw [← hb.1]⟩
      · simp [hb] at h

private theorem envRegOp_ordPairOp_one_mulVec_apply {X R : Type}
    [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] {L : ℕ}
    (s : Fin L) (b : Bool) (v : TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ)
    (ω : TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k)) :
    (envRegOp s (ordPairOp b 1) *ᵥ v) ω =
      if isOrdSide b (ω.2.2 s) = true then v ω else 0 := by
  simp only [Matrix.mulVec, dotProduct, envRegOp_apply, ordPairOp_one_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ω]
    · simp [h]
    · intro ω' _ hne
      by_cases hcond : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1 ∧
          Function.update ω.2.2 s none = Function.update ω'.2.2 s none
      · rw [if_pos hcond]
        have hsn : ω.2.2 s ≠ ω'.2.2 s := by
          intro hseq
          apply hne
          refine Prod.ext hcond.1.symm (Prod.ext hcond.2.1.symm ?_)
          funext j
          by_cases hj : j = s
          · subst hj; exact hseq.symm
          · have := congrFun hcond.2.2 j
            simp [Function.update_of_ne hj] at this
            exact this.symm
        simp [hsn]
      · simp [hcond]
    · intro hw; exact (hw (Finset.mem_univ ω)).elim
  · refine Finset.sum_eq_zero fun ω' _ => ?_
    split_ifs with hcond h1
    · exfalso; rw [h1.1] at h; exact h h1.2
    · simp
    · simp

private theorem envRegOp_ordProj_mulVec_apply {X R : Type}
    [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] {L : ℕ}
    (s : Fin L) (v : TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ)
    (ω : TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k)) :
    (envRegOp s (ordProj k) *ᵥ v) ω =
      if (ordPart (ω.2.2 s)).isSome then v ω else 0 := by
  simp only [Matrix.mulVec, dotProduct, envRegOp_apply, ordProj_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ω]
    · simp [h]
    · intro ω' _ hne
      by_cases hcond : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1 ∧
          Function.update ω.2.2 s none = Function.update ω'.2.2 s none
      · rw [if_pos hcond]
        have hsn : ω.2.2 s ≠ ω'.2.2 s := by
          intro hseq
          apply hne
          refine Prod.ext hcond.1.symm (Prod.ext hcond.2.1.symm ?_)
          funext j
          by_cases hj : j = s
          · subst hj; exact hseq.symm
          · have := congrFun hcond.2.2 j
            simp [Function.update_of_ne hj] at this
            exact this.symm
        simp [hsn]
      · simp [hcond]
    · intro hw; exact (hw (Finset.mem_univ ω)).elim
  · refine Finset.sum_eq_zero fun ω' _ => ?_
    split_ifs with hcond h1
    · exfalso; rw [h1.1] at h; exact h h1.2
    · simp
    · simp

private theorem envRegOp_ordPairOp_mulVec_eq_ordProj {X R : Type}
    [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] {L : ℕ}
    (s : Fin L) (b : Bool) {v : TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ}
    (hv : ∀ ω, (∃ f u w, ordPart (ω.2.2 s) = some (!b, f, u, w)) → v ω = 0) :
    envRegOp s (ordPairOp b 1) *ᵥ v = envRegOp s (ordProj k) *ᵥ v := by
  funext ω
  rw [envRegOp_ordPairOp_one_mulVec_apply, envRegOp_ordProj_mulVec_apply]
  cases hc : ordPart (ω.2.2 s) with
  | none => simp [isOrdSide, hc]
  | some p =>
    rcases p with ⟨b', f, u, w⟩
    by_cases hb : b' = b
    · subst hb; simp [isOrdSide, hc]
    · have hnb : b' = !b := by cases b <;> cases b' <;> simp_all
      subst hnb
      simp [isOrdSide, hc, hv ω ⟨f, u, w, hc⟩]

private theorem devOut_apply {D : ℕ} {In Out R : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    [Fintype R] [DecidableEq R]
    (P : TC.Protocol D In Out) (des : Design (TC.Dat k)) (r : SampleSeq P.L des)
    (ω' ω : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :
    devOut P R (sampleDevice P.L des) r ω' ω =
      if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 then
        ∏ j, regKraus des (r j) (ω'.2.2 j) (ω.2.2 j)
      else 0 :=
  rfl

private theorem slotOp_wrong_side_zero {D : ℕ} {In Out R : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    [Fintype R] [DecidableEq R]
    (P : TC.Protocol D In Out) (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (s : Fin P.L) (v : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k))
    (hω : ∃ f u w, ordPart (ω.2.2 s) = some (!P.pattern s, f, u, w)) :
    (LC.slotOp P R VA VB s *ᵥ v) ω = 0 := by
  obtain ⟨⟨x, m⟩, r, κ⟩ := ω
  rw [LC.slotOp_mulVec_apply]
  rcases hω with ⟨f, u, w, hκ⟩
  cases hks : κ s with
  | none => simp [hks, ordPart] at hκ
  | some l =>
    simp only [Option.elim_some]
    cases hl : l with
    | inl a =>
      cases a <;> cases hpat : P.pattern s <;>
        simp [hks, hl, hpat, ordPart, TC.Protocol.slotKraus] at hκ ⊢
    | inr a =>
      cases a <;> cases hpat : P.pattern s <;>
        simp [hks, hl, hpat, ordPart, TC.Protocol.slotKraus] at hκ ⊢

private theorem finalWith_preIns_wrong_side_zero {D : ℕ} {In Out R : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    [Fintype R] [DecidableEq R]
    (P : TC.Protocol D In Out) (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (ψ : In × R → ℂ) (s : Fin P.L) (C : CMatrix (Fin D × P.Mem))
    (ω : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k))
    (hω : ∃ f u w, ordPart (ω.2.2 s) = some (!P.pattern s, f, u, w)) :
    LC.finalWith P (preInsSlotOps P R VA VB s C) ψ ω = 0 := by
  have hhist : ∀ t, (s : ℕ) < t → ∀ ω₀ : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
      (∃ f u w, ordPart (ω₀.2.2 s) = some (!P.pattern s, f, u, w)) →
      LC.historyWith P (preInsSlotOps P R VA VB s C) ψ t ω₀ = 0 := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      intro ω₀ hω₀
      by_cases hlt : t < P.L
      · obtain ⟨x, r, κ⟩ := ω₀
        rw [LC.historyWith_succ P _ ψ hlt, LC.midOp_mulVec_apply]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hts : (⟨t, hlt⟩ : Fin P.L) = s
        · rw [hts, preInsSlotOps, if_pos rfl, ← Matrix.mulVec_mulVec,
            slotOp_wrong_side_zero P VA VB s _ (y, r, κ) hω₀, mul_zero]
        · have hs_lt_t : (s : ℕ) < t := by
            have hne : t ≠ (s : ℕ) := fun h => hts (Fin.ext h)
            omega
          rw [preInsSlotOps, if_neg hts, LC.slotOp_mulVec_apply]
          cases κ ⟨t, hlt⟩ with
          | none => simp
          | some l =>
            simp only [Option.elim_some]
            have hsum : ∑ y', P.slotKraus (TC.krausOf VA) (TC.krausOf VB) ⟨t, hlt⟩ l y.1 y' *
                LC.historyWith P (preInsSlotOps P R VA VB s C) ψ t
                  ((y', y.2), r, Function.update κ ⟨t, hlt⟩ none) = 0 :=
              Finset.sum_eq_zero fun y' _ => by
                have hω' : ∃ f u w,
                    ordPart (Function.update κ ⟨t, hlt⟩ none s) =
                      some (!P.pattern s, f, u, w) := by
                  rw [Function.update_of_ne (Ne.symm hts)]
                  exact hω₀
                rw [ih hs_lt_t _ hω', mul_zero]
            rw [hsum, mul_zero]
      · rw [LC.historyWith_succ_of_le P _ ψ (not_lt.mp hlt)]
        exact ih (by omega) ω₀ hω₀
  obtain ⟨o, r, κ⟩ := ω
  rw [LC.finalWith_def, LC.postOp_mulVec_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [hhist P.L s.isLt (y, r, κ) hω, mul_zero]

private theorem devOut_wrong_side_zero {D : ℕ} {In Out R : Type}
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    [Fintype R] [DecidableEq R]
    (P : TC.Protocol D In Out) (des : Design (TC.Dat k)) (r : SampleSeq P.L des)
    (s : Fin P.L) (b : Bool) {u : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hu : ∀ ω, (∃ f u₀ w, ordPart (ω.2.2 s) = some (b, f, u₀, w)) → u ω = 0)
    (ω' : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k))
    (hω' : ∃ f u₀ w, ordPart (ω'.2.2 s) = some (b, f, u₀, w)) :
    (devOut P R (sampleDevice P.L des) r *ᵥ u) ω' = 0 := by
  simp only [Matrix.mulVec, dotProduct, devOut_apply]
  refine Finset.sum_eq_zero fun ω _ => ?_
  split_ifs with h
  · by_cases hk : regKraus des (r s) (ω'.2.2 s) (ω.2.2 s) = 0
    · have hprod : ∏ j, regKraus des (r j) (ω'.2.2 j) (ω.2.2 j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s) hk
      rw [hprod, zero_mul]
    · rcases hω' with ⟨f', u', w', hord'⟩
      rw [hu ω (ordPart_of_regKraus_ne_zero des (r s) hk hord'), mul_zero]
  · simp

end OrdHelpers

/-! #### Prefix device operator and commutation helpers for `sum_fiber_JPlus_preIns_eq` -/

section FiberHelpers

variable {k D : ℕ} {In Out R : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  [Fintype R] [DecidableEq R]

private def envPrefixOp (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k)) (r : SampleSeq P.L des) :
    ℕ → CMatrix (LC.Omega P R (LC.Lab2 k) (LC.Lab2 k))
  | 0 => 1
  | t + 1 =>
    if ht : t < P.L then
      envRegOp (X := Fin D × P.Mem) (R := R) ⟨t, ht⟩ (regKraus des (r ⟨t, ht⟩)) *
        envPrefixOp P R des r t
    else envPrefixOp P R des r t

private theorem envPrefixOp_apply (P : TC.Protocol D In Out) (des : Design (TC.Dat k))
    (r : SampleSeq P.L des) (t : ℕ) (ω' ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)) :
    envPrefixOp P R des r t ω' ω =
      if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ (∀ j : Fin P.L, t ≤ (j : ℕ) → ω'.2.2 j = ω.2.2 j) then
        ∏ j ∈ Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < t),
          regKraus des (r j) (ω'.2.2 j) (ω.2.2 j)
      else 0 := by
  induction t generalizing ω' ω with
  | zero =>
    simp only [envPrefixOp, Matrix.one_apply, Nat.zero_le, forall_true_left,
      Nat.not_lt_zero, Finset.filter_false, Finset.prod_empty]
    by_cases h : ω' = ω
    · subst h; simp
    · rw [if_neg h, if_neg]
      rintro ⟨h1, h2, h3⟩
      exact h (Prod.ext h1 (Prod.ext h2 (funext h3)))
  | succ t ih =>
    by_cases ht : t < P.L
    · rw [envPrefixOp, dif_pos ht, Matrix.mul_apply]
      have hfilt : Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < t + 1) =
          insert ⟨t, ht⟩ (Finset.univ.filter fun j : Fin P.L => (j : ℕ) < t) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨t, ht⟩ : Fin P.L) ∉ Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < t) := by
        simp
      rw [hfilt, Finset.prod_insert hnotmem]
      let ω₀ : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) :=
        (ω'.1, ω'.2.1, Function.update ω'.2.2 ⟨t, ht⟩ (ω.2.2 ⟨t, ht⟩))
      rw [Finset.sum_eq_single ω₀]
      · simp only [envRegOp_apply, ih, ω₀, Function.update_self]
        have hupd : Function.update (Function.update ω'.2.2 ⟨t, ht⟩ (ω.2.2 ⟨t, ht⟩)) ⟨t, ht⟩ none =
            Function.update ω'.2.2 ⟨t, ht⟩ none := Function.update_idem _ _ _
        by_cases hcond : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
            (∀ j : Fin P.L, t + 1 ≤ (j : ℕ) → ω'.2.2 j = ω.2.2 j)
        · rw [if_pos hcond]
          have h1 : ω'.1 = ω'.1 ∧ ω'.2.1 = ω'.2.1 ∧
              Function.update ω'.2.2 ⟨t, ht⟩ none =
                Function.update (Function.update ω'.2.2 ⟨t, ht⟩ (ω.2.2 ⟨t, ht⟩)) ⟨t, ht⟩ none :=
            ⟨rfl, rfl, hupd.symm⟩
          have h2 : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
              (∀ j : Fin P.L, t ≤ (j : ℕ) →
                Function.update ω'.2.2 ⟨t, ht⟩ (ω.2.2 ⟨t, ht⟩) j = ω.2.2 j) := by
            refine ⟨hcond.1, hcond.2.1, fun j hj => ?_⟩
            by_cases hjt : j = ⟨t, ht⟩
            · subst hjt; simp
            · rw [Function.update_of_ne hjt]
              have hne : (j : ℕ) ≠ t := fun h => hjt (Fin.ext h)
              exact hcond.2.2 j (by omega)
          rw [if_pos h2]
          simp only [h1, and_self, ↓reduceIte]
          refine congrArg
            (regKraus des (r ⟨t, ht⟩) (ω'.2.2 ⟨t, ht⟩) (ω.2.2 ⟨t, ht⟩) * ·)
            (Finset.prod_congr rfl fun j hj => ?_)
          have hne : j ≠ ⟨t, ht⟩ := by
            intro h; have := (Finset.mem_filter.mp hj).2; simp [h] at this
          rw [Function.update_of_ne hne]
        · rw [if_neg hcond]
          by_cases h2 : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
              (∀ j : Fin P.L, t ≤ (j : ℕ) →
                Function.update ω'.2.2 ⟨t, ht⟩ (ω.2.2 ⟨t, ht⟩) j = ω.2.2 j)
          · exfalso; apply hcond
            refine ⟨h2.1, h2.2.1, fun j hj => ?_⟩
            have hne : j ≠ ⟨t, ht⟩ := by intro h; simp [h] at hj
            have := h2.2.2 j (by omega)
            rwa [Function.update_of_ne hne] at this
          · rw [if_neg h2, mul_zero]
      · intro ω'' _ hne
        simp only [envRegOp_apply, ih]
        split_ifs with h1 h2
        · exfalso; apply hne
          refine Prod.ext h1.1.symm (Prod.ext h1.2.1.symm ?_)
          funext j
          by_cases hjt : j = ⟨t, ht⟩
          · subst hjt; simpa [ω₀] using h2.2.2 ⟨t, ht⟩ le_rfl
          · have := congrFun h1.2.2 j
            simp [Function.update_of_ne hjt] at this
            simpa [ω₀, Function.update_of_ne hjt] using this.symm
        · simp
        · simp
        · simp
      · intro h; exact (h (Finset.mem_univ ω₀)).elim
    · rw [envPrefixOp, dif_neg ht, ih]
      have hfilt : Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < t + 1) =
          Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < t) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have htail : (∀ j : Fin P.L, t + 1 ≤ (j : ℕ) → ω'.2.2 j = ω.2.2 j) ↔
          (∀ j : Fin P.L, t ≤ (j : ℕ) → ω'.2.2 j = ω.2.2 j) := by
        constructor <;> intro h j hj <;> omega
      simp only [hfilt, htail]

private theorem envPrefixOp_comm_midOp (P : TC.Protocol D In Out) (des : Design (TC.Dat k))
    (r : SampleSeq P.L des) (t : ℕ) (j : Fin P.L) :
    Commute (envPrefixOp P R des r t) (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j) := by
  induction t with
  | zero => exact Commute.one_left _
  | succ t ih =>
    by_cases ht : t < P.L
    · rw [envPrefixOp, dif_pos ht]
      exact (envRegOp_commute_midOp P R ⟨t, ht⟩ j _).mul_left ih
    · rw [envPrefixOp, dif_neg ht]; exact ih

private theorem envPrefixOp_comm_slotOp (P : TC.Protocol D In Out) (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (r : SampleSeq P.L des)
    {t : ℕ} {j : Fin P.L} (htj : t ≤ (j : ℕ)) :
    Commute (envPrefixOp P R des r t) (LC.slotOp P R VA VB j) := by
  induction t with
  | zero => exact Commute.one_left _
  | succ t ih =>
    by_cases ht : t < P.L
    · rw [envPrefixOp, dif_pos ht]
      have hne : (⟨t, ht⟩ : Fin P.L) ≠ j := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      exact (envRegOp_commute_slotOp P R VA VB hne _).mul_left (ih (by omega))
    · rw [envPrefixOp, dif_neg ht]; exact ih (by omega)

private theorem envPrefixOp_comm_kron_one (P : TC.Protocol D In Out) (des : Design (TC.Dat k))
    (r : SampleSeq P.L des) (t : ℕ) (C : CMatrix (Fin D × P.Mem)) :
    Commute (envPrefixOp P R des r t)
      (C ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) := by
  induction t with
  | zero => exact Commute.one_left _
  | succ t ih =>
    by_cases ht : t < P.L
    · rw [envPrefixOp, dif_pos ht]
      have h1 : Commute (envRegOp (X := Fin D × P.Mem) (R := R) ⟨t, ht⟩ (regKraus des (r ⟨t, ht⟩)))
          (C ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) :=
        (kron_one_mul_envRegOp C ⟨t, ht⟩ _).symm
      exact h1.mul_left ih
    · rw [envPrefixOp, dif_neg ht]; exact ih

private theorem postOp_mul_envPrefixOp (P : TC.Protocol D In Out) (des : Design (TC.Dat k))
    (r : SampleSeq P.L des) :
    LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) * envPrefixOp P R des r P.L =
      devOut P R (sampleDevice P.L des) r * LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) := by
  ext ⟨o, r₁, κ₁⟩ ⟨x, r₂, κ₂⟩
  have hL : ∀ y : Fin D × P.Mem,
      ∑ r' : R, ∑ κ' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) (o, r₁, κ₁) (y, r', κ') *
        envPrefixOp P R des r P.L (y, r', κ') (x, r₂, κ₂) =
      if y = x ∧ r₁ = r₂ then
        P.post o x * ∏ j : Fin P.L, regKraus des (r j) (κ₁ j) (κ₂ j)
      else 0 := by
    intro y
    rw [Finset.sum_eq_single r₁]
    · rw [Finset.sum_eq_single κ₁]
      · simp only [LC.postOp, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one,
          envPrefixOp_apply]
        have hfilt : Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < P.L) = Finset.univ :=
          Finset.filter_true_of_mem fun (j : Fin P.L) _ => j.isLt
        rw [hfilt]
        have htail : ∀ j : Fin P.L, P.L ≤ (j : ℕ) → κ₁ j = κ₂ j := fun j hj =>
          absurd j.isLt (not_lt.mpr hj)
        by_cases hy : y = x ∧ r₁ = r₂
        · rw [if_pos hy, if_pos ⟨hy.1, hy.2, htail⟩, hy.1]
        · rw [if_neg hy, if_neg (fun h => hy ⟨h.1, h.2.1⟩), mul_zero]
      · intro κ' _ hκ'
        simp [LC.postOp, Matrix.kroneckerMap_apply, Ne.symm hκ']
      · intro h; exact (h (Finset.mem_univ κ₁)).elim
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun κ' _ => by
        simp [LC.postOp, Matrix.kroneckerMap_apply, Ne.symm hr']
    · intro h; exact (h (Finset.mem_univ r₁)).elim
  have hR : ∀ o' : Out × P.Junk,
      ∑ r' : R, ∑ κ' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        devOut P R (sampleDevice P.L des) r (o, r₁, κ₁) (o', r', κ') *
        LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) (o', r', κ') (x, r₂, κ₂) =
      if o' = o ∧ r₁ = r₂ then
        (∏ j : Fin P.L, regKraus des (r j) (κ₁ j) (κ₂ j)) * P.post o x
      else 0 := by
    intro o'
    rw [Finset.sum_eq_single r₂]
    · rw [Finset.sum_eq_single κ₂]
      · simp only [devOut_apply, LC.postOp, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
          mul_one]
        by_cases ho : o' = o ∧ r₁ = r₂
        · rw [if_pos ho, if_pos ⟨ho.1.symm, ho.2⟩, ho.1]
        · rw [if_neg ho, if_neg (fun h => ho ⟨h.1.symm, h.2⟩), zero_mul]
      · intro κ' _ hκ'
        simp [LC.postOp, Matrix.kroneckerMap_apply, hκ']
      · intro h; exact (h (Finset.mem_univ κ₂)).elim
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun κ' _ => by
        simp [LC.postOp, Matrix.kroneckerMap_apply, hr']
    · intro h; exact (h (Finset.mem_univ r₂)).elim
  have hsumL :
      (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) * envPrefixOp P R des r P.L)
        (o, r₁, κ₁) (x, r₂, κ₂) =
      ∑ y : Fin D × P.Mem, ∑ r' : R, ∑ κ' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) (o, r₁, κ₁) (y, r', κ') *
        envPrefixOp P R des r P.L (y, r', κ') (x, r₂, κ₂) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type (f := fun p : (Fin D × P.Mem) × _ => _)]
    exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  have hsumR :
      (devOut P R (sampleDevice P.L des) r * LC.postOp P R (LC.Lab2 k) (LC.Lab2 k))
        (o, r₁, κ₁) (x, r₂, κ₂) =
      ∑ o' : Out × P.Junk, ∑ r' : R, ∑ κ' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        devOut P R (sampleDevice P.L des) r (o, r₁, κ₁) (o', r', κ') *
        LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) (o', r', κ') (x, r₂, κ₂) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type (f := fun p : (Out × P.Junk) × _ => _)]
    exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  rw [hsumL, hsumR]
  calc ∑ y : Fin D × P.Mem, ∑ r' : R, ∑ κ' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) (o, r₁, κ₁) (y, r', κ') *
          envPrefixOp P R des r P.L (y, r', κ') (x, r₂, κ₂)
      = ∑ y : Fin D × P.Mem,
          if y = x ∧ r₁ = r₂ then P.post o x * ∏ j : Fin P.L, regKraus des (r j) (κ₁ j) (κ₂ j)
          else 0 := Finset.sum_congr rfl fun y _ => hL y
    _ = ∑ o' : Out × P.Junk,
          if o' = o ∧ r₁ = r₂ then (∏ j : Fin P.L, regKraus des (r j) (κ₁ j) (κ₂ j)) * P.post o x
          else 0 := by
        rw [Finset.sum_eq_single x, Finset.sum_eq_single o]
        · by_cases hr : r₁ = r₂ <;> simp [hr, mul_comm]
        · intro o' _ ho'; simp [ho']
        · intro h; exact (h (Finset.mem_univ o)).elim
        · intro y _ hy; simp [hy]
        · intro h; exact (h (Finset.mem_univ x)).elim
    _ = ∑ o' : Out × P.Junk, ∑ r' : R, ∑ κ' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          devOut P R (sampleDevice P.L des) r (o, r₁, κ₁) (o', r', κ') *
          LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) (o', r', κ') (x, r₂, κ₂) :=
        Finset.sum_congr rfl fun o' _ => (hR o').symm

private theorem devOut_finalWith_preIns_eq (P : TC.Protocol D In Out) (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (ψ : In × R → ℂ)
    (s : Fin P.L) (C : CMatrix (Fin D × P.Mem)) (r : SampleSeq P.L des) :
    let ops := preInsSlotOps P R VA VB s C
    let dSlot j := envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des (r j)) * ops j
    devOut P R (sampleDevice P.L des) r *ᵥ LC.finalWith P ops ψ =
      LC.finalWith P dSlot ψ := by
  intro ops dSlot
  have hhist : ∀ t, envPrefixOp P R des r t *ᵥ LC.historyWith P ops ψ t =
      LC.historyWith P dSlot ψ t := by
    intro t
    induction t with
    | zero => simp [envPrefixOp]
    | succ t ih =>
      by_cases ht : t < P.L
      · rw [LC.historyWith_succ P ops ψ ht, LC.historyWith_succ P dSlot ψ ht, ← ih]
        have hcm : Commute (envPrefixOp P R des r t) (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩) :=
          envPrefixOp_comm_midOp P des r t ⟨t, ht⟩
        have hcs : Commute (envPrefixOp P R des r t) (ops ⟨t, ht⟩) := by
          dsimp only [ops, preInsSlotOps]
          split_ifs
          · exact (envPrefixOp_comm_slotOp P des VA VB r (t := t) (j := ⟨t, ht⟩) le_rfl).mul_right
              (envPrefixOp_comm_kron_one P des r t C)
          · exact envPrefixOp_comm_slotOp P des VA VB r (t := t) (j := ⟨t, ht⟩) le_rfl
        have hreg := envRegOp_commute_midOp P R ⟨t, ht⟩ ⟨t, ht⟩ (regKraus des (r ⟨t, ht⟩))
        rw [envPrefixOp, dif_pos ht]
        simp only [Matrix.mulVec_mulVec]
        congr 1
        calc envRegOp (X := Fin D × P.Mem) (R := R) ⟨t, ht⟩ (regKraus des (r ⟨t, ht⟩)) *
              envPrefixOp P R des r t *
              (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩ * ops ⟨t, ht⟩)
            = envRegOp ⟨t, ht⟩ (regKraus des (r ⟨t, ht⟩)) *
                ((envPrefixOp P R des r t * LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩) *
                  ops ⟨t, ht⟩) := by
              simp only [Matrix.mul_assoc]
          _ = envRegOp ⟨t, ht⟩ (regKraus des (r ⟨t, ht⟩)) *
                (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩ *
                  (envPrefixOp P R des r t * ops ⟨t, ht⟩)) := by
              rw [hcm.eq]; simp only [Matrix.mul_assoc]
          _ = (envRegOp ⟨t, ht⟩ (regKraus des (r ⟨t, ht⟩)) *
                LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩) *
                (ops ⟨t, ht⟩ * envPrefixOp P R des r t) := by
              rw [hcs.eq]; simp only [Matrix.mul_assoc]
          _ = LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩ *
                (dSlot ⟨t, ht⟩ * envPrefixOp P R des r t) := by
              rw [hreg.eq]; simp only [dSlot, Matrix.mul_assoc]
      · rw [LC.historyWith_succ_of_le P ops ψ (not_lt.mp ht),
          LC.historyWith_succ_of_le P dSlot ψ (not_lt.mp ht),
          envPrefixOp, dif_neg ht, ih]
  rw [LC.finalWith_def, LC.finalWith_def, Matrix.mulVec_mulVec, ← postOp_mul_envPrefixOp,
    ← Matrix.mulVec_mulVec, hhist P.L]

private theorem op2_eq_sum_op1 {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L : ℕ}
    (ℛ : TC.Regs Ω L k) {a b : TC.Addr L} (hab : a ≠ b)
    (B : CMatrix (TC.Dat k × TC.Dat k)) :
    ℛ.op2 a b B = ∑ p : TC.Dat k × TC.Dat k, ∑ q : TC.Dat k × TC.Dat k,
      B p q • (ℛ.op1 a (Matrix.single p.1 q.1 1) * ℛ.op1 b (Matrix.single p.2 q.2 1)) := by
  have hB : B = ∑ p : TC.Dat k × TC.Dat k, ∑ q : TC.Dat k × TC.Dat k,
      B p q • (Matrix.single p.1 q.1 (1 : ℂ) ⊗ₖ Matrix.single p.2 q.2 (1 : ℂ)) := by
    ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
    rw [Matrix.sum_apply, Finset.sum_eq_single (u₁, v₁)]
    · rw [Matrix.sum_apply, Finset.sum_eq_single (u₂, v₂)]
      · simp [Matrix.kroneckerMap_apply]
      · intro q _ hq
        simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, smul_eq_mul]
        split_ifs with h1 h2
        · exfalso; exact hq (Prod.ext h1.2 h2.2)
        · simp
        · simp
        · simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro p _ hp
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, smul_eq_mul]
      split_ifs with h1 h2
      · exfalso; exact hp (Prod.ext h1.1 h2.1)
      · simp
      · simp
      · simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  conv_lhs => rw [hB]
  simp_rw [ℛ.op2_sum, ℛ.op2_smul, ← ℛ.op1_mul_op1 hab]

omit [Fintype R] in
private theorem cfg_empty_op1_slotIn_eq_envRegOp
    (P : TC.Protocol D In Out)
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (s : Fin P.L) (A : CMatrix (TC.Dat k)) :
    (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        (TC.Lens.empty (α := Fin D × P.Mem)) rL TC.Lens.Lawful.empty hrL).op1 (.slotIn s) A =
      envRegOp (X := Fin D × P.Mem) (R := R) s
        (Matrix.of fun c' c =>
          ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.link c' c).elim
            0 fun uv => A uv.1 uv.2) := by
  ext ⟨x', r', κ'⟩ ⟨x, r, κ⟩
  rw [TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp), TC.Regs.refEnv_op1_slotIn, envRegOp_apply]
  by_cases hx : x' = x <;> by_cases hr : r' = r
  · subst hx; subst hr
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, true_and]
    rw [TC.Lens.op_apply]
    have hlink : (TC.slotInLens (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k) s).link κ' κ =
        if Function.update κ' s none = Function.update κ s none then
          (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.link (κ' s) (κ s)
        else none := by
      let ℓ := (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option
      change (TC.Lens.pi s ℓ).link κ' κ = _
      simp only [TC.Lens.link, TC.Lens.pi]
      cases h1 : ℓ.get (κ' s) with
      | none => simp
      | some v1 =>
        cases h2 : ℓ.get (κ s) with
        | none => simp
        | some v2 =>
          dsimp only
          by_cases hupd : Function.update κ' s none = Function.update κ s none
          · rw [if_pos hupd]
            have hiff : Function.update κ' s (ℓ.set (κ' s) v2) = κ ↔ ℓ.set (κ' s) v2 = κ s := by
              constructor
              · intro h; simpa using congrFun h s
              · intro h; funext i
                by_cases hi : i = s
                · subst hi; simp [h]
                · have := congrFun hupd i
                  simp [Function.update_of_ne hi] at this ⊢
                  exact this
            by_cases hset : ℓ.set (κ' s) v2 = κ s
            · rw [if_pos (hiff.2 hset), if_pos hset]
            · rw [if_neg (mt hiff.1 hset), if_neg hset]
          · rw [if_neg hupd, if_neg]
            intro h
            apply hupd
            funext i
            by_cases hi : i = s
            · subst hi; simp
            · have := congrFun h i
              simp [Function.update_of_ne hi] at this ⊢
              exact this
    rw [hlink]
    split_ifs <;> simp
  · simp [Matrix.kroneckerMap_apply, hx, hr]
  · simp [Matrix.kroneckerMap_apply, hx, hr]
  · simp [Matrix.kroneckerMap_apply, hx, hr]

private theorem commute_op1_ref_envRegOp
    (P : TC.Protocol D In Out)
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (j : Fin P.L) (A : CMatrix (TC.Dat k))
    (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        (TC.Lens.empty (α := Fin D × P.Mem)) rL TC.Lens.Lawful.empty hrL).op1 .ref A)
      (envRegOp (X := Fin D × P.Mem) (R := R) j M) := by
  show _ * _ = _ * _
  ext ⟨x', r', κ'⟩ ⟨x, r, κ⟩
  have h1 : ∀ ω₁ ω₂ : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        (TC.Lens.empty (α := Fin D × P.Mem)) rL TC.Lens.Lawful.empty hrL).op1 .ref A ω₁ ω₂ =
        if ω₁.1 = ω₂.1 ∧ ω₁.2.2 = ω₂.2.2 then rL.op A ω₁.2.1 ω₂.2.1 else 0 := by
    intro ⟨x₁, r₁, κ₁⟩ ⟨x₂, r₂, κ₂⟩
    rw [TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp), TC.Regs.refEnv_op1_ref]
    by_cases hx : x₁ = x₂ <;> by_cases hκ : κ₁ = κ₂ <;>
      simp [Matrix.kroneckerMap_apply, hx, hκ]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : ∑ ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        (TC.Lens.empty (α := Fin D × P.Mem)) rL TC.Lens.Lawful.empty hrL).op1 .ref A (x', r', κ') ω *
      envRegOp (X := Fin D × P.Mem) (R := R) j M ω (x, r, κ) =
      if x' = x ∧ Function.update κ' j none = Function.update κ j none then
        rL.op A r' r * M (κ' j) (κ j)
      else 0 := by
    rw [Finset.sum_eq_single (x', r, κ')]
    · rw [h1, envRegOp_apply]
      by_cases hx : x' = x <;> by_cases hupd : Function.update κ' j none = Function.update κ j none <;>
        simp [hx, hupd]
    · intro ⟨x₀, r₀, κ₀⟩ _ hne
      rw [h1, envRegOp_apply]
      by_cases hcond : x' = x₀ ∧ κ' = κ₀
      · have hr : r₀ ≠ r := fun hr => hne (by rw [← hcond.1, hr, ← hcond.2])
        simp [hcond, hr]
      · simp [hcond]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hR : ∑ ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
      envRegOp (X := Fin D × P.Mem) (R := R) j M (x', r', κ') ω *
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        (TC.Lens.empty (α := Fin D × P.Mem)) rL TC.Lens.Lawful.empty hrL).op1 .ref A ω (x, r, κ) =
      if x' = x ∧ Function.update κ' j none = Function.update κ j none then
        M (κ' j) (κ j) * rL.op A r' r
      else 0 := by
    rw [Finset.sum_eq_single (x, r', κ)]
    · rw [h1, envRegOp_apply]
      by_cases hx : x' = x <;> by_cases hupd : Function.update κ' j none = Function.update κ j none <;>
        simp [hx, hupd]
    · intro ⟨x₀, r₀, κ₀⟩ _ hne
      rw [h1, envRegOp_apply]
      by_cases hcond : x₀ = x ∧ κ₀ = κ
      · have hr : r' ≠ r₀ := fun hr => hne (by rw [hcond.1, ← hr, hcond.2])
        simp [hcond, hr]
      · simp [hcond]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hL, hR]
  split_ifs <;> ring

private theorem commute_op2_ref_slotIn_envRegOp_of_ne
    (P : TC.Protocol D In Out)
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    {s j : Fin P.L} (hsj : s ≠ j)
    (B : CMatrix (TC.Dat k × TC.Dat k)) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        (TC.Lens.empty (α := Fin D × P.Mem)) rL TC.Lens.Lawful.empty hrL).op2 .ref (.slotIn s) B)
      (envRegOp (X := Fin D × P.Mem) (R := R) j M) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
    (TC.Lens.empty (α := Fin D × P.Mem)) rL TC.Lens.Lawful.empty hrL
  show Commute (ℛ.op2 .ref (.slotIn s) B) _
  rw [op2_eq_sum_op1 ℛ (by simp) B]
  refine Commute.sum_left _ _ _ fun p _ => Commute.sum_left _ _ _ fun q _ => ?_
  refine (Commute.mul_left ?_ ?_).smul_left _
  · exact commute_op1_ref_envRegOp P rL hrL j _ M
  · rw [cfg_empty_op1_slotIn_eq_envRegOp P rL hrL s _]
    exact envRegOp_commute hsj _ M

private theorem commute_op2_ref_slotIn_slotOp_of_ne
    (P : TC.Protocol D In Out)
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    {s j : Fin P.L} (hsj : s ≠ j)
    (B : CMatrix (TC.Dat k × TC.Dat k)) :
    Commute ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        (TC.Lens.empty (α := Fin D × P.Mem)) rL TC.Lens.Lawful.empty hrL).op2 .ref (.slotIn s) B)
      (LC.slotOp P R VA VB j) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
    (TC.Lens.empty (α := Fin D × P.Mem)) rL TC.Lens.Lawful.empty hrL
  show Commute (ℛ.op2 .ref (.slotIn s) B) _
  rw [op2_eq_sum_op1 ℛ (by simp) B]
  refine Commute.sum_left _ _ _ fun p _ => Commute.sum_left _ _ _ fun q _ => ?_
  refine (Commute.mul_left ?_ ?_).smul_left _
  · show ℛ.op1 .ref _ * LC.slotOp P R VA VB j = LC.slotOp P R VA VB j * ℛ.op1 .ref _
    ext ⟨⟨x', m'⟩, r', κ'⟩ ⟨⟨x, m⟩, r, κ⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL :
        ∑ ω'' : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
          ℛ.op1 .ref (Matrix.single p.1 q.1 1) ((x', m'), r', κ') ω'' *
          LC.slotOp P R VA VB j ω'' ((x, m), r, κ) =
        ∑ r'' : R, rL.op (Matrix.single p.1 q.1 1) r' r'' *
          LC.slotOp P R VA VB j ((x', m'), r'', κ') ((x, m), r, κ) := by
      have h1 : ∀ ω'' : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
          ℛ.op1 .ref (Matrix.single p.1 q.1 1) ((x', m'), r', κ') ω'' =
            if ω''.1 = (x', m') ∧ ω''.2.2 = κ' then rL.op (Matrix.single p.1 q.1 1) r' ω''.2.1
            else 0 := by
        intro ⟨xm'', r'', κ''⟩
        rw [TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp), TC.Regs.refEnv_op1_ref]
        by_cases hxm : xm'' = (x', m') <;> by_cases hκ : κ'' = κ' <;>
          simp [Matrix.kroneckerMap_apply, hxm, hκ]
        · exact Or.inr (Matrix.one_apply_ne (Ne.symm hκ))
        · exact Or.inl (Matrix.one_apply_ne (Ne.symm hxm))
        · exact Or.inl (Matrix.one_apply_ne (Ne.symm hxm))
      simp_rw [h1]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x']
      · rw [Finset.sum_eq_single m']
        · refine Finset.sum_congr rfl fun r'' _ => ?_
          rw [Finset.sum_eq_single κ']
          · simp
          · intro κ'' _ hκ''; simp [hκ'']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro m'' _ hm''; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [hm'']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x'' _ hx''; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [hx'']
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hR :
        ∑ ω'' : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
          LC.slotOp P R VA VB j ((x', m'), r', κ') ω'' *
          ℛ.op1 .ref (Matrix.single p.1 q.1 1) ω'' ((x, m), r, κ) =
        ∑ r'' : R, LC.slotOp P R VA VB j ((x', m'), r', κ') ((x, m), r'', κ) *
          rL.op (Matrix.single p.1 q.1 1) r'' r := by
      have h1 : ∀ ω'' : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
          ℛ.op1 .ref (Matrix.single p.1 q.1 1) ω'' ((x, m), r, κ) =
            if ω''.1 = (x, m) ∧ ω''.2.2 = κ then rL.op (Matrix.single p.1 q.1 1) ω''.2.1 r
            else 0 := by
        intro ⟨xm'', r'', κ''⟩
        rw [TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp), TC.Regs.refEnv_op1_ref]
        by_cases hxm : xm'' = (x, m) <;> by_cases hκ : κ'' = κ <;>
          simp [Matrix.kroneckerMap_apply, hxm, hκ]
      simp_rw [h1]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single m]
        · refine Finset.sum_congr rfl fun r'' _ => ?_
          rw [Finset.sum_eq_single κ]
          · simp
          · intro κ'' _ hκ''; simp [hκ'']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro m'' _ hm''; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [hm'']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x'' _ hx''; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [hx'']
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL, hR, Finset.sum_eq_single r, Finset.sum_eq_single r']
    · simp only [LC.slotOp_apply, true_and, mul_comm]
    · intro r'' _ hr''; simp [LC.slotOp_apply, Ne.symm hr'']
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro r'' _ hr''; simp [LC.slotOp_apply, hr'']
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [cfg_empty_op1_slotIn_eq_envRegOp P rL hrL s _]
    exact envRegOp_commute_slotOp P R VA VB hsj _

private theorem postOp_conj_op2_ref_slotIn
    (P : TC.Protocol D In Out)
    (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (s : Fin P.L) (B : CMatrix (TC.Dat k × TC.Dat k)) :
    (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k))ᴴ *
        ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op2 .ref (.slotIn s) B) *
        LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) =
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        TC.Lens.empty rL TC.Lens.Lawful.empty hrL).op2 .ref (.slotIn s) B := by
  rw [TC.Regs.cfg_op2_of_ne_out _ _ _ _ (by simp) (by simp),
    TC.Regs.cfg_op2_of_ne_out _ _ _ _ (by simp) (by simp),
    LC.postOp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, P.post_iso]

private theorem midOp_conj_op2_ref_slotIn
    (P : TC.Protocol D In Out)
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (s j : Fin P.L) (B : CMatrix (TC.Dat k × TC.Dat k)) :
    (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j)ᴴ *
        ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
          TC.Lens.empty rL TC.Lens.Lawful.empty hrL).op2 .ref (.slotIn s) B) *
        LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j =
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        TC.Lens.empty rL TC.Lens.Lawful.empty hrL).op2 .ref (.slotIn s) B := by
  rw [TC.Regs.cfg_op2_of_ne_out _ _ _ _ (by simp) (by simp),
    LC.midOp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, TC.isometry_of_mem_unitaryGroup (P.mid_unitary j)]

private theorem step_cancel_sample_op2
    (P : TC.Protocol D In Out) (des : Design (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    {s j : Fin P.L} (hsj : s ≠ j) (B : CMatrix (TC.Dat k × TC.Dat k))
    {w : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ} (hw : ∀ ω, ω.2.2 j ≠ none → w ω = 0) :
    let ℛ_run := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      TC.Lens.empty rL TC.Lens.Lawful.empty hrL
    let M := ℛ_run.op2 .ref (.slotIn s) B
    ∑ x : SampleRec des,
      (star (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j *ᵥ
          (envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x) *ᵥ
            (LC.slotOp P R VA VB j *ᵥ w))) ⬝ᵥ
        (M *ᵥ (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j *ᵥ
          (envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x) *ᵥ
            (LC.slotOp P R VA VB j *ᵥ w))))).re =
      (star w ⬝ᵥ (M *ᵥ w)).re := by
  intro ℛ_run M
  have hmid : ∀ u, (star (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j *ᵥ u) ⬝ᵥ
        (M *ᵥ (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j *ᵥ u))) =
      star u ⬝ᵥ (M *ᵥ u) := by
    intro u
    calc star (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j *ᵥ u) ⬝ᵥ
            (M *ᵥ (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j *ᵥ u))
        = (star u ᵥ* (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j)ᴴ) ⬝ᵥ
            (M *ᵥ (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j *ᵥ u)) := by rw [Matrix.star_mulVec]
      _ = (star u ᵥ* ((LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j)ᴴ * M)) ⬝ᵥ
            (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j *ᵥ u) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      _ = star u ⬝ᵥ
            (((LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j)ᴴ * M *
              LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j) *ᵥ u) := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = star u ⬝ᵥ (M *ᵥ u) := by
          rw [midOp_conj_op2_ref_slotIn P rL hrL s j B]
  simp_rw [hmid]
  have hsum_c : ∑ x : SampleRec des,
      (star (envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x) *ᵥ
          (LC.slotOp P R VA VB j *ᵥ w)) ⬝ᵥ
        (M *ᵥ (envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x) *ᵥ
          (LC.slotOp P R VA VB j *ᵥ w)))) =
      star w ⬝ᵥ (M *ᵥ w) := by
    let u := LC.slotOp P R VA VB j *ᵥ w
    have hterm : ∀ x : SampleRec des,
        star (envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x) *ᵥ u) ⬝ᵥ
          (M *ᵥ (envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x) *ᵥ u)) =
        star u ⬝ᵥ ((envRegOp (X := Fin D × P.Mem) (R := R) j
          ((regKraus des x)ᴴ * regKraus des x) * M) *ᵥ u) := by
      intro x
      have hcomm := commute_op2_ref_slotIn_envRegOp_of_ne P rL hrL hsj B (regKraus des x)
      calc star (envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x) *ᵥ u) ⬝ᵥ
              (M *ᵥ (envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x) *ᵥ u))
          = (star u ᵥ* (envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x))ᴴ) ⬝ᵥ
              (M *ᵥ (envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x) *ᵥ u)) := by
            rw [Matrix.star_mulVec]
        _ = (star u ᵥ* ((envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x))ᴴ * M)) ⬝ᵥ
              (envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x) *ᵥ u) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
        _ = star u ⬝ᵥ
              (((envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x))ᴴ * M *
                envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x)) *ᵥ u) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = star u ⬝ᵥ
              ((envRegOp (X := Fin D × P.Mem) (R := R) j ((regKraus des x)ᴴ * regKraus des x) *
                M) *ᵥ u) := by
            rw [envRegOp_conjTranspose, Matrix.mul_assoc, hcomm.eq, ← Matrix.mul_assoc,
              ← envRegOp_mul]
    change ∑ x : SampleRec des,
      (star (envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x) *ᵥ u) ⬝ᵥ
        (M *ᵥ (envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x) *ᵥ u))) = _
    simp_rw [hterm]
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, ← Finset.sum_mul, ← envRegOp_sum,
      regKraus_complete, envRegOp_one, Matrix.one_mul]
    have hcs := commute_op2_ref_slotIn_slotOp_of_ne P rL hrL VA VB hsj B
    have hbw : LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) j *ᵥ w = w := by
      funext ω; rw [LC.blankProj_mulVec_apply]; split_ifs with h <;> [rfl; exact (hw ω h).symm]
    calc star (LC.slotOp P R VA VB j *ᵥ w) ⬝ᵥ (M *ᵥ (LC.slotOp P R VA VB j *ᵥ w))
        = (star w ᵥ* (LC.slotOp P R VA VB j)ᴴ) ⬝ᵥ (M *ᵥ (LC.slotOp P R VA VB j *ᵥ w)) := by
          rw [Matrix.star_mulVec]
      _ = (star w ᵥ* ((LC.slotOp P R VA VB j)ᴴ * M)) ⬝ᵥ (LC.slotOp P R VA VB j *ᵥ w) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      _ = star w ⬝ᵥ (((LC.slotOp P R VA VB j)ᴴ * M * LC.slotOp P R VA VB j) *ᵥ w) := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = star w ⬝ᵥ (M *ᵥ w) := by
          rw [Matrix.mul_assoc, hcs.eq, ← Matrix.mul_assoc,
            LC.slotOp_adj_mul P VA VB hA hB j]
          calc star w ⬝ᵥ
                ((LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) j * M) *ᵥ w)
              = star w ⬝ᵥ
                  (LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) j *ᵥ (M *ᵥ w)) := by
                rw [← Matrix.mulVec_mulVec]
            _ = (star w ᵥ* LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) j) ⬝ᵥ (M *ᵥ w) := by
                rw [Matrix.dotProduct_mulVec]
            _ = (star w ᵥ* (LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) j)ᴴ) ⬝ᵥ (M *ᵥ w) := by
                rw [LC.blankProj_conjTranspose]
            _ = star (LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) j *ᵥ w) ⬝ᵥ (M *ᵥ w) := by
                rw [Matrix.star_mulVec]
            _ = star w ⬝ᵥ (M *ᵥ w) := by rw [hbw]
  rw [← Complex.re_sum, hsum_c]

private def tailVec (P : TC.Protocol D In Out) (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (r : SampleSeq P.L des)
    (s : Fin P.L) (x₀ : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ℕ → LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ
  | 0 => x₀
  | t + 1 =>
    if ht : (s : ℕ) < t ∧ t < P.L then
      LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht.2⟩ *ᵥ
        (envRegOp (X := Fin D × P.Mem) (R := R) ⟨t, ht.2⟩ (regKraus des (r ⟨t, ht.2⟩)) *ᵥ
          (LC.slotOp P R VA VB ⟨t, ht.2⟩ *ᵥ tailVec P des VA VB r s x₀ t))
    else tailVec P des VA VB r s x₀ t

private theorem tailVec_congr (P : TC.Protocol D In Out) (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) {r r' : SampleSeq P.L des}
    (s : Fin P.L) (x₀ : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) {t : ℕ}
    (h : ∀ j : Fin P.L, (j : ℕ) < t → r j = r' j) :
    tailVec P des VA VB r s x₀ t = tailVec P des VA VB r' s x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    simp only [tailVec]
    split_ifs with ht
    · rw [ih', h ⟨t, ht.2⟩ (Nat.lt_succ_self t)]
    · exact ih'

private theorem tailVec_blank (P : TC.Protocol D In Out) (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (r : SampleSeq P.L des)
    (s : Fin P.L) {x₀ : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hx₀ : ∀ j : Fin P.L, (s : ℕ) < (j : ℕ) → ∀ ω, ω.2.2 j ≠ none → x₀ ω = 0)
    {t : ℕ} (ht : (s : ℕ) < t) {j : Fin P.L} (hj : t ≤ (j : ℕ))
    {ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)} (hω : ω.2.2 j ≠ none) :
    tailVec P des VA VB r s x₀ t ω = 0 := by
  induction t generalizing ω with
  | zero => omega
  | succ t ih =>
    by_cases hst : (s : ℕ) < t
    · by_cases hlt : t < P.L
      · obtain ⟨x, rf, κ⟩ := ω
        rw [tailVec, dif_pos ⟨hst, hlt⟩, LC.midOp_mulVec_apply]
        refine Finset.sum_eq_zero fun y _ => ?_
        have hne : j ≠ ⟨t, hlt⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hzero : (envRegOp (X := Fin D × P.Mem) (R := R) ⟨t, hlt⟩
            (regKraus des (r ⟨t, hlt⟩)) *ᵥ
            (LC.slotOp P R VA VB ⟨t, hlt⟩ *ᵥ tailVec P des VA VB r s x₀ t)) (y, rf, κ) = 0 := by
          simp only [Matrix.mulVec, dotProduct, envRegOp_apply]
          refine Finset.sum_eq_zero fun ω' _ => ?_
          split_ifs with hcond
          · have hκ' : ω'.2.2 j ≠ none := by
              have := congrFun hcond.2.2 j
              simp [Function.update_of_ne hne] at this
              rwa [← this]
            obtain ⟨⟨x', m'⟩, r', κ'⟩ := ω'
            change _ * (LC.slotOp P R VA VB ⟨t, hlt⟩ *ᵥ tailVec P des VA VB r s x₀ t)
              ((x', m'), r', κ') = 0
            rw [LC.slotOp_mulVec_apply]
            cases κ' ⟨t, hlt⟩ with
            | none => simp
            | some l =>
              simp only [Option.elim_some]
              have hsum : ∑ y', P.slotKraus (TC.krausOf VA) (TC.krausOf VB) ⟨t, hlt⟩ l x' y' *
                  tailVec P des VA VB r s x₀ t ((y', m'), r', Function.update κ' ⟨t, hlt⟩ none) = 0 :=
                Finset.sum_eq_zero fun y' _ => by
                  have hκ'' : Function.update κ' ⟨t, hlt⟩ none j ≠ none := by
                    rw [Function.update_of_ne hne]; exact hκ'
                  rw [ih hst (by omega) hκ'', mul_zero]
              rw [hsum, mul_zero]
          · simp
        rw [hzero, mul_zero]
      · rw [tailVec, dif_neg (by tauto)]
        exact ih hst (by omega) hω
    · rw [tailVec, dif_neg (by omega)]
      have hzero : ∀ t' ≤ (s : ℕ) + 1, tailVec P des VA VB r s x₀ t' = x₀ := by
        intro t' ht'
        induction t' with
        | zero => rfl
        | succ t' ih' => rw [tailVec, dif_neg (by omega), ih' (by omega)]
      rw [hzero t (by omega)]
      exact hx₀ j (by omega) ω hω

private theorem tailVec_eq_ord_mulVec_dSlot (P : TC.Protocol D In Out) (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (ψ : In × R → ℂ)
    (s : Fin P.L) (C : CMatrix (Fin D × P.Mem))
    (r₀ r : SampleSeq P.L des)
    (hpref : ∀ j : Fin P.L, (j : ℕ) < s → r j = r₀ j) (hrs : r s = none) :
    let dSlot j := envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des (r j)) *
      preInsSlotOps P R VA VB s C j
    let o_run := envRegOp (X := Fin D × P.Mem) (R := R) s (ordPairOp (P.pattern s) 1)
    let h_s := recHistory P des VA VB ψ r₀ s
    let x := LC.slotOp P R VA VB s *ᵥ
      ((C ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *ᵥ h_s)
    let x₀ := LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s *ᵥ (o_run *ᵥ x)
    ∀ t, (s : ℕ) < t →
      o_run *ᵥ LC.historyWith P dSlot ψ t =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • tailVec P des VA VB r s x₀ t := by
  intro dSlot o_run h_s x x₀ t ht
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hts : t = (s : ℕ)
    · subst hts
      have hhs : LC.historyWith P dSlot ψ s = h_s := by
        refine LC.historyWith_congr P ψ fun j hj => ?_
        have hne : j ≠ s := fun h => by have := congrArg Fin.val h; omega
        simp only [dSlot, preInsSlotOps, if_neg hne, hpref j hj, devSlot, sampleDevice]
      have hzero_tail : tailVec P des VA VB r s x₀ (s + 1) = x₀ := by
        have hle : ∀ t' ≤ (s : ℕ) + 1, tailVec P des VA VB r s x₀ t' = x₀ := by
          intro t' ht'
          induction t' with
          | zero => rfl
          | succ t' ih' => rw [tailVec, dif_neg (by omega), ih' (by omega)]
        exact hle _ le_rfl
      rw [hzero_tail, LC.historyWith_succ P dSlot ψ s.isLt, hhs]
      simp only [dSlot, preInsSlotOps, hrs]
      have hcm : o_run * LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s =
          LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s * o_run :=
        (envRegOp_commute_midOp P R s s (ordPairOp (k := k) (P.pattern s) 1)).eq
      have hor : o_run * envRegOp (X := Fin D × P.Mem) (R := R) s (regKraus des none) =
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • o_run := by
        rw [← envRegOp_mul, ordPairOp_mul_regKraus_none, envRegOp_smul]
      have hmat : o_run * (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s *
          envRegOp (X := Fin D × P.Mem) (R := R) s (regKraus des none)) =
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s * o_run) := by
        rw [← Matrix.mul_assoc, hcm, Matrix.mul_assoc, hor, Matrix.mul_smul]
      change o_run *ᵥ (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
          ((envRegOp (X := Fin D × P.Mem) (R := R) s (regKraus des none) *
            (LC.slotOp P R VA VB s *
              (C ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))))) *ᵥ h_s)) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s *ᵥ (o_run *ᵥ x))
      calc o_run *ᵥ (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
              ((envRegOp (X := Fin D × P.Mem) (R := R) s (regKraus des none) *
                (LC.slotOp P R VA VB s *
                  (C ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))))) *ᵥ h_s))
          = (o_run * (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s *
              envRegOp (X := Fin D × P.Mem) (R := R) s (regKraus des none))) *ᵥ
              ((LC.slotOp P R VA VB s *
                (C ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))))) *ᵥ h_s) := by
              rw [← Matrix.mulVec_mulVec (v := h_s), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
                Matrix.mul_assoc]
        _ = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s * o_run)) *ᵥ
              x := by rw [hmat]; congr 1; exact (Matrix.mulVec_mulVec _ _ _).symm
        _ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
              (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s *ᵥ (o_run *ᵥ x)) := by
              rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    · have hst : (s : ℕ) < t := by omega
      by_cases hlt : t < P.L
      · have hne : s ≠ ⟨t, hlt⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [LC.historyWith_succ P dSlot ψ hlt, tailVec, dif_pos ⟨hst, hlt⟩,
          ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul,
          ← ih hst]
        simp only [dSlot, preInsSlotOps, if_neg hne.symm]
        have hm : o_run * LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨t, hlt⟩ =
            LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨t, hlt⟩ * o_run :=
          (envRegOp_commute_midOp P R s ⟨t, hlt⟩ (ordPairOp (k := k) (P.pattern s) 1)).eq
        have he : o_run * envRegOp (X := Fin D × P.Mem) (R := R) ⟨t, hlt⟩ (regKraus des (r ⟨t, hlt⟩)) =
            envRegOp (X := Fin D × P.Mem) (R := R) ⟨t, hlt⟩ (regKraus des (r ⟨t, hlt⟩)) * o_run :=
          (envRegOp_commute (X := Fin D × P.Mem) (R := R) hne
            (ordPairOp (k := k) (P.pattern s) 1) (regKraus des (r ⟨t, hlt⟩))).eq
        have hso : o_run * LC.slotOp P R VA VB ⟨t, hlt⟩ =
            LC.slotOp P R VA VB ⟨t, hlt⟩ * o_run :=
          (envRegOp_commute_slotOp P R VA VB hne (ordPairOp (k := k) (P.pattern s) 1)).eq
        simp only [Matrix.mulVec_mulVec]
        congr 1
        rw [← Matrix.mul_assoc o_run, hm, Matrix.mul_assoc,
          ← Matrix.mul_assoc o_run, he, Matrix.mul_assoc, hso]
      · rw [LC.historyWith_succ_of_le P dSlot ψ (not_lt.mp hlt),
          tailVec, dif_neg (by tauto), ih hst]

private theorem sum_fiber_tailVec_eq (P : TC.Protocol D In Out) (des : Design (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (s : Fin P.L) (r₀ : SampleSeq P.L des) (hr₀ : r₀ s = none)
    (B : CMatrix (TC.Dat k × TC.Dat k))
    {x₀ : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hx₀ : ∀ j : Fin P.L, (s : ℕ) < (j : ℕ) → ∀ ω, ω.2.2 j ≠ none → x₀ ω = 0) :
    let ℛ_run := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      TC.Lens.empty rL TC.Lens.Lawful.empty hrL
    let M := ℛ_run.op2 .ref (.slotIn s) B
    ∀ d, (s : ℕ) + 1 + d ≤ P.L →
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
          (∀ j : Fin P.L, (j : ℕ) < s → r j = r₀ j) ∧ r s = none ∧
          (∀ j : Fin P.L, (s : ℕ) + 1 + d ≤ (j : ℕ) → r j = r₀ j)),
        (star (tailVec P des VA VB r s x₀ ((s : ℕ) + 1 + d)) ⬝ᵥ
          (M *ᵥ tailVec P des VA VB r s x₀ ((s : ℕ) + 1 + d))).re =
      (star x₀ ⬝ᵥ (M *ᵥ x₀)).re := by
  intro ℛ_run M d
  induction d with
  | zero =>
    intro _
    have hfilt : Finset.univ.filter (fun r : SampleSeq P.L des =>
        (∀ j : Fin P.L, (j : ℕ) < s → r j = r₀ j) ∧ r s = none ∧
        (∀ j : Fin P.L, (s : ℕ) + 1 + 0 ≤ (j : ℕ) → r j = r₀ j)) = {r₀} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2, h3⟩
        funext j
        by_cases hj : (j : ℕ) < s
        · exact h1 j hj
        · by_cases hjeq : j = s
          · subst hjeq; rw [h2, hr₀]
          · have : (s : ℕ) + 1 + 0 ≤ (j : ℕ) := by
              have : (j : ℕ) ≠ (s : ℕ) := fun h => hjeq (Fin.ext h)
              omega
            exact h3 j this
      · intro hr; subst hr
        exact ⟨fun _ _ => rfl, hr₀, fun _ _ => rfl⟩
    rw [hfilt, Finset.sum_singleton]
    have hzero : ∀ t' ≤ (s : ℕ) + 1, tailVec P des VA VB r₀ s x₀ t' = x₀ := by
      intro t' ht'
      induction t' with
      | zero => rfl
      | succ t' ih' => rw [tailVec, dif_neg (by omega), ih' (by omega)]
    rw [show (s : ℕ) + 1 + 0 = (s : ℕ) + 1 by omega, hzero _ le_rfl]
  | succ d ih =>
    intro hle
    have hlt : (s : ℕ) + 1 + d < P.L := by omega
    have hst : (s : ℕ) < (s : ℕ) + 1 + d := by omega
    let t := (s : ℕ) + 1 + d
    let jₜ : Fin P.L := ⟨t, hlt⟩
    let F₁ := Finset.univ.filter (fun r : SampleSeq P.L des =>
      (∀ j : Fin P.L, (j : ℕ) < s → r j = r₀ j) ∧ r s = none ∧
      (∀ j : Fin P.L, t + 1 ≤ (j : ℕ) → r j = r₀ j))
    let F₀ := Finset.univ.filter (fun r : SampleSeq P.L des =>
      (∀ j : Fin P.L, (j : ℕ) < s → r j = r₀ j) ∧ r s = none ∧
      (∀ j : Fin P.L, t ≤ (j : ℕ) → r j = r₀ j))
    have hbij : ∑ r ∈ F₁,
        (star (tailVec P des VA VB r s x₀ (t + 1)) ⬝ᵥ
          (M *ᵥ tailVec P des VA VB r s x₀ (t + 1))).re =
      ∑ r' ∈ F₀, ∑ x : SampleRec des,
        (star (tailVec P des VA VB (Function.update r' jₜ x) s x₀ (t + 1)) ⬝ᵥ
          (M *ᵥ tailVec P des VA VB (Function.update r' jₜ x) s x₀ (t + 1))).re := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun r _ => (Function.update r jₜ (r₀ jₜ), r jₜ)) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [F₁, F₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hr ⊢
        refine ⟨⟨?_, ?_, ?_⟩, trivial⟩
        · intro j hj
          have hne : j ≠ jₜ := fun h => by have := congrArg Fin.val h; dsimp [jₜ] at this; omega
          rw [Function.update_of_ne hne]; exact hr.1 j hj
        · have hne : s ≠ jₜ := fun h => by have := congrArg Fin.val h; dsimp [jₜ] at this; omega
          rw [Function.update_of_ne hne]; exact hr.2.1
        · intro j hj
          by_cases hjeq : j = jₜ
          · subst hjeq; simp
          · rw [Function.update_of_ne hjeq]
            have : t + 1 ≤ (j : ℕ) := by
              have : (j : ℕ) ≠ t := fun h => hjeq (Fin.ext h)
              omega
            exact hr.2.2 j this
      · intro r₁ _ r₂ _ h
        simp only [Prod.mk.injEq] at h
        funext j
        by_cases hjeq : j = jₜ
        · subst hjeq; exact h.2
        · have := congrFun h.1 j
          simpa [Function.update_of_ne hjeq] using this
      · intro ⟨r', x⟩ hp
        simp only [Finset.mem_product, F₀, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨Function.update r' jₜ x, ?_, ?_⟩
        · simp only [F₁, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_, ?_⟩
          · intro j hj
            have hne : j ≠ jₜ := fun h => by have := congrArg Fin.val h; dsimp [jₜ] at this; omega
            rw [Function.update_of_ne hne]; exact hp.1.1 j hj
          · have hne : s ≠ jₜ := fun h => by have := congrArg Fin.val h; dsimp [jₜ] at this; omega
            rw [Function.update_of_ne hne]; exact hp.1.2.1
          · intro j hj
            have hne : j ≠ jₜ := fun h => by have := congrArg Fin.val h; dsimp [jₜ] at this; omega
            rw [Function.update_of_ne hne]; exact hp.1.2.2 j (by omega)
        · ext j
          · by_cases hjeq : j = jₜ
            · subst hjeq; simp [hp.1.2.2 jₜ le_rfl]
            · simp [Function.update_of_ne hjeq]
          · simp
      · intro r _
        have : Function.update (Function.update r jₜ (r₀ jₜ)) jₜ (r jₜ) = r := by
          rw [Function.update_idem, Function.update_eq_self]
        simp [this]
    have hstep : ∀ r' ∈ F₀,
        ∑ x : SampleRec des,
          (star (tailVec P des VA VB (Function.update r' jₜ x) s x₀ (t + 1)) ⬝ᵥ
            (M *ᵥ tailVec P des VA VB (Function.update r' jₜ x) s x₀ (t + 1))).re =
        (star (tailVec P des VA VB r' s x₀ t) ⬝ᵥ
          (M *ᵥ tailVec P des VA VB r' s x₀ t)).re := by
      intro r' _
      have harg : ∀ x : SampleRec des,
          tailVec P des VA VB (Function.update r' jₜ x) s x₀ (t + 1) =
            LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) jₜ *ᵥ
              (envRegOp (X := Fin D × P.Mem) (R := R) jₜ (regKraus des x) *ᵥ
                (LC.slotOp P R VA VB jₜ *ᵥ tailVec P des VA VB r' s x₀ t)) := by
        intro x
        rw [tailVec, dif_pos ⟨hst, hlt⟩, Function.update_self]
        have hcongr : tailVec P des VA VB (Function.update r' jₜ x) s x₀ t =
            tailVec P des VA VB r' s x₀ t :=
          tailVec_congr P des VA VB s x₀ fun j hj =>
            Function.update_of_ne
              (fun h => by have := congrArg Fin.val h; dsimp [jₜ] at this; omega) _ _
        rw [hcongr]
      simp_rw [harg]
      have hsj : s ≠ jₜ := fun h => by have := congrArg Fin.val h; dsimp [jₜ] at this; omega
      have hbl : ∀ ω, ω.2.2 jₜ ≠ none → tailVec P des VA VB r' s x₀ t ω = 0 :=
        fun ω hω => tailVec_blank P des VA VB r' s hx₀ hst le_rfl hω
      exact step_cancel_sample_op2 P des rL hrL VA VB hA hB hsj B hbl
    change ∑ r ∈ F₁,
      (star (tailVec P des VA VB r s x₀ (t + 1)) ⬝ᵥ
        (M *ᵥ tailVec P des VA VB r s x₀ (t + 1))).re = _
    rw [hbij, Finset.sum_congr rfl hstep]
    exact ih (by omega)

end FiberHelpers

section PullbackHelpers

variable {k D : ℕ} {In Out R : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  [Fintype R] [DecidableEq R]

private theorem chiDataOp_apply_lvl (S : TC.Sectors k D) (x : TC.Path) (h : Fin 2)
    (u : TC.Dat k) (d : Fin D) :
    chiDataOp S (S.lvl x h u) d =
      if d = S.lvl x h u then
        match x with
        | .zero => if h = 0 then 1 else -1
        | _ => 0
      else 0 := by
  rw [chiDataOp, Matrix.mul_apply]
  have hrow : ∀ d' : Fin D,
      S.pathProj .zero (S.lvl x h u) d' =
        if d' = S.lvl x h u ∧ x = .zero then 1 else 0 := by
    intro d'
    rw [S.pathProj_apply, S.path_lvl]
    simp only [Option.some.injEq]
    by_cases heq : S.lvl x h u = d'
    · subst heq; simp
    · simp [heq, Ne.symm heq]
  simp_rw [hrow]
  rw [Finset.sum_eq_single (S.lvl x h u)]
  · cases x with
    | zero =>
      simp only [and_self, ↓reduceIte, one_mul]
      rcases S.lvl_or_unusedLvl d with ⟨x', h', u', rfl⟩ | ⟨j', rfl⟩
      · rw [TC.Sectors.Zh, S.qubitOp_apply_lvl_lvl]
        by_cases hd : S.lvl x' h' u' = S.lvl .zero h u
        · rw [if_pos hd]
          have := S.lvl_inj.1 hd
          rw [this.1, this.2.1, this.2.2]
          fin_cases h <;> simp
        · rw [if_neg hd]
          fin_cases h <;> fin_cases h'
          · split_ifs with hcond
            · exfalso; exact hd (S.lvl_inj.2 ⟨hcond.1.symm, rfl, hcond.2.symm⟩)
            · rfl
          · simp
          · simp
          · split_ifs with hcond
            · exfalso; exact hd (S.lvl_inj.2 ⟨hcond.1.symm, rfl, hcond.2.symm⟩)
            · rfl
      · simp [TC.Sectors.Zh, TC.Sectors.qubitOp]
    | one => simp
    | bot => simp
  · intro d' _ hd'; simp [hd']
  · intro h'; exact (h' (Finset.mem_univ _)).elim

private theorem chiDataOp_apply_unused (S : TC.Sectors k D) (j : Fin (D - 6 * 2 ^ k)) (d : Fin D) :
    chiDataOp S (S.unusedLvl j) d = 0 := by
  rw [chiDataOp, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun d' _ => ?_
  simp [S.pathProj_apply]

omit [Fintype R] in
private theorem chiQ_apply (P : TC.Protocol D In Out) (S : TC.Sectors k D)
    (ω' ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)) :
    (chiInsOp P S ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) ω' ω =
      if ω' = ω then
        match S.e ω.1.1 with
        | Sum.inl (.zero, 0, _) => 1
        | Sum.inl (.zero, 1, _) => -1
        | _ => 0
      else 0 := by
  obtain ⟨⟨d', m'⟩, r', κ'⟩ := ω'
  obtain ⟨⟨d, m⟩, r, κ⟩ := ω
  simp only [chiInsOp, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hrest : m' = m ∧ r' = r ∧ κ' = κ
  · rcases hrest with ⟨rfl, rfl, rfl⟩
    simp only [and_self, ↓reduceIte, mul_one, and_true]
    rcases S.lvl_or_unusedLvl d' with ⟨x', h', u', rfl⟩ | ⟨j', rfl⟩
    · rw [chiDataOp_apply_lvl]
      by_cases hd : S.lvl x' h' u' = d
      · subst hd
        simp only [↓reduceIte, S.e_lvl]
        cases x' with
        | zero => fin_cases h' <;> simp
        | one => simp
        | bot => simp
      · rw [if_neg (Ne.symm hd), if_neg hd]
    · rw [chiDataOp_apply_unused]
      by_cases hd : S.unusedLvl j' = d
      · subst hd; simp [S.e_unusedLvl]
      · simp [hd]
  · simp only [show ¬ ((d' = d ∧ m' = m) ∧ r' = r ∧ κ' = κ) by tauto, ↓reduceIte]
    by_cases hm : m' = m
    · by_cases hr : r' = r
      · have hκ : κ' ≠ κ := fun h => hrest ⟨hm, hr, h⟩
        simp [hκ]
      · simp [hr]
    · simp [hm]

private theorem branchA2_ord_ne_zero (S : TC.Sectors k D) (p : ℝ) (θ : LC.Theta2 k)
    (f : Fin 2) (u v : TC.Dat k) (d' d : Fin D)
    (h : LC.branchA2 S p θ (.ord f u v) d' d ≠ 0) :
    (∃ h₀ u₀ u', d = S.lvl .zero h₀ u₀ ∧ d' = S.lvl .one (h₀ + f) u') ∨
    (∃ h₀ u₀ u', d = S.lvl .one h₀ u₀ ∧ d' = S.lvl .zero (h₀ + f) u') := by
  have hfw : ∀ (x y : TC.Path) (Rg Gg : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k),
      LC.flipWire S x y f Rg Gg a b d' d ≠ 0 →
      ∃ h₀ u₀ u', d = S.lvl x h₀ u₀ ∧ d' = S.lvl y (h₀ + f) u' := by
    intro x y Rg Gg a b hf
    rcases S.lvl_or_unusedLvl d' with ⟨y', h', u', rfl⟩ | ⟨j', rfl⟩
    · rcases S.lvl_or_unusedLvl d with ⟨x', h₀, u₀, rfl⟩ | ⟨j, rfl⟩
      · simp only [LC.flipWire, Matrix.sum_apply, TC.Sectors.coreOp_apply_lvl_lvl] at hf
        obtain ⟨h₁, _, h₁ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
        have hx : y' = y ∧ x' = x := by
          by_contra hc
          have : Matrix.single y x (1 : ℂ) y' x' = 0 := by
            rw [Matrix.single_apply, if_neg (by tauto)]
          simp [this] at h₁ne
        have hh : h' = h₁ + f ∧ h₀ = h₁ := by
          by_contra hc
          have : Matrix.single (h₁ + f) h₁ (1 : ℂ) h' h₀ = 0 := by
            rw [Matrix.single_apply, if_neg (by tauto)]
          simp [this] at h₁ne
        exact ⟨h₀, u₀, u', by rw [hx.2], by rw [hx.1, hh.1, hh.2]⟩
      · simp [LC.flipWire] at hf
    · simp [LC.flipWire] at hf
  simp only [LC.branchA2, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at h
  by_cases h1 : LC.flipWire S .zero .one f (fun h => (LC.gate2 θ.G h)ᴴ) 1 v u d' d ≠ 0
  · exact Or.inl (hfw _ _ _ _ _ _ h1)
  · by_cases h2 : LC.flipWire S .one .zero f (LC.gate2 θ.U) 1 u v d' d ≠ 0
    · exact Or.inr (hfw _ _ _ _ _ _ h2)
    · push Not at h1 h2; simp [h1, h2] at h

private theorem commute_chiQ_pullback_op2 (P : TC.Protocol D In Out)
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (S : TC.Sectors k D) (p : ℝ) (H Y : LC.PIdx k) (θ : LC.Theta2 k)
    (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) {s : Fin P.L} (hs : P.pattern s = false)
    (B : CMatrix (TC.Dat k × TC.Dat k)) :
    let ℛ_run := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      TC.Lens.empty rL TC.Lens.Lawful.empty hrL
    let S_s := LC.slotOp P R (LC.boxA2 S p 0 H Y θ) VB s
    let Q := chiInsOp P S ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    let o_run := envRegOp (X := Fin D × P.Mem) (R := R) s (ordPairOp false 1)
    let A := LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s *
      (S_sᴴ * (o_runᴴ * ℛ_run.op2 .ref (.slotIn s) B * o_run) * S_s) *
      LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s
    Commute Q A := by
  intro ℛ_run S_s Q o_run A
  let qval : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ := fun ω =>
    match S.e ω.1.1 with
    | Sum.inl (.zero, 0, _) => 1
    | Sum.inl (.zero, 1, _) => -1
    | _ => 0
  have hQ : Q = Matrix.diagonal qval := by
    ext ω' ω
    dsimp only [Q]
    rw [chiQ_apply P S ω' ω, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; rfl
    · rfl
  show Q * A = A * Q
  rw [hQ]
  ext ω₁ ω₂
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hA0 : A ω₁ ω₂ = 0
  · simp [hA0]
  · suffices hqeq : qval ω₁ = qval ω₂ by rw [hqeq, mul_comm]
    have hA_eq : A ω₁ ω₂ =
        if ω₁.2.2 s = none ∧ ω₂.2.2 s = none then
          ∑ ω₁', ∑ ω₂',
            star ((o_run * S_s) ω₁' ω₁) *
              (ℛ_run.op2 .ref (.slotIn s) B ω₁' ω₂' * (o_run * S_s) ω₂' ω₂)
        else 0 := by
      have hT : S_sᴴ * (o_runᴴ * ℛ_run.op2 .ref (.slotIn s) B * o_run) * S_s =
          (o_run * S_s)ᴴ * ℛ_run.op2 .ref (.slotIn s) B * (o_run * S_s) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      dsimp only [A]
      rw [hT, LC.blankProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases h1 : ω₁.2.2 s = none <;> by_cases h2 : ω₂.2.2 s = none
      · simp only [h1, h2, and_self, ↓reduceIte, one_mul, mul_one, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω₁' _ => ?_
        simp only [mul_assoc]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [hA_eq] at hA0
    split_ifs at hA0 with hbl
    · obtain ⟨ω₁', _, h1'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA0
      obtain ⟨ω₂', _, h2'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1'
      have hT1 : (o_run * S_s) ω₁' ω₁ ≠ 0 := by
        intro hz; exact h2' (by simp [hz])
      have hM : ℛ_run.op2 .ref (.slotIn s) B ω₁' ω₂' ≠ 0 :=
        left_ne_zero_of_mul (right_ne_zero_of_mul h2')
      have hT2 : (o_run * S_s) ω₂' ω₂ ≠ 0 :=
        right_ne_zero_of_mul (right_ne_zero_of_mul h2')
      have hT_info : ∀ (ω' ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)),
          (o_run * S_s) ω' ω ≠ 0 →
          ∃ (f : Fin 2) (u v : TC.Dat k),
            ω'.2.2 s = some (Sum.inl (LC.Lab2.ord f u v)) ∧
            ((∃ h₀ u₀ u', ω.1.1 = S.lvl .zero h₀ u₀ ∧ ω'.1.1 = S.lvl .one (h₀ + f) u') ∨
             (∃ h₀ u₀ u', ω.1.1 = S.lvl .one h₀ u₀ ∧ ω'.1.1 = S.lvl .zero (h₀ + f) u')) := by
        intro ω' ω hTne
        have hmul_eq : (o_run * S_s) ω' ω =
            if isOrdSide false (ω'.2.2 s) = true then S_s ω' ω else 0 := by
          rw [Matrix.mul_apply]
          simp_rw [o_run, envRegOp_apply, ordPairOp_one_apply]
          split_ifs with hord
          · rw [Finset.sum_eq_single ω']
            · simp [hord]
            · intro ω'' _ hne
              split_ifs with hcond h1
              · exfalso; apply hne
                refine Prod.ext hcond.1.symm (Prod.ext hcond.2.1.symm ?_)
                funext j
                by_cases hj : j = s
                · subst hj; exact h1.1.symm
                · have := congrFun hcond.2.2 j
                  simp [Function.update_of_ne hj] at this
                  exact this.symm
              · simp
              · simp
            · intro h; exact (h (Finset.mem_univ ω')).elim
          · refine Finset.sum_eq_zero fun ω'' _ => ?_
            split_ifs with hcond h1
            · exfalso; rw [h1.1] at hord; exact hord h1.2
            · simp
            · simp
        rw [hmul_eq] at hTne
        split_ifs at hTne with hord
        · rw [isOrdSide_eq_true_iff] at hord
          rcases hord with ⟨f, u, v, hord⟩
          have hl : ω'.2.2 s = some (Sum.inl (LC.Lab2.ord f u v)) :=
            ordPart_eq_some_inj hord rfl
          refine ⟨f, u, v, hl, ?_⟩
          rw [show S_s ω' ω = _ from LC.slotOp_apply P _ VB s ω' ω] at hTne
          split_ifs at hTne with hcond
          · rw [hl] at hTne
            simp only [Option.elim_some, TC.Protocol.slotKraus, hs,
              TC.Protocol.boxKraus_false_inl] at hTne
            have hkr : TC.krausOf (LC.boxA2 S p 0 H Y θ) (LC.Lab2.ord f u v) =
                LC.branchA2 S p θ (.ord f u v) :=
              LC.krausOf_boxA2_of_isMark_eq_false S p 0 H Y θ rfl
            rw [hkr] at hTne
            exact branchA2_ord_ne_zero S p θ f u v ω'.1.1 ω.1.1 hTne
          · exact (hTne rfl).elim
        · exact (hTne rfl).elim
      obtain ⟨f₁, u₁, v₁, hl₁, hbr₁⟩ := hT_info ω₁' ω₁ hT1
      obtain ⟨f₂, u₂, v₂, hl₂, hbr₂⟩ := hT_info ω₂' ω₂ hT2
      have hdata : ω₁'.1.1 = ω₂'.1.1 := by
        rw [TC.Regs.cfg_op2_of_ne_out _ _ _ _ (by simp) (by simp)] at hM
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply] at hM
        by_cases hx : ω₁'.1 = ω₂'.1
        · exact congrArg Prod.fst hx
        · simp [hx] at hM
      have hf_eq : f₁ = f₂ := by
        rw [TC.Regs.cfg_op2_of_ne_out _ _ _ _ (by simp) (by simp)] at hM
        simp only [Matrix.kroneckerMap_apply] at hM
        have hre : (TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op2
            .ref (.slotIn s) B ω₁'.2 ω₂'.2 ≠ 0 := right_ne_zero_of_mul hM
        rw [TC.Regs.op2_apply] at hre
        cases hlink : ((TC.Regs.refEnv rL hrL).lens .ref |>.pair
            ((TC.Regs.refEnv rL hrL).lens (.slotIn s))).link ω₁'.2 ω₂'.2 with
        | none => simp [hlink] at hre
        | some uv =>
          have hset := (TC.Lens.link_eq_some_iff
            ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).pair_lawful
              (a := .ref) (b := .slotIn s) (by simp))).1 hlink
          have hset2 := congrArg (fun q : R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => q.2 s) hset.2
          dsimp only at hset2
          have hgets : ((TC.Regs.refEnv rL hrL).lens .ref).get ω₁'.2 = some uv.1.1 ∧
              ((TC.Regs.refEnv rL hrL).lens (.slotIn s)).get ω₁'.2 = some uv.1.2 := by
            have hg := hset.1
            simp only [TC.Lens.pair, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hg
            rcases hg with ⟨a, ha, b, hb, hab⟩
            rw [Prod.ext_iff] at hab
            exact ⟨hab.1 ▸ ha, hab.2 ▸ hb⟩
          have hset_s : (((TC.Regs.refEnv rL hrL).lens .ref |>.pair
              ((TC.Regs.refEnv rL hrL).lens (.slotIn s))).set ω₁'.2 uv.2).2 s =
              some (Sum.inl (LC.Lab2.ord f₁ uv.2.2 v₁)) := by
            have h1 : (rL.get ω₁'.2.1).isSome = true := by
              have : rL.get ω₁'.2.1 = some uv.1.1 := hgets.1
              rw [this]; rfl
            have h2 : ((TC.slotInLens (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k) s).get ω₁'.2.2).isSome = true := by
              have : (TC.slotInLens (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k) s).get ω₁'.2.2 = some uv.1.2 := hgets.2
              rw [this]; rfl
            show (if (rL.get ω₁'.2.1).isSome ∧ ((TC.slotInLens (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k) s).get ω₁'.2.2).isSome then
              (rL.set ω₁'.2.1 uv.2.1, Function.update ω₁'.2.2 s
                ((ω₁'.2.2 s).map fun l =>
                  (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).set l uv.2.2))
              else ω₁'.2).2 s = _
            rw [if_pos ⟨h1, h2⟩]
            dsimp only
            rw [Function.update_self, hl₁]
            rfl
          rw [hset_s, hl₂] at hset2
          simp only [Option.some.injEq, Sum.inl.injEq, LC.Lab2.ord.injEq] at hset2
          exact hset2.1
      subst hf_eq
      rcases hbr₁ with ⟨h₁, u₁', u₁'', hd₁, hd₁'⟩ | ⟨h₁, u₁', u₁'', hd₁, hd₁'⟩ <;>
        rcases hbr₂ with ⟨h₂, u₂', u₂'', hd₂, hd₂'⟩ | ⟨h₂, u₂', u₂'', hd₂, hd₂'⟩
      · rw [hd₁', hd₂'] at hdata
        have hh := (S.lvl_inj.1 hdata).2.1
        have h12 : h₁ = h₂ := by
          fin_cases h₁ <;> fin_cases h₂ <;> fin_cases f₁ <;>
            first | rfl | exact absurd hh (by decide)
        subst h12
        simp only [qval, hd₁, hd₂, S.e_lvl]
        fin_cases h₁ <;> rfl
      · rw [hd₁', hd₂'] at hdata
        have hx := (S.lvl_inj.1 hdata).1
        cases hx
      · rw [hd₁', hd₂'] at hdata
        have hx := (S.lvl_inj.1 hdata).1
        cases hx
      · simp only [qval, hd₁, hd₂, S.e_lvl]
    · exact (hA0 rfl).elim

end PullbackHelpers

end LAppSumChiAux

/-- On `chiSample`, `ordSideOp P R k s` coincides with `envRegOp s (ordProj k)` (since `chiInsOp`
acts as the identity on the environment registers, slot `s` still writes only labels of box
`P.pattern s`). -/
theorem ordSideOp_mulVec_chiSample_eq (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (ψ : In × R → ℂ) (s : Fin P.L) (r : SampleSeq P.L des) :
    ordSideOp P R k s *ᵥ chiSample P R S des VA VB ψ s r =
      envRegOp (X := Out × P.Junk) (R := R) s (ordProj k) *ᵥ chiSample P R S des VA VB ψ s r :=
  LAppSumChiAux.envRegOp_ordPairOp_mulVec_eq_ordProj s (P.pattern s)
    (LAppSumChiAux.devOut_wrong_side_zero P des r s (!P.pattern s)
      (LAppSumChiAux.finalWith_preIns_wrong_side_zero P VA VB ψ s (chiInsOp P S)))

end ChiDefs

/-! ### Suffix cancellation and pullback monotonicity (`[H18]` (2)) -/

section Pullback

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
  (hoL : oL.Lawful) (hrL : rL.Lawful)
  (des : Design (TC.Dat k))

/-- **Fiber cancellation after slot `s`** (`[H18]` (2)): for any contraction-free insertion `C`
immediately before slot `s` (taking `C = chiInsOp P S` gives `chiSample`, and `C = 1` gives
`recFinal`), summing `⟨J_s⁺(R)⟩_{o_s v_r}` over all records `r` sharing the prefix `r₀` on `j < s`
and having `r s = none` cancels all operations after slot `s` and leaves `2⁻¹` times the
expectation right after slot `s`. -/
theorem sum_fiber_JPlus_preIns_eq (a : ℝ)
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (s : Fin P.L) (C : CMatrix (Fin D × P.Mem))
    (r₀ : SampleSeq P.L des) (hr₀ : r₀ s = none) :
    let ℛ_out := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let ℛ_run := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      TC.Lens.empty rL TC.Lens.Lawful.empty hrL
    let v (r : SampleSeq P.L des) :=
      devOut P R (sampleDevice P.L des) r *ᵥ LC.finalWith P (preInsSlotOps P R VA VB s C) ψ
    let h_s := recHistory P des VA VB ψ r₀ s
    let x := LC.slotOp P R VA VB s *ᵥ
      ((C ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *ᵥ h_s)
    let o_run := envRegOp (X := Fin D × P.Mem) (R := R) s (ordPairOp (P.pattern s) 1)
    ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
          (∀ j : Fin P.L, (j : ℕ) < s → r j = r₀ j) ∧ r s = none),
        (star (ordSideOp P R k s *ᵥ v r) ⬝ᵥ
          (JiPlus ℛ_out des P.pattern a s r .ref *ᵥ (ordSideOp P R k s *ᵥ v r))).re =
      2⁻¹ * (star (o_run *ᵥ x) ⬝ᵥ
        (JiPlus ℛ_run des P.pattern a s r₀ .ref *ᵥ (o_run *ᵥ x))).re := by
  intro ℛ_out ℛ_run v h_s x o_run
  let C_w := Cu des P.pattern a s r₀
  let B : CMatrix (TC.Dat k × TC.Dat k) :=
    ((1 : CMatrix (TC.Dat k)) ⊗ₖ C_w) *
      (LC.bellProj (TC.Dat k) + (4 ^ k : ℂ)⁻¹ • 1) * ((1 : CMatrix (TC.Dat k)) ⊗ₖ C_w)
  let x₀ := LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s *ᵥ (o_run *ᵥ x)
  have hM_out : ∀ r, (∀ j : Fin P.L, (j : ℕ) < s → r j = r₀ j) →
      JiPlus ℛ_out des P.pattern a s r .ref =
        (calibScalar C_w : ℂ) • ℛ_out.op2 .ref (.slotIn s) B := by
    intro r hr
    have hdep : JiPlus ℛ_out des P.pattern a s r .ref = JiPlus ℛ_out des P.pattern a s r₀ .ref :=
      JiPlus_dependsBefore ℛ_out des P.pattern a s .ref r r₀ hr
    rw [hdep]; rfl
  have hM_run : JiPlus ℛ_run des P.pattern a s r₀ .ref =
      (calibScalar C_w : ℂ) • ℛ_run.op2 .ref (.slotIn s) B := rfl
  have hterm : ∀ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
      (∀ j : Fin P.L, (j : ℕ) < s → r j = r₀ j) ∧ r s = none),
      (star (ordSideOp P R k s *ᵥ v r) ⬝ᵥ
        (JiPlus ℛ_out des P.pattern a s r .ref *ᵥ (ordSideOp P R k s *ᵥ v r))).re =
      2⁻¹ * calibScalar C_w *
        (star (LAppSumChiAux.tailVec P des VA VB r s x₀ P.L) ⬝ᵥ
          (ℛ_run.op2 .ref (.slotIn s) B *ᵥ
            LAppSumChiAux.tailVec P des VA VB r s x₀ P.L)).re := by
    intro r hr
    rcases (Finset.mem_filter.1 hr).2 with ⟨hpref, hrs⟩
    have hv_eq : v r = LC.finalWith P (fun j =>
        envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des (r j)) *
          preInsSlotOps P R VA VB s C j) ψ :=
      LAppSumChiAux.devOut_finalWith_preIns_eq P des VA VB ψ s C r
    have hpush : ordSideOp P R k s *ᵥ v r =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
          (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ
            LAppSumChiAux.tailVec P des VA VB r s x₀ P.L) := by
      have hcomm_post :
          envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp (P.pattern s) 1) *
            LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) =
          LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *
            envRegOp (X := Fin D × P.Mem) (R := R) s (ordPairOp (P.pattern s) 1) :=
        (kron_one_mul_envRegOp P.post s (ordPairOp (P.pattern s) 1)).symm
      rw [hv_eq, LC.finalWith_def, ordSideOp, Matrix.mulVec_mulVec, hcomm_post,
        ← Matrix.mulVec_mulVec,
        LAppSumChiAux.tailVec_eq_ord_mulVec_dSlot P des VA VB ψ s C r₀ r hpref hrs P.L s.isLt,
        Matrix.mulVec_smul]
    rw [hpush, hM_out r hpref]
    simp only [Matrix.mulVec_smul, Matrix.smul_mulVec, star_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hconj_post :
        star (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ
            LAppSumChiAux.tailVec P des VA VB r s x₀ P.L) ⬝ᵥ
          (ℛ_out.op2 .ref (.slotIn s) B *ᵥ
            (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ
              LAppSumChiAux.tailVec P des VA VB r s x₀ P.L)) =
        star (LAppSumChiAux.tailVec P des VA VB r s x₀ P.L) ⬝ᵥ
          (ℛ_run.op2 .ref (.slotIn s) B *ᵥ LAppSumChiAux.tailVec P des VA VB r s x₀ P.L) := by
      calc star (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ
              LAppSumChiAux.tailVec P des VA VB r s x₀ P.L) ⬝ᵥ
            (ℛ_out.op2 .ref (.slotIn s) B *ᵥ
              (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ
                LAppSumChiAux.tailVec P des VA VB r s x₀ P.L))
          = (star (LAppSumChiAux.tailVec P des VA VB r s x₀ P.L) ᵥ*
              (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k))ᴴ) ⬝ᵥ
            (ℛ_out.op2 .ref (.slotIn s) B *ᵥ
              (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ
                LAppSumChiAux.tailVec P des VA VB r s x₀ P.L)) := by rw [Matrix.star_mulVec]
        _ = (star (LAppSumChiAux.tailVec P des VA VB r s x₀ P.L) ᵥ*
              ((LC.postOp P R (LC.Lab2 k) (LC.Lab2 k))ᴴ * ℛ_out.op2 .ref (.slotIn s) B)) ⬝ᵥ
            (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ
              LAppSumChiAux.tailVec P des VA VB r s x₀ P.L) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
        _ = star (LAppSumChiAux.tailVec P des VA VB r s x₀ P.L) ⬝ᵥ
            (((LC.postOp P R (LC.Lab2 k) (LC.Lab2 k))ᴴ * ℛ_out.op2 .ref (.slotIn s) B *
              LC.postOp P R (LC.Lab2 k) (LC.Lab2 k)) *ᵥ
                LAppSumChiAux.tailVec P des VA VB r s x₀ P.L) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = star (LAppSumChiAux.tailVec P des VA VB r s x₀ P.L) ⬝ᵥ
            (ℛ_run.op2 .ref (.slotIn s) B *ᵥ
              LAppSumChiAux.tailVec P des VA VB r s x₀ P.L) := by
            rw [LAppSumChiAux.postOp_conj_op2_ref_slotIn P oL rL hoL hrL s B]
    rw [hconj_post]
    have hsc : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        ((calibScalar C_w : ℂ) * (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
          (star (LAppSumChiAux.tailVec P des VA VB r s x₀ P.L) ⬝ᵥ
            (ℛ_run.op2 .ref (.slotIn s) B *ᵥ LAppSumChiAux.tailVec P des VA VB r s x₀ P.L)))) =
        (((2⁻¹ * calibScalar C_w : ℝ) : ℂ)) *
          (star (LAppSumChiAux.tailVec P des VA VB r s x₀ P.L) ⬝ᵥ
            (ℛ_run.op2 .ref (.slotIn s) B *ᵥ LAppSumChiAux.tailVec P des VA VB r s x₀ P.L)) := by
      set z : ℂ := star (LAppSumChiAux.tailVec P des VA VB r s x₀ P.L) ⬝ᵥ
        (ℛ_run.op2 .ref (.slotIn s) B *ᵥ LAppSumChiAux.tailVec P des VA VB r s x₀ P.L)
      have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((2⁻¹ : ℝ) : ℂ) := by
        rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast; rfl
      calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((calibScalar C_w : ℂ) * (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * z))
          = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
              (calibScalar C_w : ℂ) * z := by ring
        _ = ((2⁻¹ * calibScalar C_w : ℝ) : ℂ) * z := by rw [h2]; push_cast; ring
    rw [hsc, Complex.re_ofReal_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hx₀_bl : ∀ j : Fin P.L, (s : ℕ) < (j : ℕ) → ∀ ω, ω.2.2 j ≠ none → x₀ ω = 0 := by
    intro j hj ω hω
    obtain ⟨y, rf, κ⟩ := ω
    dsimp only [x₀]
    rw [LC.midOp_mulVec_apply]
    refine Finset.sum_eq_zero fun y' _ => ?_
    have hne : j ≠ s := fun h => by have := congrArg Fin.val h; omega
    have h1 : (o_run *ᵥ x) (y', rf, κ) = 0 := by
      rw [show o_run = _ from rfl, LAppSumChiAux.envRegOp_ordPairOp_one_mulVec_apply]
      split_ifs
      · show (LC.slotOp P R VA VB s *ᵥ ((C ⊗ₖ 1) *ᵥ h_s)) (y', rf, κ) = 0
        obtain ⟨d', m'⟩ := y'
        rw [LC.slotOp_mulVec_apply]
        cases κ s with
        | none => simp
        | some l =>
          simp only [Option.elim_some]
          have hsum : ∑ y'', P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l d' y'' *
              ((C ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *ᵥ h_s)
                ((y'', m'), rf, Function.update κ s none) = 0 :=
            Finset.sum_eq_zero fun y'' _ => by
              have hkc : ((C ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *ᵥ h_s)
                  ((y'', m'), rf, Function.update κ s none) = 0 := by
                simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
                  Fintype.sum_prod_type]
                refine Finset.sum_eq_zero fun d'' _ => Finset.sum_eq_zero fun m'' _ => ?_
                rw [Finset.sum_eq_single rf]
                · rw [Finset.sum_eq_single (Function.update κ s none)]
                  · have hbl_h : h_s ((d'', m''), rf, Function.update κ s none) = 0 :=
                      devHistory_blank P (sampleDevice P.L des) VA VB ψ r₀ (t := (s : ℕ)) (j := j)
                        (by omega) (by dsimp only; rw [Function.update_of_ne hne]; exact hω)
                    simp [hbl_h]
                  · intro κ' _ hκ'; simp [Ne.symm hκ']
                  · intro h; exact (h (Finset.mem_univ _)).elim
                · intro r' _ hr'; simp [Ne.symm hr']
                · intro h; exact (h (Finset.mem_univ _)).elim
              rw [hkc, mul_zero]
          exact hsum
      · rfl
    rw [h1, mul_zero]
  have hfib_eq : Finset.univ.filter (fun r : SampleSeq P.L des =>
      (∀ j : Fin P.L, (j : ℕ) < s → r j = r₀ j) ∧ r s = none) =
    Finset.univ.filter (fun r : SampleSeq P.L des =>
      (∀ j : Fin P.L, (j : ℕ) < s → r j = r₀ j) ∧ r s = none ∧
      (∀ j : Fin P.L, (s : ℕ) + 1 + (P.L - ((s : ℕ) + 1)) ≤ (j : ℕ) → r j = r₀ j)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2, fun j hj => absurd j.isLt (by omega)⟩
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
  have htail := LAppSumChiAux.sum_fiber_tailVec_eq P des rL hrL VA VB hA hB s r₀ hr₀ B hx₀_bl
    (P.L - ((s : ℕ) + 1)) (by omega)
  rw [show (s : ℕ) + 1 + (P.L - ((s : ℕ) + 1)) = P.L by omega] at hfib_eq htail
  rw [hfib_eq, htail]
  rw [hM_run, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hconj_mid :
      star x₀ ⬝ᵥ (ℛ_run.op2 .ref (.slotIn s) B *ᵥ x₀) =
      star (o_run *ᵥ x) ⬝ᵥ (ℛ_run.op2 .ref (.slotIn s) B *ᵥ (o_run *ᵥ x)) := by
    let v₀ : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ := o_run *ᵥ x
    change star (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s *ᵥ v₀) ⬝ᵥ
        (ℛ_run.op2 .ref (.slotIn s) B *ᵥ (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s *ᵥ v₀)) =
      star v₀ ⬝ᵥ (ℛ_run.op2 .ref (.slotIn s) B *ᵥ v₀)
    calc star (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s *ᵥ v₀) ⬝ᵥ
            (ℛ_run.op2 .ref (.slotIn s) B *ᵥ
              (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s *ᵥ v₀))
        = (star v₀ ᵥ* (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s)ᴴ) ⬝ᵥ
            (ℛ_run.op2 .ref (.slotIn s) B *ᵥ
              (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s *ᵥ v₀)) := by
          rw [Matrix.star_mulVec]
      _ = (star v₀ ᵥ*
            ((LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s)ᴴ * ℛ_run.op2 .ref (.slotIn s) B)) ⬝ᵥ
            (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s *ᵥ v₀) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      _ = star v₀ ⬝ᵥ
            (((LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s)ᴴ * ℛ_run.op2 .ref (.slotIn s) B *
              LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s) *ᵥ v₀) := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = star v₀ ⬝ᵥ (ℛ_run.op2 .ref (.slotIn s) B *ᵥ v₀) := by
          rw [LAppSumChiAux.midOp_conj_op2_ref_slotIn P rL hrL s s B]
  rw [hconj_mid]
  ring

/-- **One-slot pullback inequality at box `A`** (`[H18]` (2)): for any PSD matrix `C_w` on
`Dat k`, any `A`-slot `s`, and any vector `h` blank at register `s`, pulling
`o_s sampleJPlus(R, u_s, C_w) o_s` back through `slotOp s` (with `boxA2` at `τ = 0`) yields a PSD
operator diagonal in the input path and qubit `h`, so inserting `Π_0 Z_h` before slot `s` cannot
increase the expectation. -/
theorem pullback_JPlus_chi_le (S : TC.Sectors k D) {p : ℝ} (hp : p ≤ 1)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k)
    (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) {s : Fin P.L} (hs : P.pattern s = false)
    {C_w : CMatrix (TC.Dat k)} (hCw : C_w.PosSemidef)
    {h : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ} (hh : ∀ ω, ω.2.2 s ≠ none → h ω = 0) :
    let ℛ_run := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      TC.Lens.empty rL TC.Lens.Lawful.empty hrL
    let S_s := LC.slotOp P R (LC.boxA2 S p 0 H Y θ) VB s
    let Q := chiInsOp P S ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    let o_run := envRegOp (X := Fin D × P.Mem) (R := R) s (ordPairOp false 1)
    (star (o_run *ᵥ (S_s *ᵥ (Q *ᵥ h))) ⬝ᵥ
        (sampleJPlus ℛ_run .ref (.slotIn s) C_w *ᵥ (o_run *ᵥ (S_s *ᵥ (Q *ᵥ h))))).re ≤
      (star (o_run *ᵥ (S_s *ᵥ h)) ⬝ᵥ
        (sampleJPlus ℛ_run .ref (.slotIn s) C_w *ᵥ (o_run *ᵥ (S_s *ᵥ h)))).re := by
  intro ℛ_run S_s Q o_run
  have hQ_herm : Qᴴ = Q := by
    show (chiInsOp P S ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))))ᴴ = _
    rw [Matrix.conjTranspose_kronecker, (chiInsOp_isHermitian P S).eq, Matrix.conjTranspose_one]
  have hQ_sq : Q * Q = (S.pathProj .zero ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
      (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) := by
    simp only [Q, ← Matrix.mul_kronecker_mul, chiInsOp_mul_self, Matrix.mul_one]
  have hQ_sq_herm : (Q * Q)ᴴ = Q * Q := by
    rw [Matrix.conjTranspose_mul, hQ_herm]
  have hQ_sq_idem : (Q * Q) * (Q * Q) = Q * Q := by
    simp only [hQ_sq, ← Matrix.mul_kronecker_mul, S.pathProj_mul_pathProj_self, Matrix.mul_one]
  let C_B : CMatrix (TC.Dat k × TC.Dat k) :=
    ((1 : CMatrix (TC.Dat k)) ⊗ₖ C_w) *
      (LC.bellProj (TC.Dat k) + (4 ^ k : ℂ)⁻¹ • 1) * ((1 : CMatrix (TC.Dat k)) ⊗ₖ C_w)
  let M := o_runᴴ * ℛ_run.op2 .ref (.slotIn s) C_B * o_run
  let A := LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s * (S_sᴴ * M * S_s) *
    LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s
  have hbh : LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s *ᵥ h = h := by
    funext ω; rw [LC.blankProj_mulVec_apply]; split_ifs with hw <;> [rfl; exact (hh ω hw).symm]
  have hQbh : LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s *ᵥ (Q *ᵥ h) = Q *ᵥ h := by
    have hcomm : Commute (LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s) Q := by
      show _ * _ = _ * _
      ext ω' ω
      dsimp only [Q]
      rw [LC.blankProj, Matrix.diagonal_mul, Matrix.mul_diagonal,
        LAppSumChiAux.chiQ_apply P S ω' ω]
      by_cases heq : ω' = ω
      · subst heq; ring
      · simp [heq]
    rw [Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec, hbh]
  have hJ_eq : sampleJPlus ℛ_run .ref (.slotIn s) C_w =
      (calibScalar C_w : ℂ) • ℛ_run.op2 .ref (.slotIn s) C_B := rfl
  have hA_psd : ((calibScalar C_w : ℂ) • A).PosSemidef := by
    have hM_psd : ((calibScalar C_w : ℂ) • M).PosSemidef := by
      have hJ_psd : (sampleJPlus ℛ_run .ref (.slotIn s) C_w).PosSemidef :=
        sampleJPlus_posSemidef ℛ_run (by simp) hCw
      have : (calibScalar C_w : ℂ) • M = o_runᴴ * sampleJPlus ℛ_run .ref (.slotIn s) C_w * o_run := by
        simp only [M, hJ_eq, Matrix.mul_smul, Matrix.smul_mul]
      rw [this]
      exact hJ_psd.conjTranspose_mul_mul_same o_run
    have : (calibScalar C_w : ℂ) • A =
        (S_s * LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s)ᴴ *
          ((calibScalar C_w : ℂ) • M) *
          (S_s * LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s) := by
      simp only [A, Matrix.conjTranspose_mul, LC.blankProj_conjTranspose, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc]
    rw [this]
    exact hM_psd.conjTranspose_mul_mul_same _
  have hcomm_QA : Commute Q A :=
    LAppSumChiAux.commute_chiQ_pullback_op2 P rL hrL S p H Y θ VB hs C_B
  have hdiff_psd : ((calibScalar C_w : ℂ) • A - Qᴴ * ((calibScalar C_w : ℂ) • A) * Q).PosSemidef := by
    let P_compl := (1 : CMatrix (LC.Omega P R (LC.Lab2 k) (LC.Lab2 k))) - Q * Q
    have hPc_herm : P_complᴴ = P_compl := by
      simp only [P_compl, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ_sq_herm]
    have hPc_idem : P_compl * P_compl = P_compl := by
      simp only [P_compl, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        hQ_sq_idem, sub_self, sub_zero]
    have hPc_comm : Commute P_compl ((calibScalar C_w : ℂ) • A) :=
      (Commute.one_left _).sub_left ((hcomm_QA.mul_left hcomm_QA).smul_right _)
    have hEq : (calibScalar C_w : ℂ) • A - Qᴴ * ((calibScalar C_w : ℂ) • A) * Q =
        P_complᴴ * ((calibScalar C_w : ℂ) • A) * P_compl := by
      calc (calibScalar C_w : ℂ) • A - Qᴴ * ((calibScalar C_w : ℂ) • A) * Q
          = (calibScalar C_w : ℂ) • A - ((calibScalar C_w : ℂ) • A) * (Q * Q) := by
              rw [hQ_herm, (hcomm_QA.smul_right _).eq, Matrix.mul_assoc]
        _ = ((calibScalar C_w : ℂ) • A) * P_compl := by
              simp only [P_compl, Matrix.mul_sub, Matrix.mul_one]
        _ = ((calibScalar C_w : ℂ) • A) * (P_compl * P_compl) := by rw [hPc_idem]
        _ = P_complᴴ * ((calibScalar C_w : ℂ) • A) * P_compl := by
              rw [hPc_herm, ← Matrix.mul_assoc, ← hPc_comm.eq]
    rw [hEq]
    exact hA_psd.conjTranspose_mul_mul_same P_compl
  have hnonneg : 0 ≤ (star h ⬝ᵥ
      (((calibScalar C_w : ℂ) • A - Qᴴ * ((calibScalar C_w : ℂ) • A) * Q) *ᵥ h)).re :=
    (Complex.le_def.1 (hdiff_psd.dotProduct_mulVec_nonneg h)).1
  have hA_quad : ∀ u : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ,
      LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s *ᵥ u = u →
      star (o_run *ᵥ (S_s *ᵥ u)) ⬝ᵥ
          (sampleJPlus ℛ_run .ref (.slotIn s) C_w *ᵥ (o_run *ᵥ (S_s *ᵥ u))) =
        star u ⬝ᵥ (((calibScalar C_w : ℂ) • A) *ᵥ u) := by
    intro u hub
    calc star (o_run *ᵥ (S_s *ᵥ u)) ⬝ᵥ
            (sampleJPlus ℛ_run .ref (.slotIn s) C_w *ᵥ (o_run *ᵥ (S_s *ᵥ u)))
        = star (o_run *ᵥ (S_s *ᵥ (LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s *ᵥ u))) ⬝ᵥ
            (((calibScalar C_w : ℂ) • ℛ_run.op2 .ref (.slotIn s) C_B) *ᵥ
              (o_run *ᵥ (S_s *ᵥ (LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s *ᵥ u)))) := by
            rw [hub, hJ_eq]
      _ = star ((o_run * (S_s * LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s)) *ᵥ u) ⬝ᵥ
            (((calibScalar C_w : ℂ) • ℛ_run.op2 .ref (.slotIn s) C_B) *ᵥ
              ((o_run * (S_s * LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s)) *ᵥ u)) := by
            simp only [Matrix.mulVec_mulVec]
      _ = (star u ᵥ* (o_run * (S_s * LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s))ᴴ) ⬝ᵥ
            (((calibScalar C_w : ℂ) • ℛ_run.op2 .ref (.slotIn s) C_B) *ᵥ
              ((o_run * (S_s * LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s)) *ᵥ u)) := by
            rw [Matrix.star_mulVec]
      _ = (star u ᵥ* ((o_run * (S_s * LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s))ᴴ *
              ((calibScalar C_w : ℂ) • ℛ_run.op2 .ref (.slotIn s) C_B))) ⬝ᵥ
            ((o_run * (S_s * LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s)) *ᵥ u) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      _ = star u ⬝ᵥ
            (((o_run * (S_s * LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s))ᴴ *
              ((calibScalar C_w : ℂ) • ℛ_run.op2 .ref (.slotIn s) C_B) *
              (o_run * (S_s * LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s))) *ᵥ u) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = star u ⬝ᵥ (((calibScalar C_w : ℂ) • A) *ᵥ u) := by
            congr 2
            simp only [A, M, Matrix.conjTranspose_mul, LC.blankProj_conjTranspose,
              Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hlhs : (star (o_run *ᵥ (S_s *ᵥ (Q *ᵥ h))) ⬝ᵥ
        (sampleJPlus ℛ_run .ref (.slotIn s) C_w *ᵥ (o_run *ᵥ (S_s *ᵥ (Q *ᵥ h))))).re =
      (star h ⬝ᵥ ((Qᴴ * ((calibScalar C_w : ℂ) • A) * Q) *ᵥ h)).re := by
    congr 1
    rw [hA_quad (Q *ᵥ h) hQbh]
    calc star (Q *ᵥ h) ⬝ᵥ (((calibScalar C_w : ℂ) • A) *ᵥ (Q *ᵥ h))
        = (star h ᵥ* Qᴴ) ⬝ᵥ (((calibScalar C_w : ℂ) • A) *ᵥ (Q *ᵥ h)) := by rw [Matrix.star_mulVec]
      _ = (star h ᵥ* (Qᴴ * ((calibScalar C_w : ℂ) • A))) ⬝ᵥ (Q *ᵥ h) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      _ = star h ⬝ᵥ ((Qᴴ * ((calibScalar C_w : ℂ) • A) * Q) *ᵥ h) := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have hrhs : (star (o_run *ᵥ (S_s *ᵥ h)) ⬝ᵥ
        (sampleJPlus ℛ_run .ref (.slotIn s) C_w *ᵥ (o_run *ᵥ (S_s *ᵥ h)))).re =
      (star h ⬝ᵥ (((calibScalar C_w : ℂ) • A) *ᵥ h)).re := by
    congr 1
    exact hA_quad h hbh
  rw [hlhs, hrhs]
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hnonneg
  linarith

/-- **Global `J_s⁺(R)` domination `∑_{r, s} ⟨J_s⁺(R)⟩_{o_s χ_s} ≤ ∑_{r, s} ⟨J_s⁺(R)⟩_{o_s v_r}`**
(`[H18]` (2)) over any mask of `A`-slots (`∀ s, mask s = true → P.pattern s = false`). -/
theorem sum_JPlus_chi_le_rec (S : TC.Sectors k D) (a : ℝ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (θ : LC.Theta2 k) (ψ : In × R → ℂ)
    (mask : Fin P.L → Bool) (hmask : ∀ s, mask s = true → P.pattern s = false) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    ∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
        (star (ordSideOp P R k s *ᵥ
            chiSample P R S des (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) ψ s r) ⬝ᵥ
          (JiPlus ℛ des P.pattern a s r .ref *ᵥ
            (ordSideOp P R k s *ᵥ
              chiSample P R S des (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) ψ s r))).re ≤
      ∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
        (star (ordSideOp P R k s *ᵥ
            recFinal P des (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) ψ r) ⬝ᵥ
          (JiPlus ℛ des P.pattern a s r .ref *ᵥ
            (ordSideOp P R k s *ᵥ
              recFinal P des (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) ψ r))).re := by
  intro ℛ
  let VA := LC.boxA2 S p 0 0 0 θ
  let VB := LC.boxB2 S θ
  have hA : VAᴴ * VA = 1 := LC.boxA2_iso S hp (by simp) 0 0 θ
  have hB : VBᴴ * VB = 1 := LC.boxB2_iso S θ
  have hswap : ∀ (F : SampleSeq P.L des → Fin P.L → ℝ),
      ∑ r : SampleSeq P.L des,
        ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none), F r s =
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true),
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none), F r s := by
    intro F
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hm : mask s = true <;> simp [hm]
  rw [hswap, hswap]
  refine Finset.sum_le_sum fun s hs => ?_
  have hpat : P.pattern s = false := hmask s (Finset.mem_filter.1 hs).2
  let pref (r : SampleSeq P.L des) : SampleSeq P.L des :=
    fun j => if (j : ℕ) < s then r j else none
  have hpart : ∀ (F : SampleSeq P.L des → ℝ),
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none), F r =
      ∑ r₀ ∈ (Finset.univ.filter (fun r : SampleSeq P.L des => r s = none)).image pref,
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
            (∀ j : Fin P.L, (j : ℕ) < s → r j = r₀ j) ∧ r s = none), F r := by
    intro F
    rw [← Finset.sum_fiberwise_of_maps_to (g := pref)
      (fun r hr => Finset.mem_image_of_mem pref hr)]
    refine Finset.sum_congr rfl fun r₀ hr₀ => Finset.sum_congr ?_ (fun _ _ => rfl)
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.1 hr₀
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hrs, hpr⟩
      exact ⟨fun j hj => by
        have h := congrFun hpr j
        change (if (j : ℕ) < s then r j else none) =
          (if (j : ℕ) < s then r₁ j else none) at h
        rw [if_pos hj, if_pos hj] at h
        change r j = (if (j : ℕ) < s then r₁ j else none)
        rw [if_pos hj]
        exact h, hrs⟩
    · rintro ⟨h1, hrs⟩
      refine ⟨hrs, ?_⟩
      funext j
      change (if (j : ℕ) < s then r j else none) =
        (if (j : ℕ) < s then r₁ j else none)
      by_cases hj : (j : ℕ) < s
      · rw [if_pos hj, if_pos hj]
        have h := h1 j hj
        change r j = (if (j : ℕ) < s then r₁ j else none) at h
        rwa [if_pos hj] at h
      · rw [if_neg hj, if_neg hj]
  rw [hpart, hpart]
  refine Finset.sum_le_sum fun r₀ hr₀_mem => ?_
  have hr₀ : r₀ s = none := by
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.1 hr₀_mem
    simp [pref]
  have hL := sum_fiber_JPlus_preIns_eq P oL rL hoL hrL des a VA VB hA hB ψ s (chiInsOp P S) r₀ hr₀
  have hR := sum_fiber_JPlus_preIns_eq P oL rL hoL hrL des a VA VB hA hB ψ s 1 r₀ hr₀
  have hpre1 : ∀ r, devOut P R (sampleDevice P.L des) r *ᵥ
        LC.finalWith P (preInsSlotOps P R VA VB s 1) ψ = recFinal P des VA VB ψ r := by
    intro r
    have hops : preInsSlotOps P R VA VB s 1 = LC.slotOp P R VA VB := by
      funext j; simp [preInsSlotOps]
    rw [hops]
    exact (devFinal_eq P (sampleDevice P.L des) VA VB ψ r).symm
  dsimp only at hL hR
  simp_rw [hpre1, Matrix.one_kronecker_one, Matrix.one_mulVec] at hR
  have hgoal :
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
          (∀ j : Fin P.L, (j : ℕ) < s → r j = r₀ j) ∧ r s = none),
        (star (ordSideOp P R k s *ᵥ
            (devOut P R (sampleDevice P.L des) r *ᵥ
              LC.finalWith P (preInsSlotOps P R VA VB s (chiInsOp P S)) ψ)) ⬝ᵥ
          (JiPlus (TC.Regs.cfg oL rL hoL hrL) des P.pattern a s r .ref *ᵥ
            (ordSideOp P R k s *ᵥ
              (devOut P R (sampleDevice P.L des) r *ᵥ
                LC.finalWith P (preInsSlotOps P R VA VB s (chiInsOp P S)) ψ)))).re ≤
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
          (∀ j : Fin P.L, (j : ℕ) < s → r j = r₀ j) ∧ r s = none),
        (star (ordSideOp P R k s *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
          (JiPlus (TC.Regs.cfg oL rL hoL hrL) des P.pattern a s r .ref *ᵥ
            (ordSideOp P R k s *ᵥ recFinal P des VA VB ψ r))).re := by
    rw [hL, hR]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    have hpb := pullback_JPlus_chi_le P rL hrL S hp.2 0 0 θ VB hpat
      (Cu_posDef des P.pattern a s r₀).posSemidef (recHistory_blank P des VA VB ψ r₀ s)
    dsimp only at hpb
    have hpat_o : envRegOp (X := Fin D × P.Mem) (R := R) s (ordPairOp (k := k) (P.pattern s) 1) =
        envRegOp (X := Fin D × P.Mem) (R := R) s (ordPairOp (k := k) false 1) := by rw [hpat]
    rw [hpat_o]
    exact hpb
  exact hgoal

end Pullback

/-! ### Main bounds: `eq:sumchi` (`[H18]`) -/

section SumChi

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
  (hoL : oL.Lawful) (hrL : rL.Lawful)
  (des : Design (TC.Dat k)) (S : TC.Sectors k D)

/-- **Parameterized squared-norm `eq:sumchi`** (`[H18]` (1)–(3)): combines `coherent_rowsign_J`,
`sum_JPlus_chi_le_rec`, and `coherent_counts_JPlus` for any good-sample parameter `K ≥ 40` with
`K * cs.lam ≤ 1 / 4` and any mask supported on `A`-slots. -/
theorem sum_chi_sq_le_of_K {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) {K : ℝ} (hK : 40 ≤ K) (hKlam : K * cs.lam ≤ 1 / 4)
    (θ : LC.Theta2 k) (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (mask : Fin P.L → Bool) (hmask : ∀ s, mask s = true → P.pattern s = false) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let I := Finset.univ.filter fun s : Fin P.L => mask s = true
    let A_K : ℝ := 384 / cs.lam + 1248 * K + 145776
    let B_K : ℝ := 192 / cs.lam + 624 * K + 72504
    ∑ r, ∑ ω,
        ‖(∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
            (2 : ℂ) • (Ji ℛ des P.pattern HP.a s r .ref *ᵥ
              (ordSideOp P R k s *ᵥ
                chiSample P R S des (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) ψ s r))) ω‖ ^ 2 ≤
      4 * (A_K * B_K * HP.b ^ 2 +
        (A_K * 5856 * HP.b + 1317600 * (I.card : ℝ) ^ 2) * Real.exp (-(K / 32) * HP.b)) := by
  intro ℛ I A_K B_K
  let VA := LC.boxA2 S HP.p 0 0 0 θ
  let VB := LC.boxB2 S θ
  have hp : HP.p ∈ Set.Icc (0 : ℝ) 1 := ⟨HP.p_pos.le, HP.p_le_half.trans (by norm_num)⟩
  have hA : VAᴴ * VA = 1 := LC.boxA2_iso S hp (by simp) 0 0 θ
  have hB : VBᴴ * VB = 1 := LC.boxB2_iso S θ
  let w (r : SampleSeq P.L des) :=
    ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
      Ji ℛ des P.pattern HP.a s r .ref *ᵥ
        (ordSideOp P R k s *ᵥ chiSample P R S des VA VB ψ s r)
  have hpull4 : ∑ r, ∑ ω,
      ‖(∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
          (2 : ℂ) • (Ji ℛ des P.pattern HP.a s r .ref *ᵥ
            (ordSideOp P R k s *ᵥ chiSample P R S des VA VB ψ s r))) ω‖ ^ 2 =
      4 * ∑ r, ∑ ω, ‖w r ω‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.smul_sum]
    change ‖((2 : ℂ) • w r) ω‖ ^ 2 = 4 * ‖w r ω‖ ^ 2
    simp [Pi.smul_apply, mul_pow]
    norm_num
  rw [hpull4]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 4)
  let z (s : Fin P.L) : CoherentSummand P R des := chiSummand P R S des VA VB hA hB ψ hψ s
  have h1 := coherent_rowsign_J P oL rL hoL hrL des HP hL hK hKlam mask
    (Y := .ref) (fun j _ => by simp) z (q := 0) (fun s _ => by simp [z])
  dsimp only at h1
  simp only [Nat.cast_zero, mul_zero, add_zero, z, chiSummand_vec, chiSummand_normBound,
    one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, ← sq] at h1
  have h2 := sum_JPlus_chi_le_rec P oL rL hoL hrL des S HP.a hp θ ψ mask hmask
  dsimp only at h2
  let ξ (_ : PUnit.{1}) : CoherentSummand P R des :=
    CoherentSummand.ofPlain P R des VA VB hA hB ψ hψ
  have h3 := coherent_counts_JPlus P oL rL hoL hrL des HP hL hK hKlam mask
    (Y := .ref) (fun j _ => by simp) ({PUnit.unit} : Finset PUnit.{1}) ξ (q := 0)
    (fun _ _ => by simp [ξ, CoherentSummand.ofPlain])
  dsimp only at h3
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul,
    Nat.cast_zero, mul_zero, add_zero, ξ, CoherentSummand.ofPlain_vec] at h3
  have hnorm1 : ∑ r : SampleSeq P.L des, ∑ ω, ‖recFinal P des VA VB ψ r ω‖ ^ 2 = 1 := by
    change ∑ r, devMass P (sampleDevice P.L des) VA VB ψ r = 1
    rw [devMass_sum P (sampleDevice P.L des) VA VB hA hB ψ, hψ]
  have hnb1 : (CoherentSummand.ofPlain P R des VA VB hA hB ψ hψ).normBound = 1 := rfl
  rw [hnorm1, hnb1, mul_one, one_pow, mul_one] at h3
  have hA_nonneg : 0 ≤ A_K * HP.b := by
    have : 0 < cs.lam := cs.lam_pos
    have : 0 < HP.b := HP.b_pos
    dsimp only [A_K]
    positivity
  calc ∑ r, ∑ ω, ‖w r ω‖ ^ 2
      ≤ A_K * HP.b * ∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
          (star (ordSideOp P R k s *ᵥ chiSample P R S des VA VB ψ s r) ⬝ᵥ
            (JiPlus ℛ des P.pattern HP.a s r .ref *ᵥ
              (ordSideOp P R k s *ᵥ chiSample P R S des VA VB ψ s r))).re +
        1317600 * (I.card : ℝ) ^ 2 * Real.exp (-(K / 32) * HP.b) := h1
    _ ≤ A_K * HP.b * (B_K * HP.b + 5856 * Real.exp (-(K / 32) * HP.b)) +
        1317600 * (I.card : ℝ) ^ 2 * Real.exp (-(K / 32) * HP.b) := by
          gcongr
          exact h2.trans h3
    _ = A_K * B_K * HP.b ^ 2 +
        (A_K * 5856 * HP.b + 1317600 * (I.card : ℝ) ^ 2) * Real.exp (-(K / 32) * HP.b) := by ring

/-- **Squared-norm `eq:sumchi`** (`[H18]`): specializing `sum_chi_sq_le_of_K` to `K = 192`
(requiring `cs.lam ≤ 1 / 768`) absorbs the exponential error completely into
`(1624000 / cs.lam²) b²`. -/
theorem sum_chi_sq_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 768)
    (θ : LC.Theta2 k) (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (mask : Fin P.L → Bool) (hmask : ∀ s, mask s = true → P.pattern s = false) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    ∑ r, ∑ ω,
        ‖(∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
            (2 : ℂ) • (Ji ℛ des P.pattern HP.a s r .ref *ᵥ
              (ordSideOp P R k s *ᵥ
                chiSample P R S des (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) ψ s r))) ω‖ ^ 2 ≤
      (1624000 / cs.lam ^ 2) * HP.b ^ 2 := by
  intro ℛ
  have hKlam : (192 : ℝ) * cs.lam ≤ 1 / 4 := by linarith
  have h0 := sum_chi_sq_le_of_K P oL rL hoL hrL des S HP hL (K := 192) (by norm_num) hKlam
    θ ψ hψ mask hmask
  dsimp only at h0
  refine h0.trans ?_
  set I := Finset.univ.filter fun s : Fin P.L => mask s = true
  set A_K : ℝ := 384 / cs.lam + 1248 * 192 + 145776
  set B_K : ℝ := 192 / cs.lam + 624 * 192 + 72504
  have hlam0 : 0 < cs.lam := cs.lam_pos
  have hb1 : 1 ≤ HP.b := HP.one_le_b
  have hb0 : 0 < HP.b := HP.b_pos
  have hA_le : A_K ≤ 900 / cs.lam := by
    dsimp only [A_K]
    rw [le_div_iff₀ hlam0, add_mul, add_mul, div_mul_cancel₀ _ hlam0.ne']
    linarith
  have hB_le : B_K ≤ 450 / cs.lam := by
    dsimp only [B_K]
    rw [le_div_iff₀ hlam0, add_mul, add_mul, div_mul_cancel₀ _ hlam0.ne']
    linarith
  have hA0 : 0 ≤ A_K := by dsimp only [A_K]; positivity
  have hB0 : 0 ≤ B_K := by dsimp only [B_K]; positivity
  have hAB : A_K * B_K * HP.b ^ 2 ≤ (405000 / cs.lam ^ 2) * HP.b ^ 2 := by
    have hmul : A_K * B_K ≤ (900 / cs.lam) * (450 / cs.lam) :=
      mul_le_mul hA_le hB_le hB0 (by positivity)
    calc A_K * B_K * HP.b ^ 2
        ≤ (900 / cs.lam) * (450 / cs.lam) * HP.b ^ 2 :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = (405000 / cs.lam ^ 2) * HP.b ^ 2 := by ring
  have hexp : Real.exp (-(192 / 32) * HP.b) ≤ (64 * HP.b ^ 6)⁻¹ := by
    have hsum := Real.sum_le_exp_of_nonneg (x := 6 * HP.b) (by positivity) 7
    have hterm : (6 * HP.b) ^ 6 / (Nat.factorial 6 : ℝ) ≤
        ∑ i ∈ Finset.range 7, (6 * HP.b) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => (6 * HP.b) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.2 (by omega))
    have h64 : 64 * HP.b ^ 6 ≤ (6 * HP.b) ^ 6 / (Nat.factorial 6 : ℝ) := by
      have : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [this]; nlinarith [pow_nonneg hb0.le 6]
    have hpos : 0 < 64 * HP.b ^ 6 := by positivity
    rw [show -(192 / 32 : ℝ) * HP.b = -(6 * HP.b) by norm_num, Real.exp_neg]
    exact inv_anti₀ hpos (h64.trans (hterm.trans hsum))
  have hcard_sq : (I.card : ℝ) ^ 2 ≤ 4 * HP.b ^ 6 := by
    have hc1 : I.card ≤ P.L := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin P.L)) (fun s => mask s = true)
    have hc2 : (I.card : ℝ) ≤ 2 * HP.b ^ 3 :=
      calc (I.card : ℝ) ≤ (P.L : ℝ) := by exact_mod_cast hc1
        _ ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
        _ ≤ 2 * HP.b ^ 3 := by linarith [HP.m_le_b_cube]
    calc (I.card : ℝ) ^ 2 ≤ (2 * HP.b ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hc2 2
      _ = 4 * HP.b ^ 6 := by ring
  have hterm1 : A_K * 5856 * HP.b * Real.exp (-(192 / 32) * HP.b) ≤
      (108 / cs.lam ^ 2) * HP.b ^ 2 := by
    have hb7 : 1 ≤ HP.b ^ 7 := one_le_pow₀ hb1
    calc A_K * 5856 * HP.b * Real.exp (-(192 / 32) * HP.b)
        ≤ (900 / cs.lam) * 5856 * HP.b * (64 * HP.b ^ 6)⁻¹ := by
            refine mul_le_mul ?_ hexp (Real.exp_pos _).le (by positivity)
            exact mul_le_mul_of_nonneg_right (by linarith) hb0.le
      _ = (82350 / cs.lam) * (HP.b ^ 2 / HP.b ^ 7) := by
            field_simp [hb0.ne', hlam0.ne']; ring
      _ ≤ (82350 / cs.lam) * HP.b ^ 2 := by
            gcongr
            exact div_le_self (by positivity) hb7
      _ ≤ (108 / cs.lam ^ 2) * HP.b ^ 2 := by
            have hcoef : 82350 / cs.lam ≤ 108 / cs.lam ^ 2 := by
              rw [div_le_div_iff₀ hlam0 (by positivity)]
              nlinarith
            exact mul_le_mul_of_nonneg_right hcoef (by positivity)
  have hterm2 : 1317600 * (I.card : ℝ) ^ 2 * Real.exp (-(192 / 32) * HP.b) ≤
      (1 / cs.lam ^ 2) * HP.b ^ 2 := by
    have hb2 : 1 ≤ HP.b ^ 2 := one_le_pow₀ hb1
    calc 1317600 * (I.card : ℝ) ^ 2 * Real.exp (-(192 / 32) * HP.b)
        ≤ 1317600 * (4 * HP.b ^ 6) * (64 * HP.b ^ 6)⁻¹ := by
            refine mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)
      _ = 82350 := by field_simp [hb0.ne']; ring
      _ ≤ 1 / cs.lam ^ 2 := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith
      _ ≤ (1 / cs.lam ^ 2) * HP.b ^ 2 := le_mul_of_one_le_right (by positivity) hb2
  have hcomb : A_K * B_K * HP.b ^ 2 +
      (A_K * 5856 * HP.b + 1317600 * (I.card : ℝ) ^ 2) * Real.exp (-(192 / 32) * HP.b) ≤
      (406000 / cs.lam ^ 2) * HP.b ^ 2 := by
    have hadd : (A_K * 5856 * HP.b + 1317600 * (I.card : ℝ) ^ 2) * Real.exp (-(192 / 32) * HP.b) =
        A_K * 5856 * HP.b * Real.exp (-(192 / 32) * HP.b) +
        1317600 * (I.card : ℝ) ^ 2 * Real.exp (-(192 / 32) * HP.b) := by ring
    rw [hadd]
    have hfac : 0 ≤ HP.b ^ 2 / cs.lam ^ 2 := by positivity
    calc A_K * B_K * HP.b ^ 2 +
            (A_K * 5856 * HP.b * Real.exp (-(192 / 32) * HP.b) +
              1317600 * (I.card : ℝ) ^ 2 * Real.exp (-(192 / 32) * HP.b))
        ≤ (405000 / cs.lam ^ 2) * HP.b ^ 2 +
            ((108 / cs.lam ^ 2) * HP.b ^ 2 + (1 / cs.lam ^ 2) * HP.b ^ 2) :=
          add_le_add hAB (add_le_add hterm1 hterm2)
      _ = 405109 * (HP.b ^ 2 / cs.lam ^ 2) := by ring
      _ ≤ 406000 * (HP.b ^ 2 / cs.lam ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) hfac
      _ = (406000 / cs.lam ^ 2) * HP.b ^ 2 := by ring
  calc 4 * (A_K * B_K * HP.b ^ 2 +
          (A_K * 5856 * HP.b + 1317600 * (I.card : ℝ) ^ 2) * Real.exp (-(192 / 32) * HP.b))
      ≤ 4 * ((406000 / cs.lam ^ 2) * HP.b ^ 2) := mul_le_mul_of_nonneg_left hcomb (by norm_num)
    _ = (1624000 / cs.lam ^ 2) * HP.b ^ 2 := by ring

/-- **`sum_chi_le`** (plan §5.4, `[H18]`, `eq:sumchi`):
`‖∑_{s ∈ unsampledOrd} 2 J_s(R) χ_s‖₂ ≤ (1275 / cs.lam) b`, pointwise for every `θ : LC.Theta2 k`
(and hence also in `L²(haar2 k)`). -/
theorem sum_chi_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 768)
    (θ : LC.Theta2 k) (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (mask : Fin P.L → Bool) (hmask : ∀ s, mask s = true → P.pattern s = false) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    Real.sqrt (∑ r, ∑ ω,
        ‖(∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
            (2 : ℂ) • (Ji ℛ des P.pattern HP.a s r .ref *ᵥ
              (ordSideOp P R k s *ᵥ
                chiSample P R S des (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) ψ s r))) ω‖ ^ 2) ≤
      (1275 / cs.lam) * HP.b := by
  have hsq := sum_chi_sq_le P oL rL hoL hrL des S HP hL hlam θ ψ hψ mask hmask
  have hpos : 0 ≤ (1275 / cs.lam) * HP.b := by positivity [cs.lam_pos, HP.b_pos]
  have hle : (1624000 / cs.lam ^ 2) * HP.b ^ 2 ≤ ((1275 / cs.lam) * HP.b) ^ 2 := by
    have hcoeff : (1624000 : ℝ) ≤ 1275 ^ 2 := by norm_num
    have hfac : 0 ≤ HP.b ^ 2 / cs.lam ^ 2 := by positivity
    calc (1624000 / cs.lam ^ 2) * HP.b ^ 2
        = 1624000 * (HP.b ^ 2 / cs.lam ^ 2) := by ring
      _ ≤ 1275 ^ 2 * (HP.b ^ 2 / cs.lam ^ 2) := mul_le_mul_of_nonneg_right hcoeff hfac
      _ = ((1275 / cs.lam) * HP.b) ^ 2 := by ring
  exact (Real.sqrt_le_iff).2 ⟨hpos, hsq.trans hle⟩

/-- `sum_chi_le` specialized to all unsampled ordinary `A`-slots of a protocol satisfying
`P.CountLE HP.m HP.ℓ`. -/
theorem sum_chi_le_countLE {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 768)
    (θ : LC.Theta2 k) (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    Real.sqrt (∑ r, ∑ ω,
        ‖(∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
            (2 : ℂ) • (Ji ℛ des P.pattern HP.a s r .ref *ᵥ
              (ordSideOp P R k s *ᵥ
                chiSample P R S des (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) ψ s r))) ω‖ ^ 2) ≤
      (1275 / cs.lam) * HP.b := by
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le
    omega
  simpa using sum_chi_le P oL rL hoL hrL des S HP hL hlam θ ψ hψ
    (fun s => !P.pattern s) (fun s hs => by simpa using hs)

end SumChi

end

end Indefinite.LApp
