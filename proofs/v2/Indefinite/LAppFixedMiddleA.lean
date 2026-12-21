import Indefinite.LAppFixedScore
import Indefinite.LAppChangeOps
import Indefinite.LAppExceptional
import Indefinite.LAppPortBound

/-!
# Fixed-error middle factor, part A: constants, bridges, middle norms and two-sided tail
(`LAppFixedMiddleA`)

First, self-contained part of the Tier C module `LAppFixedMiddle` (row `LAppFixedMiddle` of
Tier C outline Part 5.9, fixed-error track), split at a lemma boundary following
Tier C outline 3.2.  Consumers (`LAppFixedWeights`) import `Indefinite.LAppFixedMiddle`,
which imports and re-exports this file.

**Paper.**
* Appendix C (`sections/locations.tex`), subsection `app:port` (lines 171–173): in the second
  setting (`m = q ≤ c N`, `z = 1`), all fresh rows and columns are at most `β' n` for any fixed
  `β' > 0` by choosing `c` small enough via `eq:rows`.
* Appendix C (`sections/locations.tex`), subsection `app:sequences` (lines 257–274): for fixed
  error `η` is close to `1`, so each reverse–forward transition on the same box contributes the
  middle factor `P_f V_C† (I ⊗ D') V_C P_r = (I ⊗ D') P_f (V_C† V_C - I) P_r`, whose Gram
  difference has norm at most `β' + L / n ≤ 2 β'` by `eq:portbound`.
* Constants (fixed-error estimates, "Fixed-error constants"): `C = C_{η,ρ} ≥ 1`,
  `0 < β' < 1/2` with `C β' ≤ 1/2` and `C² β' / (1 - C β') ≤ Δ / 8`, `c` small enough for the
  row and column tails.

**Plan.**  Tier C outline Part 3.2, Part 3.5 (`PortBound`, `PortBoundTwoSided`), Part 5.9
(row `LAppFixedMiddle`: imports `LAppFixedScore`, `LAppChangeOps`, `LAppExceptional`,
`LAppPortBound`; consumer `LAppFixedWeights`), R20, P45, P46; lower-bound appendix outline §1.C
`[X2]`, §2.C `[X2]`, §5.6, FL25.

## Contents

* **Fixed-error constants:** `fixedDepth` (`= 2 (16 k + 2)`), `fixedSeqConst` (`C_{η,ρ} ≥ 1`),
  `fixedBeta` (`β' = Δ / (16 C²)`), `fixedTailC` (`β'² / (12 e²)`), `fixedMiddleC`
  (`fixedTailC (fixedBeta fp)`), `fixedSectorBound` (`⌊β' · 2^k⌋₊`), `fixedAtypBase`,
  `fixedAtypTail`, with their elementary inequalities.
* **Sequence-expansion and bare-overlap bridges:** `fixedPsi`, `fixedSeqTerm`, `fixedOpenTerm`,
  `fixedSeqRemainder`, `fixedOverlapPt`, `fixedOverlap`, with `fixedPsi_eq_restrict`,
  `normSq_fixedPsi_le_one`, `continuous_fixedPsi`, `continuous_fixedOverlapPt`,
  `integrable_fixedOverlapPt`, `fixedOverlap_eq_integral_re`, `fixedScorePt_eq_psiScore`,
  `fixedScore_expansion_split` and `re_fixedSeqTerm_shortest`.
* **`[X2]` middle-factor norms, two-sided exceptional tail and scalar prefactors:**
  `fixed_gram_sub_one_le` (`‖(V_Cᴴ V_C - 1) P_{a+j} P'_{a+j}‖ ≤ 2 β'`),
  `fixed_middle_factor_le`, `fixed_exceptional_twoSided_le`,
  `sqrt_fixed_exceptional_twoSided_le`, `seqScalarClosed_fixed_le`, `seqScalarOpen_fixed_le`.

## Conventions

* `Matrix.Norms.L2Operator` is opened only inside `section MiddleNorms` so that `Continuous`
  statements keep the default product topology on matrices (matching `LAppFixedScore` and
  `LAppSequencesA`).

## Proof routes

* `continuous_fixedOverlapPt`: finite sum of dot products of `Γ *ᵥ (op1 ... *ᵥ fixedPsi)` using
  `TC.continuous_defect`, `continuous_fixedPsi`, and entrywise continuity of `Matrix.mulVec` and
  `dotProduct` over finite types.
* `fixed_exceptional_twoSided_le`: apply `LAppChangeOps.normSq_exceptional_twoSided_le` with
  `pA = pB = r = 1`, `ηA = ηB = fp.η`, `baseCfg = fun _ => .full` (`openSlots_full`,
  `basePsiMask_full_mulVec_ψ`, `card_slotSet`, `hP.countA_le`, `hP.countB_le`) and
  `a = a' = fixedSectorBound β' k`; bound `2^k + (a + 1) ≤ 3 · 2^k` (`fixedSectorBound_le`,
  `β' ≤ 1/2`, `1 ≤ 2^k`) and `β' · 2^k < a + 1` (`lt_fixedSectorBound_add_one`), giving base ratio
  `≤ 3 exp 2 · fixedTailC β' / β'² = 1/4` (`tail_ratio_le_quarter`).
* `seqScalarClosed_fixed_le`, `seqScalarOpen_fixed_le`: rewrite `changeFactor` as
  `(fp.h0 * 2^k)^|w|` via `boxCount_sum` and `changeScale fp.η = fp.h0`, and bound
  `rowDenomClosed`/`rowDenomOpen` via `rowDenomClosed_le`/`rowDenomOpen_le` and
  `fp.rho_mul_le_hiddenRows`.

Private helpers go in the namespace `Indefinite.LApp.LAppFixedMiddleAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LApp
noncomputable section

/-! ### Fixed-error sequence constants and elementary parameter bounds -/

section Constants

/-- Expansion depth `L = 2 (16 k + 2) = 32 k + 4` for `n = 2^k`: always even and `≥ 4`, with
`16 k ≤ L / 2` so `(1/2)^(L / 2) ≤ n⁻¹⁶`. -/
def fixedDepth (k : ℕ) : ℕ := 2 * (16 * k + 2)

theorem fixedDepth_even (k : ℕ) : Even (fixedDepth k) :=
  ⟨16 * k + 2, by unfold fixedDepth; ring⟩

theorem four_le_fixedDepth (k : ℕ) : 4 ≤ fixedDepth k := by
  unfold fixedDepth; omega

theorem three_le_fixedDepth (k : ℕ) : 3 ≤ fixedDepth k := by
  unfold fixedDepth; omega

theorem two_le_fixedDepth (k : ℕ) : 2 ≤ fixedDepth k := by
  unfold fixedDepth; omega

theorem fixedDepth_div_two (k : ℕ) : fixedDepth k / 2 = 16 * k + 2 := by
  unfold fixedDepth; omega

theorem sixteen_mul_le_fixedDepth_div_two (k : ℕ) : 16 * k ≤ fixedDepth k / 2 := by
  unfold fixedDepth; omega

/-- Long-sequence base constant `C_{η,ρ} ≥ 1` of `[X2]` (fixed-error estimates), covering both
the closed words (`2^(l-1)` words at length `2l`) and the open remainder (`2^(L/2)` words at length
`L`). -/
def fixedSeqConst (fp : FixedParams) : ℝ :=
  max 1 (max 1 (2 / fp.ρ) * (512 * (fp.h0 / fp.ρ) ^ 2))

theorem one_le_fixedSeqConst (fp : FixedParams) : 1 ≤ fixedSeqConst fp :=
  le_max_left _ _

theorem fixedSeqConst_pos (fp : FixedParams) : 0 < fixedSeqConst fp :=
  lt_of_lt_of_le zero_lt_one (one_le_fixedSeqConst fp)

theorem base_le_fixedSeqConst (fp : FixedParams) :
    512 * (fp.h0 / fp.ρ) ^ 2 ≤ fixedSeqConst fp := by
  have h1 : (1 : ℝ) ≤ max 1 (2 / fp.ρ) := le_max_left _ _
  have h2 : 0 ≤ 512 * (fp.h0 / fp.ρ) ^ 2 := by positivity
  calc 512 * (fp.h0 / fp.ρ) ^ 2
      = 1 * (512 * (fp.h0 / fp.ρ) ^ 2) := (one_mul _).symm
    _ ≤ max 1 (2 / fp.ρ) * (512 * (fp.h0 / fp.ρ) ^ 2) := mul_le_mul_of_nonneg_right h1 h2
    _ ≤ fixedSeqConst fp := le_max_right _ _

theorem two_div_rho_mul_pow_le_fixedSeqConst_pow (fp : FixedParams) {l : ℕ} (hl : 1 ≤ l) :
    (2 / fp.ρ) * (512 * (fp.h0 / fp.ρ) ^ 2) ^ l ≤ fixedSeqConst fp ^ l := by
  have hm : (1 : ℝ) ≤ max 1 (2 / fp.ρ) := le_max_left _ _
  have hρ : 2 / fp.ρ ≤ max 1 (2 / fp.ρ) ^ l :=
    (le_max_right (1 : ℝ) (2 / fp.ρ)).trans (le_self_pow₀ hm (by omega))
  have hbase : 0 ≤ (512 * (fp.h0 / fp.ρ) ^ 2) ^ l := by positivity
  calc (2 / fp.ρ) * (512 * (fp.h0 / fp.ρ) ^ 2) ^ l
      ≤ max 1 (2 / fp.ρ) ^ l * (512 * (fp.h0 / fp.ρ) ^ 2) ^ l :=
        mul_le_mul_of_nonneg_right hρ hbase
    _ = (max 1 (2 / fp.ρ) * (512 * (fp.h0 / fp.ρ) ^ 2)) ^ l := (mul_pow _ _ _).symm
    _ ≤ fixedSeqConst fp ^ l := pow_le_pow_left₀ (by positivity) (le_max_right _ _) l

/-- Explicit two-sided sector ratio `β' = Δ / (16 C²)` (fixed-error estimates), satisfying
`0 < β' < 1/2`, `C β' ≤ 1/2` and `C² β' / (1 - C β') ≤ Δ / 8`. -/
def fixedBeta (fp : FixedParams) : ℝ :=
  fp.Δ / (16 * fixedSeqConst fp ^ 2)

theorem fixedBeta_pos (fp : FixedParams) : 0 < fixedBeta fp := by
  unfold fixedBeta
  have hΔ := fp.Δ_pos
  have hC := fixedSeqConst_pos fp
  positivity

theorem fixedSeqConst_mul_fixedBeta_le_half (fp : FixedParams) :
    fixedSeqConst fp * fixedBeta fp ≤ 1 / 2 := by
  have hC : 1 ≤ fixedSeqConst fp := one_le_fixedSeqConst fp
  have hCpos : 0 < fixedSeqConst fp := fixedSeqConst_pos fp
  have hΔ : fp.Δ < 1 := fp.Δ_lt_one
  unfold fixedBeta
  have heq : fixedSeqConst fp * (fp.Δ / (16 * fixedSeqConst fp ^ 2)) =
      fp.Δ / (16 * fixedSeqConst fp) := by
    field_simp [hCpos.ne']
  rw [heq, div_le_iff₀ (by positivity : (0 : ℝ) < 16 * fixedSeqConst fp)]
  linarith

theorem fixedBeta_lt_half (fp : FixedParams) : fixedBeta fp < 1 / 2 := by
  have hC : 1 ≤ fixedSeqConst fp := one_le_fixedSeqConst fp
  have hΔ : fp.Δ < 1 := fp.Δ_lt_one
  unfold fixedBeta
  have hden : (16 : ℝ) ≤ 16 * fixedSeqConst fp ^ 2 := by nlinarith
  rw [div_lt_iff₀ (by linarith)]
  linarith

theorem fixedBeta_le_half (fp : FixedParams) : fixedBeta fp ≤ 1 / 2 :=
  (fixedBeta_lt_half fp).le

theorem fixedBeta_geom_le (fp : FixedParams) :
    fixedSeqConst fp ^ 2 * fixedBeta fp / (1 - fixedSeqConst fp * fixedBeta fp) ≤ fp.Δ / 8 := by
  have hCpos : 0 < fixedSeqConst fp := fixedSeqConst_pos fp
  have hCB : fixedSeqConst fp * fixedBeta fp ≤ 1 / 2 := fixedSeqConst_mul_fixedBeta_le_half fp
  have hden : (1 / 2 : ℝ) ≤ 1 - fixedSeqConst fp * fixedBeta fp := by linarith
  have hnum : fixedSeqConst fp ^ 2 * fixedBeta fp = fp.Δ / 16 := by
    unfold fixedBeta
    field_simp [hCpos.ne']
  rw [hnum, div_le_iff₀ (by linarith)]
  nlinarith [fp.Δ_pos]

/-- Query-budget coefficient `c(β') = β'² / (12 e²)` making the `eq:rows` tail base ratio at most
`1/4` when `q ≤ c(β') · 4^k`. -/
def fixedTailC (β' : ℝ) : ℝ := β' ^ 2 / (12 * Real.exp 2)

/-- Fixed-error middle-track query-budget threshold `c_mid(fp) = fixedTailC (fixedBeta fp) > 0`.
`LAppFixedBound` takes `c ≤ fixedMiddleC fp` so `[X2]` applies whenever `q ≤ c · 4^k`. -/
def fixedMiddleC (fp : FixedParams) : ℝ := fixedTailC (fixedBeta fp)

theorem fixedTailC_pos {β' : ℝ} (hβ : 0 < β') : 0 < fixedTailC β' := by
  unfold fixedTailC; positivity

theorem fixedTailC_le_one {β' : ℝ} (hβ0 : 0 ≤ β') (hβ1 : β' ≤ 1 / 2) : fixedTailC β' ≤ 1 := by
  unfold fixedTailC
  have he : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  rw [div_le_one (by positivity)]
  nlinarith

theorem fixedMiddleC_pos (fp : FixedParams) : 0 < fixedMiddleC fp :=
  fixedTailC_pos (fixedBeta_pos fp)

theorem fixedMiddleC_le_one (fp : FixedParams) : fixedMiddleC fp ≤ 1 :=
  fixedTailC_le_one (fixedBeta_pos fp).le (fixedBeta_le_half fp)

theorem tail_ratio_le_quarter {β' c : ℝ} (hβ : 0 < β') (hc : c ≤ fixedTailC β') :
    3 * Real.exp 2 * c / β' ^ 2 ≤ 1 / 4 := by
  have he : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
  have h1 : 3 * Real.exp 2 * c ≤ 3 * Real.exp 2 * fixedTailC β' :=
    mul_le_mul_of_nonneg_left hc (by positivity)
  have h2 : 3 * Real.exp 2 * fixedTailC β' / β' ^ 2 = 1 / 4 := by
    unfold fixedTailC
    field_simp [hβ.ne', he.ne']
    norm_num
  calc 3 * Real.exp 2 * c / β' ^ 2
      ≤ 3 * Real.exp 2 * fixedTailC β' / β' ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
    _ = 1 / 4 := h2

/-- Integer two-sided sector threshold `a = ⌊β' · 2^k⌋₊` for `n = 2^k`. -/
def fixedSectorBound (β' : ℝ) (k : ℕ) : ℕ := ⌊β' * (2 : ℝ) ^ k⌋₊

theorem fixedSectorBound_le {β' : ℝ} (hβ : 0 ≤ β') (k : ℕ) :
    (fixedSectorBound β' k : ℝ) ≤ β' * (2 : ℝ) ^ k :=
  Nat.floor_le (by positivity)

theorem lt_fixedSectorBound_add_one (β' : ℝ) (k : ℕ) :
    β' * (2 : ℝ) ^ k < ((fixedSectorBound β' k + 1 : ℕ) : ℝ) := by
  push_cast
  exact Nat.lt_floor_add_one _

theorem sectorBound_add_div_le {β' : ℝ} (hβ : 0 ≤ β') {k m : ℕ}
    (hm : (m : ℝ) ≤ β' * (2 : ℝ) ^ k) :
    ((fixedSectorBound β' k + m : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ 2 * β' := by
  have hn : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_le_iff₀ hn]
  push_cast
  linarith [fixedSectorBound_le hβ k]

/-- Exponential base `max 2 (8 h₀ / ρ)` governing the atypical-sector tail before the
`2^(-(a + 1))` decay from `eq:rows`. -/
def fixedAtypBase (fp : FixedParams) : ℝ := max 2 (8 * fp.h0 / fp.ρ)

theorem two_le_fixedAtypBase (fp : FixedParams) : 2 ≤ fixedAtypBase fp :=
  le_max_left _ _

theorem four_h0_div_rho_le_half_fixedAtypBase (fp : FixedParams) :
    4 * fp.h0 / fp.ρ ≤ fixedAtypBase fp / 2 := by
  have h : 8 * fp.h0 / fp.ρ ≤ fixedAtypBase fp := le_max_right _ _
  have h' : 4 * fp.h0 / fp.ρ = (8 * fp.h0 / fp.ρ) / 2 := by ring
  linarith

/-- Combined atypical-sector error bound (closed long terms plus open remainder) at depth `L` and
sector ratio `β'`. -/
def fixedAtypTail (fp : FixedParams) (β' : ℝ) (k L : ℕ) : ℝ :=
  (12 / fp.ρ + 3 * ((2 : ℝ) ^ k) ^ 6) *
    (fixedAtypBase fp * ((2 : ℝ) ^ k) ^ 2) ^ L *
    (1 / 2 : ℝ) ^ (fixedSectorBound β' k + 1)

theorem two_pow_sq_eq_four_pow (k : ℕ) : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
  rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num

end Constants

/-! ### Fixed-error sequence expansion and bare overlap bridges -/

section Bridges

variable (fp : FixedParams) {k D : ℕ}
  (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

/-- Path-0, dropped-control vector `ψ_π` in the fixed-error setting (`p = r = 1`, `U = V = 1`). -/
abbrev fixedPsi (π : Bool) (t : FixedHidden fp k) : PsiCfg P k (fp.Rows k) → ℂ :=
  ψ P S 1 fp.η 1 fp.η 1 π (t, (1, 1))

/-- Closed-sequence term for the fixed-error family (`UV = (1, 1)`, full slot mask). -/
abbrev fixedSeqTerm (w : List Change) : ℂ :=
  seqTermFixedUV P (fp.Rows k) S 1 fp.η 1 fp.η 1 (1, 1) (fun _ => .full) w

/-- Open-sequence term for the fixed-error family (`UV = (1, 1)`, full slot mask). -/
abbrev fixedOpenTerm (w : List Change) : ℂ :=
  openTermFixedUV P (fp.Rows k) S 1 fp.η 1 fp.η 1 (1, 1) (fun _ => .full) w

/-- Open remainder after `L` changes for the fixed-error family (`UV = (1, 1)`, full mask). -/
abbrev fixedSeqRemainder (L : ℕ) : ℂ :=
  seqRemainderFixedUV P (fp.Rows k) S 1 fp.η 1 fp.η 1 (1, 1) (fun _ => .full) L

/-- Pointwise bare shortest-sequence overlap (`eq:shortest` without `h₀² (n / r_h)³`). -/
def fixedOverlapPt (t : FixedHidden fp k) : ℂ :=
  ∑ s ∈ slotsA P, ∑ t' ∈ slotsB P,
    star (Γ P k (fp.Rows k) t' s *ᵥ ((psiRegs P k (fp.Rows k)).op1 .ref (TC.defect t.1) *ᵥ
        ((psiRegs P k (fp.Rows k)).op1 (Oreg s) (TC.defect t.2.2) *ᵥ
          fixedPsi fp P S false t))) ⬝ᵥ
      (Γ P k (fp.Rows k) s t' *ᵥ ((psiRegs P k (fp.Rows k)).op1 .ref (TC.defect t.2.1) *ᵥ
        fixedPsi fp P S true t))

/-- Expected real bare overlap
`Re 𝔼 ∑_{s,t} ⟨Γ_{ts} (D_X)_R (D_Z)_{O_s} ψ_first, Γ_{st} (D_Y)_R ψ_second⟩` of `eq:shortest`
in the fixed-error setting (input to `[X2b]` in `LAppFixedWeights`). -/
def fixedOverlap : ℝ :=
  (∫ t, fixedOverlapPt fp P S t ∂fixedMeasure fp k).re

theorem fixedPsi_eq_restrict (π : Bool) (t : FixedHidden fp k) :
    fixedPsi fp P S π t = restrictPath0Control P S π (fixedFinal fp P S π t) := by
  rw [fixedPsi, ψ_one, fixedFinal, fixedBoxA_eq, fixedBoxB_eq]

/-- Pointwise norm bound `‖ψ_π‖² ≤ 1` in the fixed-error setting (no error hypothesis needed). -/
theorem normSq_fixedPsi_le_one (π : Bool) (t : FixedHidden fp k) :
    ∑ ω : PsiCfg P k (fp.Rows k), ‖fixedPsi fp P S π t ω‖ ^ 2 ≤ 1 := by
  rw [fixedPsi, normSq_ψ_eq_ctrlPath0Proj]
  have hw : wLow P S 1 fp.η 1 fp.η 1 π (t, (1, 1)) = fixedFinal fp P S π t :=
    corr1W_fixed fp P S π t
  rw [hw]
  exact fixedPath0_mass_le fp P S π t

theorem continuous_fixedPsi (π : Bool) :
    Continuous fun t : FixedHidden fp k => fixedPsi fp P S π t :=
  (continuous_ψ P S 1 fp.η 1 fp.η 1 π).comp (continuous_id.prodMk continuous_const)

theorem continuous_fixedOverlapPt :
    Continuous fun t : FixedHidden fp k => fixedOverlapPt fp P S t := by
  have hmulVec : ∀ {m n : Type} [Fintype n] (M : FixedHidden fp k → Matrix m n ℂ)
      (v : FixedHidden fp k → n → ℂ), Continuous M → Continuous v →
      Continuous fun a => M a *ᵥ v a :=
    fun M v hM hv => continuous_pi fun i => continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp ((continuous_apply i).comp hM)).mul
        ((continuous_apply j).comp hv)
  have hdot : ∀ {n : Type} [Fintype n] (u v : FixedHidden fp k → n → ℂ),
      Continuous u → Continuous v → Continuous fun a => u a ⬝ᵥ v a := fun u v hu hv =>
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hu).mul ((continuous_apply i).comp hv)
  have hstar : ∀ {n : Type} (u : FixedHidden fp k → n → ℂ),
      Continuous u → Continuous fun a => star (u a) := fun u hu =>
    continuous_pi fun i => continuous_star.comp ((continuous_apply i).comp hu)
  have hop1 : ∀ (r : TC.Addr P.L) (f : FixedHidden fp k → CMatrix (TC.Dat k)),
      Continuous f → Continuous fun t => (psiRegs P k (fp.Rows k)).op1 r (f t) := fun r f hf =>
    continuous_pi fun x => continuous_pi fun y => by
      simp only [TC.Regs.op1, TC.Lens.op_apply]
      cases ((psiRegs P k (fp.Rows k)).lens r).link x y with
      | none => exact continuous_const
      | some p => exact (continuous_apply p.2).comp ((continuous_apply p.1).comp hf)
  unfold fixedOverlapPt
  refine continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t' _ => ?_
  refine hdot _ _ (hstar _ ?_) ?_
  · refine hmulVec _ _ continuous_const (hmulVec _ _ ?_ (hmulVec _ _ ?_ ?_))
    · exact hop1 .ref _ (TC.continuous_defect.comp continuous_fst)
    · exact hop1 (Oreg s) _ (TC.continuous_defect.comp (continuous_snd.comp continuous_snd))
    · exact continuous_fixedPsi fp P S false
  · refine hmulVec _ _ continuous_const (hmulVec _ _ ?_ ?_)
    · exact hop1 .ref _ (TC.continuous_defect.comp (continuous_fst.comp continuous_snd))
    · exact continuous_fixedPsi fp P S true

theorem integrable_fixedOverlapPt :
    Integrable (fixedOverlapPt fp P S) (fixedMeasure fp k) :=
  LC.integrable_compact_of_continuous (fixedMeasure fp k) (continuous_fixedOverlapPt fp P S)

theorem fixedOverlap_eq_integral_re :
    fixedOverlap fp P S = ∫ t, (fixedOverlapPt fp P S t).re ∂fixedMeasure fp k :=
  (Complex.reCLM.integral_comp_comm (integrable_fixedOverlapPt fp P S)).symm

theorem fixedScorePt_eq_psiScore (t : FixedHidden fp k) :
    fixedScorePt fp P S t = psiScore P S 1 fp.η 1 fp.η 1 (t, (1, 1)) :=
  fixedScorePt_eq_sum fp P S t

/-- Exact splitting of `fixedScore` into the shortest closed sequence `[.fwdA, .revB]`, all longer
closed sequences (`4 ≤ |w| < L`), and the open remainder at depth `L`. -/
theorem fixedScore_expansion_split {L : ℕ} (hL3 : 3 ≤ L) (hL : (L + 1) / 2 ≤ fp.hiddenRows k) :
    fixedScore fp P S =
      (fixedSeqTerm fp P S [.fwdA, .revB]).re +
        (∑ w ∈ (closedWords L).filter (fun w => 4 ≤ w.length), (fixedSeqTerm fp P S w).re) +
        (fixedSeqRemainder fp P S L).re := by
  rw [fixedScore_eq_re_integral]
  simp_rw [fixedScorePt_eq_psiScore, ← maskScore_full P S 1 fp.η 1 fp.η 1]
  rw [score_expansion_split_fixedUV P S ⟨fp.η_pos.le, fp.η_lt_one⟩ ⟨fp.η_pos.le, fp.η_lt_one⟩
    (1, 1) (validBaseCfg_full P) hL3 (by simpa only [fp.card_rows] using hL)]
  simp only [Complex.add_re, Complex.re_sum, fixedSeqTerm, fixedSeqRemainder]

/-- Evaluation of the shortest closed sequence in the fixed-error setting (`[L5]`, `eq:shortest`). -/
theorem re_fixedSeqTerm_shortest :
    (fixedSeqTerm fp P S [.fwdA, .revB]).re =
      fp.h0 ^ 2 * ((2 ^ k : ℝ) / fp.hiddenRows k) ^ 3 * fixedOverlap fp P S := by
  rw [fixedSeqTerm, re_seqTerm_shortest_fixedUV_full, fp.card_rows]
  change (fp.h0 * fp.h0 * ((2 ^ k : ℝ) / fp.hiddenRows k) ^ 3) * fixedOverlap fp P S = _
  ring

end Bridges

/-! ### `[X2]` Middle-factor norm bounds, two-sided exceptional tail and scalar prefactors -/

section MiddleNorms

open scoped Matrix.Norms.L2Operator

/-- **`[X2]` Gram-difference norm bound** (`locations.tex` line 267, `PortBoundTwoSided`): on the
one-hole sector of first rows and columns at most `a + j` with `a = ⌊β' n⌋` and `j ≤ β' n`,
`‖(V_Cᴴ V_C - 1) P_{a+j} P'_{a+j}‖ ≤ 2 β'`. -/
theorem fixed_gram_sub_one_le (hPB2 : PortBoundTwoSided) (fp : FixedParams) {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (b : Bool)
    {β' : ℝ} (hβ0 : 0 ≤ β') {j : ℕ} (hj : (j : ℝ) ≤ β' * (2 : ℝ) ^ k) :
    ‖((envInsertC P k (fp.Rows k) (slotSet P b))ᴴ *
          envInsertC P k (fp.Rows k) (slotSet P b) - 1) *
        ((holeFreshSites P k (fp.Rows k) (slotSet P b) true).sectorProj false
            (fixedSectorBound β' k + j) (slotSet P b) *
          (holeFreshSites P k (fp.Rows k) (slotSet P b) true).sectorProj true
            (fixedSectorBound β' k + j) (slotSet P b))‖ ≤
      2 * β' := by
  refine (norm_envInsert_gram_sub_one_mul_le P hPB2 (slotSet P b) true
    (fixedSectorBound β' k + j) (fixedSectorBound β' k + j)).trans ?_
  simpa only [max_self] using sectorBound_add_div_le hβ0 hj

/-- **`[X2]` Reverse–forward middle-factor norm bound** (`locations.tex` lines 263–268): on the
two-sided sector of first rows and columns at most `a + j ≤ 2 β' n` (`β' ≤ 1/2`), a same-box
reverse–forward pair with intervening filter `auxFilter D'` costs at most `4 β' ‖D'ᵀ‖`. -/
theorem fixed_middle_factor_le (hPB : PortBound) (hPB2 : PortBoundTwoSided) (fp : FixedParams)
    {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (col : Fin P.L → Bool) (b : Bool) (D' : CMatrix (TC.Dat k))
    {β' : ℝ} (hβ0 : 0 ≤ β') (hβ1 : β' ≤ 1 / 2) {j : ℕ} (hj : (j : ℝ) ≤ β' * (2 : ℝ) ^ k) :
    ‖coloredStepSum P k (fp.Rows k) (fun _ => .full) col (if b then .fwdB else .fwdA) *
        auxFilter P k (fp.Rows k) D' *
        coloredStepSum P k (fp.Rows k) (fun _ => .full) col (if b then .revB else .revA) *
        auxTwoSidedSectorProj P k (fp.Rows k) (slotsA P) (slotsB P)
          (FreshBounds.uniform (fixedSectorBound β' k + j))
          (FreshBounds.uniform (fixedSectorBound β' k + j))‖ ≤
      4 * β' * ‖D'ᵀ‖ := by
  have hstep := norm_coloredStepSum_rev_fwd_mul_auxTwoSidedSectorProj_le (κ := fp.Rows k)
    P hPB hPB2 (fun _ => .full) col b D' (FreshBounds.uniform (fixedSectorBound β' k + j))
    (FreshBounds.uniform (fixedSectorBound β' k + j))
  rw [openSlots_full, openSlots_full] at hstep
  have hdiv : ((fixedSectorBound β' k + j : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ 2 * β' :=
    sectorBound_add_div_le hβ0 hj
  have h1 : 1 + ((fixedSectorBound β' k + j : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ 2 := by linarith
  have hc : (FreshBounds.uniform (fixedSectorBound β' k + j)).cOf b =
      fixedSectorBound β' k + j := by cases b <;> rfl
  have hp : (FreshBounds.uniform (fixedSectorBound β' k + j)).pOf b =
      fixedSectorBound β' k + j := by cases b <;> rfl
  rw [hc, hp, max_self] at hstep
  refine hstep.trans ?_
  have hprod : (1 + ((fixedSectorBound β' k + j : ℕ) : ℝ) / (2 : ℝ) ^ k) *
      (((fixedSectorBound β' k + j : ℕ) : ℝ) / (2 : ℝ) ^ k) ≤ 2 * (2 * β') :=
    mul_le_mul h1 hdiv (by positivity) (by positivity)
  have h2 : (2 * (2 * β')) * ‖D'ᵀ‖ = 4 * β' * ‖D'ᵀ‖ := by ring
  rw [← h2]
  exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)

end MiddleNorms

/-- **Two-sided exceptional-mass bound in the fixed-error setting** (`locations.tex` lines 171–173,
`eq:rows` via `LAppChangeOps.normSq_exceptional_twoSided_le`): when `P.CountLE q q` and
`q ≤ fixedTailC β' · n²`, the mass of `fixedPsi` outside the two-sided sector
`(uniform a, uniform a)` (`a = ⌊β' n⌋`) is at most `8 · (1/4)^(a + 1)`. -/
theorem fixed_exceptional_twoSided_le (fp : FixedParams) {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    {q : ℕ} (hP : P.CountLE q q) {β' : ℝ} (hβ0 : 0 < β') (hβ1 : β' ≤ 1 / 2)
    (hq : (q : ℝ) ≤ fixedTailC β' * ((2 : ℝ) ^ k) ^ 2)
    (π : Bool) (t : FixedHidden fp k) :
    ∑ ω : PsiCfg P k (fp.Rows k),
      ‖((1 - liftEnv P k (fp.Rows k) (twoSidedSectorProj P k (fp.Rows k) (slotsA P) (slotsB P)
          (FreshBounds.uniform (fixedSectorBound β' k))
          (FreshBounds.uniform (fixedSectorBound β' k)))) *ᵥ
        fixedPsi fp P S π t) ω‖ ^ 2 ≤
      8 * (1 / 4 : ℝ) ^ (fixedSectorBound β' k + 1) := by
  set a := fixedSectorBound β' k
  have hqA : (openSlots P (fun _ => (SlotInsert.full : SlotInsert k)) false).card ≤ q := by
    rw [openSlots_full, card_slotSet]; exact hP.1
  have hqB : (openSlots P (fun _ => (SlotInsert.full : SlotInsert k)) true).card ≤ q := by
    rw [openSlots_full, card_slotSet]; exact hP.2
  have hexc := normSq_exceptional_twoSided_le (κ := fp.Rows k) P S
    ⟨zero_le_one, le_rfl⟩ fp.η_mem_Icc ⟨zero_le_one, le_rfl⟩ fp.η_mem_Icc ⟨zero_le_one, le_rfl⟩
    π (t, (1, 1)) (validBaseCfg_full P) hqA hqB a a
  rw [openSlots_full, openSlots_full, basePsiMask_full_mulVec_ψ] at hexc
  refine hexc.trans ?_
  have hn_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have ha_le : (a : ℝ) ≤ β' * (2 : ℝ) ^ k := fixedSectorBound_le hβ0.le k
  have ha_lt : β' * (2 : ℝ) ^ k < ((a + 1 : ℕ) : ℝ) := lt_fixedSectorBound_add_one β' k
  have hsum_le : (2 : ℝ) ^ k + ((a + 1 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ k := by
    push_cast; nlinarith
  have hden_ge : β' ^ 2 * ((2 : ℝ) ^ k) ^ 3 ≤ (2 : ℝ) ^ k * ((a + 1 : ℕ) : ℝ) ^ 2 := by
    have hsq : (β' * (2 : ℝ) ^ k) ^ 2 ≤ ((a + 1 : ℕ) : ℝ) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) ha_lt.le 2
    nlinarith
  have hnum_le : Real.exp 2 * (q : ℝ) * ((2 : ℝ) ^ k + ((a + 1 : ℕ) : ℝ)) ≤
      (3 * Real.exp 2 * fixedTailC β') * ((2 : ℝ) ^ k) ^ 3 := by
    have he : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
    have hc : 0 < fixedTailC β' := fixedTailC_pos hβ0
    calc Real.exp 2 * (q : ℝ) * ((2 : ℝ) ^ k + ((a + 1 : ℕ) : ℝ))
        ≤ Real.exp 2 * (fixedTailC β' * ((2 : ℝ) ^ k) ^ 2) * (3 * (2 : ℝ) ^ k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq he.le) hsum_le (by positivity) (by positivity)
      _ = (3 * Real.exp 2 * fixedTailC β') * ((2 : ℝ) ^ k) ^ 3 := by ring
  have hratio : Real.exp 2 * (q : ℝ) * ((2 : ℝ) ^ k + ((a + 1 : ℕ) : ℝ)) /
      ((2 : ℝ) ^ k * ((a + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 4 := by
    calc Real.exp 2 * (q : ℝ) * ((2 : ℝ) ^ k + ((a + 1 : ℕ) : ℝ)) /
            ((2 : ℝ) ^ k * ((a + 1 : ℕ) : ℝ) ^ 2)
        ≤ (3 * Real.exp 2 * fixedTailC β') * ((2 : ℝ) ^ k) ^ 3 /
            (β' ^ 2 * ((2 : ℝ) ^ k) ^ 3) :=
          div_le_div₀ (by have := Real.exp_pos 2; have := fixedTailC_pos hβ0; positivity)
            hnum_le (by positivity) hden_ge
      _ = 3 * Real.exp 2 * fixedTailC β' / β' ^ 2 := by
          field_simp [hn_pos.ne']
      _ ≤ 1 / 4 := tail_ratio_le_quarter hβ0 le_rfl
  have hpow : (Real.exp 2 * (q : ℝ) * ((2 : ℝ) ^ k + ((a + 1 : ℕ) : ℝ)) /
      ((2 : ℝ) ^ k * ((a + 1 : ℕ) : ℝ) ^ 2)) ^ (a + 1) ≤ (1 / 4 : ℝ) ^ (a + 1) :=
    pow_le_pow_left₀ (by have := Real.exp_pos 2; positivity) hratio _
  linarith

theorem sqrt_fixed_exceptional_twoSided_le (fp : FixedParams) {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    {q : ℕ} (hP : P.CountLE q q) {β' : ℝ} (hβ0 : 0 < β') (hβ1 : β' ≤ 1 / 2)
    (hq : (q : ℝ) ≤ fixedTailC β' * ((2 : ℝ) ^ k) ^ 2)
    (π : Bool) (t : FixedHidden fp k) :
    Real.sqrt (∑ ω : PsiCfg P k (fp.Rows k),
      ‖((1 - liftEnv P k (fp.Rows k) (twoSidedSectorProj P k (fp.Rows k) (slotsA P) (slotsB P)
          (FreshBounds.uniform (fixedSectorBound β' k))
          (FreshBounds.uniform (fixedSectorBound β' k)))) *ᵥ
        fixedPsi fp P S π t) ω‖ ^ 2) ≤
      3 * (1 / 2 : ℝ) ^ (fixedSectorBound β' k + 1) := by
  have h := fixed_exceptional_twoSided_le fp P S hP hβ0 hβ1 hq π t
  refine (Real.sqrt_le_sqrt h).trans ?_
  have hsq : (1 / 4 : ℝ) ^ (fixedSectorBound β' k + 1) =
      ((1 / 2 : ℝ) ^ (fixedSectorBound β' k + 1)) ^ 2 := by
    rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
  rw [Real.sqrt_mul (by norm_num), hsq, Real.sqrt_sq (by positivity)]
  have h8 : Real.sqrt 8 ≤ 3 := by
    rw [Real.sqrt_le_iff]; norm_num
  exact mul_le_mul_of_nonneg_right h8 (by positivity)

/-- Closed-word scalar prefactor bound: for `w.length ≤ r_h`,
`0 ≤ seqScalarClosed fp.η fp.η k r_h w ≤ (2 / (ρ n)) · (2 h₀ / ρ)^|w|`. -/
theorem seqScalarClosed_fixed_le (fp : FixedParams) (k : ℕ) {w : List Change} (hw : Closed w)
    (hwr : w.length ≤ fp.hiddenRows k) :
    0 ≤ seqScalarClosed fp.η fp.η k (fp.hiddenRows k) w ∧
      seqScalarClosed fp.η fp.η k (fp.hiddenRows k) w ≤
        (2 / (fp.ρ * (2 : ℝ) ^ k)) * (2 * fp.h0 / fp.ρ) ^ w.length := by
  have hcf : changeFactor fp.η fp.η k w = (fp.h0 * (2 : ℝ) ^ k) ^ w.length := by
    unfold changeFactor
    rw [← pow_add, boxCount_sum]; rfl
  have hh0 : 0 < fp.h0 := fp.h0_pos
  have hρ : 0 < fp.ρ := fp.ρ_pos
  constructor
  · unfold seqScalarClosed rowDenomClosed; rw [hcf]; positivity
  · unfold seqScalarClosed; rw [hcf]
    have hden1 : rowDenomClosed (fp.hiddenRows k) w ≤
        (2 / (fp.hiddenRows k : ℝ)) ^ (w.length + 1) := rowDenomClosed_le hw hwr
    have hden2 : 2 / (fp.hiddenRows k : ℝ) ≤ 2 / (fp.ρ * (2 : ℝ) ^ k) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (fp.rho_mul_le_hiddenRows k)
    have hden : rowDenomClosed (fp.hiddenRows k) w ≤
        (2 / (fp.ρ * (2 : ℝ) ^ k)) ^ (w.length + 1) :=
      hden1.trans (pow_le_pow_left₀ (by positivity) hden2 _)
    calc (fp.h0 * (2 : ℝ) ^ k) ^ w.length * rowDenomClosed (fp.hiddenRows k) w
        ≤ (fp.h0 * (2 : ℝ) ^ k) ^ w.length * (2 / (fp.ρ * (2 : ℝ) ^ k)) ^ (w.length + 1) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
      _ = (2 / (fp.ρ * (2 : ℝ) ^ k)) *
            ((fp.h0 * (2 : ℝ) ^ k) * (2 / (fp.ρ * (2 : ℝ) ^ k))) ^ w.length := by
          rw [pow_succ, mul_pow]; ring
      _ = (2 / (fp.ρ * (2 : ℝ) ^ k)) * (2 * fp.h0 / fp.ρ) ^ w.length := by
          congr 2; field_simp [hρ.ne']

/-- Open-word scalar prefactor bound: for `w.length + 1 ≤ r_h`,
`0 ≤ seqScalarOpen fp.η fp.η k r_h w ≤ (2 h₀ / ρ)^|w|`. -/
theorem seqScalarOpen_fixed_le (fp : FixedParams) (k : ℕ) {w : List Change} (hw : ValidWord w)
    (hwr : w.length + 1 ≤ fp.hiddenRows k) :
    0 ≤ seqScalarOpen fp.η fp.η k (fp.hiddenRows k) w ∧
      seqScalarOpen fp.η fp.η k (fp.hiddenRows k) w ≤
        (2 * fp.h0 / fp.ρ) ^ w.length := by
  have hcf : changeFactor fp.η fp.η k w = (fp.h0 * (2 : ℝ) ^ k) ^ w.length := by
    unfold changeFactor
    rw [← pow_add, boxCount_sum]; rfl
  have hh0 : 0 < fp.h0 := fp.h0_pos
  have hρ : 0 < fp.ρ := fp.ρ_pos
  constructor
  · unfold seqScalarOpen rowDenomOpen; rw [hcf]; positivity
  · unfold seqScalarOpen; rw [hcf]
    have hden1 : rowDenomOpen (fp.hiddenRows k) w ≤
        (2 / (fp.hiddenRows k : ℝ)) ^ w.length := rowDenomOpen_le hw hwr
    have hden2 : 2 / (fp.hiddenRows k : ℝ) ≤ 2 / (fp.ρ * (2 : ℝ) ^ k) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (fp.rho_mul_le_hiddenRows k)
    have hden : rowDenomOpen (fp.hiddenRows k) w ≤
        (2 / (fp.ρ * (2 : ℝ) ^ k)) ^ w.length :=
      hden1.trans (pow_le_pow_left₀ (by positivity) hden2 _)
    calc (fp.h0 * (2 : ℝ) ^ k) ^ w.length * rowDenomOpen (fp.hiddenRows k) w
        ≤ (fp.h0 * (2 : ℝ) ^ k) ^ w.length * (2 / (fp.ρ * (2 : ℝ) ^ k)) ^ w.length :=
          mul_le_mul_of_nonneg_left hden (by positivity)
      _ = ((fp.h0 * (2 : ℝ) ^ k) * (2 / (fp.ρ * (2 : ℝ) ^ k))) ^ w.length :=
          (mul_pow _ _ _).symm
      _ = (2 * fp.h0 / fp.ρ) ^ w.length := by
          congr 1; field_simp [hρ.ne']

end
end Indefinite.LApp
