import Indefinite.LAppChangeOps

/-!
# Low-range longer sequences, part A: constants, prefactors, step bounds and tails
(`LAppLongTermsA`)

First, self-contained part of the Tier C module `LAppLongTerms` (row `LAppLongTerms` of
Tier C outline Part 5.7, Lemma 9 chain), split at a lemma boundary following
Tier C outline 3.2.  Consumers (`LAppOrderedMass`) import `Indefinite.LAppLongTerms`,
which imports and re-exports this file.

**Paper.**  Appendix C (`sections/locations.tex`), subsection "Bounding the longer sequences"
(`app:sequences`, lines 245–255), and Appendix F (`sections/unequal.tex`, "When the longer list
can be shortened", lines 66–79):
* Expansion depth `L = 2 ⌈16 log₂ n⌉ = 32 k` (`n = 2^k`), threshold `n ≥ nLong = 4096 = 2^12`
  so that `2 (L + 1) < n` and `(8 n^4)^L` is exponentially dominated by `(1/2)^(16 n)`.
* Two-list per-change scale `κ_step = η_β √β = η_c √c = γ (β c)^{-1/4}` (`seqStepScale LP`),
  equalising the port-bound step factors `boxStepBound` at `regime1Bounds k LP.mA (effMB LP)`
  (`effMB LP = ⌈c N⌉₊`) across box `A` and box `B`.
* Scalar prefactors `seqScalarClosed`, `seqScalarOpen`, diagonal mask contraction
  `normSq_basePsiMask_le`, unconditional norm bound `normSq_basePsiMask_ψ_le_one`, and the
  `LowParams` exceptional-mass bound `normSq_exceptional_lowParams_le`.

**Plan.**  Tier C outline Part 5.7 (row `LAppLongTerms`: imports `LAppChangeOps`;
consumer `LAppOrderedMass`), Part 3.2 (split rule), R5 (two-list from the start);
lower-bound appendix outline §1.B `[L10]`, §2.B `[L10]`, §5.3 entry `LAppLongTerms`.

## Contents

* **Constants, depth and scale:** `Cs` (`= 1536`), `csExp` (`= 1`), `kLong` (`= 12`), `nLong`
  (`= 4096`), `longDepth` (`= 32 * k`), `effMB LP` (`= ⌈LP.c * 4^k⌉₊`), `seqStepScale LP`,
  `closedAtypicalTail`, `openAtypicalTail`, and their proved arithmetic lemmas (`kLong_le_of_nLong_le`,
  `longDepth_add_one_le_two_pow`, `longDepth_half_le_card_dat`, `changeScale_le_two_mul`,
  `seqStepScale_le_γ`, `seqStepScale_eq_ηA_mul_sqrt`, `seqStepScale_eq_ηB_mul_sqrt`,
  `seqStepScale_pow_four`, `sqrt_pi_mul_seqStepScale_pow_four`, `η_le_γ`, `score_le_min_pi`,
  `closedAtypicalTail_mono`).
* **Scalar prefactors and step bounds:** `seqScalarClosed_le`, `seqScalarOpen_le`,
  `boxStepBound_lowParams_le`.
* **Mask-norm and exceptional-mass bridges:** `normSq_basePsiMask_le`,
  `normSq_basePsiMask_ψ_le_one`, `normSq_exceptional_lowParams_le`.
* **Exponential and polynomial tail numerics:** `atypical_open_le_exp`,
  `atypical_total_le_half_inv_pow20`, `typical_open_le_half_inv_pow20`.

## Proof routes

* `seqScalarClosed_le`, `seqScalarOpen_le`: `LP.η x ≤ cs.γ ≤ 1/2` (`η_le_γ`) gives
  `changeScale η ≤ 2 * η` (`changeScale_le_two_mul`); bound `changeFactor` via `boxCount_sum` and
  `rowDenomClosed` / `rowDenomOpen` via `LAppSequencesA.rowDenomClosed_le` / `rowDenomOpen_le`
  with `TC.card_dat`.  The factors `((2 : ℝ)^k)^w.length` cancel completely.
* `boxStepBound_lowParams_le`: apply `LAppChangeOps.boxStepBound_regime1Bounds_addConst_le` with
  `Cr = 32` (`Cr_eq`), `j / 2^k ≤ 1`, `LP.mA / (2^k)^2 = LP.β` (`LP.hmA`, `four_pow_eq_sq`),
  `effMB LP / (2^k)^2 ≤ LP.c + 1` (`Nat.ceil_lt_add_one`, `1 ≤ 4^k`), and `34 * 66 = 2244 ≤ 48^2`.
* `normSq_basePsiMask_le`: for `ValidBaseCfg`, each `(baseCfg s).toLabOp κ` is `1`, `activeProj`,
  or `idleProj` (diagonal `{0, 1}`), so `basePsiMask` is diagonal with entries in `{0, 1}`.
* `normSq_basePsiMask_ψ_le_one`: apply `LAppChangeOps.normSq_one_sub_liftEnv_mulVec_ψ_le` at
  `G = 0`, using `liftEnv P k κ 0 = 0`, `finalExp` at `1`, `LC.final_norm` (`LC.boxA1_iso`,
  `LC.boxB1_iso`) and `LC.basisInput_norm`.
* `normSq_exceptional_lowParams_le`: apply `LAppChangeOps.normSq_exceptional_regime1_le` with
  `mA = LP.mA`, `mB = effMB LP`, using `openSlots ⊆ slotSet`, `card_slotSet`, `hCount`,
  `LP.expected_successes`, `LP.expected_active`, `LP.N_le_mA`, `LP.one_le_c`, `cs.δ_le_one`,
  `Nat.le_ceil` and `TC.TCParamsAux.four_pow_eq_sq`.
* `atypical_open_le_exp`, `atypical_total_le_half_inv_pow20`: rewrite everything as powers of `2`;
  prove `128 * k^2 + 102 * k + 4 ≤ 8 * 2^k` and `20 * k + 1 ≤ 8 * 2^k` by `Nat.le_induction` from
  `k = 12`, and use `Real.exp 1 ≤ 256 = 2^8` (`Real.exp_one_lt_d9`).
* `typical_open_le_half_inv_pow20`: `x ≤ 1/2` gives
  `2 * (2^k)^6 * x^(32k) ≤ 2^(1 - 26k) ≤ 2^(-1 - 20k) = (1/2) * (2^k)^(-20)` for `1 ≤ k`.

Private helpers go in the namespace `Indefinite.LApp.LAppLongTermsAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open MeasureTheory Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Constants, expansion depth and per-change scale -/

section Constants

/-- Absolute per-change constant `C_s` of `[L10]` (`= 2 * 768`). -/
def Cs : ℝ := 1536

theorem Cs_eq : Cs = 1536 := rfl

theorem Cs_pos : (0 : ℝ) < Cs := by
  rw [Cs_eq]; norm_num

theorem one_le_Cs : (1 : ℝ) ≤ Cs := by
  rw [Cs_eq]; norm_num

/-- Exponential decay rate `c_s` of the atypical tail in `[L10]`. -/
def csExp : ℝ := 1

theorem csExp_eq : csExp = 1 := rfl

theorem csExp_pos : (0 : ℝ) < csExp := by
  rw [csExp_eq]; norm_num

/-- Exponent threshold `k₀ = 12` (`2^k₀ = 4096`) ensuring `2(L + 1) < n` and exponential dominance
of the atypical tail over `(8 n^4)^L` at `L = 32 k`. -/
def kLong : ℕ := 12

/-- Dimension threshold `n₀ = 4096 = 2^12` for `[L10]`. -/
def nLong : ℕ := 4096

theorem nLong_eq : nLong = 2 ^ kLong := by
  norm_num [nLong, kLong]

theorem kLong_le_of_nLong_le {k : ℕ} (hn : nLong ≤ 2 ^ k) : kLong ≤ k := by
  rw [nLong_eq] at hn
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hn

/-- Expansion depth `L = 2 ⌈16 log₂ n⌉ = 32 k` for `n = 2^k` (`locations.tex` line 245, `[L10]`). -/
def longDepth (k : ℕ) : ℕ := 32 * k

theorem three_le_longDepth {k : ℕ} (hk : 1 ≤ k) : 3 ≤ longDepth k := by
  unfold longDepth; omega

theorem longDepth_add_one_le_two_pow {k : ℕ} (hk : kLong ≤ k) : longDepth k + 1 ≤ 2 ^ k := by
  unfold longDepth kLong at *
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h32 : 32 ≤ 2 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
    rw [Nat.pow_succ]
    omega

theorem longDepth_half_le_card_dat {k : ℕ} (hk : kLong ≤ k) :
    (longDepth k + 1) / 2 ≤ Fintype.card (TC.Dat k) := by
  rw [TC.card_dat]
  have h := longDepth_add_one_le_two_pow hk
  omega

/-- Effective shortened `B`-list length `⌈c N⌉₊` used in `regime1Bounds` (`unequal.tex` `[S4]`). -/
def effMB {cs : TC.LowConsts} {k : ℕ} (LP : TC.LowParams cs k) : ℕ :=
  ⌈LP.c * (4 : ℝ) ^ k⌉₊

/-- Equalised per-change scale `κ_step = γ (β c)^{-1/4} = η_β √β = η_c √c` (`[L10]`, `unequal.tex`). -/
def seqStepScale {cs : TC.LowConsts} {k : ℕ} (LP : TC.LowParams cs k) : ℝ :=
  cs.γ / Real.sqrt (Real.sqrt (LP.β * LP.c))

theorem changeScale_nonneg {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) : 0 ≤ changeScale η :=
  div_nonneg h0 (by linarith)

theorem changeScale_le_two_mul {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    changeScale η ≤ 2 * η := by
  unfold changeScale
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - η)]
  nlinarith

section ScaleLemmas

variable {cs : TC.LowConsts} {k : ℕ} (LP : TC.LowParams cs k)

theorem seqStepScale_pos : 0 < seqStepScale LP :=
  div_pos cs.γ_pos (Real.sqrt_pos.2 (Real.sqrt_pos.2 (mul_pos LP.β_pos LP.c_pos)))

theorem seqStepScale_le_γ : seqStepScale LP ≤ cs.γ := by
  have h1 : 1 ≤ Real.sqrt (Real.sqrt (LP.β * LP.c)) :=
    Real.one_le_sqrt.2 (Real.one_le_sqrt.2
      (one_le_mul_of_one_le_of_one_le LP.one_le_β LP.one_le_c))
  exact div_le_self cs.γ_pos.le h1

theorem seqStepScale_eq_ηA_mul_sqrt : seqStepScale LP = LP.η LP.β * Real.sqrt LP.β :=
  (LP.η_mul_sqrt LP.β_pos).symm

theorem seqStepScale_eq_ηB_mul_sqrt : seqStepScale LP = LP.η LP.c * Real.sqrt LP.c :=
  (LP.η_mul_sqrt LP.c_pos).symm

theorem seqStepScale_pow_four :
    (seqStepScale LP) ^ 4 = cs.γ ^ 2 * (LP.η LP.β * LP.η LP.c) := by
  have h0 : 0 ≤ LP.β * LP.c := (mul_pos LP.β_pos LP.c_pos).le
  have hden : (Real.sqrt (Real.sqrt (LP.β * LP.c))) ^ 4 = LP.β * LP.c := by
    calc (Real.sqrt (Real.sqrt (LP.β * LP.c))) ^ 4
        = ((Real.sqrt (Real.sqrt (LP.β * LP.c))) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (LP.β * LP.c)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = LP.β * LP.c := Real.sq_sqrt h0
  rw [seqStepScale, div_pow, hden, LP.η_mul_η]
  ring

theorem sqrt_pi_mul_seqStepScale_pow_four :
    Real.sqrt (LP.pi LP.β * LP.pi LP.c) * (seqStepScale LP) ^ 4 = cs.γ ^ 2 * LP.score := by
  rw [seqStepScale_pow_four, TC.LowParams.score]
  ring

theorem η_le_γ {x : ℝ} (hx : 1 ≤ x) : LP.η x ≤ cs.γ := by
  have h1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.2 hx
  have h2 : 1 ≤ Real.sqrt (Real.sqrt (LP.β * LP.c)) :=
    Real.one_le_sqrt.2 (Real.one_le_sqrt.2
      (one_le_mul_of_one_le_of_one_le LP.one_le_β LP.one_le_c))
  exact div_le_self cs.γ_pos.le (one_le_mul_of_one_le_of_one_le h1 h2)

/-- `LP.score ≤ min (LP.pi LP.β) (LP.pi LP.c)`: any error hypothesis `ε ≤ c₀ * LP.score` with
`c₀ ≤ 1` automatically satisfies `ε ≤ min (LP.pi LP.β) (LP.pi LP.c)` (used by `LAppOrderedMass`). -/
theorem score_le_min_pi : LP.score ≤ min (LP.pi LP.β) (LP.pi LP.c) := by
  have hpi_le : LP.pi LP.c ≤ LP.pi LP.β := by
    unfold TC.LowParams.pi TC.LowParams.p
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left cs.δ_pos.le LP.β_pos LP.β_le_c) LP.r_pos.le
  rw [min_eq_right hpi_le, LP.score_eq, TC.LowParams.pi, TC.LowParams.p]
  have hβ := LP.β_pos
  have hc := LP.c_pos
  have hs : 1 ≤ Real.sqrt (LP.β * LP.c) :=
    Real.one_le_sqrt.2 (one_le_mul_of_one_le_of_one_le LP.one_le_β LP.one_le_c)
  have hγ2 : cs.γ ^ 2 ≤ 1 := by nlinarith [cs.γ_pos, cs.γ_le_one]
  rw [mul_div_assoc', div_le_div_iff₀ (mul_pos (mul_pos hβ hc) (by linarith)) hc]
  have hprod : 1 ≤ LP.β * Real.sqrt (LP.β * LP.c) :=
    one_le_mul_of_one_le_of_one_le LP.one_le_β hs
  have hrδ : 0 ≤ LP.r * cs.δ := (mul_pos LP.r_pos cs.δ_pos).le
  have h1 : LP.r * cs.δ * cs.γ ^ 2 ≤ LP.r * cs.δ * (LP.β * Real.sqrt (LP.β * LP.c)) :=
    mul_le_mul_of_nonneg_left (hγ2.trans hprod) hrδ
  nlinarith [hc]

end ScaleLemmas

/-- Atypical-sector tail contribution for a single closed word of length `m` (`[L10]`(9)). -/
def closedAtypicalTail (k m : ℕ) : ℝ :=
  8 * (4 * ((2 : ℝ) ^ k) ^ 4) ^ m * (1 / 2 : ℝ) ^ (16 * 2 ^ k)

/-- Atypical-sector tail contribution for a single open word of length `m` (`[L10]`(9)). -/
def openAtypicalTail (k m : ℕ) : ℝ :=
  2 * ((2 : ℝ) ^ k) ^ 6 * (4 * ((2 : ℝ) ^ k) ^ 4) ^ m * (1 / 2 : ℝ) ^ (16 * 2 ^ k)

theorem closedAtypicalTail_nonneg (k m : ℕ) : 0 ≤ closedAtypicalTail k m := by
  unfold closedAtypicalTail; positivity

theorem openAtypicalTail_nonneg (k m : ℕ) : 0 ≤ openAtypicalTail k m := by
  unfold openAtypicalTail; positivity

theorem closedAtypicalTail_mono {k m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    closedAtypicalTail k m₁ ≤ closedAtypicalTail k m₂ := by
  unfold closedAtypicalTail
  have hbase : (1 : ℝ) ≤ 4 * ((2 : ℝ) ^ k) ^ 4 := by
    have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 4 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    linarith
  gcongr

end Constants

/-! ### Prefactors, step bounds, mask bounds and exponential-tail numerics -/

section Helpers

/-- Scalar prefactor bound for a closed word `w` with `|w| ≤ n = 2^k` and `γ ≤ 1/2`. -/
theorem seqScalarClosed_le {cs : TC.LowConsts} {k : ℕ} (LP : TC.LowParams cs k)
    (hγ : cs.γ ≤ 1 / 2) {w : List Change} (hw : Closed w) (hwlen : w.length ≤ 2 ^ k) :
    0 ≤ seqScalarClosed (LP.η LP.β) (LP.η LP.c) k (Fintype.card (TC.Dat k)) w ∧
      seqScalarClosed (LP.η LP.β) (LP.η LP.c) k (Fintype.card (TC.Dat k)) w ≤
        (2 / (2 : ℝ) ^ k) * (4 * LP.η LP.β) ^ boxCount w false *
          (4 * LP.η LP.c) ^ boxCount w true := by
  have hηA0 : 0 ≤ LP.η LP.β := (LP.η_pos LP.β_pos).le
  have hηA1 : LP.η LP.β ≤ 1 / 2 := (η_le_γ LP LP.one_le_β).trans hγ
  have hηB0 : 0 ≤ LP.η LP.c := (LP.η_pos LP.c_pos).le
  have hηB1 : LP.η LP.c ≤ 1 / 2 := (η_le_γ LP LP.one_le_c).trans hγ
  have hcf0 : 0 ≤ changeFactor (LP.η LP.β) (LP.η LP.c) k w := by
    unfold changeFactor
    exact mul_nonneg
      (pow_nonneg (mul_nonneg (changeScale_nonneg hηA0 hηA1) (by positivity)) _)
      (pow_nonneg (mul_nonneg (changeScale_nonneg hηB0 hηB1) (by positivity)) _)
  have hrd0 : 0 ≤ rowDenomClosed (Fintype.card (TC.Dat k)) w := by
    unfold rowDenomClosed; positivity
  refine ⟨mul_nonneg hcf0 hrd0, ?_⟩
  have hcf_le : changeFactor (LP.η LP.β) (LP.η LP.c) k w ≤
      (2 * LP.η LP.β * (2 : ℝ) ^ k) ^ boxCount w false *
        (2 * LP.η LP.c * (2 : ℝ) ^ k) ^ boxCount w true := by
    unfold changeFactor
    have hA := changeScale_le_two_mul hηA0 hηA1
    have hB := changeScale_le_two_mul hηB0 hηB1
    have hA0 := mul_nonneg (changeScale_nonneg hηA0 hηA1) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    have hB0 := mul_nonneg (changeScale_nonneg hηB0 hηB1) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    gcongr
  have hrd_le : rowDenomClosed (Fintype.card (TC.Dat k)) w ≤
      (2 / (2 : ℝ) ^ k) ^ (w.length + 1) := by
    have h := rowDenomClosed_le (r_h := Fintype.card (TC.Dat k)) hw
      (by rw [TC.card_dat]; exact hwlen)
    simpa [TC.card_dat, Nat.cast_pow, Nat.cast_ofNat] using h
  calc seqScalarClosed (LP.η LP.β) (LP.η LP.c) k (Fintype.card (TC.Dat k)) w
      = changeFactor (LP.η LP.β) (LP.η LP.c) k w *
          rowDenomClosed (Fintype.card (TC.Dat k)) w := rfl
    _ ≤ ((2 * LP.η LP.β * (2 : ℝ) ^ k) ^ boxCount w false *
          (2 * LP.η LP.c * (2 : ℝ) ^ k) ^ boxCount w true) *
          (2 / (2 : ℝ) ^ k) ^ (w.length + 1) :=
        mul_le_mul hcf_le hrd_le hrd0 (by positivity)
    _ = (2 / (2 : ℝ) ^ k) *
          ((2 * LP.η LP.β) ^ boxCount w false * (2 * LP.η LP.c) ^ boxCount w true) *
          (((2 : ℝ) ^ k) ^ (boxCount w false + boxCount w true) *
            (2 / (2 : ℝ) ^ k) ^ w.length) := by
        rw [mul_pow, mul_pow, pow_add, pow_succ]; ring
    _ = (2 / (2 : ℝ) ^ k) *
          ((2 * LP.η LP.β) ^ boxCount w false * (2 * LP.η LP.c) ^ boxCount w true) *
          (2 : ℝ) ^ (boxCount w false + boxCount w true) := by
        rw [boxCount_sum, ← mul_pow]
        have hne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
        rw [mul_div_cancel₀ _ hne]
    _ = (2 / (2 : ℝ) ^ k) * ((2 * LP.η LP.β) ^ boxCount w false * (2 : ℝ) ^ boxCount w false) *
          ((2 * LP.η LP.c) ^ boxCount w true * (2 : ℝ) ^ boxCount w true) := by
        rw [pow_add]; ring
    _ = (2 / (2 : ℝ) ^ k) * (4 * LP.η LP.β) ^ boxCount w false *
          (4 * LP.η LP.c) ^ boxCount w true := by
        rw [← mul_pow, ← mul_pow,
          show 2 * LP.η LP.β * 2 = 4 * LP.η LP.β by ring,
          show 2 * LP.η LP.c * 2 = 4 * LP.η LP.c by ring]

/-- Scalar prefactor bound for an open valid word `w` with `|w| + 1 ≤ n = 2^k` and `γ ≤ 1/2`. -/
theorem seqScalarOpen_le {cs : TC.LowConsts} {k : ℕ} (LP : TC.LowParams cs k)
    (hγ : cs.γ ≤ 1 / 2) {w : List Change} (hw : ValidWord w) (hwlen : w.length + 1 ≤ 2 ^ k) :
    0 ≤ seqScalarOpen (LP.η LP.β) (LP.η LP.c) k (Fintype.card (TC.Dat k)) w ∧
      seqScalarOpen (LP.η LP.β) (LP.η LP.c) k (Fintype.card (TC.Dat k)) w ≤
        (4 * LP.η LP.β) ^ boxCount w false * (4 * LP.η LP.c) ^ boxCount w true := by
  have hηA0 : 0 ≤ LP.η LP.β := (LP.η_pos LP.β_pos).le
  have hηA1 : LP.η LP.β ≤ 1 / 2 := (η_le_γ LP LP.one_le_β).trans hγ
  have hηB0 : 0 ≤ LP.η LP.c := (LP.η_pos LP.c_pos).le
  have hηB1 : LP.η LP.c ≤ 1 / 2 := (η_le_γ LP LP.one_le_c).trans hγ
  have hcf0 : 0 ≤ changeFactor (LP.η LP.β) (LP.η LP.c) k w := by
    unfold changeFactor
    exact mul_nonneg
      (pow_nonneg (mul_nonneg (changeScale_nonneg hηA0 hηA1) (by positivity)) _)
      (pow_nonneg (mul_nonneg (changeScale_nonneg hηB0 hηB1) (by positivity)) _)
  have hrd0 : 0 ≤ rowDenomOpen (Fintype.card (TC.Dat k)) w := by
    unfold rowDenomOpen; positivity
  refine ⟨mul_nonneg hcf0 hrd0, ?_⟩
  have hcf_le : changeFactor (LP.η LP.β) (LP.η LP.c) k w ≤
      (2 * LP.η LP.β * (2 : ℝ) ^ k) ^ boxCount w false *
        (2 * LP.η LP.c * (2 : ℝ) ^ k) ^ boxCount w true := by
    unfold changeFactor
    have hA := changeScale_le_two_mul hηA0 hηA1
    have hB := changeScale_le_two_mul hηB0 hηB1
    have hA0 := mul_nonneg (changeScale_nonneg hηA0 hηA1) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    have hB0 := mul_nonneg (changeScale_nonneg hηB0 hηB1) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    gcongr
  have hrd_le : rowDenomOpen (Fintype.card (TC.Dat k)) w ≤
      (2 / (2 : ℝ) ^ k) ^ w.length := by
    have h := rowDenomOpen_le (r_h := Fintype.card (TC.Dat k)) hw
      (by rw [TC.card_dat]; exact hwlen)
    simpa [TC.card_dat, Nat.cast_pow, Nat.cast_ofNat] using h
  calc seqScalarOpen (LP.η LP.β) (LP.η LP.c) k (Fintype.card (TC.Dat k)) w
      = changeFactor (LP.η LP.β) (LP.η LP.c) k w *
          rowDenomOpen (Fintype.card (TC.Dat k)) w := rfl
    _ ≤ ((2 * LP.η LP.β * (2 : ℝ) ^ k) ^ boxCount w false *
          (2 * LP.η LP.c * (2 : ℝ) ^ k) ^ boxCount w true) *
          (2 / (2 : ℝ) ^ k) ^ w.length :=
        mul_le_mul hcf_le hrd_le hrd0 (by positivity)
    _ = ((2 * LP.η LP.β) ^ boxCount w false * (2 * LP.η LP.c) ^ boxCount w true) *
          (((2 : ℝ) ^ k) ^ (boxCount w false + boxCount w true) *
            (2 / (2 : ℝ) ^ k) ^ w.length) := by
        rw [mul_pow, mul_pow, pow_add]; ring
    _ = ((2 * LP.η LP.β) ^ boxCount w false * (2 * LP.η LP.c) ^ boxCount w true) *
          (2 : ℝ) ^ (boxCount w false + boxCount w true) := by
        rw [boxCount_sum, ← mul_pow]
        have hne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
        rw [mul_div_cancel₀ _ hne]
    _ = ((2 * LP.η LP.β) ^ boxCount w false * (2 : ℝ) ^ boxCount w false) *
          ((2 * LP.η LP.c) ^ boxCount w true * (2 : ℝ) ^ boxCount w true) := by
        rw [pow_add]; ring
    _ = (4 * LP.η LP.β) ^ boxCount w false * (4 * LP.η LP.c) ^ boxCount w true := by
        rw [← mul_pow, ← mul_pow,
          show 2 * LP.η LP.β * 2 = 4 * LP.η LP.β by ring,
          show 2 * LP.η LP.c * 2 = 4 * LP.η LP.c by ring]

/-- Single-step port-bound factor at `regime1Bounds k LP.mA (effMB LP)` shifted by `j ≤ 2^k`:
at most `48 √β` for box `A` and `48 √c` for box `B`. -/
theorem boxStepBound_lowParams_le {cs : TC.LowConsts} {k : ℕ} (LP : TC.LowParams cs k)
    {j : ℕ} (hj : j ≤ 2 ^ k) (b : Bool) :
    boxStepBound k ((regime1Bounds k LP.mA (effMB LP)).addConst j) b ≤
      48 * Real.sqrt (if b then LP.c else LP.β) := by
  refine (boxStepBound_regime1Bounds_addConst_le k LP.mA (effMB LP) j b).trans ?_
  have hj_div : (j : ℝ) / (2 : ℝ) ^ k ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity)
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ k := by positivity
  have h1 : 1 + (Cr : ℝ) + (j : ℝ) / (2 : ℝ) ^ k ≤ 34 := by
    rw [Cr_eq]; norm_num; linarith
  have hN : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := (TC.TCParamsAux.four_pow_eq_sq k).symm
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have h4ge : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hmA : (LP.mA : ℝ) / ((2 : ℝ) ^ k) ^ 2 = LP.β := by
      rw [LP.hmA, hN, mul_div_cancel_right₀ _ h4pos.ne']
    have h2 : 1 + (Cr : ℝ) * (LP.mA : ℝ) / ((2 : ℝ) ^ k) ^ 2 + (j : ℝ) / (2 : ℝ) ^ k ≤
        34 * LP.β := by
      rw [mul_div_assoc, hmA, Cr_eq]; norm_num; linarith [LP.one_le_β]
    calc Real.sqrt ((1 + (Cr : ℝ) + (j : ℝ) / (2 : ℝ) ^ k) *
            (1 + (Cr : ℝ) * (LP.mA : ℝ) / ((2 : ℝ) ^ k) ^ 2 + (j : ℝ) / (2 : ℝ) ^ k))
        ≤ Real.sqrt (34 * (34 * LP.β)) :=
          Real.sqrt_le_sqrt (mul_le_mul h1 h2 (by positivity) (by norm_num))
      _ ≤ Real.sqrt ((48 * Real.sqrt LP.β) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [mul_pow, Real.sq_sqrt LP.β_pos.le]
          nlinarith [LP.β_pos]
      _ = 48 * Real.sqrt LP.β := Real.sqrt_sq (by positivity)
  · simp only [↓reduceIte]
    have hceil : (effMB LP : ℝ) ≤ LP.c * (4 : ℝ) ^ k + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg LP.c_pos.le h4pos.le)).le
    have hmB : (effMB LP : ℝ) / ((2 : ℝ) ^ k) ^ 2 ≤ LP.c + 1 := by
      rw [hN]
      calc (effMB LP : ℝ) / (4 : ℝ) ^ k
          ≤ (LP.c * (4 : ℝ) ^ k + 1) / (4 : ℝ) ^ k :=
            div_le_div_of_nonneg_right hceil h4pos.le
        _ = LP.c + 1 / (4 : ℝ) ^ k := by rw [add_div, mul_div_cancel_right₀ _ h4pos.ne']
        _ ≤ LP.c + 1 := by
            have : 1 / (4 : ℝ) ^ k ≤ 1 := div_le_one_of_le₀ h4ge h4pos.le
            linarith
    have h2 : 1 + (Cr : ℝ) * (effMB LP : ℝ) / ((2 : ℝ) ^ k) ^ 2 + (j : ℝ) / (2 : ℝ) ^ k ≤
        66 * LP.c := by
      rw [mul_div_assoc, Cr_eq]; norm_num at hmB ⊢; linarith [LP.one_le_c]
    calc Real.sqrt ((1 + (Cr : ℝ) + (j : ℝ) / (2 : ℝ) ^ k) *
            (1 + (Cr : ℝ) * (effMB LP : ℝ) / ((2 : ℝ) ^ k) ^ 2 + (j : ℝ) / (2 : ℝ) ^ k))
        ≤ Real.sqrt (34 * (66 * LP.c)) :=
          Real.sqrt_le_sqrt (mul_le_mul h1 h2 (by positivity) (by norm_num))
      _ ≤ Real.sqrt ((48 * Real.sqrt LP.c) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [mul_pow, Real.sq_sqrt LP.c_pos.le]
          nlinarith [LP.c_pos]
      _ = 48 * Real.sqrt LP.c := Real.sqrt_sq (by positivity)

/-- Any valid diagonal slot mask `basePsiMask` is a contraction on `PsiCfg`. -/
theorem normSq_basePsiMask_le {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} [Fintype κ] [DecidableEq κ]
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg)
    (v : PsiCfg P k κ → ℂ) :
    ∑ ω : PsiCfg P k κ, ‖(basePsiMask P κ baseCfg *ᵥ v) ω‖ ^ 2 ≤
      ∑ ω : PsiCfg P k κ, ‖v ω‖ ^ 2 := by
  have hslot_diag : ∀ (s : Fin P.L) (l' l : LC.Lab1 k κ),
      ((baseCfg s).toLabOp κ) l' l = if l' = l then ((baseCfg s).toLabOp κ) l l else 0 := by
    intro s l' l
    rcases hBase s with h | h | h <;> rw [h]
    · simp [SlotInsert.toLabOp, Matrix.one_apply]
    · by_cases heq : l' = l
      · subst heq; simp [SlotInsert.toLabOp]
      · simp [SlotInsert.toLabOp, LC.activeProj, LC.idleProj, Matrix.single_apply, heq]
        rintro rfl h; exact heq h
    · by_cases heq : l' = l
      · subst heq; simp [SlotInsert.toLabOp]
      · simp [SlotInsert.toLabOp, LC.idleProj, Matrix.single_apply, heq]
        rintro rfl h; exact heq h
  have hslot_norm : ∀ (s : Fin P.L) (l : LC.Lab1 k κ), ‖((baseCfg s).toLabOp κ) l l‖ ≤ 1 := by
    intro s l
    rcases hBase s with h | h | h <;> rw [h]
    · simp [SlotInsert.toLabOp]
    · simp only [SlotInsert.toLabOp, LC.activeProj, LC.idleProj, Matrix.sub_apply,
        Matrix.one_apply_eq, Matrix.single_apply]
      split_ifs <;> norm_num
    · simp only [SlotInsert.toLabOp, LC.idleProj, Matrix.single_apply]
      split_ifs <;> norm_num
  refine Finset.sum_le_sum fun ω' _ => ?_
  have hmul : (basePsiMask P κ baseCfg *ᵥ v) ω' = basePsiMask P κ baseCfg ω' ω' * v ω' := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ω']
    · intro ω _ hne
      have hzero : basePsiMask P κ baseCfg ω' ω = 0 := by
        simp only [basePsiMask, envProdOp, Matrix.of_apply]
        by_cases h12 : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
        · rw [if_pos h12]
          have hex : ∃ s : Fin P.L, ω'.2.2 s ≠ ω.2.2 s := by
            by_contra hall; push Not at hall
            exact hne (Prod.ext h12.1.symm (Prod.ext h12.2.symm (funext fun s => (hall s).symm)))
          obtain ⟨s, hs⟩ := hex
          refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
          cases hp : P.pattern s <;> cases ha : ω'.2.2 s <;> cases hb : ω.2.2 s
          · exact absurd (ha.trans hb.symm) hs
          · simp
          · simp
          · rename_i x y; cases x <;> cases y
            · dsimp only
              rw [hslot_diag]
              split_ifs with hxy
              · exact absurd (by rw [ha, hb, hxy]) hs
              · rfl
            · simp
            · simp
            · simp
          · exact absurd (ha.trans hb.symm) hs
          · simp
          · simp
          · rename_i x y; cases x <;> cases y
            · simp
            · simp
            · simp
            · dsimp only
              rw [hslot_diag]
              split_ifs with hxy
              · exact absurd (by rw [ha, hb, hxy]) hs
              · rfl
        · exact if_neg h12
      simp [hzero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdiag_norm : ‖basePsiMask P κ baseCfg ω' ω'‖ ≤ 1 := by
    simp only [basePsiMask, envProdOp, Matrix.of_apply, and_self, ↓reduceIte, norm_prod]
    refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun s _ => ?_
    cases hp : P.pattern s <;> cases ha : ω'.2.2 s
    · simp
    · rename_i x; cases x
      · exact hslot_norm s _
      · simp
    · simp
    · rename_i x; cases x
      · simp
      · exact hslot_norm s _
  rw [hmul, norm_mul, mul_pow]
  have hsq : ‖basePsiMask P κ baseCfg ω' ω'‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (basePsiMask P κ baseCfg ω' ω'), hdiag_norm]
  calc ‖basePsiMask P κ baseCfg ω' ω'‖ ^ 2 * ‖v ω'‖ ^ 2
      ≤ 1 * ‖v ω'‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = ‖v ω'‖ ^ 2 := one_mul _

/-- Unconditional norm bound `‖basePsiMask *ᵥ ψ_π‖² ≤ 1` for isometric regime-1 boxes. -/
theorem normSq_basePsiMask_ψ_le_one {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : TC.Sectors k D)
    {pA ηA pB ηB r : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (π : Bool) (θ : LC.Theta1 k κ)
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg) :
    ∑ ω : PsiCfg P k κ,
        ‖(basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r π θ) ω‖ ^ 2 ≤ 1 := by
  have h := normSq_one_sub_liftEnv_mulVec_ψ_le P S pA ηA pB ηB r π θ hBase
    (G := (0 : CMatrix (LowEnv P k κ)))
    (by simp [Matrix.IsHermitian]) (by simp) (by simp [Commute, SemiconjBy])
  have hlift0 : liftEnv P k κ (0 : CMatrix (LowEnv P k κ)) = 0 := by
    ext ω' ω; simp [liftEnv]
  rw [hlift0, sub_zero, Matrix.one_mulVec, Matrix.kronecker_zero, sub_zero] at h
  rw [finalExp_one P _ _ (LC.boxA1_iso S hpA hηA θ) (LC.boxB1_iso S hpB hηB hr θ),
    LC.basisInput_norm S π] at h
  exact h

/-- Specialization of `LAppChangeOps.normSq_exceptional_regime1_le` to `LP : TC.LowParams cs k`
with effective `B`-list bound `effMB LP = ⌈c N⌉₊`. -/
theorem normSq_exceptional_lowParams_le {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S : TC.Sectors k D)
    (hCount : P.CountLE LP.mA LP.mB) (π : Bool) (θ : LC.Theta1 k (TC.Dat k))
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg) :
    ∑ ω : PsiCfg P k (TC.Dat k),
        ‖((1 - liftEnv P k (TC.Dat k) (rowSectorProj P k (TC.Dat k)
            (openSlots P baseCfg false) (openSlots P baseCfg true)
            (regime1Bounds k LP.mA (effMB LP)))) *ᵥ
          (basePsiMask P (TC.Dat k) baseCfg *ᵥ
            ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)) ω‖ ^ 2 ≤
      4 * (1 / 2 : ℝ) ^ (Cr * 2 ^ k + 1) := by
  have hopenA : (openSlots P baseCfg false).card ≤ LP.mA :=
    (Finset.card_filter_le _ _).trans (by simpa [card_slotSet] using hCount.countA_le)
  have hopenB : (openSlots P baseCfg true).card ≤ LP.mB :=
    (Finset.card_filter_le _ _).trans (by simpa [card_slotSet] using hCount.countB_le)
  have hCA : ((openSlots P baseCfg false).card : ℝ) * LP.p LP.β ≤ ((2 : ℝ) ^ k) ^ 2 := by
    calc ((openSlots P baseCfg false).card : ℝ) * LP.p LP.β
        ≤ (LP.mA : ℝ) * LP.p LP.β :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hopenA) (LP.p_pos LP.β_pos).le
      _ = cs.δ * (4 : ℝ) ^ k := LP.expected_successes.1
      _ ≤ 1 * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_right cs.δ_le_one (by positivity)
      _ = ((2 : ℝ) ^ k) ^ 2 := by rw [one_mul, TC.TCParamsAux.four_pow_eq_sq]
  have hCB : ((openSlots P baseCfg true).card : ℝ) * (LP.r * LP.p LP.c) ≤ ((2 : ℝ) ^ k) ^ 2 := by
    calc ((openSlots P baseCfg true).card : ℝ) * (LP.r * LP.p LP.c)
        ≤ (LP.mB : ℝ) * (LP.r * LP.p LP.c) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hopenB)
            (mul_nonneg LP.r_pos.le (LP.p_pos LP.c_pos).le)
      _ = LP.r * (LP.mB : ℝ) * LP.p LP.c := by ring
      _ = cs.δ * (4 : ℝ) ^ k := LP.expected_successes.2
      _ ≤ 1 * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_right cs.δ_le_one (by positivity)
      _ = ((2 : ℝ) ^ k) ^ 2 := by rw [one_mul, TC.TCParamsAux.four_pow_eq_sq]
  have hPB : ((openSlots P baseCfg true).card : ℝ) * LP.r ≤ (effMB LP : ℝ) := by
    calc ((openSlots P baseCfg true).card : ℝ) * LP.r
        ≤ (LP.mB : ℝ) * LP.r :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hopenB) LP.r_pos.le
      _ = LP.r * (LP.mB : ℝ) := mul_comm _ _
      _ = LP.c * (4 : ℝ) ^ k := LP.expected_active
      _ ≤ (effMB LP : ℝ) := Nat.le_ceil _
  have hnmA : (2 ^ k) ^ 2 ≤ LP.mA := by
    have hR : ((2 : ℝ) ^ k) ^ 2 ≤ (LP.mA : ℝ) := by
      rw [← TC.TCParamsAux.four_pow_eq_sq]; exact LP.N_le_mA
    exact_mod_cast hR
  have hnmB : (2 ^ k) ^ 2 ≤ effMB LP := by
    have hR : ((2 : ℝ) ^ k) ^ 2 ≤ (effMB LP : ℝ) := by
      rw [← TC.TCParamsAux.four_pow_eq_sq]
      calc (4 : ℝ) ^ k = 1 * (4 : ℝ) ^ k := (one_mul _).symm
        _ ≤ LP.c * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_right LP.one_le_c (by positivity)
        _ ≤ (effMB LP : ℝ) := Nat.le_ceil _
    exact_mod_cast hR
  exact normSq_exceptional_regime1_le P S
    ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
    ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
    ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
    ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
    ⟨LP.r_pos.le, LP.r_le⟩ π θ hBase hCA hopenA hnmA hCB hPB hnmB

namespace LAppLongTermsAux

private theorem poly_le_eight_two_pow {k : ℕ} (hk : kLong ≤ k) :
    128 * k ^ 2 + 102 * k + 4 ≤ 8 * 2 ^ k := by
  unfold kLong at hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [show 2 ^ (m + 1) = 2 * 2 ^ m by ring, show (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 by ring]
    nlinarith

private theorem lin_le_eight_two_pow {k : ℕ} (hk : kLong ≤ k) :
    20 * k + 2 ≤ 8 * 2 ^ k := by
  have hp := poly_le_eight_two_pow hk
  nlinarith

private theorem mul_openAtypicalTail_le {k : ℕ} (hk : kLong ≤ k) :
    (2 : ℝ) ^ longDepth k * openAtypicalTail k (longDepth k) ≤ (1 / 2 : ℝ) ^ (8 * 2 ^ k) := by
  have hpoly : 128 * k ^ 2 + 102 * k + 1 ≤ 8 * 2 ^ k := by
    have := poly_le_eight_two_pow hk; omega
  have hrew : (2 : ℝ) ^ longDepth k * openAtypicalTail k (longDepth k) =
      (2 : ℝ) ^ (128 * k ^ 2 + 102 * k + 1) * (1 / 2 : ℝ) ^ (16 * 2 ^ k) := by
    unfold openAtypicalTail longDepth
    have h1 : (4 * ((2 : ℝ) ^ k) ^ 4) ^ (32 * k) = (2 : ℝ) ^ (64 * k + 128 * k ^ 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_mul]
      congr 1; ring
    have h2 : ((2 : ℝ) ^ k) ^ 6 = (2 : ℝ) ^ (6 * k) := by rw [← pow_mul]; congr 1; ring
    rw [h1, h2]
    calc (2 : ℝ) ^ (32 * k) * (2 * (2 : ℝ) ^ (6 * k) * (2 : ℝ) ^ (64 * k + 128 * k ^ 2) *
            (1 / 2 : ℝ) ^ (16 * 2 ^ k))
        = ((2 : ℝ) ^ (32 * k) * (2 : ℝ) ^ 1 * (2 : ℝ) ^ (6 * k) *
            (2 : ℝ) ^ (64 * k + 128 * k ^ 2)) * (1 / 2 : ℝ) ^ (16 * 2 ^ k) := by ring
      _ = (2 : ℝ) ^ (128 * k ^ 2 + 102 * k + 1) * (1 / 2 : ℝ) ^ (16 * 2 ^ k) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 2; ring
  rw [hrew]
  calc (2 : ℝ) ^ (128 * k ^ 2 + 102 * k + 1) * (1 / 2 : ℝ) ^ (16 * 2 ^ k)
      ≤ (2 : ℝ) ^ (8 * 2 ^ k) * (1 / 2 : ℝ) ^ (16 * 2 ^ k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hpoly) (by positivity)
    _ = (2 : ℝ) ^ (8 * 2 ^ k) * ((1 / 2 : ℝ) ^ (8 * 2 ^ k) * (1 / 2 : ℝ) ^ (8 * 2 ^ k)) := by
        rw [← pow_add, show 8 * 2 ^ k + 8 * 2 ^ k = 16 * 2 ^ k by ring]
    _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ (8 * 2 ^ k) * (1 / 2 : ℝ) ^ (8 * 2 ^ k) := by
        rw [mul_pow]; ring
    _ = (1 / 2 : ℝ) ^ (8 * 2 ^ k) := by norm_num

end LAppLongTermsAux

/-- At depth `L = longDepth k` with `k ≥ kLong`, the open atypical tail is at most `exp(-c_s n)`. -/
theorem atypical_open_le_exp {k : ℕ} (hk : kLong ≤ k) :
    (2 : ℝ) ^ longDepth k * openAtypicalTail k (longDepth k) ≤
      Real.exp (-(csExp * (2 : ℝ) ^ k)) := by
  refine (LAppLongTermsAux.mul_openAtypicalTail_le hk).trans ?_
  rw [csExp_eq, one_mul, Real.exp_neg, one_div, inv_pow]
  refine inv_anti₀ (Real.exp_pos _) ?_
  have he : Real.exp 1 ≤ (2 : ℝ) ^ 8 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      calc Real.exp (1 / 2 : ℝ) = Real.exp (1 / 2 : ℝ) * 1 := (mul_one _).symm
        _ ≤ Real.exp (1 / 2 : ℝ) * (2 * (Real.exp (1 / 2 : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_left (by linarith) hpos.le
        _ = 2 := by field_simp
    calc Real.exp 1 = Real.exp ((2 : ℕ) * (1 / 2 : ℝ)) := by norm_num
      _ = (Real.exp (1 / 2 : ℝ)) ^ 2 := Real.exp_nat_mul _ 2
      _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h2 2
      _ ≤ (2 : ℝ) ^ 8 := by norm_num
  calc Real.exp ((2 : ℝ) ^ k)
      = Real.exp ((2 ^ k : ℕ) * 1) := by simp
    _ = (Real.exp 1) ^ (2 ^ k) := Real.exp_nat_mul 1 (2 ^ k)
    _ ≤ ((2 : ℝ) ^ 8) ^ (2 ^ k) := pow_le_pow_left₀ (Real.exp_pos 1).le he (2 ^ k)
    _ = (2 : ℝ) ^ (8 * 2 ^ k) := (pow_mul _ _ _).symm

/-- At depth `L = longDepth k` with `k ≥ kLong`, the combined closed and open atypical tails are
at most `(1/2) n^{-20}`. -/
theorem atypical_total_le_half_inv_pow20 {k : ℕ} (hk : kLong ≤ k) :
    (2 : ℝ) ^ longDepth k * closedAtypicalTail k (longDepth k) +
      (2 : ℝ) ^ longDepth k * openAtypicalTail k (longDepth k) ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ k) ^ (-20 : ℤ) := by
  have hk1 : 1 ≤ k := le_trans (by norm_num [kLong]) hk
  have hcl_le_op : closedAtypicalTail k (longDepth k) ≤ openAtypicalTail k (longDepth k) := by
    unfold closedAtypicalTail openAtypicalTail
    have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk1
    have h8 : (8 : ℝ) ≤ 2 * ((2 : ℝ) ^ k) ^ 6 := by
      have : (2 : ℝ) ^ 6 ≤ ((2 : ℝ) ^ k) ^ 6 := pow_le_pow_left₀ (by norm_num) h2k 6
      linarith
    gcongr
  have hlin : 20 * k + 2 ≤ 8 * 2 ^ k := LAppLongTermsAux.lin_le_eight_two_pow hk
  calc (2 : ℝ) ^ longDepth k * closedAtypicalTail k (longDepth k) +
          (2 : ℝ) ^ longDepth k * openAtypicalTail k (longDepth k)
      ≤ 2 * ((2 : ℝ) ^ longDepth k * openAtypicalTail k (longDepth k)) := by
        have := mul_le_mul_of_nonneg_left hcl_le_op (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ longDepth k)
        linarith
    _ ≤ 2 * (1 / 2 : ℝ) ^ (8 * 2 ^ k) :=
        mul_le_mul_of_nonneg_left (LAppLongTermsAux.mul_openAtypicalTail_le hk) (by norm_num)
    _ ≤ 2 * (1 / 2 : ℝ) ^ (20 * k + 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlin)
          (by norm_num)
    _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ k) ^ (-20 : ℤ) := by
        rw [_root_.zpow_neg, show (20 : ℤ) = (20 : ℕ) by rfl, zpow_natCast, ← pow_mul, mul_comm k 20,
          pow_add, one_div, inv_pow]
        norm_num
        ring

/-- At depth `L = longDepth k` with `1 ≤ k` and `0 ≤ x ≤ 1/2`, the typical open remainder factor
`2 n^6 x^L` is at most `(1/2) n^{-20}`. -/
theorem typical_open_le_half_inv_pow20 {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ 1 / 2) :
    2 * ((2 : ℝ) ^ k) ^ 6 * x ^ longDepth k ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ k) ^ (-20 : ℤ) := by
  calc 2 * ((2 : ℝ) ^ k) ^ 6 * x ^ longDepth k
      ≤ 2 * ((2 : ℝ) ^ k) ^ 6 * (1 / 2 : ℝ) ^ longDepth k := by
        gcongr
    _ = (2 : ℝ) ^ (6 * k + 1) / (2 : ℝ) ^ (32 * k) := by
        unfold longDepth
        rw [← pow_mul, pow_succ, one_div, inv_pow, mul_comm k 6, div_eq_mul_inv]
        ring
    _ ≤ 1 / (2 : ℝ) ^ (20 * k + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ k) ^ (-20 : ℤ) := by
        rw [_root_.zpow_neg, show (20 : ℤ) = (20 : ℕ) by rfl, zpow_natCast, ← pow_mul, mul_comm k 20,
          pow_succ, one_div, one_div, mul_inv]
        ring

end Helpers

end

end Indefinite.LApp
