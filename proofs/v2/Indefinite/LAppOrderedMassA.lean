import Indefinite.LAppLongTerms
import Indefinite.LAppExceptional
import Indefinite.LAppTestsLow
import Indefinite.LCScore

/-!
# Low-range ordered mass, part A: constants, joint outward list and contractions
(`LAppOrderedMassA`)

First, self-contained part of the Tier C module `LAppOrderedMass` (row `LAppOrderedMass` of
Tier C outline Part 5.7, Lemma 9 chain), split at a lemma boundary following
Tier C outline 3.2.  Consumers (`LAppWeightsDef`, `LAppRetained`, `LAppFixedWeights`)
import `Indefinite.LAppOrderedMass`, which imports and re-exports this file.

**Paper.**  Appendix C (`sections/locations.tex`), subsections `app:port` (`eq:rows`,
`eq:jointrow`), `app:sequences` (lines 273–285, `eq:orderedmass`), and Appendix F
(`sections/unequal.tex`, lines 66–79):
* Constants for `[L11]` and `[L12]`: with `effMB LP = ⌈c N⌉₊ ≤ n³`, `1 + a_{effMB}/N ≤ 50`,
  `1 + C_r = 33`, giving `CW_raw = 6600`, `CW = 13201`, `c0Ord = 1/64`,
  `c2Ord = 1 / (4 · 64² · CW)`, and the explicit threshold
  `nOrd cs = max nLong ⌈202 / (δ γ²)⌉₊`.
* The joint outward list `(I_t, O_t)` on `P`-tagged calls (`envJointSites`, `midJointSectorProj`)
  has `EffectLE` of weight `r / n` on box `B` and `1 / n` on box `A` (`box1_tagPJoint_effectLE`),
  giving the weighted `[L9]` tail `joint_row_tail_weighted` and the `LowParams` exceptional-mass
  bounds `normSq_one_sub_jointSector_ψ_le` and `normSq_one_sub_freshCSector_ψ_le`.
* Contraction and commutation lemmas for `braFO`, `braPair`, `midCenterOp` and `Γ` used by `[L11]`
  and `[L20]`.

**Plan.**  Tier C outline Part 5.7 (row `LAppOrderedMass`: imports `LAppLongTerms`,
`LAppExceptional`, `LAppTestsLow`, `LCScore`), Part 3.2 (split rule), R5, R21;
lower-bound appendix outline §1.B `[L9]`, `[L11]`, `[L12]`, §1.F (constants), §2.B `[L9]`, `[L11]`,
`[L12]`, §5.3 entry `LAppOrderedMass`.

## Contents

* **Constants & arithmetic:** `CW_raw`, `CW`, `c0Ord`, `c2Ord`, `nOrd`, `effMB_le_cube`,
  `one_add_jointRow_effMB_div_le`, `card_slotSet_le_pow4`, `Cs_mul_γ_le_half_of_sq`,
  `tail_atypical_le_δ`, `inv_pow20_le_score_div_64`, `ord_path0_mass_le`,
  `re_integral_psiScore_ge`.
* **Joint outward list & `[L9]` tails:** `envJointSites`, `midJointSectorProj`,
  `slotFamily_joint_sectorProj_eq`, `box1_tagPJoint_effectLE`, `joint_row_tail_weighted`,
  `normSq_one_sub_jointSector_ψ_le`, `normSq_one_sub_freshCSector_ψ_le`.
* **Contractions & commutations:** `Γ_mul_op1_slotOut_one`, `braFO_mul_liftEnv_joint`,
  `midCenterOp_commute_midJointSectorProj`, `normSq_braFO_mulVec_le`, `normSq_braPair_mulVec_le`,
  `normSq_midCenterOp_mulVec_le`.

## Proof routes

* `effMB_le_cube`, `one_add_jointRow_effMB_div_le`: use `LP.two_le_n`, `LP.c_le`, `cs.α_le_one`,
  `Nat.ceil_lt_add_one`, `jointRow_lt` and `Cj_eq`.
* `tail_atypical_le_δ`: prove `11 * k ≤ 32 * 2 ^ k + 1` by induction on `k`, so
  `((2 : ℝ) ^ k) ^ 10 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) ≤ ((2 : ℝ) ^ k)⁻¹`.
* `inv_pow20_le_score_div_64`: `LP.β * LP.b ^ 2 ≤ ((2 : ℝ) ^ k) ^ 5` (from `LP.β_le_c`,
  `LP.c_le`, `LP.b_le_N`), `LP.base_score_ge`, and `64 / (cs.δ * cs.γ ^ 2) ≤ 2 ^ k ≤ (2 ^ k) ^ 15`.
* `box1_tagPJoint_effectLE`: apply `box1_tagPJoint_effect`, show `partialTraceB Y ≤ Y.trace • 1`
  for `Y.PosSemidef`, and bound `coreOp |0⟩⟨0| 1 1 = pathProj .zero ≤ 1` with `0 ≤ 1 - η ≤ 1`
  (add `0 ≤ η` if needed — note `box1_tagPJoint_effectLE` carries `hη : 0 ≤ η` and `hη1 : η ≤ 1`).
* `joint_row_tail_weighted`: verbatim copy of `LAppExceptional.joint_row_tail`'s proof using
  `exceptional_mass_le_of_effect` at `N = n ^ 2`, `z' = z * n`, `a = jointRow n ℓ + 1`.
* `normSq_one_sub_jointSector_ψ_le`, `normSq_one_sub_freshCSector_ψ_le`: use
  `normSq_one_sub_liftEnv_mulVec_ψ_le` at `baseCfg = fun _ => .full` (`baseEnvMask = 1`),
  `slotFamily_joint_sectorProj_eq` / `slotFamily_fresh_sectorProj_eq`, `joint_row_tail_weighted`
  (with `effMB LP` and `32 * n ≤ jointRow n (effMB LP)`) / `rowC_tail` (`LP.expected_successes`).
* `normSq_braFO_mulVec_le`, `normSq_braPair_mulVec_le`: expand `star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) =
  star v ⬝ᵥ (Mᴴ * M *ᵥ v)`; `braFOᴴ * braFO = tagCProj s * bellAt .out (Oreg s)` (and the
  analogous formula for `braPair`) is a Hermitian idempotent contraction.
* `normSq_midCenterOp_mulVec_le`: factor `midCenterOp M_R M_I = midCenterOp M_R 1 * midCenterOp 1 M_I`
  and bound each factor fiberwise via `Matrix.l2_opNorm_mulVec`.

Private helpers go in the namespace `Indefinite.LApp.LAppOrderedMassAux`.
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Constants and elementary arithmetic for `[L11]` and `[L12]` -/

section Constants

/-- Raw pointwise constant of `[L11]` (`2 * (1 + a_{effMB}/N) * 2 * (1 + C_r) = 2 * 50 * 2 * 33`). -/
def CW_raw : ℝ := 6600

theorem CW_raw_eq : CW_raw = 6600 := rfl

theorem CW_raw_pos : (0 : ℝ) < CW_raw := by rw [CW_raw_eq]; norm_num

/-- Total squared-norm constant `C_W` of `[L11]` (`= 2 * CW_raw + 1`). -/
def CW : ℝ := 13201

theorem CW_eq : CW = 13201 := rfl

theorem CW_pos : (0 : ℝ) < CW := by rw [CW_eq]; norm_num

/-- Small-error constant `c₀ = 1/64` of `[L12]`: `ε ≤ c₀ * LP.score`. -/
def c0Ord : ℝ := 1 / 64

theorem c0Ord_eq : c0Ord = 1 / 64 := rfl

theorem c0Ord_pos : (0 : ℝ) < c0Ord := by rw [c0Ord_eq]; norm_num

theorem c0Ord_le_one : c0Ord ≤ 1 := by rw [c0Ord_eq]; norm_num

/-- Ordered-mass constant `c₂ = 1 / (4 * 64² * C_W)` of `[L12]`. -/
def c2Ord : ℝ := 1 / (4 * 64 ^ 2 * CW)

theorem c2Ord_eq : c2Ord = 1 / (4 * 64 ^ 2 * CW) := rfl

theorem c2Ord_pos : (0 : ℝ) < c2Ord := by
  rw [c2Ord_eq]
  have := CW_pos
  positivity

/-- Explicit dimension threshold `n₀(δ, γ)` for `[L11]` and `[L12]`. -/
def nOrd (cs : TC.LowConsts) : ℕ :=
  max nLong ⌈202 / (cs.δ * cs.γ ^ 2)⌉₊

theorem nLong_le_nOrd (cs : TC.LowConsts) : nLong ≤ nOrd cs :=
  le_max_left _ _

theorem two_pow_sq_eq_four_pow_ord (k : ℕ) : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
  rw [← pow_mul, mul_comm k 2, pow_mul]
  norm_num

theorem effMB_le_cube {cs : TC.LowConsts} {k : ℕ} (LP : TC.LowParams cs k) :
    effMB LP ≤ (2 ^ k) ^ 3 := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := LP.two_le_n
  have hcube : (8 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 3 := by nlinarith [sq_nonneg ((2 : ℝ) ^ k)]
  have hc : LP.c ≤ (2 : ℝ) ^ k / 2 := by
    have h1 := LP.c_le
    have hα := cs.α_le_one
    nlinarith
  have hN : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := (two_pow_sq_eq_four_pow_ord k).symm
  have hlt : (effMB LP : ℝ) < LP.c * (4 : ℝ) ^ k + 1 :=
    Nat.ceil_lt_add_one (by have := LP.c_pos; positivity)
  have hle : (effMB LP : ℝ) ≤ ((2 : ℝ) ^ k) ^ 3 := by
    rw [hN] at hlt
    have hprod : LP.c * ((2 : ℝ) ^ k) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 3 / 2 := by
      nlinarith [sq_nonneg ((2 : ℝ) ^ k)]
    linarith
  exact_mod_cast hle

theorem one_add_jointRow_effMB_div_le {cs : TC.LowConsts} {k : ℕ} (LP : TC.LowParams cs k) :
    1 + (jointRow (2 ^ k) (effMB LP) : ℝ) / (4 : ℝ) ^ k ≤ 50 := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := LP.two_le_n
  have hN : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := (two_pow_sq_eq_four_pow_ord k).symm
  have hNpos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hm : (effMB LP : ℝ) ≤ ((2 : ℝ) ^ k) ^ 3 := by exact_mod_cast effMB_le_cube LP
  have hsq : Real.sqrt (((2 ^ k : ℕ) : ℝ) * (effMB LP : ℝ)) ≤ ((2 : ℝ) ^ k) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg ((2 : ℝ) ^ k)]
  have hjr : (jointRow (2 ^ k) (effMB LP) : ℝ) <
      32 * (Real.sqrt (((2 ^ k : ℕ) : ℝ) * (effMB LP : ℝ)) + ((2 ^ k : ℕ) : ℝ)) + 1 := by
    have h := jointRow_lt (2 ^ k) (effMB LP)
    rwa [Cj_eq, Nat.cast_ofNat] at h
  have hbound : (jointRow (2 ^ k) (effMB LP) : ℝ) ≤ 49 * (4 : ℝ) ^ k := by
    rw [Nat.cast_pow, Nat.cast_ofNat] at hjr hsq
    rw [hN]
    nlinarith
  have hdiv : (jointRow (2 ^ k) (effMB LP) : ℝ) / (4 : ℝ) ^ k ≤ 49 :=
    (div_le_iff₀ hNpos).mpr hbound
  linarith

theorem card_slotSet_le_pow4 {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {cs : TC.LowConsts} (LP : TC.LowParams cs k) (hCount : P.CountLE LP.mA LP.mB) (b : Bool) :
    ((slotSet P b).card : ℝ) ≤ ((2 : ℝ) ^ k) ^ 4 := by
  have hle : (slotSet P b).card ≤ LP.mB := by
    rw [card_slotSet]
    cases b
    · exact hCount.1.trans LP.mA_le_mB
    · exact hCount.2
  have h1 : ((slotSet P b).card : ℝ) ≤ (LP.mB : ℝ) := by exact_mod_cast hle
  have h2 : (LP.mB : ℝ) ≤ (4 : ℝ) ^ k * (4 : ℝ) ^ k := by
    rw [LP.hmB]
    exact mul_le_mul_of_nonneg_right LP.b_le_N (by positivity)
  have h3 : (4 : ℝ) ^ k * (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 4 := by
    rw [← two_pow_sq_eq_four_pow_ord k]
    ring
  linarith

theorem Cs_mul_γ_le_half_of_sq {γ : ℝ} (hγ : 4 * Cs ^ 4 * γ ^ 2 ≤ 1 / 64) :
    Cs * γ ≤ 1 / 2 := by
  have hCs : 1 ≤ Cs := one_le_Cs
  have hsq : (Cs * γ) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have h1 : 4 * Cs ^ 2 * (Cs * γ) ^ 2 = 4 * Cs ^ 4 * γ ^ 2 := by ring
    nlinarith [sq_nonneg (Cs * γ)]
  nlinarith [sq_nonneg (Cs * γ - 1 / 2)]

theorem tail_atypical_le_δ {cs : TC.LowConsts} {k : ℕ} (hn : nOrd cs ≤ 2 ^ k) :
    202 * ((2 : ℝ) ^ k) ^ 8 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) ≤ cs.δ / (4 : ℝ) ^ k := by
  have h11_all : ∀ m : ℕ, 11 * m ≤ 32 * 2 ^ m + 1 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega
  have h11 : 11 * k ≤ 32 * 2 ^ k + 1 := h11_all k
  have hpow : (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) ≤ (1 / 2 : ℝ) ^ (11 * k) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h11
  have hn_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2pow : (1 / 2 : ℝ) ^ (11 * k) = (((2 : ℝ) ^ k) ^ 11)⁻¹ := by
    rw [one_div, inv_pow, ← pow_mul, mul_comm 11 k, pow_mul]
  have hceil : 202 / (cs.δ * cs.γ ^ 2) ≤ (2 : ℝ) ^ k := by
    have h1 : ⌈202 / (cs.δ * cs.γ ^ 2)⌉₊ ≤ 2 ^ k := (le_max_right _ _).trans hn
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hδ : 202 / cs.δ ≤ (2 : ℝ) ^ k := by
    have hγ2 : cs.γ ^ 2 ≤ 1 := by nlinarith [cs.γ_pos, cs.γ_le_one]
    have hden : cs.δ * cs.γ ^ 2 ≤ cs.δ := by nlinarith [cs.δ_pos]
    exact (div_le_div_of_nonneg_left (by norm_num) (mul_pos cs.δ_pos (pow_pos cs.γ_pos 2))
      hden).trans hceil
  have h5 : 202 / (2 : ℝ) ^ k ≤ cs.δ := by
    rw [div_le_iff₀ hn_pos]
    rw [div_le_iff₀ cs.δ_pos] at hδ
    linarith
  calc 202 * ((2 : ℝ) ^ k) ^ 8 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)
      ≤ 202 * ((2 : ℝ) ^ k) ^ 8 * (((2 : ℝ) ^ k) ^ 11)⁻¹ := by
        rw [← h2pow]; gcongr
    _ = (202 / (2 : ℝ) ^ k) / (4 : ℝ) ^ k := by
        rw [← two_pow_sq_eq_four_pow_ord k]
        field_simp [hn_pos.ne']
    _ ≤ cs.δ / (4 : ℝ) ^ k := div_le_div_of_nonneg_right h5 (by positivity)

theorem inv_pow20_le_score_div_64 {cs : TC.LowConsts} {k : ℕ} (LP : TC.LowParams cs k)
    (hn : nOrd cs ≤ 2 ^ k) :
    ((2 : ℝ) ^ k) ^ (-20 : ℤ) ≤ LP.score / 64 := by
  have hn_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hn_one : (1 : ℝ) ≤ (2 : ℝ) ^ k := by linarith [LP.two_le_n]
  have hβ : LP.β ≤ (2 : ℝ) ^ k := by
    have h1 := LP.β_le_c
    have h2 := LP.c_le
    have hα := cs.α_le_one
    nlinarith
  have hb : LP.b ≤ ((2 : ℝ) ^ k) ^ 2 := by
    simpa only [two_pow_sq_eq_four_pow_ord k] using LP.b_le_N
  have hprod : LP.β * LP.b ^ 2 ≤ ((2 : ℝ) ^ k) ^ 5 := by
    calc LP.β * LP.b ^ 2
        ≤ (2 : ℝ) ^ k * (((2 : ℝ) ^ k) ^ 2) ^ 2 := by
          gcongr
          exact LP.b_pos.le
      _ = ((2 : ℝ) ^ k) ^ 5 := by ring
  have hsc : cs.δ * cs.γ ^ 2 / ((2 : ℝ) ^ k) ^ 5 ≤ LP.score := by
    have hnum : 0 ≤ cs.δ * cs.γ ^ 2 := mul_nonneg cs.δ_pos.le (sq_nonneg cs.γ)
    exact (div_le_div_of_nonneg_left hnum
      (mul_pos LP.β_pos (pow_pos LP.b_pos 2)) hprod).trans LP.base_score_ge
  have hceil : 202 / (cs.δ * cs.γ ^ 2) ≤ (2 : ℝ) ^ k := by
    have h1 : ⌈202 / (cs.δ * cs.γ ^ 2)⌉₊ ≤ 2 ^ k := (le_max_right _ _).trans hn
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have h64 : 64 / (cs.δ * cs.γ ^ 2) ≤ ((2 : ℝ) ^ k) ^ 15 := by
    calc 64 / (cs.δ * cs.γ ^ 2)
        ≤ 202 / (cs.δ * cs.γ ^ 2) :=
          div_le_div_of_nonneg_right (by norm_num) (mul_pos cs.δ_pos (pow_pos cs.γ_pos 2)).le
      _ ≤ (2 : ℝ) ^ k := hceil
      _ ≤ ((2 : ℝ) ^ k) ^ 15 := le_self_pow₀ hn_one (by norm_num)
  have hden : 64 / ((2 : ℝ) ^ k) ^ 15 ≤ cs.δ * cs.γ ^ 2 := by
    have hpos : (0 : ℝ) < cs.δ * cs.γ ^ 2 := mul_pos cs.δ_pos (pow_pos cs.γ_pos 2)
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hpos] at h64
    linarith
  have hzpow : ((2 : ℝ) ^ k) ^ (-20 : ℤ) = (1 / ((2 : ℝ) ^ k) ^ 15) / ((2 : ℝ) ^ k) ^ 5 := by
    rw [_root_.zpow_neg, show (20 : ℤ) = (20 : ℕ) from rfl, zpow_natCast]
    field_simp [hn_pos.ne']
  rw [hzpow]
  calc (1 / ((2 : ℝ) ^ k) ^ 15) / ((2 : ℝ) ^ k) ^ 5
      = (64 / ((2 : ℝ) ^ k) ^ 15) / ((2 : ℝ) ^ k) ^ 5 / 64 := by ring
    _ ≤ (cs.δ * cs.γ ^ 2) / ((2 : ℝ) ^ k) ^ 5 / 64 := by gcongr
    _ ≤ LP.score / 64 := by gcongr

/-- Bridge from `LCScore.circuit1_path0_mass_le_of_error` to `ψ` (plan `‖ψ_π‖² ≤ π_last + ε`). -/
theorem ord_path0_mass_le {D k : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {cs : TC.LowConsts}
    (LP : TC.LowParams cs k) (S : TC.Sectors k D) {ε : ℝ} (π : Bool)
    (θ : LC.Theta1 k (TC.Dat k))
    (hε : P.error (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
        (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso)
        (TC.krausOf_complete (LC.boxA1_iso S
          ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
          ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩ θ))
        (TC.krausOf_complete (LC.boxB1_iso S
          ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
          ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
          ⟨LP.r_pos.le, LP.r_le⟩ θ)) ≤ ε) :
    ∑ ω : PsiCfg P k (TC.Dat k),
        ‖ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ ω‖ ^ 2 ≤
      LP.pi (if π then LP.β else LP.c) + ε := by
  rw [normSq_ψ_eq_ctrlPath0Proj]
  have h := LC.circuit1_path0_mass_le_of_error (P := P) S
    ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
    ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
    ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
    ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
    ⟨LP.r_pos.le, LP.r_le⟩ π θ hε
  change ∑ ω, ‖(LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k))
      (LC.ctrlPath0Proj S (LC.orderCtrl π)) *ᵥ
      LC.corr1W P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ω‖ ^ 2 ≤ _
  refine h.trans_eq ?_
  cases π <;> simp [TC.LowParams.pi, add_comm]

/-- Bridge from `LCScore.circuit_score_low_of_error` to `psiScore`. -/
theorem re_integral_psiScore_ge {D k : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {cs : TC.LowConsts}
    (LP : TC.LowParams cs k) (S : TC.Sectors k D) {ε : ℝ}
    (hε : ∀ θ : LC.Theta1 k (TC.Dat k),
      P.error (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
        (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso)
        (TC.krausOf_complete (LC.boxA1_iso S
          ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
          ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩ θ))
        (TC.krausOf_complete (LC.boxB1_iso S
          ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
          ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
          ⟨LP.r_pos.le, LP.r_le⟩ θ)) ≤ ε) :
    LP.score / 8 - 2 * ε ≤
      (∫ θ, psiScore P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r θ
        ∂LC.mu1 k (TC.Dat k)).re := by
  have heq : ∀ θ : LC.Theta1 k (TC.Dat k),
      psiScore P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r θ =
        LC.circuitScore P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r θ := by
    intro θ
    rw [psiScore, LC.circuitScore_eq_sum]
    rfl
  simp_rw [heq]
  rw [LC.re_integral_circuitScore]
  exact LC.circuit_score_low_of_error (P := P) S LP hε

end Constants

/-! ### Joint outward site family `(I_t, O_t)` and weighted `[L9]` tails -/

section JointOutward

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [DecidableEq κ]

variable (k κ) in
/-- Pure-environment site family for the joint outward pair `(I_t, O_t)` on `P`-tagged calls
(`tagPJointLens`, site dimension `N = 4^k`), used by `[L9]`, `[L11]` and `LAppWeightsDef`. -/
def envJointSites : SiteFamily (LowEnv P k κ) (Fin P.L) (TC.Dat k × TC.Dat k) where
  lens s := TC.Lens.pi s (slotTagLens P tagPJointLens s).option
  lawful s := (slotTagLens_lawful P tagPJointLens_lawful s).option.pi s
  indep _ _ h := TC.Lens.indep_pi_of_ne h _ _

variable [Fintype κ]

variable (k κ) in
/-- The joint outward sector projection ("first row `≤ a`" on `sites`) lifted to `MidCfg`. -/
def midJointSectorProj (a : ℕ) (sites : Finset (Fin P.L)) : CMatrix (MidCfg P k κ) :=
  (1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ
    ((1 : CMatrix (LC.Ref k)) ⊗ₖ (envJointSites P k κ).sectorProj false a sites)

namespace LAppOrderedMassAux

private theorem nullProj_eq_of_isHermitian_idem {α : Type*} [Fintype α] [DecidableEq α]
    {A Q : CMatrix α} (hA : A.IsHermitian) (hQh : Q.IsHermitian) (hQp : Q * Q = Q)
    (hiff : ∀ v : α → ℂ, Q *ᵥ v = v ↔ A *ᵥ v = 0) :
    nullProj A = Q := by
  have hPQ : Q * nullProj A = nullProj A := by
    apply Matrix.ext_of_mulVec_single
    intro i
    have hfix : A *ᵥ (nullProj A *ᵥ Pi.single i 1) = 0 := by
      rw [Matrix.mulVec_mulVec, mul_nullProj, Matrix.zero_mulVec]
    simpa [Matrix.mulVec_mulVec] using (hiff _).mpr hfix
  have hQP : nullProj A * Q = Q := by
    apply Matrix.ext_of_mulVec_single
    intro i
    have hfix : Q *ᵥ (Q *ᵥ Pi.single i 1) = Q *ᵥ Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, hQp]
    have hA0 : A *ᵥ (Q *ᵥ Pi.single i 1) = 0 := (hiff _).mp hfix
    simpa [Matrix.mulVec_mulVec] using (nullProj_mulVec_eq_self_iff hA _).mpr hA0
  have hPQ' := congrArg Matrix.conjTranspose hPQ
  rw [Matrix.conjTranspose_mul, (nullProj_isHermitian A).eq, hQh.eq] at hPQ'
  rw [← hPQ', hQP]

private theorem nullProj_one_kron {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : CMatrix β} (hA : A.IsHermitian) :
    nullProj ((1 : CMatrix α) ⊗ₖ A) = (1 : CMatrix α) ⊗ₖ nullProj A := by
  have h1kA : ((1 : CMatrix α) ⊗ₖ A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hA.eq]
  have hQh : ((1 : CMatrix α) ⊗ₖ nullProj A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (nullProj_isHermitian A).eq]
  have hQp : ((1 : CMatrix α) ⊗ₖ nullProj A) * ((1 : CMatrix α) ⊗ₖ nullProj A) =
      (1 : CMatrix α) ⊗ₖ nullProj A := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, nullProj_mul_self]
  have hslice : ∀ (M : CMatrix β) (v : α × β → ℂ) (a : α) (b : β),
      (((1 : CMatrix α) ⊗ₖ M) *ᵥ v) (a, b) = (M *ᵥ fun b' => v (a, b')) b := by
    intro M v a b
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · simp [Matrix.kroneckerMap_apply, Matrix.mulVec, dotProduct]
    · intro a' _ ha'; refine Finset.sum_eq_zero fun b' _ => by
        simp [Matrix.kroneckerMap_apply, ha'.symm]
    · intro h; exact absurd (Finset.mem_univ a) h
  refine nullProj_eq_of_isHermitian_idem h1kA hQh hQp fun v => ?_
  constructor
  · intro hv; funext ⟨a, b⟩
    have ha : nullProj A *ᵥ (fun b' => v (a, b')) = fun b' => v (a, b') := by
      funext b'
      have := congrFun hv (a, b')
      rwa [hslice] at this
    rw [hslice, (nullProj_mulVec_eq_self_iff hA _).mp ha]; rfl
  · intro hv; funext ⟨a, b⟩
    have ha : A *ᵥ (fun b' => v (a, b')) = 0 := by
      funext b'
      have := congrFun hv (a, b')
      rwa [hslice] at this
    rw [hslice, (nullProj_mulVec_eq_self_iff hA _).mpr ha]

private theorem nullProj_mul_eq_of_mul_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : CMatrix α} {B : CMatrix β}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {R : Matrix α β ℂ} (hR : A * R = R * B) :
    nullProj A * R = R * nullProj B := by
  have hvec : ∀ i : β, (nullProj A * R) *ᵥ (hB.eigenvectorBasis i).ofLp =
      (R * nullProj B) *ᵥ (hB.eigenvectorBasis i).ofLp := by
    intro i
    set v : β → ℂ := (hB.eigenvectorBasis i).ofLp
    set μ : ℝ := hB.eigenvalues i
    have hBv : B *ᵥ v = (μ : ℂ) • v := hB.mulVec_eigenvectorBasis i
    have hARv : A *ᵥ (R *ᵥ v) = (μ : ℂ) • (R *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, hR, ← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_smul]
    by_cases hμ : μ = 0
    · have hB0 : B *ᵥ v = 0 := by simpa [hμ] using hBv
      have hA0 : A *ᵥ (R *ᵥ v) = 0 := by simpa [hμ] using hARv
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        (nullProj_mulVec_eq_self_iff hA _).mpr hA0,
        (nullProj_mulVec_eq_self_iff hB _).mpr hB0]
    · have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
      have hQBv : nullProj B *ᵥ v = 0 := by
        have : (μ : ℂ) • (nullProj B *ᵥ v) = 0 := by
          rw [← Matrix.mulVec_smul, ← hBv, Matrix.mulVec_mulVec, nullProj_mul, Matrix.zero_mulVec]
        exact (smul_eq_zero.mp this).resolve_left hμc
      have hQARv : nullProj A *ᵥ (R *ᵥ v) = 0 := by
        have : (μ : ℂ) • (nullProj A *ᵥ (R *ᵥ v)) = 0 := by
          rw [← Matrix.mulVec_smul, ← hARv, Matrix.mulVec_mulVec, nullProj_mul, Matrix.zero_mulVec]
        exact (smul_eq_zero.mp this).resolve_left hμc
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQARv, hQBv, Matrix.mulVec_zero]
  apply Matrix.ext_of_mulVec_single
  intro j
  let x : EuclideanSpace ℂ β := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have hx : Pi.single j (1 : ℂ) = ∑ i : β, (hB.eigenvectorBasis.repr x i) •
      (hB.eigenvectorBasis i).ofLp := by
    have := hB.eigenvectorBasis.sum_repr x
    simpa [x] using congrArg WithLp.ofLp this.symm
  rw [hx, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hvec i]

private theorem isFieldMap_snd {α Ω ι V : Type*} (F : SiteFamily Ω ι V) :
    let Fsnd : SiteFamily (α × Ω) ι V :=
      { lens := fun i => (F.lens i).snd
        lawful := fun i => (F.lawful i).snd
        indep := fun i j h => (F.indep i j h).snd }
    ∀ (t : Bool) (T : Finset ι) [Fintype α] [DecidableEq α] [Fintype Ω] [DecidableEq Ω]
      [DecidableEq ι] [Fintype V] [DecidableEq V],
      Fsnd.symProjAt t T = (1 : CMatrix α) ⊗ₖ F.symProjAt t T := by
  intro Fsnd t T _ _ _ _ _ _ _
  have hlens : Fsnd.lensOn T = (F.lensOn T).snd (α := α) := by
    have hwrite : ∀ (l : List T) (x : α) (ω : Ω) (g : T → V),
        l.foldr (fun (i : T) p => (Fsnd.lens i).set p (g i)) (x, ω) =
          (x, l.foldr (fun (i : T) ω' => (F.lens i).set ω' (g i)) ω) := by
      intro l x ω g
      induction l generalizing ω with
      | nil => rfl
      | cons i tl ih => simp only [List.foldr_cons, ih]; rfl
    have hget : (Fsnd.lensOn T).get = ((F.lensOn T).snd (α := α)).get := by
      funext ⟨x, ω⟩; rfl
    have hset : (Fsnd.lensOn T).set = ((F.lensOn T).snd (α := α)).set := by
      funext ⟨x, ω⟩ g
      simp only [SiteFamily.lensOn, TC.Lens.snd, SiteFamily.writeOn]
      by_cases h : ∀ i : T, ((F.lens i).get ω).isSome = true
      · rw [if_pos (show ∀ i : T, ((Fsnd.lens i).get (x, ω)).isSome = true from h), if_pos h]
        exact hwrite T.attach.toList x ω g
      · rw [if_neg (show ¬ ∀ i : T, ((Fsnd.lens i).get (x, ω)).isSome = true from h), if_neg h]
    cases h1 : Fsnd.lensOn T
    cases h2 : (F.lensOn T).snd (α := α)
    rw [h1, h2] at hget hset
    cases hget; cases hset; rfl
  rw [SiteFamily.symProjAt, SiteFamily.symProjAt, hlens, TC.Lens.op_snd]

private theorem exp_two_lt : Real.exp 2 < 7.5 := by
  have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / (m.factorial : ℝ)) = 8 / 3 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  have h1 : Real.exp 1 < 2.72 := by
    have := (abs_le.mp hb).2
    norm_num at this ⊢
    linarith
  have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith

private theorem star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

end LAppOrderedMassAux

/-- On `Ref k × LowEnv`, the `slotFamily` joint-outward sector projection has `Ref k` as an
inert spectator: `(1 : CMatrix (LC.Ref k)) ⊗ₖ (envJointSites).sectorProj`. -/
theorem slotFamily_joint_sectorProj_eq (a : ℕ) (sites : Finset (Fin P.L)) :
    (slotFamily (LC.Ref k) (slotTagLens P (tagPJointLens (k := k) (κ := κ)))
        (fun s => slotTagLens_lawful P tagPJointLens_lawful s)).sectorProj false a sites =
      (1 : CMatrix (LC.Ref k)) ⊗ₖ (envJointSites P k κ).sectorProj false a sites := by
  set F := slotFamily (LC.Ref k) (slotTagLens P (tagPJointLens (k := k) (κ := κ)))
    (fun s => slotTagLens_lawful P tagPJointLens_lawful s)
  have hN : F.Nsym false (a + 1) sites =
      (1 : CMatrix (LC.Ref k)) ⊗ₖ (envJointSites P k κ).Nsym false (a + 1) sites := by
    rw [SiteFamily.Nsym_def, SiteFamily.Nsym_def]
    have hsum : ∀ (S' : Finset (Finset (Fin P.L))) (f : Finset (Fin P.L) → CMatrix (LowEnv P k κ)),
        (1 : CMatrix (LC.Ref k)) ⊗ₖ ∑ x ∈ S', f x = ∑ x ∈ S', (1 : CMatrix (LC.Ref k)) ⊗ₖ f x := by
      intro S' f
      ext ⟨r', e'⟩ ⟨r, e⟩
      simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [hsum]
    refine Finset.sum_congr rfl fun T' _ => ?_
    exact LAppOrderedMassAux.isFieldMap_snd (α := LC.Ref k) (envJointSites P k κ) false T'
  rw [SiteFamily.sectorProj_def, SiteFamily.sectorProj_def, hN,
    LAppOrderedMassAux.nullProj_one_kron ((envJointSites P k κ).Nsym_isHermitian false (a + 1) sites)]

namespace LAppOrderedMassAux

private theorem posSemidef_quad_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : CMatrix ι} (hM : M.PosSemidef) (v : ι → ℂ) :
    0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re ∧ (star v ⬝ᵥ (M *ᵥ v)).im = 0 := by
  have h := Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 v)
  exact ⟨h.1, h.2.symm⟩

private theorem trace_re_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : CMatrix ι} (hM : M.PosSemidef) :
    0 ≤ M.trace.re ∧ M.trace.im = 0 := by
  have hsum : M.trace = ∑ i : ι, star (Pi.single i (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single i (1 : ℂ)) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag_apply, Matrix.mulVec_single]
  rw [hsum, Complex.re_sum, Complex.im_sum]
  refine ⟨Finset.sum_nonneg fun i _ => (posSemidef_quad_nonneg hM _).1,
    Finset.sum_eq_zero fun i _ => (posSemidef_quad_nonneg hM _).2⟩

private theorem quad_le_trace_mul_normSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : CMatrix ι} (hM : M.PosSemidef) (v : ι → ℂ) :
    (star v ⬝ᵥ (M *ᵥ v)).re ≤ M.trace.re * ∑ i : ι, ‖v i‖ ^ 2 := by
  let B : CMatrix ι := cfc Real.sqrt M
  have hBh : B.IsHermitian := cfc_predicate Real.sqrt M
  have hBB : B * B = M := by
    have hmul : B * B = cfc (fun x : ℝ => Real.sqrt x * Real.sqrt x) M :=
      (cfc_mul Real.sqrt Real.sqrt M (M.finite_real_spectrum.continuousOn _)
        (M.finite_real_spectrum.continuousOn _)).symm
    have hcongr : cfc (fun x : ℝ => Real.sqrt x * Real.sqrt x) M = cfc (id : ℝ → ℝ) M :=
      cfc_congr fun x hx => by
        have hx0 : 0 ≤ x := by
          obtain ⟨i, rfl⟩ : ∃ i, hM.isHermitian.eigenvalues i = x := by
            have hspec : spectrum ℝ M = Set.range hM.isHermitian.eigenvalues :=
              hM.isHermitian.spectrum_real_eq_range_eigenvalues
            rwa [hspec] at hx
          exact hM.eigenvalues_nonneg i
        exact Real.mul_self_sqrt hx0
    rw [hmul, hcongr, cfc_id ℝ M]
  have hB : Bᴴ * B = M := by rw [hBh.eq, hBB]
  rw [← hB]
  have hquad : (star v ⬝ᵥ ((Bᴴ * B) *ᵥ v)).re = ∑ j : ι, ‖(B *ᵥ v) j‖ ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
      star_star, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => by
      simp only [Pi.star_apply, star_mul_self_eq_norm_sq, Complex.ofReal_re]
  have htr : (Bᴴ * B).trace.re = ∑ j : ι, ∑ i : ι, ‖B j i‖ ^ 2 := by
    rw [Matrix.trace, Complex.re_sum]
    calc ∑ i : ι, ((Bᴴ * B) i i).re
        = ∑ i : ι, ∑ j : ι, ‖B j i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => by
            simp only [Matrix.conjTranspose_apply, star_mul_self_eq_norm_sq, Complex.ofReal_re]
      _ = ∑ j : ι, ∑ i : ι, ‖B j i‖ ^ 2 := Finset.sum_comm
  rw [hquad, htr, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  calc ‖(B *ᵥ v) j‖ ^ 2
      = ‖∑ i : ι, B j i * v i‖ ^ 2 := rfl
    _ ≤ (∑ i : ι, ‖B j i * v i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ i : ι, ‖B j i‖ * ‖v i‖) ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun i _ => norm_mul _ _
    _ ≤ (∑ i : ι, ‖B j i‖ ^ 2) * ∑ i : ι, ‖v i‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖B j i‖) (fun i => ‖v i‖)

private theorem star_dotProduct_coreOp_zero_one {D k : ℕ} (S : TC.Sectors k D)
    (A : CMatrix (TC.Dat k)) (v : Fin D → ℂ) :
    star v ⬝ᵥ (S.coreOp (Matrix.single .zero .zero 1) 1 A *ᵥ v) =
      ∑ h : Fin 2,
        star (fun u => v (S.lvl .zero h u)) ⬝ᵥ (A *ᵥ fun u => v (S.lvl .zero h u)) := by
  have hsum_lvl : ∀ (f : Fin D → ℂ), (∀ j, f (S.unusedLvl j) = 0) →
      ∑ i : Fin D, f i = ∑ x : TC.Path, ∑ h : Fin 2, ∑ u : TC.Dat k, f (S.lvl x h u) := by
    intro f hf
    let g : (TC.Path × Fin 2 × TC.Dat k) ⊕ Fin (D - 6 * 2 ^ k) → Fin D :=
      Sum.elim (fun p => S.lvl p.1 p.2.1 p.2.2) S.unusedLvl
    have hg_bij : Function.Bijective g := by
      refine ⟨?_, ?_⟩
      · rintro (⟨x₁, h₁, u₁⟩ | j₁) (⟨x₂, h₂, u₂⟩ | j₂) h
        · obtain ⟨rfl, rfl, rfl⟩ := S.lvl_inj.mp h; rfl
        · exact absurd h (S.lvl_ne_unusedLvl x₁ h₁ u₁ j₂)
        · exact absurd h.symm (S.lvl_ne_unusedLvl x₂ h₂ u₂ j₁)
        · exact congrArg Sum.inr (S.unusedLvl_inj.mp h)
      · intro i
        rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨Sum.inl (x, h, u), rfl⟩
        · exact ⟨Sum.inr j, rfl⟩
    rw [← Equiv.sum_comp (Equiv.ofBijective g hg_bij) f, Fintype.sum_sum_type]
    simp only [Equiv.ofBijective_apply, g, Sum.elim_inl, Sum.elim_inr, hf, Finset.sum_const_zero,
      add_zero, Fintype.sum_prod_type]
  calc star v ⬝ᵥ (S.coreOp (Matrix.single .zero .zero 1) 1 A *ᵥ v)
      = ∑ i : Fin D, star (v i) * (S.coreOp (Matrix.single .zero .zero 1) 1 A *ᵥ v) i := rfl
    _ = ∑ x : TC.Path, ∑ h : Fin 2, ∑ u : TC.Dat k,
          star (v (S.lvl x h u)) *
            (S.coreOp (Matrix.single .zero .zero 1) 1 A *ᵥ v) (S.lvl x h u) :=
        hsum_lvl _ fun j => by
          have : (S.coreOp (Matrix.single .zero .zero 1) 1 A *ᵥ v) (S.unusedLvl j) = 0 := by
            simp [Matrix.mulVec, dotProduct]
          simp [this]
    _ = ∑ h : Fin 2, ∑ u : TC.Dat k,
          star (v (S.lvl .zero h u)) *
            (S.coreOp (Matrix.single .zero .zero 1) 1 A *ᵥ v) (S.lvl .zero h u) := by
        rw [Finset.sum_eq_single .zero]
        · intro x _ hx
          refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun u _ => ?_
          have h0 : (S.coreOp (Matrix.single .zero .zero 1) 1 A *ᵥ v) (S.lvl x h u) = 0 := by
            rw [Matrix.mulVec, dotProduct, hsum_lvl _ (fun j => by simp)]
            refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun h' _ =>
              Finset.sum_eq_zero fun u' _ => ?_
            simp [hx.symm]
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ h : Fin 2,
          star (fun u => v (S.lvl .zero h u)) ⬝ᵥ (A *ᵥ fun u => v (S.lvl .zero h u)) := by
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun u _ => ?_
        congr 1
        rw [Matrix.mulVec, dotProduct, hsum_lvl _ (fun j => by simp)]
        rw [Finset.sum_eq_single .zero]
        · rw [Finset.sum_eq_single h]
          · refine Finset.sum_congr rfl fun u' _ => by simp
          · intro h' _ hh'; refine Finset.sum_eq_zero fun u' _ => by simp [hh'.symm]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro x' _ hx'; refine Finset.sum_eq_zero fun h' _ =>
            Finset.sum_eq_zero fun u' _ => by simp [hx'.symm]
        · intro h0; exact absurd (Finset.mem_univ _) h0

private theorem sum_normSq_lvl_zero_le {D k : ℕ} (S : TC.Sectors k D) (v : Fin D → ℂ) :
    ∑ h : Fin 2, ∑ u : TC.Dat k, ‖v (S.lvl .zero h u)‖ ^ 2 ≤ ∑ i : Fin D, ‖v i‖ ^ 2 := by
  let emb : Fin 2 × TC.Dat k → Fin D := fun p => S.lvl .zero p.1 p.2
  have hinj : Function.Injective emb := fun ⟨h₁, u₁⟩ ⟨h₂, u₂⟩ h => by
    obtain ⟨_, rfl, rfl⟩ := S.lvl_inj.mp h; rfl
  rw [← Fintype.sum_prod_type']
  calc ∑ p : Fin 2 × TC.Dat k, ‖v (emb p)‖ ^ 2
      = ∑ i ∈ Finset.univ.image emb, ‖v i‖ ^ 2 :=
        (Finset.sum_image (f := fun i => ‖v i‖ ^ 2) fun _ _ _ _ h => hinj h).symm
    _ ≤ ∑ i : Fin D, ‖v i‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

private theorem baseEnvMask_full_commute_sectorProj {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {V : Type} [Fintype V] [DecidableEq V]
    (F : SiteFamily (LowEnv P k κ) (Fin P.L) V)
    (hpres : ∀ (j : Fin P.L) (e : LowEnv P k κ) (v : V) (i : Fin P.L),
      (match P.pattern i, ((F.lens j).set e v) i with
        | false, some (.inl _) => True | true, some (.inr _) => True | _, _ => False) ↔
      (match P.pattern i, e i with
        | false, some (.inl _) => True | true, some (.inr _) => True | _, _ => False))
    (a : ℕ) (sites : Finset (Fin P.L)) :
    Commute (F.sectorProj false a sites)
      (baseEnvMask P κ (fun _ => (SlotInsert.full : SlotInsert k))) := by
  classical
  let okSlot : Fin P.L → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ) → Prop := fun i o =>
    match P.pattern i, o with
    | false, some (.inl _) => True
    | true, some (.inr _) => True
    | _, _ => False
  have hdiag : baseEnvMask P κ (fun _ => (SlotInsert.full : SlotInsert k)) =
      Matrix.diagonal fun e : LowEnv P k κ =>
        if ∀ i : Fin P.L, okSlot i (e i) then (1 : ℂ) else 0 := by
    ext e' e
    simp only [baseEnvMask, envMaskOp, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases h : e' = e
    · subst h; rw [if_pos rfl]
      by_cases hok : ∀ i : Fin P.L, okSlot i (e' i)
      · rw [if_pos hok]
        refine Finset.prod_eq_one fun i _ => ?_
        have hi := hok i
        cases hp : P.pattern i <;> cases he : e' i with
        | none => simp [okSlot, hp, he] at hi
        | some l =>
          cases l with
          | inl _ => simp [okSlot, hp, he] at hi <;> simp [SlotInsert.toLabOp]
          | inr _ => simp [okSlot, hp, he] at hi <;> simp [SlotInsert.toLabOp]
      · rw [if_neg hok]
        push Not at hok
        obtain ⟨i, hi⟩ := hok
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        cases hp : P.pattern i <;> cases he : e' i with
        | none => rfl
        | some l =>
          cases l with
          | inl _ => first | rfl | exact absurd (by simp [okSlot, hp, he]) hi
          | inr _ => first | rfl | exact absurd (by simp [okSlot, hp, he]) hi
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      cases hp : P.pattern i <;> cases h1 : e' i <;> cases h2 : e i <;>
        simp_all [SlotInsert.toLabOp, Matrix.one_apply]
      · rename_i x y; cases x <;> cases y <;> simp_all
      · rename_i x y; cases x <;> cases y <;> simp_all
  rw [hdiag]
  have hwrite : ∀ (T : Finset (Fin P.L)) (g : T → V) (e : LowEnv P k κ) (i : Fin P.L),
      okSlot i ((F.writeOn T g e) i) ↔ okSlot i (e i) := by
    intro T g e i
    unfold SiteFamily.writeOn
    suffices h : ∀ (l : List T),
        okSlot i ((l.foldr (fun (q : T) e' => (F.lens q.1).set e' (g q)) e) i) ↔ okSlot i (e i) from
      h T.attach.toList
    intro l; induction l with
    | nil => exact Iff.rfl
    | cons q tl ih => simp only [List.foldr_cons]; exact (hpres q.1 _ (g q) i).trans ih
  have hN : Commute (F.Nsym false (a + 1) sites)
      (Matrix.diagonal fun e : LowEnv P k κ =>
        if ∀ i : Fin P.L, okSlot i (e i) then (1 : ℂ) else 0) := by
    change F.Nsym false (a + 1) sites * _ = _ * F.Nsym false (a + 1) sites
    ext e₁ e₂
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hiff : (∀ i, okSlot i (e₁ i)) ↔ (∀ i, okSlot i (e₂ i))
    · by_cases h1 : ∀ i, okSlot i (e₁ i)
      · rw [if_pos h1, if_pos (hiff.mp h1), mul_one, one_mul]
      · rw [if_neg h1, if_neg (mt hiff.mpr h1), mul_zero, zero_mul]
    · suffices h0 : F.Nsym false (a + 1) sites e₁ e₂ = 0 by simp [h0]
      rw [SiteFamily.Nsym_def, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun T _ => ?_
      rw [SiteFamily.symProjAt, TC.Lens.op_apply]
      cases hlk : (F.lensOn T).link e₁ e₂ with
      | none => rfl
      | some p =>
        obtain ⟨_, hset⟩ := (TC.Lens.link_eq_some_iff (F.lensOn_lawful T)).mp hlk
        have hok : ∀ i, okSlot i (e₂ i) ↔ okSlot i (e₁ i) := fun i => by
          rw [← hset, SiteFamily.lensOn]
          dsimp only
          split_ifs
          · exact hwrite T p.2 e₁ i
          · exact Iff.rfl
        exact absurd (forall_congr' fun i => (hok i).symm) hiff
  exact nullProj_commute hN

private theorem envJoint_preserves_okSlot {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (j : Fin P.L) (e : LowEnv P k κ) (v : TC.Dat k × TC.Dat k) (i : Fin P.L) :
    (match P.pattern i, (((envJointSites P k κ).lens j).set e v) i with
      | false, some (.inl _) => True | true, some (.inr _) => True | _, _ => False) ↔
    (match P.pattern i, e i with
      | false, some (.inl _) => True | true, some (.inr _) => True | _, _ => False) := by
  by_cases hij : i = j
  · subst hij
    change (match P.pattern i, Function.update e i ((slotTagLens P tagPJointLens i).option.set (e i) v) i with
        | false, some (.inl _) => True | true, some (.inr _) => True | _, _ => False) ↔ _
    rw [Function.update_self]
    cases hp : P.pattern i <;> cases he : e i with
    | none => exact Iff.rfl
    | some l =>
      cases l with
      | inl l₁ =>
        simp only [TC.Lens.option, slotTagLens, hp, TC.Lens.sum]
        exact Iff.rfl
      | inr l₂ =>
        simp only [TC.Lens.option, slotTagLens, hp, TC.Lens.sum]
        exact Iff.rfl
  · simp [envJointSites, TC.Lens.pi, Function.update_of_ne hij]

private theorem envFreshC_preserves_okSlot {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (j : Fin P.L) (e : LowEnv P k κ) (v : TC.Dat k) (i : Fin P.L) :
    (match P.pattern i, (((envFreshSites P k κ true).lens j).set e v) i with
      | false, some (.inl _) => True | true, some (.inr _) => True | _, _ => False) ↔
    (match P.pattern i, e i with
      | false, some (.inl _) => True | true, some (.inr _) => True | _, _ => False) := by
  by_cases hij : i = j
  · subst hij
    cases hp : P.pattern i <;> cases he : e i with
    | none => simp [envFreshSites, TC.Lens.pi, TC.Lens.option, slotTagLens, hp, he]
    | some l => cases l with
      | inl l₁ => cases l₁ <;> simp [envFreshSites, TC.Lens.pi, TC.Lens.option, slotTagLens,
          TC.Lens.sum, tagCOutLens, hp, he]
      | inr l₂ => cases l₂ <;> simp [envFreshSites, TC.Lens.pi, TC.Lens.option, slotTagLens,
          TC.Lens.sum, tagCOutLens, hp, he]
  · simp [envFreshSites, TC.Lens.pi, Function.update_of_ne hij]

end LAppOrderedMassAux

/-- Joint `P`-tag `EffectLE` bound for `LC.box1` with weight `r / n` (`= (r n) / n²`, `[L9]`(2)). -/
theorem box1_tagPJoint_effectLE (S : TC.Sectors k D) (p : ℝ) {η r : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) :
    EffectLE (TC.krausOf (LC.box1 S p η r X Z T).iso) tagPJointLens (r / (2 : ℝ) ^ k) := by
  intro Y hY
  rw [labelEffect]
  have hkraus : ∀ l : LC.Lab1 k κ,
      TC.krausOf (LC.box1 S p η r X Z T).iso l = (LC.box1 S p η r X Z T).kraus l := fun _ => rfl
  simp_rw [hkraus]
  rw [box1_tagPJoint_effect S p hη.2 hr X Z T Y]
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  set c : ℝ := (1 - η) * r / (2 : ℝ) ^ k
  set w : ℝ := r / (2 : ℝ) ^ k
  have hc0 : 0 ≤ c := by have := hη.2; positivity
  have hcw : c ≤ w := by
    have h1 : 1 - η ≤ 1 := by linarith [hη.1]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hpt_psd : (QIT.partialTraceB Y).PosSemidef := QIT.partialTraceB_posSemidef hY
  have htr_eq : (QIT.partialTraceB Y).trace = Y.trace := QIT.partialTraceB_trace Y
  have htr_nn := LAppOrderedMassAux.trace_re_nonneg_of_posSemidef hY
  have htr_real : Y.trace = (Y.trace.re : ℂ) := by
    apply Complex.ext <;> simp [htr_nn.2]
  have hcore_h : (S.coreOp (Matrix.single .zero .zero 1) 1 (QIT.partialTraceB Y)).IsHermitian := by
    ext i j
    rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨j', rfl⟩ <;>
      rcases S.lvl_or_unusedLvl j with ⟨x', h', u', rfl⟩ | ⟨j'', rfl⟩
    · simp only [Matrix.conjTranspose_apply, TC.Sectors.coreOp_apply_lvl_lvl,
        Matrix.single_apply, Matrix.one_apply]
      by_cases hx : x' = .zero ∧ x = .zero
      · obtain ⟨rfl, rfl⟩ := hx
        by_cases hh : h' = h
        · subst hh
          have hhh := congrFun (congrFun hpt_psd.isHermitian.eq u) u'
          simpa using hhh
        · simp [hh, Ne.symm hh]
      · by_cases hx1 : TC.Path.zero = x' ∧ TC.Path.zero = x
        · exact absurd ⟨hx1.1.symm, hx1.2.symm⟩ hx
        · have hx2 : ¬ (TC.Path.zero = x ∧ TC.Path.zero = x') := fun ⟨a, b⟩ => hx ⟨b.symm, a.symm⟩
          rw [if_neg hx1, if_neg hx2]; simp
    · simp
    · simp
    · simp
  refine ⟨?_, fun v => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hcore_h.eq,
      htr_real]
    simp
  · have hq1 : star v ⬝ᵥ ((((w : ℂ) * Y.trace) • (1 : CMatrix (Fin D))) *ᵥ v) =
        ((w * Y.trace.re * ∑ i : Fin D, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, htr_real]
      have hvv : star v ⬝ᵥ v = ((∑ i : Fin D, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, LAppOrderedMassAux.star_mul_self_eq_norm_sq,
          Complex.ofReal_sum]
      rw [hvv]
      push_cast; simp only [Complex.ofReal_re]
    have hq2_re : (star v ⬝ᵥ (S.coreOp (Matrix.single .zero .zero 1) 1 (QIT.partialTraceB Y) *ᵥ v)).re ≤
        Y.trace.re * ∑ i : Fin D, ‖v i‖ ^ 2 := by
      rw [LAppOrderedMassAux.star_dotProduct_coreOp_zero_one, Complex.re_sum]
      calc ∑ h : Fin 2, (star (fun u => v (S.lvl .zero h u)) ⬝ᵥ
              (QIT.partialTraceB Y *ᵥ fun u => v (S.lvl .zero h u))).re
          ≤ ∑ h : Fin 2, (QIT.partialTraceB Y).trace.re * ∑ u : TC.Dat k, ‖v (S.lvl .zero h u)‖ ^ 2 :=
            Finset.sum_le_sum fun h _ => LAppOrderedMassAux.quad_le_trace_mul_normSq hpt_psd _
        _ = Y.trace.re * ∑ h : Fin 2, ∑ u : TC.Dat k, ‖v (S.lvl .zero h u)‖ ^ 2 := by
            rw [htr_eq, ← Finset.mul_sum]
        _ ≤ Y.trace.re * ∑ i : Fin D, ‖v i‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (LAppOrderedMassAux.sum_normSq_lvl_zero_le S v) htr_nn.1
    have hq2_im : (star v ⬝ᵥ (S.coreOp (Matrix.single .zero .zero 1) 1 (QIT.partialTraceB Y) *ᵥ v)).im = 0 := by
      rw [LAppOrderedMassAux.star_dotProduct_coreOp_zero_one, Complex.im_sum]
      exact Finset.sum_eq_zero fun h _ => (LAppOrderedMassAux.posSemidef_quad_nonneg hpt_psd _).2
    rw [Matrix.sub_mulVec, dotProduct_sub, hq1, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [Complex.nonneg_iff]
    constructor
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      have hnn : 0 ≤ ∑ i : Fin D, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 : c * (star v ⬝ᵥ (S.coreOp (Matrix.single .zero .zero 1) 1
          (QIT.partialTraceB Y) *ᵥ v)).re ≤ c * (Y.trace.re * ∑ i : Fin D, ‖v i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hq2_re hc0
      have h2 : c * (Y.trace.re * ∑ i : Fin D, ‖v i‖ ^ 2) ≤
          w * (Y.trace.re * ∑ i : Fin D, ‖v i‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hcw (mul_nonneg htr_nn.1 hnn)
      linarith
    · rw [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, hq2_im]
      ring

/-- Weighted version of `LAppExceptional.joint_row_tail`: for a joint list of sites of dimension
`n²` with `EffectLE` weight `z / n`, `|sites| * z ≤ ℓ`, and `ℓ ≤ 2 n³` (covering box `B` with
activation weight `z = r` and `ℓ = effMB LP`), the first row exceeds `jointRow n ℓ` on mass at
most `(1/2)^(jointRow n ℓ + 1)`. -/
theorem joint_row_tail_weighted {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out]
    [DecidableEq Out] (Q : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {W : Type} [Fintype W] [DecidableEq W]
    (g : Fin Q.L → TC.Lens (LA ⊕ LB) W) (hg : ∀ s, (g s).Lawful) {n ℓ : ℕ}
    (hW : Fintype.card W = n ^ 2) {z : ℝ} (hz : 0 ≤ z) (sites : Finset (Fin Q.L))
    (heff : ∀ s ∈ sites,
      EffectLE (Q.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (g s) (z / (n : ℝ)))
    (hℓ : (sites.card : ℝ) * z ≤ (ℓ : ℝ)) (hℓn : ℓ ≤ 2 * n ^ 3) (ψ : In × R → ℂ) :
    finalExp Q VA VB ψ (1 - (slotFamily R g hg).sectorProj false (jointRow n ℓ) sites) ≤
      (1 / 2 : ℝ) ^ (jointRow n ℓ + 1) * ∑ x, ‖ψ x‖ ^ 2 := by
  have hnorm : 0 ≤ ∑ x, ‖ψ x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have heff' : ∀ s ∈ sites,
      EffectLE (Q.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (g s)
        ((z * (n : ℝ)) / ((n ^ 2 : ℕ) : ℝ)) := by
    intro s hs
    have hEq : (z * (n : ℝ)) / ((n ^ 2 : ℕ) : ℝ) = z / (n : ℝ) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · push_cast; field_simp
    rw [hEq]; exact heff s hs
  rw [SiteFamily.sectorProj_def]
  set a : ℕ := jointRow n ℓ + 1
  refine (exceptional_mass_le_of_effect Q VA VB hA hB g hg hW
    (mul_nonneg hz (Nat.cast_nonneg n)) sites heff' a ψ).trans ?_
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hnorm
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
    have ha_ge : (32 : ℝ) * (Real.sqrt ((n : ℝ) * ℓ) + n) ≤ (a : ℝ) := by
      have hj := le_jointRow n ℓ
      simp only [Cj] at hj
      norm_num at hj
      rw [← Real.sqrt_mul (Nat.cast_nonneg n)] at hj
      have : (jointRow n ℓ : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    have hsq_a : 1024 * ((n : ℝ) * ℓ) ≤ (a : ℝ) ^ 2 := by
      have h1 : 32 * Real.sqrt ((n : ℝ) * ℓ) ≤ (a : ℝ) := by linarith
      have h2 : (32 * Real.sqrt ((n : ℝ) * ℓ)) ^ 2 ≤ (a : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (32 * Real.sqrt ((n : ℝ) * ℓ)) ^ 2 = 1024 * ((n : ℝ) * ℓ) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
      linarith
    have hℓ_bound : 22 * (ℓ : ℝ) ≤ (n : ℝ) * (a : ℝ) := by
      have hℓn' : (ℓ : ℝ) ≤ 2 * (n : ℝ) ^ 3 := by exact_mod_cast hℓn
      have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
      have hsq : (22 * (ℓ : ℝ)) ^ 2 ≤ ((n : ℝ) * (a : ℝ)) ^ 2 := by
        calc (22 * (ℓ : ℝ)) ^ 2 = 484 * (ℓ : ℝ) * (ℓ : ℝ) := by ring
          _ ≤ 484 * (2 * (n : ℝ) ^ 3) * (ℓ : ℝ) := by nlinarith
          _ = 968 * (n : ℝ) ^ 2 * ((n : ℝ) * ℓ) := by ring
          _ ≤ 1024 * (n : ℝ) ^ 2 * ((n : ℝ) * ℓ) := by nlinarith
          _ = (n : ℝ) ^ 2 * (1024 * ((n : ℝ) * ℓ)) := by ring
          _ ≤ (n : ℝ) ^ 2 * (a : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq_a (sq_nonneg _)
          _ = ((n : ℝ) * (a : ℝ)) ^ 2 := by ring
      nlinarith [mul_nonneg hn_pos.le (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    have hcast : ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by push_cast; rfl
    rw [hcast, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 * (a : ℝ) ^ 2)]
    have hexp := LAppOrderedMassAux.exp_two_lt
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hterm1 : 1024 * ((ℓ : ℝ) * (n : ℝ) ^ 2) ≤ (n : ℝ) * (a : ℝ) ^ 2 := by nlinarith
    have hterm2 : 22 * ((ℓ : ℝ) * (a : ℝ)) ≤ (n : ℝ) * (a : ℝ) ^ 2 := by nlinarith
    have hcomb : Real.exp 2 * (sites.card : ℝ) * (z * (n : ℝ)) * ((n : ℝ) ^ 2 + a) ≤
        Real.exp 2 * (n : ℝ) * ((ℓ : ℝ) * (n : ℝ) ^ 2 + (ℓ : ℝ) * (a : ℝ)) := by
      have hfac : 0 ≤ Real.exp 2 * (n : ℝ) * ((n : ℝ) ^ 2 + a) := by positivity
      calc Real.exp 2 * (sites.card : ℝ) * (z * (n : ℝ)) * ((n : ℝ) ^ 2 + a)
          = ((sites.card : ℝ) * z) * (Real.exp 2 * (n : ℝ) * ((n : ℝ) ^ 2 + a)) := by ring
        _ ≤ (ℓ : ℝ) * (Real.exp 2 * (n : ℝ) * ((n : ℝ) ^ 2 + a)) :=
            mul_le_mul_of_nonneg_right hℓ hfac
        _ = Real.exp 2 * (n : ℝ) * ((ℓ : ℝ) * (n : ℝ) ^ 2 + (ℓ : ℝ) * (a : ℝ)) := by ring
    calc Real.exp 2 * (sites.card : ℝ) * (z * (n : ℝ)) * ((n : ℝ) ^ 2 + a)
        ≤ Real.exp 2 * (n : ℝ) * ((ℓ : ℝ) * (n : ℝ) ^ 2 + (ℓ : ℝ) * (a : ℝ)) := hcomb
      _ ≤ 7.5 * (n : ℝ) * ((1 / 1024 + 1 / 22) * ((n : ℝ) * (a : ℝ) ^ 2)) := by
          have hsum : (ℓ : ℝ) * (n : ℝ) ^ 2 + (ℓ : ℝ) * (a : ℝ) ≤
              (1 / 1024 + 1 / 22) * ((n : ℝ) * (a : ℝ) ^ 2) := by linarith
          have hnn : 0 ≤ (n : ℝ) * ((ℓ : ℝ) * (n : ℝ) ^ 2 + (ℓ : ℝ) * (a : ℝ)) := by positivity
          have h1 := mul_le_mul_of_nonneg_right hexp.le hnn
          have h2 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 7.5 * (n : ℝ))
          linarith
      _ = (7.5 * (1 / 1024 + 1 / 22)) * ((n : ℝ) ^ 2 * (a : ℝ) ^ 2) := by ring
      _ ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * (a : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- For `LP : TC.LowParams cs k` and order `π`, the exceptional mass of the joint outward list
`(I_t, O_t)` on `slotSet P π` above first row `jointRow (2^k) (effMB LP)` is at most
`(1/2)^(32 * 2^k + 1)`. -/
theorem normSq_one_sub_jointSector_ψ_le {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB) (π : Bool)
    (θ : LC.Theta1 k (TC.Dat k)) :
    ∑ ω : PsiCfg P k (TC.Dat k),
        ‖((1 - liftEnv P k (TC.Dat k)
            ((envJointSites P k (TC.Dat k)).sectorProj false (jointRow (2 ^ k) (effMB LP))
              (slotSet P π))) *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ω‖ ^ 2 ≤
      (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by
  set G := (envJointSites P k (TC.Dat k)).sectorProj false (jointRow (2 ^ k) (effMB LP)) (slotSet P π)
  have hbridge := normSq_one_sub_liftEnv_mulVec_ψ_le P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c)
    (LP.η LP.c) LP.r π θ (validBaseCfg_full P) (G := G)
    ((envJointSites P k (TC.Dat k)).sectorProj_isHermitian _ _ _)
    ((envJointSites P k (TC.Dat k)).sectorProj_mul_self _ _ _)
    (LAppOrderedMassAux.baseEnvMask_full_commute_sectorProj P (envJointSites P k (TC.Dat k))
      (LAppOrderedMassAux.envJoint_preserves_okSlot P) _ _)
  rw [basePsiMask_full_mulVec_ψ] at hbridge
  refine hbridge.trans ?_
  have hηA : LP.η LP.β ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
  have hηB : LP.η LP.c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
  have hpA : LP.p LP.β ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
  have hpB : LP.p LP.c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
  have hVA := LC.boxA1_iso S hpA hηA θ
  have hVB := LC.boxB1_iso S hpB hηB ⟨LP.r_pos.le, LP.r_le⟩ θ
  let g : Fin P.L → TC.Lens (LC.Lab1 k (TC.Dat k) ⊕ LC.Lab1 k (TC.Dat k)) (TC.Dat k × TC.Dat k) :=
    slotTagLens P tagPJointLens
  have hg : ∀ s, (g s).Lawful := fun s => slotTagLens_lawful P tagPJointLens_lawful s
  have hW : Fintype.card (TC.Dat k × TC.Dat k) = (2 ^ k) ^ 2 := by
    simp [TC.Dat, sq, ← pow_add]
  have hℓn : effMB LP ≤ 2 * (2 ^ k) ^ 3 :=
    (effMB_le_cube LP).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have htail : finalExp P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
      (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso (LC.basisInput S π)
      (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G) ≤
      (1 / 2 : ℝ) ^ (jointRow (2 ^ k) (effMB LP) + 1) := by
    cases π
    · have heff : ∀ s ∈ slotSet P false,
          EffectLE (P.slotKraus (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
            (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso) s) (g s)
            (1 / ((2 ^ k : ℕ) : ℝ)) := fun s hs => by
        have hpat : P.pattern s = false := mem_slotSet.mp hs
        rw [show g s = tagPJointLens.sum TC.Lens.empty by simp [g, slotTagLens, hpat]]
        refine EffectLE.slot_of_false hpat ?_
        simpa [LC.boxA1, Nat.cast_pow] using
          box1_tagPJoint_effectLE S (LP.p LP.β) hηA zero_le_one θ.Xh θ.Zh θ.UA
      have hℓ : ((slotSet P false).card : ℝ) * 1 ≤ (effMB LP : ℝ) := by
        rw [mul_one, card_slotSet]
        calc ((P.countA : ℕ) : ℝ) ≤ (LP.mA : ℝ) := Nat.cast_le.mpr hCount.1
          _ = LP.β * (4 : ℝ) ^ k := LP.hmA
          _ ≤ LP.c * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_right LP.β_le_c (by positivity)
          _ ≤ (effMB LP : ℝ) := Nat.le_ceil _
      have h := joint_row_tail_weighted P _ _ hVA hVB g hg hW zero_le_one (slotSet P false)
        heff hℓ hℓn (LC.basisInput S false)
      rw [LC.basisInput_norm S false, mul_one] at h
      simpa [G, g, slotFamily_joint_sectorProj_eq] using h
    · have heff : ∀ s ∈ slotSet P true,
          EffectLE (P.slotKraus (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
            (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso) s) (g s)
            (LP.r / ((2 ^ k : ℕ) : ℝ)) := fun s hs => by
        have hpat : P.pattern s = true := mem_slotSet.mp hs
        rw [show g s = TC.Lens.empty.sum tagPJointLens by simp [g, slotTagLens, hpat]]
        refine EffectLE.slot_of_true hpat ?_
        simpa [LC.boxB1, Nat.cast_pow] using
          box1_tagPJoint_effectLE S (LP.p LP.c) hηB LP.r_pos.le θ.Yh
            (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB
      have hℓ : ((slotSet P true).card : ℝ) * LP.r ≤ (effMB LP : ℝ) := by
        rw [card_slotSet]
        calc ((P.countB : ℕ) : ℝ) * LP.r ≤ (LP.mB : ℝ) * LP.r :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCount.2) LP.r_pos.le
          _ = LP.r * (LP.mB : ℝ) := mul_comm _ _
          _ = LP.c * (4 : ℝ) ^ k := LP.expected_active
          _ ≤ (effMB LP : ℝ) := Nat.le_ceil _
      have h := joint_row_tail_weighted P _ _ hVA hVB g hg hW LP.r_pos.le (slotSet P true)
        heff hℓ hℓn (LC.basisInput S true)
      rw [LC.basisInput_norm S true, mul_one] at h
      simpa [G, g, slotFamily_joint_sectorProj_eq] using h
  refine htail.trans (pow_le_pow_of_le_one (by positivity) (by norm_num) ?_)
  have hge : (32 : ℝ) * (2 ^ k : ℕ) ≤ (jointRow (2 ^ k) (effMB LP) : ℝ) := by
    have hj := le_jointRow (2 ^ k) (effMB LP)
    rw [Cj_eq, Nat.cast_ofNat] at hj
    have hs : 0 ≤ Real.sqrt (((2 ^ k : ℕ) : ℝ) * effMB LP) := Real.sqrt_nonneg _
    linarith
  have hge_nat : 32 * 2 ^ k ≤ jointRow (2 ^ k) (effMB LP) := by exact_mod_cast hge
  omega

/-- For `LP : TC.LowParams cs k` and order `π`, the exceptional mass of the fresh `C`-out list on
the returning box `slotSet P (!π)` above first row `Cr * 2^k` is at most `(1/2)^(32 * 2^k + 1)`. -/
theorem normSq_one_sub_freshCSector_ψ_le {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB) (π : Bool)
    (θ : LC.Theta1 k (TC.Dat k)) :
    ∑ ω : PsiCfg P k (TC.Dat k),
        ‖((1 - liftEnv P k (TC.Dat k)
            ((envFreshSites P k (TC.Dat k) true).sectorProj false (Cr * 2 ^ k)
              (slotSet P (!π)))) *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ω‖ ^ 2 ≤
      (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by
  set G := (envFreshSites P k (TC.Dat k) true).sectorProj false (Cr * 2 ^ k) (slotSet P (!π))
  have hbridge := normSq_one_sub_liftEnv_mulVec_ψ_le P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c)
    (LP.η LP.c) LP.r π θ (validBaseCfg_full P) (G := G)
    ((envFreshSites P k (TC.Dat k) true).sectorProj_isHermitian _ _ _)
    ((envFreshSites P k (TC.Dat k) true).sectorProj_mul_self _ _ _)
    (LAppOrderedMassAux.baseEnvMask_full_commute_sectorProj P (envFreshSites P k (TC.Dat k) true)
      (LAppOrderedMassAux.envFreshC_preserves_okSlot P) _ _)
  rw [basePsiMask_full_mulVec_ψ] at hbridge
  refine hbridge.trans ?_
  have hηA : LP.η LP.β ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
  have hηB : LP.η LP.c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
  have hpA : LP.p LP.β ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
  have hpB : LP.p LP.c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
  have hVA := LC.boxA1_iso S hpA hηA θ
  have hVB := LC.boxB1_iso S hpB hηB ⟨LP.r_pos.le, LP.r_le⟩ θ
  let gC : Fin P.L → TC.Lens (LC.Lab1 k (TC.Dat k) ⊕ LC.Lab1 k (TC.Dat k)) (TC.Dat k) :=
    slotTagLens P tagCOutLens
  have hgC : ∀ s, (gC s).Lawful := fun s => slotTagLens_lawful P tagCOutLens_lawful s
  have hcard : Fintype.card (TC.Dat k) = 2 ^ k := by simp [TC.Dat]
  have htail : finalExp P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
      (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso (LC.basisInput S π)
      (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G) ≤
      (1 / 2 : ℝ) ^ (Cr * 2 ^ k + 1) := by
    cases π
    · have hf : ∀ s ∈ slotSet P true,
          IsFresh (P.slotKraus (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
            (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso) s) (gC s)
            ((LP.r * LP.p LP.c) / ((2 ^ k : ℕ) : ℝ)) := fun s hs => by
        have hpat : P.pattern s = true := mem_slotSet.mp hs
        rw [show gC s = TC.Lens.empty.sum tagCOutLens by simp [gC, slotTagLens, hpat]]
        exact IsFresh.slot_of_true hpat
          (by simpa [Nat.cast_pow] using boxB1_tagCOut_isFresh S hpB hηB ⟨LP.r_pos.le, LP.r_le⟩ θ)
      have hm : ((slotSet P true).card : ℝ) * (LP.r * LP.p LP.c) ≤ (((2 ^ k : ℕ) : ℝ)) ^ 2 := by
        rw [card_slotSet, Nat.cast_pow, Nat.cast_ofNat, two_pow_sq_eq_four_pow_ord]
        calc ((P.countB : ℕ) : ℝ) * (LP.r * LP.p LP.c)
            ≤ (LP.mB : ℝ) * (LP.r * LP.p LP.c) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCount.2)
                (mul_nonneg LP.r_pos.le hpB.1)
          _ = LP.r * (LP.mB : ℝ) * LP.p LP.c := by ring
          _ = cs.δ * (4 : ℝ) ^ k := LP.expected_successes.2
          _ ≤ 1 * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_right cs.δ_le_one (by positivity)
          _ = (4 : ℝ) ^ k := one_mul _
      have h := rowC_tail P _ _ hVA hVB gC hgC hcard (mul_nonneg LP.r_pos.le hpB.1)
        (slotSet P true) hf hm false (LC.basisInput S false)
      rw [LC.basisInput_norm S false, mul_one] at h
      have hsf := slotFamily_fresh_sectorProj_eq (k := k) (κ := TC.Dat k) P true false (Cr * 2 ^ k)
        (slotSet P true)
      simp only [↓reduceIte] at hsf
      rwa [hsf] at h
    · have hf : ∀ s ∈ slotSet P false,
          IsFresh (P.slotKraus (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
            (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso) s) (gC s)
            (LP.p LP.β / ((2 ^ k : ℕ) : ℝ)) := fun s hs => by
        have hpat : P.pattern s = false := mem_slotSet.mp hs
        rw [show gC s = tagCOutLens.sum TC.Lens.empty by simp [gC, slotTagLens, hpat]]
        exact IsFresh.slot_of_false hpat
          (by simpa [Nat.cast_pow] using boxA1_tagCOut_isFresh S hpA hηA θ)
      have hm : ((slotSet P false).card : ℝ) * LP.p LP.β ≤ (((2 ^ k : ℕ) : ℝ)) ^ 2 := by
        rw [card_slotSet, Nat.cast_pow, Nat.cast_ofNat, two_pow_sq_eq_four_pow_ord]
        calc ((P.countA : ℕ) : ℝ) * LP.p LP.β
            ≤ (LP.mA : ℝ) * LP.p LP.β := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCount.1) hpA.1
          _ = cs.δ * (4 : ℝ) ^ k := LP.expected_successes.1
          _ ≤ 1 * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_right cs.δ_le_one (by positivity)
          _ = (4 : ℝ) ^ k := one_mul _
      have h := rowC_tail P _ _ hVA hVB gC hgC hcard hpA.1
        (slotSet P false) hf hm false (LC.basisInput S true)
      rw [LC.basisInput_norm S true, mul_one] at h
      have hsf := slotFamily_fresh_sectorProj_eq (k := k) (κ := TC.Dat k) P true false (Cr * 2 ^ k)
        (slotSet P false)
      simp only [↓reduceIte] at hsf
      rwa [hsf] at h
  rwa [Cr_eq] at htail

end JointOutward

/-! ### Contractions and commutations for `Γ`, `braFO`, `braPair` and `midCenterOp` -/

section Contractions

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- `op1 (Oreg t) 1` acts as the identity on the `P`-tagged outward slot selected by `Γ s t`. -/
theorem Γ_mul_op1_slotOut_one (s t : Fin P.L) :
    Γ P k κ s t * (psiRegs P k κ).op1 (Oreg t) 1 = Γ P k κ s t := by
  by_cases hst : s = t
  · subst hst; simp
  ext ω' ω
  have hf : ((psiRegs P k κ).lens (Oreg t)).Lawful := (psiRegs P k κ).lawful (Oreg t)
  rw [Matrix.mul_apply, TC.Regs.op1]
  cases hget : ((psiRegs P k κ).lens (Oreg t)).get ω with
  | none =>
    have hL : ∑ x : PsiCfg P k κ, Γ P k κ s t ω' x * (((psiRegs P k κ).lens (Oreg t)).op 1) x ω = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [TC.Lens.op_apply]
      cases hlk : ((psiRegs P k κ).lens (Oreg t)).link x ω with
      | none => simp
      | some p =>
        obtain ⟨hp1, hset⟩ := (TC.Lens.link_eq_some_iff hf).mp hlk
        have hget' : ((psiRegs P k κ).lens (Oreg t)).get ω = some p.2 := by
          have := congrArg ((psiRegs P k κ).lens (Oreg t)).get hset
          rw [hf.get_set, hp1] at this
          simpa using this.symm
        exact absurd (hget.symm.trans hget') (by simp)
    rw [hL]
    symm
    simp only [Γ, Matrix.of_apply]
    rw [if_neg]
    rintro ⟨_, _, _, _, _, _, _, hP, _, _, _⟩
    obtain ⟨j, v, ht_eq⟩ := (isSlotTagP_eq_true_iff P t (ω.2.2 t)).mp hP
    have hsome : ((psiRegs P k κ).lens (Oreg t)).get ω = some v := by
      cases hpat : P.pattern t <;>
        simp [Oreg, psiRegs, TC.Regs.cfg, TC.cfgLens, TC.refEnvLens, TC.slotOutLens,
          TC.Lens.snd, TC.Lens.pi, TC.Lens.option, TC.HasData.outField, TC.Lens.sum,
          LC.Lab1.outLens, slotLab, hpat, ht_eq]
    rw [hsome] at hget; cases hget
  | some v =>
    rw [Finset.sum_eq_single ω]
    · rw [TC.Lens.op_apply, (TC.Lens.link_eq_some_iff hf).mpr ⟨hget, hf.set_get ω v hget⟩]
      simp
    · intro x _ hx
      rw [TC.Lens.op_apply]
      cases hlk : ((psiRegs P k κ).lens (Oreg t)).link x ω with
      | none => simp
      | some p =>
        obtain ⟨hp1, hset⟩ := (TC.Lens.link_eq_some_iff hf).mp hlk
        have hp2 : p.2 = v := Option.some.inj (by
          have := congrArg ((psiRegs P k κ).lens (Oreg t)).get hset
          rw [hf.get_set, hp1, hget] at this
          simpa using this)
        by_cases hp : p.1 = p.2
        · rw [hp2] at hp
          rw [← hset, hp2, ← hp, hf.set_get x p.1 hp1] at hx
          exact absurd rfl hx
        · simp [Matrix.one_apply, hp]
    · intro h; exact absurd (Finset.mem_univ ω) h

namespace LAppOrderedMassAux

private theorem envJointSites_writeOn_s {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (T : Finset (Fin P.L)) {s : Fin P.L} (hs : s ∉ T)
    (g : T → TC.Dat k × TC.Dat k) (e : LowEnv P k κ) :
    ((envJointSites P k κ).writeOn T g e) s = e s ∧
      ∀ x : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ),
        (envJointSites P k κ).writeOn T g (Function.update e s x) =
          Function.update ((envJointSites P k κ).writeOn T g e) s x := by
  unfold SiteFamily.writeOn
  suffices h : ∀ (l : List T), (∀ i ∈ l, i.1 ≠ s) →
      (l.foldr (fun (i : T) e' => ((envJointSites P k κ).lens i.1).set e' (g i)) e) s = e s ∧
        ∀ x : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ),
          l.foldr (fun (i : T) e' => ((envJointSites P k κ).lens i.1).set e' (g i))
              (Function.update e s x) =
            Function.update
              (l.foldr (fun (i : T) e' => ((envJointSites P k κ).lens i.1).set e' (g i)) e) s x by
    exact h T.attach.toList fun i _ hi => hs (hi ▸ i.2)
  intro l hl
  induction l with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons i tl ih =>
    have his : i.1 ≠ s := hl i (List.mem_cons_self)
    have htl : ∀ j ∈ tl, j.1 ≠ s := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    obtain ⟨h1, h2⟩ := ih htl
    refine ⟨?_, fun x => ?_⟩
    · change Function.update (List.foldr (fun (i : T) e' => ((envJointSites P k κ).lens i.1).set e' (g i)) e tl)
        i.1 _ s = e s
      rw [Function.update_of_ne (Ne.symm his), h1]
    · change Function.update (List.foldr (fun (i : T) e' => ((envJointSites P k κ).lens i.1).set e' (g i))
          (Function.update e s x) tl) i.1 _ =
        Function.update (Function.update (List.foldr (fun (i : T) e' => ((envJointSites P k κ).lens i.1).set e' (g i)) e tl)
          i.1 _) s x
      rw [h2 x, Function.update_of_ne his, Function.update_comm his]

private theorem envJointSites_lensOn_update {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (T : Finset (Fin P.L)) {s : Fin P.L} (hs : s ∉ T)
    (e : LowEnv P k κ) (x : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) :
    ((envJointSites P k κ).lensOn T).get (Function.update e s x) =
      ((envJointSites P k κ).lensOn T).get e ∧
    ∀ g : T → TC.Dat k × TC.Dat k,
      ((envJointSites P k κ).lensOn T).set e g s = e s ∧
      ((envJointSites P k κ).lensOn T).set (Function.update e s x) g =
        Function.update (((envJointSites P k κ).lensOn T).set e g) s x := by
  have hget_i : ∀ i : T, ((envJointSites P k κ).lens i.1).get (Function.update e s x) =
      ((envJointSites P k κ).lens i.1).get e := fun i => by
    have his : i.1 ≠ s := fun h => hs (h ▸ i.2)
    simp [envJointSites, TC.Lens.pi, Function.update_of_ne his]
  have hget : ((envJointSites P k κ).lensOn T).get (Function.update e s x) =
      ((envJointSites P k κ).lensOn T).get e := by
    simp only [SiteFamily.lensOn, hget_i]
  refine ⟨hget, fun g => ?_⟩
  simp only [SiteFamily.lensOn, hget_i]
  split_ifs
  · exact ⟨(envJointSites_writeOn_s P T hs g e).1, (envJointSites_writeOn_s P T hs g e).2 x⟩
  · exact ⟨by simp, rfl⟩

private theorem envJointSites_symProjAt_of_not_mem {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (T : Finset (Fin P.L)) {s : Fin P.L} (hs : s ∉ T) (e₁ e₂ : LowEnv P k κ) :
    (e₁ s ≠ e₂ s → (envJointSites P k κ).symProjAt false T e₁ e₂ = 0) ∧
    (e₁ s = e₂ s → ∀ x : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ),
      (envJointSites P k κ).symProjAt false T (Function.update e₁ s x) (Function.update e₂ s x) =
        (envJointSites P k κ).symProjAt false T e₁ e₂) := by
  set L := (envJointSites P k κ).lensOn T
  have hL : L.Lawful := (envJointSites P k κ).lensOn_lawful T
  refine ⟨fun hne => ?_, fun heq_s x => ?_⟩
  · rw [SiteFamily.symProjAt, TC.Lens.op_apply]
    cases hlk : L.link e₁ e₂ with
    | none => rfl
    | some p =>
      obtain ⟨_, hset⟩ := (TC.Lens.link_eq_some_iff hL).mp hlk
      have heq := (envJointSites_lensOn_update P T hs e₁ none).2 p.2 |>.1
      rw [hset] at heq
      exact absurd heq.symm hne
  · rw [SiteFamily.symProjAt, TC.Lens.op_apply, TC.Lens.op_apply]
    have hupd := envJointSites_lensOn_update P T hs e₁ x
    have hlink : L.link (Function.update e₁ s x) (Function.update e₂ s x) = L.link e₁ e₂ := by
      cases hlk : L.link e₁ e₂ with
      | none =>
        cases hlk2 : L.link (Function.update e₁ s x) (Function.update e₂ s x) with
        | none => rfl
        | some p =>
          obtain ⟨hp1, hset2⟩ := (TC.Lens.link_eq_some_iff hL).mp hlk2
          rw [hupd.1] at hp1
          rw [(hupd.2 p.2).2] at hset2
          have hset : L.set e₁ p.2 = e₂ := by
            funext j
            by_cases hj : j = s
            · subst hj; rw [(hupd.2 p.2).1, heq_s]
            · have := congrFun hset2 j
              simpa [Function.update_of_ne hj] using this
          have := (TC.Lens.link_eq_some_iff hL).mpr ⟨hp1, hset⟩
          rw [hlk] at this; cases this
      | some p =>
        obtain ⟨hp1, hset⟩ := (TC.Lens.link_eq_some_iff hL).mp hlk
        refine (TC.Lens.link_eq_some_iff hL).mpr ⟨by rwa [hupd.1], ?_⟩
        rw [(hupd.2 p.2).2, hset]
    rw [hlink]

private theorem nullProj_liftEnv {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {A : CMatrix (LowEnv P k κ)} (hA : A.IsHermitian) :
    nullProj (liftEnv P k κ A) = liftEnv P k κ (nullProj A) := by
  have hLA : (liftEnv P k κ A).IsHermitian := by
    ext ω' ω
    simp only [Matrix.conjTranspose_apply, liftEnv, Matrix.of_apply]
    by_cases h : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
    · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h]
      exact congrFun (congrFun hA.eq ω'.2.2) ω.2.2
    · have h' : ¬ (ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1) := fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
      simp [h, h']
  have hQh : (liftEnv P k κ (nullProj A)).IsHermitian := by
    ext ω' ω
    simp only [Matrix.conjTranspose_apply, liftEnv, Matrix.of_apply]
    by_cases h : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
    · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h]
      exact congrFun (congrFun (nullProj_isHermitian A).eq ω'.2.2) ω.2.2
    · have h' : ¬ (ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1) := fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
      simp [h, h']
  have hQp : liftEnv P k κ (nullProj A) * liftEnv P k κ (nullProj A) = liftEnv P k κ (nullProj A) := by
    rw [← liftEnv_mul, nullProj_mul_self]
  have hslice : ∀ (M : CMatrix (LowEnv P k κ)) (v : PsiCfg P k κ → ℂ)
      (a : (TC.Dat k × Fin 2) × P.Junk) (r : LC.Ref k) (e : LowEnv P k κ),
      (liftEnv P k κ M *ᵥ v) (a, r, e) = (M *ᵥ fun e' => v (a, r, e')) e := by
    intro M v a r e
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
      · simp [liftEnv, Matrix.mulVec, dotProduct]
      · intro r' _ hr'; refine Finset.sum_eq_zero fun e' _ => by simp [liftEnv, hr'.symm]
      · intro h; exact absurd (Finset.mem_univ r) h
    · intro a' _ ha'; refine Finset.sum_eq_zero fun re' _ => by simp [liftEnv, ha'.symm]
    · intro h; exact absurd (Finset.mem_univ a) h
  refine nullProj_eq_of_isHermitian_idem hLA hQh hQp fun v => ?_
  constructor
  · intro hv; funext ⟨a, r, e⟩
    have ha : nullProj A *ᵥ (fun e' => v (a, r, e')) = fun e' => v (a, r, e') := by
      funext e'
      have := congrFun hv (a, r, e')
      rwa [hslice] at this
    rw [hslice, (nullProj_mulVec_eq_self_iff hA _).mp ha]; rfl
  · intro hv; funext ⟨a, r, e⟩
    have ha : A *ᵥ (fun e' => v (a, r, e')) = 0 := by
      funext e'
      have := congrFun hv (a, r, e')
      rwa [hslice] at this
    rw [hslice, (nullProj_mulVec_eq_self_iff hA _).mpr ha]

private theorem normSq_mulVec_le_of_mul_conjTranspose_diag {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β ℂ) (d : α → Prop) [DecidablePred d]
    (h : M * Mᴴ = Matrix.diagonal fun i => if d i then (1 : ℂ) else 0) (v : β → ℂ) :
    ∑ i : α, ‖(M *ᵥ v) i‖ ^ 2 ≤ ∑ j : β, ‖v j‖ ^ 2 := by
  set y : α → ℂ := M *ᵥ v
  set z : β → ℂ := Mᴴ *ᵥ y
  have hz_le : ∑ j : β, ‖z j‖ ^ 2 ≤ ∑ i : α, ‖y i‖ ^ 2 := by
    have h1 : ((∑ j : β, ‖z j‖ ^ 2 : ℝ) : ℂ) = star y ⬝ᵥ ((M * Mᴴ) *ᵥ y) := by
      have hLHS : star z ⬝ᵥ z = ((∑ j : β, ‖z j‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, star_mul_self_eq_norm_sq, Complex.ofReal_sum]
      rw [← hLHS, ← Matrix.mulVec_mulVec]
      change star (Mᴴ *ᵥ y) ⬝ᵥ z = star y ⬝ᵥ (M *ᵥ z)
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]
    rw [h] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.ofReal_re, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply,
      Complex.re_sum] at hre
    rw [hre]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · rw [one_mul, star_mul_self_eq_norm_sq, Complex.ofReal_re]
    · simp
  have hy_eq : ∑ i : α, ‖y i‖ ^ 2 = (star z ⬝ᵥ v).re := by
    have h1 : star y ⬝ᵥ y = star z ⬝ᵥ v := by
      change star y ⬝ᵥ (M *ᵥ v) = star (Mᴴ *ᵥ y) ⬝ᵥ v
      symm
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]
    have hre := congrArg Complex.re h1.symm
    rw [hre]
    simp only [dotProduct, Pi.star_apply, star_mul_self_eq_norm_sq, Complex.re_sum,
      Complex.ofReal_re]
  have hcs : (star z ⬝ᵥ v).re ≤ Real.sqrt (∑ j : β, ‖z j‖ ^ 2) * Real.sqrt (∑ j : β, ‖v j‖ ^ 2) := by
    calc (star z ⬝ᵥ v).re
        ≤ ‖star z ⬝ᵥ v‖ := Complex.re_le_norm _
      _ = ‖∑ j : β, star (z j) * v j‖ := rfl
      _ ≤ ∑ j : β, ‖star (z j) * v j‖ := norm_sum_le _ _
      _ = ∑ j : β, ‖z j‖ * ‖v j‖ := Finset.sum_congr rfl fun j _ => by rw [norm_mul, norm_star]
      _ = Real.sqrt ((∑ j : β, ‖z j‖ * ‖v j‖) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm
      _ ≤ Real.sqrt ((∑ j : β, ‖z j‖ ^ 2) * ∑ j : β, ‖v j‖ ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖z j‖) (fun j => ‖v j‖))
      _ = Real.sqrt (∑ j : β, ‖z j‖ ^ 2) * Real.sqrt (∑ j : β, ‖v j‖ ^ 2) :=
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  set ny : ℝ := Real.sqrt (∑ i : α, ‖y i‖ ^ 2)
  set nv : ℝ := Real.sqrt (∑ j : β, ‖v j‖ ^ 2)
  have hny2 : ny ^ 2 = ∑ i : α, ‖y i‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hnv2 : nv ^ 2 = ∑ j : β, ‖v j‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hz_sqrt : Real.sqrt (∑ j : β, ‖z j‖ ^ 2) ≤ ny := Real.sqrt_le_sqrt hz_le
  have hprod : ny ^ 2 ≤ ny * nv := by
    calc ny ^ 2 = (star z ⬝ᵥ v).re := by rw [hny2, hy_eq]
      _ ≤ Real.sqrt (∑ j : β, ‖z j‖ ^ 2) * nv := hcs
      _ ≤ ny * nv := mul_le_mul_of_nonneg_right hz_sqrt (Real.sqrt_nonneg _)
  nlinarith [Real.sqrt_nonneg (∑ i : α, ‖y i‖ ^ 2), Real.sqrt_nonneg (∑ j : β, ‖v j‖ ^ 2)]

end LAppOrderedMassAux

/-- For `s ∉ sites`, `braFO s` intertwines the lifted joint-outward sector projection on `PsiCfg`
with `midJointSectorProj` on `MidCfg`. -/
theorem braFO_mul_liftEnv_joint {s : Fin P.L} {sites : Finset (Fin P.L)} (hs : s ∉ sites)
    (a : ℕ) :
    braFO P k κ s * liftEnv P k κ ((envJointSites P k κ).sectorProj false a sites) =
      midJointSectorProj P k κ a sites * braFO P k κ s := by
  set F := envJointSites P k κ
  have hsym : ∀ T ∈ sites.powersetCard (a + 1),
      ((1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ ((1 : CMatrix (LC.Ref k)) ⊗ₖ F.symProjAt false T)) *
        braFO P k κ s =
      braFO P k κ s * liftEnv P k κ (F.symProjAt false T) := by
    intro T hT
    have hsT : s ∉ T := fun h => hs ((Finset.mem_powersetCard.mp hT).1 h)
    ext ⟨⟨u, h, z⟩, ref, e'⟩ ⟨⟨⟨a₁, h₁⟩, z₁⟩, ref₁, e⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : (∑ ω₂ : MidCfg P k κ,
        ((1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ
          ((1 : CMatrix (LC.Ref k)) ⊗ₖ F.symProjAt false T)) ((u, h, z), ref, e') ω₂ *
        braFO P k κ s ω₂ (((a₁, h₁), z₁), ref₁, e)) =
        if (h, z) = (h₁, z₁) ∧ ref = ref₁ ∧ e s = some (slotLab P s (.tagC u a₁)) then
          F.symProjAt false T e' (Function.update e s none) * (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹
        else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (u, h, z)]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single ref]
        · rw [Finset.sum_eq_single (Function.update e s none)]
          · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul,
              braFO, Matrix.of_apply, Function.update_self, true_and]
            by_cases hc : (h, z) = (h₁, z₁) ∧ ref = ref₁ ∧ e s = some (slotLab P s (.tagC u a₁))
            · simp [hc]
            · simp
          · intro e₂ _ he₂
            simp only [braFO, Matrix.of_apply]
            rw [if_neg (by tauto), mul_zero]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro ref₂ _ hr₂; refine Finset.sum_eq_zero fun e₂ _ => by
            simp [Matrix.kroneckerMap_apply, hr₂.symm]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro uhz₂ _ hne; refine Finset.sum_eq_zero fun re₂ _ => by
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hne.symm]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hR : (∑ ω₂ : PsiCfg P k κ,
        braFO P k κ s ((u, h, z), ref, e') ω₂ *
        liftEnv P k κ (F.symProjAt false T) ω₂ (((a₁, h₁), z₁), ref₁, e)) =
        if (h, z) = (h₁, z₁) ∧ ref = ref₁ ∧ e' s = none then
          (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ *
            F.symProjAt false T (Function.update e' s (some (slotLab P s (.tagC u a₁)))) e
        else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ((a₁, h₁), z₁)]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single ref₁]
        · by_cases hc : (h, z) = (h₁, z₁) ∧ ref = ref₁ ∧ e' s = none
          · rw [if_pos hc]
            rw [Finset.sum_eq_single (Function.update e' s (some (slotLab P s (.tagC u a₁))))]
            · have hupd : Function.update
                  (Function.update e' s (some (slotLab P s (.tagC u a₁)))) s none = e' := by
                rw [Function.update_idem]
                funext j; by_cases hj : j = s
                · subst hj; simp [hc.2.2]
                · simp [Function.update_of_ne hj]
              simp [braFO, liftEnv, hc, hupd]
            · intro e₂ _ he₂
              simp only [braFO, Matrix.of_apply]
              rw [if_neg, zero_mul]
              rintro ⟨_, _, _, hu, hs2⟩
              apply he₂
              funext j
              by_cases hj : j = s
              · subst hj; simp [hs2]
              · have := congrFun hu j
                simpa [Function.update_of_ne hj] using this
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · rw [if_neg hc]
            refine Finset.sum_eq_zero fun e₂ _ => ?_
            simp only [braFO, Matrix.of_apply]
            rw [if_neg (by tauto), zero_mul]
        · intro ref₂ _ hr₂; refine Finset.sum_eq_zero fun e₂ _ => by simp [liftEnv, hr₂]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro ahz₂ _ hne; refine Finset.sum_eq_zero fun re₂ _ => by simp [liftEnv, hne]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    change (∑ ω₂ : MidCfg P k κ,
        ((1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ
          ((1 : CMatrix (LC.Ref k)) ⊗ₖ F.symProjAt false T)) ((u, h, z), ref, e') ω₂ *
        braFO P k κ s ω₂ (((a₁, h₁), z₁), ref₁, e)) =
      (∑ ω₂ : PsiCfg P k κ,
        braFO P k κ s ((u, h, z), ref, e') ω₂ *
        liftEnv P k κ (F.symProjAt false T) ω₂ (((a₁, h₁), z₁), ref₁, e))
    rw [hL, hR]
    by_cases hbase : (h, z) = (h₁, z₁) ∧ ref = ref₁
    · rcases hbase with ⟨h1, r1⟩
      simp only [h1, r1, true_and]
      by_cases hs1 : e' s = none
      · by_cases hs2 : e s = some (slotLab P s (.tagC u a₁))
        · simp only [hs1, hs2, ↓reduceIte]
          rw [mul_comm]
          congr 1
          have := (LAppOrderedMassAux.envJointSites_symProjAt_of_not_mem P T hsT
            e' (Function.update e s none)).2 (by rw [hs1, Function.update_self])
            (some (slotLab P s (.tagC u a₁)))
          have heq1 : Function.update (Function.update e s none) s
              (some (slotLab P s (.tagC u a₁))) = e := by
            rw [Function.update_idem]
            funext j; by_cases hj : j = s
            · subst hj; simp [hs2]
            · simp [Function.update_of_ne hj]
          rw [heq1] at this
          exact this.symm
        · simp only [hs1, hs2, ↓reduceIte]
          have h0 := (LAppOrderedMassAux.envJointSites_symProjAt_of_not_mem P T hsT
            (Function.update e' s (some (slotLab P s (.tagC u a₁)))) e).1
            (by rw [Function.update_self]; exact Ne.symm hs2)
          rw [show F.symProjAt false T _ e = 0 from h0, mul_zero]
      · by_cases hs2 : e s = some (slotLab P s (.tagC u a₁))
        · simp only [hs1, hs2, ↓reduceIte]
          have h0 := (LAppOrderedMassAux.envJointSites_symProjAt_of_not_mem P T hsT
            e' (Function.update e s none)).1 (by rw [Function.update_self]; exact hs1)
          rw [show F.symProjAt false T e' _ = 0 from h0, zero_mul]
        · simp [hs1, hs2]
    · have hL0 : ¬ ((h, z) = (h₁, z₁) ∧ ref = ref₁ ∧ e s = some (slotLab P s (.tagC u a₁))) :=
        fun ⟨a, b, _⟩ => hbase ⟨a, b⟩
      have hR0 : ¬ ((h, z) = (h₁, z₁) ∧ ref = ref₁ ∧ e' s = none) :=
        fun ⟨a, b, _⟩ => hbase ⟨a, b⟩
      rw [if_neg hL0, if_neg hR0]
  have hN : ((1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ
        ((1 : CMatrix (LC.Ref k)) ⊗ₖ F.Nsym false (a + 1) sites)) * braFO P k κ s =
      braFO P k κ s * liftEnv P k κ (F.Nsym false (a + 1) sites) := by
    rw [SiteFamily.Nsym_def]
    have hsum1 : ∀ (S' : Finset (Finset (Fin P.L))) (f : Finset (Fin P.L) → CMatrix (LowEnv P k κ)),
        (1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ ((1 : CMatrix (LC.Ref k)) ⊗ₖ ∑ x ∈ S', f x) =
          ∑ x ∈ S', (1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ ((1 : CMatrix (LC.Ref k)) ⊗ₖ f x) := by
      intro S' f; ext ⟨a₁, r₁, e₁⟩ ⟨a₂, r₂, e₂⟩
      simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    have hsum2 : ∀ (S' : Finset (Finset (Fin P.L))) (f : Finset (Fin P.L) → CMatrix (LowEnv P k κ)),
        liftEnv P k κ (∑ x ∈ S', f x) = ∑ x ∈ S', liftEnv P k κ (f x) := by
      intro S' f; ext ω' ω
      simp [liftEnv, Matrix.sum_apply]
    rw [hsum1, hsum2, Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl hsym
  have hNh : (F.Nsym false (a + 1) sites).IsHermitian := F.Nsym_isHermitian false (a + 1) sites
  have hLNh : ((1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ
      ((1 : CMatrix (LC.Ref k)) ⊗ₖ F.Nsym false (a + 1) sites)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hNh.eq]
  have hRNh : (liftEnv P k κ (F.Nsym false (a + 1) sites)).IsHermitian := by
    ext ω' ω
    simp only [Matrix.conjTranspose_apply, liftEnv, Matrix.of_apply]
    by_cases h : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
    · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h]; exact congrFun (congrFun hNh.eq ω'.2.2) ω.2.2
    · have h' : ¬ (ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1) := fun ⟨x, y⟩ => h ⟨x.symm, y.symm⟩
      simp [h, h']
  have hres := LAppOrderedMassAux.nullProj_mul_eq_of_mul_eq hLNh hRNh hN
  have h1 : nullProj ((1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ
        ((1 : CMatrix (LC.Ref k)) ⊗ₖ F.Nsym false (a + 1) sites)) =
      midJointSectorProj P k κ a sites := by
    rw [LAppOrderedMassAux.nullProj_one_kron (by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hNh.eq]),
      LAppOrderedMassAux.nullProj_one_kron hNh]
    rfl
  have h2 : nullProj (liftEnv P k κ (F.Nsym false (a + 1) sites)) =
      liftEnv P k κ (F.sectorProj false a sites) :=
    LAppOrderedMassAux.nullProj_liftEnv P hNh
  rw [h1, h2] at hres
  exact hres.symm

/-- `midCenterOp M_R M_I` commutes with `midJointSectorProj` (they act on disjoint registers). -/
theorem midCenterOp_commute_midJointSectorProj (M_R M_I : CMatrix (TC.Dat k)) (a : ℕ)
    (sites : Finset (Fin P.L)) :
    Commute (midCenterOp P k κ M_R M_I) (midJointSectorProj P k κ a sites) := by
  change midCenterOp P k κ M_R M_I * midJointSectorProj P k κ a sites =
    midJointSectorProj P k κ a sites * midCenterOp P k κ M_R M_I
  set G := (envJointSites P k κ).sectorProj false a sites
  ext ⟨⟨u₁, h₁, z₁⟩, ⟨c₁, i₁, h'₁⟩, e₁⟩ ⟨⟨u₂, h₂, z₂⟩, ⟨c₂, i₂, h'₂⟩, e₂⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [midCenterOp, midJointSectorProj, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have hL : (∑ u : TC.Dat k, ∑ h : Fin 2, ∑ z : P.Junk, ∑ c : Fin 2, ∑ i : TC.Dat k,
      ∑ h' : Fin 2, ∑ e : LowEnv P k κ,
        (if (h₁, z₁) = (h, z) ∧ c₁ = c ∧ h'₁ = h' ∧ e₁ = e then M_R i₁ i * M_I u₁ u else 0) *
        ((if (u, h, z) = (u₂, h₂, z₂) then (1 : ℂ) else 0) *
          ((if (c, i, h') = (c₂, i₂, h'₂) then (1 : ℂ) else 0) * G e e₂))) =
      if (h₁, z₁) = (h₂, z₂) ∧ c₁ = c₂ ∧ h'₁ = h'₂ then
        (M_R i₁ i₂ * M_I u₁ u₂) * G e₁ e₂
      else 0 := by
    rw [Finset.sum_eq_single u₂]
    · rw [Finset.sum_eq_single h₂]
      · rw [Finset.sum_eq_single z₂]
        · rw [Finset.sum_eq_single c₂]
          · rw [Finset.sum_eq_single i₂]
            · rw [Finset.sum_eq_single h'₂]
              · rw [Finset.sum_eq_single e₁]
                · simp
                · intro e _ he; simp [he.symm]
                · intro h0; exact absurd (Finset.mem_univ _) h0
              · intro h' _ hh'; refine Finset.sum_eq_zero fun _ _ => by simp [hh']
              · intro h0; exact absurd (Finset.mem_univ _) h0
            · intro i _ hi; refine Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => by simp [hi]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · intro c _ hc; refine Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hc]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro z _ hz; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hz]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro h _ hh; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [hh]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro u _ hu; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hu]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hR : (∑ u : TC.Dat k, ∑ h : Fin 2, ∑ z : P.Junk, ∑ c : Fin 2, ∑ i : TC.Dat k,
      ∑ h' : Fin 2, ∑ e : LowEnv P k κ,
        ((if (u₁, h₁, z₁) = (u, h, z) then (1 : ℂ) else 0) *
          ((if (c₁, i₁, h'₁) = (c, i, h') then (1 : ℂ) else 0) * G e₁ e)) *
        (if (h, z) = (h₂, z₂) ∧ c = c₂ ∧ h' = h'₂ ∧ e = e₂ then M_R i i₂ * M_I u u₂ else 0)) =
      if (h₁, z₁) = (h₂, z₂) ∧ c₁ = c₂ ∧ h'₁ = h'₂ then
        G e₁ e₂ * (M_R i₁ i₂ * M_I u₁ u₂)
      else 0 := by
    rw [Finset.sum_eq_single u₁]
    · rw [Finset.sum_eq_single h₁]
      · rw [Finset.sum_eq_single z₁]
        · rw [Finset.sum_eq_single c₁]
          · rw [Finset.sum_eq_single i₁]
            · rw [Finset.sum_eq_single h'₁]
              · rw [Finset.sum_eq_single e₂]
                · simp
                · intro e _ he; simp [he]
                · intro h0; exact absurd (Finset.mem_univ _) h0
              · intro h' _ hh'; refine Finset.sum_eq_zero fun _ _ => by simp [hh'.symm]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            · intro i _ hi; refine Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => by simp [hi.symm]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · intro c _ hc; refine Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hc.symm]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro z _ hz; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hz.symm]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro h _ hh; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [hh.symm]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro u _ hu; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hu.symm]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hL, hR]
  split_ifs <;> ring

/-- `braFO s` is a contraction (`(braFO s)ᴴ * braFO s = tagCProj s * bellAt .out (Oreg s) ≤ 1`). -/
theorem normSq_braFO_mulVec_le (s : Fin P.L) (v : PsiCfg P k κ → ℂ) :
    ∑ ω' : MidCfg P k κ, ‖(braFO P k κ s *ᵥ v) ω'‖ ^ 2 ≤
      ∑ ω : PsiCfg P k κ, ‖v ω‖ ^ 2 := by
  refine LAppOrderedMassAux.normSq_mulVec_le_of_mul_conjTranspose_diag (braFO P k κ s)
    (fun ω' => ω'.2.2 s = none) ?_ v
  ext ⟨⟨u₁, h₁, z₁⟩, ref₁, e₁⟩ ⟨⟨u₂, h₂, z₂⟩, ref₂, e₂⟩
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hcond : ((u₁, h₁, z₁), ref₁, e₁) = ((u₂, h₂, z₂), ref₂, e₂)
  · rw [if_pos hcond]
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩ : (u₁ = u₂ ∧ h₁ = h₂ ∧ z₁ = z₂) ∧ ref₁ = ref₂ ∧ e₁ = e₂ := by
      simpa using hcond
    by_cases hs : e₁ s = none
    · rw [if_pos hs]
      have hcard : (Fintype.card (TC.Dat k) : ℂ) = ((2 ^ k : ℝ) : ℂ) := by simp [TC.Dat]
      have hinner : ∀ a : TC.Dat k,
          (∑ e : LowEnv P k κ,
            braFO P k κ s ((u₁, h₁, z₁), ref₁, e₁) (((a, h₁), z₁), ref₁, e) *
            star (braFO P k κ s ((u₁, h₁, z₁), ref₁, e₁) (((a, h₁), z₁), ref₁, e))) =
          ((2 ^ k : ℝ) : ℂ)⁻¹ := by
        intro a
        rw [Finset.sum_eq_single (Function.update e₁ s (some (slotLab P s (.tagC u₁ a))))]
        · have hupd : Function.update
              (Function.update e₁ s (some (slotLab P s (.tagC u₁ a)))) s none = e₁ := by
            rw [Function.update_idem]
            funext j; by_cases hj : j = s
            · subst hj; simp [hs]
            · simp [Function.update_of_ne hj]
          simp only [braFO, Matrix.of_apply, true_and, hs, hupd, Function.update_self, ↓reduceIte,
            star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv]
          congr 1
          exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ k)
        · intro e _ he
          simp only [braFO, Matrix.of_apply]
          rw [if_neg, zero_mul]
          rintro ⟨_, _, _, hu, hes⟩
          apply he; funext j; by_cases hj : j = s
          · subst hj; simp [hes]
          · have := congrFun hu j; simpa [Function.update_of_ne hj] using this
        · intro h0; exact absurd (Finset.mem_univ _) h0
      rw [Fintype.sum_prod_type]
      have hmid : (∑ ahz : (TC.Dat k × Fin 2) × P.Junk, ∑ re : LC.Ref k × LowEnv P k κ,
          braFO P k κ s ((u₁, h₁, z₁), ref₁, e₁) (ahz, re) *
          (braFO P k κ s)ᴴ (ahz, re) ((u₁, h₁, z₁), ref₁, e₁)) =
          ∑ ahz : (TC.Dat k × Fin 2) × P.Junk, ∑ r : LC.Ref k, ∑ e : LowEnv P k κ,
            braFO P k κ s ((u₁, h₁, z₁), ref₁, e₁) (ahz, r, e) *
            star (braFO P k κ s ((u₁, h₁, z₁), ref₁, e₁) (ahz, r, e)) :=
        Finset.sum_congr rfl fun ahz _ => by rw [Fintype.sum_prod_type]; rfl
      rw [hmid]
      calc (∑ ahz : (TC.Dat k × Fin 2) × P.Junk, ∑ r : LC.Ref k, ∑ e : LowEnv P k κ,
              braFO P k κ s ((u₁, h₁, z₁), ref₁, e₁) (ahz, r, e) *
              star (braFO P k κ s ((u₁, h₁, z₁), ref₁, e₁) (ahz, r, e)))
          = ∑ ahz : (TC.Dat k × Fin 2) × P.Junk, ∑ e : LowEnv P k κ,
              braFO P k κ s ((u₁, h₁, z₁), ref₁, e₁) (ahz, ref₁, e) *
              star (braFO P k κ s ((u₁, h₁, z₁), ref₁, e₁) (ahz, ref₁, e)) := by
            refine Finset.sum_congr rfl fun ahz _ => ?_
            rw [Finset.sum_eq_single ref₁]
            · intro r _ hr; refine Finset.sum_eq_zero fun e _ => by simp [braFO, hr.symm]
            · intro h0; exact absurd (Finset.mem_univ _) h0
        _ = ∑ ah : TC.Dat k × Fin 2, ∑ e : LowEnv P k κ,
              braFO P k κ s ((u₁, h₁, z₁), ref₁, e₁) ((ah, z₁), ref₁, e) *
              star (braFO P k κ s ((u₁, h₁, z₁), ref₁, e₁) ((ah, z₁), ref₁, e)) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun ah _ => ?_
            rw [Finset.sum_eq_single z₁]
            · intro z _ hz; refine Finset.sum_eq_zero fun e _ => by simp [braFO, hz.symm]
            · intro h0; exact absurd (Finset.mem_univ _) h0
        _ = ∑ a : TC.Dat k, ∑ e : LowEnv P k κ,
              braFO P k κ s ((u₁, h₁, z₁), ref₁, e₁) (((a, h₁), z₁), ref₁, e) *
              star (braFO P k κ s ((u₁, h₁, z₁), ref₁, e₁) (((a, h₁), z₁), ref₁, e)) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single h₁]
            · intro h _ hh; refine Finset.sum_eq_zero fun e _ => by simp [braFO, hh.symm]
            · intro h0; exact absurd (Finset.mem_univ _) h0
        _ = 1 := by
            simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
            have hne : ((2 ^ k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 ^ k : ℝ) ≠ 0)
            exact mul_inv_cancel₀ hne
    · rw [if_neg hs]
      exact Finset.sum_eq_zero fun ω _ => by simp [braFO, hs]
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun ω _ => ?_
    simp only [Matrix.conjTranspose_apply, braFO, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; apply hcond
      have hhz : (h₁, z₁) = (h₂, z₂) := h1.1.trans h2.1.symm
      have href : ref₁ = ref₂ := h1.2.1.trans h2.2.1.symm
      have he : e₁ = e₂ := h1.2.2.2.1.symm.trans h2.2.2.2.1
      have htag : slotLab P s (.tagC u₁ ω.1.1.1) = slotLab P s (.tagC u₂ ω.1.1.1) :=
        Option.some.inj (h1.2.2.2.2.symm.trans h2.2.2.2.2)
      have hu : u₁ = u₂ := by
        cases hpat : P.pattern s <;> simp [slotLab, hpat] at htag <;> exact htag
      exact Prod.ext (Prod.ext hu (Prod.ext (congrArg Prod.fst hhz) (congrArg Prod.snd hhz)))
        (Prod.ext href he)
    · simp
    · simp
    · simp

/-- `braPair t` is a contraction. -/
theorem normSq_braPair_mulVec_le (t : Fin P.L) (x : MidCfg P k κ → ℂ) :
    ∑ ω'' : RestCfg P k κ, ‖(braPair P k κ t *ᵥ x) ω''‖ ^ 2 ≤
      ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
  refine LAppOrderedMassAux.normSq_mulVec_le_of_mul_conjTranspose_diag (braPair P k κ t)
    (fun ω'' => ω''.2.2 t = none) ?_ x
  ext ⟨⟨h₁, z₁⟩, ⟨c₁, h'₁⟩, e₁⟩ ⟨⟨h₂, z₂⟩, ⟨c₂, h'₂⟩, e₂⟩
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hcond : ((h₁, z₁), (c₁, h'₁), e₁) = ((h₂, z₂), (c₂, h'₂), e₂)
  · rw [if_pos hcond]
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ : (h₁ = h₂ ∧ z₁ = z₂) ∧ (c₁ = c₂ ∧ h'₁ = h'₂) ∧ e₁ = e₂ := by
      simpa using hcond
    by_cases ht : e₁ t = none
    · rw [if_pos ht]
      have hterm : ∀ u i : TC.Dat k,
          (∑ e : LowEnv P k κ,
            braPair P k κ t ((h₁, z₁), (c₁, h'₁), e₁) ((u, h₁, z₁), (c₁, i, h'₁), e) *
            star (braPair P k κ t ((h₁, z₁), (c₁, h'₁), e₁) ((u, h₁, z₁), (c₁, i, h'₁), e))) =
          (((2 ^ k : ℝ) : ℂ)⁻¹) ^ 2 := by
        intro u i
        rw [Finset.sum_eq_single (Function.update e₁ t (some (slotLab P t (.tagP i u))))]
        · have hupd : Function.update
              (Function.update e₁ t (some (slotLab P t (.tagP i u)))) t none = e₁ := by
            rw [Function.update_idem]
            funext j; by_cases hj : j = t
            · subst hj; simp [ht]
            · simp [Function.update_of_ne hj]
          have hsq : ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 2 = ((2 ^ k : ℝ) : ℂ)⁻¹ := by
            rw [inv_pow]; congr 1
            exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ k)
          simp only [braPair, Matrix.of_apply, true_and, ht, hupd, Function.update_self, ↓reduceIte,
            hsq, star_inv₀, Complex.star_def, Complex.conj_ofReal, sq]
        · intro e _ he
          simp only [braPair, Matrix.of_apply]
          rw [if_neg, zero_mul]
          rintro ⟨_, _, _, hu, het⟩
          apply he; funext j; by_cases hj : j = t
          · subst hj; simp [het]
          · have := congrFun hu j; simpa [Function.update_of_ne hj] using this
        · intro h0; exact absurd (Finset.mem_univ _) h0
      have hcard : (Fintype.card (TC.Dat k) : ℂ) = ((2 ^ k : ℝ) : ℂ) := by simp [TC.Dat]
      rw [Fintype.sum_prod_type]
      have hmid : (∑ uhz : TC.Dat k × Fin 2 × P.Junk, ∑ re : LC.Ref k × LowEnv P k κ,
          braPair P k κ t ((h₁, z₁), (c₁, h'₁), e₁) (uhz, re) *
          (braPair P k κ t)ᴴ (uhz, re) ((h₁, z₁), (c₁, h'₁), e₁)) =
          ∑ uhz : TC.Dat k × Fin 2 × P.Junk, ∑ r : LC.Ref k, ∑ e : LowEnv P k κ,
            braPair P k κ t ((h₁, z₁), (c₁, h'₁), e₁) (uhz, r, e) *
            star (braPair P k κ t ((h₁, z₁), (c₁, h'₁), e₁) (uhz, r, e)) :=
        Finset.sum_congr rfl fun _ _ => by rw [Fintype.sum_prod_type]; rfl
      rw [hmid, Fintype.sum_prod_type]
      calc (∑ u : TC.Dat k, ∑ hz : Fin 2 × P.Junk, ∑ r : LC.Ref k, ∑ e : LowEnv P k κ,
              braPair P k κ t ((h₁, z₁), (c₁, h'₁), e₁) ((u, hz), r, e) *
              star (braPair P k κ t ((h₁, z₁), (c₁, h'₁), e₁) ((u, hz), r, e)))
          = ∑ u : TC.Dat k, ∑ r : LC.Ref k, ∑ e : LowEnv P k κ,
              braPair P k κ t ((h₁, z₁), (c₁, h'₁), e₁) ((u, h₁, z₁), r, e) *
              star (braPair P k κ t ((h₁, z₁), (c₁, h'₁), e₁) ((u, h₁, z₁), r, e)) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_eq_single (h₁, z₁)]
            · intro hz _ hhz; refine Finset.sum_eq_zero fun r _ =>
                Finset.sum_eq_zero fun e _ => by simp [braPair, hhz.symm]
            · intro h0; exact absurd (Finset.mem_univ _) h0
        _ = ∑ u : TC.Dat k, ∑ i : TC.Dat k, ∑ e : LowEnv P k κ,
              braPair P k κ t ((h₁, z₁), (c₁, h'₁), e₁) ((u, h₁, z₁), (c₁, i, h'₁), e) *
              star (braPair P k κ t ((h₁, z₁), (c₁, h'₁), e₁) ((u, h₁, z₁), (c₁, i, h'₁), e)) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_eq_single c₁]
            · rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single h'₁]
              · intro h' _ hh'; refine Finset.sum_eq_zero fun e _ => by
                  simp [braPair, hh'.symm]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            · intro c _ hc; refine Finset.sum_eq_zero fun ih _ =>
                Finset.sum_eq_zero fun e _ => by simp [braPair, hc.symm]
            · intro h0; exact absurd (Finset.mem_univ _) h0
        _ = 1 := by
            simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
            have hne : ((2 ^ k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 ^ k : ℝ) ≠ 0)
            field_simp [hne]
    · rw [if_neg ht]
      exact Finset.sum_eq_zero fun ω' _ => by simp [braPair, ht]
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun ω' _ => ?_
    simp only [Matrix.conjTranspose_apply, braPair, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; apply hcond
      have hhz : (h₁, z₁) = (h₂, z₂) := h1.1.trans h2.1.symm
      have hch : (c₁, h'₁) = (c₂, h'₂) := h1.2.1.trans h2.2.1.symm
      have he : e₁ = e₂ := h1.2.2.2.1.symm.trans h2.2.2.2.1
      rw [hhz, hch, he]
    · simp
    · simp
    · simp

section OpNorm

open scoped Matrix.Norms.L2Operator

/-- `midCenterOp M_R M_I` is a contraction whenever `M_R` and `M_I` are L2-operator contractions. -/
theorem normSq_midCenterOp_mulVec_le {M_R M_I : CMatrix (TC.Dat k)}
    (hR : ‖M_R‖ ≤ 1) (hI : ‖M_I‖ ≤ 1) (x : MidCfg P k κ → ℂ) :
    ∑ ω' : MidCfg P k κ, ‖(midCenterOp P k κ M_R M_I *ᵥ x) ω'‖ ^ 2 ≤
      ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
  have hfac : midCenterOp P k κ M_R M_I = midCenterOp P k κ M_R 1 * midCenterOp P k κ 1 M_I := by
    ext ⟨⟨u₁, h₁, z₁⟩, ⟨c₁, i₁, h'₁⟩, e₁⟩ ⟨⟨u₂, h₂, z₂⟩, ⟨c₂, i₂, h'₂⟩, e₂⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single ((u₁, h₁, z₁), (c₁, i₂, h'₁), e₁)]
    · by_cases hc : (h₁, z₁) = (h₂, z₂) ∧ c₁ = c₂ ∧ h'₁ = h'₂ ∧ e₁ = e₂
      · rcases hc with ⟨hhz, rfl, rfl, rfl⟩
        have h1 : h₁ = h₂ := congrArg Prod.fst hhz
        have h2 : z₁ = z₂ := congrArg Prod.snd hhz
        subst h1 h2
        simp [midCenterOp, Matrix.one_apply]
      · simp only [midCenterOp, Matrix.of_apply]
        rw [if_neg hc, if_neg hc, mul_zero]
    · intro ⟨⟨u, h, z⟩, ⟨c, i, h'⟩, e⟩ _ hne
      simp only [midCenterOp, Matrix.of_apply]
      by_cases h1 : (h₁, z₁) = (h, z) ∧ c₁ = c ∧ h'₁ = h' ∧ e₁ = e
      · rcases h1 with ⟨hhz1, rfl, rfl, rfl⟩
        have : h₁ = h ∧ z₁ = z := by simpa using hhz1
        rcases this with ⟨rfl, rfl⟩
        by_cases h2 : (h₁, z₁) = (h₂, z₂) ∧ c₁ = c₂ ∧ h'₁ = h'₂ ∧ e₁ = e₂
        · rcases h2 with ⟨hhz2, rfl, rfl, rfl⟩
          have : h₁ = h₂ ∧ z₁ = z₂ := by simpa using hhz2
          rcases this with ⟨rfl, rfl⟩
          by_cases hu : u₁ = u
          · have hi : i ≠ i₂ := fun hi' => hne (by subst hu hi'; rfl)
            simp [Matrix.one_apply, hi]
          · simp [Matrix.one_apply, hu]
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hbound_vec : ∀ {M : CMatrix (TC.Dat k)}, ‖M‖ ≤ 1 → ∀ w : TC.Dat k → ℂ,
      ∑ j : TC.Dat k, ‖(M *ᵥ w) j‖ ^ 2 ≤ ∑ j : TC.Dat k, ‖w j‖ ^ 2 := by
    intro M hM w
    have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 w)
    have h1 : ‖WithLp.toLp 2 (M *ᵥ w)‖ ≤ ‖WithLp.toLp 2 w‖ := by
      calc ‖WithLp.toLp 2 (M *ᵥ w)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 w‖ := h
        _ ≤ 1 * ‖WithLp.toLp 2 w‖ := mul_le_mul_of_nonneg_right hM (norm_nonneg _)
        _ = ‖WithLp.toLp 2 w‖ := one_mul _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    simpa only [EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp] using hsq
  have hR_le : ∀ y : MidCfg P k κ → ℂ,
      ∑ ω' : MidCfg P k κ, ‖(midCenterOp P k κ M_R 1 *ᵥ y) ω'‖ ^ 2 ≤
        ∑ ω' : MidCfg P k κ, ‖y ω'‖ ^ 2 := by
    intro y
    have hact : ∀ u h z c i h' e,
        (midCenterOp P k κ M_R 1 *ᵥ y) ((u, h, z), (c, i, h'), e) =
          (M_R *ᵥ fun i' => y ((u, h, z), (c, i', h'), e)) i := by
      intro u h z c i h' e
      rw [Matrix.mulVec, dotProduct]
      let emb : TC.Dat k → MidCfg P k κ := fun i' => ((u, h, z), (c, i', h'), e)
      have hemb : Function.Injective emb := fun _ _ hab => congrArg (fun ω => ω.2.1.2.1) hab
      calc ∑ ω : MidCfg P k κ, midCenterOp P k κ M_R 1 ((u, h, z), (c, i, h'), e) ω * y ω
          = ∑ ω ∈ Finset.univ.image emb,
              midCenterOp P k κ M_R 1 ((u, h, z), (c, i, h'), e) ω * y ω := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun ω _ hω => ?_
            obtain ⟨⟨u', h'', z'⟩, ⟨c', i', h'''⟩, e'⟩ := ω
            by_cases hc : (h, z) = (h'', z') ∧ c = c' ∧ h' = h''' ∧ e = e' ∧ u = u'
            · rcases hc with ⟨hhz, rfl, rfl, rfl, rfl⟩
              have hh1 : h = h'' := congrArg Prod.fst hhz
              have hz1 : z = z' := congrArg Prod.snd hhz
              subst hh1 hz1
              exact absurd (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩) hω
            · have h0 : midCenterOp P k κ M_R 1 ((u, h, z), (c, i, h'), e)
                  ((u', h'', z'), (c', i', h'''), e') = 0 := by
                simp only [midCenterOp, Matrix.of_apply]
                split_ifs with h1
                · have hu : u ≠ u' := fun hu' => hc ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, hu'⟩
                  simp [hu]
                · rfl
              simp [h0]
        _ = ∑ i' : TC.Dat k,
              midCenterOp P k κ M_R 1 ((u, h, z), (c, i, h'), e) (emb i') * y (emb i') :=
            Finset.sum_image fun _ _ _ _ hab => hemb hab
        _ = _ := by
            rw [Matrix.mulVec, dotProduct]
            exact Finset.sum_congr rfl fun i' _ => by simp [emb, midCenterOp]
    let eR : (((TC.Dat k × Fin 2 × P.Junk) × (Fin 2 × Fin 2) × LowEnv P k κ) × TC.Dat k) ≃
        MidCfg P k κ :=
      { toFun := fun ⟨⟨uhz, ⟨c, h'⟩, e⟩, i⟩ => ⟨uhz, ⟨c, i, h'⟩, e⟩
        invFun := fun ⟨uhz, ⟨c, i, h'⟩, e⟩ => ⟨⟨uhz, ⟨c, h'⟩, e⟩, i⟩
        left_inv := fun ⟨⟨_, ⟨_, _⟩, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _, _⟩, _⟩ => rfl }
    rw [← Equiv.sum_comp eR (fun ω' => ‖(midCenterOp P k κ M_R 1 *ᵥ y) ω'‖ ^ 2),
      ← Equiv.sum_comp eR (fun ω' => ‖y ω'‖ ^ 2)]
    rw [Fintype.sum_prod_type (f := fun q => ‖(midCenterOp P k κ M_R 1 *ᵥ y) (eR q)‖ ^ 2),
      Fintype.sum_prod_type (f := fun q => ‖y (eR q)‖ ^ 2)]
    refine Finset.sum_le_sum fun p _ => ?_
    obtain ⟨⟨u, h, z⟩, ⟨c, h'⟩, e⟩ := p
    calc ∑ i : TC.Dat k, ‖(midCenterOp P k κ M_R 1 *ᵥ y) ((u, h, z), (c, i, h'), e)‖ ^ 2
        = ∑ i : TC.Dat k, ‖(M_R *ᵥ fun i' => y ((u, h, z), (c, i', h'), e)) i‖ ^ 2 := by
          simp_rw [hact]
      _ ≤ ∑ i : TC.Dat k, ‖y ((u, h, z), (c, i, h'), e)‖ ^ 2 := hbound_vec hR _
  have hI_le : ∀ y : MidCfg P k κ → ℂ,
      ∑ ω' : MidCfg P k κ, ‖(midCenterOp P k κ 1 M_I *ᵥ y) ω'‖ ^ 2 ≤
        ∑ ω' : MidCfg P k κ, ‖y ω'‖ ^ 2 := by
    intro y
    have hact : ∀ u h z c i h' e,
        (midCenterOp P k κ 1 M_I *ᵥ y) ((u, h, z), (c, i, h'), e) =
          (M_I *ᵥ fun u' => y ((u', h, z), (c, i, h'), e)) u := by
      intro u h z c i h' e
      rw [Matrix.mulVec, dotProduct]
      let emb : TC.Dat k → MidCfg P k κ := fun u' => ((u', h, z), (c, i, h'), e)
      have hemb : Function.Injective emb := fun _ _ hab => congrArg (fun ω => ω.1.1) hab
      calc ∑ ω : MidCfg P k κ, midCenterOp P k κ 1 M_I ((u, h, z), (c, i, h'), e) ω * y ω
          = ∑ ω ∈ Finset.univ.image emb,
              midCenterOp P k κ 1 M_I ((u, h, z), (c, i, h'), e) ω * y ω := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun ω _ hω => ?_
            obtain ⟨⟨u', h'', z'⟩, ⟨c', i', h'''⟩, e'⟩ := ω
            by_cases hc : (h, z) = (h'', z') ∧ c = c' ∧ h' = h''' ∧ e = e' ∧ i = i'
            · rcases hc with ⟨hhz, rfl, rfl, rfl, rfl⟩
              have hh1 : h = h'' := congrArg Prod.fst hhz
              have hz1 : z = z' := congrArg Prod.snd hhz
              subst hh1 hz1
              exact absurd (Finset.mem_image.mpr ⟨u', Finset.mem_univ _, rfl⟩) hω
            · have h0 : midCenterOp P k κ 1 M_I ((u, h, z), (c, i, h'), e)
                  ((u', h'', z'), (c', i', h'''), e') = 0 := by
                simp only [midCenterOp, Matrix.of_apply]
                split_ifs with h1
                · have hi : i ≠ i' := fun hi' => hc ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, hi'⟩
                  simp [hi]
                · rfl
              simp [h0]
        _ = ∑ u' : TC.Dat k,
              midCenterOp P k κ 1 M_I ((u, h, z), (c, i, h'), e) (emb u') * y (emb u') :=
            Finset.sum_image fun _ _ _ _ hab => hemb hab
        _ = _ := by
            rw [Matrix.mulVec, dotProduct]
            exact Finset.sum_congr rfl fun u' _ => by simp [emb, midCenterOp]
    let eI : (((Fin 2 × P.Junk) × (LC.Ref k × LowEnv P k κ)) × TC.Dat k) ≃ MidCfg P k κ :=
      { toFun := fun ⟨⟨hz, re⟩, u⟩ => ⟨⟨u, hz⟩, re⟩
        invFun := fun ⟨⟨u, hz⟩, re⟩ => ⟨⟨hz, re⟩, u⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [← Equiv.sum_comp eI (fun ω' => ‖(midCenterOp P k κ 1 M_I *ᵥ y) ω'‖ ^ 2),
      ← Equiv.sum_comp eI (fun ω' => ‖y ω'‖ ^ 2)]
    rw [Fintype.sum_prod_type (f := fun q => ‖(midCenterOp P k κ 1 M_I *ᵥ y) (eI q)‖ ^ 2),
      Fintype.sum_prod_type (f := fun q => ‖y (eI q)‖ ^ 2)]
    refine Finset.sum_le_sum fun p _ => ?_
    obtain ⟨⟨h, z⟩, ⟨c, i, h'⟩, e⟩ := p
    calc ∑ u : TC.Dat k, ‖(midCenterOp P k κ 1 M_I *ᵥ y) ((u, h, z), (c, i, h'), e)‖ ^ 2
        = ∑ u : TC.Dat k, ‖(M_I *ᵥ fun u' => y ((u', h, z), (c, i, h'), e)) u‖ ^ 2 := by
          simp_rw [hact]
      _ ≤ ∑ u : TC.Dat k, ‖y ((u, h, z), (c, i, h'), e)‖ ^ 2 := hbound_vec hI _
  rw [hfac, ← Matrix.mulVec_mulVec]
  exact (hR_le _).trans (hI_le x)

end OpNorm

end Contractions

end

end Indefinite.LApp
