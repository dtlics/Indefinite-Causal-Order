import Indefinite.LAppRetained
import Indefinite.LAppWeightsDef
import Indefinite.LAppExceptional

/-!
# Low-range mean bound `[L21]` (`LAppMeanLow`)

Tier C module `LAppMeanLow` (row `LAppMeanLow` of Tier C outline Part 5.7, Lemma 9 chain).
Consumers (`LAppLemma9`) import this file (together with `LAppNormLow`, `LAppDerivLow` and
`TCInterfaces`).

**Paper.**  Appendix D (`sections/weights.tex`), subsection `app:derivlow` (lines 215–225), and
Appendix F (`sections/unequal.tex`, lines 80–94):
* Starting from the retained weight `eq:retained` (`LAppRetained.retained`):
  `c₃ π_x ≤ 𝔼 ∑_{s < t} ⟨Q_s B_t E_{st}⟩_{ψ_π}`, center both fresh halves to form
  `M = ∑_{s < t} (Φ_{F O_s} - N⁻¹ I) B_t (E_{st} - av_{O_t} E_{st})` (restricted to path `0` and
  control `orderCtrl π`, i.e. acting on `ψ_π`; matching `TCInterfaces.LowTest2.Mtest`).
* The three correction terms from expanding `(Q_s - N⁻¹ Π^C_s) B_t (E_{st} - av_{O_t} E_{st})` are
  all nonnegative and bounded using `∑_t B_t ⪯ (2 y / λ) I`, `∑_{s < t} E_{st} ⪯ (2 / λ) I`,
  `∑_{s < t} av_{O_t} E_{st} ⪯ (2 / λ) I`, `av_{O_t} E_{st} ⪯ ((1 + λ)² / N) I`
  (`LAppWeightsDef`), and `∑_s ‖Q_s ψ_π‖² ≤ 66 ‖ψ_π‖² + 2 n⁴ (1/2)^{32 n + 1}`
  (`LAppOrderedMass.sum_normSq_braFO_le`, from `PortBound` and `LAppExceptional` `[L8]`):
  * Term 1 (`N⁻¹ ∑_{s < t} ⟨Π^C_s B_t E_{st}⟩_{ψ_π}`) and Term 3
    (`N⁻¹ ∑_{s < t} ⟨Π^C_s B_t (av_{O_t} E_{st})⟩_{ψ_π}`) are each `≤ 4 y / (λ² N) · ‖ψ_π‖²`;
  * Term 2 (`∑_{s < t} ⟨Q_s B_t (av_{O_t} E_{st})⟩_{ψ_π}`) is
    `≤ (8 y / (λ N)) · (66 ‖ψ_π‖² + 2 n⁴ (1/2)^{32 n + 1})`, and hence `≤ 1064 y / (λ N) · π_x`
    by `sum_normSq_braFO_le_pi`.
* Since `y = outLen LP π ≤ α n / 2` and `N = n²`, `1080 y / (λ² N) ≤ 540 / (λ² n) ≤ c₄` for
  `n ≥ nMean cs`, giving `c₄ π_x ≤ 𝔼 Re ⟨ψ_π | Mlow | ψ_π⟩ = 𝔼 Re ⟨w_π | MlowOut | w_π⟩` with
  `c₄ = c₃ / 2`.

**Plan.**  Tier C outline Part 5.7 (row `LAppMeanLow`: imports `LAppRetained`,
`LAppWeightsDef`, `LAppExceptional`; consumer `LAppLemma9`), R5, R21;
lower-bound appendix outline §1.B `[L21]`, §1.F (constants order), §2.B `[L21]`, and §5.3 entry
`LAppMeanLow` (`Mlow`, `corrections_le`, `mean_ge`).

## Contents

* **Constants and threshold:** `c4Mean` (`= c3Ret / 2 = c2Ord / 8`), `nMean cs`, and
  `meanErr_le_c4Mean`.
* **Centered low-range test `Mlow` and bridge to `TCInterfaces.LowTest2.Mtest`:**
  * `Mlow` (on `PsiCfg`: `∑_{s < t} (Φ_{F O_s} - N⁻¹ I) B_t (E_{st} - av_{O_t} E_{st})`),
    `MlowBH` (on `Ref k × LowEnv`: matching `LAppNormLow.BH`), and `MlowOut` (on `LowOmegaOut`:
    matching `TCInterfaces.LowTest2.Mtest`);
  * `corrTerm1`, `corrTerm2`, `corrTerm3` (the three correction terms on `PsiCfg`);
  * `Mlow_eq_Qs_sub`, `Mlow_eq_pauli_sum` (via `LCPauli.bell_sub_eq_pauli_sum`),
    `inner_wLow_MlowOut_eq_psi_Mlow`, `re_inner_Mlow_eq`.
* **Correction bounds (`[L21]`(2)–(3)):**
  * `tagCProj_commute_Bt`, `tagCProj_mul_avOut_Est`, `avOut_Est_posSemidef`;
  * `corrTerm1_nonneg`, `corrTerm1_le`, `corrTerm2_nonneg`, `corrTerm2_le_sum_braFO`,
    `corrTerm3_nonneg`, `corrTerm3_le`;
  * **`corrections_le`** (matching the plan bound `536 y (π_x + ε) / (λ² N) + (16 / λ) n⁴ (1/2)^{32n+1}`)
    and `corrections_le_pi` (`≤ 1080 y / (λ² N) · π_x`).
* **Main theorems (`[L21]`(4)):**
  * `mean_ge_of_retained`;
  * **`mean_ge`** (on `PsiCfg`, returning the exact witness `(π, D_op, E_op)` of
    `LAppRetained.retained`);
  * `mean_ge_out` (same witness, stated on `LowOmegaOut` with `wLow` and `MlowOut`, directly
    matching `TCInterfaces.LowTest2.mean` in `LAppLemma9`);
  * `mean_ge_of_errLE`, `mean_ge_out_of_errLE` (wrappers from `P.ErrLE ε`, R21).

## Conventions

* `Mlow` acts on `PsiCfg` (path `0` and control `orderCtrl π` already selected, matching
  `LAppRetained.retained` and `TCInterfaces.lowGen`, which includes `Π^C_π Π_0`).  Thus
  `inner_wLow_MlowOut_eq_psi_Mlow` is an exact equality with no wrong-control sector to drop.
* `MlowBH` is defined identically to `LAppNormLow.BH` without importing `LAppNormLow`; in
  `LAppLemma9`, `T.Mtest ϕ = MlowOut ...` holds by `simp [LowTest2.Mtest, LowTest2.Bcoeff, BHt,
  BHtSet, MlowOut, MlowBH, TC.lowGen]`.
* `Matrix.Norms.L2Operator` is opened only in the sections that mention operator norms `‖D₀‖`,
  `‖E₀‖`; `mean_ge_of_retained` states continuity entrywise (`∀ i j, Continuous …`) to avoid any
  topology mismatch between `Pi.topologicalSpace` and `Matrix.Norms.L2Operator`.
* Notice `corrTerm2` is bounded directly via `LAppOrderedMass.sum_normSq_braFO_le` and
  `sum_normSq_braFO_le_pi` (which already supply the `PortBound` + `[L8]` tail).

## Proof routes

* `Mlow_eq_Qs_sub`: for `s ∈ slotSet P (!π)` and `t ∈ slotSet P π` with `s < t`, absorb
  `tagCProj s` into `Est s t - avAt (Oreg t) (Est s t)` via `tagCProj_mul_Est` and
  `tagCProj_mul_avOut_Est`, commute `tagCProj s` past `Bt t` (`tagCProj_commute_Bt`), and rewrite
  `tagCProj s * bellAt .out (Oreg s) = Qs s`.
* `Mlow_eq_pauli_sum`: start from `Mlow_eq_Qs_sub`, prove entrywise that
  `tagCProj s * (bellAt .out (Oreg s) - (4^k)⁻¹ • 1) = (4^k)⁻¹ • ∑_{H ≠ 0} op1 .out (pauli H) *
  (tagCProj s * op1 (Oreg s) (pauli H)ᵀ)` using `LCPauli.bell_sub_eq_pauli_sum`, re-absorb
  `tagCProj s` into `Est - avAt`, swap sums (`Finset.sum_comm` / `filter`), and lift the `RefEnv`
  product via `TC.Regs.cfg_op1_of_ne_out`, `Bt_eq_one_kron`, `Est_eq_one_kron`, and
  `avOut_Est_eq_one_kron`.
* `inner_wLow_MlowOut_eq_psi_Mlow`: expand `star w ⬝ᵥ (MlowOut *ᵥ w)` over `H`, then collapse
  the output coordinate using `S.coreOp_apply_lvl_lvl` and `Matrix.single_apply` to match
  `restrictPath0Control`, and rewrite with `Mlow_eq_pauli_sum`.
* `corrTerm1_nonneg` / `corrTerm1_le` (and identically `corrTerm3_*`): simplify
  `tagCProj s * Bt t * X = Bt t * X` via `tagCProj_commute_Bt` and `tagCProj_mul_Est` (resp.
  `tagCProj_mul_avOut_Est`).  For a PSD commuting pair `(B, X)` (factor `B = S * S` via
  `Matrix.PosSemidef.sqrt`, which commutes with `X` by spectral theorem / `cfc`),
  `⟨v | B X | v⟩ = ⟨S v | X | S v⟩`; this gives nonnegativity and transfers `∑_{s < t} X ≤ c₁ • 1`
  (`sum_Est_le` / `sum_avOut_Est_le`) to `c₁ ⟨v | B | v⟩`, then sum over `t` with `sum_Bt_le`.
* `corrTerm2_nonneg` / `corrTerm2_le_sum_braFO`: use `Qs_isHermitian`, `Qs_mul_self`,
  `Qs_commute_Bt`, `Qs_commute_avOut_Est` to write
  `⟨v | Qs s * Bt t * av | v⟩ = ⟨Qs s *ᵥ v | Bt t * av | Qs s *ᵥ v⟩`.  Apply the same `S = √Bt`
  argument with `avOut_Est_le` to bound by `((1 + lam)² / 4^k) ⟨Qs s *ᵥ v | Bt t | Qs s *ᵥ v⟩`,
  drop `if s < t` by PSD-ness of `Bt t`, sum over `t` via `sum_Bt_le`, and rewrite
  `⟨Qs s *ᵥ v | Qs s *ᵥ v⟩ = ∑ ω', ‖(braFO s *ᵥ v) ω'‖ ^ 2` via `braFO_conjTranspose_mul_braFO`.
* `corrections_le` / `corrections_le_pi`: combine `corrTerm1_le`, `corrTerm2_le_sum_braFO`,
  `corrTerm3_le` with `one_add_outTheta_div_le`, `one_add_lam_div_le`, `one_add_lam_sq_le`,
  `sum_normSq_braFO_le` (resp. `sum_normSq_braFO_le_pi`), `ord_path0_mass_le`, and `1/lam ≤ 1/lam²`.
* `mean_ge_of_retained`: combine `hret`, `re_inner_Mlow_eq`, `corrections_le_pi`, and
  `meanErr_le_c4Mean`, integrating via `MeasureTheory.integral_mono` (continuity from
  `continuous_ψ`, `hD_cont`, `hE_cont`, and `LC.integrable_compact_of_continuous`).
* `mean_ge`: obtain `(π, D_op, E_op)` from `LAppRetained.retained`, verify `‖D_op θ‖ ≤ 1`,
  `‖E_op θ‖ ≤ 1`, entrywise continuity (`TC.continuous_defect`, `continuous_const`), and
  `ε ≤ c0Ord * LP.score ≤ LP.pi (if π then LP.β else LP.c)` (via `c0Ord_le_one`,
  `score_le_min_pi`, `LP.score_pos`), then call `mean_ge_of_retained`.

Private helpers go in the namespace `Indefinite.LApp.LAppMeanLowAux`.
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Explicit constants and dimension threshold for `[L21]` -/

section Constants

/-- Absolute constant `c₄ = c₃ / 2` (`= c₂ / 8`) of `[L21]` (Lemma 9 mean lower bound). -/
def c4Mean : ℝ := c3Ret / 2

theorem c4Mean_eq : c4Mean = c3Ret / 2 := rfl

theorem c4Mean_pos : (0 : ℝ) < c4Mean :=
  half_pos c3Ret_pos

/-- Explicit dimension threshold `n₀(δ, γ, λ)` for `[L21]`: satisfies `nRet cs ≤ nMean cs` and
`1080 * outLen LP π / (cs.lam² * 4^k) ≤ c4Mean` for all `2^k ≥ nMean cs`. -/
def nMean (cs : TC.LowConsts) : ℕ :=
  max (nRet cs) ⌈540 / (c4Mean * cs.lam ^ 2)⌉₊

theorem nRet_le_nMean (cs : TC.LowConsts) : nRet cs ≤ nMean cs :=
  le_max_left _ _

theorem nOrd_le_nMean (cs : TC.LowConsts) : nOrd cs ≤ nMean cs :=
  (nOrd_le_nRet cs).trans (nRet_le_nMean cs)

/-- For `nMean cs ≤ 2^k`, the combined relative correction error is at most `c4Mean`. -/
theorem meanErr_le_c4Mean {cs : TC.LowConsts} {k : ℕ} (LP : TC.LowParams cs k)
    (hn : nMean cs ≤ 2 ^ k) (π : Bool) :
    1080 * outLen LP π / (cs.lam ^ 2 * (4 : ℝ) ^ k) ≤ c4Mean := by
  have hy_le : outLen LP π ≤ (2 : ℝ) ^ k / 2 := by
    have h1 : outLen LP π ≤ LP.c := by
      cases π <;> simp [outLen, LP.β_le_c]
    have h2 : LP.c ≤ (2 : ℝ) ^ k / 2 := by
      have hc := LP.c_le
      have hα := cs.α_le_one
      have hn0 : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      nlinarith
    exact h1.trans h2
  have hn_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlam2_pos : (0 : ℝ) < cs.lam ^ 2 := pow_pos cs.lam_pos 2
  have hc4_pos : (0 : ℝ) < c4Mean := c4Mean_pos
  have hceil : 540 / (c4Mean * cs.lam ^ 2) ≤ (2 : ℝ) ^ k :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right (nRet cs) _).trans hn)
  have hstep1 : 1080 * outLen LP π / (cs.lam ^ 2 * (4 : ℝ) ^ k) ≤
      540 / (cs.lam ^ 2 * (2 : ℝ) ^ k) := by
    rw [← two_pow_sq_eq_four_pow_ord k]
    have hnum : 1080 * outLen LP π ≤ 540 * (2 : ℝ) ^ k := by linarith
    calc 1080 * outLen LP π / (cs.lam ^ 2 * ((2 : ℝ) ^ k) ^ 2)
        ≤ (540 * (2 : ℝ) ^ k) / (cs.lam ^ 2 * ((2 : ℝ) ^ k) ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 540 / (cs.lam ^ 2 * (2 : ℝ) ^ k) := by
          field_simp [hn_pos.ne', hlam2_pos.ne']
  have hstep2 : 540 / (cs.lam ^ 2 * (2 : ℝ) ^ k) ≤ c4Mean := by
    rw [div_le_iff₀ (mul_pos hlam2_pos hn_pos)]
    rw [div_le_iff₀ (mul_pos hc4_pos hlam2_pos)] at hceil
    linarith
  exact hstep1.trans hstep2

end Constants

/-! ### Centered low-range test `Mlow`, bridge to `LowTest2.Mtest`, and correction terms -/

section Defs

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

variable (k κ) in
/-- **Plan `Mlow`** (`[L21]`, `weights.tex` line 355): the centered low-range test on `PsiCfg`
(where path `0` and control `orderCtrl π` are already selected):
`∑_{s ∈ slotSet P (!π), t ∈ slotSet P π, s < t} (Φ_{F O_s} - N⁻¹ I) B_t (E_{st} - av_{O_t} E_{st})`. -/
def Mlow (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) : CMatrix (PsiCfg P k κ) :=
  ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
    if s < t then
      ((psiRegs P k κ).bellAt .out (Oreg s) - (4 ^ k : ℂ)⁻¹ • (1 : CMatrix (PsiCfg P k κ))) *
        Bt P k κ π θ D₀ t *
        (Est P k κ π lam E₀ s t - (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t))
    else 0

variable (k κ) in
/-- The `Ref k × LowEnv` coefficient `B_H` appearing in the Pauli expansion of `Mlow` (matching
`LAppNormLow.BH` identically). -/
def MlowBH (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k) :
    CMatrix (LC.Ref k × LowEnv P k κ) :=
  ∑ t : Fin P.L,
    if t ∈ slotSet P π then
      (4 ^ k : ℂ)⁻¹ • ∑ s ∈ (slotSet P (!π)).filter (· < t),
        (refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H)ᵀ *
          BtEnv P k κ π θ D₀ t *
          (EstEnv P k κ π lam E₀ s t -
            (refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t))
    else 0

/-- Output-space form of `Mlow` on `LowOmegaOut`, matching `TCInterfaces.LowTest2.Mtest`
(with `K_H = TC.lowGen S π H` and `Bcoeff H = MlowBH ... H.1`). -/
def MlowOut (S : TC.Sectors k D) (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) :
    CMatrix (LowOmegaOut P k κ) :=
  ∑ H : {H : LC.PIdx k // H ≠ 0},
    LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ)
      (((Matrix.single (LC.orderCtrl π) (LC.orderCtrl π) 1 : CMatrix (Fin 2)) ⊗ₖ
          S.coreOp (Matrix.single .zero .zero 1) 1 (LC.pauli H.1)) ⊗ₖ
        (1 : CMatrix (LC.Ref k))) *
      LC.lift P (MlowBH P k κ π θ lam D₀ E₀ H.1)

/-- First correction term of `[L21]`: `N⁻¹ ∑_{s < t} Re ⟨v | Π^C_s B_t E_{st} | v⟩`. -/
def corrTerm1 (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) (v : PsiCfg P k κ → ℂ) : ℝ :=
  (4 ^ k : ℝ)⁻¹ * ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
    if s < t then
      (star v ⬝ᵥ ((tagCProj P k κ s * Bt P k κ π θ D₀ t * Est P k κ π lam E₀ s t) *ᵥ v)).re
    else 0

/-- Second correction term of `[L21]`: `∑_{s < t} Re ⟨v | Q_s B_t (av_{O_t} E_{st}) | v⟩`. -/
def corrTerm2 (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) (v : PsiCfg P k κ → ℂ) : ℝ :=
  ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
    if s < t then
      (star v ⬝ᵥ ((Qs P k κ s * Bt P k κ π θ D₀ t *
        (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) *ᵥ v)).re
    else 0

/-- Third correction term of `[L21]`: `N⁻¹ ∑_{s < t} Re ⟨v | Π^C_s B_t (av_{O_t} E_{st}) | v⟩`. -/
def corrTerm3 (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) (v : PsiCfg P k κ → ℂ) : ℝ :=
  (4 ^ k : ℝ)⁻¹ * ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
    if s < t then
      (star v ⬝ᵥ ((tagCProj P k κ s * Bt P k κ π θ D₀ t *
        (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) *ᵥ v)).re
    else 0

/-- `tagCProj s` commutes with `Bt t` (they act on disjoint tags/registers). -/
theorem tagCProj_commute_Bt (π : Bool) (θ : ℝ) (D₀ : CMatrix (TC.Dat k)) (s t : Fin P.L) :
    Commute (tagCProj P k κ s) (Bt P k κ π θ D₀ t) :=
  weightB_commute_tag (psiRegs P k κ) (slotSet P π) (psiTagProjData P k κ)
    (fun j => (tagPProj_commute_tagCProj P j s).symm)
    (fun a A => tagCProj_commute_op1 P s a A) θ D₀ t

/-- `tagCProj s` is absorbed on the left by `av_{O_t} E_{st}`. -/
theorem tagCProj_mul_avOut_Est (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (s t : Fin P.L) :
    tagCProj P k κ s * (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t) =
      (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t) := by
  rw [avOut_Est, Matrix.mul_smul]
  simp only [← Matrix.mul_assoc, tagCProj_mul_self]

/-- `av_{O_t} E_{st}` is positive semidefinite for `0 ≤ lam`. -/
theorem avOut_Est_posSemidef (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (E₀ : CMatrix (TC.Dat k))
    (s t : Fin P.L) :
    ((psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)).PosSemidef :=
  (psiRegs P k κ).avAt_posSemidef (Oreg t) (Est_posSemidef P π hlam E₀ s t)

namespace LAppMeanLowAux

/-- Entrywise formula for `(psiRegs P k κ).op1 .out A`. -/
private theorem psiRegs_op1_out_apply {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] (A : CMatrix (TC.Dat k))
    (ω₁ ω₂ : PsiCfg P k κ) :
    (psiRegs P k κ).op1 .out A ω₁ ω₂ =
      if ω₁.1.1.2 = ω₂.1.1.2 ∧ ω₁.1.2 = ω₂.1.2 ∧ ω₁.2 = ω₂.2 then
        A ω₁.1.1.1 ω₂.1.1.1
      else 0 := by
  rcases ω₁ with ⟨⟨⟨d₁, h₁⟩, z₁⟩, q₁⟩
  rcases ω₂ with ⟨⟨⟨d₂, h₂⟩, z₂⟩, q₂⟩
  have hlaw := (psiRegs P k κ).lawful .out
  rw [TC.Regs.op1, TC.Lens.op_apply]
  have hget : ∀ (d : TC.Dat k) (h : Fin 2) (z : P.Junk) (q : LC.Ref k × LowEnv P k κ),
      ((psiRegs P k κ).lens .out).get (((d, h), z), q) = some d := fun _ _ _ _ => rfl
  have hset : ∀ (d d' : TC.Dat k) (h : Fin 2) (z : P.Junk) (q : LC.Ref k × LowEnv P k κ),
      ((psiRegs P k κ).lens .out).set (((d, h), z), q) d' = (((d', h), z), q) :=
    fun _ _ _ _ _ => rfl
  by_cases hh : h₁ = h₂ ∧ z₁ = z₂ ∧ q₁ = q₂
  · rcases hh with ⟨rfl, rfl, rfl⟩
    have hlk : ((psiRegs P k κ).lens .out).link (((d₁, h₁), z₁), q₁) (((d₂, h₁), z₁), q₁) =
        some (d₁, d₂) :=
      (TC.Lens.link_eq_some_iff hlaw).mpr ⟨hget d₁ h₁ z₁ q₁, hset d₁ d₂ h₁ z₁ q₁⟩
    simp [hlk]
  · have hlk : ((psiRegs P k κ).lens .out).link (((d₁, h₁), z₁), q₁) (((d₂, h₂), z₂), q₂) =
        none := by
      cases h : ((psiRegs P k κ).lens .out).link (((d₁, h₁), z₁), q₁) (((d₂, h₂), z₂), q₂) with
      | none => rfl
      | some p =>
        exfalso; apply hh
        have hs := ((TC.Lens.link_eq_some_iff hlaw).mp h).2
        rw [hset] at hs
        have h1 := congrArg (fun ω => ω.1.1.2) hs
        have h2 := congrArg (fun ω => ω.1.2) hs
        have h3 := congrArg (fun ω => ω.2) hs
        exact ⟨h1, h2, h3⟩
    simp [hlk, hh]

/-- `(psiRegs P k κ).op1 .out 1 = 1` since `.out` is total. -/
private theorem psiRegs_op1_out_one {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] :
    (psiRegs P k κ).op1 .out 1 = 1 := by
  ext ⟨⟨⟨d₁, h₁⟩, z₁⟩, q₁⟩ ⟨⟨⟨d₂, h₂⟩, z₂⟩, q₂⟩
  rw [psiRegs_op1_out_apply]
  by_cases hd : d₁ = d₂ <;> by_cases hh : h₁ = h₂ <;> by_cases hz : z₁ = z₂ <;>
    by_cases hq : q₁ = q₂ <;> simp [Matrix.one_apply, hd, hh, hz, hq]

/-- `tagCProj s * (Φ_{F, O_s} - N⁻¹ I) = N⁻¹ ∑_{H ≠ 0} op1 .out H * op1 (Oreg s) Hᵀ * tagCProj s`. -/
private theorem tagCProj_mul_bell_sub {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] (s : Fin P.L) :
    tagCProj P k κ s *
        ((psiRegs P k κ).bellAt .out (Oreg s) - (4 ^ k : ℂ)⁻¹ • (1 : CMatrix (PsiCfg P k κ))) =
      (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        (psiRegs P k κ).op1 .out (LC.pauli H) *
          (psiRegs P k κ).op1 (Oreg s) (LC.pauli H)ᵀ *
          tagCProj P k κ s := by
  set ℛ := psiRegs P k κ
  have hne : (.out : TC.Addr P.L) ≠ Oreg s := by intro h; cases h
  have h1 : tagCProj P k κ s * (1 : CMatrix (PsiCfg P k κ)) =
      tagCProj P k κ s * ℛ.op2 .out (Oreg s) 1 := by
    rw [Matrix.mul_one, ℛ.op2_one hne, psiRegs_op1_out_one, Matrix.one_mul,
      tagCProj_mul_op1_slotOut_one]
  calc tagCProj P k κ s * (ℛ.bellAt .out (Oreg s) - (4 ^ k : ℂ)⁻¹ • 1)
      = tagCProj P k κ s * ℛ.bellAt .out (Oreg s) -
          (4 ^ k : ℂ)⁻¹ • (tagCProj P k κ s * 1) := by
          rw [Matrix.mul_sub, Matrix.mul_smul]
    _ = tagCProj P k κ s * ℛ.bellAt .out (Oreg s) -
          (4 ^ k : ℂ)⁻¹ • (tagCProj P k κ s * ℛ.op2 .out (Oreg s) 1) := by rw [h1]
    _ = tagCProj P k κ s * ℛ.op2 .out (Oreg s)
          (LC.bellProj (LC.Bits k) - (4 ^ k : ℂ)⁻¹ • 1) := by
          rw [TC.Regs.bellAt, ℛ.op2_sub, ℛ.op2_smul, Matrix.mul_sub, Matrix.mul_smul]
    _ = tagCProj P k κ s *
          ((4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
            ℛ.op2 .out (Oreg s) (LC.pauli H ⊗ₖ (LC.pauli H)ᵀ)) := by
          rw [LC.bell_sub_eq_pauli_sum, ℛ.op2_smul, ℛ.op2_sum]
    _ = (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          ℛ.op1 .out (LC.pauli H) * ℛ.op1 (Oreg s) (LC.pauli H)ᵀ * tagCProj P k κ s := by
          rw [Matrix.mul_smul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun H _ => ?_
          rw [← ℛ.op1_mul_op1 hne, ← Matrix.mul_assoc,
            (tagCProj_commute_op1 P s .out (LC.pauli H)).eq,
            Matrix.mul_assoc, (tagCProj_commute_op1 P s (Oreg s) (LC.pauli H)ᵀ).eq,
            ← Matrix.mul_assoc]

/-- Commuting positive semidefinite matrices have a positive semidefinite product. -/
private theorem posSemidef_mul_of_commute {α : Type*} [Fintype α] [DecidableEq α]
    {A B : CMatrix α} (hA : A.PosSemidef) (hB : B.PosSemidef) (hc : Commute A B) :
    (A * B).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (Commute.mul_nonneg hA.nonneg hB.nonneg hc)

/-- Real quadratic form of a positive semidefinite matrix is nonnegative. -/
private theorem re_quad_nonneg {α : Type*} [Fintype α] {A : CMatrix α} (hA : A.PosSemidef)
    (v : α → ℂ) : 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re :=
  (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v)).1

/-- Monotonicity of the real quadratic form under the Loewner order. -/
private theorem re_quad_mono {α : Type*} [Fintype α] [DecidableEq α] {A B : CMatrix α}
    (h : A ≤ B) (v : α → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).re ≤ (star v ⬝ᵥ (B *ᵥ v)).re := by
  have hnn := re_quad_nonneg (Matrix.le_iff.mp h) v
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hnn
  linarith

/-- Multiplying a Loewner inequality on the left by a commuting PSD matrix preserves it. -/
private theorem re_quad_mul_le_of_commute {α : Type*} [Fintype α] [DecidableEq α]
    {B X Y : CMatrix α} (hB : B.PosSemidef) (hXY : X ≤ Y)
    (hcX : Commute B X) (hcY : Commute B Y) (v : α → ℂ) :
    (star v ⬝ᵥ ((B * X) *ᵥ v)).re ≤ (star v ⬝ᵥ ((B * Y) *ᵥ v)).re := by
  have hsub : B * Y - B * X = B * (Y - X) := (Matrix.mul_sub B Y X).symm
  have hle : B * X ≤ B * Y := by
    rw [Matrix.le_iff, hsub]
    exact posSemidef_mul_of_commute hB (Matrix.le_iff.mp hXY) (hcY.sub_right hcX)
  exact re_quad_mono hle v

/-- `⟨v | v⟩.re = ∑ ω, ‖v ω‖²`. -/
private theorem re_dotProduct_star_self {α : Type*} [Fintype α] (v : α → ℂ) :
    (star v ⬝ᵥ v).re = ∑ ω : α, ‖v ω‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

/-- Entrywise continuity of `θ ↦ ((psiRegs P k κ).op1 a (M θ)) i j` from entrywise continuity
of `M`. -/
private theorem continuous_op1_entry {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] {Θ : Type*} [TopologicalSpace Θ]
    (a : TC.Addr P.L) (M : Θ → CMatrix (TC.Dat k))
    (hM : ∀ u v, Continuous fun θ => M θ u v) (i j : PsiCfg P k κ) :
    Continuous fun θ => (psiRegs P k κ).op1 a (M θ) i j := by
  simp only [TC.Regs.op1, TC.Lens.op_apply]
  cases ((psiRegs P k κ).lens a).link i j with
  | none => exact continuous_const
  | some p => exact hM p.1 p.2

/-- Entrywise continuity of matrix product from entrywise continuity of both factors. -/
private theorem continuous_mul_entry {α : Type*} [Fintype α] {Θ : Type*} [TopologicalSpace Θ]
    (A B : Θ → CMatrix α)
    (hA : ∀ i j, Continuous fun θ => A θ i j)
    (hB : ∀ i j, Continuous fun θ => B θ i j) (i j : α) :
    Continuous fun θ => (A θ * B θ) i j := by
  simp only [Matrix.mul_apply]
  exact continuous_finsetSum _ fun m _ => (hA i m).mul (hB m j)

/-- Entrywise continuity of `Bt` from entrywise continuity of `D_op`. -/
private theorem continuous_Bt_entry {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] {Θ : Type*} [TopologicalSpace Θ]
    (π : Bool) (θ₀ : ℝ) (D_op : Θ → CMatrix (TC.Dat k))
    (hD : ∀ u v, Continuous fun θ => D_op θ u v) (t : Fin P.L) (i j : PsiCfg P k κ) :
    Continuous fun θ => Bt P k κ π θ₀ (D_op θ) t i j := by
  have hDh : ∀ u v, Continuous fun θ => (D_op θ)ᴴ u v := fun u v =>
    continuous_star.comp (hD v u)
  have h1 : ∀ a b, Continuous fun θ => (psiRegs P k κ).op1 .ref (D_op θ)ᴴ a b :=
    continuous_op1_entry P .ref (fun θ => (D_op θ)ᴴ) hDh
  have h2 : ∀ a b, Continuous fun θ => (psiRegs P k κ).op1 .ref (D_op θ) a b :=
    continuous_op1_entry P .ref D_op hD
  have hstep : ∀ θ, Bt P k κ π θ₀ (D_op θ) t i j =
      ∑ m₁, (∑ m₂, (∑ m₃, (∑ m₄,
        (psiRegs P k κ).op1 .ref (D_op θ)ᴴ i m₄ *
          Kt P k κ π θ₀ t m₄ m₃) *
          Lt P k κ t m₃ m₂) *
          Kt P k κ π θ₀ t m₂ m₁) *
          (psiRegs P k κ).op1 .ref (D_op θ) m₁ j := fun θ => by
    rw [Bt, weightB, (psiRegs P k κ).op1_conjTranspose]
    rfl
  simp_rw [hstep]
  exact continuous_finsetSum _ fun m₁ _ =>
    (continuous_finsetSum _ fun m₂ _ =>
      (continuous_finsetSum _ fun m₃ _ =>
        (continuous_finsetSum _ fun m₄ _ =>
          (h1 i m₄).mul continuous_const).mul continuous_const).mul continuous_const).mul (h2 m₁ j)

/-- Entrywise continuity of `Est` from entrywise continuity of `E_op`. -/
private theorem continuous_Est_entry {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] {Θ : Type*} [TopologicalSpace Θ]
    (π : Bool) (lam : ℝ) (E_op : Θ → CMatrix (TC.Dat k))
    (hE : ∀ u v, Continuous fun θ => E_op θ u v) (s t : Fin P.L) (i j : PsiCfg P k κ) :
    Continuous fun θ => Est P k κ π lam (E_op θ) s t i j := by
  have hEh : ∀ u v, Continuous fun θ => (E_op θ)ᴴ u v := fun u v =>
    continuous_star.comp (hE v u)
  have h1 : ∀ a b, Continuous fun θ => (psiRegs P k κ).op1 (Oreg t) (E_op θ)ᴴ a b :=
    continuous_op1_entry P (Oreg t) (fun θ => (E_op θ)ᴴ) hEh
  have h2 : ∀ a b, Continuous fun θ => (psiRegs P k κ).op1 (Oreg t) (E_op θ) a b :=
    continuous_op1_entry P (Oreg t) E_op hE
  have hstep : ∀ θ, Est P k κ π lam (E_op θ) s t i j =
      ∑ m₁, (∑ m₂, (∑ m₃, (∑ m₄,
        (psiRegs P k κ).op1 (Oreg t) (E_op θ)ᴴ i m₄ *
          Rs P k κ π lam s m₄ m₃) *
          Pst P k κ s t m₃ m₂) *
          Rs P k κ π lam s m₂ m₁) *
          (psiRegs P k κ).op1 (Oreg t) (E_op θ) m₁ j := fun θ => by
    rw [Est, weightEAt, (psiRegs P k κ).op1_conjTranspose]
    rfl
  simp_rw [hstep]
  exact continuous_finsetSum _ fun m₁ _ =>
    (continuous_finsetSum _ fun m₂ _ =>
      (continuous_finsetSum _ fun m₃ _ =>
        (continuous_finsetSum _ fun m₄ _ =>
          (h1 i m₄).mul continuous_const).mul continuous_const).mul continuous_const).mul (h2 m₁ j)

/-- Entrywise continuity of `avAt (Oreg t) (Est ...)` from entrywise continuity of `E_op`. -/
private theorem continuous_avOut_Est_entry {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] {Θ : Type*} [TopologicalSpace Θ]
    (π : Bool) (lam : ℝ) (E_op : Θ → CMatrix (TC.Dat k))
    (hE : ∀ u v, Continuous fun θ => E_op θ u v) (s t : Fin P.L) (i j : PsiCfg P k κ) :
    Continuous fun θ =>
      (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam (E_op θ) s t) i j := by
  have hEE : ∀ u v, Continuous fun θ => (E_op θ * (E_op θ)ᴴ)ᵀ u v := fun u v =>
    continuous_mul_entry E_op (fun θ => (E_op θ)ᴴ) hE
      (fun a b => continuous_star.comp (hE b a)) v u
  have hop : ∀ a b, Continuous fun θ => (psiRegs P k κ).op1 (Ireg s) (E_op θ * (E_op θ)ᴴ)ᵀ a b :=
    continuous_op1_entry P (Ireg s) (fun θ => (E_op θ * (E_op θ)ᴴ)ᵀ) hEE
  have hstep : ∀ θ, (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam (E_op θ) s t) i j =
      (4 ^ k : ℂ)⁻¹ *
        ∑ m₁, (∑ m₂, (tagCProj P k κ s * tagPProj P k κ t * Rs P k κ π lam s) i m₂ *
          (psiRegs P k κ).op1 (Ireg s) (E_op θ * (E_op θ)ᴴ)ᵀ m₂ m₁) *
          Rs P k κ π lam s m₁ j := fun θ => by
    rw [avOut_Est, Matrix.smul_apply, smul_eq_mul]
    rfl
  simp_rw [hstep]
  exact continuous_const.mul
    (continuous_finsetSum _ fun m₁ _ =>
      (continuous_finsetSum _ fun m₂ _ =>
        continuous_const.mul (hop m₂ m₁)).mul continuous_const)

/-- Continuity of `θ ↦ (star (v θ) ⬝ᵥ (M θ *ᵥ v θ)).re` from continuity of `v` and entrywise
continuity of `M`. -/
private theorem continuous_re_quad {α : Type*} [Fintype α] {Θ : Type*} [TopologicalSpace Θ]
    (v : Θ → α → ℂ) (M : Θ → CMatrix α)
    (hv : Continuous v) (hM : ∀ i j, Continuous fun θ => M θ i j) :
    Continuous fun θ => (star (v θ) ⬝ᵥ (M θ *ᵥ v θ)).re := by
  refine Complex.continuous_re.comp ?_
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine continuous_finsetSum _ fun i _ =>
    (continuous_star.comp ((continuous_apply i).comp hv)).mul
      (continuous_finsetSum _ fun j _ => (hM i j).mul ((continuous_apply j).comp hv))

end LAppMeanLowAux

/-- Absorbing `tagCProj s` writes `Mlow` in terms of `Qs s - N⁻¹ • tagCProj s`. -/
theorem Mlow_eq_Qs_sub (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) :
    Mlow P k κ π θ lam D₀ E₀ =
      ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        if s < t then
          (Qs P k κ s - (4 ^ k : ℂ)⁻¹ • tagCProj P k κ s) *
            Bt P k κ π θ D₀ t *
            (Est P k κ π lam E₀ s t - (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t))
        else 0 := by
  unfold Mlow
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · set B := Bt P k κ π θ D₀ t
    set E := Est P k κ π lam E₀ s t
    set A := (psiRegs P k κ).avAt (Oreg t) E
    set C := tagCProj P k κ s
    have hCEA : C * (E - A) = E - A := by
      rw [Matrix.mul_sub, tagCProj_mul_Est, tagCProj_mul_avOut_Est]
    have hBC : B * C = C * B := (tagCProj_commute_Bt P π θ D₀ s t).symm.eq
    calc ((psiRegs P k κ).bellAt .out (Oreg s) - (4 ^ k : ℂ)⁻¹ • 1) * B * (E - A)
        = ((psiRegs P k κ).bellAt .out (Oreg s) - (4 ^ k : ℂ)⁻¹ • 1) * B * (C * (E - A)) := by
            rw [hCEA]
      _ = ((psiRegs P k κ).bellAt .out (Oreg s) - (4 ^ k : ℂ)⁻¹ • 1) * (B * C) * (E - A) := by
            simp only [Matrix.mul_assoc]
      _ = ((psiRegs P k κ).bellAt .out (Oreg s) - (4 ^ k : ℂ)⁻¹ • 1) * C * B * (E - A) := by
            rw [hBC]; simp only [Matrix.mul_assoc]
      _ = (Qs P k κ s - (4 ^ k : ℂ)⁻¹ • C) * B * (E - A) := by
            congr 2
            rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, TC.Regs.bellAt,
              (tagCProj_commute_op2 P s (by intro h; cases h) _).symm.eq]
            rfl
  · rfl

/-- Pauli expansion of `Mlow` (`[F1]`, `LCPauli.bell_sub_eq_pauli_sum`), matching `MlowBH`. -/
theorem Mlow_eq_pauli_sum (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) :
    Mlow P k κ π θ lam D₀ E₀ =
      ∑ H : {H : LC.PIdx k // H ≠ 0},
        (psiRegs P k κ).op1 .out (LC.pauli H.1) *
          ((1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ MlowBH P k κ π θ lam D₀ E₀ H.1) := by
  rw [Mlow_eq_Qs_sub]
  have hterm : ∀ s t : Fin P.L,
      (Qs P k κ s - (4 ^ k : ℂ)⁻¹ • tagCProj P k κ s) *
          Bt P k κ π θ D₀ t *
          (Est P k κ π lam E₀ s t - (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) =
        ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          (psiRegs P k κ).op1 .out (LC.pauli H) *
            ((1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
              ((4 ^ k : ℂ)⁻¹ •
                ((refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H)ᵀ *
                  BtEnv P k κ π θ D₀ t *
                  (EstEnv P k κ π lam E₀ s t -
                    (refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t))))) := by
    intro s t
    set B := Bt P k κ π θ D₀ t
    set E := Est P k κ π lam E₀ s t
    set A := (psiRegs P k κ).avAt (Oreg t) E
    set C := tagCProj P k κ s
    have hfac : Qs P k κ s - (4 ^ k : ℂ)⁻¹ • C =
        C * ((psiRegs P k κ).bellAt .out (Oreg s) - (4 ^ k : ℂ)⁻¹ • 1) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]; rfl
    rw [hfac, LAppMeanLowAux.tagCProj_mul_bell_sub, Matrix.smul_mul, Matrix.smul_mul,
      Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun H _ => ?_
    have hCEA : C * (E - A) = E - A := by
      rw [Matrix.mul_sub, tagCProj_mul_Est, tagCProj_mul_avOut_Est]
    have hCB : C * B = B * C := (tagCProj_commute_Bt P π θ D₀ s t).eq
    have hstep : (psiRegs P k κ).op1 .out (LC.pauli H) *
          (psiRegs P k κ).op1 (Oreg s) (LC.pauli H)ᵀ * C * B * (E - A) =
        (psiRegs P k κ).op1 .out (LC.pauli H) *
          ((psiRegs P k κ).op1 (Oreg s) (LC.pauli H)ᵀ * B * (E - A)) := by
      calc (psiRegs P k κ).op1 .out (LC.pauli H) *
              (psiRegs P k κ).op1 (Oreg s) (LC.pauli H)ᵀ * C * B * (E - A)
          = (psiRegs P k κ).op1 .out (LC.pauli H) *
              ((psiRegs P k κ).op1 (Oreg s) (LC.pauli H)ᵀ * ((C * B) * (E - A))) := by
              simp only [Matrix.mul_assoc]
        _ = (psiRegs P k κ).op1 .out (LC.pauli H) *
              ((psiRegs P k κ).op1 (Oreg s) (LC.pauli H)ᵀ * (B * (C * (E - A)))) := by
              rw [hCB]; simp only [Matrix.mul_assoc]
        _ = (psiRegs P k κ).op1 .out (LC.pauli H) *
              ((psiRegs P k κ).op1 (Oreg s) (LC.pauli H)ᵀ * B * (E - A)) := by
              rw [hCEA]; simp only [Matrix.mul_assoc]
    rw [hstep, Matrix.kronecker_smul, Matrix.mul_smul]
    congr 1
    have hO : (psiRegs P k κ).op1 (Oreg s) (LC.pauli H)ᵀ =
        (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
          (refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H)ᵀ :=
      TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h) _
    have hEA : E - A = (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
        (EstEnv P k κ π lam E₀ s t -
          (refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t)) := by
      rw [show E = _ from Est_eq_one_kron P π lam E₀ s t,
        show A = _ from avOut_Est_eq_one_kron P π lam E₀ s t]
      ext p q; simp [Matrix.kroneckerMap_apply, mul_sub]
    rw [hO, show B = _ from Bt_eq_one_kron P π θ D₀ t, hEA,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  have hrhs_eq : ∀ H : LC.PIdx k,
      (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ MlowBH P k κ π θ lam D₀ E₀ H =
        ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
          if s < t then
            (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
              ((4 ^ k : ℂ)⁻¹ •
                ((refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H)ᵀ *
                  BtEnv P k κ π θ D₀ t *
                  (EstEnv P k κ π lam E₀ s t -
                    (refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t))))
          else 0 := by
    intro H
    have hkr_sum : ∀ {ι : Type} (S : Finset ι) (f : ι → CMatrix (LC.Ref k × LowEnv P k κ)),
        (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ (∑ i ∈ S, f i) =
          ∑ i ∈ S, (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ f i := fun S f => by
      ext p q; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    have hBH : MlowBH P k κ π θ lam D₀ E₀ H =
        ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
          if s < t then
            (4 ^ k : ℂ)⁻¹ •
              ((refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H)ᵀ *
                BtEnv P k κ π θ D₀ t *
                (EstEnv P k κ π lam E₀ s t -
                  (refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t)))
          else 0 := by
      unfold MlowBH
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.smul_sum, Finset.sum_filter]
    rw [hBH, hkr_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hkr_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  simp_rw [hrhs_eq, Finset.mul_sum]
  calc ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
          (if s < t then
            (Qs P k κ s - (4 ^ k : ℂ)⁻¹ • tagCProj P k κ s) *
              Bt P k κ π θ D₀ t *
              (Est P k κ π lam E₀ s t - (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t))
          else 0)
      = ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
          ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
            if s < t then
              (psiRegs P k κ).op1 .out (LC.pauli H) *
                ((1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
                  ((4 ^ k : ℂ)⁻¹ •
                    ((refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H)ᵀ *
                      BtEnv P k κ π θ D₀ t *
                      (EstEnv P k κ π lam E₀ s t -
                        (refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t)))))
            else 0 := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
          split_ifs
          · exact hterm s t
          · simp
    _ = ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k), ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
          (psiRegs P k κ).op1 .out (LC.pauli H) *
            if s < t then
              (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
                ((4 ^ k : ℂ)⁻¹ •
                  ((refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H)ᵀ *
                    BtEnv P k κ π θ D₀ t *
                    (EstEnv P k κ π lam E₀ s t -
                      (refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t))))
            else 0 := by
          conv_lhs =>
            arg 2; ext s; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
    _ = ∑ H : {H : LC.PIdx k // H ≠ 0}, ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
          (psiRegs P k κ).op1 .out (LC.pauli H.1) *
            if s < t then
              (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
                ((4 ^ k : ℂ)⁻¹ •
                  ((refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H.1)ᵀ *
                    BtEnv P k κ π θ D₀ t *
                    (EstEnv P k κ π lam E₀ s t -
                      (refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t))))
            else 0 := by
          symm
          refine Finset.sum_bij (fun H _ => H.1) ?_ ?_ ?_ ?_
          · intro H _; exact Finset.mem_erase.mpr ⟨H.2, Finset.mem_univ _⟩
          · intro H₁ _ H₂ _ h; exact Subtype.ext h
          · intro H hH; exact ⟨⟨H, (Finset.mem_erase.mp hH).1⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl

/-- Exact bridge from `MlowOut` (i.e. `TCInterfaces.LowTest2.Mtest`) on `wLow` to `Mlow` on `ψ`. -/
theorem inner_wLow_MlowOut_eq_psi_Mlow (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool)
    (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) (ϕ : LC.Theta1 k κ) :
    star (wLow P S pA ηA pB ηB r π ϕ) ⬝ᵥ
        (MlowOut P S π θ lam D₀ E₀ *ᵥ wLow P S pA ηA pB ηB r π ϕ) =
      star (ψ P S pA ηA pB ηB r π ϕ) ⬝ᵥ
        (Mlow P k κ π θ lam D₀ E₀ *ᵥ ψ P S pA ηA pB ηB r π ϕ) := by
  rw [Mlow_eq_pauli_sum]
  unfold MlowOut
  simp only [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  set w := wLow P S pA ηA pB ηB r π ϕ
  set A := LC.pauli H.1
  set B := MlowBH P k κ π θ lam D₀ E₀ H.1
  have hLHS_mat : ∀ (ω₁ ω₂ : LowOmegaOut P k κ),
      (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ)
          (((Matrix.single (LC.orderCtrl π) (LC.orderCtrl π) 1 : CMatrix (Fin 2)) ⊗ₖ
              S.coreOp (Matrix.single .zero .zero 1) 1 A) ⊗ₖ
            (1 : CMatrix (LC.Ref k))) *
        LC.lift P B) ω₁ ω₂ =
      if ω₁.1.1.1 = LC.orderCtrl π ∧ ω₂.1.1.1 = LC.orderCtrl π ∧ ω₁.1.2 = ω₂.1.2 then
        S.coreOp (Matrix.single .zero .zero 1) 1 A ω₁.1.1.2 ω₂.1.1.2 * B ω₁.2 ω₂.2
      else 0 := by
    rintro ⟨⟨⟨c₁, x₁⟩, z₁⟩, r₁, e₁⟩ ⟨⟨⟨c₂, x₂⟩, z₂⟩, r₂, e₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single ((c₂, x₂), z₂)]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
      · rw [Finset.sum_eq_single e₁]
        · simp only [LC.outRefOp_apply, LC.lift_apply, Matrix.kroneckerMap_apply,
            Matrix.single_apply, Matrix.one_apply, ↓reduceIte, mul_one]
          by_cases hc1 : c₁ = LC.orderCtrl π <;> by_cases hc2 : c₂ = LC.orderCtrl π <;>
            by_cases hz : z₁ = z₂ <;> simp [hc1, hc2, hz, eq_comm]
        · intro e _ he; simp [LC.outRefOp_apply, he.symm]
        · intro h; exact absurd (Finset.mem_univ e₁) h
      · intro r _ hr; refine Finset.sum_eq_zero fun e _ => ?_
        simp [LC.outRefOp_apply, Matrix.kroneckerMap_apply, hr.symm]
      · intro h; exact absurd (Finset.mem_univ r₁) h
    · intro p _ hp; refine Finset.sum_eq_zero fun q _ => ?_
      simp [LC.lift_apply, hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hRHS_mat : ∀ (ω₁ ω₂ : PsiCfg P k κ),
      ((psiRegs P k κ).op1 .out A *
          ((1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ B)) ω₁ ω₂ =
      if ω₁.1.1.2 = ω₂.1.1.2 ∧ ω₁.1.2 = ω₂.1.2 then
        A ω₁.1.1.1 ω₂.1.1.1 * B ω₁.2 ω₂.2
      else 0 := by
    rintro ⟨⟨⟨d₁, h₁⟩, z₁⟩, q₁⟩ ⟨⟨⟨d₂, h₂⟩, z₂⟩, q₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single ((d₂, h₂), z₂)]
    · rw [Finset.sum_eq_single q₁]
      · simp only [LAppMeanLowAux.psiRegs_op1_out_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, ↓reduceIte, one_mul, and_true]
        split_ifs <;> simp
      · intro q _ hq; simp [LAppMeanLowAux.psiRegs_op1_out_apply, hq.symm]
      · intro h; exact absurd (Finset.mem_univ q₁) h
    · intro p _ hp; refine Finset.sum_eq_zero fun q _ => ?_
      simp [Matrix.kroneckerMap_apply, hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := (Fin 2 × Fin D) × P.Junk),
    Fintype.sum_prod_type (α₁ := Fin 2 × Fin D), Fintype.sum_prod_type (α₁ := Fin 2)]
  rw [Finset.sum_eq_single (LC.orderCtrl π)]
  · simp_rw [hLHS_mat, true_and]
    trans ∑ x₁ : Fin D, ∑ z₁ : P.Junk, ∑ q₁ : LC.Ref k × LowEnv P k κ,
        star (w (((LC.orderCtrl π, x₁), z₁), q₁)) *
          ∑ x₂ : Fin D, ∑ z₂ : P.Junk, ∑ q₂ : LC.Ref k × LowEnv P k κ,
            (if z₁ = z₂ then
              S.coreOp (Matrix.single .zero .zero 1) 1 A x₁ x₂ * B q₁ q₂
            else 0) * w (((LC.orderCtrl π, x₂), z₂), q₂)
    · refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun z₁ _ =>
        Finset.sum_congr rfl fun q₁ _ => ?_
      congr 1
      rw [Finset.sum_eq_single (LC.orderCtrl π)]
      · simp
      · intro c₂ _ hc₂; refine Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun z₂ _ =>
          Finset.sum_eq_zero fun q₂ _ => by simp [hc₂]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hinner_x : ∀ (x₁ : Fin D) (z₁ : P.Junk) (q₁ : LC.Ref k × LowEnv P k κ),
          ∑ x₂ : Fin D, ∑ z₂ : P.Junk, ∑ q₂ : LC.Ref k × LowEnv P k κ,
              (if z₁ = z₂ then
                S.coreOp (Matrix.single .zero .zero 1) 1 A x₁ x₂ * B q₁ q₂
              else 0) * w (((LC.orderCtrl π, x₂), z₂), q₂) =
          ∑ h₂ : Fin 2, ∑ d₂ : TC.Dat k, ∑ z₂ : P.Junk, ∑ q₂ : LC.Ref k × LowEnv P k κ,
              (if z₁ = z₂ then
                S.coreOp (Matrix.single .zero .zero 1) 1 A x₁ (S.lvl .zero h₂ d₂) * B q₁ q₂
              else 0) * w (((LC.orderCtrl π, S.lvl .zero h₂ d₂), z₂), q₂) := by
        intro x₁ z₁ q₁
        rw [S.sum_eq, TC.Path.sum_univ]
        simp only [TC.Sectors.coreOp_apply_unusedLvl_right, ite_self, zero_mul,
          Finset.sum_const_zero, add_zero]
        have hzero : ∀ (p : TC.Path), p ≠ .zero →
            ∑ h₂ : Fin 2, ∑ d₂ : TC.Dat k, ∑ z₂ : P.Junk, ∑ q₂ : LC.Ref k × LowEnv P k κ,
              (if z₁ = z₂ then
                S.coreOp (Matrix.single .zero .zero 1) 1 A x₁ (S.lvl p h₂ d₂) * B q₁ q₂
              else 0) * w (((LC.orderCtrl π, S.lvl p h₂ d₂), z₂), q₂) = 0 := by
          intro p hp
          refine Finset.sum_eq_zero fun h₂ _ => Finset.sum_eq_zero fun d₂ _ =>
            Finset.sum_eq_zero fun z₂ _ => Finset.sum_eq_zero fun q₂ _ => ?_
          have hcore : S.coreOp (Matrix.single .zero .zero 1) 1 A x₁ (S.lvl p h₂ d₂) = 0 := by
            rcases S.lvl_or_unusedLvl x₁ with ⟨p₁, h₁, d₁, rfl⟩ | ⟨j, rfl⟩
            · simp [TC.Sectors.coreOp_apply_lvl_lvl, hp.symm]
            · simp [TC.Sectors.coreOp_apply_unusedLvl_left]
          simp [hcore]
        rw [hzero .one (by decide), hzero .bot (by decide), add_zero, add_zero]
      have houter_x : ∀ (x₁ : Fin D),
          ∑ z₁ : P.Junk, ∑ q₁ : LC.Ref k × LowEnv P k κ,
            star (w (((LC.orderCtrl π, x₁), z₁), q₁)) *
              ∑ x₂ : Fin D, ∑ z₂ : P.Junk, ∑ q₂ : LC.Ref k × LowEnv P k κ,
                (if z₁ = z₂ then
                  S.coreOp (Matrix.single .zero .zero 1) 1 A x₁ x₂ * B q₁ q₂
                else 0) * w (((LC.orderCtrl π, x₂), z₂), q₂) =
          ∑ z₁ : P.Junk, ∑ q₁ : LC.Ref k × LowEnv P k κ,
            star (w (((LC.orderCtrl π, x₁), z₁), q₁)) *
              ∑ h₂ : Fin 2, ∑ d₂ : TC.Dat k, ∑ z₂ : P.Junk, ∑ q₂ : LC.Ref k × LowEnv P k κ,
                (if z₁ = z₂ then
                  S.coreOp (Matrix.single .zero .zero 1) 1 A x₁ (S.lvl .zero h₂ d₂) * B q₁ q₂
                else 0) * w (((LC.orderCtrl π, S.lvl .zero h₂ d₂), z₂), q₂) :=
        fun x₁ => Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun q₁ _ => by
          rw [hinner_x]
      have hsumL :
          ∑ x₁ : Fin D, ∑ z₁ : P.Junk, ∑ q₁ : LC.Ref k × LowEnv P k κ,
            star (w (((LC.orderCtrl π, x₁), z₁), q₁)) *
              ∑ x₂ : Fin D, ∑ z₂ : P.Junk, ∑ q₂ : LC.Ref k × LowEnv P k κ,
                (if z₁ = z₂ then
                  S.coreOp (Matrix.single .zero .zero 1) 1 A x₁ x₂ * B q₁ q₂
                else 0) * w (((LC.orderCtrl π, x₂), z₂), q₂) =
          ∑ h₁ : Fin 2, ∑ d₁ : TC.Dat k, ∑ z₁ : P.Junk, ∑ q₁ : LC.Ref k × LowEnv P k κ,
            star (w (((LC.orderCtrl π, S.lvl .zero h₁ d₁), z₁), q₁)) *
              ∑ h₂ : Fin 2, ∑ d₂ : TC.Dat k, ∑ z₂ : P.Junk, ∑ q₂ : LC.Ref k × LowEnv P k κ,
                (if h₁ = h₂ ∧ z₁ = z₂ then A d₁ d₂ * B q₁ q₂ else 0) *
                  w (((LC.orderCtrl π, S.lvl .zero h₂ d₂), z₂), q₂) := by
        simp_rw [houter_x]
        rw [S.sum_eq, TC.Path.sum_univ]
        simp only [TC.Sectors.coreOp_apply_unusedLvl_left, ite_self, zero_mul,
          Finset.sum_const_zero, mul_zero, add_zero]
        have hzero : ∀ (p : TC.Path), p ≠ .zero →
            ∑ h₁ : Fin 2, ∑ d₁ : TC.Dat k, ∑ z₁ : P.Junk, ∑ q₁ : LC.Ref k × LowEnv P k κ,
              star (w (((LC.orderCtrl π, S.lvl p h₁ d₁), z₁), q₁)) *
                ∑ h₂ : Fin 2, ∑ d₂ : TC.Dat k, ∑ z₂ : P.Junk, ∑ q₂ : LC.Ref k × LowEnv P k κ,
                  (if z₁ = z₂ then
                    S.coreOp (Matrix.single .zero .zero 1) 1 A (S.lvl p h₁ d₁) (S.lvl .zero h₂ d₂) *
                      B q₁ q₂
                  else 0) * w (((LC.orderCtrl π, S.lvl .zero h₂ d₂), z₂), q₂) = 0 := by
          intro p hp
          refine Finset.sum_eq_zero fun h₁ _ => Finset.sum_eq_zero fun d₁ _ =>
            Finset.sum_eq_zero fun z₁ _ => Finset.sum_eq_zero fun q₁ _ => ?_
          simp [TC.Sectors.coreOp_apply_lvl_lvl, hp.symm]
        rw [hzero .one (by decide), hzero .bot (by decide), add_zero, add_zero]
        refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun d₁ _ =>
          Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun q₁ _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun d₂ _ =>
          Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun q₂ _ => ?_
        by_cases hh : h₁ = h₂ <;> by_cases hz : z₁ = z₂ <;>
          simp [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, Matrix.one_apply, hh, hz]
      calc ∑ x₁ : Fin D, ∑ z₁ : P.Junk, ∑ q₁ : LC.Ref k × LowEnv P k κ,
              star (w (((LC.orderCtrl π, x₁), z₁), q₁)) *
                ∑ x₂ : Fin D, ∑ z₂ : P.Junk, ∑ q₂ : LC.Ref k × LowEnv P k κ,
                  (if z₁ = z₂ then
                    S.coreOp (Matrix.single .zero .zero 1) 1 A x₁ x₂ * B q₁ q₂
                  else 0) * w (((LC.orderCtrl π, x₂), z₂), q₂)
          = ∑ h₁ : Fin 2, ∑ d₁ : TC.Dat k, ∑ z₁ : P.Junk, ∑ q₁ : LC.Ref k × LowEnv P k κ,
              star (w (((LC.orderCtrl π, S.lvl .zero h₁ d₁), z₁), q₁)) *
                ∑ h₂ : Fin 2, ∑ d₂ : TC.Dat k, ∑ z₂ : P.Junk, ∑ q₂ : LC.Ref k × LowEnv P k κ,
                  (if h₁ = h₂ ∧ z₁ = z₂ then A d₁ d₂ * B q₁ q₂ else 0) *
                    w (((LC.orderCtrl π, S.lvl .zero h₂ d₂), z₂), q₂) := hsumL
        _ = ∑ ω₁ : PsiCfg P k κ, star (ψ P S pA ηA pB ηB r π ϕ ω₁) *
              ∑ ω₂ : PsiCfg P k κ,
                ((psiRegs P k κ).op1 .out A *
                  ((1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ B)) ω₁ ω₂ *
                ψ P S pA ηA pB ηB r π ϕ ω₂ := by
            simp_rw [hRHS_mat]
            rw [Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type (α₁ := (TC.Dat k × Fin 2) × P.Junk),
              Fintype.sum_prod_type (α₁ := TC.Dat k × Fin 2),
              Fintype.sum_prod_type (α₁ := TC.Dat k)]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun d₁ _ =>
              Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun q₁ _ => ?_
            congr 1
            exact Finset.sum_comm.symm
  · intro c₁ _ hc₁; refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun z₁ _ =>
      Finset.sum_eq_zero fun q₁ _ => ?_
    simp_rw [hLHS_mat]
    simp [hc₁]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Expansion of `Re ⟨v | Mlow | v⟩` into the retained weight minus the three correction terms. -/
theorem re_inner_Mlow_eq (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k))
    (v : PsiCfg P k κ → ℂ) :
    (star v ⬝ᵥ (Mlow P k κ π θ lam D₀ E₀ *ᵥ v)).re =
      (∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        if s < t then
          (star v ⬝ᵥ ((Qs P k κ s * Bt P k κ π θ D₀ t * Est P k κ π lam E₀ s t) *ᵥ v)).re
        else 0) -
        corrTerm1 P π θ lam D₀ E₀ v -
        corrTerm2 P π θ lam D₀ E₀ v +
        corrTerm3 P π θ lam D₀ E₀ v := by
  rw [Mlow_eq_Qs_sub]
  unfold corrTerm1 corrTerm2 corrTerm3
  simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  have hterm : ∀ s t : Fin P.L,
      (star v ⬝ᵥ
          ((if s < t then
              (Qs P k κ s - (4 ^ k : ℂ)⁻¹ • tagCProj P k κ s) *
                Bt P k κ π θ D₀ t *
                (Est P k κ π lam E₀ s t -
                  (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t))
            else 0) *ᵥ v)).re =
        (if s < t then
          (star v ⬝ᵥ ((Qs P k κ s * Bt P k κ π θ D₀ t * Est P k κ π lam E₀ s t) *ᵥ v)).re
         else 0) -
        (4 ^ k : ℝ)⁻¹ * (if s < t then
          (star v ⬝ᵥ ((tagCProj P k κ s * Bt P k κ π θ D₀ t * Est P k κ π lam E₀ s t) *ᵥ v)).re
         else 0) -
        (if s < t then
          (star v ⬝ᵥ ((Qs P k κ s * Bt P k κ π θ D₀ t *
            (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) *ᵥ v)).re
         else 0) +
        (4 ^ k : ℝ)⁻¹ * (if s < t then
          (star v ⬝ᵥ ((tagCProj P k κ s * Bt P k κ π θ D₀ t *
            (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) *ᵥ v)).re
         else 0) := by
    intro s t
    split_ifs
    · have hexp : (Qs P k κ s - (4 ^ k : ℂ)⁻¹ • tagCProj P k κ s) *
            Bt P k κ π θ D₀ t *
            (Est P k κ π lam E₀ s t -
              (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) =
          Qs P k κ s * Bt P k κ π θ D₀ t * Est P k κ π lam E₀ s t -
          (4 ^ k : ℂ)⁻¹ • (tagCProj P k κ s * Bt P k κ π θ D₀ t * Est P k κ π lam E₀ s t) -
          Qs P k κ s * Bt P k κ π θ D₀ t *
            (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t) +
          (4 ^ k : ℂ)⁻¹ • (tagCProj P k κ s * Bt P k κ π θ D₀ t *
            (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul]
        abel
      rw [hexp]
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        Complex.add_re, Complex.sub_re]
      have hre_smul : ∀ (z : ℂ), (((4 : ℂ) ^ k)⁻¹ * z).re = ((4 : ℝ) ^ k)⁻¹ * z.re := by
        intro z
        have hc : ((4 : ℂ) ^ k)⁻¹ = ((((4 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre_smul, hre_smul]
    · simp
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

end Defs

/-! ### Bounds on the three correction terms (`[L21]`(2)–(3)) -/

section Bounds

open scoped Matrix.Norms.L2Operator

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem corrTerm1_nonneg (π : Bool) {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) (v : PsiCfg P k κ → ℂ) :
    0 ≤ corrTerm1 P π θ lam D₀ E₀ v := by
  unfold corrTerm1
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun s hs => Finset.sum_nonneg fun t _ => ?_)
  split_ifs
  · rw [(tagCProj_commute_Bt P π θ D₀ s t).eq, Matrix.mul_assoc,
      tagCProj_mul_Est]
    exact LAppMeanLowAux.re_quad_nonneg
      (LAppMeanLowAux.posSemidef_mul_of_commute
        (Bt_posSemidef P π hθ D₀ t) (Est_posSemidef P π hlam E₀ s t)
        (Bt_commute_Est P π θ lam D₀ E₀ hs)) v
  · exact le_rfl

theorem corrTerm1_le (π : Bool) {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam)
    {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1)
    (v : PsiCfg P k κ → ℂ) :
    corrTerm1 P π θ lam D₀ E₀ v ≤
      (1 + θ) / θ * ((1 + lam) / lam) / (4 : ℝ) ^ k * ∑ ω : PsiCfg P k κ, ‖v ω‖ ^ 2 := by
  unfold corrTerm1
  have hsum :
      ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        (if s < t then
          (star v ⬝ᵥ ((tagCProj P k κ s * Bt P k κ π θ D₀ t * Est P k κ π lam E₀ s t) *ᵥ v)).re
         else 0) ≤
      (1 + θ) / θ * ((1 + lam) / lam) * ∑ ω : PsiCfg P k κ, ‖v ω‖ ^ 2 := by
    rw [Finset.sum_comm]
    have ht_le : ∀ t ∈ slotSet P π,
        ∑ s ∈ slotSet P (!π),
          (if s < t then
            (star v ⬝ᵥ ((tagCProj P k κ s * Bt P k κ π θ D₀ t * Est P k κ π lam E₀ s t) *ᵥ v)).re
           else 0) ≤
        ((1 + lam) / lam) * (star v ⬝ᵥ (Bt P k κ π θ D₀ t *ᵥ v)).re := by
      intro t _
      rw [← Finset.sum_filter]
      have hsimp : ∑ s ∈ (slotSet P (!π)).filter (· < t),
            (star v ⬝ᵥ ((tagCProj P k κ s * Bt P k κ π θ D₀ t * Est P k κ π lam E₀ s t) *ᵥ v)).re =
          (star v ⬝ᵥ ((Bt P k κ π θ D₀ t *
            ∑ s ∈ (slotSet P (!π)).filter (· < t), Est P k κ π lam E₀ s t) *ᵥ v)).re := by
        rw [Matrix.mul_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [(tagCProj_commute_Bt P π θ D₀ s t).eq, Matrix.mul_assoc,
          tagCProj_mul_Est]
      rw [hsimp]
      have hcomm : Commute (Bt P k κ π θ D₀ t)
          (∑ s ∈ (slotSet P (!π)).filter (· < t), Est P k κ π lam E₀ s t) :=
        Commute.sum_right _ _ _ fun s hs =>
          Bt_commute_Est P π θ lam D₀ E₀ (Finset.mem_filter.mp hs).1
      have hbound := LAppMeanLowAux.re_quad_mul_le_of_commute
        (Bt_posSemidef P π hθ.le D₀ t) (sum_Est_le P π hlam hE t) hcomm
        ((Commute.one_right _).smul_right _) v
      refine hbound.trans_eq ?_
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    calc ∑ t ∈ slotSet P π, ∑ s ∈ slotSet P (!π),
            (if s < t then
              (star v ⬝ᵥ ((tagCProj P k κ s * Bt P k κ π θ D₀ t * Est P k κ π lam E₀ s t) *ᵥ v)).re
             else 0)
        ≤ ∑ t ∈ slotSet P π, ((1 + lam) / lam) * (star v ⬝ᵥ (Bt P k κ π θ D₀ t *ᵥ v)).re :=
          Finset.sum_le_sum ht_le
      _ = ((1 + lam) / lam) *
            (star v ⬝ᵥ ((∑ t ∈ slotSet P π, Bt P k κ π θ D₀ t) *ᵥ v)).re := by
          rw [← Finset.mul_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      _ ≤ ((1 + lam) / lam) *
            (star v ⬝ᵥ (((((1 + θ) / θ : ℝ) : ℂ) • (1 : CMatrix (PsiCfg P k κ))) *ᵥ v)).re :=
          mul_le_mul_of_nonneg_left (LAppMeanLowAux.re_quad_mono (sum_Bt_le P π hθ hD) v)
            (by positivity)
      _ = (1 + θ) / θ * ((1 + lam) / lam) * ∑ ω : PsiCfg P k κ, ‖v ω‖ ^ 2 := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            LAppMeanLowAux.re_dotProduct_star_self]
          ring
  calc (4 ^ k : ℝ)⁻¹ * _
      ≤ (4 ^ k : ℝ)⁻¹ * ((1 + θ) / θ * ((1 + lam) / lam) * ∑ ω : PsiCfg P k κ, ‖v ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 + θ) / θ * ((1 + lam) / lam) / (4 : ℝ) ^ k * ∑ ω : PsiCfg P k κ, ‖v ω‖ ^ 2 := by
        ring

theorem corrTerm2_nonneg (π : Bool) {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) (v : PsiCfg P k κ → ℂ) :
    0 ≤ corrTerm2 P π θ lam D₀ E₀ v := by
  unfold corrTerm2
  refine Finset.sum_nonneg fun s hs => Finset.sum_nonneg fun t _ => ?_
  split_ifs
  · have hQ_eq : Qs P k κ s * Bt P k κ π θ D₀ t *
          (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t) =
        (Qs P k κ s)ᴴ * (Bt P k κ π θ D₀ t *
          (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) * Qs P k κ s := by
      rw [(Qs_isHermitian P s).eq]
      calc Qs P k κ s * Bt P k κ π θ D₀ t *
              (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)
          = (Qs P k κ s * Qs P k κ s) * (Bt P k κ π θ D₀ t *
              (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) := by
              rw [Qs_mul_self, Matrix.mul_assoc]
        _ = Qs P k κ s * ((Qs P k κ s * Bt P k κ π θ D₀ t) *
              (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) := by
              simp only [Matrix.mul_assoc]
        _ = Qs P k κ s * (Bt P k κ π θ D₀ t *
              (Qs P k κ s * (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t))) := by
              rw [(Qs_commute_Bt P π θ D₀ s t).eq]; simp only [Matrix.mul_assoc]
        _ = Qs P k κ s * (Bt P k κ π θ D₀ t *
              (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) * Qs P k κ s := by
              rw [(Qs_commute_avOut_Est P π lam E₀ hs).eq]; simp only [Matrix.mul_assoc]
    rw [hQ_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_conjTranspose, star_star]
    exact LAppMeanLowAux.re_quad_nonneg
      (LAppMeanLowAux.posSemidef_mul_of_commute
        (Bt_posSemidef P π hθ D₀ t) (avOut_Est_posSemidef P π hlam E₀ s t)
        (Bt_commute_avOut_Est P π θ lam D₀ E₀ hs)) (Qs P k κ s *ᵥ v)
  · exact le_rfl

theorem corrTerm2_le_sum_braFO (π : Bool) {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 ≤ lam)
    {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1)
    (v : PsiCfg P k κ → ℂ) :
    corrTerm2 P π θ lam D₀ E₀ v ≤
      (1 + θ) / θ * (1 + lam) ^ 2 / (4 : ℝ) ^ k *
        ∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k κ, ‖(braFO P k κ s *ᵥ v) ω'‖ ^ 2 := by
  unfold corrTerm2
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  set u := Qs P k κ s *ᵥ v
  have hst_le : ∀ t ∈ slotSet P π,
      (if s < t then
        (star v ⬝ᵥ ((Qs P k κ s * Bt P k κ π θ D₀ t *
          (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) *ᵥ v)).re
       else 0) ≤
      ((1 + lam) ^ 2 / (4 : ℝ) ^ k) * (star u ⬝ᵥ (Bt P k κ π θ D₀ t *ᵥ u)).re := by
    intro t _
    split_ifs
    · have hQ_eq : Qs P k κ s * Bt P k κ π θ D₀ t *
            (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t) =
          (Qs P k κ s)ᴴ * (Bt P k κ π θ D₀ t *
            (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) * Qs P k κ s := by
        rw [(Qs_isHermitian P s).eq]
        calc Qs P k κ s * Bt P k κ π θ D₀ t *
                (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)
            = (Qs P k κ s * Qs P k κ s) * (Bt P k κ π θ D₀ t *
                (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) := by
                rw [Qs_mul_self, Matrix.mul_assoc]
          _ = Qs P k κ s * ((Qs P k κ s * Bt P k κ π θ D₀ t) *
                (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) := by
                simp only [Matrix.mul_assoc]
          _ = Qs P k κ s * (Bt P k κ π θ D₀ t *
                (Qs P k κ s * (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t))) := by
                rw [(Qs_commute_Bt P π θ D₀ s t).eq]; simp only [Matrix.mul_assoc]
          _ = Qs P k κ s * (Bt P k κ π θ D₀ t *
                (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) * Qs P k κ s := by
                rw [(Qs_commute_avOut_Est P π lam E₀ hs).eq]; simp only [Matrix.mul_assoc]
      rw [hQ_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_conjTranspose, star_star]
      have hbound := LAppMeanLowAux.re_quad_mul_le_of_commute
        (Bt_posSemidef P π hθ.le D₀ t) (avOut_Est_le P π hlam hE s t)
        (Bt_commute_avOut_Est P π θ lam D₀ E₀ hs)
        ((Commute.one_right _).smul_right _) u
      refine hbound.trans_eq ?_
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    · exact mul_nonneg (by positivity)
        (LAppMeanLowAux.re_quad_nonneg (Bt_posSemidef P π hθ.le D₀ t) u)
  have hu_norm : (star u ⬝ᵥ u).re = ∑ ω' : MidCfg P k κ, ‖(braFO P k κ s *ᵥ v) ω'‖ ^ 2 := by
    calc (star u ⬝ᵥ u).re
        = (star v ⬝ᵥ (((Qs P k κ s)ᴴ * Qs P k κ s) *ᵥ v)).re := by
            symm
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
              Matrix.vecMul_conjTranspose, star_star]
      _ = (star v ⬝ᵥ (Qs P k κ s *ᵥ v)).re := by
            rw [(Qs_isHermitian P s).eq, Qs_mul_self]
      _ = (star v ⬝ᵥ (((braFO P k κ s)ᴴ * braFO P k κ s) *ᵥ v)).re := by
            rw [braFO_conjTranspose_mul_braFO]; rfl
      _ = (star (braFO P k κ s *ᵥ v) ⬝ᵥ (braFO P k κ s *ᵥ v)).re := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
              Matrix.vecMul_conjTranspose, star_star]
      _ = ∑ ω' : MidCfg P k κ, ‖(braFO P k κ s *ᵥ v) ω'‖ ^ 2 :=
            LAppMeanLowAux.re_dotProduct_star_self _
  calc ∑ t ∈ slotSet P π,
          (if s < t then
            (star v ⬝ᵥ ((Qs P k κ s * Bt P k κ π θ D₀ t *
              (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) *ᵥ v)).re
           else 0)
      ≤ ∑ t ∈ slotSet P π, ((1 + lam) ^ 2 / (4 : ℝ) ^ k) *
          (star u ⬝ᵥ (Bt P k κ π θ D₀ t *ᵥ u)).re :=
        Finset.sum_le_sum hst_le
    _ = ((1 + lam) ^ 2 / (4 : ℝ) ^ k) *
          (star u ⬝ᵥ ((∑ t ∈ slotSet P π, Bt P k κ π θ D₀ t) *ᵥ u)).re := by
        rw [← Finset.mul_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    _ ≤ ((1 + lam) ^ 2 / (4 : ℝ) ^ k) *
          (star u ⬝ᵥ (((((1 + θ) / θ : ℝ) : ℂ) • (1 : CMatrix (PsiCfg P k κ))) *ᵥ u)).re :=
        mul_le_mul_of_nonneg_left (LAppMeanLowAux.re_quad_mono (sum_Bt_le P π hθ hD) u)
          (by positivity)
    _ = (1 + θ) / θ * (1 + lam) ^ 2 / (4 : ℝ) ^ k *
          ∑ ω' : MidCfg P k κ, ‖(braFO P k κ s *ᵥ v) ω'‖ ^ 2 := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hu_norm]
        ring

theorem corrTerm3_nonneg (π : Bool) {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) (v : PsiCfg P k κ → ℂ) :
    0 ≤ corrTerm3 P π θ lam D₀ E₀ v := by
  unfold corrTerm3
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun s hs => Finset.sum_nonneg fun t _ => ?_)
  split_ifs
  · rw [(tagCProj_commute_Bt P π θ D₀ s t).eq, Matrix.mul_assoc,
      tagCProj_mul_avOut_Est]
    exact LAppMeanLowAux.re_quad_nonneg
      (LAppMeanLowAux.posSemidef_mul_of_commute
        (Bt_posSemidef P π hθ D₀ t) (avOut_Est_posSemidef P π hlam E₀ s t)
        (Bt_commute_avOut_Est P π θ lam D₀ E₀ hs)) v
  · exact le_rfl

theorem corrTerm3_le (π : Bool) {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam)
    {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1)
    (v : PsiCfg P k κ → ℂ) :
    corrTerm3 P π θ lam D₀ E₀ v ≤
      (1 + θ) / θ * ((1 + lam) / lam) / (4 : ℝ) ^ k * ∑ ω : PsiCfg P k κ, ‖v ω‖ ^ 2 := by
  unfold corrTerm3
  have hsum :
      ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        (if s < t then
          (star v ⬝ᵥ ((tagCProj P k κ s * Bt P k κ π θ D₀ t *
            (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) *ᵥ v)).re
         else 0) ≤
      (1 + θ) / θ * ((1 + lam) / lam) * ∑ ω : PsiCfg P k κ, ‖v ω‖ ^ 2 := by
    rw [Finset.sum_comm]
    have ht_le : ∀ t ∈ slotSet P π,
        ∑ s ∈ slotSet P (!π),
          (if s < t then
            (star v ⬝ᵥ ((tagCProj P k κ s * Bt P k κ π θ D₀ t *
              (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) *ᵥ v)).re
           else 0) ≤
        ((1 + lam) / lam) * (star v ⬝ᵥ (Bt P k κ π θ D₀ t *ᵥ v)).re := by
      intro t _
      rw [← Finset.sum_filter]
      have hsimp : ∑ s ∈ (slotSet P (!π)).filter (· < t),
            (star v ⬝ᵥ ((tagCProj P k κ s * Bt P k κ π θ D₀ t *
              (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) *ᵥ v)).re =
          (star v ⬝ᵥ ((Bt P k κ π θ D₀ t *
            ∑ s ∈ (slotSet P (!π)).filter (· < t),
              (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) *ᵥ v)).re := by
        rw [Matrix.mul_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [(tagCProj_commute_Bt P π θ D₀ s t).eq, Matrix.mul_assoc,
          tagCProj_mul_avOut_Est]
      rw [hsimp]
      have hcomm : Commute (Bt P k κ π θ D₀ t)
          (∑ s ∈ (slotSet P (!π)).filter (· < t),
            (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) :=
        Commute.sum_right _ _ _ fun s hs =>
          Bt_commute_avOut_Est P π θ lam D₀ E₀ (Finset.mem_filter.mp hs).1
      have hbound := LAppMeanLowAux.re_quad_mul_le_of_commute
        (Bt_posSemidef P π hθ.le D₀ t) (sum_avOut_Est_le P π hlam hE t) hcomm
        ((Commute.one_right _).smul_right _) v
      refine hbound.trans_eq ?_
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    calc ∑ t ∈ slotSet P π, ∑ s ∈ slotSet P (!π),
            (if s < t then
              (star v ⬝ᵥ ((tagCProj P k κ s * Bt P k κ π θ D₀ t *
                (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) *ᵥ v)).re
             else 0)
        ≤ ∑ t ∈ slotSet P π, ((1 + lam) / lam) * (star v ⬝ᵥ (Bt P k κ π θ D₀ t *ᵥ v)).re :=
          Finset.sum_le_sum ht_le
      _ = ((1 + lam) / lam) *
            (star v ⬝ᵥ ((∑ t ∈ slotSet P π, Bt P k κ π θ D₀ t) *ᵥ v)).re := by
          rw [← Finset.mul_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      _ ≤ ((1 + lam) / lam) *
            (star v ⬝ᵥ (((((1 + θ) / θ : ℝ) : ℂ) • (1 : CMatrix (PsiCfg P k κ))) *ᵥ v)).re :=
          mul_le_mul_of_nonneg_left (LAppMeanLowAux.re_quad_mono (sum_Bt_le P π hθ hD) v)
            (by positivity)
      _ = (1 + θ) / θ * ((1 + lam) / lam) * ∑ ω : PsiCfg P k κ, ‖v ω‖ ^ 2 := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            LAppMeanLowAux.re_dotProduct_star_self]
          ring
  calc (4 ^ k : ℝ)⁻¹ * _
      ≤ (4 ^ k : ℝ)⁻¹ * ((1 + θ) / θ * ((1 + lam) / lam) * ∑ ω : PsiCfg P k κ, ‖v ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 + θ) / θ * ((1 + lam) / lam) / (4 : ℝ) ^ k * ∑ ω : PsiCfg P k κ, ‖v ω‖ ^ 2 := by
        ring

/-- **Plan `corrections_le`** (`[L21]`(3)): pointwise bound on the three correction terms of
`Mlow` evaluated on `ψ_π θ`:
`|−T₁ − T₂ + T₃| ≤ 536 y (π_x + ε) / (λ² N) + (16 / λ) n⁴ (1/2)^{32 n + 1}`. -/
theorem corrections_le [NeZero D] (hPB : PortBound) {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB) {ε : ℝ} (π : Bool)
    (θ : LC.Theta1 k (TC.Dat k))
    (hε : P.error (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
        (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso)
        (TC.krausOf_complete (LC.boxA1_iso S
          ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
          ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩ θ))
        (TC.krausOf_complete (LC.boxB1_iso S
          ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
          ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
          ⟨LP.r_pos.le, LP.r_le⟩ θ)) ≤ ε)
    {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1) :
    let v := ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ
    |-(corrTerm1 P π (outTheta LP π) cs.lam D₀ E₀ v) -
        corrTerm2 P π (outTheta LP π) cs.lam D₀ E₀ v +
        corrTerm3 P π (outTheta LP π) cs.lam D₀ E₀ v| ≤
      536 * outLen LP π * (LP.pi (if π then LP.β else LP.c) + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) +
        16 / cs.lam * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by
  intro v
  set T₁ := corrTerm1 P π (outTheta LP π) cs.lam D₀ E₀ v
  set T₂ := corrTerm2 P π (outTheta LP π) cs.lam D₀ E₀ v
  set T₃ := corrTerm3 P π (outTheta LP π) cs.lam D₀ E₀ v
  set y := outLen LP π
  set pi_x := LP.pi (if π then LP.β else LP.c)
  have hθ_pos := outTheta_pos LP π
  have hlam_pos := cs.lam_pos
  have hlam_le := cs.lam_le_one
  have hy_pos := outLen_pos LP π
  have hN_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hT₁0 : 0 ≤ T₁ := corrTerm1_nonneg P π hθ_pos.le hlam_pos.le D₀ E₀ v
  have hT₂0 : 0 ≤ T₂ := corrTerm2_nonneg P π hθ_pos.le hlam_pos.le D₀ E₀ v
  have hT₃0 : 0 ≤ T₃ := corrTerm3_nonneg P π hθ_pos.le hlam_pos.le D₀ E₀ v
  have habs : |-T₁ - T₂ + T₃| ≤ T₁ + T₂ + T₃ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcoef13 : (1 + outTheta LP π) / outTheta LP π * ((1 + cs.lam) / cs.lam) / (4 : ℝ) ^ k ≤
      4 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) := by
    have hmul := mul_le_mul (one_add_outTheta_div_le LP π) (one_add_lam_div_le hlam_pos hlam_le)
      (by positivity) (by positivity)
    refine (div_le_div_of_nonneg_right hmul hN_pos.le).trans_eq ?_
    field_simp [hlam_pos.ne', hN_pos.ne']; ring
  have hcoef2 : (1 + outTheta LP π) / outTheta LP π * (1 + cs.lam) ^ 2 / (4 : ℝ) ^ k ≤
      8 * y / (cs.lam * (4 : ℝ) ^ k) := by
    have hmul := mul_le_mul (one_add_outTheta_div_le LP π)
      (one_add_lam_sq_le hlam_pos.le hlam_le) (by positivity) (by positivity)
    refine (div_le_div_of_nonneg_right hmul hN_pos.le).trans_eq ?_
    field_simp [hlam_pos.ne', hN_pos.ne']; ring
  have hv_le : ∑ ω : PsiCfg P k (TC.Dat k), ‖v ω‖ ^ 2 ≤ pi_x + ε :=
    ord_path0_mass_le P LP S π θ hε
  have hpiε0 : 0 ≤ pi_x + ε := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hv_le
  have hT₁_le : T₁ ≤ 4 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) := by
    calc T₁ ≤ (1 + outTheta LP π) / outTheta LP π * ((1 + cs.lam) / cs.lam) / (4 : ℝ) ^ k *
              ∑ ω : PsiCfg P k (TC.Dat k), ‖v ω‖ ^ 2 :=
            corrTerm1_le P π hθ_pos hlam_pos hD hE v
      _ ≤ 4 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * (pi_x + ε) :=
            mul_le_mul hcoef13 hv_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 4 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) := by ring
  have hT₃_le : T₃ ≤ 4 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) := by
    calc T₃ ≤ (1 + outTheta LP π) / outTheta LP π * ((1 + cs.lam) / cs.lam) / (4 : ℝ) ^ k *
              ∑ ω : PsiCfg P k (TC.Dat k), ‖v ω‖ ^ 2 :=
            corrTerm3_le P π hθ_pos hlam_pos hD hE v
      _ ≤ 4 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * (pi_x + ε) :=
            mul_le_mul hcoef13 hv_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 4 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) := by ring
  have hbra := sum_normSq_braFO_le P hPB LP S hCount π θ
  have hy_le_N : y ≤ (4 : ℝ) ^ k := by
    have h1 : y ≤ LP.c := by cases π <;> simp [y, outLen, LP.β_le_c]
    have h2 : LP.c ≤ (2 : ℝ) ^ k := by
      have hc := LP.c_le; have hα := cs.α_le_one; have hn0 : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      nlinarith
    have h3 : (2 : ℝ) ^ k ≤ (4 : ℝ) ^ k := by
      rw [← two_pow_sq_eq_four_pow_ord k]
      have hn1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := by linarith [LP.two_le_n]
      nlinarith
    exact (h1.trans h2).trans h3
  have hlam_inv : 1 / cs.lam ≤ 1 / cs.lam ^ 2 :=
    one_div_le_one_div_of_le (pow_pos hlam_pos 2) (by nlinarith)
  have hT₂_le : T₂ ≤ 528 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) +
      16 / cs.lam * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by
    have hstep1 : T₂ ≤ 8 * y / (cs.lam * (4 : ℝ) ^ k) *
        (66 * (pi_x + ε) + 2 * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) := by
      refine (corrTerm2_le_sum_braFO P π hθ_pos hlam_pos.le hD hE v).trans ?_
      refine mul_le_mul hcoef2 (hbra.trans (by linarith))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hpart1 : 8 * y / (cs.lam * (4 : ℝ) ^ k) * (66 * (pi_x + ε)) ≤
        528 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) := by
      have heq1 : 8 * y / (cs.lam * (4 : ℝ) ^ k) * (66 * (pi_x + ε)) =
          (1 / cs.lam) * (528 * y * (pi_x + ε) / (4 : ℝ) ^ k) := by ring
      have heq2 : 528 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) =
          (1 / cs.lam ^ 2) * (528 * y * (pi_x + ε) / (4 : ℝ) ^ k) := by ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_right hlam_inv (by positivity)
    have hpart2 : 8 * y / (cs.lam * (4 : ℝ) ^ k) *
          (2 * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) ≤
        16 / cs.lam * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by
      have hyN : y / (4 : ℝ) ^ k ≤ 1 := (div_le_one hN_pos).mpr hy_le_N
      have heq : 8 * y / (cs.lam * (4 : ℝ) ^ k) *
            (2 * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) =
          (y / (4 : ℝ) ^ k) * (16 / cs.lam * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) := by
        ring
      rw [heq]
      exact mul_le_of_le_one_left (by positivity) hyN
    linarith
  calc |-T₁ - T₂ + T₃|
      ≤ T₁ + T₂ + T₃ := habs
    _ ≤ 4 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) +
          (528 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) +
            16 / cs.lam * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) +
          4 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) := by linarith
    _ = 536 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) +
          16 / cs.lam * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by ring

/-- Simplified `π_x` bound on the three correction terms under `nOrd cs ≤ 2^k` and `ε ≤ π_x`,
using `LAppOrderedMass.sum_normSq_braFO_le_pi` (`1080 = 8 + 8 + 8 * 133`). -/
theorem corrections_le_pi [NeZero D] (hPB : PortBound) {cs : TC.LowConsts}
    (LP : TC.LowParams cs k) (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB)
    (hn : nOrd cs ≤ 2 ^ k) {ε : ℝ} (π : Bool) (θ : LC.Theta1 k (TC.Dat k))
    (hε : P.error (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
        (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso)
        (TC.krausOf_complete (LC.boxA1_iso S
          ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
          ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩ θ))
        (TC.krausOf_complete (LC.boxB1_iso S
          ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
          ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
          ⟨LP.r_pos.le, LP.r_le⟩ θ)) ≤ ε)
    (hε_le : ε ≤ LP.pi (if π then LP.β else LP.c))
    {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1) :
    let v := ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ
    |-(corrTerm1 P π (outTheta LP π) cs.lam D₀ E₀ v) -
        corrTerm2 P π (outTheta LP π) cs.lam D₀ E₀ v +
        corrTerm3 P π (outTheta LP π) cs.lam D₀ E₀ v| ≤
      1080 * outLen LP π / (cs.lam ^ 2 * (4 : ℝ) ^ k) * LP.pi (if π then LP.β else LP.c) := by
  intro v
  set T₁ := corrTerm1 P π (outTheta LP π) cs.lam D₀ E₀ v
  set T₂ := corrTerm2 P π (outTheta LP π) cs.lam D₀ E₀ v
  set T₃ := corrTerm3 P π (outTheta LP π) cs.lam D₀ E₀ v
  set y := outLen LP π
  set pi_x := LP.pi (if π then LP.β else LP.c)
  have hθ_pos := outTheta_pos LP π
  have hlam_pos := cs.lam_pos
  have hlam_le := cs.lam_le_one
  have hy_pos := outLen_pos LP π
  have hN_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hpi0 : 0 ≤ pi_x := (LP.pi_pos (by cases π <;> simp [LP.β_pos, LP.c_pos])).le
  have hT₁0 : 0 ≤ T₁ := corrTerm1_nonneg P π hθ_pos.le hlam_pos.le D₀ E₀ v
  have hT₂0 : 0 ≤ T₂ := corrTerm2_nonneg P π hθ_pos.le hlam_pos.le D₀ E₀ v
  have hT₃0 : 0 ≤ T₃ := corrTerm3_nonneg P π hθ_pos.le hlam_pos.le D₀ E₀ v
  have habs : |-T₁ - T₂ + T₃| ≤ T₁ + T₂ + T₃ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcoef13 : (1 + outTheta LP π) / outTheta LP π * ((1 + cs.lam) / cs.lam) / (4 : ℝ) ^ k ≤
      4 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) := by
    have hmul := mul_le_mul (one_add_outTheta_div_le LP π) (one_add_lam_div_le hlam_pos hlam_le)
      (by positivity) (by positivity)
    refine (div_le_div_of_nonneg_right hmul hN_pos.le).trans_eq ?_
    field_simp [hlam_pos.ne', hN_pos.ne']; ring
  have hcoef2 : (1 + outTheta LP π) / outTheta LP π * (1 + cs.lam) ^ 2 / (4 : ℝ) ^ k ≤
      8 * y / (cs.lam * (4 : ℝ) ^ k) := by
    have hmul := mul_le_mul (one_add_outTheta_div_le LP π)
      (one_add_lam_sq_le hlam_pos.le hlam_le) (by positivity) (by positivity)
    refine (div_le_div_of_nonneg_right hmul hN_pos.le).trans_eq ?_
    field_simp [hlam_pos.ne', hN_pos.ne']; ring
  have hv_le : ∑ ω : PsiCfg P k (TC.Dat k), ‖v ω‖ ^ 2 ≤ 2 * pi_x :=
    (ord_path0_mass_le P LP S π θ hε).trans (by linarith)
  have hT₁_le : T₁ ≤ 8 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * pi_x := by
    calc T₁ ≤ (1 + outTheta LP π) / outTheta LP π * ((1 + cs.lam) / cs.lam) / (4 : ℝ) ^ k *
              ∑ ω : PsiCfg P k (TC.Dat k), ‖v ω‖ ^ 2 :=
            corrTerm1_le P π hθ_pos hlam_pos hD hE v
      _ ≤ 4 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * (2 * pi_x) :=
            mul_le_mul hcoef13 hv_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 8 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * pi_x := by ring
  have hT₃_le : T₃ ≤ 8 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * pi_x := by
    calc T₃ ≤ (1 + outTheta LP π) / outTheta LP π * ((1 + cs.lam) / cs.lam) / (4 : ℝ) ^ k *
              ∑ ω : PsiCfg P k (TC.Dat k), ‖v ω‖ ^ 2 :=
            corrTerm3_le P π hθ_pos hlam_pos hD hE v
      _ ≤ 4 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * (2 * pi_x) :=
            mul_le_mul hcoef13 hv_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 8 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * pi_x := by ring
  have hbra_pi : ∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k (TC.Dat k),
        ‖(braFO P k (TC.Dat k) s *ᵥ v) ω'‖ ^ 2 ≤ 133 * pi_x :=
    sum_normSq_braFO_le_pi P hPB LP S hCount hn π θ hε hε_le
  have hlam_inv : 1 / cs.lam ≤ 1 / cs.lam ^ 2 :=
    one_div_le_one_div_of_le (pow_pos hlam_pos 2) (by nlinarith)
  have hT₂_le : T₂ ≤ 1064 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * pi_x := by
    have hstep1 : T₂ ≤ 8 * y / (cs.lam * (4 : ℝ) ^ k) * (133 * pi_x) :=
      (corrTerm2_le_sum_braFO P π hθ_pos hlam_pos.le hD hE v).trans
        (mul_le_mul hcoef2 hbra_pi
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    refine hstep1.trans ?_
    have heq1 : 8 * y / (cs.lam * (4 : ℝ) ^ k) * (133 * pi_x) =
        (1 / cs.lam) * (1064 * y / (4 : ℝ) ^ k * pi_x) := by ring
    have heq2 : 1064 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * pi_x =
        (1 / cs.lam ^ 2) * (1064 * y / (4 : ℝ) ^ k * pi_x) := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_right hlam_inv (by positivity)
  calc |-T₁ - T₂ + T₃|
      ≤ T₁ + T₂ + T₃ := habs
    _ ≤ 8 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * pi_x +
          1064 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * pi_x +
          8 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * pi_x := by linarith
    _ = 1080 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * pi_x := by ring

/-- Turning a retained-weight lower bound (`eq:retained`) into a centered-mean lower bound for any
entrywise-continuous contraction pair `(D_op, E_op)`. -/
theorem mean_ge_of_retained [NeZero D] (hPB : PortBound) {cs : TC.LowConsts}
    (LP : TC.LowParams cs k) (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB)
    (hn : nMean cs ≤ 2 ^ k) {ε : ℝ} (π : Bool)
    (hε : ∀ θ : LC.Theta1 k (TC.Dat k),
      P.error (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
        (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso)
        (TC.krausOf_complete (LC.boxA1_iso S
          ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
          ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩ θ))
        (TC.krausOf_complete (LC.boxB1_iso S
          ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
          ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
          ⟨LP.r_pos.le, LP.r_le⟩ θ)) ≤ ε)
    (hε_le : ε ≤ LP.pi (if π then LP.β else LP.c))
    (D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
    (hD : ∀ θ, ‖D_op θ‖ ≤ 1) (hE : ∀ θ, ‖E_op θ‖ ≤ 1)
    (hD_cont : ∀ i j, Continuous fun θ => D_op θ i j)
    (hE_cont : ∀ i j, Continuous fun θ => E_op θ i j)
    (hret : c3Ret * LP.pi (if π then LP.β else LP.c) ≤
      ∫ θ, ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        (if s < t then
          (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
            ((Qs P k (TC.Dat k) s *
              Bt P k (TC.Dat k) π (outTheta LP π) (D_op θ) t *
              Est P k (TC.Dat k) π cs.lam (E_op θ) s t) *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
         else 0) ∂LC.mu1 k (TC.Dat k)) :
    c4Mean * LP.pi (if π then LP.β else LP.c) ≤
      ∫ θ, (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
        (Mlow P k (TC.Dat k) π (outTheta LP π) cs.lam (D_op θ) (E_op θ) *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
        ∂LC.mu1 k (TC.Dat k) := by
  set pi_x := LP.pi (if π then LP.β else LP.c)
  have hpi0 : 0 ≤ pi_x := (LP.pi_pos (by cases π <;> simp [LP.β_pos, LP.c_pos])).le
  have hψ_cont : Continuous fun θ : LC.Theta1 k (TC.Dat k) =>
      ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ :=
    continuous_ψ P S _ _ _ _ _ π
  have hret_int : Integrable (fun θ : LC.Theta1 k (TC.Dat k) =>
      ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        if s < t then
          (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
            ((Qs P k (TC.Dat k) s *
              Bt P k (TC.Dat k) π (outTheta LP π) (D_op θ) t *
              Est P k (TC.Dat k) π cs.lam (E_op θ) s t) *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
        else 0) (LC.mu1 k (TC.Dat k)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ => ?_
    split_ifs
    · refine LAppMeanLowAux.continuous_re_quad _ _ hψ_cont fun i j => ?_
      simp_rw [Matrix.mul_apply]
      refine continuous_finsetSum _ fun m _ => ?_
      have hmid : Continuous fun θ : LC.Theta1 k (TC.Dat k) =>
          (Qs P k (TC.Dat k) s * Bt P k (TC.Dat k) π (outTheta LP π) (D_op θ) t) i m := by
        simp_rw [Matrix.mul_apply]
        exact continuous_finsetSum _ fun m' _ =>
          continuous_const.mul
            (LAppMeanLowAux.continuous_Bt_entry P π (outTheta LP π) D_op hD_cont t m' m)
      exact hmid.mul (LAppMeanLowAux.continuous_Est_entry P π cs.lam E_op hE_cont s t m j)
    · exact continuous_const
  have hM_int : Integrable (fun θ : LC.Theta1 k (TC.Dat k) =>
      (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
        (Mlow P k (TC.Dat k) π (outTheta LP π) cs.lam (D_op θ) (E_op θ) *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re)
      (LC.mu1 k (TC.Dat k)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine LAppMeanLowAux.continuous_re_quad _ _ hψ_cont fun i j => ?_
    unfold Mlow
    simp only [Matrix.sum_apply]
    refine continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ => ?_
    split_ifs
    · simp_rw [Matrix.mul_apply]
      refine continuous_finsetSum _ fun m _ => ?_
      have hmid : Continuous fun θ : LC.Theta1 k (TC.Dat k) =>
          (((psiRegs P k (TC.Dat k)).bellAt .out (Oreg s) - (4 ^ k : ℂ)⁻¹ • 1) *
            Bt P k (TC.Dat k) π (outTheta LP π) (D_op θ) t) i m := by
        simp_rw [Matrix.mul_apply]
        exact continuous_finsetSum _ fun m' _ =>
          continuous_const.mul
            (LAppMeanLowAux.continuous_Bt_entry P π (outTheta LP π) D_op hD_cont t m' m)
      have hsub : Continuous fun θ : LC.Theta1 k (TC.Dat k) =>
          (Est P k (TC.Dat k) π cs.lam (E_op θ) s t -
            (psiRegs P k (TC.Dat k)).avAt (Oreg t) (Est P k (TC.Dat k) π cs.lam (E_op θ) s t)) m j := by
        simp only [Matrix.sub_apply]
        exact (LAppMeanLowAux.continuous_Est_entry P π cs.lam E_op hE_cont s t m j).sub
          (LAppMeanLowAux.continuous_avOut_Est_entry P π cs.lam E_op hE_cont s t m j)
      exact hmid.mul hsub
    · exact continuous_const
  have hpt : ∀ θ : LC.Theta1 k (TC.Dat k),
      (∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        if s < t then
          (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
            ((Qs P k (TC.Dat k) s *
              Bt P k (TC.Dat k) π (outTheta LP π) (D_op θ) t *
              Est P k (TC.Dat k) π cs.lam (E_op θ) s t) *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
        else 0) - c4Mean * pi_x ≤
      (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
        (Mlow P k (TC.Dat k) π (outTheta LP π) cs.lam (D_op θ) (E_op θ) *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re := by
    intro θ
    rw [re_inner_Mlow_eq]
    have hcorr := corrections_le_pi P hPB LP S hCount ((nOrd_le_nMean cs).trans hn) π θ
      (hε θ) hε_le (hD θ) (hE θ)
    have hlo := (abs_le.mp hcorr).1
    have herr := mul_le_mul_of_nonneg_right (meanErr_le_c4Mean LP hn π) hpi0
    linarith
  have hint := integral_mono (hret_int.sub (integrable_const _)) hM_int hpt
  simp only [Pi.sub_apply] at hint
  rw [integral_sub hret_int (integrable_const _), integral_const, probReal_univ, one_smul] at hint
  rw [c4Mean_eq] at hint ⊢
  linarith

end Bounds

/-! ### Main theorems (`[L21]`, Lemma 9 mean lower bound) -/

section Main

open scoped Matrix.Norms.L2Operator

/-- **Plan `mean_ge`** (`[L21]`): for `4 C_s⁴ γ² ≤ 1/64`, `lam ≤ retLamMax`, `α ≤ retAlphaMax`,
`nMean cs ≤ 2^k` and `ε ≤ c0Ord * LP.score` on the regime-1 family, there is an order `π` and
`(D_op, E_op) ∈ {(D_Y, 1), (D_X, D_Z)}` (the exact witness of `LAppRetained.retained`) with
`c₄ * π_{last(π)} ≤ 𝔼 Re ⟨ψ_π | Mlow | ψ_π⟩`. -/
theorem mean_ge {D k : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hPB : PortBound)
    {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S : TC.Sectors k D)
    (hCount : P.CountLE LP.mA LP.mB)
    (hγ : 4 * Cs ^ 4 * cs.γ ^ 2 ≤ 1 / 64)
    (hlam : cs.lam ≤ retLamMax) (hα : cs.α ≤ retAlphaMax)
    (hn : nMean cs ≤ 2 ^ k) {ε : ℝ}
    (hε : ∀ θ : LC.Theta1 k (TC.Dat k),
      P.error (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
        (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso)
        (TC.krausOf_complete (LC.boxA1_iso S
          ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
          ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩ θ))
        (TC.krausOf_complete (LC.boxB1_iso S
          ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
          ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
          ⟨LP.r_pos.le, LP.r_le⟩ θ)) ≤ ε)
    (hsmall : ε ≤ c0Ord * LP.score) :
    ∃ π : Bool, ∃ D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k),
      ((π = true ∧ D_op = (fun θ => TC.defect θ.Yh) ∧ E_op = fun _ => 1) ∨
       (π = false ∧ D_op = (fun θ => TC.defect θ.Xh) ∧ E_op = fun θ => TC.defect θ.Zh)) ∧
      c4Mean * LP.pi (if π then LP.β else LP.c) ≤
        ∫ θ, (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
          (Mlow P k (TC.Dat k) π (outTheta LP π) cs.lam (D_op θ) (E_op θ) *ᵥ
            ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
          ∂LC.mu1 k (TC.Dat k) := by
  obtain ⟨π, D_op, E_op, hDE, hret⟩ :=
    retained P hPB LP S hCount hγ hlam hα ((nRet_le_nMean cs).trans hn) hε hsmall
  refine ⟨π, D_op, E_op, hDE, ?_⟩
  have hD_norm : ∀ θ, ‖D_op θ‖ ≤ 1 := fun θ => by
    rcases hDE with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact TC.norm_defect_le _
  have hE_norm : ∀ θ, ‖E_op θ‖ ≤ 1 := fun θ => by
    rcases hDE with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact TC.norm_one_le
    · exact TC.norm_defect_le _
  have hD_cont : ∀ i j, Continuous fun θ => D_op θ i j := fun i j => by
    have hD : Continuous D_op := by
      rcases hDE with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact TC.continuous_defect.comp continuous_fst.snd.fst
      · exact TC.continuous_defect.comp continuous_fst.fst
    exact (continuous_apply j).comp ((continuous_apply i).comp hD)
  have hE_cont : ∀ i j, Continuous fun θ => E_op θ i j := fun i j => by
    have hE : Continuous E_op := by
      rcases hDE with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact continuous_const
      · exact TC.continuous_defect.comp continuous_fst.snd.snd
    exact (continuous_apply j).comp ((continuous_apply i).comp hE)
  have hε_le : ε ≤ LP.pi (if π then LP.β else LP.c) := by
    have hsc_pos : 0 < LP.score := by
      rw [TC.LowParams.score]
      exact mul_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (LP.pi_pos LP.β_pos) (LP.pi_pos LP.c_pos)))
        (LP.η_pos LP.β_pos)) (LP.η_pos LP.c_pos)
    have hmin := (hsmall.trans (by nlinarith [c0Ord_le_one, hsc_pos])).trans (score_le_min_pi LP)
    cases π
    · exact hmin.trans (min_le_right _ _)
    · exact hmin.trans (min_le_left _ _)
  exact mean_ge_of_retained P hPB LP S hCount hn π hε hε_le D_op E_op hD_norm hE_norm
    hD_cont hE_cont hret

/-- Output-space form of `mean_ge`, stated directly with `wLow` and `MlowOut` (matching
`TCInterfaces.LowTest2.mean` in `LAppLemma9`). -/
theorem mean_ge_out {D k : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hPB : PortBound)
    {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S : TC.Sectors k D)
    (hCount : P.CountLE LP.mA LP.mB)
    (hγ : 4 * Cs ^ 4 * cs.γ ^ 2 ≤ 1 / 64)
    (hlam : cs.lam ≤ retLamMax) (hα : cs.α ≤ retAlphaMax)
    (hn : nMean cs ≤ 2 ^ k) {ε : ℝ}
    (hε : ∀ θ : LC.Theta1 k (TC.Dat k),
      P.error (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
        (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso)
        (TC.krausOf_complete (LC.boxA1_iso S
          ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
          ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩ θ))
        (TC.krausOf_complete (LC.boxB1_iso S
          ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
          ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
          ⟨LP.r_pos.le, LP.r_le⟩ θ)) ≤ ε)
    (hsmall : ε ≤ c0Ord * LP.score) :
    ∃ π : Bool, ∃ D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k),
      ((π = true ∧ D_op = (fun θ => TC.defect θ.Yh) ∧ E_op = fun _ => 1) ∨
       (π = false ∧ D_op = (fun θ => TC.defect θ.Xh) ∧ E_op = fun θ => TC.defect θ.Zh)) ∧
      c4Mean * LP.pi (if π then LP.β else LP.c) ≤
        ∫ θ, (star (wLow P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
          (MlowOut P S π (outTheta LP π) cs.lam (D_op θ) (E_op θ) *ᵥ
            wLow P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
          ∂LC.mu1 k (TC.Dat k) := by
  obtain ⟨π, D_op, E_op, hDE, hmean⟩ := mean_ge P hPB LP S hCount hγ hlam hα hn hε hsmall
  refine ⟨π, D_op, E_op, hDE, ?_⟩
  simpa only [inner_wLow_MlowOut_eq_psi_Mlow] using hmean

/-- Wrapper for `mean_ge` from `P.ErrLE ε` (R21). -/
theorem mean_ge_of_errLE {D k : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hPB : PortBound)
    {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S : TC.Sectors k D)
    (hCount : P.CountLE LP.mA LP.mB)
    (hγ : 4 * Cs ^ 4 * cs.γ ^ 2 ≤ 1 / 64)
    (hlam : cs.lam ≤ retLamMax) (hα : cs.α ≤ retAlphaMax)
    (hn : nMean cs ≤ 2 ^ k) {ε : ℝ}
    (hP : P.ErrLE ε) (hsmall : ε ≤ c0Ord * LP.score) :
    ∃ π : Bool, ∃ D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k),
      ((π = true ∧ D_op = (fun θ => TC.defect θ.Yh) ∧ E_op = fun _ => 1) ∨
       (π = false ∧ D_op = (fun θ => TC.defect θ.Xh) ∧ E_op = fun θ => TC.defect θ.Zh)) ∧
      c4Mean * LP.pi (if π then LP.β else LP.c) ≤
        ∫ θ, (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
          (Mlow P k (TC.Dat k) π (outTheta LP π) cs.lam (D_op θ) (E_op θ) *ᵥ
            ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
          ∂LC.mu1 k (TC.Dat k) :=
  mean_ge P hPB LP S hCount hγ hlam hα hn (fun _ => hP _ _ _ _) hsmall

/-- Wrapper for `mean_ge_out` from `P.ErrLE ε` (R21). -/
theorem mean_ge_out_of_errLE {D k : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hPB : PortBound)
    {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S : TC.Sectors k D)
    (hCount : P.CountLE LP.mA LP.mB)
    (hγ : 4 * Cs ^ 4 * cs.γ ^ 2 ≤ 1 / 64)
    (hlam : cs.lam ≤ retLamMax) (hα : cs.α ≤ retAlphaMax)
    (hn : nMean cs ≤ 2 ^ k) {ε : ℝ}
    (hP : P.ErrLE ε) (hsmall : ε ≤ c0Ord * LP.score) :
    ∃ π : Bool, ∃ D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k),
      ((π = true ∧ D_op = (fun θ => TC.defect θ.Yh) ∧ E_op = fun _ => 1) ∨
       (π = false ∧ D_op = (fun θ => TC.defect θ.Xh) ∧ E_op = fun θ => TC.defect θ.Zh)) ∧
      c4Mean * LP.pi (if π then LP.β else LP.c) ≤
        ∫ θ, (star (wLow P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
          (MlowOut P S π (outTheta LP π) cs.lam (D_op θ) (E_op θ) *ᵥ
            wLow P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
          ∂LC.mu1 k (TC.Dat k) :=
  mean_ge_out P hPB LP S hCount hγ hlam hα hn (fun _ => hP _ _ _ _) hsmall

/-- Path-0 version of `corrections_le`. -/
theorem corrections_le_of_pathZero {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hPB : PortBound) {cs : TC.LowConsts}
    (LP : TC.LowParams cs k) (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB) {ε : ℝ}
    (π : Bool) (θ : LC.Theta1 k (TC.Dat k))
    (hε : PathZeroErrLE P S
      (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
      (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso)
      (TC.krausOf_complete (LC.boxA1_iso S
        ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
        ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩ θ))
      (TC.krausOf_complete (LC.boxB1_iso S
        ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
        ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
        ⟨LP.r_pos.le, LP.r_le⟩ θ)) ε)
    {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1) :
    let v := ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ
    |-(corrTerm1 P π (outTheta LP π) cs.lam D₀ E₀ v) -
        corrTerm2 P π (outTheta LP π) cs.lam D₀ E₀ v +
        corrTerm3 P π (outTheta LP π) cs.lam D₀ E₀ v| ≤
      536 * outLen LP π * (LP.pi (if π then LP.β else LP.c) + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) +
        16 / cs.lam * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by
  intro v
  set T₁ := corrTerm1 P π (outTheta LP π) cs.lam D₀ E₀ v
  set T₂ := corrTerm2 P π (outTheta LP π) cs.lam D₀ E₀ v
  set T₃ := corrTerm3 P π (outTheta LP π) cs.lam D₀ E₀ v
  set y := outLen LP π
  set pi_x := LP.pi (if π then LP.β else LP.c)
  have hθ_pos := outTheta_pos LP π
  have hlam_pos := cs.lam_pos
  have hlam_le := cs.lam_le_one
  have hy_pos := outLen_pos LP π
  have hN_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hT₁0 : 0 ≤ T₁ := corrTerm1_nonneg P π hθ_pos.le hlam_pos.le D₀ E₀ v
  have hT₂0 : 0 ≤ T₂ := corrTerm2_nonneg P π hθ_pos.le hlam_pos.le D₀ E₀ v
  have hT₃0 : 0 ≤ T₃ := corrTerm3_nonneg P π hθ_pos.le hlam_pos.le D₀ E₀ v
  have habs : |-T₁ - T₂ + T₃| ≤ T₁ + T₂ + T₃ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcoef13 : (1 + outTheta LP π) / outTheta LP π * ((1 + cs.lam) / cs.lam) / (4 : ℝ) ^ k ≤
      4 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) := by
    have hmul := mul_le_mul (one_add_outTheta_div_le LP π) (one_add_lam_div_le hlam_pos hlam_le)
      (by positivity) (by positivity)
    refine (div_le_div_of_nonneg_right hmul hN_pos.le).trans_eq ?_
    field_simp [hlam_pos.ne', hN_pos.ne']; ring
  have hcoef2 : (1 + outTheta LP π) / outTheta LP π * (1 + cs.lam) ^ 2 / (4 : ℝ) ^ k ≤
      8 * y / (cs.lam * (4 : ℝ) ^ k) := by
    have hmul := mul_le_mul (one_add_outTheta_div_le LP π)
      (one_add_lam_sq_le hlam_pos.le hlam_le) (by positivity) (by positivity)
    refine (div_le_div_of_nonneg_right hmul hN_pos.le).trans_eq ?_
    field_simp [hlam_pos.ne', hN_pos.ne']; ring
  have hv_le : ∑ ω : PsiCfg P k (TC.Dat k), ‖v ω‖ ^ 2 ≤ pi_x + ε :=
    ord_path0_mass_le_of_pathZero P LP S π θ hε
  have hpiε0 : 0 ≤ pi_x + ε := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hv_le
  have hT₁_le : T₁ ≤ 4 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) := by
    calc T₁ ≤ (1 + outTheta LP π) / outTheta LP π * ((1 + cs.lam) / cs.lam) / (4 : ℝ) ^ k *
              ∑ ω : PsiCfg P k (TC.Dat k), ‖v ω‖ ^ 2 :=
            corrTerm1_le P π hθ_pos hlam_pos hD hE v
      _ ≤ 4 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * (pi_x + ε) :=
            mul_le_mul hcoef13 hv_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 4 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) := by ring
  have hT₃_le : T₃ ≤ 4 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) := by
    calc T₃ ≤ (1 + outTheta LP π) / outTheta LP π * ((1 + cs.lam) / cs.lam) / (4 : ℝ) ^ k *
              ∑ ω : PsiCfg P k (TC.Dat k), ‖v ω‖ ^ 2 :=
            corrTerm3_le P π hθ_pos hlam_pos hD hE v
      _ ≤ 4 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * (pi_x + ε) :=
            mul_le_mul hcoef13 hv_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 4 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) := by ring
  have hbra := sum_normSq_braFO_le P hPB LP S hCount π θ
  have hy_le_N : y ≤ (4 : ℝ) ^ k := by
    have h1 : y ≤ LP.c := by cases π <;> simp [y, outLen, LP.β_le_c]
    have h2 : LP.c ≤ (2 : ℝ) ^ k := by
      have hc := LP.c_le; have hα := cs.α_le_one; have hn0 : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      nlinarith
    have h3 : (2 : ℝ) ^ k ≤ (4 : ℝ) ^ k := by
      rw [← two_pow_sq_eq_four_pow_ord k]
      have hn1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := by linarith [LP.two_le_n]
      nlinarith
    exact (h1.trans h2).trans h3
  have hlam_inv : 1 / cs.lam ≤ 1 / cs.lam ^ 2 :=
    one_div_le_one_div_of_le (pow_pos hlam_pos 2) (by nlinarith)
  have hT₂_le : T₂ ≤ 528 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) +
      16 / cs.lam * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by
    have hstep1 : T₂ ≤ 8 * y / (cs.lam * (4 : ℝ) ^ k) *
        (66 * (pi_x + ε) + 2 * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) := by
      refine (corrTerm2_le_sum_braFO P π hθ_pos hlam_pos.le hD hE v).trans ?_
      refine mul_le_mul hcoef2 (hbra.trans (by linarith))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hpart1 : 8 * y / (cs.lam * (4 : ℝ) ^ k) * (66 * (pi_x + ε)) ≤
        528 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) := by
      have heq1 : 8 * y / (cs.lam * (4 : ℝ) ^ k) * (66 * (pi_x + ε)) =
          (1 / cs.lam) * (528 * y * (pi_x + ε) / (4 : ℝ) ^ k) := by ring
      have heq2 : 528 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) =
          (1 / cs.lam ^ 2) * (528 * y * (pi_x + ε) / (4 : ℝ) ^ k) := by ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_right hlam_inv (by positivity)
    have hpart2 : 8 * y / (cs.lam * (4 : ℝ) ^ k) *
          (2 * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) ≤
        16 / cs.lam * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by
      have hyN : y / (4 : ℝ) ^ k ≤ 1 := (div_le_one hN_pos).mpr hy_le_N
      have heq : 8 * y / (cs.lam * (4 : ℝ) ^ k) *
            (2 * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) =
          (y / (4 : ℝ) ^ k) * (16 / cs.lam * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) := by
        ring
      rw [heq]
      exact mul_le_of_le_one_left (by positivity) hyN
    linarith
  calc |-T₁ - T₂ + T₃|
      ≤ T₁ + T₂ + T₃ := habs
    _ ≤ 4 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) +
          (528 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) +
            16 / cs.lam * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) +
          4 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) := by linarith
    _ = 536 * y * (pi_x + ε) / (cs.lam ^ 2 * (4 : ℝ) ^ k) +
          16 / cs.lam * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by ring

/-- Path-0 version of `corrections_le_pi`. -/
theorem corrections_le_pi_of_pathZero {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hPB : PortBound) {cs : TC.LowConsts}
    (LP : TC.LowParams cs k) (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB)
    (hn : nOrd cs ≤ 2 ^ k) {ε : ℝ} (π : Bool) (θ : LC.Theta1 k (TC.Dat k))
    (hε : PathZeroErrLE P S
      (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
      (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso)
      (TC.krausOf_complete (LC.boxA1_iso S
        ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
        ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩ θ))
      (TC.krausOf_complete (LC.boxB1_iso S
        ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
        ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
        ⟨LP.r_pos.le, LP.r_le⟩ θ)) ε)
    (hε_le : ε ≤ LP.pi (if π then LP.β else LP.c))
    {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1) :
    let v := ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ
    |-(corrTerm1 P π (outTheta LP π) cs.lam D₀ E₀ v) -
        corrTerm2 P π (outTheta LP π) cs.lam D₀ E₀ v +
        corrTerm3 P π (outTheta LP π) cs.lam D₀ E₀ v| ≤
      1080 * outLen LP π / (cs.lam ^ 2 * (4 : ℝ) ^ k) * LP.pi (if π then LP.β else LP.c) := by
  intro v
  set T₁ := corrTerm1 P π (outTheta LP π) cs.lam D₀ E₀ v
  set T₂ := corrTerm2 P π (outTheta LP π) cs.lam D₀ E₀ v
  set T₃ := corrTerm3 P π (outTheta LP π) cs.lam D₀ E₀ v
  set y := outLen LP π
  set pi_x := LP.pi (if π then LP.β else LP.c)
  have hθ_pos := outTheta_pos LP π
  have hlam_pos := cs.lam_pos
  have hlam_le := cs.lam_le_one
  have hy_pos := outLen_pos LP π
  have hN_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hpi0 : 0 ≤ pi_x := (LP.pi_pos (by cases π <;> simp [LP.β_pos, LP.c_pos])).le
  have hT₁0 : 0 ≤ T₁ := corrTerm1_nonneg P π hθ_pos.le hlam_pos.le D₀ E₀ v
  have hT₂0 : 0 ≤ T₂ := corrTerm2_nonneg P π hθ_pos.le hlam_pos.le D₀ E₀ v
  have hT₃0 : 0 ≤ T₃ := corrTerm3_nonneg P π hθ_pos.le hlam_pos.le D₀ E₀ v
  have habs : |-T₁ - T₂ + T₃| ≤ T₁ + T₂ + T₃ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcoef13 : (1 + outTheta LP π) / outTheta LP π * ((1 + cs.lam) / cs.lam) / (4 : ℝ) ^ k ≤
      4 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) := by
    have hmul := mul_le_mul (one_add_outTheta_div_le LP π) (one_add_lam_div_le hlam_pos hlam_le)
      (by positivity) (by positivity)
    refine (div_le_div_of_nonneg_right hmul hN_pos.le).trans_eq ?_
    field_simp [hlam_pos.ne', hN_pos.ne']; ring
  have hcoef2 : (1 + outTheta LP π) / outTheta LP π * (1 + cs.lam) ^ 2 / (4 : ℝ) ^ k ≤
      8 * y / (cs.lam * (4 : ℝ) ^ k) := by
    have hmul := mul_le_mul (one_add_outTheta_div_le LP π)
      (one_add_lam_sq_le hlam_pos.le hlam_le) (by positivity) (by positivity)
    refine (div_le_div_of_nonneg_right hmul hN_pos.le).trans_eq ?_
    field_simp [hlam_pos.ne', hN_pos.ne']; ring
  have hv_le : ∑ ω : PsiCfg P k (TC.Dat k), ‖v ω‖ ^ 2 ≤ 2 * pi_x :=
    (ord_path0_mass_le_of_pathZero P LP S π θ hε).trans (by linarith)
  have hT₁_le : T₁ ≤ 8 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * pi_x := by
    calc T₁ ≤ (1 + outTheta LP π) / outTheta LP π * ((1 + cs.lam) / cs.lam) / (4 : ℝ) ^ k *
              ∑ ω : PsiCfg P k (TC.Dat k), ‖v ω‖ ^ 2 :=
            corrTerm1_le P π hθ_pos hlam_pos hD hE v
      _ ≤ 4 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * (2 * pi_x) :=
            mul_le_mul hcoef13 hv_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 8 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * pi_x := by ring
  have hT₃_le : T₃ ≤ 8 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * pi_x := by
    calc T₃ ≤ (1 + outTheta LP π) / outTheta LP π * ((1 + cs.lam) / cs.lam) / (4 : ℝ) ^ k *
              ∑ ω : PsiCfg P k (TC.Dat k), ‖v ω‖ ^ 2 :=
            corrTerm3_le P π hθ_pos hlam_pos hD hE v
      _ ≤ 4 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * (2 * pi_x) :=
            mul_le_mul hcoef13 hv_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 8 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * pi_x := by ring
  have hbra_pi : ∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k (TC.Dat k),
        ‖(braFO P k (TC.Dat k) s *ᵥ v) ω'‖ ^ 2 ≤ 133 * pi_x :=
    sum_normSq_braFO_le_pi_of_pathZero P hPB LP S hCount hn π θ hε hε_le
  have hlam_inv : 1 / cs.lam ≤ 1 / cs.lam ^ 2 :=
    one_div_le_one_div_of_le (pow_pos hlam_pos 2) (by nlinarith)
  have hT₂_le : T₂ ≤ 1064 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * pi_x := by
    have hstep1 : T₂ ≤ 8 * y / (cs.lam * (4 : ℝ) ^ k) * (133 * pi_x) :=
      (corrTerm2_le_sum_braFO P π hθ_pos hlam_pos.le hD hE v).trans
        (mul_le_mul hcoef2 hbra_pi
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    refine hstep1.trans ?_
    have heq1 : 8 * y / (cs.lam * (4 : ℝ) ^ k) * (133 * pi_x) =
        (1 / cs.lam) * (1064 * y / (4 : ℝ) ^ k * pi_x) := by ring
    have heq2 : 1064 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * pi_x =
        (1 / cs.lam ^ 2) * (1064 * y / (4 : ℝ) ^ k * pi_x) := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_right hlam_inv (by positivity)
  calc |-T₁ - T₂ + T₃|
      ≤ T₁ + T₂ + T₃ := habs
    _ ≤ 8 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * pi_x +
          1064 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * pi_x +
          8 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * pi_x := by linarith
    _ = 1080 * y / (cs.lam ^ 2 * (4 : ℝ) ^ k) * pi_x := by ring

/-- Path-0 version of `mean_ge_of_retained`. -/
theorem mean_ge_of_retained_of_pathZero {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hPB : PortBound) {cs : TC.LowConsts}
    (LP : TC.LowParams cs k) (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB)
    (hn : nMean cs ≤ 2 ^ k) {ε : ℝ} (π : Bool)
    (hε : ∀ θ : LC.Theta1 k (TC.Dat k),
      PathZeroErrLE P S
        (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
        (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso)
        (TC.krausOf_complete (LC.boxA1_iso S
          ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
          ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩ θ))
        (TC.krausOf_complete (LC.boxB1_iso S
          ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
          ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
          ⟨LP.r_pos.le, LP.r_le⟩ θ)) ε)
    (hε_le : ε ≤ LP.pi (if π then LP.β else LP.c))
    (D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
    (hD : ∀ θ, ‖D_op θ‖ ≤ 1) (hE : ∀ θ, ‖E_op θ‖ ≤ 1)
    (hD_cont : ∀ i j, Continuous fun θ => D_op θ i j)
    (hE_cont : ∀ i j, Continuous fun θ => E_op θ i j)
    (hret : c3Ret * LP.pi (if π then LP.β else LP.c) ≤
      ∫ θ, ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        (if s < t then
          (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
            ((Qs P k (TC.Dat k) s *
              Bt P k (TC.Dat k) π (outTheta LP π) (D_op θ) t *
              Est P k (TC.Dat k) π cs.lam (E_op θ) s t) *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
         else 0) ∂LC.mu1 k (TC.Dat k)) :
    c4Mean * LP.pi (if π then LP.β else LP.c) ≤
      ∫ θ, (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
        (Mlow P k (TC.Dat k) π (outTheta LP π) cs.lam (D_op θ) (E_op θ) *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
        ∂LC.mu1 k (TC.Dat k) := by
  set pi_x := LP.pi (if π then LP.β else LP.c)
  have hpi0 : 0 ≤ pi_x := (LP.pi_pos (by cases π <;> simp [LP.β_pos, LP.c_pos])).le
  have hψ_cont : Continuous fun θ : LC.Theta1 k (TC.Dat k) =>
      ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ :=
    continuous_ψ P S _ _ _ _ _ π
  have hret_int : Integrable (fun θ : LC.Theta1 k (TC.Dat k) =>
      ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        if s < t then
          (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
            ((Qs P k (TC.Dat k) s *
              Bt P k (TC.Dat k) π (outTheta LP π) (D_op θ) t *
              Est P k (TC.Dat k) π cs.lam (E_op θ) s t) *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
        else 0) (LC.mu1 k (TC.Dat k)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ => ?_
    split_ifs
    · refine LAppMeanLowAux.continuous_re_quad _ _ hψ_cont fun i j => ?_
      simp_rw [Matrix.mul_apply]
      refine continuous_finsetSum _ fun m _ => ?_
      have hmid : Continuous fun θ : LC.Theta1 k (TC.Dat k) =>
          (Qs P k (TC.Dat k) s * Bt P k (TC.Dat k) π (outTheta LP π) (D_op θ) t) i m := by
        simp_rw [Matrix.mul_apply]
        exact continuous_finsetSum _ fun m' _ =>
          continuous_const.mul
            (LAppMeanLowAux.continuous_Bt_entry P π (outTheta LP π) D_op hD_cont t m' m)
      exact hmid.mul (LAppMeanLowAux.continuous_Est_entry P π cs.lam E_op hE_cont s t m j)
    · exact continuous_const
  have hM_int : Integrable (fun θ : LC.Theta1 k (TC.Dat k) =>
      (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
        (Mlow P k (TC.Dat k) π (outTheta LP π) cs.lam (D_op θ) (E_op θ) *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re)
      (LC.mu1 k (TC.Dat k)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine LAppMeanLowAux.continuous_re_quad _ _ hψ_cont fun i j => ?_
    unfold Mlow
    simp only [Matrix.sum_apply]
    refine continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ => ?_
    split_ifs
    · simp_rw [Matrix.mul_apply]
      refine continuous_finsetSum _ fun m _ => ?_
      have hmid : Continuous fun θ : LC.Theta1 k (TC.Dat k) =>
          (((psiRegs P k (TC.Dat k)).bellAt .out (Oreg s) - (4 ^ k : ℂ)⁻¹ • 1) *
            Bt P k (TC.Dat k) π (outTheta LP π) (D_op θ) t) i m := by
        simp_rw [Matrix.mul_apply]
        exact continuous_finsetSum _ fun m' _ =>
          continuous_const.mul
            (LAppMeanLowAux.continuous_Bt_entry P π (outTheta LP π) D_op hD_cont t m' m)
      have hsub : Continuous fun θ : LC.Theta1 k (TC.Dat k) =>
          (Est P k (TC.Dat k) π cs.lam (E_op θ) s t -
            (psiRegs P k (TC.Dat k)).avAt (Oreg t) (Est P k (TC.Dat k) π cs.lam (E_op θ) s t)) m j := by
        simp only [Matrix.sub_apply]
        exact (LAppMeanLowAux.continuous_Est_entry P π cs.lam E_op hE_cont s t m j).sub
          (LAppMeanLowAux.continuous_avOut_Est_entry P π cs.lam E_op hE_cont s t m j)
      exact hmid.mul hsub
    · exact continuous_const
  have hpt : ∀ θ : LC.Theta1 k (TC.Dat k),
      (∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        if s < t then
          (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
            ((Qs P k (TC.Dat k) s *
              Bt P k (TC.Dat k) π (outTheta LP π) (D_op θ) t *
              Est P k (TC.Dat k) π cs.lam (E_op θ) s t) *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
        else 0) - c4Mean * pi_x ≤
      (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
        (Mlow P k (TC.Dat k) π (outTheta LP π) cs.lam (D_op θ) (E_op θ) *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re := by
    intro θ
    rw [re_inner_Mlow_eq]
    have hcorr := corrections_le_pi_of_pathZero P hPB LP S hCount ((nOrd_le_nMean cs).trans hn)
      π θ (hε θ) hε_le (hD θ) (hE θ)
    have hlo := (abs_le.mp hcorr).1
    have herr := mul_le_mul_of_nonneg_right (meanErr_le_c4Mean LP hn π) hpi0
    linarith
  have hint := integral_mono (hret_int.sub (integrable_const _)) hM_int hpt
  simp only [Pi.sub_apply] at hint
  rw [integral_sub hret_int (integrable_const _), integral_const, probReal_univ, one_smul] at hint
  rw [c4Mean_eq] at hint ⊢
  linarith

/-- Path-0 version of `mean_ge`. -/
theorem mean_ge_of_pathZero {D k : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hPB : PortBound)
    {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S : TC.Sectors k D)
    (hCount : P.CountLE LP.mA LP.mB)
    (hγ : 4 * Cs ^ 4 * cs.γ ^ 2 ≤ 1 / 64)
    (hlam : cs.lam ≤ retLamMax) (hα : cs.α ≤ retAlphaMax)
    (hn : nMean cs ≤ 2 ^ k) {ε : ℝ}
    (hε : ∀ θ : LC.Theta1 k (TC.Dat k),
      PathZeroErrLE P S
        (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
        (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso)
        (TC.krausOf_complete (LC.boxA1_iso S
          ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
          ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩ θ))
        (TC.krausOf_complete (LC.boxB1_iso S
          ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
          ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
          ⟨LP.r_pos.le, LP.r_le⟩ θ)) ε)
    (hsmall : ε ≤ c0Ord * LP.score) :
    ∃ π : Bool, ∃ D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k),
      ((π = true ∧ D_op = (fun θ => TC.defect θ.Yh) ∧ E_op = fun _ => 1) ∨
       (π = false ∧ D_op = (fun θ => TC.defect θ.Xh) ∧ E_op = fun θ => TC.defect θ.Zh)) ∧
      c4Mean * LP.pi (if π then LP.β else LP.c) ≤
        ∫ θ, (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
          (Mlow P k (TC.Dat k) π (outTheta LP π) cs.lam (D_op θ) (E_op θ) *ᵥ
            ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
          ∂LC.mu1 k (TC.Dat k) := by
  obtain ⟨π, D_op, E_op, hDE, hret⟩ :=
    retained_of_pathZero P hPB LP S hCount hγ hlam hα ((nRet_le_nMean cs).trans hn) hε hsmall
  refine ⟨π, D_op, E_op, hDE, ?_⟩
  have hD_norm : ∀ θ, ‖D_op θ‖ ≤ 1 := fun θ => by
    rcases hDE with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact TC.norm_defect_le _
  have hE_norm : ∀ θ, ‖E_op θ‖ ≤ 1 := fun θ => by
    rcases hDE with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact TC.norm_one_le
    · exact TC.norm_defect_le _
  have hD_cont : ∀ i j, Continuous fun θ => D_op θ i j := fun i j => by
    have hD : Continuous D_op := by
      rcases hDE with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact TC.continuous_defect.comp continuous_fst.snd.fst
      · exact TC.continuous_defect.comp continuous_fst.fst
    exact (continuous_apply j).comp ((continuous_apply i).comp hD)
  have hE_cont : ∀ i j, Continuous fun θ => E_op θ i j := fun i j => by
    have hE : Continuous E_op := by
      rcases hDE with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact continuous_const
      · exact TC.continuous_defect.comp continuous_fst.snd.snd
    exact (continuous_apply j).comp ((continuous_apply i).comp hE)
  have hε_le : ε ≤ LP.pi (if π then LP.β else LP.c) := by
    have hsc_pos : 0 < LP.score := by
      rw [TC.LowParams.score]
      exact mul_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (LP.pi_pos LP.β_pos) (LP.pi_pos LP.c_pos)))
        (LP.η_pos LP.β_pos)) (LP.η_pos LP.c_pos)
    have hmin := (hsmall.trans (by nlinarith [c0Ord_le_one, hsc_pos])).trans (score_le_min_pi LP)
    cases π
    · exact hmin.trans (min_le_right _ _)
    · exact hmin.trans (min_le_left _ _)
  exact mean_ge_of_retained_of_pathZero P hPB LP S hCount hn π hε hε_le D_op E_op hD_norm hE_norm
    hD_cont hE_cont hret

/-- Path-0 version of `mean_ge_out`. -/
theorem mean_ge_out_of_pathZero {D k : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hPB : PortBound)
    {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S : TC.Sectors k D)
    (hCount : P.CountLE LP.mA LP.mB)
    (hγ : 4 * Cs ^ 4 * cs.γ ^ 2 ≤ 1 / 64)
    (hlam : cs.lam ≤ retLamMax) (hα : cs.α ≤ retAlphaMax)
    (hn : nMean cs ≤ 2 ^ k) {ε : ℝ}
    (hε : ∀ θ : LC.Theta1 k (TC.Dat k),
      PathZeroErrLE P S
        (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
        (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso)
        (TC.krausOf_complete (LC.boxA1_iso S
          ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
          ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩ θ))
        (TC.krausOf_complete (LC.boxB1_iso S
          ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
          ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
          ⟨LP.r_pos.le, LP.r_le⟩ θ)) ε)
    (hsmall : ε ≤ c0Ord * LP.score) :
    ∃ π : Bool, ∃ D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k),
      ((π = true ∧ D_op = (fun θ => TC.defect θ.Yh) ∧ E_op = fun _ => 1) ∨
       (π = false ∧ D_op = (fun θ => TC.defect θ.Xh) ∧ E_op = fun θ => TC.defect θ.Zh)) ∧
      c4Mean * LP.pi (if π then LP.β else LP.c) ≤
        ∫ θ, (star (wLow P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
          (MlowOut P S π (outTheta LP π) cs.lam (D_op θ) (E_op θ) *ᵥ
            wLow P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
          ∂LC.mu1 k (TC.Dat k) := by
  obtain ⟨π, D_op, E_op, hDE, hmean⟩ :=
    mean_ge_of_pathZero P hPB LP S hCount hγ hlam hα hn hε hsmall
  refine ⟨π, D_op, E_op, hDE, ?_⟩
  simpa only [inner_wLow_MlowOut_eq_psi_Mlow] using hmean

end Main

end

end Indefinite.LApp
