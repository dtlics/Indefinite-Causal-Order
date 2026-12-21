import Indefinite.TCInterfacesA
import Indefinite.TCParams
import Indefinite.TCCompile

/-!
# Lower-bound interfaces: `CenteredTestInstance`, `LowTest2` and Lemmas 9 & 10 (`TCInterfaces`)

Tier C shared module, wave 3 (master plan Tier C outline, Part 3.5 and Part 5.1, row
`TCInterfaces`).  Imports the Tier C modules `LCFamily1`, `LCWeights` (via `TCInterfacesA`),
`TCParams` and `TCCompile`, and re-exports `TCInterfacesA` (the regime-1 returning-box flow
`uFlowOf`, box derivatives `lowDVA`/`lowDVB`, terminal correction `lowCorr` and generator
`lowGen`).  Consumers (`LCPhase`, `LCTableV`, `LCOrders`, `TCRegimeLow`, `LAppLemma9`,
`LAppLemma10`) import `Indefinite.TCInterfaces` only.

**Paper.**
* Section 3 (`sections/lower.tex`, Lemma `lem:backward` / Lemma 4 and eq. `(backward)`): a
  centered test instance yields `|E⟨w_π | Σ M | w_π⟩| ≤ 2 √ε (‖𝒟 v_π‖₂ + ‖M w_π‖₂)`, hence
  `(κ / (2B))² ≤ ε` whenever `mean ≥ κ ≥ 0` and `normD + normM ≤ B`.
* Appendix B (`sections/force.tex`, `sec:both` Lemma 9 `lem:locations` and `sec:follow`
  Lemma 10 `lem:adaptive`): the equal-budget interface statements `Lemma9Statement` and
  `Lemma10Statement`.
* Appendix F (`sections/unequal.tex`, `app:separate`): the two-list forms `Lemma9TwoList`
  (`[L26]`) and `Lemma10TwoList` (`[H30]`), which specialise to the equal-budget statements at
  `β = c = b, r = 1` (`lemma9Statement_of_twoList`, `lemma10Statement_of_twoList`).

**Plan.**  Tier C outline Part 3.5 (interface `Prop` table and rules), Part 4
resolution R22 (`LowTest2` carries the full `BackwardData` fields), Part 5.1 row `TCInterfaces`;
lower-bound outline D12, C15, C29, C41 and §5.4–5.5 (`LCInterfaces`, `LCLemma4`);
lower-bound appendix outline `[L26]`, `[H30]`, §5.3 (`LAppLemma9`) and §5.4 (`LAppLemma10`).

## Contents

* **`CenteredTestInstance S P`** (LC §5.5 `LCLemma4`, master plan 5.1): bundles an order `π`,
  a family `fam : LC.Family D`, a finite variation index type `𝒜`, and a complete
  `LC.BackwardData S P π fam 𝒜`, with `mean` (`E Re ⟨w_π | Σ M | w_π⟩`), `normD` (`‖𝒟 v_π‖₂`),
  `normM` (`‖M w_π‖₂`), `abs_mean_le`, `le_two_mul_sqrt`, `bound_of_instance_abs`,
  **`bound_of_instance`**, and real scaling `smul` (for `TCRegimeLow.regime1_instance`).
* **`LowTest2 S pA ηA pB ηB r P π`** and **`LowTest S p η P π`** (LC D12, master plan 3.5 &
  R22): carries the slot-decomposed test coefficients `coeff` on `Ref k × Env` together with all
  8 `BackwardData` coefficient obligations (`herm`, `suppLE`, `centered`, `outOnly`, `invariant`,
  `continuous_coeff`, `comm_refZ`, `comm_refX`), convenience constructor `ofIndepH'`, derived
  `Bcoeff`, `v`, `w` (definitionally equal to `LC.corr1W` and `LApp.wLow`), `Mtest`, `Dv`,
  `mean` (without `Σ`, matching C29 and `[L26]`), `signedMean` (with `Σ`), `normM`, `normD`,
  continuity/Hermiticity/commutation lemmas, and canonical conversions `toBackwardData` /
  `toCenteredTestInstance` (plus `LowParams` and equal-budget wrappers).
* **Order-to-budget maps** on `LowParams`: `LP.retBudget π` (`β` when `π = true` = `A` returns,
  `c` when `π = false` = `B` returns) and `LP.outBudget π` (`c` when `π = true`, `β` when
  `π = false`), with `retBudget_outBudget_eq` matching `LP.regime_low_arith`.
* **The four interface `Prop`s and two specialisations:**
  * `Lemma9TwoList` (proved in `LAppLemma9`, used in `TCRegimeLow`);
  * `Lemma9Statement` (LC §5.4 verbatim) and `lemma9Statement_of_twoList`;
  * `Lemma10TwoList` (proved in `LAppLemma10`, used in `TCRegimeHigh`);
  * `Lemma10Statement` (LC §5.4 verbatim) and `lemma10Statement_of_twoList`.

## Conventions & design notes

* `LowTest2` is indexed by the bare real parameters `(pA ηA pB ηB r : ℝ)` without proof
  obligations `pA ∈ Icc 0 1` in its type, so rewriting along propositional equalities such as
  `LowParams.equal_η : LP.η b = cs.γ / b` requires no dependent proof transport.  The interval
  hypotheses are supplied only when building `LC.fam1` / `LC.BackwardData` (`toBackwardData`).
* `CenteredTestInstance` does not carry `ε` in its type (the backward data are independent of
  `ε`); `P.ErrLE ε` is passed to `abs_mean_le`, `le_two_mul_sqrt` and `bound_of_instance`.
* `LowTest2.mean` is the unsigned expectation `E Re ⟨w_π | M | w_π⟩` (LC C29, LApp `[L26]`);
  `LowTest2.signedMean` is `E Re ⟨w_π | Σ M | w_π⟩` (definitionally `(T.toCenteredTestInstance
  …).mean`), connected to `T.mean` by `TCRegimeLow.sigma_insert`.
* The underlying analytic and matrix lemmas are proved in
  `TCInterfacesA`.

Private helpers go in the namespace `Indefinite.TC.TCInterfacesAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.TC

noncomputable section

/-! ### Auxiliary continuity lemma for `LC.final` -/

namespace TCInterfacesAux

theorem continuous_history_of_continuous {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    {Θ : Type*} [TopologicalSpace Θ]
    {VA : Θ → Matrix (Fin D × LA) (Fin D) ℂ} {VB : Θ → Matrix (Fin D × LB) (Fin D) ℂ}
    (hVA : Continuous VA) (hVB : Continuous VB) (ψ : In × R → ℂ) (t : ℕ) :
    Continuous fun θ => LC.history P (VA θ) (VB θ) ψ t := by
  induction t with
  | zero => exact continuous_const
  | succ t ih =>
    by_cases ht : t < P.L
    · have heq : (fun θ => LC.history P (VA θ) (VB θ) ψ (t + 1)) =
          fun θ => LC.midOp P R LA LB ⟨t, ht⟩ *ᵥ
            (LC.slotOp P R (VA θ) (VB θ) ⟨t, ht⟩ *ᵥ LC.history P (VA θ) (VB θ) ψ t) :=
        funext fun θ => LC.history_succ P (VA θ) (VB θ) ψ ht
      rw [heq]
      exact continuous_const.matrix_mulVec
        ((LC.continuous_slotOp P hVA hVB ⟨t, ht⟩).matrix_mulVec ih)
    · have heq : (fun θ => LC.history P (VA θ) (VB θ) ψ (t + 1)) =
          fun θ => LC.history P (VA θ) (VB θ) ψ t :=
        funext fun θ => LC.history_succ_of_le P (VA θ) (VB θ) ψ (not_lt.mp ht)
      rw [heq]
      exact ih

theorem continuous_final_of_continuous {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    {Θ : Type*} [TopologicalSpace Θ]
    {VA : Θ → Matrix (Fin D × LA) (Fin D) ℂ} {VB : Θ → Matrix (Fin D × LB) (Fin D) ℂ}
    (hVA : Continuous VA) (hVB : Continuous VB) (ψ : In × R → ℂ) :
    Continuous fun θ => LC.final P (VA θ) (VB θ) ψ :=
  continuous_const.matrix_mulVec (continuous_history_of_continuous P hVA hVB ψ P.L)

end TCInterfacesAux

/-! ### `CenteredTestInstance` and `bound_of_instance` (Lemma 4 / eq. `(backward)`) -/

/-- **A centered-test instance** (LC C15, §5.5 `LCLemma4`; master plan 5.1): an order `π`, a
box family `fam`, a finite variation index type `𝒜`, and complete `LC.BackwardData` satisfying
C13(i)–(ii) and C7–C11. -/
structure CenteredTestInstance {k D : ℕ} (S : Sectors k D)
    (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) where
  /-- The order `π` (`false` = *first*, `true` = *second*). -/
  π : Bool
  /-- The box family (LC D8). -/
  fam : LC.Family D
  /-- The variation index type. -/
  𝒜 : Type
  [fA : Fintype 𝒜]
  /-- Complete backward-bound data (C13 + C7–C11). -/
  back : LC.BackwardData S P π fam 𝒜

attribute [instance] CenteredTestInstance.fA

namespace CenteredTestInstance

variable {k D : ℕ} {S : Sectors k D} {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
  (I : CenteredTestInstance S P)

/-- The signed mean `E Re ⟨w_π | Σ M | w_π⟩` appearing on the left of eq. `(backward)`. -/
def mean : ℝ :=
  ∫ θ, (star (I.back.w θ) ⬝ᵥ
    ((LC.outRefOp P I.fam.LA I.fam.LB (LC.parityZ S) * I.back.Mtest θ) *ᵥ I.back.w θ)).re
    ∂I.fam.μ

/-- The derivative `L²` norm `‖𝒟 v_π‖₂`. -/
def normD : ℝ :=
  LC.L2 I.fam.μ I.back.Dv

/-- The output-test `L²` norm `‖M w_π‖₂`. -/
def normM : ℝ :=
  LC.L2 I.fam.μ (fun θ => I.back.Mtest θ *ᵥ I.back.w θ)

theorem normD_nonneg : 0 ≤ I.normD :=
  Real.sqrt_nonneg _

theorem normM_nonneg : 0 ≤ I.normM :=
  Real.sqrt_nonneg _

/-- **Eq. `(backward)`** for a `CenteredTestInstance`:
`|I.mean| ≤ 2 √ε (I.normD + I.normM)`. -/
theorem abs_mean_le [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) :
    |I.mean| ≤ 2 * Real.sqrt ε * (I.normD + I.normM) :=
  I.back.backward_bound_re hP

/-- Linear lower-bound form (for `LCLemma4.goallb_of_instance`):
if `κ ≤ I.mean` and `I.normD + I.normM ≤ B`, then `κ ≤ 2 √ε B`. -/
theorem le_two_mul_sqrt [NeZero D] {ε κ B : ℝ} (hP : P.ErrLE ε) (hm : κ ≤ I.mean)
    (hn : I.normD + I.normM ≤ B) : κ ≤ 2 * Real.sqrt ε * B :=
  calc κ ≤ I.mean := hm
    _ ≤ |I.mean| := le_abs_self _
    _ ≤ 2 * Real.sqrt ε * (I.normD + I.normM) := I.abs_mean_le hP
    _ ≤ 2 * Real.sqrt ε * B := mul_le_mul_of_nonneg_left hn (by positivity)

/-- **Eq. `(backward)` from pointwise `-1` parity bounds** for a `CenteredTestInstance`. -/
theorem abs_mean_le_of_minus {ε : ℝ}
    (hε : ∀ θ, ∑ ω, ‖(I.back.toResponseSetting.Pminus *ᵥ I.back.w θ) ω‖ ^ 2 ≤ ε) :
    |I.mean| ≤ 2 * Real.sqrt ε * (I.normD + I.normM) :=
  I.back.backward_bound_re_of_minus hε

/-- **Eq. `(backward)` (family-local)** for a `CenteredTestInstance`:
`|I.mean| ≤ 2 √ε (I.normD + I.normM)` from `I.fam.ErrOn P ε`. -/
theorem abs_mean_le_of_error [NeZero D] {ε : ℝ} (hP : I.fam.ErrOn P ε) :
    |I.mean| ≤ 2 * Real.sqrt ε * (I.normD + I.normM) :=
  I.back.backward_bound_re_of_error hP

/-- Family-local linear lower-bound form:
if `κ ≤ I.mean` and `I.normD + I.normM ≤ B`, then `κ ≤ 2 √ε B` from `I.fam.ErrOn P ε`. -/
theorem le_two_mul_sqrt_of_error [NeZero D] {ε κ B : ℝ} (hP : I.fam.ErrOn P ε) (hm : κ ≤ I.mean)
    (hn : I.normD + I.normM ≤ B) : κ ≤ 2 * Real.sqrt ε * B :=
  calc κ ≤ I.mean := hm
    _ ≤ |I.mean| := le_abs_self _
    _ ≤ 2 * Real.sqrt ε * (I.normD + I.normM) := I.abs_mean_le_of_error hP
    _ ≤ 2 * Real.sqrt ε * B := mul_le_mul_of_nonneg_left hn (by positivity)

/-- Real scaling of a `CenteredTestInstance` (used by `TCRegimeLow.regime1_instance` to divide a
Regime-1 test by `p`). -/
def smul (c : ℝ) : CenteredTestInstance S P where
  π := I.π
  fam := I.fam
  𝒜 := I.𝒜
  back := I.back.smul c

theorem smul_mean (c : ℝ) : (I.smul c).mean = c * I.mean := by
  have hfun : ∀ θ,
      (star ((I.back.smul c).w θ) ⬝ᵥ
          ((LC.outRefOp P I.fam.LA I.fam.LB (LC.parityZ S) * (I.back.smul c).Mtest θ) *ᵥ
            (I.back.smul c).w θ)).re =
        c * (star (I.back.w θ) ⬝ᵥ
          ((LC.outRefOp P I.fam.LA I.fam.LB (LC.parityZ S) * I.back.Mtest θ) *ᵥ
            I.back.w θ)).re := by
    intro θ
    rw [LC.BackwardData.smul_w, LC.BackwardData.smul_Mtest, Matrix.mul_smul, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  unfold mean smul
  simp_rw [hfun]
  exact MeasureTheory.integral_const_mul c _

theorem smul_normD (c : ℝ) : (I.smul c).normD = |c| * I.normD :=
  I.back.L2_smul_Dv c

theorem smul_normM (c : ℝ) : (I.smul c).normM = |c| * I.normM :=
  I.back.L2_smul_Mtest_w c

end CenteredTestInstance

/-- **Error lower bound from a `CenteredTestInstance` (absolute-mean form)**: if `0 ≤ κ ≤ |I.mean|`
and `I.normD + I.normM ≤ B`, then `(κ / (2B))² ≤ ε`.  Holds for all `B : ℝ` (including `B = 0`,
since `κ / 0 = 0` and `0 ≤ ε` by `hP.nonneg`). -/
theorem bound_of_instance_abs {k D : ℕ} [NeZero D] {S : Sectors k D}
    {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε κ B : ℝ}
    (I : CenteredTestInstance S P) (hP : P.ErrLE ε) (hκ : 0 ≤ κ) (hm : κ ≤ |I.mean|)
    (hn : I.normD + I.normM ≤ B) : (κ / (2 * B)) ^ 2 ≤ ε := by
  have hε : 0 ≤ ε := hP.nonneg
  have hB0 : 0 ≤ B := (add_nonneg I.normD_nonneg I.normM_nonneg).trans hn
  rcases hB0.eq_or_lt with rfl | hBpos
  · simp [hε]
  · have h2B : 0 < 2 * B := mul_pos two_pos hBpos
    have hlin : κ ≤ Real.sqrt ε * (2 * B) :=
      calc κ ≤ |I.mean| := hm
        _ ≤ 2 * Real.sqrt ε * (I.normD + I.normM) := I.abs_mean_le hP
        _ ≤ 2 * Real.sqrt ε * B := mul_le_mul_of_nonneg_left hn (by positivity)
        _ = Real.sqrt ε * (2 * B) := by ring
    have hdiv : κ / (2 * B) ≤ Real.sqrt ε := (div_le_iff₀ h2B).2 hlin
    calc (κ / (2 * B)) ^ 2 ≤ (Real.sqrt ε) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hκ h2B.le) hdiv 2
      _ = ε := Real.sq_sqrt hε

/-- **Error lower bound from a `CenteredTestInstance`** (`bound_of_instance`, master plan 5.1):
if `0 ≤ κ ≤ I.mean` and `I.normD + I.normM ≤ B`, then `(κ / (2B))² ≤ ε`. -/
theorem bound_of_instance {k D : ℕ} [NeZero D] {S : Sectors k D}
    {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε κ B : ℝ}
    (I : CenteredTestInstance S P) (hP : P.ErrLE ε) (hκ : 0 ≤ κ) (hm : κ ≤ I.mean)
    (hn : I.normD + I.normM ≤ B) : (κ / (2 * B)) ^ 2 ≤ ε :=
  bound_of_instance_abs I hP hκ (hm.trans (le_abs_self _)) hn

/-- **Family-local error lower bound from a `CenteredTestInstance` (absolute-mean form)**:
same as `bound_of_instance_abs`, requiring `I.fam.ErrOn P ε` instead of global `P.ErrLE ε`. -/
theorem bound_of_instance_abs_of_error {k D : ℕ} [NeZero D] {S : Sectors k D}
    {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε κ B : ℝ}
    (I : CenteredTestInstance S P) (hP : I.fam.ErrOn P ε) (hκ : 0 ≤ κ) (hm : κ ≤ |I.mean|)
    (hn : I.normD + I.normM ≤ B) : (κ / (2 * B)) ^ 2 ≤ ε := by
  have hε : 0 ≤ ε := hP.nonneg
  have hB0 : 0 ≤ B := (add_nonneg I.normD_nonneg I.normM_nonneg).trans hn
  rcases hB0.eq_or_lt with rfl | hBpos
  · simp [hε]
  · have h2B : 0 < 2 * B := mul_pos two_pos hBpos
    have hlin : κ ≤ Real.sqrt ε * (2 * B) :=
      calc κ ≤ |I.mean| := hm
        _ ≤ 2 * Real.sqrt ε * (I.normD + I.normM) := I.abs_mean_le_of_error hP
        _ ≤ 2 * Real.sqrt ε * B := mul_le_mul_of_nonneg_left hn (by positivity)
        _ = Real.sqrt ε * (2 * B) := by ring
    have hdiv : κ / (2 * B) ≤ Real.sqrt ε := (div_le_iff₀ h2B).2 hlin
    calc (κ / (2 * B)) ^ 2 ≤ (Real.sqrt ε) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hκ h2B.le) hdiv 2
      _ = ε := Real.sq_sqrt hε

/-- **Family-local error lower bound from a `CenteredTestInstance`**:
same as `bound_of_instance`, requiring `I.fam.ErrOn P ε` instead of global `P.ErrLE ε`. -/
theorem bound_of_instance_of_error {k D : ℕ} [NeZero D] {S : Sectors k D}
    {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε κ B : ℝ}
    (I : CenteredTestInstance S P) (hP : I.fam.ErrOn P ε) (hκ : 0 ≤ κ) (hm : κ ≤ I.mean)
    (hn : I.normD + I.normM ≤ B) : (κ / (2 * B)) ^ 2 ≤ ε :=
  bound_of_instance_abs_of_error I hP hκ (hm.trans (le_abs_self _)) hn

/-! ### `LowTest2` and `LowTest` (master plan 3.5, R22) -/

/-- **A regime-1 centered test** (`LowTest2`, master plan 3.5 & R22; LC D12): slot-decomposed test
coefficients `B_{H t}(θ)` on `Ref k × Env` for the two-list regime-1 family with parameters
`(pA, ηA)` at box `A`, `(pB, ηB, r)` at box `B`, and `κ = Dat k`, carrying all `BackwardData`
coefficient obligations so `toBackwardData` and `toCenteredTestInstance` need no extra fields. -/
structure LowTest2 {k D : ℕ} (S : Sectors k D) (pA ηA pB ηB r : ℝ)
    (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (π : Bool) where
  /-- Slot-decomposed test coefficients `B_{H t}(θ)` for traceless Paulis `H ≠ 0`. -/
  coeff : {H : LC.PIdx k // H ≠ 0} → Fin P.L → LC.Theta1 k (Dat k) →
    CMatrix (LC.Ref k × Env P.L (LC.Lab1 k (Dat k) ⊕ LC.Lab1 k (Dat k)))
  herm : ∀ H t θ, (coeff H t θ).IsHermitian
  suppLE : ∀ H (t : Fin P.L) θ, LC.SuppLE (t : ℕ) (coeff H t θ)
  centered : ∀ H t θ,
    LC.CenteredTest P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso t (coeff H t θ)
  outOnly : ∀ H t θ, P.pattern t = LC.retBox π → coeff H t θ = 0
  invariant : ∀ H t z θ, coeff H t (uFlowOf π H.1 z θ) = coeff H t θ
  continuous_coeff : ∀ H t, Continuous (coeff H t)
  comm_refZ : ∀ H t θ,
    coeff H t θ * LC.refEnvZh' P k (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) =
      LC.refEnvZh' P k (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) * coeff H t θ
  comm_refX : ∀ H t θ,
    coeff H t θ * LC.refEnvXh' P k (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) =
      LC.refEnvXh' P k (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) * coeff H t θ

/-- **Equal-budget regime-1 centered test** (`LowTest`, LC §5.4): `LowTest2` with `pA = pB = p`,
`ηA = ηB = η` and `r = 1`. -/
abbrev LowTest {k D : ℕ} (S : Sectors k D) (p η : ℝ)
    (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (π : Bool) :=
  LowTest2 S p η p η 1 P π

namespace LowTest2

variable {k D : ℕ} {S : Sectors k D} {pA ηA pB ηB r : ℝ}
  {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {π : Bool}

/-- Convenience constructor when every coefficient `B_{H t}(θ)` is independent of the reference
qubit `h'` (`LC.IndepH'`), discharging `comm_refZ` and `comm_refX` automatically (for
`LAppLemma9`). -/
def ofIndepH'
    (coeff : {H : LC.PIdx k // H ≠ 0} → Fin P.L → LC.Theta1 k (Dat k) →
      CMatrix (LC.Ref k × Env P.L (LC.Lab1 k (Dat k) ⊕ LC.Lab1 k (Dat k))))
    (herm : ∀ H t θ, (coeff H t θ).IsHermitian)
    (suppLE : ∀ H (t : Fin P.L) θ, LC.SuppLE (t : ℕ) (coeff H t θ))
    (centered : ∀ H t θ,
      LC.CenteredTest P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso t (coeff H t θ))
    (outOnly : ∀ H t θ, P.pattern t = LC.retBox π → coeff H t θ = 0)
    (invariant : ∀ H t z θ, coeff H t (uFlowOf π H.1 z θ) = coeff H t θ)
    (continuous_coeff : ∀ H t, Continuous (coeff H t))
    (indepH' : ∀ H t θ, LC.IndepH' (coeff H t θ)) :
    LowTest2 S pA ηA pB ηB r P π where
  coeff := coeff
  herm := herm
  suppLE := suppLE
  centered := centered
  outOnly := outOnly
  invariant := invariant
  continuous_coeff := continuous_coeff
  comm_refZ H t θ := (indepH' H t θ).comm_refEnvZh' P
  comm_refX H t θ := (indepH' H t θ).comm_refEnvXh' P

variable (T : LowTest2 S pA ηA pB ηB r P π)

/-- Summed coefficient `B_H(θ) = ∑_t B_{H t}(θ)` on `Ref k × Env`. -/
def Bcoeff (H : {H : LC.PIdx k // H ≠ 0}) (θ : LC.Theta1 k (Dat k)) :
    CMatrix (LC.Ref k × Env P.L (LC.Lab1 k (Dat k) ⊕ LC.Lab1 k (Dat k))) :=
  ∑ t : Fin P.L, T.coeff H t θ

/-- Uncorrected purified output `v_π(θ)` on the regime-1 boxes. -/
def v (_ : LowTest2 S pA ηA pB ηB r P π) (θ : LC.Theta1 k (Dat k)) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) → ℂ :=
  LC.final P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso (LC.basisInput S π)

/-- Corrected purified output `w_π(θ) = (C_π(θ) ⊗ 1)ᴴ v_π(θ)` (definitionally equal to
`LC.corr1W` and `LApp.wLow`). -/
def w (θ : LC.Theta1 k (Dat k)) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) → ℂ :=
  (LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (lowCorr S π θ))ᴴ *ᵥ T.v θ

/-- Output test `M(θ) = ∑_{H ≠ 0} (K_H ⊗ 1) · lift B_H(θ)`. -/
def Mtest (θ : LC.Theta1 k (Dat k)) :
    CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k))) :=
  ∑ H : {H : LC.PIdx k // H ≠ 0},
    LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (lowGen S π H.1) *
      LC.lift P (T.Bcoeff H θ)

/-- Weighted derivative `𝒟 v_π(θ) = ∑_{H ≠ 0} lift B_H(θ) · ∂_H v_π(θ)`. -/
def Dv (θ : LC.Theta1 k (Dat k)) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) → ℂ :=
  ∑ H : {H : LC.PIdx k // H ≠ 0},
    LC.lift P (T.Bcoeff H θ) *ᵥ
      LC.derivFinal P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso
        (lowDVA S pA ηA π H.1 θ) (lowDVB S pB ηB r π H.1 θ) (LC.basisInput S π)

/-- **The unsigned mean** `E Re ⟨w_π | M | w_π⟩` (no `Σ`, matching LC C29 and LApp `[L26]`). -/
def mean : ℝ :=
  ∫ θ, (star (T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re ∂(LC.mu1 k (Dat k))

/-- **The signed mean** `E Re ⟨w_π | Σ M | w_π⟩` (with `Σ = parityZ S`; definitionally
`(T.toCenteredTestInstance …).mean`). -/
def signedMean : ℝ :=
  ∫ θ, (star (T.w θ) ⬝ᵥ
    ((LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (LC.parityZ S) * T.Mtest θ) *ᵥ
      T.w θ)).re ∂(LC.mu1 k (Dat k))

/-- The output-test `L²` norm `‖M w_π‖₂`. -/
def normM : ℝ :=
  LC.L2 (LC.mu1 k (Dat k)) (fun θ => T.Mtest θ *ᵥ T.w θ)

/-- The derivative `L²` norm `‖𝒟 v_π‖₂`. -/
def normD : ℝ :=
  LC.L2 (LC.mu1 k (Dat k)) T.Dv

theorem normM_nonneg : 0 ≤ T.normM :=
  Real.sqrt_nonneg _

theorem normD_nonneg : 0 ≤ T.normD :=
  Real.sqrt_nonneg _

theorem continuous_v : Continuous T.v :=
  TCInterfacesAux.continuous_final_of_continuous P
    (LC.continuous_boxA1_iso S pA ηA) (LC.continuous_boxB1_iso S pB ηB r) (LC.basisInput S π)

theorem continuous_w : Continuous T.w :=
  (LC.continuous_outRefOp P (continuous_lowCorr S π)).matrix_conjTranspose.matrix_mulVec
    T.continuous_v

theorem continuous_Mtest : Continuous T.Mtest :=
  continuous_finsetSum _ fun H _ =>
    continuous_const.matrix_mul
      (LC.continuous_lift P (continuous_finsetSum _ fun t _ => T.continuous_coeff H t))

theorem Mtest_isHermitian (θ : LC.Theta1 k (Dat k)) : (T.Mtest θ).IsHermitian := by
  show (T.Mtest θ)ᴴ = T.Mtest θ
  simp only [Mtest, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  have hBh : (T.Bcoeff H θ)ᴴ = T.Bcoeff H θ := by
    simp only [Bcoeff, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun t _ => (T.herm H t θ).eq
  obtain ⟨Kout, hKout⟩ := lowGen_outOnly S π H.1
  rw [Matrix.conjTranspose_mul, LC.lift_conjTranspose, hBh, LC.outRefOp_conjTranspose,
    (lowGen_isHermitian S π H.1).eq, hKout, ← LC.outRefOp_kron_one_mul_lift P Kout (T.Bcoeff H θ)]

theorem parityZ_comm_Mtest (θ : LC.Theta1 k (Dat k)) :
    LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (LC.parityZ S) * T.Mtest θ =
      T.Mtest θ * LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (LC.parityZ S) := by
  rw [← LC.outZh_mul_refZh' S, ← LC.outRefOp_mul]
  simp only [Mtest, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun H _ => ?_
  obtain ⟨Kout, hKout⟩ := lowGen_outOnly S π H.1
  have hKZh' :
      LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (LC.refZh' k D) *
          LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (lowGen S π H.1) =
        LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (lowGen S π H.1) *
          LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (LC.refZh' k D) := by
    simp only [LC.outRefOp_mul, hKout, LC.refZh', ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one]
  have hKZh :
      LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (LC.outZh S) *
          LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (lowGen S π H.1) =
        LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (lowGen S π H.1) *
          LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (LC.outZh S) := by
    simp only [LC.outRefOp_mul, lowGen_comm_Zh]
  have hBZh :
      LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (LC.outZh S) *
          LC.lift P (T.Bcoeff H θ) =
        LC.lift P (T.Bcoeff H θ) *
          LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (LC.outZh S) :=
    LC.outRefOp_kron_one_mul_lift P ((1 : CMatrix (Fin 2)) ⊗ₖ S.Zh) (T.Bcoeff H θ)
  have hBZh' :
      LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (LC.refZh' k D) *
          LC.lift P (T.Bcoeff H θ) =
        LC.lift P (T.Bcoeff H θ) *
          LC.outRefOp P (LC.Lab1 k (Dat k)) (LC.Lab1 k (Dat k)) (LC.refZh' k D) := by
    rw [LC.outRefOp_refZh'_eq_lift P, ← LC.lift_mul, ← LC.lift_mul, Bcoeff, Finset.mul_sum,
      Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun t _ => (T.comm_refZ H t θ).symm
  calc (LC.outRefOp P _ _ (LC.outZh S) * LC.outRefOp P _ _ (LC.refZh' k D)) *
          (LC.outRefOp P _ _ (lowGen S π H.1) * LC.lift P (T.Bcoeff H θ))
      = LC.outRefOp P _ _ (LC.outZh S) *
          (LC.outRefOp P _ _ (LC.refZh' k D) * LC.outRefOp P _ _ (lowGen S π H.1)) *
          LC.lift P (T.Bcoeff H θ) := by simp only [Matrix.mul_assoc]
    _ = (LC.outRefOp P _ _ (LC.outZh S) * LC.outRefOp P _ _ (lowGen S π H.1)) *
          (LC.outRefOp P _ _ (LC.refZh' k D) * LC.lift P (T.Bcoeff H θ)) := by
          rw [hKZh']; simp only [Matrix.mul_assoc]
    _ = LC.outRefOp P _ _ (lowGen S π H.1) *
          (LC.outRefOp P _ _ (LC.outZh S) * LC.lift P (T.Bcoeff H θ)) *
          LC.outRefOp P _ _ (LC.refZh' k D) := by
          rw [hKZh, hBZh']; simp only [Matrix.mul_assoc]
    _ = (LC.outRefOp P _ _ (lowGen S π H.1) * LC.lift P (T.Bcoeff H θ)) *
          (LC.outRefOp P _ _ (LC.outZh S) * LC.outRefOp P _ _ (LC.refZh' k D)) := by
          rw [hBZh]; simp only [Matrix.mul_assoc]

/-- `T.mean` equals the real part of the complex expectation `E ⟨w_π | M | w_π⟩`. -/
theorem mean_eq_re_integral :
    T.mean = (∫ θ, star (T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ) ∂(LC.mu1 k (Dat k))).re := by
  have hc : Continuous fun θ => star (T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ) :=
    T.continuous_w.star.dotProduct (T.continuous_Mtest.matrix_mulVec T.continuous_w)
  exact Complex.reCLM.integral_comp_comm (LC.integrable_compact_of_continuous (LC.mu1 k (Dat k)) hc)

/-- Build the full `LC.BackwardData` of a `LowTest2` for any valid parameter tuple
`pA, ηA, pB, ηB, r ∈ [0, 1]` (master plan R22). -/
def toBackwardData (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    LC.BackwardData S P π (LC.fam1 (Dat k) S pA ηA pB ηB r hpA hηA hpB hηB hr)
      {H : LC.PIdx k // H ≠ 0} where
  flow H := uFlowOf π H.1
  flow_mp H z := uFlowOf_mp π H.1 z
  flow_zero H := uFlowOf_zero π H.1
  flow_add H z t := uFlowOf_add π H.1 z t
  continuous_flow H := continuous_uFlowOf π H.1
  dVA H := lowDVA S pA ηA π H.1
  dVB H := lowDVB S pB ηB r π H.1
  hasDerivAt_VA H θ p y := hasDerivAt_boxA1_uFlowOf S pA ηA π H.1 θ p y
  hasDerivAt_VB H θ p y := hasDerivAt_boxB1_uFlowOf S pB ηB r π H.1 θ p y
  continuous_dVA H := continuous_lowDVA S pA ηA π H.1
  continuous_dVB H := continuous_lowDVB S pB ηB r π H.1
  deriv_retOnly H i θ hi := lowDeriv_retOnly S pA ηA pB ηB r P π H.1 i θ hi
  deriv_centered H i θ hi := lowDeriv_centered S pA ηA pB ηB r P π H.2 i θ hi
  corr := lowCorr S π
  corr_unitary := lowCorr_mem_unitaryGroup S π
  continuous_corr := continuous_lowCorr S π
  corr_outOnly := lowCorr_outOnly S π
  gen H := lowGen S π H.1
  gen_isHermitian H := lowGen_isHermitian S π H.1
  gen_comm_Zh H := lowGen_comm_Zh S π H.1
  gen_outOnly H := lowGen_outOnly S π H.1
  hasDerivAt_corr H θ i j := hasDerivAt_lowCorr_uFlowOf S π H.1 θ i j
  ideal_parity θ := lowCorr_ideal_parity S hpA hηA hpB hηB hr π θ
  coeff := T.coeff
  herm := T.herm
  suppLE := T.suppLE
  centered := T.centered
  outOnly := T.outOnly
  invariant := T.invariant
  continuous_coeff := T.continuous_coeff
  comm_refZ := T.comm_refZ
  comm_refX := T.comm_refX

/-- Build a `CenteredTestInstance` from a `LowTest2`. -/
def toCenteredTestInstance (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : CenteredTestInstance S P where
  π := π
  fam := LC.fam1 (Dat k) S pA ηA pB ηB r hpA hηA hpB hηB hr
  𝒜 := {H : LC.PIdx k // H ≠ 0}
  back := T.toBackwardData hpA hηA hpB hηB hr

section ToBackwardSimp

variable (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
  (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
  (hr : r ∈ Set.Icc (0 : ℝ) 1)

@[simp] theorem toBackwardData_Bcoeff (H : {H : LC.PIdx k // H ≠ 0}) (θ : LC.Theta1 k (Dat k)) :
    (T.toBackwardData hpA hηA hpB hηB hr).Bcoeff H θ = T.Bcoeff H θ :=
  rfl

@[simp] theorem toBackwardData_v (θ : LC.Theta1 k (Dat k)) :
    (T.toBackwardData hpA hηA hpB hηB hr).v θ = T.v θ :=
  rfl

@[simp] theorem toBackwardData_w (θ : LC.Theta1 k (Dat k)) :
    (T.toBackwardData hpA hηA hpB hηB hr).w θ = T.w θ :=
  rfl

@[simp] theorem toBackwardData_Mtest (θ : LC.Theta1 k (Dat k)) :
    (T.toBackwardData hpA hηA hpB hηB hr).Mtest θ = T.Mtest θ :=
  rfl

@[simp] theorem toBackwardData_Dv (θ : LC.Theta1 k (Dat k)) :
    (T.toBackwardData hpA hηA hpB hηB hr).Dv θ = T.Dv θ :=
  rfl

@[simp] theorem toCenteredTestInstance_mean :
    (T.toCenteredTestInstance hpA hηA hpB hηB hr).mean = T.signedMean :=
  rfl

@[simp] theorem toCenteredTestInstance_normM :
    (T.toCenteredTestInstance hpA hηA hpB hηB hr).normM = T.normM :=
  rfl

@[simp] theorem toCenteredTestInstance_normD :
    (T.toCenteredTestInstance hpA hηA hpB hηB hr).normD = T.normD :=
  rfl

end ToBackwardSimp

/-- Build `LC.BackwardData` on `LC.famLow S LP` from a two-list `LowTest2` for `LP`. -/
def toBackwardDataLow {cs : LowConsts} (LP : LowParams cs k)
    (T : LowTest2 S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r P π) :
    LC.BackwardData S P π (LC.famLow S LP) {H : LC.PIdx k // H ≠ 0} :=
  T.toBackwardData
    ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
    ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
    ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
    ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
    ⟨LP.r_pos.le, LP.r_le⟩

/-- Build a `CenteredTestInstance` on `LC.famLow S LP` from a two-list `LowTest2` for `LP`. -/
def toCenteredTestInstanceLow {cs : LowConsts} (LP : LowParams cs k)
    (T : LowTest2 S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r P π) :
    CenteredTestInstance S P where
  π := π
  fam := LC.famLow S LP
  𝒜 := {H : LC.PIdx k // H ≠ 0}
  back := toBackwardDataLow LP T

/-- Build `LC.BackwardData` on `LC.fam1Eq S p η hp hη` from an equal-budget `LowTest`. -/
def toBackwardDataEq {p η : ℝ} (T : LowTest S p η P π) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    LC.BackwardData S P π (LC.fam1Eq S p η hp hη) {H : LC.PIdx k // H ≠ 0} :=
  T.toBackwardData hp hη hp hη ⟨zero_le_one, le_rfl⟩

/-- Build a `CenteredTestInstance` on `LC.fam1Eq S p η hp hη` from an equal-budget `LowTest`. -/
def toCenteredTestInstanceEq {p η : ℝ} (T : LowTest S p η P π) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) : CenteredTestInstance S P :=
  T.toCenteredTestInstance hp hη hp hη ⟨zero_le_one, le_rfl⟩

end LowTest2

/-! ### Order-to-budget mapping on `LowParams` -/

namespace LowParams

variable {cs : LowConsts} {k : ℕ} (LP : LowParams cs k)

/-- The shortened budget `x` of the returning box in order `π`: `LP.c` in order *first*
(`π = false`, `B` returns) and `LP.β` in order *second* (`π = true`, `A` returns). -/
def retBudget (π : Bool) : ℝ :=
  if π then LP.β else LP.c

/-- The shortened budget `y` of the outward box in order `π`: `LP.β` in order *first*
(`π = false`, `A` goes out) and `LP.c` in order *second* (`π = true`, `B` goes out). -/
def outBudget (π : Bool) : ℝ :=
  if π then LP.c else LP.β

@[simp] theorem retBudget_false : LP.retBudget false = LP.c := rfl
@[simp] theorem retBudget_true : LP.retBudget true = LP.β := rfl
@[simp] theorem outBudget_false : LP.outBudget false = LP.β := rfl
@[simp] theorem outBudget_true : LP.outBudget true = LP.c := rfl

/-- `(LP.retBudget π, LP.outBudget π)` is `(LP.β, LP.c)` or `(LP.c, LP.β)` (matching the
hypothesis of `LowParams.regime_low_arith`). -/
theorem retBudget_outBudget_eq (π : Bool) :
    (LP.retBudget π, LP.outBudget π) = (LP.β, LP.c) ∨
      (LP.retBudget π, LP.outBudget π) = (LP.c, LP.β) := by
  cases π
  · exact Or.inr rfl
  · exact Or.inl rfl

@[simp] theorem equal_retBudget {b : ℝ} {m : ℕ} {hb : 1 ≤ b} {hbα : b ≤ cs.α * 2 ^ k / 2}
    {hm : (m : ℝ) = b * 4 ^ k} (π : Bool) :
    (LowParams.equal cs k b m hb hbα hm).retBudget π = b := by
  cases π <;> rfl

@[simp] theorem equal_outBudget {b : ℝ} {m : ℕ} {hb : 1 ≤ b} {hbα : b ≤ cs.α * 2 ^ k / 2}
    {hm : (m : ℝ) = b * 4 ^ k} (π : Bool) :
    (LowParams.equal cs k b m hb hbα hm).outBudget π = b := by
  cases π <;> rfl

end LowParams

/-! ### Interface `Prop`s for Lemmas 9 and 10 (master plan 3.5) and equal-budget specialisations -/

/-- **Two-list Lemma 9 interface** (`Lemma9TwoList`, master plan 3.5; LApp `[L26]`, Appendix F
`app:separate`): for every `LowParams` (`c ≤ αn/2`) and protocol with `CountLE LP.mA LP.mB` and
`ErrLE ε` (`ε ≤ c₀ · LP.score`), some order `π` admits a `LowTest2` with unsigned mean at least
`κ · π_x` and `normM + normD ≤ C √y`, where `(x, y) = (LP.retBudget π, LP.outBudget π)`.

Proved in `LAppLemma9` (from `PortBound`); used in `TCRegimeLow` and specialised to
`Lemma9Statement` below. -/
def Lemma9TwoList : Prop :=
  ∃ (cs : LowConsts) (c₀ κ C : ℝ) (n₉ : ℕ), 0 < c₀ ∧ 0 < κ ∧ 0 < C ∧
    ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₉ ≤ 2 ^ k →
      ∀ (LP : LowParams cs k) (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)),
        P.CountLE LP.mA LP.mB →
        ∀ ε : ℝ, 0 ≤ ε → P.ErrLE ε → ε ≤ c₀ * LP.score →
        ∃ (π : Bool)
          (T : LowTest2 (Sectors.std hD) (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
            P π),
          κ * LP.pi (LP.retBudget π) ≤ T.mean ∧ T.normM + T.normD ≤ C * Real.sqrt (LP.outBudget π)

/-- **Equal-budget Lemma 9 interface** (`Lemma9Statement`, LC §5.4 verbatim, master plan 3.5;
Appendix B `lem:locations`): for `1 ≤ b ≤ αn`, alternating `(AB)^m` with `m = bN`, and
`ε ≤ c₀ δ γ² / b³`, some order `π` admits a `LowTest` with mean `≥ κ (δ / b)` and
`normM + normD ≤ C √b`. -/
def Lemma9Statement : Prop :=
  ∃ (δ γ α c₀ κ C : ℝ) (n₉ : ℕ),
    0 < δ ∧ δ ≤ 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < α ∧ α ≤ 1 ∧ 0 < c₀ ∧ 0 < κ ∧ 0 < C ∧
    ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₉ ≤ 2 ^ k →
      ∀ (b : ℝ) (m : ℕ), 1 ≤ b → b ≤ α * 2 ^ k → (m : ℝ) = b * 4 ^ k →
        ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
          ∀ ε : ℝ, 0 ≤ ε → P.ErrLE ε → ε ≤ c₀ * δ * γ ^ 2 / b ^ 3 →
          ∃ (π : Bool) (T : LowTest (Sectors.std hD) (δ / b) (γ / b) P π),
            κ * (δ / b) ≤ T.mean ∧ T.normM + T.normD ≤ C * Real.sqrt b

/-- Specialisation of `Lemma9TwoList` to equal budgets (`β = c = b`, `r = 1`, `α' = cs.α / 2`). -/
theorem lemma9Statement_of_twoList (h : Lemma9TwoList) : Lemma9Statement := by
  obtain ⟨cs, c₀, κ, C, n₉, hc₀, hκ, hC, hmain⟩ := h
  refine ⟨cs.δ, cs.γ, cs.α / 2, c₀, κ, C, n₉,
    cs.δ_pos, cs.δ_le_one, cs.γ_pos, cs.γ_le_one,
    half_pos cs.α_pos, by linarith [cs.α_le_one], hc₀, hκ, hC, ?_⟩
  intro k D _ hD hn b m hb hbα hm P hAlt ε hε hP hεb
  have hbα' : b ≤ cs.α * 2 ^ k / 2 := by
    simpa [div_mul_eq_mul_div] using hbα
  let LP : LowParams cs k := LowParams.equal cs k b m hb hbα' hm
  have hε' : ε ≤ c₀ * LP.score := by
    change ε ≤ c₀ * (LowParams.equal cs k b m hb hbα' hm).score
    rw [LowParams.equal_score]
    calc ε ≤ c₀ * cs.δ * cs.γ ^ 2 / b ^ 3 := hεb
      _ = c₀ * (cs.δ * cs.γ ^ 2 / b ^ 3) := by ring
  obtain ⟨π, T, hmean, hnorm⟩ := hmain k D hD hn LP P hAlt.countLE ε hε hP hε'
  have hret : LP.pi (LP.retBudget π) = cs.δ / b := by
    change (LowParams.equal cs k b m hb hbα' hm).pi
        ((LowParams.equal cs k b m hb hbα' hm).retBudget π) = cs.δ / b
    rw [LowParams.equal_retBudget π, LowParams.equal_pi b]
  have hout : LP.outBudget π = b := LowParams.equal_outBudget π
  rw [hret] at hmean
  rw [hout] at hnorm
  have hcast : ∀ (η₀ : ℝ), η₀ = cs.γ / b →
      ∀ (T : LowTest2 (Sectors.std hD) (cs.δ / b) η₀ (cs.δ / b) η₀ 1 P π),
        κ * (cs.δ / b) ≤ T.mean → T.normM + T.normD ≤ C * Real.sqrt b →
        ∃ T' : LowTest (Sectors.std hD) (cs.δ / b) (cs.γ / b) P π,
          κ * (cs.δ / b) ≤ T'.mean ∧ T'.normM + T'.normD ≤ C * Real.sqrt b := by
    rintro _ rfl T' hm' hn'
    exact ⟨T', hm', hn'⟩
  obtain ⟨T', hm', hn'⟩ := hcast (LP.η b) LowParams.equal_η T hmean hnorm
  exact ⟨π, T', hm', hn'⟩

/-- **Two-list Lemma 10 interface** (`Lemma10TwoList`, master plan 3.5; LApp `[H30]`, Appendix F
`app:separate`): for every `HighParams` (marked box first, `m = bN` slots of `A`, `ℓ = βN` slots
of `B`, `p = δ / (βb)`) and protocol with `CountLE HP.m HP.ℓ` and `ErrLE ε` (`ε ≤ c₀ / (β b²)`),
there is a `LC.WeightData` with `p / 2 ≤ W.aStar`, `W.normW ≤ C √(pb)`, and
`W.normSecond, W.normFirst ≤ C · b √β`.

Proved in `LAppLemma10`; used in `TCRegimeHigh` and specialised to `Lemma10Statement` below. -/
def Lemma10TwoList : Prop :=
  ∃ (cs : HighConsts) (c₀ C : ℝ) (n₁₀ : ℕ), 0 < c₀ ∧ 0 < C ∧
    ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₁₀ ≤ 2 ^ k →
      ∀ (HP : HighParams cs k) (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)),
        P.CountLE HP.m HP.ℓ →
        ∀ ε : ℝ, 0 ≤ ε → P.ErrLE ε → ε ≤ c₀ / (HP.β * HP.b ^ 2) →
        ∃ W : LC.WeightData (Sectors.std hD) HP.p P,
          HP.p / 2 ≤ W.aStar ∧ W.normW ≤ C * Real.sqrt (HP.p * HP.b) ∧
          W.normSecond ≤ C * (HP.b * Real.sqrt HP.β) ∧
          W.normFirst ≤ C * (HP.b * Real.sqrt HP.β)

/-- **Equal-budget Lemma 10 interface** (`Lemma10Statement`, LC §5.4 verbatim, master plan 3.5;
Appendix B `lem:adaptive`): for `n ≤ b`, alternating `(AB)^m` with `m = bN`, and `ε ≤ c₀ / b³`,
there is a `LC.WeightData` at `p = δ / b²` with `p / 2 ≤ W.aStar`, `W.normW ≤ C √(δ / b)`, and
`W.normSecond, W.normFirst ≤ C b^{3/2}`. -/
def Lemma10Statement : Prop :=
  ∃ (δ c₀ C : ℝ) (n₁₀ : ℕ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < c₀ ∧ 0 < C ∧
    ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₁₀ ≤ 2 ^ k →
      ∀ (b : ℝ) (m : ℕ), (2 : ℝ) ^ k ≤ b → (m : ℝ) = b * 4 ^ k →
        ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
          ∀ ε : ℝ, 0 ≤ ε → P.ErrLE ε → ε ≤ c₀ / b ^ 3 →
          ∃ W : LC.WeightData (Sectors.std hD) (δ / b ^ 2) P,
            (δ / b ^ 2) / 2 ≤ W.aStar ∧ W.normW ≤ C * Real.sqrt (δ / b) ∧
            W.normSecond ≤ C * b ^ ((3 : ℝ) / 2) ∧ W.normFirst ≤ C * b ^ ((3 : ℝ) / 2)

/-- Specialisation of `Lemma10TwoList` to equal budgets (`β = b`, `p = δ / b²`,
`b √b = b^{3/2}`). -/
theorem lemma10Statement_of_twoList (h : Lemma10TwoList) : Lemma10Statement := by
  obtain ⟨cs, c₀, C, n₁₀, hc₀, hC, hmain⟩ := h
  refine ⟨cs.δ, c₀, C, n₁₀, cs.δ_pos, cs.δ_le_half, hc₀, hC, ?_⟩
  intro k D _ hD hn b m hb hm P hAlt ε hε hP hεb
  let HP : HighParams cs k := HighParams.equal cs k b m hb hm
  have hε' : ε ≤ c₀ / (HP.β * HP.b ^ 2) := by
    change ε ≤ c₀ / ((HighParams.equal cs k b m hb hm).β * (HighParams.equal cs k b m hb hm).b ^ 2)
    rw [HighParams.equal_βb2]
    exact hεb
  obtain ⟨W, haStar, hW, hSec, hFirst⟩ := hmain k D hD hn HP P hAlt.countLE ε hε hP hε'
  have hb0 : (0 : ℝ) ≤ b := (by positivity : (0 : ℝ) ≤ 2 ^ k).trans hb
  have hpb : HP.p * HP.b = cs.δ / b := HighParams.equal_pb
  have h32 : HP.b * Real.sqrt HP.β = b ^ ((3 : ℝ) / 2) :=
    TCParamsAux.mul_sqrt_self_eq_rpow hb0
  rw [hpb] at hW
  rw [h32] at hSec hFirst
  have hcast : ∀ (p₀ : ℝ), p₀ = cs.δ / b ^ 2 →
      ∀ (W : LC.WeightData (Sectors.std hD) p₀ P),
        p₀ / 2 ≤ W.aStar → W.normW ≤ C * Real.sqrt (cs.δ / b) →
        W.normSecond ≤ C * b ^ ((3 : ℝ) / 2) → W.normFirst ≤ C * b ^ ((3 : ℝ) / 2) →
        ∃ W' : LC.WeightData (Sectors.std hD) (cs.δ / b ^ 2) P,
          (cs.δ / b ^ 2) / 2 ≤ W'.aStar ∧ W'.normW ≤ C * Real.sqrt (cs.δ / b) ∧
          W'.normSecond ≤ C * b ^ ((3 : ℝ) / 2) ∧ W'.normFirst ≤ C * b ^ ((3 : ℝ) / 2) := by
    rintro _ rfl W' ha hw hs hf
    exact ⟨W', ha, hw, hs, hf⟩
  exact hcast HP.p HighParams.equal_p W haStar hW hSec hFirst

/-! ### Family-local error predicates and localized Lemma 9 / Lemma 10 interfaces -/

section FamilyLocal

/-- **`Protocol.ErrOn P Pred ε`**: protocol `P` has error at most `ε` on every pair of complete
Kraus families whose induced channels satisfy `Pred` (definitionally identical to
`Indefinite.V2.ProtocolOn`). -/
def Protocol.ErrOn {D : ℕ} [NeZero D] (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (Pred : Channel (Fin D) (Fin D) → Channel (Fin D) (Fin D) → Prop) (ε : ℝ) : Prop :=
  ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
    Pred (ICO.EmbeddingChannels.krausChannel A hA) (ICO.EmbeddingChannels.krausChannel B hB) →
      P.error A B hA hB ≤ ε

namespace Protocol.ErrOn

variable {D : ℕ} [NeZero D] {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
  {Pred Pred' : Channel (Fin D) (Fin D) → Channel (Fin D) (Fin D) → Prop} {ε ε' : ℝ}

theorem of_errLE (hP : P.ErrLE ε) : P.ErrOn Pred ε :=
  fun _ _ _ _ _ => hP _ _ _ _

theorem mono (hP : P.ErrOn Pred ε) (hε : ε ≤ ε') : P.ErrOn Pred ε' :=
  fun A B hA hB hPred => (hP A B hA hB hPred).trans hε

theorem anti (hP : P.ErrOn Pred' ε) (hsub : ∀ A B, Pred A B → Pred' A B) : P.ErrOn Pred ε :=
  fun A B hA hB hPred => hP A B hA hB (hsub _ _ hPred)

theorem nonneg_of_exists (hP : P.ErrOn Pred ε) (hne : ∃ A B, Pred A B) : 0 ≤ ε := by
  obtain ⟨A, B, hAB⟩ := hne
  have hA := eq_krausChannel A.map_eq_ofKraus
  have hB := eq_krausChannel B.map_eq_ofKraus
  have hPred : Pred (ICO.EmbeddingChannels.krausChannel A.kraus
        (kraus_complete_of_map A.map_eq_ofKraus))
      (ICO.EmbeddingChannels.krausChannel B.kraus
        (kraus_complete_of_map B.map_eq_ofKraus)) := by
    rwa [← hA, ← hB]
  exact (P.error_nonneg _ _ _ _).trans (hP _ _ _ _ hPred)

theorem relabel_iff : P.relabel.ErrOn Pred ε ↔ P.ErrOn (fun A B => Pred B A) ε := by
  constructor
  · intro h I J _ _ _ _ A B hA hB hPred
    rw [← P.error_relabel B A hB hA]
    exact h B A hB hA hPred
  · intro h I J _ _ _ _ A B hA hB hPred
    rw [P.error_relabel A B hA hB]
    exact h B A hB hA hPred

theorem relabel_of_symm (hsymm : ∀ A B, Pred A B → Pred B A) (hP : P.ErrOn Pred ε) :
    P.relabel.ErrOn Pred ε :=
  relabel_iff.2 (hP.anti fun A B h => hsymm B A h)

theorem family_errOn (hP : P.ErrOn Pred ε) (fam : LC.Family D)
    (hfam : ∀ θ : fam.Θ,
      Pred (ICO.EmbeddingChannels.krausChannel (krausOf (fam.VA θ))
          (krausOf_complete (fam.isoA θ)))
        (ICO.EmbeddingChannels.krausChannel (krausOf (fam.VB θ))
          (krausOf_complete (fam.isoB θ)))) :
    fam.ErrOn P ε :=
  fun θ => hP _ _ _ _ (hfam θ)

theorem of_implements {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    {T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)}
    (hI : P.Implements T)
    (hT : ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
      (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
      Pred (ICO.EmbeddingChannels.krausChannel A hA) (ICO.EmbeddingChannels.krausChannel B hB) →
        simulationError T A B hA hB ≤ ε) :
    P.ErrOn Pred ε := by
  intro I J _ _ _ _ A B hA hB hPred
  rw [hI.error_eq]
  exact hT A B hA hB hPred

end Protocol.ErrOn

/-- **Family-local error bound on the regime-1 family** `(boxA1 S pA ηA θ, boxB1 S pB ηB r θ)`
for all hidden parameters `θ : LC.Theta1 k κ` (which is closed under `uFlow`/`vFlow`).  Indexed by
bare reals so rewriting along propositional equalities like `LowParams.equal_η` requires no
dependent-proof transport. -/
def ErrLEOnFam1 {k D : ℕ} [NeZero D] (κ : Type) [Fintype κ] [DecidableEq κ]
    (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : Sectors k D)
    (pA ηA pB ηB r ε : ℝ) : Prop :=
  ∀ (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta1 k κ),
    P.error (krausOf (LC.boxA1 S pA ηA θ).iso) (krausOf (LC.boxB1 S pB ηB r θ).iso)
      (krausOf_complete (LC.boxA1_iso S hpA hηA θ))
      (krausOf_complete (LC.boxB1_iso S hpB hηB hr θ)) ≤ ε

/-- Specialization of `ErrLEOnFam1` to two-list `LowParams`. -/
abbrev ErrLEOnFamLow {k D : ℕ} [NeZero D] {cs : LowConsts}
    (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : Sectors k D)
    (LP : LowParams cs k) (ε : ℝ) : Prop :=
  ErrLEOnFam1 (Dat k) P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r ε

namespace ErrLEOnFam1

variable {k D : ℕ} [NeZero D] {κ : Type} [Fintype κ] [DecidableEq κ]
  {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {S : Sectors k D}
  {pA ηA pB ηB r ε ε' : ℝ}

theorem of_errLE (hP : P.ErrLE ε) : ErrLEOnFam1 κ P S pA ηA pB ηB r ε :=
  fun _ _ _ _ _ _ => hP _ _ _ _

theorem mono (hP : ErrLEOnFam1 κ P S pA ηA pB ηB r ε) (hε : ε ≤ ε') :
    ErrLEOnFam1 κ P S pA ηA pB ηB r ε' :=
  fun hpA hηA hpB hηB hr θ => (hP hpA hηA hpB hηB hr θ).trans hε

theorem fam1_errOn (hP : ErrLEOnFam1 κ P S pA ηA pB ηB r ε)
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (LC.fam1 κ S pA ηA pB ηB r hpA hηA hpB hηB hr).ErrOn P ε :=
  fun θ => hP hpA hηA hpB hηB hr θ

theorem of_fam1_errOn {hpA : pA ∈ Set.Icc (0 : ℝ) 1} {hηA : ηA ∈ Set.Icc (0 : ℝ) 1}
    {hpB : pB ∈ Set.Icc (0 : ℝ) 1} {hηB : ηB ∈ Set.Icc (0 : ℝ) 1} {hr : r ∈ Set.Icc (0 : ℝ) 1}
    (h : (LC.fam1 κ S pA ηA pB ηB r hpA hηA hpB hηB hr).ErrOn P ε) :
    ErrLEOnFam1 κ P S pA ηA pB ηB r ε :=
  fun _ _ _ _ _ θ => h θ

theorem nonneg (hP : ErrLEOnFam1 κ P S pA ηA pB ηB r ε)
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ ε :=
  (hP.fam1_errOn hpA hηA hpB hηB hr).nonneg

theorem famLow_errOn {cs : LowConsts} (LP : LowParams cs k)
    (hP : ErrLEOnFamLow P S LP ε) : (LC.famLow S LP).ErrOn P ε :=
  hP.fam1_errOn
    ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
    ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
    ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
    ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
    ⟨LP.r_pos.le, LP.r_le⟩

theorem of_famLow_errOn {cs : LowConsts} {LP : LowParams cs k}
    (h : (LC.famLow S LP).ErrOn P ε) : ErrLEOnFamLow P S LP ε :=
  of_fam1_errOn h

theorem fam1Eq_errOn {p η : ℝ} (hP : ErrLEOnFam1 (Dat k) P S p η p η 1 ε)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    (LC.fam1Eq S p η hp hη).ErrOn P ε :=
  hP.fam1_errOn hp hη hp hη ⟨zero_le_one, le_rfl⟩

theorem of_fam1Eq_errOn {p η : ℝ} {hp : p ∈ Set.Icc (0 : ℝ) 1} {hη : η ∈ Set.Icc (0 : ℝ) 1}
    (h : (LC.fam1Eq S p η hp hη).ErrOn P ε) : ErrLEOnFam1 (Dat k) P S p η p η 1 ε :=
  of_fam1_errOn h

theorem of_errOn {Pred : Channel (Fin D) (Fin D) → Channel (Fin D) (Fin D) → Prop}
    (hP : P.ErrOn Pred ε)
    (hmem : ∀ (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
      (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
      (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta1 k κ),
      Pred (ICO.EmbeddingChannels.krausChannel (krausOf (LC.boxA1 S pA ηA θ).iso)
          (krausOf_complete (LC.boxA1_iso S hpA hηA θ)))
        (ICO.EmbeddingChannels.krausChannel (krausOf (LC.boxB1 S pB ηB r θ).iso)
          (krausOf_complete (LC.boxB1_iso S hpB hηB hr θ)))) :
    ErrLEOnFam1 κ P S pA ηA pB ηB r ε :=
  fun hpA hηA hpB hηB hr θ => hP _ _ _ _ (hmem hpA hηA hpB hηB hr θ)

end ErrLEOnFam1

/-- **Family-local error bound on the zero-bias regime-2 family** `(boxA2 S p 0 0 0 θ, boxB2 S θ)`
for all `θ : LC.Theta2 k` (closed under `uFlow2`/`vFlow2`/`wFlow2`/`gFlow2`).  Sufficient for
`LCPhase`, `LCTableG`, `LCOrdersA`, `LCOrders`, and the single-`WeightData` bounds in
`TCRegimeHigh`. -/
def ErrLEOnFam2Zero {k D : ℕ} [NeZero D]
    (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : Sectors k D) (p ε : ℝ) : Prop :=
  ∀ (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k),
    P.error (krausOf (LC.boxA2 S p 0 0 0 θ)) (krausOf (LC.boxB2 S θ))
      (krausOf_complete (LC.boxA2_iso S hp ⟨by norm_num, by norm_num⟩ 0 0 θ))
      (krausOf_complete (LC.boxB2_iso S θ)) ≤ ε

namespace ErrLEOnFam2Zero

variable {k D : ℕ} [NeZero D] {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
  {S : Sectors k D} {p ε ε' : ℝ}

theorem of_errLE (hP : P.ErrLE ε) : ErrLEOnFam2Zero P S p ε :=
  fun _ _ => hP _ _ _ _

theorem mono (hP : ErrLEOnFam2Zero P S p ε) (hε : ε ≤ ε') : ErrLEOnFam2Zero P S p ε' :=
  fun hp θ => (hP hp θ).trans hε

theorem fam2_errOn (hP : ErrLEOnFam2Zero P S p ε) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (LC.fam2 S p 0 0 0 hp ⟨by norm_num, by norm_num⟩).ErrOn P ε :=
  fun θ => hP hp θ

theorem of_fam2_errOn {hp : p ∈ Set.Icc (0 : ℝ) 1}
    (h : (LC.fam2 S p 0 0 0 hp ⟨by norm_num, by norm_num⟩).ErrOn P ε) :
    ErrLEOnFam2Zero P S p ε :=
  fun _ θ => h θ

theorem nonneg (hP : ErrLEOnFam2Zero P S p ε) (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ ε :=
  (hP.fam2_errOn hp).nonneg

theorem of_errOn {Pred : Channel (Fin D) (Fin D) → Channel (Fin D) (Fin D) → Prop}
    (hP : P.ErrOn Pred ε)
    (hmem : ∀ (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k),
      Pred (ICO.EmbeddingChannels.krausChannel (krausOf (LC.boxA2 S p 0 0 0 θ))
          (krausOf_complete (LC.boxA2_iso S hp ⟨by norm_num, by norm_num⟩ 0 0 θ)))
        (ICO.EmbeddingChannels.krausChannel (krausOf (LC.boxB2 S θ))
          (krausOf_complete (LC.boxB2_iso S θ)))) :
    ErrLEOnFam2Zero P S p ε :=
  fun hp θ => hP _ _ _ _ (hmem hp θ)

end ErrLEOnFam2Zero

/-- **Family-local error bound on the full regime-2 family** at mark probability `p`:
1. `P.error (boxA2 S p τ H Y θ) (boxB2 S θ) ≤ ε` for all `τ ∈ [-1, 1]`, `H, Y : PIdx k`,
   `θ : Theta2 k` (including all rotated points under `uFlow2`/`vFlow2`/`wFlow2`/`gFlow2`);
2. `P.error (mixA2 S p 0 0 0 θ) (boxB2 S θ) ≤ ε` for all `θ : Theta2 k` (for mark-count truncation).
Covers every pair evaluated across `LCAlignment`, `LCMarks`, `LCSlope`, `LAppMarkCount`,
`LAppMarkScore`, `LAppLemma10`, `LCPhase`, `LCTableG`, `LCOrdersA`, `LCOrders`, and
`TCRegimeHigh`. -/
def ErrLEOnFam2 {k D : ℕ} [NeZero D]
    (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : Sectors k D) (p ε : ℝ) : Prop :=
  (∀ (hp : p ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k),
    P.error (krausOf (LC.boxA2 S p τ H Y θ)) (krausOf (LC.boxB2 S θ))
      (krausOf_complete (LC.boxA2_iso S hp hτ H Y θ))
      (krausOf_complete (LC.boxB2_iso S θ)) ≤ ε) ∧
  (∀ (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k),
    P.error (krausOf (LC.mixA2 S p 0 0 0 θ)) (krausOf (LC.boxB2 S θ))
      (krausOf_complete (LC.mixA2_iso S hp ⟨by norm_num, by norm_num⟩ 0 0 θ))
      (krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)

namespace ErrLEOnFam2

variable {k D : ℕ} [NeZero D] {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
  {S : Sectors k D} {p ε ε' : ℝ}

theorem boxA2 (hP : ErrLEOnFam2 P S p ε) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k) (θ : LC.Theta2 k) :
    P.error (krausOf (LC.boxA2 S p τ H Y θ)) (krausOf (LC.boxB2 S θ))
      (krausOf_complete (LC.boxA2_iso S hp hτ H Y θ))
      (krausOf_complete (LC.boxB2_iso S θ)) ≤ ε :=
  hP.1 hp τ hτ H Y θ

theorem mixA2 (hP : ErrLEOnFam2 P S p ε) (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k) :
    P.error (krausOf (LC.mixA2 S p 0 0 0 θ)) (krausOf (LC.boxB2 S θ))
      (krausOf_complete (LC.mixA2_iso S hp ⟨by norm_num, by norm_num⟩ 0 0 θ))
      (krausOf_complete (LC.boxB2_iso S θ)) ≤ ε :=
  hP.2 hp θ

theorem toZero (hP : ErrLEOnFam2 P S p ε) : ErrLEOnFam2Zero P S p ε :=
  fun hp θ => hP.1 hp 0 ⟨by norm_num, by norm_num⟩ 0 0 θ

theorem of_errLE (hP : P.ErrLE ε) : ErrLEOnFam2 P S p ε :=
  ⟨fun _ _ _ _ _ _ => hP _ _ _ _, fun _ _ => hP _ _ _ _⟩

theorem mono (hP : ErrLEOnFam2 P S p ε) (hε : ε ≤ ε') : ErrLEOnFam2 P S p ε' :=
  ⟨fun hp τ hτ H Y θ => (hP.1 hp τ hτ H Y θ).trans hε,
    fun hp θ => (hP.2 hp θ).trans hε⟩

theorem fam2_errOn (hP : ErrLEOnFam2 P S p ε) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k) :
    (LC.fam2 S p τ H Y hp hτ).ErrOn P ε :=
  fun θ => hP.1 hp τ hτ H Y θ

theorem nonneg (hP : ErrLEOnFam2 P S p ε) (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ ε :=
  hP.toZero.nonneg hp

theorem of_errOn {Pred : Channel (Fin D) (Fin D) → Channel (Fin D) (Fin D) → Prop}
    (hP : P.ErrOn Pred ε)
    (hA2 : ∀ (hp : p ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
      (H Y : LC.PIdx k) (θ : LC.Theta2 k),
      Pred (ICO.EmbeddingChannels.krausChannel (krausOf (LC.boxA2 S p τ H Y θ))
          (krausOf_complete (LC.boxA2_iso S hp hτ H Y θ)))
        (ICO.EmbeddingChannels.krausChannel (krausOf (LC.boxB2 S θ))
          (krausOf_complete (LC.boxB2_iso S θ))))
    (hMix : ∀ (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k),
      Pred (ICO.EmbeddingChannels.krausChannel (krausOf (LC.mixA2 S p 0 0 0 θ))
          (krausOf_complete (LC.mixA2_iso S hp ⟨by norm_num, by norm_num⟩ 0 0 θ)))
        (ICO.EmbeddingChannels.krausChannel (krausOf (LC.boxB2 S θ))
          (krausOf_complete (LC.boxB2_iso S θ)))) :
    ErrLEOnFam2 P S p ε :=
  ⟨fun hp τ hτ H Y θ => hP _ _ _ _ (hA2 hp τ hτ H Y θ),
    fun hp θ => hP _ _ _ _ (hMix hp θ)⟩

end ErrLEOnFam2

/-- **Swapped regime-2 family error bound** (for box-relabelled protocols `P.relabel` in
`TCRegimeHigh.regime_high_relabel` / `regime_high_s5`): `P` has error `≤ ε` with `boxB2` as box `A`
and `boxA2` / `mixA2` as box `B`. -/
def ErrLEOnFam2Swap {k D : ℕ} [NeZero D]
    (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : Sectors k D) (p ε : ℝ) : Prop :=
  (∀ (hp : p ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k),
    P.error (krausOf (LC.boxB2 S θ)) (krausOf (LC.boxA2 S p τ H Y θ))
      (krausOf_complete (LC.boxB2_iso S θ))
      (krausOf_complete (LC.boxA2_iso S hp hτ H Y θ)) ≤ ε) ∧
  (∀ (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k),
    P.error (krausOf (LC.boxB2 S θ)) (krausOf (LC.mixA2 S p 0 0 0 θ))
      (krausOf_complete (LC.boxB2_iso S θ))
      (krausOf_complete (LC.mixA2_iso S hp ⟨by norm_num, by norm_num⟩ 0 0 θ)) ≤ ε)

theorem errLEOnFam2_relabel_iff {k D : ℕ} [NeZero D]
    {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {S : Sectors k D} {p ε : ℝ} :
    ErrLEOnFam2 P.relabel S p ε ↔ ErrLEOnFam2Swap P S p ε := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun hp τ hτ H Y θ => by simpa [Protocol.error_relabel] using h1 hp τ hτ H Y θ,
      fun hp θ => by simpa [Protocol.error_relabel] using h2 hp θ⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun hp τ hτ H Y θ => by simpa [Protocol.error_relabel] using h1 hp τ hτ H Y θ,
      fun hp θ => by simpa [Protocol.error_relabel] using h2 hp θ⟩

namespace ErrLEOnFam2Swap

variable {k D : ℕ} [NeZero D] {P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
  {S : Sectors k D} {p ε ε' : ℝ}

theorem relabel (hP : ErrLEOnFam2Swap P S p ε) : ErrLEOnFam2 P.relabel S p ε :=
  errLEOnFam2_relabel_iff.2 hP

theorem of_errLE (hP : P.ErrLE ε) : ErrLEOnFam2Swap P S p ε :=
  ⟨fun _ _ _ _ _ _ => hP _ _ _ _, fun _ _ => hP _ _ _ _⟩

theorem mono (hP : ErrLEOnFam2Swap P S p ε) (hε : ε ≤ ε') : ErrLEOnFam2Swap P S p ε' :=
  errLEOnFam2_relabel_iff.1 (hP.relabel.mono hε)

theorem nonneg (hP : ErrLEOnFam2Swap P S p ε) (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ ε :=
  hP.relabel.nonneg hp

theorem of_errOn {Pred : Channel (Fin D) (Fin D) → Channel (Fin D) (Fin D) → Prop}
    (hP : P.ErrOn Pred ε)
    (hA2 : ∀ (hp : p ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
      (H Y : LC.PIdx k) (θ : LC.Theta2 k),
      Pred (ICO.EmbeddingChannels.krausChannel (krausOf (LC.boxB2 S θ))
          (krausOf_complete (LC.boxB2_iso S θ)))
        (ICO.EmbeddingChannels.krausChannel (krausOf (LC.boxA2 S p τ H Y θ))
          (krausOf_complete (LC.boxA2_iso S hp hτ H Y θ))))
    (hMix : ∀ (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k),
      Pred (ICO.EmbeddingChannels.krausChannel (krausOf (LC.boxB2 S θ))
          (krausOf_complete (LC.boxB2_iso S θ)))
        (ICO.EmbeddingChannels.krausChannel (krausOf (LC.mixA2 S p 0 0 0 θ))
          (krausOf_complete (LC.mixA2_iso S hp ⟨by norm_num, by norm_num⟩ 0 0 θ)))) :
    ErrLEOnFam2Swap P S p ε :=
  ⟨fun hp τ hτ H Y θ => hP _ _ _ _ (hA2 hp τ hτ H Y θ),
    fun hp θ => hP _ _ _ _ (hMix hp θ)⟩

end ErrLEOnFam2Swap

/-- **Family-local two-list Lemma 9 interface** (`Lemma9TwoListOn`): same as `Lemma9TwoList`,
requiring the protocol error bound `≤ ε` only on the regime-1 family `LC.famLow (Sectors.std hD) LP`
(`ErrLEOnFamLow`) instead of global `P.ErrLE ε`. -/
def Lemma9TwoListOn : Prop :=
  ∃ (cs : LowConsts) (c₀ κ C : ℝ) (n₉ : ℕ), 0 < c₀ ∧ 0 < κ ∧ 0 < C ∧
    ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₉ ≤ 2 ^ k →
      ∀ (LP : LowParams cs k) (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)),
        P.CountLE LP.mA LP.mB →
        ∀ ε : ℝ, 0 ≤ ε → ErrLEOnFamLow P (Sectors.std hD) LP ε → ε ≤ c₀ * LP.score →
        ∃ (π : Bool)
          (T : LowTest2 (Sectors.std hD) (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
            P π),
          κ * LP.pi (LP.retBudget π) ≤ T.mean ∧ T.normM + T.normD ≤ C * Real.sqrt (LP.outBudget π)

/-- **Family-local equal-budget Lemma 9 interface** (`Lemma9StatementOn`): same as
`Lemma9Statement`, requiring the protocol error bound `≤ ε` only on the equal-budget regime-1
family `(δ / b, γ / b, δ / b, γ / b, 1)` (`ErrLEOnFam1`) instead of global `P.ErrLE ε`. -/
def Lemma9StatementOn : Prop :=
  ∃ (δ γ α c₀ κ C : ℝ) (n₉ : ℕ),
    0 < δ ∧ δ ≤ 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < α ∧ α ≤ 1 ∧ 0 < c₀ ∧ 0 < κ ∧ 0 < C ∧
    ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₉ ≤ 2 ^ k →
      ∀ (b : ℝ) (m : ℕ), 1 ≤ b → b ≤ α * 2 ^ k → (m : ℝ) = b * 4 ^ k →
        ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
          ∀ ε : ℝ, 0 ≤ ε →
            ErrLEOnFam1 (Dat k) P (Sectors.std hD) (δ / b) (γ / b) (δ / b) (γ / b) 1 ε →
            ε ≤ c₀ * δ * γ ^ 2 / b ^ 3 →
          ∃ (π : Bool) (T : LowTest (Sectors.std hD) (δ / b) (γ / b) P π),
            κ * (δ / b) ≤ T.mean ∧ T.normM + T.normD ≤ C * Real.sqrt b

theorem lemma9TwoList_of_twoListOn (h : Lemma9TwoListOn) : Lemma9TwoList := by
  obtain ⟨cs, c₀, κ, C, n₉, hc₀, hκ, hC, hmain⟩ := h
  exact ⟨cs, c₀, κ, C, n₉, hc₀, hκ, hC, fun k D _ hD hn LP P hc ε hε hP hεb =>
    hmain k D hD hn LP P hc ε hε (ErrLEOnFam1.of_errLE hP) hεb⟩

theorem lemma9Statement_of_statementOn (h : Lemma9StatementOn) : Lemma9Statement := by
  obtain ⟨δ, γ, α, c₀, κ, C, n₉, hδ, hδ1, hγ, hγ1, hα, hα1, hc₀, hκ, hC, hmain⟩ := h
  exact ⟨δ, γ, α, c₀, κ, C, n₉, hδ, hδ1, hγ, hγ1, hα, hα1, hc₀, hκ, hC,
    fun k D _ hD hn b m hb hbα hm P hAlt ε hε hP hεb =>
      hmain k D hD hn b m hb hbα hm P hAlt ε hε (ErrLEOnFam1.of_errLE hP) hεb⟩

/-- Specialisation of `Lemma9TwoListOn` to equal budgets (`β = c = b`, `r = 1`, `α' = cs.α / 2`). -/
theorem lemma9StatementOn_of_twoListOn (h : Lemma9TwoListOn) : Lemma9StatementOn := by
  obtain ⟨cs, c₀, κ, C, n₉, hc₀, hκ, hC, hmain⟩ := h
  refine ⟨cs.δ, cs.γ, cs.α / 2, c₀, κ, C, n₉,
    cs.δ_pos, cs.δ_le_one, cs.γ_pos, cs.γ_le_one,
    half_pos cs.α_pos, by linarith [cs.α_le_one], hc₀, hκ, hC, ?_⟩
  intro k D _ hD hn b m hb hbα hm P hAlt ε hε hP hεb
  have hbα' : b ≤ cs.α * 2 ^ k / 2 := by
    simpa [div_mul_eq_mul_div] using hbα
  let LP : LowParams cs k := LowParams.equal cs k b m hb hbα' hm
  have hε' : ε ≤ c₀ * LP.score := by
    change ε ≤ c₀ * (LowParams.equal cs k b m hb hbα' hm).score
    rw [LowParams.equal_score]
    calc ε ≤ c₀ * cs.δ * cs.γ ^ 2 / b ^ 3 := hεb
      _ = c₀ * (cs.δ * cs.γ ^ 2 / b ^ 3) := by ring
  have hP' : ErrLEOnFamLow P (Sectors.std hD) LP ε := by
    change ErrLEOnFam1 (Dat k) P (Sectors.std hD)
      (cs.δ / b) (LP.η b) (cs.δ / b) (LP.η b) 1 ε
    rw [LowParams.equal_η]
    exact hP
  obtain ⟨π, T, hmean, hnorm⟩ := hmain k D hD hn LP P hAlt.countLE ε hε hP' hε'
  have hret : LP.pi (LP.retBudget π) = cs.δ / b := by
    change (LowParams.equal cs k b m hb hbα' hm).pi
        ((LowParams.equal cs k b m hb hbα' hm).retBudget π) = cs.δ / b
    rw [LowParams.equal_retBudget π, LowParams.equal_pi b]
  have hout : LP.outBudget π = b := LowParams.equal_outBudget π
  rw [hret] at hmean
  rw [hout] at hnorm
  have hcast : ∀ (η₀ : ℝ), η₀ = cs.γ / b →
      ∀ (T : LowTest2 (Sectors.std hD) (cs.δ / b) η₀ (cs.δ / b) η₀ 1 P π),
        κ * (cs.δ / b) ≤ T.mean → T.normM + T.normD ≤ C * Real.sqrt b →
        ∃ T' : LowTest (Sectors.std hD) (cs.δ / b) (cs.γ / b) P π,
          κ * (cs.δ / b) ≤ T'.mean ∧ T'.normM + T'.normD ≤ C * Real.sqrt b := by
    rintro _ rfl T' hm' hn'
    exact ⟨T', hm', hn'⟩
  obtain ⟨T', hm', hn'⟩ := hcast (LP.η b) LowParams.equal_η T hmean hnorm
  exact ⟨π, T', hm', hn'⟩

/-- **Family-local two-list Lemma 10 interface** (`Lemma10TwoListOn`): same as `Lemma10TwoList`,
requiring the protocol error bound `≤ ε` only on the regime-2 family at `HP.p` (`ErrLEOnFam2`)
instead of global `P.ErrLE ε`. -/
def Lemma10TwoListOn : Prop :=
  ∃ (cs : HighConsts) (c₀ C : ℝ) (n₁₀ : ℕ), 0 < c₀ ∧ 0 < C ∧
    ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₁₀ ≤ 2 ^ k →
      ∀ (HP : HighParams cs k) (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)),
        P.CountLE HP.m HP.ℓ →
        ∀ ε : ℝ, 0 ≤ ε → ErrLEOnFam2 P (Sectors.std hD) HP.p ε →
          ε ≤ c₀ / (HP.β * HP.b ^ 2) →
        ∃ W : LC.WeightData (Sectors.std hD) HP.p P,
          HP.p / 2 ≤ W.aStar ∧ W.normW ≤ C * Real.sqrt (HP.p * HP.b) ∧
          W.normSecond ≤ C * (HP.b * Real.sqrt HP.β) ∧
          W.normFirst ≤ C * (HP.b * Real.sqrt HP.β)

/-- **Family-local equal-budget Lemma 10 interface** (`Lemma10StatementOn`): same as
`Lemma10Statement`, requiring the protocol error bound `≤ ε` only on the regime-2 family at
`p = δ / b ^ 2` (`ErrLEOnFam2`) instead of global `P.ErrLE ε`. -/
def Lemma10StatementOn : Prop :=
  ∃ (δ c₀ C : ℝ) (n₁₀ : ℕ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < c₀ ∧ 0 < C ∧
    ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₁₀ ≤ 2 ^ k →
      ∀ (b : ℝ) (m : ℕ), (2 : ℝ) ^ k ≤ b → (m : ℝ) = b * 4 ^ k →
        ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
          ∀ ε : ℝ, 0 ≤ ε → ErrLEOnFam2 P (Sectors.std hD) (δ / b ^ 2) ε →
            ε ≤ c₀ / b ^ 3 →
          ∃ W : LC.WeightData (Sectors.std hD) (δ / b ^ 2) P,
            (δ / b ^ 2) / 2 ≤ W.aStar ∧ W.normW ≤ C * Real.sqrt (δ / b) ∧
            W.normSecond ≤ C * b ^ ((3 : ℝ) / 2) ∧ W.normFirst ≤ C * b ^ ((3 : ℝ) / 2)

theorem lemma10TwoList_of_twoListOn (h : Lemma10TwoListOn) : Lemma10TwoList := by
  obtain ⟨cs, c₀, C, n₁₀, hc₀, hC, hmain⟩ := h
  exact ⟨cs, c₀, C, n₁₀, hc₀, hC, fun k D _ hD hn HP P hc ε hε hP hεb =>
    hmain k D hD hn HP P hc ε hε (ErrLEOnFam2.of_errLE hP) hεb⟩

theorem lemma10Statement_of_statementOn (h : Lemma10StatementOn) : Lemma10Statement := by
  obtain ⟨δ, c₀, C, n₁₀, hδ, hδh, hc₀, hC, hmain⟩ := h
  exact ⟨δ, c₀, C, n₁₀, hδ, hδh, hc₀, hC, fun k D _ hD hn b m hb hm P hAlt ε hε hP hεb =>
    hmain k D hD hn b m hb hm P hAlt ε hε (ErrLEOnFam2.of_errLE hP) hεb⟩

/-- Specialisation of `Lemma10TwoListOn` to equal budgets (`β = b`, `p = δ / b²`,
`b √b = b^{3/2}`). -/
theorem lemma10StatementOn_of_twoListOn (h : Lemma10TwoListOn) : Lemma10StatementOn := by
  obtain ⟨cs, c₀, C, n₁₀, hc₀, hC, hmain⟩ := h
  refine ⟨cs.δ, c₀, C, n₁₀, cs.δ_pos, cs.δ_le_half, hc₀, hC, ?_⟩
  intro k D _ hD hn b m hb hm P hAlt ε hε hP hεb
  let HP : HighParams cs k := HighParams.equal cs k b m hb hm
  have hε' : ε ≤ c₀ / (HP.β * HP.b ^ 2) := by
    change ε ≤ c₀ / ((HighParams.equal cs k b m hb hm).β * (HighParams.equal cs k b m hb hm).b ^ 2)
    rw [HighParams.equal_βb2]
    exact hεb
  have hP' : ErrLEOnFam2 P (Sectors.std hD) HP.p ε := by
    change ErrLEOnFam2 P (Sectors.std hD) (HighParams.equal cs k b m hb hm).p ε
    rw [HighParams.equal_p]
    exact hP
  obtain ⟨W, haStar, hW, hSec, hFirst⟩ := hmain k D hD hn HP P hAlt.countLE ε hε hP' hε'
  have hb0 : (0 : ℝ) ≤ b := (by positivity : (0 : ℝ) ≤ 2 ^ k).trans hb
  have hpb : HP.p * HP.b = cs.δ / b := HighParams.equal_pb
  have h32 : HP.b * Real.sqrt HP.β = b ^ ((3 : ℝ) / 2) :=
    TCParamsAux.mul_sqrt_self_eq_rpow hb0
  rw [hpb] at hW
  rw [h32] at hSec hFirst
  have hcast : ∀ (p₀ : ℝ), p₀ = cs.δ / b ^ 2 →
      ∀ (W : LC.WeightData (Sectors.std hD) p₀ P),
        p₀ / 2 ≤ W.aStar → W.normW ≤ C * Real.sqrt (cs.δ / b) →
        W.normSecond ≤ C * b ^ ((3 : ℝ) / 2) → W.normFirst ≤ C * b ^ ((3 : ℝ) / 2) →
        ∃ W' : LC.WeightData (Sectors.std hD) (cs.δ / b ^ 2) P,
          (cs.δ / b ^ 2) / 2 ≤ W'.aStar ∧ W'.normW ≤ C * Real.sqrt (cs.δ / b) ∧
          W'.normSecond ≤ C * b ^ ((3 : ℝ) / 2) ∧ W'.normFirst ≤ C * b ^ ((3 : ℝ) / 2) := by
    rintro _ rfl W' ha hw hs hf
    exact ⟨W', ha, hw, hs, hf⟩
  exact hcast HP.p HighParams.equal_p W haStar hW hSec hFirst

end FamilyLocal

end

end Indefinite.TC
