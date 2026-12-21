import Indefinite.LAppMeanLow
import Indefinite.LAppNormLow
import Indefinite.LAppDerivLow
import Indefinite.TCInterfaces

/-!
# Low-range centered test: Lemma 9 and Lemma 9′ (`LAppLemma9`)

Tier C module `LAppLemma9` (row `LAppLemma9` of Tier C outline Part 5.7, Wave 4,
milestone **M7**).  Imports `LAppMeanLow`, `LAppNormLow`, `LAppDerivLow` and `TCInterfaces` only;
consumers (`TCFinal`) import this file to discharge `TC.Lemma9TwoList` (and `TC.Lemma9Statement`)
modulo `PortBound`.

**Paper.**
* Appendix B (`sections/force.tex`, subsection `sec:both`, Lemma `lem:locations` / Lemma 9):
  equal-budget form (`β = c = b ≤ α n`, `r = 1`), yielding mean `≥ κ (δ / b)` and
  `‖M w_π‖₂ + ‖𝒟 v_π‖₂ ≤ C √b` under `ε ≤ c₀ δ γ² / b³`.
* Appendix D (`sections/weights.tex`, subsection `app:derivlow`, lines 215–306): combines the
  centered mean lower bound (`[L21]`), the test-output norm bound (`[L23]`), and the derivative
  norm bound (`[L25]`).
* Appendix F (`sections/unequal.tex`, subsection `app:separate`, lines 80–94): two-list form
  Lemma 9′ (`[L26]`), with parameters `LP : TC.LowParams cs k`, returning-box budget
  `x = LP.retBudget π`, outward-box budget `y = LP.outBudget π`, mean `≥ κ π_x`, and
  `‖M w_π‖₂ + ‖𝒟 v_π‖₂ ≤ C √y`.

**Plan.**  Tier C outline Part 3.5 (`Lemma9TwoList`, `Lemma9Statement`, `LowTest2`),
Part 3.6, Part 4 resolutions R21 (family-member error hypothesis specialized to `P.ErrLE ε`) and
R22 (`LowTest2` carries the full `BackwardData` fields), Part 5.7 row `LAppLemma9` (`lemma9'` and
`lemma9TwoList_of_portBound : PortBound → Lemma9TwoList`);
lower-bound appendix outline §1.B `[L26]`, §1.F (constant order `δ, γ, λ, α, c₀`, then `n ≥ n₀`),
and §5.3 entry `LAppLemma9`.

## Contents

* **Explicit constants (`lowConsts9`, `c0Lemma9`, `κLemma9`, `CLemma9`, `n9Lemma9`):**
  fixes `δ = 1`, `γ = 1 / (16 Cs²)`, `lam = retLamMax`, `α = retAlphaMax`, `c₀ = c0Ord`,
  `κ = c4Mean`, `C = √(32 / lam³) + √(640 δ / lam³)`, and `n₉ = nMean lowConsts9`, satisfying all
  hypotheses of `LAppMeanLow.mean_ge_out` (`lowConsts9_γ_sq_le`, `lowConsts9_lam_le`,
  `lowConsts9_α_le`).
* **Construction of `TC.LowTest2` (`lowTestOf`):**
  wraps `LAppNormLow.BHt` into `TC.LowTest2.ofIndepH'`, discharging all 8 `BackwardData`
  coefficient obligations (R22): Hermiticity, `SuppLE`, centering, `outOnly`, flow invariance
  under `TC.uFlowOf`, entrywise continuity (`continuous_BHt_pi`), and `LC.IndepH'`.
  Definitional bridges `lowTestOf_Bcoeff`, `lowTestOf_w`, `lowTestOf_Mtest`, `lowTestOf_Dv` and
  `lowTestOf_mean` match `LAppNormLow.BH`, `LApp.wLow`, `LAppMeanLow.MlowOut` and
  `LAppDerivLow.DvLow` by `rfl`.
* **Norm bounds and witness properties:**
  * `norm_lowGenOut_le` (`‖K_H‖ ≤ 1`) and `lowCorrOut_mem_unitaryGroup`;
  * `lowTestOf_normM_le_low` (from `LAppNormLow.norm_M_le_low`), `lowTestOf_normD_le_low` (from
    `LAppDerivLow.deriv_norm_le_low`), and `lowTestOf_norm_sum_le_low`;
  * `witness_props` (contraction, entrywise continuity and `uFlowOf`-invariance for the two
    defect pairs `(defect Yh, 1)` and `(defect Xh, defect Zh)` returned by `mean_ge_out`).
* **Main theorems (`[L26]`):**
  * **`lemma9'`** (general valid `cs : TC.LowConsts`, family-member error hypothesis, R21);
  * `lemma9'_of_errLE` (wrapper from `P.ErrLE ε`);
  * **`lemma9TwoList_of_portBound`** (`PortBound → TC.Lemma9TwoList`);
  * `lemma9Statement_of_portBound` (`PortBound → TC.Lemma9Statement`, via
    `TC.lemma9Statement_of_twoList`).

## Conventions

* `Matrix.Norms.L2Operator` is opened only in the sections that mention matrix operator norms
  `‖·‖` (`WitnessHelpers`), keeping `Pi.topologicalSpace` as the default topology for `Continuous`
  on matrix-valued maps (matching `TC.LowTest2.continuous_coeff`, `TC.continuous_defect`,
  `LAppMeanLow.mean_ge_out` and `LAppDerivLow.deriv_norm_le_low`).
* `LP.retBudget π` and `LP.outBudget π` are definitionally `if π then LP.β else LP.c` and
  `outLen LP π = if π then LP.c else LP.β`.

## Proof routes

* `continuous_BHt_pi`: bridge `Pi.topologicalSpace` and `Matrix.Norms.L2Operator` topology on the
  finite-dimensional spaces `CMatrix (TC.Dat k)` and `CMatrix (LC.Ref k × LowEnv P k (TC.Dat k))`
  (via `LinearMap.continuous_of_finiteDimensional` on `id`, or `continuous_pi_iff`), then apply
  `LAppNormLow.continuous_BHt`.
* `norm_lowGenOut_le`: verify `(lowGenOut S π H)ᴴ * lowGenOut S π H =
  Matrix.single (LC.orderCtrl π) (LC.orderCtrl π) 1 ⊗ₖ S.pathProj .zero` using
  `S.conjTranspose_coreOp`, `S.coreOp_mul_coreOp`, `LC.pauli_isHermitian`, `LC.pauli_mul_self`
  and `Matrix.single_mul_single_same`; show this Hermitian idempotent is `≤ 1` and apply
  `TC.norm_le_of_gram` with `c = 1`.
* `lowCorrOut_mem_unitaryGroup`: `Matrix.mem_unitaryGroup_iff`, `Matrix.star_eq_conjTranspose`,
  then the same calculation as `hout` in `TC.lowCorr_mem_unitaryGroup` (`TCInterfacesA.lean`).
* `lowTestOf_normM_le_low`: square `LAppNormLow.norm_M_le_low` pointwise with
  `K H := lowGenOut S π H.1` (`norm_lowGenOut_le`), `C := TC.lowCorrOut S π ϕ`
  (`lowCorrOut_mem_unitaryGroup`), and `hψ := (LC.basisInput_norm S π).le`; rewrite with
  `lowTestOf_w` and `lowTestOf_Mtest`, integrate over the probability measure `LC.mu1 k (TC.Dat k)`
  using `LC.integrable_compact_of_continuous` (`T.continuous_Mtest`, `T.continuous_w`) and
  `MeasureTheory.integral_mono`, then take `Real.sqrt`.
* `lemma9'`: call `mean_ge_out P hPB LP S hCount hγ hlam hα hn hε hsmall` to obtain
  `(π, D_op, E_op, hDE, hmean)`; extract contraction, entrywise continuity and `uFlowOf`-invariance
  from `witness_props hDE`; construct `T := lowTestOf P S ... π (outTheta LP π) cs.lam D_op E_op
  ...`; rewrite `hmean` via `lowTestOf_mean` and bound `T.normM + T.normD` by
  `lowTestOf_norm_sum_le_low`.

Private helpers go in the namespace `Indefinite.LApp.LAppLemma9Aux`.
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Explicit constants for Lemma 9′ (§1.F) -/

section Constants

/-- Explicit `TC.LowConsts` for `lemma9TwoList_of_portBound` in the §1.F order
(`δ, γ, lam, α ∈ (0, 1]`): `δ = 1`, `γ = 1 / (16 Cs²)`, `lam = retLamMax`, `α = retAlphaMax`. -/
def lowConsts9 : TC.LowConsts where
  δ := 1
  γ := 1 / (16 * Cs ^ 2)
  lam := retLamMax
  α := retAlphaMax
  δ_pos := one_pos
  δ_le_one := le_rfl
  γ_pos := by
    have := Cs_pos
    positivity
  γ_le_one := by
    rw [Cs_eq]
    norm_num
  lam_pos := retLamMax_pos
  lam_le_one := retLamMax_le_quarter.trans (by norm_num)
  α_pos := retAlphaMax_pos
  α_le_one := retAlphaMax_le_one

theorem lowConsts9_γ_sq_le : 4 * Cs ^ 4 * lowConsts9.γ ^ 2 ≤ 1 / 64 := by
  have hCs : Cs ≠ 0 := Cs_pos.ne'
  show 4 * Cs ^ 4 * (1 / (16 * Cs ^ 2)) ^ 2 ≤ 1 / 64
  field_simp [hCs]
  norm_num

theorem lowConsts9_lam_le : lowConsts9.lam ≤ retLamMax := le_rfl

theorem lowConsts9_α_le : lowConsts9.α ≤ retAlphaMax := le_rfl

/-- Small-error constant `c₀` of `lemma9TwoList_of_portBound` (`= c0Ord = 1 / 64`). -/
def c0Lemma9 : ℝ := c0Ord

theorem c0Lemma9_pos : 0 < c0Lemma9 := c0Ord_pos

/-- Mean lower-bound constant `κ` of `lemma9TwoList_of_portBound` (`= c4Mean`). -/
def κLemma9 : ℝ := c4Mean

theorem κLemma9_pos : 0 < κLemma9 := c4Mean_pos

/-- Norm upper-bound constant `C` of `lemma9TwoList_of_portBound`:
`√(32 / λ³) + √(640 δ / λ³)`. -/
def CLemma9 : ℝ :=
  Real.sqrt (32 / lowConsts9.lam ^ 3) +
    Real.sqrt (640 * lowConsts9.δ / lowConsts9.lam ^ 3)

theorem CLemma9_pos : 0 < CLemma9 := by
  have hlam : 0 < lowConsts9.lam := lowConsts9.lam_pos
  have hδ : 0 < lowConsts9.δ := lowConsts9.δ_pos
  unfold CLemma9
  positivity

/-- Dimension threshold `n₉` of `lemma9TwoList_of_portBound` (`= nMean lowConsts9`). -/
def n9Lemma9 : ℕ := nMean lowConsts9

end Constants

/-! ### Construction of `TC.LowTest2` from `BHt` (R22) -/

section LowTestConstruction

variable {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

namespace LAppLemma9Aux

section TopologyBridge

open scoped Matrix.Norms.L2Operator

private theorem continuous_BHt_entry {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (π : Bool) (θ lam : ℝ)
    (D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
    (hD_cont : ∀ i j, Continuous fun ϕ => D_op ϕ i j)
    (hE_cont : ∀ i j, Continuous fun ϕ => E_op ϕ i j)
    (H : LC.PIdx k) (t : Fin P.L) (a b : LC.Ref k × LowEnv P k (TC.Dat k)) :
    Continuous fun ϕ : LC.Theta1 k (TC.Dat k) =>
      BHt P k (TC.Dat k) π θ lam (D_op ϕ) (E_op ϕ) H t a b := by
  have hmat : ∀ {α : Type} [Fintype α] [DecidableEq α]
      (M : LC.Theta1 k (TC.Dat k) → CMatrix α),
      (∀ i j, Continuous fun ϕ => M ϕ i j) → Continuous M := fun M hM => by
    have heq : M = fun ϕ => ∑ i, ∑ j, M ϕ i j • Matrix.single i j (1 : ℂ) := by
      funext ϕ; ext u v
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ v) h
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [ha]
      · intro h; exact absurd (Finset.mem_univ u) h
    rw [heq]
    exact continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (hM i j).smul continuous_const
  have hB := continuous_BHt (κ := TC.Dat k) P π θ lam (hmat D_op hD_cont) (hmat E_op hE_cont) H t
  have heval : Continuous fun M : CMatrix (LC.Ref k × LowEnv P k (TC.Dat k)) => M a b :=
    ({ toFun := fun M => M a b
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } :
        CMatrix (LC.Ref k × LowEnv P k (TC.Dat k)) →ₗ[ℂ] ℂ).continuous_of_finiteDimensional
  exact heval.comp hB

end TopologyBridge

private theorem integrable_normSq_Mtest_w {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S : TC.Sectors k D) (π : Bool)
    (T : TC.LowTest2 S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r P π) :
    Integrable (fun ϕ => ∑ ω, ‖(T.Mtest ϕ *ᵥ T.w ϕ) ω‖ ^ 2) (LC.mu1 k (TC.Dat k)) := by
  refine LC.integrable_compact_of_continuous (LC.mu1 k (TC.Dat k)) ?_
  have hvec : Continuous fun ϕ => T.Mtest ϕ *ᵥ T.w ϕ :=
    T.continuous_Mtest.matrix_mulVec T.continuous_w
  exact continuous_finsetSum _ fun ω _ => (((continuous_apply ω).comp hvec).norm.pow 2)

private theorem MlowBH_eq_BH {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k) :
    MlowBH P k κ π θ lam D₀ E₀ H = BH P k κ π θ lam D₀ E₀ H := by
  unfold MlowBH BH BHt BHtSet
  rfl

private theorem corrLow_eq_lowCorrOut_kron {D k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) (π : Bool) (ϕ : LC.Theta1 k κ) :
    corrLow S π ϕ = TC.lowCorrOut S π ϕ ⊗ₖ (1 : CMatrix (LC.Ref k)) := by
  unfold corrLow TC.lowCorrOut path0RotLow TC.lowPath0Rot retPairLow TC.lowRetPair
  rfl

end LAppLemma9Aux

/-- Entrywise continuity of `LAppNormLow.BHt` (bridging the `Pi.topologicalSpace` default of
`TC.LowTest2.continuous_coeff` to `LAppNormLow.continuous_BHt`). -/
theorem continuous_BHt_pi (π : Bool) (θ lam : ℝ)
    (D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
    (hD_cont : ∀ i j, Continuous fun ϕ => D_op ϕ i j)
    (hE_cont : ∀ i j, Continuous fun ϕ => E_op ϕ i j)
    (H : LC.PIdx k) (t : Fin P.L) :
    Continuous fun ϕ : LC.Theta1 k (TC.Dat k) =>
      BHt P k (TC.Dat k) π θ lam (D_op ϕ) (E_op ϕ) H t :=
  continuous_pi fun a => continuous_pi fun b =>
    LAppLemma9Aux.continuous_BHt_entry P π θ lam D_op E_op hD_cont hE_cont H t a b

/-- Assemble the `BHt` test coefficients into a full `TC.LowTest2` (carrying all `BackwardData`
obligations, master plan R22) for any entrywise-continuous `uFlowOf`-invariant families
`D_op, E_op`. -/
def lowTestOf (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool) {θ lam : ℝ}
    (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
    (hD_cont : ∀ i j, Continuous fun ϕ => D_op ϕ i j)
    (hE_cont : ∀ i j, Continuous fun ϕ => E_op ϕ i j)
    (hD_inv : ∀ H z ϕ, D_op (TC.uFlowOf π H z ϕ) = D_op ϕ)
    (hE_inv : ∀ H z ϕ, E_op (TC.uFlowOf π H z ϕ) = E_op ϕ) :
    TC.LowTest2 S pA ηA pB ηB r P π :=
  TC.LowTest2.ofIndepH'
    (fun H t ϕ => BHt P k (TC.Dat k) π θ lam (D_op ϕ) (E_op ϕ) H.1 t)
    (fun H t ϕ => BHt_isHermitian P π hθ hlam (D_op ϕ) (E_op ϕ) H.1 t)
    (fun H t ϕ => BHt_suppLE P π hθ hlam (D_op ϕ) (E_op ϕ) H.1 t)
    (fun H t ϕ => BHt_centered P S pA ηA pB ηB r ϕ π θ lam (D_op ϕ) (E_op ϕ) H.1 t)
    (fun H t ϕ ht => BHt_eq_zero_of_retBox P π θ lam (D_op ϕ) (E_op ϕ) H.1 ht)
    (fun H t z ϕ => by simp only [hD_inv H.1 z ϕ, hE_inv H.1 z ϕ])
    (fun H t => continuous_BHt_pi P π θ lam D_op E_op hD_cont hE_cont H.1 t)
    (fun H t ϕ => BHt_indepH' P π θ lam (D_op ϕ) (E_op ϕ) H.1 t)

section LowTestSimp

variable (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool) {θ lam : ℝ}
  (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
  (D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
  (hD_cont : ∀ i j, Continuous fun ϕ => D_op ϕ i j)
  (hE_cont : ∀ i j, Continuous fun ϕ => E_op ϕ i j)
  (hD_inv : ∀ H z ϕ, D_op (TC.uFlowOf π H z ϕ) = D_op ϕ)
  (hE_inv : ∀ H z ϕ, E_op (TC.uFlowOf π H z ϕ) = E_op ϕ)

@[simp] theorem lowTestOf_coeff (H : {H : LC.PIdx k // H ≠ 0}) (t : Fin P.L)
    (ϕ : LC.Theta1 k (TC.Dat k)) :
    (lowTestOf P S pA ηA pB ηB r π hθ hlam D_op E_op hD_cont hE_cont hD_inv hE_inv).coeff H t ϕ =
      BHt P k (TC.Dat k) π θ lam (D_op ϕ) (E_op ϕ) H.1 t :=
  rfl

@[simp] theorem lowTestOf_Bcoeff (H : {H : LC.PIdx k // H ≠ 0}) (ϕ : LC.Theta1 k (TC.Dat k)) :
    (lowTestOf P S pA ηA pB ηB r π hθ hlam D_op E_op hD_cont hE_cont hD_inv hE_inv).Bcoeff H ϕ =
      BH P k (TC.Dat k) π θ lam (D_op ϕ) (E_op ϕ) H.1 :=
  rfl

@[simp] theorem lowTestOf_w (ϕ : LC.Theta1 k (TC.Dat k)) :
    (lowTestOf P S pA ηA pB ηB r π hθ hlam D_op E_op hD_cont hE_cont hD_inv hE_inv).w ϕ =
      wLow P S pA ηA pB ηB r π ϕ :=
  rfl

@[simp] theorem lowTestOf_Mtest (ϕ : LC.Theta1 k (TC.Dat k)) :
    (lowTestOf P S pA ηA pB ηB r π hθ hlam D_op E_op hD_cont hE_cont hD_inv hE_inv).Mtest ϕ =
      MlowOut P S π θ lam (D_op ϕ) (E_op ϕ) :=
  rfl

@[simp] theorem lowTestOf_Dv (ϕ : LC.Theta1 k (TC.Dat k)) :
    (lowTestOf P S pA ηA pB ηB r π hθ hlam D_op E_op hD_cont hE_cont hD_inv hE_inv).Dv ϕ =
      DvLow P k (TC.Dat k) π θ lam (D_op ϕ) (E_op ϕ) S pA ηA pB ηB r ϕ (LC.basisInput S π) :=
  rfl

@[simp] theorem lowTestOf_mean :
    (lowTestOf P S pA ηA pB ηB r π hθ hlam D_op E_op hD_cont hE_cont hD_inv hE_inv).mean =
      ∫ ϕ, (star (wLow P S pA ηA pB ηB r π ϕ) ⬝ᵥ
        (MlowOut P S π θ lam (D_op ϕ) (E_op ϕ) *ᵥ wLow P S pA ηA pB ηB r π ϕ)).re
        ∂LC.mu1 k (TC.Dat k) :=
  rfl

end LowTestSimp

end LowTestConstruction

/-! ### Output-generator contraction, norm bounds, and witness properties -/

section WitnessHelpers

open scoped Matrix.Norms.L2Operator

variable {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

/-- Output-space factor `K_H` of `TC.lowGen S π H = K_H ⊗ₖ 1_{Ref}`. -/
def lowGenOut (S : TC.Sectors k D) (π : Bool) (H : LC.PIdx k) : CMatrix (Fin 2 × Fin D) :=
  (Matrix.single (LC.orderCtrl π) (LC.orderCtrl π) 1 : CMatrix (Fin 2)) ⊗ₖ
    S.coreOp (Matrix.single .zero .zero 1) 1 (LC.pauli H)

theorem norm_lowGenOut_le (S : TC.Sectors k D) (π : Bool) (H : LC.PIdx k) :
    ‖lowGenOut S π H‖ ≤ 1 := by
  have hsingle : ∀ {ι : Type} [DecidableEq ι] (c : ι),
      (Matrix.single c c (1 : ℂ))ᴴ = Matrix.single c c 1 := fun c => by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
  set G : CMatrix (Fin 2 × Fin D) := (lowGenOut S π H)ᴴ * lowGenOut S π H
  have hG : G = (Matrix.single (LC.orderCtrl π) (LC.orderCtrl π) 1 : CMatrix (Fin 2)) ⊗ₖ
      S.pathProj .zero := by
    simp only [G, lowGenOut, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      hsingle, S.conjTranspose_coreOp, Matrix.conjTranspose_one, (LC.pauli_isHermitian H).eq,
      Matrix.single_mul_single_same, mul_one, S.coreOp_mul_coreOp, LC.pauli_mul_self,
      TC.Sectors.pathProj]
  have hGh : Gᴴ = G := by
    rw [hG, Matrix.conjTranspose_kronecker, hsingle, S.conjTranspose_pathProj]
  have hGidem : G * G = G := by
    rw [hG, ← Matrix.mul_kronecker_mul, Matrix.single_mul_single_same, mul_one,
      S.pathProj_mul_pathProj_self]
  have hsub : ((1 ^ 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 2 × Fin D)) - G =
      (1 - G)ᴴ * (1 - G) := by
    simp only [one_pow, Complex.ofReal_one, one_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hGh, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hGidem]
    abel
  have hle : G ≤ ((1 ^ 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 2 × Fin D)) := by
    rw [Matrix.le_iff, hsub]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - G)
  exact TC.norm_le_of_gram zero_le_one hle

theorem lowCorrOut_mem_unitaryGroup (S : TC.Sectors k D) (π : Bool)
    (ϕ : LC.Theta1 k (TC.Dat k)) :
    TC.lowCorrOut S π ϕ ∈ Matrix.unitaryGroup (Fin 2 × Fin D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have h := Matrix.mem_unitaryGroup_iff.mp (TC.lowCorr_mem_unitaryGroup S π ϕ)
  rw [Matrix.star_eq_conjTranspose, TC.lowCorr, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one] at h
  ext i j
  let r₀ : LC.Ref k := (0, fun _ => 0, 0)
  have hij := congrFun (congrFun h (i, r₀)) (j, r₀)
  simpa [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq] using hij

/-- `L²` output-test norm bound for `lowTestOf` in the low range (from `LAppNormLow.norm_M_le_low`). -/
theorem lowTestOf_normM_le_low {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S : TC.Sectors k D)
    (π : Bool) (D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
    (hD_cont : ∀ i j, Continuous fun ϕ => D_op ϕ i j)
    (hE_cont : ∀ i j, Continuous fun ϕ => E_op ϕ i j)
    (hD_inv : ∀ H z ϕ, D_op (TC.uFlowOf π H z ϕ) = D_op ϕ)
    (hE_inv : ∀ H z ϕ, E_op (TC.uFlowOf π H z ϕ) = E_op ϕ)
    (hD : ∀ ϕ, ‖D_op ϕ‖ ≤ 1) (hE : ∀ ϕ, ‖E_op ϕ‖ ≤ 1) :
    (lowTestOf P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π
      (outTheta_pos LP π).le cs.lam_pos.le D_op E_op hD_cont hE_cont hD_inv hE_inv).normM ≤
      Real.sqrt (32 / cs.lam ^ 3 * outLen LP π) := by
  set T := lowTestOf P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π
    (outTheta_pos LP π).le cs.lam_pos.le D_op E_op hD_cont hE_cont hD_inv hE_inv
  have hpA : LP.p LP.β ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
  have hηA : LP.η LP.β ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
  have hpB : LP.p LP.c ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
  have hηB : LP.η LP.c ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
  have hr : LP.r ∈ Set.Icc (0 : ℝ) 1 := ⟨LP.r_pos.le, LP.r_le⟩
  have hc_nn : 0 ≤ 32 / cs.lam ^ 3 * outLen LP π := by
    have := cs.lam_pos; have := outLen_pos LP π; positivity
  have hpt : ∀ ϕ : LC.Theta1 k (TC.Dat k),
      ∑ ω, ‖(T.Mtest ϕ *ᵥ T.w ϕ) ω‖ ^ 2 ≤ 32 / cs.lam ^ 3 * outLen LP π := by
    intro ϕ
    have hsqrt := norm_M_le_low P LP S hpA hηA hpB hηB hr ϕ π (hD ϕ) (hE ϕ)
      (fun H => lowGenOut S π H.1) (fun H => norm_lowGenOut_le S π H.1)
      (TC.lowCorrOut S π ϕ) (lowCorrOut_mem_unitaryGroup S π ϕ) (LC.basisInput_norm S π).le
    have hsq := (Real.sqrt_le_sqrt_iff hc_nn).mp hsqrt
    have hvec : T.Mtest ϕ *ᵥ T.w ϕ =
        ∑ H : {H : LC.PIdx k // H ≠ 0},
          LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k))
            (lowGenOut S π H.1 ⊗ₖ (1 : CMatrix (LC.Ref k))) *ᵥ
            (LC.lift P (BH P k (TC.Dat k) π (outTheta LP π) cs.lam (D_op ϕ) (E_op ϕ) H.1) *ᵥ
              ((LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k))
                (TC.lowCorrOut S π ϕ ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *ᵥ
                LC.final P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) ϕ).iso
                  (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r ϕ).iso (LC.basisInput S π))) := by
      dsimp only [T]
      rw [lowTestOf_Mtest, lowTestOf_w]
      unfold MlowOut wLow
      rw [Matrix.sum_mulVec, LAppLemma9Aux.corrLow_eq_lowCorrOut_kron]
      refine Finset.sum_congr rfl fun H _ => ?_
      rw [← Matrix.mulVec_mulVec, LAppLemma9Aux.MlowBH_eq_BH]
      rfl
    rwa [hvec]
  have hint := integral_mono (LAppLemma9Aux.integrable_normSq_Mtest_w P LP S π T)
    (integrable_const (32 / cs.lam ^ 3 * outLen LP π)) hpt
  rw [integral_const, probReal_univ, one_smul] at hint
  exact Real.sqrt_le_sqrt hint

/-- `L²` derivative norm bound for `lowTestOf` in the low range
(from `LAppDerivLow.deriv_norm_le_low`). -/
theorem lowTestOf_normD_le_low {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S : TC.Sectors k D)
    (hCount : P.CountLE LP.mA LP.mB) (π : Bool)
    (D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
    (hD_cont : ∀ i j, Continuous fun ϕ => D_op ϕ i j)
    (hE_cont : ∀ i j, Continuous fun ϕ => E_op ϕ i j)
    (hD_inv : ∀ H z ϕ, D_op (TC.uFlowOf π H z ϕ) = D_op ϕ)
    (hE_inv : ∀ H z ϕ, E_op (TC.uFlowOf π H z ϕ) = E_op ϕ)
    (hD : ∀ ϕ, ‖D_op ϕ‖ ≤ 1) (hE : ∀ ϕ, ‖E_op ϕ‖ ≤ 1) :
    (lowTestOf P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π
      (outTheta_pos LP π).le cs.lam_pos.le D_op E_op hD_cont hE_cont hD_inv hE_inv).normD ≤
      Real.sqrt (640 * cs.δ / cs.lam ^ 3 * outLen LP π) := by
  exact deriv_norm_le_low P LP hCount S π D_op E_op hD_cont hE_cont hD hE (LC.basisInput_norm S π).le

/-- Combined `L²` norm bound `normM + normD ≤ (√(32 / λ³) + √(640 δ / λ³)) √y`. -/
theorem lowTestOf_norm_sum_le_low {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S : TC.Sectors k D)
    (hCount : P.CountLE LP.mA LP.mB) (π : Bool)
    (D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
    (hD_cont : ∀ i j, Continuous fun ϕ => D_op ϕ i j)
    (hE_cont : ∀ i j, Continuous fun ϕ => E_op ϕ i j)
    (hD_inv : ∀ H z ϕ, D_op (TC.uFlowOf π H z ϕ) = D_op ϕ)
    (hE_inv : ∀ H z ϕ, E_op (TC.uFlowOf π H z ϕ) = E_op ϕ)
    (hD : ∀ ϕ, ‖D_op ϕ‖ ≤ 1) (hE : ∀ ϕ, ‖E_op ϕ‖ ≤ 1) :
    let T := lowTestOf P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π
      (outTheta_pos LP π).le cs.lam_pos.le D_op E_op hD_cont hE_cont hD_inv hE_inv
    T.normM + T.normD ≤
      (Real.sqrt (32 / cs.lam ^ 3) + Real.sqrt (640 * cs.δ / cs.lam ^ 3)) *
        Real.sqrt (LP.outBudget π) := by
  dsimp only
  have hM := lowTestOf_normM_le_low P LP S π D_op E_op hD_cont hE_cont hD_inv hE_inv hD hE
  have hD' := lowTestOf_normD_le_low P LP S hCount π D_op E_op hD_cont hE_cont hD_inv hE_inv hD hE
  have hout : outLen LP π = LP.outBudget π := by cases π <;> rfl
  rw [hout, Real.sqrt_mul (by have := cs.lam_pos; positivity)] at hM
  rw [hout, Real.sqrt_mul (by have := cs.lam_pos; have := cs.δ_pos; positivity)] at hD'
  linarith

/-- Contraction, entrywise continuity and `uFlowOf`-invariance for the two defect pairs
`{(D_Y, 1), (D_X, D_Z)}` returned by `LAppMeanLow.mean_ge_out`. -/
theorem witness_props {π : Bool} {D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k)}
    (hDE : (π = true ∧ D_op = (fun ϕ => TC.defect ϕ.Yh) ∧ E_op = fun _ => 1) ∨
      (π = false ∧ D_op = (fun ϕ => TC.defect ϕ.Xh) ∧ E_op = fun ϕ => TC.defect ϕ.Zh)) :
    (∀ ϕ, ‖D_op ϕ‖ ≤ 1) ∧ (∀ ϕ, ‖E_op ϕ‖ ≤ 1) ∧
      (∀ i j, Continuous fun ϕ => D_op ϕ i j) ∧ (∀ i j, Continuous fun ϕ => E_op ϕ i j) ∧
      (∀ H z ϕ, D_op (TC.uFlowOf π H z ϕ) = D_op ϕ) ∧
      (∀ H z ϕ, E_op (TC.uFlowOf π H z ϕ) = E_op ϕ) := by
  rcases hDE with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨fun _ => TC.norm_defect_le _, fun _ => TC.norm_one_le, ?_,
      fun _ _ => continuous_const, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    intro i j
    exact (continuous_apply j).comp ((continuous_apply i).comp
      (TC.continuous_defect.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))))
  · refine ⟨fun _ => TC.norm_defect_le _, fun _ => TC.norm_defect_le _, ?_, ?_,
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    · intro i j
      exact (continuous_apply j).comp ((continuous_apply i).comp
        (TC.continuous_defect.comp (continuous_fst.comp continuous_fst)))
    · intro i j
      exact (continuous_apply j).comp ((continuous_apply i).comp
        (TC.continuous_defect.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))))

end WitnessHelpers

/-! ### Main theorems: Lemma 9′, `Lemma9TwoList` and `Lemma9Statement` (`[L26]`) -/

section Main

/-- **Two-list Lemma 9′ (`[L26]`, family-member error hypothesis, R21 & R22):**
for any valid `cs : TC.LowConsts` with `4 Cs⁴ γ² ≤ 1/64`, `lam ≤ retLamMax`, `α ≤ retAlphaMax`,
dimension `2^k ≥ nMean cs`, and protocol with `CountLE LP.mA LP.mB` whose error on the regime-1
family is at most `ε ≤ c0Ord * LP.score`, there exist an order `π` and a full
`TC.LowTest2` (carrying all `BackwardData` fields) with mean at least `c4Mean * LP.pi x` and
`normM + normD ≤ (√(32 / λ³) + √(640 δ / λ³)) √y`, where `(x, y) = (LP.retBudget π, LP.outBudget π)`. -/
theorem lemma9' {D k : ℕ} [NeZero D]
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
    ∃ (π : Bool)
      (T : TC.LowTest2 S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r P π),
      c4Mean * LP.pi (LP.retBudget π) ≤ T.mean ∧
        T.normM + T.normD ≤
          (Real.sqrt (32 / cs.lam ^ 3) + Real.sqrt (640 * cs.δ / cs.lam ^ 3)) *
            Real.sqrt (LP.outBudget π) := by
  obtain ⟨π, D_op, E_op, hDE, hmean⟩ :=
    mean_ge_out P hPB LP S hCount hγ hlam hα hn hε hsmall
  obtain ⟨hD, hE, hD_cont, hE_cont, hD_inv, hE_inv⟩ := witness_props hDE
  refine ⟨π, lowTestOf P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π
    (outTheta_pos LP π).le cs.lam_pos.le D_op E_op hD_cont hE_cont hD_inv hE_inv, ?_, ?_⟩
  · rw [lowTestOf_mean]
    simpa only [TC.LowParams.retBudget] using hmean
  · exact lowTestOf_norm_sum_le_low P LP S hCount π D_op E_op hD_cont hE_cont hD_inv hE_inv hD hE

/-- Wrapper for `lemma9'` from `P.ErrLE ε` (R21). -/
theorem lemma9'_of_errLE {D k : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hPB : PortBound)
    {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S : TC.Sectors k D)
    (hCount : P.CountLE LP.mA LP.mB)
    (hγ : 4 * Cs ^ 4 * cs.γ ^ 2 ≤ 1 / 64)
    (hlam : cs.lam ≤ retLamMax) (hα : cs.α ≤ retAlphaMax)
    (hn : nMean cs ≤ 2 ^ k) {ε : ℝ}
    (hP : P.ErrLE ε) (hsmall : ε ≤ c0Ord * LP.score) :
    ∃ (π : Bool)
      (T : TC.LowTest2 S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r P π),
      c4Mean * LP.pi (LP.retBudget π) ≤ T.mean ∧
        T.normM + T.normD ≤
          (Real.sqrt (32 / cs.lam ^ 3) + Real.sqrt (640 * cs.δ / cs.lam ^ 3)) *
            Real.sqrt (LP.outBudget π) :=
  lemma9' P hPB LP S hCount hγ hlam hα hn (fun _ => hP _ _ _ _) hsmall

/-- **Discharge of `TC.Lemma9TwoList` modulo `PortBound`** (master plan Part 5.7, milestone M7). -/
theorem lemma9TwoList_of_portBound (hPB : PortBound) : TC.Lemma9TwoList := by
  refine ⟨lowConsts9, c0Lemma9, κLemma9, CLemma9, n9Lemma9,
    c0Lemma9_pos, κLemma9_pos, CLemma9_pos, ?_⟩
  intro k D _ hD hn LP P hCount ε _ hP hsmall
  exact lemma9'_of_errLE P hPB LP (TC.Sectors.std hD) hCount
    lowConsts9_γ_sq_le lowConsts9_lam_le lowConsts9_α_le hn hP hsmall

/-- **Discharge of `TC.Lemma9Statement` modulo `PortBound`** (paper's equal-budget Lemma 9,
via `TC.lemma9Statement_of_twoList`). -/
theorem lemma9Statement_of_portBound (hPB : PortBound) : TC.Lemma9Statement :=
  TC.lemma9Statement_of_twoList (lemma9TwoList_of_portBound hPB)

/-- **Family-local discharge of `TC.Lemma9TwoListOn` modulo `PortBound`**: wraps `lemma9'`
directly using `TC.ErrLEOnFamLow` instead of global `P.ErrLE ε`. -/
theorem lemma9TwoListOn_of_portBound (hPB : PortBound) : TC.Lemma9TwoListOn := by
  refine ⟨lowConsts9, c0Lemma9, κLemma9, CLemma9, n9Lemma9,
    c0Lemma9_pos, κLemma9_pos, CLemma9_pos, ?_⟩
  intro k D _ hD hn LP P hCount ε _ hP hsmall
  exact lemma9' P hPB LP (TC.Sectors.std hD) hCount
    lowConsts9_γ_sq_le lowConsts9_lam_le lowConsts9_α_le hn
    (fun θ => hP
      ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
      ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
      ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
      ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
      ⟨LP.r_pos.le, LP.r_le⟩ θ) hsmall

/-- **Family-local discharge of `TC.Lemma9StatementOn` modulo `PortBound`** (via
`TC.lemma9StatementOn_of_twoListOn`). -/
theorem lemma9StatementOn_of_portBound (hPB : PortBound) : TC.Lemma9StatementOn :=
  TC.lemma9StatementOn_of_twoListOn (lemma9TwoListOn_of_portBound hPB)

/-- **Concrete v2 Lemma 16 (`lemma9_concrete_BHtSet`):**
under the family-local error bound `TC.ErrLEOnFamLow P S LP ε` with `ε ≤ c0Lemma9 * LP.score`,
there exist an order `π`, the explicit defect-pair contractions `(D_op, E_op)` (`(D_Y, 1)` for
`π = true` or `(D_X, D_Z)` for `π = false`), and a `TC.LowTest2` `T` whose:
- slot-`t` coefficient `T.coeff H t ϕ` equals `BHtSet` on the opposite tagged lists
  `t ∈ slotSet P π` vs `s ∈ (slotSet P (!π)).filter (· < t)` (`s < t`) with weights `BtEnv` at
  `outTheta LP π`, `EstEnv` at `lowConsts9.lam`, and normalized `avAt (Oreg t)` centering;
- output test `T.Mtest ϕ` equals `MlowOut` at the same parameters;
- derivative `T.Dv ϕ` equals `DvLow` (summing over all returning-slot variations);
- mean and norms satisfy `κLemma9 * LP.pi (LP.retBudget π) ≤ T.mean` and
  `T.normM + T.normD ≤ CLemma9 * Real.sqrt (LP.outBudget π)`. -/
theorem lemma9_concrete_BHtSet {D k : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hPB : PortBound)
    (LP : TC.LowParams lowConsts9 k) (S : TC.Sectors k D)
    (hCount : P.CountLE LP.mA LP.mB) (hn : n9Lemma9 ≤ 2 ^ k) {ε : ℝ}
    (hP : TC.ErrLEOnFamLow P S LP ε) (hsmall : ε ≤ c0Lemma9 * LP.score) :
    ∃ (π : Bool)
      (D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
      (T : TC.LowTest2 S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r P π),
      ((π = true ∧ D_op = (fun ϕ => TC.defect ϕ.Yh) ∧ E_op = fun _ => 1) ∨
        (π = false ∧ D_op = (fun ϕ => TC.defect ϕ.Xh) ∧ E_op = fun ϕ => TC.defect ϕ.Zh)) ∧
      (∀ H t ϕ,
        T.coeff H t ϕ =
          BHtSet P k (TC.Dat k) π (outTheta LP π) lowConsts9.lam
            (D_op ϕ) (E_op ϕ) H.1 (slotSet P (!π)) t) ∧
      (∀ H t ϕ,
        T.coeff H t ϕ =
          if t ∈ slotSet P π then
            (4 ^ k : ℂ)⁻¹ • ∑ s ∈ (slotSet P (!π)).filter (· < t),
              (refEnvRegs P.L k (TC.Dat k)).op1 (Oreg s) (LC.pauli H.1)ᵀ *
                BtEnv P k (TC.Dat k) π (outTheta LP π) (D_op ϕ) t *
                (EstEnv P k (TC.Dat k) π lowConsts9.lam (E_op ϕ) s t -
                  (refEnvRegs P.L k (TC.Dat k)).avAt (Oreg t)
                    (EstEnv P k (TC.Dat k) π lowConsts9.lam (E_op ϕ) s t))
          else 0) ∧
      (∀ ϕ,
        T.Mtest ϕ = MlowOut P S π (outTheta LP π) lowConsts9.lam (D_op ϕ) (E_op ϕ)) ∧
      (∀ ϕ,
        T.Dv ϕ = DvLow P k (TC.Dat k) π (outTheta LP π) lowConsts9.lam (D_op ϕ) (E_op ϕ)
          S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r ϕ (LC.basisInput S π)) ∧
      κLemma9 * LP.pi (LP.retBudget π) ≤ T.mean ∧
      T.normM + T.normD ≤ CLemma9 * Real.sqrt (LP.outBudget π) := by
  have hε : ∀ θ : LC.Theta1 k (TC.Dat k),
      P.error (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
        (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso)
        (TC.krausOf_complete (LC.boxA1_iso S
          ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
          ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩ θ))
        (TC.krausOf_complete (LC.boxB1_iso S
          ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
          ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
          ⟨LP.r_pos.le, LP.r_le⟩ θ)) ≤ ε := fun θ =>
    hP ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
      ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
      ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
      ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
      ⟨LP.r_pos.le, LP.r_le⟩ θ
  obtain ⟨π, D_op, E_op, hDE, hmean⟩ :=
    mean_ge_out P hPB LP S hCount lowConsts9_γ_sq_le lowConsts9_lam_le lowConsts9_α_le hn hε hsmall
  obtain ⟨hD, hE, hD_cont, hE_cont, hD_inv, hE_inv⟩ := witness_props hDE
  refine ⟨π, D_op, E_op,
    lowTestOf P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π
      (outTheta_pos LP π).le lowConsts9.lam_pos.le D_op E_op hD_cont hE_cont hD_inv hE_inv,
    hDE, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · rw [lowTestOf_mean]
    simpa only [TC.LowParams.retBudget] using hmean
  · exact lowTestOf_norm_sum_le_low P LP S hCount π D_op E_op hD_cont hE_cont hD_inv hE_inv hD hE

/-- Path-0 family-local error bound on the regime-1 family `(boxA1, boxB1)` (reducible `abbrev`
matching `TC.PathZeroErrOnFam1` definitionally). -/
abbrev PathZeroErrOnFam1 {k D : ℕ} (κ : Type) [Fintype κ] [DecidableEq κ]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (pA ηA pB ηB r ε : ℝ) : Prop :=
  ∀ (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta1 k κ),
    PathZeroErrLE P S
      (TC.krausOf (LC.boxA1 S pA ηA θ).iso) (TC.krausOf (LC.boxB1 S pB ηB r θ).iso)
      (TC.krausOf_complete (LC.boxA1_iso S hpA hηA θ))
      (TC.krausOf_complete (LC.boxB1_iso S hpB hηB hr θ)) ε

/-- Path-0 family-local error bound on `LC.famLow S LP`. -/
abbrev PathZeroErrOnFamLow {k D : ℕ} {cs : TC.LowConsts}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (LP : TC.LowParams cs k) (ε : ℝ) : Prop :=
  PathZeroErrOnFam1 (TC.Dat k) P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r ε

/-- Path-0 version of `lemma9'`: requires only path-0 trace-distance accuracy `≤ ε` on the
regime-1 family. -/
theorem lemma9'_of_pathZero {D k : ℕ} [NeZero D]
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
    ∃ (π : Bool)
      (T : TC.LowTest2 S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r P π),
      c4Mean * LP.pi (LP.retBudget π) ≤ T.mean ∧
        T.normM + T.normD ≤
          (Real.sqrt (32 / cs.lam ^ 3) + Real.sqrt (640 * cs.δ / cs.lam ^ 3)) *
            Real.sqrt (LP.outBudget π) := by
  obtain ⟨π, D_op, E_op, hDE, hmean⟩ :=
    mean_ge_out_of_pathZero P hPB LP S hCount hγ hlam hα hn hε hsmall
  obtain ⟨hD, hE, hD_cont, hE_cont, hD_inv, hE_inv⟩ := witness_props hDE
  refine ⟨π, lowTestOf P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π
    (outTheta_pos LP π).le cs.lam_pos.le D_op E_op hD_cont hE_cont hD_inv hE_inv, ?_, ?_⟩
  · rw [lowTestOf_mean]
    simpa only [TC.LowParams.retBudget] using hmean
  · exact lowTestOf_norm_sum_le_low P LP S hCount π D_op E_op hD_cont hE_cont hD_inv hE_inv hD hE

/-- Path-0 two-list Lemma 9 discharge modulo `PortBound` (definitionally matching
`TC.Lemma9TwoListPathZero`). -/
theorem lemma9TwoListOn_of_pathZero (hPB : PortBound) :
    ∃ (cs : TC.LowConsts) (c₀ κ C : ℝ) (n₉ : ℕ), 0 < c₀ ∧ 0 < κ ∧ 0 < C ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₉ ≤ 2 ^ k →
        ∀ (LP : TC.LowParams cs k) (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)),
          P.CountLE LP.mA LP.mB →
          ∀ ε : ℝ, 0 ≤ ε → PathZeroErrOnFamLow P (TC.Sectors.std hD) LP ε →
            ε ≤ c₀ * LP.score →
          ∃ (π : Bool)
            (T : TC.LowTest2 (TC.Sectors.std hD) (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c)
              LP.r P π),
            κ * LP.pi (LP.retBudget π) ≤ T.mean ∧
              T.normM + T.normD ≤ C * Real.sqrt (LP.outBudget π) := by
  refine ⟨lowConsts9, c0Lemma9, κLemma9, CLemma9, n9Lemma9,
    c0Lemma9_pos, κLemma9_pos, CLemma9_pos, ?_⟩
  intro k D _ hD hn LP P hCount ε _ hP hsmall
  exact lemma9'_of_pathZero P hPB LP (TC.Sectors.std hD) hCount
    lowConsts9_γ_sq_le lowConsts9_lam_le lowConsts9_α_le hn
    (fun θ => hP
      ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
      ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
      ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
      ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
      ⟨LP.r_pos.le, LP.r_le⟩ θ) hsmall

/-- Path-0 equal-budget Lemma 9 discharge modulo `PortBound` (definitionally matching
`TC.Lemma9StatementPathZero`). -/
theorem lemma9StatementOn_of_pathZero (hPB : PortBound) :
    ∃ (δ γ α c₀ κ C : ℝ) (n₉ : ℕ),
      0 < δ ∧ δ ≤ 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < α ∧ α ≤ 1 ∧ 0 < c₀ ∧ 0 < κ ∧ 0 < C ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₉ ≤ 2 ^ k →
        ∀ (b : ℝ) (m : ℕ), 1 ≤ b → b ≤ α * 2 ^ k → (m : ℝ) = b * 4 ^ k →
          ∀ (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
            ∀ ε : ℝ, 0 ≤ ε →
              PathZeroErrOnFam1 (TC.Dat k) P (TC.Sectors.std hD)
                (δ / b) (γ / b) (δ / b) (γ / b) 1 ε →
              ε ≤ c₀ * δ * γ ^ 2 / b ^ 3 →
            ∃ (π : Bool) (T : TC.LowTest (TC.Sectors.std hD) (δ / b) (γ / b) P π),
              κ * (δ / b) ≤ T.mean ∧ T.normM + T.normD ≤ C * Real.sqrt b := by
  obtain ⟨cs, c₀, κ, C, n₉, hc₀, hκ, hC, hmain⟩ := lemma9TwoListOn_of_pathZero hPB
  refine ⟨cs.δ, cs.γ, cs.α / 2, c₀, κ, C, n₉,
    cs.δ_pos, cs.δ_le_one, cs.γ_pos, cs.γ_le_one,
    half_pos cs.α_pos, by linarith [cs.α_le_one], hc₀, hκ, hC, ?_⟩
  intro k D _ hD hn b m hb hbα hm P hAlt ε hε hP hεb
  have hbα' : b ≤ cs.α * 2 ^ k / 2 := by
    simpa [div_mul_eq_mul_div] using hbα
  let LP : TC.LowParams cs k := TC.LowParams.equal cs k b m hb hbα' hm
  have hε' : ε ≤ c₀ * LP.score := by
    change ε ≤ c₀ * (TC.LowParams.equal cs k b m hb hbα' hm).score
    rw [TC.LowParams.equal_score]
    calc ε ≤ c₀ * cs.δ * cs.γ ^ 2 / b ^ 3 := hεb
      _ = c₀ * (cs.δ * cs.γ ^ 2 / b ^ 3) := by ring
  have hP' : PathZeroErrOnFamLow P (TC.Sectors.std hD) LP ε := by
    change PathZeroErrOnFam1 (TC.Dat k) P (TC.Sectors.std hD)
      (cs.δ / b) (LP.η b) (cs.δ / b) (LP.η b) 1 ε
    rw [TC.LowParams.equal_η]
    exact hP
  obtain ⟨π, T, hmean, hnorm⟩ := hmain k D hD hn LP P hAlt.countLE ε hε hP' hε'
  have hret : LP.pi (LP.retBudget π) = cs.δ / b := by
    change (TC.LowParams.equal cs k b m hb hbα' hm).pi
        ((TC.LowParams.equal cs k b m hb hbα' hm).retBudget π) = cs.δ / b
    rw [TC.LowParams.equal_retBudget π, TC.LowParams.equal_pi b]
  have hout : LP.outBudget π = b := TC.LowParams.equal_outBudget π
  rw [hret] at hmean
  rw [hout] at hnorm
  have hcast : ∀ (η₀ : ℝ), η₀ = cs.γ / b →
      ∀ (T : TC.LowTest2 (TC.Sectors.std hD) (cs.δ / b) η₀ (cs.δ / b) η₀ 1 P π),
        κ * (cs.δ / b) ≤ T.mean → T.normM + T.normD ≤ C * Real.sqrt b →
        ∃ T' : TC.LowTest (TC.Sectors.std hD) (cs.δ / b) (cs.γ / b) P π,
          κ * (cs.δ / b) ≤ T'.mean ∧ T'.normM + T'.normD ≤ C * Real.sqrt b := by
    rintro _ rfl T' hm' hn'
    exact ⟨T', hm', hn'⟩
  obtain ⟨T', hm', hn'⟩ := hcast (LP.η b) TC.LowParams.equal_η T hmean hnorm
  exact ⟨π, T', hm', hn'⟩

end Main

end

end Indefinite.LApp
