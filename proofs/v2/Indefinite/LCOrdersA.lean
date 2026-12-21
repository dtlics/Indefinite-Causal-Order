import Indefinite.TCInterfaces
import Indefinite.LCAlignment

/-!
# Order transfer in Regime 2 (`LCOrdersA`, C43 / `[H31]`)

First, self-contained part of `LCOrders`, split off by the size rule of Tier C outline
3.2.  Consumers import `Indefinite.LCOrders`,
which imports and re-exports this file.

This file contains:
* common operator-commutation helpers shared by C43 (here) and C45 (`LCOrders`): commutation of
  `outRefOp` with `lift (envToRefEnv _)`, commutation of `uSkel`-diagonal environment operators
  (`wtOrdProjEnv`, `wtOrdSignEnv`, `WeightData.oEnv`) with `USupp` operators, the identification
  of `alignGen` with `wtCtrlPathProj * op1 .out`, and commutation of `wtCtrlPathProj` with
  `Jout`, `Mfirst` and `Msecond`;
* **C43.1 (`M_second_eq`)**: conjugation of `W.Mfirst` by the alignment partial isometry
  `outRefOp (alignSecond S) = |0⟩⟨1|_C S Π_0` yields `W.Msecond`, and `W.Mfirst * A₂ = A₂ * W.Msecond`;
* Hermiticity and `Σ`-commutation of `W.Mfirst` and `W.Msecond`;
* **C43 (`eq:transfer-orders`, LApp `[H31]`)**:
  * sharp `L²` form (`transfer_orders_L2`):
    `|W.aFirst - (1 - p) * W.aSecond| ≤ 2 √ε (‖M_first w_first‖₂ + ‖M_second w_second‖₂)`;
  * plan's form (`transfer_orders`):
    `|W.aFirst - (1 - p) * W.aSecond| ≤ 2 √ε (W.normFirst + W.normSecond)`;
  * generic norm-bound form (`transfer_orders_le`) and two-list form (`transfer_orders_twoList`,
    norm scale `C · b √β`).

**Paper.**  Appendix B (`sections/force.tex`, `sec:follow`), eq. `(transfer-orders)`:
`M_first = Π ∑_{s < t} x_s y_t J_s(R) J_t(F) E_{st}`, `M_second = S M_first S` with
`S = Swap_{FR}`, `a_π = E⟨w_π | Σ M_π | w_π⟩`, and by eq. `(alignment)` and Lemma `lem:adaptive`,
`a_first = (1 - p) a_second + O(b^{3/2} √ε)` since `S` commutes with `Σ`.  Appendix F
(`sections/unequal.tex`, "When the longer list supports sampling"): the same transfer with
two-list norm scale `C · b √β`.

**Plan.**  Tier C outline Part 5.3 row `LCOrders` (imports `TCInterfaces`, `LCAlignment`;
LC C43, C45, `[H31]`, `[H33]`; two-list norms `C · b √β`), Part 3.3 (two-list rule) and Part 5.1
row `TCRegimeHigh`.  Source: lower-bound outline C43 (1.G, 2.D), FL-10, §5.4 entry `LCOrders`
(`M_second_eq`, `transfer_orders`); lower-bound appendix outline `[H31]`, FL29.

## Conventions

* As in `LCWeights` and `LCAlignmentA`: `alignFirst S = alignCtrlPathProj S 0 = wtCtrlPathProj S 0`
  and `alignCorr S π θ = wtCorr S π θ` definitionally (`rfl`), so `W.wFirst θ = alignW P S p 0 0 0
  false θ`, `W.wSecond θ = alignW P S p 0 0 0 true θ`, and
  `outRefOp (alignFirst S) *ᵥ W.wFirst θ - √(1-p) • (outRefOp (alignSecond S) *ᵥ W.wSecond θ) =
  alignDiff P S p 0 0 0 θ` by `rfl`.
* Every operator statement (`M_second_eq`, `Mfirst_isHermitian`, `parityZ_comm_Mfirst`, etc.)
  holds for all `k : ℕ` (including `k = 0`), all `P.L` (including `P.L = 0`), and all `p : ℝ`.
  The analytic bounds (`transfer_orders*`) require `[NeZero D]`, `hP : P.ErrLE ε` and
  `hp : p ∈ Set.Icc 0 1` (needed for `LCAlignment.alignment`, `√(1-p)² = 1 - p` and `√(1-p) ≤ 1`).

## Main statements and proof routes

The following seven lemmas give the main steps.

1. `outRefOp_alignGen_eq`: entrywise via `outRefOp_apply`, `TC.Regs.cfg_op1_out`,
   `TC.Lens.op_fst`/`op_snd`, `S.coreOp_apply_lvl_lvl`, `S.pathProj_apply`, `S.lvl_or_unusedLvl`;
   note `alignRot S .zero (fun _ => A) = S.pathProj .zero * S.dataOp A`.
2. `wtCtrlPathProj_comm_op1_out`: entrywise from the same `wtOutRegs`/`S.lens` expansion
   (control `C` and path `0` are both preserved by `S.lens.set`).
3. `alignSecond_conj_Jref` and 4. `alignSecond_conj_Jout`: commute `outRefOp (alignSecond S)`
   past `lift (envToRefEnv _)` (`outRefOp_mul_lift_envToRefEnv`), then reduce to the entrywise
   `op2` swap `(outRefOp (alignSecond S))ᴴ * (wtOutRegs P S).op2 .ref (.slotIn i) B *
   outRefOp (alignSecond S) = outRefOp (wtCtrlPathProj S 1) * (wtOutRegs P S).op2 .out (.slotIn i) B`
   (and its reverse), using `wtOutRegs_op2_of_ne_out`, `alignSecond`, `swapFRFun`, and
   `S.lvl_or_unusedLvl` (on path `0`, every level is a core level `S.lvl .zero h u`).
5. `M_second_eq`: unfold `Mfirst`/`Msecond`; `A₂ᴴ * A₁ = A₂ᴴ` (`alignFirst_mul_alignSecond`,
   `alignCtrlPathProj_isHermitian`); commute `A₂` past `sampOut r`, `lift (envToRefEnv _)`; insert
   `A₁ = A₂ * A₂ᴴ` (`alignSecond_mul_conjTranspose`, `outRefOp_kron_one_mul_lift`) between
   `lift (Jref s r)` and `Jout t r`; apply `alignSecond_conj_Jref` and `alignSecond_conj_Jout`;
   pull `outRefOp (wtCtrlPathProj S 1)` back to the left using `wtCtrlPathProj_comm_Jout` and
   `alignCtrlPathProj_mul_self`.
6. `Mfirst_isHermitian`: each summand inside `compressOut` is `4 • (F₁ * F₂ * F₃ * F₄)` with
   `F₁ = lift (envToRefEnv (oEnv s * oEnv t * sign s * sign t))`, `F₂ = lift (Jref s)`,
   `F₃ = Jout t`, `F₄ = lift (envToRefEnv (Est s t))` for `s ∈ slotsA`, `t ∈ slotsB`, `s < t`.
   Each factor is Hermitian (`oEnv_isHermitian`, `wtOrdSignEnv_isHermitian`, `Jref_isHermitian`,
   `Jout_isHermitian`, `Est_isHermitian`).  They pairwise commute: `F₁` commutes with `F₂, F₃, F₄`
   by `oEnv_comm_uSupp` / `wtOrdSignEnv_comm_uSupp` and `op1 (.slotOut _)` preserving `(isOrd, f)`;
   `F₂` commutes with `F₃` by `Jref_expand`, `Jout_expand` and `USupp.commute_of_disjoint`
   (`boxMask P s` and `boxMask P t` are disjoint because `P.pattern s = false ≠ true = P.pattern t`);
   `F₄` commutes with `F₂, F₃` by `E_expand` and `USupp.commute_op1_slotOut`.  Finally
   `outRefOp (wtCtrlPathProj S 0)` is Hermitian and commutes with `compressOut` (`wtCtrlPathProj_comm_Jout`).
7. `parityZ_comm_Mfirst`: `outRefOp (parityZ S)` commutes with `outRefOp (wtCtrlPathProj S 0)`
   (`alignCtrlPathProj_mul_parityZ`), with `lift (envToRefEnv _)` (`outRefOp_mul_lift_envToRefEnv`),
   with `lift (W.Jref s r)` (`Jref_expand`, `wtRefEnvRegs_op1_ref`, `outZh_mul_refZh'`), and with
   `W.Jout t r` (`Jout_expand`, `S.commute_Zh_dataOp`).
8. `transfer_orders_L2`: let `a θ = outRefOp (alignFirst S) *ᵥ W.wFirst θ`,
   `b θ = (Real.sqrt (1 - p) : ℂ) • (outRefOp (alignSecond S) *ᵥ W.wSecond θ)` (so `a θ - b θ =
   alignDiff P S p 0 0 0 θ`), and `X = outRefOp (parityZ S) * W.Mfirst` (Hermitian by
   `Mfirst_isHermitian` and `parityZ_comm_Mfirst`).  Using `wtCtrlPathProj_mul_Mfirst`,
   `M_second_eq`, `alignSecond_mul_parityZ` and `Real.sq_sqrt (sub_nonneg.2 hp.2)`, pointwise
   `⟨wFirst | Σ Mfirst | wFirst⟩ - (1-p) ⟨wSecond | Σ Msecond | wSecond⟩ =
   ⟨a - b | X a⟩ + ⟨X b | a - b⟩`.  Compute `‖X a‖ = ‖Mfirst wFirst‖` (unitary `parityZ S`) and
   `‖X b‖ = √(1-p) ‖Msecond wSecond‖ ≤ ‖Msecond wSecond‖` (via `M_first_mul_alignSecond`,
   `conjTranspose_alignSecond_mul`, `wtCtrlPathProj_mul_Msecond`, and `√(1-p) ≤ 1`).  Apply
   pointwise Cauchy–Schwarz (`LCResponseAux.norm_star_dotProduct_le`), `LCAlignment.alignment`,
   and integrate over `haar2 k` with `LCResponseAux.integral_sqrt_le_L2`.

Private helpers go in the namespace `Indefinite.LC.LCOrdersAAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LC

noncomputable section

/-! ### Common commutation and support helpers -/

section Helpers

variable {k D : ℕ}

/-- Output-reference operators commute with environment-only lifted operators (`1_{Out×Junk} ⊗
(1_{Ref} ⊗ X)`). -/
theorem outRefOp_mul_lift_envToRefEnv (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (O : CMatrix ((Fin 2 × Fin D) × Ref k)) (X : CMatrix (Env2 P.L k)) :
    outRefOp P (Lab2 k) (Lab2 k) O * lift P (envToRefEnv X) =
      lift P (envToRefEnv X) * outRefOp P (Lab2 k) (Lab2 k) O := by
  ext ⟨⟨o₁, j₁⟩, r₁, κ₁⟩ ⟨⟨o₂, j₂⟩, r₂, κ₂⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL :
      (∑ ω : OmegaOut2 P k,
          outRefOp P (Lab2 k) (Lab2 k) O ((o₁, j₁), r₁, κ₁) ω *
            lift P (envToRefEnv X) ω ((o₂, j₂), r₂, κ₂)) =
        if j₁ = j₂ then O (o₁, r₁) (o₂, r₂) * X κ₁ κ₂ else 0 := by
    rw [Finset.sum_eq_single ((o₂, j₂), r₂, κ₁)]
    · simp [outRefOp_apply, lift_apply, envToRefEnv, Matrix.kroneckerMap_apply]
    · rintro ⟨⟨o, j⟩, r, κ⟩ _ hne
      by_cases h1 : (o, j) = (o₂, j₂) ∧ r = r₂
      · rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩
        have hκ : κ₁ ≠ κ := fun h => hne (by subst h; rfl)
        simp [outRefOp_apply, hκ]
      · simp only [lift_apply, envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply]
        by_cases hoj : (o, j) = (o₂, j₂)
        · have hr : r ≠ r₂ := fun h => h1 ⟨hoj, h⟩
          simp [hoj, hr]
        · simp [hoj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR :
      (∑ ω : OmegaOut2 P k,
          lift P (envToRefEnv X) ((o₁, j₁), r₁, κ₁) ω *
            outRefOp P (Lab2 k) (Lab2 k) O ω ((o₂, j₂), r₂, κ₂)) =
        if j₁ = j₂ then X κ₁ κ₂ * O (o₁, r₁) (o₂, r₂) else 0 := by
    rw [Finset.sum_eq_single ((o₁, j₁), r₁, κ₂)]
    · simp [outRefOp_apply, lift_apply, envToRefEnv, Matrix.kroneckerMap_apply]
    · rintro ⟨⟨o, j⟩, r, κ⟩ _ hne
      by_cases h1 : (o₁, j₁) = (o, j) ∧ r₁ = r
      · rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩
        have hκ : κ ≠ κ₂ := fun h => hne (by subst h; rfl)
        simp [outRefOp_apply, hκ]
      · simp only [lift_apply, envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply]
        by_cases hoj : (o₁, j₁) = (o, j)
        · have hr : r₁ ≠ r := fun h => h1 ⟨hoj, h⟩
          simp [hoj, hr]
        · simp [hoj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR, mul_comm]

/-- Any diagonal operator on `Env2 L k` whose entries depend only on the non-`u` skeleton
`uSkel ∘ κ` commutes with every operator in `USupp mask` (shared by `Mfirst_isHermitian` here and
`BU_isHermitian` in `LCOrders`). -/
theorem uSkel_diag_comm_uSupp {L : ℕ} {mask : Fin L → Bool} {d : Env2 L k → ℂ}
    (hd : ∀ κ κ', (∀ j, uSkel (κ j) = uSkel (κ' j)) → d κ = d κ')
    {X : CMatrix (Env2 L k)} (hX : USupp mask X) :
    Commute (Matrix.diagonal d) X := by
  show Matrix.diagonal d * X = X * Matrix.diagonal d
  ext κ κ'
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : X κ κ' = 0
  · simp [h]
  · have hp := hX.preserve κ κ' h
    have hs : ∀ j, uSkel (κ j) = uSkel (κ' j) := fun j => by
      cases hm : mask j
      · rw [hp.1 j hm]
      · exact hp.2 j hm
    rw [hd κ κ' hs, mul_comm]

namespace LCOrdersAAux

theorem wtEnvReg_diagonal {L k : ℕ} (j : Fin L) (f : Option (Lab2 k ⊕ Lab2 k) → ℂ) :
    wtEnvReg j (Matrix.diagonal f) = Matrix.diagonal (fun κ : Env2 L k => f (κ j)) := by
  ext κ' κ
  simp only [wtEnvReg_apply, Matrix.diagonal_apply]
  by_cases h : κ' = κ
  · subst h; simp
  · rw [if_neg h]
    split_ifs with hupd hj
    · exfalso
      apply h
      funext i
      by_cases hij : i = j
      · subst hij; exact hj
      · have := congrFun hupd i
        simpa [Function.update_of_ne hij] using this
    · rfl
    · rfl

theorem wtOrdPart_uSkel_isSome {k : ℕ} (c : Option (Lab2 k ⊕ Lab2 k)) :
    (wtOrdPart (uSkel c)).isSome = (wtOrdPart c).isSome := by
  rcases c with _ | (l | l)
  · rfl
  · cases l <;> rfl
  · cases l <;> rfl

theorem wtOrdSignReg_diag_uSkel {k : ℕ} (c : Option (Lab2 k ⊕ Lab2 k)) :
    wtOrdSignReg k (uSkel c) (uSkel c) = wtOrdSignReg k c c := by
  rcases c with _ | (l | l)
  · rfl
  · cases l <;> simp [uSkel, wtOrdSignReg, wtOrdPart]
  · cases l <;> simp [uSkel, wtOrdSignReg, wtOrdPart]

/-- Box and flip bit of an ordinary label (`none` off ordinary labels). -/
def ordBF {k : ℕ} : Option (Lab2 k ⊕ Lab2 k) → Option (Bool × Fin 2)
  | some (Sum.inl (.ord f _ _)) => some (false, f)
  | some (Sum.inr (.ord f _ _)) => some (true, f)
  | _ => none

theorem ordBF_eq_of_uSkel_eq {k : ℕ} {c c' : Option (Lab2 k ⊕ Lab2 k)}
    (h : uSkel c = uSkel c') : ordBF c = ordBF c' := by
  rcases c with _ | (l | l) <;> rcases c' with _ | (l' | l')
  · rfl
  · cases l' <;> simp_all [uSkel]
  · cases l' <;> simp_all [uSkel]
  · cases l <;> simp_all [uSkel]
  · cases l <;> cases l' <;> simp_all [uSkel, ordBF]
  · cases l <;> cases l' <;> simp_all [uSkel]
  · cases l <;> simp_all [uSkel]
  · cases l <;> cases l' <;> simp_all [uSkel]
  · cases l <;> cases l' <;> simp_all [uSkel, ordBF]

theorem ordBF_outSet {k : ℕ} (c : Option (Lab2 k ⊕ Lab2 k)) (v : TC.Dat k) :
    ordBF ((TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.set c v) = ordBF c := by
  rcases c with _ | (l | l)
  · rfl
  · cases l <;> rfl
  · cases l <;> rfl

theorem ordBF_diag_comm_op1_slotOut {L k : ℕ} {d : Env2 L k → ℂ}
    (hd : ∀ κ κ', (∀ j, ordBF (κ j) = ordBF (κ' j)) → d κ = d κ')
    (j : Fin L) (A : CMatrix (TC.Dat k)) :
    Commute (Matrix.diagonal d) ((wtEnvRegs L k).op1 (.slotOut j) A) := by
  let ℓ : TC.Lens (Env2 L k) (TC.Dat k) := TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) j
  show Matrix.diagonal d * ℓ.op A = ℓ.op A * Matrix.diagonal d
  ext κ κ'
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : ℓ.op A κ κ' = 0
  · simp [h]
  · rw [TC.Lens.op_apply] at h
    cases hl : ℓ.link κ κ' with
    | none => simp [hl] at h
    | some uv =>
      have hset : ℓ.set κ uv.2 = κ' := by
        unfold TC.Lens.link at hl
        cases hg : ℓ.get κ with
        | none => simp [hg] at hl
        | some v =>
          cases hg' : ℓ.get κ' with
          | none => simp [hg, hg'] at hl
          | some v' =>
            simp only [hg, hg'] at hl
            by_cases hs : ℓ.set κ v' = κ'
            · simp only [hs, ↓reduceIte, Option.some.injEq] at hl
              rw [← hl, hs]
            · simp [hs] at hl
      have hall : ∀ i, ordBF (κ i) = ordBF (κ' i) := fun i => by
        rw [← hset]
        by_cases hij : i = j
        · subst hij
          simp only [ℓ, TC.slotOutLens, TC.Lens.pi, Function.update_self]
          exact (ordBF_outSet (κ i) uv.2).symm
        · simp [ℓ, TC.slotOutLens, TC.Lens.pi, Function.update_of_ne hij]
      rw [hd κ κ' hall, mul_comm]

theorem wtOrdProjEnv_eq_diagonal {L k : ℕ} (i : Fin L) :
    wtOrdProjEnv (L := L) (k := k) i =
      Matrix.diagonal (fun κ : Env2 L k => if (ordBF (κ i)).isSome then 1 else 0) := by
  rw [wtOrdProjEnv, wtOrdProjReg, wtEnvReg_diagonal]
  congr 1; funext κ
  have h : (wtOrdPart (κ i)).isSome = (ordBF (κ i)).isSome := by
    rcases κ i with _ | (l | l)
    · rfl
    · cases l <;> rfl
    · cases l <;> rfl
  simp [h]

theorem wtOrdSignEnv_eq_diagonal {L k : ℕ} (i : Fin L) :
    wtOrdSignEnv (L := L) (k := k) i =
      Matrix.diagonal (fun κ : Env2 L k =>
        match ordBF (κ i) with | some (_, f) => (flowSign f : ℂ) | none => 0) := by
  rw [wtOrdSignEnv, wtOrdSignReg, wtEnvReg_diagonal]
  congr 1; funext κ
  rcases κ i with _ | (l | l)
  · rfl
  · cases l <;> simp [wtOrdPart, ordBF]
  · cases l <;> simp [wtOrdPart, ordBF]

theorem wtOrdProjEnv_comm_op1_slotOut {L k : ℕ} (i j : Fin L) (A : CMatrix (TC.Dat k)) :
    Commute (wtOrdProjEnv (L := L) (k := k) i) ((wtEnvRegs L k).op1 (.slotOut j) A) := by
  rw [wtOrdProjEnv_eq_diagonal]
  exact ordBF_diag_comm_op1_slotOut (fun κ κ' h => by simp [h i]) j A

theorem wtOrdSignEnv_comm_op1_slotOut {L k : ℕ} (i j : Fin L) (A : CMatrix (TC.Dat k)) :
    Commute (wtOrdSignEnv (L := L) (k := k) i) ((wtEnvRegs L k).op1 (.slotOut j) A) := by
  rw [wtOrdSignEnv_eq_diagonal]
  exact ordBF_diag_comm_op1_slotOut (fun κ κ' h => by simp [h i]) j A

theorem oEnv_comm_op1_slotOut {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (i j : Fin P.L) (r : Fin P.L → W.Sm) (A : CMatrix (TC.Dat k)) :
    Commute (W.oEnv i r) ((wtEnvRegs P.L k).op1 (.slotOut j) A) := by
  unfold WeightData.oEnv
  split_ifs
  · exact wtOrdProjEnv_comm_op1_slotOut i j A
  · exact Commute.zero_left _

theorem wtOrdProjEnv_comm_wtOrdSignEnv {L k : ℕ} (i j : Fin L) :
    Commute (wtOrdProjEnv (L := L) (k := k) i) (wtOrdSignEnv j) := by
  rw [wtOrdProjEnv_eq_diagonal, wtOrdSignEnv_eq_diagonal]
  show Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext κ; exact mul_comm _ _

theorem wtOrdProjEnv_comm_wtOrdProjEnv {L k : ℕ} (i j : Fin L) :
    Commute (wtOrdProjEnv (L := L) (k := k) i) (wtOrdProjEnv j) := by
  rw [wtOrdProjEnv_eq_diagonal, wtOrdProjEnv_eq_diagonal]
  show Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext κ; exact mul_comm _ _

theorem wtOrdSignEnv_comm_wtOrdSignEnv {L k : ℕ} (i j : Fin L) :
    Commute (wtOrdSignEnv (L := L) (k := k) i) (wtOrdSignEnv j) := by
  rw [wtOrdSignEnv_eq_diagonal, wtOrdSignEnv_eq_diagonal]
  show Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext κ; exact mul_comm _ _

theorem oEnv_comm_oEnv {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (i j : Fin P.L) (r : Fin P.L → W.Sm) :
    Commute (W.oEnv i r) (W.oEnv j r) := by
  unfold WeightData.oEnv
  split_ifs
  · exact wtOrdProjEnv_comm_wtOrdProjEnv i j
  · exact Commute.zero_right _
  · exact Commute.zero_left _
  · exact Commute.zero_left _

theorem oEnv_comm_wtOrdSignEnv {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (i j : Fin P.L) (r : Fin P.L → W.Sm) :
    Commute (W.oEnv i r) (wtOrdSignEnv j) := by
  unfold WeightData.oEnv
  split_ifs
  · exact wtOrdProjEnv_comm_wtOrdSignEnv i j
  · exact Commute.zero_left _

theorem wtOutRegs_op1_out_eq {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (A : CMatrix (TC.Dat k)) :
    (wtOutRegs P S).op1 .out A =
      outRefOp P (Lab2 k) (Lab2 k)
        (((1 : CMatrix (Fin 2)) ⊗ₖ S.lens.op A) ⊗ₖ (1 : CMatrix (Ref k))) := by
  rw [wtOutRegs, TC.Regs.cfg_op1_out, wtOutDataLens, TC.Lens.op_fst, TC.Lens.op_snd]
  ext ⟨⟨⟨c₁, i₁⟩, j₁⟩, r₁, κ₁⟩ ⟨⟨⟨c₂, i₂⟩, j₂⟩, r₂, κ₂⟩
  rw [outRefOp_apply]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hj : j₁ = j₂ <;> by_cases hκ : κ₁ = κ₂ <;>
    by_cases hc : c₁ = c₂ <;> by_cases hr : r₁ = r₂ <;> simp [hj, hκ, hc, hr]

theorem wtRefEnvRegs_op1_ref_eq {k L : ℕ} (A : CMatrix (TC.Dat k)) :
    (wtRefEnvRegs L k).op1 .ref A =
      ((1 : CMatrix (Fin 2)) ⊗ₖ (A ⊗ₖ (1 : CMatrix (Fin 2)))) ⊗ₖ (1 : CMatrix (Env2 L k)) := by
  rw [wtRefEnvRegs, TC.Regs.refEnv_op1_ref, wtRefDataLens, TC.Lens.op_snd, TC.Lens.op_fst,
    TC.Lens.op_whole]

theorem lift_wtRefEnvRegs_op1_ref {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (A : CMatrix (TC.Dat k)) :
    lift P ((wtRefEnvRegs P.L k).op1 .ref A) =
      outRefOp P (Lab2 k) (Lab2 k)
        ((1 : CMatrix (Fin 2 × Fin D)) ⊗ₖ
          ((1 : CMatrix (Fin 2)) ⊗ₖ (A ⊗ₖ (1 : CMatrix (Fin 2))))) := by
  rw [wtRefEnvRegs_op1_ref_eq, ← outRefOp_one_kron]

theorem wtCtrlPathProj_comm_lift_Jref {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (c : Fin 2) (i : Fin P.L) (r : Fin P.L → W.Sm) :
    outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S c) * lift P (W.Jref i r) =
      lift P (W.Jref i r) * outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S c) := by
  have h1 : ∀ A : CMatrix (TC.Dat k),
      outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S c) *
          lift P ((wtRefEnvRegs P.L k).op1 .ref A) =
        lift P ((wtRefEnvRegs P.L k).op1 .ref A) *
          outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S c) := fun A => by
    rw [lift_wtRefEnvRegs_op1_ref, outRefOp_mul, outRefOp_mul]
    congr 1
    simp only [wtCtrlPathProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [W.Jref_expand, lift_smul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hls : ∀ (s : Finset (PIdx k)) (f : PIdx k → CMatrix (RefEnv2 P.L k)),
      lift P (∑ H ∈ s, f H) = ∑ H ∈ s, lift P (f H) := fun s f => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [lift]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lift_add, ih]
  rw [hls, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [lift_mul, ← Matrix.mul_assoc, h1, Matrix.mul_assoc,
    outRefOp_mul_lift_envToRefEnv, ← Matrix.mul_assoc]

theorem comm_env_mul {α : Type*} [Fintype α] [DecidableEq α] {X Y : CMatrix α}
    (h : Commute X Y) (hX : X.IsHermitian) (hY : Y.IsHermitian) : (X * Y).IsHermitian := by
  show (X * Y)ᴴ = X * Y
  rw [Matrix.conjTranspose_mul, hY.eq, hX.eq, h.eq]

theorem isHermitian_mul4 {α : Type*} [Fintype α] [DecidableEq α]
    {A B C E : CMatrix α}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) (hE : E.IsHermitian)
    (hAB : Commute A B) (hAC : Commute A C) (hAE : Commute A E)
    (hBC : Commute B C) (hBE : Commute B E) (hCE : Commute C E) :
    (A * B * C * E).IsHermitian := by
  have hABC : (A * B * C).IsHermitian :=
    comm_env_mul ((hAC.mul_left hBC)) (comm_env_mul hAB hA hB) hC
  exact comm_env_mul ((hAE.mul_left hBE).mul_left hCE) hABC hE

theorem lift_sum_aux {ι : Type*} {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (s : Finset ι) (X : ι → CMatrix (RefEnv2 P.L k)) :
    lift P (∑ i ∈ s, X i) = ∑ i ∈ s, lift P (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lift]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, lift_add, ih]

theorem isHermitian_sum {ι α : Type*} [Fintype α] [DecidableEq α] (s : Finset ι)
    {X : ι → CMatrix α} (hX : ∀ i ∈ s, (X i).IsHermitian) : (∑ i ∈ s, X i).IsHermitian := by
  show (∑ i ∈ s, X i)ᴴ = ∑ i ∈ s, X i
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => (hX i hi).eq

theorem quad_map {α : Type*} [Fintype α] [DecidableEq α]
    (M B : CMatrix α) (v : α → ℂ) :
    star (B *ᵥ v) ⬝ᵥ (M *ᵥ (B *ᵥ v)) = star v ⬝ᵥ ((Bᴴ * M * B) *ᵥ v) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem boxMask_disjoint_of_pattern_ne {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {s t : Fin P.L} (h : P.pattern s ≠ P.pattern t) :
    ∀ j : Fin P.L, ¬(boxMask P s j = true ∧ boxMask P t j = true) := by
  rintro j ⟨hs, ht⟩
  simp only [boxMask, decide_eq_true_eq] at hs ht
  exact h (hs.2.symm.trans ht.2)

theorem Ui_comm_Est {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (i : Fin P.L) {s t : Fin P.L} (hst : s ≠ t) (r : Fin P.L → W.Sm) (Q : CMatrix (TC.Dat k)) :
    Commute (W.Ui i r Q) (W.Est s t r) := by
  rw [W.E_expand hst]
  refine (Commute.sum_right _ _ _ fun L _ => ?_).smul_right _
  exact ((W.Ui_uSupp i r Q).commute_op1_slotOut s _).mul_right
    ((W.Ui_uSupp i r Q).commute_op1_slotOut t _)

theorem Jref_comm_envToRefEnv_Ui_of_pattern_ne {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {s t : Fin P.L} (hne : P.pattern s ≠ P.pattern t) (r : Fin P.L → W.Sm) (Q : CMatrix (TC.Dat k)) :
    Commute (W.Jref t r) (envToRefEnv (W.Ui s r Q)) := by
  rw [W.Jref_expand]
  refine (Commute.sum_left _ _ _ fun H _ => ?_).smul_left _
  refine (wtRefEnvRegs_op1_ref_comm_envToRefEnv (pauli H) (W.Ui s r Q)).mul_left ?_
  show envToRefEnv (W.Ui t r (pauli H)ᵀ) * envToRefEnv (W.Ui s r Q) =
    envToRefEnv (W.Ui s r Q) * envToRefEnv (W.Ui t r (pauli H)ᵀ)
  rw [← envToRefEnv_mul, ← envToRefEnv_mul,
    (USupp.commute_of_disjoint (boxMask_disjoint_of_pattern_ne P (Ne.symm hne))
      (W.Ui_uSupp t r _) (W.Ui_uSupp s r _)).eq]

theorem Jref_comm_envToRefEnv_Est {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (i : Fin P.L) {s t : Fin P.L} (hst : s ≠ t) (r : Fin P.L → W.Sm) :
    Commute (W.Jref i r) (envToRefEnv (W.Est s t r)) := by
  rw [W.Jref_expand]
  refine (Commute.sum_left _ _ _ fun H _ => ?_).smul_left _
  refine (wtRefEnvRegs_op1_ref_comm_envToRefEnv (pauli H) (W.Est s t r)).mul_left ?_
  show envToRefEnv (W.Ui i r (pauli H)ᵀ) * envToRefEnv (W.Est s t r) =
    envToRefEnv (W.Est s t r) * envToRefEnv (W.Ui i r (pauli H)ᵀ)
  rw [← envToRefEnv_mul, ← envToRefEnv_mul, (Ui_comm_Est W i hst r _).eq]

theorem lift_Jref_comm_Jout_of_pattern_ne {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {s t : Fin P.L} (hne : P.pattern s ≠ P.pattern t) (r : Fin P.L → W.Sm) :
    Commute (lift P (W.Jref s r)) (W.Jout t r) := by
  rw [W.Jref_expand, lift_smul]
  refine (Commute.smul_left ?_ _)
  rw [lift_sum_aux]
  refine Commute.sum_left _ _ _ fun H _ => ?_
  rw [W.Jout_expand]
  refine (Commute.sum_right _ _ _ fun H' _ => ?_).smul_right _
  rw [lift_mul]
  have h11 : Commute (lift P ((wtRefEnvRegs P.L k).op1 .ref (pauli H)))
      ((wtOutRegs P S).op1 .out (pauli H')) := by
    exact (wtOutRegs_op1_out_comm_lift P S (pauli H') _).symm
  have h12 : Commute (lift P ((wtRefEnvRegs P.L k).op1 .ref (pauli H)))
      (lift P (envToRefEnv (W.Ui t r (pauli H')ᵀ))) := by
    show lift P _ * lift P _ = lift P _ * lift P _
    rw [← lift_mul, ← lift_mul, (wtRefEnvRegs_op1_ref_comm_envToRefEnv (pauli H) _).eq]
  have h21 : Commute (lift P (envToRefEnv (W.Ui s r (pauli H)ᵀ)))
      ((wtOutRegs P S).op1 .out (pauli H')) :=
    (wtOutRegs_op1_out_comm_lift P S (pauli H') _).symm
  have h22 : Commute (lift P (envToRefEnv (W.Ui s r (pauli H)ᵀ)))
      (lift P (envToRefEnv (W.Ui t r (pauli H')ᵀ))) := by
    show lift P _ * lift P _ = lift P _ * lift P _
    rw [← lift_mul, ← lift_mul, ← envToRefEnv_mul, ← envToRefEnv_mul,
      (USupp.commute_of_disjoint (boxMask_disjoint_of_pattern_ne P hne)
        (W.Ui_uSupp s r _) (W.Ui_uSupp t r _)).eq]
  exact (h11.mul_right h12).mul_left (h21.mul_right h22)

theorem Jout_comm_lift_envToRefEnv_Est {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (i : Fin P.L) {s t : Fin P.L} (hst : s ≠ t) (r : Fin P.L → W.Sm) :
    Commute (W.Jout i r) (lift P (envToRefEnv (W.Est s t r))) := by
  rw [W.Jout_expand]
  refine (Commute.sum_left _ _ _ fun H _ => ?_).smul_left _
  refine (wtOutRegs_op1_out_comm_lift P S (pauli H) _).mul_left ?_
  show lift P _ * lift P _ = lift P _ * lift P _
  rw [← lift_mul, ← lift_mul, ← envToRefEnv_mul, ← envToRefEnv_mul,
    (Ui_comm_Est W i hst r _).eq]

theorem dEnv_comm_op1_slotOut {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s t j : Fin P.L) (r : Fin P.L → W.Sm) (A : CMatrix (TC.Dat k)) :
    Commute (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t)
      ((wtEnvRegs P.L k).op1 (.slotOut j) A) :=
  (((oEnv_comm_op1_slotOut W s j r A).mul_left (oEnv_comm_op1_slotOut W t j r A)).mul_left
    (wtOrdSignEnv_comm_op1_slotOut s j A)).mul_left (wtOrdSignEnv_comm_op1_slotOut t j A)

theorem dEnv_comm_Est {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s t : Fin P.L) (hst : s ≠ t) (r : Fin P.L → W.Sm) :
    Commute (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) (W.Est s t r) := by
  rw [W.E_expand hst]
  refine (Commute.sum_right _ _ _ fun L _ => ?_).smul_right _
  exact (dEnv_comm_op1_slotOut W s t s r _).mul_right (dEnv_comm_op1_slotOut W s t t r _)

theorem dEnv_isHermitian {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s t : Fin P.L) (r : Fin P.L → W.Sm) :
    (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t).IsHermitian :=
  isHermitian_mul4 (W.oEnv_isHermitian s r) (W.oEnv_isHermitian t r)
    (wtOrdSignEnv_isHermitian s) (wtOrdSignEnv_isHermitian t)
    (oEnv_comm_oEnv W s t r) (oEnv_comm_wtOrdSignEnv W s s r) (oEnv_comm_wtOrdSignEnv W s t r)
    (oEnv_comm_wtOrdSignEnv W t s r) (oEnv_comm_wtOrdSignEnv W t t r)
    (wtOrdSignEnv_comm_wtOrdSignEnv s t)

theorem alignCtrlPathProj_mul_swap_op {k D : ℕ} (S : TC.Sectors k D)
    (M M' : CMatrix ((Fin 2 × Fin D) × Ref k))
    (hshift : M * alignCtrlShift k D = alignCtrlShift k D * M)
    (_hC1 : (((Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
        (1 : CMatrix (Ref k))) * M =
      M * (((Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ
        (1 : CMatrix (Ref k))))
    (hswap : alignPathProj S .zero * (swapFR S * M * swapFR S) * alignPathProj S .zero =
      alignPathProj S .zero * M' * alignPathProj S .zero)
    (hM' : alignCtrlPathProj S 1 * M' = M' * alignCtrlPathProj S 1) :
    (alignSecond S)ᴴ * M * alignSecond S = alignCtrlPathProj S 1 * M' := by
  let C₁ : CMatrix ((Fin 2 × Fin D) × Ref k) :=
    ((Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ (1 : CMatrix (Ref k))
  have hp : (alignPathProj S .zero)ᴴ = alignPathProj S .zero := by
    simp only [alignPathProj, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      TC.Sectors.conjTranspose_pathProj]
  have hpp : alignPathProj S .zero * alignPathProj S .zero = alignPathProj S .zero := by
    simp only [alignPathProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      TC.Sectors.pathProj_mul_pathProj_self]
  have hcs : (alignCtrlShift k D)ᴴ * alignCtrlShift k D = C₁ := by
    simp only [C₁, alignCtrlShift, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_single, star_one, ← Matrix.mul_kronecker_mul,
      Matrix.single_mul_single_same, mul_one]
  have hC1_swap : swapFR S * C₁ = C₁ * swapFR S := by
    ext ⟨⟨C, i⟩, ⟨c, r, href⟩⟩ ⟨⟨C', i'⟩, ⟨c', r', h''⟩⟩
    have hmulL : ∀ (x y : (Fin 2 × Fin D) × Ref k), (swapFR S * C₁) x y = C₁ (swapFRFun S x) y :=
      fun x y => by simp [swapFR, Matrix.mul_apply]
    have hmulR : ∀ (x y : (Fin 2 × Fin D) × Ref k), (C₁ * swapFR S) x y = C₁ x (swapFRFun S y) :=
      fun x y => by
        simp only [swapFR, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single (swapFRFun S y)]
        · rw [if_pos (swapFRFun_involutive S y).symm]
        · intro z _ hne; rw [if_neg fun h => hne (by rw [h, swapFRFun_involutive S z])]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmulL, hmulR]
    simp only [C₁, swapFRFun, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases S.lvl_or_unusedLvl i' with ⟨x', h', u', rfl⟩ | ⟨j', rfl⟩ <;>
      simp only [TC.Sectors.setData_lvl, TC.Sectors.setData_unusedLvl, TC.Sectors.data_lvl,
        TC.Sectors.data_unusedLvl, Option.getD_some, Option.getD_none, TC.Sectors.lvl_inj,
        TC.Sectors.unusedLvl_inj, TC.Sectors.lvl_ne_unusedLvl, TC.Sectors.unusedLvl_ne_lvl]
    · by_cases h1 : u = r' <;> by_cases h2 : r = u' <;> by_cases h3 : href = h'' <;>
        by_cases h4 : c = c' <;> by_cases h5 : x = x' <;> by_cases h6 : h = h' <;>
        simp [h1, h2, h3, h4, h5, h6]
    · simp
    · simp
  have hC1_p : C₁ * alignPathProj S .zero = alignCtrlPathProj S 1 := by
    simp only [C₁, alignPathProj, alignCtrlPathProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul]
  have hcp_p : alignCtrlPathProj S 1 * alignPathProj S .zero = alignCtrlPathProj S 1 := by
    simp only [alignCtrlPathProj, alignPathProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      TC.Sectors.pathProj_mul_pathProj_self]
  calc (alignSecond S)ᴴ * M * alignSecond S
      = alignPathProj S .zero * swapFR S * ((alignCtrlShift k D)ᴴ * (M * alignCtrlShift k D)) *
          swapFR S * alignPathProj S .zero := by
        simp only [alignSecond, Matrix.conjTranspose_mul, hp, (swapFR_isHermitian S).eq,
          Matrix.mul_assoc]
    _ = alignPathProj S .zero * (swapFR S * C₁) * M * swapFR S * alignPathProj S .zero := by
        rw [hshift, ← Matrix.mul_assoc (alignCtrlShift k D)ᴴ, hcs]
        simp only [Matrix.mul_assoc]
    _ = (alignPathProj S .zero * C₁) * (swapFR S * M * swapFR S) * alignPathProj S .zero := by
        rw [hC1_swap]; simp only [Matrix.mul_assoc]
    _ = C₁ * (alignPathProj S .zero * (swapFR S * M * swapFR S) * alignPathProj S .zero) := by
        have hcomm : alignPathProj S .zero * C₁ = C₁ * alignPathProj S .zero := by
          simp only [C₁, alignPathProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
        rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = (C₁ * alignPathProj S .zero) * M' * alignPathProj S .zero := by
        rw [hswap]; simp only [Matrix.mul_assoc]
    _ = M' * (alignCtrlPathProj S 1 * alignPathProj S .zero) := by
        rw [hC1_p, hM']; simp only [Matrix.mul_assoc]
    _ = alignCtrlPathProj S 1 * M' := by
        rw [hcp_p, ← hM']

theorem swapFR_conj_ref_eq_out {k D : ℕ} (S : TC.Sectors k D) (A : CMatrix (TC.Dat k)) :
    alignPathProj S .zero *
        (swapFR S *
          ((1 : CMatrix (Fin 2 × Fin D)) ⊗ₖ
            ((1 : CMatrix (Fin 2)) ⊗ₖ (A ⊗ₖ (1 : CMatrix (Fin 2))))) *
          swapFR S) *
        alignPathProj S .zero =
      alignPathProj S .zero *
        (((1 : CMatrix (Fin 2)) ⊗ₖ S.lens.op A) ⊗ₖ (1 : CMatrix (Ref k))) *
        alignPathProj S .zero := by
  have hmulL : ∀ (M : CMatrix ((Fin 2 × Fin D) × Ref k)) (x y),
      (alignPathProj S .zero * M) x y = if S.path x.1.2 = some .zero then M x y else 0 := by
    intro M ⟨⟨C, i⟩, r⟩ y
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [alignPathProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
      TC.Sectors.pathProj_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_eq_single (C, i)]
    · rw [Finset.sum_eq_single r]
      · simp
      · intro r' _ hr'; simp [Ne.symm hr']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro ⟨C', i'⟩ _ hne
      refine Finset.sum_eq_zero fun r' _ => ?_
      by_cases hc : C = C'
      · subst hc
        have hi : i ≠ i' := fun hi => hne (by subst hi; rfl)
        simp [hi]
      · simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmulR : ∀ (M : CMatrix ((Fin 2 × Fin D) × Ref k)) (x y),
      (M * alignPathProj S .zero) x y = if S.path y.1.2 = some .zero then M x y else 0 := by
    intro M x ⟨⟨C, i⟩, r⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [alignPathProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
      TC.Sectors.pathProj_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (C, i)]
    · rw [Finset.sum_eq_single r]
      · simp
      · intro r' _ hr'; simp [hr']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro ⟨C', i'⟩ _ hne
      refine Finset.sum_eq_zero fun r' _ => ?_
      by_cases hc : C' = C
      · subst hc
        have hi : i' ≠ i := fun hi => hne (by subst hi; rfl)
        simp [hi]
      · simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hswL : ∀ (M : CMatrix ((Fin 2 × Fin D) × Ref k)) (x y),
      (swapFR S * M) x y = M (swapFRFun S x) y :=
    fun M x y => by simp [swapFR, Matrix.mul_apply]
  have hswR : ∀ (M : CMatrix ((Fin 2 × Fin D) × Ref k)) (x y),
      (M * swapFR S) x y = M x (swapFRFun S y) := fun M x y => by
    simp only [swapFR, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (swapFRFun S y)]
    · rw [if_pos (swapFRFun_involutive S y).symm]
    · intro z _ hne; rw [if_neg fun h => hne (by rw [h, swapFRFun_involutive S z])]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext ⟨⟨C, i⟩, ⟨c, r, h'⟩⟩ ⟨⟨C', i'⟩, ⟨c', r', h''⟩⟩
  rw [hmulR, hmulL, hmulR, hmulL, hswR, hswL]
  by_cases hi : S.path i = some .zero
  · by_cases hi' : S.path i' = some .zero
    · rw [if_pos hi', if_pos hi, if_pos hi', if_pos hi]
      rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨j, rfl⟩
      · have hx : x = .zero := by simpa using hi
        subst hx
        rcases S.lvl_or_unusedLvl i' with ⟨x', h0, u', rfl⟩ | ⟨j', rfl⟩
        · have hx' : x' = .zero := by simpa using hi'
          subst hx'
          simp only [swapFRFun, TC.Sectors.setData_lvl, TC.Sectors.data_lvl, Option.getD_some,
            S.lens_op A, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Prod.mk.injEq, TC.Sectors.lvl_inj, true_and]
          by_cases h1 : C = C' <;> by_cases h2 : h = h0 <;> by_cases h3 : c = c' <;>
            by_cases h4 : r = r' <;> by_cases h5 : h' = h'' <;> simp [h1, h2, h3, h4, h5]
        · simp at hi'
      · simp at hi
    · simp [hi']
  · simp [hi]

theorem swapFR_conj_out_eq_ref {k D : ℕ} (S : TC.Sectors k D) (A : CMatrix (TC.Dat k)) :
    alignPathProj S .zero *
        (swapFR S *
          (((1 : CMatrix (Fin 2)) ⊗ₖ S.lens.op A) ⊗ₖ (1 : CMatrix (Ref k))) *
          swapFR S) *
        alignPathProj S .zero =
      alignPathProj S .zero *
        ((1 : CMatrix (Fin 2 × Fin D)) ⊗ₖ
          ((1 : CMatrix (Fin 2)) ⊗ₖ (A ⊗ₖ (1 : CMatrix (Fin 2))))) *
        alignPathProj S .zero := by
  have h := congrArg (fun X => swapFR S * X * swapFR S) (swapFR_conj_ref_eq_out S A)
  have hcomm := swapFR_mul_alignPathProj S .zero
  have hss := swapFR_mul_self S
  have hsimp : ∀ M : CMatrix ((Fin 2 × Fin D) × Ref k),
      swapFR S * (alignPathProj S .zero * M * alignPathProj S .zero) * swapFR S =
        alignPathProj S .zero * (swapFR S * M * swapFR S) * alignPathProj S .zero := fun M => by
    calc swapFR S * (alignPathProj S .zero * M * alignPathProj S .zero) * swapFR S
        = (swapFR S * alignPathProj S .zero) * M * (alignPathProj S .zero * swapFR S) := by
          simp only [Matrix.mul_assoc]
      _ = (alignPathProj S .zero * swapFR S) * M * (swapFR S * alignPathProj S .zero) := by
          rw [hcomm, ← hcomm]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hsimp2 : ∀ M : CMatrix ((Fin 2 × Fin D) × Ref k),
      swapFR S * (alignPathProj S .zero * (swapFR S * M * swapFR S) * alignPathProj S .zero) *
          swapFR S =
        alignPathProj S .zero * M * alignPathProj S .zero := fun M => by
    rw [hsimp]
    simp only [← Matrix.mul_assoc, hss, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hss, Matrix.mul_one]
  dsimp only at h
  rw [hsimp2, hsimp] at h
  exact h.symm

end LCOrdersAAux

/-- `wtOrdProjEnv i` commutes with every `USupp` operator. -/
theorem wtOrdProjEnv_comm_uSupp {L : ℕ} {mask : Fin L → Bool} (i : Fin L)
    {X : CMatrix (Env2 L k)} (hX : USupp mask X) :
    Commute (wtOrdProjEnv i) X := by
  rw [wtOrdProjEnv, wtOrdProjReg, LCOrdersAAux.wtEnvReg_diagonal]
  refine uSkel_diag_comm_uSupp (fun κ κ' hs => ?_) hX
  rw [← LCOrdersAAux.wtOrdPart_uSkel_isSome (κ i), hs i, LCOrdersAAux.wtOrdPart_uSkel_isSome]

/-- `wtOrdSignEnv i` commutes with every `USupp` operator. -/
theorem wtOrdSignEnv_comm_uSupp {L : ℕ} {mask : Fin L → Bool} (i : Fin L)
    {X : CMatrix (Env2 L k)} (hX : USupp mask X) :
    Commute (wtOrdSignEnv i) X := by
  have hdiag : wtOrdSignEnv (L := L) (k := k) i =
      Matrix.diagonal (fun κ : Env2 L k => wtOrdSignReg k (κ i) (κ i)) := by
    rw [wtOrdSignEnv, wtOrdSignReg, LCOrdersAAux.wtEnvReg_diagonal]
    congr 1; funext κ; simp
  rw [hdiag]
  refine uSkel_diag_comm_uSupp (fun κ κ' hs => ?_) hX
  rw [← LCOrdersAAux.wtOrdSignReg_diag_uSkel (κ i), hs i, LCOrdersAAux.wtOrdSignReg_diag_uSkel]

/-- `W.oEnv i r` commutes with every `USupp` operator. -/
theorem oEnv_comm_uSupp {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {mask : Fin P.L → Bool} (i : Fin P.L) (r : Fin P.L → W.Sm)
    {X : CMatrix (Env2 P.L k)} (hX : USupp mask X) :
    Commute (W.oEnv i r) X := by
  unfold WeightData.oEnv
  split_ifs
  · exact wtOrdProjEnv_comm_uSupp i hX
  · exact Commute.zero_left X

namespace LCOrdersAAux

theorem dEnv_comm_uSupp {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {mask : Fin P.L → Bool} (s t : Fin P.L) (r : Fin P.L → W.Sm)
    {X : CMatrix (Env2 P.L k)} (hX : USupp mask X) :
    Commute (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) X :=
  (((oEnv_comm_uSupp W s r hX).mul_left (oEnv_comm_uSupp W t r hX)).mul_left
    (wtOrdSignEnv_comm_uSupp s hX)).mul_left (wtOrdSignEnv_comm_uSupp t hX)

theorem dEnv_comm_Jref {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s t i : Fin P.L) (r : Fin P.L → W.Sm) :
    Commute (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t))
      (W.Jref i r) := by
  rw [W.Jref_expand]
  refine (Commute.sum_right _ _ _ fun H _ => ?_).smul_right _
  refine (wtRefEnvRegs_op1_ref_comm_envToRefEnv (pauli H) _).symm.mul_right ?_
  show envToRefEnv _ * envToRefEnv _ = envToRefEnv _ * envToRefEnv _
  rw [← envToRefEnv_mul, ← envToRefEnv_mul, (dEnv_comm_uSupp W s t r (W.Ui_uSupp i r _)).eq]

theorem dEnv_comm_Jout {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s t i : Fin P.L) (r : Fin P.L → W.Sm) :
    Commute (lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t)))
      (W.Jout i r) := by
  rw [W.Jout_expand]
  refine (Commute.sum_right _ _ _ fun H _ => ?_).smul_right _
  refine (wtOutRegs_op1_out_comm_lift P S (pauli H) _).symm.mul_right ?_
  show lift P _ * lift P _ = lift P _ * lift P _
  rw [← lift_mul, ← lift_mul, ← envToRefEnv_mul, ← envToRefEnv_mul,
    (dEnv_comm_uSupp W s t r (W.Ui_uSupp i r _)).eq]

end LCOrdersAAux

/-- The correction generator `alignGen S π L` on `OmegaOut2` factors as the path-0 control
projector `Π^C_π Π_0` times the output-data Pauli `L_F` (used by `LCOrders.U_Mtest_eq`). -/
theorem outRefOp_alignGen_eq (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (π : Bool) (L : PIdx k) :
    outRefOp P (Lab2 k) (Lab2 k) (alignGen S π L) =
      outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S (orderCtrl π)) *
        (wtOutRegs P S).op1 .out (pauli L) := by
  rw [LCOrdersAAux.wtOutRegs_op1_out_eq, outRefOp_mul]
  congr 1
  simp only [alignGen, wtCtrlPathProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  congr 2
  rw [alignRot, TC.Sectors.pathProj, S.lens_op, TC.Sectors.coreOp_mul_coreOp,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Fin.sum_univ_two]
  have h1 : (Matrix.single (0 : Fin 2) 0 (1 : ℂ) : CMatrix (Fin 2)) + Matrix.single 1 1 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [← TC.Sectors.coreOp_add_mid, h1]

/-- `Π^C_c Π_0` commutes with single-register operators on the output data `F`. -/
theorem wtCtrlPathProj_comm_op1_out (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (c : Fin 2) (A : CMatrix (TC.Dat k)) :
    outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S c) * (wtOutRegs P S).op1 .out A =
      (wtOutRegs P S).op1 .out A * outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S c) := by
  rw [LCOrdersAAux.wtOutRegs_op1_out_eq, outRefOp_mul, outRefOp_mul]
  congr 1
  simp only [wtCtrlPathProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  congr 2
  rw [TC.Sectors.pathProj, S.lens_op, TC.Sectors.coreOp_mul_coreOp, TC.Sectors.coreOp_mul_coreOp]
  simp only [Matrix.mul_one, Matrix.one_mul]

/-- `Π^C_c Π_0` commutes with `W.Jout i r`. -/
theorem wtCtrlPathProj_comm_Jout {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (c : Fin 2) (i : Fin P.L) (r : Fin P.L → W.Sm) :
    outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S c) * W.Jout i r =
      W.Jout i r * outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S c) := by
  rw [W.Jout_expand, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [← Matrix.mul_assoc, wtCtrlPathProj_comm_op1_out P S c (pauli H), Matrix.mul_assoc,
    outRefOp_mul_lift_envToRefEnv P (wtCtrlPathProj S c), Matrix.mul_assoc]

/-- Left absorption of `Π^C_0 Π_0` into `W.Mfirst`. -/
theorem wtCtrlPathProj_mul_Mfirst {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P) :
    outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 0) * W.Mfirst = W.Mfirst := by
  have h0 : wtCtrlPathProj S 0 * wtCtrlPathProj S 0 = wtCtrlPathProj S 0 :=
    alignCtrlPathProj_mul_self S 0
  unfold WeightData.Mfirst
  rw [← Matrix.mul_assoc, outRefOp_mul, h0]

/-- Left absorption of `Π^C_1 Π_0` into `W.Msecond`. -/
theorem wtCtrlPathProj_mul_Msecond {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P) :
    outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 1) * W.Msecond = W.Msecond := by
  have h1 : wtCtrlPathProj S 1 * wtCtrlPathProj S 1 = wtCtrlPathProj S 1 :=
    alignCtrlPathProj_mul_self S 1
  unfold WeightData.Msecond
  rw [← Matrix.mul_assoc, outRefOp_mul, h1]

end Helpers

/-! ### C43.1: Conjugation of `M_first` to `M_second` (`M_second_eq`) -/

section Conjugation

variable {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)

/-- Conjugating `J_i(R)` by `|0⟩⟨1|_C S Π_0` yields `Π^C_1 Π_0 J_i(F)`. -/
theorem alignSecond_conj_Jref (i : Fin P.L) (r : Fin P.L → W.Sm) :
    (outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))ᴴ * lift P (W.Jref i r) *
        outRefOp P (Lab2 k) (Lab2 k) (alignSecond S) =
      outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 1) * W.Jout i r := by
  have hop : ∀ A : CMatrix (TC.Dat k),
      (outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))ᴴ *
          lift P ((wtRefEnvRegs P.L k).op1 .ref A) *
          outRefOp P (Lab2 k) (Lab2 k) (alignSecond S) =
        outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 1) * (wtOutRegs P S).op1 .out A := by
    intro A
    rw [LCOrdersAAux.lift_wtRefEnvRegs_op1_ref, LCOrdersAAux.wtOutRegs_op1_out_eq,
      outRefOp_conjTranspose, outRefOp_mul, outRefOp_mul, outRefOp_mul]
    congr 1
    refine LCOrdersAAux.alignCtrlPathProj_mul_swap_op S _ _ ?_ ?_
      (LCOrdersAAux.swapFR_conj_ref_eq_out S A) ?_
    · simp only [alignCtrlShift, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    · simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    · simp only [alignCtrlPathProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      congr 2
      rw [TC.Sectors.pathProj, S.lens_op, TC.Sectors.coreOp_mul_coreOp, TC.Sectors.coreOp_mul_coreOp]
      simp only [Matrix.mul_one, Matrix.one_mul]
  rw [W.Jref_expand, W.Jout_expand, lift_smul, LCOrdersAAux.lift_sum_aux]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [lift_mul]
  calc (outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))ᴴ *
          (lift P ((wtRefEnvRegs P.L k).op1 .ref (pauli H)) *
            lift P (envToRefEnv (W.Ui i r (pauli H)ᵀ))) *
          outRefOp P (Lab2 k) (Lab2 k) (alignSecond S)
      = (outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))ᴴ *
          lift P ((wtRefEnvRegs P.L k).op1 .ref (pauli H)) *
          (lift P (envToRefEnv (W.Ui i r (pauli H)ᵀ)) *
            outRefOp P (Lab2 k) (Lab2 k) (alignSecond S)) := by simp only [Matrix.mul_assoc]
    _ = ((outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))ᴴ *
          lift P ((wtRefEnvRegs P.L k).op1 .ref (pauli H)) *
          outRefOp P (Lab2 k) (Lab2 k) (alignSecond S)) *
          lift P (envToRefEnv (W.Ui i r (pauli H)ᵀ)) := by
        rw [← outRefOp_mul_lift_envToRefEnv P (alignSecond S)]; simp only [Matrix.mul_assoc]
    _ = outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 1) *
          ((wtOutRegs P S).op1 .out (pauli H) * lift P (envToRefEnv (W.Ui i r (pauli H)ᵀ))) := by
        rw [hop (pauli H)]; simp only [Matrix.mul_assoc]

/-- Conjugating `J_i(F)` by `|0⟩⟨1|_C S Π_0` yields `Π^C_1 Π_0 J_i(R)`. -/
theorem alignSecond_conj_Jout (i : Fin P.L) (r : Fin P.L → W.Sm) :
    (outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))ᴴ * W.Jout i r *
        outRefOp P (Lab2 k) (Lab2 k) (alignSecond S) =
      outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 1) * lift P (W.Jref i r) := by
  have hop : ∀ A : CMatrix (TC.Dat k),
      (outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))ᴴ *
          (wtOutRegs P S).op1 .out A *
          outRefOp P (Lab2 k) (Lab2 k) (alignSecond S) =
        outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 1) *
          lift P ((wtRefEnvRegs P.L k).op1 .ref A) := by
    intro A
    rw [LCOrdersAAux.lift_wtRefEnvRegs_op1_ref, LCOrdersAAux.wtOutRegs_op1_out_eq,
      outRefOp_conjTranspose, outRefOp_mul, outRefOp_mul, outRefOp_mul]
    congr 1
    refine LCOrdersAAux.alignCtrlPathProj_mul_swap_op S _ _ ?_ ?_
      (LCOrdersAAux.swapFR_conj_out_eq_ref S A) ?_
    · simp only [alignCtrlShift, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    · simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    · simp only [alignCtrlPathProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [W.Jout_expand, W.Jref_expand, lift_smul, LCOrdersAAux.lift_sum_aux]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [lift_mul]
  calc (outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))ᴴ *
          ((wtOutRegs P S).op1 .out (pauli H) *
            lift P (envToRefEnv (W.Ui i r (pauli H)ᵀ))) *
          outRefOp P (Lab2 k) (Lab2 k) (alignSecond S)
      = (outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))ᴴ *
          (wtOutRegs P S).op1 .out (pauli H) *
          (lift P (envToRefEnv (W.Ui i r (pauli H)ᵀ)) *
            outRefOp P (Lab2 k) (Lab2 k) (alignSecond S)) := by simp only [Matrix.mul_assoc]
    _ = ((outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))ᴴ *
          (wtOutRegs P S).op1 .out (pauli H) *
          outRefOp P (Lab2 k) (Lab2 k) (alignSecond S)) *
          lift P (envToRefEnv (W.Ui i r (pauli H)ᵀ)) := by
        rw [← outRefOp_mul_lift_envToRefEnv P (alignSecond S)]; simp only [Matrix.mul_assoc]
    _ = outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 1) *
          (lift P ((wtRefEnvRegs P.L k).op1 .ref (pauli H)) *
            lift P (envToRefEnv (W.Ui i r (pauli H)ᵀ))) := by
        rw [hop (pauli H)]; simp only [Matrix.mul_assoc]

/-- **C43.1 (`M_second_eq`)**: the alignment partial isometry `A₂ = |0⟩⟨1|_C S Π_0` conjugates
`W.Mfirst` onto `W.Msecond`: `W.Msecond = A₂ᴴ * W.Mfirst * A₂`. -/
theorem M_second_eq :
    W.Msecond =
      (outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))ᴴ * W.Mfirst *
        outRefOp P (Lab2 k) (Lab2 k) (alignSecond S) := by
  let A₂ := outRefOp P (Lab2 k) (Lab2 k) (alignSecond S)
  let P₀ := outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 0)
  let P₁ := outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 1)
  have hP0_abs : A₂ᴴ * P₀ = A₂ᴴ := by
    have h := congrArg Matrix.conjTranspose (alignFirst_mul_alignSecond S)
    rw [Matrix.conjTranspose_mul, show (alignFirst S)ᴴ = alignFirst S from
      (alignCtrlPathProj_isHermitian S 0).eq] at h
    have h' := congrArg (outRefOp P (Lab2 k) (Lab2 k)) h
    simpa [A₂, P₀, alignFirst, wtCtrlPathProj, outRefOp_mul, outRefOp_conjTranspose] using h'
  have hP0_split : P₀ = A₂ * A₂ᴴ := by
    have h := congrArg (outRefOp P (Lab2 k) (Lab2 k)) (alignSecond_mul_conjTranspose S)
    simpa [A₂, P₀, alignFirst, wtCtrlPathProj, outRefOp_mul, outRefOp_conjTranspose] using h.symm
  have hP1_sq : P₁ * P₁ = P₁ := by
    simpa [P₁, wtCtrlPathProj, outRefOp_mul] using
      congrArg (outRefOp P (Lab2 k) (Lab2 k)) (alignCtrlPathProj_mul_self S 1)
  have hcomm_A2_env : ∀ X : CMatrix (Env2 P.L k),
      A₂ * lift P (envToRefEnv X) = lift P (envToRefEnv X) * A₂ := fun X =>
    outRefOp_mul_lift_envToRefEnv P (alignSecond S) X
  have hcomm_A2h_env : ∀ X : CMatrix (Env2 P.L k),
      A₂ᴴ * lift P (envToRefEnv X) = lift P (envToRefEnv X) * A₂ᴴ := fun X => by
    have h := outRefOp_mul_lift_envToRefEnv P (alignSecond S)ᴴ X
    simpa [A₂, outRefOp_conjTranspose] using h
  have hcomm_P1_env : ∀ X : CMatrix (Env2 P.L k),
      P₁ * lift P (envToRefEnv X) = lift P (envToRefEnv X) * P₁ := fun X =>
    outRefOp_mul_lift_envToRefEnv P (wtCtrlPathProj S 1) X
  symm
  unfold WeightData.Mfirst WeightData.Msecond
  change A₂ᴴ * (P₀ * W.compressOut _) * A₂ = P₁ * W.compressOut _
  rw [← Matrix.mul_assoc A₂ᴴ P₀, hP0_abs]
  rw [WeightData.compressOut, WeightData.compressOut, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hs_comm : A₂ * W.sampOut r = W.sampOut r * A₂ := hcomm_A2_env (W.sampEnv r)
  have hsh_comm : A₂ᴴ * (W.sampOut r)ᴴ = (W.sampOut r)ᴴ * A₂ᴴ := by
    have := hcomm_A2h_env (W.sampEnv r)ᴴ
    simpa [WeightData.sampOut, WeightData.sampRefEnv, lift_conjTranspose,
      envToRefEnv_conjTranspose] using this
  have hP1_sh : P₁ * (W.sampOut r)ᴴ = (W.sampOut r)ᴴ * P₁ := by
    have := hcomm_P1_env (W.sampEnv r)ᴴ
    simpa [WeightData.sampOut, WeightData.sampRefEnv, lift_conjTranspose,
      envToRefEnv_conjTranspose] using this
  have hpull : ∀ (M : CMatrix (OmegaOut2 P k)),
      A₂ᴴ * ((W.sampOut r)ᴴ * M * W.sampOut r) * A₂ =
        (W.sampOut r)ᴴ * (A₂ᴴ * M * A₂) * W.sampOut r := fun M => by
    calc A₂ᴴ * ((W.sampOut r)ᴴ * M * W.sampOut r) * A₂
        = (A₂ᴴ * (W.sampOut r)ᴴ) * M * (W.sampOut r * A₂) := by simp only [Matrix.mul_assoc]
      _ = ((W.sampOut r)ᴴ * A₂ᴴ) * M * (A₂ * W.sampOut r) := by rw [hsh_comm, hs_comm]
      _ = (W.sampOut r)ᴴ * (A₂ᴴ * M * A₂) * W.sampOut r := by simp only [Matrix.mul_assoc]
  have hpullP1 : ∀ (M : CMatrix (OmegaOut2 P k)),
      P₁ * ((W.sampOut r)ᴴ * M * W.sampOut r) =
        (W.sampOut r)ᴴ * (P₁ * M) * W.sampOut r := fun M => by
    calc P₁ * ((W.sampOut r)ᴴ * M * W.sampOut r)
        = (P₁ * (W.sampOut r)ᴴ) * M * W.sampOut r := by simp only [Matrix.mul_assoc]
      _ = ((W.sampOut r)ᴴ * P₁) * M * W.sampOut r := by rw [hP1_sh]
      _ = (W.sampOut r)ᴴ * (P₁ * M) * W.sampOut r := by simp only [Matrix.mul_assoc]
  rw [hpull, hpullP1]
  congr 1; congr 1
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  let D₀ := lift P (envToRefEnv (W.oEnv s r * (W.oEnv t r * (wtOrdSignEnv s * wtOrdSignEnv t))))
  let E₄ := lift P (envToRefEnv (W.Est s t r))
  have hD₀_eq : W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t =
      W.oEnv s r * (W.oEnv t r * (wtOrdSignEnv s * wtOrdSignEnv t)) := by
    simp only [Matrix.mul_assoc]
  rw [hD₀_eq, lift_mul, lift_mul]
  change A₂ᴴ * (D₀ * lift P (W.Jref s r) * W.Jout t r * E₄) * A₂ =
    P₁ * (D₀ * W.Jout s r * (lift P (W.Jref t r) * E₄))
  calc A₂ᴴ * (D₀ * lift P (W.Jref s r) * W.Jout t r * E₄) * A₂
      = (A₂ᴴ * D₀) * lift P (W.Jref s r) * W.Jout t r * (E₄ * A₂) := by simp only [Matrix.mul_assoc]
    _ = D₀ * (A₂ᴴ * P₀) * lift P (W.Jref s r) * W.Jout t r * A₂ * E₄ := by
        rw [hcomm_A2h_env, ← hcomm_A2_env, hP0_abs]; dsimp only [D₀, E₄]; simp only [Matrix.mul_assoc]
    _ = D₀ * A₂ᴴ * (P₀ * lift P (W.Jref s r)) * W.Jout t r * A₂ * E₄ := by
        simp only [Matrix.mul_assoc]
    _ = D₀ * (A₂ᴴ * lift P (W.Jref s r) * A₂) * (A₂ᴴ * W.Jout t r * A₂) * E₄ := by
        rw [show P₀ * lift P (W.Jref s r) = lift P (W.Jref s r) * P₀ from
          LCOrdersAAux.wtCtrlPathProj_comm_lift_Jref W 0 s r, hP0_split]
        simp only [Matrix.mul_assoc]
    _ = D₀ * (P₁ * W.Jout s r) * (P₁ * lift P (W.Jref t r)) * E₄ := by
        rw [alignSecond_conj_Jref W s r, alignSecond_conj_Jout W t r]
    _ = D₀ * (W.Jout s r * (P₁ * P₁)) * lift P (W.Jref t r) * E₄ := by
        rw [show P₁ * W.Jout s r = W.Jout s r * P₁ from wtCtrlPathProj_comm_Jout W 1 s r]
        simp only [Matrix.mul_assoc]
    _ = (D₀ * P₁) * W.Jout s r * (lift P (W.Jref t r) * E₄) := by
        rw [hP1_sq, ← show P₁ * W.Jout s r = W.Jout s r * P₁ from
          wtCtrlPathProj_comm_Jout W 1 s r]
        simp only [Matrix.mul_assoc]
    _ = P₁ * (D₀ * W.Jout s r * (lift P (W.Jref t r) * E₄)) := by
        rw [← hcomm_P1_env]; dsimp only [D₀, E₄]; simp only [Matrix.mul_assoc]

/-- Intertwining form of C43.1: `W.Mfirst * A₂ = A₂ * W.Msecond` for `A₂ = |0⟩⟨1|_C S Π_0`. -/
theorem M_first_mul_alignSecond :
    W.Mfirst * outRefOp P (Lab2 k) (Lab2 k) (alignSecond S) =
      outRefOp P (Lab2 k) (Lab2 k) (alignSecond S) * W.Msecond := by
  rw [M_second_eq W, ← Matrix.mul_assoc, ← Matrix.mul_assoc, outRefOp_conjTranspose,
    outRefOp_mul, alignSecond_mul_conjTranspose S, alignFirst]
  exact (congrArg (· * outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))
    (wtCtrlPathProj_mul_Mfirst W)).symm

end Conjugation

/-! ### Hermiticity and `Σ`-commutation of `M_first` and `M_second` -/

section HermAndParity

variable {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)

/-- `W.Mfirst` is Hermitian (product of commuting Hermitian factors under `compressOut`). -/
theorem Mfirst_isHermitian : W.Mfirst.IsHermitian := by
  let P₀ := outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 0)
  have hP0_herm : P₀.IsHermitian := by
    show (outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 0))ᴴ = _
    rw [outRefOp_conjTranspose, show (wtCtrlPathProj S 0)ᴴ = wtCtrlPathProj S 0 from
      (alignCtrlPathProj_isHermitian S 0).eq]
  have hX_herm : ∀ r : Fin P.L → W.Sm,
      (∑ s ∈ slotsA P,
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ (s : ℕ) < t),
          (4 : ℂ) • (lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) *
            W.Jref s r) * W.Jout t r * lift P (envToRefEnv (W.Est s t r)))).IsHermitian := by
    intro r
    refine LCOrdersAAux.isHermitian_sum _ fun s hs => LCOrdersAAux.isHermitian_sum _ fun t ht => ?_
    have hps : P.pattern s = false := (Finset.mem_filter.mp hs).2
    have hpt : P.pattern t = true := (Finset.mem_filter.mp ht).2.1
    have hlt : (s : ℕ) < t := (Finset.mem_filter.mp ht).2.2
    have hst : s ≠ t := fun h => by subst h; omega
    have hpne : P.pattern s ≠ P.pattern t := by rw [hps, hpt]; decide
    have h4 : star (4 : ℂ) = 4 := by norm_num
    let D₀ := lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t))
    let F₂ := lift P (W.Jref s r)
    let F₃ := W.Jout t r
    let F₄ := lift P (envToRefEnv (W.Est s t r))
    have hD_h : D₀.IsHermitian := by
      show D₀ᴴ = D₀
      rw [lift_conjTranspose, envToRefEnv_conjTranspose, (LCOrdersAAux.dEnv_isHermitian W s t r).eq]
    have h2_h : F₂.IsHermitian := by
      show F₂ᴴ = F₂
      rw [lift_conjTranspose, (W.Jref_isHermitian s r).eq]
    have h3_h : F₃.IsHermitian := W.Jout_isHermitian t r
    have h4_h : F₄.IsHermitian := by
      show F₄ᴴ = F₄
      rw [lift_conjTranspose, envToRefEnv_conjTranspose, (W.Est_isHermitian hst r).eq]
    have h12 : Commute D₀ F₂ := by
      show lift P _ * lift P _ = lift P _ * lift P _
      rw [← lift_mul, ← lift_mul, (LCOrdersAAux.dEnv_comm_Jref W s t s r).eq]
    have h13 : Commute D₀ F₃ := LCOrdersAAux.dEnv_comm_Jout W s t t r
    have h14 : Commute D₀ F₄ := by
      show lift P _ * lift P _ = lift P _ * lift P _
      rw [← lift_mul, ← lift_mul, ← envToRefEnv_mul, ← envToRefEnv_mul,
        (LCOrdersAAux.dEnv_comm_Est W s t hst r).eq]
    have h23 : Commute F₂ F₃ := LCOrdersAAux.lift_Jref_comm_Jout_of_pattern_ne W hpne r
    have h24 : Commute F₂ F₄ := by
      show lift P _ * lift P _ = lift P _ * lift P _
      rw [← lift_mul, ← lift_mul, (LCOrdersAAux.Jref_comm_envToRefEnv_Est W s hst r).eq]
    have h34 : Commute F₃ F₄ := LCOrdersAAux.Jout_comm_lift_envToRefEnv_Est W t hst r
    have hprod := LCOrdersAAux.isHermitian_mul4 hD_h h2_h h3_h h4_h h12 h13 h14 h23 h24 h34
    show ((4 : ℂ) • (lift P (envToRefEnv _ * W.Jref s r) * F₃ * F₄))ᴴ = _
    rw [lift_mul, Matrix.conjTranspose_smul, h4, hprod.eq]
  have hcomp_herm : (W.compressOut fun r =>
      ∑ s ∈ slotsA P,
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ (s : ℕ) < t),
          (4 : ℂ) • (lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) *
            W.Jref s r) * W.Jout t r * lift P (envToRefEnv (W.Est s t r)))).IsHermitian := by
    refine LCOrdersAAux.isHermitian_sum _ fun r _ => ?_
    show ((W.sampOut r)ᴴ * _ * W.sampOut r)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (hX_herm r).eq, Matrix.mul_assoc]
  have hcomm : Commute P₀ (W.compressOut fun r =>
      ∑ s ∈ slotsA P,
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ (s : ℕ) < t),
          (4 : ℂ) • (lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) *
            W.Jref s r) * W.Jout t r * lift P (envToRefEnv (W.Est s t r)))) := by
    refine Commute.sum_right _ _ _ fun r _ => ?_
    have hs : Commute P₀ (W.sampOut r) :=
      outRefOp_mul_lift_envToRefEnv P (wtCtrlPathProj S 0) (W.sampEnv r)
    have hsh : Commute P₀ (W.sampOut r)ᴴ := by
      have := outRefOp_mul_lift_envToRefEnv P (wtCtrlPathProj S 0) (W.sampEnv r)ᴴ
      simpa [WeightData.sampOut, WeightData.sampRefEnv, lift_conjTranspose,
        envToRefEnv_conjTranspose] using this
    refine (hsh.mul_right ?_).mul_right hs
    refine Commute.sum_right _ _ _ fun s _ => Commute.sum_right _ _ _ fun t _ => ?_
    refine Commute.smul_right ?_ _
    rw [lift_mul]
    have hc_env : ∀ X : CMatrix (Env2 P.L k), Commute P₀ (lift P (envToRefEnv X)) := fun X =>
      outRefOp_mul_lift_envToRefEnv P (wtCtrlPathProj S 0) X
    exact (((hc_env _).mul_right
      (LCOrdersAAux.wtCtrlPathProj_comm_lift_Jref W 0 s r)).mul_right
      (wtCtrlPathProj_comm_Jout W 0 t r)).mul_right
      (hc_env _)
  exact LCOrdersAAux.comm_env_mul hcomm hP0_herm hcomp_herm

/-- `Σ = Z_h Z_{h'}` commutes with `W.Mfirst`. -/
theorem parityZ_comm_Mfirst :
    outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.Mfirst =
      W.Mfirst * outRefOp P (Lab2 k) (Lab2 k) (parityZ S) := by
  let Z := outRefOp P (Lab2 k) (Lab2 k) (parityZ S)
  have hZ_ref : ∀ A : CMatrix (TC.Dat k),
      Commute Z (lift P ((wtRefEnvRegs P.L k).op1 .ref A)) := fun A => by
    show Z * lift P _ = lift P _ * Z
    rw [LCOrdersAAux.lift_wtRefEnvRegs_op1_ref, outRefOp_mul, outRefOp_mul]
    congr 1
    simp only [parityZ, refQubitOp, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hZ_out : ∀ A : CMatrix (TC.Dat k), Commute Z ((wtOutRegs P S).op1 .out A) := fun A => by
    show Z * _ = _ * Z
    rw [LCOrdersAAux.wtOutRegs_op1_out_eq, outRefOp_mul, outRefOp_mul]
    congr 1
    simp only [parityZ, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    congr 2
    rw [S.lens_op]
    have hZh : S.Zh = S.coreOp 1 !![1, 0; 0, -1] 1 + S.unusedProj := by
      ext i j
      rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨r, rfl⟩ <;>
        rcases S.lvl_or_unusedLvl j with ⟨x', h', u', rfl⟩ | ⟨r', rfl⟩ <;>
        simp [TC.Sectors.Zh, TC.Sectors.qubitOp, TC.Sectors.coreOp_apply_lvl_lvl,
          TC.Sectors.coreOp_apply_unusedLvl_left, TC.Sectors.coreOp_apply_unusedLvl_right,
          TC.Sectors.unusedProj_apply, Matrix.one_apply]
    have hu1 : S.unusedProj * S.coreOp 1 1 A = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [TC.Sectors.unusedProj_apply]
      rcases S.lvl_or_unusedLvl l with ⟨x, h, u, rfl⟩ | ⟨r, rfl⟩
      · by_cases hi : i = S.lvl x h u
        · subst hi; simp
        · simp [hi]
      · simp [TC.Sectors.coreOp_apply_unusedLvl_left]
    have hu2 : S.coreOp 1 1 A * S.unusedProj = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [TC.Sectors.unusedProj_apply]
      rcases S.lvl_or_unusedLvl l with ⟨x, h, u, rfl⟩ | ⟨r, rfl⟩
      · by_cases hj : S.lvl x h u = j
        · subst hj; simp
        · simp [hj]
      · simp [TC.Sectors.coreOp_apply_unusedLvl_right]
    rw [hZh, Matrix.add_mul, Matrix.mul_add, hu1, hu2, add_zero, add_zero,
      TC.Sectors.coreOp_mul_coreOp, TC.Sectors.coreOp_mul_coreOp]
    simp only [Matrix.mul_one, Matrix.one_mul]
  have hZ_env : ∀ X : CMatrix (Env2 P.L k), Commute Z (lift P (envToRefEnv X)) := fun X =>
    outRefOp_mul_lift_envToRefEnv P (parityZ S) X
  have hZ_Jref : ∀ i r, Commute Z (lift P (W.Jref i r)) := fun i r => by
    rw [W.Jref_expand, lift_smul, LCOrdersAAux.lift_sum_aux]
    refine (Commute.sum_right _ _ _ fun H _ => ?_).smul_right _
    rw [lift_mul]
    exact (hZ_ref (pauli H)).mul_right (hZ_env _)
  have hZ_Jout : ∀ i r, Commute Z (W.Jout i r) := fun i r => by
    rw [W.Jout_expand]
    refine (Commute.sum_right _ _ _ fun H _ => ?_).smul_right _
    exact (hZ_out (pauli H)).mul_right (hZ_env _)
  have hZ_P0 : Commute Z (outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 0)) := by
    show Z * _ = _ * Z
    rw [outRefOp_mul, outRefOp_mul, show wtCtrlPathProj S 0 = alignCtrlPathProj S 0 from rfl,
      alignCtrlPathProj_mul_parityZ]
  change Commute Z W.Mfirst
  unfold WeightData.Mfirst
  refine hZ_P0.mul_right (Commute.sum_right _ _ _ fun r _ => ?_)
  have hs : Commute Z (W.sampOut r) := hZ_env (W.sampEnv r)
  have hsh : Commute Z (W.sampOut r)ᴴ := by
    have := hZ_env (W.sampEnv r)ᴴ
    simpa [WeightData.sampOut, WeightData.sampRefEnv, lift_conjTranspose,
      envToRefEnv_conjTranspose] using this
  refine (hsh.mul_right ?_).mul_right hs
  refine Commute.sum_right _ _ _ fun s _ => Commute.sum_right _ _ _ fun t _ => ?_
  refine Commute.smul_right ?_ _
  rw [lift_mul]
  exact (((hZ_env _).mul_right (hZ_Jref s r)).mul_right (hZ_Jout t r)).mul_right (hZ_env _)

/-- `W.Msecond` is Hermitian (by `M_second_eq` and `Mfirst_isHermitian`). -/
theorem Msecond_isHermitian : W.Msecond.IsHermitian := by
  show W.Msecondᴴ = W.Msecond
  rw [M_second_eq W, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (Mfirst_isHermitian W).eq, Matrix.mul_assoc]

/-- `Σ = Z_h Z_{h'}` commutes with `W.Msecond` (by `M_second_eq`, `parityZ_comm_Mfirst` and
`alignSecond_mul_parityZ`). -/
theorem parityZ_comm_Msecond :
    outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.Msecond =
      W.Msecond * outRefOp P (Lab2 k) (Lab2 k) (parityZ S) := by
  have hA : outRefOp P (Lab2 k) (Lab2 k) (parityZ S) *
        outRefOp P (Lab2 k) (Lab2 k) (alignSecond S) =
      outRefOp P (Lab2 k) (Lab2 k) (alignSecond S) *
        outRefOp P (Lab2 k) (Lab2 k) (parityZ S) := by
    rw [outRefOp_mul, outRefOp_mul, alignSecond_mul_parityZ S]
  have hAh : outRefOp P (Lab2 k) (Lab2 k) (parityZ S) *
        (outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))ᴴ =
      (outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))ᴴ *
        outRefOp P (Lab2 k) (Lab2 k) (parityZ S) := by
    have hP : (outRefOp P (Lab2 k) (Lab2 k) (parityZ S))ᴴ =
        outRefOp P (Lab2 k) (Lab2 k) (parityZ S) := by
      rw [outRefOp_conjTranspose, (parityZ_isHermitian S).eq]
    have h := congrArg Matrix.conjTranspose hA
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP] at h
    exact h.symm
  rw [M_second_eq W]
  calc outRefOp P (Lab2 k) (Lab2 k) (parityZ S) *
          ((outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))ᴴ * W.Mfirst *
            outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))
      = (outRefOp P (Lab2 k) (Lab2 k) (parityZ S) *
          (outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))ᴴ) * W.Mfirst *
          outRefOp P (Lab2 k) (Lab2 k) (alignSecond S) := by simp only [Matrix.mul_assoc]
    _ = (outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))ᴴ *
          (outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.Mfirst) *
          outRefOp P (Lab2 k) (Lab2 k) (alignSecond S) := by rw [hAh]; simp only [Matrix.mul_assoc]
    _ = (outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))ᴴ * W.Mfirst *
          (outRefOp P (Lab2 k) (Lab2 k) (parityZ S) *
            outRefOp P (Lab2 k) (Lab2 k) (alignSecond S)) := by
          rw [parityZ_comm_Mfirst W]; simp only [Matrix.mul_assoc]
    _ = ((outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))ᴴ * W.Mfirst *
          outRefOp P (Lab2 k) (Lab2 k) (alignSecond S)) *
          outRefOp P (Lab2 k) (Lab2 k) (parityZ S) := by rw [hA]; simp only [Matrix.mul_assoc]

end HermAndParity

/-! ### C43 (`eq:transfer-orders`, LApp `[H31]`) -/

section TransferOrders

variable {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)

/-- **C43 (`eq:transfer-orders`, LApp `[H31]`, sharp `L²` form)**: for every protocol with
`P.ErrLE ε` and `p ∈ [0, 1]`,
`|W.aFirst - (1 - p) * W.aSecond| ≤ 2 √ε (‖M_first w_first‖₂ + ‖M_second w_second‖₂)`. -/
theorem transfer_orders_L2 [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |W.aFirst - (1 - p) * W.aSecond| ≤
      2 * Real.sqrt ε *
        (L2 (haar2 k) (fun θ => W.Mfirst *ᵥ W.wFirst θ) +
          L2 (haar2 k) (fun θ => W.Msecond *ᵥ W.wSecond θ)) := by
  let A₁ := outRefOp P (Lab2 k) (Lab2 k) (alignFirst S)
  let A₂ := outRefOp P (Lab2 k) (Lab2 k) (alignSecond S)
  let Z := outRefOp P (Lab2 k) (Lab2 k) (parityZ S)
  let X := Z * W.Mfirst
  let a : Theta2 k → OmegaOut2 P k → ℂ := fun θ => A₁ *ᵥ W.wFirst θ
  let b : Theta2 k → OmegaOut2 P k → ℂ := fun θ =>
    (Real.sqrt (1 - p) : ℂ) • (A₂ *ᵥ W.wSecond θ)
  have hZ_herm : Z.IsHermitian := by
    show Zᴴ = Z
    rw [outRefOp_conjTranspose, (parityZ_isHermitian S).eq]
  have hZ_sq : Z * Z = 1 := by
    rw [outRefOp_mul, parityZ_mul_self S]
    ext ω ω'
    simp only [outRefOp_apply, Matrix.one_apply, Prod.ext_iff]
    by_cases h1 : ω.1.1 = ω'.1.1 <;> by_cases h2 : ω.1.2 = ω'.1.2 <;>
      by_cases h3 : ω.2.1 = ω'.2.1 <;> by_cases h4 : ω.2.2 = ω'.2.2 <;> simp [h1, h2, h3, h4]
  have hZ_norm : ∀ u : OmegaOut2 P k → ℂ, ∑ ω, ‖(Z *ᵥ u) ω‖ ^ 2 = ∑ ω, ‖u ω‖ ^ 2 := by
    intro u
    have hdot : star (Z *ᵥ u) ⬝ᵥ (Z *ᵥ u) = star u ⬝ᵥ u := by
      rw [show star (Z *ᵥ u) ⬝ᵥ (Z *ᵥ u) = star (Z *ᵥ u) ⬝ᵥ ((1 : CMatrix _) *ᵥ (Z *ᵥ u)) by
          rw [Matrix.one_mulVec],
        LCOrdersAAux.quad_map, Matrix.mul_one, hZ_herm.eq, hZ_sq, Matrix.one_mulVec]
    have hre := congrArg Complex.re hdot
    have heq : ∀ v : OmegaOut2 P k → ℂ, (star v ⬝ᵥ v).re = ∑ ω, ‖v ω‖ ^ 2 := fun v => by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rwa [heq, heq] at hre
  have hX_herm : X.IsHermitian :=
    LCOrdersAAux.comm_env_mul (parityZ_comm_Mfirst W) hZ_herm (Mfirst_isHermitian W)
  have hA1_herm : A₁.IsHermitian := by
    show A₁ᴴ = A₁
    rw [outRefOp_conjTranspose, show (alignFirst S)ᴴ = alignFirst S from
      (alignCtrlPathProj_isHermitian S 0).eq]
  have hA1_M : A₁ * W.Mfirst = W.Mfirst := wtCtrlPathProj_mul_Mfirst W
  have hM_A1 : W.Mfirst * A₁ = W.Mfirst := by
    have h := congrArg Matrix.conjTranspose hA1_M
    rwa [Matrix.conjTranspose_mul, (Mfirst_isHermitian W).eq, hA1_herm.eq] at h
  have hA1_Z : A₁ * Z = Z * A₁ := by
    rw [outRefOp_mul, outRefOp_mul, alignFirst, alignCtrlPathProj_mul_parityZ]
  have hA2_Z : A₂ * Z = Z * A₂ := by
    rw [outRefOp_mul, outRefOp_mul, alignSecond_mul_parityZ]
  have hA2h_Z : A₂ᴴ * Z = Z * A₂ᴴ := by
    have h := congrArg Matrix.conjTranspose hA2_Z
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hZ_herm.eq] at h
    exact h.symm
  have hA1_X_A1 : A₁ᴴ * X * A₁ = X := by
    rw [hA1_herm.eq]
    calc A₁ * (Z * W.Mfirst) * A₁
        = (A₁ * Z) * (W.Mfirst * A₁) := by simp only [Matrix.mul_assoc]
      _ = Z * (A₁ * W.Mfirst) := by rw [hA1_Z, hM_A1]; simp only [Matrix.mul_assoc]
      _ = X := by rw [hA1_M]
  have hA2_X_A2 : A₂ᴴ * X * A₂ = Z * W.Msecond := by
    calc A₂ᴴ * (Z * W.Mfirst) * A₂
        = (A₂ᴴ * Z) * W.Mfirst * A₂ := by simp only [Matrix.mul_assoc]
      _ = Z * (A₂ᴴ * W.Mfirst * A₂) := by rw [hA2h_Z]; simp only [Matrix.mul_assoc]
      _ = Z * W.Msecond := by rw [← M_second_eq W]
  have hdiff_eq : ∀ θ, a θ - b θ = alignDiff P S p 0 0 0 θ := fun _ => rfl
  have hf_cont : Continuous W.wFirst := by
    have h1 := (fam2 S p 0 0 0 hp ⟨by norm_num, by norm_num⟩).continuous_final P
      (basisInput S false)
    exact (continuous_outRefOp P (continuous_alignCorr S false)).matrix_conjTranspose.matrix_mulVec h1
  have hs_cont : Continuous W.wSecond := by
    have h1 := (fam2 S p 0 0 0 hp ⟨by norm_num, by norm_num⟩).continuous_final P
      (basisInput S true)
    exact (continuous_outRefOp P (continuous_alignCorr S true)).matrix_conjTranspose.matrix_mulVec h1
  have hMf_cont : Continuous fun θ => W.Mfirst *ᵥ W.wFirst θ :=
    continuous_const.matrix_mulVec hf_cont
  have hMs_cont : Continuous fun θ => W.Msecond *ᵥ W.wSecond θ :=
    continuous_const.matrix_mulVec hs_cont
  have hreF_cont : Continuous fun θ => (star (W.wFirst θ) ⬝ᵥ (X *ᵥ W.wFirst θ)).re :=
    Complex.continuous_re.comp (hf_cont.star.dotProduct (continuous_const.matrix_mulVec hf_cont))
  have hreS_cont : Continuous fun θ =>
      (star (W.wSecond θ) ⬝ᵥ ((Z * W.Msecond) *ᵥ W.wSecond θ)).re :=
    Complex.continuous_re.comp (hs_cont.star.dotProduct (continuous_const.matrix_mulVec hs_cont))
  have hpt : ∀ θ,
      |(star (W.wFirst θ) ⬝ᵥ (X *ᵥ W.wFirst θ)).re -
          (1 - p) * (star (W.wSecond θ) ⬝ᵥ ((Z * W.Msecond) *ᵥ W.wSecond θ)).re| ≤
        2 * Real.sqrt ε *
          (Real.sqrt (∑ ω, ‖(W.Mfirst *ᵥ W.wFirst θ) ω‖ ^ 2) +
            Real.sqrt (∑ ω, ‖(W.Msecond *ᵥ W.wSecond θ) ω‖ ^ 2)) := by
    intro θ
    have h1 : star (W.wFirst θ) ⬝ᵥ (X *ᵥ W.wFirst θ) = star (a θ) ⬝ᵥ (X *ᵥ a θ) := by
      show star (W.wFirst θ) ⬝ᵥ (X *ᵥ W.wFirst θ) =
        star (A₁ *ᵥ W.wFirst θ) ⬝ᵥ (X *ᵥ (A₁ *ᵥ W.wFirst θ))
      rw [LCOrdersAAux.quad_map, hA1_X_A1]
    have h1p_sq : star (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (sub_nonneg.2 hp.2)]
    have h2 : ((1 - p : ℝ) : ℂ) * (star (W.wSecond θ) ⬝ᵥ ((Z * W.Msecond) *ᵥ W.wSecond θ)) =
        star (b θ) ⬝ᵥ (X *ᵥ b θ) := by
      set c : ℂ := (Real.sqrt (1 - p) : ℂ)
      have hb_eq : b θ = c • (A₂ *ᵥ W.wSecond θ) := rfl
      rw [hb_eq, Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, LCOrdersAAux.quad_map, hA2_X_A2, ← mul_assoc, mul_comm c (star c), h1p_sq]
    have hdiff_id : star (a θ) ⬝ᵥ (X *ᵥ a θ) - star (b θ) ⬝ᵥ (X *ᵥ b θ) =
        star (a θ - b θ) ⬝ᵥ (X *ᵥ a θ) + star (X *ᵥ b θ) ⬝ᵥ (a θ - b θ) := by
      have hxb : star (X *ᵥ b θ) ⬝ᵥ (a θ - b θ) =
          star (b θ) ⬝ᵥ (X *ᵥ a θ) - star (b θ) ⬝ᵥ (X *ᵥ b θ) := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hX_herm.eq, Matrix.mulVec_sub,
          dotProduct_sub]
      rw [star_sub, sub_dotProduct, hxb]
      ring
    have hXa_norm : ∑ ω, ‖(X *ᵥ a θ) ω‖ ^ 2 = ∑ ω, ‖(W.Mfirst *ᵥ W.wFirst θ) ω‖ ^ 2 := by
      have hvec : X *ᵥ a θ = Z *ᵥ (W.Mfirst *ᵥ W.wFirst θ) := by
        simp only [X, a, Matrix.mulVec_mulVec, Matrix.mul_assoc, hM_A1]
      rw [hvec, hZ_norm]
    have hXb_norm : Real.sqrt (∑ ω, ‖(X *ᵥ b θ) ω‖ ^ 2) ≤
        Real.sqrt (∑ ω, ‖(W.Msecond *ᵥ W.wSecond θ) ω‖ ^ 2) := by
      set y := W.Msecond *ᵥ W.wSecond θ
      have hvec : X *ᵥ b θ = (Real.sqrt (1 - p) : ℂ) • (Z *ᵥ (A₂ *ᵥ y)) := by
        have hm : X * A₂ = Z * A₂ * W.Msecond := by
          change Z * W.Mfirst * A₂ = Z * A₂ * W.Msecond
          rw [Matrix.mul_assoc, M_first_mul_alignSecond W, ← Matrix.mul_assoc]
        calc X *ᵥ b θ
            = (Real.sqrt (1 - p) : ℂ) • (X *ᵥ (A₂ *ᵥ W.wSecond θ)) := Matrix.mulVec_smul _ _ _
          _ = (Real.sqrt (1 - p) : ℂ) • ((X * A₂) *ᵥ W.wSecond θ) := by rw [Matrix.mulVec_mulVec]
          _ = (Real.sqrt (1 - p) : ℂ) • ((Z * A₂ * W.Msecond) *ᵥ W.wSecond θ) := by rw [hm]
          _ = (Real.sqrt (1 - p) : ℂ) • ((Z * (A₂ * W.Msecond)) *ᵥ W.wSecond θ) := by
              rw [Matrix.mul_assoc]
          _ = (Real.sqrt (1 - p) : ℂ) • (Z *ᵥ (A₂ *ᵥ y)) := by
              simp only [y, Matrix.mulVec_mulVec]
      have hA2y : ∑ ω, ‖(A₂ *ᵥ y) ω‖ ^ 2 = ∑ ω, ‖y ω‖ ^ 2 := by
        have hc : A₂ᴴ * A₂ = outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 1) := by
          rw [outRefOp_conjTranspose, outRefOp_mul, conjTranspose_alignSecond_mul S]
          rfl
        have hdot : star (A₂ *ᵥ y) ⬝ᵥ (A₂ *ᵥ y) = star y ⬝ᵥ y := by
          rw [show star (A₂ *ᵥ y) ⬝ᵥ (A₂ *ᵥ y) = star (A₂ *ᵥ y) ⬝ᵥ ((1 : CMatrix _) *ᵥ (A₂ *ᵥ y)) by
              rw [Matrix.one_mulVec],
            LCOrdersAAux.quad_map, Matrix.mul_one, hc]
          have hP1y : outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 1) *ᵥ y = y := by
            change outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 1) *ᵥ (W.Msecond *ᵥ W.wSecond θ) = _
            rw [Matrix.mulVec_mulVec, wtCtrlPathProj_mul_Msecond W]
          rw [hP1y]
        have hre := congrArg Complex.re hdot
        have heq : ∀ v : OmegaOut2 P k → ℂ, (star v ⬝ᵥ v).re = ∑ ω, ‖v ω‖ ^ 2 := fun v => by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
        rwa [heq, heq] at hre
      have hsm : ∑ ω, ‖(X *ᵥ b θ) ω‖ ^ 2 = (1 - p) * ∑ ω, ‖y ω‖ ^ 2 := by
        rw [hvec]
        have hsq : ‖(Real.sqrt (1 - p) : ℂ)‖ ^ 2 = 1 - p := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (sub_nonneg.2 hp.2)]
        calc ∑ ω, ‖((Real.sqrt (1 - p) : ℂ) • (Z *ᵥ (A₂ *ᵥ y))) ω‖ ^ 2
            = ‖(Real.sqrt (1 - p) : ℂ)‖ ^ 2 * ∑ ω, ‖(Z *ᵥ (A₂ *ᵥ y)) ω‖ ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
          _ = (1 - p) * ∑ ω, ‖y ω‖ ^ 2 := by rw [hsq, hZ_norm, hA2y]
      rw [hsm]
      exact Real.sqrt_le_sqrt (mul_le_of_le_one_left
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith [hp.1]))
    have halign : Real.sqrt (∑ ω, ‖(a θ - b θ) ω‖ ^ 2) ≤ 2 * Real.sqrt ε := by
      rw [hdiff_eq θ]
      exact alignment S 0 0 θ hP hp ⟨by norm_num, by norm_num⟩
    have hre_eq : (star (W.wFirst θ) ⬝ᵥ (X *ᵥ W.wFirst θ)).re -
          (1 - p) * (star (W.wSecond θ) ⬝ᵥ ((Z * W.Msecond) *ᵥ W.wSecond θ)).re =
        (star (a θ - b θ) ⬝ᵥ (X *ᵥ a θ) + star (X *ᵥ b θ) ⬝ᵥ (a θ - b θ)).re := by
      have hid : star (W.wFirst θ) ⬝ᵥ (X *ᵥ W.wFirst θ) -
            ((1 - p : ℝ) : ℂ) * (star (W.wSecond θ) ⬝ᵥ ((Z * W.Msecond) *ᵥ W.wSecond θ)) =
          star (a θ - b θ) ⬝ᵥ (X *ᵥ a θ) + star (X *ᵥ b θ) ⬝ᵥ (a θ - b θ) := by
        rw [h1, h2]; exact hdiff_id
      have := congrArg Complex.re hid
      simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] using this
    have hcs : ∀ u y : OmegaOut2 P k → ℂ,
        ‖star u ⬝ᵥ y‖ ≤ Real.sqrt (∑ ω, ‖u ω‖ ^ 2) * Real.sqrt (∑ ω, ‖y ω‖ ^ 2) := fun u y =>
      calc ‖star u ⬝ᵥ y‖ = ‖∑ ω, star (u ω) * y ω‖ := rfl
        _ ≤ ∑ ω, ‖star (u ω) * y ω‖ := norm_sum_le _ _
        _ = ∑ ω, ‖u ω‖ * ‖y ω‖ := by simp only [norm_mul, norm_star]
        _ ≤ Real.sqrt (∑ ω, ‖u ω‖ ^ 2) * Real.sqrt (∑ ω, ‖y ω‖ ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    rw [hre_eq]
    calc |(star (a θ - b θ) ⬝ᵥ (X *ᵥ a θ) + star (X *ᵥ b θ) ⬝ᵥ (a θ - b θ)).re|
        ≤ ‖star (a θ - b θ) ⬝ᵥ (X *ᵥ a θ) + star (X *ᵥ b θ) ⬝ᵥ (a θ - b θ)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖star (a θ - b θ) ⬝ᵥ (X *ᵥ a θ)‖ + ‖star (X *ᵥ b θ) ⬝ᵥ (a θ - b θ)‖ :=
          norm_add_le _ _
      _ ≤ Real.sqrt (∑ ω, ‖(a θ - b θ) ω‖ ^ 2) * Real.sqrt (∑ ω, ‖(X *ᵥ a θ) ω‖ ^ 2) +
            Real.sqrt (∑ ω, ‖(X *ᵥ b θ) ω‖ ^ 2) * Real.sqrt (∑ ω, ‖(a θ - b θ) ω‖ ^ 2) :=
          add_le_add (hcs _ _) (hcs _ _)
      _ = Real.sqrt (∑ ω, ‖(a θ - b θ) ω‖ ^ 2) *
            (Real.sqrt (∑ ω, ‖(W.Mfirst *ᵥ W.wFirst θ) ω‖ ^ 2) +
              Real.sqrt (∑ ω, ‖(X *ᵥ b θ) ω‖ ^ 2)) := by rw [hXa_norm]; ring
      _ ≤ (2 * Real.sqrt ε) *
            (Real.sqrt (∑ ω, ‖(W.Mfirst *ᵥ W.wFirst θ) ω‖ ^ 2) +
              Real.sqrt (∑ ω, ‖(W.Msecond *ᵥ W.wSecond θ) ω‖ ^ 2)) :=
          mul_le_mul halign (add_le_add le_rfl hXb_norm)
            (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
  have hintF := integrable_compact_of_continuous (haar2 k) hreF_cont
  have hintS := integrable_compact_of_continuous (haar2 k) hreS_cont
  have hcF : Continuous fun θ => Real.sqrt (∑ ω, ‖(W.Mfirst *ᵥ W.wFirst θ) ω‖ ^ 2) :=
    (continuous_finsetSum _ fun ω _ => ((continuous_apply ω).comp hMf_cont).norm.pow 2).sqrt
  have hcS : Continuous fun θ => Real.sqrt (∑ ω, ‖(W.Msecond *ᵥ W.wSecond θ) ω‖ ^ 2) :=
    (continuous_finsetSum _ fun ω _ => ((continuous_apply ω).comp hMs_cont).norm.pow 2).sqrt
  have hintRF := integrable_compact_of_continuous (haar2 k) hcF
  have hintRS := integrable_compact_of_continuous (haar2 k) hcS
  have hle_L2 : ∀ (f : Theta2 k → OmegaOut2 P k → ℂ) (hf : Continuous f),
      ∫ θ, Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) ∂(haar2 k) ≤ L2 (haar2 k) f := fun f hf => by
    have hg : Continuous fun θ => Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) :=
      (continuous_finsetSum _ fun ω _ => ((continuous_apply ω).comp hf).norm.pow 2).sqrt
    have hsq : ∀ θ, Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) ^ 2 = ∑ ω, ‖f θ ω‖ ^ 2 := fun θ =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hq : ∀ t : ℝ, 0 ≤ (1 : ℝ) * (t * t) +
        (2 * ∫ θ, Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) ∂(haar2 k)) * t +
        ∫ θ, ∑ ω, ‖f θ ω‖ ^ 2 ∂(haar2 k) := fun t => by
      have hnonneg : 0 ≤ ∫ θ, (Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) + t) ^ 2 ∂(haar2 k) :=
        integral_nonneg fun _ => sq_nonneg _
      have hg_int := integrable_compact_of_continuous (haar2 k) hg
      have hg2_int := integrable_compact_of_continuous (haar2 k) (hg.pow 2)
      have heq : ∫ θ, (Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) + t) ^ 2 ∂(haar2 k) =
          1 * (t * t) + (2 * ∫ θ, Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) ∂(haar2 k)) * t +
            ∫ θ, ∑ ω, ‖f θ ω‖ ^ 2 ∂(haar2 k) := by
        have hpt' : ∀ θ, (Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) + t) ^ 2 =
            ∑ ω, ‖f θ ω‖ ^ 2 + (2 * t) * Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) + t * t := fun θ => by
          rw [show (Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) + t) ^ 2 =
              Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) ^ 2 + (2 * t) * Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) + t * t
              by ring, hsq]
        simp_rw [hpt']
        have hf2_int : Integrable (fun θ => ∑ ω, ‖f θ ω‖ ^ 2) (haar2 k) := by
          simpa only [hsq] using hg2_int
        have hadd1 : Integrable (fun θ => ∑ ω, ‖f θ ω‖ ^ 2 + 2 * t * Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2)) (haar2 k) :=
          hf2_int.add (hg_int.const_mul (2 * t))
        rw [integral_add hadd1 (integrable_const (t * t)),
          integral_add hf2_int (hg_int.const_mul (2 * t)),
          integral_const_mul, integral_const]
        simp only [probReal_univ, smul_eq_mul, one_mul]
        ring
      linarith
    have hd := discrim_le_zero hq
    rw [discrim] at hd
    have hsq_le : (∫ θ, Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) ∂(haar2 k)) ^ 2 ≤
        ∫ θ, ∑ ω, ‖f θ ω‖ ^ 2 ∂(haar2 k) := by nlinarith [hd]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hsq_le)
  calc |W.aFirst - (1 - p) * W.aSecond|
      = |∫ θ, ((star (W.wFirst θ) ⬝ᵥ (X *ᵥ W.wFirst θ)).re -
          (1 - p) * (star (W.wSecond θ) ⬝ᵥ ((Z * W.Msecond) *ᵥ W.wSecond θ)).re) ∂(haar2 k)| := by
        unfold WeightData.aFirst WeightData.aSecond
        rw [integral_sub hintF (hintS.const_mul (1 - p)), integral_const_mul]
    _ ≤ ∫ θ, |(star (W.wFirst θ) ⬝ᵥ (X *ᵥ W.wFirst θ)).re -
          (1 - p) * (star (W.wSecond θ) ⬝ᵥ ((Z * W.Msecond) *ᵥ W.wSecond θ)).re| ∂(haar2 k) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ θ, 2 * Real.sqrt ε *
          (Real.sqrt (∑ ω, ‖(W.Mfirst *ᵥ W.wFirst θ) ω‖ ^ 2) +
            Real.sqrt (∑ ω, ‖(W.Msecond *ᵥ W.wSecond θ) ω‖ ^ 2)) ∂(haar2 k) :=
        integral_mono (hintF.sub (hintS.const_mul (1 - p))).abs
          ((hintRF.add hintRS).const_mul (2 * Real.sqrt ε)) hpt
    _ = 2 * Real.sqrt ε *
          (∫ θ, Real.sqrt (∑ ω, ‖(W.Mfirst *ᵥ W.wFirst θ) ω‖ ^ 2) ∂(haar2 k) +
            ∫ θ, Real.sqrt (∑ ω, ‖(W.Msecond *ᵥ W.wSecond θ) ω‖ ^ 2) ∂(haar2 k)) := by
        rw [integral_const_mul, integral_add hintRF hintRS]
    _ ≤ 2 * Real.sqrt ε *
          (L2 (haar2 k) (fun θ => W.Mfirst *ᵥ W.wFirst θ) +
            L2 (haar2 k) (fun θ => W.Msecond *ᵥ W.wSecond θ)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (hle_L2 _ hMf_cont) (hle_L2 _ hMs_cont))
          (by positivity)

/-- **C43 (`transfer_orders`, plan's form)**:
`|W.aFirst - (1 - p) * W.aSecond| ≤ 2 √ε (W.normFirst + W.normSecond)`. -/
theorem transfer_orders [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |W.aFirst - (1 - p) * W.aSecond| ≤ 2 * Real.sqrt ε * (W.normFirst + W.normSecond) := by
  refine (transfer_orders_L2 W hP hp).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold WeightData.normFirst WeightData.normSecond
  linarith [L2_nonneg (haar2 k) W.DVG, L2_nonneg (haar2 k) W.DU]

/-- **C43 (generic norm bound `B`)**: if `W.normFirst ≤ B` and `W.normSecond ≤ B`, then
`|W.aFirst - (1 - p) * W.aSecond| ≤ 4 B √ε` (covers both two-list `B = C · b √β` and
equal-budget `B = C · b^{3/2}`). -/
theorem transfer_orders_le [NeZero D] {ε B : ℝ} (hP : P.ErrLE ε) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hF : W.normFirst ≤ B) (hS : W.normSecond ≤ B) :
    |W.aFirst - (1 - p) * W.aSecond| ≤ 4 * B * Real.sqrt ε := by
  calc |W.aFirst - (1 - p) * W.aSecond|
      ≤ 2 * Real.sqrt ε * (W.normFirst + W.normSecond) := transfer_orders W hP hp
    _ ≤ 2 * Real.sqrt ε * (B + B) :=
        mul_le_mul_of_nonneg_left (add_le_add hF hS) (by positivity)
    _ = 4 * B * Real.sqrt ε := by ring

/-- **C43 (two-list form, master plan 5.3)**: for `HP : TC.HighParams cs k` and
`W : WeightData S HP.p P`, if `W.normFirst, W.normSecond ≤ C (HP.b √HP.β)`, then
`|W.aFirst - (1 - HP.p) * W.aSecond| ≤ 4 C (HP.b √HP.β) √ε`. -/
theorem transfer_orders_twoList [NeZero D] {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (W : WeightData S HP.p P) {ε C : ℝ} (hP : P.ErrLE ε)
    (hF : W.normFirst ≤ C * (HP.b * Real.sqrt HP.β))
    (hS : W.normSecond ≤ C * (HP.b * Real.sqrt HP.β)) :
    |W.aFirst - (1 - HP.p) * W.aSecond| ≤ 4 * C * (HP.b * Real.sqrt HP.β) * Real.sqrt ε := by
  simpa [mul_assoc] using transfer_orders_le W hP (highP_mem_Icc HP) hF hS

/-- **C43 (`eq:transfer-orders`, sharp `L²` form, family-local)**: same as `transfer_orders_L2`
from `TC.ErrLEOnFam2Zero P S p ε`. -/
theorem transfer_orders_L2_of_error [NeZero D] {ε : ℝ}
    (hP : TC.ErrLEOnFam2Zero P S p ε) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |W.aFirst - (1 - p) * W.aSecond| ≤
      2 * Real.sqrt ε *
        (L2 (haar2 k) (fun θ => W.Mfirst *ᵥ W.wFirst θ) +
          L2 (haar2 k) (fun θ => W.Msecond *ᵥ W.wSecond θ)) := by
  let A₁ := outRefOp P (Lab2 k) (Lab2 k) (alignFirst S)
  let A₂ := outRefOp P (Lab2 k) (Lab2 k) (alignSecond S)
  let Z := outRefOp P (Lab2 k) (Lab2 k) (parityZ S)
  let X := Z * W.Mfirst
  let a : Theta2 k → OmegaOut2 P k → ℂ := fun θ => A₁ *ᵥ W.wFirst θ
  let b : Theta2 k → OmegaOut2 P k → ℂ := fun θ =>
    (Real.sqrt (1 - p) : ℂ) • (A₂ *ᵥ W.wSecond θ)
  have hZ_herm : Z.IsHermitian := by
    show Zᴴ = Z
    rw [outRefOp_conjTranspose, (parityZ_isHermitian S).eq]
  have hZ_sq : Z * Z = 1 := by
    rw [outRefOp_mul, parityZ_mul_self S]
    ext ω ω'
    simp only [outRefOp_apply, Matrix.one_apply, Prod.ext_iff]
    by_cases h1 : ω.1.1 = ω'.1.1 <;> by_cases h2 : ω.1.2 = ω'.1.2 <;>
      by_cases h3 : ω.2.1 = ω'.2.1 <;> by_cases h4 : ω.2.2 = ω'.2.2 <;> simp [h1, h2, h3, h4]
  have hZ_norm : ∀ u : OmegaOut2 P k → ℂ, ∑ ω, ‖(Z *ᵥ u) ω‖ ^ 2 = ∑ ω, ‖u ω‖ ^ 2 := by
    intro u
    have hdot : star (Z *ᵥ u) ⬝ᵥ (Z *ᵥ u) = star u ⬝ᵥ u := by
      rw [show star (Z *ᵥ u) ⬝ᵥ (Z *ᵥ u) = star (Z *ᵥ u) ⬝ᵥ ((1 : CMatrix _) *ᵥ (Z *ᵥ u)) by
          rw [Matrix.one_mulVec],
        LCOrdersAAux.quad_map, Matrix.mul_one, hZ_herm.eq, hZ_sq, Matrix.one_mulVec]
    have hre := congrArg Complex.re hdot
    have heq : ∀ v : OmegaOut2 P k → ℂ, (star v ⬝ᵥ v).re = ∑ ω, ‖v ω‖ ^ 2 := fun v => by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rwa [heq, heq] at hre
  have hX_herm : X.IsHermitian :=
    LCOrdersAAux.comm_env_mul (parityZ_comm_Mfirst W) hZ_herm (Mfirst_isHermitian W)
  have hA1_herm : A₁.IsHermitian := by
    show A₁ᴴ = A₁
    rw [outRefOp_conjTranspose, show (alignFirst S)ᴴ = alignFirst S from
      (alignCtrlPathProj_isHermitian S 0).eq]
  have hA1_M : A₁ * W.Mfirst = W.Mfirst := wtCtrlPathProj_mul_Mfirst W
  have hM_A1 : W.Mfirst * A₁ = W.Mfirst := by
    have h := congrArg Matrix.conjTranspose hA1_M
    rwa [Matrix.conjTranspose_mul, (Mfirst_isHermitian W).eq, hA1_herm.eq] at h
  have hA1_Z : A₁ * Z = Z * A₁ := by
    rw [outRefOp_mul, outRefOp_mul, alignFirst, alignCtrlPathProj_mul_parityZ]
  have hA2_Z : A₂ * Z = Z * A₂ := by
    rw [outRefOp_mul, outRefOp_mul, alignSecond_mul_parityZ]
  have hA2h_Z : A₂ᴴ * Z = Z * A₂ᴴ := by
    have h := congrArg Matrix.conjTranspose hA2_Z
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hZ_herm.eq] at h
    exact h.symm
  have hA1_X_A1 : A₁ᴴ * X * A₁ = X := by
    rw [hA1_herm.eq]
    calc A₁ * (Z * W.Mfirst) * A₁
        = (A₁ * Z) * (W.Mfirst * A₁) := by simp only [Matrix.mul_assoc]
      _ = Z * (A₁ * W.Mfirst) := by rw [hA1_Z, hM_A1]; simp only [Matrix.mul_assoc]
      _ = X := by rw [hA1_M]
  have hA2_X_A2 : A₂ᴴ * X * A₂ = Z * W.Msecond := by
    calc A₂ᴴ * (Z * W.Mfirst) * A₂
        = (A₂ᴴ * Z) * W.Mfirst * A₂ := by simp only [Matrix.mul_assoc]
      _ = Z * (A₂ᴴ * W.Mfirst * A₂) := by rw [hA2h_Z]; simp only [Matrix.mul_assoc]
      _ = Z * W.Msecond := by rw [← M_second_eq W]
  have hdiff_eq : ∀ θ, a θ - b θ = alignDiff P S p 0 0 0 θ := fun _ => rfl
  have hf_cont : Continuous W.wFirst := by
    have h1 := (fam2 S p 0 0 0 hp ⟨by norm_num, by norm_num⟩).continuous_final P
      (basisInput S false)
    exact (continuous_outRefOp P (continuous_alignCorr S false)).matrix_conjTranspose.matrix_mulVec h1
  have hs_cont : Continuous W.wSecond := by
    have h1 := (fam2 S p 0 0 0 hp ⟨by norm_num, by norm_num⟩).continuous_final P
      (basisInput S true)
    exact (continuous_outRefOp P (continuous_alignCorr S true)).matrix_conjTranspose.matrix_mulVec h1
  have hMf_cont : Continuous fun θ => W.Mfirst *ᵥ W.wFirst θ :=
    continuous_const.matrix_mulVec hf_cont
  have hMs_cont : Continuous fun θ => W.Msecond *ᵥ W.wSecond θ :=
    continuous_const.matrix_mulVec hs_cont
  have hreF_cont : Continuous fun θ => (star (W.wFirst θ) ⬝ᵥ (X *ᵥ W.wFirst θ)).re :=
    Complex.continuous_re.comp (hf_cont.star.dotProduct (continuous_const.matrix_mulVec hf_cont))
  have hreS_cont : Continuous fun θ =>
      (star (W.wSecond θ) ⬝ᵥ ((Z * W.Msecond) *ᵥ W.wSecond θ)).re :=
    Complex.continuous_re.comp (hs_cont.star.dotProduct (continuous_const.matrix_mulVec hs_cont))
  have hpt : ∀ θ,
      |(star (W.wFirst θ) ⬝ᵥ (X *ᵥ W.wFirst θ)).re -
          (1 - p) * (star (W.wSecond θ) ⬝ᵥ ((Z * W.Msecond) *ᵥ W.wSecond θ)).re| ≤
        2 * Real.sqrt ε *
          (Real.sqrt (∑ ω, ‖(W.Mfirst *ᵥ W.wFirst θ) ω‖ ^ 2) +
            Real.sqrt (∑ ω, ‖(W.Msecond *ᵥ W.wSecond θ) ω‖ ^ 2)) := by
    intro θ
    have h1 : star (W.wFirst θ) ⬝ᵥ (X *ᵥ W.wFirst θ) = star (a θ) ⬝ᵥ (X *ᵥ a θ) := by
      show star (W.wFirst θ) ⬝ᵥ (X *ᵥ W.wFirst θ) =
        star (A₁ *ᵥ W.wFirst θ) ⬝ᵥ (X *ᵥ (A₁ *ᵥ W.wFirst θ))
      rw [LCOrdersAAux.quad_map, hA1_X_A1]
    have h1p_sq : star (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (sub_nonneg.2 hp.2)]
    have h2 : ((1 - p : ℝ) : ℂ) * (star (W.wSecond θ) ⬝ᵥ ((Z * W.Msecond) *ᵥ W.wSecond θ)) =
        star (b θ) ⬝ᵥ (X *ᵥ b θ) := by
      set c : ℂ := (Real.sqrt (1 - p) : ℂ)
      have hb_eq : b θ = c • (A₂ *ᵥ W.wSecond θ) := rfl
      rw [hb_eq, Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, LCOrdersAAux.quad_map, hA2_X_A2, ← mul_assoc, mul_comm c (star c), h1p_sq]
    have hdiff_id : star (a θ) ⬝ᵥ (X *ᵥ a θ) - star (b θ) ⬝ᵥ (X *ᵥ b θ) =
        star (a θ - b θ) ⬝ᵥ (X *ᵥ a θ) + star (X *ᵥ b θ) ⬝ᵥ (a θ - b θ) := by
      have hxb : star (X *ᵥ b θ) ⬝ᵥ (a θ - b θ) =
          star (b θ) ⬝ᵥ (X *ᵥ a θ) - star (b θ) ⬝ᵥ (X *ᵥ b θ) := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hX_herm.eq, Matrix.mulVec_sub,
          dotProduct_sub]
      rw [star_sub, sub_dotProduct, hxb]
      ring
    have hXa_norm : ∑ ω, ‖(X *ᵥ a θ) ω‖ ^ 2 = ∑ ω, ‖(W.Mfirst *ᵥ W.wFirst θ) ω‖ ^ 2 := by
      have hvec : X *ᵥ a θ = Z *ᵥ (W.Mfirst *ᵥ W.wFirst θ) := by
        simp only [X, a, Matrix.mulVec_mulVec, Matrix.mul_assoc, hM_A1]
      rw [hvec, hZ_norm]
    have hXb_norm : Real.sqrt (∑ ω, ‖(X *ᵥ b θ) ω‖ ^ 2) ≤
        Real.sqrt (∑ ω, ‖(W.Msecond *ᵥ W.wSecond θ) ω‖ ^ 2) := by
      set y := W.Msecond *ᵥ W.wSecond θ
      have hvec : X *ᵥ b θ = (Real.sqrt (1 - p) : ℂ) • (Z *ᵥ (A₂ *ᵥ y)) := by
        have hm : X * A₂ = Z * A₂ * W.Msecond := by
          change Z * W.Mfirst * A₂ = Z * A₂ * W.Msecond
          rw [Matrix.mul_assoc, M_first_mul_alignSecond W, ← Matrix.mul_assoc]
        calc X *ᵥ b θ
            = (Real.sqrt (1 - p) : ℂ) • (X *ᵥ (A₂ *ᵥ W.wSecond θ)) := Matrix.mulVec_smul _ _ _
          _ = (Real.sqrt (1 - p) : ℂ) • ((X * A₂) *ᵥ W.wSecond θ) := by rw [Matrix.mulVec_mulVec]
          _ = (Real.sqrt (1 - p) : ℂ) • ((Z * A₂ * W.Msecond) *ᵥ W.wSecond θ) := by rw [hm]
          _ = (Real.sqrt (1 - p) : ℂ) • ((Z * (A₂ * W.Msecond)) *ᵥ W.wSecond θ) := by
              rw [Matrix.mul_assoc]
          _ = (Real.sqrt (1 - p) : ℂ) • (Z *ᵥ (A₂ *ᵥ y)) := by
              simp only [y, Matrix.mulVec_mulVec]
      have hA2y : ∑ ω, ‖(A₂ *ᵥ y) ω‖ ^ 2 = ∑ ω, ‖y ω‖ ^ 2 := by
        have hc : A₂ᴴ * A₂ = outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 1) := by
          rw [outRefOp_conjTranspose, outRefOp_mul, conjTranspose_alignSecond_mul S]
          rfl
        have hdot : star (A₂ *ᵥ y) ⬝ᵥ (A₂ *ᵥ y) = star y ⬝ᵥ y := by
          rw [show star (A₂ *ᵥ y) ⬝ᵥ (A₂ *ᵥ y) = star (A₂ *ᵥ y) ⬝ᵥ ((1 : CMatrix _) *ᵥ (A₂ *ᵥ y)) by
              rw [Matrix.one_mulVec],
            LCOrdersAAux.quad_map, Matrix.mul_one, hc]
          have hP1y : outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 1) *ᵥ y = y := by
            change outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 1) *ᵥ (W.Msecond *ᵥ W.wSecond θ) = _
            rw [Matrix.mulVec_mulVec, wtCtrlPathProj_mul_Msecond W]
          rw [hP1y]
        have hre := congrArg Complex.re hdot
        have heq : ∀ v : OmegaOut2 P k → ℂ, (star v ⬝ᵥ v).re = ∑ ω, ‖v ω‖ ^ 2 := fun v => by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
        rwa [heq, heq] at hre
      have hsm : ∑ ω, ‖(X *ᵥ b θ) ω‖ ^ 2 = (1 - p) * ∑ ω, ‖y ω‖ ^ 2 := by
        rw [hvec]
        have hsq : ‖(Real.sqrt (1 - p) : ℂ)‖ ^ 2 = 1 - p := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (sub_nonneg.2 hp.2)]
        calc ∑ ω, ‖((Real.sqrt (1 - p) : ℂ) • (Z *ᵥ (A₂ *ᵥ y))) ω‖ ^ 2
            = ‖(Real.sqrt (1 - p) : ℂ)‖ ^ 2 * ∑ ω, ‖(Z *ᵥ (A₂ *ᵥ y)) ω‖ ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
          _ = (1 - p) * ∑ ω, ‖y ω‖ ^ 2 := by rw [hsq, hZ_norm, hA2y]
      rw [hsm]
      exact Real.sqrt_le_sqrt (mul_le_of_le_one_left
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith [hp.1]))
    have halign : Real.sqrt (∑ ω, ‖(a θ - b θ) ω‖ ^ 2) ≤ 2 * Real.sqrt ε := by
      rw [hdiff_eq θ]
      exact alignment_of_error S 0 0 θ hp ⟨by norm_num, by norm_num⟩ (hP hp θ)
    have hre_eq : (star (W.wFirst θ) ⬝ᵥ (X *ᵥ W.wFirst θ)).re -
          (1 - p) * (star (W.wSecond θ) ⬝ᵥ ((Z * W.Msecond) *ᵥ W.wSecond θ)).re =
        (star (a θ - b θ) ⬝ᵥ (X *ᵥ a θ) + star (X *ᵥ b θ) ⬝ᵥ (a θ - b θ)).re := by
      have hid : star (W.wFirst θ) ⬝ᵥ (X *ᵥ W.wFirst θ) -
            ((1 - p : ℝ) : ℂ) * (star (W.wSecond θ) ⬝ᵥ ((Z * W.Msecond) *ᵥ W.wSecond θ)) =
          star (a θ - b θ) ⬝ᵥ (X *ᵥ a θ) + star (X *ᵥ b θ) ⬝ᵥ (a θ - b θ) := by
        rw [h1, h2]; exact hdiff_id
      have := congrArg Complex.re hid
      simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] using this
    have hcs : ∀ u y : OmegaOut2 P k → ℂ,
        ‖star u ⬝ᵥ y‖ ≤ Real.sqrt (∑ ω, ‖u ω‖ ^ 2) * Real.sqrt (∑ ω, ‖y ω‖ ^ 2) := fun u y =>
      calc ‖star u ⬝ᵥ y‖ = ‖∑ ω, star (u ω) * y ω‖ := rfl
        _ ≤ ∑ ω, ‖star (u ω) * y ω‖ := norm_sum_le _ _
        _ = ∑ ω, ‖u ω‖ * ‖y ω‖ := by simp only [norm_mul, norm_star]
        _ ≤ Real.sqrt (∑ ω, ‖u ω‖ ^ 2) * Real.sqrt (∑ ω, ‖y ω‖ ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    rw [hre_eq]
    calc |(star (a θ - b θ) ⬝ᵥ (X *ᵥ a θ) + star (X *ᵥ b θ) ⬝ᵥ (a θ - b θ)).re|
        ≤ ‖star (a θ - b θ) ⬝ᵥ (X *ᵥ a θ) + star (X *ᵥ b θ) ⬝ᵥ (a θ - b θ)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖star (a θ - b θ) ⬝ᵥ (X *ᵥ a θ)‖ + ‖star (X *ᵥ b θ) ⬝ᵥ (a θ - b θ)‖ :=
          norm_add_le _ _
      _ ≤ Real.sqrt (∑ ω, ‖(a θ - b θ) ω‖ ^ 2) * Real.sqrt (∑ ω, ‖(X *ᵥ a θ) ω‖ ^ 2) +
            Real.sqrt (∑ ω, ‖(X *ᵥ b θ) ω‖ ^ 2) * Real.sqrt (∑ ω, ‖(a θ - b θ) ω‖ ^ 2) :=
          add_le_add (hcs _ _) (hcs _ _)
      _ = Real.sqrt (∑ ω, ‖(a θ - b θ) ω‖ ^ 2) *
            (Real.sqrt (∑ ω, ‖(W.Mfirst *ᵥ W.wFirst θ) ω‖ ^ 2) +
              Real.sqrt (∑ ω, ‖(X *ᵥ b θ) ω‖ ^ 2)) := by rw [hXa_norm]; ring
      _ ≤ (2 * Real.sqrt ε) *
            (Real.sqrt (∑ ω, ‖(W.Mfirst *ᵥ W.wFirst θ) ω‖ ^ 2) +
              Real.sqrt (∑ ω, ‖(W.Msecond *ᵥ W.wSecond θ) ω‖ ^ 2)) :=
          mul_le_mul halign (add_le_add le_rfl hXb_norm)
            (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
  have hintF := integrable_compact_of_continuous (haar2 k) hreF_cont
  have hintS := integrable_compact_of_continuous (haar2 k) hreS_cont
  have hcF : Continuous fun θ => Real.sqrt (∑ ω, ‖(W.Mfirst *ᵥ W.wFirst θ) ω‖ ^ 2) :=
    (continuous_finsetSum _ fun ω _ => ((continuous_apply ω).comp hMf_cont).norm.pow 2).sqrt
  have hcS : Continuous fun θ => Real.sqrt (∑ ω, ‖(W.Msecond *ᵥ W.wSecond θ) ω‖ ^ 2) :=
    (continuous_finsetSum _ fun ω _ => ((continuous_apply ω).comp hMs_cont).norm.pow 2).sqrt
  have hintRF := integrable_compact_of_continuous (haar2 k) hcF
  have hintRS := integrable_compact_of_continuous (haar2 k) hcS
  have hle_L2 : ∀ (f : Theta2 k → OmegaOut2 P k → ℂ) (hf : Continuous f),
      ∫ θ, Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) ∂(haar2 k) ≤ L2 (haar2 k) f := fun f hf => by
    have hg : Continuous fun θ => Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) :=
      (continuous_finsetSum _ fun ω _ => ((continuous_apply ω).comp hf).norm.pow 2).sqrt
    have hsq : ∀ θ, Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) ^ 2 = ∑ ω, ‖f θ ω‖ ^ 2 := fun θ =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hq : ∀ t : ℝ, 0 ≤ (1 : ℝ) * (t * t) +
        (2 * ∫ θ, Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) ∂(haar2 k)) * t +
        ∫ θ, ∑ ω, ‖f θ ω‖ ^ 2 ∂(haar2 k) := fun t => by
      have hnonneg : 0 ≤ ∫ θ, (Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) + t) ^ 2 ∂(haar2 k) :=
        integral_nonneg fun _ => sq_nonneg _
      have hg_int := integrable_compact_of_continuous (haar2 k) hg
      have hg2_int := integrable_compact_of_continuous (haar2 k) (hg.pow 2)
      have heq : ∫ θ, (Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) + t) ^ 2 ∂(haar2 k) =
          1 * (t * t) + (2 * ∫ θ, Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) ∂(haar2 k)) * t +
            ∫ θ, ∑ ω, ‖f θ ω‖ ^ 2 ∂(haar2 k) := by
        have hpt' : ∀ θ, (Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) + t) ^ 2 =
            ∑ ω, ‖f θ ω‖ ^ 2 + (2 * t) * Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) + t * t := fun θ => by
          rw [show (Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) + t) ^ 2 =
              Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) ^ 2 + (2 * t) * Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) + t * t
              by ring, hsq]
        simp_rw [hpt']
        have hf2_int : Integrable (fun θ => ∑ ω, ‖f θ ω‖ ^ 2) (haar2 k) := by
          simpa only [hsq] using hg2_int
        have hadd1 : Integrable (fun θ => ∑ ω, ‖f θ ω‖ ^ 2 + 2 * t * Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2)) (haar2 k) :=
          hf2_int.add (hg_int.const_mul (2 * t))
        rw [integral_add hadd1 (integrable_const (t * t)),
          integral_add hf2_int (hg_int.const_mul (2 * t)),
          integral_const_mul, integral_const]
        simp only [probReal_univ, smul_eq_mul, one_mul]
        ring
      linarith
    have hd := discrim_le_zero hq
    rw [discrim] at hd
    have hsq_le : (∫ θ, Real.sqrt (∑ ω, ‖f θ ω‖ ^ 2) ∂(haar2 k)) ^ 2 ≤
        ∫ θ, ∑ ω, ‖f θ ω‖ ^ 2 ∂(haar2 k) := by nlinarith [hd]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hsq_le)
  calc |W.aFirst - (1 - p) * W.aSecond|
      = |∫ θ, ((star (W.wFirst θ) ⬝ᵥ (X *ᵥ W.wFirst θ)).re -
          (1 - p) * (star (W.wSecond θ) ⬝ᵥ ((Z * W.Msecond) *ᵥ W.wSecond θ)).re) ∂(haar2 k)| := by
        unfold WeightData.aFirst WeightData.aSecond
        rw [integral_sub hintF (hintS.const_mul (1 - p)), integral_const_mul]
    _ ≤ ∫ θ, |(star (W.wFirst θ) ⬝ᵥ (X *ᵥ W.wFirst θ)).re -
          (1 - p) * (star (W.wSecond θ) ⬝ᵥ ((Z * W.Msecond) *ᵥ W.wSecond θ)).re| ∂(haar2 k) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ θ, 2 * Real.sqrt ε *
          (Real.sqrt (∑ ω, ‖(W.Mfirst *ᵥ W.wFirst θ) ω‖ ^ 2) +
            Real.sqrt (∑ ω, ‖(W.Msecond *ᵥ W.wSecond θ) ω‖ ^ 2)) ∂(haar2 k) :=
        integral_mono (hintF.sub (hintS.const_mul (1 - p))).abs
          ((hintRF.add hintRS).const_mul (2 * Real.sqrt ε)) hpt
    _ = 2 * Real.sqrt ε *
          (∫ θ, Real.sqrt (∑ ω, ‖(W.Mfirst *ᵥ W.wFirst θ) ω‖ ^ 2) ∂(haar2 k) +
            ∫ θ, Real.sqrt (∑ ω, ‖(W.Msecond *ᵥ W.wSecond θ) ω‖ ^ 2) ∂(haar2 k)) := by
        rw [integral_const_mul, integral_add hintRF hintRS]
    _ ≤ 2 * Real.sqrt ε *
          (L2 (haar2 k) (fun θ => W.Mfirst *ᵥ W.wFirst θ) +
            L2 (haar2 k) (fun θ => W.Msecond *ᵥ W.wSecond θ)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (hle_L2 _ hMf_cont) (hle_L2 _ hMs_cont))
          (by positivity)

/-- **C43 (`transfer_orders`, family-local)**: same as `transfer_orders` from
`TC.ErrLEOnFam2Zero P S p ε`. -/
theorem transfer_orders_of_error [NeZero D] {ε : ℝ}
    (hP : TC.ErrLEOnFam2Zero P S p ε) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |W.aFirst - (1 - p) * W.aSecond| ≤ 2 * Real.sqrt ε * (W.normFirst + W.normSecond) := by
  refine (transfer_orders_L2_of_error W hP hp).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold WeightData.normFirst WeightData.normSecond
  linarith [L2_nonneg (haar2 k) W.DVG, L2_nonneg (haar2 k) W.DU]

/-- **C43 (generic norm bound `B`, family-local)**: same as `transfer_orders_le` from
`TC.ErrLEOnFam2Zero P S p ε`. -/
theorem transfer_orders_le_of_error [NeZero D] {ε B : ℝ}
    (hP : TC.ErrLEOnFam2Zero P S p ε) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hF : W.normFirst ≤ B) (hS : W.normSecond ≤ B) :
    |W.aFirst - (1 - p) * W.aSecond| ≤ 4 * B * Real.sqrt ε := by
  calc |W.aFirst - (1 - p) * W.aSecond|
      ≤ 2 * Real.sqrt ε * (W.normFirst + W.normSecond) := transfer_orders_of_error W hP hp
    _ ≤ 2 * Real.sqrt ε * (B + B) :=
        mul_le_mul_of_nonneg_left (add_le_add hF hS) (by positivity)
    _ = 4 * B * Real.sqrt ε := by ring

/-- **C43 (two-list form, family-local)**: same as `transfer_orders_twoList` from
`TC.ErrLEOnFam2Zero P S HP.p ε`. -/
theorem transfer_orders_twoList_of_error [NeZero D] {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (W : WeightData S HP.p P) {ε C : ℝ} (hP : TC.ErrLEOnFam2Zero P S HP.p ε)
    (hF : W.normFirst ≤ C * (HP.b * Real.sqrt HP.β))
    (hS : W.normSecond ≤ C * (HP.b * Real.sqrt HP.β)) :
    |W.aFirst - (1 - HP.p) * W.aSecond| ≤ 4 * C * (HP.b * Real.sqrt HP.β) * Real.sqrt ε := by
  simpa [mul_assoc] using transfer_orders_le_of_error W hP (highP_mem_Icc HP) hF hS

end TransferOrders

end

end Indefinite.LC
