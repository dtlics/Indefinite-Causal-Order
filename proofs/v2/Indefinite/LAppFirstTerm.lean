import Indefinite.LAppFirstTermA

/-!
# First term of `eq:splitweights` on `MidCfg` (`LAppFirstTerm`, claim `[L18]`)

Tier C module `LAppFirstTerm` (row `LAppFirstTerm` of Tier C outline Part 5.7, Lemma 9
chain).  Its self-contained tensor-power and Gaussian layer `LAppFirstTermA` (`retRegs`,
`retResolventSites`, `retTransferSites`, `retDenomSites`, `gaussH`, `norm_R_sub_Tinv_le`,
`one_sub_Rs_sq_le`, `firstTermConst`, `firstTermConst_le`, `liftLegB`, `liftLegBSym`,
`first_term_gauss_le`, `first_term_tensor_le`, `norm_first_term_tensor_sq_le`) is imported and
re-exported; consumers (`LAppRetained`) import only this file.

**Paper.**  Appendix D (`sections/weights.tex`), subsection `app:lost` (lines 125–158):
* In the first term `V_t† E_{I_s}ᵀ (I − R_s) D_R ψ_second` of `eq:splitweights`, `R_s` is common
  to every `t`, so the one-leg estimate `[L15]` applies to the whole outward list at once.
* On the sectors where the outward joint list `(I_t, O_t)` has first row at most `a` (in
  `LAppRetained`: `a = jointRow (2^k) (effMB LP)`) and at most `mMax ≤ 2 N` earlier `C`-tagged
  returns occur before `s` (in `LAppRetained`: `mMax = ⌊2 δ N⌋₊`, mass outside controlled by
  `LAppExceptional.successes_le`),
  `‖V† E_{I_s}ᵀ (I − R_s)‖² ≤ 9 (λ + a / N)`.

**Plan.**  Tier C outline Part 5.7 (row `LAppFirstTerm`: imports `LAppWeightsDef`,
`LAppInvCompression`, `LAppLeg`, `LAppSymExt`), Part 6 (X1, X9), P28; lower-bound appendix outline
claim `[L18]` steps (1)–(6), flag FL12, and §5.3 entry `LAppFirstTerm` (`norm_R_sub_Tinv_le`,
`one_sub_Rs_sq_le`, `first_term_le`).

## Contents

* **Return-count sector projectors:** `retCountLEEnv` (on `LowEnv`), `retCountLEProj` (on `MidCfg`),
  their Hermiticity, idempotence, `retCountLEProj_le_one`, decomposition
  `retCountLEProj_eq_sum_tagBlockProj`, bridge `one_sub_retCountLEEnv_eq_diag` (to
  `LAppExceptional.presentCount`), intertwining `braFO_mul_liftEnv_retCountLE`, and commutations
  with `midJointSectorProj`, `(midRegs P k κ).op1` and `RsMid`.
* **Plan `[L18]` on `MidCfg`:** **`first_term_le`** (sum-of-squares form for `LAppRetained`:
  `∑_{t ∈ sitesOut} ‖braPair t *ᵥ (op1 .out E₀ᵀ *ᵥ ((1 − RsMid s) *ᵥ (G_out * retCountLE *ᵥ x)))‖²
  ≤ 9 (λ + a / 4^k) ‖x‖²` for `s ∈ slotSet P (!π)`, `sitesOut ⊆ slotSet P π`, `0 ≤ λ ≤ 1`,
  `mMax ≤ 2 · 4^k`, `‖E₀‖ ≤ 1`).

## Conventions

* `retCountLEEnv` counts `C`-tagged slots in `S` (i.e. `isSlotTagC P i (e i) = true`), matching
  `tagBlockProj_tagCProjMid_eq_diag` (`LAppWeightsDef`) and `presentCount` with `tagCInLens`
  (`one_sub_retCountLEEnv_eq_diag`).
* `sitesOut ⊆ slotSet P π` covers both `slotSet P π` (the full outward list) and
  `(slotSet P π).filter (s < ·)` (the outward slots strictly after `s`).  In `LAppRetained`,
  taking `sitesOut := slotSet P π` matches `normSq_one_sub_jointSector_ψ_le` directly (adding
  nonnegative terms `t ≤ s` only enlarges the left side).
* `midRegs.op1 .ref D₀` commutes with `midRegs.op1 .out E₀ᵀ`, `1 - RsMid s`, `midJointSectorProj`,
  and `retCountLEProj`, and `(midRegs.op1 .ref D₀) * (midRegs.op1 .out E₀ᵀ) = midCenterOp D₀ E₀ᵀ`
  (`midRegs_op1_ref_mul_out`).

## Proof routes

* `retCountLEProj_isHermitian`, `retCountLEProj_mul_self`, `retCountLEProj_le_one`,
  `retCountLEProj_commute_op1`, `retCountLEProj_commute_RsMid`,
  `midJointSectorProj_commute_retCountLEProj`: direct from `Matrix.diagonal_*`,
  `retCountLEProj_eq_sum_tagBlockProj`, `tagBlockProj_tagCProjMid_eq_diag`,
  `tagBlockProj_commute` (with `tagC_commute_op1`), and `weightRAt_commute_of_commute`.
* `one_sub_retCountLEEnv_eq_diag`: `((e i).bind (slotTagLens P tagCInLens i).get).isSome =
  isSlotTagC P i (e i)` by cases on `P.pattern i`, `e i`, and `LC.Lab1`.
* `braFO_mul_liftEnv_retCountLE`: entrywise from `braFO` (`Function.update_of_ne` for `i ∈ S`,
  since `s ∉ S`).
* `first_term_le`: put `sitesRet := (slotSet P (!π)).filter (· < s)` (note `s ∉ sitesOut`,
  `s ∉ sitesRet`, and `Disjoint sitesOut sitesRet` by `ne_of_mem_slotSet_ne` and `lt_irrefl`).
  Let `y := (midJointSectorProj P k κ a sitesOut * retCountLEProj P k κ sitesRet mMax) *ᵥ x`.
  Decompose `y` over `(U, W)` with `U ⊆ sitesRet` (the `C`-tagged subset, `U.card ≤ mMax`) and
  `W ⊆ sitesOut` (the `P`-tagged subset).  On slice `(U, W)`:
  1. `braPair t` vanishes for `t ∈ sitesOut \ W`, and for distinct `(U, W)` the images of slice
     `(U, W)` under `t ↦ braPair t` (`t ∈ W`) lie in disjoint regions of `RestCfg` (recover `U`
     from `sitesRet` and `W` as `insert t (sitesOut.filter isSlotTagP)`).
  2. By `tagBlockProj_mul_weightRAt`, `RsMid s` reduces to `transferWeight (midRegs P k κ) .out
     (U.image .slotIn) lam`, which acts as `retTransferSites k U.card lam` on `(I_s, (u_i)_{i ∈ U})`
     (via `U.equivFin`) and as the identity on all other coordinates (`R`, `h`, `z`, `c`, `h'`,
     the `O_i` outputs for `i ∈ U`, and all other env slots, grouped as the spectator `E_{U,W}`).
  3. On slice `(U, W)`, `midJointSectorProj P k κ a sitesOut` restricts to
     `fullSitesE W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)` `sectorProj false a univ`
     on each fiber `e : E_{U,W}`, and `∑_{t ∈ W} ‖braPair t *ᵥ _‖²` matches the squared norm of
     `Vᴴ * liftLegB ((E₀ᵀ ⊗ 1) * (1 - retTransferSites k U.card lam)) * Q_a` on that fiber
     (`((√(2^k))⁻¹)² = (√(4^k))⁻¹`).
  4. Apply `norm_first_term_tensor_sq_le` and `firstTermConst_le` (using `U.card ≤ mMax ≤ 2 * 4^k`)
     fiberwise, sum over `e`, `W`, `U`, and finish with `‖y‖² ≤ ‖x‖²`.

Private helpers go in the namespace `Indefinite.LApp.LAppFirstTermAux`.
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Earlier-return count projectors on `LowEnv` and `MidCfg` -/

section RetCount

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [DecidableEq κ]

variable (k κ) in
/-- Diagonal projector on `LowEnv P k κ` selecting environments with at most `mMax` `C`-tagged
returns in `S`. -/
def retCountLEEnv (S : Finset (Fin P.L)) (mMax : ℕ) : CMatrix (LowEnv P k κ) :=
  Matrix.diagonal fun e => if (S.filter fun i => isSlotTagC P i (e i)).card ≤ mMax then 1 else 0

variable (k κ) in
/-- `retCountLEEnv` lifted to `MidCfg P k κ`. -/
def retCountLEProj (S : Finset (Fin P.L)) (mMax : ℕ) : CMatrix (MidCfg P k κ) :=
  (1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ
    ((1 : CMatrix (LC.Ref k)) ⊗ₖ retCountLEEnv P k κ S mMax)

theorem retCountLEProj_isHermitian (S : Finset (Fin P.L)) (mMax : ℕ) :
    (retCountLEProj P k κ S mMax).IsHermitian := by
  have hE : (retCountLEEnv P k κ S mMax).IsHermitian := by
    rw [retCountLEEnv, Matrix.isHermitian_diagonal_iff]
    intro e; split_ifs <;> simp
  rw [retCountLEProj, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_one, hE.eq]

variable [Fintype κ]

theorem retCountLEProj_mul_self (S : Finset (Fin P.L)) (mMax : ℕ) :
    retCountLEProj P k κ S mMax * retCountLEProj P k κ S mMax = retCountLEProj P k κ S mMax := by
  have hE : retCountLEEnv P k κ S mMax * retCountLEEnv P k κ S mMax =
      retCountLEEnv P k κ S mMax := by
    rw [retCountLEEnv, Matrix.diagonal_mul_diagonal]
    congr 1; funext e; split_ifs <;> simp
  simp only [retCountLEProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hE]

theorem retCountLEProj_le_one (S : Finset (Fin P.L)) (mMax : ℕ) :
    retCountLEProj P k κ S mMax ≤ 1 :=
  TC.isProj_le_one (retCountLEProj_isHermitian P S mMax) (retCountLEProj_mul_self P S mMax)

theorem retCountLEProj_eq_sum_tagBlockProj (S : Finset (Fin P.L)) (mMax : ℕ) :
    retCountLEProj P k κ S mMax =
      ∑ U ∈ S.powerset.filter (fun U => U.card ≤ mMax),
        tagBlockProj (midTagProjData P k κ).tagC (midTagProjData P k κ).tagC_commute_tagC S U := by
  ext ω₁ ω₂
  rw [Matrix.sum_apply]
  have hterm : ∀ U ∈ S.powerset.filter (fun U => U.card ≤ mMax),
      tagBlockProj (midTagProjData P k κ).tagC (midTagProjData P k κ).tagC_commute_tagC S U ω₁ ω₂ =
        if ω₁ = ω₂ then if S.filter (fun i => isSlotTagC P i (ω₁.2.2 i)) = U then 1 else 0 else 0 := by
    intro U hU
    rw [tagBlockProj_tagCProjMid_eq_diag P S (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1),
      Matrix.diagonal_apply]
  rw [Finset.sum_congr rfl hterm]
  by_cases h : ω₁ = ω₂
  · subst h
    simp only [retCountLEProj, retCountLEEnv, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
      Matrix.diagonal_apply_eq, one_mul, if_true]
    set U₀ := S.filter fun i => isSlotTagC P i (ω₁.2.2 i)
    by_cases hc : U₀.card ≤ mMax
    · rw [if_pos hc, Finset.sum_eq_single U₀
        (fun U _ hU => if_neg (Ne.symm hU))
        (fun hmem => absurd (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hc⟩) hmem), if_pos rfl]
    · rw [if_neg hc]
      exact (Finset.sum_eq_zero fun U hU => if_neg fun heq =>
        hc (by rw [heq]; exact (Finset.mem_filter.mp hU).2)).symm
  · simp only [h, if_false, Finset.sum_const_zero, retCountLEProj, retCountLEEnv,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases h1 : ω₁.1 = ω₂.1
    · by_cases h2 : ω₁.2.1 = ω₂.2.1
      · have h3 : ω₁.2.2 ≠ ω₂.2.2 := fun h3 => h (Prod.ext h1 (Prod.ext h2 h3))
        simp [h1, h2, h3]
      · simp [h1, h2]
    · simp [h1]

theorem braFO_mul_liftEnv_retCountLE {s : Fin P.L} {S : Finset (Fin P.L)} (hs : s ∉ S)
    (mMax : ℕ) :
    braFO P k κ s * liftEnv P k κ (retCountLEEnv P k κ S mMax) =
      retCountLEProj P k κ S mMax * braFO P k κ s := by
  have hL : liftEnv P k κ (retCountLEEnv P k κ S mMax) =
      Matrix.diagonal fun ω : PsiCfg P k κ =>
        if (S.filter fun i => isSlotTagC P i (ω.2.2 i)).card ≤ mMax then 1 else 0 := by
    ext ω₁ ω₂
    by_cases h : ω₁ = ω₂
    · subst h; simp [liftEnv, retCountLEEnv]
    · by_cases h1 : ω₁.1 = ω₂.1
      · by_cases h2 : ω₁.2.1 = ω₂.2.1
        · have h3 : ω₁.2.2 ≠ ω₂.2.2 := fun h3 => h (Prod.ext h1 (Prod.ext h2 h3))
          simp [liftEnv, retCountLEEnv, h, h1, h2, h3]
        · simp [liftEnv, retCountLEEnv, h, h2]
      · simp [liftEnv, retCountLEEnv, h, h1]
  have hR : retCountLEProj P k κ S mMax =
      Matrix.diagonal fun ω' : MidCfg P k κ =>
        if (S.filter fun i => isSlotTagC P i (ω'.2.2 i)).card ≤ mMax then 1 else 0 := by
    ext ω₁ ω₂
    by_cases h : ω₁ = ω₂
    · subst h; simp [retCountLEProj, retCountLEEnv]
    · by_cases h1 : ω₁.1 = ω₂.1
      · by_cases h2 : ω₁.2.1 = ω₂.2.1
        · have h3 : ω₁.2.2 ≠ ω₂.2.2 := fun h3 => h (Prod.ext h1 (Prod.ext h2 h3))
          simp [retCountLEProj, retCountLEEnv, h, h3]
        · simp [retCountLEProj, retCountLEEnv, h, h2]
      · simp [retCountLEProj, retCountLEEnv, h, h1]
  rw [hL, hR]
  ext ω' ω
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : braFO P k κ s ω' ω = 0
  · simp [h]
  · simp only [braFO, Matrix.of_apply, ite_eq_right_iff, inv_eq_zero, Complex.ofReal_eq_zero,
      Real.sqrt_eq_zero', not_le, not_forall] at h
    obtain ⟨⟨_, _, _, hupd, _⟩, _⟩ := h
    have hfil : S.filter (fun i => isSlotTagC P i (ω'.2.2 i)) =
        S.filter (fun i => isSlotTagC P i (ω.2.2 i)) := by
      refine Finset.filter_congr fun i hi => ?_
      have his : i ≠ s := fun heq => hs (heq ▸ hi)
      rw [← hupd, Function.update_of_ne his]
    rw [hfil, mul_comm]

theorem retCountLEProj_commute_op1 (S : Finset (Fin P.L)) (mMax : ℕ) (a : TC.Addr P.L)
    (A : CMatrix (TC.Dat k)) :
    Commute (retCountLEProj P k κ S mMax) ((midRegs P k κ).op1 a A) := by
  rw [retCountLEProj_eq_sum_tagBlockProj]
  exact Commute.sum_left _ _ _ fun U _ =>
    (tagBlockProj_commute _ _ S U fun i _ =>
      ((midTagProjData P k κ).tagC_commute_op1 i a A).symm).symm

theorem retCountLEProj_commute_RsMid (S : Finset (Fin P.L)) (mMax : ℕ) (π : Bool) (lam : ℝ)
    (s : Fin P.L) :
    Commute (retCountLEProj P k κ S mMax) (RsMid P k κ π lam s) := by
  rw [RsMid]
  exact weightRAt_commute_of_commute _ _ (midTagProjData P k κ) .out s lam
    (fun i => by
      rw [retCountLEProj_eq_sum_tagBlockProj]
      exact Commute.sum_left _ _ _ fun U _ =>
        (tagBlockProj_commute _ _ S U fun j _ =>
          ((midTagProjData P k κ).tagC_commute_tagC i j)).symm)
    (retCountLEProj_commute_op1 P S mMax)

theorem midJointSectorProj_commute_op1_out (sitesOut : Finset (Fin P.L)) (a : ℕ)
    (A : CMatrix (TC.Dat k)) :
    Commute (midJointSectorProj P k κ a sitesOut) ((midRegs P k κ).op1 .out A) := by
  change midJointSectorProj P k κ a sitesOut * (midRegs P k κ).op1 .out A =
    (midRegs P k κ).op1 .out A * midJointSectorProj P k κ a sitesOut
  rw [midJointSectorProj, midRegs, TC.Regs.cfg_op1_out, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

end RetCount

namespace LAppFirstTermAux

private theorem isSome_slotTagLens_tagCInLens {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type}
    (i : Fin P.L) (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) :
    (o.bind (slotTagLens P (tagCInLens (k := k) (κ := κ)) i).get).isSome =
      isSlotTagC P i o := by
  cases hp : P.pattern i <;> cases o with
  | none => simp [isSlotTagC, hp]
  | some x =>
    cases x with
    | inl l => cases l <;> simp [slotTagLens, hp, TC.Lens.sum, TC.Lens.empty, tagCInLens,
        isSlotTagC, isTagCLab]
    | inr l => cases l <;> simp [slotTagLens, hp, TC.Lens.sum, TC.Lens.empty, tagCInLens,
        isSlotTagC, isTagCLab]

private theorem isSome_tagPJointLens_get {k : ℕ} {κ : Type} (l : LC.Lab1 k κ) :
    ((tagPJointLens (k := k) (κ := κ)).get l).isSome = isTagPLab l := by
  cases l <;> rfl

private theorem tagPJointLens_set_eq {k : ℕ} {κ : Type} (l : LC.Lab1 k κ)
    (w : TC.Dat k × TC.Dat k) :
    (tagPJointLens (k := k) (κ := κ)).set l w =
      if isTagPLab l then .tagP w.1 w.2 else l := by
  cases l <;> rfl

private theorem isSome_slotTagLens_tagPJointLens {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type}
    (i : Fin P.L) (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) :
    (o.bind (slotTagLens P (tagPJointLens (k := k) (κ := κ)) i).get).isSome =
      isSlotTagP P i o := by
  cases hp : P.pattern i <;> cases o with
  | none => simp only [Option.bind_none, Option.isSome_none, isSlotTagP, hp]
  | some x =>
    cases x with
    | inl l =>
      simp only [slotTagLens, hp, Bool.false_eq_true, ↓reduceIte, TC.Lens.sum, TC.Lens.empty,
        Option.bind_some, Sum.elim_inl, isSlotTagP, isSome_tagPJointLens_get, Option.isSome_none]
    | inr l =>
      simp only [slotTagLens, hp, Bool.false_eq_true, ↓reduceIte, TC.Lens.sum, TC.Lens.empty,
        Option.bind_some, Sum.elim_inr, isSlotTagP, isSome_tagPJointLens_get, Option.isSome_none]

private theorem nullProj_eq_of_isHermitian_idem {α : Type*} [Fintype α] [DecidableEq α]
    {A Q : CMatrix α} (hA : A.IsHermitian) (hQh : Q.IsHermitian) (hQp : Q * Q = Q)
    (hiff : ∀ v : α → ℂ, Q *ᵥ v = v ↔ A *ᵥ v = 0) :
    nullProj A = Q := by
  have hPQ : Q * nullProj A = nullProj A := Matrix.ext_of_mulVec_single fun i => by
    have hfix : A *ᵥ (nullProj A *ᵥ Pi.single i 1) = 0 := by
      rw [Matrix.mulVec_mulVec, mul_nullProj, Matrix.zero_mulVec]
    simpa [Matrix.mulVec_mulVec] using (hiff _).mpr hfix
  have hQP : nullProj A * Q = Q := Matrix.ext_of_mulVec_single fun i => by
    have hfix : Q *ᵥ (Q *ᵥ Pi.single i 1) = Q *ᵥ Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, hQp]
    have hA0 : A *ᵥ (Q *ᵥ Pi.single i 1) = 0 := (hiff _).mp hfix
    simpa [Matrix.mulVec_mulVec] using (nullProj_mulVec_eq_self_iff hA _).mpr hA0
  have hPQ' := congrArg Matrix.conjTranspose hPQ
  rw [Matrix.conjTranspose_mul, (nullProj_isHermitian A).eq, hQh.eq] at hPQ'
  rw [← hPQ', hQP]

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

private theorem envJointSites_lens_set_of_isSome {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (j : Fin P.L) (e : LowEnv P k κ) (w : TC.Dat k × TC.Dat k) :
    (((envJointSites P k κ).lens j).set e w) j =
      if isSlotTagP P j (e j) then some (slotLab P j (.tagP w.1 w.2)) else e j := by
  change Function.update e j
    ((slotTagLens P tagPJointLens j).option.set (e j) w) j = _
  rw [Function.update_self]
  cases hp : P.pattern j with
  | false =>
    cases he : e j with
    | none => simp only [slotTagLens, hp, TC.Lens.option, Option.map_none, isSlotTagP,
        Bool.false_eq_true, ↓reduceIte]
    | some x =>
      cases x with
      | inl l =>
        simp only [slotTagLens, hp, Bool.false_eq_true, ↓reduceIte, TC.Lens.option,
          Option.map_some, TC.Lens.sum, TC.Lens.empty, Sum.map_inl, isSlotTagP, slotLab,
          tagPJointLens_set_eq]
        cases isTagPLab l <;> simp
      | inr l =>
        simp [slotTagLens, hp, TC.Lens.option, TC.Lens.sum, TC.Lens.empty, isSlotTagP]
  | true =>
    cases he : e j with
    | none => simp only [slotTagLens, hp, TC.Lens.option, Option.map_none, isSlotTagP,
        Bool.false_eq_true, ↓reduceIte]
    | some x =>
      cases x with
      | inl l =>
        simp [slotTagLens, hp, TC.Lens.option, TC.Lens.sum, TC.Lens.empty, isSlotTagP]
      | inr l =>
        simp only [slotTagLens, hp, ↓reduceIte, TC.Lens.option, Option.map_some,
          TC.Lens.sum, TC.Lens.empty, Sum.map_inr, isSlotTagP, slotLab,
          tagPJointLens_set_eq]
        cases isTagPLab l <;> simp

private theorem envJointSites_writeOn_apply {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (T : Finset (Fin P.L)) (g : T → TC.Dat k × TC.Dat k) (e : LowEnv P k κ) (l : Fin P.L) :
    (envJointSites P k κ).writeOn T g e l =
      if hl : l ∈ T then
        if isSlotTagP P l (e l) then some (slotLab P l (.tagP (g ⟨l, hl⟩).1 (g ⟨l, hl⟩).2))
        else e l
      else e l := by
  have hfold : ∀ (L : List T) (e₀ : LowEnv P k κ), L.Nodup →
      L.foldr (fun (i : T) e' => ((envJointSites P k κ).lens i.1).set e' (g i)) e₀ l =
        if hl : ∃ i ∈ L, i.1 = l then
          if isSlotTagP P l (e₀ l) then
            some (slotLab P l (.tagP (g ⟨l, by obtain ⟨i, _, hi⟩ := hl; exact hi ▸ i.2⟩).1
              (g ⟨l, by obtain ⟨i, _, hi⟩ := hl; exact hi ▸ i.2⟩).2))
          else e₀ l
        else e₀ l := by
    intro L e₀ hnd
    induction L with
    | nil => simp
    | cons i tl ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.foldr_cons]
      by_cases hil : i.1 = l
      · subst hil
        have hnot : ¬ ∃ j ∈ tl, j.1 = i.1 := by
          rintro ⟨j, hj, hji⟩; exact hnd.1 ((Subtype.ext hji) ▸ hj)
        have htl : (tl.foldr (fun (j : T) e' => ((envJointSites P k κ).lens j.1).set e' (g j)) e₀) i.1 =
            e₀ i.1 := by rw [ih hnd.2, dif_neg hnot]
        rw [envJointSites_lens_set_of_isSome, htl, dif_pos ⟨i, List.mem_cons_self .., rfl⟩]
      · have hne : ((envJointSites P k κ).lens i.1).set
            (tl.foldr (fun (j : T) e' => ((envJointSites P k κ).lens j.1).set e' (g j)) e₀) (g i) l =
            tl.foldr (fun (j : T) e' => ((envJointSites P k κ).lens j.1).set e' (g j)) e₀ l := by
          change Function.update _ i.1 _ l = _
          exact Function.update_of_ne (Ne.symm hil) _ _
        rw [hne, ih hnd.2]
        by_cases hex : ∃ j ∈ tl, j.1 = l
        · rw [dif_pos hex, dif_pos (by obtain ⟨j, hj, hjl⟩ := hex; exact ⟨j, List.mem_cons_of_mem _ hj, hjl⟩)]
        · rw [dif_neg hex, dif_neg (by
            rintro ⟨j, hj, hjl⟩
            rcases List.mem_cons.mp hj with rfl | hj'
            · exact hil hjl
            · exact hex ⟨j, hj', hjl⟩)]
  rw [SiteFamily.writeOn, hfold T.attach.toList e (Finset.nodup_toList _)]
  by_cases hl : l ∈ T
  · rw [dif_pos hl, dif_pos ⟨⟨l, hl⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩]
  · rw [dif_neg hl, dif_neg (by rintro ⟨j, _, hjl⟩; exact hl (hjl ▸ j.2))]

private theorem envJointSites_symProjAt_support {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (T : Finset (Fin P.L)) {e₁ e₂ : LowEnv P k κ}
    (hne : (envJointSites P k κ).symProjAt false T e₁ e₂ ≠ 0) :
    (∀ l ∈ T, isSlotTagP P l (e₁ l) = true ∧ isSlotTagP P l (e₂ l) = true) ∧
      (∀ l ∉ T, e₁ l = e₂ l) ∧
      (∀ l, isSlotTagP P l (e₁ l) = isSlotTagP P l (e₂ l)) ∧
      (∀ l, isSlotTagC P l (e₁ l) = isSlotTagC P l (e₂ l)) := by
  rw [SiteFamily.symProjAt, TC.Lens.op_apply] at hne
  cases hlk : ((envJointSites P k κ).lensOn T).link e₁ e₂ with
  | none => simp [hlk] at hne
  | some p =>
    obtain ⟨hg₁, hs⟩ := (TC.Lens.link_eq_some_iff ((envJointSites P k κ).lensOn_lawful T)).mp hlk
    have hpres : ∀ l ∈ T, isSlotTagP P l (e₁ l) = true := by
      intro l hl
      simp only [SiteFamily.lensOn] at hg₁
      split_ifs at hg₁ with h
      · have := h ⟨l, hl⟩
        change ((e₁ l).bind (slotTagLens P tagPJointLens l).get).isSome = true at this
        rwa [isSome_slotTagLens_tagPJointLens] at this
    have hset : e₂ = (envJointSites P k κ).writeOn T p.2 e₁ := by
      rw [← hs]; simp only [SiteFamily.lensOn]
      rw [if_pos (fun i => by
        change ((e₁ i.1).bind (slotTagLens P tagPJointLens i.1).get).isSome = true
        rw [isSome_slotTagLens_tagPJointLens]; exact hpres i.1 i.2)]
    have hP_eq : ∀ l, isSlotTagP P l (e₁ l) = isSlotTagP P l (e₂ l) := fun l => by
      rw [hset, envJointSites_writeOn_apply]
      by_cases hl : l ∈ T
      · rw [dif_pos hl, if_pos (hpres l hl), hpres l hl]
        exact ((isSlotTagP_eq_true_iff P l _).mpr ⟨_, _, rfl⟩).symm
      · rw [dif_neg hl]
    have hC_eq : ∀ l, isSlotTagC P l (e₁ l) = isSlotTagC P l (e₂ l) := fun l => by
      rw [hset, envJointSites_writeOn_apply]
      by_cases hl : l ∈ T
      · rw [dif_pos hl, if_pos (hpres l hl)]
        have h1 : isSlotTagC P l (e₁ l) = false := by
          cases h : isSlotTagC P l (e₁ l)
          · rfl
          · exact absurd ⟨hpres l hl, h⟩ (not_isSlotTagP_and_isSlotTagC P l _)
        have h2 : isSlotTagC P l (some (slotLab (κ := κ) P l (.tagP (p.2 ⟨l, hl⟩).1 (p.2 ⟨l, hl⟩).2))) = false := by
          cases h : isSlotTagC P l (some (slotLab (κ := κ) P l (.tagP (p.2 ⟨l, hl⟩).1 (p.2 ⟨l, hl⟩).2)))
          · rfl
          · exact absurd ⟨(isSlotTagP_eq_true_iff P l _).mpr ⟨_, _, rfl⟩, h⟩
              (not_isSlotTagP_and_isSlotTagC P l _)
        rw [h1, h2]
      · rw [dif_neg hl]
    have hoff : ∀ l ∉ T, e₁ l = e₂ l := fun l hl => by
      rw [hset, envJointSites_writeOn_apply, dif_neg hl]
    exact ⟨fun l hl => ⟨hpres l hl, (hP_eq l).symm.trans (hpres l hl)⟩, hoff, hP_eq, hC_eq⟩

private theorem envJointSites_sectorProj_commute_diag {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (sitesOut : Finset (Fin P.L)) (a : ℕ) (d : LowEnv P k κ → ℂ)
    (hd : ∀ e₁ e₂ : LowEnv P k κ,
      (∀ l ∈ sitesOut, isSlotTagP P l (e₁ l) = isSlotTagP P l (e₂ l)) →
      (∀ l ∈ sitesOut, isSlotTagC P l (e₁ l) = isSlotTagC P l (e₂ l)) →
      (∀ l ∉ sitesOut, e₁ l = e₂ l) → d e₁ = d e₂) :
    Commute ((envJointSites P k κ).sectorProj false a sitesOut) (Matrix.diagonal d) := by
  have hN : (envJointSites P k κ).Nsym false (a + 1) sitesOut * Matrix.diagonal d =
      Matrix.diagonal d * (envJointSites P k κ).Nsym false (a + 1) sitesOut := by
    rw [SiteFamily.Nsym_def, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTsub : T ⊆ sitesOut := (Finset.mem_powersetCard.mp hT).1
    ext e₁ e₂
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hne : (envJointSites P k κ).symProjAt false T e₁ e₂ = 0
    · simp [hne]
    · obtain ⟨_, hoff, hP, hC⟩ := envJointSites_symProjAt_support P T hne
      have heq := hd e₁ e₂ (fun l _ => hP l) (fun l _ => hC l) (fun l hl => hoff l fun h => hl (hTsub h))
      rw [heq, mul_comm]
  rw [SiteFamily.sectorProj_def]
  exact nullProj_mul_eq_of_mul_eq
    ((envJointSites P k κ).Nsym_isHermitian false (a + 1) sitesOut)
    ((envJointSites P k κ).Nsym_isHermitian false (a + 1) sitesOut) hN

private theorem bellAt_eq_sum_single {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {a b : TC.Addr L} (hab : a ≠ b) :
    ℛ.bellAt a b = (2 ^ k : ℂ)⁻¹ •
      ∑ x : TC.Dat k, ∑ y : TC.Dat k,
        ℛ.op1 a (Matrix.single x y 1) * ℛ.op1 b (Matrix.single x y 1) := by
  have hbp : LC.bellProj (TC.Dat k) = (2 ^ k : ℂ)⁻¹ •
      ∑ x : TC.Dat k, ∑ y : TC.Dat k,
        Matrix.single x y (1 : ℂ) ⊗ₖ Matrix.single x y (1 : ℂ) := by
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    rw [LC.bellProj_apply, TC.card_dat, Nat.cast_pow, Nat.cast_ofNat, Matrix.smul_apply,
      smul_eq_mul]
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
    by_cases hx : x₁ = x₂
    · by_cases hy : y₁ = y₂
      · subst hx; subst hy
        rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single x₁
          (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha])
          (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single y₁ (fun b _ hb => by simp [hb])
            (fun h => absurd (Finset.mem_univ _) h)]
        simp
      · rw [if_neg fun h => hy h.2]
        have hz : ∑ a : TC.Dat k, ∑ b : TC.Dat k,
            (if a = x₁ ∧ b = y₁ then (1 : ℂ) else 0) * (if a = x₂ ∧ b = y₂ then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
            by_cases h1 : a = x₁ ∧ b = y₁
            · rw [if_pos h1, if_neg (fun hh => hy (h1.2.symm.trans hh.2)), mul_zero]
            · rw [if_neg h1, zero_mul]
        rw [hz, mul_zero]
    · rw [if_neg fun h => hx h.1]
      have hz : ∑ a : TC.Dat k, ∑ b : TC.Dat k,
          (if a = x₁ ∧ b = y₁ then (1 : ℂ) else 0) * (if a = x₂ ∧ b = y₂ then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          by_cases h1 : a = x₁ ∧ b = y₁
          · rw [if_pos h1, if_neg (fun hh => hx (h1.1.symm.trans hh.1)), mul_zero]
          · rw [if_neg h1, zero_mul]
      rw [hz, mul_zero]
  rw [TC.Regs.bellAt, hbp, ℛ.op2_smul, ℛ.op2_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ℛ.op2_sum]
  exact Finset.sum_congr rfl fun y _ => (ℛ.op1_mul_op1 hab _ _).symm

private theorem envJointSites_symProjAt_commute_slotIn_op {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {T : Finset (Fin P.L)} {i : Fin P.L} (hi : i ∉ T) (M : CMatrix (TC.Dat k)) :
    Commute ((envJointSites P k κ).symProjAt false T)
      ((TC.slotInLens (L := P.L) (k := k) (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) i).op M) := by
  set ℓ₁ := (envJointSites P k κ).lensOn T
  set ℓ₂ := TC.slotInLens (L := P.L) (k := k) (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) i
  have hindep : ℓ₁.Indep ℓ₂ := by
    have hset_ne : ∀ (e' : LowEnv P k κ) (w : TC.Dat k) {l : Fin P.L}, l ≠ i →
        (ℓ₂.set e' w) l = e' l := fun e' w _ hl => Function.update_of_ne hl _ _
    have hget_eq : ∀ (e : LowEnv P k κ) (w : TC.Dat k) (j : T),
        ((envJointSites P k κ).lens j.1).get (ℓ₂.set e w) =
          ((envJointSites P k κ).lens j.1).get e := fun e w j => by
      have hji : j.1 ≠ i := fun h => hi (h ▸ j.2)
      change (ℓ₂.set e w j.1).bind _ = (e j.1).bind _
      rw [hset_ne e w hji]
    have hpres_iff : ∀ (e : LowEnv P k κ) (w : TC.Dat k),
        (∀ j : T, (((envJointSites P k κ).lens j.1).get (ℓ₂.set e w)).isSome = true) ↔
          (∀ j : T, (((envJointSites P k κ).lens j.1).get e).isSome = true) := fun e w =>
      forall_congr' fun j => by rw [hget_eq e w j]
    refine ⟨fun e w => ?_, fun e g => ?_, fun e g w => ?_⟩
    · simp only [ℓ₁, SiteFamily.lensOn]
      by_cases hp : ∀ j : T, (((envJointSites P k κ).lens j.1).get e).isSome = true
      · rw [dif_pos ((hpres_iff e w).mpr hp), dif_pos hp]
        congr 1; funext j; apply Option.some.inj
        rw [Option.some_get, Option.some_get, hget_eq e w j]
      · rw [dif_neg (mt (hpres_iff e w).mp hp), dif_neg hp]
    · have heq_i : (ℓ₁.set e g) i = e i := by
        simp only [ℓ₁, SiteFamily.lensOn]
        split_ifs
        · rw [envJointSites_writeOn_apply, dif_neg hi]
        · rfl
      change (ℓ₁.set e g i).bind _ = (e i).bind _
      rw [heq_i]
    · funext l
      simp only [ℓ₁, SiteFamily.lensOn]
      by_cases hp : ∀ j : T, (((envJointSites P k κ).lens j.1).get e).isSome = true
      · rw [if_pos ((hpres_iff e w).mpr hp), if_pos hp]
        by_cases hl : l = i
        · subst hl
          rw [envJointSites_writeOn_apply, dif_neg hi]
          change Function.update e l ((e l).map _) l =
            Function.update ((envJointSites P k κ).writeOn T g e) l
              (((envJointSites P k κ).writeOn T g e l).map _) l
          rw [Function.update_self, Function.update_self, envJointSites_writeOn_apply, dif_neg hi]
        · rw [hset_ne _ w hl, envJointSites_writeOn_apply, envJointSites_writeOn_apply]
          by_cases hT : l ∈ T
          · rw [dif_pos hT, dif_pos hT, hset_ne e w hl]
          · rw [dif_neg hT, dif_neg hT, hset_ne e w hl]
      · rw [if_neg (mt (hpres_iff e w).mp hp), if_neg hp]
  exact TC.Lens.op_commute ((envJointSites P k κ).lensOn_lawful T)
    (TC.slotInLens_lawful (L := P.L) (k := k) (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) i)
    hindep _ M

private theorem midJointSectorProj_commute_op1_slotIn {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {sitesOut : Finset (Fin P.L)} {i : Fin P.L} (hi : i ∉ sitesOut) (a : ℕ)
    (M : CMatrix (TC.Dat k)) :
    Commute (midJointSectorProj P k κ a sitesOut) ((midRegs P k κ).op1 (.slotIn i) M) := by
  have hE : Commute ((envJointSites P k κ).sectorProj false a sitesOut)
      ((TC.slotInLens (L := P.L) (k := k) (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) i).op M) := by
    have hN : (envJointSites P k κ).Nsym false (a + 1) sitesOut *
        (TC.slotInLens (L := P.L) (k := k) (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) i).op M =
        (TC.slotInLens (L := P.L) (k := k) (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) i).op M *
        (envJointSites P k κ).Nsym false (a + 1) sitesOut := by
      rw [SiteFamily.Nsym_def, Matrix.sum_mul, Matrix.mul_sum]
      exact Finset.sum_congr rfl fun T hT =>
        (envJointSites_symProjAt_commute_slotIn_op P
          (fun h => hi ((Finset.mem_powersetCard.mp hT).1 h)) M).eq
    rw [SiteFamily.sectorProj_def]
    exact nullProj_mul_eq_of_mul_eq
      ((envJointSites P k κ).Nsym_isHermitian false (a + 1) sitesOut)
      ((envJointSites P k κ).Nsym_isHermitian false (a + 1) sitesOut) hN
  change midJointSectorProj P k κ a sitesOut * (midRegs P k κ).op1 (.slotIn i) M =
    (midRegs P k κ).op1 (.slotIn i) M * midJointSectorProj P k κ a sitesOut
  rw [midJointSectorProj, midRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h),
    TC.Regs.refEnv_op1_slotIn, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hE.eq]

private theorem midJointSectorProj_commute_bellAt_out_slotIn {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {sitesOut : Finset (Fin P.L)} {i : Fin P.L} (hi : i ∉ sitesOut) (a : ℕ) :
    Commute (midJointSectorProj P k κ a sitesOut)
      ((midRegs P k κ).bellAt .out (.slotIn i)) := by
  rw [bellAt_eq_sum_single (midRegs P k κ) (by intro h; cases h)]
  exact (Commute.sum_right _ _ _ fun x _ => Commute.sum_right _ _ _ fun y _ =>
    (midJointSectorProj_commute_op1_out P sitesOut a _).mul_right
      (midJointSectorProj_commute_op1_slotIn P hi a _)).smul_right _

private theorem midJointSectorProj_commute_tagC {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (sitesOut : Finset (Fin P.L)) (a : ℕ) (i : Fin P.L) :
    Commute (midJointSectorProj P k κ a sitesOut) (tagCProjMid P k κ i) := by
  set D_env : CMatrix (LowEnv P k κ) :=
    Matrix.diagonal fun e => if isSlotTagC P i (e i) then 1 else 0
  have hE : Commute ((envJointSites P k κ).sectorProj false a sitesOut) D_env :=
    envJointSites_sectorProj_commute_diag P sitesOut a _ fun e₁ e₂ _ hC hoff => by
      by_cases hi : i ∈ sitesOut
      · rw [hC i hi]
      · rw [hoff i hi]
  have hE_eq : tagCProjEnv P k κ i = (1 : CMatrix (LC.Ref k)) ⊗ₖ D_env := by
    ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
    by_cases hr : r₁ = r₂
    · subst hr
      by_cases he : e₁ = e₂
      · subst he; simp [tagCProjEnv, D_env]
      · have hne : (r₁, e₁) ≠ (r₁, e₂) := fun h => he (congrArg Prod.snd h)
        simp [tagCProjEnv, D_env, hne, he]
    · have hne : (r₁, e₁) ≠ (r₂, e₂) := fun h => hr (congrArg Prod.fst h)
      simp [tagCProjEnv, D_env, hne, hr]
  have hC_eq : tagCProjMid P k κ i =
      (1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ ((1 : CMatrix (LC.Ref k)) ⊗ₖ D_env) := by
    rw [tagCProjMid, hE_eq]
  change midJointSectorProj P k κ a sitesOut * tagCProjMid P k κ i =
    tagCProjMid P k κ i * midJointSectorProj P k κ a sitesOut
  rw [hC_eq]
  simp only [midJointSectorProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hE.eq]

private theorem midJointSectorProj_commute_tagP {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (sitesOut : Finset (Fin P.L)) (a : ℕ) (j : Fin P.L) :
    Commute (midJointSectorProj P k κ a sitesOut) (tagPProjMid P k κ j) := by
  set D_env : CMatrix (LowEnv P k κ) :=
    Matrix.diagonal fun e => if isSlotTagP P j (e j) then 1 else 0
  have hE : Commute ((envJointSites P k κ).sectorProj false a sitesOut) D_env :=
    envJointSites_sectorProj_commute_diag P sitesOut a _ fun e₁ e₂ hP _ hoff => by
      by_cases hj : j ∈ sitesOut
      · rw [hP j hj]
      · rw [hoff j hj]
  have hE_eq : tagPProjEnv P k κ j = (1 : CMatrix (LC.Ref k)) ⊗ₖ D_env := by
    ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
    by_cases hr : r₁ = r₂
    · subst hr
      by_cases he : e₁ = e₂
      · subst he; simp [tagPProjEnv, D_env]
      · have hne : (r₁, e₁) ≠ (r₁, e₂) := fun h => he (congrArg Prod.snd h)
        simp [tagPProjEnv, D_env, hne, he]
    · have hne : (r₁, e₁) ≠ (r₂, e₂) := fun h => hr (congrArg Prod.fst h)
      simp [tagPProjEnv, D_env, hne, hr]
  have hP_eq : tagPProjMid P k κ j =
      (1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ ((1 : CMatrix (LC.Ref k)) ⊗ₖ D_env) := by
    rw [tagPProjMid, hE_eq]
  change midJointSectorProj P k κ a sitesOut * tagPProjMid P k κ j =
    tagPProjMid P k κ j * midJointSectorProj P k κ a sitesOut
  rw [hP_eq]
  simp only [midJointSectorProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hE.eq]

private theorem tagBlockProjP_mul_midJointSectorProj_eq {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (sitesOut : Finset (Fin P.L)) {W : Finset (Fin P.L)} (hW : W ⊆ sitesOut) (a : ℕ) :
    tagBlockProj (midTagProjData P k κ).tagP (midTagProjData P k κ).tagP_commute_tagP sitesOut W *
        midJointSectorProj P k κ a sitesOut =
      tagBlockProj (midTagProjData P k κ).tagP (midTagProjData P k κ).tagP_commute_tagP sitesOut W *
        midJointSectorProj P k κ a W := by
  set D_env : CMatrix (LowEnv P k κ) :=
    Matrix.diagonal fun e => if sitesOut.filter (fun j => isSlotTagP P j (e j)) = W then 1 else 0
  have hD_eq : tagBlockProj (midTagProjData P k κ).tagP (midTagProjData P k κ).tagP_commute_tagP
        sitesOut W =
      (1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ ((1 : CMatrix (LC.Ref k)) ⊗ₖ D_env) := by
    rw [tagBlockProj_tagPProjMid_eq_diag P sitesOut hW]
    ext ω₁ ω₂
    by_cases h : ω₁ = ω₂
    · subst h; simp [D_env]
    · by_cases h1 : ω₁.1 = ω₂.1
      · by_cases h2 : ω₁.2.1 = ω₂.2.1
        · have h3 : ω₁.2.2 ≠ ω₂.2.2 := fun h3 => h (Prod.ext h1 (Prod.ext h2 h3))
          simp [D_env, h, h3]
        · simp [D_env, h, h2]
      · simp [D_env, h, h1]
  have hD_comm : ∀ S' ⊆ sitesOut,
      Commute D_env ((envJointSites P k κ).sectorProj false a S') := fun S' hS' =>
    (envJointSites_sectorProj_commute_diag P S' a _ fun e₁ e₂ hP _ hoff => by
      have hfil : sitesOut.filter (fun j => isSlotTagP P j (e₁ j)) =
          sitesOut.filter (fun j => isSlotTagP P j (e₂ j)) :=
        Finset.filter_congr fun j _ => by
          by_cases hj : j ∈ S'
          · rw [hP j hj]
          · rw [hoff j hj]
      rw [hfil]).symm
  have hD_Ncomm : ∀ S' ⊆ sitesOut,
      D_env * (envJointSites P k κ).Nsym false (a + 1) S' =
        (envJointSites P k κ).Nsym false (a + 1) S' * D_env := fun S' hS' => by
    rw [SiteFamily.Nsym_def, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun T hT => ?_
    ext e₁ e₂
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hne : (envJointSites P k κ).symProjAt false T e₁ e₂ = 0
    · simp [hne]
    · obtain ⟨_, hoff, hP, _⟩ := envJointSites_symProjAt_support P T hne
      have hfil : sitesOut.filter (fun j => isSlotTagP P j (e₁ j)) =
          sitesOut.filter (fun j => isSlotTagP P j (e₂ j)) :=
        Finset.filter_congr fun j _ => by
          by_cases hj : j ∈ T
          · rw [hP j]
          · rw [hoff j hj]
      rw [hfil, mul_comm]
  have hD_N : D_env * (envJointSites P k κ).Nsym false (a + 1) sitesOut =
      D_env * (envJointSites P k κ).Nsym false (a + 1) W := by
    rw [SiteFamily.Nsym_def, SiteFamily.Nsym_def, Matrix.mul_sum, Matrix.mul_sum]
    symm
    refine Finset.sum_subset (Finset.powersetCard_mono hW) fun T hT hTn => ?_
    obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have hnotW : ¬ T ⊆ W := fun hw => hTn (Finset.mem_powersetCard.mpr ⟨hw, hTcard⟩)
    obtain ⟨j₀, hj₀T, hj₀W⟩ := Finset.not_subset.mp hnotW
    ext e₁ e₂
    rw [Matrix.diagonal_mul]
    by_cases hfil : sitesOut.filter (fun j => isSlotTagP P j (e₁ j)) = W
    · rw [if_pos hfil, one_mul]
      by_contra hne
      obtain ⟨hpres, _, _, _⟩ := envJointSites_symProjAt_support P T hne
      have : j₀ ∈ W := hfil ▸ Finset.mem_filter.mpr ⟨hTsub hj₀T, (hpres j₀ hj₀T).1⟩
      exact hj₀W this
    · simp [hfil]
  set Q1 := (envJointSites P k κ).sectorProj false a sitesOut
  set Q2 := (envJointSites P k κ).sectorProj false a W
  have hQ1h := (envJointSites P k κ).sectorProj_isHermitian false a sitesOut
  have hQ2h := (envJointSites P k κ).sectorProj_isHermitian false a W
  have hN1h := (envJointSites P k κ).Nsym_isHermitian false (a + 1) sitesOut
  have hN2h := (envJointSites P k κ).Nsym_isHermitian false (a + 1) W
  have hDh : D_env.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]; intro e; split_ifs <;> simp
  have hDD : D_env * D_env = D_env := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext e; split_ifs <;> simp
  have h12 : Q2 * (D_env * Q1) = D_env * Q1 := Matrix.ext_of_mulVec_single fun i => by
    set v := (D_env * Q1) *ᵥ Pi.single i 1
    have hDv : D_env *ᵥ v = v := by
      simp only [v, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hDD]
    have hN1v : (envJointSites P k κ).Nsym false (a + 1) sitesOut *ᵥ v = 0 := by
      rw [show v = D_env *ᵥ (Q1 *ᵥ Pi.single i 1) from (Matrix.mulVec_mulVec _ _ _).symm,
        Matrix.mulVec_mulVec, ← hD_Ncomm sitesOut Finset.Subset.rfl, ← Matrix.mulVec_mulVec,
        show (envJointSites P k κ).Nsym false (a + 1) sitesOut *ᵥ (Q1 *ᵥ Pi.single i 1) = 0 by
          rw [Matrix.mulVec_mulVec, show Q1 = nullProj _ from rfl, mul_nullProj, Matrix.zero_mulVec],
        Matrix.mulVec_zero]
    have hN2v : (envJointSites P k κ).Nsym false (a + 1) W *ᵥ v = 0 := by
      rw [← hDv, Matrix.mulVec_mulVec, ← hD_Ncomm W hW, ← hD_N, hD_Ncomm sitesOut Finset.Subset.rfl,
        ← Matrix.mulVec_mulVec, hDv, hN1v]
    rw [← Matrix.mulVec_mulVec]
    exact (nullProj_mulVec_eq_self_iff hN2h v).mpr hN2v
  have h21 : Q1 * (D_env * Q2) = D_env * Q2 := Matrix.ext_of_mulVec_single fun i => by
    set v := (D_env * Q2) *ᵥ Pi.single i 1
    have hDv : D_env *ᵥ v = v := by
      simp only [v, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hDD]
    have hN2v : (envJointSites P k κ).Nsym false (a + 1) W *ᵥ v = 0 := by
      rw [show v = D_env *ᵥ (Q2 *ᵥ Pi.single i 1) from (Matrix.mulVec_mulVec _ _ _).symm,
        Matrix.mulVec_mulVec, ← hD_Ncomm W hW, ← Matrix.mulVec_mulVec,
        show (envJointSites P k κ).Nsym false (a + 1) W *ᵥ (Q2 *ᵥ Pi.single i 1) = 0 by
          rw [Matrix.mulVec_mulVec, show Q2 = nullProj _ from rfl, mul_nullProj, Matrix.zero_mulVec],
        Matrix.mulVec_zero]
    have hN1v : (envJointSites P k κ).Nsym false (a + 1) sitesOut *ᵥ v = 0 := by
      rw [← hDv, Matrix.mulVec_mulVec, ← hD_Ncomm sitesOut Finset.Subset.rfl, hD_N,
        hD_Ncomm W hW, ← Matrix.mulVec_mulVec, hDv, hN2v]
    rw [← Matrix.mulVec_mulVec]
    exact (nullProj_mulVec_eq_self_iff hN1h v).mpr hN1v
  have hE : D_env * Q1 = D_env * Q2 := by
    have h12' : Q1 * D_env * Q2 = Q1 * D_env := by
      have h := congrArg Matrix.conjTranspose h12
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ1h.eq, hQ2h.eq, hDh.eq] at h
      exact h
    calc D_env * Q1 = Q1 * D_env := (hD_comm sitesOut Finset.Subset.rfl).eq
      _ = Q1 * D_env * Q2 := h12'.symm
      _ = Q1 * (D_env * Q2) := Matrix.mul_assoc _ _ _
      _ = D_env * Q2 := h21
  rw [hD_eq, midJointSectorProj, midJointSectorProj, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one, hE]

private def sliceSpec {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (κ : Type) (U W : Finset (Fin P.L)) : Type :=
  (Fin 2 × P.Junk) × (Fin 2 × Fin 2) × (Fin U.card → TC.Dat k) ×
    ({l : Fin P.L // l ∉ U ∪ W} → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ))

private def mkEnv {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} {U W : Finset (Fin P.L)} (eU : Fin U.card ≃ ↥U)
    (retOut : Fin U.card → TC.Dat k)
    (rest : {l : Fin P.L // l ∉ U ∪ W} → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ))
    (x : ↥W → TC.Dat k × TC.Dat k) (w : TensorPower (TC.Dat k) U.card) : LowEnv P k κ :=
  fun l =>
    if hW : l ∈ W then some (slotLab P l (.tagP (x ⟨l, hW⟩).1 (x ⟨l, hW⟩).2))
    else if hU : l ∈ U then
      some (slotLab P l (.tagC (QIT.tensorPowerEquiv U.card w (eU.symm ⟨l, hU⟩))
        (retOut (eU.symm ⟨l, hU⟩))))
    else rest ⟨l, by simp [hW, hU]⟩

private def mkEnvHole {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} {U W : Finset (Fin P.L)} (eU : Fin U.card ≃ ↥U)
    (retOut : Fin U.card → TC.Dat k)
    (rest : {l : Fin P.L // l ∉ U ∪ W} → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ))
    (t : ↥W) (y : {j : ↥W // j ≠ t} → TC.Dat k × TC.Dat k)
    (w : TensorPower (TC.Dat k) U.card) : LowEnv P k κ :=
  fun l =>
    if hW : l ∈ W then
      if hlt : (⟨l, hW⟩ : ↥W) = t then none
      else some (slotLab P l (.tagP (y ⟨⟨l, hW⟩, hlt⟩).1 (y ⟨⟨l, hW⟩, hlt⟩).2))
    else if hU : l ∈ U then
      some (slotLab P l (.tagC (QIT.tensorPowerEquiv U.card w (eU.symm ⟨l, hU⟩))
        (retOut (eU.symm ⟨l, hU⟩))))
    else rest ⟨l, by simp [hW, hU]⟩

private def phiSlice {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} {U W : Finset (Fin P.L)} (eU : Fin U.card ≃ ↥U)
    (e : sliceSpec (k := k) P κ U W)
    (p : FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) U.card) : MidCfg P k κ :=
  ((p.1.1.2, e.1), ((e.2.1.1, p.1.1.1, e.2.1.2), mkEnv P eU e.2.2.1 e.2.2.2 p.1.2 p.2))

private def psiSlice {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} {U W : Finset (Fin P.L)} (eU : Fin U.card ≃ ↥U)
    (e : sliceSpec (k := k) P κ U W)
    (q : HoleIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) U.card) : RestCfg P k κ :=
  (e.1, (e.2.1, mkEnvHole P eU e.2.2.1 e.2.2.2 q.1.1 q.1.2 q.2))

private theorem phiSlice_injective {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} {U W : Finset (Fin P.L)} (hUW : Disjoint U W) (eU : Fin U.card ≃ ↥U)
    (e : sliceSpec (k := k) P κ U W) :
    Function.Injective (phiSlice (k := k) P eU e) := by
  rintro ⟨⟨⟨r₁, i₁⟩, x₁⟩, w₁⟩ ⟨⟨⟨r₂, i₂⟩, x₂⟩, w₂⟩ h
  have hi : i₁ = i₂ := congrArg (fun ω => ω.1.1) h
  have hr : r₁ = r₂ := congrArg (fun ω => ω.2.1.2.1) h
  have henv : mkEnv P eU e.2.2.1 e.2.2.2 x₁ w₁ = mkEnv P eU e.2.2.1 e.2.2.2 x₂ w₂ :=
    congrArg (fun ω => ω.2.2) h
  have hx : x₁ = x₂ := funext fun j => by
    have hj := congrFun henv j.1
    simp only [mkEnv, j.2, dif_pos] at hj
    have hlab := slotLab_injective P j.1 (Option.some.inj hj)
    injection hlab with ha hb; exact Prod.ext ha hb
  have hw : w₁ = w₂ := (QIT.tensorPowerEquiv U.card).injective (funext fun idx => by
    have hU := (eU idx).2
    have hW : (eU idx).1 ∉ W := Finset.disjoint_left.mp hUW hU
    have hj := congrFun henv (eU idx).1
    simp only [mkEnv, hW, hU, dif_pos] at hj
    rw [show eU.symm ⟨(eU idx).1, hU⟩ = idx from eU.symm_apply_apply idx] at hj
    have hlab := slotLab_injective P (eU idx).1 (Option.some.inj hj)
    injection hlab)
  subst hi hr hx hw; rfl

private theorem psiSlice_injective {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} {U W : Finset (Fin P.L)} (hUW : Disjoint U W) (eU : Fin U.card ≃ ↥U) :
    Function.Injective (fun (p : sliceSpec P κ U W ×
        (HoleIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) U.card)) =>
      psiSlice P eU p.1 p.2) := by
  rintro ⟨⟨hj₁, cr₁, ro₁, rs₁⟩, ⟨⟨t₁, y₁⟩, w₁⟩⟩ ⟨⟨hj₂, cr₂, ro₂, rs₂⟩, ⟨⟨t₂, y₂⟩, w₂⟩⟩ h
  have hhj : hj₁ = hj₂ := congrArg Prod.fst h
  have hcr : cr₁ = cr₂ := congrArg (fun ω => ω.2.1) h
  have henv : mkEnvHole P eU ro₁ rs₁ t₁ y₁ w₁ = mkEnvHole P eU ro₂ rs₂ t₂ y₂ w₂ :=
    congrArg (fun ω => ω.2.2) h
  have ht : t₁ = t₂ := by
    by_contra hne
    have h1 := congrFun henv t₁.1
    simp only [mkEnvHole, t₁.2, dif_pos, hne] at h1
    cases h1
  subst ht
  have hy : y₁ = y₂ := funext fun j => by
    have h1 := congrFun henv j.1.1
    simp only [mkEnvHole, j.1.2, dif_pos, j.2] at h1
    have hlab := slotLab_injective P j.1.1 (Option.some.inj h1)
    injection hlab with ha hb; exact Prod.ext ha hb
  have hro_w : ∀ idx : Fin U.card,
      QIT.tensorPowerEquiv U.card w₁ idx = QIT.tensorPowerEquiv U.card w₂ idx ∧
        ro₁ idx = ro₂ idx := fun idx => by
    have hU := (eU idx).2
    have hW : (eU idx).1 ∉ W := Finset.disjoint_left.mp hUW hU
    have h1 := congrFun henv (eU idx).1
    simp only [mkEnvHole, hW, hU, dif_pos] at h1
    rw [show eU.symm ⟨(eU idx).1, hU⟩ = idx from eU.symm_apply_apply idx] at h1
    have hlab := slotLab_injective P (eU idx).1 (Option.some.inj h1)
    injection hlab with ha hb; exact ⟨ha, hb⟩
  have hw : w₁ = w₂ := (QIT.tensorPowerEquiv U.card).injective (funext fun idx => (hro_w idx).1)
  have hro : ro₁ = ro₂ := funext fun idx => (hro_w idx).2
  have hrs : rs₁ = rs₂ := funext fun ⟨l, hl⟩ => by
    have hW : l ∉ W := fun hw => hl (Finset.mem_union_right U hw)
    have hU : l ∉ U := fun hu => hl (Finset.mem_union_left W hu)
    have h1 := congrFun henv l
    simpa only [mkEnvHole, hW, dif_neg, hU, dif_neg] using h1
  subst hhj hcr hro hrs hy hw; rfl

private theorem indMat_conjTranspose_mul {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {f : β → α} (hf : Function.Injective f) :
    let F : Matrix α β ℂ := Matrix.of fun a b => if a = f b then 1 else 0
    Fᴴ * F = 1 := by
  intro F; ext b₁ b₂
  rw [Matrix.mul_apply, Fintype.sum_eq_single (f b₁)
    (fun a ha => by simp [F, Matrix.conjTranspose_apply, ha])]
  by_cases h : b₁ = b₂
  · subst h; simp [F, Matrix.conjTranspose_apply]
  · simp [F, Matrix.conjTranspose_apply, h, hf.eq_iff]

private theorem indMat_conjTranspose_mulVec {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] (f : β → α) (v : α → ℂ) (b : β) :
    ((Matrix.of fun a b' => if a = f b' then (1 : ℂ) else 0)ᴴ *ᵥ v) b = v (f b) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (f b)
    (fun a ha => by simp [Matrix.conjTranspose_apply, ha])]
  simp [Matrix.conjTranspose_apply]

private theorem midRegs_bellAt_out_slotIn_phiSlice {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {U W : Finset (Fin P.L)} (hUW : Disjoint U W) (eU : Fin U.card ≃ ↥U)
    (e : sliceSpec P κ U W) (idx : Fin U.card)
    (p : FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) U.card) (ω' : MidCfg P k κ) :
    (midRegs P k κ).bellAt .out (.slotIn (eU idx).1) (phiSlice P eU e p) ω' =
      ∑ p' : FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) U.card,
        if ω' = phiSlice P eU e p' then
          liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card
            ((retRegs k U.card).bellAt .out (.slotIn idx)) p p'
        else 0 := by
  set i := (eU idx).1
  have hiU : i ∈ U := (eU idx).2
  have hiW : i ∉ W := Finset.disjoint_left.mp hUW hiU
  have hget_in : ∀ (q : FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) U.card),
      (((midRegs P k κ).lens .out).pair ((midRegs P k κ).lens (.slotIn i))).get
        (phiSlice P eU e q) =
      some (q.1.1.2, QIT.tensorPowerEquiv U.card q.2 idx) := fun q => by
    have hlab : (phiSlice P eU e q).2.2 i =
        some (slotLab P i (.tagC (QIT.tensorPowerEquiv U.card q.2 idx) (e.2.2.1 idx))) := by
      simp [phiSlice, mkEnv, hiW, hiU, i, Equiv.symm_apply_apply]
    have h1 : ((midRegs P k κ).lens (.slotIn i)).get (phiSlice P eU e q) =
        some (QIT.tensorPowerEquiv U.card q.2 idx) := by
      change ((phiSlice P eU e q).2.2 i).bind
        (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).get = _
      rw [hlab, Option.bind_some]
      cases hp : P.pattern i <;> simp [slotLab, hp, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
    have h2 : ((midRegs P k κ).lens .out).get (phiSlice P eU e q) = some q.1.1.2 := rfl
    simp [TC.Lens.pair, h1, h2]
  have hset_in : ∀ (u' : TC.Dat k × TC.Dat k),
      (((midRegs P k κ).lens .out).pair ((midRegs P k κ).lens (.slotIn i))).set
        (phiSlice P eU e p) u' =
      phiSlice P eU e
        (((p.1.1.1, u'.1), p.1.2),
          (QIT.tensorPowerEquiv U.card).symm (Function.update (QIT.tensorPowerEquiv U.card p.2) idx u'.2)) := by
    intro ⟨i', v'⟩
    have hlab : (phiSlice P eU e p).2.2 i =
        some (slotLab P i (.tagC (QIT.tensorPowerEquiv U.card p.2 idx) (e.2.2.1 idx))) := by
      simp [phiSlice, mkEnv, hiW, hiU, i, Equiv.symm_apply_apply]
    have hset_lab : (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).set
        (slotLab P i (.tagC (QIT.tensorPowerEquiv U.card p.2 idx) (e.2.2.1 idx))) v' =
        slotLab P i (.tagC v' (e.2.2.1 idx)) := by
      cases hp : P.pattern i <;> simp [slotLab, hp, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
    have h1 : ((midRegs P k κ).lens (.slotIn i)).get (phiSlice P eU e p) =
        some (QIT.tensorPowerEquiv U.card p.2 idx) := by
      change ((phiSlice P eU e p).2.2 i).bind
        (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).get = _
      rw [hlab, Option.bind_some]
      cases hp : P.pattern i <;> simp [slotLab, hp, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
    have h2 : ((midRegs P k κ).lens .out).get (phiSlice P eU e p) = some p.1.1.2 := rfl
    simp only [TC.Lens.pair, h1, h2, Option.isSome_some, and_self, if_true]
    refine Prod.ext rfl (Prod.ext rfl (funext fun l => ?_))
    change Function.update (phiSlice P eU e p).2.2 i
      (((phiSlice P eU e p).2.2 i).map fun lab =>
        (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).set lab v') l = _
    by_cases hli : l = i
    · subst hli
      rw [Function.update_self, hlab, Option.map_some, hset_lab]
      simp [phiSlice, mkEnv, hiW, hiU, i, Equiv.symm_apply_apply]
    · rw [Function.update_of_ne hli]
      simp only [phiSlice, mkEnv]
      split_ifs with hW hU
      · rfl
      · have hne_idx : eU.symm ⟨l, hU⟩ ≠ idx := fun h => hli (congrArg Subtype.val (by
          have := congrArg eU h; simpa using this))
        simp [Function.update_of_ne hne_idx]
      · rfl
  have hret_bell : ∀ (q : FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) U.card),
      (retRegs k U.card).bellAt .out (.slotIn idx) (p.1.1.2, p.2) (q.1.1.2, q.2) =
        if q.2 = (QIT.tensorPowerEquiv U.card).symm
            (Function.update (QIT.tensorPowerEquiv U.card p.2) idx
              (QIT.tensorPowerEquiv U.card q.2 idx)) then
          LC.bellProj (TC.Dat k) (p.1.1.2, QIT.tensorPowerEquiv U.card p.2 idx)
            (q.1.1.2, QIT.tensorPowerEquiv U.card q.2 idx)
        else 0 := fun q => by
    rw [TC.Regs.bellAt, TC.Regs.op2_apply, TC.Lens.link]
    have hg : ∀ (x : TC.Dat k) (w : TensorPower (TC.Dat k) U.card),
        (((retRegs k U.card).lens .out).pair ((retRegs k U.card).lens (.slotIn idx))).get (x, w) =
          some (x, QIT.tensorPowerEquiv U.card w idx) := fun _ _ => rfl
    have hs : (((retRegs k U.card).lens .out).pair ((retRegs k U.card).lens (.slotIn idx))).set
          (p.1.1.2, p.2) (q.1.1.2, QIT.tensorPowerEquiv U.card q.2 idx) =
        (q.1.1.2, (QIT.tensorPowerEquiv U.card).symm
          (Function.update (QIT.tensorPowerEquiv U.card p.2) idx
            (QIT.tensorPowerEquiv U.card q.2 idx))) := rfl
    rw [hg, hg]; dsimp only; rw [hs]
    by_cases hq : q.2 = (QIT.tensorPowerEquiv U.card).symm
        (Function.update (QIT.tensorPowerEquiv U.card p.2) idx
          (QIT.tensorPowerEquiv U.card q.2 idx))
    · have hpq : (q.1.1.2, (QIT.tensorPowerEquiv U.card).symm
          (Function.update (QIT.tensorPowerEquiv U.card p.2) idx
            (QIT.tensorPowerEquiv U.card q.2 idx))) = (q.1.1.2, q.2) :=
        congrArg (Prod.mk q.1.1.2) hq.symm
      rw [if_pos hpq, if_pos hq]; rfl
    · rw [if_neg (fun heq => hq (congrArg Prod.snd heq).symm), if_neg hq]; rfl
  by_cases hex : ∃ p' : FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) U.card,
      ω' = phiSlice P eU e p'
  · obtain ⟨p', rfl⟩ := hex
    rw [Finset.sum_eq_single p'
      (fun q _ hq => if_neg fun heq => hq (phiSlice_injective P hUW eU e heq.symm))
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    rw [TC.Regs.bellAt, TC.Regs.op2_apply, TC.Lens.link, hget_in p, hget_in p']
    dsimp only
    rw [hset_in]
    simp only [liftLegB, Matrix.of_apply, hret_bell p']
    set wupd := (QIT.tensorPowerEquiv U.card).symm
      (Function.update (QIT.tensorPowerEquiv U.card p.2) idx
        (QIT.tensorPowerEquiv U.card p'.2 idx))
    have hphi_iff : phiSlice P eU e (((p.1.1.1, p'.1.1.2), p.1.2), wupd) = phiSlice P eU e p' ↔
        (p.1.1.1 = p'.1.1.1 ∧ p.1.2 = p'.1.2) ∧ p'.2 = wupd := by
      constructor
      · intro heq
        have hp' := phiSlice_injective P hUW eU e heq
        exact ⟨⟨congrArg (fun q => q.1.1.1) hp', congrArg (fun q => q.1.2) hp'⟩,
          (congrArg Prod.snd hp').symm⟩
      · rintro ⟨⟨hr, hx⟩, hw⟩
        congr 1; exact Prod.ext (Prod.ext (Prod.ext hr rfl) hx) hw.symm
    by_cases hrx : p.1.1.1 = p'.1.1.1 ∧ p.1.2 = p'.1.2
    · rw [if_pos hrx]
      by_cases hw : p'.2 = wupd
      · rw [if_pos (hphi_iff.mpr ⟨hrx, hw⟩), if_pos hw]; rfl
      · rw [if_neg (fun heq => hw (hphi_iff.mp heq).2), if_neg hw]; rfl
    · rw [if_neg (fun heq => hrx (hphi_iff.mp heq).1), if_neg hrx]; rfl
  · rw [Finset.sum_eq_zero fun p' _ => if_neg fun heq => hex ⟨p', heq⟩]
    rw [TC.Regs.bellAt, TC.Regs.op2_apply, TC.Lens.link, hget_in p]
    cases hg : (((midRegs P k κ).lens .out).pair ((midRegs P k κ).lens (.slotIn i))).get ω' with
    | none => rfl
    | some u' =>
      dsimp only
      rw [hset_in u', if_neg (fun heq => hex ⟨_, heq.symm⟩)]; rfl

private theorem midRegs_transferWeight_intertwine {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {U W : Finset (Fin P.L)} (hUW : Disjoint U W) (eU : Fin U.card ≃ ↥U)
    (e : sliceSpec P κ U W) {lam : ℝ} (hlam : 0 ≤ lam) :
    let F : Matrix (MidCfg P k κ)
        (FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) U.card) ℂ :=
      Matrix.of fun ω' p => if ω' = phiSlice P eU e p then 1 else 0
    Fᴴ * transferWeight (midRegs P k κ) .out (U.image .slotIn) lam =
      liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card (retTransferSites k U.card lam) * Fᴴ := by
  letI : DecidableEq (TC.Dat k) := Fintype.decidablePiFintype
  intro F
  have hS : Ssum (midRegs P k κ) .out (U.image .slotIn) * F =
      F * liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card (bellSites (c := TC.Dat k) U.card) := by
    have hbell : ∀ idx : Fin U.card,
        (midRegs P k κ).bellAt .out (.slotIn (eU idx).1) * F =
          F * liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card
            ((retRegs k U.card).bellAt .out (.slotIn idx)) := by
      intro idx
      ext ω' p
      rw [Matrix.mul_apply, Matrix.mul_apply,
        Fintype.sum_eq_single (phiSlice P eU e p) (fun q hq => by simp [F, hq])]
      simp only [F, Matrix.of_apply, if_true, mul_one]
      have hsym := congrFun (congrFun ((midRegs P k κ).bellAt_isHermitian
        (a := .out) (b := .slotIn (eU idx).1) (by intro h; cases h)).eq ω') (phiSlice P eU e p)
      have hbell_rhs := midRegs_bellAt_out_slotIn_phiSlice P hUW eU e idx p ω'
      rw [Matrix.conjTranspose_apply] at hsym
      rw [← hsym, hbell_rhs, star_sum]
      refine Finset.sum_congr rfl fun p' _ => ?_
      by_cases heq : ω' = phiSlice P eU e p'
      · rw [if_pos heq, if_pos heq, one_mul]
        have hret_h := congrFun (congrFun ((retRegs k U.card).bellAt_isHermitian
          (a := .out) (b := .slotIn idx) (by intro h; cases h)).eq (p'.1.1.2, p'.2)) (p.1.1.2, p.2)
        rw [Matrix.conjTranspose_apply] at hret_h
        by_cases hrx : p.1.1.1 = p'.1.1.1 ∧ p.1.2 = p'.1.2
        · simp [liftLegB, hrx, hret_h]
        · have hrx' : ¬ (p'.1.1.1 = p.1.1.1 ∧ p'.1.2 = p.1.2) := fun h => hrx ⟨h.1.symm, h.2.symm⟩
          simp [liftLegB, hrx, hrx']
      · simp [heq]
    have hsum1 : Ssum (midRegs P k κ) .out (U.image .slotIn) =
        ∑ idx : Fin U.card, (midRegs P k κ).bellAt .out (.slotIn (eU idx).1) := by
      rw [Ssum, Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]
      rw [← Finset.sum_coe_sort U]
      exact (Fintype.sum_equiv eU _ _ fun _ => rfl).symm
    have hsum2 : bellSites (c := TC.Dat k) U.card =
        ∑ idx : Fin U.card, (retRegs k U.card).bellAt .out (.slotIn idx) := by
      rw [← retRegs_Ssum k U.card, Ssum, Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]
    rw [hsum1, hsum2, Matrix.sum_mul]
    have hlift_sum : ∀ (s : Finset (Fin U.card)) (g : Fin U.card → CMatrix (TC.Dat k × TensorPower (TC.Dat k) U.card)),
        liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card (∑ x ∈ s, g x) =
          ∑ x ∈ s, liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card (g x) := by
      intro s g; ext p q; simp only [liftLegB, Matrix.of_apply, Matrix.sum_apply]; split_ifs <;> simp
    rw [hlift_sum, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun idx _ => hbell idx
  have hA : (1 + (lam : ℂ) • Ssum (midRegs P k κ) .out (U.image .slotIn)) * F =
      F * liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card
        (1 + (lam : ℂ) • bellSites (c := TC.Dat k) U.card) := by
    have hadd : ∀ M N, liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card (M + N) =
        liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card M + liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card N :=
      fun M N => by ext p q; simp only [liftLegB, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
    have hsm : ∀ (c : ℂ) M, liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card (c • M) =
        c • liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card M :=
      fun c M => by ext p q; simp only [liftLegB, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp
    rw [hadd, hsm, liftLegB_one, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hS]
  have hAdet : IsUnit (1 + (lam : ℂ) • Ssum (midRegs P k κ) .out (U.image .slotIn)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (LC.posDef_one_add_smul (Ssum_posSemidef (midRegs P k κ) (by
        intro hmem; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem; cases hi)) hlam).isUnit
  have hBdet_raw : IsUnit (1 + (lam : ℂ) • bellSites (c := TC.Dat k) U.card).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (LC.posDef_one_add_smul (by
        rw [← retRegs_Ssum k U.card]
        exact Ssum_posSemidef (retRegs k U.card) (by simp)) hlam).isUnit
  have hBinv_eq : (liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card
        (1 + (lam : ℂ) • bellSites (c := TC.Dat k) U.card))⁻¹ =
      liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card (retResolventSites k U.card lam) :=
    Matrix.inv_eq_right_inv (by
      rw [retResolventSites, ← liftLegB_mul, Matrix.mul_nonsing_inv _ hBdet_raw, liftLegB_one])
  have hBdet : IsUnit (liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card
        (1 + (lam : ℂ) • bellSites (c := TC.Dat k) U.card)).det := by
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_iff_exists_inv.mpr ⟨liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card
        (retResolventSites k U.card lam),
        by rw [retResolventSites, ← liftLegB_mul, Matrix.mul_nonsing_inv _ hBdet_raw, liftLegB_one]⟩)
  have hK : bellResolvent (midRegs P k κ) .out (U.image .slotIn) lam * F =
      F * liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card (retResolventSites k U.card lam) := by
    rw [bellResolvent, ← hBinv_eq]
    calc (1 + (lam : ℂ) • Ssum (midRegs P k κ) .out (U.image .slotIn))⁻¹ * F
        = (1 + (lam : ℂ) • Ssum (midRegs P k κ) .out (U.image .slotIn))⁻¹ * F *
            (liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card
              (1 + (lam : ℂ) • bellSites (c := TC.Dat k) U.card) *
            (liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card
              (1 + (lam : ℂ) • bellSites (c := TC.Dat k) U.card))⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hBdet, Matrix.mul_one]
      _ = (1 + (lam : ℂ) • Ssum (midRegs P k κ) .out (U.image .slotIn))⁻¹ *
            ((1 + (lam : ℂ) • Ssum (midRegs P k κ) .out (U.image .slotIn)) * F) *
            (liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card
              (1 + (lam : ℂ) • bellSites (c := TC.Dat k) U.card))⁻¹ := by
          rw [hA]; simp only [Matrix.mul_assoc]
      _ = F * (liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card
              (1 + (lam : ℂ) • bellSites (c := TC.Dat k) U.card))⁻¹ := by
          rw [← Matrix.mul_assoc _ _ F, Matrix.nonsing_inv_mul _ hAdet, Matrix.one_mul]
  have hKF : Fᴴ * bellResolvent (midRegs P k κ) .out (U.image .slotIn) lam =
      liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card (retResolventSites k U.card lam) * Fᴴ := by
    have h1 := congrArg Matrix.conjTranspose hK
    have hKh : (bellResolvent (midRegs P k κ) .out (U.image .slotIn) lam)ᴴ =
        bellResolvent (midRegs P k κ) .out (U.image .slotIn) lam :=
      (LC.posDef_one_add_smul (Ssum_posSemidef (midRegs P k κ) (by
        intro hmem; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem; cases hi)) hlam).inv.isHermitian.eq
    have hRh : (retResolventSites k U.card lam)ᴴ = retResolventSites k U.card lam :=
      (LC.posDef_one_add_smul (by
        rw [← retRegs_Ssum k U.card]
        exact Ssum_posSemidef (retRegs k U.card) (by simp)) hlam).inv.isHermitian.eq
    simpa only [Matrix.conjTranspose_mul, hKh, liftLegB_conjTranspose, hRh] using h1
  ext p ω'
  have hKF_ent : ∀ (p' : FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) U.card)
      (ω'' : MidCfg P k κ),
      bellResolvent (midRegs P k κ) .out (U.image .slotIn) lam (phiSlice P eU e p') ω'' =
        ∑ q, if ω'' = phiSlice P eU e q then
          liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card (retResolventSites k U.card lam) p' q
        else 0 := fun p' ω'' => by
    have h1 := congrFun (congrFun hKF p') ω''
    rw [Matrix.mul_apply, Fintype.sum_eq_single (phiSlice P eU e p')
      (fun q hq => by simp [F, Matrix.conjTranspose_apply, hq])] at h1
    simp only [F, Matrix.conjTranspose_apply, Matrix.of_apply, if_true, star_one, one_mul,
      Matrix.mul_apply] at h1
    exact h1.trans (Finset.sum_congr rfl fun q _ => by
      by_cases heq : ω'' = phiSlice P eU e q <;> simp [heq])
  rw [Matrix.mul_apply, Fintype.sum_eq_single (phiSlice P eU e p)
    (fun q hq => by simp [F, Matrix.conjTranspose_apply, hq])]
  simp only [F, Matrix.conjTranspose_apply, Matrix.of_apply, if_true, star_one, one_mul,
    transferWeight, Matrix.mul_apply]
  rw [(midRegs P k κ).ptAt_apply_of_get (u := p.1.1.2) (u' := ω'.1.1) rfl rfl]
  have hset_p : ((midRegs P k κ).lens .out).set (phiSlice P eU e p) ω'.1.1 =
      phiSlice P eU e (((p.1.1.1, ω'.1.1), p.1.2), p.2) := rfl
  rw [hset_p, hKF_ent]
  have hset_ω' : ∀ q : FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) U.card,
      (((midRegs P k κ).lens .out).set ω' p.1.1.2 = phiSlice P eU e q) ↔
        q.1.1.2 = p.1.1.2 ∧ ω' = phiSlice P eU e (((q.1.1.1, ω'.1.1), q.1.2), q.2) := fun q => by
    constructor
    · intro h
      rcases ω' with ⟨⟨wi, wj⟩, ws⟩
      change ((p.1.1.2, wj), ws) = phiSlice P eU e q at h
      have h1 : q.1.1.2 = p.1.1.2 := (congrArg (fun ω => ω.1.1) h).symm
      have h2 : wj = (phiSlice P eU e q).1.2 := congrArg (fun ω => ω.1.2) h
      have h3 : ws = (phiSlice P eU e q).2 := congrArg Prod.snd h
      exact ⟨h1, Prod.ext (Prod.ext rfl h2) h3⟩
    · rintro ⟨hq, h⟩
      rcases q with ⟨⟨⟨qr, qi⟩, qx⟩, qw⟩
      dsimp only at hq h ⊢
      subst hq; rw [h]; rfl
  by_cases hex : ∃ q, ω' = phiSlice P eU e q
  · obtain ⟨q₀, rfl⟩ := hex
    have hq₀ : ∀ q : FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) U.card,
        (phiSlice P eU e q₀ = phiSlice P eU e q) ↔ q₀ = q :=
      fun q => ⟨fun h => phiSlice_injective P hUW eU e h, fun h => by rw [h]⟩
    rw [Finset.sum_eq_single (((q₀.1.1.1, p.1.1.2), q₀.1.2), q₀.2)
      (fun q _ hq => if_neg fun heq => by
        obtain ⟨hqi, heq'⟩ := (hset_ω' q).mp heq
        have hqeq := phiSlice_injective P hUW eU e heq'
        apply hq
        rcases q with ⟨⟨⟨qr, qi⟩, qx⟩, qw⟩
        rcases q₀ with ⟨⟨⟨q0r, q0i⟩, q0x⟩, q0w⟩
        simp only [Prod.mk.injEq] at hqeq ⊢
        exact ⟨⟨⟨hqeq.1.1.1.symm, hqi⟩, hqeq.1.2.symm⟩, hqeq.2.symm⟩)
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [if_pos ((hset_ω' (((q₀.1.1.1, p.1.1.2), q₀.1.2), q₀.2)).mpr ⟨rfl, rfl⟩)]
    symm
    rw [Finset.sum_eq_single q₀
      (fun q _ hq => by
        show liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card (retTransferSites k U.card lam) p q *
          Fᴴ q (phiSlice P eU e q₀) = 0
        simp only [F, Matrix.conjTranspose_apply, Matrix.of_apply,
          if_neg (fun h => hq ((hq₀ q).mp h).symm), star_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    have hF1 : star (if phiSlice P eU e q₀ = phiSlice P eU e q₀ then (1 : ℂ) else 0) = 1 := by simp
    rw [hF1, mul_one]
    simp only [liftLegB, Matrix.of_apply, retTransferSites, QIT.partialTransposeA_apply]
    by_cases hrx : p.1.1.1 = q₀.1.1.1 ∧ p.1.2 = q₀.1.2 <;> simp [hrx, phiSlice]
  · rw [Finset.sum_eq_zero fun q _ =>
      if_neg fun heq => hex ⟨_, ((hset_ω' q).mp heq).2⟩]
    symm
    exact Finset.sum_eq_zero fun q _ => by
      show liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card (retTransferSites k U.card lam) p q *
        Fᴴ q ω' = 0
      simp only [F, Matrix.conjTranspose_apply, Matrix.of_apply,
        if_neg (fun h => hex ⟨q, h⟩), star_zero, mul_zero]

private theorem midJointSectorProj_intertwine {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {U W : Finset (Fin P.L)} (hUW : Disjoint U W) (eU : Fin U.card ≃ ↥U)
    (e : sliceSpec P κ U W) (a : ℕ) :
    letI : DecidableEq (TC.Dat k) := Fintype.decidablePiFintype
    let F : Matrix (MidCfg P k κ)
        (FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) U.card) ℂ :=
      Matrix.of fun ω' p => if ω' = phiSlice P eU e p then 1 else 0
    Fᴴ * midJointSectorProj P k κ a W =
      (fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).sectorProj
        false a Finset.univ * Fᴴ := by
  letI : DecidableEq (TC.Dat k) := Fintype.decidablePiFintype
  intro F
  have hsym : ∀ T : Finset ↥W,
      ((1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ
        ((1 : CMatrix (LC.Ref k)) ⊗ₖ (envJointSites P k κ).symProjAt false (T.image Subtype.val))) * F =
      F * (fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).symProjAt false T := by
    intro T
    have hfull_get : ∀ (q : FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) U.card),
        ((fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).lensOn T).get q =
          some (fun j : T => q.1.2 j.1) := fun q => by
      have htr : ∀ i : T,
          (((fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).lens i.1).get q).isSome = true :=
        fun _ => rfl
      change (if h : ∀ i : T,
          (((fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).lens i.1).get q).isSome = true
        then some _ else none) = _
      rw [dif_pos htr]; rfl
    have hfull_set : ∀ (q : FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) U.card)
        (g : T → TC.Dat k × TC.Dat k),
        ((fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).lensOn T).set q g =
          ((q.1.1, fun j : ↥W => if hj : j ∈ T then g ⟨j, hj⟩ else q.1.2 j), q.2) := fun q g => by
      have hfold : ∀ (L : List T) (x : ↥W → TC.Dat k × TC.Dat k), L.Nodup →
          L.foldr (fun (i : T) q' =>
            ((fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).lens i.1).set q' (g i))
            ((q.1.1, x), q.2) =
            ((q.1.1, fun j : ↥W =>
              if hj : ∃ i ∈ L, i.1 = j then g ⟨j, by obtain ⟨i, _, hi⟩ := hj; exact hi ▸ i.2⟩
              else x j), q.2) := by
        intro L x hnd
        induction L with
        | nil => simp
        | cons i tl ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.foldr_cons, ih hnd.2]
          refine Prod.ext (Prod.ext rfl (funext fun j => ?_)) rfl
          by_cases hji : j = i.1
          · subst hji
            dsimp only
            change Function.update (fun j' : ↥W =>
              if hj : ∃ i' ∈ tl, i'.1 = j' then g ⟨j', by obtain ⟨i', _, hi⟩ := hj; exact hi ▸ i'.2⟩
              else x j') i.1 (g i) i.1 = _
            rw [Function.update_self, dif_pos ⟨i, List.mem_cons_self .., rfl⟩]
          · dsimp only
            change Function.update (fun j' : ↥W =>
              if hj : ∃ i' ∈ tl, i'.1 = j' then g ⟨j', by obtain ⟨i', _, hi⟩ := hj; exact hi ▸ i'.2⟩
              else x j') i.1 (g i) j = _
            rw [Function.update_of_ne hji]
            by_cases hex : ∃ i' ∈ tl, i'.1 = j
            · rw [dif_pos hex, dif_pos (by obtain ⟨i', hi', h⟩ := hex; exact ⟨i', List.mem_cons_of_mem _ hi', h⟩)]
            · rw [dif_neg hex, dif_neg (by
                rintro ⟨i', hi', h⟩
                rcases List.mem_cons.mp hi' with rfl | hi''
                · exact hji h.symm
                · exact hex ⟨i', hi'', h⟩)]
      have htr : ∀ i : T,
          (((fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).lens i.1).get q).isSome = true :=
        fun _ => rfl
      change (if ∀ i : T,
          (((fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).lens i.1).get q).isSome = true
        then (fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).writeOn T g q else q) = _
      rw [if_pos htr, SiteFamily.writeOn,
        hfold T.attach.toList q.1.2 (Finset.nodup_toList _)]
      refine Prod.ext (Prod.ext rfl (funext fun j => ?_)) rfl
      dsimp only
      by_cases hj : j ∈ T
      · rw [dif_pos hj, dif_pos ⟨⟨j, hj⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩]
      · rw [dif_neg hj, dif_neg (by rintro ⟨i, _, hi⟩; exact hj (hi ▸ i.2))]
    have henv_get : ∀ (q : FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) U.card),
        ((envJointSites P k κ).lensOn (T.image Subtype.val)).get (phiSlice P eU e q).2.2 =
          some (fun l : ↥(T.image Subtype.val) => q.1.2 ⟨l.1, by
            obtain ⟨j, _, hjl⟩ := Finset.mem_image.mp l.2; exact hjl ▸ j.2⟩) := fun q => by
      have hpres : ∀ l : ↥(T.image Subtype.val),
          (((envJointSites P k κ).lens l.1).get (phiSlice P eU e q).2.2).isSome = true := fun l => by
        obtain ⟨j, _, hjl⟩ := Finset.mem_image.mp l.2
        change (((phiSlice P eU e q).2.2 l.1).bind (slotTagLens P tagPJointLens l.1).get).isSome = true
        rw [isSome_slotTagLens_tagPJointLens]
        have hlW : l.1 ∈ W := hjl ▸ j.2
        simp [phiSlice, mkEnv, hlW, (isSlotTagP_eq_true_iff P l.1 _).mpr ⟨_, _, rfl⟩]
      simp only [SiteFamily.lensOn, dif_pos hpres]
      congr 1; funext l
      obtain ⟨j, _, hjl⟩ := Finset.mem_image.mp l.2
      have hlW : l.1 ∈ W := hjl ▸ j.2
      apply Option.some.inj; rw [Option.some_get]
      change ((phiSlice P eU e q).2.2 l.1).bind (slotTagLens P tagPJointLens l.1).get = _
      simp only [phiSlice, mkEnv, hlW, dif_pos, Option.bind_some]
      cases hp : P.pattern l.1 <;>
        simp [slotTagLens, hp, TC.Lens.sum, TC.Lens.empty, tagPJointLens, TC.Lens.pair,
          tagPInLens, tagPOutLens, slotLab]
    have henv_set : ∀ (q : FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) U.card)
        (g : ↥(T.image Subtype.val) → TC.Dat k × TC.Dat k),
        ((envJointSites P k κ).lensOn (T.image Subtype.val)).set (phiSlice P eU e q).2.2 g =
          (phiSlice P eU e ((q.1.1, fun j : ↥W =>
            if hj : j ∈ T then g ⟨j.1, Finset.mem_image_of_mem _ hj⟩ else q.1.2 j), q.2)).2.2 := by
      intro q g
      have hpres : ∀ l : ↥(T.image Subtype.val),
          (((envJointSites P k κ).lens l.1).get (phiSlice P eU e q).2.2).isSome = true := fun l => by
        obtain ⟨j, _, hjl⟩ := Finset.mem_image.mp l.2
        change (((phiSlice P eU e q).2.2 l.1).bind (slotTagLens P tagPJointLens l.1).get).isSome = true
        rw [isSome_slotTagLens_tagPJointLens]
        have hlW : l.1 ∈ W := hjl ▸ j.2
        simp [phiSlice, mkEnv, hlW, (isSlotTagP_eq_true_iff P l.1 _).mpr ⟨_, _, rfl⟩]
      simp only [SiteFamily.lensOn, if_pos hpres]
      funext l; rw [envJointSites_writeOn_apply]
      by_cases hlT : l ∈ T.image Subtype.val
      · obtain ⟨j, hjT, rfl⟩ := Finset.mem_image.mp hlT
        have hP : isSlotTagP P j.1 ((phiSlice P eU e q).2.2 j.1) = true := by
          simp [phiSlice, mkEnv, j.2, (isSlotTagP_eq_true_iff P j.1 _).mpr ⟨_, _, rfl⟩]
        rw [dif_pos hlT, if_pos hP]
        simp only [phiSlice, mkEnv, j.2, hjT, dif_pos]
      · rw [dif_neg hlT]
        dsimp only [phiSlice, mkEnv]
        by_cases hlW : l ∈ W
        · have hnot : (⟨l, hlW⟩ : ↥W) ∉ T := fun h => hlT (Finset.mem_image_of_mem _ h)
          rw [dif_pos hlW, dif_pos hlW, dif_neg hnot]
        · rw [dif_neg hlW, dif_neg hlW]
    let hequiv : ↥(T.image Subtype.val) ≃ ↥T :=
      { toFun := fun l => ⟨⟨l.1, by obtain ⟨j, _, hj⟩ := Finset.mem_image.mp l.2; exact hj ▸ j.2⟩,
          by
            obtain ⟨j, hj, hjl⟩ := Finset.mem_image.mp l.2
            have heqj : (⟨l.1, hjl ▸ j.2⟩ : ↥W) = j := Subtype.ext hjl.symm
            rwa [heqj]⟩
        invFun := fun j => ⟨j.1.1, Finset.mem_image_of_mem _ j.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    ext ω' p
    rw [Matrix.mul_apply, Matrix.mul_apply,
      Fintype.sum_eq_single (phiSlice P eU e p) (fun q hq => by simp [F, hq])]
    simp only [F, Matrix.of_apply, if_true, mul_one]
    have hsym_eq : ∀ (q : FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) U.card),
        (envJointSites P k κ).symProjAt false (T.image Subtype.val)
            (phiSlice P eU e q).2.2 (phiSlice P eU e p).2.2 =
          (fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).symProjAt false T q p ∨
            ¬ (q.1.1 = p.1.1 ∧ q.2 = p.2) := by
      intro q
      by_cases hcp : q.1.1 = p.1.1 ∧ q.2 = p.2
      · left
        have hlink1 : ((envJointSites P k κ).lensOn (T.image Subtype.val)).link
            (phiSlice P eU e q).2.2 (phiSlice P eU e p).2.2 =
          if ∀ j : ↥W, j ∉ T → q.1.2 j = p.1.2 j then
            some (fun l => q.1.2 (hequiv l).1, fun l => p.1.2 (hequiv l).1) else none := by
          rw [TC.Lens.link, henv_get q, henv_get p]; dsimp only; rw [henv_set q]
          refine if_congr ?_ (congrArg some (Prod.ext ?_ ?_)) rfl
          · constructor
            · intro h j hj
              have h1 := congrFun h j.1
              simp only [phiSlice, mkEnv, j.2, dif_pos] at h1
              have hlab := slotLab_injective P j.1 (Option.some.inj h1)
              injection hlab with ha hb
              rw [dif_neg hj] at ha hb
              exact Prod.ext ha hb
            · intro h; funext l; simp only [phiSlice, mkEnv]
              by_cases hlW : l ∈ W
              · rw [dif_pos hlW, dif_pos hlW]
                by_cases hlT : (⟨l, hlW⟩ : ↥W) ∈ T
                · rw [dif_pos hlT]
                · rw [dif_neg hlT, h ⟨l, hlW⟩ hlT]
              · rw [dif_neg hlW, dif_neg hlW]
                by_cases hlU : l ∈ U
                · rw [dif_pos hlU, dif_pos hlU, hcp.2]
                · rw [dif_neg hlU, dif_neg hlU]
          · funext l; simp [hequiv]
          · funext l; simp [hequiv]
        have hlink2 : ((fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).lensOn T).link q p =
          if ∀ j : ↥W, j ∉ T → q.1.2 j = p.1.2 j then
            some (fun j => q.1.2 j.1, fun j => p.1.2 j.1) else none := by
          rw [TC.Lens.link, hfull_get q, hfull_get p]; dsimp only; rw [hfull_set q]
          refine if_congr ?_ rfl rfl
          constructor
          · intro h j hj
            have := congrFun (congrArg (fun r => r.1.2) h) j
            simpa [hj] using this
          · intro h; refine Prod.ext (Prod.ext hcp.1 (funext fun j => ?_)) hcp.2
            by_cases hj : j ∈ T
            · simp [hj]
            · simp [hj, h j hj]
        rw [SiteFamily.symProjAt, TC.Lens.op_apply, SiteFamily.symProjAt, TC.Lens.op_apply, hlink1, hlink2]
        by_cases hoff : ∀ j : ↥W, j ∉ T → q.1.2 j = p.1.2 j
        · rw [if_pos hoff, if_pos hoff, Option.elim_some, Option.elim_some]
          exact by
            simp only [SiteFamily.symMat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
              SiteFamily.wordMat_apply, SiteFamily.twist, Bool.false_eq_true, ↓reduceIte,
              one_smul]
            rw [Fintype.card_congr hequiv]
            congr 1
            refine Fintype.sum_equiv (Equiv.permCongr hequiv) _ _ fun σ => ?_
            refine if_congr ⟨fun h => funext fun j => ?_, fun h => funext fun l => ?_⟩ rfl rfl
            · have := congrFun h (hequiv.symm j)
              simpa [Equiv.permCongr_apply] using this
            · have := congrFun h (hequiv l)
              simpa [Equiv.permCongr_apply] using this
        · rw [if_neg hoff, if_neg hoff]; rfl
      · exact Or.inr hcp
    by_cases hex : ∃ q, ω' = phiSlice P eU e q
    · obtain ⟨q₀, rfl⟩ := hex
      rw [Finset.sum_eq_single q₀
        (fun q _ hq => by
          have hne : phiSlice P eU e q₀ ≠ phiSlice P eU e q :=
            fun h => hq (phiSlice_injective P hUW eU e h.symm)
          show F (phiSlice P eU e q₀) q *
            (fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).symProjAt false T q p = 0
          dsimp only [F, Matrix.of_apply]
          rw [if_neg hne, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [if_true, one_mul, Matrix.kroneckerMap_apply, Matrix.one_apply, phiSlice]
      by_cases h1 : q₀.1.1.2 = p.1.1.2
      · by_cases h2 : q₀.1.1.1 = p.1.1.1
        · have h12 : q₀.1.1 = p.1.1 := Prod.ext h2 h1
          by_cases hw : q₀.2 = p.2
          · have hsym' := (hsym_eq q₀).resolve_right (not_not.mpr ⟨h12, hw⟩)
            simp only [h1, h2, if_true, one_mul]
            exact hsym'
          · have h0_L : (envJointSites P k κ).symProjAt false (T.image Subtype.val)
                (phiSlice P eU e q₀).2.2 (phiSlice P eU e p).2.2 = 0 := by
              by_contra hne
              obtain ⟨_, hoff, _, _⟩ := envJointSites_symProjAt_support P (T.image Subtype.val) hne
              apply hw
              refine (QIT.tensorPowerEquiv U.card).injective (funext fun idx => ?_)
              have hU' := (eU idx).2
              have hW' : (eU idx).1 ∉ W := Finset.disjoint_left.mp hUW hU'
              have hnot : (eU idx).1 ∉ T.image Subtype.val := fun h => by
                obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; exact hW' (hj ▸ j.2)
              have heq := hoff (eU idx).1 hnot
              simp only [phiSlice, mkEnv, hW', hU', dif_pos] at heq
              rw [show eU.symm ⟨(eU idx).1, hU'⟩ = idx from eU.symm_apply_apply idx] at heq
              have hlab := slotLab_injective P (eU idx).1 (Option.some.inj heq)
              injection hlab
            have h0_R : (fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).symProjAt
                false T q₀ p = 0 := by
              rw [SiteFamily.symProjAt, TC.Lens.op_apply]
              cases hlk : ((fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).lensOn T).link q₀ p with
              | none => rfl
              | some r =>
                have hs := ((TC.Lens.link_eq_some_iff
                  ((fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).lensOn_lawful T)).mp hlk).2
                rw [hfull_set] at hs
                exact absurd (congrArg Prod.snd hs) hw
            simp only [h1, h2, if_true, one_mul, h0_R]
            exact h0_L
        · have h0_R : (fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).symProjAt
              false T q₀ p = 0 := by
            rw [SiteFamily.symProjAt, TC.Lens.op_apply]
            cases hlk : ((fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).lensOn T).link q₀ p with
            | none => rfl
            | some r =>
              have hs := ((TC.Lens.link_eq_some_iff
                ((fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).lensOn_lawful T)).mp hlk).2
              rw [hfull_set] at hs
              exact absurd (congrArg (fun x => x.1.1.1) hs) h2
          have h1' : (q₀.1.1.2, e.1) = (p.1.1.2, e.1) := Prod.ext h1 rfl
          rw [if_pos h1', one_mul,
            if_neg (fun heq => h2 (congrArg (fun x => x.2.1) heq)), zero_mul, h0_R]
      · have h0_R : (fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).symProjAt
            false T q₀ p = 0 := by
          rw [SiteFamily.symProjAt, TC.Lens.op_apply]
          cases hlk : ((fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).lensOn T).link q₀ p with
          | none => rfl
          | some r =>
            have hs := ((TC.Lens.link_eq_some_iff
              ((fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).lensOn_lawful T)).mp hlk).2
            rw [hfull_set] at hs
            exact absurd (congrArg (fun x => x.1.1.2) hs) h1
        rw [if_neg (fun heq => h1 (congrArg Prod.fst heq)), zero_mul, h0_R]
    · rw [Finset.sum_eq_zero fun q _ => by
        have hne : ω' ≠ phiSlice P eU e q := fun h => hex ⟨q, h⟩
        show F ω' q *
          (fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).symProjAt false T q p = 0
        dsimp only [F, Matrix.of_apply]
        rw [if_neg hne, zero_mul]]
      have h0 : ((1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ
          ((1 : CMatrix (LC.Ref k)) ⊗ₖ (envJointSites P k κ).symProjAt false (T.image Subtype.val)))
          ω' (phiSlice P eU e p) = 0 := by
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
        by_cases h1 : ω'.1 = (phiSlice P eU e p).1
        · by_cases h2 : ω'.2.1 = (phiSlice P eU e p).2.1
          · rw [if_pos h1, if_pos h2, one_mul, one_mul]
            by_contra hne
            obtain ⟨_, hoff, _, _⟩ := envJointSites_symProjAt_support P (T.image Subtype.val) hne
            have hP_ex : ∀ j : ↥W, ∃ r i : TC.Dat k, ω'.2.2 j.1 = some (slotLab P j.1 (.tagP r i)) :=
              fun j => by
                by_cases hj : j ∈ T
                · obtain ⟨hpres, _⟩ := envJointSites_symProjAt_support P (T.image Subtype.val) hne
                  exact (isSlotTagP_eq_true_iff P j.1 _).mp
                    (hpres j.1 (Finset.mem_image_of_mem _ hj)).1
                · have hnot : j.1 ∉ T.image Subtype.val := fun h => by
                    obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp h
                    exact hj ((Subtype.ext heq) ▸ hj')
                  rw [hoff j.1 hnot]
                  exact ⟨(p.1.2 j).1, (p.1.2 j).2, by simp [phiSlice, mkEnv, j.2]⟩
            let x' : ↥W → TC.Dat k × TC.Dat k := fun j =>
              ((hP_ex j).choose, (hP_ex j).choose_spec.choose)
            refine hex ⟨((p.1.1, x'), p.2), ?_⟩
            refine Prod.ext h1 (Prod.ext h2 (funext fun l => ?_))
            by_cases hlW : l ∈ W
            · simp only [phiSlice, mkEnv, hlW, dif_pos, x']
              exact (hP_ex ⟨l, hlW⟩).choose_spec.choose_spec
            · have hnot : l ∉ T.image Subtype.val := fun h => by
                obtain ⟨j', _, heq⟩ := Finset.mem_image.mp h; exact hlW (heq ▸ j'.2)
              rw [hoff l hnot]
              simp [phiSlice, mkEnv, hlW]
          · simp [h1, h2]
        · simp [h1]
      exact h0
  have hN : ((1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ
        ((1 : CMatrix (LC.Ref k)) ⊗ₖ (envJointSites P k κ).Nsym false (a + 1) W)) * F =
      F * (fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).Nsym false (a + 1) Finset.univ := by
    rw [SiteFamily.Nsym_def, SiteFamily.Nsym_def]
    have hk : ∀ (S' : Finset (Finset (Fin P.L))) (f : Finset (Fin P.L) → CMatrix (LowEnv P k κ)),
        (1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ ((1 : CMatrix (LC.Ref k)) ⊗ₖ ∑ x ∈ S', f x) =
          ∑ x ∈ S', (1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ ((1 : CMatrix (LC.Ref k)) ⊗ₖ f x) := by
      intro S' f; ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
      simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [hk, Matrix.sum_mul, Matrix.mul_sum]
    symm
    refine Finset.sum_bij (fun T _ => T.image Subtype.val) ?_ ?_ ?_ ?_
    · intro T hT
      obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hT
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro l hl; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl; exact j.2
      · rw [Finset.card_image_of_injective _ Subtype.val_injective, hcard]
    · intro T₁ _ T₂ _ h
      ext j; simp only [Finset.ext_iff, Finset.mem_image] at h
      simpa [Subtype.val_injective.eq_iff] using h j.1
    · intro T' hT'
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT'
      refine ⟨Finset.univ.filter (fun j : ↥W => j.1 ∈ T'),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · have hbij : (Finset.univ.filter (fun j : ↥W => j.1 ∈ T')).image Subtype.val = T' := by
          ext l; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨j, hj, hjl⟩ => hjl ▸ hj, fun hl => ⟨⟨l, hsub hl⟩, hl, rfl⟩⟩
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, hbij, hcard]
      · ext l; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj, hjl⟩ => hjl ▸ hj, fun hl => ⟨⟨l, hsub hl⟩, hl, rfl⟩⟩
    · intro T _
      exact (hsym T).symm
  have hQ : midJointSectorProj P k κ a W * F =
      F * (fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).sectorProj
        false a Finset.univ := by
    have h1 : midJointSectorProj P k κ a W =
        nullProj ((1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ
          ((1 : CMatrix (LC.Ref k)) ⊗ₖ (envJointSites P k κ).Nsym false (a + 1) W)) := by
      have hnull1 : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
          {A : CMatrix β}, A.IsHermitian →
          nullProj ((1 : CMatrix α) ⊗ₖ A) = (1 : CMatrix α) ⊗ₖ nullProj A := by
        intro α β _ _ _ _ A hA
        have hslice : ∀ (M : CMatrix β) (v : α × β → ℂ) x y,
            (((1 : CMatrix α) ⊗ₖ M) *ᵥ v) (x, y) = (M *ᵥ fun y' => v (x, y')) y := by
          intro M v x y; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single x]
          · simp [Matrix.kroneckerMap_apply, Matrix.mulVec, dotProduct]
          · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by
              simp [Matrix.kroneckerMap_apply, hx'.symm]
          · intro h; exact absurd (Finset.mem_univ x) h
        refine nullProj_eq_of_isHermitian_idem
          (by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hA.eq])
          (by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
                (nullProj_isHermitian A).eq])
          (by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, nullProj_mul_self])
          fun v => ⟨fun hv => funext fun ⟨x, y⟩ => by
              have hx : nullProj A *ᵥ (fun y' => v (x, y')) = fun y' => v (x, y') := funext fun y' => by
                simpa [hslice] using congrFun hv (x, y')
              rw [hslice, (nullProj_mulVec_eq_self_iff hA _).mp hx]; rfl,
            fun hv => funext fun ⟨x, y⟩ => by
              have hx : A *ᵥ (fun y' => v (x, y')) = 0 := funext fun y' => by
                simpa [hslice] using congrFun hv (x, y')
              rw [hslice, (nullProj_mulVec_eq_self_iff hA _).mpr hx]⟩
      have hNh := (envJointSites P k κ).Nsym_isHermitian false (a + 1) W
      rw [midJointSectorProj, SiteFamily.sectorProj_def, ← hnull1 hNh,
        ← hnull1 (by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hNh.eq])]
    rw [h1, SiteFamily.sectorProj_def]
    exact nullProj_mul_eq_of_mul_eq
      (by
        have hNh := (envJointSites P k κ).Nsym_isHermitian false (a + 1) W
        rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, Matrix.conjTranspose_one, hNh.eq])
      ((fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).Nsym_isHermitian false (a + 1) Finset.univ)
      hN
  have hadj := congrArg Matrix.conjTranspose hQ
  have hQ1h : (midJointSectorProj P k κ a W)ᴴ = midJointSectorProj P k κ a W := by
    rw [midJointSectorProj, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_one,
      ((envJointSites P k κ).sectorProj_isHermitian false a W).eq]
  have hQ2h := ((fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).sectorProj_isHermitian
    false a Finset.univ).eq
  simpa only [Matrix.conjTranspose_mul, hQ1h, hQ2h] using hadj

end LAppFirstTermAux

section RetCount

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [DecidableEq κ]

theorem one_sub_retCountLEEnv_eq_diag (S : Finset (Fin P.L)) (mMax : ℕ) :
    (1 : CMatrix (LowEnv P k κ)) - retCountLEEnv P k κ S mMax =
      Matrix.diagonal fun e =>
        if mMax < presentCount (fun i => slotTagLens P (tagCInLens (k := k) (κ := κ)) i) S e then
          1
        else 0 := by
  ext e₁ e₂
  by_cases h : e₁ = e₂
  · subst h
    have hcnt : presentCount (fun i => slotTagLens P (tagCInLens (k := k) (κ := κ)) i) S e₁ =
        (S.filter fun i => isSlotTagC P i (e₁ i)).card := by
      simp only [presentCount, LAppFirstTermAux.isSome_slotTagLens_tagCInLens]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, retCountLEEnv, Matrix.diagonal_apply_eq, hcnt]
    by_cases hc : (S.filter fun i => isSlotTagC P i (e₁ i)).card ≤ mMax
    · rw [if_pos hc, if_neg (not_lt.mpr hc), sub_self]
    · rw [if_neg hc, if_pos (lt_of_not_ge hc), sub_zero]
  · simp [Matrix.sub_apply, retCountLEEnv, h]

variable [Fintype κ]

theorem midJointSectorProj_commute_retCountLEProj {sitesOut S : Finset (Fin P.L)}
    (hdisj : Disjoint sitesOut S) (a mMax : ℕ) :
    Commute (midJointSectorProj P k κ a sitesOut) (retCountLEProj P k κ S mMax) := by
  have hE : Commute ((envJointSites P k κ).sectorProj false a sitesOut)
      (retCountLEEnv P k κ S mMax) :=
    LAppFirstTermAux.envJointSites_sectorProj_commute_diag P sitesOut a _ fun e₁ e₂ _ _ hoff => by
      have hfil : S.filter (fun i => isSlotTagC P i (e₁ i)) =
          S.filter (fun i => isSlotTagC P i (e₂ i)) :=
        Finset.filter_congr fun i hi => by rw [hoff i (Finset.disjoint_right.mp hdisj hi)]
      rw [hfil]
  change midJointSectorProj P k κ a sitesOut * retCountLEProj P k κ S mMax =
    retCountLEProj P k κ S mMax * midJointSectorProj P k κ a sitesOut
  simp only [midJointSectorProj, retCountLEProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hE.eq]

theorem midJointSectorProj_commute_RsMid {sitesOut : Finset (Fin P.L)} {π : Bool} {s : Fin P.L}
    (hOut : sitesOut ⊆ slotSet P π) (a : ℕ) (lam : ℝ) :
    Commute (midJointSectorProj P k κ a sitesOut) (RsMid P k κ π lam s) := by
  have hdisj : ∀ i ∈ (slotSet P (!π)).filter (· < s), i ∉ sitesOut := fun i hi hmem =>
    ne_of_mem_slotSet_ne (by cases π <;> decide) (Finset.mem_filter.mp hi).1 (hOut hmem) rfl
  rw [RsMid, weightRAt]
  have hK : Commute (midJointSectorProj P k κ a sitesOut)
      (bellResolventAt (midRegs P k κ) (tagCProjMid P k κ) (slotSet P (!π)) .out s lam) :=
    commute_nonsing_inv ((Commute.one_right _).add_right
      ((Commute.sum_right _ _ _ fun i hi =>
        (LAppFirstTermAux.midJointSectorProj_commute_tagC P sitesOut a i).mul_right
          (LAppFirstTermAux.midJointSectorProj_commute_bellAt_out_slotIn P (hdisj i hi) a)).smul_right _))
  change midJointSectorProj P k κ a sitesOut * (midRegs P k κ).ptAt .out _ =
    (midRegs P k κ).ptAt .out _ * midJointSectorProj P k κ a sitesOut
  rw [← (midRegs P k κ).ptAt_mul_left (midJointSectorProj_commute_op1_out P sitesOut a),
    ← (midRegs P k κ).ptAt_mul_right (midJointSectorProj_commute_op1_out P sitesOut a), hK.eq]

end RetCount

/-! ### `[L18]` on `MidCfg` (consumer: `LAppRetained`) -/

section FirstTermMid

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqHoleIdxDat instDecidableEqFullIdxDat

set_option maxHeartbeats 400000 in
private theorem first_term_fiber_le {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    {π : Bool} {s : Fin P.L} {sitesOut sitesRet : Finset (Fin P.L)}
    (hsitesRet : sitesRet = (slotSet P (!π)).filter (· < s))
    {U W : Finset (Fin P.L)} (hUsub : U ⊆ sitesRet) (hWsub : W ⊆ sitesOut)
    (hUW : Disjoint U W) (eU : Fin U.card ≃ ↥U) (e : LAppFirstTermAux.sliceSpec P κ U W)
    (a : ℕ) {lam : ℝ} (hl0 : 0 ≤ lam) (E₀ : CMatrix (TC.Dat k)) (yUW : MidCfg P k κ → ℂ)
    (hPy : tagBlockProj (midTagProjData P k κ).tagP (midTagProjData P k κ).tagP_commute_tagP
      sitesOut W *ᵥ yUW = yUW)
    (hCy : tagBlockProj (midTagProjData P k κ).tagC (midTagProjData P k κ).tagC_commute_tagC
      sitesRet U *ᵥ yUW = yUW)
    (hprojC_comm_G : Commute
      (tagBlockProj (midTagProjData P k κ).tagC (midTagProjData P k κ).tagC_commute_tagC
        sitesRet U) (midJointSectorProj P k κ a sitesOut))
    (hprojP_comm_G : Commute
      (tagBlockProj (midTagProjData P k κ).tagP (midTagProjData P k κ).tagP_commute_tagP
        sitesOut W) (midJointSectorProj P k κ a sitesOut))
    (hM_norm :
      letI : DecidableEq (TC.Dat k) := Fintype.decidablePiFintype
      ‖(insertVE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card))ᴴ *
        liftLegB ↥W (TC.Dat k) (TC.Dat k) U.card
          ((E₀ᵀ ⊗ₖ (1 : CMatrix (TensorPower (TC.Dat k) U.card))) *
            (1 - retTransferSites k U.card lam)) *
        (fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) U.card)).sectorProj
          false a Finset.univ‖ ^ 2 ≤
        9 * (lam + (a : ℝ) / (4 : ℝ) ^ k)) :
    let m := U.card
    let G := midJointSectorProj P k κ a sitesOut
    let op := (midRegs P k κ).op1 .out E₀ᵀ * (1 - RsMid P k κ π lam s)
    ∑ q : HoleIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) m,
      ‖(braPair P k κ q.1.1.1 *ᵥ (op *ᵥ (G *ᵥ yUW)))
        (LAppFirstTermAux.psiSlice P eU e q)‖ ^ 2 ≤
      9 * (lam + (a : ℝ) / (4 : ℝ) ^ k) *
        ∑ p : FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) m,
          ‖yUW (LAppFirstTermAux.phiSlice P eU e p)‖ ^ 2 := by
  letI : DecidableEq (TC.Dat k) := Fintype.decidablePiFintype
  intro m G op
  let projC := tagBlockProj (midTagProjData P k κ).tagC (midTagProjData P k κ).tagC_commute_tagC
    sitesRet
  let projP := tagBlockProj (midTagProjData P k κ).tagP (midTagProjData P k κ).tagP_commute_tagP
    sitesOut
  let V := insertVE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) m)
  let Q := (fullSitesE ↥W (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) m)).sectorProj
    false a Finset.univ
  let T := ((E₀ᵀ ⊗ₖ (1 : CMatrix (TensorPower (TC.Dat k) m))) * (1 - retTransferSites k m lam))
  let M := Vᴴ * liftLegB ↥W (TC.Dat k) (TC.Dat k) m T * Q
  let F : Matrix (MidCfg P k κ)
      (FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) m) ℂ :=
    Matrix.of fun ω' p => if ω' = LAppFirstTermAux.phiSlice P eU e p then 1 else 0
  set ze : FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) m → ℂ := Fᴴ *ᵥ yUW
  have hze_eq : ∀ p, ze p = yUW (LAppFirstTermAux.phiSlice P eU e p) :=
    fun p => LAppFirstTermAux.indMat_conjTranspose_mulVec _ yUW p
  have hGq : Fᴴ *ᵥ (G *ᵥ yUW) = Q *ᵥ ze := by
    have hG_eq : G *ᵥ yUW = midJointSectorProj P k κ a W *ᵥ yUW := by
      calc G *ᵥ yUW = G *ᵥ (projP W *ᵥ yUW) := by rw [hPy]
        _ = (projP W * G) *ᵥ yUW := by rw [Matrix.mulVec_mulVec, hprojP_comm_G.symm.eq]
        _ = (projP W * midJointSectorProj P k κ a W) *ᵥ yUW := by
            rw [LAppFirstTermAux.tagBlockProjP_mul_midJointSectorProj_eq P sitesOut hWsub a]
        _ = midJointSectorProj P k κ a W *ᵥ (projP W *ᵥ yUW) := by
            have hcomm : projP W * midJointSectorProj P k κ a W =
                midJointSectorProj P k κ a W * projP W :=
              (tagBlockProj_commute (midTagProjData P k κ).tagP
                (midTagProjData P k κ).tagP_commute_tagP sitesOut W fun j _ =>
                LAppFirstTermAux.midJointSectorProj_commute_tagP P W a j).symm.eq
            rw [hcomm, ← Matrix.mulVec_mulVec]
        _ = midJointSectorProj P k κ a W *ᵥ yUW := by rw [hPy]
    rw [hG_eq, Matrix.mulVec_mulVec,
      LAppFirstTermAux.midJointSectorProj_intertwine P hUW eU e a, ← Matrix.mulVec_mulVec]
  have hR_eq : Fᴴ *ᵥ ((1 - RsMid P k κ π lam s) *ᵥ (G *ᵥ yUW)) =
      liftLegB ↥W (TC.Dat k) (TC.Dat k) m (1 - retTransferSites k m lam) *ᵥ (Q *ᵥ ze) := by
    have hCyG : projC U *ᵥ (G *ᵥ yUW) = G *ᵥ yUW := by
      calc projC U *ᵥ (G *ᵥ yUW)
          = (projC U * G) *ᵥ yUW := by rw [Matrix.mulVec_mulVec]
        _ = (G * projC U) *ᵥ yUW := by rw [hprojC_comm_G.eq]
        _ = G *ᵥ (projC U *ᵥ yUW) := by rw [← Matrix.mulVec_mulVec]
        _ = G *ᵥ yUW := by rw [hCy]
    have hsub : (1 - RsMid P k κ π lam s) *ᵥ (G *ᵥ yUW) =
        (1 - transferWeight (midRegs P k κ) .out (U.image .slotIn) lam) *ᵥ (G *ᵥ yUW) := by
      have hO : ∀ addr M, Commute (projC U) ((midRegs P k κ).op1 addr M) := fun addr M =>
        (tagBlockProj_commute _ _ sitesRet U fun j _ =>
          ((midTagProjData P k κ).tagC_commute_op1 j addr M).symm).symm
      have hcommC_R : Commute (projC U) (RsMid P k κ π lam s) :=
        weightRAt_commute_of_commute _ _ (midTagProjData P k κ) .out s lam
          (fun i => (tagBlockProj_commute _ _ sitesRet U fun j _ =>
            (midTagProjData P k κ).tagC_commute_tagC i j).symm) hO
      have hcommC_T : Commute (projC U) (transferWeight (midRegs P k κ) .out (U.image .slotIn) lam) := by
        have hK : Commute (projC U) (bellResolvent (midRegs P k κ) .out (U.image .slotIn) lam) :=
          commute_nonsing_inv ((Commute.one_right _).add_right
            ((Commute.sum_right _ _ _ fun addr haddr =>
              commute_bellAt_of_commute_op1 (midRegs P k κ) hO (by
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp haddr; intro heq; cases heq)).smul_right _))
        exact commute_ptAt_of_commute_op1 (midRegs P k κ) hO .out _ hK
      have hmul : projC U * RsMid P k κ π lam s =
          projC U * transferWeight (midRegs P k κ) .out (U.image .slotIn) lam := by
        rw [show projC U = tagBlockProj (midTagProjData P k κ).tagC
              (midTagProjData P k κ).tagC_commute_tagC ((slotSet P (!π)).filter (· < s)) U by
            simp [projC, hsitesRet], RsMid]
        exact tagBlockProj_mul_weightRAt _ _ (midTagProjData P k κ) .out s
          (fun _ _ h => by cases h) hl0 (hsitesRet ▸ hUsub)
      calc (1 - RsMid P k κ π lam s) *ᵥ (G *ᵥ yUW)
          = (1 - RsMid P k κ π lam s) *ᵥ (projC U *ᵥ (G *ᵥ yUW)) := by rw [hCyG]
        _ = ((1 - RsMid P k κ π lam s) * projC U) *ᵥ (G *ᵥ yUW) := by rw [Matrix.mulVec_mulVec]
        _ = (projC U * (1 - RsMid P k κ π lam s)) *ᵥ (G *ᵥ yUW) := by
            rw [((Commute.one_right _).sub_right hcommC_R).symm.eq]
        _ = (projC U * (1 - transferWeight (midRegs P k κ) .out (U.image .slotIn) lam)) *ᵥ (G *ᵥ yUW) := by
            rw [Matrix.mul_sub, Matrix.mul_sub, hmul]
        _ = ((1 - transferWeight (midRegs P k κ) .out (U.image .slotIn) lam) * projC U) *ᵥ (G *ᵥ yUW) := by
            rw [((Commute.one_right _).sub_right hcommC_T).eq]
        _ = (1 - transferWeight (midRegs P k κ) .out (U.image .slotIn) lam) *ᵥ (projC U *ᵥ (G *ᵥ yUW)) := by
            rw [← Matrix.mulVec_mulVec]
        _ = (1 - transferWeight (midRegs P k κ) .out (U.image .slotIn) lam) *ᵥ (G *ᵥ yUW) := by rw [hCyG]
    have hsub_l : liftLegB ↥W (TC.Dat k) (TC.Dat k) m (1 - retTransferSites k m lam) =
        1 - liftLegB ↥W (TC.Dat k) (TC.Dat k) m (retTransferSites k m lam) := by
      ext p q
      by_cases h : p.1.1.1 = q.1.1.1 ∧ p.1.2 = q.1.2
      · simp [liftLegB, Matrix.one_apply, h, Prod.ext_iff]
      · have hne : p ≠ q := fun hpq =>
          h ⟨congrArg (fun x => x.1.1.1) hpq, congrArg (fun x => x.1.2) hpq⟩
        simp [liftLegB, Matrix.one_apply, h, hne]
    rw [hsub, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one,
      LAppFirstTermAux.midRegs_transferWeight_intertwine P hUW eU e hl0]
    change (Fᴴ - liftLegB ↥W (TC.Dat k) (TC.Dat k) m (retTransferSites k m lam) * Fᴴ) *ᵥ (G *ᵥ yUW) = _
    calc (Fᴴ - liftLegB ↥W (TC.Dat k) (TC.Dat k) m (retTransferSites k m lam) * Fᴴ) *ᵥ (G *ᵥ yUW)
        = ((1 - liftLegB ↥W (TC.Dat k) (TC.Dat k) m (retTransferSites k m lam)) * Fᴴ) *ᵥ (G *ᵥ yUW) := by
            rw [Matrix.sub_mul, Matrix.one_mul]
      _ = liftLegB ↥W (TC.Dat k) (TC.Dat k) m (1 - retTransferSites k m lam) *ᵥ (Q *ᵥ ze) := by
            rw [← hsub_l, ← Matrix.mulVec_mulVec, hGq]
  have hop_eq : Fᴴ *ᵥ (op *ᵥ (G *ᵥ yUW)) = liftLegB ↥W (TC.Dat k) (TC.Dat k) m T *ᵥ (Q *ᵥ ze) := by
    have hE_int : Fᴴ * (midRegs P k κ).op1 .out E₀ᵀ =
        liftLegB ↥W (TC.Dat k) (TC.Dat k) m (E₀ᵀ ⊗ₖ (1 : CMatrix (TensorPower (TC.Dat k) m))) * Fᴴ := by
      ext p ω'
      rw [Matrix.mul_apply, Fintype.sum_eq_single (LAppFirstTermAux.phiSlice P eU e p)
        (fun q hq => by simp [F, Matrix.conjTranspose_apply, hq])]
      simp only [F, Matrix.conjTranspose_apply, Matrix.of_apply, if_true, star_one, one_mul,
        midRegs, TC.Regs.cfg_op1_out, Matrix.kroneckerMap_apply, Matrix.one_apply,
        liftLegB_kronecker_one, centerOp, Matrix.mul_apply]
      have h1 : (midOutLens P k).op E₀ᵀ (p.1.1.2, e.1) ω'.1 =
          if e.1 = ω'.1.2 then E₀ᵀ p.1.1.2 ω'.1.1 else 0 := by
        rw [TC.Lens.op_apply]; simp [midOutLens, TC.Lens.fst, TC.Lens.whole, TC.Lens.link]
        by_cases he : e.1 = ω'.1.2 <;> simp [he, Prod.ext_iff, eq_comm]
      change (midOutLens P k).op E₀ᵀ (p.1.1.2, e.1) ω'.1 *
        (if (LAppFirstTermAux.phiSlice P eU e p).2 = ω'.2 then 1 else 0) = _
      rw [h1]
      by_cases hex : ∃ q, ω' = LAppFirstTermAux.phiSlice P eU e q
      · obtain ⟨q₀, rfl⟩ := hex
        rw [Finset.sum_eq_single q₀
          (fun q _ hq => by
            have hne : LAppFirstTermAux.phiSlice P eU e q₀ ≠ LAppFirstTermAux.phiSlice P eU e q :=
              fun h => hq (LAppFirstTermAux.phiSlice_injective P hUW eU e h.symm)
            rw [if_neg hne, star_zero, mul_zero])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp only [LAppFirstTermAux.phiSlice, if_true, star_one, mul_one, Prod.ext_iff]
        by_cases hrx : p.1.1.1 = q₀.1.1.1 ∧ p.1.2 = q₀.1.2 ∧ p.2 = q₀.2
        · simp [hrx]
        · have hne : ¬ (p.1.1.1 = q₀.1.1.1 ∧
              LAppFirstTermAux.mkEnv P eU e.2.2.1 e.2.2.2 p.1.2 p.2 =
                LAppFirstTermAux.mkEnv P eU e.2.2.1 e.2.2.2 q₀.1.2 q₀.2) := by
            rintro ⟨h1p, hmp⟩
            have hqeq : LAppFirstTermAux.phiSlice P eU e (((p.1.1.1, q₀.1.1.2), p.1.2), p.2) =
                LAppFirstTermAux.phiSlice P eU e q₀ :=
              Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext h1p rfl)) hmp)
            have hinj := LAppFirstTermAux.phiSlice_injective P hUW eU e hqeq
            have h2p : p.1.2 = q₀.1.2 := congrArg (fun x => x.1.2) hinj
            have h3p : p.2 = q₀.2 := congrArg (fun x => x.2) hinj
            exact hrx ⟨h1p, h2p, h3p⟩
          simp only [true_and, and_true]
          rw [if_neg hne]
          by_cases hp2 : p.2 = q₀.2
          · by_cases hp12 : p.1.2 = q₀.1.2
            · have hp11 : p.1.1.1 ≠ q₀.1.1.1 := fun h => hrx ⟨h, hp12, hp2⟩
              simp [hp2, hp12, hp11]
            · simp [hp2, hp12]
          · simp [hp2]
      · rw [Finset.sum_eq_zero fun q _ => by
          rw [if_neg (fun h => hex ⟨q, h⟩), star_zero, mul_zero]]
        by_cases h2 : e.1 = ω'.1.2 ∧ (e.2.1.1, p.1.1.1, e.2.1.2) = ω'.2.1 ∧
            LAppFirstTermAux.mkEnv P eU e.2.2.1 e.2.2.2 p.1.2 p.2 = ω'.2.2
        · exfalso; refine hex ⟨(((p.1.1.1, ω'.1.1), p.1.2), p.2), ?_⟩
          exact Prod.ext (Prod.ext rfl h2.1.symm) (Prod.ext h2.2.1.symm h2.2.2.symm)
        · by_cases h1' : e.1 = ω'.1.2
          · by_cases h2' : (e.2.1.1, p.1.1.1, e.2.1.2) = ω'.2.1
            · have h3' : LAppFirstTermAux.mkEnv P eU e.2.2.1 e.2.2.2 p.1.2 p.2 ≠ ω'.2.2 :=
                fun h => h2 ⟨h1', h2', h⟩
              rw [if_pos h1', if_neg (fun h => h3' (congrArg Prod.snd h)), mul_zero]
            · rw [if_pos h1', if_neg (fun h => h2' (congrArg Prod.fst h)), mul_zero]
          · rw [if_neg h1', zero_mul]
    rw [show op *ᵥ (G *ᵥ yUW) = (midRegs P k κ).op1 .out E₀ᵀ *ᵥ
        ((1 - RsMid P k κ π lam s) *ᵥ (G *ᵥ yUW)) by simp only [op, Matrix.mul_assoc, Matrix.mulVec_mulVec],
      Matrix.mulVec_mulVec, hE_int, ← Matrix.mulVec_mulVec, hR_eq, Matrix.mulVec_mulVec,
      ← liftLegB_mul]
  have hbra_vec : ∀ q : HoleIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) m,
      (braPair P k κ q.1.1.1 *ᵥ (op *ᵥ (G *ᵥ yUW))) (LAppFirstTermAux.psiSlice P eU e q) =
        (M *ᵥ ze) q := by
    rintro ⟨⟨t, y'⟩, w⟩
    have hM_q : (M *ᵥ ze) (⟨t, y'⟩, w) = (Vᴴ *ᵥ (Fᴴ *ᵥ (op *ᵥ (G *ᵥ yUW)))) (⟨t, y'⟩, w) := by
      rw [hop_eq]; simp only [M, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hM_q]
    set v := op *ᵥ (G *ᵥ yUW)
    have hcard : ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 2 =
        (Real.sqrt (Fintype.card (TC.Dat k × TC.Dat k) : ℝ) : ℂ)⁻¹ := by
      rw [Fintype.card_prod, TC.card_dat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Real.sqrt_mul (by positivity), Complex.ofReal_mul, mul_inv, sq]
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    conv_rhs => rw [Fintype.sum_prod_type]
    rw [show ∑ x : FullIdx ↥W (TC.Dat k × TC.Dat k),
        ∑ w' : TensorPower (TC.Dat k) m,
          Vᴴ (⟨t, y'⟩, w) (x, w') * (Fᴴ *ᵥ v) (x, w') =
        ∑ r : TC.Dat k, ∑ i : TC.Dat k,
          (Real.sqrt (Fintype.card (TC.Dat k × TC.Dat k) : ℝ) : ℂ)⁻¹ *
            v (LAppFirstTermAux.phiSlice P eU e
              (((r, i), fun j : ↥W => if hj : j = t then (r, i) else y' ⟨j, hj⟩), w)) by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (fun j : ↥W => if hj : j = t then (r, i) else y' ⟨j, hj⟩)
        (fun x _ hx => Finset.sum_eq_zero fun w' _ => by
          have : ¬ (∀ (a : ↥W) (b : a ≠ t), x a = y' ⟨a, b⟩) ∨ x t ≠ (r, i) := by
            by_contra hall; push Not at hall
            exact hx (funext fun j => by
              by_cases hj : j = t
              · subst hj; simp [hall.2]
              · simp [hj, hall.1 j hj])
          rcases this with h | h
          · simp only [V, insertVE, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
              insertV_apply]
            have hf : ¬ ∀ (a : ↥W) (b : a ≠ t), x a = y' ⟨a, b⟩ := h
            rw [if_neg (fun hall => hf (fun a b => hall.2 ⟨a, b⟩)), zero_mul, star_zero, zero_mul]
          · simp [V, insertVE, Matrix.conjTranspose_apply,
              Matrix.kroneckerMap_apply, insertV_apply, h, Ne.symm])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single w
        (fun w' _ hw' => by simp [V, insertVE, Matrix.conjTranspose_apply,
          Matrix.kroneckerMap_apply, hw'])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [LAppFirstTermAux.indMat_conjTranspose_mulVec]
      simp [V, insertVE, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        insertV_apply]
      left
      rw [if_pos (fun a b b_1 h => absurd h b_1)]
      simp only [map_inv₀, map_pow, map_ofNat]]
    symm
    rw [show ∑ ω' : MidCfg P k κ,
          braPair P k κ t.1 (LAppFirstTermAux.psiSlice P eU e (⟨t, y'⟩, w)) ω' * v ω' =
        ∑ r : TC.Dat k, ∑ i : TC.Dat k,
          ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 2 *
            v (LAppFirstTermAux.phiSlice P eU e
              (((r, i), fun j : ↥W => if hj : j = t then (r, i) else y' ⟨j, hj⟩), w)) by
      have hfilt : ∑ ω' : MidCfg P k κ,
            braPair P k κ t.1 (LAppFirstTermAux.psiSlice P eU e (⟨t, y'⟩, w)) ω' * v ω' =
          ∑ ω' ∈ Finset.univ.filter (fun ω' =>
            braPair P k κ t.1 (LAppFirstTermAux.psiSlice P eU e (⟨t, y'⟩, w)) ω' ≠ 0),
            braPair P k κ t.1 (LAppFirstTermAux.psiSlice P eU e (⟨t, y'⟩, w)) ω' * v ω' := by
        symm
        exact Finset.sum_subset (Finset.filter_subset _ _) fun ω' _ hω' => by
          have hz : braPair P k κ t.1 (LAppFirstTermAux.psiSlice P eU e (⟨t, y'⟩, w)) ω' = 0 := by
            by_contra hne; exact hω' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          simp [hz]
      rw [hfilt]
      -- Wait: rewrite by bijection `(r, i) ↦ phiSlice ...`
      symm
      rw [← Fintype.sum_prod_type (f := fun (ri : TC.Dat k × TC.Dat k) =>
        ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 2 *
          v (LAppFirstTermAux.phiSlice P eU e
            ((ri, fun j : ↥W => if hj : j = t then ri else y' ⟨j, hj⟩), w)))]
      refine Finset.sum_bij
        (fun (ri : TC.Dat k × TC.Dat k) _ => LAppFirstTermAux.phiSlice P eU e
          ((ri, fun j : ↥W => if hj : j = t then ri else y' ⟨j, hj⟩), w)) ?_ ?_ ?_ ?_
      · intro ⟨r, i⟩ _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [braPair, Matrix.of_apply, LAppFirstTermAux.psiSlice,
          LAppFirstTermAux.phiSlice]
        have hcond : e.1 = e.1 ∧ e.2.1 = e.2.1 ∧
            LAppFirstTermAux.mkEnvHole P eU e.2.2.1 e.2.2.2 t y' w t.1 = none ∧
            Function.update (LAppFirstTermAux.mkEnv P eU e.2.2.1 e.2.2.2
              (fun j : ↥W => if hj : j = t then (r, i) else y' ⟨j, hj⟩) w) t.1 none =
              LAppFirstTermAux.mkEnvHole P eU e.2.2.1 e.2.2.2 t y' w ∧
            LAppFirstTermAux.mkEnv P eU e.2.2.1 e.2.2.2
              (fun j : ↥W => if hj : j = t then (r, i) else y' ⟨j, hj⟩) w t.1 =
              some (slotLab P t.1 (.tagP r i)) := by
          refine ⟨rfl, rfl, by simp [LAppFirstTermAux.mkEnvHole, t.2], funext fun l => ?_,
            by simp [LAppFirstTermAux.mkEnv, t.2]⟩
          by_cases hl : l = t.1
          · subst hl; simp [LAppFirstTermAux.mkEnvHole, t.2]
          · rw [Function.update_of_ne hl]
            simp only [LAppFirstTermAux.mkEnv, LAppFirstTermAux.mkEnvHole]
            by_cases hlW : l ∈ W
            · have hne : (⟨l, hlW⟩ : ↥W) ≠ t := fun h => hl (congrArg Subtype.val h)
              simp [hlW, hne]
            · simp [hlW]
        rw [if_pos (by simpa only [true_and] using hcond)]
        exact pow_ne_zero 2 (inv_ne_zero (Complex.ofReal_ne_zero.mpr
          (Real.sqrt_ne_zero'.mpr (by positivity))))
      · intro ⟨r₁, i₁⟩ _ ⟨r₂, i₂⟩ _ h
        exact Prod.ext (congrArg (fun ω => ω.2.1.2.1) h) (congrArg (fun ω => ω.1.1) h)
      · intro ω' hω'
        have hb := (Finset.mem_filter.mp hω').2
        simp only [braPair, Matrix.of_apply] at hb
        have hcond : (LAppFirstTermAux.psiSlice P eU e (⟨t, y'⟩, w)).1 = ω'.1.2 ∧
            (LAppFirstTermAux.psiSlice P eU e (⟨t, y'⟩, w)).2.1 = (ω'.2.1.1, ω'.2.1.2.2) ∧
            (LAppFirstTermAux.psiSlice P eU e (⟨t, y'⟩, w)).2.2 t.1 = none ∧
            Function.update ω'.2.2 t.1 none =
              (LAppFirstTermAux.psiSlice P eU e (⟨t, y'⟩, w)).2.2 ∧
            ω'.2.2 t.1 = some (slotLab P t.1 (.tagP ω'.2.1.2.1 ω'.1.1)) := by
          by_contra hc; exact hb (if_neg hc)
        obtain ⟨h1, h2, _, hupd, htag⟩ := hcond
        refine ⟨(ω'.2.1.2.1, ω'.1.1), Finset.mem_univ _, ?_⟩
        dsimp only [LAppFirstTermAux.phiSlice, LAppFirstTermAux.psiSlice] at h1 h2 hupd ⊢
        have h2a : e.2.1.1 = ω'.2.1.1 := congrArg Prod.fst h2
        have h2b : e.2.1.2 = ω'.2.1.2.2 := congrArg Prod.snd h2
        refine Prod.ext (Prod.ext rfl h1)
          (Prod.ext (Prod.ext h2a (Prod.ext rfl h2b)) (funext fun l => ?_))
        by_cases hl : l = t.1
        · subst hl
          dsimp only [LAppFirstTermAux.mkEnv]
          rw [dif_pos t.2, dif_pos rfl]; exact htag.symm
        · have hl_eq := congrFun hupd l
          rw [Function.update_of_ne hl] at hl_eq
          rw [hl_eq]
          dsimp only [LAppFirstTermAux.mkEnv, LAppFirstTermAux.mkEnvHole]
          by_cases hlW : l ∈ W
          · have hne : (⟨l, hlW⟩ : ↥W) ≠ t := fun h => hl (congrArg Subtype.val h)
            rw [dif_pos hlW, dif_pos hlW, dif_neg hne, dif_neg hne]
          · rw [dif_neg hlW, dif_neg hlW]
      · intro ⟨r, i⟩ _
        simp only [braPair, Matrix.of_apply, LAppFirstTermAux.psiSlice,
          LAppFirstTermAux.phiSlice]
        have hcond : e.1 = e.1 ∧ e.2.1 = e.2.1 ∧
            LAppFirstTermAux.mkEnvHole P eU e.2.2.1 e.2.2.2 t y' w t.1 = none ∧
            Function.update (LAppFirstTermAux.mkEnv P eU e.2.2.1 e.2.2.2
              (fun j : ↥W => if hj : j = t then (r, i) else y' ⟨j, hj⟩) w) t.1 none =
              LAppFirstTermAux.mkEnvHole P eU e.2.2.1 e.2.2.2 t y' w ∧
            LAppFirstTermAux.mkEnv P eU e.2.2.1 e.2.2.2
              (fun j : ↥W => if hj : j = t then (r, i) else y' ⟨j, hj⟩) w t.1 =
              some (slotLab P t.1 (.tagP r i)) := by
          refine ⟨rfl, rfl, by simp [LAppFirstTermAux.mkEnvHole, t.2], funext fun l => ?_,
            by simp [LAppFirstTermAux.mkEnv, t.2]⟩
          by_cases hl : l = t.1
          · subst hl; simp [LAppFirstTermAux.mkEnvHole, t.2]
          · rw [Function.update_of_ne hl]
            simp only [LAppFirstTermAux.mkEnv, LAppFirstTermAux.mkEnvHole]
            by_cases hlW : l ∈ W
            · have hne : (⟨l, hlW⟩ : ↥W) ≠ t := fun h => hl (congrArg Subtype.val h)
              simp [hlW, hne]
            · simp [hlW]
        rw [if_pos (by simpa only [true_and] using hcond)]]
    congr 1; funext r; congr 1; funext i; rw [hcard]
  simp_rw [hbra_vec, ← hze_eq]
  exact (TC.sum_norm_sq_mulVec_le M ze).trans
    (mul_le_mul_of_nonneg_right hM_norm (Finset.sum_nonneg fun _ _ => sq_nonneg _))

set_option maxHeartbeats 400000 in
private theorem first_term_slice_L_eq {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} [Fintype κ] [DecidableEq κ]
    {sitesOut sitesRet U W : Finset (Fin P.L)}
    (hdisj : Disjoint sitesOut sitesRet) (hUsub : U ⊆ sitesRet) (hWsub : W ⊆ sitesOut)
    (hUW : Disjoint U W) (eU : Fin U.card ≃ ↥U)
    (goodSpec : @LAppFirstTermAux.sliceSpec D k P κ U W → Prop) [DecidablePred goodSpec]
    [Fintype (@LAppFirstTermAux.sliceSpec D k P κ U W)]
    (hgood : ∀ e : @LAppFirstTermAux.sliceSpec D k P κ U W, goodSpec e ↔
      (∀ l : Fin P.L, (hl : l ∈ sitesRet \ U) →
        isSlotTagC P l (e.2.2.2 ⟨l, fun hu => by
          rcases Finset.mem_union.mp hu with hu' | hw'
          · exact (Finset.mem_sdiff.mp hl).2 hu'
          · exact Finset.disjoint_left.mp hdisj (hWsub hw') (Finset.mem_sdiff.mp hl).1⟩) = false) ∧
      (∀ l : Fin P.L, (hl : l ∈ sitesOut \ W) →
        isSlotTagP P l (e.2.2.2 ⟨l, fun hu => by
          rcases Finset.mem_union.mp hu with hu' | hw'
          · exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp hl).1 (hUsub hu')
          · exact (Finset.mem_sdiff.mp hl).2 hw'⟩) = false))
    (f : Fin P.L → RestCfg P k κ → ℝ)
    (hf_zero : ∀ t ∈ W, ∀ ω'' : RestCfg P k κ, ω''.2.2 t ≠ none → f t ω'' = 0) :
    ∑ t ∈ W, ∑ ω'' ∈ Finset.univ.filter (fun ω'' : RestCfg P k κ =>
        sitesRet.filter (fun i => isSlotTagC P i (ω''.2.2 i)) = U ∧
        insert t (sitesOut.filter (fun j => isSlotTagP P j (ω''.2.2 j))) = W),
        f t ω'' =
      ∑ e ∈ Finset.univ.filter goodSpec,
        ∑ q : HoleIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) U.card,
          f q.1.1.1 (LAppFirstTermAux.psiSlice P eU e q) := by
  letI : DecidableEq (TC.Dat k) := Fintype.decidablePiFintype
  let m := U.card
  let Spec := @LAppFirstTermAux.sliceSpec D k P κ U W
  letI : DecidableEq Spec := Classical.decEq _
  have hLHS0 : ∑ t ∈ W, ∑ ω'' ∈ Finset.univ.filter (fun ω'' : RestCfg P k κ =>
        sitesRet.filter (fun i => isSlotTagC P i (ω''.2.2 i)) = U ∧
        insert t (sitesOut.filter (fun j => isSlotTagP P j (ω''.2.2 j))) = W),
        f t ω'' =
      ∑ p ∈ W.sigma (fun t => Finset.univ.filter fun ω'' : RestCfg P k κ =>
        sitesRet.filter (fun i => isSlotTagC P i (ω''.2.2 i)) = U ∧
        insert t (sitesOut.filter (fun j => isSlotTagP P j (ω''.2.2 j))) = W),
        f p.1 p.2 := Finset.sum_sigma' W _ _
  have hRHS0 : ∑ e ∈ Finset.univ.filter goodSpec,
        ∑ q : HoleIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) m,
          f q.1.1.1 (LAppFirstTermAux.psiSlice P eU e q) =
      ∑ eq ∈ (Finset.univ.filter goodSpec) ×ˢ
        (Finset.univ : Finset (HoleIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) m)),
        f eq.2.1.1.1 (LAppFirstTermAux.psiSlice P eU eq.1 eq.2) :=
    (Finset.sum_product' _ _ _).symm
  rw [hLHS0, hRHS0]
  rw [show ∑ p ∈ W.sigma (fun t => Finset.univ.filter fun ω'' : RestCfg P k κ =>
          sitesRet.filter (fun i => isSlotTagC P i (ω''.2.2 i)) = U ∧
          insert t (sitesOut.filter (fun j => isSlotTagP P j (ω''.2.2 j))) = W),
        f p.1 p.2 =
      ∑ p ∈ (W.sigma (fun t => Finset.univ.filter fun ω'' : RestCfg P k κ =>
          sitesRet.filter (fun i => isSlotTagC P i (ω''.2.2 i)) = U ∧
          insert t (sitesOut.filter (fun j => isSlotTagP P j (ω''.2.2 j))) = W)).filter
        (fun p => p.2.2.2 p.1 = none),
        f p.1 p.2 by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnp => ?_
    have hne : p.2.2.2 p.1 ≠ none := fun h => hnp (Finset.mem_filter.mpr ⟨hp, h⟩)
    have hmem := Finset.mem_sigma.mp hp
    exact hf_zero p.1 hmem.1 p.2 hne]
  symm
  refine Finset.sum_bij (fun (eq : Spec × (HoleIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) m)) _ =>
    ⟨eq.2.1.1.1, LAppFirstTermAux.psiSlice P eU eq.1 eq.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨e, ⟨⟨t, y'⟩, w⟩⟩ heq
    have hgs := (hgood e).mp (Finset.mem_filter.mp (Finset.mem_product.mp heq).1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨t.2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩,
      by simp [LAppFirstTermAux.psiSlice, LAppFirstTermAux.mkEnvHole, t.2]⟩
    · ext i; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hiR, hiC⟩
        by_contra hiU
        have hniW : i ∉ W := fun hw => Finset.disjoint_left.mp hdisj (hWsub hw) hiR
        have := hgs.1 i (Finset.mem_sdiff.mpr ⟨hiR, hiU⟩)
        simp [LAppFirstTermAux.psiSlice, LAppFirstTermAux.mkEnvHole, hniW, hiU, this] at hiC
      · intro hiU
        refine ⟨hUsub hiU, ?_⟩
        have hniW : i ∉ W := Finset.disjoint_left.mp hUW hiU
        simp [LAppFirstTermAux.psiSlice, LAppFirstTermAux.mkEnvHole, hniW, hiU,
          (isSlotTagC_eq_true_iff P i _).mpr ⟨_, _, rfl⟩]
    · ext j; simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (rfl | ⟨hjO, hjP⟩)
        · exact t.2
        · by_contra hjW
          have hjU : j ∉ U := fun hu => Finset.disjoint_left.mp hdisj hjO (hUsub hu)
          have := hgs.2 j (Finset.mem_sdiff.mpr ⟨hjO, hjW⟩)
          simp [LAppFirstTermAux.psiSlice, LAppFirstTermAux.mkEnvHole, hjW, hjU, this] at hjP
      · intro hjW
        by_cases hjt : (⟨j, hjW⟩ : ↥W) = t
        · exact Or.inl (congrArg Subtype.val hjt)
        · exact Or.inr ⟨hWsub hjW, by
            simp [LAppFirstTermAux.psiSlice, LAppFirstTermAux.mkEnvHole, hjW, hjt,
              (isSlotTagP_eq_true_iff P j _).mpr ⟨_, _, rfl⟩]⟩
  · rintro ⟨e₁, q₁⟩ _ ⟨e₂, q₂⟩ _ h
    exact LAppFirstTermAux.psiSlice_injective P hUW eU (eq_of_heq (Sigma.mk.inj h).2)
  · rintro ⟨t, ω''⟩ hp
    obtain ⟨hmem, hnone⟩ := Finset.mem_filter.mp hp
    obtain ⟨htW, hω''⟩ := Finset.mem_sigma.mp hmem
    obtain ⟨_, hUeq, hWeq⟩ := Finset.mem_filter.mp hω''
    have hC_ex : ∀ idx : Fin m, ∃ u a : TC.Dat k,
        ω''.2.2 (eU idx).1 = some (slotLab P (eU idx).1 (.tagC u a)) := fun idx =>
      (isSlotTagC_eq_true_iff P _ _).mp
        (Finset.mem_filter.mp (show (eU idx).1 ∈ sitesRet.filter (fun i => isSlotTagC P i (ω''.2.2 i)) by
          rw [hUeq]; exact (eU idx).2)).2
    have hP_ex : ∀ j : {j : ↥W // j ≠ ⟨t, htW⟩}, ∃ r i : TC.Dat k,
        ω''.2.2 j.1.1 = some (slotLab P j.1.1 (.tagP r i)) := fun j => by
      have hjW : j.1.1 ∈ insert t (sitesOut.filter (fun l => isSlotTagP P l (ω''.2.2 l))) :=
        hWeq.symm ▸ j.1.2
      rcases Finset.mem_insert.mp hjW with h | h
      · exact absurd (Subtype.ext h) j.2
      · exact (isSlotTagP_eq_true_iff P _ _).mp (Finset.mem_filter.mp h).2
    let retIn : Fin m → TC.Dat k := fun idx => (hC_ex idx).choose
    let retOut : Fin m → TC.Dat k := fun idx => (hC_ex idx).choose_spec.choose
    let y' : {j : ↥W // j ≠ ⟨t, htW⟩} → TC.Dat k × TC.Dat k :=
      fun j => ((hP_ex j).choose, (hP_ex j).choose_spec.choose)
    let e : Spec := (ω''.1, ω''.2.1, retOut, fun l => ω''.2.2 l.1)
    let w : TensorPower (TC.Dat k) m := (QIT.tensorPowerEquiv m).symm retIn
    refine ⟨(e, (⟨⟨t, htW⟩, y'⟩, w)), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hgood e).mpr ⟨fun l hl => ?_, fun l hl => ?_⟩⟩, Finset.mem_univ _⟩, ?_⟩
    · cases h : isSlotTagC P l (ω''.2.2 l)
      · rfl
      · exact absurd (hUeq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hl).1, h⟩)
          (Finset.mem_sdiff.mp hl).2
    · cases h : isSlotTagP P l (ω''.2.2 l)
      · rfl
      · exact absurd (hWeq ▸ Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hl).1, h⟩))
          (Finset.mem_sdiff.mp hl).2
    · refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext rfl (funext fun l => ?_))))
      simp only [LAppFirstTermAux.psiSlice, LAppFirstTermAux.mkEnvHole, e, w, y', retIn, retOut]
      by_cases hlW : l ∈ W
      · rw [dif_pos hlW]
        by_cases hlt : (⟨l, hlW⟩ : ↥W) = ⟨t, htW⟩
        · have : l = t := congrArg Subtype.val hlt; subst this; rw [dif_pos rfl, hnone]
        · rw [dif_neg hlt]; exact ((hP_ex ⟨⟨l, hlW⟩, hlt⟩).choose_spec.choose_spec).symm
      · rw [dif_neg hlW]
        by_cases hlU : l ∈ U
        · rw [dif_pos hlU, Equiv.apply_symm_apply]
          have hspec := (hC_ex (eU.symm ⟨l, hlU⟩)).choose_spec.choose_spec
          convert hspec.symm using 1
          · simp only [Equiv.apply_symm_apply]
          · simp only [Equiv.apply_symm_apply]
        · rw [dif_neg hlU]
  · rintro ⟨e, q⟩ _; rfl

set_option maxHeartbeats 400000 in
private theorem first_term_slice_R_le {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} [Fintype κ] [DecidableEq κ]
    {U W : Finset (Fin P.L)} (hUW : Disjoint U W) (eU : Fin U.card ≃ ↥U)
    (goodSpec : @LAppFirstTermAux.sliceSpec D k P κ U W → Prop) [DecidablePred goodSpec]
    [Fintype (@LAppFirstTermAux.sliceSpec D k P κ U W)]
    (v : MidCfg P k κ → ℂ) :
    ∑ e ∈ Finset.univ.filter goodSpec,
      ∑ p : FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) U.card,
        ‖v (LAppFirstTermAux.phiSlice P eU e p)‖ ^ 2 ≤
      ∑ ω' : MidCfg P k κ, ‖v ω'‖ ^ 2 := by
  letI : DecidableEq (TC.Dat k) := Fintype.decidablePiFintype
  let m := U.card
  let Spec := @LAppFirstTermAux.sliceSpec D k P κ U W
  letI : DecidableEq Spec := Classical.decEq _
  rw [← Finset.sum_product']
  have hinj : Set.InjOn
      (fun (ep : Spec × (FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) m)) =>
        LAppFirstTermAux.phiSlice P eU ep.1 ep.2)
      ↑(Finset.univ.filter goodSpec ×ˢ Finset.univ :
        Finset (Spec × (FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) m))) := by
    rintro ⟨⟨hj₁, cr₁, ro₁, rs₁⟩, ⟨⟨⟨r₁, i₁⟩, x₁⟩, w₁⟩⟩ _
      ⟨⟨hj₂, cr₂, ro₂, rs₂⟩, ⟨⟨⟨r₂, i₂⟩, x₂⟩, w₂⟩⟩ _ h
    have hhj : hj₁ = hj₂ := congrArg (fun ω => ω.1.2) h
    have hi : i₁ = i₂ := congrArg (fun ω => ω.1.1) h
    have hc : cr₁.1 = cr₂.1 := congrArg (fun ω => ω.2.1.1) h
    have hr : r₁ = r₂ := congrArg (fun ω => ω.2.1.2.1) h
    have hh' : cr₁.2 = cr₂.2 := congrArg (fun ω => ω.2.1.2.2) h
    have hcr : cr₁ = cr₂ := Prod.ext hc hh'
    have henv : LAppFirstTermAux.mkEnv P eU ro₁ rs₁ x₁ w₁ =
        LAppFirstTermAux.mkEnv P eU ro₂ rs₂ x₂ w₂ := congrArg (fun ω => ω.2.2) h
    have hx : x₁ = x₂ := funext fun j => by
      have hj := congrFun henv j.1
      simp only [LAppFirstTermAux.mkEnv, j.2, dif_pos] at hj
      have hlab := slotLab_injective P j.1 (Option.some.inj hj)
      injection hlab with ha hb; exact Prod.ext ha hb
    have hro_w : ∀ idx : Fin m,
        QIT.tensorPowerEquiv m w₁ idx = QIT.tensorPowerEquiv m w₂ idx ∧ ro₁ idx = ro₂ idx :=
      fun idx => by
        have hU' := (eU idx).2
        have hW' : (eU idx).1 ∉ W := Finset.disjoint_left.mp hUW hU'
        have hj := congrFun henv (eU idx).1
        simp only [LAppFirstTermAux.mkEnv, hW', hU', dif_pos] at hj
        rw [show eU.symm ⟨(eU idx).1, hU'⟩ = idx from eU.symm_apply_apply idx] at hj
        have hlab := slotLab_injective P (eU idx).1 (Option.some.inj hj)
        injection hlab with ha hb; exact ⟨ha, hb⟩
    have hw : w₁ = w₂ := (QIT.tensorPowerEquiv m).injective (funext fun idx => (hro_w idx).1)
    have hro : ro₁ = ro₂ := funext fun idx => (hro_w idx).2
    have hrs : rs₁ = rs₂ := funext fun ⟨l, hl⟩ => by
      have hW' : l ∉ W := fun hw => hl (Finset.mem_union_right U hw)
      have hU' : l ∉ U := fun hu => hl (Finset.mem_union_left W hu)
      simpa only [LAppFirstTermAux.mkEnv, hW', dif_neg, hU', dif_neg] using congrFun henv l
    subst hhj hcr hro hrs hr hi hx hw; rfl
  rw [← Finset.sum_image (f := fun ω' => ‖v ω'‖ ^ 2) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

set_option maxHeartbeats 400000 in
private theorem first_term_LHS_eq {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} [Fintype κ] [DecidableEq κ]
    (sitesOut sitesRet : Finset (Fin P.L)) (US : Finset (Finset (Fin P.L)))
    (f : Fin P.L → RestCfg P k κ → ℝ)
    (hf0 : ∀ t ∈ sitesOut, ∀ ω'' : RestCfg P k κ,
      sitesRet.filter (fun i => isSlotTagC P i (ω''.2.2 i)) ∉ US → f t ω'' = 0) :
    ∑ t ∈ sitesOut, ∑ ω'' : RestCfg P k κ, f t ω'' =
      ∑ U ∈ US, ∑ W ∈ sitesOut.powerset, ∑ t ∈ W,
        ∑ ω'' ∈ Finset.univ.filter (fun ω'' : RestCfg P k κ =>
          sitesRet.filter (fun i => isSlotTagC P i (ω''.2.2 i)) = U ∧
          insert t (sitesOut.filter (fun j => isSlotTagP P j (ω''.2.2 j))) = W),
          f t ω'' := by
  have hsub_t : ∀ U ∈ US, ∀ W ∈ sitesOut.powerset,
      ∑ t ∈ W, ∑ ω'' ∈ Finset.univ.filter (fun ω'' : RestCfg P k κ =>
          sitesRet.filter (fun i => isSlotTagC P i (ω''.2.2 i)) = U ∧
          insert t (sitesOut.filter (fun j => isSlotTagP P j (ω''.2.2 j))) = W),
          f t ω'' =
      ∑ t ∈ sitesOut, ∑ ω'' ∈ Finset.univ.filter (fun ω'' : RestCfg P k κ =>
          sitesRet.filter (fun i => isSlotTagC P i (ω''.2.2 i)) = U ∧
          insert t (sitesOut.filter (fun j => isSlotTagP P j (ω''.2.2 j))) = W),
          f t ω'' := fun U _ W hW =>
    Finset.sum_subset (Finset.mem_powerset.mp hW) fun t _ htW =>
      Finset.sum_eq_zero fun ω'' hω'' => by
        exfalso; exact htW ((Finset.mem_filter.mp hω'').2.2 ▸ Finset.mem_insert_self t _)
  calc ∑ t ∈ sitesOut, ∑ ω'' : RestCfg P k κ, f t ω''
      = ∑ t ∈ sitesOut, ∑ ω'' : RestCfg P k κ,
          ∑ U ∈ US, ∑ W ∈ sitesOut.powerset,
            if sitesRet.filter (fun i => isSlotTagC P i (ω''.2.2 i)) = U ∧
                insert t (sitesOut.filter (fun j => isSlotTagP P j (ω''.2.2 j))) = W then
              f t ω'' else 0 := by
        refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun ω'' _ => ?_
        set U₀ := sitesRet.filter (fun i => isSlotTagC P i (ω''.2.2 i))
        set W₀ := insert t (sitesOut.filter (fun j => isSlotTagP P j (ω''.2.2 j)))
        have hW₀ : W₀ ∈ sitesOut.powerset := Finset.mem_powerset.mpr
          (Finset.insert_subset ht (Finset.filter_subset _ _))
        by_cases hU₀ : U₀ ∈ US
        · rw [Finset.sum_eq_single U₀
            (fun U _ hU => Finset.sum_eq_zero fun W _ => if_neg fun h => hU h.1.symm)
            (fun h => absurd hU₀ h),
            Finset.sum_eq_single W₀ (fun W _ hW => if_neg fun h => hW h.2.symm)
              (fun h => absurd hW₀ h), if_pos ⟨rfl, rfl⟩]
        · rw [hf0 t ht ω'' hU₀]
          exact (Finset.sum_eq_zero fun U hU => Finset.sum_eq_zero fun W _ =>
            if_neg (by intro h; exact hU₀ (h.1.symm ▸ hU))).symm
    _ = ∑ U ∈ US, ∑ W ∈ sitesOut.powerset, ∑ t ∈ sitesOut,
          ∑ ω'' ∈ Finset.univ.filter (fun ω'' : RestCfg P k κ =>
            sitesRet.filter (fun i => isSlotTagC P i (ω''.2.2 i)) = U ∧
            insert t (sitesOut.filter (fun j => isSlotTagP P j (ω''.2.2 j))) = W),
            f t ω'' := by
        simp_rw [Finset.sum_filter]
        conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U _ => ?_
        conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl fun U hU => Finset.sum_congr rfl fun W hW =>
        (hsub_t U hU W hW).symm

set_option maxHeartbeats 400000 in
private theorem first_term_slice_norm_bound {k : ℕ} (ι : Type) [Fintype ι] [DecidableEq ι]
    (hPB : PortBound) {a m mMax : ℕ} (hcard : m ≤ mMax) (hm : mMax ≤ 2 * 4 ^ k)
    {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1) :
    letI : DecidableEq (TC.Dat k) := Fintype.decidablePiFintype
    ‖(insertVE ι (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) m))ᴴ *
      liftLegB ι (TC.Dat k) (TC.Dat k) m
        ((E₀ᵀ ⊗ₖ (1 : CMatrix (TensorPower (TC.Dat k) m))) *
          (1 - retTransferSites k m lam)) *
      (fullSitesE ι (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) m)).sectorProj
        false a Finset.univ‖ ^ 2 ≤
      9 * (lam + (a : ℝ) / (4 : ℝ) ^ k) := by
  letI : DecidableEq (TC.Dat k) := Fintype.decidablePiFintype
  exact (norm_first_term_tensor_sq_le ι (hPB a) m hl0 hE).trans
    (firstTermConst_le hl0 hl1 (hcard.trans hm))

private theorem first_term_projC_comm_G {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} [Fintype κ] [DecidableEq κ] (sitesOut sitesRet U : Finset (Fin P.L)) (a : ℕ) :
    Commute
      (tagBlockProj (midTagProjData P k κ).tagC (midTagProjData P k κ).tagC_commute_tagC sitesRet U)
      (midJointSectorProj P k κ a sitesOut) :=
  (tagBlockProj_commute (midTagProjData P k κ).tagC (midTagProjData P k κ).tagC_commute_tagC
    sitesRet U fun i _ =>
      LAppFirstTermAux.midJointSectorProj_commute_tagC P sitesOut a i).symm

private theorem first_term_projP_comm_G {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} [Fintype κ] [DecidableEq κ] (sitesOut W : Finset (Fin P.L)) (a : ℕ) :
    Commute
      (tagBlockProj (midTagProjData P k κ).tagP (midTagProjData P k κ).tagP_commute_tagP sitesOut W)
      (midJointSectorProj P k κ a sitesOut) :=
  (tagBlockProj_commute (midTagProjData P k κ).tagP (midTagProjData P k κ).tagP_commute_tagP
    sitesOut W fun j _ =>
      LAppFirstTermAux.midJointSectorProj_commute_tagP P sitesOut a j).symm

private theorem first_term_projC_comm_projP {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} [Fintype κ] [DecidableEq κ] (sitesOut sitesRet U W : Finset (Fin P.L)) :
    Commute
      (tagBlockProj (midTagProjData P k κ).tagC (midTagProjData P k κ).tagC_commute_tagC sitesRet U)
      (tagBlockProj (midTagProjData P k κ).tagP (midTagProjData P k κ).tagP_commute_tagP sitesOut W) :=
  (tagBlockProj_commute (midTagProjData P k κ).tagC (midTagProjData P k κ).tagC_commute_tagC
    sitesRet U fun i _ =>
      (tagBlockProj_commute (midTagProjData P k κ).tagP (midTagProjData P k κ).tagP_commute_tagP
        sitesOut W fun j _ =>
          ((midTagProjData P k κ).tagP_commute_tagC j i).symm).symm).symm

private theorem first_term_projC_comm_op {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} [Fintype κ] [DecidableEq κ] (π : Bool) (s : Fin P.L) (lam : ℝ)
    (sitesRet U : Finset (Fin P.L)) (E₀ : CMatrix (TC.Dat k)) :
    Commute
      (tagBlockProj (midTagProjData P k κ).tagC (midTagProjData P k κ).tagC_commute_tagC sitesRet U)
      ((midRegs P k κ).op1 .out E₀ᵀ * (1 - RsMid P k κ π lam s)) :=
  ((tagBlockProj_commute (midTagProjData P k κ).tagC (midTagProjData P k κ).tagC_commute_tagC
    sitesRet U fun i _ =>
      ((midTagProjData P k κ).tagC_commute_op1 i .out E₀ᵀ).symm).symm).mul_right
    ((Commute.one_right _).sub_right
      (weightRAt_commute_of_commute (midRegs P k κ) (slotSet P (!π)) (midTagProjData P k κ) .out s lam
        (fun i => (tagBlockProj_commute (midTagProjData P k κ).tagC (midTagProjData P k κ).tagC_commute_tagC
          sitesRet U fun j _ => (midTagProjData P k κ).tagC_commute_tagC i j).symm)
        (fun addr M => (tagBlockProj_commute (midTagProjData P k κ).tagC (midTagProjData P k κ).tagC_commute_tagC
          sitesRet U fun j _ => ((midTagProjData P k κ).tagC_commute_op1 j addr M).symm).symm)))

private theorem first_term_projP_comm_op {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} [Fintype κ] [DecidableEq κ] (π : Bool) (s : Fin P.L) (lam : ℝ)
    (sitesOut W : Finset (Fin P.L)) (E₀ : CMatrix (TC.Dat k)) :
    Commute
      (tagBlockProj (midTagProjData P k κ).tagP (midTagProjData P k κ).tagP_commute_tagP sitesOut W)
      ((midRegs P k κ).op1 .out E₀ᵀ * (1 - RsMid P k κ π lam s)) :=
  ((tagBlockProj_commute (midTagProjData P k κ).tagP (midTagProjData P k κ).tagP_commute_tagP
    sitesOut W fun i _ =>
      ((midTagProjData P k κ).tagP_commute_op1 i .out E₀ᵀ).symm).symm).mul_right
    ((Commute.one_right _).sub_right
      (weightRAt_commute_of_commute (midRegs P k κ) (slotSet P (!π)) (midTagProjData P k κ) .out s lam
        (fun i => (tagBlockProj_commute (midTagProjData P k κ).tagP (midTagProjData P k κ).tagP_commute_tagP
          sitesOut W fun j _ => ((midTagProjData P k κ).tagP_commute_tagC j i).symm).symm)
        (fun addr M => (tagBlockProj_commute (midTagProjData P k κ).tagP (midTagProjData P k κ).tagP_commute_tagP
          sitesOut W fun j _ => ((midTagProjData P k κ).tagP_commute_op1 j addr M).symm).symm)))

set_option maxHeartbeats 400000 in
private theorem first_term_slice_le {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (hPB : PortBound)
    {π : Bool} {s : Fin P.L} {sitesOut sitesRet : Finset (Fin P.L)}
    (hsitesRet : sitesRet = (slotSet P (!π)).filter (· < s))
    (hdisj : Disjoint sitesOut sitesRet) (a mMax : ℕ) (hm : mMax ≤ 2 * 4 ^ k)
    {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1)
    (y : MidCfg P k κ → ℂ) {U W : Finset (Fin P.L)}
    (hUsub : U ⊆ sitesRet) (hUcard : U.card ≤ mMax) (hWsub : W ⊆ sitesOut) :
    let G := midJointSectorProj P k κ a sitesOut
    let op := (midRegs P k κ).op1 .out E₀ᵀ * (1 - RsMid P k κ π lam s)
    let projC := tagBlockProj (midTagProjData P k κ).tagC (midTagProjData P k κ).tagC_commute_tagC
      sitesRet
    let projP := tagBlockProj (midTagProjData P k κ).tagP (midTagProjData P k κ).tagP_commute_tagP
      sitesOut
    ∑ t ∈ W, ∑ ω'' ∈ Finset.univ.filter (fun ω'' : RestCfg P k κ =>
        sitesRet.filter (fun i => isSlotTagC P i (ω''.2.2 i)) = U ∧
        insert t (sitesOut.filter (fun j => isSlotTagP P j (ω''.2.2 j))) = W),
        ‖(braPair P k κ t *ᵥ (op *ᵥ (G *ᵥ ((projC U * projP W) *ᵥ y)))) ω''‖ ^ 2 ≤
      9 * (lam + (a : ℝ) / (4 : ℝ) ^ k) * ∑ ω' : MidCfg P k κ, ‖((projC U * projP W) *ᵥ y) ω'‖ ^ 2 := by
  intro G op projC projP
  have hprojC_comm_G : Commute (projC U) G := first_term_projC_comm_G P sitesOut sitesRet U a
  have hprojP_comm_G : Commute (projP W) G := first_term_projP_comm_G P sitesOut W a
  have hprojC_mul_projP_comm : Commute (projC U) (projP W) :=
    first_term_projC_comm_projP P sitesOut sitesRet U W
  have hUW : Disjoint U W := (hdisj.mono hWsub hUsub).symm
  let eU : Fin U.card ≃ ↥U := U.equivFin.symm
  let m := U.card
  let Spec := LAppFirstTermAux.sliceSpec (k := k) P κ U W
  letI : Fintype Spec := by dsimp [Spec, LAppFirstTermAux.sliceSpec]; infer_instance
  letI : DecidableEq Spec := Classical.decEq _
  let goodSpec : Spec → Prop := fun e =>
    (∀ l : Fin P.L, (hl : l ∈ sitesRet \ U) →
      isSlotTagC P l (e.2.2.2 ⟨l, fun hu => by
        rcases Finset.mem_union.mp hu with hu' | hw'
        · exact (Finset.mem_sdiff.mp hl).2 hu'
        · exact Finset.disjoint_left.mp hdisj (hWsub hw') (Finset.mem_sdiff.mp hl).1⟩) = false) ∧
    (∀ l : Fin P.L, (hl : l ∈ sitesOut \ W) →
      isSlotTagP P l (e.2.2.2 ⟨l, fun hu => by
        rcases Finset.mem_union.mp hu with hu' | hw'
        · exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp hl).1 (hUsub hu')
        · exact (Finset.mem_sdiff.mp hl).2 hw'⟩) = false)
  letI : DecidablePred goodSpec := Classical.decPred _
  set yUW : MidCfg P k κ → ℂ := (projC U * projP W) *ᵥ y
  have hPy : projP W *ᵥ yUW = yUW := by
    simp only [yUW, Matrix.mulVec_mulVec]
    rw [show projP W * (projC U * projP W) = projC U * (projP W * projP W) by
        rw [← Matrix.mul_assoc, hprojC_mul_projP_comm.symm.eq, Matrix.mul_assoc],
      tagBlockProj_mul_self (midTagProjData P k κ).tagP (midTagProjData P k κ).tagP_mul_self]
  have hCy : projC U *ᵥ yUW = yUW := by
    simp only [yUW, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    rw [tagBlockProj_mul_self (midTagProjData P k κ).tagC (midTagProjData P k κ).tagC_mul_self]
  have hM_norm := first_term_slice_norm_bound ↥W hPB (a := a) hUcard hm hl0 hl1 hE
  have hfiber : ∀ e : Spec,
      ∑ q : HoleIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) m,
        ‖(braPair P k κ q.1.1.1 *ᵥ (op *ᵥ (G *ᵥ yUW)))
          (LAppFirstTermAux.psiSlice P eU e q)‖ ^ 2 ≤
      9 * (lam + (a : ℝ) / (4 : ℝ) ^ k) *
        ∑ p : FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) m,
          ‖yUW (LAppFirstTermAux.phiSlice P eU e p)‖ ^ 2 :=
    fun e => first_term_fiber_le P hsitesRet hUsub hWsub hUW eU e a hl0 E₀ yUW hPy hCy
      hprojC_comm_G hprojP_comm_G hM_norm
  have hL_eq : ∑ t ∈ W, ∑ ω'' ∈ Finset.univ.filter (fun ω'' : RestCfg P k κ =>
        sitesRet.filter (fun i => isSlotTagC P i (ω''.2.2 i)) = U ∧
        insert t (sitesOut.filter (fun j => isSlotTagP P j (ω''.2.2 j))) = W),
        ‖(braPair P k κ t *ᵥ (op *ᵥ (G *ᵥ yUW))) ω''‖ ^ 2 =
      ∑ e ∈ Finset.univ.filter goodSpec,
        ∑ q : HoleIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) m,
          ‖(braPair P k κ q.1.1.1 *ᵥ (op *ᵥ (G *ᵥ yUW)))
            (LAppFirstTermAux.psiSlice P eU e q)‖ ^ 2 :=
    first_term_slice_L_eq P hdisj hUsub hWsub hUW eU goodSpec (fun _ => Iff.rfl)
      (fun t ω'' => ‖(braPair P k κ t *ᵥ (op *ᵥ (G *ᵥ yUW))) ω''‖ ^ 2)
      (fun t _ ω'' hne => by
        have hz : (braPair P k κ t *ᵥ (op *ᵥ (G *ᵥ yUW))) ω'' = 0 := by
          rw [Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun ω' _ => by simp [braPair, hne]
        dsimp only
        rw [hz, norm_zero, zero_pow two_ne_zero])
  have hR_le : ∑ e ∈ Finset.univ.filter goodSpec,
        ∑ p : FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) m,
          ‖yUW (LAppFirstTermAux.phiSlice P eU e p)‖ ^ 2 ≤
      ∑ ω' : MidCfg P k κ, ‖yUW ω'‖ ^ 2 :=
    first_term_slice_R_le P hUW eU goodSpec yUW
  have h2 : ∑ e ∈ Finset.univ.filter goodSpec,
        ∑ q : HoleIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) m,
          ‖(braPair P k κ q.1.1.1 *ᵥ (op *ᵥ (G *ᵥ yUW)))
            (LAppFirstTermAux.psiSlice P eU e q)‖ ^ 2 ≤
      ∑ e ∈ Finset.univ.filter goodSpec,
        9 * (lam + (a : ℝ) / (4 : ℝ) ^ k) *
          ∑ p : FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) m,
            ‖yUW (LAppFirstTermAux.phiSlice P eU e p)‖ ^ 2 :=
    Finset.sum_le_sum fun e _ => hfiber e
  have h3 : ∑ e ∈ Finset.univ.filter goodSpec,
        9 * (lam + (a : ℝ) / (4 : ℝ) ^ k) *
          ∑ p : FullIdx ↥W (TC.Dat k × TC.Dat k) × TensorPower (TC.Dat k) m,
            ‖yUW (LAppFirstTermAux.phiSlice P eU e p)‖ ^ 2 ≤
      9 * (lam + (a : ℝ) / (4 : ℝ) ^ k) * ∑ ω' : MidCfg P k κ, ‖yUW ω'‖ ^ 2 := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hR_le (mul_nonneg (by norm_num) (add_nonneg hl0 (div_nonneg (Nat.cast_nonneg a) (pow_nonneg (by norm_num) k))))
  exact hL_eq.trans_le (h2.trans h3)


set_option maxHeartbeats 400000 in
private theorem first_term_y_norm_le {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} [Fintype κ] [DecidableEq κ] {sitesOut sitesRet : Finset (Fin P.L)}
    (hdisj : Disjoint sitesOut sitesRet) (a mMax : ℕ) (x : MidCfg P k κ → ℂ) :
    ∑ ω' : MidCfg P k κ, ‖((midJointSectorProj P k κ a sitesOut *
      retCountLEProj P k κ sitesRet mMax) *ᵥ x) ω'‖ ^ 2 ≤
      ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
  let G := midJointSectorProj P k κ a sitesOut
  let C := retCountLEProj P k κ sitesRet mMax
  let y := (G * C) *ᵥ x
  have hCG : Commute G C := midJointSectorProj_commute_retCountLEProj P hdisj a mMax
  have hGh : G.IsHermitian := by
    rw [show G = midJointSectorProj P k κ a sitesOut from rfl, midJointSectorProj,
      Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_one,
      ((envJointSites P k κ).sectorProj_isHermitian false a sitesOut).eq]
  have hGG : G * G = G := by
    simp only [G, midJointSectorProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      SiteFamily.sectorProj_mul_self]
  have hCh : C.IsHermitian := retCountLEProj_isHermitian P sitesRet mMax
  have hCC : C * C = C := retCountLEProj_mul_self P sitesRet mMax
  have hGCh : (G * C).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hCh.eq, hGh.eq, hCG.symm.eq]
  have hGC2 : (G * C) * (G * C) = G * C := by
    calc G * C * (G * C) = G * (C * G) * C := by simp only [Matrix.mul_assoc]
      _ = G * (G * C) * C := by rw [hCG.symm.eq]
      _ = (G * G) * (C * C) := by simp only [Matrix.mul_assoc]
      _ = G * C := by rw [hGG, hCC]
  have hle : G * C ≤ ((1 : ℝ) : ℂ) • (1 : CMatrix (MidCfg P k κ)) := by
    simpa only [Complex.ofReal_one, one_smul] using TC.isProj_le_one hGCh hGC2
  have h1 := TC.re_dotProduct_mulVec_le_of_le hle x
  have hL : (star x ⬝ᵥ ((G * C) *ᵥ x)).re = ∑ ω', ‖y ω'‖ ^ 2 := by
    have : star x ⬝ᵥ ((G * C) *ᵥ x) = star y ⬝ᵥ y := by
      calc star x ⬝ᵥ ((G * C) *ᵥ x) = star x ⬝ᵥ (((G * C)ᴴ * (G * C)) *ᵥ x) := by rw [hGCh.eq, hGC2]
        _ = star y ⬝ᵥ y := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [this, dotProduct, Complex.re_sum]
    exact Finset.sum_congr rfl fun ω' _ => by
      simp only [Pi.star_apply, ← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
  rw [hL, one_mul] at h1
  exact h1

set_option maxHeartbeats 400000 in
private theorem first_term_bra_eq {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} [Fintype κ] [DecidableEq κ] {π : Bool} {s : Fin P.L}
    {sitesOut sitesRet : Finset (Fin P.L)} (hdisj : Disjoint sitesOut sitesRet)
    (a mMax : ℕ) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (x : MidCfg P k κ → ℂ)
    (t : Fin P.L) (ht : t ∈ sitesOut) (ω'' : RestCfg P k κ) :
    let G := midJointSectorProj P k κ a sitesOut
    let C := retCountLEProj P k κ sitesRet mMax
    let y := (G * C) *ᵥ x
    let op := (midRegs P k κ).op1 .out E₀ᵀ * (1 - RsMid P k κ π lam s)
    let US := sitesRet.powerset.filter (fun U => U.card ≤ mMax)
    let projC := tagBlockProj (midTagProjData P k κ).tagC (midTagProjData P k κ).tagC_commute_tagC sitesRet
    let projP := tagBlockProj (midTagProjData P k κ).tagP (midTagProjData P k κ).tagP_commute_tagP sitesOut
    (braPair P k κ t *ᵥ (op *ᵥ y)) ω'' =
      let U := sitesRet.filter (fun i => isSlotTagC P i (ω''.2.2 i))
      let W := insert t (sitesOut.filter (fun j => isSlotTagP P j (ω''.2.2 j)))
      if U ∈ US then
        (braPair P k κ t *ᵥ (op *ᵥ (G *ᵥ ((projC U * projP W) *ᵥ y)))) ω''
      else 0 := by
  intro G C y op US projC projP
  let z := op *ᵥ y
  have hprojC_comm_op : ∀ U, Commute (projC U) op := fun U =>
    first_term_projC_comm_op P π s lam sitesRet U E₀
  have hprojP_comm_op : ∀ W, Commute (projP W) op := fun W =>
    first_term_projP_comm_op P π s lam sitesOut W E₀
  have hprojC_comm_G : ∀ U, Commute (projC U) G := fun U =>
    first_term_projC_comm_G P sitesOut sitesRet U a
  have hprojP_comm_G : ∀ W, Commute (projP W) G := fun W =>
    first_term_projP_comm_G P sitesOut W a
  have hprojC_mul_projP_comm : ∀ U W, Commute (projC U) (projP W) := fun U W =>
    first_term_projC_comm_projP P sitesOut sitesRet U W
  set U := sitesRet.filter (fun i => isSlotTagC P i (ω''.2.2 i))
  set W := insert t (sitesOut.filter (fun j => isSlotTagP P j (ω''.2.2 j)))
  have hW_mem : W ∈ sitesOut.powerset := Finset.mem_powerset.mpr
    (Finset.insert_subset ht (Finset.filter_subset _ _))
  have hbra_proj : ∀ (v : MidCfg P k κ → ℂ),
      (braPair P k κ t *ᵥ v) ω'' = (braPair P k κ t *ᵥ ((projC U * projP W) *ᵥ v)) ω'' := by
    intro v
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases hb : braPair P k κ t ω'' ω' = 0
    · simp [hb]
    · simp only [braPair, Matrix.of_apply] at hb
      have hcond : ω''.1 = ω'.1.2 ∧
          ω''.2.1 = (ω'.2.1.1, ω'.2.1.2.2) ∧
          ω''.2.2 t = none ∧
          Function.update ω'.2.2 t none = ω''.2.2 ∧
          ω'.2.2 t = some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1)) := by
        by_contra hc; exact hb (if_neg hc)
      obtain ⟨_, _, hnone, hupd, htag⟩ := hcond
      have hC_eq : sitesRet.filter (fun i => isSlotTagC P i (ω'.2.2 i)) = U :=
        Finset.filter_congr fun i hi => by
          have hit : i ≠ t := fun h => Finset.disjoint_left.mp hdisj (h ▸ ht) hi
          rw [← hupd, Function.update_of_ne hit]
      have hP_eq : sitesOut.filter (fun j => isSlotTagP P j (ω'.2.2 j)) = W := by
        ext j; simp only [W, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hjO, hjP⟩
          by_cases hjt : j = t
          · exact Or.inl hjt
          · exact Or.inr ⟨hjO, by rw [← hupd, Function.update_of_ne hjt]; exact hjP⟩
        · rintro (h | ⟨hjO, hjP⟩)
          · subst h; exact ⟨ht, (isSlotTagP_eq_true_iff P j _).mpr ⟨_, _, htag⟩⟩
          · have hjt : j ≠ t := fun h => by subst h; simp [hnone, isSlotTagP] at hjP
            exact ⟨hjO, by rw [← hupd, Function.update_of_ne hjt] at hjP; exact hjP⟩
      have hCU_ω' : ((projC U * projP W) *ᵥ v) ω' = v ω' := by
        have h1 : projC U = Matrix.diagonal fun ω =>
            if sitesRet.filter (fun i => isSlotTagC P i (ω.2.2 i)) = U then 1 else 0 :=
          tagBlockProj_tagCProjMid_eq_diag P sitesRet (Finset.filter_subset _ _)
        have h2 : projP W = Matrix.diagonal fun ω =>
            if sitesOut.filter (fun j => isSlotTagP P j (ω.2.2 j)) = W then 1 else 0 :=
          tagBlockProj_tagPProjMid_eq_diag P sitesOut (Finset.mem_powerset.mp hW_mem)
        rw [h1, h2, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal,
          if_pos hC_eq, if_pos hP_eq, mul_one, one_mul]
      change braPair P k κ t ω'' ω' * v ω' = braPair P k κ t ω'' ω' * ((projC U * projP W) *ᵥ v) ω'
      rw [hCU_ω']
  have hcomm_y : ∀ U' W', (projC U' * projP W') *ᵥ z = op *ᵥ (G *ᵥ ((projC U' * projP W') *ᵥ y)) := by
    intro U' W'
    have hyG : G *ᵥ y = y := by
      simp only [y, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        show G * G = G by simp only [G, midJointSectorProj, ← Matrix.mul_kronecker_mul,
          Matrix.mul_one, SiteFamily.sectorProj_mul_self]]
    have h1 : Commute (projC U' * projP W') op := (hprojC_comm_op U').mul_left (hprojP_comm_op W')
    have h2 : Commute (projC U' * projP W') G := (hprojC_comm_G U').mul_left (hprojP_comm_G W')
    calc (projC U' * projP W') *ᵥ z
        = ((projC U' * projP W') * op) *ᵥ (G *ᵥ y) := by rw [hyG, Matrix.mulVec_mulVec]
      _ = (op * (projC U' * projP W')) *ᵥ (G *ᵥ y) := by rw [h1.eq]
      _ = (op * ((projC U' * projP W') * G)) *ᵥ y := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (op * (G * (projC U' * projP W'))) *ᵥ y := by rw [h2.eq]
      _ = op *ᵥ (G *ᵥ ((projC U' * projP W') *ᵥ y)) := by simp only [Matrix.mulVec_mulVec]
  rw [hbra_proj z, hcomm_y U W]
  by_cases hU : U ∈ US
  · rw [if_pos hU]
  · rw [if_neg hU]
    have hcard_gt : ¬ U.card ≤ mMax := fun hc =>
      hU (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hc⟩)
    have h0 : projC U * C = 0 := by
      change projC U * retCountLEProj P k κ sitesRet mMax = 0
      rw [retCountLEProj_eq_sum_tagBlockProj]
      rw [Matrix.mul_sum]
      exact Finset.sum_eq_zero fun U' hU' =>
        tagBlockProj_mul_of_ne (midTagProjData P k κ).tagC (midTagProjData P k κ).tagC_mul_self
          (midTagProjData P k κ).tagC_commute_tagC
          (Finset.filter_subset _ _) (Finset.mem_powerset.mp (Finset.mem_filter.mp hU').1)
          (fun heq => hU (heq ▸ hU'))
    have hy0 : (projC U * projP W) *ᵥ y = 0 := by
      simp only [y, Matrix.mulVec_mulVec]
      have hCG : Commute G C := midJointSectorProj_commute_retCountLEProj P hdisj a mMax
      rw [show projC U * projP W * (G * C) = projP W * (G * (projC U * C)) by
        calc projC U * projP W * (G * C) = projP W * (projC U * G) * C := by
              rw [(hprojC_mul_projP_comm U W).eq]; simp only [Matrix.mul_assoc]
          _ = projP W * (G * (projC U * C)) := by rw [(hprojC_comm_G U).eq]; simp only [Matrix.mul_assoc],
        h0, Matrix.mul_zero, Matrix.mul_zero, Matrix.zero_mulVec]
    simp [hy0]

set_option maxHeartbeats 400000 in
private theorem first_term_sum_y_le {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} [Fintype κ] [DecidableEq κ] (sitesOut sitesRet : Finset (Fin P.L))
    (US : Finset (Finset (Fin P.L))) (hUS : ∀ U ∈ US, U ⊆ sitesRet)
    (y : MidCfg P k κ → ℂ) :
    let projC := tagBlockProj (midTagProjData P k κ).tagC (midTagProjData P k κ).tagC_commute_tagC sitesRet
    let projP := tagBlockProj (midTagProjData P k κ).tagP (midTagProjData P k κ).tagP_commute_tagP sitesOut
    ∑ U ∈ US, ∑ W ∈ sitesOut.powerset,
      ∑ ω' : MidCfg P k κ, ‖((projC U * projP W) *ᵥ y) ω'‖ ^ 2 ≤
      ∑ ω' : MidCfg P k κ, ‖y ω'‖ ^ 2 := by
  intro projC projP
  have hC_diag : ∀ U ∈ US, projC U =
      Matrix.diagonal fun ω' : MidCfg P k κ =>
        if sitesRet.filter (fun i => isSlotTagC P i (ω'.2.2 i)) = U then 1 else 0 :=
    fun U hU => tagBlockProj_tagCProjMid_eq_diag P sitesRet (hUS U hU)
  have hP_diag : ∀ W ∈ sitesOut.powerset, projP W =
      Matrix.diagonal fun ω' : MidCfg P k κ =>
        if sitesOut.filter (fun j => isSlotTagP P j (ω'.2.2 j)) = W then 1 else 0 :=
    fun W hW => tagBlockProj_tagPProjMid_eq_diag P sitesOut (Finset.mem_powerset.mp hW)
  calc ∑ U ∈ US, ∑ W ∈ sitesOut.powerset, ∑ ω' : MidCfg P k κ, ‖((projC U * projP W) *ᵥ y) ω'‖ ^ 2
      = ∑ ω' : MidCfg P k κ, ∑ U ∈ US, ∑ W ∈ sitesOut.powerset, ‖((projC U * projP W) *ᵥ y) ω'‖ ^ 2 := by
        conv_lhs => arg 2; ext U; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ ≤ ∑ ω' : MidCfg P k κ, ‖y ω'‖ ^ 2 := Finset.sum_le_sum fun ω' _ => by
        set U₀ := sitesRet.filter (fun i => isSlotTagC P i (ω'.2.2 i))
        set W₀ := sitesOut.filter (fun j => isSlotTagP P j (ω'.2.2 j))
        have hval : ∀ U ∈ US, ∀ W ∈ sitesOut.powerset,
            ‖((projC U * projP W) *ᵥ y) ω'‖ ^ 2 =
              if U = U₀ ∧ W = W₀ then ‖y ω'‖ ^ 2 else 0 := fun U hU W hW => by
          rw [hC_diag U hU, hP_diag W hW, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
          by_cases h1 : U = U₀
          · by_cases h2 : W = W₀
            · subst h1; subst h2; simp [U₀, W₀]
            · simp [h1, h2, W₀, Ne.symm h2]
          · simp [h1, U₀, Ne.symm h1]
        calc ∑ U ∈ US, ∑ W ∈ sitesOut.powerset, ‖((projC U * projP W) *ᵥ y) ω'‖ ^ 2
            = ∑ U ∈ US, ∑ W ∈ sitesOut.powerset, if U = U₀ ∧ W = W₀ then ‖y ω'‖ ^ 2 else 0 :=
              Finset.sum_congr rfl fun U hU => Finset.sum_congr rfl fun W hW => hval U hU W hW
          _ ≤ ‖y ω'‖ ^ 2 := by
              by_cases hU₀ : U₀ ∈ US
              · have hW₀ : W₀ ∈ sitesOut.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
                rw [Finset.sum_eq_single U₀
                  (fun U _ hU => Finset.sum_eq_zero fun W _ => if_neg fun h => hU h.1)
                  (fun h => absurd hU₀ h),
                  Finset.sum_eq_single W₀ (fun W _ hW => if_neg fun h => hW h.2)
                    (fun h => absurd hW₀ h), if_pos ⟨rfl, rfl⟩]
              · rw [Finset.sum_eq_zero fun U hU => Finset.sum_eq_zero fun W _ =>
                  if_neg (by intro h; exact hU₀ (h.1 ▸ hU))]
                exact sq_nonneg _

set_option maxHeartbeats 400000 in
/-- **Plan `first_term_le`** (`[L18]`, `weights.tex` line 157): on the sectors where the outward
joint list `sitesOut ⊆ slotSet P π` has first row at most `a` and at most `mMax ≤ 2 · 4^k`
earlier `C`-tagged returns occur before `s ∈ slotSet P (!π)`, for `0 ≤ λ ≤ 1` and any contraction
`E₀` (`‖E₀‖ ≤ 1`),
`∑_{t ∈ sitesOut} ‖braPair t *ᵥ (op1 .out E₀ᵀ *ᵥ ((1 − RsMid s) *ᵥ (G_out * retCountLE *ᵥ x)))‖²
  ≤ 9 (λ + a / 4^k) ‖x‖²`. -/
theorem first_term_le (hPB : PortBound) {π : Bool} {s : Fin P.L} (hs : s ∈ slotSet P (!π))
    {sitesOut : Finset (Fin P.L)} (hOut : sitesOut ⊆ slotSet P π) (a mMax : ℕ)
    (hm : mMax ≤ 2 * 4 ^ k) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1) (x : MidCfg P k κ → ℂ) :
    ∑ t ∈ sitesOut, ∑ ω'' : RestCfg P k κ,
        ‖(braPair P k κ t *ᵥ ((midRegs P k κ).op1 .out E₀ᵀ *ᵥ
          ((1 - RsMid P k κ π lam s) *ᵥ
            ((midJointSectorProj P k κ a sitesOut *
              retCountLEProj P k κ ((slotSet P (!π)).filter (· < s)) mMax) *ᵥ x)))) ω''‖ ^ 2 ≤
      9 * (lam + (a : ℝ) / (4 : ℝ) ^ k) * ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
  set sitesRet : Finset (Fin P.L) := (slotSet P (!π)).filter (· < s)
  have hdisj : Disjoint sitesOut sitesRet :=
    Finset.disjoint_left.mpr fun j hjO hjR =>
      ne_of_mem_slotSet_ne (by cases π <;> decide) (Finset.mem_filter.mp hjR).1 (hOut hjO) rfl
  set G := midJointSectorProj P k κ a sitesOut
  set C := retCountLEProj P k κ sitesRet mMax
  set y : MidCfg P k κ → ℂ := (G * C) *ᵥ x
  set op : CMatrix (MidCfg P k κ) := (midRegs P k κ).op1 .out E₀ᵀ * (1 - RsMid P k κ π lam s)
  set z : MidCfg P k κ → ℂ := op *ᵥ y
  have hz_eq : (midRegs P k κ).op1 .out E₀ᵀ *ᵥ ((1 - RsMid P k κ π lam s) *ᵥ y) = z := by
    simp only [z, op, Matrix.mulVec_mulVec]
  rw [hz_eq]
  set US : Finset (Finset (Fin P.L)) := sitesRet.powerset.filter (fun U => U.card ≤ mMax)
  let projC := tagBlockProj (midTagProjData P k κ).tagC (midTagProjData P k κ).tagC_commute_tagC sitesRet
  let projP := tagBlockProj (midTagProjData P k κ).tagP (midTagProjData P k κ).tagP_commute_tagP sitesOut
  have hy_norm_le : ∑ ω' : MidCfg P k κ, ‖y ω'‖ ^ 2 ≤ ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 :=
    first_term_y_norm_le P hdisj a mMax x
  have hbra_eq : ∀ t ∈ sitesOut, ∀ ω'' : RestCfg P k κ,
      (braPair P k κ t *ᵥ z) ω'' =
        let U := sitesRet.filter (fun i => isSlotTagC P i (ω''.2.2 i))
        let W := insert t (sitesOut.filter (fun j => isSlotTagP P j (ω''.2.2 j)))
        if U ∈ US then
          (braPair P k κ t *ᵥ (op *ᵥ (G *ᵥ ((projC U * projP W) *ᵥ y)))) ω''
        else 0 := fun t ht ω'' => first_term_bra_eq P hdisj a mMax lam E₀ x t ht ω''
  have hLHS_le : ∑ t ∈ sitesOut, ∑ ω'' : RestCfg P k κ, ‖(braPair P k κ t *ᵥ z) ω''‖ ^ 2 ≤
      ∑ U ∈ US, ∑ W ∈ sitesOut.powerset,
        ∑ t ∈ W, ∑ ω'' ∈ Finset.univ.filter (fun ω'' : RestCfg P k κ =>
          sitesRet.filter (fun i => isSlotTagC P i (ω''.2.2 i)) = U ∧
          insert t (sitesOut.filter (fun j => isSlotTagP P j (ω''.2.2 j))) = W),
          ‖(braPair P k κ t *ᵥ (op *ᵥ (G *ᵥ ((projC U * projP W) *ᵥ y)))) ω''‖ ^ 2 := by
    rw [first_term_LHS_eq P sitesOut sitesRet US (fun t ω'' => ‖(braPair P k κ t *ᵥ z) ω''‖ ^ 2)
      (fun t ht ω'' hU₀ => by
        have hb0 : (braPair P k κ t *ᵥ z) ω'' = 0 := by rw [hbra_eq t ht ω'', if_neg hU₀]
        dsimp only
        rw [hb0, norm_zero, zero_pow two_ne_zero])]
    apply le_of_eq
    apply Finset.sum_congr rfl; intro U hU
    apply Finset.sum_congr rfl; intro W hW
    apply Finset.sum_congr rfl; intro t ht
    apply Finset.sum_congr rfl; intro ω'' hω''
    have ⟨hUeq, hWeq⟩ := (Finset.mem_filter.mp hω'').2
    rw [hbra_eq t (Finset.mem_powerset.mp hW ht) ω'', hUeq, hWeq, if_pos hU]
  have hslice_le : ∀ U ∈ US, ∀ W ∈ sitesOut.powerset,
      ∑ t ∈ W, ∑ ω'' ∈ Finset.univ.filter (fun ω'' : RestCfg P k κ =>
          sitesRet.filter (fun i => isSlotTagC P i (ω''.2.2 i)) = U ∧
          insert t (sitesOut.filter (fun j => isSlotTagP P j (ω''.2.2 j))) = W),
          ‖(braPair P k κ t *ᵥ (op *ᵥ (G *ᵥ ((projC U * projP W) *ᵥ y)))) ω''‖ ^ 2 ≤
        9 * (lam + (a : ℝ) / (4 : ℝ) ^ k) * ∑ ω' : MidCfg P k κ, ‖((projC U * projP W) *ᵥ y) ω'‖ ^ 2 :=
    fun U hU W hW => first_term_slice_le P hPB rfl hdisj a mMax hm hl0 hl1 hE y
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1)
      (Finset.mem_filter.mp hU).2 (Finset.mem_powerset.mp hW)
  have hsum_y_le := first_term_sum_y_le P sitesOut sitesRet US
    (fun U hU => Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1) y
  have h2 := Finset.sum_le_sum fun U hU => Finset.sum_le_sum fun W hW => hslice_le U hU W hW
  have hc : 0 ≤ 9 * (lam + (a : ℝ) / (4 : ℝ) ^ k) :=
    mul_nonneg (by norm_num) (add_nonneg hl0 (div_nonneg (Nat.cast_nonneg a) (pow_nonneg (by norm_num) k)))
  have h3 : ∑ U ∈ US, ∑ W ∈ sitesOut.powerset,
        9 * (lam + (a : ℝ) / (4 : ℝ) ^ k) * ∑ ω' : MidCfg P k κ, ‖((projC U * projP W) *ᵥ y) ω'‖ ^ 2 ≤
      9 * (lam + (a : ℝ) / (4 : ℝ) ^ k) * ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
    simp_rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum_y_le.trans hy_norm_le) hc
  exact hLHS_le.trans (h2.trans h3)

end FirstTermMid

end

end Indefinite.LApp
