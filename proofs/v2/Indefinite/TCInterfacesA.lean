import Indefinite.LCFamily1
import Indefinite.LCWeights

/-!
# Regime-1 variations, corrections, generators and box derivatives (`TCInterfacesA`)

First, self-contained part of `TCInterfaces` (master plan Tier C outline, Part 5.1, row
`TCInterfaces`), containing the analytic and matrix lemmas.
Consumers import `Indefinite.TCInterfaces` only, which imports and re-exports this
file.

**Paper.**  Appendix B (`sections/force.tex`, `app:variation` and `sec:both`): in the regime-1
family, vary the terminal unitary pair of the returning box (`V` at `B` in order *first*, `U` at
`A` in order *second*) by `T_h ↦ T_h e^{iz(-1)^h H}` (`H ≠ I` a traceless Pauli), undo that
terminal rotation by the unitary correction `C_π`, and apply eq. `(backward)` (`LCBackward`).
Appendix F (`sections/unequal.tex`, `app:separate`): the same variation with two lists and
activation probability `r` at box `B`.

**Plan.**  Tier C outline Part 3.5, Part 5.1 row `TCInterfaces`, resolution R22
(`LowTest2` carries the full `BackwardData` fields); lower-bound outline D7, D9, D12, C13 and
§5.4 entry `LCInterfaces`; `Indefinite/LCFamily1.lean` (which delegates `uFlowOf` to
`TCInterfaces`).

## Conventions

* Order `π : Bool` is `false` = *first* (`A` then `B`, control `0`, `B` returns: `retBox false =
  true`) and `true` = *second* (`B` then `A`, control `1`, `A` returns: `retBox true = false`),
  matching `LC.orderCtrl`, `LC.retBox` and `LCScoreA`/`LAppTestsLow`.
* `lowPath0Rot`, `lowRetPair`, `lowCorrOut` and `lowCorr` match `LC.path0Rot`, `LC.retPair`,
  `LC.corr1Out` and `LC.corr1` (`LCScoreA`) as well as `LApp.path0RotLow`, `LApp.retPairLow` and
  `LApp.corrLow` (`LAppTestsLow`) **definitionally** (`rfl`), without importing `LCScore` or
  `LAppTestsLow`.
* Every definition and theorem here is polymorphic in the hidden-row index `κ` (instantiated at
  `κ = Dat k` in `TCInterfaces.LowTest2`).

## Main statements

The following eight lemmas cover continuity, differentiation and the parity calculation.


1. `continuous_lowDVA`, 2. `continuous_lowDVB`, 3. `lowDeriv_centered`,
4. `lowCorr_mem_unitaryGroup`, 5. `continuous_lowCorr`, 6. `lowCorr_mul_parityZ`,
7. `hasDerivAt_lowCorr_uFlowOf`, 8. `lowCorr_ideal_parity`.

## Proof routes

* `continuous_lowDVA`, `continuous_lowDVB`: split on `π`; use `continuous_const`,
  `LC.continuous_boxA1_iso`/`LC.continuous_boxB1_iso`, `LC.continuous_pair_get`,
  `Continuous.matrix_mul`, `Continuous.matrix_conjTranspose`, `Continuous.kroneckerMap` (or
  entrywise via `continuous_matrix`).
* `lowDeriv_centered`: for a traceless Pauli `H ≠ 0` (`LC.trace_pauli`), `LC.box1_centered` gives
  `Vᴴ ((outGen ⊗ₖ activeProj) * V) = 0`, hence `Vᴴ * dV = 0` after multiplying by `Complex.I`
  (`Matrix.smul_kronecker`, `Matrix.mul_smul`).  Then expand `LC.CenteredIns` entrywise via
  `LC.slotOp_apply`: at a returning slot `i`, `(slotOp i)ᴴ * slotOp dVA dVB i` sums over the
  intermediate target and label `(x', l)` to `(VAᴴ * dVA)` (or `(VBᴴ * dVB)`), which is `0`.
* `lowCorr_mem_unitaryGroup`: first show `lowPath0Rot S T ∈ unitaryGroup (Fin D) ℂ` by block
  algebra (`S.coreOp_mul_coreOp`, `S.conjTranspose_coreOp`, `Matrix.single_mul_single_same`,
  `Matrix.single_mul_single_of_ne`, `S.pathProj`, `(T.get h)ᴴ * T.get h = 1`), then
  `lowCorrOut S π θ ∈ unitaryGroup (Fin 2 × Fin D) ℂ` (orthogonal control projectors `|c⟩⟨c|` and
  `1 - |c⟩⟨c|`), then tensor with `1_{Ref k}` (`Matrix.mul_kronecker_mul`,
  `Matrix.conjTranspose_kronecker`).
* `continuous_lowCorr`: `continuous_matrix` (or `Continuous.kroneckerMap`), `LC.continuous_pair_get`,
  `continuous_fst`/`continuous_snd`.
* `lowCorr_mul_parityZ`: `S.Zh = S.qubitOp !![1, 0; 0, -1]`, `S.coreOp_mul_qubitOp`,
  `S.qubitOp_mul_coreOp`, `S.commute_Zh_pathProj` (diagonal `Fin 2` matrices commute), and
  `Matrix.mul_kronecker_mul`.
* `hasDerivAt_lowCorr_uFlowOf`: first prove the flow formula
  `lowCorr S π (uFlowOf π H t θ) = lowCorr S π θ * ((|c⟩⟨c| ⊗ (∑_h coreOp (single 0 0 1) (single h h 1) (pexp (pauli H) (flowSign h * t)) + (1 - pathProj 0)) + (1 - |c⟩⟨c|) ⊗ 1) ⊗ 1)`
  from `LC.rightFlow_get` and `S.coreOp_mul_coreOp`; differentiate entrywise via
  `LC.hasDerivAt_pexp_apply_zero` composed with `t ↦ LC.flowSign h * t`, and identify
  `S.Zh * S.coreOp (single 0 0 1) 1 (pauli H) = ∑_h flowSign h • S.coreOp (single 0 0 1) (single h h 1) (pauli H)`
  using `S.qubitOp_mul_coreOp` and `S.coreOp_add_mid`.
* `lowCorr_ideal_parity`: expand `LC.idealOut` via `LC.ideal_expect` into `idealBranch`; show that
  every corrected branch `(lowCorr S π θ)ᴴ *ᵥ idealBranch … (basisInput S π) ab` is fixed by
  `LC.parityX S` (as in `LCScore.ideal1_parityX_branch`: on path `0` input `|0, h', j⟩`, box `A`
  has `r = 1` so `idle` vanishes; all non-path-0 branches act as `1` on `h`, and on path `0` the
  correction `(lowCorr S π θ)ᴴ` cancels `V_h` / `U_h`, leaving amplitude independent of `h` with
  `h = h'`), so `(1 - parityX S)` annihilates every corrected branch.

Private helpers go in the namespace `Indefinite.TC.TCInterfacesAAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.TC

noncomputable section

/-! ### Returning-box flow `uFlowOf` (delegated from `LCFamily1`) -/

namespace TCInterfacesAAux

open TC LC

theorem single_self_conjTranspose {ι : Type*} [DecidableEq ι] (c : ι) :
    (Matrix.single c c (1 : ℂ))ᴴ = Matrix.single c c 1 := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]

theorem single_self_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι) :
    (Matrix.single c c (1 : ℂ)) * Matrix.single c c 1 = Matrix.single c c 1 := by
  rw [Matrix.single_mul_single_same, mul_one]

theorem single_self_mul_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι) :
    (Matrix.single c c (1 : ℂ)) * (1 - Matrix.single c c 1) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, single_self_mul_self, sub_self]

theorem one_sub_mul_single_self {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι) :
    (1 - Matrix.single c c (1 : ℂ)) * Matrix.single c c 1 = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, single_self_mul_self, sub_self]

theorem one_sub_single_self_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι) :
    (1 - Matrix.single c c (1 : ℂ)) * (1 - Matrix.single c c 1) = 1 - Matrix.single c c 1 := by
  rw [Matrix.mul_sub, Matrix.mul_one, one_sub_mul_single_self, sub_zero]

theorem single_one_mul_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b c d : ι} (h : b ≠ c) :
    Matrix.single a b (1 : ℂ) * Matrix.single c d 1 = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hcx : c = x
  · subst hcx
    simp [Matrix.single_apply, h]
  · simp [Matrix.single_apply, hcx]

theorem sum_single_fin2 :
    (Matrix.single (0 : Fin 2) 0 (1 : ℂ)) + Matrix.single 1 1 1 = (1 : CMatrix (Fin 2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem pauliZ_eq_sum_single :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) =
      (flowSign 0 : ℂ) • Matrix.single 0 0 1 + (flowSign 1 : ℂ) • Matrix.single 1 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flowSign_zero, flowSign_one]

theorem single_fin2_comm_pauliZ (h : Fin 2) :
    Matrix.single h h (1 : ℂ) * !![1, 0; 0, -1] = !![1, 0; 0, -1] * Matrix.single h h 1 := by
  fin_cases h <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.single_apply]

theorem continuous_coreOp {k D : ℕ} {Θ : Type*} [TopologicalSpace Θ] (S : Sectors k D)
    (P : Matrix Path Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    {A : Θ → Matrix (Dat k) (Dat k) ℂ} (hA : Continuous A) :
    Continuous fun θ => S.coreOp P Q (A θ) := by
  refine continuous_matrix fun i j => ?_
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨a, rfl⟩
  · rcases S.lvl_or_unusedLvl j with ⟨x', h', u', rfl⟩ | ⟨b, rfl⟩
    · simp only [Sectors.coreOp_apply_lvl_lvl]
      exact continuous_const.mul (continuous_const.mul ((continuous_apply u').comp
        ((continuous_apply u).comp hA)))
    · simp only [Sectors.coreOp_apply_unusedLvl_right]
      exact continuous_const
  · simp only [Sectors.coreOp_apply_unusedLvl_left]
    exact continuous_const

theorem continuous_kron_const {α β γ δ : Type*} {Θ : Type*} [TopologicalSpace Θ]
    {f : Θ → Matrix α γ ℂ} (hf : Continuous f) (B : Matrix β δ ℂ) :
    Continuous fun θ => f θ ⊗ₖ B := by
  refine continuous_matrix fun p q => ?_
  exact ((continuous_apply q.1).comp ((continuous_apply p.1).comp hf)).mul continuous_const

theorem continuous_const_kron {α β γ δ : Type*} {Θ : Type*} [TopologicalSpace Θ]
    (A : Matrix α γ ℂ) {g : Θ → Matrix β δ ℂ} (hg : Continuous g) :
    Continuous fun θ => A ⊗ₖ g θ := by
  refine continuous_matrix fun p q => ?_
  exact continuous_const.mul ((continuous_apply q.2).comp ((continuous_apply p.2).comp hg))

theorem continuous_outGen {k D : ℕ} (S : Sectors k D) (H : PIdx k) :
    Continuous fun T : Pair (Dat k) => outGen S T (pauli H) := by
  unfold outGen
  refine continuous_finsetSum _ fun h _ => ?_
  have hT : Continuous fun T : Pair (Dat k) => (T.get h : CMatrix (Dat k)) :=
    continuous_subtype_val.comp (continuous_pair_get h)
  exact continuous_coreOp S _ _
    (continuous_const.smul ((hT.matrix_mul continuous_const).matrix_mul hT.matrix_conjTranspose))

theorem slotOp_adj_mul_eq_zero {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (VA dVA : Matrix (Fin D × LA) (Fin D) ℂ) (VB dVB : Matrix (Fin D × LB) (Fin D) ℂ)
    (i : Fin P.L)
    (hA : P.pattern i = false → VAᴴ * dVA = 0)
    (hB : P.pattern i = true → VBᴴ * dVB = 0) :
    (slotOp P R VA VB i)ᴴ * slotOp P R dVA dVB i = 0 := by
  ext ω₁ ω₂
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hterm : ∀ ω' : Omega P R LA LB,
      (slotOp P R VA VB i)ᴴ ω₁ ω' * slotOp P R dVA dVB i ω' ω₂ =
        if ω₁.1.2 = ω₂.1.2 ∧ ω₁.2.1 = ω₂.2.1 ∧ ω₁.2.2 = ω₂.2.2 ∧
            ω'.1.2 = ω₁.1.2 ∧ ω'.2.1 = ω₁.2.1 ∧ Function.update ω'.2.2 i none = ω₁.2.2 then
          (ω'.2.2 i).elim 0 fun l =>
            star (P.slotKraus (krausOf VA) (krausOf VB) i l ω'.1.1 ω₁.1.1) *
              P.slotKraus (krausOf dVA) (krausOf dVB) i l ω'.1.1 ω₂.1.1
        else 0 := by
    intro ω'
    simp only [Matrix.conjTranspose_apply, slotOp_apply]
    by_cases h1 : ω'.1.2 = ω₁.1.2 ∧ ω'.2.1 = ω₁.2.1 ∧ Function.update ω'.2.2 i none = ω₁.2.2
    · by_cases h2 : ω'.1.2 = ω₂.1.2 ∧ ω'.2.1 = ω₂.2.1 ∧ Function.update ω'.2.2 i none = ω₂.2.2
      · have h12 : ω₁.1.2 = ω₂.1.2 ∧ ω₁.2.1 = ω₂.2.1 ∧ ω₁.2.2 = ω₂.2.2 :=
          ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2⟩
        rw [if_pos h1, if_pos h2, if_pos ⟨h12.1, h12.2.1, h12.2.2, h1.1, h1.2.1, h1.2.2⟩]
        cases ω'.2.2 i <;> simp
      · rw [if_pos h1, if_neg h2, mul_zero]
        split_ifs with hc
        · exact absurd ⟨hc.2.2.2.1.trans hc.1, hc.2.2.2.2.1.trans hc.2.1,
            hc.2.2.2.2.2.trans hc.2.2.1⟩ h2
        · rfl
    · rw [if_neg h1, star_zero, zero_mul]
      split_ifs with hc
      · exact absurd ⟨hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩ h1
      · rfl
  simp_rw [hterm]
  by_cases h12 : ω₁.1.2 = ω₂.1.2 ∧ ω₁.2.1 = ω₂.2.1 ∧ ω₁.2.2 = ω₂.2.2
  · by_cases hnone : ω₁.2.2 i = none
    · have hred :
          ∑ ω' : Omega P R LA LB,
            (if ω₁.1.2 = ω₂.1.2 ∧ ω₁.2.1 = ω₂.2.1 ∧ ω₁.2.2 = ω₂.2.2 ∧
                ω'.1.2 = ω₁.1.2 ∧ ω'.2.1 = ω₁.2.1 ∧ Function.update ω'.2.2 i none = ω₁.2.2 then
              (ω'.2.2 i).elim 0 fun l =>
                star (P.slotKraus (krausOf VA) (krausOf VB) i l ω'.1.1 ω₁.1.1) *
                  P.slotKraus (krausOf dVA) (krausOf dVB) i l ω'.1.1 ω₂.1.1
            else 0) =
          ∑ x' : Fin D, ∑ l : LA ⊕ LB,
            star (P.slotKraus (krausOf VA) (krausOf VB) i l x' ω₁.1.1) *
              P.slotKraus (krausOf dVA) (krausOf dVB) i l x' ω₂.1.1 := by
        simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.sum_eq_single ω₁.1.2]
        · rw [Finset.sum_eq_single ω₁.2.1]
          · let f : LA ⊕ LB → TC.Env P.L (LA ⊕ LB) := fun l => Function.update ω₁.2.2 i (some l)
            have hf_inj : Function.Injective f := by
              intro l₁ l₂ h
              have := congrFun h i
              simp [f] at this
              exact this
            have hsub :
                ∑ κ' : TC.Env P.L (LA ⊕ LB),
                  (if ω₁.1.2 = ω₂.1.2 ∧ ω₁.2.1 = ω₂.2.1 ∧ ω₁.2.2 = ω₂.2.2 ∧
                      ω₁.1.2 = ω₁.1.2 ∧ ω₁.2.1 = ω₁.2.1 ∧ Function.update κ' i none = ω₁.2.2 then
                    (κ' i).elim 0 fun l =>
                      star (P.slotKraus (krausOf VA) (krausOf VB) i l x' ω₁.1.1) *
                        P.slotKraus (krausOf dVA) (krausOf dVB) i l x' ω₂.1.1
                  else 0) =
                ∑ κ' ∈ Finset.univ.image f,
                  (if ω₁.1.2 = ω₂.1.2 ∧ ω₁.2.1 = ω₂.2.1 ∧ ω₁.2.2 = ω₂.2.2 ∧
                      ω₁.1.2 = ω₁.1.2 ∧ ω₁.2.1 = ω₁.2.1 ∧ Function.update κ' i none = ω₁.2.2 then
                    (κ' i).elim 0 fun l =>
                      star (P.slotKraus (krausOf VA) (krausOf VB) i l x' ω₁.1.1) *
                        P.slotKraus (krausOf dVA) (krausOf dVB) i l x' ω₂.1.1
                  else 0) := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun κ' _ hκ' => ?_
              split_ifs with hc
              · cases hl : κ' i with
                | none => rfl
                | some l =>
                  exfalso
                  refine hκ' (Finset.mem_image.2 ⟨l, Finset.mem_univ l, ?_⟩)
                  funext j
                  by_cases hj : j = i
                  · subst hj; simp [f, hl]
                  · have := congrFun hc.2.2.2.2.2 j
                    simp [f, hj] at this ⊢
                    exact this.symm
              · rfl
            rw [hsub, Finset.sum_image (fun l₁ _ l₂ _ h => hf_inj h)]
            have hnone₂ : ω₂.2.2 i = none := h12.2.2.symm ▸ hnone
            refine Finset.sum_congr rfl fun l _ => ?_
            simp [h12, hnone₂, f]
          · intro r' _ hr'
            exact Finset.sum_eq_zero fun κ' _ => if_neg fun hc => hr' hc.2.2.2.2.1
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro m' _ hm'
          exact Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun κ' _ =>
            if_neg fun hc => hm' hc.2.2.2.1
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hred, Finset.sum_comm, Fintype.sum_sum_type]
      cases hpat : P.pattern i
      · simp only [Protocol.slotKraus, hpat, Protocol.boxKraus_false_inl,
          Protocol.boxKraus_false_inr, Matrix.zero_apply, star_zero, zero_mul,
          Finset.sum_const_zero, add_zero]
        have heq : ∑ l : LA, ∑ x' : Fin D,
              star (krausOf VA l x' ω₁.1.1) * krausOf dVA l x' ω₂.1.1 =
            (VAᴴ * dVA) ω₁.1.1 ω₂.1.1 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
          simp [Matrix.conjTranspose_apply, krausOf_apply]
        rw [heq, hA hpat, Matrix.zero_apply]
      · simp only [Protocol.slotKraus, hpat, Protocol.boxKraus_true_inl,
          Protocol.boxKraus_true_inr, Matrix.zero_apply, star_zero, zero_mul,
          Finset.sum_const_zero, zero_add]
        have heq : ∑ l : LB, ∑ x' : Fin D,
              star (krausOf VB l x' ω₁.1.1) * krausOf dVB l x' ω₂.1.1 =
            (VBᴴ * dVB) ω₁.1.1 ω₂.1.1 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
          simp [Matrix.conjTranspose_apply, krausOf_apply]
        rw [heq, hB hpat, Matrix.zero_apply]
    · refine Finset.sum_eq_zero fun ω' _ => ?_
      split_ifs with hc
      · exfalso
        have := congrFun hc.2.2.2.2.2 i
        simp only [Function.update_self] at this
        exact hnone this.symm
      · rfl
  · refine Finset.sum_eq_zero fun ω' _ => ?_
    rw [if_neg (fun hc => h12 ⟨hc.1, hc.2.1, hc.2.2.1⟩)]

end TCInterfacesAAux

section Flow

variable {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **The returning-box flow** of order `π` (LC D9, FL-18; delegated from `LCFamily1`): in order
*first* (`π = false`, `B` returns) it varies `V` at box `B` (`LC.vFlow`); in order *second*
(`π = true`, `A` returns) it varies `U` at box `A` (`LC.uFlow`). -/
def uFlowOf (π : Bool) (H : LC.PIdx k) (z : ℝ) : LC.Theta1 k κ → LC.Theta1 k κ :=
  if π then LC.uFlow H z else LC.vFlow H z

@[simp] theorem uFlowOf_false (H : LC.PIdx k) (z : ℝ) :
    uFlowOf (κ := κ) false H z = LC.vFlow H z :=
  rfl

@[simp] theorem uFlowOf_true (H : LC.PIdx k) (z : ℝ) :
    uFlowOf (κ := κ) true H z = LC.uFlow H z :=
  rfl

theorem uFlowOf_mp (π : Bool) (H : LC.PIdx k) (z : ℝ) :
    MeasurePreserving (uFlowOf (κ := κ) π H z) (LC.mu1 k κ) (LC.mu1 k κ) := by
  cases π
  · exact LC.vFlow_mp H z
  · exact LC.uFlow_mp H z

theorem uFlowOf_zero (π : Bool) (H : LC.PIdx k) : uFlowOf (κ := κ) π H 0 = id := by
  cases π
  · exact LC.vFlow_zero H
  · exact LC.uFlow_zero H

theorem uFlowOf_add (π : Bool) (H : LC.PIdx k) (z w : ℝ) :
    uFlowOf (κ := κ) π H (z + w) = uFlowOf π H z ∘ uFlowOf π H w := by
  cases π
  · exact LC.vFlow_add H z w
  · exact LC.uFlow_add H z w

theorem continuous_uFlowOf (π : Bool) (H : LC.PIdx k) :
    Continuous fun q : ℝ × LC.Theta1 k κ => uFlowOf π H q.1 q.2 := by
  cases π
  · exact LC.continuous_vFlow H
  · exact LC.continuous_uFlow H

end Flow

/-! ### Box derivatives along `uFlowOf` -/

section BoxDerivs

variable {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Derivative of box `A`'s isometry along `uFlowOf π H` at `t = 0`: `(i outGen(U, H) ⊗ P_act) V_A`
when `A` returns (`π = true`), and `0` when `B` returns (`π = false`). -/
def lowDVA (S : Sectors k D) (pA ηA : ℝ) (π : Bool) (H : LC.PIdx k) (θ : LC.Theta1 k κ) :
    Matrix (Fin D × LC.Lab1 k κ) (Fin D) ℂ :=
  if π then
    ((Complex.I • LC.outGen S θ.UA (LC.pauli H)) ⊗ₖ
      (LC.activeProj : CMatrix (LC.Lab1 k κ))) * (LC.boxA1 S pA ηA θ).iso
  else 0

/-- Derivative of box `B`'s isometry along `uFlowOf π H` at `t = 0`: `0` when `A` returns
(`π = true`), and `(i outGen(V, H) ⊗ P_act) V_B` when `B` returns (`π = false`). -/
def lowDVB (S : Sectors k D) (pB ηB r : ℝ) (π : Bool) (H : LC.PIdx k) (θ : LC.Theta1 k κ) :
    Matrix (Fin D × LC.Lab1 k κ) (Fin D) ℂ :=
  if π then 0
  else
    ((Complex.I • LC.outGen S θ.VB (LC.pauli H)) ⊗ₖ
      (LC.activeProj : CMatrix (LC.Lab1 k κ))) * (LC.boxB1 S pB ηB r θ).iso

theorem hasDerivAt_boxA1_uFlowOf (S : Sectors k D) (pA ηA : ℝ) (π : Bool) (H : LC.PIdx k)
    (θ : LC.Theta1 k κ) (p : Fin D × LC.Lab1 k κ) (y : Fin D) :
    HasDerivAt (fun t : ℝ => (LC.boxA1 S pA ηA (uFlowOf π H t θ)).iso p y)
      (lowDVA S pA ηA π H θ p y) 0 := by
  cases π
  · simpa [lowDVA] using hasDerivAt_const (0 : ℝ) ((LC.boxA1 S pA ηA θ).iso p y)
  · exact LC.hasDerivAt_iso_box1_rightFlow S pA ηA 1 θ.Xh θ.Zh θ.UA (LC.pauli H)
      (LC.pauli_isHermitian H) (LC.pauli_mul_self H) p y

theorem hasDerivAt_boxB1_uFlowOf (S : Sectors k D) (pB ηB r : ℝ) (π : Bool) (H : LC.PIdx k)
    (θ : LC.Theta1 k κ) (p : Fin D × LC.Lab1 k κ) (y : Fin D) :
    HasDerivAt (fun t : ℝ => (LC.boxB1 S pB ηB r (uFlowOf π H t θ)).iso p y)
      (lowDVB S pB ηB r π H θ p y) 0 := by
  cases π
  · exact LC.hasDerivAt_iso_box1_rightFlow S pB ηB r θ.Yh
      (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB (LC.pauli H)
      (LC.pauli_isHermitian H) (LC.pauli_mul_self H) p y
  · simpa [lowDVB] using hasDerivAt_const (0 : ℝ) ((LC.boxB1 S pB ηB r θ).iso p y)

theorem continuous_lowDVA (S : Sectors k D) (pA ηA : ℝ) (π : Bool) (H : LC.PIdx k) :
    Continuous (lowDVA (κ := κ) S pA ηA π H) := by
  cases π
  · exact continuous_const
  · change Continuous fun θ : LC.Theta1 k κ =>
      ((Complex.I • LC.outGen S θ.UA (LC.pauli H)) ⊗ₖ
        (LC.activeProj : CMatrix (LC.Lab1 k κ))) * (LC.boxA1 S pA ηA θ).iso
    have hgen : Continuous fun θ : LC.Theta1 k κ =>
        Complex.I • LC.outGen S θ.UA (LC.pauli H) :=
      continuous_const.smul ((TCInterfacesAAux.continuous_outGen S H).comp continuous_snd.fst)
    exact (TCInterfacesAAux.continuous_kron_const hgen _).matrix_mul
      (LC.continuous_boxA1_iso S pA ηA)

theorem continuous_lowDVB (S : Sectors k D) (pB ηB r : ℝ) (π : Bool) (H : LC.PIdx k) :
    Continuous (lowDVB (κ := κ) S pB ηB r π H) := by
  cases π
  · change Continuous fun θ : LC.Theta1 k κ =>
      ((Complex.I • LC.outGen S θ.VB (LC.pauli H)) ⊗ₖ
        (LC.activeProj : CMatrix (LC.Lab1 k κ))) * (LC.boxB1 S pB ηB r θ).iso
    have hgen : Continuous fun θ : LC.Theta1 k κ =>
        Complex.I • LC.outGen S θ.VB (LC.pauli H) :=
      continuous_const.smul ((TCInterfacesAAux.continuous_outGen S H).comp continuous_snd.snd)
    exact (TCInterfacesAAux.continuous_kron_const hgen _).matrix_mul
      (LC.continuous_boxB1_iso S pB ηB r)
  · exact continuous_const

/-- Only the returning box `retBox π` varies along `uFlowOf π H`: the derivative slot operator
vanishes at every outward slot. -/
theorem lowDeriv_retOnly (S : Sectors k D) (pA ηA pB ηB r : ℝ)
    (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (π : Bool) (H : LC.PIdx k)
    (i : Fin P.L) (θ : LC.Theta1 k κ) (hi : P.pattern i ≠ LC.retBox π) :
    LC.slotOp P (LC.Ref k) (lowDVA S pA ηA π H θ) (lowDVB S pB ηB r π H θ) i = 0 := by
  cases π
  · have hpat : P.pattern i = false := by
      cases hp : P.pattern i <;> simp [hp] at hi ⊢
    exact LC.slotOp_eq_zero_of_false P (lowDVB S pB ηB r false H θ) hpat
  · have hpat : P.pattern i = true := by
      cases hp : P.pattern i <;> simp [hp] at hi ⊢
    exact LC.slotOp_eq_zero_of_true P (lowDVA S pA ηA true H θ) hpat

/-- **C13(ii) for the regime-1 family**: for every traceless Pauli `H ≠ 0`, the derivative slot
insertion at a returning slot is centered (`S_iᴴ ∂S_i = 0`). -/
theorem lowDeriv_centered (S : Sectors k D) (pA ηA pB ηB r : ℝ)
    (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (π : Bool) {H : LC.PIdx k} (hH : H ≠ 0)
    (i : Fin P.L) (θ : LC.Theta1 k κ) (hi : P.pattern i = LC.retBox π) :
    LC.CenteredIns P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso i
      (LC.slotOp P (LC.Ref k) (lowDVA S pA ηA π H θ) (lowDVB S pB ηB r π H θ) i) := by
  have htr : (LC.pauli H).trace = 0 := by
    rw [LC.trace_pauli, if_neg hH]
  refine TCInterfacesAAux.slotOp_adj_mul_eq_zero P _ _ _ _ i ?_ ?_
  · intro hpat
    cases π
    · simp [LC.retBox, hpat] at hi
    · simp only [lowDVA, ↓reduceIte, Matrix.smul_kronecker, Matrix.smul_mul, Matrix.mul_smul]
      rw [LC.boxA1, LC.box1_centered S pA ηA 1 θ.Xh θ.Zh θ.UA (LC.pauli H) htr, smul_zero]
  · intro hpat
    cases π
    · simp only [lowDVB, Bool.false_eq_true, ↓reduceIte, Matrix.smul_kronecker, Matrix.smul_mul,
        Matrix.mul_smul]
      rw [LC.boxB1, LC.box1_centered S pB ηB r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh)
        θ.VB (LC.pauli H) htr, smul_zero]
    · simp [LC.retBox, hpat] at hi

end BoxDerivs

/-! ### Regime-1 terminal corrections `lowCorr` and generators `lowGen` -/

section Corrections

variable {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Path-0 terminal rotation `∑_h |0, h⟩⟨0, h| ⊗ T_h + (1 - Π_0)` on `Fin D` (definitionally equal
to `LC.path0Rot` in `LCScoreA` and `LApp.path0RotLow` in `LAppTestsLow`). -/
def lowPath0Rot (S : Sectors k D) (T : LC.Pair (Dat k)) : CMatrix (Fin D) :=
  (∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
    (T.get h : CMatrix (Dat k))) + (1 - S.pathProj .zero)

/-- Terminal unitary pair of the returning box in order `π` (`V` for `false` = *first*, `U` for
`true` = *second*; definitionally `LC.retPair` and `LApp.retPairLow`). -/
def lowRetPair (π : Bool) (θ : LC.Theta1 k κ) : LC.Pair (Dat k) :=
  if π then θ.UA else θ.VB

/-- Regime-1 terminal correction on control ⊗ target (definitionally `LC.corr1Out`). -/
def lowCorrOut (S : Sectors k D) (π : Bool) (θ : LC.Theta1 k κ) : CMatrix (Fin 2 × Fin D) :=
  (Matrix.single (LC.orderCtrl π) (LC.orderCtrl π) 1 : CMatrix (Fin 2)) ⊗ₖ
      lowPath0Rot S (lowRetPair π θ) +
    (1 - Matrix.single (LC.orderCtrl π) (LC.orderCtrl π) 1 : CMatrix (Fin 2)) ⊗ₖ
      (1 : CMatrix (Fin D))

/-- **Regime-1 terminal correction `C_π`** (LC D7, FL-18) on output ⊗ reference (definitionally
equal to `LC.corr1` in `LCScoreA` and `LApp.corrLow` in `LAppTestsLow`). -/
def lowCorr (S : Sectors k D) (π : Bool) (θ : LC.Theta1 k κ) :
    CMatrix ((Fin 2 × Fin D) × LC.Ref k) :=
  lowCorrOut S π θ ⊗ₖ (1 : CMatrix (LC.Ref k))

/-- **Regime-1 correction generator** `K_H = Π^C_π Π_0 ⊗ H_F ⊗ 1_{Ref}` (LC D9): satisfies
`∂_H C_π = C_π (i Z_h K_H)` along `uFlowOf π H` (`hasDerivAt_lowCorr_uFlowOf`). -/
def lowGen (S : Sectors k D) (π : Bool) (H : LC.PIdx k) :
    CMatrix ((Fin 2 × Fin D) × LC.Ref k) :=
  ((Matrix.single (LC.orderCtrl π) (LC.orderCtrl π) 1 : CMatrix (Fin 2)) ⊗ₖ
      S.coreOp (Matrix.single .zero .zero 1) 1 (LC.pauli H)) ⊗ₖ (1 : CMatrix (LC.Ref k))

theorem lowCorr_outOnly (S : Sectors k D) (π : Bool) (θ : LC.Theta1 k κ) :
    ∃ T : CMatrix (Fin 2 × Fin D), lowCorr S π θ = T ⊗ₖ (1 : CMatrix (LC.Ref k)) :=
  ⟨lowCorrOut S π θ, rfl⟩

theorem lowGen_outOnly (S : Sectors k D) (π : Bool) (H : LC.PIdx k) :
    ∃ T : CMatrix (Fin 2 × Fin D), lowGen S π H = T ⊗ₖ (1 : CMatrix (LC.Ref k)) :=
  ⟨_, rfl⟩

theorem lowGen_isHermitian (S : Sectors k D) (π : Bool) (H : LC.PIdx k) :
    (lowGen S π H).IsHermitian := by
  have hsingle : ∀ {ι : Type} [DecidableEq ι] (c : ι),
      (Matrix.single c c (1 : ℂ))ᴴ = Matrix.single c c 1 := by
    intro ι _ c
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
  show (lowGen S π H)ᴴ = lowGen S π H
  simp only [lowGen, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    S.conjTranspose_coreOp, (LC.pauli_isHermitian H).eq, hsingle]

theorem lowGen_comm_Zh (S : Sectors k D) (π : Bool) (H : LC.PIdx k) :
    lowGen S π H * LC.outZh S = LC.outZh S * lowGen S π H := by
  simp only [lowGen, LC.outZh, Sectors.Zh, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, S.coreOp_mul_qubitOp, S.qubitOp_mul_coreOp]

/-- Factoring `lowGen S π H` as the path-0 control projector `Π^C_π Π_0` times the data Pauli
`H_F` (`S.dataOp (LC.pauli H)`). -/
theorem lowGen_eq_ctrlPath0Proj_mul_dataOp (S : Sectors k D) (π : Bool) (H : LC.PIdx k) :
    lowGen S π H =
      (((Matrix.single (LC.orderCtrl π) (LC.orderCtrl π) 1 : CMatrix (Fin 2)) ⊗ₖ
          S.pathProj .zero) ⊗ₖ (1 : CMatrix (LC.Ref k))) *
        (((1 : CMatrix (Fin 2)) ⊗ₖ S.dataOp (LC.pauli H)) ⊗ₖ (1 : CMatrix (LC.Ref k))) := by
  simp only [lowGen, Sectors.pathProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    S.coreOp_mul_dataOp, Matrix.one_mul]

namespace TCInterfacesAAux

open TC LC

theorem continuous_lowPath0Rot {k D : ℕ} (S : Sectors k D) :
    Continuous fun T : Pair (Dat k) => lowPath0Rot S T := by
  unfold lowPath0Rot
  refine (continuous_finsetSum _ fun h _ => ?_).add continuous_const
  exact continuous_coreOp S _ _ (continuous_subtype_val.comp (continuous_pair_get h))

theorem lowPath0Rot_conjTranspose {k D : ℕ} (S : Sectors k D) (T : Pair (Dat k)) :
    (lowPath0Rot S T)ᴴ =
      (∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
        (T.get h : CMatrix (Dat k))ᴴ) + (1 - S.pathProj .zero) := by
  simp only [lowPath0Rot, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, S.conjTranspose_pathProj,
    S.conjTranspose_coreOp, single_self_conjTranspose]

theorem coreOp_path0_mul_one_sub {k D : ℕ} (S : Sectors k D)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (M : CMatrix (Dat k)) :
    S.coreOp (Matrix.single .zero .zero 1) Q M * (1 - S.pathProj .zero) = 0 := by
  simp only [Matrix.mul_sub, Matrix.mul_one, Sectors.pathProj, S.coreOp_mul_coreOp,
    single_self_mul_self, sub_self]

theorem one_sub_mul_coreOp_path0 {k D : ℕ} (S : Sectors k D)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (M : CMatrix (Dat k)) :
    (1 - S.pathProj .zero) * S.coreOp (Matrix.single .zero .zero 1) Q M = 0 := by
  simp only [Matrix.sub_mul, Matrix.one_mul, Sectors.pathProj, S.coreOp_mul_coreOp,
    single_self_mul_self, sub_self]

theorem one_sub_mul_coreOp_of_ne_zero {k D : ℕ} (S : Sectors k D) {x : Path} (hx : x ≠ .zero)
    (y : Path) (Q : Matrix (Fin 2) (Fin 2) ℂ) (M : CMatrix (Dat k)) :
    (1 - S.pathProj .zero) * S.coreOp (Matrix.single x y 1) Q M =
      S.coreOp (Matrix.single x y 1) Q M := by
  simp only [Matrix.sub_mul, Matrix.one_mul, Sectors.pathProj, S.coreOp_mul_coreOp]
  rw [single_one_mul_of_ne hx.symm, S.coreOp_zero_left, sub_zero]

theorem lowPath0Rot_mul_conjTranspose {k D : ℕ} (S : Sectors k D) (T : Pair (Dat k)) :
    lowPath0Rot S T * (lowPath0Rot S T)ᴴ = 1 := by
  rw [lowPath0Rot_conjTranspose, lowPath0Rot, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have h1 : (∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
        (T.get h : CMatrix (Dat k))) * (1 - S.pathProj .zero) = 0 := by
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun h _ => coreOp_path0_mul_one_sub S _ _
  have h2 : (1 - S.pathProj .zero) *
      (∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
        (T.get h : CMatrix (Dat k))ᴴ) = 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun h _ => one_sub_mul_coreOp_path0 S _ _
  have h3 : (1 - S.pathProj .zero) * (1 - S.pathProj .zero) = 1 - S.pathProj .zero := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      S.pathProj_mul_pathProj_self]
    abel
  have h0 :
      (∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
        (T.get h : CMatrix (Dat k))) *
      (∑ h' : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h' h' 1)
        (T.get h' : CMatrix (Dat k))ᴴ) = S.pathProj .zero := by
    rw [Finset.sum_mul]
    have hsum : ∀ h : Fin 2,
        S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) (T.get h : CMatrix (Dat k)) *
          (∑ h' : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h' h' 1)
            (T.get h' : CMatrix (Dat k))ᴴ) =
        S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) 1 := by
      intro h
      rw [Finset.mul_sum, Finset.sum_eq_single h]
      · have hu : (T.get h : CMatrix (Dat k)) * (T.get h : CMatrix (Dat k))ᴴ = 1 := by
          have := Matrix.mem_unitaryGroup_iff.mp (T.get h).2
          rwa [Matrix.star_eq_conjTranspose] at this
        simp only [S.coreOp_mul_coreOp, single_self_mul_self, hu]
      · intro h' _ hh'
        simp only [S.coreOp_mul_coreOp]
        rw [single_one_mul_of_ne hh'.symm, S.coreOp_zero_mid]
      · intro hh; exact absurd (Finset.mem_univ h) hh
    simp_rw [hsum, Fin.sum_univ_two, ← S.coreOp_add_mid, sum_single_fin2, Sectors.pathProj]
  rw [h0, h1, h2, h3, add_zero, zero_add, add_sub_cancel]

theorem lowPath0Rot_mul_Zh {k D : ℕ} (S : Sectors k D) (T : Pair (Dat k)) :
    lowPath0Rot S T * S.Zh = S.Zh * lowPath0Rot S T := by
  simp only [lowPath0Rot, Matrix.add_mul, Matrix.mul_add, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Sectors.Zh, S.coreOp_mul_qubitOp, S.qubitOp_mul_coreOp, single_fin2_comm_pauliZ]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      (S.commute_Zh_pathProj .zero).eq]

theorem lowPath0Rot_adj_mul_coreOp_zero {k D : ℕ} (S : Sectors k D) (T : Pair (Dat k))
    (y : Path) (M : CMatrix (Dat k)) :
    (lowPath0Rot S T)ᴴ *
        (∑ h : Fin 2, S.coreOp (Matrix.single .zero y 1) (Matrix.single h h 1)
          ((T.get h : CMatrix (Dat k)) * M)) =
      S.coreOp (Matrix.single .zero y 1) 1 M := by
  rw [lowPath0Rot_conjTranspose, Matrix.add_mul]
  have hkill : (1 - S.pathProj .zero) *
      (∑ h : Fin 2, S.coreOp (Matrix.single .zero y 1) (Matrix.single h h 1)
        ((T.get h : CMatrix (Dat k)) * M)) = 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    simp only [Matrix.sub_mul, Sectors.pathProj, S.coreOp_mul_coreOp,
      Matrix.single_mul_single_same, mul_one, one_mul, sub_self]
  rw [hkill, add_zero, Finset.sum_mul]
  have hterm : ∀ h' : Fin 2,
      S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h' h' 1)
          (T.get h' : CMatrix (Dat k))ᴴ *
        (∑ h : Fin 2, S.coreOp (Matrix.single .zero y 1) (Matrix.single h h 1)
          ((T.get h : CMatrix (Dat k)) * M)) =
      S.coreOp (Matrix.single .zero y 1) (Matrix.single h' h' 1) M := by
    intro h'
    rw [Finset.mul_sum, Finset.sum_eq_single h']
    · have hu : (T.get h' : CMatrix (Dat k))ᴴ * (T.get h' : CMatrix (Dat k)) = 1 := by
        have := Matrix.mem_unitaryGroup_iff'.mp (T.get h').2
        rwa [Matrix.star_eq_conjTranspose] at this
      simp only [S.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one, ← Matrix.mul_assoc,
        hu, Matrix.one_mul]
    · intro h _ hh
      simp only [S.coreOp_mul_coreOp]
      rw [single_one_mul_of_ne hh.symm, S.coreOp_zero_mid]
    · intro hh; exact absurd (Finset.mem_univ h') hh
  simp_rw [hterm]
  rw [Fin.sum_univ_two, ← S.coreOp_add_mid, sum_single_fin2]

theorem lowPath0Rot_adj_mul_coreOp_of_ne_zero {k D : ℕ} (S : Sectors k D) (T : Pair (Dat k))
    {x : Path} (hx : x ≠ .zero) (y : Path) (Q : Matrix (Fin 2) (Fin 2) ℂ) (M : CMatrix (Dat k)) :
    (lowPath0Rot S T)ᴴ * S.coreOp (Matrix.single x y 1) Q M =
      S.coreOp (Matrix.single x y 1) Q M := by
  rw [lowPath0Rot_conjTranspose, Matrix.add_mul, one_sub_mul_coreOp_of_ne_zero S hx]
  have hkill : (∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
      (T.get h : CMatrix (Dat k))ᴴ) * S.coreOp (Matrix.single x y 1) Q M = 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun h _ => ?_
    simp only [S.coreOp_mul_coreOp]
    rw [single_one_mul_of_ne hx.symm, S.coreOp_zero_left]
  rw [hkill, zero_add]

theorem commute_Xh_coreOp_one {k D : ℕ} (S : Sectors k D) (P : Matrix Path Path ℂ)
    (M : CMatrix (Dat k)) : Commute S.Xh (S.coreOp P 1 M) := by
  show S.Xh * S.coreOp P 1 M = S.coreOp P 1 M * S.Xh
  simp only [Sectors.Xh, S.qubitOp_mul_coreOp, S.coreOp_mul_qubitOp, Matrix.mul_one, Matrix.one_mul]

theorem box1_B_mul_pathProj_zero {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Sectors k D) (p η r : ℝ) (X Z : U (Dat k ⊕ κ)) (T : Pair (Dat k)) (b : Br1 k) :
    Commute S.Xh ((box1 S p η r X Z T).B b * S.pathProj .zero) ∧
      (S.pathProj .zero + S.pathProj .one) * ((box1 S p η r X Z T).B b * S.pathProj .zero) =
        (box1 S p η r X Z T).B b * S.pathProj .zero := by
  cases b with
  | out j v =>
    have hmul : (box1 S p η r X Z T).B (.out j v) * S.pathProj .zero =
        ((Real.sqrt r : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) •
          S.coreOp (Matrix.single .one .zero 1) 1 (Matrix.single v j 1) := by
      simp only [box1, Matrix.smul_mul, Sectors.pathProj, S.coreOp_mul_coreOp,
        Matrix.single_mul_single_same, mul_one]
    rw [hmul]
    refine ⟨(commute_Xh_coreOp_one S _ _).smul_right _, ?_⟩
    simp only [Matrix.mul_smul, Matrix.add_mul, Sectors.pathProj, S.coreOp_mul_coreOp]
    rw [single_one_mul_of_ne (by decide : Path.zero ≠ .one),
      Matrix.single_mul_single_same, S.coreOp_zero_left, zero_add, mul_one, one_mul, one_mul]
  | ret u a =>
    have hmul : (box1 S p η r X Z T).B (.ret u a) * S.pathProj .zero = 0 := by
      simp only [box1, Matrix.smul_mul, Finset.sum_mul]
      rw [Finset.sum_eq_zero]
      · exact smul_zero _
      · intro h _
        simp only [Sectors.pathProj, S.coreOp_mul_coreOp]
        rw [single_one_mul_of_ne (by decide : Path.one ≠ .zero), S.coreOp_zero_left]
    rw [hmul]
    exact ⟨Commute.zero_right _, Matrix.mul_zero _⟩
  | fail u =>
    have hmul : (box1 S p η r X Z T).B (.fail u) * S.pathProj .zero = 0 := by
      simp only [box1, Matrix.smul_mul, Sectors.pathProj, S.coreOp_mul_coreOp]
      rw [single_one_mul_of_ne (by decide : Path.one ≠ .zero), S.coreOp_zero_left, smul_zero]
    rw [hmul]
    exact ⟨Commute.zero_right _, Matrix.mul_zero _⟩
  | idle =>
    have hmul : (box1 S p η r X Z T).B .idle * S.pathProj .zero =
        (Real.sqrt (1 - r) : ℂ) • S.coreOp (Matrix.single .zero .zero 1) 1 1 := by
      simp only [box1, Matrix.smul_mul, Matrix.one_mul, Sectors.pathProj]
    rw [hmul]
    refine ⟨(commute_Xh_coreOp_one S _ _).smul_right _, ?_⟩
    simp only [Matrix.mul_smul, Matrix.add_mul, Sectors.pathProj, S.coreOp_mul_coreOp]
    rw [Matrix.single_mul_single_same, single_one_mul_of_ne (by decide : Path.one ≠ .zero),
      S.coreOp_zero_left, add_zero, mul_one, mul_one, mul_one]
  | bot =>
    have hmul : (box1 S p η r X Z T).B .bot * S.pathProj .zero = 0 := by
      simp only [box1, Matrix.smul_mul, S.pathProj_mul_pathProj_of_ne (by decide : Path.bot ≠ .zero),
        smul_zero]
    rw [hmul]
    exact ⟨Commute.zero_right _, Matrix.mul_zero _⟩
  | unused =>
    have hmul : (box1 S p η r X Z T).B .unused * S.pathProj .zero = 0 := by
      simp only [box1, Matrix.smul_mul, S.unusedProj_mul_pathProj, smul_zero]
    rw [hmul]
    exact ⟨Commute.zero_right _, Matrix.mul_zero _⟩

theorem box1_B_mul_pathProj_zero_active {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Sectors k D) (p η : ℝ) (X Z : U (Dat k ⊕ κ)) (T : Pair (Dat k)) (b : Br1 k) :
    S.pathProj .zero * ((box1 S p η 1 X Z T).B b * S.pathProj .zero) = 0 ∧
      S.pathProj .one * ((box1 S p η 1 X Z T).B b * S.pathProj .zero) =
        (box1 S p η 1 X Z T).B b * S.pathProj .zero := by
  cases b with
  | out j v =>
    have hmul : (box1 S p η 1 X Z T).B (.out j v) * S.pathProj .zero =
        ((Real.sqrt 1 : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) •
          S.coreOp (Matrix.single .one .zero 1) 1 (Matrix.single v j 1) := by
      simp only [box1, Matrix.smul_mul, Sectors.pathProj, S.coreOp_mul_coreOp,
        Matrix.single_mul_single_same, mul_one]
    rw [hmul]
    constructor
    · simp only [Matrix.mul_smul, Sectors.pathProj, S.coreOp_mul_coreOp]
      rw [single_one_mul_of_ne (by decide : Path.zero ≠ .one), S.coreOp_zero_left, smul_zero]
    · simp only [Matrix.mul_smul, Sectors.pathProj, S.coreOp_mul_coreOp,
        Matrix.single_mul_single_same, mul_one, one_mul]
  | idle =>
    have hmul : (box1 S p η 1 X Z T).B .idle * S.pathProj .zero = 0 := by
      simp [box1]
    rw [hmul]
    exact ⟨Matrix.mul_zero _, Matrix.mul_zero _⟩
  | ret u a =>
    have hmul : (box1 S p η 1 X Z T).B (.ret u a) * S.pathProj .zero = 0 := by
      simp only [box1, Matrix.smul_mul, Finset.sum_mul]
      rw [Finset.sum_eq_zero]
      · exact smul_zero _
      · intro h _
        simp only [Sectors.pathProj, S.coreOp_mul_coreOp]
        rw [single_one_mul_of_ne (by decide : Path.one ≠ .zero), S.coreOp_zero_left]
    rw [hmul]
    exact ⟨Matrix.mul_zero _, Matrix.mul_zero _⟩
  | fail u =>
    have hmul : (box1 S p η 1 X Z T).B (.fail u) * S.pathProj .zero = 0 := by
      simp only [box1, Matrix.smul_mul, Sectors.pathProj, S.coreOp_mul_coreOp]
      rw [single_one_mul_of_ne (by decide : Path.one ≠ .zero), S.coreOp_zero_left, smul_zero]
    rw [hmul]
    exact ⟨Matrix.mul_zero _, Matrix.mul_zero _⟩
  | bot =>
    have hmul : (box1 S p η 1 X Z T).B .bot * S.pathProj .zero = 0 := by
      simp only [box1, Matrix.smul_mul, S.pathProj_mul_pathProj_of_ne (by decide : Path.bot ≠ .zero),
        smul_zero]
    rw [hmul]
    exact ⟨Matrix.mul_zero _, Matrix.mul_zero _⟩
  | unused =>
    have hmul : (box1 S p η 1 X Z T).B .unused * S.pathProj .zero = 0 := by
      simp only [box1, Matrix.smul_mul, S.unusedProj_mul_pathProj, smul_zero]
    rw [hmul]
    exact ⟨Matrix.mul_zero _, Matrix.mul_zero _⟩

theorem lowPath0Rot_adj_mul_box1_B_pathProj_one {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Sectors k D) (p η r : ℝ) (X Z : U (Dat k ⊕ κ)) (T : Pair (Dat k)) (b : Br1 k) :
    Commute S.Xh ((lowPath0Rot S T)ᴴ * ((box1 S p η r X Z T).B b * S.pathProj .one)) := by
  cases b with
  | out j v =>
    have hmul : (box1 S p η r X Z T).B (.out j v) * S.pathProj .one = 0 := by
      simp only [box1, Matrix.smul_mul, Sectors.pathProj, S.coreOp_mul_coreOp]
      rw [single_one_mul_of_ne (by decide : Path.zero ≠ .one), S.coreOp_zero_left, smul_zero]
    rw [hmul, Matrix.mul_zero]
    exact Commute.zero_right _
  | ret u a =>
    have hmul : (box1 S p η r X Z T).B (.ret u a) * S.pathProj .one =
        ((Real.sqrt r : ℂ) * (Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) •
          ∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single h h 1)
            ((T.get h : CMatrix (Dat k)) * Matrix.single a u 1) := by
      simp only [box1, Matrix.smul_mul, Finset.sum_mul, Sectors.pathProj, S.coreOp_mul_coreOp,
        Matrix.single_mul_single_same, mul_one]
    rw [hmul, Matrix.mul_smul, lowPath0Rot_adj_mul_coreOp_zero]
    exact (commute_Xh_coreOp_one S _ _).smul_right _
  | fail u =>
    have hmul : (box1 S p η r X Z T).B (.fail u) * S.pathProj .one =
        ((Real.sqrt r : ℂ) * (Real.sqrt (1 - p) : ℂ)) •
          S.coreOp (Matrix.single .bot .one 1) 1 (Matrix.single 0 u 1) := by
      simp only [box1, Matrix.smul_mul, Sectors.pathProj, S.coreOp_mul_coreOp,
        Matrix.single_mul_single_same, mul_one]
    rw [hmul, Matrix.mul_smul, lowPath0Rot_adj_mul_coreOp_of_ne_zero S T (by decide)]
    exact (commute_Xh_coreOp_one S _ _).smul_right _
  | idle =>
    have hmul : (box1 S p η r X Z T).B .idle * S.pathProj .one =
        (Real.sqrt (1 - r) : ℂ) • S.coreOp (Matrix.single .one .one 1) 1 1 := by
      simp only [box1, Matrix.smul_mul, Matrix.one_mul, Sectors.pathProj]
    rw [hmul, Matrix.mul_smul, lowPath0Rot_adj_mul_coreOp_of_ne_zero S T (by decide)]
    exact (commute_Xh_coreOp_one S _ _).smul_right _
  | bot =>
    have hmul : (box1 S p η r X Z T).B .bot * S.pathProj .one = 0 := by
      simp only [box1, Matrix.smul_mul, S.pathProj_mul_pathProj_of_ne (by decide : Path.bot ≠ .one),
        smul_zero]
    rw [hmul, Matrix.mul_zero]
    exact Commute.zero_right _
  | unused =>
    have hmul : (box1 S p η r X Z T).B .unused * S.pathProj .one = 0 := by
      simp only [box1, Matrix.smul_mul, S.unusedProj_mul_pathProj, smul_zero]
    rw [hmul, Matrix.mul_zero]
    exact Commute.zero_right _

theorem box1_kraus_pathProj_zero {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Sectors k D) (p η r : ℝ) (X Z : U (Dat k ⊕ κ)) (T : Pair (Dat k)) (l : Lab1 k κ) :
    Commute S.Xh ((box1 S p η r X Z T).kraus l * S.pathProj .zero) ∧
      (S.pathProj .zero + S.pathProj .one) * ((box1 S p η r X Z T).kraus l * S.pathProj .zero) =
        (box1 S p η r X Z T).kraus l * S.pathProj .zero := by
  rw [EnvBox.kraus_apply, Finset.sum_mul]
  constructor
  · show S.Xh * _ = _ * S.Xh
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.smul_mul, Matrix.mul_smul]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    exact (box1_B_mul_pathProj_zero S p η r X Z T b).1.eq
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, (box1_B_mul_pathProj_zero S p η r X Z T b).2]

theorem box1_kraus_pathProj_zero_active {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Sectors k D) (p η : ℝ) (X Z : U (Dat k ⊕ κ)) (T : Pair (Dat k)) (l : Lab1 k κ) :
    S.pathProj .zero * ((box1 S p η 1 X Z T).kraus l * S.pathProj .zero) = 0 ∧
      S.pathProj .one * ((box1 S p η 1 X Z T).kraus l * S.pathProj .zero) =
        (box1 S p η 1 X Z T).kraus l * S.pathProj .zero := by
  rw [EnvBox.kraus_apply, Finset.sum_mul]
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, (box1_B_mul_pathProj_zero_active S p η X Z T b).1,
      smul_zero]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, (box1_B_mul_pathProj_zero_active S p η X Z T b).2]

theorem lowPath0Rot_adj_mul_box1_kraus_pathProj_one {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Sectors k D) (p η r : ℝ) (X Z : U (Dat k ⊕ κ)) (T : Pair (Dat k)) (l : Lab1 k κ) :
    Commute S.Xh ((lowPath0Rot S T)ᴴ * ((box1 S p η r X Z T).kraus l * S.pathProj .one)) := by
  rw [EnvBox.kraus_apply, Finset.sum_mul, Finset.mul_sum]
  show S.Xh * _ = _ * S.Xh
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  exact (lowPath0Rot_adj_mul_box1_B_pathProj_one S p η r X Z T b).eq

theorem lowPath0Rot_adj_mul_of_path0_zero {k D : ℕ} (S : Sectors k D) (T : Pair (Dat k))
    {M : CMatrix (Fin D)} (hM : S.pathProj .zero * M = 0) :
    (lowPath0Rot S T)ᴴ * M = M := by
  rw [lowPath0Rot_conjTranspose, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, hM, sub_zero]
  have hfac : (∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
      (T.get h : CMatrix (Dat k))ᴴ) =
    (∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
      (T.get h : CMatrix (Dat k))ᴴ) * S.pathProj .zero := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Sectors.pathProj, S.coreOp_mul_coreOp, single_self_mul_self, mul_one]
  rw [hfac, Matrix.mul_assoc, hM, Matrix.mul_zero, zero_add]

theorem Xh_apply_lvl {k D : ℕ} (S : Sectors k D) (y : Fin D) (h : Fin 2) (u : Dat k) :
    S.Xh y (S.lvl .zero h u) = if y = S.lvl .zero (h + 1) u then 1 else 0 := by
  rcases S.lvl_or_unusedLvl y with ⟨x', h', u', rfl⟩ | ⟨m, rfl⟩
  · simp only [Sectors.Xh, S.qubitOp_apply_lvl_lvl, Sectors.lvl_inj]
    fin_cases h' <;> fin_cases h <;> simp
  · simp [Sectors.Xh, Sectors.qubitOp]

theorem parityX_mulVec_of_commute_Xh {k D : ℕ} (S : Sectors k D) (ctrl₀ : Fin 2)
    (F : CMatrix (Fin D)) (hF : Commute S.Xh F) (c₀ : ℂ)
    (v : (Fin 2 × Fin D) × Ref k → ℂ)
    (hv : ∀ x, v x = if x.1.1 = ctrl₀ ∧ x.2.1 = 0 then
        c₀ * F x.1.2 (S.lvl .zero x.2.2.2 x.2.2.1) else 0) :
    parityX S *ᵥ v = v := by
  ext ⟨⟨ctrl, x⟩, ⟨c, ⟨u, h'⟩⟩⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hstep :
      ∑ ctrl' : Fin 2, ∑ x' : Fin D, ∑ c' : Fin 2, ∑ u' : Dat k, ∑ h'' : Fin 2,
        parityX S ((ctrl, x), (c, (u, h'))) ((ctrl', x'), (c', (u', h''))) *
          v ((ctrl', x'), (c', (u', h''))) =
      ∑ x' : Fin D, S.Xh x x' * v ((ctrl, x'), (c, (u, h' + 1))) := by
    rw [Finset.sum_eq_single ctrl]
    · refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single (h' + 1)]
          · have hpx : parityX S ((ctrl, x), (c, (u, h'))) ((ctrl, x'), (c, (u, h' + 1))) =
                S.Xh x x' := by
              simp only [parityX, refQubitOp, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
                one_mul]
              fin_cases h' <;> simp
            rw [hpx]
          · intro h'' _ hh''
            have hpx : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) h' h'' = 0 := by
              fin_cases h' <;> fin_cases h'' <;> simp_all
            simp [parityX, refQubitOp, hpx]
          · intro hh; exact absurd (Finset.mem_univ _) hh
        · intro u' _ hu'
          refine Finset.sum_eq_zero fun h'' _ => ?_
          simp [parityX, refQubitOp, Ne.symm hu']
        · intro hu; exact absurd (Finset.mem_univ _) hu
      · intro c' _ hc'
        refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun h'' _ => ?_
        simp [parityX, refQubitOp, Matrix.one_apply, Ne.symm hc']
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · intro ctrl' _ hctrl'
      refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun c' _ =>
        Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun h'' _ => ?_
      simp [parityX, refQubitOp, Matrix.one_apply, Ne.symm hctrl']
    · intro hc; exact absurd (Finset.mem_univ _) hc
  rw [hstep, hv ((ctrl, x), (c, (u, h')))]
  simp_rw [hv]
  by_cases hcond : ctrl = ctrl₀ ∧ c = 0
  · simp only [hcond, and_self, ↓reduceIte]
    have hcalc : ∑ x' : Fin D, S.Xh x x' * (c₀ * F x' (S.lvl .zero (h' + 1) u)) =
        c₀ * (S.Xh * F) x (S.lvl .zero (h' + 1) u) := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x' _ => by ring
    rw [hcalc, hF.eq, Matrix.mul_apply]
    congr 1
    rw [Finset.sum_eq_single (S.lvl .zero h' u)]
    · have hh : (h' + 1) + 1 = h' := by fin_cases h' <;> decide
      rw [Xh_apply_lvl, hh, if_pos rfl, mul_one]
    · intro y _ hy
      have hh : (h' + 1) + 1 = h' := by fin_cases h' <;> decide
      rw [Xh_apply_lvl, hh, if_neg hy, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp [hcond]

end TCInterfacesAAux

/-- `lowCorr S π θ` is unitary (LC D7). -/
theorem lowCorr_mem_unitaryGroup (S : Sectors k D) (π : Bool) (θ : LC.Theta1 k κ) :
    lowCorr S π θ ∈ Matrix.unitaryGroup ((Fin 2 × Fin D) × LC.Ref k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hout : lowCorrOut S π θ * (lowCorrOut S π θ)ᴴ = 1 := by
    simp only [lowCorrOut, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      TCInterfacesAAux.single_self_conjTranspose, Matrix.add_mul, Matrix.mul_add,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      TCInterfacesAAux.single_self_mul_self, TCInterfacesAAux.single_self_mul_one_sub,
      TCInterfacesAAux.one_sub_mul_single_self, TCInterfacesAAux.one_sub_single_self_mul_self,
      Matrix.zero_kronecker, add_zero, zero_add, TCInterfacesAAux.lowPath0Rot_mul_conjTranspose,
      ← Matrix.add_kronecker, add_sub_cancel, Matrix.one_kronecker_one]
  simp only [lowCorr, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, hout, Matrix.mul_one, Matrix.one_kronecker_one]

theorem continuous_lowCorr (S : Sectors k D) (π : Bool) :
    Continuous (lowCorr (κ := κ) S π) := by
  have hret : Continuous fun θ : LC.Theta1 k κ => lowRetPair π θ := by
    cases π
    · exact continuous_snd.snd
    · exact continuous_snd.fst
  have hout : Continuous fun θ : LC.Theta1 k κ => lowCorrOut S π θ :=
    (TCInterfacesAAux.continuous_const_kron _
      ((TCInterfacesAAux.continuous_lowPath0Rot S).comp hret)).add continuous_const
  exact TCInterfacesAAux.continuous_kron_const hout _

/-- `lowCorr S π θ` commutes with `Σ = Z_h Z_{h'}` (used by `TCRegimeLow.no_flips`). -/
theorem lowCorr_mul_parityZ (S : Sectors k D) (π : Bool) (θ : LC.Theta1 k κ) :
    lowCorr S π θ * LC.parityZ S = LC.parityZ S * lowCorr S π θ := by
  have hout : lowCorrOut S π θ * ((1 : CMatrix (Fin 2)) ⊗ₖ S.Zh) =
      ((1 : CMatrix (Fin 2)) ⊗ₖ S.Zh) * lowCorrOut S π θ := by
    simp only [lowCorrOut, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, TCInterfacesAAux.lowPath0Rot_mul_Zh]
  simp only [lowCorr, LC.parityZ, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    hout]

/-- **Derivative of the regime-1 correction** (LC D9, `BackwardData.hasDerivAt_corr`):
along `uFlowOf π H`, `∂_H C_π = C_π (i Z_h K_H)` at `t = 0`, entrywise. -/
theorem hasDerivAt_lowCorr_uFlowOf (S : Sectors k D) (π : Bool) (H : LC.PIdx k)
    (θ : LC.Theta1 k κ) (i j : (Fin 2 × Fin D) × LC.Ref k) :
    HasDerivAt (fun t : ℝ => lowCorr S π (uFlowOf π H t θ) i j)
      ((lowCorr S π θ * (Complex.I • (LC.outZh S * lowGen S π H))) i j) 0 := by
  have hretFlow : ∀ t : ℝ,
      lowRetPair π (uFlowOf π H t θ) = LC.pauliRightFlow H t (lowRetPair π θ) := by
    intro t
    cases π <;> rfl
  have hcore_deriv : ∀ (P : Matrix Path Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
      {f : ℝ → CMatrix (Dat k)} {d : CMatrix (Dat k)}
      (hf : ∀ u v, HasDerivAt (fun t => f t u v) (d u v) 0) (a b : Fin D),
      HasDerivAt (fun t => S.coreOp P Q (f t) a b) (S.coreOp P Q d a b) 0 := by
    intro P Q f d hf a b
    rcases S.lvl_or_unusedLvl a with ⟨x, h, u, rfl⟩ | ⟨m, rfl⟩
    · rcases S.lvl_or_unusedLvl b with ⟨x', h', u', rfl⟩ | ⟨m', rfl⟩
      · simp only [Sectors.coreOp_apply_lvl_lvl]
        exact ((hf u u').const_mul (Q h h')).const_mul (P x x')
      · simp only [Sectors.coreOp_apply_unusedLvl_right]
        exact hasDerivAt_const 0 0
    · simp only [Sectors.coreOp_apply_unusedLvl_left]
      exact hasDerivAt_const 0 0
  have hrot_eq :
      (∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
        ((lowRetPair π θ).get h * ((Complex.I * (LC.flowSign h : ℂ)) • LC.pauli H))) =
      lowPath0Rot S (lowRetPair π θ) *
        (Complex.I • (S.Zh * S.coreOp (Matrix.single .zero .zero 1) 1 (LC.pauli H))) := by
    rw [Matrix.mul_smul, Sectors.Zh, S.qubitOp_mul_coreOp, Matrix.mul_one,
      TCInterfacesAAux.pauliZ_eq_sum_single, S.coreOp_add_mid, S.coreOp_smul_mid, S.coreOp_smul_mid,
      lowPath0Rot, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Sectors.pathProj, S.coreOp_mul_coreOp, S.coreOp_mul_coreOp]
    simp only [TCInterfacesAAux.single_self_mul_self, Matrix.one_mul, sub_self,
      add_zero, Fin.sum_univ_two, Matrix.add_mul, Matrix.mul_smul,
      S.coreOp_mul_coreOp]
    rw [TCInterfacesAAux.single_one_mul_of_ne (by decide : (0 : Fin 2) ≠ 1),
      TCInterfacesAAux.single_one_mul_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [S.coreOp_zero_mid, add_zero, zero_add, S.coreOp_smul_right, smul_add, smul_smul]
  have hrot_deriv : ∀ a b : Fin D,
      HasDerivAt (fun t : ℝ => lowPath0Rot S (lowRetPair π (uFlowOf π H t θ)) a b)
        ((lowPath0Rot S (lowRetPair π θ) *
          (Complex.I • (S.Zh * S.coreOp (Matrix.single .zero .zero 1) 1 (LC.pauli H)))) a b) 0 := by
    intro a b
    have hsum : HasDerivAt
        (fun t : ℝ => ((∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
          ((lowRetPair π (uFlowOf π H t θ)).get h : CMatrix (Dat k))) +
          (1 - S.pathProj .zero)) a b)
        ((∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
          ((lowRetPair π θ).get h * ((Complex.I * (LC.flowSign h : ℂ)) • LC.pauli H))) a b) 0 := by
      simp only [Matrix.add_apply, Matrix.sum_apply]
      have hterm : ∀ h : Fin 2,
          HasDerivAt (fun t : ℝ => S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
            ((lowRetPair π (uFlowOf π H t θ)).get h : CMatrix (Dat k)) a b)
            (S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
              ((lowRetPair π θ).get h * ((Complex.I * (LC.flowSign h : ℂ)) • LC.pauli H)) a b)
            0 := fun h => by
        refine hcore_deriv _ _ (fun u v => ?_) a b
        have := LC.hasDerivAt_rightFlow_get_zero (LC.pauli H) (LC.pauli_isHermitian H)
          (LC.pauli_mul_self H) (lowRetPair π θ) h u v
        simpa only [hretFlow] using this
      simpa only [Fin.sum_univ_two, add_zero] using
        ((hterm 0).add (hterm 1)).add (hasDerivAt_const (0 : ℝ) ((1 - S.pathProj .zero) a b))
    rw [← hrot_eq]
    exact hsum
  have hout_eq :
      (Matrix.single (LC.orderCtrl π) (LC.orderCtrl π) (1 : ℂ) : CMatrix (Fin 2)) ⊗ₖ
        (lowPath0Rot S (lowRetPair π θ) *
          (Complex.I • (S.Zh * S.coreOp (Matrix.single .zero .zero 1) 1 (LC.pauli H)))) =
      lowCorrOut S π θ *
        (Complex.I • (((1 : CMatrix (Fin 2)) ⊗ₖ S.Zh) *
          ((Matrix.single (LC.orderCtrl π) (LC.orderCtrl π) 1 : CMatrix (Fin 2)) ⊗ₖ
            S.coreOp (Matrix.single .zero .zero 1) 1 (LC.pauli H)))) := by
    simp only [lowCorrOut, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.add_mul, TCInterfacesAAux.single_self_mul_self,
      TCInterfacesAAux.one_sub_mul_single_self, Matrix.zero_kronecker, add_zero,
      Matrix.kronecker_smul]
  have hout_deriv : ∀ a b : Fin 2 × Fin D,
      HasDerivAt (fun t : ℝ => lowCorrOut S π (uFlowOf π H t θ) a b)
        ((lowCorrOut S π θ *
          (Complex.I • (((1 : CMatrix (Fin 2)) ⊗ₖ S.Zh) *
            ((Matrix.single (LC.orderCtrl π) (LC.orderCtrl π) 1 : CMatrix (Fin 2)) ⊗ₖ
              S.coreOp (Matrix.single .zero .zero 1) 1 (LC.pauli H))))) a b) 0 := by
    intro a b
    rw [← hout_eq]
    simp only [lowCorrOut, Matrix.add_apply, Matrix.kroneckerMap_apply]
    simpa only [add_zero] using
      ((hrot_deriv a.2 b.2).const_mul
        ((Matrix.single (LC.orderCtrl π) (LC.orderCtrl π) (1 : ℂ)) a.1 b.1)).add
      (hasDerivAt_const (0 : ℝ) _)
  have hfull_eq :
      (lowCorrOut S π θ *
        (Complex.I • (((1 : CMatrix (Fin 2)) ⊗ₖ S.Zh) *
          ((Matrix.single (LC.orderCtrl π) (LC.orderCtrl π) 1 : CMatrix (Fin 2)) ⊗ₖ
            S.coreOp (Matrix.single .zero .zero 1) 1 (LC.pauli H))))) ⊗ₖ (1 : CMatrix (LC.Ref k)) =
      lowCorr S π θ * (Complex.I • (LC.outZh S * lowGen S π H)) := by
    simp only [lowCorr, LC.outZh, lowGen, Matrix.mul_smul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.smul_kronecker]
  rw [← hfull_eq]
  simp only [lowCorr, Matrix.kroneckerMap_apply]
  exact (hout_deriv i.1 j.1).mul_const ((1 : CMatrix (LC.Ref k)) i.2 j.2)

/-- **C7 input for the regime-1 family** (`BackwardData.ideal_parity`): the ideal corrected output
has no `-1` component of `X_h X_{h'}`. -/
theorem lowCorr_ideal_parity (S : Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (π : Bool) (θ : LC.Theta1 k κ) :
    (lowCorr S π θ * ((2⁻¹ : ℂ) • (1 - LC.parityX S)) * (lowCorr S π θ)ᴴ *
        LC.idealOut (LC.boxA1_iso S hpA hηA θ) (LC.boxB1_iso S hpB hηB hr θ)
          (LC.basisInput S π)).trace = 0 := by
  rw [LC.ideal_expect]
  refine Finset.sum_eq_zero fun ab _ => ?_
  have hw_eq : star (LC.idealBranch (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso
        (LC.basisInput S π) ab) ⬝ᵥ
      ((lowCorr S π θ * ((2⁻¹ : ℂ) • (1 - LC.parityX S)) * (lowCorr S π θ)ᴴ) *ᵥ
        LC.idealBranch (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso
          (LC.basisInput S π) ab) =
      star ((lowCorr S π θ)ᴴ *ᵥ
          LC.idealBranch (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso
            (LC.basisInput S π) ab) ⬝ᵥ
        (((2⁻¹ : ℂ) • (1 - LC.parityX S)) *ᵥ
          ((lowCorr S π θ)ᴴ *ᵥ
            LC.idealBranch (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso
              (LC.basisInput S π) ab)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [hw_eq]
  set F : CMatrix (Fin D) :=
    (lowPath0Rot S (lowRetPair π θ))ᴴ *
      ((if π then (LC.boxA1 S pA ηA θ).kraus ab.1 * (LC.boxB1 S pB ηB r θ).kraus ab.2
        else (LC.boxB1 S pB ηB r θ).kraus ab.2 * (LC.boxA1 S pA ηA θ).kraus ab.1) *
        S.pathProj .zero)
  have hF_comm : Commute S.Xh F := by
    cases π
    · simp only [F, Bool.false_eq_true, ↓reduceIte, lowRetPair, LC.boxA1, LC.boxB1]
      have hA := TCInterfacesAAux.box1_kraus_pathProj_zero S pA ηA 1 θ.Xh θ.Zh θ.UA ab.1
      have hAact := TCInterfacesAAux.box1_kraus_pathProj_zero_active S pA ηA θ.Xh θ.Zh θ.UA ab.1
      have hB := TCInterfacesAAux.lowPath0Rot_adj_mul_box1_kraus_pathProj_one S pB ηB r θ.Yh
        (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB ab.2
      have hrew : (lowPath0Rot S θ.VB)ᴴ *
          ((LC.box1 S pB ηB r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus ab.2 *
            (LC.box1 S pA ηA 1 θ.Xh θ.Zh θ.UA).kraus ab.1 * S.pathProj .zero) =
          ((lowPath0Rot S θ.VB)ᴴ *
            ((LC.box1 S pB ηB r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus ab.2 *
              S.pathProj .one)) *
          ((LC.box1 S pA ηA 1 θ.Xh θ.Zh θ.UA).kraus ab.1 * S.pathProj .zero) := by
        calc (lowPath0Rot S θ.VB)ᴴ *
              ((LC.box1 S pB ηB r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus ab.2 *
                (LC.box1 S pA ηA 1 θ.Xh θ.Zh θ.UA).kraus ab.1 * S.pathProj .zero)
            = (lowPath0Rot S θ.VB)ᴴ *
                ((LC.box1 S pB ηB r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus ab.2 *
                  ((LC.box1 S pA ηA 1 θ.Xh θ.Zh θ.UA).kraus ab.1 * S.pathProj .zero)) := by
                simp only [Matrix.mul_assoc]
          _ = (lowPath0Rot S θ.VB)ᴴ *
                ((LC.box1 S pB ηB r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus ab.2 *
                  (S.pathProj .one *
                    ((LC.box1 S pA ηA 1 θ.Xh θ.Zh θ.UA).kraus ab.1 * S.pathProj .zero))) := by
                rw [hAact.2]
          _ = ((lowPath0Rot S θ.VB)ᴴ *
                ((LC.box1 S pB ηB r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus ab.2 *
                  S.pathProj .one)) *
              ((LC.box1 S pA ηA 1 θ.Xh θ.Zh θ.UA).kraus ab.1 * S.pathProj .zero) := by
                simp only [Matrix.mul_assoc]
      rw [hrew]
      exact hB.mul_right hA.1
    · simp only [F, ↓reduceIte, lowRetPair, LC.boxA1, LC.boxB1]
      have hB := TCInterfacesAAux.box1_kraus_pathProj_zero S pB ηB r θ.Yh
        (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB ab.2
      have hA0 := TCInterfacesAAux.box1_kraus_pathProj_zero S pA ηA 1 θ.Xh θ.Zh θ.UA ab.1
      have hAact := TCInterfacesAAux.box1_kraus_pathProj_zero_active S pA ηA θ.Xh θ.Zh θ.UA ab.1
      have hA1 := TCInterfacesAAux.lowPath0Rot_adj_mul_box1_kraus_pathProj_one S pA ηA 1 θ.Xh
        θ.Zh θ.UA ab.1
      have hA0' : (lowPath0Rot S θ.UA)ᴴ *
          ((LC.box1 S pA ηA 1 θ.Xh θ.Zh θ.UA).kraus ab.1 * S.pathProj .zero) =
          (LC.box1 S pA ηA 1 θ.Xh θ.Zh θ.UA).kraus ab.1 * S.pathProj .zero :=
        TCInterfacesAAux.lowPath0Rot_adj_mul_of_path0_zero S θ.UA hAact.1
      have hrew : (lowPath0Rot S θ.UA)ᴴ *
          ((LC.box1 S pA ηA 1 θ.Xh θ.Zh θ.UA).kraus ab.1 *
            (LC.box1 S pB ηB r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus ab.2 *
            S.pathProj .zero) =
          ((lowPath0Rot S θ.UA)ᴴ *
            ((LC.box1 S pA ηA 1 θ.Xh θ.Zh θ.UA).kraus ab.1 * S.pathProj .one)) *
            ((LC.box1 S pB ηB r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus ab.2 *
              S.pathProj .zero) +
          ((LC.box1 S pA ηA 1 θ.Xh θ.Zh θ.UA).kraus ab.1 * S.pathProj .zero) *
            ((LC.box1 S pB ηB r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus ab.2 *
              S.pathProj .zero) := by
        calc (lowPath0Rot S θ.UA)ᴴ *
              ((LC.box1 S pA ηA 1 θ.Xh θ.Zh θ.UA).kraus ab.1 *
                (LC.box1 S pB ηB r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus ab.2 *
                S.pathProj .zero)
            = (lowPath0Rot S θ.UA)ᴴ *
                ((LC.box1 S pA ηA 1 θ.Xh θ.Zh θ.UA).kraus ab.1 *
                  ((LC.box1 S pB ηB r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus ab.2 *
                    S.pathProj .zero)) := by
                simp only [Matrix.mul_assoc]
          _ = (lowPath0Rot S θ.UA)ᴴ *
                ((LC.box1 S pA ηA 1 θ.Xh θ.Zh θ.UA).kraus ab.1 *
                  ((S.pathProj .zero + S.pathProj .one) *
                    ((LC.box1 S pB ηB r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus ab.2 *
                      S.pathProj .zero))) := by
                rw [hB.2]
          _ = ((lowPath0Rot S θ.UA)ᴴ *
                ((LC.box1 S pA ηA 1 θ.Xh θ.Zh θ.UA).kraus ab.1 * S.pathProj .zero)) *
                ((LC.box1 S pB ηB r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus ab.2 *
                  S.pathProj .zero) +
              ((lowPath0Rot S θ.UA)ᴴ *
                ((LC.box1 S pA ηA 1 θ.Xh θ.Zh θ.UA).kraus ab.1 * S.pathProj .one)) *
                ((LC.box1 S pB ηB r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus ab.2 *
                  S.pathProj .zero) := by
                simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          _ = _ := by rw [hA0', add_comm]
      rw [hrew]
      exact (hA1.mul_right hB.1).add_right (hA0.1.mul_right hB.1)
  have hfix : LC.parityX S *ᵥ
      ((lowCorr S π θ)ᴴ *ᵥ
        LC.idealBranch (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso
          (LC.basisInput S π) ab) =
      (lowCorr S π θ)ᴴ *ᵥ
        LC.idealBranch (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso
          (LC.basisInput S π) ab := by
    refine TCInterfacesAAux.parityX_mulVec_of_commute_Xh S (LC.orderCtrl π) F hF_comm
      ((Real.sqrt (Fintype.card (Dat k × Fin 2)) : ℂ)⁻¹) _ ?_
    rintro ⟨⟨ctrl, x⟩, ⟨c, ⟨u, h'⟩⟩⟩
    have hmulv :
        (lowCorr S π θ)ᴴ *ᵥ
            LC.idealBranch (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso
              (LC.basisInput S π) ab =
          (((lowCorrOut S π θ)ᴴ *
              switchKrausFull ((LC.boxA1 S pA ηA θ).kraus ab.1)
                ((LC.boxB1 S pB ηB r θ).kraus ab.2)) ⊗ₖ (1 : CMatrix (LC.Ref k))) *ᵥ
            LC.basisInput S π := by
      simp only [LC.idealBranch, EnvBox.krausOf_iso, lowCorr, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hmulv]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (LC.orderCtrl π)]
    · rw [Finset.sum_eq_single (S.lvl .zero h' u)]
      · rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single u]
          · rw [Finset.sum_eq_single h']
            · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one,
                LC.basisInput_apply, LC.targetVec_apply, ↓reduceIte]
              by_cases hc : c = 0
              · subst hc
                simp only [and_self, ↓reduceIte, mul_comm]
                have hMentry :
                    ((lowCorrOut S π θ)ᴴ *
                      switchKrausFull ((LC.boxA1 S pA ηA θ).kraus ab.1)
                        ((LC.boxB1 S pB ηB r θ).kraus ab.2)) (ctrl, x)
                      (LC.orderCtrl π, S.lvl .zero h' u) =
                    if ctrl = LC.orderCtrl π then F x (S.lvl .zero h' u) else 0 := by
                  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (LC.orderCtrl π)]
                  · have hFentry :
                        F x (S.lvl .zero h' u) =
                        ((lowPath0Rot S (lowRetPair π θ))ᴴ *
                          (if π then (LC.boxA1 S pA ηA θ).kraus ab.1 *
                              (LC.boxB1 S pB ηB r θ).kraus ab.2
                            else (LC.boxB1 S pB ηB r θ).kraus ab.2 *
                              (LC.boxA1 S pA ηA θ).kraus ab.1)) x (S.lvl .zero h' u) := by
                      dsimp only [F]
                      rw [← Matrix.mul_assoc, Matrix.mul_apply,
                        Finset.sum_eq_single (S.lvl .zero h' u)]
                      · simp [S.pathProj_apply]
                      · intro y _ hy
                        simp [S.pathProj_apply, hy]
                      · intro hm; exact absurd (Finset.mem_univ _) hm
                    by_cases hct : ctrl = LC.orderCtrl π
                    · subst hct
                      simp only [↓reduceIte, hFentry, Matrix.mul_apply]
                      refine Finset.sum_congr rfl fun x' _ => ?_
                      have hC : (lowCorrOut S π θ)ᴴ (LC.orderCtrl π, x) (LC.orderCtrl π, x') =
                          (lowPath0Rot S (lowRetPair π θ))ᴴ x x' := by
                        simp [lowCorrOut, Matrix.conjTranspose_apply]
                      have hSW : switchKrausFull ((LC.boxA1 S pA ηA θ).kraus ab.1)
                            ((LC.boxB1 S pB ηB r θ).kraus ab.2) (LC.orderCtrl π, x')
                            (LC.orderCtrl π, S.lvl .zero h' u) =
                          (if π then (LC.boxA1 S pA ηA θ).kraus ab.1 *
                              (LC.boxB1 S pB ηB r θ).kraus ab.2
                            else (LC.boxB1 S pB ηB r θ).kraus ab.2 *
                              (LC.boxA1 S pA ηA θ).kraus ab.1) x' (S.lvl .zero h' u) := by
                        cases π <;> simp [switchKrausFull, LC.orderCtrl]
                      rw [hC, hSW]
                    · simp only [hct, ↓reduceIte]
                      refine Finset.sum_eq_zero fun x' _ => ?_
                      have hC : (lowCorrOut S π θ)ᴴ (ctrl, x) (LC.orderCtrl π, x') = 0 := by
                        simp [lowCorrOut, Matrix.conjTranspose_apply, Matrix.one_apply, Ne.symm hct]
                      rw [hC, zero_mul]
                  · intro ctrl' _ hctrl'
                    refine Finset.sum_eq_zero fun x' _ => ?_
                    simp [switchKrausFull, hctrl']
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                rw [hMentry]
                by_cases hct : ctrl = LC.orderCtrl π <;> simp [hct]
              · simp [hc]
            · intro h'' _ hh''
              simp [Ne.symm hh'']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro u' _ hu'
            refine Finset.sum_eq_zero fun h'' _ => ?_
            simp [Ne.symm hu']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro c' _ hc'
          refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun h'' _ => ?_
          simp [Ne.symm hc']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro y _ hy
        refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun u' _ =>
          Finset.sum_eq_zero fun h'' _ => ?_
        by_cases heq : (c, (u, h')) = (c', (u', h''))
        · cases heq
          simp [LC.basisInput_apply, LC.targetVec_apply, hy]
        · simp [Matrix.kroneckerMap_apply, heq]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro ctrl' _ hctrl'
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun c' _ =>
        Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun h'' _ => ?_
      simp [LC.basisInput_apply, hctrl']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self, smul_zero,
    dotProduct_zero]

end Corrections

end

end Indefinite.TC
