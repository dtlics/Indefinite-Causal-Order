import Indefinite.TCInterfaces

/-!
# Regime-2 cancellation table, part A: support, commutations and flip-odd centering (`LCTableVA`)

First, self-contained part of `LCTableV`, split off by the size rule of Tier C outline
Part 3.2.  Consumers (`LCTableG`)
import `Indefinite.LCTableV` only, which imports and re-exports this file.

**Paper.**  Appendix B (`sections/force.tex`, `sec:follow`, eq. `(rotations)`, eq. `(calibration)`
and the cancellation table): in the regime-2 family at `τ = 0`, every ordinary call flips `h` by a
fresh fair bit (`x_s` at `A`, `y_t` at `B`).  After averaging the sampling coin at the current slot
and cancelling later sample measurements, any test carrying the fair sign of slot `t` on ordinary
labels (with weights acting only on data registers and earlier samples) is centered at slot `t`.

**Plan.**  Tier C outline Part 5.3 (rows `LCTableV`, `LCTableG`), Part 3.2 (split rule);
lower-bound outline C44 (cases 1–7), FL-21, FL-22, FL-23 and §5.4 entries `LCTableV`, `LCTableG`.

## Contents

* `slotsLT`, `commute_wtEnvReg_of_suppLT`, `suppLT_sampEnvSet`, `suppLE_wtEnvReg` and support
  corollaries (`suppLE_oEnv`, `suppLE_wtOrdProjEnv`, `suppLE_wtOrdSignEnv`, `suppLE_Ui`,
  `suppLE_op1_slotOut`, `suppLE_Ds`, `suppLT_zero_op1_ref`, `suppLE_Jref`, `suppLE_Est`).
* Diagonal single-slot operators factoring through `ordSignKey` (`wtOrdProjEnv`, `wtOrdSignEnv`,
  `W.oEnv`): `wtEnvReg_diagonal_apply`, `wtOrdProjEnv_mul_wtOrdSignEnv`,
  `wtOrdSignEnv_mul_wtOrdProjEnv`, `oEnv_mul_self`, `commute_wtEnvReg_diag_uSupp`,
  `commute_wtEnvReg_diag_op1_slotOut`, `commute_wtEnvReg_ordKey_{uSupp,op1_slotOut,Est,Jref}`,
  `commute_Jref_Ui_of_pattern_ne`, `commute_Jref_Est`, `isHermitian_mul_of_commute`,
  `compressRefEnv_isHermitian`, `indepH'_Jref`, `indepH'_compressRefEnv`.
* Coin-flip involution (`flipLab2`, `flipSumLab2`, `flipOptLab2`, `flipEnvAt`, `flipEnvAtEquiv`),
  `OrdFlipEvenAt`, `OrdFlipOddAt`, closure lemmas, `ordFlipEvenAt_{of_suppLT,of_uSupp,op1_slotOut,
  Jref,Est}`, `ordFlipOddAt_wtOrdSignEnv`, `branchA2_ord_gram_flip`, `branchB2_ord_gram_flip`, and
  **`centeredTest_of_ordFlipOddAt`** (covering both `LCTableV` Case 2 and `LCTableG` Cases 5–6).

## Proof routes

1. `commute_wtEnvReg_of_suppLT`: entrywise (`Matrix.mul_apply`, `Fintype.sum_prod_type`,
   `envToRefEnv`, `wtEnvReg_apply`).  The intermediate `κ'` is `update κ₁ j c`; `hX` with `τ ≤ j`
   forces `c = κ₂ j`, agreement of `κ₁, κ₂` on `l ≥ τ` (`l ≠ j`), and `cutEnv τ (update κ₁ j c) =
   cutEnv τ κ₁`.  The other order gives the same formula.
2. `suppLT_sampEnvSet`: entrywise from `sampEnvSet`.  For `j ≥ τ`, `j ∉ I`, so the `j`-th factor is
   `1 (κ₁ j) (κ₂ j)`; if `κ₁, κ₂` agree for `j ≥ τ`, those factors are `1` on both `(κ₁, κ₂)` and
   `(cutEnv τ κ₁, cutEnv τ κ₂)`.
3. `commute_wtEnvReg_diag_op1_slotOut`: entrywise via `wtEnvReg_diagonal_apply` and
   `TC.Lens.link_eq_some_iff` for `TC.slotOutLens j` (`j ≠ t` gives `κ₁ t = κ₂ t`; `j = t` uses
   `hd`).
4. `ordFlipEvenAt_of_uSupp`: `hX.preserve` gives `(wtOrdPart (κ₁ t)).isSome = (wtOrdPart (κ₂ t)).isSome`.
   For `flipEnvAt t`-invariance, use `uVal (flipOptLab2 c) = uVal c`, `uSkel (flipOptLab2 c) =
   flipOptLab2 (uSkel c)` and `hX.dependsOnlyU` (when the preservation condition fails, both sides
   vanish by `hX.preserve`).
5. `ordFlipEvenAt_op1_slotOut`: entrywise via `TC.Lens.link_eq_some_iff` for `TC.slotOutLens j`,
   noting that `slotOutLens j` preserves `(wtOrdPart (κ t)).isSome` and commutes with `flipEnvAt t`.
6. `branchA2_ord_gram_flip`, `branchB2_ord_gram_flip`: expand `flipWire`, `S.conjTranspose_coreOp`,
   `S.coreOp_mul_coreOp`, `Matrix.single_mul_single_*`, and unitarity of `gate2 θ.G/U/V`.  Cross
   terms vanish by path orthogonality; the qubit matching `h₁ + f₁ = h₂ + f₂` gives `h₁ = h₂ + f₁ +
   f₂`, invariant under `(f₁, f₂) ↦ (f₁ + 1, f₂ + 1)`.
7. `centeredTest_of_ordFlipOddAt`: entrywise via `slotOp_apply`, `liftRun_apply`.  At `m₁ = m₂`,
   `κ₁ t = κ₂ t = none`, the entry is `∑ l₁ l₂, X (r₁, update κ₁ t (some l₁)) (r₂, update κ₂ t
   (some l₂)) * ((K_t l₁)ᴴ * K_t l₂) x₁ x₂`; `hX.1` restricts to ordinary labels, and reindexing by
   `flipSumLab2` negates `X` (`hX.2`) while preserving `(K_t l₁)ᴴ * K_t l₂`
   (`branchA2_ord_gram_flip`, `branchB2_ord_gram_flip`, `boxA2_tau_zero`, `krausOf_boxB2`).

Private helpers go in the namespace `Indefinite.LC.LCTableVAAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix QIT

namespace Indefinite.LC

noncomputable section

/-! ### Slot subsets and `SuppLT`/`SuppLE` lemmas -/

section Support

variable {k D L : ℕ}

/-- The slots strictly before `t`: `{j : Fin L | (j : ℕ) < t}`. -/
def slotsLT (L : ℕ) (t : Fin L) : Finset (Fin L) :=
  Finset.univ.filter fun j : Fin L => (j : ℕ) < t

/-- Any single-slot environment operator at `j ≥ τ` commutes with any test supported before `τ`
(discharges `hact` of `WeightData.compressRefEnvSet_eq_of_subset`). -/
theorem commute_wtEnvReg_of_suppLT {τ : ℕ} {X : CMatrix (RefEnv2 L k)} (hX : SuppLT τ X)
    {j : Fin L} (hj : τ ≤ (j : ℕ)) (M : CMatrix (Option (Lab2 k ⊕ Lab2 k))) :
    Commute (envToRefEnv (wtEnvReg j M)) X := by
  show envToRefEnv (wtEnvReg j M) * X = X * envToRefEnv (wtEnvReg j M)
  ext ⟨r₁, κ₁⟩ ⟨r₂, κ₂⟩
  have hcut_upd : ∀ (κ : Env2 L k) (c : Option (Lab2 k ⊕ Lab2 k)),
      cutEnv τ (Function.update κ j c) = cutEnv τ κ := fun κ c => funext fun l => by
    simp only [cutEnv_apply]
    split_ifs with hlt
    · exact Function.update_of_ne (fun h => by subst h; omega) _ _
    · rfl
  have hlhs : (envToRefEnv (wtEnvReg j M) * X) (r₁, κ₁) (r₂, κ₂) =
      M (κ₁ j) (κ₂ j) *
        if ∀ l : Fin L, τ ≤ (l : ℕ) → l ≠ j → κ₁ l = κ₂ l
        then X (r₁, cutEnv τ κ₁) (r₂, cutEnv τ κ₂) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₁]
    · rw [Finset.sum_eq_single (Function.update κ₁ j (κ₂ j))]
      · simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
          wtEnvReg_apply, Function.update_idem, ↓reduceIte, Function.update_self]
        rw [hX r₁ r₂ (Function.update κ₁ j (κ₂ j)) κ₂, hcut_upd]
        have hiff : (∀ l : Fin L, τ ≤ (l : ℕ) → Function.update κ₁ j (κ₂ j) l = κ₂ l) ↔
            (∀ l : Fin L, τ ≤ (l : ℕ) → l ≠ j → κ₁ l = κ₂ l) := by
          constructor <;> intro h l hl
          · intro hlj
            simpa [Function.update_of_ne hlj] using h l hl
          · by_cases hlj : l = j
            · subst hlj; simp
            · simpa [Function.update_of_ne hlj] using h l hl hlj
        rw [if_congr hiff rfl rfl]
      · intro κ' _ hne
        simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
          wtEnvReg_apply]
        by_cases hu : Function.update κ₁ j none = Function.update κ' j none
        · rw [if_pos hu, hX r₁ r₂ κ' κ₂]
          split_ifs with hall
          · exfalso; apply hne; funext l
            by_cases hlj : l = j
            · subst hlj; simpa using hall l hj
            · simpa [Function.update_of_ne hlj] using (congrFun hu l).symm
          · simp
        · rw [if_neg hu, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun κ' _ => by
        simp [envToRefEnv, Matrix.one_apply_ne hr'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrhs : (X * envToRefEnv (wtEnvReg j M)) (r₁, κ₁) (r₂, κ₂) =
      (if ∀ l : Fin L, τ ≤ (l : ℕ) → l ≠ j → κ₁ l = κ₂ l
       then X (r₁, cutEnv τ κ₁) (r₂, cutEnv τ κ₂) else 0) * M (κ₁ j) (κ₂ j) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₂]
    · rw [Finset.sum_eq_single (Function.update κ₂ j (κ₁ j))]
      · simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
          wtEnvReg_apply, Function.update_idem, ↓reduceIte, Function.update_self]
        rw [hX r₁ r₂ κ₁ (Function.update κ₂ j (κ₁ j)), hcut_upd]
        have hiff : (∀ l : Fin L, τ ≤ (l : ℕ) → κ₁ l = Function.update κ₂ j (κ₁ j) l) ↔
            (∀ l : Fin L, τ ≤ (l : ℕ) → l ≠ j → κ₁ l = κ₂ l) := by
          constructor <;> intro h l hl
          · intro hlj
            simpa [Function.update_of_ne hlj] using h l hl
          · by_cases hlj : l = j
            · subst hlj; simp
            · simpa [Function.update_of_ne hlj] using h l hl hlj
        rw [if_congr hiff rfl rfl]
      · intro κ' _ hne
        simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
          wtEnvReg_apply]
        by_cases hu : Function.update κ' j none = Function.update κ₂ j none
        · rw [if_pos hu, hX r₁ r₂ κ₁ κ']
          split_ifs with hall
          · exfalso; apply hne; funext l
            by_cases hlj : l = j
            · subst hlj; simpa using (hall l hj).symm
            · simpa [Function.update_of_ne hlj] using congrFun hu l
          · simp
        · rw [if_neg hu, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun κ' _ => by
        simp [envToRefEnv, Matrix.one_apply_ne hr']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs, hrhs, mul_comm]

/-- A sample measurement `sampEnvSet I r` acting only on slots `< τ` is `SuppLT τ`. -/
theorem suppLT_sampEnvSet {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {τ : ℕ} {I : Finset (Fin P.L)} (hI : ∀ j ∈ I, (j : ℕ) < τ) (r : Fin P.L → W.Sm) :
    SuppLT τ (envToRefEnv (W.sampEnvSet I r)) := by
  intro r₁ r₂ κ₁ κ₂
  simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  by_cases hrr : r₁ = r₂
  · subst hrr
    simp only [↓reduceIte]
    by_cases htail : ∀ j : Fin P.L, τ ≤ (j : ℕ) → κ₁ j = κ₂ j
    · rw [if_pos htail]
      change (∏ j : Fin P.L, (if j ∈ I then W.sampK j (r j) else 1) (κ₁ j) (κ₂ j)) =
        ∏ j : Fin P.L, (if j ∈ I then W.sampK j (r j) else 1) (cutEnv τ κ₁ j) (cutEnv τ κ₂ j)
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hlt : (j : ℕ) < τ
      · simp only [cutEnv_apply, if_pos hlt]
      · have hjnot : j ∉ I := fun hj => hlt (hI j hj)
        simp only [hjnot, ↓reduceIte, cutEnv_apply, if_neg hlt, Matrix.one_apply,
          htail j (not_lt.mp hlt)]
    · rw [if_neg htail]
      push Not at htail
      obtain ⟨j, hge, hne⟩ := htail
      have hjnot : j ∉ I := fun hj => (not_lt.mpr hge) (hI j hj)
      change (∏ i : Fin P.L, (if i ∈ I then W.sampK i (r i) else 1) (κ₁ i) (κ₂ i)) = 0
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjnot, Matrix.one_apply_ne hne])
  · simp [hrr]

/-- A single-slot environment operator at slot `j` is supported up to `j`. -/
theorem suppLE_wtEnvReg (j : Fin L) (M : CMatrix (Option (Lab2 k ⊕ Lab2 k))) :
    SuppLE (j : ℕ) (envToRefEnv (wtEnvReg j M)) := by
  intro r r' κ κ'
  simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, wtEnvReg_apply]
  have hcj : cutEnv ((j : ℕ) + 1) κ j = κ j := by simp [cutEnv_apply]
  have hcj' : cutEnv ((j : ℕ) + 1) κ' j = κ' j := by simp [cutEnv_apply]
  have hiff : Function.update κ j none = Function.update κ' j none ↔
      (∀ l : Fin L, (j : ℕ) + 1 ≤ (l : ℕ) → κ l = κ' l) ∧
      Function.update (cutEnv ((j : ℕ) + 1) κ) j none =
        Function.update (cutEnv ((j : ℕ) + 1) κ') j none := by
    constructor
    · intro h
      refine ⟨fun l hl => ?_, funext fun l => ?_⟩
      · have hne : l ≠ j := fun heq => by subst heq; omega
        simpa [Function.update_of_ne hne] using congrFun h l
      · by_cases hlj : l = j
        · subst hlj; simp
        · simp only [Function.update_of_ne hlj, cutEnv_apply]
          split_ifs
          · simpa [Function.update_of_ne hlj] using congrFun h l
          · rfl
    · rintro ⟨hge, hcut⟩
      funext l
      by_cases hlj : l = j
      · subst hlj; simp
      · simp only [Function.update_of_ne hlj]
        by_cases hlt : (l : ℕ) < (j : ℕ) + 1
        · simpa [Function.update_of_ne hlj, cutEnv_apply, hlt] using congrFun hcut l
        · exact hge l (Nat.le_of_not_lt hlt)
  by_cases hge : ∀ l : Fin L, (j : ℕ) + 1 ≤ (l : ℕ) → κ l = κ' l
  · rw [if_pos hge, hcj, hcj']
    have hiff' : Function.update κ j none = Function.update κ' j none ↔
        Function.update (cutEnv ((j : ℕ) + 1) κ) j none =
          Function.update (cutEnv ((j : ℕ) + 1) κ') j none :=
      ⟨fun h => (hiff.mp h).2, fun h => hiff.mpr ⟨hge, h⟩⟩
    simp only [hiff']
  · rw [if_neg hge]
    have hne : Function.update κ j none ≠ Function.update κ' j none := fun h => hge (hiff.mp h).1
    simp [hne]

theorem suppLE_wtOrdProjEnv (j : Fin L) :
    SuppLE (j : ℕ) (envToRefEnv (wtOrdProjEnv (L := L) (k := k) j)) :=
  suppLE_wtEnvReg j (wtOrdProjReg k)

theorem suppLE_wtOrdSignEnv (j : Fin L) :
    SuppLE (j : ℕ) (envToRefEnv (wtOrdSignEnv (L := L) (k := k) j)) :=
  suppLE_wtEnvReg j (wtOrdSignReg k)

theorem suppLE_oEnv {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (i : Fin P.L) (r : Fin P.L → W.Sm) :
    SuppLE (i : ℕ) (envToRefEnv (W.oEnv i r)) := by
  unfold WeightData.oEnv; split_ifs
  · exact suppLE_wtOrdProjEnv i
  · rw [envToRefEnv_zero]; exact suppLT_zero _

theorem suppLE_Ui {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (i : Fin P.L) (r : Fin P.L → W.Sm) (Q : CMatrix (TC.Dat k)) :
    SuppLE (i : ℕ) (envToRefEnv (W.Ui i r Q)) :=
  (W.Ui_uSupp i r Q).suppLE_envToRefEnv (fun j hj => by simp [boxMask, not_le.mpr hj])

theorem suppLE_op1_slotOut (j : Fin L) (A : CMatrix (TC.Dat k)) :
    SuppLE (j : ℕ) (envToRefEnv ((wtEnvRegs L k).op1 (.slotOut j) A)) := by
  rw [← wtRefEnvRegs_op1_slotOut, wtRefEnvRegs, refEnv_op1_slotOut_eq_regOp]
  exact suppLE_regOp j _

theorem suppLE_Ds {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s : Fin P.L) (r : Fin P.L → W.Sm) (Q : CMatrix (TC.Dat k)) :
    SuppLE (s : ℕ) (envToRefEnv (W.Ds s r Q)) :=
  suppLE_op1_slotOut s _

theorem suppLT_zero_op1_ref (A : CMatrix (TC.Dat k)) :
    SuppLT 0 ((wtRefEnvRegs L k).op1 .ref A) := by
  rw [wtRefEnvRegs, TC.Regs.refEnv_op1_ref]
  intro r r' κ κ'
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, cutEnv_zero]
  by_cases h : κ = κ'
  · subst h; simp
  · have h' : ¬∀ j : Fin L, κ j = κ' j := fun hf => h (funext hf)
    simp [h, h']

theorem suppLE_Jref {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s : Fin P.L) (r : Fin P.L → W.Sm) :
    SuppLE (s : ℕ) (W.Jref s r) := by
  rw [W.Jref_expand s r]
  refine SuppLT.smul (SuppLT.sum _ fun H _ => ?_) _
  exact ((suppLT_zero_op1_ref (pauli H)).mono (Nat.zero_le _)).mul (suppLE_Ui W s r (pauli H)ᵀ)

theorem suppLE_Est {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {s t : Fin P.L} (hst : (s : ℕ) < t) (r : Fin P.L → W.Sm) :
    SuppLE (t : ℕ) (envToRefEnv (W.Est s t r)) := by
  rw [W.E_expand (Fin.ne_of_lt hst) r, envToRefEnv_smul, envToRefEnv_sum]
  refine SuppLT.smul (SuppLT.sum _ fun Q _ => ?_) _
  rw [envToRefEnv_mul]
  exact ((suppLE_Ds W s r (pauli Q)).mono (Nat.succ_le_succ hst.le)).mul
    (suppLE_op1_slotOut t (pauli Q)ᵀ)

end Support

/-! ### Diagonal single-slot operators, commutations, Hermiticity and `IndepH'` -/

section DiagCommute

variable {k D L : ℕ}

/-- Ordinary-label coin key: `some f` on an ordinary label with flip bit `f`, `none` elsewhere.
All three of `wtOrdProjEnv`, `wtOrdSignEnv` and `W.oEnv` are diagonal in `ordSignKey`. -/
def ordSignKey (c : Option (Lab2 k ⊕ Lab2 k)) : Option (Fin 2) :=
  (wtOrdPart c).map fun q => q.2.1

theorem ordSignKey_uSkel (c : Option (Lab2 k ⊕ Lab2 k)) : ordSignKey (uSkel c) = ordSignKey c := by
  rcases c with _ | (l | l) <;> try rfl
  · cases l <;> rfl
  · cases l <;> rfl

theorem ordSignKey_outSet (c : Option (Lab2 k ⊕ Lab2 k)) (w : TC.Dat k) :
    ordSignKey ((TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.set c w) =
      ordSignKey c := by
  rcases c with _ | (l | l) <;> try rfl
  · cases l <;> rfl
  · cases l <;> rfl

theorem wtOrdProjEnv_eq_diag (t : Fin L) :
    wtOrdProjEnv (L := L) (k := k) t =
      wtEnvReg t (Matrix.diagonal ((fun o : Option (Fin 2) =>
        if o.isSome then (1 : ℂ) else 0) ∘ ordSignKey)) := by
  rw [wtOrdProjEnv, wtOrdProjReg]; congr 2; funext c; simp [ordSignKey]

theorem wtOrdSignEnv_eq_diag (t : Fin L) :
    wtOrdSignEnv (L := L) (k := k) t =
      wtEnvReg t (Matrix.diagonal ((fun o : Option (Fin 2) =>
        match o with | some f => (flowSign f : ℂ) | none => 0) ∘ ordSignKey)) := by
  rw [wtOrdSignEnv, wtOrdSignReg]; congr 2; funext c
  simp only [ordSignKey, Function.comp_apply]
  cases wtOrdPart c <;> simp

theorem oEnv_eq_diag {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (t : Fin P.L) (r : Fin P.L → W.Sm) :
    W.oEnv t r = wtEnvReg t (Matrix.diagonal ((fun o : Option (Fin 2) =>
      if r t = W.tails ∧ o.isSome then (1 : ℂ) else 0) ∘ ordSignKey)) := by
  unfold WeightData.oEnv
  by_cases h : r t = W.tails
  · simp only [h, ↓reduceIte, true_and, wtOrdProjEnv_eq_diag]
  · simp only [h, ↓reduceIte, false_and]
    ext κ₁ κ₂; simp [wtEnvReg_apply, Matrix.diagonal_apply]

theorem wtEnvReg_diagonal_apply (t : Fin L) (d : Option (Lab2 k ⊕ Lab2 k) → ℂ)
    (κ₁ κ₂ : Env2 L k) :
    wtEnvReg t (Matrix.diagonal d) κ₁ κ₂ = if κ₁ = κ₂ then d (κ₁ t) else 0 := by
  rw [wtEnvReg_apply]
  by_cases h : κ₁ = κ₂
  · subst h; simp
  · by_cases hu : Function.update κ₁ t none = Function.update κ₂ t none
    · rw [if_pos hu, if_neg h]
      have hne : κ₁ t ≠ κ₂ t := fun hEq => h (funext fun j => by
        by_cases hj : j = t
        · subst hj; exact hEq
        · simpa [Function.update_of_ne hj] using congrFun hu j)
      simp [Matrix.diagonal_apply_ne _ hne]
    · rw [if_neg hu, if_neg h]

theorem wtEnvReg_diagonal_commute (t t' : Fin L) (d d' : Option (Lab2 k ⊕ Lab2 k) → ℂ) :
    Commute (wtEnvReg t (Matrix.diagonal d)) (wtEnvReg t' (Matrix.diagonal d')) := by
  show wtEnvReg t (Matrix.diagonal d) * wtEnvReg t' (Matrix.diagonal d') =
    wtEnvReg t' (Matrix.diagonal d') * wtEnvReg t (Matrix.diagonal d)
  ext κ₁ κ₂
  simp only [Matrix.mul_apply, wtEnvReg_diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs with h
  · subst h; ring
  · rfl

theorem wtOrdProjEnv_mul_wtOrdSignEnv (j : Fin L) :
    wtOrdProjEnv (L := L) (k := k) j * wtOrdSignEnv j = wtOrdSignEnv j := by
  rw [wtOrdProjEnv, wtOrdSignEnv, ← wtEnvReg_mul]
  congr 1; rw [wtOrdProjReg, wtOrdSignReg, Matrix.diagonal_mul_diagonal]
  congr 1; funext c; cases wtOrdPart c <;> simp

theorem wtOrdSignEnv_mul_wtOrdProjEnv (j : Fin L) :
    wtOrdSignEnv (L := L) (k := k) j * wtOrdProjEnv j = wtOrdSignEnv j := by
  rw [wtOrdProjEnv, wtOrdSignEnv, ← wtEnvReg_mul]
  congr 1; rw [wtOrdProjReg, wtOrdSignReg, Matrix.diagonal_mul_diagonal]
  congr 1; funext c; cases wtOrdPart c <;> simp

theorem oEnv_mul_self {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (i : Fin P.L) (r : Fin P.L → W.Sm) :
    W.oEnv i r * W.oEnv i r = W.oEnv i r := by
  unfold WeightData.oEnv; split_ifs
  · rw [wtOrdProjEnv, ← wtEnvReg_mul, wtOrdProjReg_mul_self]
  · simp

/-- A diagonal single-slot operator invariant under `uSkel` commutes with every `USupp` matrix. -/
theorem commute_wtEnvReg_diag_uSupp {mask : Fin L → Bool} {X : CMatrix (Env2 L k)}
    (hX : USupp mask X) (t : Fin L) {d : Option (Lab2 k ⊕ Lab2 k) → ℂ}
    (hd : ∀ c, d (uSkel c) = d c) :
    Commute (wtEnvReg t (Matrix.diagonal d)) X := by
  show wtEnvReg t (Matrix.diagonal d) * X = X * wtEnvReg t (Matrix.diagonal d)
  ext κ₁ κ₂
  simp only [Matrix.mul_apply, wtEnvReg_diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hx : X κ₁ κ₂ = 0
  · simp [hx]
  · have hp := hX.preserve κ₁ κ₂ hx
    have hdeq : d (κ₁ t) = d (κ₂ t) := by
      cases hm : mask t
      · rw [hp.1 t hm]
      · rw [← hd (κ₁ t), ← hd (κ₂ t), hp.2 t hm]
    rw [hdeq, mul_comm]

/-- A diagonal single-slot operator invariant under writing the `v`-register commutes with every
`op1 (.slotOut j) A`. -/
theorem commute_wtEnvReg_diag_op1_slotOut (t j : Fin L) (A : CMatrix (TC.Dat k))
    {d : Option (Lab2 k ⊕ Lab2 k) → ℂ}
    (hd : ∀ c w,
      d ((TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.set c w) = d c) :
    Commute (wtEnvReg t (Matrix.diagonal d)) ((wtEnvRegs L k).op1 (.slotOut j) A) := by
  show wtEnvReg t (Matrix.diagonal d) * (TC.slotOutLens j).op A =
    (TC.slotOutLens j).op A * wtEnvReg t (Matrix.diagonal d)
  ext κ₁ κ₂
  simp only [Matrix.mul_apply, wtEnvReg_diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [TC.Lens.op_apply]
  cases hl : (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) j).link κ₁ κ₂ with
  | none => simp
  | some q =>
    have hset : (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) j).set κ₁ q.2 = κ₂ :=
      ((TC.Lens.link_eq_some_iff (TC.slotOutLens_lawful j)).mp hl).2
    have hdeq : d (κ₁ t) = d (κ₂ t) := by
      rw [← hset]
      by_cases htj : t = j
      · subst htj
        simp only [TC.slotOutLens, TC.Lens.pi, Function.update_self]
        exact (hd (κ₁ t) q.2).symm
      · simp [TC.slotOutLens, TC.Lens.pi, Function.update_of_ne htj]
    simp only [Option.elim_some, hdeq, mul_comm]

theorem commute_envToRefEnv {X Y : CMatrix (Env2 L k)} (h : Commute X Y) :
    Commute (envToRefEnv X) (envToRefEnv Y) := by
  show envToRefEnv X * envToRefEnv Y = envToRefEnv Y * envToRefEnv X
  rw [← envToRefEnv_mul, ← envToRefEnv_mul, h.eq]

/-- Any diagonal single-slot operator factoring through `ordSignKey` (`wtOrdProjEnv`, `wtOrdSignEnv`,
`W.oEnv`) commutes with every `USupp` matrix, `op1 (.slotOut _)`, `W.Est` and `W.Jref`. -/
theorem commute_ordKey_uSupp {mask : Fin L → Bool} {X : CMatrix (Env2 L k)} (hX : USupp mask X)
    (t : Fin L) (g : Option (Fin 2) → ℂ) :
    Commute (wtEnvReg t (Matrix.diagonal (g ∘ ordSignKey))) X :=
  commute_wtEnvReg_diag_uSupp hX t fun c => congrArg g (ordSignKey_uSkel c)

theorem commute_ordKey_op1_slotOut (t j : Fin L) (A : CMatrix (TC.Dat k))
    (g : Option (Fin 2) → ℂ) :
    Commute (wtEnvReg t (Matrix.diagonal (g ∘ ordSignKey)))
      ((wtEnvRegs L k).op1 (.slotOut j) A) :=
  commute_wtEnvReg_diag_op1_slotOut t j A fun c w => congrArg g (ordSignKey_outSet c w)

theorem commute_ordKey_Est {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (t : Fin P.L) {s t' : Fin P.L} (hst' : s ≠ t') (r : Fin P.L → W.Sm)
    (g : Option (Fin 2) → ℂ) :
    Commute (wtEnvReg t (Matrix.diagonal (g ∘ ordSignKey))) (W.Est s t' r) := by
  rw [W.E_expand hst' r]
  exact Commute.smul_right (Commute.sum_right _ _ _ fun Q _ =>
    (commute_ordKey_op1_slotOut t s _ g).mul_right (commute_ordKey_op1_slotOut t t' _ g)) _

theorem commute_ordKey_Jref {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (t s : Fin P.L) (r : Fin P.L → W.Sm) (g : Option (Fin 2) → ℂ) :
    Commute (envToRefEnv (wtEnvReg t (Matrix.diagonal (g ∘ ordSignKey)))) (W.Jref s r) := by
  rw [W.Jref_expand s r]
  exact Commute.smul_right (Commute.sum_right _ _ _ fun H _ =>
    (wtRefEnvRegs_op1_ref_comm_envToRefEnv _ _).symm.mul_right
      (commute_envToRefEnv (commute_ordKey_uSupp (W.Ui_uSupp s r _) t g))) _

/-- `J_s(R)` and `𝒰_t(Q)` commute whenever `s` and `t` call different boxes (disjoint `boxMask`s). -/
theorem commute_Jref_Ui_of_pattern_ne {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {s t : Fin P.L} (hpat : P.pattern s ≠ P.pattern t) (r : Fin P.L → W.Sm)
    (Q : CMatrix (TC.Dat k)) :
    Commute (W.Jref s r) (envToRefEnv (W.Ui t r Q)) := by
  have hdisj : ∀ j : Fin P.L, ¬(boxMask P s j = true ∧ boxMask P t j = true) := by
    rintro j ⟨h1, h2⟩; simp only [boxMask, decide_eq_true_eq] at h1 h2
    exact hpat (h1.2.symm.trans h2.2)
  rw [W.Jref_expand s r]
  exact Commute.smul_left (Commute.sum_left _ _ _ fun H _ =>
    (wtRefEnvRegs_op1_ref_comm_envToRefEnv _ _).mul_left
      (commute_envToRefEnv ((W.Ui_uSupp s r _).commute_of_disjoint hdisj (W.Ui_uSupp t r Q)))) _

theorem commute_Jref_Est {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s : Fin P.L) {s' t' : Fin P.L} (hs't' : s' ≠ t') (r : Fin P.L → W.Sm) :
    Commute (W.Jref s r) (envToRefEnv (W.Est s' t' r)) := by
  have h1 : ∀ j A, Commute (W.Jref s r) (envToRefEnv ((wtEnvRegs P.L k).op1 (.slotOut j) A)) := by
    intro j A; rw [W.Jref_expand s r]
    exact Commute.smul_left (Commute.sum_left _ _ _ fun H _ =>
      (wtRefEnvRegs_op1_ref_comm_envToRefEnv _ _).mul_left
        (commute_envToRefEnv ((W.Ui_uSupp s r _).commute_op1_slotOut j A))) _
  rw [W.E_expand hs't' r, envToRefEnv_smul, envToRefEnv_sum]
  refine Commute.smul_right (Commute.sum_right _ _ _ fun Q _ => ?_) _
  rw [envToRefEnv_mul]; exact (h1 s' _).mul_right (h1 t' _)

theorem isHermitian_mul_of_commute {α : Type*} [Fintype α] [DecidableEq α]
    {A B : CMatrix α} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : Commute A B) :
    (A * B).IsHermitian := by
  show (A * B)ᴴ = A * B
  rw [Matrix.conjTranspose_mul, hA.eq, hB.eq, h.eq]

theorem compressRefEnv_isHermitian {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {X : (Fin P.L → W.Sm) → CMatrix (RefEnv2 P.L k)} (hX : ∀ r, (X r).IsHermitian) :
    (W.compressRefEnv X).IsHermitian := by
  show (W.compressRefEnv X)ᴴ = W.compressRefEnv X
  simp only [WeightData.compressRefEnv, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (hX r).eq,
    Matrix.mul_assoc]

theorem indepH'_Jref {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s : Fin P.L) (r : Fin P.L → W.Sm) :
    IndepH' (W.Jref s r) := by
  rw [W.Jref_expand s r]
  refine IndepH'.smul (IndepH'.sum _ fun H _ => ?_) _
  have href : IndepH' ((wtRefEnvRegs P.L k).op1 .ref (pauli H)) := by
    rw [wtRefEnvRegs, TC.Regs.refEnv_op1_ref, wtRefDataLens, TC.Lens.op_snd, TC.Lens.op_fst,
      TC.Lens.op_whole]
    exact indepH'_kron 1 (pauli H) 1
  exact href.mul (indepH'_envToRefEnv _)

theorem indepH'_compressRefEnv {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {X : (Fin P.L → W.Sm) → CMatrix (RefEnv2 P.L k)} (hX : ∀ r, IndepH' (X r)) :
    IndepH' (W.compressRefEnv X) :=
  IndepH'.sum _ fun r _ =>
    ((indepH'_envToRefEnv _).conjTranspose.mul (hX r)).mul (indepH'_envToRefEnv _)

end DiagCommute

/-! ### Coin-flip involution and fair-sign centering (`OrdFlipEvenAt`, `OrdFlipOddAt`) -/

section CoinFlip

variable {k D L : ℕ}

/-- Flip the coin bit `f ↦ f + 1` on ordinary and mark labels of `Lab2 k`, fixing `bot` and
`unused`. -/
def flipLab2 : Equiv.Perm (Lab2 k) where
  toFun
    | .ord f u v => .ord (f + 1) u v
    | .mark f u v => .mark (f + 1) u v
    | .bot => .bot
    | .unused => .unused
  invFun
    | .ord f u v => .ord (f + 1) u v
    | .mark f u v => .mark (f + 1) u v
    | .bot => .bot
    | .unused => .unused
  left_inv l := by cases l with | ord f _ _ => fin_cases f <;> rfl | mark f _ _ => fin_cases f <;> rfl | _ => rfl
  right_inv l := by cases l with | ord f _ _ => fin_cases f <;> rfl | mark f _ _ => fin_cases f <;> rfl | _ => rfl

/-- Flip the coin bit `f ↦ f + 1` on `Lab2 k ⊕ Lab2 k`. -/
def flipSumLab2 : Equiv.Perm (Lab2 k ⊕ Lab2 k) := Equiv.sumCongr flipLab2 flipLab2

/-- Flip the coin bit `f ↦ f + 1` on `Option (Lab2 k ⊕ Lab2 k)`. -/
def flipOptLab2 : Equiv.Perm (Option (Lab2 k ⊕ Lab2 k)) := Equiv.optionCongr flipSumLab2

@[simp] theorem flipLab2_flipLab2 (l : Lab2 k) : flipLab2 (flipLab2 l) = l :=
  flipLab2.left_inv l

@[simp] theorem flipSumLab2_flipSumLab2 (s : Lab2 k ⊕ Lab2 k) :
    flipSumLab2 (flipSumLab2 s) = s := by
  cases s <;> simp [flipSumLab2]

@[simp] theorem flipOptLab2_flipOptLab2 (c : Option (Lab2 k ⊕ Lab2 k)) :
    flipOptLab2 (flipOptLab2 c) = c := by
  cases c <;> simp [flipOptLab2]

/-- Flip the coin bit `f ↦ f + 1` at slot `t` of an environment `κ : Env2 L k`. -/
def flipEnvAt (t : Fin L) (κ : Env2 L k) : Env2 L k :=
  Function.update κ t (flipOptLab2 (κ t))

@[simp] theorem flipEnvAt_flipEnvAt (t : Fin L) (κ : Env2 L k) :
    flipEnvAt t (flipEnvAt t κ) = κ := by
  funext j
  by_cases hj : j = t
  · subst hj; simp [flipEnvAt]
  · simp [flipEnvAt, Function.update_of_ne hj]

/-- `flipEnvAt t` as an involution (`Equiv.Perm (Env2 L k)`). -/
def flipEnvAtEquiv (t : Fin L) : Equiv.Perm (Env2 L k) where
  toFun := flipEnvAt t
  invFun := flipEnvAt t
  left_inv := flipEnvAt_flipEnvAt t
  right_inv := flipEnvAt_flipEnvAt t

/-- `A` on `RefEnv2 L k` preserves whether slot `t` holds an ordinary label and is invariant under
flipping the coin bit `f_t` on both sides. -/
def OrdFlipEvenAt (t : Fin L) (A : CMatrix (RefEnv2 L k)) : Prop :=
  (∀ r₁ r₂ κ₁ κ₂, A (r₁, κ₁) (r₂, κ₂) ≠ 0 →
    (wtOrdPart (κ₁ t)).isSome = (wtOrdPart (κ₂ t)).isSome) ∧
  ∀ r₁ r₂ κ₁ κ₂, A (r₁, flipEnvAt t κ₁) (r₂, flipEnvAt t κ₂) = A (r₁, κ₁) (r₂, κ₂)

/-- `X` on `RefEnv2 L k` vanishes unless slot `t` holds an ordinary label on both sides and negates
under flipping the coin bit `f_t` on both sides. -/
def OrdFlipOddAt (t : Fin L) (X : CMatrix (RefEnv2 L k)) : Prop :=
  (∀ r₁ r₂ κ₁ κ₂, X (r₁, κ₁) (r₂, κ₂) ≠ 0 →
    (wtOrdPart (κ₁ t)).isSome ∧ (wtOrdPart (κ₂ t)).isSome) ∧
  ∀ r₁ r₂ κ₁ κ₂, X (r₁, flipEnvAt t κ₁) (r₂, flipEnvAt t κ₂) = -X (r₁, κ₁) (r₂, κ₂)

theorem ordFlipEvenAt_zero (t : Fin L) : OrdFlipEvenAt t (0 : CMatrix (RefEnv2 L k)) :=
  ⟨fun _ _ _ _ h => absurd rfl h, fun _ _ _ _ => rfl⟩

theorem ordFlipOddAt_zero (t : Fin L) : OrdFlipOddAt t (0 : CMatrix (RefEnv2 L k)) :=
  ⟨fun _ _ _ _ h => absurd rfl h, fun _ _ _ _ => by simp⟩

theorem OrdFlipEvenAt.add {t : Fin L} {A B : CMatrix (RefEnv2 L k)} (hA : OrdFlipEvenAt t A)
    (hB : OrdFlipEvenAt t B) : OrdFlipEvenAt t (A + B) :=
  ⟨fun r₁ r₂ κ₁ κ₂ hne => by
      by_cases ha : A (r₁, κ₁) (r₂, κ₂) = 0
      · exact hB.1 r₁ r₂ κ₁ κ₂ (by simpa [ha] using hne)
      · exact hA.1 r₁ r₂ κ₁ κ₂ ha,
    fun r₁ r₂ κ₁ κ₂ => by simp only [Matrix.add_apply, hA.2, hB.2]⟩

theorem OrdFlipEvenAt.smul {t : Fin L} {A : CMatrix (RefEnv2 L k)} (hA : OrdFlipEvenAt t A)
    (z : ℂ) : OrdFlipEvenAt t (z • A) :=
  ⟨fun r₁ r₂ κ₁ κ₂ hne => hA.1 r₁ r₂ κ₁ κ₂ (right_ne_zero_of_mul hne),
    fun r₁ r₂ κ₁ κ₂ => by simp only [Matrix.smul_apply, smul_eq_mul, hA.2]⟩

theorem OrdFlipEvenAt.sum {ι : Type*} {t : Fin L} (s : Finset ι) {A : ι → CMatrix (RefEnv2 L k)}
    (hA : ∀ i ∈ s, OrdFlipEvenAt t (A i)) : OrdFlipEvenAt t (∑ i ∈ s, A i) :=
  Finset.sum_induction A (OrdFlipEvenAt t) (fun _ _ => OrdFlipEvenAt.add) (ordFlipEvenAt_zero t) hA

theorem OrdFlipEvenAt.conjTranspose {t : Fin L} {A : CMatrix (RefEnv2 L k)}
    (hA : OrdFlipEvenAt t A) : OrdFlipEvenAt t Aᴴ :=
  ⟨fun r₁ r₂ κ₁ κ₂ hne => (hA.1 r₂ r₁ κ₂ κ₁ (by simpa [Matrix.conjTranspose_apply] using hne)).symm,
    fun r₁ r₂ κ₁ κ₂ => by simp only [Matrix.conjTranspose_apply, hA.2]⟩

theorem OrdFlipEvenAt.mul {t : Fin L} {A B : CMatrix (RefEnv2 L k)} (hA : OrdFlipEvenAt t A)
    (hB : OrdFlipEvenAt t B) : OrdFlipEvenAt t (A * B) := by
  refine ⟨fun r₁ r₂ κ₁ κ₂ hne => ?_, fun r₁ r₂ κ₁ κ₂ => ?_⟩
  · rw [Matrix.mul_apply] at hne
    obtain ⟨⟨r', κ'⟩, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact (hA.1 r₁ r' κ₁ κ' (left_ne_zero_of_mul hterm)).trans
      (hB.1 r' r₂ κ' κ₂ (right_ne_zero_of_mul hterm))
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl (Ref k)) (flipEnvAtEquiv t)) _ _
      fun ⟨r', κ'⟩ => by
        have ha := hA.2 r₁ r' κ₁ (flipEnvAt t κ')
        have hb := hB.2 r' r₂ (flipEnvAt t κ') κ₂
        simp only [flipEnvAt_flipEnvAt] at ha hb
        exact congrArg₂ (· * ·) ha hb

theorem OrdFlipOddAt.add {t : Fin L} {X Y : CMatrix (RefEnv2 L k)} (hX : OrdFlipOddAt t X)
    (hY : OrdFlipOddAt t Y) : OrdFlipOddAt t (X + Y) :=
  ⟨fun r₁ r₂ κ₁ κ₂ hne => by
      by_cases hx : X (r₁, κ₁) (r₂, κ₂) = 0
      · exact hY.1 r₁ r₂ κ₁ κ₂ (by simpa [hx] using hne)
      · exact hX.1 r₁ r₂ κ₁ κ₂ hx,
    fun r₁ r₂ κ₁ κ₂ => by simp only [Matrix.add_apply, hX.2, hY.2]; ring⟩

theorem OrdFlipOddAt.smul {t : Fin L} {X : CMatrix (RefEnv2 L k)} (hX : OrdFlipOddAt t X)
    (z : ℂ) : OrdFlipOddAt t (z • X) :=
  ⟨fun r₁ r₂ κ₁ κ₂ hne => hX.1 r₁ r₂ κ₁ κ₂ (right_ne_zero_of_mul hne),
    fun r₁ r₂ κ₁ κ₂ => by simp only [Matrix.smul_apply, smul_eq_mul, hX.2, mul_neg]⟩

theorem OrdFlipOddAt.sum {ι : Type*} {t : Fin L} (s : Finset ι) {X : ι → CMatrix (RefEnv2 L k)}
    (hX : ∀ i ∈ s, OrdFlipOddAt t (X i)) : OrdFlipOddAt t (∑ i ∈ s, X i) :=
  Finset.sum_induction X (OrdFlipOddAt t) (fun _ _ => OrdFlipOddAt.add) (ordFlipOddAt_zero t) hX

theorem OrdFlipEvenAt.mul_odd {t : Fin L} {A X : CMatrix (RefEnv2 L k)}
    (hA : OrdFlipEvenAt t A) (hX : OrdFlipOddAt t X) : OrdFlipOddAt t (A * X) := by
  refine ⟨fun r₁ r₂ κ₁ κ₂ hne => ?_, fun r₁ r₂ κ₁ κ₂ => ?_⟩
  · rw [Matrix.mul_apply] at hne
    obtain ⟨⟨r', κ'⟩, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨(hA.1 r₁ r' κ₁ κ' (left_ne_zero_of_mul hterm)).trans
      (hX.1 r' r₂ κ' κ₂ (right_ne_zero_of_mul hterm)).1,
      (hX.1 r' r₂ κ' κ₂ (right_ne_zero_of_mul hterm)).2⟩
  · rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl (Ref k)) (flipEnvAtEquiv t)) _ _
      fun ⟨r', κ'⟩ => by
        have ha := hA.2 r₁ r' κ₁ (flipEnvAt t κ')
        have hx := hX.2 r' r₂ (flipEnvAt t κ') κ₂
        simp only [flipEnvAt_flipEnvAt] at ha hx
        exact (congrArg₂ (· * ·) ha hx).trans (mul_neg _ _)

theorem OrdFlipOddAt.mul_even {t : Fin L} {X A : CMatrix (RefEnv2 L k)}
    (hX : OrdFlipOddAt t X) (hA : OrdFlipEvenAt t A) : OrdFlipOddAt t (X * A) := by
  refine ⟨fun r₁ r₂ κ₁ κ₂ hne => ?_, fun r₁ r₂ κ₁ κ₂ => ?_⟩
  · rw [Matrix.mul_apply] at hne
    obtain ⟨⟨r', κ'⟩, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨(hX.1 r₁ r' κ₁ κ' (left_ne_zero_of_mul hterm)).1,
      (hA.1 r' r₂ κ' κ₂ (right_ne_zero_of_mul hterm)).symm.trans
        (hX.1 r₁ r' κ₁ κ' (left_ne_zero_of_mul hterm)).2⟩
  · rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl (Ref k)) (flipEnvAtEquiv t)) _ _
      fun ⟨r', κ'⟩ => by
        have hx := hX.2 r₁ r' κ₁ (flipEnvAt t κ')
        have ha := hA.2 r' r₂ (flipEnvAt t κ') κ₂
        simp only [flipEnvAt_flipEnvAt] at hx ha
        exact (congrArg₂ (· * ·) hx ha).trans (neg_mul _ _)

/-- Any test supported strictly before `t` is ordinary-flip-even at `t`. -/
theorem ordFlipEvenAt_of_suppLT {t : Fin L} {A : CMatrix (RefEnv2 L k)}
    (hA : SuppLT (t : ℕ) A) : OrdFlipEvenAt t A := by
  refine ⟨fun r₁ r₂ κ₁ κ₂ hne => ?_, fun r₁ r₂ κ₁ κ₂ => ?_⟩
  · rw [hA] at hne; split_ifs at hne with h
    · rw [h t le_rfl]
    · exact absurd rfl hne
  · rw [hA r₁ r₂ (flipEnvAt t κ₁) (flipEnvAt t κ₂), hA r₁ r₂ κ₁ κ₂]
    have hcut : ∀ κ : Env2 L k, cutEnv (t : ℕ) (flipEnvAt t κ) = cutEnv (t : ℕ) κ := fun κ =>
      funext fun j => by
        simp only [cutEnv_apply]; split_ifs with hlt
        · exact Function.update_of_ne (Fin.ne_of_lt hlt) _ _
        · rfl
    have hiff : (∀ j : Fin L, (t : ℕ) ≤ (j : ℕ) → flipEnvAt t κ₁ j = flipEnvAt t κ₂ j) ↔
        (∀ j : Fin L, (t : ℕ) ≤ (j : ℕ) → κ₁ j = κ₂ j) := by
      constructor <;> intro h j hj
      · by_cases hjt : j = t
        · subst hjt; exact flipOptLab2.injective (by simpa [flipEnvAt] using h j hj)
        · simpa [flipEnvAt, Function.update_of_ne hjt] using h j hj
      · by_cases hjt : j = t
        · subst hjt; simp [flipEnvAt, h j hj]
        · simp [flipEnvAt, Function.update_of_ne hjt, h j hj]
    rw [hcut, hcut, if_congr hiff rfl rfl]

namespace LCTableVAAux

variable {k D L : ℕ}

private theorem wtOrdPart_isSome_of_uSkel_eq {c₁ c₂ : Option (Lab2 k ⊕ Lab2 k)}
    (h : uSkel c₁ = uSkel c₂) :
    (wtOrdPart c₁).isSome = (wtOrdPart c₂).isSome := by
  have hs : ∀ c : Option (Lab2 k ⊕ Lab2 k), (wtOrdPart (uSkel c)).isSome = (wtOrdPart c).isSome := by
    intro c
    rcases c with _ | (l | l) <;> try rfl
    · cases l <;> rfl
    · cases l <;> rfl
  rw [← hs c₁, ← hs c₂, h]

private theorem uSkel_flipOptLab2 (c : Option (Lab2 k ⊕ Lab2 k)) :
    uSkel (flipOptLab2 c) = flipOptLab2 (uSkel c) := by
  rcases c with _ | (l | l) <;> try rfl
  · cases l <;> rfl
  · cases l <;> rfl

private theorem uVal_flipOptLab2 (c : Option (Lab2 k ⊕ Lab2 k)) :
    uVal (flipOptLab2 c) = uVal c := by
  rcases c with _ | (l | l) <;> try rfl
  · cases l <;> rfl
  · cases l <;> rfl

private theorem wtOrdPart_isSome_flipOptLab2 (c : Option (Lab2 k ⊕ Lab2 k)) :
    (wtOrdPart (flipOptLab2 c)).isSome = (wtOrdPart c).isSome := by
  rcases c with _ | (l | l) <;> try rfl
  · cases l <;> rfl
  · cases l <;> rfl

private theorem wtOrdPart_isSome_outSet (c : Option (Lab2 k ⊕ Lab2 k)) (w : TC.Dat k) :
    (wtOrdPart ((TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.set c w)).isSome =
      (wtOrdPart c).isSome := by
  rcases c with _ | (l | l) <;> try rfl
  · cases l <;> rfl
  · cases l <;> rfl

private theorem outField_get_flipOptLab2 (c : Option (Lab2 k ⊕ Lab2 k)) :
    (TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.get (flipOptLab2 c) =
      (TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.get c := by
  rcases c with _ | (l | l) <;> try rfl
  · cases l <;> rfl
  · cases l <;> rfl

private theorem outField_set_flipOptLab2 (c : Option (Lab2 k ⊕ Lab2 k)) (w : TC.Dat k) :
    (TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.set (flipOptLab2 c) w =
      flipOptLab2 ((TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.set c w) := by
  rcases c with _ | (l | l) <;> try rfl
  · cases l <;> rfl
  · cases l <;> rfl

private theorem slotOutLens_link_flipEnvAt (t j : Fin L) (κ₁ κ₂ : Env2 L k) :
    (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) j).link (flipEnvAt t κ₁) (flipEnvAt t κ₂) =
      (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) j).link κ₁ κ₂ := by
  have hget : ∀ κ : Env2 L k,
      (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) j).get (flipEnvAt t κ) =
        (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) j).get κ := by
    intro κ
    by_cases hjt : j = t
    · subst hjt
      simp only [TC.slotOutLens, TC.Lens.pi, flipEnvAt, Function.update_self,
        outField_get_flipOptLab2]
    · simp only [TC.slotOutLens, TC.Lens.pi, flipEnvAt, Function.update_of_ne hjt]
  have hset : ∀ (κ : Env2 L k) (w : TC.Dat k),
      (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) j).set (flipEnvAt t κ) w =
        flipEnvAt t ((TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) j).set κ w) := by
    intro κ w
    funext l
    by_cases hlt : l = t <;> by_cases hlj : l = j
    · subst hlt; subst hlj
      simp only [TC.slotOutLens, TC.Lens.pi, flipEnvAt, Function.update_self,
        outField_set_flipOptLab2]
    · subst hlt
      simp only [TC.slotOutLens, TC.Lens.pi, flipEnvAt, Function.update_self,
        Function.update_of_ne hlj]
    · subst hlj
      simp only [TC.slotOutLens, TC.Lens.pi, flipEnvAt, Function.update_self,
        Function.update_of_ne hlt]
    · simp only [TC.slotOutLens, TC.Lens.pi, flipEnvAt, Function.update_of_ne hlt,
        Function.update_of_ne hlj]
  have hinj : Function.Injective (flipEnvAt (L := L) (k := k) t) := (flipEnvAtEquiv t).injective
  simp only [TC.Lens.link, hget, hset, hinj.eq_iff]

private theorem flipWire_conjTranspose_mul_flipWire (S : TC.Sectors k D)
    (x₁ y₁ x₂ y₂ : TC.Path) (f₁ f₂ : Fin 2)
    (R₁ G₁ R₂ G₂ : Fin 2 → CMatrix (TC.Dat k)) (a₁ b₁ a₂ b₂ : TC.Dat k) :
    (flipWire S x₁ y₁ f₁ R₁ G₁ a₁ b₁)ᴴ * flipWire S x₂ y₂ f₂ R₂ G₂ a₂ b₂ =
      if y₁ = y₂ then
        ∑ h : Fin 2, S.coreOp (Matrix.single x₁ x₂ 1) (Matrix.single (h + f₂ + f₁) h 1)
          ((G₁ (h + f₂ + f₁))ᴴ * Matrix.single b₁ a₁ 1 * (R₁ (h + f₂))ᴴ *
            R₂ (h + f₂) * Matrix.single a₂ b₂ 1 * G₂ h)
      else 0 := by
  simp only [flipWire, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum,
    TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_single, star_one, TC.Sectors.coreOp_mul_coreOp]
  by_cases hy : y₁ = y₂
  · subst hy
    rw [if_pos rfl]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single (h + f₂ + f₁)]
    · have hadd : h + f₂ + f₁ + f₁ = h + f₂ := by
        fin_cases h <;> fin_cases f₁ <;> fin_cases f₂ <;> decide
      simp only [Matrix.single_mul_single_same, mul_one, hadd, Matrix.mul_assoc]
    · intro h₁ _ hh₁
      have hne : h₁ + f₁ ≠ h + f₂ := by
        intro heq; apply hh₁
        fin_cases h <;> fin_cases h₁ <;> fin_cases f₁ <;> fin_cases f₂ <;> simp_all
      rw [Matrix.single_mul_single_of_ne _ _ _ _ hne, TC.Sectors.coreOp_zero_mid]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [if_neg hy]
    refine Finset.sum_eq_zero fun h₁ _ => Finset.sum_eq_zero fun h₂ _ => ?_
    rw [Matrix.single_mul_single_of_ne _ _ _ _ hy, TC.Sectors.coreOp_zero_left]

end LCTableVAAux

/-- Any `USupp` matrix on `Env2 L k` lifts to an ordinary-flip-even matrix at every slot `t`. -/
theorem ordFlipEvenAt_of_uSupp {mask : Fin L → Bool} {X : CMatrix (Env2 L k)}
    (hX : USupp mask X) (t : Fin L) : OrdFlipEvenAt t (envToRefEnv X) := by
  refine ⟨fun r₁ r₂ κ₁ κ₂ hne => ?_, fun r₁ r₂ κ₁ κ₂ => ?_⟩
  · simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply] at hne
    by_cases hrr : r₁ = r₂
    · subst hrr
      simp only [↓reduceIte, one_mul] at hne
      have hp := hX.preserve κ₁ κ₂ hne
      cases hm : mask t
      · rw [hp.1 t hm]
      · exact LCTableVAAux.wtOrdPart_isSome_of_uSkel_eq (hp.2 t hm)
    · simp [hrr] at hne
  · simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hrr : r₁ = r₂
    · subst hrr
      simp only [↓reduceIte, one_mul]
      by_cases hcond : (∀ j : Fin L, mask j = false → κ₁ j = κ₂ j) ∧
          (∀ j : Fin L, mask j = true → uSkel (κ₁ j) = uSkel (κ₂ j))
      · refine hX.dependsOnlyU (flipEnvAt t κ₁) (flipEnvAt t κ₂) κ₁ κ₂ (fun j hj => ?_)
          (fun j hj => ?_)
        · by_cases hjt : j = t
          · subst hjt
            simp only [flipEnvAt, Function.update_self]
            exact ⟨congrArg flipOptLab2 (hcond.1 j hj), hcond.1 j hj⟩
          · simp only [flipEnvAt, Function.update_of_ne hjt]
            exact ⟨hcond.1 j hj, hcond.1 j hj⟩
        · by_cases hjt : j = t
          · subst hjt
            simp only [flipEnvAt, Function.update_self, LCTableVAAux.uSkel_flipOptLab2,
              LCTableVAAux.uVal_flipOptLab2]
            exact ⟨congrArg flipOptLab2 (hcond.2 j hj), hcond.2 j hj, trivial, trivial⟩
          · simp only [flipEnvAt, Function.update_of_ne hjt]
            exact ⟨hcond.2 j hj, hcond.2 j hj, trivial, trivial⟩
      · have hz1 : X (flipEnvAt t κ₁) (flipEnvAt t κ₂) = 0 := by
          by_contra hx
          have hp := hX.preserve _ _ hx
          apply hcond
          refine ⟨fun j hj => ?_, fun j hj => ?_⟩
          · have := hp.1 j hj
            by_cases hjt : j = t
            · subst hjt; exact flipOptLab2.injective (by simpa [flipEnvAt] using this)
            · simpa [flipEnvAt, Function.update_of_ne hjt] using this
          · have := hp.2 j hj
            by_cases hjt : j = t
            · subst hjt
              simp only [flipEnvAt, Function.update_self, LCTableVAAux.uSkel_flipOptLab2] at this
              exact flipOptLab2.injective this
            · simpa [flipEnvAt, Function.update_of_ne hjt] using this
        have hz2 : X κ₁ κ₂ = 0 := by
          by_contra hx; exact hcond (hX.preserve _ _ hx)
        rw [hz1, hz2]
    · simp [hrr]

/-- Any `op1 (.slotOut j) A` lifts to an ordinary-flip-even matrix at every slot `t`. -/
theorem ordFlipEvenAt_op1_slotOut (t j : Fin L) (A : CMatrix (TC.Dat k)) :
    OrdFlipEvenAt t (envToRefEnv ((wtEnvRegs L k).op1 (.slotOut j) A)) := by
  refine ⟨fun r₁ r₂ κ₁ κ₂ hne => ?_, fun r₁ r₂ κ₁ κ₂ => ?_⟩
  · simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply] at hne
    by_cases hrr : r₁ = r₂
    · subst hrr
      simp only [↓reduceIte, one_mul] at hne
      rw [show (wtEnvRegs L k).op1 (.slotOut j) A = (TC.slotOutLens j).op A from rfl,
        TC.Lens.op_apply] at hne
      cases hl : (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) j).link κ₁ κ₂ with
      | none => simp [hl] at hne
      | some q =>
        have hset : (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) j).set κ₁ q.2 = κ₂ :=
          ((TC.Lens.link_eq_some_iff (TC.slotOutLens_lawful j)).mp hl).2
        rw [← hset]
        by_cases htj : t = j
        · subst htj
          simp only [TC.slotOutLens, TC.Lens.pi, Function.update_self]
          exact (LCTableVAAux.wtOrdPart_isSome_outSet (κ₁ t) q.2).symm
        · simp [TC.slotOutLens, TC.Lens.pi, Function.update_of_ne htj]
    · simp [hrr] at hne
  · simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply]
    change (if r₁ = r₂ then (1 : ℂ) else 0) *
        ((TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) j).op A (flipEnvAt t κ₁) (flipEnvAt t κ₂)) =
      (if r₁ = r₂ then (1 : ℂ) else 0) *
        ((TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) j).op A κ₁ κ₂)
    simp only [TC.Lens.op_apply, LCTableVAAux.slotOutLens_link_flipEnvAt]

theorem ordFlipEvenAt_Jref {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (t s : Fin P.L) (r : Fin P.L → W.Sm) :
    OrdFlipEvenAt t (W.Jref s r) := by
  rw [W.Jref_expand s r]
  exact OrdFlipEvenAt.smul (OrdFlipEvenAt.sum _ fun H _ =>
    (ordFlipEvenAt_of_suppLT ((suppLT_zero_op1_ref (pauli H)).mono (Nat.zero_le _))).mul
      (ordFlipEvenAt_of_uSupp (W.Ui_uSupp s r (pauli H)ᵀ) t)) _

theorem ordFlipEvenAt_Est {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (t : Fin P.L) {s t' : Fin P.L} (hst' : s ≠ t') (r : Fin P.L → W.Sm) :
    OrdFlipEvenAt t (envToRefEnv (W.Est s t' r)) := by
  rw [W.E_expand hst' r, envToRefEnv_smul, envToRefEnv_sum]
  refine OrdFlipEvenAt.smul (OrdFlipEvenAt.sum _ fun Q _ => ?_) _
  rw [envToRefEnv_mul]
  exact (ordFlipEvenAt_op1_slotOut t s _).mul (ordFlipEvenAt_op1_slotOut t t' _)

/-- The ordinary flip sign `wtOrdSignEnv t` is ordinary-flip-odd at slot `t`. -/
theorem ordFlipOddAt_wtOrdSignEnv (t : Fin L) :
    OrdFlipOddAt t (envToRefEnv (wtOrdSignEnv (L := L) (k := k) t)) := by
  have hkey : ∀ c : Option (Lab2 k ⊕ Lab2 k),
      ordSignKey (flipOptLab2 c) = (ordSignKey c).map (· + 1) := by
    intro c
    rcases c with _ | (l | l) <;> try rfl
    · cases l <;> rfl
    · cases l <;> rfl
  rw [wtOrdSignEnv_eq_diag t]
  refine ⟨fun r₁ r₂ κ₁ κ₂ hne => ?_, fun r₁ r₂ κ₁ κ₂ => ?_⟩
  · simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, wtEnvReg_diagonal_apply,
      Function.comp_apply] at hne
    by_cases hκ : κ₁ = κ₂
    · subst hκ
      cases h : wtOrdPart (κ₁ t) with
      | none => simp [ordSignKey, h] at hne
      | some q => simp
    · simp [hκ] at hne
  · simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, wtEnvReg_diagonal_apply,
      Function.comp_apply]
    have hiff : flipEnvAt t κ₁ = flipEnvAt t κ₂ ↔ κ₁ = κ₂ := (flipEnvAtEquiv t).injective.eq_iff
    rw [if_congr hiff rfl rfl]
    by_cases hκ : κ₁ = κ₂
    · subst hκ
      simp only [↓reduceIte, flipEnvAt, Function.update_self, hkey]
      cases ordSignKey (κ₁ t) with
      | none => simp
      | some f => fin_cases f <;> simp
    · simp [hκ]

/-! ### Gram invariance on ordinary labels and centered tests -/

/-- Flipping both coin bits leaves the ordinary-label Gram matrix of box `A` (at `τ = 0`)
unchanged. -/
theorem branchA2_ord_gram_flip (S : TC.Sectors k D) (p : ℝ) (θ : Theta2 k)
    (f₁ f₂ : Fin 2) (u₁ v₁ u₂ v₂ : TC.Dat k) :
    (branchA2 S p θ (.ord (f₁ + 1) u₁ v₁))ᴴ * branchA2 S p θ (.ord (f₂ + 1) u₂ v₂) =
      (branchA2 S p θ (.ord f₁ u₁ v₁))ᴴ * branchA2 S p θ (.ord f₂ u₂ v₂) := by
  have hff : ∀ h : Fin 2, h + (f₂ + 1) + (f₁ + 1) = h + f₂ + f₁ := fun h => by
    fin_cases h <;> fin_cases f₁ <;> fin_cases f₂ <;> decide
  have hgram : ∀ a b : Fin 2,
      (branchA2 S p θ (.ord a u₁ v₁))ᴴ * branchA2 S p θ (.ord b u₂ v₂) =
        (star (amp2 k) * amp2 k) •
          ((star (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) •
              ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1)
                (Matrix.single (h + b + a) h 1) (Matrix.single u₁ v₁ 1 * Matrix.single v₂ u₂ 1) +
            ∑ h : Fin 2, S.coreOp (Matrix.single .one .one 1)
              (Matrix.single (h + b + a) h 1) (Matrix.single v₁ u₁ 1 * Matrix.single u₂ v₂ 1)) := by
    intro a b
    have h1 : (flipWire S .zero .one a (fun h => (gate2 θ.G h)ᴴ) 1 v₁ u₁)ᴴ *
        flipWire S .zero .one b (fun h => (gate2 θ.G h)ᴴ) 1 v₂ u₂ =
        ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1)
          (Matrix.single (h + b + a) h 1) (Matrix.single u₁ v₁ 1 * Matrix.single v₂ u₂ 1) := by
      rw [LCTableVAAux.flipWire_conjTranspose_mul_flipWire, if_pos rfl]
      refine Finset.sum_congr rfl fun h _ => ?_
      congr 1
      simp only [Pi.one_apply, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (gate2 θ.G (h + b)), gate2_mul_conjTranspose, Matrix.one_mul]
    have h2 : (flipWire S .one .zero a (gate2 θ.U) 1 u₁ v₁)ᴴ *
        flipWire S .one .zero b (gate2 θ.U) 1 u₂ v₂ =
        ∑ h : Fin 2, S.coreOp (Matrix.single .one .one 1)
          (Matrix.single (h + b + a) h 1) (Matrix.single v₁ u₁ 1 * Matrix.single u₂ v₂ 1) := by
      rw [LCTableVAAux.flipWire_conjTranspose_mul_flipWire, if_pos rfl]
      refine Finset.sum_congr rfl fun h _ => ?_
      congr 1
      simp only [Pi.one_apply, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (gate2 θ.U (h + b))ᴴ, conjTranspose_gate2_mul, Matrix.one_mul]
    have hc1 : (flipWire S .zero .one a (fun h => (gate2 θ.G h)ᴴ) 1 v₁ u₁)ᴴ *
        flipWire S .one .zero b (gate2 θ.U) 1 u₂ v₂ = 0 := by
      rw [LCTableVAAux.flipWire_conjTranspose_mul_flipWire]; simp
    have hc2 : (flipWire S .one .zero a (gate2 θ.U) 1 u₁ v₁)ᴴ *
        flipWire S .zero .one b (fun h => (gate2 θ.G h)ᴴ) 1 v₂ u₂ = 0 := by
      rw [LCTableVAAux.flipWire_conjTranspose_mul_flipWire]; simp
    simp only [branchA2, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      h1, h2, hc1, hc2, smul_zero, add_zero, zero_add, smul_add, smul_smul]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [show amp2 k * (Real.sqrt (1 - p) : ℂ) * star (amp2 k * (Real.sqrt (1 - p) : ℂ)) =
          star (amp2 k) * amp2 k * (star (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) by
        rw [star_mul]; ring]
    · rw [show amp2 k * star (amp2 k) = star (amp2 k) * amp2 k by ring]
  rw [hgram, hgram]
  exact congrArg _ (congrArg₂ (· + ·)
    (congrArg _ (Finset.sum_congr rfl fun h _ => by rw [hff h]))
    (Finset.sum_congr rfl fun h _ => by rw [hff h]))

/-- Flipping both coin bits leaves the ordinary-label Gram matrix of box `B` unchanged. -/
theorem branchB2_ord_gram_flip (S : TC.Sectors k D) (θ : Theta2 k)
    (f₁ f₂ : Fin 2) (u₁ v₁ u₂ v₂ : TC.Dat k) :
    (branchB2 S θ (.ord (f₁ + 1) u₁ v₁))ᴴ * branchB2 S θ (.ord (f₂ + 1) u₂ v₂) =
      (branchB2 S θ (.ord f₁ u₁ v₁))ᴴ * branchB2 S θ (.ord f₂ u₂ v₂) := by
  have hff : ∀ h : Fin 2, h + (f₂ + 1) + (f₁ + 1) = h + f₂ + f₁ := fun h => by
    fin_cases h <;> fin_cases f₁ <;> fin_cases f₂ <;> decide
  have hgram : ∀ a b : Fin 2,
      (branchB2 S θ (.ord a u₁ v₁))ᴴ * branchB2 S θ (.ord b u₂ v₂) =
        (star (amp2 k) * amp2 k) •
          (∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1)
              (Matrix.single (h + b + a) h 1) (Matrix.single u₁ v₁ 1 * Matrix.single v₂ u₂ 1) +
            ∑ h : Fin 2, S.coreOp (Matrix.single .one .one 1)
              (Matrix.single (h + b + a) h 1)
              ((gate2 θ.G (h + b + a))ᴴ * Matrix.single v₁ u₁ 1 *
                Matrix.single u₂ v₂ 1 * gate2 θ.G h)) := by
    intro a b
    have h1 : (flipWire S .zero .one a 1 1 v₁ u₁)ᴴ * flipWire S .zero .one b 1 1 v₂ u₂ =
        ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1)
          (Matrix.single (h + b + a) h 1) (Matrix.single u₁ v₁ 1 * Matrix.single v₂ u₂ 1) := by
      rw [LCTableVAAux.flipWire_conjTranspose_mul_flipWire, if_pos rfl]
      refine Finset.sum_congr rfl fun h _ => ?_
      congr 1; simp
    have h2 : (flipWire S .one .zero a (gate2 θ.V) (gate2 θ.G) u₁ v₁)ᴴ *
        flipWire S .one .zero b (gate2 θ.V) (gate2 θ.G) u₂ v₂ =
        ∑ h : Fin 2, S.coreOp (Matrix.single .one .one 1)
          (Matrix.single (h + b + a) h 1)
          ((gate2 θ.G (h + b + a))ᴴ * Matrix.single v₁ u₁ 1 *
            Matrix.single u₂ v₂ 1 * gate2 θ.G h) := by
      rw [LCTableVAAux.flipWire_conjTranspose_mul_flipWire, if_pos rfl]
      refine Finset.sum_congr rfl fun h _ => congrArg (S.coreOp _ _) ?_
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (gate2 θ.V (h + b))ᴴ, conjTranspose_gate2_mul, Matrix.one_mul]
    have hc1 : (flipWire S .zero .one a 1 1 v₁ u₁)ᴴ *
        flipWire S .one .zero b (gate2 θ.V) (gate2 θ.G) u₂ v₂ = 0 := by
      rw [LCTableVAAux.flipWire_conjTranspose_mul_flipWire]; simp
    have hc2 : (flipWire S .one .zero a (gate2 θ.V) (gate2 θ.G) u₁ v₁)ᴴ *
        flipWire S .zero .one b 1 1 v₂ u₂ = 0 := by
      rw [LCTableVAAux.flipWire_conjTranspose_mul_flipWire]; simp
    simp only [branchB2, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      h1, h2, hc1, hc2, smul_zero, add_zero, zero_add, smul_add, smul_smul]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [mul_comm (amp2 k) (star (amp2 k))]
    · rw [mul_comm (amp2 k) (star (amp2 k))]
  rw [hgram, hgram]
  exact congrArg _ (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun h _ => by rw [hff h])
    (Finset.sum_congr rfl fun h _ => by rw [hff h]))

/-- **Fair-sign centering for ordinary-flip-odd tests**: every `OrdFlipOddAt t X` test is centered
at slot `t` for the regime-2 boxes at `τ = 0` (works at both `A`-slots and `B`-slots, and with
transferred-inverse weights `W.Ui` acting on earlier slots). -/
theorem centeredTest_of_ordFlipOddAt {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {t : Fin P.L}
    {X : CMatrix (RefEnv2 P.L k)} (hX : OrdFlipOddAt t X) (θ : Theta2 k) :
    CenteredTest P (boxA2 S p 0 0 0 θ) (boxB2 S θ) t X := by
  let VA := boxA2 S p 0 0 0 θ
  let VB := boxB2 S θ
  let K := P.slotKraus (TC.krausOf VA) (TC.krausOf VB) t
  have hKflip : ∀ l₁ l₂ : Lab2 k ⊕ Lab2 k,
      (wtOrdPart (some l₁)).isSome = true → (wtOrdPart (some l₂)).isSome = true →
      (K (flipSumLab2 l₁))ᴴ * K (flipSumLab2 l₂) = (K l₁)ᴴ * K l₂ := by
    intro l₁ l₂ h1 h2
    have hA : TC.krausOf VA = branchA2 S p θ := by
      simp only [VA, boxA2_tau_zero, TC.krausOf_stine]
    have hB : TC.krausOf VB = branchB2 S θ := krausOf_boxB2 S θ
    rcases l₁ with l₁ | l₁ <;> rcases l₂ with l₂ | l₂
    · cases l₁ <;> cases l₂ <;> simp [wtOrdPart] at h1 h2
      simp only [K, TC.Protocol.slotKraus, flipSumLab2, Equiv.sumCongr_apply, Sum.map_inl,
        flipLab2, Equiv.coe_fn_mk]
      cases hpat : P.pattern t
      · simp only [TC.Protocol.boxKraus_false_inl, hA]
        exact branchA2_ord_gram_flip S p θ _ _ _ _ _ _
      · simp [TC.Protocol.boxKraus_true_inl]
    · simp only [K, TC.Protocol.slotKraus, flipSumLab2, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
      cases P.pattern t <;> simp [TC.Protocol.boxKraus_false_inr, TC.Protocol.boxKraus_true_inl]
    · simp only [K, TC.Protocol.slotKraus, flipSumLab2, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
      cases P.pattern t <;> simp [TC.Protocol.boxKraus_false_inr, TC.Protocol.boxKraus_true_inl]
    · cases l₁ <;> cases l₂ <;> simp [wtOrdPart] at h1 h2
      simp only [K, TC.Protocol.slotKraus, flipSumLab2, Equiv.sumCongr_apply, Sum.map_inr,
        flipLab2, Equiv.coe_fn_mk]
      cases hpat : P.pattern t
      · simp [TC.Protocol.boxKraus_false_inr]
      · simp only [TC.Protocol.boxKraus_true_inr, hB]
        exact branchB2_ord_gram_flip S θ _ _ _ _ _ _
  show (slotOp P (Ref k) VA VB t)ᴴ * liftRun P X * slotOp P (Ref k) VA VB t = 0
  ext ⟨⟨x₁, m₁⟩, r₁, κ₁⟩ ⟨⟨x₂, m₂⟩, r₂, κ₂⟩
  have hentry :
      ((slotOp P (Ref k) VA VB t)ᴴ * liftRun P X * slotOp P (Ref k) VA VB t)
        ((x₁, m₁), r₁, κ₁) ((x₂, m₂), r₂, κ₂) =
      if m₁ = m₂ ∧ κ₁ t = none ∧ κ₂ t = none then
        ∑ l₁ : Lab2 k ⊕ Lab2 k, ∑ l₂ : Lab2 k ⊕ Lab2 k,
          X (r₁, Function.update κ₁ t (some l₁)) (r₂, Function.update κ₂ t (some l₂)) *
            ((K l₁)ᴴ * K l₂) x₁ x₂
      else 0 := by
    have hsplit_sum : ∀ f : Omega P (Ref k) (Lab2 k) (Lab2 k) → ℂ,
        ∑ ω : Omega P (Ref k) (Lab2 k) (Lab2 k), f ω =
        ∑ x : Fin D, ∑ m : P.Mem, ∑ r : Ref k, ∑ κ : Env2 P.L k, f ((x, m), r, κ) := by
      intro f
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ => ?_
      exact Fintype.sum_prod_type _
    rw [Matrix.mul_apply, hsplit_sum]
    have hsplit : ∀ (x' : Fin D) (m' : P.Mem) (r' : Ref k) (κ' : Env2 P.L k),
        ((slotOp P (Ref k) VA VB t)ᴴ * liftRun P X) ((x₁, m₁), r₁, κ₁) ((x', m'), r', κ') *
          slotOp P (Ref k) VA VB t ((x', m'), r', κ') ((x₂, m₂), r₂, κ₂) =
        (∑ x'' : Fin D, ∑ m'' : P.Mem, ∑ r'' : Ref k, ∑ κ'' : Env2 P.L k,
            star (if m'' = m₁ ∧ r'' = r₁ ∧ Function.update κ'' t none = κ₁
              then (κ'' t).elim 0 fun l => K l x'' x₁ else 0) *
              (if (x'', m'') = (x', m') then X (r'', κ'') (r', κ') else 0)) *
          (if m' = m₂ ∧ r' = r₂ ∧ Function.update κ' t none = κ₂
            then (κ' t).elim 0 fun l => K l x' x₂ else 0) := by
      intro x' m' r' κ'
      rw [Matrix.mul_apply, hsplit_sum]
      simp only [Matrix.conjTranspose_apply, slotOp_apply, liftRun_apply, K]
    simp_rw [hsplit]
    have hinner : ∀ (x' : Fin D) (m' : P.Mem) (r' : Ref k) (κ' : Env2 P.L k),
        (∑ x'' : Fin D, ∑ m'' : P.Mem, ∑ r'' : Ref k, ∑ κ'' : Env2 P.L k,
            star (if m'' = m₁ ∧ r'' = r₁ ∧ Function.update κ'' t none = κ₁
              then (κ'' t).elim 0 fun l => K l x'' x₁ else 0) *
              (if (x'', m'') = (x', m') then X (r'', κ'') (r', κ') else 0)) *
          (if m' = m₂ ∧ r' = r₂ ∧ Function.update κ' t none = κ₂
            then (κ' t).elim 0 fun l => K l x' x₂ else 0) =
        if m' = m₁ ∧ m' = m₂ ∧ r' = r₂ ∧ κ₁ t = none ∧ κ₂ t = none then
          ∑ l₁ : Lab2 k ⊕ Lab2 k, ∑ l₂ : Lab2 k ⊕ Lab2 k,
            if κ' = Function.update κ₂ t (some l₂) then
              X (r₁, Function.update κ₁ t (some l₁)) (r₂, Function.update κ₂ t (some l₂)) *
                (star (K l₁ x' x₁) * K l₂ x' x₂)
            else 0
        else 0 := by
      intro x' m' r' κ'
      rw [Finset.sum_eq_single x']
      · rw [Finset.sum_eq_single m']
        · rw [Finset.sum_eq_single r₁]
          · simp only [↓reduceIte]
            by_cases hc : m' = m₁ ∧ m' = m₂ ∧ r' = r₂ ∧ κ₁ t = none ∧ κ₂ t = none
            · obtain ⟨hm₁, hm₂, hr₂, hκ₁, hκ₂⟩ := hc
              have hm12 : m₁ = m₂ := hm₁.symm.trans hm₂
              simp only [hm₁, hm12, hr₂, hκ₁, hκ₂, true_and, and_self, ↓reduceIte]
              by_cases hu' : Function.update κ' t none = κ₂
              · simp only [hu', ↓reduceIte]
                cases hct : κ' t with
                | none =>
                  simp only [Option.elim_none, mul_zero]
                  refine (Finset.sum_eq_zero fun l₁ _ => Finset.sum_eq_zero fun l₂ _ => ?_).symm
                  have hκne : κ' ≠ Function.update κ₂ t (some l₂) := fun h => by
                    have := congrFun h t; simp [hct] at this
                  simp [hκne]
                | some l₂ =>
                  have hκeq : κ' = Function.update κ₂ t (some l₂) := by
                    funext j
                    by_cases hjt : j = t
                    · subst hjt; simp [hct]
                    · have := congrFun hu' j
                      simpa [Function.update_of_ne hjt] using this
                  subst hκeq
                  rw [Finset.sum_mul]
                  have hsum_collapse : ∀ l₂' : Lab2 k ⊕ Lab2 k,
                      (∑ l₁ : Lab2 k ⊕ Lab2 k,
                        if Function.update κ₂ t (some l₂) = Function.update κ₂ t (some l₂') then
                          X (r₁, Function.update κ₁ t (some l₁)) (r₂, Function.update κ₂ t (some l₂')) *
                            (star (K l₁ x' x₁) * K l₂' x' x₂)
                        else 0) =
                      if l₂' = l₂ then
                        ∑ l₁ : Lab2 k ⊕ Lab2 k,
                          X (r₁, Function.update κ₁ t (some l₁)) (r₂, Function.update κ₂ t (some l₂)) *
                            (star (K l₁ x' x₁) * K l₂ x' x₂)
                      else 0 := by
                    intro l₂'
                    by_cases hl : l₂' = l₂
                    · subst hl; simp
                    · rw [if_neg hl]
                      refine Finset.sum_eq_zero fun l₁ _ => ?_
                      have hne' : Function.update κ₂ t (some l₂) ≠ Function.update κ₂ t (some l₂') :=
                        fun h => hl (Option.some.inj (by simpa using congrFun h t)).symm
                      simp [hne']
                  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
                  simp only [hsum_collapse, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
                    Option.elim_some]
                  have hlhs :
                      ∑ κ'' : Env2 P.L k,
                        star (if Function.update κ'' t none = κ₁
                          then (κ'' t).elim 0 fun l => K l x' x₁ else 0) *
                          X (r₁, κ'') (r₂, Function.update κ₂ t (some l₂)) * K l₂ x' x₂ =
                      ∑ o : Option (Lab2 k ⊕ Lab2 k),
                        star (o.elim 0 fun l => K l x' x₁) *
                          X (r₁, Function.update κ₁ t o) (r₂, Function.update κ₂ t (some l₂)) *
                          K l₂ x' x₂ := by
                    refine (Fintype.sum_of_injective (Function.update κ₁ t)
                      (fun o₁ o₂ h => by simpa using congrFun h t) _ _ (fun κ'' hκ'' => ?_)
                      (fun o => ?_)).symm
                    · have hu : Function.update κ'' t none ≠ κ₁ := by
                        intro hu; apply hκ''
                        refine ⟨κ'' t, funext fun j => ?_⟩
                        by_cases hjt : j = t
                        · subst hjt; simp
                        · have := congrFun hu j; simpa [Function.update_of_ne hjt] using this.symm
                      simp [hu]
                    · simp [Function.update_idem, hκ₁]
                  rw [hlhs, Fintype.sum_option]
                  simp only [Option.elim_none, star_zero, zero_mul, zero_add, Option.elim_some]
                  refine Finset.sum_congr rfl fun l₁ _ => ?_
                  ring
              · simp only [hu', ↓reduceIte, mul_zero]
                refine (Finset.sum_eq_zero fun l₁ _ => Finset.sum_eq_zero fun l₂ _ => ?_).symm
                have hκne : κ' ≠ Function.update κ₂ t (some l₂) := fun h =>
                  hu' (by rw [h]; simp [Function.update_idem, hκ₂])
                simp [hκne]
            · rw [if_neg hc]
              by_cases hrest : m' = m₁ ∧ m' = m₂ ∧ r' = r₂
              · obtain ⟨hm₁, hm₂, hr₂⟩ := hrest
                rw [hm₁, hr₂]
                by_cases hκ₁ : κ₁ t = none
                · have hκ₂ : κ₂ t ≠ none := fun h => hc ⟨hm₁, hm₂, hr₂, hκ₁, h⟩
                  have hu' : Function.update κ' t none ≠ κ₂ := fun h => hκ₂ (by rw [← h]; simp)
                  simp [hu']
                · have hz : ∀ κ'' : Env2 P.L k, Function.update κ'' t none ≠ κ₁ := fun κ'' h =>
                    hκ₁ (by rw [← h]; simp)
                  simp [hz]
              · by_cases hm₁ : m' = m₁
                · have hne' : ¬(m' = m₂ ∧ r' = r₂) := fun ⟨h1, h2⟩ => hrest ⟨hm₁, h1, h2⟩
                  have : ¬(m' = m₂ ∧ r' = r₂ ∧ Function.update κ' t none = κ₂) :=
                    fun ⟨h1, h2, _⟩ => hne' ⟨h1, h2⟩
                  simp [this]
                · have hs0 : ∑ r'' : Ref k, ∑ κ'' : Env2 P.L k,
                      star (if m' = m₁ ∧ r'' = r₁ ∧ Function.update κ'' t none = κ₁
                        then (κ'' t).elim 0 fun l => K l x' x₁ else 0) *
                        X (r'', κ'') (r', κ') = 0 := by
                    simp [hm₁]
                  rw [Finset.sum_eq_single r₁ (fun r'' _ hr'' => by simp [hr''])
                    (fun h => absurd (Finset.mem_univ _) h)] at hs0
                  simp [hm₁]
          · intro r'' _ hr''
            exact Finset.sum_eq_zero fun κ'' _ => by simp [hr'']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro m'' _ hm''
          exact Finset.sum_eq_zero fun r'' _ => Finset.sum_eq_zero fun κ'' _ => by
            simp [hm'']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x'' _ hx''
        exact Finset.sum_eq_zero fun m'' _ => Finset.sum_eq_zero fun r'' _ =>
          Finset.sum_eq_zero fun κ'' _ => by simp [hx'']
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    by_cases hc : m₁ = m₂ ∧ κ₁ t = none ∧ κ₂ t = none
    · obtain ⟨hm, hκ₁, hκ₂⟩ := hc
      subst hm
      rw [if_pos ⟨rfl, hκ₁, hκ₂⟩]
      have hcollapse : ∀ x' : Fin D,
          ∑ m' : P.Mem, ∑ r' : Ref k, ∑ κ' : Env2 P.L k,
            (if m' = m₁ ∧ m' = m₁ ∧ r' = r₂ ∧ κ₁ t = none ∧ κ₂ t = none then
              ∑ l₁ : Lab2 k ⊕ Lab2 k, ∑ l₂ : Lab2 k ⊕ Lab2 k,
                if κ' = Function.update κ₂ t (some l₂) then
                  X (r₁, Function.update κ₁ t (some l₁)) (r₂, Function.update κ₂ t (some l₂)) *
                    (star (K l₁ x' x₁) * K l₂ x' x₂)
                else 0
            else 0) =
          ∑ l₁ : Lab2 k ⊕ Lab2 k, ∑ l₂ : Lab2 k ⊕ Lab2 k,
            X (r₁, Function.update κ₁ t (some l₁)) (r₂, Function.update κ₂ t (some l₂)) *
              (star (K l₁ x' x₁) * K l₂ x' x₂) := by
        intro x'
        rw [Finset.sum_eq_single m₁]
        · rw [Finset.sum_eq_single r₂]
          · simp only [hκ₁, hκ₂, and_self, ↓reduceIte]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l₂ _ => ?_
            simp
          · intro r' _ hr'; simp [hr']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro m' _ hm'; simp [hm']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hcollapse]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l₂ _ => ?_
      simp only [← Finset.mul_sum, Matrix.mul_apply, Matrix.conjTranspose_apply]
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun m' _ =>
        Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun κ' _ => ?_
      rw [if_neg]
      rintro ⟨hm₁, hm₂, _, hκ₁, hκ₂⟩
      exact hc ⟨hm₁.symm.trans hm₂, hκ₁, hκ₂⟩
  rw [hentry]
  split_ifs with hc
  · set T := ∑ l₁ : Lab2 k ⊕ Lab2 k, ∑ l₂ : Lab2 k ⊕ Lab2 k,
      X (r₁, Function.update κ₁ t (some l₁)) (r₂, Function.update κ₂ t (some l₂)) *
        ((K l₁)ᴴ * K l₂) x₁ x₂
    have hneg : T = -T := by
      have hre : T = ∑ l₁ : Lab2 k ⊕ Lab2 k, ∑ l₂ : Lab2 k ⊕ Lab2 k,
          X (r₁, Function.update κ₁ t (some (flipSumLab2 l₁)))
            (r₂, Function.update κ₂ t (some (flipSumLab2 l₂))) *
            ((K (flipSumLab2 l₁))ᴴ * K (flipSumLab2 l₂)) x₁ x₂ :=
        (Equiv.sum_comp flipSumLab2 (fun l₁ =>
          ∑ l₂ : Lab2 k ⊕ Lab2 k,
            X (r₁, Function.update κ₁ t (some l₁)) (r₂, Function.update κ₂ t (some l₂)) *
              ((K l₁)ᴴ * K l₂) x₁ x₂)).symm.trans
          (Finset.sum_congr rfl fun l₁ _ =>
            (Equiv.sum_comp flipSumLab2 (fun l₂ =>
              X (r₁, Function.update κ₁ t (some (flipSumLab2 l₁)))
                (r₂, Function.update κ₂ t (some l₂)) *
                ((K (flipSumLab2 l₁))ᴴ * K l₂) x₁ x₂)).symm)
      conv_lhs => rw [hre]
      change ∑ l₁, ∑ l₂,
          X (r₁, Function.update κ₁ t (some (flipSumLab2 l₁)))
            (r₂, Function.update κ₂ t (some (flipSumLab2 l₂))) *
            ((K (flipSumLab2 l₁))ᴴ * K (flipSumLab2 l₂)) x₁ x₂ =
        -(∑ l₁, ∑ l₂,
          X (r₁, Function.update κ₁ t (some l₁)) (r₂, Function.update κ₂ t (some l₂)) *
            ((K l₁)ᴴ * K l₂) x₁ x₂)
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ => ?_
      have hfupd : ∀ (κ : Env2 P.L k) (l : Lab2 k ⊕ Lab2 k),
          Function.update κ t (some (flipSumLab2 l)) = flipEnvAt t (Function.update κ t (some l)) :=
        fun κ l => by
          simp only [flipEnvAt, Function.update_self, Function.update_idem, flipOptLab2,
            Equiv.optionCongr_apply, Option.map_some]
      rw [hfupd, hfupd, hX.2]
      by_cases hx : X (r₁, Function.update κ₁ t (some l₁)) (r₂, Function.update κ₂ t (some l₂)) = 0
      · simp [hx]
      · have ho := hX.1 _ _ _ _ hx
        simp only [Function.update_self] at ho
        rw [hKflip l₁ l₂ ho.1 ho.2, neg_mul]
    rw [Matrix.zero_apply]; linear_combination hneg / 2
  · exact (Matrix.zero_apply _ _).symm

end CoinFlip

end

end Indefinite.LC
