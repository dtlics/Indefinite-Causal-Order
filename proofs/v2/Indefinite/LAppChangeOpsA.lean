import Indefinite.LAppSequences
import Indefinite.LAppPortBound

/-!
# Low-range change operators, part A: rearrangement, coloring and Bell insertions (`LAppChangeOpsA`)

First, self-contained part of the Tier C module `LAppChangeOps` (row `LAppChangeOps` of
Tier C outline Part 5.7, Lemma 9 chain), split at a lemma boundary following
Tier C outline 3.2.  Consumers (`LAppLongTerms`, `LAppFixedMiddle`) import
`Indefinite.LAppChangeOps`, which imports and re-exports this file.

**Paper.**  Appendix C (`sections/locations.tex`), subsection "Bounding the longer sequences"
(`app:sequences`, lines 193–272):
* **Rearrangement cost (`norm_rearranged_le`):** the index rearrangement
  `T_{gi, aj} ↦ ∑ T_{gi, aj} |g, j⟩⟨a, i|` (`LAppSequencesA.rearrange`) is a partial transpose
  on the second auxiliary register of norm cost at most `n = 2^k` ("bound the `n`-by-`n` block
  matrix by its largest block norm times `n`").
* **Coloring (`coloring_average`):** independently coloring each slot forward or reverse with
  probability `1/2`, restricting each change to its color and doubling its coefficient kills
  same-slot reuse (opposite colors cannot match; same-color repeats vanish by tag via
  `LAppSequencesA.stepOp_mul_preservesSlot_mul_stepOp_eq_zero`), so averaging recovers the
  slot-distinct sum `wordOpDistinct` exactly.
* **Insertion-map factorization (`sum_changeOp_eq`, `coloredStepSum_eq_fwd/rev`):** let
  `V_C = envInsertC`, `V_P = envInsertP` be direct sums of the Bell insertion maps over completed
  tag strings on the one-hole space `EnvHoleIdx`.  A colored forward sum factors as
  `(if b then 1 else auxSwap) * V_P * holeSwap * P_f * V_Cᴴ`, and a colored reverse sum is its
  adjoint with `P_r = I - P_f`.
* **Fixed-error middle factor (`coloredStepSum_rev_fwd_eq`, `[X2]`):** in a reverse change
  followed by a forward change on the same box with intervening filter `auxFilter D' =
  (I ⊗ D'ᵀ) ⊗ I`, `D'ᵀ` acts only on the spectator auxiliary index, so
  `P_f V_Cᴴ (I ⊗ D'ᵀ) V_C P_r = P_f (V_Cᴴ V_C - I) P_r (I ⊗ D'ᵀ)`.
* **Port-bound norm transfer (`PortBound`, `PortBoundTwoSided`):** decomposing `EnvHoleIdx` and
  `AuxEnv` into orthogonal blocks indexed by the completed tag subset `U ⊆ S` identifies
  `envInsert` on each block with `LAppPortBound.insertVE`, transferring `[L6b]` sector mapping,
  `PortBound` (`‖V P_a‖, ‖Vᴴ Q_a‖ ≤ √(1 + a/n)`) and `PortBoundTwoSided`
  (`‖(Vᴴ V - I) P_a P'_{a'}‖ ≤ max(a, a') / n`).

**Plan.**  Tier C outline Part 5.7 (row `LAppChangeOps`: imports `LAppSequences`,
`LAppPortBound`, `LAppExceptional`; consumers `LAppLongTerms`, `LAppFixedMiddle`), Part 3.2,
Part 5.9 (`LAppFixedMiddle`); lower-bound appendix outline §1.B `[L10]`, §1.C `[X2]`, §2.B `[L10]`,
§2.C `[X2]`, §5.3 entry `LAppChangeOps` (`sum_changeOp_eq`, `coloring_average`,
`norm_rearranged_le`).

## Contents

* **Coloring & crude bounds:** `stepSumOn`, `coloredStepSum`, `coloredWordOp`,
  `coloredStepSum_dual`, **`coloring_average`**, `norm_stepOp_le`, `norm_coloredStepSum_le`,
  `norm_wordOpDistinct_le`.
* **Partial-transpose norm:** **`norm_rearranged_le`**.
* **One-hole environment space and Bell insertions:** `EnvHoleIdx`, `tagMk`, `envInsert`,
  `envInsertC`, `envInsertP`, `holeSwap`, `auxSwap`, `holeColorProj`, `holeAuxOp`, their
  algebraic identities (`auxFilter_mul_envInsert`, `holeColorProj_mul_compl`, etc.),
  `stepSumOn_eq_fwd`, `stepSumOn_eq_rev`, **`sum_changeOp_eq`**, `coloredStepSum_eq_fwd`,
  `coloredStepSum_eq_rev`, and **`coloredStepSum_rev_fwd_eq`** (`[X2]`).
* **Fresh site families and `PortBound` / `PortBoundTwoSided` transfer:** `envFreshSites`,
  `auxFreshSites`, `holeFreshSites`, commutation lemmas (`envFreshSites_sectorProj_commute_*`,
  `holeSwap_commute_sectorProj`, `holeColorProj_commute_sectorProj`,
  `holeAuxOp_commute_sectorProj`, `auxSwap_commute_sectorProj`, `auxFilter_commute_sectorProj`),
  sector-mapping lemmas (`envInsert_mapsTo_*`, `envInsert_conjTranspose_mapsTo_*`,
  `envInsert_gram_sub_one_mapsTo_*`), and L2 operator-norm bounds
  `norm_envInsert_mul_sectorProj_le`, `norm_envInsert_conjTranspose_mul_sectorProj_le`,
  `norm_envInsert_gram_sub_one_mul_le`.

## Proof routes

* `coloring_average`: expand `coloredWordOp` as a sum over all `s : Fin w.length → Fin P.L`
  (`listProdRev` of sums).  For non-injective `s`, pick a minimal colliding pair `q₁ < q₂` with
  `s q₁ = s q₂` (no `q₁ < q < q₂` uses `s q₁`): if `w[q₁].isFwd ≠ w[q₂].isFwd` then no coloring
  satisfies both `col (s q₁) = w[q₁].isFwd` and `col (s q₂) = w[q₂].isFwd`; if
  `w[q₁].isFwd = w[q₂].isFwd` then `LAppSequencesA.stepOp_mul_preservesSlot_mul_stepOp_eq_zero`
  kills `wordChainOp`.  For injective `s`, exactly `2^(P.L - w.length)` colorings satisfy
  `∀ q, col (s q) = w[q].isFwd`, matching `2^w.length / 2^P.L = 2^-(P.L - w.length)`.
* `norm_rearranged_le`: write `rearrange W = ∑ i j : TC.Dat k, P_{j, i} * W * P_{j, i}` where
  `P_{j, i}` sets the second coordinate of `Aux k` from `i` to `j` (identity elsewhere), and
  apply the exact Cauchy–Schwarz inner-product bound of `TCRegisterOpsA.norm_ptAt_le`.
* `stepSumOn_eq_fwd`: entrywise matrix multiplication (`Matrix.mul_apply`, `Finset.sum_ite_eq`);
  at most one slot `s ∈ S` contributes to each `(p', p)` because `stepOp` changes slot `s` from
  `tagC` to `tagP` (`not_isSlotTagP_and_isSlotTagC`) and fixes all `s' ≠ s`.
  `stepSumOn_eq_rev` follows by taking `conjTranspose` and flipping `col`.
* `envInsert_mapsTo_*`, `norm_envInsert_*`: partition `AuxEnv` by the `isC`-tagged subset
  `U ⊆ S` of `p.2` and `EnvHoleIdx S` by the completed tag subset `U = insert q.1 (...) ⊆ S`.
  Each `U`-block is bijective to `FullIdx U (TC.Dat k) × E_U'` (resp. `HoleIdx U (TC.Dat k) ×
  E_U'`) via a `SiteFamily.IsFieldMap` (`LAppPortBoundA`) that conjugates `envInsert S isC` to
  `insertVE U (TC.Dat k) E_U'`.  Apply `insertVE_mapsTo`, `insertVE_conjTranspose_mapsTo`,
  `PortBoundAt.norm_mul_sectorProj_le`, `PortBoundAt.norm_conjTranspose_mul_sectorProj_le`, and
  `PortBoundTwoSidedAt.norm_gram_sub_one_mul_le` blockwise (blocks for distinct `U` are
  orthogonal in both domain and codomain).  For the opposite tag `!isC` and for `Disjoint T S`,
  `envInsert S isC` intertwines `symProjAt t T` directly entrywise.
* `norm_stepOp_le`: apply `stepSumOn_eq_fwd` (or `_rev`) with `S = {s}` and `col = fun _ =>
  c.isFwd`; on a singleton `S = {s}`, `(envInsert {s} isC)ᴴ * envInsert {s} isC = 1` (isometry),
  so `‖envInsert {s} isC‖ ≤ 1`, and `holeSwap`, `auxSwap` are unitary.

Private helpers go in the namespace `Indefinite.LApp.LAppChangeOpsAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Colored change sums and the coloring average (`coloring_average`) -/

section Coloring

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [DecidableEq κ]

variable (k κ) in
/-- Sum of `stepOp P k κ c s` over slots `s ∈ S` whose color `col s` matches `c.isFwd`. -/
def stepSumOn (S : Finset (Fin P.L)) (col : Fin P.L → Bool) (c : Change) :
    CMatrix (AuxEnv P k κ) :=
  ∑ s ∈ S.filter (fun s => col s = c.isFwd), stepOp P k κ c s

variable (k κ) in
/-- Colored single-change sum on the open slots of `c.box` under `baseCfg`. -/
def coloredStepSum (baseCfg : Fin P.L → SlotInsert k) (col : Fin P.L → Bool) (c : Change) :
    CMatrix (AuxEnv P k κ) :=
  stepSumOn P k κ (openSlots P baseCfg c.box) col c

theorem coloredStepSum_def (baseCfg : Fin P.L → SlotInsert k) (col : Fin P.L → Bool) (c : Change) :
    coloredStepSum P k κ baseCfg col c =
      ∑ s ∈ (openSlots P baseCfg c.box).filter (fun s => col s = c.isFwd),
        stepOp P k κ c s :=
  rfl

theorem stepSumOn_const (S : Finset (Fin P.L)) (c : Change) :
    stepSumOn P k κ S (fun _ => c.isFwd) c = ∑ s ∈ S, stepOp P k κ c s := by
  simp [stepSumOn]

theorem stepSumOn_dual (S : Finset (Fin P.L)) (col : Fin P.L → Bool) (c : Change) :
    (stepSumOn P k κ S col c)ᴴ = stepSumOn P k κ S (fun s => !col s) c.dual := by
  simp only [stepSumOn, Matrix.conjTranspose_sum, ← stepOp_dual, Change.isFwd_dual]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext s
  simp only [Finset.mem_filter]
  cases col s <;> cases c.isFwd <;> simp

theorem coloredStepSum_dual (baseCfg : Fin P.L → SlotInsert k) (col : Fin P.L → Bool)
    (c : Change) :
    (coloredStepSum P k κ baseCfg col c)ᴴ =
      coloredStepSum P k κ baseCfg (fun s => !col s) c.dual := by
  simpa only [coloredStepSum, Change.box_dual] using
    stepSumOn_dual (k := k) (κ := κ) P (openSlots P baseCfg c.box) col c

variable [Fintype κ]

variable (k κ) in
/-- Colored word operator: product of colored single-change sums interleaved with `auxFilter`. -/
def coloredWordOp (baseCfg : Fin P.L → SlotInsert k) (col : Fin P.L → Bool)
    (w : List Change) (D : HiddenMat → CMatrix (TC.Dat k)) : CMatrix (AuxEnv P k κ) :=
  listProdRev (List.ofFn fun q : Fin w.length =>
    coloredStepSum P k κ baseCfg col w[q] * auxFilter P k κ (D w[q].inMat))

@[simp] theorem coloredWordOp_nil (baseCfg : Fin P.L → SlotInsert k) (col : Fin P.L → Bool)
    (D : HiddenMat → CMatrix (TC.Dat k)) :
    coloredWordOp P k κ baseCfg col [] D = 1 := rfl

theorem coloredWordOp_concat (baseCfg : Fin P.L → SlotInsert k) (col : Fin P.L → Bool)
    (w : List Change) (c : Change) (D : HiddenMat → CMatrix (TC.Dat k)) :
    coloredWordOp P k κ baseCfg col (w ++ [c]) D =
      coloredStepSum P k κ baseCfg col c * auxFilter P k κ (D c.inMat) *
        coloredWordOp P k κ baseCfg col w D := by
  have hof : (List.ofFn fun q : Fin (w ++ [c]).length =>
        coloredStepSum P k κ baseCfg col (w ++ [c])[q] *
          auxFilter P k κ (D (w ++ [c])[q].inMat)) =
      (List.ofFn fun q : Fin w.length =>
        coloredStepSum P k κ baseCfg col w[q] * auxFilter P k κ (D w[q].inMat)) ++
      [coloredStepSum P k κ baseCfg col c * auxFilter P k κ (D c.inMat)] := by
    apply List.ext_getElem
    · simp
    · intro i h1 _h2
      rw [List.getElem_ofFn]
      by_cases hi : i < w.length
      · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn]
        simp only [Fin.getElem_fin, List.getElem_append_left hi]
      · have heq : i = w.length := by simp at h1; omega
        subst heq
        rw [List.getElem_append_right (by simp)]
        simp only [Fin.getElem_fin, List.length_ofFn, Nat.sub_self, List.getElem_singleton,
          List.getElem_append_right (Nat.le_refl w.length)]
  rw [coloredWordOp, hof, listProdRev_concat, coloredWordOp]

namespace LAppChangeOpsAux

private theorem coloredWordOp_eq_sum_slots {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (baseCfg : Fin P.L → SlotInsert k) (col : Fin P.L → Bool) (w : List Change)
    (Dmat : HiddenMat → CMatrix (TC.Dat k)) :
    coloredWordOp P k κ baseCfg col w Dmat =
      ∑ s ∈ Fintype.piFinset (fun q : Fin w.length =>
          (openSlots P baseCfg w[q].box).filter fun x => col x = w[q].isFwd),
        wordChainOp P k κ w s fun q => Dmat w[q].inMat := by
  induction w using List.reverseRecOn with
  | nil =>
    have hpi : Fintype.piFinset (fun q : Fin ([] : List Change).length =>
        (openSlots P baseCfg ([] : List Change)[q].box).filter fun x =>
          col x = ([] : List Change)[q].isFwd) = {Fin.elim0} := by
      ext s
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; funext q; exact Fin.elim0 q
      · intro hs; subst hs; intro q; exact Fin.elim0 q
    rw [coloredWordOp_nil, hpi, Finset.sum_singleton, wordChainOp]
    rfl
  | append_singleton u c ih =>
    rw [coloredWordOp_concat, ih, coloredStepSum_def, Finset.sum_mul, Finset.sum_mul]
    have hsplit : ∀ (t : Fin u.length → Fin P.L) (sl : Fin P.L),
        wordChainOp P k κ (u ++ [c])
            (fun q : Fin (u ++ [c]).length => if hq : q.1 < u.length then t ⟨q.1, hq⟩ else sl)
            (fun q => Dmat (u ++ [c])[q].inMat) =
          stepOp P k κ c sl * auxFilter P k κ (Dmat c.inMat) *
            wordChainOp P k κ u t (fun q => Dmat u[q].inMat) := by
      intro t sl
      have hof : (List.ofFn fun q : Fin (u ++ [c]).length =>
            stepOp P k κ (u ++ [c])[q]
                (if hq : q.1 < u.length then t ⟨q.1, hq⟩ else sl) *
              auxFilter P k κ (Dmat (u ++ [c])[q].inMat)) =
          (List.ofFn fun q : Fin u.length =>
            stepOp P k κ u[q] (t q) * auxFilter P k κ (Dmat u[q].inMat)) ++
          [stepOp P k κ c sl * auxFilter P k κ (Dmat c.inMat)] := by
        apply List.ext_getElem
        · simp
        · intro i h1 _h2
          rw [List.getElem_ofFn]
          by_cases hi : i < u.length
          · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn]
            simp only [Fin.getElem_fin, List.getElem_append_left hi, hi, dite_true]
          · have heq : i = u.length := by simp at h1; omega
            subst heq
            rw [List.getElem_append_right (by simp)]
            simp only [Fin.getElem_fin, List.length_ofFn, Nat.sub_self, List.getElem_singleton,
              List.getElem_append_right (Nat.le_refl u.length), lt_self_iff_false, dite_false]
      rw [wordChainOp, hof, listProdRev_concat, wordChainOp]
    let S_u : Fin u.length → Finset (Fin P.L) := fun q =>
      (openSlots P baseCfg u[q].box).filter fun x => col x = u[q].isFwd
    let S_last : Finset (Fin P.L) :=
      (openSlots P baseCfg c.box).filter fun x => col x = c.isFwd
    let S_all : Fin (u ++ [c]).length → Finset (Fin P.L) := fun q =>
      (openSlots P baseCfg (u ++ [c])[q].box).filter fun x => col x = (u ++ [c])[q].isFwd
    calc ∑ sl ∈ S_last, stepOp P k κ c sl * auxFilter P k κ (Dmat c.inMat) *
            ∑ t ∈ Fintype.piFinset S_u, wordChainOp P k κ u t (fun q => Dmat u[q].inMat)
        = ∑ p ∈ S_last ×ˢ Fintype.piFinset S_u,
            stepOp P k κ c p.1 * auxFilter P k κ (Dmat c.inMat) *
              wordChainOp P k κ u p.2 (fun q => Dmat u[q].inMat) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun sl _ => ?_
          rw [Matrix.mul_sum]
      _ = ∑ s ∈ Fintype.piFinset S_all,
            wordChainOp P k κ (u ++ [c]) s (fun q => Dmat (u ++ [c])[q].inMat) := by
          refine Finset.sum_nbij'
            (fun p => fun q => if hq : q.1 < u.length then p.2 ⟨q.1, hq⟩ else p.1)
            (fun s => (s ⟨u.length, by simp⟩, fun q => s ⟨q.1, by simp⟩))
            ?_ ?_ ?_ ?_ ?_
          · intro ⟨sl, t⟩ hp
            simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
            intro q
            by_cases hq : q.1 < u.length
            · simpa [S_all, S_u, hq, List.getElem_append_left hq] using hp.2 ⟨q.1, hq⟩
            · have heq : q.1 = u.length := by have := q.2; simp at this; omega
              simpa [S_all, S_last, hq, List.getElem_append_right (Nat.le_of_eq heq.symm), heq]
                using hp.1
          · intro s hs
            simp only [Finset.mem_product, Fintype.mem_piFinset] at hs ⊢
            refine ⟨?_, fun q => ?_⟩
            · have := hs ⟨u.length, by simp⟩
              simpa [S_all, S_last] using this
            · have := hs ⟨q.1, by simp⟩
              simpa [S_all, S_u, List.getElem_append_left q.2] using this
          · intro ⟨sl, t⟩ _
            ext
            · simp
            · rename_i q; simp [q.2]
          · intro s _
            funext q
            by_cases hq : q.1 < u.length
            · simp [hq]
            · have heq : q.1 = u.length := by have := q.2; simp at this; omega
              simp only [hq, dite_false]
              congr 1; exact Fin.ext heq.symm
          · intro ⟨sl, t⟩ _
            exact (hsplit t sl).symm

private theorem preservesSlot_mul {D k : ℕ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {κ : Type} [Fintype κ] [DecidableEq κ]
    {s : Fin P.L} {X Y : CMatrix (AuxEnv P k κ)}
    (hX : ∀ p' p : AuxEnv P k κ, p'.2 s ≠ p.2 s → X p' p = 0)
    (hY : ∀ p' p : AuxEnv P k κ, p'.2 s ≠ p.2 s → Y p' p = 0) :
    ∀ p' p : AuxEnv P k κ, p'.2 s ≠ p.2 s → (X * Y) p' p = 0 := by
  intro p' p hne
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases h1 : p'.2 s = q.2 s
  · rw [hY q p (h1 ▸ hne), mul_zero]
  · rw [hX p' q h1, zero_mul]

private theorem preservesSlot_one {D k : ℕ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {κ : Type} [DecidableEq κ]
    (s : Fin P.L) :
    ∀ p' p : AuxEnv P k κ, p'.2 s ≠ p.2 s → (1 : CMatrix (AuxEnv P k κ)) p' p = 0 := by
  intro p' p hne
  have : p' ≠ p := fun h => hne (by rw [h])
  simp [this]

private theorem preservesSlot_auxFilter {D k : ℕ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {κ : Type} [Fintype κ] [DecidableEq κ]
    (s : Fin P.L) (M : CMatrix (TC.Dat k)) :
    ∀ p' p : AuxEnv P k κ, p'.2 s ≠ p.2 s → auxFilter P k κ M p' p = 0 := by
  intro p' p hne
  have : p'.2 ≠ p.2 := fun h => hne (by rw [h])
  simp [auxFilter, Matrix.kroneckerMap_apply, Matrix.one_apply, this]

private theorem preservesSlot_stepOp_of_ne {D k : ℕ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {κ : Type} [DecidableEq κ]
    (c : Change) {s s' : Fin P.L} (hs : s ≠ s') :
    ∀ p' p : AuxEnv P k κ, p'.2 s ≠ p.2 s → stepOp P k κ c s' p' p = 0 := by
  intro p' p hne
  cases c with
  | fwdA =>
    simp only [stepOp, stepOpFwdA, Matrix.of_apply]
    exact if_neg fun h => hne (h.1 s hs)
  | fwdB =>
    simp only [stepOp, stepOpFwdB, Matrix.of_apply]
    exact if_neg fun h => hne (h.1 s hs)
  | revA =>
    simp only [stepOp, Matrix.conjTranspose_apply, stepOpFwdA, Matrix.of_apply, star_eq_zero]
    exact if_neg fun h => hne (h.1 s hs).symm
  | revB =>
    simp only [stepOp, Matrix.conjTranspose_apply, stepOpFwdB, Matrix.of_apply, star_eq_zero]
    exact if_neg fun h => hne (h.1 s hs).symm

private theorem preservesSlot_listProdRev {D k : ℕ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {κ : Type} [Fintype κ] [DecidableEq κ]
    {s : Fin P.L} (L : List (CMatrix (AuxEnv P k κ)))
    (hL : ∀ A ∈ L, ∀ p' p : AuxEnv P k κ, p'.2 s ≠ p.2 s → A p' p = 0) :
    ∀ p' p : AuxEnv P k κ, p'.2 s ≠ p.2 s → listProdRev L p' p = 0 := by
  induction L with
  | nil => exact preservesSlot_one s
  | cons A As ih =>
    exact preservesSlot_mul
      (ih fun B hB => hL B (List.mem_cons_of_mem _ hB))
      (hL A List.mem_cons_self)

private theorem wordChainOp_eq_zero_of_dup {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (w : List Change) (s : Fin w.length → Fin P.L) (Dmat : Fin w.length → CMatrix (TC.Dat k))
    {q₁ q₂ : Fin w.length} (hlt : q₁.1 < q₂.1) (hs : s q₁ = s q₂)
    (hdir : w[q₁].isFwd = w[q₂].isFwd)
    (hmid : ∀ q : Fin w.length, q₁.1 < q.1 → q.1 < q₂.1 → s q ≠ s q₁) :
    wordChainOp P k κ w s Dmat = 0 := by
  let f : Fin w.length → CMatrix (AuxEnv P k κ) :=
    fun q => stepOp P k κ w[q] (s q) * auxFilter P k κ (Dmat q)
  have hL : List.ofFn f =
      (List.ofFn fun i : Fin q₁.1 => f ⟨i.1, by omega⟩) ++
      [f q₁] ++
      (List.ofFn fun i : Fin (q₂.1 - q₁.1 - 1) => f ⟨q₁.1 + 1 + i.1, by omega⟩) ++
      [f q₂] ++
      (List.ofFn fun i : Fin (w.length - q₂.1 - 1) => f ⟨q₂.1 + 1 + i.1, by omega⟩) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      by_cases h1 : i < q₁.1
      · rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega),
          List.getElem_append_left (by simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega),
          List.getElem_append_left (by simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega),
          List.getElem_append_left (by simp only [List.length_ofFn]; exact h1),
          List.getElem_ofFn]
      · by_cases h2 : i = q₁.1
        · subst h2
          rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega),
            List.getElem_append_left (by simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega),
            List.getElem_append_left (by simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega),
            List.getElem_append_right (by simp only [List.length_ofFn]; exact Nat.le_refl _)]
          simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
        · by_cases h3 : i < q₂.1
          · rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega),
              List.getElem_append_left (by simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega),
              List.getElem_append_right (by simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega)]
            simp only [List.length_append, List.length_ofFn, List.length_singleton, List.getElem_ofFn]
            congr 1; ext; dsimp; omega
          · by_cases h4 : i = q₂.1
            · subst h4
              rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega),
                List.getElem_append_right (by simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega)]
              simp only [List.length_append, List.length_ofFn, List.length_singleton,
                List.getElem_singleton]
            · rw [List.getElem_append_right (by simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega),
                List.getElem_ofFn]
              congr 1; ext; simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega
  rw [wordChainOp, hL]
  simp only [listProdRev_append, listProdRev, Matrix.one_mul, f]
  have hpres : ∀ p' p : AuxEnv P k κ, p'.2 (s q₁) ≠ p.2 (s q₁) →
      (auxFilter P k κ (Dmat q₂) *
        listProdRev (List.ofFn fun i : Fin (q₂.1 - q₁.1 - 1) =>
          stepOp P k κ (w[q₁.1 + 1 + i.1]'(by omega)) (s ⟨q₁.1 + 1 + i.1, by omega⟩) *
            auxFilter P k κ (Dmat ⟨q₁.1 + 1 + i.1, by omega⟩))) p' p = 0 := by
    refine preservesSlot_mul (preservesSlot_auxFilter (s q₁) _) (preservesSlot_listProdRev _ ?_)
    intro A hA
    rw [List.mem_ofFn] at hA
    rcases hA with ⟨i, rfl⟩
    exact preservesSlot_mul
      (preservesSlot_stepOp_of_ne _ (hmid ⟨q₁.1 + 1 + i.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).symm)
      (preservesSlot_auxFilter (s q₁) _)
  have hzero := stepOp_mul_preservesSlot_mul_stepOp_eq_zero P hdir (s q₁) _ hpres
  calc _ = listProdRev (List.ofFn fun i : Fin (w.length - q₂.1 - 1) =>
              stepOp P k κ (w[q₂.1 + 1 + i.1]'(by omega)) (s ⟨q₂.1 + 1 + i.1, by omega⟩) *
                auxFilter P k κ (Dmat ⟨q₂.1 + 1 + i.1, by omega⟩)) *
            (stepOp P k κ w[q₂] (s q₁) *
              (auxFilter P k κ (Dmat q₂) *
                listProdRev (List.ofFn fun i : Fin (q₂.1 - q₁.1 - 1) =>
                  stepOp P k κ (w[q₁.1 + 1 + i.1]'(by omega)) (s ⟨q₁.1 + 1 + i.1, by omega⟩) *
                    auxFilter P k κ (Dmat ⟨q₁.1 + 1 + i.1, by omega⟩))) *
              stepOp P k κ w[q₁] (s q₁)) *
            (auxFilter P k κ (Dmat q₁) *
              listProdRev (List.ofFn fun i : Fin q₁.1 =>
                stepOp P k κ (w[i.1]'(by omega)) (s ⟨i.1, by omega⟩) *
                  auxFilter P k κ (Dmat ⟨i.1, by omega⟩))) := by
        rw [← hs]; simp only [Matrix.mul_assoc, Fin.getElem_fin]
    _ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]

private theorem exists_min_dup {β : Type*} {n : ℕ} (s : Fin n → β)
    (hni : ¬ Function.Injective s) :
    ∃ q₁ q₂ : Fin n, q₁.1 < q₂.1 ∧ s q₁ = s q₂ ∧
      ∀ q : Fin n, q₁.1 < q.1 → q.1 < q₂.1 → s q ≠ s q₁ := by
  classical
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨a, b, hab, hne⟩ := hni
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1.1 < p.2.1 ∧ s p.1 = s p.2
  have hne_pairs : pairs.Nonempty := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hab⟩⟩
    · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hab.symm⟩⟩
  obtain ⟨⟨q₁, q₂⟩, hmem, hmin⟩ := pairs.exists_min_image (fun p => p.2.1 - p.1.1) hne_pairs
  obtain ⟨hlt, hseq⟩ := (Finset.mem_filter.mp hmem).2
  refine ⟨q₁, q₂, hlt, hseq, fun q h1 h2 hsq => ?_⟩
  have hmem' : (q₁, q) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hsq.symm⟩
  have hle := hmin (q₁, q) hmem'
  dsimp only at hle
  omega

private theorem card_colorings_eq {L m : ℕ} {s : Fin m → Fin L} (hs : Function.Injective s)
    (dir : Fin m → Bool) :
    (Finset.univ.filter fun col : Fin L → Bool => ∀ q : Fin m, col (s q) = dir q).card =
      2 ^ (L - m) := by
  let img : Finset (Fin L) := Finset.univ.image s
  have himg_card : img.card = m := by
    rw [Finset.card_image_of_injective _ hs, Finset.card_univ, Fintype.card_fin]
  have hcompl_card : Fintype.card {x : Fin L // x ∉ img} = L - m := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, himg_card, Fintype.card_fin]
  have heq : Fintype.card {col : Fin L → Bool // ∀ q : Fin m, col (s q) = dir q} =
      Fintype.card ({x : Fin L // x ∉ img} → Bool) := by
    refine Fintype.card_congr
      { toFun := fun col x => col.1 x.1
        invFun := fun f =>
          ⟨fun x => if hx : ∃ q : Fin m, s q = x then dir hx.choose
            else f ⟨x, fun hm => by
              rcases Finset.mem_image.mp hm with ⟨q, _, rfl⟩
              exact hx ⟨q, rfl⟩⟩,
           fun q => by
            have hx : ∃ q' : Fin m, s q' = s q := ⟨q, rfl⟩
            simp only [dif_pos hx]
            congr 1; exact hs hx.choose_spec⟩
        left_inv := fun col => by
          apply Subtype.ext; funext x
          by_cases hx : ∃ q : Fin m, s q = x
          · simp only [dif_pos hx]
            rw [← col.2 hx.choose, hx.choose_spec]
          · simp [hx]
        right_inv := fun f => by
          funext ⟨x, hx⟩
          have hne : ¬ ∃ q : Fin m, s q = x := fun ⟨q, hq⟩ =>
            hx (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hq⟩)
          simp [hne] }
  rw [← Fintype.card_subtype, heq, Fintype.card_fun, Fintype.card_bool, hcompl_card]

end LAppChangeOpsAux

/-- **Plan `coloring_average`** (`locations.tex` lines 212–216, `[L10]`(4)): averaging the doubled
colored word operators uniformly over all `2^(P.L)` slot colorings recovers the slot-distinct sum
`wordOpDistinct` exactly. -/
theorem coloring_average (baseCfg : Fin P.L → SlotInsert k) (w : List Change)
    (D : HiddenMat → CMatrix (TC.Dat k)) :
    ((2 : ℂ) ^ P.L)⁻¹ •
        ∑ col : Fin P.L → Bool,
          ((2 : ℂ) ^ w.length) • coloredWordOp P k κ baseCfg col w D =
      wordOpDistinct P k κ baseCfg w D := by
  have hstep1 :
      ∑ col : Fin P.L → Bool, ((2 : ℂ) ^ w.length) • coloredWordOp P k κ baseCfg col w D =
        ((2 : ℂ) ^ w.length) •
          ∑ s ∈ Fintype.piFinset (fun q : Fin w.length => openSlots P baseCfg w[q].box),
            ∑ col : Fin P.L → Bool,
              if ∀ q : Fin w.length, col (s q) = w[q].isFwd then
                wordChainOp P k κ w s fun q => D w[q].inMat
              else 0 := by
    rw [← Finset.smul_sum]
    congr 1
    simp_rw [LAppChangeOpsAux.coloredWordOp_eq_sum_slots]
    calc ∑ col : Fin P.L → Bool,
            ∑ s ∈ Fintype.piFinset (fun q : Fin w.length =>
              (openSlots P baseCfg w[q].box).filter fun x => col x = w[q].isFwd),
              wordChainOp P k κ w s (fun q => D w[q].inMat)
        = ∑ col : Fin P.L → Bool,
            ∑ s ∈ Fintype.piFinset (fun q : Fin w.length => openSlots P baseCfg w[q].box),
              if ∀ q : Fin w.length, col (s q) = w[q].isFwd then
                wordChainOp P k κ w s (fun q => D w[q].inMat)
              else 0 := by
          refine Finset.sum_congr rfl fun col _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext s
          simp only [Fintype.mem_piFinset, Finset.mem_filter]
          exact ⟨fun h => ⟨fun q => (h q).1, fun q => (h q).2⟩,
            fun ⟨h1, h2⟩ q => ⟨h1 q, h2 q⟩⟩
      _ = _ := Finset.sum_comm
  rw [hstep1, smul_smul, wordOpDistinct]
  have hterm : ∀ s ∈ Fintype.piFinset (fun q : Fin w.length => openSlots P baseCfg w[q].box),
      (∑ col : Fin P.L → Bool,
        if ∀ q : Fin w.length, col (s q) = w[q].isFwd then
          wordChainOp P k κ w s fun q => D w[q].inMat
        else 0) =
      if Function.Injective s then
        ((2 : ℂ) ^ (P.L - w.length)) • wordChainOp P k κ w s (fun q => D w[q].inMat)
      else 0 := by
    intro s _
    by_cases hinj : Function.Injective s
    · rw [if_pos hinj, ← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
      have hcard := LAppChangeOpsAux.card_colorings_eq hinj (fun q => w[q].isFwd)
      rw [hcard]; push_cast; rfl
    · rw [if_neg hinj]
      obtain ⟨q₁, q₂, hlt, hseq, hmid⟩ := LAppChangeOpsAux.exists_min_dup s hinj
      by_cases hdir : w[q₁].isFwd = w[q₂].isFwd
      · have hz := LAppChangeOpsAux.wordChainOp_eq_zero_of_dup (κ := κ) P w s (fun q => D w[q].inMat)
          hlt hseq hdir hmid
        simp only [Fin.getElem_fin] at hz
        simp [hz]
      · refine Finset.sum_eq_zero fun col _ => if_neg fun hall => hdir ?_
        rw [← hall q₁, ← hall q₂, hseq]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.smul_sum, smul_smul]
  have hsub_eq :
      (Fintype.piFinset (fun q : Fin w.length => openSlots P baseCfg w[q].box)).filter
          Function.Injective =
        validSlotTuples P baseCfg w := by
    ext s
    simp only [Finset.mem_filter, Fintype.mem_piFinset, validSlotTuples, Finset.mem_univ, true_and]
    exact and_comm
  rw [hsub_eq]
  by_cases hlen : w.length ≤ P.L
  · have hcoef : ((2 : ℂ) ^ P.L)⁻¹ * (2 : ℂ) ^ w.length * (2 : ℂ) ^ (P.L - w.length) = 1 := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hlen,
        inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0))]
    rw [hcoef, one_smul]
  · have hempty : validSlotTuples P baseCfg w = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      have hcard := Fintype.card_le_of_injective s (Finset.mem_filter.mp hs).2.1
      simp at hcard
      omega
    rw [hempty, Finset.sum_empty, smul_zero]

end Coloring

/-! ### One-hole environment space, Bell insertions and change-sum factorization -/

section Insertions

/-- **One-hole environment configurations** (`locations.tex` lines 218–224): a missing slot `s ∈ S`,
the two non-Bell data indices `(x, y) : Aux k` (`x` = untouched auxiliary index, `y` = input index
at slot `s`), and the environment on all remaining slots `s' ≠ s`. -/
abbrev EnvHoleIdx {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (k : ℕ) (κ : Type)
    (S : Finset (Fin P.L)) : Type :=
  (s : S) × Aux k × ({s' : Fin P.L // s' ≠ s.1} → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ))

instance instDecidableEqEnvHoleIdx {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (k : ℕ) (κ : Type) [DecidableEq κ] (S : Finset (Fin P.L)) :
    DecidableEq (EnvHoleIdx P k κ S) :=
  letI : DecidableEq (Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) := inferInstance
  letI : ∀ s : S,
      DecidableEq ({s' : Fin P.L // s' ≠ s.1} → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) :=
    fun _ => Fintype.decidablePiFintype
  inferInstance

/-- Construct a `C`-tagged (`isC = true`) or `P`-tagged (`isC = false`) label `(inp, out)`. -/
def tagMk {k : ℕ} {κ : Type} (isC : Bool) (inp out : TC.Dat k) : LC.Lab1 k κ :=
  if isC then .tagC inp out else .tagP inp out

@[simp] theorem tagMk_true {k : ℕ} {κ : Type} (u a : TC.Dat k) :
    tagMk (κ := κ) true u a = .tagC u a := rfl

@[simp] theorem tagMk_false {k : ℕ} {κ : Type} (j v : TC.Dat k) :
    tagMk (κ := κ) false j v = .tagP j v := rfl

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [DecidableEq κ]

variable (k κ) in
/-- **Bell insertion map on the environment** (`V_C` when `isC = true`, `V_P` when `isC = false`,
`locations.tex` lines 218–224): inserts a normalized Bell pair `|Φ_n⟩` between the first auxiliary
register `p.1.1` and the fresh half of tag `isC` at the missing slot `q.1`, placing `q.2.1.2` in
the input half of slot `q.1`, copying `q.2.1.1` to the second auxiliary register `p.1.2`, and
keeping all remaining slots `s' ≠ q.1` unchanged. -/
def envInsert (S : Finset (Fin P.L)) (isC : Bool) :
    Matrix (AuxEnv P k κ) (EnvHoleIdx P k κ S) ℂ :=
  Matrix.of fun p q =>
    if p.1.2 = q.2.1.1 ∧
        p.2 q.1.1 = some (slotLab P q.1.1 (tagMk isC q.2.1.2 p.1.1)) ∧
        ∀ (s' : Fin P.L) (hs' : s' ≠ q.1.1), p.2 s' = q.2.2 ⟨s', hs'⟩ then
      (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹
    else 0

variable (k κ) in
/-- Bell insertion map `V_C` for `C`-tagged returns on slots `S`. -/
abbrev envInsertC (S : Finset (Fin P.L)) : Matrix (AuxEnv P k κ) (EnvHoleIdx P k κ S) ℂ :=
  envInsert P k κ S true

variable (k κ) in
/-- Bell insertion map `V_P` for `P`-tagged outward calls on slots `S`. -/
abbrev envInsertP (S : Finset (Fin P.L)) : Matrix (AuxEnv P k κ) (EnvHoleIdx P k κ S) ℂ :=
  envInsert P k κ S false

variable (k κ) in
/-- Involution swapping the two auxiliary indices on `AuxEnv` (leaves `LowEnv` unchanged). -/
def auxSwap : CMatrix (AuxEnv P k κ) :=
  Matrix.of fun p' p => if p' = ((p.1.2, p.1.1), p.2) then 1 else 0

variable (k κ) in
/-- Involution swapping the two non-Bell indices `(x, y)` on `EnvHoleIdx` (leaves the hole `q.1`
and all remaining slots `q.2.2` unchanged). -/
def holeSwap (S : Finset (Fin P.L)) : CMatrix (EnvHoleIdx P k κ S) :=
  Matrix.of fun q' q => if q' = ⟨q.1, (q.2.1.2, q.2.1.1), q.2.2⟩ then 1 else 0

variable (k κ) in
/-- Color projector `P_f` (`want = true`) or `P_r` (`want = false`) selecting the color of the
missing slot `q.1` on `EnvHoleIdx` (`locations.tex` lines 221–224). -/
def holeColorProj (S : Finset (Fin P.L)) (col : Fin P.L → Bool) (want : Bool) :
    CMatrix (EnvHoleIdx P k κ S) :=
  Matrix.diagonal fun q => if col q.1.1 = want then 1 else 0

variable (k κ) in
/-- Operator acting by `M` on the untouched auxiliary coordinate `q.2.1.1` of `EnvHoleIdx` and as
the identity on the hole `q.1`, input index `q.2.1.2` and remaining slots `q.2.2`. -/
def holeAuxOp (S : Finset (Fin P.L)) (M : CMatrix (TC.Dat k)) : CMatrix (EnvHoleIdx P k κ S) :=
  Matrix.of fun q' q =>
    if h : q'.1 = q.1 then
      if q'.2.1.2 = q.2.1.2 ∧
          ∀ (s' : Fin P.L) (hs' : s' ≠ q.1.1),
            q'.2.2 ⟨s', by rw [h]; exact hs'⟩ = q.2.2 ⟨s', hs'⟩ then
        M q'.2.1.1 q.2.1.1
      else 0
    else 0

theorem auxSwap_isHermitian : (auxSwap P k κ).IsHermitian := by
  ext ⟨⟨a', b'⟩, e'⟩ ⟨⟨a, b⟩, e⟩
  simp only [Matrix.conjTranspose_apply, auxSwap, Matrix.of_apply]
  have hiff : (((a, b), e) : AuxEnv P k κ) = ((b', a'), e') ↔
      (((a', b'), e') : AuxEnv P k κ) = ((b, a), e) := by
    constructor <;> intro h <;> rcases Prod.mk.inj h with ⟨h1, h2⟩ <;>
      rcases Prod.mk.inj h1 with ⟨ha, hb⟩ <;> simp [ha, hb, h2]
  by_cases h1 : (((a, b), e) : AuxEnv P k κ) = ((b', a'), e')
  · simp [h1, hiff.mp h1]
  · simp [h1, mt hiff.mpr h1]

theorem holeSwap_isHermitian (S : Finset (Fin P.L)) : (holeSwap P k κ S).IsHermitian := by
  ext ⟨s', ⟨a', b'⟩, r'⟩ ⟨s, ⟨a, b⟩, r⟩
  simp only [Matrix.conjTranspose_apply, holeSwap, Matrix.of_apply]
  have hiff : (⟨s, (a, b), r⟩ : EnvHoleIdx P k κ S) = ⟨s', (b', a'), r'⟩ ↔
      (⟨s', (a', b'), r'⟩ : EnvHoleIdx P k κ S) = ⟨s, (b, a), r⟩ := by
    constructor <;> intro h <;> cases h <;> rfl
  by_cases h1 : (⟨s, (a, b), r⟩ : EnvHoleIdx P k κ S) = ⟨s', (b', a'), r'⟩
  · simp [h1, hiff.mp h1]
  · simp [h1, mt hiff.mpr h1]

theorem holeColorProj_isHermitian (S : Finset (Fin P.L)) (col : Fin P.L → Bool) (want : Bool) :
    (holeColorProj P k κ S col want).IsHermitian := by
  rw [holeColorProj, Matrix.isHermitian_diagonal_iff]
  intro q; split_ifs <;> simp

theorem holeColorProj_const (S : Finset (Fin P.L)) (b : Bool) :
    holeColorProj P k κ S (fun _ => b) b = 1 := by
  ext q' q
  by_cases h : q' = q <;> simp [holeColorProj, Matrix.one_apply, h]

variable [Fintype κ]

theorem auxSwap_mul_self : auxSwap P k κ * auxSwap P k κ = 1 := by
  ext ⟨⟨a', b'⟩, e'⟩ ⟨⟨a, b⟩, e⟩
  simp only [Matrix.mul_apply, auxSwap, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ((b, a), e)]
  · by_cases h : (((a', b'), e') : AuxEnv P k κ) = ((a, b), e) <;> simp [h]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem holeSwap_mul_self (S : Finset (Fin P.L)) : holeSwap P k κ S * holeSwap P k κ S = 1 := by
  ext ⟨s', ⟨a', b'⟩, r'⟩ ⟨s, ⟨a, b⟩, r⟩
  simp only [Matrix.mul_apply, holeSwap, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (⟨s, (b, a), r⟩ : EnvHoleIdx P k κ S)]
  · by_cases h : (⟨s', (a', b'), r'⟩ : EnvHoleIdx P k κ S) = ⟨s, (a, b), r⟩ <;> simp [h]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem holeColorProj_mul_self (S : Finset (Fin P.L)) (col : Fin P.L → Bool) (want : Bool) :
    holeColorProj P k κ S col want * holeColorProj P k κ S col want =
      holeColorProj P k κ S col want := by
  rw [holeColorProj, Matrix.diagonal_mul_diagonal]
  congr 1; funext q; split_ifs <;> simp

theorem holeColorProj_mul_compl (S : Finset (Fin P.L)) (col : Fin P.L → Bool) (want : Bool) :
    holeColorProj P k κ S col want * holeColorProj P k κ S col (!want) = 0 := by
  rw [holeColorProj, holeColorProj, Matrix.diagonal_mul_diagonal]
  ext q' q
  by_cases h : q' = q
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
    cases h1 : col q'.1.1 <;> cases want <;> simp
  · simp [Matrix.diagonal_apply_ne _ h]

theorem holeAuxOp_commute_holeColorProj (S : Finset (Fin P.L)) (col : Fin P.L → Bool)
    (want : Bool) (M : CMatrix (TC.Dat k)) :
    Commute (holeAuxOp P k κ S M) (holeColorProj P k κ S col want) := by
  change holeAuxOp P k κ S M * holeColorProj P k κ S col want =
    holeColorProj P k κ S col want * holeAuxOp P k κ S M
  ext q' q
  simp only [holeColorProj, Matrix.mul_diagonal, Matrix.diagonal_mul, holeAuxOp, Matrix.of_apply]
  by_cases h : q'.1 = q.1
  · simp [h, mul_comm]
  · simp [h]

/-- `auxFilter D'` acts on the second auxiliary index, which is a spectator for `envInsert`. -/
theorem auxFilter_mul_envInsert (S : Finset (Fin P.L)) (isC : Bool) (D' : CMatrix (TC.Dat k)) :
    auxFilter P k κ D' * envInsert P k κ S isC =
      envInsert P k κ S isC * holeAuxOp P k κ S D'ᵀ := by
  ext ⟨⟨a', b'⟩, e'⟩ ⟨s, ⟨x, y⟩, r⟩
  simp only [Matrix.mul_apply, auxFilter, envInsert, holeAuxOp, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single a']
  · rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single e']
      · rw [Finset.sum_eq_single ⟨s, (b', y), r⟩]
        · simp only [true_and, dite_true, implies_true]
          split_ifs <;> ring
        · intro q' _ hq'
          rcases q' with ⟨s₁, ⟨x₁, y₁⟩, r₁⟩
          by_cases h1 : s₁ = s
          · subst h1
            by_cases h2 : y₁ = y ∧
                ∀ (s' : Fin P.L) (hs' : s' ≠ s₁.1), r₁ ⟨s', hs'⟩ = r ⟨s', hs'⟩
            · have hx1 : x₁ ≠ b' := fun heq => hq' (by
                subst heq; congr 1; congr 1
                · exact Prod.ext rfl h2.1
                · funext ⟨s', hs'⟩; exact h2.2 s' hs')
              simp [hx1.symm]
            · simp only [dite_true, if_neg h2, mul_zero]
          · simp [h1]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro e _ he; simp [he.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      exact Finset.sum_eq_zero fun e _ => by simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun e _ => by simp [ha.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Factorization of a colored forward sum** (`locations.tex` lines 218–224):
`∑_{s ∈ S, col s = true} T_{s, b} = (if b then 1 else auxSwap) * V_P * U * P_f * V_Cᴴ`. -/
theorem stepSumOn_eq_fwd (S : Finset (Fin P.L)) (col : Fin P.L → Bool) {c : Change}
    (hc : c.isFwd = true) :
    stepSumOn P k κ S col c =
      (if c.box then 1 else auxSwap P k κ) * envInsertP P k κ S * holeSwap P k κ S *
        holeColorProj P k κ S col true * (envInsertC P k κ S)ᴴ := by
  have hstar_inv_sqrt : star (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ =
      (2 ^ k : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  have hcore : ∀ (u v a l : TC.Dat k) (e' e : LowEnv P k κ),
      (envInsertP P k κ S * holeSwap P k κ S * holeColorProj P k κ S col true *
          (envInsertC P k κ S)ᴴ) ((u, v), e') ((a, l), e) =
        ∑ s ∈ S.filter (fun s => col s = true),
          if (∀ s' : Fin P.L, s' ≠ s → e' s' = e s') ∧
              e' s = some (slotLab P s (.tagP l u)) ∧
              e s = some (slotLab P s (.tagC v a)) then
            (2 ^ k : ℂ)⁻¹
          else 0 := by
    intro u v a l e' e
    rw [Matrix.mul_apply]
    have hL : ∀ q : EnvHoleIdx P k κ S,
        (envInsertP P k κ S * holeSwap P k κ S * holeColorProj P k κ S col true) ((u, v), e') q =
          if col q.1.1 = true ∧ v = q.2.1.2 ∧
              e' q.1.1 = some (slotLab P q.1.1 (.tagP q.2.1.1 u)) ∧
              ∀ (s' : Fin P.L) (hs' : s' ≠ q.1.1), e' s' = q.2.2 ⟨s', hs'⟩ then
            (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹
          else 0 := by
      intro ⟨s, ⟨x, y⟩, r⟩
      rw [holeColorProj, Matrix.mul_diagonal, Matrix.mul_apply]
      rw [Finset.sum_eq_single (⟨s, (y, x), r⟩ : EnvHoleIdx P k κ S)]
      · simp only [holeSwap, Matrix.of_apply, ↓reduceIte, mul_one, envInsertP, envInsert,
          tagMk_false]
        by_cases hcol : col s.1 = true <;> simp [hcol]
      · intro q' _ hq'
        simp [holeSwap, hq']
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hL, Matrix.conjTranspose_apply, envInsertC, envInsert, tagMk_true, Matrix.of_apply]
    calc ∑ q : EnvHoleIdx P k κ S,
            (if col q.1.1 = true ∧ v = q.2.1.2 ∧
                e' q.1.1 = some (slotLab P q.1.1 (.tagP q.2.1.1 u)) ∧
                ∀ (s' : Fin P.L) (hs' : s' ≠ q.1.1), e' s' = q.2.2 ⟨s', hs'⟩ then
              (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹
            else 0) *
            star (if l = q.2.1.1 ∧ e q.1.1 = some (slotLab P q.1.1 (.tagC q.2.1.2 a)) ∧
                ∀ (s' : Fin P.L) (hs' : s' ≠ q.1.1), e s' = q.2.2 ⟨s', hs'⟩ then
              (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹
            else 0)
        = ∑ s : S,
            if col s.1 = true ∧ (∀ s' : Fin P.L, s' ≠ s.1 → e' s' = e s') ∧
                e' s.1 = some (slotLab P s.1 (.tagP l u)) ∧
                e s.1 = some (slotLab P s.1 (.tagC v a)) then
              (2 ^ k : ℂ)⁻¹
            else 0 := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun s _ => ?_
          let r₀ : {s' : Fin P.L // s' ≠ s.1} → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ) :=
            fun p => e p.1
          rw [Finset.sum_eq_single ((l, v), r₀)]
          · by_cases hcond : col s.1 = true ∧ (∀ s' : Fin P.L, s' ≠ s.1 → e' s' = e s') ∧
                e' s.1 = some (slotLab P s.1 (.tagP l u)) ∧
                e s.1 = some (slotLab P s.1 (.tagC v a))
            · rw [if_pos ⟨hcond.1, rfl, hcond.2.2.1, hcond.2.1⟩,
                if_pos ⟨rfl, hcond.2.2.2, fun _ _ => rfl⟩, if_pos hcond, mul_comm, hstar_inv_sqrt]
            · rw [if_neg hcond]
              split_ifs with h1 h2
              · exfalso; exact hcond ⟨h1.1, h1.2.2.2, h1.2.2.1, h2.2.1⟩
              · simp
              · simp
              · simp
          · intro ⟨⟨x, y⟩, r⟩ _ hne
            split_ifs with h1 h2
            · exfalso; apply hne
              have hx : x = l := h2.1.symm
              have hy : y = v := h1.2.1.symm
              have hr : r = r₀ := funext fun ⟨s', hs'⟩ => (h2.2.2 s' hs').symm
              rw [hx, hy, hr]
            · simp
            · simp
            · simp
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ s ∈ S.filter (fun s => col s = true),
            if (∀ s' : Fin P.L, s' ≠ s → e' s' = e s') ∧
                e' s = some (slotLab P s (.tagP l u)) ∧
                e s = some (slotLab P s (.tagC v a)) then
              (2 ^ k : ℂ)⁻¹
            else 0 := by
          rw [Finset.sum_filter, ← Finset.sum_coe_sort S]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hcol : col s.1 = true <;> simp [hcol]
  ext ⟨⟨u, v⟩, e'⟩ ⟨⟨a, l⟩, e⟩
  rw [stepSumOn, hc, Matrix.sum_apply]
  cases c with
  | revA => simp [Change.isFwd] at hc
  | revB => simp [Change.isFwd] at hc
  | fwdB =>
    simp only [Change.box, ↓reduceIte, Matrix.one_mul, stepOp, stepOpFwdB, Matrix.of_apply]
    exact (hcore u v a l e' e).symm
  | fwdA =>
    simp only [Change.box, Bool.false_eq_true, ↓reduceIte, stepOp, stepOpFwdA, Matrix.of_apply]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply]
    rw [Finset.sum_eq_single (((v, u), e') : AuxEnv P k κ)]
    · simp only [auxSwap, Matrix.of_apply, ↓reduceIte, one_mul]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcore v u a l e' e]
    · intro p _ hp
      have hne : (((u, v), e') : AuxEnv P k κ) ≠ ((p.1.2, p.1.1), p.2) := by
        intro h; apply hp
        rcases p with ⟨⟨u', v'⟩, e''⟩
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
      simp [auxSwap, hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Factorization of a colored reverse sum** (`locations.tex` line 224): adjoint of the forward
factorization with `P_r = holeColorProj col false`. -/
theorem stepSumOn_eq_rev (S : Finset (Fin P.L)) (col : Fin P.L → Bool) {c : Change}
    (hc : c.isFwd = false) :
    stepSumOn P k κ S col c =
      envInsertC P k κ S * holeColorProj P k κ S col false * holeSwap P k κ S *
        (envInsertP P k κ S)ᴴ * (if c.box then 1 else auxSwap P k κ) := by
  have hd : c.dual.isFwd = true := by simp [hc]
  have h1 := congrArg Matrix.conjTranspose (stepSumOn_eq_fwd (k := k) (κ := κ) P S (fun s => !col s) hd)
  rw [stepSumOn_dual, Change.dual_dual] at h1
  have hcol : (fun s => !(!col s)) = col := by funext s; simp
  rw [hcol] at h1
  have hcolP : holeColorProj P k κ S (fun s => !col s) true =
      holeColorProj P k κ S col false := by
    ext q' q; by_cases h : q' = q <;> simp [holeColorProj, h]
  rw [hcolP] at h1
  have hW : ((if c.dual.box then (1 : CMatrix (AuxEnv P k κ)) else auxSwap P k κ))ᴴ =
      if c.box then 1 else auxSwap P k κ := by
    rw [Change.box_dual]
    cases c.box
    · simpa using auxSwap_isHermitian (k := k) (κ := κ) P
    · simp
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (holeColorProj_isHermitian (k := k) (κ := κ) P S col false).eq,
    (holeSwap_isHermitian (k := k) (κ := κ) P S).eq, hW,
    Matrix.mul_assoc] using h1

/-- **Plan `sum_changeOp_eq`** (`locations.tex` lines 208–224, lower-bound appendix outline §5.3):
uncolored forward change sum as `V_P * U * V_Cᴴ` (with `auxSwap` for box `A`). -/
theorem sum_changeOp_eq (S : Finset (Fin P.L)) {c : Change} (hc : c.isFwd = true) :
    ∑ s ∈ S, stepOp P k κ c s =
      (if c.box then 1 else auxSwap P k κ) * envInsertP P k κ S * holeSwap P k κ S *
        (envInsertC P k κ S)ᴴ := by
  have h := stepSumOn_eq_fwd (k := k) (κ := κ) P S (fun _ => true) hc
  rw [← hc] at h
  rw [stepSumOn_const] at h
  simpa only [hc, holeColorProj_const, Matrix.mul_one] using h

theorem coloredStepSum_eq_fwd (baseCfg : Fin P.L → SlotInsert k) (col : Fin P.L → Bool)
    {c : Change} (hc : c.isFwd = true) :
    coloredStepSum P k κ baseCfg col c =
      (if c.box then 1 else auxSwap P k κ) * envInsertP P k κ (openSlots P baseCfg c.box) *
        holeSwap P k κ (openSlots P baseCfg c.box) *
        holeColorProj P k κ (openSlots P baseCfg c.box) col true *
        (envInsertC P k κ (openSlots P baseCfg c.box))ᴴ :=
  stepSumOn_eq_fwd P (openSlots P baseCfg c.box) col hc

theorem coloredStepSum_eq_rev (baseCfg : Fin P.L → SlotInsert k) (col : Fin P.L → Bool)
    {c : Change} (hc : c.isFwd = false) :
    coloredStepSum P k κ baseCfg col c =
      envInsertC P k κ (openSlots P baseCfg c.box) *
        holeColorProj P k κ (openSlots P baseCfg c.box) col false *
        holeSwap P k κ (openSlots P baseCfg c.box) *
        (envInsertP P k κ (openSlots P baseCfg c.box))ᴴ *
        (if c.box then 1 else auxSwap P k κ) :=
  stepSumOn_eq_rev P (openSlots P baseCfg c.box) col hc

/-- **Fixed-error middle-factor identity (`[X2]`, `locations.tex` lines 263–266):** in a reverse
change followed by a forward change on the same box `b`, the intervening filter `auxFilter D'`
passes through `V_C` as a spectator and complementary colors kill the identity term in `V_Cᴴ V_C`,
leaving `P_f (V_Cᴴ V_C - 1) P_r * holeAuxOp D'ᵀ`. -/
theorem coloredStepSum_rev_fwd_eq (baseCfg : Fin P.L → SlotInsert k) (col : Fin P.L → Bool)
    (b : Bool) (D' : CMatrix (TC.Dat k)) :
    coloredStepSum P k κ baseCfg col (if b then .fwdB else .fwdA) *
        auxFilter P k κ D' *
        coloredStepSum P k κ baseCfg col (if b then .revB else .revA) =
      (if b then 1 else auxSwap P k κ) *
        envInsertP P k κ (openSlots P baseCfg b) *
        holeSwap P k κ (openSlots P baseCfg b) *
        (holeColorProj P k κ (openSlots P baseCfg b) col true *
          ((envInsertC P k κ (openSlots P baseCfg b))ᴴ *
            envInsertC P k κ (openSlots P baseCfg b) - 1) *
          holeColorProj P k κ (openSlots P baseCfg b) col false *
          holeAuxOp P k κ (openSlots P baseCfg b) D'ᵀ) *
        holeSwap P k κ (openSlots P baseCfg b) *
        (envInsertP P k κ (openSlots P baseCfg b))ᴴ *
        (if b then 1 else auxSwap P k κ) := by
  have hf_fwd : (if b then Change.fwdB else .fwdA).isFwd = true := by cases b <;> rfl
  have hr_rev : (if b then Change.revB else .revA).isFwd = false := by cases b <;> rfl
  have hf_box : (if b then Change.fwdB else .fwdA).box = b := by cases b <;> rfl
  have hr_box : (if b then Change.revB else .revA).box = b := by cases b <;> rfl
  rw [coloredStepSum_eq_fwd P baseCfg col hf_fwd,
    coloredStepSum_eq_rev P baseCfg col hr_rev, hf_box, hr_box]
  set S := openSlots P baseCfg b
  set Pf := holeColorProj P k κ S col true
  set Pr := holeColorProj P k κ S col false
  set VC := envInsertC P k κ S
  set Dhole := holeAuxOp P k κ S D'ᵀ
  have hmid : Pf * VCᴴ * auxFilter P k κ D' * VC * Pr =
      Pf * (VCᴴ * VC - 1) * Pr * Dhole := by
    have hcomm : Dhole * Pr = Pr * Dhole :=
      holeAuxOp_commute_holeColorProj (k := k) (κ := κ) P S col false D'ᵀ
    have hkill : Pf * Pr = 0 := holeColorProj_mul_compl (k := k) (κ := κ) P S col true
    calc Pf * VCᴴ * auxFilter P k κ D' * VC * Pr
        = Pf * VCᴴ * (auxFilter P k κ D' * VC) * Pr := by simp only [Matrix.mul_assoc]
      _ = Pf * VCᴴ * (VC * Dhole) * Pr := by rw [auxFilter_mul_envInsert]
      _ = Pf * (VCᴴ * VC) * (Dhole * Pr) := by simp only [Matrix.mul_assoc]
      _ = Pf * (VCᴴ * VC) * Pr * Dhole := by rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = Pf * (VCᴴ * VC - 1) * Pr * Dhole := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hkill, sub_zero]
  calc (if b then 1 else auxSwap P k κ) * envInsertP P k κ S * holeSwap P k κ S * Pf * VCᴴ *
          auxFilter P k κ D' *
          (VC * Pr * holeSwap P k κ S * (envInsertP P k κ S)ᴴ * (if b then 1 else auxSwap P k κ))
      = (if b then 1 else auxSwap P k κ) * envInsertP P k κ S * holeSwap P k κ S *
          (Pf * VCᴴ * auxFilter P k κ D' * VC * Pr) *
          holeSwap P k κ S * (envInsertP P k κ S)ᴴ * (if b then 1 else auxSwap P k κ) := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [hmid]

end Insertions

/-! ### Fresh-list site families and sector-mapping lemmas (`[L6b]`) -/

section FreshSites

theorem tagCOutLens_indep_tagPOutLens {k : ℕ} {κ : Type} :
    (tagCOutLens : TC.Lens (LC.Lab1 k κ) (TC.Dat k)).Indep tagPOutLens where
  get_left_set_right l w := by cases l <;> rfl
  get_right_set_left l w := by cases l <;> rfl
  set_comm l w w' := by cases l <;> rfl

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [DecidableEq κ]

variable (k κ) in
/-- Pure-environment site family for the fresh `C`-halves (`isC = true`) or fresh `P`-halves
(`isC = false`) at every protocol slot (`LAppTestsLowA.slotTagLens`). -/
def envFreshSites (isC : Bool) : SiteFamily (LowEnv P k κ) (Fin P.L) (TC.Dat k) where
  lens s := TC.Lens.pi s (slotTagLens P (if isC then tagCOutLens else tagPOutLens) s).option
  lawful s := by
    refine (slotTagLens_lawful P ?_ s).option.pi s
    cases isC
    · exact tagPOutLens_lawful
    · exact tagCOutLens_lawful
  indep _ _ h := TC.Lens.indep_pi_of_ne h _ _

variable (k κ) in
/-- `AuxEnv` site family for the fresh `C`-halves (`isC = true`) or `P`-halves (`isC = false`):
the auxiliary register `Aux k` is a spectator. -/
def auxFreshSites (isC : Bool) : SiteFamily (AuxEnv P k κ) (Fin P.L) (TC.Dat k) where
  lens s := ((envFreshSites P k κ isC).lens s).snd
  lawful s := ((envFreshSites P k κ isC).lawful s).snd
  indep i j h := ((envFreshSites P k κ isC).indep i j h).snd

variable (k κ) in
/-- Site lens at slot `s'` on `EnvHoleIdx P k κ S` (absent at the hole `q.1`, otherwise the fresh
`isC`-half of slot `s'` in `q.2.2`). -/
def holeFreshLens (S : Finset (Fin P.L)) (isC : Bool) (s' : Fin P.L) :
    TC.Lens (EnvHoleIdx P k κ S) (TC.Dat k) where
  get q :=
    if h : s' = q.1.1 then none
    else (slotTagLens P (if isC then tagCOutLens else tagPOutLens) s').option.get (q.2.2 ⟨s', h⟩)
  set q v :=
    if h : s' = q.1.1 then q
    else ⟨q.1, q.2.1, Function.update q.2.2 ⟨s', h⟩
      ((slotTagLens P (if isC then tagCOutLens else tagPOutLens) s').option.set (q.2.2 ⟨s', h⟩) v)⟩

omit [DecidableEq κ] in
theorem holeFreshLens_lawful (S : Finset (Fin P.L)) (isC : Bool) (s' : Fin P.L) :
    (holeFreshLens P k κ S isC s').Lawful := by
  have hl : (slotTagLens (k := k) (κ := κ) P (if isC then tagCOutLens else tagPOutLens) s').option.Lawful := by
    refine (slotTagLens_lawful P ?_ s').option
    cases isC
    · exact tagPOutLens_lawful
    · exact tagCOutLens_lawful
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨s, xy, rest⟩ v
    by_cases h : s' = s.1
    · simp [holeFreshLens, h]
    · simp [holeFreshLens, h, hl.get_set]
  · intro ⟨s, xy, rest⟩ v v'
    by_cases h : s' = s.1
    · simp [holeFreshLens, h]
    · simp [holeFreshLens, h, hl.set_set]
  · intro ⟨s, xy, rest⟩ v hg
    by_cases h : s' = s.1
    · simp [holeFreshLens, h] at hg
    · simp only [holeFreshLens, h, dite_false] at hg ⊢
      ext1
      · rfl
      · simp only [heq_eq_eq, Prod.mk.injEq, true_and]
        rw [hl.set_get _ _ hg, Function.update_eq_self]
  · intro ⟨s, xy, rest⟩ v hg
    by_cases h : s' = s.1
    · simp [holeFreshLens, h]
    · simp only [holeFreshLens, h, dite_false] at hg ⊢
      ext1
      · rfl
      · simp only [heq_eq_eq, Prod.mk.injEq, true_and]
        rw [hl.set_of_get_eq_none _ _ hg, Function.update_eq_self]

omit [DecidableEq κ] in
theorem holeFreshLens_indep (S : Finset (Fin P.L)) (isC : Bool) {s₁ s₂ : Fin P.L} (h : s₁ ≠ s₂) :
    (holeFreshLens P k κ S isC s₁).Indep (holeFreshLens P k κ S isC s₂) where
  get_left_set_right := fun ⟨s, xy, rest⟩ w => by
    by_cases h2 : s₂ = s.1
    · simp [holeFreshLens, h2]
    · by_cases h1 : s₁ = s.1
      · simp [holeFreshLens, h1, h2]
      · simp [holeFreshLens, h1, h2, h]
  get_right_set_left := fun ⟨s, xy, rest⟩ v => by
    by_cases h1 : s₁ = s.1
    · simp [holeFreshLens, h1]
    · by_cases h2 : s₂ = s.1
      · simp [holeFreshLens, h1, h2]
      · simp [holeFreshLens, h1, h2, Ne.symm h]
  set_comm := fun ⟨s, xy, rest⟩ v w => by
    by_cases h1 : s₁ = s.1
    · by_cases h2 : s₂ = s.1
      · simp [holeFreshLens, h1, h2]
      · simp [holeFreshLens, h1, h2]
    · by_cases h2 : s₂ = s.1
      · simp [holeFreshLens, h1, h2]
      · have hne : (⟨s₁, h1⟩ : {s' : Fin P.L // s' ≠ s.1}) ≠ ⟨s₂, h2⟩ :=
          fun heq => h (congrArg Subtype.val heq)
        simp only [holeFreshLens, h1, h2, dite_false, Function.update_of_ne hne,
          Function.update_of_ne hne.symm]
        rw [Function.update_comm hne.symm]

variable (k κ) in
/-- One-hole site family on `EnvHoleIdx P k κ S` for the fresh `C`-halves (`isC = true`) or
`P`-halves (`isC = false`): site `q.1` (the hole) is absent. -/
def holeFreshSites (S : Finset (Fin P.L)) (isC : Bool) :
    SiteFamily (EnvHoleIdx P k κ S) (Fin P.L) (TC.Dat k) where
  lens := holeFreshLens P k κ S isC
  lawful := holeFreshLens_lawful P S isC
  indep _ _ h := holeFreshLens_indep P S isC h

variable [Fintype κ]

namespace LAppChangeOpsAux

theorem nullProj_eq_of_isHermitian_idem {α : Type*} [Fintype α] [DecidableEq α]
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

theorem nullProj_one_kron {α β : Type*} [Fintype α] [DecidableEq α]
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
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'; simp [ha'.symm]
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

theorem nullProj_mul_eq_of_mul_eq {α β : Type*} [Fintype α] [DecidableEq α]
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

private theorem sectorProj_commute_of_indep {Ω ι₁ ι₂ V₁ V₂ : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq ι₁] [DecidableEq ι₂] [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (F : SiteFamily Ω ι₁ V₁) (G : SiteFamily Ω ι₂ V₂)
    (hFG : ∀ i j, (F.lens i).Indep (G.lens j))
    (t₁ t₂ : Bool) (a₁ a₂ : ℕ) (T₁ : Finset ι₁) (T₂ : Finset ι₂) :
    Commute (F.sectorProj t₁ a₁ T₁) (G.sectorProj t₂ a₂ T₂) := by
  have hN : Commute (F.Nsym t₁ (a₁ + 1) T₁) (G.Nsym t₂ (a₂ + 1) T₂) := by
    rw [F.Nsym_def t₁ (a₁ + 1) T₁]
    refine Commute.sum_left _ _ _ fun S _ => ?_
    rw [SiteFamily.symProjAt]
    refine G.commute_op_Nsym (F.lensOn_lawful S) (fun j _ => ?_) (SiteFamily.symMat t₁) t₂ (a₂ + 1)
    exact (F.lensOn_indep_of fun i _ => hFG i j).symm
  exact nullProj_commute_nullProj hN

private theorem sectorProj_commute_of_bij_fieldMap {Ω ι V : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq ι] [Fintype V] [DecidableEq V]
    (F : SiteFamily Ω ι V) (π : Ω ≃ Ω) (hF : F.IsFieldMap F id π)
    (t : Bool) (a : ℕ) (T : Finset ι) :
    Commute ((1 : Matrix Ω Ω ℂ).submatrix id π) (F.sectorProj t a T) := by
  have hN : Commute (F.Nsym t (a + 1) T) ((1 : Matrix Ω Ω ℂ).submatrix id π) := by
    rw [F.Nsym_def]
    exact Commute.sum_left _ _ _ fun S _ => hF.symProjAt_mul Function.injective_id π.injective t S
  exact (nullProj_commute hN).symm

theorem isFieldMap_snd {α Ω ι V : Type*} (F : SiteFamily Ω ι V) :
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

private abbrev freshLens {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} (isC : Bool) (s : Fin P.L) : TC.Lens (LC.Lab1 k κ ⊕ LC.Lab1 k κ) (TC.Dat k) :=
  slotTagLens P (if isC then tagCOutLens else tagPOutLens) s

private theorem freshLens_option_indep_other {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} (s : Fin P.L) :
    (freshLens P (k := k) (κ := κ) true s).option.Indep
      (freshLens P (k := k) (κ := κ) false s).option := by
  have h1 : (freshLens P (k := k) (κ := κ) true s).Indep
      (freshLens P (k := k) (κ := κ) false s) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x w
      cases hs : P.pattern s <;> cases x with
      | inl l => simp [freshLens, slotTagLens, hs, TC.Lens.sum, TC.Lens.empty,
          tagCOutLens_indep_tagPOutLens.get_left_set_right]
      | inr l => simp [freshLens, slotTagLens, hs, TC.Lens.sum, TC.Lens.empty,
          tagCOutLens_indep_tagPOutLens.get_left_set_right]
    · intro x v
      cases hs : P.pattern s <;> cases x with
      | inl l => simp [freshLens, slotTagLens, hs, TC.Lens.sum, TC.Lens.empty,
          tagCOutLens_indep_tagPOutLens.get_right_set_left]
      | inr l => simp [freshLens, slotTagLens, hs, TC.Lens.sum, TC.Lens.empty,
          tagCOutLens_indep_tagPOutLens.get_right_set_left]
    · intro x v w
      cases hs : P.pattern s <;> cases x with
      | inl l => simp [freshLens, slotTagLens, hs, TC.Lens.sum, TC.Lens.empty,
          tagCOutLens_indep_tagPOutLens.set_comm]
      | inr l => simp [freshLens, slotTagLens, hs, TC.Lens.sum, TC.Lens.empty,
          tagCOutLens_indep_tagPOutLens.set_comm]
  exact h1.option

private theorem freshLens_get_tagMk {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type}
    (isC : Bool) (s : Fin P.L) (inp out : TC.Dat k) :
    (freshLens P isC s).option.get (some (slotLab P s (tagMk (κ := κ) isC inp out))) = some out := by
  cases hs : P.pattern s <;> cases isC <;>
    simp [freshLens, slotTagLens, hs, slotLab, tagMk, TC.Lens.option, TC.Lens.sum,
      tagCOutLens, tagPOutLens]

private theorem freshLens_set_tagMk {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type}
    (isC : Bool) (s : Fin P.L) (inp out out' : TC.Dat k) :
    (freshLens P isC s).option.set (some (slotLab P s (tagMk (κ := κ) isC inp out))) out' =
      some (slotLab P s (tagMk isC inp out')) := by
  cases hs : P.pattern s <;> cases isC <;>
    simp [freshLens, slotTagLens, hs, slotLab, tagMk, TC.Lens.option, TC.Lens.sum,
      tagCOutLens, tagPOutLens]

private theorem freshLens_get_other_tagMk {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type}
    (isC : Bool) (s : Fin P.L) (inp out : TC.Dat k) :
    (freshLens P (!isC) s).option.get (some (slotLab P s (tagMk (κ := κ) isC inp out))) = none := by
  cases hs : P.pattern s <;> cases isC <;>
    simp [freshLens, slotTagLens, hs, slotLab, tagMk, TC.Lens.option, TC.Lens.sum,
      tagCOutLens, tagPOutLens]

private theorem tagMk_eq_of_freshLens_get_eq_some {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type}
    (isC : Bool) (s : Fin P.L) {o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)} {v : TC.Dat k}
    (h : (freshLens P isC s).option.get o = some v) :
    ∃ inp : TC.Dat k, o = some (slotLab P s (tagMk isC inp v)) := by
  cases o with
  | none => cases h
  | some x =>
    cases x with
    | inl l =>
      cases hs : P.pattern s <;> cases isC <;> cases l <;>
        simp [freshLens, slotTagLens, hs, TC.Lens.option, TC.Lens.sum, TC.Lens.empty,
          tagCOutLens, tagPOutLens, slotLab, tagMk] at h ⊢ <;>
        exact h
    | inr l =>
      cases hs : P.pattern s <;> cases isC <;> cases l <;>
        simp [freshLens, slotTagLens, hs, TC.Lens.option, TC.Lens.sum, TC.Lens.empty,
          tagCOutLens, tagPOutLens, slotLab, tagMk] at h ⊢ <;>
        exact h

private theorem isSome_freshLens_iff {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type}
    (isC : Bool) (s : Fin P.L) (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) :
    ((freshLens P isC s).option.get o).isSome = true ↔
      ∃ inp out : TC.Dat k, o = some (slotLab P s (tagMk isC inp out)) := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨inp, ho⟩ := tagMk_eq_of_freshLens_get_eq_some P isC s hv
    exact ⟨inp, v, ho⟩
  · rintro ⟨inp, out, rfl⟩
    simp [freshLens_get_tagMk]

private theorem holeFreshLens_get_fst {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC : Bool) (s' : Fin P.L) (q : EnvHoleIdx P k κ S) (v : TC.Dat k) :
    ((holeFreshLens P k κ S isC s').set q v).1 = q.1 := by
  simp only [holeFreshLens]; split_ifs <;> rfl

private theorem holeFreshSites_lensOn_fst {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC : Bool) (T : Finset (Fin P.L))
    (q : EnvHoleIdx P k κ S) (g : T → TC.Dat k) :
    (((holeFreshSites P k κ S isC).lensOn T).set q g).1 = q.1 := by
  have hwrite : ∀ (l : List T) (q' : EnvHoleIdx P k κ S),
      (l.foldr (fun (i : T) x => (holeFreshLens P k κ S isC i.1).set x (g i)) q').1 = q'.1 := by
    intro l q'
    induction l with
    | nil => rfl
    | cons i tl ih => simp only [List.foldr_cons, holeFreshLens_get_fst, ih]
  simp only [SiteFamily.lensOn, SiteFamily.writeOn, holeFreshSites]
  split_ifs
  · exact hwrite T.attach.toList q
  · rfl

private def holeAuxLens {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (S : Finset (Fin P.L)) : TC.Lens (EnvHoleIdx P k κ S) (TC.Dat k) where
  get q := some q.2.1.1
  set q v := ⟨q.1, (v, q.2.1.2), q.2.2⟩

private theorem holeAuxLens_lawful {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (S : Finset (Fin P.L)) : (holeAuxLens P (k := k) (κ := κ) S).Lawful :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩

private theorem holeAuxLens_indep {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC : Bool) (s' : Fin P.L) :
    ((holeFreshSites P k κ S isC).lens s').Indep (holeAuxLens P (k := k) (κ := κ) S) where
  get_left_set_right := fun ⟨s, ⟨x, y⟩, r⟩ w => by
    by_cases h : s' = s.1 <;> simp [holeFreshSites, holeFreshLens, holeAuxLens, h]
  get_right_set_left := fun ⟨s, ⟨x, y⟩, r⟩ v => by
    by_cases h : s' = s.1 <;> simp [holeFreshSites, holeFreshLens, holeAuxLens, h]
  set_comm := fun ⟨s, ⟨x, y⟩, r⟩ v w => by
    by_cases h : s' = s.1 <;> simp [holeFreshSites, holeFreshLens, holeAuxLens, h]

private theorem holeAuxLens_op_eq {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (S : Finset (Fin P.L)) (M : CMatrix (TC.Dat k)) :
    (holeAuxLens P (k := k) (κ := κ) S).op M = holeAuxOp P k κ S M := by
  ext ⟨s', ⟨x', y'⟩, r'⟩ ⟨s, ⟨x, y⟩, r⟩
  rw [TC.Lens.op_apply, holeAuxOp, Matrix.of_apply]
  cases hl : (holeAuxLens P (k := k) (κ := κ) S).link ⟨s', (x', y'), r'⟩ ⟨s, (x, y), r⟩ with
  | none =>
    simp only [Option.elim_none]
    symm
    split_ifs with h1 h2
    · exfalso
      subst h1
      have hset : (holeAuxLens P (k := k) (κ := κ) S).set ⟨s', (x', y'), r'⟩ x =
          ⟨s', (x, y), r⟩ := by
        simp only [holeAuxLens]
        have hr : r' = r := funext fun ⟨t, ht⟩ => by simpa using h2.2 t ht
        cases hr; cases h2.1; rfl
      have hsome := (TC.Lens.link_eq_some_iff (holeAuxLens_lawful P S)).mpr ⟨rfl, hset⟩
      rw [hl] at hsome; cases hsome
    · rfl
    · rfl
  | some p =>
    obtain ⟨v', v⟩ := p
    obtain ⟨hg, hs⟩ := (TC.Lens.link_eq_some_iff (holeAuxLens_lawful P S)).mp hl
    have hv' : v' = x' := Option.some.inj hg.symm
    subst hv'
    change (⟨s', (v, y'), r'⟩ : EnvHoleIdx P k κ S) = ⟨s, (x, y), r⟩ at hs
    cases hs
    simp

/-- Spectator type for the completed-tag-subset block decomposition of `envInsert`. -/
private abbrev BlockSpec {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (k : ℕ) (κ : Type) (S : Finset (Fin P.L)) (isC : Bool) (U : Finset (Fin P.L)) : Type :=
  TC.Dat k ×
  (↥U → TC.Dat k) ×
  ((s : {s : Fin P.L // s ∈ S ∧ s ∉ U}) →
    {o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ) // (freshLens P isC s.1).option.get o = none}) ×
  ({s : Fin P.L // s ∉ S} → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ))

private instance instDecidableEqBlockSpec {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (k : ℕ) (κ : Type) [DecidableEq κ] (S : Finset (Fin P.L)) (isC : Bool)
    (U : Finset (Fin P.L)) : DecidableEq (BlockSpec P k κ S isC U) :=
  letI : DecidableEq (Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) := inferInstance
  letI : DecidableEq (↥U → TC.Dat k) := Fintype.decidablePiFintype
  letI : DecidableEq ((s : {s : Fin P.L // s ∈ S ∧ s ∉ U}) →
      {o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ) // (freshLens P isC s.1).option.get o = none}) :=
    Fintype.decidablePiFintype
  letI : DecidableEq ({s : Fin P.L // s ∉ S} → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) :=
    Fintype.decidablePiFintype
  inferInstance

private def phiFull {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} [DecidableEq κ] (S : Finset (Fin P.L)) (isC : Bool) (U : Finset (Fin P.L)) :
    FullIdx ↥U (TC.Dat k) × BlockSpec P k κ S isC U → AuxEnv P k κ :=
  fun ((a, out), (x, inp, nonTag, outS)) =>
    ((a, x), fun s =>
      if hU : s ∈ U then some (slotLab P s (tagMk isC (inp ⟨s, hU⟩) (out ⟨s, hU⟩)))
      else if hS : s ∈ S then (nonTag ⟨s, hS, hU⟩).1
      else outS ⟨s, hS⟩)

private def phiHole {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} [DecidableEq κ] (S : Finset (Fin P.L)) (isC : Bool)
    (U : Finset (Fin P.L)) (hUS : U ⊆ S) :
    HoleIdx ↥U (TC.Dat k) × BlockSpec P k κ S isC U → EnvHoleIdx P k κ S :=
  fun (⟨s, out⟩, (x, inp, nonTag, outS)) =>
    ⟨⟨s.1, hUS s.2⟩, (x, inp s), fun s' =>
      if hU : s'.1 ∈ U then
        some (slotLab P s'.1 (tagMk isC (inp ⟨s'.1, hU⟩)
          (out ⟨⟨s'.1, hU⟩, fun heq => s'.2 (congrArg Subtype.val heq)⟩)))
      else if hS : s'.1 ∈ S then (nonTag ⟨s'.1, hS, hU⟩).1
      else outS ⟨s'.1, hS⟩⟩

private theorem phiFull_tag_mem_iff {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    {S U : Finset (Fin P.L)} (isC : Bool)
    (z : FullIdx ↥U (TC.Dat k) × BlockSpec P k κ S isC U) {s : Fin P.L} (hsS : s ∈ S) :
    ((freshLens P isC s).option.get ((phiFull (k := k) P S isC U z).2 s)).isSome = true ↔ s ∈ U := by
  rcases z with ⟨⟨a, out⟩, ⟨x, inp, nonTag, outS⟩⟩
  simp only [phiFull]
  by_cases hU : s ∈ U
  · simp [hU, freshLens_get_tagMk]
  · simp [hU, hsS, (nonTag ⟨s, hsS, hU⟩).2]

private theorem phiFull_eq_iff {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    {S U₁ U₂ : Finset (Fin P.L)} (hU₁ : U₁ ⊆ S) (hU₂ : U₂ ⊆ S) (isC : Bool)
    {z₁ : FullIdx ↥U₁ (TC.Dat k) × BlockSpec P k κ S isC U₁}
    {z₂ : FullIdx ↥U₂ (TC.Dat k) × BlockSpec P k κ S isC U₂} :
    phiFull (k := k) P S isC U₁ z₁ = phiFull (k := k) P S isC U₂ z₂ ↔
      ∃ h : U₁ = U₂, h ▸ z₁ = z₂ := by
  constructor
  · intro heq
    have hU : U₁ = U₂ := by
      ext s
      constructor
      · intro hs1
        have h := phiFull_tag_mem_iff P isC z₂ (hU₁ hs1)
        rw [← heq] at h
        exact h.mp ((phiFull_tag_mem_iff P isC z₁ (hU₁ hs1)).mpr hs1)
      · intro hs2
        have h := phiFull_tag_mem_iff P isC z₁ (hU₂ hs2)
        rw [heq] at h
        exact h.mp ((phiFull_tag_mem_iff P isC z₂ (hU₂ hs2)).mpr hs2)
    subst hU
    refine ⟨rfl, ?_⟩
    rcases z₁ with ⟨⟨a₁, out₁⟩, ⟨x₁, inp₁, nonTag₁, outS₁⟩⟩
    rcases z₂ with ⟨⟨a₂, out₂⟩, ⟨x₂, inp₂, nonTag₂, outS₂⟩⟩
    simp only [phiFull, Prod.mk.injEq] at heq
    rcases heq with ⟨⟨rfl, rfl⟩, he⟩
    have hio : ∀ s : ↥U₁, inp₁ s = inp₂ s ∧ out₁ s = out₂ s := fun ⟨s, hs⟩ => by
      have hs' := congrFun he s
      simp only [hs, dite_true, Option.some.injEq] at hs'
      have hl := slotLab_injective P s hs'
      cases isC <;> simp [tagMk] at hl <;> exact hl
    have hnt : nonTag₁ = nonTag₂ := funext fun ⟨s, hS, hU⟩ => by
      apply Subtype.ext
      have hs' := congrFun he s
      simpa [hU, hS] using hs'
    have hos : outS₁ = outS₂ := funext fun ⟨s, hS⟩ => by
      have hU : s ∉ U₁ := fun hu => hS (hU₁ hu)
      have hs' := congrFun he s
      simpa [hU, hS] using hs'
    have hinp : inp₁ = inp₂ := funext fun s => (hio s).1
    have hout : out₁ = out₂ := funext fun s => (hio s).2
    subst hinp; subst hout; subst hnt; subst hos
    rfl
  · rintro ⟨rfl, rfl⟩; rfl

private theorem phiHole_tag_mem_iff {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    {S U : Finset (Fin P.L)} (hUS : U ⊆ S) (isC : Bool)
    (z : HoleIdx ↥U (TC.Dat k) × BlockSpec P k κ S isC U) {s : Fin P.L} (hsS : s ∈ S) :
    (s = (phiHole (k := k) P S isC U hUS z).1.1 ∨
      ∃ hne : s ≠ (phiHole (k := k) P S isC U hUS z).1.1,
        ((freshLens P isC s).option.get ((phiHole (k := k) P S isC U hUS z).2.2 ⟨s, hne⟩)).isSome = true) ↔
      s ∈ U := by
  rcases z with ⟨⟨s₀, out⟩, ⟨x, inp, nonTag, outS⟩⟩
  simp only [phiHole]
  by_cases hss : s = s₀.1
  · subst hss; exact ⟨fun _ => s₀.2, fun _ => Or.inl rfl⟩
  · by_cases hU : s ∈ U
    · exact ⟨fun _ => hU, fun _ => Or.inr ⟨hss, by simp [hU, freshLens_get_tagMk]⟩⟩
    · simp [hss, hU, hsS, (nonTag ⟨s, hsS, hU⟩).2]

private theorem phiHole_eq_iff {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    {S U₁ U₂ : Finset (Fin P.L)} (hU₁ : U₁ ⊆ S) (hU₂ : U₂ ⊆ S) (isC : Bool)
    {z₁ : HoleIdx ↥U₁ (TC.Dat k) × BlockSpec P k κ S isC U₁}
    {z₂ : HoleIdx ↥U₂ (TC.Dat k) × BlockSpec P k κ S isC U₂} :
    phiHole (k := k) P S isC U₁ hU₁ z₁ = phiHole (k := k) P S isC U₂ hU₂ z₂ ↔
      ∃ h : U₁ = U₂, h ▸ z₁ = z₂ := by
  constructor
  · intro heq
    have hU : U₁ = U₂ := by
      ext s
      constructor
      · intro hs1
        have h := phiHole_tag_mem_iff P hU₂ isC z₂ (hU₁ hs1)
        rw [← heq] at h
        exact h.mp ((phiHole_tag_mem_iff P hU₁ isC z₁ (hU₁ hs1)).mpr hs1)
      · intro hs2
        have h := phiHole_tag_mem_iff P hU₁ isC z₁ (hU₂ hs2)
        rw [heq] at h
        exact h.mp ((phiHole_tag_mem_iff P hU₂ isC z₂ (hU₂ hs2)).mpr hs2)
    subst hU
    refine ⟨rfl, ?_⟩
    rcases z₁ with ⟨⟨s₁, out₁⟩, ⟨x₁, inp₁, nonTag₁, outS₁⟩⟩
    rcases z₂ with ⟨⟨s₂, out₂⟩, ⟨x₂, inp₂, nonTag₂, outS₂⟩⟩
    simp only [phiHole] at heq
    have hsval : s₁.1 = s₂.1 := congrArg (fun q => q.1.1) heq
    have hs : s₁ = s₂ := Subtype.ext hsval
    subst hs
    have h2 : ((x₁, inp₁ s₁), fun s' : {s' : Fin P.L // s' ≠ s₁.1} =>
        if hU : s'.1 ∈ U₁ then
          some (slotLab P s'.1 (tagMk isC (inp₁ ⟨s'.1, hU⟩)
            (out₁ ⟨⟨s'.1, hU⟩, fun h => s'.2 (congrArg Subtype.val h)⟩)))
        else if hS : s'.1 ∈ S then (nonTag₁ ⟨s'.1, hS, hU⟩).1
        else outS₁ ⟨s'.1, hS⟩) =
      ((x₂, inp₂ s₁), fun s' : {s' : Fin P.L // s' ≠ s₁.1} =>
        if hU : s'.1 ∈ U₁ then
          some (slotLab P s'.1 (tagMk isC (inp₂ ⟨s'.1, hU⟩)
            (out₂ ⟨⟨s'.1, hU⟩, fun h => s'.2 (congrArg Subtype.val h)⟩)))
        else if hS : s'.1 ∈ S then (nonTag₂ ⟨s'.1, hS, hU⟩).1
        else outS₂ ⟨s'.1, hS⟩) := eq_of_heq (Sigma.mk.inj heq).2
    rcases Prod.mk.inj (congrArg Prod.fst h2) with ⟨rfl, hinp_s⟩
    have hr : ∀ (s' : Fin P.L) (hs' : s' ≠ s₁.1),
        (if hU : s' ∈ U₁ then
          some (slotLab P s' (tagMk isC (inp₁ ⟨s', hU⟩)
            (out₁ ⟨⟨s', hU⟩, fun h => hs' (congrArg Subtype.val h)⟩)))
        else if hS : s' ∈ S then (nonTag₁ ⟨s', hS, hU⟩).1
        else outS₁ ⟨s', hS⟩) =
        (if hU : s' ∈ U₁ then
          some (slotLab P s' (tagMk isC (inp₂ ⟨s', hU⟩)
            (out₂ ⟨⟨s', hU⟩, fun h => hs' (congrArg Subtype.val h)⟩)))
        else if hS : s' ∈ S then (nonTag₂ ⟨s', hS, hU⟩).1
        else outS₂ ⟨s', hS⟩) := fun s' hs' => congrFun (congrArg Prod.snd h2) ⟨s', hs'⟩
    have hinp : inp₁ = inp₂ := funext fun ⟨s', hU⟩ => by
      by_cases hss : s' = s₁.1
      · subst hss; exact hinp_s
      · have hs' := hr s' hss
        simp only [hU, dite_true, Option.some.injEq] at hs'
        have hl := slotLab_injective P s' hs'
        cases isC <;> simp [tagMk] at hl <;> exact hl.1
    have hout : out₁ = out₂ := funext fun ⟨⟨s', hU⟩, hne⟩ => by
      have hss : s' ≠ s₁.1 := fun h => hne (Subtype.ext h)
      have hs' := hr s' hss
      simp only [hU, dite_true, Option.some.injEq] at hs'
      have hl := slotLab_injective P s' hs'
      cases isC <;> simp [tagMk] at hl <;> exact hl.2
    have hnt : nonTag₁ = nonTag₂ := funext fun ⟨s', hS, hU⟩ => by
      apply Subtype.ext
      have hss : s' ≠ s₁.1 := fun h => hU (h ▸ s₁.2)
      have hs' := hr s' hss
      simpa [hU, hS] using hs'
    have hos : outS₁ = outS₂ := funext fun ⟨s', hS⟩ => by
      have hU : s' ∉ U₁ := fun hu => hS (hU₁ hu)
      have hss : s' ≠ s₁.1 := fun h => hS (h ▸ hU₁ s₁.2)
      have hs' := hr s' hss
      simpa [hU, hS] using hs'
    subst hinp; subst hout; subst hnt; subst hos
    rfl
  · rintro ⟨rfl, rfl⟩; rfl

private theorem phiHole_surj {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC : Bool) (q : EnvHoleIdx P k κ S) :
    ∃ (U : Finset (Fin P.L)) (hUS : U ⊆ S)
      (z : HoleIdx ↥U (TC.Dat k) × BlockSpec P k κ S isC U),
      phiHole (k := k) P S isC U hUS z = q := by
  rcases q with ⟨⟨s₀, hs₀⟩, ⟨x, y⟩, r⟩
  let U : Finset (Fin P.L) := insert s₀ (S.filter fun s' =>
    if h : s' = s₀ then false else ((freshLens P isC s').option.get (r ⟨s', h⟩)).isSome)
  have hUS : U ⊆ S := by
    intro s' hs'
    rcases Finset.mem_insert.mp hs' with rfl | h
    · exact hs₀
    · exact (Finset.mem_filter.mp h).1
  have hs₀U : s₀ ∈ U := Finset.mem_insert_self _ _
  have hget_io : ∀ (s' : ↥U) (hne : s'.1 ≠ s₀),
      ∃ inp out : TC.Dat k, r ⟨s'.1, hne⟩ = some (slotLab P s'.1 (tagMk isC inp out)) := by
    intro ⟨s', hs'⟩ hne
    have hf := (Finset.mem_insert.mp hs').resolve_left hne
    have hsome := (Finset.mem_filter.mp hf).2
    simp only [hne, dite_false] at hsome
    exact (isSome_freshLens_iff P isC s' _).mp hsome
  let inp : ↥U → TC.Dat k := fun s' =>
    if h : s'.1 = s₀ then y else (hget_io s' h).choose
  let out : {s' : ↥U // s' ≠ ⟨s₀, hs₀U⟩} → TC.Dat k := fun ⟨s', hne⟩ =>
    (hget_io s' fun h => hne (Subtype.ext h)).choose_spec.choose
  let nonTag : (s' : {s' : Fin P.L // s' ∈ S ∧ s' ∉ U}) →
      {o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ) // (freshLens P isC s'.1).option.get o = none} :=
    fun p =>
      ⟨r ⟨p.1, fun h => p.2.2 (h ▸ hs₀U)⟩, by
        cases hopt : (freshLens P isC p.1).option.get (r ⟨p.1, fun h => p.2.2 (h ▸ hs₀U)⟩) with
        | none => rfl
        | some v =>
          exfalso; apply p.2.2
          apply Finset.mem_insert_of_mem
          refine Finset.mem_filter.mpr ⟨p.2.1, ?_⟩
          have hne : p.1 ≠ s₀ := fun h => p.2.2 (h ▸ hs₀U)
          simp [hne, hopt]⟩
  let outS : {s' : Fin P.L // s' ∉ S} → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ) :=
    fun ⟨s', hS⟩ => r ⟨s', fun h => hS (h ▸ hs₀)⟩
  refine ⟨U, hUS, (⟨⟨s₀, hs₀U⟩, out⟩, (x, inp, nonTag, outS)), ?_⟩
  simp only [phiHole]
  refine congrArg₂ (fun p q => (⟨⟨s₀, hs₀⟩, p, q⟩ : EnvHoleIdx P k κ S)) ?_ ?_
  · simp [inp]
  · funext ⟨s', hne⟩
    by_cases hU : s' ∈ U
    · simp only [hU, dite_true, inp, hne, dite_false, out]
      exact (hget_io ⟨s', hU⟩ hne).choose_spec.choose_spec.symm
    · by_cases hS : s' ∈ S
      · simp [hU, hS, nonTag]
      · simp [hU, hS, outS]

private def Rfull {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} [DecidableEq κ] (S : Finset (Fin P.L)) (isC : Bool) (U : Finset (Fin P.L)) :
    Matrix (AuxEnv P k κ) (FullIdx ↥U (TC.Dat k) × BlockSpec P k κ S isC U) ℂ :=
  (1 : CMatrix (AuxEnv P k κ)).submatrix id (phiFull (k := k) P S isC U)

private def Rhole {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} [DecidableEq κ] (S : Finset (Fin P.L)) (isC : Bool)
    (U : Finset (Fin P.L)) (hUS : U ⊆ S) :
    Matrix (EnvHoleIdx P k κ S) (HoleIdx ↥U (TC.Dat k) × BlockSpec P k κ S isC U) ℂ :=
  (1 : CMatrix (EnvHoleIdx P k κ S)).submatrix id (phiHole (k := k) P S isC U hUS)

private theorem isFieldMap_phiFull {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC : Bool) (U : Finset (Fin P.L)) :
    (fullSitesE ↥U (TC.Dat k) (BlockSpec P k κ S isC U)).IsFieldMap
      ((auxFreshSites P k κ isC).comap (Function.Embedding.subtype (· ∈ U))) id
      (phiFull (k := k) P S isC U) where
  get_map j := fun ⟨⟨a, out⟩, ⟨x, inp, nonTag, outS⟩⟩ => by
    simp only [SiteFamily.comap_lens, auxFreshSites, envFreshSites, fullSitesE_lens,
      phiFull, Function.Embedding.coe_subtype, TC.Lens.fst, TC.Lens.snd, TC.Lens.pi,
      TC.Lens.whole, j.2, dite_true, Option.map_id_apply, freshLens_get_tagMk]
  set_map j := fun ⟨⟨a, out⟩, ⟨x, inp, nonTag, outS⟩⟩ v => by
    simp only [SiteFamily.comap_lens, auxFreshSites, envFreshSites, fullSitesE_lens,
      phiFull, Function.Embedding.coe_subtype, TC.Lens.fst, TC.Lens.snd, TC.Lens.pi,
      TC.Lens.whole, Prod.mk.injEq, true_and]
    funext s
    by_cases hs : s = j.1
    · subst hs
      simp [j.2, Function.update_self, freshLens_set_tagMk]
    · rw [Function.update_of_ne hs]
      by_cases hU : s ∈ U
      · have hne : (⟨s, hU⟩ : ↥U) ≠ j := fun h => hs (congrArg Subtype.val h)
        simp [hU, Function.update_of_ne hne]
      · simp [hU]

private theorem isFieldMap_phiHole {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC : Bool) (U : Finset (Fin P.L)) (hUS : U ⊆ S) :
    (holeSitesE ↥U (TC.Dat k) (BlockSpec P k κ S isC U)).IsFieldMap
      ((holeFreshSites P k κ S isC).comap (Function.Embedding.subtype (· ∈ U))) id
      (phiHole (k := k) P S isC U hUS) where
  get_map j := fun ⟨⟨s₀, out⟩, ⟨x, inp, nonTag, outS⟩⟩ => by
    simp only [SiteFamily.comap_lens, holeFreshSites, holeFreshLens, holeSitesE_lens, holeLens_get,
      phiHole, Function.Embedding.coe_subtype, TC.Lens.fst, Option.map_id_apply]
    by_cases h : j = s₀
    · simp [h]
    · have hv : j.1 ≠ s₀.1 := fun heq => h (Subtype.ext heq)
      simp [h, hv, j.2, freshLens_get_tagMk]
  set_map j := fun ⟨⟨s₀, out⟩, ⟨x, inp, nonTag, outS⟩⟩ v => by
    simp only [SiteFamily.comap_lens, holeFreshSites, holeFreshLens, holeSitesE_lens, holeLens_set,
      phiHole, Function.Embedding.coe_subtype, TC.Lens.fst]
    have hset_pair : ∀ (d : Decidable (j = s₀)) (d' : Decidable (j.1 = s₀.1)),
        (@dite (EnvHoleIdx P k κ S) (j.1 = s₀.1) d'
          (fun _ => ⟨⟨s₀.1, hUS s₀.2⟩, (x, inp s₀), fun s' =>
            if hU : s'.1 ∈ U then
              some (slotLab P s'.1 (tagMk isC (inp ⟨s'.1, hU⟩)
                (out ⟨⟨s'.1, hU⟩, fun heq => s'.2 (congrArg Subtype.val heq)⟩)))
            else if hS : s'.1 ∈ S then (nonTag ⟨s'.1, hS, hU⟩).1
            else outS ⟨s'.1, hS⟩⟩)
          (fun hv => ⟨⟨s₀.1, hUS s₀.2⟩, (x, inp s₀),
            Function.update (fun s' =>
              if hU : s'.1 ∈ U then
                some (slotLab P s'.1 (tagMk isC (inp ⟨s'.1, hU⟩)
                  (out ⟨⟨s'.1, hU⟩, fun heq => s'.2 (congrArg Subtype.val heq)⟩)))
              else if hS : s'.1 ∈ S then (nonTag ⟨s'.1, hS, hU⟩).1
              else outS ⟨s'.1, hS⟩)
              ⟨j.1, hv⟩
              ((slotTagLens P (if isC = true then tagCOutLens else tagPOutLens) j.1).option.set
                (if hU : j.1 ∈ U then
                  some (slotLab P j.1 (tagMk isC (inp ⟨j.1, hU⟩)
                    (out ⟨⟨j.1, hU⟩, fun heq => hv (congrArg Subtype.val heq)⟩)))
                else if hS : j.1 ∈ S then (nonTag ⟨j.1, hS, hU⟩).1
                else outS ⟨j.1, hS⟩)
                v)⟩)) =
        (let w : HoleIdx ↥U (TC.Dat k) :=
          @dite _ (j = s₀) d (fun _ => ⟨s₀, out⟩) (fun h => ⟨s₀, Function.update out ⟨j, h⟩ v⟩)
         ⟨⟨w.1.1, hUS w.1.2⟩, (x, inp w.1), fun s' =>
          if hU : s'.1 ∈ U then
            some (slotLab P s'.1 (tagMk isC (inp ⟨s'.1, hU⟩)
              (w.2 ⟨⟨s'.1, hU⟩, fun heq => s'.2 (congrArg Subtype.val heq)⟩)))
          else if hS : s'.1 ∈ S then (nonTag ⟨s'.1, hS, hU⟩).1
          else outS ⟨s'.1, hS⟩⟩) := by
      intro d d'
      cases d with
      | isTrue h =>
        cases d' with
        | isTrue _ => rfl
        | isFalse hv => exact absurd (congrArg Subtype.val h) hv
      | isFalse h =>
        cases d' with
        | isTrue hjv => exact absurd (Subtype.ext hjv) h
        | isFalse hv =>
          refine congrArg (fun r => (⟨⟨s₀.1, hUS s₀.2⟩, (x, inp s₀), r⟩ : EnvHoleIdx P k κ S)) ?_
          have hsnd : ∀ (d0 : Decidable (j = s₀)) (q : {z : ↥U // z ≠ s₀}),
              (@dite (HoleIdx ↥U (TC.Dat k)) (j = s₀) d0 (fun _ => ⟨s₀, out⟩)
                (fun hne => ⟨s₀, Function.update out ⟨j, hne⟩ v⟩)).2
                ⟨q.1, by cases d0 <;> exact q.2⟩ = Function.update out ⟨j, h⟩ v q := by
            intro d0 q; cases d0 with
            | isTrue h0 => exact absurd h0 h
            | isFalse _ => rfl
          funext ⟨s', hs'⟩
          by_cases heq : s' = j.1
          · subst heq
            simp only [Function.update_self, j.2, dite_true, freshLens_set_tagMk]
            rw [hsnd _ ⟨⟨j.1, j.2⟩, fun h0 => hs' (congrArg Subtype.val h0)⟩]
            have hsub : (⟨⟨j.1, j.2⟩, fun h0 => hs' (congrArg Subtype.val h0)⟩ : {z : ↥U // z ≠ s₀}) =
                ⟨j, h⟩ := rfl
            rw [hsub, Function.update_self]
          · have hne1 : (⟨s', hs'⟩ : {s' : Fin P.L // s' ≠ s₀.1}) ≠ ⟨j.1, hv⟩ :=
              fun h0 => heq (congrArg Subtype.val h0)
            rw [Function.update_of_ne hne1]
            by_cases hU : s' ∈ U
            · have hne2 : (⟨⟨s', hU⟩, fun h0 => hs' (congrArg Subtype.val h0)⟩ :
                  {z : ↥U // z ≠ s₀}) ≠ ⟨j, h⟩ := fun h0 => heq (congrArg (fun t => t.1.1) h0)
              simp only [hU, dite_true]
              rw [hsnd _ ⟨⟨s', hU⟩, fun h0 => hs' (congrArg Subtype.val h0)⟩,
                Function.update_of_ne hne2]
            · simp [hU]
    exact hset_pair _ _

private theorem Nsym_mul_Rfull {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC t : Bool) (a : ℕ) {U : Finset (Fin P.L)} (hUS : U ⊆ S) :
    (auxFreshSites P k κ isC).Nsym t a S * Rfull (k := k) P S isC U =
      Rfull (k := k) P S isC U * (fullSitesE ↥U (TC.Dat k) (BlockSpec P k κ S isC U)).Nsym t a Finset.univ := by
  have h1 : (auxFreshSites P k κ isC).Nsym t a S * Rfull (k := k) P S isC U =
      (auxFreshSites P k κ isC).Nsym t a U * Rfull (k := k) P S isC U := by
    rw [SiteFamily.Nsym_def, SiteFamily.Nsym_def, Matrix.sum_mul, Matrix.sum_mul]
    symm
    refine Finset.sum_subset (Finset.powersetCard_mono hUS) fun T hTS hTU => ?_
    obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hTS
    have hnot : ¬ T ⊆ U := fun h => hTU (Finset.mem_powersetCard.mpr ⟨h, hTcard⟩)
    obtain ⟨s, hsT, hsU⟩ := Finset.not_subset.mp hnot
    ext p z
    rw [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_eq_single (phiFull (k := k) P S isC U z)]
    · simp only [Rfull, Matrix.submatrix_apply]
      have hnone : ((auxFreshSites P k κ isC).lens s).get (phiFull (k := k) P S isC U z) = none := by
        rcases z with ⟨⟨a', out⟩, ⟨x, inp, nonTag, outS⟩⟩
        change (freshLens P isC s).option.get
          (if hU : s ∈ U then _ else if hS : s ∈ S then _ else _) = none
        rw [dif_neg hsU, dif_pos (hTsub hsT)]
        exact (nonTag ⟨s, hTsub hsT, hsU⟩).2
      have hln : ((auxFreshSites P k κ isC).lensOn T).get (phiFull (k := k) P S isC U z) = none :=
        ((auxFreshSites P k κ isC).lensOn_get_eq_none_iff).mpr ⟨s, hsT, hnone⟩
      rw [SiteFamily.symProjAt, TC.Lens.op_apply, TC.Lens.link_of_get_right_eq_none hln,
        Option.elim_none]
      simp
    · intro p' _ hp'; simp [Rfull, Matrix.submatrix_apply, hp']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  have hsub : U = Finset.univ.map (Function.Embedding.subtype (· ∈ U)) := by
    ext s; simp
  have hcomap : (auxFreshSites P k κ isC).Nsym t a U =
      ((auxFreshSites P k κ isC).comap (Function.Embedding.subtype (· ∈ U))).Nsym t a Finset.univ := by
    conv_lhs => rw [hsub]
    exact ((auxFreshSites P k κ isC).comap_Nsym (Function.Embedding.subtype (· ∈ U)) t a Finset.univ).symm
  rw [hcomap, SiteFamily.Nsym_def, SiteFamily.Nsym_def, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hinj : Function.Injective (phiFull (k := k) (κ := κ) P S isC U) := fun z₁ z₂ h => by
    obtain ⟨_, hz⟩ := (phiFull_eq_iff (κ := κ) P hUS hUS isC).mp h; exact hz
  exact (isFieldMap_phiFull (k := k) P S isC U).symProjAt_mul Function.injective_id hinj t T

private theorem Nsym_mul_Rhole {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC t : Bool) (a : ℕ) {U : Finset (Fin P.L)} (hUS : U ⊆ S) :
    (holeFreshSites P k κ S isC).Nsym t a S * Rhole (k := k) P S isC U hUS =
      Rhole (k := k) P S isC U hUS *
        (holeSitesE ↥U (TC.Dat k) (BlockSpec P k κ S isC U)).Nsym t a Finset.univ := by
  have h1 : (holeFreshSites P k κ S isC).Nsym t a S * Rhole (k := k) P S isC U hUS =
      (holeFreshSites P k κ S isC).Nsym t a U * Rhole (k := k) P S isC U hUS := by
    rw [SiteFamily.Nsym_def, SiteFamily.Nsym_def, Matrix.sum_mul, Matrix.sum_mul]
    symm
    refine Finset.sum_subset (Finset.powersetCard_mono hUS) fun T hTS hTU => ?_
    obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hTS
    have hnot : ¬ T ⊆ U := fun h => hTU (Finset.mem_powersetCard.mpr ⟨h, hTcard⟩)
    obtain ⟨s, hsT, hsU⟩ := Finset.not_subset.mp hnot
    ext q z
    rw [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_eq_single (phiHole (k := k) P S isC U hUS z)]
    · simp only [Rhole, Matrix.submatrix_apply]
      have hnone : ((holeFreshSites P k κ S isC).lens s).get (phiHole (k := k) P S isC U hUS z) = none := by
        rcases z with ⟨⟨s₀, out⟩, ⟨x, inp, nonTag, outS⟩⟩
        have hne : s ≠ s₀.1 := fun h => hsU (h ▸ s₀.2)
        simp [holeFreshSites, holeFreshLens, phiHole, hne, hsU, hTsub hsT,
          (nonTag ⟨s, hTsub hsT, hsU⟩).2]
      have hln : ((holeFreshSites P k κ S isC).lensOn T).get (phiHole (k := k) P S isC U hUS z) = none :=
        ((holeFreshSites P k κ S isC).lensOn_get_eq_none_iff).mpr ⟨s, hsT, hnone⟩
      rw [SiteFamily.symProjAt, TC.Lens.op_apply, TC.Lens.link_of_get_right_eq_none hln,
        Option.elim_none]
      simp
    · intro q' _ hq'; simp [Rhole, Matrix.submatrix_apply, hq']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  have hsub : U = Finset.univ.map (Function.Embedding.subtype (· ∈ U)) := by
    ext s; simp
  have hcomap : (holeFreshSites P k κ S isC).Nsym t a U =
      ((holeFreshSites P k κ S isC).comap (Function.Embedding.subtype (· ∈ U))).Nsym t a Finset.univ := by
    conv_lhs => rw [hsub]
    exact ((holeFreshSites P k κ S isC).comap_Nsym (Function.Embedding.subtype (· ∈ U)) t a Finset.univ).symm
  rw [hcomap, SiteFamily.Nsym_def, SiteFamily.Nsym_def, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hinj : Function.Injective (phiHole (k := k) (κ := κ) P S isC U hUS) := fun z₁ z₂ h => by
    obtain ⟨_, hz⟩ := (phiHole_eq_iff (κ := κ) P hUS hUS isC).mp h; exact hz
  exact (isFieldMap_phiHole (k := k) P S isC U hUS).symProjAt_mul Function.injective_id hinj t T

private theorem sectorProj_mul_Rfull {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC t : Bool) (a : ℕ) {U : Finset (Fin P.L)} (hUS : U ⊆ S) :
    (auxFreshSites P k κ isC).sectorProj t a S * Rfull (k := k) P S isC U =
      Rfull (k := k) P S isC U *
        (fullSitesE ↥U (TC.Dat k) (BlockSpec P k κ S isC U)).sectorProj t a Finset.univ :=
  nullProj_mul_eq_of_mul_eq
    ((auxFreshSites P k κ isC).Nsym_isHermitian t (a + 1) S)
    ((fullSitesE ↥U (TC.Dat k) (BlockSpec P k κ S isC U)).Nsym_isHermitian t (a + 1) Finset.univ)
    (Nsym_mul_Rfull (k := k) P S isC t (a + 1) hUS)

private theorem sectorProj_mul_Rhole {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC t : Bool) (a : ℕ) {U : Finset (Fin P.L)} (hUS : U ⊆ S) :
    (holeFreshSites P k κ S isC).sectorProj t a S * Rhole (k := k) P S isC U hUS =
      Rhole (k := k) P S isC U hUS *
        (holeSitesE ↥U (TC.Dat k) (BlockSpec P k κ S isC U)).sectorProj t a Finset.univ :=
  nullProj_mul_eq_of_mul_eq
    ((holeFreshSites P k κ S isC).Nsym_isHermitian t (a + 1) S)
    ((holeSitesE ↥U (TC.Dat k) (BlockSpec P k κ S isC U)).Nsym_isHermitian t (a + 1) Finset.univ)
    (Nsym_mul_Rhole (k := k) P S isC t (a + 1) hUS)

private theorem Rfull_ortho_diag {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC : Bool) {U : Finset (Fin P.L)} (hU : U ⊆ S) :
    (Rfull (k := k) (κ := κ) P S isC U)ᴴ * Rfull (k := k) (κ := κ) P S isC U = 1 := by
  ext z₁ z₂
  rw [Matrix.mul_apply, Finset.sum_eq_single (phiFull (k := k) (κ := κ) P S isC U z₂)]
  · simp only [Matrix.conjTranspose_apply, Rfull, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    by_cases hz : z₁ = z₂
    · subst hz; simp
    · have hne : phiFull (k := k) (κ := κ) P S isC U z₁ ≠ phiFull (k := k) (κ := κ) P S isC U z₂ := fun heq => by
        obtain ⟨_, hz'⟩ := (phiFull_eq_iff (κ := κ) P hU hU isC).mp heq; exact hz hz'
      simp [hz, hne.symm]
  · intro p _ hp; simp [Rfull, Matrix.submatrix_apply, hp]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem Rfull_ortho_off {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC : Bool) {U₁ U₂ : Finset (Fin P.L)}
    (hU₁ : U₁ ⊆ S) (hU₂ : U₂ ⊆ S) (hne : U₁ ≠ U₂) :
    (Rfull (k := k) (κ := κ) P S isC U₁)ᴴ * Rfull (k := k) (κ := κ) P S isC U₂ = 0 := by
  ext z₁ z₂
  rw [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_eq_single (phiFull (k := k) (κ := κ) P S isC U₂ z₂)]
  · simp only [Matrix.conjTranspose_apply, Rfull, Matrix.submatrix_apply]
    have hneq : phiFull (k := k) (κ := κ) P S isC U₂ z₂ ≠ phiFull (k := k) (κ := κ) P S isC U₁ z₁ := fun heq => by
      obtain ⟨h', _⟩ := (phiFull_eq_iff (κ := κ) P hU₂ hU₁ isC).mp heq; exact hne h'.symm
    simp [hneq]
  · intro p _ hp; simp [Rfull, Matrix.submatrix_apply, hp]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem Rhole_ortho_diag {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC : Bool) {U : Finset (Fin P.L)} (hU : U ⊆ S) :
    (Rhole (k := k) (κ := κ) P S isC U hU)ᴴ * Rhole (k := k) (κ := κ) P S isC U hU = 1 := by
  ext z₁ z₂
  rw [Matrix.mul_apply, Finset.sum_eq_single (phiHole (k := k) (κ := κ) P S isC U hU z₂)]
  · simp only [Matrix.conjTranspose_apply, Rhole, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    by_cases hz : z₁ = z₂
    · subst hz; simp
    · have hne : phiHole (k := k) (κ := κ) P S isC U hU z₁ ≠ phiHole (k := k) (κ := κ) P S isC U hU z₂ := fun heq => by
        obtain ⟨_, hz'⟩ := (phiHole_eq_iff (κ := κ) P hU hU isC).mp heq; exact hz hz'
      simp [hz, hne.symm]
  · intro q _ hq; simp [Rhole, Matrix.submatrix_apply, hq]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem Rhole_ortho_off {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC : Bool) {U₁ U₂ : Finset (Fin P.L)}
    (hU₁ : U₁ ⊆ S) (hU₂ : U₂ ⊆ S) (hne : U₁ ≠ U₂) :
    (Rhole (k := k) (κ := κ) P S isC U₁ hU₁)ᴴ * Rhole (k := k) (κ := κ) P S isC U₂ hU₂ = 0 := by
  ext z₁ z₂
  rw [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_eq_single (phiHole (k := k) (κ := κ) P S isC U₂ hU₂ z₂)]
  · simp only [Matrix.conjTranspose_apply, Rhole, Matrix.submatrix_apply]
    have hneq : phiHole (k := k) (κ := κ) P S isC U₂ hU₂ z₂ ≠ phiHole (k := k) (κ := κ) P S isC U₁ hU₁ z₁ := fun heq => by
      obtain ⟨h', _⟩ := (phiHole_eq_iff (κ := κ) P hU₂ hU₁ isC).mp heq; exact hne h'.symm
    simp [hneq]
  · intro q _ hq; simp [Rhole, Matrix.submatrix_apply, hq]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem sum_Rhole_mul_conj {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC : Bool) :
    ∑ U : ↥S.powerset,
        Rhole (k := k) (κ := κ) P S isC U.1 (Finset.mem_powerset.mp U.2) *
          (Rhole (k := k) (κ := κ) P S isC U.1 (Finset.mem_powerset.mp U.2))ᴴ = 1 := by
  ext q₁ q₂
  rw [Matrix.sum_apply, Matrix.one_apply]
  obtain ⟨U₀, hU₀, z₀, hz₀⟩ := phiHole_surj P S isC q₂
  rw [Finset.sum_eq_single ⟨U₀, Finset.mem_powerset.mpr hU₀⟩]
  · rw [Matrix.mul_apply, Finset.sum_eq_single z₀]
    · simp [Rhole, Matrix.conjTranspose_apply, Matrix.submatrix_apply, hz₀, Matrix.one_apply]
    · intro z _ hz
      have hne : q₂ ≠ phiHole (k := k) (κ := κ) P S isC U₀ hU₀ z := by
        rw [← hz₀]; intro heq; obtain ⟨_, hz'⟩ := (phiHole_eq_iff (κ := κ) P hU₀ hU₀ isC).mp heq
        exact hz hz'.symm
      simp [Rhole, Matrix.conjTranspose_apply, Matrix.submatrix_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro ⟨U, hU⟩ _ hne
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    have hneq : q₂ ≠ phiHole (k := k) (κ := κ) P S isC U (Finset.mem_powerset.mp hU) z := by
      rw [← hz₀]; intro heq
      obtain ⟨hUeq, _⟩ := (phiHole_eq_iff (κ := κ) P hU₀ (Finset.mem_powerset.mp hU) isC).mp heq
      exact hne (Subtype.ext hUeq.symm)
    simp [Rhole, Matrix.conjTranspose_apply, Matrix.submatrix_apply, hneq]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem envInsert_eq_sum_blocks {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC : Bool) :
    envInsert P k κ S isC =
      ∑ U : ↥S.powerset,
        Rfull (k := k) (κ := κ) P S isC U.1 *
          insertVE ↥U.1 (TC.Dat k) (BlockSpec P k κ S isC U.1) *
          (Rhole (k := k) (κ := κ) P S isC U.1 (Finset.mem_powerset.mp U.2))ᴴ := by
  have hcard : (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k := by simp [TC.Dat]
  have hblock_apply : ∀ (U : Finset (Fin P.L)) (hUS : U ⊆ S) (p : AuxEnv P k κ)
      (q : EnvHoleIdx P k κ S),
      (Rfull (k := k) (κ := κ) P S isC U * insertVE ↥U (TC.Dat k) (BlockSpec P k κ S isC U) *
          (Rhole (k := k) (κ := κ) P S isC U hUS)ᴴ) p q =
        ∑ z₁, ∑ z₂,
          if p = phiFull (k := k) (κ := κ) P S isC U z₁ ∧ q = phiHole (k := k) (κ := κ) P S isC U hUS z₂ then
            insertVE ↥U (TC.Dat k) (BlockSpec P k κ S isC U) z₁ z₂
          else 0 := by
    intro U hUS p q
    rw [Matrix.mul_apply]
    calc ∑ z₂, (Rfull (k := k) (κ := κ) P S isC U *
              insertVE ↥U (TC.Dat k) (BlockSpec P k κ S isC U)) p z₂ *
            (Rhole (k := k) (κ := κ) P S isC U hUS)ᴴ z₂ q
        = ∑ z₂, (∑ z₁, Rfull (k := k) (κ := κ) P S isC U p z₁ *
              insertVE ↥U (TC.Dat k) (BlockSpec P k κ S isC U) z₁ z₂) *
            (Rhole (k := k) (κ := κ) P S isC U hUS)ᴴ z₂ q :=
          Finset.sum_congr rfl fun _ _ => by rw [Matrix.mul_apply]
      _ = ∑ z₂, ∑ z₁, Rfull (k := k) (κ := κ) P S isC U p z₁ *
            insertVE ↥U (TC.Dat k) (BlockSpec P k κ S isC U) z₁ z₂ *
            (Rhole (k := k) (κ := κ) P S isC U hUS)ᴴ z₂ q :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
      _ = ∑ z₁, ∑ z₂, Rfull (k := k) (κ := κ) P S isC U p z₁ *
            insertVE ↥U (TC.Dat k) (BlockSpec P k κ S isC U) z₁ z₂ *
            (Rhole (k := k) (κ := κ) P S isC U hUS)ᴴ z₂ q := Finset.sum_comm
      _ = ∑ z₁, ∑ z₂,
            if p = phiFull (k := k) (κ := κ) P S isC U z₁ ∧
                q = phiHole (k := k) (κ := κ) P S isC U hUS z₂ then
              insertVE ↥U (TC.Dat k) (BlockSpec P k κ S isC U) z₁ z₂
            else 0 := by
          refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
          have hL : Rfull (k := k) (κ := κ) P S isC U p z₁ =
              if p = phiFull (k := k) (κ := κ) P S isC U z₁ then 1 else 0 := by
            simp only [Rfull, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
            exact if_congr Iff.rfl rfl rfl
          have hR : (Rhole (k := k) (κ := κ) P S isC U hUS)ᴴ z₂ q =
              if q = phiHole (k := k) (κ := κ) P S isC U hUS z₂ then 1 else 0 := by
            simp only [Rhole, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
              Matrix.one_apply]
            split_ifs <;> simp
          rw [hL, hR]
          by_cases h1 : p = phiFull (k := k) (κ := κ) P S isC U z₁ <;>
          by_cases h2 : q = phiHole (k := k) (κ := κ) P S isC U hUS z₂ <;>
          simp [h1, h2]
  ext p q
  rw [Matrix.sum_apply]
  obtain ⟨U₀, hU₀, zq, hzq⟩ := phiHole_surj P S isC q
  rw [Finset.sum_eq_single ⟨U₀, Finset.mem_powerset.mpr hU₀⟩]
  · rw [hblock_apply]
    rcases zq with ⟨⟨s₀, out_q⟩, ⟨x_q, inp_q, nonTag_q, outS_q⟩⟩
    have hsum_z₂ :
        (∑ z₁, ∑ z₂, if p = phiFull (k := k) P S isC U₀ z₁ ∧ q = phiHole (k := k) P S isC U₀ hU₀ z₂ then
            insertVE ↥U₀ (TC.Dat k) (BlockSpec P k κ S isC U₀) z₁ z₂ else 0) =
        ∑ z₁, if p = phiFull (k := k) P S isC U₀ z₁ then
            insertVE ↥U₀ (TC.Dat k) (BlockSpec P k κ S isC U₀) z₁
              (⟨s₀, out_q⟩, (x_q, inp_q, nonTag_q, outS_q)) else 0 := by
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_eq_single (⟨s₀, out_q⟩, (x_q, inp_q, nonTag_q, outS_q))]
      · simp [hzq]
      · intro z₂ _ hz₂
        have hne : q ≠ phiHole (k := k) P S isC U₀ hU₀ z₂ := by
          rw [← hzq]; intro heq
          obtain ⟨_, hz'⟩ := (phiHole_eq_iff (κ := κ) P hU₀ hU₀ isC).mp heq
          exact hz₂ hz'.symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_z₂]
    rcases p with ⟨⟨a_p, x_p⟩, e_p⟩
    rw [← hzq]
    simp only [envInsert, phiHole, Matrix.of_apply]
    by_cases hcond : x_p = x_q ∧
        e_p s₀.1 = some (slotLab P s₀.1 (tagMk isC (inp_q s₀) a_p)) ∧
        ∀ (s' : Fin P.L) (hs' : s' ≠ s₀.1),
          e_p s' =
            if hU : s' ∈ U₀ then
              some (slotLab P s' (tagMk isC (inp_q ⟨s', hU⟩)
                (out_q ⟨⟨s', hU⟩, fun h => hs' (congrArg Subtype.val h)⟩)))
            else if hS : s' ∈ S then (nonTag_q ⟨s', hS, hU⟩).1
            else outS_q ⟨s', hS⟩
    · rw [if_pos hcond]
      let out_p : ↥U₀ → TC.Dat k := fun s' =>
        if h : s' = s₀ then a_p else out_q ⟨s', h⟩
      let zp : FullIdx ↥U₀ (TC.Dat k) × BlockSpec P k κ S isC U₀ :=
        ((a_p, out_p), (x_q, inp_q, nonTag_q, outS_q))
      have hp_eq : ((a_p, x_p), e_p) = phiFull (k := k) (κ := κ) P S isC U₀ zp := by
        simp only [phiFull, zp, hcond.1, Prod.mk.injEq, true_and]
        funext s'
        by_cases hss : s' = s₀.1
        · subst hss; simp [s₀.2, out_p, hcond.2.1]
        · rw [hcond.2.2 s' hss]
          by_cases hU : s' ∈ U₀
          · have hne : (⟨s', hU⟩ : ↥U₀) ≠ s₀ := fun h => hss (congrArg Subtype.val h)
            simp [hU, out_p, hne]
          · simp [hU]
      rw [Finset.sum_eq_single zp]
      · rw [if_pos hp_eq]
        simp only [insertVE, Matrix.kroneckerMap_apply, insertV_apply, Matrix.one_apply_eq,
          mul_one, zp, hcard]
        rw [if_pos]
        exact ⟨by simp [out_p], fun j => by simp [out_p, j.2]⟩
      · intro z₁ _ hz₁
        refine if_neg fun hp_eq' => hz₁ ?_
        obtain ⟨_, h⟩ := (phiFull_eq_iff (κ := κ) P hU₀ hU₀ isC).mp (hp_eq'.symm.trans hp_eq)
        exact h
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hcond]
      symm
      refine Finset.sum_eq_zero fun z₁ _ => ?_
      split_ifs with hp_eq
      · rcases z₁ with ⟨⟨a₁, out₁⟩, ⟨x₁, inp₁, nonTag₁, outS₁⟩⟩
        simp only [insertVE, Matrix.kroneckerMap_apply, insertV_apply, Matrix.one_apply]
        by_cases hspec : (x₁, inp₁, nonTag₁, outS₁) = (x_q, inp_q, nonTag_q, outS_q)
        · rw [if_pos hspec, mul_one]
          refine if_neg fun hins => hcond ?_
          rcases Prod.mk.inj hspec with ⟨hx, hrest⟩
          rcases Prod.mk.inj hrest with ⟨hinp, hrest'⟩
          rcases Prod.mk.inj hrest' with ⟨hnt, hos⟩
          subst hx; subst hinp; subst hnt; subst hos
          simp only [phiFull, Prod.mk.injEq] at hp_eq
          rcases hp_eq with ⟨⟨ha, hx'⟩, he⟩
          subst ha; subst hx'
          refine ⟨rfl, ?_, fun s' hs' => ?_⟩
          · have := congrFun he s₀.1
            simp only [s₀.2, dite_true] at this
            rw [this, hins.1]
          · have := congrFun he s'
            rw [this]
            by_cases hU : s' ∈ U₀
            · have hne : (⟨s', hU⟩ : ↥U₀) ≠ s₀ := fun h => hs' (congrArg Subtype.val h)
              simp [hU, hins.2 ⟨⟨s', hU⟩, hne⟩]
            · simp [hU]
        · simp [hspec]
      · rfl
  · intro ⟨U, hU⟩ _ hne
    rw [hblock_apply]
    refine Finset.sum_eq_zero fun z₁ _ => Finset.sum_eq_zero fun z₂ _ => ?_
    refine if_neg fun ⟨_, hq⟩ => hne ?_
    rw [← hzq] at hq
    obtain ⟨hUeq, _⟩ := (phiHole_eq_iff (κ := κ) P hU₀ (Finset.mem_powerset.mp hU) isC).mp hq
    exact Subtype.ext hUeq.symm
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem foldr_auxFresh_fst {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (isC' : Bool) (T : Finset (Fin P.L)) (g : T → TC.Dat k)
    (l : List T) (x : AuxEnv P k κ) :
    (l.foldr (fun (i : T) y => ((auxFreshSites P k κ isC').lens i.1).set y (g i)) x).1 = x.1 := by
  induction l with
  | nil => rfl
  | cons i tl ih =>
    simp only [List.foldr_cons]
    exact ih

private theorem foldr_auxFresh_snd_of_notMem {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (isC' : Bool) (T : Finset (Fin P.L)) (g : T → TC.Dat k) (s' : Fin P.L)
    (l : List T) (hl : ∀ i ∈ l, i.1 ≠ s') (x : AuxEnv P k κ) :
    (l.foldr (fun (i : T) y => ((auxFreshSites P k κ isC').lens i.1).set y (g i)) x).2 s' =
      x.2 s' := by
  induction l with
  | nil => rfl
  | cons i tl ih =>
    simp only [List.foldr_cons]
    have hne : s' ≠ i.1 := (hl i List.mem_cons_self).symm
    have hstep : ∀ y : AuxEnv P k κ,
        (((auxFreshSites P k κ isC').lens i.1).set y (g i)).2 s' = y.2 s' := fun y =>
      Function.update_of_ne hne _ _
    rw [hstep]
    exact ih fun j hj => hl j (List.mem_cons_of_mem _ hj)

private theorem foldr_auxFresh_snd_of_mem {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (isC' : Bool) (T : Finset (Fin P.L)) (g : T → TC.Dat k) (s' : Fin P.L) (hs' : s' ∈ T)
    (l : List T) (hnd : l.Nodup) (hmem : ⟨s', hs'⟩ ∈ l) (x : AuxEnv P k κ) :
    (l.foldr (fun (i : T) y => ((auxFreshSites P k κ isC').lens i.1).set y (g i)) x).2 s' =
      (freshLens P isC' s').option.set (x.2 s') (g ⟨s', hs'⟩) := by
  induction l with
  | nil => cases hmem
  | cons j tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · have hstep : ∀ y : AuxEnv P k κ,
          (((auxFreshSites P k κ isC').lens s').set y (g ⟨s', hs'⟩)).2 s' =
            (freshLens P isC' s').option.set (y.2 s') (g ⟨s', hs'⟩) := fun y =>
        Function.update_self _ _ _
      rw [hstep, foldr_auxFresh_snd_of_notMem P isC' T g s' tl
        (fun q hq hqs => hnd.1 (by rwa [show (⟨s', hs'⟩ : T) = q from Subtype.ext hqs.symm])) x]
    · have hne : s' ≠ j.1 := fun h => hnd.1 (by rwa [show j = ⟨s', hs'⟩ from Subtype.ext h.symm])
      have hstep : ∀ y : AuxEnv P k κ,
          (((auxFreshSites P k κ isC').lens j.1).set y (g j)).2 s' = y.2 s' := fun y =>
        Function.update_of_ne hne _ _
      rw [hstep, ih hnd.2 htl]

private theorem foldr_holeFresh_fst {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC' : Bool) (T : Finset (Fin P.L)) (g : T → TC.Dat k)
    (l : List T) (x : EnvHoleIdx P k κ S) :
    (l.foldr (fun (i : T) y => ((holeFreshSites P k κ S isC').lens i.1).set y (g i)) x).1 = x.1 := by
  induction l with
  | nil => rfl
  | cons i tl ih =>
    simp only [List.foldr_cons]
    exact (holeFreshLens_get_fst P S isC' i.1 _ (g i)).trans ih

private theorem foldr_holeFresh_snd1 {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC' : Bool) (T : Finset (Fin P.L)) (g : T → TC.Dat k)
    (l : List T) (x : EnvHoleIdx P k κ S) :
    (l.foldr (fun (i : T) y => ((holeFreshSites P k κ S isC').lens i.1).set y (g i)) x).2.1 =
      x.2.1 := by
  induction l with
  | nil => rfl
  | cons i tl ih =>
    simp only [List.foldr_cons]
    have hstep : ∀ y : EnvHoleIdx P k κ S,
        (((holeFreshSites P k κ S isC').lens i.1).set y (g i)).2.1 = y.2.1 := fun y => by
      have hgen : ∀ (p : Prop) (d : Decidable p) (a : EnvHoleIdx P k κ S)
          (b : ¬p → EnvHoleIdx P k κ S),
          a.2.1 = y.2.1 → (∀ h, (b h).2.1 = y.2.1) →
          (@dite _ p d (fun _ => a) b).2.1 = y.2.1 := by
        intro p d a b ha hb; cases d with
        | isTrue h => exact ha
        | isFalse h => exact hb h
      exact hgen _ _ _ _ rfl (fun _ => rfl)
    exact (hstep _).trans ih

private theorem holeFreshLens_set_snd2_of_ne {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC' : Bool) (s₁ s' : Fin P.L) (hne : s' ≠ s₁)
    (y : EnvHoleIdx P k κ S) (hy : s' ≠ y.1.1) (v : TC.Dat k) :
    ((holeFreshLens P k κ S isC' s₁).set y v).2.2
      ⟨s', by rw [holeFreshLens_get_fst]; exact hy⟩ = y.2.2 ⟨s', hy⟩ := by
  have hgen : ∀ (d : Decidable (s₁ = y.1.1)),
      (@dite (EnvHoleIdx P k κ S) (s₁ = y.1.1) d (fun _ => y)
        (fun h => ⟨y.1, y.2.1, Function.update y.2.2 ⟨s₁, h⟩
          ((slotTagLens P (if isC' then tagCOutLens else tagPOutLens) s₁).option.set
            (y.2.2 ⟨s₁, h⟩) v)⟩)).2.2
        ⟨s', by cases d <;> exact hy⟩ = y.2.2 ⟨s', hy⟩ := fun d => by
    cases d with
    | isTrue _ => rfl
    | isFalse h =>
      exact Function.update_of_ne
        (show (⟨s', hy⟩ : {t : Fin P.L // t ≠ y.1.1}) ≠ ⟨s₁, h⟩ from
          fun h0 => hne (congrArg Subtype.val h0)) _ _
  exact hgen _

private theorem holeFreshLens_set_snd2_self {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC' : Bool) (s' : Fin P.L)
    (y : EnvHoleIdx P k κ S) (hy : s' ≠ y.1.1) (v : TC.Dat k) :
    ((holeFreshLens P k κ S isC' s').set y v).2.2
      ⟨s', by rw [holeFreshLens_get_fst]; exact hy⟩ =
      (freshLens P isC' s').option.set (y.2.2 ⟨s', hy⟩) v := by
  have hgen : ∀ (d : Decidable (s' = y.1.1)),
      (@dite (EnvHoleIdx P k κ S) (s' = y.1.1) d (fun _ => y)
        (fun h => ⟨y.1, y.2.1, Function.update y.2.2 ⟨s', h⟩
          ((slotTagLens P (if isC' then tagCOutLens else tagPOutLens) s').option.set
            (y.2.2 ⟨s', h⟩) v)⟩)).2.2
        ⟨s', by cases d <;> exact hy⟩ =
        (freshLens P isC' s').option.set (y.2.2 ⟨s', hy⟩) v := fun d => by
    cases d with
    | isTrue h => exact absurd h hy
    | isFalse _ => exact Function.update_self _ _ _
  exact hgen _

private theorem foldr_holeFresh_snd2_of_notMem {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC' : Bool) (T : Finset (Fin P.L)) (g : T → TC.Dat k)
    (s' : Fin P.L) (l : List T) (hl : ∀ i ∈ l, i.1 ≠ s')
    (x : EnvHoleIdx P k κ S) (hs' : s' ≠ x.1.1) :
    (l.foldr (fun (i : T) y => ((holeFreshSites P k κ S isC').lens i.1).set y (g i)) x).2.2
        ⟨s', by rw [foldr_holeFresh_fst]; exact hs'⟩ = x.2.2 ⟨s', hs'⟩ := by
  induction l with
  | nil => rfl
  | cons i tl ih =>
    have hne : s' ≠ i.1 := (hl i List.mem_cons_self).symm
    have hrest := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    exact (holeFreshLens_set_snd2_of_ne P S isC' i.1 s' hne _
      (by rw [foldr_holeFresh_fst]; exact hs') (g i)).trans hrest

private theorem foldr_holeFresh_snd2_of_mem {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC' : Bool) (T : Finset (Fin P.L)) (g : T → TC.Dat k)
    (s' : Fin P.L) (hs'T : s' ∈ T) (l : List T) (hnd : l.Nodup) (hmem : ⟨s', hs'T⟩ ∈ l)
    (x : EnvHoleIdx P k κ S) (hs' : s' ≠ x.1.1) :
    (l.foldr (fun (i : T) y => ((holeFreshSites P k κ S isC').lens i.1).set y (g i)) x).2.2
        ⟨s', by rw [foldr_holeFresh_fst]; exact hs'⟩ =
      (freshLens P isC' s').option.set (x.2.2 ⟨s', hs'⟩) (g ⟨s', hs'T⟩) := by
  induction l with
  | nil => cases hmem
  | cons j tl ih =>
    rw [List.nodup_cons] at hnd
    have hf : (tl.foldr (fun (i : T) y => ((holeFreshSites P k κ S isC').lens i.1).set y (g i)) x).1 =
        x.1 := foldr_holeFresh_fst P S isC' T g tl x
    rcases List.mem_cons.mp hmem with rfl | htl
    · have hne_tl : s' ≠ (tl.foldr (fun (i : T) y =>
          ((holeFreshSites P k κ S isC').lens i.1).set y (g i)) x).1.1 := by rw [hf]; exact hs'
      have hrest := foldr_holeFresh_snd2_of_notMem P S isC' T g s' tl
        (fun q hq hqs => hnd.1 (by rwa [show (⟨s', hs'T⟩ : T) = q from Subtype.ext hqs.symm])) x hs'
      exact (holeFreshLens_set_snd2_self P S isC' s' _ hne_tl (g ⟨s', hs'T⟩)).trans
        (congrArg (fun o => (freshLens P isC' s').option.set o _) hrest)
    · have hne : s' ≠ j.1 := fun h => hnd.1 (by rwa [show j = ⟨s', hs'T⟩ from Subtype.ext h.symm])
      exact (holeFreshLens_set_snd2_of_ne P S isC' j.1 s' hne _
        (by rw [hf]; exact hs') (g j)).trans (ih hnd.2 htl)

private theorem symProjAt_mul_envInsertAt {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Finset (Fin P.L)) (isC isC' t : Bool) (T : Finset (Fin P.L)) (s : ↥S)
    (hs : s.1 ∉ T ∨ isC' = !isC) :
    let E_s : Matrix (AuxEnv P k κ) (EnvHoleIdx P k κ S) ℂ :=
      Matrix.of fun p q => if q.1 = s then envInsert P k κ S isC p q else 0
    (auxFreshSites P k κ isC').symProjAt t T * E_s =
      E_s * (holeFreshSites P k κ S isC').symProjAt t T := by
  intro E_s
  let F := auxFreshSites P k κ isC'
  let G := holeFreshSites P k κ S isC'
  have hF_set : ∀ (p : AuxEnv P k κ) (g : T → TC.Dat k),
      (∀ i ∈ T, ((F.lens i).get p).isSome = true) →
      ((F.lensOn T).set p g).1 = p.1 ∧
      ∀ s' : Fin P.L, ((F.lensOn T).set p g).2 s' =
        if h : s' ∈ T then (freshLens P isC' s').option.set (p.2 s') (g ⟨s', h⟩) else p.2 s' := by
    intro p g hp
    have hset : (F.lensOn T).set p g =
        T.attach.toList.foldr (fun (i : T) y => (F.lens i.1).set y (g i)) p := by
      simp only [SiteFamily.lensOn, SiteFamily.writeOn]
      split_ifs with h
      · rfl
      · exact absurd (fun i : ↥T => hp i.1 i.2) h
    rw [hset]
    refine ⟨foldr_auxFresh_fst P isC' T g _ p, fun s' => ?_⟩
    by_cases h : s' ∈ T
    · rw [dif_pos h]
      exact foldr_auxFresh_snd_of_mem P isC' T g s' h _ (Finset.nodup_toList _)
        (Finset.mem_toList.mpr (Finset.mem_attach T ⟨s', h⟩)) p
    · rw [dif_neg h]
      exact foldr_auxFresh_snd_of_notMem P isC' T g s' _ (fun i _ hi => h (hi ▸ i.2)) p
  have hG_set : ∀ (q : EnvHoleIdx P k κ S) (g : T → TC.Dat k),
      (∀ i ∈ T, ((G.lens i).get q).isSome = true) →
      ((G.lensOn T).set q g).1 = q.1 ∧ ((G.lensOn T).set q g).2.1 = q.2.1 ∧
      ∀ (s' : Fin P.L) (hs' : s' ≠ q.1.1),
        ((G.lensOn T).set q g).2.2 ⟨s', by rw [holeFreshSites_lensOn_fst P S isC' T q g]; exact hs'⟩ =
          if h : s' ∈ T then (freshLens P isC' s').option.set (q.2.2 ⟨s', hs'⟩) (g ⟨s', h⟩)
          else q.2.2 ⟨s', hs'⟩ := by
    intro q g hp
    have hset : (G.lensOn T).set q g =
        T.attach.toList.foldr (fun (i : T) y => (G.lens i.1).set y (g i)) q := by
      simp only [SiteFamily.lensOn, SiteFamily.writeOn]
      split_ifs with h
      · rfl
      · exact absurd (fun i : ↥T => hp i.1 i.2) h
    refine ⟨holeFreshSites_lensOn_fst P S isC' T q g, ?_, fun s' hs' => ?_⟩
    · rw [hset]; exact foldr_holeFresh_snd1 P S isC' T g _ q
    · have heq_lhs : ((G.lensOn T).set q g).2.2
          ⟨s', by rw [holeFreshSites_lensOn_fst P S isC' T q g]; exact hs'⟩ =
          (T.attach.toList.foldr (fun (i : T) y => (G.lens i.1).set y (g i)) q).2.2
            ⟨s', by rw [foldr_holeFresh_fst]; exact hs'⟩ := by
        have h1 : ∀ (q₁ q₂ : EnvHoleIdx P k κ S) (he : q₁ = q₂) (h1 : s' ≠ q₁.1.1)
            (h2 : s' ≠ q₂.1.1), q₁.2.2 ⟨s', h1⟩ = q₂.2.2 ⟨s', h2⟩ := by
          rintro q₁ _ rfl _ _; rfl
        exact h1 _ _ hset _ _
      rw [heq_lhs]
      by_cases h : s' ∈ T
      · rw [dif_pos h]
        exact foldr_holeFresh_snd2_of_mem P S isC' T g s' h _ (Finset.nodup_toList _)
          (Finset.mem_toList.mpr (Finset.mem_attach T ⟨s', h⟩)) q hs'
      · rw [dif_neg h]
        exact foldr_holeFresh_snd2_of_notMem P S isC' T g s' _ (fun i _ hi => h (hi ▸ i.2)) q hs'
  have hperm : ∀ σ : Equiv.Perm T, F.permAt T σ * E_s = E_s * G.permAt T σ := by
    intro σ
    by_cases hsT : s.1 ∈ T
    · ext p' q
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hl : ∑ p : AuxEnv P k κ, F.permAt T σ p' p * E_s p q = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hE : E_s p q = 0
        · simp [hE]
        · simp only [E_s, Matrix.of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hE
          have hother : isC' = !isC := hs.resolve_left (not_not.mpr hsT)
          have hne_s : envInsert P k κ S isC p q ≠ 0 := hE.2
          simp only [envInsert, Matrix.of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hne_s
          have hp_s : p.2 s.1 = some (slotLab P s.1 (tagMk isC q.2.1.2 p.1.1)) := by
            simpa [hE.1] using hne_s.1.2.1
          have hnone_s : (F.lens s.1).get p = none := by
            change (freshLens P isC' s.1).option.get (p.2 s.1) = none
            rw [hother, hp_s]
            exact freshLens_get_other_tagMk P isC s.1 q.2.1.2 p.1.1
          have hnone : (F.lensOn T).get p = none :=
            F.lensOn_get_eq_none_iff.mpr ⟨s.1, hsT, hnone_s⟩
          rw [SiteFamily.permAt, TC.Lens.op_apply, TC.Lens.link_of_get_right_eq_none hnone,
            Option.elim_none, zero_mul]
      have hr : ∑ q' : EnvHoleIdx P k κ S, E_s p' q' * G.permAt T σ q' q = 0 := by
        refine Finset.sum_eq_zero fun q' _ => ?_
        by_cases hE : E_s p' q' = 0
        · simp [hE]
        · simp only [E_s, Matrix.of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hE
          have hnone_s : (G.lens s.1).get q' = none := by
            simp [G, holeFreshSites, holeFreshLens, hE.1]
          have hnone : (G.lensOn T).get q' = none :=
            G.lensOn_get_eq_none_iff.mpr ⟨s.1, hsT, hnone_s⟩
          rw [SiteFamily.permAt, TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none hnone,
            Option.elim_none, mul_zero]
      rw [hl, hr]
    · ext p' q
      by_cases hqs : q.1 = s
      · by_cases hpres : ∀ i ∈ T, ((G.lens i).get q).isSome = true
        · set g : T → TC.Dat k := fun i => ((G.lens i.1).get q).get (hpres i.1 i.2)
          have hGq : (G.lensOn T).get q = some g := by
            refine G.lensOn_get_eq_some_iff.mpr fun i => ?_
            exact (Option.some_get (hpres i.1 i.2)).symm
          set g' : T → TC.Dat k := fun i => g (σ.symm i)
          set q₀ : EnvHoleIdx P k κ S := (G.lensOn T).set q g'
          have hq₀_fst : q₀.1 = s := (holeFreshSites_lensOn_fst P S isC' T q g').trans hqs
          have hrhs : (E_s * G.permAt T σ) p' q = envInsert P k κ S isC p' q₀ := by
            rw [Matrix.mul_apply, Finset.sum_eq_single q₀]
            · simp only [E_s, Matrix.of_apply, hq₀_fst, ↓reduceIte]
              have hget_q₀ : (G.lensOn T).get q₀ = some g' := by
                rw [show q₀ = (G.lensOn T).set q g' from rfl, (G.lensOn_lawful T).get_set, hGq,
                  Option.map_some]
              have hset_q₀ : (G.lensOn T).set q₀ g = q := by
                rw [show q₀ = (G.lensOn T).set q g' from rfl, (G.lensOn_lawful T).set_set,
                  (G.lensOn_lawful T).set_get q g hGq]
              rw [SiteFamily.permAt, TC.Lens.op_apply,
                (TC.Lens.link_eq_some_iff (G.lensOn_lawful T)).mpr ⟨hget_q₀, hset_q₀⟩,
                Option.elim_some, SiteFamily.wordMat_apply,
                if_pos (funext fun i => by simp [g']), mul_one]
            · intro q' _ hq'
              rw [SiteFamily.permAt, TC.Lens.op_apply]
              cases hl : (G.lensOn T).link q' q with
              | none => simp
              | some pr =>
                obtain ⟨hg1, hs1⟩ := (TC.Lens.link_eq_some_iff (G.lensOn_lawful T)).mp hl
                have hg2 : pr.2 = g := Option.some.inj (by
                  rw [← hGq, ← hs1, (G.lensOn_lawful T).get_set, hg1, Option.map_some])
                rw [hg2] at hs1
                rw [Option.elim_some, SiteFamily.wordMat_apply]
                split_ifs with hσ
                · exfalso; apply hq'
                  have hpr1 : pr.1 = g' := funext fun i => by
                    have := congrFun hσ (σ.symm i); rw [hg2] at this; simpa [g'] using this
                  rw [hpr1] at hg1
                  calc q' = (G.lensOn T).set q' g' := ((G.lensOn_lawful T).set_get q' g' hg1).symm
                    _ = (G.lensOn T).set ((G.lensOn T).set q' g) g' :=
                        ((G.lensOn_lawful T).set_set q' g g').symm
                    _ = q₀ := by rw [hs1]
                · simp
            · intro h; exact absurd (Finset.mem_univ _) h
          have hlhs : (F.permAt T σ * E_s) p' q = envInsert P k κ S isC p' q₀ := by
            by_cases hp'pres : ∀ i ∈ T, ((F.lens i).get p').isSome = true
            · set h : T → TC.Dat k := fun i => ((F.lens i.1).get p').get (hp'pres i.1 i.2)
              have hFp' : (F.lensOn T).get p' = some h :=
                F.lensOn_get_eq_some_iff.mpr fun i => (Option.some_get (hp'pres i.1 i.2)).symm
              set p₀ : AuxEnv P k κ := (F.lensOn T).set p' (fun i => h (σ i))
              rw [Matrix.mul_apply, Finset.sum_eq_single p₀]
              · simp only [E_s, Matrix.of_apply, hqs, ↓reduceIte]
                have hset_p₀ : (F.lensOn T).set p' (fun i => h (σ i)) = p₀ := rfl
                rw [SiteFamily.permAt, TC.Lens.op_apply,
                  (TC.Lens.link_eq_some_iff (F.lensOn_lawful T)).mpr ⟨hFp', hset_p₀⟩,
                  Option.elim_some, SiteFamily.wordMat_apply]
                have heq_fn : h ∘ ⇑σ = fun i => h (σ i) := rfl
                rw [if_pos heq_fn, one_mul]
                have hGset := hG_set q g' hpres
                have hFset := hF_set p' (fun i => h (σ i)) hp'pres
                have hq0_s : q₀.1.1 = s.1 := congrArg Subtype.val hq₀_fst
                have hq_s : q.1.1 = s.1 := congrArg Subtype.val hqs
                have hq_get : ∀ (s' : Fin P.L) (hs' : s' ∈ T),
                    (freshLens P isC' s').option.get (q.2.2 ⟨s', fun he => hsT (by rw [← hq_s, ← he]; exact hs')⟩) =
                      some (g ⟨s', hs'⟩) := fun s' hs' => by
                  have hne : s' ≠ q.1.1 := fun he => hsT (by rw [← hq_s, ← he]; exact hs')
                  have hget := (Option.some_get (hpres s' hs')).symm
                  have hget' : ∀ (d : Decidable (s' = q.1.1)),
                      @dite _ (s' = q.1.1) d (fun _ => none)
                        (fun h => (freshLens P isC' s').option.get (q.2.2 ⟨s', h⟩)) =
                        some (g ⟨s', hs'⟩) →
                      (freshLens P isC' s').option.get (q.2.2 ⟨s', hne⟩) = some (g ⟨s', hs'⟩) := by
                    intro d hd; cases d with
                    | isTrue h => exact absurd h hne
                    | isFalse _ => exact hd
                  exact hget' _ hget
                have hp'_get : ∀ (s' : Fin P.L) (hs' : s' ∈ T),
                    (freshLens P isC' s').option.get (p'.2 s') = some (h ⟨s', hs'⟩) :=
                  fun s' hs' => (Option.some_get (hp'pres s' hs')).symm
                simp only [envInsert, Matrix.of_apply]
                by_cases hcond : p'.1.2 = q₀.2.1.1 ∧
                    p'.2 q₀.1.1 = some (slotLab P q₀.1.1 (tagMk isC q₀.2.1.2 p'.1.1)) ∧
                    ∀ (s' : Fin P.L) (hs' : s' ≠ q₀.1.1), p'.2 s' = q₀.2.2 ⟨s', hs'⟩
                · rw [if_pos hcond, if_pos]
                  have hhh : h = g' := funext fun ⟨s', hs'⟩ => by
                    have hne_q0 : s' ≠ q₀.1.1 := fun he => hsT (by rw [← hq0_s, ← he]; exact hs')
                    have hne_q : s' ≠ q.1.1 := fun he => hsT (by rw [← hq_s, ← he]; exact hs')
                    have he := hcond.2.2 s' hne_q0
                    have hget1 := congrArg (freshLens P isC' s').option.get he
                    have hget_r : (freshLens P isC' s').option.get (q₀.2.2 ⟨s', hne_q0⟩) =
                        some (g' ⟨s', hs'⟩) := by
                      have := hGset.2.2 s' hne_q
                      rw [show q₀.2.2 ⟨s', hne_q0⟩ =
                        (if hmem : s' ∈ T then (freshLens P isC' s').option.set (q.2.2 ⟨s', hne_q⟩) (g' ⟨s', hmem⟩)
                        else q.2.2 ⟨s', hne_q⟩) from this, dif_pos hs',
                        ((slotTagLens_lawful P (by cases isC'; exact tagPOutLens_lawful; exact tagCOutLens_lawful) s').option).get_set, hq_get s' hs', Option.map_some]
                    exact Option.some.inj ((hp'_get s' hs').symm.trans (hget1.trans hget_r))
                  have hσh : (fun i => h (σ i)) = g := funext fun i => by rw [hhh]; simp [g']
                  refine ⟨by rw [hFset.1, ← hGset.2.1]; exact hcond.1,
                    by rw [hFset.1, hFset.2 q.1.1, dif_neg (by rw [hq_s]; exact hsT)]
                       have hc2 := hcond.2.1
                       rw [hGset.2.1] at hc2
                       have hqq : q₀.1.1 = q.1.1 := hq0_s.trans hq_s.symm
                       rwa [hqq] at hc2,
                    fun s' hs' => ?_⟩
                  have hne_q0 : s' ≠ q₀.1.1 := by rw [hq0_s, ← hq_s]; exact hs'
                  have he := hcond.2.2 s' hne_q0
                  have hgr := hGset.2.2 s' hs'
                  rw [hFset.2 s', he, show q₀.2.2 ⟨s', hne_q0⟩ = _ from hgr]
                  by_cases hmem : s' ∈ T
                  · simp only [hmem, dite_true]
                    rw [((slotTagLens_lawful P (by cases isC'; exact tagPOutLens_lawful; exact tagCOutLens_lawful) s').option).set_set, congrFun hσh ⟨s', hmem⟩]
                    exact ((slotTagLens_lawful P (by cases isC'; exact tagPOutLens_lawful; exact tagCOutLens_lawful) s').option).set_get _ _ (hq_get s' hmem)
                  · simp [hmem]
                · rw [if_neg hcond, if_neg]
                  intro hcond0
                  apply hcond
                  have hhh : (fun i => h (σ i)) = g := funext fun ⟨s', hs'⟩ => by
                    have hne_q : s' ≠ q.1.1 := fun he => hsT (by rw [← hq_s, ← he]; exact hs')
                    have he := hcond0.2.2 s' hne_q
                    have hget1 := congrArg (freshLens P isC' s').option.get he
                    have hget_l : (freshLens P isC' s').option.get (p₀.2 s') =
                        some (h (σ ⟨s', hs'⟩)) := by
                      rw [hFset.2 s', dif_pos hs', ((slotTagLens_lawful P (by cases isC'; exact tagPOutLens_lawful; exact tagCOutLens_lawful) s').option).get_set,
                        hp'_get s' hs', Option.map_some]
                    exact Option.some.inj (hget_l.symm.trans (hget1.trans (hq_get s' hs')))
                  have hh_eq : h = g' := funext fun i => by
                    have := congrFun hhh (σ.symm i); simpa [g'] using this
                  refine ⟨by rw [← hFset.1, hGset.2.1]; exact hcond0.1,
                    by rw [← hFset.1, hGset.2.1, hq0_s, ← hq_s]
                       have := hcond0.2.1
                       rwa [hFset.2 q.1.1, dif_neg (by rw [hq_s]; exact hsT)] at this,
                    fun s' hs' => ?_⟩
                  have hsq : s' ≠ q.1.1 := by rw [hq_s, ← hq0_s]; exact hs'
                  have he := hcond0.2.2 s' hsq
                  rw [hFset.2 s'] at he
                  have hgr := hGset.2.2 s' hsq
                  rw [show q₀.2.2 ⟨s', hs'⟩ = _ from hgr]
                  by_cases hmem : s' ∈ T
                  · simp only [hmem, dite_true] at he ⊢
                    rw [← he, ((slotTagLens_lawful P (by cases isC'; exact tagPOutLens_lawful; exact tagCOutLens_lawful) s').option).set_set]
                    have hpeq := hp'_get s' hmem
                    rw [hh_eq] at hpeq
                    exact (((slotTagLens_lawful P (by cases isC'; exact tagPOutLens_lawful; exact tagCOutLens_lawful) s').option).set_get _ _ hpeq).symm
                  · simpa [hmem] using he
              · intro p _ hp
                rw [SiteFamily.permAt, TC.Lens.op_apply]
                cases hl : (F.lensOn T).link p' p with
                | none => simp
                | some pr =>
                  obtain ⟨hg1, hs1⟩ := (TC.Lens.link_eq_some_iff (F.lensOn_lawful T)).mp hl
                  have hp1 : pr.1 = h := Option.some.inj (hg1.symm.trans hFp')
                  rw [Option.elim_some, SiteFamily.wordMat_apply]
                  split_ifs with hσ
                  · exfalso; apply hp
                    have hpr2 : pr.2 = fun i => h (σ i) := hσ.symm.trans (by rw [hp1]; rfl)
                    rw [← hs1, hpr2]
                  · simp
              · intro h; exact absurd (Finset.mem_univ _) h
            · have hFp' : (F.lensOn T).get p' = none := by simp [SiteFamily.lensOn, hp'pres]
              have hl : (F.permAt T σ * E_s) p' q = 0 := by
                rw [Matrix.mul_apply]
                refine Finset.sum_eq_zero fun p _ => ?_
                rw [SiteFamily.permAt, TC.Lens.op_apply,
                  TC.Lens.link_of_get_left_eq_none hFp', Option.elim_none, zero_mul]
              rw [hl]; symm
              simp only [envInsert, Matrix.of_apply]
              refine if_neg fun hcond => hp'pres fun i hiT => ?_
              have hq0_s : q₀.1.1 = s.1 := congrArg Subtype.val hq₀_fst
              have hq_s : q.1.1 = s.1 := congrArg Subtype.val hqs
              have hne : i ≠ q₀.1.1 := fun heq => hsT (by rw [← hq0_s, ← heq]; exact hiT)
              have hq_ne : i ≠ q.1.1 := fun heq => hsT (by rw [← hq_s, ← heq]; exact hiT)
              have he := hcond.2.2 i hne
              have hgr := (hG_set q g' hpres).2.2 i hq_ne
              have hl_opt : (freshLens (k := k) (κ := κ) P isC' i).option.Lawful :=
                (slotTagLens_lawful P
                  (by cases isC'
                      · exact tagPOutLens_lawful (k := k) (κ := κ)
                      · exact tagCOutLens_lawful (k := k) (κ := κ)) i).option
              change ((freshLens P isC' i).option.get (p'.2 i)).isSome = true
              rw [he, show q₀.2.2 ⟨i, hne⟩ = _ from hgr, dif_pos hiT, hl_opt.get_set]
              have hq_get : (freshLens P isC' i).option.get (q.2.2 ⟨i, hq_ne⟩) =
                  some (g ⟨i, hiT⟩) := by
                have hget := (Option.some_get (hpres i hiT)).symm
                have hget' : ∀ (d : Decidable (i = q.1.1)),
                    @dite _ (i = q.1.1) d (fun _ => none)
                      (fun h => (freshLens P isC' i).option.get (q.2.2 ⟨i, h⟩)) =
                      some (g ⟨i, hiT⟩) →
                    (freshLens P isC' i).option.get (q.2.2 ⟨i, hq_ne⟩) = some (g ⟨i, hiT⟩) := by
                  intro d hd; cases d with
                  | isTrue h => exact absurd h hq_ne
                  | isFalse _ => exact hd
                exact hget' _ hget
              rw [hq_get]; rfl
          rw [hlhs, hrhs]
        · have hGq : (G.lensOn T).get q = none := by simp [SiteFamily.lensOn, hpres]
          rw [Matrix.mul_apply, Matrix.mul_apply]
          have hl : ∑ p : AuxEnv P k κ, F.permAt T σ p' p * E_s p q = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            by_cases hE : E_s p q = 0
            · simp [hE]
            · simp only [E_s, Matrix.of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hE
              obtain ⟨i, hiT, hni⟩ := G.lensOn_get_eq_none_iff.mp hGq
              have hi : i ≠ q.1.1 := fun heq => hsT (by rw [← congrArg Subtype.val hqs, ← heq]; exact hiT)
              have hne_s : envInsert P k κ S isC p q ≠ 0 := hE.2
              simp only [envInsert, Matrix.of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hne_s
              have hniF : (F.lens i).get p = none := by
                change (freshLens P isC' i).option.get (p.2 i) = none
                rw [hne_s.1.2.2 i hi]
                simpa [G, holeFreshSites, holeFreshLens, hi] using hni
              rw [SiteFamily.permAt, TC.Lens.op_apply,
                TC.Lens.link_of_get_right_eq_none (F.lensOn_get_eq_none_iff.mpr ⟨i, hiT, hniF⟩),
                Option.elim_none, zero_mul]
          have hr : ∑ q' : EnvHoleIdx P k κ S, E_s p' q' * G.permAt T σ q' q = 0 := by
            refine Finset.sum_eq_zero fun q' _ => ?_
            rw [SiteFamily.permAt, TC.Lens.op_apply, TC.Lens.link_of_get_right_eq_none hGq,
              Option.elim_none, mul_zero]
          rw [hl, hr]
      · rw [Matrix.mul_apply, Matrix.mul_apply]
        have hl : ∑ p : AuxEnv P k κ, F.permAt T σ p' p * E_s p q = 0 :=
          Finset.sum_eq_zero fun p _ => by simp [E_s, hqs]
        have hr : ∑ q' : EnvHoleIdx P k κ S, E_s p' q' * G.permAt T σ q' q = 0 := by
          refine Finset.sum_eq_zero fun q' _ => ?_
          by_cases hq's : q'.1 = s
          · rw [SiteFamily.permAt, TC.Lens.op_apply]
            cases hlk : (G.lensOn T).link q' q with
            | none => simp
            | some pr =>
              exfalso
              have hs1 := ((TC.Lens.link_eq_some_iff (G.lensOn_lawful T)).mp hlk).2
              have hfst := holeFreshSites_lensOn_fst P S isC' T q' pr.2
              rw [hs1] at hfst
              exact hqs (hfst.trans hq's)
          · simp [E_s, hq's]
        rw [hl, hr]
  rw [SiteFamily.symProjAt_eq_sum, SiteFamily.symProjAt_eq_sum,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, hperm σ]

end LAppChangeOpsAux

/-- `auxFreshSites` has `Aux k` as an inert spectator: its sector projections are `1 ⊗ₖ G`. -/
theorem auxFreshSites_sectorProj_eq (isC t : Bool) (a : ℕ) (T : Finset (Fin P.L)) :
    (auxFreshSites P k κ isC).sectorProj t a T =
      (1 : CMatrix (Aux k)) ⊗ₖ (envFreshSites P k κ isC).sectorProj t a T := by
  have hN : (auxFreshSites P k κ isC).Nsym t (a + 1) T =
      (1 : CMatrix (Aux k)) ⊗ₖ (envFreshSites P k κ isC).Nsym t (a + 1) T := by
    rw [SiteFamily.Nsym_def, SiteFamily.Nsym_def]
    have hsum : ∀ (S' : Finset (Finset (Fin P.L))) (f : Finset (Fin P.L) → CMatrix (LowEnv P k κ)),
        (1 : CMatrix (Aux k)) ⊗ₖ ∑ x ∈ S', f x = ∑ x ∈ S', (1 : CMatrix (Aux k)) ⊗ₖ f x := by
      intro S' f
      ext ⟨a', e'⟩ ⟨a, e⟩
      simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [hsum]
    refine Finset.sum_congr rfl fun T' _ =>
      LAppChangeOpsAux.isFieldMap_snd (α := Aux k) (envFreshSites P k κ isC) t T'
  rw [SiteFamily.sectorProj_def, SiteFamily.sectorProj_def, hN,
    LAppChangeOpsAux.nullProj_one_kron ((envFreshSites P k κ isC).Nsym_isHermitian t (a + 1) T)]

/-- On `LowEnv`, `C`-fresh and `P`-fresh sector projections commute (for any twists, bounds and
slot sets, even overlapping ones). -/
theorem envFreshSites_sectorProj_commute_other_tag (t₁ t₂ : Bool) (a₁ a₂ : ℕ)
    (T₁ T₂ : Finset (Fin P.L)) :
    Commute ((envFreshSites P k κ true).sectorProj t₁ a₁ T₁)
      ((envFreshSites P k κ false).sectorProj t₂ a₂ T₂) := by
  refine LAppChangeOpsAux.sectorProj_commute_of_indep _ _ (fun i j => ?_) t₁ t₂ a₁ a₂ T₁ T₂
  by_cases h : i = j
  · subst h
    exact (LAppChangeOpsAux.freshLens_option_indep_other P i).pi i
  · exact TC.Lens.indep_pi_of_ne h _ _

/-- On `LowEnv`, sector projections on disjoint slot sets commute (any tags, twists, bounds). -/
theorem envFreshSites_sectorProj_commute_disjoint (isC₁ isC₂ t₁ t₂ : Bool) (a₁ a₂ : ℕ)
    {T₁ T₂ : Finset (Fin P.L)} (hdisj : Disjoint T₁ T₂) :
    Commute ((envFreshSites P k κ isC₁).sectorProj t₁ a₁ T₁)
      ((envFreshSites P k κ isC₂).sectorProj t₂ a₂ T₂) := by
  cases isC₁ <;> cases isC₂
  · exact (envFreshSites P k κ false).sectorProj_commute_nested t₁ t₂ a₁ a₂ (Or.inr hdisj)
  · exact (envFreshSites_sectorProj_commute_other_tag P t₂ t₁ a₂ a₁ T₂ T₁).symm
  · exact envFreshSites_sectorProj_commute_other_tag P t₁ t₂ a₁ a₂ T₁ T₂
  · exact (envFreshSites P k κ true).sectorProj_commute_nested t₁ t₂ a₁ a₂ (Or.inr hdisj)

/-- On `EnvHoleIdx`, `C`-fresh and `P`-fresh sector projections commute. -/
theorem holeFreshSites_sectorProj_commute_other_tag (S : Finset (Fin P.L)) (t₁ t₂ : Bool)
    (a₁ a₂ : ℕ) (T₁ T₂ : Finset (Fin P.L)) :
    Commute ((holeFreshSites P k κ S true).sectorProj t₁ a₁ T₁)
      ((holeFreshSites P k κ S false).sectorProj t₂ a₂ T₂) := by
  refine LAppChangeOpsAux.sectorProj_commute_of_indep _ _ (fun s₁ s₂ => ?_) t₁ t₂ a₁ a₂ T₁ T₂
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, xy, r⟩ w
    by_cases h2 : s₂ = s.1
    · simp [holeFreshSites, holeFreshLens, h2]
    · by_cases h1 : s₁ = s.1
      · simp [holeFreshSites, holeFreshLens, h1, h2]
      · simp only [holeFreshSites, holeFreshLens, h1, h2, dite_false]
        by_cases h : s₁ = s₂
        · subst h
          simpa [Function.update_self] using
            (LAppChangeOpsAux.freshLens_option_indep_other P s₁).get_left_set_right (r ⟨s₁, h1⟩) w
        · have hne : (⟨s₁, h1⟩ : {s' : Fin P.L // s' ≠ s.1}) ≠ ⟨s₂, h2⟩ :=
            fun heq => h (congrArg Subtype.val heq)
          simp [Function.update_of_ne hne]
  · rintro ⟨s, xy, r⟩ v
    by_cases h1 : s₁ = s.1
    · simp [holeFreshSites, holeFreshLens, h1]
    · by_cases h2 : s₂ = s.1
      · simp [holeFreshSites, holeFreshLens, h1, h2]
      · simp only [holeFreshSites, holeFreshLens, h1, h2, dite_false]
        by_cases h : s₁ = s₂
        · subst h
          simpa [Function.update_self] using
            (LAppChangeOpsAux.freshLens_option_indep_other P s₁).get_right_set_left (r ⟨s₁, h1⟩) v
        · have hne : (⟨s₂, h2⟩ : {s' : Fin P.L // s' ≠ s.1}) ≠ ⟨s₁, h1⟩ :=
            fun heq => h (congrArg Subtype.val heq).symm
          simp [Function.update_of_ne hne]
  · rintro ⟨s, xy, r⟩ v w
    by_cases h1 : s₁ = s.1
    · by_cases h2 : s₂ = s.1 <;> simp [holeFreshSites, holeFreshLens, h1, h2]
    · by_cases h2 : s₂ = s.1
      · simp [holeFreshSites, holeFreshLens, h1, h2]
      · simp only [holeFreshSites, holeFreshLens, h1, h2, dite_false]
        refine congrArg (fun r' => (⟨s, xy, r'⟩ : EnvHoleIdx P k κ S)) ?_
        by_cases h : s₁ = s₂
        · subst h
          funext p
          by_cases hp : p = ⟨s₁, h1⟩
          · subst hp
            simpa [Function.update_self] using
              (LAppChangeOpsAux.freshLens_option_indep_other P s₁).set_comm (r ⟨s₁, h1⟩) v w
          · simp [Function.update_of_ne hp]
        · have hne : (⟨s₁, h1⟩ : {s' : Fin P.L // s' ≠ s.1}) ≠ ⟨s₂, h2⟩ :=
            fun heq => h (congrArg Subtype.val heq)
          simp only [Function.update_of_ne hne, Function.update_of_ne hne.symm]
          exact Function.update_comm hne.symm _ _ _

theorem holeSwap_commute_sectorProj (S : Finset (Fin P.L)) (isC t : Bool) (a : ℕ)
    (T : Finset (Fin P.L)) :
    Commute (holeSwap P k κ S) ((holeFreshSites P k κ S isC).sectorProj t a T) := by
  let π : EnvHoleIdx P k κ S ≃ EnvHoleIdx P k κ S :=
    { toFun := fun q => ⟨q.1, (q.2.1.2, q.2.1.1), q.2.2⟩
      invFun := fun q => ⟨q.1, (q.2.1.2, q.2.1.1), q.2.2⟩
      left_inv := fun ⟨s, ⟨x, y⟩, r⟩ => rfl
      right_inv := fun ⟨s, ⟨x, y⟩, r⟩ => rfl }
  have hQ : holeSwap P k κ S = (1 : CMatrix (EnvHoleIdx P k κ S)).submatrix id π := by
    ext q' q; simp [holeSwap, Matrix.submatrix_apply, Matrix.one_apply, π]
  rw [hQ]
  refine LAppChangeOpsAux.sectorProj_commute_of_bij_fieldMap _ π ⟨?_, ?_⟩ t a T
  · rintro s' ⟨s, ⟨x, y⟩, r⟩; by_cases h : s' = s.1 <;> simp [holeFreshSites, holeFreshLens, π, h]
  · rintro s' ⟨s, ⟨x, y⟩, r⟩ v; by_cases h : s' = s.1 <;> simp [holeFreshSites, holeFreshLens, π, h]

theorem holeColorProj_commute_sectorProj (S : Finset (Fin P.L)) (col : Fin P.L → Bool)
    (want isC t : Bool) (a : ℕ) (T : Finset (Fin P.L)) :
    Commute (holeColorProj P k κ S col want) ((holeFreshSites P k κ S isC).sectorProj t a T) := by
  have hN : Commute (holeColorProj P k κ S col want)
      ((holeFreshSites P k κ S isC).Nsym t (a + 1) T) := by
    rw [SiteFamily.Nsym_def]
    refine Commute.sum_right _ _ _ fun T' _ => ?_
    change holeColorProj P k κ S col want * (holeFreshSites P k κ S isC).symProjAt t T' =
      (holeFreshSites P k κ S isC).symProjAt t T' * holeColorProj P k κ S col want
    ext q' q
    rw [holeColorProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [SiteFamily.symProjAt, TC.Lens.op_apply]
    cases hl : ((holeFreshSites P k κ S isC).lensOn T').link q' q with
    | none => simp
    | some pr =>
      have hs := ((TC.Lens.link_eq_some_iff ((holeFreshSites P k κ S isC).lensOn_lawful T')).mp hl).2
      have hfst := LAppChangeOpsAux.holeFreshSites_lensOn_fst P S isC T' q' pr.2
      rw [hs] at hfst
      simp [hfst, mul_comm]
  exact nullProj_commute hN.symm |>.symm

theorem holeAuxOp_commute_sectorProj (S : Finset (Fin P.L)) (M : CMatrix (TC.Dat k))
    (isC t : Bool) (a : ℕ) (T : Finset (Fin P.L)) :
    Commute (holeAuxOp P k κ S M) ((holeFreshSites P k κ S isC).sectorProj t a T) := by
  rw [← LAppChangeOpsAux.holeAuxLens_op_eq]
  exact (holeFreshSites P k κ S isC).commute_op_sectorProj
    (LAppChangeOpsAux.holeAuxLens_lawful P S)
    (fun s' _ => LAppChangeOpsAux.holeAuxLens_indep P S isC s') M t a

theorem auxSwap_commute_sectorProj (isC t : Bool) (a : ℕ) (T : Finset (Fin P.L)) :
    Commute (auxSwap P k κ) ((auxFreshSites P k κ isC).sectorProj t a T) := by
  let π : AuxEnv P k κ ≃ AuxEnv P k κ :=
    { toFun := fun p => ((p.1.2, p.1.1), p.2)
      invFun := fun p => ((p.1.2, p.1.1), p.2)
      left_inv := fun ⟨⟨x, y⟩, e⟩ => rfl
      right_inv := fun ⟨⟨x, y⟩, e⟩ => rfl }
  have hQ : auxSwap P k κ = (1 : CMatrix (AuxEnv P k κ)).submatrix id π := by
    ext p' p; simp [auxSwap, Matrix.submatrix_apply, Matrix.one_apply, π]
  rw [hQ]
  refine LAppChangeOpsAux.sectorProj_commute_of_bij_fieldMap _ π ⟨?_, ?_⟩ t a T
  · rintro s' ⟨⟨x, y⟩, e⟩; simp [auxFreshSites, envFreshSites, TC.Lens.snd, π]
  · rintro s' ⟨⟨x, y⟩, e⟩ v; rfl

theorem auxFilter_commute_sectorProj (M : CMatrix (TC.Dat k)) (isC t : Bool) (a : ℕ)
    (T : Finset (Fin P.L)) :
    Commute (auxFilter P k κ M) ((auxFreshSites P k κ isC).sectorProj t a T) := by
  rw [auxFreshSites_sectorProj_eq, auxFilter]
  change (((1 : CMatrix (TC.Dat k)) ⊗ₖ Mᵀ) ⊗ₖ 1) * (1 ⊗ₖ _) =
    (1 ⊗ₖ _) * (((1 : CMatrix (TC.Dat k)) ⊗ₖ Mᵀ) ⊗ₖ 1)
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Converting `Set.MapsTo` between sectors into left-absorption by the target `sectorProj`. -/
theorem sectorProj_mul_eq_of_mapsTo {Ω Ω' ι V : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype Ω'] [DecidableEq Ω'] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {F : SiteFamily Ω ι V} {F' : SiteFamily Ω' ι V}
    {t : Bool} {a a' : ℕ} {sites sites' : Finset ι} {X : Matrix Ω' Ω ℂ}
    (h : Set.MapsTo (Matrix.toEuclideanLin X) (F.sector t a sites) (F'.sector t a' sites')) :
    F'.sectorProj t a' sites' * (X * F.sectorProj t a sites) = X * F.sectorProj t a sites := by
  apply Matrix.ext_of_mulVec_single
  intro i
  let v : EuclideanSpace ℂ Ω := WithLp.toLp 2 (Pi.single i 1)
  have hmem : Matrix.toEuclideanLin (F.sectorProj t a sites) v ∈ F.sector t a sites := by
    rw [← F.range_sectorProj]; exact ⟨v, rfl⟩
  have hmem' := h hmem
  have hfix := (F'.mem_sector_iff_sectorProj t a' sites' _).mp hmem'
  funext j
  have h1 := congrFun hfix j
  simp only [v, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] at h1
  simpa [Matrix.mulVec_single_one] using h1

/-- **`[L6b]` insertion on `envInsert`:** inserting a Bell pair on `S` raises the first row
(column) of the `isC`-fresh sites on `S` by at most `1`. -/
theorem envInsert_mapsTo_same (S : Finset (Fin P.L)) (isC t : Bool) (a : ℕ) :
    Set.MapsTo (Matrix.toEuclideanLin (envInsert P k κ S isC))
      ((holeFreshSites P k κ S isC).sector t a S)
      ((auxFreshSites P k κ isC).sector t (a + 1) S) := by
  intro ψ hψ
  rw [LAppChangeOpsAux.envInsert_eq_sum_blocks, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun U _ => ?_
  set hUS : U.1 ⊆ S := Finset.mem_powerset.mp U.2
  rw [SiteFamily.mem_sector_iff_sectorProj]
  have hψ_fix : (holeFreshSites P k κ S isC).sectorProj t a S *ᵥ WithLp.ofLp ψ = WithLp.ofLp ψ :=
    ((holeFreshSites P k κ S isC).mem_sector_iff_sectorProj t a S ψ).mp hψ
  have hR_fix : (holeSitesE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)).sectorProj t a Finset.univ *ᵥ
      ((LAppChangeOpsAux.Rhole (k := k) P S isC U.1 hUS)ᴴ *ᵥ WithLp.ofLp ψ) =
      (LAppChangeOpsAux.Rhole (k := k) P S isC U.1 hUS)ᴴ *ᵥ WithLp.ofLp ψ := by
    have hconj := congrArg Matrix.conjTranspose (LAppChangeOpsAux.sectorProj_mul_Rhole (k := k) (κ := κ) P S isC t a hUS)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      ((holeFreshSites P k κ S isC).sectorProj_isHermitian t a S).eq,
      ((holeSitesE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)).sectorProj_isHermitian t a Finset.univ).eq] at hconj
    rw [Matrix.mulVec_mulVec, ← hconj, ← Matrix.mulVec_mulVec, hψ_fix]
  have hins := sectorProj_mul_eq_of_mapsTo (insertVE_mapsTo ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1) t a)
  set R_f := LAppChangeOpsAux.Rfull (k := k) (κ := κ) P S isC U.1
  set R_h := LAppChangeOpsAux.Rhole (k := k) (κ := κ) P S isC U.1 hUS
  set V := insertVE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)
  set Pf := (fullSitesE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)).sectorProj t (a + 1) Finset.univ
  set Ph := (holeSitesE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)).sectorProj t a Finset.univ
  change (auxFreshSites P k κ isC).sectorProj t (a + 1) S *ᵥ ((R_f * V * R_hᴴ) *ᵥ WithLp.ofLp ψ) =
    (R_f * V * R_hᴴ) *ᵥ WithLp.ofLp ψ
  calc (auxFreshSites P k κ isC).sectorProj t (a + 1) S *ᵥ ((R_f * V * R_hᴴ) *ᵥ WithLp.ofLp ψ)
      = ((auxFreshSites P k κ isC).sectorProj t (a + 1) S * R_f) *ᵥ (V *ᵥ (R_hᴴ *ᵥ WithLp.ofLp ψ)) := by
        simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = R_f *ᵥ (Pf *ᵥ (V *ᵥ (Ph *ᵥ (R_hᴴ *ᵥ WithLp.ofLp ψ)))) := by
        rw [LAppChangeOpsAux.sectorProj_mul_Rfull (k := k) (κ := κ) P S isC t (a + 1) hUS, ← Matrix.mulVec_mulVec, hR_fix]
    _ = R_f *ᵥ ((Pf * (V * Ph)) *ᵥ (R_hᴴ *ᵥ WithLp.ofLp ψ)) := by
        simp only [← Matrix.mulVec_mulVec]
    _ = R_f *ᵥ (V *ᵥ (Ph *ᵥ (R_hᴴ *ᵥ WithLp.ofLp ψ))) := by
        rw [hins]; simp only [← Matrix.mulVec_mulVec]
    _ = (R_f * V * R_hᴴ) *ᵥ WithLp.ofLp ψ := by
        rw [hR_fix]; simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **`[L6b]` deletion on `envInsertᴴ`:** contracting a Bell pair on `S` does not increase the
first row (column) of the `isC`-fresh sites on `S`. -/
theorem envInsert_conjTranspose_mapsTo_same (S : Finset (Fin P.L)) (isC t : Bool) (a : ℕ) :
    Set.MapsTo (Matrix.toEuclideanLin (envInsert P k κ S isC)ᴴ)
      ((auxFreshSites P k κ isC).sector t a S)
      ((holeFreshSites P k κ S isC).sector t a S) := by
  intro ψ hψ
  rw [LAppChangeOpsAux.envInsert_eq_sum_blocks, Matrix.conjTranspose_sum, map_sum,
    LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun U _ => ?_
  set hUS : U.1 ⊆ S := Finset.mem_powerset.mp U.2
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    SiteFamily.mem_sector_iff_sectorProj]
  have hψ_fix : (auxFreshSites P k κ isC).sectorProj t a S *ᵥ WithLp.ofLp ψ = WithLp.ofLp ψ :=
    ((auxFreshSites P k κ isC).mem_sector_iff_sectorProj t a S ψ).mp hψ
  have hR_fix : (fullSitesE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)).sectorProj t a Finset.univ *ᵥ
      ((LAppChangeOpsAux.Rfull (k := k) P S isC U.1)ᴴ *ᵥ WithLp.ofLp ψ) =
      (LAppChangeOpsAux.Rfull (k := k) P S isC U.1)ᴴ *ᵥ WithLp.ofLp ψ := by
    have hconj := congrArg Matrix.conjTranspose (LAppChangeOpsAux.sectorProj_mul_Rfull (k := k) (κ := κ) P S isC t a hUS)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      ((auxFreshSites P k κ isC).sectorProj_isHermitian t a S).eq,
      ((fullSitesE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)).sectorProj_isHermitian t a Finset.univ).eq] at hconj
    rw [Matrix.mulVec_mulVec, ← hconj, ← Matrix.mulVec_mulVec, hψ_fix]
  have hdel := sectorProj_mul_eq_of_mapsTo (insertVE_conjTranspose_mapsTo ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1) t a)
  set R_f := LAppChangeOpsAux.Rfull (k := k) (κ := κ) P S isC U.1
  set R_h := LAppChangeOpsAux.Rhole (k := k) (κ := κ) P S isC U.1 hUS
  set V := insertVE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)
  set Pf := (fullSitesE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)).sectorProj t a Finset.univ
  set Ph := (holeSitesE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)).sectorProj t a Finset.univ
  change (holeFreshSites P k κ S isC).sectorProj t a S *ᵥ ((R_h * (Vᴴ * R_fᴴ)) *ᵥ WithLp.ofLp ψ) =
    (R_h * (Vᴴ * R_fᴴ)) *ᵥ WithLp.ofLp ψ
  calc (holeFreshSites P k κ S isC).sectorProj t a S *ᵥ ((R_h * (Vᴴ * R_fᴴ)) *ᵥ WithLp.ofLp ψ)
      = ((holeFreshSites P k κ S isC).sectorProj t a S * R_h) *ᵥ (Vᴴ *ᵥ (R_fᴴ *ᵥ WithLp.ofLp ψ)) := by
        simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = R_h *ᵥ (Ph *ᵥ (Vᴴ *ᵥ (Pf *ᵥ (R_fᴴ *ᵥ WithLp.ofLp ψ)))) := by
        rw [LAppChangeOpsAux.sectorProj_mul_Rhole (k := k) (κ := κ) P S isC t a hUS, ← Matrix.mulVec_mulVec, hR_fix]
    _ = R_h *ᵥ ((Ph * (Vᴴ * Pf)) *ᵥ (R_fᴴ *ᵥ WithLp.ofLp ψ)) := by
        simp only [← Matrix.mulVec_mulVec]
    _ = R_h *ᵥ (Vᴴ *ᵥ (Pf *ᵥ (R_fᴴ *ᵥ WithLp.ofLp ψ))) := by
        rw [hdel]; simp only [← Matrix.mulVec_mulVec]
    _ = (R_h * (Vᴴ * R_fᴴ)) *ᵥ WithLp.ofLp ψ := by
        rw [hR_fix]; simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- `envInsert S isC` intertwines the (anti)symmetrizers of the opposite tag `!isC` on any slot
set `T` (so it preserves every `!isC` sector). -/
theorem symProjAt_mul_envInsert_other_tag (S : Finset (Fin P.L)) (isC t : Bool)
    (T : Finset (Fin P.L)) :
    (auxFreshSites P k κ (!isC)).symProjAt t T * envInsert P k κ S isC =
      envInsert P k κ S isC * (holeFreshSites P k κ S (!isC)).symProjAt t T := by
  have hsum : envInsert P k κ S isC =
      ∑ s : ↥S, Matrix.of fun p q => if q.1 = s then envInsert P k κ S isC p q else 0 := by
    ext p q
    rw [Matrix.sum_apply, Finset.sum_eq_single q.1]
    · simp
    · intro s _ hs; simp [hs.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun s _ =>
    LAppChangeOpsAux.symProjAt_mul_envInsertAt P S isC (!isC) t T s (Or.inr rfl)

/-- `envInsert S isC` intertwines the (anti)symmetrizers of any slot set `T` disjoint from `S`
(so it preserves every sector of the other box). -/
theorem symProjAt_mul_envInsert_disjoint (S : Finset (Fin P.L)) (isC isC' t : Bool)
    {T : Finset (Fin P.L)} (hdisj : Disjoint T S) :
    (auxFreshSites P k κ isC').symProjAt t T * envInsert P k κ S isC =
      envInsert P k κ S isC * (holeFreshSites P k κ S isC').symProjAt t T := by
  have hsum : envInsert P k κ S isC =
      ∑ s : ↥S, Matrix.of fun p q => if q.1 = s then envInsert P k κ S isC p q else 0 := by
    ext p q
    rw [Matrix.sum_apply, Finset.sum_eq_single q.1]
    · simp
    · intro s _ hs; simp [hs.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun s _ =>
    LAppChangeOpsAux.symProjAt_mul_envInsertAt P S isC isC' t T s
      (Or.inl (Finset.disjoint_right.mp hdisj s.2))

theorem envInsert_mapsTo_other_tag (S : Finset (Fin P.L)) (isC t : Bool) (a : ℕ)
    (T : Finset (Fin P.L)) :
    Set.MapsTo (Matrix.toEuclideanLin (envInsert P k κ S isC))
      ((holeFreshSites P k κ S (!isC)).sector t a T)
      ((auxFreshSites P k κ (!isC)).sector t a T) :=
  (holeFreshSites P k κ S (!isC)).contract_mapsTo_sector (auxFreshSites P k κ (!isC))
    (Finset.Subset.refl _) fun T' _ _ => symProjAt_mul_envInsert_other_tag P S isC t T'

theorem envInsert_mapsTo_disjoint (S : Finset (Fin P.L)) (isC isC' t : Bool) (a : ℕ)
    {T : Finset (Fin P.L)} (hdisj : Disjoint T S) :
    Set.MapsTo (Matrix.toEuclideanLin (envInsert P k κ S isC))
      ((holeFreshSites P k κ S isC').sector t a T)
      ((auxFreshSites P k κ isC').sector t a T) :=
  (holeFreshSites P k κ S isC').contract_mapsTo_sector (auxFreshSites P k κ isC')
    (Finset.Subset.refl _) fun _ hT' _ =>
      symProjAt_mul_envInsert_disjoint P S isC isC' t (Finset.disjoint_of_subset_left hT' hdisj)

theorem envInsert_conjTranspose_mapsTo_other_tag (S : Finset (Fin P.L)) (isC t : Bool) (a : ℕ)
    (T : Finset (Fin P.L)) :
    Set.MapsTo (Matrix.toEuclideanLin (envInsert P k κ S isC)ᴴ)
      ((auxFreshSites P k κ (!isC)).sector t a T)
      ((holeFreshSites P k κ S (!isC)).sector t a T) := by
  refine (auxFreshSites P k κ (!isC)).contract_mapsTo_sector (holeFreshSites P k κ S (!isC))
    (Finset.Subset.refl _) fun T' _ _ => ?_
  have h := congrArg Matrix.conjTranspose
    (symProjAt_mul_envInsert_other_tag (k := k) (κ := κ) P S isC t T')
  simpa only [Matrix.conjTranspose_mul, (SiteFamily.symProjAt_isHermitian _ t T').eq] using h.symm

theorem envInsert_conjTranspose_mapsTo_disjoint (S : Finset (Fin P.L)) (isC isC' t : Bool) (a : ℕ)
    {T : Finset (Fin P.L)} (hdisj : Disjoint T S) :
    Set.MapsTo (Matrix.toEuclideanLin (envInsert P k κ S isC)ᴴ)
      ((auxFreshSites P k κ isC').sector t a T)
      ((holeFreshSites P k κ S isC').sector t a T) := by
  refine (auxFreshSites P k κ isC').contract_mapsTo_sector (holeFreshSites P k κ S isC')
    (Finset.Subset.refl _) fun T' hT' _ => ?_
  have h := congrArg Matrix.conjTranspose
    (symProjAt_mul_envInsert_disjoint (k := k) (κ := κ) P S isC isC' t
      (Finset.disjoint_of_subset_left hT' hdisj))
  simpa only [Matrix.conjTranspose_mul, (SiteFamily.symProjAt_isHermitian _ t T').eq] using h.symm

/-- `Vᴴ V - 1` raises the `isC`-fresh first row (column) on `S` by at most `1`. -/
theorem envInsert_gram_sub_one_mapsTo_same (S : Finset (Fin P.L)) (isC t : Bool) (a : ℕ) :
    Set.MapsTo (Matrix.toEuclideanLin ((envInsert P k κ S isC)ᴴ * envInsert P k κ S isC - 1))
      ((holeFreshSites P k κ S isC).sector t a S)
      ((holeFreshSites P k κ S isC).sector t (a + 1) S) := by
  intro ψ hψ
  have h1 : Matrix.toEuclideanLin ((envInsert P k κ S isC)ᴴ * envInsert P k κ S isC) ψ ∈
      (holeFreshSites P k κ S isC).sector t (a + 1) S := by
    have hmul : Matrix.toEuclideanLin ((envInsert P k κ S isC)ᴴ * envInsert P k κ S isC) ψ =
        Matrix.toEuclideanLin (envInsert P k κ S isC)ᴴ
          (Matrix.toEuclideanLin (envInsert P k κ S isC) ψ) := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hmul]
    exact envInsert_conjTranspose_mapsTo_same P S isC t (a + 1)
      (envInsert_mapsTo_same P S isC t a hψ)
  have h2 : Matrix.toEuclideanLin (1 : CMatrix (EnvHoleIdx P k κ S)) ψ ∈
      (holeFreshSites P k κ S isC).sector t (a + 1) S := by
    simpa only [Matrix.toLpLin_apply, Matrix.one_mulVec, WithLp.toLp_ofLp] using
      (holeFreshSites P k κ S isC).sector_mono t (Nat.le_succ a) (Finset.Subset.refl _) hψ
  rw [map_sub]
  exact Submodule.sub_mem _ h1 h2

/-- `Vᴴ V - 1` preserves every `!isC` sector and every sector on slots disjoint from `S`. -/
theorem envInsert_gram_sub_one_mapsTo_other_tag (S : Finset (Fin P.L)) (isC t : Bool) (a : ℕ)
    (T : Finset (Fin P.L)) :
    Set.MapsTo (Matrix.toEuclideanLin ((envInsert P k κ S isC)ᴴ * envInsert P k κ S isC - 1))
      ((holeFreshSites P k κ S (!isC)).sector t a T)
      ((holeFreshSites P k κ S (!isC)).sector t a T) := by
  intro ψ hψ
  have h1 : Matrix.toEuclideanLin ((envInsert P k κ S isC)ᴴ * envInsert P k κ S isC) ψ ∈
      (holeFreshSites P k κ S (!isC)).sector t a T := by
    have hmul : Matrix.toEuclideanLin ((envInsert P k κ S isC)ᴴ * envInsert P k κ S isC) ψ =
        Matrix.toEuclideanLin (envInsert P k κ S isC)ᴴ
          (Matrix.toEuclideanLin (envInsert P k κ S isC) ψ) := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hmul]
    exact envInsert_conjTranspose_mapsTo_other_tag P S isC t a T
      (envInsert_mapsTo_other_tag P S isC t a T hψ)
  have h2 : Matrix.toEuclideanLin (1 : CMatrix (EnvHoleIdx P k κ S)) ψ ∈
      (holeFreshSites P k κ S (!isC)).sector t a T := by
    simpa only [Matrix.toLpLin_apply, Matrix.one_mulVec, WithLp.toLp_ofLp] using hψ
  rw [map_sub]
  exact Submodule.sub_mem _ h1 h2

theorem envInsert_gram_sub_one_mapsTo_disjoint (S : Finset (Fin P.L)) (isC isC' t : Bool) (a : ℕ)
    {T : Finset (Fin P.L)} (hdisj : Disjoint T S) :
    Set.MapsTo (Matrix.toEuclideanLin ((envInsert P k κ S isC)ᴴ * envInsert P k κ S isC - 1))
      ((holeFreshSites P k κ S isC').sector t a T)
      ((holeFreshSites P k κ S isC').sector t a T) := by
  intro ψ hψ
  have h1 : Matrix.toEuclideanLin ((envInsert P k κ S isC)ᴴ * envInsert P k κ S isC) ψ ∈
      (holeFreshSites P k κ S isC').sector t a T := by
    have hmul : Matrix.toEuclideanLin ((envInsert P k κ S isC)ᴴ * envInsert P k κ S isC) ψ =
        Matrix.toEuclideanLin (envInsert P k κ S isC)ᴴ
          (Matrix.toEuclideanLin (envInsert P k κ S isC) ψ) := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hmul]
    exact envInsert_conjTranspose_mapsTo_disjoint P S isC isC' t a hdisj
      (envInsert_mapsTo_disjoint P S isC isC' t a hdisj hψ)
  have h2 : Matrix.toEuclideanLin (1 : CMatrix (EnvHoleIdx P k κ S)) ψ ∈
      (holeFreshSites P k κ S isC').sector t a T := by
    simpa only [Matrix.toLpLin_apply, Matrix.one_mulVec, WithLp.toLp_ofLp] using hψ
  rw [map_sub]
  exact Submodule.sub_mem _ h1 h2

end FreshSites

/-! ### L2 operator-norm bounds: rearrangement, crude bounds and `PortBound` transfer -/

section Norms

open scoped Matrix.Norms.L2Operator

namespace LAppChangeOpsAux

open scoped Matrix.Norms.L2Operator in
private theorem norm_le_one_of_conjTranspose_mul_eq_one {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {M : Matrix α β ℂ} (h : Mᴴ * M = 1) : ‖M‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖M.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 : ((‖M.toEuclideanLin x‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ (M.toEuclideanLin x) (M.toEuclideanLin x) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have h2 : ((‖x‖ ^ 2 : ℝ) : ℂ) = inner ℂ x x := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have heq : inner ℂ (M.toEuclideanLin x) (M.toEuclideanLin x) = inner ℂ x x := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct]
      change (M *ᵥ x.ofLp) ⬝ᵥ star (M *ᵥ x.ofLp) = x.ofLp ⬝ᵥ star x.ofLp
      rw [Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, h, Matrix.one_mulVec, dotProduct_comm]
    exact Complex.ofReal_injective (by rw [h1, h2, heq])
  change ‖M.toEuclideanLin x‖ ≤ ‖x‖
  nlinarith [norm_nonneg (M.toEuclideanLin x), norm_nonneg x]

open scoped Matrix.Norms.L2Operator in
private theorem norm_conjTranspose_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix α β ℂ) : ‖Mᴴ‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x => ?_
  set y := Mᴴ.toEuclideanLin x
  have hadj : inner ℂ y y = inner ℂ (M.toEuclideanLin y) x := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct]
    change (Mᴴ *ᵥ x.ofLp) ⬝ᵥ star y.ofLp = x.ofLp ⬝ᵥ star (M *ᵥ y.ofLp)
    rw [Matrix.star_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
  have hcs : ‖y‖ ^ 2 ≤ ‖M‖ * ‖y‖ * ‖x‖ := by
    calc ‖y‖ ^ 2 = (inner ℂ y y).re := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      _ = (inner ℂ (M.toEuclideanLin y) x).re := by rw [hadj]
      _ ≤ ‖inner ℂ (M.toEuclideanLin y) x‖ := Complex.re_le_norm _
      _ ≤ ‖M.toEuclideanLin y‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ (‖M‖ * ‖y‖) * ‖x‖ := mul_le_mul_of_nonneg_right (M.l2_opNorm_mulVec y) (norm_nonneg x)
  change ‖y‖ ≤ ‖M‖ * ‖x‖
  by_cases h0 : ‖y‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm h0)
    nlinarith

open scoped Matrix.Norms.L2Operator in
private theorem norm_sum_ortho_blocks_le {α β ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [DecidableEq ι] (I : Finset ι)
    (αU βU : ι → Type*) [∀ i, Fintype (αU i)] [∀ i, DecidableEq (αU i)]
    [∀ i, Fintype (βU i)] [∀ i, DecidableEq (βU i)]
    (L : ∀ i, Matrix α (αU i) ℂ) (R : ∀ i, Matrix β (βU i) ℂ)
    (M : ∀ i, Matrix (αU i) (βU i) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hL_diag : ∀ i ∈ I, (L i)ᴴ * L i = 1)
    (hL_off : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (L i)ᴴ * L j = 0)
    (hR_diag : ∀ i ∈ I, (R i)ᴴ * R i = 1)
    (hR_off : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (R i)ᴴ * R j = 0)
    (hM : ∀ i ∈ I, ‖M i‖ ≤ C) :
    ‖∑ i ∈ I, L i * M i * (R i)ᴴ‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  let w : ∀ i, EuclideanSpace ℂ (αU i) := fun i => (M i).toEuclideanLin ((R i)ᴴ.toEuclideanLin v)
  let u : ι → EuclideanSpace ℂ α := fun i => (L i).toEuclideanLin (w i)
  have hsum_eq : (∑ i ∈ I, L i * M i * (R i)ᴴ).toEuclideanLin v = ∑ i ∈ I, u i := by
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [u, w, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hL_orth : ‖∑ i ∈ I, u i‖ ^ 2 = ∑ i ∈ I, ‖w i‖ ^ 2 := by
    have hc : ((‖∑ i ∈ I, u i‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ I, ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ((‖∑ i ∈ I, u i‖ ^ 2 : ℝ) : ℂ) = inner ℂ (∑ i ∈ I, u i) (∑ j ∈ I, u j) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [h1, sum_inner]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · have hpair : inner ℂ (u i) (u i) = inner ℂ (w i) (w i) := by
          simp only [u, EuclideanSpace.inner_eq_star_dotProduct]
          change (L i *ᵥ (w i).ofLp) ⬝ᵥ star (L i *ᵥ (w i).ofLp) = (w i).ofLp ⬝ᵥ star (w i).ofLp
          rw [Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec, hL_diag i hi, Matrix.one_mulVec, dotProduct_comm]
        rw [hpair, inner_self_eq_norm_sq_to_K]; norm_cast
      · intro j hj hji
        simp only [u, EuclideanSpace.inner_eq_star_dotProduct]
        change (L j *ᵥ (w j).ofLp) ⬝ᵥ star (L i *ᵥ (w i).ofLp) = 0
        rw [Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, hL_off i hi j hj hji.symm, Matrix.zero_mulVec,
          dotProduct_zero]
      · intro h; exact absurd hi h
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using hc)
  have hR_bessel : ∑ i ∈ I, ‖(R i)ᴴ.toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    let P_R : CMatrix β := ∑ i ∈ I, R i * (R i)ᴴ
    have hPh : P_R.IsHermitian := by
      simp only [P_R, Matrix.IsHermitian, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    have hPp : P_R * P_R = P_R := by
      simp only [P_R, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Matrix.mul_sum, Finset.sum_eq_single i]
      · calc R i * (R i)ᴴ * (R i * (R i)ᴴ)
            = R i * ((R i)ᴴ * R i) * (R i)ᴴ := by simp only [Matrix.mul_assoc]
          _ = R i * (R i)ᴴ := by rw [hR_diag i hi, Matrix.mul_one]
      · intro j hj hji
        calc R i * (R i)ᴴ * (R j * (R j)ᴴ)
            = R i * ((R i)ᴴ * R j) * (R j)ᴴ := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hR_off i hi j hj hji.symm, Matrix.mul_zero, Matrix.zero_mul]
      · intro h; exact absurd hi h
    have heq : ∑ i ∈ I, ‖(R i)ᴴ.toEuclideanLin v‖ ^ 2 = (inner ℂ v (P_R.toEuclideanLin v)).re := by
      have hc : ∑ i ∈ I, ((‖(R i)ᴴ.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) =
          inner ℂ v (P_R.toEuclideanLin v) := by
        simp only [P_R, map_sum, LinearMap.sum_apply, inner_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : ((‖(R i)ᴴ.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) =
            inner ℂ ((R i)ᴴ.toEuclideanLin v) ((R i)ᴴ.toEuclideanLin v) := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        rw [hi]
        simp only [EuclideanSpace.inner_eq_star_dotProduct]
        change ((R i)ᴴ *ᵥ v.ofLp) ⬝ᵥ star ((R i)ᴴ *ᵥ v.ofLp) =
          ((R i * (R i)ᴴ) *ᵥ v.ofLp) ⬝ᵥ star v.ofLp
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, dotProduct_comm,
          ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, dotProduct_comm]
      have := congrArg Complex.re hc
      simpa [Complex.re_sum, ← Complex.ofReal_pow] using this
    rw [heq]
    have h1 : ‖P_R.toEuclideanLin v‖ ^ 2 = (inner ℂ v (P_R.toEuclideanLin v)).re := by
      have hc : inner ℂ (P_R.toEuclideanLin v) (P_R.toEuclideanLin v) =
          inner ℂ v (P_R.toEuclideanLin v) := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct]
        change (P_R *ᵥ v.ofLp) ⬝ᵥ star (P_R *ᵥ v.ofLp) = (P_R *ᵥ v.ofLp) ⬝ᵥ star v.ofLp
        rw [Matrix.star_mulVec, hPh.eq, dotProduct_comm, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, hPp, dotProduct_comm]
      have := congrArg Complex.re hc
      rw [inner_self_eq_norm_sq_to_K] at this
      exact_mod_cast this
    have hnorm : ‖P_R.toEuclideanLin v‖ ≤ ‖v‖ := by
      have h2 : ‖P_R.toEuclideanLin v‖ ^ 2 ≤ ‖v‖ * ‖P_R.toEuclideanLin v‖ := by
        rw [h1]
        exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      nlinarith [norm_nonneg (P_R.toEuclideanLin v), norm_nonneg v]
    rw [← h1]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  set y := (∑ i ∈ I, L i * M i * (R i)ᴴ).toEuclideanLin v
  have hsq : ‖y‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [hsum_eq, hL_orth, mul_pow]
    have hterm : ∀ i ∈ I, ‖w i‖ ^ 2 ≤ C ^ 2 * ‖(R i)ᴴ.toEuclideanLin v‖ ^ 2 := fun i hi => by
      have h1 : ‖w i‖ ≤ ‖M i‖ * ‖(R i)ᴴ.toEuclideanLin v‖ :=
        (M i).l2_opNorm_mulVec ((R i)ᴴ.toEuclideanLin v)
      have h2 : ‖w i‖ ≤ C * ‖(R i)ᴴ.toEuclideanLin v‖ :=
        h1.trans (mul_le_mul_of_nonneg_right (hM i hi) (norm_nonneg _))
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    calc ∑ i ∈ I, ‖w i‖ ^ 2
        ≤ ∑ i ∈ I, C ^ 2 * ‖(R i)ᴴ.toEuclideanLin v‖ ^ 2 := Finset.sum_le_sum hterm
      _ = C ^ 2 * ∑ i ∈ I, ‖(R i)ᴴ.toEuclideanLin v‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ C ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hR_bessel (sq_nonneg C)
  change ‖y‖ ≤ C * ‖v‖
  nlinarith [norm_nonneg y, mul_nonneg hC (norm_nonneg v)]

open scoped Matrix.Norms.L2Operator in
private theorem norm_envInsert_singleton_le {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (s : Fin P.L) (isC : Bool) :
    ‖envInsert P k κ {s} isC‖ ≤ 1 := by
  rw [envInsert_eq_sum_blocks]
  refine norm_sum_ortho_blocks_le Finset.univ
    (fun U : ↥({s} : Finset (Fin P.L)).powerset =>
      FullIdx ↥U.1 (TC.Dat k) × BlockSpec P k κ {s} isC U.1)
    (fun U : ↥({s} : Finset (Fin P.L)).powerset =>
      HoleIdx ↥U.1 (TC.Dat k) × BlockSpec P k κ {s} isC U.1)
    (fun U => Rfull (k := k) P {s} isC U.1)
    (fun U => Rhole (k := k) P {s} isC U.1 (Finset.mem_powerset.mp U.2))
    (fun U => insertVE ↥U.1 (TC.Dat k) (BlockSpec P k κ {s} isC U.1))
    zero_le_one
    (fun U _ => Rfull_ortho_diag (k := k) (κ := κ) P {s} isC (Finset.mem_powerset.mp U.2))
    (fun U₁ _ U₂ _ h => Rfull_ortho_off (k := k) (κ := κ) P {s} isC (Finset.mem_powerset.mp U₁.2)
      (Finset.mem_powerset.mp U₂.2) (fun heq => h (Subtype.ext heq)))
    (fun U _ => Rhole_ortho_diag (k := k) (κ := κ) P {s} isC (Finset.mem_powerset.mp U.2))
    (fun U₁ _ U₂ _ h => Rhole_ortho_off (k := k) (κ := κ) P {s} isC (Finset.mem_powerset.mp U₁.2)
      (Finset.mem_powerset.mp U₂.2) (fun heq => h (Subtype.ext heq)))
    (fun U _ => ?_)
  have hT0 : holeT ↥U.1 (TC.Dat k) = 0 := by
    ext c d
    rw [holeT_apply, Matrix.zero_apply]
    have hsub : Subsingleton ↥U.1 := by
      refine ⟨fun x y => Subtype.ext ?_⟩
      have hx := Finset.mem_singleton.mp (Finset.mem_powerset.mp U.2 x.2)
      have hy := Finset.mem_singleton.mp (Finset.mem_powerset.mp U.2 y.2)
      exact hx.trans hy.symm
    exact dif_pos (Subsingleton.elim c.1 d.1)
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  refine norm_le_one_of_conjTranspose_mul_eq_one ?_
  rw [insertVE_gram, hT0, smul_zero, add_zero, Matrix.one_kronecker_one]

end LAppChangeOpsAux

/-- **Plan `norm_rearranged_le`** (`locations.tex` lines 241–243, `[L10]`(5)): the index
rearrangement `rearrange` (partial transpose on the second auxiliary index) has L2 operator-norm
cost at most `n = 2^k`. -/
theorem norm_rearranged_le {k : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (W : CMatrix (Aux k × E)) :
    ‖rearrange W‖ ≤ (2 : ℝ) ^ k * ‖W‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  set y : EuclideanSpace ℂ (Aux k × E) := (rearrange W).toEuclideanLin x
  let xSlice : TC.Dat k → TC.Dat k → EuclideanSpace ℂ (Aux k × E) :=
    fun i j => WithLp.toLp 2 fun ((a, r), e) => if r = j then x ((a, i), e) else 0
  let ySlice : TC.Dat k → TC.Dat k → EuclideanSpace ℂ (Aux k × E) :=
    fun i j => WithLp.toLp 2 fun ((g, r), e') => if r = i then y ((g, j), e') else 0
  let xNorm : TC.Dat k → ℝ := fun i =>
    Real.sqrt (∑ a : TC.Dat k, ∑ e : E, ‖x ((a, i), e)‖ ^ 2)
  let yNorm : TC.Dat k → ℝ := fun j =>
    Real.sqrt (∑ g : TC.Dat k, ∑ e' : E, ‖y ((g, j), e')‖ ^ 2)
  have hxNorm : ∀ i j : TC.Dat k, ‖xSlice i j‖ = xNorm i := fun i j => by
    have hsq : ‖xSlice i j‖ ^ 2 = xNorm i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (by positivity), Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single j]
      · simp [xSlice]
      · intro r _ hr; simp [xSlice, hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg (xSlice i j), Real.sqrt_nonneg (∑ a : TC.Dat k, ∑ e : E, ‖x ((a, i), e)‖ ^ 2)]
  have hyNorm : ∀ i j : TC.Dat k, ‖ySlice i j‖ = yNorm j := fun i j => by
    have hsq : ‖ySlice i j‖ ^ 2 = yNorm j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (by positivity), Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [ySlice]
      · intro r _ hr; simp [ySlice, hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg (ySlice i j), Real.sqrt_nonneg (∑ g : TC.Dat k, ∑ e' : E, ‖y ((g, j), e')‖ ^ 2)]
  have hinner : inner ℂ y y = ∑ i : TC.Dat k, ∑ j : TC.Dat k,
      inner ℂ (ySlice i j) (W.toEuclideanLin (xSlice i j)) := by
    have hterm : ∀ i j : TC.Dat k,
        inner ℂ (ySlice i j) (W.toEuclideanLin (xSlice i j)) =
          ∑ g : TC.Dat k, ∑ e' : E, ∑ a : TC.Dat k, ∑ e : E,
            star (y ((g, j), e')) * (W ((g, i), e') ((a, j), e) * x ((a, i), e)) := by
      intro i j
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        Matrix.toLpLin_apply, Matrix.mulVec, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun e' _ => ?_
        simp only [ySlice, ↓reduceIte]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single j]
        · simp only [xSlice, ↓reduceIte, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          ring
        · intro r _ hr; simp [xSlice, hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r _ hr
        exact Finset.sum_eq_zero fun e' _ => by simp [ySlice, hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hterm]
    have hlhs : inner ℂ y y = ∑ g : TC.Dat k, ∑ j : TC.Dat k, ∑ e' : E,
        ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ e : E,
          star (y ((g, j), e')) * (W ((g, i), e') ((a, j), e) * x ((a, i), e)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun e' _ => ?_
      have hy_apply : y.ofLp ((g, j), e') = ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ e : E,
          W ((g, i), e') ((a, j), e) * x.ofLp ((a, i), e) := by
        simp only [y, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          rearrange, Matrix.of_apply]
      rw [hy_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => mul_comm _ _
    rw [hlhs]
    calc ∑ g : TC.Dat k, ∑ j : TC.Dat k, ∑ e' : E, ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ e : E,
            star (y ((g, j), e')) * (W ((g, i), e') ((a, j), e) * x ((a, i), e))
      _ = ∑ j : TC.Dat k, ∑ g : TC.Dat k, ∑ e' : E, ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ e : E,
            star (y ((g, j), e')) * (W ((g, i), e') ((a, j), e) * x ((a, i), e)) := Finset.sum_comm
      _ = ∑ j : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ e' : E, ∑ a : TC.Dat k, ∑ e : E,
            star (y ((g, j), e')) * (W ((g, i), e') ((a, j), e) * x ((a, i), e)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : ∀ g e', (∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ e : E,
              star (y ((g, j), e')) * (W ((g, i), e') ((a, j), e) * x ((a, i), e))) =
              ∑ i : TC.Dat k, ∑ a : TC.Dat k, ∑ e : E,
              star (y ((g, j), e')) * (W ((g, i), e') ((a, j), e) * x ((a, i), e)) :=
            fun _ _ => Finset.sum_comm
          simp_rw [h1]
          calc ∑ g, ∑ e', ∑ i, ∑ a, ∑ e, _
              = ∑ g, ∑ i, ∑ e', ∑ a, ∑ e, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ i, ∑ g, ∑ e', ∑ a, ∑ e, _ := Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hsum_x : ∑ i : TC.Dat k, xNorm i ≤ Real.sqrt ((2 : ℝ) ^ k) * ‖x‖ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (TC.Dat k)) (fun _ => (1 : ℝ)) xNorm
    have hcard : (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k := by simp [TC.Dat]
    have hsq_sum : ∑ i : TC.Dat k, xNorm i ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [xNorm, Real.sq_sqrt (by positivity : 0 ≤ ∑ a : TC.Dat k, ∑ e : E, ‖x ((a, _), e)‖ ^ 2)]
      rw [Finset.sum_comm]
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hcard, hsq_sum] at hcs
    have hrhs : (Real.sqrt ((2 : ℝ) ^ k) * ‖x‖) ^ 2 = (2 : ℝ) ^ k * ‖x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Real.sqrt_nonneg
      (∑ a : TC.Dat k, ∑ e : E, ‖x ((a, i), e)‖ ^ 2),
      mul_nonneg (Real.sqrt_nonneg ((2 : ℝ) ^ k)) (norm_nonneg x)]
  have hsum_y : ∑ j : TC.Dat k, yNorm j ≤ Real.sqrt ((2 : ℝ) ^ k) * ‖y‖ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (TC.Dat k)) (fun _ => (1 : ℝ)) yNorm
    have hcard : (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k := by simp [TC.Dat]
    have hsq_sum : ∑ j : TC.Dat k, yNorm j ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [yNorm, Real.sq_sqrt (by positivity : 0 ≤ ∑ g : TC.Dat k, ∑ e' : E, ‖y ((g, _), e')‖ ^ 2)]
      rw [Finset.sum_comm]
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hcard, hsq_sum] at hcs
    have hrhs : (Real.sqrt ((2 : ℝ) ^ k) * ‖y‖) ^ 2 = (2 : ℝ) ^ k * ‖y‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => Real.sqrt_nonneg
      (∑ g : TC.Dat k, ∑ e' : E, ‖y ((g, j), e')‖ ^ 2),
      mul_nonneg (Real.sqrt_nonneg ((2 : ℝ) ^ k)) (norm_nonneg y)]
  have hterm_le : ∀ i j : TC.Dat k,
      ‖inner ℂ (ySlice i j) (W.toEuclideanLin (xSlice i j))‖ ≤ ‖ySlice i j‖ * (‖W‖ * ‖xSlice i j‖) :=
    fun i j =>
      (norm_inner_le_norm (ySlice i j) (W.toEuclideanLin (xSlice i j))).trans
        (mul_le_mul_of_nonneg_left (W.l2_opNorm_mulVec (xSlice i j)) (norm_nonneg _))
  have hbound : ‖y‖ ^ 2 ≤ (2 : ℝ) ^ k * ‖W‖ * ‖y‖ * ‖x‖ := by
    calc ‖y‖ ^ 2 = (inner ℂ y y).re := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      _ = (∑ i, ∑ j, inner ℂ (ySlice i j) (W.toEuclideanLin (xSlice i j))).re := by rw [hinner]
      _ ≤ ‖∑ i, ∑ j, inner ℂ (ySlice i j) (W.toEuclideanLin (xSlice i j))‖ := Complex.re_le_norm _
      _ ≤ ∑ i, ∑ j, ‖inner ℂ (ySlice i j) (W.toEuclideanLin (xSlice i j))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i, ∑ j, ‖ySlice i j‖ * (‖W‖ * ‖xSlice i j‖) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm_le i j
      _ = ‖W‖ * (∑ j, yNorm j) * (∑ i, xNorm i) := by
          simp_rw [hxNorm, hyNorm]
          calc ∑ i, ∑ j, yNorm j * (‖W‖ * xNorm i)
              = ∑ i, (∑ j, yNorm j) * (‖W‖ * xNorm i) :=
                Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
            _ = ∑ i, (‖W‖ * ∑ j, yNorm j) * xNorm i :=
                Finset.sum_congr rfl fun i _ => by ring
            _ = ‖W‖ * (∑ j, yNorm j) * (∑ i, xNorm i) := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖W‖ * (Real.sqrt ((2 : ℝ) ^ k) * ‖y‖) * (Real.sqrt ((2 : ℝ) ^ k) * ‖x‖) := by
          have hy_nn : 0 ≤ ∑ j, yNorm j := Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _
          have hx_nn : 0 ≤ ∑ i, xNorm i := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
          gcongr
      _ = (2 : ℝ) ^ k * ‖W‖ * ‖y‖ * ‖x‖ := by
          have hsq2 : Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt ((2 : ℝ) ^ k) = (2 : ℝ) ^ k :=
            Real.mul_self_sqrt (by positivity)
          calc ‖W‖ * (Real.sqrt ((2 : ℝ) ^ k) * ‖y‖) * (Real.sqrt ((2 : ℝ) ^ k) * ‖x‖)
              = (Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt ((2 : ℝ) ^ k)) * ‖W‖ * ‖y‖ * ‖x‖ := by ring
            _ = (2 : ℝ) ^ k * ‖W‖ * ‖y‖ * ‖x‖ := by rw [hsq2]
  change ‖y‖ ≤ (2 : ℝ) ^ k * ‖W‖ * ‖x‖
  by_cases h0 : ‖y‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm h0)
    nlinarith

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem norm_auxSwap_le : ‖auxSwap P k κ‖ ≤ 1 :=
  LAppChangeOpsAux.norm_le_one_of_conjTranspose_mul_eq_one (by
    rw [(auxSwap_isHermitian P).eq, auxSwap_mul_self])

theorem norm_holeSwap_le (S : Finset (Fin P.L)) : ‖holeSwap P k κ S‖ ≤ 1 :=
  LAppChangeOpsAux.norm_le_one_of_conjTranspose_mul_eq_one (by
    rw [(holeSwap_isHermitian P S).eq, holeSwap_mul_self])

theorem norm_holeColorProj_le (S : Finset (Fin P.L)) (col : Fin P.L → Bool) (want : Bool) :
    ‖holeColorProj P k κ S col want‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖(holeColorProj P k κ S col want).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun q _ => ?_
    change ‖((holeColorProj P k κ S col want) *ᵥ x.ofLp) q‖ ^ 2 ≤ ‖x q‖ ^ 2
    simp only [holeColorProj, Matrix.mulVec_diagonal]
    split_ifs <;> simp
  change ‖(holeColorProj P k κ S col want).toEuclideanLin x‖ ≤ ‖x‖
  nlinarith [norm_nonneg ((holeColorProj P k κ S col want).toEuclideanLin x), norm_nonneg x]

theorem norm_holeAuxOp_le (S : Finset (Fin P.L)) (M : CMatrix (TC.Dat k)) :
    ‖holeAuxOp P k κ S M‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x => ?_
  let Spec := (s : ↥S) × TC.Dat k × ({s' : Fin P.L // s' ≠ s.1} → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ))
  let eEquiv : Spec × TC.Dat k ≃ EnvHoleIdx P k κ S :=
    { toFun := fun (⟨s, y, r⟩, a) => ⟨s, (a, y), r⟩
      invFun := fun ⟨s, ⟨a, y⟩, r⟩ => (⟨s, y, r⟩, a)
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩, _⟩ => rfl }
  have hsq : ‖(holeAuxOp P k κ S M).toEuclideanLin x‖ ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Equiv.sum_comp eEquiv, ← Equiv.sum_comp eEquiv, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun sp _ => ?_
    let xs : EuclideanSpace ℂ (TC.Dat k) := WithLp.toLp 2 fun a => x (eEquiv (sp, a))
    have hmul : ‖M.toEuclideanLin xs‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖xs‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec xs) 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hmul
    refine le_trans (le_of_eq ?_) hmul
    refine Finset.sum_congr rfl fun a' _ => ?_
    congr 1
    show ‖∑ q, holeAuxOp P k κ S M (eEquiv (sp, a')) q * x q‖ =
      ‖∑ a : TC.Dat k, M a' a * x (eEquiv (sp, a))‖
    congr 1
    rw [← Equiv.sum_comp eEquiv, Fintype.sum_prod_type, Finset.sum_eq_single sp]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rcases sp with ⟨s, y, r⟩; simp [eEquiv, holeAuxOp]
    · intro sp' _ hsp'
      refine Finset.sum_eq_zero fun a _ => ?_
      rcases sp with ⟨s, y, r⟩; rcases sp' with ⟨s', y', r'⟩
      have h0 : holeAuxOp P k κ S M ⟨s, (a', y), r⟩ ⟨s', (a, y'), r'⟩ = 0 := by
        simp only [holeAuxOp, Matrix.of_apply]
        split_ifs with h1 h2
        · exfalso; apply hsp'; subst h1; rcases h2 with ⟨hy, hr⟩
          have : r' = r := funext fun p => (hr p.1 p.2).symm
          rw [hy, this]
        · rfl
        · rfl
      simp [eEquiv, h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  change ‖(holeAuxOp P k κ S M).toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖
  nlinarith [norm_nonneg ((holeAuxOp P k κ S M).toEuclideanLin x),
    mul_nonneg (norm_nonneg M) (norm_nonneg x)]

/-- Every single-slot change operator is a contraction (`‖T_{s, b}‖ ≤ 1`). -/
theorem norm_stepOp_le (c : Change) (s : Fin P.L) : ‖stepOp P k κ c s‖ ≤ 1 := by
  have hfwd : ∀ c' : Change, c'.isFwd = true → ‖stepOp P k κ c' s‖ ≤ 1 := by
    intro c' hc'
    have heq : stepOp P k κ c' s = stepSumOn P k κ {s} (fun _ => true) c' := by
      simp [stepSumOn, hc']
    rw [heq, stepSumOn_eq_fwd P {s} (fun _ => true) hc', holeColorProj_const, Matrix.mul_one]
    have hW : ‖if c'.box then (1 : CMatrix (AuxEnv P k κ)) else auxSwap P k κ‖ ≤ 1 := by
      cases c'.box
      · simpa using norm_auxSwap_le P
      · simp only [↓reduceIte]
        exact LAppChangeOpsAux.norm_le_one_of_conjTranspose_mul_eq_one
          (by rw [Matrix.conjTranspose_one, Matrix.mul_one])
    calc ‖(if c'.box then 1 else auxSwap P k κ) * envInsertP P k κ {s} *
            holeSwap P k κ {s} * (envInsertC P k κ {s})ᴴ‖
        ≤ ‖if c'.box then (1 : CMatrix (AuxEnv P k κ)) else auxSwap P k κ‖ *
            ‖envInsertP P k κ {s}‖ * ‖holeSwap P k κ {s}‖ * ‖(envInsertC P k κ {s})ᴴ‖ := by
          refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * 1 * 1 * 1 := by
          have h2 := LAppChangeOpsAux.norm_envInsert_singleton_le (k := k) (κ := κ) P s false
          have h3 := norm_holeSwap_le (k := k) (κ := κ) P {s}
          have h4 := (LAppChangeOpsAux.norm_conjTranspose_le _).trans
            (LAppChangeOpsAux.norm_envInsert_singleton_le (k := k) (κ := κ) P s true)
          refine mul_le_mul ?_ h4 (norm_nonneg _) (by norm_num)
          refine mul_le_mul ?_ h3 (norm_nonneg _) (by norm_num)
          exact mul_le_mul hW h2 (norm_nonneg _) zero_le_one
      _ = 1 := by norm_num
  cases hc : c.isFwd
  · rw [← Change.dual_dual c, stepOp_dual]
    have hd : c.dual.isFwd = true := by rw [Change.isFwd_dual, hc]; rfl
    exact (LAppChangeOpsAux.norm_conjTranspose_le _).trans (hfwd c.dual hd)
  · exact hfwd c hc

/-- Crude bound on a colored change sum (no sector projection): at most `|openSlots|`. -/
theorem norm_coloredStepSum_le (baseCfg : Fin P.L → SlotInsert k) (col : Fin P.L → Bool)
    (c : Change) :
    ‖coloredStepSum P k κ baseCfg col c‖ ≤ ((openSlots P baseCfg c.box).card : ℝ) := by
  rw [coloredStepSum_def]
  calc ‖∑ s ∈ (openSlots P baseCfg c.box).filter (fun s => col s = c.isFwd), stepOp P k κ c s‖
      ≤ ∑ s ∈ (openSlots P baseCfg c.box).filter (fun s => col s = c.isFwd),
          ‖stepOp P k κ c s‖ := norm_sum_le _ _
    _ ≤ ∑ _s ∈ (openSlots P baseCfg c.box).filter (fun s => col s = c.isFwd), (1 : ℝ) :=
        Finset.sum_le_sum fun s _ => norm_stepOp_le P c s
    _ = (((openSlots P baseCfg c.box).filter (fun s => col s = c.isFwd)).card : ℝ) := by simp
    _ ≤ ((openSlots P baseCfg c.box).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _

/-- **Crude unrestricted norm bound on `wordOpDistinct`** (used for the atypical sector tail in
both `LAppLongTerms` and `LAppFixedMiddle`). -/
theorem norm_wordOpDistinct_le (baseCfg : Fin P.L → SlotInsert k) (w : List Change)
    (D : HiddenMat → CMatrix (TC.Dat k)) :
    ‖wordOpDistinct P k κ baseCfg w D‖ ≤
      ((openSlots P baseCfg false).card : ℝ) ^ boxCount w false *
        ((openSlots P baseCfg true).card : ℝ) ^ boxCount w true *
        ∏ q : Fin w.length, ‖(D w[q].inMat)ᵀ‖ := by
  have hchain : ∀ (s : Fin w.length → Fin P.L),
      ‖wordChainOp P k κ w s (fun q => D w[q].inMat)‖ ≤ ∏ q : Fin w.length, ‖(D w[q].inMat)ᵀ‖ := by
    intro s
    have hlist : ∀ (L : List (CMatrix (AuxEnv P k κ))) (b : List ℝ),
        L.length = b.length → (∀ i (h1 : i < L.length) (h2 : i < b.length), ‖L[i]‖ ≤ b[i]) →
        (∀ x ∈ b, 0 ≤ x) → ‖listProdRev L‖ ≤ b.prod := by
      intro L b hlen hle hnn
      induction L generalizing b with
      | nil =>
        cases b with
        | nil =>
          simp only [listProdRev, List.prod_nil]
          exact LAppChangeOpsAux.norm_le_one_of_conjTranspose_mul_eq_one (by simp)
        | cons _ _ => simp at hlen
      | cons A As ih =>
        cases b with
        | nil => simp at hlen
        | cons x xs =>
          simp only [listProdRev, List.prod_cons]
          have h1 := ih xs (by simpa using hlen)
            (fun i ha hb => hle (i + 1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb))
            (fun y hy => hnn y (List.mem_cons_of_mem _ hy))
          have h2 : ‖A‖ ≤ x := hle 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          calc ‖listProdRev As * A‖ ≤ ‖listProdRev As‖ * ‖A‖ := norm_mul_le _ _
            _ ≤ xs.prod * x := mul_le_mul h1 h2 (norm_nonneg _)
                (List.prod_nonneg fun y hy => hnn y (List.mem_cons_of_mem _ hy))
            _ = x * xs.prod := mul_comm _ _
    have h := hlist
      (List.ofFn fun q : Fin w.length => stepOp P k κ w[q] (s q) * auxFilter P k κ (D w[q].inMat))
      (List.ofFn fun q : Fin w.length => ‖(D w[q].inMat)ᵀ‖)
      (by simp)
      (fun i h1 h2 => by
        have hi : i < w.length := by simpa using h1
        simp only [List.getElem_ofFn]
        calc ‖stepOp P k κ (w[i]'hi) (s ⟨i, hi⟩) *
                auxFilter P k κ (D (w[i]'hi).inMat)‖
            ≤ ‖stepOp P k κ (w[i]'hi) (s ⟨i, hi⟩)‖ *
                ‖auxFilter P k κ (D (w[i]'hi).inMat)‖ := norm_mul_le _ _
          _ ≤ 1 * ‖(D (w[i]'hi).inMat)ᵀ‖ := mul_le_mul (norm_stepOp_le P _ _)
              (norm_auxFilter_le P _) (norm_nonneg _) zero_le_one
          _ = ‖(D (w[i]'hi).inMat)ᵀ‖ := one_mul _)
      (fun x hx => by rw [List.mem_ofFn] at hx; rcases hx with ⟨q, rfl⟩; exact norm_nonneg _)
    simpa [wordChainOp, List.prod_ofFn] using h
  have hcard : (validSlotTuples P baseCfg w).card ≤
      (openSlots P baseCfg false).card ^ boxCount w false *
        (openSlots P baseCfg true).card ^ boxCount w true := by
    have hsub : validSlotTuples P baseCfg w ⊆
        Fintype.piFinset (fun q : Fin w.length => openSlots P baseCfg w[q].box) := by
      intro s hs; exact Fintype.mem_piFinset.mpr (Finset.mem_filter.mp hs).2.2
    refine (Finset.card_le_card hsub).trans ?_
    rw [Fintype.card_piFinset]
    have hprod_eq : ∀ (u : List Change),
        ∏ q : Fin u.length, (openSlots P baseCfg u[q].box).card =
          (openSlots P baseCfg false).card ^ boxCount u false *
            (openSlots P baseCfg true).card ^ boxCount u true := by
      intro u
      induction u with
      | nil => simp [boxCount]
      | cons c cs ih =>
        change ∏ q : Fin (cs.length + 1), (openSlots P baseCfg (c :: cs)[q.1].box).card = _
        rw [Fin.prod_univ_succ]
        change (openSlots P baseCfg c.box).card *
            ∏ x : Fin cs.length, (openSlots P baseCfg cs[x.1].box).card = _
        rw [show (∏ x : Fin cs.length, (openSlots P baseCfg cs[x.1].box).card) =
            (openSlots P baseCfg false).card ^ boxCount cs false *
              (openSlots P baseCfg true).card ^ boxCount cs true from ih]
        cases h : c.box <;> simp [boxCount, pow_succ, h] <;> ring
    exact le_of_eq (hprod_eq w)
  calc ‖wordOpDistinct P k κ baseCfg w D‖
      ≤ ∑ s ∈ validSlotTuples P baseCfg w,
          ‖wordChainOp P k κ w s (fun q => D w[q].inMat)‖ := norm_sum_le _ _
    _ ≤ ∑ _s ∈ validSlotTuples P baseCfg w, ∏ q : Fin w.length, ‖(D w[q].inMat)ᵀ‖ :=
        Finset.sum_le_sum fun s _ => hchain s
    _ = ((validSlotTuples P baseCfg w).card : ℝ) * ∏ q : Fin w.length, ‖(D w[q].inMat)ᵀ‖ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((openSlots P baseCfg false).card ^ boxCount w false *
            (openSlots P baseCfg true).card ^ boxCount w true : ℕ) : ℝ) *
          ∏ q : Fin w.length, ‖(D w[q].inMat)ᵀ‖ := by
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (Finset.prod_nonneg fun q _ => norm_nonneg _)
    _ = ((openSlots P baseCfg false).card : ℝ) ^ boxCount w false *
          ((openSlots P baseCfg true).card : ℝ) ^ boxCount w true *
          ∏ q : Fin w.length, ‖(D w[q].inMat)ᵀ‖ := by push_cast; rfl

/-- **One-sided port bound for `envInsert`** (`PortBound`): on the one-hole sector of first row
at most `a` for tag `isC` on `S`, `‖V P_a‖ ≤ √(1 + a / n)`. -/
theorem norm_envInsert_mul_sectorProj_le (hPB : PortBound) (S : Finset (Fin P.L))
    (isC : Bool) (a : ℕ) :
    ‖envInsert P k κ S isC * (holeFreshSites P k κ S isC).sectorProj false a S‖ ≤
      Real.sqrt (1 + (a : ℝ) / (2 : ℝ) ^ k) := by
  have hcard : (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k := by simp [TC.Dat]
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  rw [LAppChangeOpsAux.envInsert_eq_sum_blocks, Matrix.sum_mul]
  have hterm : ∀ U : ↥S.powerset,
      ((LAppChangeOpsAux.Rfull (k := k) (κ := κ) P S isC U.1 *
          insertVE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1) *
          (LAppChangeOpsAux.Rhole (k := k) (κ := κ) P S isC U.1 (Finset.mem_powerset.mp U.2))ᴴ) :
          Matrix (AuxEnv P k κ) (EnvHoleIdx P k κ S) ℂ) *
          (holeFreshSites P k κ S isC).sectorProj false a S =
      ((LAppChangeOpsAux.Rfull (k := k) (κ := κ) P S isC U.1 *
          (insertVE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1) *
            (holeSitesE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)).sectorProj
              false a Finset.univ) *
          (LAppChangeOpsAux.Rhole (k := k) (κ := κ) P S isC U.1 (Finset.mem_powerset.mp U.2))ᴴ) :
          Matrix (AuxEnv P k κ) (EnvHoleIdx P k κ S) ℂ) := fun U => by
    set R_f := LAppChangeOpsAux.Rfull (k := k) (κ := κ) P S isC U.1
    set R_h := LAppChangeOpsAux.Rhole (k := k) (κ := κ) P S isC U.1 (Finset.mem_powerset.mp U.2)
    set V := insertVE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)
    set Pa := (holeFreshSites P k κ S isC).sectorProj false a S
    set Qa := (holeSitesE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)).sectorProj
      false a Finset.univ
    have hconj : R_hᴴ * Pa = Qa * R_hᴴ := by
      have h := congrArg Matrix.conjTranspose
        (LAppChangeOpsAux.sectorProj_mul_Rhole (k := k) (κ := κ) P S isC false a (Finset.mem_powerset.mp U.2))
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        ((holeFreshSites P k κ S isC).sectorProj_isHermitian false a S).eq,
        ((holeSitesE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)).sectorProj_isHermitian
          false a Finset.univ).eq] at h
      exact h
    change R_f * V * R_hᴴ * Pa = R_f * (V * Qa) * R_hᴴ
    rw [Matrix.mul_assoc (R_f * V) R_hᴴ Pa, hconj, ← Matrix.mul_assoc (R_f * V) Qa R_hᴴ,
      Matrix.mul_assoc R_f V Qa]
  simp_rw [hterm]
  refine LAppChangeOpsAux.norm_sum_ortho_blocks_le Finset.univ _ _ _ _ _ (Real.sqrt_nonneg _)
    (fun U _ => LAppChangeOpsAux.Rfull_ortho_diag (k := k) (κ := κ) P S isC (Finset.mem_powerset.mp U.2))
    (fun U₁ _ U₂ _ h => LAppChangeOpsAux.Rfull_ortho_off (k := k) (κ := κ) P S isC (Finset.mem_powerset.mp U₁.2)
      (Finset.mem_powerset.mp U₂.2) (fun heq => h (Subtype.ext heq)))
    (fun U _ => LAppChangeOpsAux.Rhole_ortho_diag (k := k) (κ := κ) P S isC (Finset.mem_powerset.mp U.2))
    (fun U₁ _ U₂ _ h => LAppChangeOpsAux.Rhole_ortho_off (k := k) (κ := κ) P S isC (Finset.mem_powerset.mp U₁.2)
      (Finset.mem_powerset.mp U₂.2) (fun heq => h (Subtype.ext heq)))
    (fun U _ => by
      simpa [hcard] using
        (hPB a).norm_mul_sectorProj_le ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1))

/-- **One-sided port bound for `envInsertᴴ`** (`PortBound`): on the full-list sector of first row
at most `a` for tag `isC` on `S`, `‖Vᴴ Q_a‖ ≤ √(1 + a / n)`. -/
theorem norm_envInsert_conjTranspose_mul_sectorProj_le (hPB : PortBound) (S : Finset (Fin P.L))
    (isC : Bool) (a : ℕ) :
    ‖(envInsert P k κ S isC)ᴴ * (auxFreshSites P k κ isC).sectorProj false a S‖ ≤
      Real.sqrt (1 + (a : ℝ) / (2 : ℝ) ^ k) := by
  have hcard : (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k := by simp [TC.Dat]
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  rw [LAppChangeOpsAux.envInsert_eq_sum_blocks, Matrix.conjTranspose_sum, Matrix.sum_mul]
  have hterm : ∀ U : ↥S.powerset,
      (((LAppChangeOpsAux.Rfull (k := k) (κ := κ) P S isC U.1 *
          insertVE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1) *
          (LAppChangeOpsAux.Rhole (k := k) (κ := κ) P S isC U.1 (Finset.mem_powerset.mp U.2))ᴴ) :
          Matrix (AuxEnv P k κ) (EnvHoleIdx P k κ S) ℂ))ᴴ *
          (auxFreshSites P k κ isC).sectorProj false a S =
      ((LAppChangeOpsAux.Rhole (k := k) (κ := κ) P S isC U.1 (Finset.mem_powerset.mp U.2) *
          ((insertVE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1))ᴴ *
            (fullSitesE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)).sectorProj
              false a Finset.univ) *
          (LAppChangeOpsAux.Rfull (k := k) (κ := κ) P S isC U.1)ᴴ) :
          Matrix (EnvHoleIdx P k κ S) (AuxEnv P k κ) ℂ) := fun U => by
    set R_f := LAppChangeOpsAux.Rfull (k := k) (κ := κ) P S isC U.1
    set R_h := LAppChangeOpsAux.Rhole (k := k) (κ := κ) P S isC U.1 (Finset.mem_powerset.mp U.2)
    set V := insertVE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)
    set Qa := (auxFreshSites P k κ isC).sectorProj false a S
    set Pf := (fullSitesE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)).sectorProj
      false a Finset.univ
    have hconj : R_fᴴ * Qa = Pf * R_fᴴ := by
      have h := congrArg Matrix.conjTranspose
        (LAppChangeOpsAux.sectorProj_mul_Rfull (k := k) (κ := κ) P S isC false a (Finset.mem_powerset.mp U.2))
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        ((auxFreshSites P k κ isC).sectorProj_isHermitian false a S).eq,
        ((fullSitesE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)).sectorProj_isHermitian
          false a Finset.univ).eq] at h
      exact h
    have hct : (R_f * V * R_hᴴ)ᴴ = R_h * Vᴴ * R_fᴴ := by
      ext q p
      simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, star_sum, star_mul',
        Finset.sum_mul, star_star]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    change (R_f * V * R_hᴴ)ᴴ * Qa = R_h * (Vᴴ * Pf) * R_fᴴ
    rw [hct, Matrix.mul_assoc (R_h * Vᴴ) R_fᴴ Qa, hconj, ← Matrix.mul_assoc (R_h * Vᴴ) Pf R_fᴴ,
      Matrix.mul_assoc R_h Vᴴ Pf]
  simp_rw [hterm]
  refine LAppChangeOpsAux.norm_sum_ortho_blocks_le Finset.univ _ _ _ _ _ (Real.sqrt_nonneg _)
    (fun U _ => LAppChangeOpsAux.Rhole_ortho_diag (k := k) (κ := κ) P S isC (Finset.mem_powerset.mp U.2))
    (fun U₁ _ U₂ _ h => LAppChangeOpsAux.Rhole_ortho_off (k := k) (κ := κ) P S isC (Finset.mem_powerset.mp U₁.2)
      (Finset.mem_powerset.mp U₂.2) (fun heq => h (Subtype.ext heq)))
    (fun U _ => LAppChangeOpsAux.Rfull_ortho_diag (k := k) (κ := κ) P S isC (Finset.mem_powerset.mp U.2))
    (fun U₁ _ U₂ _ h => LAppChangeOpsAux.Rfull_ortho_off (k := k) (κ := κ) P S isC (Finset.mem_powerset.mp U₁.2)
      (Finset.mem_powerset.mp U₂.2) (fun heq => h (Subtype.ext heq)))
    (fun U _ => by
      simpa [hcard] using
        (hPB a).norm_conjTranspose_mul_sectorProj_le ↥U.1 (TC.Dat k)
          (LAppChangeOpsAux.BlockSpec P k κ S isC U.1))

/-- **Two-sided port bound for `envInsertᴴ * envInsert - 1`** (`PortBoundTwoSided`, for `[X2]`):
on the one-hole sector of first row at most `a` and first column at most `a'` for tag `isC` on `S`,
`‖(Vᴴ V - 1) P_a P'_{a'}‖ ≤ max(a, a') / n`. -/
theorem norm_envInsert_gram_sub_one_mul_le (hPB2 : PortBoundTwoSided) (S : Finset (Fin P.L))
    (isC : Bool) (a a' : ℕ) :
    ‖((envInsert P k κ S isC)ᴴ * envInsert P k κ S isC - 1) *
        ((holeFreshSites P k κ S isC).sectorProj false a S *
          (holeFreshSites P k κ S isC).sectorProj true a' S)‖ ≤
      ((max a a' : ℕ) : ℝ) / (2 : ℝ) ^ k := by
  have hcard : (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k := by simp [TC.Dat]
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  have hgram : (envInsert P k κ S isC)ᴴ * envInsert P k κ S isC - 1 =
      ∑ U : ↥S.powerset,
        LAppChangeOpsAux.Rhole (k := k) P S isC U.1 (Finset.mem_powerset.mp U.2) *
          ((insertVE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1))ᴴ *
            insertVE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1) - 1) *
          (LAppChangeOpsAux.Rhole (k := k) P S isC U.1 (Finset.mem_powerset.mp U.2))ᴴ := by
    rw [LAppChangeOpsAux.envInsert_eq_sum_blocks, Matrix.conjTranspose_sum, Matrix.sum_mul]
    have hmul : ∑ U₁ : ↥S.powerset,
        (LAppChangeOpsAux.Rfull (k := k) P S isC U₁.1 *
            insertVE ↥U₁.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U₁.1) *
            (LAppChangeOpsAux.Rhole (k := k) P S isC U₁.1 (Finset.mem_powerset.mp U₁.2))ᴴ)ᴴ *
          ∑ U₂ : ↥S.powerset,
            LAppChangeOpsAux.Rfull (k := k) P S isC U₂.1 *
              insertVE ↥U₂.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U₂.1) *
              (LAppChangeOpsAux.Rhole (k := k) P S isC U₂.1 (Finset.mem_powerset.mp U₂.2))ᴴ =
        ∑ U : ↥S.powerset,
          LAppChangeOpsAux.Rhole (k := k) P S isC U.1 (Finset.mem_powerset.mp U.2) *
            ((insertVE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1))ᴴ *
              insertVE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)) *
            (LAppChangeOpsAux.Rhole (k := k) P S isC U.1 (Finset.mem_powerset.mp U.2))ᴴ := by
      refine Finset.sum_congr rfl fun U₁ _ => ?_
      rw [Matrix.mul_sum, Finset.sum_eq_single U₁]
      · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc _ = LAppChangeOpsAux.Rhole (k := k) P S isC U₁.1 (Finset.mem_powerset.mp U₁.2) *
                  (insertVE ↥U₁.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U₁.1))ᴴ *
                  ((LAppChangeOpsAux.Rfull (k := k) P S isC U₁.1)ᴴ * LAppChangeOpsAux.Rfull (k := k) P S isC U₁.1) *
                  insertVE ↥U₁.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U₁.1) *
                  (LAppChangeOpsAux.Rhole (k := k) P S isC U₁.1 (Finset.mem_powerset.mp U₁.2))ᴴ := by
                simp only [Matrix.mul_assoc]
          _ = _ := by
                rw [LAppChangeOpsAux.Rfull_ortho_diag (k := k) (κ := κ) P S isC (Finset.mem_powerset.mp U₁.2),
                  Matrix.mul_one]
                simp only [Matrix.mul_assoc]
      · intro U₂ _ hne
        have hne1 : U₁.1 ≠ U₂.1 := fun heq => hne (Subtype.ext heq.symm)
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc _ = LAppChangeOpsAux.Rhole (k := k) P S isC U₁.1 (Finset.mem_powerset.mp U₁.2) *
                  (insertVE ↥U₁.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U₁.1))ᴴ *
                  ((LAppChangeOpsAux.Rfull (k := k) P S isC U₁.1)ᴴ * LAppChangeOpsAux.Rfull (k := k) P S isC U₂.1) *
                  insertVE ↥U₂.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U₂.1) *
                  (LAppChangeOpsAux.Rhole (k := k) P S isC U₂.1 (Finset.mem_powerset.mp U₂.2))ᴴ := by
                simp only [Matrix.mul_assoc]
          _ = 0 := by
                rw [LAppChangeOpsAux.Rfull_ortho_off (k := k) (κ := κ) P S isC
                  (Finset.mem_powerset.mp U₁.2) (Finset.mem_powerset.mp U₂.2) hne1]
                simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmul, ← LAppChangeOpsAux.sum_Rhole_mul_conj (k := k) (κ := κ) P S isC, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [hgram, Matrix.sum_mul]
  have hrew : ∀ {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      (R : Matrix m n ℂ) (G Qa Qa' : Matrix n n ℂ) (Pa Pa' : Matrix m m ℂ),
      Rᴴ * Pa = Qa * Rᴴ → Rᴴ * Pa' = Qa' * Rᴴ →
      R * G * Rᴴ * (Pa * Pa') = R * (G * (Qa * Qa')) * Rᴴ := fun R G Qa Qa' Pa Pa' h1 h2 => by
    rw [Matrix.mul_assoc (R * G) Rᴴ (Pa * Pa'), ← Matrix.mul_assoc Rᴴ Pa Pa', h1,
      Matrix.mul_assoc Qa Rᴴ Pa', h2, ← Matrix.mul_assoc Qa Qa' Rᴴ,
      ← Matrix.mul_assoc (R * G) (Qa * Qa') Rᴴ, Matrix.mul_assoc R G (Qa * Qa')]
  have hterm : ∀ U : ↥S.powerset,
      ((LAppChangeOpsAux.Rhole (k := k) (κ := κ) P S isC U.1 (Finset.mem_powerset.mp U.2) *
          ((insertVE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1))ᴴ *
            insertVE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1) - 1) *
          (LAppChangeOpsAux.Rhole (k := k) (κ := κ) P S isC U.1 (Finset.mem_powerset.mp U.2))ᴴ) :
          CMatrix (EnvHoleIdx P k κ S)) *
          ((holeFreshSites P k κ S isC).sectorProj false a S *
            (holeFreshSites P k κ S isC).sectorProj true a' S) =
      ((LAppChangeOpsAux.Rhole (k := k) (κ := κ) P S isC U.1 (Finset.mem_powerset.mp U.2) *
          (((insertVE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1))ᴴ *
            insertVE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1) - 1) *
            ((holeSitesE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)).sectorProj
              false a Finset.univ *
            (holeSitesE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)).sectorProj
              true a' Finset.univ)) *
          (LAppChangeOpsAux.Rhole (k := k) (κ := κ) P S isC U.1 (Finset.mem_powerset.mp U.2))ᴴ) :
          CMatrix (EnvHoleIdx P k κ S)) := fun U =>
    hrew _ _ _ _ _ _
      (by
        have h := congrArg Matrix.conjTranspose
          (LAppChangeOpsAux.sectorProj_mul_Rhole (k := k) (κ := κ) P S isC false a (Finset.mem_powerset.mp U.2))
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          ((holeFreshSites P k κ S isC).sectorProj_isHermitian false a S).eq,
          ((holeSitesE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)).sectorProj_isHermitian
            false a Finset.univ).eq] at h
        exact h)
      (by
        have h := congrArg Matrix.conjTranspose
          (LAppChangeOpsAux.sectorProj_mul_Rhole (k := k) (κ := κ) P S isC true a' (Finset.mem_powerset.mp U.2))
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          ((holeFreshSites P k κ S isC).sectorProj_isHermitian true a' S).eq,
          ((holeSitesE ↥U.1 (TC.Dat k) (LAppChangeOpsAux.BlockSpec P k κ S isC U.1)).sectorProj_isHermitian
            true a' Finset.univ).eq] at h
        exact h)
  simp_rw [hterm]
  refine LAppChangeOpsAux.norm_sum_ortho_blocks_le Finset.univ _ _ _ _ _ (by positivity)
    (fun U _ => LAppChangeOpsAux.Rhole_ortho_diag (k := k) (κ := κ) P S isC (Finset.mem_powerset.mp U.2))
    (fun U₁ _ U₂ _ h => LAppChangeOpsAux.Rhole_ortho_off (k := k) (κ := κ) P S isC (Finset.mem_powerset.mp U₁.2)
      (Finset.mem_powerset.mp U₂.2) (fun heq => h (Subtype.ext heq)))
    (fun U _ => LAppChangeOpsAux.Rhole_ortho_diag (k := k) (κ := κ) P S isC (Finset.mem_powerset.mp U.2))
    (fun U₁ _ U₂ _ h => LAppChangeOpsAux.Rhole_ortho_off (k := k) (κ := κ) P S isC (Finset.mem_powerset.mp U₁.2)
      (Finset.mem_powerset.mp U₂.2) (fun heq => h (Subtype.ext heq)))
    (fun U _ => by
      simpa [hcard] using
        (hPB2 a a').norm_gram_sub_one_mul_le ↥U.1 (TC.Dat k)
          (LAppChangeOpsAux.BlockSpec P k κ S isC U.1))

end Norms

end

end Indefinite.LApp
